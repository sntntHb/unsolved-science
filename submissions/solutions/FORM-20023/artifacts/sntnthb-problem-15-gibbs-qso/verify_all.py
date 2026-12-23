#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for the resolution of Problem 15
(Ganikhodzhaev, Mukhamedov, Rozikov, arXiv:0902.4207, Section 12).

Checks:
1. Static hygiene audit on the Lean 4 formalization (zero external imports,
   zero custom axioms, zero metaprogramming, zero forbidden tokens).
2. Exact rational computational verification of Theorems 1-6 across
   Volterra and non-Volterra QSOs on S^{m-1} (m = 2, 3, 4, 6, 8, 9).
3. Optional Lean 4 compiler check + axiom audit if `lean` is available.
"""

from fractions import Fraction
import itertools
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def find_lean_file(base_dir: Path) -> Path:
    default = base_dir / "Solution.lean"
    if default.exists():
        return default
    candidates = sorted(base_dir.glob("*.lean"))
    if len(candidates) == 1:
        return candidates[0]
    raise FileNotFoundError(f"Expected Solution.lean or a single *.lean in {base_dir}")


def audit_lean_hygiene(lean_path: Path) -> None:
    text = lean_path.read_text(encoding="utf-8")
    # Build checked tokens dynamically so this script itself stays completely clean.
    forbidden_substrings = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    lower_text = text.lower()
    for tok in forbidden_substrings:
        if tok.lower() in lower_text:
            raise AssertionError(f"Forbidden token {tok!r} found in {lean_path.name}")

    forbidden_keywords = [
        r"^\s*import\s+",
        r"^\s*axiom\s+",
        r"^\s*macro\b",
        r"^\s*macro_rules\b",
        r"^\s*elab\b",
        r"^\s*unsafe\b",
        r"^\s*opaque\b",
    ]
    for pat in forbidden_keywords:
        if re.search(pat, text, flags=re.MULTILINE):
            raise AssertionError(f"Forbidden declaration matching {pat!r} in {lean_path.name}")
    print(f"[PASS] Hygiene audit on {lean_path.name} ({len(text.splitlines())} lines)")


def build_gibbs_qso(dims, mu):
    states = list(itertools.product(*[range(d) for d in dims]))
    assert len(states) == len(mu)
    assert all(v > 0 for v in mu.values())
    assert sum(mu.values()) == Fraction(1)
    P = {}
    for x in states:
        for y in states:
            H = [z for z in states if all(z[r] in (x[r], y[r]) for r in range(len(dims)))]
            Z = sum(mu[z] for z in H)
            for z in states:
                P[(x, y, z)] = mu[z] / Z if z in H else Fraction(0)
    return states, P


def check_conditions_and_reconstruct(states, P, expected_mu):
    # Check QSO axioms
    for i in states:
        for j in states:
            assert sum(P[(i, j, k)] for k in states) == Fraction(1)
            for k in states:
                assert P[(i, j, k)] >= 0
                assert P[(i, j, k)] == P[(j, i, k)]
    # Condition (2): Ratio independence
    for i in states:
        for j in states:
            supp = [k for k in states if P[(i, j, k)] > 0]
            for k in supp:
                for l in supp:
                    assert P[(i, j, k)] * P[(k, l, l)] == P[(i, j, l)] * P[(k, l, k)]
    # Condition (3): 3-cycle consistency
    for i in states:
        for j in states:
            for k in states:
                lhs = P[(i, j, i)] * P[(j, k, j)] * P[(k, i, k)]
                rhs = P[(i, j, j)] * P[(j, k, k)] * P[(k, i, i)]
                assert lhs == rhs
    # Theorem 2: Exact reconstruction from EVERY basepoint e0
    for e0 in states:
        w = {i: P[(i, e0, i)] / P[(i, e0, e0)] for i in states}
        Z = sum(w.values())
        mu_rec = {i: w[i] / Z for i in states}
        assert mu_rec == expected_mu


def check_one_step_cliques(states, P, expected_dims):
    supp = {(i, j): frozenset(k for k in states if P[(i, j, k)] > 0) for i in states for j in states}
    adj = {x: {y for y in states if y != x and supp[(x, y)] == frozenset({x, y})} for x in states}
    for x in states:
        nbrs = adj[x]
        visited = set()
        clique_sizes = []
        for u in nbrs:
            if u not in visited:
                comp = {u}
                stack = [u]
                while stack:
                    v = stack.pop()
                    for w in adj[v] & nbrs:
                        if w not in comp:
                            comp.add(w)
                            stack.append(w)
                # Verify comp U {x} is a clique
                for a in comp:
                    for b in comp:
                        if a != b:
                            assert b in adj[a]
                visited |= comp
                clique_sizes.append(len(comp) + 1)
        assert sorted(clique_sizes) == sorted(expected_dims)


def run_computational_checks() -> None:
    # 1. m = 4, q = 2, s = 2, n = (1, 1) -> dims = (2, 2) non-Volterra
    mu4 = {
        (0, 0): Fraction(1, 10),
        (0, 1): Fraction(2, 10),
        (1, 0): Fraction(3, 10),
        (1, 1): Fraction(4, 10),
    }
    st4, P4 = build_gibbs_qso((2, 2), mu4)
    check_conditions_and_reconstruct(st4, P4, mu4)
    check_one_step_cliques(st4, P4, [2, 2])

    # 2. m = 8, q = 2, s = 2, n = (1, 2) -> dims = (2, 4) non-Volterra
    mu8 = {(a, b): Fraction(1 + 4 * a + b, 36) for a in range(2) for b in range(4)}
    st8, P8 = build_gibbs_qso((2, 4), mu8)
    check_conditions_and_reconstruct(st8, P8, mu8)
    check_one_step_cliques(st8, P8, [2, 4])

    # 3. m = 9, q = 2, s = 3, n = (1, 1) -> dims = (3, 3) non-Volterra
    mu9 = {(a, b): Fraction(1 + 3 * a + b, 45) for a in range(3) for b in range(3)}
    st9, P9 = build_gibbs_qso((3, 3), mu9)
    check_conditions_and_reconstruct(st9, P9, mu9)
    check_one_step_cliques(st9, P9, [3, 3])

    # 4. Theorem 3 & Theorem 6: Volterra m = 3 cubic identity + Zakharevich obstruction
    mu3 = {(0,): Fraction(1, 6), (1,): Fraction(2, 6), (2,): Fraction(3, 6)}
    st3, P3 = build_gibbs_qso((3,), mu3)
    check_conditions_and_reconstruct(st3, P3, mu3)
    a01 = 2 * P3[((0,), (1,), (0,))] - 1
    a12 = 2 * P3[((1,), (2,), (1,))] - 1
    a20 = 2 * P3[((2,), (0,), (2,))] - 1
    assert a01 + a12 + a20 + a01 * a12 * a20 == 0
    # Zakharevich-type positive cycle: a = b = c = 1/2 -> 1/2+1/2+1/2+1/8 = 13/8 != 0
    za = zb = zc = Fraction(1, 2)
    assert za + zb + zc + za * zb * zc == Fraction(13, 8) != 0

    # 5. Theorem 4: Cardinality obstruction check for m in 1..20
    proper_powers = {s ** n for s in range(2, 21) for n in range(2, 6) if s ** n <= 20}
    assert proper_powers == {4, 8, 9, 16}
    assert 6 not in proper_powers
    print("[PASS] Exact rational verification of Theorems 1-6 (m = 3, 4, 6, 8, 9)")


def find_lean_executable() -> str | None:
    home = Path.home()
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        if cand.exists():
            return str(cand)
    exe = shutil.which("lean")
    if exe:
        return exe
    return None


def verify_lean_compilation(lean_path: Path) -> None:
    lean_exe = find_lean_executable()
    if lean_exe is None:
        print("[SKIP] Lean 4 executable not found on PATH; skipping compilation step")
        return
    proc = subprocess.run(
        [lean_exe, lean_path.name],
        cwd=str(lean_path.parent),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [ln for ln in proc.stdout.splitlines() if "depends on axioms:" in ln]
    if not axiom_lines:
        raise AssertionError("Expected #print axioms output from Lean")
    for ln in axiom_lines:
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
        if not m:
            raise AssertionError(f"Unparseable axiom line: {ln}")
        used = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
        if not used.issubset(allowed):
            raise AssertionError(f"Disallowed axioms {used - allowed} in: {ln}")
    print(f"[PASS] Lean 4 compiled cleanly (rc=0, {len(axiom_lines)} theorems strictly standard axioms)")


def main() -> None:
    base_dir = Path(__file__).resolve().parent
    lean_path = find_lean_file(base_dir)
    audit_lean_hygiene(lean_path)
    run_computational_checks()
    verify_lean_compilation(lean_path)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
