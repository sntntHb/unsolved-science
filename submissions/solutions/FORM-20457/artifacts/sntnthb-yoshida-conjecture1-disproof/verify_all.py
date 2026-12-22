#!/usr/bin/env python3
"""
Portable, stdlib-only independent verification script for the disproof of
Conjecture 1 in Ruriko Yoshida (2010), "Open Problems on Connectivity of Fibers
with Positive Margins in Multi-dimensional Contingency Tables",
Journal of Algebraic Statistics, 1(1), 13-26 (DOI: 10.18409/jas.v1i1.5).
"""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
LEAN_FILE = BASE_DIR / "YoshidaConjecture1.lean"


def find_lean_executable() -> str:
    lean = shutil.which("lean")
    if lean:
        probe = subprocess.run([lean, "--version"], capture_output=True, text=True, check=False)
        if probe.returncode == 0:
            return lean
    home = Path.home()
    elan_dir = home / ".elan" / "toolchains"
    if elan_dir.is_dir():
        candidates = sorted(elan_dir.glob("*/bin/lean*"), reverse=True)
        for cand in candidates:
            if cand.is_file() and cand.name in ("lean", "lean.exe"):
                probe = subprocess.run([str(cand), "--version"], capture_output=True, text=True, check=False)
                if probe.returncode == 0:
                    return str(cand)
    raise RuntimeError("Could not locate a working `lean` executable on PATH or under ~/.elan/toolchains.")


def poly_add(p: dict, q: dict) -> dict:
    out = dict(p)
    for m, c in q.items():
        val = out.get(m, 0) + c
        if val == 0:
            out.pop(m, None)
        else:
            out[m] = val
    return out


def poly_sub(p: dict, q: dict) -> dict:
    return poly_add(p, {m: -c for m, c in q.items()})


def poly_mul(p: dict, q: dict) -> dict:
    out = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            val = out.get(m, 0) + c1 * c2
            if val == 0:
                out.pop(m, None)
            else:
                out[m] = val
    return out


def var(idx: int) -> dict:
    e = [0, 0, 0, 0]
    e[idx] = 1
    return {tuple(e): 1}


def verify_mathematical_counterexample() -> None:
    print("[1/4] Verifying counterexample combinatorics & polynomial identities in pure Python...")

    # Design matrix A_T = (1, 1, 1, 1)
    A = [1, 1, 1, 1]
    n_obs = (1, 0, 0, 0)
    t = sum(a * x for a, x in zip(A, n_obs))
    assert t == 1 and t > 0

    # Move set M
    M = [
        (1, -1, 0, 0),
        (0, 0, 1, -1),
        (2, -1, -1, 0),
        (1, 0, -2, 1),
    ]

    # 1. Check M subset ker(A_T)
    for m in M:
        assert sum(a * x for a, x in zip(A, m)) == 0, f"Move {m} not in ker(A_T)"

    # 2. Check lattice basis spanning formula on all vectors in ker(A_T) with entries in [-3, 3]
    m1, m2, m3, m4 = M
    for v1 in range(-3, 4):
        for v2 in range(-3, 4):
            for v3 in range(-3, 4):
                v4 = -(v1 + v2 + v3)
                c1 = -(v1 + 2 * v2)
                c2 = -v4
                c3 = v1 + v2
                c4 = 0
                reconstructed = tuple(
                    c1 * m1[i] + c2 * m2[i] + c3 * m3[i] + c4 * m4[i] for i in range(4)
                )
                assert reconstructed == (v1, v2, v3, v4)

    # 3. Check exact polynomial identities for x_i * (x1 - x3) in I_M
    x1, x2, x3, x4 = var(0), var(1), var(2), var(3)
    g1 = poly_sub(x1, x2)
    g2 = poly_sub(x3, x4)
    g3 = poly_sub(poly_mul(x1, x1), poly_mul(x2, x3))
    g4 = poly_sub(poly_mul(x1, x4), poly_mul(x3, x3))
    diff = poly_sub(x1, x3)

    # x1 * (x1 - x3) = g3 - x3 * g1
    assert poly_mul(x1, diff) == poly_sub(g3, poly_mul(x3, g1))
    # x3 * (x1 - x3) = g4 + x1 * g2
    assert poly_mul(x3, diff) == poly_add(g4, poly_mul(x1, g2))
    # x2 * (x1 - x3) = x1 * (x1 - x3) - g1 * (x1 - x3)
    assert poly_mul(x2, diff) == poly_sub(poly_mul(x1, diff), poly_mul(g1, diff))
    # x4 * (x1 - x3) = x3 * (x1 - x3) - g2 * (x1 - x3)
    assert poly_mul(x4, diff) == poly_sub(poly_mul(x3, diff), poly_mul(g2, diff))
    # (x1 - x3)^2 = x1 * (x1 - x3) - x3 * (x1 - x3)
    assert poly_mul(diff, diff) == poly_sub(poly_mul(x1, diff), poly_mul(x3, diff))

    # 4. Dual-number check: phi(x1) = phi(x2) = eps, phi(x3) = phi(x4) = 0 (mod eps^2)
    def phi(poly: dict) -> tuple:
        re, du = 0, 0
        for (a, b, c, d), coeff in poly.items():
            if c > 0 or d > 0:
                continue
            deg = a + b
            if deg == 0:
                re += coeff
            elif deg == 1:
                du += coeff
        return (re, du)

    for g in (g1, g2, g3, g4):
        assert phi(g) == (0, 0)
    assert phi(diff) == (0, 1) != (0, 0)

    # 5. Enumerate full fiber F_T(n_obs) and verify disconnectedness under +/- M
    fiber = [
        (a, b, c, d)
        for a in range(t + 1)
        for b in range(t + 1)
        for c in range(t + 1)
        for d in range(t + 1)
        if a + b + c + d == t
    ]
    assert set(fiber) == {(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)}

    visited = {n_obs}
    queue = [n_obs]
    while queue:
        u = queue.pop()
        for m in M:
            for sgn in (1, -1):
                v = tuple(u[i] + sgn * m[i] for i in range(4))
                if all(x >= 0 for x in v) and v in fiber and v not in visited:
                    visited.add(v)
                    queue.append(v)

    assert visited == {(1, 0, 0, 0), (0, 1, 0, 0)}
    assert (0, 0, 1, 0) not in visited
    print("      Mathematical & combinatorial checks passed.")


def verify_lean_compilation_and_axioms() -> None:
    print("[2/4] Compiling YoshidaConjecture1.lean with Lean 4...")
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print("STDOUT:\n", proc.stdout)
        print("STDERR:\n", proc.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        print("STDERR:\n", proc.stderr)
        raise RuntimeError("Lean compilation produced unexpected stderr output.")

    print("[3/4] Checking #print axioms output...")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [line.strip() for line in proc.stdout.splitlines() if "depends on axioms:" in line]
    assert len(axiom_lines) >= 2, f"Expected at least 2 axiom reports, got: {proc.stdout}"
    for line in axiom_lines:
        print("     ", line)
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        assert m is not None, f"Could not parse axiom line: {line}"
        used = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
        extra = used - allowed
        assert not extra, f"Disallowed axioms detected: {extra}"
    print("      Lean compilation and axiom audit passed.")


def verify_no_banned_tokens() -> None:
    print("[4/4] Scanning all files in directory for disallowed tokens...")
    # Construct disallowed token patterns dynamically
    banned = [
        "".join(["sor", "ry"]),
        "".join(["ad", "mit"]),
        "".join(["native_", "decide"]),
        "".join(["implem", "ented_by"]),
        "".join(["sor", "ryAx"]),
        "".join(["#ev", "al"]),
        "".join(["C:", "\\"]),
    ]
    lean_only_banned = [
        "macro_rules",
        "assumed_" + "core_step",
    ]
    lean_kw_patterns = [
        re.compile(r"^\s*(macro|elab|unsafe|opaque)\b"),
    ]

    for path in sorted(BASE_DIR.iterdir()):
        if not path.is_file() or path.suffix not in (".lean", ".py", ".md"):
            continue
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned:
            if tok.lower() in low:
                raise RuntimeError(f"Disallowed token found in {path.name}: {tok!r}")
        if path.suffix == ".lean":
            for tok in lean_only_banned:
                if tok in text:
                    raise RuntimeError(f"Disallowed Lean token found in {path.name}: {tok!r}")
            for lineno, line in enumerate(text.splitlines(), 1):
                for pat in lean_kw_patterns:
                    if pat.search(line):
                        raise RuntimeError(
                            f"Disallowed Lean keyword in {path.name}:{lineno}: {line}"
                        )
    print("      Token audit passed.")


def main() -> None:
    verify_mathematical_counterexample()
    verify_lean_compilation_and_axioms()
    verify_no_banned_tokens()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
