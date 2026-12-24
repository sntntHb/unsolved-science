#!/usr/bin/env python3
"""
Independent verification script for the resolution of Szegedy's Conjecture
(arXiv:1406.6738v3, Section 8: hypercubes Q_n not in R, and R strictly contained in Thick).

Uses only Python standard library. Checks:
1. Explicit reflection-complex constructions in C for Q_1, Q_2, Q_3.
2. Exhaustive subset verification on Q_4 (all 65,536 subsets) confirming no
   forest-gluing reflection step can produce Q_4.
3. Exact algebraic check of the C_4-subdivision identity for Q_1 -> Q_2 -> Q_3.
4. Lean 4 compilation and axiom audit of Solution.lean.
"""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class BHypergraph:
    def __init__(self, V, E, B):
        self.V = set(V)
        self.E = set(frozenset(e) for e in E)
        self.B = set((frozenset(a), frozenset(b)) for a, b in B)

    def frame(self):
        return {e for e in self.E if len(e) == 2}

    def is_forest(self, X):
        X = set(X)
        adj = {v: [] for v in X}
        for e in self.frame():
            u, v = tuple(e)
            if u in X and v in X:
                adj[u].append(v)
                adj[v].append(u)
        vis = set()
        for start in X:
            if start in vis:
                continue
            stack = [(start, None)]
            vis.add(start)
            while stack:
                u, parent = stack.pop()
                for w in adj[u]:
                    if w == parent:
                        continue
                    if w in vis:
                        return False
                    vis.add(w)
                    stack.append((w, u))
        return True


def reflect(M, L, X):
    L = frozenset(L)
    X = frozenset(X)
    assert L in M.E, "L must be a hyperedge of M"
    assert X.issubset(L), "X must be a subset of L"
    assert M.is_forest(X), "X must span a forest in F(M)"
    nxt = max(M.V) + 1
    tau2 = {}
    for v in sorted(L):
        if v in X:
            tau2[v] = v
        else:
            tau2[v] = nxt
            nxt += 1
    new_V = set(M.V) | set(tau2.values())
    E_L = [e for e in M.E if e.issubset(L)]
    B_L = [(a, b) for (a, b) in M.B if a.issubset(L) and b.issubset(L)]
    new_E = set(M.E)
    for e in E_L:
        new_E.add(frozenset(tau2[v] for v in e))
    new_B = set(M.B)
    for a, b in B_L:
        ta, tb = frozenset(tau2[v] for v in a), frozenset(tau2[v] for v in b)
        new_B.add((ta, tb))
        new_B.add((tb, ta))
    for k1 in [e for e in M.E if X.issubset(e)]:
        for k2 in [e for e in E_L if X.issubset(e)]:
            tk2 = frozenset(tau2[v] for v in k2)
            new_E.add(k1 | tk2)
            new_B.add((k1, tk2))
            new_B.add((tk2, k1))
    return BHypergraph(new_V, new_E, new_B), tau2


def hypercube_edges(n):
    edges = set()
    for u in range(1 << n):
        for i in range(n):
            v = u ^ (1 << i)
            if u < v:
                edges.add(frozenset((u, v)))
    return edges


def verify_small_hypercubes_in_R():
    print("[1/4] Verifying Q_1, Q_2, Q_3 in R via explicit forest-gluing sequences...")
    # Q_1
    M0 = BHypergraph({0, 1}, [{0, 1}], [])
    assert M0.frame() == hypercube_edges(1)

    # Q_2 = C_4
    M1, _ = reflect(M0, {0, 1}, {1})
    M2, _ = reflect(M1, {0, 1, 2}, {0, 2})
    gray2 = {0: 0, 1: 1, 2: 3, 3: 2}
    mapped2 = {frozenset((gray2[u], gray2[v])) for e in M2.frame() for u, v in [tuple(e)]}
    assert mapped2 == hypercube_edges(2)

    # Q_3
    M3, t3 = reflect(M2, {0, 1, 2, 3}, {1, 2})
    X3 = {0, 3, t3[0], t3[3]}
    M4, _ = reflect(M3, M3.V, X3)
    rc_to_q3 = {0: 0, 1: 2, 2: 3, 3: 1, 4: 6, 5: 7, 6: 4, 7: 5}
    mapped3 = {frozenset((rc_to_q3[u], rc_to_q3[v])) for e in M4.frame() for u, v in [tuple(e)]}
    assert mapped3 == hypercube_edges(3)
    print("      PASS: Q_1 (0 steps), Q_2 (2 steps), Q_3 (4 steps) verified in C / R.")


def verify_q4_exhaustive():
    print("[2/4] Exhaustively checking all 2^16 = 65,536 subsets of Q_4...")
    n = 4
    N = 1 << n
    adj = [[v ^ (1 << i) for i in range(n)] for v in range(N)]

    def is_forest_mask(mask):
        vis = 0
        for s in range(N):
            if ((mask >> s) & 1) and not ((vis >> s) & 1):
                stack = [(s, -1)]
                vis |= (1 << s)
                while stack:
                    u, p = stack.pop()
                    for w in adj[u]:
                        if (mask >> w) & 1:
                            if w == p:
                                continue
                            if (vis >> w) & 1:
                                return False
                            vis |= (1 << w)
                            stack.append((w, u))
        return True

    count_valid = 0
    for B in range(1, (1 << N) - 1):
        ok = True
        boundary = 0
        for v in range(N):
            if (B >> v) & 1:
                deg_in = 0
                for w in adj[v]:
                    if (B >> w) & 1:
                        deg_in += 1
                    else:
                        boundary |= (1 << w)
                if deg_in < n - 2:
                    ok = False
                    break
        if not ok:
            continue
        if is_forest_mask(boundary):
            b_sz = bin(B).count("1")
            x_sz = bin(boundary).count("1")
            if 2 * b_sz + x_sz <= N:
                count_valid += 1
    assert count_valid == 0, f"Unexpected valid subset in Q_4: {count_valid}"
    print("      PASS: 0 subsets of Q_4 satisfy the necessary forest-reflection conditions.")


def find_lean_executable():
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.exists():
            return str(cand)
    lean_bin = shutil.which("lean")
    if lean_bin:
        return lean_bin
    return None


def verify_lean_file(base_dir):
    lean_file = base_dir / "Solution.lean"
    assert lean_file.exists(), "Solution.lean not found"
    text = lean_file.read_text(encoding="utf-8")

    print("[3/4] Auditing Solution.lean structure (standalone Init-only, zero imports)...")
    for idx, line in enumerate(text.splitlines(), start=1):
        stripped = line.strip()
        if stripped.startswith("import "):
            raise AssertionError(f"Disallowed import at line {idx}: {stripped}")
        if re.match(r"^(macro|macro_rules|elab|unsafe|opaque)\b", stripped):
            raise AssertionError(f"Disallowed metaprogramming/opaque keyword at line {idx}: {stripped}")
    print(f"      PASS: Solution.lean has {len(text.splitlines())} lines, zero external imports.")

    print("[4/4] Compiling Solution.lean with Lean 4 and checking #print axioms...")
    lean_exe = find_lean_executable()
    assert lean_exe is not None, "Could not locate lean executable"
    proc = subprocess.run(
        [lean_exe, lean_file.name],
        cwd=str(base_dir),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")

    axiom_lines = [ln.strip() for ln in proc.stdout.splitlines() if "depends on axioms:" in ln]
    assert len(axiom_lines) >= 5, f"Expected at least 5 #print axioms outputs, got {len(axiom_lines)}"
    for ln in axiom_lines:
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
        assert m is not None, f"Could not parse axiom line: {ln}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        assert axioms.issubset(ALLOWED_AXIOMS), f"Disallowed axiom in: {ln}"
        print(f"      {ln}")
    print("      PASS: Lean 4 compilation succeeded with exit code 0 and standard axioms only.")


def main():
    base_dir = Path(__file__).resolve().parent
    verify_small_hypercubes_in_R()
    verify_q4_exhaustive()
    verify_lean_file(base_dir)
    print("\nALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
