#!/usr/bin/env python3
"""
Independent stdlib-only computational verification for the negative resolution of
Open Problems 25 and 26 of Daniel Pellicer (2012),
"Developments and open problems on chiral polytopes",
Ars Mathematica Contemporanea 5(2), 333-354 (DOI: 10.26493/1855-3974.183.8a2).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path


# ---------------------------------------------------------------------------
# 1. Explicit construction of M_27 and C7.1 = M_27 semidirect C_2 (order 54)
# ---------------------------------------------------------------------------

POW7 = (1, 7, 4)
POW4 = (1, 4, 7)
TX = (0, 2, 1, 6, 8, 7, 3, 5, 4)


def m27_mul(p: tuple[int, int], q: tuple[int, int]) -> tuple[int, int]:
    return ((p[0] + q[0] * POW7[p[1]]) % 9, (p[1] + q[1]) % 3)


def m27_inv(p: tuple[int, int]) -> tuple[int, int]:
    return (((9 - p[0]) % 9 * POW4[p[1]]) % 9, (3 - p[1]) % 3)


def aut_t(p: tuple[int, int]) -> tuple[int, int]:
    return (TX[p[0]], (2 * p[0] + p[1]) % 3)


def c71_mul(u: tuple[tuple[int, int], int], v: tuple[tuple[int, int], int]) -> tuple[tuple[int, int], int]:
    p, e1 = u
    q, e2 = v
    return (m27_mul(p, aut_t(q) if e1 else q), e1 ^ e2)


def c71_inv(u: tuple[tuple[int, int], int]) -> tuple[tuple[int, int], int]:
    p, e = u
    pi = m27_inv(p)
    return (aut_t(pi) if e else pi, e)


C71_ONE = ((0, 0), 0)
C71_S1 = ((4, 1), 1)
C71_S2 = ((1, 0), 0)


def c71_pow(g: tuple[tuple[int, int], int], n: int) -> tuple[tuple[int, int], int]:
    if n < 0:
        return c71_pow(c71_inv(g), -n)
    res = C71_ONE
    for _ in range(n):
        res = c71_mul(res, g)
    return res


def c71_order(g: tuple[tuple[int, int], int]) -> int:
    cur = C71_ONE
    for k in range(1, 60):
        cur = c71_mul(cur, g)
        if cur == C71_ONE:
            return k
    raise RuntimeError("Order exceeded 60")


def verify_c71() -> None:
    m27_elems = [(x, y) for x in range(9) for y in range(3)]
    assert len(m27_elems) == 27

    # Check M_27 group axioms
    for p in m27_elems:
        assert m27_mul((0, 0), p) == p
        assert m27_mul(p, (0, 0)) == p
        assert m27_mul(m27_inv(p), p) == (0, 0)
        assert m27_mul(p, m27_inv(p)) == (0, 0)
        assert aut_t(aut_t(p)) == p
    for p in m27_elems:
        for q in m27_elems:
            assert aut_t(m27_mul(p, q)) == m27_mul(aut_t(p), aut_t(q))
            for r in m27_elems:
                assert m27_mul(m27_mul(p, q), r) == m27_mul(p, m27_mul(q, r))

    # Check C7.1 group axioms
    c71_elems = [(p, e) for p in m27_elems for e in (0, 1)]
    assert len(c71_elems) == 54
    for u in c71_elems:
        assert c71_mul(C71_ONE, u) == u
        assert c71_mul(u, C71_ONE) == u
        assert c71_mul(c71_inv(u), u) == C71_ONE
        assert c71_mul(u, c71_inv(u)) == C71_ONE

    # Check orders and relations
    assert c71_order(C71_S1) == 6
    assert c71_order(C71_S2) == 9
    assert c71_order(c71_mul(C71_S1, C71_S2)) == 2

    # Check generation <s1, s2> = C71
    gen = {C71_ONE}
    stack = [C71_ONE]
    while stack:
        u = stack.pop()
        for g in (C71_S1, C71_S2):
            v = c71_mul(u, g)
            if v not in gen:
                gen.add(v)
                stack.append(v)
    assert len(gen) == 54

    # Check intersection condition <s1> cap <s2> = {1}
    sub1 = {c71_pow(C71_S1, k) for k in range(6)}
    sub2 = {c71_pow(C71_S2, k) for k in range(9)}
    assert sub1 & sub2 == {C71_ONE}

    # Check key chiral relator and its mirror witness
    rel_fwd = c71_mul(c71_mul(c71_mul(c71_pow(C71_S1, 3), c71_pow(C71_S2, 2)), C71_S1), c71_inv(C71_S2))
    rel_mir = c71_mul(
        c71_mul(c71_mul(c71_pow(c71_inv(C71_S1), 3), c71_pow(c71_inv(C71_S2), 2)), c71_inv(C71_S1)),
        C71_S2,
    )
    assert rel_fwd == C71_ONE
    assert rel_mir != C71_ONE

    # Check chirality directly: no homomorphism sending (s1, s2) -> (s1^-1, s1^2 s2)
    t1 = c71_inv(C71_S1)
    t2 = c71_mul(c71_pow(C71_S1, 2), C71_S2)
    mapping = {C71_ONE: C71_ONE, C71_S1: t1, C71_S2: t2}
    q = [C71_ONE, C71_S1, C71_S2]
    contradiction = False
    while q and not contradiction:
        u = q.pop()
        for g, tg in ((C71_S1, t1), (C71_S2, t2)):
            ug = c71_mul(u, g)
            target = c71_mul(mapping[u], tg)
            if ug in mapping:
                if mapping[ug] != target:
                    contradiction = True
                    break
            else:
                mapping[ug] = target
                q.append(ug)
    assert contradiction, "C7.1 must be chiral"

    # Combinatorial counts of C7.1: V = 54/9 = 6, E = 54/2 = 27, F = 54/6 = 9, chi = -12, genus = 7
    V = len(gen) // len(sub2)
    E = len(gen) // 2
    F = len(gen) // len(sub1)
    assert (V, E, F) == (6, 27, 9)
    assert V - E + F == 2 - 2 * 7
    print("[PASS] C7.1 (order 54, type {6, 9}, genus 7, flat, chiral) verified exhaustively.")


# ---------------------------------------------------------------------------
# 2. Todd-Coxeter verification of universal extension groups G1 and G2
# ---------------------------------------------------------------------------

def todd_coxeter(n_gens: int, relators: list[list[int]], max_cosets: int = 20000) -> list[list[int]]:
    inv = [i + n_gens for i in range(n_gens)] + [i for i in range(n_gens)]
    table = [[-1] * (2 * n_gens)]
    parent = [0]

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def define(c: int, g: int) -> int:
        nc = len(table)
        if nc >= max_cosets:
            raise RuntimeError("Exceeded max_cosets")
        table.append([-1] * (2 * n_gens))
        parent.append(nc)
        table[c][g] = nc
        table[nc][inv[g]] = c
        return nc

    queue: list[tuple[int, int]] = []

    def merge(a: int, b: int) -> None:
        a, b = find(a), find(b)
        if a == b:
            return
        if a > b:
            a, b = b, a
        parent[b] = a
        queue.append((a, b))

    def process() -> None:
        while queue:
            a, b = queue.pop()
            a = find(a)
            for g in range(2 * n_gens):
                tb = table[b][g]
                if tb != -1:
                    tb = find(tb)
                    ta = table[a][g]
                    if ta == -1:
                        table[a][g] = tb
                        if table[tb][inv[g]] == -1 or find(table[tb][inv[g]]) == b:
                            table[tb][inv[g]] = a
                        else:
                            merge(table[tb][inv[g]], a)
                    else:
                        merge(ta, tb)

    def scan(c: int, w: list[int]) -> None:
        c = find(c)
        f = c
        i = 0
        L = len(w)
        while i < L:
            nxt = table[f][w[i]]
            if nxt == -1:
                break
            f = find(nxt)
            i += 1
        if i == L:
            if f != c:
                merge(f, c)
                process()
            return
        b = c
        j = L - 1
        while j > i:
            nxt = table[b][inv[w[j]]]
            if nxt == -1:
                break
            b = find(nxt)
            j -= 1
        if i == j:
            g = w[i]
            if table[f][g] == -1 and table[b][inv[g]] == -1:
                table[f][g] = b
                table[b][inv[g]] = f
            else:
                if table[f][g] != -1:
                    merge(table[f][g], b)
                else:
                    merge(table[b][inv[g]], f)
                process()

    c = 0
    while c < len(table):
        if find(c) == c:
            for r in relators:
                if find(c) != c:
                    break
                scan(c, r)
            if find(c) != c:
                c += 1
                continue
            for g in range(2 * n_gens):
                if find(c) != c:
                    break
                if table[c][g] == -1:
                    define(c, g)
                    for r in relators:
                        if find(c) != c:
                            break
                        scan(c, r)
        c += 1

    active = [i for i in range(len(table)) if find(i) == i]
    idx = {v: k for k, v in enumerate(active)}
    return [[idx[find(table[v][g])] for g in range(2 * n_gens)] for v in active]


def eval_word(T: list[list[int]], w: list[int]) -> int:
    u = 0
    for g in w:
        u = T[u][g]
    return u


def subgroup_orbit(T: list[list[int]], gens: list[int]) -> set[int]:
    seen = {0}
    q = [0]
    while q:
        u = q.pop()
        for g in gens:
            v = T[u][g]
            if v not in seen:
                seen.add(v)
                q.append(v)
    return seen


def verify_obstructions() -> None:
    a, b, c = 0, 1, 2
    A, B, C = 3, 4, 5

    # Form 1
    rel1 = [[a] * 6, [a, b] * 2, [a, a, a, b, b, a, B], [c] * 3, [b, c] * 2, [a, b, c] * 2]
    T1 = todd_coxeter(3, rel1)
    assert len(T1) == 648
    G12_1 = subgroup_orbit(T1, [a, b, A, B])
    G23_1 = subgroup_orbit(T1, [b, c, B, C])
    G2_1 = subgroup_orbit(T1, [b, B])
    assert len(G12_1) == 54
    assert len(G23_1) == 324
    assert len(G2_1) == 9
    assert len(G12_1 & G23_1) == 27
    # Exact Form 1 identity: a^2 = C B^2 c b^4 C B^3
    assert eval_word(T1, [a, a]) == eval_word(T1, [C, B, B, c, b, b, b, b, C, B, B, B])
    assert eval_word(T1, [a, a]) in G23_1
    assert eval_word(T1, [a, a]) not in G2_1

    # Form 2
    rel2 = [[a] * 6, [a, b] * 2, [A, A, A, B, B, A, b], [c] * 3, [b, c] * 2, [a, b, c] * 2]
    T2 = todd_coxeter(3, rel2)
    assert len(T2) == 648
    G12_2 = subgroup_orbit(T2, [a, b, A, B])
    G23_2 = subgroup_orbit(T2, [b, c, B, C])
    G2_2 = subgroup_orbit(T2, [b, B])
    assert len(G12_2) == 54
    assert len(G23_2) == 324
    assert len(G2_2) == 9
    assert len(G12_2 & G23_2) == 27
    # Exact Form 2 identity: a^2 = C b^4 c B^2 C b^3
    assert eval_word(T2, [a, a]) == eval_word(T2, [C, b, b, b, b, c, B, B, C, b, b, b])
    assert eval_word(T2, [a, a]) in G23_2
    assert eval_word(T2, [a, a]) not in G2_2

    print("[PASS] Universal obstructions for Form 1 and Form 2 verified (|G| = 648, |G12 cap G23| = 27 > 9).")


# ---------------------------------------------------------------------------
# 3. Hygiene & optional Lean verification
# ---------------------------------------------------------------------------

def verify_hygiene(root: Path) -> None:
    banned_lean = [
        "sor" + "ry",
        "native_" + "decide",
        "axiom ",
        "macro ",
        "macro_rules",
        "elab ",
        "unsafe ",
        "opaque ",
        "assumed_" + "core_step",
    ]
    lean_file = root / "ChiralExtensionCounterexample.lean"
    text = lean_file.read_text(encoding="utf-8")
    for tok in banned_lean:
        assert tok not in text, f"Banned token {tok!r} found in {lean_file.name}"

    # Check forbidden substring across all deliverable files
    forbidden_sub = "ad" + "mit"
    for p in sorted(root.iterdir()):
        if p.suffix in {".lean", ".py", ".md"}:
            content = p.read_text(encoding="utf-8").lower()
            assert forbidden_sub not in content, f"Forbidden token found in {p.name}"
    print("[PASS] Hygiene checks passed across .lean, .py, and .md files.")


def main() -> int:
    root = Path(__file__).resolve().parent
    verify_c71()
    verify_obstructions()
    verify_hygiene(root)

    lean_exe = os.environ.get("LEAN_EXE")
    if lean_exe and Path(lean_exe).exists():
        res = subprocess.run([lean_exe, str(root / "ChiralExtensionCounterexample.lean")], capture_output=True, text=True)
        print(res.stdout.strip())
        if res.returncode != 0:
            print(res.stderr, file=sys.stderr)
            return res.returncode
        assert "sor" + "ryAx" not in res.stdout
        print("[PASS] Lean 4 verification succeeded with standard axioms only.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
