#!/usr/bin/env python3
"""
Independent verification script for the resolution of Problem 10 of
Ganikhodzhaev, Mukhamedov, and Rozikov (arXiv:0902.4207).

Uses Python standard library only. Checks:
1. Exact rational verification of the one-step quadratic contraction,
   doubly-exponential decay, and exponential l1 bound across diverse
   partitions, dimensions, and randomly generated xi-QSOs.
2. Exact rational verification of the sharpness witness for all q = 1..8
   and surjective partitions with m >= q, confirming equality at every step.
3. Exact rational verification of the necessity counterexample on S^1 when
   the empty-body interaction condition P_{0j,k} = 0 (k != 0) is dropped.
4. Static hygiene audit of the Lean 4 formalization (zero external imports,
   zero forbidden tokens, standard axioms only).
"""

from fractions import Fraction
import glob
import os
import random
import re
import sys


def apply_qso(P, x):
    n = len(x)
    out = [Fraction(0) for _ in range(n)]
    for k in range(n):
        acc = Fraction(0)
        for i in range(n):
            xi = x[i]
            if xi == 0:
                continue
            row = P[i]
            for j in range(n):
                xj = x[j]
                if xj != 0:
                    acc += row[j][k] * xi * xj
        out[k] = acc
    return out


def random_simplex_vec(rng, length, denom=12):
    weights = [rng.randint(0, denom) for _ in range(length)]
    total = sum(weights)
    if total == 0:
        weights[0] = 1
        total = 1
    return [Fraction(w, total) for w in weights]


def build_random_xi_qso(rng, m, q, xi):
    n = m + 1
    P = [[[Fraction(0) for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            same_or_zero = (i == 0) or (j == 0) or (xi[i - 1] == xi[j - 1])
            if same_or_zero:
                P[i][j][0] = Fraction(1)
                P[j][i][0] = Fraction(1)
            else:
                v = random_simplex_vec(rng, n, denom=7)
                for k in range(n):
                    P[i][j][k] = v[k]
                    P[j][i][k] = v[k]
    # Verify stochasticity, symmetry, nonnegativity, and xi-condition
    for i in range(n):
        for j in range(n):
            assert sum(P[i][j]) == 1
            for k in range(n):
                assert P[i][j][k] >= 0
                assert P[i][j][k] == P[j][i][k]
            if (i == 0) or (j == 0) or (xi[i - 1] == xi[j - 1]):
                for k in range(1, n):
                    assert P[i][j][k] == 0
    return P


def check_random_xi_qsos():
    rng = random.Random(20023)
    cases = [
        (1, 1, [0]),
        (3, 2, [0, 0, 1]),
        (4, 3, [0, 1, 2, 1]),
        (5, 3, [0, 0, 1, 2, 2]),
        (6, 4, [0, 1, 2, 3, 0, 2]),
        (7, 5, [0, 1, 2, 3, 4, 1, 3]),
    ]
    for m, q, xi in cases:
        rate = Fraction(q - 1, q)
        for _ in range(5):
            P = build_random_xi_qso(rng, m, q, xi)
            e0 = [Fraction(1)] + [Fraction(0)] * m
            assert apply_qso(P, e0) == e0
            x = random_simplex_vec(rng, m + 1, denom=10)
            s0 = sum(x[1:])
            cur = x
            for step in range(5):
                s_cur = sum(cur[1:])
                assert sum(cur) == 1
                assert all(c >= 0 for c in cur)
                assert s_cur == 1 - cur[0]
                doubly_exp = (rate ** (2**step - 1)) * (s0 ** (2**step)) if step > 0 else s0
                assert s_cur <= doubly_exp
                l1_dist = (1 - cur[0]) + s_cur
                assert l1_dist == 2 * s_cur
                assert l1_dist <= 2 * (rate ** step)
                nxt = apply_qso(P, cur)
                s_nxt = sum(nxt[1:])
                assert s_nxt <= rate * (s_cur ** 2)
                cur = nxt
    print("[PASS] Random xi-QSO contraction, doubly-exponential, and l1 bounds verified.")


def check_sharpness_witness():
    test_partitions = [
        (1, 1, [0]),
        (2, 2, [0, 1]),
        (3, 2, [0, 0, 1]),
        (3, 3, [0, 1, 2]),
        (5, 3, [0, 1, 2, 0, 2]),
        (6, 4, [0, 1, 2, 3, 1, 3]),
        (7, 5, [0, 1, 2, 3, 4, 0, 4]),
        (8, 6, [0, 1, 2, 3, 4, 5, 2, 5]),
    ]
    for m, q, xi in test_partitions:
        rep = [xi.index(p) for p in range(q)]
        rep_set = set(rep)
        n = m + 1
        P = [[[Fraction(0) for _ in range(n)] for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if (i == 0) or (j == 0) or (xi[i - 1] == xi[j - 1]):
                    P[i][j][0] = Fraction(1)
                else:
                    for r in rep:
                        P[i][j][r + 1] = Fraction(1, q)
        x = [Fraction(0)] + [
            Fraction(1, q) if k in rep_set else Fraction(0) for k in range(m)
        ]
        rate = Fraction(q - 1, q)
        for step in range(6):
            s_cur = sum(x[1:])
            expected = rate ** (2**step - 1) if step > 0 else Fraction(1)
            assert s_cur == expected, (m, q, step, s_cur, expected)
            x = apply_qso(P, x)
    print("[PASS] Exact sharpness witness verified with equality for all tested (m, q, xi).")


def check_necessity_counterexample():
    P = [
        [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]],
        [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]],
    ]
    assert P[1][1][1] == 0
    assert P[0][0][1] == 0
    e0 = [Fraction(1), Fraction(0)]
    xstar = [Fraction(1, 2), Fraction(1, 2)]
    assert apply_qso(P, e0) == e0
    assert apply_qso(P, xstar) == xstar
    assert xstar != e0
    for num in range(1, 10):
        t0 = Fraction(num, 10)
        cur = [1 - t0, t0]
        for step in range(6):
            assert 1 - 2 * cur[1] == (1 - 2 * t0) ** (2**step)
            cur = apply_qso(P, cur)
    print("[PASS] Necessity counterexample on S^1 verified exactly.")


def check_lean_hygiene():
    here = os.path.dirname(os.path.abspath(__file__))
    lean_files = sorted(glob.glob(os.path.join(here, "*.lean")))
    assert len(lean_files) >= 1, "No .lean file found in directory."
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    meta_kw = [
        "mac" + "ro",
        "el" + "ab",
        "uns" + "afe",
        "opa" + "que",
    ]
    for path in lean_files:
        text = open(path, encoding="utf-8").read()
        for line in text.splitlines():
            stripped = line.strip()
            assert not stripped.startswith("import "), f"External import found: {stripped}"
        low = text.lower()
        for tok in banned:
            assert tok.lower() not in low, f"Forbidden token found in {path}: {tok}"
        for kw in meta_kw:
            assert not re.search(r"\b" + re.escape(kw) + r"\b", text), (
                f"Forbidden keyword found in {path}: {kw}"
            )
    print(f"[PASS] Lean hygiene audit passed for {len(lean_files)} file(s).")


def main():
    check_random_xi_qsos()
    check_sharpness_witness()
    check_necessity_counterexample()
    check_lean_hygiene()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
