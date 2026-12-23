#!/usr/bin/env python3
"""
Independent stdlib-only verification script for FORM-21765 (Barak 2014, Chapter 9,
Problem 11, Question 1 — Ryan O'Donnell):
Degree-4 Sum-of-Squares proof of arc isoperimetry on the cyclic distance-Delta graph C_{2m}^Delta.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import re
import sys


# --- 1. Exact multivariate polynomial arithmetic over Q ---

def poly_add(p, q):
    res = defaultdict(Fraction, p)
    for m, c in q.items():
        res[m] += c
        if res[m] == 0:
            del res[m]
    return dict(res)


def poly_scale(s, p):
    s = Fraction(s)
    if s == 0:
        return {}
    return {m: s * c for m, c in p.items() if s * c != 0}


def poly_mul(p, q):
    res = defaultdict(Fraction)
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(sorted(m1 + m2))
            res[m] += c1 * c2
            if res[m] == 0:
                del res[m]
    return dict(res)


def poly_deg(p):
    return max((len(m) for m in p), default=0)


def var(i):
    return {(i,): Fraction(1)}


def const(c):
    c = Fraction(c)
    return {(): c} if c != 0 else {}


def cut_step_poly(n, r):
    r %= n
    p = {}
    for i in range(n):
        j = (i + r) % n
        term = poly_scale(
            Fraction(1, 2),
            poly_add(const(1), poly_scale(-1, poly_mul(var(i), var(j)))),
        )
        p = poly_add(p, term)
    return p


def subadd_sos_proof(n, a, b):
    sos_terms = []
    ideal_terms = []
    for i in range(n):
        u_idx = i
        v_idx = (i + a) % n
        w_idx = (i + a + b) % n
        u, v, w = var(u_idx), var(v_idx), var(w_idx)
        q = poly_mul(poly_add(u, poly_scale(-1, v)), poly_add(v, poly_scale(-1, w)))
        sos_terms.append((Fraction(1, 8), q))
        vw_sq = poly_mul(poly_add(v, poly_scale(-1, w)), poly_add(v, poly_scale(-1, w)))
        h_u = poly_scale(Fraction(-1, 8), vw_sq)
        h_v_inner = poly_add(
            vw_sq,
            poly_add(
                const(2),
                poly_add(
                    poly_scale(-2, poly_mul(u, v)),
                    poly_scale(4, poly_mul(u, w)),
                ),
            ),
        )
        h_v = poly_scale(Fraction(-1, 8), h_v_inner)
        h_w = poly_scale(
            Fraction(-1, 4),
            poly_add(const(1), poly_scale(-1, poly_mul(u, v))),
        )
        ideal_terms.append((h_u, u_idx))
        ideal_terms.append((h_v, v_idx))
        ideal_terms.append((h_w, w_idx))
    return sos_terms, ideal_terms


def universal_lemma_weights(delta, r):
    memo = {}

    def get_weights(k):
        if k in memo:
            return memo[k]
        w = defaultdict(Fraction)
        if k == delta:
            for d in range(1, delta):
                w[(d, delta - d)] += Fraction(1, delta + 1)
        elif delta < k < 2 * delta:
            s = k - delta
            for d in range(1, s):
                w[(d, k - d)] += Fraction(2, k - 1)
                for pair, wt in get_weights(k - d).items():
                    w[pair] += Fraction(2, k - 1) * wt
            for d in range(s, delta + 1):
                w[(d, k - d)] += Fraction(1, k - 1)
        else:
            for d in range(1, delta + 1):
                w[(d, k - d)] += Fraction(1, delta)
                for pair, wt in get_weights(k - d).items():
                    w[pair] += Fraction(1, delta) * wt
        memo[k] = dict(w)
        return memo[k]

    return get_weights(r)


def verify_sos_identity(m, delta):
    n = 2 * m
    total_weights = defaultdict(Fraction)
    for r in range(delta + 1, m):
        for pair, wt in universal_lemma_weights(delta, r).items():
            total_weights[pair] += 2 * wt
    for pair, wt in universal_lemma_weights(delta, m).items():
        total_weights[pair] += wt

    alpha = Fraction(delta * (delta + 1), 2 * m * m)
    rhs = {}
    max_q_deg = 0
    max_h_deg = 0

    for (a, b), wt in total_weights.items():
        assert wt >= 0, f"Negative weight {wt} for m={m}, delta={delta}"
        sos_terms, ideal_terms = subadd_sos_proof(n, a, b)
        for c, q in sos_terms:
            assert c >= 0
            max_q_deg = max(max_q_deg, poly_deg(q))
            rhs = poly_add(rhs, poly_scale(alpha * wt * c, poly_mul(q, q)))
        for h, idx in ideal_terms:
            max_h_deg = max(max_h_deg, poly_deg(h))
            axiom = poly_add(poly_mul(var(idx), var(idx)), const(-1))
            rhs = poly_add(rhs, poly_scale(alpha * wt, poly_mul(h, axiom)))

    sum_x = {}
    for i in range(n):
        sum_x = poly_add(sum_x, var(i))
    rhs = poly_add(rhs, poly_scale(alpha * Fraction(-1, 2), poly_mul(sum_x, sum_x)))
    for i in range(n):
        axiom = poly_add(poly_mul(var(i), var(i)), const(-1))
        rhs = poly_add(rhs, poly_scale(alpha * Fraction(1, 2), axiom))

    lhs = const(-delta * (delta + 1))
    for d in range(1, delta + 1):
        lhs = poly_add(lhs, cut_step_poly(n, d))

    assert lhs == rhs, f"Polynomial mismatch for m={m}, delta={delta}"
    assert max_q_deg <= 2 and max_h_deg <= 2, f"Degree exceeded 4 for m={m}, delta={delta}"


def verify_exhaustive_combinatorial(m, delta):
    n = 2 * m
    min_cut = None
    arc_set = set(range(m))
    arc_cut = None
    for subset in combinations(range(n), m):
        s = set(subset)
        cut = 0
        for d in range(1, delta + 1):
            for i in range(n):
                if (i in s) != (((i + d) % n) in s):
                    cut += 1
        if min_cut is None or cut < min_cut:
            min_cut = cut
        if s == arc_set:
            arc_cut = cut
    expected = delta * (delta + 1)
    assert min_cut == expected, f"Expected min_cut={expected}, got {min_cut} for m={m}, delta={delta}"
    assert arc_cut == expected, f"Expected arc_cut={expected}, got {arc_cut} for m={m}, delta={delta}"


def verify_lean_hygiene(root: Path):
    lean_files = sorted(root.glob("*.lean"))
    assert lean_files, f"No .lean file found in {root}"
    banned_words = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
    ]
    banned_decls = [
        r"\bmacro\b",
        r"\bmacro_rules\b",
        r"\belab\b",
        r"\bunsafe\b",
        r"\bopaque\b",
        r"^\s*import\s+",
        r"^\s*axiom\s+",
    ]
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        for tok in banned_words:
            assert tok not in text, f"Banned token {tok!r} found in {lf.name}"
        assert ("C:" + chr(92)) not in text, f"Absolute path found in {lf.name}"
        for pat in banned_decls:
            assert not re.search(pat, text, flags=re.MULTILINE), (
                f"Disallowed declaration pattern {pat!r} found in {lf.name}"
            )
    return [lf.name for lf in lean_files]


def main():
    root = Path(__file__).resolve().parent

    # 1. Static hygiene check on Lean file(s)
    lean_names = verify_lean_hygiene(root)
    print(f"[1/3] Lean hygiene check passed on: {', '.join(lean_names)}")

    # 2. Exact rational polynomial identity check for all 2 <= m <= 9, 1 <= Delta < m
    count_sos = 0
    for m in range(2, 10):
        for delta in range(1, m):
            verify_sos_identity(m, delta)
            count_sos += 1
    print(f"[2/3] Exact degree-4 SoS polynomial identities verified for {count_sos} pairs (m, Delta)")

    # 3. Exhaustive combinatorial verification for 2 <= m <= 6, 1 <= Delta < m
    count_comb = 0
    for m in range(2, 7):
        for delta in range(1, m):
            verify_exhaustive_combinatorial(m, delta)
            count_comb += 1
    print(f"[3/3] Exhaustive balanced-cut optimality verified for {count_comb} pairs (m, Delta)")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
