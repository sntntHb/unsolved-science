#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the complete disproof of
Problem 15 from K. Drakakis, "Open problems in Costas arrays" (arXiv:1102.5727).

Verifies:
1. All concrete counterexamples (orders n = 3, 6, 8) directly against
   the geometric Costas definition, all cyclic row shifts after adding a blank row,
   modular distinct-difference characterization, symmetry, and non-Welch status.
2. Exhaustive verification of the exact equivalence theorem
   (HasBlankRowShiftCostas <-> HasDistinctModDiffs) for all permutations up to order 7.
3. Independent verification of the Golomb G_2(p, 1, a, b) infinite family
   for all primes p with 5 <= p <= 53.
4. Hygiene and structural audit of the standalone Lean 4 formalization (*.lean).
"""

import glob
import itertools
import os
import sys


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def is_prime_power(q: int) -> bool:
    if q < 2:
        return False
    for p in range(2, q + 1):
        if is_prime(p):
            v = p
            while v < q:
                v *= p
            if v == q:
                return True
    return False


def primitive_roots(p: int):
    """Return all primitive roots modulo prime p."""
    if not is_prime(p):
        return []
    roots = []
    for a in range(1, p):
        seen = set()
        val = 1
        for _ in range(p - 1):
            seen.add(val)
            val = (val * a) % p
        if len(seen) == p - 1:
            roots.append(a)
    return roots


def is_permutation_1idx(perm) -> bool:
    n = len(perm)
    return sorted(perm) == list(range(1, n + 1))


def is_costas_dots(dots) -> bool:
    """Check Costas property directly on a list of (row, col) dot coordinates."""
    seen = set()
    m = len(dots)
    for i in range(m):
        r1, c1 = dots[i]
        for j in range(i + 1, m):
            r2, c2 = dots[j]
            dr, dc = r2 - r1, c2 - c1
            if dc < 0 or (dc == 0 and dr < 0):
                dr, dc = -dr, -dc
            if (dr, dc) in seen:
                return False
            seen.add((dr, dc))
    return True


def has_blank_row_shift_costas(perm) -> bool:
    """Problem 15 property: add blank row at top (row 0), check all n+1 cyclic row shifts."""
    if not is_permutation_1idx(perm):
        return False
    n = len(perm)
    if not is_costas_dots([(perm[j], j + 1) for j in range(n)]):
        return False
    for s in range(n + 1):
        dots = [((perm[j] + s) % (n + 1), j + 1) for j in range(n)]
        if not is_costas_dots(dots):
            return False
    return True


def has_distinct_mod_diffs(perm) -> bool:
    """Exact modular characterization: differences mod (n + 1) distinct for each lag k."""
    if not is_permutation_1idx(perm):
        return False
    n = len(perm)
    for k in range(1, n):
        diffs = [(perm[j + k] - perm[j]) % (n + 1) for j in range(n - k)]
        if len(diffs) != len(set(diffs)):
            return False
    return True


def is_welch_exp(perm) -> bool:
    """Check whether 1-indexed perm is W_1^exp(p, a, c) for p = n + 1 prime."""
    n = len(perm)
    p = n + 1
    if not is_prime(p):
        return False
    for a in primitive_roots(p):
        for c in range(n):
            candidate = tuple(pow(a, j + c, p) for j in range(n))
            if tuple(perm) == candidate:
                return True
    return False


def is_symmetric(perm) -> bool:
    n = len(perm)
    return all(perm[perm[j] - 1] == j + 1 for j in range(n))


def verify_concrete_counterexamples():
    # 1. Order n = 3 (minimal symmetric counterexample)
    c3 = (1, 3, 2)
    assert is_permutation_1idx(c3)
    assert is_symmetric(c3)
    assert has_blank_row_shift_costas(c3)
    assert has_distinct_mod_diffs(c3)
    assert not is_prime(len(c3) + 1)
    assert not is_welch_exp(c3)

    # 2. Order n = 6 (symmetric counterexample at prime p = n + 1 = 7)
    c6 = (3, 6, 1, 5, 4, 2)
    assert is_permutation_1idx(c6)
    assert is_symmetric(c6)
    assert is_prime(len(c6) + 1)
    assert has_blank_row_shift_costas(c6)
    assert has_distinct_mod_diffs(c6)
    assert not is_welch_exp(c6)

    # 3. Order n = 8 (neither W_1^exp nor G_2 exists at order 8)
    c8 = (1, 6, 4, 7, 8, 3, 5, 2)
    assert is_permutation_1idx(c8)
    assert has_blank_row_shift_costas(c8)
    assert has_distinct_mod_diffs(c8)
    assert not is_prime(len(c8) + 1)
    assert not is_prime_power(len(c8) + 2)
    assert not is_welch_exp(c8)
    print("[PASS] Concrete counterexamples at orders n = 3, 6, 8 verified.")


def verify_exact_characterization():
    expected_counts = {1: 1, 2: 2, 3: 4, 4: 8, 5: 12, 6: 36, 7: 16}
    for n in range(1, 8):
        count = 0
        for perm in itertools.permutations(range(1, n + 1)):
            lhs = has_blank_row_shift_costas(perm)
            rhs = has_distinct_mod_diffs(perm)
            assert lhs == rhs, f"Characterization mismatch at n={n}, perm={perm}"
            if lhs:
                count += 1
        assert count == expected_counts[n], f"Count mismatch at n={n}: {count}"
    print("[PASS] Exact equivalence HasBlankRowShiftCostas <-> HasDistinctModDiffs verified for all n <= 7.")


def verify_golomb_g2_family():
    primes = [p for p in range(5, 54) if is_prime(p)]
    checked_arrays = 0
    for p in primes:
        roots = primitive_roots(p)
        assert len(roots) >= 1, f"No primitive root for prime p={p}"
        a = roots[0]
        b = roots[-1]
        # Build G_2(p, 1, a, b): a^f(j) + b^j = 1 (mod p), j in 1..p-2
        apow = {pow(a, k, p): k for k in range(1, p - 1)}
        perm = tuple(apow[(1 - pow(b, j, p)) % p] for j in range(1, p - 1))
        assert len(perm) == p - 2
        assert is_permutation_1idx(perm)
        assert has_distinct_mod_diffs(perm)
        assert has_blank_row_shift_costas(perm)
        assert not is_prime(p - 1)
        assert not is_welch_exp(perm)
        checked_arrays += 1
    print(f"[PASS] Golomb G_2(p) counterexample family verified for all {checked_arrays} primes 5 <= p <= 53.")


def verify_lean_hygiene():
    here = os.path.dirname(os.path.abspath(__file__))
    lean_files = sorted(glob.glob(os.path.join(here, "*.lean")))
    assert len(lean_files) >= 1, "No .lean file found in submission directory."

    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
    ]
    banned_decls = [
        "axiom ",
        "macro ",
        "macro_rules",
        "elab ",
        "unsafe ",
        "opaque ",
    ]

    for lf in lean_files:
        text = open(lf, encoding="utf-8").read()
        for tok in banned_tokens:
            assert tok not in text, f"Banned token {tok!r} found in {os.path.basename(lf)}"
        for line_no, line in enumerate(text.splitlines(), 1):
            stripped = line.strip()
            assert not stripped.startswith("import "), (
                f"External/local import found at {os.path.basename(lf)}:{line_no}: {stripped}"
            )
            for decl in banned_decls:
                assert not stripped.startswith(decl), (
                    f"Banned declaration {decl!r} at {os.path.basename(lf)}:{line_no}"
                )
    print(f"[PASS] Lean hygiene audit passed on {[os.path.basename(x) for x in lean_files]}.")


def main():
    verify_concrete_counterexamples()
    verify_exact_characterization()
    verify_golomb_g2_family()
    verify_lean_hygiene()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
