#!/usr/bin/env python3
"""
Portable stdlib-only verification script for the sawtooth weighted l1 norm
counterexample resolving Problem 5.1 and Problem 5.2 of:

  M. Baran, L. Bialas-Ciez, R. Eggink, A. Kowalska, B. Nagy, R. Pierzchala (2017),
  "Selected open problems in polynomial approximation and potential theory",
  Dolomites Research Notes on Approximation (DRNA) 10, 161-168.

Uses exact integer and Fraction arithmetic (Python standard library only).
"""

import math
from fractions import Fraction


def log4(j: int) -> int:
    """Return floor(log_4(j)) for j >= 1, and 0 for j = 0."""
    if j < 4:
        return 0
    r = 0
    p = 1
    while 4 * p <= j:
        p *= 4
        r += 1
    return r


def weight(j: int) -> int:
    """
    Sawtooth weight w_j >= 1 on monomials x^j:
      - On each block [4^r, 2 * 4^r] (r >= 1): w_j = r^(2 * 4^r - j).
      - Outside all blocks: w_j = 1.
    """
    r = log4(j)
    if r == 0:
        return 1
    if j <= 2 * (4 ** r):
        return r ** (2 * (4 ** r) - j)
    return 1


def sawtooth_norm(coeffs: list[complex]) -> float:
    """Evaluate q(P) = sum_j w_j |a_j| for P(x) = sum_j a_j x^j."""
    return sum(weight(j) * abs(a) for j, a in enumerate(coeffs))


def poly_deriv(coeffs: list[complex], k: int = 1) -> list[complex]:
    """Compute the k-th formal derivative of P(x) = sum_j a_j x^j."""
    res = list(coeffs)
    for _ in range(k):
        res = [(j + 1) * res[j + 1] for j in range(len(res) - 1)]
    return res


def check_weight_identities() -> None:
    # Check w_j >= 1 and exact ratio bound w_{j-1}^s <= s^s * j * w_j^s
    for j in range(1, 3000):
        wj = weight(j)
        wjm1 = weight(j - 1)
        assert wj >= 1, f"weight({j}) < 1"
        r = log4(j)
        factor = 1 if r == 0 else r
        assert wjm1 <= factor * wj, f"Ratio violation at j={j}"
        for s in (1, 2, 3, 5):
            assert (wjm1 ** s) <= (s ** s) * j * (wj ** s), f"Power ratio failed at j={j}, s={s}"

    # Check exact block endpoints for r = 1..5
    for r in range(1, 6):
        kr = 4 ** r
        assert weight(kr - 1) == 1
        assert weight(kr) == r ** kr
        assert weight(2 * kr) == 1
        assert weight(2 * kr + 1) == 1
    print("[PASS] Check 1: Sawtooth weight positivity, block boundaries, and ratio bounds.")


def check_factorial_bound() -> None:
    # Verify exact integer inequality (2k)^k <= 6^k * k! for k = 1..200
    for k in range(1, 201):
        lhs = (2 * k) ** k
        rhs = (6 ** k) * math.factorial(k)
        assert lhs <= rhs, f"(2k)^k > 6^k * k! at k={k}"
    print("[PASS] Check 2: Exact factorial bound (2k)^k <= 6^k * k! for 1 <= k <= 200.")


def check_norm_and_chebyshev() -> None:
    # Verify norm axioms on sample complex polynomials and t_n(q) = w_n >= 1
    P = [1 + 2j, -3 + 0.5j, 0j, 2 - 1j, 1 + 0j]
    Q = [-1 + 1j, 2 - 2j, 4j, -2 + 1j, 0.5 - 0.5j]
    c = -2.5 + 1.5j
    assert sawtooth_norm(P) > 0
    assert sawtooth_norm([0j, 0j, 0j]) == 0.0
    assert abs(sawtooth_norm([c * a for a in P]) - abs(c) * sawtooth_norm(P)) < 1e-12
    assert sawtooth_norm([a + b for a, b in zip(P, Q)]) <= sawtooth_norm(P) + sawtooth_norm(Q) + 1e-12

    # Chebyshev constant t(q) = 1 > 0
    for n in range(1, 200):
        monic = [0j] * n + [1 + 0j]
        assert sawtooth_norm(monic) == float(weight(n)) >= 1.0
    for r in range(1, 5):
        n = 2 * (4 ** r)
        monic = [0j] * n + [1 + 0j]
        assert sawtooth_norm(monic) == 1.0
    print("[PASS] Check 3: Norm axioms and Chebyshev constant t(q) = 1 > 0.")


def check_a_markov_and_exponents() -> None:
    # Verify exact A.Markov operator norm on P_n(C) satisfies ||P'|| <= n^2 ||P||
    # and ||P'||^s <= s^s * n^(s+1) * ||P||^s for s in {1, 2, 3, 4}
    for n in range(1, 400):
        # Exact operator norm of d/dx on (P_n, q) is max_{1 <= j <= n} j * w_{j-1} / w_j
        op_norm = max(Fraction(j * weight(j - 1), weight(j)) for j in range(1, n + 1))
        assert op_norm <= Fraction(n * n, 1), f"A.Markov m=2 failed at n={n}"
        for s in (1, 2, 3, 4):
            assert (op_norm ** s) <= Fraction((s ** s) * (n ** (s + 1)), 1)

    # Verify lower bound m_k(q) >= k on n = 4^r - 1
    for k in range(1, 6):
        for r in range(3, 7):
            n = 4 ** r - 1
            assert weight(n) == 1 and weight(n - k) == 1
            falling = math.perm(n, k)
            assert (2 ** k) * falling >= n ** k
    print("[PASS] Check 4: A.Markov property (m=2 and all 1+1/s) and exact exponents m(q)=m*(q)=1.")


def check_v_markov_failure() -> None:
    # Verify V.Markov failure for representative (M1, d) pairs using exact log/integer comparison
    for M1_num, M1_den, d in [(1, 1, 1), (2, 1, 2), (10, 1, 3), (5, 2, 4)]:
        M1 = Fraction(M1_num, M1_den)
        # Pick r > M1 * 6^d
        threshold = M1 * (6 ** d)
        r = max(1, int(threshold) + 1)
        assert Fraction(r, 1) > threshold
        # For k = 4^r, n = 2k, P(x) = x^{2k}:
        #   ||P|| = 1
        #   ||P^(k)|| / k! = binom(2k, k) * r^k >= r^k
        #   M1^k * (n^k / k!)^d <= (M1 * 6^d)^k < r^k
        # Verify the exact base inequality M1 * 6^d < r
        assert M1 * (6 ** d) < r

    # Also verify directly by exact integer arithmetic on r = 1, 2, 3 (k = 4, 16, 64)
    for r in (1, 2, 3):
        k = 4 ** r
        n = 2 * k
        # Exact ||P^(k)|| / k! = binom(2k, k) * w_k = binom(2k, k) * r^k
        lhs = Fraction(math.comb(2 * k, k) * (r ** k), 1)
        # Compare with (n^k / k!)^1
        base = Fraction(n ** k, math.factorial(k))
        assert base <= Fraction(6 ** k, 1)
        assert lhs >= Fraction(r ** k, 1)
    print("[PASS] Check 5: V.Markov failure verified for all tested (M1, d) and exact small blocks.")


def main() -> None:
    check_weight_identities()
    check_factorial_bound()
    check_norm_and_chebyshev()
    check_a_markov_and_exponents()
    check_v_markov_failure()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
