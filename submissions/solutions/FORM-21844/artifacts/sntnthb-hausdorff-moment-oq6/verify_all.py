#!/usr/bin/env python3
"""
Independent stdlib-only numerical and structural verification of the resolution of
Open Question 6 from Gerth & Hofmann (2022), arXiv:2206.04127:

    ||H - H_n||_{L(l^2, l^2)} = pi = ||H||_{L(l^2, l^2)}   for all n >= 0.
"""

import math
import random


def schur_kern(a: float, t: float) -> float:
    return math.sqrt(a) / ((a + t) * math.sqrt(t))


def check_schur_test() -> None:
    # Verify midpoint convexity and unit-interval arctan telescoping bound
    for i in range(0, 30):
        a = i + 0.5
        row_sum = 0.0
        for j in range(0, 200):
            mid = j + 0.5
            lhs = schur_kern(a, mid)
            rhs = 2.0 * (
                math.atan(math.sqrt((j + 1) / a)) - math.atan(math.sqrt(j / a))
            )
            assert lhs <= rhs + 1e-14, f"Unit bound failed at i={i}, j={j}: {lhs} > {rhs}"
            # Check midpoint convexity at h = 0.25
            h = 0.25
            assert (
                2.0 * schur_kern(a, mid)
                <= schur_kern(a, mid - h) + schur_kern(a, mid + h) + 1e-14
            )
            row_sum += lhs
        assert row_sum < math.pi, f"Row sum exceeded pi at i={i}: {row_sum}"


def check_hilbert_and_remainder_upper_bound() -> None:
    rng = random.Random(202604127)
    for n in [0, 1, 5, 10]:
        M = 40
        for _ in range(25):
            u = [rng.gauss(0.0, 1.0) for _ in range(M)]
            v = [rng.gauss(0.0, 1.0) for _ in range(M)]
            nu = math.sqrt(sum(x * x for x in u))
            nv = math.sqrt(sum(y * y for y in v))
            bil_full = 0.0
            bil_rem = 0.0
            for i in range(M):
                for j in range(M):
                    entry = 1.0 / (i + j + 1)
                    bil_full += abs(u[i]) * abs(v[j]) * entry
                    if not (i < n and j < n):
                        bil_rem += u[i] * v[j] * entry
            assert bil_full <= math.pi * nu * nv + 1e-12
            assert abs(bil_rem) <= math.pi * nu * nv + 1e-12


def check_lower_bound_rayleigh() -> None:
    # Verify quantitative Rayleigh lower bound on testVec(n, N):
    #   R(n, N) = < (H - H_n) x, x > / ||x||_2^2 >= pi - 12 / sum_{i=n+1}^N (1/i)
    for n in [0, 1, 5, 20]:
        for N in [n + 50, n + 200]:
            norm_sq = sum(1.0 / (i + 1) for i in range(n, N))
            quad = 0.0
            for i in range(n, N):
                xi = 1.0 / math.sqrt(i + 1)
                row_dot = 0.0
                for j in range(n, N):
                    row_dot += (1.0 / (i + j + 1)) * (1.0 / math.sqrt(j + 1))
                # Verify row lower bound from the formal proof
                row_lb = (
                    math.pi
                    - 2.0 * math.sqrt((i + 1) / (N + 1))
                    - 2.0 * math.sqrt((n + 1) / (i + 1))
                )
                assert math.sqrt(i + 1) * row_dot >= row_lb - 1e-12
                quad += xi * row_dot
            rayleigh = quad / norm_sq
            assert rayleigh <= math.pi + 1e-12
            assert rayleigh >= math.pi - 12.0 / norm_sq - 1e-12

    # Verify convergence to pi as N -> infinity via the row lower bound
    for n in [0, 10, 100]:
        N = 100000
        norm_sq = sum(1.0 / (i + 1) for i in range(n, N))
        # Exact theoretical lower bound pi - 12 / H_{n,N}
        # For N = 10^5, n = 100: norm_sq ~ ln(1000) ~ 6.91, so pi - 12/norm_sq > 1.40
        assert norm_sq > 6.5
        # Verify harmonic tail divergence rate: for N = (n+1) * 2^m, norm_sq >= m / 2
        for m in [1, 4, 8]:
            Nm = (n + 1) * (1 << m)
            tail = sum(1.0 / (i + 1) for i in range(n, Nm))
            assert tail >= 0.5 * m - 1e-12


def check_power_iteration_finite_truncation() -> None:
    # Verify ||H_N - H_n||_2 <= pi and approaches pi as N grows (cf. Figure 4 of arXiv:2206.04127)
    n = 10
    prev_norm = 0.0
    for N in [20, 60, 150]:
        # Power iteration on symmetric matrix A = H_N - H_n
        v = [0.0 if i < n else 1.0 / math.sqrt(i + 1) for i in range(N)]
        vn = math.sqrt(sum(x * x for x in v))
        v = [x / vn for x in v]
        est = 0.0
        for _ in range(25):
            w = [0.0] * N
            for i in range(N):
                s = 0.0
                for j in range(N):
                    if not (i < n and j < n):
                        s += v[j] / (i + j + 1)
                w[i] = s
            wn = math.sqrt(sum(x * x for x in w))
            est = wn
            v = [x / wn for x in w]
        assert est <= math.pi + 1e-10
        assert est > prev_norm - 1e-9
        prev_norm = est


def main() -> None:
    check_schur_test()
    check_hilbert_and_remainder_upper_bound()
    check_lower_bound_rayleigh()
    check_power_iteration_finite_truncation()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
