#!/usr/bin/env python3
"""
Independent stdlib-only verification of the negative resolution of
Problem 4.1(c) (and the Jacobian minor membership questions in Problem 4.1(a),(b))
from A. Schikorra & P. Strzelecki, "Invitation to H-systems in higher dimensions:
known results, new facts, and related open problems" (arXiv:1606.07891, 2017).
"""

from fractions import Fraction
import itertools
import math


def phi(t: float) -> float:
    """C^1 compactly supported bump: 1 on [-1,1], 0 outside [-2,2]."""
    a = abs(t)
    if a <= 1.0:
        return 1.0
    if a >= 2.0:
        return 0.0
    return (2.0 - a) ** 2 * (2.0 * a - 1.0)


def phi_prime(t: float) -> float:
    """Exact derivative of phi."""
    a = abs(t)
    if a <= 1.0 or a >= 2.0:
        return 0.0
    s = 1.0 if t > 0.0 else -1.0
    return s * 6.0 * (2.0 - a) * (1.0 - a)


def chi(t: float) -> float:
    """C^1 compactly supported bump: (1 - t^2)^2 on [-1,1], 0 outside."""
    if abs(t) <= 1.0:
        return (1.0 - t * t) ** 2
    return 0.0


def chi_prime(t: float) -> float:
    """Exact derivative of chi."""
    if abs(t) <= 1.0:
        return -4.0 * t * (1.0 - t * t)
    return 0.0


def H_func(y) -> float:
    """Bounded 1-Lipschitz function H(y) = min(max(y_n, 0), 1)."""
    yn = y[-1]
    if yn <= 0.0:
        return 0.0
    if yn >= 1.0:
        return 1.0
    return yn


def u_func(x):
    """Explicit C_c^1(R^n, R^{n+1}) map u = (u^0, ..., u^{n-1}, u^n)."""
    prod_phi = 1.0
    prod_chi = 1.0
    for xj in x:
        prod_phi *= phi(xj)
        prod_chi *= chi(xj)
    return [xj * prod_phi for xj in x] + [prod_chi]


def b_func(x) -> float:
    return H_func(u_func(x))


def det_matrix(M) -> float:
    """Exact Leibniz determinant of an n x n matrix."""
    n = len(M)
    total = 0.0
    for perm in itertools.permutations(range(n)):
        # Parity of permutation
        inversions = 0
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    inversions += 1
        sign = -1.0 if (inversions % 2) else 1.0
        prod = 1.0
        for i in range(n):
            prod *= M[i][perm[i]]
        total += sign * prod
    return total


def jacobian_matrix_exact(x):
    """Exact n x n Jacobian matrix D(u^0, ..., u^{n-1})(x)."""
    n = len(x)
    phis = [phi(xj) for xj in x]
    dphis = [phi_prime(xj) for xj in x]
    prod_all = 1.0
    for p in phis:
        prod_all *= p
    M = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            # prod_{j != k} phi(x_j)
            prod_except_k = 1.0
            for j in range(n):
                if j != k:
                    prod_except_k *= phis[j]
            term = x[i] * dphis[k] * prod_except_k
            if i == k:
                term += prod_all
            M[i][k] = term
    return M


def check_1d_bumps():
    # Check C^1 matching at boundaries and finite-difference derivative accuracy
    h = 1e-6
    for t in [-2.5, -2.0, -1.5, -1.0, -0.5, 0.0, 0.5, 1.0, 1.5, 2.0, 2.5]:
        assert 0.0 <= phi(t) <= 1.0
        assert 0.0 <= chi(t) <= 1.0
        fd_phi = (phi(t + h) - phi(t - h)) / (2.0 * h)
        fd_chi = (chi(t + h) - chi(t - h)) / (2.0 * h)
        assert abs(fd_phi - phi_prime(t)) < 1e-5, f"phi' mismatch at {t}"
        assert abs(fd_chi - chi_prime(t)) < 1e-5, f"chi' mismatch at {t}"

    # Exact antiderivative check for int_{-1}^{1} (1 - t^2)^2 dt = 16/15
    def F(t: Fraction) -> Fraction:
        return t - Fraction(2, 3) * t ** 3 + Fraction(1, 5) * t ** 5

    exact_1d = F(Fraction(1)) - F(Fraction(-1))
    assert exact_1d == Fraction(16, 15), f"Expected 16/15, got {exact_1d}"

    # Numerical midpoint Riemann sum check
    N = 10000
    dx = 2.0 / N
    riem = sum(chi(-1.0 + (k + 0.5) * dx) * dx for k in range(N))
    assert abs(riem - 16.0 / 15.0) < 1e-7, f"Riemann sum mismatch: {riem}"


def check_H_properties():
    # Boundedness and 1-Lipschitz check
    pts = [
        (-3.0, -2.0, -1.5),
        (0.0, 1.0, 0.0),
        (2.0, -1.0, 0.3),
        (5.0, 4.0, 0.9),
        (-1.0, 2.0, 1.5),
    ]
    for y in pts:
        assert 0.0 <= H_func(y) <= 1.0
        for z in pts:
            dist = math.sqrt(sum((a - b) ** 2 for a, b in zip(y, z)))
            assert abs(H_func(y) - H_func(z)) <= dist + 1e-12


def check_jacobian_and_integral():
    for n in [1, 2, 3, 4]:
        # Verify Jacobian = I_n on [-1, 1]^n and b(x) = 0 outside [-1, 1]^n
        test_in = [0.25 * ((-1) ** i) for i in range(n)]
        M = jacobian_matrix_exact(test_in)
        for i in range(n):
            for j in range(n):
                expected = 1.0 if i == j else 0.0
                assert abs(M[i][j] - expected) < 1e-12
        assert abs(det_matrix(M) - 1.0) < 1e-12

        # Verify finite-difference Jacobian matches exact Jacobian at a generic point in (-2, 2)^n
        test_mid = [1.3 if i == 0 else 0.4 for i in range(n)]
        M_ex = jacobian_matrix_exact(test_mid)
        h = 1e-6
        for k in range(n):
            xp = list(test_mid)
            xm = list(test_mid)
            xp[k] += h
            xm[k] -= h
            up = u_func(xp)
            um = u_func(xm)
            for i in range(n):
                fd = (up[i] - um[i]) / (2.0 * h)
                assert abs(fd - M_ex[i][k]) < 1e-5

        # Verify outside [-1, 1]^n, b(x) = 0
        assert b_func(test_mid) == 0.0

        # Tensor-grid quadrature of int_{[-2,2]^n} b(x) det(Du^0,...,Du^{n-1})(x) dx
        # Using coarse grid for n=4 to keep runtime tiny, fine grid for n=1,2,3
        m = {1: 400, 2: 80, 3: 24, 4: 12}[n]
        step = 4.0 / m
        grid_1d = [-2.0 + (k + 0.5) * step for k in range(m)]
        total = 0.0
        for x in itertools.product(grid_1d, repeat=n):
            bx = b_func(x)
            if bx != 0.0:
                total += bx * det_matrix(jacobian_matrix_exact(x))
        integral_approx = total * (step ** n)
        exact_val = (16.0 / 15.0) ** n
        tol = {1: 1e-4, 2: 2e-3, 3: 2e-2, 4: 8e-2}[n]
        assert abs(integral_approx - exact_val) < tol, (
            f"n={n}: approx={integral_approx}, exact={exact_val}"
        )


def check_far_field_lower_bounds():
    """Verify the disjoint-cube lower bounds for Problem 4.1(b) and 4.1(a)."""
    for n in [1, 2, 3, 4]:
        # On Q_k = [4 * 3^k, 8 * 3^k]^n, for x in Q_k and y in [-1, 1]^n:
        # x_0 - y_0 >= 3 * 3^k, |x - y|_2 <= 9 * sqrt(n) * 3^k
        for k in [0, 1, 2]:
            R = 3 ** k
            x = [5.0 * R] * n
            y = [1.0] * n  # worst-case y for x_0 - y_0
            dx0 = x[0] - y[0]
            assert dx0 >= 3.0 * R
            y_far = [-1.0] * n  # worst-case y for |x - y|
            dist = math.sqrt(sum((a - b) ** 2 for a, b in zip(x, y_far)))
            assert dist <= 9.0 * math.sqrt(n) * R
            # Riesz kernel lower bound: dx0 / dist^(n+1) >= 3 / (9*sqrt(n))^(n+1) * R^(-n)
            lhs_r = dx0 / (dist ** (n + 1))
            rhs_r = (3.0 / ((9.0 * math.sqrt(n)) ** (n + 1))) * (R ** (-n))
            assert lhs_r >= rhs_r - 1e-15
            # Multiplying by Vol(Q_k) = (4 * R)^n gives a k-independent positive constant
            cube_contrib_r = rhs_r * ((4.0 * R) ** n)
            expected_const_r = 3.0 * (4.0 ** n) / ((9.0 * math.sqrt(n)) ** (n + 1))
            assert abs(cube_contrib_r - expected_const_r) < 1e-12
            if n >= 2:
                # Riesz potential I kernel lower bound: dx0 / dist^n >= 3 / (9*sqrt(n))^n * R^{-(n-1)}
                lhs_i = dx0 / (dist ** n)
                rhs_i = (3.0 / ((9.0 * math.sqrt(n)) ** n)) * (R ** (-(n - 1)))
                assert lhs_i >= rhs_i - 1e-15
                # Raising to n/(n-1) and multiplying by Vol(Q_k) = (4 * R)^n is k-independent
                cube_contrib_i = (rhs_i ** (n / (n - 1))) * ((4.0 * R) ** n)
                expected_const_i = ((3.0 / ((9.0 * math.sqrt(n)) ** n)) ** (n / (n - 1))) * (4.0 ** n)
                assert abs(cube_contrib_i - expected_const_i) < 1e-12


def main():
    check_1d_bumps()
    check_H_properties()
    check_jacobian_and_integral()
    check_far_field_lower_bounds()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
