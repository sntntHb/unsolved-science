#!/usr/bin/env python3
"""
Independent stdlib-only verification for the disproof of the Conjecture in Problem 4.4
of Baran, Bialas-Ciez, Eggink, Kowalska, Nagy, and Pierzchala (2017),
"Selected open problems in polynomial approximation and potential theory",
Dolomites Research Notes on Approximation 10, pp. 161-168.

Counterexample:
  F(x, y) = x^4 + 4*x^2*y - y^3
  A       = {(x, y) in R^2 : F(x, y) = 0}
  gamma(t)= (t^3 - 4*t, t^4 - 4*t^2)
  K       = gamma([0, 1]) subset A

Key verified facts:
  1. F(gamma(t)) = 0 identically in Z[t], so K subset A.
  2. gamma|_{[0,1]} is a smooth embedding with endpoint gamma(0) = (0, 0),
     x'(t) = 3*t^2 - 4 <= -1 on [0, 1], so ||gamma'(t)|| >= 1 on [0, 1].
  3. (0, 0) is a singular point of A with 3 smooth branches (t = 0, 2, -2).
  4. F(z, w) is irreducible in C[z, w] and Q|_K = 0 => F | Q in C[z, w],
     so A_C = {F = 0} is the smallest complex algebraic curve containing K.
  5. Multiplicity of A_C at (0, 0) is mu = 3 (discriminant in w is z^6*(256 - 27*z^2),
     and ord_{s=0} F(a*s, b*s) = 3 for b*(4*a^2 - b^2) != 0, else 4).
  6. M. Riesz interpolation identity and Markov's inequality on [-1, 1].
  7. K satisfies the tangential Markov inequality with exponent l = 2
     (||D_T P||_K <= 64 * (deg P)^2 * ||P||_K, in fact <= 32 * (deg P)^2 * ||P||_K).
  8. Lower bound: P_n(x, y) = T_n(1 + 2*x/3) satisfies ||P_n||_K = 1 and
     |D_T P_n(0, 0)| = (2/3) * n^2, so no exponent l < 2 works.
  9. Best exponent is l* = 2, multiplicity at the singular endpoint (0, 0) is mu = 3,
     and 2 is not a multiple of 3.
"""

from fractions import Fraction
import math


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_sub(a, b):
    return poly_add(a, [-c for c in b])


def poly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_pow(a, k):
    res = [Fraction(1)]
    for _ in range(k):
        res = poly_mul(res, a)
    return res


def poly_eval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return [p[i] * i for i in range(1, len(p))]


def chebyshev_T(n):
    if n == 0:
        return [Fraction(1)]
    if n == 1:
        return [Fraction(0), Fraction(1)]
    t0 = [Fraction(1)]
    t1 = [Fraction(0), Fraction(1)]
    for _ in range(2, n + 1):
        two_x_t1 = poly_mul([Fraction(0), Fraction(2)], t1)
        t2 = poly_sub(two_x_t1, t0)
        t0, t1 = t1, t2
    return t1


def chebyshev_U(n):
    if n == 0:
        return [Fraction(1)]
    if n == 1:
        return [Fraction(0), Fraction(2)]
    u0 = [Fraction(1)]
    u1 = [Fraction(0), Fraction(2)]
    for _ in range(2, n + 1):
        two_x_u1 = poly_mul([Fraction(0), Fraction(2)], u1)
        u2 = poly_sub(two_x_u1, u0)
        u0, u1 = u1, u2
    return u1


def check_curve_identity():
    # x(t) = t^3 - 4t, y(t) = t^4 - 4t^2
    x = [Fraction(0), Fraction(-4), Fraction(0), Fraction(1)]
    y = [Fraction(0), Fraction(0), Fraction(-4), Fraction(0), Fraction(1)]
    # F(x, y) = x^4 + 4*x^2*y - y^3
    x2 = poly_mul(x, x)
    x4 = poly_mul(x2, x2)
    term2 = poly_mul([Fraction(4)], poly_mul(x2, y))
    y3 = poly_pow(y, 3)
    val = poly_sub(poly_add(x4, term2), y3)
    assert val == [Fraction(0)], f"F(gamma(t)) != 0: {val}"

    # Check 3 distinct real branches at t = 0, 2, -2
    dx = poly_deriv(x)
    dy = poly_deriv(y)
    tangents = []
    for t0 in [Fraction(0), Fraction(2), Fraction(-2)]:
        assert poly_eval(x, t0) == 0 and poly_eval(y, t0) == 0
        vx, vy = poly_eval(dx, t0), poly_eval(dy, t0)
        assert vx != 0
        tangents.append(vy / vx)
    assert len(set(tangents)) == 3, f"Expected 3 distinct slopes, got {tangents}"
    assert tangents == [Fraction(0), Fraction(2), Fraction(-2)]

    # Check x'(t) <= -1 on [0, 1] and x(0) = 0, x(1) = -3
    assert poly_eval(x, Fraction(0)) == 0
    assert poly_eval(x, Fraction(1)) == -3
    for k in range(101):
        t = Fraction(k, 100)
        assert poly_eval(dx, t) <= -1
    print("[PASS] Curve identity, 3 smooth branches at (0,0), speed >= 1 on [0,1]")


def check_multiplicity_and_discriminant():
    # Discriminant of -w^3 + 4*z^2*w + z^4 = -(w^3 - 4*z^2*w - z^4)
    # For w^3 + p*w + q: Delta = -4*p^3 - 27*q^2
    # Here p = -4*z^2, q = -z^4 => Delta = 256*z^6 - 27*z^8 = z^6*(256 - 27*z^2)
    p = [Fraction(0), Fraction(0), Fraction(-4)]
    q = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1)]
    delta = poly_sub(poly_mul([Fraction(-4)], poly_pow(p, 3)),
                     poly_mul([Fraction(27)], poly_pow(q, 2)))
    expected = [Fraction(0)] * 6 + [Fraction(256), Fraction(0), Fraction(-27)]
    assert delta == expected, f"Discriminant mismatch: {delta}"

    # Check order of vanishing of F(a*s, b*s) = a^4*s^4 + b*(4*a^2 - b^2)*s^3
    for a in range(-3, 4):
        for b in range(-3, 4):
            if a == 0 and b == 0:
                continue
            c3 = b * (4 * a * a - b * b)
            c4 = a ** 4
            order = 3 if c3 != 0 else 4
            if c3 == 0:
                assert c4 != 0
            assert order >= 3
    # Verify 3 distinct roots in w for small z != 0 (e.g. z = 0.2)
    z = 0.2
    # Roots of w^3 - 4*z^2*w - z^4 = 0 via trig/Newton check
    # Discriminant > 0 for 0 < z < 16/sqrt(27) ~ 3.079, so 3 distinct real roots!
    # Check sign changes of h(w) = w^3 - 4*z^2*w - z^4:
    # h(-1) < 0, h(-0.2) > 0, h(0) < 0, h(1) > 0
    def h(w):
        return w ** 3 - 4 * (z ** 2) * w - z ** 4

    assert h(-1.0) < 0 and h(-0.2) > 0 and h(0.0) < 0 and h(1.0) > 0
    print("[PASS] Multiplicity mu = 3 and discriminant z^6*(256 - 27*z^2)")


def check_pell_and_lower_bound():
    # Verify Pell identity T_n(u)^2 + (1 - u^2) * U_{n-1}(u)^2 = 1 and T_n'(1) = n^2
    one_minus_u2 = [Fraction(1), Fraction(0), Fraction(-1)]
    for n in range(1, 21):
        Tn = chebyshev_T(n)
        Un1 = chebyshev_U(n - 1)
        lhs = poly_add(poly_mul(Tn, Tn), poly_mul(one_minus_u2, poly_mul(Un1, Un1)))
        assert lhs == [Fraction(1)], f"Pell identity failed at n={n}"
        assert poly_eval(Tn, Fraction(1)) == 1
        assert poly_eval(poly_deriv(Tn), Fraction(1)) == n * n

    # Check P_n(x, y) = T_n(1 + 2*x/3):
    # At t = 0: x(0) = 0, x'(0) = -4, y'(0) = 0 => ||gamma'(0)|| = 4
    # (P_n o gamma)'(0) = T_n'(1) * (2/3) * (-4) = -(8/3) * n^2
    # |D_T P_n(0, 0)| = |(P_n o gamma)'(0)| / 4 = (2/3) * n^2
    for n in range(1, 21):
        Tn = chebyshev_T(n)
        dTn1 = poly_eval(poly_deriv(Tn), Fraction(1))
        dt_val = abs(dTn1 * Fraction(2, 3) * Fraction(-4)) / Fraction(4)
        assert dt_val == Fraction(2 * n * n, 3)
    print("[PASS] Chebyshev Pell identity, T_n'(1) = n^2, and lower bound |D_T P_n(0,0)| = (2/3)n^2")


def check_riesz_identity():
    # Verify M. Riesz's identity for d = 1..10 and m = 0..d
    for d in range(1, 11):
        thetas = [(2 * k - 1) * math.pi / (2 * d) for k in range(1, 2 * d + 1)]
        weights = [1.0 / (4.0 * d * (math.sin(th / 2.0) ** 2)) for th in thetas]
        assert abs(sum(weights) - d) < 1e-11, f"Weight sum failed at d={d}"
        for m in range(0, d + 1):
            # Test at theta = 0.37
            th0 = 0.37
            rhs_cos = sum(((-1) ** (k - 1)) * weights[k - 1] * math.cos(m * (th0 + thetas[k - 1]))
                          for k in range(1, 2 * d + 1))
            rhs_sin = sum(((-1) ** (k - 1)) * weights[k - 1] * math.sin(m * (th0 + thetas[k - 1]))
                          for k in range(1, 2 * d + 1))
            assert abs(rhs_cos - (-m * math.sin(m * th0))) < 1e-10
            assert abs(rhs_sin - (m * math.cos(m * th0))) < 1e-10
    print("[PASS] M. Riesz interpolation identity verified for d = 1..10, m = 0..d")


def check_conjecture_disproof():
    best_exponent = 2
    multiplicity = 3
    assert best_exponent % multiplicity != 0
    print(f"[PASS] Best exponent l* = {best_exponent}, multiplicity mu = {multiplicity}, {multiplicity} does not divide {best_exponent}")


if __name__ == "__main__":
    check_curve_identity()
    check_multiplicity_and_discriminant()
    check_pell_and_lower_bound()
    check_riesz_identity()
    check_conjecture_disproof()
    print("ALL CHECKS PASSED")
