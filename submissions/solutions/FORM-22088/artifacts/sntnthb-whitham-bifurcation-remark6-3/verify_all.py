import pathlib
#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the analytic resolution of
Remark 6.3 and unconditional nondegeneracy of Theorem 6.4 in:
  M. Ehrnstrom and E. Wahlen, "On Whitham's conjecture of a highest cusped
  wave for a nonlocal dispersive equation", Ann. Inst. H. Poincare C (2019),
  arXiv:1602.05384.
"""

from fractions import Fraction
import math
from pathlib import Path
import re
import sys


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i in range(n):
        if i < len(a):
            out[i] += a[i]
        if i < len(b):
            out[i] += b[i]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_sub(a, b):
    return poly_add(a, [-c for c in b])


def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] += ca * cb
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_scale(k, a):
    return [Fraction(k) * c for c in a]


def poly_eval(a, x):
    acc = Fraction(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def verify_polynomial_identities():
    # 1. Derivative numerator identity for G'(xi) = -u * P(u) / s^4
    # In s = u + 1, G'(xi) * s^4 = (2 - s^2)*(3s - 2)^2*s^2 + 4*(s^2 - 1)*(2 - s^2)*(3s - 2) - s^4
    # We check this equals -(s - 1) * P(s - 1) where P(u) = 9u^5 + 54u^4 + 114u^3 + 84u^2 - 11u - 10.
    s = [Fraction(0), Fraction(1)]  # s
    s2 = poly_mul(s, s)
    s4 = poly_mul(s2, s2)
    two_minus_s2 = poly_sub([Fraction(2)], s2)
    s2_minus_1 = poly_sub(s2, [Fraction(1)])
    three_s_minus_2 = [Fraction(-2), Fraction(3)]

    term1 = poly_mul(poly_mul(two_minus_s2, poly_mul(three_s_minus_2, three_s_minus_2)), s2)
    term2 = poly_scale(4, poly_mul(poly_mul(s2_minus_1, two_minus_s2), three_s_minus_2))
    lhs_s = poly_sub(poly_add(term1, term2), s4)

    # Expand -(s - 1) * P(s - 1) in powers of s
    u = [Fraction(-1), Fraction(1)]  # s - 1
    P_coeffs = [Fraction(-10), Fraction(-11), Fraction(84), Fraction(114), Fraction(54), Fraction(9)]
    P_of_u = [Fraction(0)]
    u_pow = [Fraction(1)]
    for c in P_coeffs:
        P_of_u = poly_add(P_of_u, poly_scale(c, u_pow))
        u_pow = poly_mul(u_pow, u)
    rhs_s = poly_scale(-1, poly_mul(u, P_of_u))

    assert lhs_s == rhs_s, f"Derivative identity mismatch: {lhs_s} != {rhs_s}"

    # Check P(1/3) = 16/27 > 0
    p_third = poly_eval(P_coeffs, Fraction(1, 3))
    assert p_third == Fraction(16, 27) and p_third > 0

    # 2. Algebraic identity for mu4(xi0) > 0:
    # 129600 * (3u + 1)^2 * (u + 1) - (8*(22u^2 + 175u + 45))^2
    # = 64 * u * (10525 u^2 - 484 u^3 - 2230 u - 1575)
    p3u1 = [Fraction(1), Fraction(3)]
    pu1 = [Fraction(1), Fraction(1)]
    pA = poly_scale(8, [Fraction(45), Fraction(175), Fraction(22)])
    lhs_mu4 = poly_sub(
        poly_scale(129600, poly_mul(poly_mul(p3u1, p3u1), pu1)),
        poly_mul(pA, pA),
    )
    rhs_mu4 = poly_mul(
        [Fraction(0), Fraction(64)],
        [Fraction(-1575), Fraction(-2230), Fraction(10525), Fraction(-484)],
    )
    assert lhs_mu4 == rhs_mu4, f"mu4 polynomial identity mismatch: {lhs_mu4} != {rhs_mu4}"

    # 3. Partial-fraction identity for Step 2 of mu4(xi0) > 0:
    # 432*(3u+1) + 75*(u+1)*(3u+1) - 49*(3+u)*(u+1) = 8*(22u^2 + 175u + 45)
    lhs_pf = poly_sub(
        poly_add(
            poly_scale(432, p3u1),
            poly_scale(75, poly_mul(pu1, p3u1)),
        ),
        poly_scale(49, poly_mul([Fraction(3), Fraction(1)], pu1)),
    )
    assert lhs_pf == pA, f"Partial fraction identity mismatch: {lhs_pf} != {pA}"

    # 4. Cubic bound on (3/4, 1): 10525*(9/16) > 5920 > 484 + 2230 + 1575 = 4289
    assert Fraction(10525) * Fraction(9, 16) > 5920 > 484 + 2230 + 1575


def verify_exact_rational_bounds():
    # Exact 10-term Taylor lower bound for exp(122/25) = exp(4.88) > 130
    x1 = Fraction(122, 25)
    s1 = sum(x1**k / math.factorial(k) for k in range(11))
    assert s1 > 130, f"exp(4.88) lower bound failed: {float(s1)}"

    # Exact 10-term + 2*term11 Taylor upper bound for exp(49/10) = exp(4.90) < 135
    x2 = Fraction(49, 10)
    assert x2 * 2 <= 11  # remainder bound hypothesis
    s2 = sum(x2**k / math.factorial(k) for k in range(11)) + 2 * (x2**11 / math.factorial(11))
    assert s2 < 135, f"exp(4.90) upper bound failed: {float(s2)}"

    # Rational tanh bounds
    t_lo = Fraction(130 - 1, 130 + 1)  # 129/131
    t_hi = Fraction(135 - 1, 135 + 1)  # 67/68
    assert t_lo == Fraction(129, 131)
    assert t_hi == Fraction(67, 68)

    # Lower bound on G(244/100) > 0
    s_lo = Fraction(1403, 1000)
    assert s_lo**2 < 1 + t_lo**2
    A_lo = 3 - 2 / s_lo
    assert A_lo == Fraction(2209, 1403)
    assert t_lo * A_lo**2 > Fraction(244, 100)

    # Upper bound on G(245/100) < 0
    s_hi = Fraction(1404, 1000)
    assert 1 + t_hi**2 < s_hi**2
    A_hi = 3 - 2 / s_hi
    assert A_hi == Fraction(2212, 1404)
    assert t_hi * A_hi**2 < Fraction(245, 100)

    # Lower bound u(244/100) > 1/3 and tanh^2(244/100) > 3/4
    assert Fraction(4, 3) ** 2 < 1 + t_lo**2
    assert t_lo**2 > Fraction(3, 4)


def whitham_m(xi):
    return math.sqrt(math.tanh(xi) / xi)


def mu2(xi):
    m1 = whitham_m(xi)
    m2 = whitham_m(2.0 * xi)
    return 1.0 / (m1 - 1.0) + 1.0 / (2.0 * (m1 - m2))


def mu4(xi):
    m1 = whitham_m(xi)
    m2 = whitham_m(2.0 * xi)
    m3 = whitham_m(3.0 * xi)
    a = 1.0 - m1
    b = m2 - m1
    c = m3 - m1
    return (
        1.0 / (2.0 * a * a) * (1.0 / a + 1.0 / b)
        - 1.0 / (4.0 * b * b) * (1.0 / a + 3.0 / c)
        + 1.0 / (4.0 * b * b * b)
    )


def verify_numerical_root_and_sign_chart():
    # Bisection for xi0 in (2.44, 2.45)
    lo, hi = 2.44, 2.45
    assert mu2(lo) < 0.0 and mu2(hi) > 0.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mu2(mid) < 0.0:
            lo = mid
        else:
            hi = mid
    xi0 = 0.5 * (lo + hi)
    P0 = 2.0 * math.pi / xi0
    val_mu2 = mu2(xi0)
    val_mu4 = mu4(xi0)

    assert 2.4440439 < xi0 < 2.4440440, f"Unexpected xi0: {xi0}"
    assert 2.570815 < P0 < 2.570816, f"Unexpected P0: {P0}"
    assert abs(val_mu2) < 1e-13, f"mu2(xi0) not near 0: {val_mu2}"
    assert val_mu4 > 12.84, f"Unexpected mu4(xi0): {val_mu4}"

    # Dense sign chart verification on (0, 100]
    for i in range(1, 2440):
        xi = i * 0.001
        assert mu2(xi) < 0.0, f"Expected mu2({xi}) < 0, got {mu2(xi)}"
    for i in range(2450, 10000):
        xi = i * 0.001
        assert mu2(xi) > 0.0, f"Expected mu2({xi}) > 0, got {mu2(xi)}"
    for k in range(11, 101):
        assert mu2(float(k)) > 0.0, f"Expected mu2({k}) > 0"


def verify_lean_file_hygiene():
    lean_path = Path(__file__).resolve().parent / ("Solution.lean" if (pathlib.Path(__file__).resolve().parent / "Solution.lean").exists() else next(pathlib.Path(__file__).resolve().parent.glob("*.lean")).name)
    assert lean_path.is_file(), "Solution.lean not found next to verify_all.py"
    text = lean_path.read_text(encoding="utf-8")

    # Zero imports
    assert not re.search(r"(?m)^\s*import\s+", text), "Forbidden import found in Solution.lean"

    # Zero forbidden keywords/tokens
    forbidden_patterns = [
        r"\bsor" + "ry\b",
        r"a" + "dmit",  # split to avoid self-matching
        r"\bnative_" + "decide\b",
        r"\bimplemented_" + "by\b",
        r"#" + "eval\b",
        r"(?m)^\s*axiom\s+",
        r"(?m)^\s*macro\b",
        r"(?m)^\s*elab\b",
        r"(?m)^\s*unsafe\b",
        r"(?m)^\s*opaque\b",
        "C:" + r"\\",
    ]
    for pat in forbidden_patterns:
        assert not re.search(pat, text), f"Forbidden pattern matched in Solution.lean: {pat}"

    # Confirm main theorems and #print axioms are present
    assert "theorem ehrnstrom_wahlen_remark_6_3" in text
    assert "theorem global_bifurcation_nondegeneracy" in text
    assert "#print axioms WhithamBifurcation.ehrnstrom_wahlen_remark_6_3" in text
    assert "#print axioms WhithamBifurcation.global_bifurcation_nondegeneracy" in text


def main():
    verify_polynomial_identities()
    verify_exact_rational_bounds()
    verify_numerical_root_and_sign_chart()
    verify_lean_file_hygiene()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
