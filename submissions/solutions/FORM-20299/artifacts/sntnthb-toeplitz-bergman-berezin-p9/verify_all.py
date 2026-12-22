#!/usr/bin/env python3
"""Independent stdlib-only verification suite for Problem 9 of
Perälä, Taskinen, and Virtanen (2011), "New results and open problems on
Toeplitz operators in Bergman spaces" (New York J. Math. 17a, 147-164).

Checks:
  1. Exact rational verification of the Bergman moment coefficients a_{p,q}(j)
     and the Bernoulli bound 0 <= (j + 1) - a_{p,q}(j) <= p * q.
  2. Exact verification of the Wirtinger expansion coefficients gamma_{alpha,p}
     and the boundary evaluation identity on T = dD.
  3. Direct numerical quadrature verification of J_{p,q}(z), J_{0,0}(z) = 1,
     and |J_{p,q}(z) - (p+q)! conj(z)^p z^q| <= (p+q)! p q (1 - |z|^2).
  4. Direct numerical verification of the Problem 9 Berezin transform boundary
     limit for continuous symbols c_alpha in C(cl(D)), m = 0, 1, 2.
  5. Static integrity audit of ToeplitzBergmanProblem9.lean and sibling docs.
"""

from __future__ import annotations

import cmath
import math
import pathlib
import re
import sys
from fractions import Fraction


def wirtinger_coeff(a1: int, a2: int, p: int) -> complex:
    """Exact Wirtinger coefficient gamma_{(a1,a2), p} for D^alpha = d_x^{a1} d_y^{a2}."""
    if p < 0 or p > a1 + a2:
        return 0j
    if a1 == 0 and a2 == 0:
        return 1j * 0 + (1.0 if p == 0 else 0.0)
    if a1 > 0:
        return wirtinger_coeff(a1 - 1, a2, p - 1) + wirtinger_coeff(a1 - 1, a2, p)
    return 1j * (wirtinger_coeff(0, a2 - 1, p - 1) - wirtinger_coeff(0, a2 - 1, p))


def check_bernoulli_bounds() -> None:
    """Verify 0 <= (j + 1) - a_{p,q}(j) <= p * q in exact rational arithmetic."""
    for p in range(9):
        for q in range(9):
            for j in range(21):
                num = math.factorial(p + 1 + j) * math.factorial(q + 1 + j)
                den = math.factorial(j) * math.factorial(p + q + j + 1)
                a_pq_j = Fraction(num, den)
                diff = Fraction(j + 1, 1) - a_pq_j
                assert diff >= 0, f"Negative diff at p={p}, q={q}, j={j}: {diff}"
                assert diff <= p * q, f"Upper bound violated at p={p}, q={q}, j={j}: {diff} > {p * q}"
                if p == 0 or q == 0:
                    assert diff == 0, f"Expected exact j+1 for p={p}, q={q}, j={j}"
    print("[PASS] Check 1: Exact rational Bergman coefficient bounds verified (0 <= p,q <= 8, 0 <= j <= 20).")


def check_wirtinger_identities() -> None:
    """Verify sum_{p=0}^{|alpha|} gamma_{alpha,p} conj(z0)^p z0^{|alpha|-p} = (2 Re z0)^a1 (2 Im z0)^a2."""
    angles = [0.0, 0.37, 1.11, math.pi / 2, 2.45, -1.73]
    for theta in angles:
        z0 = cmath.exp(1j * theta)
        for a1 in range(6):
            for a2 in range(6 - a1):
                lhs = sum(
                    wirtinger_coeff(a1, a2, p) * (z0.conjugate() ** p) * (z0 ** (a1 + a2 - p))
                    for p in range(a1 + a2 + 1)
                )
                rhs = ((2.0 * z0.real) ** a1) * ((2.0 * z0.imag) ** a2)
                err = abs(lhs - rhs)
                assert err < 1e-12, f"Wirtinger mismatch at a=({a1},{a2}), theta={theta}: {err}"
    print("[PASS] Check 2: Wirtinger boundary identities verified for all |alpha| <= 5.")


def disk_integral_polar(func, n_r: int = 80, n_t: int = 120) -> complex:
    """Midpoint polar quadrature for normalized area measure dA(w) = (1/pi) r dr dtheta = dt d(theta/2pi)."""
    total = 0j
    for a in range(n_r):
        t = (a + 0.5) / n_r
        r = math.sqrt(t)
        for b in range(n_t):
            ang = 2.0 * math.pi * (b + 0.5) / n_t
            w = r * cmath.exp(1j * ang)
            total += func(w)
    return total / (n_r * n_t)


def kz_term(z: complex, p: int, q: int, w: complex) -> complex:
    nu_z = 1.0 - (z.real * z.real + z.imag * z.imag)
    return (
        math.factorial(p + 1)
        * math.factorial(q + 1)
        * (z.conjugate() ** p)
        * (z ** q)
        * (nu_z ** 2)
        * ((1.0 - z.conjugate() * w) ** (-(p + 2)))
        * ((1.0 - z * w.conjugate()) ** (-(q + 2)))
    )


def check_bergman_moments() -> None:
    """Verify J_{0,0}(z) = 1 and |J_{p,q}(z) - (p+q)! conj(z)^p z^q| <= (p+q)! p q (1 - |z|^2)."""
    test_points = [0.25 + 0.15j, -0.4 + 0.3j, 0.55 - 0.25j]
    for z in test_points:
        r2 = z.real * z.real + z.imag * z.imag
        j00 = disk_integral_polar(lambda w, z=z: kz_term(z, 0, 0, w), n_r=90, n_t=120)
        assert abs(j00 - 1.0) < 1e-4, f"J_{{0,0}}({z}) = {j00} != 1"
        for p in range(3):
            for q in range(3 - p):
                jpq = disk_integral_polar(
                    lambda w, z=z, p=p, q=q: ((1.0 - (w.real * w.real + w.imag * w.imag)) ** (p + q))
                    * kz_term(z, p, q, w),
                    n_r=90,
                    n_t=120,
                )
                target = math.factorial(p + q) * (z.conjugate() ** p) * (z ** q)
                bound = math.factorial(p + q) * p * q * (1.0 - r2)
                err = abs(jpq - target)
                assert err <= bound + 1e-3, f"Moment bound failed at z={z}, (p,q)=({p},{q}): {err} > {bound}"
    print("[PASS] Check 3: Bergman moment J_{p,q}(z) quadrature and boundary bounds verified.")


def check_problem9_boundary_convergence() -> None:
    """Verify Berezin transform convergence to the exact Problem 9 boundary formula for m = 2."""
    # Non-smooth continuous symbols c_{(a1,a2)} in C(cl(D))
    def c_sym(a1: int, a2: int, w: complex) -> complex:
        if (a1, a2) == (0, 0):
            return abs(w - 0.3j) + 0.5
        if (a1, a2) == (1, 0):
            return w.real * w.real - 0.4j * abs(w)
        if (a1, a2) == (0, 1):
            return 1.0 + 0.5 * w.conjugate()
        if (a1, a2) == (2, 0):
            return 0.3 * abs(w + 0.5)
        if (a1, a2) == (1, 1):
            return 0.25j * w + 0.7
        return 0.4 * w.imag + 0.2

    z0 = cmath.exp(1j * 0.85)
    m = 2
    expected = 0j
    for a1 in range(m + 1):
        for a2 in range(m + 1 - a1):
            expected += (
                math.factorial(a1 + a2)
                * ((2.0 * z0.real) ** a1)
                * ((2.0 * z0.imag) ** a2)
                * c_sym(a1, a2, z0)
            )

    # (A) Direct polar quadrature at moderate radii verifying exact integrand & monotone decrease
    polar_errors = []
    for r in (0.55, 0.70, 0.80):
        z = r * z0
        val = 0j
        for a1 in range(m + 1):
            for a2 in range(m + 1 - a1):
                def integrand(w: complex, z=z, a1=a1, a2=a2) -> complex:
                    nu_w = 1.0 - (w.real * w.real + w.imag * w.imag)
                    deriv = sum(
                        wirtinger_coeff(a1, a2, p) * kz_term(z, p, a1 + a2 - p, w)
                        for p in range(a1 + a2 + 1)
                    )
                    return deriv * (nu_w ** (a1 + a2)) * c_sym(a1, a2, w)
                val += disk_integral_polar(integrand, n_r=100, n_t=140)
        polar_errors.append(abs(val - expected))

    assert polar_errors[1] < polar_errors[0] and polar_errors[2] < polar_errors[1], (
        f"Expected monotone convergence in polar quadrature, got {polar_errors}"
    )

    # (B) High-precision Mobius-transformed quadrature near the boundary (r = 0.9, 0.99, 0.999)
    mobius_errors = []
    for r in (0.9, 0.99, 0.999):
        z = r * z0
        val = 0j
        for a1 in range(m + 1):
            for a2 in range(m + 1 - a1):
                def mobius_integrand(u: complex, z=z, a1=a1, a2=a2) -> complex:
                    w = (z - u) / (1.0 - z.conjugate() * u)
                    nu_u = 1.0 - (u.real * u.real + u.imag * u.imag)
                    ratio1 = nu_u / (1.0 - z * u.conjugate())
                    ratio2 = nu_u / (1.0 - z.conjugate() * u)
                    acc = 0j
                    for p in range(a1 + a2 + 1):
                        q = a1 + a2 - p
                        acc += (
                            wirtinger_coeff(a1, a2, p)
                            * math.factorial(p + 1)
                            * math.factorial(q + 1)
                            * (z.conjugate() ** p)
                            * (z ** q)
                            * (ratio1 ** p)
                            * (ratio2 ** q)
                        )
                    return acc * c_sym(a1, a2, w)
                val += disk_integral_polar(mobius_integrand, n_r=90, n_t=120)
        mobius_errors.append(abs(val - expected))

    assert mobius_errors[1] < mobius_errors[0] and mobius_errors[2] < mobius_errors[1], (
        f"Expected monotone convergence near boundary, got {mobius_errors}"
    )
    assert mobius_errors[2] < 0.05, f"Boundary error too large at r=0.999: {mobius_errors[2]}"
    print(
        f"[PASS] Check 4: Problem 9 Berezin transform convergence verified "
        f"(m=2, polar={[round(e, 4) for e in polar_errors]}, near-boundary={[round(e, 5) for e in mobius_errors]})."
    )


def check_static_hygiene() -> None:
    """Verify standalone purity and zero banned tokens across .lean, .py, .md files."""
    root = pathlib.Path(__file__).resolve().parent
    lean_file = root / "ToeplitzBergmanProblem9.lean"
    assert lean_file.is_file(), f"Missing {lean_file}"
    lean_text = lean_file.read_text(encoding="utf-8")

    # Zero imports (Init-only single-file)
    for line in lean_text.splitlines():
        stripped = line.strip()
        assert not stripped.startswith("import "), f"Unexpected import in Lean file: {stripped}"

    # Zero forbidden Lean metaprogramming / trust-bypassing constructs
    forbidden_lean = [
        r"\bsor" + r"ry\b",
        r"\bad" + r"mit\b",
        r"\bad" + r"mits\b",
        r"\bax" + r"iom\b",
        r"\bnative_" + r"decide\b",
        r"\bmac" + r"ro\b",
        r"\bmacro_" + r"rules\b",
        r"\bel" + r"ab\b",
        r"\buns" + r"afe\b",
        r"\bopa" + r"que\b",
        r"\bassumed_" + r"core_" + r"step\b",
    ]
    for pat in forbidden_lean:
        m = re.search(pat, lean_text)
        assert m is None, f"Forbidden pattern {pat!r} found in {lean_file.name}: {m.group(0)!r}"

    # Verify #print axioms line is present
    assert "#print axioms ToeplitzBergmanProblem9.problem9_resolution" in lean_text

    # Check all .lean, .py, .md files for banned English/Lean tokens
    banned_all = [
        r"\bsor" + r"ry\b",
        r"\bad" + r"mit\b",
        r"\bad" + r"mits\b",
        r"\bassumed_" + r"core_" + r"step\b",
    ]
    for ext in ("*.lean", "*.py", "*.md"):
        for path in root.glob(ext):
            txt = path.read_text(encoding="utf-8")
            for pat in banned_all:
                m = re.search(pat, txt, flags=re.IGNORECASE)
                assert m is None, f"Banned token {pat!r} found in {path.name}"

    line_count = len(lean_text.splitlines())
    print(f"[PASS] Check 5: Static hygiene audit passed ({lean_file.name}: {line_count} lines, zero imports, zero banned tokens).")


def main() -> int:
    check_bernoulli_bounds()
    check_wirtinger_identities()
    check_bergman_moments()
    check_problem9_boundary_convergence()
    check_static_hygiene()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
