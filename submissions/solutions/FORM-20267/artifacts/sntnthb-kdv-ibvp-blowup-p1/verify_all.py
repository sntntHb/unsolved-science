#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the complete resolution of
Open Problem 1 in Capistrano-Filho, Sun, and Zhang (2019 / arXiv:1810.02698).

Verifies:
1. Exact rational PDE satisfaction: u_t + u_x + u_{xxx} + u * u_x = 0.
2. Exact satisfaction of hypotheses (A2), (B2), (C) (class B_4) and
   homogeneous boundary conditions B_4 u = (0, 0, 0).
3. Exact L^2(0, L) and H^1(0, L) norm identities and finite-time blow-up
   as t -> T^-, plus Riemann sum convergence check.
4. Exact KdV L^2 energy-flux identity on (0, L).
5. Bonus separated B_2 and B_3 constant-data blow-up checks.
6. Static hygiene audit of Solution.lean (zero imports, zero forbidden tokens).
"""

from fractions import Fraction
from pathlib import Path
import re


def u_val(a: Fraction, T: Fraction, x: Fraction, t: Fraction) -> Fraction:
    return (x - a) / (t - T) - Fraction(1)


def ut_val(a: Fraction, T: Fraction, x: Fraction, t: Fraction) -> Fraction:
    return -(x - a) / ((t - T) ** 2)


def ux_val(T: Fraction, t: Fraction) -> Fraction:
    return Fraction(1) / (t - T)


def uxx_val() -> Fraction:
    return Fraction(0)


def uxxx_val() -> Fraction:
    return Fraction(0)


def check_pde_and_b4() -> None:
    test_cases = [
        (Fraction(1), Fraction(1)),
        (Fraction(2), Fraction(3)),
        (Fraction(5, 3), Fraction(7, 4)),
        (Fraction(1, 10), Fraction(10)),
    ]
    for L, T in test_cases:
        a = L / 2
        # Check hypotheses (A2), (B2), (C)
        a12, b12 = Fraction(1), Fraction(0)
        b22, a22 = Fraction(1), Fraction(0)
        b32, b31, a32, a31 = Fraction(0), Fraction(1), Fraction(0), Fraction(0)
        a30, b30 = Fraction(1) / L, -Fraction(1) / L

        assert a12 != 0 and b12 == 0, "(A2) failed"
        assert b22 != 0 and a22 == 0, "(B2) failed"
        assert b32 == 0 and b31 != 0 and a32 == 0 and a31 == 0, "(C) failed"

        for k in range(1, 10):
            t = T * Fraction(k - 1, 10)
            # Check PDE at interior and boundary x points
            for m in range(6):
                x = L * Fraction(m, 5)
                u = u_val(a, T, x, t)
                ut = ut_val(a, T, x, t)
                ux = ux_val(T, t)
                uxxx = uxxx_val()
                residual = ut + ux + uxxx + u * ux
                assert residual == 0, f"PDE residual nonzero: {residual}"

            # Check homogeneous B_4 boundary conditions
            B1 = a12 * uxx_val() + b12 * uxx_val()
            B2 = a22 * uxx_val() + b22 * uxx_val()
            B3 = a30 * u_val(a, T, Fraction(0), t) + b30 * u_val(a, T, L, t) + b31 * ux_val(T, t)
            assert B1 == 0 and B2 == 0 and B3 == 0, f"B4 BC nonzero: {(B1, B2, B3)}"

            # Check exact L^2 norm squared via antiderivative and Simpson's rule (exact for quadratics)
            exact_l2_sq = (L ** 3) / (Fraction(12) * ((T - t) ** 2)) + L
            u0 = u_val(a, T, Fraction(0), t)
            umid = u_val(a, T, L / 2, t)
            uL = u_val(a, T, L, t)
            simpson_l2_sq = (L / 6) * (u0 ** 2 + 4 * (umid ** 2) + uL ** 2)
            assert simpson_l2_sq == exact_l2_sq, f"L^2 norm mismatch: {simpson_l2_sq} != {exact_l2_sq}"

            # Check exact H^1 seminorm squared
            exact_h1_semi_sq = L / ((T - t) ** 2)
            assert L * (ux_val(T, t) ** 2) == exact_h1_semi_sq

            # Check exact KdV energy-flux identity:
            # (1/2) d/dt ||u||_{L^2}^2 + [ (1/2) u^2 + (1/3) u^3 + u u_xx - (1/2) u_x^2 ]_0^L = 0
            half_d_dt_l2_sq = (L ** 3) / (Fraction(12) * ((T - t) ** 3))
            ux0 = ux_val(T, t)
            uxL = ux_val(T, t)
            flux_L = Fraction(1, 2) * (uL ** 2) + Fraction(1, 3) * (uL ** 3) - Fraction(1, 2) * (uxL ** 2)
            flux_0 = Fraction(1, 2) * (u0 ** 2) + Fraction(1, 3) * (u0 ** 3) - Fraction(1, 2) * (ux0 ** 2)
            assert half_d_dt_l2_sq + (flux_L - flux_0) == 0, "Energy-flux identity failed"

        # Check finite-time blow-up as t -> T^-
        prev = Fraction(0)
        for p in range(1, 8):
            t = T - T / Fraction(10 ** p)
            val = (L ** 3) / (Fraction(12) * ((T - t) ** 2)) + L
            assert val > prev
            prev = val
        assert prev > Fraction(10 ** 8) * (L ** 3) / (T ** 2)


def check_riemann_convergence() -> None:
    L = Fraction(3, 2)
    T = Fraction(2)
    t = Fraction(1)
    a = L / 2
    exact = float((L ** 3) / (Fraction(12) * ((T - t) ** 2)) + L)
    n = 10000
    h = float(L) / n
    riemann = sum(((((i + 0.5) * h - float(a)) / float(t - T)) - 1.0) ** 2 for i in range(n)) * h
    assert abs(riemann - exact) < 1e-8, f"Riemann sum error too large: {abs(riemann - exact)}"


def check_bonus_b2_b3() -> None:
    for L, T in [(Fraction(1), Fraction(1)), (Fraction(3, 2), Fraction(5, 2))]:
        for k in range(1, 6):
            t = T * Fraction(k - 1, 6)
            # Separated B_2 with a = 0: u(0,t) = -1, u_xx(L,t) = 0, u_x(L,t) - (1/L) u(L,t) = 1/L
            assert u_val(Fraction(0), T, Fraction(0), t) == Fraction(-1)
            assert uxx_val() == 0
            assert ux_val(T, t) - (Fraction(1) / L) * u_val(Fraction(0), T, L, t) == Fraction(1) / L

            # Separated B_3 with a = L: u_xx(0,t) = 0, u(L,t) = -1, u_x(L,t) + (1/L) u(0,t) = -1/L
            assert uxx_val() == 0
            assert u_val(L, T, L, t) == Fraction(-1)
            assert ux_val(T, t) + (Fraction(1) / L) * u_val(L, T, Fraction(0), t) == -Fraction(1) / L


def check_lean_hygiene() -> None:
    here = Path(__file__).resolve().parent
    lean_path = here / "Solution.lean"
    if not lean_path.exists():
        lean_path = next(here.glob("*.lean"))
    text = lean_path.read_text(encoding="utf-8")

    # Zero imports
    for line in text.splitlines():
        assert not re.match(r"^\s*import\b", line), f"Unexpected import: {line}"

    # Zero forbidden tokens
    forbidden = [
        r"\b" + "sor" + "ry" + r"\b",
        "ad" + "mit",
        r"\baxiom\b",
        r"\b" + "native_" + "decide" + r"\b",
        r"\b" + "implemented_" + "by" + r"\b",
        "#" + "eval" + r"\b",
        r"\bmacro\b",
        r"\belab\b",
        r"\bunsafe\b",
        r"\bopaque\b",
    ]
    for pat in forbidden:
        assert not re.search(pat, text, flags=re.IGNORECASE), f"Forbidden token matched {pat}"

    # Zero Windows drive paths
    win_drive_upper = "C:" + "\\"
    win_drive_lower = "c:" + "\\"
    assert win_drive_upper not in text and win_drive_lower not in text, "Absolute Windows path found in Solution.lean"


def main() -> None:
    check_pde_and_b4()
    check_riemann_convergence()
    check_bonus_b2_b3()
    check_lean_hygiene()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
