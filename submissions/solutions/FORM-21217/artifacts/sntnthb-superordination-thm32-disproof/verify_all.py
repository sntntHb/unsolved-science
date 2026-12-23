#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for FORM-21217 (Part 1):
Resolution of Theorem 3.2 (Conjecture) of Siregar, Darus, and Bulboaca (JQMA 7(2), 2011).

Checks performed:
1. Exact rational arithmetic verification of every hypothesis and counterexample claim
   in Part 1 (parameters, nonvanishing phi/varphi, characterizing differential equation (6),
   Condition (4) via sum-of-squares bounds, univalence of v and V via exact SOS certificate,
   subordination u < v, and failure of U < V via exact root-exclusion certificate).
2. Independent dense numerical grid check on |z| <= 1 for Condition (4), univalence,
   and non-subordination.
3. Standalone Lean 4 compilation of Solution.lean and verification of #print axioms output.
"""

from fractions import Fraction
import cmath
import math
import os
import pathlib
import shutil
import subprocess
import sys


def cadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def csub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def cneg(x):
    return (-x[0], -x[1])


def cnsq(x):
    return x[0] * x[0] + x[1] * x[1]


def cdiv(x, y):
    n = cnsq(y)
    return cmul(x, (y[0] / n, -y[1] / n))


def verify_exact_rationals():
    print("[1/3] Exact rational arithmetic verification...")
    alpha = Fraction(1)
    beta = Fraction(1)
    gamma = Fraction(30)
    delta = Fraction(30)
    c = beta + gamma
    assert beta != 0
    assert c > 1
    assert alpha + delta == beta + gamma == Fraction(31)

    a = (Fraction(7, 10), Fraction(0))
    b = (Fraction(9, 10), Fraction(1, 5))
    M = (Fraction(13, 10), Fraction(0))
    z0 = (Fraction(-19, 20), Fraction(-1, 10))
    one = (Fraction(1), Fraction(0))

    assert cnsq(a) == Fraction(49, 100) < 1
    assert cnsq(b) == Fraction(17, 20) < 1
    assert cnsq(z0) == Fraction(365, 400) < 1

    # SOS lower bounds on |1 + a*z|^2 and |1 + b*z|^2 for |z|^2 < 1
    t_a = Fraction(7, 10)
    lb_a = (1 - t_a) - ((1 - t_a) / t_a) * cnsq(a)
    assert lb_a == Fraction(9, 100) > 0

    t_b = Fraction(14, 15)
    lb_b = (1 - t_b) - ((1 - t_b) / t_b) * cnsq(b)
    assert lb_b == Fraction(1, 168) > 0

    # Condition (4) bounds
    assert cnsq(b) / lb_b < Fraction(12 * 12)
    assert cnsq(a) / lb_a < Fraction(3 * 3)
    assert Fraction(1) - 12 - 3 == Fraction(-14) > (1 - c) / 2 == Fraction(-15)

    # Exact SOS identity for univalence: |1 + a*z|^2 - |a|^2 |1 + b*z|^2 > 0
    # Verify polynomial coefficients match identically:
    # LHS(x, y) = (1 - 49/100) + (7/5 - 49/100 * 9/5) x + (49/100 * 2/5) y + 49/100*(1 - 17/20)*(x^2 + y^2)
    c0_lhs = Fraction(1) - Fraction(49, 100)
    cx_lhs = Fraction(7, 5) - Fraction(49, 100) * Fraction(9, 5)
    cy_lhs = Fraction(49, 100) * Fraction(2, 5)
    c2_lhs = Fraction(49, 100) * (Fraction(1) - Fraction(17, 20))

    A = Fraction(13, 100)
    B = Fraction(407, 2000)
    x0 = Fraction(14, 11)
    y0 = Fraction(196, 407)
    C = Fraction(129, 40700)
    assert A > 0 and B > 0 and C > 0
    assert -A + B == c2_lhs
    assert 2 * B * x0 == cx_lhs
    assert 2 * B * y0 == cy_lhs
    assert A + B * (x0 * x0 + y0 * y0) + C == c0_lhs

    # Exact w0 = (10/13) * U(z0)
    Uz0 = cdiv(cadd(z0, cmul(a, cmul(z0, z0))), cadd(one, cmul(b, z0)))
    w0 = cdiv(Uz0, M)
    assert w0 == (Fraction(-2013, 4394), Fraction(-1370, 2197))

    # Root-exclusion certificate for P(z) = a*z^2 + (1 - b*w0)*z - w0 != 0 on U
    r1q = (Fraction(-8301, 10000), Fraction(-6509, 10000))
    r2q = (Fraction(-10093, 10000), Fraction(-2817, 10000))
    assert cnsq(r1q) > Fraction(21, 20) ** 2
    assert cnsq(r2q) > Fraction(26, 25) ** 2

    e1 = cadd(csub(one, cmul(b, w0)), cmul(a, cadd(r1q, r2q)))
    e0 = csub(cneg(w0), cmul(a, cmul(r1q, r2q)))
    assert e1 == (Fraction(1837, 109850000), Fraction(2723, 109850000))
    assert e0 == (Fraction(190647, 109850000000), Fraction(25076367, 1098500000000))

    lhs_lb = cnsq(a) * Fraction(1, 400) * Fraction(1, 625)
    rhs_ub = 2 * (cnsq(e1) + cnsq(e0))
    assert lhs_lb == Fraction(49, 25000000)
    assert rhs_ub < lhs_lb
    print(f"      Exact SOS and root-exclusion certificates verified (margin {float(lhs_lb / rhs_ub):.1f}x).")


def verify_numerical_grid():
    print("[2/3] Dense numerical grid sanity check on |z| <= 1...")
    a = 0.7 + 0j
    b = 0.9 + 0.2j
    M = 1.3
    z0 = -0.95 - 0.1j

    def U(z):
        return (z + a * z * z) / (1 + b * z)

    def phi(z):
        return (1 + b * z) / (1 + a * z)

    def phi_d(z):
        return (b - a) / ((1 + a * z) ** 2)

    min_cond4 = 1e9
    min_unival = 1e9
    N = 2000
    for k in range(N):
        z = cmath.exp(2j * math.pi * k / N)
        val = (1 + z * phi_d(z) / phi(z)).real
        if val < min_cond4:
            min_cond4 = val
        uval = abs(1 + a * z) ** 2 - abs(a) ** 2 * abs(1 + b * z) ** 2
        if uval < min_unival:
            min_unival = uval
    assert min_cond4 > -15.0
    assert min_unival > 0.0

    # Check both roots of V(z) = U(z0) lie strictly outside the closed unit disk
    w0 = U(z0) / M
    B = 1 - b * w0
    disc = cmath.sqrt(B * B + 4 * a * w0)
    r1 = (-B + disc) / (2 * a)
    r2 = (-B - disc) / (2 * a)
    assert abs(r1) > 1.04 and abs(r2) > 1.04
    print(f"      min Cond(4) = {min_cond4:.4f} > -15, min unival = {min_unival:.4f} > 0, "
          f"|r1| = {abs(r1):.4f}, |r2| = {abs(r2):.4f} > 1.")


def find_lean():
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and pathlib.Path(env_bin).is_file():
        return env_bin
    which_bin = shutil.which("lean")
    if which_bin:
        return which_bin
    home = pathlib.Path.home()
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        if cand.is_file():
            return str(cand)
    raise RuntimeError("Could not locate lean executable (set LEAN_BIN or add lean to PATH).")


def verify_lean():
    print("[3/3] Compiling Solution.lean and checking axioms...")
    here = pathlib.Path(__file__).resolve().parent
    sol = here / "Solution.lean"
    assert sol.is_file(), f"Missing {sol}"
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, str(sol)],
        capture_output=True,
        text=True,
        cwd=str(here),
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(proc.returncode)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    ax_lines = [ln.strip() for ln in proc.stdout.splitlines() if "depends on axioms:" in ln]
    assert len(ax_lines) >= 2, f"Expected >= 2 axiom reports, got: {proc.stdout}"
    for ln in ax_lines:
        print("     ", ln)
        bracket = ln.split("[", 1)[1].rsplit("]", 1)[0].strip()
        if bracket:
            used = {tok.strip() for tok in bracket.split(",") if tok.strip()}
            extra = used - allowed
            assert not extra, f"Disallowed axioms detected: {extra}"


def main():
    verify_exact_rationals()
    verify_numerical_grid()
    verify_lean()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
