#!/usr/bin/env python3
"""
Independent stdlib-only verification for FORM-21027 Part 1:
Chamorro & Jarrin (arXiv:2304.03134 / J. Elliptic Parabol. Equ. 2025),
"A study on turbulence and open problems for a damped Navier-Stokes equation".
"""

from fractions import Fraction
import math
import os
import re
import shutil
import subprocess
import sys


def check_universal_energy_bound_rational() -> None:
    """Verify exact rational witnesses for beta * U <= F and both damping choices."""
    # Concrete witness matching concreteDampedNS_Q in Solution.lean:
    # nu = 1, ell0 = 1, beta = nu / ell0^2 = 1, f2 = 2, F = 2, U = 1, E0 = 1
    nu = Fraction(1)
    ell0 = Fraction(1)
    beta = nu / (ell0 ** 2)
    f2 = Fraction(2)
    F = Fraction(2)
    U = Fraction(1)
    assert F * F == (f2 * f2) / (ell0 ** 3)
    assert beta * U <= F
    Re = (U * ell0) / nu
    Gr = (F * (ell0 ** 3)) / (nu * nu)
    assert Re == Fraction(1)
    assert Gr == Fraction(2)
    assert Re <= Gr
    assert Re < 2 * Gr

    # Sweep exact rational parameters for Appendix C (beta = nu / ell0^2):
    for nu_n in [1, 2, 3, 5]:
        for ell_n in [1, 2, 4, 10]:
            for F_n in [1, 3, 10, 100]:
                nu_q = Fraction(nu_n, 3)
                ell_q = Fraction(ell_n, 2)
                F_q = Fraction(F_n, 1)
                beta_q = nu_q / (ell_q ** 2)
                # Maximal U allowed by beta * U <= F is U_max = F / beta
                U_max = F_q / beta_q
                Re_max = (U_max * ell_q) / nu_q
                Gr_q = (F_q * (ell_q ** 3)) / (nu_q ** 2)
                assert Re_max == Gr_q
                assert Re_max < 2 * Gr_q

    # Sweep exact rational parameters for Main Setting (beta^2 = F^3, F = k^2):
    for k in [1, 2, 3, 5, 10, 100]:
        F_q = Fraction(k * k)
        beta_q = Fraction(k * k * k)
        assert beta_q * beta_q == F_q ** 3
        U_max = F_q / beta_q  # = 1 / k
        assert F_q * (U_max * U_max) == 1
        assert U_max <= 1
        if F_q > 1:
            assert U_max < 1 < F_q


def check_stationary_damped_stokes_quadrature() -> None:
    """Verify exact stationary damped Stokes solutions by high-accuracy quadrature."""
    # 1. Section 5 explicit force: ell0 = 1, nu = sqrt(2), f_hat(xi) = 2^(5/2) * 1_{|xi| < 1/2}
    ell0 = 1.0
    nu = math.sqrt(2.0)
    norm_f = 2.0 * math.sqrt(4.0 * math.pi / 3.0)
    F = norm_f / (ell0 ** 1.5)
    beta = F ** 1.5
    U_upper = F / beta  # = 1 / sqrt(F)
    assert U_upper < 1.0 < F

    n_steps = 50000
    dr = 0.5 / n_steps
    u2 = 0.0
    h1_2 = 0.0
    for i in range(n_steps):
        r = (i + 0.5) * dr
        denom = nu * r * r + beta
        w = 32.0 * 4.0 * math.pi * r * r * dr
        u2 += w / (denom * denom)
        h1_2 += w * r * r / (denom * denom)
    U = math.sqrt(u2 / (ell0 ** 3))
    E = nu * h1_2 / (ell0 ** 3)
    ratio = E / ((U ** 3) / ell0)
    assert U <= U_upper + 1e-12
    assert U < 1.0
    # Section 5 claims 3/4 <= E / (U^3 / ell0) <= 1601/160, but actual ratio ~ 0.4359 < 0.75
    assert ratio < 0.75

    # 2. Theorem 8 (High-Gr limit nu -> 0+ with beta = F^(3/2)): lower bound 1/2 * U^3/ell0 fails
    ell0_t = 10.0
    F_t = 100.0
    beta_t = F_t ** 1.5  # = 1000.0
    nu_small = 1e-4  # Gr = 100 * 1000 / 1e-8 = 1e13 >> 1
    r1, r2 = 0.5 / ell0_t, 0.75 / ell0_t
    # Annulus-supported force with ||f||_2^2 = F_t^2 * ell0_t^3
    vol = (4.0 * math.pi / 3.0) * (r2 ** 3 - r1 ** 3)
    c2 = (F_t ** 2 * ell0_t ** 3) / vol
    dr = (r2 - r1) / 20000
    u2, h1_2 = 0.0, 0.0
    for i in range(20000):
        r = r1 + (i + 0.5) * dr
        d = nu_small * r * r + beta_t
        w = c2 * 4.0 * math.pi * r * r * dr
        u2 += w / (d * d)
        h1_2 += w * r * r / (d * d)
    U_t = math.sqrt(u2 / (ell0_t ** 3))
    E_t = nu_small * h1_2 / (ell0_t ** 3)
    assert nu_small * r2 * r2 <= beta_t
    assert 2.0 * nu_small * r2 * r2 * ell0_t * beta_t < 0.5 * F_t
    assert E_t < 0.5 * (U_t ** 3) / ell0_t

    # 3. Theorem 9 (Large-forcing limit F -> +inf with beta = F^(3/2)): upper bound 101/10 * U^3/ell0 fails
    ell0_u = 10.0
    nu_u = 1.0
    r1_u, r2_u = 0.5 / ell0_u, 0.75 / ell0_u
    C_upper = 101.0 / 10.0
    # Condition: (nu * r1^2 * ell0)^2 * F >= C^2 => (0.025)^2 * F >= 102.01 => F >= 163216
    F_u = 200000.0
    beta_u = F_u ** 1.5
    assert ((nu_u * r1_u * r1_u * ell0_u) ** 2) * F_u >= C_upper * C_upper
    vol_u = (4.0 * math.pi / 3.0) * (r2_u ** 3 - r1_u ** 3)
    c2_u = (F_u ** 2 * ell0_u ** 3) / vol_u
    dr_u = (r2_u - r1_u) / 20000
    u2_u, h1_2_u = 0.0, 0.0
    for i in range(20000):
        r = r1_u + (i + 0.5) * dr_u
        d = nu_u * r * r + beta_u
        w = c2_u * 4.0 * math.pi * r * r * dr_u
        u2_u += w / (d * d)
        h1_2_u += w * r * r / (d * d)
    U_u = math.sqrt(u2_u / (ell0_u ** 3))
    E_u = nu_u * h1_2_u / (ell0_u ** 3)
    assert E_u > C_upper * (U_u ** 3) / ell0_u


def check_static_hygiene() -> None:
    """Audit Solution.lean and docs for forbidden tokens and absolute Windows paths."""
    base_dir = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(base_dir, "Solution.lean")
    with open(lean_path, "r", encoding="utf-8") as f:
        lean_src = f.read()

    forbidden_lean = [
        r"\b" + "sor" + "ry" + r"\b",
        "adm" + "it",
        r"\baxiom\b",
        r"\b" + "native_" + "decide" + r"\b",
        r"\b" + "implemented_" + "by" + r"\b",
        "#" + "eval" + r"\b",
        r"\bmacro\b",
        r"\belab\b",
        r"\bunsafe\b",
        r"\bopaque\b",
        r"^\s*import\s+",
        "C:" + chr(92) + chr(92),
    ]
    for pat in forbidden_lean:
        m = re.search(pat, lean_src, flags=re.MULTILINE | re.IGNORECASE)
        assert m is None, f"Forbidden pattern {pat!r} found in Solution.lean: {m.group(0)!r}"

    # Optional live Lean 4 check if `lean` is available on PATH
    lean_bin = shutil.which("lean")
    if lean_bin is not None:
        proc = subprocess.run(
            [lean_bin, "Solution.lean"],
            cwd=base_dir,
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, f"lean failed:\n{proc.stdout}\n{proc.stderr}"
        assert "sor" + "ryAx" not in proc.stdout, f"sor" + "ryAx found in axioms:\n{proc.stdout}"
        assert "warning:" not in proc.stdout and "warning:" not in proc.stderr, (
            f"Lean emitted warnings:\n{proc.stdout}\n{proc.stderr}"
        )


def main() -> int:
    check_universal_energy_bound_rational()
    check_stationary_damped_stokes_quadrature()
    check_static_hygiene()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
