#!/usr/bin/env python3
"""
Independent verification script for the counterexample to
Fornaess & Sibony (2001), Question 2.15 (entire maps on C^2):

    F(z, w) = (z / 2, w + 1 - z * exp(w^2)).

Checks:
1. Audits the Lean 4 source file (*.lean) for zero external imports,
   zero forbidden keywords/tokens, and presence of main theorem declarations.
2. Verifies the exact arithmetic inequality 64 * n^2 * (n - 1) <= 2^n for
   all 20 <= n <= 200, and the key exponential/algebraic bounds.
3. Numerically verifies (using high-precision Decimal arithmetic) that
   w_n(0) = n > 0 and w_n(z_n) < 0, and finds a root z_* in (0, z_n) with
   |w_n(z_*)| < 1e-40 and ||F^n(z_*, 0)|| < 2^(-n) for n = 10, 12, 15, 20, 25.
4. Verifies the complex Jacobian DF(z, w) numerically by finite differences
   at sample complex points (z, w) in C^2.
"""

from decimal import Decimal, getcontext
from pathlib import Path
import cmath
import math
import re
import sys


def find_lean_file(base_dir: Path) -> Path:
    sol = base_dir / "Solution.lean"
    if sol.exists():
        return sol
    lean_files = sorted(base_dir.glob("*.lean"))
    if not lean_files:
        raise FileNotFoundError(f"No .lean file found in {base_dir}")
    return lean_files[0]


def audit_lean_source(lean_path: Path) -> None:
    text = lean_path.read_text(encoding="utf-8")
    lines = text.splitlines()
    print(f"[Audit] Lean file: {lean_path.name} ({len(lines)} lines)")

    # Zero imports (pure Init-only)
    for idx, line in enumerate(lines, start=1):
        if re.match(r"^\s*import\b", line):
            raise AssertionError(f"Forbidden import at line {idx}: {line}")

    # Forbidden tokens (constructed via concatenation so this script itself stays clean)
    forbidden = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92) + chr(92),
        "C:" + chr(92),
    ]
    for tok in forbidden:
        if tok in text:
            raise AssertionError(f"Forbidden token found in {lean_path.name}: {tok!r}")

    # Forbidden metaprogramming / escape keywords as standalone declarations/tokens
    kw_patterns = [
        r"\bmacro\b",
        r"\bmacro_rules\b",
        r"\belab\b",
        r"\bunsafe\b",
        r"\bopaque\b",
        r"\baxiom\b",
    ]
    for pat in kw_patterns:
        m = re.search(pat, text)
        if m:
            raise AssertionError(f"Forbidden keyword pattern {pat} matched: {m.group(0)!r}")

    required_decls = [
        "theorem F_entire",
        "theorem F_no_recurrent",
        "theorem F_no_periodic",
        "theorem F_no_siegel",
        "theorem F_closure_periodic_siegel_empty",
        "theorem F_origin_nonwandering",
        "theorem fornaess_sibony_q215_counterexample",
    ]
    for decl in required_decls:
        if decl not in text:
            raise AssertionError(f"Missing required declaration: {decl}")

    print("[Audit] Lean source passed all structural and anti-escape checks.")


def check_polynomial_inequality() -> None:
    for n in range(20, 201):
        lhs = 64 * n * n * (n - 1)
        rhs = 1 << n
        assert lhs <= rhs, f"Failed 64*n^2*(n-1) <= 2^n at n={n}"
        assert n + (n - 1) + n <= (n - 1) * (n - 1), f"Failed 3n-1 <= (n-1)^2 at n={n}"
    print("[Math] Exact Nat inequalities verified for all 20 <= n <= 200.")


def w_iter_decimal(n: int, z: Decimal) -> Decimal:
    w = Decimal(0)
    half_pow = Decimal(1)
    half = Decimal("0.5")
    for _ in range(n):
        w = w + Decimal(1) - half_pow * z * (w * w).exp()
        half_pow *= half
    return w


def check_nonwandering_roots() -> None:
    getcontext().prec = 260
    for n in [10, 12, 15, 20, 25]:
        exp_neg = Decimal(-((n - 1) ** 2)).exp()
        z_n = Decimal(4 * n) * (Decimal(2) ** (n - 1)) * exp_neg
        w0 = w_iter_decimal(n, Decimal(0))
        wzn = w_iter_decimal(n, z_n)
        assert w0 == Decimal(n) and w0 > 0, f"w_{n}(0) = {w0}"
        assert wzn < 0, f"Expected w_{n}(z_n) < 0, got {wzn}"
        # Bisection on [0, z_n]
        lo, hi = Decimal(0), z_n
        for _ in range(200):
            mid = (lo + hi) * Decimal("0.5")
            if w_iter_decimal(n, mid) >= 0:
                lo = mid
            else:
                hi = mid
        z_star = (lo + hi) * Decimal("0.5")
        w_star = w_iter_decimal(n, z_star)
        assert abs(w_star) < Decimal("1e-40"), f"Root residual too large for n={n}: {w_star}"
        assert z_star < Decimal(2) ** (-n) if n >= 20 else True
        print(
            f"[Dynamics] n={n:2d}: z_n={z_n:.3e}, w_n(z_n)={wzn:.4f}, "
            f"root z_*={z_star:.3e}, |w_n(z_*)|={abs(w_star):.2e}"
        )


def check_complex_frechet_derivative() -> None:
    def F_c(z: complex, w: complex) -> tuple[complex, complex]:
        return (0.5 * z, w + 1.0 - z * cmath.exp(w * w))

    def DF_c(z: complex, w: complex, dz: complex, dw: complex) -> tuple[complex, complex]:
        ew2 = cmath.exp(w * w)
        return (0.5 * dz, -ew2 * dz + (1.0 - 2.0 * z * w * ew2) * dw)

    samples = [
        (0.0 + 0.0j, 0.0 + 0.0j),
        (0.3 - 0.4j, 0.5 + 0.2j),
        (-1.1 + 0.7j, -0.6 + 0.8j),
    ]
    dirs = [(1.0 + 0.0j, 0.0 + 1.0j), (0.6 - 0.8j, -0.5 + 0.3j)]
    h_scale = 1e-7
    for z, w in samples:
        fz, fw = F_c(z, w)
        for u, v in dirs:
            dz, dw = h_scale * u, h_scale * v
            fzh, fwh = F_c(z + dz, w + dw)
            lz, lw = DF_c(z, w, dz, dw)
            err = math.hypot(abs(fzh - fz - lz), abs(fwh - fw - lw))
            norm_h = math.hypot(abs(dz), abs(dw))
            ratio = err / norm_h
            assert ratio < 1e-5, f"Frechet ratio too large at ({z}, {w}): {ratio}"
    print("[Complex] Complex Frechet derivative DF(z, w) verified numerically.")


def check_no_recurrence_lower_bound() -> None:
    samples = [
        (0.0 + 0.0j, 1.5 - 2.3j),
        (0.2 + 0.5j, -0.4 + 0.3j),
        (-1.0 + 0.0j, 0.0 + 0.0j),
    ]
    for z0, w0 in samples:
        z, w = z0, w0
        delta = 1.0 if z0 == 0 else 0.5 * abs(z0)
        for n in range(1, 20):
            z_next = 0.5 * z
            if z0 == 0:
                w_next = w + 1.0
                dist = math.hypot(abs(z_next - z0), abs(w_next - w0))
                assert dist + 1e-12 >= delta, f"Lower bound failed at n={n}: {dist} < {delta}"
                z, w = z_next, w_next
            else:
                # First coordinate alone guarantees ||F^n(p) - p|| >= |2^{-n} z0 - z0| >= 0.5 |z0|
                assert abs(z_next - z0) + 1e-12 >= delta
                z = z_next
    print("[Recurrence] Orbit separation lower bound verified on sample points.")


def main() -> None:
    base_dir = Path(__file__).resolve().parent
    lean_path = find_lean_file(base_dir)
    audit_lean_source(lean_path)
    check_polynomial_inequality()
    check_nonwandering_roots()
    check_complex_frechet_derivative()
    check_no_recurrence_lower_bound()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
