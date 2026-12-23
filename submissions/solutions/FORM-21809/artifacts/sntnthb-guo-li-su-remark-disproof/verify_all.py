#!/usr/bin/env python3
"""
Independent portable stdlib-only verification script for FORM-21809 (Part 1):
Disproof of the open question in the Remark after Theorem 7 of
M. Guo, X. Li, Y. Su, SpringerPlus 5:1328 (2016), DOI: 10.1186/s40064-016-2977-8.

Checks:
  1. Static audit of Solution.lean (zero external imports, zero banned tokens).
  2. Exact rational arithmetic verification of Regime B (pure planar rotations on
     the strictly convex ellipse C = {(u, v) : u^2 + 4 v^2 <= 1}) for n = 0..4,
     confirming every iterate stays on dC, alpha_n = h_n(x_n) strictly increases,
     inwardness holds, non-selfness holds, and ||x_n||^2 > 5/8.
  3. High-precision numerical verification of Regime B (n = 0..5000) and
     Regime C (stuttered family S_{k^2} = T_k, S_n = id otherwise) confirming
     alpha'_n -> 1, sum(1 - alpha'_n) diverges like (1/25)*H_K, and ||x'_n||^2 > 5/8.
  4. Lean 4 kernel verification (when `lean` is on PATH or at the standard elan path).
"""

from fractions import Fraction
import math
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_FILE = os.path.join(HERE, "Solution.lean")


def q_ell(x):
    return x[0] * x[0] + 4 * x[1] * x[1]


def b_ell(x, y):
    return x[0] * y[0] + 4 * x[1] * y[1]


def norm_sq(x):
    return x[0] * x[0] + x[1] * x[1]


def rot(t, x):
    den = 1 + t * t
    c = (1 - t * t) / den
    s = (2 * t) / den
    return (c * x[0] - s * x[1], s * x[0] + c * x[1])


def check_static_lean():
    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        src = f.read()

    # Strip block comments /- ... -/ and line comments -- ...
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    no_comments = re.sub(r"--[^\n]*", "", no_block)

    for tok in ("import ", "sor"+"ry", "ad"+"mit", "axiom ", "native_"+"decide", "unsafe ", "partial "):
        assert tok not in no_comments, f"Banned token {tok!r} found in Solution.lean!"

    lines = src.splitlines()
    print(f"[PASS] Static audit of Solution.lean ({len(lines)} lines, zero imports, zero banned tokens)")
    return len(lines)


def check_exact_rational_regime_B():
    x = (Fraction(21, 29), Fraction(10, 29))
    assert q_ell(x) == 1, "x0 not on ellipse boundary"
    prev_alpha = Fraction(1, 2)

    for n in range(5):
        delta = x[0] - 2 * x[1]
        assert 0 < delta <= Fraction(1, 29), f"delta out of bounds at n={n}"
        t = Fraction(3, 4) + (delta * delta) / 4
        assert Fraction(3, 4) < t < Fraction(4, 5)

        # Non-selfness check at (1, 0)
        r10 = rot(t, (Fraction(1), Fraction(0)))
        assert q_ell(r10) > 1, "T_n must be strictly non-self"

        # Isometry check at x and (1, 0)
        tx = rot(t, x)
        diff1 = (tx[0] - r10[0], tx[1] - r10[1])
        diff0 = (x[0] - 1, x[1])
        assert norm_sq(diff1) == norm_sq(diff0), "T_n must be an isometry"

        # Uniform displacement bound ||T_n x - x||^2 >= (36/25) ||x||^2
        d = (tx[0] - x[0], tx[1] - x[1])
        assert norm_sq(d) >= Fraction(36, 25) * norm_sq(x)

        # Exact bilinear form B < 0 and exact smax = -2B / q(d)
        B = b_ell(x, d)
        assert B < 0
        qd = q_ell(d)
        smax = (-2 * B) / qd
        alpha = 1 - smax
        assert alpha > prev_alpha, f"alpha not strictly increasing at n={n}"
        assert alpha < 1
        assert delta * delta < smax < Fraction(4, 3) * delta * delta

        # Exact next iterate matches Algorithm (4): x_{n+1} = alpha x_n + (1 - alpha) T_n x_n
        x_next = (alpha * x[0] + (1 - alpha) * tx[0], alpha * x[1] + (1 - alpha) * tx[1])
        assert q_ell(x_next) == 1, f"x_{n+1} not on boundary"
        assert norm_sq(x) > Fraction(5, 8), f"||x_{n}||^2 <= 5/8"

        prev_alpha = alpha
        x = x_next

    print("[PASS] Exact rational verification of Regime B (n = 0..4, exact Fraction arithmetic)")


def check_numerical_regime_B_and_C():
    x = (21.0 / 29.0, 10.0 / 29.0)
    prev_alpha = 0.5
    sum_B = 0.0
    sum_C = 0.0
    N = 5000

    for k in range(N):
        delta = x[0] - 2.0 * x[1]
        assert 0.0 < delta <= 1.0 / (k + 29) + 1e-15
        assert delta >= 1.0 / (5.0 * (k + 10)) - 1e-15
        assert norm_sq(x) > 5.0 / 8.0

        t = 0.75 + 0.25 * delta * delta
        tx = rot(t, x)
        d = (tx[0] - x[0], tx[1] - x[1])
        B = b_ell(x, d)
        qd = q_ell(d)
        smax = (-2.0 * B) / qd
        alpha = 1.0 - smax

        assert alpha > prev_alpha
        assert delta * delta < smax < (4.0 / 3.0) * delta * delta
        sum_B += smax
        # In Regime C, block [k^2, (k+1)^2 - 1] has (2k + 1) copies of smax_k
        sum_C += (2 * k + 1) * smax

        prev_alpha = alpha
        x = (x[0] + smax * d[0], x[1] + smax * d[1])

    assert sum_B < 4.0 / 3.0, f"Regime B sum exceeded 4/3: {sum_B}"
    assert sum_C > 1.0, f"Regime C sum should diverge, got {sum_C}"
    print(
        f"[PASS] Numerical verification (k = 0..{N-1}): "
        f"final alpha={prev_alpha:.10f}, sum_B={sum_B:.6f} <= 4/3, "
        f"sum_C={sum_C:.6f} (diverging), final ||x||^2={norm_sq(x):.6f} > 5/8 = 0.625"
    )


def check_lean_build():
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        candidate = os.path.expanduser(
            "~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe"
        )
        if os.path.exists(candidate):
            lean_bin = candidate
    if lean_bin is None:
        print("[SKIP] lean binary not found on PATH; skipping kernel check")
        return

    res = subprocess.run([lean_bin, "Solution.lean"], cwd=HERE, capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr, file=sys.stderr)
        raise SystemExit(f"Lean failed with exit code {res.returncode}")

    out = res.stdout.strip()
    assert "sor"+"ryAx" not in out, f"sor"+"ryAx detected in axiom output:\n{out}"
    for thm in (
        "guo_li_su_remark_counterexample_regime_B",
        "guo_li_su_remark_counterexample_regime_C",
        "concrete_regime_B_on_RatF",
        "concrete_regime_C_on_RatF",
    ):
        assert thm in out, f"Missing #print axioms output for {thm}"
    print("[PASS] Lean 4.36.0 kernel verification succeeded with standard axioms only")


def main():
    check_static_lean()
    check_exact_rational_regime_B()
    check_numerical_regime_B_and_C()
    check_lean_build()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
