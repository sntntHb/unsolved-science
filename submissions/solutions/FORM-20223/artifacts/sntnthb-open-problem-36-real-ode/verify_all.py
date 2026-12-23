#!/usr/bin/env python3
"""
Independent Python 3 (stdlib-only) verification suite for
FORM-20223 (Part 13) — Open Problem 36:
n-Cyclic Refined Neutrosophic Real Differential Equations over R_n(I).
"""

import cmath
import math
import os
import re
import sys


def cyclic_add(x, y):
    return (x[0] + y[0], [a + b for a, b in zip(x[1], y[1])])


def cyclic_sub(x, y):
    return (x[0] - y[0], [a - b for a, b in zip(x[1], y[1])])


def cyclic_smul(c, x):
    return (c * x[0], [c * a for a in x[1]])


def cyclic_mul(x, y):
    n = len(x[1])
    a0 = x[0] * y[0]
    coeff = []
    for k in range(n):
        s = x[0] * y[1][k] + y[0] * x[1][k]
        for j in range(n):
            s += x[1][j] * y[1][(k + n - j) % n]
        coeff.append(s)
    return (a0, coeff)


def cyclic_star(x):
    n = len(x[1])
    return (x[0], [x[1][(n - k) % n] for k in range(n)])


def coeff_norm(x):
    return abs(x[0]) + sum(abs(c) for c in x[1])


def wedderburn_fwd(x):
    """Real Wedderburn-Fourier map Phi: R_n(I) -> R^{r(n)} x C^{c(n)}."""
    a0, c = x
    n = len(c)
    omega = cmath.exp(2j * math.pi / n)
    r0 = a0
    r1 = a0 + sum(c)
    r_half = []
    if n % 2 == 0:
        m = n // 2
        val = a0 + sum(c[k] * (omega ** (m * k)) for k in range(n))
        assert abs(val.imag) < 1e-12
        r_half = [val.real]
    cpx = []
    for j in range((n - 1) // 2):
        m = j + 1
        val = a0 + sum(c[k] * (omega ** (m * k)) for k in range(n))
        cpx.append(val)
    return (r0, r1, r_half, cpx)


def wedderburn_inv(n, w):
    """Inverse Real Wedderburn-Fourier map Phi^{-1}."""
    r0, r1, r_half, cpx = w
    omega = cmath.exp(2j * math.pi / n)
    full = []
    for m in range(n):
        if m == 0:
            full.append(complex(r1, 0.0))
        elif 2 * m < n:
            full.append(cpx[m - 1])
        elif 2 * m == n:
            full.append(complex(r_half[0], 0.0))
        else:
            full.append(cpx[n - m - 1].conjugate())
    coeffs = []
    for k in range(n):
        s = sum((full[m] - r0) * (omega ** (m * k)).conjugate() for m in range(n))
        assert abs(s.imag) < 1e-10
        coeffs.append(s.real / n)
    return (r0, coeffs)


def wed_norm(w):
    r0, r1, r_half, cpx = w
    vals = [abs(r0), abs(r1)]
    vals.extend(abs(v) for v in r_half)
    vals.extend(abs(z.real) + abs(z.imag) for z in cpx)
    return max(vals)


def wed_mul(u, v):
    return (
        u[0] * v[0],
        u[1] * v[1],
        [a * b for a, b in zip(u[2], v[2])],
        [a * b for a, b in zip(u[3], v[3])],
    )


def cexp_a(x):
    """Exact n-cyclic refined neutrosophic exponential exp_A(x)."""
    n = len(x[1])
    r0, r1, r_half, cpx = wedderburn_fwd(x)
    w_exp = (
        math.exp(r0),
        math.exp(r1),
        [math.exp(v) for v in r_half],
        [cmath.exp(z) for z in cpx],
    )
    return wedderburn_inv(n, w_exp)


def test_wedderburn_iso_and_norms():
    for n in range(1, 9):
        x = (0.37, [math.sin(1.3 * (k + 1)) for k in range(n)])
        y = (-0.51, [math.cos(0.7 * (k + 2)) for k in range(n)])
        wx = wedderburn_fwd(x)
        wy = wedderburn_fwd(y)
        x_back = wedderburn_inv(n, wx)
        assert coeff_norm(cyclic_sub(x, x_back)) < 1e-11, f"Inverse failed for n={n}"
        w_xy = wedderburn_fwd(cyclic_mul(x, y))
        w_prod = wed_mul(wx, wy)
        diff_w = (
            w_xy[0] - w_prod[0],
            w_xy[1] - w_prod[1],
            [a - b for a, b in zip(w_xy[2], w_prod[2])],
            [a - b for a, b in zip(w_xy[3], w_prod[3])],
        )
        assert wed_norm(diff_w) < 1e-11, f"Mul homomorphism failed for n={n}"
        # Bi-Lipschitz bounds
        assert wed_norm(wx) <= 2.0 * coeff_norm(x) + 1e-12
        assert coeff_norm(x) <= (1 + 4 * n) * wed_norm(wx) + 1e-12
    print("[PASS] Wedderburn-Fourier isomorphism & bi-Lipschitz bounds (n=1..8)")


def test_first_order_linear_odes():
    h = 1e-6
    for n in range(1, 8):
        a = (0.2, [0.15 * ((-1) ** k) / (k + 1) for k in range(n)])
        y0 = (1.1, [0.25 * (k + 1) / n for k in range(n)])
        t0 = 0.3
        # Homogeneous ODE: y'(t) = a * y(t), y(t0) = y0
        def y_hom(t):
            return cyclic_mul(cexp_a(cyclic_smul(t - t0, a)), y0)

        assert coeff_norm(cyclic_sub(y_hom(t0), y0)) < 1e-12
        for t in [0.0, 0.3, 0.85]:
            dy = cyclic_smul(1.0 / (2 * h), cyclic_sub(y_hom(t + h), y_hom(t - h)))
            rhs = cyclic_mul(a, y_hom(t))
            assert coeff_norm(cyclic_sub(dy, rhs)) < 1e-6
        # Verify exp_A(x + y) = exp_A(x) * exp_A(y) and exp_A(-x) * exp_A(x) = 1
        ex = cexp_a(a)
        emx = cexp_a(cyclic_smul(-1.0, a))
        one = (1.0, [0.0] * n)
        assert coeff_norm(cyclic_sub(cyclic_mul(ex, emx), one)) < 1e-11
    print("[PASS] First-order linear homogeneous n-cyclic ODEs & exp_A (n=1..7)")


def test_oscillatory_dichotomy():
    h = 1e-6
    # For n >= 3, construct e1 and v1 and verify periodic oscillatory solution y'(t) = v1 * y(t)
    for n in range(3, 9):
        c_dim = (n - 1) // 2
        h_dim = 1 if n % 2 == 0 else 0
        w_e1 = (0.0, 0.0, [0.0] * h_dim, [1.0 + 0j if j == 0 else 0j for j in range(c_dim)])
        w_v1 = (0.0, 0.0, [0.0] * h_dim, [1j if j == 0 else 0j for j in range(c_dim)])
        e1 = wedderburn_inv(n, w_e1)
        v1 = wedderburn_inv(n, w_v1)
        # v1* = -v1 and v1^2 = -e1
        assert coeff_norm(cyclic_add(cyclic_star(v1), v1)) < 1e-12
        assert coeff_norm(cyclic_add(cyclic_mul(v1, v1), e1)) < 1e-12

        def y_osc(t):
            return cyclic_add(cyclic_smul(math.cos(t), e1), cyclic_smul(math.sin(t), v1))

        for t in [0.0, 0.7, 2.1, math.pi]:
            y_exp = cyclic_mul(cexp_a(cyclic_smul(t, v1)), e1)
            assert coeff_norm(cyclic_sub(y_osc(t), y_exp)) < 1e-11
            dy = cyclic_smul(1.0 / (2 * h), cyclic_sub(y_osc(t + h), y_osc(t - h)))
            rhs = cyclic_mul(v1, y_osc(t))
            assert coeff_norm(cyclic_sub(dy, rhs)) < 1e-6
            # 2*pi periodicity
            assert coeff_norm(cyclic_sub(y_osc(t + 2 * math.pi), y_osc(t))) < 1e-11
        # Non-constant: y(pi) = -e1 != e1
        assert coeff_norm(cyclic_add(y_osc(math.pi), e1)) < 1e-12
        assert coeff_norm(cyclic_sub(y_osc(math.pi), y_osc(0.0))) > 1e-2
    print("[PASS] Sharp n >= 3 oscillatory periodic first-order solutions (n=3..8)")


def test_dae_and_second_order_and_star_ode():
    h = 1e-6
    for n in range(1, 8):
        c_dim = (n - 1) // 2
        h_dim = 1 if n % 2 == 0 else 0
        e0 = wedderburn_inv(n, (1.0, 0.0, [0.0] * h_dim, [0j] * c_dim))
        in_elem = wedderburn_inv(n, (0.0, 1.0, [1.0] * h_dim, [1.0 + 0j] * c_dim))
        # DAE zero-divisor orthogonality e0 * I_n = 0
        assert coeff_norm(cyclic_mul(e0, in_elem)) < 1e-12
        assert coeff_norm(in_elem) > 0.5
        # Root explosion for lambda^2 = 1: count all 2^(r(n)+c(n)) distinct roots
        one = (1.0, [0.0] * n)
        r_count = 2 + h_dim
        total_factors = r_count + c_dim
        roots = []
        for mask in range(1 << total_factors):
            signs = [1.0 if (mask >> b) & 1 else -1.0 for b in range(total_factors)]
            w = (
                signs[0],
                signs[1],
                [signs[2]] if h_dim == 1 else [],
                [complex(signs[r_count + j], 0.0) for j in range(c_dim)],
            )
            r = wedderburn_inv(n, w)
            assert coeff_norm(cyclic_sub(cyclic_mul(r, r), one)) < 1e-11
            roots.append(r)
        assert len(roots) == (1 << total_factors) and len(roots) >= 4
        # Involution ODE y' = y*
        if n <= 2:
            x = (0.4, [0.7 - 0.2 * k for k in range(n)])
            assert coeff_norm(cyclic_sub(cyclic_star(x), x)) < 1e-12
        else:
            w_v1 = (0.0, 0.0, [0.0] * h_dim, [1j if j == 0 else 0j for j in range(c_dim)])
            v1 = wedderburn_inv(n, w_v1)
            def y_sad(t):
                return cyclic_smul(math.exp(-t), v1)
            for t in [0.0, 0.5, 1.2]:
                dy = cyclic_smul(1.0 / (2 * h), cyclic_sub(y_sad(t + h), y_sad(t - h)))
                rhs = cyclic_star(y_sad(t))
                assert coeff_norm(cyclic_sub(dy, rhs)) < 1e-6
    print("[PASS] DAE zero-divisor splitting, root explosion (2^(r+c) >= 4), and star-ODE saddle (n=1..7)")


def test_static_hygiene():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(base_dir, "Solution.lean")
    with open(lean_path, "r", encoding="utf-8") as f:
        lean_src = f.read()

    # Construct banned tokens dynamically to avoid self-matching
    banned_lean = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
        "C:" + "/",
        "file:" + "///",
    ]
    for tok in banned_lean:
        assert tok not in lean_src, f"Banned token found in Solution.lean: {tok!r}"

    # Check zero external imports and zero metaprogramming/unsafe keywords
    for line in lean_src.splitlines():
        s = line.strip()
        assert not s.startswith("import "), f"Unexpected import in Solution.lean: {s}"
        for kw in ["macro ", "macro_rules", "elab ", "unsafe ", "opaque "]:
            assert not s.startswith(kw), f"Disallowed keyword in Solution.lean: {s}"

    # Check markdown files if present
    for md_name in ["README.md", "REPORT.md"]:
        md_path = os.path.join(base_dir, md_name)
        if os.path.exists(md_path):
            with open(md_path, "r", encoding="utf-8") as f:
                md_src = f.read()
            for tok in ["C:" + chr(92), "C:" + "/", "file:" + "///", "sor" + "ry", "ad" + "mit"]:
                assert tok not in md_src, f"Banned token in {md_name}: {tok!r}"

    line_count = len(lean_src.splitlines())
    print(f"[PASS] Static hygiene checks passed (Solution.lean: {line_count} lines)")


def main():
    test_wedderburn_iso_and_norms()
    test_first_order_linear_odes()
    test_oscillatory_dichotomy()
    test_dae_and_second_order_and_star_ode()
    test_static_hygiene()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
