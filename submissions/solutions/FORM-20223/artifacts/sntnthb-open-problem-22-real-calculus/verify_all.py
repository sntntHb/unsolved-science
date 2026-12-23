#!/usr/bin/env python3
"""
Independent Python 3 (stdlib-only) verification suite for Open Problem 22 (FORM-20223):
Continuous, Differentiable, and Integrable Functions on the n-Cyclic Refined
Neutrosophic Real Ring R_n(I) for all n >= 1.

Verifies:
1. Real Wedderburn-Fourier isomorphism R_n(I) ~= R^{r(n)} x C^{floor((n-1)/2)}
   and bi-Lipschitz norm equivalence for n = 1..8.
2. Sharp n >= 3 Real AH-isometry obstruction (j^2 + e^2 = 0 with e != 0).
3. Continuity, A-differentiability (Leibniz, power, chain rules), Cauchy-Riemann
   equations on complex factors, and n <= 2 vs n >= 3 separation for star(x).
4. Riemann integrability, Path FTC, and exact unit-square contour integral
   oint_square x* dx = 2 v_1 != 0 for n = 3..8.
5. Static hygiene audit of Solution.lean and deliverables.
"""

import cmath
import math
import os
import random
import re
import sys

TOL = 1e-9


def cyclic_add(x, y):
    a0, ac = x
    b0, bc = y
    return (a0 + b0, [a + b for a, b in zip(ac, bc)])


def cyclic_sub(x, y):
    a0, ac = x
    b0, bc = y
    return (a0 - b0, [a - b for a, b in zip(ac, bc)])


def cyclic_smul(r, x):
    a0, ac = x
    return (r * a0, [r * a for a in ac])


def cyclic_mul(x, y):
    a0, ac = x
    b0, bc = y
    n = len(ac)
    c0 = a0 * b0
    cc = []
    for r in range(n):
        conv = sum(ac[j] * bc[(r + (n - j)) % n] for j in range(n))
        cc.append(a0 * bc[r] + b0 * ac[r] + conv)
    return (c0, cc)


def cyclic_star(x):
    a0, ac = x
    n = len(ac)
    return (a0, [ac[(n - k) % n] for k in range(n)])


def coeff_norm(x):
    a0, ac = x
    return abs(a0) + sum(abs(a) for a in ac)


def cpx_norm1(z):
    return abs(z.real) + abs(z.imag)


def chi_m(n, m, x):
    a0, ac = x
    w = cmath.exp(2j * math.pi / n)
    return complex(a0, 0.0) + sum(ac[k] * (w ** (m * k)) for k in range(n))


def wedderburn(n, x):
    r0 = x[0]
    r1 = chi_m(n, 0, x).real
    rhalf = chi_m(n, n // 2, x).real if n % 2 == 0 else None
    cpx = [chi_m(n, j + 1, x) for j in range((n - 1) // 2)]
    return (r0, r1, rhalf, cpx)


def wed_lift(n, w, m):
    r0, r1, rhalf, cpx = w
    if m == 0:
        return complex(r1, 0.0)
    if 2 * m < n:
        return cpx[m - 1]
    if 2 * m == n:
        return complex(rhalf, 0.0)
    return cpx[n - m - 1].conjugate()


def inv_wedderburn(n, w):
    r0, _, _, _ = w
    wconj = cmath.exp(-2j * math.pi / n)
    ac = []
    for k in range(n):
        val = (1.0 / n) * sum((wed_lift(n, w, m) - r0) * (wconj ** (m * k)) for m in range(n))
        assert abs(val.imag) < TOL, f"Non-real inverse DFT coordinate: {val}"
        ac.append(val.real)
    return (r0, ac)


def wed_norm(w):
    r0, r1, rhalf, cpx = w
    vals = [abs(r0), abs(r1)]
    if rhalf is not None:
        vals.append(abs(rhalf))
    vals.extend(cpx_norm1(z) for z in cpx)
    return max(vals)


def wed_mul(u, v):
    r0 = u[0] * v[0]
    r1 = u[1] * v[1]
    rhalf = None if u[2] is None else u[2] * v[2]
    cpx = [a * b for a, b in zip(u[3], v[3])]
    return (r0, r1, rhalf, cpx)


def test_wedderburn_and_obstruction():
    rng = random.Random(20223)
    for n in range(1, 9):
        for _ in range(10):
            x = (rng.uniform(-3, 3), [rng.uniform(-3, 3) for _ in range(n)])
            y = (rng.uniform(-3, 3), [rng.uniform(-3, 3) for _ in range(n)])
            wx = wedderburn(n, x)
            wy = wedderburn(n, y)

            # Round-trip
            x_rec = inv_wedderburn(n, wx)
            assert coeff_norm(cyclic_sub(x, x_rec)) < TOL

            # Multiplication homomorphism
            wxy = wedderburn(n, cyclic_mul(x, y))
            w_prod = wed_mul(wx, wy)
            assert abs(wxy[0] - w_prod[0]) < TOL
            assert abs(wxy[1] - w_prod[1]) < TOL
            if n % 2 == 0:
                assert abs(wxy[2] - w_prod[2]) < TOL
            for a, b in zip(wxy[3], w_prod[3]):
                assert abs(a - b) < TOL

            # Submultiplicativity & bi-Lipschitz equivalence
            assert coeff_norm(cyclic_mul(x, y)) <= coeff_norm(x) * coeff_norm(y) + TOL
            assert wed_norm(wx) <= 2.0 * coeff_norm(x) + TOL
            assert coeff_norm(x) <= (1.0 + 4.0 * n) * wed_norm(wx) + TOL

        # Check n <= 2 vs n >= 3 behavior
        if n <= 2:
            x = (1.5, [0.7 * (k + 1) for k in range(n)])
            assert coeff_norm(cyclic_sub(cyclic_star(x), x)) < TOL
        else:
            c_cnt = (n - 1) // 2
            eW = (0.0, 0.0, 0.0 if n % 2 == 0 else None, [1.0 + 0j if j == 0 else 0j for j in range(c_cnt)])
            jW = (0.0, 0.0, 0.0 if n % 2 == 0 else None, [1j if j == 0 else 0j for j in range(c_cnt)])
            e = inv_wedderburn(n, eW)
            j = inv_wedderburn(n, jW)
            assert coeff_norm(e) > 1e-6
            assert coeff_norm(cyclic_add(cyclic_mul(j, j), cyclic_mul(e, e))) < TOL
    print("[PASS] Real Wedderburn-Fourier isomorphism, bi-Lipschitz norm bounds, and n >= 3 AH obstruction (n=1..8)")


def test_differentiability_and_cauchy_riemann():
    rng = random.Random(42)
    h_step = 1e-6
    for n in range(1, 9):
        x0 = (rng.uniform(-2, 2), [rng.uniform(-2, 2) for _ in range(n)])
        # Polynomial f(x) = x^3 has A-derivative f'(x) = 3 x^2
        def f_cube(x):
            return cyclic_mul(cyclic_mul(x, x), x)

        df_x0 = cyclic_smul(3.0, cyclic_mul(x0, x0))
        for _ in range(5):
            h = (rng.uniform(-h_step, h_step), [rng.uniform(-h_step, h_step) for _ in range(n)])
            rem = cyclic_sub(cyclic_sub(f_cube(cyclic_add(x0, h)), f_cube(x0)), cyclic_mul(df_x0, h))
            assert coeff_norm(rem) <= 1e-4 * coeff_norm(h)

        # Cauchy-Riemann equations on complex factors for n >= 3
        if n >= 3:
            c_cnt = (n - 1) // 2
            w0 = wedderburn(n, x0)
            for j in range(c_cnt):
                e_re = inv_wedderburn(n, (0.0, 0.0, 0.0 if n % 2 == 0 else None, [1.0 + 0j if k == j else 0j for k in range(c_cnt)]))
                e_im = inv_wedderburn(n, (0.0, 0.0, 0.0 if n % 2 == 0 else None, [1j if k == j else 0j for k in range(c_cnt)]))

                # For f_cube: CR holds
                val0 = wedderburn(n, f_cube(x0))[3][j]
                val_u = wedderburn(n, f_cube(cyclic_add(x0, cyclic_smul(h_step, e_re))))[3][j]
                val_v = wedderburn(n, f_cube(cyclic_add(x0, cyclic_smul(h_step, e_im))))[3][j]
                dP_du = (val_u.real - val0.real) / h_step
                dQ_du = (val_u.imag - val0.imag) / h_step
                dP_dv = (val_v.real - val0.real) / h_step
                dQ_dv = (val_v.imag - val0.imag) / h_step
                assert abs(dP_du - dQ_dv) < 1e-4
                assert abs(dP_dv + dQ_du) < 1e-4

                # For star: dP/du = 1 != -1 = dQ/dv (CR violated!)
                s0 = wedderburn(n, cyclic_star(x0))[3][j]
                su = wedderburn(n, cyclic_star(cyclic_add(x0, cyclic_smul(h_step, e_re))))[3][j]
                sv = wedderburn(n, cyclic_star(cyclic_add(x0, cyclic_smul(h_step, e_im))))[3][j]
                assert abs((su.real - s0.real) / h_step - 1.0) < 1e-6
                assert abs((sv.imag - s0.imag) / h_step - (-1.0)) < 1e-6
    print("[PASS] A-differentiability, Cauchy-Riemann equations, and star(x) n >= 3 obstruction (n=1..8)")


def test_integrability_and_contour_obstruction():
    N = 2000
    dt = 1.0 / N
    for n in range(1, 9):
        # Verify Path FTC for F(x) = x^3 along affine path gamma(t) = p + t * d
        p = (0.3, [0.2 * (k + 1) for k in range(n)])
        d = (0.5, [-0.1 * (k + 1) for k in range(n)])
        rsum = (0.0, [0.0] * n)
        for i in range(N):
            t = (i + 0.5) * dt
            gt = cyclic_add(p, cyclic_smul(t, d))
            deriv = cyclic_smul(3.0, cyclic_mul(gt, gt))
            rsum = cyclic_add(rsum, cyclic_smul(dt, cyclic_mul(deriv, d)))
        g0 = p
        g1 = cyclic_add(p, d)
        ftc_val = cyclic_sub(cyclic_mul(cyclic_mul(g1, g1), g1), cyclic_mul(cyclic_mul(g0, g0), g0))
        assert coeff_norm(cyclic_sub(rsum, ftc_val)) < 1e-5

        # Verify unit-square contour integral of star(x) = 2 v_1 != 0 for n >= 3
        if n >= 3:
            c_cnt = (n - 1) // 2
            u1 = inv_wedderburn(n, (0.0, 0.0, 0.0 if n % 2 == 0 else None, [1.0 + 0j if j == 0 else 0j for j in range(c_cnt)]))
            v1 = inv_wedderburn(n, (0.0, 0.0, 0.0 if n % 2 == 0 else None, [1j if j == 0 else 0j for j in range(c_cnt)]))
            edges = [
                (lambda t: cyclic_smul(t, u1), u1),
                (lambda t: cyclic_add(u1, cyclic_smul(t, v1)), v1),
                (lambda t: cyclic_add(cyclic_add(u1, v1), cyclic_smul(-t, u1)), cyclic_smul(-1.0, u1)),
                (lambda t: cyclic_add(v1, cyclic_smul(-t, v1)), cyclic_smul(-1.0, v1)),
            ]
            total = (0.0, [0.0] * n)
            for gamma, gprime in edges:
                edge_sum = (0.0, [0.0] * n)
                for i in range(N):
                    t = (i + 0.5) * dt
                    edge_sum = cyclic_add(edge_sum, cyclic_smul(dt, cyclic_mul(cyclic_star(gamma(t)), gprime)))
                total = cyclic_add(total, edge_sum)
            expected = cyclic_smul(2.0, v1)
            assert coeff_norm(cyclic_sub(total, expected)) < 1e-5
            assert coeff_norm(total) > 1e-6
    print("[PASS] Riemann integrability, Path FTC, and unit-square contour integral = 2 v_1 != 0 (n=1..8)")


def test_static_hygiene():
    base = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(base, "Solution.lean")
    tc_path = os.path.join(base, "lean-toolchain")
    readme_path = os.path.join(base, "README.md")
    report_path = os.path.join(base, "REPORT.md")

    assert os.path.isfile(lean_path), "Missing Solution.lean"
    assert os.path.isfile(tc_path), "Missing lean-toolchain"
    with open(tc_path, encoding="utf-8") as f:
        assert f.read().strip() == "leanprover/lean4:v4.36.0"

    with open(lean_path, encoding="utf-8") as f:
        lean_src = f.read()

    banned_lean = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
        "C:" + "/",
        "file:" + "///",
    ]
    for tok in banned_lean:
        assert tok not in lean_src, f"Banned token {tok!r} found in Solution.lean"

    for kw in ["import ", "axiom ", "opaque ", "unsafe ", "macro ", "macro_rules", "elab "]:
        assert not re.search(r"^\s*" + re.escape(kw), lean_src, re.MULTILINE), (
            f"Disallowed declaration/keyword {kw!r} in Solution.lean"
        )

    for md_path in [readme_path, report_path]:
        if os.path.isfile(md_path):
            with open(md_path, encoding="utf-8") as f:
                txt = f.read()
            for tok in ["C:" + chr(92), "C:" + "/", "file:" + "///", "<em>"]:
                assert tok not in txt, f"Disallowed token {tok!r} in {os.path.basename(md_path)}"

    print("[PASS] Static hygiene audit of Solution.lean, lean-toolchain, README.md, REPORT.md")


if __name__ == "__main__":
    test_wedderburn_and_obstruction()
    test_differentiability_and_cauchy_riemann()
    test_integrability_and_contour_obstruction()
    test_static_hygiene()
    print("ALL CHECKS PASSED")
