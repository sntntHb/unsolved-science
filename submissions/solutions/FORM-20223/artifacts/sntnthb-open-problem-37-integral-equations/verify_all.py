#!/usr/bin/env python3
"""
Independent Python 3 (stdlib-only) verification suite for
FORM-20223 (Part 14) -- Open Problem 37:
n-Cyclic Refined Neutrosophic Integral Equations over R_n(I).
"""

import cmath
import math
import os
import re
import sys


def cyclic_mul(n, x, y):
    """Multiply two elements x = (a0, [c_0..c_{n-1}]), y = (b0, [d_0..d_{n-1}]) in R_n(I)."""
    a0, ac = x
    b0, bc = y
    out0 = a0 * b0
    outc = [0.0] * n
    for k in range(n):
        s = a0 * bc[k] + b0 * ac[k]
        for j in range(n):
            s += ac[j] * bc[(k - j) % n]
        outc[k] = s
    return (out0, outc)


def cyclic_add(x, y):
    return (x[0] + y[0], [a + b for a, b in zip(x[1], y[1])])


def cyclic_sub(x, y):
    return (x[0] - y[0], [a - b for a, b in zip(x[1], y[1])])


def cyclic_smul(s, x):
    return (s * x[0], [s * a for a in x[1]])


def cyclic_star(n, x):
    return (x[0], [x[1][(n - k) % n] for k in range(n)])


def coeff_norm(x):
    return abs(x[0]) + sum(abs(c) for c in x[1])


def wedderburn(n, x):
    """Real Wedderburn-Fourier transform Phi: R_n(I) -> (r0, r1, rHalf, cpx)."""
    a0, ac = x
    omega = cmath.exp(2j * math.pi / n)
    r0 = a0
    r1 = a0 + sum(ac)
    rHalf = []
    if n % 2 == 0:
        half = n // 2
        val = a0 + sum(ac[k] * ((-1.0) ** k) for k in range(n))
        rHalf = [val]
    cpx_dim = (n - 1) // 2
    cpx = []
    for j in range(cpx_dim):
        m = j + 1
        val = a0 + sum(ac[k] * (omega ** (m * k)) for k in range(n))
        cpx.append(val)
    return (r0, r1, rHalf, cpx)


def inv_wedderburn(n, w):
    """Inverse Real Wedderburn-Fourier transform Phi^{-1}."""
    r0, r1, rHalf, cpx = w
    omega = cmath.exp(2j * math.pi / n)
    full = [0j] * n
    full[0] = complex(r1, 0.0)
    cpx_dim = (n - 1) // 2
    for j in range(cpx_dim):
        m = j + 1
        full[m] = cpx[j]
        full[n - m] = cpx[j].conjugate()
    if n % 2 == 0:
        full[n // 2] = complex(rHalf[0], 0.0)
    ac = []
    for k in range(n):
        s = sum((full[m] - r0) * (omega ** (-m * k)) for m in range(n)) / n
        assert abs(s.imag) < 1e-10, f"Imaginary residual {s.imag} for n={n}, k={k}"
        ac.append(s.real)
    return (r0, ac)


def cexp_a(n, x):
    r0, r1, rHalf, cpx = wedderburn(n, x)
    ew = (
        math.exp(r0),
        math.exp(r1),
        [math.exp(v) for v in rHalf],
        [cmath.exp(z) for z in cpx],
    )
    return inv_wedderburn(n, ew)


def simpson_a(n, f, a, b, steps=200):
    """Composite Simpson rule in R_n(I)."""
    h = (b - a) / steps
    acc = cyclic_add(f(a), f(b))
    for i in range(1, steps):
        w = 4.0 if i % 2 == 1 else 2.0
        acc = cyclic_add(acc, cyclic_smul(w, f(a + i * h)))
    return cyclic_smul(h / 3.0, acc)


def check_wedderburn_algebra():
    for n in range(1, 9):
        x = (0.7, [0.3 * math.sin(k + 1.1) for k in range(n)])
        y = (-0.4, [0.25 * math.cos(2 * k + 0.5) for k in range(n)])
        # Round-trip
        xr = inv_wedderburn(n, wedderburn(n, x))
        assert coeff_norm(cyclic_sub(x, xr)) < 1e-11
        # Homomorphism
        xy = cyclic_mul(n, x, y)
        wx, wy, wxy = wedderburn(n, x), wedderburn(n, y), wedderburn(n, xy)
        assert abs(wx[0] * wy[0] - wxy[0]) < 1e-11
        assert abs(wx[1] * wy[1] - wxy[1]) < 1e-11
        for a, b, c in zip(wx[2], wy[2], wxy[2]):
            assert abs(a * b - c) < 1e-11
        for a, b, c in zip(wx[3], wy[3], wxy[3]):
            assert abs(a * b - c) < 1e-11
        # Submultiplicativity & star invariance
        assert coeff_norm(xy) <= coeff_norm(x) * coeff_norm(y) + 1e-12
        assert abs(coeff_norm(cyclic_star(n, x)) - coeff_norm(x)) < 1e-12


def check_fredholm_rank1_and_partial_resonance():
    for n in range(1, 9):
        one = (1.0, [0.0] * n)
        lam = (0.3, [0.1 / (k + 1) for k in range(n)])
        p = lambda t: (1.0 + 0.5 * t, [0.2 * t / (k + 1) for k in range(n)])
        q = lambda s: (0.4 + s, [0.15 * s * s / (k + 1) for k in range(n)])
        f = lambda t: (math.cos(t), [0.1 * math.sin((k + 1) * t) for k in range(n)])
        g = simpson_a(n, lambda s: cyclic_mul(n, q(s), p(s)), 0.0, 1.0)
        bf = simpson_a(n, lambda s: cyclic_mul(n, q(s), f(s)), 0.0, 1.0)
        denom = cyclic_sub(one, cyclic_mul(n, lam, g))
        wd = wedderburn(n, denom)
        w_inv = (1.0 / wd[0], 1.0 / wd[1], [1.0 / v for v in wd[2]], [1.0 / z for z in wd[3]])
        winv = inv_wedderburn(n, w_inv)
        coeff_u = cyclic_mul(n, cyclic_mul(n, lam, winv), bf)
        u = lambda t: cyclic_add(f(t), cyclic_mul(n, coeff_u, p(t)))
        for t in [0.0, 0.25, 0.5, 0.8, 1.0]:
            integral = simpson_a(n, lambda s: cyclic_mul(n, cyclic_mul(n, p(t), q(s)), u(s)), 0.0, 1.0)
            res = cyclic_sub(cyclic_sub(u(t), cyclic_mul(n, lam, integral)), f(t))
            assert coeff_norm(res) < 1e-7, f"Fredholm rank-1 residual {coeff_norm(res)} for n={n}"

        # Zero-divisor partial resonance for lambda = I_n
        e0 = inv_wedderburn(n, (1.0, 0.0, [0.0] * (1 if n % 2 == 0 else 0), [0j] * ((n - 1) // 2)))
        eIn = inv_wedderburn(n, (0.0, 1.0, [1.0] * (1 if n % 2 == 0 else 0), [1 + 0j] * ((n - 1) // 2)))
        assert coeff_norm(cyclic_mul(n, e0, eIn)) < 1e-11
        assert coeff_norm(cyclic_sub(cyclic_mul(n, eIn, eIn), eIn)) < 1e-11
        # Both u1 = e0 and u2 = e0 + eIn solve u - eIn * int_0^1 u = e0
        for u_const in [e0, cyclic_add(e0, eIn)]:
            res = cyclic_sub(cyclic_sub(u_const, cyclic_mul(n, eIn, u_const)), e0)
            assert coeff_norm(res) < 1e-11


def check_skew_adjoint_and_volterra():
    for n in range(1, 9):
        lam = (0.25, [0.15 * ((-1) ** k) / (k + 1) for k in range(n)])
        c = (0.8, [0.2 / (k + 2) for k in range(n)])
        u = lambda t: cyclic_mul(n, cexp_a(n, cyclic_smul(t, lam)), c)
        for t in [0.0, 0.3, 0.7, 1.2]:
            integral = simpson_a(n, u, 0.0, t)
            res = cyclic_sub(cyclic_sub(u(t), cyclic_mul(n, lam, integral)), c)
            assert coeff_norm(res) < 1e-7, f"Volterra residual {coeff_norm(res)} for n={n}"

        if n <= 2:
            x = (0.5, [0.3 * (k + 1) for k in range(n)])
            assert coeff_norm(cyclic_sub(cyclic_star(n, x), x)) < 1e-12
        else:
            cpx_dim = (n - 1) // 2
            e1 = inv_wedderburn(n, (0.0, 0.0, [0.0] * (1 if n % 2 == 0 else 0),
                                    [1 + 0j if j == 0 else 0j for j in range(cpx_dim)]))
            v1 = inv_wedderburn(n, (0.0, 0.0, [0.0] * (1 if n % 2 == 0 else 0),
                                    [1j if j == 0 else 0j for j in range(cpx_dim)]))
            # Skew-adjointness v1* = -v1
            assert coeff_norm(cyclic_add(cyclic_star(n, v1), v1)) < 1e-11
            # 1 - mu * v1 is a unit for all real mu
            for mu in [-5.0, -1.0, 0.0, 1.0, 3.7]:
                w = wedderburn(n, cyclic_sub((1.0, [0.0] * n), cyclic_smul(mu, v1)))
                assert abs(w[0]) > 0.5 and abs(w[1]) > 0.5
                assert all(abs(z) >= 1.0 - 1e-12 for z in w[3])
            # Oscillatory 2*pi-periodic Volterra solution
            u_osc = lambda t: cyclic_add(cyclic_smul(math.cos(t), e1), cyclic_smul(math.sin(t), v1))
            for t in [0.5, 1.5, math.pi]:
                integral = simpson_a(n, u_osc, 0.0, t)
                res = cyclic_sub(cyclic_sub(u_osc(t), cyclic_mul(n, v1, integral)), e1)
                assert coeff_norm(res) < 1e-6
            assert coeff_norm(cyclic_sub(u_osc(2 * math.pi), u_osc(0.0))) < 1e-11
            assert coeff_norm(cyclic_sub(u_osc(math.pi), u_osc(0.0))) > 0.1
            # Involution-coupled saddle Volterra u(t) = v1 + int_0^t u(s)* ds
            u_sad = lambda t: cyclic_smul(math.exp(-t), v1)
            for t in [0.2, 0.8, 1.5]:
                integral = simpson_a(n, lambda s: cyclic_star(n, u_sad(s)), 0.0, t)
                res = cyclic_sub(cyclic_sub(u_sad(t), v1), integral)
                assert coeff_norm(res) < 1e-6


def check_static_hygiene():
    base = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(base, "Solution.lean")
    with open(lean_path, "r", encoding="utf-8") as fh:
        lean_text = fh.read()
    banned = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
        "C:" + "/",
    ]
    for tok in banned:
        assert tok not in lean_text, f"Banned token {tok!r} found in Solution.lean"
    for kw in ["\nmacro ", "\nmacro_rules", "\nelab ", "\nunsafe ", "\nopaque ", "\nimport "]:
        assert kw not in ("\n" + lean_text), f"Disallowed keyword {kw.strip()!r} found in Solution.lean"
    tc_path = os.path.join(base, "lean-toolchain")
    with open(tc_path, "r", encoding="utf-8") as fh:
        tc = fh.read().strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {tc!r}"


def main():
    check_wedderburn_algebra()
    check_fredholm_rank1_and_partial_resonance()
    check_skew_adjoint_and_volterra()
    check_static_hygiene()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
