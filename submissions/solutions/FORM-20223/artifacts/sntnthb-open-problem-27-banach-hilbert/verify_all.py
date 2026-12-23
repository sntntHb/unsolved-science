#!/usr/bin/env python3
"""
Independent Python 3 stdlib-only verification suite for FORM-20223 Open Problem 27:
Banach and Hilbert n-Cyclic Refined Neutrosophic Vector Spaces.
"""

import cmath
import math
import pathlib
import random
import re
import sys

TOL = 1e-10


def omega(n: int) -> complex:
    return cmath.exp(2j * math.pi / n)


def cr_zero(n: int):
    return (0j, [0j] * n)


def cr_one(n: int):
    return (1 + 0j, [0j] * n)


def cr_add(x, y):
    return (x[0] + y[0], [a + b for a, b in zip(x[1], y[1])])


def cr_sub(x, y):
    return (x[0] - y[0], [a - b for a, b in zip(x[1], y[1])])


def cr_mul(x, y):
    n = len(x[1])
    b = x[0] * y[0]
    c = []
    for k in range(n):
        s = x[0] * y[1][k] + x[1][k] * y[0]
        for j in range(n):
            s += x[1][j] * y[1][(k + n - j) % n]
        c.append(s)
    return (b, c)


def cr_star(x):
    n = len(x[1])
    return (x[0].conjugate(), [x[1][(n - k) % n].conjugate() for k in range(n)])


def cr_naive_conj(x):
    return (x[0].conjugate(), [a.conjugate() for a in x[1]])


def cr_ielem(n: int, k: int):
    c = [0j] * n
    c[k % n] = 1 + 0j
    return (0j, c)


def dft(x):
    n = len(x[1])
    w = omega(n)
    c0 = x[0]
    cm = []
    for m in range(n):
        s = x[0]
        for k in range(n):
            s += x[1][k] * (w ** (m * k))
        cm.append(s)
    return c0, cm


def inv_dft(c0, cm):
    n = len(cm)
    w_bar = omega(n).conjugate()
    coeffs = []
    for k in range(n):
        s = 0j
        for m in range(n):
            s += (cm[m] - c0) * (w_bar ** (m * k))
        coeffs.append(s / n)
    return (c0, coeffs)


def spec_sqrt(x):
    c0, cm = dft(x)
    return inv_dft(math.sqrt(max(0.0, c0.real)) + 0j,
                   [math.sqrt(max(0.0, z.real)) + 0j for z in cm])


def spec_abs(x):
    return spec_sqrt(cr_mul(cr_star(x), x))


def is_spec_pos(x) -> bool:
    c0, cm = dft(x)
    vals = [c0] + cm
    return all(abs(v.imag) <= TOL and v.real >= -TOL for v in vals)


def spec_le(x, y) -> bool:
    return is_spec_pos(cr_sub(y, x))


def cr_close(x, y) -> bool:
    return abs(x[0] - y[0]) <= TOL and all(abs(a - b) <= TOL for a, b in zip(x[1], y[1]))


def rand_cr(rng, n: int):
    return (complex(rng.uniform(-3, 3), rng.uniform(-3, 3)),
            [complex(rng.uniform(-3, 3), rng.uniform(-3, 3)) for _ in range(n)])


def check_algebra_and_obstructions():
    rng = random.Random(20223027)
    for n in range(1, 9):
        # 1. DFT round-trip and *-algebra homomorphism laws
        for _ in range(5):
            x = rand_cr(rng, n)
            y = rand_cr(rng, n)
            c0x, cmx = dft(x)
            c0y, cmy = dft(y)
            assert cr_close(inv_dft(c0x, cmx), x), f"DFT round-trip failed for n={n}"
            c0xy, cmxy = dft(cr_mul(x, y))
            assert abs(c0xy - c0x * c0y) <= TOL
            for m in range(n):
                assert abs(cmxy[m] - cmx[m] * cmy[m]) <= TOL
            c0s, cms = dft(cr_star(x))
            assert abs(c0s - c0x.conjugate()) <= TOL
            for m in range(n):
                assert abs(cms[m] - cmx[m].conjugate()) <= TOL
            assert is_spec_pos(cr_mul(cr_star(x), x))
            assert cr_close(cr_mul(spec_abs(x), spec_abs(x)), cr_mul(cr_star(x), x))

        # 2. Spectral idempotents & partition of unity
        e0 = inv_dft(1 + 0j, [0j] * n)
        ems = [inv_dft(0j, [1 + 0j if j == m else 0j for j in range(n)]) for m in range(n)]
        assert cr_close(cr_mul(e0, e0), e0)
        assert cr_close(cr_star(e0), e0)
        total = e0
        for m in range(n):
            assert cr_close(cr_mul(ems[m], ems[m]), ems[m])
            assert cr_close(cr_star(ems[m]), ems[m])
            assert cr_close(cr_mul(e0, ems[m]), cr_zero(n))
            for m2 in range(n):
                if m != m2:
                    assert cr_close(cr_mul(ems[m], ems[m2]), cr_zero(n))
            total = cr_add(total, ems[m])
        assert cr_close(total, cr_one(n))

        # 3. Order-Unit Theorem
        eps = inv_dft(complex(rng.uniform(0.1, 3.0), 0.0),
                      [complex(rng.uniform(0.1, 3.0), 0.0) for _ in range(n)])
        c0e, cme = dft(eps)
        delta = min([c0e.real] + [z.real for z in cme])
        assert delta > 0
        assert spec_le((delta + 0j, [0j] * n), eps)

        # 4. Sharp n >= 3 obstructions
        if n >= 3:
            i1 = cr_ielem(n, 1)
            prod_naive = cr_mul(i1, cr_naive_conj(i1))
            assert not is_spec_pos(prod_naive), f"Naive conj should fail for n={n}"
            x_real = cr_sub(cr_ielem(n, 1), cr_ielem(n, n - 1))
            assert not is_spec_pos(cr_mul(x_real, x_real)), f"Real sq should fail for n={n}"
            assert is_spec_pos(cr_mul(cr_star(x_real), x_real))
            _, cm_st = dft(cr_mul(cr_star(x_real), x_real))
            assert cm_st[1].real > TOL


def l2_inner(x, y):
    n = len(x[0][1])
    s = cr_zero(n)
    for a, b in zip(x, y):
        s = cr_add(s, cr_mul(a, cr_star(b)))
    return s


def l2_norm(x):
    return spec_sqrt(l2_inner(x, x))


def l1_norm(x):
    n = len(x[0][1])
    s = cr_zero(n)
    for a in x:
        s = cr_add(s, spec_abs(a))
    return s


def check_banach_and_hilbert_models():
    rng = random.Random(27020223)
    for n in range(1, 7):
        for d in [1, 2, 3]:
            x = [rand_cr(rng, n) for _ in range(d)]
            y = [rand_cr(rng, n) for _ in range(d)]
            # Spectral Cauchy-Schwarz
            ip_xy = l2_inner(x, y)
            assert spec_le(spec_abs(ip_xy), cr_mul(l2_norm(x), l2_norm(y)))
            # Parallelogram Law on l^2_d(K_n(I))
            xpy = [cr_add(a, b) for a, b in zip(x, y)]
            xmy = [cr_sub(a, b) for a, b in zip(x, y)]
            lhs = cr_add(l2_inner(xpy, xpy), l2_inner(xmy, xmy))
            nx2 = l2_inner(x, x)
            ny2 = l2_inner(y, y)
            rhs = cr_add(cr_add(nx2, nx2), cr_add(ny2, ny2))
            assert cr_close(lhs, rhs), f"Parallelogram failed for n={n}, d={d}"

            # Finite-Dimensional Riesz Representation on l^2_d(K_n(I))
            coeffs = [rand_cr(rng, n) for _ in range(d)]
            def f(v):
                s = cr_zero(n)
                for c, vi in zip(coeffs, v):
                    s = cr_add(s, cr_mul(vi, c))
                return s
            basis = [[cr_one(n) if i == j else cr_zero(n) for i in range(d)] for j in range(d)]
            yf = [cr_star(f(ej)) for ej in basis]
            assert cr_close(f(x), l2_inner(x, yf))
            assert spec_le(spec_abs(f(x)), cr_mul(l2_norm(x), l2_norm(yf)))

            # Strict Separation: l^1_d(K_n(I)) fails Parallelogram Law for d >= 2
            if d >= 2:
                u = basis[0]
                v = basis[1]
                upv = [cr_add(a, b) for a, b in zip(u, v)]
                umv = [cr_sub(a, b) for a, b in zip(u, v)]
                l1_lhs = cr_add(cr_mul(l1_norm(upv), l1_norm(upv)),
                                cr_mul(l1_norm(umv), l1_norm(umv)))
                nu2 = cr_mul(l1_norm(u), l1_norm(u))
                nv2 = cr_mul(l1_norm(v), l1_norm(v))
                l1_rhs = cr_add(cr_add(nu2, nu2), cr_add(nv2, nv2))
                assert not cr_close(l1_lhs, l1_rhs), f"l^1 should violate parallelogram for n={n}, d={d}"
                assert abs(l1_lhs[0].real - 8.0) <= TOL and abs(l1_rhs[0].real - 4.0) <= TOL


def check_hygiene():
    root = pathlib.Path(__file__).resolve().parent
    lean_file = root / "Solution.lean"
    assert lean_file.exists(), "Solution.lean missing"
    text = lean_file.read_text(encoding="utf-8")

    # Zero external imports
    for line in text.splitlines():
        s = line.strip()
        assert not s.startswith("import "), f"Unexpected import in Solution.lean: {s}"

    # Banned tokens constructed dynamically so this script itself stays clean
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
        "C:" + "/",
    ]
    for tok in banned:
        assert tok not in text, f"Banned token {tok!r} found in Solution.lean"

    # Zero meta/unsafe/opaque declarations
    for kw in ["macro", "macro_rules", "elab", "unsafe", "opaque"]:
        pat = re.compile(rf"^\s*{kw}\b", re.MULTILINE)
        assert not pat.search(text), f"Disallowed keyword {kw!r} in Solution.lean"

    # Check markdown deliverables if present
    for md_name in ["README.md", "REPORT.md"]:
        md_path = root / md_name
        if md_path.exists():
            md_text = md_path.read_text(encoding="utf-8")
            for tok in ["C:" + chr(92), "C:" + "/", "file:" + "///", "<em>"]:
                assert tok not in md_text, f"Disallowed token {tok!r} in {md_name}"


def main():
    check_algebra_and_obstructions()
    check_banach_and_hilbert_models()
    check_hygiene()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
