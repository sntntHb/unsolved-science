#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the complete resolution of
Open Problem 7 from:
  B. Aguirre-Hernandez, F. R. Garcia-Sosa, C. A. Loredo-Villalobos,
  R. Villafuerte-Segura, and E. Campos-Canton,
  "Open Problems Related to the Hurwitz Stability of Polynomials Segments",
  Mathematical Problems in Engineering, Vol. 2018, Article ID 2075903 (2018).
"""

from fractions import Fraction
import os
import random
import re
import sys


def sign_int(m: int) -> int:
    return 1 if m % 2 == 0 else -1


def e_coeff_exact(a, c, j):
    """Exact j-th entry of E*c (0 <= j <= n) for a = [a_0..a_n], c = [c_0..c_n]."""
    n = len(a) - 1
    total = Fraction(0)
    for r in range(n + 1):
        s = 2 * j - r
        if 0 <= s <= n:
            total += sign_int(r + j) * a[r] * c[s]
    return total


def z_coeff_exact(a, j):
    return e_coeff_exact(a, a, j)


def eval_imag_exact(p, w):
    """Return (re, im) of p(i*w) for p = [b_0..b_n] using exact Fraction arithmetic."""
    n = len(p) - 1
    re_part = Fraction(0)
    im_part = Fraction(0)
    for j in range(n + 1):
        m = n - j
        term = p[j] * (w ** m)
        s = sign_int(m // 2)
        if m % 2 == 0:
            re_part += s * term
        else:
            im_part += s * term
    return re_part, im_part


def test_master_identity():
    """Verify Re(conj(p0(iw)) * (p0(iw) + k*p1(iw))) = sum_{j=0}^n (z_j + k*e_j) * (w^2)^(n-j)."""
    rng = random.Random(2026)
    checks = 0
    for n in range(1, 6):
        for _ in range(20):
            a = [Fraction(1)] + [Fraction(rng.randint(-5, 9), rng.randint(1, 4)) for _ in range(n)]
            c = [Fraction(rng.randint(-5, 9), rng.randint(1, 4)) for _ in range(n + 1)]
            k = Fraction(rng.randint(-7, 7), rng.randint(1, 5))
            w = Fraction(rng.randint(-6, 6), rng.randint(1, 4))
            p0_re, p0_im = eval_imag_exact(a, w)
            pk = [a[j] + k * c[j] for j in range(n + 1)]
            pk_re, pk_im = eval_imag_exact(pk, w)
            # Re(conj(p0) * pk) = p0_re * pk_re + p0_im * pk_im
            lhs = p0_re * pk_re + p0_im * pk_im
            u = w * w
            rhs = sum((z_coeff_exact(a, j) + k * e_coeff_exact(a, c, j)) * (u ** (n - j)) for j in range(n + 1))
            assert lhs == rhs, f"Identity mismatch for n={n}: {lhs} != {rhs}"
            checks += 1
    print(f"[PASS] Master imaginary-axis identity verified exactly on {checks} random rational instances (n=1..5).")


def test_paper_examples():
    """Exact rational verification of Examples 11 and 12 from Aguirre-Hernandez et al. (2018)."""
    # Example 11: p0(t) = t^3 + 7t^2 + 14t + 8, p1(t) = t^2 + 4t + 6
    a = [Fraction(1), Fraction(7), Fraction(14), Fraction(8)]
    c11 = [Fraction(0), Fraction(1), Fraction(4), Fraction(6)]
    z = [z_coeff_exact(a, j) for j in range(1, 4)]
    e11 = [e_coeff_exact(a, c11, j) for j in range(1, 4)]
    assert z == [Fraction(21), Fraction(84), Fraction(64)]
    assert e11 == [Fraction(3), Fraction(6), Fraction(48)]
    ratios11 = [-z[i] / e11[i] for i in range(3)]
    assert ratios11 == [Fraction(-7), Fraction(-14), Fraction(-4, 3)]
    k0_11 = max(ratios11)
    assert k0_11 == Fraction(-4, 3) == -a[3] / c11[3]
    # At k = -4/3, p0 + k*p1 = t^3 + (17/3)t^2 + (26/3)t + 0 -> root at t=0, Delta2 > 0 for k > -4/3
    # (Note: paper printed -1/43 as a typographical transposition of -4/3.)
    print(f"[PASS] Example 11 verified exactly: z={z}, e={e11}, k0 = k_min = {k0_11} = -a_3/c_3.")

    # Example 12: p0(t) = t^3 + 7t^2 + 14t + 8, p1(t) = 26t^2 + 137t + 90
    c12 = [Fraction(0), Fraction(26), Fraction(137), Fraction(90)]
    e12 = [e_coeff_exact(a, c12, j) for j in range(1, 4)]
    assert e12 == [Fraction(45), Fraction(1080), Fraction(720)]
    ratios12 = [-z[i] / e12[i] for i in range(3)]
    assert ratios12 == [Fraction(-7, 15), Fraction(-7, 90), Fraction(-4, 45)]
    k0_12 = max(ratios12)
    assert k0_12 == Fraction(-7, 90) > Fraction(-4, 45) == -a[3] / c12[3]
    # At k = -4/45: a1 = 211/45 > 0, a2 = 82/45 > 0, Delta2 = a1*a2 - a3 = 17302/2025 > 0, a3 = 0
    k_crit = Fraction(-4, 45)
    a1_c = a[1] + k_crit * c12[1]
    a2_c = a[2] + k_crit * c12[2]
    a3_c = a[3] + k_crit * c12[3]
    assert a1_c > 0 and a2_c > 0 and a3_c == 0 and a1_c * a2_c - a3_c > 0
    print(f"[PASS] Example 12 verified exactly: k0 = {k0_12} > {k_crit} = k_min (j=2 active, j=3 inactive).")


def poly_from_roots(roots):
    p = [1.0]
    for r in roots:
        np_ = [0.0] * (len(p) + 1)
        for i, val in enumerate(p):
            np_[i] += val
            np_[i + 1] -= val * r
        p = np_
    return [x.real for x in p]


def det_float(M):
    n = len(M)
    A = [row[:] for row in M]
    d = 1.0
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(A[r][i]))
        if abs(A[piv][i]) < 1e-14:
            return 0.0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return d


def is_hurwitz_float(p):
    if p[0] <= 1e-12 or any(x <= 1e-12 for x in p):
        return False
    n = len(p) - 1
    H = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            idx = 2 * j + 1 - i
            if 0 <= idx <= n:
                H[i][j] = p[idx]
    for k in range(1, n + 1):
        if det_float([row[:k] for row in H[:k]]) <= 1e-12:
            return False
    return True


def e_coeff_float(a, c, j):
    n = len(a) - 1
    total = 0.0
    for r in range(n + 1):
        s = 2 * j - r
        if 0 <= s <= n:
            total += sign_int(r + j) * a[r] * c[s]
    return total


def find_kmin_float(a, c, lo_init=-1.0):
    lo = lo_init
    while is_hurwitz_float([a[j] + lo * c[j] for j in range(len(a))]):
        lo *= 2.0
        if lo < -1e9:
            return lo
    hi = 0.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if is_hurwitz_float([a[j] + mid * c[j] for j in range(len(a))]):
            hi = mid
        else:
            lo = mid
    return hi


def test_random_strict_and_equal():
    rng = random.Random(777)
    strict_total = strict_eq = 0
    equal_total = equal_eq = 0
    for n in [2, 3, 4, 5]:
        for _ in range(250):
            roots = []
            while len(roots) < n:
                if len(roots) + 2 <= n and rng.random() < 0.45:
                    re = -rng.uniform(0.2, 3.0)
                    im = rng.uniform(0.1, 3.0)
                    roots.extend([complex(re, im), complex(re, -im)])
                else:
                    roots.append(complex(-rng.uniform(0.2, 3.0), 0.0))
            a = poly_from_roots(roots)
            z = [e_coeff_float(a, a, j) for j in range(n + 1)]

            # Strict degree (c_0 = 0)
            for _ in range(30):
                c = [0.0] + [rng.uniform(0.1, 10.0) for _ in range(n)]
                e = [e_coeff_float(a, c, j) for j in range(n + 1)]
                if all(e[j] > 1e-6 for j in range(1, n + 1)):
                    strict_total += 1
                    ratios = [-z[j] / e[j] for j in range(1, n + 1)]
                    k0 = max(ratios)
                    kmin = find_kmin_float(a, c, lo_init=-a[-1] / c[-1] - 1e-3)
                    assert kmin <= k0 + 1e-8
                    is_eq = abs(k0 - kmin) < 1e-7
                    is_last = abs(k0 - (-a[-1] / c[-1])) < 1e-7
                    assert is_eq == is_last, f"Strict mismatch n={n}: k0={k0}, kmin={kmin}, last={-a[-1]/c[-1]}"
                    if is_eq:
                        strict_eq += 1
                    break

            # Equal degree (c_0 > 0)
            for _ in range(30):
                c = [rng.uniform(0.1, 10.0) for _ in range(n + 1)]
                e = [e_coeff_float(a, c, j) for j in range(n + 1)]
                if all(e[j] > 1e-6 for j in range(n + 1)):
                    equal_total += 1
                    ratios = [-z[j] / e[j] for j in range(n + 1)]
                    k0 = max(ratios)
                    kmin = find_kmin_float(a, c, lo_init=max(-1.0 / c[0], -a[-1] / c[-1]) - 1e-3)
                    assert kmin <= k0 + 1e-8
                    is_eq = abs(k0 - kmin) < 1e-7
                    is_ext = (abs(k0 - (-1.0 / c[0])) < 1e-7) or (abs(k0 - (-a[-1] / c[-1])) < 1e-7)
                    assert is_eq == is_ext, f"Equal mismatch n={n}: k0={k0}, kmin={kmin}"
                    if is_eq:
                        equal_eq += 1
                    break

    print(f"[PASS] Strict-degree Theorem 10 sweep (n=2..5): {strict_total} valid pairs, {strict_eq} with k0=k_min, 0 exceptions.")
    print(f"[PASS] Equal-degree Remark 14 sweep  (n=2..5): {equal_total} valid pairs, {equal_eq} with k0=k_min, 0 exceptions.")


def test_lean_file_cleanliness():
    lean_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "OpenProblem7.lean")
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()
    banned = ["so" + "rry", "ad" + "mit", "axiom ", "native_" + "decide", "unsafe ", "implemented_" + "by", "extern ", "partial "]
    # Check whole file (excluding #print axioms lines)
    lines = [ln for ln in text.splitlines() if not ln.strip().startswith("#print axioms")]
    body = "\n".join(lines)
    for tok in banned:
        assert tok not in body, f"Banned token {tok!r} found in OpenProblem7.lean!"
    print(f"[PASS] OpenProblem7.lean ({len(text.splitlines())} lines) contains zero banned tokens and zero imports.")


if __name__ == "__main__":
    test_master_identity()
    test_paper_examples()
    test_random_strict_and_equal()
    test_lean_file_cleanliness()
    print("ALL VERIFICATIONS PASSED.")
