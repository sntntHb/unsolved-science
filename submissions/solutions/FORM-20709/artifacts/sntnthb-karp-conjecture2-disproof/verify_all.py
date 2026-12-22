#!/usr/bin/env python3
"""
Portable stdlib-only verification suite for the disproof of Dmitrii Karp's
Conjecture 2 (arXiv:2312.07754, Section "Dmitrii Karp", §1; originally
Conjecture 5 of arXiv:1203.1482).

Checks performed:
  1. Independent exact computation of P_{11}^3(z) for f_k = C(11, k) via both
     the direct multinomial-determinant definition and the formal power series
     Toeplitz determinant det(f(z + j - i; t)).
  2. Exact factorization, negative cubic discriminant, Cardano complex roots,
     and robustness check for distinct negative real roots prod_{j=1}^{11}(z+j).
  3. Static hygiene audit across all .lean, .py, and .md files in this directory.
  4. Lean 4 v4.36.0 compilation and axiom audit of KarpConjecture2Disproof.lean.
"""

from fractions import Fraction
from functools import reduce
from math import comb, factorial, gcd
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "KarpConjecture2Disproof.lean"


# ---------------------------------------------------------------------------
# 1. Exact integer polynomial arithmetic
# ---------------------------------------------------------------------------

def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] += x
    return poly_trim(res)


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] -= x
    return poly_trim(res)


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            res[i + j] += x * y
    return poly_trim(res)


def poch_poly(shift, k):
    p = [1]
    for i in range(k):
        p = poly_mul(p, [shift + i, 1])
    return p


def karp_P3_direct(f):
    n = len(f) - 1
    pc = {(s, k): poch_poly(s, k) for s in range(-2, 3) for k in range(n + 1)}
    fn = factorial(n)
    total = [0]
    for k1 in range(n + 1):
        for k2 in range(n - k1 + 1):
            k3 = n - k1 - k2
            mult = fn // (factorial(k1) * factorial(k2) * factorial(k3))
            coeff = mult * f[k1] * f[k2] * f[k3]
            m00, m01, m02 = pc[(0, k1)], pc[(1, k1)], pc[(2, k1)]
            m10, m11, m12 = pc[(-1, k2)], pc[(0, k2)], pc[(1, k2)]
            m20, m21, m22 = pc[(-2, k3)], pc[(-1, k3)], pc[(0, k3)]
            t1 = poly_mul(m00, poly_sub(poly_mul(m11, m22), poly_mul(m12, m21)))
            t2 = poly_mul(m01, poly_sub(poly_mul(m10, m22), poly_mul(m12, m20)))
            t3 = poly_mul(m02, poly_sub(poly_mul(m10, m21), poly_mul(m11, m20)))
            det = poly_add(poly_sub(t1, t2), t3)
            total = poly_add(total, [c * coeff for c in det])
    return poly_trim(total)


def karp_P3_series_eval(f, z_val):
    n = len(f) - 1

    def make_series(x):
        s = []
        p = Fraction(1)
        for k in range(n + 1):
            s.append(Fraction(f[k]) * p / factorial(k))
            p *= (x + k)
        return s

    def ser_mul(a, b):
        res = [Fraction(0)] * (n + 1)
        for i in range(n + 1):
            for j in range(n + 1 - i):
                res[i + j] += a[i] * b[j]
        return res

    def ser_sub(a, b):
        return [a[i] - b[i] for i in range(n + 1)]

    def ser_add(a, b):
        return [a[i] + b[i] for i in range(n + 1)]

    S = {s: make_series(Fraction(z_val) + s) for s in range(-2, 3)}
    t1 = ser_mul(S[0], ser_sub(ser_mul(S[0], S[0]), ser_mul(S[1], S[-1])))
    t2 = ser_mul(S[1], ser_sub(ser_mul(S[-1], S[0]), ser_mul(S[1], S[-2])))
    t3 = ser_mul(S[2], ser_sub(ser_mul(S[-1], S[-1]), ser_mul(S[0], S[-2])))
    det_s = ser_add(ser_sub(t1, t2), t3)
    return det_s[n] * factorial(n)


def disc_cubic(p):
    d, c, b, a = p
    return (
        18 * a * b * c * d
        - 4 * (b ** 3) * d
        + (b ** 2) * (c ** 2)
        - 4 * a * (c ** 3)
        - 27 * (a ** 2) * (d ** 2)
    )


def verify_mathematics():
    print("[1/4] Independent computational verification...")
    f11 = [comb(11, k) for k in range(12)]
    expected = [
        553800094848000,
        1396367382009600,
        1375144657286400,
        658799211470400,
        153268257542400,
        13860699652800,
    ]
    P11 = karp_P3_direct(f11)
    assert P11 == expected, f"P11 mismatch: {P11}"

    # Verify agreement with formal power series Toeplitz determinant at 11 points
    for z in range(-5, 6):
        val_direct = sum(c * (z ** i) for i, c in enumerate(P11))
        val_series = karp_P3_series_eval(f11, z)
        assert val_direct == val_series, f"Series mismatch at z={z}: {val_direct} vs {val_series}"

    # Verify exact factorization
    g = reduce(gcd, [abs(c) for c in P11 if c != 0])
    assert g == 15697281600, f"Unexpected GCD: {g}"
    q = [5880, 9926, 5349, 883]
    prod_q = [g * c for c in poly_mul(poly_mul([2, 1], [3, 1]), q)]
    assert prod_q == P11, "Exact factorization mismatch"

    # Verify negative cubic discriminant
    disc = disc_cubic(q)
    assert disc == -623476452956 and disc < 0, f"Unexpected discriminant: {disc}"

    # Verify complex conjugate roots of q(z) numerically
    a, b, c, d = 883, 5349, 9926, 5880
    p_dep = (3 * a * c - b ** 2) / (3 * a ** 2)
    q_dep = (2 * b ** 3 - 9 * a * b * c + 27 * (a ** 2) * d) / (27 * a ** 3)
    delta = (q_dep / 2) ** 2 + (p_dep / 3) ** 3
    assert delta > 0
    u_arg = -q_dep / 2 + delta ** 0.5
    v_arg = -q_dep / 2 - delta ** 0.5
    u = u_arg ** (1 / 3) if u_arg >= 0 else -((-u_arg) ** (1 / 3))
    v = v_arg ** (1 / 3) if v_arg >= 0 else -((-v_arg) ** (1 / 3))
    z_complex = complex(-(u + v) / 2 - b / (3 * a), (3 ** 0.5) / 2 * (u - v))
    res = a * (z_complex ** 3) + b * (z_complex ** 2) + c * z_complex + d
    assert abs(res) < 1e-9 and abs(z_complex.imag) > 0.16, f"Bad complex root: {z_complex}, res={res}"

    # Robustness check: strictly distinct negative real roots prod_{j=1}^{11} (z + j)
    f_dist = [1]
    for j in range(1, 12):
        f_dist = poly_mul(f_dist, [j, 1])
    P_dist = karp_P3_direct(f_dist)
    gd = reduce(gcd, [abs(x) for x in P_dist if x != 0])
    Pd_red = [x // gd for x in P_dist]
    # Divide by (z + 2)(z + 3)
    def div_lin(p, r):
        out = [0] * (len(p) - 1)
        rem = p[-1]
        for i in range(len(p) - 2, -1, -1):
            out[i] = rem
            rem = p[i] + r * rem
        return out, rem
    qd, rem1 = div_lin(Pd_red, -2)
    assert rem1 == 0
    qd, rem2 = div_lin(qd, -3)
    assert rem2 == 0
    disc_d = disc_cubic(qd)
    assert disc_d < 0, f"Expected negative discriminant for distinct roots, got {disc_d}"
    print(f"    OK: P_11^3(z) verified (disc = {disc}, complex root = {z_complex.real:.6f} +/- {abs(z_complex.imag):.6f}i)")
    print(f"    OK: Distinct-root robustness check prod_{{j=1}}^{{11}}(z+j) also has disc < 0 ({disc_d})")


# ---------------------------------------------------------------------------
# 2. Static token audit (constructs forbidden patterns dynamically)
# ---------------------------------------------------------------------------

def verify_static_hygiene():
    print("[2/4] Static token hygiene audit...")
    banned = [
        "".join(["sor", "ry"]),
        "".join(["ad", "mit"]),
        "".join(["native_", "decide"]),
        "".join(["implemented_", "by"]),
        "".join(["sor", "ry", "Ax"]),
        "".join(["#", "eval"]),
        "".join(["C", ":", "\\"]),
    ]
    lean_banned_kw = [
        "".join(["ax", "iom "]),
        "".join(["mac", "ro "]),
        "".join(["macro_", "rules"]),
        "".join(["el", "ab "]),
        "".join(["uns", "afe "]),
        "".join(["opa", "que "]),
    ]
    for path in sorted(ROOT.iterdir()):
        if path.suffix not in {".lean", ".py", ".md"}:
            continue
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned:
            if tok.lower() in low:
                raise AssertionError(f"Banned token detected in {path.name}: {tok!r}")
        if path.suffix == ".lean":
            for kw in lean_banned_kw:
                if re.search(r"(?m)^\s*" + re.escape(kw), text):
                    raise AssertionError(f"Forbidden Lean declaration keyword in {path.name}: {kw!r}")
            if re.search(r"(?m)^\s*import\s+", text):
                raise AssertionError(f"External import found in {path.name}")
    print("    OK: Zero banned tokens, zero external imports, zero forbidden keywords.")


# ---------------------------------------------------------------------------
# 3. Locate Lean 4 binary and verify compilation + axioms
# ---------------------------------------------------------------------------

def find_lean():
    home = Path.home()
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        if cand.exists():
            return str(cand)
    lean_bin = shutil.which("lean")
    if lean_bin:
        return lean_bin
    raise FileNotFoundError("Could not locate Lean 4 binary (`lean`).")


def verify_lean():
    print("[3/4] Compiling KarpConjecture2Disproof.lean with Lean 4...")
    lean_bin = find_lean()
    ver = subprocess.run(
        [lean_bin, "--version"], cwd=str(ROOT), capture_output=True, text=True, check=True
    )
    print(f"    Lean version: {ver.stdout.strip()}")

    proc = subprocess.run(
        [lean_bin, LEAN_FILE.name], cwd=str(ROOT), capture_output=True, text=True
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected stderr from Lean:\n{proc.stderr}")

    print("[4/4] Auditing Lean axioms and warnings...")
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "KarpConjecture2Disproof.genPoly_f11_eq",
        "KarpConjecture2Disproof.karpP3_f11_coeffs",
        "KarpConjecture2Disproof.karpP3_f11_factor",
        "KarpConjecture2Disproof.cubicQ_disc_eq",
        "KarpConjecture2Disproof.karp_conjecture_2_disproved",
        "KarpConjecture2Disproof.karp_conjecture_2_disproved_complex",
    ]
    out = proc.stdout
    if "warning:" in out.lower() or "error:" in out.lower():
        raise AssertionError(f"Warnings or errors in Lean output:\n{out}")

    # Parse `#print axioms` blocks (may wrap across lines)
    text_flat = re.sub(r"\s+", " ", out)
    for thm in expected_theorems:
        m_none = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", text_flat)
        m_list = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", text_flat)
        if m_none:
            print(f"    {thm}: []")
        elif m_list:
            axioms = {a.strip() for a in m_list.group(1).split(",") if a.strip()}
            extra = axioms - allowed_axioms
            if extra:
                raise AssertionError(f"Non-standard axioms for {thm}: {extra}")
            print(f"    {thm}: {sorted(axioms)}")
        else:
            raise AssertionError(f"Missing axiom report for {thm} in:\n{out}")


def main():
    verify_mathematics()
    verify_static_hygiene()
    verify_lean()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
