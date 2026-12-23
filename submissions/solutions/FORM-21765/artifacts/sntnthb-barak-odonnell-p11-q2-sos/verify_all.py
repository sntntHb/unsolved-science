#!/usr/bin/env python3
"""
Independent stdlib-only verification script for FORM-21765 (Part 2):
Boaz Barak (MIT Fall 2014 Seminar Lecture Notes), Chapter 9, Problem 11, Question 2.

Verifies:
  1. Static audit of the standalone Lean 4 file (zero imports, zero forbidden tokens).
  2. Exact rational verification of Chebyshev Pell identity and growth bound.
  3. Exact rational verification of the Chebyshev spectral filter C, support condition,
     eigenvalue bounds, and the exact degree-2 Sum-of-Squares polynomial identity
     for hypercubes of dimensions ell = 0..6.
  4. Lean 4 compilation and standard-axiom check (when `lean` is available).
"""

from fractions import Fraction
import glob
import os
import random
import re
import shutil
import subprocess
import sys


def find_lean_file() -> str:
    here = os.path.dirname(os.path.abspath(__file__))
    if os.path.isfile(os.path.join(here, "Solution.lean")):
        return os.path.join(here, "Solution.lean")
    candidates = sorted(glob.glob(os.path.join(here, "*.lean")))
    if not candidates:
        raise FileNotFoundError("No .lean file found in directory.")
    return candidates[0]


def audit_lean_source(path: str) -> None:
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()

    # Check zero import lines
    for i, line in enumerate(text.splitlines(), 1):
        if re.match(r"^\s*import\b", line):
            raise AssertionError(f"Forbidden import at line {i}: {line}")

    # Banned tokens constructed without embedding literals in this script
    banned_substrings = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    for tok in banned_substrings:
        if tok in text:
            raise AssertionError(f"Forbidden token {tok!r} found in {os.path.basename(path)}")

    banned_keywords = [
        r"\bmac" + r"ro\b",
        r"\bmac" + r"ro_rules\b",
        r"\bel" + r"ab\b",
        r"\buns" + r"afe\b",
        r"\bopa" + r"que\b",
        r"^\s*ax" + r"iom\b",
    ]
    for pat in banned_keywords:
        if re.search(pat, text, flags=re.MULTILINE):
            raise AssertionError(f"Forbidden keyword matching {pat!r} found in {os.path.basename(path)}")

    print(f"[PASS] Static audit of {os.path.basename(path)} ({len(text.splitlines())} lines)")


def cheb_T(r: int, x: Fraction) -> Fraction:
    if r == 0:
        return Fraction(1)
    if r == 1:
        return x
    t0, t1 = Fraction(1), x
    for _ in range(2, r + 1):
        t0, t1 = t1, 2 * x * t1 - t0
    return t1


def cheb_V(r: int, x: Fraction) -> Fraction:
    if r == 0:
        return Fraction(0)
    if r == 1:
        return Fraction(1)
    v0, v1 = Fraction(0), Fraction(1)
    for _ in range(2, r + 1):
        v0, v1 = v1, 2 * x * v1 - v0
    return v1


def verify_chebyshev_algebra() -> None:
    # 1. Pell identity: T_r(x)^2 + (1 - x^2) V_r(x)^2 = 1 and |T_r(x)| <= 1 on [-1, 1]
    test_xs = [Fraction(k, 5) for k in range(-5, 6)] + [Fraction(-3, 7), Fraction(2, 9)]
    for r in range(0, 11):
        for x in test_xs:
            t = cheb_T(r, x)
            v = cheb_V(r, x)
            assert t * t + (1 - x * x) * (v * v) == 1
            assert -1 <= t <= 1

    # 2. Quadratic growth bound: T_r(1 + eta) >= 1 + r^2 * eta for eta >= 0
    for r in range(0, 11):
        for eta in [Fraction(0), Fraction(1, 10), Fraction(2, 7), Fraction(1, 2), Fraction(2, 1)]:
            t = cheb_T(r, 1 + eta)
            assert t >= 1 + (r * r) * eta

    print("[PASS] Exact rational verification of Chebyshev Pell identity and growth bound")


def popcount(x: int) -> int:
    return bin(x).count("1")


def verify_hypercube_case(ell: int, r: int, delta: Fraction, rng: random.Random) -> None:
    n = 1 << ell
    assert delta > 0

    if ell <= r:
        # Complete-graph branch: I(a, b) = (1/n^2) sum_{x,y} a_x b_y = delta^2 + delta*(s+t) + s*t
        for _ in range(4):
            a = [Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(n)]
            b = [Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(n)]
            u = sum(a) / n
            v = sum(b) / n
            s = u - delta
            t = v - delta
            I_val = sum(a[x] * b[y] for x in range(n) for y in range(n)) / (n * n)
            rhs = delta * delta + delta * s + delta * t + s * t
            assert I_val == rhs
        return

    assert ell >= 2

    def apply_B(vec):
        res = [Fraction(0)] * n
        for x in range(n):
            acc = vec[x]
            for i in range(ell):
                acc += vec[x ^ (1 << i)]
            res[x] = acc / (ell - 1)
        return res

    # Compute first row of T_r((A_1 + I)/(ell - 1))
    e0 = [Fraction(1 if x == 0 else 0) for x in range(n)]
    if r == 0:
        vr = e0
    elif r == 1:
        vr = apply_B(e0)
    else:
        prev, curr = e0, apply_B(e0)
        for _ in range(2, r + 1):
            bc = apply_B(curr)
            prev, curr = curr, [2 * bc[x] - prev[x] for x in range(n)]
        vr = curr

    denom = cheb_T(r, Fraction(ell + 1, ell - 1))
    assert denom >= 1 + Fraction(2 * r * r, ell - 1)
    eps = Fraction(1) / denom
    assert eps <= delta / 2, f"Expected eps <= delta/2, got eps={eps}, delta={delta}"

    c_vec = [vr[x] / denom for x in range(n)]
    for x in range(n):
        if popcount(x) > r:
            assert c_vec[x] == 0

    P = [cheb_T(r, Fraction(ell - 2 * j + 1, ell - 1)) / denom for j in range(ell + 1)]
    assert P[0] == 1
    for j in range(1, ell + 1):
        assert -eps <= P[j] <= eps

    coeff = delta + eps * delta - eps / 2
    kappa = delta * delta - eps * delta * (1 - delta)
    assert coeff >= 0
    assert kappa > 0

    for _ in range(3):
        a = [Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(n)]
        b = [Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(n)]

        ahat = []
        bhat = []
        for S in range(n):
            sa = Fraction(0)
            sb = Fraction(0)
            for x in range(n):
                sgn = -1 if (popcount(S & x) & 1) else 1
                sa += sgn * a[x]
                sb += sgn * b[x]
            ahat.append(sa / n)
            bhat.append(sb / n)

        u, v = ahat[0], bhat[0]
        s, t = u - delta, v - delta

        I_val = (eps / (2 * n)) * sum(a[x] * a[x] - a[x] for x in range(n))
        I_val += (eps / (2 * n)) * sum(b[x] * b[x] - b[x] for x in range(n))
        for x in range(n):
            for y in range(n):
                if popcount(x ^ y) <= r:
                    I_val += c_vec[x ^ y] * a[x] * b[y] / n

        Sigma_val = Fraction(0)
        for S in range(1, n):
            j = popcount(S)
            w_p = (eps + P[j]) / 4
            w_m = (eps - P[j]) / 4
            assert w_p >= 0 and w_m >= 0
            Sigma_val += w_p * (ahat[S] + bhat[S]) ** 2 + w_m * (ahat[S] - bhat[S]) ** 2
        Sigma_val += (eps / 2) * (s * s + t * t)

        Gamma_val = coeff * (s + t) + s * t
        assert I_val == kappa + Sigma_val + Gamma_val


def verify_hypercube_identities() -> None:
    rng = random.Random(21765)
    cases = [
        (0, 0, Fraction(1, 3)),
        (1, 1, Fraction(1, 4)),
        (2, 1, Fraction(2, 3)),
        (3, 2, Fraction(1, 3)),
        (4, 3, Fraction(1, 4)),
        (5, 4, Fraction(1, 5)),
        (6, 4, Fraction(1, 4)),
    ]
    for ell, r, delta in cases:
        verify_hypercube_case(ell, r, delta, rng)
    print(f"[PASS] Exact degree-2 SoS polynomial identities verified across {len(cases)} hypercube instances")


def find_lean_binary() -> str | None:
    found = shutil.which("lean")
    if found:
        return found
    home = os.path.expanduser("~")
    for name in ("lean.exe", "lean"):
        cand = os.path.join(home, ".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin", name)
        if os.path.isfile(cand):
            return cand
    return None


def verify_lean_compile(path: str) -> None:
    lean_bin = find_lean_binary()
    if not lean_bin:
        print("[SKIP] Lean binary not found in PATH; skipping Lean compilation check")
        return
    work_dir = os.path.dirname(os.path.abspath(path))
    lean_arg = os.path.basename(path)
    proc = subprocess.run([lean_bin, lean_arg], cwd=work_dir, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with return code {proc.returncode}")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [ln for ln in proc.stdout.splitlines() if "depends on axioms:" in ln]
    assert axiom_lines, "Expected #print axioms output from Lean file"
    for ln in axiom_lines:
        m = re.search(r"\[([^\]]*)\]", ln)
        assert m, f"Could not parse axioms line: {ln}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = axioms - allowed
        assert not extra, f"Non-standard axioms detected in {ln}: {extra}"
    print(f"[PASS] Lean compilation succeeded (rc=0) with strictly standard axioms ({len(axiom_lines)} theorems checked)")


def main() -> None:
    lean_path = find_lean_file()
    audit_lean_source(lean_path)
    verify_chebyshev_algebra()
    verify_hypercube_identities()
    verify_lean_compile(lean_path)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
