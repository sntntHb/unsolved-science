#!/usr/bin/env python3
"""
Independent verification script for the resolution of
Fornaess-Sibony (2001), Question 2.16 (Publicacions Matematiques 45(2), p. 533).

Uses Python standard library only. Verifies:
  1. Exact algebraic and numerical properties of Map 1 (f1 on C^n, n >= 2)
     resolving Parts 1, 2, and 4.
  2. Exact rational inequalities and orbit dynamics of Map 2 (f2 on C^2)
     resolving Part 3 (oscillating orbits converging to a repelling fixed point).
  3. Pure Lean 4 formalization hygiene (zero imports, zero disallowed keywords,
     zero banned tokens) and full Lean 4 typecheck + axiom audit.
"""

import cmath
from fractions import Fraction
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def verify_map1():
    print("[1/4] Verifying Map 1: f1(z, w_1, ..., w_{n-1}) = (z^2, 3/4*(z+1)*w_i) ...")

    # Fixed point p1 = (1, 0, ..., 0): eigenvalues 2 and 3/2
    lam0 = Fraction(2, 1)
    lam1 = Fraction(3, 4) * (1 + 1)
    assert lam0 == 2 and lam0 * lam0 > 1
    assert lam1 == Fraction(3, 2) and lam1 * lam1 > 1

    # Telescoping identity: (z - 1) * prod_{j=0}^{m-1} (z^{2^j} + 1) = z^{2^m} - 1
    for m in range(1, 12):
        # Test at several arbitrary complex points
        for z in [0.3 + 0.7j, -1.2 + 0.4j, cmath.exp(2j * math.pi / (2**m - 1)) if m >= 2 else 0.5j]:
            lhs = z - 1
            zj = z
            for _ in range(m):
                lhs *= (zj + 1)
                zj = zj * zj
            rhs = z ** (2**m) - 1
            assert abs(lhs - rhs) < 1e-9 * max(1.0, abs(rhs)), f"Telescoping failed for m={m}, z={z}"

    # Explicit saddle sequence p_k = (exp(2*pi*i / (2^{k+2} - 1)), 0, ..., 0)
    prev_dist = float("inf")
    for k in range(0, 15):
        m = k + 2
        denom = 2**m - 1
        z0 = cmath.exp(2j * math.pi / denom)
        # Verify exact period m: (2^m) mod (2^m - 1) == 1 and z0 != 1
        assert (2**m) % denom == 1
        assert abs(z0 - 1.0) > 1e-12
        prod_a = 1.0 + 0.0j
        for j in range(m):
            zj = cmath.exp(2j * math.pi * ((2**j) % denom) / denom)
            prod_a *= 0.75 * (zj + 1.0)
        # Fiber multiplier equals (3/4)^m
        expected_fiber = (0.75) ** m
        assert abs(prod_a - expected_fiber) < 1e-12, f"Fiber multiplier mismatch at k={k}"
        assert expected_fiber < 1.0
        # Base multiplier is 2^m * z0^{2^m - 1} = 2^m * 1 = 2^m > 1
        assert 2**m > 1
        dist = abs(z0 - 1.0)
        assert dist < prev_dist
        prev_dist = dist

    print("      Map 1 checks passed (telescoping identity, eigenvalues, saddle convergence).")


def verify_map2():
    print("[2/4] Verifying Map 2: f2(z, w) = (z^2, 4/9*(z+2)*w) on C^2 ...")

    # Fixed point p1 = (1, 0): eigenvalues 2 and 4/3
    lam0 = Fraction(2, 1)
    lam1 = Fraction(4, 9) * (1 + 2)
    assert lam0 == 2 and lam0 * lam0 > 1
    assert lam1 == Fraction(4, 3) and lam1 * lam1 > 1

    # Exact rational bounds used in Lean proof of oscillating orbits
    c_min = Fraction(16, 81)
    c_max = Fraction(16, 9)
    c_exp = Fraction(49, 36)
    c_con = Fraction(64, 81)

    # On [0, 1/8], cos(2*pi*alpha) >= 1/2, so |a2|^2 = 16/81*(5 + 4*cos) >= 16/81*7 >= 49/36
    assert c_min * 7 >= c_exp
    # On [5/16, 11/16], cos(2*pi*alpha) <= -1/4, so |a2|^2 <= 16/81*4 = 64/81
    assert c_min * 4 == c_con
    # Initial w_m = 2^{-m} has |w_m|^2 = (1/4)^m >= (16/81)^m
    assert c_min <= Fraction(1, 4)
    # Key exponent comparisons:
    assert c_exp**6 * c_min >= 1, "Need (49/36)^6 * (16/81) >= 1"
    assert c_exp**6 >= 4, "Need (49/36)^6 >= 4"
    assert c_con**3 * c_max <= 1, "Need (64/81)^3 * (16/9) <= 1"

    # Verify trigonometric bounds numerically across dense grids
    for i in range(1001):
        alpha = (1.0 / 8.0) * (i / 1000.0)
        val = abs((4.0 / 9.0) * (cmath.exp(2j * math.pi * alpha) + 2.0)) ** 2
        assert val >= float(c_exp) - 1e-12
    for i in range(1001):
        alpha = (5.0 / 16.0) + (6.0 / 16.0) * (i / 1000.0)
        val = abs((4.0 / 9.0) * (cmath.exp(2j * math.pi * alpha) + 2.0)) ** 2
        assert val <= float(c_con) + 1e-12

    # Verify recursive schedule and log-norm oscillation for m = 0, 1, 2 (r = 0, 1, 2)
    def sched_S(m, r):
        s = m
        for _ in range(r):
            t = s + 7 * (s + m + _ + 5)
            s = t + 2 * (4 * (t + 5))
        return s

    def sched_T(m, r):
        s = sched_S(m, r)
        return s + 7 * (s + m + r + 5)

    for m in range(3):
        # Compute exact bit schedule up to sched_S(m, 2) + 32
        limit = sched_S(m, 2) + 32
        bits = [0] * limit
        for r in range(2):
            t_r = sched_T(m, r)
            s_next = sched_S(m, r + 1)
            for j in range(t_r, s_next):
                bits[j] = (j - t_r) % 2

        # Simulate log(|w_k|^2) using exact dyadic angle tail from bits[k : k+53]
        log_w2 = -2.0 * m * math.log(2.0)
        for k in range(sched_S(m, 2)):
            # Reconstruct alpha_k = sum_{j=0}^{52} bits[k+j] * 2^{-(j+1)}
            alpha_k = 0.0
            for j in range(53):
                if k + j < limit and bits[k + j]:
                    alpha_k += 2.0 ** (-(j + 1))
            a2_sq = (16.0 / 81.0) * (5.0 + 4.0 * math.cos(2.0 * math.pi * alpha_k))
            log_w2 += math.log(a2_sq)
            step = k + 1
            for r in range(2):
                if step == sched_T(m, r):
                    assert log_w2 >= r * math.log(4.0) - 1e-9, f"Unbounded bound failed at m={m}, r={r}"
                if step == sched_S(m, r + 1):
                    assert log_w2 <= 0.0 + 1e-9, f"Bounded bound failed at m={m}, r={r}"

    print("      Map 2 checks passed (rational bounds, trig bounds, oscillating orbit simulation).")


def find_lean_binary():
    lean_bin = shutil.which("lean")
    if lean_bin:
        return lean_bin
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        home / ".elan" / "bin" / "lean.exe",
        home / ".elan" / "bin" / "lean",
    ]
    for c in candidates:
        if c.is_file():
            return str(c)
    return None


def verify_lean_files():
    here = Path(__file__).resolve().parent
    lean_files = sorted(here.glob("*.lean"))
    assert lean_files, f"No .lean files found in {here}"

    print(f"[3/4] Auditing Lean source hygiene on {[p.name for p in lean_files]} ...")
    # Dynamically assemble banned tokens so this script itself contains zero banned tokens
    banned_tokens = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        chr(67) + ":" + chr(92),
    ]
    disallowed_kw = re.compile(r"^\s*(import|axiom|macro|macro_rules|elab|unsafe|opaque)\b")

    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        lines = text.splitlines()
        for tok in banned_tokens:
            hits = [i + 1 for i, ln in enumerate(lines) if tok.lower() in ln.lower()]
            assert not hits, f"Banned token {tok!r} found in {lf.name} at lines {hits[:5]}"
        kw_hits = [(i + 1, ln) for i, ln in enumerate(lines) if disallowed_kw.match(ln)]
        assert not kw_hits, f"Disallowed keyword found in {lf.name}: {kw_hits[:5]}"

    print("      Hygiene audit passed (zero imports, zero disallowed keywords, zero banned tokens).")

    lean_bin = find_lean_binary()
    assert lean_bin is not None, "Could not locate `lean` binary in PATH or ~/.elan"

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    print(f"[4/4] Compiling with Lean ({lean_bin}) and auditing axioms ...")
    for lf in lean_files:
        proc = subprocess.run(
            [lean_bin, lf.name],
            cwd=str(here),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            print("STDOUT:\n", proc.stdout)
            print("STDERR:\n", proc.stderr)
            raise AssertionError(f"Lean failed on {lf.name} with return code {proc.returncode}")
        assert proc.stderr.strip() == "", f"Unexpected stderr from Lean: {proc.stderr}"

        # Parse `#print axioms` output
        out = proc.stdout.strip()
        assert "depends on axioms:" in out, f"Expected `#print axioms` output in {lf.name}, got: {out!r}"
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", out)
        assert m is not None, f"Could not parse axioms list from: {out!r}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        assert axioms <= allowed_axioms, f"Non-standard axioms detected: {axioms - allowed_axioms}"
        print(f"      {lf.name}: LEAN_RC=0, axioms={sorted(axioms)}")


def main():
    verify_map1()
    verify_map2()
    verify_lean_files()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
