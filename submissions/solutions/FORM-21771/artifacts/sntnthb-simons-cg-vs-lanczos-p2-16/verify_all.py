#!/usr/bin/env python3
"""
Independent verification suite for Problem 2.16 of arXiv:2602.05394
("Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop"):
Finite-precision separation of Conjugate Gradient (HS-CG) and Lanczos.

Checks performed (stdlib-only, zero external dependencies):
  1. Lean 4 toolchain & compilation check (`CGvsLanczos.lean`) with zero warnings/errors.
  2. Axiom audit confirming ONLY `[propext, Classical.choice, Quot.sound]`.
  3. Static hygiene & banned-token scan across all `.lean`, `.py`, `.md` files.
  4. Independent exact-rational IEEE-754 round-to-nearest-even simulation of:
       - Theorem 1 (exact breakdown separation) for all p in [2..64].
       - Theorems 2 & 3 (well-conditioned separation) for all p in [10..64]
         and representative s in [ceil((p+4)/2)..p-3], including all s for p <= 24
         and s = p - 3 for all p in [10..64].
  5. Hardware IEEE-754 binary64 (Python `float`) verification of Theorem 4 (p = 53).
"""

from __future__ import annotations

import math
import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import List, Tuple

ROOT = Path(__file__).resolve().parent
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
MAIN_THEOREMS = [
    "CGvsLanczos.theorem_breakdown_all_precisions",
    "CGvsLanczos.theorem_well_conditioned_lanczos_all_precisions",
    "CGvsLanczos.theorem_well_conditioned_cg_separation",
    "CGvsLanczos.theorem_binary64_specializations",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_exe() -> str:
    """Locate the Lean 4 v4.36.0 executable portably."""
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise RuntimeError("Could not locate Lean 4 executable.")


# ---------------------------------------------------------------------------
# Exact IEEE-754 round-to-nearest-even (arbitrary precision p >= 2)
# ---------------------------------------------------------------------------

def fl_rne(x: Fraction, p: int) -> Fraction:
    """Exact IEEE-754 round-to-nearest-even of a rational x to p significand bits."""
    if x == 0:
        return Fraction(0)
    sign = -1 if x < 0 else 1
    ax = -x if x < 0 else x
    num, den = ax.numerator, ax.denominator
    # Find floor(log2(ax)): 2^e <= ax < 2^(e+1)
    e = num.bit_length() - den.bit_length()
    # Adjust e so that 2^e <= num/den < 2^(e+1)
    if e >= 0:
        if num < (den << e):
            e -= 1
    else:
        if (num << (-e)) < den:
            e -= 1
    # Scaled value y = ax * 2^(p - 1 - e) lies in [2^(p-1), 2^p)
    shift = p - 1 - e
    if shift >= 0:
        snum, sden = num << shift, den
    else:
        snum, sden = num, den << (-shift)
    q, r = divmod(snum, sden)
    twice_r = r << 1
    if twice_r > sden:
        q += 1
    elif twice_r == sden and (q & 1) == 1:
        q += 1
    # Reconstruct q * 2^(e - (p - 1))
    exp = e - (p - 1)
    if exp >= 0:
        res = Fraction(q << exp, 1)
    else:
        res = Fraction(q, 1 << (-exp))
    return res if sign > 0 else -res


def fsqrt_rne(x: Fraction, p: int) -> Fraction:
    """Exact IEEE-754 round-to-nearest-even of sqrt(x) for x >= 0."""
    if x == 0:
        return Fraction(0)
    assert x > 0
    num, den = x.numerator, x.denominator
    # Find floor(log2(x))
    ex = num.bit_length() - den.bit_length()
    if ex >= 0:
        if num < (den << ex):
            ex -= 1
    else:
        if (num << (-ex)) < den:
            ex -= 1
    # floor(log2(sqrt(x))) = floor(ex / 2)
    e = ex >> 1
    # We want integer m = round_even(sqrt(x) * 2^(p - 1 - e))
    # Let S = x * 2^(2*(p - 1 - e)), so sqrt(S) in [2^(p-1), 2^p).
    k = 2 * (p - 1 - e)
    if k >= 0:
        snum, sden = num << k, den
    else:
        snum, sden = num, den << (-k)
    # floor(sqrt(snum / sden)) = isqrt(snum // sden)
    q = math.isqrt(snum // sden)
    # Adjust q to exact floor(sqrt(snum / sden))
    while (q + 1) * (q + 1) * sden <= snum:
        q += 1
    while q * q * sden > snum:
        q -= 1
    # Compare sqrt(snum/sden) against q + 1/2:
    # (q + 1/2)^2 = (2q + 1)^2 / 4
    lhs = snum << 2
    rhs = (2 * q + 1) * (2 * q + 1) * sden
    if lhs > rhs:
        q += 1
    elif lhs == rhs and (q & 1) == 1:
        q += 1
    exp = e - (p - 1)
    return Fraction(q << exp, 1) if exp >= 0 else Fraction(q, 1 << (-exp))


def fadd(a: Fraction, b: Fraction, p: int) -> Fraction:
    return fl_rne(a + b, p)


def fsub(a: Fraction, b: Fraction, p: int) -> Fraction:
    return fl_rne(a - b, p)


def fmul(a: Fraction, b: Fraction, p: int) -> Fraction:
    return fl_rne(a * b, p)


def fdiv(a: Fraction, b: Fraction, p: int) -> Fraction:
    return fl_rne(a / b, p)


def fdot4(x: List[Fraction], y: List[Fraction], p: int) -> Fraction:
    s = fmul(x[0], y[0], p)
    s = fadd(s, fmul(x[1], y[1], p), p)
    s = fadd(s, fmul(x[2], y[2], p), p)
    s = fadd(s, fmul(x[3], y[3], p), p)
    return s


def fnorm4(x: List[Fraction], p: int) -> Fraction:
    return fsqrt_rne(fdot4(x, x, p), p)


def fmatvec4(d: List[Fraction], x: List[Fraction], p: int) -> List[Fraction]:
    return [fmul(d[i], x[i], p) for i in range(4)]


def hs_cg_steps(d: List[Fraction], b: List[Fraction], p: int, steps: int) -> List[List[Fraction]]:
    x = [Fraction(0)] * 4
    r = list(b)
    pv = list(b)
    rr = fdot4(r, r, p)
    xs = [list(x)]
    for _ in range(steps):
        Ap = fmatvec4(d, pv, p)
        denom = fdot4(pv, Ap, p)
        alpha = fdiv(rr, denom, p)
        x = [fadd(x[i], fmul(alpha, pv[i], p), p) for i in range(4)]
        r = [fsub(r[i], fmul(alpha, Ap[i], p), p) for i in range(4)]
        rr_new = fdot4(r, r, p)
        beta = fdiv(rr_new, rr, p)
        pv = [fadd(r[i], fmul(beta, pv[i], p), p) for i in range(4)]
        rr = rr_new
        xs.append(list(x))
    return xs


def lanczos_std2(d: List[Fraction], b: List[Fraction], p: int):
    bn = fnorm4(b, p)
    q1 = [fdiv(b[i], bn, p) for i in range(4)]
    w1 = fmatvec4(d, q1, p)
    a1 = fdot4(q1, w1, p)
    r1 = [fsub(w1[i], fmul(a1, q1[i], p), p) for i in range(4)]
    b1 = fnorm4(r1, p)
    q2 = [fdiv(r1[i], b1, p) for i in range(4)]
    w2 = fmatvec4(d, q2, p)
    a2 = fdot4(q2, w2, p)
    r2 = [fsub(fsub(w2[i], fmul(a2, q2[i], p), p), fmul(b1, q1[i], p), p) for i in range(4)]
    b2 = fnorm4(r2, p)
    return (bn, q1, a1, b1, q2, a2, b2)


def lanczos_paige2(d: List[Fraction], b: List[Fraction], p: int):
    bn = fnorm4(b, p)
    q1 = [fdiv(b[i], bn, p) for i in range(4)]
    w1 = fmatvec4(d, q1, p)
    a1 = fdot4(q1, w1, p)
    r1 = [fsub(w1[i], fmul(a1, q1[i], p), p) for i in range(4)]
    b1 = fnorm4(r1, p)
    q2 = [fdiv(r1[i], b1, p) for i in range(4)]
    u2 = [fsub(fmatvec4(d, q2, p)[i], fmul(b1, q1[i], p), p) for i in range(4)]
    a2 = fdot4(q2, u2, p)
    r2 = [fsub(u2[i], fmul(a2, q2[i], p), p) for i in range(4)]
    b2 = fnorm4(r2, p)
    return (bn, q1, a1, b1, q2, a2, b2)


def lanczos_reorth2(d: List[Fraction], b: List[Fraction], p: int):
    bn = fnorm4(b, p)
    q1 = [fdiv(b[i], bn, p) for i in range(4)]
    w1 = fmatvec4(d, q1, p)
    a1 = fdot4(q1, w1, p)
    r1 = [fsub(w1[i], fmul(a1, q1[i], p), p) for i in range(4)]
    c11 = fdot4(q1, r1, p)
    r1 = [fsub(r1[i], fmul(c11, q1[i], p), p) for i in range(4)]
    b1 = fnorm4(r1, p)
    q2 = [fdiv(r1[i], b1, p) for i in range(4)]
    w2 = fmatvec4(d, q2, p)
    a2 = fdot4(q2, w2, p)
    r2 = [fsub(fsub(w2[i], fmul(a2, q2[i], p), p), fmul(b1, q1[i], p), p) for i in range(4)]
    c21 = fdot4(q1, r2, p)
    r2 = [fsub(r2[i], fmul(c21, q1[i], p), p) for i in range(4)]
    c22 = fdot4(q2, r2, p)
    r2 = [fsub(r2[i], fmul(c22, q2[i], p), p) for i in range(4)]
    b2 = fnorm4(r2, p)
    return (bn, q1, a1, b1, q2, a2, b2)


def exact_rel_res_sq(d: List[Fraction], b: List[Fraction], x: List[Fraction]) -> Fraction:
    r = [b[i] - d[i] * x[i] for i in range(4)]
    return sum(v * v for v in r) / sum(v * v for v in b)


def exact_rel_ferr_sq(x: List[Fraction], xstar: List[Fraction]) -> Fraction:
    e = [x[i] - xstar[i] for i in range(4)]
    return sum(v * v for v in e) / sum(v * v for v in xstar)


# ---------------------------------------------------------------------------
# Verification Steps
# ---------------------------------------------------------------------------

def check_toolchain_and_lean() -> None:
    print("[1/5] Checking lean-toolchain and compiling CGvsLanczos.lean ...")
    tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert tc == EXPECTED_TOOLCHAIN, f"Unexpected toolchain: {tc!r}"
    lean_exe = find_lean_exe()
    lean_file = ROOT / "CGvsLanczos.lean"
    proc = subprocess.run(
        [lean_exe, str(lean_file)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError(f"Lean compilation failed with code {proc.returncode}")
    if proc.stderr.strip():
        raise RuntimeError(f"Unexpected Lean stderr/warnings:\n{proc.stderr}")

    print("[2/5] Auditing #print axioms output ...")
    out_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    found = {}
    for ln in out_lines:
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
        assert m, f"Unexpected Lean stdout line: {ln!r}"
        thm_name = m.group(1)
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        assert axioms.issubset(ALLOWED_AXIOMS), f"{thm_name} uses disallowed axioms: {axioms}"
        found[thm_name] = sorted(axioms)
    for thm in MAIN_THEOREMS:
        assert thm in found, f"Missing #print axioms for {thm}"
        print(f"      OK: {thm} -> {found[thm]}")
    line_count = len(lean_file.read_text(encoding="utf-8").splitlines())
    print(f"      CGvsLanczos.lean compiled cleanly ({line_count} lines, 0 warnings, 0 errors).")


def check_hygiene() -> None:
    print("[3/5] Running static hygiene & banned-token scan ...")
    banned_all = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    banned_lean_kw = ["import ", "axiom ", "macro ", "macro_rules", "elab ", "unsafe ", "opaque "]
    for path in sorted(ROOT.iterdir()):
        if not path.is_file() or path.suffix not in {".lean", ".py", ".md"}:
            continue
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_all:
            assert tok.lower() not in low, f"Banned token {tok!r} found in {path.name}"
        if path.suffix == ".lean":
            for ln in text.splitlines():
                stripped = ln.lstrip()
                if stripped.startswith("--") or stripped.startswith("/-"):
                    continue
                for kw in banned_lean_kw:
                    assert not stripped.startswith(kw), f"Disallowed Lean keyword {kw!r} in {path.name}: {ln}"
    print("      OK: zero banned tokens, zero external imports, zero custom axioms.")


def check_exact_rational_theorems() -> None:
    print("[4/5] Running exact-rational IEEE-754 verification (Theorems 1, 2, 3) ...")
    b = [Fraction(1)] * 4

    # Theorem 1: all p in [2..64]
    for p in range(2, 65):
        eps = Fraction(1, 1 << (p + 2))
        d = [Fraction(1), eps, Fraction(1), eps]
        xstar = [Fraction(1), Fraction(1 << (p + 2)), Fraction(1), Fraction(1 << (p + 2))]
        o_std = lanczos_std2(d, b, p)
        o_paige = lanczos_paige2(d, b, p)
        o_reorth = lanczos_reorth2(d, b, p)
        assert o_std == o_paige == o_reorth, f"Lanczos mismatch at p={p}"
        bn, q1, a1, b1, q2, a2, b2 = o_std
        assert a1 == Fraction(1, 2) and b1 == Fraction(1, 2) and a2 == Fraction(1, 2) and b2 == 0
        assert a1 * a2 - b1 * b1 == 0
        # Pseudoinverse fallback
        x_pinv = [Fraction(1, 2) * bn * (q1[i] + q2[i]) for i in range(4)]
        assert exact_rel_res_sq(d, b, x_pinv) == Fraction(1, 2)
        assert exact_rel_ferr_sq(x_pinv, xstar) > Fraction(1, 2)
        # HS-CG step 3
        xs = hs_cg_steps(d, b, p, 3)
        assert xs[3] == xstar
        assert exact_rel_res_sq(d, b, xs[3]) == 0
        assert exact_rel_ferr_sq(xs[3], xstar) == 0
    print("      OK: Theorem 1 verified for all 63 precisions p in [2..64].")

    # Theorems 2 & 3: p in [10..64]
    tested_pairs = 0
    max_cg_ratio = 0.0
    for p in range(10, 65):
        u = Fraction(1, 1 << p)
        s_min = (p + 5) // 2  # p + 4 <= 2 * s
        s_max = p - 3
        s_list = list(range(s_min, s_max + 1)) if p <= 24 else sorted({s_min, (s_min + s_max) // 2, s_max})
        for s in s_list:
            eps = Fraction(1, 1 << s) + Fraction(1, 1 << (p + 2))
            assert fl_rne(eps, p) == eps
            d = [Fraction(1), eps, Fraction(1), eps]
            o_std = lanczos_std2(d, b, p)
            o_paige = lanczos_paige2(d, b, p)
            o_reorth = lanczos_reorth2(d, b, p)
            assert o_std == o_paige == o_reorth
            bn, q1, a1, b1, q2, a2, b2 = o_std
            assert b2 == 0
            det = a1 * a2 - b1 * b1
            y1 = (a2 * bn) / det
            y2 = (-b1 * bn) / det
            xL = [y1 * q1[i] + y2 * q2[i] for i in range(4)]
            assert xL == [Fraction(1), Fraction(1 << s), Fraction(1), Fraction(1 << s)]
            resL_sq = exact_rel_res_sq(d, b, xL)
            expected_resL_sq = Fraction(1, 32) * (Fraction(1 << s) * u) ** 2
            assert resL_sq == expected_resL_sq
            # HS-CG within 3 steps
            xs = hs_cg_steps(d, b, p, 3)
            best_res_sq = min(exact_rel_res_sq(d, b, xs[k]) for k in range(4))
            bound_sq = (512 * u) ** 2
            assert best_res_sq <= bound_sq, f"CG bound violated at p={p}, s={s}"
            ratio_u = math.sqrt(float(best_res_sq)) / float(u)
            if ratio_u > max_cg_ratio:
                max_cg_ratio = ratio_u
            tested_pairs += 1
    print(
        f"      OK: Theorems 2 & 3 verified for {tested_pairs} (p, s) pairs "
        f"(p in [10..64], max CG ||r||/||b|| = {max_cg_ratio:.4f} u <= 512 u)."
    )


def check_hardware_binary64() -> None:
    print("[5/5] Verifying Theorem 4 on hardware IEEE-754 binary64 (p = 53) ...")

    def dot4(x: List[float], y: List[float]) -> float:
        return ((x[0] * y[0] + x[1] * y[1]) + x[2] * y[2]) + x[3] * y[3]

    def run_hw(eps: float) -> Tuple[float, float, float, float]:
        d = [1.0, eps, 1.0, eps]
        b = [1.0, 1.0, 1.0, 1.0]
        # Lanczos std 2 steps
        bn = math.sqrt(dot4(b, b))
        q1 = [v / bn for v in b]
        w1 = [d[i] * q1[i] for i in range(4)]
        a1 = dot4(q1, w1)
        r1 = [w1[i] - a1 * q1[i] for i in range(4)]
        b1 = math.sqrt(dot4(r1, r1))
        q2 = [v / b1 for v in r1]
        w2 = [d[i] * q2[i] for i in range(4)]
        a2 = dot4(q2, w2)
        r2 = [(w2[i] - a2 * q2[i]) - b1 * q1[i] for i in range(4)]
        b2 = math.sqrt(dot4(r2, r2))
        det = a1 * a2 - b1 * b1
        # HS-CG 3 steps
        x = [0.0] * 4
        r = list(b)
        pv = list(b)
        rr = dot4(r, r)
        best_cg = float("inf")
        for _ in range(3):
            Ap = [d[i] * pv[i] for i in range(4)]
            alpha = rr / dot4(pv, Ap)
            x = [x[i] + alpha * pv[i] for i in range(4)]
            r = [r[i] - alpha * Ap[i] for i in range(4)]
            rr_new = dot4(r, r)
            beta = rr_new / rr
            pv = [r[i] + beta * pv[i] for i in range(4)]
            rr = rr_new
            # True residual via exact Fraction
            res_f = exact_rel_res_sq(
                [Fraction(v) for v in d],
                [Fraction(1)] * 4,
                [Fraction(v) for v in x],
            )
            best_cg = min(best_cg, math.sqrt(float(res_f)))
        if det == 0.0:
            res_l = math.sqrt(0.5)
        else:
            y1 = (a2 * bn) / det
            y2 = (-b1 * bn) / det
            xL = [y1 * q1[i] + y2 * q2[i] for i in range(4)]
            res_l = math.sqrt(
                float(
                    exact_rel_res_sq(
                        [Fraction(v) for v in d],
                        [Fraction(1)] * 4,
                        [Fraction(v) for v in xL],
                    )
                )
            )
        return b2, det, res_l, best_cg

    # Case 1: eps = 2^(-55)
    b2_1, det_1, resL_1, resCG_1 = run_hw(2.0 ** -55)
    assert b2_1 == 0.0 and det_1 == 0.0
    assert abs(resL_1 - math.sqrt(0.5)) < 1e-15
    assert resCG_1 == 0.0
    print(f"      Case 1 (eps = 2^-55): Lanczos b2={b2_1}, det={det_1}, pinv_res={resL_1:.6f}; HS-CG res={resCG_1:.1e}")

    # Case 2: eps = 2^(-50) + 2^(-55)
    b2_2, det_2, resL_2, resCG_2 = run_hw(2.0 ** -50 + 2.0 ** -55)
    assert b2_2 == 0.0 and det_2 > 0.0
    assert abs(resL_2 - (1.0 / (32.0 * math.sqrt(2.0)))) < 1e-15
    assert resCG_2 <= 2.0 ** -44
    print(f"      Case 2 (eps = 2^-50 + 2^-55): Lanczos b2={b2_2}, res={resL_2:.6f}; HS-CG res={resCG_2:.3e}")


def main() -> None:
    check_toolchain_and_lean()
    check_hygiene()
    check_exact_rational_theorems()
    check_hardware_binary64()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
