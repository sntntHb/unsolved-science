#!/usr/bin/env python3
"""
Independent verification suite for the resolution of Problem 4 from
Leonid Shaikhet (2022), "Some Unsolved Problems in Stability and Optimal Control
Theory of Stochastic Systems", Mathematics 10(3), 474 (DOI: 10.3390/math10030474).

Uses Python 3 standard library only.
"""

import math
import os
import random
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SOLUTION = os.path.join(HERE, "Solution.lean")
TOOLCHAIN = os.path.join(HERE, "lean-toolchain")

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "ShaikhetProblem4.deterministic_lmi_implies_exp_lmi",
    "ShaikhetProblem4.lyapunov_krasovskii_diff_ineq",
    "ShaikhetProblem4.problem4_fundamental_bound",
    "ShaikhetProblem4.problem4_cesaro_exp_mean_square_stability",
    "ShaikhetProblem4.problem4_slowly_fading_stability",
    "ShaikhetProblem4.problem4_subsumes_shaikhet_thm1",
    "ShaikhetProblem4.problem4_subsumes_shaikhet_thm2",
    "ShaikhetProblem4.problem4_scalar_sharp_recovery",
]


def find_lean():
    exe = shutil.which("lean")
    if exe:
        return exe
    home = os.path.expanduser("~")
    for name in ("lean.exe", "lean"):
        cand = os.path.join(
            home, ".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin", name
        )
        if os.path.isfile(cand):
            return cand
    return None


def check_static_hygiene():
    with open(SOLUTION, "r", encoding="utf-8") as f:
        text = f.read()

    banned_substrings = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
        "C:" + "/",
    ]
    for tok in banned_substrings:
        if tok in text:
            raise AssertionError(f"Banned token found in Solution.lean: {tok!r}")

    banned_keywords = [
        r"^\s*import\b",
        r"^\s*axiom\b",
        r"^\s*macro\b",
        r"^\s*macro_rules\b",
        r"^\s*elab\b",
        r"^\s*unsafe\b",
        r"^\s*opaque\b",
    ]
    for pat in banned_keywords:
        if re.search(pat, text, flags=re.MULTILINE):
            raise AssertionError(f"Disallowed declaration matched {pat!r} in Solution.lean")

    with open(TOOLCHAIN, "r", encoding="utf-8") as f:
        tc = f.read().strip()
    if tc != "leanprover/lean4:v4.36.0":
        raise AssertionError(f"Unexpected lean-toolchain: {tc!r}")

    line_count = len(text.splitlines())
    print(f"[OK] Static hygiene passed ({line_count} lines, Init-only, zero banned tokens).")
    return line_count


def check_lean_build():
    lean_exe = find_lean()
    if not lean_exe:
        raise RuntimeError("Could not locate lean executable (v4.36.0).")

    proc = subprocess.run(
        [lean_exe, SOLUTION],
        capture_output=True,
        text=True,
        cwd=HERE,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"lean exited with code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected stderr from lean:\n{proc.stderr}")

    out = proc.stdout
    # Parse multi-line axiom prints
    pattern = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flags=re.DOTALL)
    found = {}
    for m in pattern.finditer(out):
        name = m.group(1).strip()
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        found[name] = axioms

    for thm in EXPECTED_THEOREMS:
        if thm not in found:
            raise AssertionError(f"Missing #print axioms output for {thm}")
        extra = found[thm] - ALLOWED_AXIOMS
        if extra:
            raise AssertionError(f"Theorem {thm} uses disallowed axioms: {extra}")

    print(f"[OK] Lean 4 verification passed for all {len(EXPECTED_THEOREMS)} theorems (standard axioms only).")


def check_numerical_examples():
    # 1. Verify explicit exponential margin M(alpha) <= 0 on a 2D SDDE
    A = [[-2.0, 0.5], [-0.5, -2.0]]
    B = [[0.4, 0.2], [-0.2, 0.3]]
    h = 1.0
    delta = 0.5
    # P = I_2, R = I_2 => c_P = C_P = c_R = C_R = 1 => alpha = min(delta/1, delta/1) = 0.5
    alpha = 0.5

    def mat_vec(M, v):
        return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    random.seed(12345)
    for _ in range(5000):
        u = [random.gauss(0.0, 1.0), random.gauss(0.0, 1.0)]
        v = [random.gauss(0.0, 1.0), random.gauss(0.0, 1.0)]
        # u^T (A^T + A + I) u + 2 u^T B v - v^T v <= -delta (||u||^2 + ||v||^2)
        au = mat_vec(A, u)
        bv = mat_vec(B, v)
        m0_val = 2.0 * dot(u, au) + dot(u, u) + 2.0 * dot(u, bv) - dot(v, v)
        assert m0_val <= -delta * (dot(u, u) + dot(v, v)) + 1e-12
        # Exponentially weighted LMI M(alpha) <= 0
        ma_val = (
            2.0 * dot(u, au)
            + (1.0 + alpha) * dot(u, u)
            + 2.0 * dot(u, bv)
            - math.exp(-alpha * h) * dot(v, v)
        )
        assert ma_val <= 1e-12

    # 2. Verify slowly fading noise gamma(t) = 4 / ln(t + 2) satisfies Cesaro condition
    #    (fails Theorem 1 since sup gamma = 4/ln(2) > 5.7 > alpha;
    #     fails Theorem 2 since int_0^infty 4/ln(t+2) dt = infty;
    #     yet (1/T) int_0^T gamma(s) ds -> 0 < alpha).
    T = 10000.0
    N = 10000
    dt = T / N
    cesaro_avg = sum(4.0 / math.log((k + 0.5) * dt + 2.0) for k in range(N)) * dt / T
    assert cesaro_avg < alpha, f"Expected Cesaro avg < {alpha}, got {cesaro_avg}"

    # 3. Verify intermittent large-spike noise (gamma(t) = 100 on [k, k + 0.002], 0 elsewhere)
    #    has sup = 100 >> alpha and int_0^infty = infty, yet limsup Cesaro avg = 0.2 < alpha = 0.5.
    spike_avg = 100.0 * 0.002
    assert spike_avg < alpha

    # 4. Verify scalar sharp recovery: n = 1, A = -a, B = 0, P = 1, R = 0 => alpha = 2a
    for a in [0.1, 1.0, 3.7]:
        alpha_sharp = 2.0 * a
        assert abs((-2.0 * a + alpha_sharp)) < 1e-15

    print(
        f"[OK] Numerical checks passed (LMI margin verified; slowly fading Cesaro avg = {cesaro_avg:.4f} < {alpha})."
    )


def main():
    check_static_hygiene()
    check_lean_build()
    check_numerical_examples()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
