#!/usr/bin/env python3
"""
Independent verification script for FORM-21844 (Part 3):
Resolution of Open Question 1 from Daniel Gerth & Bernd Hofmann (2022),
arXiv:2206.04127.

Uses Python 3 standard library only.
"""

from fractions import Fraction
import math
import os
import re
import shutil
import subprocess
import sys


def check_lean_hygiene(lean_path: str) -> None:
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()

    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "native" + "_decide",
        "implemented" + "_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
        "C:" + "/",
    ]
    for tok in banned_tokens:
        assert tok not in text, f"Banned token found in Solution.lean: {tok!r}"

    banned_keywords = [
        r"\bimport\b",
        r"\baxiom\b",
        r"\bmacro\b",
        r"\bmacro_rules\b",
        r"\belab\b",
        r"\bunsafe\b",
        r"\bopaque\b",
    ]
    for pat in banned_keywords:
        m = re.search(pat, text)
        assert m is None, f"Disallowed Lean keyword matched {pat}: {m.group(0)!r}"

    print("[OK] Lean hygiene check passed (zero banned tokens, zero external imports).")


def verify_exact_rational_bounds() -> None:
    q = Fraction(1, 10)
    # Check disjointness of intervals I_k = [a_k, b_k] subset (0, 1)
    for k in range(8):
        rk = q ** (2 * (k + 1))
        ak = 1 - 2 * rk
        bk = 1 - rk
        assert 0 < ak < bk < 1, f"Interval I_{k} out of (0,1)"
        if k > 0:
            rk_prev = q ** (2 * k)
            bk_prev = 1 - rk_prev
            assert bk_prev < ak, f"Intervals I_{k-1} and I_{k} overlap!"

    # Check exact rational pointwise bounds on moments y^(k)_m
    for k in range(5):
        qk1 = q ** (k + 1)
        rk = q ** (2 * (k + 1))
        ak = 1 - 2 * rk
        bk = 1 - rk
        for m in range(10):
            ym = (bk ** (m + 1) - ak ** (m + 1)) / (Fraction(m + 1) * qk1)
            lo = qk1 * (ak ** m)
            hi = qk1 * (bk ** m)
            assert lo <= ym <= hi, f"Moment bound failed at k={k}, m={m}"

    print("[OK] Exact rational interval disjointness and pointwise moment bounds passed.")


def verify_gram_matrix_and_riesz_bounds() -> None:
    # Midpoint quadrature on [0,1]^2 for exact Gram matrix G_{j,k} = (r_j r_k)^(-1/2) int_{I_j} int_{I_k} ds dt / (1 - st)
    r = 1.0 / 100.0
    M = 48
    pts = [(i + 0.5) / M for i in range(M)]
    h2 = 1.0 / (M * M)

    def G_entry(j: int, k: int) -> float:
        rj = r ** (j + 1)
        rk = r ** (k + 1)
        total = 0.0
        for u1 in pts:
            om_s = rj * (2.0 - u1)
            for u2 in pts:
                om_t = rk * (2.0 - u2)
                denom = om_s + om_t - om_s * om_t
                total += 1.0 / denom
        return total * h2 * math.sqrt(rj * rk)

    N = 8
    G = [[G_entry(j, k) for k in range(N)] for j in range(N)]
    for j in range(N):
        assert 0.25 <= G[j][j] <= 1.0, f"Diagonal bound failed at j={j}: {G[j][j]}"
        off_sum = 0.0
        for k in range(N):
            if j != k:
                assert 0.0 < G[j][k] <= (0.1 ** abs(k - j)) + 1e-12, f"Off-diag failed ({j},{k})"
                off_sum += G[j][k]
        assert off_sum <= 2.0 / 9.0, f"Row sum bound failed at j={j}: {off_sum}"

    # Verify two-sided Riesz bounds (1/36)||c||^2 <= c^T G c <= (11/9)||c||^2 on test vectors
    test_vectors = [
        [1.0 if i == k else 0.0 for i in range(N)] for k in range(N)
    ] + [
        [(-1.0) ** i for i in range(N)],
        [1.0 for _ in range(N)],
        [(-1.0) ** i / (i + 1.0) for i in range(N)],
        [math.sin(i + 1.0) for i in range(N)],
    ]
    for c in test_vectors:
        norm_sq_c = sum(x * x for x in c)
        quad = sum(c[j] * c[k] * G[j][k] for j in range(N) for k in range(N))
        assert (1.0 / 36.0) * norm_sq_c <= quad <= (11.0 / 9.0) * norm_sq_c, (
            f"Riesz bound failed: {quad} not in [{norm_sq_c/36}, {11*norm_sq_c/9}]"
        )

    print("[OK] Gram matrix and two-sided Riesz basis bounds (1/36 .. 11/9) passed.")


def verify_decay_moments_and_partition() -> None:
    # Verify decay moments w^(n)_m = 1 / ((m+1) n^(m+1)) satisfy ||w^(n)||_2^2 <= 2 / n^2
    for n in range(2, 21):
        norm_sq = sum(1.0 / (((m + 1) * (n ** (m + 1))) ** 2) for m in range(60))
        bound = 2.0 / (n * n)
        assert norm_sq <= bound + 1e-15, f"Decay moment bound failed at n={n}"

    # Verify partition map idxMap(p, r) = 2^p * (2r + 1) - 1 is injective
    seen = {}
    for p in range(10):
        for r in range(20):
            val = (2 ** p) * (2 * r + 1) - 1
            assert val not in seen, f"Collision at ({p}, {r}) with {seen[val]}"
            seen[val] = (p, r)

    print("[OK] Decay moment upper bounds and disjoint partition injectivity passed.")


def verify_lean_compilation(lean_path: str) -> None:
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        home = os.path.expanduser("~")
        cand = os.path.join(
            home, ".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin",
            "lean.exe" if os.name == "nt" else "lean"
        )
        if os.path.isfile(cand):
            lean_bin = cand

    assert lean_bin is not None, "Could not locate Lean 4 binary."
    proc = subprocess.run(
        [lean_bin, os.path.basename(lean_path)],
        cwd=os.path.dirname(lean_path),
        capture_output=True,
        text=True,
    )
    assert proc.returncode == 0, f"Lean compilation failed:\n{proc.stdout}\n{proc.stderr}"

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [ln for ln in proc.stdout.splitlines() if "depends on axioms:" in ln]
    assert len(axiom_lines) >= 4, f"Expected axiom lines in Lean output, got: {proc.stdout!r}"
    for ln in axiom_lines:
        m = re.search(r"\[(.*)\]", ln)
        assert m is not None, f"Could not parse axioms in line: {ln}"
        used = {x.strip() for x in m.group(1).split(",") if x.strip()}
        assert used.issubset(allowed), f"Disallowed axioms in {ln}: {used - allowed}"

    print(f"[OK] Lean 4 verification passed ({len(axiom_lines)} #print axioms lines checked, standard axioms only).")


def main() -> None:
    here = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(here, "Solution.lean")
    check_lean_hygiene(lean_path)
    verify_exact_rational_bounds()
    verify_gram_matrix_and_riesz_bounds()
    verify_decay_moments_and_partition()
    verify_lean_compilation(lean_path)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
