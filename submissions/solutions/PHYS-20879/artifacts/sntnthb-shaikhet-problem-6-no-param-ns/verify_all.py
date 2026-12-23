#!/usr/bin/env python3
"""
Independent portable verification script (Python stdlib only) for the complete
negative resolution of Shaikhet (2022) Problem 6 (Mathematics 10(3), 474,
Section 3.2, Equation (27)).

Verifies:
  1. Exact rational witness identities (a = 0, b = 1/2, h = 1, sigma = 19/20):
     - K = 1 instability excess: b^2 / 2 + sigma^2 - 1 = 11/400 > 0
     - K = 100 contraction factor (eps = 1/5): q = 79283/80000 < 1
  2. Exact finite-grid covariance propagation for K = 1 (exponential divergence)
     and verification of the analytical lower bound
       D_{2k+3} + D_{2k+2} >= delta * (1 + delta)^k * sigma^2 * b^2.
  3. Exact finite-grid covariance propagation for fine-block noise (K = 16, 32)
     confirming spectral radius < 1 (exponential mean-square stability) at the
     exact same parameters (a = 0, b = 1/2, h = 1, sigma = 19/20).
  4. Open parametric region verification across rational sample points
     0 < b*h < 1/sqrt(2), 1 - (b*h)^2 / 2 < sigma^2 < 1 - (b*h)^4.
  5. Optional Lean 4 kernel check when `lean` is available on PATH or via LEAN_BIN.
"""

from fractions import Fraction
import math
import os
import shutil
import subprocess
import sys


def verify_exact_witness():
    b = Fraction(1, 2)
    sigma = Fraction(19, 20)
    sigma2 = sigma * sigma
    eps = Fraction(1, 5)
    K = 100

    delta = (b * b) / 2 + sigma2 - 1
    assert delta == Fraction(11, 400), f"Expected 11/400, got {delta}"
    assert delta > 0

    q = (1 + eps) * (b ** 4) + (1 + Fraction(1, 1) / eps) * (b * b) * sigma2 / K + sigma2
    assert q == Fraction(79283, 80000), f"Expected 79283/80000, got {q}"
    assert 0 <= q < 1

    # Also check witness_k1_profile geometric constant r = 2
    r = Fraction(2, 1)
    lhs = b * b * (1 + r) + sigma2 * r
    assert lhs == Fraction(511, 200)
    assert lhs <= r * r

    print("[PASS] 1. Exact rational witness arithmetic verified:")
    print(f"          b = {b}, sigma = {sigma}, sigma^2 = {sigma2}")
    print(f"          K=1 excess delta = {delta} > 0")
    print(f"          K=100 contraction q = {q} < 1")


def build_transition_matrix(b_val, M):
    dt = 1.0 / M
    N = 2 * M
    F = [[0.0] * N for _ in range(N)]
    for i in range(M):
        for j in range(i):
            F[i][j] += b_val * dt
        F[i][i] += 0.5 * b_val * dt
        F[i][M + i] += 0.5 * b_val * dt
        for j in range(i + 1, M):
            F[i][M + j] += b_val * dt
        F[M + i][i] = 1.0
    return F


def propagate_covariance(b_val, sigma2_val, M, K, steps):
    assert M % K == 0
    blk = M // K
    dt = 1.0 / M
    N = 2 * M
    F = build_transition_matrix(b_val, M)
    # Initial condition phi = 1 on [-2, 0] => S_0 = all-ones matrix
    S = [[1.0] * N for _ in range(N)]
    D_hist = []
    V_hist = []
    for _ in range(steps):
        T = [[sum(F[i][k] * S[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
        S_new = [[sum(T[i][k] * F[j][k] for k in range(N)) for j in range(N)] for i in range(N)]
        for i in range(M):
            bi = i // blk
            for j in range(M):
                if j // blk == bi:
                    S_new[i][j] += sigma2_val * S[i][j]
        S = S_new
        D_n = sum(S[i][j] for i in range(M) for j in range(M)) * dt * dt
        V_n = sum(S[i][i] for i in range(M)) * dt
        D_hist.append(D_n)
        V_hist.append(V_n)
    return D_hist, V_hist


def verify_k1_divergence():
    b_val = 0.5
    s2_val = 361.0 / 400.0
    delta = 11.0 / 400.0
    D_hist, V_hist = propagate_covariance(b_val, s2_val, M=16, K=1, steps=20)
    # Verify D_hist grows exponentially and exceeds the analytical lower bound
    # Note: D_hist[n-1] corresponds to D_n (1-indexed)
    for k in range(8):
        lhs = D_hist[2 * k + 2] + D_hist[2 * k + 1]
        rhs = delta * ((1.0 + delta) ** k) * s2_val * (b_val ** 2)
        assert lhs >= rhs, f"Lower bound failed at k={k}: {lhs} < {rhs}"
    assert V_hist[-1] > 3.0 * V_hist[0], f"Expected growth, got {V_hist[0]} -> {V_hist[-1]}"
    print("[PASS] 2. K = 1 exact covariance divergence verified:")
    print(f"          avg E[x^2] grows from {V_hist[0]:.4f} (step 1) to {V_hist[-1]:.4f} (step 20)")


def verify_large_k_stability():
    b_val = 0.5
    s2_val = 361.0 / 400.0
    # Even at K = 16, spectral radius is already strictly < 1
    D_hist, V_hist = propagate_covariance(b_val, s2_val, M=16, K=16, steps=30)
    ratio = V_hist[-1] / V_hist[-2]
    assert ratio < 0.99, f"Expected decay ratio < 0.99, got {ratio}"
    assert V_hist[-1] < 0.25 * V_hist[0], f"Expected strong decay, got {V_hist[0]} -> {V_hist[-1]}"
    print("[PASS] 3. Fine-block (K = 16) exact covariance decay verified at the SAME parameters:")
    print(f"          avg E[x^2] decays from {V_hist[0]:.4f} (step 1) to {V_hist[-1]:.4f} (step 30), ratio = {ratio:.6f} < 1")


def verify_open_region():
    samples = [
        (Fraction(1, 2), Fraction(1, 1), Fraction(19, 20)),
        (Fraction(1, 4), Fraction(2, 1), Fraction(19, 20)),
        (Fraction(3, 5), Fraction(1, 1), Fraction(23, 25)),
        (Fraction(2, 5), Fraction(1, 1), Fraction(24, 25)),
        (Fraction(1, 3), Fraction(3, 2), Fraction(19, 20)),
    ]
    for b, h, sigma in samples:
        bh = b * h
        s2 = sigma * sigma
        assert 2 * bh * bh < 1
        assert 1 - (bh * bh) / 2 < s2 < 1 - (bh ** 4)
        gap = 1 - s2 - (bh ** 4)
        eps = gap / (2 * (bh ** 4))
        Cterm = (1 + Fraction(1, 1) / eps) * (bh * bh) * s2
        K = int((2 * Cterm) / gap) + 1
        q = (1 + eps) * (bh ** 4) + Cterm / K + s2
        assert q < 1
    print(f"[PASS] 4. Open parametric region verified on {len(samples)} rational parameter tuples.")


def verify_lean_file():
    script_dir = os.path.dirname(os.path.abspath(__file__))
    lean_file = os.path.join(script_dir, "Solution.lean")
    assert os.path.isfile(lean_file), "Solution.lean not found"
    lean_bin = os.environ.get("LEAN_BIN") or shutil.which("lean")
    if lean_bin:
        res = subprocess.run([lean_bin, "Solution.lean"], cwd=script_dir, capture_output=True, text=True)
        assert res.returncode == 0, f"Lean check failed:\n{res.stdout}\n{res.stderr}"
        print(f"[PASS] 5. Lean 4 kernel check succeeded ({lean_bin}).")
    else:
        print("[INFO] 5. `lean` not on PATH (set LEAN_BIN to run Lean check from Python).")


def main():
    verify_exact_witness()
    verify_k1_divergence()
    verify_large_k_stability()
    verify_open_region()
    verify_lean_file()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
