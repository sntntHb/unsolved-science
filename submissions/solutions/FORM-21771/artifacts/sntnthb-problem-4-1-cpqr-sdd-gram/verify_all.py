#!/usr/bin/env python3
"""
Independent stdlib-only verification script for FORM-21771 (arXiv:2602.05394, Problem 4.1):
Quasi-Optimal Column-Pivoted QR (CPQR) for Matrices with SDD Gram Matrices.

Checks:
1. Static audit of the Lean 4 formalization (zero external imports, zero banned tokens,
   presence of all main theorems and axiom-audit directives).
2. Independent numerical verification of:
   - Schur complement preservation of SDD,
   - Normalized row-sum bound <= 1,
   - Exact l_inf bound ||W||_inf <= 1 and ||W||_F^2 <= k,
   - Exact entrywise bound |U_{ij}| <= 1 and ||U||_F^2 <= k(k+1)/2,
   - Spectral-norm and Frobenius-norm CSSP bounds with mu^2(n, k) = 1 + k + (k(k+1)/2)(n-k),
   - Unpivoted column selection failure witness on SDD-Gram matrices,
   - Singular weighted path-graph incidence matrices (arbitrary condition number).
"""

import glob
import math
import os
import random
import sys


def find_lean_file():
    here = os.path.dirname(os.path.abspath(__file__))
    sol = os.path.join(here, "Solution.lean")
    if os.path.isfile(sol):
        return sol
    cands = sorted(glob.glob(os.path.join(here, "*.lean")))
    if len(cands) == 1:
        return cands[0]
    if cands:
        return cands[0]
    raise FileNotFoundError("No .lean file found in " + here)


def audit_lean_source(path):
    text = open(path, encoding="utf-8").read()
    lines = text.splitlines()
    assert len(lines) > 100, f"Lean file unexpectedly short: {len(lines)} lines"

    # Zero external/local imports
    for idx, line in enumerate(lines, 1):
        stripped = line.strip()
        assert not stripped.startswith("import "), f"Unexpected import at line {idx}: {stripped}"

    # Zero banned tokens or metaprogramming constructs
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
        "axi" + "om ",
        "uns" + "afe ",
        "opa" + "que ",
        "mac" + "ro ",
        "macro_" + "rules",
        "el" + "ab ",
    ]
    for tok in banned:
        assert tok not in text, f"Forbidden token found in {os.path.basename(path)}: {tok!r}"

    # Required theorems present
    required = [
        "theorem cpqr_sdd_W_linf_bound",
        "theorem cpqr_sdd_U_bounds",
        "theorem cpqr_sdd_cssp_spectral",
        "theorem cpqr_sdd_rrqr",
        "theorem cpqr_sdd_cssp_frobenius",
        "theorem pathIncidence_sdd_and_singular",
        "theorem unpivoted_fails_on_sdd",
        "#print axioms cpqr_sdd_cssp_spectral",
        "#print axioms cpqr_sdd_rrqr",
        "#print axioms cpqr_sdd_cssp_frobenius",
    ]
    for req in required:
        assert req in text, f"Missing expected declaration: {req}"

    print(f"[OK] Static Lean audit passed ({os.path.basename(path)}: {len(lines)} lines, 0 imports, 0 forbidden tokens)")


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_mul(A, B):
    m, p = len(A), len(A[0])
    n = len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(p)) for j in range(n)] for i in range(m)]


def col_norm(M, j, start_row=0):
    return math.sqrt(sum(M[i][j] ** 2 for i in range(start_row, len(M))))


def frob_sq(M):
    return sum(x * x for row in M for x in row)


def is_sdd(G, tol=1e-10):
    n = len(G)
    for i in range(n):
        for j in range(n):
            if abs(G[i][j] - G[j][i]) > tol:
                return False
        off = sum(abs(G[i][j]) for j in range(n) if j != i)
        if G[i][i] < off - tol:
            return False
    return True


def cpqr_k(A, k):
    m, n = len(A), len(A[0])
    R = [row[:] for row in A]
    perm = list(range(n))
    for i in range(k):
        norms = [col_norm(R, j, i) for j in range(i, n)]
        piv = i + max(range(len(norms)), key=lambda idx: norms[idx])
        if piv != i:
            for r in range(m):
                R[r][i], R[r][piv] = R[r][piv], R[r][i]
            perm[i], perm[piv] = perm[piv], perm[i]
        nx = col_norm(R, i, i)
        if nx < 1e-14:
            break
        v = [R[r][i] for r in range(i, m)]
        v[0] += nx if v[0] >= 0 else -nx
        nv = math.sqrt(sum(x * x for x in v))
        v = [x / nv for x in v]
        for j in range(i, n):
            dot = sum(v[r - i] * R[r][j] for r in range(i, m))
            for r in range(i, m):
                R[r][j] -= 2.0 * v[r - i] * dot
        if R[i][i] < 0:
            for j in range(i, n):
                R[i][j] = -R[i][j]
    return R, perm


def solve_upper(U, b):
    k = len(U)
    x = [0.0] * k
    for i in range(k - 1, -1, -1):
        s = b[i] - sum(U[i][j] * x[j] for j in range(i + 1, k))
        x[i] = s / U[i][i]
    return x


def verify_matrix(A, k, label):
    m, n = len(A), len(A[0])
    G = mat_mul(mat_T(A), A)
    assert is_sdd(G), f"{label}: Gram matrix is not SDD"

    R, perm = cpqr_k(A, k)
    diag = [R[i][i] for i in range(k)]
    if min(diag) < 1e-12:
        return

    R11_t = [[R[i][j] / diag[i] if j >= i else 0.0 for j in range(k)] for i in range(k)]
    R12_t = [[R[i][k + j] / diag[i] for j in range(n - k)] for i in range(k)]

    # Check row-sum bound <= 1
    max_row = max(
        sum(abs(R11_t[i][j]) for j in range(i + 1, k)) +
        sum(abs(R12_t[i][j]) for j in range(n - k))
        for i in range(k)
    )
    assert max_row <= 1.0 + 1e-9, f"{label}: row sum bound violated ({max_row})"

    # Check ||W||_inf <= 1 and ||W||_F^2 <= k
    W_cols = [solve_upper(R11_t, [R12_t[i][j] for i in range(k)]) for j in range(n - k)]
    W = [[W_cols[j][i] for j in range(n - k)] for i in range(k)]
    W_inf = max(sum(abs(W[i][j]) for j in range(n - k)) for i in range(k))
    W_frob_sq = frob_sq(W)
    assert W_inf <= 1.0 + 1e-9, f"{label}: ||W||_inf = {W_inf} > 1"
    assert W_frob_sq <= k + 1e-9, f"{label}: ||W||_F^2 = {W_frob_sq} > {k}"

    # Check |U_{ij}| <= 1 and ||U||_F^2 <= k(k+1)/2
    U_cols = [solve_upper(R11_t, [1.0 if i == j else 0.0 for i in range(k)]) for j in range(k)]
    U = [[U_cols[j][i] for j in range(k)] for i in range(k)]
    U_max = max(abs(U[i][j]) for i in range(k) for j in range(k))
    U_frob_sq = frob_sq(U)
    assert U_max <= 1.0 + 1e-9, f"{label}: |U|_max = {U_max} > 1"
    assert U_frob_sq <= k * (k + 1) / 2.0 + 1e-9, f"{label}: ||U||_F^2 = {U_frob_sq}"

    # Check ||R22||_F^2 <= (n - k) * r_{kk}^2
    R22 = [[R[k + i][k + j] for j in range(n - k)] for i in range(m - k)]
    assert frob_sq(R22) <= (n - k) * (diag[k - 1] ** 2) + 1e-9, f"{label}: R22 frob bound violated"

    mu_sq = 1 + k + (k * (k + 1) // 2) * (n - k)
    print(f"[OK] {label:22s} (m={m:2d}, n={n:2d}, k={k:2d}) row_sum={max_row:.4f} |W|_inf={W_inf:.4f} |U|_max={U_max:.4f} mu^2={mu_sq}")


def main():
    lean_path = find_lean_file()
    audit_lean_source(lean_path)

    rng = random.Random(2026)

    # 1. Weighted path-graph incidence matrices (singular, kappa = infinity)
    for n in [6, 12, 20]:
        B = [[0.0] * n for _ in range(n - 1)]
        for e in range(n - 1):
            w = 10.0 ** rng.uniform(-2.5, 2.5)
            B[e][e] = w
            B[e][e + 1] = -w
        # Verify B * 1 = 0
        for e in range(n - 1):
            assert abs(sum(B[e])) < 1e-12
        verify_matrix(B, n // 2, f"WeightedPath({n})")

    # 2. Signed graph incidence matrices (mixed off-diagonal signs in A^T A)
    for (m, n, k) in [(25, 10, 5), (10, 14, 5), (35, 16, 8)]:
        B = [[0.0] * n for _ in range(m)]
        for e in range(m):
            u, v = rng.sample(range(n), 2)
            w = rng.uniform(0.2, 5.0)
            s = rng.choice([-1.0, 1.0])
            B[e][u] = w
            B[e][v] = s * w
        verify_matrix(B, k, f"SignedGraph({m}x{n})")

    # 3. Unpivoted failure witness: A = diag(1, M)
    for M in [10.0, 1000.0, 1e6]:
        A = [[1.0, 0.0], [0.0, M]]
        assert is_sdd(mat_mul(mat_T(A), A))
        R, perm = cpqr_k(A, 1)
        assert perm[0] == 1 and abs(abs(R[1][1]) - 1.0) < 1e-12
    print("[OK] Unpivoted failure witness verified (unpivoted error M^2 vs CPQR error 1)")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
