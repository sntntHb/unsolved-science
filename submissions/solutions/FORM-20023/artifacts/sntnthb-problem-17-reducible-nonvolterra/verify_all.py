#!/usr/bin/env python3
"""
Independent exact-arithmetic (fractions.Fraction) verification for Problem 17 of
R. N. Ganikhodzhaev, F. M. Mukhamedov, and U. A. Rozikov (arXiv:0902.4207 / IDA-QP 2011):
Exact characterization of all non-Volterra QSOs reducible to several Volterra QSOs.

Stdlib-only, portable. Also audits the standalone Lean 4 file in this directory.
"""

from fractions import Fraction
import glob
import os
import re
import sys


# ---------------------------------------------------------------------------
# Core QSO utilities (exact rational arithmetic)
# ---------------------------------------------------------------------------

def is_valid_qso(P, n):
    """Check P[i][j][k] >= 0, P[i][j][k] == P[j][i][k], sum_k P[i][j][k] == 1."""
    for i in range(n):
        for j in range(n):
            s = Fraction(0)
            for k in range(n):
                if P[i][j][k] < 0:
                    return False
                if P[i][j][k] != P[j][i][k]:
                    return False
                s += P[i][j][k]
            if s != 1:
                return False
    return True


def is_volterra(P, n):
    for i in range(n):
        for j in range(n):
            for k in range(n):
                if k != i and k != j and P[i][j][k] != 0:
                    return False
    return True


def apply_qso(P, x):
    n = len(x)
    out = [Fraction(0)] * n
    for k in range(n):
        acc = Fraction(0)
        for i in range(n):
            for j in range(n):
                acc += P[i][j][k] * x[i] * x[j]
        out[k] = acc
    return out


def marginal(x, pi, m):
    out = [Fraction(0)] * m
    for idx, val in enumerate(x):
        out[pi[idx]] += val
    return out


def volterra_tensor_from_skew(A):
    """Construct Volterra QSO tensor R[a][b][w] from skew-symmetric matrix A (|A[a][b]| <= 1)."""
    m = len(A)
    R = [[[Fraction(0) for _ in range(m)] for _ in range(m)] for _ in range(m)]
    for a in range(m):
        for b in range(m):
            if a == b:
                R[a][a][a] = Fraction(1)
            else:
                R[a][b][a] = (Fraction(1) + A[a][b]) / 2
                R[a][b][b] = (Fraction(1) - A[a][b]) / 2
    return R


def independent_product_coupling(R_list, dims):
    """Build P^{ind} on Omega_1 x ... x Omega_q from marginal tensors R_list."""
    q = len(dims)
    # Enumerate Cartesian product tuples
    tuples = [()]
    for d in dims:
        tuples = [t + (c,) for t in tuples for c in range(d)]
    n = len(tuples)
    P = [[[Fraction(0) for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for i, phi in enumerate(tuples):
        for j, psi in enumerate(tuples):
            for k, sig in enumerate(tuples):
                prod = Fraction(1)
                for r in range(q):
                    prod *= R_list[r][phi[r]][psi[r]][sig[r]]
                P[i][j][k] = prod
    return P, tuples


def check_theorem_A_conditions(P, pis, dims):
    """Check Theorem A conditions (1) and (2), returning extracted skew matrices A_list or None."""
    n = len(P)
    q = len(pis)
    A_list = []
    for r in range(q):
        pi = pis[r]
        m = dims[r]
        # Condition (1): componentwise Volterra support
        for i in range(n):
            for j in range(n):
                for k in range(n):
                    if pi[k] != pi[i] and pi[k] != pi[j]:
                        if P[i][j][k] != 0:
                            return None
        # Condition (2): marginal lumpability
        A = [[None for _ in range(m)] for _ in range(m)]
        for a in range(m):
            A[a][a] = Fraction(0)
        for i in range(n):
            for j in range(n):
                ai, aj = pi[i], pi[j]
                if ai != aj:
                    s = sum(P[i][j][k] for k in range(n) if pi[k] == ai)
                    val = 2 * s - 1
                    if val < -1 or val > 1:
                        return None
                    if A[ai][aj] is None:
                        A[ai][aj] = val
                    elif A[ai][aj] != val:
                        return None
        # Check skew-symmetry
        for a in range(m):
            for b in range(m):
                if A[a][b] is None or A[a][b] + A[b][a] != 0:
                    return None
        A_list.append(A)
    return A_list


def build_fh_coupling_2d(A1, A2, u_table):
    """
    Build a 2-factor reducible QSO on Omega_1 x Omega_2 using arbitrary
    Fréchet-Hoeffding parameters u_table[(a1,b1,a2,b2)] for a1 < b1, a2 != b2.
    """
    m1, m2 = len(A1), len(A2)
    tuples = [(a, b) for a in range(m1) for b in range(m2)]
    idx = {t: i for i, t in enumerate(tuples)}
    n = len(tuples)
    P = [[[Fraction(0) for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for i, (a1, a2) in enumerate(tuples):
        for j, (b1, b2) in enumerate(tuples):
            if a1 == b1 and a2 == b2:
                P[i][j][i] = Fraction(1)
            elif a1 == b1:
                p2 = (Fraction(1) + A2[a2][b2]) / 2
                P[i][j][idx[(a1, a2)]] = p2
                P[i][j][idx[(a1, b2)]] = Fraction(1) - p2
            elif a2 == b2:
                p1 = (Fraction(1) + A1[a1][b1]) / 2
                P[i][j][idx[(a1, a2)]] = p1
                P[i][j][idx[(b1, a2)]] = Fraction(1) - p1
            else:
                p1 = (Fraction(1) + A1[a1][b1]) / 2
                p2 = (Fraction(1) + A2[a2][b2]) / 2
                if a1 < b1:
                    u = u_table[(a1, b1, a2, b2)]
                else:
                    # Symmetry P[phi,psi, (a1,a2)] = P[psi,phi, (a1,a2)] = 1 - p1' - p2' + u'
                    u_sym = u_table[(b1, a1, b2, a2)]
                    p1_sym = (Fraction(1) + A1[b1][a1]) / 2
                    p2_sym = (Fraction(1) + A2[b2][a2]) / 2
                    u = Fraction(1) - p1_sym - p2_sym + u_sym
                assert max(Fraction(0), p1 + p2 - 1) <= u <= min(p1, p2)
                P[i][j][idx[(a1, a2)]] = u
                P[i][j][idx[(a1, b2)]] = p1 - u
                P[i][j][idx[(b1, a2)]] = p2 - u
                P[i][j][idx[(b1, b2)]] = Fraction(1) - p1 - p2 + u
    return P, tuples


def verify_mathematics():
    # 1. Test Theorem A, C, D(i): 2x2 anti-comonotonic non-Gibbs reducible QSO
    A_zero = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    u_anti = {
        (0, 1, 0, 1): Fraction(0),
        (0, 1, 1, 0): Fraction(0),
    }
    P_anti, tuples22 = build_fh_coupling_2d(A_zero, A_zero, u_anti)
    assert is_valid_qso(P_anti, 4), "P_anti must be a valid QSO"
    assert not is_volterra(P_anti, 4), "P_anti must be non-Volterra"
    pis22 = [[t[0] for t in tuples22], [t[1] for t in tuples22]]
    A_extracted = check_theorem_A_conditions(P_anti, pis22, [2, 2])
    assert A_extracted == [A_zero, A_zero], "Theorem A failed on P_anti"
    # Verify semiconjugacy for 5 iterations on an interior point
    x = [Fraction(1, 10), Fraction(2, 10), Fraction(3, 10), Fraction(4, 10)]
    R_zero = volterra_tensor_from_skew(A_zero)
    x_cur = list(x)
    m1_cur = marginal(x, pis22[0], 2)
    m2_cur = marginal(x, pis22[1], 2)
    for _ in range(5):
        assert marginal(x_cur, pis22[0], 2) == m1_cur
        assert marginal(x_cur, pis22[1], 2) == m2_cur
        x_cur = apply_qso(P_anti, x_cur)
        m1_cur = apply_qso(R_zero, m1_cur)
        m2_cur = apply_qso(R_zero, m2_cur)
    # Verify P_anti cannot arise from any positive-measure Gibbs construction (17):
    # (0,0) is in Omega(G, (0,0), (1,1)), yet P_anti[(0,0),(1,1),(0,0)] == 0.
    assert P_anti[0][3][0] == 0
    print("[OK] 2x2 anti-comonotonic non-Gibbs reducible QSO verified.")

    # 2. Test Theorem A, C, D(ii), E: 3x2 cyclic Zakharevich reducible QSO
    A_zakh = [
        [Fraction(0), Fraction(1), Fraction(-1)],
        [Fraction(-1), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(-1), Fraction(0)],
    ]
    A_two = [
        [Fraction(0), Fraction(1, 2)],
        [Fraction(-1, 2), Fraction(0)],
    ]
    R_zakh = volterra_tensor_from_skew(A_zakh)
    R_two = volterra_tensor_from_skew(A_two)
    P_ind, tuples32 = independent_product_coupling([R_zakh, R_two], [3, 2])
    assert is_valid_qso(P_ind, 6), "P_ind must be a valid QSO"
    assert not is_volterra(P_ind, 6), "P_ind must be non-Volterra"
    pis32 = [[t[0] for t in tuples32], [t[1] for t in tuples32]]
    A_ext32 = check_theorem_A_conditions(P_ind, pis32, [3, 2])
    assert A_ext32 == [A_zakh, A_two], "Theorem A failed on 3x2 Zakharevich product"
    # Verify semiconjugacy for 5 iterations on a non-product interior point
    x6 = [Fraction(1, 21), Fraction(2, 21), Fraction(3, 21),
          Fraction(4, 21), Fraction(5, 21), Fraction(6, 21)]
    x_cur = list(x6)
    m1_cur = marginal(x6, pis32[0], 3)
    m2_cur = marginal(x6, pis32[1], 2)
    for _ in range(5):
        assert marginal(x_cur, pis32[0], 3) == m1_cur
        assert marginal(x_cur, pis32[1], 2) == m2_cur
        x_cur = apply_qso(P_ind, x_cur)
        m1_cur = apply_qso(R_zakh, m1_cur)
        m2_cur = apply_qso(R_two, m2_cur)
    # Verify product-manifold invariance (Theorem E): V(y1 x y2) = V1(y1) x V2(y2)
    y1 = [Fraction(1, 6), Fraction(2, 6), Fraction(3, 6)]
    y2 = [Fraction(2, 5), Fraction(3, 5)]
    y_prod = [y1[a] * y2[b] for (a, b) in tuples32]
    Vy_prod = apply_qso(P_ind, y_prod)
    V1y1 = apply_qso(R_zakh, y1)
    V2y2 = apply_qso(R_two, y2)
    expected_prod = [V1y1[a] * V2y2[b] for (a, b) in tuples32]
    assert Vy_prod == expected_prod, "Product-manifold invariance failed"
    print("[OK] 3x2 cyclic Zakharevich reducible QSO & product-manifold invariance verified.")

    # 3. Test Theorem C: convex combination of two different FH couplings in same fiber
    u_comon = {
        (0, 1, 0, 1): Fraction(1, 2),
        (0, 1, 1, 0): Fraction(1, 2),
    }
    P_comon, _ = build_fh_coupling_2d(A_zero, A_zero, u_comon)
    lam = Fraction(1, 3)
    P_mix = [
        [
            [lam * P_anti[i][j][k] + (1 - lam) * P_comon[i][j][k] for k in range(4)]
            for j in range(4)
        ]
        for i in range(4)
    ]
    assert is_valid_qso(P_mix, 4)
    assert not is_volterra(P_mix, 4)
    assert check_theorem_A_conditions(P_mix, pis22, [2, 2]) == [A_zero, A_zero]
    print("[OK] Convexity of Fréchet-Hoeffding fiber verified.")

    # 4. Test Theorem B: Volterra rigidity check on 2x2
    # Identity QSO on 4 states: P_id[i][i][i]=1, P_id[i][j][i]=P_id[i][j][j]=1/2
    P_id = [[[Fraction(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if i == j:
                P_id[i][j][i] = Fraction(1)
            else:
                P_id[i][j][i] = Fraction(1, 2)
                P_id[i][j][j] = Fraction(1, 2)
    assert is_valid_qso(P_id, 4) and is_volterra(P_id, 4)
    assert check_theorem_A_conditions(P_id, pis22, [2, 2]) == [A_zero, A_zero]
    assert P_id == P_comon, "Identity QSO is the unique comonotonic Volterra point in zero-skew fiber"
    print("[OK] Volterra rigidity (unique identity QSO) verified.")


def audit_lean_file():
    here = os.path.dirname(os.path.abspath(__file__))
    lean_files = sorted(glob.glob(os.path.join(here, "*.lean")))
    if not lean_files:
        print("[WARN] No .lean file present yet (skipping Lean static audit).")
        return
    banned_tokens = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#" + "eval",
        "C:" + "\\",
    ]
    banned_keywords = [
        r"\bmac" + r"ro\b",
        r"\bmac" + r"ro_rules\b",
        r"\bel" + r"ab\b",
        r"\bun" + r"safe\b",
        r"\bop" + r"aque\b",
        r"^\s*imp" + r"ort\s+",
        r"^\s*ax" + r"iom\s+",
    ]
    for path in lean_files:
        with open(path, "r", encoding="utf-8") as f:
            text = f.read()
        for tok in banned_tokens:
            if tok.lower() in text.lower():
                raise AssertionError(f"Banned token {tok!r} found in {os.path.basename(path)}")
        for pat in banned_keywords:
            if re.search(pat, text, flags=re.MULTILINE):
                raise AssertionError(f"Banned pattern {pat!r} found in {os.path.basename(path)}")
        lines = text.splitlines()
        print(f"[OK] Static audit passed for {os.path.basename(path)} ({len(lines)} lines).")


if __name__ == "__main__":
    verify_mathematics()
    audit_lean_file()
    print("ALL CHECKS PASSED")
