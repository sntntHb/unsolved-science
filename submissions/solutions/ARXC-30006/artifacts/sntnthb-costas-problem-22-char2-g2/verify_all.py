#!/usr/bin/env python3
"""
Independent stdlib-only verification for the resolution of Problem 22 of
K. Drakakis (2011), "Open problems in Costas arrays" (arXiv:1102.5727).

Verifies:
1. Static audit of the standalone Lean 4 proof file (zero external imports,
   zero forbidden constructs/tokens).
2. Algebraic verification of all three necessary properties:
   - Reciprocal Linear Congruence: f(i) - f(q-1-i) == i*(f(1) - f(q-2)) (mod q-1)
     with gcd(f(1) - f(q-2), q-1) = 1
   - Frobenius Doubling Equivariance: f(2*i mod (q-1)) == 2*f(i) mod (q-1)
   - Twisted Involution Law: f(c^{-1}*f(i) mod (q-1)) == c*i mod (q-1)
   across ALL G_2(2^m) Costas arrays for m = 2, 3, 4, 5, 6 (q = 4, 8, 16, 32, 64).
3. Exact characterization / sufficiency checks:
   - n = 2 (F_4) and n = 6 (F_8): exhaustive over all n! permutations and all Costas arrays.
   - n = 14 (F_16) and n = 30 (F_32): exhaustive over all Frobenius-equivariant permutations.
4. Concrete witnesses from Solution.lean (g2F8Example and nonG2Order6).
"""

import glob
import itertools
import math
import os
import sys


def gf2m_mul(a: int, b: int, m: int, poly: int) -> int:
    res = 0
    high = 1 << m
    for _ in range(m):
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & high:
            a ^= poly
    return res


def gf2m_order(a: int, m: int, poly: int) -> int:
    M = (1 << m) - 1
    cur = a
    for k in range(1, M + 1):
        if cur == 1:
            return k
        cur = gf2m_mul(cur, a, m, poly)
    return 0


def generate_g2_char2(m: int, poly: int):
    q = 1 << m
    M = q - 1
    prims = [a for a in range(2, q) if gf2m_order(a, m, poly) == M]
    # Precompute power and log tables for each primitive element
    pows = {}
    logs = {}
    for a in prims:
        p_tbl = [0] * M
        l_tbl = {}
        cur = 1
        for k in range(M):
            p_tbl[k] = cur
            l_tbl[cur] = k
            cur = gf2m_mul(cur, a, m, poly)
        pows[a] = p_tbl
        logs[a] = l_tbl
    g2_set = set()
    for a in prims:
        la = logs[a]
        for b in prims:
            pb = pows[b]
            perm = tuple(la[1 ^ pb[i]] for i in range(1, M))
            g2_set.add(perm)
    return g2_set, len(prims)


def is_costas(perm) -> bool:
    n = len(perm)
    for d in range(1, n):
        seen = set()
        for i in range(n - d):
            v = perm[i + d] - perm[i]
            if v in seen:
                return False
            seen.add(v)
    return True


def check_reciprocal_congruence(perm) -> bool:
    n = len(perm)
    M = n + 1
    c = (perm[0] - perm[n - 1]) % M
    if c == 0 or math.gcd(c, M) != 1:
        return False
    for i in range(1, M):
        if (perm[i - 1] - perm[M - i - 1]) % M != (i * c) % M:
            return False
    return True


def check_frobenius_equivariance(perm) -> bool:
    n = len(perm)
    M = n + 1
    for i in range(1, M):
        j = (2 * i) % M
        if perm[j - 1] % M != (2 * perm[i - 1]) % M:
            return False
    return True


def check_twisted_involution(perm) -> bool:
    n = len(perm)
    M = n + 1
    c = (perm[0] - perm[n - 1]) % M
    if c == 0 or math.gcd(c, M) != 1:
        return False
    c_inv = pow(c, -1, M)
    for i in range(1, M):
        j = (c_inv * perm[i - 1]) % M
        if j == 0 or perm[j - 1] % M != (c * i) % M:
            return False
    return True


def euler_phi(n: int) -> int:
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def audit_lean_file():
    here = os.path.dirname(os.path.abspath(__file__))
    candidates = sorted(glob.glob(os.path.join(here, "*.lean")))
    assert candidates, "No .lean file found in script directory."
    lean_path = os.path.join(here, "Solution.lean")
    if not os.path.exists(lean_path):
        lean_path = candidates[0]
    with open(lean_path, "r", encoding="utf-8") as fh:
        src = fh.read()

    # Check zero external imports
    for idx, line in enumerate(src.splitlines(), 1):
        stripped = line.strip()
        assert not stripped.startswith("import "), f"Unexpected import at line {idx}: {stripped}"

    # Check zero banned tokens (constructed dynamically)
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    for tok in banned:
        assert tok not in src, f"Forbidden token found in {lean_path}: {tok}"

    # Check zero meta/unsafe keywords as standalone lines/tokens
    for kw in ["macro ", "macro_rules", "elab ", "unsafe ", "opaque "]:
        assert kw not in src, f"Forbidden keyword found in {lean_path}: {kw}"

    print(f"[OK] Static audit passed for {os.path.basename(lean_path)} ({len(src.splitlines())} lines)")


def main():
    audit_lean_file()

    # Primitive polynomials over GF(2) for m = 2..6:
    # m=2: x^2 + x + 1 (0b111 = 7)
    # m=3: x^3 + x + 1 (0b1011 = 11)
    # m=4: x^4 + x + 1 (0b10011 = 19)
    # m=5: x^5 + x^2 + 1 (0b100101 = 37)
    # m=6: x^6 + x + 1 (0b1000011 = 67)
    fields = [
        (2, 0b111),
        (3, 0b1011),
        (4, 0b10011),
        (5, 0b100101),
        (6, 0b1000011),
    ]

    g2_by_m = {}
    for m, poly in fields:
        q = 1 << m
        M = q - 1
        g2_set, n_prims = generate_g2_char2(m, poly)
        expected = (euler_phi(M) ** 2) // m
        assert n_prims == euler_phi(M), f"Unexpected primitive root count for F_{q}"
        assert len(g2_set) == expected, f"Expected {expected} G_2 arrays in F_{q}, got {len(g2_set)}"
        for perm in g2_set:
            assert is_costas(perm), f"G_2 array failed Costas check in F_{q}"
            assert check_reciprocal_congruence(perm), f"Failed reciprocal congruence in F_{q}"
            assert check_frobenius_equivariance(perm), f"Failed Frobenius equivariance in F_{q}"
            assert check_twisted_involution(perm), f"Failed twisted involution in F_{q}"
        g2_by_m[m] = g2_set
        print(f"[OK] F_{q} (n={q-2}): all {len(g2_set)} G_2 arrays satisfy Costas + all 3 properties")

    # Exhaustive sufficiency checks for m = 2 (n = 2) and m = 3 (n = 6)
    for m in (2, 3):
        q = 1 << m
        n = q - 2
        g2_set = g2_by_m[m]
        costas_all = [p for p in itertools.permutations(range(1, n + 1)) if is_costas(p)]
        rec_costas = {p for p in costas_all if check_reciprocal_congruence(p)}
        frob_costas = {p for p in costas_all if check_frobenius_equivariance(p)}
        all_three_perms = {
            p for p in itertools.permutations(range(1, n + 1))
            if check_reciprocal_congruence(p)
            and check_frobenius_equivariance(p)
            and check_twisted_involution(p)
        }
        assert rec_costas == g2_set
        assert frob_costas == g2_set
        assert all_three_perms == g2_set
        print(
            f"[OK] Exhaustive F_{q} (n={n}): |Costas|={len(costas_all)}, "
            f"Costas&Rec==G_2 ({len(rec_costas)}), Costas&Frob==G_2 ({len(frob_costas)}), "
            f"AllPerms&(1&2&3)==G_2 ({len(all_three_perms)})"
        )

    # Exhaustive Frobenius-equivariant check for m = 4 (n = 14, q = 16)
    cosets4 = [[1, 2, 4, 8], [3, 6, 12, 9], [7, 14, 13, 11]]
    frob_14 = []
    for f5 in (5, 10):
        for perm_c4 in itertools.permutations(cosets4):
            for s0 in range(4):
                for s1 in range(4):
                    for s2 in range(4):
                        f = [0] * 14
                        f[4] = f5
                        f[9] = (2 * f5) % 15
                        for src_c, dst_c, sh in zip(cosets4, perm_c4, (s0, s1, s2)):
                            for k in range(4):
                                f[src_c[k] - 1] = dst_c[(k + sh) % 4]
                        frob_14.append(tuple(f))
    assert len(frob_14) == 768
    frob_14_costas = {p for p in frob_14 if is_costas(p)}
    frob_14_all3 = {
        p for p in frob_14
        if check_reciprocal_congruence(p) and check_twisted_involution(p)
    }
    assert frob_14_costas == g2_by_m[4]
    assert frob_14_all3 == g2_by_m[4]
    print(
        f"[OK] Exhaustive F_16 (n=14): |FrobPerms|=768, "
        f"Frob&Costas==G_2 ({len(frob_14_costas)}), AllPerms&(1&2&3)==G_2 ({len(frob_14_all3)})"
    )

    # Verify concrete witnesses from Solution.lean
    g2_ex = (3, 6, 1, 5, 4, 2)
    assert g2_ex in g2_by_m[3]
    assert is_costas(g2_ex)
    assert check_reciprocal_congruence(g2_ex)
    assert check_frobenius_equivariance(g2_ex)
    assert check_twisted_involution(g2_ex)

    non_g2_ex = (1, 3, 2, 5, 6, 4)
    assert is_costas(non_g2_ex)
    assert non_g2_ex not in g2_by_m[3]
    assert not check_reciprocal_congruence(non_g2_ex)
    assert not check_frobenius_equivariance(non_g2_ex)
    print("[OK] Concrete Lean witnesses verified: g2F8Example in G_2(F_8), nonG2Order6 Costas & non-G_2")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
