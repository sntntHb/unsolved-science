#!/usr/bin/env python3
"""
Independent stdlib-only verifier for the disproof of Problem 10 from
K. Drakakis, "Open problems in Costas arrays" (arXiv:1102.5727, Section 5.1).

Verifies:
  1. All finite-field axioms for F_9 = F_3[x]/(x^2 + 1) and F_8 = F_2[x]/(x^3 + x + 1).
  2. Primitive-root property of alpha9 = 1 + 2x (and inverse) in F_9,
     and alpha8 = x (and inverse) in F_8.
  3. Costas property, G_2(9) membership, and RG_1(8) membership (both algebraic
     formula and geometric blank-row/column cyclic-shift construction) for
     f = (2, 1, 6, 4, 7, 3, 5) and all four members of its symmetric dihedral
     equivalence class.
  4. Static hygiene audit of the accompanying Lean 4 proof file.
"""

from pathlib import Path
import sys


# ----------------------------------------------------------------------------
# 1. Finite Field F_9 = F_3[x]/(x^2 + 1)
# ----------------------------------------------------------------------------

GF9_ELEMS = [(a, b) for b in range(3) for a in range(3)]  # a + b*x
GF9_ZERO = (0, 0)
GF9_ONE = (1, 0)


def gf9_add(u, v):
    return ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3)


def gf9_neg(u):
    return ((-u[0]) % 3, (-u[1]) % 3)


def gf9_mul(u, v):
    # (a + b x)(c + d x) = (ac - bd) + (ad + bc) x  mod (x^2 + 1, 3)
    a, b = u
    c, d = v
    return ((a * c - b * d) % 3, (a * d + b * c) % 3)


def gf9_pow(u, k):
    res = GF9_ONE
    for _ in range(k):
        res = gf9_mul(res, u)
    return res


def verify_field(name, elems, zero, one, add, neg, mul):
    assert zero != one, f"{name}: 0 == 1"
    for a in elems:
        assert add(zero, a) == a, f"{name}: 0 + a != a"
        assert add(a, neg(a)) == zero, f"{name}: a + (-a) != 0"
        assert mul(one, a) == a, f"{name}: 1 * a != a"
        if a != zero:
            invs = [b for b in elems if mul(a, b) == one]
            assert len(invs) == 1, f"{name}: inverse failure for {a}"
        for b in elems:
            assert add(a, b) == add(b, a), f"{name}: add_comm"
            assert mul(a, b) == mul(b, a), f"{name}: mul_comm"
            for c in elems:
                assert add(add(a, b), c) == add(a, add(b, c)), f"{name}: add_assoc"
                assert mul(mul(a, b), c) == mul(a, mul(b, c)), f"{name}: mul_assoc"
                assert mul(a, add(b, c)) == add(mul(a, b), mul(a, c)), f"{name}: distrib"


def verify_primitive_root(name, elems, zero, one, pow_fn, alpha):
    q = len(elems)
    assert alpha != zero, f"{name}: alpha == 0"
    assert pow_fn(alpha, q - 1) == one, f"{name}: alpha^(q-1) != 1"
    for k in range(1, q - 1):
        assert pow_fn(alpha, k) != one, f"{name}: alpha^{k} == 1"
    generated = {pow_fn(alpha, k) for k in range(q - 1)}
    assert generated == set(elems) - {zero}, f"{name}: does not generate F*"


# ----------------------------------------------------------------------------
# 2. Finite Field F_8 = F_2[x]/(x^3 + x + 1)
# ----------------------------------------------------------------------------

GF8_ELEMS = [(a, b, c) for c in range(2) for b in range(2) for a in range(2)]
GF8_ZERO = (0, 0, 0)
GF8_ONE = (1, 0, 0)


def gf8_add(u, v):
    return ((u[0] ^ v[0]), (u[1] ^ v[1]), (u[2] ^ v[2]))


def gf8_neg(u):
    return u


def gf8_mul(u, v):
    a, b, c = u
    d, e, f = v
    r0 = a & d
    r1 = (a & e) ^ (b & d)
    r2 = (a & f) ^ (b & e) ^ (c & d)
    r3 = (b & f) ^ (c & e)
    r4 = c & f
    # x^3 = x + 1, x^4 = x^2 + x
    return (r0 ^ r3, r1 ^ r3 ^ r4, r2 ^ r4)


def gf8_pow(u, k):
    res = GF8_ONE
    for _ in range(k):
        res = gf8_mul(res, u)
    return res


# ----------------------------------------------------------------------------
# 3. Costas, G_2, and RG_1 Verification
# ----------------------------------------------------------------------------

def is_costas(perm):
    n = len(perm)
    if sorted(perm) != list(range(1, n + 1)):
        return False
    for k in range(1, n):
        diffs = [perm[i + k] - perm[i] for i in range(n - k)]
        if len(set(diffs)) != len(diffs):
            return False
    return True


def is_g2_over_field(perm, one, add, pow_fn, alpha, beta):
    for i, fi in enumerate(perm, start=1):
        if add(pow_fn(alpha, fi), pow_fn(beta, i)) != one:
            return False
    return True


def rg1_algebraic(q, g_base, t1, t2):
    assert 2 <= t1 <= q - 2 and 2 <= t2 <= q - 2
    res = []
    for i in range(1, q):
        if i == t1:
            res.append(t2)
        else:
            arg = ((i - t1 - 1) % (q - 1)) + 1
            val = ((g_base[arg - 1] + t2 - 1) % (q - 1)) + 1
            res.append(val)
    return tuple(res)


def rg1_geometric(q, g_base, t1, t2):
    # Start with (q-2)x(q-2) array of dots (g(j), j) in {1..q-2}^2,
    # append blank row (q-1) and blank column (q-1), cyclically shift
    # columns by t1 and rows by t2 in {1..q-1}, and insert dot (t2, t1).
    m = q - 1
    dots = []
    for col, row in enumerate(g_base, start=1):
        new_row = ((row - 1 + t2) % m) + 1
        new_col = ((col - 1 + t1) % m) + 1
        dots.append((new_row, new_col))
    dots.append((t2, t1))
    by_col = {c: r for r, c in dots}
    assert len(by_col) == m
    return tuple(by_col[c] for c in range(1, m + 1))


# ----------------------------------------------------------------------------
# 4. Lean File Hygiene Check
# ----------------------------------------------------------------------------

def audit_lean_files():
    here = Path(__file__).resolve().parent
    lean_files = sorted(here.glob("*.lean"))
    assert lean_files, "No .lean file found in directory"
    banned = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
        "macro_" + "rules",
    ]
    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        for line in text.splitlines():
            stripped = line.strip()
            assert not stripped.startswith("import "), f"External import in {lf.name}: {stripped}"
            for kw in ("axiom ", "opaque ", "unsafe ", "macro ", "elab "):
                assert not stripped.startswith(kw), f"Disallowed keyword in {lf.name}: {stripped}"
        low = text.lower()
        for tok in banned:
            assert tok.lower() not in low, f"Banned token detected in {lf.name}"
    return [lf.name for lf in lean_files]


def main():
    # Step 1: Verify finite fields F_9 and F_8
    verify_field("GF(9)", GF9_ELEMS, GF9_ZERO, GF9_ONE, gf9_add, gf9_neg, gf9_mul)
    verify_field("GF(8)", GF8_ELEMS, GF8_ZERO, GF8_ONE, gf8_add, gf8_neg, gf8_mul)

    # Step 2: Verify primitive roots
    alpha9 = (1, 2)      # 1 + 2x in F_3[x]/(x^2 + 1)
    alpha9_inv = (2, 2)  # 2 + 2x = alpha9^-1
    assert gf9_mul(alpha9, alpha9_inv) == GF9_ONE
    verify_primitive_root("GF(9) alpha9", GF9_ELEMS, GF9_ZERO, GF9_ONE, gf9_pow, alpha9)
    verify_primitive_root("GF(9) alpha9_inv", GF9_ELEMS, GF9_ZERO, GF9_ONE, gf9_pow, alpha9_inv)

    alpha8 = (0, 1, 0)      # x in F_2[x]/(x^3 + x + 1)
    alpha8_inv = (1, 0, 1)  # x^2 + 1 = alpha8^-1
    assert gf8_mul(alpha8, alpha8_inv) == GF8_ONE
    verify_primitive_root("GF(8) alpha8", GF8_ELEMS, GF8_ZERO, GF8_ONE, gf8_pow, alpha8)
    verify_primitive_root("GF(8) alpha8_inv", GF8_ELEMS, GF8_ZERO, GF8_ONE, gf8_pow, alpha8_inv)

    # Step 3: Verify all 4 overlapping permutations at order n = 7 (> 5)
    cases = [
        ("fCounter", (2, 1, 6, 4, 7, 3, 5), alpha9, alpha9, alpha8, alpha8, (3, 6, 1, 5, 4, 2)),
        ("fFlipH",   (5, 3, 7, 4, 6, 1, 2), alpha9, alpha9_inv, alpha8, alpha8_inv, (2, 4, 5, 1, 6, 3)),
        ("fFlipV",   (6, 7, 2, 4, 1, 5, 3), alpha9_inv, alpha9, alpha8_inv, alpha8, (4, 1, 6, 2, 3, 5)),
        ("fRot180",  (3, 5, 1, 4, 2, 7, 6), alpha9_inv, alpha9_inv, alpha8_inv, alpha8_inv, (5, 3, 2, 6, 1, 4)),
    ]

    seen = set()
    for label, f_perm, a9, b9, a8, b8, g_base in cases:
        assert len(f_perm) == 7 and len(f_perm) > 5
        assert is_costas(f_perm), f"{label} is not Costas"
        assert is_g2_over_field(f_perm, GF9_ONE, gf9_add, gf9_pow, a9, b9), f"{label} not G_2(9)"
        assert is_costas(g_base), f"{label} base g is not Costas"
        assert is_g2_over_field(g_base, GF8_ONE, gf8_add, gf8_pow, a8, b8), f"{label} base g not G_2(8)"
        f_alg = rg1_algebraic(8, g_base, 4, 4)
        f_geo = rg1_geometric(8, g_base, 4, 4)
        assert f_alg == f_perm, f"{label} algebraic RG_1 mismatch: {f_alg} != {f_perm}"
        assert f_geo == f_perm, f"{label} geometric RG_1 mismatch: {f_geo} != {f_perm}"
        seen.add(f_perm)

    assert len(seen) == 4, "Expected 4 distinct overlapping permutations"

    # Verify fCounter is an involution (symmetric Costas array)
    f0 = cases[0][1]
    for i in range(1, 8):
        assert f0[f0[i - 1] - 1] == i

    # Step 4: Audit Lean file(s)
    audited = audit_lean_files()
    print(f"Verified GF(9), GF(8), 4 distinct order-7 overlaps in G_2(9) cap RG_1(8), and audited {audited}.")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
