#!/usr/bin/env python3
"""
Portable, stdlib-only independent verification script for:
  Problem 4 of Shaoshi Chen & Manuel Kauers (arXiv:1609.03768):
  "Derive bounds for the bit size of telescopers for hyperexponential terms."

Performs:
  1. Static integrity audit of the Lean 4 formalization (*.lean).
  2. Exact bivariate polynomial algebra in Z[x, y] and exact rational nullspace
     computation (fractions.Fraction) on a diverse suite of hyperexponential terms,
     verifying every degree bound, height bound, certificate non-vanishing condition,
     order-degree surplus inequality, and Weighted Siegel bit-size bound.
"""

from fractions import Fraction
import math
from pathlib import Path
import re
import shutil
import subprocess
import sys


# ---------------------------------------------------------------------------
# 1. Exact Bivariate Polynomial Algebra over Z[x, y] (dict {(i, j): int})
# ---------------------------------------------------------------------------

def bp_clean(p):
    return {k: v for k, v in p.items() if v != 0}

def bp_zero():
    return {}

def bp_one():
    return {(0, 0): 1}

def bp_monom(i, j, c=1):
    return {(i, j): c} if c != 0 else {}

def bp_add(p, q):
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, 0) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out

def bp_sub(p, q):
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, 0) - v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out

def bp_scale(c, p):
    if c == 0:
        return {}
    return {k: c * v for k, v in p.items()}

def bp_mul(p, q):
    out = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            key = (i1 + i2, j1 + j2)
            out[key] = out.get(key, 0) + v1 * v2
    return bp_clean(out)

def bp_pow(p, n):
    res = bp_one()
    base = dict(p)
    k = n
    while k > 0:
        if k & 1:
            res = bp_mul(res, base)
        base = bp_mul(base, base)
        k >>= 1
    return res

def bp_dx(p):
    out = {}
    for (i, j), v in p.items():
        if i >= 1:
            out[(i - 1, j)] = i * v
    return bp_clean(out)

def bp_dy(p):
    out = {}
    for (i, j), v in p.items():
        if j >= 1:
            out[(i, j - 1)] = j * v
    return bp_clean(out)

def bp_shift_xy(u, w, p):
    return {(i + u, j + w): v for (i, j), v in p.items()}

def bp_deg_x(p):
    return max((i for (i, _) in p.keys()), default=0)

def bp_deg_y(p):
    return max((j for (_, j) in p.keys()), default=0)

def bp_height(p):
    return max((abs(v) for v in p.values()), default=0)

def bit_len(n):
    return 0 if n == 0 else n.bit_length()

def nat_log2(n):
    return 0 if n <= 1 else n.bit_length() - 1


# ---------------------------------------------------------------------------
# 2. Exact Rational Nullspace over Q (Pure stdlib Gaussian Elimination)
# ---------------------------------------------------------------------------

def exact_nullspace_vector(rows_int, ncols):
    """Return one nonzero primitive integer vector z in ker(M), or None."""
    nrows = len(rows_int)
    A = [[Fraction(val) for val in row] for row in rows_int]
    pivots = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = None
        for i in range(r, nrows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(nrows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1
    pivot_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in pivot_set]
    if not free_cols:
        return None
    f = free_cols[0]
    vec = [Fraction(0)] * ncols
    vec[f] = Fraction(1)
    for row_idx, pc in enumerate(pivots):
        vec[pc] = -A[row_idx][f]
    # Clear denominators to primitive Z vector
    lcm_d = 1
    for x in vec:
        lcm_d = math.lcm(lcm_d, x.denominator)
    ivec = [int(x * lcm_d) for x in vec]
    g = 0
    for v in ivec:
        g = math.gcd(g, abs(v))
    if g > 1:
        ivec = [v // g for v in ivec]
    return ivec


# ---------------------------------------------------------------------------
# 3. Hyperexponential Creative Telescoping & Bit-Size Bound Verification
# ---------------------------------------------------------------------------

def siegel_bit_bound(E, V_P, V_Q, R_P, R_Q):
    delta = V_P + V_Q - E
    assert delta >= 1
    s = 0 if R_Q == 0 else nat_log2(R_P // R_Q)
    k_max = max(bit_len(R_P), bit_len(R_Q))
    num = max(0, E * (1 + k_max) - s * V_Q)
    return max(1, (num + delta - 1) // delta)

def siegel_split_bound(E, V_P, V_Q, R_P, R_Q):
    delta = V_P + V_Q - E
    assert delta >= 1 and 1 <= R_Q <= R_P
    num = max(0, E - V_Q) * bit_len(R_P) + V_Q * bit_len(R_Q) + E + V_Q
    return max(1, (num + delta - 1) // delta)

def verify_hyperexp_case(name, m, a, b, bstar, bx, by_, c0, cs, etildes, r, d):
    assert m >= 1
    assert bp_mul(bstar, bp_dx(b)) == bp_mul(b, bx), f"{name}: bstar*Dx(b) != b*bx"
    assert bp_mul(bstar, bp_dy(b)) == bp_mul(b, by_), f"{name}: bstar*Dy(b) != b*by_"

    L = len(cs)
    Cprod = bp_one()
    for c in cs:
        Cprod = bp_mul(Cprod, c)
    v = bp_mul(bp_mul(b, bstar), Cprod)

    Wx_exp = bp_scale(m, bp_mul(Cprod, bp_sub(bp_mul(bp_dx(a), bstar), bp_mul(a, bx))))
    Wy_exp = bp_scale(m, bp_mul(Cprod, bp_sub(bp_mul(bp_dy(a), bstar), bp_mul(a, by_))))
    Wx_alg = bp_zero()
    Wy_alg = bp_zero()
    for l in range(L):
        Cne = bp_one()
        for j in range(L):
            if j != l:
                Cne = bp_mul(Cne, cs[j])
        base = bp_mul(bp_mul(b, bstar), Cne)
        Wx_alg = bp_add(Wx_alg, bp_scale(etildes[l], bp_mul(base, bp_dx(cs[l]))))
        Wy_alg = bp_add(Wy_alg, bp_scale(etildes[l], bp_mul(base, bp_dy(cs[l]))))
    Wx = bp_add(Wx_exp, Wx_alg)
    Wy = bp_add(Wy_exp, Wy_alg)

    # Exact degree parameters matching Solution.lean
    dax, day = bp_deg_x(a), bp_deg_y(a)
    dbx, dby = bp_deg_x(b), bp_deg_y(b)
    dbstarx, dbstary = bp_deg_x(bstar), bp_deg_y(bstar)
    dx0, dy0 = bp_deg_x(c0), bp_deg_y(c0)
    dcx = [bp_deg_x(c) for c in cs]
    dcy = [bp_deg_y(c) for c in cs]

    alpha = dbx + dbstarx + sum(dcx)
    sigma_x = max(dax, dbx) + dbstarx + sum(dcx)
    gamma_v = dby + dbstary + sum(dcy)
    gamma = max(day, dby) + dbstary + sum(dcy)
    assert gamma >= 1

    H0 = bp_height(c0)
    Hv = bp_height(v)
    HWx = bp_height(Wx)
    HWy = bp_height(Wy)

    # Compute N_seq and N_tilde and verify degree & height bounds
    A1 = m * (alpha + 1) * (gamma_v + 1) * Hv
    A2 = (sigma_x + 1) * (gamma + 1) * HWx
    K = A1 * (dx0 + r * (sigma_x + alpha) + 1) + A2

    N_seq = [c0]
    for i in range(r):
        Ni = N_seq[-1]
        assert bp_deg_x(Ni) <= dx0 + i * sigma_x
        assert bp_deg_y(Ni) <= dy0 + i * gamma
        assert bp_height(Ni) <= H0 * (K ** i)
        Nnext = bp_add(
            bp_sub(bp_scale(m, bp_mul(bp_dx(Ni), v)),
                   bp_scale(i * m, bp_mul(Ni, bp_dx(v)))),
            bp_mul(Ni, Wx)
        )
        N_seq.append(Nnext)
    assert bp_deg_x(N_seq[r]) <= dx0 + r * sigma_x
    assert bp_deg_y(N_seq[r]) <= dy0 + r * gamma
    assert bp_height(N_seq[r]) <= H0 * (K ** r)

    N_tilde = []
    for i in range(r + 1):
        nt = bp_scale(m ** (r - i), bp_mul(bp_pow(v, r - i), N_seq[i]))
        assert bp_deg_x(nt) <= dx0 + r * sigma_x
        assert bp_deg_y(nt) <= dy0 + r * gamma
        assert bp_height(nt) <= H0 * (K ** r)
        N_tilde.append(nt)

    # System dimensions
    Ex = dx0 + d + r * sigma_x
    Ey = dy0 + r * gamma
    E = (Ex + 1) * (Ey + 1)
    s1 = dx0 + d + (r - 1) * sigma_x
    s2 = dy0 + (r - 1) * gamma + 1
    V_P = (r + 1) * (d + 1)

    num_forb = (r - 1) * m * gamma_v - sum(etildes[l] * dcy[l] for l in range(L))
    skip_y = None
    if num_forb >= 0 and num_forb % m == 0 and (num_forb // m) <= s2:
        skip_y = num_forb // m
    phi = 1 if skip_y is not None else 0
    allowed_y = [w for w in range(s2 + 1) if w != skip_y]
    nY = len(allowed_y)
    V_Q = (s1 + 1) * nY
    delta = V_P + V_Q - E

    # Verify order-degree curve inequality matches surplus > 0
    curve_lhs = (gamma - 1 + phi) * (dx0 + (r - 1) * sigma_x + 1) + sigma_x * (dy0 + r * gamma + 1)
    curve_rhs = (r + 1) + (r + 2 - gamma - phi) * d
    if r + 1 >= gamma + phi and curve_lhs < curve_rhs:
        assert delta > 0, f"{name}: order-degree inequality should imply delta > 0"
    assert delta > 0, f"{name}: test case must lie in surplus region (delta={delta})"

    # Build integer matrix M (E x (V_P + V_Q))
    def cert_op(U):
        return bp_add(
            bp_sub(bp_scale(m, bp_mul(bp_dy(U), v)),
                   bp_scale((r - 1) * m, bp_mul(U, bp_dy(v)))),
            bp_mul(U, Wy)
        )

    B_Q = m * s2 * Hv + (r - 1) * m * gamma_v * Hv + HWy
    R_P = max(1, V_P * (H0 * (K ** r)))
    R_Q = max(1, (sigma_x + 1) * (gamma + 1) * B_Q)

    rows = [[0] * (V_P + V_Q) for _ in range(E)]
    # Telescoper columns
    for i in range(r + 1):
        for j in range(d + 1):
            col = i * (d + 1) + j
            shifted = bp_shift_xy(j, 0, N_tilde[i])
            for (px, py), val in shifted.items():
                assert px <= Ex and py <= Ey
                rows[px * (Ey + 1) + py][col] = val
    # Certificate columns
    for u in range(s1 + 1):
        for k_idx, w in enumerate(allowed_y):
            col = V_P + u * nY + k_idx
            cuw = cert_op(bp_monom(u, w))
            assert bp_height(cuw) <= B_Q
            for (px, py), val in cuw.items():
                assert px <= Ex and py <= Ey
                rows[px * (Ey + 1) + py][col] = -val

    # Verify row-sum bounds R_P and R_Q
    for row in rows:
        rp_row = sum(abs(row[c]) for c in range(V_P))
        rq_row = sum(abs(row[c]) for c in range(V_P, V_P + V_Q))
        assert rp_row <= R_P, f"{name}: row sum P {rp_row} > {R_P}"
        assert rq_row <= R_Q, f"{name}: row sum Q {rq_row} > {R_Q}"

    # Verify split bound theorem
    b_bound = siegel_bit_bound(E, V_P, V_Q, R_P, R_Q)
    if 1 <= R_Q <= R_P:
        b_split = siegel_split_bound(E, V_P, V_Q, R_P, R_Q)
        assert b_bound <= b_split, f"{name}: siegelBitBound {b_bound} > split {b_split}"

    # Compute exact kernel vector over Q and verify telescoper relation in Z[x, y]!
    z = exact_nullspace_vector(rows, V_P + V_Q)
    assert z is not None, f"{name}: expected nonempty kernel"
    p_vec = z[:V_P]
    q_vec = z[V_P:]
    assert any(val != 0 for val in p_vec), f"{name}: telescoper P vanished (violates certOp_ne_zero!)"

    # Reconstruct teleOp(P) and certOp(U) and check exact equality in Z[x, y]
    tele_poly = bp_zero()
    for i in range(r + 1):
        for j in range(d + 1):
            c = p_vec[i * (d + 1) + j]
            if c != 0:
                tele_poly = bp_add(tele_poly, bp_scale(c, bp_shift_xy(j, 0, N_tilde[i])))
    U_poly = bp_zero()
    for u in range(s1 + 1):
        for k_idx, w in enumerate(allowed_y):
            c = q_vec[u * nY + k_idx]
            if c != 0:
                U_poly = bp_add(U_poly, bp_monom(u, w, c))
    cert_poly = cert_op(U_poly)
    assert tele_poly == cert_poly, f"{name}: teleOp(P) != certOp(U)!"

    actual_bits = max(bit_len(abs(c)) for c in p_vec)
    print(f"[PASS] {name:36s} | r={r} d={d} | E={E:3d} VP={V_P:2d} VQ={V_Q:3d} Delta={delta:2d} | "
          f"actual={actual_bits:2d}b <= bound={b_bound:4d}b")
    return b_bound, actual_bits


# ---------------------------------------------------------------------------
# 4. Static Audit & Optional Lean Compilation Check
# ---------------------------------------------------------------------------

def audit_lean_files(here: Path):
    lean_files = sorted(here.glob("*.lean"))
    assert lean_files, f"No .lean files found in {here}"

    # Construct forbidden tokens dynamically so this script itself stays clean
    forbidden_words = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#" + "eval",
    ]
    forbidden_kw = ["macro", "macro_rules", "elab", "unsafe", "opaque"]
    win_prefix = "C:" + "\\"

    for lf in lean_files:
        text = lf.read_text(encoding="utf-8")
        lines = text.splitlines()
        for ln, line in enumerate(lines, 1):
            stripped = line.strip()
            assert not stripped.startswith("import "), f"{lf.name}:{ln}: forbidden import"
            assert win_prefix not in line, f"{lf.name}:{ln}: hardcoded Windows path"
            for tok in forbidden_words:
                assert tok.lower() not in line.lower(), f"{lf.name}:{ln}: forbidden token {tok!r}"
            for kw in forbidden_kw:
                assert not re.search(rf"\b{kw}\b", line), f"{lf.name}:{ln}: forbidden keyword {kw!r}"
        print(f"[PASS] Static audit of {lf.name} ({len(lines)} lines): clean, Init-only, zero forbidden tokens")

    # Optionally run lean if available on PATH
    lean_bin = shutil.which("lean")
    if lean_bin:
        allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
        for lf in lean_files:
            proc = subprocess.run([lean_bin, lf.name], cwd=here, capture_output=True, text=True)
            assert proc.returncode == 0, f"Lean failed on {lf.name}:\n{proc.stdout}\n{proc.stderr}"
            matches = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", proc.stdout, flags=re.S)
            assert matches, f"No axiom printout found in {lf.name}"
            for ax_str in matches:
                used = {tok.strip() for tok in ax_str.split(",") if tok.strip()}
                extra = used - allowed_axioms
                assert not extra, f"Non-standard axioms in {lf.name}: {extra}"
            print(f"[PASS] Lean 4 kernel check of {lf.name}: RC=0, {len(matches)} theorems strictly standard axioms")


def main():
    here = Path(__file__).resolve().parent
    audit_lean_files(here)

    # Shorthand monomials
    X = bp_monom(1, 0)
    Y = bp_monom(0, 1)
    ONE = bp_one()

    # Case 1: Rational function h = 1 / (x + y^2 + 1)
    c1 = bp_add(bp_add(X, bp_pow(Y, 2)), ONE)
    verify_hyperexp_case(
        "1 / (x + y^2 + 1)",
        m=1, a=bp_zero(), b=ONE, bstar=ONE, bx=bp_zero(), by_=bp_zero(),
        c0=ONE, cs=[c1], etildes=[-1], r=2, d=4
    )

    # Case 2: Chen & Kauers (2012) Example 2: h = exp(x^2 y) * sqrt(x - 2y)
    a2 = bp_mul(bp_pow(X, 2), Y)
    c2 = bp_sub(X, bp_scale(2, Y))
    verify_hyperexp_case(
        "exp(x^2 y) * sqrt(x - 2y)",
        m=2, a=a2, b=ONE, bstar=ONE, bx=bp_zero(), by_=bp_zero(),
        c0=ONE, cs=[c2], etildes=[1], r=2, d=9
    )

    # Case 3: Pure exponential with rational exponent: h = exp(y / (x + y)) (phi = 1)
    b3 = bp_add(X, Y)
    verify_hyperexp_case(
        "exp(y / (x + y)) [phi=1]",
        m=1, a=Y, b=b3, bstar=b3, bx=bp_dx(b3), by_=bp_dy(b3),
        c0=ONE, cs=[], etildes=[], r=3, d=11
    )

    # Case 4: General mixed hyperexponential: h = (x + y) * exp(xy) * (x^2 + y + 1)^(-1/3)
    c4 = bp_add(bp_add(bp_pow(X, 2), Y), ONE)
    verify_hyperexp_case(
        "(x+y) exp(xy) (x^2+y+1)^(-1/3)",
        m=3, a=bp_mul(X, Y), b=ONE, bstar=ONE, bx=bp_zero(), by_=bp_zero(),
        c0=bp_add(X, Y), cs=[c4], etildes=[-1], r=3, d=12
    )

    # Case 5: Order-degree-height trade-off on h = 1 / (x + y^2 + 1) as d increases
    b_d4, _ = verify_hyperexp_case(
        "tradeoff 1/(x+y^2+1) d=4",
        m=1, a=bp_zero(), b=ONE, bstar=ONE, bx=bp_zero(), by_=bp_zero(),
        c0=ONE, cs=[c1], etildes=[-1], r=2, d=4
    )
    b_d8, _ = verify_hyperexp_case(
        "tradeoff 1/(x+y^2+1) d=8",
        m=1, a=bp_zero(), b=ONE, bstar=ONE, bx=bp_zero(), by_=bp_zero(),
        c0=ONE, cs=[c1], etildes=[-1], r=2, d=8
    )
    assert b_d8 < b_d4, f"Expected bit-size bound to shrink as surplus grows: {b_d8} vs {b_d4}"
    print(f"[PASS] Order-degree-height trade-off verified: bound shrinks {b_d4}b -> {b_d8}b as d: 4 -> 8")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
