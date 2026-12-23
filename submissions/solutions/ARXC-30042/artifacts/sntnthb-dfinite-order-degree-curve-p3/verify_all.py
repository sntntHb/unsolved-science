#!/usr/bin/env python3
"""
Independent stdlib-only verification script for:
  Order-Degree Curves for General Bivariate D-Finite Functions
  (Problem 3 of Chen & Kauers, arXiv:1609.03768).

Verifies:
  1. Hygiene of the standalone Lean 4 file (zero external imports, zero forbidden tokens).
  2. Exact algebraic verification over Q[x, y] (using fractions.Fraction) of:
     - The order-degree curve formula and counting inequalities across parameter sweeps,
     - Explicit nonzero telescopers P(x, D_x) and polynomial certificates w(x, y)
       for concrete rank-1, rank-2, and rank-3 bivariate D-finite systems.
  3. Optional Lean 4 compilation and axiom verification if `lean` is available
     (via LEAN_BIN env var or PATH).
"""

import glob
import os
import shutil
import subprocess
import sys
from fractions import Fraction


def find_lean_file():
    here = os.path.dirname(os.path.abspath(__file__))
    preferred = os.path.join(here, "Solution.lean")
    if os.path.isfile(preferred):
        return preferred
    candidates = sorted(glob.glob(os.path.join(here, "*.lean")))
    if candidates:
        return candidates[0]
    raise FileNotFoundError("No .lean file found in " + here)


def check_lean_hygiene(lean_path):
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()
    lines = text.splitlines()
    # Build forbidden tokens dynamically so this script itself contains none
    forbidden = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    for tok in forbidden:
        for idx, line in enumerate(lines, 1):
            if tok.lower() in line.lower():
                raise AssertionError(f"Forbidden token found at line {idx} in {lean_path}")
    for kw in ("import ", "axiom ", "macro ", "macro_rules", "elab ", "unsafe ", "opaque "):
        for idx, line in enumerate(lines, 1):
            if line.lstrip().startswith(kw):
                raise AssertionError(f"Disallowed declaration '{kw.strip()}' at line {idx}")
    print(f"[PASS] Lean hygiene check: {os.path.basename(lean_path)} ({len(lines)} lines)")


# --- Exact bivariate polynomial arithmetic over Q ---

def poly_clean(p):
    return {k: v for k, v in p.items() if v != 0}


def poly_add(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, Fraction(0)) + v
    return poly_clean(r)


def poly_sub(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, Fraction(0)) - v
    return poly_clean(r)


def poly_scale(c, p):
    if c == 0:
        return {}
    return {k: c * v for k, v in p.items()}


def poly_mul(p, q):
    r = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            key = (i1 + i2, j1 + j2)
            r[key] = r.get(key, Fraction(0)) + v1 * v2
    return poly_clean(r)


def poly_pow(p, n):
    r = {(0, 0): Fraction(1)}
    for _ in range(n):
        r = poly_mul(r, p)
    return r


def poly_dx(p):
    return {(i - 1, j): i * v for (i, j), v in p.items() if i > 0}


def poly_dy(p):
    return {(i, j - 1): j * v for (i, j), v in p.items() if j > 0}


def deg_x(p):
    return max((i for i, _ in p.keys()), default=0)


def deg_y(p):
    return max((j for _, j in p.keys()), default=0)


def mat_deg_x(M):
    return max(deg_x(e) for row in M for e in row)


def mat_deg_y(M):
    return max(deg_y(e) for row in M for e in row)


def mat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    C = [[{} for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = {}
            for t in range(k):
                s = poly_add(s, poly_mul(A[i][t], B[t][j]))
            C[i][j] = s
    return C


def order_degree_curve(m, Bx, By, Gx, Gy, r):
    if By == 0:
        return (m * r * Bx) // (r + 1 - m)
    return (m * (Gy + 1) * r * Bx + m * Gx * r * By - m * Gx * Gy) // (r + 1 - m * (Gy + 1))


def rref_nullspace_exact(rows, ncols):
    """Exact Gaussian elimination over Q (fractions.Fraction)."""
    mat = [list(r) for r in rows]
    nrows = len(mat)
    pivots = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = Fraction(1, 1) / mat[r][c]
        mat[r] = [val * inv for val in mat[r]]
        for i in range(nrows):
            if i != r and mat[i][c] != 0:
                f = mat[i][c]
                row_r = mat[r]
                row_i = mat[i]
                for j in range(c, ncols):
                    row_i[j] -= f * row_r[j]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for idx, pc in enumerate(pivots):
            vec[pc] = -mat[idx][fc]
        basis.append(vec)
    return basis


def verify_counting_sweep():
    checked = 0
    for m in range(1, 5):
        for Bx in range(0, 4):
            for By in range(0, 4):
                for Gx in range(0, 4):
                    for Gy in range(0, 4):
                        r_min = m * (Gy + 1)
                        prev_d = None
                        for r in range(r_min, r_min + 5):
                            d = order_degree_curve(m, Bx, By, Gx, Gy, r)
                            if By == 0:
                                assert m * (d + r * Bx + 1) < (r + 1) * (d + 1)
                            else:
                                e = d + r * Bx - Gx
                                s = r * By - Gy
                                assert e >= 0 and s >= 0
                                lhs = m * (d + r * Bx + 1) * (r * By + 1) + m * (e + 1)
                                rhs = (r + 1) * (d + 1) + m * (e + 1) * (s + 1)
                                assert lhs < rhs
                                d_inf = m * (Gy + 1) * Bx + m * Gx * By
                                if m * Gx * Gy <= d_inf * (m * (Gy + 1) - 1):
                                    hyp = d_inf + (d_inf * (m * (Gy + 1) - 1) - m * Gx * Gy) // (r + 1 - m * (Gy + 1))
                                    assert d == hyp
                                    if prev_d is not None:
                                        assert d <= prev_d
                                    prev_d = d
                            checked += 1
    print(f"[PASS] Arithmetic counting & hyperbola sweep: {checked} parameter tuples verified")


def verify_exact_telescoper(name, q, Mx, My, r_values):
    m = len(Mx)
    ax, ay = deg_x(q), deg_y(q)
    bx, by = mat_deg_x(Mx), mat_deg_y(Mx)
    gx, gy = mat_deg_x(My), mat_deg_y(My)

    Bx = max(ax, bx)
    By = max(ay, by)
    Gx = max(ax, gx)
    Gy = max(ay - 1 if ay > 0 else 0, gy)
    r_min = m * (Gy + 1)

    r_max = max(r_values)
    N = [[{(0, 0): Fraction(1)} if i == j else {} for j in range(m)] for i in range(m)]
    N_list = [N]
    dqx = poly_dx(q)
    for i in range(r_max):
        Ni = N_list[-1]
        NiMx = mat_mul(Ni, Mx)
        Ni1 = [[{} for _ in range(m)] for _ in range(m)]
        for a in range(m):
            for b in range(m):
                t1 = poly_mul(q, poly_dx(Ni[a][b]))
                t2 = poly_scale(Fraction(-i), poly_mul(dqx, Ni[a][b]))
                Ni1[a][b] = poly_add(poly_add(t1, t2), NiMx[a][b])
        N_list.append(Ni1)

    dqy = poly_dy(q)
    for r in r_values:
        assert r >= r_min
        d = order_degree_curve(m, Bx, By, Gx, Gy, r)
        if By >= 1:
            e = d + r * Bx - Gx
            s = r * By - Gy
            dx_eq = d + r * Bx
            dy_eq = r * By
        else:
            e = -1
            s = -1
            dx_eq = d + r * Bx
            dy_eq = 0

        n_c = (r + 1) * (d + 1)
        n_w = m * (e + 1) * (s + 1) if (e >= 0 and s >= 0) else 0
        ncols = n_c + n_w
        nrows = m * (dx_eq + 1) * (dy_eq + 1)

        def row_idx(k, ix, iy):
            return (k * (dx_eq + 1) + ix) * (dy_eq + 1) + iy

        mat = [[Fraction(0)] * ncols for _ in range(nrows)]
        for i in range(r + 1):
            qpow = poly_pow(q, r - i)
            for k in range(m):
                base_poly = poly_mul(qpow, N_list[i][0][k])
                for jx in range(d + 1):
                    col = i * (d + 1) + jx
                    for (ix, iy), val in base_poly.items():
                        mat[row_idx(k, ix + jx, iy)][col] += val

        if n_w > 0:
            for k in range(m):
                for jx in range(e + 1):
                    for jy in range(s + 1):
                        col = n_c + (k * (e + 1) + jx) * (s + 1) + jy
                        mon = {(jx, jy): Fraction(1)}
                        diag = poly_sub(poly_mul(q, poly_dy(mon)),
                                        poly_scale(Fraction(r - 1), poly_mul(dqy, mon)))
                        for (ix, iy), val in diag.items():
                            mat[row_idx(k, ix, iy)][col] -= val
                        for l in range(m):
                            term = poly_mul(mon, My[k][l])
                            for (ix, iy), val in term.items():
                                mat[row_idx(l, ix, iy)][col] -= val

        basis = rref_nullspace_exact(mat, ncols)
        sol = None
        for vec in basis:
            if any(vec[col] != 0 for col in range(n_c)):
                sol = vec
                break
        assert sol is not None, f"No nonzero telescoper found for {name} at r={r}"

        # Reconstruct exact polynomials c_i(x) and w_k(x, y) and verify polynomial identity over Q[x, y]!
        c_polys = []
        for i in range(r + 1):
            ci = {}
            for jx in range(d + 1):
                val = sol[i * (d + 1) + jx]
                if val != 0:
                    ci[(jx, 0)] = val
            c_polys.append(ci)
            assert deg_x(ci) <= d

        assert any(bool(ci) for ci in c_polys)

        w_polys = [{} for _ in range(m)]
        if n_w > 0:
            for k in range(m):
                wk = {}
                for jx in range(e + 1):
                    for jy in range(s + 1):
                        val = sol[n_c + (k * (e + 1) + jx) * (s + 1) + jy]
                        if val != 0:
                            wk[(jx, jy)] = val
                w_polys[k] = wk
                assert deg_x(wk) <= e and deg_y(wk) <= s

        # Verify exact polynomial identity for each component j = 0 .. m - 1
        for j in range(m):
            lhs = {}
            for i in range(r + 1):
                term = poly_mul(c_polys[i], poly_mul(poly_pow(q, r - i), N_list[i][0][j]))
                lhs = poly_add(lhs, term)
            rhs = poly_sub(poly_mul(q, poly_dy(w_polys[j])),
                           poly_scale(Fraction(r - 1), poly_mul(dqy, w_polys[j])))
            for k in range(m):
                rhs = poly_add(rhs, poly_mul(w_polys[k], My[k][j]))
            assert poly_sub(lhs, rhs) == {}, f"Polynomial identity mismatch for {name} r={r} j={j}"

        print(f"[PASS] Exact Q[x,y] telescoper verified: {name}, m={m}, r={r}, d<={d}")


def check_lean_build(lean_path):
    lean_bin = os.environ.get("LEAN_BIN") or shutil.which("lean")
    if not lean_bin:
        print("[INFO] `lean` not on PATH (set LEAN_BIN to run Lean check); skipping Lean invocation.")
        return
    proc = subprocess.run([lean_bin, lean_path], capture_output=True, text=True)
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean failed with exit code {proc.returncode}")
    out = proc.stdout + "\n" + proc.stderr
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    found_axioms = 0
    for line in out.splitlines():
        if "depends on axioms:" in line:
            found_axioms += 1
            rhs = line.split("depends on axioms:", 1)[1].strip()
            assert rhs.startswith("[") and rhs.endswith("]"), f"Unexpected axiom line: {line}"
            axs = {a.strip() for a in rhs[1:-1].split(",") if a.strip()}
            assert axs.issubset(allowed), f"Unexpected axioms: {axs}"
    assert found_axioms >= 1, "Expected #print axioms output"
    print(f"[PASS] Lean build succeeded (rc=0) with standard axioms only ({found_axioms} theorems checked)")


def main():
    lean_path = find_lean_file()
    check_lean_hygiene(lean_path)
    verify_counting_sweep()

    # Exact Q[x, y] verification on concrete D-finite systems of ranks m = 1, 2, 3
    verify_exact_telescoper(
        "Rational 1/(1-xy)",
        {(0, 0): Fraction(1), (1, 1): Fraction(-1)},
        [[{(0, 1): Fraction(1)}]],
        [[{(1, 0): Fraction(1)}]],
        [1, 2, 3],
    )
    verify_exact_telescoper(
        "exp(xy)*cos(y)",
        {(0, 0): Fraction(1)},
        [[{(0, 1): Fraction(1)}, {}], [{}, {(0, 1): Fraction(1)}]],
        [[{(1, 0): Fraction(1)}, {(0, 0): Fraction(-1)}],
         [{(0, 0): Fraction(1)}, {(1, 0): Fraction(1)}]],
        [2, 3, 4],
    )
    verify_exact_telescoper(
        "exp(x)*sin(y) [By=0]",
        {(0, 0): Fraction(1)},
        [[{(0, 0): Fraction(1)}, {}], [{}, {(0, 0): Fraction(1)}]],
        [[{}, {(0, 0): Fraction(1)}], [{(0, 0): Fraction(-1)}, {}]],
        [2, 3, 4],
    )
    verify_exact_telescoper(
        "Rank-3 exp(xy) + sin(y)",
        {(0, 0): Fraction(1)},
        [[{(0, 1): Fraction(1)}, {}, {}], [{}, {}, {}], [{}, {}, {}]],
        [[{(1, 0): Fraction(1)}, {}, {}],
         [{}, {}, {(0, 0): Fraction(1)}],
         [{}, {(0, 0): Fraction(-1)}, {}]],
        [3, 4],
    )

    check_lean_build(lean_path)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
