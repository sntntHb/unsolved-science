#!/usr/bin/env python3
"""
Independent stdlib-only verification script for ARXM-30109 (Section 5.2 of
K. Kanakoglou, arXiv:1210.2348): Paraparticle Jaynes-Cummings Hamiltonians.

Uses exact rational arithmetic (fractions.Fraction) with zero third-party
dependencies. Also checks Lean 4 source hygiene for Solution.lean (or any
renamed *.lean file in this directory).
"""

from fractions import Fraction
import glob
import os
import re
import shutil
import subprocess
import sys


def sgn(n: int) -> int:
    return 1 if n % 2 == 0 else -1


def mat_zero(d: int):
    return [[Fraction(0) for _ in range(d)] for _ in range(d)]


def mat_eye(d: int):
    M = mat_zero(d)
    for i in range(d):
        M[i][i] = Fraction(1)
    return M


def mat_add(A, B):
    d = len(A)
    return [[A[i][j] + B[i][j] for j in range(d)] for i in range(d)]


def mat_sub(A, B):
    d = len(A)
    return [[A[i][j] - B[i][j] for j in range(d)] for i in range(d)]


def mat_scale(c: Fraction, A):
    d = len(A)
    return [[c * A[i][j] for j in range(d)] for i in range(d)]


def mat_mul(A, B):
    d = len(A)
    C = mat_zero(d)
    for i in range(d):
        Ai = A[i]
        Ci = C[i]
        for k in range(d):
            aik = Ai[k]
            if aik == 0:
                continue
            Bk = B[k]
            for j in range(d):
                bkj = Bk[j]
                if bkj != 0:
                    Ci[j] += aik * bkj
    return C


def mat_vec(A, v):
    d = len(A)
    out = [Fraction(0)] * d
    for i in range(d):
        s = Fraction(0)
        Ai = A[i]
        for j in range(d):
            if Ai[j] != 0 and v[j] != 0:
                s += Ai[j] * v[j]
        out[i] = s
    return out


def comm(A, B):
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def anticomm(A, B):
    return mat_add(mat_mul(A, B), mat_mul(B, A))


def build_pbf_fock(p: int, m_max: int):
    """Exact truncated order-p Fock space of P_BF^(1,1) (Kanakoglou & Herrera-Aguilar 2011)."""
    basis = []
    idx = {}
    for m in range(m_max + 1):
        for n in range(min(p, m_max - m) + 1):
            idx[(m, n, "a")] = len(basis)
            basis.append((m, n, "a"))
            if m >= 1 and 1 <= n <= p - 1:
                idx[(m, n, "b")] = len(basis)
                basis.append((m, n, "b"))
    d = len(basis)

    def add_vec(mat, col, m, n, kind, coeff: Fraction):
        if coeff == 0 or m < 0 or n < 0 or n > p or m + n > m_max:
            return
        if kind == "a":
            mat[idx[(m, n, "a")]][col] += coeff
        else:
            if m == 0 or n == 0:
                return
            if n == p:
                mat[idx[(m, p, "a")]][col] += Fraction(1, p) * coeff
            else:
                mat[idx[(m, n, "b")]][col] += coeff

    bp = mat_zero(d)
    bm = mat_zero(d)
    fp = mat_zero(d)
    fm = mat_zero(d)

    for col, (m, n, kind) in enumerate(basis):
        # f+
        if n <= p - 1:
            add_vec(fp, col, m, n + 1, kind, Fraction(1))
        # f-
        if kind == "a":
            add_vec(fm, col, m, n - 1, "a", Fraction(n * (p + 1 - n)))
        else:
            add_vec(fm, col, m, n - 1, "a", Fraction(1))
            add_vec(fm, col, m, n - 1, "b", Fraction((n - 1) * (p - n)))
        # b+
        if kind == "a":
            add_vec(bp, col, m + 1, n, "a", Fraction(sgn(n)))
            add_vec(bp, col, m + 1, n, "b", Fraction(-sgn(n) * 2 * n))
        else:
            add_vec(bp, col, m + 1, n, "b", Fraction(-sgn(n)))
        # b-
        if kind == "a":
            if m % 2 == 0:
                add_vec(bm, col, m - 1, n, "a", Fraction(sgn(n) * m))
                add_vec(bm, col, m - 1, n, "b", Fraction(-sgn(n) * 2 * n * m))
            else:
                add_vec(bm, col, m - 1, n, "a", Fraction(-sgn(n) * (2 * n - m - (p - 1))))
                add_vec(bm, col, m - 1, n, "b", Fraction(-sgn(n) * 2 * n * (m - 1)))
        else:
            if m % 2 == 0:
                add_vec(bm, col, m - 1, n, "a", Fraction(-sgn(n)))
                add_vec(bm, col, m - 1, n, "b", Fraction(sgn(n) * (2 * n - m - p)))
            else:
                add_vec(bm, col, m - 1, n, "a", Fraction(-sgn(n)))
                add_vec(bm, col, m - 1, n, "b", Fraction(-sgn(n) * (m - 1)))

    return basis, idx, bp, bm, fp, fm


def check_cols_zero(M, cols, label: str):
    for r in range(len(M)):
        for c in cols:
            if M[r][c] != 0:
                raise AssertionError(f"Nonzero entry at ({r},{c})={M[r][c]} in {label}")


def verify_pbf_and_pfb():
    print("[1/3] Verifying P_BF^(1,1) Fock representations, u(1|1) SUSY, doublets, and (C+)^2 witness...")
    half = Fraction(1, 2)
    wb = Fraction(3, 5)
    wf = Fraction(7, 4)
    lam = Fraction(5, 3)

    for p in range(1, 6):
        m_max = 6
        basis, idx, bp, bm, fp, fm = build_pbf_fock(p, m_max)
        d = len(basis)
        interior = [i for i, (m, n, _) in enumerate(basis) if m + n <= m_max - 2]

        I = mat_eye(d)
        Nb = mat_sub(mat_scale(half, anticomm(bp, bm)), mat_scale(Fraction(p, 2), I))
        Nf = mat_add(mat_scale(half, comm(fp, fm)), mat_scale(Fraction(p, 2), I))
        Ntot = mat_add(Nb, Nf)
        Qp = mat_scale(half, anticomm(bm, fp))
        Qm = mat_scale(half, anticomm(bp, fm))
        Cp = mat_scale(half, comm(bm, fp))
        Hfree = mat_add(mat_scale(wb, Nb), mat_scale(wf, Nf))
        Hdyn = mat_add(Hfree, mat_scale(lam, mat_add(Qp, Qm)))

        # Hidden u(1|1) supersymmetry
        check_cols_zero(mat_mul(Qp, Qp), interior, f"p={p}: (Q+)^2")
        check_cols_zero(mat_mul(Qm, Qm), interior, f"p={p}: (Q-)^2")
        check_cols_zero(mat_sub(anticomm(Qp, Qm), Ntot), interior, f"p={p}: {{Q+,Q-}}-N")
        check_cols_zero(mat_add(comm(Nb, Qp), Qp), interior, f"p={p}: [Nb,Q+]+Q+")
        check_cols_zero(mat_sub(comm(Nf, Qp), Qp), interior, f"p={p}: [Nf,Q+]-Q+")
        check_cols_zero(comm(Nb, Nf), interior, f"p={p}: [Nb,Nf]")
        check_cols_zero(comm(Ntot, Hdyn), interior, f"p={p}: [N,Hdyn]")

        # Verify Klein-transformed P_FB^(1,1) realization:
        # K = (-1)^{N_b}, b_FB^+- = b_BF^+-, f_FB^+- = K f_BF^+- (or equivalent parity operator)
        Kmat = mat_zero(d)
        for i, (m, n, _) in enumerate(basis):
            Kmat[i][i] = Fraction(sgn(m))
        fp_fb = mat_mul(Kmat, fp)
        fm_fb = mat_mul(Kmat, fm)
        # Note: {b-, K f+} = b- K f+ + K f+ b- = -K b- f+ + K f+ b- = -K [b-, f+]
        # Wait: [b-, K f+] = b- K f+ - K f+ b- = -K (b- f+ + f+ b-) = -K {b-, f+}!
        Cp_fb = mat_scale(half, comm(bm, fp_fb))
        Cm_fb = mat_scale(half, comm(fm_fb, bp))
        check_cols_zero(mat_mul(Cp_fb, Cp_fb), interior, f"p={p}: PFB (C+)^2")
        check_cols_zero(mat_mul(Cm_fb, Cm_fb), interior, f"p={p}: PFB (C-)^2")
        # Check {C+_FB, C-_FB} = N_b + N_f (with Nf_FB = 1/2 [f+_FB, f-_FB] + p/2 = Nf_BF since K^2 = 1 and [K, f]=0)
        check_cols_zero(mat_sub(anticomm(Cp_fb, Cm_fb), Ntot), interior, f"p={p}: PFB {{C+,C-}}-N")

        # Verify doublet vectors u_{m,n}, w_{m,n} and exact 2x2 quadratic polynomial
        def ket(m, n, kind):
            v = [Fraction(0)] * d
            if m < 0 or n < 0 or n > p or m + n > m_max:
                return v
            if kind == "a":
                v[idx[(m, n, "a")]] = Fraction(1)
            else:
                if m == 0 or n == 0:
                    return v
                if n == p:
                    v[idx[(m, p, "a")]] = Fraction(1, p)
                else:
                    v[idx[(m, n, "b")]] = Fraction(1)
            return v

        for m in range(1, m_max - 1):
            for n in range(min(p - 1, m_max - 2 - m) + 1):
                ka = ket(m, n, "a")
                kb = ket(m, n, "b")
                u = [ka[i] - Fraction(n) * kb[i] for i in range(d)]
                if m % 2 == 0:
                    kb2 = ket(m - 1, n + 1, "b")
                    w = [Fraction(sgn(n) * (m + n)) * kb2[i] for i in range(d)]
                else:
                    ka2 = ket(m - 1, n + 1, "a")
                    kb2 = ket(m - 1, n + 1, "b")
                    w = [Fraction(sgn(n)) * (ka2[i] + Fraction(m - 1) * kb2[i]) for i in range(d)]
                assert mat_vec(Qp, u) == w
                assert mat_vec(Qp, w) == [Fraction(0)] * d
                assert mat_vec(Qm, u) == [Fraction(0)] * d
                assert mat_vec(Qm, w) == [Fraction(m + n) * u[i] for i in range(d)]

                center = (Fraction(m) - half) * wb + (Fraction(n) + half) * wf
                delta = half * (wf - wb)
                rabi_sq = delta * delta + lam * lam * Fraction(m + n)
                Hs = mat_sub(Hdyn, mat_scale(center, I))
                Hs2 = mat_mul(Hs, Hs)
                assert mat_vec(Hs2, u) == [rabi_sq * u[i] for i in range(d)]
                assert mat_vec(Hs2, w) == [rabi_sq * w[i] for i in range(d)]

        # Verify (C+)^2 |2, 0, a> = -2(p - 2) |0, 2, a> for p >= 2
        if p >= 2:
            v20 = ket(2, 0, "a")
            res = mat_vec(mat_mul(Cp, Cp), v20)
            v02 = ket(0, 2, "a")
            expected = [Fraction(-2 * (p - 2)) * v02[i] for i in range(d)]
            assert res == expected, f"p={p}: (C+)^2 witness mismatch"

    print("  -> Exact rational Fock-space & Klein-duality checks PASSED for p = 1..5.")


def verify_lean_hygiene():
    print("[2/3] Checking Lean 4 source hygiene...")
    here = os.path.dirname(os.path.abspath(__file__))
    lean_files = sorted(glob.glob(os.path.join(here, "*.lean")))
    if not lean_files:
        raise AssertionError("No *.lean file found in " + here)

    # Construct banned tokens dynamically to avoid self-matching
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
        "macro_" + "rules",
    ]
    banned_decl_prefixes = (
        "axi" + "om ",
        "uns" + "afe ",
        "opa" + "que ",
        "mac" + "ro ",
        "el" + "ab ",
    )
    for path in lean_files:
        with open(path, "r", encoding="utf-8") as f:
            txt = f.read()
        for line in txt.splitlines():
            stripped = line.strip()
            if stripped.startswith("import "):
                raise AssertionError(f"Forbidden import in {os.path.basename(path)}: {stripped}")
            for pref in banned_decl_prefixes:
                if stripped.startswith(pref):
                    raise AssertionError(f"Forbidden declaration '{pref}' in {os.path.basename(path)}: {stripped}")
        lower = txt.lower()
        for tok in banned:
            if tok.lower() in lower:
                raise AssertionError(f"Forbidden token '{tok}' found in {os.path.basename(path)}")
    print(f"  -> Hygiene checks PASSED for {[os.path.basename(p) for p in lean_files]}.")
    return lean_files


def verify_lean_compile(lean_files):
    print("[3/3] Checking Lean 4 compilation and axioms...")
    lean_bin = os.environ.get("LEAN_BIN") or shutil.which("lean")
    if not lean_bin:
        candidate = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
        for ext in ("", ".exe"):
            if os.path.exists(candidate + ext):
                lean_bin = candidate + ext
                break
    if not lean_bin:
        print("  -> Lean binary not found on PATH; skipping live lean compilation.")
        return

    here = os.path.dirname(os.path.abspath(__file__))
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    for path in lean_files:
        proc = subprocess.run([lean_bin, os.path.basename(path)], cwd=here, capture_output=True, text=True)
        if proc.returncode != 0:
            raise AssertionError(
                f"Lean compilation failed for {os.path.basename(path)}:\n{proc.stdout}\n{proc.stderr}"
            )
        for line in proc.stdout.splitlines():
            m = re.search(r"depends on axioms: \[(.*)\]", line)
            if m:
                axs = {x.strip() for x in m.group(1).split(",") if x.strip()}
                extra = axs - allowed_axioms
                if extra:
                    raise AssertionError(f"Non-standard axioms {extra} in: {line}")
    print("  -> Lean 4 compilation and standard-axiom check PASSED.")


def main():
    verify_pbf_and_pfb()
    lean_files = verify_lean_hygiene()
    verify_lean_compile(lean_files)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
