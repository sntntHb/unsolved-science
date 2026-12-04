#!/usr/bin/env python3
"""Independent pure-stdlib verifier for the FORM-20857 resolution
(natural bases of non-perfect evolution algebras, Question 14 of arXiv:2610.22248).

Checks:
  1. Explicit algebras A_2 and A_n (n = 3..12): non-degenerate, non-perfect,
     explicit infinite family of pairwise inequivalent natural bases over Q,
     exact automorphism group sizes over small finite fields.
  2. A non-perfect algebra with a unique natural basis (pairwise non-collinear squares).
  3. Exact finite-field counting identities for orthogonal bases of diagonal forms:
       odd q :  2 * d! * |OB(a)| = |O_self(a)|  and |O_self(a)| = |O(d, q, a)| (closed form)
       even q:  d! * |OB(a)| = |O_unit(a)|
  4. Multi-block product formula |NB(A)| = prod_k |OB(V_k, w_k)| on several algebras
     (computational check; the block-orthogonal characterization behind it is Theorem 1).
  5. Forbidden-token audit of the repository.
  6. Direct Lean 4 compile + axiom audit of EvolutionNaturalBases.lean.
"""
import itertools
import math
import os
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
FAILURES = []


def check(cond, msg):
    if cond:
        print("  [OK]  " + msg)
    else:
        print("  [FAIL] " + msg)
        FAILURES.append(msg)


# ---------------------------------------------------------------------------
# Finite fields GF(q), q in {2, 3, 4, 5, 7}
# ---------------------------------------------------------------------------
class GF:
    def __init__(self, q):
        self.q = q
        self.elems = list(range(q))
        if q == 4:
            # GF(4) = F2[x]/(x^2+x+1), element b1*x + b0 encoded as 2*b1 + b0
            self.char = 2
            self._mul = [[self._gf4mul(a, b) for b in range(4)] for a in range(4)]
        else:
            self.char = q
            self._mul = None

    @staticmethod
    def _gf4mul(a, b):
        a1, a0 = a >> 1, a & 1
        b1, b0 = b >> 1, b & 1
        c2 = a1 & b1
        c1 = (a1 & b0) ^ (a0 & b1)
        c0 = a0 & b0
        # x^2 = x + 1
        c1 ^= c2
        c0 ^= c2
        return (c1 << 1) | c0

    def add(self, a, b):
        return a ^ b if self.q == 4 else (a + b) % self.q

    def neg(self, a):
        return a if self.q == 4 else (-a) % self.q

    def mul(self, a, b):
        return self._mul[a][b] if self.q == 4 else (a * b) % self.q

    def inv(self, a):
        for b in self.elems:
            if self.mul(a, b) == 1:
                return b
        raise ZeroDivisionError

    def is_square(self, a):
        return any(self.mul(x, x) == a for x in self.elems)

    def chi(self, a):
        if a == 0:
            return 0
        return 1 if self.is_square(a) else -1

    def nonsquare(self):
        for a in self.elems[1:]:
            if not self.is_square(a):
                return a
        return None


def dot(F, a, x, y):
    s = 0
    for i in range(len(x)):
        s = F.add(s, F.mul(a[i], F.mul(x[i], y[i])))
    return s


def canon_line(F, v):
    """Canonical representative of the line spanned by v (first nonzero coordinate = 1)."""
    for c in v:
        if c != 0:
            ic = F.inv(c)
            return tuple(F.mul(ic, x) for x in v)
    return None


def all_lines(F, n):
    seen = set()
    out = []
    for v in itertools.product(F.elems, repeat=n):
        if any(v):
            L = canon_line(F, v)
            if L not in seen:
                seen.add(L)
                out.append(L)
    return out


def rank(F, rows):
    m = [list(r) for r in rows]
    rk = 0
    ncols = len(m[0]) if m else 0
    for c in range(ncols):
        piv = None
        for r in range(rk, len(m)):
            if m[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        ip = F.inv(m[rk][c])
        m[rk] = [F.mul(ip, x) for x in m[rk]]
        for r in range(len(m)):
            if r != rk and m[r][c] != 0:
                f = m[r][c]
                m[r] = [F.add(m[r][j], F.neg(F.mul(f, m[rk][j]))) for j in range(ncols)]
        rk += 1
    return rk


# ---------------------------------------------------------------------------
# Orthogonal-basis counting for diagonal forms
# ---------------------------------------------------------------------------
def count_frames_with_diag(F, a, targets):
    """Ordered frames (v_1..v_d), pairwise a-orthogonal, with dot(v_p, v_p) = targets[p]."""
    d = len(a)
    vecs = list(itertools.product(F.elems, repeat=d))
    norm = {v: dot(F, a, v, v) for v in vecs}
    by_norm = {}
    for v in vecs:
        by_norm.setdefault(norm[v], []).append(v)

    def rec(p, chosen):
        if p == d:
            return 1
        total = 0
        for v in by_norm.get(targets[p], []):
            if all(dot(F, a, v, w) == 0 for w in chosen):
                chosen.append(v)
                total += rec(p + 1, chosen)
                chosen.pop()
        return total

    return rec(0, [])


def count_OB(F, a):
    """Number of orthogonal bases up to permutation and scaling: sets of d mutually
    a-orthogonal anisotropic lines."""
    d = len(a)
    lines = [L for L in all_lines(F, d) if dot(F, a, L, L) != 0]
    idx = {L: i for i, L in enumerate(lines)}
    count = 0

    def rec(start, chosen):
        nonlocal count
        if len(chosen) == d:
            count += 1
            return
        for j in range(start, len(lines)):
            L = lines[j]
            if all(dot(F, a, L, M) == 0 for M in chosen):
                chosen.append(L)
                rec(j + 1, chosen)
                chosen.pop()

    rec(0, [])
    return count


def orthogonal_group_order_odd(F, a):
    q = F.q
    d = len(a)
    det = 1
    for x in a:
        det = F.mul(det, x)
    if d == 1:
        return 2
    if d == 2:
        return 2 * (q - F.chi(F.neg(det)))
    if d == 3:
        return 2 * q * (q * q - 1)
    if d == 4:
        return 2 * q * q * (q * q - 1) * (q * q - F.chi(det))
    raise ValueError


# ---------------------------------------------------------------------------
# Evolution algebras: natural bases and automorphisms
# ---------------------------------------------------------------------------
def evo_mul(F, sq, x, y):
    n = len(sq)
    out = [0] * n
    for i in range(n):
        c = F.mul(x[i], y[i])
        if c:
            for k in range(n):
                out[k] = F.add(out[k], F.mul(c, sq[i][k]))
    return tuple(out)


def count_NB(F, sq):
    """Natural bases up to permutation and scaling: sets of n independent lines with
    pairwise zero products."""
    n = len(sq)
    lines = all_lines(F, n)
    zero = tuple([0] * n)
    count = 0

    def rec(start, chosen):
        nonlocal count
        if len(chosen) == n:
            if rank(F, chosen) == n:
                count += 1
            return
        for j in range(start, len(lines)):
            L = lines[j]
            if all(evo_mul(F, sq, L, M) == zero for M in chosen):
                chosen.append(L)
                rec(j + 1, chosen)
                chosen.pop()

    rec(0, [])
    return count


def count_aut(F, sq):
    """|Aut(A)| by brute force over invertible matrices (columns f_i = phi(e_i))."""
    n = len(sq)
    zero = tuple([0] * n)
    vecs = [v for v in itertools.product(F.elems, repeat=n) if any(v)]
    total = 0

    def image_sq(i, cols):
        out = [0] * n
        for k in range(n):
            c = sq[i][k]
            if c:
                for j in range(n):
                    out[j] = F.add(out[j], F.mul(c, cols[k][j]))
        return tuple(out)

    def rec(cols):
        nonlocal total
        p = len(cols)
        if p == n:
            if rank(F, cols) == n and all(evo_mul(F, sq, cols[i], cols[i]) == image_sq(i, cols)
                                           for i in range(n)):
                total += 1
            return
        for v in vecs:
            if all(evo_mul(F, sq, v, w) == zero for w in cols):
                cols.append(v)
                rec(cols)
                cols.pop()

    rec([])
    return total


def std(n, i, one=1):
    return tuple(one if k == i else 0 for k in range(n))


def algA2_sq(one=1):
    return [std(2, 0, one), std(2, 0, one)]


def algAn_sq(n, one=1, zero=0):
    rows = []
    for i in range(n):
        if i <= 1:
            rows.append(tuple(one if k == 0 else zero for k in range(n)))
        elif i == 2:
            rows.append(tuple(one if k <= 2 else zero for k in range(n)))
        else:
            rows.append(tuple(one if (k + 1 == i or k == i) else zero for k in range(n)))
    return rows


def rank_Q(rows):
    m = [[Fraction(x) for x in r] for r in rows]
    rk = 0
    nc = len(m[0])
    for c in range(nc):
        piv = next((r for r in range(rk, len(m)) if m[r][c] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        for r in range(len(m)):
            if r != rk and m[r][c] != 0:
                f = m[r][c] / m[rk][c]
                m[r] = [m[r][j] - f * m[rk][j] for j in range(nc)]
        rk += 1
    return rk


def evo_mul_Q(sq, x, y):
    n = len(sq)
    return tuple(sum(Fraction(x[i]) * y[i] * sq[i][k] for i in range(n)) for k in range(n))


# ---------------------------------------------------------------------------
def section1():
    print("[1] Explicit algebras A_2 and A_n")
    # Over Q: explicit infinite family u_t = e0 + t e1, v_t = t e0 - e1 (plus e2..e_{n-1}).
    for n in [2] + list(range(3, 13)):
        sq = algA2_sq() if n == 2 else algAn_sq(n)
        nondeg = all(any(r) for r in sq)
        nonperfect = rank_Q(sq) < n
        lines = set()
        ok = True
        for t in range(1, 21):
            basis = [tuple([1, t] + [0] * (n - 2)), tuple([t, -1] + [0] * (n - 2))]
            basis += [std(n, k) for k in range(2, n)]
            if rank_Q(basis) != n:
                ok = False
            for p in range(n):
                for r in range(p + 1, n):
                    if any(evo_mul_Q(sq, basis[p], basis[r])):
                        ok = False
            lines.add(frozenset(tuple(Fraction(c) / next(x for x in b if x != 0) for c in b)
                                for b in basis))
        check(nondeg and nonperfect, f"A_{n}: non-degenerate and non-perfect (rank A^2 = {rank_Q(sq)} < {n})")
        check(ok and len(lines) == 20, f"A_{n}: 20 explicit pairwise inequivalent natural bases over Q")
    for q in (2, 3, 5):
        F = GF(q)
        a = count_aut(F, algA2_sq())
        expected = 1 if q == 2 else 2
        check(a == expected, f"|Aut(A_2)| over F_{q} = {a} (expected {expected})")
    for (q, n) in ((2, 3), (2, 4), (3, 3)):
        F = GF(q)
        a = count_aut(F, algAn_sq(n))
        check(a == 1, f"|Aut(A_{n})| over F_{q} = {a} (expected 1)")


def section2():
    print("[2] Non-perfect algebra with a unique natural basis")
    for q in (3, 5):
        F = GF(q)
        sq = [std(3, 0), std(3, 1), (1, 1, 0)]
        nb = count_NB(F, sq)
        check(rank(F, sq) == 2, f"F_{q}: e0^2=e0, e1^2=e1, e2^2=e0+e1 is non-perfect (rank 2 < 3)")
        check(nb == 1, f"F_{q}: number of natural bases up to equivalence = {nb} (expected 1)")


def section3():
    print("[3] Finite-field counting of orthogonal bases")
    for (q, dmax) in ((3, 4), (5, 3)):
        F = GF(q)
        nu = F.nonsquare()
        for d in range(1, dmax + 1):
            for a in ([1] * d, [1] * (d - 1) + [nu]):
                O = count_frames_with_diag(F, a, a)
                OB = count_OB(F, a)
                closed = orthogonal_group_order_odd(F, a)
                check(2 * math.factorial(d) * OB == O,
                      f"F_{q}, a={a}: 2*{d}!*|OB|={2 * math.factorial(d) * OB} = |O_self|={O}")
                check(O == closed, f"F_{q}, a={a}: |O_self|={O} = closed form {closed}")
    for (q, dmax) in ((2, 5), (4, 3)):
        F = GF(q)
        for d in range(1, dmax + 1):
            a = [1] * d
            O = count_frames_with_diag(F, a, [1] * d)
            OB = count_OB(F, a)
            check(math.factorial(d) * OB == O,
                  f"F_{q}, a={a}: {d}!*|OB|={math.factorial(d) * OB} = |O_unit|={O}")


def section4():
    print("[4] Multi-block product formula |NB(A)| = prod |OB(block)|")
    cases = [
        (3, [(1, 0, 0), (1, 0, 0), (0, 0, 1)], [[1, 1], [1]]),
        (3, [(1, 0, 0), (2, 0, 0), (0, 0, 1)], [[1, 2], [1]]),
        (3, [(1, 0, 0), (1, 0, 0), (1, 0, 0)], [[1, 1, 1]]),
        (3, [(1, 0, 0, 0), (2, 0, 0, 0), (0, 0, 1, 1), (0, 0, 1, 1)], [[1, 2], [1, 1]]),
        (5, [(1, 0, 0), (2, 0, 0), (0, 1, 1)], [[1, 2], [1]]),
        (2, [(1, 0, 0), (1, 0, 0), (0, 0, 1)], [[1, 1], [1]]),
        (4, [(1, 0, 0), (2, 0, 0), (0, 0, 1)], [[1, 2], [1]]),
    ]
    for q, sq, blocks in cases:
        F = GF(q)
        nb = count_NB(F, sq)
        prod = 1
        for w in blocks:
            prod *= count_OB(F, w)
        check(nb == prod, f"F_{q}, sq={sq}: |NB|={nb} = product of block |OB| = {prod}")


FORBIDDEN_TEXT = [r"\b" + "sor" + "ry" + r"\b", r"\b" + "ad" + "mit" + r"\b"]
FORBIDDEN_LEAN = FORBIDDEN_TEXT + ["native" + "_decide", r"^\s*" + "axi" + "om\\b", r"^\s*" + "imp" + "ort\\b",
                                   r"\b" + "unsa" + "fe\\b", "implemented" + "_by", r"@\[" + "ext" + "ern"]


def section5():
    print("[5] Forbidden-token audit")
    bad = []
    for path in ROOT.rglob("*"):
        if not path.is_file():
            continue
        parts = set(path.parts)
        if ".git" in parts or "__pycache__" in parts:
            continue
        if path.name == "verify_all.py":
            continue
        if path.suffix not in (".lean", ".py", ".md", ".tex", ".json", ".cff", ".txt"):
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        pats = FORBIDDEN_LEAN if path.suffix == ".lean" else FORBIDDEN_TEXT
        for pat in pats:
            for m in re.finditer(pat, text, flags=re.MULTILINE):
                bad.append(f"{path.relative_to(ROOT)}: {m.group(0).strip()}")
    check(not bad, "no forbidden tokens" + ("" if not bad else ": " + "; ".join(bad[:10])))


def find_lean():
    cands = [
        "/c/Users/sntnt/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe",
        r"C:\Users\sntnt\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe",
        "lean",
    ]
    for c in cands:
        try:
            r = subprocess.run([c, "--version"], capture_output=True, text=True, timeout=60)
            if r.returncode == 0:
                return c
        except (OSError, subprocess.SubprocessError):
            continue
    return None


def section6():
    print("[6] Lean 4 compile + axiom audit")
    lean = find_lean()
    if lean is None:
        check(False, "lean executable found")
        return
    r = subprocess.run([lean, "EvolutionNaturalBases.lean"], capture_output=True, text=True,
                       cwd=str(ROOT), timeout=1800, encoding="utf-8", errors="replace")
    out = (r.stdout + r.stderr).strip()
    check(r.returncode == 0, f"lean exit code {r.returncode}")
    check("error" not in out.lower() and "warning" not in out.lower(), "0 errors, 0 warnings")
    m = re.search(r"depends on axioms: \[([^\]]*)\]", out)
    axioms = set(x.strip() for x in m.group(1).split(",")) if m else None
    check(axioms is not None and axioms <= {"propext", "Classical.choice", "Quot.sound"},
          f"axioms of main_question14_resolution: {sorted(axioms) if axioms else None}")


def main():
    for sec in (section1, section2, section3, section4, section5, section6):
        sec()
    print()
    if FAILURES:
        print(f"{len(FAILURES)} CHECK(S) FAILED")
        sys.exit(1)
    print("ALL VERIFICATION CHECKS PASSED")


if __name__ == "__main__":
    main()
