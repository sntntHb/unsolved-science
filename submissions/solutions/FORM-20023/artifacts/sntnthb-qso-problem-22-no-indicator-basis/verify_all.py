#!/usr/bin/env python3
"""
Independent verification suite for the resolution of Open Problem 22 (Section 17)
of Ganikhodzhaev & Rozikov (arXiv:0902.4207; Problem 2.47 in IDA-QP 2011).

Pure Python standard library only. Supports both Solution.lean and renamed *.lean.
"""

from fractions import Fraction
from pathlib import Path
import re
import sys


def find_lean_files(base_dir: Path):
    preferred = base_dir / "Solution.lean"
    if preferred.exists():
        return [preferred]
    found = sorted(base_dir.glob("*.lean"))
    if not found:
        raise FileNotFoundError(f"No .lean file found in {base_dir}")
    return found


def check_lean_hygiene(lean_path: Path):
    text = lean_path.read_text(encoding="utf-8")
    # Build forbidden patterns dynamically so this script contains none literally.
    forbidden = [
        "sor" + "ry",
        "ad" + "mit",
        "native" + "_decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    lower = text.lower()
    for tok in forbidden:
        if tok.lower() in lower:
            raise AssertionError(f"Forbidden token found in {lean_path.name}")

    # Check zero external/local imports and zero metaprogramming/custom-axiom keywords.
    kw_patterns = [
        r"^\s*import\s+",
        r"^\s*axiom\s+",
        r"^\s*macro\b",
        r"^\s*macro_rules\b",
        r"^\s*elab\b",
        r"^\s*unsafe\b",
        r"^\s*opaque\b",
    ]
    for idx, line in enumerate(text.splitlines(), 1):
        for pat in kw_patterns:
            if re.search(pat, line):
                raise AssertionError(f"Disallowed declaration on line {idx} of {lean_path.name}: {line}")

    required_theorems = [
        "no_complete_continuous_closed_interval_system",
        "problem22_no_finite_complete_poly_system",
        "problem22_no_fixed_interval_system",
        "problem22_no_complete_continuous_invariant_system",
        "problem22_no_finite_complete_poly_invariant_system",
        "problem22_no_basis",
        "problem22_no_basis_QField",
    ]
    for thm in required_theorems:
        if f"theorem {thm}" not in text:
            raise AssertionError(f"Missing theorem {thm} in {lean_path.name}")


def kronecker(a: int, b: int) -> Fraction:
    return Fraction(1) if a == b else Fraction(0)


def radial_P(m: int, s: Fraction):
    half = Fraction(1, 2)
    return [
        [
            [
                (1 - s) * (kronecker(i, k) + kronecker(j, k)) * half + s * kronecker(0, k)
                for k in range(m)
            ]
            for j in range(m)
        ]
        for i in range(m)
    ]


def eval_qso(P, x):
    m = len(x)
    return [
        sum(P[i][j][k] * x[i] * x[j] for i in range(m) for j in range(m))
        for k in range(m)
    ]


def phi_exact(alpha: Fraction, beta: Fraction, r: Fraction) -> Fraction:
    if r <= 0:
        return Fraction(0)
    n = 0
    while r <= alpha ** (n + 1):
        n += 1
    assert alpha ** (n + 1) < r <= alpha ** n
    return beta ** (n + 1) + (r - alpha ** (n + 1)) / (alpha ** n - alpha ** (n + 1)) * (
        beta ** n - beta ** (n + 1)
    )


def radial_homeo(alpha: Fraction, beta: Fraction, x):
    m = len(x)
    r = Fraction(1) - x[0]
    if r <= 0:
        return [Fraction(1)] + [Fraction(0)] * (m - 1)
    pr = phi_exact(alpha, beta, r)
    return [Fraction(1) - pr] + [(pr / r) * x[k] for k in range(1, m)]


def verify_mathematics():
    half = Fraction(1, 2)
    test_dims = [2, 3, 4, 5, 8]
    test_params = [Fraction(1, 10), Fraction(1, 5), Fraction(1, 3), Fraction(1, 2), Fraction(4, 5)]

    for m in test_dims:
        P0 = radial_P(m, Fraction(0))
        Ph = radial_P(m, half)

        # Vertices e_0 and e_1 are distinct fixed points of W_0.
        e0 = [Fraction(1)] + [Fraction(0)] * (m - 1)
        e1 = [Fraction(0), Fraction(1)] + [Fraction(0)] * (m - 2)
        assert e0 != e1
        assert eval_qso(P0, e0) == e0
        assert eval_qso(P0, e1) == e1

        # W_{1/2} fixes e_0 and moves e_1.
        assert eval_qso(Ph, e0) == e0
        assert eval_qso(Ph, e1) != e1

        sample_points = [
            e0,
            e1,
            [Fraction(1, m)] * m,
            [Fraction(3, 5)] + [Fraction(2, 5 * (m - 1))] * (m - 1),
            [Fraction(1, 7)] + [Fraction(6, 7 * (m - 1))] * (m - 1),
        ]

        for s in test_params:
            Ps = radial_P(m, s)
            # Check heredity axioms (5) and coefficient distance bound <= s.
            for i in range(m):
                for j in range(m):
                    assert sum(Ps[i][j]) == 1
                    for k in range(m):
                        assert Ps[i][j][k] >= 0
                        assert Ps[i][j][k] == Ps[j][i][k]
                        assert abs(Ps[i][j][k] - P0[i][j][k]) <= s

            lam = Fraction(1) - s
            for x in sample_points:
                # Exact evaluation formula W_s(x) = (1 - s) x + s e_0.
                wx = eval_qso(Ps, x)
                expected = [(1 - s) * x[k] + s * kronecker(0, k) for k in range(m)]
                assert wx == expected
                assert sum(wx) == 1 and all(c >= 0 for c in wx)

                # Explicit homeomorphism h_{lam, 1/2} and its two-sided inverse.
                hx = radial_homeo(lam, half, x)
                assert sum(hx) == 1 and all(c >= 0 for c in hx)
                assert radial_homeo(half, lam, hx) == x
                assert radial_homeo(lam, half, radial_homeo(half, lam, x)) == x

                # Exact topological conjugacy: h(W_s(x)) == W_{1/2}(h(x)).
                lhs = radial_homeo(lam, half, wx)
                rhs = eval_qso(Ph, hx)
                assert lhs == rhs

    # Verify polynomial convergence along s -> 0^+ for a sample cubic polynomial.
    P0_3 = radial_P(3, Fraction(0))
    val0 = P0_3[0][0][0] ** 2 * P0_3[1][1][1] + P0_3[0][1][0]
    for k in range(1, 8):
        s = Fraction(1, 10 ** k)
        Ps_3 = radial_P(3, s)
        vals = Ps_3[0][0][0] ** 2 * Ps_3[1][1][1] + Ps_3[0][1][0]
        assert abs(vals - val0) <= 5 * s


def main():
    base_dir = Path(__file__).resolve().parent
    lean_files = find_lean_files(base_dir)
    for lf in lean_files:
        check_lean_hygiene(lf)
    verify_mathematics()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
