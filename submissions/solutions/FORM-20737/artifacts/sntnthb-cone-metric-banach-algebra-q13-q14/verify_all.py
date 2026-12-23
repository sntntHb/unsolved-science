#!/usr/bin/env python3
"""Independent verification script for the formal resolution of Sastry-Naidu-Bakeshie
Questions 1.3 and 1.4 and refutation of Theorem 2.5 in Ahmed-Mitrovic-Salunke (2017).

Portable, Python standard-library only.
"""

from fractions import Fraction
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys


def verify_counterexamples() -> None:
    """Exact rational verification of both counterexamples in R^2 with cone [0, inf)^2."""
    zero = (Fraction(0), Fraction(0))
    one = (Fraction(1), Fraction(1))

    def add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def sub(a, b):
        return (a[0] - b[0], a[1] - b[1])

    def mul(a, b):
        return (a[0] * b[0], a[1] * b[1])

    def smul(c, a):
        return (c * a[0], c * a[1])

    def in_cone(a):
        return a[0] >= 0 and a[1] >= 0

    def cone_le(a, b):
        return in_cone(sub(b, a))

    def cone_lt(a, b):
        return cone_le(a, b) and a != b

    pts = [False, True]

    def dist(x, y):
        return zero if x == y else (Fraction(1), Fraction(0))

    def T(x):
        return not x

    # Verify cone metric axioms on X = {False, True}
    for x in pts:
        for y in pts:
            assert cone_le(zero, dist(x, y))
            assert (dist(x, y) == zero) == (x == y)
            assert dist(x, y) == dist(y, x)
            for z in pts:
                assert cone_le(dist(x, y), add(dist(x, z), dist(z, y)))

    # No fixed points for T
    assert all(T(x) != x for x in pts)

    # Counterexample 1: Question 1.3 (theta < k < e branch)
    k1 = (Fraction(1), Fraction(0))
    assert in_cone(k1)
    assert cone_lt(zero, k1)
    assert cone_lt(k1, one)
    for x in pts:
        for y in pts:
            assert cone_le(dist(T(x), T(y)), mul(k1, dist(x, y)))

    # Counterexample 2: Question 1.4 (theta < k < (1/2)e branch) and Theorem 2.5
    k2 = (Fraction(1, 2), Fraction(1, 4))
    k2_inv = (Fraction(2), Fraction(4))
    emk2 = sub(one, k2)
    emk2_inv = (Fraction(2), Fraction(4, 3))
    half_e = smul(Fraction(1, 2), one)

    assert in_cone(k2)
    assert in_cone(k2_inv) and mul(k2, k2_inv) == one and mul(k2_inv, k2) == one
    assert in_cone(emk2_inv) and mul(emk2, emk2_inv) == one and mul(emk2_inv, emk2) == one
    assert cone_lt(zero, k2)
    assert cone_lt(k2, half_e)
    for x in pts:
        for y in pts:
            rhs = mul(k2, add(dist(T(x), x), dist(T(y), y)))
            assert cone_le(dist(T(x), T(y)), rhs)

    # Diagnose the exact failure in Ahmed-Mitrovic-Salunke (2017) p. 266:
    # h = k (e - k)^{-1} = (1, 1/3), so e - h = (0, 2/3) is non-invertible.
    h = mul(k2, emk2_inv)
    assert h == (Fraction(1), Fraction(1, 3))
    emh = sub(one, h)
    assert emh == (Fraction(0), Fraction(2, 3))
    assert emh[0] == 0

    print("[OK] Exact rational verification of Counterexamples 1 and 2 passed.")


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    home = Path.home()
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        if cand.is_file():
            return str(cand)
    raise FileNotFoundError("Could not locate Lean 4.36.0 executable.")


def verify_lean_file(root: Path) -> None:
    sol = root / "Solution.lean"
    tc = root / "lean-toolchain"
    assert sol.is_file(), "Missing Solution.lean"
    assert tc.is_file(), "Missing lean-toolchain"
    assert tc.read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0"

    text = sol.read_text(encoding="utf-8")
    # Ensure zero external or local import lines
    for i, line in enumerate(text.splitlines(), 1):
        if re.match(r"^\s*import\b", line):
            raise AssertionError(f"Unexpected import statement at line {i}: {line}")

    lean_bin = find_lean_executable()
    proc = subprocess.run(
        [lean_bin, sol.name],
        cwd=str(root),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"Lean compilation failed with code {proc.returncode}")

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "ConeMetricBanachAlgebra.Real.cauchy_complete",
        "ConeMetricBanachAlgebra.question_1_3_prec_disproof",
        "ConeMetricBanachAlgebra.question_1_3_ll_proof",
        "ConeMetricBanachAlgebra.question_1_4_prec_and_theorem_2_5_disproof",
        "ConeMetricBanachAlgebra.question_1_4_ll_proof",
    ]
    out = proc.stdout
    for thm in expected_theorems:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out, re.S)
        assert m is not None, f"Missing axiom report for {thm}"
        axioms = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
        assert axioms.issubset(allowed), f"Disallowed axioms for {thm}: {axioms - allowed}"

    line_count = len(text.splitlines())
    print(f"[OK] Lean 4.36.0 verified Solution.lean ({line_count} lines) with standard axioms only.")


def main() -> None:
    root = Path(__file__).resolve().parent
    verify_counterexamples()
    verify_lean_file(root)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
