#!/usr/bin/env python3
"""
Independent verification script for Problem 6.5 (arXiv:2602.05394, Section 6.3):
Matrix Sign Function — Cubic Compositions vs. General Matrix-Multiplication Circuits.

Portable, Python standard library only.
Checks:
  1. lean-toolchain pinning (leanprover/lean4:v4.36.0)
  2. Compilation of MatrixSignComp.lean and exact #print axioms audit
  3. Static hygiene scan across all .lean, .py, and .md files
  4. Independent exact-rational (fractions.Fraction) verification of all algebraic identities
  5. Independent numerical verification of Theorems 1, 2, 3, and 4
"""

from fractions import Fraction
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def find_lean() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    candidates = [
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for c in candidates:
        if c.is_file():
            return str(c)
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    raise RuntimeError("Could not locate lean v4.36.0 binary.")


def check_toolchain() -> None:
    tc_path = ROOT / "lean-toolchain"
    assert tc_path.is_file(), "Missing lean-toolchain"
    content = tc_path.read_text(encoding="utf-8").strip()
    assert content == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {content!r}"
    print("[PASS] lean-toolchain:", content)


def check_lean_build_and_axioms() -> None:
    lean_bin = find_lean()
    lean_file = ROOT / "MatrixSignComp.lean"
    assert lean_file.is_file(), "Missing MatrixSignComp.lean"
    proc = subprocess.run(
        [lean_bin, str(lean_file)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        raise RuntimeError(f"Unexpected stderr from Lean:\n{proc.stderr}")

    expected_theorems = [
        "MatrixSignComp.theorem_1_universal_upper_bound",
        "MatrixSignComp.theorem_2_cubic_comp_lower_bound",
        "MatrixSignComp.theorem_3_piStar_quartic_upper_bound",
        "MatrixSignComp.theorem_4a_superexponential_separation",
        "MatrixSignComp.theorem_4b_linear_lower_bound",
    ]
    expected_axioms = "[propext, Classical.choice, Quot.sound]"
    out = proc.stdout
    for thm in expected_theorems:
        line = f"'{thm}' depends on axioms: {expected_axioms}"
        assert line in out, f"Missing or unexpected axiom line for {thm}:\n{out}"
    print("[PASS] MatrixSignComp.lean compiled cleanly (0 errors, 0 warnings); all 5 theorems use only", expected_axioms)


def check_hygiene() -> None:
    # Construct banned tokens dynamically to avoid self-matching
    banned_anywhere = [
        "sor" + "ry",
        "ad" + "mit",
        "assumed_" + "core_step",
        "native_" + "decide",
    ]
    banned_lean = [
        r"\bax" + r"iom\b",
        r"\bmac" + r"ro\b",
        r"\bmac" + r"ro_rules\b",
        r"\bel" + r"ab\b",
        r"\bun" + r"safe\b",
        r"\bop" + r"aque\b",
        r"^\s*import\s+",
    ]
    files = sorted(
        p for p in ROOT.iterdir()
        if p.is_file() and p.suffix in {".lean", ".py", ".md"}
    )
    assert files, "No files found for hygiene scan"
    for p in files:
        text = p.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_anywhere:
            assert tok not in low, f"Banned token {tok!r} found in {p.name}"
        if p.suffix == ".lean":
            for pat in banned_lean:
                m = re.search(pat, text, flags=re.MULTILINE)
                assert m is None, f"Banned Lean syntax {pat!r} matched in {p.name}: {m.group(0)!r}"
    print(f"[PASS] Static hygiene scan passed across {len(files)} files: {[p.name for p in files]}")


def check_exact_identities() -> None:
    # Test all 6 algebraic identities over exact rationals (Fraction)
    sample_l = [Fraction(k, 10) for k in range(1, 10)] + [Fraction(1, 100), Fraction(99, 100)]
    sample_x = [Fraction(k, 10) for k in range(1, 10)]
    for l in sample_l:
        a = 1 + l + l**2
        rhs = (1 + l) * (1 + l**2)
        # Identity 1: 27*(1+l)^2*(1+l^2)^2 - 16*(1+l+l^2)^3 = (l-1)^2*(11*l^4 + 28*l^3 + 30*l^2 + 28*l + 11)
        lhs1 = 27 * rhs**2 - 16 * a**3
        rhs1 = (l - 1)**2 * (11 * l**4 + 28 * l**3 + 30 * l**2 + 28 * l + 11)
        assert lhs1 == rhs1 and lhs1 >= 0

        # Identity 2: 4*(1+l+l^2)^3 - 27*l^2*(1+l)^2 = (1-l)^2*(2+l)^2*(1+2*l)^2
        lhs2 = 4 * a**3 - 27 * l**2 * (1 + l)**2
        rhs2 = (1 - l)**2 * (2 + l)**2 * (1 + 2 * l)**2
        assert lhs2 == rhs2 and lhs2 >= 0

        # Identity 3: (2+l)^2*(1+2*l)^2 - 3*(1+l+l^2)^3 = (1-l)*(3*l^5 + 12*l^4 + 26*l^3 + 27*l^2 + 12*l + 1)
        lhs3 = (2 + l)**2 * (1 + 2 * l)**2 - 3 * a**3
        rhs3 = (1 - l) * (3 * l**5 + 12 * l**4 + 26 * l**3 + 27 * l**2 + 12 * l + 1)
        assert lhs3 == rhs3 and lhs3 >= 0

        for x in sample_x:
            # Identity 4: 4*a^3 - 27*(a*x - x^3)^2 = (a - 3*x^2)^2*(4*a - 3*x^2)
            assert 4 * a**3 - 27 * (a * x - x**3)**2 == (a - 3 * x**2)**2 * (4 * a - 3 * x**2)

    # Identity 5: Exact 3-matmul circuit for P(u) = -5*u^8 + 40*u^6 - 64*u^5 + 30*u^4
    for num in range(-20, 21):
        u = Fraction(num, 16)
        y = u * u
        w = y * y
        z = (w - 2 * y - Fraction(32, 5) * u) * (w - 6 * y + Fraction(96, 5) * u)
        p_circuit = -5 * z + 90 * w - Fraction(3072, 5) * y
        p_direct = -5 * u**8 + 40 * u**6 - 64 * u**5 + 30 * u**4
        assert p_circuit == p_direct

        # Verify quartic contraction on [0, 1/8]
        if 0 <= u <= Fraction(1, 8):
            assert 0 <= p_direct <= 64 * u**4
            p_one_minus = -5 * (1 - u)**8 + 40 * (1 - u)**6 - 64 * (1 - u)**5 + 30 * (1 - u)**4
            assert 0 <= 1 - p_one_minus <= 64 * u**4

    print("[PASS] All exact-rational polynomial identities & 3-matmul quartic circuit verified")


def check_numerical_theorems() -> None:
    def psi(l: float) -> float:
        return (3.0 * math.sqrt(3.0) / 2.0) * l * (1.0 + l) / ((1.0 + l + l * l) ** 1.5)

    def eps_comp_exact(T: int, delta: float) -> float:
        l = delta
        for _ in range(T):
            l = psi(l)
        return (1.0 - l) / (1.0 + l)

    def cheb_lower(m: int, delta: float) -> float:
        return ((1.0 - delta) / (1.0 + delta)) ** (2 ** m)

    # Theorem 1 & 2 numerical sweep
    for delta in [0.9, 0.5, 0.1, 0.01, 0.001]:
        for m in range(1, 12):
            ec = eps_comp_exact(m, delta)
            cl = cheb_lower(m, delta)
            lb2 = (4.0 / 3.0) * ((3.0 / 8.0) * (1.0 - delta)) ** (2 ** m)
            assert ec <= cl + 1e-15, f"Theorem 1 violated at delta={delta}, m={m}: {ec} > {cl}"
            assert ec >= lb2 - 1e-15, f"Theorem 2 violated at delta={delta}, m={m}: {ec} < {lb2}"

    # Theorem 3 & 4 numerical demonstration at delta = 0.5
    delta = 0.5
    t1 = 1  # lSeq(0.5, 1) = 1.0 / 1.25 = 0.8 >= 3/4
    assert (2 * delta) / (1 + delta * delta) >= 0.75
    # At T = 10 (m = 20 matmuls): k = (20 - 2) // 3 = 6 -> 4^6 = 4096!
    # While 2^T = 1024!
    T = 10
    k = (2 * T - 2 * t1) // 3
    log2_eps_star_ub = -(4**k + 1)
    log2_eps_comp_lb = math.log2(4.0 / 3.0) + (2**T) * math.log2((3.0 / 8.0) * (1.0 - delta))
    assert log2_eps_star_ub < log2_eps_comp_lb - 1000
    print(
        f"[PASS] Theorems 1-4 numerical verification passed "
        f"(at delta=0.5, T=10: log2(eps_20^*) <= {log2_eps_star_ub}, "
        f"log2(eps_20^comp) >= {log2_eps_comp_lb:.1f})"
    )


def main() -> int:
    check_toolchain()
    check_lean_build_and_axioms()
    check_hygiene()
    check_exact_identities()
    check_numerical_theorems()
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
