#!/usr/bin/env python3
"""
Standalone stdlib-only verification script for the formal resolution of
Open Question 3 from D. Gerth and B. Hofmann (2022), arXiv:2206.04127.
"""

from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


BANNED_TOKENS = [
    "sor" + "ry",
    "ad" + "mit",
    "native_" + "decide",
    "implemented" + "_by",
    "sor" + "ryAx",
    "#ev" + "al",
    "C:" + "\\",
]

BANNED_LEAN_KEYWORDS = [
    r"\bmacro\b",
    r"\bmacro_rules\b",
    r"\belab\b",
    r"\bunsafe\b",
    r"\bopaque\b",
    r"\baxiom\b",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_file(base_dir: Path) -> Path:
    preferred = base_dir / "Solution.lean"
    if preferred.is_file():
        return preferred
    candidates = sorted(base_dir.glob("*.lean"))
    if not candidates:
        raise FileNotFoundError(f"No .lean file found in {base_dir}")
    return candidates[0]


def find_lean_binary() -> str | None:
    home = Path.home()
    elan_dir = home / ".elan" / "toolchains"
    exe_name = "lean.exe" if os.name == "nt" else "lean"
    if elan_dir.is_dir():
        preferred = elan_dir / "leanprover--lean4---v4.36.0" / "bin" / exe_name
        if preferred.is_file():
            return str(preferred)
        for child in sorted(elan_dir.iterdir(), reverse=True):
            cand = child / "bin" / exe_name
            if cand.is_file():
                return str(cand)
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    return None


def verify_exact_rational_construction() -> None:
    """Independently verify all exact rational identities for the disjoint-tent kernel."""
    def a_pt(n: int) -> Fraction:
        return Fraction(1, 4 ** (n + 1))

    def b_pt(n: int) -> Fraction:
        return Fraction(1, 4 ** n)

    def len_i(n: int) -> Fraction:
        return Fraction(3, 4 ** (n + 1))

    def mid_pt(n: int) -> Fraction:
        return (a_pt(n) + b_pt(n)) / 2

    def peak_u(n: int) -> Fraction:
        return Fraction(2 ** (n + 1))

    def sigma_tent(n: int) -> Fraction:
        return a_pt(n)

    def tent_u(n: int, t: Fraction) -> Fraction:
        if t < a_pt(n) or t > b_pt(n):
            return Fraction(0)
        return peak_u(n) * (1 - Fraction(2) * abs(t - mid_pt(n)) / len_i(n))

    def tent_kernel(s: Fraction, t: Fraction) -> Fraction:
        for n in range(30):
            if a_pt(n) < s < b_pt(n):
                return (sigma_tent(n) ** 2) * tent_u(n, s) * tent_u(n, t)
        return Fraction(0)

    # 1. Interval partition, exact L^2 norm = 1, endpoint vanishing
    for n in range(20):
        assert b_pt(n) - a_pt(n) == len_i(n)
        assert tent_u(n, a_pt(n)) == 0
        assert tent_u(n, b_pt(n)) == 0
        assert tent_u(n, mid_pt(n)) == peak_u(n)
        l2_norm_sq = (peak_u(n) ** 2) * len_i(n) / 3
        assert l2_norm_sq == Fraction(1), f"L^2 norm^2 != 1 at n={n}"

    # 2. Pointwise disjointness (orthogonality)
    sample_pts = [mid_pt(n) for n in range(10)] + [a_pt(n) for n in range(10)]
    for i in range(10):
        for j in range(10):
            if i != j:
                for t in sample_pts:
                    assert tent_u(i, t) * tent_u(j, t) == 0

    # 3. Symmetry, non-negativity, and decay near s = 0
    for s in sample_pts:
        for t in sample_pts:
            assert tent_kernel(s, t) == tent_kernel(t, s)
            assert tent_kernel(s, t) >= 0

    for n in range(15):
        assert tent_kernel(mid_pt(n), mid_pt(n)) == a_pt(n)

    # 4. Left vs right partial difference quotients at (5/8, 5/8)
    m0 = mid_pt(0)
    assert m0 == Fraction(5, 8)
    for k in range(1, 15):
        h = Fraction(1, 8 * k)
        dq_pos = (tent_kernel(m0 + h, m0) - tent_kernel(m0, m0)) / h
        dq_neg = (tent_kernel(m0 - h, m0) - tent_kernel(m0, m0)) / (-h)
        assert dq_pos == Fraction(-2, 3)
        assert dq_neg == Fraction(2, 3)

    # 5. Hilbert-Schmidt partial sums and Eckart-Young-Schmidt two-sided sandwich
    hs_sq = Fraction(1, 15)
    running = Fraction(0)
    for n in range(15):
        running += sigma_tent(n) ** 2
        assert running == hs_sq * (1 - Fraction(1, 16 ** (n + 1)))
        assert running < hs_sq
        e_n_sq = Fraction(1, 255 * (256 ** (n + 1)))
        assert sigma_tent(n + 1) ** 4 <= e_n_sq <= hs_sq * (sigma_tent(n) ** 2)

    # 6. Unitary sign-flip jump check at (5/8, 5/8)
    k00 = tent_kernel(m0, m0)
    assert k00 == Fraction(1, 4)
    for k in range(1, 10):
        h = Fraction(1, 16 * k)
        # signFlip(m0, m0 - h) = +1, signFlip(m0, m0) = -1
        flipped_left = Fraction(1) * Fraction(-1) * tent_kernel(m0 - h, m0)
        flipped_center = Fraction(-1) * Fraction(-1) * tent_kernel(m0, m0)
        assert abs(flipped_left - flipped_center) > k00

    print("[OK] Exact rational verification passed.")


def verify_lean_source(lean_path: Path) -> None:
    text = lean_path.read_text(encoding="utf-8")

    # Zero external imports
    for idx, line in enumerate(text.splitlines(), start=1):
        stripped = line.strip()
        if stripped.startswith("import "):
            raise AssertionError(f"External import found at line {idx}: {stripped}")

    # Zero banned tokens
    for tok in BANNED_TOKENS:
        if tok in text:
            raise AssertionError(f"Banned token detected in {lean_path.name}")

    # Zero banned Lean metaprogramming / escape keywords in non-comment code
    code_lines = []
    in_block = False
    for line in text.splitlines():
        s = line
        if "/-" in s:
            in_block = True
        if not in_block:
            code_part = s.split("--", 1)[0]
            code_lines.append(code_part)
        if "-/" in s:
            in_block = False
    code_text = "\n".join(code_lines)
    for pat in BANNED_LEAN_KEYWORDS:
        if re.search(pat, code_text):
            raise AssertionError(f"Banned Lean keyword matching {pat} found in {lean_path.name}")

    print(f"[OK] Static hygiene checks passed on {lean_path.name}.")


def verify_lean_compilation(lean_path: Path) -> None:
    lean_bin = find_lean_binary()
    if lean_bin is None:
        raise RuntimeError("Could not locate Lean 4 binary on PATH or in ~/.elan/toolchains")

    proc = subprocess.run(
        [lean_bin, str(lean_path)],
        cwd=str(lean_path.parent),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")

    out = proc.stdout + "\n" + proc.stderr
    axiom_lines = [ln.strip() for ln in out.splitlines() if "depends on axioms:" in ln]
    if len(axiom_lines) < 4:
        raise AssertionError(f"Expected at least 4 #print axioms lines, got {len(axiom_lines)}")

    for ln in axiom_lines:
        m = re.search(r"\[(.*)\]", ln)
        if not m:
            raise AssertionError(f"Could not parse axioms line: {ln}")
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        disallowed = axioms - ALLOWED_AXIOMS
        if disallowed:
            raise AssertionError(f"Disallowed axioms {disallowed} in: {ln}")
        print(f"[OK] {ln}")

    print("[OK] Lean 4 verification passed (LEAN_RC=0).")


def main() -> None:
    base_dir = Path(__file__).resolve().parent
    lean_path = find_lean_file(base_dir)
    verify_exact_rational_construction()
    verify_lean_source(lean_path)
    verify_lean_compilation(lean_path)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
