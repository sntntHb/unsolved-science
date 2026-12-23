#!/usr/bin/env python3
"""
Standalone verification suite for the formal negative resolution of Open Question 13
(Pauly 2020, arXiv:2008.11168; Kihara, Marcone & Pauly 2020, arXiv:1812.01549):

    Does wList_{2^N, <= omega} * wList_{2^N, <= omega} ==_W UC_{N^N} hold?

Performs:
  1. Static hygiene and banned-token audit of Solution.lean and lean-toolchain.
  2. Independent Python verification of core encodings, pruning, and 3-fold limit
     reductions used in the proof.
  3. Full Lean 4 compilation and axiom audit of Solution.lean.
"""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "Solution.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREMS = [
    "WeihrauchQ13.single_valued_wList_star_wList_to_lim_star_wList",
    "WeihrauchQ13.single_valued_lim_star_wList_to_lim_star_lim",
    "WeihrauchQ13.single_valued_wList_star_wList_to_lim_star_lim",
    "WeihrauchQ13.not_UCBaire_red_lim_star_lim",
    "WeihrauchQ13.main_open_question_13_negative",
]


def check_hygiene() -> None:
    print("[1/3] Running static hygiene & banned-token audit...")
    assert LEAN_FILE.exists(), f"Missing {LEAN_FILE}"
    assert TOOLCHAIN_FILE.exists(), f"Missing {TOOLCHAIN_FILE}"

    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    assert tc == EXPECTED_TOOLCHAIN, f"Unexpected toolchain: {tc!r}"

    src = LEAN_FILE.read_text(encoding="utf-8")

    # Zero imports (pure Init-only standalone file)
    for idx, line in enumerate(src.splitlines(), 1):
        stripped = line.strip()
        assert not stripped.startswith("import "), f"Forbidden import on line {idx}: {line}"

    # Banned tokens (assembled dynamically so this script itself stays spotless)
    banned_substrings = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
        "C:" + "/",
    ]
    for tok in banned_substrings:
        assert tok not in src, f"Banned token found in Solution.lean: {tok!r}"

    banned_keywords = [
        r"\bmac" + r"ro\b",
        r"\bmacro_" + r"rules\b",
        r"\bel" + r"ab\b",
        r"\buns" + r"afe\b",
        r"\bopa" + r"que\b",
        r"\bax" + r"iom\b",
    ]
    for pat in banned_keywords:
        m = re.search(pat, src)
        assert m is None, f"Banned keyword pattern matched in Solution.lean: {m.group(0)!r}"

    lines = src.splitlines()
    print(f"    OK: {len(lines)} lines, zero imports, zero banned tokens.")


def tri(s: int) -> int:
    return s * (s + 1) // 2


def pair(a: int, b: int) -> int:
    return tri(a + b) + b


def unpair(n: int) -> tuple[int, int]:
    a, b = 0, 0
    for _ in range(n):
        if a == 0:
            a, b = b + 1, 0
        else:
            a, b = a - 1, b + 1
    return (a, b)


def encode_bin_str(w: list[bool]) -> int:
    if not w:
        return 0
    return 2 * encode_bin_str(w[1:]) + (2 if w[0] else 1)


def decode_bin_str(n: int) -> list[bool]:
    res = []
    while n > 0:
        k = n - 1
        res.append((k % 2) == 1)
        n = k // 2
    return res


def encode_nat_str(w: list[int]) -> int:
    if not w:
        return 0
    return pair(w[0], encode_nat_str(w[1:])) + 1


def decode_nat_str(n: int) -> list[int]:
    res = []
    while n > 0:
        x, r = unpair(n - 1)
        res.append(x)
        n = r
    return res


def alpha_of(gamma, k: int, t: int, s: int) -> int:
    for j in range(k + 1):
        for t_prime in range(t, s + 1):
            if gamma(pair(j, t_prime)) != 0:
                return 1
    return 0


def check_math_constructions() -> None:
    print("[2/3] Independently testing encodings, pruning, and 3-fold limit constructions...")

    # 1. Cantor pairing bijection and monotonicity bounds
    for n in range(300):
        a, b = unpair(n)
        assert pair(a, b) == n
        assert a <= n and b <= n
    for a in range(25):
        for b in range(25):
            assert unpair(pair(a, b)) == (a, b)

    # 2. Bijective List Bool encoding and power bound
    for n in range(256):
        w = decode_bin_str(n)
        assert encode_bin_str(w) == n
        assert n + 1 < (1 << (len(w) + 1))

    # 3. Bijective List Nat encoding
    for n in range(200):
        w = decode_nat_str(n)
        assert encode_nat_str(w) == n

    # 4. 3-fold monotone limit alphaOf on inQ vs not-inQ examples
    # Example A: gamma in inQ (row j has 1 only at t = j)
    def gamma_in_q(idx: int) -> int:
        j, t = unpair(idx)
        return 1 if t == j else 0

    for k in range(5):
        for t in range(8):
            vals = [alpha_of(gamma_in_q, k, t, s) for s in range(12)]
            # Monotone increasing in s
            assert vals == sorted(vals)
            c_kt = vals[-1]
            assert c_kt == (1 if t <= k else 0)
        # b(k) = lim_t c(k, t) = 0 for all k, so a = lim_k b(k) = 0 (inQ!)
        assert alpha_of(gamma_in_q, k, k + 1, 20) == 0

    # Example B: gamma not in inQ (row 2 has infinitely many 1s, at all even t)
    def gamma_not_in_q(idx: int) -> int:
        j, t = unpair(idx)
        return 1 if (j == 2 and t % 2 == 0) else 0

    for k in range(5):
        # For k < 2, b(k) = 0; for k >= 2, b(k) = 1; so a = lim_k b(k) = 1 (not inQ!)
        expected_b = 1 if k >= 2 else 0
        for t in range(5):
            c_kt = alpha_of(gamma_not_in_q, k, t, t + 4)
            assert c_kt == expected_b

    print("    OK: Pairing, string encodings, and 3-fold limit reductions verified.")


def find_lean_executable() -> str:
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.exists():
            return str(cand)
    lean_on_path = shutil.which("lean")
    if lean_on_path:
        return lean_on_path
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def check_lean() -> None:
    print("[3/3] Compiling Solution.lean with Lean 4 and auditing axioms...")
    lean_bin = find_lean_executable()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print("STDOUT:\n", proc.stdout)
        print("STDERR:\n", proc.stderr)
        sys.exit(f"Lean compilation failed with exit code {proc.returncode}")

    output = proc.stdout + "\n" + proc.stderr
    for thm in EXPECTED_THEOREMS:
        pat = re.compile(
            r"'" + re.escape(thm) + r"'\s+depends on axioms:\s+\[([^\]]*)\]",
            re.MULTILINE,
        )
        m = pat.search(output)
        assert m is not None, f"Missing axiom report for {thm}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        assert axioms <= ALLOWED_AXIOMS, f"Disallowed axioms for {thm}: {axioms}"
        print(f"    OK: {thm} -> {sorted(axioms)}")


def main() -> None:
    check_hygiene()
    check_math_constructions()
    check_lean()
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
