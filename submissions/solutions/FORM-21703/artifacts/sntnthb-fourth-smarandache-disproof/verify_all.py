#!/usr/bin/env python3
"""
Standalone verification script for FORM-21703 (Part 1):
Complete Resolution of Fourth Smarandache's Conjecture and Its Subquestions
(arXiv:1605.01722v5, Section 11, Eq. (11.1) and Subquestions (a), (b)).

Uses Python standard library only.
"""

import math
import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN_FILE = HERE / "Solution.lean"


def primes_up_to(limit: int) -> list[int]:
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]


def check_hygiene() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "so" + "rry" + "Ax",
        "#ev" + "al",
        "mac" + "ro",
        "el" + "ab",
        "un" + "safe",
        "opa" + "que",
        "C:" + "\\",
        "C:" + "/",
    ]
    for tok in banned:
        if tok in text:
            raise AssertionError(f"Banned token found in Solution.lean: {tok!r}")

    for lineno, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("import "):
            raise AssertionError(f"External import found at line {lineno}: {line}")
        if stripped.startswith("axiom "):
            raise AssertionError(f"Custom axiom found at line {lineno}: {line}")

    print("[PASS] Hygiene audit: zero banned tokens, zero imports, zero custom axioms.")


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_EXE")
    if env_lean and Path(env_lean).exists():
        return env_lean
    home = Path.home()
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        if cand.exists():
            return str(cand)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def check_lean() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"Lean exited with code {proc.returncode}")

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "Form21703.chebyshev_nthPrime_bound",
        "Form21703.nthPrime_poly_bound",
        "Form21703.RealPowerModel.fourth_smarandache_lower_bound",
        "Form21703.RealPowerModel.fourth_smarandache_disproved",
        "Form21703.RealPowerModel.fourth_smarandache_part_b_disproved",
        "Form21703.RealPowerModel.fourth_smarandache_nonpositive_trivial",
    ]
    out = proc.stdout
    for thm in expected_theorems:
        assert f"'{thm}' depends on axioms:" in out, f"Missing axiom report for {thm}"
    # Parse every axiom list from output
    normalized = " ".join(out.split())
    parts = normalized.split("depends on axioms: [")
    for part in parts[1:]:
        ax_str = part.split("]", 1)[0]
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        assert axs.issubset(allowed), f"Disallowed axioms detected: {axs - allowed}"

    print("[PASS] Lean 4 kernel check: exit code 0, all 6 main theorems verified with standard axioms only.")


def check_mathematics() -> None:
    ps = primes_up_to(50000)

    # 1. Verify Chebyshev-Erdos bound 2^(p_n - 1) <= p_n^n for n = 1..500
    for n in range(1, 501):
        pn = ps[n - 1]
        assert (1 << (pn - 1)) <= pn ** n, f"Chebyshev bound failed at n={n}"

    # 2. Verify central binomial prime-power bound p^{v_p(C(2m, m))} <= 2m for m = 1..80
    for m in range(1, 81):
        c = math.comb(2 * m, m)
        assert (4 ** m) <= (2 * m + 1) * c
        for p in primes_up_to(2 * m):
            pe = 1
            while c % (pe * p) == 0:
                pe *= p
            assert pe <= 2 * m

    # 3. Verify polynomial bound p_{n+1}^k <= C(k) * (n+1)^{k+1} for k = 2..5, n = 1..500
    for k in range(2, 6):
        ck = (2 ** (2 * k + 2)) * math.factorial(k + 1) + (2 * (k + 1)) ** k
        for n in range(1, 501):
            pn1 = ps[n]
            assert (pn1 ** k) <= ck * ((n + 1) ** (k + 1))

    # 4. Verify Fourth Smarandache inequality behavior for representative a > 0 and a <= 0
    for a in [0.8, 0.567148, 0.5]:
        for n in range(2, 2000):
            lhs = (ps[n] ** a) - (ps[n - 1] ** a)
            assert lhs >= 1.0 / n, f"Unexpectedly small gap at a={a}, n={n}"

    for a in [0.0, -0.5, -1.0]:
        for n in range(1, 500):
            lhs = (ps[n] ** a) - (ps[n - 1] ** a)
            assert lhs < 1.0 / n

    print("[PASS] Independent Python arithmetic verification: all bounds and regimes confirmed.")


def main() -> int:
    check_hygiene()
    check_lean()
    check_mathematics()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
