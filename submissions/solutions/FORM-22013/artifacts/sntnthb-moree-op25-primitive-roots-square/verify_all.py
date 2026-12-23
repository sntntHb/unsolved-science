#!/usr/bin/env python3
"""
Independent computational and formal verification for:
  Pieter Moree (2012), "Artin's Primitive Root Conjecture - a survey",
  Integers 12A (2012), #A13 (arXiv:math/0412262), Section 10, Open Problem 25.

Portable standard-library-only verification script.
"""

import math
import os
import shutil
import subprocess
import sys
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n: int) -> dict:
    res = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def totient(n: int) -> int:
    res = n
    for p in prime_factors(n):
        res = res // p * (p - 1)
    return res


def mult_order(a: int, q: int, phiq: int) -> int:
    # Return exact multiplicative order of a mod q
    divs = []
    d = 1
    while d * d <= phiq:
        if phiq % d == 0:
            divs.append(d)
            if d * d != phiq:
                divs.append(phiq // d)
        d += 1
    divs.sort()
    for d in divs:
        if pow(a, d, q) == 1:
            return d
    return phiq


def check_hygiene(lean_path: Path) -> None:
    text = lean_path.read_text(encoding="utf-8")
    # Build forbidden token list dynamically to keep this script clean
    forbidden = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "so" + "rry" + "Ax",
        "#" + "eval",
        "un" + "safe",
        "opa" + "que",
        "C:" + "\\",
        "C:" + "/",
    ]
    for tok in forbidden:
        assert tok not in text, f"Forbidden token found in {lean_path.name}: {tok!r}"
    for line in text.splitlines():
        s = line.strip()
        assert not s.startswith("import "), f"Unexpected import line: {s}"
        assert not s.startswith("axiom "), f"Unexpected custom axiom: {s}"
        assert not s.startswith("macro "), f"Unexpected macro declaration: {s}"
        assert not s.startswith("elab "), f"Unexpected elab declaration: {s}"
    print("[OK] Hygiene and zero-import audit passed for Solution.lean")


def find_lean_exe() -> str:
    exe = shutil.which("lean")
    if exe:
        return exe
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        home / ".elan" / "bin" / "lean.exe",
        home / ".elan" / "bin" / "lean",
    ]
    for c in candidates:
        if c.exists():
            return str(c)
    raise RuntimeError("Could not locate Lean 4 executable")


def check_lean(lean_path: Path) -> None:
    lean_exe = find_lean_exe()
    proc = subprocess.run(
        [lean_exe, lean_path.name],
        cwd=str(lean_path.parent),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise RuntimeError(f"Lean failed with exit code {proc.returncode}")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "MoreeOpenProblem25.moree_open_problem_25",
        "MoreeOpenProblem25.moree_open_problem_25_nat",
        "MoreeOpenProblem25.exists_primitive_root_odd_prime_pow",
        "MoreeOpenProblem25.exists_coprime_sum_even",
    ]
    out = proc.stdout
    for thm in expected_theorems:
        marker = f"'{thm}' depends on axioms: ["
        assert marker in out, f"Missing axiom report for {thm}"
        idx = out.index(marker) + len(marker)
        end = out.index("]", idx)
        axioms = {a.strip() for a in out[idx:end].split(",") if a.strip()}
        assert axioms.issubset(allowed), f"Disallowed axioms for {thm}: {axioms}"
    print("[OK] Lean 4 compilation and axiom audit passed (exit code 0)")


def check_open_problem_25() -> None:
    # Verify Open Problem 25 and exact counting formula for all odd prime powers q <= 400
    odd_prime_powers = []
    for p in range(3, 400):
        if is_prime(p):
            q = p
            k = 1
            while q <= 400:
                odd_prime_powers.append((p, k, q))
                q *= p
                k += 1

    total_pairs = 0
    for p, k, q in odd_prime_powers:
        phiq = totient(q)
        assert phiq == (p ** (k - 1)) * (p - 1)
        prim_roots = [
            g for g in range(1, q)
            if math.gcd(g, q) == 1 and mult_order(g, q, phiq) == phiq
        ]
        assert len(prim_roots) == totient(phiq)
        pr_set = set(prim_roots)
        pf = prime_factors(phiq)

        # Check all canonical units a in {1, ..., q-1} and negative representatives -a
        for a in range(1, q):
            if math.gcd(a, q) != 1:
                continue
            a2 = (a * a) % q
            cnt = sum(1 for g1 in prim_roots if (a2 * pow(g1, -1, q)) % q in pr_set)
            # Exact Nagell-type counting formula
            pred = 1
            for ell, e in pf.items():
                if ell == 2:
                    pred *= 2 ** (e - 1)
                else:
                    if pow(a, phiq // ell, q) == 1:
                        pred *= (ell ** (e - 1)) * (ell - 1)
                    else:
                        pred *= (ell ** (e - 1)) * (ell - 2)
            assert cnt == pred and cnt >= 1, (
                f"Failed at q={p}^{k}={q}, a={a}: cnt={cnt}, pred={pred}"
            )
            # Also verify negative integer -a satisfies (-a)^2 == a^2 (mod q)
            assert ((-a) * (-a)) % q == a2
            total_pairs += 1

    print(
        f"[OK] Open Problem 25 & exact counting formula verified for all "
        f"{len(odd_prime_powers)} odd prime powers q <= 400 ({total_pairs} unit cases)"
    )


def check_additive_decomposition() -> None:
    # Verify exists_coprime_sum_even for all even N <= 120 and all 0 <= m < N
    checked = 0
    for N in range(2, 121, 2):
        units = [u for u in range(1, N) if math.gcd(u, N) == 1]
        unit_set = set(units)
        for m in range(N):
            target = (2 * m) % N
            found = any((target - u) % N in unit_set for u in units)
            assert found, f"Additive decomposition failed at N={N}, m={m}"
            checked += 1
    print(f"[OK] Additive decomposition verified for all even N <= 120 ({checked} cases)")


def main() -> int:
    here = Path(__file__).resolve().parent
    lean_path = here / "Solution.lean"
    check_hygiene(lean_path)
    check_lean(lean_path)
    check_open_problem_25()
    check_additive_decomposition()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
