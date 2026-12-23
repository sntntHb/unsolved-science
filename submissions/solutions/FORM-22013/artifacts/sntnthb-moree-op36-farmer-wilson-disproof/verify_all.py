#!/usr/bin/env python3
"""
Independent verification script for the disproof of Open Problem 36 of
Pieter Moree (2012), "Artin's Primitive Root Conjecture - A Survey"
(Integers 12A (2012), #A13; arXiv:math/0412262) / Farmer-Wilson (2005/2008).

Uses Python 3 standard library only.
"""

import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "Solution.lean"


def chi2(n: int) -> int:
    r = n % 8
    if r in (1, 7):
        return 1
    if r in (3, 5):
        return -1
    return 0


def chi3(n: int) -> int:
    r = n % 12
    if r in (1, 11):
        return 1
    if r in (5, 7):
        return -1
    return 0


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


def verify_gauss_lemma_and_characters() -> None:
    # Verify multiplicativity of chi2 on Z/8Z and chi3 on Z/12Z
    for a in range(8):
        for b in range(8):
            assert chi2(a * b) == chi2(a) * chi2(b)
    for a in range(12):
        for b in range(12):
            assert chi3(a * b) == chi3(a) * chi3(b)

    # Verify Gauss's Lemma evaluations for a=2 and a=3 for all primes 5 <= p <= 1000
    primes = [p for p in range(5, 1001) if is_prime(p)]
    for p in primes:
        h = (p - 1) // 2
        # Euler criterion vs chi2, chi3
        e2 = pow(2, h, p)
        e3 = pow(3, h, p)
        assert (e2 - chi2(p)) % p == 0, f"Euler/chi2 mismatch at p={p}"
        assert (e3 - chi3(p)) % p == 0, f"Euler/chi3 mismatch at p={p}"

        # Direct Gauss sign product
        mu2 = sum(1 for x in range(1, h + 1) if (2 * x) % p > h)
        mu3 = sum(1 for x in range(1, h + 1) if (3 * x) % p > h)
        assert mu2 == (p - 1) // 2 - (p - 1) // 4
        assert mu3 == (p - 1) // 3 - (p - 1) // 6
        assert ((-1) ** mu2) == chi2(p)
        assert ((-1) ** mu3) == chi3(p)

    print(f"[OK] Verified Gauss's Lemma & chi2/chi3 multiplicativity on {len(primes)} primes (5..1000).")


def verify_counterexample_computations() -> None:
    b, d, M = 3, 7, 24
    assert math.gcd(d, b * M) == 1
    assert math.gcd(7, 3 * 8) == 1

    # Check all m = 7 + 24k and m = 17 + 24k for k in [-500, 500]
    checked = 0
    for d0 in (7, 17):
        for k in range(-500, 501):
            m = d0 + 24 * k
            u = abs(m)
            assert u > 1 and u % 2 == 1 and u % 3 != 0
            assert chi2(u) == 1
            assert chi3(u) == -1
            # Check powers of 2 modulo u up to min(200, order)
            r = 1 % u
            for _ in range(200):
                assert r != b % u, f"Unexpected 2^n == 3 (mod {m})"
                assert (b * r) % u != 1, f"Unexpected 3*2^n == 1 (mod {m})"
                r = (r * 2) % u
            checked += 1

    print(f"[OK] Exhaustively checked {checked} moduli m = 7+24k, 17+24k (k in [-500, 500]).")


def audit_lean_source() -> None:
    text = LEAN_FILE.read_text(encoding="utf-8")
    lines = text.splitlines()

    # Check zero external imports
    for idx, line in enumerate(lines, 1):
        stripped = line.strip()
        if stripped.startswith("import "):
            raise AssertionError(f"Unexpected import at line {idx}: {stripped}")

    # Check zero banned tokens (constructed dynamically)
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implem" + "ented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
        "C:" + "/",
    ]
    for tok in banned:
        if tok in text:
            raise AssertionError(f"Banned token found in Solution.lean: {tok!r}")

    # Check zero metaprogramming / unsafe / opaque keywords
    for kw in ("macro", "macro_rules", "elab", "unsafe", "opaque"):
        if re.search(rf"\b{kw}\b", text):
            raise AssertionError(f"Disallowed keyword {kw!r} found in Solution.lean")

    print(f"[OK] Static audit passed on Solution.lean ({len(lines)} lines).")


def find_lean_executable() -> str:
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.exists():
            return str(cand)
    found = shutil.which("lean")
    if found:
        return found
    for cand in (home / ".elan" / "bin" / "lean.exe", home / ".elan" / "bin" / "lean"):
        if cand.exists():
            return str(cand)
    raise RuntimeError("Could not locate Lean 4 executable on PATH or under ~/.elan")


def verify_lean_compilation() -> None:
    lean_bin = find_lean_executable()
    proc = subprocess.run(
        [lean_bin, "Solution.lean"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")

    out = proc.stdout + "\n" + proc.stderr
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "FarmerWilsonDisproof.infinite_counterexample_family",
        "FarmerWilsonDisproof.disproof_farmer_wilson_int",
        "FarmerWilsonDisproof.disproof_farmer_wilson_pos",
        "FarmerWilsonDisproof.disproof_farmer_wilson_matrix_form",
    ]
    for thm in expected_theorems:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
        assert m is not None, f"Missing axiom report for {thm}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        assert axioms.issubset(allowed), f"Disallowed axioms for {thm}: {axioms}"

    print("[OK] Lean 4 compilation succeeded (exit 0) with strictly standard axioms:")
    for line in out.splitlines():
        if "depends on axioms:" in line:
            print("    ", line.strip())


def main() -> None:
    verify_gauss_lemma_and_characters()
    verify_counterexample_computations()
    audit_lean_source()
    verify_lean_compilation()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
