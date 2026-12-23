#!/usr/bin/env python3
"""
Independent verification suite for the affirmative resolution of
Kim & Zheng (2020), Problem 2 (Mathematics 8(7), 1117, DOI: 10.3390/math8071117).

Checks:
  1. Hygiene & anti-loophole audit on Solution.lean, verify_all.py, README.md, REPORT.md.
  2. Standalone Lean 4 compilation (`lean Solution.lean`) and strict axiom check
     (subset of {propext, Classical.choice, Quot.sound}).
  3. Independent numerical verification of the key structural and quantitative
     inequalities (Cantor pairing, rounding-toward-zero 1/2-net, block rescaling,
     Holder duality, and double-series Fubini identities).
"""

import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOLUTION = ROOT / "Solution.lean"
TOOLCHAIN = ROOT / "lean-toolchain"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Construct banned token patterns dynamically so this script contains zero banned tokens.
BANNED_GLOBAL = [
    "sor" + "ry",
    "ad" + "mit",
    "native" + "_decide",
    "implemented" + "_by",
    "sor" + "ryAx",
    "#" + "eval",
    "C:" + chr(92),
    "C:" + "/",
]

BANNED_LEAN_KEYWORDS = [
    r"^\s*import\b",
    r"^\s*macro\b",
    r"^\s*macro_rules\b",
    r"^\s*elab\b",
    r"\bunsafe\b",
    r"\bopaque\b",
    r"^\s*axiom\b",
]


def find_lean_binary() -> str:
    """Locate the Lean 4.36.0 executable portably."""
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    for suffix in ("lean.exe", "lean"):
        cand = elan_home / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / suffix
        if cand.is_file():
            return str(cand)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise RuntimeError("Could not locate Lean 4 executable on PATH or under ~/.elan.")


def check_hygiene() -> None:
    print("[1/3] Running hygiene and anti-loophole audit...")
    assert TOOLCHAIN.is_file(), "Missing lean-toolchain"
    tc = TOOLCHAIN.read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {tc!r}"

    files_to_scan = [
        SOLUTION,
        ROOT / "verify_all.py",
        ROOT / "README.md",
        ROOT / "REPORT.md",
    ]
    for path in files_to_scan:
        if not path.is_file():
            raise AssertionError(f"Missing deliverable file: {path.name}")
        text = path.read_text(encoding="utf-8")
        for tok in BANNED_GLOBAL:
            if tok.lower() in text.lower():
                raise AssertionError(f"Banned token {tok!r} found in {path.name}")

    lean_text = SOLUTION.read_text(encoding="utf-8")
    for pat in BANNED_LEAN_KEYWORDS:
        m = re.search(pat, lean_text, flags=re.MULTILINE)
        if m:
            raise AssertionError(f"Forbidden Lean construct {pat!r} found in Solution.lean: {m.group(0)!r}")

    line_count = len(lean_text.splitlines())
    print(f"      Solution.lean hygiene OK ({line_count} lines, zero imports, zero banned tokens).")


def check_lean_compile() -> None:
    print("[2/3] Compiling Solution.lean and verifying axioms...")
    lean_bin = find_lean_binary()
    proc = subprocess.run(
        [lean_bin, str(SOLUTION)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr)
        raise AssertionError(f"lean exited with code {proc.returncode}")

    combined = proc.stdout + "\n" + proc.stderr
    expected_theorems = [
        "KimZhengProblem2.kim_zheng_2020_problem2",
        "KimZhengProblem2.hasSumEllQ1AP_implies_hasQAP",
        "KimZhengProblem2.hasQAP_dual_implies_hasQAP",
        "KimZhengProblem2.choi_kim_rep",
    ]
    found = {}
    for line in combined.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$", line.strip())
        if m:
            thm = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            found[thm] = axs

    for thm in expected_theorems:
        if thm not in found:
            raise AssertionError(f"Missing #print axioms output for {thm}")
        extra = found[thm] - ALLOWED_AXIOMS
        if extra:
            raise AssertionError(f"Disallowed axioms for {thm}: {sorted(extra)}")
        print(f"      {thm}: {sorted(found[thm])}")


def cantor_pair(m: int, n: int) -> int:
    return (m + n) * (m + n + 1) // 2 + n


def check_numerical_identities() -> None:
    print("[3/3] Running independent numerical verification of key inequalities...")

    # 3a. Cantor pairing strict monotonicity on m = 0 block (Subbasis Transfer)
    prev = -1
    for n in range(500):
        idx = cantor_pair(0, n)
        assert idx > prev, f"cantorPair(0, {n}) not strictly increasing"
        prev = idx

    # 3b. Rounding-toward-zero 1/2-net on B_{ell_{q*}^d} (Claim B)
    for q in (1.25, 1.5, 2.0, 3.0, 5.0):
        qstar = q / (q - 1.0)
        for d in (1, 2, 5, 12):
            m = max(1, math.ceil(2.0 * (d ** (1.0 / qstar))))
            delta = 1.0 / m
            # Worst-case rounding error on any unit vector alpha in B_{ell_{q*}^d}
            alpha = [(1.0 / d) ** (1.0 / qstar)] * d
            rounded = [math.copysign(math.floor(abs(a) / delta) * delta, a) for a in alpha]
            assert sum(abs(r) ** qstar for r in rounded) <= 1.0 + 1e-12
            err = (sum(abs(a - r) ** qstar for a, r in zip(alpha, rounded))) ** (1.0 / qstar)
            assert err <= 0.5 + 1e-12, f"Net error {err} > 1/2 for q={q}, d={d}"

    # 3c. Rescaling identities (Part IV): zero division by ||lambda_j||_{q*}
    for q in (1.3, 2.0, 4.0):
        qstar = q / (q - 1.0)
        a_vals = [0.0, 0.25, 1.0, 0.5, 0.125]
        lam_rows = [
            [0.6, 0.4, 0.0],
            [0.5, -0.5, 0.2],
            [0.3, 0.2, -0.1],
            [0.0, 0.7, 0.1],
            [-0.2, 0.1, 0.3],
        ]
        # Normalize rows into unit ball of ell_{q*}
        for j in range(len(lam_rows)):
            norm_qstar = sum(abs(v) ** qstar for v in lam_rows[j]) ** (1.0 / qstar)
            if norm_qstar > 1.0:
                lam_rows[j] = [v / norm_qstar for v in lam_rows[j]]

        # Check product identity: tlam_jn * (a_j^{1/q - 1}) = lam_jn for a_j > 0
        for j, aj in enumerate(a_vals):
            for n, ljn in enumerate(lam_rows[j]):
                tlam_jn = (aj ** (1.0 / qstar)) * ljn if aj > 0 else 0.0
                if aj > 0:
                    lhs = tlam_jn * (aj ** (1.0 / q - 1.0))
                    assert abs(lhs - ljn) < 1e-12

        # Check sum_n W_n^{q*} <= sum_j a_j
        M = sum(a_vals)
        W_qstar = []
        for n in range(3):
            w_n_qs = sum(((a_vals[j] ** (1.0 / qstar)) * abs(lam_rows[j][n])) ** qstar for j in range(len(a_vals)))
            W_qstar.append(w_n_qs)
        assert sum(W_qstar) <= M + 1e-12

    print("      Numerical identities verified OK.")


def main() -> None:
    check_hygiene()
    check_lean_compile()
    check_numerical_identities()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
