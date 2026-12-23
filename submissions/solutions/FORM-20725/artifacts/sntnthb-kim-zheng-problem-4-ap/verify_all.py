#!/usr/bin/env python3
"""
Standalone verification suite for Kim & Zheng (2020), Problem 4
("History, Developments and Open Problems on Approximation Properties",
Mathematics 2020, 8(7), 1117, DOI: 10.3390/math8071117).

Performs:
  1. Static audit of Solution.lean (zero imports, zero forbidden tokens/keywords).
  2. Independent numerical sanity checks of every analytical building block:
     - Young, Holder, and Minkowski inequalities for arbitrary 1 < p < inf
     - Cantor pairing bijection for sparse embedding of l_p into (sum l_1)_p
     - Disjoint-block Cauchy bound (K * delta <= K^(1/p) contradiction)
     - Explicit 1/2-net grid on the finite-dimensional l_q^m unit ball
     - Rescaling identities (u_j* in l_p(X*), a_j * u_j* = y_j*, sum c_n^q <= 4)
  3. Full Lean 4.36.0 kernel verification of Solution.lean and strict axiom audit.
"""

from __future__ import annotations

import math
import os
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOLUTION = ROOT / "Solution.lean"
TOOLCHAIN = ROOT / "lean-toolchain"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGET_THEOREMS = [
    "KimZhengProblem4.kim_zheng_2020_problem_4",
    "KimZhengProblem4.sumL1LpAP_implies_pAP",
    "KimZhengProblem4.dual_pAP_implies_pAP",
]


def check_static_audit() -> int:
    assert SOLUTION.exists(), f"Missing {SOLUTION}"
    assert TOOLCHAIN.exists(), f"Missing {TOOLCHAIN}"
    tc = TOOLCHAIN.read_text(encoding="utf-8").strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected toolchain: {tc!r}"

    text = SOLUTION.read_text(encoding="utf-8")
    lines = text.splitlines()

    banned_substrings = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
        "C:" + "/",
        "import ",
    ]
    for tok in banned_substrings:
        hits = [i + 1 for i, line in enumerate(lines) if tok in line]
        assert not hits, f"Forbidden token {tok!r} found at lines {hits[:10]}"

    banned_keywords = ["macro", "macro_rules", "elab", "unsafe", "opaque", "axiom"]
    for kw in banned_keywords:
        pat = re.compile(r"\b" + kw + r"\b")
        hits = [i + 1 for i, line in enumerate(lines) if pat.search(line)]
        assert not hits, f"Forbidden keyword {kw!r} found at lines {hits[:10]}"

    print(f"[PASS] Static audit: {len(lines)} lines, 0 imports, 0 forbidden tokens/keywords.")
    return len(lines)


def cantor_pair(k: int, j: int) -> int:
    s = k + j
    return (s * (s + 1)) // 2 + j


def cantor_unpair(n: int) -> tuple[int, int]:
    w = (math.isqrt(8 * n + 1) - 1) // 2
    t = (w * (w + 1)) // 2
    j = n - t
    k = w - j
    return (k, j)


def check_numerical_identities() -> None:
    rng = random.Random(20201117)

    # 1. Cantor pairing bijection check
    seen = set()
    for k in range(30):
        for j in range(30):
            idx = cantor_pair(k, j)
            assert cantor_unpair(idx) == (k, j)
            assert idx not in seen
            seen.add(idx)
    for n in range(400):
        k, j = cantor_unpair(n)
        assert cantor_pair(k, j) == n

    # 2. Young, Holder, Minkowski for diverse 1 < p < inf
    for p in [1.15, 1.5, 2.0, 3.0, 5.5]:
        q = p / (p - 1.0)
        assert abs(1.0 / p + 1.0 / q - 1.0) < 1e-12
        for _ in range(20):
            a = rng.uniform(0.0, 5.0)
            b = rng.uniform(0.0, 5.0)
            assert a * b <= (a ** p) / p + (b ** q) / q + 1e-12

            xs = [rng.uniform(-3.0, 3.0) for _ in range(12)]
            ys = [rng.uniform(-3.0, 3.0) for _ in range(12)]
            lhs = sum(abs(x * y) for x, y in zip(xs, ys))
            rhs = (sum(abs(x) ** p for x in xs) ** (1.0 / p)) * (
                sum(abs(y) ** q for y in ys) ** (1.0 / q)
            )
            assert lhs <= rhs + 1e-10

            mink_l = sum(abs(x + y) ** p for x, y in zip(xs, ys)) ** (1.0 / p)
            mink_r = (sum(abs(x) ** p for x in xs) ** (1.0 / p)) + (
                sum(abs(y) ** p for y in ys) ** (1.0 / p)
            )
            assert mink_l <= mink_r + 1e-10

    # 3. Explicit 1/2-net grid on B_{l_q^m}
    for p in [1.3, 2.0, 4.0]:
        q = p / (p - 1.0)
        for m in [1, 2, 3, 5]:
            for _ in range(30):
                raw = [rng.uniform(-1.0, 1.0) for _ in range(m)]
                norm_q = sum(abs(v) ** q for v in raw) ** (1.0 / q)
                z = [v / max(norm_q, 1e-12) for v in raw]
                # Round each coordinate toward 0 to nearest multiple of 1/(2m)
                w = []
                for zi in z:
                    ki = min(2 * m, int(math.floor(2 * m * abs(zi))))
                    wi = (ki / (2 * m)) if zi >= 0 else -(ki / (2 * m))
                    w.append(wi)
                assert sum(abs(wi) ** q for wi in w) <= 1.0 + 1e-12
                l1_err = sum(abs(zi - wi) for zi, wi in zip(z, w))
                assert l1_err <= 0.5 + 1e-12

    # 4. Disjoint-block Cauchy exponent bound: for every delta > 0, K > (1/delta)^q => K*delta > K^(1/p)
    for p in [1.2, 2.0, 3.5]:
        q = p / (p - 1.0)
        for delta in [0.5, 0.1, 0.02]:
            K = int(math.floor((1.0 / delta) ** q)) + 1
            assert K * delta > K ** (1.0 / p)

    # 5. Rescaling identity: u_j = r^(1/p - 1) y_j, a_j = r^(1/q) => ||u_j||^p = r, a_j u_j = y_j
    for p in [1.4, 2.0, 3.0]:
        q = p / (p - 1.0)
        norms = [0.7, 0.3, 0.15, 0.05]
        u_norms_p = [(r ** (1.0 / p - 1.0) * r) ** p for r in norms]
        assert all(abs(up - r) < 1e-12 for up, r in zip(u_norms_p, norms))
        prod = [(r ** (1.0 / q)) * (r ** (1.0 / p - 1.0)) for r in norms]
        assert all(abs(v - 1.0) < 1e-12 for v in prod)

    print("[PASS] Numerical verification of all analytical inequalities and constructions.")


def find_lean_binary() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).exists():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
        home / ".elan" / "bin" / "lean.exe",
        home / ".elan" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.exists():
            return str(cand)
    raise FileNotFoundError("Could not locate `lean` executable. Set LEAN_BIN or install elan.")


def check_lean_proof() -> None:
    lean_bin = find_lean_binary()
    print(f"[INFO] Running Lean verifier: {lean_bin} {SOLUTION.name}")
    proc = subprocess.run(
        [lean_bin, str(SOLUTION)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        timeout=600,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise RuntimeError(f"Lean verification failed with exit code {proc.returncode}")

    combined = proc.stdout + "\n" + proc.stderr
    axiom_re = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
    found: dict[str, set[str]] = {}
    for m in axiom_re.finditer(combined):
        name = m.group(1).strip()
        axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
        found[name] = axs

    for thm in TARGET_THEOREMS:
        assert thm in found, f"Missing #print axioms output for {thm}"
        bad = found[thm] - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms for {thm}: {bad}"
        print(f"[PASS] {thm} axioms: {sorted(found[thm])}")


def main() -> None:
    check_static_audit()
    check_numerical_identities()
    check_lean_proof()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
