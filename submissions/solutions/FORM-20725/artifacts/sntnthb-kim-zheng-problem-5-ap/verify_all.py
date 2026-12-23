#!/usr/bin/env python3
"""
Independent verification suite for the affirmative resolution of Problem 5
from J. M. Kim and B. Zheng, "History, Developments and Open Problems on
Approximation Properties", Mathematics 2020, 8(7), 1117, Section 3, p. 13.

Stdlib-only, portable across platforms and renamed Lean source files.
"""

import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Constructed dynamically so this script itself contains zero banned tokens.
BANNED_SUBSTRINGS = [
    "sor" + "ry",
    "ad" + "mit",
    "native" + "_decide",
    "implemented" + "_by",
    "sor" + "ryAx",
    "#ev" + "al",
    "C:" + "\\",
]

FORBIDDEN_LEAN_PATTERNS = [
    (r"\bmacro\b", "macro"),
    (r"\bmacro_rules\b", "macro_rules"),
    (r"\belab\b", "elab"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bopaque\b", "opaque"),
    (r"^\s*axiom\b", "custom axiom"),
    (r"^\s*import\b", "external import"),
]


def find_lean_file(base_dir: Path) -> Path:
    sol = base_dir / "Solution.lean"
    if sol.is_file():
        return sol
    candidates = sorted(base_dir.glob("*.lean"))
    if len(candidates) == 1:
        return candidates[0]
    if len(candidates) > 1:
        raise RuntimeError(f"Multiple .lean files found in {base_dir}: {candidates}")
    raise RuntimeError(f"No .lean file found in {base_dir}")


def find_lean_executable(base_dir: Path) -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    toolchain_file = base_dir / "lean-toolchain"
    if toolchain_file.is_file():
        tc = toolchain_file.read_text(encoding="utf-8").strip()
        elan_dir = tc.replace("/", "--").replace(":", "---")
        home = Path.home()
        for exe_name in ("lean.exe", "lean"):
            candidate = home / ".elan" / "toolchains" / elan_dir / "bin" / exe_name
            if candidate.is_file():
                return str(candidate)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise RuntimeError("Could not locate Lean 4 executable (set LEAN_BIN or install elan).")


def check_text_hygiene(path: Path, is_lean: bool = False) -> None:
    text = path.read_text(encoding="utf-8")
    lines = text.splitlines()
    for tok in BANNED_SUBSTRINGS:
        hits = [i + 1 for i, line in enumerate(lines) if tok.lower() in line.lower()]
        if hits:
            raise AssertionError(f"Banned token in {path.name} at lines {hits[:5]}")
    if is_lean:
        for pat, label in FORBIDDEN_LEAN_PATTERNS:
            hits = [i + 1 for i, line in enumerate(lines) if re.search(pat, line)]
            if hits:
                raise AssertionError(f"Forbidden Lean construct ({label}) in {path.name} at lines {hits[:5]}")


def check_lean_build(lean_exe: str, lean_file: Path) -> str:
    proc = subprocess.run(
        [lean_exe, str(lean_file)],
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        raise AssertionError(f"Lean compilation failed (rc={proc.returncode}):\n{combined}")
    if "warning:" in combined.lower() or "error:" in combined.lower():
        raise AssertionError(f"Lean emitted diagnostics:\n{combined}")
    axiom_matches = re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
        combined,
    )
    if not axiom_matches:
        raise AssertionError(f"No #print axioms output found:\n{combined}")
    target_found = False
    for thm, ax_str in axiom_matches:
        axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
        extra = axioms - ALLOWED_AXIOMS
        if extra:
            raise AssertionError(f"Theorem {thm} uses disallowed axioms: {sorted(extra)}")
        if thm.endswith("problem5_kim_zheng_2020"):
            target_found = True
    if not target_found:
        raise AssertionError("Main theorem problem5_kim_zheng_2020 not verified in #print axioms.")
    return combined.strip()


def verify_cantor_pairing() -> None:
    def pair(m: int, k: int) -> int:
        s = m + k
        return (s * (s + 1)) // 2 + m

    def unpair(n: int) -> tuple[int, int]:
        s = 0
        while (s + 1) * (s + 2) // 2 <= n:
            s += 1
        m = n - (s * (s + 1)) // 2
        k = s - m
        return (m, k)

    seen = set()
    for m in range(50):
        for k in range(50):
            idx = pair(m, k)
            assert idx not in seen
            seen.add(idx)
            assert unpair(idx) == (m, k)
    for n in range(1000):
        m, k = unpair(n)
        assert pair(m, k) == n


def verify_analytic_inequalities() -> None:
    exponents = [1.25, 1.5, 2.0, 3.0, 5.0]
    a_vec = [0.0, 0.3, 1.7, 2.4, 0.05, 4.1]
    b_vec = [1.2, 0.0, 0.8, 3.5, 2.2, 0.7]
    for p in exponents:
        q = p / (p - 1.0)
        assert abs(1.0 / p + 1.0 / q - 1.0) < 1e-14
        # Young's inequality
        for a, b in zip(a_vec, b_vec):
            assert a * b <= (a ** p) / p + (b ** q) / q + 1e-12
        # Holder's inequality
        lhs = sum(a * b for a, b in zip(a_vec, b_vec))
        rhs = (sum(a ** p for a in a_vec) ** (1.0 / p)) * (sum(b ** q for b in b_vec) ** (1.0 / q))
        assert lhs <= rhs + 1e-12
        # Minkowski's inequality
        mlhs = sum((a + b) ** p for a, b in zip(a_vec, b_vec)) ** (1.0 / p)
        mrhs = (sum(a ** p for a in a_vec) ** (1.0 / p)) + (sum(b ** p for b in b_vec) ** (1.0 / p))
        assert mlhs <= mrhs + 1e-12


def verify_telescoping_weight_construction() -> None:
    # Test on a concrete summable nonnegative sequence c_n = 1 / (n + 1)^2
    n_terms = 2000
    c = [1.0 / ((n + 1) ** 2) for n in range(n_terms)]
    r0 = sum(c)
    rtail = [0.0] * (n_terms + 1)
    running = 0.0
    for n in range(n_terms - 1, -1, -1):
        running += c[n]
        rtail[n] = running
    assert abs(rtail[0] - r0) < 1e-12
    r = [math.sqrt(rtail[n]) + math.sqrt(rtail[n + 1]) for n in range(n_terms)]
    # Exact algebraic identity: (sqrt(R_n) - sqrt(R_{n+1})) * r_n = c_n
    for n in range(n_terms):
        diff = math.sqrt(rtail[n]) - math.sqrt(rtail[n + 1])
        assert abs(diff * r[n] - c[n]) < 1e-12
    # Telescoping sum bound: sum c_n / r_n = sqrt(R_0) - sqrt(R_N) <= sqrt(R_0)
    tele_sum = sum(c[n] / r[n] for n in range(n_terms))
    assert abs(tele_sum - math.sqrt(r0)) < 1e-12
    # Decay of weights r_n -> 0
    assert r[-1] < 1e-3


def verify_duality_cancellation() -> None:
    # Finite-dimensional model X = R^3 where sum_n u*(x_n) x*_n = 0 for all u* in X*.
    # That is equivalent to sum_n x_n (outer) x*_n = 0 as a 3x3 matrix.
    # Choose x_0 = (1, 0, 0), x_1 = (-1, 0, 0), x_2 = (0, 1, 0), x_3 = (0, -1, 0)
    # with x*_0 = x*_1 = (1, 2, 3), x*_2 = x*_3 = (4, -1, 2).
    xs = [[1.0, 0.0, 0.0], [-1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, -1.0, 0.0]]
    xstars = [[1.0, 2.0, 3.0], [1.0, 2.0, 3.0], [4.0, -1.0, 2.0], [4.0, -1.0, 2.0]]
    # Verify sum_n u*(x_n) x*_n = 0 for basis u*
    for j in range(3):
        vec = [sum(xs[n][j] * xstars[n][k] for n in range(len(xs))) for k in range(3)]
        assert all(abs(v) < 1e-12 for v in vec)
    # Arbitrary finite-rank operator S(f) = sum_i phi_i(f) * v_i on X* = R^3
    phis = [[0.5, -1.2, 0.7], [2.0, 0.3, -0.4]]
    vs = [[1.1, -0.8, 0.2], [-0.5, 1.4, 0.9]]
    total = 0.0
    for n in range(len(xs)):
        sx = [0.0, 0.0, 0.0]
        for phi, v in zip(phis, vs):
            coeff = sum(phi[k] * xstars[n][k] for k in range(3))
            for k in range(3):
                sx[k] += coeff * v[k]
        total += sum(sx[k] * xs[n][k] for k in range(3))
    assert abs(total) < 1e-12


def main() -> int:
    base_dir = Path(__file__).resolve().parent
    lean_file = find_lean_file(base_dir)
    lean_exe = find_lean_executable(base_dir)

    print(f"[1/5] Checking source hygiene for {lean_file.name} and documentation...")
    check_text_hygiene(lean_file, is_lean=True)
    for md in sorted(base_dir.glob("*.md")):
        check_text_hygiene(md, is_lean=False)
    check_text_hygiene(Path(__file__).resolve(), is_lean=False)

    print(f"[2/5] Compiling {lean_file.name} with {lean_exe}...")
    axiom_output = check_lean_build(lean_exe, lean_file)
    print(f"      {axiom_output}")

    print("[3/5] Verifying Cantor pairing bijection...")
    verify_cantor_pairing()

    print("[4/5] Verifying Young, Holder, and Minkowski inequalities...")
    verify_analytic_inequalities()

    print("[5/5] Verifying telescoping weight identity and finite-rank duality cancellation...")
    verify_telescoping_weight_construction()
    verify_duality_cancellation()

    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
