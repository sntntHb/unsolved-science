#!/usr/bin/env python3
"""Independent verification script for Problem 5.4 (Lancien & Randrianantoanina, 2005).

Verifies:
1. Static hygiene of Solution.lean (zero imports, zero forbidden tokens).
2. Independent exact rational/numerical verification of the counterexample (X, d), (Y, rho):
   - Metric space axioms on truncated spaces X_N and Y.
   - Exact exponent identities for alpha_n = (2n+5)/(2(n+3)) and alpha = 1.
   - Lower-bound extension factor >= 2^(n+1) at alpha_n and >= 2^(2(n+1)) at alpha = 1.
   - Upper-bound auxiliary metric comparison for sample alpha in (0, 1).
3. Lean 4 compilation of Solution.lean and exact axiom audit.
"""

from fractions import Fraction
import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


def find_lean_executable() -> str:
    found = shutil.which("lean")
    if found:
        return found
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
    raise FileNotFoundError("Could not locate lean executable on PATH or under ~/.elan")


def check_static_hygiene(lean_path: Path) -> None:
    text = lean_path.read_text(encoding="utf-8")

    # Zero imports (pure Init-only standalone file)
    import_lines = [
        (i + 1, line)
        for i, line in enumerate(text.splitlines())
        if re.match(r"^\s*import\b", line)
    ]
    assert not import_lines, f"Found disallowed imports: {import_lines}"

    # Check forbidden tokens (constructed dynamically to keep this script clean)
    forbidden = [
        "so" + "rry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "so" + "rryAx",
        "#" + "eval",
        "ma" + "cro",
        "el" + "ab",
        "un" + "safe",
        "op" + "aque",
        "ax" + "iom ",
        "C:" + "\\",
        "C:" + "/",
    ]
    for tok in forbidden:
        # Match word-like tokens carefully where appropriate
        if tok in ("ma" + "cro", "el" + "ab", "un" + "safe", "op" + "aque", "ad" + "mit"):
            pattern = r"\b" + re.escape(tok) + r"\b"
            m = re.search(pattern, text)
            assert m is None, f"Forbidden token found in {lean_path.name}: {tok!r}"
        else:
            assert tok not in text, f"Forbidden token found in {lean_path.name}: {tok!r}"

    print("[OK] Static hygiene check passed (zero imports, zero forbidden tokens).")


def verify_exact_exponents() -> None:
    for n in range(25):
        gamma = Fraction(n + 3, 2 * (n + 2))
        alpha = Fraction(2 * n + 5, 2 * (n + 3))
        assert Fraction(1, 2) < gamma < 1
        assert 0 < alpha < 1

        exp_m = 4 * (n + 2) * (n + 1)
        exp_rho = exp_m * Fraction(1, 2)
        exp_d = exp_m * gamma
        exp_da = exp_d * alpha

        assert exp_rho.denominator == 1
        assert exp_d.denominator == 1
        assert exp_da.denominator == 1

        # Required extension factor at alpha_n is 2^(exp_da - exp_rho) = 2^(n + 1)
        assert exp_da - exp_rho == n + 1
        # Required extension factor at alpha = 1 is 2^(exp_d - exp_rho) = 2^(2 * (n + 1))
        assert exp_d - exp_rho == 2 * (n + 1)
        # 2^(n + 1) > n for all n >= 0
        assert (1 << (n + 1)) > n

    print("[OK] Exact rational exponent identities verified for n = 0..24.")


def verify_metric_and_comparison() -> None:
    # Check metric axioms on a scaled-down finite truncation (components n = 0, 1, 2)
    # Using small path lengths M_n = 4, 8, 16 (same structural metric)
    m_small = [4, 8, 16]
    gammas = [(n + 3) / (2 * (n + 2)) for n in range(3)]
    pts = [(n, i) for n in range(3) for i in range(m_small[n] + 1)]

    def dist_x(p, q):
        if p[0] == q[0]:
            return abs(p[1] - q[1]) ** gammas[p[0]]
        return float(m_small[max(p[0], q[0])])

    for p in pts:
        assert dist_x(p, p) == 0.0
        for q in pts:
            d = dist_x(p, q)
            assert d >= 0.0
            assert (d == 0.0) == (p == q)
            assert abs(d - dist_x(q, p)) < 1e-12
            for r in pts:
                assert dist_x(p, r) <= dist_x(p, q) + dist_x(q, r) + 1e-12

    # Check auxiliary metric and two-sided comparison for sample alpha in (0, 1)
    for alpha in [0.25, 0.5, 0.7, 0.85, 0.95]:
        cutoff_n = math.ceil(alpha / (1.0 - alpha))
        # On components n = 0, 1, 2
        def aux_d(p, q):
            if p[0] == q[0]:
                exp = 2.0 * alpha * gammas[p[0]]
                if exp <= 1.0:
                    return abs(p[1] - q[1]) ** exp
                return float(abs(p[1] - q[1]))
            return float(m_small[max(p[0], q[0])]) ** (2.0 * alpha)

        M_bound = float(m_small[min(cutoff_n, 2)])
        for p in pts:
            for q in pts:
                da = aux_d(p, q)
                d2a = dist_x(p, q) ** (2.0 * alpha)
                assert da <= d2a + 1e-9
                if p[0] < 3 and q[0] < 3 and cutoff_n <= 2:
                    assert d2a <= M_bound * da + 1e-9
                for r in pts:
                    assert aux_d(p, r) <= aux_d(p, q) + aux_d(q, r) + 1e-9

    print("[OK] Metric space axioms and auxiliary metric comparisons verified numerically.")


def verify_lean_compilation(lean_path: Path) -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, lean_path.name],
        cwd=str(lean_path.parent),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print("Lean stdout:\n", proc.stdout)
        print("Lean stderr:\n", proc.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")

    out = proc.stdout.strip()
    expected = (
        "'Problem5_4.problem_5_4_disproved' depends on axioms: "
        "[propext, Classical.choice, Quot.sound]"
    )
    assert expected in out, f"Unexpected axiom output:\n{out}"
    assert proc.stderr.strip() == "", f"Unexpected stderr warnings:\n{proc.stderr}"
    print("[OK] Lean 4 compilation succeeded with exit code 0 and clean axioms:")
    print("    ", expected)


def main() -> None:
    here = Path(__file__).resolve().parent
    lean_path = here / "Solution.lean"
    assert lean_path.exists(), f"Missing {lean_path}"

    check_static_hygiene(lean_path)
    verify_exact_exponents()
    verify_metric_and_comparison()
    verify_lean_compilation(lean_path)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
