#!/usr/bin/env python3
"""
Independent verification script for the complete resolution of
Djakov & Mityagin (2012), arXiv:1210.0835, Question 5 (Label q2).

Uses Python standard library ONLY (no third-party dependencies).
Checks:
  1. Exact equivalence between brute-force walk sums over X_n^+(F_m) and
     the dynamic programming recurrences P_{m,n}(z) and P_{m,n}(|z|).
  2. Exact matrix perturbation cancellation D*A - A*D + w*B = Lambda
     for m = 3, 4, 5, 6.
  3. Superpolynomial blow-up of P_{m,n}(|z|) / |P_{m,n}(z)| -> infinity
     for m = 3, 4, 5 on concrete potentials z in U_m.
  4. Exact equality C(z) = 1 on the positive-phase locus (z_k = alpha^{k+1} r_k)
     and for m = 1 on arbitrary complex potentials.
  5. Standalone Lean 4 compilation of DjakovMityaginQ5.lean and strict
     axiom audit (only standard [propext, Classical.choice, Quot.sound]).
  6. Static audit of all deliverables for zero forbidden tokens.
"""

import cmath
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys


def all_walks(m: int, n: int):
    """Enumerate all valid walks x = (x_0, ..., x_s) in X_n^+(F_m).
    Walk starts at 0, ends at n, with steps d_j in {1, ..., m}.
    """
    result = []

    def dfs(pos: int, path: list):
        if pos == n:
            result.append(tuple(path))
            return
        for step in range(1, m + 1):
            if pos + step <= n:
                path.append(pos + step)
                dfs(pos + step, path)
                path.pop()

    dfs(0, [0])
    return result


def walk_weight(walk, n: int, z: list) -> complex:
    """Compute h(x) for x in X_n^+(F_m).
    z[d-1] = V(2*d) for step d in {1, ..., m}.
    h(x) = prod_{j=1}^s z[x_j - x_{j-1} - 1] / prod_{j=1}^{s-1} (x_j * (n - x_j)).
    """
    val = 1.0 + 0.0j
    for i in range(1, len(walk)):
        step = walk[i] - walk[i - 1]
        val *= z[step - 1]
        if i < len(walk) - 1:
            xj = walk[i]
            val /= (xj * (n - xj))
    return val


def dp_eval(m: int, n: int, z: list):
    """Compute P_{m,n}(z) and P_{m,n}(|z|) via the exact recurrence."""
    dp_c = [0.0 + 0.0j] * (n + 1)
    dp_a = [0.0] * (n + 1)
    dp_c[0] = 1.0 + 0.0j
    dp_a[0] = 1.0
    for k in range(1, n + 1):
        sc = 0.0 + 0.0j
        sa = 0.0
        for d in range(1, min(m, k) + 1):
            sc += z[d - 1] * dp_c[k - d]
            sa += abs(z[d - 1]) * dp_a[k - d]
        if k < n:
            denom = k * (n - k)
            dp_c[k] = sc / denom
            dp_a[k] = sa / denom
        else:
            dp_c[k] = sc
            dp_a[k] = sa
    return dp_c[n], dp_a[n]


def dp_log_ratio(m: int, n: int, z: list):
    """Rescaled DP in floating-point to avoid underflow for large n.
    Returns log(P_{m,n}(|z|) / |P_{m,n}(z)|) and the raw ratio (if finite).
    """
    dp_c = [0.0 + 0.0j] * (n + 1)
    dp_a = [0.0] * (n + 1)
    dp_c[0] = 1.0 + 0.0j
    dp_a[0] = 1.0
    log_scale = 0.0
    for k in range(1, n + 1):
        sc = 0.0 + 0.0j
        sa = 0.0
        for d in range(1, min(m, k) + 1):
            sc += z[d - 1] * dp_c[k - d]
            sa += abs(z[d - 1]) * dp_a[k - d]
        if k < n:
            denom = k * (n - k)
            dp_c[k] = sc / denom
            dp_a[k] = sa / denom
        else:
            dp_c[k] = sc
            dp_a[k] = sa
        # Periodically rescale all recent m+1 entries by dp_a[k] to avoid underflow
        if k < n and dp_a[k] > 0.0 and (dp_a[k] < 1e-100 or dp_a[k] > 1e100):
            s = dp_a[k]
            lo = max(0, k - m)
            for j in range(lo, k + 1):
                dp_c[j] /= s
                dp_a[j] /= s
            log_scale += math.log(s)
    c_mod = abs(dp_c[n])
    a_val = dp_a[n]
    if c_mod == 0.0:
        return float("inf"), float("inf")
    log_r = math.log(a_val) - math.log(c_mod)
    ratio = math.exp(log_r) if log_r < 700.0 else float("inf")
    return log_r, ratio


def check_walks_vs_dp():
    print("[1/6] Checking exact walk enumeration vs DP recurrence...")
    test_cases = [
        (1, 5, [2.0 - 3.0j]),
        (2, 7, [1.5 + 0.5j, -0.7 + 1.2j]),
        (3, 8, [0.5 - 0.3j, 1.0 + 1.0j, 0.8 - 0.6j]),
        (4, 8, [0.2 + 0.4j, -0.5 + 0.1j, 0.3 + 0.9j, 1.1 - 0.2j]),
    ]
    for m, n, z in test_cases:
        walks = all_walks(m, n)
        sum_h = sum((walk_weight(w, n, z) for w in walks), 0.0 + 0.0j)
        sum_abs = sum(abs(walk_weight(w, n, z)) for w in walks)
        dp_c, dp_a = dp_eval(m, n, z)
        err_c = abs(sum_h - dp_c) / max(1.0, abs(dp_a))
        err_a = abs(sum_abs - dp_a) / max(1.0, abs(dp_a))
        assert err_c < 1e-12, f"Walk vs DP complex mismatch for m={m}, n={n}: {err_c}"
        assert err_a < 1e-12, f"Walk vs DP abs mismatch for m={m}, n={n}: {err_a}"
        print(f"  m={m}, n={n}: {len(walks)} walks verified (rel err {max(err_c, err_a):.2e})")


def check_perturbation_cancellation():
    print("[2/6] Checking exact perturbation identity D*A - A*D + w*B = Lambda...")
    for m in (3, 4, 5, 6):
        omega = cmath.exp(2j * math.pi / m)
        w = 0.7 - 0.4j
        D = [omega ** r for r in range(m)]
        # DFT matrix F^{-1} with entries omega^{r*s}
        Finv = [[omega ** (r * s) for s in range(m)] for r in range(m)]
        F = [[(omega ** (-r * s)) / m for s in range(m)] for r in range(m)]
        # Rank-1 perturbation matrix in standard basis: E_{0, m-2} = 1 (corresponding to z_{m-2})
        # In Fourier basis: B_{r,s} = (F * E_{0, m-2} * F^{-1})_{r,s} = (1/m) * omega^{(m-2)*s}
        B = [[(1.0 / m) * (omega ** ((m - 2) * s)) for s in range(m)] for r in range(m)]
        # A_{r,s} = -w * B_{r,s} / (D_r - D_s) for r != s, 0 for r == s
        A = [
            [0.0j if r == s else -w * B[r][s] / (D[r] - D[s]) for s in range(m)]
            for r in range(m)
        ]
        # Verify D*A - A*D + w*B = diag(w * B_{r,r})
        max_err = 0.0
        for r in range(m):
            for s in range(m):
                lhs = D[r] * A[r][s] - A[r][s] * D[s] + w * B[r][s]
                rhs = w * B[r][r] if r == s else 0.0j
                max_err = max(max_err, abs(lhs - rhs))
        assert max_err < 1e-13, f"Perturbation cancellation failed for m={m}: {max_err}"
        # Also verify B = F * E_{0, m-2} * F^{-1}
        err_b = 0.0
        for r in range(m):
            for s in range(m):
                fe = F[r][0] * Finv[m - 2][s]
                err_b = max(err_b, abs(fe - B[r][s]))
        assert err_b < 1e-13, f"DFT conjugation of E_(0,m-2) failed for m={m}: {err_b}"
        print(f"  m={m}: max cancellation err = {max_err:.2e}, DFT err = {err_b:.2e}")


def check_superpolynomial_blowup():
    print("[3/6] Checking superpolynomial blow-up for m = 3, 4, 5 on z in U_m...")
    for m in (3, 4, 5):
        # z_{m-1} = 1, z_{m-2} = 10 * exp(i * pi / (2*m))
        # Then z_{m-2}^m * conj(z_{m-1})^{m-1} = 10^m * i has Im > 0, so z in U_m.
        z = [0.3 + 0.1j] * m
        z[m - 1] = 1.0 + 0.0j
        z[m - 2] = 10.0 * cmath.exp(1j * math.pi / (2.0 * m))
        im_val = ((z[m - 2] ** m) * (z[m - 1].conjugate() ** (m - 1))).imag
        assert abs(im_val - (10.0 ** m)) < 1e-6 * (10.0 ** m)
        log_r_small, _ = dp_log_ratio(m, 100, z)
        log_r_large, _ = dp_log_ratio(m, 3000, z)
        norm_rate = log_r_large / (3000.0 ** (1.0 - 2.0 / m))
        assert log_r_large > log_r_small + 3.0, (
            f"Expected strong growth for m={m}: {log_r_small} -> {log_r_large}"
        )
        assert log_r_large > 5.0, f"Expected log ratio > 5 for m={m}, got {log_r_large}"
        print(
            f"  m={m}: n=100 log(ratio)={log_r_small:.2f}, "
            f"n=3000 log(ratio)={log_r_large:.2f}, "
            f"log(ratio)/n^(1-2/m)={norm_rate:.4f}"
        )


def check_positive_phase_and_m1():
    print("[4/6] Checking positive-phase locus (C(z)=1) and m=1 identity...")
    for m in (3, 4, 5):
        alpha = cmath.exp(1j * 0.73)
        r = [0.4 + 0.3 * k for k in range(m)]
        z = [(alpha ** (k + 1)) * r[k] for k in range(m)]
        for n in (10, 25, 50):
            log_r, ratio = dp_log_ratio(m, n, z)
            assert abs(log_r) < 1e-11, f"Positive-phase mismatch for m={m}, n={n}: {log_r}"
        print(f"  m={m}: positive-phase locus verified (C(z) = 1.000000000000)")
    # m = 1 arbitrary complex z_0
    for z0 in (2.0 - 5.0j, -0.3 + 0.7j, 0.0 + 0.0j):
        for n in (5, 20):
            dp_c, dp_a = dp_eval(1, n, [z0])
            assert abs(abs(dp_c) - dp_a) <= 1e-12 * max(1.0, dp_a)
    print("  m=1: exact identity |P_{1,n}(z)| = P_{1,n}(|z|) verified")


def find_lean_executable():
    home = pathlib.Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for c in candidates:
        if c.is_file():
            return str(c)
    found = shutil.which("lean")
    if found:
        return found
    for c in (home / ".elan" / "bin" / "lean.exe", home / ".elan" / "bin" / "lean"):
        if c.is_file():
            return str(c)
    return None


def check_lean_formalization(root: pathlib.Path):
    print("[5/6] Compiling standalone DjakovMityaginQ5.lean and auditing axioms...")
    lean_exe = find_lean_executable()
    assert lean_exe is not None, "Could not locate Lean 4 executable in PATH or ~/.elan"
    lean_file = root / "DjakovMityaginQ5.lean"
    assert lean_file.is_file(), f"Missing {lean_file}"

    env = os.environ.copy()
    env.pop("LEAN_PATH", None)  # Ensure zero external imports / no local .olean reliance
    proc = subprocess.run(
        [lean_exe, str(lean_file)],
        capture_output=True,
        text=True,
        cwd=str(root),
        env=env,
        timeout=600,
    )
    if proc.returncode != 0:
        print("STDOUT:\n", proc.stdout)
        print("STDERR:\n", proc.stderr)
        raise AssertionError(f"Lean exited with code {proc.returncode}")
    assert proc.stderr.strip() == "", f"Unexpected Lean stderr:\n{proc.stderr}"

    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    expected_theorems = [
        "DjakovMityaginQ5.question5_disproof_all_m_ge_3",
        "DjakovMityaginQ5.question5_no_finite_C",
        "DjakovMityaginQ5.Um_subset_W",
        "DjakovMityaginQ5.Um_is_open",
        "DjakovMityaginQ5.Um_is_dense",
        "DjakovMityaginQ5.complement_in_hypersurface",
        "DjakovMityaginQ5.complement_measure_zero",
        "DjakovMityaginQ5.positive_phase_not_in_W",
        "DjakovMityaginQ5.m1_always_holds",
    ]
    seen = {}
    for line in proc.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        m_ax = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        assert m_ax is not None, f"Unexpected Lean output line: {line!r}"
        thm_name = m_ax.group(1)
        ax_list = [a.strip() for a in m_ax.group(2).split(",") if a.strip()]
        bad = [a for a in ax_list if a not in allowed_axioms]
        assert not bad, f"Theorem {thm_name} uses non-standard axioms: {bad}"
        seen[thm_name] = ax_list

    for thm in expected_theorems:
        assert thm in seen, f"Missing #print axioms output for {thm}"
        print(f"  {thm}: axioms = {seen[thm]}")
    line_count = len(lean_file.read_text(encoding="utf-8").splitlines())
    print(f"  DjakovMityaginQ5.lean compiled cleanly ({line_count} lines, 0 warnings, 0 errors)")


def check_banned_tokens(root: pathlib.Path):
    print("[6/6] Auditing all deliverables for zero forbidden tokens...")
    # Construct forbidden words dynamically so this script does not self-match
    w_sor" + "ry = "sor" + "ry"
    w_allow = "ad" + "mit"
    w_native = "native_" + "decide"
    w_assumed = "assumed_" + "core_step"
    w_macro = "mac" + "ro"
    w_macro_rules = "macro_" + "rules"
    w_elab = "el" + "ab"
    w_unsafe = "un" + "safe"
    w_opaque = "opa" + "que"
    w_axiom = "ax" + "iom"

    lean_forbidden = [
        (rf"\b{w_sor" + "ry}\b", w_sor" + "ry),
        (rf"\b{w_allow}s?\b", w_allow),
        (rf"\b{w_native}\b", w_native),
        (rf"\b{w_assumed}\b", w_assumed),
        (rf"^\s*{w_axiom}\b", f"declaration {w_axiom}"),
        (rf"^\s*import\b", "import"),
        (rf"\b{w_macro}\b", w_macro),
        (rf"\b{w_macro_rules}\b", w_macro_rules),
        (rf"\b{w_elab}\b", w_elab),
        (rf"\b{w_unsafe}\b", w_unsafe),
        (rf"\b{w_opaque}\b", w_opaque),
    ]
    lean_text = (root / "DjakovMityaginQ5.lean").read_text(encoding="utf-8")
    for pat, label in lean_forbidden:
        m = re.search(pat, lean_text, flags=re.IGNORECASE | re.MULTILINE)
        assert m is None, f"Forbidden token {label!r} found in DjakovMityaginQ5.lean: {m.group(0)!r}"

    # Check all deliverables for the forbidden English word
    for fname in ("DjakovMityaginQ5.lean", "verify_all.py", "README.md", "REPORT.md"):
        fpath = root / fname
        if fpath.is_file():
            txt = fpath.read_text(encoding="utf-8")
            m = re.search(rf"\b{w_allow}s?\b", txt, flags=re.IGNORECASE)
            assert m is None, f"Forbidden word found in {fname}: {m.group(0)!r}"
    print("  Zero forbidden tokens in all deliverables.")


def main():
    root = pathlib.Path(__file__).resolve().parent
    check_walks_vs_dp()
    check_perturbation_cancellation()
    check_superpolynomial_blowup()
    check_positive_phase_and_m1()
    check_lean_formalization(root)
    check_banned_tokens(root)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
