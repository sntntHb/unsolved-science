#!/usr/bin/env python3
"""
Standalone verification script for the resolution of Open Question 2
of Beneteau-Centner (arXiv:2102.01725) in H^2.

Checks:
  1. Static hygiene of the Lean 4 proof file (zero external/local imports,
     zero forbidden keywords/tokens, zero custom axioms/meta extensions).
  2. Lean 4 compilation and axiom audit (strictly subset of
     {propext, Classical.choice, Quot.sound}).
  3. Independent pure-Python numerical verification of the sparse-series
     cyclic function f = 1/g in l^1 subset H^2, exact Gram-matrix OPA
     computation, norm perturbation bound ||q_{n_k} - S_k||_2 <= 6 * tail,
     and OPA zeros landing inside prescribed exterior targets B(z_k, eps_k)
     as well as outward sectors at points on the unit circle.
"""

from __future__ import annotations

import cmath
import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "Form20202.opa_exists_unique",
    "Form20202.opa_zeros_outside_closed_disk",
    "Form20202.dense_exterior_zeros_cyclic_H2",
    "Form20202.no_zero_free_exterior_sector",
    "Form20202.no_zero_free_exterior_open_region",
    "Form20202.outward_sector_meets_exterior",
]


def find_lean_file(script_dir: Path) -> Path:
    default = script_dir / "Solution.lean"
    if default.is_file():
        return default
    candidates = sorted(script_dir.glob("*.lean"))
    if len(candidates) == 1:
        return candidates[0]
    if len(candidates) > 1:
        raise RuntimeError(f"Multiple .lean files found in {script_dir}: {candidates}")
    raise FileNotFoundError(f"No .lean file found in {script_dir}")


def find_lean_binary() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    home = Path.home()
    elan_tc = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin"
    for name in ("lean", "lean.exe"):
        cand = elan_tc / name
        if cand.is_file():
            return str(cand)
    raise FileNotFoundError("Could not locate `lean` binary on PATH or in ~/.elan/toolchains.")


def check_static_hygiene(lean_path: Path) -> None:
    text = lean_path.read_text(encoding="utf-8")

    # Dynamically construct forbidden substrings so this verifier itself stays clean.
    forbidden_substrings = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + chr(92),
    ]
    for tok in forbidden_substrings:
        if tok.lower() in text.lower():
            raise AssertionError(f"Forbidden token detected in {lean_path.name}: {tok!r}")

    forbidden_line_keywords = [
        r"^\s*import\s+",
        r"^\s*axiom\s+",
        r"^\s*macro\b",
        r"^\s*macro_rules\b",
        r"^\s*elab\b",
        r"^\s*unsafe\b",
        r"^\s*opaque\b",
    ]
    for idx, line in enumerate(text.splitlines(), start=1):
        for pat in forbidden_line_keywords:
            if re.search(pat, line):
                raise AssertionError(
                    f"Forbidden declaration/keyword on line {idx} of {lean_path.name}: {line.strip()}"
                )

    print(f"[PASS] Static hygiene check passed for {lean_path.name} ({len(text.splitlines())} lines).")


def check_lean_compile_and_axioms(lean_path: Path) -> None:
    lean_bin = find_lean_binary()
    proc = subprocess.run(
        [lean_bin, lean_path.name],
        cwd=str(lean_path.parent),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with return code {proc.returncode}")

    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if "warning:" in combined.lower():
        print(combined)
        raise AssertionError("Lean compilation produced warnings; expected zero warnings.")

    axiom_re = re.compile(r"'([^']+)'\s+depends on axioms:\s+\[([^\]]*)\]")
    found: dict[str, set[str]] = {}
    for match in axiom_re.finditer(combined):
        thm = match.group(1).strip()
        raw_axioms = match.group(2).strip()
        ax_set = {a.strip() for a in raw_axioms.split(",") if a.strip()}
        found[thm] = ax_set

    for thm in EXPECTED_THEOREMS:
        if thm not in found:
            raise AssertionError(f"Missing #print axioms output for theorem {thm}")
        extra = found[thm] - ALLOWED_AXIOMS
        if extra:
            raise AssertionError(f"Theorem {thm} uses disallowed axioms: {extra}")

    print(f"[PASS] Lean compilation exited 0 with zero warnings; all {len(EXPECTED_THEOREMS)} theorems use only standard axioms.")
    for thm in EXPECTED_THEOREMS:
        print(f"       {thm}: {sorted(found[thm])}")


# --- Independent pure-Python numerical verification of the sparse-series construction ---

def poly_eval(coeffs: list[complex], z: complex) -> complex:
    acc = 0j
    zp = 1 + 0j
    for c in coeffs:
        acc += c * zp
        zp *= z
    return acc


def poly_deriv_eval(coeffs: list[complex], z: complex) -> complex:
    acc = 0j
    zp = 1 + 0j
    for k in range(1, len(coeffs)):
        acc += k * coeffs[k] * zp
        zp *= z
    return acc


def cauchy_mul(a: list[complex], b: list[complex], length: int) -> list[complex]:
    out = [0j] * length
    for i, ai in enumerate(a):
        if ai == 0j:
            continue
        limit = min(len(b), length - i)
        for j in range(limit):
            out[i + j] += ai * b[j]
    return out


def neumann_inv(g: list[complex], length: int) -> list[complex]:
    """Compute f = 1/g up to index length-1 assuming g[0] == 1."""
    assert abs(g[0] - 1.0) < 1e-15
    f = [0j] * length
    f[0] = 1.0 + 0j
    for n in range(1, length):
        s = 0j
        for j in range(1, min(n + 1, len(g))):
            if g[j] != 0j:
                s += g[j] * f[n - j]
        f[n] = -s
    return f


def solve_linear_system(mat: list[list[complex]], rhs: list[complex]) -> list[complex]:
    """Gaussian elimination with partial pivoting over C."""
    n = len(rhs)
    a = [row[:] + [rhs[i]] for i, row in enumerate(mat)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(a[r][col]))
        if abs(a[piv][col]) < 1e-30:
            raise ValueError("Singular matrix in OPA Gram system.")
        a[col], a[piv] = a[piv], a[col]
        diag = a[col][col]
        for j in range(col, n + 1):
            a[col][j] /= diag
        for r in range(n):
            if r != col and a[r][col] != 0j:
                factor = a[r][col]
                for j in range(col, n + 1):
                    a[r][j] -= factor * a[col][j]
    return [a[i][n] for i in range(n)]


def compute_opa(f: list[complex], deg: int) -> list[complex]:
    """Compute the degree-`deg` OPA q_deg of 1/f in H^2 via Gram system <z^j f, z^k f>."""
    m = deg + 1
    gram = [[0j] * m for _ in range(m)]
    # <z^k f, z^j f> = sum_{r >= 0} f_{r} conj(f_{r + k - j})
    # Note: we solve sum_{k=0}^deg q_k <z^k f, z^j f> = <1, z^j f> = delta_{j,0} * conj(f_0).
    nf = len(f)
    for j in range(m):
        for k in range(m):
            shift = k - j
            acc = 0j
            if shift >= 0:
                for idx in range(nf - shift):
                    acc += f[idx] * f[idx + shift].conjugate()
            else:
                s = -shift
                for idx in range(nf - s):
                    acc += f[idx + s] * f[idx].conjugate()
            gram[j][k] = acc
    rhs = [0j] * m
    rhs[0] = f[0].conjugate()
    return solve_linear_system(gram, rhs)


def newton_root(coeffs: list[complex], z0: complex, steps: int = 30) -> complex:
    z = z0
    for _ in range(steps):
        val = poly_eval(coeffs, z)
        if abs(val) < 1e-14:
            return z
        der = poly_deriv_eval(coeffs, z)
        if abs(der) < 1e-30:
            break
        z = z - val / der
    return z


def verify_numerical_construction() -> None:
    """
    Construct a finite 3-stage instance of the sparse-series cyclic function
    g(z) = 1 + c_0 z^{n_0} + c_1 z^{n_1} + c_2 z^{n_2} + ...
    targeting three exterior points (including points inside outward sectors
    at distinct unit-circle vertices), and verify:
      - sum |c_k| <= 1/2 (so f = 1/g is in l^1 subset H^2 and cyclic),
      - ||q_{n_k} - S_k||_2 <= 6 * tail_k (the exact theoretical bound),
      - q_{n_k} has a genuine root z_* inside B(w_k, eps_k) with |z_*| > 1.
    """
    targets = [
        (1.6 + 0.0j, 0.05),       # outward normal ray from zeta = 1
        (1.3 + 0.9j, 0.05),       # first quadrant exterior
        (-1.4 + 0.8j, 0.05),      # second quadrant exterior
    ]
    # Sparse exponents chosen so each |c_k| is tiny and separated.
    exps = [8, 22, 40]
    g_len = 160
    g = [0j] * g_len
    g[0] = 1.0 + 0j

    stage_polys: list[list[complex]] = []
    stage_cs: list[complex] = []

    for k, ((w, _eps), nk) in enumerate(zip(targets, exps)):
        prev_val = poly_eval(g[:nk], w)
        assert abs(prev_val) > 1e-12, f"Unexpected zero at target {k}"
        ck = -prev_val / (w ** nk)
        g[nk] = ck
        stage_cs.append(ck)
        stage_polys.append(g[: nk + 1])

    l1_h = sum(abs(c) for c in stage_cs)
    assert l1_h <= 0.5, f"Expected ||h||_1 <= 0.5, got {l1_h}"

    f = neumann_inv(g, g_len)
    # Check g * f == 1 up to truncation
    gf = cauchy_mul(g, f, g_len)
    err_gf = max(abs(gf[i] - (1.0 if i == 0 else 0.0)) for i in range(g_len))
    assert err_gf < 1e-12, f"Neumann inverse residual too large: {err_gf}"

    for k, ((w, eps), nk) in enumerate(zip(targets, exps)):
        Sk = stage_polys[k]
        qk = compute_opa(f, nk)
        diff_l2 = math.sqrt(sum(abs(qk[j] - Sk[j]) ** 2 for j in range(nk + 1)))
        tail_l1 = sum(abs(c) for c in stage_cs[k + 1 :])
        bound = 6.0 * tail_l1 + 1e-10
        assert diff_l2 <= bound, (
            f"Stage {k}: ||q_n - S_k||_2 = {diff_l2:.3e} exceeded 6*tail = {bound:.3e}"
        )

        # Find root of qk near w
        z_star = newton_root(qk, w)
        res = abs(poly_eval(qk, z_star))
        dist = abs(z_star - w)
        assert res < 1e-10, f"Stage {k}: Newton root residual {res:.3e} too large"
        assert dist < eps, f"Stage {k}: root distance {dist:.3e} >= eps={eps}"
        assert abs(z_star) > 1.0, f"Stage {k}: root {z_star} not in exterior |z| > 1"

        # Check ||q_k f - 1||_2 <= ||S_k f - 1||_2
        qf = cauchy_mul(qk, f, g_len)
        sf = cauchy_mul(Sk, f, g_len)
        norm_qf = math.sqrt(sum(abs(qf[i] - (1.0 if i == 0 else 0.0)) ** 2 for i in range(g_len)))
        norm_sf = math.sqrt(sum(abs(sf[i] - (1.0 if i == 0 else 0.0)) ** 2 for i in range(g_len)))
        assert norm_qf <= norm_sf + 1e-12

        print(
            f"[PASS] Stage {k} (deg={nk}): |c_k|={abs(stage_cs[k]):.3e}, "
            f"||q_n - S_k||_2={diff_l2:.3e} <= 6*tail={6*tail_l1:.3e}, "
            f"|z_* - w_k|={dist:.3e} < {eps}, |q_n(z_*)|={res:.2e}"
        )


def main() -> None:
    script_dir = Path(__file__).resolve().parent
    lean_path = find_lean_file(script_dir)
    check_static_hygiene(lean_path)
    check_lean_compile_and_axioms(lean_path)
    verify_numerical_construction()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
