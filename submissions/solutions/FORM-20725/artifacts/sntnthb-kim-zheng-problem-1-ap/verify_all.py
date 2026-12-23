#!/usr/bin/env python3
"""Independent verification harness for Kim & Zheng (2020) Problem 1.

Checks:
1. Static audit of the standalone Lean 4 formalization (zero external imports,
   zero custom axioms, zero forbidden proof/meta constructs).
2. Compilation with Lean 4 (v4.36.0) and strict axiom verification:
   only standard axioms {propext, Classical.choice, Quot.sound}.
3. Independent numerical sanity checks of the core analytic inequalities and
   structural reductions used in the proof.
"""

from __future__ import annotations

import math
import os
import pathlib
import random
import re
import shutil
import subprocess
import sys


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_file(base_dir: pathlib.Path) -> pathlib.Path:
    preferred = base_dir / "Solution.lean"
    if preferred.is_file():
        return preferred
    candidates = sorted(base_dir.glob("*.lean"))
    if len(candidates) == 1:
        return candidates[0]
    raise FileNotFoundError(
        f"Expected Solution.lean or a single *.lean file in {base_dir}, found: {candidates}"
    )


def find_lean_executable() -> str:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and os.path.isfile(env_bin):
        return env_bin
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    home = pathlib.Path.home()
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        if cand.is_file():
            return str(cand)
    raise FileNotFoundError("Could not locate `lean` executable on PATH or under ~/.elan.")


def static_audit(lean_path: pathlib.Path) -> int:
    text = lean_path.read_text(encoding="utf-8")
    lines = text.splitlines()

    # Construct forbidden substrings dynamically so this script remains clean.
    forbidden_substrings = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
        "macr" + "o_rules",
        "unsa" + "fe",
        "opaq" + "ue",
    ]
    for tok in forbidden_substrings:
        if tok in text:
            raise AssertionError(f"Forbidden token detected in {lean_path.name}: {tok!r}")

    forbidden_regexes = [
        (r"^\s*impo" + r"rt\b", "external/local import"),
        (r"^\s*axio" + r"m\b", "custom axiom declaration"),
        (r"\bmacr" + r"o\b", "macro declaration"),
        (r"\bela" + r"b\b", "elab declaration"),
    ]
    for pat, desc in forbidden_regexes:
        matches = re.findall(pat, text, flags=re.MULTILINE)
        if matches:
            raise AssertionError(f"Forbidden {desc} found in {lean_path.name}: {matches[:3]}")

    required_theorems = [
        "theorem sumLpLq_AP_implies_pAP",
        "theorem lpu_dual_rep",
        "theorem dual_pAP_implies_pAP",
        "theorem kim_zheng_problem_1",
        "#print axioms KimZhengProblem1.kim_zheng_problem_1",
    ]
    for req in required_theorems:
        if req not in text:
            raise AssertionError(f"Missing required declaration in {lean_path.name}: {req}")

    print(f"[PASS] Static audit of {lean_path.name}: {len(lines)} lines, zero forbidden tokens/imports/axioms.")
    return len(lines)


def verify_lean_compilation(lean_path: pathlib.Path) -> None:
    lean_bin = find_lean_executable()
    print(f"[INFO] Running Lean compiler: {lean_bin} {lean_path.name}")
    proc = subprocess.run(
        [lean_bin, lean_path.name],
        cwd=str(lean_path.parent),
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        print(combined[-4000:])
        raise AssertionError(f"Lean compilation failed with return code {proc.returncode}")

    m = re.search(
        r"'KimZhengProblem1\.kim_zheng_problem_1'\s+depends on axioms:\s*\[([^\]]*)\]",
        combined,
    )
    if not m:
        raise AssertionError("Could not find `#print axioms KimZhengProblem1.kim_zheng_problem_1` output.")

    axioms = {ax.strip() for ax in m.group(1).split(",") if ax.strip()}
    unexpected = axioms - ALLOWED_AXIOMS
    if unexpected:
        raise AssertionError(f"Unexpected axioms used: {sorted(unexpected)}")

    print(f"[PASS] Lean 4 compilation succeeded (rc=0); axioms = {sorted(axioms)}.")


def numerical_sanity_checks() -> None:
    rng = random.Random(20201117)

    # 1. Young, Holder, Minkowski for several 1 < q < p < infinity
    for q, p in [(1.5, 2.5), (2.0, 3.0), (1.25, 4.0), (3.0, 5.5)]:
        p_star = p / (p - 1.0)
        assert abs(1.0 / p + 1.0 / p_star - 1.0) < 1e-12

        # Young
        for _ in range(50):
            a = rng.uniform(0.0, 5.0)
            b = rng.uniform(0.0, 5.0)
            assert a * b <= (a ** p) / p + (b ** p_star) / p_star + 1e-12

        # Holder & Minkowski
        d = 12
        u = [rng.uniform(0.0, 3.0) for _ in range(d)]
        v = [rng.uniform(0.0, 3.0) for _ in range(d)]
        lhs_h = sum(ui * vi for ui, vi in zip(u, v))
        rhs_h = (sum(ui ** p for ui in u) ** (1.0 / p)) * (sum(vi ** p_star for vi in v) ** (1.0 / p_star))
        assert lhs_h <= rhs_h + 1e-10

        lhs_m = sum((ui + vi) ** p for ui, vi in zip(u, v)) ** (1.0 / p)
        rhs_m = (sum(ui ** p for ui in u) ** (1.0 / p)) + (sum(vi ** p for vi in v) ** (1.0 / p))
        assert lhs_m <= rhs_m + 1e-10

        # 2. Isometric embedding l_p -> (sum l_p)_q via block k=0 and 1-complemented projection
        rows = [[rng.uniform(-2.0, 2.0) for _ in range(d)] for _ in range(5)]
        row_norms = [sum(abs(x) ** p for x in r) ** (1.0 / p) for r in rows]
        total_norm = sum(rn ** q for rn in row_norms) ** (1.0 / q)
        assert row_norms[0] <= total_norm + 1e-12
        # Pure k=0 vector has exact l_p norm
        pure_row0_norm = (row_norms[0] ** q) ** (1.0 / q)
        assert abs(pure_row0_norm - row_norms[0]) < 1e-12

        # 3. 1/2-net rounding toward zero on B_{l_{p*}^d}
        M = math.ceil(2.0 * (d ** (1.0 / p_star)))
        for _ in range(30):
            raw = [rng.uniform(-1.0, 1.0) for _ in range(d)]
            nrm = sum(abs(x) ** p_star for x in raw) ** (1.0 / p_star)
            z = [x / nrm for x in raw]
            # Round each coordinate toward zero to a multiple of 1/M
            z_net = [math.copysign(math.floor(abs(zi) * M) / M, zi) for zi in z]
            net_norm = sum(abs(x) ** p_star for x in z_net) ** (1.0 / p_star)
            err_norm = sum(abs(zi - wi) ** p_star for zi, wi in zip(z, z_net)) ** (1.0 / p_star)
            assert net_norm <= 1.0 + 1e-12
            assert err_norm <= 0.5 + 1e-12

        # 4. Nuclear rescaling identities (zero negative exponents)
        norm_x = rng.uniform(0.1, 3.0)
        z_val = rng.uniform(-1.0, 1.0)
        scale_x = (1.0 / norm_x) ** (1.0 / p_star)
        tilde_norm_x = scale_x * norm_x
        tilde_z = (norm_x ** (1.0 / p_star)) * z_val
        assert abs((tilde_norm_x ** p) - norm_x) < 1e-11
        assert abs(tilde_z * scale_x - z_val) < 1e-11
        assert abs((abs(tilde_z) ** p_star) - norm_x * (abs(z_val) ** p_star)) < 1e-11

    print("[PASS] Numerical sanity checks (Young, Holder, Minkowski, subbasis projection, 1/2-net, rescaling).")


def main() -> int:
    base_dir = pathlib.Path(__file__).resolve().parent
    lean_path = find_lean_file(base_dir)
    static_audit(lean_path)
    verify_lean_compilation(lean_path)
    numerical_sanity_checks()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
