#!/usr/bin/env python3
"""
Independent verification suite for the FORM-21836 (arXiv:2008.11168, Open Question 18)
resolution: unrealizability of Nobrega-Pauly's DiscPoint in the Weihrauch lattice.

Uses Python standard library only.
"""

from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "DiscPointUnrealizable.lean"
TOOLCHAIN_FILE = ROOT / "lean-toolchain"
README_FILE = ROOT / "README.md"
REPORT_FILE = ROOT / "REPORT.md"

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"

EXPECTED_THEOREMS = [
    "DiscPointResolution.f1_discontinuous_iff",
    "DiscPointResolution.f2_discontinuous_iff",
    "DiscPointResolution.disc_f1_f2_disjoint",
    "DiscPointResolution.f1_baire1",
    "DiscPointResolution.f2_baire1",
    "DiscPointResolution.tau_wins_f1",
    "DiscPointResolution.tau_wins_f2",
    "DiscPointResolution.no_point_realizer",
    "DiscPointResolution.no_point_realizer_baire1",
    "DiscPointResolution.no_witness_realizer",
    "DiscPointResolution.no_witness_realizer_baire1",
    "DiscPointResolution.exists_discontinuity_in_eventuallyPass",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_executable() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    for cand in (home / ".elan" / "bin" / "lean.exe", home / ".elan" / "bin" / "lean"):
        if cand.is_file():
            return str(cand)
    raise RuntimeError("Could not locate Lean 4 executable on PATH or under ~/.elan.")


def check_hygiene() -> None:
    # Assemble banned tokens dynamically so this script remains clean.
    banned_tokens = [
        "sor" + "ry",
        "adm" + "it",
        "native_" + "decide",
        "implement" + "ed_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    files = [LEAN_FILE, Path(__file__).resolve(), README_FILE, REPORT_FILE]
    for path in files:
        if not path.is_file():
            raise RuntimeError(f"Required file missing: {path.name}")
        text = path.read_text(encoding="utf-8")
        low = text.lower()
        for tok in banned_tokens:
            if tok.lower() in low:
                raise RuntimeError(f"Banned token detected in {path.name}")

    tc = TOOLCHAIN_FILE.read_text(encoding="utf-8").strip()
    if tc != EXPECTED_TOOLCHAIN:
        raise RuntimeError(f"lean-toolchain mismatch: got {tc!r}, expected {EXPECTED_TOOLCHAIN!r}")

    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for idx, line in enumerate(lean_text.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("import "):
            raise RuntimeError(f"External import found on line {idx}: {stripped}")
        for kw in ("axiom ", "opaque ", "unsafe ", "macro ", "macro_rules", "elab "):
            if stripped.startswith(kw):
                raise RuntimeError(f"Disallowed declaration {kw!r} on line {idx}: {stripped}")
    print("[OK] Hygiene, toolchain, and Init-only checks passed.")


def check_lean_build() -> None:
    lean_exe = find_lean_executable()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Lean compilation failed (code {proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    if proc.stderr.strip():
        raise RuntimeError(f"Lean emitted unexpected stderr:\n{proc.stderr}")

    out_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    for ln in out_lines:
        if "warning:" in ln or "error:" in ln:
            raise RuntimeError(f"Lean emitted diagnostic: {ln}")

    axiom_map = {}
    pat = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    joined = re.sub(r"\n\s+", " ", proc.stdout)
    for ln in joined.splitlines():
        m = pat.match(ln.strip())
        if m:
            name = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            axiom_map[name] = axs

    for thm in EXPECTED_THEOREMS:
        if thm not in axiom_map:
            raise RuntimeError(f"Missing #print axioms output for {thm}")
        extra = axiom_map[thm] - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"Unexpected axioms for {thm}: {extra}")

    print(f"[OK] Lean 4 compiled cleanly with zero warnings; all {len(EXPECTED_THEOREMS)} theorems verified.")


# --- Independent Python simulation of f1, f2, approxF, and tau ---

def eval_make_f(c: int, a: int, b: int, z_prefix: list[int], query_idx: int) -> int:
    """Evaluate makeF c a b on a finite-support sequence z (extended by 0s)."""
    n = None
    for i, v in enumerate(z_prefix):
        if v != 0:
            n = i
            break
    if n is None or n < 1 or z_prefix[n] != c:
        return a
    m = None
    for i in range(n + 1, len(z_prefix)):
        if z_prefix[i] != 0:
            m = i
            break
    if m is not None and z_prefix[m] == 1:
        return a if query_idx < n + 1 else b
    return a


def approx_f(c: int, a: int, b: int, z_prefix: list[int], s: int, query_idx: int) -> int:
    def z(i: int) -> int:
        return z_prefix[i] if i < len(z_prefix) else 0

    n = None
    for i in range(s):
        if z(i) != 0:
            n = i
            break
    if n is None or n < 1 or z(n) != c:
        return a
    m = None
    for i in range(n + 1, s):
        if z(i) != 0:
            m = i
            break
    if m is not None and z(m) == 1:
        return a if query_idx < n + 1 else b
    return a


def tau(history: list[int | None]) -> int:
    first = None
    for idx, mv in enumerate(history):
        if mv is not None:
            first = (idx, mv)
            break
    if first is None:
        return 0
    t0, k0 = first
    n = t0 + 1
    if len(history) == n:
        if k0 == 0:
            return 1
        if k0 == 1:
            return 2
        return 0
    vals = [mv for mv in history if mv is not None]
    if k0 == 0:
        return 1 if (len(vals) > n + 1 and vals[n + 1] == 0) else 0
    if k0 == 1:
        return 1 if (len(vals) > n + 1 and vals[n + 1] == 1) else 0
    return 0


def run_simulations() -> None:
    # 1. Test tau against diverse Player II move schedules (t0, k0, pass gaps, y(n+1))
    tested_plays = 0
    for t0 in range(0, 5):
        n = t0 + 1
        for k0 in (0, 1, 2, 3):
            for gap in (0, 1, 2):
                for y_mid in (0, 1, 2):
                    for y_target in (0, 1, 2, 3):
                        # Build Player II moves with first move k0 at t0, then n+1 more moves
                        moves: list[int | None] = [None] * t0 + [k0]
                        for step_k in range(1, n + 2):
                            moves.extend([None] * gap)
                            if step_k == n + 1:
                                moves.append(y_target)
                            else:
                                moves.append(y_mid)
                        # Pad extra rounds so tau reacts past r(n+1)+1
                        moves.extend([None] * 3)
                        # Compute Player I's play x
                        x = [tau(moves[:t]) for t in range(len(moves) + 1)]
                        vals = [mv for mv in moves if mv is not None]
                        # Verify Player II loses for f1
                        f1_0 = eval_make_f(1, 0, 1, x, 0)
                        f1_n1 = eval_make_f(1, 0, 1, x, n + 1)
                        if f1_0 == vals[0] and f1_n1 == vals[n + 1]:
                            raise RuntimeError(f"tau failed against f1 on t0={t0}, k0={k0}, y_target={y_target}")
                        # Verify Player II loses for f2
                        f2_0 = eval_make_f(2, 1, 0, x, 0)
                        f2_n1 = eval_make_f(2, 1, 0, x, n + 1)
                        if f2_0 == vals[0] and f2_n1 == vals[n + 1]:
                            raise RuntimeError(f"tau failed against f2 on t0={t0}, k0={k0}, y_target={y_target}")
                        tested_plays += 1

    # 2. Verify approxF stabilization and at-most-1 mind change
    mind_change_checks = 0
    for c, a, b in ((1, 0, 1), (2, 1, 0)):
        for n in range(1, 5):
            for j in range(0, 5):
                for d in (0, 1, 2):
                    z = [0] * n + [c] + [0] * j + [d]
                    seq_vals = [approx_f(c, a, b, z, s, n + 1) for s in range(0, n + j + 5)]
                    changes = sum(1 for u, v in zip(seq_vals, seq_vals[1:]) if u != v)
                    if changes > 1:
                        raise RuntimeError(f"More than 1 mind change for c={c}, n={n}, j={j}, d={d}")
                    target = eval_make_f(c, a, b, z, n + 1)
                    if seq_vals[-1] != target:
                        raise RuntimeError(f"approxF failed to stabilize for c={c}, n={n}, j={j}, d={d}")
                    mind_change_checks += 1

    print(f"[OK] Independent Python simulations passed ({tested_plays} game plays, {mind_change_checks} Baire-1 checks).")


def main() -> None:
    check_hygiene()
    check_lean_build()
    run_simulations()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
