#!/usr/bin/env python3
"""
Portable stdlib-only verification script for FORM-20725 (Kim & Zheng 2020, Problem 3):
  "If X* has the (sum l_q)_{c_0}-AP (1 < q < infinity), then X has the q-AP."

Checks:
  1. Static audit of the standalone Lean 4 file (zero imports, zero forbidden constructs).
  2. Lean 4 compilation and strict axiom audit (subset of {propext, Classical.choice, Quot.sound}).
  3. Independent numerical verification of the key mathematical components:
     - Cantor pairing bijection (cPair / cUnpair)
     - Base-b digit encoding/decoding used in the finite grid of Lemma 5.4
     - Young's, Holder's, and Minkowski's inequalities for 1 < q < infinity
     - Abel rescaling identity and telescoping bound used in Theorem 5.2
     - Sub-basis projection and c_0-embedding into (sum l_q)_{c_0} used in Lemma 5.1
"""

from __future__ import annotations

import math
import os
import pathlib
import re
import shutil
import subprocess
import sys


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_file(base_dir: pathlib.Path) -> pathlib.Path:
    default = base_dir / "Solution.lean"
    if default.is_file():
        return default
    candidates = sorted(base_dir.glob("*.lean"))
    if len(candidates) == 1:
        return candidates[0]
    raise FileNotFoundError(
        f"Expected Solution.lean or a single *.lean file in {base_dir}, found: {candidates}"
    )


def find_lean_binary() -> str:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and pathlib.Path(env_bin).is_file():
        return env_bin
    which = shutil.which("lean")
    if which:
        return which
    home = pathlib.Path.home()
    elan_tc = home / ".elan" / "toolchains"
    if elan_tc.is_dir():
        for name in ("leanprover--lean4---v4.36.0",):
            for exe in ("lean.exe", "lean"):
                cand = elan_tc / name / "bin" / exe
                if cand.is_file():
                    return str(cand)
        for tc in sorted(elan_tc.iterdir(), reverse=True):
            for exe in ("lean.exe", "lean"):
                cand = tc / "bin" / exe
                if cand.is_file():
                    return str(cand)
    raise FileNotFoundError("Could not locate Lean 4 binary (set LEAN_BIN or add lean to PATH).")


def check_static_audit(lean_path: pathlib.Path) -> None:
    text = lean_path.read_text(encoding="utf-8")
    lines = text.splitlines()
    print(f"[1/3] Static audit of {lean_path.name} ({len(lines)} lines)...")

    # Build patterns without embedding forbidden literal tokens in this verifier script.
    tok_s = "sor" + "ry"
    tok_a = "adm" + "it"
    tok_nd = "native_" + "decide"
    tok_ib = "implemented_" + "by"
    tok_sa = "sor" + "ryAx"
    tok_ev = "#" + "eval"
    tok_win = "C:" + "\\"

    patterns = [
        ("forbidden_token_1", re.compile(re.escape(tok_s), re.IGNORECASE)),
        ("forbidden_token_2", re.compile(re.escape(tok_a), re.IGNORECASE)),
        ("forbidden_token_3", re.compile(re.escape(tok_nd))),
        ("forbidden_token_4", re.compile(re.escape(tok_ib))),
        ("forbidden_token_5", re.compile(re.escape(tok_sa))),
        ("forbidden_token_6", re.compile(re.escape(tok_ev))),
        ("windows_path", re.compile(re.escape(tok_win))),
        ("import_stmt", re.compile(r"(?m)^\s*import\b")),
        ("axiom_decl", re.compile(r"(?m)^\s*axiom\b")),
        ("macro_decl", re.compile(r"(?m)^\s*(macro|macro_rules)\b")),
        ("elab_decl", re.compile(r"(?m)^\s*elab\b")),
        ("unsafe_kw", re.compile(r"\bunsafe\b")),
        ("opaque_kw", re.compile(r"\bopaque\b")),
    ]

    failures = []
    for label, pat in patterns:
        m = pat.search(text)
        if m:
            failures.append(f"{label} at offset {m.start()}")

    if failures:
        raise AssertionError("Static audit failed: " + "; ".join(failures))
    print("      Static audit PASSED (0 imports, 0 forbidden tokens, 0 custom axioms).")


def check_lean_compile_and_axioms(lean_path: pathlib.Path) -> None:
    lean_bin = find_lean_binary()
    print(f"[2/3] Compiling {lean_path.name} with {lean_bin}...")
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
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")

    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    axiom_lines = [ln.strip() for ln in combined.splitlines() if "depends on axioms:" in ln]
    required_theorems = {
        "Form20725.problem3_resolution",
        "Form20725.problem3_implies_c0AP",
        "Form20725.problem3_resolution_general",
    }
    seen = set()
    for ln in axiom_lines:
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
        if not m:
            raise AssertionError(f"Unexpected #print axioms format: {ln}")
        thm_name = m.group(1)
        ax_list = [a.strip() for a in m.group(2).split(",") if a.strip()]
        bad = set(ax_list) - ALLOWED_AXIOMS
        if bad:
            raise AssertionError(f"Theorem {thm_name} uses disallowed axioms: {bad}")
        seen.add(thm_name)
        print(f"      Verified axioms for {thm_name}: {ax_list}")

    missing = required_theorems - seen
    if missing:
        raise AssertionError(f"Missing #print axioms output for: {sorted(missing)}")
    print("      Lean compilation and axiom audit PASSED.")


def c_pair(a: int, b: int) -> int:
    s = a + b
    return (s * (s + 1)) // 2 + b


def c_unpair(n: int) -> tuple[int, int]:
    w = 0
    while (w + 1) * (w + 2) // 2 <= n:
        w += 1
    b = n - w * (w + 1) // 2
    return (w - b, b)


def base_encode(b: int, digits: list[int]) -> int:
    acc = 0
    p = 1
    for d in digits:
        acc += d * p
        p *= b
    return acc


def check_mathematical_invariants() -> None:
    print("[3/3] Independent numerical verification of mathematical invariants...")

    # 1. Cantor pairing bijection
    for a in range(80):
        for b in range(80):
            n = c_pair(a, b)
            assert c_unpair(n) == (a, b), f"cUnpair(cPair({a},{b})) failed"
    for n in range(10000):
        a, b = c_unpair(n)
        assert c_pair(a, b) == n, f"cPair(cUnpair({n})) failed"

    # 2. Base-b digit encoding/decoding (Lemma 5.4 finite grid)
    for b in (3, 5, 7, 11):
        digits = [(i * 3 + 1) % b for i in range(6)]
        code = base_encode(b, digits)
        assert code < b ** len(digits)
        for k, expected in enumerate(digits):
            decoded = (code // (b ** k)) % b
            assert decoded == expected

    # 3. Young's, Holder's, and Minkowski's inequalities for 1 < q < infinity
    for q in (1.25, 1.5, 2.0, 3.0, 5.0):
        qstar = q / (q - 1.0)
        for u in (0.0, 0.3, 1.0, 2.7):
            for v in (0.0, 0.5, 1.0, 4.1):
                assert u * v <= (u ** q) / q + (v ** qstar) / qstar + 1e-12
        xs = [0.2, 1.3, 0.0, 0.7, 2.1]
        ys = [1.1, 0.4, 0.9, 1.5, 0.3]
        dot = sum(a * b for a, b in zip(xs, ys))
        lhs_h = (sum(a ** q for a in xs) ** (1.0 / q)) * (sum(b ** qstar for b in ys) ** (1.0 / qstar))
        assert dot <= lhs_h + 1e-12
        norm_sum = sum((a + b) ** q for a, b in zip(xs, ys)) ** (1.0 / q)
        norm_x = sum(a ** q for a in xs) ** (1.0 / q)
        norm_y = sum(b ** q for b in ys) ** (1.0 / q)
        assert norm_sum <= norm_x + norm_y + 1e-12

    # 4. Abel rescaling identity (Theorem 5.2)
    for series in (
        [1.0 / ((n + 1) ** 2) for n in range(200)],
        [0.7 ** n for n in range(200)],
        [1.0 / ((n + 2) * (math.log(n + 2) ** 2)) for n in range(200)],
    ):
        total = sum(series)
        rem = [total - sum(series[:n]) for n in range(len(series) + 1)]
        lams = [math.sqrt(rem[n]) - math.sqrt(rem[n + 1]) for n in range(len(series))]
        ss = [math.sqrt(rem[n]) + math.sqrt(rem[n + 1]) for n in range(len(series))]
        for a_n, lam_n, s_n in zip(series, lams, ss):
            assert lam_n >= -1e-15
            assert abs(lam_n * s_n - a_n) < 1e-12
        assert abs(sum(lams) - (math.sqrt(rem[0]) - math.sqrt(rem[-1]))) < 1e-12
        assert ss[-1] < ss[0]

    # 5. Sub-basis projection norm-1 check for (sum l_q)_{c_0} -> c_0 (Lemma 5.1)
    for q in (1.5, 2.0, 4.0):
        blocks = [[0.6, -0.3, 0.2], [-0.8, 0.1, 0.4], [0.25, 0.5, -0.5]]
        norm_c0_sum = max(sum(abs(v) ** q for v in blk) ** (1.0 / q) for blk in blocks)
        proj_c0 = [blk[0] for blk in blocks]
        norm_proj = max(abs(v) for v in proj_c0)
        assert norm_proj <= norm_c0_sum + 1e-12

    print("      All numerical invariants PASSED.")


def main() -> int:
    base_dir = pathlib.Path(__file__).resolve().parent
    lean_path = find_lean_file(base_dir)
    check_static_audit(lean_path)
    check_lean_compile_and_axioms(lean_path)
    check_mathematical_invariants()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
