#!/usr/bin/env python3
"""
Standalone verification script for the resolution of Open Question 3
of Csaki & Foldes (2024), Entropy 26(12), 1082.

Uses only the Python standard library.
"""

from fractions import Fraction
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREMS = [
    "KCombReturnProb.master_prob_decomp",
    "KCombReturnProb.freeze_r_bound_rel",
    "KCombReturnProb.frozen_sum_asymptotic",
    "KCombReturnProb.kcomb_return_prob_asymptotic",
    "KCombReturnProb.standard_2d_comb_return_prob_asymptotic",
    "KCombReturnProb.standard_2d_comb_disproves_eq23_constant",
]


def find_lean_file(base_dir: Path) -> Path:
    sol = base_dir / "Solution.lean"
    if sol.is_file():
        return sol
    candidates = sorted(base_dir.glob("*.lean"))
    if len(candidates) == 1:
        return candidates[0]
    raise FileNotFoundError(f"Expected Solution.lean (or single *.lean) in {base_dir}")


def find_lean_binary() -> str:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    home = Path.home()
    for name in ("lean.exe", "lean"):
        cand = home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / name
        if cand.is_file():
            return str(cand)
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    raise FileNotFoundError("Could not locate Lean 4 binary (`lean` or ~/.elan toolchain).")


def audit_lean_source(lean_file: Path) -> int:
    text = lean_file.read_text(encoding="utf-8")
    lines = text.splitlines()
    # Banned substrings checked case-insensitively across entire file (including comments)
    banned_ci = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ry" + "ax",
        "#ev" + "al",
        "c:" + chr(92),
    ]
    for tok in banned_ci:
        hits = [i + 1 for i, line in enumerate(lines) if tok in line.lower()]
        if hits:
            raise AssertionError(f"Banned token {tok!r} found at lines {hits[:10]}")
    # Banned Lean keywords / commands
    banned_kw = [
        r"\bmacro\b",
        r"\bmacro_rules\b",
        r"\belab\b",
        r"\bunsafe\b",
        r"\bopaque\b",
        r"^\s*axiom\b",
        r"^\s*import\b",
    ]
    for pat in banned_kw:
        hits = [i + 1 for i, line in enumerate(lines) if re.search(pat, line)]
        if hits:
            raise AssertionError(f"Banned pattern {pat!r} found at lines {hits[:10]}")
    print(f"[PASS] Source audit: {lean_file.name} ({len(lines)} lines), 0 banned tokens, 0 imports.")
    return len(lines)


def compile_and_check_axioms(lean_file: Path) -> None:
    lean_bin = find_lean_binary()
    print(f"[INFO] Compiling {lean_file.name} with {lean_bin} ...")
    proc = subprocess.run(
        [lean_bin, lean_file.name],
        cwd=str(lean_file.parent),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        print(proc.stdout[-2000:])
        print(proc.stderr[-2000:])
        raise AssertionError(f"Lean compilation failed with return code {proc.returncode}")

    combined = proc.stdout + "\n" + proc.stderr
    # Normalize multi-line axiom listings printed by Lean 4
    axiom_map = {}
    pat = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.MULTILINE | re.DOTALL)
    for m in pat.finditer(combined):
        thm = m.group(1).strip()
        raw_ax = m.group(2).strip()
        axioms = {a.strip() for a in raw_ax.split(",") if a.strip()}
        axiom_map[thm] = axioms

    for thm in EXPECTED_THEOREMS:
        if thm not in axiom_map:
            raise AssertionError(f"Missing `#print axioms` output for {thm}")
        bad = axiom_map[thm] - ALLOWED_AXIOMS
        if bad:
            raise AssertionError(f"Theorem {thm} depends on disallowed axioms: {bad}")
        print(f"  [AXIOMS] {thm}: {sorted(axiom_map[thm])}")
    print("[PASS] Lean 4 compilation succeeded (rc=0) with strictly standard axioms.")


# --- Independent exact-Fraction combinatorics & Markov chain checks ---

def u_ssrw(m: int) -> Fraction:
    return Fraction(math.comb(2 * m, m), 4**m)


def b_ref(n: int) -> Fraction:
    val = Fraction(1, 1)
    for k in range(n):
        val *= Fraction(4 * k + 1, 4 * (k + 1))
    return val


def phi_fps_exact(ell: int, n: int) -> Fraction:
    if ell == 0:
        return Fraction(1, 1) if n == 0 else Fraction(0, 1)
    if n < ell:
        return Fraction(0, 1)
    return Fraction(ell, 2 * n - ell) * Fraction(math.comb(2 * n - ell, n - ell), 2 ** (2 * n - ell))


def p_comb_exact(p_fn, steps: int) -> Fraction:
    """Exact probability P(C(steps) = (0, 0)) via dynamic programming on Z^2."""
    dp = {(0, 0): Fraction(1, 1)}
    for _ in range(steps):
        nxt = {}
        for (x, y), prob in dp.items():
            px = p_fn(x)
            qy = Fraction(1, 2) - px
            for dx, dy, w in ((1, 0, px), (-1, 0, px), (0, 1, qy), (0, -1, qy)):
                if w != 0:
                    key = (x + dx, y + dy)
                    nxt[key] = nxt.get(key, Fraction(0, 1)) + prob * w
        dp = nxt
    return dp.get((0, 0), Fraction(0, 1))


def p_vert_exact(p_fn, h_steps: int, v_steps: int) -> Fraction:
    """Exact P(S_{h_steps} = 0 and V(S) = v_steps) via DP over (x, v)."""
    # At step 0, we start at x=0 and accumulate Geo(2 p(0)) vertical steps.
    # For small exact checks, compute via geometric convolution along DP.
    # State after t horizontal steps: (x, v) -> probability.
    def add_geom(dist, t_limit):
        out = {}
        for (x, v), prob in dist.items():
            a = 2 * p_fn(x)
            b = 1 - a
            # Geometric(a): P(G = k) = a * b^k
            for k in range(t_limit - v + 1):
                w = a * (b**k)
                if w != 0:
                    key = (x, v + k)
                    out[key] = out.get(key, Fraction(0, 1)) + prob * w
        return out

    dist = add_geom({(0, 0): Fraction(1, 1)}, v_steps)
    for _ in range(h_steps):
        nxt = {}
        for (x, v), prob in dist.items():
            for dx in (1, -1):
                key = (x + dx, v)
                nxt[key] = nxt.get(key, Fraction(0, 1)) + prob * Fraction(1, 2)
        dist = add_geom(nxt, v_steps)
    return dist.get((0, v_steps), Fraction(0, 1))


def check_exact_identities() -> None:
    # 1. sum_{ell=0}^N phi_fps(ell, N) * u_ssrw(ell) = b_ref(N)
    for n in range(13):
        lhs = sum(phi_fps_exact(ell, n) * u_ssrw(ell) for ell in range(n + 1))
        rhs = b_ref(n)
        assert lhs == rhs, f"sum_phi_u_eq_b failed at N={n}: {lhs} != {rhs}"
    print("[PASS] Exact identity sum_phi_u_eq_b verified for N = 0..12.")

    # 2. walkCount_bridge_eq_phi_fps: P(S_{2r}=0 and L(S, j0)=k) = phi_fps(2|j0|+k-1, r+|j0|)
    for r in range(1, 6):
        # Enumerate all 2^(2r) paths of length 2r
        counts = {}
        total = 1 << (2 * r)
        for mask in range(total):
            pos = 0
            visits = [0]
            for bit in range(2 * r):
                pos += 1 if ((mask >> bit) & 1) else -1
                visits.append(pos)
            if pos == 0:
                for j0 in (-2, -1, 0, 1, 2):
                    k = visits.count(j0)
                    counts[(j0, k)] = counts.get((j0, k), 0) + 1
        for j0 in (-2, -1, 0, 1, 2):
            for k in range(1, r + 2):
                lhs = Fraction(counts.get((j0, k), 0), total)
                rhs = phi_fps_exact(2 * abs(j0) + k - 1, r + abs(j0))
                assert lhs == rhs, f"walkCount bridge failed at r={r}, j0={j0}, k={k}: {lhs} != {rhs}"
    print("[PASS] Exact identity walkCount_bridge_eq_phi_fps verified for r = 1..5, j0 in {-2..2}.")

    # 3. master_prob_decomp for 4 diverse K-combs
    combs = [
        ("Standard 2D comb B={0}", lambda x: Fraction(1, 4) if x == 0 else Fraction(1, 2)),
        ("Shifted 1-comb B={1} (0 not in B)", lambda x: Fraction(1, 4) if x == 1 else Fraction(1, 2)),
        ("Asymmetric 2-comb B={-1, 1}", lambda x: Fraction(1, 3) if x == -1 else (Fraction(1, 5) if x == 1 else Fraction(1, 2))),
        ("3-comb B={-1, 0, 2}", lambda x: Fraction(1, 4) if x in (-1, 0) else (Fraction(1, 6) if x == 2 else Fraction(1, 2))),
    ]
    for name, p_fn in combs:
        for n in range(6):
            lhs = p_comb_exact(p_fn, 2 * n)
            rhs = Fraction(1, 2 * p_fn(0)) * sum(
                p_vert_exact(p_fn, 2 * (n - m), 2 * m) * u_ssrw(m) for m in range(n + 1)
            )
            assert lhs == rhs, f"master_prob_decomp failed for {name} at N={n}: {lhs} != {rhs}"
    print("[PASS] Exact identity master_prob_decomp verified for 4 K-combs (N = 0..5).")


def p_comb_float_dp(p_fn, max_steps: int):
    """Fast floating-point DP on Z^2 to verify asymptotic constant at moderate N."""
    dp = {(0, 0): 1.0}
    out = {0: 1.0}
    for step in range(1, max_steps + 1):
        nxt = {}
        for (x, y), prob in dp.items():
            px = p_fn(x)
            qy = 0.5 - px
            if px != 0.0:
                nxt[(x + 1, y)] = nxt.get((x + 1, y), 0.0) + prob * px
                nxt[(x - 1, y)] = nxt.get((x - 1, y), 0.0) + prob * px
            if qy != 0.0:
                nxt[(x, y + 1)] = nxt.get((x, y + 1), 0.0) + prob * qy
                nxt[(x, y - 1)] = nxt.get((x, y - 1), 0.0) + prob * qy
        dp = nxt
        if step % 2 == 0:
            out[step // 2] = dp.get((0, 0), 0.0)
    return out


def check_asymptotic_constants() -> None:
    def b_ref_float(n: int) -> float:
        val = 1.0
        for k in range(n):
            val *= (4 * k + 1) / (4 * (k + 1))
        return val

    n1, n2 = 30, 60
    b1, b2 = b_ref_float(n1), b_ref_float(n2)

    # 1. Standard 2D comb: B={0}, p0=1/4, A_K=1 -> squared limit = 1/(8 * (1/16) * 1) = 2.0
    std_res = p_comb_float_dp(lambda x: 0.25 if x == 0 else 0.5, 2 * n2)
    sq_std1 = (std_res[n1] / b1) ** 2
    sq_std2 = (std_res[n2] / b2) ** 2
    assert abs(sq_std2 - 2.0) < abs(sq_std1 - 2.0) and abs(sq_std2 - 2.0) < 0.20, (
        f"Standard 2D comb squared ratios: N={n1} -> {sq_std1}, N={n2} -> {sq_std2}, expected -> 2.0"
    )
    assert abs(sq_std2 - 0.5) > 1.5, f"Expected refutation of eq. (23) constant 0.5, got {sq_std2}"
    print(
        f"[PASS] Standard 2D comb: (P(2N)/b_N)^2 = {sq_std1:.4f} (N={n1}) -> {sq_std2:.4f} (N={n2}) -> 2.0 "
        f"(refutes eq. (23) value 0.5)."
    )

    # 2. Shifted 1-comb: B={1}, p1=1/4, p0=1/2, A_K=1 -> squared limit = 1/(8 * (1/4) * 1) = 0.5
    sh_res = p_comb_float_dp(lambda x: 0.25 if x == 1 else 0.5, 2 * n2)
    sq_sh1 = (sh_res[n1] / b1) ** 2
    sq_sh2 = (sh_res[n2] / b2) ** 2
    assert abs(sq_sh2 - 0.5) < abs(sq_sh1 - 0.5) and abs(sq_sh2 - 0.5) < 0.40, (
        f"Shifted 1-comb squared ratios: N={n1} -> {sq_sh1}, N={n2} -> {sq_sh2}, expected -> 0.5"
    )
    print(f"[PASS] Shifted 1-comb B={{1}}: (P(2N)/b_N)^2 = {sq_sh1:.4f} (N={n1}) -> {sq_sh2:.4f} (N={n2}) -> 0.5.")


def main() -> None:
    base_dir = Path(__file__).resolve().parent
    lean_file = find_lean_file(base_dir)
    audit_lean_source(lean_file)
    check_exact_identities()
    check_asymptotic_constants()
    compile_and_check_axioms(lean_file)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
