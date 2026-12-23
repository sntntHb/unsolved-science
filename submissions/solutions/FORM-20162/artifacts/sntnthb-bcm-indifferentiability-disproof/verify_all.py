#!/usr/bin/env python3
"""
Independent verification suite for the indifferentiability impossibility proof
of Backward Chaining Mode (BCM).

Checks:
  1. Compiles Solution.lean with Lean 4 and verifies zero errors and that all
     reported axioms are a subset of {propext, Classical.choice, Quot.sound}.
  2. Independently implements BCM (verbatim from Andreeva-Preneel SAC 2008 /
     Andreeva-Mennink-Preneel JIPS 2010, Fig. 1) and tests the 4-query
     length-extension distinguisher across multiple parameter sets (n, b, t),
     including b = n, b = 2n, and SHA-256-scale (n=256, b=512, t=64), as well
     as the general arbitrary-length extension for b >= 2n.
  3. Exhaustively checks the exact ideal-world counting bound
     M * count <= (q * M + N) * M^D over all oracle functions R : Fin D -> Fin M
     for small parameters and representative adaptive simulators.
"""

from __future__ import annotations

import itertools
import os
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean_executable() -> str:
    candidates: list[str] = []
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean:
        candidates.append(env_lean)
    homes = [Path.home()]
    for env_key in ("USERPROFILE", "HOME"):
        val = os.environ.get(env_key)
        if val:
            homes.append(Path(val))
    for home in homes:
        elan_toolchains = home / ".elan" / "toolchains"
        if elan_toolchains.is_dir():
            for tc in sorted(elan_toolchains.iterdir(), reverse=True):
                for name in ("lean.exe", "lean"):
                    cand = tc / "bin" / name
                    if cand.is_file():
                        candidates.append(str(cand))
    which_lean = shutil.which("lean")
    if which_lean:
        candidates.append(which_lean)
    for cand in candidates:
        if not Path(cand).is_file():
            continue
        probe = subprocess.run([cand, "--version"], capture_output=True, text=True, check=False)
        if probe.returncode == 0:
            return cand
    raise RuntimeError("Could not locate a working lean executable (set LEAN_BIN or install elan).")


def verify_lean_proof(root: Path) -> None:
    lean_file = root / "Solution.lean"
    if not lean_file.is_file():
        raise FileNotFoundError(f"Missing {lean_file}")

    lean_bin = find_lean_executable()
    proc = subprocess.run(
        [lean_bin, str(lean_file)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise RuntimeError(f"Lean compilation failed with exit code {proc.returncode}")

    output = proc.stdout + "\n" + proc.stderr
    axiom_lines = re.findall(
        r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
        output,
        flags=re.MULTILINE,
    )
    expected_theorems = {
        "BCMIndifferentiability.bcm_length_extension",
        "BCMIndifferentiability.bcm_length_extension_general",
        "BCMIndifferentiability.bcm_not_indifferentiable",
        "BCMIndifferentiability.bcm_not_indifferentiable_randomized",
    }
    found_theorems = set()
    for thm, ax_str in axiom_lines:
        found_theorems.add(thm)
        axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
        disallowed = axioms - ALLOWED_AXIOMS
        if disallowed:
            raise RuntimeError(f"Disallowed axioms in {thm}: {sorted(disallowed)}")

    missing = expected_theorems - found_theorems
    if missing:
        raise RuntimeError(f"Missing expected #print axioms entries: {sorted(missing)}")

    line_count = len(lean_file.read_text(encoding="utf-8").splitlines())
    print(f"[PASS] Lean 4 verification succeeded ({line_count} lines, {len(found_theorems)} main theorems checked).")


# --- Independent Python implementation of BCM ---

def msb_n(x: int, b: int, n: int) -> int:
    return x >> (b - n)


def pad_l(k: int, b: int, n: int) -> int:
    return k


def pad_r(k: int, b: int, n: int) -> int:
    return k << (b - n)


def int_to_bits(x: int, width: int) -> list[int]:
    return [(x >> (width - 1 - i)) & 1 for i in range(width)]


def bits_to_int(bits: list[int]) -> int:
    val = 0
    for bit in bits:
        val = (val << 1) | bit
    return val


def ls_pad(msg_bits: list[int], b: int, t: int) -> list[int]:
    length = len(msg_bits)
    z = (-length - 1 - t) % b
    padded = msg_bits + [1] + [0] * z + int_to_bits(length, t)
    assert len(padded) % b == 0
    return [bits_to_int(padded[i : i + b]) for i in range(0, len(padded), b)]


def bcm_blocks(F, n: int, b: int, iv: int, k1: int, k2: int, k3: int, blocks: list[int]) -> int:
    ell = len(blocks)
    assert ell >= 2
    h = iv ^ k1
    for i in range(ell - 2):
        h = F(msb_n(blocks[i + 1], b, n) ^ h, blocks[i])
    h = F(msb_n(blocks[ell - 1] ^ k2, b, n) ^ h, blocks[ell - 2] ^ pad_l(k1, b, n))
    h = F(h ^ k3, blocks[ell - 1] ^ k2)
    return h


def bcm_hash(F, n: int, b: int, t: int, iv: int, k1: int, k2: int, k3: int, msg_bits: list[int]) -> int:
    return bcm_blocks(F, n, b, iv, k1, k2, k3, ls_pad(msg_bits, b, t))


def verify_bcm_attack_trials() -> None:
    rng = random.Random(20261223)
    param_sets = [
        (4, 4, 3),
        (4, 8, 4),
        (8, 8, 6),
        (8, 16, 8),
        (16, 32, 16),
        (256, 512, 64),
    ]
    total_trials = 0
    for n, b, t in param_sets:
        table: dict[tuple[int, int], int] = {}

        def F(h: int, m: int) -> int:
            key = (h, m)
            if key not in table:
                table[key] = rng.randrange(1 << n)
            return table[key]

        for _ in range(100):
            iv = rng.randrange(1 << n)
            k1 = rng.randrange(1 << n)
            k2 = rng.randrange(1 << b)
            k3 = rng.randrange(1 << n)
            m1 = rng.randrange(1 << b)

            msg_1 = int_to_bits(m1, b)
            p1 = ls_pad(msg_1, b, t)[1]

            m1_p = m1 ^ pad_l(k1, b, n)
            m2_p = p1 ^ k2
            m3_p = pad_r(k3, b, n)
            msg_3 = int_to_bits(m1_p, b) + int_to_bits(m2_p, b) + int_to_bits(m3_p, b)
            p3 = ls_pad(msg_3, b, t)[3]

            y = bcm_hash(F, n, b, t, iv, k1, k2, k3, msg_1)
            yp = bcm_hash(F, n, b, t, iv, k1, k2, k3, msg_3)

            c1 = msb_n(p3 ^ k2, b, n)
            d1 = pad_r(k3, b, n) ^ pad_l(k1, b, n)
            d2 = p3 ^ k2
            u = F(c1 ^ y, d1)
            z = F(u ^ k3, d2)
            assert z == yp, f"Length-extension mismatch for (n={n}, b={b}, t={t})"
            total_trials += 1

        if 2 * n <= b:
            for pref_len in (0, 1, 2, 5):
                iv = rng.randrange(1 << n)
                k1 = rng.randrange(1 << n)
                k2 = rng.randrange(1 << b)
                k3 = rng.randrange(1 << n)
                pref = [rng.randrange(1 << b) for _ in range(pref_len)]
                m_prev = rng.randrange(1 << b)
                m_last = rng.randrange(1 << b)
                p_new = rng.randrange(1 << b)

                y = bcm_blocks(F, n, b, iv, k1, k2, k3, pref + [m_prev, m_last])
                ext = pref + [m_prev ^ pad_l(k1, b, n), m_last ^ k2, pad_r(k3, b, n), p_new]
                yp = bcm_blocks(F, n, b, iv, k1, k2, k3, ext)

                u = F(msb_n(p_new ^ k2, b, n) ^ y, pad_r(k3, b, n) ^ pad_l(k1, b, n))
                z = F(u ^ k3, p_new ^ k2)
                assert z == yp, f"General extension mismatch for (n={n}, b={b}, pref_len={pref_len})"

    print(f"[PASS] Independent Python BCM attack verification succeeded ({total_trials} trials + general b >= 2n checks).")


def verify_exact_ideal_bound() -> None:
    """
    Exhaustively check M * count <= (q * M + N) * M^D on small parameters
    for several adaptive simulators (constant guess, 1-query linear probe,
    2-query adaptive probe that switches to iota3 on hit).
    """
    N, M = 3, 2
    D = 2 * N  # iota1(m) = m, iota3(m) = N + m

    def run_sim_0(R, y):
        return 0  # q = 0

    def run_sim_1(R, y):
        # q = 1: query R(0); if match, still out of budget so guess R(0)
        return R[0]

    def run_sim_2(R, y):
        # q = 2: adaptive! query R(0); if R(0) == y, query R(N + 0); else query R(1)
        if R[0] == y:
            return R[N + 0]
        return R[1]

    def run_sim_3(R, y):
        # q = 3: adaptive search over 0, 1, returning R(N+i) on match
        if R[0] == y:
            return R[N + 0]
        if R[1] == y:
            return R[N + 1]
        return R[N + 2]

    for q, sim in [(0, run_sim_0), (1, run_sim_1), (2, run_sim_2), (3, run_sim_3)]:
        wins = 0
        for R in itertools.product(range(M), repeat=D):
            for m in range(N):
                if sim(R, R[m]) == R[N + m]:
                    wins += 1
        lhs = M * wins
        rhs = (q * M + N) * (M ** D)
        assert lhs <= rhs, f"Bound violated for q={q}: {lhs} > {rhs}"

    print("[PASS] Exhaustive small-domain ideal-world counting bound verified for q = 0, 1, 2, 3.")


def main() -> None:
    root = Path(__file__).resolve().parent
    verify_lean_proof(root)
    verify_bcm_attack_trials()
    verify_exact_ideal_bound()
    print("[ALL PASS] All Lean 4 and independent Python checks succeeded.")


if __name__ == "__main__":
    main()
