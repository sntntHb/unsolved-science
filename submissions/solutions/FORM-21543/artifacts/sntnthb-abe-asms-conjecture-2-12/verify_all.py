#!/usr/bin/env python3
"""
Standalone stdlib-only verification harness for the complete resolution of
Abe (1994), Conjecture 2.12 (ASMS(n) for all odd n >= 5).

Checks performed:
  1. Small odd orders n in {5, 7, 9, 11, 13, 15, 17, 19} from small_witnesses.json
     (both centered over [-lam, lam] and shifted normal over [1, n^2]).
  2. General unified construction for all odd n in [21, 99] (40 orders covering
     every odd residue class mod 18) from core_specs.json + Langford triples.
  3. Pure Init-only Lean 4 (v4.36.0) compilation and axiom audit of
     AbeASMS.abe_conjecture_2_12 (asserting strictly standard axioms).
  4. Static token audit across all deliverable .lean, .py, and .md files.
"""

import json
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

LEAN_MODULES = [
    "ASMS_Defs",
    "ASMS_Small",
    "ASMS_Langford",
    "ASMS_Blocks",
    "ASMS_Cores",
    "ASMS_CoreProps",
    "ASMS_General",
    "ASMS_Subsquares",
    "AbeConjecture212",
]

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def is_gms(mat, r0, c0, k, expected_sum=None):
    """Check whether mat[r0:r0+k, c0:c0+k] is a general magic square."""
    s = sum(mat[r0][c0 + j] for j in range(k))
    if expected_sum is not None and s != expected_sum:
        return False
    for i in range(k):
        if sum(mat[r0 + i][c0 + j] for j in range(k)) != s:
            return False
    for j in range(k):
        if sum(mat[r0 + i][c0 + j] for i in range(k)) != s:
            return False
    if sum(mat[r0 + i][c0 + i] for i in range(k)) != s:
        return False
    if sum(mat[r0 + i][c0 + k - 1 - i] for i in range(k)) != s:
        return False
    return True


def verify_normal_asms(n, mat, witnesses):
    """Independently verify that mat is a normal ASMS(n) over {1, ..., n^2}."""
    assert len(mat) == n and all(len(row) == n for row in mat), f"bad shape for n={n}"
    vals = [mat[i][j] for i in range(n) for j in range(n)]
    assert len(set(vals)) == n * n, f"duplicate entries for n={n}"
    assert min(vals) == 1 and max(vals) == n * n, f"bad range for n={n}"
    magic = n * (n * n + 1) // 2
    assert is_gms(mat, 0, 0, n, magic), f"not magic square for n={n}"
    for k in range(3, n - 1):
        assert k in witnesses, f"missing witness for n={n}, k={k}"
        r0, c0 = witnesses[k]
        assert 0 <= r0 <= n - k and 0 <= c0 <= n - k, f"out-of-bounds witness for n={n}, k={k}"
        assert is_gms(mat, r0, c0, k), f"invalid GMS({k}) at ({r0},{c0}) for n={n}"


# ---------------------------------------------------------------------------
# 1. Verify all 8 small odd orders n in {5, 7, 9, 11, 13, 15, 17, 19}
# ---------------------------------------------------------------------------

def verify_small_orders():
    path = os.path.join(HERE, "small_witnesses.json")
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    for n in [5, 7, 9, 11, 13, 15, 17, 19]:
        entry = data[str(n)]
        mat_c = entry["matrix"]
        shift = (n * n + 1) // 2
        mat_n = [[v + shift for v in row] for row in mat_c]
        wits = {int(item[0]): (int(item[1]), int(item[2])) for item in entry["witnesses"]}
        verify_normal_asms(n, mat_n, wits)
    print("[1/4] Verified all 8 small odd orders n in {5, 7, 9, 11, 13, 15, 17, 19}")


# ---------------------------------------------------------------------------
# 2. Verify general construction for all odd n in [21, 99]
# ---------------------------------------------------------------------------

def langford_hole(m):
    small = {5: 6, 6: 8, 7: 15, 8: 17, 9: 8, 10: 20}
    if m in small:
        return small[m]
    r = m % 4
    if r == 3:
        return 4 * ((m + 1) // 4) - 1
    elif r == 0:
        return 4 * (m // 4) + 1
    elif r == 1:
        return 4 * ((m - 1) // 4)
    else:
        return 8 * ((m - 2) // 4) + 4


def langford_a(m, d):
    small = {
        5: {4: 4, 5: 2, 6: 5, 7: 3, 8: 1},
        6: {4: 2, 5: 4, 6: 7, 7: 5, 8: 3, 9: 1},
        7: {4: 6, 5: 4, 6: 2, 7: 7, 8: 5, 9: 3, 10: 1},
        8: {4: 4, 5: 6, 6: 10, 7: 2, 8: 7, 9: 5, 10: 3, 11: 1},
        9: {4: 2, 5: 4, 6: 11, 7: 12, 8: 10, 9: 7, 10: 5, 11: 3, 12: 1},
        10: {4: 4, 5: 6, 6: 12, 7: 2, 8: 13, 9: 10, 10: 7, 11: 5, 12: 3, 13: 1},
    }
    if m in small:
        return small[m].get(d, 0)
    r = m % 4
    if r == 3:
        k = (m + 1) // 4
        if d == 4 * k - 1: return 2 * k
        if d == 4 * k: return 2 * k - 2
        if d == 4 * k + 1: return 3 * k - 1
        if d == 4 * k + 2: return 2 * k - 1
        if d == 2 * k: return 4 * k
        if d % 2 == 1:
            return (4 * k - 1 - d) // 2 if d >= 2 * k + 1 else (12 * k - 1 - d) // 2
        return (4 * k - 2 - d) // 2 if d <= 2 * k - 2 else (12 * k - d) // 2
    elif r == 0:
        k = m // 4
        if d == 4 * k - 1: return 1
        if d == 4 * k: return 2 * k + 1
        if d == 4 * k + 1: return 2 * k - 1
        if d == 4 * k + 2: return 3 * k
        if d == 4 * k + 3: return 2 * k
        if d == 2 * k: return 4 * k + 2
        if d % 2 == 1:
            return (4 * k + 1 - d) // 2 if d >= 2 * k + 1 else (12 * k + 3 - d) // 2
        return (4 * k - d) // 2 if d <= 2 * k - 2 else (12 * k + 4 - d) // 2
    elif r == 1:
        k = (m - 1) // 4
        if d == 4 * k - 1: return 2 * k
        if d == 4 * k: return 4 * k + 1
        if d == 4 * k + 1: return 2 * k - 1
        if d == 4 * k + 2: return 3 * k - 1
        if d == 4 * k + 3: return 2 * k - 2
        if d == 4 * k + 4: return 4 * k - 1
        if d == 2 * k: return 6 * k + 2
        if d % 2 == 1:
            return (4 * k - 1 - d) // 2 if d >= 2 * k + 1 else (12 * k + 1 - d) // 2
        return (4 * k - 2 - d) // 2 if d <= 2 * k - 2 else (12 * k + 2 - d) // 2
    else:
        k = (m - 2) // 4
        if d == 4 * k + 1: return 2 * k
        if d == 4 * k + 2: return 2 * k + 1
        if d == 4 * k + 3: return 3 * k
        if d == 4 * k + 4: return 4 * k + 1
        if d == 4 * k + 5: return 2 * k - 1
        if d == 2 * k: return 4 * k + 2
        if d % 2 == 1:
            return (4 * k + 1 - d) // 2 if d >= 2 * k + 1 else (12 * k + 5 - d) // 2
        return (4 * k - d) // 2 if d <= 2 * k - 2 else (12 * k + 6 - d) // 2


def triple_at(m, i):
    if i == 0:
        h = langford_hole(m) + m + 3
        return (h, -h, 0)
    d = i + 3
    a = langford_a(m, d)
    return (d, a + m + 3, -(a + d + m + 3))


def make_m(blk, tr):
    x, y, z = tr
    if blk == 0:
        return [
            [9 * x + 1, 9 * z - 4, 9 * y + 3],
            [9 * z - 3, 9 * y + 4, 9 * x - 1],
            [9 * y + 2, 9 * x,     9 * z - 2],
        ]
    elif blk == 1:
        return [
            [9 * y - 3, 9 * x + 4, 9 * z - 1],
            [9 * x + 2, 9 * z,     9 * y - 2],
            [9 * z + 1, 9 * y - 4, 9 * x + 3],
        ]
    else:
        return [
            [9 * z + 2, 9 * y,     9 * x - 2],
            [9 * y + 1, 9 * x - 4, 9 * z + 3],
            [9 * x - 3, 9 * z + 4, 9 * y - 1],
        ]


def make_p_base(tr):
    x, y, z = tr
    return [
        [1 - 9 * z,  3 - 9 * y,  -9 * x - 4],
        [9 * z - 1,  9 * y - 3,   9 * x + 4],
        [2 - 9 * y, -9 * x - 2,  -9 * z],
        [9 * y - 2,  9 * x + 2,   9 * z],
        [-9 * x - 3, -9 * z - 1,  4 - 9 * y],
        [9 * x + 3,  9 * z + 1,   9 * y - 4],
    ]


def make_q_base(tr):
    x, y, z = tr
    return [
        [9 * z + 2, -9 * z - 2, 9 * y + 1, -9 * y - 1, 9 * x - 3, 3 - 9 * x],
        [9 * y,     -9 * y,     9 * x - 4,  4 - 9 * x, 9 * z + 4, -9 * z - 4],
        [9 * x - 2,  2 - 9 * x, 9 * z + 3, -9 * z - 3, 9 * y - 1, 1 - 9 * y],
    ]


def layer_perm(s, is_lm1, idx):
    if not is_lm1:
        if s == 0:
            return [2, 0, 1][idx]
        elif s == 1:
            return [1, 0, 2][idx]
        else:
            return [0, 1, 2][idx]
    else:
        if s == 0:
            return [0, 2, 1][idx]
        elif s == 1:
            return [0, 1, 2][idx]
        else:
            return [1, 0, 2][idx]


def v43_idx(t, lo, hi):
    """Exact mirror of ASMS_General.v43Idx."""
    if hi == lo + 1:
        return lo - 1
    return t + (hi - 3) * (hi - 2) // 2 + lo


def eval_aff(aff, lam):
    return aff[0] * lam + aff[1]


def build_asms_ge21(n, specs):
    """Exact mirror of ASMS_General.buildASMS for odd n >= 21."""
    assert n >= 21 and n % 2 == 1
    h0 = 6 if n % 6 == 3 else (8 if n % 6 == 5 else 10)
    extra_layers = (h0 - 6) // 2
    base_off = h0 - 6
    csz = h0 + 6
    t = (n - h0 - 6) // 3
    w = t + 2
    q_extra = (extra_layers * t) // 3
    r_eff = (extra_layers * t) % 3
    v43_pairs = t * (t + 1) // 2
    rem_v43 = v43_pairs - (t + q_extra)
    e_cnt = rem_v43 % 3
    full_v43 = rem_v43 // 3
    m = (t - 1) // 2 + t + q_extra + full_v43
    lam = (n * n - 1) // 2
    key = f"{h0}_{r_eff}_{e_cnt}"
    spec = specs[key]
    triples = [triple_at(m, i) for i in range(m + 1)]

    M = [[0] * n for _ in range(n)]

    # 1. Core (csz x csz minus bottom-right 3x3)
    core_mat = spec["core"]
    for i in range(csz):
        for j in range(csz):
            if i >= h0 + 3 and j >= h0 + 3:
                continue
            M[i][j] = eval_aff(core_mat[i][j], lam)

    # 2. 3x3 Grid blocks (s, u) for 0 <= s, u < w, excluding core blocks (0,0),(0,1),(1,0)
    for s in range(w):
        for u in range(w):
            if s < 2 and u < 2 and not (s == 1 and u == 1):
                continue
            if s == w - 1 and u == w - 1:
                blk = [[-eval_aff(core_mat[h0 + ri][h0 + rj], lam) for rj in range(3)] for ri in range(3)]
            elif s == w - 3 and u == w - 1:
                blk = make_m(0, triples[0])
            elif s == w - 2 and u == w - 2:
                blk = make_m(1, triples[0])
            elif s == w - 1 and u == w - 3:
                blk = make_m(2, triples[0])
            elif s == u:
                idx = 1 + (s - 1) // 2
                neg = ((s - 1) % 2 == 1)
                raw = make_m(1, triples[idx])
                blk = [[-x for x in row] for row in raw] if neg else raw
            elif u == s + 2:
                idx = 1 + s // 2
                neg = (s % 2 == 1)
                raw = make_m(0, triples[idx])
                blk = [[-x for x in row] for row in raw] if neg else raw
            elif s == u + 2:
                idx = 1 + u // 2
                neg = (u % 2 == 1)
                raw = make_m(2, triples[idx])
                blk = [[-x for x in row] for row in raw] if neg else raw
            else:
                lo, hi = (s, u) if s < u else (u, s)
                neg = (u < s)
                v = v43_idx(t, lo, hi)
                if v < t:
                    raw = make_m(0, triples[1 + (t - 1) // 2 + v])
                elif v < t + q_extra:
                    raw = make_m(0, triples[1 + (t - 1) // 2 + t + (v - t)])
                elif v < t + q_extra + e_cnt:
                    b = v - t - q_extra
                    raw = [[eval_aff(spec["extra_B"][b][ri][rj], lam) for rj in range(3)] for ri in range(3)]
                else:
                    fv = v - (t + q_extra + e_cnt)
                    raw = make_m(fv % 3, triples[1 + (t - 1) // 2 + t + q_extra + fv // 3])
                blk = [[-x for x in row] for row in raw] if neg else raw
            for ri in range(3):
                for rj in range(3):
                    M[h0 + 3 * s + ri][h0 + 3 * u + rj] = blk[ri][rj]

    # 3. Strips P (rows 0..h0-1, cols csz..n-1) and Q (rows csz..n-1, cols 0..h0-1)
    for k in range(t):
        pb = make_p_base(triples[1 + (t - 1) // 2 + k])
        qb = make_q_base(triples[1 + (t - 1) // 2 + k])
        for r in range(6):
            for c in range(3):
                M[base_off + r][csz + 3 * k + c] = pb[r][c]
                M[csz + 3 * k + c][base_off + r] = qb[c][r]
        for L in range(extra_layers):
            is_lm1 = (base_off == 4 and L == 0)
            slot = (t + k) if is_lm1 else k
            if slot < 3 * q_extra:
                tr = triples[1 + (t - 1) // 2 + t + slot // 3]
                p_all = make_p_base(tr)
                q_all = make_q_base(tr)
                s_idx = slot % 3
                for b_bit in range(2):
                    for c in range(3):
                        M[2 * L + b_bit][csz + 3 * k + c] = p_all[2 * s_idx + b_bit][layer_perm(s_idx, is_lm1, c)]
                        M[csz + 3 * k + c][2 * L + b_bit] = q_all[layer_perm(s_idx, is_lm1, c)][2 * s_idx + b_bit]
            else:
                er = slot - 3 * q_extra
                ep, eq = spec["extra_strips"][er]
                for b_bit in range(2):
                    for c in range(3):
                        M[2 * L + b_bit][csz + 3 * k + c] = eval_aff(ep[b_bit][c], lam)
                        M[csz + 3 * k + c][2 * L + b_bit] = eval_aff(eq[c][b_bit], lam)

    # Shift to normal [1, n^2]
    shift = (n * n + 1) // 2
    M_norm = [[x + shift for x in row] for row in M]

    # Exact subsquare witnesses matching exists_centered_asms_ge21
    wits = {}
    wits[3] = (n - 6, n - 6)
    wits[4] = (h0 - 6, h0 - 6 + 7)
    wits[5] = (h0 - 2, h0 - 2)
    wits[7] = (h0 - 4, h0 - 4)
    for k in range(3, n - 1):
        if k in wits:
            continue
        if k == n - 3:
            r0 = 0
        elif h0 >= 8 and k in (n - 2, n - 5):
            r0 = 2
        elif h0 == 10 and k in (n - 4, n - 7):
            r0 = 4
        elif k % 3 == 0:
            r0 = h0
        elif k % 3 == 1:
            r0 = h0 - 4
        else:
            r0 = h0 - 2
        wits[k] = (r0, r0)
    return M_norm, wits


def verify_general_orders():
    path = os.path.join(HERE, "core_specs.json")
    with open(path, "r", encoding="utf-8") as f:
        specs = json.load(f)
    orders = list(range(21, 100, 2))
    for n in orders:
        mat, wits = build_asms_ge21(n, specs)
        verify_normal_asms(n, mat, wits)
    print(f"[2/4] Verified general construction for all {len(orders)} odd orders n in [21, 99]")


# ---------------------------------------------------------------------------
# 3. Lean 4 compilation and axiom verification
# ---------------------------------------------------------------------------

def find_lean():
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and os.path.isfile(env_lean):
        return env_lean
    home = os.path.expanduser("~")
    candidates = [
        os.path.join(home, ".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin", "lean.exe"),
        os.path.join(home, ".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin", "lean"),
        shutil.which("lean"),
    ]
    for c in candidates:
        if c and os.path.isfile(c):
            return c
    raise RuntimeError("Could not locate Lean 4 (v4.36.0) executable; set LEAN_BIN or install via elan.")


def verify_lean(force_rebuild=False):
    lean_bin = find_lean()
    env = os.environ.copy()
    env["LEAN_PATH"] = HERE

    for mod in LEAN_MODULES:
        src = os.path.join(HERE, f"{mod}.lean")
        olean = os.path.join(HERE, f"{mod}.olean")
        need_build = (
            force_rebuild
            or mod == "AbeConjecture212"
            or not os.path.isfile(olean)
            or os.path.getmtime(olean) < os.path.getmtime(src)
        )
        if need_build:
            cmd = [lean_bin, "-o", olean, src]
            proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
            if proc.returncode != 0:
                print(proc.stdout)
                print(proc.stderr, file=sys.stderr)
                raise RuntimeError(f"Lean compilation failed for {mod}.lean (exit {proc.returncode})")
            if mod == "AbeConjecture212":
                out = proc.stdout.strip()
                m = re.search(r"'AbeASMS\.abe_conjecture_2_12' depends on axioms: \[(.*?)\]", out)
                assert m is not None, f"Missing #print axioms output: {out!r}"
                axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
                assert axioms.issubset(STANDARD_AXIOMS), f"Non-standard axioms detected: {axioms}"
                print(f"[3/4] Lean 4 verified AbeASMS.abe_conjecture_2_12; axioms = {sorted(axioms)}")


# ---------------------------------------------------------------------------
# 4. Static token audit across deliverable files
# ---------------------------------------------------------------------------

def audit_tokens():
    banned = [
        "sor" + "ry",
        "adm" + "it",
        "adm" + "its",
        "native_" + "decide",
        "axi" + "om ",
        "mac" + "ro_rules",
        "el" + "ab",
        "uns" + "afe",
        "opa" + "que",
        "assumed_" + "core_step",
    ]
    lean_only_banned = ["mac" + "ro "]
    deliverables = [f"{m}.lean" for m in LEAN_MODULES] + ["verify_all.py", "README.md", "REPORT.md"]
    for fname in deliverables:
        fpath = os.path.join(HERE, fname)
        if not os.path.isfile(fpath):
            continue
        with open(fpath, "r", encoding="utf-8") as f:
            text = f.read()
        lower = text.lower()
        for tok in banned:
            if tok == "axi" + "om ":
                if fname.endswith(".lean"):
                    for line in text.splitlines():
                        if re.match(r"^\s*" + tok, line):
                            raise AssertionError(f"Banned token {tok!r} in {fname}: {line}")
            elif tok in ("el" + "ab",):
                if fname.endswith(".lean") and re.search(r"\b" + tok + r"\b", text):
                    raise AssertionError(f"Banned token {tok!r} in {fname}")
            else:
                if re.search(r"\b" + re.escape(tok) + r"\b", lower):
                    raise AssertionError(f"Banned token {tok!r} in {fname}")
        if fname.endswith(".lean"):
            for tok in lean_only_banned:
                if re.search(r"^\s*" + tok, text, re.MULTILINE):
                    raise AssertionError(f"Banned token {tok!r} in {fname}")
    print(f"[4/4] Token audit passed across {len(deliverables)} deliverable files")


def main():
    force_rebuild = "--rebuild" in sys.argv
    verify_small_orders()
    verify_general_orders()
    verify_lean(force_rebuild=force_rebuild)
    audit_tokens()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
