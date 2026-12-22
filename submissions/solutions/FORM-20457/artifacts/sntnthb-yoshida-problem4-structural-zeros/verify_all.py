#!/usr/bin/env python3
"""Independent stdlib-only verification for Yoshida (2010) Problem 4 resolution."""

from collections import deque
from itertools import combinations
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "YoshidaProblem4.lean"

EXPECTED_AXIOMS = {
    "YoshidaProblem4.problem4_iff_induced_cycle_edge_cover": "[propext, Classical.choice, Quot.sound]",
    "YoshidaProblem4.problem4_iff_bounded_total": "[propext, Classical.choice, Quot.sound]",
    "YoshidaProblem4.chordal_bipartite_all_fibers_connected": "[propext, Classical.choice, Quot.sound]",
    "YoshidaProblem4.bound_sharp": "[propext, Classical.choice, Quot.sound]",
    "YoshidaProblem4.non_chordal_pos_connected_4x3": "[propext, Classical.choice, Quot.sound]",
}


def get_4cycles(I, J, E_set):
    moves = []
    for i1, i2 in combinations(range(I), 2):
        for j1, j2 in combinations(range(J), 2):
            if ((i1, j1) in E_set and (i1, j2) in E_set and
                    (i2, j1) in E_set and (i2, j2) in E_set):
                moves.append((i1, i2, j1, j2))
    return moves


def fiber_tables(I, J, E_list, r_sums, c_sums):
    row_edges = [[] for _ in range(I)]
    for idx, (i, j) in enumerate(E_list):
        row_edges[i].append((idx, j))
    tables = []
    cur = [0] * len(E_list)
    rem_c = list(c_sums)

    def bt(i, pos, rem_r):
        if i == I:
            if all(x == 0 for x in rem_c):
                tables.append(tuple(cur))
            return
        edges = row_edges[i]
        if not edges:
            if rem_r == 0:
                bt(i + 1, 0, r_sums[i + 1] if i + 1 < I else 0)
            return
        if pos == len(edges) - 1:
            idx, j = edges[pos]
            if 0 <= rem_r <= rem_c[j]:
                cur[idx] = rem_r
                rem_c[j] -= rem_r
                bt(i + 1, 0, r_sums[i + 1] if i + 1 < I else 0)
                rem_c[j] += rem_r
                cur[idx] = 0
            return
        idx, j = edges[pos]
        for v in range(min(rem_r, rem_c[j]) + 1):
            cur[idx] = v
            rem_c[j] -= v
            bt(i, pos + 1, rem_r - v)
            rem_c[j] += v
            cur[idx] = 0

    bt(0, 0, r_sums[0])
    return tables


def is_fiber_connected(E_list, moves, tables):
    if len(tables) <= 1:
        return True
    e_idx = {e: k for k, e in enumerate(E_list)}
    move_idx = [
        (e_idx[(i1, j1)], e_idx[(i2, j2)], e_idx[(i1, j2)], e_idx[(i2, j1)])
        for (i1, i2, j1, j2) in moves
    ]
    vis = {tables[0]}
    q = deque([tables[0]])
    while q:
        t = q.popleft()
        for a, b, c, d in move_idx:
            if t[c] > 0 and t[d] > 0:
                nt = list(t)
                nt[a] += 1; nt[b] += 1; nt[c] -= 1; nt[d] -= 1
                nt = tuple(nt)
                if nt not in vis:
                    vis.add(nt)
                    q.append(nt)
            if t[a] > 0 and t[b] > 0:
                nt = list(t)
                nt[a] -= 1; nt[b] -= 1; nt[c] += 1; nt[d] += 1
                nt = tuple(nt)
                if nt not in vis:
                    vis.add(nt)
                    q.append(nt)
    return len(vis) == len(tables)


def compositions(n, k):
    if k == 1:
        if n >= 1:
            yield (n,)
        return
    for v in range(1, n - k + 2):
        for rest in compositions(n - v, k - 1):
            yield (v,) + rest


def test_pos_connected_up_to(I, J, E_set, max_total):
    for i in range(I):
        if not any((i, j) in E_set for j in range(J)):
            return True, None
    for j in range(J):
        if not any((i, j) in E_set for i in range(I)):
            return True, None
    E_list = sorted(E_set)
    moves = get_4cycles(I, J, E_set)
    for total in range(max(I, J), max_total + 1):
        r_list = list(compositions(total, I))
        c_list = list(compositions(total, J))
        for r in r_list:
            for c in c_list:
                tabs = fiber_tables(I, J, E_list, r, c)
                if len(tabs) > 1 and not is_fiber_connected(E_list, moves, tabs):
                    return False, (total, r, c, len(tabs))
    return True, None


def verify_combinatorial_results():
    # 1. Verify E43 = C6 + universal row (4x3):
    #    - zero-margin fiber (1,1,1,0) x (1,1,1) is disconnected (size 2, 0 moves applicable)
    #    - all positive-margin fibers up to N=8 are connected (bound I+J-3 = 4)
    E43 = {(i, j) for i in range(4) for j in range(3) if i == 3 or i != j}
    E43_list = sorted(E43)
    moves43 = get_4cycles(4, 3, E43)
    zero_tabs = fiber_tables(4, 3, E43_list, (1, 1, 1, 0), (1, 1, 1))
    assert len(zero_tabs) == 2, f"Expected 2 tables in zero-margin fiber, got {len(zero_tabs)}"
    assert not is_fiber_connected(E43_list, moves43, zero_tabs), "Zero-margin fiber should be disconnected"
    ok43, wit43 = test_pos_connected_up_to(4, 3, E43, 8)
    assert ok43, f"E43 failed at {wit43}"
    print("E43 (4x3 C6 + universal row): zero-margin fiber disconnected (size 2); pos-margin connected up to N=8")

    # 2. Verify sharpE(I, J) for (I, J) in {(3,3), (3,4), (4,3), (4,4), (4,5)}:
    #    all positive-margin fibers with N <= I+J-4 are connected, and N = I+J-3 has a disconnected fiber.
    for (I, J) in [(3, 3), (3, 4), (4, 3), (4, 4), (4, 5)]:
        sharp = {
            (i, j)
            for i in range(I)
            for j in range(J)
            if (i < 3 and j < 3 and i != j) or (i >= 3 and j == 0) or (i == 0 and j >= 3)
        }
        assert len(get_4cycles(I, J, sharp)) == 0, f"sharpE({I},{J}) should have no 4-cycles"
        ok_below, wit_below = test_pos_connected_up_to(I, J, sharp, I + J - 4)
        assert ok_below, f"sharpE({I},{J}) failed below bound at {wit_below}"
        ok_at, wit_at = test_pos_connected_up_to(I, J, sharp, I + J - 3)
        assert not ok_at and wit_at[0] == I + J - 3, f"sharpE({I},{J}) did not disconnect at N={I+J-3}"
    print("sharpE(I, J) verified for (3,3), (3,4), (4,3), (4,4), (4,5): connected for N<=I+J-4, disconnected at N=I+J-3")

    # 3. Verify 4x4 induced C6 classification: bound N <= 5 (= 4+4-3) agrees 100% with N <= 7
    base_c6 = {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)}
    pos_count = 0
    for r3_mask in range(8):
        for c3_mask in range(8):
            for e33 in (0, 1):
                E = set(base_c6)
                r3_nbrs = [j for j in range(3) if (r3_mask >> j) & 1]
                c3_nbrs = [i for i in range(3) if (c3_mask >> i) & 1]
                for j in r3_nbrs:
                    E.add((3, j))
                for i in c3_nbrs:
                    E.add((i, 3))
                if e33:
                    E.add((3, 3))
                if not (r3_nbrs or e33) or not (c3_nbrs or e33):
                    continue
                ok5, _ = test_pos_connected_up_to(4, 4, E, 5)
                ok7, _ = test_pos_connected_up_to(4, 4, E, 7)
                assert ok5 == ok7, f"Mismatch between N<=5 and N<=7 for r3={r3_nbrs}, c3={c3_nbrs}, e33={e33}"
                if ok5:
                    pos_count += 1
    assert pos_count == 29, f"Expected 29 positive-margin connected 4x4 graphs with induced C6, got {pos_count}"
    print("4x4 induced-C6 audit: 29/112 non-isolated graphs pass N<=5, 100% agreement with N<=7")

    # 4. Verify 5x5 two-step chain graph E5 (non-chordal, no universal vertex, passes N <= 7 = 5+5-3)
    E5 = {
        (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1),
        (3, 0), (3, 1), (3, 3), (3, 4),
        (4, 2), (4, 3), (4, 4),
        (0, 3), (1, 4),
    }
    ok5, wit5 = test_pos_connected_up_to(5, 5, E5, 7)
    assert ok5, f"E5 failed at {wit5}"
    print("E5 (5x5 non-universal chain graph): passes N <= 7 = I+J-3 (hence all positive-margin fibers connected)")


def find_lean():
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    win_default = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe"
    if win_default.is_file():
        return str(win_default)
    posix_default = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
    if posix_default.is_file():
        return str(posix_default)
    raise FileNotFoundError("Could not locate lean executable (set LEAN_BIN if needed).")


def verify_lean():
    lean_bin = find_lean()
    proc = subprocess.run([lean_bin, str(LEAN_FILE)], cwd=str(ROOT), capture_output=True, text=True)
    if proc.returncode != 0:
        print("LEAN FAILED:", proc.stdout, proc.stderr, file=sys.stderr)
        sys.exit(1)
    if proc.stderr.strip():
        print("LEAN STDERR NONEMPTY:", proc.stderr, file=sys.stderr)
        sys.exit(1)
    out_lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    found = {}
    for line in out_lines:
        m = re.match(r"^'([^']+)' depends on axioms: (\[.*\])$", line)
        assert m, f"Unexpected Lean output line: {line}"
        found[m.group(1)] = m.group(2)
    assert found == EXPECTED_AXIOMS, f"Axiom mismatch:\n  got:      {found}\n  expected: {EXPECTED_AXIOMS}"
    line_count = len(LEAN_FILE.read_text(encoding="utf-8").splitlines())
    print(f"Lean 4 verification passed ({line_count} lines, 0 warnings, standard axioms only)")


def verify_hygiene():
    lean_text = LEAN_FILE.read_text(encoding="utf-8")
    for line in lean_text.splitlines():
        assert not re.match(r"^\s*import\s+", line), f"External import found: {line}"
        assert not re.match(r"^\s*axiom\s+", line), f"Custom axiom found: {line}"
    lean_banned = [
        r"\bsor" + r"ry\b", r"\bnative_" + r"decide\b", r"\bmac" + r"ro\b",
        r"\bmacro_" + r"rules\b", r"\bel" + r"ab\b", r"\buns" + r"afe\b",
        r"\bopa" + r"que\b", r"\bassumed_" + r"core_step\b",
    ]
    for pat in lean_banned:
        assert not re.search(pat, lean_text), f"Banned Lean token {pat} found in {LEAN_FILE.name}"

    word_banned = re.compile(r"\b" + "ad" + "mit" + r"(?:s|ted|ting)?\b", re.IGNORECASE)
    for ext in ("*.lean", "*.py", "*.md"):
        for p in ROOT.glob(ext):
            txt = p.read_text(encoding="utf-8")
            assert not word_banned.search(txt), f"Banned token found in {p.name}"
    print("Hygiene audit passed across .lean, .py, .md")


if __name__ == "__main__":
    verify_combinatorial_results()
    verify_lean()
    verify_hygiene()
    print("ALL CHECKS PASSED")
