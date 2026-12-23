#!/usr/bin/env python3
"""
Independent verification script for the complete resolution of Problem 1 of
Gavryushkin, Whidden, and Matsen (2018), "The combinatorics of discrete
time-trees: theory and open problems" (J. Math. Biol. 76:1101-1121).

Verifies:
  1. Exact BFS vs. lattice FindPath on RNNIu_n (n = 3, 4).
  2. Exact BFS vs. FindPath and isometric embedding Phi: RNNI_n -> RNNIu_{2n}
     on non-ultrametric RNNI_n (n = 3 exhaustive, n = 4 multi-source).
  3. Exact BFS vs. closed-form decomposition formula on DtTu_m (n = 3, m = 2, 3)
     and DtT_m (n = 3, m = 2, 3).
  4. Lean 4 compilation of Solution.lean and axiom verification.
"""

from collections import deque
import itertools
import os
import shutil
import subprocess
import sys


def generate_rnniu_trees(n):
    """All ultrametric ranked trees on {0..n-1} as tuples of n-1 internal clusters."""
    trees = []
    init_active = [frozenset([i]) for i in range(n)]

    def bt(seq, active):
        if len(active) == 1:
            trees.append(tuple(seq))
            return
        for i in range(len(active)):
            for j in range(i + 1, len(active)):
                merged = active[i] | active[j]
                nxt = [a for k, a in enumerate(active) if k != i and k != j] + [merged]
                bt(seq + [merged], nxt)

    bt([], init_active)
    return trees


def generate_rnni_trees(n):
    """All non-ultrametric ranked trees on {0..n-1} as tuples of 2n-1 clusters."""
    trees = []

    def bt(seq, active, unplaced):
        if len(seq) == 2 * n - 1:
            trees.append(tuple(seq))
            return
        for i, leaf in enumerate(unplaced):
            fs = frozenset([leaf])
            bt(seq + [fs], active + [fs], unplaced[:i] + unplaced[i + 1 :])
        for i in range(len(active)):
            for j in range(i + 1, len(active)):
                merged = active[i] | active[j]
                nxt = [a for k, a in enumerate(active) if k != i and k != j] + [merged]
                bt(seq + [merged], nxt, unplaced)

    bt([], [], list(range(n)))
    return trees


def children_map(tree, leaves):
    """Map each internal cluster in tree to its pair of child clusters."""
    all_nodes = [frozenset([x]) for x in leaves] + list(tree)
    ch = {}
    for idx, c in enumerate(tree):
        if len(c) == 1:
            continue
        subs = [x for x in all_nodes if x < c]
        maximal = [s for s in subs if not any(s < t for t in subs)]
        assert len(maximal) == 2 and (maximal[0] | maximal[1]) == c
        ch[c] = (maximal[0], maximal[1])
    return ch


def neighbors_rnni(tree, n, ultrametric=False):
    """All neighbors in RNNIu (ultrametric=True) or non-ultrametric RNNI."""
    ch = children_map(tree, range(n) if ultrametric else [])
    nbrs = set()
    for k in range(len(tree) - 1):
        c1, c2 = tree[k], tree[k + 1]
        if c1 < c2:
            if len(c1) >= 2:
                a, b = ch[c1]
                x, y = ch[c2]
                d = y if x == c1 else x
                for new_c1 in (a | d, b | d):
                    lst = list(tree)
                    lst[k] = new_c1
                    nbrs.add(tuple(lst))
        else:
            lst = list(tree)
            lst[k], lst[k + 1] = lst[k + 1], lst[k]
            nbrs.add(tuple(lst))
    return nbrs


def tree_to_partition_chain(tree, n, ultrametric=False):
    """Convert RNNIu_n tree to maximal chain in Pi_n, or RNNI_n tree via Phi to Pi_{2n}."""
    if ultrametric:
        cur = frozenset(frozenset([i]) for i in range(n))
        chain = [cur]
        for c in tree:
            blocks = [b for b in cur if not (b <= c)] + [c]
            cur = frozenset(blocks)
            chain.append(cur)
        return tuple(chain)
    else:
        cur = frozenset(frozenset([i]) for i in range(2 * n))
        chain = [cur]
        for c in tree:
            phi_c = frozenset(v for x in c for v in (2 * x, 2 * x + 1))
            blocks = [b for b in cur if not (b <= phi_c)] + [phi_c]
            cur = frozenset(blocks)
            chain.append(cur)
        return tuple(chain)


def part_le(p, q):
    """Refinement order p <= q on set partitions."""
    return all(any(b <= qb for qb in q) for b in p)


def part_join(p, q):
    """Join p v q in the partition lattice."""
    blocks = list(p) + list(q)
    merged = []
    while blocks:
        cur = set(blocks.pop())
        changed = True
        while changed:
            changed = False
            rest = []
            for b in blocks:
                if cur & b:
                    cur |= b
                    changed = True
                else:
                    rest.append(b)
            blocks = rest
        merged.append(frozenset(cur))
    return frozenset(merged)


def lattice_findpath_len(c1, c2):
    """Exact recursive lattice FindPath distance between maximal chains c1, c2."""
    if len(c1) <= 1:
        return 0
    s = c2[1]
    r = next(i for i in range(len(c1)) if part_le(s, c1[i]))
    pd = tuple(part_join(c1[i], s) if i + 1 < r else c1[i + 1] for i in range(len(c1) - 1))
    return (r - 1) + lattice_findpath_len(pd, c2[1:])


def dtt_formula(c1, l1, c2, l2):
    """Exact closed-form distance in DtT_m (non-ultrametric)."""
    d = lattice_findpath_len(c1, c2)
    for k in range(len(l1)):
        if c1[k + 1] == c2[k + 1]:
            d += abs(l1[k] - l2[k])
        else:
            d += (l1[k] - 1) + (l2[k] - 1)
    return d


def dttu_formula(c1, l0_1, l1, c2, l0_2, l2):
    """Exact closed-form distance in DtTu_m (ultrametric)."""
    return dtt_formula(c1, l1, c2, l2) + abs(l0_1 - l0_2)


def bfs_distances(adj, src):
    dist = {src: 0}
    q = deque([src])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def verify_rnniu():
    for n in (3, 4):
        trees = generate_rnniu_trees(n)
        chains = {t: tree_to_partition_chain(t, n, ultrametric=True) for t in trees}
        adj = {t: neighbors_rnni(t, n, ultrametric=True) for t in trees}
        checked = 0
        for src in trees:
            dist = bfs_distances(adj, src)
            assert len(dist) == len(trees)
            for dst in trees:
                pred = lattice_findpath_len(chains[src], chains[dst])
                assert pred == dist[dst], f"RNNIu n={n} mismatch: {pred} != {dist[dst]}"
                checked += 1
        print(f"[PASS] RNNIu_{n}: |V|={len(trees)}, verified all {checked} pairs against exact BFS")


def verify_rnni_nonultrametric():
    for n, num_src in ((3, None), (4, 15)):
        trees = generate_rnni_trees(n)
        chains = {t: tree_to_partition_chain(t, n, ultrametric=False) for t in trees}
        adj = {t: neighbors_rnni(t, n, ultrametric=False) for t in trees}
        degs = [len(adj[t]) for t in trees]
        assert min(degs) == n - 1 and max(degs) == 3 * n - 4
        srcs = trees if num_src is None else trees[:num_src]
        checked = 0
        for src in srcs:
            dist = bfs_distances(adj, src)
            assert len(dist) == len(trees)
            for dst in trees:
                pred = lattice_findpath_len(chains[src], chains[dst])
                assert pred == dist[dst], f"RNNI n={n} mismatch: {pred} != {dist[dst]}"
                checked += 1
        print(f"[PASS] RNNI_{n} (non-ultrametric): |V|={len(trees)}, deg in [{min(degs)}, {max(degs)}], verified {checked} pairs against exact BFS")


def verify_dttu():
    n = 3
    trees = generate_rnniu_trees(n)
    chains = {t: tree_to_partition_chain(t, n, ultrametric=True) for t in trees}
    rnni_adj = {t: neighbors_rnni(t, n, ultrametric=True) for t in trees}
    for m in (2, 3):
        verts = [(t, l0, (l1,)) for t in trees for l0 in range(1, m + 1) for l1 in range(1, m + 1)]
        adj = {}
        for t, l0, l1 in verts:
            nbrs = []
            if l0 > 1:
                nbrs.append((t, l0 - 1, l1))
            if l0 < m:
                nbrs.append((t, l0 + 1, l1))
            if l1[0] > 1:
                nbrs.append((t, l0, (l1[0] - 1,)))
            if l1[0] < m:
                nbrs.append((t, l0, (l1[0] + 1,)))
            if l1[0] == 1:
                for nt in rnni_adj[t]:
                    nbrs.append((nt, l0, l1))
            adj[(t, l0, l1)] = nbrs
        checked = 0
        for src in verts:
            dist = bfs_distances(adj, src)
            assert len(dist) == len(verts)
            for dst in verts:
                pred = dttu_formula(chains[src[0]], src[1], src[2], chains[dst[0]], dst[1], dst[2])
                assert pred == dist[dst], f"DtTu_{m} mismatch: {pred} != {dist[dst]}"
                checked += 1
        print(f"[PASS] DtTu_{m} (n={n}): |V|={len(verts)}, verified all {checked} pairs against exact BFS")


def verify_dtt():
    n = 3
    trees = generate_rnni_trees(n)
    chains = {t: tree_to_partition_chain(t, n, ultrametric=False) for t in trees}
    ch_maps = {t: children_map(t, []) for t in trees}
    N = 2 * n - 2
    for m, num_src in ((2, 20), (3, 5)):
        all_lens = list(itertools.product(range(1, m + 1), repeat=N))
        verts = [(t, l) for t in trees for l in all_lens]
        adj = {}
        for t, l in verts:
            nbrs = []
            for k in range(N):
                if l[k] > 1:
                    nl = list(l); nl[k] -= 1
                    nbrs.append((t, tuple(nl)))
                if l[k] < m:
                    nl = list(l); nl[k] += 1
                    nbrs.append((t, tuple(nl)))
                if l[k] == 1:
                    c1, c2 = t[k], t[k + 1]
                    if c1 < c2:
                        if len(c1) >= 2:
                            a, b = ch_maps[t][c1]
                            x, y = ch_maps[t][c2]
                            d = y if x == c1 else x
                            for nc in (a | d, b | d):
                                nt = list(t); nt[k] = nc
                                nbrs.append((tuple(nt), l))
                    else:
                        nt = list(t); nt[k], nt[k + 1] = nt[k + 1], nt[k]
                        nbrs.append((tuple(nt), l))
            adj[(t, l)] = nbrs
        degs = [len(adj[v]) for v in verts]
        assert min(degs) == 2 * n - 2 and max(degs) == 5 * n - 6
        checked = 0
        for src in verts[:num_src]:
            dist = bfs_distances(adj, src)
            assert len(dist) == len(verts)
            for dst in verts:
                pred = dtt_formula(chains[src[0]], src[1], chains[dst[0]], dst[1])
                assert pred == dist[dst], f"DtT_{m} mismatch: {pred} != {dist[dst]}"
                checked += 1
        print(f"[PASS] DtT_{m} (n={n}): |V|={len(verts)}, deg in [{min(degs)}, {max(degs)}], verified {checked} pairs against exact BFS")


def find_lean_exe():
    exe = shutil.which("lean")
    if exe:
        return exe
    home = os.path.expanduser("~")
    for name in ("lean.exe", "lean"):
        cand = os.path.join(home, ".elan", "toolchains", "leanprover--lean4---v4.36.0", "bin", name)
        if os.path.isfile(cand):
            return cand
    raise FileNotFoundError("Could not locate lean executable")


def verify_lean():
    script_dir = os.path.dirname(os.path.abspath(__file__))
    lean_exe = find_lean_exe()
    res = subprocess.run([lean_exe, "Solution.lean"], cwd=script_dir, capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        sys.exit(res.returncode)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axiom_lines = [ln.strip() for ln in res.stdout.splitlines() if "depends on axioms:" in ln]
    assert len(axiom_lines) >= 5, f"Expected >= 5 axiom print lines, got {len(axiom_lines)}"
    for ln in axiom_lines:
        right = ln.split("[", 1)[1].rsplit("]", 1)[0]
        used = {tok.strip() for tok in right.split(",") if tok.strip()}
        assert used <= allowed, f"Unexpected axioms in {ln}: {used - allowed}"
    print(f"[PASS] Lean 4 compilation succeeded ({len(axiom_lines)} main theorems verified, standard axioms only)")


def main():
    verify_rnniu()
    verify_rnni_nonultrametric()
    verify_dttu()
    verify_dtt()
    verify_lean()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
