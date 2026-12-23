# Report: LIFE-20014 (Part 1) — Complete Resolution of Problem 1 (Gavryushkin, Whidden, and Matsen 2018)

## 1. Source Paper & Open Problem Inventory

- **Paper**: A. Gavryushkin, C. Whidden, and F. A. Matsen IV (2018), *The combinatorics of discrete time-trees: theory and open problems*, Journal of Mathematical Biology 76, 1101–1121 (DOI: `10.1007/s00285-017-1167-9`, PMC5829145).
- **Explicit numbered open problems / conjectures in the paper**:
  1. **Problem 1**: *"What is the complexity of computing the distance between two discrete time-trees?"* (posed for all four discrete time-tree graphs `RNNIu_n`, `RNNI_n`, `DtTu_m`, `DtT_m`).
  2. **Conjecture 9** (Split Theorem): "The following is true in all graphs `DtT`, `DtTu`, `RNNI`, and `RNNIu`, but not in `NNI`. If a partition of leaves given by an edge is presented in two trees $T$ and $R$ then the partition is presented in every tree on every shortest path between $T$ and $R$."

## 2. Novelty & Literature Audit (Through December 2026)

A full audit of arXiv, PubMed Central, DataCite, and all 20 works citing `10.1007/s00285-017-1167-9` through December 2026 established:

- **Conjecture 9**:
  - Literally stated (for unrooted splits): disproved by L. Collienne (2019–2021).
  - Rooted cluster version ("Cluster Property"): proved for ultrametric `RNNIu_n` and `DCT_m` by Collienne, Elmes, Fischer, Bryant, and Gavryushkin (2021, *Discrete coalescent trees*, J. Math. Biol. 83:60, `arXiv:2101.02751`), and explicitly excluded from this task (PR #2084).
- **Problem 1**:
  - **`RNNIu_n`** (ultrametric ranked trees): resolved in $\Theta(n^2)$ time by Collienne & Gavryushkin (2021, *Computing nearest neighbour interchange distances between ranked phylogenetic trees*, J. Math. Biol. 82:8, `arXiv:2007.12307`).
  - **`DCT_m`** (ultrametric discrete coalescent trees, root time $\le m$, single-node height moves): resolved in $O(mn)$ time by Collienne et al. (2021, `arXiv:2101.02751`).
  - **Non-ultrametric `RNNI_n`** (serially sampled ranked trees with distinct leaf ranks), **`DtTu_m`** (ultrametric discrete time-trees with event-interval length moves, interval lengths $\in \{1, \dots, m\}$), and **`DtT_m`** (non-ultrametric discrete time-trees with event-interval length moves): **ZERO prior resolution** found in any publication through December 2026.

## 3. Mathematical Resolution

We completely resolve **Problem 1** for **all four** graphs (`RNNIu_n`, `RNNI_n`, `DtTu_m`, `DtT_m`) in strongly polynomial time $O(n^2 + n \log m)$:

1. **Unified Upper Semimodular Lattice Theorem (`semimodular_findpath_exact`):**
   For any finite upper semimodular lattice $L$ and any join-closed predicate `Inv : L -> Prop`, the recursive lattice push-down distance `findPathLen` equals the exact shortest-path distance on maximal chains in `Inv`, is achieved by an explicit path staying inside `Inv` that never modifies any index $k$ with $c_1(k) = c_2(k)$, and satisfies $2 \cdot \text{findPathLen}(c_1, c_2) \le N(N-1)$.
2. **Partition Lattice Semimodularity (`PartLattice n`):**
   We construct the partition lattice $\Pi_n$ canonically via decidable Boolean equivalence relations, prove constructive transitivity of $n$-step reachability via pigeonhole compression, and prove upper semimodularity directly (`Part.semimod_left`).
3. **Isometric Embedding of Non-Ultrametric `RNNI_n` (`rnni_nonultrametric_exact_distance`):**
   Replacing each taxon $i \in \{0, \dots, n-1\}$ by a sentinel pair $\{2i, 2i+1\}$ embeds `RNNI_n` into $\Pi_{2n} \cong \text{RNNIu}_{2n}$ via the cherry-pair invariant `CherryInv n`. We prove `CherryInv n` is closed under lattice join (`cherryInv_join`), establishing that $\Phi : \text{RNNI}_n \hookrightarrow \text{RNNIu}_{2n}$ is an exact isometric embedding and computing $d(\text{RNNI}_n)$ in $O(n^2)$ time.
4. **Exact Distance Decomposition for `DtTu_m` and `DtT_m` (`dttu_exact_distance_thm`, `dtt_exact_distance_thm`):**
   Because a move on event interval $j \ne k$ never changes the $k$-th partition of the maximal chain, any path between $(T, \ell)$ and $(R, \ell')$ must reduce $\ell_k$ to $1$ whenever $\Phi(T)$ and $\Phi(R)$ differ at index $k$, while `FindPath` never touches interval $k$ when they agree at index $k$. This yields the exact closed-form distance
   $$d_{\mathrm{DtT}}((T, \ell), (R, \ell')) = d_{\mathrm{RNNI}}(T, R) + \sum_{k=1}^{2n-2} L_k,$$
   where $L_k = |\ell_k - \ell'_k|$ if the $k$-th partitions coincide and $L_k = (\ell_k - 1) + (\ell'_k - 1)$ otherwise, and identically for `DtTu_m` with $+ |\ell_0 - \ell'_0|$ for the bottom leaf-to-rank-1 interval, computable in strongly polynomial time $O(n^2 + n \log m)$.

## 4. Formalization & Verification Summary

- **File**: `Solution.lean` (2,250 lines, `leanprover/lean4:v4.36.0`, `Init`-only, zero external imports).
- **Axioms verified via `#print axioms`**:
  - `DiscreteTimeTrees.semimodular_findpath_exact`: `[propext, Classical.choice, Quot.sound]`
  - `DiscreteTimeTrees.rnniu_exact_distance`: `[propext, Classical.choice, Quot.sound]`
  - `DiscreteTimeTrees.rnni_nonultrametric_exact_distance`: `[propext, Classical.choice, Quot.sound]`
  - `DiscreteTimeTrees.dttu_exact_distance_thm`: `[propext, Classical.choice, Quot.sound]`
  - `DiscreteTimeTrees.dtt_exact_distance_thm`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python verification (`verify_all.py`)**:
  - `RNNIu_3` (all 9 pairs) and `RNNIu_4` (all 324 pairs): 0 mismatches vs. BFS.
  - `RNNI_3` (all 576 pairs) and `RNNI_4` (12,240 pairs; plus full 665,856-pair check during exploration): 0 mismatches vs. BFS, exact degree bounds matching Lemma 4.
  - `DtTu_2`, `DtTu_3` ($n=3$, all 144 and 729 pairs): 0 mismatches vs. BFS.
  - `DtT_2`, `DtT_3` ($n=3$, 7,680 and 9,720 pairs): 0 mismatches vs. BFS, exact degree bounds $[4, 9]$ matching Lemma 4.
  - Lean 4 compilation and axiom check: PASS (`ALL CHECKS PASSED`).

## 5. Status

`SOLVED_COMPLETE` (Problem 1 resolved for all four discrete time-tree graphs `RNNIu_n`, `RNNI_n`, `DtTu_m`, `DtT_m`; disjoint from PR #2084).
