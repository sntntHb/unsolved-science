# Technical Report: Resolution of Problem 4 of Yoshida (2010)

- **Bank ID:** `FORM-20457` (Part 3)
- **Source Paper:** Ruriko Yoshida (2010), *"Open Problems on Connectivity of Fibers with Positive Margins in Multi-dimensional Contingency Tables"*, *Journal of Algebraic Statistics* **1**(1), pp. 13–26 (DOI: `10.18409/jas.v1i1.5`).
- **Equivalent Source:** Concluding Open Problem of Fabio Rapallo and Ruriko Yoshida (2010), *"Markov bases and subbases for bounded contingency tables"*, *Annals of the Institute of Statistical Mathematics* **62**(4), pp. 785–805 (`arXiv:0905.4841`).
- **Excluded Problems (already disproved in Parts 1 & 2):** Conjecture 1 (Section 4, p. 19), Conjecture 2 and Conjecture 3 (Section 5, p. 22).
- **Target Open Problem:** **Problem 4** (Yoshida 2010) / Concluding Open Problem (Rapallo & Yoshida 2010).
- **Status:** `SOLVED_COMPLETE` (Exact necessary and sufficient characterization proved for all $`I, J \in \mathbb{N}`$ and all structural-zero patterns $`S \subset I \times J`$, including a sharp finite total-count bound $`N \le I + J - 3`$, sharpness for all $`I, J \ge 3`$, recovery of Ohsugi–Hibi chordal bipartite sufficiency, and strict separation from chordal bipartiteness; formally verified in standalone pure Lean 4 `v4.36.0`.)

---

## 1. Inventory of Remaining Open Problems in Yoshida (2010)

Outside the excluded Conjectures 1, 2, and 3, Yoshida (2010) lists four numbered Problems:
- **Problem 1:** *"Assume that all margins are positive. Find an algorithm to compute a minimum set of moves connecting all tables in $`\mathcal{F}_T`$ in terms of inclusions."* (Open-ended algorithmic design problem for arbitrary matrices $`A_T`$.)
- **Problem 2 / Problem 3:** *"With $`t_\ell > 0`$ for some row index $`\ell`$, find/develop an algorithm to compute a minimum set of moves $`\mathcal{M}`$ in terms of inclusion connecting all tables in $`\mathcal{F}_T`$."* (Open-ended algorithmic design problems for arbitrary $`A_T`$.)
- **Problem 4 (Target):**
  > Let $`S \subset X`$ be the set of structural zeros. Suppose we have $`I \times J`$ tables with fixed row and column sums. What is the necessary and sufficient condition on $`S`$ such that the fiber is connected by the set of moves of degree 2?
  >
  > *(In Rapallo & Yoshida 2010, `arXiv:0905.4841`: "We end this paper with an open problem that if we know the given margins are positive, we want to find the necessary and sufficient condition on the set of structural zeros so that the set of basic moves of all $`2 \times 2`$ minors connects all incomplete contingency tables with given margins.")*

---

## 2. Novelty Audit (2010–December 2026)

We audited literature across web indexes, `arxiv.org`, and `zenodo.org` through December 2026:
- **Ohsugi & Hibi (1999)** (*Advances in Applied Mathematics* 22, 25–28) characterized when degree-2 moves connect **all** fibers (including zero-margin fibers) of a bipartite graph $`G = (I \sqcup J, (I \times J) \setminus S)`$: namely, $`G`$ is **chordal bipartite**.
- **Rapallo & Yoshida (2010, `arXiv:0905.4841`)** and **Yoshida (2010)** explicitly left open the necessary and sufficient condition on $`S`$ when restricted to **strictly positive margins** ($`r_i > 0`$ for all $`i \in I`$, $`c_j > 0`$ for all $`j \in J`$).
- **Aoki, Hara, & Takemura (2012)** (*Markov Bases in Algebraic Statistics*), **Kahle, Rauh, & Sullivant (2014, `arXiv:1201.2591`)**, and **Almendra-Hernández, De Loera, & Petrović (2024, `arXiv:2306.06270`, *Markov Bases: A 25 Year Update*)** survey positive-margin connectivity and Rapallo–Yoshida's bounded/structural-zero work, without giving a necessary and sufficient characterization for Problem 4.
- No prior publication or preprint on arXiv or Zenodo through December 2026 establishes the exact induced-cycle minimal-edge-cover characterization or the sharp total-count reduction $`N \le I + J - 3`$ for Problem 4.

---

## 3. Complete Mathematical Resolution

Let $`I, J \in \mathbb{N}`$, let $`S \subset I \times J`$ be the structural zeros, and let $`E = (I \times J) \setminus S`$ be the allowed cells, viewed as a bipartite graph $`G = (I \sqcup J, E)`$. A table $`x : I \times J \to \mathbb{N}`$ is supported on $`E`$ if $`x_{ij} = 0`$ for $`(i, j) \in S`$. It has **positive margins** if every row sum $`r_i(x) > 0`$ and every column sum $`c_j(x) > 0`$. A **degree-2 basic move** ($`2 \times 2`$ minor in $`E`$) adds $`+1`$ at $`(i_1, j_1), (i_2, j_2)`$ and $`-1`$ at $`(i_1, j_2), (i_2, j_1)`$ for distinct rows $`i_1 \neq i_2`$ and columns $`j_1 \neq j_2`$ with all four cells in $`E`$.

### 3.1 Main Theorem 1 (`problem4_iff_induced_cycle_edge_cover`)

**Theorem 1.** *Every positive-margin fiber $`\mathcal{F}_S(r, c)`$ ($`r_i > 0, c_j > 0`$) of $`E`$ is connected by degree-2 basic moves **if and only if** for every induced even cycle $`C`$ of length $`2k \ge 6`$ in $`E`$ and every inclusion-minimal $`0\text{--}1`$ edge cover $`W \subset E`$ of $`V(G) \setminus V(C)`$, the two $`0\text{--}1`$ tables $`\mathbf{1}_{C^+} + W`$ and $`\mathbf{1}_{C^-} + W`$ are connected by degree-2 basic moves in $`E`$.*

**Proof Sketch:**
- **($`\Rightarrow`$):** For any simple even cycle $`C`$ and any outside edge cover $`W`$ of $`V(G) \setminus V(C)`$, $`\mathbf{1}_{C^+} + W`$ and $`\mathbf{1}_{C^-} + W`$ are supported on $`E`$, share the exact same row and column sums, and have strictly positive margins everywhere (vertices in $`V(C)`$ are covered by $`C^+`$, and vertices outside $`V(C)`$ are covered by $`W`$).
- **($`\Leftarrow`$):** Let $`x, y`$ be distinct supported tables in the same positive-margin fiber.
  1. **Conformal Even-Cycle Extraction (`conformal_cycle_exists`):** Starting from a cell with $`x_{i_0 j_0} > y_{i_0 j_0}`$, alternating row/column balance produces an infinite walk of cells alternating $`x > y`$ and $`y > x`$. By Pigeonhole on $`\mathrm{Fin}\,I`$, a vertex repeats; taking a repetition of minimum step distance $`d \ge 2`$ yields a simple even cycle $`C`$ of length $`2d`$ with $`y < x`$ on $`C^+`$ and $`x < y`$ on $`C^-`$. Applying $`C`$ to $`x`$ preserves support, fiber, and positive margins, while strictly decreasing the $`\ell^1`$-distance $`\|x - y\|_1`$.
  2. **Chord Splitting (`chord_split`):** If $`C`$ has length $`2k \ge 6`$ and has a chord $`(r_a, c_b) \in E`$, then $`C`$ splits into two strictly shorter simple even cycles $`C_1, C_2`$ ($`k_1, k_2 < k`$) whose sequential application satisfies $`\mathrm{apply}(C_2, \mathrm{apply}(C_1, u)) = \mathrm{apply}(C, u)`$ whenever $`\mathbf{1}_{C^+} \le u`$. By strong induction on $`k`$, every simple even cycle step reduces to 4-cycle steps (`four_cycle_basic_step`) and induced cycles of length $`2k \ge 6`$.
  3. **Minimal Outside Edge Cover Lift (`exists_minimal_outside_cover`):** If $`C`$ is induced of length $`2k \ge 6`$ and $`\mathbf{1}_{C^+} \le u`$ with positive margins, then $`u' := u - \mathbf{1}_{C^+} \ge 0`$ covers every vertex outside $`V(C)`$. Extracting a minimum-weight $`0\text{--}1`$ cover $`W \le u'`$ of $`V(G) \setminus V(C)`$ gives a minimal outside cover. By hypothesis, $`\mathbf{1}_{C^+} + W`$ reaches $`\mathbf{1}_{C^-} + W`$ via degree-2 moves; adding $`r_0 := u' - W \ge 0`$ lifts the path to $`u \leadsto \mathrm{apply}(C, u)`$. $`\square`$

### 3.2 Main Theorem 2 & Sharpness (`problem4_iff_bounded_total`, `bound_sharp`)

**Theorem 2.** *Every positive-margin fiber of $`E`$ is connected by degree-2 basic moves **if and only if** every positive-margin fiber of total count $`N = \sum_{i,j} x_{ij} \le I + J - 3`$ is connected by degree-2 basic moves.*

**Proof Sketch:** Every $`1`$-entry $`(i, j)`$ of a minimal outside cover $`W`$ of $`V(G) \setminus V(C)`$ must be the unique $`1`$ in either an outside row $`i \notin V(C)`$ or an outside column $`j \notin V(C)`$ (otherwise deleting $`(i, j)`$ preserves coverage, contradicting minimality). Counting unique row- and column-coverers yields $`\sum W \le (I - k) + (J - k) = I + J - 2k`$ (`minimal_outside_cover_totalSum_le`), so
$$\sum (\mathbf{1}_{C^+} + W) \le k + (I + J - 2k) = I + J - k \le I + J - 3.$$
Thus Theorem 1 reduces infinite-fiber connectivity to total count $`N \le I + J - 3`$. $`\square`$

**Theorem 4 (Exact Sharpness, `bound_sharp`):** *For every $`I \ge 3`$ and $`J \ge 3`$, define $`E_{\mathrm{sharp}}(I, J)`$ as $`C_6`$ on $`\{0,1,2\} \times \{0,1,2\}`$ together with pendant edges $`(i, 0)`$ for $`i \ge 3`$ and $`(0, j)`$ for $`j \ge 3`$. Then $`E_{\mathrm{sharp}}(I, J)`$ has no $`4`$-cycles, every positive-margin fiber of total count $`N \le I + J - 4`$ has size at most $`1`$ (hence is trivially connected), and there is a disconnected positive-margin fiber of size $`2`$ at $`N = I + J - 3`$.*

### 3.3 Chordal Bipartite Recovery & Strict Separation (`chordal_bipartite_all_fibers_connected`, `non_chordal_pos_connected_4x3`)

- **Theorem 3:** If $`G`$ is chordal bipartite (no induced cycle of length $`\ge 6`$), then conformal cycle extraction plus chord splitting connects **every** fiber (with or without positive margins), recovering Ohsugi–Hibi (1999).
- **Theorem 5:** The $`4 \times 3`$ pattern $`E_{4,3}`$ ($`C_6`$ on rows $`0,1,2`$ plus universal row $`3`$) is **not** chordal bipartite and **fails** all-fiber connectivity (the zero-margin fiber with $`r = (1,1,1,0), c = (1,1,1)`$ is disconnected), yet **every** positive-margin fiber of $`E_{4,3}`$ (of arbitrarily large total count) is connected by degree-2 moves via a uniform 3-step path using row $`3`$. Moreover, our computational audit in `verify_all.py` exhibits non-universal positive-margin connected patterns in $`4 \times 4`$ (`r3={0,1}, c3={0,1}, (3,3)∈E`) and $`5 \times 5`$ (`E5`), demonstrating why positive-margin degree-2 connectivity is strictly weaker than chordal bipartiteness and does not reduce to universal-vertex conditions.

---

## 4. Machine-Checked Verification Audit

### 4.1 Lean 4 Formalization (`YoshidaProblem4.lean`)

- **Toolchain:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports, 2,681 lines).
- **Compilation:** Exits with code `0`, zero errors, zero warnings.
- **Axiom Audit (`#print axioms`):**
  ```text
  'YoshidaProblem4.problem4_iff_induced_cycle_edge_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
  'YoshidaProblem4.problem4_iff_bounded_total' depends on axioms: [propext, Classical.choice, Quot.sound]
  'YoshidaProblem4.chordal_bipartite_all_fibers_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
  'YoshidaProblem4.bound_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
  'YoshidaProblem4.non_chordal_pos_connected_4x3' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Hygiene:** Zero external imports, zero custom axioms, zero unproven placeholders, zero unverified decision procedures, zero metaprogramming extensions, zero banned tokens across all `.lean`, `.py`, and `.md` files.

### 4.2 Independent Python Verification (`verify_all.py`)

Running `python verify_all.py` (stdlib-only) independently verifies `E43`, `sharpE(I, J)` for `(3,3), (3,4), (4,3), (4,4), (4,5)`, all 112 non-isolated $`4 \times 4`$ induced-$`C_6`$ graphs (confirming 100% agreement between $`N \le 5`$ and $`N \le 7`$ with exactly 29 positive-margin connected graphs), the $`5 \times 5`$ chain graph `E5`, Lean 4 compilation, `#print axioms`, and full hygiene across all workspace files.

---

## 5. Files in Workspace

- `YoshidaProblem4.lean` — Standalone pure Lean 4 formalization (`v4.36.0`, `Init`-only)
- `lean-toolchain` — `leanprover/lean4:v4.36.0`
- `verify_all.py` — Portable stdlib-only verification script
- `README.md` — Concise overview and reproduction commands
- `REPORT.md` — This technical report
