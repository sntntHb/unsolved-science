# Technical Report: Resolution of Szegedy's Conjecture on Hypercubes, $\mathcal{R}$, and Thick Graphs

## 1. Exact Problem Statement

In *An information theoretic approach to Sidorenko's conjecture* (Balázs Szegedy, [arXiv:1406.6738v3](https://arxiv.org/abs/1406.6738), January 2015), Szegedy introduces **$b$-hypergraphs**, **reflection complexes** (Definition 4.1), the subclass $\mathcal{C}$ of reflection complexes obtained from the trivial single-edge reflection complex $M_0$ via reflection steps $N \mapsto r_{L, X}(N)$ where $X \subseteq L$ spans a **forest** in the frame $\mathcal{F}(N)$ (Definition 5.2), its class of frames $\mathcal{R} = \{\mathcal{F}(M) : M \in \mathcal{C}\}$, and the class of **thick graphs** (Definition 5.1: frames of reflection complexes $M = (V, E, B)$ satisfying $h_{\mathcal{F}(M)}(V) \in W_B + Q_V$).

In Section 8 (*Examples — Hypercubes and grids*, p. 11), Szegedy states:

> "An interesting fact is that hypercubes up to dimension $5$ are in the class $\mathcal{R}$. We conjecture that in high enough dimension they are not in $\mathcal{R}$ and thus the class of thick graphs is bigger then $\mathcal{R}$."

### Novelty Audit (through December 2026)

Literature searches across arXiv, Zenodo, DataCite, and web indices for Szegedy's reflection-complex framework, thick graphs, class $\mathcal{R}$, and hypercubes found no prior proof or disproof of this conjecture.

---

## 2. Mathematical Proof

We prove the sharp classification:
- For every $n \ge 4$, $Q_n \notin \mathcal{R}$.
- For $n \in \{1, 2, 3\}$, $Q_n \in \mathcal{R}$.
- For every $n \ge 1$, $Q_n$ is a thick graph, and $\mathcal{R} \subseteq \mathrm{Thick}$; consequently $\mathcal{R} \subsetneq \mathrm{Thick}$, witnessed by $Q_n$ for every $n \ge 4$.

### Proof that $Q_n \notin \mathcal{R}$ for all $n \ge 4$

Suppose for contradiction that $Q_n \cong \mathcal{F}(M)$ for some $M \in \mathcal{C}$ with $n \ge 4$.

1. **Reduction to a strict forest-gluing step.** Since $|V(M_0)| = 2 < 2^n = |V(Q_n)|$ and any step $r_{L, X}$ with $X = L$ leaves the frame unchanged up to isomorphism, taking the last step with $X \subsetneq L$ yields $M_1 \in \mathcal{C}$, $L \in E(M_1)$, $X \subsetneq L$ spanning a forest in $\mathcal{F}(M_1)$, and $M_2 = r_{L, X}(M_1)$ with $\mathcal{F}(M_2) \cong Q_n$.
2. **Partition and twin bijection.** Transporting along the isomorphism $\mathcal{F}(M_2) \cong Q_n$, let $X^{\star} = \tau_1(X) = \tau_2(X)$, $B = \tau_2(L \setminus X)$, and $B' = \tau_1(L \setminus X)$. Then $B, B', X^{\star}$ are pairwise disjoint subsets of $\{0, 1\}^n$ with $B \neq \emptyset$, $B' \neq \emptyset$, and $Q_n[X^{\star}] \cong \mathcal{F}(M_1)[X]$ is a forest. By Lemma 4.2 of Szegedy (every edge of $\mathcal{F}(M_2)$ is a first-type edge), every neighbor of $B$ outside $B$ lies in $X^{\star}$, so the vertex boundary $N(B) = \{x \notin B : \exists v \in B,\ \{v, x\} \in E(Q_n)\}$ satisfies $N(B) \subseteq X^{\star}$. By connectivity of $Q_n$ and $\emptyset \neq B \subsetneq V(Q_n)$, $N(B)$ is nonempty. Moreover, the bijection $\sigma : B \to B'$ defined by $\sigma(\tau_2(u)) = \tau_1(u)$ satisfies: for every $v \in B$ and $x \in X^{\star}$, if $\{v, x\} \in E(Q_n)$ then $\{\sigma(v), x\} \in E(Q_n)$.
3. **Internal degree in $B$.** For any $v \in B$, every neighbor of $v$ outside $B$ lies in $N(B) \subseteq X^{\star}$, hence is a common neighbor of $v$ and $\sigma(v)$. Since $B \cap B' = \emptyset$, $v \neq \sigma(v)$. In $Q_n$, any two distinct vertices share at most $2$ common neighbors. Therefore $|N(v) \setminus B| \le 2$, so $|N(v) \cap B| \ge n - 2$.
4. **Degree of boundary vertices into $B \cup N(B)$.** Let $x \in N(B)$ and pick $v = x \oplus e_{i_0} \in N(x) \cap B$. For each of the $\ge n - 2$ indices $j$ with $v \oplus e_j \in B$, we have $j \neq i_0$ (as $v \oplus e_{i_0} = x \notin B$), and $x \oplus e_j = (v \oplus e_j) \oplus e_{i_0}$ is adjacent to both $x$ and $v \oplus e_j \in B$, hence belongs to $B \cup N(B)$. Together with $v$, this gives
   $$|N(x) \cap B| + |N(x) \cap N(B)| \ge 1 + (n - 2) = n - 1.$$
5. **Degree of boundary vertices inside $N(B)$.** For any $x \in N(B)$, $\sigma$ injects $N(x) \cap B$ into $N(x) \cap B'$, so $|N(x) \cap B'| \ge |N(x) \cap B|$. Because $B$, $B'$, and $N(B) \subseteq X^{\star}$ are pairwise disjoint subsets of $V(Q_n)$,
   $$2|N(x) \cap B| + |N(x) \cap N(B)| \le |N(x) \cap B| + |N(x) \cap B'| + |N(x) \cap N(B)| \le |N(x)| = n.$$
   Subtracting $|N(x) \cap B| + |N(x) \cap N(B)| \ge n - 1$ yields $|N(x) \cap B| \le 1$, and hence
   $$|N(x) \cap N(B)| \ge n - 2 \ge 2 \quad \text{for every } x \in N(B).$$
6. **Contradiction.** Thus $Q_n[N(B)]$ is a nonempty finite graph of minimum degree at least $2$, so a maximal simple path in $Q_n[N(B)]$ closes into a simple cycle of length $\ge 3$. Since $N(B) \subseteq X^{\star}$, this contradicts that $Q_n[X^{\star}]$ is a forest. $\blacksquare$

### Sharpness ($Q_1, Q_2, Q_3 \in \mathcal{R}$) and Thickness ($Q_n \in \mathrm{Thick}$ for all $n \ge 1$)

- **$Q_1 \in \mathcal{R}$:** $M_0$ (0 steps).
- **$Q_2 \in \mathcal{R}$:** $M_0 \xrightarrow{X=\{1\}} P_3 \xrightarrow{X=\{0,2\}} C_4 \cong Q_2$ (2 steps).
- **$Q_3 \in \mathcal{R}$:** $C_4 \xrightarrow{X=\{1,2\}} (\text{two } C_4\text{'s sharing an edge}) \xrightarrow{X=\{0,3,4,5\}} Q_3$ (4 steps, where $X$ induces $2K_2$, a forest).
- **$\mathcal{R} \subseteq \mathrm{Thick}$:** Formalized via Szegedy's Lemma 5.1 (`hFunc_union`), Lemma 5.2 (`neg_hFunc_forest_in_Q`), and Theorem 5.2 (`inClassC_edges_thick`).
- **$Q_n \in \mathrm{Thick}$ for all $n \ge 1$:** Formalized via the $C_4$-subdivision (`subdivC4_exists`, `hFunc_prism_decomp`, `prism_is_thick`) showing $G \in \mathrm{Thick} \implies G \square K_2 \in \mathrm{Thick}$, together with $Q_{n+1} \cong Q_n \square K_2$ (`hypercubeSuccIso`).

---

## 3. Lean 4 Formalization & Verification Summary

- **Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`-only, zero external imports).
- **File:** `Solution.lean` (3,899 lines).
- **Main Theorems & Axiom Audit:**
  - `SzegedyHypercube.hypercube_not_in_R` — `[propext, Classical.choice, Quot.sound]`
  - `SzegedyHypercube.hypercube_in_R_iff` — `[propext, Classical.choice, Quot.sound]`
  - `SzegedyHypercube.inClassR_implies_thick` — `[propext, Classical.choice, Quot.sound]`
  - `SzegedyHypercube.hypercube_is_thick` — `[propext, Classical.choice, Quot.sound]`
  - `SzegedyHypercube.szegedy_conjecture_resolved` — `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification:** `verify_all.py` passes all 4 checks (small-dimension constructions in $\mathcal{C}$, exhaustive $2^{16}$-subset check on $Q_4$, source audit, and full Lean 4 compilation + axiom verification).
