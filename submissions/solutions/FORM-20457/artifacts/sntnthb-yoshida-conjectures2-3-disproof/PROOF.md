# Technical Report: Disproof of Conjectures 2 and 3 of Yoshida (2010)

**Target Problem:** `FORM-20457` Part 2 — Ruriko Yoshida (2010), *"Open Problems on Connectivity of Fibers with Positive Margins in Multi-dimensional Contingency Tables"*, Journal of Algebraic Statistics **1**(1), pp. 13–26 (DOI: `10.18409/jas.v1i1.5`).  
**Equivalence:** Conjectures 1 and 2 of Hisayuki Hara, Akimichi Takemura, and Ruriko Yoshida (2010), *"On connectivity of fibers with positive marginals in multiple logistic regression"*, Journal of Multivariate Analysis **101**(4), pp. 909–925 (`arXiv:0810.1793`).  
**Exclusion Check:** Conjecture 1 (Yoshida 2010, Section 4, p. 19) was excluded (solved in Part 1). This work resolves **Conjecture 2** and **Conjecture 3** (Section 5, p. 22).  
**Status:** `SOLVED_COMPLETE` (Both Conjecture 2 and Conjecture 3 disproved by an explicit, minimal $3 \times 3 \times 3$ positive-marginal counterexample, formally verified in pure Lean 4 `v4.36.0`.)

---

## 1. Exact Problem Statements

Let $m \ge 1$ be the number of covariates, with equally spaced levels $1, \dots, I_k$ for $k = 1, \dots, m$. Let $A_1 \otimes \cdots \otimes A_m$ be the Segre product configuration matrix for $m$-covariate Poisson regression, whose sufficient statistics on a count vector $x_1 : \prod_{k=1}^m \{1, \dots, I_k\} \to \mathbb{N}$ are the total count $\sum_j x_{1,j}$ and the $m$ first moments $\sum_j j_k x_{1,j}$ ($k = 1, \dots, m$). Its Lawrence lifting $\Lambda(A_1 \otimes \cdots \otimes A_m)$ models $m$-covariate logistic regression on pairs $(x_1, x_0)$ with response marginals $n_j = x_{1,j} + x_{0,j}$ for every covariate cell $j$.

Let $B_{\Lambda(A_1 \otimes \cdots \otimes A_m)}$ be the set of all Lawrence-lifted degree-2 moves $(z, -z)$ where
$$z = \pm (e_{j_1} + e_{j_4} - e_{j_2} - e_{j_3}), \qquad j_1 - j_2 = j_3 - j_4 \quad (\text{equivalently } j_1 + j_4 = j_2 + j_3).$$

- **Conjecture 2 (Yoshida 2010, p. 22 / HTY 2010, Conjecture 1):** The set of moves $B_{\Lambda(A_1 \otimes \cdots \otimes A_m)}$ connects every fiber with positive response marginals ($n_j > 0$ for all $j$) for the logistic regression model with $m$ covariates.
- **Conjecture 3 (Yoshida 2010, p. 22 / HTY 2010, Conjecture 2):** The subset of moves from $B_{\Lambda(A_1 \otimes \cdots \otimes A_m)}$ such that the elements of $j_1 - j_2 = j_3 - j_4$ are $\pm 1$ or $0$ connects every fiber with positive response marginals for the logistic regression model with $m$ covariates.

---

## 2. Novelty Audit (Through December 2026)

Literature searches across web indexes, `arxiv.org`, and `zenodo.org` targeting:
- `"Yoshida" "Open Problems on Connectivity of Fibers with Positive Margins" "Conjecture 2" OR "Conjecture 3"`
- `"On connectivity of fibers with positive marginals in multiple logistic regression" counterexample OR disproved OR "Conjecture 1" OR "Conjecture 2"`
- `"0810.1793" OR "909-925" "Hara" "Takemura" "Yoshida" "counterexample" OR "false" OR "not connected"`
- `"Hara" "Takemura" "Yoshida" "multiple logistic regression" "Conjecture 1" OR "Conjecture 2" 2011..2026`

confirmed:
1. Hara, Takemura, and Yoshida (2010) proved positive connectivity for $m = 2$ (bivariate logistic regression) and for $m$-covariate Poisson regression, and explicitly left the $m \ge 3$ logistic regression connectivity problem open as Conjectures 1 and 2 (restated as Conjectures 2 and 3 in Yoshida 2010).
2. No prior publication, preprint, or dataset disproving or proving Conjectures 2 and 3 of Yoshida (2010) for $m \ge 3$ was found through December 2026.

---

## 3. Counterexample and Algebraic Proof

Take $m = 3$ covariates with $I_1 = I_2 = I_3 = 3$ levels. Index the 27 cells in 0-based coordinates $(a,b,c) \in \{0,1,2\}^3$ (so 1-based levels are $(a+1, b+1, c+1) \in \{1,2,3\}^3$).

Set all 27 response marginals to $n_{(a,b,c)} = 1 > 0$ (strictly positive everywhere), and define two binary tables `tableS` and `tableT` by their 7-cell success supports:
- $\mathrm{supp}(S) = \{(0,0,0), (0,0,1), (0,0,2), (0,1,0), (0,2,0), (1,0,0), (2,0,0)\}$ (the three coordinate axes)
- $\mathrm{supp}(T) = \{(0,0,0), (0,0,1), (0,1,0), (1,0,0), (0,1,1), (1,0,1), (1,1,0)\}$ (the unit cube $\{0,1\}^3 \setminus \{(1,1,1)\}$)

### 3.1 Verification of Fiber Membership and Positivity

- For every cell $c \in \{0,1,2\}^3$, $n_c = x_1(c) + x_0(c) = 1 > 0$.
- Both $S$ and $T$ have $\sum x_1 = 7$, and 1-based moments:
  $$\sum (a+1)x_1 = 10, \qquad \sum (b+1)x_1 = 10, \qquad \sum (c+1)x_1 = 10.$$
  (Equivalently, 0-based coordinate sums $(3, 3, 3)$.)

### 3.2 Exact Classification of the Fiber (`fiber_exact`)

Let $t$ be any table in the fiber of $S$. Since $n_c = 1$ for all $c$, we have $x(a,b,c) := t.x_1(a,b,c) \in \{0, 1\}$. Combining $5 \sum x = 35$ with $\sum (a+b+c+3) x = 30$ yields the exact linear identity:
$$2 x(0,0,0) + x(1,0,0) + x(0,1,0) + x(0,0,1) = 5 + \sum_{a+b+c \ge 3} (a+b+c-2)\, x(a,b,c).$$
Because $x(0,0,0), x(1,0,0), x(0,1,0), x(0,0,1) \le 1$, the left-hand side is at most $5$, while the sum on the right-hand side is nonnegative. Hence equality holds throughout:
- $x(0,0,0) = x(1,0,0) = x(0,1,0) = x(0,0,1) = 1$,
- $x(a,b,c) = 0$ for all 17 cells with $a+b+c \ge 3$.

Substituting these 21 fixed values into the three moment equations leaves the 6 cells with $a+b+c = 2$ satisfying:
$$2 x(2,0,0) + x(1,0,1) + x(1,1,0) = 2,$$
$$2 x(0,2,0) + x(0,1,1) + x(1,1,0) = 2,$$
$$2 x(0,0,2) + x(0,1,1) + x(1,0,1) = 2.$$
- If $x(2,0,0) = 1$, then $x(1,0,1) = x(1,1,0) = 0$, forcing $x(0,1,1) = 0$ and $x(0,2,0) = x(0,0,2) = 1$, which is `tableS`.
- If $x(2,0,0) = 0$, then $x(1,0,1) = x(1,1,0) = 1$, forcing $x(0,2,0) = 0$, $x(0,1,1) = 1$, and $x(0,0,2) = 0$, which is `tableT`.

Therefore, the fiber contains **literally two tables**: $\{S, T\}$.

### 3.3 Disconnection Under $B_{\Lambda(A_1 \otimes A_2 \otimes A_3)}$ and Its Unit-Difference Subset

- The $L^1$-distance between `tableS.x1` and `tableT.x1` is $6$.
- Every move $z \in B_{\Lambda(A_1 \otimes A_2 \otimes A_3)}$ is of the form $\pm(e_{j_1} + e_{j_4} - e_{j_2} - e_{j_3})$, so $\|z\|_1 \le 4$.
- Every valid step from `tableS` stays in the fiber $\{S, T\}$; since it cannot jump distance $6$, it must return to `tableS`.
- By induction on path length, `tableS` is an isolated vertex in the fiber graph under $B_{\Lambda(A_1 \otimes A_2 \otimes A_3)}$, so `tableT` is unreachable from `tableS`. This disproves **Conjecture 2**.
- Since the unit-difference move set of Conjecture 3 is a subset of $B_{\Lambda(A_1 \otimes A_2 \otimes A_3)}$, `tableT` is also unreachable under the unit-difference moves. This disproves **Conjecture 3**.

### 3.4 Structural Explanation (Poisson vs. Logistic)

In the corresponding 3-covariate Poisson regression fiber (no upper bound $n_j = 1$), `tableS.x1` reaches `tableT.x1` in **2 degree-2 moves**:
1. $z_1 = 2 e_{(1,1,0)} - e_{(2,0,0)} - e_{(0,2,0)}$ produces `poissonMid` with entry $2$ at cell $(1,1,0)$ (violating $n_{(1,1,0)} = 1$).
2. $z_2 = e_{(1,0,1)} + e_{(0,1,1)} - e_{(1,1,0)} - e_{(0,0,2)}$ transforms `poissonMid` into `tableT.x1`.

Thus the obstruction is purely a Lawrence-lifting upper-bound phenomenon absent in Poisson regression and absent for $m = 2$.

---

## 4. Machine-Checked Verification

### 4.1 Lean 4 Formalization (`YoshidaConjectures2And3.lean`)

- **Toolchain:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports, 730 lines).
- **Compilation:** Exits with code `0`, zero errors, zero warnings.
- **Axiom Audit (`#print axioms`):**
  ```text
  'YoshidaConj2And3.conjecture2_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
  'YoshidaConj2And3.conjecture3_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
  'YoshidaConj2And3.fiber_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
  'YoshidaConj2And3.poisson_connected_in_two_steps' depends on axioms: [propext, Quot.sound]
  ```
- **Hygiene:** Zero custom axioms, zero unproven placeholders, zero unverified decision procedures, zero metaprogramming extensions.

### 4.2 Independent Python Verification (`verify_all.py`)

Running `python verify_all.py` independently enumerates all $\binom{27}{7} = 888{,}030$ binary tables with total count 7 and all $1{,}406$ nonzero moves in $B_{\Lambda(A_1 \otimes A_2 \otimes A_3)}$ ($1{,}304$ in the unit-difference subset), confirming:
```text
Fiber size: 2 (exact: {tableS, tableT})
L1(tableS, tableT): 6
Total nonzero moves in B_Lambda: 1406 (unit-diff: 1304)
Applicable moves from tableS: 0 | from tableT: 0
Poisson 2-step path verified via poissonMid (count 2 at (1,1,0))
Lean hygiene check passed (730 lines, zero external imports)
ALL CHECKS PASSED
```

---

## 5. Files in Workspace

- `YoshidaConjectures2And3.lean` — Pure Lean 4 formalization (`v4.36.0`, `Init`-only)
- `lean-toolchain` — `leanprover/lean4:v4.36.0`
- `verify_all.py` — Portable stdlib-only verification script
- `README.md` — Concise project overview and build instructions
- `REPORT.md` — This technical report
- `explore.py`, `inspect_fiber.py`, `search_isolated.py` — Discovery/search scripts
