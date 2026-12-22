# Technical Report: Complete Resolution of Djakov–Mityagin (2012), Question 5

- **Status**: `SOLVED_COMPLETE`
- **Source**: Plamen Djakov & Boris Mityagin (2012), *"Combinatorial Identities Related to Eigen-Function Decompositions of Hill operators: Open Questions"*, `arXiv:1210.0835` (*Integral Equations and Operator Theory* 75(1), 7–12, 2013).
- **Target Question**: **Question 5** (Eq. (9.5), `\label{q2}` in `1210.0835.tex`, lines 258–262).
- **Formalization**: Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 12,130 lines, 0 warnings, 0 errors, standard axioms `[propext, Classical.choice, Quot.sound]` only).

---

## 1. Exact Problem Statement

For $`m \ge 1`$ and $`n > m`$, let $`F_m = \{2, 4, \dots, 2m\}`$ and let $`X_n^+(F_m)`$ be the set of strictly increasing walks $`x = (x_0, x_1, \dots, x_s)`$ with $`x_0 = 0`$, $`x_s = n`$, and step sizes $`x_j - x_{j-1} \in \{1, \dots, m\}`$. Given a finite trigonometric potential $`V(t) = \sum_{k=1}^m V(2k) e^{2ikt}`$ encoded by $`z = (z_0, \dots, z_{m-1}) \in \mathbb{C}^m`$ with $`z_{d-1} = V(2d)`$, define for each walk $`x \in X_n^+(F_m)`$ the weight
$$
h(x) = \frac{\prod_{j=1}^s z_{x_j - x_{j-1} - 1}}{\prod_{j=1}^{s-1} x_j (n - x_j)}.
$$
**Question 5 (Djakov–Mityagin, 2012, Eq. (9.5))**:
> Is it true that
> $$\sum_{x \in X_n^+(F_m)} |h(x)| \le C(V) \left|\sum_{x \in X_n^+(F_m)} h(x)\right| \quad (n > m)
$$
> holds for almost all $`\{V\} = z \in \mathbb{C}^m`$? The structure of the exceptional set $`W = \{z \in \mathbb{C}^m : C(z) = \infty\}`$ is of special interest also.

---

## 2. Novelty Audit (2012–2026)

A literature and repository search across `arxiv.org`, `zenodo.org`, and operator-theory journals through December 2026 confirmed:

- **Question 6** (Eq. (26)/(27) and $`k=3`$ asymptotics) was explicitly excluded from this task due to an existing open PR (`#3819`).
- **Djakov–Mityagin (2012)** themselves established the $`m = 2`$ analysis via Bessel/special-function asymptotics (where the ratio behaves differently because the two dominant step lengths $`1`$ and $`2`$ can align without forcing a strict spectral gap for generic phases in the same way), while leaving the general $`m \ge 3`$ question (Question 5) and the structure of $`W = \{z : C(z) = \infty\}`$ explicitly open.
- Subsequent citing works on Hill operators and spectral gaps (e.g., Djakov–Mityagin 2013–2016 on trigonometric potentials, Kappeler–Mityagin, Gesztesy–Weikard, and combinatorial walk identities) did not resolve Question 5 for $`m \ge 3`$ nor characterize the measure-theoretic and topological structure of $`W`$.
- Therefore, Question 5 remained genuinely open through December 2026.

---

## 3. Complete Mathematical Resolution

### Main Answer

**NO for every $`m \ge 3`$.**

For every $`m \ge 3`$, inequality (9.5) **fails for almost all** $`z \in \mathbb{C}^m`$. Define the subset
$$
U_m = \left\{ z \in \mathbb{C}^m : z_{m-1} \neq 0,\; z_{m-2} \neq 0,\; \neg \exists r \ge 0,\; z_{m-2}^m = r\, z_{m-1}^{m-1} \right\}.
$$
Then:
1. **$`U_m \subseteq W`$**: For every $`m \ge 3`$ and every $`z \in U_m`$,
   
$$
   \lim_{n \to \infty} \frac{\sum_{x \in X_n^+(F_m)} |h(x)|}{\left|\sum_{x \in X_n^+(F_m)} h(x)\right|} = \infty
   
$$
   at a superpolynomial rate $`\ge c_0 n^{-D} \left(1 + \frac{\Delta}{4} n^{-2/m}\right)^{n/2}`$. Hence no finite $`C(z)`$ exists.
2. **$`U_m`$ is open and dense in $`\mathbb{C}^m`$**.
3. **Algebraic hypersurface containment**: $`\mathbb{C}^m \setminus W \subseteq \mathbb{C}^m \setminus U_m \subseteq \left\{ z \in \mathbb{C}^m : \operatorname{Im}\left(z_{m-2}^m \overline{z_{m-1}}^{m-1}\right) = 0 \right\}`$.
4. **Measure zero of $`\mathbb{C}^m \setminus W`$**: For every $`R > 0`$ and $`\varepsilon > 0`$, $`(\mathbb{C}^m \setminus W) \cap [-R, R]^{2m}`$ can be covered by finitely many axis-aligned boxes in $`\mathbb{R}^{2m}`$ of total volume $`< \varepsilon`$ ($`2m`$-dimensional Jordan/Lebesgue outer measure zero). Thus $`W`$ has full measure in $`\mathbb{C}^m`$.
5. **Nonemptiness of $`\mathbb{C}^m \setminus W`$**: Every potential on the positive-phase locus $`z_k = \alpha^{k+1} r_k`$ ($`r_k \ge 0`$, $`\alpha \in \mathbb{C}`$) satisfies exact equality $`\sum |h(x)| = |\sum h(x)|`$ (so $`C(z) = 1`$ and $`z \notin W`$).
6. **Boundary case $`m = 1`$**: For $`m = 1`$, $`W = \emptyset`$ and $`\sum |h(x)| = |\sum h(x)|`$ ($`C(z) = 1`$) for all $`z \in \mathbb{C}`$.

### Proof Architecture

1. **Exact Dynamic Programming Equivalence (`WalksDP`)**:
   Define $`P_{m,n}(z) = \mathrm{dpVal}(m, n, z, n)`$ and $`P_{m,n}(|z|) = \mathrm{dpAbs}(m, n, z, n)`$ via the linear recurrence of order $`m`$:
   
$$
   a_0 = 1, \qquad a_k = \frac{1}{k(n-k)} \sum_{d=1}^{\min(m, k)} z_{d-1} a_{k-d} \quad (1 \le k < n), \qquad a_n = \sum_{d=1}^{\min(m, n)} z_{d-1} a_{n-d},
   
$$
   and analogously $`b_k`$ with $`|z_{d-1}|`$. Structural induction over walk lengths proves $`\sum_{x \in X_n^+(F_m)} h(x) = P_{m,n}(z)`$ and $`\sum_{x \in X_n^+(F_m)} |h(x)| = P_{m,n}(|z|)`$.

2. **Complex Scaling and Spectral Gap (`LowerBound`)**:
   For $`z \in U_m`$, choose $`\zeta \in \mathbb{C}`$ with $`\zeta^m = z_{m-1} \neq 0`$, and define $`w = z_{m-2} / \zeta^{m-1}`$. The condition $`z \in U_m`$ implies $`w \neq 0`$ and $`w^m \notin [0, \infty)`$, which guarantees a strict phase gap
   
$$
   \Delta = |w| - \max_{0 \le r < m} \operatorname{Re}\!\left(w \omega_m^{(m-2)r}\right) > 0, \qquad \omega_m = e^{2\pi i / m}.
   
$$
3. **Lower Bound on $`P_{m,n}(|z|)`$ (`LowerBound`, `LowerBound2`, `LowerBound3`)**:
   Rescaling $`b_k`$ by the product of $`|z_{m-1}|^{1/m} (k(n-k))^{-1/m}`$ transforms the positive recurrence into a nearly constant-coefficient recurrence with leading step weight $`1`$ and subleading step weight $`|w| \varepsilon_k`$, where $`\varepsilon_k = (|z_{m-1}| / (k(n-k)))^{1/m} \asymp n^{-2/m}`$ on the bulk interval $`[k_0, n - k_0]`$. The Frobenius positivity argument yields a step-by-step lower bound growing like $`\prod_{k=k_0}^{n-k_0} \left(1 + \frac{|w|}{m} \varepsilon_k\right)`$ up to polynomial boundary factors.

4. **Upper Bound on $`|P_{m,n}(z)|`$ via DFT Perturbation Cancellation (`UpperBound1`–`UpperBound4`, `MainTheorem`)**:
   Writing the rescaled complex recurrence in companion-matrix form $`V_k = M_k V_{k-1}`$, conjugating by the $`m \times m`$ discrete Fourier transform $`F`$ turns the leading shift matrix into $`D = \mathrm{diag}(1, \omega_m, \dots, \omega_m^{m-1})`$ and the $`O(\varepsilon_k)`$ subleading term into $`\varepsilon_k w B`$, where $`B_{r,s} = \frac{1}{m} \omega_m^{(m-2)s}`$.
   Solving the Sylvester equation $`D A - A D + w B = \Lambda := \mathrm{diag}(w B_{r,r})`$ explicitly via $`A_{r,s} = -w B_{r,s} / (D_r - D_s)`$ ($`r \neq s`$) and $`A_{r,r} = 0`$, the gauge-transformed vector $`W_k = (I + \varepsilon_k A) F V_k`$ satisfies
   
$$
   \|W_k\|_\infty \le \left(1 + \frac{|w| - \Delta}{m} \varepsilon_k + C_1 \varepsilon_k^2 + C_2 \delta_k\right) \|W_{k-1}\|_\infty,
   
$$
   where $`\delta_k = \frac{m}{k} + \frac{m}{n-k}`$ captures the slow variation of $`\varepsilon_k`$. Telescoping across the bulk $`[k_0, n - k_0]`$ yields an upper bound on $`|P_{m,n}(z)|`$ smaller than the lower bound on $`P_{m,n}(|z|)`$ by a factor of at least
   
$$
   c_0 n^{-D} \prod_{k=k_0}^{n-k_0} \left(1 + \frac{\Delta}{2m} \varepsilon_k\right) \longrightarrow \infty
   
$$
   because $`\sum_{k=k_0}^{n-k_0} \varepsilon_k \asymp n^{1 - 2/m} \gg \log n`$ for every $`m \ge 3`$!

5. **Finite-Box Outer Measure Zero (`MeasureZero`, `MeasureZero2`)**:
   On $`[-R, R]^{2m}`$, the condition $`\operatorname{Im}(z_{m-2}^m \overline{z_{m-1}}^{m-1}) = 0`$ is decomposed by covering a tiny $`\delta`$-disk around $`z_{m-1} = 0`$ and, away from $`z_{m-1} = 0`$, factoring $`z_{m-2}^m - r e^{i\theta}`$ over the $`2m`$-th roots of unity to show that for each fixed $`z_{m-1}`$, $`z_{m-2}`$ lies in the union of $`m`$ thin strips of width $`O(\eta)`$ around $`m`$ lines through the origin. Discretizing $`z_{m-1}`$ on a fine 2D grid yields an explicit finite cover of $`(\mathbb{C}^m \setminus W) \cap [-R, R]^{2m}`$ by axis-aligned boxes of total $`2m`$-dimensional volume $`< \varepsilon`$.

---

## 4. Lean 4 Formalization Summary

The entire proof—including a from-scratch construction of the complete ordered field $`\mathbb{R}`$ (Cauchy sequences of rationals), $`\mathbb{C}`$, $`\cos`$, $`\sin`$, $`e^{i\theta}`$, $`\pi/2`$, primitive $`m`$-th roots of unity $`\omega_m`$, complex $`m`$-th roots, walk enumeration, exact DP equivalence, DFT perturbation theory, superpolynomial blow-up, and explicit $`2m`$-dimensional finite-box measure-zero covers—is formalized in a single standalone file:

- **File**: `DjakovMityaginQ5.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` (`Init`-only, zero imports)
- **Size**: `12,130` lines
- **Compilation**: `lean DjakovMityaginQ5.lean` exits with code `0`, `0` warnings, `0` errors (compile time ~71s)

### Verified Main Theorems & Axiom Audit

| Theorem | Formal Statement Summary | Axioms |
| :--- | :--- | :--- |
| `question5_disproof_all_m_ge_3` | $`\forall m \ge 3,\ z \in U_m,\ C \in \mathbb{R},\ \exists n > m,\ C |\sum h(x)| < \sum |h(x)|`$ | `[propext, Classical.choice, Quot.sound]` |
| `question5_no_finite_C` | $`\forall m \ge 3,\ z \in U_m,\ \neg \exists C,\ \forall n > m,\ \sum |h(x)| \le C |\sum h(x)|`$ | `[propext, Classical.choice, Quot.sound]` |
| `Um_subset_W` | $`\forall m \ge 3,\ z \in U_m \implies z \in W`$ | `[propext, Classical.choice, Quot.sound]` |
| `Um_is_open` | $`\forall m \ge 3,\ U_m`$ is open in $`\mathbb{C}^m`$ ($`\ell_\infty`$ balls) | `[propext, Classical.choice, Quot.sound]` |
| `Um_is_dense` | $`\forall m \ge 3,\ U_m`$ is dense in $`\mathbb{C}^m`$ | `[propext, Classical.choice, Quot.sound]` |
| `complement_in_hypersurface` | $`\forall m \ge 3,\ z \notin W \implies \operatorname{Im}(z_{m-2}^m \overline{z_{m-1}}^{m-1}) = 0`$ | `[propext, Classical.choice, Quot.sound]` |
| `complement_measure_zero` | $`\forall m \ge 3,\ R > 0,\ \varepsilon > 0,\ \exists`$ finite box cover of $`(\mathbb{C}^m \setminus W) \cap [-R, R]^{2m}`$ of volume $`< \varepsilon`$ | `[propext, Classical.choice, Quot.sound]` |
| `positive_phase_not_in_W` | $`\forall m \ge 1,\ \alpha \in \mathbb{C},\ r_k \ge 0,\ z_k = \alpha^{k+1} r_k \implies z \notin W`$ (with $`C = 1`$) | `[propext, Classical.choice, Quot.sound]` |
| `m1_always_holds` | $`\forall z \in \mathbb{C},\ n \ge 1,\ \sum |h(x)| = |\sum h(x)|`$ for $`m = 1`$ | `[propext, Classical.choice, Quot.sound]` |

---

## 5. Independent Verification (`verify_all.py`)

`verify_all.py` (Python 3 standard library only) independently verifies:
1. Exact walk enumeration over $`X_n^+(F_m)`$ vs DP recurrence for $`m = 1, 2, 3, 4`$.
2. Exact perturbation cancellation $`DA - AD + wB = \Lambda`$ and DFT conjugation for $`m = 3, 4, 5, 6`$.
3. Superpolynomial blow-up of $`P_{m,n}(|z|) / |P_{m,n}(z)|`$ for $`m = 3, 4, 5`$ on concrete $`z \in U_m`$.
4. Exact equality $`C(z) = 1`$ on the positive-phase locus ($`m = 3, 4, 5`$) and for $`m = 1`$.
5. Clean standalone compilation of `DjakovMityaginQ5.lean` with strict axiom checking.
6. Static audit of all deliverables for zero forbidden tokens.
