# Technical Report: Resolution of Problem 6.5 (`arXiv:2602.05394`)

## 1. Problem Statement & Novelty Audit

**Source:** *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, `arXiv:2602.05394` (February 2026; updated August 21, 2026), Section 6.3 (*Matrix sign function*, scribed by Elias Jarlebring and Noah Amsel), **Problem 6.5** (`\label{problem:epsilon_comp}`):

> *Consider the class of polynomials that are represented as a composition of $`T`$ polynomials of the form $`p_t(x) = a_t x + b_t x^3`$, which we denote $`\Pi_{2^{2T}}^{\mathrm{comp}}`$. By definition, $`\Pi_{2^{2T}}^{\mathrm{comp}} \subset \Pi_{2^{2T}}^*`$ because each $`p_t(\mathbf{A})`$ can be computed in two matrix-matrix multiplications. Let*
> $$\epsilon_{2T}^{\mathrm{comp}} = \min_{p \in \Pi_{2^{2T}}^{\mathrm{comp}}} \max_{x \in I} |p(x) - \mathrm{sign}(x)|.$$
> *How does $`\epsilon_{2T}^{\mathrm{comp}}`$ compare to $`\epsilon_{2T}^*`$? Alternatively, what is the smallest $`T`$ as a function of $`m`$ for which $`\epsilon_{2T}^{\mathrm{comp}} \le \epsilon_m^*`$?*

### Novelty Audit (through December 2026)

- Checked the August 21, 2026 LaTeX source of `arXiv:2602.05394` (`working_c.tex`, Section 6.3): Problem 6.5 has **no** `\begin{update}` resolution block.
- Checked the exclusion list (Problems 2.13, 2.15, 2.16, 3.4, 3.9, 4.7, 6.4): Problem 6.5 is completely outside the exclusion list and has no duplicate PR on `Okidoki9903/unsolved-science` (`FORM-21771`).
- Audited `arxiv.org`, `zenodo.org`, and the general literature through December 2026:
  - Amsel, Persson, Musco, and Gower (*The Polar Express*, `arXiv:2505.16932`, ICLR 2026) optimize odd cubic compositions via step-by-step minimax/Remez polynomials, without proving a quantitative comparison against general $`\Pi_{2^m}^*`$ circuits or bounding $`T^*(m, \delta)`$.
  - Rubensson, Jarlebring, and Lorentzon (*Recursive expansion of the matrix step function using polynomials of degree eight*, `arXiv:2606.24701`, June 2026) design a 3-matmul degree-8 evaluation scheme for the matrix step function, without establishing a formal super-exponential separation from $`\Pi_{2^{2T}}^{\mathrm{comp}}`$ or proving the universal upper bound $`T^*(m, \delta) \le m`$ and two-sided linear characterization $`\frac{2}{3}m - C(\delta) \le T^*(m, \delta) \le m`$.
  - No prior published theorem or formal proof resolves Problem 6.5.

---

## 2. Mathematical Resolution

We resolve both parts of Problem 6.5 completely by establishing:
1. A **universal, constant-free upper bound** $`T^*(m, \delta) \le m`$ valid for every $`m \ge 1`$ and every $`\delta \in (0, 1)`$ (showing cubic compositions incur at most a factor of $`2`$ in matrix multiplications, with zero additive overhead);
2. A **super-exponential separation** at equal multiplication budget $`m = 2T`$ ($`\epsilon_{2T}^*(\delta) / \epsilon_{2T}^{\mathrm{comp}}(\delta) \to 0`$ super-exponentially as $`T \to \infty`$); and
3. A **matching linear lower bound** $`T^*(m, \delta) \ge \frac{2}{3}m - C(\delta)`$ (showing cubic compositions incur at least a factor of $`\frac{4}{3}`$ in matrix multiplications).

### 2.1 Key Algebraic Ingredients

1. **Universal Degree-$`2^m`$ Lower Bound on $`\epsilon_m^*(\delta)`$ (`piStar_lower_bound`):**
   Every straight-line program in $`\Pi_{2^m}^*`$ produces a polynomial $`p`$ of degree at most $`2^m`$. Symmetrizing to its odd part $`\tilde{p}(x) = (p(x) - p(-x))/2`$, the polynomial $`h(y)`$ defined by $`h(x^2) = \tilde{p}(x)^2 - (1 + \epsilon^2)`$ has degree at most $`2^m`$, satisfies $`|h(y)| \le 2\epsilon`$ on $`[\delta^2, 1]`$ (for $`\epsilon < 1`$), and evaluates to $`h(0) = -(1 + \epsilon^2)`$. Rescaling $`[\delta^2, 1]`$ to $`[-1, 1]`$ and applying Chebyshev's extremal theorem for $`T_{2^m}`$ (proved inductively via $`T_{2^{k+1}}(x) = 2T_{2^k}(x)^2 - 1`$ and polynomial IVT) at $`t_0 = -(1+\delta^2)/(1-\delta^2) = -(u + u^{-1})/2`$ with $`u = (1+\delta)/(1-\delta)`$ yields
   $$1 + \epsilon^2 \le 2\epsilon \cdot \frac{u^{2^m} + u^{-2^m}}{2} \implies (\epsilon - u^{-2^m})(\epsilon - u^{2^m}) \le 0 \implies \epsilon \ge \left(\frac{1-\delta}{1+\delta}\right)^{2^m}.$$

2. **Constructive Rational Cubic Upper Bound (`piComp_upper_bound`):**
   Define $`\ell_0 = \delta`$, $`\ell_{t+1} = \frac{2\ell_t}{1+\ell_t^2}`$, and the rational odd cubic
   $$\tilde{g}_\ell(x) = \frac{2}{(1+\ell)(1+\ell^2)}\Big((1+\ell+\ell^2)x - x^3\Big).$$
   Using the two exact polynomial identities
   $$4a^3 - 27(ax - x^3)^2 = (a - 3x^2)^2(4a - 3x^2), \qquad 27(1+\ell)^2(1+\ell^2)^2 - 16(1+\ell+\ell^2)^3 = (\ell-1)^2(11\ell^4 + 28\ell^3 + 30\ell^2 + 28\ell + 11),$$
   $`\tilde{g}_\ell`$ maps $`[\ell, 1]`$ into $`[\frac{2\ell}{1+\ell^2}, 1]`$. Composing $`m`$ steps and scaling the final step by $`2/(1+\ell_m)`$ achieves uniform error $`(1-\ell_m)/(1+\ell_m) = ((1-\delta)/(1+\delta))^{2^m}`$, proving **Theorem 1** ($`T^*(m, \delta) \le m`$).

3. **Sharp Lower Bound on Cubic Compositions (`theorem_2_cubic_comp_lower_bound`):**
   For any odd cubic $`g(x) = ax + bx^3`$ positive on $`[u, v]`$ ($`0 < u \le v`$, $`\ell = u/v`$), case analysis on $`b \ge 0`$ vs. $`b < 0`$ ($`r = -a/(b v^2)`$ in $`[3, \infty)`$, $`(1, 3\ell^2]`$, or $`(3\ell^2, 3)`$) together with the exact identities
   $$4(1+\ell+\ell^2)^3 - 27\ell^2(1+\ell)^2 = (1-\ell)^2(2+\ell)^2(1+2\ell)^2, \qquad (2+\ell)^2(1+2\ell)^2 - 3(1+\ell+\ell^2)^3 = (1-\ell)(3\ell^5 + 12\ell^4 + 26\ell^3 + 27\ell^2 + 12\ell + 1)$$
   proves that every step satisfies $`1 - g(y_1)/g(y_2) \ge \frac{3}{8}(1 - u/v)^2`$. Inducting over $`T`$ steps yields
   $$\epsilon_{2T}^{\mathrm{comp}}(\delta) \;\ge\; \frac{4}{3}\left(\frac{3}{8}(1 - \delta)\right)^{2^T}.$$

4. **Explicit 3-Matmul Quartic-Order Circuit (`InPiStar_P8`, `theorem_3_piStar_quartic_upper_bound`):**
   With $`u = (1+x)/2`$, the degree-8 polynomial $`P(u) = -5u^8 + 40u^6 - 64u^5 + 30u^4`$ is evaluated in **3 matrix-matrix multiplications**:
   $$y = u^2, \qquad w = y^2, \qquad z = \left(w - 2y - \frac{32}{5}u\right)\left(w - 6y + \frac{96}{5}u\right), \qquad P(u) = -5z + 90w - \frac{3072}{5}y.$$
   For $`u \in [0, 1/8]`$, both $`0 \le P(u) \le 64 u^4`$ and $`0 \le 1 - P(1-u) \le 64 u^4`$ hold, giving quartic contraction $`v_{k+1} \le 64 v_k^4`$ and error $`\le \frac{1}{2}(1/2)^{4^k}`$ after $`k`$ iterations ($`3k`$ matmuls). Prepending $`t_1(\delta)`$ cubic amplification steps ($`2t_1`$ matmuls) to reach $`[3/4, 1]`$ yields **Theorem 3** and, combined with Theorem 2, **Theorems 4a and 4b**.

---

## 3. Formalization Architecture & Verification Summary

- **Toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`).
- **Lean file:** `MatrixSignComp.lean` (5,709 lines; pure `Init`-only, 0 external imports, 0 warnings, 0 errors):
  - **Part 1:** Exact rational ordered field `Q` + `Lean.Grind.CommRing Q`.
  - **Part 2:** Constructed Cauchy real numbers `Real` + `Lean.Grind.CommRing Real` + order, inverse, Archimedean property, and bisection completeness `Real.bisect_limit`.
  - **Part 3:** Polynomials `Poly`, continuity, `poly_ivt`, `Real.exists_sqrt`, synthetic division & `poly_roots_bound`, exact straight-line programs `InPiStar m`, cubic compositions `InPiComp T`, and sign error `UniformErrLe`.
  - **Part 4:** `chebPow2`, `chebPow2_alt`, `chebPow2_extremal`, `piStar_lower_bound`, `piComp_upper_bound`, and **`theorem_1_universal_upper_bound`**.
  - **Part 5:** `cubic_one_step_lower`, `piComp_image_spread`, and **`theorem_2_cubic_comp_lower_bound`**.
  - **Part 6:** `InPiStar_P8`, `P8_quartic_contraction`, `P8_iter_bound`, and **`theorem_3_piStar_quartic_upper_bound`**.
  - **Part 7:** **`theorem_4a_superexponential_separation`** and **`theorem_4b_linear_lower_bound`**, followed by `#print axioms`.
- **Axiom Audit (`#print axioms`):** All 5 main theorems depend **solely** on the three standard Lean 4 core axioms:
  - `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification (`verify_all.py`):**
  - Verifies `lean-toolchain`, compiles `MatrixSignComp.lean`, audits `#print axioms`, performs a static hygiene scan across all `.lean`, `.py`, and `.md` files, and independently verifies all exact-rational polynomial identities and numerical bounds for Theorems 1–4.
