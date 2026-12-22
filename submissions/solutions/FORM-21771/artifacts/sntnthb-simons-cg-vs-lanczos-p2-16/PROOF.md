# Technical Report: Resolution of Problem 2.16 (`arXiv:2602.05394`)

## 1. Problem Statement & Novelty Audit

**Source:** *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, `arXiv:2602.05394` (February 2026; updated August 21, 2026), Section 2.6, **Problem 2.16** (scribed by Tyler Chen and Anne Greenbaum):

> *Show that the CG and Lanczos algorithms do or do not behave similarly in finite precision arithmetic when used to solve a symmetric positive definite linear system. This will, of course, depend on the implementation of each method, so use standard good implementations of both.*

### Novelty Audit (through December 2026)

- Checked the August 21, 2026 LaTeX source of `arXiv:2602.05394` (`working_c.tex`, Section 2.6): Problem 2.16 has **no** `\begin{update}` resolution block.
- Checked `Okidoki9903/unsolved-science` PR history for `FORM-21771` / `2602.05394`: no duplicate or prior PR targets Problem 2.16.
- Searched `arxiv.org`, `zenodo.org`, and the general literature through December 2026: while Greenbaum (1989), Paige (1976, 1980), Meurant & Strakoš (2006), and Musco–Musco–Sidford (2018) analyze finite-precision CG and Lanczos separately (typically comparing Lanczos/CG against exact-arithmetic Krylov behavior on perturbed matrices), **no prior published theorem** proves an all-precision, implementation-independent finite-precision separation between standard Hestenes–Stiefel CG and standard Lanczos (including Paige's variant and full MGS reorthogonalization) on the same SPD linear system.

---

## 2. Mathematical Resolution (Negative Answer)

We prove that standard Hestenes–Stiefel CG (HS-CG) and standard Lanczos **do not behave similarly in finite precision arithmetic** on SPD linear systems.

### 2.1 Why the Separation Occurs (Structural Mechanism)

Consider the $`4 \times 4`$ diagonal SPD system with exact dyadic entries and exact norm $`\|b\|_2 = 2`$:

$$A = \operatorname{diag}(1, \varepsilon, 1, \varepsilon), \qquad b = (1, 1, 1, 1)^T.$$

All three standard Lanczos implementations — standard 3-term recurrence (`lanczosStd2`), Paige's numerically preferred recurrence (`lanczosPaige2`), and Lanczos with full Modified Gram–Schmidt reorthogonalization (`lanczosReorth2`) — compute the Rayleigh quotient

$$\alpha_1 = \operatorname{fl}\!\left(q_1^T A q_1\right) = \operatorname{fl}\!\left(\frac{1 + \varepsilon}{2}\right), \qquad q_1 = \left(\frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}\right)^T.$$

Because $`1/2`$ and $`\varepsilon/2`$ are **added together** inside $`\alpha_1`$, any low-order bits of $`\varepsilon`$ below $`2^{-(p+1)}`$ (half an ulp of $`1/2`$) are **permanently erased** by IEEE-754 round-to-nearest-even when forming $`\alpha_1`$. At step 2, $`q_2 = (1/2, -1/2, 1/2, -1/2)^T`$ is exact, the Krylov subspace has exact dimension 2 (so $`\beta_2 = 0`$ exactly in finite precision, terminating Lanczos permanently even with full reorthogonalization), and the entire tridiagonal matrix $`T_2`$ contains only the truncated value of $`\varepsilon`$.

By contrast, standard Hestenes–Stiefel CG updates the residual $`r_1 = b - \alpha_0 A p_0`$ and search direction $`p_1 = r_1 + \beta_0 p_0`$ **componentwise**, never adding $`1`$ and $`\varepsilon`$ in a way that erases the small component of $`p_1^T A p_1`$: at step 1, $`p_1 = (-a_1, c_1, -a_1, c_1)^T`$ has $`a_1 = O(\varepsilon)`$ and $`c_1 = 2 - O(\varepsilon)`$, so in the denominator

$$p_1^T A p_1 = 2\left(a_1^2 + \varepsilon c_1^2\right),$$

the $`a_1^2 = O(\varepsilon^2)`$ term is **subdominant** to $`\varepsilon c_1^2 = O(\varepsilon)`$, keeping **all $`p`$ significand bits of $`\varepsilon`$ intact**! Consequently, HS-CG resolves the $`\varepsilon`$-eigenspace to full $`O(u)`$ precision (and even **exact** zero error in the breakdown regime).

### 2.2 Formalized Theorems

All floating-point operations (`fadd`, `fsub`, `fmul`, `fdiv`, `fsqrt`) are formalized in `CGvsLanczos.lean` using exact IEEE-754-2019 round-to-nearest-even (`fl`, `fsqrt`) over an exact rational ordered field `Q`, with **zero** approximations, **zero** overflow/underflow, and **zero** external libraries.

| Theorem | Precision / Regime | Lanczos (`std` = `paige` = `reorth`) | Hestenes–Stiefel CG (`hsCG`) | Separation |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 1** (`theorem_breakdown_all_precisions`) | All $`p \ge 2`$, $`\varepsilon = 2^{-(p+2)}`$ | Terminates at step 2 ($`\beta_2 = 0`$); $`T_2 = \frac{1}{2}\begin{pmatrix}1&1\\1&1\end{pmatrix}`$ is **singular** ($`\det = 0`$, $`LDL^T`$ pivot $`0`$); pseudoinverse fallback gives $`\|r\|_2^2 / \|b\|_2^2 = 1/2`$, forward error $`> 1/\sqrt{2}`$. | **Exact** solution $`x^* = (1, 2^{p+2}, 1, 2^{p+2})^T`$ at step 3 ($`\|r\|_2 = 0`$, forward error $`0`$). | Exact $`0`$ vs $`1/\sqrt{2}`$ breakdown |
| **Theorem 2** (`theorem_well_conditioned_lanczos_all_precisions`) | All $`p \ge 8`$, $`p+2 \le 2s`$, $`s \le p-3`$, $`\varepsilon = 2^{-s} + 2^{-(p+2)}`$ | Exact $`p`$-bit float with $`\kappa(A) < 2^s \le \frac{1}{8} u^{-1}`$; terminates at step 2 ($`\beta_2 = 0`$); even **exact infinite-precision solve** of $`T_2 y_2 = 2 e_1`$ gives $`\|r_L\|_2^2 / \|b\|_2^2 = 2^{-5}(2^s u)^2 > 2^{-5}(\kappa(A)u)^2`$. | (See Theorem 3) | $`\Omega(\kappa(A) u)`$ floor for Lanczos |
| **Theorem 3** (`theorem_well_conditioned_cg_separation`) | All $`p \ge 10`$, $`p+4 \le 2s`$, $`s \le p-3`$, same $`\varepsilon`$ as Thm 2 | Same as Theorem 2 ($`\|r_L\|_2 / \|b\|_2 = 2^{-5/2} \cdot 2^s u`$). | Within $`k \le 3`$ steps, $`\|r_{\mathrm{CG}}\|_2^2 / \|b\|_2^2 \le (512 u)^2`$. | $`\frac{\|r_{\mathrm{CG}}\|_2^2}{\|r_L\|_2^2} \le 2^{23 - 2s}`$ ($`\Omega(\kappa(A))`$ in norm) |
| **Theorem 4** (`theorem_binary64_specializations`) | IEEE-754 `binary64` ($`p = 53`$) | (1) $`\varepsilon = 2^{-55}`$: singular $`T_2`$, pinv $`\|r\|_2^2/\|b\|_2^2 = 1/2`$. (2) $`s=50`$: $`\|r_L\|_2^2/\|b\|_2^2 = 2^{-11}`$ ($`\approx 0.0221`$ in norm). | (1) Exact $`0`$ at step 3. (2) $`\|r_{\mathrm{CG}}\|_2^2/\|b\|_2^2 \le 2^{-88}`$ ($`\le 5.68 \times 10^{-14}`$ in norm) within 3 steps. | $`> 2^{77}`$ in squared residual ($`> 2.7 \times 10^{11}`$ in norm) |

---

## 3. Formalization Architecture & Verification Summary

- **Toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`).
- **Lean file:** `CGvsLanczos.lean` (pure `Init`-only, 0 external imports, 0 warnings, 0 errors).
  - Parts 1–2: Exact rational ordered field `Q`, `Q.abs`, `pow2 : Int -> Q`.
  - Part 3: Exact IEEE-754-2019 round-to-nearest-even `fl` and `fsqrt` (uniqueness, existence, relative error bound `fl_rel_err`, exact power-of-2 and tie-to-even rounding lemmas).
  - Parts 4–6: Finite-precision arithmetic, 4D vector operations, `hsCG`, `lanczosStd2`, `lanczosPaige2`, `lanczosReorth2`, tridiagonal determinant/`LDL^T` pivot/exact solve/pseudoinverse.
  - Part 7: Proof of Theorem 1 (`theorem_breakdown_all_precisions`).
  - Part 8: Proof of Theorem 2 (`theorem_well_conditioned_lanczos_all_precisions`).
  - Part 9: Proof of Theorem 3 (`theorem_well_conditioned_cg_separation`), including exact step-1 closed form (`thm3_cg_step1`), exact step-1 algebraic cancellation (`thm3_exact_update_close`), step-2 perturbation bounds (`thm3_cg_step2_bounds`), and the Case 1 ($`|r_{2,0}| \le 100u`$, $`k=2`$) / Case 2 ($`|r_{2,0}| > 100u`$, $`k=3`$) split.
  - Part 10: Proof of Theorem 4 (`theorem_binary64_specializations`) and `#print axioms`.
- **Axiom Audit (`#print axioms`):** All four main theorems depend **solely** on the three standard Lean 4 core axioms:
  - `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification (`verify_all.py`):**
  - Verifies `lean-toolchain`, compiles `CGvsLanczos.lean`, audits `#print axioms`, and performs a static hygiene scan across all `.lean`, `.py`, and `.md` files.
  - Independently simulates exact-rational IEEE-754 round-to-nearest-even arithmetic across all precisions $`p \in [2, 64]`$ (Theorem 1) and $`p \in [10, 64]`$ (Theorems 2 & 3), confirming that HS-CG actually achieves $`\le 1.29 u`$ in every tested well-conditioned case (well inside the formally certified $`512 u`$ bound).
  - Independently verifies Theorem 4 on native hardware IEEE-754 `binary64` (`float` and `math.sqrt`).
