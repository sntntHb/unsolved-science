# Technical Report: Resolution of Simons Workshop Problem 3.4 (Ritz Values and Approximate Invariant Subspaces)

## 1. Problem Identification and Scope

- **Source Paper:** *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, `arXiv:2602.05394` (February 2026; updated August 2026).
- **Target Open Problem:** **Problem 3.4** (`prob:ritz1`, Section 3.3, *Ritz values and approximate invariant subspaces*, scribed by Rikhav Shah and Mark Embree).
- **Exclusion List Verification:** Problem 3.4 is strictly outside the exclusion list (`{2.13, 2.15, 3.9, 4.7}` and the least-squares matrix-sign equioscillation problem). A live check of `gh pr list --repo Okidoki9903/unsolved-science --state all --search "FORM-21771"` confirmed zero PRs claiming Problem 3.4.

### Problem Statement

For a given $`A \in \mathbb{C}^{n \times n}`$, let $`\widehat{\mathcal{V}}`$ denote an approximate invariant subspace of dimension $`d`$ of $`A`$, in the sense that there exists some $`d`$-dimensional invariant subspace $`\mathcal{V}`$ of $`A`$ with small subspace angle $`\angle(\mathcal{V}, \widehat{\mathcal{V}})`$. Let $`\mathcal{W}`$ be any other subspace of dimension $`r < n - d`$, and suppose the columns of $`Q`$ form an orthonormal basis for $`\mathcal{Q} = \widehat{\mathcal{V}} + \mathcal{W}`$. Provide conditions ensuring that $`d`$ eigenvalues of $`Q^{\mathrm{H}} A Q`$ approximate the $`d`$ eigenvalues of $`A`$ associated with $`\mathcal{V}`$, irrespective of $`\mathcal{W}`$.

## 2. Independent Novelty Audit (February 2026 -- December 2026)

- **Updated source (`arXiv:2602.05394`, August 2026 LaTeX):** Contains explicit `\begin{update}` blocks tracking resolutions of Problems 2.4, 2.9 (partial), 2.20 ($`s=2`$), 3.5 (general $`A`$), 4.2, 4.3, 4.6, 5.1, 5.2, 5.3, 5.4, and 5.5. Problem 3.4 (`prob:ritz1`) has **no update block** and remains completely open.
- **External literature search (`arxiv.org`, `zenodo.org`, general web through December 2026):** Confirmed zero papers or preprints resolving Problem 3.4 between February 2026 and December 2026. (Problem 5.6 was resolved by `arXiv:2609.13946` and was skipped.)
- **Repository PR audit:** Confirmed zero open or closed PRs in `Okidoki9903/unsolved-science` targeting Problem 3.4.

## 3. Complete Mathematical Resolution

Let $`[V, V_\perp] \in \mathbb{C}^{n \times n}`$ be a unitary Schur basis with $`\operatorname{col}(V) = \mathcal{V}`$ and $`V_\perp^{\mathrm{H}} A V = 0`$, giving $`A_{11} = V^{\mathrm{H}} A V \in \mathbb{C}^{d \times d}`$ and $`A_{22} = V_\perp^{\mathrm{H}} A V_\perp \in \mathbb{C}^{(n-d) \times (n-d)}`$. Since the spectrum of $`Q^{\mathrm{H}} A Q`$ is invariant under unitary basis changes of $`\mathcal{Q}`$, choose an orthonormal basis $`Q = [Q_1, Q_2]`$ with $`\operatorname{col}(Q_1) = \widehat{\mathcal{V}}`$, $`Q_2^{\mathrm{H}} Q_1 = 0`$, and orthonormal-frame proximity $`\|Q_1 - V\|_2 \le \tau < 1`$ (for Procrustes-aligned bases, $`\tau = 2 \sin(\angle(\mathcal{V}, \widehat{\mathcal{V}})/2) \le \sqrt{2} \sin\angle(\mathcal{V}, \widehat{\mathcal{V}})`$). Write
$$H = Q^{\mathrm{H}} A Q = \begin{bmatrix} H_{11} & H_{12} \\ H_{21} & H_{22} \end{bmatrix}.$$

### Core Structural Lemmas (Irrespective of $`\mathcal{W}`$)

1. **Block Perturbation Bounds (`block_perturbation_H21`, `block_perturbation_H11`, `block_perturbation_H12`):**
   $$\|H_{21}\|_2 \le 2 \|A\|_2 \tau, \qquad \|H_{11} - A_{11}\|_2 \le 2 \|A\|_2 \tau, \qquad \|H_{12}\|_2 \le \|A\|_2.$$
2. **Numerical-Range Proximity of $`H_{22}`$ (`rayleigh_H22_prox`):** For every $`y \in \mathbb{C}^r`$ with $`u = Q_2 y`$, $`a = V^{\mathrm{H}} u`$, $`b = V_\perp^{\mathrm{H}} u`$, we have $`\|a\|_2 \le \tau \|y\|_2`$, $`\|a\|_2^2 + \|b\|_2^2 = \|y\|_2^2`$, and
   $$|y^{\mathrm{H}} H_{22} y - b^{\mathrm{H}} A_{22} b| \le \|A\|_2 \tau \|y\|_2^2.$$
   Consequently, the entire numerical range $`W(H_{22})`$ lies within a $`2 \|A\|_2 \tau`$-neighborhood of $`W(A_{22})`$, completely independent of $`\mathcal{W}`$ and $`r`$.
3. **Sylvester Operator Lower Bounds & Invertibility (`mat_injective_imp_surjective`, `sylvester_surjective`, `sylvester_lower_bound_numRange`, `sylvester_lower_bound_diag`):**
   - If $`W(M_1)`$ and $`W(M_2)`$ are separated by a strip of width $`\tilde{\delta} > 0`$, then $`\|M_2 X - X M_1\|_{\mathrm{F}} \ge \tilde{\delta} \|X\|_{\mathrm{F}}`$ for all $`X \in \mathbb{C}^{r \times d}`$ (with constant $`1`$, dimension-free).
   - If $`M_1 = P \operatorname{diag}(\lambda_1, \dots, \lambda_d) P^{-1}`$ and $`\operatorname{dist}(\Lambda(M_1), W(M_2)) \ge \delta' > 0`$, then $`\|M_2 X - X M_1\|_{\mathrm{F}} \ge (\delta' / (\|P\|_2 \|P^{-1}\|_2)) \|X\|_{\mathrm{F}}`$, without requiring $`W(M_1) \cap W(M_2) = \emptyset`$.
   - Inductive Gaussian elimination over $`\mathbb{C}`$ proves that every injective linear map $`\mathbb{C}^N \to \mathbb{C}^N`$ is surjective, yielding invertibility of the Sylvester operator $`T(X) = H_{22} X - X H_{11}`$.
4. **Banach Fixed-Point Theorem for the Algebraic Riccati Equation (`riccati_exists`, `block_triangular_similarity`, `eigenpair_lift`):** Whenever $`4 \|H_{12}\|_2 \|H_{21}\|_{\mathrm{F}} < \operatorname{sep}^2`$, Picard iteration converges in Frobenius norm to a solution $`X \in \mathbb{C}^{r \times d}`$ of $`H_{22} X - X H_{11} = -H_{21} + X H_{12} X`$ with $`\|X\|_{\mathrm{F}} \le 2 \|H_{21}\|_{\mathrm{F}} / \operatorname{sep}`$. The invertible similarity $`S = \begin{bmatrix} I_d & 0 \\ X & I_r \end{bmatrix}`$ satisfies
   $$S^{-1} H S = \begin{bmatrix} H_{11} + H_{12} X & H_{12} \\ 0 & H_{22} - X H_{12} \end{bmatrix},$$
   lifting every eigenpair $`(\mu, v)`$ of $`\widetilde{A}_{11} = H_{11} + H_{12} X`$ to an exact eigenpair $`(\mu, [v; X v])`$ of $`Q^{\mathrm{H}} A Q`$.

### Main Theorems

- **Theorem A (`SimonsRitz.problem3_4_numRange_separation`):** Under numerical-range strip separation $`\operatorname{dist}(W(A_{11}), W(A_{22})) \ge \delta > 0`$, $`\tilde{\delta} = \delta - 4 \|A\|_2 \tau > 0`$, and $`8 \sqrt{d} \|A\|_2^2 \tau < \tilde{\delta}^2`$, $`Q^{\mathrm{H}} A Q`$ is explicitly similar to a block upper-triangular matrix with leading $`d \times d`$ block $`\widetilde{A}_{11}`$ satisfying
  $$\|\widetilde{A}_{11} - A_{11}\|_2 \le 2 \|A\|_2 \tau + \frac{4 \sqrt{d} \|A\|_2^2 \tau}{\tilde{\delta}},$$
  and every eigenvalue of $`\widetilde{A}_{11}`$ is an exact Ritz value of $`Q^{\mathrm{H}} A Q`$ (irrespective of $`\mathcal{W}`$ and without any diagonalizability assumption on $`A_{11}`$).
- **Scalar Corollary (`SimonsRitz.problem3_4_scalar_ritz`):** For $`d = 1`$, there exists an explicit exact Ritz value $`\mu`$ of $`Q^{\mathrm{H}} A Q`$ with $`|\mu - \lambda_1| \le 2 \|A\|_2 \tau + 4 \|A\|_2^2 \tau / \tilde{\delta}`$.
- **Theorem B (`SimonsRitz.problem3_4_spectral_separation`):** For diagonalizable $`A_{11} = P \operatorname{diag}(\lambda_1, \dots, \lambda_d) P^{-1}`$, numerical-range separation of $`W(A_{11})`$ is not required: assuming only $`\operatorname{dist}(\Lambda(A_{11}), W(A_{22})) \ge \delta > 0`$, $`\operatorname{sep} = (\delta - 2 \|A\|_2 \tau)/(M_P M_{P^{-1}}) - 2 \|A\|_2 \tau > 0`$, and $`8 \sqrt{d} \|A\|_2^2 \tau < \operatorname{sep}^2`$, every eigenvalue $`\mu`$ of $`\widetilde{A}_{11}`$ is an exact Ritz value of $`Q^{\mathrm{H}} A Q`$ and by Bauer--Fike (`bauer_fike`) satisfies
  $$\min_{1 \le j \le d} |\mu - \lambda_j| \le M_P M_{P^{-1}} \left(2 \|A\|_2 \tau + \frac{4 \sqrt{d} \|A\|_2^2 \tau}{\operatorname{sep}}\right).$$
- **Theorem C (`SimonsRitz.problem3_4_sharpness_counterexample`):** Numerical-range separation from $`W(A_{22})`$ cannot be weakened to eigenvalue separation from $`\Lambda(A_{22})`$. For the $`3 \times 3`$ diagonalizable matrix
  $$A(\alpha) = \begin{bmatrix} 0 & \alpha & \alpha \\ 0 & 1 & 0 \\ 0 & 0 & -1 \end{bmatrix} \quad (\alpha > 0)$$
  with $`\mathcal{V} = \operatorname{span}\{e_1\}`$ ($`\lambda_1 = 0`$), $`\Lambda(A_{22}) = \{1, -1\}`$ ($`\operatorname{dist}(0, \Lambda(A_{22})) = 1`$), $`0 \in W(A_{22}) = [-1, 1]`$, and orthonormal $`Q = [Q_1, Q_2]`$ with $`\sin\angle(\mathcal{V}, \widehat{\mathcal{V}}) = s \in (0, 1)`$, we have $`Q^{\mathrm{H}} A(\alpha) Q = \begin{bmatrix} 0 & \sqrt{2}\alpha c + s \\ s & 0 \end{bmatrix}`$ and every Ritz value $`\mu`$ satisfies $`|\mu - 0|^2 = s (\sqrt{2}\alpha c + s) = \Theta(s)`$, giving $`|\mu - \lambda_1| = \Omega(\sqrt{s})`$ instead of $`O(s)`$.

## 4. Formalization and Verification Summary

- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`).
- **Lean File:** `RitzApproxInvariantSubspace.lean` (5,760 lines, `Init`-only, zero external imports, zero custom axioms, zero errors, zero warnings).
- **Concrete Foundations:** Constructs the complete ordered field `R` (Cauchy sequences of `Rat` with Cauchy completeness `R.cauchy_converges` and bisection `R.sqrt`), complex numbers `C = R × R`, finite sums, inner products, Frobenius/operator norm bounds, and inductive Gaussian elimination from first principles.
- **Axiom Audit (`#print axioms`):**
  - `SimonsRitz.problem3_4_numRange_separation`: `[propext, Classical.choice, Quot.sound]`
  - `SimonsRitz.problem3_4_scalar_ritz`: `[propext, Classical.choice, Quot.sound]`
  - `SimonsRitz.problem3_4_spectral_separation`: `[propext, Classical.choice, Quot.sound]`
  - `SimonsRitz.problem3_4_sharpness_counterexample`: `[propext, Classical.choice, Quot.sound]`
- **Verification Harness:** `verify_all.py` (398 lines, stdlib-only) compiles the Lean file, verifies the exact axiom sets, audits all `.lean`, `.py`, and `.md` files for banned tokens and disallowed constructs, and independently verifies Theorems A, B, and C numerically in pure Python.
