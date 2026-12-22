# Technical Report: Disproof of Dmitrii Karp's Conjecture 2 (`arXiv:2312.07754`)

## 1. Target Open Problem

- **Source paper:** L. Kryvonos (ed.), *Open problems on polynomials, their zero distribution and related questions: 2023*, `arXiv:2312.07754` (December 2023).
- **Exact problem:** Section *Dmitrii Karp*, §1 (*Toeplitz determinants of Pochhammers*), **Conjecture 2** (originally Conjecture 5 of D. B. Karp, `arXiv:1203.1482` / *J. Math. Sci.* **193** (2013), 106–114).
- **Statement:** For a finite sequence $`\{f_k\}_{k=0}^n`$ and integer $`r \ge 2`$, let
  $$P_n^r(z) := \sum_{k_1+\cdots+k_r=n} \binom{n}{k_1,\ldots,k_r} f_{k_1}\cdots f_{k_r} \det\bigl[(z + j - i)_{k_i}\bigr]_{i,j=1}^r.$$
  *Conjecture 2:* Suppose the polynomial $`\sum_{k=0}^n f_k z^k`$ has only real negative zeros. Then the same holds for $`P_n^r(z)`$ for each $`r \ge 2`$.

## 2. Novelty Audit (December 2023 – December 2026)

1. **Exclusion check (`FORM-20709` PRs):**
   - PR `#2665`: Geno Nikolov's snake conjecture (G.N.) — distinct problem.
   - PR `#2181`: Dmitrii Karp's **Conjecture 3** on Hurwitz stability for finite $`\mathrm{PF}_d`$ sequences ($`d \ge r`$) — distinct problem.
   - PR `#4216`: Geno Nikolov's folklore conjecture on Markov's inequality with a majorant — distinct problem.
2. **Literature audit (`arXiv`, `Zenodo`, web through December 2026):**
   - H. Zweiman, *A proof of Karp's conjecture on the zeros of Toeplitz determinants of rising factorial series*, `arXiv:2610.18895` (October 2026), proved **Conjecture 1** (the $`r = 2`$ case $`P_n(z) = P_n^2(z)`$) for positive $`\mathrm{PF}_\infty`$ sequences. In Section 4 (*Concluding remarks*), Zweiman explicitly noted that the higher-order conjectures for $`r \ge 3`$ were not addressed and remained open.
   - No prior disproof or resolution of Karp's Conjecture 2 for $`r \ge 3`$ exists on `arXiv`, `Zenodo`, or the general web as of December 2026.

## 3. Counterexample and Complete Disproof

Choose $`r = 3`$, $`n = 11`$, and the binomial sequence $`f_k = \binom{11}{k}`$ ($`0 \le k \le 11`$).

### Step 1: Hypothesis Verification
Every coefficient $`f_k = \binom{11}{k}`$ is strictly positive, and the generating polynomial is
$$\sum_{k=0}^{11} f_k z^k = (z + 1)^{11}.$$
In any complexification $`\mathrm{Complex}\,K`$ of a linearly ordered integral domain $`K`$ (in particular $`\mathbb{C}`$), the unique zero is $`z = -1`$, which is real and strictly negative.

### Step 2: Exact Evaluation and Factorization of $`P_{11}^3(z)`$
Evaluating Karp's $`3 \times 3`$ Pochhammer Toeplitz sum directly (and independently via the coefficient of $`t^{11}/11!`$ in $`\det(f(z+j-i; t))_{i,j=1}^3`$ where $`f(x; t) = \sum_{k=0}^{11} \binom{11}{k} (x)_k t^k / k!`$) gives:
$$P_{11}^3(z) = 13860699652800\,z^5 + 153268257542400\,z^4 + 658799211470400\,z^3 + 1375144657286400\,z^2 + 1396367382009600\,z + 553800094848000.$$
Factoring out the greatest common divisor $`15697281600`$ and the linear factors $`(z+2)(z+3)`$ yields the exact identity in $`\mathbb{Z}[z]`$:
$$P_{11}^3(z) = 15697281600 \cdot (z + 2)(z + 3)\bigl(883 z^3 + 5349 z^2 + 9926 z + 5880\bigr).$$

### Step 3: Negative Cubic Discriminant Obstruction
Let $`q(z) = 883 z^3 + 5349 z^2 + 9926 z + 5880`$. Its cubic discriminant is
$$\Delta(q) = 18abcd - 4b^3 d + b^2 c^2 - 4ac^3 - 27a^2 d^2 = -623476452956 < 0.$$
On the other hand, if $`P_{11}^3(z)`$ split into linear factors over a linearly ordered integral domain $`K`$ (such as $`\mathbb{R}`$), cancelling the factors $`(z+2)`$ and $`(z+3)`$ and comparing degrees forces $`q(z) = 883 (z - r_1)(z - r_2)(z - r_3)`$ for some $`r_1, r_2, r_3 \in K`$. By Vieta's formulas and the universal cubic discriminant identity,
$$\Delta(q) = \bigl(883^2 (r_1 - r_2)(r_2 - r_3)(r_3 - r_1)\bigr)^2 \ge 0,$$
contradicting $`\Delta(q) = -623476452956 < 0`$.

Numerically, the roots of $`q(z)`$ are $`z_1 \approx -3.1842608737`$ and $`z_{2,3} \approx -1.4367483854 \pm 0.1643588836\,i`$.

### Step 4: Robustness (Distinct Negative Real Roots)
The counterexample is not an artifact of repeated roots. For $`f(z) = \prod_{j=1}^{11} (z + j)`$ (eleven strictly distinct negative real roots), $`P_{11}^3(z)`$ again factors as $`C (z+2)(z+3) q_{\mathrm{dist}}(z)`$ where $`q_{\mathrm{dist}}`$ is a cubic with strictly negative discriminant
$$\Delta(q_{\mathrm{dist}}) = -1301949457625504488799130691153431394617210366397627280845067398493222599991 < 0.$$
Similarly, for $`f(z) = (z+1)^{12}`$ ($`r = 3, n = 12`$), $`P_{12}^3(z)`$ has degree 6 with only 4 real roots.

## 4. Lean 4 Formalization Summary

- **File:** `KarpConjecture2Disproof.lean` (`Init`-only, Lean `v4.36.0`, zero external imports, zero warnings/errors).
- **Main theorems:**
  - `KarpConjecture2Disproof.genPoly_f11_eq`: proves $`\sum_{k=0}^{11} f_{11}(k) z^k = (z+1)^{11}`$. Axioms: `[]`.
  - `KarpConjecture2Disproof.karpP3_f11_coeffs`: proves the exact coefficient list of $`P_{11}^3(z)`$ directly from Karp's definition. Axioms: `[propext, Classical.choice, Quot.sound]`.
  - `KarpConjecture2Disproof.karpP3_f11_factor`: proves $`P_{11}^3(z) = 15697281600 (z+2)(z+3)(883 z^3 + 5349 z^2 + 9926 z + 5880)`$. Axioms: `[propext, Classical.choice, Quot.sound]`.
  - `KarpConjecture2Disproof.cubicQ_disc_eq`: proves $`\Delta(q) = -623476452956`$. Axioms: `[]`.
  - `KarpConjecture2Disproof.karp_conjecture_2_disproved`: for any linearly ordered integral domain $`K`$ (e.g. $`\mathbb{R}`$), proves that every complex zero of $`\sum_{k=0}^{11} f_{11}(k) z^k`$ in $`\mathrm{Complex}\,K`$ is real and strictly negative, while $`P_{11}^3(z)`$ does not split into linear factors over $`K`$. Axioms: `[propext, Classical.choice, Quot.sound]`.
  - `KarpConjecture2Disproof.karp_conjecture_2_disproved_complex`: proves that $`P_{11}^3(z)`$ cannot factor over $`\mathrm{Complex}\,K`$ with all zeros on the real axis. Axioms: `[propext, Classical.choice, Quot.sound]`.

## 5. Verification

Run `python verify_all.py` to execute all independent mathematical checks, static hygiene audits, Lean 4 compilation, and axiom verification.
