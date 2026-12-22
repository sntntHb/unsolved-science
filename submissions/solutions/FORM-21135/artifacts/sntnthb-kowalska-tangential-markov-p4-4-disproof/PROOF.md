# Research Report: Disproof of the Conjecture in Problem 4.4 (`FORM-21135`, Part 2)

## 1. Target Problem

- **Source:** M. Baran, L. Białas-Cież, R. Eggink, A. Kowalska, B. Nagy, and R. Pierzchała (2017), *"Selected open problems in polynomial approximation and potential theory"*, *Dolomites Research Notes on Approximation* (DRNA) 10, pp. 161–168 (DOI: `10.14658/PUPJ-DRNA-2017-Special_Issue-15`).
- **Excluded problems (already resolved / PR'd):** Problems 5.1, 5.2, 5.3.
- **Target resolved here:** The explicit conjecture in **Problem 4.4** (Section 4, A. Kowalska, p. 164):
  > **Problem 4.4.** When is the best exponent a multiple of the multiplicity?
  > The conjecture is that the best exponent is a multiple of the multiplicity for a subset of a singular algebraic curve when a singular point of this curve is an endpoint of this subset.
- **Resolution:** **DISPROVED** (completely and unconditionally, via an explicit degree-4 irreducible real algebraic curve $`A`$ with a triple singular point $`(0, 0)`$ of multiplicity $`\mu = 3`$ and a compact smooth embedded arc $`K \subset A`$ with endpoint $`(0, 0)`$ whose best tangential Markov exponent is $`l^* = 2 \notin 3\mathbb{Z}`$).

## 2. Novelty Audit (2017–2026)

A comprehensive literature search through December 2026 (covering arXiv, Zenodo, *Annales Polonici Mathematici*, *Banach Center Publications*, *Journal of Mathematical Analysis and Applications*, *Results in Mathematics*, and subsequent works of A. Kowalska, L. Białas-Cież, J.-P. Calvi, M. Baran, L. Gendre, and L. P. Bos) confirmed:

- No arXiv or Zenodo preprint from 2017–2026 resolves the Conjecture in Problem 4.4.
- Subsequent papers by A. Kowalska and coauthors — notably Białas-Cież–Calvi–Kowalska (2018, *JMAA* 459:822–838, *"Polynomial inequalities on certain algebraic hypersurfaces"*) and Kowalska (2024, *Results Math.* 79:135, *"Markov and Division Inequalities on Algebraic Sets"*) — study multivariate Markov and Schur-type division inequalities and admissible meshes on algebraic varieties in $`\mathbb{C}^N`$, and do not resolve or refute the conjecture in Problem 4.4.
- Other numbered problems in the 2017 paper outside `{5.1, 5.2, 5.3}` were also audited: Problems 6.1–6.2 are closely connected to Kalmykov–Nagy–Totik (2017, *Acta Math.* 219:21–63); Problems 2.1, 3.1, 4.1–4.3, 4.5–4.6, 5.4, and 7.1–7.3 remain deep open or open-ended classification problems.

## 3. Mathematical Counterexample and Proof Summary

Define:

$$

F(x, y) := x^4 + 4x^2 y - y^3 \in \mathbb{R}[x, y] \subset \mathbb{C}[x, y],

$$
$$

A := \{(x, y) \in \mathbb{R}^2 : F(x, y) = 0\}, \qquad A_{\mathbb{C}} := \{(z, w) \in \mathbb{C}^2 : F(z, w) = 0\},

$$
$$

\gamma(t) := (t^3 - 4t,\; t^4 - 4t^2), \qquad K := \gamma([0, 1]) \subset A.

$$
### Key Theorems Established

1. **Containment and Geometry (`gamma_on_curve`, `origin_is_singular`, `gamma_inj_on_unit`, `gammaSpeed_ge_one`):**
   - $`F(\gamma(t)) = t^4(t^2 - 4)^3((t^2 - 4) + 4 - t^2) = 0`$ for all $`t \in \mathbb{R}`$, so $`K \subset A`$.
   - $`\gamma(0) = \gamma(2) = \gamma(-2) = (0, 0)`$ with $`\nabla F(0, 0) = (0, 0)`$, so $`(0, 0)`$ is a singular point of $`A`$ with three distinct smooth real branches (tangent slopes $`0, 2, -2`$).
   - On $`[0, 1]`$, $`x'(t) = 3t^2 - 4 \le -1 < 0`$, so $`\gamma|_{[0,1]}`$ is injective (a smooth regular embedding onto $`K`$) with endpoint $`\gamma(0) = (0, 0)`$ and speed $`\|\gamma'(t)\| = \sqrt{(3t^2 - 4)^2 + (4t^3 - 8t)^2} \ge 1`$ on $`[0, 1]`$, with $`\|\gamma'(0)\| = 4`$.

2. **Irreducibility and Smallest Complex Algebraic Curve (`F_C_irreducible_over_C`, `F_C_divides_vanishing_on_K`):**
   - Viewing $`F_C(z, w) = -w^3 + 4z^2 w + z^4 \in \mathbb{C}[z][w]`$, any nonconstant factorization forces a monic linear factor $`w - r(z)`$ with $`r \in \mathbb{C}[z]`$ satisfying $`r(z)^3 - 4z^2 r(z) - z^4 = 0`$. Comparing top degrees ($`3\deg r`$, $`\deg r + 2`$, and $`4`$) yields a contradiction for every $`\deg r \ge 0`$ (and for $`r = 0`$). Hence $`F_C`$ is irreducible in $`\mathbb{C}[z, w]`$.
   - For any $`Q \in \mathbb{C}[z, w]`$ vanishing on $`K`$, Euclidean division by $`F_C`$ in $`\mathbb{C}[z][w]`$ yields $`Q = S \cdot F_C + r_0(z) + w r_1(z) + w^2 r_2(z)`$. Restricting to $`\gamma(t) = (x(t), t x(t))`$ gives $`r_0(x(t)) + t(x(t) r_1(x(t))) + t^2(x(t)^2 r_2(x(t))) \equiv 0`$ in $`\mathbb{C}[t]`$. Since $`\deg x(t) = 3`$, the three terms have degrees congruent to $`0, 1, 2 \pmod 3`$ respectively, forcing $`r_0 = r_1 = r_2 = 0`$ and hence $`F_C \mid Q`$. Thus $`A_{\mathbb{C}} = \{F_C = 0\}`$ is the smallest complex algebraic curve containing $`K`$.

3. **Multiplicity at $`(0, 0)`$ equals $`3`$ (`line_restriction_F_C`, `multiplicity_at_origin_eq_3`):**
   - For any complex line $`L = \mathbb{C}(a, b)`$ with $`(a, b) \neq (0, 0)`$, $`F_C(a s, b s) = s^3 (b(4a^2 - b^2) + a^4 s)`$. Thus the order of vanishing at $`s = 0`$ is $`3`$ whenever $`b(4a^2 - b^2) \neq 0`$ (in particular for $`(a, b) = (0, 1)`$) and $`4`$ on the three tangent lines.
   - For $`0 < |z| < 1`$, the $`w`$-discriminant of $`F_C(z, \cdot)`$ is $`\Delta_w = z^6 (256 - 27 z^2) \neq 0`$, giving $`3`$ distinct sheets. Hence $`\mu_{(0,0)}(A_{\mathbb{C}}) = 3`$.

4. **Tangential Markov Inequality — Best Exponent $`l^* = 2`$ (`tangential_markov_upper_bound`, `no_exponent_lt_two`):**
   - **Upper bound ($`l = 2`$):** For any $`P \in \mathbb{R}[x, y]`$ of total degree $`n \ge 1`$, $`g(t) := P(\gamma(t))`$ has degree $`\le 4n`$. Applying Markov's inequality on $`[0, 1]`$ (proved completely from scratch via Chebyshev alternating extrema, IVT, EVT, and Rolle's theorem: $`\|g'\|_{[0,1]} \le 4 (\deg g)^2 \|g\|_{[0,1]}`$) together with $`\|\gamma'(t)\| \ge 1`$ gives:
     $$
     \|D_T P\|_K \le \|g'\|_{[0,1]} \le 4 (4n)^2 \|g\|_{[0,1]} = 64\, n^2 \|P\|_K.
     $$
   - **Lower bound ($`l \ge 2`$):** Taking $`P_n(x, y) := T_n(1 + \frac{2}{3} x)`$ ($`\deg P_n \le n`$), since $`x([0,1]) = [-3, 0]`$ maps to $`[-1, 1]`$, we have $`\|P_n\|_K \le 1`$, while at $`t = 0`$:
     $$
     |D_T P_n(0, 0)| = \frac{|T_n'(1) \cdot \frac{2}{3} \cdot (-4)|}{4} = \frac{2}{3} n^2.
     $$
     Consequently, for every $`M > 0`$ and every rational exponent $`k/m < 2`$ ($`m > 0`$, $`k < 2m`$), there exists $`n \ge 1`$ such that $`(|D_T P_n(0, 0)|)^m > M^m n^k`$.
   - Hence the best possible exponent is $`l^* = 2`$.

5. **Contradiction (`disproof_problem_4_4_conjecture`):**
   - $`l^* = 2`$ is not a multiple of $`\mu = 3`$ ($`\neg \exists k \in \mathbb{N},\; 2 = 3k`$ and $`\neg \exists k \in \mathbb{Z},\; 2 = 3k`$).

## 4. Formal Verification Summary

- **Lean 4 file:** `Form21135Problem44.lean` (5,850 lines, standalone `Init`-only, zero external imports).
- **Toolchain:** `leanprover/lean4:v4.36.0`.
- **Lean compilation result:** Exit code `0`, zero errors, zero warnings.
- **Axiom check (`#print axioms disproof_problem_4_4_conjecture`):**
  `[propext, Classical.choice, Quot.sound]` (standard axioms only; zero custom axioms, zero unproven placeholders).
- **Python verification (`verify_all.py`):** Portable stdlib-only Python 3 script, exit code `0`, prints `ALL CHECKS PASSED`.
