# Technical Report: Resolution of Problems 5.1 and 5.2 (Baran et al., DRNA 10, 2017)

## 1. Source Paper and Problem Statements

**Source:** Mirosław Baran, Leokadia Białas-Cież, Raimondo Eggink, Agnieszka Kowalska, Béla Nagy, and Rafał Pierzchała (2017), *"Selected open problems in polynomial approximation and potential theory"*, *Dolomites Research Notes on Approximation* (DRNA) 10 (Special Issue dedicated to Annie Cuyt), pp. 161–168.
**DOI:** `10.14658/PUPJ-DRNA-2017-Special_Issue-15`
**Diamond OA PDF:** `https://drna.padovauniversitypress.it/system/files/papers/BaranCiezEgginkKowalskaNagyPierzcha%25C5%2582a_DRNA2017.pdf`

### Exact Definitions from Section 5 (pp. 164–165)

Let $`q(P) = \|P\|`$ be a norm in the linear space $`\mathbb{P}(\mathbb{C})`$ of all polynomials in one variable with coefficients in $`\mathbb{C}`$. Let $`\mathbb{P}_n(\mathbb{C}) = \{P \in \mathbb{P}(\mathbb{C}) : \deg P \le n\}`$ and $`\mathbb{M}_n(\mathbb{C})`$ be the set of monic polynomials of degree $`n`$. Put

$$
t_n(q) = \inf\{\|P\| : P \in \mathbb{M}_n(\mathbb{C})\}, \qquad t(q) = \inf_{n \ge 1} t_n(q)^{1/n}.
$$

- **A.Markov's property:** There exist positive constants $`M, m > 0`$ such that for each $`n \ge 1`$,
  $$
  \|P'\| \le M n^m \|P\|, \qquad P \in \mathbb{P}_n(\mathbb{C}).
  $$
- **V.Markov's property:** There exist positive constants $`M_1, m_1 > 0`$ such that
  $$
  \|P^{(k)}\| / k! \le M_1^k (n^k / k!)^{m_1} \|P\|, \qquad P \in \mathbb{P}_n(\mathbb{C}), \quad k = 1, \dots, n.
  $$
- **Markov exponent and asymptotic exponent:**
  $$
  m(q) = \inf\{m : \text{A.Markov's property holds with } m\}, \qquad m^*(q) = \limsup_{k \to \infty} \frac{m_k(q)}{k},
  $$
  where $`m_k(q) = \inf\{m_k : \|P^{(k)}\| \le \text{const.}\,(\deg P)^{m_k} \|P\| \text{ for each } P\}`$.

### Exact Problem Statements (p. 165)

- **Problem 5.1.** *Does A.Markov's property together with $`t(q) > 0`$ imply V.Markov's property for any norm $`q`$?*
- **Problem 5.2.** *Does A.Markov's property with $`m(q) = 1`$ or $`m^*(q) = 1`$ imply V.Markov's property?*

*(Problem 5.3 was explicitly excluded prior to investigation.)*

## 2. Novelty Audit (2017–2026)

A literature search across Padova University Press (DRNA), arXiv (`math.CA`, `math.CV`), Zenodo, and follow-up works by Baran, Białas-Cież, Kowalska, and Ozorka (2017–2026) confirmed:
- Baran and Kowalska (2017, arXiv:1706.07175, *"Generalized Nikolskii's property and asymptotic exponent in Markov's inequality"*) studied $`m^*(q)`$ for norms with Nikolskii's property, establishing $`m^*(q) = m(q)`$ in that class, without resolving Problems 5.1 or 5.2 for general norms.
- Baran and Białas-Cież (2019, *Ann. Polon. Math.*, *"On the behaviour of constants in some polynomial inequalities"*) studied optimal constants in HCP and V.Markov's inequality for compact sets, not general norms.
- Baran and Ozorka (2019) studied V.Markov's inequality in $`L^p`$ norms on $`[-1, 1]`$.
- No resolution of Problem 5.1 or Problem 5.2 appears in the literature through December 2026.

## 3. Complete Mathematical Resolution (Counterexample)

**Answer to Problem 5.1 and Problem 5.2:** **No.**

### Sawtooth Weighted $`\ell^1`$ Norm

For each $`j \in \mathbb{N}_0`$, define

$$
w_j := \begin{cases}
r^{2 \cdot 4^r - j} & \text{if } 4^r \le j \le 2 \cdot 4^r \text{ for some } r \ge 1, \\
1 & \text{otherwise.}
\end{cases}
$$

Notice that the intervals $`[4^r, 2 \cdot 4^r]`$ ($`r \ge 1`$) are pairwise disjoint and strictly separated because $`2 \cdot 4^r < 4^{r+1} - 1`$ for all $`r \ge 1`$. Define on $`\mathbb{P}(\mathbb{C})`$:

$$
q(P) = \|P\| := \sum_{j=0}^{\deg P} w_j |a_j| \qquad \text{for } P(x) = \sum_{j=0}^{\deg P} a_j x^j.
$$

### Verification of All Five Properties

1. **Norm axioms:** Since $`w_j \ge 1 > 0`$ for all $`j`$, $`q`$ is a norm on $`\mathbb{P}(\mathbb{C})`$.
2. **Chebyshev constant $`t(q) = 1 > 0`$:** For every $`n \ge 1`$ and every $`P \in \mathbb{M}_n(\mathbb{C})`$, $`a_n = 1`$ gives $`\|P\| \ge w_n \ge 1 = 1^n`$, with equality for $`P(x) = x^n`$. Thus $`t_n(q) = w_n \ge 1`$ for all $`n \ge 1`$. Moreover, $`t_{2 \cdot 4^r}(q) = w_{2 \cdot 4^r} = 1`$ for all $`r \ge 1`$, so $`t(q) = \inf_{n \ge 1} t_n(q)^{1/n} = 1 > 0`$.
3. **A.Markov's property and $`m(q) \le 1`$, $`m_k(q) \le k`$:** For every $`j \ge 1`$:
   - If $`4^r < j \le 2 \cdot 4^r`$, then $`w_{j-1} / w_j = r`$.
   - If $`j = 4^r`$, then $`w_{j-1} = 1`$ and $`w_j = r^{4^r} \ge 1`$, so $`w_{j-1} / w_j \le 1`$.
   - Otherwise, $`w_{j-1} = w_j = 1`$, so $`w_{j-1} / w_j = 1`$.

   For every integer $`s \ge 1`$ and every $`r \ge 1`$, writing $`q_0 = \lfloor r / s \rfloor`$ gives $`r \le (q_0 + 1)s \le 4^{q_0} s`$ and $`q_0 s \le r`$, whence $`r^s \le s^s \cdot 4^r`$. Since $`4^r \le j`$ on $`[4^r, 2 \cdot 4^r]`$, we obtain for all $`j \ge 1`$ and $`s \ge 1`$:
   $$
   w_{j-1}^s \le s^s j w_j^s.
   $$
   By the root-free power-sum inequality (proved in Lean for any ordered field), for all $`n \ge 1`$, $`s \ge 1`$, and $`P \in \mathbb{P}_n(\mathbb{C})`$:
   $$
   \|P'\|^s \le s^s n^{s+1} \|P\|^s, \qquad \text{i.e.,} \qquad \|P'\| \le s \, n^{1 + 1/s} \|P\|.
   $$
   In particular, $`s = 1`$ yields $`\|P'\| \le n^2 \|P\|`$ (A.Markov's property with $`M = 1, m = 2`$). Iterating $`k`$ times yields $`\|P^{(k)}\| \le s^k n^{k(1+1/s)} \|P\|`$, so $`m_k(q) \le k`$ for every $`k \ge 1`$ and $`m(q) \le 1`$.
4. **Exact exponents $`m_k(q) = k`$, $`m(q) = 1`$, $`m^*(q) = 1`$:** Fix $`k \ge 1`$. For sufficiently large $`r`$, set $`n = 4^r - 1 \ge 2k`$ with $`n - k > 2 \cdot 4^{r-1}`$. Then $`w_n = w_{n-k} = 1`$, so $`P(x) = x^n`$ satisfies $`\|P\| = 1`$ and
   $$
   \|P^{(k)}\| = \frac{n!}{(n-k)!} \ge (n - k)^k \ge \left(\frac{n}{2}\right)^k.
   $$
   Hence no exponent $`\alpha < k`$ can bound $`\|P^{(k)}\| \le C n^\alpha \|P\|`$. Combining with (3) gives $`m_k(q) = k`$ for every $`k \ge 1`$, so $`m(q) = m_1(q) = 1`$ and $`m^*(q) = \limsup_{k \to \infty} m_k(q)/k = 1`$.
5. **Failure of V.Markov's property:** Suppose $`\|P^{(k)}\| / k! \le M_1^k (n^k / k!)^{m_1} \|P\|`$ held for some $`M_1, m_1 > 0`$. Set $`d = \lceil m_1 \rceil \in \mathbb{N}`$. Since $`n^k / k! \ge 1`$ for $`1 \le k \le n`$, we have $`(n^k / k!)^{m_1} \le (n^k / k!)^d`$. Choose an integer $`r \ge 1`$ with $`r > M_1 \cdot 6^d`$, and set $`k = 4^r`$, $`n = 2k`$, $`P(x) = x^{2k} \in \mathbb{P}_n(\mathbb{C})`$. Using the elementary inequality $`(2k)^k \le 6^k \cdot k!`$ (proved from $`(k+1)^k \le 3 k^k`$):
   $$
   M_1^k \left(\frac{n^k}{k!}\right)^d \|P\| \le M_1^k (6^k)^d \cdot 1 = (M_1 \cdot 6^d)^k < r^k \le \binom{2k}{k} r^k = \frac{\|P^{(k)}\|}{k!},
   $$
   a contradiction. Thus $`q`$ does not have V.Markov's property.

## 4. Lean 4 Formalization and Verification Summary

- **File:** `MarkovCounterexample.lean` (2,222 lines, standalone pure Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Main Theorems:**
  - `MarkovCounterexample.problem_5_1_and_5_2_counterexample` — Proves all 10 conjuncts (4 norm axioms, $`t(q) \ge 1`$ and attainment $`t_{2 \cdot 4^r}(q) = 1`$, A.Markov with $`M=1, m=2`$, iterated A.Markov for all $`k, s \ge 1`$, lower bound $`m_k(q) \ge k`$ for all $`k \ge 1`$ and rational $`p/s < k`$, and failure of V.Markov for all $`M_1 > 0, d \in \mathbb{N}`$) over any Archimedean ordered field `R` and normed field `(K, |·|)` over `R` (covering $`(\mathbb{C}, \mathbb{R}, |\cdot|)`$ verbatim).
  - `MarkovCounterexample.problem_5_1_and_5_2_counterexample_RatQ` — Concrete non-vacuity instantiation on exact rationals `RatQ` built from scratch in `Init`-only Lean 4.
- **Compiler Output:** `lean.exe MarkovCounterexample.lean` exited with code `0` (zero errors, zero warnings).
- **Axioms (`#print axioms`):**
  - `MarkovCounterexample.problem_5_1_and_5_2_counterexample`: `[propext, Classical.choice, Quot.sound]`
  - `MarkovCounterexample.problem_5_1_and_5_2_counterexample_RatQ`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification:** `verify_all.py` (stdlib-only, exact `int` / `Fraction` arithmetic) exited with code `0` and printed `ALL CHECKS PASSED`.
