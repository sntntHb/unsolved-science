# FORM-21836 (`arXiv:2008.11168`, Open Question 18): Complete Resolution of Nobrega and Pauly's `DiscPoint` Question

**Verdict:** `SOLVED_COMPLETE` (Open Question 18 / 10th `question` environment in `arXiv:2008.11168`)

---

## 1. Exclusion Check and 2020–December 2026 Novelty Audit

### 1.1 Exclusion Check (Prior Submissions and Earlier Local Work)

- **Repository PR check (`Okidoki9903/unsolved-science`, `--state all --search "FORM-21836"`):**
  - PR #1858 submitted a solution for **Open Question 6** ($`\mathrm{List}_{\{0,1\}^\mathbb{N}} \star \mathrm{List}_{\{0,1\}^\mathbb{N}} \equiv_{\mathrm{W}} \mathrm{UC}_{\mathbb{N}^\mathbb{N}}`$). **Excluded.**
  - PR #3513 is a catalog `spec_audit` bundle (no solution).
- **Earlier local partial-progress folder (`form-21836-weihrauch-complexity`):**
  - Recorded `PARTIAL_PROGRESS` only (no complete resolution of any open question); for Open Question 18 (Q10), it only formalized the non-uniform existence theorem `wadge_playerI_computable_discontinuity` and explicitly left the uniform Weihrauch degree open.

### 1.2 Literature Audit of `arXiv:2008.11168` Open Questions (2020–December 2026)

| Question in `arXiv:2008.11168` | Topic | Status (2020–Dec 2026) | Notes |
| :--- | :--- | :--- | :--- |
| Q1 (lines 93–95) | Theory / definability in Weihrauch lattice | Open (partial: Neumann-Pauly-Pradic 2024; Pradic 2024) | Active program |
| Q2 (lines 115–117) | Overt choice $`\mathrm{VC}_{\mathbf{X}}`$ for non-Fréchet-Urysohn coPolish spaces | Open | No post-2020 full classification |
| Q3 (lines 130–132) | $`\mathrm{C}_{\{0,1\}^\mathbb{N}}' \le_{\mathrm{W}} \mathrm{DS}`$ | **Solved (NO)** | Goh, Pauly & Valenti (`arXiv:2401.11807`, *JSL* 2025) |
| Q4 (lines 145–147) | $`\mathrm{NON} \times \mathrm{LLPO} \le_{\mathrm{W}} \mathrm{RT}^2_2`$ | Open | Implies Liu's theorem |
| Q5 (lines 164–166) | Square-root operator on Weihrauch degrees | **Solved (NO)** | Uftring (2023 / *Computability* 2025) |
| Q6 (lines 168–170) | $`\mathrm{List}_{\{0,1\}^\mathbb{N}} \star \mathrm{List}_{\{0,1\}^\mathbb{N}} \equiv_{\mathrm{W}} \mathrm{UC}_{\mathbb{N}^\mathbb{N}}`$ | **Excluded** | Submitted in PR #1858 |
| Q7 (lines 172–174) | Natural problem in $`\mathrm{AoUC}^\diamond`$ | Open | Existential / informal ("natural") |
| Q8 (lines 188–190) | Relationship between $`\mathrm{Det}_2`$ and $`\mathrm{PTT}_2`$ | Open | $`\mathrm{ATR}_0`$-level |
| Q9 (lines 196–198) | $`\Sigma^0_1\text{-}\mathrm{RT} \le_{\mathrm{W}} \mathrm{C}_{\mathbb{N}^\mathbb{N}}`$ | Open | Marcone & Valenti (*JSL* 2021) |
| **Q10 / Open Question 18 (lines 209–213)** | **Weihrauch degree of `DiscPoint` (Player I Wadge strategy to discontinuity point)** | **Genuinely Open -> RESOLVED HERE** | Posed in Nobrega & Pauly (*LMCS* 2019, Section 4.1) and Pauly (`arXiv:2008.11168`). Zero prior resolution found across arXiv, *JSL*, *APAL*, *LMCS*, *Computability*, and Zenodo through December 2026. |
| Q11 (lines 224–226) | Extended Weihrauch degrees vs. Weihrauch degrees | Open | Open-ended |
| Q12 (lines 228–230) | Extended Weihrauch degrees of false statements | Open | Open-ended |

---

## 2. Exact Statement of Open Question 18 (`DiscPoint`)

In **Hugo Nobrega & Arno Pauly** (*Game characterizations and lower cones in the Weihrauch degrees*, *LMCS* 15(3):11, 2019, Section 4.1; `arXiv:1511.03693`, lines 1436–1454) and **Arno Pauly** (*An update on Weihrauch complexity, and some open questions*, `arXiv:2008.11168`, Open Question 18, lines 209–213):

- In the $`(\mathrm{id}_{\mathbb{N}^\mathbb{N}}, \mathrm{id}_{\mathbb{N}^\mathbb{N}})`$-Wadge game for a function $`f : \mathbb{N}^\mathbb{N} \to \mathbb{N}^\mathbb{N}`$, in each round $`t = 0, 1, 2, \dots`$, Player I plays a natural number $`x(t) \in \mathbb{N}`$ and Player II responds by either playing a natural number or passing (represented by `Option Nat`: `none` = pass, `some d` = play $`d`$). Player II wins if she plays natural numbers infinitely often and the resulting sequence $`y \in \mathbb{N}^\mathbb{N}`$ equals $`f(x)`$. Otherwise Player I wins.
- A **discontinuity witness** of $`f`$ is a triple $`((x_n)_{n \in \mathbb{N}}, x, \rho)`$ where $`x, x_n \in \mathbb{N}^\mathbb{N}`$, $`\rho \in \mathbb{N}^{<\mathbb{N}}`$ is a finite prefix of $`f(x)`$, and for every $`n \in \mathbb{N}`$, $`x_n`$ agrees with $`x`$ on the first $`n`$ coordinates (so $`d(x_n, x) < 2^{-n}`$) while $`\rho`$ is not a prefix of $`f(x_n)`$.
- $`\mathrm{DiscPoint}`$ is the multi-valued map taking as input a Player I winning strategy $`\sigma`$ in the $`(\mathrm{id}_{\mathbb{N}^\mathbb{N}}, \mathrm{id}_{\mathbb{N}^\mathbb{N}})`$-Wadge game for some function $`f : \mathbb{N}^\mathbb{N} \to \mathbb{N}^\mathbb{N}`$, and outputting a discontinuity witness (or, in the weakened point-only variant, a point of discontinuity $`x \in \mathbb{N}^\mathbb{N}`$) of $`f`$.
- **Question:** Is $`\mathrm{DiscPoint}`$ computable? More generally, what is the Weihrauch degree of $`\mathrm{DiscPoint}`$?

---

## 3. Complete Mathematical Resolution

### 3.1 Construction of $`f_1, f_2`$ and the Shared Computable Winning Strategy $`\tau`$

For $`c \in \{1, 2\}`$ and $`z \in \mathbb{N}^\mathbb{N}`$, say $`z`$ satisfies $`\mathrm{MatchesPattern}(c, z, n, j)`$ if:
$$1 \le n,\quad (\forall i < n,\; z(i) = 0),\quad z(n) = c,\quad (\forall i < j,\; z(n + 1 + i) = 0),\quad z(n + 1 + j) = 1.$$
Define $`\mathrm{stepSeq}(a, b, k)(i) = a`$ if $`i < k`$ and $`b`$ otherwise. Now define two total functions $`f_1, f_2 : \mathbb{N}^\mathbb{N} \to \mathbb{N}^\mathbb{N}`$:

- $`f_1(z) = \mathrm{stepSeq}(0, 1, n + 1)`$ (i.e., $`0^{n+1} 1^\infty`$) if $`\exists n, j,\; \mathrm{MatchesPattern}(1, z, n, j)`$, and $`f_1(z) = 0^\infty`$ otherwise.
- $`f_2(z) = \mathrm{stepSeq}(1, 0, n + 1)`$ (i.e., $`1^{n+1} 0^\infty`$) if $`\exists n, j,\; \mathrm{MatchesPattern}(2, z, n, j)`$, and $`f_2(z) = 1^\infty`$ otherwise.

Define a single **computable** Player I strategy $`\tau : \mathrm{List}(\mathrm{Option}\ \mathbb{N}) \to \mathbb{N}`$ on Player II's move history $`h = [p_2(0), \dots, p_2(t-1)]`$ of length $`t`$:
1. If $`h`$ contains only `none` (Player II has only passed so far), return $`0`$.
2. Otherwise, let $`(t_0, k_0)`$ be the index and value of the **first** non-`none` move in $`h`$, and set $`n = t_0 + 1 \ge 1`$.
   - If $`t = n`$ (the round immediately after Player II's first non-pass move):
     - return $`1`$ if $`k_0 = 0`$,
     - return $`2`$ if $`k_0 = 1`$,
     - return $`0`$ if $`k_0 \ge 2`$.
   - If $`t > n`$, let $`\mathrm{vs}`$ be the list of non-`none` values in $`h`$:
     - if $`k_0 = 0`$ and $`\mathrm{vs}[n + 1]? = \mathrm{some}\ 0`$, return $`1`$;
     - if $`k_0 = 1`$ and $`\mathrm{vs}[n + 1]? = \mathrm{some}\ 1`$, return $`1`$;
     - otherwise return $`0`$.

### 3.2 Key Properties (All Formalized in Lean 4)

1. **Both $`f_1`$ and $`f_2`$ are Baire class 1 (finite-mind-change / eventually-stabilizing computable continuous limits):**
   For each $`s \in \mathbb{N}`$, the computable continuous approximation `approxF c a b z s` inspects only $`z(0), \dots, z(s - 1)`$, starts at $`a^\infty`$, and switches at most once to $`\mathrm{stepSeq}(a, b, n + 1)`$ as soon as a pattern witness lies below $`s`$. Hence `f1_baire1` and `f2_baire1` hold.

2. **Exact Discontinuity Sets and Disjointness:**
   - At $`x = 0^\infty`$, any $`z`$ agreeing with $`x`$ on $`< m`$ either does not match the pattern or has $`n \ge m`$, so $`f_1(z)`$ agrees with $`0^\infty`$ on $`< m`$; thus $`f_1`$ is continuous at $`0^\infty`$.
   - At any $`x \neq 0^\infty`$ with first nonzero entry $`x(n)`$: if $`n = 0`$ or $`x(n) \neq 1`$ or $`x`$ has a second nonzero entry after $`n`$, then $`f_1`$ is locally constant on a clopen neighborhood of $`x`$.
   - At $`x = 0^n 1 0^\infty`$ ($`n \ge 1`$), the sequence $`z_k = 0^n 1 0^k 1 0^\infty \to x`$ satisfies $`f_1(z_k)(n + 1) = 1 \neq 0 = f_1(x)(n + 1)`$, so $`f_1`$ is discontinuous at $`x`$.
   - Therefore $`\mathrm{Disc}(f_1) = \{0^n 1 0^\infty \mid n \ge 1\}`$ (`f1_discontinuous_iff`), and symmetrically $`\mathrm{Disc}(f_2) = \{0^n 2 0^\infty \mid n \ge 1\}`$ (`f2_discontinuous_iff`).
   - Clearly $`\mathrm{Disc}(f_1) \cap \mathrm{Disc}(f_2) = \emptyset`$ (`disc_f1_f2_disjoint`).

3. **$`\tau`$ Wins Both $`G_{\mathrm{cont}}(f_1)`$ and $`G_{\mathrm{cont}}(f_2)`$:**
   Suppose Player II plays $`p_2`$ with infinitely many non-pass moves at rounds $`r(0) < r(1) < \cdots`$ producing $`y \in \mathbb{N}^\mathbb{N}`$. Let $`t_0 = r(0)`$, $`k_0 = y(0)`$, and $`n = t_0 + 1 \ge 1`$. Since $`r`$ is strictly increasing, $`r(n + 1) \ge t_0 + n + 1 > n`$.
   - For all $`i < n`$, $`x(i) = 0`$.
   - If $`k_0 = 0`$: $`x(n) = 1`$, so $`x`$ cannot match $`f_2`$'s pattern, giving $`f_2(x)(0) = 1 \neq 0 = y(0)`$ (Player I wins for $`f_2`$). For $`f_1`$, $`x(t) = 0`$ for all $`n < t \le r(n + 1)`$. If $`y(n + 1) = 0`$, then $`x(r(n + 1) + 1) = 1`$, so $`x`$ matches $`f_1`$'s pattern with $`(n, r(n + 1) - n)`$ and $`f_1(x)(n + 1) = 1 \neq 0 = y(n + 1)`$. If $`y(n + 1) \neq 0`$, then $`x(t) = 0`$ for all $`t > n`$, so $`f_1(x) = 0^\infty`$ and $`f_1(x)(n + 1) = 0 \neq y(n + 1)`$. Thus Player I wins for $`f_1`$.
   - If $`k_0 = 1`$: by exact symmetry, $`f_1(x)(0) = 0 \neq 1 = y(0)`$ and $`f_2(x)(n + 1) \neq y(n + 1)`$.
   - If $`k_0 \ge 2`$: $`x = 0^\infty`$, so $`f_1(x)(0) = 0 \neq k_0`$ and $`f_2(x)(0) = 1 \neq k_0`$.
   Thus `tau_wins_f1` and `tau_wins_f2` both hold.

4. **Unrealizability in the Weihrauch Lattice:**
   - **No point-only realizer (`no_point_realizer`, `no_point_realizer_baire1`):** There is no function $`R : \mathrm{StrategyI} \to \mathbb{N}^\mathbb{N}`$ (computable, continuous, or arbitrary) such that $`\forall f, \sigma,\; \mathrm{WinningStrategyI}(f, \sigma) \to \mathrm{DiscontinuousAt}(f, R(\sigma))`$, even when $`f`$ is restricted to Baire-class-1 functions.
   - **No witness realizer (`no_witness_realizer`, `no_witness_realizer_baire1`):** A fortiori, Nobrega and Pauly's $`\mathrm{DiscPoint}`$ has no realizer at all.
   - **Exact Weihrauch degree:** In the Weihrauch lattice $`(\mathfrak{W}; 0, 1, \top)`$ (where $`\top`$ is the top degree representing unrealizable multi-valued functions, as explicitly included in `arXiv:2008.11168`, line 87), $`\mathrm{DiscPoint} \equiv_{\mathrm{W}} \top`$, and in particular $`\mathrm{DiscPoint}`$ is not computable.
   - **Sharp contrast with non-uniform computability (`exists_discontinuity_in_eventuallyPass`):** Every Player I winning strategy $`\sigma`$ for $`f`$ does yield a discontinuity point of $`f`$ computable relative to $`\sigma`$, specifically of the form $`\mathrm{playI}(\sigma, \mathrm{eventuallyPass}(w))`$ for some finite prefix $`w`$. The gap between the non-uniform theorem of Nobrega and Pauly and uniform extraction is therefore not merely non-computability, but complete unrealizability: the finite prefix $`w`$ inherently depends on $`f`$, not on $`\sigma`$ alone.

---

## 4. Lean 4 Formalization and Verification Summary

- **File:** `DiscPointUnrealizable.lean` (standalone pure Lean 4.36.0, `Init`-only, zero external imports, zero custom axioms, zero warnings/errors).
- **Verified Theorems and `#print axioms` Footprints:**

| Theorem | Description | Axioms |
| :--- | :--- | :--- |
| `DiscPointResolution.f1_discontinuous_iff` | Exact characterization $`\mathrm{Disc}(f_1) = \{0^n 1 0^\infty \mid n \ge 1\}`$ | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.f2_discontinuous_iff` | Exact characterization $`\mathrm{Disc}(f_2) = \{0^n 2 0^\infty \mid n \ge 1\}`$ | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.disc_f1_f2_disjoint` | $`\mathrm{Disc}(f_1) \cap \mathrm{Disc}(f_2) = \emptyset`$ | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.f1_baire1` | $`f_1`$ is Baire class 1 (eventually-stabilizing computable limit) | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.f2_baire1` | $`f_2`$ is Baire class 1 (eventually-stabilizing computable limit) | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.tau_wins_f1` | Computable strategy $`\tau`$ wins $`G_{\mathrm{cont}}(f_1)`$ | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.tau_wins_f2` | Computable strategy $`\tau`$ wins $`G_{\mathrm{cont}}(f_2)`$ | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.no_point_realizer` | No function extracts a discontinuity point from $`\sigma`$ alone | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.no_point_realizer_baire1` | Same impossibility restricted to Baire-class-1 functions | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.no_witness_realizer` | No function realizes Nobrega-Pauly's $`\mathrm{DiscPoint}`$ | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.no_witness_realizer_baire1` | Same impossibility restricted to Baire-class-1 functions | `[propext, Classical.choice, Quot.sound]` |
| `DiscPointResolution.exists_discontinuity_in_eventuallyPass` | Non-uniform contrast: every winning $`\sigma`$ has a discontinuity in `eventuallyPass` | `[propext, Classical.choice, Quot.sound]` |

- **Independent Python Verification (`verify_all.py`):**
  - Verifies source hygiene across all deliverable files, `lean-toolchain`, `Init`-only status, and zero disallowed declarations.
  - Compiles `DiscPointUnrealizable.lean` with Lean 4.36.0 and validates all 12 `#print axioms` footprints.
  - Simulates 720 adversarial Player II plays against $`\tau`$ for both $`f_1`$ and $`f_2`$, and 120 Baire-class-1 stabilization / 1-mind-change tests for `approxF`.
