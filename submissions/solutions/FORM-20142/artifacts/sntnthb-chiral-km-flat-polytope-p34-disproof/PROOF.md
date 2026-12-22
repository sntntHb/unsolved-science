# Technical Report: Negative Resolution of Pellicer (2012), Open Problem 34

- **Status:** `SOLVED_COMPLETE`
- **Source Paper:** Daniel Pellicer (2012), *"Developments and open problems on chiral polytopes"*, Ars Mathematica Contemporanea **5**(2), 333–354 (DOI: `10.26493/1855-3974.183.8a2`).
- **Resolved Problem:** **Open Problem 34** (Section 7, p. 349).
- **Exclusion List Check:** Outside `{3, 6, 9, 10, 13, 21, 22, 24, 25, 26, 27, 28, 29}`.

---

## 1. Exact Problem Statement (Pellicer 2012, p. 348–349)

> A polytope $`\mathcal{K}`$ is said to be *(combinatorially) flat* whenever every facet contains every vertex. ... More generally, a polytope is said to be *$`(k, m)`$-flat* whenever every $`m`$-face contains every $`k`$-face (see [37, Section 4E]). A $`(k, m)`$-flat polytope is also a $`(l, n)`$-flat polytope for every $`0 \le l \le k < m \le n \le d - 1`$.
>
> **Problem 34** Does there exist a [chiral] $`(k, m)`$-flat $`d`$-polytope for each triple $`(k, m, d)`$ with $`0 < k + 1 < m \le d - 1`$?

---

## 2. Novelty Audit (2012–December 2026)

A systematic literature search across `arxiv.org`, `zenodo.org`, and published abstract-polytope literature (2012–December 2026) confirmed:

1. **Gabe Cunningham (2017)**, *"Non-flat regular polytopes and restrictions on chiral polytopes"*, *Electronic Journal of Combinatorics* **24**(3), #P3.59 (`arXiv:1706.00940`), proved (Theorem 3.1) that *no chiral polytope has flat finite regular facets and finite regular vertex-figures*, using a vertex-counting argument on the mixed regular cover (which requires finiteness). Cunningham applied this to lower bounds on flag numbers $`m_d^{\mathrm{ch}}`$ for $`d \ge 8`$, and did not resolve Problem 34 or remove the finiteness hypothesis.
2. **Gabe Cunningham (2021)**, *"Flat extensions of abstract polytopes"*, *The Art of Discrete and Applied Mathematics* (`arXiv:2001.07677`), studied $`(n-2, n)`$-flat extensions of general abstract polytopes via facet-graph colorings, without resolving Problem 34 for chiral polytopes.
3. No paper or preprint through December 2026 on `arxiv.org`, `zenodo.org`, or in the literature resolves Pellicer (2012) Open Problem 34 or proves the non-existence of chiral $`(1, 3)`$-flat $`6`$-polytopes (finite or infinite).

---

## 3. Complete Mathematical Resolution

**Theorem 1 (`no_chiral_1_3_flat_6_polytope`).** *There is no chiral $`(1, 3)`$-flat abstract $`6`$-polytope (finite or infinite).*

**Corollary (`pellicer_2012_problem_34_disproved`).** *The answer to Pellicer (2012) Open Problem 34 is **NO**, witnessed by $`(k, m, d) = (1, 3, 6)`$, which satisfies $`0 < 1 + 1 < 3 \le 6 - 1`$.*

### Proof Structure

1. **Literal Poset-to-Group Foundation (zero black boxes):**
   From the poset definition of `AbstractPolytope d`, `Aut P`, and `IsChiral P` (two orbits on flags with adjacent flags in different orbits), we construct the unique half-turns $`\tau_{i, j} \in \mathrm{Aut}(P)`$ mapping $`\Phi_0 \mapsto (\Phi_0^i)^j`$ and prove directly from the diamond condition and strong flag-connectedness:
   - $`\tau_{a, b} \tau_{b, c} = \tau_{a, c}`$ and $`\tau_{a, b}^2 = 1`$ for $`|a - b| \ge 2`$ (Relations (2.4));
   - Exact characterization of interval subgroups $`\langle \sigma_{a+1}, \dots, \sigma_b \rangle`$ as pointwise stabilizers of all base faces outside $`[a, b]`$, making the intersection condition $`F \cap V = M`$ immediate;
   - Flatness factorization (`flat_factor_interval`): if $`P`$ is $`(a, b)`$-flat with $`a + 2 \le b < 6`$, then $`\langle \sigma_{a+1}, \dots, \sigma_b \rangle = \langle \sigma_{a+1}, \dots, \sigma_{b-1} \rangle \cdot \langle \sigma_{a+2}, \dots, \sigma_b \rangle`$.

2. **Purely Algebraic No-Flat-Regular-Facets Theorem (`extend_hom_via_tau`, no finiteness needed):**
   Given $`F = S \cdot M`$, $`F \cap V = M`$, and reflection homomorphisms $`\psi_F`$ on $`F`$ and $`\psi_V`$ on $`V`$ agreeing on $`M`$, the half-turn $`\tau = \sigma_{\text{prev}} \sigma_{\text{last}}`$ conjugates $`S`$ into $`F`$ while intertwining $`\psi_F`$ and $`\psi_V`$. This yields $`G = F \cdot V`$ and a well-defined homomorphism $`\psi(f \cdot v) = \psi_F(f) \cdot \psi_V(v)`$ extending both $`\psi_F`$ and $`\psi_V`$.

3. **Four-Step Regularity Cascade for $`(1, 3)`$-Flat $`6`$-Polytopes:**
   - Base regularity of $`\langle \sigma_1, \sigma_2, \sigma_3 \rangle`$ (hence $`\langle \sigma_2, \sigma_3 \rangle`$) via conjugation by $`\sigma_1^{-1} \tau_{1, 5}`$ and $`\sigma_2^{-1} \sigma_1^{-1} \tau_{1, 5}`$.
   - Base regularity of $`\langle \sigma_3, \sigma_4, \sigma_5 \rangle`$ (hence $`\langle \sigma_3, \sigma_4 \rangle`$) via conjugation by $`\tau_{1, 2}`$.
   - Step 1 ($`d = 4`$): `extend_hom_via_tau` on $`\langle \sigma_2, \sigma_3, \sigma_4 \rangle`$ using $`(1, 3)`$-flatness.
   - Step 2 ($`d = 5`$): `extend_hom_via_tau` on $`\langle \sigma_1, \sigma_2, \sigma_3, \sigma_4 \rangle`$ using $`(0, 3)`$-flatness.
   - Step 3 ($`d = 5`$): `extend_hom_via_tau` on $`\langle \sigma_2, \sigma_3, \sigma_4, \sigma_5 \rangle`$ using $`(1, 4)`$-flatness.
   - Step 4 ($`d = 6`$): `extend_hom_via_tau` on $`\mathrm{Aut}(P) = \langle \sigma_1, \sigma_2, \sigma_3, \sigma_4, \sigma_5 \rangle`$ using $`(0, 4)`$-flatness.

4. **Explicit Abstract Reflection $`\rho_0 \in \mathrm{Aut}(P)`$:**
   Setting $`\eta(g) = \sigma_1 \psi(g) \sigma_1^{-1}`$ gives an involutive automorphism of $`\mathrm{Aut}(P)`$ satisfying Pellicer's equation (2.6). We verify that $`\eta`$ maps every base-face stabilizer $`\mathrm{Stab}(F_j)`$ to $`\mathrm{Stab}((\Phi_0^0)_j)`$, yielding an order-preserving involution $`\rho_0 \in \mathrm{Aut}(P)`$ with $`\rho_0(\Phi_0) = \Phi_0^0`$, contradicting `IsChiral P`.

---

## 4. Verification Summary

- **Lean 4 Toolchain:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports).
- **Lean Compilation:** `lean.exe attacks/form-20142-chiral-polytopes-part7/PellicerProblem34.lean` exited with code `0`, zero warnings, zero errors.
- **Axioms:**
  ```
  'PellicerProblem34.no_chiral_1_3_flat_6_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
  'PellicerProblem34.pellicer_2012_problem_34_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Python Verification:** `python attacks/form-20142-chiral-polytopes-part7/verify_all.py` printed `ALL CHECKS PASSED` (exact rational Tits Coxeter representation + finite flat regular 4-polytope test).
