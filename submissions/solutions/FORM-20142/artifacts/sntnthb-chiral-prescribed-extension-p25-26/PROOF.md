# Technical Report: Negative Resolution of Open Problems 25 and 26 of Pellicer (2012)

## 1. Target Problem and Exact Statement

Source: Daniel Pellicer (2012), *"Developments and open problems on chiral polytopes"*, *Ars Mathematica Contemporanea* 5(2), 333–354 (DOI: `10.26493/1855-3974.183.8a2`), Section 7, p. 347.

- **Open Problem 25**: Does every chiral polytope $`\mathcal{K}`$ with regular facets have a chiral extension with prescribed last entry of the Schläfli symbol?
- **Open Problem 26**: Does every chiral finite polytope $`\mathcal{K}`$ with regular facets have a finite chiral extension with prescribed last entry of the Schläfli symbol?

By Pellicer (2012, Section 2, p. 334), all Schläfli entries satisfy $`p_i \ge 3`$. Both problems are resolved **completely in the negative** by a single finite chiral 3-polytope counterexample $`\mathcal{K} = \mathrm{C7.1}`$ and the prescribed last entry $`p_3 = 3`$.

## 2. Literature Novelty Audit (2012–December 2026)

Systematic web, arXiv, and Zenodo audit of all remaining open problems in Pellicer (2012) outside `{9, 10, 13, 21, 24}`:

- **Problem 3** (monodromy group not a string C-group): Resolved by Gabe Cunningham (*Chiral polytopes whose smallest regular cover is a polytope*, JCTA 204, 2024).
- **Problem 22** (noncompact surfaces): Resolved by Arredondo–Ramírez–Valdez (2015).
- **Problems 27–29** (chiral extensions of orientably regular polytopes): Negative degenerate examples noted in Cunningham (2017, *Non-flat regular polytopes and restrictions on chiral polytopes*, EJC 24(3) P3.59) and Montero–Toledo (2025, *Chiral extensions of regular toroids*, Combinatorica 45, arXiv:2405.09434).
- **Problems 25 & 26** (chiral extensions of chiral polytopes with regular facets and prescribed last Schläfli entry):
  - Cunningham & Pellicer (2014, *Chiral extensions of chiral polytopes*, Discrete Math. 330, 51–60) proved that every finite chiral polytope with regular facets has *some* finite chiral extension, without prescribing the last Schläfli entry.
  - Antonio Montero (2021, *On the Schläfli symbol of chiral extensions of polytopes*, Discrete Math. 344(11), arXiv:2003.02933) proved that the last Schläfli entry of a chiral extension can be made *arbitrarily large*, leaving open whether every prescribed last entry $`p_d \ge 3`$ is achievable.
  - No counterexample refuting Problems 25 and 26 (and in particular no non-existence proof for chiral extensions of `C7.1` with $`p_3 = 3`$) was found in arXiv, Zenodo, or published literature through December 2026.

## 3. Mathematical Proof

### 3.1. The Counterexample $`\mathcal{K} = \mathrm{C7.1}`$

Let $`M_{27} = \langle b, c \mid b^9 = c^3 = 1,\; c^{-1} b c = b^4 \rangle`$ (order $`27`$), realized on $`\mathbb{Z}_9 \times \mathbb{Z}_3`$ with multiplication
$$(x_1, y_1)(x_2, y_2) = (x_1 + x_2 \cdot 7^{y_1} \bmod 9,\; y_1 + y_2 \bmod 3).$$
Define the involutory automorphism $`T : M_{27} \to M_{27}`$ by $`T(x, y) = (\mathrm{tx}(x), (2x + y) \bmod 3)`$, where $`\mathrm{tx} = (0, 2, 1, 6, 8, 7, 3, 5, 4)`$ on $`\mathbb{Z}_9`$, and form the semidirect product $`\Gamma^+(\mathcal{K}) = M_{27} \rtimes_T C_2`$ of order $`54`$.

Set $`\sigma_1 = ((4, 1), 1)`$ and $`\sigma_2 = ((1, 0), 0)`$. Then:
1. $`\operatorname{ord}(\sigma_1) = 6`$, $`\operatorname{ord}(\sigma_2) = 9`$, and $`(\sigma_1 \sigma_2)^2 = 1`$.
2. $`\langle \sigma_1, \sigma_2 \rangle = M_{27} \rtimes_T C_2`$ (order $`54`$).
3. $`\langle \sigma_1 \rangle \cap \langle \sigma_2 \rangle = \{1\}`$ (intersection condition (2.5) for rank $`3`$).
4. $`\sigma_1^3 \sigma_2^2 \sigma_1 \sigma_2^{-1} = 1`$, whereas $`\sigma_1^{-3} \sigma_2^{-2} \sigma_1^{-1} \sigma_2 = ((6, 0), 0) \neq 1`$. Since composing any reflection automorphism $`\eta : (\sigma_1, \sigma_2) \mapsto (\sigma_1^{-1}, \sigma_1^2 \sigma_2)`$ with inner conjugation by $`\sigma_1^{-1}`$ yields an automorphism mapping $`(\sigma_1, \sigma_2) \mapsto (\sigma_1^{-1}, \sigma_2^{-1})`$, no such $`\eta`$ exists. Thus $`\mathcal{K}`$ is chiral.
5. $`\mathcal{K}`$ is finite ($`6`$ vertices, $`27`$ edges, $`9`$ hexagonal faces, genus $`7`$, flat) and has regular $`2`$-faces (hexagons).

### 3.2. Universal Algebraic Obstruction for $`p_3 = 3`$

Let $`G`$ be **any** group (finite or infinite) with elements $`a, b, c \in G`$ satisfying:
$$a^6 = 1, \quad c^3 = 1, \quad (ab)^2 = 1, \quad (bc)^2 = 1, \quad (abc)^2 = 1.$$
From $`(ab)^2 = (bc)^2 = (abc)^2 = 1`$ alone we obtain the universal rank-$`4`$ conjugation identity
$$a^{-1} c a = b^2 c.$$

**Case 1 (Form 1: $`a^3 b^2 a b^{-1} = 1`$).** Set $`x = a^2`$. Then:
1. $`x^3 = a^6 = 1`$, so $`x^2 = x^{-1}`$ and $`x^{-2} = x`$.
2. $`a^3 b^2 a b^{-1} = 1`$ and $`(ab)^2 = 1`$ give $`x b^{-1} = b^2 x`$, hence $`x b x^{-1} = b^{-2}`$.
3. Iterating $`x b x^{-1} = b^{-2}`$ three times yields $`b = b^{-8}`$, so $`b^9 = 1`$ and $`b^{-1} x = x b^{-4}`$.
4. Conjugating $`a^{-1} c a = b^2 c`$ by $`a`$ gives $`x^{-1} c x = (a^{-1} b a)^2 (a^{-1} c a) = (x b)(b^2 c) = x b^3 c`$, so $`x c x = b^3 c`$.
5. Substituting $`c = b^{-1} c^{-1} b^{-1}`$ into $`x c x = b^3 c`$ and pushing $`x`$ past $`b^{-1}`$ yields $`x c^{-1} x = b c b^4`$, whose inverse is $`x^{-1} c x^{-1} = b^{-4} c^{-1} b^{-1}`$.
6. Using $`x^3 = c^3 = 1`$:
   $$x^{-1} = x^2 = x c^3 x = (x c x)(x^{-1} c x^{-1})(x c x) = (b^3 c)(b^{-4} c^{-1} b^{-1})(b^3 c) \in \langle b, c \rangle.$$
   Taking inverses gives $`a^2 = x = c^{-1} b^{-2} c b^4 c^{-1} b^{-3} \in \langle b, c \rangle`$.

**Case 2 (Form 2: $`a^{-3} b^{-2} a^{-1} b = 1`$).** Set $`x = a^{-2}`$ and $`y = a^2 = x^{-1}`$. By the dual calculation:
1. $`x b^{-1} = b^2 x`$, $`b^9 = 1`$, $`b^{-1} x = x b^{-4}`$, $`b^{-1} y = y b^2`$, and $`y b^{-1} = b^{-4} y`$.
2. Conjugating $`a^{-1} c a = b^2 c`$ by $`a`$ yields $`y c y = b^{-3} c`$.
3. Substituting $`c = b^{-1} c^{-1} b^{-1}`$ yields $`y c^{-1} y = b c b^{-2}`$, hence $`y^{-1} c y^{-1} = b^2 c^{-1} b^{-1}`$.
4. Therefore $`y^{-1} = y c^3 y = (y c y)(y^{-1} c y^{-1})(y c y) = (b^{-3} c)(b^2 c^{-1} b^{-1})(b^{-3} c) \in \langle b, c \rangle`$, so $`a^2 = y = c^{-1} b^4 c b^{-2} c^{-1} b^3 \in \langle b, c \rangle`$.

In either enantiomorphic form, any chiral 4-polytope extending $`\mathrm{C7.1}`$ with $`p_3 = 3`$ has $`\sigma_1^2 \in \langle \sigma_1, \sigma_2 \rangle \cap \langle \sigma_2, \sigma_3 \rangle = \langle \sigma_2 \rangle`$ by the intersection condition (2.5), hence $`\sigma_1^2 \in \langle \sigma_1 \rangle \cap \langle \sigma_2 \rangle = \{1\}`$, contradicting $`\operatorname{ord}(\sigma_1) = 6`$.

## 4. Verification Summary

- **Lean 4 (`v4.36.0`, `Init`-only)**: `ChiralExtensionCounterexample.lean` (1144 lines) compiles with zero errors, zero warnings, zero proof placeholders, zero custom axioms.
- **`#print axioms pellicer_2012_problems_25_and_26_resolved`**:
  `[propext, Classical.choice, Quot.sound]`
- **Python (`verify_all.py`)**: Independently verifies all axioms of `C7.1`, Todd–Coxeter coset enumeration of both universal groups ($`|G_1| = |G_2| = 648`$, $`|\langle \sigma_1, \sigma_2 \rangle \cap \langle \sigma_2, \sigma_3 \rangle| = 27 > 9`$), exact word identities, and hygiene checks.
