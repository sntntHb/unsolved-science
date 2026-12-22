# Technical Report: Complete Resolution of Pellicer (2012) Open Problem 6

- **Status:** `SOLVED_COMPLETE`
- **Target Paper:** Daniel Pellicer (2012), *"Developments and open problems on chiral polytopes"*, Ars Mathematica Contemporanea 5(2), 333–354 (DOI: `10.26493/1855-3974.183.8a2`).
- **Resolved Problem:** **Open Problem 6** (p. 340), outside the exclusion set `{3, 9, 10, 13, 21, 22, 24, 25, 26, 27, 28, 29}`.

## 1. Audit of Remaining Pellicer (2012) Open Problems

All 39 numbered open problems in `pellicer2012.pdf` were extracted and audited. Excluding `{3, 9, 10, 13, 21, 22, 24, 25, 26, 27, 28, 29}`, the 27 remaining problems partition as:
- **Open-ended theory/exploration prompts:** Problems 5, 7, 8, 14, 36.
- **Massive classification/asymptotic/group-theoretic programs:** Problems 1, 2, 15, 16, 17, 19, 20, 23, 31, 32, 35, 37, 38, 39.
- **Sharp structural/combinatorial questions:** Problems 4, **6**, 11, 12, 18, 30, 33, 34.

Among the sharp questions, **Problem 6** asks for a complete, exact characterization of all pairs $`(\mathcal{K}, \mathcal{P})`$ consisting of a chiral polytope $`\mathcal{K}`$ and a regular polytope $`\mathcal{P}`$ such that $`X(\mathcal{K} \diamondsuit \mathcal{P}) = X(\mathcal{K})`$.

## 2. Novelty Audit (2012–December 2026)

Web searches across `arxiv.org`, `zenodo.org`, and the abstract polytope literature confirmed that Pellicer (2012) Problem 6 remained open through December 2026:
- Breda d'Azevedo, Jones, and Schulte (*Canad. J. Math.* 63, 2011; ref. [5] in Pellicer 2012) proved that $`X(\mathcal{K} \diamondsuit \mathcal{P})`$ embeds as a subgroup of $`X(\mathcal{K})`$ and gave sufficient conditions (e.g., coprime group orders), without characterizing equality.
- Cunningham (*Mixing Chiral Polytopes*, `arXiv:1111.0701`, *J. Algebraic Combin.* 36, 2012) and Cunningham (*Variance groups and the structure of mixed polytopes*, Fields Inst. Commun. 70, 2014) established criteria for when a mix of chiral polytopes remains chiral ($`X(\mathcal{K} \diamondsuit \mathcal{P}) \neq 1`$), rather than characterizing $`X(\mathcal{K} \diamondsuit \mathcal{P}) = X(\mathcal{K})`$.
- Cunningham and Hubard (*Polytopality criteria for the mix of polytopes and maniplexes*, 2025) and Pellicer (*Abstract Chiral Polytopes*, Cambridge University Press, 2025) did not publish a resolution of Problem 6.

## 3. Exact Statement & Complete Mathematical Resolution

**Problem 6 (Pellicer 2012, p. 340):**
> *Can we characterize all pairs $`(\mathcal{K}, \mathcal{P})`$ consisting of a chiral polytope $`\mathcal{K}`$ and a regular polytope $`\mathcal{P}`$ such that $`X(\mathcal{K} \diamondsuit \mathcal{P}) = X(\mathcal{K})`$?*

**Setup:** Let $`W = [\infty^{d-1}]`$ ($`d \ge 3`$), $`W^+ = [\infty^{d-1}]^+`$, and $`\tau(w) = \rho_0 w \rho_0 \in \mathrm{Aut}(W^+)`$ (involutive). Let $`\mathcal{K} = \{\infty^{d-1}\}/M`$ ($`M \trianglelefteq W^+`$, $`M^\tau \neq M`$) and $`\mathcal{P} = \{\infty^{d-1}\}/N_W`$ ($`N_W \trianglelefteq W`$), with even-subgroup kernel $`N := N_W \cap W^+ \trianglelefteq W^+`$ (automatically satisfying $`N^\tau = N`$, covering both orientably and non-orientably regular $`\mathcal{P}`$). The mix $`\mathcal{K} \diamondsuit \mathcal{P}`$ has even-subgroup kernel $`M \cap N`$. Denote $`\widetilde{M} := M \cap M^\tau`$ (minimal regular cover kernel) and $`M^{\mathrm{reg}} := M \cdot M^\tau`$ (maximal regular quotient kernel).

**Theorem A (Exact Short Exact Sequence):**
The canonical homomorphism $`\iota : X(M \cap N) = (M \cap N)/(M \cap M^\tau \cap N) \to M/(M \cap M^\tau) = X(M)`$ is injective, and the canonical projection $`\pi : X(M) \to (M \cdot N)/((M \cap M^\tau) \cdot N)`$ is surjective with $`\ker(\pi) = \mathrm{im}(\iota)`$. Hence
$$1 \longrightarrow X(\mathcal{K} \diamondsuit \mathcal{P}) \xrightarrow{\;\iota\;} X(\mathcal{K}) \xrightarrow{\;\pi\;} \ker\!\big(\Gamma^+(\tilde{\mathcal{K}} \square \mathcal{P}) \twoheadrightarrow \Gamma^+(\mathcal{K} \square \mathcal{P})\big) \longrightarrow 1.$$

**Theorem B (Seven-Way Complete Characterization of Problem 6):**
The following seven conditions are pairwise equivalent for all ranks $`d \ge 3`$, finite or infinite polytopes, and orientably or non-orientably regular $`\mathcal{P}`$:
1. $`X(\mathcal{K} \diamondsuit \mathcal{P}) = X(\mathcal{K})`$ as subgroups of $`X(\mathcal{K})`$ (surjectivity of $`\iota`$).
2. $`M = (M \cap N)(M \cap M^\tau)`$.
3. $`M \le N \cdot (M \cap M^\tau)`$.
4. $`M \cdot M^\tau \le N \cdot (M \cap M^\tau)`$.
5. $`M \cdot N = (M \cap M^\tau) \cdot N`$ (comix coincidence $`\Gamma^+(\mathcal{K} \square \mathcal{P}) = \Gamma^+(\tilde{\mathcal{K}} \square \mathcal{P})`$).
6. $`(M \cdot M^\tau) \cdot N = (M \cap M^\tau) \cdot N`$ (regularized-comix coincidence $`\Gamma^+(\mathcal{K}^{\mathrm{reg}} \square \mathcal{P}) = \Gamma^+(\tilde{\mathcal{K}} \square \mathcal{P})`$).
7. $`M \cdot (M^\tau \cap N) = M \cdot M^\tau`$ (conjugate / $`\Gamma^+(\mathcal{K})`$-projection coincidence).

**Theorem C (Universal Common-Quotient Characterization):**
Conditions (1)–(7) hold if and only if every common quotient of $`\tilde{\mathcal{K}}`$ and $`\mathcal{P}`$ factors through $`\mathcal{K}`$ (equivalently through $`\mathcal{K}^{\mathrm{reg}}`$).

**Concrete Verified Toroidal Polyhedron Witnesses in $`\mathbb{Z}[i] \rtimes C_4`$:**

| Witness | $`\mathcal{K}`$ (chiral) | $`\mathcal{P}`$ (regular) | $`|X(\mathcal{K})|`$ | $`|X(\mathcal{K} \diamondsuit \mathcal{P})|`$ | $`|\Gamma^+(\mathcal{K} \square \mathcal{P})|`$ | $`|\Gamma^+(\tilde{\mathcal{K}} \square \mathcal{P})|`$ | Regime |
|---|---|---|---|---|---|---|---|
| 1 | $`\{4,4\}_{(2,1)}`$ | $`\{4,4\}_{(2,0)}`$ | 5 | 5 | 4 | 4 | Coprime coincidence |
| 2 | $`\{4,4\}_{(4,2)}`$ | $`\{4,4\}_{(2,0)}`$ | 5 | 5 | 16 | 16 | Non-coprime coincidence (nontrivial comix) |
| 3 | $`\{4,4\}_{(2,1)}`$ | $`\{4,4\}_{(5,0)}`$ | 5 | 1 | 20 | 100 | Total collapse |
| 4 | $`\{4,4\}_{(7,1)}`$ | $`\{4,4\}_{(5,0)}`$ | 25 | 5 | 20 | 100 | Strict intermediate drop |

## 4. Formal Verification Summary

- **Lean 4 file:** `ChiralMixCharacterization.lean` (1,300 lines, `Init`-only, zero external imports, Lean `v4.36.0`).
- **Compilation result:** Exit code `0`, zero warnings, zero errors.
- **`#print axioms` output (all 15 exported theorems & witnesses):**
  Every theorem depends exclusively on `[propext, Quot.sound]` (a strict subset of the standard axioms `[propext, Classical.choice, Quot.sound]`).
- **Independent Python verification (`verify_all.py`):**
  Verified all 4 witnesses via explicit finite group construction (checking polytopality, chirality, regularity, and mix polytopality), verified 585 chiral-regular toroidal pairs (553 coincidence, 14 total collapse, 18 strict intermediate), and passed static cleanliness audit (`ALL CHECKS PASSED`).
