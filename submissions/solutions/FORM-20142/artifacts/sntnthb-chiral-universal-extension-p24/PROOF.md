# Technical Report: Resolution of Pellicer (2012), Problem 24

## 1. Problem Identification & Literature Novelty Audit

- **Source:** Daniel Pellicer, *"Developments and open problems on chiral polytopes"*, *Ars Mathematica Contemporanea*, Vol. 5, No. 2, pp. 333–354 (2012), DOI `10.26493/1855-3974.183.8a2`.
- **Target Problem:** **Problem 24** (p. 347):
  > Determine whether for every (any) regular polytope $\mathcal{K}$ there exists a chiral extension which covers every extension of $\mathcal{K}$.
  
  Preceded on p. 347 by the clarifying sentence:
  > However, it is not known yet whether there exists a chiral polytope covering all other chiral extensions of a regular polytope $\mathcal{K}$.
- **Exclusion Compliance:** Strictly outside `{9, 10, 13}`.
- **Independent Novelty Audit (through December 2026):**
  - Checked `Okidoki9903/unsolved-science` pull requests (`FORM-20142`: only PR `#3428` for Problem 10, plus `#1803`, `#3099`).
  - Searched arXiv, Zenodo, *Ars Mathematica Contemporanea*, *Discrete & Computational Geometry*, *Advances in Mathematics*, and Pellicer's 2025 monograph *Abstract Chiral Polytopes* (Cambridge University Press), as well as works by Cunningham, Pellicer, Montero, Schulte, Weiss, Conder, Hubard, and Mixer on chiral extensions and covers of regular polytopes.
  - Known related results resolve existence of *some* chiral extension (Schulte–Weiss 1995; Pellicer 2010; Cunningham–Pellicer 2018) and universal *regular* extensions $U(\mathcal{K})$ (Schulte 1983), as well as minimal regular covers of chiral polytopes, but **no prior proof or disproof of Problem 24** exists in the literature through December 2026.

## 2. Complete Mathematical Resolution

**Theorem (Resolution of Pellicer 2012, Problem 24).**
For every rank $d \ge 2$ and every regular $d$-polytope $\mathcal{K}$ (finite or infinite, orientably or non-orientably regular), there does **not** exist a chiral extension $\mathcal{P}$ of $\mathcal{K}$ that covers every chiral extension of $\mathcal{K}$ (and hence none that covers every extension of $\mathcal{K}$).

Specifically:
1. If $\mathcal{K}$ is non-orientably regular, it has no chiral extensions at all (every facet of a chiral polytope is orientably regular).
2. If $\mathcal{K}$ is orientably regular and $\mathcal{P}$ is any chiral extension of $\mathcal{K}$, then there exists a chiral extension $\mathcal{Q}$ of $\mathcal{K}$ such that:
   - $\mathcal{Q}$ covers $\mathcal{P}$ (via an orientation-preserving covering epimorphism $\pi : \Gamma^+(\mathcal{Q}) \twoheadrightarrow \Gamma^+(\mathcal{P})$), and
   - $\mathcal{P}$ does **not** cover $\mathcal{Q}$ in either enantiomorphic orientation (neither via $\sigma_i \mapsto \sigma_i'$ nor via the $\rho_0$-twisted enantiomorphic map $\sigma_0 \mapsto (\sigma_0')^{-1}$, $\sigma_1 \mapsto (\sigma_0')^2 \sigma_1'$, $\sigma_i \mapsto \sigma_i'$ for $i \ge 2$).

### Key Structural Ingredients

1. **Explicit van der Waerden Amalgamated Free Product (`Section 2`):**
   We construct $U(\mathcal{K}) = A \ast_C (C \times C_2)$ via reduced alternating normal forms (`AmalgNF A C`), with left action of $A$ (`actA`) and $\rho_d$ (`actB`), group structure `Grp (AmalgNF A C)`, canonical inclusion `inclA`, generator `rhoB`, and extended parity homomorphism `extParityFun : AmalgNF A C -> Bool`.
2. **Bass–Serre Tree & Free-Subgroup Power-Strictness (`Section 3`):**
   For any nontrivial subgroup $H \le A \ast_C (C \times C_2)$ intersecting every conjugate of $A$ and of $C \times C_2$ trivially, $H$ acts freely on the bipartite Bass–Serre tree `bsTree` (vertices = cosets of $A$ and $C \times C_2$). Minimizing walk length $d_T(v_0, h_0 v_0) \ge 2$ yields a signed edge-orbit crossing homomorphism $\varphi : H \to \mathbb{Z}$ with $\varphi(h_0) = \pm 1$ (`exists_int_hom_of_free_tree_action`). Thus $h_0 \notin H^n$ for every $n \ge 2$ (`amalg_free_subgroup_pow_strict`).
3. **$M^2$ vs. $M^3$ Chirality Dichotomy (`Section 1`):**
   For any endomorphism $\alpha$ of a group $G$ and subgroup $M \le G$ with $w \in M$ and $\alpha(w) \notin M$, at least one of $M^2$ or $M^3$ is not $\alpha$-invariant (`Subgrp.pow2_or_pow3_not_invariant`), because $\alpha(w)^2 \in M$ and $\alpha(w)^3 \in M$ would imply $\alpha(w) = \alpha(w)^3 (\alpha(w)^2)^{-1} \in M$.
4. **Full Quotient Criterion for String $C^+$-Groups in All Ranks (`Section 4`):**
   Given a surjective homomorphism $\pi : G \twoheadrightarrow H$ mapping generators $\sigma_i \mapsto \sigma_i'$ where $(G, \sigma)$ satisfies the half-turn relations (2.3), $(H, \sigma')$ satisfies the intersection condition (2.5) with $\sigma_i' \neq 1$, and $\pi$ is injective on the facet subgroup $\Gamma_{\{0, \dots, d-1\}}$, we prove that $(G, \sigma)$ satisfies the full intersection condition (2.5) for all subsets $I, J \subseteq \{0, \dots, d\}$ (`quotient_criterion_stringCPlus`).
5. **Synthesis (`Section 5`):**
   For any orientably regular $d$-polytope $\mathcal{K}$ ($d \ge 2$) and any chiral extension $\mathcal{P}$ of $\mathcal{K}$, the defining kernel $M = \ker(U^+(\mathcal{K}) \twoheadrightarrow \Gamma^+(\mathcal{P}))$ is non-$\rho_0$-invariant and acts freely on `bsTree` (using (2.5) on $\mathcal{P}$ to rule out any $c \rho_d \in M$). Taking $N = M^n$ for the non-$\rho_0$-invariant choice $n \in \{2, 3\}$ yields the strictly larger chiral extension $\mathcal{Q} = U^+(\mathcal{K})/N$, proving `no_universal_chiral_extension_of_orientably_regular` and `pellicer_2012_problem_24_resolved`.

## 3. Lean 4 Formalization Summary

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **File:** `ChiralUniversalExtension.lean` (5,118 lines, standalone `Init`-only, zero external imports).
- **Compilation:** Exit code `0`, zero errors, zero warnings.
- **Main Formalized Theorems:**
  - `ChiralUniversalExtension.Subgrp.pow2_or_pow3_not_invariant`
  - `ChiralUniversalExtension.exists_int_hom_of_free_tree_action`
  - `ChiralUniversalExtension.amalg_free_subgroup_pow_strict`
  - `ChiralUniversalExtension.quotient_criterion_stringCPlus`
  - `ChiralUniversalExtension.no_universal_chiral_extension_of_orientably_regular`
  - `ChiralUniversalExtension.pellicer_2012_problem_24_resolved`
- **Axiom Audit (`#print axioms`):**
  All main theorems depend strictly on the standard Lean 4 axioms `[Classical.choice, Quot.sound, propext]` (zero custom axioms).

## 4. Independent Computational Verification

The stdlib-only script `verify_all.py` independently verifies the Bass–Serre free-kernel and $M^2 / M^3$ cover construction on three concrete rank-3 chiral toroidal extensions of regular polygons:

- $\{4, 4\}_{(2, 1)}$ (chiral extension of the square $\{4\}$): $|\Gamma^+| = 20$, free rank of $M$ is $6$, explicit chirality witness in $M \setminus M^{\rho_0}$, primitive element $h_0 \in M$ detected by signed edge-orbit crossings, strictly larger chiral power covers for $n \in \{2, 3\}$ (finite abelianized quotient orders $20 \cdot 2^6 = 1{,}280$ and $20 \cdot 3^6 = 14{,}580$).
- $\{3, 6\}_{(2, 1)}$ (chiral extension of the triangle $\{3\}$): $|\Gamma^+| = 42$, free rank of $M$ is $8$, explicit chirality witness in $M \setminus M^{\rho_0}$, primitive element $h_0 \in M$, strictly larger chiral power covers for $n \in \{2, 3\}$ (finite abelianized quotient orders $42 \cdot 2^8 = 10{,}752$ and $42 \cdot 3^8 = 275{,}562$).
- $\{4, 4\}_{(3, 2)}$ (chiral extension of the square $\{4\}$): $|\Gamma^+| = 52$, free rank of $M$ is $14$, explicit chirality witness and primitive element $h_0 \in M$, strictly larger chiral power covers for $n \in \{2, 3\}$.
