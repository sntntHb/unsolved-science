# Natural bases of non-perfect evolution algebras (FORM-20857)

A Lean 4 formalization plus an independent Python verifier addressing **Question 14** of
Kaygorodov, Martín González and Viruel, *Evolution algebras: a survey of results and a list
of open problems* (arXiv:2610.22248): describe the natural bases of non-perfect evolution
algebras, decide when there are finitely many, and find algebras with infinitely many natural
bases but a finite automorphism group.

## Results

For a non-degenerate evolution algebra `A` with natural basis `e_1, ..., e_n`:

1. **Block-orthogonal description (Theorem 1).** A basis is natural iff each vector is
   supported in one collinearity class of the squares `e_i^2`, and vectors in the same class
   are orthogonal for the explicit diagonal form `b_C(x, y) = Σ_{i∈C} w_i x_i y_i`.
2. **Finiteness dichotomy (Theorem 2).** Over every infinite field (any characteristic,
   including 2) the number of natural bases up to permutation and scaling is exactly 1 when
   the squares are pairwise non-collinear, and infinite otherwise.
3. **Rigid examples (Theorem 3).** Over every field: `A_2` (`e_1^2 = e_2^2 = e_1`) has
   `|Aut(A_2)| ≤ 2` (and `= 1` in characteristic 2); `A_n` (`n ≥ 3`) has trivial automorphism
   group. Both have infinitely many natural bases over every infinite field.
4. **Finite-field counts (Theorem 4).** For a nondegenerate diagonal form `a` of dimension `d`
   over `F_q`: `2 · d! · |OB(a)| = |O_self(a)|` for odd `q`, and `d! · |OB(a)| = |O_unit(a)|`
   for even `q`.

**Multi-block product formula** (Corollary in the paper): over a finite field,
`|NB(A)| = ∏_C |OB(b_C)|`. It has a written proof in the paper and is checked computationally
by `verify_all.py`. **It is not formalized in Lean.**

## Files

| File | Content |
|---|---|
| `EvolutionNaturalBases.lean` | Lean 4.36.0 formalization, zero imports; main theorem `EvolutionNaturalBases.main_question14_resolution` |
| `verify_all.py` | Pure-stdlib verifier (examples, automorphism groups, counting identities, closed forms of `|O(d,q)|`, product formula, token audit, Lean compile + axiom audit) |
| `paper/evolution_natural_bases.tex` | Paper |

## Verification

```
lean EvolutionNaturalBases.lean
# 'EvolutionNaturalBases.main_question14_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
python verify_all.py
# ALL VERIFICATION CHECKS PASSED
```

## Prior work

Boudi, Cabrera Casado and Siles Molina (arXiv:2006.14460, Publ. Mat. 2022) characterized natural
bases of evolution algebras through ideals and orthogonal families and introduced property
(2LI). The results here build on their work and give explicit coordinate-level descriptions,
the exact finiteness dichotomy, rigid examples, and finite-field counts.

The third sub-question of Question 14 (infinitely many natural bases with finite automorphism
group) was independently answered for characteristic-zero fields by a 2-dimensional example in
the open unsolved-science pull request
[#2287](https://github.com/Okidoki9903/unsolved-science/pull/2287) (Brean0, Nov 30 2026),
which explicitly leaves the first two sub-questions unaddressed. Theorem 3 here extends that
sub-question to every field and gives examples with trivial automorphism group; Theorems 1, 2
and 4 address the first two sub-questions.

## Citation

DOI: to be added after the Zenodo release.

## License

MIT, © 2026 Keito Takeyama.
