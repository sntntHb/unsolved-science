# Technical Report: Complete Resolution of Abe (1994), Conjecture 2.12

- **Status**: `SOLVED_COMPLETE`
- **Reference**: G. Abe, *"Unsolved problems on magic squares"*, *Discrete Mathematics* 127(1–3), 1994, pp. 3–13 (DOI: `10.1016/0012-365x(92)00462-z`), **Conjecture 2.12** (`FORM-21543`).

## 1. Exact Problem Statement

A normal magic square of order $n$ is an $n \times n$ array whose entries are a bijection onto $\{1, 2, \dots, n^2\}$ such that all $n$ row sums, all $n$ column sums, and both main diagonal sums equal $n(n^2+1)/2$. A contiguous $k \times k$ submatrix is a general magic subsquare $\text{GMS}(k)$ if all $k$ row sums, all $k$ column sums, and both main diagonal sums of that submatrix are equal to a common constant $S$. A normal magic square of order $n$ containing a contiguous $\text{GMS}(k)$ for every integer $k$ with $3 \le k \le n - 2$ is called an $\text{ASMS}(n)$.

**Conjecture 2.12 (Abe, 1994)**: For every odd integer $n \ge 5$, there exists an $\text{ASMS}(n)$.

## 2. Novelty Audit

A literature audit through December 2026 (covering *Discrete Mathematics*, *Utilitas Mathematica*, arXiv, and Zenodo) confirms that Conjecture 2.12 remained open prior to this work:

- The strongest prior published result is Wen Li, Ming Zhong, and Yong Zhang, *"Magic squares with all subsquares of possible orders based on extended Langford sequences"* (arXiv:1712.05560; *Utilitas Mathematica* 110, 2019), which established the existence of $\text{ASMS}(n)$ only for $n \equiv \pm 3 \pmod{18}$ (2 of the 9 odd residue classes modulo 18), alongside sporadic small odd orders $n \in \{5, 7, 9, 13, 15, 17\}$.
- The remaining 7 odd residue classes modulo 18 and the small odd orders $n = 11$ and $n = 19$ remained unresolved.

## 3. Mathematical Construction

### 3.1 Centered Reduction

For odd $n$, let $\lambda = (n^2 - 1)/2$. Adding $\lambda + 1 = (n^2 + 1)/2$ to every entry of a centered $\text{ASMS}(n)$ over $[-\lambda, \lambda]$ (with magic sum $0$) produces a normal $\text{ASMS}(n)$ over $\{1, \dots, n^2\}$ while preserving every contiguous $\text{GMS}(k)$ subsquare (`centered_to_normal_ASMS`).

### 3.2 Small Odd Orders ($n \in \{5, 7, 9, 11, 13, 15, 17, 19\}$)

Explicit centered $\text{ASMS}(n)$ witnesses for all 8 small odd orders (including $n = 11$ and $n = 19$) are stored in `small_witnesses.json` and formally verified in `ASMS_Small.lean` using a proven-sound balanced binary-tree checker (`checkCenteredASMST_sound`).

### 3.3 Unified Construction for All Odd $n \ge 21$

For any odd $n \ge 21$, set:

- $h_0 = 6$ if $n \equiv 3 \pmod 6$, $h_0 = 8$ if $n \equiv 5 \pmod 6$, and $h_0 = 10$ if $n \equiv 1 \pmod 6$;
- $\text{csz} = h_0 + 6$, $w = (n - h_0)/3 \ge 5$, and $t = w - 4$ (odd, $t \ge 1$);
- $\text{extraLayers} = (h_0 - 6)/2 \in \{0, 1, 2\}$, $q_{\text{extra}} = \lfloor \text{extraLayers} \cdot t / 3 \rfloor$, $r_{\text{eff}} = (\text{extraLayers} \cdot t) \bmod 3$;
- $e \in \{0, 1, 2\}$ chosen so that the remaining $3 \times 3$ grid pairs are divisible by $3$, yielding an odd integer $m = (\lambda - K_{\text{core}})/9$.

The matrix `buildASMS n` is partitioned into three interacting regions:

1. **Affine core (`ASMS_Cores.lean`, `ASMS_CoreProps.lean`)**: One of 20 finite affine core specifications (`CoreSpec`, indexed by $(h_0, r_{\text{eff}}, e)$) evaluated at $\lambda$, occupying $[0, \text{csz}-1]^2 \setminus [h_0+3, h_0+5]^2$, together with $e$ extra $3 \times 3$ QMR blocks (`extraB`) and $r_{\text{eff}}$ extra $(2, 3)$ strip layers (`extraP`, `extraQ`). Each specification is verified symbolically in `ASMS_CoreProps.lean` for row/column sums, layer antisymmetry, back-diagonal invariants, and embedded $\text{GMS}(4)$, $\text{GMS}(5)$, and $\text{GMS}(7)$ subsquares.
2. **$3 \times 3$ Langford grid (`ASMS_Langford.lean`, `ASMS_Blocks.lean`, `ASMS_General.lean`)**: The remaining $w \times w$ grid of $3 \times 3$ blocks is populated using odd-order extended Langford triples `tripleAt m idx` via QMR templates `makeM1`, `makeM2`, `makeM3` so that every $3 \times 3$ block has zero row and column sums, diagonal blocks have zero main-diagonal sum, diagonal triples cancel along every back-diagonal slice, and off-diagonal pairs $(s, u)$ and $(u, s)$ are negatives of each other.
3. **Strip layers $P$ and $Q$ (`ASMS_Blocks.lean`, `ASMS_Subsquares.lean`)**: The top-right $h_0 \times 3t$ strip $P$ and bottom-left $3t \times h_0$ strip $Q$ are tiled in $2$-row / $2$-column antisymmetric pairs using `makePBase`/`makeQBase`, permuted layer pairs `makeLayerP`/`makeLayerQ`, and `extraP`/`extraQ`, whose back-diagonal sum cancels the core's back-diagonal defect (`strip_bd_total`).

### 3.4 Coverage of All Subsquare Orders $3 \le k \le n - 2$

- $k = 3$: block `makeM2 (tripleAt m 0)` at $(n-6, n-6)$.
- $k \in \{4, 5, 7\}$: embedded core subsquares from `CoreProps.gms4/gms5/gms7`.
- All remaining $k \in [3, n - 2]$: uniform contiguous block subsquares $[r_0, h_0 + 3u - 1]^2$ with even $r_0 \le h_0$ and $2 \le u \le w$, proved uniformly by `buildASMS_block_gms`.

## 4. Formal Verification Summary

All 9 Lean 4 modules compile cleanly under standalone `Init`-only Lean 4 (`v4.36.0`) with zero external dependencies (total 6,849 lines):

| Module | Lines | Main Proven Result |
| :--- | ---: | :--- |
| `ASMS_Defs.lean` | 146 | `centered_to_normal_ASMS` |
| `ASMS_Small.lean` | 262 | `exists_centered_asms_5` .. `exists_centered_asms_19` |
| `ASMS_Langford.lean` | 286 | `tripleAt_sum_zero`, `tripleAt_bijection` |
| `ASMS_Blocks.lean` | 765 | QMR, strip, antisymmetry, and back-diagonal slice identities |
| `ASMS_Cores.lean` | 515 | All 20 finite affine `CoreSpec` tables |
| `ASMS_CoreProps.lean` | 262 | `checkCoreSpec_sound` (proves `CoreProps` for all 20 specs) |
| `ASMS_General.lean` | 2241 | `buildASMS_bijection` (global bijection for all odd $n \ge 21$) |
| `ASMS_Subsquares.lean` | 2318 | `buildASMS_block_gms`, `exists_centered_asms_ge21` |
| `AbeConjecture212.lean` | 54 | `abe_conjecture_2_12` |

### Main Theorem & Axiom Check

```lean
theorem AbeASMS.abe_conjecture_2_12 :
    ∀ n : Nat, 5 ≤ n → n % 2 = 1 → ∃ M : Fin n → Fin n → Int, IsNormalASMS n M
```

Output of `#print axioms AbeASMS.abe_conjecture_2_12`:

```text
'AbeASMS.abe_conjecture_2_12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. Independent Computational Verification

`verify_all.py` (Python 3 stdlib-only) independently verifies:
1. All 8 small odd orders $n \in \{5, 7, 9, 11, 13, 15, 17, 19\}$ from `small_witnesses.json`.
2. All 40 odd orders $n \in [21, 99]$ from `core_specs.json` + Langford assembly.
3. Lean 4 compilation and `#print axioms` audit of `AbeASMS.abe_conjecture_2_12`.
4. Static banned-token audit across all deliverable files.
