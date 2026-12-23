# Technical Report: Indifferentiability Dichotomy for Mennink–Preneel Three-Permutation Compression Functions

## 1. Target Open Problem

- **Source paper:** Elena Andreeva, Bart Mennink, and Bart Preneel, *"Open Problems in Hash Function Security"*, *Designs, Codes and Cryptography* 77(2–3), pp. 611–631, 2015 (DOI `10.1007/s10623-015-0096-0`).
- **Location:** Section 5 (*"Compression Functions Based on Permutations"*), subsection *"Indifferentiability"* (p. 10).
- **Verbatim open problem:**
  > *"Yet, it would be interesting to determine which indifferentiability guarantees the compression functions of [89, 113, 117] offer: by composition such guarantees immediately carry over to full hash function designs."*
- **Disjointness from prior work:** Strictly disjoint from Section 3 BCM indifferentiability (resolved separately), Section 3 XOR-linear hash indifferentiability (Bellare & Ristenpart 2007), and Section 5 sum-capture conjecture (Steinberger 2014 / prior PR). Reference [117] (Shrimpton–Stam 2008) was later proven indifferentiable by Czajkowski (ePrint 2021/1267). Reference [89] (Mennink & Preneel, CRYPTO 2012, *"Hash Functions Based on Three Permutations: A Generic Security Analysis"*) remained unresolved with respect to indifferentiability.

## 2. The Four Collision-Secure Classes of Mennink–Preneel (CRYPTO 2012)

Mennink and Preneel (CRYPTO 2012) classified all $2^{14} = 16{,}384$ compression functions $F : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}^n$ built from three independent $n$-bit permutations $(\pi_1, \pi_2, \pi_3)$ and XOR operators, proving that exactly 216 schemes achieve optimal $2^{n/2}$ collision resistance, partitioned into four equivalence classes with canonical representatives:

| Class | Definition $F^{\pi_1,\pi_2,\pi_3}(x_1, x_2)$ | Collision | Preimage | Indifferentiability (This Work) |
|---|---|---|---|---|
| $F_1$ | $\pi_3(x_1 \oplus \pi_1(x_1) \oplus x_2) \oplus x_2 \oplus \pi_2(x_2)$ | $2^{n/2}$ | $2^{n/2}$ | **Differentiable in 6 queries**, $\mathbf{Adv} \ge 1 - \frac{q_S+2}{2^{n+1}}$ |
| $F_2$ | $x_1 \oplus \pi_1(x_1) \oplus \pi_2(x_2) \oplus \pi_3(x_1 \oplus \pi_1(x_1) \oplus x_2)$ | $2^{n/2}$ | $2^{2n/3}$ (unique optimal) | **Differentiable in 6 queries**, $\mathbf{Adv} \ge 1 - \frac{q_S+2}{2^{n+1}}$ |
| $F_3$ | $x_1 \oplus \pi_1(x_1) \oplus \pi_3(x_1 \oplus \pi_1(x_1) \oplus x_2 \oplus \pi_2(x_2))$ | $2^{n/2}$ | $2^{n/2}$ | Indifferentiable (Shrimpton–Stam; Czajkowski 2021) |
| $F_4$ | $x_1 \oplus \pi_1(x_1) \oplus x_2 \oplus \pi_3(x_1 \oplus \pi_1(x_1) \oplus x_2 \oplus \pi_2(x_2))$ | $2^{n/2}$ | $2^{n/2}$ | **Exact-equivalent to $F_3$** ($F_4(x_1,x_2) = F_3(x_1,x_2) \oplus x_2$) |

Strikingly, the **unique** equivalence class $F_2$ (48 schemes) achieving both optimal collision resistance ($2^{n/2}$) and optimal preimage resistance ($2^{2n/3}$) offers **zero** indifferentiability security.

## 3. Proof Summary

### 3.1. Universal 6-Query Distinguisher for $F_1$ and $F_2$

Fix any $n \ge 1$ and any two distinct $x_1, x_1' \in \{0,1\}^n$. The distinguisher $D^{\mathcal{O}, \Pi}$ operates as follows:
1. Query $y_1 \leftarrow \Pi_1(x_1)$ and $y_1' \leftarrow \Pi_1(x_1')$ (2 primitive queries; 0 queries to $\Pi_2, \Pi_3$).
2. Compute $\Delta := (x_1 \oplus y_1) \oplus (x_1' \oplus y_1')$ and set the guaranteed nonzero shift $\delta := 1^n$ (i.e. `1#n`) if $\Delta = 0^n$, else $\delta := \Delta$.
3. Sample $x_2 \xleftarrow{\$} \{0,1\}^n$ uniformly at random (fresh randomness, independent of $\Pi_1$'s execution).
4. Query $\mathcal{O}$ on the four pairwise distinct points $(x_1, x_2)$, $(x_1, x_2 \oplus \delta)$, $(x_1', x_2)$, $(x_1', x_2 \oplus \delta)$ (4 construction queries) and output `1` iff the XOR of the four outputs equals $0^n$.

- **Real World (`FStruct_four_point_xor`, `F1_four_point_xor`, `F2_four_point_xor`):**
  Both $F_1$ and $F_2$ belong to the structural family $F_{\mathrm{struct}}(x_1, x_2) = g_1(x_1) \oplus g_2(x_2) \oplus g_3(h_1(x_1) \oplus x_2)$ with $h_1(x_1) = x_1 \oplus \pi_1(x_1)$. On the four stencil points, the $g_1$ terms cancel pairwise, the $g_2$ terms cancel pairwise, and the $g_3$ arguments either coincide pairwise (if $\Delta = 0$) or swap pairwise (if $\Delta \neq 0$, since $h_1(x_1) \oplus (x_2 \oplus \Delta) = h_1(x_1') \oplus x_2$ and $h_1(x_1') \oplus (x_2 \oplus \Delta) = h_1(x_1) \oplus x_2$). Thus the 4-point XOR sum is identically $0^n$ for all permutations $(\pi_1, \pi_2, \pi_3)$ and all $x_2 \in \{0,1\}^n$: $\Pr[\text{Real} = 1] = 1$.
  Moreover, `equiv_bijective_input_four_point_xor` shows that Mennink–Preneel's equivalence reductions preserve this 6-query identity.

- **Ideal World (`ideal_world_exact_bound`, `ideal_world_clean_bound`, `indiff_advantage_lower_bound`):**
  Any deterministic adaptive simulator $S$ making at most $q_S$ queries to a uniform random oracle $\mathcal{R} : \{0,1\}^{2n} \to \{0,1\}^n$ is modeled as an arbitrary decision tree `t : SimTree n qS`. At any leaf reached with partial oracle table `tab` of size $\le q_S$:
  - Call $x_2 \in \{0,1\}^n$ *bad* if both $(x_1, x_2)$ and $(x_1', x_2)$ appear in `tab`. Since $x_1 \neq x_1'$, each bad $x_2$ maps injectively to two distinct keys in `tab`, giving `2 * |Bad| ≤ tab.length ≤ qS` (`two_mul_bad_le_table_length`), hence $|\mathrm{Bad}| \le \lfloor q_S / 2 \rfloor$.
  - Every non-bad $x_2$ has at least one unqueried stencil point $p^*$, whose uniform value in $\{0,1\}^n$ makes the 4-point XOR sum equal to $0^n$ with exact probability $2^{-n}$ (`count_xor_eq_zero`).
  - Summing over all $x_2 \in \{0,1\}^n$ yields $\mathrm{leafSum} \le \lfloor q_S / 2 \rfloor (2^n - 1) + 2^n$ (`leafSum_bound`), and structural induction over `SimTree n qS` gives
    $$\mathrm{evalNum}(t, []) \le (2^n)^{q_S} \cdot \big(\lfloor q_S / 2 \rfloor (2^n - 1) + 2^n\big),$$
    whence $\Pr[D^{\mathcal{R}, S^{\mathcal{R}}} = 1] \le \frac{\lfloor q_S/2 \rfloor (2^n - 1) + 2^n}{2^{2n}} \le \frac{q_S + 2}{2^{n+1}}$ and
    $$\mathbf{Adv}^{\mathrm{indiff}}_F(D, S) \ge 1 - \frac{q_S + 2}{2^{n+1}}.$$

### 3.2. Exact Indifferentiability Equivalence of $F_4$ and $F_3$

We prove `F4_eq_F3_xor`: $F_4^{\pi_1,\pi_2,\pi_3}(x_1, x_2) = F_3^{\pi_1,\pi_2,\pi_3}(x_1, x_2) \oplus x_2$. Defining `shiftOracle R (x1, x2) := R (x1, x2) ^^^ x2`, we prove `shiftOracle_bijective` (it is an involution on the space of all random oracles) and `F4_F3_exact_indiff_equivalence`: wrapping any interactive distinguisher $D$ via `wrapDistinguisher D` and any simulator $S_3$ via $S_4(\mathcal{R}) := S_3(\mathrm{shiftOracle}(\mathcal{R}))$ yields pointwise-identical transcripts in both real and ideal worlds with zero query or advantage loss.

## 4. Formal Verification Summary

- **File:** `Solution.lean` (853 lines, Lean `v4.36.0`, `Init`-only, zero external/local imports).
- **Main theorems verified:**
  - `MenninkPreneelIndiff.F1_four_point_xor` (`[propext, Quot.sound]`)
  - `MenninkPreneelIndiff.F2_four_point_xor` (`[propext, Quot.sound]`)
  - `MenninkPreneelIndiff.count_xor_eq_zero` (`[propext, Classical.choice, Quot.sound]`)
  - `MenninkPreneelIndiff.ideal_world_exact_bound` (`[propext, Classical.choice, Quot.sound]`)
  - `MenninkPreneelIndiff.ideal_world_clean_bound` (`[propext, Classical.choice, Quot.sound]`)
  - `MenninkPreneelIndiff.indiff_advantage_lower_bound` (`[propext, Classical.choice, Quot.sound]`)
  - `MenninkPreneelIndiff.F4_F3_exact_indiff_equivalence` (`[propext, Quot.sound]`)
  - `MenninkPreneelIndiff.mennink_preneel_indifferentiability_dichotomy` (`[propext, Classical.choice, Quot.sound]`)
- **Independent verification:** `verify_all.py` (Python stdlib-only) passes all source-hygiene checks, Lean 4 compilation, axiom checks, real-world identity checks ($n \in \{1,2,3,4,6,8\}$), and exhaustive/adversarial ideal-world bound checks.
