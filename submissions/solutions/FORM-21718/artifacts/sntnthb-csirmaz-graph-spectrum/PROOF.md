# Technical Report: Resolution of Csirmaz (2008) Graph Spectrum Open Problems (`FORM-21718` Part 1)

## 1. Source Specification & Scope

- **Source**: László Csirmaz (2008), *Secret Sharing Schemes: Solved & Unsolved Problems*, invited talk at the 8th Central European Conference on Cryptography (CECC'08, Graz, Austria, July 3, 2008), OpenAlex `W2296497478`.
  - Abstract PDF: `cecc08_abstract_27.pdf` (TU Graz CECC'08).
  - Presentation Slides PDF: `talk08.pdf` (35 slides, Alfréd Rényi Institute).
- **Exclusion**: Slide 25 (infinite-field Shamir $(2, \infty)$ threshold secret sharing) is strictly excluded as it is already covered by PR #2739.
- **Disjoint Open Problems Targeted and Resolved**:
  1. **Slide 23, Open Problem 1**: *"Find any value in the spectrum not listed above."* (Listed known values: $1$, $2 - 1/k$, $k/2$.)
  2. **Slide 23, Open Problem 2**: *"Find another limit point in the spectrum."* (Previously known limit point: $2$.)
  3. **CECC'08 Abstract, Conjecture (c)**: *"Each integer is a limit point."* (Resolved for every integer $m \ge 3$; combined with trees $2 - 1/k \to 2$, every integer $m \ge 2$ is a limit point, while $1$ is isolated since no graph has ratio in $(1, 3/2)$.)

## 2. Novelty Audit (Through December 2026)

A systematic audit across arXiv, IACR ePrint, DataCite/Zenodo, and Google Scholar through December 2026 confirmed:
- **Slide 26** ($(\text{infinite}, \infty)$ threshold and $(\text{finite}, \text{cofinite}, \infty)$ ramp schemes) was already resolved by Dibert & Csirmaz (`arXiv:1310.7418`) and Csirmaz (`arXiv:1310.7423`, revised 2022).
- **Graph spectrum results post-2008**:
  - Csirmaz & Ligeti (2009): girth $\ge 6$ graphs with no adjacent degree-$\ge 3$ vertices give $2 - 1/k$.
  - Csirmaz & Tardos (2013, `arXiv:1302.4609`): trees give $2 - 1/k$.
  - Csirmaz (2015): $d$-dimensional cube $Q_d$ gives $d/2$.
  - Csirmaz & Ligeti (2017, `arXiv:1705.10520`): large-girth $d$-regular graphs achieve Stinson's bound $(d+1)/2$.
  - Gyarmati & Ligeti (2019, `arXiv:1906.11598`): $C_{\delta-1}^*$ on $2^\delta$ vertices achieves Stinson's bound $(\delta+1)/2$.
  - Harsányi & Ligeti (2019): exact values for small girth-$\ge 5$ graphs ($3/2, 5/3, 7/4, 9/5, 11/6, 2$), all of the form $2 - 1/k$ or $k/2$.
- **Zero prior proof** of any exact worst-case graph information ratio outside $\{1\} \cup \{2 - 1/k\} \cup \{k/2\}$ or of any limit point in the graph spectrum other than $2$ was found anywhere through December 2026.

## 3. Mathematical Construction and Proof

### 3.1. The Graph Family $G_{d, k} = (Q_d \times P_k)^*$

For integers $d \ge 1$ and $k \ge 2$:
- **Vertices**: $V(G_{d, k}) = \{0, \dots, k - 1\} \times \{0, 1\}^d \times \{\text{core}, \text{leaf}\}$ ($k \cdot 2^{d+1}$ vertices total; $k \cdot 2^d$ core vertices).
- **Edges**:
  1. **Leaf edges**: $(i, x, \text{core}) \sim (i, x, \text{leaf})$ for all $i, x$.
  2. **Horizontal cube edges**: $(i, x, \text{core}) \sim (i, y, \text{core})$ when $x, y$ differ in exactly one coordinate.
  3. **Vertical path edges**: $(i, x, \text{core}) \sim (i + 1, x, \text{core})$ for $0 \le i \le k - 2$.
- **Chessboard bipartition**: $V = X \cup Y$ where parity is $(i + \text{weight}(x) + \mathbf{1}_{\text{leaf}}) \bmod 2$. Both $X$ and $Y$ are independent sets.

### 3.2. Lower Bound: $R(G_{d, k}) \ge \frac{d + 4}{2} - \frac{1}{k}$

For any normalized entropy / Shannon polymatroid function $f$ on $G_{d, k}$ (taking values in any ordered abelian group $(R, +, 0, 1, \le)$, in particular $\mathbb{R}$), define the bracket functional
$$[[X, B, A]] = \sum_{b \in B} f(X \cup \{b\}) - \sum_{a \in A} f(X \setminus \{a\}).$$

1. **Unified Gluing Lemma** (`gluing_lemma`): Combining the 4-inequality strong-submodularity step (Csirmaz Lemma 4.2 / Gyarmati–Ligeti (3.3)–(3.9)) on matched pairs with plain submodularity on unmatched pairs yields
   $$[[X_1 \cup X_2, B^* \cup B \cup B', A^* \cup A \cup A']] + 2|B| \le [[X_1, B^* \cup B, A^* \cup A]] + [[X_2, B', A']].$$
2. **Single-Layer Bound** (`single_layer_lb`, induction on $d \ge 1$): For each layer $Q_d^*$,
   $$[[X_d, B_d, A_d]] + d \cdot 2^{d-1} \le \sum_{v \in Q_d} f(\{v\}).$$
3. **Multi-Layer Bound** (`multi_layer_lb`, induction on $1 \le m \le k$): Applying `gluing_lemma` $k - 1$ times across layers yields
   $$[[X, B, A]] + \bigl(k d + 2(k - 1)\bigr) 2^{d-1} \le \sum_{v \in \text{Core}(G_{d, k})} f(\{v\}).$$
4. **Leaf Finalization** (`leaf_bracket_lb`): Matching each $a \in A$ with its first-coordinate cube neighbor $b \in B$ and using its private leaf $y_a$ gives $f(X \cup \{b\}) - f(X \setminus \{a\}) \ge 2$, hence $[[X, B, A]] \ge k \cdot 2^d$.
5. **Conclusion** (`lower_bound_sum`, `lower_bound_worst_case`):
   $$\sum_{v \in \text{Core}(G_{d, k})} f(\{v\}) \ge \bigl(k(d + 4) - 2\bigr) 2^{d-1}.$$
   Since $|\text{Core}(G_{d, k})| = k \cdot 2^d = 2k \cdot 2^{d-1}$, by pigeonhole there exists a vertex $v$ with
   $$2k \cdot f(\{v\}) \ge k(d + 4) - 2, \quad\text{i.e.}\quad f(\{v\}) \ge \frac{d + 4}{2} - \frac{1}{k}.$$

### 3.3. Upper Bound: Explicit Perfect XOR Secret Sharing Scheme

Over $\mathbb{F}_2$ (`Bool`, pure XOR — requiring no large finite fields or MDS codes):
- **Secret**: $s = (s_0, \dots, s_{2k-1}) \in \mathbb{F}_2^{2k}$ ($2k$ bits).
- **Randomness**: Independent uniform $r(i, x) \in \mathbb{F}_2^{2k}$ for each core vertex $(i, x)$.
- **Shares**:
  - **Leaf $(i, x, \text{leaf})$**: $\{r(i, x)_t \oplus s_t : 0 \le t < 2k\}$ ($2k$ bits).
  - **Core $(i, x, \text{core})$**:
    - Center bits: $r(i, x)_t$ ($2k$ bits).
    - Horizontal incoming bits from each of its $d$ cube neighbors $y_j$: $k$ masked bits ($t \in \{0, \dots, k-1\}$ if core parity is $1$, else $t \in \{k, \dots, 2k-1\}$), totaling $dk$ bits.
    - Vertical incoming bits from layer $i - 1$ (if $i > 0$): $2i$ masked bits ($t \in \{0, \dots, 2i - 1\}$).
    - Vertical incoming bits from layer $i + 1$ (if $i < k - 1$): $2(k - 1 - i)$ masked bits ($t \in \{2i + 2, \dots, 2k - 1\}$).
  - **Total core share length** (independent of $i$!): $2k + dk + 2i + 2(k - 1 - i) = k(d + 4) - 2$ bits.
- **Exact Reconstruction** (`scheme_reconstruction_unique`): Every edge partitions $\{0, \dots, 2k - 1\}$ cleanly between its two endpoints, recovering all $2k$ bits of $s$ via XOR.
- **Perfect Secrecy** (`scheme_perfect_secrecy`): For every independent set $I$ and any secrets $s_1, s_2$, the involution
  $$\Phi(r)(i, x)_t = \begin{cases} r(i, x)_t & (i, x, \text{core}) \in I, \\ r(i, x)_t \oplus (s_1)_t \oplus (s_2)_t & (i, x, \text{core}) \notin I \end{cases}$$
  is a bijection on the randomness space preserving all shares of $I$ while shifting the secret from $s_1$ to $s_2$.

## 4. Formal Verification Summary

- **File**: `Solution.lean` (2,621 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero imports).
- **Main Verified Theorems**:
  - `CsirmazGraphSpectrum.lower_bound_worst_case`
  - `CsirmazGraphSpectrum.scheme_share_length`
  - `CsirmazGraphSpectrum.scheme_reconstruction_unique`
  - `CsirmazGraphSpectrum.scheme_perfect_secrecy`
  - `CsirmazGraphSpectrum.inGraphSpectrum_G`
  - `CsirmazGraphSpectrum.csirmaz_slide23_problem1`
  - `CsirmazGraphSpectrum.csirmaz_slide23_problem2_half_integers`
  - `CsirmazGraphSpectrum.csirmaz_abstract_conjecture_c`
- **Axioms**: Every theorem depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Independent Python Verifier**: `verify_all.py` passes all scheme checks on $G_{d,k}$ for $(d, k) \in \{(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,2),(3,3)\}$, verifies $13/6 \notin \{1\} \cup \{2-1/m\} \cup \{m/2\}$, and invokes `lean Solution.lean` confirming exit code 0 and standard-only axioms.
