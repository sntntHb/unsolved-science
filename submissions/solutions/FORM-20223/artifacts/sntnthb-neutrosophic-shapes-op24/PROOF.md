# Technical Report: Complete Resolution of Open Problem 24 (FORM-20223)

## 1. Problem Specification

- **Source Paper:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali, *"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*, Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37–42 (2022), DOI `10.54216/jnfs.030204`.
- **Target Open Problem:** **Open Problem 24** (strictly outside the exclusion set `{1..8, 10..21, 23, 25, 28..35, 39, 40}`).
- **Exact Statement:** *"Describe the equations of famous geometrical shapes such as circle, sphere, line, ... in the system of n-cyclic refined neutrosophic real numbers."*

## 2. Independent Novelty Audit (through December 2026)

A systematic audit was performed across `arxiv.org`, `zenodo.org`, `americaspg.com`, `digitalrepository.unm.edu`, and general web search, together with `gh pr list --repo Okidoki9903/unsolved-science --state all --search "FORM-20223"`:

- `arxiv.org`: zero papers addressing equations of geometrical shapes in $n$-cyclic refined neutrosophic real numbers.
- `zenodo.org`: foundational papers on $n$-cyclic refined neutrosophic rings and linear Diophantine equations exist, but zero resolution of Open Problem 24 for general $n$.
- `americaspg.com` and `digitalrepository.unm.edu`: prior AH-isometry geometry papers treat single-indeterminacy neutrosophic numbers ($n = 1$), 2-refined neutrosophic numbers, or symbolic plithogenic spaces, while Open Problem 24 for general $n$-cyclic refined neutrosophic real numbers $\mathbb{R}_n(I)$ remained unresolved.
- GitHub PR audit (`Okidoki9903/unsolved-science`): zero open or closed PRs address Open Problem 24.

## 3. Complete Mathematical Resolution

Let $n \ge 1$ and let $F$ be an ordered field (in particular $F = \mathbb{R}$). The $n$-cyclic refined neutrosophic ring $F_n(I)$ consists of elements $X = a_0 + \sum_{k=1}^{n} a_k I_k$ with $I_i \cdot I_j = I_{(i+j) \bmod n}$ (identifying residue $0$ with the cyclic identity $I_n$).

### Theorem 1 (Universal Split-Cyclic Isomorphism)
For every commutative ring $F$ and every $n \ge 1$, the map $\Psi : F_n(I) \to F \times F[C_n]$ given by
$$\Psi(a_0, a) = \bigl(a_0,\; (a_0 + a_n, a_1, \dots, a_{n-1})\bigr)$$
is a ring isomorphism with explicit inverse $\Psi^{-1}(r, b) = (r, (b_0 - r, b_1, \dots, b_{n-1}))$.

### Theorem 2 (Complete Real Spectral / DFT Isomorphism)
Let $F$ be an ordered field equipped with a primitive $n$-th root of unity $\zeta = (c, s) \in F[i]$ with $c^2 + s^2 = 1$ (for $F = \mathbb{R}$, $c = \cos(2\pi/n)$ and $s = \sin(2\pi/n)$; concrete rational instances for $n \in \{1, 2, 4\}$ are also constructed in Lean 4). Let
$$r(n) = \begin{cases} 2 & \text{if } n \text{ is odd}, \\ 3 & \text{if } n \text{ is even}, \end{cases} \qquad c(n) = \left\lfloor \frac{n-1}{2} \right\rfloor.$$
Then $r(n) + 2 c(n) = n + 1$, and the real Discrete Fourier Transform
$$\Phi_n : F_n(I) \xrightarrow{\;\sim\;} F^{r(n)} \times (F[i])^{c(n)}$$
is a ring isomorphism with explicit inverse $\Phi_n^{-1}$. The $r(n)$ real spectral characters are:
- $\chi_{\mathrm{free}}(X) = a_0$,
- $\chi_{+}(X) = a_0 + \sum_{k=1}^{n} a_k$,
- $\chi_{-}(X) = a_0 + a_n + \sum_{k=1}^{n-1} (-1)^k a_k$ (when $n$ is even),

and the $c(n)$ complex spectral characters are $\chi_k(X) = a_0 + \sum_{j=0}^{n-1} a_j \zeta^{kj} \in F[i]$ for $1 \le k \le c(n)$.

### Theorem 3 (Lines, Planes, Units, and Cramer's Rule)
- An element $A \in F_n(I)$ is a unit if and only if all $r(n)$ real spectral components and all $c(n)$ complex spectral components of $A$ are nonzero (`isUnit_iff_spectral`).
- A line $AX + BY = C$ in $F_n(I)^2$ (resp. plane $AX + BY + CZ = D$ in $F_n(I)^3$) holds if and only if the corresponding linear equation holds simultaneously in all $r(n)$ real factors and all $c(n)$ complex factors (`onLine_iff_spectral`, `onPlane_iff_spectral`).
- Two lines $A_1 X + B_1 Y = C_1$ and $A_2 X + B_2 Y = C_2$ intersect in a unique point in $F_n(I)^2$ whenever $\Delta = A_1 B_2 - A_2 B_1$ is a unit, with explicit solution given by Cramer's rule (`two_lines_unique_intersection`).

### Theorem 4 (Circles, Spheres, Conic Sections, and Complex Collapse)
- Circles $(X - X_0)^2 + (Y - Y_0)^2 = D$ and spheres $(X - X_0)^2 + (Y - Y_0)^2 + (Z - Z_0)^2 = D$ decompose via $\Phi_n$ into $r(n)$ classical real circles/spheres and $c(n)$ complex circles/spheres (`onCircle_iff_spectral`, `onSphere_iff_spectral`).
- On every complex spectral factor, $(z + i w)(z - i w) = z^2 + w^2$ establishes an algebraic isomorphism between the complex circle $\{z^2 + w^2 = \delta\}$ and the complex hyperbola $\{u v = \delta\}$ (`complex_circle_eq_hyperbola`), which is always non-empty for every $\delta \in F[i]$ (`complex_circle_nonempty`).
- Parabolas $Y - Y_0 = A(X - X_0)^2$ define unique graphs over $X \in F_n(I)$ (`onParabola_unique_Y`), and non-degenerate ellipses $B^2(X - X_0)^2 + A^2(Y - Y_0)^2 = A^2 B^2$ (with $A, B \in F_n(I)^\times$) reduce bijectively to the unit circle $U^2 + V^2 = 1$ (`onEllipse_iff_unitCircle`).

### Theorem 5 (Exact Existence Criterion for Circles and Spheres)
Over any ordered field $F$ with square roots of non-negatives (`HasSqrt F`, e.g. $F = \mathbb{R}$), the circle $(X - X_0)^2 + (Y - Y_0)^2 = D$ (and identically the sphere $(X - X_0)^2 + (Y - Y_0)^2 + (Z - Z_0)^2 = D$) is non-empty if and only if all $r(n)$ real spectral components of $D$ are non-negative (`circle_nonempty_iff`, `sphere_nonempty_iff`). The $c(n)$ complex spectral components impose zero sign obstruction.

### Theorem 6 (Sharp Boundedness Dichotomy: $n \le 2$ vs. $n \ge 3$)
The unit circle $X^2 + Y^2 = 1$ in $F_n(I)^2$ and the unit sphere $X^2 + Y^2 + Z^2 = 1$ in $F_n(I)^3$ are coordinatewise bounded if and only if $n \le 2$ (`unitCircle_bounded_dichotomy`, `unitSphere_bounded_dichotomy`):
- **$n = 1$:** Every point satisfies $|x_0| \le 1$ and $|x_1| \le 2$ (compact product $(S^1)^2$, resp. $(S^2)^2$).
- **$n = 2$:** Every point satisfies $|x_0| \le 1$, $|x_1| \le 1$, and $|x_2| \le 2$ (compact product $(S^1)^3$, resp. $(S^2)^3$).
- **$n \ge 3$:** For every bound $M \in F$, setting the first complex spectral slot to $\bigl(\frac{t + t^{-1}}{2}, 0\bigr)$ and $\bigl(0, \frac{t - t^{-1}}{2}\bigr)$ (and $(1, 0)$ on all remaining slots) with $t = n \max(M, 0) + 3$ yields an explicit point $(X, Y)$ on $X^2 + Y^2 = 1$ (and $(X, Y, 0)$ on $X^2 + Y^2 + Z^2 = 1$) whose $I_n$-coordinate equals $(t + t^{-1} - 2)/n > M$.

## 4. Formalization & Verification Summary

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **Lean File:** `CyclicNeutrosophicGeometry.lean` (pure `Init`-only, zero external imports, zero custom axioms, zero warnings/errors)
- **Axioms Checked via `#print axioms`:**
  - `RN.toSplitCyclic_mul`: `[propext, Quot.sound]`
  - `ofRealSpectrum_toRealSpectrum`: `[propext, Classical.choice, Quot.sound]`
  - `toRealSpectrum_ofRealSpectrum`: `[propext, Classical.choice, Quot.sound]`
  - `toRealSpectrum_mul`: `[propext, Classical.choice, Quot.sound]`
  - `two_lines_unique_intersection`: `[propext, Quot.sound]`
  - `complex_circle_eq_hyperbola`: `[]` (axiom-free)
  - `circle_nonempty_iff`: `[propext, Classical.choice, Quot.sound]`
  - `sphere_nonempty_iff`: `[propext, Classical.choice, Quot.sound]`
  - `onEllipse_iff_unitCircle`: `[propext, Quot.sound]`
  - `unitCircle_bounded_dichotomy`: `[propext, Classical.choice, Quot.sound]`
  - `unitSphere_bounded_dichotomy`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification:** `verify_all.py` (stdlib-only) checks banned tokens across all files, compiles `CyclicNeutrosophicGeometry.lean` with Lean 4 `v4.36.0`, audits `#print axioms`, and independently verifies all theorems numerically across $n = 1, \dots, 12$.
