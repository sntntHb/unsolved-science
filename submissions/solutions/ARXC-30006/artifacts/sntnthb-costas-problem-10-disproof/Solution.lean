/-
  Disproof of Problem 10 from K. Drakakis, "Open problems in Costas arrays"
  (arXiv:1102.5727, Section 5.1, Problem 10):

    "Are the construction methods discussed in Section 3.2 pairwise disjoint
     for orders n > 5?"

  Answer: NO.
  At order n = 7 (> 5), the symmetric Costas permutation
      f = (2, 1, 6, 4, 7, 3, 5) : [7] -> [7]
  belongs simultaneously to two distinct construction families of Section 3.2:
    1. The Golomb G_2(3, 2, alpha, beta) construction (Theorem 3, Section 3.2.1)
       over F_9 = F_3[x]/(x^2 + 1), with primitive roots alpha = beta = 2x + 1.
    2. The Rickard-Golomb RG_1(2, 3, alpha', beta', t_1, t_2) construction
       (Heuristic 5, Section 3.2.2) over F_8 = F_2[x]/(x^3 + x + 1), with
       primitive roots alpha' = beta' = x, base G_2(8) permutation
       g = (3, 6, 1, 5, 4, 2), and valid interior shift parameters
       t_1 = 4, t_2 = 4 in [8 - 3] + 1 = {2, 3, 4, 5, 6}.

  Furthermore, all four permutations in the symmetric dihedral equivalence class
  of f — namely (2,1,6,4,7,3,5), (5,3,7,4,6,1,2), (3,5,1,4,2,7,6), and
  (6,7,2,4,1,5,3) — lie in G_2(9) ∩ RG_1(8).

  This file is completely self-contained (Init-only, zero external imports,
  zero custom axioms).
-/

namespace CostasProblem10

-- ============================================================================
-- 1. Costas Permutations (Drakakis 2011, Section 3.1, Definition 1)
-- ============================================================================

/-- A function `f : Fin n -> Fin n` is bijective. -/
def IsBijection {n : Nat} (f : Fin n -> Fin n) : Prop :=
  (forall i j : Fin n, f i = f j -> i = j) /\
  (forall y : Fin n, exists x : Fin n, f x = y)

/-- Definition 1 (Costas property): `f : [n] -> [n]` is a bijection such that
    for all `i, j, k` with `1 <= i, j, i+k, j+k <= n`,
    `f(i+k) - f(i) = f(j+k) - f(j) -> i = j \/ k = 0`.
    Equivalently, using `Fin n` (where `i : Fin n` represents `i.val + 1`),
    all difference vectors `(i - j, f(i) - f(j))` for `j < i` are distinct. -/
def IsCostas (n : Nat) (f : Fin n -> Fin n) : Prop :=
  IsBijection f /\
  forall (i j k : Nat)
    (hi : i < n) (hj : j < n) (hik : i + k < n) (hjk : j + k < n),
    ((f ⟨i + k, hik⟩).val : Int) - ((f ⟨i, hi⟩).val : Int) =
    ((f ⟨j + k, hjk⟩).val : Int) - ((f ⟨j, hj⟩).val : Int) ->
    i = j \/ k = 0

-- ============================================================================
-- 2. Finite Fields and Primitive Roots
-- ============================================================================

/-- A finite field of order `q`, with carrier `Fin q` and explicit field operations
    satisfying all commutative field axioms. -/
structure FiniteField (q : Nat) where
  zero : Fin q
  one  : Fin q
  add  : Fin q -> Fin q -> Fin q
  neg  : Fin q -> Fin q
  mul  : Fin q -> Fin q -> Fin q
  inv  : Fin q -> Fin q
  add_assoc    : forall a b c : Fin q, add (add a b) c = add a (add b c)
  add_comm     : forall a b : Fin q, add a b = add b a
  zero_add     : forall a : Fin q, add zero a = a
  add_neg      : forall a : Fin q, add a (neg a) = zero
  mul_assoc    : forall a b c : Fin q, mul (mul a b) c = mul a (mul b c)
  mul_comm     : forall a b : Fin q, mul a b = mul b a
  one_mul      : forall a : Fin q, mul one a = a
  left_distrib : forall a b c : Fin q, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one  : zero ≠ one
  mul_inv      : forall a : Fin q, a ≠ zero -> mul a (inv a) = one

/-- Exponentiation in a finite field. -/
def FiniteField.pow {q : Nat} (F : FiniteField q) (a : Fin q) : Nat -> Fin q
  | 0     => F.one
  | k + 1 => F.mul a (F.pow a k)

/-- An element `a` of a finite field `F` of order `q` is a primitive root iff
    `a ≠ 0`, `a^(q-1) = 1`, and `a^k ≠ 1` for all `1 <= k < q - 1`. -/
def IsPrimitiveRoot {q : Nat} (F : FiniteField q) (a : Fin q) : Prop :=
  a ≠ F.zero /\
  F.pow a (q - 1) = F.one /\
  forall k : Nat, 1 <= k -> k < q - 1 -> F.pow a k ≠ F.one

/-- A positive integer `p` is prime. -/
def IsPrime (p : Nat) : Prop :=
  2 <= p /\ forall d : Nat, 2 <= d -> d < p -> p % d ≠ 0

-- ============================================================================
-- 3. Construction Methods G_2 and RG_1 (Drakakis 2011, Section 3.2)
-- ============================================================================

/-- Theorem 3 (Golomb construction `G_2(p, m, alpha, beta)`):
    Over a finite field `F` of order `q = p^m` (`p` prime, `m >= 1`) with
    primitive roots `alpha, beta`, `f : [q-2] -> [q-2]` is `G_2(p,m,alpha,beta)`
    iff `f` is a Costas permutation satisfying `alpha^(f(i)) + beta^i = 1`
    for all `i in [q-2]` (1-based indexing). -/
def IsG2 (n : Nat) (f : Fin n -> Fin n) : Prop :=
  IsCostas n f /\
  exists (p m : Nat) (F : FiniteField (p ^ m)) (alpha beta : Fin (p ^ m)),
    n + 2 = p ^ m /\
    IsPrime p /\ 1 <= m /\
    IsPrimitiveRoot F alpha /\
    IsPrimitiveRoot F beta /\
    forall i : Fin n,
      F.add (F.pow alpha ((f i).val + 1)) (F.pow beta (i.val + 1)) = F.one

/-- Helper for Drakakis Heuristic 5's modular index shift:
    for `idx in [q-1] \ {t1}` (1-based), `((idx - t1 - 1) mod (q - 1)) + 1`
    lies in `[q-2] = {1, ..., q-2}`, hence `((idx - t1 - 1) mod (q - 1))`
    lies in `{0, ..., q-3}` (0-based index into `g : Fin (q-2) -> Fin (q-2)`). -/
def rg1ShiftArg (q t1 idx : Nat) : Nat :=
  (((idx : Int) - (t1 : Int) - 1).emod ((q - 1 : Nat) : Int)).toNat

/-- Helper for Drakakis Heuristic 5's modular value shift:
    for `gval in [q-2]` (1-based), `(gval + t2 - 1) mod (q - 1) + 1`. -/
def rg1ShiftVal (q t2 gval : Nat) : Nat :=
  ((gval + t2 - 1) % (q - 1)) + 1

/-- Heuristic 5 (Rickard-Golomb construction `RG_1(p, m, alpha, beta, t_1, t_2)`):
    Over a finite field `F` of order `q = p^m` (`p` prime, `m >= 1`) with
    primitive roots `alpha, beta`, interior shift parameters
    `t_1, t_2 in [q-3] + 1 = {2, ..., q-2}`, and the corresponding `G_2`
    permutation `g : [q-2] -> [q-2]`, the permutation `f : [q-1] -> [q-1]`
    defined by `f(t_1) = t_2` and
      `f(i) = (g((i - t_1 - 1) mod (q-1) + 1) + t_2 - 1) mod (q-1) + 1`
    for `i in [q-1] \ {t_1}` is an `RG_1` Costas array iff it has the Costas
    property. -/
def IsRG1 (n : Nat) (f : Fin n -> Fin n) : Prop :=
  IsCostas n f /\
  exists (p m : Nat) (F : FiniteField (p ^ m))
    (alpha beta : Fin (p ^ m)) (t1 t2 : Nat)
    (g : Fin (p ^ m - 2) -> Fin (p ^ m - 2)),
    n + 1 = p ^ m /\
    IsPrime p /\ 1 <= m /\
    IsPrimitiveRoot F alpha /\
    IsPrimitiveRoot F beta /\
    2 <= t1 /\ t1 <= p ^ m - 2 /\
    2 <= t2 /\ t2 <= p ^ m - 2 /\
    (forall j : Fin (p ^ m - 2),
      F.add (F.pow alpha ((g j).val + 1)) (F.pow beta (j.val + 1)) = F.one) /\
    (forall i : Fin n,
      let idx := i.val + 1
      if idx = t1 then
        (f i).val + 1 = t2
      else
        exists (harg : rg1ShiftArg (p ^ m) t1 idx < p ^ m - 2),
          (f i).val + 1 = rg1ShiftVal (p ^ m) t2 ((g ⟨rg1ShiftArg (p ^ m) t1 idx, harg⟩).val + 1))

-- ============================================================================
-- 4. Explicit Construction of F_9 = F_3[x]/(x^2 + 1)
-- ============================================================================

def gf9A (u : Fin 9) : Nat := u.val % 3
def gf9B (u : Fin 9) : Nat := u.val / 3

def gf9Mk (a b : Nat) : Fin 9 :=
  ⟨(a % 3) + 3 * (b % 3), by omega⟩

def gf9Add (u v : Fin 9) : Fin 9 :=
  gf9Mk (gf9A u + gf9A v) (gf9B u + gf9B v)

def gf9Neg (u : Fin 9) : Fin 9 :=
  gf9Mk (3 - gf9A u) (3 - gf9B u)

def gf9Mul (u v : Fin 9) : Fin 9 :=
  let a := gf9A u; let b := gf9B u
  let c := gf9A v; let d := gf9B v
  gf9Mk (a * c + 2 * b * d) (a * d + b * c)

def gf9Inv (u : Fin 9) : Fin 9 :=
  match u.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨2, by omega⟩
  | 3 => ⟨6, by omega⟩
  | 4 => ⟨5, by omega⟩
  | 5 => ⟨4, by omega⟩
  | 6 => ⟨3, by omega⟩
  | 7 => ⟨8, by omega⟩
  | _ => ⟨7, by omega⟩

def GF9 : FiniteField 9 where
  zero := ⟨0, by omega⟩
  one  := ⟨1, by omega⟩
  add  := gf9Add
  neg  := gf9Neg
  mul  := gf9Mul
  inv  := gf9Inv
  add_assoc    := by decide
  add_comm     := by decide
  zero_add     := by decide
  add_neg      := by decide
  mul_assoc    := by decide
  mul_comm     := by decide
  one_mul      := by decide
  left_distrib := by decide
  zero_ne_one  := by decide
  mul_inv      := by decide

theorem prime_3 : IsPrime 3 := by
  refine ⟨by omega, ?_⟩
  intro d hd1 hd2
  have hd : d = 2 := by omega
  subst hd
  decide

/-- `alpha9 = 1 + 2x` (encoded as `1 + 3*2 = 7` in `Fin 9`) is a primitive root of `GF9`. -/
def alpha9 : Fin 9 := ⟨7, by omega⟩

theorem alpha9_prim : IsPrimitiveRoot GF9 alpha9 := by
  refine ⟨by decide, by decide, ?_⟩
  intro k hk1 hk2
  have : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- ============================================================================
-- 5. Explicit Construction of F_8 = F_2[x]/(x^3 + x + 1)
-- ============================================================================

def gf8A (u : Fin 8) : Nat := u.val % 2
def gf8B (u : Fin 8) : Nat := (u.val / 2) % 2
def gf8C (u : Fin 8) : Nat := u.val / 4

def gf8Mk (a b c : Nat) : Fin 8 :=
  ⟨(a % 2) + 2 * (b % 2) + 4 * (c % 2), by omega⟩

def gf8Add (u v : Fin 8) : Fin 8 :=
  gf8Mk (gf8A u + gf8A v) (gf8B u + gf8B v) (gf8C u + gf8C v)

def gf8Mul (u v : Fin 8) : Fin 8 :=
  let a := gf8A u; let b := gf8B u; let c := gf8C u
  let d := gf8A v; let e := gf8B v; let f := gf8C v
  let r0 := a * d
  let r1 := a * e + b * d
  let r2 := a * f + b * e + c * d
  let r3 := b * f + c * e
  let r4 := c * f
  gf8Mk (r0 + r3) (r1 + r3 + r4) (r2 + r4)

def gf8Inv (u : Fin 8) : Fin 8 :=
  match u.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨5, by omega⟩
  | 3 => ⟨6, by omega⟩
  | 4 => ⟨7, by omega⟩
  | 5 => ⟨2, by omega⟩
  | 6 => ⟨3, by omega⟩
  | _ => ⟨4, by omega⟩

def GF8 : FiniteField 8 where
  zero := ⟨0, by omega⟩
  one  := ⟨1, by omega⟩
  add  := gf8Add
  neg  := fun u => u
  mul  := gf8Mul
  inv  := gf8Inv
  add_assoc    := by decide
  add_comm     := by decide
  zero_add     := by decide
  add_neg      := by decide
  mul_assoc    := by decide
  mul_comm     := by decide
  one_mul      := by decide
  left_distrib := by decide
  zero_ne_one  := by decide
  mul_inv      := by decide

theorem prime_2 : IsPrime 2 := by
  refine ⟨by omega, ?_⟩
  intro d hd1 hd2
  omega

/-- `alpha8 = x` (encoded as `2` in `Fin 8`) is a primitive root of `GF8`. -/
def alpha8 : Fin 8 := ⟨2, by omega⟩

theorem alpha8_prim : IsPrimitiveRoot GF8 alpha8 := by
  refine ⟨by decide, by decide, ?_⟩
  intro k hk1 hk2
  have : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- ============================================================================
-- 6. The Order-7 Counterexample Permutation f = (2, 1, 6, 4, 7, 3, 5)
-- ============================================================================

/-- The 1-based Costas permutation `f = (2, 1, 6, 4, 7, 3, 5)` represented
    as `Fin 7 -> Fin 7` (0-based values `[1, 0, 5, 3, 6, 2, 4]`). -/
def fCounter : Fin 7 -> Fin 7
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨5, by omega⟩
  | ⟨3, _⟩ => ⟨3, by omega⟩
  | ⟨4, _⟩ => ⟨6, by omega⟩
  | ⟨5, _⟩ => ⟨2, by omega⟩
  | ⟨6, _⟩ => ⟨4, by omega⟩

/-- The base `G_2(8)` permutation `g = (3, 6, 1, 5, 4, 2)` represented as
    `Fin 6 -> Fin 6` (0-based values `[2, 5, 0, 4, 3, 1]`). -/
def gBase8 : Fin 6 -> Fin 6
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨5, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨3, by omega⟩
  | ⟨5, _⟩ => ⟨1, by omega⟩

theorem fCounter_symmetric : forall i : Fin 7, fCounter (fCounter i) = i := by
  decide

theorem fCounter_isBijection : IsBijection fCounter := by
  constructor
  · intro i j hij
    have := congrArg fCounter hij
    rw [fCounter_symmetric i, fCounter_symmetric j] at this
    exact this
  · intro y
    exact ⟨fCounter y, fCounter_symmetric y⟩

theorem fCounter_isCostas : IsCostas 7 fCounter := by
  refine ⟨fCounter_isBijection, ?_⟩
  intro i j k hi hj hik hjk hdiff
  have hcheck :
      forall (a b c : Fin 7),
        (ha : a.val + c.val < 7) -> (hb : b.val + c.val < 7) ->
        ((fCounter ⟨a.val + c.val, ha⟩).val : Int) - ((fCounter a).val : Int) =
        ((fCounter ⟨b.val + c.val, hb⟩).val : Int) - ((fCounter b).val : Int) ->
        a.val = b.val \/ c.val = 0 := by
    decide
  exact hcheck ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, by omega⟩ hik hjk hdiff

/-- `fCounter` belongs to `G_2(3, 2, alpha9, alpha9)` over `F_9`. -/
theorem fCounter_isG2 : IsG2 7 fCounter := by
  refine ⟨fCounter_isCostas, 3, 2, GF9, alpha9, alpha9,
    rfl, prime_3, by omega, alpha9_prim, alpha9_prim, ?_⟩
  decide

/-- Helper lemma to verify the `RG_1(8)` shift condition for any `(f, g)` at `t1 = t2 = 4`. -/
private theorem check_rg1_8_4_4 (f : Fin 7 -> Fin 7) (g : Fin 6 -> Fin 6)
    (h0 : (f ⟨0, by omega⟩).val + 1 = rg1ShiftVal 8 4 ((g ⟨3, by omega⟩).val + 1))
    (h1 : (f ⟨1, by omega⟩).val + 1 = rg1ShiftVal 8 4 ((g ⟨4, by omega⟩).val + 1))
    (h2 : (f ⟨2, by omega⟩).val + 1 = rg1ShiftVal 8 4 ((g ⟨5, by omega⟩).val + 1))
    (h3 : (f ⟨3, by omega⟩).val + 1 = 4)
    (h4 : (f ⟨4, by omega⟩).val + 1 = rg1ShiftVal 8 4 ((g ⟨0, by omega⟩).val + 1))
    (h5 : (f ⟨5, by omega⟩).val + 1 = rg1ShiftVal 8 4 ((g ⟨1, by omega⟩).val + 1))
    (h6 : (f ⟨6, by omega⟩).val + 1 = rg1ShiftVal 8 4 ((g ⟨2, by omega⟩).val + 1)) :
    forall i : Fin 7,
      let idx := i.val + 1
      if idx = 4 then
        (f i).val + 1 = 4
      else
        exists (harg : rg1ShiftArg (2 ^ 3) 4 idx < 2 ^ 3 - 2),
          (f i).val + 1 = rg1ShiftVal (2 ^ 3) 4 ((g ⟨rg1ShiftArg (2 ^ 3) 4 idx, harg⟩).val + 1) := by
  intro i
  match i with
  | ⟨0, _⟩ => exact ⟨by decide +revert, h0⟩
  | ⟨1, _⟩ => exact ⟨by decide +revert, h1⟩
  | ⟨2, _⟩ => exact ⟨by decide +revert, h2⟩
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact ⟨by decide +revert, h4⟩
  | ⟨5, _⟩ => exact ⟨by decide +revert, h5⟩
  | ⟨6, _⟩ => exact ⟨by decide +revert, h6⟩

/-- `fCounter` belongs to `RG_1(2, 3, alpha8, alpha8, 4, 4)` over `F_8`. -/
theorem fCounter_isRG1 : IsRG1 7 fCounter := by
  refine ⟨fCounter_isCostas, 2, 3, GF8, alpha8, alpha8, 4, 4, gBase8,
    rfl, prime_2, by omega, alpha8_prim, alpha8_prim,
    by omega, by omega, by omega, by omega, by decide, ?_⟩
  exact check_rg1_8_4_4 fCounter gBase8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- ============================================================================
-- 7. Main Theorem: Disproof of Drakakis (2011), Problem 10
-- ============================================================================

/-- Main Theorem: The construction methods `G_2` and `RG_1` of Section 3.2
    of Drakakis (2011) are NOT pairwise disjoint for orders `n > 5`.
    Witness: `n = 7 > 5` and `f = (2, 1, 6, 4, 7, 3, 5)`. -/
theorem drakakis_problem_10_disproved :
    exists (n : Nat) (f : Fin n -> Fin n),
      n > 5 /\ IsG2 n f /\ IsRG1 n f :=
  ⟨7, fCounter, by omega, fCounter_isG2, fCounter_isRG1⟩

/-- Negation of the pairwise disjointness claim for `G_2` and `RG_1` for `n > 5`. -/
theorem not_disjoint_G2_RG1_gt_5 :
    Not (forall (n : Nat) (f : Fin n -> Fin n), n > 5 -> IsG2 n f -> Not (IsRG1 n f)) := by
  intro h
  exact h 7 fCounter (by omega) fCounter_isG2 fCounter_isRG1

-- ============================================================================
-- 8. Full Symmetric Equivalence Class in G_2(9) ∩ RG_1(8)
-- ============================================================================

/-- Horizontal flip of `fCounter`: `(5, 3, 7, 4, 6, 1, 2)`. -/
def fFlipH (i : Fin 7) : Fin 7 :=
  fCounter ⟨6 - i.val, by omega⟩

/-- Vertical flip of `fCounter`: `(6, 7, 2, 4, 1, 5, 3)`. -/
def fFlipV (i : Fin 7) : Fin 7 :=
  ⟨6 - (fCounter i).val, by omega⟩

/-- 180-degree rotation of `fCounter`: `(3, 5, 1, 4, 2, 7, 6)`. -/
def fRot180 (i : Fin 7) : Fin 7 :=
  ⟨6 - (fCounter ⟨6 - i.val, by omega⟩).val, by omega⟩

/-- In `GF9`, `alpha9Inv = 2 + 2x` (encoded as `8`) is a primitive root. -/
def alpha9Inv : Fin 9 := ⟨8, by omega⟩

theorem alpha9Inv_prim : IsPrimitiveRoot GF9 alpha9Inv := by
  refine ⟨by decide, by decide, ?_⟩
  intro k hk1 hk2
  have : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- In `GF8`, `alpha8Inv = x^2 + 1` (encoded as `5`) is a primitive root. -/
def alpha8Inv : Fin 8 := ⟨5, by omega⟩

theorem alpha8Inv_prim : IsPrimitiveRoot GF8 alpha8Inv := by
  refine ⟨by decide, by decide, ?_⟩
  intro k hk1 hk2
  have : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def gBase8FlipH (j : Fin 6) : Fin 6 := gBase8 ⟨5 - j.val, by omega⟩
def gBase8FlipV (j : Fin 6) : Fin 6 := ⟨5 - (gBase8 j).val, by omega⟩
def gBase8Rot180 (j : Fin 6) : Fin 6 := ⟨5 - (gBase8 ⟨5 - j.val, by omega⟩).val, by omega⟩

theorem fFlipH_isCostas : IsCostas 7 fFlipH := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro y
    match y with
    | ⟨0, _⟩ => exact ⟨⟨5, by omega⟩, by decide +revert⟩
    | ⟨1, _⟩ => exact ⟨⟨6, by omega⟩, by decide +revert⟩
    | ⟨2, _⟩ => exact ⟨⟨1, by omega⟩, by decide +revert⟩
    | ⟨3, _⟩ => exact ⟨⟨3, by omega⟩, by decide +revert⟩
    | ⟨4, _⟩ => exact ⟨⟨0, by omega⟩, by decide +revert⟩
    | ⟨5, _⟩ => exact ⟨⟨4, by omega⟩, by decide +revert⟩
    | ⟨6, _⟩ => exact ⟨⟨2, by omega⟩, by decide +revert⟩
  · intro i j k hi hj hik hjk hdiff
    have hcheck :
        forall (a b c : Fin 7),
          (ha : a.val + c.val < 7) -> (hb : b.val + c.val < 7) ->
          ((fFlipH ⟨a.val + c.val, ha⟩).val : Int) - ((fFlipH a).val : Int) =
          ((fFlipH ⟨b.val + c.val, hb⟩).val : Int) - ((fFlipH b).val : Int) ->
          a.val = b.val \/ c.val = 0 := by
      decide
    exact hcheck ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, by omega⟩ hik hjk hdiff

theorem fFlipV_isCostas : IsCostas 7 fFlipV := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro y
    match y with
    | ⟨0, _⟩ => exact ⟨⟨4, by omega⟩, by decide +revert⟩
    | ⟨1, _⟩ => exact ⟨⟨2, by omega⟩, by decide +revert⟩
    | ⟨2, _⟩ => exact ⟨⟨6, by omega⟩, by decide +revert⟩
    | ⟨3, _⟩ => exact ⟨⟨3, by omega⟩, by decide +revert⟩
    | ⟨4, _⟩ => exact ⟨⟨5, by omega⟩, by decide +revert⟩
    | ⟨5, _⟩ => exact ⟨⟨0, by omega⟩, by decide +revert⟩
    | ⟨6, _⟩ => exact ⟨⟨1, by omega⟩, by decide +revert⟩
  · intro i j k hi hj hik hjk hdiff
    have hcheck :
        forall (a b c : Fin 7),
          (ha : a.val + c.val < 7) -> (hb : b.val + c.val < 7) ->
          ((fFlipV ⟨a.val + c.val, ha⟩).val : Int) - ((fFlipV a).val : Int) =
          ((fFlipV ⟨b.val + c.val, hb⟩).val : Int) - ((fFlipV b).val : Int) ->
          a.val = b.val \/ c.val = 0 := by
      decide
    exact hcheck ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, by omega⟩ hik hjk hdiff

theorem fRot180_isCostas : IsCostas 7 fRot180 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro y
    match y with
    | ⟨0, _⟩ => exact ⟨⟨2, by omega⟩, by decide +revert⟩
    | ⟨1, _⟩ => exact ⟨⟨4, by omega⟩, by decide +revert⟩
    | ⟨2, _⟩ => exact ⟨⟨0, by omega⟩, by decide +revert⟩
    | ⟨3, _⟩ => exact ⟨⟨3, by omega⟩, by decide +revert⟩
    | ⟨4, _⟩ => exact ⟨⟨1, by omega⟩, by decide +revert⟩
    | ⟨5, _⟩ => exact ⟨⟨6, by omega⟩, by decide +revert⟩
    | ⟨6, _⟩ => exact ⟨⟨5, by omega⟩, by decide +revert⟩
  · intro i j k hi hj hik hjk hdiff
    have hcheck :
        forall (a b c : Fin 7),
          (ha : a.val + c.val < 7) -> (hb : b.val + c.val < 7) ->
          ((fRot180 ⟨a.val + c.val, ha⟩).val : Int) - ((fRot180 a).val : Int) =
          ((fRot180 ⟨b.val + c.val, hb⟩).val : Int) - ((fRot180 b).val : Int) ->
          a.val = b.val \/ c.val = 0 := by
      decide
    exact hcheck ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, by omega⟩ hik hjk hdiff

theorem fFlipH_in_both : IsG2 7 fFlipH /\ IsRG1 7 fFlipH := by
  constructor
  · refine ⟨fFlipH_isCostas, 3, 2, GF9, alpha9, alpha9Inv,
      rfl, prime_3, by omega, alpha9_prim, alpha9Inv_prim, by decide⟩
  · refine ⟨fFlipH_isCostas, 2, 3, GF8, alpha8, alpha8Inv, 4, 4, gBase8FlipH,
      rfl, prime_2, by omega, alpha8_prim, alpha8Inv_prim,
      by omega, by omega, by omega, by omega, by decide, ?_⟩
    exact check_rg1_8_4_4 fFlipH gBase8FlipH
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem fFlipV_in_both : IsG2 7 fFlipV /\ IsRG1 7 fFlipV := by
  constructor
  · refine ⟨fFlipV_isCostas, 3, 2, GF9, alpha9Inv, alpha9,
      rfl, prime_3, by omega, alpha9Inv_prim, alpha9_prim, by decide⟩
  · refine ⟨fFlipV_isCostas, 2, 3, GF8, alpha8Inv, alpha8, 4, 4, gBase8FlipV,
      rfl, prime_2, by omega, alpha8Inv_prim, alpha8_prim,
      by omega, by omega, by omega, by omega, by decide, ?_⟩
    exact check_rg1_8_4_4 fFlipV gBase8FlipV
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem fRot180_in_both : IsG2 7 fRot180 /\ IsRG1 7 fRot180 := by
  constructor
  · refine ⟨fRot180_isCostas, 3, 2, GF9, alpha9Inv, alpha9Inv,
      rfl, prime_3, by omega, alpha9Inv_prim, alpha9Inv_prim, by decide⟩
  · refine ⟨fRot180_isCostas, 2, 3, GF8, alpha8Inv, alpha8Inv, 4, 4, gBase8Rot180,
      rfl, prime_2, by omega, alpha8Inv_prim, alpha8Inv_prim,
      by omega, by omega, by omega, by omega, by decide, ?_⟩
    exact check_rg1_8_4_4 fRot180 gBase8Rot180
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- All four distinct permutations in the symmetric dihedral equivalence class
    of `fCounter` belong to `G_2(9) ∩ RG_1(8)`. -/
theorem four_distinct_overlaps_order_7 :
    fCounter ≠ fFlipH /\ fCounter ≠ fFlipV /\ fCounter ≠ fRot180 /\
    fFlipH ≠ fFlipV /\ fFlipH ≠ fRot180 /\ fFlipV ≠ fRot180 /\
    (IsG2 7 fCounter /\ IsRG1 7 fCounter) /\
    (IsG2 7 fFlipH /\ IsRG1 7 fFlipH) /\
    (IsG2 7 fFlipV /\ IsRG1 7 fFlipV) /\
    (IsG2 7 fRot180 /\ IsRG1 7 fRot180) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    ⟨fCounter_isG2, fCounter_isRG1⟩,
    fFlipH_in_both, fFlipV_in_both, fRot180_in_both⟩
  · intro h; have := congrFun h ⟨0, by omega⟩; exact absurd this (by decide)
  · intro h; have := congrFun h ⟨0, by omega⟩; exact absurd this (by decide)
  · intro h; have := congrFun h ⟨0, by omega⟩; exact absurd this (by decide)
  · intro h; have := congrFun h ⟨0, by omega⟩; exact absurd this (by decide)
  · intro h; have := congrFun h ⟨0, by omega⟩; exact absurd this (by decide)
  · intro h; have := congrFun h ⟨0, by omega⟩; exact absurd this (by decide)

end CostasProblem10

#print axioms CostasProblem10.drakakis_problem_10_disproved
#print axioms CostasProblem10.not_disjoint_G2_RG1_gt_5
#print axioms CostasProblem10.four_distinct_overlaps_order_7
