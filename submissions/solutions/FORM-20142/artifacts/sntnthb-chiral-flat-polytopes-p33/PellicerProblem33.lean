/-
  Resolution of Open Problem 33 from Daniel Pellicer (2012),
  "Developments and open problems on chiral polytopes",
  Ars Mathematica Contemporanea 5(2), 333-354.

  Open Problem 33: Does there exist a (chiral) flat d-polytope for every d >= 3?
  Answer: YES. We construct a finite chiral flat d-polytope for every d >= 3:
    - For d = 3: a finite chiral flat 3-polytope G3 of Schlafli type {6, 9}
      and automorphism group order 54.
    - For d >= 4: an explicit recursive wreath-product tower P_d = W^{d-3}(P3)
      starting from the chiral 3-polytope P3 = {3, 6}_{(2, 1)} (order 42),
      yielding a finite chiral (0, 2)-flat d-polytope of Schlafli type
      {3, 6, 6, ..., 6} with exactly 3 vertices.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace PellicerProblem33

-- ============================================================================
-- Section 1: Core Group Theory, Subgroups, and Homomorphisms
-- ============================================================================

class Grp (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

section GrpLemmas
variable {G : Type} [Grp G]

theorem mul_left_cancel {a b c : G} (h : Grp.mul a b = Grp.mul a c) : b = c := by
  have h1 : Grp.mul (Grp.inv a) (Grp.mul a b) = Grp.mul (Grp.inv a) (Grp.mul a c) :=
    congrArg (Grp.mul (Grp.inv a)) h
  rw [← Grp.mul_assoc, ← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul, Grp.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : G} (h : Grp.mul b a = Grp.mul c a) : b = c := by
  have h1 : Grp.mul (Grp.mul b a) (Grp.inv a) = Grp.mul (Grp.mul c a) (Grp.inv a) :=
    congrArg (fun x => Grp.mul x (Grp.inv a)) h
  rw [Grp.mul_assoc, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one, Grp.mul_one] at h1
  exact h1

theorem eq_inv_of_mul_eq_one {a b : G} (h : Grp.mul a b = Grp.one) : b = Grp.inv a := by
  apply mul_left_cancel (a := a)
  rw [h, Grp.mul_inv_cancel]

theorem inv_eq_of_mul_eq_one {a b : G} (h : Grp.mul a b = Grp.one) : Grp.inv a = b :=
  (eq_inv_of_mul_eq_one h).symm

theorem inv_one : Grp.inv (Grp.one : G) = Grp.one :=
  (eq_inv_of_mul_eq_one (Grp.one_mul Grp.one)).symm

theorem inv_inv (a : G) : Grp.inv (Grp.inv a) = a :=
  (eq_inv_of_mul_eq_one (Grp.inv_mul_cancel a)).symm

theorem mul_inv_rev (a b : G) : Grp.inv (Grp.mul a b) = Grp.mul (Grp.inv b) (Grp.inv a) := by
  symm
  apply eq_inv_of_mul_eq_one
  rw [Grp.mul_assoc, ← Grp.mul_assoc b, Grp.mul_inv_cancel, Grp.one_mul, Grp.mul_inv_cancel]

theorem inv_mul_cancel_left (a b : G) : Grp.mul (Grp.inv a) (Grp.mul a b) = b := by
  rw [← Grp.mul_assoc, Grp.inv_mul_cancel, Grp.one_mul]

theorem mul_inv_cancel_left (a b : G) : Grp.mul a (Grp.mul (Grp.inv a) b) = b := by
  rw [← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]

theorem mul_inv_cancel_right (a b : G) : Grp.mul (Grp.mul a b) (Grp.inv b) = a := by
  rw [Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]

theorem inv_mul_cancel_right (a b : G) : Grp.mul (Grp.mul a (Grp.inv b)) b = a := by
  rw [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one]

theorem inv_eq_self_of_sq_eq_one {a : G} (h : Grp.mul a a = Grp.one) : Grp.inv a = a :=
  inv_eq_of_mul_eq_one h

def gpow (a : G) : Nat → G
  | 0 => Grp.one
  | n + 1 => Grp.mul (gpow a n) a

def comm (a b : G) : G :=
  Grp.mul (Grp.mul a b) (Grp.mul (Grp.inv a) (Grp.inv b))

theorem comm_eq_one_iff (a b : G) : comm a b = Grp.one ↔ Grp.mul a b = Grp.mul b a := by
  constructor
  · intro h
    have h1 : Grp.mul (Grp.mul a b) (Grp.inv (Grp.mul b a)) = Grp.one := by
      rw [mul_inv_rev]; exact h
    have h2 := congrArg (fun x => Grp.mul x (Grp.mul b a)) h1
    simp only [inv_mul_cancel_right, Grp.one_mul] at h2
    exact h2
  · intro h
    unfold comm
    rw [← mul_inv_rev, h, Grp.mul_inv_cancel]

end GrpLemmas

structure Subgroup (G : Type) [Grp G] where
  mem : G → Prop
  one_mem : mem Grp.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (Grp.mul a b)
  inv_mem : ∀ {a}, mem a → mem (Grp.inv a)

instance {G : Type} [Grp G] (H : Subgroup G) : Grp { x : G // H.mem x } where
  one := ⟨Grp.one, H.one_mem⟩
  mul x y := ⟨Grp.mul x.1 y.1, H.mul_mem x.2 y.2⟩
  inv x := ⟨Grp.inv x.1, H.inv_mem x.2⟩
  mul_assoc a b c := Subtype.ext (Grp.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Grp.one_mul a.1)
  mul_one a := Subtype.ext (Grp.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (Grp.inv_mul_cancel a.1)
  mul_inv_cancel a := Subtype.ext (Grp.mul_inv_cancel a.1)

inductive GenMem {G : Type} [Grp G] (S : G → Prop) : G → Prop where
  | base {x : G} : S x → GenMem S x
  | one : GenMem S Grp.one
  | mul {x y : G} : GenMem S x → GenMem S y → GenMem S (Grp.mul x y)
  | inv {x : G} : GenMem S x → GenMem S (Grp.inv x)

def generated {G : Type} [Grp G] (S : G → Prop) : Subgroup G where
  mem := GenMem S
  one_mem := GenMem.one
  mul_mem := GenMem.mul
  inv_mem := GenMem.inv

theorem generated_mono {G : Type} [Grp G] {S T : G → Prop}
    (h : ∀ x, S x → T x) {g : G} (hg : GenMem S g) : GenMem T g := by
  induction hg with
  | base hs => exact GenMem.base (h _ hs)
  | one => exact GenMem.one
  | mul _ _ ih1 ih2 => exact GenMem.mul ih1 ih2
  | inv _ ih => exact GenMem.inv ih

theorem generated_le {G : Type} [Grp G] {S : G → Prop} {H : Subgroup G}
    (h : ∀ x, S x → H.mem x) {g : G} (hg : GenMem S g) : H.mem g := by
  induction hg with
  | base hs => exact h _ hs
  | one => exact H.one_mem
  | mul _ _ ih1 ih2 => exact H.mul_mem ih1 ih2
  | inv _ ih => exact H.inv_mem ih

structure Hom (G H : Type) [Grp G] [Grp H] where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (Grp.mul a b) = Grp.mul (toFun a) (toFun b)

section HomLemmas
variable {G H : Type} [Grp G] [Grp H]

theorem Hom.map_one (f : Hom G H) : f.toFun Grp.one = Grp.one := by
  apply mul_left_cancel (a := f.toFun Grp.one)
  rw [← f.map_mul, Grp.mul_one, Grp.mul_one]

theorem Hom.map_inv (f : Hom G H) (a : G) : f.toFun (Grp.inv a) = Grp.inv (f.toFun a) := by
  apply eq_inv_of_mul_eq_one
  rw [← f.map_mul, Grp.mul_inv_cancel, f.map_one]

theorem Hom.map_genMem (f : Hom G H) {S : G → Prop} {T : H → Prop}
    (hS : ∀ x, S x → GenMem T (f.toFun x)) {g : G} (hg : GenMem S g) :
    GenMem T (f.toFun g) := by
  induction hg with
  | base hs => exact hS _ hs
  | one => rw [f.map_one]; exact GenMem.one
  | mul _ _ ih1 ih2 => rw [f.map_mul]; exact GenMem.mul ih1 ih2
  | inv _ ih => rw [f.map_inv]; exact GenMem.inv ih

end HomLemmas

-- ============================================================================
-- Section 2: Abstract Chiral Flat Polytopes (Pellicer 2012, Sections 2 & 7)
-- ============================================================================

/-- Product sigma_i * sigma_{i+1} * ... * sigma_j for 1 <= i <= j <= m; 1 otherwise. -/
def tauAux {G : Type} [Grp G] {m : Nat} (gen : Fin m → G) (i : Nat) : Nat → G
  | 0 => if h : 1 ≤ i ∧ i ≤ m then gen ⟨i - 1, by omega⟩ else Grp.one
  | k + 1 =>
    if h : 1 ≤ i ∧ i + k + 1 ≤ m then
      Grp.mul (tauAux gen i k) (gen ⟨i + k, by omega⟩)
    else Grp.one

def tau {G : Type} [Grp G] {m : Nat} (gen : Fin m → G) (i j : Nat) : G :=
  if i ≤ j then tauAux gen i (j - i) else Grp.one

theorem tau_self {G : Type} [Grp G] {m : Nat} (gen : Fin m → G)
    {i : Nat} (hi1 : 1 ≤ i) (him : i ≤ m) :
    tau gen i i = gen ⟨i - 1, by omega⟩ := by
  unfold tau
  simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, tauAux]
  split
  · rfl
  · omega

theorem tau_step {G : Type} [Grp G] {m : Nat} (gen : Fin m → G)
    {i j : Nat} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjm : j + 1 ≤ m) :
    tau gen i (j + 1) = Grp.mul (tau gen i j) (gen ⟨j, by omega⟩) := by
  unfold tau
  have h1 : i ≤ j + 1 := by omega
  have h2 : j + 1 - i = (j - i) + 1 := by omega
  simp only [h1, hij, ↓reduceIte, h2, tauAux]
  split
  · have heq : i + (j - i) = j := by omega
    congr 2
    exact Fin.ext heq
  · omega

theorem tau_split {G : Type} [Grp G] {m : Nat} (gen : Fin m → G)
    {i k j : Nat} (hi1 : 1 ≤ i) (hik : i ≤ k) (hkj : k < j) (hjm : j ≤ m) :
    tau gen i j = Grp.mul (tau gen i k) (tau gen (k + 1) j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hkj' : k = j
    · subst hkj'
      rw [tau_step gen hi1 hik hjm, tau_self gen (by omega) hjm]
      rfl
    · have hkj1 : k < j := by omega
      rw [tau_step gen hi1 (by omega) hjm, tau_step gen (by omega) (by omega) hjm]
      rw [ih hkj1 (by omega), Grp.mul_assoc]

/-- The subgroup <tau_{i,j} | 1 <= i <= j <= m; i-1, j in I> of Pellicer (2012) eq. (2.5). -/
def polySubgroup {G : Type} [Grp G] {m : Nat} (gen : Fin m → G) (I : Int → Prop) : Subgroup G :=
  generated (fun g => ∃ i j : Nat, 1 ≤ i ∧ i ≤ j ∧ j ≤ m ∧
    I ((i - 1 : Nat) : Int) ∧ I (j : Int) ∧ g = tau gen i j)

def fullSubgroup {G : Type} [Grp G] {m : Nat} (gen : Fin m → G) : Subgroup G :=
  polySubgroup gen (fun _ => True)

theorem gen_mem_polySubgroup {G : Type} [Grp G] {m : Nat} (gen : Fin m → G)
    {I : Int → Prop} (k : Fin m)
    (h0 : I (k.val : Int)) (h1 : I ((k.val + 1 : Nat) : Int)) :
    (polySubgroup gen I).mem (gen k) := by
  apply GenMem.base
  refine ⟨k.val + 1, k.val + 1, by omega, Nat.le_refl _, by omega, h0, h1, ?_⟩
  rw [tau_self gen (by omega) (by omega)]
  rfl

theorem gen_mem_full {G : Type} [Grp G] {m : Nat} (gen : Fin m → G) (k : Fin m) :
    (fullSubgroup gen).mem (gen k) :=
  gen_mem_polySubgroup gen k trivial trivial

theorem polySubgroup_mono {G : Type} [Grp G] {m : Nat} (gen : Fin m → G)
    {I J : Int → Prop} (h : ∀ k, I k → J k) {g : G}
    (hg : (polySubgroup gen I).mem g) : (polySubgroup gen J).mem g := by
  apply generated_mono _ hg
  rintro x ⟨i, j, h1, h2, h3, hi, hj, rfl⟩
  exact ⟨i, j, h1, h2, h3, h _ hi, h _ hj, rfl⟩

/-- Complete formalization of a chiral flat abstract d-polytope (Pellicer 2012, Sections 2 & 7). -/
structure IsChiralFlatPolytope (d : Nat) (hd : d ≥ 3) (G : Type) [Grp G]
    (gen : Fin (d - 1) → G) : Prop where
  /-- Every Schlafli entry p_i >= 3 (Pellicer 2012, p. 334). -/
  orders_ge_3 : ∀ i : Fin (d - 1), gen i ≠ Grp.one ∧ Grp.mul (gen i) (gen i) ≠ Grp.one
  /-- Half-turn relations (2.4): (sigma_i ... sigma_j)^2 = 1 for all 1 <= i < j <= d - 1. -/
  rel_2_4 : ∀ i j : Nat, 1 ≤ i → i < j → j ≤ d - 1 →
    Grp.mul (tau gen i j) (tau gen i j) = Grp.one
  /-- Intersection condition (2.5) for all I, J <= {-1, ..., d}. -/
  inter_2_5 : ∀ (I J : Int → Prop) (g : G),
    (polySubgroup gen I).mem g ∧ (polySubgroup gen J).mem g ↔
      (polySubgroup gen (fun k => I k ∧ J k)).mem g
  /-- Chirality (2.6): no automorphism eta of Gamma = <gen> satisfies (2.6). -/
  chiral_2_6 : ¬ ∃ (η : Hom { x : G // (fullSubgroup gen).mem x }
                            { x : G // (fullSubgroup gen).mem x }),
    let s1 : { x : G // (fullSubgroup gen).mem x } := ⟨gen ⟨0, by omega⟩, gen_mem_full gen ⟨0, by omega⟩⟩
    let s2 : { x : G // (fullSubgroup gen).mem x } := ⟨gen ⟨1, by omega⟩, gen_mem_full gen ⟨1, by omega⟩⟩
    η.toFun s1 = Grp.inv s1 ∧
    η.toFun s2 = Grp.mul (Grp.mul s1 s1) s2 ∧
    ∀ (i : Fin (d - 1)), i.val ≥ 2 →
      η.toFun ⟨gen i, gen_mem_full gen i⟩ = ⟨gen i, gen_mem_full gen i⟩
  /-- Combinatorial flatness: Gamma = G_{d-1} * G_0 (every facet contains every vertex). -/
  flat : ∀ g : G, (fullSubgroup gen).mem g →
    ∃ f v : G,
      (polySubgroup gen (fun k => 0 ≤ k ∧ k ≤ ((d - 2 : Nat) : Int))).mem f ∧
      (polySubgroup gen (fun k => 1 ≤ k ∧ k ≤ ((d - 1 : Nat) : Int))).mem v ∧
      g = Grp.mul f v

-- ============================================================================
-- Section 2B: General Polytope Lemmas (Pellicer Lemmas 2.1-2.2 & SW Prop. 7)
-- ============================================================================

section PolyLemmas
variable {G : Type} [Grp G] {m : Nat} (gen : Fin m → G)

def Rel24 : Prop :=
  ∀ i j : Nat, 1 ≤ i → i < j → j ≤ m → Grp.mul (tau gen i j) (tau gen i j) = Grp.one

def Inter25 : Prop :=
  ∀ (I J : Int → Prop) (g : G),
    (polySubgroup gen I).mem g ∧ (polySubgroup gen J).mem g ↔
      (polySubgroup gen (fun k => I k ∧ J k)).mem g

theorem inter25_iff :
    Inter25 gen ↔
    ∀ (I J : Int → Prop) (g : G),
      (polySubgroup gen I).mem g → (polySubgroup gen J).mem g →
        (polySubgroup gen (fun k => I k ∧ J k)).mem g := by
  constructor
  · intro h I J g hi hj; exact (h I J g).mp ⟨hi, hj⟩
  · intro h I J g
    constructor
    · rintro ⟨hi, hj⟩; exact h I J g hi hj
    · intro hij
      exact ⟨polySubgroup_mono gen (fun _ hk => hk.1) hij,
             polySubgroup_mono gen (fun _ hk => hk.2) hij⟩

/-- Helper: tau_{i,j} = (tau_{i,k})^{-1} * ... when rel24 holds. -/
theorem tau_inv_of_lt (hr : Rel24 gen) {i j : Nat} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) :
    Grp.inv (tau gen i j) = tau gen i j :=
  inv_eq_self_of_sq_eq_one (hr i j hi hij hj)

/-- Pellicer (2012) Lemma 2.1: sigma_i and sigma_j commute whenever j >= i + 3. -/
theorem lemma_2_1 (hr : Rel24 gen) {i j : Nat}
    (hi : 1 ≤ i) (hij : i + 3 ≤ j) (hj : j ≤ m) :
    Grp.mul (tau gen i i) (tau gen j j) = Grp.mul (tau gen j j) (tau gen i i) := by
  -- Prove tau_i * (tau_j)^{-1} = (tau_j)^{-1} * tau_i, then cancel/invert.
  have h1 : Grp.mul (tau gen i i) (Grp.inv (tau gen j j)) =
            Grp.mul (Grp.inv (tau gen j j)) (tau gen i i) := by
    have h_mid : tau gen (i + 1) j = Grp.mul (tau gen (i + 1) (j - 1)) (tau gen j j) := by
      have := tau_split gen (i := i + 1) (k := j - 1) (j := j) (by omega) (by omega) (by omega) hj
      rw [show j - 1 + 1 = j by omega] at this
      exact this
    have h_inv_j : Grp.inv (tau gen j j) = Grp.mul (tau gen (i + 1) j) (tau gen (i + 1) (j - 1)) := by
      apply inv_eq_of_mul_eq_one
      rw [← Grp.mul_assoc]
      have h_sq1 : Grp.mul (tau gen (i + 1) j) (tau gen (i + 1) j) = Grp.one :=
        hr (i + 1) j (by omega) (by omega) hj
      have h_sq2 : Grp.mul (tau gen (i + 1) (j - 1)) (tau gen (i + 1) (j - 1)) = Grp.one :=
        hr (i + 1) (j - 1) (by omega) (by omega) (by omega)
      have h_step : Grp.mul (tau gen j j) (tau gen (i + 1) j) = tau gen (i + 1) (j - 1) := by
        apply mul_left_cancel (a := tau gen (i + 1) (j - 1))
        rw [← Grp.mul_assoc, ← h_mid, h_sq1, h_sq2]
      rw [h_step, h_sq2]
    have h_full : tau gen i j = Grp.mul (tau gen i i) (tau gen (i + 1) j) :=
      tau_split gen hi (Nat.le_refl _) (by omega) hj
    have h_pre : tau gen i (j - 1) = Grp.mul (tau gen i i) (tau gen (i + 1) (j - 1)) :=
      tau_split gen hi (Nat.le_refl _) (by omega) (by omega)
    have h_full2 : tau gen i j = Grp.mul (tau gen i (j - 1)) (tau gen j j) := by
      have := tau_split gen (i := i) (k := j - 1) (j := j) hi (by omega) (by omega) hj
      rw [show j - 1 + 1 = j by omega] at this
      exact this
    have h_inv_full : Grp.inv (tau gen i j) = tau gen i j := tau_inv_of_lt gen hr hi (by omega) hj
    have h_inv_pre : Grp.inv (tau gen i (j - 1)) = tau gen i (j - 1) :=
      tau_inv_of_lt gen hr hi (by omega) (by omega)
    calc
      Grp.mul (tau gen i i) (Grp.inv (tau gen j j))
        = Grp.mul (tau gen i i) (Grp.mul (tau gen (i + 1) j) (tau gen (i + 1) (j - 1))) := by
            rw [h_inv_j]
      _ = Grp.mul (tau gen i j) (tau gen (i + 1) (j - 1)) := by
            rw [← Grp.mul_assoc, ← h_full]
      _ = Grp.mul (Grp.inv (tau gen i j)) (tau gen (i + 1) (j - 1)) := by
            rw [h_inv_full]
      _ = Grp.mul (Grp.mul (Grp.inv (tau gen j j)) (Grp.inv (tau gen i (j - 1)))) (tau gen (i + 1) (j - 1)) := by
            rw [h_full2, mul_inv_rev]
      _ = Grp.mul (Grp.inv (tau gen j j)) (Grp.mul (tau gen i (j - 1)) (tau gen (i + 1) (j - 1))) := by
            rw [h_inv_pre, Grp.mul_assoc]
      _ = Grp.mul (Grp.inv (tau gen j j)) (Grp.mul (tau gen i i) (Grp.mul (tau gen (i + 1) (j - 1)) (tau gen (i + 1) (j - 1)))) := by
            rw [h_pre, Grp.mul_assoc]
      _ = Grp.mul (Grp.inv (tau gen j j)) (tau gen i i) := by
            rw [hr (i + 1) (j - 1) (by omega) (by omega) (by omega), Grp.mul_one]
  -- Multiply on left and right by tau gen j j
  have h2 := congrArg (fun x => Grp.mul (tau gen j j) (Grp.mul x (tau gen j j))) h1
  rw [Grp.mul_assoc, Grp.inv_mul_cancel, Grp.mul_one] at h2
  rw [← Grp.mul_assoc (tau gen j j), ← Grp.mul_assoc (tau gen j j),
      Grp.mul_inv_cancel, Grp.one_mul] at h2
  exact h2.symm

/-- Helper: tau_{i, i} commutes with tau_{c, d} when c >= i + 3. -/
theorem tau_self_comm_of_gap (hr : Rel24 gen) {i c d : Nat}
    (hi : 1 ≤ i) (hic : i + 3 ≤ c) (hcd : c ≤ d) (hd : d ≤ m) :
    Grp.mul (tau gen i i) (tau gen c d) = Grp.mul (tau gen c d) (tau gen i i) := by
  induction d with
  | zero => omega
  | succ d ihd =>
    by_cases hcd' : c = d + 1
    · subst hcd'
      exact lemma_2_1 gen hr hi hic hd
    · rw [tau_step gen (by omega) (by omega) hd]
      have hstep : gen ⟨d, by omega⟩ = tau gen (d + 1) (d + 1) :=
        (tau_self gen (i := d + 1) (by omega) hd).symm
      rw [hstep, ← Grp.mul_assoc, ihd (by omega) (by omega), Grp.mul_assoc,
          lemma_2_1 gen hr hi (by omega) hd, ← Grp.mul_assoc]

/-- Generalized commutativity: tau_{a, b} and tau_{c, d} commute whenever c >= b + 3. -/
theorem tau_comm_of_gap (hr : Rel24 gen) {a b c d : Nat}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b + 3 ≤ c) (hcd : c ≤ d) (hd : d ≤ m) :
    Grp.mul (tau gen a b) (tau gen c d) = Grp.mul (tau gen c d) (tau gen a b) := by
  induction b with
  | zero => omega
  | succ b ihb =>
    by_cases hab' : a = b + 1
    · subst hab'
      exact tau_self_comm_of_gap gen hr ha hbc hcd hd
    · rw [tau_step gen ha (by omega) (by omega)]
      have hstep : gen ⟨b, by omega⟩ = tau gen (b + 1) (b + 1) :=
        (tau_self gen (i := b + 1) (by omega) (by omega)).symm
      rw [hstep, Grp.mul_assoc, tau_self_comm_of_gap gen hr (by omega) hbc hcd hd,
          ← Grp.mul_assoc, ihb (by omega) (by omega), Grp.mul_assoc]

/-- Helper: if x and y commute, then x⁻¹ and y commute. -/
theorem inv_comm_left {x y : G} (h : Grp.mul x y = Grp.mul y x) :
    Grp.mul (Grp.inv x) y = Grp.mul y (Grp.inv x) := by
  apply mul_left_cancel (a := x)
  rw [mul_inv_cancel_left, ← Grp.mul_assoc, h, mul_inv_cancel_right]

/-- Helper: if x and y commute, then x and y⁻¹ commute. -/
theorem inv_comm_right {x y : G} (h : Grp.mul x y = Grp.mul y x) :
    Grp.mul x (Grp.inv y) = Grp.mul (Grp.inv y) x :=
  (inv_comm_left h.symm).symm

/-- Any two elements from polySubgroup I1 (I1 <= {..r-1}) and I2 (I2 <= {r+1..}) commute! -/
theorem polySubgroup_comm_of_gap (hr : Rel24 gen) {r : Nat} {I1 I2 : Int → Prop}
    (hI1 : ∀ k, I1 k → k < (r : Int)) (hI2 : ∀ k, I2 k → (r : Int) < k)
    {x y : G} (hx : (polySubgroup gen I1).mem x) (hy : (polySubgroup gen I2).mem y) :
    Grp.mul x y = Grp.mul y x := by
  induction hx with
  | one => rw [Grp.one_mul, Grp.mul_one]
  | mul _ _ ih1 ih2 => rw [Grp.mul_assoc, ih2, ← Grp.mul_assoc, ih1, Grp.mul_assoc]
  | inv _ ih => exact inv_comm_left ih
  | base hx =>
    rcases hx with ⟨a, b, ha, hab, hbm, haI, hbI, rfl⟩
    induction hy with
    | one => rw [Grp.one_mul, Grp.mul_one]
    | mul _ _ ih1 ih2 => rw [← Grp.mul_assoc, ih1, Grp.mul_assoc, ih2, ← Grp.mul_assoc]
    | inv _ ih => exact inv_comm_right ih
    | base hy =>
      rcases hy with ⟨c, d, hc, hcd, hdm, hcI, hdI, rfl⟩
      have hb_lt : b < r := by
        have := hI1 (b : Int) hbI; omega
      have hc_gt : r < c - 1 := by
        have := hI2 ((c - 1 : Nat) : Int) hcI; omega
      exact tau_comm_of_gap gen hr ha hab (by omega) hcd hdm

/-- Pellicer (2012) Lemma 2.2(1) (generalized to any subinterval [a, b] with b >= a + 2):
    tau_{a, b} * sigma_a * tau_{a, b} = sigma_a^{-1}. -/
theorem tau_conj_first (hr : Rel24 gen) {a b : Nat}
    (ha : 1 ≤ a) (hab : a + 2 ≤ b) (hb : b ≤ m) :
    Grp.mul (tau gen a b) (Grp.mul (tau gen a a) (tau gen a b)) = Grp.inv (tau gen a a) := by
  have hsplit : tau gen a b = Grp.mul (tau gen a a) (tau gen (a + 1) b) :=
    tau_split gen ha (Nat.le_refl _) (by omega) hb
  have hsq_ab : Grp.mul (tau gen a b) (tau gen a b) = Grp.one := hr a b ha (by omega) hb
  have hsq_tail : Grp.mul (tau gen (a + 1) b) (tau gen (a + 1) b) = Grp.one :=
    hr (a + 1) b (by omega) (by omega) hb
  have hinv_ab : Grp.inv (tau gen a b) = tau gen a b := inv_eq_self_of_sq_eq_one hsq_ab
  have hinv_tail : Grp.inv (tau gen (a + 1) b) = tau gen (a + 1) b := inv_eq_self_of_sq_eq_one hsq_tail
  have hrev : tau gen a b = Grp.mul (tau gen (a + 1) b) (Grp.inv (tau gen a a)) := by
    rw [← hinv_ab, hsplit, mul_inv_rev, hinv_tail]
  have hprod : Grp.mul (tau gen a b) (tau gen a a) = tau gen (a + 1) b := by
    rw [hrev, inv_mul_cancel_right]
  rw [← Grp.mul_assoc, hprod, hrev, ← Grp.mul_assoc, hsq_tail, Grp.one_mul]

/-- Symmetric version: tau_{a, b} * sigma_b * tau_{a, b} = sigma_b^{-1} whenever b >= a + 2. -/
theorem tau_conj_last (hr : Rel24 gen) {a b : Nat}
    (ha : 1 ≤ a) (hab : a + 2 ≤ b) (hb : b ≤ m) :
    Grp.mul (tau gen a b) (Grp.mul (tau gen b b) (tau gen a b)) = Grp.inv (tau gen b b) := by
  have hsplit : tau gen a b = Grp.mul (tau gen a (b - 1)) (tau gen b b) := by
    have := tau_split gen (i := a) (k := b - 1) (j := b) ha (by omega) (by omega) hb
    rw [show b - 1 + 1 = b by omega] at this
    exact this
  have hsq_ab : Grp.mul (tau gen a b) (tau gen a b) = Grp.one := hr a b ha (by omega) hb
  have hsq_pre : Grp.mul (tau gen a (b - 1)) (tau gen a (b - 1)) = Grp.one :=
    hr a (b - 1) ha (by omega) (by omega)
  have hinv_ab : Grp.inv (tau gen a b) = tau gen a b := inv_eq_self_of_sq_eq_one hsq_ab
  have hinv_pre : Grp.inv (tau gen a (b - 1)) = tau gen a (b - 1) := inv_eq_self_of_sq_eq_one hsq_pre
  have hrev : tau gen a b = Grp.mul (Grp.inv (tau gen b b)) (tau gen a (b - 1)) := by
    rw [← hinv_ab, hsplit, mul_inv_rev, hinv_pre]
  have hprod : Grp.mul (tau gen b b) (tau gen a b) = tau gen a (b - 1) := by
    rw [hrev, mul_inv_cancel_left]
  rw [hprod, hrev, Grp.mul_assoc, hsq_pre, Grp.mul_one]

/-- Prefix conjugation: tau_{a, b} * tau_{a, j} * tau_{a, b} = (tau_{a, j})^{-1}
    for all 1 <= a <= j <= b - 2. -/
theorem tau_conj_prefix (hr : Rel24 gen) {a j b : Nat}
    (ha : 1 ≤ a) (haj : a ≤ j) (hjb : j + 2 ≤ b) (hb : b ≤ m) :
    Grp.mul (tau gen a b) (Grp.mul (tau gen a j) (tau gen a b)) = Grp.inv (tau gen a j) := by
  by_cases h : a = j
  · subst h; exact tau_conj_first gen hr ha hjb hb
  · have hsplit : tau gen a b = Grp.mul (tau gen a j) (tau gen (j + 1) b) :=
      tau_split gen ha haj (by omega) hb
    have hsq_aj : Grp.mul (tau gen a j) (tau gen a j) = Grp.one := hr a j ha (by omega) (by omega)
    have hsq_tail : Grp.mul (tau gen (j + 1) b) (tau gen (j + 1) b) = Grp.one :=
      hr (j + 1) b (by omega) (by omega) hb
    have hsq_ab : Grp.mul (tau gen a b) (tau gen a b) = Grp.one := hr a b ha (by omega) hb
    have hinv_aj : Grp.inv (tau gen a j) = tau gen a j := inv_eq_self_of_sq_eq_one hsq_aj
    have hinv_tail : Grp.inv (tau gen (j + 1) b) = tau gen (j + 1) b := inv_eq_self_of_sq_eq_one hsq_tail
    have hinv_ab : Grp.inv (tau gen a b) = tau gen a b := inv_eq_self_of_sq_eq_one hsq_ab
    have hrev : tau gen a b = Grp.mul (tau gen (j + 1) b) (tau gen a j) := by
      rw [← hinv_ab, hsplit, mul_inv_rev, hinv_aj, hinv_tail]
    have hprod : Grp.mul (tau gen a b) (tau gen a j) = tau gen (j + 1) b := by
      rw [hrev, Grp.mul_assoc, hsq_aj, Grp.mul_one]
    rw [hinv_aj, ← Grp.mul_assoc, hprod, hrev, ← Grp.mul_assoc, hsq_tail, Grp.one_mul]

/-- Suffix conjugation: tau_{a, b} * tau_{c, b} * tau_{a, b} = (tau_{c, b})^{-1}
    for all 1 <= a, a + 2 <= c <= b <= m. -/
theorem tau_conj_suffix (hr : Rel24 gen) {a c b : Nat}
    (ha : 1 ≤ a) (hac : a + 2 ≤ c) (hcb : c ≤ b) (hb : b ≤ m) :
    Grp.mul (tau gen a b) (Grp.mul (tau gen c b) (tau gen a b)) = Grp.inv (tau gen c b) := by
  by_cases h : c = b
  · subst h; exact tau_conj_last gen hr ha hac hb
  · have hsplit : tau gen a b = Grp.mul (tau gen a (c - 1)) (tau gen c b) := by
      have := tau_split gen (i := a) (k := c - 1) (j := b) ha (by omega) (by omega) hb
      rw [show c - 1 + 1 = c by omega] at this
      exact this
    have hsq_pre : Grp.mul (tau gen a (c - 1)) (tau gen a (c - 1)) = Grp.one :=
      hr a (c - 1) ha (by omega) (by omega)
    have hsq_cb : Grp.mul (tau gen c b) (tau gen c b) = Grp.one := hr c b (by omega) (by omega) hb
    have hsq_ab : Grp.mul (tau gen a b) (tau gen a b) = Grp.one := hr a b ha (by omega) hb
    have hinv_pre : Grp.inv (tau gen a (c - 1)) = tau gen a (c - 1) := inv_eq_self_of_sq_eq_one hsq_pre
    have hinv_cb : Grp.inv (tau gen c b) = tau gen c b := inv_eq_self_of_sq_eq_one hsq_cb
    have hinv_ab : Grp.inv (tau gen a b) = tau gen a b := inv_eq_self_of_sq_eq_one hsq_ab
    have hrev : tau gen a b = Grp.mul (tau gen c b) (tau gen a (c - 1)) := by
      rw [← hinv_ab, hsplit, mul_inv_rev, hinv_pre, hinv_cb]
    have hprod : Grp.mul (tau gen c b) (tau gen a b) = tau gen a (c - 1) := by
      rw [hrev, ← Grp.mul_assoc, hsq_cb, Grp.one_mul]
    rw [hinv_cb, hprod, hrev, Grp.mul_assoc, hsq_pre, Grp.mul_one]

/-- Gap Splitting Lemma: if I has a gap at r (0 < r < m, ¬ I r) with a in I_{< r} and b in I_{> r},
    then every g in polySubgroup gen I is either x1 * x2 or x1 * tau_{a+1, b} * x2
    with x1 in polySubgroup gen I_{< r} and x2 in polySubgroup gen I_{> r}. -/
theorem gap_splitting (hr : Rel24 gen) {I : Int → Prop} {r a b : Nat}
    (_hr1 : 1 ≤ r) (hrm : r < m) (hgap : ¬ I (r : Int))
    (ha_lt : a < r) (haI : I (a : Int))
    (hb_gt : r < b) (hbm : b ≤ m) (hbI : I (b : Int)) :
    let I1 : Int → Prop := fun k => I k ∧ k < (r : Int)
    let I2 : Int → Prop := fun k => I k ∧ (r : Int) < k
    ∀ g : G, (polySubgroup gen I).mem g →
      ∃ x1 x2 : G, (polySubgroup gen I1).mem x1 ∧ (polySubgroup gen I2).mem x2 ∧
        (g = Grp.mul x1 x2 ∨ g = Grp.mul (Grp.mul x1 (tau gen (a + 1) b)) x2) := by
  intro I1 I2
  let t := tau gen (a + 1) b
  have ht_sq : Grp.mul t t = Grp.one := hr (a + 1) b (by omega) (by omega) hbm
  have ht_inv : Grp.inv t = t := inv_eq_self_of_sq_eq_one ht_sq
  have hcomm : ∀ {x y : G}, (polySubgroup gen I1).mem x → (polySubgroup gen I2).mem y →
      Grp.mul x y = Grp.mul y x :=
    polySubgroup_comm_of_gap gen hr (fun _ h => h.2) (fun _ h => h.2)
  have hnorm1 : ∀ {x : G}, (polySubgroup gen I1).mem x →
      (polySubgroup gen I1).mem (Grp.mul t (Grp.mul x t)) := by
    intro x hx
    induction hx with
    | one => rw [Grp.one_mul, ht_sq]; exact GenMem.one
    | @mul x1 x2 _ _ ih1 ih2 =>
      have h : Grp.mul t (Grp.mul (Grp.mul x1 x2) t) =
               Grp.mul (Grp.mul t (Grp.mul x1 t)) (Grp.mul t (Grp.mul x2 t)) := by
        simp only [Grp.mul_assoc]
        rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
      rw [h]; exact GenMem.mul ih1 ih2
    | @inv x1 _ ih =>
      have h : Grp.mul t (Grp.mul (Grp.inv x1) t) = Grp.inv (Grp.mul t (Grp.mul x1 t)) := by
        rw [mul_inv_rev, mul_inv_rev, ht_inv, Grp.mul_assoc]
      rw [h]; exact GenMem.inv ih
    | base hx =>
      rcases hx with ⟨i, j, hi, hij, hjm, hiI, hjI, rfl⟩
      have haI1 : I1 (a : Int) := ⟨haI, by omega⟩
      have hj_lt : j < r := by have := hjI.2; omega
      have hi_lt : i - 1 < r := by have := hiI.2; omega
      have h_end_a : ∀ {u : Nat}, 1 ≤ u → u ≤ a →
          Grp.mul t (Grp.mul (tau gen u a) t) = Grp.inv (tau gen u a) := by
        intro u hu hua
        have hsp : tau gen u b = Grp.mul (tau gen u a) t := tau_split gen hu hua (by omega) hbm
        have hsq : Grp.mul (tau gen u b) (tau gen u b) = Grp.one := hr u b hu (by omega) hbm
        apply eq_inv_of_mul_eq_one
        rw [← Grp.mul_assoc, ← hsp, hsq]
      by_cases h1 : a < i - 1
      · have hsp := tau_split gen (i := a + 1) (k := i - 1) (j := j) (by omega) (by omega) (by omega) hjm
        rw [show i - 1 + 1 = i by omega] at hsp
        have heq : tau gen i j = Grp.mul (Grp.inv (tau gen (a + 1) (i - 1))) (tau gen (a + 1) j) := by
          rw [hsp, inv_mul_cancel_left]
        have hc1 : Grp.mul t (Grp.mul (tau gen (a + 1) (i - 1)) t) = Grp.inv (tau gen (a + 1) (i - 1)) :=
          tau_conj_prefix gen hr (by omega) (by omega) (by omega) hbm
        have hc1' : Grp.mul t (Grp.mul (Grp.inv (tau gen (a + 1) (i - 1))) t) = tau gen (a + 1) (i - 1) := by
          have := congrArg Grp.inv hc1
          rw [mul_inv_rev, mul_inv_rev, ht_inv, inv_inv, Grp.mul_assoc] at this
          exact this
        have hc2 : Grp.mul t (Grp.mul (tau gen (a + 1) j) t) = Grp.inv (tau gen (a + 1) j) :=
          tau_conj_prefix gen hr (by omega) (by omega) (by omega) hbm
        have hm1 : (polySubgroup gen I1).mem (tau gen (a + 1) (i - 1)) :=
          GenMem.base ⟨a + 1, i - 1, by omega, by omega, by omega, haI1, hiI, rfl⟩
        have hm2 : (polySubgroup gen I1).mem (tau gen (a + 1) j) :=
          GenMem.base ⟨a + 1, j, by omega, by omega, hjm, haI1, hjI, rfl⟩
        have hconj : Grp.mul t (Grp.mul (tau gen i j) t) =
                     Grp.mul (Grp.mul t (Grp.mul (Grp.inv (tau gen (a + 1) (i - 1))) t))
                             (Grp.mul t (Grp.mul (tau gen (a + 1) j) t)) := by
          rw [heq]; simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
        rw [hconj, hc1', hc2]
        exact GenMem.mul hm1 (GenMem.inv hm2)
      · by_cases h2 : i - 1 = a
        · have hi_eq : i = a + 1 := by omega
          subst hi_eq
          rw [tau_conj_prefix gen hr (by omega) hij (by omega) hbm]
          exact GenMem.inv (GenMem.base ⟨a + 1, j, by omega, hij, hjm, haI1, hjI, rfl⟩)
        · by_cases h3 : j = a
          · rw [h3, h_end_a hi (by omega)]
            exact GenMem.inv (GenMem.base ⟨i, a, hi, by omega, by omega, hiI, haI1, rfl⟩)
          · by_cases h4 : j < a
            · have hsp := tau_split gen (i := i) (k := j) (j := a) hi hij h4 (by omega)
              have heq : tau gen i j = Grp.mul (tau gen i a) (Grp.inv (tau gen (j + 1) a)) := by
                rw [hsp, mul_inv_cancel_right]
              have hc1 := h_end_a hi (by omega)
              have hc2 := h_end_a (u := j + 1) (by omega) (by omega)
              have hc2' : Grp.mul t (Grp.mul (Grp.inv (tau gen (j + 1) a)) t) = tau gen (j + 1) a := by
                have := congrArg Grp.inv hc2
                rw [mul_inv_rev, mul_inv_rev, ht_inv, inv_inv, Grp.mul_assoc] at this
                exact this
              have hm1 : (polySubgroup gen I1).mem (tau gen i a) :=
                GenMem.base ⟨i, a, hi, by omega, by omega, hiI, haI1, rfl⟩
              have hm2 : (polySubgroup gen I1).mem (tau gen (j + 1) a) :=
                GenMem.base ⟨j + 1, a, by omega, by omega, by omega, hjI, haI1, rfl⟩
              have hconj : Grp.mul t (Grp.mul (tau gen i j) t) =
                           Grp.mul (Grp.mul t (Grp.mul (tau gen i a) t))
                                   (Grp.mul t (Grp.mul (Grp.inv (tau gen (j + 1) a)) t)) := by
                rw [heq]; simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
              rw [hconj, hc1, hc2']
              exact GenMem.mul (GenMem.inv hm1) hm2
            · have hsp := tau_split gen (i := i) (k := a) (j := j) hi (by omega) (by omega) hjm
              have hc1 := h_end_a hi (by omega)
              have hc2 := tau_conj_prefix gen hr (a := a + 1) (j := j) (b := b) (by omega) (by omega) (by omega) hbm
              have hm1 : (polySubgroup gen I1).mem (tau gen i a) :=
                GenMem.base ⟨i, a, hi, by omega, by omega, hiI, haI1, rfl⟩
              have hm2 : (polySubgroup gen I1).mem (tau gen (a + 1) j) :=
                GenMem.base ⟨a + 1, j, by omega, by omega, hjm, haI1, hjI, rfl⟩
              have hconj : Grp.mul t (Grp.mul (tau gen i j) t) =
                           Grp.mul (Grp.mul t (Grp.mul (tau gen i a) t))
                                   (Grp.mul t (Grp.mul (tau gen (a + 1) j) t)) := by
                rw [hsp]; simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
              rw [hconj, hc1, hc2]
              exact GenMem.mul (GenMem.inv hm1) (GenMem.inv hm2)
  have hnorm2 : ∀ {y : G}, (polySubgroup gen I2).mem y →
      (polySubgroup gen I2).mem (Grp.mul t (Grp.mul y t)) := by
    intro y hy
    induction hy with
    | one => rw [Grp.one_mul, ht_sq]; exact GenMem.one
    | @mul x1 x2 _ _ ih1 ih2 =>
      have h : Grp.mul t (Grp.mul (Grp.mul x1 x2) t) =
               Grp.mul (Grp.mul t (Grp.mul x1 t)) (Grp.mul t (Grp.mul x2 t)) := by
        simp only [Grp.mul_assoc]
        rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
      rw [h]; exact GenMem.mul ih1 ih2
    | @inv x1 _ ih =>
      have h : Grp.mul t (Grp.mul (Grp.inv x1) t) = Grp.inv (Grp.mul t (Grp.mul x1 t)) := by
        rw [mul_inv_rev, mul_inv_rev, ht_inv, Grp.mul_assoc]
      rw [h]; exact GenMem.inv ih
    | base hy =>
      rcases hy with ⟨c, d, hc, hcd, hdm, hcI, hdI, rfl⟩
      have hbI2 : I2 (b : Int) := ⟨hbI, by omega⟩
      have hc_gt : r < c - 1 := by have := hcI.2; omega
      have hd_gt : r < d := by have := hdI.2; omega
      have h_start_b : ∀ {v : Nat}, b < v → v ≤ m →
          Grp.mul t (Grp.mul (tau gen (b + 1) v) t) = Grp.inv (tau gen (b + 1) v) := by
        intro v hbv hvm
        have hsp : tau gen (a + 1) v = Grp.mul t (tau gen (b + 1) v) :=
          tau_split gen (by omega) (by omega) hbv hvm
        have hsq : Grp.mul (tau gen (a + 1) v) (tau gen (a + 1) v) = Grp.one :=
          hr (a + 1) v (by omega) (by omega) hvm
        apply eq_inv_of_mul_eq_one
        apply mul_left_cancel (a := t)
        rw [Grp.mul_one, ← Grp.mul_assoc, ← hsp, ← Grp.mul_assoc t, ← hsp,
            ← Grp.mul_assoc, hsq, Grp.one_mul]
      by_cases h1 : d < b
      · have hsp := tau_split gen (i := c) (k := d) (j := b) hc hcd h1 hbm
        have heq : tau gen c d = Grp.mul (tau gen c b) (Grp.inv (tau gen (d + 1) b)) := by
          rw [hsp, mul_inv_cancel_right]
        have hc1 := tau_conj_suffix gen hr (a := a + 1) (c := c) (b := b) (by omega) (by omega) (by omega) hbm
        have hc2 := tau_conj_suffix gen hr (a := a + 1) (c := d + 1) (b := b) (by omega) (by omega) (by omega) hbm
        have hc2' : Grp.mul t (Grp.mul (Grp.inv (tau gen (d + 1) b)) t) = tau gen (d + 1) b := by
          have := congrArg Grp.inv hc2
          rw [mul_inv_rev, mul_inv_rev, ht_inv, inv_inv, Grp.mul_assoc] at this
          exact this
        have hm1 : (polySubgroup gen I2).mem (tau gen c b) :=
          GenMem.base ⟨c, b, hc, by omega, hbm, hcI, hbI2, rfl⟩
        have hm2 : (polySubgroup gen I2).mem (tau gen (d + 1) b) :=
          GenMem.base ⟨d + 1, b, by omega, by omega, hbm, hdI, hbI2, rfl⟩
        have hconj : Grp.mul t (Grp.mul (tau gen c d) t) =
                     Grp.mul (Grp.mul t (Grp.mul (tau gen c b) t))
                             (Grp.mul t (Grp.mul (Grp.inv (tau gen (d + 1) b)) t)) := by
          rw [heq]; simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
        rw [hconj, hc1, hc2']
        exact GenMem.mul (GenMem.inv hm1) hm2
      · by_cases h2 : d = b
        · rw [h2, tau_conj_suffix gen hr (a := a + 1) (c := c) (b := b) (by omega) (by omega) (by omega) hbm]
          exact GenMem.inv (GenMem.base ⟨c, b, hc, by omega, hbm, hcI, hbI2, rfl⟩)
        · by_cases h3 : c - 1 = b
          · have hc_eq : c = b + 1 := by omega
            subst hc_eq
            rw [h_start_b (by omega) hdm]
            exact GenMem.inv (GenMem.base ⟨b + 1, d, by omega, hcd, hdm, hbI2, hdI, rfl⟩)
          · by_cases h4 : c - 1 < b
            · have hsp := tau_split gen (i := c) (k := b) (j := d) hc (by omega) (by omega) hdm
              have hc1 := tau_conj_suffix gen hr (a := a + 1) (c := c) (b := b) (by omega) (by omega) (by omega) hbm
              have hc2 := h_start_b (by omega) hdm
              have hm1 : (polySubgroup gen I2).mem (tau gen c b) :=
                GenMem.base ⟨c, b, hc, by omega, hbm, hcI, hbI2, rfl⟩
              have hm2 : (polySubgroup gen I2).mem (tau gen (b + 1) d) :=
                GenMem.base ⟨b + 1, d, by omega, by omega, hdm, hbI2, hdI, rfl⟩
              have hconj : Grp.mul t (Grp.mul (tau gen c d) t) =
                           Grp.mul (Grp.mul t (Grp.mul (tau gen c b) t))
                                   (Grp.mul t (Grp.mul (tau gen (b + 1) d) t)) := by
                rw [hsp]; simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
              rw [hconj, hc1, hc2]
              exact GenMem.mul (GenMem.inv hm1) (GenMem.inv hm2)
            · have hsp := tau_split gen (i := b + 1) (k := c - 1) (j := d) (by omega) (by omega) (by omega) hdm
              rw [show c - 1 + 1 = c by omega] at hsp
              have heq : tau gen c d = Grp.mul (Grp.inv (tau gen (b + 1) (c - 1))) (tau gen (b + 1) d) := by
                rw [hsp, inv_mul_cancel_left]
              have hc1 := h_start_b (v := c - 1) (by omega) (by omega)
              have hc1' : Grp.mul t (Grp.mul (Grp.inv (tau gen (b + 1) (c - 1))) t) = tau gen (b + 1) (c - 1) := by
                have := congrArg Grp.inv hc1
                rw [mul_inv_rev, mul_inv_rev, ht_inv, inv_inv, Grp.mul_assoc] at this
                exact this
              have hc2 := h_start_b (by omega) hdm
              have hm1 : (polySubgroup gen I2).mem (tau gen (b + 1) (c - 1)) :=
                GenMem.base ⟨b + 1, c - 1, by omega, by omega, by omega, hbI2, hcI, rfl⟩
              have hm2 : (polySubgroup gen I2).mem (tau gen (b + 1) d) :=
                GenMem.base ⟨b + 1, d, by omega, by omega, hdm, hbI2, hdI, rfl⟩
              have hconj : Grp.mul t (Grp.mul (tau gen c d) t) =
                           Grp.mul (Grp.mul t (Grp.mul (Grp.inv (tau gen (b + 1) (c - 1))) t))
                                   (Grp.mul t (Grp.mul (tau gen (b + 1) d) t)) := by
                rw [heq]; simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
              rw [hconj, hc1', hc2]
              exact GenMem.mul hm1 (GenMem.inv hm2)
  let S : Subgroup G := {
    mem := fun g => ∃ x1 x2 : G, (polySubgroup gen I1).mem x1 ∧ (polySubgroup gen I2).mem x2 ∧
      (g = Grp.mul x1 x2 ∨ g = Grp.mul (Grp.mul x1 t) x2)
    one_mem := ⟨Grp.one, Grp.one, GenMem.one, GenMem.one, Or.inl (Grp.one_mul Grp.one).symm⟩
    mul_mem := by
      rintro g1 g2 ⟨x1, x2, hx1, hx2, hg1⟩ ⟨y1, y2, hy1, hy2, hg2⟩
      rcases hg1 with rfl | rfl <;> rcases hg2 with rfl | rfl
      · refine ⟨Grp.mul x1 y1, Grp.mul x2 y2, GenMem.mul hx1 hy1, GenMem.mul hx2 hy2, Or.inl ?_⟩
        rw [Grp.mul_assoc, ← Grp.mul_assoc x2 y1, ← hcomm hy1 hx2, Grp.mul_assoc, ← Grp.mul_assoc]
      · refine ⟨Grp.mul x1 y1, Grp.mul (Grp.mul t (Grp.mul x2 t)) y2,
                GenMem.mul hx1 hy1, GenMem.mul (hnorm2 hx2) hy2, Or.inr ?_⟩
        have h1 : Grp.mul x2 (Grp.mul y1 t) = Grp.mul (Grp.mul y1 t) (Grp.mul t (Grp.mul x2 t)) := by
          rw [← Grp.mul_assoc, ← hcomm hy1 hx2, Grp.mul_assoc, Grp.mul_assoc, ← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
        calc
          Grp.mul (Grp.mul x1 x2) (Grp.mul (Grp.mul y1 t) y2)
            = Grp.mul x1 (Grp.mul (Grp.mul x2 (Grp.mul y1 t)) y2) := by simp only [Grp.mul_assoc]
          _ = Grp.mul x1 (Grp.mul (Grp.mul (Grp.mul y1 t) (Grp.mul t (Grp.mul x2 t))) y2) := by rw [h1]
          _ = Grp.mul (Grp.mul (Grp.mul x1 y1) t) (Grp.mul (Grp.mul t (Grp.mul x2 t)) y2) := by simp only [Grp.mul_assoc]
      · refine ⟨Grp.mul x1 (Grp.mul t (Grp.mul y1 t)), Grp.mul x2 y2,
                GenMem.mul hx1 (hnorm1 hy1), GenMem.mul hx2 hy2, Or.inr ?_⟩
        have h1 : Grp.mul (Grp.mul t x2) y1 = Grp.mul (Grp.mul (Grp.mul t (Grp.mul y1 t)) t) x2 := by
          rw [Grp.mul_assoc, ← hcomm hy1 hx2, ← Grp.mul_assoc]
          simp only [Grp.mul_assoc]
          rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
        calc
          Grp.mul (Grp.mul (Grp.mul x1 t) x2) (Grp.mul y1 y2)
            = Grp.mul x1 (Grp.mul (Grp.mul (Grp.mul t x2) y1) y2) := by simp only [Grp.mul_assoc]
          _ = Grp.mul x1 (Grp.mul (Grp.mul (Grp.mul (Grp.mul t (Grp.mul y1 t)) t) x2) y2) := by rw [h1]
          _ = Grp.mul (Grp.mul (Grp.mul x1 (Grp.mul t (Grp.mul y1 t))) t) (Grp.mul x2 y2) := by simp only [Grp.mul_assoc]
      · refine ⟨Grp.mul x1 (Grp.mul t (Grp.mul y1 t)), Grp.mul (Grp.mul t (Grp.mul x2 t)) y2,
                GenMem.mul hx1 (hnorm1 hy1), GenMem.mul (hnorm2 hx2) hy2, Or.inl ?_⟩
        calc
          Grp.mul (Grp.mul (Grp.mul x1 t) x2) (Grp.mul (Grp.mul y1 t) y2)
            = Grp.mul x1 (Grp.mul t (Grp.mul (Grp.mul x2 y1) (Grp.mul t y2))) := by simp only [Grp.mul_assoc]
          _ = Grp.mul x1 (Grp.mul t (Grp.mul (Grp.mul y1 x2) (Grp.mul t y2))) := by rw [← hcomm hy1 hx2]
          _ = Grp.mul x1 (Grp.mul t (Grp.mul y1 (Grp.mul (Grp.mul t t) (Grp.mul x2 (Grp.mul t y2))))) := by
                rw [ht_sq, Grp.one_mul]; simp only [Grp.mul_assoc]
          _ = Grp.mul (Grp.mul x1 (Grp.mul t (Grp.mul y1 t))) (Grp.mul (Grp.mul t (Grp.mul x2 t)) y2) := by
                simp only [Grp.mul_assoc]
    inv_mem := by
      rintro g ⟨x1, x2, hx1, hx2, hg⟩
      rcases hg with rfl | rfl
      · refine ⟨Grp.inv x1, Grp.inv x2, GenMem.inv hx1, GenMem.inv hx2, Or.inl ?_⟩
        rw [mul_inv_rev, ← hcomm (GenMem.inv hx1) (GenMem.inv hx2)]
      · refine ⟨Grp.mul t (Grp.mul (Grp.inv x1) t), Grp.mul t (Grp.mul (Grp.inv x2) t),
                hnorm1 (GenMem.inv hx1), hnorm2 (GenMem.inv hx2), Or.inr ?_⟩
        rw [mul_inv_rev, mul_inv_rev, ht_inv]
        calc
          Grp.mul (Grp.inv x2) (Grp.mul t (Grp.inv x1))
            = Grp.mul (Grp.mul t (Grp.mul t (Grp.mul (Grp.inv x2) t))) (Grp.inv x1) := by
                simp only [Grp.mul_assoc]
                rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
          _ = Grp.mul t (Grp.mul (Grp.inv x1) (Grp.mul t (Grp.mul (Grp.inv x2) t))) := by
                rw [Grp.mul_assoc, ← hcomm (GenMem.inv hx1) (hnorm2 (GenMem.inv hx2))]
          _ = Grp.mul (Grp.mul (Grp.mul t (Grp.mul (Grp.inv x1) t)) t) (Grp.mul t (Grp.mul (Grp.inv x2) t)) := by
                simp only [Grp.mul_assoc]
                rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
  }
  intro g hg
  apply generated_le (H := S) _ hg
  rintro x ⟨i, j, hi, hij, hjm, hiI, hjI, rfl⟩
  have hi_ne : i - 1 ≠ r := fun h => hgap (h ▸ hiI)
  have hj_ne : j ≠ r := fun h => hgap (h ▸ hjI)
  by_cases hj_lt : j < r
  · exact ⟨tau gen i j, Grp.one,
      GenMem.base ⟨i, j, hi, hij, hjm, ⟨hiI, by omega⟩, ⟨hjI, by omega⟩, rfl⟩,
      GenMem.one, Or.inl (Grp.mul_one _).symm⟩
  · by_cases hi_gt : r < i - 1
    · exact ⟨Grp.one, tau gen i j, GenMem.one,
        GenMem.base ⟨i, j, hi, hij, hjm, ⟨hiI, by omega⟩, ⟨hjI, by omega⟩, rfl⟩,
        Or.inl (Grp.one_mul _).symm⟩
    · have haI1 : I1 (a : Int) := ⟨haI, by omega⟩
      have hbI2 : I2 (b : Int) := ⟨hbI, by omega⟩
      have h_ib : ∃ x1 : G, (polySubgroup gen I1).mem x1 ∧ tau gen i b = Grp.mul x1 t := by
        by_cases hia : i - 1 = a
        · refine ⟨Grp.one, GenMem.one, ?_⟩
          rw [Grp.one_mul, show i = a + 1 by omega]
        · by_cases hlt : i - 1 < a
          · refine ⟨tau gen i a, GenMem.base ⟨i, a, hi, by omega, by omega, ⟨hiI, by omega⟩, haI1, rfl⟩, ?_⟩
            exact tau_split gen hi (by omega) (by omega) hbm
          · refine ⟨Grp.inv (tau gen (a + 1) (i - 1)),
                    GenMem.inv (GenMem.base ⟨a + 1, i - 1, by omega, by omega, by omega, haI1, ⟨hiI, by omega⟩, rfl⟩), ?_⟩
            have hsp : t = Grp.mul (tau gen (a + 1) (i - 1)) (tau gen i b) := by
              have := tau_split gen (i := a + 1) (k := i - 1) (j := b) (by omega) (by omega) (by omega) hbm
              rw [show i - 1 + 1 = i by omega] at this
              exact this
            rw [hsp, inv_mul_cancel_left]
      have h_ij : ∃ x2 : G, (polySubgroup gen I2).mem x2 ∧ tau gen i j = Grp.mul (tau gen i b) x2 := by
        by_cases hjb : j = b
        · subst hjb; exact ⟨Grp.one, GenMem.one, (Grp.mul_one _).symm⟩
        · by_cases hlt : j < b
          · refine ⟨Grp.inv (tau gen (j + 1) b),
                    GenMem.inv (GenMem.base ⟨j + 1, b, by omega, by omega, hbm, ⟨hjI, by omega⟩, hbI2, rfl⟩), ?_⟩
            have hsp := tau_split gen hi (by omega) hlt hbm
            rw [hsp, mul_inv_cancel_right]
          · refine ⟨tau gen (b + 1) j,
                    GenMem.base ⟨b + 1, j, by omega, by omega, hjm, hbI2, ⟨hjI, by omega⟩, rfl⟩, ?_⟩
            exact tau_split gen hi (by omega) (by omega) hjm
      rcases h_ib with ⟨x1, hx1, h1⟩
      rcases h_ij with ⟨x2, hx2, h2⟩
      exact ⟨x1, x2, hx1, hx2, Or.inr (by rw [h2, h1])⟩

/-- Helper: polySubgroup on a singleton {k} is trivial. -/
theorem polySubgroup_singleton {I : Int → Prop} {k : Int} (hI : ∀ x, I x → x = k)
    {g : G} (hg : (polySubgroup gen I).mem g) : g = Grp.one := by
  induction hg with
  | one => rfl
  | mul _ _ ih1 ih2 => rw [ih1, ih2, Grp.one_mul]
  | inv _ ih => rw [ih, inv_one]
  | base hb =>
    rcases hb with ⟨i, j, hi, hij, _, hiI, hjI, rfl⟩
    have h1 := hI _ hiI
    have h2 := hI _ hjI
    omega

/-- Helper: polySubgroup depends only on I restricted to {0, ..., m}. -/
theorem polySubgroup_congr {I J : Int → Prop}
    (h : ∀ k : Nat, k ≤ m → (I (k : Int) ↔ J (k : Int)))
    {g : G} : (polySubgroup gen I).mem g ↔ (polySubgroup gen J).mem g := by
  constructor
  · intro hg
    apply generated_mono _ hg
    rintro x ⟨i, j, h1, h2, h3, hi, hj, rfl⟩
    exact ⟨i, j, h1, h2, h3, (h (i - 1) (by omega)).mp hi, (h j h3).mp hj, rfl⟩
  · intro hg
    apply generated_mono _ hg
    rintro x ⟨i, j, h1, h2, h3, hi, hj, rfl⟩
    exact ⟨i, j, h1, h2, h3, (h (i - 1) (by omega)).mpr hi, (h j h3).mpr hj, rfl⟩

/-- Classical existence of a gap in a proper subset of {0, ..., m} containing 0 and m. -/
theorem exists_gap_of_not_all {I : Int → Prop} (h : ¬ ∀ k : Nat, k ≤ m → I (k : Int))
    (h0 : I (0 : Int)) (hmI : I (m : Int)) :
    ∃ r : Nat, 1 ≤ r ∧ r < m ∧ ¬ I (r : Int) := by
  apply Classical.byContradiction
  intro hno
  apply h
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0; exact h0
  · by_cases hkm : k = m
    · subst hkm; exact hmI
    · apply Classical.byContradiction
      intro hnk
      exact hno ⟨k, by omega, by omega, hnk⟩

/-- Helper: tau_{1, m} normalizes polySubgroup gen I whenever 0 in I and I <= {0..r-1} with r < m. -/
theorem tau_one_m_conj_left (hr : Rel24 gen) {I : Int → Prop} {r : Nat}
    (hm : 2 ≤ m) (hrm : r < m) (hI0 : I (0 : Int)) (hIr : ∀ k, I k → k < (r : Int))
    {x : G} (hx : (polySubgroup gen I).mem x) :
    (polySubgroup gen I).mem (Grp.mul (tau gen 1 m) (Grp.mul x (tau gen 1 m))) := by
  let t := tau gen 1 m
  have ht_sq : Grp.mul t t = Grp.one := hr 1 m (Nat.le_refl 1) (by omega) (Nat.le_refl m)
  have ht_inv : Grp.inv t = t := inv_eq_self_of_sq_eq_one ht_sq
  induction hx with
  | one => rw [Grp.one_mul, ht_sq]; exact GenMem.one
  | @mul x1 x2 _ _ ih1 ih2 =>
    have h : Grp.mul t (Grp.mul (Grp.mul x1 x2) t) =
             Grp.mul (Grp.mul t (Grp.mul x1 t)) (Grp.mul t (Grp.mul x2 t)) := by
      simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
    rw [h]; exact GenMem.mul ih1 ih2
  | @inv x1 _ ih =>
    have h : Grp.mul t (Grp.mul (Grp.inv x1) t) = Grp.inv (Grp.mul t (Grp.mul x1 t)) := by
      rw [mul_inv_rev, mul_inv_rev, ht_inv, Grp.mul_assoc]
    rw [h]; exact GenMem.inv ih
  | base hx =>
    rcases hx with ⟨i, j, hi, hij, hjm, hiI, hjI, rfl⟩
    have hj_lt : j < r := by have := hIr (j : Int) hjI; omega
    by_cases h1 : i = 1
    · subst h1
      rw [tau_conj_prefix gen hr (Nat.le_refl 1) hij (by omega) (Nat.le_refl m)]
      exact GenMem.inv (GenMem.base ⟨1, j, Nat.le_refl 1, hij, hjm, hI0, hjI, rfl⟩)
    · have hsp := tau_split gen (i := 1) (k := i - 1) (j := j) (Nat.le_refl 1) (by omega) (by omega) hjm
      rw [show i - 1 + 1 = i by omega] at hsp
      have heq : tau gen i j = Grp.mul (Grp.inv (tau gen 1 (i - 1))) (tau gen 1 j) := by
        rw [hsp, inv_mul_cancel_left]
      have hc1 : Grp.mul t (Grp.mul (tau gen 1 (i - 1)) t) = Grp.inv (tau gen 1 (i - 1)) :=
        tau_conj_prefix gen hr (Nat.le_refl 1) (by omega) (by omega) (Nat.le_refl m)
      have hc1' : Grp.mul t (Grp.mul (Grp.inv (tau gen 1 (i - 1))) t) = tau gen 1 (i - 1) := by
        have := congrArg Grp.inv hc1
        rw [mul_inv_rev, mul_inv_rev, ht_inv, inv_inv, Grp.mul_assoc] at this
        exact this
      have hc2 : Grp.mul t (Grp.mul (tau gen 1 j) t) = Grp.inv (tau gen 1 j) :=
        tau_conj_prefix gen hr (Nat.le_refl 1) (by omega) (by omega) (Nat.le_refl m)
      have hm1 : (polySubgroup gen I).mem (tau gen 1 (i - 1)) :=
        GenMem.base ⟨1, i - 1, Nat.le_refl 1, by omega, by omega, hI0, hiI, rfl⟩
      have hm2 : (polySubgroup gen I).mem (tau gen 1 j) :=
        GenMem.base ⟨1, j, Nat.le_refl 1, by omega, hjm, hI0, hjI, rfl⟩
      have hconj : Grp.mul t (Grp.mul (tau gen i j) t) =
                   Grp.mul (Grp.mul t (Grp.mul (Grp.inv (tau gen 1 (i - 1))) t))
                           (Grp.mul t (Grp.mul (tau gen 1 j) t)) := by
        rw [heq]; simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
      rw [hconj, hc1', hc2]
      exact GenMem.mul hm1 (GenMem.inv hm2)

/-- Schulte-Weiss (1991) Proposition 7 (Inductive Criterion for Intersection Condition (2.5)):
    If m >= 2, the facet {0..m-1} and vertex-figure {1..m} satisfy (2.5), and the two
    boundary intersection families hold, then gen satisfies (2.5) for ALL I, J : Int -> Prop. -/
theorem schulte_weiss_prop7 (hr : Rel24 gen) (hm : 2 ≤ m)
    (h0_ne : gen ⟨0, by omega⟩ ≠ Grp.one)
    (hm_ne : gen ⟨m - 1, by omega⟩ ≠ Grp.one)
    (hFacet : ∀ (I J : Int → Prop) (g : G),
      (∀ k, I k → k < (m : Int)) → (∀ k, J k → k < (m : Int)) →
      (polySubgroup gen I).mem g → (polySubgroup gen J).mem g →
      (polySubgroup gen (fun k => I k ∧ J k)).mem g)
    (hVFig : ∀ (I J : Int → Prop) (g : G),
      (∀ k, I k → (0 : Int) < k) → (∀ k, J k → (0 : Int) < k) →
      (polySubgroup gen I).mem g → (polySubgroup gen J).mem g →
      (polySubgroup gen (fun k => I k ∧ J k)).mem g)
    (hLeft : ∀ (k : Nat), k < m → ∀ g : G,
      (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ (k : Int))).mem g →
      (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (m : Int))).mem g →
      (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (k : Int))).mem g)
    (hRight : ∀ (k : Nat), 1 ≤ k → k ≤ m → ∀ g : G,
      (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem g →
      (polySubgroup gen (fun x => (k : Int) ≤ x ∧ x ≤ (m : Int))).mem g →
      (polySubgroup gen (fun x => (k : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem g) :
    Inter25 gen := by
  rw [inter25_iff]
  -- Helper: interval intersection {0..s} cap {r..m} = {r..s} for 1 <= r <= m, s < m
  have hInterval : ∀ (r s : Nat), 1 ≤ r → r ≤ m → s < m → ∀ g : G,
      (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ (s : Int))).mem g →
      (polySubgroup gen (fun x => (r : Int) ≤ x ∧ x ≤ (m : Int))).mem g →
      (polySubgroup gen (fun x => (r : Int) ≤ x ∧ x ≤ (s : Int))).mem g := by
    intro r s hr1 hrm hsm g hg1 hg2
    have hg_mid : (polySubgroup gen (fun x => (r : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem g :=
      hRight r hr1 hrm g
        (polySubgroup_mono gen (fun x hx => ⟨hx.1, by omega⟩) hg1) hg2
    have hg_res := hFacet (fun x => (0 : Int) ≤ x ∧ x ≤ (s : Int))
                          (fun x => (r : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int)) g
                          (fun x hx => by omega) (fun x hx => by omega) hg1 hg_mid
    exact polySubgroup_mono gen (fun x hx => ⟨hx.2.1, hx.1.2⟩) hg_res
  -- Helper: restrict I to {0..m} with optional exclusions
  have hRestrict_no0 : ∀ (I : Int → Prop) (g : G), ¬ I (0 : Int) →
      (polySubgroup gen I).mem g →
      (polySubgroup gen (fun k => I k ∧ (1 : Int) ≤ k ∧ k ≤ (m : Int))).mem g := by
    intro I g hI0 hgI
    apply (polySubgroup_congr gen _).mp hgI
    intro k hk; constructor
    · intro h; refine ⟨h, ?_, by omega⟩
      by_cases hk0 : k = 0
      · subst hk0; exact absurd h hI0
      · omega
    · intro h; exact h.1
  have hRestrict_nom : ∀ (I : Int → Prop) (g : G), ¬ I (m : Int) →
      (polySubgroup gen I).mem g →
      (polySubgroup gen (fun k => I k ∧ (0 : Int) ≤ k ∧ k ≤ ((m - 1 : Nat) : Int))).mem g := by
    intro I g hIm hgI
    apply (polySubgroup_congr gen _).mp hgI
    intro k hk; constructor
    · intro h; refine ⟨h, by omega, ?_⟩
      by_cases hkm : k = m
      · subst hkm; exact absurd h hIm
      · omega
    · intro h; exact h.1
  -- Helper: Case 3 (m not in I, 0 not in J)
  have hCase3 : ∀ (I J : Int → Prop) (g : G),
      ¬ I (m : Int) → ¬ J (0 : Int) →
      (polySubgroup gen I).mem g → (polySubgroup gen J).mem g →
      (polySubgroup gen (fun k => I k ∧ J k)).mem g := by
    intro I J g hIm hJ0 hgI hgJ
    have hgI' := hRestrict_nom I g hIm hgI
    have hgJ' := hRestrict_no0 J g hJ0 hgJ
    have hg_mid : (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem g :=
      hLeft (m - 1) (by omega) g
        (polySubgroup_mono gen (fun x hx => hx.2) hgI')
        (polySubgroup_mono gen (fun x hx => hx.2) hgJ')
    have hg1 := hFacet _ (fun x => (1 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int)) g
      (fun x hx => by omega) (fun x hx => by omega) hgI' hg_mid
    have hg2 := hVFig (fun x => (1 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int)) _ g
      (fun x hx => by omega) (fun x hx => by omega) hg_mid hgJ'
    have hg3 := hFacet _ _ g
      (fun x hx => by omega) (fun x hx => by omega) hg1 hg2
    exact polySubgroup_mono gen (fun _ hx => ⟨hx.1.1.1, hx.2.2.1⟩) hg3
  -- Helper: Case 4L (0 in I, m in I, 0 not in J)
  have hCase4L : ∀ (I J : Int → Prop) (g : G),
      I (0 : Int) → I (m : Int) → ¬ J (0 : Int) →
      (polySubgroup gen I).mem g → (polySubgroup gen J).mem g →
      (polySubgroup gen (fun k => I k ∧ J k)).mem g := by
    intro I J g hI0 hIm hJ0 hgI hgJ
    by_cases hall : ∀ k : Nat, k ≤ m → I (k : Int)
    · apply (polySubgroup_congr gen (I := J) (J := fun k => I k ∧ J k) _).mp hgJ
      intro k hk; exact ⟨fun h => ⟨hall k hk, h⟩, fun h => h.2⟩
    · rcases exists_gap_of_not_all hall hI0 hIm with ⟨r, hr1, hrm, hgap⟩
      have hg_in_R : (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (m : Int))).mem g :=
        polySubgroup_mono gen (fun _ h => h.2) (hRestrict_no0 J g hJ0 hgJ)
      have hJ_no0 : (polySubgroup gen (fun k => J k ∧ (0 : Int) < k)).mem g :=
        polySubgroup_mono gen (fun _ h => ⟨h.1, by omega⟩) (hRestrict_no0 J g hJ0 hgJ)
      rcases gap_splitting gen hr hr1 hrm hgap (a := 0) (by omega) hI0 (b := m) hrm (Nat.le_refl _) hIm g hgI
        with ⟨x1, x2, hx1, hx2, hgx | hgx⟩
      · have hx2_R : (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (m : Int))).mem x2 := by
          have : (polySubgroup gen (fun k => (I k ∧ (r : Int) < k) ∧ (1 : Int) ≤ k ∧ k ≤ (m : Int))).mem x2 := by
            apply (polySubgroup_congr gen _).mp hx2
            intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
          exact polySubgroup_mono gen (fun _ h => h.2) this
        have hx1_R : (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (m : Int))).mem x1 := by
          have : x1 = Grp.mul g (Grp.inv x2) := by rw [hgx, mul_inv_cancel_right]
          rw [this]; exact GenMem.mul hg_in_R (GenMem.inv hx2_R)
        have hx1_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((r - 1 : Nat) : Int))).mem x1 := by
          have : (polySubgroup gen (fun k => (I k ∧ k < (r : Int)) ∧ (0 : Int) ≤ k ∧ k ≤ ((r - 1 : Nat) : Int))).mem x1 := by
            apply (polySubgroup_congr gen _).mp hx1
            intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
          exact polySubgroup_mono gen (fun _ h => h.2) this
        have hx1_mid := hLeft (r - 1) (by omega) x1 hx1_L hx1_R
        have hx1_in := hFacet _ _ x1 (fun _ h => by omega) (fun _ h => by omega) hx1 hx1_mid
        have hg_no0 : (polySubgroup gen (fun k => I k ∧ (0 : Int) < k)).mem g := by
          rw [hgx]
          exact (polySubgroup gen (fun k => I k ∧ (0 : Int) < k)).mul_mem
            (polySubgroup_mono gen (fun _ h => ⟨h.1.1, by omega⟩) hx1_in)
            (polySubgroup_mono gen (fun _ h => ⟨h.1, by omega⟩) hx2)
        exact polySubgroup_mono gen (fun _ h => ⟨h.1.1, h.2.1⟩)
          (hVFig _ _ g (fun _ h => h.2) (fun _ h => h.2) hg_no0 hJ_no0)
      · have hx2_R : (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (m : Int))).mem x2 := by
          have : (polySubgroup gen (fun k => (I k ∧ (r : Int) < k) ∧ (1 : Int) ≤ k ∧ k ≤ (m : Int))).mem x2 := by
            apply (polySubgroup_congr gen _).mp hx2
            intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
          exact polySubgroup_mono gen (fun _ h => h.2) this
        by_cases hI1_triv : ∀ c : Nat, 1 ≤ c → c < r → ¬ I (c : Int)
        · have hx1_one : x1 = Grp.one := by
            have hx1' : (polySubgroup gen (fun k => k = (0 : Int))).mem x1 := by
              apply (polySubgroup_congr gen _).mp hx1
              intro k hk; constructor
              · rintro ⟨hIk, hkr⟩
                by_cases hk0 : k = 0
                · subst hk0; rfl
                · exfalso; exact hI1_triv k (by omega) (by omega) hIk
              · intro hk0; have : k = 0 := by omega
                subst this; exact ⟨hI0, by omega⟩
            exact polySubgroup_singleton gen (k := (0 : Int)) (fun _ h => h) hx1'
          rw [hx1_one, Grp.one_mul] at hgx
          have htau_R : (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (m : Int))).mem (tau gen 1 m) := by
            have : tau gen 1 m = Grp.mul g (Grp.inv x2) := by rw [hgx, mul_inv_cancel_right]
            rw [this]; exact GenMem.mul hg_in_R (GenMem.inv hx2_R)
          have hsp : tau gen 1 m = Grp.mul (tau gen 1 1) (tau gen 2 m) :=
            tau_split gen (Nat.le_refl 1) (Nat.le_refl 1) (by omega) (Nat.le_refl m)
          have htail_R : (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (m : Int))).mem (tau gen 2 m) :=
            GenMem.base ⟨2, m, by omega, by omega, Nat.le_refl m, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
          have hs1_R : (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (m : Int))).mem (tau gen 1 1) := by
            have : tau gen 1 1 = Grp.mul (tau gen 1 m) (Grp.inv (tau gen 2 m)) := by
              rw [hsp, mul_inv_cancel_right]
            rw [this]; exact GenMem.mul htau_R (GenMem.inv htail_R)
          have hs1_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ (1 : Int))).mem (tau gen 1 1) :=
            GenMem.base ⟨1, 1, Nat.le_refl 1, Nat.le_refl 1, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
          have hs1_one : tau gen 1 1 = Grp.one :=
            polySubgroup_singleton gen (k := (1 : Int)) (fun _ h => by omega) (hLeft 1 (by omega) _ hs1_L hs1_R)
          rw [tau_self gen (Nat.le_refl 1) (by omega)] at hs1_one
          exact absurd hs1_one h0_ne
        · have hex : ∃ c : Nat, 1 ≤ c ∧ c < r ∧ I (c : Int) := by
            apply Classical.byContradiction
            intro hno; apply hI1_triv; intro c hc1 hcr hIc; exact hno ⟨c, hc1, hcr, hIc⟩
          rcases hex with ⟨c, hc1, hcr, hIc⟩
          have hsp : tau gen 1 m = Grp.mul (tau gen 1 c) (tau gen (c + 1) m) :=
            tau_split gen (Nat.le_refl 1) hc1 (by omega) (Nat.le_refl m)
          have hx1' : (polySubgroup gen (fun k => I k ∧ k < (r : Int))).mem (Grp.mul x1 (tau gen 1 c)) :=
            GenMem.mul hx1 (GenMem.base ⟨1, c, Nat.le_refl 1, hc1, by omega, ⟨hI0, by omega⟩, ⟨hIc, by omega⟩, rfl⟩)
          have htail_R : (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (m : Int))).mem (tau gen (c + 1) m) :=
            GenMem.base ⟨c + 1, m, by omega, by omega, Nat.le_refl m, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
          have hx1'_R : (polySubgroup gen (fun x => (1 : Int) ≤ x ∧ x ≤ (m : Int))).mem (Grp.mul x1 (tau gen 1 c)) := by
            have heq : Grp.mul x1 (tau gen 1 c) = Grp.mul (Grp.mul g (Grp.inv x2)) (Grp.inv (tau gen (c + 1) m)) := by
              rw [hgx, mul_inv_cancel_right, hsp, ← Grp.mul_assoc, mul_inv_cancel_right]
            rw [heq]; exact GenMem.mul (GenMem.mul hg_in_R (GenMem.inv hx2_R)) (GenMem.inv htail_R)
          have hx1'_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((r - 1 : Nat) : Int))).mem (Grp.mul x1 (tau gen 1 c)) := by
            have : (polySubgroup gen (fun k => (I k ∧ k < (r : Int)) ∧ (0 : Int) ≤ k ∧ k ≤ ((r - 1 : Nat) : Int))).mem (Grp.mul x1 (tau gen 1 c)) := by
              apply (polySubgroup_congr gen _).mp hx1'
              intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
            exact polySubgroup_mono gen (fun _ h => h.2) this
          have hx1'_mid := hLeft (r - 1) (by omega) _ hx1'_L hx1'_R
          have hx1'_in := hFacet _ _ _ (fun _ h => by omega) (fun _ h => by omega) hx1' hx1'_mid
          have hg_no0 : (polySubgroup gen (fun k => I k ∧ (0 : Int) < k)).mem g := by
            have heq : g = Grp.mul (Grp.mul (Grp.mul x1 (tau gen 1 c)) (tau gen (c + 1) m)) x2 := by
              rw [hgx, hsp]; simp only [Grp.mul_assoc]
            rw [heq]
            exact (polySubgroup gen (fun k => I k ∧ (0 : Int) < k)).mul_mem
              ((polySubgroup gen (fun k => I k ∧ (0 : Int) < k)).mul_mem
                (polySubgroup_mono gen (fun _ h => ⟨h.1.1, by omega⟩) hx1'_in)
                (GenMem.base ⟨c + 1, m, by omega, by omega, Nat.le_refl m, ⟨hIc, by omega⟩, ⟨hIm, by omega⟩, rfl⟩))
              (polySubgroup_mono gen (fun _ h => ⟨h.1, by omega⟩) hx2)
          exact polySubgroup_mono gen (fun _ h => ⟨h.1.1, h.2.1⟩)
            (hVFig _ _ g (fun _ h => h.2) (fun _ h => h.2) hg_no0 hJ_no0)
  -- Helper: Case 4R (0 in I, m in I, m not in J)
  have hCase4R : ∀ (I J : Int → Prop) (g : G),
      I (0 : Int) → I (m : Int) → ¬ J (m : Int) →
      (polySubgroup gen I).mem g → (polySubgroup gen J).mem g →
      (polySubgroup gen (fun k => I k ∧ J k)).mem g := by
    intro I J g hI0 hIm hJm hgI hgJ
    by_cases hall : ∀ k : Nat, k ≤ m → I (k : Int)
    · apply (polySubgroup_congr gen (I := J) (J := fun k => I k ∧ J k) _).mp hgJ
      intro k hk; exact ⟨fun h => ⟨hall k hk, h⟩, fun h => h.2⟩
    · rcases exists_gap_of_not_all hall hI0 hIm with ⟨r, hr1, hrm, hgap⟩
      have hg_in_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem g :=
        polySubgroup_mono gen (fun _ h => h.2) (hRestrict_nom J g hJm hgJ)
      have hJ_nom : (polySubgroup gen (fun k => J k ∧ k < (m : Int))).mem g :=
        polySubgroup_mono gen (fun _ h => ⟨h.1, by omega⟩) (hRestrict_nom J g hJm hgJ)
      rcases gap_splitting gen hr hr1 hrm hgap (a := 0) (by omega) hI0 (b := m) hrm (Nat.le_refl _) hIm g hgI
        with ⟨x1, x2, hx1, hx2, hgx | hgx⟩
      · have hx1_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem x1 := by
          have : (polySubgroup gen (fun k => (I k ∧ k < (r : Int)) ∧ (0 : Int) ≤ k ∧ k ≤ ((m - 1 : Nat) : Int))).mem x1 := by
            apply (polySubgroup_congr gen _).mp hx1
            intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
          exact polySubgroup_mono gen (fun _ h => h.2) this
        have hx2_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem x2 := by
          have : x2 = Grp.mul (Grp.inv x1) g := by rw [hgx, inv_mul_cancel_left]
          rw [this]; exact GenMem.mul (GenMem.inv hx1_L) hg_in_L
        have hx2_R : (polySubgroup gen (fun x => ((r + 1 : Nat) : Int) ≤ x ∧ x ≤ (m : Int))).mem x2 := by
          have : (polySubgroup gen (fun k => (I k ∧ (r : Int) < k) ∧ ((r + 1 : Nat) : Int) ≤ k ∧ k ≤ (m : Int))).mem x2 := by
            apply (polySubgroup_congr gen _).mp hx2
            intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
          exact polySubgroup_mono gen (fun _ h => h.2) this
        have hx2_mid := hRight (r + 1) (by omega) (by omega) x2 hx2_L hx2_R
        have hx2_in := hVFig _ _ x2 (fun _ h => by omega) (fun _ h => by omega) hx2 hx2_mid
        have hg_nom : (polySubgroup gen (fun k => I k ∧ k < (m : Int))).mem g := by
          rw [hgx]
          exact (polySubgroup gen (fun k => I k ∧ k < (m : Int))).mul_mem
            (polySubgroup_mono gen (fun _ h => ⟨h.1, by omega⟩) hx1)
            (polySubgroup_mono gen (fun _ h => ⟨h.1.1, by omega⟩) hx2_in)
        exact polySubgroup_mono gen (fun _ h => ⟨h.1.1, h.2.1⟩)
          (hFacet _ _ g (fun _ h => h.2) (fun _ h => h.2) hg_nom hJ_nom)
      · have hx1_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem x1 := by
          have : (polySubgroup gen (fun k => (I k ∧ k < (r : Int)) ∧ (0 : Int) ≤ k ∧ k ≤ ((m - 1 : Nat) : Int))).mem x1 := by
            apply (polySubgroup_congr gen _).mp hx1
            intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
          exact polySubgroup_mono gen (fun _ h => h.2) this
        by_cases hI2_triv : ∀ c : Nat, r < c → c < m → ¬ I (c : Int)
        · have hx2_one : x2 = Grp.one := by
            have hx2' : (polySubgroup gen (fun k => k = (m : Int))).mem x2 := by
              apply (polySubgroup_congr gen _).mp hx2
              intro k hk; constructor
              · rintro ⟨hIk, hkr⟩
                by_cases hkm : k = m
                · subst hkm; rfl
                · exfalso; exact hI2_triv k (by omega) (by omega) hIk
              · intro hkm; have : k = m := by omega
                subst this; exact ⟨hIm, by omega⟩
            exact polySubgroup_singleton gen (k := (m : Int)) (fun _ h => h) hx2'
          rw [hx2_one, Grp.mul_one] at hgx
          have htau_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem (tau gen 1 m) := by
            have : tau gen 1 m = Grp.mul (Grp.inv x1) g := by rw [hgx, inv_mul_cancel_left]
            rw [this]; exact GenMem.mul (GenMem.inv hx1_L) hg_in_L
          have hsp : tau gen 1 m = Grp.mul (tau gen 1 (m - 1)) (tau gen m m) := by
            have := tau_split gen (i := 1) (k := m - 1) (j := m) (Nat.le_refl 1) (by omega) (by omega) (Nat.le_refl m)
            rw [show m - 1 + 1 = m by omega] at this; exact this
          have hhead_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem (tau gen 1 (m - 1)) :=
            GenMem.base ⟨1, m - 1, Nat.le_refl 1, by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
          have hsm_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem (tau gen m m) := by
            have : tau gen m m = Grp.mul (Grp.inv (tau gen 1 (m - 1))) (tau gen 1 m) := by
              rw [hsp, inv_mul_cancel_left]
            rw [this]; exact GenMem.mul (GenMem.inv hhead_L) htau_L
          have hsm_R : (polySubgroup gen (fun x => ((m - 1 : Nat) : Int) ≤ x ∧ x ≤ (m : Int))).mem (tau gen m m) :=
            GenMem.base ⟨m, m, by omega, Nat.le_refl m, Nat.le_refl m, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
          have hsm_one : tau gen m m = Grp.one :=
            polySubgroup_singleton gen (k := ((m - 1 : Nat) : Int)) (fun _ h => by omega) (hRight (m - 1) (by omega) (by omega) _ hsm_L hsm_R)
          rw [tau_self gen (by omega) (Nat.le_refl m)] at hsm_one
          exact absurd hsm_one hm_ne
        · have hex : ∃ c : Nat, r < c ∧ c < m ∧ I (c : Int) := by
            apply Classical.byContradiction
            intro hno; apply hI2_triv; intro c hrc hcm hIc; exact hno ⟨c, hrc, hcm, hIc⟩
          rcases hex with ⟨c, hrc, hcm, hIc⟩
          have hsp : tau gen 1 m = Grp.mul (tau gen 1 c) (tau gen (c + 1) m) :=
            tau_split gen (Nat.le_refl 1) (by omega) hcm (Nat.le_refl m)
          have hx2' : (polySubgroup gen (fun k => I k ∧ (r : Int) < k)).mem (Grp.mul (tau gen (c + 1) m) x2) :=
            GenMem.mul (GenMem.base ⟨c + 1, m, by omega, by omega, Nat.le_refl m, ⟨hIc, by omega⟩, ⟨hIm, by omega⟩, rfl⟩) hx2
          have hhead_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem (tau gen 1 c) :=
            GenMem.base ⟨1, c, Nat.le_refl 1, by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
          have hx2'_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((m - 1 : Nat) : Int))).mem (Grp.mul (tau gen (c + 1) m) x2) := by
            have heq : Grp.mul (tau gen (c + 1) m) x2 = Grp.mul (Grp.inv (tau gen 1 c)) (Grp.mul (Grp.inv x1) g) := by
              rw [hgx, Grp.mul_assoc, inv_mul_cancel_left, hsp, Grp.mul_assoc, inv_mul_cancel_left]
            rw [heq]; exact GenMem.mul (GenMem.inv hhead_L) (GenMem.mul (GenMem.inv hx1_L) hg_in_L)
          have hx2'_R : (polySubgroup gen (fun x => ((r + 1 : Nat) : Int) ≤ x ∧ x ≤ (m : Int))).mem (Grp.mul (tau gen (c + 1) m) x2) := by
            have : (polySubgroup gen (fun k => (I k ∧ (r : Int) < k) ∧ ((r + 1 : Nat) : Int) ≤ k ∧ k ≤ (m : Int))).mem (Grp.mul (tau gen (c + 1) m) x2) := by
              apply (polySubgroup_congr gen _).mp hx2'
              intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
            exact polySubgroup_mono gen (fun _ h => h.2) this
          have hx2'_mid := hRight (r + 1) (by omega) (by omega) _ hx2'_L hx2'_R
          have hx2'_in := hVFig _ _ _ (fun _ h => by omega) (fun _ h => by omega) hx2' hx2'_mid
          have hg_nom : (polySubgroup gen (fun k => I k ∧ k < (m : Int))).mem g := by
            have heq : g = Grp.mul (Grp.mul x1 (tau gen 1 c)) (Grp.mul (tau gen (c + 1) m) x2) := by
              rw [hgx, hsp, Grp.mul_assoc, Grp.mul_assoc, Grp.mul_assoc]
            rw [heq]
            exact (polySubgroup gen (fun k => I k ∧ k < (m : Int))).mul_mem
              ((polySubgroup gen (fun k => I k ∧ k < (m : Int))).mul_mem
                (polySubgroup_mono gen (fun _ h => ⟨h.1, by omega⟩) hx1)
                (GenMem.base ⟨1, c, Nat.le_refl 1, by omega, by omega, ⟨hI0, by omega⟩, ⟨hIc, by omega⟩, rfl⟩))
              (polySubgroup_mono gen (fun _ h => ⟨h.1.1, by omega⟩) hx2'_in)
          exact polySubgroup_mono gen (fun _ h => ⟨h.1.1, h.2.1⟩)
            (hFacet _ _ g (fun _ h => h.2) (fun _ h => h.2) hg_nom hJ_nom)
  -- Main case split on I, J!
  intro I J g hgI hgJ
  by_cases hI0 : I (0 : Int)
  · by_cases hIm : I (m : Int)
    · by_cases hJ0 : J (0 : Int)
      · by_cases hJm : J (m : Int)
        · -- Case 5: 0, m in I and 0, m in J!
          by_cases hallI : ∀ k : Nat, k ≤ m → I (k : Int)
          · apply (polySubgroup_congr gen (I := J) (J := fun k => I k ∧ J k) _).mp hgJ
            intro k hk; exact ⟨fun h => ⟨hallI k hk, h⟩, fun h => h.2⟩
          · by_cases hallJ : ∀ k : Nat, k ≤ m → J (k : Int)
            · apply (polySubgroup_congr gen (I := I) (J := fun k => I k ∧ J k) _).mp hgI
              intro k hk; exact ⟨fun h => ⟨h, hallJ k hk⟩, fun h => h.1⟩
            · -- Both I and J have gaps r and s!
              rcases exists_gap_of_not_all hallI hI0 hIm with ⟨r, hr1, hrm, hgapI⟩
              rcases exists_gap_of_not_all hallJ hJ0 hJm with ⟨s, hs1, hsm, hgapJ⟩
              -- WLOG r <= s (by symmetry of I and J)
              have hCase5 : ∀ (A B : Int → Prop) (p q : Nat),
                  A (0 : Int) → A (m : Int) → B (0 : Int) → B (m : Int) →
                  1 ≤ p → p ≤ q → q < m → ¬ A (p : Int) → ¬ B (q : Int) →
                  (polySubgroup gen A).mem g → (polySubgroup gen B).mem g →
                  (polySubgroup gen (fun k => A k ∧ B k)).mem g := by
                intro A B p q hA0 hAm hB0 hBm hp1 hpq hqm hgapA hgapB hgA hgB
                let A1 : Int → Prop := fun k => A k ∧ k < (p : Int)
                let A2 : Int → Prop := fun k => A k ∧ (p : Int) < k
                let B1 : Int → Prop := fun k => B k ∧ k < (q : Int)
                let B2 : Int → Prop := fun k => B k ∧ (q : Int) < k
                have h5_no_t : ∀ (h : G) (x1 x2 : G),
                    (polySubgroup gen A1).mem x1 → (polySubgroup gen A2).mem x2 →
                    h = Grp.mul x1 x2 → (polySubgroup gen B).mem h →
                    (polySubgroup gen (fun k => A k ∧ B k)).mem h := by
                  intro h x1 x2 hx1 hx2 hgx hgB'
                  rcases gap_splitting gen hr (by omega) hqm hgapB (a := 0) (by omega) hB0 (b := m) hqm (Nat.le_refl m) hBm h hgB'
                    with ⟨y1, y2, hy1, hy2, hgy | hgy⟩
                  · -- Subcase 5a: x1 * x2 = y1 * y2
                    have hz_eq : Grp.mul (Grp.inv y1) x1 = Grp.mul y2 (Grp.inv x2) := by
                      apply mul_left_cancel (a := y1)
                      apply mul_right_cancel (a := x2)
                      rw [mul_inv_cancel_left, Grp.mul_assoc, inv_mul_cancel_right, ← hgx, hgy]
                    have hz_L : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((q - 1 : Nat) : Int))).mem (Grp.mul (Grp.inv y1) x1) := by
                      have hx1' : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((q - 1 : Nat) : Int))).mem x1 := by
                        have : (polySubgroup gen (fun k => A1 k ∧ (0 : Int) ≤ k ∧ k ≤ ((q - 1 : Nat) : Int))).mem x1 := by
                          apply (polySubgroup_congr gen _).mp hx1
                          intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
                        exact polySubgroup_mono gen (fun _ h => h.2) this
                      have hy1' : (polySubgroup gen (fun x => (0 : Int) ≤ x ∧ x ≤ ((q - 1 : Nat) : Int))).mem y1 := by
                        have : (polySubgroup gen (fun k => B1 k ∧ (0 : Int) ≤ k ∧ k ≤ ((q - 1 : Nat) : Int))).mem y1 := by
                          apply (polySubgroup_congr gen _).mp hy1
                          intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
                        exact polySubgroup_mono gen (fun _ h => h.2) this
                      exact GenMem.mul (GenMem.inv hy1') hx1'
                    have hz_R : (polySubgroup gen (fun x => ((p + 1 : Nat) : Int) ≤ x ∧ x ≤ (m : Int))).mem (Grp.mul y2 (Grp.inv x2)) := by
                      have hx2' : (polySubgroup gen (fun x => ((p + 1 : Nat) : Int) ≤ x ∧ x ≤ (m : Int))).mem x2 := by
                        have : (polySubgroup gen (fun k => A2 k ∧ ((p + 1 : Nat) : Int) ≤ k ∧ k ≤ (m : Int))).mem x2 := by
                          apply (polySubgroup_congr gen _).mp hx2
                          intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
                        exact polySubgroup_mono gen (fun _ h => h.2) this
                      have hy2' : (polySubgroup gen (fun x => ((p + 1 : Nat) : Int) ≤ x ∧ x ≤ (m : Int))).mem y2 := by
                        have : (polySubgroup gen (fun k => B2 k ∧ ((p + 1 : Nat) : Int) ≤ k ∧ k ≤ (m : Int))).mem y2 := by
                          apply (polySubgroup_congr gen _).mp hy2
                          intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
                        exact polySubgroup_mono gen (fun _ h => h.2) this
                      exact GenMem.mul hy2' (GenMem.inv hx2')
                    have hz_mid : (polySubgroup gen (fun x => ((p + 1 : Nat) : Int) ≤ x ∧ x ≤ ((q - 1 : Nat) : Int))).mem (Grp.mul (Grp.inv y1) x1) :=
                      hInterval (p + 1) (q - 1) (by omega) (by omega) (by omega) _ hz_L (hz_eq ▸ hz_R)
                    let U : Int → Prop := fun k => A1 k ∨ (((p + 1 : Nat) : Int) ≤ k ∧ k ≤ ((q - 1 : Nat) : Int))
                    have hy1_U : (polySubgroup gen U).mem y1 := by
                      have : y1 = Grp.mul x1 (Grp.inv (Grp.mul (Grp.inv y1) x1)) := by
                        rw [mul_inv_rev, inv_inv, ← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]
                      rw [this]
                      exact (polySubgroup gen U).mul_mem
                        (polySubgroup_mono gen (fun _ h => Or.inl h) hx1)
                        ((polySubgroup gen U).inv_mem (polySubgroup_mono gen (fun _ h => Or.inr h) hz_mid))
                    have hy1_cap := hFacet U B1 y1 (fun _ h => by rcases h with h | h <;> omega) (fun _ h => by omega) hy1_U hy1
                    -- Note U ∩ B1 has a gap at p!
                    have hx1_in_AB : (polySubgroup gen (fun k => A k ∧ B k)).mem x1 := by
                      by_cases hB_mid : ∃ b : Nat, p < b ∧ b < q ∧ B (b : Int)
                      · rcases hB_mid with ⟨b, hpb, hbq, hBb⟩
                        rcases gap_splitting gen hr hp1 (by omega) (I := fun k => U k ∧ B1 k)
                          (fun h => by rcases h.1 with h1 | h1 <;> omega)
                          (a := 0) (by omega) ⟨Or.inl ⟨hA0, by omega⟩, ⟨hB0, by omega⟩⟩
                          (b := b) hpb (by omega) ⟨Or.inr ⟨by omega, by omega⟩, ⟨hBb, by omega⟩⟩
                          y1 hy1_cap with ⟨u1, u2, hu1, hu2, hy1_eq | hy1_eq⟩
                        · have hu1_x1 : Grp.mul (Grp.inv u1) x1 = Grp.mul u2 (Grp.mul (Grp.inv y1) x1) := by
                            rw [hy1_eq, mul_inv_rev, ← Grp.mul_assoc, ← Grp.mul_assoc, Grp.mul_inv_cancel, Grp.one_mul]
                          have h1_L : (polySubgroup gen (fun k => k < (p : Int))).mem (Grp.mul (Grp.inv u1) x1) :=
                            (polySubgroup gen (fun k => k < (p : Int))).mul_mem
                              ((polySubgroup gen (fun k => k < (p : Int))).inv_mem (polySubgroup_mono gen (fun _ h => h.2) hu1))
                              (polySubgroup_mono gen (fun _ h => h.2) hx1)
                          have h1_R : (polySubgroup gen (fun k => (p : Int) < k ∧ k < (m : Int))).mem (Grp.mul u2 (Grp.mul (Grp.inv y1) x1)) :=
                            (polySubgroup gen (fun k => (p : Int) < k ∧ k < (m : Int))).mul_mem
                              (polySubgroup_mono gen (fun _ h => ⟨h.2, by omega⟩) hu2)
                              (polySubgroup_mono gen (fun _ h => ⟨by omega, by omega⟩) hz_mid)
                          have h1_cap := hFacet (fun k => k < (p : Int)) (fun k => (p : Int) < k ∧ k < (m : Int)) _
                            (fun _ h => by omega) (fun _ h => h.2) h1_L (hu1_x1 ▸ h1_R)
                          have h_triv : Grp.mul (Grp.inv u1) x1 = Grp.one :=
                            polySubgroup_singleton gen (k := (0 : Int)) (fun _ h => by omega) h1_cap
                          have hx1_eq_u1 : x1 = u1 := by
                            apply mul_left_cancel (a := Grp.inv u1)
                            rw [h_triv, Grp.inv_mul_cancel]
                          rw [hx1_eq_u1]
                          exact polySubgroup_mono gen (fun _ h => ⟨by rcases h.1.1 with h' | h'; exact h'.1; omega, h.1.2.1⟩) hu1
                        · -- y1 = (u1 * tau_{1, b}) * u2 -> u1^-1 * x1 = tau_{1, b} * u2 * z -> split tau_{1, b} = tau_{1, p} * tau_{p+1, b}
                          have hsp : tau gen 1 b = Grp.mul (tau gen 1 p) (tau gen (p + 1) b) :=
                            tau_split gen (Nat.le_refl 1) hp1 hpb (by omega)
                          have heq : Grp.mul (Grp.inv (tau gen 1 p)) (Grp.mul (Grp.inv u1) x1) =
                                     Grp.mul (tau gen (p + 1) b) (Grp.mul u2 (Grp.mul (Grp.inv y1) x1)) := by
                            have hy1_inv : Grp.mul (Grp.inv u1) y1 = Grp.mul (tau gen 1 b) u2 := by
                              rw [hy1_eq, Grp.mul_assoc, inv_mul_cancel_left]
                            have h2 : Grp.mul (Grp.inv u1) x1 = Grp.mul (Grp.mul (tau gen 1 b) u2) (Grp.mul (Grp.inv y1) x1) := by
                              rw [← hy1_inv, Grp.mul_assoc, ← Grp.mul_assoc y1, Grp.mul_inv_cancel, Grp.one_mul]
                            rw [h2, hsp]; simp only [Grp.mul_assoc, inv_mul_cancel_left]
                          have hL : (polySubgroup gen (fun k => (0 : Int) ≤ k ∧ k ≤ (p : Int))).mem
                                    (Grp.mul (Grp.inv (tau gen 1 p)) (Grp.mul (Grp.inv u1) x1)) := by
                            have h1 : (polySubgroup gen (fun k => (0 : Int) ≤ k ∧ k ≤ (p : Int))).mem (tau gen 1 p) :=
                              GenMem.base ⟨1, p, Nat.le_refl 1, hp1, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
                            have h2 : (polySubgroup gen (fun k => (0 : Int) ≤ k ∧ k ≤ (p : Int))).mem u1 := by
                              have : (polySubgroup gen (fun k => ((U k ∧ B1 k) ∧ k < (p : Int)) ∧ (0 : Int) ≤ k ∧ k ≤ (p : Int))).mem u1 := by
                                apply (polySubgroup_congr gen _).mp hu1
                                intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
                              exact polySubgroup_mono gen (fun _ h => h.2) this
                            have h3 : (polySubgroup gen (fun k => (0 : Int) ≤ k ∧ k ≤ (p : Int))).mem x1 := by
                              have : (polySubgroup gen (fun k => A1 k ∧ (0 : Int) ≤ k ∧ k ≤ (p : Int))).mem x1 := by
                                apply (polySubgroup_congr gen _).mp hx1
                                intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
                              exact polySubgroup_mono gen (fun _ h => h.2) this
                            exact GenMem.mul (GenMem.inv h1) (GenMem.mul (GenMem.inv h2) h3)
                          have hR : (polySubgroup gen (fun k => (p : Int) ≤ k ∧ k < (m : Int))).mem
                                    (Grp.mul (tau gen (p + 1) b) (Grp.mul u2 (Grp.mul (Grp.inv y1) x1))) :=
                            (polySubgroup gen (fun k => (p : Int) ≤ k ∧ k < (m : Int))).mul_mem
                              (GenMem.base ⟨p + 1, b, by omega, by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩)
                              ((polySubgroup gen (fun k => (p : Int) ≤ k ∧ k < (m : Int))).mul_mem
                                (polySubgroup_mono gen (fun _ h => ⟨by omega, by omega⟩) hu2)
                                (polySubgroup_mono gen (fun _ h => ⟨by omega, by omega⟩) hz_mid))
                          have hcap := hFacet _ _ _ (fun _ h => by omega) (fun _ h => h.2) hL (heq ▸ hR)
                          have h_one : Grp.mul (Grp.inv (tau gen 1 p)) (Grp.mul (Grp.inv u1) x1) = Grp.one :=
                            polySubgroup_singleton gen (k := (p : Int)) (fun _ h => by omega) hcap
                          have h_tau : tau gen 1 p = Grp.mul (Grp.inv u1) x1 := by
                            apply mul_left_cancel (a := Grp.inv (tau gen 1 p))
                            rw [h_one, Grp.inv_mul_cancel]
                          have h_tau_in : (polySubgroup gen (fun k => k < (p : Int))).mem (tau gen 1 p) := by
                            rw [h_tau]
                            exact (polySubgroup gen (fun k => k < (p : Int))).mul_mem
                              ((polySubgroup gen (fun k => k < (p : Int))).inv_mem (polySubgroup_mono gen (fun _ h => h.2) hu1))
                              (polySubgroup_mono gen (fun _ h => h.2) hx1)
                          have h_tau_in2 : (polySubgroup gen (fun k => k = (0 : Int) ∨ k = (p : Int))).mem (tau gen 1 p) :=
                            GenMem.base ⟨1, p, Nat.le_refl 1, hp1, by omega, Or.inl rfl, Or.inr rfl, rfl⟩
                          have h_tau_cap := hFacet _ _ (tau gen 1 p) (fun _ h => by omega) (fun _ h => by rcases h with rfl | rfl <;> omega) h_tau_in h_tau_in2
                          have h_tau_one : tau gen 1 p = Grp.one :=
                            polySubgroup_singleton gen (k := (0 : Int)) (fun _ h => by rcases h.2 with rfl | rfl; rfl; omega) h_tau_cap
                          have hx1_eq_u1 : x1 = u1 := by
                            apply mul_left_cancel (a := Grp.inv u1)
                            rw [← h_tau, h_tau_one, Grp.inv_mul_cancel]
                          rw [hx1_eq_u1]
                          exact polySubgroup_mono gen (fun _ h => ⟨by rcases h.1.1 with h' | h'; exact h'.1; omega, h.1.2.1⟩) hu1
                      · -- No b in (p, q) with B b: so U ∩ B1 <= A1 ∩ B1 directly!
                        have hy1_in : (polySubgroup gen (fun k => A1 k ∧ B1 k)).mem y1 := by
                          apply (polySubgroup_congr gen _).mp hy1_cap
                          intro k hk; constructor
                          · rintro ⟨hU, hB1⟩
                            rcases hU with hA1 | hmid
                            · exact ⟨hA1, hB1⟩
                            · exfalso; exact hB_mid ⟨k, by omega, by omega, hB1.1⟩
                          · rintro ⟨hA1, hB1⟩; exact ⟨Or.inl hA1, hB1⟩
                        -- Now z = y1^-1 * x1 is in polySubgroup (< p) ∩ polySubgroup (> p) = {1}!
                        have hz_L2 : (polySubgroup gen (fun k => k < (p : Int))).mem (Grp.mul (Grp.inv y1) x1) :=
                          (polySubgroup gen (fun k => k < (p : Int))).mul_mem
                            ((polySubgroup gen (fun k => k < (p : Int))).inv_mem (polySubgroup_mono gen (fun _ h => h.1.2) hy1_in))
                            (polySubgroup_mono gen (fun _ h => h.2) hx1)
                        have hz_cap := hFacet _ _ _ (fun _ h => by omega) (fun _ h => by omega) hz_L2 hz_mid
                        have hz_one : Grp.mul (Grp.inv y1) x1 = Grp.one :=
                          polySubgroup_singleton gen (k := (0 : Int)) (fun _ h => by omega) hz_cap
                        have hx1_eq : x1 = y1 := by
                          apply mul_left_cancel (a := Grp.inv y1); rw [hz_one, Grp.inv_mul_cancel]
                        rw [hx1_eq]
                        exact polySubgroup_mono gen (fun _ h => ⟨h.1.1, h.2.1⟩) hy1_in
                    -- Now x1 in A ∩ B, so x2 = x1^-1 * g in A2 ∩ B <= A ∩ B by Case 4L!
                    have hx2_in_B : (polySubgroup gen B).mem x2 := by
                      have : x2 = Grp.mul (Grp.inv x1) h := by rw [hgx, inv_mul_cancel_left]
                      rw [this]
                      exact (polySubgroup gen B).mul_mem
                        ((polySubgroup gen B).inv_mem (polySubgroup_mono gen (fun _ h => h.2) hx1_in_AB))
                        hgB'
                    have hx2_in_AB : (polySubgroup gen (fun k => A2 k ∧ B k)).mem x2 :=
                      polySubgroup_mono gen (fun _ h => ⟨h.2, h.1⟩)
                        (hCase4L B A2 x2 hB0 hBm (fun h => by omega) hx2_in_B hx2)
                    rw [hgx]
                    exact (polySubgroup gen (fun k => A k ∧ B k)).mul_mem
                      hx1_in_AB (polySubgroup_mono gen (fun _ h => ⟨h.1.1, h.2⟩) hx2_in_AB)
                  · -- Subcase 5b: h = x1 * x2 = (y1 * tau_{1, m}) * y2
                    let t := tau gen 1 m
                    have ht_sq : Grp.mul t t = Grp.one := hr 1 m (Nat.le_refl 1) (by omega) (Nat.le_refl m)
                    have htau_AB : (polySubgroup gen (fun k => A k ∧ B k)).mem t :=
                      GenMem.base ⟨1, m, Nat.le_refl 1, by omega, Nat.le_refl m, ⟨hA0, hB0⟩, ⟨hAm, hBm⟩, rfl⟩
                    let x1' := Grp.mul t (Grp.mul x1 t)
                    let y1' := Grp.mul t (Grp.mul y1 t)
                    have hx1' : (polySubgroup gen A1).mem x1' :=
                      tau_one_m_conj_left gen hr hm (by omega) ⟨hA0, by omega⟩ (fun _ h => h.2) hx1
                    have hy1' : (polySubgroup gen B1).mem y1' :=
                      tau_one_m_conj_left gen hr hm hqm ⟨hB0, by omega⟩ (fun _ h => h.2) hy1
                    have hsp : t = Grp.mul (tau gen 1 p) (tau gen (p + 1) m) :=
                      tau_split gen (Nat.le_refl 1) hp1 (by omega) (Nat.le_refl m)
                    have hw_eq : Grp.mul (Grp.inv y1') (Grp.mul x1' (tau gen 1 p)) =
                                 Grp.mul (Grp.mul y2 (Grp.inv x2)) (Grp.inv (tau gen (p + 1) m)) := by
                      apply mul_left_cancel (a := y1')
                      apply mul_right_cancel (a := Grp.mul (tau gen (p + 1) m) x2)
                      have h1 : Grp.mul x1' (Grp.mul t x2) = Grp.mul t (Grp.mul x1 x2) := by
                        show Grp.mul (Grp.mul t (Grp.mul x1 t)) (Grp.mul t x2) = _
                        simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
                      have h2 : Grp.mul y1' y2 = Grp.mul t (Grp.mul (Grp.mul y1 t) y2) := by
                        show Grp.mul (Grp.mul t (Grp.mul y1 t)) y2 = _
                        simp only [Grp.mul_assoc]
                      calc
                        Grp.mul (Grp.mul y1' (Grp.mul (Grp.inv y1') (Grp.mul x1' (tau gen 1 p)))) (Grp.mul (tau gen (p + 1) m) x2)
                          = Grp.mul x1' (Grp.mul t x2) := by
                              rw [mul_inv_cancel_left]; simp only [Grp.mul_assoc]; rw [← Grp.mul_assoc (tau gen 1 p), ← hsp]
                        _ = Grp.mul t h := by rw [h1, ← hgx]
                        _ = Grp.mul y1' y2 := by rw [hgy, ← h2]
                        _ = Grp.mul (Grp.mul y1' (Grp.mul (Grp.mul y2 (Grp.inv x2)) (Grp.inv (tau gen (p + 1) m))))
                                    (Grp.mul (tau gen (p + 1) m) x2) := by
                              simp only [Grp.mul_assoc, inv_mul_cancel_left, Grp.inv_mul_cancel, Grp.mul_one]
                    have hw_L : (polySubgroup gen (fun k => (0 : Int) ≤ k ∧ k ≤ (q : Int))).mem
                                (Grp.mul (Grp.inv y1') (Grp.mul x1' (tau gen 1 p))) := by
                      have h1 : (polySubgroup gen (fun k => (0 : Int) ≤ k ∧ k ≤ (q : Int))).mem y1' := by
                        have : (polySubgroup gen (fun k => B1 k ∧ (0 : Int) ≤ k ∧ k ≤ (q : Int))).mem y1' := by
                          apply (polySubgroup_congr gen _).mp hy1'
                          intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
                        exact polySubgroup_mono gen (fun _ h => h.2) this
                      have h2 : (polySubgroup gen (fun k => (0 : Int) ≤ k ∧ k ≤ (q : Int))).mem x1' := by
                        have : (polySubgroup gen (fun k => A1 k ∧ (0 : Int) ≤ k ∧ k ≤ (q : Int))).mem x1' := by
                          apply (polySubgroup_congr gen _).mp hx1'
                          intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
                        exact polySubgroup_mono gen (fun _ h => h.2) this
                      have h3 : (polySubgroup gen (fun k => (0 : Int) ≤ k ∧ k ≤ (q : Int))).mem (tau gen 1 p) :=
                        GenMem.base ⟨1, p, Nat.le_refl 1, hp1, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
                      exact GenMem.mul (GenMem.inv h1) (GenMem.mul h2 h3)
                    have hw_R : (polySubgroup gen (fun k => (p : Int) ≤ k ∧ k ≤ (m : Int))).mem
                                (Grp.mul (Grp.mul y2 (Grp.inv x2)) (Grp.inv (tau gen (p + 1) m))) := by
                      have h1 : (polySubgroup gen (fun k => (p : Int) ≤ k ∧ k ≤ (m : Int))).mem y2 := by
                        have : (polySubgroup gen (fun k => B2 k ∧ (p : Int) ≤ k ∧ k ≤ (m : Int))).mem y2 := by
                          apply (polySubgroup_congr gen _).mp hy2
                          intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
                        exact polySubgroup_mono gen (fun _ h => h.2) this
                      have h2 : (polySubgroup gen (fun k => (p : Int) ≤ k ∧ k ≤ (m : Int))).mem x2 := by
                        have : (polySubgroup gen (fun k => A2 k ∧ (p : Int) ≤ k ∧ k ≤ (m : Int))).mem x2 := by
                          apply (polySubgroup_congr gen _).mp hx2
                          intro k hk; exact ⟨fun h => ⟨h, by omega, by omega⟩, fun h => h.1⟩
                        exact polySubgroup_mono gen (fun _ h => h.2) this
                      have h3 : (polySubgroup gen (fun k => (p : Int) ≤ k ∧ k ≤ (m : Int))).mem (tau gen (p + 1) m) :=
                        GenMem.base ⟨p + 1, m, by omega, by omega, Nat.le_refl m, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
                      exact GenMem.mul (GenMem.mul h1 (GenMem.inv h2)) (GenMem.inv h3)
                    have hw_mid : (polySubgroup gen (fun k => (p : Int) ≤ k ∧ k ≤ (q : Int))).mem
                                  (Grp.mul (Grp.inv y1') (Grp.mul x1' (tau gen 1 p))) :=
                      hInterval p q hp1 (by omega) hqm _ hw_L (hw_eq ▸ hw_R)
                    have hxt_1 : (polySubgroup gen (fun k => A1 k ∨ k = (p : Int))).mem (Grp.mul x1' (tau gen 1 p)) :=
                      (polySubgroup gen (fun k => A1 k ∨ k = (p : Int))).mul_mem
                        (polySubgroup_mono gen (fun _ h => Or.inl h) hx1')
                        (GenMem.base ⟨1, p, Nat.le_refl 1, hp1, by omega, Or.inl ⟨hA0, by omega⟩, Or.inr rfl, rfl⟩)
                    have hxt_2 : (polySubgroup gen (fun k => B1 k ∨ ((p : Int) ≤ k ∧ k ≤ (q : Int)))).mem (Grp.mul x1' (tau gen 1 p)) := by
                      have : Grp.mul x1' (tau gen 1 p) = Grp.mul y1' (Grp.mul (Grp.inv y1') (Grp.mul x1' (tau gen 1 p))) := by
                        rw [mul_inv_cancel_left]
                      rw [this]
                      exact (polySubgroup gen (fun k => B1 k ∨ ((p : Int) ≤ k ∧ k ≤ (q : Int)))).mul_mem
                        (polySubgroup_mono gen (fun _ h => Or.inl h) hy1')
                        (polySubgroup_mono gen (fun _ h => Or.inr h) hw_mid)
                    have hxt_cap := hFacet _ _ (Grp.mul x1' (tau gen 1 p))
                      (fun _ h => by rcases h with h | rfl <;> omega)
                      (fun _ h => by rcases h with h | h <;> omega) hxt_1 hxt_2
                    have hxt_in : (polySubgroup gen (fun k => (A1 k ∧ B1 k) ∨ k = (p : Int))).mem (Grp.mul x1' (tau gen 1 p)) :=
                      polySubgroup_mono gen (fun k hk => by
                        rcases hk.1 with hA1 | rfl
                        · rcases hk.2 with hB1 | hmid
                          · exact Or.inl ⟨hA1, hB1⟩
                          · omega
                        · exact Or.inr rfl) hxt_cap
                    have hx1'_in_2 : (polySubgroup gen (fun k => (A1 k ∧ B1 k) ∨ k = (p : Int))).mem x1' := by
                      have : x1' = Grp.mul (Grp.mul x1' (tau gen 1 p)) (Grp.inv (tau gen 1 p)) := by
                        rw [mul_inv_cancel_right]
                      rw [this]
                      exact GenMem.mul hxt_in
                        (GenMem.inv (GenMem.base ⟨1, p, Nat.le_refl 1, hp1, by omega, Or.inl ⟨⟨hA0, by omega⟩, ⟨hB0, by omega⟩⟩, Or.inr rfl, rfl⟩))
                    have hx1'_AB : (polySubgroup gen (fun k => A1 k ∧ B1 k)).mem x1' := by
                      have hcap := hFacet A1 (fun k => (A1 k ∧ B1 k) ∨ k = (p : Int)) x1'
                        (fun _ h => by omega) (fun _ h => by rcases h with h | rfl <;> omega) hx1' hx1'_in_2
                      exact polySubgroup_mono gen (fun k hk => by
                        rcases hk.2 with hAB | rfl
                        · exact hAB
                        · omega) hcap
                    have hx1_AB : (polySubgroup gen (fun k => A k ∧ B k)).mem x1 := by
                      have : x1 = Grp.mul t (Grp.mul x1' t) := by
                        show x1 = Grp.mul t (Grp.mul (Grp.mul t (Grp.mul x1 t)) t)
                        simp only [Grp.mul_assoc]; rw [ht_sq, Grp.mul_one, ← Grp.mul_assoc t t, ht_sq, Grp.one_mul]
                      rw [this]
                      exact (polySubgroup gen (fun k => A k ∧ B k)).mul_mem htau_AB
                        ((polySubgroup gen (fun k => A k ∧ B k)).mul_mem
                          (polySubgroup_mono gen (fun _ h => ⟨h.1.1, h.2.1⟩) hx1'_AB) htau_AB)
                    have hx2_in_B : (polySubgroup gen B).mem x2 := by
                      have : x2 = Grp.mul (Grp.inv x1) h := by rw [hgx, inv_mul_cancel_left]
                      rw [this]; exact GenMem.mul (GenMem.inv (polySubgroup_mono gen (fun _ h => h.2) hx1_AB)) hgB'
                    have hx2_AB : (polySubgroup gen (fun k => A2 k ∧ B k)).mem x2 :=
                      polySubgroup_mono gen (fun _ h => ⟨h.2, h.1⟩)
                        (hCase4L B A2 x2 hB0 hBm (fun h => by omega) hx2_in_B hx2)
                    rw [hgx]
                    exact (polySubgroup gen (fun k => A k ∧ B k)).mul_mem hx1_AB
                      (polySubgroup_mono gen (fun _ h => ⟨h.1.1, h.2⟩) hx2_AB)
                rcases gap_splitting gen hr hp1 (by omega) hgapA (a := 0) (by omega) hA0 (b := m) (by omega) (Nat.le_refl m) hAm g hgA
                  with ⟨x1, x2, hx1, hx2, hgx | hgx⟩
                · exact h5_no_t g x1 x2 hx1 hx2 hgx hgB
                · let t := tau gen 1 m
                  have ht_sq : Grp.mul t t = Grp.one := hr 1 m (Nat.le_refl 1) (by omega) (Nat.le_refl m)
                  have htau_AB : (polySubgroup gen (fun k => A k ∧ B k)).mem t :=
                    GenMem.base ⟨1, m, Nat.le_refl 1, by omega, Nat.le_refl m, ⟨hA0, hB0⟩, ⟨hAm, hBm⟩, rfl⟩
                  let x1' := Grp.mul t (Grp.mul x1 t)
                  have hx1' : (polySubgroup gen A1).mem x1' :=
                    tau_one_m_conj_left gen hr hm (by omega) ⟨hA0, by omega⟩ (fun _ h => h.2) hx1
                  have htg_eq : Grp.mul t g = Grp.mul x1' x2 := by
                    rw [hgx]; show Grp.mul t (Grp.mul (Grp.mul x1 t) x2) = Grp.mul (Grp.mul t (Grp.mul x1 t)) x2
                    simp only [Grp.mul_assoc]
                  have htg_B : (polySubgroup gen B).mem (Grp.mul t g) :=
                    GenMem.mul (polySubgroup_mono gen (fun _ h => h.2) htau_AB) hgB
                  have htg_AB : (polySubgroup gen (fun k => A k ∧ B k)).mem (Grp.mul t g) :=
                    h5_no_t (Grp.mul t g) x1' x2 hx1' hx2 htg_eq htg_B
                  have : g = Grp.mul t (Grp.mul t g) := by rw [← Grp.mul_assoc, ht_sq, Grp.one_mul]
                  rw [this]; exact GenMem.mul htau_AB htg_AB
              by_cases hrs : r ≤ s
              · exact hCase5 I J r s hI0 hIm hJ0 hJm hr1 hrs hsm hgapI hgapJ hgI hgJ
              · exact polySubgroup_mono gen (fun _ h => ⟨h.2, h.1⟩)
                  (hCase5 J I s r hJ0 hJm hI0 hIm hs1 (by omega) hrm hgapJ hgapI hgJ hgI)
        · exact hCase4R I J g hI0 hIm hJm hgI hgJ
      · exact hCase4L I J g hI0 hIm hJ0 hgI hgJ
    · -- m not in I
      by_cases hJ0 : J (0 : Int)
      · by_cases hJm : J (m : Int)
        · exact polySubgroup_mono gen (fun _ h => ⟨h.2, h.1⟩) (hCase4R J I g hJ0 hJm hIm hgJ hgI)
        · have hgI' : (polySubgroup gen (fun k => I k ∧ k < (m : Int))).mem g :=
            polySubgroup_mono gen (fun _ h => ⟨h.1, by omega⟩) (hRestrict_nom I g hIm hgI)
          have hgJ' : (polySubgroup gen (fun k => J k ∧ k < (m : Int))).mem g :=
            polySubgroup_mono gen (fun _ h => ⟨h.1, by omega⟩) (hRestrict_nom J g hJm hgJ)
          exact polySubgroup_mono gen (fun _ h => ⟨h.1.1, h.2.1⟩)
            (hFacet _ _ g (fun _ h => h.2) (fun _ h => h.2) hgI' hgJ')
      · exact hCase3 I J g hIm hJ0 hgI hgJ
  · -- 0 not in I
    by_cases hJ0 : J (0 : Int)
    · by_cases hJm : J (m : Int)
      · exact polySubgroup_mono gen (fun _ h => ⟨h.2, h.1⟩) (hCase4L J I g hJ0 hJm hI0 hgJ hgI)
      · exact polySubgroup_mono gen (fun _ h => ⟨h.2, h.1⟩) (hCase3 J I g hJm hI0 hgJ hgI)
    · have hgI' : (polySubgroup gen (fun k => I k ∧ (0 : Int) < k)).mem g :=
        polySubgroup_mono gen (fun _ h => ⟨h.1, by omega⟩) (hRestrict_no0 I g hI0 hgI)
      have hgJ' : (polySubgroup gen (fun k => J k ∧ (0 : Int) < k)).mem g :=
        polySubgroup_mono gen (fun _ h => ⟨h.1, by omega⟩) (hRestrict_no0 J g hJ0 hgJ)
      exact polySubgroup_mono gen (fun _ h => ⟨h.1.1, h.2.1⟩)
        (hVFig _ _ g (fun _ h => h.2) (fun _ h => h.2) hgI' hgJ')

end PolyLemmas




-- ============================================================================
-- Section 3: Rank-3 Criterion and Base Case d = 3 (G3, order 54, type {6, 9})
-- ============================================================================

/-- General rank-3 intersection condition (2.5):
    for m = 2 with (s1 * s2)^2 = 1, s1 != 1, s2 != 1, and <s1> ∩ <s2> = {1},
    the full intersection condition (2.5) holds for all I, J : Int -> Prop. -/
theorem inter25_rank3 {G : Type} [Grp G] (gen : Fin 2 → G)
    (hr : Rel24 gen)
    (hs1 : gen ⟨0, by omega⟩ ≠ Grp.one)
    (hs2 : gen ⟨1, by omega⟩ ≠ Grp.one)
    (hcap : ∀ g : G,
      (generated (fun x => x = gen ⟨0, by omega⟩)).mem g →
      (generated (fun x => x = gen ⟨1, by omega⟩)).mem g → g = Grp.one) :
    Inter25 gen := by
  let s1 := gen ⟨0, by omega⟩
  let s2 := gen ⟨1, by omega⟩
  have h12 : Grp.mul s1 s2 = tau gen 1 2 := by
    rw [tau_step gen (Nat.le_refl 1) (Nat.le_refl 1) (Nat.le_refl 2),
        tau_self gen (Nat.le_refl 1) (by omega)]
  have h12_sq : Grp.mul (Grp.mul s1 s2) (Grp.mul s1 s2) = Grp.one := by
    rw [h12]; exact hr 1 2 (Nat.le_refl 1) (by omega) (Nat.le_refl 2)
  have h12_mem_s1 : ¬ (generated (fun x => x = s1)).mem (Grp.mul s1 s2) := by
    intro h
    have hs2_mem : (generated (fun x => x = s1)).mem s2 := by
      have : s2 = Grp.mul (Grp.inv s1) (Grp.mul s1 s2) := by rw [inv_mul_cancel_left]
      rw [this]; exact GenMem.mul (GenMem.inv (GenMem.base rfl)) h
    exact hs2 (hcap s2 hs2_mem (GenMem.base rfl))
  have h12_mem_s2 : ¬ (generated (fun x => x = s2)).mem (Grp.mul s1 s2) := by
    intro h
    have hs1_mem : (generated (fun x => x = s2)).mem s1 := by
      have : s1 = Grp.mul (Grp.mul s1 s2) (Grp.inv s2) := by rw [mul_inv_cancel_right]
      rw [this]; exact GenMem.mul h (GenMem.inv (GenMem.base rfl))
    exact hs1 (hcap s1 (GenMem.base rfl) hs1_mem)
  -- Helper: classify elements of polySubgroup gen I when not all of 0, 1, 2 are in I
  have hsub_s1 : ∀ (I : Int → Prop) (g : G), ¬ I 2 →
      (polySubgroup gen I).mem g → (generated (fun x => x = s1)).mem g := by
    intro I g hI2 hg
    apply generated_le (H := generated (fun x => x = s1)) _ hg
    rintro x ⟨i, j, h1, hij, hj2, hi, hj, rfl⟩
    have hj1 : j = 1 := by
      by_cases h : j = 2
      · subst h; exact absurd hj hI2
      · omega
    have hi1 : i = 1 := by omega
    subst hi1; subst hj1
    rw [tau_self gen (Nat.le_refl 1) (by omega)]
    exact GenMem.base rfl
  have hsub_s2 : ∀ (I : Int → Prop) (g : G), ¬ I 0 →
      (polySubgroup gen I).mem g → (generated (fun x => x = s2)).mem g := by
    intro I g hI0 hg
    apply generated_le (H := generated (fun x => x = s2)) _ hg
    rintro x ⟨i, j, h1, hij, hj2, hi, hj, rfl⟩
    have hi2 : i = 2 := by
      by_cases h : i = 1
      · subst h; exact absurd hi hI0
      · omega
    have hj2' : j = 2 := by omega
    subst hi2; subst hj2'
    rw [tau_self gen (by omega) (Nat.le_refl 2)]
    exact GenMem.base rfl
  have hsub_12 : ∀ (I : Int → Prop) (g : G), ¬ I 1 →
      (polySubgroup gen I).mem g → g = Grp.one ∨ g = Grp.mul s1 s2 := by
    intro I g hI1 hg
    induction hg with
    | base hs =>
      rcases hs with ⟨i, j, h1, hij, hj2, hi, hj, rfl⟩
      have hi1 : i = 1 := by
        by_cases h : i = 2
        · subst h; exact absurd hi hI1
        · omega
      have hj2' : j = 2 := by
        by_cases h : j = 1
        · subst h; exact absurd hj hI1
        · omega
      subst hi1; subst hj2'
      exact Or.inr h12.symm
    | one => exact Or.inl rfl
    | @mul x y _ _ ih1 ih2 =>
      rcases ih1 with rfl | rfl <;> rcases ih2 with rfl | rfl
      · exact Or.inl (Grp.one_mul _)
      · exact Or.inr (Grp.one_mul _)
      · exact Or.inr (Grp.mul_one _)
      · exact Or.inl h12_sq
    | @inv x _ ih =>
      rcases ih with rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_self_of_sq_eq_one h12_sq)
  have hsub_triv : ∀ (I : Int → Prop) (g : G),
      ((¬ I 0 ∧ ¬ I 1) ∨ (¬ I 0 ∧ ¬ I 2) ∨ (¬ I 1 ∧ ¬ I 2)) →
      (polySubgroup gen I).mem g → g = Grp.one := by
    intro I g hI hg
    induction hg with
    | base hs =>
      rcases hs with ⟨i, j, h1, hij, hj2, hi, hj, rfl⟩
      rcases hI with ⟨h0, h1'⟩ | ⟨h0, h2⟩ | ⟨h1', h2⟩
      · have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl
        · exact absurd hi h0
        · exact absurd hi h1'
      · have : i = 1 ∨ i = 2 := by omega
        have : j = 1 ∨ j = 2 := by omega
        rcases ‹i = 1 ∨ i = 2› with rfl | rfl <;> rcases ‹j = 1 ∨ j = 2› with rfl | rfl
        · exact absurd hi h0
        · exact absurd hi h0
        · omega
        · exact absurd hj h2
      · have : j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl
        · exact absurd hj h1'
        · exact absurd hj h2
    | one => rfl
    | @mul x y _ _ ih1 ih2 => rw [ih1, ih2, Grp.one_mul]
    | @inv x _ ih => rw [ih, inv_one]
  rw [inter25_iff]
  intro I J g hgI hgJ
  have h_all : ∀ (A B : Int → Prop) (x : G), A 0 → A 1 → A 2 →
      (polySubgroup gen B).mem x → (polySubgroup gen (fun k => A k ∧ B k)).mem x := by
    intro A B x h0 h1 h2 hx
    apply (polySubgroup_congr gen _).mp hx
    intro k hk2
    have hAk : A (k : Int) := by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> assumption
    exact ⟨fun hB => ⟨hAk, hB⟩, fun h => h.2⟩
  by_cases hI0 : I 0 <;> by_cases hI1 : I 1 <;> by_cases hI2 : I 2
  · exact h_all I J g hI0 hI1 hI2 hgJ
  · -- I ∩ {0,1,2} = {0, 1}: g in <s1>
    by_cases hJ0 : J 0 <;> by_cases hJ1 : J 1
    · -- {0, 1} <= I ∩ J
      have h1 := hsub_s1 I g hI2 hgI
      apply generated_le (H := polySubgroup gen (fun k => I k ∧ J k)) _ h1
      rintro _ rfl
      exact gen_mem_polySubgroup gen ⟨0, by omega⟩ ⟨hI0, hJ0⟩ ⟨hI1, hJ1⟩
    · -- ¬ J 1: g in <s1> ∩ <s1*s2> = {1}
      have hg1 := hsub_s1 I g hI2 hgI
      rcases hsub_12 J g hJ1 hgJ with rfl | rfl
      · exact GenMem.one
      · exact absurd hg1 h12_mem_s1
    · -- ¬ J 0: g in <s1> ∩ <s2> = {1}
      have : g = Grp.one := hcap g (hsub_s1 I g hI2 hgI) (hsub_s2 J g hJ0 hgJ)
      rw [this]; exact GenMem.one
    · -- ¬ J 0 ∧ ¬ J 1
      have : g = Grp.one := hsub_triv J g (Or.inl ⟨hJ0, hJ1⟩) hgJ
      rw [this]; exact GenMem.one
  · -- I ∩ {0,1,2} = {0, 2}: g in {1, s1*s2}
    rcases hsub_12 I g hI1 hgI with rfl | rfl
    · exact GenMem.one
    · by_cases hJ0 : J 0 <;> by_cases hJ2 : J 2
      · exact GenMem.base ⟨1, 2, Nat.le_refl 1, by omega, Nat.le_refl 2,
          ⟨hI0, hJ0⟩, ⟨hI2, hJ2⟩, h12⟩
      · exact absurd (hsub_s1 J _ hJ2 hgJ) h12_mem_s1
      · exact absurd (hsub_s2 J _ hJ0 hgJ) h12_mem_s2
      · exact absurd (hsub_triv J _ (Or.inr (Or.inl ⟨hJ0, hJ2⟩)) hgJ) (by
          intro h
          have hs1_in_s2 : (generated (fun x => x = s2)).mem s1 := by
            have hinv : s1 = Grp.inv s2 := by
              apply mul_right_cancel (a := s2); rw [h, Grp.inv_mul_cancel]
            rw [hinv]; exact GenMem.inv (GenMem.base rfl)
          exact hs1 (hcap s1 (GenMem.base rfl) hs1_in_s2))
  · -- ¬ I 1 ∧ ¬ I 2
    rw [hsub_triv I g (Or.inr (Or.inr ⟨hI1, hI2⟩)) hgI]; exact GenMem.one
  · -- I ∩ {0,1,2} = {1, 2}: g in <s2>
    by_cases hJ1 : J 1 <;> by_cases hJ2 : J 2
    · have h2 := hsub_s2 I g hI0 hgI
      apply generated_le (H := polySubgroup gen (fun k => I k ∧ J k)) _ h2
      rintro _ rfl
      exact gen_mem_polySubgroup gen ⟨1, by omega⟩ ⟨hI1, hJ1⟩ ⟨hI2, hJ2⟩
    · have : g = Grp.one := hcap g (hsub_s1 J g hJ2 hgJ) (hsub_s2 I g hI0 hgI)
      rw [this]; exact GenMem.one
    · have hg2 := hsub_s2 I g hI0 hgI
      rcases hsub_12 J g hJ1 hgJ with rfl | rfl
      · exact GenMem.one
      · exact absurd hg2 h12_mem_s2
    · rw [hsub_triv J g (Or.inr (Or.inr ⟨hJ1, hJ2⟩)) hgJ]; exact GenMem.one
  · -- ¬ I 0 ∧ ¬ I 2
    rw [hsub_triv I g (Or.inr (Or.inl ⟨hI0, hI2⟩)) hgI]; exact GenMem.one
  · -- ¬ I 0 ∧ ¬ I 1
    rw [hsub_triv I g (Or.inl ⟨hI0, hI1⟩) hgI]; exact GenMem.one
  · -- ¬ I 0 ∧ ¬ I 1 ∧ ¬ I 2
    rw [hsub_triv I g (Or.inl ⟨hI0, hI1⟩) hgI]; exact GenMem.one

-- ----------------------------------------------------------------------------
-- Base Case d = 3: G3 = (Z_9 ⋊ Z_3) ⋊ Z_2 of order 54 and type {6, 9}
-- ----------------------------------------------------------------------------

/-- Power of 4 mod 9 indexed by Fin 3: 4^0 = 1, 4^1 = 4, 4^2 = 7. -/
def pow4mod9 (b : Fin 3) : Nat :=
  match b.val with
  | 0 => 1
  | 1 => 4
  | _ => 7

structure G27 where
  a : Fin 9
  b : Fin 3
  deriving DecidableEq

def mul27 (x y : G27) : G27 :=
  ⟨⟨(x.a.val + pow4mod9 x.b * y.a.val) % 9, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.b.val + y.b.val) % 3, Nat.mod_lt _ (by omega)⟩⟩

def inv27 (x : G27) : G27 :=
  let bi : Fin 3 := ⟨(3 - x.b.val) % 3, Nat.mod_lt _ (by omega)⟩
  ⟨⟨(pow4mod9 bi * (9 - x.a.val)) % 9, Nat.mod_lt _ (by omega)⟩, bi⟩

def one27 : G27 := ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩

def tMap27 (x : G27) : G27 :=
  ⟨⟨(2 * x.a.val + if x.a.val % 3 == 2 then 6 else 0) % 9, Nat.mod_lt _ (by omega)⟩,
   ⟨(x.a.val + x.b.val) % 3, Nat.mod_lt _ (by omega)⟩⟩

theorem fin_forall_iff {n : Nat} {P : Fin n → Bool} :
    (List.finRange n).all P = true ↔ ∀ i : Fin n, P i = true := by
  simp [List.all_eq_true, List.mem_finRange]

theorem mul27_assoc (x y z : G27) : mul27 (mul27 x y) z = mul27 x (mul27 y z) := by
  rcases x with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
  rcases y with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
  rcases z with ⟨⟨a3, ha3⟩, ⟨b3, hb3⟩⟩
  unfold mul27
  congr 1
  · apply Fin.ext; dsimp only
    match b1, b2 with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp only [pow4mod9]; omega
  · apply Fin.ext; dsimp only; omega

theorem one27_mul (x : G27) : mul27 one27 x = x := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  unfold mul27 one27 pow4mod9
  congr 1 <;> (apply Fin.ext; simp; omega)

theorem mul27_one (x : G27) : mul27 x one27 = x := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  unfold mul27 one27
  congr 1 <;> (apply Fin.ext; simp; omega)

theorem inv27_mul (x : G27) : mul27 (inv27 x) x = one27 := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  unfold mul27 inv27 one27
  congr 1
  · apply Fin.ext; dsimp only
    match b with
    | 0 | 1 | 2 => simp [pow4mod9]; omega
  · apply Fin.ext; simp; omega

theorem mul27_inv (x : G27) : mul27 x (inv27 x) = one27 := by
  rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  unfold mul27 inv27 one27
  congr 1
  · apply Fin.ext; dsimp only
    match b with
    | 0 | 1 | 2 => simp [pow4mod9]; omega
  · apply Fin.ext; simp; omega

theorem tMap27_invol (x : G27) : tMap27 (tMap27 x) = x := by
  have hall : (List.finRange 9).all (fun a => (List.finRange 3).all (fun b =>
      tMap27 (tMap27 ⟨a, b⟩) == ⟨a, b⟩)) = true := by decide
  have h1 := (fin_forall_iff.mp hall) x.a
  have h2 := (fin_forall_iff.mp h1) x.b
  exact beq_iff_eq.mp h2

theorem tMap27_one : tMap27 one27 = one27 := by decide

theorem tMap27_mul (x y : G27) : tMap27 (mul27 x y) = mul27 (tMap27 x) (tMap27 y) := by
  have hall : (List.finRange 9).all (fun a1 => (List.finRange 3).all (fun b1 =>
      (List.finRange 9).all (fun a2 => (List.finRange 3).all (fun b2 =>
        tMap27 (mul27 ⟨a1, b1⟩ ⟨a2, b2⟩) == mul27 (tMap27 ⟨a1, b1⟩) (tMap27 ⟨a2, b2⟩))))) = true := by
    decide
  have h1 := (fin_forall_iff.mp hall) x.a
  have h2 := (fin_forall_iff.mp h1) x.b
  have h3 := (fin_forall_iff.mp h2) y.a
  have h4 := (fin_forall_iff.mp h3) y.b
  exact beq_iff_eq.mp h4

structure G3 where
  p : G27
  e : Bool
  deriving DecidableEq

instance : Grp G3 where
  one := ⟨one27, false⟩
  mul x y := ⟨mul27 x.p (if x.e then tMap27 y.p else y.p), x.e != y.e⟩
  inv x := ⟨if x.e then tMap27 (inv27 x.p) else inv27 x.p, x.e⟩
  mul_assoc x y z := by
    rcases x with ⟨px, ex⟩; rcases y with ⟨py, ey⟩; rcases z with ⟨pz, ez⟩
    cases ex <;> cases ey <;> cases ez <;>
      simp [mul27_assoc, tMap27_mul, tMap27_invol]
  one_mul x := by
    rcases x with ⟨px, ex⟩; cases ex <;> simp [one27_mul]
  mul_one x := by
    rcases x with ⟨px, ex⟩; cases ex <;> simp [mul27_one, tMap27_one]
  inv_mul_cancel x := by
    rcases x with ⟨px, ex⟩
    cases ex
    · simp [inv27_mul]
    · simp [← tMap27_mul, inv27_mul, tMap27_one]
  mul_inv_cancel x := by
    rcases x with ⟨px, ex⟩
    cases ex
    · simp [mul27_inv]
    · simp [tMap27_invol, mul27_inv]

def g3Gen : Fin 2 → G3
  | ⟨0, _⟩ => ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩⟩, true⟩
  | ⟨1, _⟩ => ⟨⟨⟨1, by omega⟩, ⟨0, by omega⟩⟩, false⟩

/-- Every element of <s1> has a = 0. -/
theorem g3_s1_a_zero {g : G3} (hg : (generated (fun x => x = g3Gen ⟨0, by omega⟩)).mem g) :
    g.p.a.val = 0 := by
  let H : Subgroup G3 := {
    mem := fun x => x.p.a.val = 0
    one_mem := rfl
    mul_mem := by
      intro x y hx hy
      rcases x with ⟨⟨⟨ax, hax⟩, ⟨bx, hbx⟩⟩, ex⟩
      rcases y with ⟨⟨⟨ay, hay⟩, ⟨by_, hby⟩⟩, ey⟩
      dsimp only at hx hy; subst hx; subst hy
      cases ex <;> simp [Grp.mul, mul27, tMap27]
    inv_mem := by
      intro x hx
      rcases x with ⟨⟨⟨ax, hax⟩, ⟨bx, hbx⟩⟩, ex⟩
      dsimp only at hx; subst hx
      cases ex <;> simp [Grp.inv, inv27, tMap27]
  }
  exact generated_le (H := H) (by rintro _ rfl; rfl) hg

/-- Every element of <s2> has b = 0 and e = false. -/
theorem g3_s2_b_e_zero {g : G3} (hg : (generated (fun x => x = g3Gen ⟨1, by omega⟩)).mem g) :
    g.p.b.val = 0 ∧ g.e = false := by
  let H : Subgroup G3 := {
    mem := fun x => x.p.b.val = 0 ∧ x.e = false
    one_mem := ⟨rfl, rfl⟩
    mul_mem := by
      rintro x y ⟨hbx, hex⟩ ⟨hby, hey⟩
      rcases x with ⟨⟨⟨ax, hax⟩, ⟨bx, hbx'⟩⟩, ex⟩
      rcases y with ⟨⟨⟨ay, hay⟩, ⟨by_, hby'⟩⟩, ey⟩
      dsimp only at hbx hex hby hey; subst hbx; subst hex; subst hby; subst hey
      exact ⟨rfl, rfl⟩
    inv_mem := by
      rintro x ⟨hbx, hex⟩
      rcases x with ⟨⟨⟨ax, hax⟩, ⟨bx, hbx'⟩⟩, ex⟩
      dsimp only at hbx hex; subst hbx; subst hex
      simp [Grp.inv, inv27]
  }
  exact generated_le (H := H) (by rintro _ rfl; exact ⟨rfl, rfl⟩) hg

theorem gpow_mem_gen {G : Type} [Grp G] (x : G) (n : Nat) :
    (generated (fun y => y = x)).mem (gpow x n) := by
  induction n with
  | zero => exact GenMem.one
  | succ k ih => exact GenMem.mul ih (GenMem.base rfl)

def g3Decomp (g : G3) : Fin 6 × Fin 9 :=
  let a := g.p.a.val
  let b := g.p.b.val
  if !g.e then
    let k : Fin 6 := match b with
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨4, by omega⟩
      | _ => ⟨2, by omega⟩
    let j : Fin 9 := ⟨(pow4mod9 ⟨(3 - b) % 3, Nat.mod_lt _ (by omega)⟩ * a) % 9, Nat.mod_lt _ (by omega)⟩
    (k, j)
  else
    let kb := (b + a) % 3
    let k : Fin 6 := match kb with
      | 0 => ⟨3, by omega⟩
      | 1 => ⟨1, by omega⟩
      | _ => ⟨5, by omega⟩
    let tj := (pow4mod9 ⟨(3 - kb) % 3, Nat.mod_lt _ (by omega)⟩ * a) % 9
    let j : Fin 9 := ⟨(2 * tj + if tj % 3 == 2 then 6 else 0) % 9, Nat.mod_lt _ (by omega)⟩
    (k, j)

theorem g3_flat_all (g : G3) :
    ∃ k : Fin 6, ∃ j : Fin 9,
      g = Grp.mul (gpow (g3Gen ⟨0, by omega⟩) k.val) (gpow (g3Gen ⟨1, by omega⟩) j.val) := by
  have hall : (List.finRange 9).all (fun a => (List.finRange 3).all (fun b =>
      [false, true].all (fun e =>
        let x : G3 := ⟨⟨a, b⟩, e⟩
        let kj := g3Decomp x
        x == Grp.mul (gpow (g3Gen ⟨0, by omega⟩) kj.1.val) (gpow (g3Gen ⟨1, by omega⟩) kj.2.val)))) = true := by
    decide
  have h1 := (fin_forall_iff.mp hall) g.p.a
  have h2 := (fin_forall_iff.mp h1) g.p.b
  have h3 : g = Grp.mul (gpow (g3Gen ⟨0, by omega⟩) (g3Decomp g).1.val)
                        (gpow (g3Gen ⟨1, by omega⟩) (g3Decomp g).2.val) := by
    rcases g with ⟨⟨a, b⟩, e⟩
    cases e
    · exact beq_iff_eq.mp (List.all_eq_true.mp h2 false (by simp))
    · exact beq_iff_eq.mp (List.all_eq_true.mp h2 true (by simp))
  exact ⟨(g3Decomp g).1, (g3Decomp g).2, h3⟩

/-- Complete proof that G3 is a finite chiral flat 3-polytope of type {6, 9}. -/
theorem g3_isChiralFlatPolytope : IsChiralFlatPolytope 3 (Nat.le_refl 3) G3 g3Gen where
  orders_ge_3 := by
    intro i
    have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      rcases i with ⟨v, hv⟩
      match v with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    rcases hi with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  rel_2_4 := by
    intro i j hi1 hij hj2
    have hi : i = 1 := by omega
    have hj : j = 2 := by omega
    subst hi; subst hj
    decide
  inter_2_5 := by
    apply inter25_rank3 g3Gen
    · intro i j hi1 hij hj2
      have hi : i = 1 := by omega
      have hj : j = 2 := by omega
      subst hi; subst hj; decide
    · decide
    · decide
    · intro g h1 h2
      have ha := g3_s1_a_zero h1
      have ⟨hb, he⟩ := g3_s2_b_e_zero h2
      rcases g with ⟨⟨⟨a, ha'⟩, ⟨b, hb'⟩⟩, e⟩
      dsimp only at ha hb he; subst ha; subst hb; subst he; rfl
  chiral_2_6 := by
    rintro ⟨η, hη1, hη2, _⟩
    let s1 : { x : G3 // (fullSubgroup g3Gen).mem x } :=
      ⟨g3Gen ⟨0, by omega⟩, gen_mem_full g3Gen ⟨0, by omega⟩⟩
    let s2 : { x : G3 // (fullSubgroup g3Gen).mem x } :=
      ⟨g3Gen ⟨1, by omega⟩, gen_mem_full g3Gen ⟨1, by omega⟩⟩
    have hη1' : η.toFun s1 = Grp.inv s1 := hη1
    have hη2' : η.toFun s2 = Grp.mul (Grp.mul s1 s1) s2 := hη2
    -- Witness relation in G3: s1^3 * s2 = s2^2 * s1
    have hrel : Grp.mul (Grp.mul s1 (Grp.mul s1 s1)) s2 = Grp.mul (Grp.mul s2 s2) s1 :=
      Subtype.ext (by decide)
    -- Apply η to both sides
    have hη_rel := congrArg η.toFun hrel
    simp only [η.map_mul, hη1', hη2'] at hη_rel
    have hval := congrArg Subtype.val hη_rel
    exact (by decide : Grp.mul (Grp.mul (Grp.inv (g3Gen ⟨0, by omega⟩))
      (Grp.mul (Grp.inv (g3Gen ⟨0, by omega⟩)) (Grp.inv (g3Gen ⟨0, by omega⟩))))
      (Grp.mul (Grp.mul (g3Gen ⟨0, by omega⟩) (g3Gen ⟨0, by omega⟩)) (g3Gen ⟨1, by omega⟩)) ≠
      Grp.mul (Grp.mul (Grp.mul (Grp.mul (g3Gen ⟨0, by omega⟩) (g3Gen ⟨0, by omega⟩)) (g3Gen ⟨1, by omega⟩))
      (Grp.mul (Grp.mul (g3Gen ⟨0, by omega⟩) (g3Gen ⟨0, by omega⟩)) (g3Gen ⟨1, by omega⟩)))
      (Grp.inv (g3Gen ⟨0, by omega⟩))) hval
  flat := by
    intro g _
    rcases g3_flat_all g with ⟨k, j, rfl⟩
    refine ⟨gpow (g3Gen ⟨0, by omega⟩) k.val, gpow (g3Gen ⟨1, by omega⟩) j.val, ?_, ?_, rfl⟩
    · apply generated_le (S := fun y => y = g3Gen ⟨0, by omega⟩)
        (H := polySubgroup g3Gen (fun x => 0 ≤ x ∧ x ≤ ((1 : Nat) : Int)))
      · rintro _ rfl
        exact gen_mem_polySubgroup g3Gen ⟨0, by omega⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      · exact gpow_mem_gen _ _
    · apply generated_le (S := fun y => y = g3Gen ⟨1, by omega⟩)
        (H := polySubgroup g3Gen (fun x => 1 ≤ x ∧ x ≤ ((2 : Nat) : Int)))
      · rintro _ rfl
        exact gen_mem_polySubgroup g3Gen ⟨1, by omega⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      · exact gpow_mem_gen _ _

-- ============================================================================
-- Section 4: Symmetric Group S3 and the Wreath Functor W(N) <= N^3 ⋊ S3
-- ============================================================================

inductive S3 where
  | e | a | a2 | b | ab | a2b
  deriving DecidableEq

def S3.mul : S3 → S3 → S3
  | .e, x => x
  | x, .e => x
  | .a, .a => .a2
  | .a, .a2 => .e
  | .a, .b => .ab
  | .a, .ab => .a2b
  | .a, .a2b => .b
  | .a2, .a => .e
  | .a2, .a2 => .a
  | .a2, .b => .a2b
  | .a2, .ab => .b
  | .a2, .a2b => .ab
  | .b, .a => .a2b
  | .b, .a2 => .ab
  | .b, .b => .e
  | .b, .ab => .a2
  | .b, .a2b => .a
  | .ab, .a => .b
  | .ab, .a2 => .a2b
  | .ab, .b => .a
  | .ab, .ab => .e
  | .ab, .a2b => .a2
  | .a2b, .a => .ab
  | .a2b, .a2 => .b
  | .a2b, .b => .a2
  | .a2b, .ab => .a
  | .a2b, .a2b => .e

def S3.inv : S3 → S3
  | .e => .e
  | .a => .a2
  | .a2 => .a
  | .b => .b
  | .ab => .ab
  | .a2b => .a2b

instance : Grp S3 where
  one := .e
  mul := S3.mul
  inv := S3.inv
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  inv_mul_cancel x := by cases x <;> rfl
  mul_inv_cancel x := by cases x <;> rfl

/-- Left action of S3 on N^3: (p • y)_i = y_{p^{-1}(i)}. -/
def S3.act {N : Type} : S3 → (N × N × N) → (N × N × N)
  | .e,   (y0, y1, y2) => (y0, y1, y2)
  | .a,   (y0, y1, y2) => (y2, y0, y1)
  | .a2,  (y0, y1, y2) => (y1, y2, y0)
  | .b,   (y0, y1, y2) => (y0, y2, y1)
  | .ab,  (y0, y1, y2) => (y1, y0, y2)
  | .a2b, (y0, y1, y2) => (y2, y1, y0)

theorem S3.act_e {N : Type} (v : N × N × N) : S3.act .e v = v := rfl

theorem S3.act_mul {N : Type} (p q : S3) (v : N × N × N) :
    S3.act (S3.mul p q) v = S3.act p (S3.act q v) := by
  rcases v with ⟨y0, y1, y2⟩
  cases p <;> cases q <;> rfl

structure Wreath (N : Type) where
  c0 : N
  c1 : N
  c2 : N
  p : S3
  deriving DecidableEq

def Wreath.mul {N : Type} [Grp N] (x y : Wreath N) : Wreath N :=
  let (py0, py1, py2) := S3.act x.p (y.c0, y.c1, y.c2)
  ⟨Grp.mul x.c0 py0, Grp.mul x.c1 py1, Grp.mul x.c2 py2, S3.mul x.p y.p⟩

def Wreath.inv {N : Type} [Grp N] (x : Wreath N) : Wreath N :=
  let (ix0, ix1, ix2) := S3.act (S3.inv x.p) (Grp.inv x.c0, Grp.inv x.c1, Grp.inv x.c2)
  ⟨ix0, ix1, ix2, S3.inv x.p⟩

instance {N : Type} [Grp N] : Grp (Wreath N) where
  one := ⟨Grp.one, Grp.one, Grp.one, .e⟩
  mul := Wreath.mul
  inv := Wreath.inv
  mul_assoc x y z := by
    rcases x with ⟨x0, x1, x2, px⟩
    rcases y with ⟨y0, y1, y2, py⟩
    rcases z with ⟨z0, z1, z2, pz⟩
    cases px <;> cases py <;> cases pz <;>
      simp [Wreath.mul, S3.act, S3.mul, Grp.mul_assoc]
  one_mul x := by
    rcases x with ⟨x0, x1, x2, px⟩
    cases px <;> simp [Wreath.mul, S3.act, S3.mul, Grp.one_mul]
  mul_one x := by
    rcases x with ⟨x0, x1, x2, px⟩
    cases px <;> simp [Wreath.mul, S3.act, S3.mul, Grp.mul_one]
  inv_mul_cancel x := by
    rcases x with ⟨x0, x1, x2, px⟩
    cases px <;> simp [Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv, Grp.inv_mul_cancel]
  mul_inv_cancel x := by
    rcases x with ⟨x0, x1, x2, px⟩
    cases px <;> simp [Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv, Grp.mul_inv_cancel]

def wDiag {N : Type} [Grp N] : Hom N (Wreath N) where
  toFun x := ⟨x, x, x, .e⟩
  map_mul _ _ := rfl

def wProjS3 {N : Type} [Grp N] : Hom (Wreath N) S3 where
  toFun x := x.p
  map_mul _ _ := rfl

def wMap {M N : Type} [Grp M] [Grp N] (f : Hom M N) : Hom (Wreath M) (Wreath N) where
  toFun x := ⟨f.toFun x.c0, f.toFun x.c1, f.toFun x.c2, x.p⟩
  map_mul a b := by
    rcases a with ⟨a0, a1, a2, pa⟩
    rcases b with ⟨b0, b1, b2, pb⟩
    cases pa <;> simp [Grp.mul, Wreath.mul, S3.act, f.map_mul]

/-- Wreath lift of a generating tuple alpha : Fin m -> N (m >= 1) to Fin (m + 1) -> Wreath N. -/
def wGen {N : Type} [Grp N] {m : Nat} (hm : 1 ≤ m) (alpha : Fin m → N) : Fin (m + 1) → Wreath N :=
  fun k =>
    match k.val with
    | 0 => ⟨Grp.one, Grp.one, Grp.one, .a⟩
    | 1 =>
      let a1 := alpha ⟨0, by omega⟩
      ⟨a1, Grp.one, Grp.inv a1, .b⟩
    | 2 =>
      if h : 1 < m then
        let a1 := alpha ⟨0, by omega⟩
        let a2 := alpha ⟨1, h⟩
        ⟨a2, Grp.mul (Grp.mul a1 a1) a2, Grp.mul a1 a2, .e⟩
      else Grp.one
    | j + 3 =>
      if h : j + 2 < m then
        let aj := alpha ⟨j + 2, h⟩
        ⟨aj, aj, aj, .e⟩
      else Grp.one

section WreathLemmas
variable {N : Type} [Grp N] {m : Nat} (hm : 1 ≤ m) (alpha : Fin m → N)

/-- Shorthand for generators of W(N). -/
theorem wGen_0 : wGen hm alpha ⟨0, by omega⟩ = ⟨Grp.one, Grp.one, Grp.one, .a⟩ := rfl

theorem wGen_1 :
    wGen hm alpha ⟨1, by omega⟩ =
      ⟨alpha ⟨0, by omega⟩, Grp.one, Grp.inv (alpha ⟨0, by omega⟩), .b⟩ := rfl

theorem wGen_2 (hm2 : 2 ≤ m) :
    wGen hm alpha ⟨2, by omega⟩ =
      ⟨alpha ⟨1, by omega⟩,
       Grp.mul (Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩)) (alpha ⟨1, by omega⟩),
       Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨1, by omega⟩), .e⟩ := by
  unfold wGen
  have h : 1 < m := by omega
  simp [h]

theorem wGen_ge3 {j : Nat} (hj : j + 2 < m) :
    wGen hm alpha ⟨j + 3, by omega⟩ =
      ⟨alpha ⟨j + 2, hj⟩, alpha ⟨j + 2, hj⟩, alpha ⟨j + 2, hj⟩, .e⟩ := by
  unfold wGen
  simp [hj]

theorem wGen_ge3_idx {k : Nat} (hk3 : 3 ≤ k) (hkm : k ≤ m) :
    wGen hm alpha ⟨k, by omega⟩ = wDiag.toFun (alpha ⟨k - 1, by omega⟩) := by
  have hfin : (⟨k, by omega⟩ : Fin (m + 1)) = ⟨(k - 3) + 3, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hfin, wGen_ge3 hm alpha (j := k - 3) (by omega)]
  have hfin2 : (⟨(k - 3) + 2, by omega⟩ : Fin m) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hfin2]; rfl

theorem wGen_s1_cube :
    Grp.mul (Grp.mul (wGen hm alpha ⟨0, by omega⟩) (wGen hm alpha ⟨0, by omega⟩))
            (wGen hm alpha ⟨0, by omega⟩) = Grp.one := by
  rw [wGen_0]
  simp [Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul, Grp.one]

theorem wGen_s2_sq (ha1 : Grp.mul (Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩))
                                   (alpha ⟨0, by omega⟩) = Grp.one) :
    Grp.mul (wGen hm alpha ⟨1, by omega⟩) (wGen hm alpha ⟨1, by omega⟩) =
      wDiag.toFun (Grp.inv (alpha ⟨0, by omega⟩)) := by
  have hsq : Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩) = Grp.inv (alpha ⟨0, by omega⟩) := by
    apply mul_right_cancel (a := alpha ⟨0, by omega⟩)
    rw [ha1, Grp.inv_mul_cancel]
  rw [wGen_1]
  simp [wDiag, Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul, Grp.mul_one, hsq]

theorem wGen_orders_ge_3
    (ha1 : Grp.mul (Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩))
                   (alpha ⟨0, by omega⟩) = Grp.one)
    (hord : ∀ i : Fin m, alpha i ≠ Grp.one ∧ Grp.mul (alpha i) (alpha i) ≠ Grp.one) :
    ∀ i : Fin (m + 1), wGen hm alpha i ≠ Grp.one ∧
      Grp.mul (wGen hm alpha i) (wGen hm alpha i) ≠ Grp.one := by
  intro ⟨k, hk⟩
  match k with
  | 0 =>
    constructor
    · intro h; have := congrArg Wreath.p h; cases this
    · intro h; have := congrArg Wreath.p h; cases this
  | 1 =>
    constructor
    · intro h; have := congrArg Wreath.p h; cases this
    · intro h
      have hsq := wGen_s2_sq hm alpha ha1
      rw [hsq] at h
      have hc0 := congrArg Wreath.c0 h
      have ha1_ne := (hord ⟨0, by omega⟩).1
      apply ha1_ne
      have : Grp.inv (alpha ⟨0, by omega⟩) = Grp.one := hc0
      rw [← inv_inv (alpha ⟨0, by omega⟩), this, inv_one]
  | 2 =>
    have hm2 : 2 ≤ m := by omega
    have hw2 := wGen_2 hm alpha hm2
    have heq : (⟨2, hk⟩ : Fin (m + 1)) = ⟨2, by omega⟩ := rfl
    rw [heq, hw2]
    constructor
    · intro h; exact (hord ⟨1, by omega⟩).1 (congrArg Wreath.c0 h)
    · intro h; exact (hord ⟨1, by omega⟩).2 (congrArg Wreath.c0 h)
  | j + 3 =>
    have hj : j + 2 < m := by omega
    have hwj := wGen_ge3 hm alpha hj
    have heq : (⟨j + 3, hk⟩ : Fin (m + 1)) = ⟨j + 3, by omega⟩ := rfl
    rw [heq, hwj]
    constructor
    · intro h; exact (hord ⟨j + 2, hj⟩).1 (congrArg Wreath.c0 h)
    · intro h; exact (hord ⟨j + 2, hj⟩).2 (congrArg Wreath.c0 h)

/-- Explicit formula for tau (wGen alpha) 2 j for 3 <= j <= m + 1:
    all three coordinates equal tau alpha 1 (j - 1), and p = S3.b! -/
theorem wGen_tau_2_j
    (_ha1 : Grp.mul (Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩))
                   (alpha ⟨0, by omega⟩) = Grp.one)
    {j : Nat} (hj3 : 3 ≤ j) (hjm : j ≤ m + 1) :
    tau (wGen hm alpha) 2 j =
      ⟨tau alpha 1 (j - 1), tau alpha 1 (j - 1), tau alpha 1 (j - 1), .b⟩ := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 2
    · subst hk2
      have hm2 : 2 ≤ m := by omega
      rw [tau_step (wGen hm alpha) (by omega) (Nat.le_refl 2) hjm,
          tau_self (wGen hm alpha) (by omega) (by omega)]
      have h1 : (⟨1, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ := rfl
      have h2 : (⟨2, by omega⟩ : Fin (m + 1)) = ⟨2, by omega⟩ := rfl
      rw [wGen_1 hm alpha, wGen_2 hm alpha hm2]
      have ht12 : tau alpha 1 2 = Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨1, by omega⟩) := by
        rw [tau_step alpha (Nat.le_refl 1) (Nat.le_refl 1) hm2,
            tau_self alpha (Nat.le_refl 1) hm]
      rw [ht12]
      simp [Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul, ← Grp.mul_assoc, Grp.inv_mul_cancel]
    · have hk3 : 3 ≤ k := by omega
      rw [tau_step (wGen hm alpha) (by omega) (by omega) hjm, ih hk3 (by omega),
          wGen_ge3_idx hm alpha hk3 (by omega)]
      have htk : tau alpha 1 k = Grp.mul (tau alpha 1 (k - 1)) (alpha ⟨k - 1, by omega⟩) := by
        have hstep := tau_step alpha (Nat.le_refl 1) (j := k - 1) (by omega) (by omega)
        exact Eq.trans (congrArg (tau alpha 1) (by omega)) hstep
      simp [wDiag, Grp.mul, Wreath.mul, S3.act, S3.mul, ← htk]

/-- Explicit formula for tau (wGen alpha) 3 j for 4 <= j <= m + 1. -/
theorem wGen_tau_3_j {j : Nat} (hj4 : 4 ≤ j) (hjm : j ≤ m + 1) :
    let a1 := alpha ⟨0, by omega⟩
    let t := tau alpha 2 (j - 1)
    tau (wGen hm alpha) 3 j = ⟨t, Grp.mul (Grp.mul a1 a1) t, Grp.mul a1 t, .e⟩ := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : k = 3
    · subst hk3
      have hm3 : 3 ≤ m := by omega
      rw [tau_step (wGen hm alpha) (by omega) (Nat.le_refl 3) hjm,
          tau_self (wGen hm alpha) (by omega) (by omega)]
      rw [wGen_2 hm alpha (by omega), wGen_ge3_idx hm alpha (Nat.le_refl 3) (by omega)]
      have ht23 : tau alpha 2 3 = Grp.mul (alpha ⟨1, by omega⟩) (alpha ⟨2, by omega⟩) := by
        rw [tau_step alpha (by omega) (Nat.le_refl 2) hm3,
            tau_self alpha (by omega) (by omega)]
      simp [ht23, wDiag, Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.mul_assoc]
    · have hk4 : 4 ≤ k := by omega
      rw [tau_step (wGen hm alpha) (by omega) (by omega) hjm, ih hk4 (by omega),
          wGen_ge3_idx hm alpha (by omega) (by omega)]
      have htk : tau alpha 2 k = Grp.mul (tau alpha 2 (k - 1)) (alpha ⟨k - 1, by omega⟩) := by
        have hstep := tau_step alpha (i := 2) (j := k - 1) (by omega) (by omega) (by omega)
        exact Eq.trans (congrArg (tau alpha 2) (by omega)) hstep
      simp [wDiag, Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.mul_assoc, ← htk]

/-- Explicit formula for tau (wGen alpha) i j for 4 <= i <= j <= m + 1: diagonal! -/
theorem wGen_tau_ge4 {i j : Nat} (hi4 : 4 ≤ i) (hij : i ≤ j) (hjm : j ≤ m + 1) :
    tau (wGen hm alpha) i j = wDiag.toFun (tau alpha (i - 1) (j - 1)) := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hik : i = k + 1
    · subst hik
      rw [tau_self (wGen hm alpha) (by omega) hjm, tau_self alpha (by omega) (by omega)]
      exact wGen_ge3_idx hm alpha (by omega) (by omega)
    · rw [tau_step (wGen hm alpha) (by omega) (by omega) hjm, ih (by omega) (by omega),
          wGen_ge3_idx hm alpha (by omega) (by omega), ← wDiag.map_mul]
      congr 1
      have hstep := tau_step alpha (i := i - 1) (j := k - 1) (by omega) (by omega) (by omega)
      exact (Eq.trans (congrArg (tau alpha (i - 1)) (by omega)) hstep).symm

/-- Relations (2.4) lift through W(N). -/
theorem wGen_rel_2_4
    (ha1 : Grp.mul (Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩))
                   (alpha ⟨0, by omega⟩) = Grp.one)
    (hr : Rel24 alpha) :
    Rel24 (wGen hm alpha) := by
  intro i j hi1 hij hjm
  match i with
  | 0 => omega
  | 1 =>
    by_cases hj2 : j = 2
    · subst hj2
      rw [tau_step (wGen hm alpha) (Nat.le_refl 1) (Nat.le_refl 1) hjm,
          tau_self (wGen hm alpha) (Nat.le_refl 1) (by omega),
          wGen_0 hm alpha, wGen_1 hm alpha]
      simp [Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul, Grp.mul_one,
            Grp.inv_mul_cancel, Grp.mul_inv_cancel, Grp.one]
    · have hj3 : 3 ≤ j := by omega
      rw [tau_split (wGen hm alpha) (Nat.le_refl 1) (Nat.le_refl 1) (by omega) hjm,
          tau_self (wGen hm alpha) (Nat.le_refl 1) (by omega),
          wGen_0 hm alpha, wGen_tau_2_j hm alpha ha1 hj3 hjm]
      have hsq : Grp.mul (tau alpha 1 (j - 1)) (tau alpha 1 (j - 1)) = Grp.one :=
        hr 1 (j - 1) (Nat.le_refl 1) (by omega) (by omega)
      simp [Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul, hsq, Grp.one]
  | 2 =>
    have hj3 : 3 ≤ j := by omega
    rw [wGen_tau_2_j hm alpha ha1 hj3 hjm]
    have hsq : Grp.mul (tau alpha 1 (j - 1)) (tau alpha 1 (j - 1)) = Grp.one :=
      hr 1 (j - 1) (Nat.le_refl 1) (by omega) (by omega)
    simp [Grp.mul, Wreath.mul, S3.act, S3.mul, hsq, Grp.one]
  | 3 =>
    have hj4 : 4 ≤ j := by omega
    rw [wGen_tau_3_j hm alpha hj4 hjm]
    let a1 := alpha ⟨0, by omega⟩
    let t := tau alpha 2 (j - 1)
    have ht_sq : Grp.mul t t = Grp.one := hr 2 (j - 1) (by omega) (by omega) (by omega)
    have ha1t_eq : Grp.mul a1 t = tau alpha 1 (j - 1) := by
      rw [tau_split alpha (Nat.le_refl 1) (Nat.le_refl 1) (by omega) (by omega),
          tau_self alpha (Nat.le_refl 1) hm]
    have ha1t_sq : Grp.mul (Grp.mul a1 t) (Grp.mul a1 t) = Grp.one := by
      rw [ha1t_eq]; exact hr 1 (j - 1) (Nat.le_refl 1) (by omega) (by omega)
    have ha12_t_sq : Grp.mul (Grp.mul (Grp.mul a1 a1) t) (Grp.mul (Grp.mul a1 a1) t) = Grp.one := by
      -- Since (a1 * t)^2 = 1 and t^2 = 1, we have t * a1 * t = a1^-1 = a1^2, so t * a1^2 * t = a1.
      have htat : Grp.mul t (Grp.mul a1 t) = Grp.mul a1 a1 := by
        have h1 : Grp.mul a1 (Grp.mul t (Grp.mul a1 t)) = Grp.one := by
          rw [← Grp.mul_assoc]; exact ha1t_sq
        apply mul_left_cancel (a := a1)
        rw [h1, ← Grp.mul_assoc, ha1]
      have hta12t : Grp.mul t (Grp.mul (Grp.mul a1 a1) t) = a1 := by
        calc Grp.mul t (Grp.mul (Grp.mul a1 a1) t)
            = Grp.mul (Grp.mul t (Grp.mul a1 t)) (Grp.mul t (Grp.mul a1 t)) := by
              rw [Grp.mul_assoc t (Grp.mul a1 t), ← Grp.mul_assoc (Grp.mul a1 t) t,
                  Grp.mul_assoc a1 t t, ht_sq, Grp.mul_one, ← Grp.mul_assoc a1 a1 t]
          _ = Grp.mul (Grp.mul a1 a1) (Grp.mul a1 a1) := by rw [htat]
          _ = Grp.mul (Grp.mul (Grp.mul a1 a1) a1) a1 := by rw [← Grp.mul_assoc]
          _ = a1 := by rw [ha1, Grp.one_mul]
      calc Grp.mul (Grp.mul (Grp.mul a1 a1) t) (Grp.mul (Grp.mul a1 a1) t)
          = Grp.mul (Grp.mul a1 a1) (Grp.mul t (Grp.mul (Grp.mul a1 a1) t)) := by
            rw [Grp.mul_assoc]
        _ = Grp.mul (Grp.mul a1 a1) a1 := by rw [hta12t]
        _ = Grp.one := ha1
    simp only [Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one]
    exact Wreath.mk.injEq _ _ _ _ _ _ _ _ |>.mpr ⟨ht_sq, ha12_t_sq, ha1t_sq, rfl⟩
  | k + 4 =>
    rw [wGen_tau_ge4 hm alpha (by omega) (by omega) hjm, ← wDiag.map_mul]
    have hsq : Grp.mul (tau alpha (k + 3) (j - 1)) (tau alpha (k + 3) (j - 1)) = Grp.one :=
      hr (k + 3) (j - 1) (by omega) (by omega) (by omega)
    have hk4 : k + 4 - 1 = k + 3 := by omega
    rw [hk4, hsq, wDiag.map_one]

/-- Key permutation relations for (0, 2)-flatness of W(N):
    every element of <s2, ..., s_{k+1}> commutes past <s1> into <s1> * <s2, ..., s_{k+1}>. -/
theorem wGen_s2_mul_s1
    (_ha1 : Grp.mul (Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩))
                   (alpha ⟨0, by omega⟩) = Grp.one) :
    let s1 := wGen hm alpha ⟨0, by omega⟩
    let s2 := wGen hm alpha ⟨1, by omega⟩
    Grp.mul s2 s1 = Grp.mul (Grp.mul s1 s1) (Grp.inv s2) := by
  dsimp only
  rw [wGen_0, wGen_1]
  simp [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
        Grp.one_mul, Grp.mul_one, inv_one, inv_inv]

theorem wGen_s2_mul_s1_sq
    (ha1 : Grp.mul (Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩))
                   (alpha ⟨0, by omega⟩) = Grp.one) :
    let s1 := wGen hm alpha ⟨0, by omega⟩
    let s2 := wGen hm alpha ⟨1, by omega⟩
    Grp.mul s2 (Grp.mul s1 s1) = Grp.mul s1 (Grp.mul (Grp.mul s2 s2) s2) := by
  dsimp only
  have hsq : Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩) = Grp.inv (alpha ⟨0, by omega⟩) := by
    apply mul_right_cancel (a := alpha ⟨0, by omega⟩); rw [ha1, Grp.inv_mul_cancel]
  have hcube_inv : Grp.mul (Grp.inv (alpha ⟨0, by omega⟩)) (Grp.inv (alpha ⟨0, by omega⟩)) = alpha ⟨0, by omega⟩ := by
    rw [← hsq, ← Grp.mul_assoc, ha1, Grp.one_mul]
  rw [wGen_0, wGen_1]
  simp [Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul, Grp.mul_one,
        hsq, Grp.inv_mul_cancel, hcube_inv]

theorem wGen_s3_conj_s1 (hm2 : 2 ≤ m)
    (ha1 : Grp.mul (Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩))
                   (alpha ⟨0, by omega⟩) = Grp.one) :
    let s1 := wGen hm alpha ⟨0, by omega⟩
    let s2 := wGen hm alpha ⟨1, by omega⟩
    let s3 := wGen hm alpha ⟨2, by omega⟩
    Grp.mul s3 s1 = Grp.mul s1 (Grp.mul (Grp.mul s2 s2) s3) := by
  dsimp only
  have hsq : Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩) = Grp.inv (alpha ⟨0, by omega⟩) := by
    apply mul_right_cancel (a := alpha ⟨0, by omega⟩); rw [ha1, Grp.inv_mul_cancel]
  have hcube_inv : Grp.mul (Grp.inv (alpha ⟨0, by omega⟩)) (Grp.inv (alpha ⟨0, by omega⟩)) = alpha ⟨0, by omega⟩ := by
    rw [← hsq, ← Grp.mul_assoc, ha1, Grp.one_mul]
  rw [wGen_s2_sq hm alpha ha1, wGen_0, wGen_2 hm alpha hm2]
  simp [wDiag, Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul, Grp.mul_one,
        ← Grp.mul_assoc, hsq, Grp.inv_mul_cancel, hcube_inv]

/-- General flatness decomposition for any prefix <s1, ..., s_k> (1 <= k <= m + 1):
    <s1, ..., s_k> = <s1> * <s2, ..., s_k>. -/
theorem wGen_prefix_flat
    (ha1 : Grp.mul (Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩))
                   (alpha ⟨0, by omega⟩) = Grp.one)
    {k : Nat} (_hk1 : 1 ≤ k) (hkm : k ≤ m + 1)
    {g : Wreath N}
    (hg : (polySubgroup (wGen hm alpha) (fun x => 0 ≤ x ∧ x ≤ (k : Int))).mem g) :
    ∃ r : Fin 3, ∃ v : Wreath N,
      (polySubgroup (wGen hm alpha) (fun x => 1 ≤ x ∧ x ≤ (k : Int))).mem v ∧
      g = Grp.mul (gpow (wGen hm alpha ⟨0, by omega⟩) r.val) v := by
  let s1 := wGen hm alpha ⟨0, by omega⟩
  let V := polySubgroup (wGen hm alpha) (fun x => 1 ≤ x ∧ x ≤ (k : Int))
  have hs1_cube : Grp.mul (Grp.mul s1 s1) s1 = Grp.one := wGen_s1_cube hm alpha
  -- Helper: s1^r * s1^q = s1^((r + q) % 3)
  have hs1_add : ∀ r q : Fin 3,
      Grp.mul (gpow s1 r.val) (gpow s1 q.val) = gpow s1 ((r.val + q.val) % 3) := by
    intro ⟨r, hr⟩ ⟨q, hq⟩
    match r, q with
    | 0, 0 | 0, 1 | 0, 2 => simp [gpow, Grp.one_mul]
    | 1, 0 | 2, 0 => simp [gpow, Grp.mul_one]
    | 1, 1 => simp [gpow, Grp.one_mul]
    | 1, 2 => simp [gpow, Grp.one_mul, ← Grp.mul_assoc, hs1_cube]
    | 2, 1 => simp [gpow, Grp.one_mul, hs1_cube]
    | 2, 2 =>
      simp only [gpow, Grp.one_mul]
      calc Grp.mul (Grp.mul s1 s1) (Grp.mul s1 s1)
          = Grp.mul (Grp.mul (Grp.mul s1 s1) s1) s1 := by rw [← Grp.mul_assoc]
        _ = s1 := by rw [hs1_cube, Grp.one_mul]
  -- Helper: any v in V satisfies v * s1^r = s1^r' * v' with v' in V!
  have hcomm_gen : ∀ (i : Nat) (hi2 : 2 ≤ i) (hik : i ≤ k) (r : Fin 3),
      ∃ r' : Fin 3, ∃ v' : Wreath N, V.mem v' ∧
        Grp.mul (wGen hm alpha ⟨i - 1, by omega⟩) (gpow s1 r.val) =
          Grp.mul (gpow s1 r'.val) v' := by
    intro i hi2 hik ⟨r, hr⟩
    match r with
    | 0 =>
      refine ⟨⟨0, by omega⟩, wGen hm alpha ⟨i - 1, by omega⟩, ?_, by simp [gpow, Grp.mul_one, Grp.one_mul]⟩
      exact gen_mem_polySubgroup (wGen hm alpha) ⟨i - 1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
    | 1 =>
      match i with
      | 0 | 1 => omega
      | 2 =>
        let s2 := wGen hm alpha ⟨1, by omega⟩
        have hs2V : V.mem s2 :=
          gen_mem_polySubgroup (wGen hm alpha) ⟨1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        refine ⟨⟨2, by omega⟩, Grp.inv s2, V.inv_mem hs2V, ?_⟩
        simp only [gpow, Grp.one_mul]
        exact wGen_s2_mul_s1 hm alpha ha1
      | 3 =>
        have hm2 : 2 ≤ m := by omega
        let s2 := wGen hm alpha ⟨1, by omega⟩
        let s3 := wGen hm alpha ⟨2, by omega⟩
        have hs2V : V.mem s2 :=
          gen_mem_polySubgroup (wGen hm alpha) ⟨1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        have hs3V : V.mem s3 :=
          gen_mem_polySubgroup (wGen hm alpha) ⟨2, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        refine ⟨⟨1, by omega⟩, Grp.mul (Grp.mul s2 s2) s3, V.mul_mem (V.mul_mem hs2V hs2V) hs3V, ?_⟩
        simp only [gpow, Grp.one_mul]
        exact wGen_s3_conj_s1 hm alpha hm2 ha1
      | j + 4 =>
        have hj : j + 2 < m := by omega
        have hsiV : V.mem (wGen hm alpha ⟨j + 3, by omega⟩) :=
          gen_mem_polySubgroup (wGen hm alpha) ⟨j + 3, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        refine ⟨⟨1, by omega⟩, wGen hm alpha ⟨j + 3, by omega⟩, hsiV, ?_⟩
        simp only [gpow, Grp.one_mul, s1]
        have hfin : (⟨j + 4 - 1, by omega⟩ : Fin (m + 1)) = ⟨j + 3, by omega⟩ := Fin.ext rfl
        rw [hfin, wGen_ge3 hm alpha hj, wGen_0]
        simp [Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul, Grp.mul_one]
    | 2 =>
      match i with
      | 0 | 1 => omega
      | 2 =>
        let s2 := wGen hm alpha ⟨1, by omega⟩
        have hs2V : V.mem s2 :=
          gen_mem_polySubgroup (wGen hm alpha) ⟨1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        refine ⟨⟨1, by omega⟩, Grp.mul (Grp.mul s2 s2) s2, V.mul_mem (V.mul_mem hs2V hs2V) hs2V, ?_⟩
        simp only [gpow, Grp.one_mul]
        exact wGen_s2_mul_s1_sq hm alpha ha1
      | 3 =>
        have hm2 : 2 ≤ m := by omega
        let s2 := wGen hm alpha ⟨1, by omega⟩
        let s3 := wGen hm alpha ⟨2, by omega⟩
        have hs2V : V.mem s2 :=
          gen_mem_polySubgroup (wGen hm alpha) ⟨1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        have hs3V : V.mem s3 :=
          gen_mem_polySubgroup (wGen hm alpha) ⟨2, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        have hs2sq_comm : Grp.mul (Grp.mul s2 s2) s1 = Grp.mul s1 (Grp.mul s2 s2) := by
          rw [wGen_s2_sq hm alpha ha1]
          dsimp only [s1]; rw [wGen_0]
          simp [wDiag, Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul, Grp.mul_one]
        refine ⟨⟨2, by omega⟩, Grp.mul (Grp.mul s2 s2) (Grp.mul (Grp.mul s2 s2) s3),
          V.mul_mem (V.mul_mem hs2V hs2V) (V.mul_mem (V.mul_mem hs2V hs2V) hs3V), ?_⟩
        simp only [gpow, Grp.one_mul]
        calc Grp.mul s3 (Grp.mul s1 s1)
            = Grp.mul (Grp.mul s3 s1) s1 := by rw [Grp.mul_assoc]
          _ = Grp.mul (Grp.mul s1 (Grp.mul (Grp.mul s2 s2) s3)) s1 := by
              rw [wGen_s3_conj_s1 hm alpha hm2 ha1]
          _ = Grp.mul s1 (Grp.mul (Grp.mul s2 s2) (Grp.mul s3 s1)) := by
              rw [Grp.mul_assoc, Grp.mul_assoc]
          _ = Grp.mul s1 (Grp.mul (Grp.mul s2 s2) (Grp.mul s1 (Grp.mul (Grp.mul s2 s2) s3))) := by
              rw [wGen_s3_conj_s1 hm alpha hm2 ha1]
          _ = Grp.mul (Grp.mul s1 s1) (Grp.mul (Grp.mul s2 s2) (Grp.mul (Grp.mul s2 s2) s3)) := by
              rw [← Grp.mul_assoc (Grp.mul s2 s2) s1, hs2sq_comm, Grp.mul_assoc s1 s1, Grp.mul_assoc]
      | j + 4 =>
        have hj : j + 2 < m := by omega
        have hsiV : V.mem (wGen hm alpha ⟨j + 3, by omega⟩) :=
          gen_mem_polySubgroup (wGen hm alpha) ⟨j + 3, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        refine ⟨⟨2, by omega⟩, wGen hm alpha ⟨j + 3, by omega⟩, hsiV, ?_⟩
        simp only [gpow, Grp.one_mul, s1]
        have hfin : (⟨j + 4 - 1, by omega⟩ : Fin (m + 1)) = ⟨j + 3, by omega⟩ := Fin.ext rfl
        rw [hfin, wGen_ge3 hm alpha hj, wGen_0]
        simp [Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul, Grp.mul_one]
  -- Lift hcomm_gen to inverses of generators, then to all of V:
  have hcomm_V : ∀ v : Wreath N, V.mem v → ∀ r : Fin 3,
      ∃ r' : Fin 3, ∃ v' : Wreath N, V.mem v' ∧
        Grp.mul v (gpow s1 r.val) = Grp.mul (gpow s1 r'.val) v' := by
    -- Show the set of v satisfying the property for all r is a subgroup containing all generators of V.
    let H : Subgroup (Wreath N) := {
      mem := fun v => V.mem v ∧ ∀ r : Fin 3, ∃ r' : Fin 3, ∃ v' : Wreath N, V.mem v' ∧
        Grp.mul v (gpow s1 r.val) = Grp.mul (gpow s1 r'.val) v'
      one_mem := ⟨V.one_mem, fun r => ⟨r, Grp.one, V.one_mem, by rw [Grp.one_mul, Grp.mul_one]⟩⟩
      mul_mem := by
        rintro x y ⟨hxV, hx⟩ ⟨hyV, hy⟩
        refine ⟨V.mul_mem hxV hyV, fun r => ?_⟩
        rcases hy r with ⟨r1, v1, hv1, heq1⟩
        rcases hx r1 with ⟨r2, v2, hv2, heq2⟩
        refine ⟨r2, Grp.mul v2 v1, V.mul_mem hv2 hv1, ?_⟩
        rw [Grp.mul_assoc, heq1, ← Grp.mul_assoc, heq2, Grp.mul_assoc]
      inv_mem := by
        rintro x ⟨hxV, hx⟩
        refine ⟨V.inv_mem hxV, fun r => ?_⟩
        -- Since {0, 1, 2} is finite and r |-> r' is injective (otherwise x * s1^(r1-r2) in V, impossible since s1^1, s1^2 not in V? Wait: just check!).
        -- Actually even simpler: r' is determined by projS3(x * s1^r) = projS3(x) * a^r = a^{r'} * projS3(v')!
        -- Wait: we only need: for ANY x in H, x^-1 * s1^r = s1^{r''} * v''!
        -- Since projS3(v') in {e, b}, a^{r'} is uniquely determined by projS3(x) and r:
        -- specifically, let r0 be the unique element of Fin 3 such that (hx r0) has r' = r!
        -- Check: if r' = r1 for r = 0, r' = r2 for r = 1, r' = r3 for r = 2, are r1, r2, r3 all distinct?
        -- YES! Because if r'_a = r'_b, then x * s1^a = s1^{r'} * va and x * s1^b = s1^{r'} * vb,
        -- so s1^(a - b) = x^-1 * s1^{r'} * va * vb^-1 * s1^{-r'} * x? No:
        -- (s1^{r'} * va)^-1 * (s1^{r'} * vb) = va^-1 * vb in V, AND equals s1^(b - a)!
        -- Wait: projS3(V) <= {e, b}, so s1^(b-a) in V => a^(b-a) in {e, b} => b = a!
        have hV_S3 : ∀ u : Wreath N, V.mem u → u.p = .e ∨ u.p = .b := by
          intro u hu
          induction hu with
          | base hs =>
            rcases hs with ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
            have hi2 : 2 ≤ i := by omega
            have hstep_S3 : ∀ t : Nat, i ≤ t → t ≤ m + 1 →
                (tau (wGen hm alpha) i t).p = .e ∨ (tau (wGen hm alpha) i t).p = .b := by
              intro t hit htm
              induction t with
              | zero => omega
              | succ t' iht =>
                by_cases h' : i = t' + 1
                · subst h'
                  rw [tau_self (wGen hm alpha) (by omega) htm]
                  match t' with
                  | 0 => omega
                  | 1 => exact Or.inr rfl
                  | 2 =>
                    have : 2 ≤ m := by omega
                    rw [wGen_2 hm alpha this]; exact Or.inl rfl
                  | q + 3 =>
                    have hfin : (⟨q + 3 + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨q + 3, by omega⟩ := Fin.ext rfl
                    rw [hfin, wGen_ge3 hm alpha (j := q) (by omega)]; exact Or.inl rfl
                · rw [tau_step (wGen hm alpha) (by omega) (by omega) htm]
                  have h1 := iht (by omega) (by omega)
                  have h2 : (wGen hm alpha ⟨t', by omega⟩).p = .e ∨ (wGen hm alpha ⟨t', by omega⟩).p = .b := by
                    match t' with
                    | 0 => omega
                    | 1 => exact Or.inr rfl
                    | 2 =>
                      have : 2 ≤ m := by omega
                      rw [wGen_2 hm alpha this]; exact Or.inl rfl
                    | q + 3 =>
                      rw [wGen_ge3 hm alpha (j := q) (by omega)]; exact Or.inl rfl
                  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
                    simp [Grp.mul, Wreath.mul, h1, h2, S3.mul]
            exact hstep_S3 j hij hjm
          | one => exact Or.inl rfl
          | @mul u1 u2 _ _ ih1 ih2 =>
            change S3.mul u1.p u2.p = .e ∨ S3.mul u1.p u2.p = .b
            rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2 <;> rw [h1, h2]
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl rfl
          | @inv u1 _ ih =>
            change S3.inv u1.p = .e ∨ S3.inv u1.p = .b
            rcases ih with h1 | h1 <;> rw [h1]
            · exact Or.inl rfl
            · exact Or.inr rfl
        -- By pigeonhole on Fin 3, some r0 maps to r!
        rcases hx ⟨0, by omega⟩ with ⟨r0', v0, hv0, heq0⟩
        rcases hx ⟨1, by omega⟩ with ⟨r1', v1, hv1, heq1⟩
        rcases hx ⟨2, by omega⟩ with ⟨r2', v2, hv2, heq2⟩
        have hinj : ∀ (a b : Fin 3) (ra rb : Fin 3) (va vb : Wreath N),
            V.mem va → V.mem vb →
            Grp.mul x (gpow s1 a.val) = Grp.mul (gpow s1 ra.val) va →
            Grp.mul x (gpow s1 b.val) = Grp.mul (gpow s1 rb.val) vb →
            ra = rb → a = b := by
          intro a b ra rb va vb hva hvb ha hb hrab
          subst hrab
          have hmem : V.mem (Grp.mul (Grp.inv (gpow s1 a.val)) (gpow s1 b.val)) := by
            have heq : Grp.mul (Grp.inv (gpow s1 a.val)) (gpow s1 b.val) = Grp.mul (Grp.inv va) vb := by
              have h1 : Grp.mul (Grp.inv (Grp.mul x (gpow s1 a.val))) (Grp.mul x (gpow s1 b.val)) =
                        Grp.mul (Grp.inv (Grp.mul (gpow s1 ra.val) va)) (Grp.mul (gpow s1 ra.val) vb) := by
                rw [ha, hb]
              simp only [mul_inv_rev, Grp.mul_assoc, inv_mul_cancel_left] at h1
              exact h1
            rw [heq]; exact V.mul_mem (V.inv_mem hva) hvb
          have hp := hV_S3 _ hmem
          rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
          match av, bv with
          | 0, 0 | 1, 1 | 2, 2 => rfl
          | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
            dsimp only [gpow, s1] at hp
            rw [wGen_0] at hp
            simp [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv, Grp.one] at hp
        have hne01 : r0' ≠ r1' := fun h => by
          have := hinj ⟨0, by omega⟩ ⟨1, by omega⟩ r0' r1' v0 v1 hv0 hv1 heq0 heq1 h
          cases this
        have hne02 : r0' ≠ r2' := fun h => by
          have := hinj ⟨0, by omega⟩ ⟨2, by omega⟩ r0' r2' v0 v2 hv0 hv2 heq0 heq2 h
          cases this
        have hne12 : r1' ≠ r2' := fun h => by
          have := hinj ⟨1, by omega⟩ ⟨2, by omega⟩ r1' r2' v1 v2 hv1 hv2 heq1 heq2 h
          cases this
        have hsurj : r = r0' ∨ r = r1' ∨ r = r2' := by
          rcases r with ⟨rv, hrv⟩; rcases r0' with ⟨v0', hv0'⟩
          rcases r1' with ⟨v1', hv1'⟩; rcases r2' with ⟨v2', hv2'⟩
          have h01 : v0' ≠ v1' := fun h => hne01 (Fin.ext h)
          have h02 : v0' ≠ v2' := fun h => hne02 (Fin.ext h)
          have h12 : v1' ≠ v2' := fun h => hne12 (Fin.ext h)
          by_cases h0 : rv = v0'
          · exact Or.inl (Fin.ext h0)
          · by_cases h1 : rv = v1'
            · exact Or.inr (Or.inl (Fin.ext h1))
            · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
        -- If x * s1^q = s1^r * vq, then x^-1 * s1^r = s1^q * vq^-1!
        have hflip : ∀ (q : Fin 3) (vq : Wreath N), V.mem vq →
            Grp.mul x (gpow s1 q.val) = Grp.mul (gpow s1 r.val) vq →
            ∃ r' : Fin 3, ∃ v' : Wreath N, V.mem v' ∧
              Grp.mul (Grp.inv x) (gpow s1 r.val) = Grp.mul (gpow s1 r'.val) v' := by
          intro q vq hvq heq
          refine ⟨q, Grp.inv vq, V.inv_mem hvq, ?_⟩
          apply mul_left_cancel (a := x)
          rw [mul_inv_cancel_left, ← Grp.mul_assoc, heq, mul_inv_cancel_right]
        rcases hsurj with h | h | h
        · subst h; exact hflip ⟨0, by omega⟩ v0 hv0 heq0
        · subst h; exact hflip ⟨1, by omega⟩ v1 hv1 heq1
        · subst h; exact hflip ⟨2, by omega⟩ v2 hv2 heq2
    }
    -- Show every generator tau_{i,j} of V is in H (since it's a product of wGen (t-1) for 2 <= t <= k).
    have hV_le_H : ∀ u : Wreath N, V.mem u → H.mem u := by
      intro u hu
      apply generated_le (H := H) _ hu
      rintro x ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
      have hi2 : 2 ≤ i := by omega
      have hjk : j ≤ k := by omega
      clear hiI hjI
      induction j with
      | zero => omega
      | succ t iht =>
        by_cases hit : i = t + 1
        · subst hit
          rw [tau_self (wGen hm alpha) (by omega) hjm]
          exact ⟨gen_mem_polySubgroup (wGen hm alpha) ⟨t, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩,
                 hcomm_gen (t + 1) (by omega) hjk⟩
        · rw [tau_step (wGen hm alpha) (by omega) (by omega) hjm]
          exact H.mul_mem (iht (by omega) (by omega) (by omega))
            ⟨gen_mem_polySubgroup (wGen hm alpha) ⟨t, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩,
             hcomm_gen (t + 1) (by omega) hjk⟩
    exact fun v hv => (hV_le_H v hv).2
  -- Finally, show { s1^r * v | r : Fin 3, v in V } is a subgroup containing all generators of <s1, ..., s_k>!
  let P : Subgroup (Wreath N) := {
    mem := fun x => ∃ r : Fin 3, ∃ v : Wreath N, V.mem v ∧ x = Grp.mul (gpow s1 r.val) v
    one_mem := ⟨⟨0, by omega⟩, Grp.one, V.one_mem, by simp [gpow, Grp.one_mul]⟩
    mul_mem := by
      rintro x y ⟨r1, v1, hv1, rfl⟩ ⟨r2, v2, hv2, rfl⟩
      rcases hcomm_V v1 hv1 r2 with ⟨r2', v1', hv1', heq⟩
      refine ⟨⟨(r1.val + r2'.val) % 3, Nat.mod_lt _ (by omega)⟩, Grp.mul v1' v2, V.mul_mem hv1' hv2, ?_⟩
      rw [Grp.mul_assoc, ← Grp.mul_assoc v1, heq, ← Grp.mul_assoc, ← Grp.mul_assoc (gpow s1 r1.val), hs1_add r1 r2', Grp.mul_assoc]
    inv_mem := by
      rintro x ⟨r, v, hv, rfl⟩
      let r_inv : Fin 3 := ⟨(3 - r.val) % 3, Nat.mod_lt _ (by omega)⟩
      have hrinv : Grp.inv (gpow s1 r.val) = gpow s1 r_inv.val := by
        apply inv_eq_of_mul_eq_one
        rw [hs1_add r r_inv]
        dsimp only [r_inv]
        rcases r with ⟨rv, hrv⟩
        match rv with
        | 0 | 1 | 2 => simp [gpow]
      rcases hcomm_V (Grp.inv v) (V.inv_mem hv) r_inv with ⟨r', v', hv', heq⟩
      refine ⟨r', v', hv', ?_⟩
      rw [mul_inv_rev, hrinv, heq]
  }
  apply generated_le (H := P) _ hg
  rintro x ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
  have hjk : j ≤ k := by omega
  clear hiI hjI
  induction j with
  | zero => omega
  | succ t iht =>
    by_cases hit : i = t + 1
    · subst hit
      rw [tau_self (wGen hm alpha) (by omega) hjm]
      by_cases ht0 : t = 0
      · subst ht0
        exact ⟨⟨1, by omega⟩, Grp.one, V.one_mem, by simp [gpow, Grp.one_mul, Grp.mul_one, s1]⟩
      · exact ⟨⟨0, by omega⟩, wGen hm alpha ⟨t, by omega⟩,
          gen_mem_polySubgroup (wGen hm alpha) ⟨t, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩,
          by simp [gpow, Grp.one_mul]⟩
    · rw [tau_step (wGen hm alpha) (by omega) (by omega) hjm]
      apply P.mul_mem (iht (by omega) (by omega) (by omega))
      by_cases ht0 : t = 0
      · omega
      · exact ⟨⟨0, by omega⟩, wGen hm alpha ⟨t, by omega⟩,
          gen_mem_polySubgroup (wGen hm alpha) ⟨t, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩,
          by simp [gpow, Grp.one_mul]⟩

/-- S3 projection of G_0 = <s2, ..., s_{m+1}> lies in {e, b}. -/
theorem wGen_G0_projS3 {g : Wreath N}
    (hg : (polySubgroup (wGen hm alpha) (fun x => 1 ≤ x ∧ x ≤ ((m + 1 : Nat) : Int))).mem g) :
    g.p = .e ∨ g.p = .b := by
  induction hg with
  | base hs =>
    rcases hs with ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
    have hi2 : 2 ≤ i := by omega
    clear hiI hjI
    induction j with
    | zero => omega
    | succ t iht =>
      by_cases hit : i = t + 1
      · subst hit
        rw [tau_self (wGen hm alpha) (by omega) hjm]
        match t with
        | 0 => omega
        | 1 => exact Or.inr rfl
        | 2 =>
          have : 2 ≤ m := by omega
          rw [wGen_2 hm alpha this]; exact Or.inl rfl
        | q + 3 =>
          have hfin : (⟨q + 3 + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨q + 3, by omega⟩ := Fin.ext rfl
          rw [hfin, wGen_ge3 hm alpha (j := q) (by omega)]; exact Or.inl rfl
      · rw [tau_step (wGen hm alpha) (by omega) (by omega) hjm]
        have h1 := iht (by omega) (by omega)
        have h2 : (wGen hm alpha ⟨t, by omega⟩).p = .e ∨ (wGen hm alpha ⟨t, by omega⟩).p = .b := by
          match t with
          | 0 => omega
          | 1 => exact Or.inr rfl
          | 2 =>
            have : 2 ≤ m := by omega
            rw [wGen_2 hm alpha this]; exact Or.inl rfl
          | q + 3 =>
            rw [wGen_ge3 hm alpha (j := q) (by omega)]; exact Or.inl rfl
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          simp [Grp.mul, Wreath.mul, h1, h2, S3.mul]
  | one => exact Or.inl rfl
  | @mul u1 u2 _ _ ih1 ih2 =>
    change S3.mul u1.p u2.p = .e ∨ S3.mul u1.p u2.p = .b
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2 <;> rw [h1, h2]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  | @inv u1 _ ih =>
    change S3.inv u1.p = .e ∨ S3.inv u1.p = .b
    rcases ih with h1 | h1 <;> rw [h1]
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Reduction of Inter25 for W(N) to its facet <s1, ..., s_m> and vertex-figure G0 = <s2, ..., s_{m+1}>! -/
theorem wGen_inter25
    (ha1 : Grp.mul (Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨0, by omega⟩))
                   (alpha ⟨0, by omega⟩) = Grp.one)
    (hr : Rel24 alpha)
    (hm_ne : wGen hm alpha ⟨m, by omega⟩ ≠ Grp.one)
    (hFacet : ∀ (I J : Int → Prop) (g : Wreath N),
      (∀ k, I k → k < ((m + 1 : Nat) : Int)) →
      (∀ k, J k → k < ((m + 1 : Nat) : Int)) →
      (polySubgroup (wGen hm alpha) I).mem g →
      (polySubgroup (wGen hm alpha) J).mem g →
      (polySubgroup (wGen hm alpha) (fun k => I k ∧ J k)).mem g)
    (hVFig : ∀ (I J : Int → Prop) (g : Wreath N),
      (∀ k, I k → 0 < k) →
      (∀ k, J k → 0 < k) →
      (polySubgroup (wGen hm alpha) I).mem g →
      (polySubgroup (wGen hm alpha) J).mem g →
      (polySubgroup (wGen hm alpha) (fun k => I k ∧ J k)).mem g) :
    Inter25 (wGen hm alpha) := by
  have hLeft : ∀ k : Nat, k < m + 1 → ∀ g : Wreath N,
      (polySubgroup (wGen hm alpha) (fun x => 0 ≤ x ∧ x ≤ (k : Int))).mem g →
      (polySubgroup (wGen hm alpha) (fun x => 1 ≤ x ∧ x ≤ ((m + 1 : Nat) : Int))).mem g →
      (polySubgroup (wGen hm alpha) (fun x => 1 ≤ x ∧ x ≤ (k : Int))).mem g := by
    intro k hk g hgL hgR
    by_cases hk0 : k = 0
    · subst hk0
      have : g = Grp.one := polySubgroup_singleton (wGen hm alpha) (k := 0) (fun _ h => by omega) hgL
      rw [this]; exact GenMem.one
    · rcases wGen_prefix_flat hm alpha ha1 (by omega) (by omega) hgL with ⟨r, v, hv, rfl⟩
      -- s1^r = (s1^r * v) * v^-1 in G_0, so (s1^r).p in {e, b}, hence r = 0!
      have hv_G0 : (polySubgroup (wGen hm alpha) (fun x => 1 ≤ x ∧ x ≤ ((m + 1 : Nat) : Int))).mem v :=
        polySubgroup_mono (wGen hm alpha) (fun _ h => ⟨h.1, by omega⟩) hv
      have hs1r_G0 : (polySubgroup (wGen hm alpha) (fun x => 1 ≤ x ∧ x ≤ ((m + 1 : Nat) : Int))).mem
          (gpow (wGen hm alpha ⟨0, by omega⟩) r.val) := by
        have : gpow (wGen hm alpha ⟨0, by omega⟩) r.val =
            Grp.mul (Grp.mul (gpow (wGen hm alpha ⟨0, by omega⟩) r.val) v) (Grp.inv v) := by
          rw [mul_inv_cancel_right]
        rw [this]
        exact (polySubgroup (wGen hm alpha) _).mul_mem hgR ((polySubgroup (wGen hm alpha) _).inv_mem hv_G0)
      have hp := wGen_G0_projS3 hm alpha hs1r_G0
      rcases r with ⟨rv, hrv⟩
      match rv with
      | 0 => simp [gpow, Grp.one_mul]; exact hv
      | 1 =>
        dsimp only [gpow] at hp
        rw [wGen_0] at hp
        simp [Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one] at hp
      | 2 =>
        dsimp only [gpow] at hp
        rw [wGen_0] at hp
        simp [Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one] at hp
  apply schulte_weiss_prop7 (wGen hm alpha) (wGen_rel_2_4 hm alpha ha1 hr) (by omega)
  · intro h; have := congrArg Wreath.p h; cases this
  · exact hm_ne
  · exact hFacet
  · exact hVFig
  · exact hLeft
  · intro k hk1 hkm g hgL hgR
    -- g in <s1, ..., s_m> ∩ <s_{k+1}, ..., s_{m+1}>:
    -- Since k >= 1, g in G_0, so by hLeft (k := m), g in <s2, ..., s_m>!
    have hg_G0 : (polySubgroup (wGen hm alpha) (fun x => 1 ≤ x ∧ x ≤ ((m + 1 : Nat) : Int))).mem g :=
      polySubgroup_mono (wGen hm alpha) (fun _ h => ⟨by omega, h.2⟩) hgR
    have hg_m : (polySubgroup (wGen hm alpha) (fun x => 1 ≤ x ∧ x ≤ (m : Int))).mem g :=
      hLeft m (by omega) g hgL hg_G0
    have hcap := hVFig (fun x => 1 ≤ x ∧ x ≤ (m : Int)) (fun x => (k : Int) ≤ x ∧ x ≤ ((m + 1 : Nat) : Int))
      g (fun _ h => by omega) (fun _ h => by omega) hg_m hgR
    exact polySubgroup_mono (wGen hm alpha) (fun _ h => ⟨h.2.1, h.1.2⟩) hcap

end WreathLemmas

-- ============================================================================
-- Section 5: Regular Facet Tower F_d = A_d ⋊ H_d (d >= 3)
-- ============================================================================

instance : Grp (Fin 3) where
  one := ⟨0, by omega⟩
  mul a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩
  inv a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩
  mul_assoc a b c := Fin.ext (by dsimp; omega)
  one_mul a := Fin.ext (by dsimp; omega)
  mul_one a := Fin.ext (by dsimp; omega)
  inv_mul_cancel a := Fin.ext (by dsimp; omega)
  mul_inv_cancel a := Fin.ext (by dsimp; omega)

def FType : Nat → Type
  | 0 => Fin 3
  | k + 1 => Wreath (FType k)

instance instDecidableEqFType : ∀ k : Nat, DecidableEq (FType k)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | k + 1 => @instDecidableEqWreath (FType k) (instDecidableEqFType k)

instance instGrpFType : ∀ k : Nat, Grp (FType k)
  | 0 => inferInstanceAs (Grp (Fin 3))
  | k + 1 => @instGrpWreath (FType k) (instGrpFType k)

def fGen : (k : Nat) → Fin (k + 1) → FType k
  | 0 => fun _ => (⟨1, by omega⟩ : Fin 3)
  | k + 1 => wGen (by omega : 1 ≤ k + 1) (fGen k)

theorem fGen_s1_cube : ∀ k : Nat,
    Grp.mul (Grp.mul (fGen k ⟨0, by omega⟩) (fGen k ⟨0, by omega⟩))
            (fGen k ⟨0, by omega⟩) = Grp.one
  | 0 => rfl
  | k + 1 => wGen_s1_cube (by omega) (fGen k)

theorem fGen_orders_ge_3 : ∀ k : Nat, ∀ i : Fin (k + 1),
    fGen k i ≠ Grp.one ∧ Grp.mul (fGen k i) (fGen k i) ≠ Grp.one
  | 0 => fun _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩
  | k + 1 => wGen_orders_ge_3 (by omega) (fGen k) (fGen_s1_cube k) (fGen_orders_ge_3 k)

theorem fGen_rel_2_4 : ∀ k : Nat, Rel24 (fGen k)
  | 0 => fun i j hi1 hij hj1 => by omega
  | k + 1 => wGen_rel_2_4 (by omega) (fGen k) (fGen_s1_cube k) (fGen_rel_2_4 k)

/-- Conjugation by ab = (0 1) in S3. -/
def S3.conjAB (p : S3) : S3 := S3.mul (S3.mul .ab p) .ab

/-- Regularity involution fEta k : Hom (FType k) (FType k). -/
def fEta : (k : Nat) → Hom (FType k) (FType k)
  | 0 => {
      toFun := fun x => Grp.inv x
      map_mul := fun a b => by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        exact Fin.ext (by change (3 - (a + b) % 3) % 3 = ((3 - a) % 3 + (3 - b) % 3) % 3; omega)
    }
  | k + 1 => {
      toFun := fun x => ⟨(fEta k).toFun x.c1, (fEta k).toFun x.c0, (fEta k).toFun x.c2, S3.conjAB x.p⟩
      map_mul := fun x y => by
        rcases x with ⟨x0, x1, x2, px⟩
        rcases y with ⟨y0, y1, y2, py⟩
        cases px <;> cases py <;>
          (simp [Grp.mul, Wreath.mul, S3.act, S3.mul, S3.conjAB, (fEta k).map_mul]; rfl)
    }

theorem fEta_s1 : ∀ k : Nat,
    (fEta k).toFun (fGen k ⟨0, by omega⟩) = Grp.inv (fGen k ⟨0, by omega⟩)
  | 0 => rfl
  | k + 1 => by
    change (fEta (k + 1)).toFun (wGen (by omega) (fGen k) ⟨0, by omega⟩) =
           Grp.inv (wGen (by omega) (fGen k) ⟨0, by omega⟩)
    rw [wGen_0]
    simp [fEta, (fEta k).map_one, S3.conjAB, Grp.inv, Wreath.inv, S3.act, S3.inv, S3.mul, inv_one]
    rfl

theorem fEta_s2 : ∀ k : Nat,
    (fEta (k + 1)).toFun (fGen (k + 1) ⟨1, by omega⟩) =
      Grp.mul (Grp.mul (fGen (k + 1) ⟨0, by omega⟩) (fGen (k + 1) ⟨0, by omega⟩))
              (fGen (k + 1) ⟨1, by omega⟩) := by
  intro k
  dsimp only [fGen]
  rw [wGen_0, wGen_1]
  change (⟨(fEta k).toFun Grp.one, (fEta k).toFun (fGen k ⟨0, by omega⟩),
           (fEta k).toFun (Grp.inv (fGen k ⟨0, by omega⟩)), S3.conjAB .b⟩ : Wreath (FType k)) = _
  rw [(fEta k).map_one, (fEta k).map_inv, fEta_s1 k, inv_inv]
  simp [S3.conjAB, Grp.mul, Wreath.mul, S3.act, S3.mul, Grp.one_mul]

theorem fEta_ge2 : ∀ (k : Nat) (i : Fin (k + 1)), 2 ≤ i.val →
    (fEta k).toFun (fGen k i) = fGen k i := by
  intro k
  induction k with
  | zero => intro ⟨i, hi⟩ hi2; dsimp at hi2; omega
  | succ k ih =>
    intro ⟨i, hi⟩ hi2
    dsimp at hi2
    match i with
    | 0 | 1 => omega
    | 2 =>
      have hk1 : 1 ≤ k := by omega
      have hfin : (⟨2, hi⟩ : Fin (k + 2)) = ⟨2, by omega⟩ := rfl
      rw [hfin]
      dsimp only [fGen]
      rw [wGen_2 (by omega) (fGen k) (by omega)]
      cases k with
      | zero => omega
      | succ k' =>
        have h1 := fEta_s1 (k' + 1)
        have h2 := fEta_s2 k'
        have ha1_cube := fGen_s1_cube (k' + 1)
        let a1 := fGen (k' + 1) ⟨0, by omega⟩
        let a2 := fGen (k' + 1) ⟨1, by omega⟩
        have ha1_sq : Grp.mul a1 a1 = Grp.inv a1 := by
          apply mul_right_cancel (a := a1); rw [ha1_cube, Grp.inv_mul_cancel]
        have ha1_inv_sq : Grp.mul (Grp.inv a1) (Grp.inv a1) = a1 := by
          rw [← ha1_sq, ← Grp.mul_assoc, ha1_cube, Grp.one_mul]
        change (⟨(fEta (k' + 1)).toFun (Grp.mul (Grp.mul a1 a1) a2),
                 (fEta (k' + 1)).toFun a2,
                 (fEta (k' + 1)).toFun (Grp.mul a1 a2), S3.conjAB .e⟩ : Wreath (FType (k' + 1))) = _
        simp only [(fEta (k' + 1)).map_mul]
        rw [h1, h2]
        have hc0 : Grp.mul (Grp.mul (Grp.inv a1) (Grp.inv a1)) (Grp.mul (Grp.mul a1 a1) a2) = a2 := by
          calc Grp.mul (Grp.mul (Grp.inv a1) (Grp.inv a1)) (Grp.mul (Grp.mul a1 a1) a2)
              = Grp.mul a1 (Grp.mul (Grp.inv a1) a2) := by rw [ha1_inv_sq, ha1_sq]
            _ = a2 := mul_inv_cancel_left a1 a2
        have hc2 : Grp.mul (Grp.inv a1) (Grp.mul (Grp.mul a1 a1) a2) = Grp.mul a1 a2 := by
          calc Grp.mul (Grp.inv a1) (Grp.mul (Grp.mul a1 a1) a2)
              = Grp.mul (Grp.mul (Grp.inv a1) a1) (Grp.mul a1 a2) := by
                rw [Grp.mul_assoc a1 a1 a2, ← Grp.mul_assoc (Grp.inv a1) a1]
            _ = Grp.mul a1 a2 := by rw [Grp.inv_mul_cancel, Grp.one_mul]
        rw [hc0, hc2]; rfl
    | j + 3 =>
      have hj : j + 2 < k + 1 := by omega
      have hfin : (⟨j + 3, hi⟩ : Fin (k + 2)) = ⟨j + 3, by omega⟩ := rfl
      rw [hfin]
      dsimp only [fGen]
      rw [wGen_ge3 (by omega) (fGen k) hj]
      have hih := ih ⟨j + 2, hj⟩ (by dsimp; omega)
      simp [fEta, S3.conjAB, S3.mul, hih]
      rfl

-- ----------------------------------------------------------------------------
-- Semidirect Product Structure F_d = fA ⋊ fH
-- ----------------------------------------------------------------------------

/-- Abelian normal subgroup fA k <= FType k of order 3^(k+1). -/
def fA : (k : Nat) → Subgroup (FType k)
  | 0 => {
      mem := fun _ => True
      one_mem := trivial
      mul_mem := fun _ _ => trivial
      inv_mem := fun _ => trivial
    }
  | k + 1 => {
      mem := fun x =>
        (fA k).mem x.c0 ∧ x.c1 = x.c0 ∧ x.c2 = x.c0 ∧ (x.p = .e ∨ x.p = .a ∨ x.p = .a2)
      one_mem := ⟨(fA k).one_mem, rfl, rfl, Or.inl rfl⟩
      mul_mem := by
        rintro ⟨x0, x1, x2, px⟩ ⟨y0, y1, y2, py⟩ ⟨hx0, hx1, hx2, hpx⟩ ⟨hy0, hy1, hy2, hpy⟩
        dsimp only at hx0 hx1 hx2 hpx hy0 hy1 hy2 hpy
        subst hx1; subst hx2; subst hy1; subst hy2
        rcases hpx with rfl | rfl | rfl <;> rcases hpy with rfl | rfl | rfl <;>
          refine ⟨(fA k).mul_mem hx0 hy0, rfl, rfl, ?_⟩
        all_goals (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      inv_mem := by
        rintro ⟨x0, x1, x2, px⟩ ⟨hx0, hx1, hx2, hpx⟩
        dsimp only at hx0 hx1 hx2 hpx
        subst hx1; subst hx2
        rcases hpx with rfl | rfl | rfl <;>
          refine ⟨(fA k).inv_mem hx0, rfl, rfl, ?_⟩
        all_goals (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    }

/-- Complement subgroup fH k = <sigma_1*sigma_2, sigma_3, ..., sigma_{k+1}> <= FType k. -/
def fH (k : Nat) : Subgroup (FType k) :=
  polySubgroup (fGen k) (fun x => x = 0 ∨ 2 ≤ x)

theorem fA_comm : ∀ (k : Nat) (x y : FType k),
    (fA k).mem x → (fA k).mem y → Grp.mul x y = Grp.mul y x
  | 0 => fun a b _ _ => by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    exact Fin.ext (by change (a + b) % 3 = (b + a) % 3; omega)
  | k + 1 => by
    rintro ⟨x0, x1, x2, px⟩ ⟨y0, y1, y2, py⟩ ⟨hx0, hx1, hx2, hpx⟩ ⟨hy0, hy1, hy2, hpy⟩
    dsimp only at hx0 hx1 hx2 hpx hy0 hy1 hy2 hpy
    subst x1; subst x2; subst y1; subst y2
    have hc := fA_comm k x0 y0 hx0 hy0
    rcases hpx with rfl | rfl | rfl <;> rcases hpy with rfl | rfl | rfl <;>
      (simp [Grp.mul, Wreath.mul, S3.act, S3.mul, hc]; rfl)

theorem fA_s1 : ∀ k : Nat, (fA k).mem (fGen k ⟨0, by omega⟩)
  | 0 => trivial
  | k + 1 => ⟨(fA k).one_mem, rfl, rfl, Or.inr (Or.inl rfl)⟩

theorem fA_normal : ∀ (k : Nat) (g a : FType k),
    (fullSubgroup (fGen k)).mem g → (fA k).mem a →
      (fA k).mem (Grp.mul (Grp.mul g a) (Grp.inv g)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _; trivial
  | succ k ih =>
    -- Show { g | ∀ a ∈ fA (k+1), g*a*g^-1 ∈ fA (k+1) ∧ g^-1*a*g ∈ fA (k+1) } is a subgroup containing all fGen (k+1).
    let Nsub : Subgroup (FType (k + 1)) := {
      mem := fun g =>
        (∀ a, (fA (k + 1)).mem a → (fA (k + 1)).mem (Grp.mul (Grp.mul g a) (Grp.inv g))) ∧
        (∀ a, (fA (k + 1)).mem a → (fA (k + 1)).mem (Grp.mul (Grp.mul (Grp.inv g) a) g))
      one_mem := ⟨fun a ha => by rw [Grp.one_mul, inv_one, Grp.mul_one]; exact ha,
                  fun a ha => by rw [inv_one, Grp.one_mul, Grp.mul_one]; exact ha⟩
      mul_mem := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        constructor
        · intro a ha
          have h1 := hx1 _ (hy1 a ha)
          have heq : Grp.mul (Grp.mul (Grp.mul x y) a) (Grp.inv (Grp.mul x y)) =
                     Grp.mul (Grp.mul x (Grp.mul (Grp.mul y a) (Grp.inv y))) (Grp.inv x) := by
            rw [mul_inv_rev]; simp only [Grp.mul_assoc]
          rw [heq]; exact h1
        · intro a ha
          have h1 := hy2 _ (hx2 a ha)
          have heq : Grp.mul (Grp.mul (Grp.inv (Grp.mul x y)) a) (Grp.mul x y) =
                     Grp.mul (Grp.mul (Grp.inv y) (Grp.mul (Grp.mul (Grp.inv x) a) x)) y := by
            rw [mul_inv_rev]; simp only [Grp.mul_assoc]
          rw [heq]; exact h1
      inv_mem := by
        rintro x ⟨hx1, hx2⟩
        constructor
        · intro a ha; rw [inv_inv]; exact hx2 a ha
        · intro a ha; rw [inv_inv]; exact hx1 a ha
    }
    -- Helper: check a single generator g of fGen (k+1) is in Nsub.
    have hgen_N : ∀ i : Fin (k + 2), Nsub.mem (fGen (k + 1) i) := by
      intro ⟨i, hi⟩
      have hconj_s1 : ∀ (a : FType (k + 1)), (fA (k + 1)).mem a →
          Grp.mul (Grp.mul (fGen (k + 1) ⟨0, by omega⟩) a) (Grp.inv (fGen (k + 1) ⟨0, by omega⟩)) = a := by
        intro a ha
        rw [fA_comm (k + 1) _ a (fA_s1 (k + 1)) ha, mul_inv_cancel_right]
      match i, hi with
      | 0, hi =>
        have hfin : (⟨0, hi⟩ : Fin (k + 2)) = ⟨0, by omega⟩ := rfl
        rw [hfin]
        constructor
        · intro a ha; rw [hconj_s1 a ha]; exact ha
        · intro a ha
          rw [fA_comm (k + 1) _ a ((fA (k + 1)).inv_mem (fA_s1 (k + 1))) ha, inv_mul_cancel_right]
          exact ha
      | 1, hi =>
        have hfin : (⟨1, hi⟩ : Fin (k + 2)) = ⟨1, by omega⟩ := rfl
        rw [hfin]
        let a1 := fGen k ⟨0, by omega⟩
        have ha1A : (fA k).mem a1 := fA_s1 k
        have ha1_cube := fGen_s1_cube k
        have ha1_sq : Grp.mul a1 a1 = Grp.inv a1 := by
          apply mul_right_cancel (a := a1); rw [ha1_cube, Grp.inv_mul_cancel]
        have ha1_inv_sq : Grp.mul (Grp.inv a1) (Grp.inv a1) = a1 := by
          rw [← ha1_sq, ← Grp.mul_assoc, ha1_cube, Grp.one_mul]
        -- Compute s2 * ⟨a0, a0, a0, p⟩ * s2^-1 and s2^-1 * ⟨a0, a0, a0, p⟩ * s2 directly!
        have hconj2 : ∀ (x : FType (k + 1)), (fA (k + 1)).mem x →
            (fA (k + 1)).mem (Grp.mul (Grp.mul (fGen (k + 1) ⟨1, by omega⟩) x) (Grp.inv (fGen (k + 1) ⟨1, by omega⟩))) := by
          rintro ⟨a0, a1', a2', px⟩ ⟨ha0, h1, h2, hpx⟩
          dsimp only at ha0 h1 h2 hpx; subst a1'; subst a2'
          change (fA (k + 1)).mem (Grp.mul (Grp.mul (wGen (by omega) (fGen k) ⟨1, by omega⟩) ⟨a0, a0, a0, px⟩)
                                            (Grp.inv (wGen (by omega) (fGen k) ⟨1, by omega⟩)))
          rw [wGen_1]
          have hc1 : Grp.mul a1 a0 = Grp.mul a0 a1 := fA_comm k a1 a0 ha1A ha0
          have hc2 : Grp.mul (Grp.inv a1) a0 = Grp.mul a0 (Grp.inv a1) :=
            fA_comm k (Grp.inv a1) a0 ((fA k).inv_mem ha1A) ha0
          change (fA (k + 1)).mem (Grp.mul (Grp.mul ⟨a1, Grp.one, Grp.inv a1, .b⟩ ⟨a0, a0, a0, px⟩)
                                            (Grp.inv ⟨a1, Grp.one, Grp.inv a1, .b⟩))
          rcases hpx with rfl | rfl | rfl
          · simp [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
                  Grp.one_mul, Grp.mul_one, inv_one, inv_inv, hc1, hc2, Grp.mul_assoc,
                  Grp.mul_inv_cancel, Grp.inv_mul_cancel]
            exact ⟨ha0, rfl, rfl, Or.inl rfl⟩
          · simp [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
                  Grp.one_mul, Grp.mul_one, inv_one, inv_inv, hc1, hc2, Grp.mul_assoc,
                  ha1_inv_sq]
            exact ⟨(fA k).mul_mem ha0 ha1A, rfl, rfl, Or.inr (Or.inr rfl)⟩
          · simp [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
                  Grp.one_mul, Grp.mul_one, inv_one, inv_inv, hc1, hc2, Grp.mul_assoc,
                  ha1_sq]
            exact ⟨(fA k).mul_mem ha0 ((fA k).inv_mem ha1A), rfl, rfl, Or.inr (Or.inl rfl)⟩
        have hconj2_inv : ∀ (x : FType (k + 1)), (fA (k + 1)).mem x →
            (fA (k + 1)).mem (Grp.mul (Grp.mul (Grp.inv (fGen (k + 1) ⟨1, by omega⟩)) x) (fGen (k + 1) ⟨1, by omega⟩)) := by
          rintro ⟨a0, a1', a2', px⟩ ⟨ha0, h1, h2, hpx⟩
          dsimp only at ha0 h1 h2 hpx; subst a1'; subst a2'
          change (fA (k + 1)).mem (Grp.mul (Grp.mul (Grp.inv (wGen (by omega) (fGen k) ⟨1, by omega⟩)) ⟨a0, a0, a0, px⟩)
                                            (wGen (by omega) (fGen k) ⟨1, by omega⟩))
          rw [wGen_1]
          have hc1 : Grp.mul a1 a0 = Grp.mul a0 a1 := fA_comm k a1 a0 ha1A ha0
          have hc2 : Grp.mul (Grp.inv a1) a0 = Grp.mul a0 (Grp.inv a1) :=
            fA_comm k (Grp.inv a1) a0 ((fA k).inv_mem ha1A) ha0
          change (fA (k + 1)).mem (Grp.mul (Grp.mul (Grp.inv ⟨a1, Grp.one, Grp.inv a1, .b⟩) ⟨a0, a0, a0, px⟩)
                                            ⟨a1, Grp.one, Grp.inv a1, .b⟩)
          rcases hpx with rfl | rfl | rfl
          · simp [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
                  Grp.one_mul, Grp.mul_one, inv_one, inv_inv, hc1, hc2, Grp.mul_assoc,
                  Grp.mul_inv_cancel, Grp.inv_mul_cancel]
            exact ⟨ha0, rfl, rfl, Or.inl rfl⟩
          · simp [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
                  Grp.one_mul, Grp.mul_one, inv_one, inv_inv, hc1, hc2, Grp.mul_assoc,
                  ha1_inv_sq]
            exact ⟨(fA k).mul_mem ha0 ha1A, rfl, rfl, Or.inr (Or.inr rfl)⟩
          · simp [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
                  Grp.one_mul, Grp.mul_one, inv_one, inv_inv, hc1, hc2, Grp.mul_assoc,
                  ha1_sq]
            exact ⟨(fA k).mul_mem ha0 ((fA k).inv_mem ha1A), rfl, rfl, Or.inr (Or.inl rfl)⟩
        exact ⟨hconj2, hconj2_inv⟩
      | 2, hi =>
        have hk2 : 2 ≤ k + 1 := by omega
        have hfin : (⟨2, hi⟩ : Fin (k + 2)) = ⟨2, by omega⟩ := rfl
        rw [hfin]
        let a1 := fGen k ⟨0, by omega⟩
        let a2 := fGen k ⟨1, by omega⟩
        have ha1A : (fA k).mem a1 := fA_s1 k
        have ha2G : (fullSubgroup (fGen k)).mem a2 := gen_mem_full (fGen k) ⟨1, by omega⟩
        have ha1_cube := fGen_s1_cube k
        have ha1_sq : Grp.mul a1 a1 = Grp.inv a1 := by
          apply mul_right_cancel (a := a1); rw [ha1_cube, Grp.inv_mul_cancel]
        have ha1_inv_sq : Grp.mul (Grp.inv a1) (Grp.inv a1) = a1 := by
          rw [← ha1_sq, ← Grp.mul_assoc, ha1_cube, Grp.one_mul]
        -- Conjugating ⟨a0, a0, a0, p⟩ by s3 = ⟨a2, a1^2*a2, a1*a2, e⟩:
        -- Let b0 = a2 * a0 * a2^-1 ∈ fA k (by IH!). Since fA k is abelian, a1^r * b0 * a1^-r = b0!
        constructor
        · rintro ⟨a0, a1', a2', px⟩ ⟨ha0, h1, h2, hpx⟩
          dsimp only at ha0 h1 h2 hpx; subst a1'; subst a2'
          change (fA (k + 1)).mem (Grp.mul (Grp.mul (wGen (by omega) (fGen k) ⟨2, by omega⟩) ⟨a0, a0, a0, px⟩)
                                            (Grp.inv (wGen (by omega) (fGen k) ⟨2, by omega⟩)))
          rw [wGen_2 (by omega) (fGen k) hk2]
          let b0 := Grp.mul (Grp.mul a2 a0) (Grp.inv a2)
          have hb0A : (fA k).mem b0 := ih a2 a0 ha2G ha0
          have hbc1 : Grp.mul a1 b0 = Grp.mul b0 a1 := fA_comm k a1 b0 ha1A hb0A
          have hbc2 : Grp.mul (Grp.inv a1) b0 = Grp.mul b0 (Grp.inv a1) :=
            fA_comm k (Grp.inv a1) b0 ((fA k).inv_mem ha1A) hb0A
          rcases hpx with rfl | rfl | rfl
          · simp only [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv, mul_inv_rev]
            have hc1 : Grp.mul (Grp.mul (Grp.mul (Grp.mul a1 a1) a2) a0)
                               (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1))) = b0 := by
              calc Grp.mul (Grp.mul (Grp.mul (Grp.mul a1 a1) a2) a0)
                           (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1)))
                  = Grp.mul (Grp.inv a1) (Grp.mul b0 a1) := by
                    rw [ha1_sq, ha1_inv_sq]; simp only [b0, Grp.mul_assoc]
                _ = b0 := by rw [← hbc1, inv_mul_cancel_left]
            have hc2 : Grp.mul (Grp.mul (Grp.mul a1 a2) a0) (Grp.mul (Grp.inv a2) (Grp.inv a1)) = b0 := by
              calc Grp.mul (Grp.mul (Grp.mul a1 a2) a0) (Grp.mul (Grp.inv a2) (Grp.inv a1))
                  = Grp.mul a1 (Grp.mul b0 (Grp.inv a1)) := by simp only [b0, Grp.mul_assoc]
                _ = b0 := by rw [← hbc2, mul_inv_cancel_left]
            exact ⟨hb0A, hc1, hc2, Or.inl rfl⟩
          · simp only [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv, mul_inv_rev]
            have hc0 : Grp.mul (Grp.mul a2 a0) (Grp.mul (Grp.inv a2) (Grp.inv a1)) = Grp.mul b0 (Grp.inv a1) := by
              simp only [b0, Grp.mul_assoc]
            have hc1 : Grp.mul (Grp.mul (Grp.mul (Grp.mul a1 a1) a2) a0) (Grp.inv a2) = Grp.mul b0 (Grp.inv a1) := by
              calc Grp.mul (Grp.mul (Grp.mul (Grp.mul a1 a1) a2) a0) (Grp.inv a2)
                  = Grp.mul (Grp.inv a1) b0 := by rw [ha1_sq]; simp only [b0, Grp.mul_assoc]
                _ = Grp.mul b0 (Grp.inv a1) := hbc2
            have hc2 : Grp.mul (Grp.mul (Grp.mul a1 a2) a0) (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1))) =
                       Grp.mul b0 (Grp.inv a1) := by
              calc Grp.mul (Grp.mul (Grp.mul a1 a2) a0) (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1)))
                  = Grp.mul a1 (Grp.mul b0 a1) := by rw [ha1_inv_sq]; simp only [b0, Grp.mul_assoc]
                _ = Grp.mul b0 (Grp.mul a1 a1) := by rw [← Grp.mul_assoc, hbc1, Grp.mul_assoc]
                _ = Grp.mul b0 (Grp.inv a1) := by rw [ha1_sq]
            rw [hc0, hc1, hc2]
            exact ⟨(fA k).mul_mem hb0A ((fA k).inv_mem ha1A), rfl, rfl, Or.inr (Or.inl rfl)⟩
          · simp only [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv, mul_inv_rev]
            have hc0 : Grp.mul (Grp.mul a2 a0) (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1))) =
                       Grp.mul b0 a1 := by
              rw [ha1_inv_sq]; simp only [b0, Grp.mul_assoc]
            have hc1 : Grp.mul (Grp.mul (Grp.mul (Grp.mul a1 a1) a2) a0) (Grp.mul (Grp.inv a2) (Grp.inv a1)) =
                       Grp.mul b0 a1 := by
              calc Grp.mul (Grp.mul (Grp.mul (Grp.mul a1 a1) a2) a0) (Grp.mul (Grp.inv a2) (Grp.inv a1))
                  = Grp.mul (Grp.inv a1) (Grp.mul b0 (Grp.inv a1)) := by rw [ha1_sq]; simp only [b0, Grp.mul_assoc]
                _ = Grp.mul b0 (Grp.mul (Grp.inv a1) (Grp.inv a1)) := by rw [← Grp.mul_assoc, hbc2, Grp.mul_assoc]
                _ = Grp.mul b0 a1 := by rw [ha1_inv_sq]
            have hc2 : Grp.mul (Grp.mul (Grp.mul a1 a2) a0) (Grp.inv a2) = Grp.mul b0 a1 := by
              calc Grp.mul (Grp.mul (Grp.mul a1 a2) a0) (Grp.inv a2)
                  = Grp.mul a1 b0 := by simp only [b0, Grp.mul_assoc]
                _ = Grp.mul b0 a1 := hbc1
            rw [hc0, hc1, hc2]
            exact ⟨(fA k).mul_mem hb0A ha1A, rfl, rfl, Or.inr (Or.inr rfl)⟩
        · rintro ⟨a0, a1', a2', px⟩ ⟨ha0, h1, h2, hpx⟩
          dsimp only at ha0 h1 h2 hpx; subst a1'; subst a2'
          change (fA (k + 1)).mem (Grp.mul (Grp.mul (Grp.inv (wGen (by omega) (fGen k) ⟨2, by omega⟩)) ⟨a0, a0, a0, px⟩)
                                            (wGen (by omega) (fGen k) ⟨2, by omega⟩))
          rw [wGen_2 (by omega) (fGen k) hk2]
          let b0 := Grp.mul (Grp.mul (Grp.inv a2) a0) a2
          have hb0A : (fA k).mem b0 := by
            have := ih (Grp.inv a2) a0 ((fullSubgroup (fGen k)).inv_mem ha2G) ha0
            rw [inv_inv] at this; exact this
          have hbc1 : Grp.mul a1 a0 = Grp.mul a0 a1 := fA_comm k a1 a0 ha1A ha0
          have hbc2 : Grp.mul (Grp.inv a1) a0 = Grp.mul a0 (Grp.inv a1) :=
            fA_comm k (Grp.inv a1) a0 ((fA k).inv_mem ha1A) ha0
          have ha2_a1 : (fA k).mem (Grp.mul (Grp.mul (Grp.inv a2) a1) a2) := by
            have := ih (Grp.inv a2) a1 ((fullSubgroup (fGen k)).inv_mem ha2G) ha1A
            rw [inv_inv] at this; exact this
          have ha2_a1i : (fA k).mem (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a2) := by
            have := ih (Grp.inv a2) (Grp.inv a1) ((fullSubgroup (fGen k)).inv_mem ha2G) ((fA k).inv_mem ha1A)
            rw [inv_inv] at this; exact this
          rcases hpx with rfl | rfl | rfl
          · simp only [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv, mul_inv_rev]
            have hc1 : Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1))) a0)
                               (Grp.mul (Grp.mul a1 a1) a2) = b0 := by
              calc Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1))) a0)
                           (Grp.mul (Grp.mul a1 a1) a2)
                  = Grp.mul (Grp.inv a2) (Grp.mul (Grp.mul a1 a0) (Grp.mul (Grp.inv a1) a2)) := by
                    rw [ha1_inv_sq, ha1_sq]; simp only [Grp.mul_assoc]
                _ = b0 := by rw [hbc1, Grp.mul_assoc a0, ← Grp.mul_assoc a1, Grp.mul_inv_cancel, Grp.one_mul]; simp only [b0, Grp.mul_assoc]
            have hc2 : Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a0) (Grp.mul a1 a2) = b0 := by
              calc Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a0) (Grp.mul a1 a2)
                  = Grp.mul (Grp.inv a2) (Grp.mul (Grp.mul (Grp.inv a1) a0) (Grp.mul a1 a2)) := by
                    simp only [Grp.mul_assoc]
                _ = b0 := by rw [hbc2, Grp.mul_assoc a0, ← Grp.mul_assoc (Grp.inv a1), Grp.inv_mul_cancel, Grp.one_mul]; simp only [b0, Grp.mul_assoc]
            exact ⟨hb0A, hc1, hc2, Or.inl rfl⟩
          · simp only [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv, mul_inv_rev]
            have hc0 : Grp.mul (Grp.mul (Grp.inv a2) a0) (Grp.mul a1 a2) =
                       Grp.mul b0 (Grp.mul (Grp.mul (Grp.inv a2) a1) a2) := by
              simp only [b0, Grp.mul_assoc, mul_inv_cancel_left]
            have hc1 : Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1))) a0) a2 =
                       Grp.mul b0 (Grp.mul (Grp.mul (Grp.inv a2) a1) a2) := by
              calc Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1))) a0) a2
                  = Grp.mul (Grp.inv a2) (Grp.mul a0 (Grp.mul a1 a2)) := by
                    rw [ha1_inv_sq, Grp.mul_assoc (Grp.inv a2), hbc1]; simp only [Grp.mul_assoc]
                _ = Grp.mul b0 (Grp.mul (Grp.mul (Grp.inv a2) a1) a2) := by
                    simp only [b0, Grp.mul_assoc, mul_inv_cancel_left]
            have hc2 : Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a0) (Grp.mul (Grp.mul a1 a1) a2) =
                       Grp.mul b0 (Grp.mul (Grp.mul (Grp.inv a2) a1) a2) := by
              calc Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a0) (Grp.mul (Grp.mul a1 a1) a2)
                  = Grp.mul (Grp.inv a2) (Grp.mul a0 (Grp.mul (Grp.mul (Grp.inv a1) (Grp.inv a1)) a2)) := by
                    rw [ha1_sq, Grp.mul_assoc (Grp.inv a2), hbc2]; simp only [Grp.mul_assoc]
                _ = Grp.mul (Grp.inv a2) (Grp.mul a0 (Grp.mul a1 a2)) := by rw [ha1_inv_sq]
                _ = Grp.mul b0 (Grp.mul (Grp.mul (Grp.inv a2) a1) a2) := by
                    simp only [b0, Grp.mul_assoc, mul_inv_cancel_left]
            rw [hc0, hc1, hc2]
            exact ⟨(fA k).mul_mem hb0A ha2_a1, rfl, rfl, Or.inr (Or.inl rfl)⟩
          · simp only [Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv, mul_inv_rev]
            have hc0 : Grp.mul (Grp.mul (Grp.inv a2) a0) (Grp.mul (Grp.mul a1 a1) a2) =
                       Grp.mul b0 (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a2) := by
              rw [ha1_sq]; simp only [b0, Grp.mul_assoc, mul_inv_cancel_left]
            have hc1 : Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1))) a0) (Grp.mul a1 a2) =
                       Grp.mul b0 (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a2) := by
              calc Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.mul (Grp.inv a1) (Grp.inv a1))) a0) (Grp.mul a1 a2)
                  = Grp.mul (Grp.inv a2) (Grp.mul a0 (Grp.mul (Grp.mul a1 a1) a2)) := by
                    rw [ha1_inv_sq, Grp.mul_assoc (Grp.inv a2), hbc1]; simp only [Grp.mul_assoc]
                _ = Grp.mul (Grp.inv a2) (Grp.mul a0 (Grp.mul (Grp.inv a1) a2)) := by rw [ha1_sq]
                _ = Grp.mul b0 (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a2) := by
                    simp only [b0, Grp.mul_assoc, mul_inv_cancel_left]
            have hc2 : Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a0) a2 =
                       Grp.mul b0 (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a2) := by
              calc Grp.mul (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a0) a2
                  = Grp.mul (Grp.inv a2) (Grp.mul a0 (Grp.mul (Grp.inv a1) a2)) := by
                    rw [Grp.mul_assoc (Grp.inv a2), hbc2]; simp only [Grp.mul_assoc]
                _ = Grp.mul b0 (Grp.mul (Grp.mul (Grp.inv a2) (Grp.inv a1)) a2) := by
                    simp only [b0, Grp.mul_assoc, mul_inv_cancel_left]
            rw [hc0, hc1, hc2]
            exact ⟨(fA k).mul_mem hb0A ha2_a1i, rfl, rfl, Or.inr (Or.inr rfl)⟩
      | j + 3, hi =>
        have hj : j + 2 < k + 1 := by omega
        have hfin : (⟨j + 3, hi⟩ : Fin (k + 2)) = ⟨j + 3, by omega⟩ := rfl
        rw [hfin]
        let aj := fGen k ⟨j + 2, hj⟩
        have hajG : (fullSubgroup (fGen k)).mem aj := gen_mem_full (fGen k) ⟨j + 2, hj⟩
        constructor
        · rintro ⟨a0, a1', a2', px⟩ ⟨ha0, h1, h2, hpx⟩
          dsimp only at ha0 h1 h2 hpx; subst a1'; subst a2'
          change (fA (k + 1)).mem (Grp.mul (Grp.mul (wGen (by omega) (fGen k) ⟨j + 3, by omega⟩) ⟨a0, a0, a0, px⟩)
                                            (Grp.inv (wGen (by omega) (fGen k) ⟨j + 3, by omega⟩)))
          rw [wGen_ge3 (by omega) (fGen k) hj]
          rcases hpx with rfl | rfl | rfl
          · exact ⟨ih aj a0 hajG ha0, rfl, rfl, Or.inl rfl⟩
          · exact ⟨ih aj a0 hajG ha0, rfl, rfl, Or.inr (Or.inl rfl)⟩
          · exact ⟨ih aj a0 hajG ha0, rfl, rfl, Or.inr (Or.inr rfl)⟩
        · rintro ⟨a0, a1', a2', px⟩ ⟨ha0, h1, h2, hpx⟩
          dsimp only at ha0 h1 h2 hpx; subst a1'; subst a2'
          change (fA (k + 1)).mem (Grp.mul (Grp.mul (Grp.inv (wGen (by omega) (fGen k) ⟨j + 3, by omega⟩)) ⟨a0, a0, a0, px⟩)
                                            (wGen (by omega) (fGen k) ⟨j + 3, by omega⟩))
          rw [wGen_ge3 (by omega) (fGen k) hj]
          have hinv_aj : (fA k).mem (Grp.mul (Grp.mul (Grp.inv aj) a0) aj) := by
            have := ih (Grp.inv aj) a0 ((fullSubgroup (fGen k)).inv_mem hajG) ha0
            rw [inv_inv] at this; exact this
          rcases hpx with rfl | rfl | rfl
          · exact ⟨hinv_aj, rfl, rfl, Or.inl rfl⟩
          · exact ⟨hinv_aj, rfl, rfl, Or.inr (Or.inl rfl)⟩
          · exact ⟨hinv_aj, rfl, rfl, Or.inr (Or.inr rfl)⟩
    -- Now every g in fullSubgroup (fGen (k+1)) is in Nsub!
    intro g a hg ha
    have hgN : Nsub.mem g := by
      apply generated_le (H := Nsub) _ hg
      rintro x ⟨i, j, hi1, hij, hjm, _, _, rfl⟩
      induction j with
      | zero => omega
      | succ t iht =>
        by_cases hit : i = t + 1
        · subst hit
          rw [tau_self (fGen (k + 1)) (by omega) hjm]
          exact hgen_N ⟨t, by omega⟩
        · rw [tau_step (fGen (k + 1)) (by omega) (by omega) hjm]
          exact Nsub.mul_mem (iht (by omega) (by omega)) (hgen_N ⟨t, by omega⟩)
    exact hgN.1 a ha

/-- Every element of FType k (in fullSubgroup (fGen k)) factors as a * h with a in fA k, h in fH k. -/
theorem fA_mul_fH (k : Nat) (g : FType k) (hg : (fullSubgroup (fGen k)).mem g) :
    ∃ a h : FType k, (fA k).mem a ∧ (fH k).mem h ∧ g = Grp.mul a h := by
  let P : Subgroup (FType k) := {
    mem := fun x => (fullSubgroup (fGen k)).mem x ∧
      ∃ a h : FType k, (fA k).mem a ∧ (fH k).mem h ∧ x = Grp.mul a h
    one_mem := ⟨GenMem.one, Grp.one, Grp.one, (fA k).one_mem, (fH k).one_mem, (Grp.one_mul _).symm⟩
    mul_mem := by
      rintro x y ⟨hxG, a1, h1, ha1, hh1, rfl⟩ ⟨hyG, a2, h2, ha2, hh2, rfl⟩
      have hh1G : (fullSubgroup (fGen k)).mem h1 := polySubgroup_mono (fGen k) (fun _ _ => trivial) hh1
      refine ⟨(fullSubgroup (fGen k)).mul_mem hxG hyG,
              Grp.mul a1 (Grp.mul (Grp.mul h1 a2) (Grp.inv h1)), Grp.mul h1 h2,
              (fA k).mul_mem ha1 (fA_normal k h1 a2 hh1G ha2), (fH k).mul_mem hh1 hh2, ?_⟩
      simp only [Grp.mul_assoc, inv_mul_cancel_left]
    inv_mem := by
      rintro x ⟨hxG, a, h, ha, hh, rfl⟩
      have hhG : (fullSubgroup (fGen k)).mem h := polySubgroup_mono (fGen k) (fun _ _ => trivial) hh
      have hhiG : (fullSubgroup (fGen k)).mem (Grp.inv h) := (fullSubgroup (fGen k)).inv_mem hhG
      refine ⟨(fullSubgroup (fGen k)).inv_mem hxG,
              Grp.mul (Grp.mul (Grp.inv h) (Grp.inv a)) h, Grp.inv h,
              by have := fA_normal k (Grp.inv h) (Grp.inv a) hhiG ((fA k).inv_mem ha)
                 rw [inv_inv] at this; exact this,
              (fH k).inv_mem hh, ?_⟩
      rw [mul_inv_rev, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
  }
  have hgP : P.mem g := by
    apply generated_le (H := P) _ hg
    rintro x ⟨i, j, hi1, hij, hjm, _, _, rfl⟩
    induction j with
    | zero => omega
    | succ t iht =>
      have hgen_P : ∀ idx : Fin (k + 1), P.mem (fGen k idx) := by
        intro ⟨v, hv⟩
        match v with
        | 0 =>
          have hfin : (⟨0, hv⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := rfl
          rw [hfin]
          exact ⟨gen_mem_full (fGen k) ⟨0, by omega⟩, fGen k ⟨0, by omega⟩, Grp.one,
                 fA_s1 k, (fH k).one_mem, (Grp.mul_one _).symm⟩
        | 1 =>
          have hfin : (⟨1, hv⟩ : Fin (k + 1)) = ⟨1, by omega⟩ := rfl
          rw [hfin]
          let s1 := fGen k ⟨0, by omega⟩
          let s2 := fGen k ⟨1, by omega⟩
          have hs12 : (fH k).mem (Grp.mul s1 s2) := by
            have : Grp.mul s1 s2 = tau (fGen k) 1 2 := by
              rw [tau_step (fGen k) (Nat.le_refl 1) (Nat.le_refl 1) (by omega),
                  tau_self (fGen k) (Nat.le_refl 1) (by omega)]
            rw [this]
            exact GenMem.base ⟨1, 2, Nat.le_refl 1, by omega, by omega, Or.inl rfl, Or.inr (by omega), rfl⟩
          exact ⟨gen_mem_full (fGen k) ⟨1, by omega⟩, Grp.inv s1, Grp.mul s1 s2,
                 (fA k).inv_mem (fA_s1 k), hs12, (inv_mul_cancel_left s1 s2).symm⟩
        | r + 2 =>
          exact ⟨gen_mem_full (fGen k) ⟨r + 2, hv⟩, Grp.one, fGen k ⟨r + 2, hv⟩,
                 (fA k).one_mem,
                 gen_mem_polySubgroup (fGen k) ⟨r + 2, hv⟩ (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega)),
                 (Grp.one_mul _).symm⟩
      by_cases hit : i = t + 1
      · subst hit; rw [tau_self (fGen k) (by omega) hjm]; exact hgen_P ⟨t, by omega⟩
      · rw [tau_step (fGen k) (by omega) (by omega) hjm]
        exact P.mul_mem (iht (by omega) (by omega)) (hgen_P ⟨t, by omega⟩)
  exact hgP.2

/-- Every element of fH (k+1) has p in {e, ab} and c2 in fH k! -/
theorem fH_proj_and_c2 (k : Nat) {g : FType (k + 1)} (hg : (fH (k + 1)).mem g) :
    (g.p = .e ∨ g.p = .ab) ∧ (fH k).mem g.c2 := by
  let P : Subgroup (FType (k + 1)) := {
    mem := fun x => (x.p = .e ∨ x.p = .ab) ∧ (fH k).mem x.c2
    one_mem := ⟨Or.inl rfl, (fH k).one_mem⟩
    mul_mem := by
      rintro ⟨x0, x1, x2, px⟩ ⟨y0, y1, y2, py⟩ ⟨hpx, hx2⟩ ⟨hpy, hy2⟩
      dsimp only at hpx hx2 hpy hy2
      rcases hpx with rfl | rfl <;> rcases hpy with rfl | rfl <;>
        exact ⟨by simp [Grp.mul, Wreath.mul, S3.mul], (fH k).mul_mem hx2 hy2⟩
    inv_mem := by
      rintro ⟨x0, x1, x2, px⟩ ⟨hpx, hx2⟩
      dsimp only at hpx hx2
      rcases hpx with rfl | rfl <;>
        exact ⟨by simp [Grp.inv, Wreath.inv, S3.inv], (fH k).inv_mem hx2⟩
  }
  apply generated_le (H := P) _ hg
  rintro x ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
  -- Note i - 1 = 0 or i - 1 >= 2 (so i = 1 or i >= 3), and j >= 2!
  have hj2 : 2 ≤ j := by
    rcases hjI with h | h <;> omega
  rcases hiI with hi0 | hi2
  · have hi1' : i = 1 := by omega
    subst hi1'
    by_cases hj2' : j = 2
    · subst hj2'
      rw [tau_step (fGen (k + 1)) (Nat.le_refl 1) (Nat.le_refl 1) hjm,
          tau_self (fGen (k + 1)) (Nat.le_refl 1) (by omega)]
      change P.mem (Grp.mul (wGen (by omega) (fGen k) ⟨0, by omega⟩)
                            (wGen (by omega) (fGen k) ⟨1, by omega⟩))
      rw [wGen_0, wGen_1]
      exact ⟨Or.inr rfl, by simp [Grp.mul, Wreath.mul, S3.act, Grp.one_mul]; exact (fH k).one_mem⟩
    · have hj3 : 3 ≤ j := by omega
      have htau : tau (fGen (k + 1)) 1 j = tau (G := Wreath (FType k)) (wGen (by omega) (fGen k)) 1 j := rfl
      rw [htau, tau_split (wGen (by omega) (fGen k)) (Nat.le_refl 1) (Nat.le_refl 1) (by omega) hjm,
          tau_self (wGen (by omega) (fGen k)) (Nat.le_refl 1) (by omega),
          wGen_0, wGen_tau_2_j (by omega) (fGen k) (fGen_s1_cube k) hj3 hjm]
      refine ⟨Or.inr rfl, ?_⟩
      simp only [Grp.mul, Wreath.mul, S3.act, Grp.one_mul]
      exact GenMem.base ⟨1, j - 1, Nat.le_refl 1, by omega, by omega, Or.inl rfl, Or.inr (by omega), rfl⟩
  · have hi3 : 3 ≤ i := by omega
    by_cases hi3' : i = 3
    · subst hi3'
      by_cases hj3 : j = 3
      · subst hj3
        have htau : tau (fGen (k + 1)) 3 3 = tau (G := Wreath (FType k)) (wGen (by omega) (fGen k)) 3 3 := rfl
        rw [htau, tau_self (wGen (by omega) (fGen k)) (by omega) hjm,
            wGen_2 (by omega) (fGen k) (by omega)]
        refine ⟨Or.inl rfl, ?_⟩
        have : Grp.mul (fGen k ⟨0, by omega⟩) (fGen k ⟨1, by omega⟩) = tau (fGen k) 1 2 := by
          rw [tau_step (fGen k) (Nat.le_refl 1) (Nat.le_refl 1) (by omega),
              tau_self (fGen k) (Nat.le_refl 1) (by omega)]
        dsimp only; rw [this]
        exact GenMem.base ⟨1, 2, Nat.le_refl 1, by omega, by omega, Or.inl rfl, Or.inr (by omega), rfl⟩
      · have hj4 : 4 ≤ j := by omega
        have htau : tau (fGen (k + 1)) 3 j = tau (G := Wreath (FType k)) (wGen (by omega) (fGen k)) 3 j := rfl
        rw [htau, wGen_tau_3_j (by omega) (fGen k) hj4 hjm]
        refine ⟨Or.inl rfl, ?_⟩
        dsimp only
        have : Grp.mul (fGen k ⟨0, by omega⟩) (tau (fGen k) 2 (j - 1)) = tau (fGen k) 1 (j - 1) := by
          rw [tau_split (fGen k) (Nat.le_refl 1) (Nat.le_refl 1) (by omega) (by omega),
              tau_self (fGen k) (Nat.le_refl 1) (by omega)]
        rw [this]
        exact GenMem.base ⟨1, j - 1, Nat.le_refl 1, by omega, by omega, Or.inl rfl, Or.inr (by omega), rfl⟩
    · have hi4 : 4 ≤ i := by omega
      have htau : tau (fGen (k + 1)) i j = tau (G := Wreath (FType k)) (wGen (by omega) (fGen k)) i j := rfl
      rw [htau, wGen_tau_ge4 (by omega) (fGen k) hi4 hij hjm]
      refine ⟨Or.inl rfl, ?_⟩
      exact GenMem.base ⟨i - 1, j - 1, by omega, by omega, by omega, Or.inr (by omega), Or.inr (by omega), rfl⟩

/-- Key Semidirect Product Disjointness: fA k ∩ fH k = {1} for ALL k! -/
theorem fA_inter_fH : ∀ (k : Nat) (x : FType k),
    (fA k).mem x → (fH k).mem x → x = Grp.one
  | 0 => fun x _ hxH => by
    induction hxH with
    | base hs =>
      rcases hs with ⟨i, j, hi1, hij, hj1, _, hjI, rfl⟩
      have : j = 1 := by omega
      subst this; rcases hjI with h | h <;> omega
    | one => rfl
    | @mul u v _ _ ih1 ih2 => rw [ih1 trivial, ih2 trivial, Grp.one_mul]
    | @inv u _ ih => rw [ih trivial, inv_one]
  | k + 1 => by
    rintro ⟨x0, x1, x2, px⟩ ⟨hx0, hx1, hx2, hpx⟩ hxH
    dsimp only at hx0 hx1 hx2 hpx
    subst x1; subst x2
    have ⟨hpH, hc2H⟩ := fH_proj_and_c2 k hxH
    have hpe : px = .e := by
      rcases hpx with rfl | rfl | rfl <;> rcases hpH with h | h <;> cases h; rfl
    have hx0_one : x0 = Grp.one := fA_inter_fH k x0 hx0 hc2H
    subst hpe; subst hx0_one; rfl

/-- The A_k-product invariant S on FType (k+1):
    every x in fullSubgroup (fGen (k+1)) has c_i = a_i * h with h in fH k, a_i in fA k, and a_0 * a_1 * a_2 = 1. -/
theorem fType_prod_invariant (k : Nat) {x : FType (k + 1)}
    (hx : (fullSubgroup (fGen (k + 1))).mem x) :
    ∃ h a0 a1 a2 : FType k,
      (fH k).mem h ∧ (fA k).mem a0 ∧ (fA k).mem a1 ∧ (fA k).mem a2 ∧
      x.c0 = Grp.mul a0 h ∧ x.c1 = Grp.mul a1 h ∧ x.c2 = Grp.mul a2 h ∧
      Grp.mul (Grp.mul a0 a1) a2 = Grp.one := by
  let S : Subgroup (FType (k + 1)) := {
    mem := fun g =>
      ∃ h a0 a1 a2 : FType k,
        (fH k).mem h ∧ (fA k).mem a0 ∧ (fA k).mem a1 ∧ (fA k).mem a2 ∧
        g.c0 = Grp.mul a0 h ∧ g.c1 = Grp.mul a1 h ∧ g.c2 = Grp.mul a2 h ∧
        Grp.mul (Grp.mul a0 a1) a2 = Grp.one
    one_mem := ⟨Grp.one, Grp.one, Grp.one, Grp.one, (fH k).one_mem,
      (fA k).one_mem, (fA k).one_mem, (fA k).one_mem,
      (Grp.one_mul _).symm, (Grp.one_mul _).symm, (Grp.one_mul _).symm,
      by rw [Grp.one_mul, Grp.one_mul]⟩
    mul_mem := by
      rintro ⟨x0, x1, x2, px⟩ ⟨y0, y1, y2, py⟩
        ⟨h, a0, a1, a2, hh, ha0, ha1, ha2, hx0, hx1, hx2, hprodA⟩
        ⟨h', b0, b1, b2, hh', hb0, hb1, hb2, hy0, hy1, hy2, hprodB⟩
      dsimp only at hx0 hx1 hx2 hy0 hy1 hy2
      subst hx0; subst hx1; subst hx2; subst hy0; subst hy1; subst hy2
      have hhG : (fullSubgroup (fGen k)).mem h := polySubgroup_mono (fGen k) (fun _ _ => trivial) hh
      -- Helper: for any permutation (u0, u1, u2) of (b0, b1, b2) in fA k with u0*u1*u2 = 1:
      have hstep : ∀ (u0 u1 u2 : FType k),
          (fA k).mem u0 → (fA k).mem u1 → (fA k).mem u2 →
          Grp.mul (Grp.mul u0 u1) u2 = Grp.one →
          ∃ c0 c1 c2 : FType k, (fA k).mem c0 ∧ (fA k).mem c1 ∧ (fA k).mem c2 ∧
            Grp.mul (Grp.mul a0 h) (Grp.mul u0 h') = Grp.mul c0 (Grp.mul h h') ∧
            Grp.mul (Grp.mul a1 h) (Grp.mul u1 h') = Grp.mul c1 (Grp.mul h h') ∧
            Grp.mul (Grp.mul a2 h) (Grp.mul u2 h') = Grp.mul c2 (Grp.mul h h') ∧
            Grp.mul (Grp.mul c0 c1) c2 = Grp.one := by
        intro u0 u1 u2 hu0 hu1 hu2 hprodU
        let d0 := Grp.mul (Grp.mul h u0) (Grp.inv h)
        let d1 := Grp.mul (Grp.mul h u1) (Grp.inv h)
        let d2 := Grp.mul (Grp.mul h u2) (Grp.inv h)
        have hd0 : (fA k).mem d0 := fA_normal k h u0 hhG hu0
        have hd1 : (fA k).mem d1 := fA_normal k h u1 hhG hu1
        have hd2 : (fA k).mem d2 := fA_normal k h u2 hhG hu2
        refine ⟨Grp.mul a0 d0, Grp.mul a1 d1, Grp.mul a2 d2,
          (fA k).mul_mem ha0 hd0, (fA k).mul_mem ha1 hd1, (fA k).mul_mem ha2 hd2,
          by simp only [d0, Grp.mul_assoc, inv_mul_cancel_left],
          by simp only [d1, Grp.mul_assoc, inv_mul_cancel_left],
          by simp only [d2, Grp.mul_assoc, inv_mul_cancel_left], ?_⟩
        -- (a0 d0)(a1 d1)(a2 d2) = (a0 a1 a2)(d0 d1 d2) = 1 * h(u0 u1 u2)h^-1 = 1!
        have hda1 : Grp.mul d0 a1 = Grp.mul a1 d0 := fA_comm k d0 a1 hd0 ha1
        have hd01_a2 : Grp.mul (Grp.mul d0 d1) a2 = Grp.mul a2 (Grp.mul d0 d1) :=
          fA_comm k (Grp.mul d0 d1) a2 ((fA k).mul_mem hd0 hd1) ha2
        have hd_prod : Grp.mul (Grp.mul d0 d1) d2 = Grp.one := by
          calc Grp.mul (Grp.mul d0 d1) d2
              = Grp.mul (Grp.mul h (Grp.mul (Grp.mul u0 u1) u2)) (Grp.inv h) := by
                simp only [d0, d1, d2, Grp.mul_assoc, inv_mul_cancel_left]
            _ = Grp.one := by rw [hprodU, Grp.mul_one, Grp.mul_inv_cancel]
        calc Grp.mul (Grp.mul (Grp.mul a0 d0) (Grp.mul a1 d1)) (Grp.mul a2 d2)
            = Grp.mul (Grp.mul (Grp.mul a0 a1) (Grp.mul d0 d1)) (Grp.mul a2 d2) := by
              rw [Grp.mul_assoc a0 d0, ← Grp.mul_assoc d0 a1 d1, hda1, Grp.mul_assoc a1 d0 d1,
                  ← Grp.mul_assoc a0 a1]
          _ = Grp.mul (Grp.mul (Grp.mul a0 a1) a2) (Grp.mul (Grp.mul d0 d1) d2) := by
              rw [Grp.mul_assoc (Grp.mul a0 a1), ← Grp.mul_assoc (Grp.mul d0 d1) a2 d2,
                  hd01_a2, Grp.mul_assoc a2, ← Grp.mul_assoc (Grp.mul a0 a1) a2]
          _ = Grp.one := by rw [hprodA, hd_prod, Grp.one_mul]
      -- Check all 6 permutations px in S3 using commutativity of fA k:
      have hcomm01 := fA_comm k b0 b1 hb0 hb1
      have hcomm02 := fA_comm k b0 b2 hb0 hb2
      have hcomm12 := fA_comm k b1 b2 hb1 hb2
      have hp_a : Grp.mul (Grp.mul b2 b0) b1 = Grp.one := by
        rw [← hcomm02, Grp.mul_assoc, ← hcomm12, ← Grp.mul_assoc]; exact hprodB
      have hp_a2 : Grp.mul (Grp.mul b1 b2) b0 = Grp.one := by
        rw [Grp.mul_assoc, ← hcomm02, ← Grp.mul_assoc, ← hcomm01]; exact hprodB
      have hp_b : Grp.mul (Grp.mul b0 b2) b1 = Grp.one := by
        rw [Grp.mul_assoc, ← hcomm12, ← Grp.mul_assoc]; exact hprodB
      have hp_ab : Grp.mul (Grp.mul b1 b0) b2 = Grp.one := by
        rw [← hcomm01]; exact hprodB
      have hp_a2b : Grp.mul (Grp.mul b2 b1) b0 = Grp.one := by
        rw [← hcomm12]; exact hp_a2
      cases px
      · rcases hstep b0 b1 b2 hb0 hb1 hb2 hprodB with ⟨c0, c1, c2, hc0, hc1, hc2, e0, e1, e2, ep⟩
        exact ⟨Grp.mul h h', c0, c1, c2, (fH k).mul_mem hh hh', hc0, hc1, hc2, e0, e1, e2, ep⟩
      · rcases hstep b2 b0 b1 hb2 hb0 hb1 hp_a with ⟨c0, c1, c2, hc0, hc1, hc2, e0, e1, e2, ep⟩
        exact ⟨Grp.mul h h', c0, c1, c2, (fH k).mul_mem hh hh', hc0, hc1, hc2, e0, e1, e2, ep⟩
      · rcases hstep b1 b2 b0 hb1 hb2 hb0 hp_a2 with ⟨c0, c1, c2, hc0, hc1, hc2, e0, e1, e2, ep⟩
        exact ⟨Grp.mul h h', c0, c1, c2, (fH k).mul_mem hh hh', hc0, hc1, hc2, e0, e1, e2, ep⟩
      · rcases hstep b0 b2 b1 hb0 hb2 hb1 hp_b with ⟨c0, c1, c2, hc0, hc1, hc2, e0, e1, e2, ep⟩
        exact ⟨Grp.mul h h', c0, c1, c2, (fH k).mul_mem hh hh', hc0, hc1, hc2, e0, e1, e2, ep⟩
      · rcases hstep b1 b0 b2 hb1 hb0 hb2 hp_ab with ⟨c0, c1, c2, hc0, hc1, hc2, e0, e1, e2, ep⟩
        exact ⟨Grp.mul h h', c0, c1, c2, (fH k).mul_mem hh hh', hc0, hc1, hc2, e0, e1, e2, ep⟩
      · rcases hstep b2 b1 b0 hb2 hb1 hb0 hp_a2b with ⟨c0, c1, c2, hc0, hc1, hc2, e0, e1, e2, ep⟩
        exact ⟨Grp.mul h h', c0, c1, c2, (fH k).mul_mem hh hh', hc0, hc1, hc2, e0, e1, e2, ep⟩
    inv_mem := by
      rintro ⟨x0, x1, x2, px⟩ ⟨h, a0, a1, a2, hh, ha0, ha1, ha2, hx0, hx1, hx2, hprodA⟩
      dsimp only at hx0 hx1 hx2; subst hx0; subst hx1; subst hx2
      have hhiG : (fullSubgroup (fGen k)).mem (Grp.inv h) :=
        (fullSubgroup (fGen k)).inv_mem (polySubgroup_mono (fGen k) (fun _ _ => trivial) hh)
      let c0 := Grp.mul (Grp.mul (Grp.inv h) (Grp.inv a0)) h
      let c1 := Grp.mul (Grp.mul (Grp.inv h) (Grp.inv a1)) h
      let c2 := Grp.mul (Grp.mul (Grp.inv h) (Grp.inv a2)) h
      have hc0 : (fA k).mem c0 := by
        have := fA_normal k (Grp.inv h) (Grp.inv a0) hhiG ((fA k).inv_mem ha0)
        rw [inv_inv] at this; exact this
      have hc1 : (fA k).mem c1 := by
        have := fA_normal k (Grp.inv h) (Grp.inv a1) hhiG ((fA k).inv_mem ha1)
        rw [inv_inv] at this; exact this
      have hc2 : (fA k).mem c2 := by
        have := fA_normal k (Grp.inv h) (Grp.inv a2) hhiG ((fA k).inv_mem ha2)
        rw [inv_inv] at this; exact this
      have he0 : Grp.inv (Grp.mul a0 h) = Grp.mul c0 (Grp.inv h) := by
        rw [mul_inv_rev]; simp only [c0, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
      have he1 : Grp.inv (Grp.mul a1 h) = Grp.mul c1 (Grp.inv h) := by
        rw [mul_inv_rev]; simp only [c1, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
      have he2 : Grp.inv (Grp.mul a2 h) = Grp.mul c2 (Grp.inv h) := by
        rw [mul_inv_rev]; simp only [c2, Grp.mul_assoc, Grp.mul_inv_cancel, Grp.mul_one]
      have hprodC : Grp.mul (Grp.mul c0 c1) c2 = Grp.one := by
        have hinv_prod : Grp.mul (Grp.mul (Grp.inv a0) (Grp.inv a1)) (Grp.inv a2) = Grp.one := by
          have hc01 := fA_comm k (Grp.inv a0) (Grp.inv a1) ((fA k).inv_mem ha0) ((fA k).inv_mem ha1)
          have hc02 := fA_comm k (Grp.inv a0) (Grp.inv a2) ((fA k).inv_mem ha0) ((fA k).inv_mem ha2)
          have hc12 := fA_comm k (Grp.inv a1) (Grp.inv a2) ((fA k).inv_mem ha1) ((fA k).inv_mem ha2)
          have h1 : Grp.inv (Grp.mul (Grp.mul a0 a1) a2) = Grp.one := by rw [hprodA, inv_one]
          rw [mul_inv_rev, mul_inv_rev, ← Grp.mul_assoc] at h1
          rw [Grp.mul_assoc, hc12, ← Grp.mul_assoc, hc02, Grp.mul_assoc, hc01, ← Grp.mul_assoc]
          exact h1
        calc Grp.mul (Grp.mul c0 c1) c2
            = Grp.mul (Grp.mul (Grp.inv h) (Grp.mul (Grp.mul (Grp.inv a0) (Grp.inv a1)) (Grp.inv a2))) h := by
              simp only [c0, c1, c2, Grp.mul_assoc, mul_inv_cancel_left]
          _ = Grp.one := by rw [hinv_prod, Grp.mul_one, Grp.inv_mul_cancel]
      have hcomm01 := fA_comm k c0 c1 hc0 hc1
      have hcomm02 := fA_comm k c0 c2 hc0 hc2
      have hcomm12 := fA_comm k c1 c2 hc1 hc2
      have hp_a : Grp.mul (Grp.mul c1 c2) c0 = Grp.one := by
        rw [Grp.mul_assoc, ← hcomm02, ← Grp.mul_assoc, ← hcomm01]; exact hprodC
      have hp_a2 : Grp.mul (Grp.mul c2 c0) c1 = Grp.one := by
        rw [← hcomm02, Grp.mul_assoc, ← hcomm12, ← Grp.mul_assoc]; exact hprodC
      have hp_b : Grp.mul (Grp.mul c0 c2) c1 = Grp.one := by
        rw [Grp.mul_assoc, ← hcomm12, ← Grp.mul_assoc]; exact hprodC
      have hp_ab : Grp.mul (Grp.mul c1 c0) c2 = Grp.one := by rw [← hcomm01]; exact hprodC
      have hp_a2b : Grp.mul (Grp.mul c2 c1) c0 = Grp.one := by rw [← hcomm12]; exact hp_a
      cases px
      · exact ⟨Grp.inv h, c0, c1, c2, (fH k).inv_mem hh, hc0, hc1, hc2, he0, he1, he2, hprodC⟩
      · exact ⟨Grp.inv h, c1, c2, c0, (fH k).inv_mem hh, hc1, hc2, hc0, he1, he2, he0, hp_a⟩
      · exact ⟨Grp.inv h, c2, c0, c1, (fH k).inv_mem hh, hc2, hc0, hc1, he2, he0, he1, hp_a2⟩
      · exact ⟨Grp.inv h, c0, c2, c1, (fH k).inv_mem hh, hc0, hc2, hc1, he0, he2, he1, hp_b⟩
      · exact ⟨Grp.inv h, c1, c0, c2, (fH k).inv_mem hh, hc1, hc0, hc2, he1, he0, he2, hp_ab⟩
      · exact ⟨Grp.inv h, c2, c1, c0, (fH k).inv_mem hh, hc2, hc1, hc0, he2, he1, he0, hp_a2b⟩
  }
  -- Check every generator of fGen (k+1) lies in S!
  have hgen_S : ∀ i : Fin (k + 2), S.mem (fGen (k + 1) i) := by
    intro ⟨v, hv⟩
    match v with
    | 0 =>
      exact ⟨Grp.one, Grp.one, Grp.one, Grp.one, (fH k).one_mem,
        (fA k).one_mem, (fA k).one_mem, (fA k).one_mem,
        (Grp.one_mul _).symm, (Grp.one_mul _).symm, (Grp.one_mul _).symm,
        by rw [Grp.one_mul, Grp.one_mul]⟩
    | 1 =>
      let a1 := fGen k ⟨0, by omega⟩
      exact ⟨Grp.one, a1, Grp.one, Grp.inv a1, (fH k).one_mem,
        fA_s1 k, (fA k).one_mem, (fA k).inv_mem (fA_s1 k),
        (Grp.mul_one _).symm, (Grp.mul_one _).symm, (Grp.mul_one _).symm,
        by rw [Grp.mul_one, Grp.mul_inv_cancel]⟩
    | 2 =>
      have hk2 : 2 ≤ k + 1 := by omega
      have hfin : (⟨2, hv⟩ : Fin (k + 2)) = ⟨2, by omega⟩ := rfl
      rw [hfin]
      change S.mem (wGen (by omega) (fGen k) ⟨2, by omega⟩)
      rw [wGen_2 (by omega) (fGen k) hk2]
      let a1 := fGen k ⟨0, by omega⟩
      let a2 := fGen k ⟨1, by omega⟩
      have ha1_cube := fGen_s1_cube k
      have ha12_H : (fH k).mem (Grp.mul a1 a2) := by
        have : Grp.mul a1 a2 = tau (fGen k) 1 2 := by
          rw [tau_step (fGen k) (Nat.le_refl 1) (Nat.le_refl 1) (by omega),
              tau_self (fGen k) (Nat.le_refl 1) (by omega)]
        rw [this]
        exact GenMem.base ⟨1, 2, Nat.le_refl 1, by omega, by omega, Or.inl rfl, Or.inr (by omega), rfl⟩
      exact ⟨Grp.mul a1 a2, Grp.inv a1, a1, Grp.one, ha12_H,
        (fA k).inv_mem (fA_s1 k), fA_s1 k, (fA k).one_mem,
        (inv_mul_cancel_left a1 a2).symm, Grp.mul_assoc a1 a1 a2, (Grp.one_mul _).symm,
        by rw [Grp.inv_mul_cancel, Grp.one_mul]⟩
    | j + 3 =>
      have hj : j + 2 < k + 1 := by omega
      have hfin : (⟨j + 3, hv⟩ : Fin (k + 2)) = ⟨j + 3, by omega⟩ := rfl
      rw [hfin]
      change S.mem (wGen (by omega) (fGen k) ⟨j + 3, by omega⟩)
      rw [wGen_ge3 (by omega) (fGen k) hj]
      have hajH : (fH k).mem (fGen k ⟨j + 2, hj⟩) :=
        gen_mem_polySubgroup (fGen k) ⟨j + 2, hj⟩ (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega))
      exact ⟨fGen k ⟨j + 2, hj⟩, Grp.one, Grp.one, Grp.one, hajH,
        (fA k).one_mem, (fA k).one_mem, (fA k).one_mem,
        (Grp.one_mul _).symm, (Grp.one_mul _).symm, (Grp.one_mul _).symm,
        by rw [Grp.one_mul, Grp.one_mul]⟩
  apply generated_le (H := S) _ hx
  rintro y ⟨i, j, hi1, hij, hjm, _, _, rfl⟩
  induction j with
  | zero => omega
  | succ t iht =>
    by_cases hit : i = t + 1
    · subst hit; rw [tau_self (fGen (k + 1)) (by omega) hjm]; exact hgen_S ⟨t, by omega⟩
    · rw [tau_step (fGen (k + 1)) (by omega) (by omega) hjm]
      exact S.mul_mem (iht (by omega) (by omega)) (hgen_S ⟨t, by omega⟩)

/-- Corollary: if x in FType (k+1) has x.c0 = 1, x.c2 = 1, x.p = .e, then x = 1! -/
theorem fType_c0_c2_one_eq_one (k : Nat) {x : FType (k + 1)}
    (hx : (fullSubgroup (fGen (k + 1))).mem x)
    (hc0 : x.c0 = Grp.one) (hc2 : x.c2 = Grp.one) (hp : x.p = .e) :
    x = Grp.one := by
  rcases fType_prod_invariant k hx with ⟨h, a0, a1, a2, hh, ha0, ha1, ha2, e0, e1, e2, hprod⟩
  rw [hc0] at e0
  have ha0_eq : a0 = Grp.inv h := by
    apply mul_right_cancel (a := h); rw [← e0, Grp.inv_mul_cancel]
  have hh_one : h = Grp.one := by
    have : (fA k).mem (Grp.inv h) := ha0_eq ▸ ha0
    have hinv_one := fA_inter_fH k (Grp.inv h) this ((fH k).inv_mem hh)
    rw [← inv_inv h, hinv_one, inv_one]
  subst hh_one
  rw [Grp.mul_one] at e0 e1 e2
  have ha0_1 : a0 = Grp.one := e0.symm
  have ha2_1 : a2 = Grp.one := by rw [← e2, hc2]
  rw [ha0_1, ha2_1, Grp.one_mul, Grp.mul_one] at hprod
  rw [hprod] at e1
  rcases x with ⟨c0, c1, c2, px⟩
  dsimp only at hc0 e1 hc2 hp
  subst hc0; subst e1; subst hc2; subst hp; rfl

/-- Corollary: if x in FType (k+1) has x.c0 = 1, x.c1 = 1, x.p = .e, then x = 1! -/
theorem fType_c0_c1_one_eq_one (k : Nat) {x : FType (k + 1)}
    (hx : (fullSubgroup (fGen (k + 1))).mem x)
    (hc0 : x.c0 = Grp.one) (hc1 : x.c1 = Grp.one) (hp : x.p = .e) :
    x = Grp.one := by
  rcases fType_prod_invariant k hx with ⟨h, a0, a1, a2, hh, ha0, ha1, ha2, e0, e1, e2, hprod⟩
  rw [hc0] at e0
  have ha0_eq : a0 = Grp.inv h := by
    apply mul_right_cancel (a := h); rw [← e0, Grp.inv_mul_cancel]
  have hh_one : h = Grp.one := by
    have : (fA k).mem (Grp.inv h) := ha0_eq ▸ ha0
    have hinv_one := fA_inter_fH k (Grp.inv h) this ((fH k).inv_mem hh)
    rw [← inv_inv h, hinv_one, inv_one]
  subst hh_one
  rw [Grp.mul_one] at e0 e1 e2
  have ha0_1 : a0 = Grp.one := e0.symm
  have ha1_1 : a1 = Grp.one := by rw [← e1, hc1]
  rw [ha0_1, ha1_1, Grp.one_mul, Grp.one_mul] at hprod
  rw [hprod] at e2
  rcases x with ⟨c0, c1, c2, px⟩
  dsimp only at hc0 hc1 e2 hp
  subst hc0; subst hc1; subst e2; subst hp; rfl

-- ----------------------------------------------------------------------------
-- General Helper Lemmas for Shifting, Restricting, and Injective Homomorphisms
-- ----------------------------------------------------------------------------

/-- Shift a generating tuple gen : Fin (m + 1) -> G to its vertex-figure Fin m -> G (dropping gen 0). -/
def shiftGen {G : Type} {m : Nat} (gen : Fin (m + 1) → G) : Fin m → G :=
  fun i => gen ⟨i.val + 1, by omega⟩

theorem tau_shiftGen {G : Type} [Grp G] {m : Nat} (gen : Fin (m + 1) → G)
    {i j : Nat} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjm : j ≤ m) :
    tau (shiftGen gen) i j = tau gen (i + 1) (j + 1) := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hik : i = k + 1
    · subst hik
      rw [tau_self (shiftGen gen) (by omega) hjm, tau_self gen (by omega) (by omega)]
      simp [shiftGen]
    · rw [tau_step (shiftGen gen) (by omega) (by omega) hjm,
          tau_step gen (by omega) (by omega) (by omega), ih (by omega) (by omega)]
      simp [shiftGen]

theorem polySubgroup_shiftGen_iff {G : Type} [Grp G] {m : Nat} (gen : Fin (m + 1) → G)
    (I : Int → Prop) (g : G) :
    (polySubgroup (shiftGen gen) I).mem g ↔
      (polySubgroup gen (fun k => 1 ≤ k ∧ I (k - 1))).mem g := by
  constructor
  · intro hg
    apply generated_le (H := polySubgroup gen (fun k => 1 ≤ k ∧ I (k - 1))) _ hg
    rintro x ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
    rw [tau_shiftGen gen hi1 hij hjm]
    refine GenMem.base ⟨i + 1, j + 1, by omega, by omega, by omega, ?_, ?_, rfl⟩
    · refine ⟨by omega, ?_⟩
      have : ((i + 1 - 1 : Nat) : Int) - 1 = ((i - 1 : Nat) : Int) := by omega
      rw [this]; exact hiI
    · refine ⟨by omega, ?_⟩
      have : ((j + 1 : Nat) : Int) - 1 = (j : Int) := by omega
      rw [this]; exact hjI
  · intro hg
    apply generated_le (H := polySubgroup (shiftGen gen) I) _ hg
    rintro x ⟨i, j, hi1, hij, hjm, ⟨hi1', hiI⟩, ⟨hj1', hjI⟩, rfl⟩
    have hi2 : 2 ≤ i := by omega
    have hj2 : 2 ≤ j := by omega
    have htau : tau gen i j = tau (shiftGen gen) (i - 1) (j - 1) := by
      have := tau_shiftGen gen (i := i - 1) (j := j - 1) (by omega) (by omega) (by omega)
      have h1 : i - 1 + 1 = i := by omega
      have h2 : j - 1 + 1 = j := by omega
      rw [h1, h2] at this; exact this.symm
    rw [htau]
    refine GenMem.base ⟨i - 1, j - 1, by omega, by omega, by omega, ?_, ?_, rfl⟩
    · have : ((i - 1 - 1 : Nat) : Int) = ((i - 1 : Nat) : Int) - 1 := by omega
      rw [this]; exact hiI
    · have : ((j - 1 : Nat) : Int) = (j : Int) - 1 := by omega
      rw [this]; exact hjI

theorem Hom.map_tau {M N : Type} [Grp M] [Grp N] (f : Hom M N) {m n : Nat}
    (genM : Fin m → M) (genN : Fin n → N) (hmn : m ≤ n)
    (hgen : ∀ i : Fin m, f.toFun (genM i) = genN ⟨i.val, by omega⟩)
    {i j : Nat} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjm : j ≤ m) :
    f.toFun (tau genM i j) = tau genN i j := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hik : i = k + 1
    · subst hik
      rw [tau_self genM (by omega) hjm, tau_self genN (by omega) (by omega), hgen ⟨k + 1 - 1, by omega⟩]
    · rw [tau_step genM (by omega) (by omega) hjm, tau_step genN (by omega) (by omega) (by omega),
          f.map_mul, ih (by omega) (by omega), hgen ⟨k, by omega⟩]

/-- Pulling Inter25 across an injective homomorphism onto a prefix of generators. -/
theorem inter25_prefix_of_inj_hom {M N : Type} [Grp M] [Grp N] (f : Hom M N)
    (hinj : ∀ a b : M, f.toFun a = f.toFun b → a = b)
    {m n : Nat} (hmn : m ≤ n) (genM : Fin m → M) (genN : Fin n → N)
    (hgen : ∀ i : Fin m, f.toFun (genM i) = genN ⟨i.val, by omega⟩)
    (hInter : Inter25 genM) :
    ∀ (I J : Int → Prop) (g : N),
      (∀ k, I k → k ≤ (m : Int)) →
      (∀ k, J k → k ≤ (m : Int)) →
      (polySubgroup genN I).mem g →
      (polySubgroup genN J).mem g →
      (polySubgroup genN (fun k => I k ∧ J k)).mem g := by
  have hlift : ∀ (A : Int → Prop) (g : N), (∀ k, A k → k ≤ (m : Int)) →
      (polySubgroup genN A).mem g → ∃ x : M, (polySubgroup genM A).mem x ∧ f.toFun x = g := by
    intro A g hA hg
    induction hg with
    | base hs =>
      rcases hs with ⟨i, j, hi1, hij, hjn, hiA, hjA, rfl⟩
      have hjm : j ≤ m := by have := hA _ hjA; omega
      exact ⟨tau genM i j, GenMem.base ⟨i, j, hi1, hij, hjm, hiA, hjA, rfl⟩,
             f.map_tau genM genN hmn hgen hi1 hij hjm⟩
    | one => exact ⟨Grp.one, GenMem.one, f.map_one⟩
    | @mul x y _ _ ih1 ih2 =>
      rcases ih1 with ⟨a, ha, rfl⟩; rcases ih2 with ⟨b, hb, rfl⟩
      exact ⟨Grp.mul a b, GenMem.mul ha hb, f.map_mul a b⟩
    | @inv x _ ih =>
      rcases ih with ⟨a, ha, rfl⟩
      exact ⟨Grp.inv a, GenMem.inv ha, f.map_inv a⟩
  intro I J g hI hJ hgI hgJ
  rcases hlift I g hI hgI with ⟨a, ha, rfl⟩
  rcases hlift J (f.toFun a) hJ hgJ with ⟨b, hb, hab⟩
  have hba : b = a := hinj b a hab
  subst hba
  have hab_inter : (polySubgroup genM (fun k => I k ∧ J k)).mem b := (hInter I J b).mp ⟨ha, hb⟩
  apply f.map_genMem (S := fun x => ∃ i j : Nat, 1 ≤ i ∧ i ≤ j ∧ j ≤ m ∧
      (I ((i - 1 : Nat) : Int) ∧ J ((i - 1 : Nat) : Int)) ∧ (I (j : Int) ∧ J (j : Int)) ∧ x = tau genM i j)
    _ hab_inter
  rintro x ⟨i, j, hi1, hij, hjm, hiIJ, hjIJ, rfl⟩
  rw [f.map_tau genM genN hmn hgen hi1 hij hjm]
  exact GenMem.base ⟨i, j, hi1, hij, by omega, hiIJ, hjIJ, rfl⟩

-- ----------------------------------------------------------------------------
-- Injective Facet Embedding fEmb : FType k -> FType (k + 1)
-- ----------------------------------------------------------------------------

def fEmb : (k : Nat) → Hom (FType k) (FType (k + 1))
  | 0 => {
      toFun := fun r =>
        match r.val with
        | 0 => ⟨Grp.one, Grp.one, Grp.one, .e⟩
        | 1 => ⟨Grp.one, Grp.one, Grp.one, .a⟩
        | _ => ⟨Grp.one, Grp.one, Grp.one, .a2⟩
      map_mul := fun a b => by
        have hall : (List.finRange 3).all (fun x : Fin 3 => (List.finRange 3).all (fun y : Fin 3 =>
          (match (Grp.mul x y).val with
           | 0 => (⟨Grp.one, Grp.one, Grp.one, .e⟩ : Wreath (Fin 3))
           | 1 => ⟨Grp.one, Grp.one, Grp.one, .a⟩
           | _ => ⟨Grp.one, Grp.one, Grp.one, .a2⟩) ==
          Grp.mul
            (match x.val with
             | 0 => (⟨Grp.one, Grp.one, Grp.one, .e⟩ : Wreath (Fin 3))
             | 1 => ⟨Grp.one, Grp.one, Grp.one, .a⟩
             | _ => ⟨Grp.one, Grp.one, Grp.one, .a2⟩)
            (match y.val with
             | 0 => (⟨Grp.one, Grp.one, Grp.one, .e⟩ : Wreath (Fin 3))
             | 1 => ⟨Grp.one, Grp.one, Grp.one, .a⟩
             | _ => ⟨Grp.one, Grp.one, Grp.one, .a2⟩))) = true := by decide
        have h : ((match (Grp.mul (G := Fin 3) a b).val with
           | 0 => (⟨Grp.one, Grp.one, Grp.one, .e⟩ : Wreath (Fin 3))
           | 1 => ⟨Grp.one, Grp.one, Grp.one, .a⟩
           | _ => ⟨Grp.one, Grp.one, Grp.one, .a2⟩) ==
          Grp.mul
            (match a.val with
             | 0 => (⟨Grp.one, Grp.one, Grp.one, .e⟩ : Wreath (Fin 3))
             | 1 => ⟨Grp.one, Grp.one, Grp.one, .a⟩
             | _ => ⟨Grp.one, Grp.one, Grp.one, .a2⟩)
            (match b.val with
             | 0 => (⟨Grp.one, Grp.one, Grp.one, .e⟩ : Wreath (Fin 3))
             | 1 => ⟨Grp.one, Grp.one, Grp.one, .a⟩
             | _ => ⟨Grp.one, Grp.one, Grp.one, .a2⟩)) = true :=
          (fin_forall_iff.mp ((fin_forall_iff.mp hall) a)) b
        exact @beq_iff_eq (Wreath (Fin 3)) _ _ _ _ |>.mp h
    }
  | k + 1 => wMap (fEmb k)

theorem fEmb_inj : ∀ (k : Nat) (a b : FType k),
    (fEmb k).toFun a = (fEmb k).toFun b → a = b
  | 0 => fun ⟨a, ha⟩ ⟨b, hb⟩ h => by
    match a, b with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => cases h
  | k + 1 => fun ⟨a0, a1, a2, pa⟩ ⟨b0, b1, b2, pb⟩ h => by
    have h0 := fEmb_inj k a0 b0 (congrArg Wreath.c0 h)
    have h1 := fEmb_inj k a1 b1 (congrArg Wreath.c1 h)
    have h2 := fEmb_inj k a2 b2 (congrArg Wreath.c2 h)
    have hp : pa = pb := congrArg Wreath.p h
    subst h0; subst h1; subst h2; subst hp; rfl

theorem fEmb_gen : ∀ (k : Nat) (i : Fin (k + 1)),
    (fEmb k).toFun (fGen k i) = fGen (k + 1) ⟨i.val, by omega⟩
  | 0 => fun ⟨v, hv⟩ => by
    match v with
    | 0 => rfl
  | k + 1 => fun ⟨v, hv⟩ => by
    match v with
    | 0 =>
      change (wMap (fEmb k)).toFun (wGen (by omega) (fGen k) ⟨0, by omega⟩) =
             wGen (by omega) (fGen (k + 1)) ⟨0, by omega⟩
      rw [wGen_0, wGen_0]; simp [wMap, (fEmb k).map_one]
    | 1 =>
      change (wMap (fEmb k)).toFun (wGen (by omega) (fGen k) ⟨1, by omega⟩) =
             wGen (by omega) (fGen (k + 1)) ⟨1, by omega⟩
      rw [wGen_1, wGen_1]
      dsimp only [wMap]
      rw [(fEmb k).map_one, (fEmb k).map_inv, fEmb_gen k ⟨0, by omega⟩]
    | 2 =>
      have hk2 : 2 ≤ k + 1 := by omega
      have hfin1 : (⟨2, hv⟩ : Fin (k + 2)) = ⟨2, by omega⟩ := rfl
      rw [hfin1]
      change (wMap (fEmb k)).toFun (wGen (by omega) (fGen k) ⟨2, by omega⟩) =
             wGen (by omega) (fGen (k + 1)) ⟨2, by omega⟩
      rw [wGen_2 (by omega) (fGen k) hk2, wGen_2 (by omega) (fGen (k + 1)) (by omega)]
      dsimp only [wMap]
      simp only [(fEmb k).map_mul]
      rw [fEmb_gen k ⟨0, by omega⟩, fEmb_gen k ⟨1, by omega⟩]
    | j + 3 =>
      have hj : j + 2 < k + 1 := by omega
      have hfin1 : (⟨j + 3, hv⟩ : Fin (k + 2)) = ⟨j + 3, by omega⟩ := rfl
      rw [hfin1]
      change (wMap (fEmb k)).toFun (wGen (by omega) (fGen k) ⟨j + 3, by omega⟩) =
             wGen (by omega) (fGen (k + 1)) ⟨j + 3, by omega⟩
      rw [wGen_ge3 (by omega) (fGen k) hj, wGen_ge3 (by omega) (fGen (k + 1)) (by omega)]
      have he := fEmb_gen k ⟨j + 2, hj⟩
      simp [wMap, he]

-- ----------------------------------------------------------------------------
-- Full Intersection Condition (2.5) for the Regular Facet Tower FType k
-- ----------------------------------------------------------------------------

/-- Coordinate-0 projection on G_0 = <s2, ..., s_{m+1}> of W(N) is a homomorphism onto N! -/
theorem wGen_G0_c0_mem {N : Type} [Grp N] {m : Nat} (hm : 1 ≤ m) (alpha : Fin m → N)
    {I : Int → Prop} (hI0 : ∀ k, I k → 1 ≤ k) {g : Wreath N}
    (hg : (polySubgroup (wGen hm alpha) I).mem g) :
    (g.p = .e ∨ g.p = .b) ∧ (polySubgroup alpha (fun k => I (k + 1))).mem g.c0 := by
  let P : Subgroup (Wreath N) := {
    mem := fun x => (x.p = .e ∨ x.p = .b) ∧ (polySubgroup alpha (fun k => I (k + 1))).mem x.c0
    one_mem := ⟨Or.inl rfl, GenMem.one⟩
    mul_mem := by
      rintro ⟨x0, x1, x2, px⟩ ⟨y0, y1, y2, py⟩ ⟨hpx, hx0⟩ ⟨hpy, hy0⟩
      dsimp only at hpx hx0 hpy hy0
      rcases hpx with rfl | rfl <;> rcases hpy with rfl | rfl <;>
        exact ⟨by simp [Grp.mul, Wreath.mul, S3.mul], GenMem.mul hx0 hy0⟩
    inv_mem := by
      rintro ⟨x0, x1, x2, px⟩ ⟨hpx, hx0⟩
      dsimp only at hpx hx0
      rcases hpx with rfl | rfl <;>
        exact ⟨by simp [Grp.inv, Wreath.inv, S3.inv], GenMem.inv hx0⟩
  }
  apply generated_le (H := P) _ hg
  rintro x ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
  have hi2 : 2 ≤ i := by have := hI0 _ hiI; omega
  have hj2 : 2 ≤ j := by omega
  -- Check tau (wGen hm alpha) i j has c0 = tau alpha (i - 1) (j - 1) and p in {e, b}!
  have hc0 : (tau (wGen hm alpha) i j).c0 = tau alpha (i - 1) (j - 1) ∧
      ((tau (wGen hm alpha) i j).p = .e ∨ (tau (wGen hm alpha) i j).p = .b) := by
    clear hiI hjI
    induction j with
    | zero => omega
    | succ t iht =>
      by_cases hit : i = t + 1
      · subst hit
        rw [tau_self (wGen hm alpha) (by omega) hjm, tau_self alpha (by omega) (by omega)]
        match t with
        | 0 => omega
        | 1 => exact ⟨rfl, Or.inr rfl⟩
        | 2 =>
          have hm2 : 2 ≤ m := by omega
          have hfin : (⟨2 + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨2, by omega⟩ := Fin.ext rfl
          rw [hfin, wGen_2 hm alpha hm2]; exact ⟨rfl, Or.inl rfl⟩
        | q + 3 =>
          have hfin : (⟨q + 3 + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨q + 3, by omega⟩ := Fin.ext rfl
          rw [hfin, wGen_ge3 hm alpha (j := q) (by omega)]; exact ⟨rfl, Or.inl rfl⟩
      · rw [tau_step (wGen hm alpha) (by omega) (by omega) hjm]
        have ⟨hc, hp⟩ := iht (by omega) (by omega) (by omega)
        have hstep_a : tau alpha (i - 1) t = Grp.mul (tau alpha (i - 1) (t - 1)) (alpha ⟨t - 1, by omega⟩) := by
          have hs := tau_step alpha (i := i - 1) (j := t - 1) (by omega) (by omega) (by omega)
          exact Eq.trans (congrArg (tau alpha (i - 1)) (by omega)) hs
        have hwt : (wGen hm alpha ⟨t, by omega⟩).c0 = alpha ⟨t - 1, by omega⟩ ∧
            ((wGen hm alpha ⟨t, by omega⟩).p = .e ∨ (wGen hm alpha ⟨t, by omega⟩).p = .b) := by
          have ht_cases : t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
          rcases ht_cases with rfl | rfl | ht3
          · exact ⟨rfl, Or.inr rfl⟩
          · have hm2 : 2 ≤ m := by omega
            rw [wGen_2 hm alpha hm2]; exact ⟨rfl, Or.inl rfl⟩
          · rw [wGen_ge3_idx hm alpha ht3 (by omega)]; exact ⟨rfl, Or.inl rfl⟩
        rcases hp with hp | hp <;> rcases hwt.2 with hp2 | hp2 <;>
          refine ⟨?_, by simp [Grp.mul, Wreath.mul, hp, hp2, S3.mul]⟩
        all_goals (simp [Grp.mul, Wreath.mul, S3.act, hp, hc, hwt.1, ← hstep_a])
  refine ⟨hc0.2, ?_⟩
  rw [hc0.1]
  refine GenMem.base ⟨i - 1, j - 1, by omega, by omega, by omega, ?_, ?_, rfl⟩
  · dsimp only
    have h1 : ((i - 1 - 1 : Nat) : Int) + 1 = ((i - 1 : Nat) : Int) := by omega
    rw [h1]; exact hiI
  · dsimp only
    have h1 : ((j - 1 : Nat) : Int) + 1 = (j : Int) := by omega
    rw [h1]; exact hjI

/-- On K = <s3, ..., s_{k+2}> in FType (k+1), every x has p = .e and c1 = fEta k c0! -/
theorem fType_K_invariant (k : Nat) {I : Int → Prop} (hI : ∀ t, I t → 2 ≤ t)
    {x : FType (k + 1)} (hx : (polySubgroup (fGen (k + 1)) I).mem x) :
    x.p = .e ∧ x.c1 = (fEta k).toFun x.c0 := by
  let P : Subgroup (FType (k + 1)) := {
    mem := fun g => g.p = .e ∧ g.c1 = (fEta k).toFun g.c0
    one_mem := ⟨rfl, ((fEta k).map_one).symm⟩
    mul_mem := by
      rintro ⟨x0, x1, x2, px⟩ ⟨y0, y1, y2, py⟩ ⟨hpx, hx1⟩ ⟨hpy, hy1⟩
      dsimp only at hpx hx1 hpy hy1; subst hpx; subst hpy
      refine ⟨rfl, ?_⟩
      change Grp.mul x1 y1 = (fEta k).toFun (Grp.mul x0 y0)
      rw [(fEta k).map_mul, hx1, hy1]
    inv_mem := by
      rintro ⟨x0, x1, x2, px⟩ ⟨hpx, hx1⟩
      dsimp only at hpx hx1; subst hpx
      refine ⟨rfl, ?_⟩
      change Grp.inv x1 = (fEta k).toFun (Grp.inv x0)
      rw [(fEta k).map_inv, hx1]
  }
  apply generated_le (H := P) _ hx
  rintro y ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
  have hi3 : 3 ≤ i := by have := hI _ hiI; omega
  clear hiI hjI
  induction j with
  | zero => omega
  | succ t iht =>
    have hgenP : ∀ (t : Nat) (ht2 : 2 ≤ t) (htm : t < k + 2), P.mem (fGen (k + 1) ⟨t, htm⟩) := by
      intro t ht2 htm
      match t with
      | 0 | 1 => omega
      | 2 =>
        have hk2 : 2 ≤ k + 1 := by omega
        have hfin : (⟨2, htm⟩ : Fin (k + 2)) = ⟨2, by omega⟩ := rfl
        rw [hfin]
        change P.mem (wGen (by omega) (fGen k) ⟨2, by omega⟩)
        rw [wGen_2 (by omega) (fGen k) hk2]
        cases k with
        | zero => omega
        | succ k' => exact ⟨rfl, (fEta_s2 k').symm⟩
      | q + 3 =>
        have hq : q + 2 < k + 1 := by omega
        have hfin : (⟨q + 3, htm⟩ : Fin (k + 2)) = ⟨q + 3, by omega⟩ := rfl
        rw [hfin]
        change P.mem (wGen (by omega) (fGen k) ⟨q + 3, by omega⟩)
        rw [wGen_ge3 (by omega) (fGen k) hq]
        exact ⟨rfl, (fEta_ge2 k ⟨q + 2, hq⟩ (by dsimp; omega)).symm⟩
    by_cases hit : i = t + 1
    · subst hit; rw [tau_self (fGen (k + 1)) (by omega) hjm]
      exact hgenP t (by omega) (by omega)
    · rw [tau_step (fGen (k + 1)) (by omega) (by omega) hjm]
      exact P.mul_mem (iht (by omega) (by omega)) (hgenP t (by omega) (by omega))

/-- Surjectivity of c0 : polySubgroup (fGen (k+1)) (k >= 2 ∧ I (k-1)) -> polySubgroup (fGen k) (k >= 1 ∧ I k). -/
theorem fType_K_lift (k : Nat) {I : Int → Prop} (hI : ∀ t, I t → 1 ≤ t)
    {y : FType k} (hy : (polySubgroup (fGen k) I).mem y) :
    ∃ x : FType (k + 1), (polySubgroup (fGen (k + 1)) (fun t => I (t - 1))).mem x ∧ x.c0 = y := by
  induction hy with
  | base hs =>
    rcases hs with ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
    have hi2 : 2 ≤ i := by have := hI _ hiI; omega
    have htau_mem : (polySubgroup (fGen (k + 1)) (fun t => I (t - 1))).mem (tau (fGen (k + 1)) (i + 1) (j + 1)) := by
      refine GenMem.base ⟨i + 1, j + 1, by omega, by omega, by omega, ?_, ?_, rfl⟩
      · dsimp only
        have : ((i + 1 - 1 : Nat) : Int) - 1 = ((i - 1 : Nat) : Int) := by omega
        rw [this]; exact hiI
      · dsimp only
        have : ((j + 1 : Nat) : Int) - 1 = (j : Int) := by omega
        rw [this]; exact hjI
    have hc0 : (tau (fGen (k + 1)) (i + 1) (j + 1)).c0 = tau (fGen k) i j := by
      have htau_eq : tau (fGen (k + 1)) (i + 1) (j + 1) =
                     tau (G := Wreath (FType k)) (wGen (by omega) (fGen k)) (i + 1) (j + 1) := rfl
      rw [htau_eq]
      by_cases hi2' : i = 2
      · subst hi2'
        by_cases hj2 : j = 2
        · subst hj2
          rw [tau_self (wGen (by omega) (fGen k)) (by omega) (by omega),
              wGen_2 (by omega) (fGen k) (by omega),
              tau_self (fGen k) (by omega) hjm]
        · change (tau (wGen (by omega) (fGen k)) 3 (j + 1)).c0 = tau (fGen k) 2 j
          rw [wGen_tau_3_j (by omega) (fGen k) (by omega) (by omega)]
          rfl
      · rw [wGen_tau_ge4 (by omega) (fGen k) (by omega) (by omega) (by omega)]
        rfl
    exact ⟨tau (fGen (k + 1)) (i + 1) (j + 1), htau_mem, hc0⟩
  | one => exact ⟨Grp.one, GenMem.one, rfl⟩
  | @mul u v hu hv ih1 ih2 =>
    rcases ih1 with ⟨x1, hx1, rfl⟩; rcases ih2 with ⟨x2, hx2, rfl⟩
    have hx1p := (fType_K_invariant k (fun t ht => by have := hI _ ht; omega) hx1).1
    refine ⟨Grp.mul x1 x2, GenMem.mul hx1 hx2, ?_⟩
    rcases x1 with ⟨a0, a1, a2, px1⟩; dsimp only at hx1p; subst hx1p; rfl
  | @inv u hu ih =>
    rcases ih with ⟨x1, hx1, rfl⟩
    have hx1p := (fType_K_invariant k (fun t ht => by have := hI _ ht; omega) hx1).1
    refine ⟨Grp.inv x1, GenMem.inv hx1, ?_⟩
    rcases x1 with ⟨a0, a1, a2, px1⟩; dsimp only at hx1p; subst hx1p; rfl

/-- Full Intersection Condition (2.5) for FType k for ALL k >= 0! -/
theorem fGen_inter25 : ∀ k : Nat, Inter25 (fGen k)
  | 0 => by
    rw [inter25_iff]
    intro I J g hgI hgJ
    have htriv : ∀ (A : Int → Prop) (x : FType 0), (¬ A 0 ∨ ¬ A 1) →
        (polySubgroup (fGen 0) A).mem x → x = Grp.one := by
      intro A x hA hx
      induction hx with
      | base hs =>
        rcases hs with ⟨i, j, hi1, hij, hj1, hiA, hjA, rfl⟩
        have hi : i = 1 := by omega
        have hj : j = 1 := by omega
        subst hi; subst hj
        rcases hA with h0 | h1
        · exact absurd hiA h0
        · exact absurd hjA h1
      | one => rfl
      | @mul u v _ _ ih1 ih2 => rw [ih1, ih2, Grp.one_mul]
      | @inv u _ ih => rw [ih, inv_one]
    by_cases hI0 : I 0 <;> by_cases hJ0 : J 0 <;> by_cases hI1 : I 1 <;> by_cases hJ1 : J 1
    · apply generated_le (H := polySubgroup (fGen 0) (fun k => I k ∧ J k)) _ hgI
      rintro x ⟨i, j, hi1, hij, hj1, _, _, rfl⟩
      have hi : i = 1 := by omega
      have hj : j = 1 := by omega
      subst hi; subst hj
      exact GenMem.base ⟨1, 1, Nat.le_refl 1, Nat.le_refl 1, Nat.le_refl 1, ⟨hI0, hJ0⟩, ⟨hI1, hJ1⟩, rfl⟩
    · rw [htriv J g (Or.inr hJ1) hgJ]; exact GenMem.one
    · rw [htriv I g (Or.inr hI1) hgI]; exact GenMem.one
    · rw [htriv I g (Or.inr hI1) hgI]; exact GenMem.one
    · rw [htriv J g (Or.inl hJ0) hgJ]; exact GenMem.one
    · rw [htriv J g (Or.inl hJ0) hgJ]; exact GenMem.one
    · rw [htriv I g (Or.inr hI1) hgI]; exact GenMem.one
    · rw [htriv I g (Or.inr hI1) hgI]; exact GenMem.one
    · rw [htriv I g (Or.inl hI0) hgI]; exact GenMem.one
    · rw [htriv I g (Or.inl hI0) hgI]; exact GenMem.one
    · rw [htriv I g (Or.inl hI0) hgI]; exact GenMem.one
    · rw [htriv I g (Or.inl hI0) hgI]; exact GenMem.one
    · rw [htriv I g (Or.inl hI0) hgI]; exact GenMem.one
    · rw [htriv I g (Or.inl hI0) hgI]; exact GenMem.one
    · rw [htriv I g (Or.inl hI0) hgI]; exact GenMem.one
    · rw [htriv I g (Or.inl hI0) hgI]; exact GenMem.one
  | 1 => by
    apply inter25_rank3 (fGen 1) (fGen_rel_2_4 1) (fGen_orders_ge_3 1 ⟨0, by omega⟩).1 (fGen_orders_ge_3 1 ⟨1, by omega⟩).1
    intro g h1 h2
    have h1_inv : g.c0 = Grp.one ∧ g.c1 = Grp.one ∧ g.c2 = Grp.one ∧ (g.p = .e ∨ g.p = .a ∨ g.p = .a2) := by
      let H : Subgroup (FType 1) := {
        mem := fun x => x.c0 = Grp.one ∧ x.c1 = Grp.one ∧ x.c2 = Grp.one ∧ (x.p = .e ∨ x.p = .a ∨ x.p = .a2)
        one_mem := ⟨rfl, rfl, rfl, Or.inl rfl⟩
        mul_mem := by
          rintro ⟨x0, x1, x2, px⟩ ⟨y0, y1, y2, py⟩ ⟨hx0, hx1, hx2, hpx⟩ ⟨hy0, hy1, hy2, hpy⟩
          dsimp only at hx0 hx1 hx2 hpx hy0 hy1 hy2 hpy
          subst hx0; subst hx1; subst hx2; subst hy0; subst hy1; subst hy2
          rcases hpx with rfl | rfl | rfl <;> rcases hpy with rfl | rfl | rfl <;>
            refine ⟨rfl, rfl, rfl, ?_⟩
          all_goals (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
        inv_mem := by
          rintro ⟨x0, x1, x2, px⟩ ⟨hx0, hx1, hx2, hpx⟩
          dsimp only at hx0 hx1 hx2 hpx
          subst hx0; subst hx1; subst hx2
          rcases hpx with rfl | rfl | rfl <;> refine ⟨rfl, rfl, rfl, ?_⟩
          all_goals (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      }
      exact generated_le (H := H) (by rintro _ rfl; exact ⟨rfl, rfl, rfl, Or.inr (Or.inl rfl)⟩) h1
    have h2_G0 : (polySubgroup (wGen (by omega) (fGen 0)) (fun x => 1 ≤ x ∧ x ≤ ((1 + 1 : Nat) : Int))).mem g :=
      generated_le (H := polySubgroup (wGen (by omega) (fGen 0)) (fun x => 1 ≤ x ∧ x ≤ ((1 + 1 : Nat) : Int)))
        (by rintro _ rfl; exact gen_mem_polySubgroup (wGen (by omega) (fGen 0)) ⟨1, by omega⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩) h2
    have h2_p := wGen_G0_projS3 (by omega) (fGen 0) h2_G0
    rcases g with ⟨c0, c1, c2, px⟩
    rcases h1_inv with ⟨hc0, hc1, hc2, hpx⟩
    dsimp only at hc0 hc1 hc2 hpx h2_p
    subst hc0; subst hc1; subst hc2
    rcases hpx with rfl | rfl | rfl <;> rcases h2_p with h | h <;> cases h; rfl
  | k + 2 => by
    have ih := fGen_inter25 (k + 1)
    -- Step 1: Facet <s1, ..., s_{k+2}> satisfies Inter25 via fEmb (k+1)!
    have hFacet : ∀ (I J : Int → Prop) (g : FType (k + 2)),
        (∀ t, I t → t < ((k + 2 + 1 : Nat) : Int)) →
        (∀ t, J t → t < ((k + 2 + 1 : Nat) : Int)) →
        (polySubgroup (fGen (k + 2)) I).mem g →
        (polySubgroup (fGen (k + 2)) J).mem g →
        (polySubgroup (fGen (k + 2)) (fun t => I t ∧ J t)).mem g := by
      intro I J g hI hJ hgI hgJ
      exact inter25_prefix_of_inj_hom (fEmb (k + 1)) (fEmb_inj (k + 1)) (by omega)
        (fGen (k + 1)) (fGen (k + 2)) (fEmb_gen (k + 1)) ih I J g
        (fun t ht => by have := hI t ht; omega) (fun t ht => by have := hJ t ht; omega) hgI hgJ
    -- Step 2: K = <s3, ..., s_{k+3}> satisfies Inter25 via c0 injectivity!
    have hK_inter : ∀ (I J : Int → Prop) (g : FType (k + 2)),
        (∀ t, I t → 2 ≤ t) →
        (∀ t, J t → 2 ≤ t) →
        (polySubgroup (fGen (k + 2)) I).mem g →
        (polySubgroup (fGen (k + 2)) J).mem g →
        (polySubgroup (fGen (k + 2)) (fun t => I t ∧ J t)).mem g := by
      intro I J g hI hJ hgI hgJ
      have hc0_I := (wGen_G0_c0_mem (by omega) (fGen (k + 1)) (fun t ht => by have := hI t ht; omega) hgI).2
      have hc0_J := (wGen_G0_c0_mem (by omega) (fGen (k + 1)) (fun t ht => by have := hJ t ht; omega) hgJ).2
      have hc0_IJ := (ih (fun t => I (t + 1)) (fun t => J (t + 1)) g.c0).mp ⟨hc0_I, hc0_J⟩
      rcases fType_K_lift (k + 1) (I := fun t => I (t + 1) ∧ J (t + 1))
        (fun t ht => by have := hI _ ht.1; omega) hc0_IJ with ⟨h, hh, hhc0⟩
      have hh_IJ : (polySubgroup (fGen (k + 2)) (fun t => I t ∧ J t)).mem h :=
        polySubgroup_mono (fGen (k + 2)) (fun t ht => by
          have : t - 1 + 1 = t := by omega
          rw [this] at ht; exact ht) hh
      -- Now u = g * h^-1 lies in K (I), has u.c0 = 1, hence u.c1 = fEta(1) = 1 and u.p = .e, so u = 1!
      have hu_I : (polySubgroup (fGen (k + 2)) I).mem (Grp.mul g (Grp.inv h)) :=
        (polySubgroup (fGen (k + 2)) I).mul_mem hgI
          ((polySubgroup (fGen (k + 2)) I).inv_mem (polySubgroup_mono (fGen (k + 2)) (fun _ ht => ht.1) hh_IJ))
      have ⟨hup, huc1⟩ := fType_K_invariant (k + 1) hI hu_I
      have hgp := (fType_K_invariant (k + 1) hI hgI).1
      have hhp := (fType_K_invariant (k + 1) (fun t ht => hI t ht.1) hh_IJ).1
      have huc0 : (Grp.mul g (Grp.inv h)).c0 = Grp.one := by
        rcases g with ⟨g0, g1, g2, pg⟩; rcases h with ⟨h0, h1, h2, ph⟩
        dsimp only at hgp hhp hhc0; subst hgp; subst hhp; subst h0
        change Grp.mul g0 (Grp.inv g0) = Grp.one; exact Grp.mul_inv_cancel g0
      have huc1_one : (Grp.mul g (Grp.inv h)).c1 = Grp.one := by
        rw [huc1, huc0, (fEta (k + 1)).map_one]
      have hu_full : (fullSubgroup (fGen (k + 2))).mem (Grp.mul g (Grp.inv h)) :=
        polySubgroup_mono (fGen (k + 2)) (fun _ _ => trivial) hu_I
      have hu_one : Grp.mul g (Grp.inv h) = Grp.one :=
        fType_c0_c1_one_eq_one (k + 1) hu_full huc0 huc1_one hup
      have hgh : g = h := by
        apply mul_right_cancel (a := Grp.inv h); rw [hu_one, Grp.mul_inv_cancel]
      rw [hgh]; exact hh_IJ
    -- Step 3: Vertex-figure G_0 = <s2, ..., s_{k+3}> satisfies Inter25 via schulte_weiss_prop7 on shiftGen!
    have hVFig : ∀ (I J : Int → Prop) (g : FType (k + 2)),
        (∀ t, I t → 0 < t) →
        (∀ t, J t → 0 < t) →
        (polySubgroup (fGen (k + 2)) I).mem g →
        (polySubgroup (fGen (k + 2)) J).mem g →
        (polySubgroup (fGen (k + 2)) (fun t => I t ∧ J t)).mem g := by
      have hG0_rel : Rel24 (shiftGen (fGen (k + 2))) := by
        intro i j hi1 hij hjm
        rw [tau_shiftGen (fGen (k + 2)) hi1 (Nat.le_of_lt hij) hjm]
        exact fGen_rel_2_4 (k + 2) (i + 1) (j + 1) (by omega) (by omega) (by omega)
      have hG0_left : ∀ j : Nat, j < k + 2 → ∀ g : FType (k + 2),
          (polySubgroup (shiftGen (fGen (k + 2))) (fun x => 0 ≤ x ∧ x ≤ (j : Int))).mem g →
          (polySubgroup (shiftGen (fGen (k + 2))) (fun x => 1 ≤ x ∧ x ≤ ((k + 2 : Nat) : Int))).mem g →
          (polySubgroup (shiftGen (fGen (k + 2))) (fun x => 1 ≤ x ∧ x ≤ (j : Int))).mem g := by
        intro j hj g hgL hgR
        rw [polySubgroup_shiftGen_iff] at hgL hgR ⊢
        have hc0_L := (wGen_G0_c0_mem (by omega) (fGen (k + 1)) (fun t ht => ht.1) hgL).2
        have hc0_R := (wGen_G0_c0_mem (by omega) (fGen (k + 1)) (fun t ht => ht.1) hgR).2
        have hc0_cap := (ih _ _ g.c0).mp ⟨hc0_L, hc0_R⟩
        rcases fType_K_lift (k + 1) (I := fun t => (1 ≤ t + 1 ∧ 0 ≤ t + 1 - 1 ∧ t + 1 - 1 ≤ (j : Int)) ∧
            (1 ≤ t + 1 ∧ 1 ≤ t + 1 - 1 ∧ t + 1 - 1 ≤ ((k + 2 : Nat) : Int)))
          (fun t ht => by omega) hc0_cap with ⟨h, hh, hhc0⟩
        have hh_target : (polySubgroup (fGen (k + 2)) (fun x => 1 ≤ x ∧ 1 ≤ x - 1 ∧ x - 1 ≤ (j : Int))).mem h :=
          polySubgroup_mono (fGen (k + 2)) (fun t ht => by omega) hh
        have hu_R : (polySubgroup (fGen (k + 2)) (fun x => 1 ≤ x ∧ 1 ≤ x - 1 ∧ x - 1 ≤ ((k + 2 : Nat) : Int))).mem
            (Grp.mul g (Grp.inv h)) :=
          (polySubgroup (fGen (k + 2)) _).mul_mem hgR
            ((polySubgroup (fGen (k + 2)) _).inv_mem (polySubgroup_mono (fGen (k + 2)) (fun t ht => by omega) hh_target))
        have ⟨hup, huc1⟩ := fType_K_invariant (k + 1) (fun t ht => by omega) hu_R
        have hgp := (fType_K_invariant (k + 1) (fun t ht => by omega) hgR).1
        have hhp := (fType_K_invariant (k + 1) (fun t ht => by omega) hh_target).1
        have huc0 : (Grp.mul g (Grp.inv h)).c0 = Grp.one := by
          rcases g with ⟨g0, g1, g2, pg⟩; rcases h with ⟨h0, h1, h2, ph⟩
          dsimp only at hgp hhp hhc0; subst hgp; subst hhp; subst h0
          change Grp.mul g0 (Grp.inv g0) = Grp.one; exact Grp.mul_inv_cancel g0
        have hu_one : Grp.mul g (Grp.inv h) = Grp.one :=
          fType_c0_c1_one_eq_one (k + 1) (polySubgroup_mono (fGen (k + 2)) (fun _ _ => trivial) hu_R)
            huc0 (by rw [huc1, huc0, (fEta (k + 1)).map_one]) hup
        have hgh : g = h := by
          apply mul_right_cancel (a := Grp.inv h); rw [hu_one, Grp.mul_inv_cancel]
        rw [hgh]; exact hh_target
      have hG0_inter : Inter25 (shiftGen (fGen (k + 2))) := by
        apply schulte_weiss_prop7 (shiftGen (fGen (k + 2))) hG0_rel (by omega)
        · exact (fGen_orders_ge_3 (k + 2) ⟨1, by omega⟩).1
        · exact (fGen_orders_ge_3 (k + 2) ⟨k + 2, by omega⟩).1
        · intro A B g hA hB hgA hgB
          rw [polySubgroup_shiftGen_iff] at hgA hgB ⊢
          exact polySubgroup_mono (fGen (k + 2)) (fun t ht => ⟨ht.1.1, ht.1.2, ht.2.2⟩)
            (hFacet _ _ g (fun t ht => by have := hA _ ht.2; omega) (fun t ht => by have := hB _ ht.2; omega) hgA hgB)
        · intro A B g hA hB hgA hgB
          rw [polySubgroup_shiftGen_iff] at hgA hgB ⊢
          exact polySubgroup_mono (fGen (k + 2)) (fun t ht => ⟨ht.1.1, ht.1.2, ht.2.2⟩)
            (hK_inter _ _ g (fun t ht => by have := hA _ ht.2; omega) (fun t ht => by have := hB _ ht.2; omega) hgA hgB)
        · exact hG0_left
        · intro j hj1 hjm g hgL hgR
          have hg_K : (polySubgroup (shiftGen (fGen (k + 2))) (fun x => 1 ≤ x ∧ x ≤ ((k + 2 : Nat) : Int))).mem g :=
            polySubgroup_mono (shiftGen (fGen (k + 2))) (fun x hx => ⟨by omega, hx.2⟩) hgR
          have hg_m := hG0_left (k + 1) (by omega) g hgL hg_K
          rw [polySubgroup_shiftGen_iff] at hg_m hgR ⊢
          exact polySubgroup_mono (fGen (k + 2)) (fun t ht => ⟨ht.1.1, ht.2.2.1, ht.1.2.2⟩)
            (hK_inter _ _ g (fun t ht => by omega) (fun t ht => by omega) hg_m hgR)
      intro I J g hI hJ hgI hgJ
      have hgI' : (polySubgroup (shiftGen (fGen (k + 2))) (fun t => I (t + 1))).mem g := by
        rw [polySubgroup_shiftGen_iff]
        exact polySubgroup_mono (fGen (k + 2)) (fun t ht => ⟨by have := hI t ht; omega, by have h1 : t - 1 + 1 = t := (by omega); rw [h1]; exact ht⟩) hgI
      have hgJ' : (polySubgroup (shiftGen (fGen (k + 2))) (fun t => J (t + 1))).mem g := by
        rw [polySubgroup_shiftGen_iff]
        exact polySubgroup_mono (fGen (k + 2)) (fun t ht => ⟨by have := hJ t ht; omega, by have h1 : t - 1 + 1 = t := (by omega); rw [h1]; exact ht⟩) hgJ
      have hcap := (hG0_inter _ _ g).mp ⟨hgI', hgJ'⟩
      rw [polySubgroup_shiftGen_iff] at hcap
      exact polySubgroup_mono (fGen (k + 2)) (fun t ht => by have h1 : t - 1 + 1 = t := (by omega); rw [h1] at ht; exact ht.2) hcap
    -- Step 4: Combine via wGen_inter25!
    exact wGen_inter25 (by omega) (fGen (k + 1)) (fGen_s1_cube (k + 1)) (fGen_rel_2_4 (k + 1))
      (fGen_orders_ge_3 (k + 2) ⟨k + 2, by omega⟩).1 hFacet hVFig

-- ============================================================================
-- Section 6: Chiral (0, 2)-Flat Tower P_d = W^{d-3}(P3) (d >= 4)
-- ============================================================================

/-- Power of 3 mod 7 indexed by Fin 6: 3^0=1, 3^1=3, 3^2=2, 3^3=6, 3^4=4, 3^5=5. -/
def pow3mod7 (b : Fin 6) : Nat :=
  match b.val with
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 6
  | 4 => 4
  | _ => 5

structure P3 where
  a : Fin 7
  b : Fin 6
  deriving DecidableEq

instance : Grp P3 where
  one := ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
  mul x y :=
    ⟨⟨(x.a.val + pow3mod7 x.b * y.a.val) % 7, Nat.mod_lt _ (by omega)⟩,
     ⟨(x.b.val + y.b.val) % 6, Nat.mod_lt _ (by omega)⟩⟩
  inv x :=
    let bi : Fin 6 := ⟨(6 - x.b.val) % 6, Nat.mod_lt _ (by omega)⟩
    ⟨⟨(pow3mod7 bi * (7 - x.a.val)) % 7, Nat.mod_lt _ (by omega)⟩, bi⟩
  mul_assoc x y z := by
    rcases x with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
    rcases y with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
    rcases z with ⟨⟨a3, ha3⟩, ⟨b3, hb3⟩⟩
    congr 1
    · apply Fin.ext; dsimp only
      match b1, b2 with
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
      | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
      | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
      | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
      | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
      | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
        simp [pow3mod7]; omega
    · apply Fin.ext; dsimp only; omega
  one_mul x := by
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    congr 1 <;> (apply Fin.ext; simp [pow3mod7]; omega)
  mul_one x := by
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    congr 1 <;> (apply Fin.ext; simp; omega)
  inv_mul_cancel x := by
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    congr 1
    · apply Fin.ext; dsimp only
      match b with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [pow3mod7]; omega
    · apply Fin.ext; simp; omega
  mul_inv_cancel x := by
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    congr 1
    · apply Fin.ext; dsimp only
      match b with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [pow3mod7]; omega
    · apply Fin.ext; simp; omega

def p3Gen : Fin 2 → P3
  | ⟨0, _⟩ => ⟨⟨0, by omega⟩, ⟨2, by omega⟩⟩
  | ⟨1, _⟩ => ⟨⟨1, by omega⟩, ⟨1, by omega⟩⟩

theorem p3_s1_cube :
    Grp.mul (Grp.mul (p3Gen ⟨0, by omega⟩) (p3Gen ⟨0, by omega⟩))
            (p3Gen ⟨0, by omega⟩) = Grp.one := by decide

theorem p3_orders_ge_3 : ∀ i : Fin 2,
    p3Gen i ≠ Grp.one ∧ Grp.mul (p3Gen i) (p3Gen i) ≠ Grp.one := by
  intro i
  have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
  rcases hi with rfl | rfl
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

theorem p3_rel_2_4 : Rel24 p3Gen := by
  intro i j hi1 hij hj2
  have hi : i = 1 := by omega
  have hj : j = 2 := by omega
  subst hi; subst hj; decide

def p3_a_fin (b : Fin 6) : Fin 7 :=
  match b.val with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨4, by omega⟩
  | 3 => ⟨6, by omega⟩
  | 4 => ⟨5, by omega⟩
  | _ => ⟨2, by omega⟩

theorem p3_inter25 : Inter25 p3Gen := by
  apply inter25_rank3 p3Gen p3_rel_2_4 (p3_orders_ge_3 ⟨0, by omega⟩).1 (p3_orders_ge_3 ⟨1, by omega⟩).1
  intro g h1 h2
  have ha : g.a.val = 0 := by
    let H : Subgroup P3 := {
      mem := fun x => x.a.val = 0
      one_mem := rfl
      mul_mem := by
        rintro ⟨⟨ax, hax⟩, bx⟩ ⟨⟨ay, hay⟩, by_⟩ hx hy
        dsimp only at hx hy; subst hx; subst hy
        simp [Grp.mul]
      inv_mem := by
        rintro ⟨⟨ax, hax⟩, bx⟩ hx
        dsimp only at hx; subst hx
        simp [Grp.inv]
    }
    exact generated_le (H := H) (by rintro _ rfl; rfl) h1
  have hab : g.a = p3_a_fin g.b := by
    let H : Subgroup P3 := {
      mem := fun x => x.a = p3_a_fin x.b
      one_mem := rfl
      mul_mem := by
        rintro x y hx hy
        have hall : (List.finRange 6).all (fun b1 => (List.finRange 6).all (fun b2 =>
          (Grp.mul (⟨p3_a_fin b1, b1⟩ : P3) ⟨p3_a_fin b2, b2⟩).a ==
          p3_a_fin (Grp.mul (⟨p3_a_fin b1, b1⟩ : P3) ⟨p3_a_fin b2, b2⟩).b)) = true := by
          decide
        have hcheck := beq_iff_eq.mp ((fin_forall_iff.mp ((fin_forall_iff.mp hall) x.b)) y.b)
        rcases x with ⟨ax, bx⟩; rcases y with ⟨ay, by_⟩
        dsimp only at hx hy hcheck
        subst hx; subst hy; exact hcheck
      inv_mem := by
        rintro x hx
        have hall : (List.finRange 6).all (fun b1 =>
          (Grp.inv (⟨p3_a_fin b1, b1⟩ : P3)).a ==
          p3_a_fin (Grp.inv (⟨p3_a_fin b1, b1⟩ : P3)).b) = true := by
          decide
        have hcheck := beq_iff_eq.mp ((fin_forall_iff.mp hall) x.b)
        rcases x with ⟨ax, bx⟩
        dsimp only at hx hcheck
        subst hx; exact hcheck
    }
    exact generated_le (H := H) (by rintro _ rfl; rfl) h2
  rcases g with ⟨⟨a, ha'⟩, ⟨b, hb'⟩⟩
  dsimp only at ha hab; subst ha
  have hab_val := congrArg Fin.val hab
  dsimp only at hab_val
  match b with
  | 0 => rfl
  | 1 | 2 | 3 | 4 | 5 => simp [p3_a_fin] at hab_val; try omega

-- ----------------------------------------------------------------------------
-- Recursive Chiral Flat Tower PType k (rank d = k + 3)
-- ----------------------------------------------------------------------------

def PType : Nat → Type
  | 0 => P3
  | k + 1 => Wreath (PType k)

instance instDecidableEqPType : ∀ k : Nat, DecidableEq (PType k)
  | 0 => inferInstanceAs (DecidableEq P3)
  | k + 1 => @instDecidableEqWreath (PType k) (instDecidableEqPType k)

instance instGrpPType : ∀ k : Nat, Grp (PType k)
  | 0 => inferInstanceAs (Grp P3)
  | k + 1 => @instGrpWreath (PType k) (instGrpPType k)

def pGen : (k : Nat) → Fin (k + 2) → PType k
  | 0 => p3Gen
  | k + 1 => wGen (by omega : 1 ≤ k + 2) (pGen k)

theorem pGen_s1_cube : ∀ k : Nat,
    Grp.mul (Grp.mul (pGen k ⟨0, by omega⟩) (pGen k ⟨0, by omega⟩))
            (pGen k ⟨0, by omega⟩) = Grp.one
  | 0 => p3_s1_cube
  | k + 1 => wGen_s1_cube (by omega) (pGen k)

theorem pGen_orders_ge_3 : ∀ k : Nat, ∀ i : Fin (k + 2),
    pGen k i ≠ Grp.one ∧ Grp.mul (pGen k i) (pGen k i) ≠ Grp.one
  | 0 => p3_orders_ge_3
  | k + 1 => wGen_orders_ge_3 (by omega) (pGen k) (pGen_s1_cube k) (pGen_orders_ge_3 k)

theorem pGen_rel_2_4 : ∀ k : Nat, Rel24 (pGen k)
  | 0 => p3_rel_2_4
  | k + 1 => wGen_rel_2_4 (by omega) (pGen k) (pGen_s1_cube k) (pGen_rel_2_4 k)

-- ----------------------------------------------------------------------------
-- Injective Facet Embedding pEmb : FType k -> PType k
-- ----------------------------------------------------------------------------

def pEmb : (k : Nat) → Hom (FType k) (PType k)
  | 0 => {
      toFun := fun r => ⟨⟨0, by omega⟩, ⟨(2 * r.val) % 6, Nat.mod_lt _ (by omega)⟩⟩
      map_mul := fun a b => by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        change (⟨⟨0, _⟩, ⟨(2 * ((a + b) % 3)) % 6, _⟩⟩ : P3) =
               ⟨⟨(0 + pow3mod7 ⟨(2 * a) % 6, _⟩ * 0) % 7, _⟩, ⟨((2 * a) % 6 + (2 * b) % 6) % 6, _⟩⟩
        congr 1
        · apply Fin.ext; dsimp only; omega
    }
  | k + 1 => wMap (pEmb k)

theorem pEmb_inj : ∀ (k : Nat) (a b : FType k),
    (pEmb k).toFun a = (pEmb k).toFun b → a = b
  | 0 => fun ⟨a, ha⟩ ⟨b, hb⟩ h => by
    have hb_eq : (2 * a) % 6 = (2 * b) % 6 := congrArg (fun x : P3 => x.b.val) h
    exact Fin.ext (by dsimp; omega)
  | k + 1 => fun ⟨a0, a1, a2, pa⟩ ⟨b0, b1, b2, pb⟩ h => by
    have h0 := pEmb_inj k a0 b0 (congrArg Wreath.c0 h)
    have h1 := pEmb_inj k a1 b1 (congrArg Wreath.c1 h)
    have h2 := pEmb_inj k a2 b2 (congrArg Wreath.c2 h)
    have hp : pa = pb := congrArg Wreath.p h
    subst h0; subst h1; subst h2; subst hp; rfl

theorem pEmb_gen : ∀ (k : Nat) (i : Fin (k + 1)),
    (pEmb k).toFun (fGen k i) = pGen k ⟨i.val, by omega⟩
  | 0 => fun ⟨v, hv⟩ => by
    match v with
    | 0 => rfl
  | k + 1 => fun ⟨v, hv⟩ => by
    match v with
    | 0 =>
      change (wMap (pEmb k)).toFun (wGen (by omega) (fGen k) ⟨0, by omega⟩) =
             wGen (by omega) (pGen k) ⟨0, by omega⟩
      rw [wGen_0, wGen_0]; simp [wMap, (pEmb k).map_one]
    | 1 =>
      change (wMap (pEmb k)).toFun (wGen (by omega) (fGen k) ⟨1, by omega⟩) =
             wGen (by omega) (pGen k) ⟨1, by omega⟩
      rw [wGen_1, wGen_1]; dsimp only [wMap]
      rw [(pEmb k).map_one, (pEmb k).map_inv, pEmb_gen k ⟨0, by omega⟩]
    | 2 =>
      have hk2 : 2 ≤ k + 1 := by omega
      have hfin1 : (⟨2, hv⟩ : Fin (k + 2)) = ⟨2, by omega⟩ := rfl
      rw [hfin1]
      change (wMap (pEmb k)).toFun (wGen (by omega) (fGen k) ⟨2, by omega⟩) =
             wGen (by omega) (pGen k) ⟨2, by omega⟩
      rw [wGen_2 (by omega) (fGen k) hk2, wGen_2 (by omega) (pGen k) (by omega)]
      dsimp only [wMap]; simp only [(pEmb k).map_mul]
      rw [pEmb_gen k ⟨0, by omega⟩, pEmb_gen k ⟨1, by omega⟩]
    | j + 3 =>
      have hj : j + 2 < k + 1 := by omega
      have hfin1 : (⟨j + 3, hv⟩ : Fin (k + 2)) = ⟨j + 3, by omega⟩ := rfl
      rw [hfin1]
      change (wMap (pEmb k)).toFun (wGen (by omega) (fGen k) ⟨j + 3, by omega⟩) =
             wGen (by omega) (pGen k) ⟨j + 3, by omega⟩
      rw [wGen_ge3 (by omega) (fGen k) hj, wGen_ge3 (by omega) (pGen k) (by omega)]
      have he := pEmb_gen k ⟨j + 2, hj⟩
      simp [wMap, he]

-- ----------------------------------------------------------------------------
-- Coordinate Lemmas for K = <s3, ..., s_{k+3}> and D = <s4, ..., s_{k+3}> in PType (k+1)
-- ----------------------------------------------------------------------------

/-- Every x in <s4, ..., s_{m+1}> of W(N) is diagonal with c0 in <a3, ..., a_m>. -/
theorem wGen_diag_tail {N : Type} [Grp N] {m : Nat} (hm : 1 ≤ m) (alpha : Fin m → N)
    {I : Int → Prop} (hI : ∀ t, I t → 3 ≤ t) {g : Wreath N}
    (hg : (polySubgroup (wGen hm alpha) I).mem g) :
    g = wDiag.toFun g.c0 ∧ (polySubgroup alpha (fun t => I (t + 1))).mem g.c0 := by
  let P : Subgroup (Wreath N) := {
    mem := fun x => x = wDiag.toFun x.c0 ∧ (polySubgroup alpha (fun t => I (t + 1))).mem x.c0
    one_mem := ⟨rfl, GenMem.one⟩
    mul_mem := by
      rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
      rw [hx, hy, ← wDiag.map_mul]
      exact ⟨rfl, GenMem.mul hx0 hy0⟩
    inv_mem := by
      rintro x ⟨hx, hx0⟩
      rw [hx, ← wDiag.map_inv]
      exact ⟨rfl, GenMem.inv hx0⟩
  }
  apply generated_le (H := P) _ hg
  rintro x ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
  have hi4 : 4 ≤ i := by have := hI _ hiI; omega
  rw [wGen_tau_ge4 hm alpha hi4 hij hjm]
  refine ⟨rfl, ?_⟩
  refine GenMem.base ⟨i - 1, j - 1, by omega, by omega, by omega, ?_, ?_, rfl⟩
  · dsimp only; have h1 : ((i - 1 - 1 : Nat) : Int) + 1 = ((i - 1 : Nat) : Int) := by omega
    rw [h1]; exact hiI
  · dsimp only; have h1 : ((j - 1 : Nat) : Int) + 1 = (j : Int) := by omega
    rw [h1]; exact hjI

/-- Conversely, wDiag lifts any element of <a3, ..., a_m> into <s4, ..., s_{m+1}>! -/
theorem wGen_diag_lift {N : Type} [Grp N] {m : Nat} (hm : 1 ≤ m) (alpha : Fin m → N)
    {I : Int → Prop} (hI : ∀ t, I t → 2 ≤ t) {y : N}
    (hy : (polySubgroup alpha I).mem y) :
    (polySubgroup (wGen hm alpha) (fun t => I (t - 1))).mem (wDiag.toFun y) := by
  apply wDiag.map_genMem (S := fun x => ∃ i j : Nat, 1 ≤ i ∧ i ≤ j ∧ j ≤ m ∧
      I ((i - 1 : Nat) : Int) ∧ I (j : Int) ∧ x = tau alpha i j) _ hy
  rintro x ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
  have hi3 : 3 ≤ i := by have := hI _ hiI; omega
  have htau := wGen_tau_ge4 hm alpha (i := i + 1) (j := j + 1) (by omega) (by omega) (by omega)
  have h1 : i + 1 - 1 = i := by omega
  have h2 : j + 1 - 1 = j := by omega
  rw [h1, h2] at htau
  rw [← htau]
  refine GenMem.base ⟨i + 1, j + 1, by omega, by omega, by omega, ?_, ?_, rfl⟩
  · dsimp only; have h3 : ((i + 1 - 1 : Nat) : Int) - 1 = ((i - 1 : Nat) : Int) := by omega
    rw [h3]; exact hiI
  · dsimp only; have h3 : ((j + 1 : Nat) : Int) - 1 = (j : Int) := by omega
    rw [h3]; exact hjI

/-- Every x in K = <s3, ..., s_{m+1}> of W(N) has p = .e and c2 in polySubgroup alpha (x = 0 ∨ 2 <= x)! -/
theorem wGen_K_c2_mem {N : Type} [Grp N] {m : Nat} (hm : 1 ≤ m) (alpha : Fin m → N)
    {I : Int → Prop} (hI : ∀ t, I t → 2 ≤ t) {g : Wreath N}
    (hg : (polySubgroup (wGen hm alpha) I).mem g) :
    g.p = .e ∧ (polySubgroup alpha (fun x => x = 0 ∨ 2 ≤ x)).mem g.c2 := by
  let P : Subgroup (Wreath N) := {
    mem := fun x => x.p = .e ∧ (polySubgroup alpha (fun t => t = 0 ∨ 2 ≤ t)).mem x.c2
    one_mem := ⟨rfl, GenMem.one⟩
    mul_mem := by
      rintro ⟨x0, x1, x2, px⟩ ⟨y0, y1, y2, py⟩ ⟨hpx, hx2⟩ ⟨hpy, hy2⟩
      dsimp only at hpx hx2 hpy hy2; subst hpx; subst hpy
      exact ⟨rfl, GenMem.mul hx2 hy2⟩
    inv_mem := by
      rintro ⟨x0, x1, x2, px⟩ ⟨hpx, hx2⟩
      dsimp only at hpx hx2; subst hpx
      exact ⟨rfl, GenMem.inv hx2⟩
  }
  apply generated_le (H := P) _ hg
  rintro x ⟨i, j, hi1, hij, hjm, hiI, hjI, rfl⟩
  have hi3 : 3 ≤ i := by have := hI _ hiI; omega
  by_cases hi3' : i = 3
  · subst hi3'
    by_cases hj3 : j = 3
    · subst hj3
      rw [tau_self (wGen hm alpha) (by omega) hjm, wGen_2 hm alpha (by omega)]
      refine ⟨rfl, ?_⟩
      dsimp only
      have : Grp.mul (alpha ⟨0, by omega⟩) (alpha ⟨1, by omega⟩) = tau alpha 1 2 := by
        rw [tau_step alpha (Nat.le_refl 1) (Nat.le_refl 1) (by omega),
            tau_self alpha (Nat.le_refl 1) hm]
      rw [this]
      exact GenMem.base ⟨1, 2, Nat.le_refl 1, by omega, by omega, Or.inl rfl, Or.inr (by omega), rfl⟩
    · rw [wGen_tau_3_j hm alpha (by omega) hjm]
      refine ⟨rfl, ?_⟩
      dsimp only
      have : Grp.mul (alpha ⟨0, by omega⟩) (tau alpha 2 (j - 1)) = tau alpha 1 (j - 1) := by
        rw [tau_split alpha (Nat.le_refl 1) (Nat.le_refl 1) (by omega) (by omega),
            tau_self alpha (Nat.le_refl 1) hm]
      rw [this]
      exact GenMem.base ⟨1, j - 1, Nat.le_refl 1, by omega, by omega, Or.inl rfl, Or.inr (by omega), rfl⟩
  · rw [wGen_tau_ge4 hm alpha (by omega) hij hjm]
    refine ⟨rfl, ?_⟩
    exact GenMem.base ⟨i - 1, j - 1, by omega, by omega, by omega, Or.inr (by omega), Or.inr (by omega), rfl⟩

/-- Lifting elements of a prefix polySubgroup genN A (A <= m) back across an injective hom f : M -> N. -/
theorem prefix_lift_of_inj_hom {M N : Type} [Grp M] [Grp N] (f : Hom M N)
    {m n : Nat} (hmn : m ≤ n) (genM : Fin m → M) (genN : Fin n → N)
    (hgen : ∀ i : Fin m, f.toFun (genM i) = genN ⟨i.val, by omega⟩)
    {A : Int → Prop} (hA : ∀ k, A k → k ≤ (m : Int)) {g : N}
    (hg : (polySubgroup genN A).mem g) :
    ∃ x : M, (polySubgroup genM A).mem x ∧ f.toFun x = g := by
  induction hg with
  | base hs =>
    rcases hs with ⟨i, j, hi1, hij, hjn, hiA, hjA, rfl⟩
    have hjm : j ≤ m := by have := hA _ hjA; omega
    exact ⟨tau genM i j, GenMem.base ⟨i, j, hi1, hij, hjm, hiA, hjA, rfl⟩,
           f.map_tau genM genN hmn hgen hi1 hij hjm⟩
  | one => exact ⟨Grp.one, GenMem.one, f.map_one⟩
  | @mul x y _ _ ih1 ih2 =>
    rcases ih1 with ⟨a, ha, rfl⟩; rcases ih2 with ⟨b, hb, rfl⟩
    exact ⟨Grp.mul a b, GenMem.mul ha hb, f.map_mul a b⟩
  | @inv x _ ih =>
    rcases ih with ⟨a, ha, rfl⟩
    exact ⟨Grp.inv a, GenMem.inv ha, f.map_inv a⟩

/-- Full Intersection Condition (2.5) for the Chiral Flat Tower PType k for ALL k >= 0! -/
theorem pGen_inter25 : ∀ k : Nat, Inter25 (pGen k)
  | 0 => p3_inter25
  | k + 1 => by
    have ih := pGen_inter25 k
    -- Step 1: Facet <s1, ..., s_{k+2}> satisfies Inter25 via pEmb (k+1) and fGen_inter25 (k+1)!
    have hFacet : ∀ (I J : Int → Prop) (g : PType (k + 1)),
        (∀ t, I t → t < ((k + 2 + 1 : Nat) : Int)) →
        (∀ t, J t → t < ((k + 2 + 1 : Nat) : Int)) →
        (polySubgroup (pGen (k + 1)) I).mem g →
        (polySubgroup (pGen (k + 1)) J).mem g →
        (polySubgroup (pGen (k + 1)) (fun t => I t ∧ J t)).mem g := by
      intro I J g hI hJ hgI hgJ
      exact inter25_prefix_of_inj_hom (pEmb (k + 1)) (pEmb_inj (k + 1)) (by omega)
        (fGen (k + 1)) (pGen (k + 1)) (pEmb_gen (k + 1)) (fGen_inter25 (k + 1)) I J g
        (fun t ht => by have := hI t ht; omega) (fun t ht => by have := hJ t ht; omega) hgI hgJ
    -- Step 2: K = <s3, ..., s_{k+3}> satisfies Inter25!
    have hK_inter : ∀ (I J : Int → Prop) (g : PType (k + 1)),
        (∀ t, I t → 2 ≤ t) →
        (∀ t, J t → 2 ≤ t) →
        (polySubgroup (pGen (k + 1)) I).mem g →
        (polySubgroup (pGen (k + 1)) J).mem g →
        (polySubgroup (pGen (k + 1)) (fun t => I t ∧ J t)).mem g := by
      cases k with
      | zero =>
        -- K = <s3> has only 1 generator (indices 2 and 3)!
        intro I J g hI hJ hgI hgJ
        have htriv : ∀ (A : Int → Prop) (x : PType 1), (∀ t, A t → 2 ≤ t) → (¬ A 2 ∨ ¬ A 3) →
            (polySubgroup (pGen 1) A).mem x → x = Grp.one := by
          intro A x hA hnot hx
          induction hx with
          | base hs =>
            rcases hs with ⟨i, j, hi1, hij, hj3, hiA, hjA, rfl⟩
            have hi3 : i = 3 := by have := hA _ hiA; omega
            have hj3' : j = 3 := by omega
            subst hi3; subst hj3'
            rcases hnot with h2 | h3
            · exact absurd hiA h2
            · exact absurd hjA h3
          | one => rfl
          | @mul u v _ _ ih1 ih2 => rw [ih1, ih2, Grp.one_mul]
          | @inv u _ ih => rw [ih, inv_one]
        by_cases hI2 : I 2 <;> by_cases hJ2 : J 2 <;> by_cases hI3 : I 3 <;> by_cases hJ3 : J 3
        · apply generated_le (H := polySubgroup (pGen 1) (fun t => I t ∧ J t)) _ hgI
          rintro x ⟨i, j, hi1, hij, hj3, hiI, hjI, rfl⟩
          have hi3 : i = 3 := by have := hI _ hiI; omega
          have hj3' : j = 3 := by omega
          subst hi3; subst hj3'
          exact GenMem.base ⟨3, 3, by omega, Nat.le_refl 3, Nat.le_refl 3, ⟨hI2, hJ2⟩, ⟨hI3, hJ3⟩, rfl⟩
        · rw [htriv J g hJ (Or.inr hJ3) hgJ]; exact GenMem.one
        · rw [htriv I g hI (Or.inr hI3) hgI]; exact GenMem.one
        · rw [htriv I g hI (Or.inr hI3) hgI]; exact GenMem.one
        · rw [htriv J g hJ (Or.inl hJ2) hgJ]; exact GenMem.one
        · rw [htriv J g hJ (Or.inl hJ2) hgJ]; exact GenMem.one
        · rw [htriv I g hI (Or.inr hI3) hgI]; exact GenMem.one
        · rw [htriv I g hI (Or.inr hI3) hgI]; exact GenMem.one
        · rw [htriv I g hI (Or.inl hI2) hgI]; exact GenMem.one
        · rw [htriv I g hI (Or.inl hI2) hgI]; exact GenMem.one
        · rw [htriv I g hI (Or.inl hI2) hgI]; exact GenMem.one
        · rw [htriv I g hI (Or.inl hI2) hgI]; exact GenMem.one
        · rw [htriv I g hI (Or.inl hI2) hgI]; exact GenMem.one
        · rw [htriv I g hI (Or.inl hI2) hgI]; exact GenMem.one
        · rw [htriv I g hI (Or.inl hI2) hgI]; exact GenMem.one
        · rw [htriv I g hI (Or.inl hI2) hgI]; exact GenMem.one
      | succ k' =>
        -- K = <s3, ..., s_{k'+4}> has k' + 2 >= 2 generators: apply schulte_weiss_prop7!
        let kGen : Fin (k' + 2) → PType (k' + 2) := shiftGen (shiftGen (pGen (k' + 2)))
        have hkGen_shift : ∀ (A : Int → Prop) (x : PType (k' + 2)),
            (polySubgroup kGen A).mem x ↔ (polySubgroup (pGen (k' + 2)) (fun t => 2 ≤ t ∧ A (t - 2))).mem x := by
          intro A x
          dsimp only [kGen]
          rw [polySubgroup_shiftGen_iff, polySubgroup_shiftGen_iff]
          constructor
          · exact polySubgroup_mono (pGen (k' + 2)) (fun t ht => ⟨by omega, by have h1 : t - 1 - 1 = t - 2 := (by omega); rw [← h1]; exact ht.2.2⟩)
          · exact polySubgroup_mono (pGen (k' + 2)) (fun t ht => ⟨by omega, by omega, by have h1 : t - 1 - 1 = t - 2 := (by omega); rw [h1]; exact ht.2⟩)
        have hK_rel : Rel24 kGen := by
          intro i j hi1 hij hjm
          dsimp only [kGen]
          rw [tau_shiftGen _ hi1 (Nat.le_of_lt hij) hjm, tau_shiftGen _ (by omega) (by omega) (by omega)]
          exact pGen_rel_2_4 (k' + 2) (i + 2) (j + 2) (by omega) (by omega) (by omega)
        have hK_inter_all : Inter25 kGen := by
          apply schulte_weiss_prop7 kGen hK_rel (by omega)
          · exact (pGen_orders_ge_3 (k' + 2) ⟨2, by omega⟩).1
          · exact (pGen_orders_ge_3 (k' + 2) ⟨k' + 3, by omega⟩).1
          · -- Facet of K: sub-tuple of hFacet!
            intro A B x hA hB hxA hxB
            rw [hkGen_shift] at hxA hxB ⊢
            exact polySubgroup_mono (pGen (k' + 2)) (fun t ht => ⟨ht.1.1, ht.1.2, ht.2.2⟩)
              (hFacet _ _ x (fun t ht => by have := hA _ ht.2; omega) (fun t ht => by have := hB _ ht.2; omega) hxA hxB)
          · -- Vertex-figure of K: diagonal tail <s4, ..., s_{k'+4}>!
            intro A B x hA hB hxA hxB
            rw [hkGen_shift] at hxA hxB ⊢
            have ⟨hxD, hxA0⟩ := wGen_diag_tail (by omega) (pGen (k' + 1)) (fun t ht => by have := hA _ ht.2; omega) hxA
            have ⟨_, hxB0⟩ := wGen_diag_tail (by omega) (pGen (k' + 1)) (fun t ht => by have := hB _ ht.2; omega) hxB
            have hcap0 := (ih _ _ x.c0).mp ⟨hxA0, hxB0⟩
            have hlift := wGen_diag_lift (by omega) (pGen (k' + 1))
              (fun t ht => by have := hA _ ht.1.2; omega) hcap0
            rw [hxD]
            exact polySubgroup_mono (pGen (k' + 2)) (fun t ht => by
              have h1 : t - 1 + 1 = t := (by omega)
              rw [h1] at ht; exact ⟨ht.1.1, ht.1.2, ht.2.2⟩) hlift
          · -- Left cross-intersection of K: <s3..s_{j+2}> ∩ <s4..s_{k'+4}>
            intro j hj x hxL hxR
            rw [hkGen_shift] at hxL hxR ⊢
            have ⟨hxD, hxR0⟩ := wGen_diag_tail (by omega) (pGen (k' + 1)) (fun t ht => by omega) hxR
            have hxL0 := (wGen_G0_c0_mem (by omega) (pGen (k' + 1)) (fun t ht => by omega) hxL).2
            have hcap0 := (ih _ _ x.c0).mp ⟨hxL0, hxR0⟩
            have hlift := wGen_diag_lift (by omega) (pGen (k' + 1)) (fun t ht => by omega) hcap0
            rw [hxD]
            exact polySubgroup_mono (pGen (k' + 2)) (fun t ht => by omega) hlift
          · -- Right cross-intersection of K: <s3..s_{k'+3}> ∩ <s_{j+3}..s_{k'+4}>
            intro j hj1 hjm x hxL hxR
            rw [hkGen_shift] at hxL hxR ⊢
            have ⟨hxD, hxR0⟩ := wGen_diag_tail (by omega) (pGen (k' + 1)) (fun t ht => by omega) hxR
            have hxL0 := (wGen_G0_c0_mem (by omega) (pGen (k' + 1)) (fun t ht => by omega) hxL).2
            have hcap0 := (ih _ _ x.c0).mp ⟨hxL0, hxR0⟩
            have hlift := wGen_diag_lift (by omega) (pGen (k' + 1)) (fun t ht => by omega) hcap0
            rw [hxD]
            exact polySubgroup_mono (pGen (k' + 2)) (fun t ht => by omega) hlift
        intro I J g hI hJ hgI hgJ
        have hgI' : (polySubgroup kGen (fun t => I (t + 2))).mem g := by
          rw [hkGen_shift]
          exact polySubgroup_mono (pGen (k' + 2)) (fun t ht => ⟨hI t ht, by have h1 : t - 2 + 2 = t := (by omega); rw [h1]; exact ht⟩) hgI
        have hgJ' : (polySubgroup kGen (fun t => J (t + 2))).mem g := by
          rw [hkGen_shift]
          exact polySubgroup_mono (pGen (k' + 2)) (fun t ht => ⟨hJ t ht, by have h1 : t - 2 + 2 = t := (by omega); rw [h1]; exact ht⟩) hgJ
        have hcap := (hK_inter_all _ _ g).mp ⟨hgI', hgJ'⟩
        rw [hkGen_shift] at hcap
        exact polySubgroup_mono (pGen (k' + 2)) (fun t ht => by have h1 : t - 2 + 2 = t := (by omega); rw [h1] at ht; exact ht.2) hcap
    -- Step 3: Vertex-figure G_0 = <s2, ..., s_{k+3}> satisfies Inter25 via schulte_weiss_prop7!
    have hVFig : ∀ (I J : Int → Prop) (g : PType (k + 1)),
        (∀ t, I t → 0 < t) →
        (∀ t, J t → 0 < t) →
        (polySubgroup (pGen (k + 1)) I).mem g →
        (polySubgroup (pGen (k + 1)) J).mem g →
        (polySubgroup (pGen (k + 1)) (fun t => I t ∧ J t)).mem g := by
      have hG0_rel : Rel24 (shiftGen (pGen (k + 1))) := by
        intro i j hi1 hij hjm
        rw [tau_shiftGen (pGen (k + 1)) hi1 (Nat.le_of_lt hij) hjm]
        exact pGen_rel_2_4 (k + 1) (i + 1) (j + 1) (by omega) (by omega) (by omega)
      have hG0_left : ∀ j : Nat, j < k + 2 → ∀ g : PType (k + 1),
          (polySubgroup (shiftGen (pGen (k + 1))) (fun x => 0 ≤ x ∧ x ≤ (j : Int))).mem g →
          (polySubgroup (shiftGen (pGen (k + 1))) (fun x => 1 ≤ x ∧ x ≤ ((k + 2 : Nat) : Int))).mem g →
          (polySubgroup (shiftGen (pGen (k + 1))) (fun x => 1 ≤ x ∧ x ≤ (j : Int))).mem g := by
        intro j hj g hgL hgR
        rw [polySubgroup_shiftGen_iff] at hgL hgR ⊢
        -- g.c0 in <a1..a_j> ∩ <a2..a_{k+2}> = <a2..a_j> (by IH pGen_inter25 k)
        have hc0_L := (wGen_G0_c0_mem (by omega) (pGen k) (fun t ht => ht.1) hgL).2
        have hc0_R := (wGen_G0_c0_mem (by omega) (pGen k) (fun t ht => ht.1) hgR).2
        have hc0_cap := (ih _ _ g.c0).mp ⟨hc0_L, hc0_R⟩
        -- Since j <= k + 1, <a2..a_j> lifts to FType k via pEmb k!
        rcases prefix_lift_of_inj_hom (pEmb k) (by omega) (fGen k) (pGen k) (pEmb_gen k)
          (fun t ht => by omega) hc0_cap with ⟨yF, hyF, hyF_eq⟩
        -- Lift yF in FType k to hF in FType (k+1) via fType_K_lift k!
        rcases fType_K_lift k (fun t ht => by omega) hyF with ⟨hF, hhF, hhFc0⟩
        let h : PType (k + 1) := (pEmb (k + 1)).toFun hF
        have hhF' : (polySubgroup (fGen (k + 1)) (fun x => 1 ≤ x ∧ 1 ≤ x - 1 ∧ x - 1 ≤ (j : Int))).mem hF :=
          polySubgroup_mono (fGen (k + 1)) (fun t ht => by omega) hhF
        have hh_target : (polySubgroup (pGen (k + 1)) (fun x => 1 ≤ x ∧ 1 ≤ x - 1 ∧ x - 1 ≤ (j : Int))).mem h := by
          apply (pEmb (k + 1)).map_genMem (S := fun x => ∃ i r : Nat, 1 ≤ i ∧ i ≤ r ∧ r ≤ k + 2 ∧
              (1 ≤ ((i - 1 : Nat) : Int) ∧ 1 ≤ ((i - 1 : Nat) : Int) - 1 ∧ ((i - 1 : Nat) : Int) - 1 ≤ (j : Int)) ∧
              (1 ≤ (r : Int) ∧ 1 ≤ (r : Int) - 1 ∧ (r : Int) - 1 ≤ (j : Int)) ∧
              x = tau (fGen (k + 1)) i r) _ hhF'
          rintro x ⟨i, r, hi1, hir, hrm, hiI, hrI, rfl⟩
          rw [(pEmb (k + 1)).map_tau (fGen (k + 1)) (pGen (k + 1)) (by omega) (pEmb_gen (k + 1)) hi1 hir hrm]
          exact GenMem.base ⟨i, r, hi1, hir, by omega, hiI, hrI, rfl⟩
        have hh_c0 : h.c0 = g.c0 := by
          change (pEmb k).toFun hF.c0 = g.c0; rw [hhFc0, hyF_eq]
        -- Now u = g * h^-1 lies in BOTH <s2..s_{j+1}> <= pEmb(FType (k+1)) AND K = <s3..s_{k+3}>!
        let u := Grp.mul g (Grp.inv h)
        have hu_L : (polySubgroup (pGen (k + 1)) (fun x => 1 ≤ x ∧ 0 ≤ x - 1 ∧ x - 1 ≤ (j : Int))).mem u :=
          (polySubgroup (pGen (k + 1)) _).mul_mem hgL
            ((polySubgroup (pGen (k + 1)) _).inv_mem (polySubgroup_mono (pGen (k + 1)) (fun t ht => by omega) hh_target))
        have hu_R : (polySubgroup (pGen (k + 1)) (fun x => 1 ≤ x ∧ 1 ≤ x - 1 ∧ x - 1 ≤ ((k + 2 : Nat) : Int))).mem u :=
          (polySubgroup (pGen (k + 1)) _).mul_mem hgR
            ((polySubgroup (pGen (k + 1)) _).inv_mem (polySubgroup_mono (pGen (k + 1)) (fun t ht => by omega) hh_target))
        -- Lift u back to uF in fullSubgroup (fGen (k+1)) via pEmb (k+1)!
        rcases prefix_lift_of_inj_hom (pEmb (k + 1)) (by omega) (fGen (k + 1)) (pGen (k + 1)) (pEmb_gen (k + 1))
          (fun t ht => by omega) hu_L with ⟨uF, huF, huF_eq⟩
        have huF_full : (fullSubgroup (fGen (k + 1))).mem uF :=
          polySubgroup_mono (fGen (k + 1)) (fun _ _ => trivial) huF
        -- From hu_R, u.p = .e and u.c2 in polySubgroup (pGen k) (x = 0 ∨ 2 <= x)!
        have ⟨hup, huc2_H⟩ := wGen_K_c2_mem (by omega) (pGen k) (fun t ht => by omega) hu_R
        have hgp := (wGen_K_c2_mem (by omega) (pGen k) (fun t ht => by omega) hgR).1
        have hhp := (wGen_K_c2_mem (by omega) (pGen k) (fun t ht => by omega) hh_target).1
        have huc0 : u.c0 = Grp.one := by
          dsimp only [u]
          rcases g with ⟨g0, g1, g2, pg⟩; rcases h with ⟨h0, h1, h2, ph⟩
          dsimp only at hgp hhp hh_c0; subst hgp; subst hhp; subst h0
          change Grp.mul g0 (Grp.inv g0) = Grp.one; exact Grp.mul_inv_cancel g0
        -- Deduce uF.p = .e and uF.c0 = 1!
        have huFp : uF.p = .e := by
          have : uF.p = u.p := congrArg Wreath.p huF_eq
          rw [this, hup]
        have huFc0 : uF.c0 = Grp.one := by
          apply pEmb_inj k
          rw [(pEmb k).map_one]
          have : (pEmb k).toFun uF.c0 = u.c0 := congrArg Wreath.c0 huF_eq
          rw [this, huc0]
        -- By fType_prod_invariant k uF, since uF.c0 = 1, we get uF.c2 in fA k!
        have huFc2_A : (fA k).mem uF.c2 := by
          rcases fType_prod_invariant k huF_full with ⟨hf, a0, a1, a2, hhf, ha0, ha1, ha2, e0, _, e2, _⟩
          rw [huFc0] at e0
          have ha0_eq : a0 = Grp.inv hf := by
            apply mul_right_cancel (a := hf); rw [← e0, Grp.inv_mul_cancel]
          have hhf_one : hf = Grp.one := by
            have hinv_one := fA_inter_fH k (Grp.inv hf) (ha0_eq ▸ ha0) ((fH k).inv_mem hhf)
            rw [← inv_inv hf, hinv_one, inv_one]
          rw [hhf_one, Grp.mul_one] at e2
          rw [e2]; exact ha2
        -- Also u.c2 = (pEmb k).toFun uF.c2 lies in polySubgroup (pGen k) (0 <= x <= k + 1) (since uF in fullSubgroup (fGen (k+1)))!
        have huc2_F : (polySubgroup (pGen k) (fun t => 0 ≤ t ∧ t ≤ ((k + 1 : Nat) : Int))).mem u.c2 := by
          have huFc2_full : (fullSubgroup (fGen k)).mem uF.c2 := by
            -- Since uF.c2 in fA k, prove fA k <= fullSubgroup (fGen k)? Even simpler: uF.c2 is in <fGen k> because uF in FType (k+1)!
            -- Actually fType_prod_invariant gave uF.c2 = a2 in fA k; we can just use uF in polySubgroup (fGen (k+1)) (0 <= t <= k + 2) => c2 in fullSubgroup (fGen k)!
            -- Even simpler: (pEmb k).toFun uF.c2 = u.c2! Wait: does every element of fA k lie in fullSubgroup (fGen k)?
            -- YES! Prove fA_le_full below (5 lines)! For now, use wGen_K_c2_mem? No, uF_full gives uF.c2 in fullSubgroup (fGen k)!
            have hc2_in : ∀ (x : FType (k + 1)), (fullSubgroup (fGen (k + 1))).mem x →
                (fullSubgroup (fGen k)).mem x.c0 ∧ (fullSubgroup (fGen k)).mem x.c1 ∧ (fullSubgroup (fGen k)).mem x.c2 := by
              intro x hx
              let Q : Subgroup (FType (k + 1)) := {
                mem := fun z => (fullSubgroup (fGen k)).mem z.c0 ∧ (fullSubgroup (fGen k)).mem z.c1 ∧ (fullSubgroup (fGen k)).mem z.c2
                one_mem := ⟨GenMem.one, GenMem.one, GenMem.one⟩
                mul_mem := by
                  rintro ⟨x0, x1, x2, px⟩ ⟨y0, y1, y2, py⟩ ⟨hx0, hx1, hx2⟩ ⟨hy0, hy1, hy2⟩
                  cases px <;> exact ⟨GenMem.mul hx0 (by assumption), GenMem.mul hx1 (by assumption), GenMem.mul hx2 (by assumption)⟩
                inv_mem := by
                  rintro ⟨x0, x1, x2, px⟩ ⟨hx0, hx1, hx2⟩
                  cases px <;> exact ⟨GenMem.inv (by assumption), GenMem.inv (by assumption), GenMem.inv (by assumption)⟩
              }
              apply generated_le (H := Q) _ hx
              rintro y ⟨i, r, hi1, hir, hrm, _, _, rfl⟩
              induction r with
              | zero => omega
              | succ t iht =>
                have hgenQ : ∀ idx : Fin (k + 2), Q.mem (fGen (k + 1) idx) := by
                  intro ⟨v, hv⟩
                  match v with
                  | 0 => exact ⟨GenMem.one, GenMem.one, GenMem.one⟩
                  | 1 =>
                    exact ⟨gen_mem_full (fGen k) ⟨0, by omega⟩, GenMem.one, GenMem.inv (gen_mem_full (fGen k) ⟨0, by omega⟩)⟩
                  | 2 =>
                    have hfin : (⟨2, hv⟩ : Fin (k + 2)) = ⟨2, by omega⟩ := rfl
                    rw [hfin]; change Q.mem (wGen (by omega) (fGen k) ⟨2, by omega⟩)
                    rw [wGen_2 (by omega) (fGen k) (by omega)]
                    have h0 := gen_mem_full (fGen k) ⟨0, by omega⟩
                    have h1 := gen_mem_full (fGen k) ⟨1, by omega⟩
                    exact ⟨h1, GenMem.mul (GenMem.mul h0 h0) h1, GenMem.mul h0 h1⟩
                  | q + 3 =>
                    have hq : q + 2 < k + 1 := by omega
                    have hfin : (⟨q + 3, hv⟩ : Fin (k + 2)) = ⟨q + 3, by omega⟩ := rfl
                    rw [hfin]; change Q.mem (wGen (by omega) (fGen k) ⟨q + 3, by omega⟩)
                    rw [wGen_ge3 (by omega) (fGen k) hq]
                    have hq' := gen_mem_full (fGen k) ⟨q + 2, hq⟩
                    exact ⟨hq', hq', hq'⟩
                by_cases hit : i = t + 1
                · subst hit; rw [tau_self (fGen (k + 1)) (by omega) hrm]; exact hgenQ ⟨t, by omega⟩
                · rw [tau_step (fGen (k + 1)) (by omega) (by omega) hrm]
                  exact Q.mul_mem (iht (by omega) (by omega)) (hgenQ ⟨t, by omega⟩)
            exact (hc2_in uF huF_full).2.2
          have hu_c2_eq : (pEmb k).toFun uF.c2 = u.c2 := congrArg Wreath.c2 huF_eq
          rw [← hu_c2_eq]
          apply (pEmb k).map_genMem (S := fun x => ∃ i r : Nat, 1 ≤ i ∧ i ≤ r ∧ r ≤ k + 1 ∧ True ∧ True ∧ x = tau (fGen k) i r) _ huFc2_full
          rintro x ⟨i, r, hi1, hir, hrm, _, _, rfl⟩
          rw [(pEmb k).map_tau (fGen k) (pGen k) (by omega) (pEmb_gen k) hi1 hir hrm]
          exact GenMem.base ⟨i, r, hi1, hir, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
        -- Intersect huc2_F and huc2_H in PType k via IH!
        have huc2_cap := (ih _ _ u.c2).mp ⟨huc2_F, huc2_H⟩
        -- Lift back to fH k via pEmb k!
        rcases prefix_lift_of_inj_hom (pEmb k) (by omega) (fGen k) (pGen k) (pEmb_gen k)
          (fun t ht => ht.1.2) huc2_cap with ⟨zF, hzF, hzF_eq⟩
        have hzF_eq_uFc2 : zF = uF.c2 := by
          apply pEmb_inj k
          have hu_c2_eq : (pEmb k).toFun uF.c2 = u.c2 := congrArg Wreath.c2 huF_eq
          rw [hzF_eq, hu_c2_eq]
        have huFc2_H : (fH k).mem uF.c2 := by
          rw [← hzF_eq_uFc2]
          exact polySubgroup_mono (fGen k) (fun _ ht => ht.2) hzF
        have huFc2_one : uF.c2 = Grp.one := fA_inter_fH k uF.c2 huFc2_A huFc2_H
        have huF_one : uF = Grp.one := fType_c0_c2_one_eq_one k huF_full huFc0 huFc2_one huFp
        have hu_one : u = Grp.one := by rw [← huF_eq, huF_one, (pEmb (k + 1)).map_one]
        have hgh : g = h := by
          apply mul_right_cancel (a := Grp.inv h)
          change u = Grp.mul h (Grp.inv h)
          rw [hu_one, Grp.mul_inv_cancel]
        rw [hgh]; exact hh_target
      have hG0_inter : Inter25 (shiftGen (pGen (k + 1))) := by
        apply schulte_weiss_prop7 (shiftGen (pGen (k + 1))) hG0_rel (by omega)
        · exact (pGen_orders_ge_3 (k + 1) ⟨1, by omega⟩).1
        · exact (pGen_orders_ge_3 (k + 1) ⟨k + 2, by omega⟩).1
        · intro A B g hA hB hgA hgB
          rw [polySubgroup_shiftGen_iff] at hgA hgB ⊢
          exact polySubgroup_mono (pGen (k + 1)) (fun t ht => ⟨ht.1.1, ht.1.2, ht.2.2⟩)
            (hFacet _ _ g (fun t ht => by have := hA _ ht.2; omega) (fun t ht => by have := hB _ ht.2; omega) hgA hgB)
        · intro A B g hA hB hgA hgB
          rw [polySubgroup_shiftGen_iff] at hgA hgB ⊢
          exact polySubgroup_mono (pGen (k + 1)) (fun t ht => ⟨ht.1.1, ht.1.2, ht.2.2⟩)
            (hK_inter _ _ g (fun t ht => by have := hA _ ht.2; omega) (fun t ht => by have := hB _ ht.2; omega) hgA hgB)
        · exact hG0_left
        · intro j hj1 hjm g hgL hgR
          have hg_K : (polySubgroup (shiftGen (pGen (k + 1))) (fun x => 1 ≤ x ∧ x ≤ ((k + 2 : Nat) : Int))).mem g :=
            polySubgroup_mono (shiftGen (pGen (k + 1))) (fun x hx => ⟨by omega, hx.2⟩) hgR
          have hg_m := hG0_left (k + 1) (by omega) g hgL hg_K
          rw [polySubgroup_shiftGen_iff] at hg_m hgR ⊢
          exact polySubgroup_mono (pGen (k + 1)) (fun t ht => ⟨ht.1.1, ht.2.2.1, ht.1.2.2⟩)
            (hK_inter _ _ g (fun t ht => by omega) (fun t ht => by omega) hg_m hgR)
      intro I J g hI hJ hgI hgJ
      have hgI' : (polySubgroup (shiftGen (pGen (k + 1))) (fun t => I (t + 1))).mem g := by
        rw [polySubgroup_shiftGen_iff]
        exact polySubgroup_mono (pGen (k + 1)) (fun t ht => ⟨by have := hI t ht; omega, by have h1 : t - 1 + 1 = t := (by omega); rw [h1]; exact ht⟩) hgI
      have hgJ' : (polySubgroup (shiftGen (pGen (k + 1))) (fun t => J (t + 1))).mem g := by
        rw [polySubgroup_shiftGen_iff]
        exact polySubgroup_mono (pGen (k + 1)) (fun t ht => ⟨by have := hJ t ht; omega, by have h1 : t - 1 + 1 = t := (by omega); rw [h1]; exact ht⟩) hgJ
      have hcap := (hG0_inter _ _ g).mp ⟨hgI', hgJ'⟩
      rw [polySubgroup_shiftGen_iff] at hcap
      exact polySubgroup_mono (pGen (k + 1)) (fun t ht => by have h1 : t - 1 + 1 = t := (by omega); rw [h1] at ht; exact ht.2) hcap
    -- Step 4: Combine via wGen_inter25!
    exact wGen_inter25 (by omega) (pGen k) (pGen_s1_cube k) (pGen_rel_2_4 k)
      (pGen_orders_ge_3 (k + 1) ⟨k + 2, by omega⟩).1 hFacet hVFig

-- ----------------------------------------------------------------------------
-- Inductive Chirality Witness w_d for ALL PType (k + 1) (d = k + 4 >= 4)
-- ----------------------------------------------------------------------------

/-- Evaluate the base length-16 chirality witness word w4 on two group elements (y1, y2).
    w4 = [-1, -1, 2, -1, 2, -1, -1, -2, 1, -2, 1, -2, -1, -1, 2, -1]. -/
def evalW4 {G : Type} [Grp G] (y1 y2 : G) : G :=
  let i1 := Grp.inv y1
  let i2 := Grp.inv y2
  let p1 := Grp.mul (Grp.mul (Grp.mul i1 i1) y2) (Grp.mul (Grp.mul i1 y2) (Grp.mul (Grp.mul i1 i1) i2))
  let p2 := Grp.mul (Grp.mul (Grp.mul y1 i2) (Grp.mul y1 i2)) (Grp.mul (Grp.mul i1 i1) (Grp.mul y2 i1))
  Grp.mul p1 p2

/-- Recursive chirality witness word evalW k on (k + 2) group elements:
    evalW 0 [y1, y2] = evalW4 y1 y2
    evalW (k + 1) [y1, y2, ...] = [[y1^3, evalW k [y2, ...]], y1^2]. -/
def evalW : (k : Nat) → {G : Type} → [Grp G] → (Fin (k + 2) → G) → G
  | 0, _, _, ys => evalW4 (ys ⟨0, by omega⟩) (ys ⟨1, by omega⟩)
  | k + 1, _, _, ys =>
    let y1 := ys ⟨0, by omega⟩
    let t := evalW k (fun i => ys ⟨i.val + 1, by omega⟩)
    let y1_2 := Grp.mul y1 y1
    let y1_3 := Grp.mul y1_2 y1
    comm (comm y1_3 t) y1_2

theorem Hom.map_comm {G H : Type} [Grp G] [Grp H] (f : Hom G H) (a b : G) :
    f.toFun (comm a b) = comm (f.toFun a) (f.toFun b) := by
  unfold comm
  simp only [f.map_mul, f.map_inv]

theorem Hom.map_evalW {G H : Type} [Grp G] [Grp H] (f : Hom G H) :
    ∀ (k : Nat) (ys : Fin (k + 2) → G),
      f.toFun (evalW k ys) = evalW k (fun i => f.toFun (ys i))
  | 0, ys => by
    unfold evalW evalW4
    simp only [f.map_mul, f.map_inv]
  | k + 1, ys => by
    unfold evalW
    simp only [f.map_comm, f.map_mul, Hom.map_evalW f k]

/-- Subgroup of elements in Wreath N with trivial S3 component p = .e. -/
def wreathESub (N : Type) [Grp N] : Subgroup (Wreath N) where
  mem x := x.p = .e
  one_mem := rfl
  mul_mem := by
    rintro ⟨x0, x1, x2, px⟩ ⟨y0, y1, y2, py⟩ hx hy
    dsimp only at hx hy; subst hx; subst hy; rfl
  inv_mem := by
    rintro ⟨x0, x1, x2, px⟩ hx
    dsimp only at hx; subst hx; rfl

/-- Evaluating evalW on elements of Wreath N with p = .e acts coordinatewise! -/
theorem evalW_wreath_e {N : Type} [Grp N] :
    ∀ (k : Nat) (ys : Fin (k + 2) → Wreath N),
      (∀ i, (ys i).p = .e) →
      evalW k ys = ⟨evalW k (fun i => (ys i).c0),
                    evalW k (fun i => (ys i).c1),
                    evalW k (fun i => (ys i).c2), .e⟩ := by
  let p0 : Hom { x : Wreath N // (wreathESub N).mem x } N := {
    toFun := fun x => x.1.c0
    map_mul := fun ⟨⟨x0, x1, x2, px⟩, hx⟩ ⟨⟨y0, y1, y2, py⟩, hy⟩ => by
      dsimp only [wreathESub] at hx hy; subst hx; subst hy; rfl
  }
  let p1 : Hom { x : Wreath N // (wreathESub N).mem x } N := {
    toFun := fun x => x.1.c1
    map_mul := fun ⟨⟨x0, x1, x2, px⟩, hx⟩ ⟨⟨y0, y1, y2, py⟩, hy⟩ => by
      dsimp only [wreathESub] at hx hy; subst hx; subst hy; rfl
  }
  let p2 : Hom { x : Wreath N // (wreathESub N).mem x } N := {
    toFun := fun x => x.1.c2
    map_mul := fun ⟨⟨x0, x1, x2, px⟩, hx⟩ ⟨⟨y0, y1, y2, py⟩, hy⟩ => by
      dsimp only [wreathESub] at hx hy; subst hx; subst hy; rfl
  }
  let inc : Hom { x : Wreath N // (wreathESub N).mem x } (Wreath N) := {
    toFun := Subtype.val
    map_mul := fun _ _ => rfl
  }
  intro k ys hys
  let ysE : Fin (k + 2) → { x : Wreath N // (wreathESub N).mem x } := fun i => ⟨ys i, hys i⟩
  have hval : evalW k ys = (evalW k ysE).1 := (inc.map_evalW k ysE).symm
  have h0 : (evalW k ysE).1.c0 = evalW k (fun i => (ys i).c0) := p0.map_evalW k ysE
  have h1 : (evalW k ysE).1.c1 = evalW k (fun i => (ys i).c1) := p1.map_evalW k ysE
  have h2 : (evalW k ysE).1.c2 = evalW k (fun i => (ys i).c2) := p2.map_evalW k ysE
  have hp : (evalW k ysE).1.p = .e := (evalW k ysE).2
  rw [hval]
  cases heq : (evalW k ysE).1 with
  | mk c0 c1 c2 p =>
    rw [heq] at h0 h1 h2 hp
    dsimp only at h0 h1 h2 hp
    rw [h0, h1, h2, hp]

/-- Helper: shifted generator tuple with first entry replaced by y0. -/
def chiralArgs (k : Nat) (y0 : PType (k + 1)) : Fin (k + 2) → PType (k + 1) :=
  fun i => if i.val = 0 then y0 else pGen (k + 1) ⟨i.val + 1, by omega⟩

theorem comm_inv_ne_one {G : Type} [Grp G] {x a : G} (h : comm x a ≠ Grp.one) :
    comm (Grp.inv x) a ≠ Grp.one ∧ comm (Grp.inv x) (Grp.inv a) ≠ Grp.one := by
  constructor
  · intro hc
    apply h
    rw [comm_eq_one_iff] at hc ⊢
    calc Grp.mul x a
        = Grp.mul x (Grp.mul (Grp.mul a (Grp.inv x)) x) := by rw [inv_mul_cancel_right]
      _ = Grp.mul x (Grp.mul (Grp.mul (Grp.inv x) a) x) := by rw [hc]
      _ = Grp.mul a x := by rw [← Grp.mul_assoc, mul_inv_cancel_left]
  · intro hc
    apply h
    rw [comm_eq_one_iff] at hc ⊢
    have h1 := congrArg Grp.inv hc
    simp only [mul_inv_rev, inv_inv] at h1
    exact h1.symm

/-- Base case P4 = PType 1 (d = 4) chirality witness properties (decidable in PType 1 = Wreath P3!). -/
theorem chiral_base_P4 :
    let s1 := pGen 1 ⟨0, by omega⟩
    let s2 := pGen 1 ⟨1, by omega⟩
    let s3 := pGen 1 ⟨2, by omega⟩
    evalW4 s2 s3 = Grp.one ∧
    evalW4 (Grp.mul s1 s2) s3 = Grp.one ∧
    comm (evalW4 (Grp.mul (Grp.mul s1 s1) s2) s3) s1 ≠ Grp.one := by
  exact ⟨by decide, by decide, by decide⟩

theorem wreath_comm_diag {N : Type} [Grp N] (c0 c1 c2 d : N) :
    comm (⟨c0, c1, c2, .e⟩ : Wreath N) ⟨d, d, d, .e⟩ =
      ⟨comm c0 d, comm c1 d, comm c2 d, .e⟩ := rfl

theorem wreath_comm_c1_a {N : Type} [Grp N] (u v : N) :
    (comm (⟨Grp.one, u, v, .e⟩ : Wreath N) ⟨Grp.one, Grp.one, Grp.one, .a⟩).c1 = u ∧
    (comm (⟨u, Grp.one, v, .e⟩ : Wreath N) ⟨Grp.one, Grp.one, Grp.one, .a⟩).c1 = Grp.inv u := by
  constructor <;>
    simp [comm, Grp.mul, Grp.inv, Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
          Grp.one_mul, Grp.mul_one, inv_one]

/-- Inductive chirality invariant for ALL k >= 0 (PType (k + 1), rank d = k + 4):
    - For even k: evalW k (s2, ...) = 1, evalW k (s1*s2, ...) = 1, [evalW k (s1^2*s2, ...), s1] != 1.
    - For odd  k: evalW k (s1*s2, ...) = 1, evalW k (s1^2*s2, ...) = 1, [evalW k (s2, ...), s1] != 1. -/
theorem chiral_witness_ind : ∀ k : Nat,
    let s1 := pGen (k + 1) ⟨0, by omega⟩
    let s2 := pGen (k + 1) ⟨1, by omega⟩
    if k % 2 = 0 then
      evalW k (chiralArgs k s2) = Grp.one ∧
      evalW k (chiralArgs k (Grp.mul s1 s2)) = Grp.one ∧
      comm (evalW k (chiralArgs k (Grp.mul (Grp.mul s1 s1) s2))) s1 ≠ Grp.one
    else
      evalW k (chiralArgs k (Grp.mul s1 s2)) = Grp.one ∧
      evalW k (chiralArgs k (Grp.mul (Grp.mul s1 s1) s2)) = Grp.one ∧
      comm (evalW k (chiralArgs k s2)) s1 ≠ Grp.one := by
  intro k
  induction k with
  | zero =>
    dsimp only
    exact chiral_base_P4
  | succ k ih =>
    let a1 := pGen (k + 1) ⟨0, by omega⟩
    let a2 := pGen (k + 1) ⟨1, by omega⟩
    let s1 := pGen (k + 2) ⟨0, by omega⟩
    let s2 := pGen (k + 2) ⟨1, by omega⟩
    have ha1_cube := pGen_s1_cube (k + 1)
    have ha1_sq : Grp.mul a1 a1 = Grp.inv a1 := by
      apply mul_right_cancel (a := a1); rw [ha1_cube, Grp.inv_mul_cancel]
    have ha1_inv_sq : Grp.mul (Grp.inv a1) (Grp.inv a1) = a1 := by
      rw [← ha1_sq, ← Grp.mul_assoc, ha1_cube, Grp.one_mul]
    -- Compute t = evalW k (s3, s4, ..., s_{k+4}) coordinatewise!
    let tailArgs : Fin (k + 2) → PType (k + 2) := fun i => pGen (k + 2) ⟨i.val + 2, by omega⟩
    have htail_e : ∀ i : Fin (k + 2), (tailArgs i).p = .e := by
      intro ⟨v, hv⟩
      dsimp only [tailArgs]
      match v with
      | 0 =>
        have hfin : (⟨0 + 2, by omega⟩ : Fin (k + 4)) = ⟨2, by omega⟩ := rfl
        rw [hfin]; change (wGen (by omega) (pGen (k + 1)) ⟨2, by omega⟩).p = .e
        rw [wGen_2 (by omega) (pGen (k + 1)) (by omega)]
      | q + 1 =>
        have hfin : (⟨q + 1 + 2, by omega⟩ : Fin (k + 4)) = ⟨q + 3, by omega⟩ := rfl
        rw [hfin]; change (wGen (by omega) (pGen (k + 1)) ⟨q + 3, by omega⟩).p = .e
        rw [wGen_ge3 (by omega) (pGen (k + 1)) (by omega)]
    have htail_c0 : (fun i => (tailArgs i).c0) = chiralArgs k a2 := by
      funext ⟨v, hv⟩
      dsimp only [tailArgs, chiralArgs]
      match v with
      | 0 =>
        have hfin : (⟨0 + 2, by omega⟩ : Fin (k + 4)) = ⟨2, by omega⟩ := rfl
        rw [hfin]; change (wGen (by omega) (pGen (k + 1)) ⟨2, by omega⟩).c0 = a2
        rw [wGen_2 (by omega) (pGen (k + 1)) (by omega)]
      | q + 1 =>
        have hfin : (⟨q + 1 + 2, by omega⟩ : Fin (k + 4)) = ⟨q + 3, by omega⟩ := rfl
        rw [hfin]; change (wGen (by omega) (pGen (k + 1)) ⟨q + 3, by omega⟩).c0 = _
        rw [wGen_ge3 (by omega) (pGen (k + 1)) (by omega)]; rfl
    have htail_c1 : (fun i => (tailArgs i).c1) = chiralArgs k (Grp.mul (Grp.mul a1 a1) a2) := by
      funext ⟨v, hv⟩
      dsimp only [tailArgs, chiralArgs]
      match v with
      | 0 =>
        have hfin : (⟨0 + 2, by omega⟩ : Fin (k + 4)) = ⟨2, by omega⟩ := rfl
        rw [hfin]; change (wGen (by omega) (pGen (k + 1)) ⟨2, by omega⟩).c1 = Grp.mul (Grp.mul a1 a1) a2
        rw [wGen_2 (by omega) (pGen (k + 1)) (by omega)]
      | q + 1 =>
        have hfin : (⟨q + 1 + 2, by omega⟩ : Fin (k + 4)) = ⟨q + 3, by omega⟩ := rfl
        rw [hfin]; change (wGen (by omega) (pGen (k + 1)) ⟨q + 3, by omega⟩).c1 = _
        rw [wGen_ge3 (by omega) (pGen (k + 1)) (by omega)]; rfl
    have htail_c2 : (fun i => (tailArgs i).c2) = chiralArgs k (Grp.mul a1 a2) := by
      funext ⟨v, hv⟩
      dsimp only [tailArgs, chiralArgs]
      match v with
      | 0 =>
        have hfin : (⟨0 + 2, by omega⟩ : Fin (k + 4)) = ⟨2, by omega⟩ := rfl
        rw [hfin]; change (wGen (by omega) (pGen (k + 1)) ⟨2, by omega⟩).c2 = Grp.mul a1 a2
        rw [wGen_2 (by omega) (pGen (k + 1)) (by omega)]
      | q + 1 =>
        have hfin : (⟨q + 1 + 2, by omega⟩ : Fin (k + 4)) = ⟨q + 3, by omega⟩ := rfl
        rw [hfin]; change (wGen (by omega) (pGen (k + 1)) ⟨q + 3, by omega⟩).c2 = _
        rw [wGen_ge3 (by omega) (pGen (k + 1)) (by omega)]; rfl
    have ht_eq : evalW k tailArgs =
        ⟨evalW k (chiralArgs k a2),
         evalW k (chiralArgs k (Grp.mul (Grp.mul a1 a1) a2)),
         evalW k (chiralArgs k (Grp.mul a1 a2)), .e⟩ := by
      change evalW k (G := Wreath (PType (k + 1))) tailArgs = _
      rw [evalW_wreath_e k tailArgs htail_e, htail_c0, htail_c1, htail_c2]
    -- Helper: evalW (k + 1) (chiralArgs (k + 1) y0) = comm (comm (y0^3) (evalW k tailArgs)) (y0^2)
    have heval_step : ∀ y0 : PType (k + 2),
        evalW (k + 1) (chiralArgs (k + 1) y0) =
          comm (comm (Grp.mul (Grp.mul y0 y0) y0) (evalW k tailArgs)) (Grp.mul y0 y0) := by
      intro y0; rfl
    -- Compute powers of s2, s1*s2, s1^2*s2:
    have hs12_sq : Grp.mul (Grp.mul s1 s2) (Grp.mul s1 s2) = Grp.one := by
      have h12 : Grp.mul s1 s2 = tau (pGen (k + 2)) 1 2 := by
        rw [tau_step (pGen (k + 2)) (Nat.le_refl 1) (Nat.le_refl 1) (by omega),
            tau_self (pGen (k + 2)) (Nat.le_refl 1) (by omega)]
      rw [h12]; exact pGen_rel_2_4 (k + 2) 1 2 (Nat.le_refl 1) (by omega) (by omega)
    have hs2_2 : Grp.mul s2 s2 = ⟨Grp.inv a1, Grp.inv a1, Grp.inv a1, .e⟩ :=
      wGen_s2_sq (by omega) (pGen (k + 1)) ha1_cube
    have hs2_3 : Grp.mul (Grp.mul s2 s2) s2 = ⟨Grp.one, Grp.inv a1, a1, .b⟩ := by
      rw [hs2_2]; change Grp.mul (G := Wreath (PType (k + 1))) ⟨Grp.inv a1, Grp.inv a1, Grp.inv a1, .e⟩ (wGen (by omega) (pGen (k + 1)) ⟨1, by omega⟩) = _
      rw [wGen_1]
      change Wreath.mul ⟨Grp.inv a1, Grp.inv a1, Grp.inv a1, .e⟩ ⟨a1, Grp.one, Grp.inv a1, .b⟩ = _
      simp [Wreath.mul, S3.act, S3.mul, Grp.inv_mul_cancel, Grp.mul_one, ha1_inv_sq]
    have hs12_2_sq : Grp.mul (Grp.mul (Grp.mul s1 s1) s2) (Grp.mul (Grp.mul s1 s1) s2) = ⟨a1, a1, a1, .e⟩ := by
      change Wreath.mul (Wreath.mul (Wreath.mul (wGen (by omega) (pGen (k + 1)) ⟨0, by omega⟩)
                                                (wGen (by omega) (pGen (k + 1)) ⟨0, by omega⟩))
                                    (wGen (by omega) (pGen (k + 1)) ⟨1, by omega⟩))
                        (Wreath.mul (Wreath.mul (wGen (by omega) (pGen (k + 1)) ⟨0, by omega⟩)
                                                (wGen (by omega) (pGen (k + 1)) ⟨0, by omega⟩))
                                    (wGen (by omega) (pGen (k + 1)) ⟨1, by omega⟩)) = _
      rw [wGen_0, wGen_1]
      change Wreath.mul (Wreath.mul (Wreath.mul ⟨Grp.one, Grp.one, Grp.one, .a⟩ ⟨Grp.one, Grp.one, Grp.one, .a⟩)
                                    ⟨a1, Grp.one, Grp.inv a1, .b⟩)
                        (Wreath.mul (Wreath.mul ⟨Grp.one, Grp.one, Grp.one, .a⟩ ⟨Grp.one, Grp.one, Grp.one, .a⟩)
                                    ⟨a1, Grp.one, Grp.inv a1, .b⟩) = _
      simp [Wreath.mul, S3.act, S3.mul, Grp.one_mul, Grp.mul_one, ha1_inv_sq]
    have hs12_2_cube : Grp.mul (Grp.mul (Grp.mul (Grp.mul s1 s1) s2) (Grp.mul (Grp.mul s1 s1) s2))
                               (Grp.mul (Grp.mul s1 s1) s2) = ⟨a1, Grp.one, Grp.inv a1, .a2b⟩ := by
      rw [hs12_2_sq]
      change Wreath.mul ⟨a1, a1, a1, .e⟩ (Wreath.mul (Wreath.mul (wGen (by omega) (pGen (k + 1)) ⟨0, by omega⟩)
                                                                 (wGen (by omega) (pGen (k + 1)) ⟨0, by omega⟩))
                                                     (wGen (by omega) (pGen (k + 1)) ⟨1, by omega⟩)) = _
      rw [wGen_0, wGen_1]
      change Wreath.mul ⟨a1, a1, a1, .e⟩
                        (Wreath.mul (Wreath.mul ⟨Grp.one, Grp.one, Grp.one, .a⟩ ⟨Grp.one, Grp.one, Grp.one, .a⟩)
                                    ⟨a1, Grp.one, Grp.inv a1, .b⟩) = _
      simp [Wreath.mul, S3.act, S3.mul, Grp.one_mul, Grp.mul_one, Grp.mul_inv_cancel, ha1_sq]
    have hcomm_one_r : ∀ x : PType (k + 2), comm x Grp.one = Grp.one := fun x => by
      unfold comm; rw [Grp.mul_one, inv_one, Grp.mul_one, Grp.mul_inv_cancel]
    have hcomm_one_l : ∀ x : PType (k + 2), comm Grp.one x = Grp.one := fun x => by
      unfold comm; rw [Grp.one_mul, inv_one, Grp.one_mul, Grp.mul_inv_cancel]
    -- Split on parity of k:
    by_cases hpar : k % 2 = 0
    · -- k is even, so k + 1 is odd!
      have hpar_next : ¬ ((k + 1) % 2 = 0) := by omega
      simp only [hpar, ↓reduceIte] at ih
      simp only [hpar_next, ↓reduceIte]
      rcases ih with ⟨he0, he1, he2⟩
      let xk := evalW k (chiralArgs k (Grp.mul (Grp.mul a1 a1) a2))
      have ht_simp : evalW k tailArgs = ⟨Grp.one, xk, Grp.one, .e⟩ := by
        rw [ht_eq, he0, he1]
      refine ⟨?_, ?_, ?_⟩
      · -- evalW (k+1) (s1*s2, ...) = 1 since (s1*s2)^2 = 1!
        rw [heval_step, hs12_sq, hcomm_one_r]
      · -- evalW (k+1) (s1^2*s2, ...) = 1 since (s1^2*s2)^3 = (a1, 1, a1^-1, a2b) commutes with (1, xk, 1, e)!
        rw [heval_step, hs12_2_cube, ht_simp]
        have hc : comm (G := PType (k + 2)) ⟨a1, Grp.one, Grp.inv a1, .a2b⟩ ⟨Grp.one, xk, Grp.one, .e⟩ = Grp.one := by
          unfold comm
          change Wreath.mul (Wreath.mul ⟨a1, Grp.one, Grp.inv a1, .a2b⟩ ⟨Grp.one, xk, Grp.one, .e⟩)
                            (Wreath.mul (Wreath.inv ⟨a1, Grp.one, Grp.inv a1, .a2b⟩) (Wreath.inv ⟨Grp.one, xk, Grp.one, .e⟩)) =
                 ⟨Grp.one, Grp.one, Grp.one, .e⟩
          simp [Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
                Grp.one_mul, Grp.mul_one, inv_one, Grp.mul_inv_cancel]
        exact Eq.trans (congrArg (fun z => comm (G := PType (k + 2)) z _) hc) (hcomm_one_l _)
      · -- comm (evalW (k+1) (s2, ...)) s1 != 1!
        rw [heval_step, hs2_3, hs2_2, ht_simp]
        have hstep1 : comm (G := PType (k + 2)) ⟨Grp.one, Grp.inv a1, a1, .b⟩ ⟨Grp.one, xk, Grp.one, .e⟩ =
            ⟨Grp.one, Grp.inv xk, Grp.mul (Grp.mul a1 xk) (Grp.inv a1), .e⟩ := by
          unfold comm
          change Wreath.mul (Wreath.mul ⟨Grp.one, Grp.inv a1, a1, .b⟩ ⟨Grp.one, xk, Grp.one, .e⟩)
                            (Wreath.mul (Wreath.inv ⟨Grp.one, Grp.inv a1, a1, .b⟩) (Wreath.inv ⟨Grp.one, xk, Grp.one, .e⟩)) = _
          simp [Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
                Grp.mul_one, inv_one, inv_inv, Grp.mul_assoc, inv_mul_cancel_left]
        intro hbad
        have hbad' : comm (G := PType (k + 2))
            (comm (G := PType (k + 2)) ⟨Grp.one, Grp.inv xk, Grp.mul (Grp.mul a1 xk) (Grp.inv a1), .e⟩
                  ⟨Grp.inv a1, Grp.inv a1, Grp.inv a1, .e⟩) s1 = Grp.one :=
          Eq.trans (congrArg (fun z => comm (G := PType (k + 2)) (comm (G := PType (k + 2)) z _) s1) hstep1.symm) hbad
        have hu_ne : comm (Grp.inv xk) (Grp.inv a1) ≠ Grp.one := (comm_inv_ne_one he2).2
        have hc1_eq : (comm (G := PType (k + 2))
            (comm (G := PType (k + 2)) ⟨Grp.one, Grp.inv xk, Grp.mul (Grp.mul a1 xk) (Grp.inv a1), .e⟩
                  ⟨Grp.inv a1, Grp.inv a1, Grp.inv a1, .e⟩) s1).c1 =
            comm (Grp.inv xk) (Grp.inv a1) := by
          have hs1_eq : s1 = (⟨Grp.one, Grp.one, Grp.one, .a⟩ : Wreath (PType (k + 1))) := wGen_0 (by omega) (pGen (k + 1))
          rw [hs1_eq]
          change (comm (comm (⟨Grp.one, Grp.inv xk, Grp.mul (Grp.mul a1 xk) (Grp.inv a1), .e⟩ : Wreath (PType (k + 1)))
                             ⟨Grp.inv a1, Grp.inv a1, Grp.inv a1, .e⟩)
                       ⟨Grp.one, Grp.one, Grp.one, .a⟩).c1 = _
          rw [wreath_comm_diag]
          have h1a : comm (Grp.one : PType (k + 1)) (Grp.inv a1) = Grp.one := by
            unfold comm; rw [Grp.one_mul, inv_one, Grp.one_mul, Grp.mul_inv_cancel]
          rw [h1a]
          exact (wreath_comm_c1_a (comm (Grp.inv xk) (Grp.inv a1)) _).1
        have hbad1 : (comm (G := PType (k + 2))
            (comm (G := PType (k + 2)) ⟨Grp.one, Grp.inv xk, Grp.mul (Grp.mul a1 xk) (Grp.inv a1), .e⟩
                  ⟨Grp.inv a1, Grp.inv a1, Grp.inv a1, .e⟩) s1).c1 = Grp.one :=
          congrArg Wreath.c1 hbad'
        rw [hc1_eq] at hbad1
        exact hu_ne hbad1
    · -- k is odd, so k + 1 is even!
      have hpar_next : (k + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte] at ih
      simp only [hpar_next, ↓reduceIte]
      rcases ih with ⟨he1, he2, he0⟩
      let xk := evalW k (chiralArgs k a2)
      have ht_simp : evalW k tailArgs = ⟨xk, Grp.one, Grp.one, .e⟩ := by
        rw [ht_eq, he1, he2]
      refine ⟨?_, ?_, ?_⟩
      · -- evalW (k+1) (s2, ...) = 1 since s2^3 = (1, a1^-1, a1, b) commutes with (xk, 1, 1, e)!
        rw [heval_step, hs2_3, ht_simp]
        have hc : comm (G := PType (k + 2)) ⟨Grp.one, Grp.inv a1, a1, .b⟩ ⟨xk, Grp.one, Grp.one, .e⟩ = Grp.one := by
          unfold comm
          change Wreath.mul (Wreath.mul ⟨Grp.one, Grp.inv a1, a1, .b⟩ ⟨xk, Grp.one, Grp.one, .e⟩)
                            (Wreath.mul (Wreath.inv ⟨Grp.one, Grp.inv a1, a1, .b⟩) (Wreath.inv ⟨xk, Grp.one, Grp.one, .e⟩)) =
                 ⟨Grp.one, Grp.one, Grp.one, .e⟩
          simp [Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
                Grp.one_mul, Grp.mul_one, inv_one, Grp.mul_inv_cancel, Grp.inv_mul_cancel, inv_inv]
        exact Eq.trans (congrArg (fun z => comm (G := PType (k + 2)) z _) hc) (hcomm_one_l _)
      · -- evalW (k+1) (s1*s2, ...) = 1 since (s1*s2)^2 = 1!
        rw [heval_step, hs12_sq, hcomm_one_r]
      · -- comm (evalW (k+1) (s1^2*s2, ...)) s1 != 1!
        rw [heval_step, hs12_2_cube, hs12_2_sq, ht_simp]
        have hstep1 : comm (G := PType (k + 2)) ⟨a1, Grp.one, Grp.inv a1, .a2b⟩ ⟨xk, Grp.one, Grp.one, .e⟩ =
            ⟨Grp.inv xk, Grp.one, Grp.mul (Grp.mul (Grp.inv a1) xk) a1, .e⟩ := by
          unfold comm
          change Wreath.mul (Wreath.mul ⟨a1, Grp.one, Grp.inv a1, .a2b⟩ ⟨xk, Grp.one, Grp.one, .e⟩)
                            (Wreath.mul (Wreath.inv ⟨a1, Grp.one, Grp.inv a1, .a2b⟩) (Wreath.inv ⟨xk, Grp.one, Grp.one, .e⟩)) = _
          simp [Wreath.mul, Wreath.inv, S3.act, S3.mul, S3.inv,
                Grp.mul_one, inv_one, inv_inv, Grp.mul_assoc, mul_inv_cancel_left]
        intro hbad
        have hbad' : comm (G := PType (k + 2))
            (comm (G := PType (k + 2)) ⟨Grp.inv xk, Grp.one, Grp.mul (Grp.mul (Grp.inv a1) xk) a1, .e⟩
                  ⟨a1, a1, a1, .e⟩) s1 = Grp.one :=
          Eq.trans (congrArg (fun z => comm (G := PType (k + 2)) (comm (G := PType (k + 2)) z _) s1) hstep1.symm) hbad
        have hu_ne : comm (Grp.inv xk) a1 ≠ Grp.one := (comm_inv_ne_one he0).1
        have hc1_eq : (comm (G := PType (k + 2))
            (comm (G := PType (k + 2)) ⟨Grp.inv xk, Grp.one, Grp.mul (Grp.mul (Grp.inv a1) xk) a1, .e⟩
                  ⟨a1, a1, a1, .e⟩) s1).c1 =
            Grp.inv (comm (Grp.inv xk) a1) := by
          have hs1_eq : s1 = (⟨Grp.one, Grp.one, Grp.one, .a⟩ : Wreath (PType (k + 1))) := wGen_0 (by omega) (pGen (k + 1))
          rw [hs1_eq]
          change (comm (comm (⟨Grp.inv xk, Grp.one, Grp.mul (Grp.mul (Grp.inv a1) xk) a1, .e⟩ : Wreath (PType (k + 1)))
                             ⟨a1, a1, a1, .e⟩)
                       ⟨Grp.one, Grp.one, Grp.one, .a⟩).c1 = _
          rw [wreath_comm_diag]
          have h1a : comm (Grp.one : PType (k + 1)) a1 = Grp.one := by
            unfold comm; rw [Grp.one_mul, inv_one, Grp.one_mul, Grp.mul_inv_cancel]
          rw [h1a]
          exact (wreath_comm_c1_a (comm (Grp.inv xk) a1) _).2
        have hbad1 : (comm (G := PType (k + 2))
            (comm (G := PType (k + 2)) ⟨Grp.inv xk, Grp.one, Grp.mul (Grp.mul (Grp.inv a1) xk) a1, .e⟩
                  ⟨a1, a1, a1, .e⟩) s1).c1 = Grp.one :=
          congrArg Wreath.c1 hbad'
        rw [hc1_eq] at hbad1
        apply hu_ne
        rw [← inv_inv (comm (Grp.inv xk) a1), hbad1, inv_one]

/-- Chirality (2.6) for PType (k + 1) (rank d = k + 4 >= 4) for ALL k >= 0! -/
theorem pGen_chiral (k : Nat) :
    ¬ ∃ (η : Hom { x : PType (k + 1) // (fullSubgroup (pGen (k + 1))).mem x }
                 { x : PType (k + 1) // (fullSubgroup (pGen (k + 1))).mem x }),
      let s1 : { x : PType (k + 1) // (fullSubgroup (pGen (k + 1))).mem x } :=
        ⟨pGen (k + 1) ⟨0, by omega⟩, gen_mem_full (pGen (k + 1)) ⟨0, by omega⟩⟩
      let s2 : { x : PType (k + 1) // (fullSubgroup (pGen (k + 1))).mem x } :=
        ⟨pGen (k + 1) ⟨1, by omega⟩, gen_mem_full (pGen (k + 1)) ⟨1, by omega⟩⟩
      η.toFun s1 = Grp.inv s1 ∧
      η.toFun s2 = Grp.mul (Grp.mul s1 s1) s2 ∧
      ∀ (i : Fin (k + 3)), i.val ≥ 2 →
        η.toFun ⟨pGen (k + 1) i, gen_mem_full (pGen (k + 1)) i⟩ =
          ⟨pGen (k + 1) i, gen_mem_full (pGen (k + 1)) i⟩ := by
  rintro ⟨η, hη1, hη2, hηge2⟩
  let Gsub := { x : PType (k + 1) // (fullSubgroup (pGen (k + 1))).mem x }
  let s1 : Gsub := ⟨pGen (k + 1) ⟨0, by omega⟩, gen_mem_full (pGen (k + 1)) ⟨0, by omega⟩⟩
  let s2 : Gsub := ⟨pGen (k + 1) ⟨1, by omega⟩, gen_mem_full (pGen (k + 1)) ⟨1, by omega⟩⟩
  let inc : Hom Gsub (PType (k + 1)) := { toFun := Subtype.val, map_mul := fun _ _ => rfl }
  have hη1' : η.toFun s1 = Grp.inv s1 := hη1
  have hη2' : η.toFun s2 = Grp.mul (Grp.mul s1 s1) s2 := hη2
  have hs1_cube : Grp.mul (Grp.mul s1 s1) s1 = Grp.one := Subtype.ext (pGen_s1_cube (k + 1))
  have hs1_inv_sq : Grp.mul (Grp.inv s1) (Grp.inv s1) = s1 := by
    have hsq : Grp.mul s1 s1 = Grp.inv s1 := by
      apply mul_right_cancel (a := s1); rw [hs1_cube, Grp.inv_mul_cancel]
    rw [← hsq, ← Grp.mul_assoc, hs1_cube, Grp.one_mul]
  have hη_s12s2 : η.toFun (Grp.mul (Grp.mul s1 s1) s2) = s2 := by
    rw [η.map_mul, η.map_mul, hη1', hη2', hs1_inv_sq, ← Grp.mul_assoc, ← Grp.mul_assoc, hs1_cube, Grp.one_mul]
  let argsS2 : Fin (k + 2) → Gsub := fun i =>
    if i.val = 0 then s2 else ⟨pGen (k + 1) ⟨i.val + 1, by omega⟩, gen_mem_full (pGen (k + 1)) ⟨i.val + 1, by omega⟩⟩
  let argsS12 : Fin (k + 2) → Gsub := fun i =>
    if i.val = 0 then Grp.mul (Grp.mul s1 s1) s2
    else ⟨pGen (k + 1) ⟨i.val + 1, by omega⟩, gen_mem_full (pGen (k + 1)) ⟨i.val + 1, by omega⟩⟩
  have hη_argsS2 : (fun i => η.toFun (argsS2 i)) = argsS12 := by
    funext ⟨v, hv⟩
    dsimp only [argsS2, argsS12]
    match v with
    | 0 => exact hη2'
    | q + 1 => exact hηge2 ⟨q + 2, by omega⟩ (by dsimp; omega)
  have hη_argsS12 : (fun i => η.toFun (argsS12 i)) = argsS2 := by
    funext ⟨v, hv⟩
    dsimp only [argsS2, argsS12]
    match v with
    | 0 => exact hη_s12s2
    | q + 1 => exact hηge2 ⟨q + 2, by omega⟩ (by dsimp; omega)
  have hval_S2 : (evalW k argsS2).1 = evalW k (chiralArgs k (pGen (k + 1) ⟨1, by omega⟩)) := by
    change inc.toFun (evalW k argsS2) = _
    rw [inc.map_evalW k argsS2]; congr 1; funext ⟨v, hv⟩; dsimp only [argsS2, chiralArgs, inc]; split <;> rfl
  have hval_S12 : (evalW k argsS12).1 =
      evalW k (chiralArgs k (Grp.mul (Grp.mul (pGen (k + 1) ⟨0, by omega⟩) (pGen (k + 1) ⟨0, by omega⟩))
                                    (pGen (k + 1) ⟨1, by omega⟩))) := by
    change inc.toFun (evalW k argsS12) = _
    rw [inc.map_evalW k argsS12]; congr 1; funext ⟨v, hv⟩; dsimp only [argsS12, chiralArgs, inc]; split <;> rfl
  have hw := chiral_witness_ind k
  by_cases hpar : k % 2 = 0
  · simp only [hpar, ↓reduceIte] at hw
    rcases hw with ⟨he0, _, he2⟩
    have h1 : evalW k argsS2 = Grp.one := Subtype.ext (by rw [hval_S2]; exact he0)
    have h2 : η.toFun (evalW k argsS2) = Grp.one := by rw [h1, η.map_one]
    rw [η.map_evalW k argsS2, hη_argsS2] at h2
    have h3 : evalW k (chiralArgs k (Grp.mul (Grp.mul (pGen (k + 1) ⟨0, by omega⟩) (pGen (k + 1) ⟨0, by omega⟩))
                                             (pGen (k + 1) ⟨1, by omega⟩))) = Grp.one := by
      rw [← hval_S12, h2]; rfl
    apply he2; rw [h3]; unfold comm; rw [Grp.one_mul, inv_one, Grp.one_mul, Grp.mul_inv_cancel]
  · simp only [hpar, ↓reduceIte] at hw
    rcases hw with ⟨_, he2, he0⟩
    have h1 : evalW k argsS12 = Grp.one := Subtype.ext (by rw [hval_S12]; exact he2)
    have h2 : η.toFun (evalW k argsS12) = Grp.one := by rw [h1, η.map_one]
    rw [η.map_evalW k argsS12, hη_argsS12] at h2
    have h3 : evalW k (chiralArgs k (pGen (k + 1) ⟨1, by omega⟩)) = Grp.one := by
      rw [← hval_S2, h2]; rfl
    apply he0; rw [h3]; unfold comm; rw [Grp.one_mul, inv_one, Grp.one_mul, Grp.mul_inv_cancel]

/-- Complete proof that PType (k + 1) is a chiral flat (k + 4)-polytope for every k >= 0! -/
theorem pType_isChiralFlatPolytope (k : Nat) :
    IsChiralFlatPolytope (k + 4) (by omega) (PType (k + 1)) (pGen (k + 1)) where
  orders_ge_3 := pGen_orders_ge_3 (k + 1)
  rel_2_4 := pGen_rel_2_4 (k + 1)
  inter_2_5 := pGen_inter25 (k + 1)
  chiral_2_6 := pGen_chiral k
  flat := by
    intro g hg
    have hg' : (polySubgroup (wGen (by omega) (pGen k)) (fun x => 0 ≤ x ∧ x ≤ ((k + 3 : Nat) : Int))).mem g := by
      apply generated_le (H := polySubgroup (wGen (by omega) (pGen k)) (fun x => 0 ≤ x ∧ x ≤ ((k + 3 : Nat) : Int))) _ hg
      rintro x ⟨i, j, hi1, hij, hjm, _, _, rfl⟩
      exact GenMem.base ⟨i, j, hi1, hij, hjm, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
    rcases wGen_prefix_flat (by omega) (pGen k) (pGen_s1_cube k) (by omega) (Nat.le_refl (k + 3)) hg' with
      ⟨r, v, hv, rfl⟩
    refine ⟨gpow (pGen (k + 1) ⟨0, by omega⟩) r.val, v, ?_, hv, rfl⟩
    apply generated_le (S := fun y => y = pGen (k + 1) ⟨0, by omega⟩)
      (H := polySubgroup (pGen (k + 1)) (fun x => 0 ≤ x ∧ x ≤ ((k + 2 : Nat) : Int)))
    · rintro _ rfl
      exact gen_mem_polySubgroup (pGen (k + 1)) ⟨0, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
    · exact gpow_mem_gen _ _

-- ============================================================================
-- Section 7: Main Theorem — Complete Resolution of Pellicer (2012) Open Problem 33
-- ============================================================================

/-- Complete resolution of Open Problem 33 from Daniel Pellicer (2012),
    "Developments and open problems on chiral polytopes", AMC 5(2), p. 349:
    For EVERY rank d >= 3, there exists a finite chiral flat abstract d-polytope. -/
theorem pellicer_problem_33 (d : Nat) (hd : d ≥ 3) :
    ∃ (G : Type) (_ : Grp G) (gen : Fin (d - 1) → G),
      IsChiralFlatPolytope d hd G gen := by
  match d, hd with
  | 3, _ =>
    exact ⟨G3, inferInstance, g3Gen, g3_isChiralFlatPolytope⟩
  | k + 4, _ =>
    exact ⟨PType (k + 1), inferInstance, pGen (k + 1), pType_isChiralFlatPolytope k⟩

end PellicerProblem33

#print axioms PellicerProblem33.pellicer_problem_33
