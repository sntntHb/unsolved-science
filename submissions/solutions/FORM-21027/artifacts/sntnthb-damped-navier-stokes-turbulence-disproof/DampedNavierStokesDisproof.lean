/-
  FORM-21027 Part 1: Resolution of Open Problems and Structural Impossibilities
  in Chamorro–Jarrín (arXiv:2304.03134 / J. Elliptic Parabol. Equ. 2025),
  "A study on turbulence and open problems for a damped Navier–Stokes equation".

  Standalone pure Lean 4 (v4.36.0, Init-only, zero imports, zero custom axioms).
-/

namespace DampedNavierStokes

/-! ## Section 1: Linearly Ordered Field Typeclass and Derived Lemmas -/

class LinearOrderedField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  lt : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  le_refl : ∀ a : K, le a a
  le_trans : ∀ a b c : K, le a b → le b c → le a c
  le_antisymm : ∀ a b : K, le a b → le b a → a = b
  le_total : ∀ a b : K, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : K, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b : K, le a b → ∀ c : K, le (add c a) (add c b)
  mul_nonneg : ∀ a b : K, le zero a → le zero b → le zero (mul a b)
  zero_lt_one : lt zero one

section FieldLemmas

variable {K : Type u} [F : LinearOrderedField K]

local notation "𝟎" => LinearOrderedField.zero
local notation "𝟏" => LinearOrderedField.one
local infixl:65 " ⊞ " => LinearOrderedField.add
local prefix:75 "⊖ " => LinearOrderedField.neg
local infixl:70 " ⊗ " => LinearOrderedField.mul
local postfix:100 "⁻¹" => LinearOrderedField.inv
local infix:50 " ≼ " => LinearOrderedField.le
local infix:50 " ≺ " => LinearOrderedField.lt

def sub (a b : K) : K := a ⊞ (⊖ b)
def div (a b : K) : K := a ⊗ (b⁻¹)
def two : K := 𝟏 ⊞ 𝟏

local infixl:65 " ⊖ᵇ " => sub
local infixl:70 " ⊘ " => div

theorem add_zero (a : K) : a ⊞ 𝟎 = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : K) : a ⊞ (⊖ a) = 𝟎 := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one (a : K) : a ⊗ 𝟏 = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : (a ⊞ b) ⊗ c = (a ⊗ c) ⊞ (b ⊗ c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 : (⊖ c) ⊞ (c ⊞ a) = (⊖ c) ⊞ (c ⊞ b) := congrArg (F.add (⊖ c)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : a ⊗ 𝟎 = 𝟎 := by
  have h : (a ⊗ 𝟎) ⊞ (a ⊗ 𝟎) = (a ⊗ 𝟎) ⊞ 𝟎 := by
    rw [← F.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 𝟎 ⊗ a = 𝟎 := by
  rw [F.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a ⊞ b = 𝟎) : ⊖ a = b := by
  have h1 : a ⊞ (⊖ a) = a ⊞ b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_neg (a : K) : ⊖ (⊖ a) = a :=
  neg_eq_of_add_eq_zero (F.add_left_neg a)

theorem neg_zero : ⊖ (𝟎 : K) = 𝟎 :=
  neg_eq_of_add_eq_zero (add_zero 𝟎)

theorem neg_add (a b : K) : ⊖ (a ⊞ b) = (⊖ a) ⊞ (⊖ b) := by
  apply neg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ ((⊖ a) ⊞ (⊖ b))
      = a ⊞ (b ⊞ ((⊖ a) ⊞ (⊖ b))) := F.add_assoc _ _ _
    _ = a ⊞ ((b ⊞ (⊖ a)) ⊞ (⊖ b)) := by rw [← F.add_assoc b (⊖ a) (⊖ b)]
    _ = a ⊞ (((⊖ a) ⊞ b) ⊞ (⊖ b)) := by rw [F.add_comm b (⊖ a)]
    _ = a ⊞ ((⊖ a) ⊞ (b ⊞ (⊖ b))) := by rw [F.add_assoc (⊖ a) b (⊖ b)]
    _ = a ⊞ ((⊖ a) ⊞ 𝟎) := by rw [add_right_neg]
    _ = a ⊞ (⊖ a) := by rw [add_zero]
    _ = 𝟎 := add_right_neg a

theorem mul_neg (a b : K) : a ⊗ (⊖ b) = ⊖ (a ⊗ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : (⊖ a) ⊗ b = ⊖ (a ⊗ b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : K) : (⊖ a) ⊗ (⊖ b) = a ⊗ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : a ⊖ᵇ a = 𝟎 := add_right_neg a

theorem sub_add_cancel (a b : K) : (a ⊖ᵇ b) ⊞ b = a := by
  unfold sub
  rw [F.add_assoc, F.add_left_neg, add_zero]

theorem add_sub_cancel (a b : K) : (a ⊞ b) ⊖ᵇ b = a := by
  unfold sub
  rw [F.add_assoc, add_right_neg, add_zero]

theorem mul_sub (a b c : K) : a ⊗ (b ⊖ᵇ c) = (a ⊗ b) ⊖ᵇ (a ⊗ c) := by
  unfold sub
  rw [F.left_distrib, mul_neg]

theorem sub_mul (a b c : K) : (a ⊖ᵇ b) ⊗ c = (a ⊗ c) ⊖ᵇ (b ⊗ c) := by
  unfold sub
  rw [right_distrib, neg_mul]

theorem inv_mul_cancel {a : K} (ha : a ≠ 𝟎) : (a⁻¹) ⊗ a = 𝟏 := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem div_mul_cancel {a b : K} (hb : b ≠ 𝟎) : (a ⊘ b) ⊗ b = a := by
  unfold div
  rw [F.mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ 𝟎) : (a ⊗ b) ⊘ b = a := by
  unfold div
  rw [F.mul_assoc, F.mul_inv_cancel b hb, mul_one]

theorem le_of_lt {a b : K} (h : a ≺ b) : a ≼ b :=
  (F.lt_iff_le_not_le a b).mp h |>.1

theorem not_le_of_lt {a b : K} (h : a ≺ b) : ¬ (b ≼ a) :=
  (F.lt_iff_le_not_le a b).mp h |>.2

theorem lt_irrefl (a : K) : ¬ (a ≺ a) := fun h =>
  not_le_of_lt h (F.le_refl a)

theorem ne_of_lt {a b : K} (h : a ≺ b) : a ≠ b := fun heq => by
  subst heq
  exact lt_irrefl a h

theorem ne_of_gt {a b : K} (h : b ≺ a) : a ≠ b := fun heq =>
  ne_of_lt h heq.symm

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.le_trans a b c h1 (le_of_lt h2), fun hca => ?_⟩
  exact not_le_of_lt h2 (F.le_trans c a b hca h1)

theorem lt_of_lt_of_le {a b c : K} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.le_trans a b c (le_of_lt h1) h2, fun hca => ?_⟩
  exact not_le_of_lt h1 (F.le_trans b c a h2 hca)

theorem lt_trans {a b c : K} (h1 : a ≺ b) (h2 : b ≺ c) : a ≺ c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem not_lt_of_le {a b : K} (h : a ≼ b) : ¬ (b ≺ a) := fun hba =>
  not_le_of_lt hba h

theorem le_of_not_lt {a b : K} (h : ¬ (b ≺ a)) : a ≼ b := by
  cases F.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases hab : a ≼ b
    · exact hab
    · exfalso; exact h ((F.lt_iff_le_not_le b a).mpr ⟨hba, hab⟩)

theorem lt_of_not_le {a b : K} (h : ¬ (b ≼ a)) : a ≺ b := by
  cases F.le_total a b with
  | inl hab => exact (F.lt_iff_le_not_le a b).mpr ⟨hab, h⟩
  | inr hba => exact absurd hba h

theorem add_le_add_right {a b : K} (h : a ≼ b) (c : K) : a ⊞ c ≼ b ⊞ c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b h c

theorem add_le_add {a b c d : K} (h1 : a ≼ b) (h2 : c ≼ d) : a ⊞ c ≼ b ⊞ d :=
  F.le_trans _ (b ⊞ c) _ (add_le_add_right h1 c) (F.add_le_add_left c d h2 b)

theorem add_lt_add_left {a b : K} (h : a ≺ b) (c : K) : c ⊞ a ≺ c ⊞ b := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.add_le_add_left a b (le_of_lt h) c, fun hcb => ?_⟩
  have hba := F.add_le_add_left _ _ hcb (⊖ c)
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at hba
  exact not_le_of_lt h hba

theorem add_lt_add_right {a b : K} (h : a ≺ b) (c : K) : a ⊞ c ≺ b ⊞ c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add_of_le_of_lt {a b c d : K} (h1 : a ≼ b) (h2 : c ≺ d) :
    a ⊞ c ≺ b ⊞ d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : K} (h1 : a ≺ b) (h2 : c ≼ d) :
    a ⊞ c ≺ b ⊞ d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (F.add_le_add_left c d h2 b)

theorem sub_nonneg_of_le {a b : K} (h : a ≼ b) : 𝟎 ≼ b ⊖ᵇ a := by
  have h1 := add_le_add_right h (⊖ a)
  rw [add_right_neg] at h1
  exact h1

theorem sub_pos_of_lt {a b : K} (h : a ≺ b) : 𝟎 ≺ b ⊖ᵇ a := by
  have h1 := add_lt_add_right h (⊖ a)
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : 𝟎 ≼ b ⊖ᵇ a) : a ≼ b := by
  have h1 := add_le_add_right h a
  rw [F.zero_add, sub_add_cancel] at h1
  exact h1

theorem lt_of_sub_pos {a b : K} (h : 𝟎 ≺ b ⊖ᵇ a) : a ≺ b := by
  have h1 := add_lt_add_right h a
  rw [F.zero_add, sub_add_cancel] at h1
  exact h1

theorem le_sub_iff_add_le {a b c : K} : a ≼ b ⊖ᵇ c ↔ a ⊞ c ≼ b := by
  constructor
  · intro h
    have h1 := add_le_add_right h c
    rwa [sub_add_cancel] at h1
  · intro h
    have h1 := add_le_add_right h (⊖ c)
    rwa [F.add_assoc, add_right_neg, add_zero] at h1

theorem sub_le_iff_le_add {a b c : K} : a ⊖ᵇ c ≼ b ↔ a ≼ b ⊞ c := by
  constructor
  · intro h
    have h1 := add_le_add_right h c
    rwa [sub_add_cancel] at h1
  · intro h
    have h1 := add_le_add_right h (⊖ c)
    rwa [F.add_assoc, add_right_neg, add_zero] at h1

theorem neg_nonneg_of_nonpos {a : K} (h : a ≼ 𝟎) : 𝟎 ≼ ⊖ a := by
  have h1 := add_le_add_right h (⊖ a)
  rw [add_right_neg, F.zero_add] at h1
  exact h1

theorem sq_nonneg (a : K) : 𝟎 ≼ a ⊗ a := by
  cases F.le_total 𝟎 a with
  | inl ha => exact F.mul_nonneg a a ha ha
  | inr ha =>
    have hna : 𝟎 ≼ ⊖ a := neg_nonneg_of_nonpos ha
    have hsq := F.mul_nonneg (⊖ a) (⊖ a) hna hna
    rwa [neg_mul_neg] at hsq

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≼ b) (hc : 𝟎 ≼ c) :
    c ⊗ a ≼ c ⊗ b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact F.mul_nonneg c (b ⊖ᵇ a) hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≼ b) (hc : 𝟎 ≼ c) :
    a ⊗ c ≼ b ⊗ c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : K} (ha : 𝟎 ≺ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ a ⊗ b := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.mul_nonneg a b (le_of_lt ha) (le_of_lt hb), fun hle => ?_⟩
  have heq : a ⊗ b = 𝟎 := F.le_antisymm _ _ hle (F.mul_nonneg a b (le_of_lt ha) (le_of_lt hb))
  have h1 : (a⁻¹) ⊗ (a ⊗ b) = (a⁻¹) ⊗ 𝟎 := congrArg (F.mul (a⁻¹)) heq
  rw [← F.mul_assoc, inv_mul_cancel (ne_of_gt ha), F.one_mul, mul_zero] at h1
  exact ne_of_gt hb h1

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a ≺ b) (hc : 𝟎 ≺ c) :
    c ⊗ a ≺ c ⊗ b := by
  apply lt_of_sub_pos
  rw [← mul_sub]
  exact mul_pos hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a ≺ b) (hc : 𝟎 ≺ c) :
    a ⊗ c ≺ b ⊗ c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem le_of_mul_le_mul_left {a b c : K} (h : c ⊗ a ≼ c ⊗ b) (hc : 𝟎 ≺ c) :
    a ≼ b := by
  apply le_of_not_lt
  intro hba
  exact not_lt_of_le h (mul_lt_mul_of_pos_left hba hc)

theorem le_of_mul_le_mul_right {a b c : K} (h : a ⊗ c ≼ b ⊗ c) (hc : 𝟎 ≺ c) :
    a ≼ b := by
  rw [F.mul_comm a c, F.mul_comm b c] at h
  exact le_of_mul_le_mul_left h hc

theorem inv_pos {a : K} (ha : 𝟎 ≺ a) : 𝟎 ≺ a⁻¹ := by
  apply lt_of_not_le
  intro hle
  have h1 : a ⊗ (a⁻¹) ≼ a ⊗ 𝟎 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
  rw [F.mul_inv_cancel a (ne_of_gt ha), mul_zero] at h1
  exact not_le_of_lt F.zero_lt_one h1

theorem div_pos {a b : K} (ha : 𝟎 ≺ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ a ⊘ b :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : K} (ha : 𝟎 ≼ a) (hb : 𝟎 ≺ b) : 𝟎 ≼ a ⊘ b :=
  F.mul_nonneg a (b⁻¹) ha (le_of_lt (inv_pos hb))

theorem inv_le_inv_of_le {a b : K} (ha : 𝟎 ≺ a) (hab : a ≼ b) : b⁻¹ ≼ a⁻¹ := by
  have hb : 𝟎 ≺ b := lt_of_lt_of_le ha hab
  apply le_of_mul_le_mul_left (c := a) _ ha
  apply le_of_mul_le_mul_right (c := b) _ hb
  calc (a ⊗ (b⁻¹)) ⊗ b = a ⊗ ((b⁻¹) ⊗ b) := F.mul_assoc _ _ _
    _ = a ⊗ 𝟏 := by rw [inv_mul_cancel (ne_of_gt hb)]
    _ = a := mul_one a
    _ ≼ b := hab
    _ = 𝟏 ⊗ b := (F.one_mul b).symm
    _ = (a ⊗ (a⁻¹)) ⊗ b := by rw [F.mul_inv_cancel a (ne_of_gt ha)]

theorem div_le_div_of_nonneg_left {a b c : K} (ha : 𝟎 ≼ a) (hb : 𝟎 ≺ b) (hbc : b ≼ c) :
    a ⊘ c ≼ a ⊘ b :=
  mul_le_mul_of_nonneg_left (inv_le_inv_of_le hb hbc) ha

theorem div_le_div_of_pos_right {a b c : K} (hab : a ≼ b) (hc : 𝟎 ≺ c) :
    a ⊘ c ≼ b ⊘ c :=
  mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hc))

theorem add_div (a b c : K) : (a ⊞ b) ⊘ c = (a ⊘ c) ⊞ (b ⊘ c) :=
  right_distrib a b (c⁻¹)

theorem two_pos : 𝟎 ≺ (two : K) := by
  unfold two
  have h1 := add_lt_add_left (F.zero_lt_one (K := K)) 𝟏
  rw [add_zero] at h1
  exact lt_trans F.zero_lt_one h1

theorem two_mul (a : K) : two ⊗ a = a ⊞ a := by
  unfold two
  rw [right_distrib, F.one_mul]

theorem le_of_sq_le_sq {a b : K} (_ha : 𝟎 ≼ a) (hb : 𝟎 ≼ b) (h : a ⊗ a ≼ b ⊗ b) :
    a ≼ b := by
  apply le_of_not_lt
  intro hba
  have h1 : b ⊗ b ≼ a ⊗ b := mul_le_mul_of_nonneg_right (le_of_lt hba) hb
  have h2 : a ⊗ b ≺ a ⊗ a := mul_lt_mul_of_pos_left hba (lt_of_le_of_lt hb hba)
  exact not_lt_of_le h (lt_of_le_of_lt h1 h2)

theorem lt_of_sq_lt_sq {a b : K} (ha : 𝟎 ≼ a) (hb : 𝟎 ≼ b) (h : a ⊗ a ≺ b ⊗ b) :
    a ≺ b := by
  apply lt_of_not_le
  intro hba
  have h1 : b ⊗ b ≼ a ⊗ b := mul_le_mul_of_nonneg_right hba hb
  have h2 : a ⊗ b ≼ a ⊗ a := mul_le_mul_of_nonneg_left hba ha
  exact not_le_of_lt h (F.le_trans _ _ _ h1 h2)

/-- Pointwise Young inequality with parameter β > 0:
    `2 * a * b ≤ (a^2 / β) + β * b^2`, proved from `(a - β * b)^2 ≥ 0`. -/
theorem young_ineq {a b β : K} (hβ : 𝟎 ≺ β) :
    (two ⊗ a) ⊗ b ≼ ((a ⊗ a) ⊘ β) ⊞ (β ⊗ (b ⊗ b)) := by
  have hsq : 𝟎 ≼ (a ⊖ᵇ (β ⊗ b)) ⊗ (a ⊖ᵇ (β ⊗ b)) := sq_nonneg _
  have hexp : (a ⊖ᵇ (β ⊗ b)) ⊗ (a ⊖ᵇ (β ⊗ b)) =
      ((a ⊗ a) ⊞ ((β ⊗ β) ⊗ (b ⊗ b))) ⊖ᵇ (β ⊗ ((two ⊗ a) ⊗ b)) := by
    have h1 : (a ⊖ᵇ (β ⊗ b)) ⊗ (a ⊖ᵇ (β ⊗ b)) =
        (a ⊗ a) ⊖ᵇ (a ⊗ (β ⊗ b)) ⊖ᵇ ((β ⊗ b) ⊗ a) ⊞ ((β ⊗ b) ⊗ (β ⊗ b)) := by
      unfold sub
      rw [right_distrib, F.left_distrib, F.left_distrib, mul_neg, neg_mul, neg_mul_neg]
      rw [← F.add_assoc]
    have h2 : a ⊗ (β ⊗ b) = β ⊗ (a ⊗ b) := by
      rw [← F.mul_assoc, F.mul_comm a β, F.mul_assoc]
    have h3 : (β ⊗ b) ⊗ a = β ⊗ (a ⊗ b) := by
      rw [F.mul_assoc, F.mul_comm b a]
    have h4 : (β ⊗ b) ⊗ (β ⊗ b) = (β ⊗ β) ⊗ (b ⊗ b) := by
      calc (β ⊗ b) ⊗ (β ⊗ b)
          = β ⊗ (b ⊗ (β ⊗ b)) := F.mul_assoc _ _ _
        _ = β ⊗ ((b ⊗ β) ⊗ b) := by rw [← F.mul_assoc b β b]
        _ = β ⊗ ((β ⊗ b) ⊗ b) := by rw [F.mul_comm b β]
        _ = β ⊗ (β ⊗ (b ⊗ b)) := by rw [F.mul_assoc β b b]
        _ = (β ⊗ β) ⊗ (b ⊗ b) := (F.mul_assoc _ _ _).symm
    have h5 : β ⊗ ((two ⊗ a) ⊗ b) = (β ⊗ (a ⊗ b)) ⊞ (β ⊗ (a ⊗ b)) := by
      rw [two_mul, right_distrib, F.left_distrib]
    rw [h1, h2, h3, h4, h5]
    unfold sub
    rw [neg_add]
    calc ((a ⊗ a) ⊞ (⊖ (β ⊗ (a ⊗ b)))) ⊞ (⊖ (β ⊗ (a ⊗ b))) ⊞ ((β ⊗ β) ⊗ (b ⊗ b))
        = (a ⊗ a) ⊞ ((⊖ (β ⊗ (a ⊗ b))) ⊞ (⊖ (β ⊗ (a ⊗ b)))) ⊞ ((β ⊗ β) ⊗ (b ⊗ b)) := by
            rw [F.add_assoc (a ⊗ a)]
      _ = (a ⊗ a) ⊞ (((⊖ (β ⊗ (a ⊗ b))) ⊞ (⊖ (β ⊗ (a ⊗ b)))) ⊞ ((β ⊗ β) ⊗ (b ⊗ b))) :=
            F.add_assoc _ _ _
      _ = (a ⊗ a) ⊞ (((β ⊗ β) ⊗ (b ⊗ b)) ⊞ ((⊖ (β ⊗ (a ⊗ b))) ⊞ (⊖ (β ⊗ (a ⊗ b))))) := by
            rw [F.add_comm ((⊖ (β ⊗ (a ⊗ b))) ⊞ (⊖ (β ⊗ (a ⊗ b))))]
      _ = ((a ⊗ a) ⊞ ((β ⊗ β) ⊗ (b ⊗ b))) ⊞ ((⊖ (β ⊗ (a ⊗ b))) ⊞ (⊖ (β ⊗ (a ⊗ b)))) :=
            (F.add_assoc _ _ _).symm
  rw [hexp] at hsq
  have hle : β ⊗ ((two ⊗ a) ⊗ b) ≼ (a ⊗ a) ⊞ ((β ⊗ β) ⊗ (b ⊗ b)) := le_of_sub_nonneg hsq
  have hdiv := div_le_div_of_pos_right hle hβ
  have hlhs : (β ⊗ ((two ⊗ a) ⊗ b)) ⊘ β = (two ⊗ a) ⊗ b := by
    rw [F.mul_comm β, mul_div_cancel (ne_of_gt hβ)]
  have hrhs : ((a ⊗ a) ⊞ ((β ⊗ β) ⊗ (b ⊗ b))) ⊘ β = ((a ⊗ a) ⊘ β) ⊞ (β ⊗ (b ⊗ b)) := by
    rw [add_div]
    congr 1
    calc ((β ⊗ β) ⊗ (b ⊗ b)) ⊘ β
        = ((β ⊗ (b ⊗ b)) ⊗ β) ⊘ β := by
            congr 1
            rw [F.mul_assoc β (b ⊗ b) β, F.mul_comm (b ⊗ b) β, ← F.mul_assoc β β (b ⊗ b)]
      _ = β ⊗ (b ⊗ b) := mul_div_cancel (ne_of_gt hβ)
  rwa [hlhs, hrhs] at hdiv

/-! ## Section 2: Damped Navier–Stokes / Stokes / Fractional NS Framework -/

/-- Exact energy-inequality data for a weak solution of the damped Navier–Stokes
    equation (eq. (1.7) / (2.1)), damped Stokes equation (eq. (6.1) / (6.2)),
    or fractional damped Navier–Stokes equation (eq. (1.10) / (7.1))
    in Chamorro–Jarrín (arXiv:2304.03134). -/
structure DampedNSData (K : Type u) [LinearOrderedField K] where
  nu : K
  beta : K
  ell0 : K
  E0 : K          -- ‖u₀‖²_{L²}
  f2 : K          -- ‖f‖_{L²}
  U : K           -- characteristic velocity (eq. (1.3))
  F : K           -- averaged external force F = ‖f‖_{L²} / ℓ₀^{3/2} (eq. (3.4))
  nu_pos : 𝟎 ≺ nu
  beta_pos : 𝟎 ≺ beta
  ell0_pos : 𝟎 ≺ ell0
  E0_nonneg : 𝟎 ≼ E0
  f2_nonneg : 𝟎 ≼ f2
  U_nonneg : 𝟎 ≼ U
  F_nonneg : 𝟎 ≼ F
  F_sq_def : F ⊗ F = (f2 ⊗ f2) ⊘ (ell0 ⊗ ell0 ⊗ ell0)
  e : K → K       -- ‖u(T)‖²_{L²}
  D : K → K       -- ∫₀ᵀ ‖u(s)‖²_{Ḣ¹} ds  (or Ḣ^{α/2} in Section 7)
  M : K → K       -- ∫₀ᵀ ‖u(s)‖²_{L²} ds
  I : K → K       -- ∫₀ᵀ ⟨f, u(s)⟩_{L²} ds
  e_nonneg : ∀ T, 𝟎 ≺ T → 𝟎 ≼ e T
  D_nonneg : ∀ T, 𝟎 ≺ T → 𝟎 ≼ D T
  M_nonneg : ∀ T, 𝟎 ≺ T → 𝟎 ≼ M T
  /-- Energy inequality (2.1) / (6.2) / (7.1):
      ‖u(T)‖² + 2ν ∫₀ᵀ ‖u‖²_{Ḣ¹} + 2β ∫₀ᵀ ‖u‖²_{L²} ≤ ‖u₀‖² + 2 ∫₀ᵀ ⟨f, u⟩. -/
  energy_ineq : ∀ T, 𝟎 ≺ T →
    e T ⊞ ((two ⊗ nu) ⊗ D T) ⊞ ((two ⊗ beta) ⊗ M T) ≼ E0 ⊞ (two ⊗ I T)
  /-- Integrated Cauchy–Schwarz + Young bound (from `young_ineq`):
      2 ∫₀ᵀ ⟨f, u(s)⟩ ds ≤ (T / β) ‖f‖²_{L²} + β ∫₀ᵀ ‖u(s)‖²_{L²} ds. -/
  forcing_bound : ∀ T, 𝟎 ≺ T →
    two ⊗ I T ≼ ((T ⊘ beta) ⊗ (f2 ⊗ f2)) ⊞ (beta ⊗ M T)
  /-- Lower-witness property of U² = limsup_{T → +∞} (1/T) ∫₀ᵀ ‖u(s)‖²_{L²} ds / ℓ₀³. -/
  U_sq_limsup_witness : ∀ eps T0, 𝟎 ≺ eps → 𝟎 ≺ T0 →
    ∃ T, T0 ≼ T ∧ U ⊗ U ⊖ᵇ eps ≼ M T ⊘ (T ⊗ (ell0 ⊗ ell0 ⊗ ell0))

/-- Dimensionless Reynolds number Re = U ℓ₀ / ν (eq. (1.4)). -/
def Re (d : DampedNSData K) : K := (d.U ⊗ d.ell0) ⊘ d.nu

/-- Dimensionless Grashof number Gr = F ℓ₀³ / ν² (eq. (1.6) / (3.6)). -/
def Gr (d : DampedNSData K) : K :=
  (d.F ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0)) ⊘ (d.nu ⊗ d.nu)

/-! ## Section 3: Universal Energy Bound and Complete Disproofs -/

/-- Auxiliary finite-time bound: for every T > 0,
    β · (M(T) / (T ℓ₀³)) ≤ E₀ / (T ℓ₀³) + F² / β. -/
theorem finite_time_energy_bound (d : DampedNSData K) {T : K} (hT : 𝟎 ≺ T) :
    d.beta ⊗ (d.M T ⊘ (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))) ≼
      (d.E0 ⊘ (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))) ⊞ ((d.F ⊗ d.F) ⊘ d.beta) := by
  have hL3_pos : 𝟎 ≺ d.ell0 ⊗ d.ell0 ⊗ d.ell0 :=
    mul_pos (mul_pos d.ell0_pos d.ell0_pos) d.ell0_pos
  have hTL3_pos : 𝟎 ≺ T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0) := mul_pos hT hL3_pos
  -- Drop nonnegative e(T) and 2ν D(T)
  have hdrop : (two ⊗ d.beta) ⊗ d.M T ≼
      d.e T ⊞ ((two ⊗ d.nu) ⊗ d.D T) ⊞ ((two ⊗ d.beta) ⊗ d.M T) := by
    have h0 : 𝟎 ≼ d.e T ⊞ ((two ⊗ d.nu) ⊗ d.D T) := by
      have h1 : 𝟎 ≼ (two ⊗ d.nu) ⊗ d.D T :=
        F.mul_nonneg _ _ (le_of_lt (mul_pos two_pos d.nu_pos)) (d.D_nonneg T hT)
      have h2 := add_le_add (d.e_nonneg T hT) h1
      rwa [add_zero] at h2
    have h3 := add_le_add_right h0 ((two ⊗ d.beta) ⊗ d.M T)
    rwa [F.zero_add] at h3
  have h1 : (two ⊗ d.beta) ⊗ d.M T ≼
      d.E0 ⊞ (((T ⊘ d.beta) ⊗ (d.f2 ⊗ d.f2)) ⊞ (d.beta ⊗ d.M T)) :=
    F.le_trans _ _ _ (F.le_trans _ _ _ hdrop (d.energy_ineq T hT))
      (F.add_le_add_left _ _ (d.forcing_bound T hT) d.E0)
  -- Subtract β M(T) from both sides
  have hlhs_split : (two ⊗ d.beta) ⊗ d.M T = (d.beta ⊗ d.M T) ⊞ (d.beta ⊗ d.M T) := by
    rw [two_mul, right_distrib]
  rw [hlhs_split, ← F.add_assoc] at h1
  have h2 : d.beta ⊗ d.M T ≼ d.E0 ⊞ ((T ⊘ d.beta) ⊗ (d.f2 ⊗ d.f2)) := by
    have hsub := add_le_add_right h1 (⊖ (d.beta ⊗ d.M T))
    rwa [F.add_assoc, add_right_neg, add_zero, F.add_assoc, add_right_neg, add_zero] at hsub
  -- Divide by T ℓ₀³ > 0
  have h3 := div_le_div_of_pos_right h2 hTL3_pos
  have hlhs_eq : (d.beta ⊗ d.M T) ⊘ (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0)) =
      d.beta ⊗ (d.M T ⊘ (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))) := by
    unfold div
    exact F.mul_assoc _ _ _
  have hrhs_eq : (d.E0 ⊞ ((T ⊘ d.beta) ⊗ (d.f2 ⊗ d.f2))) ⊘ (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0)) =
      (d.E0 ⊘ (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))) ⊞ ((d.F ⊗ d.F) ⊘ d.beta) := by
    rw [add_div]
    congr 1
    -- Show ((T / β) * f2²) / (T * ℓ₀³) = F² / β
    apply mul_left_cancel_of_pos_aux (c := T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0)) hTL3_pos
    rw [F.mul_comm (T ⊗ _), div_mul_cancel (ne_of_gt hTL3_pos), d.F_sq_def]
    unfold div
    symm
    calc (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0)) ⊗
            (((d.f2 ⊗ d.f2) ⊗ ((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹)) ⊗ (d.beta⁻¹))
        = (T ⊗ (d.beta⁻¹)) ⊗
            ((d.ell0 ⊗ d.ell0 ⊗ d.ell0) ⊗
              ((d.f2 ⊗ d.f2) ⊗ ((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹))) := by
            rw [F.mul_assoc T (d.ell0 ⊗ d.ell0 ⊗ d.ell0)]
            rw [F.mul_comm ((d.f2 ⊗ d.f2) ⊗ ((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹)) (d.beta⁻¹)]
            rw [← F.mul_assoc (d.ell0 ⊗ d.ell0 ⊗ d.ell0) (d.beta⁻¹)]
            rw [F.mul_comm (d.ell0 ⊗ d.ell0 ⊗ d.ell0) (d.beta⁻¹)]
            rw [F.mul_assoc (d.beta⁻¹), ← F.mul_assoc T (d.beta⁻¹)]
      _ = (T ⊗ (d.beta⁻¹)) ⊗ (d.f2 ⊗ d.f2) := by
            congr 1
            rw [F.mul_comm (d.f2 ⊗ d.f2), ← F.mul_assoc,
                F.mul_inv_cancel _ (ne_of_gt hL3_pos), F.one_mul]
  rwa [hlhs_eq, hrhs_eq] at h3
where
  mul_left_cancel_of_pos_aux {c x y : K} (hc : 𝟎 ≺ c) (h : c ⊗ x = c ⊗ y) : x = y := by
    have h1 := congrArg (F.mul (c⁻¹)) h
    rwa [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel (ne_of_gt hc),
         F.one_mul, F.one_mul] at h1

/-- **Theorem 1 (Universal Energy-Inequality Bound).**
    For every weak solution of the damped Navier–Stokes, damped Stokes, or
    fractional damped Navier–Stokes equations satisfying the energy inequality
    (2.1) / (6.2) / (7.1), we have unconditionally:
      β · U ≤ F. -/
theorem energy_implies_beta_U_le_F (d : DampedNSData K) :
    d.beta ⊗ d.U ≼ d.F := by
  -- First prove β * U² ≤ F² / β
  have hU2 : d.beta ⊗ (d.U ⊗ d.U) ≼ (d.F ⊗ d.F) ⊘ d.beta := by
    apply le_of_not_lt
    intro hlt
    -- Let δ = β U² - F² / β > 0, and eps = δ / (2 β) > 0
    let delta := (d.beta ⊗ (d.U ⊗ d.U)) ⊖ᵇ ((d.F ⊗ d.F) ⊘ d.beta)
    have hdelta : 𝟎 ≺ delta := sub_pos_of_lt hlt
    let eps := delta ⊘ (two ⊗ d.beta)
    have h2b_pos : 𝟎 ≺ two ⊗ d.beta := mul_pos two_pos d.beta_pos
    have heps : 𝟎 ≺ eps := div_pos hdelta h2b_pos
    have hL3_pos : 𝟎 ≺ d.ell0 ⊗ d.ell0 ⊗ d.ell0 :=
      mul_pos (mul_pos d.ell0_pos d.ell0_pos) d.ell0_pos
    -- Choose T0 = (E0 / ℓ₀³ + 1) / (β * eps) > 0 so E0 / (T0 ℓ₀³) < β * eps
    let C := d.E0 ⊘ (d.ell0 ⊗ d.ell0 ⊗ d.ell0)
    have hC_nonneg : 𝟎 ≼ C := div_nonneg d.E0_nonneg hL3_pos
    have hC1_pos : 𝟎 ≺ C ⊞ 𝟏 := add_lt_add_of_le_of_lt hC_nonneg F.zero_lt_one |> fun h => by
      rwa [F.zero_add] at h
    have hbe_pos : 𝟎 ≺ d.beta ⊗ eps := mul_pos d.beta_pos heps
    let T0 := (C ⊞ 𝟏) ⊘ (d.beta ⊗ eps)
    have hT0_pos : 𝟎 ≺ T0 := div_pos hC1_pos hbe_pos
    obtain ⟨T, hT0T, hU_wit⟩ := d.U_sq_limsup_witness eps T0 heps hT0_pos
    have hT_pos : 𝟎 ≺ T := lt_of_lt_of_le hT0_pos hT0T
    have hfin := finite_time_energy_bound d hT_pos
    -- Combine: β (U² - eps) ≤ β M(T)/(T ℓ₀³) ≤ E0/(T ℓ₀³) + F²/β
    have hstep1 : d.beta ⊗ (d.U ⊗ d.U ⊖ᵇ eps) ≼
        (d.E0 ⊘ (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))) ⊞ ((d.F ⊗ d.F) ⊘ d.beta) :=
      F.le_trans _ _ _ (mul_le_mul_of_nonneg_left hU_wit (le_of_lt d.beta_pos)) hfin
    -- Bound E0 / (T ℓ₀³) = C / T ≤ C / T0 < β * eps
    have hCT_eq : d.E0 ⊘ (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0)) = C ⊘ T := by
      unfold C div
      have hinv : (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))⁻¹ =
          ((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹) ⊗ (T⁻¹) := by
        have hmul : (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0)) ⊗
            (((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹) ⊗ (T⁻¹)) = 𝟏 := by
          calc (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0)) ⊗ (((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹) ⊗ (T⁻¹))
              = T ⊗ (((d.ell0 ⊗ d.ell0 ⊗ d.ell0) ⊗ ((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹)) ⊗ (T⁻¹)) := by
                  rw [F.mul_assoc T, F.mul_assoc (d.ell0 ⊗ d.ell0 ⊗ d.ell0)]
            _ = T ⊗ (𝟏 ⊗ (T⁻¹)) := by rw [F.mul_inv_cancel _ (ne_of_gt hL3_pos)]
            _ = T ⊗ (T⁻¹) := by rw [F.one_mul]
            _ = 𝟏 := F.mul_inv_cancel T (ne_of_gt hT_pos)
        have hTL3_ne : T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0) ≠ 𝟎 := ne_of_gt (mul_pos hT_pos hL3_pos)
        calc (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))⁻¹
            = ((T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))⁻¹) ⊗ 𝟏 := (mul_one _).symm
          _ = ((T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))⁻¹) ⊗
                ((T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0)) ⊗ (((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹) ⊗ (T⁻¹))) := by
                rw [hmul]
          _ = (((T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))⁻¹) ⊗ (T ⊗ (d.ell0 ⊗ d.ell0 ⊗ d.ell0))) ⊗
                (((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹) ⊗ (T⁻¹)) := (F.mul_assoc _ _ _).symm
          _ = 𝟏 ⊗ (((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹) ⊗ (T⁻¹)) := by rw [inv_mul_cancel hTL3_ne]
          _ = ((d.ell0 ⊗ d.ell0 ⊗ d.ell0)⁻¹) ⊗ (T⁻¹) := F.one_mul _
      rw [hinv, ← F.mul_assoc]
    have hCT_le : C ⊘ T ≼ C ⊘ T0 := div_le_div_of_nonneg_left hC_nonneg hT0_pos hT0T
    have hCT0_lt : C ⊘ T0 ≺ d.beta ⊗ eps := by
      -- C < C + 1 = T0 * (β * eps), so C / T0 < β * eps
      have hC_lt : C ≺ C ⊞ 𝟏 := by
        have h := add_lt_add_left (F.zero_lt_one (K := K)) C
        rwa [add_zero] at h
      have hT0_mul : T0 ⊗ (d.beta ⊗ eps) = C ⊞ 𝟏 :=
        div_mul_cancel (ne_of_gt hbe_pos)
      rw [← hT0_mul] at hC_lt
      have hdiv_lt := mul_lt_mul_of_pos_right hC_lt (inv_pos hT0_pos)
      have hsimp : (T0 ⊗ (d.beta ⊗ eps)) ⊗ (T0⁻¹) = d.beta ⊗ eps := by
        rw [F.mul_comm T0, F.mul_assoc, F.mul_inv_cancel T0 (ne_of_gt hT0_pos), mul_one]
      rwa [hsimp] at hdiv_lt
    have hstrict : d.beta ⊗ (d.U ⊗ d.U ⊖ᵇ eps) ≺
        (d.beta ⊗ eps) ⊞ ((d.F ⊗ d.F) ⊘ d.beta) := by
      rw [hCT_eq] at hstep1
      exact lt_of_le_of_lt hstep1 (add_lt_add_right (lt_of_le_of_lt hCT_le hCT0_lt) _)
    -- Rearrange: β U² - β eps < β eps + F²/β  ⟹  delta < 2 β eps = delta
    rw [mul_sub] at hstrict
    have hstrict2 := add_lt_add_right hstrict (d.beta ⊗ eps)
    rw [sub_add_cancel] at hstrict2
    have hrhs2 : ((d.beta ⊗ eps) ⊞ ((d.F ⊗ d.F) ⊘ d.beta)) ⊞ (d.beta ⊗ eps) =
        ((d.F ⊗ d.F) ⊘ d.beta) ⊞ ((two ⊗ d.beta) ⊗ eps) := by
      rw [F.add_comm (d.beta ⊗ eps) ((d.F ⊗ d.F) ⊘ d.beta), F.add_assoc,
          ← two_mul (d.beta ⊗ eps), F.mul_assoc]
    rw [hrhs2] at hstrict2
    have h2be : (two ⊗ d.beta) ⊗ eps = delta := by
      unfold eps
      rw [F.mul_comm (two ⊗ d.beta), div_mul_cancel (ne_of_gt h2b_pos)]
    rw [h2be] at hstrict2
    have hrhs3 : ((d.F ⊗ d.F) ⊘ d.beta) ⊞ delta = d.beta ⊗ (d.U ⊗ d.U) := by
      unfold delta
      rw [F.add_comm, sub_add_cancel]
    rw [hrhs3] at hstrict2
    exact lt_irrefl _ hstrict2
  -- Multiply β U² ≤ F² / β by β > 0 to get (β U)² ≤ F²
  have hsq : (d.beta ⊗ d.U) ⊗ (d.beta ⊗ d.U) ≼ d.F ⊗ d.F := by
    have h1 := mul_le_mul_of_nonneg_right hU2 (le_of_lt d.beta_pos)
    rw [div_mul_cancel (ne_of_gt d.beta_pos)] at h1
    have hlhs : (d.beta ⊗ (d.U ⊗ d.U)) ⊗ d.beta = (d.beta ⊗ d.U) ⊗ (d.beta ⊗ d.U) := by
      calc (d.beta ⊗ (d.U ⊗ d.U)) ⊗ d.beta
          = d.beta ⊗ ((d.U ⊗ d.U) ⊗ d.beta) := F.mul_assoc _ _ _
        _ = d.beta ⊗ (d.U ⊗ (d.U ⊗ d.beta)) := by rw [F.mul_assoc d.U d.U d.beta]
        _ = d.beta ⊗ (d.U ⊗ (d.beta ⊗ d.U)) := by rw [F.mul_comm d.U d.beta]
        _ = (d.beta ⊗ d.U) ⊗ (d.beta ⊗ d.U) := (F.mul_assoc _ _ _).symm
    rwa [hlhs] at h1
  exact le_of_sq_le_sq (F.mul_nonneg _ _ (le_of_lt d.beta_pos) d.U_nonneg) d.F_nonneg hsq

/-- **Theorem 2 (Appendix C Unconditional Bound: Re ≤ Gr).**
    Under the Appendix C damping parameter β = ν / ℓ₀² (eq. (C.1)),
    every weak solution satisfies Re ≤ Gr. -/
theorem damping2_Re_le_Gr (d : DampedNSData K)
    (hbeta : d.beta = d.nu ⊘ (d.ell0 ⊗ d.ell0)) :
    Re d ≼ Gr d := by
  have h := energy_implies_beta_U_le_F d
  rw [hbeta] at h
  have hL3_pos : 𝟎 ≺ d.ell0 ⊗ d.ell0 ⊗ d.ell0 :=
    mul_pos (mul_pos d.ell0_pos d.ell0_pos) d.ell0_pos
  have hnu2_pos : 𝟎 ≺ d.nu ⊗ d.nu := mul_pos d.nu_pos d.nu_pos
  have hfac_pos : 𝟎 ≺ (d.ell0 ⊗ d.ell0 ⊗ d.ell0) ⊘ (d.nu ⊗ d.nu) :=
    div_pos hL3_pos hnu2_pos
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hfac_pos)
  have hlhs : ((d.nu ⊘ (d.ell0 ⊗ d.ell0)) ⊗ d.U) ⊗
      ((d.ell0 ⊗ d.ell0 ⊗ d.ell0) ⊘ (d.nu ⊗ d.nu)) = Re d := by
    unfold Re div
    have hL2_ne : d.ell0 ⊗ d.ell0 ≠ 𝟎 := ne_of_gt (mul_pos d.ell0_pos d.ell0_pos)
    have hnu_ne : d.nu ≠ 𝟎 := ne_of_gt d.nu_pos
    have hnu2_inv : (d.nu ⊗ d.nu)⁻¹ = (d.nu⁻¹) ⊗ (d.nu⁻¹) := by
      have hm : (d.nu ⊗ d.nu) ⊗ ((d.nu⁻¹) ⊗ (d.nu⁻¹)) = 𝟏 := by
        calc (d.nu ⊗ d.nu) ⊗ ((d.nu⁻¹) ⊗ (d.nu⁻¹))
            = d.nu ⊗ ((d.nu ⊗ (d.nu⁻¹)) ⊗ (d.nu⁻¹)) := by
                rw [F.mul_assoc d.nu, F.mul_assoc d.nu]
          _ = d.nu ⊗ (𝟏 ⊗ (d.nu⁻¹)) := by rw [F.mul_inv_cancel d.nu hnu_ne]
          _ = d.nu ⊗ (d.nu⁻¹) := by rw [F.one_mul]
          _ = 𝟏 := F.mul_inv_cancel d.nu hnu_ne
      calc (d.nu ⊗ d.nu)⁻¹
          = ((d.nu ⊗ d.nu)⁻¹) ⊗ 𝟏 := (mul_one _).symm
        _ = ((d.nu ⊗ d.nu)⁻¹) ⊗ ((d.nu ⊗ d.nu) ⊗ ((d.nu⁻¹) ⊗ (d.nu⁻¹))) := by rw [hm]
        _ = (((d.nu ⊗ d.nu)⁻¹) ⊗ (d.nu ⊗ d.nu)) ⊗ ((d.nu⁻¹) ⊗ (d.nu⁻¹)) := (F.mul_assoc _ _ _).symm
        _ = 𝟏 ⊗ ((d.nu⁻¹) ⊗ (d.nu⁻¹)) := by rw [inv_mul_cancel (ne_of_gt hnu2_pos)]
        _ = (d.nu⁻¹) ⊗ (d.nu⁻¹) := F.one_mul _
    rw [hnu2_inv]
    calc ((d.nu ⊗ ((d.ell0 ⊗ d.ell0)⁻¹)) ⊗ d.U) ⊗
            (((d.ell0 ⊗ d.ell0) ⊗ d.ell0) ⊗ ((d.nu⁻¹) ⊗ (d.nu⁻¹)))
        = (d.nu ⊗ (d.nu⁻¹)) ⊗
            ((((d.ell0 ⊗ d.ell0)⁻¹) ⊗ (d.ell0 ⊗ d.ell0)) ⊗
              ((d.U ⊗ d.ell0) ⊗ (d.nu⁻¹))) := by
            have hmid : (((d.ell0 ⊗ d.ell0)⁻¹) ⊗ d.U) ⊗
                (((d.ell0 ⊗ d.ell0) ⊗ d.ell0) ⊗ ((d.nu⁻¹) ⊗ (d.nu⁻¹))) =
                (d.nu⁻¹) ⊗
                  ((((d.ell0 ⊗ d.ell0)⁻¹) ⊗ (d.ell0 ⊗ d.ell0)) ⊗
                    ((d.U ⊗ d.ell0) ⊗ (d.nu⁻¹))) := by
              calc (((d.ell0 ⊗ d.ell0)⁻¹) ⊗ d.U) ⊗
                      (((d.ell0 ⊗ d.ell0) ⊗ d.ell0) ⊗ ((d.nu⁻¹) ⊗ (d.nu⁻¹)))
                  = (((d.ell0 ⊗ d.ell0)⁻¹) ⊗ ((d.ell0 ⊗ d.ell0) ⊗ d.ell0)) ⊗
                      (d.U ⊗ ((d.nu⁻¹) ⊗ (d.nu⁻¹))) := by
                        rw [F.mul_assoc ((d.ell0 ⊗ d.ell0)⁻¹) d.U]
                        rw [← F.mul_assoc d.U ((d.ell0 ⊗ d.ell0) ⊗ d.ell0)]
                        rw [F.mul_comm d.U ((d.ell0 ⊗ d.ell0) ⊗ d.ell0)]
                        rw [F.mul_assoc ((d.ell0 ⊗ d.ell0) ⊗ d.ell0) d.U]
                        rw [← F.mul_assoc ((d.ell0 ⊗ d.ell0)⁻¹)]
                _ = ((((d.ell0 ⊗ d.ell0)⁻¹) ⊗ (d.ell0 ⊗ d.ell0)) ⊗ d.ell0) ⊗
                      ((d.nu⁻¹) ⊗ (d.U ⊗ (d.nu⁻¹))) := by
                        rw [← F.mul_assoc ((d.ell0 ⊗ d.ell0)⁻¹) (d.ell0 ⊗ d.ell0) d.ell0]
                        congr 1
                        rw [← F.mul_assoc d.U (d.nu⁻¹), F.mul_comm d.U (d.nu⁻¹),
                            F.mul_assoc (d.nu⁻¹), F.mul_comm (d.nu⁻¹) d.U]
                _ = (d.nu⁻¹) ⊗
                      ((((d.ell0 ⊗ d.ell0)⁻¹) ⊗ (d.ell0 ⊗ d.ell0)) ⊗
                        ((d.U ⊗ d.ell0) ⊗ (d.nu⁻¹))) := by
                        rw [F.mul_comm (d.nu⁻¹) (d.U ⊗ (d.nu⁻¹))]
                        rw [← F.mul_assoc, F.mul_comm _ (d.nu⁻¹)]
                        congr 1
                        rw [F.mul_assoc (((d.ell0 ⊗ d.ell0)⁻¹) ⊗ (d.ell0 ⊗ d.ell0)) d.ell0]
                        congr 1
                        rw [← F.mul_assoc d.ell0 d.U (d.nu⁻¹), F.mul_comm d.ell0 d.U]
            rw [F.mul_assoc d.nu ((d.ell0 ⊗ d.ell0)⁻¹) d.U, F.mul_assoc d.nu, hmid, ← F.mul_assoc d.nu]
      _ = 𝟏 ⊗ (𝟏 ⊗ ((d.U ⊗ d.ell0) ⊗ (d.nu⁻¹))) := by
            rw [F.mul_inv_cancel d.nu hnu_ne, inv_mul_cancel hL2_ne]
      _ = (d.U ⊗ d.ell0) ⊗ (d.nu⁻¹) := by rw [F.one_mul, F.one_mul]
  have hrhs : d.F ⊗ ((d.ell0 ⊗ d.ell0 ⊗ d.ell0) ⊘ (d.nu ⊗ d.nu)) = Gr d := by
    unfold Gr div
    exact (F.mul_assoc _ _ _).symm
  rwa [hlhs, hrhs] at hmul

/-- **Theorem 3 (Complete Disproof of Appendix C Open Question: 2 Gr ≤ Re is Impossible).**
    Under β = ν / ℓ₀² and any nonzero external force (F > 0), we have Re < 2 Gr,
    so the technical hypothesis `2 Gr ≤ Re` of Theorem C.1 (Th_Kolmogorow_Law_Damping2)
    never holds for any solution. -/
theorem damping2_2Gr_le_Re_impossible (d : DampedNSData K)
    (hbeta : d.beta = d.nu ⊘ (d.ell0 ⊗ d.ell0))
    (hF : 𝟎 ≺ d.F) :
    Re d ≺ two ⊗ Gr d ∧ ¬ (two ⊗ Gr d ≼ Re d) := by
  have hReGr : Re d ≼ Gr d := damping2_Re_le_Gr d hbeta
  have hL3_pos : 𝟎 ≺ d.ell0 ⊗ d.ell0 ⊗ d.ell0 :=
    mul_pos (mul_pos d.ell0_pos d.ell0_pos) d.ell0_pos
  have hGr_pos : 𝟎 ≺ Gr d := by
    unfold Gr
    exact div_pos (mul_pos hF hL3_pos) (mul_pos d.nu_pos d.nu_pos)
  have hGr_lt : Gr d ≺ two ⊗ Gr d := by
    rw [two_mul]
    have h := add_lt_add_left hGr_pos (Gr d)
    rwa [add_zero] at h
  have hstrict : Re d ≺ two ⊗ Gr d := lt_of_le_of_lt hReGr hGr_lt
  exact ⟨hstrict, not_le_of_lt hstrict⟩

/-- **Theorem 4 (Main Setting β² = F³: Unconditional Upper Bound F U² ≤ 1).**
    Under the main damping choice β = F^{3/2} (formalized as β² = F³, eq. (3.5)),
    for every F > 0 we have F U² ≤ 1 (i.e., U ≤ F^{-1/2}). -/
theorem damping1_F_mul_U_sq_le_one (d : DampedNSData K)
    (hbeta : d.beta ⊗ d.beta = d.F ⊗ d.F ⊗ d.F)
    (hF : 𝟎 ≺ d.F) :
    d.F ⊗ (d.U ⊗ d.U) ≼ 𝟏 := by
  have h := energy_implies_beta_U_le_F d
  have hsq : (d.beta ⊗ d.U) ⊗ (d.beta ⊗ d.U) ≼ d.F ⊗ d.F := by
    have h1 := mul_le_mul_of_nonneg_right h (F.mul_nonneg _ _ (le_of_lt d.beta_pos) d.U_nonneg)
    have h2 := mul_le_mul_of_nonneg_left h d.F_nonneg
    exact F.le_trans _ _ _ h1 h2
  have hlhs : (d.beta ⊗ d.U) ⊗ (d.beta ⊗ d.U) = (d.F ⊗ d.F) ⊗ (d.F ⊗ (d.U ⊗ d.U)) := by
    calc (d.beta ⊗ d.U) ⊗ (d.beta ⊗ d.U)
        = (d.beta ⊗ d.beta) ⊗ (d.U ⊗ d.U) := by
            rw [F.mul_assoc d.beta, ← F.mul_assoc d.U d.beta, F.mul_comm d.U d.beta,
                F.mul_assoc d.beta d.U, ← F.mul_assoc d.beta d.beta]
      _ = ((d.F ⊗ d.F) ⊗ d.F) ⊗ (d.U ⊗ d.U) := by rw [hbeta]
      _ = (d.F ⊗ d.F) ⊗ (d.F ⊗ (d.U ⊗ d.U)) := F.mul_assoc _ _ _
  rw [hlhs] at hsq
  have hsq2 : (d.F ⊗ d.F) ⊗ (d.F ⊗ (d.U ⊗ d.U)) ≼ (d.F ⊗ d.F) ⊗ 𝟏 := by
    rwa [mul_one]
  exact le_of_mul_le_mul_left hsq2 (mul_pos hF hF)

/-- **Theorem 5 (Impossibility of Standing Hypothesis U > 1 when β² = F³ and F ≥ 1).**
    Directly contradicts eq. (2.10) and eq. (7.3) in Sections 3, 5, 6, and 7. -/
theorem damping1_U_gt_one_impossible (d : DampedNSData K)
    (hbeta : d.beta ⊗ d.beta = d.F ⊗ d.F ⊗ d.F)
    (hF1 : 𝟏 ≼ d.F) :
    d.U ≼ 𝟏 ∧ ¬ (𝟏 ≺ d.U) := by
  have hF_pos : 𝟎 ≺ d.F := lt_of_lt_of_le F.zero_lt_one hF1
  have hFU2 : d.F ⊗ (d.U ⊗ d.U) ≼ 𝟏 := damping1_F_mul_U_sq_le_one d hbeta hF_pos
  have hU2_le_FU2 : d.U ⊗ d.U ≼ d.F ⊗ (d.U ⊗ d.U) := by
    have h := mul_le_mul_of_nonneg_right hF1 (sq_nonneg d.U)
    rwa [F.one_mul] at h
  have hU2_le_one : d.U ⊗ d.U ≼ 𝟏 ⊗ 𝟏 := by
    rw [mul_one]
    exact F.le_trans _ _ _ hU2_le_FU2 hFU2
  have hU_le : d.U ≼ 𝟏 := le_of_sq_le_sq d.U_nonneg (le_of_lt F.zero_lt_one) hU2_le_one
  exact ⟨hU_le, not_lt_of_le hU_le⟩

/-- **Theorem 6 (Disproof of Lemma 1 / eq. (4.1), Section 5 eq. (5.4), and Lemma 2 / eq. (7.9)).**
    When β² = F³ and F > 1, every solution satisfies U ≤ 1 < F, so `F ≤ U` is false. -/
theorem damping1_lemma1_false (d : DampedNSData K)
    (hbeta : d.beta ⊗ d.beta = d.F ⊗ d.F ⊗ d.F)
    (hF1 : 𝟏 ≺ d.F) :
    d.U ≺ d.F ∧ ¬ (d.F ≼ d.U) := by
  have hU1 : d.U ≼ 𝟏 := (damping1_U_gt_one_impossible d hbeta (le_of_lt hF1)).1
  have hlt : d.U ≺ d.F := lt_of_le_of_lt hU1 hF1
  exact ⟨hlt, not_le_of_lt hlt⟩

/-! ## Section 4: Stationary Band-Limited Damped Stokes Refutation of K41 Bounds -/

/-- Plancherel bounds for a stationary solution of the damped Stokes equation
    `-ν Δ u + β u = f`, `div u = 0`, whose forcing is supported in the
    frequency annulus `r₁ ≤ |ξ| ≤ r₂` (`0 < r₁ ≤ r₂`). -/
structure BandLimitedStokes (K : Type u) [LinearOrderedField K] where
  nu : K
  beta : K
  ell0 : K
  r1 : K
  r2 : K
  F : K
  U : K
  E : K           -- energy dissipation rate ℰ = ν ‖u‖²_{Ḣ¹} / ℓ₀³
  nu_pos : 𝟎 ≺ nu
  beta_pos : 𝟎 ≺ beta
  ell0_pos : 𝟎 ≺ ell0
  r1_pos : 𝟎 ≺ r1
  r1_le_r2 : r1 ≼ r2
  F_pos : 𝟎 ≺ F
  E_lower : (nu ⊗ (r1 ⊗ r1)) ⊗ (U ⊗ U) ≼ E
  E_upper : E ≼ (nu ⊗ (r2 ⊗ r2)) ⊗ (U ⊗ U)
  U_lower : F ⊘ ((nu ⊗ (r2 ⊗ r2)) ⊞ beta) ≼ U
  U_upper : U ≼ F ⊘ ((nu ⊗ (r1 ⊗ r1)) ⊞ beta)

theorem stokes_U_pos (s : BandLimitedStokes K) : 𝟎 ≺ s.U := by
  have hr2_pos : 𝟎 ≺ s.r2 := lt_of_lt_of_le s.r1_pos s.r1_le_r2
  have hden_pos : 𝟎 ≺ (s.nu ⊗ (s.r2 ⊗ s.r2)) ⊞ s.beta := by
    have h1 := mul_pos s.nu_pos (mul_pos hr2_pos hr2_pos)
    have h2 := add_lt_add_of_lt_of_le h1 (le_of_lt s.beta_pos)
    rwa [add_zero] at h2
  exact lt_of_lt_of_le (div_pos s.F_pos hden_pos) s.U_lower

/-- **Theorem 7 (No Lower K41 Bound for Damped Stokes at High Re).**
    For any target lower constant `c > 0`, whenever `U > (ν r₂² ℓ₀) / c`
    (equivalently `Re > (r₂² ℓ₀²) / c`), the stationary damped Stokes solution
    violates `c (U³ / ℓ₀) ≤ ℰ`. -/
theorem stokes_lower_bound_fails_high_Re (s : BandLimitedStokes K) {c : K}
    (hc : 𝟎 ≺ c)
    (hU : ((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊘ c ≺ s.U) :
    s.E ≺ c ⊗ ((s.U ⊗ s.U ⊗ s.U) ⊘ s.ell0) := by
  have hU_pos : 𝟎 ≺ s.U := stokes_U_pos s
  have h1 : (s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0 ≺ c ⊗ s.U := by
    have hm := mul_lt_mul_of_pos_left hU hc
    have hlhs : c ⊗ (((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊘ c) =
        (s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0 := by
      rw [F.mul_comm c, div_mul_cancel (ne_of_gt hc)]
    rwa [hlhs] at hm
  have h2 := mul_lt_mul_of_pos_right h1 (div_pos (mul_pos hU_pos hU_pos) s.ell0_pos)
  have hlhs2 : ((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊗ ((s.U ⊗ s.U) ⊘ s.ell0) =
      (s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ (s.U ⊗ s.U) := by
    unfold div
    rw [F.mul_assoc (s.nu ⊗ (s.r2 ⊗ s.r2)) s.ell0,
        ← F.mul_assoc s.ell0 (s.U ⊗ s.U), F.mul_comm s.ell0 (s.U ⊗ s.U),
        F.mul_assoc (s.U ⊗ s.U) s.ell0,
        F.mul_inv_cancel s.ell0 (ne_of_gt s.ell0_pos), mul_one]
  have hrhs2 : (c ⊗ s.U) ⊗ ((s.U ⊗ s.U) ⊘ s.ell0) =
      c ⊗ ((s.U ⊗ s.U ⊗ s.U) ⊘ s.ell0) := by
    unfold div
    rw [F.mul_assoc c s.U, ← F.mul_assoc s.U (s.U ⊗ s.U), ← F.mul_assoc s.U s.U s.U]
  rw [hlhs2, hrhs2] at h2
  exact lt_of_le_of_lt s.E_upper h2

/-- **Theorem 8 (Failure of K41 Lower Bound in the High-Gr Limit ν → 0⁺ for β = F^{3/2}).**
    Whenever `ν r₂² ≤ β` and `2 ν r₂² ℓ₀ β < c F` (which holds for all sufficiently
    small ν > 0, i.e., arbitrarily large Gr), we have `ℰ < c (U³ / ℓ₀)`. -/
theorem stokes_damping1_lower_bound_fails (s : BandLimitedStokes K) {c : K}
    (hc : 𝟎 ≺ c)
    (hnu_small : s.nu ⊗ (s.r2 ⊗ s.r2) ≼ s.beta)
    (hcond : two ⊗ ((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊗ s.beta ≺ c ⊗ s.F) :
    s.E ≺ c ⊗ ((s.U ⊗ s.U ⊗ s.U) ⊘ s.ell0) := by
  apply stokes_lower_bound_fails_high_Re s hc
  have hden_le : (s.nu ⊗ (s.r2 ⊗ s.r2)) ⊞ s.beta ≼ two ⊗ s.beta := by
    rw [two_mul]
    exact add_le_add_right hnu_small s.beta
  have hr2_pos : 𝟎 ≺ s.r2 := lt_of_lt_of_le s.r1_pos s.r1_le_r2
  have hden_pos : 𝟎 ≺ (s.nu ⊗ (s.r2 ⊗ s.r2)) ⊞ s.beta := by
    have h1 := mul_pos s.nu_pos (mul_pos hr2_pos hr2_pos)
    have h2 := add_lt_add_of_lt_of_le h1 (le_of_lt s.beta_pos)
    rwa [add_zero] at h2
  have hU_ge : s.F ⊘ (two ⊗ s.beta) ≼ s.U :=
    F.le_trans _ _ _ (div_le_div_of_nonneg_left (le_of_lt s.F_pos) hden_pos hden_le) s.U_lower
  -- Need ((ν r₂²) ℓ₀) / c < F / (2 β), i.e., 2 ((ν r₂²) ℓ₀) β < c F
  have h2b_pos : 𝟎 ≺ two ⊗ s.beta := mul_pos two_pos s.beta_pos
  have hlt : ((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊘ c ≺ s.F ⊘ (two ⊗ s.beta) := by
    have hm := mul_lt_mul_of_pos_right hcond (inv_pos (mul_pos hc h2b_pos))
    -- Simplify both sides via direct cancellation
    have hinv_prod : (c ⊗ (two ⊗ s.beta))⁻¹ = (c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹) := by
      have hne_c : c ≠ 𝟎 := ne_of_gt hc
      have hne_2b : two ⊗ s.beta ≠ 𝟎 := ne_of_gt h2b_pos
      have hm1 : (c ⊗ (two ⊗ s.beta)) ⊗ ((c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹)) = 𝟏 := by
        calc (c ⊗ (two ⊗ s.beta)) ⊗ ((c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹))
            = (c ⊗ (c⁻¹)) ⊗ ((two ⊗ s.beta) ⊗ ((two ⊗ s.beta)⁻¹)) := by
                rw [F.mul_assoc c, ← F.mul_assoc (two ⊗ s.beta) (c⁻¹),
                    F.mul_comm (two ⊗ s.beta) (c⁻¹), F.mul_assoc (c⁻¹),
                    ← F.mul_assoc c (c⁻¹)]
          _ = 𝟏 ⊗ 𝟏 := by rw [F.mul_inv_cancel c hne_c, F.mul_inv_cancel _ hne_2b]
          _ = 𝟏 := mul_one 𝟏
      calc (c ⊗ (two ⊗ s.beta))⁻¹
          = ((c ⊗ (two ⊗ s.beta))⁻¹) ⊗ 𝟏 := (mul_one _).symm
        _ = ((c ⊗ (two ⊗ s.beta))⁻¹) ⊗
              ((c ⊗ (two ⊗ s.beta)) ⊗ ((c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹))) := by rw [hm1]
        _ = (((c ⊗ (two ⊗ s.beta))⁻¹) ⊗ (c ⊗ (two ⊗ s.beta))) ⊗
              ((c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹)) := (F.mul_assoc _ _ _).symm
        _ = 𝟏 ⊗ ((c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹)) := by
              rw [inv_mul_cancel (ne_of_gt (mul_pos hc h2b_pos))]
        _ = (c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹) := F.one_mul _
    rw [hinv_prod] at hm
    have hlhs : (two ⊗ ((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊗ s.beta) ⊗
        ((c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹)) =
        ((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊘ c := by
      unfold div
      calc (two ⊗ ((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊗ s.beta) ⊗
              ((c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹))
          = (((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊗ (two ⊗ s.beta)) ⊗
              (((two ⊗ s.beta)⁻¹) ⊗ (c⁻¹)) := by
                congr 1
                · rw [F.mul_comm two, F.mul_assoc _ two s.beta]
                · exact F.mul_comm _ _
        _ = ((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊗
              (((two ⊗ s.beta) ⊗ ((two ⊗ s.beta)⁻¹)) ⊗ (c⁻¹)) := by
                rw [F.mul_assoc ((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0),
                    F.mul_assoc (two ⊗ s.beta)]
        _ = ((s.nu ⊗ (s.r2 ⊗ s.r2)) ⊗ s.ell0) ⊗ (c⁻¹) := by
                rw [F.mul_inv_cancel _ (ne_of_gt h2b_pos), F.one_mul]
    have hrhs : (c ⊗ s.F) ⊗ ((c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹)) = s.F ⊘ (two ⊗ s.beta) := by
      unfold div
      calc (c ⊗ s.F) ⊗ ((c⁻¹) ⊗ ((two ⊗ s.beta)⁻¹))
          = (c ⊗ (c⁻¹)) ⊗ (s.F ⊗ ((two ⊗ s.beta)⁻¹)) := by
              rw [F.mul_assoc c, ← F.mul_assoc s.F (c⁻¹), F.mul_comm s.F (c⁻¹),
                  F.mul_assoc (c⁻¹), ← F.mul_assoc c (c⁻¹)]
        _ = s.F ⊗ ((two ⊗ s.beta)⁻¹) := by
              rw [F.mul_inv_cancel c (ne_of_gt hc), F.one_mul]
    rwa [hlhs, hrhs] at hm
  exact lt_of_lt_of_le hlt hU_ge

/-- **Theorem 9 (Failure of K41 Upper Bound in the Large-Forcing Limit F → +∞ for β = F^{3/2}).**
    For any upper constant `C > 0` (e.g., `C = 101/10`), whenever
    `C² ≤ (ν r₁² ℓ₀)² F` and `β² = F³`, the stationary damped Stokes solution
    satisfies `C (U³ / ℓ₀) < ℰ`. -/
theorem stokes_damping1_upper_bound_fails (s : BandLimitedStokes K) {C : K}
    (hC : 𝟎 ≺ C)
    (hbeta : s.beta ⊗ s.beta = s.F ⊗ s.F ⊗ s.F)
    (hF_large : C ⊗ C ≼ (((s.nu ⊗ (s.r1 ⊗ s.r1)) ⊗ s.ell0) ⊗
                          ((s.nu ⊗ (s.r1 ⊗ s.r1)) ⊗ s.ell0)) ⊗ s.F) :
    C ⊗ ((s.U ⊗ s.U ⊗ s.U) ⊘ s.ell0) ≺ s.E := by
  have hU_pos : 𝟎 ≺ s.U := stokes_U_pos s
  let A := (s.nu ⊗ (s.r1 ⊗ s.r1)) ⊗ s.ell0
  have hA_pos : 𝟎 ≺ A := mul_pos (mul_pos s.nu_pos (mul_pos s.r1_pos s.r1_pos)) s.ell0_pos
  -- Step 1: (C F)² ≤ (A β)²  ⟹  C F ≤ A β
  have hCF_le_Ab : C ⊗ s.F ≼ A ⊗ s.beta := by
    have hF2_pos : 𝟎 ≺ s.F ⊗ s.F := mul_pos s.F_pos s.F_pos
    have hm := mul_le_mul_of_nonneg_right hF_large (le_of_lt hF2_pos)
    have hlhs : (C ⊗ C) ⊗ (s.F ⊗ s.F) = (C ⊗ s.F) ⊗ (C ⊗ s.F) := by
      rw [F.mul_assoc C C (s.F ⊗ s.F), ← F.mul_assoc C s.F s.F, F.mul_comm C s.F,
          F.mul_assoc s.F C s.F, F.mul_comm s.F (C ⊗ s.F), ← F.mul_assoc C (C ⊗ s.F) s.F,
          F.mul_comm C (C ⊗ s.F), F.mul_assoc (C ⊗ s.F) C s.F, F.mul_comm s.F C]
    have hrhs : ((A ⊗ A) ⊗ s.F) ⊗ (s.F ⊗ s.F) = (A ⊗ s.beta) ⊗ (A ⊗ s.beta) := by
      calc ((A ⊗ A) ⊗ s.F) ⊗ (s.F ⊗ s.F)
          = (A ⊗ A) ⊗ (s.F ⊗ (s.F ⊗ s.F)) := F.mul_assoc _ _ _
        _ = (A ⊗ A) ⊗ ((s.F ⊗ s.F) ⊗ s.F) := by rw [F.mul_assoc s.F s.F s.F]
        _ = (A ⊗ A) ⊗ (s.beta ⊗ s.beta) := by rw [← hbeta]
        _ = (A ⊗ s.beta) ⊗ (A ⊗ s.beta) := by
            rw [F.mul_assoc A A (s.beta ⊗ s.beta), ← F.mul_assoc A s.beta s.beta,
                F.mul_comm A s.beta, F.mul_assoc s.beta A s.beta,
                F.mul_comm s.beta (A ⊗ s.beta), ← F.mul_assoc A (A ⊗ s.beta) s.beta,
                F.mul_comm A (A ⊗ s.beta), F.mul_assoc (A ⊗ s.beta) A s.beta,
                F.mul_comm s.beta A]
    rw [hlhs, hrhs] at hm
    exact le_of_sq_le_sq (le_of_lt (mul_pos hC s.F_pos))
      (le_of_lt (mul_pos hA_pos s.beta_pos)) hm
  -- Step 2: U ≤ F / (ν r₁² + β) < F / β ≤ A / C
  have hnur1_pos : 𝟎 ≺ s.nu ⊗ (s.r1 ⊗ s.r1) :=
    mul_pos s.nu_pos (mul_pos s.r1_pos s.r1_pos)
  have hden_gt : s.beta ≺ (s.nu ⊗ (s.r1 ⊗ s.r1)) ⊞ s.beta := by
    have h := add_lt_add_right hnur1_pos s.beta
    rwa [F.zero_add] at h
  have hden_pos : 𝟎 ≺ (s.nu ⊗ (s.r1 ⊗ s.r1)) ⊞ s.beta :=
    lt_trans s.beta_pos hden_gt
  have hU_lt_Fb : s.U ≺ s.F ⊘ s.beta := by
    -- F / (ν r₁² + β) < F / β
    have hinv_lt : ((s.nu ⊗ (s.r1 ⊗ s.r1)) ⊞ s.beta)⁻¹ ≺ s.beta⁻¹ := by
      apply lt_of_not_le
      intro hle
      have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt s.beta_pos)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hden_pos)
      rw [F.mul_inv_cancel s.beta (ne_of_gt s.beta_pos), F.one_mul,
          F.mul_assoc, inv_mul_cancel (ne_of_gt hden_pos), mul_one] at h2
      exact not_le_of_lt hden_gt h2
    exact lt_of_le_of_lt s.U_upper (mul_lt_mul_of_pos_left hinv_lt s.F_pos)
  have hFb_le_AC : C ⊗ (s.F ⊘ s.beta) ≼ A := by
    have h1 := div_le_div_of_pos_right hCF_le_Ab s.beta_pos
    rw [mul_div_cancel (ne_of_gt s.beta_pos)] at h1
    have hlhs : (C ⊗ s.F) ⊘ s.beta = C ⊗ (s.F ⊘ s.beta) := by
      unfold div; exact F.mul_assoc _ _ _
    rwa [hlhs] at h1
  have hCU_lt_A : C ⊗ s.U ≺ A :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hU_lt_Fb hC) hFb_le_AC
  -- Step 3: Multiply C U < A = ν r₁² ℓ₀ by U² / ℓ₀ > 0
  have hfinal := mul_lt_mul_of_pos_right hCU_lt_A
    (div_pos (mul_pos hU_pos hU_pos) s.ell0_pos)
  have hlhs3 : (C ⊗ s.U) ⊗ ((s.U ⊗ s.U) ⊘ s.ell0) =
      C ⊗ ((s.U ⊗ s.U ⊗ s.U) ⊘ s.ell0) := by
    unfold div
    rw [F.mul_assoc C s.U, ← F.mul_assoc s.U (s.U ⊗ s.U), ← F.mul_assoc s.U s.U s.U]
  have hrhs3 : A ⊗ ((s.U ⊗ s.U) ⊘ s.ell0) =
      (s.nu ⊗ (s.r1 ⊗ s.r1)) ⊗ (s.U ⊗ s.U) := by
    unfold A div
    rw [F.mul_assoc (s.nu ⊗ (s.r1 ⊗ s.r1)) s.ell0,
        ← F.mul_assoc s.ell0 (s.U ⊗ s.U), F.mul_comm s.ell0 (s.U ⊗ s.U),
        F.mul_assoc (s.U ⊗ s.U) s.ell0,
        F.mul_inv_cancel s.ell0 (ne_of_gt s.ell0_pos), mul_one]
  rw [hlhs3, hrhs3] at hfinal
  exact lt_of_lt_of_le hfinal s.E_lower

end FieldLemmas

/-! ## Section 5: Non-Vacuity Witness (Exact Rational Ordered Field Q) -/

/-- Raw fraction `num / den` with `0 < den`. -/
structure QRaw where
  num : Int
  den : Int
  den_pos : 0 < den

def QEquiv (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

theorem QEquiv_refl (a : QRaw) : QEquiv a a := rfl

theorem QEquiv_symm {a b : QRaw} (h : QEquiv a b) : QEquiv b a := h.symm

theorem QEquiv_trans {a b c : QRaw} (hab : QEquiv a b) (hbc : QEquiv b c) : QEquiv a c := by
  unfold QEquiv at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by
            rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by
            rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by
            rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  have hbne : b.den ≠ 0 := by have := b.den_pos; omega
  exact Int.eq_of_mul_eq_mul_right hbne h1

instance QSetoid : Setoid QRaw where
  r := QEquiv
  iseqv := ⟨QEquiv_refl, QEquiv_symm, QEquiv_trans⟩

def Q : Type := Quotient QSetoid

def Q.mk (n d : Int) (hd : 0 < d) : Q := Quotient.mk QSetoid ⟨n, d, hd⟩

def Q.zero : Q := Q.mk 0 1 (by decide)
def Q.one : Q := Q.mk 1 1 (by decide)

def Q.addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def Q.negRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def Q.mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def Q.invRaw (a : QRaw) : QRaw :=
  if h1 : 0 < a.num then ⟨a.den, a.num, h1⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by decide⟩

def Q.leRaw (a b : QRaw) : Prop := a.num * b.den ≤ b.num * a.den

theorem Q.add_wd (a₁ b₁ a₂ b₂ : QRaw) (ha : QEquiv a₁ a₂) (hb : QEquiv b₁ b₂) :
    QEquiv (Q.addRaw a₁ b₁) (Q.addRaw a₂ b₂) := by
  unfold QEquiv Q.addRaw at *
  dsimp only
  calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
          rw [Int.add_mul]
          have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b₁.den, Int.mul_comm b₁.den a₂.den,
                Int.mul_assoc a₂.den, ← Int.mul_assoc]
          have h2 : b₁.num * a₁.den * (a₂.den * b₂.den) = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
            rw [Int.mul_assoc, Int.mul_comm a₂.den b₂.den, ← Int.mul_assoc a₁.den,
                Int.mul_comm a₁.den b₂.den, Int.mul_assoc b₂.den, ← Int.mul_assoc]
          rw [h1, h2]
    _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
          rw [ha, hb]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
          rw [Int.add_mul]
          have h1 : (a₂.num * a₁.den) * (b₁.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
            rw [Int.mul_comm b₁.den b₂.den, Int.mul_assoc, ← Int.mul_assoc a₁.den,
                Int.mul_comm a₁.den b₂.den, Int.mul_assoc b₂.den, ← Int.mul_assoc]
          have h2 : (b₂.num * b₁.den) * (a₁.den * a₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
            rw [Int.mul_comm a₁.den a₂.den, Int.mul_assoc, ← Int.mul_assoc b₁.den,
                Int.mul_comm b₁.den a₂.den, Int.mul_assoc a₂.den, ← Int.mul_assoc,
                Int.mul_comm b₁.den a₁.den]
          rw [h1, h2]

theorem Q.neg_wd (a₁ a₂ : QRaw) (ha : QEquiv a₁ a₂) :
    QEquiv (Q.negRaw a₁) (Q.negRaw a₂) := by
  unfold QEquiv Q.negRaw at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem Q.mul_wd (a₁ b₁ a₂ b₂ : QRaw) (ha : QEquiv a₁ a₂) (hb : QEquiv b₁ b₂) :
    QEquiv (Q.mulRaw a₁ b₁) (Q.mulRaw a₂ b₂) := by
  unfold QEquiv Q.mulRaw at *
  dsimp only
  calc a₁.num * b₁.num * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b₁.num, Int.mul_comm b₁.num a₂.den,
              Int.mul_assoc a₂.den, ← Int.mul_assoc]
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (a₁.den * b₁.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc a₁.den, Int.mul_comm a₁.den b₂.num,
              Int.mul_assoc b₂.num, ← Int.mul_assoc]

theorem Q.inv_wd (a₁ a₂ : QRaw) (ha : QEquiv a₁ a₂) :
    QEquiv (Q.invRaw a₁) (Q.invRaw a₂) := by
  unfold QEquiv Q.invRaw at *
  have hd1 := a₁.den_pos
  have hd2 := a₂.den_pos
  by_cases h1 : 0 < a₁.num
  · have h2 : 0 < a₂.num := by
      have hm : 0 < a₂.num * a₁.den := by rw [← ha]; exact Int.mul_pos h1 hd2
      exact Classical.byContradiction fun hle => by
        have hle' : a₂.num ≤ 0 := by omega
        have : a₂.num * a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle' (by omega)
        omega
    simp only [h1, h2, dite_true]
    rw [Int.mul_comm a₁.den a₂.num, Int.mul_comm a₂.den a₁.num, ha]
  · by_cases h1n : a₁.num < 0
    · have h2 : ¬ (0 < a₂.num) := by
        intro hp
        have hm1 : a₁.num * a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        have hm2 : 0 < a₂.num * a₁.den := Int.mul_pos hp hd1
        omega
      have h2n : a₂.num < 0 := by
        have hm : a₂.num * a₁.den < 0 := by rw [← ha]; exact Int.mul_neg_of_neg_of_pos h1n hd2
        exact Classical.byContradiction fun hge => by
          have hge' : 0 ≤ a₂.num := by omega
          have : 0 ≤ a₂.num * a₁.den := Int.mul_nonneg hge' (by omega)
          omega
      simp only [h1, h1n, h2, h2n, dite_false, dite_true]
      rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a₁.den a₂.num,
          Int.mul_comm a₂.den a₁.num, ha]
    · have h1z : a₁.num = 0 := by omega
      have h2z : a₂.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        have hne : a₁.den ≠ 0 := by omega
        exact Int.eq_of_mul_eq_mul_right hne (by rw [Int.zero_mul]; exact ha.symm)
      have h2 : ¬ (0 < a₂.num) := by omega
      have h2n : ¬ (a₂.num < 0) := by omega
      simp only [h1, h1n, h2, h2n, dite_false]

theorem Q.le_wd (a₁ b₁ a₂ b₂ : QRaw) (ha : QEquiv a₁ a₂) (hb : QEquiv b₁ b₂) :
    Q.leRaw a₁ b₁ = Q.leRaw a₂ b₂ := by
  apply propext
  unfold Q.leRaw QEquiv at *
  have hd1 := a₁.den_pos
  have hd2 := b₁.den_pos
  have hd3 := a₂.den_pos
  have hd4 := b₂.den_pos
  have hp12 : 0 < a₁.den * b₁.den := Int.mul_pos hd1 hd2
  have hp34 : 0 < a₂.den * b₂.den := Int.mul_pos hd3 hd4
  constructor
  · intro h
    have hm : a₁.num * b₁.den * (a₂.den * b₂.den) ≤ b₁.num * a₁.den * (a₂.den * b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have hl : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
      calc a₁.num * b₁.den * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc b₁.den, Int.mul_comm b₁.den a₂.den,
                  Int.mul_assoc a₂.den, ← Int.mul_assoc]
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by
              rw [Int.mul_comm b₁.den b₂.den, Int.mul_assoc, ← Int.mul_assoc a₁.den,
                  Int.mul_comm a₁.den b₂.den, Int.mul_assoc b₂.den, ← Int.mul_assoc]
    have hr : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
      calc b₁.num * a₁.den * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
              rw [Int.mul_assoc, Int.mul_comm a₂.den b₂.den, ← Int.mul_assoc a₁.den,
                  Int.mul_comm a₁.den b₂.den, Int.mul_assoc b₂.den, ← Int.mul_assoc]
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by
              rw [Int.mul_comm a₁.den a₂.den, Int.mul_assoc, ← Int.mul_assoc b₁.den,
                  Int.mul_comm b₁.den a₂.den, Int.mul_assoc a₂.den, ← Int.mul_assoc,
                  Int.mul_comm b₁.den a₁.den]
    rw [hl, hr] at hm
    exact Int.le_of_mul_le_mul_right hm hp12
  · intro h
    have hm : a₂.num * b₂.den * (a₁.den * b₁.den) ≤ b₂.num * a₂.den * (a₁.den * b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have hl : a₂.num * b₂.den * (a₁.den * b₁.den) = a₁.num * b₁.den * (a₂.den * b₂.den) := by
      calc a₂.num * b₂.den * (a₁.den * b₁.den)
          = (a₂.num * a₁.den) * (b₂.den * b₁.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc b₂.den, Int.mul_comm b₂.den a₁.den,
                  Int.mul_assoc a₁.den, ← Int.mul_assoc]
        _ = (a₁.num * a₂.den) * (b₂.den * b₁.den) := by rw [← ha]
        _ = a₁.num * b₁.den * (a₂.den * b₂.den) := by
              rw [Int.mul_comm b₂.den b₁.den, Int.mul_assoc, ← Int.mul_assoc a₂.den,
                  Int.mul_comm a₂.den b₁.den, Int.mul_assoc b₁.den, ← Int.mul_assoc]
    have hr : b₂.num * a₂.den * (a₁.den * b₁.den) = b₁.num * a₁.den * (a₂.den * b₂.den) := by
      calc b₂.num * a₂.den * (a₁.den * b₁.den)
          = (b₂.num * b₁.den) * (a₂.den * a₁.den) := by
              rw [Int.mul_assoc, Int.mul_comm a₁.den b₁.den, ← Int.mul_assoc a₂.den,
                  Int.mul_comm a₂.den b₁.den, Int.mul_assoc b₁.den, ← Int.mul_assoc]
        _ = (b₁.num * b₂.den) * (a₂.den * a₁.den) := by rw [← hb]
        _ = b₁.num * a₁.den * (a₂.den * b₂.den) := by
              rw [Int.mul_comm a₂.den a₁.den, Int.mul_assoc, ← Int.mul_assoc b₂.den,
                  Int.mul_comm b₂.den a₁.den, Int.mul_assoc a₁.den, ← Int.mul_assoc,
                  Int.mul_comm b₂.den a₂.den]
    rw [hl, hr] at hm
    exact Int.le_of_mul_le_mul_right hm hp34

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (Q.addRaw a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (Q.add_wd a₁ b₁ a₂ b₂ ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (Q.negRaw a))
    (fun a₁ a₂ ha => Quotient.sound (Q.neg_wd a₁ a₂ ha))

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (Q.mulRaw a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (Q.mul_wd a₁ b₁ a₂ b₂ ha hb))

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (Q.invRaw a))
    (fun a₁ a₂ ha => Quotient.sound (Q.inv_wd a₁ a₂ ha))

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ Q.leRaw Q.le_wd

def Q.lt (a b : Q) : Prop := Q.le a b ∧ ¬ Q.le b a

instance : LinearOrderedField Q where
  zero := Q.zero
  one := Q.one
  add := Q.add
  neg := Q.neg
  mul := Q.mul
  inv := Q.inv
  le := Q.le
  lt := Q.lt
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    show QEquiv (Q.addRaw (Q.addRaw a b) c) (Q.addRaw a (Q.addRaw b c))
    unfold QEquiv Q.addRaw
    dsimp only
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have h1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
        a.num * (b.den * c.den) * (a.den * b.den * c.den) := by
      rw [Int.mul_assoc a.num b.den c.den, Int.mul_assoc a.den b.den c.den]
    have h2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
        b.num * c.den * a.den * (a.den * b.den * c.den) := by
      rw [Int.mul_assoc b.num a.den c.den, Int.mul_comm a.den c.den,
          ← Int.mul_assoc b.num c.den a.den, Int.mul_assoc a.den b.den c.den]
    have h3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
        c.num * b.den * a.den * (a.den * b.den * c.den) := by
      rw [Int.mul_assoc a.den b.den c.den]
      congr 1
      rw [Int.mul_comm a.den b.den, ← Int.mul_assoc c.num b.den a.den]
    rw [h1, h2, h3, Int.add_assoc]
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun a b => Quotient.sound ?_)
    show QEquiv (Q.addRaw a b) (Q.addRaw b a)
    unfold QEquiv Q.addRaw
    dsimp only
    rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]
  zero_add := by
    intro a
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    show QEquiv (Q.addRaw ⟨0, 1, by decide⟩ a) a
    unfold QEquiv Q.addRaw
    dsimp only
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg := by
    intro a
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    show QEquiv (Q.addRaw (Q.negRaw a) a) ⟨0, 1, by decide⟩
    unfold QEquiv Q.addRaw Q.negRaw
    dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    show QEquiv (Q.mulRaw (Q.mulRaw a b) c) (Q.mulRaw a (Q.mulRaw b c))
    unfold QEquiv Q.mulRaw
    dsimp only
    rw [Int.mul_assoc a.num, Int.mul_assoc a.den]
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun a b => Quotient.sound ?_)
    show QEquiv (Q.mulRaw a b) (Q.mulRaw b a)
    unfold QEquiv Q.mulRaw
    dsimp only
    rw [Int.mul_comm a.num b.num, Int.mul_comm a.den b.den]
  one_mul := by
    intro a
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    show QEquiv (Q.mulRaw ⟨1, 1, by decide⟩ a) a
    unfold QEquiv Q.mulRaw
    dsimp only
    rw [Int.one_mul, Int.one_mul]
  left_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    show QEquiv (Q.mulRaw a (Q.addRaw b c)) (Q.addRaw (Q.mulRaw a b) (Q.mulRaw a c))
    unfold QEquiv Q.mulRaw Q.addRaw
    dsimp only
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have h1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
        a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
      calc a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den))
          = (a.num * b.num) * (c.den * (a.den * b.den) * (a.den * c.den)) := by
              rw [← Int.mul_assoc a.num b.num c.den, Int.mul_assoc (a.num * b.num) c.den,
                  ← Int.mul_assoc c.den (a.den * b.den)]
        _ = (a.num * b.num) * ((a.den * c.den) * (a.den * (b.den * c.den))) := by
              congr 1
              rw [Int.mul_comm c.den (a.den * b.den), Int.mul_assoc a.den b.den c.den,
                  Int.mul_comm (a.den * (b.den * c.den))]
        _ = a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
              rw [← Int.mul_assoc]
    have h2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
        a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
      calc a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den))
          = (a.num * c.num) * (b.den * ((a.den * b.den) * (a.den * c.den))) := by
              rw [← Int.mul_assoc a.num c.num b.den, Int.mul_assoc (a.num * c.num) b.den]
        _ = (a.num * c.num) * ((a.den * b.den) * (a.den * (b.den * c.den))) := by
              congr 1
              rw [← Int.mul_assoc b.den (a.den * b.den), Int.mul_comm b.den (a.den * b.den),
                  Int.mul_assoc (a.den * b.den) b.den,
                  ← Int.mul_assoc b.den a.den c.den, Int.mul_comm b.den a.den,
                  Int.mul_assoc a.den b.den c.den]
        _ = a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
              rw [← Int.mul_assoc]
    rw [h1, h2]
  mul_inv_cancel := by
    intro a hne
    refine Quotient.inductionOn a (fun a hne => Quotient.sound ?_) hne
    have hnum_ne : a.num ≠ 0 := by
      intro hz
      apply hne
      apply Quotient.sound
      show QEquiv a ⟨0, 1, by decide⟩
      unfold QEquiv
      dsimp only
      rw [hz, Int.zero_mul, Int.zero_mul]
    show QEquiv (Q.mulRaw a (Q.invRaw a)) ⟨1, 1, by decide⟩
    unfold QEquiv Q.mulRaw Q.invRaw
    by_cases h1 : 0 < a.num
    · simp only [h1, dite_true]
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · have h2 : a.num < 0 := by omega
      simp only [h1, h2, dite_false, dite_true]
      rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  inv_zero := by
    apply Quotient.sound
    show QEquiv (Q.invRaw ⟨0, 1, by decide⟩) ⟨0, 1, by decide⟩
    unfold QEquiv Q.invRaw
    decide
  le_refl := by
    intro a
    refine Quotient.inductionOn a (fun a => ?_)
    show Q.leRaw a a
    unfold Q.leRaw
    exact Int.le_refl _
  le_trans := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun a b c hab hbc => ?_)
    show Q.leRaw a c
    unfold Q.leRaw at *
    have h1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
      calc a.num * c.den * b.den
          = (a.num * b.den) * c.den := by
              rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
        _ ≤ (b.num * a.den) * c.den :=
              Int.mul_le_mul_of_nonneg_right hab (by have := c.den_pos; omega)
        _ = (b.num * c.den) * a.den := by
              rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
        _ ≤ (c.num * b.den) * a.den :=
              Int.mul_le_mul_of_nonneg_right hbc (by have := a.den_pos; omega)
        _ = c.num * a.den * b.den := by
              rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
    exact Int.le_of_mul_le_mul_right h1 b.den_pos
  le_antisymm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun a b hab hba => Quotient.sound ?_)
    show QEquiv a b
    change Q.leRaw a b at hab
    change Q.leRaw b a at hba
    unfold QEquiv Q.leRaw at *
    omega
  le_total := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun a b => ?_)
    show Q.leRaw a b ∨ Q.leRaw b a
    unfold Q.leRaw
    omega
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := by
    intro a b hab c
    refine Quotient.inductionOn₃ a b c (fun a b c hab => ?_) hab
    show Q.leRaw (Q.addRaw c a) (Q.addRaw c b)
    unfold Q.leRaw Q.addRaw at *
    dsimp only
    rw [Int.add_mul, Int.add_mul]
    have h1 : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc a.den, Int.mul_comm a.den c.den,
          Int.mul_assoc c.den, Int.mul_comm a.den b.den, ← Int.mul_assoc c.den,
          Int.mul_comm c.den b.den, Int.mul_assoc b.den, ← Int.mul_assoc]
    rw [h1]
    have h2 : a.num * c.den * (c.den * b.den) = (a.num * b.den) * (c.den * c.den) := by
      rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc c.den b.den,
          Int.mul_comm c.den b.den, Int.mul_assoc b.den, ← Int.mul_assoc]
    have h3 : b.num * c.den * (c.den * a.den) = (b.num * a.den) * (c.den * c.den) := by
      rw [Int.mul_assoc, Int.mul_comm c.den a.den, ← Int.mul_assoc c.den a.den,
          Int.mul_comm c.den a.den, Int.mul_assoc a.den, ← Int.mul_assoc]
    rw [h2, h3]
    have hcc : 0 ≤ c.den * c.den := Int.mul_nonneg (by have := c.den_pos; omega) (by have := c.den_pos; omega)
    exact Int.add_le_add_left (Int.mul_le_mul_of_nonneg_right hab hcc) _
  mul_nonneg := by
    intro a b ha hb
    refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
    show Q.leRaw ⟨0, 1, by decide⟩ (Q.mulRaw a b)
    change Q.leRaw ⟨0, 1, by decide⟩ a at ha
    change Q.leRaw ⟨0, 1, by decide⟩ b at hb
    unfold Q.leRaw Q.mulRaw at *
    dsimp only at *
    rw [Int.zero_mul, Int.mul_one] at *
    exact Int.mul_nonneg ha hb
  zero_lt_one := by
    show Q.leRaw ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ ∧
         ¬ Q.leRaw ⟨1, 1, by decide⟩ ⟨0, 1, by decide⟩
    unfold Q.leRaw
    decide

/-- Concrete non-vacuity witness over Q: a stationary solution with
    ν = 1, ℓ₀ = 1, β = 1 (= ν/ℓ₀²), f₂ = 2, F = 2, U = 1, E₀ = 1,
    demonstrating that `DampedNSData Q` is inhabited and satisfies `Re = 1 ≤ 2 = Gr < 4 = 2 Gr`. -/
def concreteDampedNS_Q : DampedNSData Q where
  nu := Q.one
  beta := Q.one
  ell0 := Q.one
  E0 := Q.one
  f2 := Q.mk 2 1 (by decide)
  U := Q.one
  F := Q.mk 2 1 (by decide)
  nu_pos := (inferInstance : LinearOrderedField Q).zero_lt_one
  beta_pos := (inferInstance : LinearOrderedField Q).zero_lt_one
  ell0_pos := (inferInstance : LinearOrderedField Q).zero_lt_one
  E0_nonneg := le_of_lt (inferInstance : LinearOrderedField Q).zero_lt_one
  f2_nonneg := by
    show Q.leRaw ⟨0, 1, by decide⟩ ⟨2, 1, by decide⟩
    unfold Q.leRaw; decide
  U_nonneg := le_of_lt (inferInstance : LinearOrderedField Q).zero_lt_one
  F_nonneg := by
    show Q.leRaw ⟨0, 1, by decide⟩ ⟨2, 1, by decide⟩
    unfold Q.leRaw; decide
  F_sq_def := by
    apply Quotient.sound
    show QEquiv (Q.mulRaw ⟨2, 1, by decide⟩ ⟨2, 1, by decide⟩)
      (Q.mulRaw (Q.mulRaw ⟨2, 1, by decide⟩ ⟨2, 1, by decide⟩)
        (Q.invRaw (Q.mulRaw (Q.mulRaw ⟨1, 1, by decide⟩ ⟨1, 1, by decide⟩) ⟨1, 1, by decide⟩)))
    unfold QEquiv Q.mulRaw Q.invRaw
    decide
  e := fun _ => Q.one
  D := fun T => T
  M := fun T => T
  I := fun T => Q.mul (Q.mk 2 1 (by decide)) T
  e_nonneg := fun _ _ => le_of_lt (inferInstance : LinearOrderedField Q).zero_lt_one
  D_nonneg := fun _ hT => le_of_lt hT
  M_nonneg := fun _ hT => le_of_lt hT
  energy_ineq := by
    intro T _hT
    have h2eq : (two : Q) = Q.mk 2 1 (by decide) := by
      apply Quotient.sound
      show QEquiv (Q.addRaw ⟨1, 1, by decide⟩ ⟨1, 1, by decide⟩) ⟨2, 1, by decide⟩
      unfold QEquiv Q.addRaw; decide
    have hone : Q.one = LinearOrderedField.one := rfl
    have hmul_eq : Q.mul (Q.mk 2 1 (by decide)) T = LinearOrderedField.mul two T := by
      rw [← h2eq]; rfl
    rw [hone, hmul_eq, LinearOrderedField.add_assoc, mul_one, ← two_mul]
    exact (inferInstance : LinearOrderedField Q).le_refl _
  forcing_bound := by
    intro T hT
    have h2eq : (two : Q) = Q.mk 2 1 (by decide) := by
      apply Quotient.sound
      show QEquiv (Q.addRaw ⟨1, 1, by decide⟩ ⟨1, 1, by decide⟩) ⟨2, 1, by decide⟩
      unfold QEquiv Q.addRaw; decide
    have hone : Q.one = LinearOrderedField.one := rfl
    have hinv1 : LinearOrderedField.inv (LinearOrderedField.one (K := Q)) = LinearOrderedField.one := by
      have hne : (LinearOrderedField.one (K := Q)) ≠ LinearOrderedField.zero :=
        ne_of_gt (inferInstance : LinearOrderedField Q).zero_lt_one
      have h := (inferInstance : LinearOrderedField Q).mul_inv_cancel LinearOrderedField.one hne
      rwa [LinearOrderedField.one_mul] at h
    have hmul_eq : Q.mul (Q.mk 2 1 (by decide)) T = LinearOrderedField.mul two T := by
      rw [← h2eq]; rfl
    have hdiv1 : div T (LinearOrderedField.one (K := Q)) = T := by
      unfold div; rw [hinv1, mul_one]
    rw [hone, hmul_eq, ← h2eq, hdiv1, LinearOrderedField.one_mul,
        ← LinearOrderedField.mul_assoc two two T, LinearOrderedField.mul_comm T (LinearOrderedField.mul two two)]
    have h := (inferInstance : LinearOrderedField Q).add_le_add_left _ _ (le_of_lt hT)
      (LinearOrderedField.mul (LinearOrderedField.mul two two) T)
    rwa [add_zero] at h
  U_sq_limsup_witness := by
    intro eps T0 heps hT0
    refine ⟨T0, (inferInstance : LinearOrderedField Q).le_refl T0, ?_⟩
    have hone : Q.one = LinearOrderedField.one := rfl
    rw [hone, mul_one, mul_one, mul_one]
    have hdiv : div T0 T0 = LinearOrderedField.one := by
      unfold div
      exact (inferInstance : LinearOrderedField Q).mul_inv_cancel T0 (ne_of_gt hT0)
    rw [hdiv, sub_le_iff_le_add]
    have h := (inferInstance : LinearOrderedField Q).add_le_add_left _ _ (le_of_lt heps)
      (LinearOrderedField.one (K := Q))
    rwa [add_zero] at h

theorem concrete_witness_Re_lt_2Gr :
    LinearOrderedField.lt (Re concreteDampedNS_Q) (LinearOrderedField.mul two (Gr concreteDampedNS_Q)) := by
  have hbeta : concreteDampedNS_Q.beta =
      div concreteDampedNS_Q.nu (LinearOrderedField.mul concreteDampedNS_Q.ell0 concreteDampedNS_Q.ell0) := by
    apply Quotient.sound
    show QEquiv _ _
    unfold QEquiv Q.mulRaw Q.invRaw
    decide
  have hF : LinearOrderedField.lt (LinearOrderedField.zero (K := Q)) concreteDampedNS_Q.F := by
    show Q.leRaw ⟨0, 1, by decide⟩ ⟨2, 1, by decide⟩ ∧
         ¬ Q.leRaw ⟨2, 1, by decide⟩ ⟨0, 1, by decide⟩
    unfold Q.leRaw; decide
  exact (damping2_2Gr_le_Re_impossible concreteDampedNS_Q hbeta hF).1

end DampedNavierStokes

#print axioms DampedNavierStokes.energy_implies_beta_U_le_F
#print axioms DampedNavierStokes.damping2_Re_le_Gr
#print axioms DampedNavierStokes.damping2_2Gr_le_Re_impossible
#print axioms DampedNavierStokes.damping1_F_mul_U_sq_le_one
#print axioms DampedNavierStokes.damping1_U_gt_one_impossible
#print axioms DampedNavierStokes.damping1_lemma1_false
#print axioms DampedNavierStokes.stokes_lower_bound_fails_high_Re
#print axioms DampedNavierStokes.stokes_damping1_lower_bound_fails
#print axioms DampedNavierStokes.stokes_damping1_upper_bound_fails
#print axioms DampedNavierStokes.concrete_witness_Re_lt_2Gr
