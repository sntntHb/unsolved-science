/-
  Complete Formal Resolution of Open Problem 7 from:
  B. Aguirre-Hernández, F. R. García-Sosa, C. A. Loredo-Villalobos,
  R. Villafuerte-Segura, and E. Campos-Cantón,
  "Open Problems Related to the Hurwitz Stability of Polynomials Segments",
  Mathematical Problems in Engineering, Vol. 2018, Article ID 2075903 (2018).

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

set_option autoImplicit false

namespace OpenProblem7

/-! ## Section 1: Real Field (Dedekind-Complete Ordered Field with FTA over C) -/

/-- Complexification of a base type `R`, represented as pairs `(re, im)`. -/
structure Cpx (R : Type) where
  re : R
  im : R

class RealField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  exists_sup : ∀ (S : R → Prop),
    (∃ x, S x) → (∃ u, ∀ x, S x → lt x u ∨ x = u) →
    ∃ s, (∀ x, S x → lt x s ∨ x = s) ∧ (∀ u, (∀ x, S x → lt x u ∨ x = u) → lt s u ∨ s = u)

section FieldBasics

variable {R : Type} [RF : RealField R]

instance : Zero R := ⟨RF.zero⟩
instance : One R := ⟨RF.one⟩
instance : Add R := ⟨RF.add⟩
instance : Neg R := ⟨RF.neg⟩
instance : Sub R := ⟨fun a b => RF.add a (RF.neg b)⟩
instance : Mul R := ⟨RF.mul⟩
instance : Div R := ⟨fun a b => RF.mul a (RF.inv b)⟩
instance : LT R := ⟨RF.lt⟩
instance : LE R := ⟨fun a b => RF.lt a b ∨ a = b⟩

theorem r_add_assoc (a b c : R) : (a + b) + c = a + (b + c) := RF.add_assoc a b c
theorem r_add_comm (a b : R) : a + b = b + a := RF.add_comm a b
theorem r_zero_add (a : R) : (0 : R) + a = a := RF.zero_add a
theorem r_add_zero (a : R) : a + (0 : R) = a := by rw [r_add_comm, r_zero_add]
theorem r_add_left_neg (a : R) : -a + a = (0 : R) := RF.add_left_neg a
theorem r_add_right_neg (a : R) : a + -a = (0 : R) := by rw [r_add_comm, r_add_left_neg]
theorem r_sub_eq_add_neg (a b : R) : a - b = a + -b := rfl
theorem r_sub_self (a : R) : a - a = (0 : R) := r_add_right_neg a
theorem r_mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := RF.mul_assoc a b c
theorem r_mul_comm (a b : R) : a * b = b * a := RF.mul_comm a b
theorem r_one_mul (a : R) : (1 : R) * a = a := RF.one_mul a
theorem r_mul_one (a : R) : a * (1 : R) = a := by rw [r_mul_comm, r_one_mul]
theorem r_left_distrib (a b c : R) : a * (b + c) = a * b + a * c := RF.left_distrib a b c
theorem r_right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [r_mul_comm, r_left_distrib, r_mul_comm c a, r_mul_comm c b]

theorem r_add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← r_add_assoc, ← r_add_assoc, r_add_left_neg, r_zero_add, r_zero_add] at h1
  exact h1

theorem r_add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [r_add_comm a c, r_add_comm b c] at h
  exact r_add_left_cancel h

theorem r_neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply r_add_left_cancel (a := a)
  rw [r_add_right_neg, h]

theorem r_neg_zero : -(0 : R) = 0 := r_neg_eq_of_add_eq_zero (r_zero_add 0)
theorem r_neg_neg (a : R) : -(-a) = a := r_neg_eq_of_add_eq_zero (r_add_left_neg a)
theorem r_neg_add (a b : R) : -(a + b) = -a + -b := by
  apply r_neg_eq_of_add_eq_zero
  rw [r_add_assoc, ← r_add_assoc b (-a), r_add_comm b (-a), r_add_assoc (-a) b,
      r_add_right_neg, r_add_zero, r_add_right_neg]

theorem r_mul_zero (a : R) : a * (0 : R) = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← r_left_distrib, r_zero_add, r_add_zero]
  exact r_add_left_cancel h

theorem r_zero_mul (a : R) : (0 : R) * a = 0 := by rw [r_mul_comm, r_mul_zero]

theorem r_mul_neg (a b : R) : a * (-b) = -(a * b) := by
  symm; apply r_neg_eq_of_add_eq_zero
  rw [← r_left_distrib, r_add_right_neg, r_mul_zero]

theorem r_neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [r_mul_comm, r_mul_neg, r_mul_comm]

theorem r_neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

theorem r_sub_eq_zero {a b : R} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) + b = 0 + b := congrArg (fun x => x + b) h
    rw [r_sub_eq_add_neg, r_add_assoc, r_add_left_neg, r_add_zero, r_zero_add] at h1
    exact h1
  · intro h; rw [h, r_sub_self]

theorem r_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [r_sub_eq_add_neg, r_left_distrib, r_mul_neg, r_sub_eq_add_neg]

theorem r_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [r_sub_eq_add_neg, r_right_distrib, r_neg_mul, r_sub_eq_add_neg]

theorem r_mul_inv_cancel {a : R} (h : a ≠ 0) : a * RF.inv a = 1 := RF.mul_inv_cancel a h
theorem r_inv_mul_cancel {a : R} (h : a ≠ 0) : RF.inv a * a = 1 := by
  rw [r_mul_comm]; exact r_mul_inv_cancel h

theorem r_div_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * RF.inv b) * b = a
  rw [r_mul_assoc, r_inv_mul_cancel hb, r_mul_one]

theorem r_mul_div_cancel {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * RF.inv b = a
  rw [r_mul_assoc, r_mul_inv_cancel hb, r_mul_one]

theorem r_mul_eq_zero {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : RF.inv a * (a * b) = RF.inv a * 0 := congrArg (fun x => RF.inv a * x) h
    rw [← r_mul_assoc, r_inv_mul_cancel ha, r_one_mul, r_mul_zero] at h1
    exact h1

-- Order lemmas
theorem r_lt_irrefl (a : R) : ¬ (a < a) := RF.lt_irrefl a
theorem r_lt_trans {a b c : R} : a < b → b < c → a < c := RF.lt_trans a b c
theorem r_lt_asymm {a b : R} (h1 : a < b) (h2 : b < a) : False := r_lt_irrefl a (r_lt_trans h1 h2)
theorem r_ne_of_lt {a b : R} (h : a < b) : a ≠ b := fun he => r_lt_irrefl a (he ▸ h)
theorem r_ne_of_gt {a b : R} (h : b < a) : a ≠ b := fun he => r_lt_irrefl a (he ▸ h)
theorem r_le_refl (a : R) : a ≤ a := Or.inr rfl
theorem r_le_of_lt {a b : R} (h : a < b) : a ≤ b := Or.inl h
theorem r_le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (r_lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2
theorem r_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases h2 with h2 | rfl
  · exact r_lt_trans h1 h2
  · exact h1
theorem r_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases h1 with h1 | rfl
  · exact r_lt_trans h1 h2
  · exact h2
theorem r_le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact False.elim (r_lt_asymm h1 h2)
    · exact h2.symm
  · exact h1
theorem r_not_lt_of_le {a b : R} (h : a ≤ b) : ¬ (b < a) := by
  intro hlt
  rcases h with h | rfl
  · exact r_lt_asymm h hlt
  · exact r_lt_irrefl _ hlt
theorem r_not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) := by
  intro hle
  exact r_not_lt_of_le hle h
theorem r_le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  rcases RF.lt_trichotomy a b with h | rfl | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl h)
theorem r_lt_or_le (a b : R) : a < b ∨ b ≤ a := by
  rcases RF.lt_trichotomy a b with h | rfl | h
  · exact Or.inl h
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl h)

theorem r_add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := RF.add_lt_add_left a b c h
theorem r_add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [r_add_comm a c, r_add_comm b c]; exact r_add_lt_add_left h c
theorem r_add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  rcases h with h | rfl
  · exact Or.inl (r_add_lt_add_left h c)
  · exact Or.inr rfl
theorem r_add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [r_add_comm a c, r_add_comm b c]; exact r_add_le_add_left h c
theorem r_add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  r_le_trans (r_add_le_add_right h1 c) (r_add_le_add_left h2 b)
theorem r_add_lt_add_of_le_of_lt {a b c d : R} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  r_lt_of_le_of_lt (r_add_le_add_right h1 c) (r_add_lt_add_left h2 b)
theorem r_add_lt_add_of_lt_of_le {a b c d : R} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  r_lt_of_lt_of_le (r_add_lt_add_right h1 c) (r_add_le_add_left h2 b)
theorem r_add_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  have h := r_add_lt_add_of_lt_of_le ha (r_le_of_lt hb)
  rw [r_zero_add] at h; exact h
theorem r_add_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a + b := by
  have h := r_add_le_add ha hb
  rw [r_zero_add] at h; exact h
theorem r_add_pos_of_pos_of_nonneg {a b : R} (ha : (0 : R) < a) (hb : (0 : R) ≤ b) : (0 : R) < a + b := by
  have h := r_add_lt_add_of_lt_of_le ha hb
  rw [r_zero_add] at h; exact h
theorem r_add_pos_of_nonneg_of_pos {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  have h := r_add_lt_add_of_le_of_lt ha hb
  rw [r_zero_add] at h; exact h

theorem r_neg_lt_neg {a b : R} (h : a < b) : -b < -a := by
  have h1 := r_add_lt_add_left h (-a + -b)
  rw [r_add_comm (-a) (-b), r_add_assoc (-b) (-a) a, r_add_left_neg, r_add_zero] at h1
  rw [r_add_comm (-b) (-a), r_add_assoc (-a) (-b) b, r_add_left_neg, r_add_zero] at h1
  exact h1
theorem r_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  rcases h with h | rfl
  · exact Or.inl (r_neg_lt_neg h)
  · exact Or.inr rfl
theorem r_neg_pos {a : R} (h : a < 0) : (0 : R) < -a := by
  have h1 := r_neg_lt_neg h; rw [r_neg_zero] at h1; exact h1
theorem r_neg_neg_lt {a : R} (h : (0 : R) < a) : -a < 0 := by
  have h1 := r_neg_lt_neg h; rw [r_neg_zero] at h1; exact h1
theorem r_sub_pos {a b : R} : (0 : R) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := r_add_lt_add_right h b
    rw [r_zero_add, r_sub_eq_add_neg, r_add_assoc, r_add_left_neg, r_add_zero] at h1
    exact h1
  · intro h
    have h1 := r_add_lt_add_right h (-b)
    rw [r_add_right_neg] at h1
    exact h1
theorem r_sub_nonneg {a b : R} : (0 : R) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (r_sub_pos.mp h)
    · exact Or.inr (r_sub_eq_zero.mp h.symm).symm
  · intro h
    rcases h with h | rfl
    · exact Or.inl (r_sub_pos.mpr h)
    · rw [r_sub_self]; exact r_le_refl 0

theorem r_mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b :=
  RF.mul_pos a b ha hb
theorem r_mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (r_mul_pos ha hb)
    · rw [r_mul_zero]; exact r_le_refl 0
  · rw [r_zero_mul]; exact r_le_refl 0

theorem r_mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : (0 : R) < c) : c * a < c * b := by
  apply r_sub_pos.mp
  rw [← r_mul_sub]
  exact r_mul_pos hc (r_sub_pos.mpr h)
theorem r_mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : (0 : R) < c) : a * c < b * c := by
  rw [r_mul_comm a c, r_mul_comm b c]; exact r_mul_lt_mul_of_pos_left h hc
theorem r_mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  apply r_sub_nonneg.mp
  rw [← r_mul_sub]
  exact r_mul_nonneg hc (r_sub_nonneg.mpr h)
theorem r_mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [r_mul_comm a c, r_mul_comm b c]; exact r_mul_le_mul_of_nonneg_left h hc

theorem r_sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  rcases RF.lt_trichotomy 0 a with h | rfl | h
  · exact Or.inl (r_mul_pos h h)
  · rw [r_mul_zero]; exact r_le_refl 0
  · have hn : (0 : R) < -a := r_neg_pos h
    have hp := r_mul_pos hn hn
    rw [r_neg_mul_neg] at hp
    exact Or.inl hp

theorem r_sq_pos_of_ne_zero {a : R} (ha : a ≠ 0) : (0 : R) < a * a := by
  rcases RF.lt_trichotomy 0 a with h | he | h
  · exact r_mul_pos h h
  · exact False.elim (ha he.symm)
  · have hn : (0 : R) < -a := r_neg_pos h
    have hp := r_mul_pos hn hn
    rw [r_neg_mul_neg] at hp
    exact hp

theorem r_zero_lt_one : (0 : R) < (1 : R) := by
  have h1 : (1 : R) ≠ (0 : R) := Ne.symm RF.zero_ne_one
  have h := r_sq_pos_of_ne_zero h1
  rw [r_mul_one] at h; exact h

theorem r_inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < RF.inv a := by
  rcases RF.lt_trichotomy 0 (RF.inv a) with h | he | h
  · exact h
  · exfalso
    have h1 := r_mul_inv_cancel (r_ne_of_gt ha)
    rw [← he, r_mul_zero] at h1
    exact RF.zero_ne_one h1
  · exfalso
    have hn : (0 : R) < -RF.inv a := r_neg_pos h
    have hp := r_mul_pos ha hn
    rw [r_mul_neg, r_mul_inv_cancel (r_ne_of_gt ha)] at hp
    exact r_lt_asymm hp (r_neg_neg_lt r_zero_lt_one)

theorem r_div_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b :=
  r_mul_pos ha (r_inv_pos hb)

theorem r_div_lt_div_of_pos_right {a b c : R} (h : a < b) (hc : (0 : R) < c) : a / c < b / c :=
  r_mul_lt_mul_of_pos_right h (r_inv_pos hc)

theorem r_div_le_div_of_pos_right {a b c : R} (h : a ≤ b) (hc : (0 : R) < c) : a / c ≤ b / c :=
  r_mul_le_mul_of_nonneg_right h (r_le_of_lt (r_inv_pos hc))

theorem r_le_div_iff {a b c : R} (hc : (0 : R) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := r_mul_le_mul_of_nonneg_right h (r_le_of_lt hc)
    rw [r_div_mul_cancel (r_ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := r_div_le_div_of_pos_right h hc
    rw [r_mul_div_cancel (r_ne_of_gt hc)] at h1; exact h1

theorem r_div_le_iff {a b c : R} (hc : (0 : R) < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := r_mul_le_mul_of_nonneg_right h (r_le_of_lt hc)
    rw [r_div_mul_cancel (r_ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := r_div_le_div_of_pos_right h hc
    rw [r_mul_div_cancel (r_ne_of_gt hc)] at h1; exact h1

theorem r_lt_div_iff {a b c : R} (hc : (0 : R) < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := r_mul_lt_mul_of_pos_right h hc
    rw [r_div_mul_cancel (r_ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := r_div_lt_div_of_pos_right h hc
    rw [r_mul_div_cancel (r_ne_of_gt hc)] at h1; exact h1

theorem r_div_lt_iff {a b c : R} (hc : (0 : R) < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := r_mul_lt_mul_of_pos_right h hc
    rw [r_div_mul_cancel (r_ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := r_div_lt_div_of_pos_right h hc
    rw [r_mul_div_cancel (r_ne_of_gt hc)] at h1; exact h1

def rPow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => a * rPow a n

theorem rPow_pos {a : R} (ha : (0 : R) < a) : ∀ n, (0 : R) < rPow a n
  | 0 => r_zero_lt_one
  | n + 1 => r_mul_pos ha (rPow_pos ha n)

theorem rPow_nonneg {a : R} (ha : (0 : R) ≤ a) : ∀ n, (0 : R) ≤ rPow a n
  | 0 => r_le_of_lt r_zero_lt_one
  | n + 1 => r_mul_nonneg ha (rPow_nonneg ha n)

theorem rPow_mul (a b : R) : ∀ n, rPow (a * b) n = rPow a n * rPow b n
  | 0 => by simp [rPow, r_mul_one]
  | n + 1 => by
    simp only [rPow, rPow_mul a b n]
    rw [r_mul_assoc, ← r_mul_assoc b (rPow a n), r_mul_comm b (rPow a n),
        r_mul_assoc (rPow a n) b, ← r_mul_assoc]

theorem rPow_add (a : R) (m : Nat) : ∀ n, rPow a (m + n) = rPow a m * rPow a n
  | 0 => by simp [rPow, r_mul_one]
  | n + 1 => by
    rw [Nat.add_succ]
    simp only [rPow, rPow_add a m n]
    rw [← r_mul_assoc, r_mul_comm a (rPow a m), r_mul_assoc]

theorem rPow_le_rPow {a b : R} (ha : (0 : R) ≤ a) (hab : a ≤ b) : ∀ n, rPow a n ≤ rPow b n
  | 0 => r_le_refl 1
  | n + 1 => by
    have hb : (0 : R) ≤ b := r_le_trans ha hab
    exact r_le_trans (r_mul_le_mul_of_nonneg_left (rPow_le_rPow ha hab n) ha)
      (r_mul_le_mul_of_nonneg_right hab (rPow_nonneg hb n))

noncomputable def rAbs (a : R) : R :=
  if Classical.propDecidable ((0 : R) ≤ a) |>.decide then a else -a

noncomputable def rMax (a b : R) : R :=
  if Classical.propDecidable (a ≤ b) |>.decide then b else a

noncomputable def rMin (a b : R) : R :=
  if Classical.propDecidable (a ≤ b) |>.decide then a else b

theorem rMax_ge_left (a b : R) : a ≤ rMax a b := by
  unfold rMax
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]; exact r_le_refl a

theorem rMax_ge_right (a b : R) : b ≤ rMax a b := by
  unfold rMax
  by_cases h : a ≤ b
  · simp [h]; exact r_le_refl b
  · simp [h]
    rcases r_le_total a b with h1 | h2
    · exact False.elim (h h1)
    · exact h2

theorem rMax_le {a b c : R} (ha : a ≤ c) (hb : b ≤ c) : rMax a b ≤ c := by
  unfold rMax
  by_cases h : a ≤ b
  · simp [h]; exact hb
  · simp [h]; exact ha

theorem rMin_le_left (a b : R) : rMin a b ≤ a := by
  unfold rMin
  by_cases h : a ≤ b
  · simp [h]; exact r_le_refl a
  · simp [h]
    rcases r_le_total a b with h1 | h2
    · exact False.elim (h h1)
    · exact h2

theorem rMin_le_right (a b : R) : rMin a b ≤ b := by
  unfold rMin
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]; exact r_le_refl b

theorem rMin_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < rMin a b := by
  unfold rMin
  by_cases h : a ≤ b
  · simp [h]; exact ha
  · simp [h]; exact hb

theorem r_two_pos : (0 : R) < (1 : R) + 1 := r_add_pos r_zero_lt_one r_zero_lt_one

theorem r_exists_between {a b : R} (h : a < b) : ∃ c, a < c ∧ c < b := by
  let two : R := 1 + 1
  have h2 : (0 : R) < two := r_two_pos
  refine ⟨(a + b) / two, ?_, ?_⟩
  · apply (r_lt_div_iff h2).mpr
    show a * (1 + 1) < a + b
    rw [r_left_distrib, r_mul_one]
    exact r_add_lt_add_left h a
  · apply (r_div_lt_iff h2).mpr
    show a + b < b * (1 + 1)
    rw [r_left_distrib, r_mul_one]
    exact r_add_lt_add_right h b

/-! ## Section 2: Complex Arithmetic and Polynomial Evaluation -/

def cZero : Cpx R := ⟨0, 0⟩
def cOne : Cpx R := ⟨1, 0⟩
def cOfReal (x : R) : Cpx R := ⟨x, 0⟩
def cImag (ω : R) : Cpx R := ⟨0, ω⟩
def cAdd (z w : Cpx R) : Cpx R := ⟨z.re + w.re, z.im + w.im⟩
def cNeg (z : Cpx R) : Cpx R := ⟨-z.re, -z.im⟩
def cSub (z w : Cpx R) : Cpx R := ⟨z.re - w.re, z.im - w.im⟩
def cMul (z w : Cpx R) : Cpx R := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def cConj (z : Cpx R) : Cpx R := ⟨z.re, -z.im⟩
def cNormSq (z : Cpx R) : R := z.re * z.re + z.im * z.im

def cPow (z : Cpx R) : Nat → Cpx R
  | 0 => cOne
  | n + 1 => cMul z (cPow z n)

/-- Finite sum over `Fin m` in `R`. -/
def rSum : ∀ {m : Nat}, (Fin m → R) → R
  | 0, _ => 0
  | _ + 1, f => rSum (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

/-- Finite sum over `Fin m` in `Cpx R`. -/
def cSum : ∀ {m : Nat}, (Fin m → Cpx R) → Cpx R
  | 0, _ => cZero
  | _ + 1, f => cAdd (cSum (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

/-- Finite product over `Fin m` in `Cpx R`. -/
def cProd : ∀ {m : Nat}, (Fin m → Cpx R) → Cpx R
  | 0, _ => cOne
  | _ + 1, f => cMul (cProd (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

/-- Finite product over `Fin m` in `R`. -/
def rProd : ∀ {m : Nat}, (Fin m → R) → R
  | 0, _ => 1
  | _ + 1, f => rProd (fun i => f i.castSucc) * f ⟨_, Nat.lt_succ_self _⟩

/-- Evaluate a real polynomial `p(t) = ∑_{j=0}^n b_j t^{n-j}` at `z ∈ Cpx R`. -/
def cEval {n : Nat} (b : Fin (n + 1) → R) (z : Cpx R) : Cpx R :=
  cSum (fun j : Fin (n + 1) => cMul (cOfReal (b j)) (cPow z (n - j.val)))

/-- Evaluate a real polynomial `p(t) = ∑_{j=0}^n b_j t^{n-j}` at `t ∈ R`. -/
def rEval {n : Nat} (b : Fin (n + 1) → R) (t : R) : R :=
  rSum (fun j : Fin (n + 1) => b j * rPow t (n - j.val))

theorem cNormSq_nonneg (z : Cpx R) : (0 : R) ≤ cNormSq z :=
  r_add_nonneg (r_sq_nonneg z.re) (r_sq_nonneg z.im)

theorem cNormSq_ge_re_sq (z : Cpx R) : z.re * z.re ≤ cNormSq z := by
  have h := r_add_le_add_left (r_sq_nonneg z.im) (z.re * z.re)
  rw [r_add_zero] at h; exact h

theorem cNormSq_eq_zero_iff (z : Cpx R) : cNormSq z = 0 ↔ z = cZero := by
  constructor
  · intro h
    have hre : z.re = 0 := Classical.byContradiction fun hne => by
      have hp := r_sq_pos_of_ne_zero hne
      have hpos := r_add_pos_of_pos_of_nonneg hp (r_sq_nonneg z.im)
      exact r_ne_of_gt hpos h
    have him : z.im = 0 := Classical.byContradiction fun hne => by
      have hp := r_sq_pos_of_ne_zero hne
      have hpos := r_add_pos_of_nonneg_of_pos (r_sq_nonneg z.re) hp
      exact r_ne_of_gt hpos h
    cases z; simp only [cZero] at *; rw [hre, him]
  · intro h; rw [h]; simp [cNormSq, cZero, r_mul_zero, r_zero_add]

theorem cNormSq_ofReal (x : R) : cNormSq (cOfReal x) = x * x := by
  simp [cNormSq, cOfReal, r_mul_zero, r_add_zero]

theorem cNormSq_mul_aux (a b c d : R) :
    (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
    (a * a + b * b) * (c * c + d * d) := by
  have h1 : (a * c - b * d) * (a * c - b * d) =
      (a * c) * (a * c) + -((a * c) * (b * d) + (b * d) * (a * c)) + (b * d) * (b * d) := by
    rw [r_sub_mul, r_mul_sub, r_mul_sub, r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg,
        r_neg_add, r_neg_neg, r_neg_add, r_add_assoc, r_add_assoc, ← r_add_assoc (-(a * c * (b * d)))]
  have h2 : (a * d + b * c) * (a * d + b * c) =
      (a * d) * (a * d) + ((a * d) * (b * c) + (b * c) * (a * d)) + (b * c) * (b * c) := by
    rw [r_right_distrib, r_left_distrib, r_left_distrib, r_add_assoc, ← r_add_assoc (a * d * (b * c)),
        ← r_add_assoc (a * d * (a * d))]
  have hcross1 : (a * c) * (b * d) = (a * d) * (b * c) := by
    rw [r_mul_assoc, r_mul_assoc, ← r_mul_assoc c b d, r_mul_comm c b, r_mul_assoc b c d,
        r_mul_comm c d, ← r_mul_assoc b d c, r_mul_comm b d, r_mul_assoc d b c]
  have hcross2 : (b * d) * (a * c) = (b * c) * (a * d) := by
    rw [r_mul_comm (b * d) (a * c), hcross1, r_mul_comm (a * d) (b * c)]
  have hmid : -((a * c) * (b * d) + (b * d) * (a * c)) + ((a * d) * (b * c) + (b * c) * (a * d)) = 0 := by
    rw [hcross1, hcross2, r_add_left_neg]
  rw [h1, h2]
  have hrearr : ∀ (T1 T2 T3 T4 M N : R), -M + N = 0 →
      (T1 + -M + T2) + (T3 + N + T4) = (T1 + T3) + (T4 + T2) := by
    intro T1 T2 T3 T4 M N hMN
    rw [r_add_assoc T1 (-M) T2, r_add_comm (-M) T2, ← r_add_assoc T1 T2 (-M)]
    rw [r_add_assoc (T1 + T2) (-M), ← r_add_assoc (-M) (T3 + N) T4]
    rw [r_add_comm T3 N, ← r_add_assoc (-M) N T3, hMN, r_zero_add]
    rw [r_add_assoc T1 T2 (T3 + T4), r_add_comm T2 (T3 + T4), r_add_assoc T3 T4 T2, ← r_add_assoc T1 T3]
  rw [hrearr _ _ _ _ _ _ hmid]
  rw [r_right_distrib, r_left_distrib, r_left_distrib]
  have e1 : (a * c) * (a * c) = (a * a) * (c * c) := by
    rw [r_mul_assoc, ← r_mul_assoc c a c, r_mul_comm c a, r_mul_assoc a c c, ← r_mul_assoc]
  have e2 : (a * d) * (a * d) = (a * a) * (d * d) := by
    rw [r_mul_assoc, ← r_mul_assoc d a d, r_mul_comm d a, r_mul_assoc a d d, ← r_mul_assoc]
  have e3 : (b * c) * (b * c) = (b * b) * (c * c) := by
    rw [r_mul_assoc, ← r_mul_assoc c b c, r_mul_comm c b, r_mul_assoc b c c, ← r_mul_assoc]
  have e4 : (b * d) * (b * d) = (b * b) * (d * d) := by
    rw [r_mul_assoc, ← r_mul_assoc d b d, r_mul_comm d b, r_mul_assoc b d d, ← r_mul_assoc]
  rw [e1, e2, e3, e4]

theorem cNormSq_mul (z w : Cpx R) : cNormSq (cMul z w) = cNormSq z * cNormSq w :=
  cNormSq_mul_aux z.re z.im w.re w.im

theorem cNormSq_cProd : ∀ {m : Nat} (f : Fin m → Cpx R),
    cNormSq (cProd f) = rProd (fun i => cNormSq (f i))
  | 0, _ => by simp [cProd, rProd, cNormSq, cOne, r_mul_one, r_mul_zero, r_add_zero]
  | _ + 1, f => by
    simp only [cProd, rProd]
    rw [cNormSq_mul, cNormSq_cProd]

/-! ## Section 3: Sum/Product Helpers, IVT, Hurwitz Stability, Openness & Boundary Crossing -/

theorem rAbs_nonneg (a : R) : (0 : R) ≤ rAbs a := by
  unfold rAbs
  by_cases h : (0 : R) ≤ a
  · simp [h]
  · simp [h]
    rcases r_lt_or_le a 0 with hlt | hle
    · exact r_le_of_lt (r_neg_pos hlt)
    · exact False.elim (h hle)

theorem rAbs_self_le (a : R) : a ≤ rAbs a := by
  unfold rAbs
  by_cases h : (0 : R) ≤ a
  · simp [h]; exact r_le_refl a
  · simp [h]
    rcases r_lt_or_le a 0 with hlt | hle
    · exact r_le_of_lt (r_lt_trans hlt (r_neg_pos hlt))
    · exact False.elim (h hle)

theorem rAbs_neg_le (a : R) : -a ≤ rAbs a := by
  unfold rAbs
  by_cases h : (0 : R) ≤ a
  · simp [h]
    exact r_le_trans (r_neg_le_neg h) (by rw [r_neg_zero]; exact h)
  · simp [h]; exact r_le_refl (-a)

theorem rAbs_le_iff {a b : R} : rAbs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    constructor
    · have h1 := r_le_trans (rAbs_neg_le a) h
      have h2 := r_neg_le_neg h1
      rw [r_neg_neg] at h2; exact h2
    · exact r_le_trans (rAbs_self_le a) h
  · intro ⟨h1, h2⟩
    unfold rAbs
    by_cases h : (0 : R) ≤ a
    · simp [h]; exact h2
    · simp [h]
      have h3 := r_neg_le_neg h1
      rw [r_neg_neg] at h3; exact h3

theorem rAbs_lt_iff {a b : R} : rAbs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    constructor
    · have h1 := r_lt_of_le_of_lt (rAbs_neg_le a) h
      have h2 := r_neg_lt_neg h1
      rw [r_neg_neg] at h2; exact h2
    · exact r_lt_of_le_of_lt (rAbs_self_le a) h
  · intro ⟨h1, h2⟩
    unfold rAbs
    by_cases h : (0 : R) ≤ a
    · simp [h]; exact h2
    · simp [h]
      have h3 := r_neg_lt_neg h1
      rw [r_neg_neg] at h3; exact h3

theorem rAbs_sq (a : R) : rAbs a * rAbs a = a * a := by
  unfold rAbs
  by_cases h : (0 : R) ≤ a
  · simp [h]
  · simp [h]; exact r_neg_mul_neg a a

theorem rAbs_add_le (a b : R) : rAbs (a + b) ≤ rAbs a + rAbs b := by
  apply rAbs_le_iff.mpr
  constructor
  · rw [r_neg_add]
    have h1 := r_neg_le_neg (rAbs_neg_le a); rw [r_neg_neg] at h1
    have h2 := r_neg_le_neg (rAbs_neg_le b); rw [r_neg_neg] at h2
    exact r_add_le_add h1 h2
  · exact r_add_le_add (rAbs_self_le a) (rAbs_self_le b)

theorem rAbs_mul (a b : R) : rAbs (a * b) = rAbs a * rAbs b := by
  have h1 : (0 : R) ≤ rAbs (a * b) := rAbs_nonneg _
  have h2 : (0 : R) ≤ rAbs a * rAbs b := r_mul_nonneg (rAbs_nonneg a) (rAbs_nonneg b)
  have hsq : rAbs (a * b) * rAbs (a * b) = (rAbs a * rAbs b) * (rAbs a * rAbs b) := by
    rw [rAbs_sq]
    have h4 : ∀ x y : R, (x * y) * (x * y) = (x * x) * (y * y) := fun x y => by
      rw [r_mul_assoc, ← r_mul_assoc y x y, r_mul_comm y x, r_mul_assoc x y y, ← r_mul_assoc]
    rw [h4 a b, h4 (rAbs a) (rAbs b), rAbs_sq, rAbs_sq]
  rcases RF.lt_trichotomy (rAbs (a * b)) (rAbs a * rAbs b) with hlt | heq | hgt
  · exfalso
    have h3 : rAbs (a * b) * rAbs (a * b) < (rAbs a * rAbs b) * (rAbs a * rAbs b) := by
      have hp : (0 : R) < rAbs a * rAbs b := r_lt_of_le_of_lt h1 hlt
      exact r_lt_of_le_of_lt (r_mul_le_mul_of_nonneg_left (r_le_of_lt hlt) h1)
        (r_mul_lt_mul_of_pos_right hlt hp)
    exact r_ne_of_lt h3 hsq
  · exact heq
  · exfalso
    have h3 : (rAbs a * rAbs b) * (rAbs a * rAbs b) < rAbs (a * b) * rAbs (a * b) := by
      have hp : (0 : R) < rAbs (a * b) := r_lt_of_le_of_lt h2 hgt
      exact r_lt_of_le_of_lt (r_mul_le_mul_of_nonneg_left (r_le_of_lt hgt) h2)
        (r_mul_lt_mul_of_pos_right hgt hp)
    exact r_ne_of_gt h3 hsq

theorem rSum_nonneg : ∀ {m : Nat} {f : Fin m → R}, (∀ i, (0 : R) ≤ f i) → (0 : R) ≤ rSum f
  | 0, _, _ => r_le_refl 0
  | _ + 1, _, hf => r_add_nonneg (rSum_nonneg (fun i => hf i.castSucc)) (hf ⟨_, Nat.lt_succ_self _⟩)

theorem rSum_le_rSum : ∀ {m : Nat} {f g : Fin m → R}, (∀ i, f i ≤ g i) → rSum f ≤ rSum g
  | 0, _, _, _ => r_le_refl 0
  | _ + 1, _, _, h => r_add_le_add (rSum_le_rSum (fun i => h i.castSucc)) (h ⟨_, Nat.lt_succ_self _⟩)

theorem rSum_add : ∀ {m : Nat} (f g : Fin m → R), rSum (fun i => f i + g i) = rSum f + rSum g
  | 0, _, _ => (r_zero_add 0).symm
  | _ + 1, f, g => by
    simp only [rSum]
    rw [rSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have h4 : ∀ a b c d : R, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
      rw [r_add_assoc a b (c + d), ← r_add_assoc b c d, r_add_comm b c, r_add_assoc c b d, ← r_add_assoc]
    exact h4 _ _ _ _

theorem rSum_mul_left : ∀ {m : Nat} (c : R) (f : Fin m → R),
    rSum (fun i => c * f i) = c * rSum f
  | 0, c, _ => (r_mul_zero c).symm
  | _ + 1, c, f => by
    simp only [rSum]
    rw [rSum_mul_left c (fun i => f i.castSucc), r_left_distrib]

theorem rSum_mul_right : ∀ {m : Nat} (f : Fin m → R) (c : R),
    rSum (fun i => f i * c) = rSum f * c
  | 0, _, c => (r_zero_mul c).symm
  | _ + 1, f, c => by
    simp only [rSum]
    rw [rSum_mul_right (fun i => f i.castSucc) c, r_right_distrib]

theorem rSum_congr : ∀ {m : Nat} {f g : Fin m → R}, (∀ i, f i = g i) → rSum f = rSum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [rSum]
    rw [rSum_congr (fun i => h i.castSucc), h ⟨_, Nat.lt_succ_self _⟩]

theorem rProd_nonneg : ∀ {m : Nat} {f : Fin m → R}, (∀ i, (0 : R) ≤ f i) → (0 : R) ≤ rProd f
  | 0, _, _ => r_le_of_lt r_zero_lt_one
  | _ + 1, _, hf => r_mul_nonneg (rProd_nonneg (fun i => hf i.castSucc)) (hf ⟨_, Nat.lt_succ_self _⟩)

theorem rProd_le_rProd : ∀ {m : Nat} {f g : Fin m → R},
    (∀ i, (0 : R) ≤ f i) → (∀ i, f i ≤ g i) → rProd f ≤ rProd g
  | 0, _, _, _, _ => r_le_refl 1
  | _ + 1, f, g, hf, hfg => by
    simp only [rProd]
    have h1 := rProd_le_rProd (fun i => hf i.castSucc) (fun i => hfg i.castSucc)
    have h2 : (0 : R) ≤ rProd (fun i => f i.castSucc) := rProd_nonneg (fun i => hf i.castSucc)
    have h3 : (0 : R) ≤ g ⟨_, Nat.lt_succ_self _⟩ := r_le_trans (hf _) (hfg _)
    exact r_le_trans (r_mul_le_mul_of_nonneg_left (hfg _) h2) (r_mul_le_mul_of_nonneg_right h1 h3)

theorem rProd_const : ∀ {m : Nat} (c : R), rProd (fun _ : Fin m => c) = rPow c m
  | 0, _ => rfl
  | m + 1, c => by
    simp only [rProd, rPow]
    rw [rProd_const c, r_mul_comm]

theorem rSum_ge_single : ∀ {m : Nat} {f : Fin m → R} (_hf : ∀ i, (0 : R) ≤ f i) (k : Fin m),
    f k ≤ rSum f
  | 0, _, _, k => Fin.elim0 k
  | m + 1, f, hf, ⟨k, hk⟩ => by
    simp only [rSum]
    by_cases h : k = m
    · subst h
      have h1 := r_add_le_add_right (rSum_nonneg (fun i => hf i.castSucc)) (f ⟨k, hk⟩)
      rw [r_zero_add] at h1; exact h1
    · have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) h
      have ih := rSum_ge_single (f := fun i : Fin m => f i.castSucc) (fun i => hf i.castSucc) ⟨k, hlt⟩
      have h1 := r_add_le_add ih (r_le_refl (f ⟨m, Nat.lt_succ_self m⟩))
      have h2 := r_add_le_add_left (hf ⟨m, Nat.lt_succ_self m⟩) (f ⟨k, hk⟩)
      rw [r_add_zero] at h2
      exact r_le_trans h2 h1

-- Complex algebra helpers
theorem cAdd_comm (z w : Cpx R) : cAdd z w = cAdd w z := by
  simp only [cAdd, r_add_comm]
theorem cAdd_assoc (a b c : Cpx R) : cAdd (cAdd a b) c = cAdd a (cAdd b c) := by
  simp only [cAdd, r_add_assoc]
theorem cZero_add (z : Cpx R) : cAdd cZero z = z := by
  cases z; simp only [cAdd, cZero, r_zero_add]
theorem cAdd_zero (z : Cpx R) : cAdd z cZero = z := by
  cases z; simp only [cAdd, cZero, r_add_zero]
theorem cMul_zero (z : Cpx R) : cMul z cZero = cZero := by
  simp only [cMul, cZero, r_mul_zero, r_sub_self, r_zero_add]
theorem cZero_mul (z : Cpx R) : cMul cZero z = cZero := by
  simp only [cMul, cZero, r_zero_mul, r_sub_self, r_zero_add]
theorem cMul_ofReal_add (a b : R) (z : Cpx R) :
    cMul (cOfReal (a + b)) z = cAdd (cMul (cOfReal a) z) (cMul (cOfReal b) z) := by
  simp only [cMul, cOfReal, cAdd, r_zero_mul, r_sub_eq_add_neg, r_neg_zero, r_add_zero, r_right_distrib]
theorem cMul_ofReal_mul (a b : R) (z : Cpx R) :
    cMul (cOfReal (a * b)) z = cMul (cOfReal a) (cMul (cOfReal b) z) := by
  simp only [cMul, cOfReal, r_zero_mul, r_sub_eq_add_neg, r_neg_zero, r_add_zero, r_mul_assoc]
theorem cMul_left_distrib (z w₁ w₂ : Cpx R) :
    cMul z (cAdd w₁ w₂) = cAdd (cMul z w₁) (cMul z w₂) := by
  simp only [cMul, cAdd, r_left_distrib, r_sub_eq_add_neg, r_neg_add]
  have h4 : ∀ a b c d : R, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
    rw [r_add_assoc a b (c + d), ← r_add_assoc b c d, r_add_comm b c, r_add_assoc c b d, ← r_add_assoc]
  rw [h4 (z.re * w₁.re) (z.re * w₂.re) (-(z.im * w₁.im)) (-(z.im * w₂.im)),
      h4 (z.re * w₁.im) (z.re * w₂.im) (z.im * w₁.re) (z.im * w₂.re)]

theorem cSum_add : ∀ {m : Nat} (f g : Fin m → Cpx R),
    cSum (fun i => cAdd (f i) (g i)) = cAdd (cSum f) (cSum g)
  | 0, _, _ => (cZero_add cZero).symm
  | _ + 1, f, g => by
    simp only [cSum]
    rw [cSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [cAdd_assoc, ← cAdd_assoc (cSum (fun i => g i.castSucc)) (f _),
        cAdd_comm (cSum (fun i => g i.castSucc)) (f _), cAdd_assoc (f _), ← cAdd_assoc]

theorem cSum_mul_left : ∀ {m : Nat} (z : Cpx R) (f : Fin m → Cpx R),
    cSum (fun i => cMul z (f i)) = cMul z (cSum f)
  | 0, z, _ => (cMul_zero z).symm
  | _ + 1, z, f => by
    simp only [cSum]
    rw [cSum_mul_left z (fun i => f i.castSucc), cMul_left_distrib]

theorem cEval_lincomb {n : Nat} (a c : Fin (n + 1) → R) (k : R) (z : Cpx R) :
    cEval (fun j => a j + k * c j) z = cAdd (cEval a z) (cMul (cOfReal k) (cEval c z)) := by
  unfold cEval
  rw [← cSum_mul_left]
  have h : (fun j : Fin (n + 1) => cMul (cOfReal (a j + k * c j)) (cPow z (n - j.val))) =
      (fun j => cAdd (cMul (cOfReal (a j)) (cPow z (n - j.val)))
                     (cMul (cOfReal k) (cMul (cOfReal (c j)) (cPow z (n - j.val))))) := by
    funext j
    rw [cMul_ofReal_add, cMul_ofReal_mul]
  rw [h, cSum_add]

theorem cPow_ofReal (t : R) : ∀ m, cPow (cOfReal t) m = cOfReal (rPow t m)
  | 0 => rfl
  | m + 1 => by
    simp only [cPow, rPow]
    rw [cPow_ofReal t m]
    simp only [cMul, cOfReal, r_mul_zero, r_zero_mul, r_sub_eq_add_neg, r_neg_zero, r_add_zero]

theorem cSum_ofReal : ∀ {m : Nat} (f : Fin m → R), cSum (fun i => cOfReal (f i)) = cOfReal (rSum f)
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [cSum, rSum]
    rw [cSum_ofReal (fun i => f i.castSucc)]
    simp only [cAdd, cOfReal, r_zero_add]

theorem cEval_ofReal {n : Nat} (b : Fin (n + 1) → R) (t : R) :
    cEval b (cOfReal t) = cOfReal (rEval b t) := by
  unfold cEval rEval
  rw [← cSum_ofReal]
  have h : (fun j : Fin (n + 1) => cMul (cOfReal (b j)) (cPow (cOfReal t) (n - j.val))) =
      (fun j => cOfReal (b j * rPow t (n - j.val))) := by
    funext j
    rw [cPow_ofReal]
    simp only [cMul, cOfReal, r_mul_zero, r_zero_mul, r_sub_eq_add_neg, r_neg_zero, r_add_zero]
  rw [h]

theorem rEval_zero {n : Nat} (b : Fin (n + 1) → R) : rEval b 0 = b ⟨n, Nat.lt_succ_self n⟩ := by
  unfold rEval
  -- Every term with j < n has rPow 0 (n - j) = 0; term j = n has rPow 0 0 = 1.
  have hpow0 : ∀ m, 0 < m → rPow (0 : R) m = 0 := by
    intro m hm
    cases m with
    | zero => exact False.elim (Nat.lt_irrefl 0 hm)
    | succ k => simp [rPow, r_zero_mul]
  have hsum0 : ∀ {m : Nat} (f : Fin m → R), (∀ i, f i = 0) → rSum f = 0 := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro f hf
      simp only [rSum]
      rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf ⟨k, Nat.lt_succ_self k⟩, r_zero_add]
  simp only [rSum]
  have hpref : rSum (fun i : Fin n => b i.castSucc * rPow (0 : R) (n - i.castSucc.val)) = 0 := by
    apply hsum0
    intro i
    simp only [Fin.val_castSucc]
    rw [hpow0 (n - i.val) (Nat.sub_pos_of_lt i.isLt), r_mul_zero]
  rw [hpref, r_zero_add, Nat.sub_self]
  simp [rPow, r_mul_one]

theorem cEval_zero {n : Nat} (b : Fin (n + 1) → R) :
    cEval b cZero = cOfReal (b ⟨n, Nat.lt_succ_self n⟩) := by
  change cEval b (cOfReal 0) = _
  rw [cEval_ofReal, rEval_zero]

-- Lipschitz continuity of rEval on bounded intervals, and IVT for polynomials!
theorem rPow_sub_bound (x y M : R) (hM : (1 : R) ≤ M)
    (hx : rAbs x ≤ M) (hy : rAbs y ≤ M) :
    ∀ m : Nat, rAbs (rPow x m - rPow y m) ≤
      rAbs (x - y) * rSum (fun _ : Fin m => rPow M m)
  | 0 => by
    simp only [rPow, r_sub_self, rSum, r_mul_zero]
    unfold rAbs; simp [r_le_refl]
  | m + 1 => by
    have hMpos : (0 : R) ≤ M := r_le_trans (r_le_of_lt r_zero_lt_one) hM
    -- x^(m+1) - y^(m+1) = (x - y) * x^m + y * (x^m - y^m)
    have hsplit : rPow x (m + 1) - rPow y (m + 1) =
        (x - y) * rPow x m + y * (rPow x m - rPow y m) := by
      simp only [rPow]
      rw [r_sub_mul, r_mul_sub, r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg,
          r_add_assoc, ← r_add_assoc (-(y * rPow x m)) (y * rPow x m), r_add_left_neg, r_zero_add]
    rw [hsplit]
    have h1 := rAbs_add_le ((x - y) * rPow x m) (y * (rPow x m - rPow y m))
    rw [rAbs_mul, rAbs_mul] at h1
    have hpow_le : ∀ (t : R) (k : Nat), rAbs t ≤ M → rAbs (rPow t k) ≤ rPow M k := by
      intro t k ht
      induction k with
      | zero => simp only [rPow]; unfold rAbs; simp [r_le_of_lt r_zero_lt_one, r_le_refl]
      | succ k ih =>
        simp only [rPow]; rw [rAbs_mul]
        exact r_le_trans (r_mul_le_mul_of_nonneg_left ih (rAbs_nonneg t))
          (r_mul_le_mul_of_nonneg_right ht (rPow_nonneg hMpos k))
    have hxpow : rAbs (rPow x m) ≤ rPow M m := hpow_le x m hx
    have hMm : rPow M m ≤ rPow M (m + 1) := by
      simp only [rPow]
      have h2 := r_mul_le_mul_of_nonneg_right hM (rPow_nonneg hMpos m)
      rw [r_one_mul] at h2; exact h2
    have hterm1 : rAbs (x - y) * rAbs (rPow x m) ≤ rAbs (x - y) * rPow M (m + 1) :=
      r_mul_le_mul_of_nonneg_left (r_le_trans hxpow hMm) (rAbs_nonneg _)
    have ih := rPow_sub_bound x y M hM hx hy m
    have hterm2 : rAbs y * rAbs (rPow x m - rPow y m) ≤
        rAbs (x - y) * rSum (fun _ : Fin m => rPow M (m + 1)) := by
      have ha := r_mul_le_mul_of_nonneg_left ih (rAbs_nonneg y)
      have hsn : (0 : R) ≤ rSum (fun _ : Fin m => rPow M m) :=
        rSum_nonneg (fun _ => rPow_nonneg hMpos m)
      have hb := r_mul_le_mul_of_nonneg_right hy (r_mul_nonneg (rAbs_nonneg (x - y)) hsn)
      have hc := r_le_trans ha hb
      rw [← r_mul_assoc, r_mul_comm M (rAbs (x - y)), r_mul_assoc, ← rSum_mul_left] at hc
      exact hc
    have htot := r_le_trans h1 (r_add_le_add hterm1 hterm2)
    simp only [rSum]
    rw [r_left_distrib, r_add_comm (rAbs (x - y) * rSum (fun _ : Fin m => rPow M (m + 1)))]
    exact htot

theorem rEval_continuous {n : Nat} (b : Fin (n + 1) → R) (x₀ ε : R) (hε : (0 : R) < ε) :
    ∃ δ : R, (0 : R) < δ ∧ ∀ x, rAbs (x - x₀) < δ → rAbs (rEval b x - rEval b x₀) < ε := by
  -- Use M = 1 + rAbs x₀ + 1
  let M : R := (1 : R) + rAbs x₀ + 1
  have hM1 : (1 : R) ≤ M := by
    have h1 := r_add_le_add_left (r_add_nonneg (rAbs_nonneg x₀) (r_le_of_lt r_zero_lt_one)) (1 : R)
    rw [r_add_zero] at h1
    show (1 : R) ≤ (1 : R) + rAbs x₀ + 1
    rw [r_add_assoc]; exact h1
  have hMpos : (0 : R) ≤ M := r_le_trans (r_le_of_lt r_zero_lt_one) hM1
  let L : R := 1 + rSum (fun j : Fin (n + 1) =>
    rAbs (b j) * rSum (fun _ : Fin (n - j.val) => rPow M (n - j.val)))
  have hLpos : (0 : R) < L := by
    apply r_add_pos_of_pos_of_nonneg r_zero_lt_one
    apply rSum_nonneg; intro j
    exact r_mul_nonneg (rAbs_nonneg _) (rSum_nonneg (fun _ => rPow_nonneg hMpos _))
  let δ : R := rMin 1 (ε / L)
  have hδpos : (0 : R) < δ := rMin_pos r_zero_lt_one (r_div_pos hε hLpos)
  refine ⟨δ, hδpos, ?_⟩
  intro x hx
  have hx1 : rAbs (x - x₀) < 1 := r_lt_of_lt_of_le hx (rMin_le_left _ _)
  have hxL : rAbs (x - x₀) < ε / L := r_lt_of_lt_of_le hx (rMin_le_right _ _)
  have hx0M : rAbs x₀ ≤ M := by
    have h1 := r_add_le_add_right (r_le_of_lt r_zero_lt_one) (rAbs x₀)
    have h2 := r_add_le_add_left (r_le_of_lt r_zero_lt_one) (1 + rAbs x₀)
    rw [r_zero_add] at h1; rw [r_add_zero] at h2
    exact r_le_trans h1 h2
  have hxM : rAbs x ≤ M := by
    have hsplit : x = (x - x₀) + x₀ := by
      rw [r_sub_eq_add_neg, r_add_assoc, r_add_left_neg, r_add_zero]
    have h1 : rAbs x ≤ rAbs (x - x₀) + rAbs x₀ := by
      conv => lhs; rw [hsplit]
      exact rAbs_add_le _ _
    have h2 : rAbs (x - x₀) + rAbs x₀ ≤ 1 + rAbs x₀ :=
      r_add_le_add_right (r_le_of_lt hx1) (rAbs x₀)
    have h3 : 1 + rAbs x₀ ≤ M := by
      have ha := r_add_le_add_left (r_le_of_lt r_zero_lt_one) (1 + rAbs x₀)
      rw [r_add_zero] at ha; exact ha
    exact r_le_trans h1 (r_le_trans h2 h3)
  -- Bound |rEval b x - rEval b x₀| ≤ |x - x₀| * (L - 1)
  have hsub : rEval b x - rEval b x₀ =
      rSum (fun j : Fin (n + 1) => b j * (rPow x (n - j.val) - rPow x₀ (n - j.val))) := by
    unfold rEval
    have hdiff : ∀ {m : Nat} (f g : Fin m → R), rSum f - rSum g = rSum (fun i => f i - g i) := by
      intro m; induction m with
      | zero => intro _ _; simp [rSum, r_sub_self]
      | succ k ih =>
        intro f g
        simp only [rSum, ← ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
        rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg, r_neg_add]
        rw [r_add_assoc, ← r_add_assoc (f _) (-(rSum (fun i => g i.castSucc))),
            r_add_comm (f _) (-(rSum (fun i => g i.castSucc))), r_add_assoc (-(rSum _)), ← r_add_assoc]
    rw [hdiff]
    apply rSum_congr; intro j; rw [r_mul_sub]
  have hrAbs_sum : ∀ {m : Nat} (f : Fin m → R), rAbs (rSum f) ≤ rSum (fun i => rAbs (f i)) := by
    intro m; induction m with
    | zero => intro _; simp only [rSum]; unfold rAbs; simp [r_le_refl]
    | succ k ih =>
      intro f; simp only [rSum]
      exact r_le_trans (rAbs_add_le _ _) (r_add_le_add_right (ih _) _)
  rw [hsub]
  have hb1 := hrAbs_sum (fun j : Fin (n + 1) => b j * (rPow x (n - j.val) - rPow x₀ (n - j.val)))
  have hb2 : rSum (fun j : Fin (n + 1) => rAbs (b j * (rPow x (n - j.val) - rPow x₀ (n - j.val)))) ≤
      rAbs (x - x₀) * rSum (fun j : Fin (n + 1) =>
        rAbs (b j) * rSum (fun _ : Fin (n - j.val) => rPow M (n - j.val))) := by
    rw [← rSum_mul_left]
    apply rSum_le_rSum; intro j
    rw [rAbs_mul]
    have hp := rPow_sub_bound x x₀ M hM1 hxM hx0M (n - j.val)
    have hmul := r_mul_le_mul_of_nonneg_left hp (rAbs_nonneg (b j))
    rw [← r_mul_assoc, r_mul_comm (rAbs (b j)) (rAbs (x - x₀)), r_mul_assoc] at hmul
    exact hmul
  have hb3 : rSum (fun j : Fin (n + 1) =>
        rAbs (b j) * rSum (fun _ : Fin (n - j.val) => rPow M (n - j.val))) ≤ L := by
    have h1 := r_add_le_add_right (r_le_of_lt r_zero_lt_one)
      (rSum (fun j : Fin (n + 1) => rAbs (b j) * rSum (fun _ : Fin (n - j.val) => rPow M (n - j.val))))
    rw [r_zero_add] at h1; exact h1
  have hb4 := r_le_trans hb1 (r_le_trans hb2 (r_mul_le_mul_of_nonneg_left hb3 (rAbs_nonneg _)))
  have hb5 : rAbs (x - x₀) * L < ε := (r_lt_div_iff hLpos).mp hxL
  exact r_lt_of_le_of_lt hb4 hb5

/-- Intermediate Value Theorem for real polynomials. -/
theorem rEval_ivt {n : Nat} (b : Fin (n + 1) → R) {u v : R} (huv : u ≤ v)
    (hu : rEval b u ≤ 0) (hv : (0 : R) ≤ rEval b v) :
    ∃ t, u ≤ t ∧ t ≤ v ∧ rEval b t = 0 := by
  let S : R → Prop := fun x => u ≤ x ∧ x ≤ v ∧ rEval b x ≤ 0
  have hne : ∃ x, S x := ⟨u, r_le_refl u, huv, hu⟩
  have hbd : ∃ w, ∀ x, S x → x ≤ w := ⟨v, fun _ hx => hx.2.1⟩
  obtain ⟨t, hsup, hmin⟩ := RF.exists_sup S hne hbd
  have hut : u ≤ t := hsup u ⟨r_le_refl u, huv, hu⟩
  have htv : t ≤ v := hmin v (fun _ hx => hx.2.1)
  refine ⟨t, hut, htv, ?_⟩
  rcases RF.lt_trichotomy (rEval b t) 0 with hlt | heq | hgt
  · exfalso
    -- rEval b t < 0, so t < v (since rEval b v ≥ 0)
    have hltv : t < v := by
      rcases htv with h | he
      · exact h
      · rw [he] at hlt; exact False.elim (r_not_lt_of_le hv hlt)
    have hε : (0 : R) < -rEval b t := r_neg_pos hlt
    obtain ⟨δ, hδpos, hcont⟩ := rEval_continuous b t (-rEval b t) hε
    let step := rMin ((v - t) / (1 + 1)) (δ / (1 + 1))
    have hstep_pos : (0 : R) < step :=
      rMin_pos (r_div_pos (r_sub_pos.mpr hltv) r_two_pos) (r_div_pos hδpos r_two_pos)
    let x := t + step
    have htx : t < x := by
      have h := r_add_lt_add_left hstep_pos t; rw [r_add_zero] at h; exact h
    have hxv : x ≤ v := by
      have h1 : step ≤ (v - t) / (1 + 1) := rMin_le_left _ _
      have h2 : (v - t) / (1 + 1) < v - t := by
        apply (r_div_lt_iff r_two_pos).mpr
        rw [r_left_distrib, r_mul_one]
        have h := r_add_lt_add_left (r_sub_pos.mpr hltv) (v - t); rw [r_add_zero] at h; exact h
      have h3 := r_add_lt_add_left (r_lt_of_le_of_lt h1 h2) t
      rw [r_sub_eq_add_neg, r_add_comm v (-t), ← r_add_assoc, r_add_right_neg, r_zero_add] at h3
      exact r_le_of_lt h3
    have hxd : rAbs (x - t) < δ := by
      have hsub : x - t = step := by
        show (t + step) - t = step
        rw [r_sub_eq_add_neg, r_add_comm t step, r_add_assoc, r_add_right_neg, r_add_zero]
      rw [hsub]
      have h1 : step ≤ δ / (1 + 1) := rMin_le_right _ _
      have h2 : δ / (1 + 1) < δ := by
        apply (r_div_lt_iff r_two_pos).mpr
        rw [r_left_distrib, r_mul_one]
        have h := r_add_lt_add_left hδpos δ; rw [r_add_zero] at h; exact h
      have h3 : rAbs step = step := by unfold rAbs; simp [r_le_of_lt hstep_pos]
      rw [h3]; exact r_lt_of_le_of_lt h1 h2
    have hfx : rEval b x < 0 := by
      have hc := (rAbs_lt_iff.mp (hcont x hxd)).2
      have h1 := r_add_lt_add_right hc (rEval b t)
      rw [r_sub_eq_add_neg, r_add_assoc, r_add_left_neg, r_add_zero] at h1
      exact h1
    have hxS : S x := ⟨r_le_trans hut (r_le_of_lt htx), hxv, r_le_of_lt hfx⟩
    exact r_not_le_of_lt htx (hsup x hxS)
  · exact heq
  · exfalso
    -- rEval b t > 0, so u < t (since rEval b u ≤ 0)
    have hutu : u < t := by
      rcases hut with h | he
      · exact h
      · rw [← he] at hgt; exact False.elim (r_not_lt_of_le hu hgt)
    obtain ⟨δ, hδpos, hcont⟩ := rEval_continuous b t (rEval b t) hgt
    let step := rMin ((t - u) / (1 + 1)) (δ / (1 + 1))
    have hstep_pos : (0 : R) < step :=
      rMin_pos (r_div_pos (r_sub_pos.mpr hutu) r_two_pos) (r_div_pos hδpos r_two_pos)
    let w := t - step
    have hwt : w < t := by
      have h := r_add_lt_add_left (r_neg_neg_lt hstep_pos) t; rw [r_add_zero] at h; exact h
    have hw_ub : ∀ x, S x → x ≤ w := by
      intro x hxS
      rcases r_lt_or_le w x with hwx | hxw
      · exfalso
        have hxt : x ≤ t := hsup x hxS
        have hxd : rAbs (x - t) < δ := by
          apply rAbs_lt_iff.mpr
          constructor
          · have h1 : -step < x - t := by
              have ha : (t - step) + -t < x + -t := r_add_lt_add_right hwx (-t)
              rw [r_sub_eq_add_neg, r_add_comm t (-step), r_add_assoc, r_add_right_neg, r_add_zero] at ha
              exact ha
            have h2 : step < δ := by
              have ha : step ≤ δ / (1 + 1) := rMin_le_right _ _
              have hb : δ / (1 + 1) < δ := by
                apply (r_div_lt_iff r_two_pos).mpr
                rw [r_left_distrib, r_mul_one]
                have h := r_add_lt_add_left hδpos δ; rw [r_add_zero] at h; exact h
              exact r_lt_of_le_of_lt ha hb
            exact r_lt_trans (r_neg_lt_neg h2) h1
          · have h1 : x - t ≤ 0 := by
              have ha := r_add_le_add_right hxt (-t); rw [r_add_right_neg] at ha; exact ha
            exact r_lt_of_le_of_lt h1 hδpos
        have hc := (rAbs_lt_iff.mp (hcont x hxd)).1
        have h1 := r_add_lt_add_right hc (rEval b t)
        rw [r_add_left_neg, r_sub_eq_add_neg, r_add_assoc, r_add_left_neg, r_add_zero] at h1
        exact r_not_lt_of_le hxS.2.2 h1
      · exact hxw
    exact r_not_le_of_lt hwt (hmin w hw_ub)

/-- For large `t > 0`, a polynomial with positive leading coefficient `b 0 > 0` takes positive value. -/
theorem rEval_pos_large {n : Nat} (b : Fin (n + 1) → R) (hb0 : (0 : R) < b ⟨0, Nat.zero_lt_succ n⟩) :
    ∃ T : R, (0 : R) < T ∧ (0 : R) < rEval b T := by
  let S : R := rSum (fun j : Fin (n + 1) => rAbs (b j))
  let T : R := 1 + S / b ⟨0, Nat.zero_lt_succ n⟩
  have hSnonneg : (0 : R) ≤ S := rSum_nonneg (fun _ => rAbs_nonneg _)
  have hTgt1 : (1 : R) ≤ T := by
    have h := r_add_le_add_left (r_mul_nonneg hSnonneg (r_le_of_lt (r_inv_pos hb0))) (1 : R)
    rw [r_add_zero] at h; exact h
  have hTpos : (0 : R) < T := r_lt_of_lt_of_le r_zero_lt_one hTgt1
  refine ⟨T, hTpos, ?_⟩
  cases n with
  | zero =>
    unfold rEval; simp only [rSum, Nat.sub_self, rPow, r_mul_one, r_zero_add]
    exact hb0
  | succ m =>
    -- Separate j = 0 from j = 1..m+1
    have hsplit : ∀ {k : Nat} (f : Fin (k + 1) → R),
        rSum f = f ⟨0, Nat.zero_lt_succ k⟩ + rSum (fun i : Fin k => f i.succ) := by
      intro k; induction k with
      | zero => intro f; simp [rSum, r_zero_add, r_add_zero]
      | succ k ih =>
        intro f
        change rSum (fun i : Fin (k + 1) => f i.castSucc) + f ⟨k + 1, Nat.lt_succ_self _⟩ = _
        rw [ih (fun i => f i.castSucc), r_add_assoc]
        rfl
    unfold rEval
    rw [hsplit]
    -- Show -rSum_{j≥1} ≤ |rSum_{j≥1}| ≤ S * T^m < b_0 * T^(m+1)
    have htail_bound : -(rSum (fun i : Fin (m + 1) => b i.succ * rPow T (m + 1 - i.succ.val))) ≤
        S * rPow T m := by
      have h1 : ∀ {k : Nat} (f : Fin k → R), -rSum f ≤ rSum (fun i => rAbs (f i)) := by
        intro k; induction k with
        | zero => intro _; simp [rSum, r_neg_zero, r_le_refl]
        | succ k ih =>
          intro f; simp only [rSum, r_neg_add]
          exact r_add_le_add (ih _) (rAbs_neg_le _)
      have h2 := h1 (fun i : Fin (m + 1) => b i.succ * rPow T (m + 1 - i.succ.val))
      have h3 : rSum (fun i : Fin (m + 1) => rAbs (b i.succ * rPow T (m + 1 - i.succ.val))) ≤
          rSum (fun i : Fin (m + 1) => rAbs (b i.succ) * rPow T m) := by
        apply rSum_le_rSum; intro i
        rw [rAbs_mul]
        have hpow_abs : rAbs (rPow T (m + 1 - i.succ.val)) = rPow T (m + 1 - i.succ.val) := by
          unfold rAbs; simp [r_le_of_lt (rPow_pos hTpos _)]
        rw [hpow_abs]
        have hpow_mono : ∀ p q, p ≤ q → rPow T p ≤ rPow T q := by
          intro p q hpq
          have hd : ∃ d, p + d = q := ⟨q - p, Nat.add_sub_of_le hpq⟩
          obtain ⟨d, rfl⟩ := hd
          rw [rPow_add]
          have hTd : ∀ d, (1 : R) ≤ rPow T d := by
            intro d; induction d with
            | zero => exact r_le_refl 1
            | succ d ihd =>
              simp only [rPow]
              have h := r_mul_le_mul_of_nonneg_left ihd (r_le_of_lt hTpos)
              rw [r_mul_one] at h; exact r_le_trans hTgt1 h
          have h := r_mul_le_mul_of_nonneg_left (hTd d) (r_le_of_lt (rPow_pos hTpos p))
          rw [r_mul_one] at h; exact h
        have hsub_le : m + 1 - i.succ.val ≤ m := by simp only [Fin.val_succ]; omega
        exact r_mul_le_mul_of_nonneg_left (hpow_mono _ m hsub_le) (rAbs_nonneg _)
      rw [rSum_mul_right] at h3
      have h4 : rSum (fun i : Fin (m + 1) => rAbs (b i.succ)) ≤ S := by
        change _ ≤ rSum (fun j : Fin (m + 2) => rAbs (b j))
        rw [hsplit (fun j : Fin (m + 2) => rAbs (b j))]
        have h := r_add_le_add_right (rAbs_nonneg (b ⟨0, Nat.zero_lt_succ (m + 1)⟩))
          (rSum (fun i : Fin (m + 1) => rAbs (b i.succ)))
        rw [r_zero_add] at h; exact h
      exact r_le_trans h2 (r_le_trans h3 (r_mul_le_mul_of_nonneg_right h4 (r_le_of_lt (rPow_pos hTpos m))))
    have hlead_gt : S * rPow T m < b ⟨0, Nat.zero_lt_succ (m + 1)⟩ * rPow T (m + 1) := by
      simp only [rPow]
      rw [← r_mul_assoc]
      apply r_mul_lt_mul_of_pos_right _ (rPow_pos hTpos m)
      show S < b ⟨0, Nat.zero_lt_succ (m + 1)⟩ * (1 + S / b ⟨0, Nat.zero_lt_succ (m + 1)⟩)
      rw [r_left_distrib, r_mul_one, r_mul_comm (b ⟨0, _⟩), r_div_mul_cancel (r_ne_of_gt hb0)]
      have h := r_add_lt_add_right hb0 S; rw [r_zero_add] at h; exact h
    have hlt := r_lt_of_le_of_lt htail_bound hlead_gt
    simp only [Nat.sub_zero]
    have hadd := r_add_lt_add_right hlt (rSum (fun i : Fin (m + 1) => b i.succ * rPow T (m + 1 - i.succ.val)))
    rw [r_add_left_neg] at hadd; exact hadd

/-- Fundamental Theorem of Algebra for polynomials over `R` in `Cpx R`. -/
class HasFTA (R : Type) [RealField R] where
  fta : ∀ (n : Nat) (b : Fin (n + 1) → R), b ⟨0, Nat.zero_lt_succ n⟩ ≠ 0 →
    ∃ roots : Fin n → Cpx R, ∀ z : Cpx R,
      cEval b z = cMul (cOfReal (b ⟨0, Nat.zero_lt_succ n⟩))
        (cProd (fun r => cSub z (roots r)))

/-- Definition 1 (Aguirre-Hernández et al., 2018): A real polynomial of degree `n` with positive
    leading coefficient is Hurwitz if all its complex roots have strictly negative real part. -/
def IsHurwitz {n : Nat} (b : Fin (n + 1) → R) : Prop :=
  (0 : R) < b ⟨0, Nat.zero_lt_succ n⟩ ∧ ∀ z : Cpx R, cEval b z = cZero → z.re < 0

/-- Every Hurwitz polynomial has strictly positive constant term `b n > 0`. -/
theorem hurwitz_const_pos {n : Nat} {b : Fin (n + 1) → R} (hb : IsHurwitz b) :
    (0 : R) < b ⟨n, Nat.lt_succ_self n⟩ := by
  rcases RF.lt_trichotomy 0 (b ⟨n, Nat.lt_succ_self n⟩) with hpos | hzero | hneg
  · exact hpos
  · exfalso
    have h0 : cEval b cZero = cZero := by
      rw [cEval_zero, ← hzero]; rfl
    have hlt := hb.2 cZero h0
    exact r_lt_irrefl 0 hlt
  · exfalso
    obtain ⟨T, hTpos, hTval⟩ := rEval_pos_large b hb.1
    have hu : rEval b 0 ≤ 0 := by rw [rEval_zero]; exact r_le_of_lt hneg
    obtain ⟨t, ht0, _, hrt⟩ := rEval_ivt b (r_le_of_lt hTpos) hu (r_le_of_lt hTval)
    have hcz : cEval b (cOfReal t) = cZero := by rw [cEval_ofReal, hrt]; rfl
    have hlt := hb.2 (cOfReal t) hcz
    exact r_not_lt_of_le ht0 hlt

/-- Every Hurwitz polynomial splits over `Cpx R` with all roots in the open left half-plane. -/
theorem hurwitz_splits [FTA : HasFTA R] {n : Nat} {b : Fin (n + 1) → R} (hb : IsHurwitz b) :
    ∃ roots : Fin n → Cpx R,
      (∀ r : Fin n, (roots r).re < 0) ∧
      ∀ z : Cpx R, cEval b z = cMul (cOfReal (b ⟨0, Nat.zero_lt_succ n⟩))
        (cProd (fun r => cSub z (roots r))) := by
  obtain ⟨roots, hfac⟩ := FTA.fta n b (r_ne_of_gt hb.1)
  refine ⟨roots, ?_, hfac⟩
  intro r
  apply hb.2 (roots r)
  rw [hfac (roots r)]
  have hprod0 : ∀ {m : Nat} (f : Fin m → Cpx R) (k : Fin m), f k = cZero → cProd f = cZero := by
    intro m; induction m with
    | zero => intro _ k _; exact Fin.elim0 k
    | succ m ih =>
      intro f ⟨k, hk⟩ hfk
      simp only [cProd]
      by_cases h : k = m
      · subst h; rw [hfk, cMul_zero]
      · have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) h
        rw [ih (fun i => f i.castSucc) ⟨k, hlt⟩ hfk, cZero_mul]
  have hsub0 : cSub (roots r) (roots r) = cZero := by
    simp only [cSub, cZero, r_sub_self]
  rw [hprod0 (fun i => cSub (roots r) (roots i)) r hsub0, cMul_zero]

/-- Elementary algebraic lower bound on `|p(z)|^2` for a Hurwitz polynomial on `Re(z) ≥ 0`. -/
theorem hurwitz_normSq_lower_re [FTA : HasFTA R] {n : Nat} {b : Fin (n + 1) → R}
    (hb : IsHurwitz b) (z : Cpx R) (hz : (0 : R) ≤ z.re) :
    b ⟨0, Nat.zero_lt_succ n⟩ * b ⟨0, Nat.zero_lt_succ n⟩ * rPow (z.re * z.re) n ≤
    cNormSq (cEval b z) := by
  obtain ⟨roots, hroots, hfac⟩ := hurwitz_splits hb
  rw [hfac z, cNormSq_mul, cNormSq_ofReal, cNormSq_cProd]
  apply r_mul_le_mul_of_nonneg_left _ (r_sq_nonneg _)
  rw [← rProd_const]
  apply rProd_le_rProd (fun _ => r_sq_nonneg z.re)
  intro r
  have hre : z.re ≤ (cSub z (roots r)).re := by
    simp only [cSub, r_sub_eq_add_neg]
    have h := r_add_le_add_left (r_le_of_lt (r_neg_pos (hroots r))) z.re
    rw [r_add_zero] at h; exact h
  have hsq : z.re * z.re ≤ (cSub z (roots r)).re * (cSub z (roots r)).re := by
    have hpos : (0 : R) ≤ (cSub z (roots r)).re := r_le_trans hz hre
    exact r_le_trans (r_mul_le_mul_of_nonneg_left hre hz) (r_mul_le_mul_of_nonneg_right hre hpos)
  exact r_le_trans hsq (cNormSq_ge_re_sq _)

/-- Cauchy-Schwarz / parallelogram helper: `(a + b)^2 ≤ 2 a^2 + 2 b^2`. -/
theorem r_add_sq_le (a b : R) : (a + b) * (a + b) ≤ (1 + 1) * (a * a + b * b) := by
  have hsq : (0 : R) ≤ (a - b) * (a - b) := r_sq_nonneg (a - b)
  apply r_sub_nonneg.mp
  have hid : (1 + 1) * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
    rw [r_right_distrib 1 1, r_one_mul, r_right_distrib a b (a + b), r_left_distrib, r_left_distrib,
        r_sub_mul, r_mul_sub, r_mul_sub, r_mul_comm b a]
    rw [r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg, r_sub_eq_add_neg,
        r_neg_add, r_neg_add, r_neg_add, r_neg_add, r_neg_neg]
    have hL : ∀ A B C : R, (A + B) + (A + B) + ((-A + -C) + (-C + -B)) = (A + -C) + (-C + B) := by
      intro A B C
      rw [r_add_assoc (A + B) (A + B), ← r_add_assoc (A + B) (-A + -C)]
      rw [r_add_assoc A B (-A + -C), ← r_add_assoc B (-A) (-C), r_add_comm B (-A),
          r_add_assoc (-A) B (-C), ← r_add_assoc A (-A), r_add_right_neg, r_zero_add]
      rw [r_add_assoc B (-C) (-C + -B), r_add_comm (-C) (-B), ← r_add_assoc (-C) (-B) (-C),
          r_add_comm (-C) (-B), r_add_assoc (-B) (-C) (-C), ← r_add_assoc B (-B), r_add_right_neg, r_zero_add]
      rw [← r_add_assoc (A + B) (-C) (-C), r_add_assoc A B (-C), r_add_comm B (-C),
          ← r_add_assoc A (-C) B, r_add_assoc (A + -C) B (-C), r_add_comm B (-C)]
    exact hL (a * a) (b * b) (a * b)
  rw [hid]; exact hsq

theorem cNormSq_add_le (z w : Cpx R) : cNormSq (cAdd z w) ≤ (1 + 1) * (cNormSq z + cNormSq w) := by
  simp only [cNormSq, cAdd]
  have h1 := r_add_sq_le z.re w.re
  have h2 := r_add_sq_le z.im w.im
  have h3 := r_add_le_add h1 h2
  rw [← r_left_distrib] at h3
  have hrearr : z.re * z.re + w.re * w.re + (z.im * z.im + w.im * w.im) =
      z.re * z.re + z.im * z.im + (w.re * w.re + w.im * w.im) := by
    rw [r_add_assoc (z.re * z.re), ← r_add_assoc (w.re * w.re), r_add_comm (w.re * w.re) (z.im * z.im),
        r_add_assoc (z.im * z.im), ← r_add_assoc]
  rw [hrearr] at h3; exact h3

theorem cNormSq_pow (z : Cpx R) : ∀ m, cNormSq (cPow z m) = rPow (cNormSq z) m
  | 0 => by simp [cPow, cNormSq, cOne, rPow, r_mul_one, r_mul_zero, r_add_zero]
  | m + 1 => by simp only [cPow, rPow]; rw [cNormSq_mul, cNormSq_pow z m]

/-- Upper bound on `cNormSq (cSum f)` by `(2^m) * ∑ cNormSq (f i)`. -/
theorem cNormSq_cSum_le : ∀ {m : Nat} (f : Fin m → Cpx R),
    cNormSq (cSum f) ≤ rPow (1 + 1) m * rSum (fun i => cNormSq (f i))
  | 0, _ => by simp [cSum, cNormSq, cZero, rSum, r_mul_zero, r_zero_add, r_le_refl]
  | m + 1, f => by
    simp only [cSum, rSum, rPow]
    have h1 := cNormSq_add_le (cSum (fun i => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩)
    have h2 := cNormSq_cSum_le (fun i => f i.castSucc)
    have h2pos : ∀ k, (1 : R) ≤ rPow (1 + 1) k := by
      intro k; induction k with
      | zero => exact r_le_refl 1
      | succ k ih =>
        simp only [rPow]
        have h := r_mul_le_mul_of_nonneg_left ih (r_le_of_lt r_two_pos)
        rw [r_mul_one] at h
        have h12 : (1 : R) ≤ (1 : R) + 1 := by
          have ha := r_add_le_add_left (r_le_of_lt r_zero_lt_one) (1 : R); rw [r_add_zero] at ha; exact ha
        exact r_le_trans h12 h
    have h3 : cNormSq (f ⟨m, Nat.lt_succ_self m⟩) ≤ rPow (1 + 1) m * cNormSq (f ⟨m, Nat.lt_succ_self m⟩) := by
      have h := r_mul_le_mul_of_nonneg_right (h2pos m) (cNormSq_nonneg (f ⟨m, Nat.lt_succ_self m⟩))
      rw [r_one_mul] at h; exact h
    have h4 := r_add_le_add h2 h3
    rw [← r_left_distrib] at h4
    have h5 := r_mul_le_mul_of_nonneg_left h4 (r_le_of_lt r_two_pos)
    rw [← r_mul_assoc] at h5
    exact r_le_trans h1 h5

/-- Polynomial growth bound in `cNormSq`: `|q(z)|^2 ≤ C * (1 + |z|^2)^n`. -/
theorem cEval_normSq_bound {n : Nat} (q : Fin (n + 1) → R) :
    ∃ C : R, (0 : R) < C ∧ ∀ z : Cpx R,
      cNormSq (cEval q z) ≤ C * rPow (1 + cNormSq z) n := by
  let C : R := 1 + rPow (1 + 1) (n + 1) * rSum (fun j : Fin (n + 1) => q j * q j)
  have hCpos : (0 : R) < C :=
    r_add_pos_of_pos_of_nonneg r_zero_lt_one
      (r_mul_nonneg (r_le_of_lt (rPow_pos r_two_pos _)) (rSum_nonneg (fun _ => r_sq_nonneg _)))
  refine ⟨C, hCpos, ?_⟩
  intro z
  unfold cEval
  have h1 := cNormSq_cSum_le (fun j : Fin (n + 1) => cMul (cOfReal (q j)) (cPow z (n - j.val)))
  have h1z : (1 : R) ≤ 1 + cNormSq z := by
    have h := r_add_le_add_left (cNormSq_nonneg z) (1 : R); rw [r_add_zero] at h; exact h
  have hz1 : cNormSq z ≤ 1 + cNormSq z := by
    have h := r_add_le_add_right (r_le_of_lt r_zero_lt_one) (cNormSq z); rw [r_zero_add] at h; exact h
  have hpow_le : ∀ k, k ≤ n → rPow (cNormSq z) k ≤ rPow (1 + cNormSq z) n := by
    intro k hk
    have ha := rPow_le_rPow (cNormSq_nonneg z) hz1 k
    have hb : ∀ p q, p ≤ q → rPow (1 + cNormSq z) p ≤ rPow (1 + cNormSq z) q := by
      intro p q hpq
      have hd : ∃ d, p + d = q := ⟨q - p, Nat.add_sub_of_le hpq⟩
      obtain ⟨d, rfl⟩ := hd
      rw [rPow_add]
      have hTd : ∀ d, (1 : R) ≤ rPow (1 + cNormSq z) d := by
        intro d; induction d with
        | zero => exact r_le_refl 1
        | succ d ihd =>
          simp only [rPow]
          have h := r_mul_le_mul_of_nonneg_left ihd (r_le_trans (r_le_of_lt r_zero_lt_one) h1z)
          rw [r_mul_one] at h; exact r_le_trans h1z h
      have h := r_mul_le_mul_of_nonneg_left (hTd d) (rPow_nonneg (r_le_trans (r_le_of_lt r_zero_lt_one) h1z) p)
      rw [r_mul_one] at h; exact h
    exact r_le_trans ha (hb k n hk)
  have h2 : rSum (fun j : Fin (n + 1) => cNormSq (cMul (cOfReal (q j)) (cPow z (n - j.val)))) ≤
      rSum (fun j : Fin (n + 1) => q j * q j) * rPow (1 + cNormSq z) n := by
    rw [← rSum_mul_right]
    apply rSum_le_rSum; intro j
    rw [cNormSq_mul, cNormSq_ofReal, cNormSq_pow]
    exact r_mul_le_mul_of_nonneg_left (hpow_le (n - j.val) (Nat.sub_le n j.val)) (r_sq_nonneg _)
  have h3 := r_le_trans h1 (r_mul_le_mul_of_nonneg_left h2 (r_le_of_lt (rPow_pos r_two_pos _)))
  rw [← r_mul_assoc] at h3
  have h4 : rPow (1 + 1) (n + 1) * rSum (fun j : Fin (n + 1) => q j * q j) ≤ C := by
    have h := r_add_le_add_right (r_le_of_lt r_zero_lt_one)
      (rPow (1 + 1) (n + 1) * rSum (fun j : Fin (n + 1) => q j * q j))
    rw [r_zero_add] at h; exact h
  exact r_le_trans h3 (r_mul_le_mul_of_nonneg_right h4
    (rPow_nonneg (r_le_trans (r_le_of_lt r_zero_lt_one) h1z) n))

/-- Openness of the set of degree-`n` Hurwitz polynomials (purely algebraic proof!). -/
theorem hurwitz_open [FTA : HasFTA R] {n : Nat} {b : Fin (n + 1) → R} (hb : IsHurwitz b)
    (q : Fin (n + 1) → R) :
    ∃ ε : R, (0 : R) < ε ∧ ∀ δ : R, rAbs δ < ε → IsHurwitz (fun j => b j + δ * q j) := by
  obtain ⟨roots, hroots, hfac⟩ := hurwitz_splits hb
  -- Find m > 0 with m ≤ -(roots r).re for all r, and M ≥ 1 with cNormSq (roots r) ≤ M for all r
  have hex_m : ∀ {k : Nat} (f : Fin k → R), (∀ i, (0 : R) < f i) →
      ∃ m : R, (0 : R) < m ∧ ∀ i, m ≤ f i := by
    intro k; induction k with
    | zero => intro _ _; exact ⟨1, r_zero_lt_one, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro f hf
      obtain ⟨m, hmpos, hm⟩ := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
      refine ⟨rMin m (f ⟨k, Nat.lt_succ_self k⟩), rMin_pos hmpos (hf _), ?_⟩
      intro ⟨i, hi⟩
      by_cases h : i = k
      · subst h; exact rMin_le_right _ _
      · have hlt : i < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h
        exact r_le_trans (rMin_le_left _ _) (hm ⟨i, hlt⟩)
  have hex_M : ∀ {k : Nat} (f : Fin k → R), ∃ M : R, (1 : R) ≤ M ∧ ∀ i, f i ≤ M := by
    intro k; induction k with
    | zero => intro _; exact ⟨1, r_le_refl 1, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro f
      obtain ⟨M, hM1, hM⟩ := ih (fun i => f i.castSucc)
      refine ⟨rMax M (f ⟨k, Nat.lt_succ_self k⟩), r_le_trans hM1 (rMax_ge_left _ _), ?_⟩
      intro ⟨i, hi⟩
      by_cases h : i = k
      · subst h; exact rMax_ge_right _ _
      · have hlt : i < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h
        exact r_le_trans (hM ⟨i, hlt⟩) (rMax_ge_left _ _)
  obtain ⟨m, hmpos, hm⟩ := hex_m (fun r => -(roots r).re) (fun r => r_neg_pos (hroots r))
  obtain ⟨M, hM1, hM⟩ := hex_M (fun r => cNormSq (roots r))
  obtain ⟨C, hCpos, hC⟩ := cEval_normSq_bound q
  -- On Re(z) ≥ 0: for all r, cNormSq (z - roots r) ≥ m^2 AND if cNormSq z ≥ 4*M then ≥ cNormSq z / 4.
  -- Even simpler unified lower bound! Let two = 1+1, four = two*two.
  -- Notice: for ALL z with Re(z) ≥ 0, (1 + cNormSq z) ≤ (1 + 4*M) when cNormSq z ≤ 4*M,
  -- and (1 + cNormSq z) ≤ 2 * cNormSq z when cNormSq z ≥ 4*M (since 4*M ≥ 4 ≥ 1)!
  -- So define K := rMin (m*m / (1 + (1+1)*(1+1)*M)) (1 / ((1+1)*(1+1)*(1+1))) > 0!
  -- Then for ALL z with Re(z) ≥ 0 and ALL r:
  -- cNormSq (z - roots r) ≥ K * (1 + cNormSq z)!!
  let two : R := 1 + 1
  let four : R := two * two
  let eight : R := four * two
  have h4pos : (0 : R) < four := r_mul_pos r_two_pos r_two_pos
  have h8pos : (0 : R) < eight := r_mul_pos h4pos r_two_pos
  have hMpos : (0 : R) < M := r_lt_of_lt_of_le r_zero_lt_one hM1
  have hden1 : (0 : R) < 1 + four * M := r_add_pos r_zero_lt_one (r_mul_pos h4pos hMpos)
  let K : R := rMin ((m * m) / (1 + four * M)) (1 / eight)
  have hKpos : (0 : R) < K :=
    rMin_pos (r_div_pos (r_mul_pos hmpos hmpos) hden1) (r_div_pos r_zero_lt_one h8pos)
  have hfac_lb : ∀ (z : Cpx R), (0 : R) ≤ z.re → ∀ r : Fin n,
      K * (1 + cNormSq z) ≤ cNormSq (cSub z (roots r)) := by
    intro z hz r
    rcases r_le_total (cNormSq z) (four * M) with hsmall | hlarge
    · -- Case 1: cNormSq z ≤ 4*M
      have h1 : 1 + cNormSq z ≤ 1 + four * M := r_add_le_add_left hsmall 1
      have hK1 : K ≤ (m * m) / (1 + four * M) := rMin_le_left _ _
      have h2 : K * (1 + cNormSq z) ≤ m * m := by
        have ha := r_mul_le_mul_of_nonneg_left h1 (r_le_of_lt hKpos)
        have hb := r_mul_le_mul_of_nonneg_right hK1 (r_le_of_lt hden1)
        rw [r_div_mul_cancel (r_ne_of_gt hden1)] at hb
        exact r_le_trans ha hb
      have hre : m ≤ (cSub z (roots r)).re := by
        simp only [cSub, r_sub_eq_add_neg]
        have h := r_add_le_add hz (hm r)
        rw [r_zero_add] at h; exact h
      have hsq : m * m ≤ (cSub z (roots r)).re * (cSub z (roots r)).re :=
        r_le_trans (r_mul_le_mul_of_nonneg_left hre (r_le_of_lt hmpos))
          (r_mul_le_mul_of_nonneg_right hre (r_le_trans (r_le_of_lt hmpos) hre))
      exact r_le_trans h2 (r_le_trans hsq (cNormSq_ge_re_sq _))
    · -- Case 2: cNormSq z ≥ 4*M
      -- cNormSq z = cNormSq ((z - roots r) + roots r) ≤ 2 * (cNormSq (z - roots r) + cNormSq (roots r))
      have hzsplit : z = cAdd (cSub z (roots r)) (roots r) := by
        cases z; simp only [cAdd, cSub, r_sub_eq_add_neg, r_add_assoc, r_add_left_neg, r_add_zero]
      have hpar : cNormSq z ≤ two * (cNormSq (cSub z (roots r)) + cNormSq (roots r)) := by
        conv => lhs; rw [hzsplit]
        exact cNormSq_add_le _ _
      have hpar2 : cNormSq z ≤ two * cNormSq (cSub z (roots r)) + two * M := by
        rw [r_left_distrib] at hpar
        exact r_le_trans hpar (r_add_le_add_left (r_mul_le_mul_of_nonneg_left (hM r) (r_le_of_lt r_two_pos)) _)
      -- Since 4*M ≤ cNormSq z, 2*M ≤ cNormSq z / 2, so cNormSq z / 2 ≤ 2 * cNormSq (z - roots r)
      -- i.e. cNormSq z ≤ 4 * cNormSq (z - roots r)
      have h4lb : cNormSq z ≤ four * cNormSq (cSub z (roots r)) := by
        have h2M : two * (two * M) ≤ cNormSq z := by
          rw [← r_mul_assoc]; exact hlarge
        have h2par := r_mul_le_mul_of_nonneg_left hpar2 (r_le_of_lt r_two_pos)
        rw [r_left_distrib, ← r_mul_assoc] at h2par
        have hstep := r_le_trans h2par (r_add_le_add_left h2M _)
        -- two * cNormSq z ≤ four * cNormSq (z - roots r) + cNormSq z
        have hsub := r_add_le_add_right hstep (-cNormSq z)
        rw [r_add_assoc, r_add_right_neg, r_add_zero] at hsub
        have hlhs : two * cNormSq z + -cNormSq z = cNormSq z := by
          change (1 + 1) * cNormSq z + -cNormSq z = cNormSq z
          rw [r_right_distrib, r_one_mul, r_add_assoc, r_add_right_neg, r_add_zero]
        rw [hlhs] at hsub; exact hsub
      -- Also 1 ≤ 4*M ≤ cNormSq z, so 1 + cNormSq z ≤ 2 * cNormSq z ≤ 8 * cNormSq (z - roots r)
      have h1le4M : (1 : R) ≤ four * M := by
        have h12 : (1 : R) ≤ two := by
          have ha := r_add_le_add_left (r_le_of_lt r_zero_lt_one) (1 : R); rw [r_add_zero] at ha; exact ha
        have h14 : (1 : R) ≤ four := by
          have h := r_mul_le_mul_of_nonneg_left h12 (r_le_of_lt r_two_pos)
          rw [r_mul_one] at h; exact r_le_trans h12 h
        have h := r_mul_le_mul_of_nonneg_left hM1 (r_le_of_lt h4pos)
        rw [r_mul_one] at h; exact r_le_trans h14 h
      have h1z : 1 + cNormSq z ≤ two * cNormSq z := by
        change 1 + cNormSq z ≤ (1 + 1) * cNormSq z
        rw [r_right_distrib, r_one_mul]
        exact r_add_le_add_right (r_le_trans h1le4M hlarge) _
      have h8lb : 1 + cNormSq z ≤ eight * cNormSq (cSub z (roots r)) := by
        have h := r_mul_le_mul_of_nonneg_left h4lb (r_le_of_lt r_two_pos)
        rw [← r_mul_assoc, r_mul_comm two four] at h
        exact r_le_trans h1z h
      have hK2 : K ≤ 1 / eight := rMin_le_right _ _
      have h9 := r_mul_le_mul_of_nonneg_right hK2 (r_add_nonneg (r_le_of_lt r_zero_lt_one) (cNormSq_nonneg z))
      have h10 := r_mul_le_mul_of_nonneg_left h8lb (r_le_of_lt (r_div_pos r_zero_lt_one h8pos))
      rw [← r_mul_assoc, r_div_mul_cancel (r_ne_of_gt h8pos), r_one_mul] at h10
      exact r_le_trans h9 h10
  -- Therefore, for all z with Re(z) ≥ 0:
  -- cNormSq (cEval b z) ≥ b_0^2 * K^n * (1 + cNormSq z)^n
  -- while cNormSq (cEval q z) ≤ C * (1 + cNormSq z)^n!
  let b0 := b ⟨0, Nat.zero_lt_succ n⟩
  let q0 := q ⟨0, Nat.zero_lt_succ n⟩
  let L : R := b0 * b0 * rPow K n
  have hLpos : (0 : R) < L := r_mul_pos (r_mul_pos hb.1 hb.1) (rPow_pos hKpos n)
  let ε1 : R := b0 / (1 + rAbs q0)
  have hε1pos : (0 : R) < ε1 := r_div_pos hb.1 (r_add_pos_of_pos_of_nonneg r_zero_lt_one (rAbs_nonneg q0))
  let ε2 : R := rMin 1 (L / (two * C))
  have hε2pos : (0 : R) < ε2 := rMin_pos r_zero_lt_one (r_div_pos hLpos (r_mul_pos r_two_pos hCpos))
  let ε : R := rMin ε1 ε2
  have hεpos : (0 : R) < ε := rMin_pos hε1pos hε2pos
  refine ⟨ε, hεpos, ?_⟩
  intro δ hδ
  have hδ1 : rAbs δ < ε1 := r_lt_of_lt_of_le hδ (rMin_le_left _ _)
  have hδ2 : rAbs δ < ε2 := r_lt_of_lt_of_le hδ (rMin_le_right _ _)
  have hδle1 : rAbs δ < 1 := r_lt_of_lt_of_le hδ2 (rMin_le_left _ _)
  have hδL : rAbs δ < L / (two * C) := r_lt_of_lt_of_le hδ2 (rMin_le_right _ _)
  constructor
  · -- Leading coefficient b0 + δ * q0 > 0
    have h1 : rAbs δ * (1 + rAbs q0) < b0 := (r_lt_div_iff (r_add_pos_of_pos_of_nonneg r_zero_lt_one (rAbs_nonneg q0))).mp hδ1
    have h2 : rAbs (δ * q0) ≤ rAbs δ * (1 + rAbs q0) := by
      rw [rAbs_mul]
      apply r_mul_le_mul_of_nonneg_left _ (rAbs_nonneg δ)
      have h := r_add_le_add_right (r_le_of_lt r_zero_lt_one) (rAbs q0); rw [r_zero_add] at h; exact h
    have h3 : -(δ * q0) < b0 := r_lt_of_le_of_lt (rAbs_neg_le _) (r_lt_of_le_of_lt h2 h1)
    have h4 := r_add_lt_add_right h3 (δ * q0)
    rw [r_add_left_neg] at h4; exact h4
  · -- No root z with Re(z) ≥ 0
    intro z hz
    rcases r_lt_or_le z.re 0 with hlt | hge
    · exact hlt
    · exfalso
      -- cEval (b + δ q) z = 0 implies cEval b z = - (δ * cEval q z), so cNormSq (cEval b z) = δ^2 * cNormSq (cEval q z)
      rw [cEval_lincomb] at hz
      have hneg_eq : cEval b z = cNeg (cMul (cOfReal δ) (cEval q z)) := by
        cases h1 : cEval b z with
        | mk xr xi =>
          cases h2 : cMul (cOfReal δ) (cEval q z) with
          | mk yr yi =>
            rw [h1, h2] at hz
            simp only [cAdd, cZero] at hz
            have hre : xr + yr = 0 := congrArg Cpx.re hz
            have him : xi + yi = 0 := congrArg Cpx.im hz
            simp only [cNeg]
            have hre' : xr = -yr := by rw [r_add_comm] at hre; exact (r_neg_eq_of_add_eq_zero hre).symm
            have him' : xi = -yi := by rw [r_add_comm] at him; exact (r_neg_eq_of_add_eq_zero him).symm
            rw [hre', him']
      have hnsq_eq : cNormSq (cEval b z) = (δ * δ) * cNormSq (cEval q z) := by
        rw [hneg_eq]
        have hcn : ∀ w : Cpx R, cNormSq (cNeg w) = cNormSq w := fun w => by
          simp only [cNormSq, cNeg, r_neg_mul_neg]
        rw [hcn, cNormSq_mul, cNormSq_ofReal]
      -- Lower bound: L * (1 + cNormSq z)^n ≤ cNormSq (cEval b z)
      have hlb : L * rPow (1 + cNormSq z) n ≤ cNormSq (cEval b z) := by
        rw [hfac z, cNormSq_mul, cNormSq_ofReal, cNormSq_cProd]
        rw [r_mul_assoc]
        apply r_mul_le_mul_of_nonneg_left _ (r_sq_nonneg b0)
        rw [← rPow_mul, ← rProd_const]
        apply rProd_le_rProd
        · intro _; exact r_mul_nonneg (r_le_of_lt hKpos) (r_add_nonneg (r_le_of_lt r_zero_lt_one) (cNormSq_nonneg z))
        · intro r; exact hfac_lb z hge r
      -- Upper bound: δ^2 * cNormSq (cEval q z) < L * (1 + cNormSq z)^n
      have hδsq : δ * δ < L / C := by
        have h1 : δ * δ ≤ rAbs δ := by
          rw [← rAbs_sq]
          have h := r_mul_le_mul_of_nonneg_left (r_le_of_lt hδle1) (rAbs_nonneg δ)
          rw [r_mul_one] at h; exact h
        have h2 : L / (two * C) < L / C := by
          apply (r_lt_div_iff hCpos).mpr
          have hpos2 : (0 : R) < (L / (two * C)) * C :=
            r_mul_pos (r_div_pos hLpos (r_mul_pos r_two_pos hCpos)) hCpos
          have heq : (L / (two * C)) * C + (L / (two * C)) * C = L := by
            have htw : (L / (two * C)) * C + (L / (two * C)) * C = (L / (two * C)) * (two * C) := by
              rw [← r_mul_one ((L / (two * C)) * C), ← r_left_distrib, r_mul_comm ((L / (two * C)) * C) two,
                  ← r_mul_assoc, r_mul_comm two (L / (two * C)), r_mul_assoc]
            rw [htw, r_div_mul_cancel (r_ne_of_gt (r_mul_pos r_two_pos hCpos))]
          have hlt := r_add_lt_add_left hpos2 ((L / (two * C)) * C)
          rw [r_add_zero, heq] at hlt
          exact hlt
        exact r_lt_of_le_of_lt h1 (r_lt_trans hδL h2)
      have hpowpos : (0 : R) < rPow (1 + cNormSq z) n :=
        rPow_pos (r_add_pos_of_pos_of_nonneg r_zero_lt_one (cNormSq_nonneg z)) n
      have hub : (δ * δ) * cNormSq (cEval q z) < L * rPow (1 + cNormSq z) n := by
        have h1 := r_mul_le_mul_of_nonneg_left (hC z) (r_sq_nonneg δ)
        rw [← r_mul_assoc] at h1
        have h2 : (δ * δ) * C < L := (r_lt_div_iff hCpos).mp hδsq
        exact r_lt_of_le_of_lt h1 (r_mul_lt_mul_of_pos_right h2 hpowpos)
      rw [← hnsq_eq] at hub
      exact r_not_le_of_lt hub hlb

/-- Boundary Crossing Theorem for affine polynomial families `p_k = a + k * c`,
    proved completely from scratch via Dedekind completeness and `hurwitz_open`. -/
theorem boundary_crossing [FTA : HasFTA R] {n : Nat}
    (a c : Fin (n + 1) → R) {k₀ k₁ : R} (hk01 : k₀ ≤ k₁)
    (hlead : ∀ k, k₀ ≤ k → k ≤ k₁ →
      (0 : R) < a ⟨0, Nat.zero_lt_succ n⟩ + k * c ⟨0, Nat.zero_lt_succ n⟩)
    (hhurw1 : IsHurwitz (fun j => a j + k₁ * c j))
    (hnoimag : ∀ k, k₀ ≤ k → k ≤ k₁ → ∀ ω : R,
      cEval (fun j => a j + k * c j) (cImag ω) ≠ cZero) :
    ∀ k, k₀ ≤ k → k ≤ k₁ → IsHurwitz (fun j => a j + k * c j) := by
  intro k hk0 hk1
  apply Classical.byContradiction
  intro hnot
  let S : R → Prop := fun t => k₀ ≤ t ∧ t ≤ k₁ ∧ ¬ IsHurwitz (fun j => a j + t * c j)
  have hne : ∃ t, S t := ⟨k, hk0, hk1, hnot⟩
  have hbd : ∃ u, ∀ t, S t → t ≤ u := ⟨k₁, fun _ ht => ht.2.1⟩
  obtain ⟨ks, hsup, hmin⟩ := RF.exists_sup S hne hbd
  have hks0 : k₀ ≤ ks := r_le_trans hk0 (hsup k ⟨hk0, hk1, hnot⟩)
  have hks1 : ks ≤ k₁ := hmin k₁ (fun _ ht => ht.2.1)
  have hks_not : ¬ IsHurwitz (fun j => a j + ks * c j) := by
    intro hhurws
    obtain ⟨ε, hεpos, hopen⟩ := hurwitz_open hhurws c
    let two : R := 1 + 1
    let w : R := ks - ε / two
    have hε2pos : (0 : R) < ε / two := r_div_pos hεpos r_two_pos
    have hε2lt : ε / two < ε := by
      apply (r_div_lt_iff r_two_pos).mpr
      rw [r_left_distrib, r_mul_one]
      have h := r_add_lt_add_left hεpos ε; rw [r_add_zero] at h; exact h
    have hwlt : w < ks := by
      show ks - ε / two < ks
      rw [r_sub_eq_add_neg]
      have h := r_add_lt_add_left (r_neg_neg_lt hε2pos) ks; rw [r_add_zero] at h; exact h
    have hw_ub : ∀ t, S t → t ≤ w := by
      intro t htS
      rcases r_lt_or_le w t with hwt | htw
      · exfalso
        have htks : t ≤ ks := hsup t htS
        have hdiff_abs : rAbs (t - ks) < ε := by
          apply rAbs_lt_iff.mpr
          constructor
          · have h1 : -(ε / two) < t - ks := by
              have ha : (ks - ε / two) + -ks < t + -ks := r_add_lt_add_right hwt (-ks)
              rw [r_sub_eq_add_neg, r_add_comm ks (-(ε / two)), r_add_assoc, r_add_right_neg, r_add_zero] at ha
              exact ha
            exact r_lt_trans (r_neg_lt_neg hε2lt) h1
          · have h1 : t - ks ≤ 0 := by
              have ha := r_add_le_add_right htks (-ks); rw [r_add_right_neg] at ha; exact ha
            exact r_lt_of_le_of_lt h1 hεpos
        have hht := hopen (t - ks) hdiff_abs
        have hfun : (fun j : Fin (n + 1) => a j + ks * c j + (t - ks) * c j) =
            (fun j => a j + t * c j) := by
          funext j
          rw [r_add_assoc, ← r_right_distrib, r_sub_eq_add_neg, r_add_comm t (-ks),
              ← r_add_assoc, r_add_right_neg, r_zero_add]
        rw [hfun] at hht
        exact htS.2.2 hht
      · exact htw
    exact r_not_le_of_lt hwlt (hmin w hw_ub)
  -- Since ks is not Hurwitz and k₁ is Hurwitz, ks < k₁
  have hks_lt1 : ks < k₁ := by
    rcases hks1 with h | he
    · exact h
    · rw [he] at hks_not; exact False.elim (hks_not hhurw1)
  -- Since ks is not Hurwitz and lead(ks) > 0, there exists z with cEval p_ks z = 0 and z.re ≥ 0
  have hex_z : ∃ z : Cpx R, cEval (fun j => a j + ks * c j) z = cZero ∧ (0 : R) ≤ z.re := by
    apply Classical.byContradiction
    intro hno
    apply hks_not
    refine ⟨hlead ks hks0 hks1, ?_⟩
    intro z hz
    rcases r_lt_or_le z.re 0 with hlt | hge
    · exact hlt
    · exact False.elim (hno ⟨z, hz, hge⟩)
  obtain ⟨z, hz0, hzre_ge⟩ := hex_z
  -- z.re cannot be 0 by hnoimag
  have hzre_pos : (0 : R) < z.re := by
    rcases hzre_ge with hpos | hzero
    · exact hpos
    · exfalso
      have hzim : z = cImag z.im := by
        cases z; simp only [cImag]; simp only [] at hzero; rw [← hzero]
      rw [hzim] at hz0
      exact hnoimag ks hks0 hks1 z.im hz0
  -- Choose t ∈ (ks, k₁] close enough to ks so (t - ks)^2 * |c(z)|^2 < b_min^2 * (z.re^2)^n
  let b0s := a ⟨0, Nat.zero_lt_succ n⟩ + ks * c ⟨0, Nat.zero_lt_succ n⟩
  let b01 := a ⟨0, Nat.zero_lt_succ n⟩ + k₁ * c ⟨0, Nat.zero_lt_succ n⟩
  let bmin := rMin b0s b01
  have hbmin_pos : (0 : R) < bmin := rMin_pos (hlead ks hks0 hks1) (hlead k₁ hk01 (r_le_refl k₁))
  let L : R := bmin * bmin * rPow (z.re * z.re) n
  have hLpos : (0 : R) < L :=
    r_mul_pos (r_mul_pos hbmin_pos hbmin_pos) (rPow_pos (r_mul_pos hzre_pos hzre_pos) n)
  let M : R := 1 + cNormSq (cEval c z)
  have hMpos : (0 : R) < M := r_add_pos_of_pos_of_nonneg r_zero_lt_one (cNormSq_nonneg _)
  let two : R := 1 + 1
  let step : R := rMin (k₁ - ks) (rMin 1 (L / (two * M)))
  have hstep_pos : (0 : R) < step :=
    rMin_pos (r_sub_pos.mpr hks_lt1) (rMin_pos r_zero_lt_one (r_div_pos hLpos (r_mul_pos r_two_pos hMpos)))
  let t : R := ks + step
  have hkst : ks < t := by
    have h := r_add_lt_add_left hstep_pos ks; rw [r_add_zero] at h; exact h
  have htk1 : t ≤ k₁ := by
    have h1 : step ≤ k₁ - ks := rMin_le_left _ _
    have h2 := r_add_le_add_left h1 ks
    rw [r_sub_eq_add_neg, r_add_comm k₁ (-ks), ← r_add_assoc, r_add_right_neg, r_zero_add] at h2
    exact h2
  -- t is Hurwitz (since t > ks = sup S)
  have ht_hurw : IsHurwitz (fun j => a j + t * c j) := by
    apply Classical.byContradiction
    intro htn
    exact r_not_le_of_lt hkst (hsup t ⟨r_le_trans hks0 (r_le_of_lt hkst), htk1, htn⟩)
  -- Leading coeff at t is ≥ bmin (since affine on [ks, k₁])
  have hbt_ge : bmin ≤ a ⟨0, Nat.zero_lt_succ n⟩ + t * c ⟨0, Nat.zero_lt_succ n⟩ := by
    rcases r_le_total 0 (c ⟨0, Nat.zero_lt_succ n⟩) with hcpos | hcneg
    · have h1 := r_mul_le_mul_of_nonneg_right (r_le_of_lt hkst) hcpos
      have h2 := r_add_le_add_left h1 (a ⟨0, Nat.zero_lt_succ n⟩)
      exact r_le_trans (rMin_le_left _ _) h2
    · have h1 : (0 : R) ≤ -c ⟨0, Nat.zero_lt_succ n⟩ := by
        have h := r_neg_le_neg hcneg; rw [r_neg_zero] at h; exact h
      have h2 := r_mul_le_mul_of_nonneg_right htk1 h1
      rw [r_mul_neg, r_mul_neg] at h2
      have h3 := r_neg_le_neg h2; rw [r_neg_neg, r_neg_neg] at h3
      have h4 := r_add_le_add_left h3 (a ⟨0, Nat.zero_lt_succ n⟩)
      exact r_le_trans (rMin_le_right _ _) h4
  -- Lower bound: L ≤ cNormSq (cEval p_t z)
  have hlb : L ≤ cNormSq (cEval (fun j => a j + t * c j) z) := by
    have h1 := hurwitz_normSq_lower_re ht_hurw z (r_le_of_lt hzre_pos)
    have hsq : bmin * bmin ≤ (a ⟨0, Nat.zero_lt_succ n⟩ + t * c ⟨0, Nat.zero_lt_succ n⟩) *
        (a ⟨0, Nat.zero_lt_succ n⟩ + t * c ⟨0, Nat.zero_lt_succ n⟩) :=
      r_le_trans (r_mul_le_mul_of_nonneg_left hbt_ge (r_le_of_lt hbmin_pos))
        (r_mul_le_mul_of_nonneg_right hbt_ge (r_le_trans (r_le_of_lt hbmin_pos) hbt_ge))
    exact r_le_trans (r_mul_le_mul_of_nonneg_right hsq (rPow_nonneg (r_sq_nonneg z.re) n)) h1
  -- Exact identity: cEval p_t z = step * cEval c z
  have heval_t : cEval (fun j => a j + t * c j) z = cMul (cOfReal step) (cEval c z) := by
    have hfun : (fun j : Fin (n + 1) => a j + t * c j) =
        (fun j => (a j + ks * c j) + step * c j) := by
      funext j; show a j + (ks + step) * c j = _; rw [r_right_distrib, r_add_assoc]
    rw [hfun, cEval_lincomb, hz0, cZero_add]
  have hnsq_t : cNormSq (cEval (fun j => a j + t * c j) z) = (step * step) * cNormSq (cEval c z) := by
    rw [heval_t, cNormSq_mul, cNormSq_ofReal]
  -- Upper bound: (step * step) * cNormSq (cEval c z) < L
  have hstep1 : step ≤ 1 := r_le_trans (rMin_le_right _ _) (rMin_le_left _ _)
  have hstepL : step ≤ L / (two * M) := r_le_trans (rMin_le_right _ _) (rMin_le_right _ _)
  have hsq_le : step * step ≤ step := by
    have h := r_mul_le_mul_of_nonneg_left hstep1 (r_le_of_lt hstep_pos)
    rw [r_mul_one] at h; exact h
  have hlt_L : (step * step) * M < L := by
    have h1 := r_mul_le_mul_of_nonneg_right (r_le_trans hsq_le hstepL) (r_le_of_lt hMpos)
    have h2 : (L / (two * M)) * M < L := by
      have hpos2 : (0 : R) < (L / (two * M)) * M :=
        r_mul_pos (r_div_pos hLpos (r_mul_pos r_two_pos hMpos)) hMpos
      have heq : (L / (two * M)) * M + (L / (two * M)) * M = L := by
        have htw : (L / (two * M)) * M + (L / (two * M)) * M = (L / (two * M)) * (two * M) := by
          rw [← r_mul_one ((L / (two * M)) * M), ← r_left_distrib, r_mul_comm ((L / (two * M)) * M) two,
              ← r_mul_assoc, r_mul_comm two (L / (two * M)), r_mul_assoc]
        rw [htw, r_div_mul_cancel (r_ne_of_gt (r_mul_pos r_two_pos hMpos))]
      have hlt := r_add_lt_add_left hpos2 ((L / (two * M)) * M)
      rw [r_add_zero, heq] at hlt; exact hlt
    exact r_lt_of_le_of_lt h1 h2
  have hcm : cNormSq (cEval c z) ≤ M := by
    have h := r_add_le_add_right (r_le_of_lt r_zero_lt_one) (cNormSq (cEval c z))
    rw [r_zero_add] at h; exact h
  have hub : cNormSq (cEval (fun j => a j + t * c j) z) < L := by
    rw [hnsq_t]
    exact r_lt_of_le_of_lt (r_mul_le_mul_of_nonneg_left hcm (r_sq_nonneg step)) hlt_L
  exact r_not_le_of_lt hub hlb

/-! ## Section 4: Exact Matrix Formulas Z, E and the Master Imaginary-Axis Identity -/

/-- Sign `(-1)^m` in `R`. -/
def signR (m : Nat) : R := if m % 2 = 0 then 1 else -1

theorem signR_zero : signR (R := R) 0 = 1 := rfl
theorem signR_succ (m : Nat) : signR (R := R) (m + 1) = -signR m := by
  unfold signR
  have h : (m + 1) % 2 = 0 ↔ m % 2 ≠ 0 := by omega
  by_cases hm : m % 2 = 0
  · have h1 : (m + 1) % 2 ≠ 0 := by omega
    simp [hm, h1]
  · have h1 : (m + 1) % 2 = 0 := by omega
    simp [hm, h1, r_neg_neg]

theorem signR_add_two (m : Nat) : signR (R := R) (m + 2) = signR m := by
  rw [signR_succ, signR_succ, r_neg_neg]

theorem signR_congr {a b : Nat} (h : a % 2 = b % 2) : signR (R := R) a = signR b := by
  unfold signR; rw [h]

/-- Exact `(j)`-th entry of `E_{(n,n)} c` (and `E_{(n,n-1)} c` for `j ≥ 1` when `c 0 = 0`),
    matching equations (10), (12), (37) of Aguirre-Hernández et al. (2018). -/
def eCoeff {n : Nat} (a c : Fin (n + 1) → R) (j : Fin (n + 1)) : R :=
  rSum (fun r : Fin (n + 1) =>
    rSum (fun s : Fin (n + 1) =>
      if r.val + s.val = 2 * j.val then signR (r.val + j.val) * (a r * c s) else 0))

/-- Exact `(j)`-th entry of `Z_{(n,n)} a` (and `Z_{(n,n-1)} a` for `j ≥ 1`),
    matching equations (32), (37) of Aguirre-Hernández et al. (2018). -/
def zCoeff {n : Nat} (a : Fin (n + 1) → R) (j : Fin (n + 1)) : R :=
  eCoeff a a j

theorem rSum_ite_eq {m : Nat} (k : Fin m) (f : Fin m → R) :
    rSum (fun i : Fin m => if i.val = k.val then f i else 0) = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [rSum]
    by_cases h : k.val = m
    · have hk : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext h
      subst hk
      have hpref : rSum (fun i : Fin m => if i.val = m then f i.castSucc else 0) = 0 := by
        have hzero : ∀ {p : Nat} (g : Fin p → R), (∀ i, g i = 0) → rSum g = 0 := by
          intro p; induction p with
          | zero => intro _ _; rfl
          | succ q ihq =>
            intro g hg; simp only [rSum]
            rw [ihq (fun i => g i.castSucc) (fun i => hg i.castSucc), hg _, r_zero_add]
        apply hzero; intro i
        have hne : i.val ≠ m := Nat.ne_of_lt i.isLt
        simp [hne]
      simp only [Fin.val_castSucc]
      rw [hpref, r_zero_add]; simp
    · have hlt : k.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) h
      have hne : m ≠ k.val := Ne.symm h
      have hlast : (if m = k.val then f ⟨m, Nat.lt_succ_self m⟩ else (0 : R)) = 0 := by simp [hne]
      rw [hlast, r_add_zero]
      exact ih ⟨k.val, hlt⟩ (fun i => f i.castSucc)

theorem eCoeff_zero {n : Nat} (a c : Fin (n + 1) → R) :
    eCoeff a c ⟨0, Nat.zero_lt_succ n⟩ = a ⟨0, Nat.zero_lt_succ n⟩ * c ⟨0, Nat.zero_lt_succ n⟩ := by
  unfold eCoeff
  have h1 : ∀ r : Fin (n + 1),
      rSum (fun s : Fin (n + 1) =>
        if r.val + s.val = 2 * 0 then signR (r.val + 0) * (a r * c s) else (0 : R)) =
      if r.val = 0 then a ⟨0, Nat.zero_lt_succ n⟩ * c ⟨0, Nat.zero_lt_succ n⟩ else 0 := by
    intro r
    by_cases hr : r.val = 0
    · have hr0 : r = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hr
      subst hr0
      simp only [ite_true]
      have heq : (fun s : Fin (n + 1) =>
          if 0 + s.val = 2 * 0 then signR (0 + 0) * (a ⟨0, Nat.zero_lt_succ n⟩ * c s) else (0 : R)) =
          (fun s : Fin (n + 1) =>
          if s.val = 0 then a ⟨0, Nat.zero_lt_succ n⟩ * c s else 0) := by
        funext s; simp only [Nat.zero_add, Nat.mul_zero, signR_zero, r_one_mul]
      rw [heq]
      exact rSum_ite_eq ⟨0, Nat.zero_lt_succ n⟩ (fun s => a ⟨0, Nat.zero_lt_succ n⟩ * c s)
    · simp only [hr, ite_false]
      have hzero : ∀ {p : Nat} (g : Fin p → R), (∀ i, g i = 0) → rSum g = 0 := by
        intro p; induction p with
        | zero => intro _ _; rfl
        | succ q ihq =>
          intro g hg; simp only [rSum]
          rw [ihq (fun i => g i.castSucc) (fun i => hg i.castSucc), hg _, r_zero_add]
      apply hzero; intro s
      have hne : r.val + s.val ≠ 2 * 0 := by omega
      simp only [hne, ite_false]
  rw [rSum_congr h1]
  exact rSum_ite_eq ⟨0, Nat.zero_lt_succ n⟩ (fun _ => a ⟨0, Nat.zero_lt_succ n⟩ * c ⟨0, Nat.zero_lt_succ n⟩)

theorem eCoeff_last {n : Nat} (a c : Fin (n + 1) → R) :
    eCoeff a c ⟨n, Nat.lt_succ_self n⟩ = a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩ := by
  unfold eCoeff
  have h1 : ∀ r : Fin (n + 1),
      rSum (fun s : Fin (n + 1) =>
        if r.val + s.val = 2 * n then signR (r.val + n) * (a r * c s) else (0 : R)) =
      if r.val = n then a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩ else 0 := by
    intro r
    by_cases hr : r.val = n
    · have hrn : r = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hr
      subst hrn
      simp only [ite_true]
      have hsn : signR (R := R) (n + n) = 1 := by
        unfold signR; have hmod : (n + n) % 2 = 0 := by omega
        simp [hmod]
      have heq : (fun s : Fin (n + 1) =>
          if n + s.val = 2 * n then signR (n + n) * (a ⟨n, Nat.lt_succ_self n⟩ * c s) else (0 : R)) =
          (fun s : Fin (n + 1) =>
          if s.val = n then a ⟨n, Nat.lt_succ_self n⟩ * c s else 0) := by
        funext s
        have hiff : n + s.val = 2 * n ↔ s.val = n := by omega
        by_cases hs : s.val = n
        · have hnn : n + n = 2 * n := by omega
          have h2n : signR (R := R) (2 * n) = 1 := by rw [← hnn]; exact hsn
          simp only [hs, hnn, ite_true, h2n, r_one_mul]
        · have hne : n + s.val ≠ 2 * n := fun h => hs (hiff.mp h)
          simp only [hne, hs, ite_false]
      rw [heq]
      exact rSum_ite_eq ⟨n, Nat.lt_succ_self n⟩ (fun s => a ⟨n, Nat.lt_succ_self n⟩ * c s)
    · simp only [hr, ite_false]
      have hzero : ∀ {p : Nat} (g : Fin p → R), (∀ i, g i = 0) → rSum g = 0 := by
        intro p; induction p with
        | zero => intro _ _; rfl
        | succ q ihq =>
          intro g hg; simp only [rSum]
          rw [ihq (fun i => g i.castSucc) (fun i => hg i.castSucc), hg _, r_zero_add]
      apply hzero; intro s
      have hne : r.val + s.val ≠ 2 * n := by have := r.isLt; have := s.isLt; omega
      simp [hne]
  rw [rSum_congr h1]
  exact rSum_ite_eq ⟨n, Nat.lt_succ_self n⟩ (fun _ => a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩)

theorem zCoeff_zero {n : Nat} (a : Fin (n + 1) → R) :
    zCoeff a ⟨0, Nat.zero_lt_succ n⟩ = a ⟨0, Nat.zero_lt_succ n⟩ * a ⟨0, Nat.zero_lt_succ n⟩ :=
  eCoeff_zero a a

theorem zCoeff_last {n : Nat} (a : Fin (n + 1) → R) :
    zCoeff a ⟨n, Nat.lt_succ_self n⟩ = a ⟨n, Nat.lt_succ_self n⟩ * a ⟨n, Nat.lt_succ_self n⟩ :=
  eCoeff_last a a

/-- Exact formula for `(iω)^m`: real when `m` is even, purely imaginary when `m` is odd. -/
theorem cPow_cImag (ω : R) : ∀ m : Nat,
    cPow (cImag ω) m =
      if m % 2 = 0 then ⟨signR (m / 2) * rPow ω m, 0⟩
      else ⟨0, signR (m / 2) * rPow ω m⟩
  | 0 => by simp [cPow, cOne, signR_zero, rPow, r_one_mul]
  | m + 1 => by
    simp only [cPow, cPow_cImag ω m]
    by_cases hm : m % 2 = 0
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      have hdiv : (m + 1) / 2 = m / 2 := by omega
      simp only [hm, ite_true, h1, ite_false, hdiv, cMul, cImag, rPow, r_zero_mul, r_mul_zero,
                 r_sub_self, r_zero_add]
      rw [← r_mul_assoc, r_mul_comm ω (signR (m / 2)), r_mul_assoc]
    · have h1 : (m + 1) % 2 = 0 := by omega
      have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
      simp only [hm, ite_false, h1, ite_true, hdiv, signR_succ, cMul, cImag, rPow, r_zero_mul,
                 r_mul_zero, r_sub_eq_add_neg, r_zero_add, r_add_zero, r_neg_mul]
      rw [← r_mul_assoc, r_mul_comm ω (signR (m / 2)), r_mul_assoc]

theorem rPow_sq_eq (ω : R) : ∀ k : Nat, rPow (ω * ω) k = rPow ω (2 * k)
  | 0 => rfl
  | k + 1 => by
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [rPow]
    rw [rPow_sq_eq ω k, r_mul_assoc]

/-- Real part of `conj((iω)^p) * (iω)^q`. -/
theorem cMul_conj_cPow_cImag_re (ω : R) (p q : Nat) :
    (cMul (cConj (cPow (cImag ω) p)) (cPow (cImag ω) q)).re =
      if (p + q) % 2 = 0 then signR (p + (p + q) / 2) * rPow (ω * ω) ((p + q) / 2) else 0 := by
  rw [cPow_cImag ω p, cPow_cImag ω q]
  by_cases hp : p % 2 = 0
  · by_cases hq : q % 2 = 0
    · have hpq : (p + q) % 2 = 0 := by omega
      have hdiv : (p + q) / 2 = p / 2 + q / 2 := by omega
      have h2div : 2 * ((p + q) / 2) = p + q := by omega
      simp only [hp, hq, hpq, ite_true, cConj, cMul, r_neg_zero, r_mul_zero, r_zero_mul,
                 r_sub_eq_add_neg, r_add_zero]
      rw [rPow_sq_eq, h2div, rPow_add]
      have hsign : signR (R := R) (p / 2) * signR (q / 2) = signR (p + (p + q) / 2) := by
        have hmod : (p + (p + q) / 2) % 2 = (p / 2 + q / 2) % 2 := by omega
        rw [signR_congr hmod]
        unfold signR
        by_cases h1 : (p / 2) % 2 = 0 <;> by_cases h2 : (q / 2) % 2 = 0
        · have h3 : (p / 2 + q / 2) % 2 = 0 := by omega
          simp [h1, h2, h3, r_one_mul]
        · have h3 : (p / 2 + q / 2) % 2 ≠ 0 := by omega
          simp [h1, h2, h3, r_one_mul]
        · have h3 : (p / 2 + q / 2) % 2 ≠ 0 := by omega
          simp [h1, h2, h3, r_mul_one]
        · have h3 : (p / 2 + q / 2) % 2 = 0 := by omega
          simp [h1, h2, h3, r_neg_mul_neg, r_one_mul]
      rw [← hsign]
      rw [r_mul_assoc, ← r_mul_assoc (rPow ω p) (signR (q / 2)), r_mul_comm (rPow ω p) (signR (q / 2)),
          r_mul_assoc (signR (q / 2)), ← r_mul_assoc]
    · have hpq : (p + q) % 2 ≠ 0 := by omega
      simp only [hp, hq, hpq, ite_true, ite_false, cConj, cMul, r_neg_zero, r_mul_zero, r_zero_mul, r_sub_self]
  · by_cases hq : q % 2 = 0
    · have hpq : (p + q) % 2 ≠ 0 := by omega
      simp only [hp, hq, hpq, ite_true, ite_false, cConj, cMul, r_zero_mul, r_mul_zero, r_sub_self]
    · have hpq : (p + q) % 2 = 0 := by omega
      have h2div : 2 * ((p + q) / 2) = p + q := by omega
      simp only [hp, hq, hpq, ite_false, ite_true, cConj, cMul, r_zero_mul, r_sub_eq_add_neg,
                 r_zero_add, r_neg_mul, r_neg_neg]
      rw [rPow_sq_eq, h2div, rPow_add]
      have hsign : signR (R := R) (p / 2) * signR (q / 2) = signR (p + (p + q) / 2) := by
        have hmod : (p + (p + q) / 2) % 2 = (p / 2 + q / 2) % 2 := by omega
        rw [signR_congr hmod]
        unfold signR
        by_cases h1 : (p / 2) % 2 = 0 <;> by_cases h2 : (q / 2) % 2 = 0
        · have h3 : (p / 2 + q / 2) % 2 = 0 := by omega
          simp [h1, h2, h3, r_one_mul]
        · have h3 : (p / 2 + q / 2) % 2 ≠ 0 := by omega
          simp [h1, h2, h3, r_one_mul]
        · have h3 : (p / 2 + q / 2) % 2 ≠ 0 := by omega
          simp [h1, h2, h3, r_mul_one]
        · have h3 : (p / 2 + q / 2) % 2 = 0 := by omega
          simp [h1, h2, h3, r_neg_mul_neg, r_one_mul]
      rw [← hsign]
      rw [r_mul_assoc, ← r_mul_assoc (rPow ω p) (signR (q / 2)), r_mul_comm (rPow ω p) (signR (q / 2)),
          r_mul_assoc (signR (q / 2)), ← r_mul_assoc]

theorem rSum_swap {m k : Nat} (f : Fin m → Fin k → R) :
    rSum (fun i => rSum (fun j => f i j)) = rSum (fun j => rSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [rSum]
    have hzero : ∀ p : Nat, (0 : R) = rSum (fun _ : Fin p => (0 : R)) := by
      intro p; induction p with
      | zero => rfl
      | succ p ihp => simp only [rSum, ← ihp, r_zero_add]
    exact hzero k
  | succ m ihm =>
    simp only [rSum]
    rw [ihm (fun i j => f i.castSucc j), ← rSum_add]

theorem cConj_add (z w : Cpx R) : cConj (cAdd z w) = cAdd (cConj z) (cConj w) := by
  simp only [cConj, cAdd, r_neg_add]

theorem cConj_sum : ∀ {m : Nat} (f : Fin m → Cpx R), cConj (cSum f) = cSum (fun i => cConj (f i))
  | 0, _ => by simp [cSum, cConj, cZero, r_neg_zero]
  | _ + 1, f => by simp only [cSum]; rw [cConj_add, cConj_sum (fun i => f i.castSucc)]

theorem cMul_right_distrib (z₁ z₂ w : Cpx R) :
    cMul (cAdd z₁ z₂) w = cAdd (cMul z₁ w) (cMul z₂ w) := by
  have hcomm : ∀ a b : Cpx R, cMul a b = cMul b a := fun a b => by
    simp only [cMul, r_mul_comm, r_add_comm]
  rw [hcomm, cMul_left_distrib, hcomm w z₁, hcomm w z₂]

theorem cSum_mul_right : ∀ {m : Nat} (f : Fin m → Cpx R) (w : Cpx R),
    cSum (fun i => cMul (f i) w) = cMul (cSum f) w
  | 0, _, w => (cZero_mul w).symm
  | _ + 1, f, w => by simp only [cSum]; rw [cSum_mul_right (fun i => f i.castSucc) w, cMul_right_distrib]

theorem cSum_re : ∀ {m : Nat} (f : Fin m → Cpx R), (cSum f).re = rSum (fun i => (f i).re)
  | 0, _ => rfl
  | _ + 1, f => by simp only [cSum, rSum, cAdd]; rw [cSum_re (fun i => f i.castSucc)]

/-- Bilinear Imaginary-Axis Identity:
    `Re(conj(p_a(iω)) * p_c(iω)) = ∑_{j=0}^n eCoeff(a, c, j) * (ω^2)^{n-j}`. -/
theorem bilinear_imag_identity {n : Nat} (a c : Fin (n + 1) → R) (ω : R) :
    (cMul (cConj (cEval a (cImag ω))) (cEval c (cImag ω))).re =
      rSum (fun j : Fin (n + 1) => eCoeff a c j * rPow (ω * ω) (n - j.val)) := by
  unfold cEval
  rw [cConj_sum, ← cSum_mul_right, cSum_re]
  have hinner : ∀ r : Fin (n + 1),
      (cMul (cConj (cMul (cOfReal (a r)) (cPow (cImag ω) (n - r.val))))
            (cSum (fun s : Fin (n + 1) => cMul (cOfReal (c s)) (cPow (cImag ω) (n - s.val))))).re =
      rSum (fun s : Fin (n + 1) =>
        (a r * c s) * (cMul (cConj (cPow (cImag ω) (n - r.val))) (cPow (cImag ω) (n - s.val))).re) := by
    intro r
    rw [← cSum_mul_left, cSum_re]
    apply rSum_congr; intro s
    have hconj_real : ∀ (x : R) (w : Cpx R), cConj (cMul (cOfReal x) w) = cMul (cOfReal x) (cConj w) := by
      intro x w; simp only [cConj, cMul, cOfReal, r_zero_mul, r_sub_eq_add_neg, r_neg_zero, r_add_zero, r_mul_neg]
    rw [hconj_real]
    have hpull : ∀ (x y : R) (u v : Cpx R),
        (cMul (cMul (cOfReal x) u) (cMul (cOfReal y) v)).re = (x * y) * (cMul u v).re := by
      intro x y u v
      simp only [cMul, cOfReal, r_zero_mul, r_sub_eq_add_neg, r_neg_zero, r_add_zero, r_left_distrib, r_mul_neg]
      have h1 : x * u.re * (y * v.re) = (x * y) * (u.re * v.re) := by
        rw [r_mul_assoc, ← r_mul_assoc u.re y v.re, r_mul_comm u.re y, r_mul_assoc y u.re v.re, ← r_mul_assoc]
      have h2 : x * u.im * (y * v.im) = (x * y) * (u.im * v.im) := by
        rw [r_mul_assoc, ← r_mul_assoc u.im y v.im, r_mul_comm u.im y, r_mul_assoc y u.im v.im, ← r_mul_assoc]
      rw [h1, h2]
    exact hpull (a r) (c s) _ _
  rw [rSum_congr hinner]
  -- Now expand RHS and match term-by-term after swapping sums
  have hrhs : rSum (fun j : Fin (n + 1) => eCoeff a c j * rPow (ω * ω) (n - j.val)) =
      rSum (fun r : Fin (n + 1) => rSum (fun s : Fin (n + 1) =>
        rSum (fun j : Fin (n + 1) =>
          if r.val + s.val = 2 * j.val then
            signR (r.val + j.val) * (a r * c s) * rPow (ω * ω) (n - j.val)
          else 0))) := by
    have h1 : ∀ j : Fin (n + 1),
        eCoeff a c j * rPow (ω * ω) (n - j.val) =
        rSum (fun r : Fin (n + 1) => rSum (fun s : Fin (n + 1) =>
          if r.val + s.val = 2 * j.val then
            signR (r.val + j.val) * (a r * c s) * rPow (ω * ω) (n - j.val)
          else 0)) := by
      intro j
      unfold eCoeff
      rw [← rSum_mul_right]
      apply rSum_congr; intro r
      rw [← rSum_mul_right]
      apply rSum_congr; intro s
      by_cases h : r.val + s.val = 2 * j.val
      · simp [h]
      · simp [h, r_zero_mul]
    rw [rSum_congr h1, rSum_swap]
    apply rSum_congr; intro r
    rw [rSum_swap]
  rw [hrhs]
  apply rSum_congr; intro r
  apply rSum_congr; intro s
  rw [cMul_conj_cPow_cImag_re]
  have hparity : ((n - r.val) + (n - s.val)) % 2 = (r.val + s.val) % 2 := by
    have := r.isLt; have := s.isLt; omega
  by_cases hev : (r.val + s.val) % 2 = 0
  · have hmod : ((n - r.val) + (n - s.val)) % 2 = 0 := by omega
    simp only [hmod, ite_true]
    have hj_lt : (r.val + s.val) / 2 < n + 1 := by have := r.isLt; have := s.isLt; omega
    let j0 : Fin (n + 1) := ⟨(r.val + s.val) / 2, hj_lt⟩
    have hsum_j : rSum (fun j : Fin (n + 1) =>
        if r.val + s.val = 2 * j.val then
          signR (r.val + j.val) * (a r * c s) * rPow (ω * ω) (n - j.val)
        else (0 : R)) =
        signR (r.val + j0.val) * (a r * c s) * rPow (ω * ω) (n - j0.val) := by
      have heq : (fun j : Fin (n + 1) =>
          if r.val + s.val = 2 * j.val then
            signR (r.val + j.val) * (a r * c s) * rPow (ω * ω) (n - j.val)
          else (0 : R)) =
          (fun j : Fin (n + 1) =>
          if j.val = j0.val then
            signR (r.val + j.val) * (a r * c s) * rPow (ω * ω) (n - j.val)
          else 0) := by
        funext j
        have hiff : r.val + s.val = 2 * j.val ↔ j.val = j0.val := by
          change r.val + s.val = 2 * j.val ↔ j.val = (r.val + s.val) / 2; omega
        by_cases hj : j.val = j0.val
        · simp [hiff.mpr hj, hj]
        · have hne : r.val + s.val ≠ 2 * j.val := fun h => hj (hiff.mp h)
          simp [hne, hj]
      rw [heq]
      exact rSum_ite_eq j0 (fun j => signR (r.val + j.val) * (a r * c s) * rPow (ω * ω) (n - j.val))
    rw [hsum_j]
    have hexp : ((n - r.val) + (n - s.val)) / 2 = n - j0.val := by
      change ((n - r.val) + (n - s.val)) / 2 = n - (r.val + s.val) / 2
      have := r.isLt; have := s.isLt; omega
    have hsg : signR (R := R) ((n - r.val) + ((n - r.val) + (n - s.val)) / 2) =
        signR (r.val + j0.val) := by
      apply signR_congr
      change ((n - r.val) + ((n - r.val) + (n - s.val)) / 2) % 2 = (r.val + (r.val + s.val) / 2) % 2
      have := r.isLt; have := s.isLt; omega
    rw [hsg, hexp, ← r_mul_assoc, r_mul_comm (a r * c s) (signR (r.val + j0.val))]
  · have hmod : ((n - r.val) + (n - s.val)) % 2 ≠ 0 := by omega
    simp only [hmod, ite_false, r_mul_zero]
    symm
    have hzero : ∀ {p : Nat} (g : Fin p → R), (∀ i, g i = 0) → rSum g = 0 := by
      intro p; induction p with
      | zero => intro _ _; rfl
      | succ q ihq =>
        intro g hg; simp only [rSum]
        rw [ihq (fun i => g i.castSucc) (fun i => hg i.castSucc), hg _, r_zero_add]
    apply hzero; intro j
    have hne : r.val + s.val ≠ 2 * j.val := by omega
    simp [hne]

/-- Master Imaginary-Axis Identity for the ray `p_0(t) + k p_1(t)`:
    `Re(conj(p_0(iω)) * (p_0(iω) + k p_1(iω))) = ∑_{j=0}^n (z_j + k e_j) * (ω^2)^{n-j}`. -/
theorem master_imag_identity {n : Nat} (a c : Fin (n + 1) → R) (k ω : R) :
    (cMul (cConj (cEval a (cImag ω))) (cEval (fun j => a j + k * c j) (cImag ω))).re =
      rSum (fun j : Fin (n + 1) => (zCoeff a j + k * eCoeff a c j) * rPow (ω * ω) (n - j.val)) := by
  rw [cEval_lincomb, cMul_left_distrib]
  simp only [cAdd]
  have hmulk : (cMul (cConj (cEval a (cImag ω))) (cMul (cOfReal k) (cEval c (cImag ω)))).re =
      k * (cMul (cConj (cEval a (cImag ω))) (cEval c (cImag ω))).re := by
    have hcomm : ∀ u v : Cpx R, cMul u v = cMul v u := fun u v => by
      simp only [cMul, r_mul_comm, r_add_comm]
    have hassoc : ∀ x y z : Cpx R, cMul (cMul x y) z = cMul x (cMul y z) := fun x y z => by
      simp only [cMul, r_left_distrib, r_right_distrib, r_sub_eq_add_neg, r_neg_add,
                 r_mul_neg, r_neg_mul, r_mul_assoc]
      have hre : x.re * (y.re * z.re) + -(x.im * (y.im * z.re)) + (-(x.re * (y.im * z.im)) + -(x.im * (y.re * z.im))) =
          x.re * (y.re * z.re) + -(x.re * (y.im * z.im)) + (-(x.im * (y.re * z.im)) + -(x.im * (y.im * z.re))) := by
        rw [r_add_assoc (x.re * (y.re * z.re)), ← r_add_assoc (-(x.im * (y.im * z.re))),
            r_add_comm (-(x.im * (y.im * z.re))) (-(x.re * (y.im * z.im))),
            r_add_assoc (-(x.re * (y.im * z.im))), ← r_add_assoc (x.re * (y.re * z.re))]
        rw [r_add_comm (-(x.im * (y.im * z.re))) (-(x.im * (y.re * z.im)))]
      have him : x.re * (y.re * z.im) + -(x.im * (y.im * z.im)) + (x.re * (y.im * z.re) + x.im * (y.re * z.re)) =
          x.re * (y.re * z.im) + x.re * (y.im * z.re) + (x.im * (y.re * z.re) + -(x.im * (y.im * z.im))) := by
        rw [r_add_assoc (x.re * (y.re * z.im)), ← r_add_assoc (-(x.im * (y.im * z.im))),
            r_add_comm (-(x.im * (y.im * z.im))) (x.re * (y.im * z.re)),
            r_add_assoc (x.re * (y.im * z.re)), ← r_add_assoc (x.re * (y.re * z.im))]
        rw [r_add_comm (-(x.im * (y.im * z.im))) (x.im * (y.re * z.re))]
      rw [hre, him]
    rw [← hassoc, hcomm (cConj (cEval a (cImag ω))) (cOfReal k), hassoc]
    simp only [cMul, cOfReal, r_zero_mul, r_sub_eq_add_neg, r_neg_zero, r_add_zero]
  rw [hmulk, bilinear_imag_identity a a ω, bilinear_imag_identity a c ω]
  rw [← rSum_mul_left, ← rSum_add]
  apply rSum_congr; intro j
  unfold zCoeff
  rw [r_right_distrib, r_mul_assoc]

/-! ## Section 5: Complete Resolution of Open Problem 7 -/

/-- Exact specification of the Minimum Left Extreme `k_min` of the ray `p_0(t) + k p_1(t)`:
    `k_min = inf { K ∈ R | ∀ k > K, p_0 + k p_1 is Hurwitz }`. -/
def IsKMin {n : Nat} (a c : Fin (n + 1) → R) (kmin : R) : Prop :=
  (∀ k, kmin < k → IsHurwitz (fun j => a j + k * c j)) ∧
  (∀ K, (∀ k, K < k → IsHurwitz (fun j => a j + k * c j)) → kmin ≤ K)

/-- Helper: if `p_0 + k p_1` is Hurwitz for all `k > k₀` and ALSO Hurwitz at `k = k₀`,
    then `k_min < k₀`. -/
theorem kmin_lt_of_hurwitz_at [FTA : HasFTA R] {n : Nat} {a c : Fin (n + 1) → R} {kmin k₀ : R}
    (hkmin : IsKMin a c kmin)
    (hray : ∀ k, k₀ < k → IsHurwitz (fun j => a j + k * c j))
    (hat : IsHurwitz (fun j => a j + k₀ * c j)) :
    kmin < k₀ := by
  obtain ⟨ε, hεpos, hopen⟩ := hurwitz_open hat c
  let two : R := 1 + 1
  have hε2pos : (0 : R) < ε / two := r_div_pos hεpos r_two_pos
  have hray2 : ∀ k, k₀ - ε / two < k → IsHurwitz (fun j => a j + k * c j) := by
    intro k hk
    rcases r_lt_or_le k₀ k with hgt | hle
    · exact hray k hgt
    · have habs : rAbs (k - k₀) < ε := by
        apply rAbs_lt_iff.mpr
        constructor
        · have h1 : -(ε / two) < k - k₀ := by
            have ha := r_add_lt_add_right hk (-k₀)
            rw [r_sub_eq_add_neg, r_add_comm k₀ (-(ε / two)), r_add_assoc, r_add_right_neg, r_add_zero] at ha
            exact ha
          have h2 : ε / two < ε := by
            apply (r_div_lt_iff r_two_pos).mpr
            rw [r_left_distrib, r_mul_one]
            have h := r_add_lt_add_left hεpos ε; rw [r_add_zero] at h; exact h
          exact r_lt_trans (r_neg_lt_neg h2) h1
        · have h1 : k - k₀ ≤ 0 := by
            have ha := r_add_le_add_right hle (-k₀); rw [r_add_right_neg] at ha; exact ha
          exact r_lt_of_le_of_lt h1 hεpos
      have hht := hopen (k - k₀) habs
      have hfun : (fun j : Fin (n + 1) => a j + k₀ * c j + (k - k₀) * c j) =
          (fun j => a j + k * c j) := by
        funext j
        rw [r_add_assoc, ← r_right_distrib, r_sub_eq_add_neg, r_add_comm k (-k₀),
            ← r_add_assoc, r_add_right_neg, r_zero_add]
      rw [hfun] at hht; exact hht
  have hle : kmin ≤ k₀ - ε / two := hkmin.2 (k₀ - ε / two) hray2
  have hlt : k₀ - ε / two < k₀ := by
    rw [r_sub_eq_add_neg]
    have h := r_add_lt_add_left (r_neg_neg_lt hε2pos) k₀; rw [r_add_zero] at h; exact h
  exact r_lt_of_le_of_lt hle hlt

/-- Helper: positive-ray stability when `eCoeff a c j ≥ 0` for all `j` and `c 0 ≥ 0`:
    `p_0 + k p_1` is Hurwitz for every `k ≥ 0`. -/
theorem ray_hurwitz_nonneg [FTA : HasFTA R] {n : Nat} {a c : Fin (n + 1) → R}
    (ha : IsHurwitz a) (hc0 : (0 : R) ≤ c ⟨0, Nat.zero_lt_succ n⟩)
    (he : ∀ j : Fin (n + 1), (0 : R) ≤ eCoeff a c j) :
    ∀ k, (0 : R) ≤ k → IsHurwitz (fun j => a j + k * c j) := by
  intro k hk
  -- Apply boundary_crossing on [0, k] in reverse? No, boundary_crossing needs Hurwitz at k₁!
  -- Here we know Hurwitz at 0 and want Hurwitz at k ≥ 0: apply boundary_crossing to (a, -c) on [-k, 0]!
  have hbc := boundary_crossing a (fun j => -c j) (k₀ := -k) (k₁ := 0)
    (by have h := r_neg_le_neg hk; rw [r_neg_zero] at h; exact h)
    (by
      intro t ht0 ht1
      have hnt : (0 : R) ≤ -t := by have h := r_neg_le_neg ht1; rw [r_neg_zero] at h; exact h
      have hterm : (0 : R) ≤ t * (-c ⟨0, Nat.zero_lt_succ n⟩) := by
        rw [r_mul_neg, ← r_neg_mul]; exact r_mul_nonneg hnt hc0
      exact r_add_pos_of_pos_of_nonneg ha.1 hterm)
    (by
      have hfun : (fun j : Fin (n + 1) => a j + (0 : R) * (-c j)) = a := by
        funext j; rw [r_zero_mul, r_add_zero]
      rw [hfun]; exact ha)
    (by
      intro t ht0 ht1 ω heval0
      have hnt : (0 : R) ≤ -t := by have h := r_neg_le_neg ht1; rw [r_neg_zero] at h; exact h
      have hfun : (fun j : Fin (n + 1) => a j + t * (-c j)) = (fun j => a j + (-t) * c j) := by
        funext j; rw [r_mul_neg, r_neg_mul]
      rw [hfun] at heval0
      have hre0 : (cMul (cConj (cEval a (cImag ω))) (cEval (fun j => a j + (-t) * c j) (cImag ω))).re = 0 := by
        rw [heval0, cMul_zero]; rfl
      -- Meanwhile LHS = |a(iω)|^2 + (-t) * ∑ e_j (ω^2)^(n-j) > 0!
      have hnorm_pos : (0 : R) < cNormSq (cEval a (cImag ω)) := by
        have hne : cEval a (cImag ω) ≠ cZero := fun hz =>
          r_lt_irrefl 0 (ha.2 (cImag ω) hz)
        rcases cNormSq_nonneg (cEval a (cImag ω)) with hp | h0
        · exact hp
        · exact False.elim (hne ((cNormSq_eq_zero_iff _).mp h0.symm))
      have hlhs : (cMul (cConj (cEval a (cImag ω))) (cEval (fun j => a j + (-t) * c j) (cImag ω))).re =
          cNormSq (cEval a (cImag ω)) + (-t) * rSum (fun j : Fin (n + 1) => eCoeff a c j * rPow (ω * ω) (n - j.val)) := by
        rw [master_imag_identity, ← bilinear_imag_identity a c ω]
        -- Re(conj(z) * z) = cNormSq z
        have hself : (cMul (cConj (cEval a (cImag ω))) (cEval a (cImag ω))).re = cNormSq (cEval a (cImag ω)) := by
          simp only [cMul, cConj, cNormSq, r_neg_mul, r_sub_eq_add_neg, r_neg_neg]
        rw [← hself, bilinear_imag_identity a a ω, bilinear_imag_identity a c ω, ← rSum_mul_left, ← rSum_add]
        apply rSum_congr; intro j; unfold zCoeff; rw [r_right_distrib, r_mul_assoc]
      have hsum_nn : (0 : R) ≤ (-t) * rSum (fun j : Fin (n + 1) => eCoeff a c j * rPow (ω * ω) (n - j.val)) :=
        r_mul_nonneg hnt (rSum_nonneg (fun j => r_mul_nonneg (he j) (rPow_nonneg (r_sq_nonneg ω) _)))
      have hpos := r_add_pos_of_pos_of_nonneg hnorm_pos hsum_nn
      rw [← hlhs] at hpos
      exact r_ne_of_gt hpos hre0)
  have hres := hbc (-k) (r_le_refl (-k)) (by have h := r_neg_le_neg hk; rw [r_neg_zero] at h; exact h)
  have hfun : (fun j : Fin (n + 1) => a j + (-k) * (-c j)) = (fun j => a j + k * c j) := by
    funext j; rw [r_neg_mul_neg]
  rw [hfun] at hres; exact hres

/-- Key lemma (Strict degree `c 0 = 0`): At any `k` with `z_j + k e_j ≥ 0` for all `j ≥ 1`,
    `p_0(iω) + k p_1(iω) ≠ 0` for every NONZERO `ω ≠ 0`! -/
theorem strict_deg_no_nonzero_imag {n : Nat} {a c : Fin (n + 1) → R}
    (ha0 : a ⟨0, Nat.zero_lt_succ n⟩ = 1) (hc0 : c ⟨0, Nat.zero_lt_succ n⟩ = 0)
    {k : R} (hcoeff : ∀ j : Fin (n + 1), 1 ≤ j.val → (0 : R) ≤ zCoeff a j + k * eCoeff a c j)
    (ω : R) (hω : ω ≠ 0) :
    cEval (fun j => a j + k * c j) (cImag ω) ≠ cZero := by
  intro heval0
  have hre0 : (cMul (cConj (cEval a (cImag ω))) (cEval (fun j => a j + k * c j) (cImag ω))).re = 0 := by
    rw [heval0, cMul_zero]; rfl
  rw [master_imag_identity] at hre0
  -- All terms are ≥ 0, and term j = 0 is (1 + k * 0) * (ω^2)^n = (ω^2)^n > 0!
  have hterm_nn : ∀ j : Fin (n + 1),
      (0 : R) ≤ (zCoeff a j + k * eCoeff a c j) * rPow (ω * ω) (n - j.val) := by
    intro j
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hj0
      subst hj
      rw [zCoeff_zero, eCoeff_zero, ha0, hc0, r_mul_one, r_mul_zero, r_mul_zero, r_add_zero, r_one_mul]
      exact rPow_nonneg (r_sq_nonneg ω) _
    · exact r_mul_nonneg (hcoeff j (Nat.pos_of_ne_zero hj0)) (rPow_nonneg (r_sq_nonneg ω) _)
  have hge := rSum_ge_single hterm_nn ⟨0, Nat.zero_lt_succ n⟩
  rw [zCoeff_zero, eCoeff_zero, ha0, hc0, r_mul_one, r_mul_zero, r_mul_zero, r_add_zero, r_one_mul] at hge
  have hpos : (0 : R) < rPow (ω * ω) (n - 0) := rPow_pos (r_sq_pos_of_ne_zero hω) _
  exact r_ne_of_gt (r_lt_of_lt_of_le hpos hge) hre0

/-- **Theorem 10 (Aguirre-Hernández et al., 2018)** proved completely from scratch:
    Under `a 0 = 1`, `IsHurwitz a`, `c 0 = 0`, `∀ j ≥ 1, e_j ≥ 0`, and `∀ j ≥ 1, z_j + k₀ e_j ≥ 0`,
    every `k > k₀` with `0 < a n + k c n` (in particular every `k > k₀` when `e_j > 0`) makes
    `p_0 + k p_1` Hurwitz! -/
theorem theorem10_hurwitz_ray [FTA : HasFTA R] {n : Nat} {a c : Fin (n + 1) → R}
    (_hn : 1 ≤ n)
    (ha0 : a ⟨0, Nat.zero_lt_succ n⟩ = 1) (ha : IsHurwitz a)
    (hc0 : c ⟨0, Nat.zero_lt_succ n⟩ = 0)
    (he_nn : ∀ j : Fin (n + 1), 1 ≤ j.val → (0 : R) ≤ eCoeff a c j)
    {k₀ : R} (hk0 : ∀ j : Fin (n + 1), 1 ≤ j.val → (0 : R) ≤ zCoeff a j + k₀ * eCoeff a c j)
    (hconst_gt : ∀ k, k₀ < k → (0 : R) < a ⟨n, Nat.lt_succ_self n⟩ + k * c ⟨n, Nat.lt_succ_self n⟩) :
    ∀ k, k₀ < k → IsHurwitz (fun j => a j + k * c j) := by
  intro k hk
  let k₁ : R := rMax 0 k
  have hk0k1 : k ≤ k₁ := rMax_ge_right 0 k
  have h0k1 : (0 : R) ≤ k₁ := rMax_ge_left 0 k
  have he_all : ∀ j : Fin (n + 1), (0 : R) ≤ eCoeff a c j := by
    intro j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hj
      subst hj0; rw [eCoeff_zero, hc0, r_mul_zero]; exact r_le_refl 0
    · exact he_nn j (Nat.pos_of_ne_zero hj)
  have hhurw1 : IsHurwitz (fun j => a j + k₁ * c j) :=
    ray_hurwitz_nonneg ha (by rw [hc0]; exact r_le_refl 0) he_all k₁ h0k1
  have hbc := boundary_crossing a c hk0k1
    (fun t _ _ => by rw [ha0, hc0, r_mul_zero, r_add_zero]; exact r_zero_lt_one)
    hhurw1
    (fun t hkt _ ω => by
      by_cases hω : ω = 0
      · subst hω
        change cEval (fun j => a j + t * c j) cZero ≠ cZero
        rw [cEval_zero]
        intro hz
        have hre : a ⟨n, Nat.lt_succ_self n⟩ + t * c ⟨n, Nat.lt_succ_self n⟩ = 0 := congrArg Cpx.re hz
        exact r_ne_of_gt (hconst_gt t (r_lt_of_lt_of_le hk hkt)) hre
      · apply strict_deg_no_nonzero_imag ha0 hc0 _ ω hω
        intro j hj
        have htk0 : k₀ ≤ t := r_le_trans (r_le_of_lt hk) hkt
        have h1 := r_mul_le_mul_of_nonneg_right htk0 (he_nn j hj)
        exact r_le_trans (hk0 j hj) (r_add_le_add_left h1 (zCoeff a j)))
  exact hbc k (r_le_refl k) hk0k1

/-- **MAIN THEOREM 1 (Complete Resolution of Open Problem 7 for Theorem 10, `deg(p_0) = n > deg(p_1)`):**
    Let `p_0(t) = t^n + a_1 t^{n-1} + ... + a_n` be a monic real Hurwitz polynomial (`n ≥ 1`),
    `p_1(t) = ∑_{j=1}^n c_j t^{n-j}` (`c_0 = 0`), with `e_j = (E_{(n,n-1)} c)_j > 0` for all `j = 1..n`.
    Let `k_0 = max_{j=1..n} (-z_j / e_j)` (specified by `hk0_ub` and `hk0_attained`) and let `k_min`
    be the Minimum Left Extreme of `p_0 + k p_1`. Then:
      1. `k_min ≤ k_0` (Theorem 10).
      2. **`k_0 = k_min` if and only if `k_0 = -a_n / c_n`**
         (equivalently, the maximum defining `k_0` is achieved at the last row `j = n`). -/
theorem open_problem_7_strict_degree [FTA : HasFTA R] {n : Nat} (hn : 1 ≤ n)
    {a c : Fin (n + 1) → R}
    (ha0 : a ⟨0, Nat.zero_lt_succ n⟩ = 1) (ha : IsHurwitz a)
    (hc0 : c ⟨0, Nat.zero_lt_succ n⟩ = 0)
    (he_pos : ∀ j : Fin (n + 1), 1 ≤ j.val → (0 : R) < eCoeff a c j)
    {k₀ kmin : R}
    (hk0_ub : ∀ j : Fin (n + 1), 1 ≤ j.val → -zCoeff a j / eCoeff a c j ≤ k₀)
    (hkmin : IsKMin a c kmin) :
    kmin ≤ k₀ ∧
    (k₀ = kmin ↔ k₀ = -(a ⟨n, Nat.lt_succ_self n⟩) / c ⟨n, Nat.lt_succ_self n⟩) := by
  have han_pos : (0 : R) < a ⟨n, Nat.lt_succ_self n⟩ := hurwitz_const_pos ha
  have hen_pos : (0 : R) < eCoeff a c ⟨n, Nat.lt_succ_self n⟩ := he_pos ⟨n, Nat.lt_succ_self n⟩ hn
  have hcn_pos : (0 : R) < c ⟨n, Nat.lt_succ_self n⟩ := by
    rw [eCoeff_last] at hen_pos
    rcases RF.lt_trichotomy 0 (c ⟨n, Nat.lt_succ_self n⟩) with hp | h0 | hneg
    · exact hp
    · rw [← h0, r_mul_zero] at hen_pos; exact False.elim (r_lt_irrefl 0 hen_pos)
    · exfalso
      have h1 := r_mul_pos han_pos (r_neg_pos hneg)
      rw [r_mul_neg] at h1
      have h2 := r_neg_neg_lt h1; rw [r_neg_neg] at h2
      exact r_lt_asymm hen_pos h2
  -- Exact equality of last ratio: -z_n / e_n = -a_n / c_n
  have hlast_ratio : -zCoeff a ⟨n, Nat.lt_succ_self n⟩ / eCoeff a c ⟨n, Nat.lt_succ_self n⟩ =
      -(a ⟨n, Nat.lt_succ_self n⟩) / c ⟨n, Nat.lt_succ_self n⟩ := by
    rw [zCoeff_last, eCoeff_last]
    have hmul : (-(a ⟨n, Nat.lt_succ_self n⟩ * a ⟨n, Nat.lt_succ_self n⟩) /
        (a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩)) *
        (a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩) =
        (-(a ⟨n, Nat.lt_succ_self n⟩) / c ⟨n, Nat.lt_succ_self n⟩) *
        (a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩) := by
      rw [r_div_mul_cancel (r_ne_of_gt (r_mul_pos han_pos hcn_pos))]
      rw [r_mul_comm (a ⟨n, Nat.lt_succ_self n⟩) (c ⟨n, Nat.lt_succ_self n⟩),
          ← r_mul_assoc, r_div_mul_cancel (r_ne_of_gt hcn_pos), r_neg_mul]
    have hne : a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩ ≠ 0 :=
      r_ne_of_gt (r_mul_pos han_pos hcn_pos)
    have h2 := congrArg (fun x => x / (a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩)) hmul
    rw [r_mul_div_cancel hne, r_mul_div_cancel hne] at h2; exact h2
  -- From hk0_ub: z_j + k₀ e_j ≥ 0 for all j ≥ 1
  have hk0_nn : ∀ j : Fin (n + 1), 1 ≤ j.val → (0 : R) ≤ zCoeff a j + k₀ * eCoeff a c j := by
    intro j hj
    have h1 := (r_div_le_iff (he_pos j hj)).mp (hk0_ub j hj)
    have h2 := r_add_le_add_left h1 (zCoeff a j)
    rw [r_add_right_neg] at h2; exact h2
  have hlast_le_k0 : -(a ⟨n, Nat.lt_succ_self n⟩) / c ⟨n, Nat.lt_succ_self n⟩ ≤ k₀ := by
    rw [← hlast_ratio]; exact hk0_ub ⟨n, Nat.lt_succ_self n⟩ hn
  -- Prove Theorem 10: ∀ k > k₀, p_0 + k p_1 is Hurwitz
  have hray : ∀ k, k₀ < k → IsHurwitz (fun j => a j + k * c j) := by
    apply theorem10_hurwitz_ray hn ha0 ha hc0 (fun j hj => r_le_of_lt (he_pos j hj)) hk0_nn
    intro k hk
    have h1 : -(a ⟨n, Nat.lt_succ_self n⟩) / c ⟨n, Nat.lt_succ_self n⟩ < k :=
      r_lt_of_le_of_lt hlast_le_k0 hk
    have h2 := (r_div_lt_iff hcn_pos).mp h1
    have h3 := r_add_lt_add_left h2 (a ⟨n, Nat.lt_succ_self n⟩)
    rw [r_add_right_neg] at h3; exact h3
  have hkmin_le : kmin ≤ k₀ := hkmin.2 k₀ hray
  refine ⟨hkmin_le, ?_⟩
  constructor
  · -- (→) If k₀ = kmin, then k₀ = -a_n / c_n
    intro heq
    rcases hlast_le_k0 with hlt | hlast_eq
    · exfalso
      -- Since k₀ > -a_n / c_n, a_n + k₀ c_n > 0!
      have hconst0 : (0 : R) < a ⟨n, Nat.lt_succ_self n⟩ + k₀ * c ⟨n, Nat.lt_succ_self n⟩ := by
        have h1 := (r_div_lt_iff hcn_pos).mp hlt
        have h2 := r_add_lt_add_left h1 (a ⟨n, Nat.lt_succ_self n⟩)
        rw [r_add_right_neg] at h2; exact h2
      -- Therefore p_0 + k₀ p_1 has NO roots on the imaginary axis, hence IS Hurwitz by boundary_crossing!
      let k₁ : R := k₀ + 1
      have hk01 : k₀ ≤ k₁ := by
        have h := r_add_le_add_left (r_le_of_lt r_zero_lt_one) k₀; rw [r_add_zero] at h; exact h
      have hhurw1 : IsHurwitz (fun j => a j + k₁ * c j) :=
        hray k₁ (by have h := r_add_lt_add_left r_zero_lt_one k₀; rw [r_add_zero] at h; exact h)
      have hat : IsHurwitz (fun j => a j + k₀ * c j) := by
        have hbc := boundary_crossing a c hk01
          (fun t _ _ => by rw [ha0, hc0, r_mul_zero, r_add_zero]; exact r_zero_lt_one)
          hhurw1
          (fun t hkt _ ω => by
            by_cases hω : ω = 0
            · subst hω
              change cEval (fun j => a j + t * c j) cZero ≠ cZero
              rw [cEval_zero]; intro hz
              have hre : a ⟨n, Nat.lt_succ_self n⟩ + t * c ⟨n, Nat.lt_succ_self n⟩ = 0 := congrArg Cpx.re hz
              have hpos : (0 : R) < a ⟨n, Nat.lt_succ_self n⟩ + t * c ⟨n, Nat.lt_succ_self n⟩ :=
                r_lt_of_lt_of_le hconst0
                  (r_add_le_add_left (r_mul_le_mul_of_nonneg_right hkt (r_le_of_lt hcn_pos)) _)
              exact r_ne_of_gt hpos hre
            · apply strict_deg_no_nonzero_imag ha0 hc0 _ ω hω
              intro j hj
              exact r_le_trans (hk0_nn j hj)
                (r_add_le_add_left (r_mul_le_mul_of_nonneg_right hkt (r_le_of_lt (he_pos j hj))) _))
        exact hbc k₀ (r_le_refl k₀) hk01
      have hlt_kmin := kmin_lt_of_hurwitz_at hkmin hray hat
      rw [heq] at hlt_kmin
      exact r_lt_irrefl kmin hlt_kmin
    · exact hlast_eq.symm
  · -- (←) If k₀ = -a_n / c_n, then p_0 + k₀ p_1 has root t = 0, so kmin ≥ k₀, hence k₀ = kmin
    intro hlast_eq
    apply r_le_antisymm _ hkmin_le
    rcases r_lt_or_le kmin k₀ with hlt | hge
    · exfalso
      have hat := hkmin.1 k₀ hlt
      have hc0_val : a ⟨n, Nat.lt_succ_self n⟩ + k₀ * c ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        rw [hlast_eq, r_div_mul_cancel (r_ne_of_gt hcn_pos), r_add_right_neg]
      have h0 : cEval (fun j => a j + k₀ * c j) cZero = cZero := by
        rw [cEval_zero, hc0_val]; rfl
      exact r_lt_irrefl 0 (hat.2 cZero h0)
    · exact hge

/-- **MAIN THEOREM 2 (General Semipositive Case `E_{(n,n-1)} c ⪈ 0` allowing zero entries):**
    If `e_j ≥ 0` for all `j ≥ 1`, `z_j + k₀ e_j ≥ 0` for all `j ≥ 1`, and `c_n ≥ 0`, then:
    1. `k_min ≤ k_0`.
    2. **`k_0 = k_min` if and only if `0 < c_n` AND `k_0 = -a_n / c_n`**. -/
theorem open_problem_7_general_semipos [FTA : HasFTA R] {n : Nat} (hn : 1 ≤ n)
    {a c : Fin (n + 1) → R}
    (ha0 : a ⟨0, Nat.zero_lt_succ n⟩ = 1) (ha : IsHurwitz a)
    (hc0 : c ⟨0, Nat.zero_lt_succ n⟩ = 0)
    (hcn_nn : (0 : R) ≤ c ⟨n, Nat.lt_succ_self n⟩)
    (he_nn : ∀ j : Fin (n + 1), 1 ≤ j.val → (0 : R) ≤ eCoeff a c j)
    {k₀ kmin : R}
    (hk0_nn : ∀ j : Fin (n + 1), 1 ≤ j.val → (0 : R) ≤ zCoeff a j + k₀ * eCoeff a c j)
    (hkmin : IsKMin a c kmin) :
    kmin ≤ k₀ ∧
    (k₀ = kmin ↔ (0 : R) < c ⟨n, Nat.lt_succ_self n⟩ ∧
                  k₀ = -(a ⟨n, Nat.lt_succ_self n⟩) / c ⟨n, Nat.lt_succ_self n⟩) := by
  have han_pos : (0 : R) < a ⟨n, Nat.lt_succ_self n⟩ := hurwitz_const_pos ha
  -- From hk0_nn at j = n: 0 ≤ a_n^2 + k₀ a_n c_n = a_n * (a_n + k₀ c_n), so 0 ≤ a_n + k₀ c_n!
  have hconst_nn : (0 : R) ≤ a ⟨n, Nat.lt_succ_self n⟩ + k₀ * c ⟨n, Nat.lt_succ_self n⟩ := by
    have h1 := hk0_nn ⟨n, Nat.lt_succ_self n⟩ hn
    rw [zCoeff_last, eCoeff_last] at h1
    have hfac : a ⟨n, Nat.lt_succ_self n⟩ * a ⟨n, Nat.lt_succ_self n⟩ +
        k₀ * (a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩) =
        a ⟨n, Nat.lt_succ_self n⟩ * (a ⟨n, Nat.lt_succ_self n⟩ + k₀ * c ⟨n, Nat.lt_succ_self n⟩) := by
      rw [r_left_distrib, ← r_mul_assoc, r_mul_comm k₀ (a ⟨n, Nat.lt_succ_self n⟩), r_mul_assoc]
    rw [hfac] at h1
    rcases r_lt_or_le (a ⟨n, Nat.lt_succ_self n⟩ + k₀ * c ⟨n, Nat.lt_succ_self n⟩) 0 with hneg | hnn
    · exfalso
      have hp := r_mul_pos han_pos (r_neg_pos hneg)
      rw [r_mul_neg] at hp
      have h2 := r_neg_neg_lt hp; rw [r_neg_neg] at h2
      exact r_not_lt_of_le h1 h2
    · exact hnn
  have hconst_gt : ∀ k, k₀ < k → (0 : R) < a ⟨n, Nat.lt_succ_self n⟩ + k * c ⟨n, Nat.lt_succ_self n⟩ := by
    intro k hk
    rcases hcn_nn with hcn_pos | hcn_zero
    · have h1 := r_mul_lt_mul_of_pos_right hk hcn_pos
      exact r_lt_of_le_of_lt hconst_nn (r_add_lt_add_left h1 _)
    · rw [← hcn_zero, r_mul_zero, r_add_zero]; exact han_pos
  have hray : ∀ k, k₀ < k → IsHurwitz (fun j => a j + k * c j) :=
    theorem10_hurwitz_ray hn ha0 ha hc0 he_nn hk0_nn hconst_gt
  have hkmin_le : kmin ≤ k₀ := hkmin.2 k₀ hray
  refine ⟨hkmin_le, ?_⟩
  constructor
  · intro heq
    have hconst_zero : a ⟨n, Nat.lt_succ_self n⟩ + k₀ * c ⟨n, Nat.lt_succ_self n⟩ = 0 := by
      rcases hconst_nn with hconst_pos | hzero
      · exfalso
        let k₁ : R := k₀ + 1
        have hk01 : k₀ ≤ k₁ := by
          have h := r_add_le_add_left (r_le_of_lt r_zero_lt_one) k₀; rw [r_add_zero] at h; exact h
        have hhurw1 : IsHurwitz (fun j => a j + k₁ * c j) :=
          hray k₁ (by have h := r_add_lt_add_left r_zero_lt_one k₀; rw [r_add_zero] at h; exact h)
        have hat : IsHurwitz (fun j => a j + k₀ * c j) := by
          have hbc := boundary_crossing a c hk01
            (fun t _ _ => by rw [ha0, hc0, r_mul_zero, r_add_zero]; exact r_zero_lt_one)
            hhurw1
            (fun t hkt _ ω => by
              by_cases hω : ω = 0
              · subst hω
                change cEval (fun j => a j + t * c j) cZero ≠ cZero
                rw [cEval_zero]; intro hz
                have hre : a ⟨n, Nat.lt_succ_self n⟩ + t * c ⟨n, Nat.lt_succ_self n⟩ = 0 := congrArg Cpx.re hz
                have hpos : (0 : R) < a ⟨n, Nat.lt_succ_self n⟩ + t * c ⟨n, Nat.lt_succ_self n⟩ :=
                  r_lt_of_lt_of_le hconst_pos
                    (r_add_le_add_left (r_mul_le_mul_of_nonneg_right hkt hcn_nn) _)
                exact r_ne_of_gt hpos hre
              · apply strict_deg_no_nonzero_imag ha0 hc0 _ ω hω
                intro j hj
                exact r_le_trans (hk0_nn j hj)
                  (r_add_le_add_left (r_mul_le_mul_of_nonneg_right hkt (he_nn j hj)) _))
          exact hbc k₀ (r_le_refl k₀) hk01
        have hlt_kmin := kmin_lt_of_hurwitz_at hkmin hray hat
        rw [heq] at hlt_kmin
        exact r_lt_irrefl kmin hlt_kmin
      · exact hzero.symm
    have hcn_pos : (0 : R) < c ⟨n, Nat.lt_succ_self n⟩ := by
      rcases hcn_nn with hp | h0
      · exact hp
      · rw [← h0, r_mul_zero, r_add_zero] at hconst_zero
        exact False.elim (r_ne_of_gt han_pos hconst_zero)
    refine ⟨hcn_pos, ?_⟩
    have h1 : k₀ * c ⟨n, Nat.lt_succ_self n⟩ = -(a ⟨n, Nat.lt_succ_self n⟩) :=
      (r_neg_eq_of_add_eq_zero hconst_zero).symm
    have h2 := congrArg (fun x => x / c ⟨n, Nat.lt_succ_self n⟩) h1
    rw [r_mul_div_cancel (r_ne_of_gt hcn_pos)] at h2; exact h2
  · intro ⟨hcn_pos, hlast_eq⟩
    apply r_le_antisymm _ hkmin_le
    rcases r_lt_or_le kmin k₀ with hlt | hge
    · exfalso
      have hat := hkmin.1 k₀ hlt
      have hc0_val : a ⟨n, Nat.lt_succ_self n⟩ + k₀ * c ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        rw [hlast_eq, r_div_mul_cancel (r_ne_of_gt hcn_pos), r_add_right_neg]
      have h0 : cEval (fun j => a j + k₀ * c j) cZero = cZero := by
        rw [cEval_zero, hc0_val]; rfl
      exact r_lt_irrefl 0 (hat.2 cZero h0)
    · exact hge

/-- **MAIN THEOREM 3 (Complete Resolution of Open Problem 7 for Remark 14, equal degree `deg(p_0) = deg(p_1) = n`):**
    Let `p_0(t) = t^n + a_1 t^{n-1} + ... + a_n` be monic Hurwitz (`n ≥ 1`),
    `p_1(t) = ∑_{j=0}^n c_j t^{n-j}` with `e_j = (E_{(n,n)} c)_j > 0` for all `j = 0..n`.
    Let `k_0 = max_{j=0..n} (-z_j / e_j)` and let `k_min` be the Minimum Left Extreme of `p_0 + k p_1`. Then:
      1. `k_min ≤ k_0` (Remark 14, proved completely from scratch!).
      2. **`k_0 = k_min` if and only if `k_0 = -1 / c_0` OR `k_0 = -a_n / c_n`**
         (equivalently, the maximum defining `k_0` is achieved at an extreme index `j ∈ {0, n}`). -/
theorem open_problem_7_equal_degree [FTA : HasFTA R] {n : Nat} (_hn : 1 ≤ n)
    {a c : Fin (n + 1) → R}
    (ha0 : a ⟨0, Nat.zero_lt_succ n⟩ = 1) (ha : IsHurwitz a)
    (he_pos : ∀ j : Fin (n + 1), (0 : R) < eCoeff a c j)
    {k₀ kmin : R}
    (hk0_ub : ∀ j : Fin (n + 1), -zCoeff a j / eCoeff a c j ≤ k₀)
    (hkmin : IsKMin a c kmin) :
    kmin ≤ k₀ ∧
    (k₀ = kmin ↔ k₀ = -(1 : R) / c ⟨0, Nat.zero_lt_succ n⟩ ∨
                  k₀ = -(a ⟨n, Nat.lt_succ_self n⟩) / c ⟨n, Nat.lt_succ_self n⟩) := by
  have han_pos : (0 : R) < a ⟨n, Nat.lt_succ_self n⟩ := hurwitz_const_pos ha
  have hc0_pos : (0 : R) < c ⟨0, Nat.zero_lt_succ n⟩ := by
    have h := he_pos ⟨0, Nat.zero_lt_succ n⟩
    rw [eCoeff_zero, ha0, r_one_mul] at h; exact h
  have hcn_pos : (0 : R) < c ⟨n, Nat.lt_succ_self n⟩ := by
    have h := he_pos ⟨n, Nat.lt_succ_self n⟩
    rw [eCoeff_last] at h
    rcases RF.lt_trichotomy 0 (c ⟨n, Nat.lt_succ_self n⟩) with hp | h0 | hneg
    · exact hp
    · rw [← h0, r_mul_zero] at h; exact False.elim (r_lt_irrefl 0 h)
    · exfalso
      have h1 := r_mul_pos han_pos (r_neg_pos hneg)
      rw [r_mul_neg] at h1
      have h2 := r_neg_neg_lt h1; rw [r_neg_neg] at h2
      exact r_lt_asymm h h2
  have hfirst_ratio : -zCoeff a ⟨0, Nat.zero_lt_succ n⟩ / eCoeff a c ⟨0, Nat.zero_lt_succ n⟩ =
      -(1 : R) / c ⟨0, Nat.zero_lt_succ n⟩ := by
    rw [zCoeff_zero, eCoeff_zero, ha0, r_mul_one, r_one_mul]
  have hlast_ratio : -zCoeff a ⟨n, Nat.lt_succ_self n⟩ / eCoeff a c ⟨n, Nat.lt_succ_self n⟩ =
      -(a ⟨n, Nat.lt_succ_self n⟩) / c ⟨n, Nat.lt_succ_self n⟩ := by
    rw [zCoeff_last, eCoeff_last]
    have hne : a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩ ≠ 0 :=
      r_ne_of_gt (r_mul_pos han_pos hcn_pos)
    have hmul : (-(a ⟨n, Nat.lt_succ_self n⟩ * a ⟨n, Nat.lt_succ_self n⟩) /
        (a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩)) *
        (a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩) =
        (-(a ⟨n, Nat.lt_succ_self n⟩) / c ⟨n, Nat.lt_succ_self n⟩) *
        (a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩) := by
      rw [r_div_mul_cancel hne, r_mul_comm (a ⟨n, Nat.lt_succ_self n⟩) (c ⟨n, Nat.lt_succ_self n⟩),
          ← r_mul_assoc, r_div_mul_cancel (r_ne_of_gt hcn_pos), r_neg_mul]
    have h2 := congrArg (fun x => x / (a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩)) hmul
    rw [r_mul_div_cancel hne, r_mul_div_cancel hne] at h2; exact h2
  have hfirst_le : -(1 : R) / c ⟨0, Nat.zero_lt_succ n⟩ ≤ k₀ := by
    rw [← hfirst_ratio]; exact hk0_ub ⟨0, Nat.zero_lt_succ n⟩
  have hlast_le : -(a ⟨n, Nat.lt_succ_self n⟩) / c ⟨n, Nat.lt_succ_self n⟩ ≤ k₀ := by
    rw [← hlast_ratio]; exact hk0_ub ⟨n, Nat.lt_succ_self n⟩
  have hk0_nn : ∀ j : Fin (n + 1), (0 : R) ≤ zCoeff a j + k₀ * eCoeff a c j := by
    intro j
    have h1 := (r_div_le_iff (he_pos j)).mp (hk0_ub j)
    have h2 := r_add_le_add_left h1 (zCoeff a j)
    rw [r_add_right_neg] at h2; exact h2
  -- Prove Remark 14: ∀ k > k₀, p_0 + k p_1 is Hurwitz
  have hray : ∀ k, k₀ < k → IsHurwitz (fun j => a j + k * c j) := by
    intro k hk
    let k₁ : R := rMax 0 k
    have hhurw1 : IsHurwitz (fun j => a j + k₁ * c j) :=
      ray_hurwitz_nonneg ha (r_le_of_lt hc0_pos) (fun j => r_le_of_lt (he_pos j)) k₁ (rMax_ge_left 0 k)
    have hbc := boundary_crossing a c (rMax_ge_right 0 k)
      (fun t hkt _ => by
        have h1 : -(1 : R) / c ⟨0, Nat.zero_lt_succ n⟩ < t := r_lt_of_le_of_lt hfirst_le (r_lt_of_lt_of_le hk hkt)
        have h2 := (r_div_lt_iff hc0_pos).mp h1
        have h3 := r_add_lt_add_left h2 (1 : R)
        rw [r_add_right_neg, ← ha0] at h3; exact h3)
      hhurw1
      (fun t hkt _ ω heval0 => by
        have hre0 : (cMul (cConj (cEval a (cImag ω))) (cEval (fun j => a j + t * c j) (cImag ω))).re = 0 := by
          rw [heval0, cMul_zero]; rfl
        rw [master_imag_identity] at hre0
        have htk0 : k₀ < t := r_lt_of_lt_of_le hk hkt
        have hterm_nn : ∀ j : Fin (n + 1),
            (0 : R) ≤ (zCoeff a j + t * eCoeff a c j) * rPow (ω * ω) (n - j.val) := fun j =>
          r_mul_nonneg (r_le_trans (hk0_nn j) (r_add_le_add_left (r_mul_le_mul_of_nonneg_right (r_le_of_lt htk0) (r_le_of_lt (he_pos j))) _))
            (rPow_nonneg (r_sq_nonneg ω) _)
        have hge := rSum_ge_single hterm_nn ⟨n, Nat.lt_succ_self n⟩
        have hpos_last : (0 : R) < (zCoeff a ⟨n, Nat.lt_succ_self n⟩ + t * eCoeff a c ⟨n, Nat.lt_succ_self n⟩) * rPow (ω * ω) (n - n) := by
          rw [Nat.sub_self]; simp only [rPow, r_mul_one]
          exact r_lt_of_le_of_lt (hk0_nn ⟨n, Nat.lt_succ_self n⟩)
            (r_add_lt_add_left (r_mul_lt_mul_of_pos_right htk0 (he_pos ⟨n, Nat.lt_succ_self n⟩)) _)
        exact r_ne_of_gt (r_lt_of_lt_of_le hpos_last hge) hre0)
    exact hbc k (r_le_refl k) (rMax_ge_right 0 k)
  have hkmin_le : kmin ≤ k₀ := hkmin.2 k₀ hray
  refine ⟨hkmin_le, ?_⟩
  constructor
  · -- (→) If k₀ = kmin, then k₀ = -1/c₀ or k₀ = -a_n/c_n
    intro heq
    rcases hfirst_le with hlt0 | heq0
    · rcases hlast_le with hltn | heqn
      · exfalso
        -- Neither extreme index is active: both lead(k₀) > 0 AND const(k₀) > 0!
        have hlead0 : (0 : R) < a ⟨0, Nat.zero_lt_succ n⟩ + k₀ * c ⟨0, Nat.zero_lt_succ n⟩ := by
          have h1 := (r_div_lt_iff hc0_pos).mp hlt0
          have h2 := r_add_lt_add_left h1 (1 : R)
          rw [r_add_right_neg, ← ha0] at h2; exact h2
        have hconst0 : (0 : R) < a ⟨n, Nat.lt_succ_self n⟩ + k₀ * c ⟨n, Nat.lt_succ_self n⟩ := by
          have h1 := (r_div_lt_iff hcn_pos).mp hltn
          have h2 := r_add_lt_add_left h1 (a ⟨n, Nat.lt_succ_self n⟩)
          rw [r_add_right_neg] at h2; exact h2
        let k₁ : R := k₀ + 1
        have hk01 : k₀ ≤ k₁ := by
          have h := r_add_le_add_left (r_le_of_lt r_zero_lt_one) k₀; rw [r_add_zero] at h; exact h
        have hhurw1 : IsHurwitz (fun j => a j + k₁ * c j) :=
          hray k₁ (by have h := r_add_lt_add_left r_zero_lt_one k₀; rw [r_add_zero] at h; exact h)
        have hat : IsHurwitz (fun j => a j + k₀ * c j) := by
          have hbc := boundary_crossing a c hk01
            (fun t hkt _ => r_lt_of_lt_of_le hlead0
              (r_add_le_add_left (r_mul_le_mul_of_nonneg_right hkt (r_le_of_lt hc0_pos)) _))
            hhurw1
            (fun t hkt _ ω heval0 => by
              have hre0 : (cMul (cConj (cEval a (cImag ω))) (cEval (fun j => a j + t * c j) (cImag ω))).re = 0 := by
                rw [heval0, cMul_zero]; rfl
              rw [master_imag_identity] at hre0
              have hterm_nn : ∀ j : Fin (n + 1),
                  (0 : R) ≤ (zCoeff a j + t * eCoeff a c j) * rPow (ω * ω) (n - j.val) := fun j =>
                r_mul_nonneg (r_le_trans (hk0_nn j) (r_add_le_add_left (r_mul_le_mul_of_nonneg_right hkt (r_le_of_lt (he_pos j))) _))
                  (rPow_nonneg (r_sq_nonneg ω) _)
              have hge := rSum_ge_single hterm_nn ⟨n, Nat.lt_succ_self n⟩
              have hpos_last : (0 : R) < (zCoeff a ⟨n, Nat.lt_succ_self n⟩ + t * eCoeff a c ⟨n, Nat.lt_succ_self n⟩) * rPow (ω * ω) (n - n) := by
                rw [Nat.sub_self]; simp only [rPow, r_mul_one]
                rw [zCoeff_last, eCoeff_last]
                have hfac : a ⟨n, Nat.lt_succ_self n⟩ * a ⟨n, Nat.lt_succ_self n⟩ +
                    t * (a ⟨n, Nat.lt_succ_self n⟩ * c ⟨n, Nat.lt_succ_self n⟩) =
                    a ⟨n, Nat.lt_succ_self n⟩ * (a ⟨n, Nat.lt_succ_self n⟩ + t * c ⟨n, Nat.lt_succ_self n⟩) := by
                  rw [r_left_distrib, ← r_mul_assoc, r_mul_comm t (a ⟨n, Nat.lt_succ_self n⟩), r_mul_assoc]
                rw [hfac]
                exact r_mul_pos han_pos (r_lt_of_lt_of_le hconst0
                  (r_add_le_add_left (r_mul_le_mul_of_nonneg_right hkt (r_le_of_lt hcn_pos)) _))
              exact r_ne_of_gt (r_lt_of_lt_of_le hpos_last hge) hre0)
          exact hbc k₀ (r_le_refl k₀) hk01
        have hlt_kmin := kmin_lt_of_hurwitz_at hkmin hray hat
        rw [heq] at hlt_kmin
        exact r_lt_irrefl kmin hlt_kmin
      · exact Or.inr heqn.symm
    · exact Or.inl heq0.symm
  · -- (←) If k₀ = -1/c₀ or k₀ = -a_n/c_n, then p_0 + k₀ p_1 is NOT degree-n Hurwitz!
    intro hdisj
    apply r_le_antisymm _ hkmin_le
    rcases r_lt_or_le kmin k₀ with hlt | hge
    · exfalso
      have hat := hkmin.1 k₀ hlt
      rcases hdisj with heq0 | heqn
      · -- Leading coefficient 1 + k₀ c₀ = 0 contradicts hat.1 : 0 < lead(k₀)!
        have hlead_zero : a ⟨0, Nat.zero_lt_succ n⟩ + k₀ * c ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
          rw [ha0, heq0, r_div_mul_cancel (r_ne_of_gt hc0_pos), r_add_right_neg]
        exact r_ne_of_gt hat.1 hlead_zero
      · -- Constant term a_n + k₀ c_n = 0 gives root t = 0, contradicting hat.2!
        have hc0_val : a ⟨n, Nat.lt_succ_self n⟩ + k₀ * c ⟨n, Nat.lt_succ_self n⟩ = 0 := by
          rw [heqn, r_div_mul_cancel (r_ne_of_gt hcn_pos), r_add_right_neg]
        have h0 : cEval (fun j => a j + k₀ * c j) cZero = cZero := by
          rw [cEval_zero, hc0_val]; rfl
        exact r_lt_irrefl 0 (hat.2 cZero h0)
    · exact hge

end FieldBasics

end OpenProblem7

#print axioms OpenProblem7.theorem10_hurwitz_ray
#print axioms OpenProblem7.open_problem_7_strict_degree
#print axioms OpenProblem7.open_problem_7_general_semipos
#print axioms OpenProblem7.open_problem_7_equal_degree

