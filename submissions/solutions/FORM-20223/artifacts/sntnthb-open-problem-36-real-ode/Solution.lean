/-
  Complete Lean 4 Resolution of Open Problem 36 (FORM-20223):
  n-Cyclic Refined Neutrosophic Real Differential Equations over R_n(I)
  for all n >= 1.

  Source: A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings
  And Number Theory", JNFS Vol. 3, No. 2, pp. 37-42 (2022),
  DOI: 10.54216/jnfs.030204.

  Standalone pure Lean 4 (v4.36.0), Init-only, zero external imports.
-/

namespace CyclicNeutrosophicODE

noncomputable section

-- ============================================================
-- Section 1: Complete Ordered Fields and Real Exponential/Trig Analysis
-- ============================================================

class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  lt : F → F → Prop
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  neg_add_cancel : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  inv_mul_cancel : ∀ a : F, a ≠ zero → mul (inv a) a = one
  inv_zero : inv zero = zero
  le_refl : ∀ a : F, le a a
  le_trans : ∀ a b c : F, le a b → le b c → le a c
  le_antisymm : ∀ a b : F, le a b → le b a → a = b
  le_total : ∀ a b : F, le a b ∨ le b a
  lt_iff : ∀ a b : F, lt a b ↔ le a b ∧ a ≠ b
  add_le_add_left : ∀ a b c : F, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : F, le zero a → le zero b → le zero (mul a b)

instance [OrderedField F] : Zero F := ⟨OrderedField.zero⟩
instance [OrderedField F] : One F := ⟨OrderedField.one⟩
instance [OrderedField F] : Add F := ⟨OrderedField.add⟩
instance [OrderedField F] : Neg F := ⟨OrderedField.neg⟩
instance [OrderedField F] : Sub F := ⟨fun a b => OrderedField.add a (OrderedField.neg b)⟩
instance [OrderedField F] : Mul F := ⟨OrderedField.mul⟩
instance [OrderedField F] : Div F := ⟨fun a b => OrderedField.mul a (OrderedField.inv b)⟩
instance [OrderedField F] : LE F := ⟨OrderedField.le⟩
instance [OrderedField F] : LT F := ⟨OrderedField.lt⟩

namespace OF

variable {F : Type} [OrderedField F]

theorem add_assoc (a b c : F) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm (a b : F) : a + b = b + a := OrderedField.add_comm a b
theorem zero_add (a : F) : 0 + a = a := OrderedField.zero_add a
theorem neg_add_cancel (a : F) : (-a) + a = 0 := OrderedField.neg_add_cancel a
theorem mul_assoc (a b c : F) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm (a b : F) : a * b = b * a := OrderedField.mul_comm a b
theorem one_mul (a : F) : 1 * a = a := OrderedField.one_mul a
theorem left_distrib (a b c : F) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem inv_mul_cancel (a : F) (ha : a ≠ 0) : OrderedField.inv a * a = 1 := OrderedField.inv_mul_cancel a ha
theorem le_refl (a : F) : a ≤ a := OrderedField.le_refl a
theorem le_trans {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := OrderedField.le_trans a b c h1 h2
theorem le_antisymm {a b : F} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := OrderedField.le_antisymm a b h1 h2
theorem le_total (a b : F) : a ≤ b ∨ b ≤ a := OrderedField.le_total a b
theorem lt_iff (a b : F) : a < b ↔ a ≤ b ∧ a ≠ b := OrderedField.lt_iff a b
theorem add_le_add_left {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := OrderedField.add_le_add_left a b c h
theorem mul_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedField.mul_nonneg a b ha hb

def ofNat : Nat → F
  | 0 => 0
  | n + 1 => ofNat n + 1

def abs (x : F) : F :=
  haveI := Classical.propDecidable (0 ≤ x)
  if 0 ≤ x then x else -x

def fmax (x y : F) : F :=
  haveI := Classical.propDecidable (x ≤ y)
  if x ≤ y then y else x

def fmin (x y : F) : F :=
  haveI := Classical.propDecidable (x ≤ y)
  if x ≤ y then x else y

theorem add_zero (a : F) : a + 0 = a := by rw [add_comm]; exact zero_add a
theorem add_neg_cancel (a : F) : a + (-a) = 0 := by rw [add_comm]; exact neg_add_cancel a
theorem sub_eq_add_neg (a b : F) : a - b = a + (-b) := rfl
theorem sub_self (a : F) : a - a = 0 := add_neg_cancel a

theorem add_sub_cancel (a b : F) : (a + b) - b = a := by
  change (a + b) + (-b) = a; rw [add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  change (a + (-b)) + b = a; rw [add_assoc, neg_add_cancel, add_zero]

theorem neg_zero : -(0 : F) = 0 := by
  have h := zero_add (-(0 : F)); rw [add_neg_cancel] at h; exact h.symm

theorem neg_neg (a : F) : -(-a) = a := by
  have h1 : (-(-a)) + (-a) = 0 := neg_add_cancel (-a)
  have h2 : (-(-a)) + (-a) + a = 0 + a := congrArg (· + a) h1
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2; exact h2

theorem neg_add (a b : F) : -(a + b) = (-a) + (-b) := by
  have h : (-(a + b)) + (a + b) = 0 := neg_add_cancel (a + b)
  have h2 : (-(a + b)) + (a + b) + ((-a) + (-b)) = 0 + ((-a) + (-b)) :=
    congrArg (· + ((-a) + (-b))) h
  rw [zero_add] at h2
  have h3 : (a + b) + ((-a) + (-b)) = 0 := by
    rw [add_assoc a b ((-a) + (-b)), add_comm b ((-a) + (-b)),
        add_assoc (-a) (-b) b, neg_add_cancel, add_zero, add_neg_cancel]
  rw [add_assoc, h3, add_zero] at h2; exact h2

theorem neg_sub (a b : F) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl

theorem mul_one (a : F) : a * 1 = a := by rw [mul_comm]; exact one_mul a

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : F) : a * 0 = 0 := by
  have h : a * (0 + 0) = a * 0 + a * 0 := left_distrib a 0 0
  rw [zero_add] at h
  have h2 : a * 0 + -(a * 0) = (a * 0 + a * 0) + -(a * 0) := congrArg (· + -(a * 0)) h
  rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h2; exact h2.symm

theorem zero_mul (a : F) : 0 * a = 0 := by rw [mul_comm]; exact mul_zero a

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← left_distrib, add_neg_cancel, mul_zero]
  have h2 := congrArg (-(a * b) + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2; exact h2

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg]; rfl

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul]; rfl

theorem sub_zero (a : F) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem zero_sub (a : F) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h2 := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h2; exact h2

theorem add_right_cancel {a b c : F} (h : b + a = c + a) : b = c := by
  rw [add_comm b a, add_comm c a] at h; exact add_left_cancel h

theorem sub_eq_zero {a b : F} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (· + b) h
    rw [sub_add_cancel, zero_add] at h2; exact h2
  · intro h; rw [h, sub_self]

theorem mul_inv_cancel (a : F) (ha : a ≠ 0) : a * OrderedField.inv a = 1 := by
  rw [mul_comm]; exact inv_mul_cancel a ha

theorem div_eq_mul_inv (a b : F) : a / b = a * OrderedField.inv b := rfl

theorem div_mul_cancel (a b : F) (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel b hb, mul_one]

theorem mul_div_cancel (a b : F) (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel b hb, mul_one]

theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h2 := congrArg (OrderedField.inv a * ·) h
    rw [← mul_assoc, inv_mul_cancel a ha, one_mul, mul_zero] at h2; exact h2

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h; rcases mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have hl : (-a + -b) + a = -b := by rw [add_comm (-a) (-b), add_assoc, neg_add_cancel, add_zero]
  have hr : (-a + -b) + b = -a := by rw [add_assoc, neg_add_cancel, add_zero]
  rw [hl, hr] at h1; exact h1

theorem sub_nonneg {a b : F} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h2 := add_le_add_right h b
    rw [zero_add, sub_add_cancel] at h2; exact h2
  · intro h
    have h2 := add_le_add_right h (-b)
    rw [add_neg_cancel] at h2; exact h2

theorem sub_pos {a b : F} : 0 < a - b ↔ b < a := by
  rw [lt_iff, lt_iff, sub_nonneg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun heq => h2 (by rw [heq, sub_self])⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun heq => h2 (sub_eq_zero.mp heq.symm).symm⟩

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff] at h2 ⊢
  refine ⟨le_trans h1 h2.1, ?_⟩
  intro heq; subst heq; exact h2.2 (le_antisymm h2.1 h1)

theorem lt_of_lt_of_le {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff] at h1 ⊢
  refine ⟨le_trans h1.1 h2, ?_⟩
  intro heq; subst heq; exact h1.2 (le_antisymm h1.1 h2)

theorem lt_trans {a b c : F} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 ((lt_iff b c).mp h2).1

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b := ((lt_iff a b).mp h).1
theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b := ((lt_iff a b).mp h).2
theorem ne_of_gt {a b : F} (h : b < a) : a ≠ b := (ne_of_lt h).symm

theorem not_le_of_gt {a b : F} (h : b < a) : ¬ (a ≤ b) := by
  intro hle; exact (ne_of_lt h) (le_antisymm (le_of_lt h) hle)

theorem lt_of_not_le {a b : F} (h : ¬ (b ≤ a)) : a < b := by
  rcases le_total a b with hab | hba
  · rw [lt_iff]; exact ⟨hab, fun heq => h (by rw [heq]; exact le_refl b)⟩
  · exact absurd hba h

theorem le_of_not_gt {a b : F} (h : ¬ (b < a)) : a ≤ b := by
  rcases le_total a b with hab | hba
  · exact hab
  · by_cases heq : a = b
    · rw [heq]; exact le_refl b
    · exact absurd ((lt_iff b a).mpr ⟨hba, fun h' => heq h'.symm⟩) h

theorem add_lt_add_left {a b : F} (h : a < b) (c : F) : c + a < c + b := by
  rw [lt_iff] at h ⊢
  exact ⟨add_le_add_left h.1 c, fun heq => h.2 (add_left_cancel heq)⟩

theorem add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_lt_add {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := add_lt_add ha hb; rw [zero_add] at this; exact this

theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add ha hb; rw [zero_add] at this; exact this

theorem mul_self_nonneg (a : F) : 0 ≤ a * a := by
  rcases le_total 0 a with ha | ha
  · exact mul_nonneg ha ha
  · have hna : 0 ≤ -a := by
      have := neg_le_neg ha; rw [neg_zero] at this; exact this
    have := mul_nonneg hna hna; rw [neg_mul_neg] at this; exact this

theorem zero_lt_one : (0 : F) < 1 := by
  rw [lt_iff]
  have h1 : (0 : F) ≤ 1 * 1 := mul_self_nonneg 1
  rw [one_mul] at h1
  exact ⟨h1, OrderedField.zero_ne_one⟩

theorem zero_le_one : (0 : F) ≤ 1 := le_of_lt zero_lt_one

theorem two_pos : (0 : F) < 1 + 1 := add_pos zero_lt_one zero_lt_one

theorem two_ne_zero : (1 : F) + 1 ≠ 0 := (ne_of_lt two_pos).symm

theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [lt_iff]
  exact ⟨mul_nonneg (le_of_lt ha) (le_of_lt hb),
         (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)).symm⟩

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg hc (sub_nonneg.mpr h)
  rw [mul_sub] at h1; exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : F} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < c * (b - a) := mul_pos hc (sub_pos.mpr h)
  rw [mul_sub] at h1; exact sub_pos.mp h1

theorem mul_lt_mul_of_pos_right {a b c : F} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : F} (ha : 0 < a) : 0 < OrderedField.inv a := by
  rcases le_total 0 (OrderedField.inv a) with h | h
  · rw [lt_iff]; refine ⟨h, ?_⟩
    intro heq
    have h1 := inv_mul_cancel a (ne_of_gt ha)
    rw [← heq, zero_mul] at h1
    exact OrderedField.zero_ne_one h1
  · exfalso
    have hna : 0 ≤ -OrderedField.inv a := by
      have := neg_le_neg h; rw [neg_zero] at this; exact this
    have h1 := mul_nonneg hna (le_of_lt ha)
    rw [neg_mul, inv_mul_cancel a (ne_of_gt ha)] at h1
    have h2 := neg_le_neg h1; rw [neg_neg, neg_zero] at h2
    exact not_le_of_gt zero_lt_one h2

theorem div_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  mul_nonneg ha (le_of_lt (inv_pos hb))

theorem half_pos {a : F} (ha : 0 < a) : 0 < a / (1 + 1) := div_pos ha two_pos

theorem half_add_half (a : F) : a / (1 + 1) + a / (1 + 1) = a := by
  rw [div_eq_mul_inv, ← left_distrib]
  have h : OrderedField.inv ((1 : F) + 1) + OrderedField.inv ((1 : F) + 1) =
           OrderedField.inv ((1 : F) + 1) * ((1 : F) + 1) := by
    rw [left_distrib (OrderedField.inv ((1 : F) + 1)) 1 1, mul_one]
  rw [h, inv_mul_cancel ((1 : F) + 1) two_ne_zero, mul_one]

theorem half_lt_self {a : F} (ha : 0 < a) : a / (1 + 1) < a := by
  have h := add_lt_add_left (half_pos ha) (a / (1 + 1))
  rw [add_zero, half_add_half] at h; exact h

theorem abs_nonneg (x : F) : 0 ≤ abs x := by
  unfold abs; split
  · assumption
  · rename_i h
    have hlt := lt_of_not_le h
    have := neg_le_neg (le_of_lt hlt); rw [neg_zero] at this; exact this

theorem abs_of_nonneg {x : F} (h : 0 ≤ x) : abs x = x := by
  unfold abs; split
  · rfl
  · rename_i h'; exact absurd h h'

theorem abs_of_neg {x : F} (h : x < 0) : abs x = -x := by
  unfold abs; split
  · rename_i h'; exact absurd h' (not_le_of_gt h)
  · rfl

theorem abs_zero : abs (0 : F) = 0 := abs_of_nonneg (le_refl 0)
theorem abs_one : abs (1 : F) = 1 := abs_of_nonneg zero_le_one

theorem abs_neg (x : F) : abs (-x) = abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    by_cases hx : x = 0
    · rw [hx, neg_zero, abs_zero]
    · have hlt : -x < 0 := by
        rw [lt_iff]; refine ⟨?_, fun heq => hx (by have := congrArg (- ·) heq; rw [neg_neg, neg_zero] at this; exact this)⟩
        have := neg_le_neg h; rw [neg_zero] at this; exact this
      rw [abs_of_neg hlt, neg_neg]
  · have hnx : 0 ≤ -x := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    rw [abs_of_nonneg hnx]
    by_cases hx : x = 0
    · rw [hx, neg_zero, abs_zero]
    · rw [abs_of_neg ((lt_iff x 0).mpr ⟨h, hx⟩)]

theorem le_abs_self (x : F) : x ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact le_refl x
  · exact le_trans h (abs_nonneg x)

theorem neg_le_abs_self (x : F) : -x ≤ abs x := by
  rw [← abs_neg x]; exact le_abs_self (-x)

theorem abs_le_iff {x y : F} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self x) h)
    rw [neg_neg] at this; exact this
  · rintro ⟨h1, h2⟩
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact h2
    · by_cases h0 : x = 0
      · rw [h0, abs_zero]; rw [h0] at h2; exact h2
      · rw [abs_of_neg ((lt_iff x 0).mpr ⟨hx, h0⟩)]
        have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem abs_add (x y : F) : abs (x + y) ≤ abs x + abs y := by
  rw [abs_le_iff]; constructor
  · rw [neg_add]
    have h1 := neg_le_neg (neg_le_abs_self x); rw [neg_neg] at h1
    have h2 := neg_le_neg (neg_le_abs_self y); rw [neg_neg] at h2
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self x) (le_abs_self y)

theorem abs_sub_comm (x y : F) : abs (x - y) = abs (y - x) := by
  rw [← neg_sub x y, abs_neg]

theorem abs_mul (x y : F) : abs (x * y) = abs x * abs y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · by_cases hy0 : y = 0
    · rw [hy0, mul_zero, abs_zero, mul_zero]
    · have hny : 0 ≤ -y := by have := neg_le_neg hy; rw [neg_zero] at this; exact this
      rw [abs_of_nonneg hx, abs_of_neg ((lt_iff y 0).mpr ⟨hy, hy0⟩)]
      have hprod : 0 ≤ -(x * y) := by rw [← mul_neg]; exact mul_nonneg hx hny
      rw [← abs_neg (x * y), abs_of_nonneg hprod, ← mul_neg]
  · by_cases hx0 : x = 0
    · rw [hx0, zero_mul, abs_zero, zero_mul]
    · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rw [neg_zero] at this; exact this
      rw [abs_of_neg ((lt_iff x 0).mpr ⟨hx, hx0⟩), abs_of_nonneg hy]
      have hprod : 0 ≤ -(x * y) := by rw [← neg_mul]; exact mul_nonneg hnx hy
      rw [← abs_neg (x * y), abs_of_nonneg hprod, ← neg_mul]
  · by_cases hx0 : x = 0
    · rw [hx0, zero_mul, abs_zero, zero_mul]
    · by_cases hy0 : y = 0
      · rw [hy0, mul_zero, abs_zero, mul_zero]
      · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rw [neg_zero] at this; exact this
        have hny : 0 ≤ -y := by have := neg_le_neg hy; rw [neg_zero] at this; exact this
        rw [abs_of_neg ((lt_iff x 0).mpr ⟨hx, hx0⟩), abs_of_neg ((lt_iff y 0).mpr ⟨hy, hy0⟩)]
        have hprod : 0 ≤ x * y := by rw [← neg_mul_neg]; exact mul_nonneg hnx hny
        rw [abs_of_nonneg hprod, neg_mul_neg]

theorem abs_eq_zero {x : F} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := abs_le_iff.mp (by rw [h]; exact le_refl 0)
    rw [neg_zero] at h1; exact le_antisymm h1.2 h1.1
  · intro h; rw [h, abs_zero]

theorem abs_pos {x : F} (hx : x ≠ 0) : 0 < abs x := by
  rw [lt_iff]; exact ⟨abs_nonneg x, fun h => hx (abs_eq_zero.mp h.symm)⟩

theorem le_fmax_left (x y : F) : x ≤ fmax x y := by
  unfold fmax; split
  · assumption
  · exact le_refl x

theorem le_fmax_right (x y : F) : y ≤ fmax x y := by
  unfold fmax; split
  · exact le_refl y
  · rename_i h; exact le_of_lt (lt_of_not_le h)

theorem fmax_le {x y z : F} (hx : x ≤ z) (hy : y ≤ z) : fmax x y ≤ z := by
  unfold fmax; split
  · exact hy
  · exact hx

theorem fmin_le_left (x y : F) : fmin x y ≤ x := by
  unfold fmin; split
  · exact le_refl x
  · rename_i h; exact le_of_lt (lt_of_not_le h)

theorem fmin_le_right (x y : F) : fmin x y ≤ y := by
  unfold fmin; split
  · assumption
  · exact le_refl y

theorem lt_fmin {x y z : F} (hx : z < x) (hy : z < y) : z < fmin x y := by
  unfold fmin; split
  · exact hx
  · exact hy

theorem fmin_pos {x y : F} (hx : 0 < x) (hy : 0 < y) : 0 < fmin x y := lt_fmin hx hy

theorem ofNat_zero : (ofNat 0 : F) = 0 := rfl
theorem ofNat_succ (n : Nat) : (ofNat (n + 1) : F) = ofNat n + 1 := rfl

theorem ofNat_nonneg (n : Nat) : (0 : F) ≤ ofNat n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih => exact add_nonneg ih zero_le_one

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : F) < ofNat n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    rw [ofNat_succ]
    have h1 := add_le_add_right (ofNat_nonneg k) (1 : F)
    rw [zero_add] at h1
    exact lt_of_lt_of_le zero_lt_one h1

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : F) = ofNat m + ofNat n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNat_zero, add_zero]
  | succ k ih => rw [Nat.add_succ, ofNat_succ, ofNat_succ, ih, add_assoc]

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : (ofNat n : F) ≠ 0 := ne_of_gt (ofNat_pos hn)

-- Generic finite sum over Fin n
def finSum {G : Type} [Zero G] [Add G] : {n : Nat} → (Fin n → G) → G
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold finSum; rw [ih, add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => unfold finSum; rw [add_zero]
  | succ k ih =>
    unfold finSum; rw [ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (finSum (fun i : Fin k => g i.castSucc)), add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → F) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => unfold finSum; exact neg_zero.symm
  | succ k ih => unfold finSum; rw [ih, neg_add]

theorem finSum_mul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => unfold finSum; exact (mul_zero c).symm
  | succ k ih => unfold finSum; rw [ih, left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => unfold finSum; exact (zero_mul c).symm
  | succ k ih => unfold finSum; rw [ih, right_distrib]

theorem finSum_le {n : Nat} {f g : Fin n → F} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    unfold finSum
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_nonneg {n : Nat} {f : Fin n → F} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  rw [← finSum_zero (F := F) n]; exact finSum_le h

theorem finSum_const (n : Nat) (c : F) :
    finSum (fun _ : Fin n => c) = ofNat n * c := by
  induction n with
  | zero => unfold finSum; rw [ofNat_zero, zero_mul]
  | succ k ih => unfold finSum; rw [ih, ofNat_succ, right_distrib, one_mul]

theorem abs_finSum {n : Nat} (f : Fin n → F) :
    abs (finSum f) ≤ finSum (fun i => abs (f i)) := by
  induction n with
  | zero => unfold finSum; rw [abs_zero]; exact le_refl 0
  | succ k ih =>
    unfold finSum
    exact le_trans (abs_add _ _) (add_le_add (ih (fun i => f i.castSucc)) (le_refl _))

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih => unfold finSum; rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_single {n : Nat} (j : Fin n) (v : F) :
    finSum (fun i : Fin n => if i = j then v else 0) = v := by
  induction n with
  | zero => exact j.elim0
  | succ k ih =>
    unfold finSum
    dsimp only
    by_cases hj : j = Fin.last k
    · subst hj
      have h0 : finSum (fun i : Fin k => if i.castSucc = Fin.last k then v else (0 : F)) = 0 := by
        calc finSum (fun i : Fin k => if i.castSucc = Fin.last k then v else (0 : F))
            = finSum (fun _ : Fin k => (0 : F)) := by
              apply finSum_congr; intro i
              have hne : i.castSucc ≠ Fin.last k := by
                intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt i.isLt this
              split
              · exact absurd ‹_› hne
              · rfl
          _ = 0 := finSum_zero k
      rw [h0, zero_add]
      split
      · rfl
      · exact absurd rfl ‹_›
    · have hlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
        (fun h => hj (Fin.ext h))
      let j' : Fin k := ⟨j.val, hlt⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      have h1 : finSum (fun i : Fin k => if i.castSucc = j then v else (0 : F)) = v := by
        have hcongr : ∀ i : Fin k, (if i.castSucc = j then v else (0 : F)) =
            (if i = j' then v else 0) := by
          intro i
          by_cases hi : i = j'
          · subst hi
            split
            · split
              · rfl
              · exact absurd rfl ‹_›
            · exact absurd hcast ‹_›
          · split
            · rename_i h
              have hv : i.castSucc.val = j.val := congrArg Fin.val h
              exact absurd (show i = j' from Fin.ext hv) hi
            · rfl
        rw [finSum_congr hcongr]; exact ih j'
      rw [h1]
      split
      · rename_i h; exact absurd h.symm hj
      · exact add_zero v

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → F) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : F) = finSum (fun _ : Fin n => (0 : F))
    exact (finSum_zero n).symm
  | succ k ih =>
    change finSum (fun i : Fin k => finSum (fun j => f i.castSucc j)) +
           finSum (fun j => f (Fin.last k) j) =
           finSum (fun j => finSum (fun i : Fin k => f i.castSucc j) + f (Fin.last k) j)
    rw [ih, ← finSum_add]

end OF

-- ============================================================
-- Section 1.2: Complete Ordered Fields & Scalar Differential Calculus
-- ============================================================

class CompleteOrderedField (F : Type) extends OrderedField F where
  exists_lub : ∀ (S : F → Prop), (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) →
    ∃ s, (∀ x, S x → x ≤ s) ∧ (∀ b, (∀ x, S x → x ≤ b) → s ≤ b)

namespace OF

def HasScalarDerivAt {F : Type} [OrderedField F] (f : F → F) (L t₀ : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ h : F, abs h < δ → abs (f (t₀ + h) - f t₀ - L * h) ≤ ε * abs h

section ScalarCalc

variable {F : Type} [OrderedField F]

theorem hasScalarDerivAt_unique {f : F → F} {L₁ L₂ t₀ : F}
    (h1 : HasScalarDerivAt f L₁ t₀) (h2 : HasScalarDerivAt f L₂ t₀) : L₁ = L₂ := by
  apply Classical.byContradiction; intro hne
  have hd : 0 < abs (L₁ - L₂) := abs_pos (fun h => hne (sub_eq_zero.mp h))
  let ε := abs (L₁ - L₂) / (1 + 1 + 1 + 1)
  have h4 : (0 : F) < 1 + 1 + 1 + 1 := add_pos (add_pos two_pos zero_lt_one) zero_lt_one
  have hε : 0 < ε := div_pos hd h4
  obtain ⟨δ₁, hδ₁, H1⟩ := h1 ε hε
  obtain ⟨δ₂, hδ₂, H2⟩ := h2 ε hε
  let δ := fmin δ₁ δ₂
  have hδ : 0 < δ := fmin_pos hδ₁ hδ₂
  let h := δ / (1 + 1)
  have hh_pos : 0 < h := half_pos hδ
  have hh_abs : abs h = h := abs_of_nonneg (le_of_lt hh_pos)
  have hh_lt : abs h < δ := by rw [hh_abs]; exact half_lt_self hδ
  have hb1 := H1 h (lt_of_lt_of_le hh_lt (fmin_le_left δ₁ δ₂))
  have hb2 := H2 h (lt_of_lt_of_le hh_lt (fmin_le_right δ₁ δ₂))
  have hdiff : (L₂ - L₁) * h =
      (f (t₀ + h) - f t₀ - L₁ * h) - (f (t₀ + h) - f t₀ - L₂ * h) := by
    have haux : ∀ x a b : F, b - a = (x - a) - (x - b) := by
      intro x a b
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      rw [add_assoc x (-a), add_comm (-a) (-x + b),
          add_assoc (-x) b (-a), ← add_assoc x (-x) (b + -a),
          add_neg_cancel, zero_add]
    rw [sub_mul]; exact haux (f (t₀ + h) - f t₀) (L₁ * h) (L₂ * h)
  have habs_diff : abs (L₁ - L₂) * abs h ≤ (ε + ε) * abs h := by
    have h3 : abs ((L₂ - L₁) * h) ≤ abs (f (t₀ + h) - f t₀ - L₁ * h) +
        abs (f (t₀ + h) - f t₀ - L₂ * h) := by
      rw [hdiff, sub_eq_add_neg]
      have := abs_add (f (t₀ + h) - f t₀ - L₁ * h) (-(f (t₀ + h) - f t₀ - L₂ * h))
      rw [abs_neg] at this; exact this
    rw [abs_mul, abs_sub_comm L₂ L₁] at h3
    have h4' := add_le_add hb1 hb2
    rw [← right_distrib] at h4'
    exact le_trans h3 h4'
  have hlt_eps : ε + ε < abs (L₁ - L₂) := by
    have hsum : ε + ε + (ε + ε) = abs (L₁ - L₂) := by
      change abs (L₁ - L₂) * OrderedField.inv (1 + 1 + 1 + 1) +
             abs (L₁ - L₂) * OrderedField.inv (1 + 1 + 1 + 1) +
             (abs (L₁ - L₂) * OrderedField.inv (1 + 1 + 1 + 1) +
              abs (L₁ - L₂) * OrderedField.inv (1 + 1 + 1 + 1)) = abs (L₁ - L₂)
      have hlin : ∀ a b : F, a * b + a * b + (a * b + a * b) = a * (b * (1 + 1 + 1 + 1)) := by
        intro a b
        rw [left_distrib b (1 + 1 + 1) 1, left_distrib b (1 + 1) 1,
            left_distrib b 1 1, mul_one, left_distrib, left_distrib, left_distrib,
            add_assoc (a * b + a * b)]
      rw [hlin, inv_mul_cancel (1 + 1 + 1 + 1) (ne_of_gt h4), mul_one]
    have h2ε : 0 < ε + ε := add_pos hε hε
    have := add_lt_add_left h2ε (ε + ε)
    rw [add_zero, hsum] at this; exact this
  have hcontra := mul_lt_mul_of_pos_right hlt_eps (show 0 < abs h by rw [hh_abs]; exact hh_pos)
  exact not_le_of_gt hcontra habs_diff

theorem hasScalarDerivAt_const (c t₀ : F) : HasScalarDerivAt (fun _ => c) 0 t₀ := by
  intro ε hε; refine ⟨1, zero_lt_one, fun h _ => ?_⟩
  rw [sub_self, zero_mul, sub_zero, abs_zero]
  exact mul_nonneg (le_of_lt hε) (abs_nonneg h)

theorem hasScalarDerivAt_id (t₀ : F) : HasScalarDerivAt (fun t => t) 1 t₀ := by
  intro ε hε; refine ⟨1, zero_lt_one, fun h _ => ?_⟩
  rw [one_mul, add_comm t₀ h, add_sub_cancel, sub_self, abs_zero]
  exact mul_nonneg (le_of_lt hε) (abs_nonneg h)

theorem hasScalarDerivAt_add {f g : F → F} {Lf Lg t₀ : F}
    (hf : HasScalarDerivAt f Lf t₀) (hg : HasScalarDerivAt g Lg t₀) :
    HasScalarDerivAt (fun t => f t + g t) (Lf + Lg) t₀ := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, H1⟩ := hf (ε / (1 + 1)) (half_pos hε)
  obtain ⟨δ₂, hδ₂, H2⟩ := hg (ε / (1 + 1)) (half_pos hε)
  refine ⟨fmin δ₁ δ₂, fmin_pos hδ₁ hδ₂, fun h hh => ?_⟩
  have hb1 := H1 h (lt_of_lt_of_le hh (fmin_le_left δ₁ δ₂))
  have hb2 := H2 h (lt_of_lt_of_le hh (fmin_le_right δ₁ δ₂))
  have heq : (f (t₀ + h) + g (t₀ + h)) - (f t₀ + g t₀) - (Lf + Lg) * h =
      (f (t₀ + h) - f t₀ - Lf * h) + (g (t₀ + h) - g t₀ - Lg * h) := by
    have h4 : ∀ a b c d e k : F,
        (a + b) - (c + d) - (e + k) = (a - c - e) + (b - d - k) := by
      intro a b c d e k
      have hswap : ∀ p q r s : F, (p + q) + (r + s) = (p + r) + (q + s) := by
        intro p q r s
        rw [add_assoc p q (r + s), ← add_assoc q r s, add_comm q r,
            add_assoc r q s, ← add_assoc p r (q + s)]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, hswap a b (-c) (-d),
          hswap (a + -c) (b + -d) (-e) (-k)]
    rw [right_distrib]; exact h4 _ _ _ _ _ _
  rw [heq]
  have hsum := le_trans (abs_add _ _) (add_le_add hb1 hb2)
  rw [← right_distrib, half_add_half] at hsum; exact hsum

theorem hasScalarDerivAt_neg {f : F → F} {L t₀ : F}
    (hf : HasScalarDerivAt f L t₀) : HasScalarDerivAt (fun t => -f t) (-L) t₀ := by
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hf ε hε
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have heq : (-f (t₀ + h)) - (-f t₀) - (-L) * h = -(f (t₀ + h) - f t₀ - L * h) := by
    rw [neg_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        neg_add, neg_add, neg_neg, neg_neg]
  rw [heq, abs_neg]; exact H h hh

theorem hasScalarDerivAt_sub {f g : F → F} {Lf Lg t₀ : F}
    (hf : HasScalarDerivAt f Lf t₀) (hg : HasScalarDerivAt g Lg t₀) :
    HasScalarDerivAt (fun t => f t - g t) (Lf - Lg) t₀ :=
  hasScalarDerivAt_add hf (hasScalarDerivAt_neg hg)

theorem hasScalarDerivAt_scale {f : F → F} {L t₀ : F} (c : F)
    (hf : HasScalarDerivAt f L t₀) : HasScalarDerivAt (fun t => c * f t) (c * L) t₀ := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    refine ⟨1, zero_lt_one, fun h _ => ?_⟩
    dsimp only
    rw [zero_mul, zero_mul, zero_mul, zero_mul, sub_self, sub_zero, abs_zero]
    exact mul_nonneg (le_of_lt hε) (abs_nonneg h)
  · have hac : 0 < abs c := abs_pos hc
    obtain ⟨δ, hδ, H⟩ := hf (ε / abs c) (div_pos hε hac)
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have heq : c * f (t₀ + h) - c * f t₀ - (c * L) * h =
        c * (f (t₀ + h) - f t₀ - L * h) := by
      rw [mul_sub, mul_sub, mul_assoc]
    rw [heq, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left (H h hh) (abs_nonneg c)
    rw [← mul_assoc, mul_comm (abs c) (ε / abs c), div_mul_cancel ε (abs c) (ne_of_gt hac)] at h1
    exact h1

theorem hasScalarDerivAt_mul {f g : F → F} {Lf Lg t₀ : F}
    (hf : HasScalarDerivAt f Lf t₀) (hg : HasScalarDerivAt g Lg t₀) :
    HasScalarDerivAt (fun t => f t * g t) (Lf * g t₀ + f t₀ * Lg) t₀ := by
  intro ε hε
  let Mf := abs (f t₀) + 1
  let Mg := abs (g t₀) + 1
  let Mlg := abs Lg + 1
  have hMf : 0 < Mf := lt_of_lt_of_le zero_lt_one (by have := add_le_add_right (abs_nonneg (f t₀)) (1 : F); rw [zero_add] at this; exact this)
  have hMg : 0 < Mg := lt_of_lt_of_le zero_lt_one (by have := add_le_add_right (abs_nonneg (g t₀)) (1 : F); rw [zero_add] at this; exact this)
  have hMlg : 0 < Mlg := lt_of_lt_of_le zero_lt_one (by have := add_le_add_right (abs_nonneg Lg) (1 : F); rw [zero_add] at this; exact this)
  have h3 : (0 : F) < 1 + 1 + 1 := add_pos two_pos zero_lt_one
  let ε₃ := ε / (1 + 1 + 1)
  have hε₃ : 0 < ε₃ := div_pos hε h3
  obtain ⟨δ₁, hδ₁, H1⟩ := hf (ε₃ / Mg) (div_pos hε₃ hMg)
  obtain ⟨δ₂, hδ₂, H2⟩ := hg (ε₃ / Mf) (div_pos hε₃ hMf)
  obtain ⟨δ₃, hδ₃, H3⟩ := hg (1 : F) zero_lt_one
  let Mlf := abs Lf + 1
  have hMlf : 0 < Mlf := lt_of_lt_of_le zero_lt_one (by have := add_le_add_right (abs_nonneg Lf) (1 : F); rw [zero_add] at this; exact this)
  let δ₄ := ε₃ / (Mlf * Mlg)
  have hδ₄ : 0 < δ₄ := div_pos hε₃ (mul_pos hMlf hMlg)
  obtain ⟨δ₅, hδ₅, H5⟩ := hf (1 : F) zero_lt_one
  let δ := fmin (fmin (fmin δ₁ δ₂) (fmin δ₃ δ₄)) δ₅
  have hδ : 0 < δ := fmin_pos (fmin_pos (fmin_pos hδ₁ hδ₂) (fmin_pos hδ₃ hδ₄)) hδ₅
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have hlt1 : abs h < δ₁ := lt_of_lt_of_le hh (le_trans (fmin_le_left _ _) (le_trans (fmin_le_left _ _) (fmin_le_left _ _)))
  have hlt2 : abs h < δ₂ := lt_of_lt_of_le hh (le_trans (fmin_le_left _ _) (le_trans (fmin_le_left _ _) (fmin_le_right _ _)))
  have hlt3 : abs h < δ₃ := lt_of_lt_of_le hh (le_trans (fmin_le_left _ _) (le_trans (fmin_le_right _ _) (fmin_le_left _ _)))
  have hlt4 : abs h < δ₄ := lt_of_lt_of_le hh (le_trans (fmin_le_left _ _) (le_trans (fmin_le_right _ _) (fmin_le_right _ _)))
  have hlt5 : abs h < δ₅ := lt_of_lt_of_le hh (fmin_le_right _ _)
  let df := f (t₀ + h) - f t₀
  let dg := g (t₀ + h) - g t₀
  have hid : f (t₀ + h) * g (t₀ + h) - f t₀ * g t₀ - (Lf * g t₀ + f t₀ * Lg) * h =
      (df - Lf * h) * g t₀ + f t₀ * (dg - Lg * h) + df * dg := by
    have hpoly : ∀ a b da db la lb : F,
        (a + da) * (b + db) - a * b - (la * b + a * lb) =
        (da - la) * b + a * (db - lb) + da * db := by
      intro a b da db la lb
      have hswap : ∀ p q r s : F, (p + q) + (r + s) = (p + r) + (q + s) := by
        intro p q r s
        rw [add_assoc p q (r + s), ← add_assoc q r s, add_comm q r,
            add_assoc r q s, ← add_assoc p r (q + s)]
      rw [left_distrib, right_distrib, right_distrib, sub_mul, mul_sub]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
      have h1 : (a * b + da * b) + (a * db + da * db) + -(a * b) =
                (da * b + a * db) + da * db := by
        rw [add_comm (a * b) (da * b), add_assoc (da * b) (a * b),
            add_comm (a * b) (a * db + da * db), add_assoc (da * b),
            add_assoc (a * db + da * db), add_neg_cancel, add_zero, ← add_assoc]
      rw [h1, add_comm (da * b + a * db) (da * db), add_assoc (da * db),
          hswap (da * b) (a * db) (-(la * b)) (-(a * lb)), add_comm (da * db)]
    have hfa : f (t₀ + h) = f t₀ + df := by rw [add_comm (f t₀) df, sub_add_cancel]
    have hga : g (t₀ + h) = g t₀ + dg := by rw [add_comm (g t₀) dg, sub_add_cancel]
    have h1 := hpoly (f t₀) (g t₀) df dg (Lf * h) (Lg * h)
    rw [← hfa, ← hga] at h1
    have h2 : (Lf * g t₀ + f t₀ * Lg) * h = Lf * h * g t₀ + f t₀ * (Lg * h) := by
      rw [right_distrib, mul_assoc Lf (g t₀) h, mul_comm (g t₀) h, ← mul_assoc Lf h (g t₀),
          mul_assoc (f t₀) Lg h]
    rw [h2]; exact h1
  dsimp only
  rw [hid]
  have ht1 : abs ((df - Lf * h) * g t₀) ≤ ε₃ * abs h := by
    rw [abs_mul]
    have h1 := H1 h hlt1
    have h2 : abs (g t₀) ≤ Mg := by
      have := add_le_add_left zero_le_one (abs (g t₀)); rw [add_zero] at this; exact this
    have h3' := le_trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg (g t₀)))
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_of_lt (div_pos hε₃ hMg)) (abs_nonneg h)))
    have h4' : ε₃ / Mg * abs h * Mg = ε₃ * abs h := by
      rw [mul_comm (ε₃ / Mg) (abs h), mul_assoc, mul_comm (ε₃ / Mg) Mg,
          mul_comm Mg (ε₃ / Mg), div_mul_cancel ε₃ Mg (ne_of_gt hMg), mul_comm]
    rw [h4'] at h3'; exact h3'
  have ht2 : abs (f t₀ * (dg - Lg * h)) ≤ ε₃ * abs h := by
    rw [abs_mul]
    have h1 := H2 h hlt2
    have h2 : abs (f t₀) ≤ Mf := by
      have := add_le_add_left zero_le_one (abs (f t₀)); rw [add_zero] at this; exact this
    have h3' := le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg (f t₀)))
        (mul_le_mul_of_nonneg_right h2 (mul_nonneg (le_of_lt (div_pos hε₃ hMf)) (abs_nonneg h)))
    rw [← mul_assoc, mul_comm Mf (ε₃ / Mf), div_mul_cancel ε₃ Mf (ne_of_gt hMf)] at h3'
    exact h3'
  have ht3 : abs (df * dg) ≤ ε₃ * abs h := by
    rw [abs_mul]
    have hdf : abs df ≤ Mlf * abs h := by
      have h5 := H5 h hlt5; rw [one_mul] at h5
      have htri : abs df ≤ abs (df - Lf * h) + abs (Lf * h) := by
        have hdf_eq : df = (df - Lf * h) + Lf * h := (sub_add_cancel df (Lf * h)).symm
        calc abs df = abs ((df - Lf * h) + Lf * h) := congrArg abs hdf_eq
          _ ≤ abs (df - Lf * h) + abs (Lf * h) := abs_add _ _
      rw [abs_mul] at htri
      have hsum := le_trans htri (add_le_add h5 (le_refl _))
      rw [add_comm (abs h)] at hsum
      have hfac : abs Lf * abs h + abs h = (abs Lf + 1) * abs h := by rw [right_distrib, one_mul]
      rw [hfac] at hsum; exact hsum
    have hdg : abs dg ≤ Mlg * abs h := by
      have h3' := H3 h hlt3; rw [one_mul] at h3'
      have htri : abs dg ≤ abs (dg - Lg * h) + abs (Lg * h) := by
        have hdg_eq : dg = (dg - Lg * h) + Lg * h := (sub_add_cancel dg (Lg * h)).symm
        calc abs dg = abs ((dg - Lg * h) + Lg * h) := congrArg abs hdg_eq
          _ ≤ abs (dg - Lg * h) + abs (Lg * h) := abs_add _ _
      rw [abs_mul] at htri
      have hsum := le_trans htri (add_le_add h3' (le_refl _))
      rw [add_comm (abs h)] at hsum
      have hfac : abs Lg * abs h + abs h = (abs Lg + 1) * abs h := by rw [right_distrib, one_mul]
      rw [hfac] at hsum; exact hsum
    have hprod := le_trans (mul_le_mul_of_nonneg_right hdf (abs_nonneg dg))
        (mul_le_mul_of_nonneg_left hdg (mul_nonneg (le_of_lt hMlf) (abs_nonneg h)))
    have hrearr : Mlf * abs h * (Mlg * abs h) = (Mlf * Mlg) * abs h * abs h := by
      rw [mul_assoc, ← mul_assoc (abs h) Mlg, mul_comm (abs h) Mlg, mul_assoc Mlg, ← mul_assoc, ← mul_assoc]
    rw [hrearr] at hprod
    have hbd : (Mlf * Mlg) * abs h ≤ ε₃ := by
      have hle := le_of_lt hlt4
      have := mul_le_mul_of_nonneg_left hle (le_of_lt (mul_pos hMlf hMlg))
      rw [mul_comm (Mlf * Mlg) δ₄, div_mul_cancel ε₃ (Mlf * Mlg) (ne_of_gt (mul_pos hMlf hMlg))] at this
      exact this
    exact le_trans hprod (mul_le_mul_of_nonneg_right hbd (abs_nonneg h))
  have hall := le_trans (abs_add _ _) (add_le_add (le_trans (abs_add _ _) (add_le_add ht1 ht2)) ht3)
  rw [← right_distrib, ← right_distrib] at hall
  have h3eps : ε₃ + ε₃ + ε₃ = ε := by
    change ε * OrderedField.inv (1 + 1 + 1) + ε * OrderedField.inv (1 + 1 + 1) +
           ε * OrderedField.inv (1 + 1 + 1) = ε
    have : ε * OrderedField.inv (1 + 1 + 1) + ε * OrderedField.inv (1 + 1 + 1) +
           ε * OrderedField.inv (1 + 1 + 1) =
           ε * (OrderedField.inv (1 + 1 + 1) * (1 + 1 + 1)) := by
      rw [left_distrib _ (1 + 1) 1, left_distrib _ 1 1, mul_one, left_distrib, left_distrib]
    rw [this, inv_mul_cancel (1 + 1 + 1) (ne_of_gt h3), mul_one]
  rw [h3eps] at hall; exact hall

theorem hasScalarDerivAt_comp_linear {f : F → F} {L : F} (a b t₀ : F)
    (hf : HasScalarDerivAt f L (a * t₀ + b)) :
    HasScalarDerivAt (fun t => f (a * t + b)) (a * L) t₀ := by
  intro ε hε
  by_cases ha : a = 0
  · subst ha
    refine ⟨1, zero_lt_one, fun h _ => ?_⟩
    dsimp only
    rw [zero_mul, zero_mul, zero_mul, zero_mul, sub_self, sub_zero, abs_zero]
    exact mul_nonneg (le_of_lt hε) (abs_nonneg h)
  · have haa : 0 < abs a := abs_pos ha
    obtain ⟨δ, hδ, H⟩ := hf (ε / abs a) (div_pos hε haa)
    refine ⟨δ / abs a, div_pos hδ haa, fun h hh => ?_⟩
    have hah : abs (a * h) < δ := by
      rw [abs_mul]
      have := mul_lt_mul_of_pos_left hh haa
      rw [mul_comm (abs a) (δ / abs a), div_mul_cancel δ (abs a) (ne_of_gt haa)] at this
      exact this
    have heq : a * (t₀ + h) + b = (a * t₀ + b) + a * h := by
      rw [left_distrib, add_assoc, add_comm (a * h) b, ← add_assoc]
    dsimp only
    rw [heq]
    have hmul : (a * L) * h = L * (a * h) := by rw [mul_comm a L, mul_assoc]
    rw [hmul]
    have hb := H (a * h) hah
    rw [abs_mul, ← mul_assoc (ε / abs a) (abs a) (abs h),
        div_mul_cancel ε (abs a) (ne_of_gt haa)] at hb
    exact hb

end ScalarCalc

-- ============================================================
-- Section 1.3: Zero-Derivative & Strict Monotonicity from Completeness
-- ============================================================

section CompletenessTheorems

variable {F : Type} [CompleteOrderedField F]

private theorem zero_deriv_const_of_lt {f : F → F} (hf : ∀ t, HasScalarDerivAt f 0 t)
    {t₀ t₁ : F} (hlt : t₀ < t₁) : f t₁ = f t₀ := by
  apply Classical.byContradiction; intro hne
  have hdiff_pos : 0 < abs (f t₁ - f t₀) := abs_pos (fun h => hne (sub_eq_zero.mp h))
  have hlen_pos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  let ε := abs (f t₁ - f t₀) / ((1 + 1) * (t₁ - t₀))
  have hε : 0 < ε := div_pos hdiff_pos (mul_pos two_pos hlen_pos)
  let S : F → Prop := fun x =>
    t₀ ≤ x ∧ x ≤ t₁ ∧ ∀ u, t₀ ≤ u → u ≤ x → abs (f u - f t₀) ≤ ε * (u - t₀)
  have ht0_in : S t₀ := ⟨le_refl t₀, le_of_lt hlt, fun u h1 h2 => by
    have : u = t₀ := le_antisymm h2 h1
    rw [this, sub_self, sub_self, abs_zero, mul_zero]; exact le_refl 0⟩
  have hbdd : ∀ x, S x → x ≤ t₁ := fun _ hx => hx.2.1
  obtain ⟨c, hc_ub, hc_lub⟩ := CompleteOrderedField.exists_lub S ⟨t₀, ht0_in⟩ ⟨t₁, hbdd⟩
  have htc : t₀ ≤ c := hc_ub t₀ ht0_in
  have hct : c ≤ t₁ := hc_lub t₁ hbdd
  have hc_in : S c := by
    refine ⟨htc, hct, fun u htu huc => ?_⟩
    by_cases hlt_u : u < c
    · by_cases hex : ∃ x, S x ∧ u < x
      · obtain ⟨x, hxS, hux⟩ := hex
        exact hxS.2.2 u htu (le_of_lt hux)
      · exfalso
        have hub_u : ∀ x, S x → x ≤ u := fun x hxS =>
          le_of_not_gt (fun hux => hex ⟨x, hxS, hux⟩)
        exact not_le_of_gt hlt_u (hc_lub u hub_u)
    · have hueq : u = c := le_antisymm huc (le_of_not_gt hlt_u)
      rw [hueq]
      by_cases hc0 : c = t₀
      · rw [hc0, sub_self, sub_self, abs_zero, mul_zero]; exact le_refl 0
      · have htc_lt : t₀ < c := (lt_iff t₀ c).mpr ⟨htc, fun h => hc0 h.symm⟩
        obtain ⟨δ, hδ, H⟩ := hf c ε hε
        have hcd_lt : c - δ < c := by
          have hneg : -δ < 0 := by
            rw [lt_iff]; refine ⟨?_, fun h => ne_of_gt hδ (by have := congrArg (- ·) h; rw [neg_neg, neg_zero] at this; exact this)⟩
            have := neg_le_neg (le_of_lt hδ); rw [neg_zero] at this; exact this
          have h1 := add_lt_add_left hneg c
          rw [add_zero] at h1; exact h1
        have hex : ∃ x, S x ∧ c - δ < x := by
          apply Classical.byContradiction; intro hno
          have hub : ∀ x, S x → x ≤ c - δ := fun x hxS =>
            le_of_not_gt (fun hlt' => hno ⟨x, hxS, hlt'⟩)
          exact not_le_of_gt hcd_lt (hc_lub (c - δ) hub)
        obtain ⟨x, hxS, hxd⟩ := hex
        have hxc : x ≤ c := hc_ub x hxS
        have hcx_nonneg : 0 ≤ c - x := sub_nonneg.mpr hxc
        have hcx_lt : c - x < δ := by
          have := add_lt_add_right hxd (δ - x)
          have hl : (c - δ) + (δ - x) = c - x := by
            rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-δ) δ,
                neg_add_cancel, zero_add]; rfl
          have hr : x + (δ - x) = δ := by
            rw [sub_eq_add_neg, add_comm δ (-x), ← add_assoc, add_neg_cancel, zero_add]
          rw [hl, hr] at this; exact this
        have hxc_abs : abs (x - c) = c - x := by
          rw [abs_sub_comm, abs_of_nonneg hcx_nonneg]
        have hstep := H (x - c) (by rw [hxc_abs]; exact hcx_lt)
        rw [zero_mul, sub_zero, hxc_abs] at hstep
        have hadd_xc : c + (x - c) = x := by rw [add_comm, sub_add_cancel]
        rw [hadd_xc, abs_sub_comm] at hstep
        have hfx := hxS.2.2 x hxS.1 (le_refl x)
        have htri : abs (f c - f t₀) ≤ abs (f c - f x) + abs (f x - f t₀) := by
          have : f c - f t₀ = (f c - f x) + (f x - f t₀) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
                ← add_assoc (-f x) (f x), neg_add_cancel, zero_add]
          rw [this]; exact abs_add _ _
        have hsum := le_trans htri (add_le_add hstep hfx)
        rw [← left_distrib] at hsum
        have hlen : (c - x) + (x - t₀) = c - t₀ := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-x) x,
              neg_add_cancel, zero_add]; rfl
        rw [hlen] at hsum; exact hsum
  have hc_eq : c = t₁ := by
    apply Classical.byContradiction; intro hne_c
    have hct_lt : c < t₁ := (lt_iff c t₁).mpr ⟨hct, hne_c⟩
    obtain ⟨δ, hδ, H⟩ := hf c ε hε
    let d := fmin t₁ (c + δ / (1 + 1))
    have hcd_lt : c < d := lt_fmin hct_lt (by
      have := add_lt_add_left (half_pos hδ) c; rw [add_zero] at this; exact this)
    have hd_in : S d := by
      refine ⟨le_trans htc (le_of_lt hcd_lt), fmin_le_left _ _, fun u htu hud => ?_⟩
      rcases le_total u c with huc | hcu
      · exact hc_in.2.2 u htu huc
      · have huc_nonneg : 0 ≤ u - c := sub_nonneg.mpr hcu
        have huc_lt : u - c < δ := by
          have h1 : u ≤ c + δ / (1 + 1) := le_trans hud (fmin_le_right _ _)
          have h2 : u - c ≤ δ / (1 + 1) := by
            have := add_le_add_right h1 (-c)
            rw [add_comm c (δ / (1 + 1)), add_assoc, add_neg_cancel, add_zero] at this
            exact this
          exact lt_of_le_of_lt h2 (half_lt_self hδ)
        have habs_uc : abs (u - c) = u - c := abs_of_nonneg huc_nonneg
        have hstep := H (u - c) (by rw [habs_uc]; exact huc_lt)
        rw [zero_mul, sub_zero, habs_uc] at hstep
        have hadd_uc : c + (u - c) = u := by rw [add_comm, sub_add_cancel]
        rw [hadd_uc] at hstep
        have hfc := hc_in.2.2 c htc (le_refl c)
        have htri : abs (f u - f t₀) ≤ abs (f u - f c) + abs (f c - f t₀) := by
          have : f u - f t₀ = (f u - f c) + (f c - f t₀) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
                ← add_assoc (-f c) (f c), neg_add_cancel, zero_add]
          rw [this]; exact abs_add _ _
        have hsum := le_trans htri (add_le_add hstep hfc)
        rw [← left_distrib] at hsum
        have hlen : (u - c) + (c - t₀) = u - t₀ := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-c) c,
              neg_add_cancel, zero_add]; rfl
        rw [hlen] at hsum; exact hsum
    exact not_le_of_gt hcd_lt (hc_ub d hd_in)
  rw [hc_eq] at hc_in
  have hfinal := hc_in.2.2 t₁ (le_of_lt hlt) (le_refl t₁)
  have hsimp : ε * (t₁ - t₀) = abs (f t₁ - f t₀) / (1 + 1) := by
    change abs (f t₁ - f t₀) * OrderedField.inv ((1 + 1) * (t₁ - t₀)) * (t₁ - t₀) =
           abs (f t₁ - f t₀) * OrderedField.inv (1 + 1)
    have hinv : OrderedField.inv ((1 + 1) * (t₁ - t₀)) * (t₁ - t₀) = OrderedField.inv (1 + 1) := by
      have h1 := inv_mul_cancel ((1 + 1) * (t₁ - t₀)) (ne_of_gt (mul_pos two_pos hlen_pos))
      have h2 := congrArg (OrderedField.inv ((1 : F) + 1) * ·) h1
      rw [mul_one] at h2
      have h3 : OrderedField.inv ((1 : F) + 1) *
                (OrderedField.inv ((1 + 1) * (t₁ - t₀)) * ((1 + 1) * (t₁ - t₀))) =
                OrderedField.inv ((1 + 1) * (t₁ - t₀)) * (t₁ - t₀) := by
        rw [← mul_assoc (OrderedField.inv ((1 : F) + 1)),
            mul_comm (OrderedField.inv ((1 : F) + 1)),
            mul_assoc (OrderedField.inv ((1 + 1) * (t₁ - t₀))),
            ← mul_assoc (OrderedField.inv ((1 : F) + 1)) (1 + 1) (t₁ - t₀),
            inv_mul_cancel ((1 : F) + 1) two_ne_zero, one_mul]
      rw [h3] at h2; exact h2
    rw [mul_assoc, hinv]
  rw [hsimp] at hfinal
  exact not_le_of_gt (half_lt_self hdiff_pos) hfinal

theorem zero_deriv_const {f : F → F} (hf : ∀ t, HasScalarDerivAt f 0 t) (t₀ t₁ : F) :
    f t₁ = f t₀ := by
  rcases le_total t₀ t₁ with h | h
  · by_cases heq : t₀ = t₁
    · rw [heq]
    · exact zero_deriv_const_of_lt hf ((lt_iff t₀ t₁).mpr ⟨h, heq⟩)
  · by_cases heq : t₁ = t₀
    · rw [heq]
    · exact (zero_deriv_const_of_lt hf ((lt_iff t₁ t₀).mpr ⟨h, heq⟩)).symm

theorem strict_mono_of_pos_deriv {f g : F → F}
    (hf : ∀ t, HasScalarDerivAt f (g t) t) (hg : ∀ t, 0 < g t)
    {t₀ t₁ : F} (hlt : t₀ < t₁) : f t₀ < f t₁ := by
  let S : F → Prop := fun x =>
    t₀ ≤ x ∧ x ≤ t₁ ∧ ∀ u, t₀ < u → u ≤ x → f t₀ < f u
  have ht0_in : S t₀ := ⟨le_refl t₀, le_of_lt hlt, fun u h1 h2 =>
    absurd h2 (not_le_of_gt h1)⟩
  have hbdd : ∀ x, S x → x ≤ t₁ := fun _ hx => hx.2.1
  obtain ⟨c, hc_ub, hc_lub⟩ := CompleteOrderedField.exists_lub S ⟨t₀, ht0_in⟩ ⟨t₁, hbdd⟩
  have htc : t₀ ≤ c := hc_ub t₀ ht0_in
  have hct : c ≤ t₁ := hc_lub t₁ hbdd
  obtain ⟨δ, hδ, H⟩ := hf c (g c / (1 + 1)) (half_pos (hg c))
  have hright : ∀ h, 0 < h → h < δ → f c < f (c + h) := by
    intro h hh_pos hh_lt
    have habs : abs h = h := abs_of_nonneg (le_of_lt hh_pos)
    have hb := H h (by rw [habs]; exact hh_lt)
    rw [habs] at hb
    have hlow := (abs_le_iff.mp hb).1
    -- -(g c / 2 * h) ≤ f (c + h) - f c - g c * h
    have hstep : g c / (1 + 1) * h ≤ f (c + h) - f c := by
      have h1 := add_le_add_right hlow (g c * h)
      rw [sub_add_cancel] at h1
      have h2 : -(g c / (1 + 1) * h) + g c * h = g c / (1 + 1) * h := by
        have hgc : g c * h = g c / (1 + 1) * h + g c / (1 + 1) * h := by
          rw [← right_distrib, half_add_half]
        rw [hgc, ← add_assoc, neg_add_cancel, zero_add]
      rw [h2] at h1; exact h1
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos (half_pos (hg c)) hh_pos) hstep)
  have hleft : ∀ h, 0 < h → h < δ → f (c - h) < f c := by
    intro h hh_pos hh_lt
    have habs : abs (-h) = h := by rw [abs_neg, abs_of_nonneg (le_of_lt hh_pos)]
    have hb := H (-h) (by rw [habs]; exact hh_lt)
    rw [habs, mul_neg] at hb
    have hhi := (abs_le_iff.mp hb).2
    -- f (c + -h) - f c - -(g c * h) ≤ g c / 2 * h
    have hstep : g c / (1 + 1) * h ≤ f c - f (c - h) := by
      have h1 : f (c - h) - f c + g c * h ≤ g c / (1 + 1) * h := by
        rw [sub_eq_add_neg, neg_neg] at hhi; exact hhi
      have h2 := add_le_add_right h1 (-(f (c - h) - f c) + -(g c / (1 + 1) * h))
      have hl : (f (c - h) - f c + g c * h) + (-(f (c - h) - f c) + -(g c / (1 + 1) * h)) =
          g c / (1 + 1) * h := by
        rw [add_comm (f (c - h) - f c) (g c * h), add_assoc, ← add_assoc (f (c - h) - f c),
            add_neg_cancel, zero_add]
        have hgc : g c * h = g c / (1 + 1) * h + g c / (1 + 1) * h := by
          rw [← right_distrib, half_add_half]
        rw [hgc, add_assoc, add_neg_cancel, add_zero]
      have hr : g c / (1 + 1) * h + (-(f (c - h) - f c) + -(g c / (1 + 1) * h)) =
          f c - f (c - h) := by
        rw [add_comm (-(f (c - h) - f c)), ← add_assoc, add_neg_cancel, zero_add, neg_sub]
      rw [hl, hr] at h2; exact h2
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos (half_pos (hg c)) hh_pos) hstep)
  have hc_in : S c := by
    refine ⟨htc, hct, fun u htu huc => ?_⟩
    by_cases hlt_u : u < c
    · by_cases hex : ∃ x, S x ∧ u < x
      · obtain ⟨x, hxS, hux⟩ := hex
        exact hxS.2.2 u htu (le_of_lt hux)
      · exfalso
        have hub_u : ∀ x, S x → x ≤ u := fun x hxS =>
          le_of_not_gt (fun hux => hex ⟨x, hxS, hux⟩)
        exact not_le_of_gt hlt_u (hc_lub u hub_u)
    · have hueq : u = c := le_antisymm huc (le_of_not_gt hlt_u)
      rw [hueq]
      have hcd_lt : c - δ < c := by
        have hneg : -δ < 0 := by
          rw [lt_iff]; refine ⟨?_, fun h => ne_of_gt hδ (by have := congrArg (- ·) h; rw [neg_neg, neg_zero] at this; exact this)⟩
          have := neg_le_neg (le_of_lt hδ); rw [neg_zero] at this; exact this
        have := add_lt_add_left hneg c; rw [add_zero] at this; exact this
      have hex : ∃ x, S x ∧ c - δ < x := by
        apply Classical.byContradiction; intro hno
        have hub : ∀ x, S x → x ≤ c - δ := fun x hxS =>
          le_of_not_gt (fun hlt' => hno ⟨x, hxS, hlt'⟩)
        exact not_le_of_gt hcd_lt (hc_lub (c - δ) hub)
      obtain ⟨x, hxS, hxd⟩ := hex
      have hxc : x ≤ c := hc_ub x hxS
      by_cases hxeq : x = c
      · rw [← hxeq]; exact hxS.2.2 x (by rw [hxeq, ← hueq]; exact htu) (le_refl x)
      · have hxc_lt : x < c := (lt_iff x c).mpr ⟨hxc, hxeq⟩
        have hcx_pos : 0 < c - x := sub_pos.mpr hxc_lt
        have hcx_lt : c - x < δ := by
          have := add_lt_add_right hxd (δ - x)
          have hl : (c - δ) + (δ - x) = c - x := by
            rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-δ) δ,
                neg_add_cancel, zero_add]; rfl
          have hr : x + (δ - x) = δ := by
            rw [sub_eq_add_neg, add_comm δ (-x), ← add_assoc, add_neg_cancel, zero_add]
          rw [hl, hr] at this; exact this
        have hfx_lt_fc : f x < f c := by
          have h1 := hleft (c - x) hcx_pos hcx_lt
          have h2 : c - (c - x) = x := by rw [sub_eq_add_neg, neg_sub, add_comm, sub_add_cancel]
          rw [h2] at h1; exact h1
        by_cases hx0 : x = t₀
        · rw [← hx0]; exact hfx_lt_fc
        · have htx : t₀ < x := (lt_iff t₀ x).mpr ⟨hxS.1, fun h => hx0 h.symm⟩
          exact lt_trans (hxS.2.2 x htx (le_refl x)) hfx_lt_fc
  have hc_eq : c = t₁ := by
    apply Classical.byContradiction; intro hne_c
    have hct_lt : c < t₁ := (lt_iff c t₁).mpr ⟨hct, hne_c⟩
    let d := fmin t₁ (c + δ / (1 + 1))
    have hcd_lt : c < d := lt_fmin hct_lt (by
      have := add_lt_add_left (half_pos hδ) c; rw [add_zero] at this; exact this)
    have hd_in : S d := by
      refine ⟨le_trans htc (le_of_lt hcd_lt), fmin_le_left _ _, fun u htu hud => ?_⟩
      rcases le_total u c with huc | hcu
      · exact hc_in.2.2 u htu huc
      · by_cases huc_eq : u = c
        · rw [huc_eq]; exact hc_in.2.2 c (by rw [← huc_eq]; exact htu) (le_refl c)
        · have hcu_lt : c < u := (lt_iff c u).mpr ⟨hcu, fun h => huc_eq h.symm⟩
          have huc_pos : 0 < u - c := sub_pos.mpr hcu_lt
          have huc_lt : u - c < δ := by
            have h1 : u ≤ c + δ / (1 + 1) := le_trans hud (fmin_le_right _ _)
            have h2 : u - c ≤ δ / (1 + 1) := by
              have := add_le_add_right h1 (-c)
              rw [add_comm c (δ / (1 + 1)), add_assoc, add_neg_cancel, add_zero] at this
              exact this
            exact lt_of_le_of_lt h2 (half_lt_self hδ)
          have hfc_lt_fu : f c < f u := by
            have h1 := hright (u - c) huc_pos huc_lt
            have h2 : c + (u - c) = u := by rw [add_comm, sub_add_cancel]
            rw [h2] at h1; exact h1
          by_cases hc0 : c = t₀
          · rw [← hc0]; exact hfc_lt_fu
          · have htc_lt : t₀ < c := (lt_iff t₀ c).mpr ⟨htc, fun h => hc0 h.symm⟩
            exact lt_trans (hc_in.2.2 c htc_lt (le_refl c)) hfc_lt_fu
    exact not_le_of_gt hcd_lt (hc_ub d hd_in)
  rw [hc_eq] at hc_in
  exact hc_in.2.2 t₁ hlt (le_refl t₁)

end CompletenessTheorems

end OF

-- ============================================================
-- Section 1.4: Real Exponential & Trigonometric Field
-- ============================================================

class RealExpTrigField (F : Type) extends CompleteOrderedField F where
  exp : F → F
  cos : F → F
  sin : F → F
  pi : F
  exp_zero : exp 0 = 1
  exp_deriv : ∀ t, OF.HasScalarDerivAt exp (exp t) t
  cos_zero : cos 0 = 1
  sin_zero : sin 0 = 0
  cos_deriv : ∀ t, OF.HasScalarDerivAt cos (-sin t) t
  sin_deriv : ∀ t, OF.HasScalarDerivAt sin (cos t) t
  pi_pos : 0 < pi
  cos_pi : cos pi = -1
  sin_pi : sin pi = 0

namespace OF

section ExpTrigProps

variable {F : Type} [RealExpTrigField F]

def rexp (t : F) : F := RealExpTrigField.exp t
def rcos (t : F) : F := RealExpTrigField.cos t
def rsin (t : F) : F := RealExpTrigField.sin t
def rpi : F := RealExpTrigField.pi

theorem rexp_zero : rexp (0 : F) = 1 := RealExpTrigField.exp_zero
theorem rexp_deriv (t : F) : HasScalarDerivAt (rexp (F := F)) (rexp t) t := RealExpTrigField.exp_deriv t
theorem rcos_zero : rcos (0 : F) = 1 := RealExpTrigField.cos_zero
theorem rsin_zero : rsin (0 : F) = 0 := RealExpTrigField.sin_zero
theorem rcos_deriv (t : F) : HasScalarDerivAt (rcos (F := F)) (-rsin t) t := RealExpTrigField.cos_deriv t
theorem rsin_deriv (t : F) : HasScalarDerivAt (rsin (F := F)) (rcos t) t := RealExpTrigField.sin_deriv t
theorem rpi_pos : (0 : F) < rpi := RealExpTrigField.pi_pos
theorem rcos_pi : rcos (rpi (F := F)) = -1 := RealExpTrigField.cos_pi
theorem rsin_pi : rsin (rpi (F := F)) = 0 := RealExpTrigField.sin_pi

theorem rexp_neg_mul (t : F) : rexp (-t) * rexp t = 1 := by
  have hd : ∀ u : F, HasScalarDerivAt (fun s => rexp (-s) * rexp s) 0 u := by
    intro u
    have h1 : HasScalarDerivAt (fun s => rexp ((-1 : F) * s + 0)) ((-1 : F) * rexp ((-1 : F) * u + 0)) u :=
      hasScalarDerivAt_comp_linear (-1) 0 u (rexp_deriv _)
    have h1' : HasScalarDerivAt (fun s => rexp (-s)) (-rexp (-u)) u := by
      have hfun : (fun s : F => rexp ((-1 : F) * s + 0)) = (fun s => rexp (-s)) := by
        funext s; rw [neg_mul, one_mul, add_zero]
      rw [hfun, neg_mul, one_mul, add_zero, neg_mul, one_mul] at h1; exact h1
    have hp := hasScalarDerivAt_mul h1' (rexp_deriv u)
    have hz : (-rexp (-u)) * rexp u + rexp (-u) * rexp u = 0 := by
      rw [neg_mul, neg_add_cancel]
    rw [hz] at hp; exact hp
  have hconst := zero_deriv_const hd 0 t
  rw [neg_zero, rexp_zero, one_mul] at hconst; exact hconst

theorem rexp_mul_neg (t : F) : rexp t * rexp (-t) = 1 := by
  rw [mul_comm]; exact rexp_neg_mul t

theorem rexp_add (x y : F) : rexp (x + y) = rexp x * rexp y := by
  have hd : ∀ u : F, HasScalarDerivAt (fun s => rexp (s + y) * rexp (-s)) 0 u := by
    intro u
    have h1 : HasScalarDerivAt (fun s => rexp ((1 : F) * s + y)) ((1 : F) * rexp ((1 : F) * u + y)) u :=
      hasScalarDerivAt_comp_linear 1 y u (rexp_deriv _)
    have h1' : HasScalarDerivAt (fun s => rexp (s + y)) (rexp (u + y)) u := by
      have hfun : (fun s : F => rexp ((1 : F) * s + y)) = (fun s => rexp (s + y)) := by
        funext s; rw [one_mul]
      rw [hfun, one_mul, one_mul] at h1; exact h1
    have h2 : HasScalarDerivAt (fun s => rexp ((-1 : F) * s + 0)) ((-1 : F) * rexp ((-1 : F) * u + 0)) u :=
      hasScalarDerivAt_comp_linear (-1) 0 u (rexp_deriv _)
    have h2' : HasScalarDerivAt (fun s => rexp (-s)) (-rexp (-u)) u := by
      have hfun : (fun s : F => rexp ((-1 : F) * s + 0)) = (fun s => rexp (-s)) := by
        funext s; rw [neg_mul, one_mul, add_zero]
      rw [hfun, neg_mul, one_mul, add_zero, neg_mul, one_mul] at h2; exact h2
    have hp := hasScalarDerivAt_mul h1' h2'
    have hz : rexp (u + y) * rexp (-u) + rexp (u + y) * (-rexp (-u)) = 0 := by
      rw [mul_neg, add_neg_cancel]
    rw [hz] at hp; exact hp
  have hconst := zero_deriv_const hd 0 x
  rw [zero_add, neg_zero, rexp_zero, mul_one] at hconst
  have hmul := congrArg (· * rexp x) hconst
  rw [mul_assoc, rexp_neg_mul, mul_one, mul_comm (rexp y)] at hmul; exact hmul

theorem rexp_pos (x : F) : 0 < rexp x := by
  have hsq : rexp x = rexp (x / (1 + 1)) * rexp (x / (1 + 1)) := by
    rw [← rexp_add, half_add_half]
  have hnn : 0 ≤ rexp x := by rw [hsq]; exact mul_self_nonneg _
  rw [lt_iff]; refine ⟨hnn, fun h => ?_⟩
  have h1 := rexp_neg_mul x
  rw [← h, mul_zero] at h1
  exact OrderedField.zero_ne_one h1

theorem rexp_ne_zero (x : F) : rexp x ≠ 0 := ne_of_gt (rexp_pos x)

theorem rexp_strict_mono {x y : F} (h : x < y) : rexp x < rexp y :=
  strict_mono_of_pos_deriv rexp_deriv rexp_pos h

theorem rexp_eq_one_iff {x : F} : rexp x = 1 ↔ x = 0 := by
  constructor
  · intro h
    rcases le_total 0 x with hle | hle
    · apply Classical.byContradiction; intro hne
      have hlt : 0 < x := (lt_iff 0 x).mpr ⟨hle, fun h' => hne h'.symm⟩
      have := rexp_strict_mono hlt
      rw [rexp_zero, h] at this; exact ne_of_lt this rfl
    · apply Classical.byContradiction; intro hne
      have hlt : x < 0 := (lt_iff x 0).mpr ⟨hle, hne⟩
      have := rexp_strict_mono hlt
      rw [rexp_zero, h] at this; exact ne_of_lt this rfl
  · intro h; rw [h, rexp_zero]

theorem rcos_sq_add_rsin_sq (t : F) : rcos t * rcos t + rsin t * rsin t = 1 := by
  have hd : ∀ u : F, HasScalarDerivAt (fun s => rcos s * rcos s + rsin s * rsin s) 0 u := by
    intro u
    have hc := hasScalarDerivAt_mul (rcos_deriv u) (rcos_deriv u)
    have hs := hasScalarDerivAt_mul (rsin_deriv u) (rsin_deriv u)
    have hsum := hasScalarDerivAt_add hc hs
    have hz : ((-rsin u) * rcos u + rcos u * (-rsin u)) +
              (rcos u * rsin u + rsin u * rcos u) = 0 := by
      rw [neg_mul, mul_neg, mul_comm (rcos u) (rsin u)]
      rw [← neg_add, neg_add_cancel]
    rw [hz] at hsum; exact hsum
  have hconst := zero_deriv_const hd 0 t
  rw [rcos_zero, rsin_zero, one_mul, mul_zero, add_zero] at hconst; exact hconst

theorem rcos_add_and_rsin_add (x y : F) :
    rcos (x + y) = rcos x * rcos y - rsin x * rsin y ∧
    rsin (x + y) = rsin x * rcos y + rcos x * rsin y := by
  have hcu : ∀ u : F, HasScalarDerivAt (fun s => rcos (s + y)) (-rsin (u + y)) u := by
    intro u
    have h1 := hasScalarDerivAt_comp_linear 1 y u (rcos_deriv ((1 : F) * u + y))
    have hfun : (fun s : F => rcos ((1 : F) * s + y)) = (fun s => rcos (s + y)) := by
      funext s; rw [one_mul]
    rw [hfun, one_mul, one_mul] at h1; exact h1
  have hsu : ∀ u : F, HasScalarDerivAt (fun s => rsin (s + y)) (rcos (u + y)) u := by
    intro u
    have h1 := hasScalarDerivAt_comp_linear 1 y u (rsin_deriv ((1 : F) * u + y))
    have hfun : (fun s : F => rsin ((1 : F) * s + y)) = (fun s => rsin (s + y)) := by
      funext s; rw [one_mul]
    rw [hfun, one_mul, one_mul] at h1; exact h1
  have hA : ∀ u : F, HasScalarDerivAt (fun s => rcos (s + y) * rcos s + rsin (s + y) * rsin s) 0 u := by
    intro u
    have h1 := hasScalarDerivAt_mul (hcu u) (rcos_deriv u)
    have h2 := hasScalarDerivAt_mul (hsu u) (rsin_deriv u)
    have hsum := hasScalarDerivAt_add h1 h2
    have hz : ((-rsin (u + y)) * rcos u + rcos (u + y) * (-rsin u)) +
              (rcos (u + y) * rsin u + rsin (u + y) * rcos u) = 0 := by
      rw [neg_mul, mul_neg, add_assoc, ← add_assoc (-(rcos (u + y) * rsin u)),
          neg_add_cancel, zero_add, neg_add_cancel]
    rw [hz] at hsum; exact hsum
  have hB : ∀ u : F, HasScalarDerivAt (fun s => rsin (s + y) * rcos s - rcos (s + y) * rsin s) 0 u := by
    intro u
    have h1 := hasScalarDerivAt_mul (hsu u) (rcos_deriv u)
    have h2 := hasScalarDerivAt_mul (hcu u) (rsin_deriv u)
    have hsub := hasScalarDerivAt_sub h1 h2
    have hz : (rcos (u + y) * rcos u + rsin (u + y) * (-rsin u)) -
              ((-rsin (u + y)) * rsin u + rcos (u + y) * rcos u) = 0 := by
      rw [mul_neg, neg_mul, add_comm (-(rsin (u + y) * rsin u)), sub_self]
    rw [hz] at hsub; exact hsub
  have eA := zero_deriv_const hA 0 x
  rw [zero_add, rcos_zero, rsin_zero, mul_one, mul_zero, add_zero] at eA
  have eB := zero_deriv_const hB 0 x
  rw [zero_add, rcos_zero, rsin_zero, mul_one, mul_zero, sub_zero] at eB
  constructor
  · have h1 := congrArg (· * rcos x) eA
    have h2 := congrArg (· * rsin x) eB
    have hsub : (rcos (x + y) * rcos x + rsin (x + y) * rsin x) * rcos x -
                (rsin (x + y) * rcos x - rcos (x + y) * rsin x) * rsin x =
                rcos y * rcos x - rsin y * rsin x := by rw [h1, h2]
    have hL : (rcos (x + y) * rcos x + rsin (x + y) * rsin x) * rcos x -
              (rsin (x + y) * rcos x - rcos (x + y) * rsin x) * rsin x = rcos (x + y) := by
      rw [right_distrib, sub_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
          sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
          mul_comm (rsin x) (rcos x),
          add_assoc, ← add_assoc (rsin (x + y) * (rcos x * rsin x)),
          add_neg_cancel, zero_add, ← left_distrib, rcos_sq_add_rsin_sq, mul_one]
    rw [hL, mul_comm (rcos y), mul_comm (rsin y)] at hsub; exact hsub
  · have h1 := congrArg (· * rsin x) eA
    have h2 := congrArg (· * rcos x) eB
    have hadd : (rcos (x + y) * rcos x + rsin (x + y) * rsin x) * rsin x +
                (rsin (x + y) * rcos x - rcos (x + y) * rsin x) * rcos x =
                rcos y * rsin x + rsin y * rcos x := by rw [h1, h2]
    have hL : (rcos (x + y) * rcos x + rsin (x + y) * rsin x) * rsin x +
              (rsin (x + y) * rcos x - rcos (x + y) * rsin x) * rcos x = rsin (x + y) := by
      rw [right_distrib, sub_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
          sub_eq_add_neg, mul_comm (rsin x) (rcos x),
          add_comm (rcos (x + y) * (rcos x * rsin x)),
          add_assoc, ← add_assoc (rcos (x + y) * (rcos x * rsin x)),
          add_comm (rcos (x + y) * (rcos x * rsin x)) (rsin (x + y) * (rcos x * rcos x)),
          add_assoc, add_neg_cancel, add_zero, ← left_distrib,
          add_comm (rsin x * rsin x), rcos_sq_add_rsin_sq, mul_one]
    rw [hL, mul_comm (rcos y), mul_comm (rsin y)] at hadd
    exact hadd

theorem rcos_add (x y : F) : rcos (x + y) = rcos x * rcos y - rsin x * rsin y :=
  (rcos_add_and_rsin_add x y).1

theorem rsin_add (x y : F) : rsin (x + y) = rsin x * rcos y + rcos x * rsin y :=
  (rcos_add_and_rsin_add x y).2

theorem rcos_two_pi : rcos ((1 + 1) * rpi (F := F)) = 1 := by
  rw [right_distrib, one_mul, rcos_add, rcos_pi, rsin_pi, neg_mul_neg, one_mul, mul_zero, sub_zero]

theorem rsin_two_pi : rsin ((1 + 1) * rpi (F := F)) = 0 := by
  rw [right_distrib, one_mul, rsin_add, rcos_pi, rsin_pi, zero_mul, mul_zero, add_zero]

theorem rcos_add_two_pi (t : F) : rcos (t + (1 + 1) * rpi) = rcos t := by
  rw [rcos_add, rcos_two_pi, rsin_two_pi, mul_one, mul_zero, sub_zero]

theorem rsin_add_two_pi (t : F) : rsin (t + (1 + 1) * rpi) = rsin t := by
  rw [rsin_add, rcos_two_pi, rsin_two_pi, mul_one, mul_zero, add_zero]

end ExpTrigProps

end OF

-- ============================================================
-- Section 2: Complex Extension Cpx F, Primitive Roots, and Complex Exponential
-- ============================================================

structure Cpx (F : Type) where
  re : F
  im : F

namespace Cpx

theorem ext {F : Type} {z w : Cpx F} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hr hi; subst hr; subst hi; rfl

section CpxAlg

variable {F : Type} [OrderedField F]

def zero : Cpx F := ⟨0, 0⟩
def one : Cpx F := ⟨1, 0⟩
def imag : Cpx F := ⟨0, 1⟩
def ofF (a : F) : Cpx F := ⟨a, 0⟩
def add (z w : Cpx F) : Cpx F := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : Cpx F) : Cpx F := ⟨-z.re, -z.im⟩
def sub (z w : Cpx F) : Cpx F := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : Cpx F) : Cpx F := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def smul (c : F) (z : Cpx F) : Cpx F := ⟨c * z.re, c * z.im⟩
def conj (z : Cpx F) : Cpx F := ⟨z.re, -z.im⟩
def normSq (z : Cpx F) : F := z.re * z.re + z.im * z.im
def cnorm (z : Cpx F) : F := OF.abs z.re + OF.abs z.im

def inv (z : Cpx F) : Cpx F :=
  let d := normSq z
  ⟨z.re / d, (-z.im) / d⟩

def pow (z : Cpx F) : Nat → Cpx F
  | 0 => one
  | k + 1 => mul (pow z k) z

instance : Zero (Cpx F) := ⟨zero⟩
instance : One (Cpx F) := ⟨one⟩
instance : Add (Cpx F) := ⟨add⟩
instance : Neg (Cpx F) := ⟨neg⟩
instance : Sub (Cpx F) := ⟨sub⟩
instance : Mul (Cpx F) := ⟨mul⟩

theorem add_assoc (a b c : Cpx F) : (a + b) + c = a + (b + c) :=
  ext (OF.add_assoc _ _ _) (OF.add_assoc _ _ _)

theorem add_comm (a b : Cpx F) : a + b = b + a :=
  ext (OF.add_comm _ _) (OF.add_comm _ _)

theorem zero_add (a : Cpx F) : 0 + a = a :=
  ext (OF.zero_add _) (OF.zero_add _)

theorem add_zero (a : Cpx F) : a + 0 = a :=
  ext (OF.add_zero _) (OF.add_zero _)

theorem neg_add_cancel (a : Cpx F) : (-a) + a = 0 :=
  ext (OF.neg_add_cancel _) (OF.neg_add_cancel _)

theorem add_neg_cancel (a : Cpx F) : a + (-a) = 0 :=
  ext (OF.add_neg_cancel _) (OF.add_neg_cancel _)

theorem sub_eq_add_neg (a b : Cpx F) : a - b = a + (-b) := rfl

theorem mul_comm (a b : Cpx F) : a * b = b * a :=
  ext (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
          rw [OF.mul_comm a.re b.re, OF.mul_comm a.im b.im])
      (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
          rw [OF.mul_comm a.re b.im, OF.mul_comm a.im b.re, OF.add_comm])

theorem one_mul (a : Cpx F) : 1 * a = a :=
  ext (by change 1 * a.re - 0 * a.im = a.re; rw [OF.one_mul, OF.zero_mul, OF.sub_zero])
      (by change 1 * a.im + 0 * a.re = a.im; rw [OF.one_mul, OF.zero_mul, OF.add_zero])

theorem mul_one (a : Cpx F) : a * 1 = a := by rw [mul_comm]; exact one_mul a

theorem mul_zero (a : Cpx F) : a * 0 = 0 :=
  ext (by change a.re * 0 - a.im * 0 = 0; rw [OF.mul_zero, OF.mul_zero, OF.sub_self])
      (by change a.re * 0 + a.im * 0 = 0; rw [OF.mul_zero, OF.mul_zero, OF.add_zero])

theorem zero_mul (a : Cpx F) : 0 * a = 0 := by rw [mul_comm]; exact mul_zero a

theorem mul_assoc (a b c : Cpx F) : (a * b) * c = a * (b * c) := by
  have hswap : ∀ p q r s : F, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [OF.add_assoc p q (r + s), ← OF.add_assoc q r s, OF.add_comm q r,
        OF.add_assoc r q s, ← OF.add_assoc p r (q + s)]
  apply ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [OF.sub_mul, OF.right_distrib, OF.mul_sub, OF.left_distrib,
        OF.mul_assoc a.re b.re c.re, OF.mul_assoc a.im b.im c.re,
        OF.mul_assoc a.re b.im c.im, OF.mul_assoc a.im b.re c.im,
        OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg,
        OF.neg_add, OF.neg_add,
        hswap (a.re * (b.re * c.re)) (-(a.im * (b.im * c.re)))
              (-(a.re * (b.im * c.im))) (-(a.im * (b.re * c.im))),
        OF.add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im)))]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [OF.sub_mul, OF.right_distrib, OF.left_distrib, OF.mul_sub,
        OF.mul_assoc a.re b.re c.im, OF.mul_assoc a.im b.im c.im,
        OF.mul_assoc a.re b.im c.re, OF.mul_assoc a.im b.re c.re,
        OF.sub_eq_add_neg, OF.sub_eq_add_neg,
        hswap (a.re * (b.re * c.im)) (-(a.im * (b.im * c.im)))
              (a.re * (b.im * c.re)) (a.im * (b.re * c.re)),
        OF.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re))]

theorem left_distrib (a b c : Cpx F) : a * (b + c) = a * b + a * c := by
  have hswap : ∀ p q r s : F, (p + q) + (r + s) = (p + r) + (q + s) := by
    intro p q r s
    rw [OF.add_assoc p q (r + s), ← OF.add_assoc q r s, OF.add_comm q r,
        OF.add_assoc r q s, ← OF.add_assoc p r (q + s)]
  apply ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
           (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [OF.left_distrib, OF.left_distrib, OF.sub_eq_add_neg, OF.sub_eq_add_neg,
        OF.sub_eq_add_neg, OF.neg_add, hswap]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
           (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [OF.left_distrib, OF.left_distrib, hswap]

theorem right_distrib (a b c : Cpx F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : Cpx F) : a * (-b) = -(a * b) :=
  ext (by change a.re * (-b.re) - a.im * (-b.im) = -(a.re * b.re - a.im * b.im)
          rw [OF.mul_neg, OF.mul_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.neg_add])
      (by change a.re * (-b.im) + a.im * (-b.re) = -(a.re * b.im + a.im * b.re)
          rw [OF.mul_neg, OF.mul_neg, OF.neg_add])

theorem neg_mul (a b : Cpx F) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem smul_eq_ofF_mul (c : F) (z : Cpx F) : smul c z = ofF c * z :=
  ext (by change c * z.re = c * z.re - 0 * z.im; rw [OF.zero_mul, OF.sub_zero])
      (by change c * z.im = c * z.im + 0 * z.re; rw [OF.zero_mul, OF.add_zero])

theorem conj_conj (z : Cpx F) : conj (conj z) = z := ext rfl (OF.neg_neg _)
theorem conj_zero : conj (0 : Cpx F) = 0 := ext rfl OF.neg_zero
theorem conj_one : conj (1 : Cpx F) = 1 := ext rfl OF.neg_zero
theorem conj_add (z w : Cpx F) : conj (z + w) = conj z + conj w := ext rfl (OF.neg_add _ _)
theorem conj_neg (z : Cpx F) : conj (-z) = -conj z := ext rfl rfl
theorem conj_smul (c : F) (z : Cpx F) : conj (smul c z) = smul c (conj z) := ext rfl (OF.mul_neg _ _).symm

theorem conj_mul (z w : Cpx F) : conj (z * w) = conj z * conj w :=
  ext (by change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
          rw [OF.neg_mul_neg])
      (by change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
          rw [OF.neg_add, OF.mul_neg, OF.neg_mul])

theorem normSq_nonneg (z : Cpx F) : 0 ≤ normSq z :=
  OF.add_nonneg (OF.mul_self_nonneg _) (OF.mul_self_nonneg _)

theorem normSq_eq_zero {z : Cpx F} : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hr2 := OF.mul_self_nonneg z.re
    have hi2 := OF.mul_self_nonneg z.im
    have hr0 : z.re * z.re = 0 := by
      have h1 := OF.add_le_add_left hi2 (z.re * z.re)
      rw [OF.add_zero] at h1
      exact OF.le_antisymm (by rw [← h]; exact h1) hr2
    have hi0 : z.im * z.im = 0 := by
      have h1 := OF.add_le_add_right hr2 (z.im * z.im)
      rw [OF.zero_add] at h1
      exact OF.le_antisymm (by rw [← h]; exact h1) hi2
    have hre : z.re = 0 := by rcases OF.mul_eq_zero hr0 with h | h <;> exact h
    have him : z.im = 0 := by rcases OF.mul_eq_zero hi0 with h | h <;> exact h
    exact ext hre him
  · intro h; rw [h]; change (0 : F) * 0 + 0 * 0 = 0; rw [OF.mul_zero, OF.add_zero]

theorem normSq_pos {z : Cpx F} (hz : z ≠ 0) : 0 < normSq z := by
  rw [OF.lt_iff]; exact ⟨normSq_nonneg z, fun h => hz (normSq_eq_zero.mp h.symm)⟩

theorem inv_mul_cancel {z : Cpx F} (hz : z ≠ 0) : inv z * z = 1 := by
  have hd : normSq z ≠ 0 := OF.ne_of_gt (normSq_pos hz)
  apply ext
  · change (z.re / normSq z) * z.re - ((-z.im) / normSq z) * z.im = 1
    rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv, OF.neg_mul, OF.neg_mul, OF.sub_eq_add_neg, OF.neg_neg]
    rw [OF.mul_comm (z.re * OrderedField.inv (normSq z)) z.re, ← OF.mul_assoc,
        OF.mul_comm (z.im * OrderedField.inv (normSq z)) z.im, ← OF.mul_assoc,
        ← OF.right_distrib]
    exact OF.mul_inv_cancel (normSq z) hd
  · change (z.re / normSq z) * z.im + ((-z.im) / normSq z) * z.re = 0
    rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv, OF.neg_mul, OF.neg_mul,
        OF.mul_assoc z.re (OrderedField.inv (normSq z)) z.im,
        OF.mul_comm (OrderedField.inv (normSq z)) z.im,
        ← OF.mul_assoc z.re z.im (OrderedField.inv (normSq z)),
        OF.mul_assoc z.im (OrderedField.inv (normSq z)) z.re,
        OF.mul_comm (OrderedField.inv (normSq z)) z.re,
        ← OF.mul_assoc z.im z.re (OrderedField.inv (normSq z)),
        OF.mul_comm z.im z.re, OF.add_neg_cancel]

theorem mul_inv_cancel {z : Cpx F} (hz : z ≠ 0) : z * inv z = 1 := by
  rw [mul_comm]; exact inv_mul_cancel hz

theorem mul_eq_zero {z w : Cpx F} (h : z * w = 0) : z = 0 ∨ w = 0 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    have h1 := congrArg (inv z * ·) h
    rw [← mul_assoc, inv_mul_cancel hz, one_mul, mul_zero] at h1; exact h1

theorem cnorm_nonneg (z : Cpx F) : 0 ≤ cnorm z :=
  OF.add_nonneg (OF.abs_nonneg _) (OF.abs_nonneg _)

theorem cnorm_zero : cnorm (0 : Cpx F) = 0 := by
  unfold cnorm; change OF.abs (0 : F) + OF.abs 0 = 0; rw [OF.abs_zero, OF.add_zero]

theorem cnorm_neg (z : Cpx F) : cnorm (-z) = cnorm z := by
  unfold cnorm; change OF.abs (-z.re) + OF.abs (-z.im) = OF.abs z.re + OF.abs z.im
  rw [OF.abs_neg, OF.abs_neg]

theorem cnorm_conj (z : Cpx F) : cnorm (conj z) = cnorm z := by
  unfold cnorm; change OF.abs z.re + OF.abs (-z.im) = OF.abs z.re + OF.abs z.im
  rw [OF.abs_neg]

theorem cnorm_add (z w : Cpx F) : cnorm (z + w) ≤ cnorm z + cnorm w := by
  unfold cnorm
  have h1 := OF.abs_add z.re w.re
  have h2 := OF.abs_add z.im w.im
  have h3 := OF.add_le_add h1 h2
  have hswap : ∀ a b c d : F, (a + b) + (c + d) = (a + c) + (b + d) := by
    intro a b c d
    rw [OF.add_assoc a b (c + d), ← OF.add_assoc b c d, OF.add_comm b c,
        OF.add_assoc c b d, ← OF.add_assoc a c (b + d)]
  rw [hswap] at h3; exact h3

theorem cnorm_mul (z w : Cpx F) : cnorm (z * w) ≤ cnorm z * cnorm w := by
  unfold cnorm
  change OF.abs (z.re * w.re - z.im * w.im) + OF.abs (z.re * w.im + z.im * w.re) ≤
         (OF.abs z.re + OF.abs z.im) * (OF.abs w.re + OF.abs w.im)
  have h1 : OF.abs (z.re * w.re - z.im * w.im) ≤ OF.abs z.re * OF.abs w.re + OF.abs z.im * OF.abs w.im := by
    rw [OF.sub_eq_add_neg]
    have := OF.abs_add (z.re * w.re) (-(z.im * w.im))
    rw [OF.abs_neg, OF.abs_mul, OF.abs_mul] at this; exact this
  have h2 : OF.abs (z.re * w.im + z.im * w.re) ≤ OF.abs z.re * OF.abs w.im + OF.abs z.im * OF.abs w.re := by
    have := OF.abs_add (z.re * w.im) (z.im * w.re)
    rw [OF.abs_mul, OF.abs_mul] at this; exact this
  have h3 := OF.add_le_add h1 h2
  have hswap : ∀ a b c d : F, (a + b) + (c + d) = (a + c) + (b + d) := by
    intro a b c d
    rw [OF.add_assoc a b (c + d), ← OF.add_assoc b c d, OF.add_comm b c,
        OF.add_assoc c b d, ← OF.add_assoc a c (b + d)]
  rw [hswap, ← OF.left_distrib, OF.add_comm (OF.abs z.im * OF.abs w.im), ← OF.left_distrib,
      OF.add_comm (OF.abs w.re) (OF.abs w.im), ← OF.right_distrib, OF.add_comm (OF.abs w.im)] at h3
  exact h3

theorem cnorm_smul (c : F) (z : Cpx F) : cnorm (smul c z) = OF.abs c * cnorm z := by
  unfold cnorm; change OF.abs (c * z.re) + OF.abs (c * z.im) = OF.abs c * (OF.abs z.re + OF.abs z.im)
  rw [OF.abs_mul, OF.abs_mul, OF.left_distrib]

theorem abs_re_le_cnorm (z : Cpx F) : OF.abs z.re ≤ cnorm z := by
  unfold cnorm; have := OF.add_le_add_left (OF.abs_nonneg z.im) (OF.abs z.re)
  rw [OF.add_zero] at this; exact this

theorem abs_im_le_cnorm (z : Cpx F) : OF.abs z.im ≤ cnorm z := by
  unfold cnorm; have := OF.add_le_add_right (OF.abs_nonneg z.re) (OF.abs z.im)
  rw [OF.zero_add] at this; exact this

theorem normSq_mul (z w : Cpx F) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  -- Expand both sides via elementary ring identity
  have hid : ∀ a b c d : F,
      (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
      (a * a + b * b) * (c * c + d * d) := by
    intro a b c d
    have hsq1 : ∀ x y : F, (x - y) * (x - y) = x * x + y * y - (x * y + x * y) := by
      intro x y
      rw [OF.sub_mul, OF.mul_sub, OF.mul_sub, OF.mul_comm y x]
      rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg,
          OF.neg_add, OF.neg_neg, OF.neg_add, OF.add_assoc (x * x),
          OF.add_comm (-(x * y)) (-(x * y) + y * y), OF.add_assoc (-(x * y)) (y * y),
          OF.add_comm (y * y) (-(x * y)), ← OF.add_assoc (-(x * y)) (-(x * y)),
          OF.add_comm (-(x * y) + -(x * y)) (y * y), ← OF.add_assoc (x * x)]
    have hsq2 : ∀ x y : F, (x + y) * (x + y) = x * x + y * y + (x * y + x * y) := by
      intro x y
      rw [OF.right_distrib, OF.left_distrib, OF.left_distrib, OF.mul_comm y x]
      rw [OF.add_assoc (x * x), ← OF.add_assoc (x * y) (x * y),
          OF.add_comm (x * y + x * y) (y * y), ← OF.add_assoc (x * x)]
    have hcross : (a * c) * (b * d) = (a * d) * (b * c) := by
      rw [OF.mul_assoc a c (b * d), ← OF.mul_assoc c b d, OF.mul_comm c b,
          OF.mul_assoc b c d, OF.mul_comm c d, ← OF.mul_assoc b d c,
          OF.mul_comm b d, OF.mul_assoc d b c, ← OF.mul_assoc a d (b * c)]
    rw [hsq1, hsq2, hcross, OF.sub_eq_add_neg, OF.add_assoc,
        ← OF.add_assoc (-((a * d) * (b * c) + (a * d) * (b * c))),
        OF.add_comm (-((a * d) * (b * c) + (a * d) * (b * c))) ((a * d) * (a * d) + (b * c) * (b * c)),
        OF.add_assoc ((a * d) * (a * d) + (b * c) * (b * c)), OF.neg_add_cancel, OF.add_zero]
    have h4 : ∀ p q r s : F, (p * r) * (p * r) = (p * p) * (r * r) := by
      intro p q r s
      rw [OF.mul_assoc p r (p * r), ← OF.mul_assoc r p r, OF.mul_comm r p,
          OF.mul_assoc p r r, ← OF.mul_assoc p p (r * r)]
    rw [h4 a b c d, h4 b a d c, h4 a b d c, h4 b a c d]
    rw [OF.right_distrib, OF.left_distrib, OF.left_distrib]
    have hswap : ∀ p q r s : F, (p + q) + (r + s) = (p + r) + (q + s) := by
      intro p q r s
      rw [OF.add_assoc p q (r + s), ← OF.add_assoc q r s, OF.add_comm q r,
          OF.add_assoc r q s, ← OF.add_assoc p r (q + s)]
    rw [hswap, OF.add_comm (b * b * (d * d))]
  exact hid z.re z.im w.re w.im

theorem pow_zero (z : Cpx F) : pow z 0 = 1 := rfl
theorem pow_succ (z : Cpx F) (k : Nat) : pow z (k + 1) = pow z k * z := rfl

theorem pow_add (z : Cpx F) (m n : Nat) : pow z (m + n) = pow z m * pow z n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (z : Cpx F) (m n : Nat) : pow z (m * n) = pow (pow z m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem pow_conj (z : Cpx F) (k : Nat) : conj (pow z k) = pow (conj z) k := by
  induction k with
  | zero => exact conj_one
  | succ m ih => rw [pow_succ, pow_succ, conj_mul, ih]

theorem normSq_pow (z : Cpx F) (k : Nat) (h : normSq z = 1) : normSq (pow z k) = 1 := by
  induction k with
  | zero => unfold normSq; change (1 : F) * 1 + 0 * 0 = 1; rw [OF.one_mul, OF.mul_zero, OF.add_zero]
  | succ m ih => rw [pow_succ, normSq_mul, ih, h, OF.one_mul]

theorem conj_mul_self_of_unit {z : Cpx F} (h : normSq z = 1) : conj z * z = 1 := by
  apply ext
  · change z.re * z.re - (-z.im) * z.im = 1
    rw [OF.neg_mul, OF.sub_eq_add_neg, OF.neg_neg]; exact h
  · change z.re * z.im + (-z.im) * z.re = 0
    rw [OF.neg_mul, OF.mul_comm z.im z.re, OF.add_neg_cancel]

theorem cnorm_le_two_of_normSq_one {z : Cpx F} (h : normSq z = 1) : cnorm z ≤ 1 + 1 := by
  have habs_le_one : ∀ a : F, a * a ≤ 1 → OF.abs a ≤ 1 := by
    intro a ha
    have hsq : OF.abs a * OF.abs a ≤ 1 := by rw [← OF.abs_mul, OF.abs_of_nonneg (OF.mul_self_nonneg a)]; exact ha
    apply Classical.byContradiction; intro hgt
    have h1 : 1 < OF.abs a := OF.lt_of_not_le hgt
    have h2 : 1 * 1 < OF.abs a * OF.abs a :=
      OF.lt_trans (OF.mul_lt_mul_of_pos_right h1 OF.zero_lt_one)
                  (OF.mul_lt_mul_of_pos_left h1 (OF.lt_trans OF.zero_lt_one h1))
    rw [OF.one_mul] at h2
    exact OF.not_le_of_gt h2 hsq
  have hr : z.re * z.re ≤ 1 := by
    rw [← h]; have := OF.add_le_add_left (OF.mul_self_nonneg z.im) (z.re * z.re)
    rw [OF.add_zero] at this; exact this
  have hi : z.im * z.im ≤ 1 := by
    rw [← h]; have := OF.add_le_add_right (OF.mul_self_nonneg z.re) (z.im * z.im)
    rw [OF.zero_add] at this; exact this
  exact OF.add_le_add (habs_le_one z.re hr) (habs_le_one z.im hi)

-- Primitive n-th root of unity in Cpx F
structure PrimRoot (F : Type) [OrderedField F] (n : Nat) (ω : Cpx F) : Prop where
  hn : 0 < n
  unit : normSq ω = 1
  pow_n : pow ω n = 1
  prim : ∀ k : Nat, 0 < k → k < n → pow ω k ≠ 1

theorem primRoot_pow_mod {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) (k : Nat) :
    pow ω (k % n) = pow ω k := by
  have h1pow : ∀ m : Nat, pow (1 : Cpx F) m = 1 := by
    intro m; induction m with
    | zero => rfl
    | succ r ih => rw [pow_succ, ih, one_mul]
  have hdiv : n * (k / n) + k % n = k := Nat.div_add_mod k n
  calc pow ω (k % n) = 1 * pow ω (k % n) := (one_mul _).symm
    _ = pow (1 : Cpx F) (k / n) * pow ω (k % n) := by rw [h1pow]
    _ = pow (pow ω n) (k / n) * pow ω (k % n) := by rw [hω.pow_n]
    _ = pow ω (n * (k / n)) * pow ω (k % n) := by rw [pow_mul]
    _ = pow ω (n * (k / n) + k % n) := (pow_add ω _ _).symm
    _ = pow ω k := by rw [hdiv]

theorem primRoot_conj_eq_pow {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) (k : Nat) :
    conj (pow ω k) = pow ω ((n - k % n) % n) := by
  have hmul : pow ω k * pow ω ((n - k % n) % n) = 1 := by
    rw [← primRoot_pow_mod hω k, ← pow_add]
    have hlt : k % n < n := Nat.mod_lt k hω.hn
    by_cases hk0 : k % n = 0
    · rw [hk0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; rfl
    · have hsub_lt : n - k % n < n := Nat.sub_lt hω.hn (Nat.pos_of_ne_zero hk0)
      rw [Nat.mod_eq_of_lt hsub_lt, Nat.add_sub_of_le (Nat.le_of_lt hlt), hω.pow_n]
  have h2 := congrArg (conj (pow ω k) * ·) hmul
  rw [mul_one, ← mul_assoc, conj_mul_self_of_unit (normSq_pow ω k hω.unit), one_mul] at h2
  exact h2.symm

-- Finite sum in Cpx F
theorem finSum_re {n : Nat} (f : Fin n → Cpx F) :
    (OF.finSum f).re = OF.finSum (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (OF.finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k)).re =
           OF.finSum (fun i : Fin k => (f i.castSucc).re) + (f (Fin.last k)).re
    change (OF.finSum (fun i : Fin k => f i.castSucc)).re + (f (Fin.last k)).re = _
    rw [ih (fun i => f i.castSucc)]

theorem finSum_im {n : Nat} (f : Fin n → Cpx F) :
    (OF.finSum f).im = OF.finSum (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (OF.finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k)).im =
           OF.finSum (fun i : Fin k => (f i.castSucc).im) + (f (Fin.last k)).im
    change (OF.finSum (fun i : Fin k => f i.castSucc)).im + (f (Fin.last k)).im = _
    rw [ih (fun i => f i.castSucc)]

theorem finSum_zero (n : Nat) : OF.finSum (fun _ : Fin n => (0 : Cpx F)) = 0 :=
  ext (by rw [finSum_re]; exact OF.finSum_zero n) (by rw [finSum_im]; exact OF.finSum_zero n)

theorem finSum_add {n : Nat} (f g : Fin n → Cpx F) :
    OF.finSum (fun i => f i + g i) = OF.finSum f + OF.finSum g :=
  ext (by rw [finSum_re]; change OF.finSum (fun i => (f i).re + (g i).re) = (OF.finSum f).re + (OF.finSum g).re
          rw [OF.finSum_add, finSum_re, finSum_re])
      (by rw [finSum_im]; change OF.finSum (fun i => (f i).im + (g i).im) = (OF.finSum f).im + (OF.finSum g).im
          rw [OF.finSum_add, finSum_im, finSum_im])

theorem finSum_mul_left {n : Nat} (c : Cpx F) (f : Fin n → Cpx F) :
    OF.finSum (fun i => c * f i) = c * OF.finSum f := by
  induction n with
  | zero => change (0 : Cpx F) = c * 0; exact (mul_zero c).symm
  | succ k ih =>
    change OF.finSum (fun i : Fin k => c * f i.castSucc) + c * f (Fin.last k) =
           c * (OF.finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k))
    rw [ih (fun i => f i.castSucc), left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → Cpx F) (c : Cpx F) :
    OF.finSum (fun i => f i * c) = OF.finSum f * c := by
  induction n with
  | zero => change (0 : Cpx F) = 0 * c; exact (zero_mul c).symm
  | succ k ih =>
    change OF.finSum (fun i : Fin k => f i.castSucc * c) + f (Fin.last k) * c =
           (OF.finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k)) * c
    rw [ih (fun i => f i.castSucc), right_distrib]

theorem finSum_conj {n : Nat} (f : Fin n → Cpx F) :
    conj (OF.finSum f) = OF.finSum (fun i => conj (f i)) :=
  ext (by change (OF.finSum f).re = (OF.finSum (fun i => conj (f i))).re
          rw [finSum_re, finSum_re]; rfl)
      (by change -(OF.finSum f).im = (OF.finSum (fun i => conj (f i))).im
          rw [finSum_im, finSum_im]; exact (OF.finSum_neg _).symm)

theorem finSum_congr {n : Nat} {f g : Fin n → Cpx F} (h : ∀ i, f i = g i) :
    OF.finSum f = OF.finSum g :=
  ext (by rw [finSum_re, finSum_re]; exact OF.finSum_congr (fun i => congrArg Cpx.re (h i)))
      (by rw [finSum_im, finSum_im]; exact OF.finSum_congr (fun i => congrArg Cpx.im (h i)))

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → Cpx F) :
    OF.finSum (fun i => OF.finSum (fun j => f i j)) =
    OF.finSum (fun j => OF.finSum (fun i => f i j)) := by
  apply ext
  · rw [finSum_re, finSum_re]
    have h1 : ∀ i, (OF.finSum (fun j => f i j)).re = OF.finSum (fun j => (f i j).re) := fun i => finSum_re _
    have h2 : ∀ j, (OF.finSum (fun i => f i j)).re = OF.finSum (fun i => (f i j).re) := fun j => finSum_re _
    rw [OF.finSum_congr h1, OF.finSum_congr h2]; exact OF.finSum_swap _
  · rw [finSum_im, finSum_im]
    have h1 : ∀ i, (OF.finSum (fun j => f i j)).im = OF.finSum (fun j => (f i j).im) := fun i => finSum_im _
    have h2 : ∀ j, (OF.finSum (fun i => f i j)).im = OF.finSum (fun i => (f i j).im) := fun j => finSum_im _
    rw [OF.finSum_congr h1, OF.finSum_congr h2]; exact OF.finSum_swap _

-- Orthogonality of roots of unity
theorem primRoot_sum_pow {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) (m : Nat) :
    OF.finSum (fun k : Fin n => pow ω (m * k.val)) =
    if m % n = 0 then ofF (OF.ofNat n) else 0 := by
  by_cases hm : m % n = 0
  · split
    · have hterm : ∀ k : Fin n, pow ω (m * k.val) = 1 := by
        intro k
        rw [← primRoot_pow_mod hω (m * k.val)]
        have hmod : (m * k.val) % n = 0 := by
          rw [Nat.mul_mod, hm, Nat.zero_mul, Nat.zero_mod]
        rw [hmod]; rfl
      rw [finSum_congr hterm]
      apply ext
      · rw [finSum_re]
        have h1 := OF.finSum_const (F := F) n 1
        rw [OF.mul_one] at h1; exact h1
      · rw [finSum_im]; exact OF.finSum_zero n
    · exact absurd hm ‹_›
  · split
    · exact absurd ‹_› hm
    · let S := OF.finSum (fun k : Fin n => pow ω (m * k.val))
      let r := pow ω m
      have hr_ne : r ≠ 1 := by
        intro h1
        change pow ω m = 1 at h1
        rw [← primRoot_pow_mod hω m] at h1
        exact hω.prim (m % n) (Nat.pos_of_ne_zero hm) (Nat.mod_lt m hω.hn) h1
      have hshift : r * S = S := by
        rw [← finSum_mul_left]
        have hstep : ∀ k : Fin n, r * pow ω (m * k.val) = pow ω (m * ((k.val + 1) % n)) := by
          intro k
          change pow ω m * pow ω (m * k.val) = _
          rw [← pow_add, Nat.add_comm m (m * k.val), ← Nat.mul_succ,
              ← primRoot_pow_mod hω (m * (k.val + 1)),
              ← primRoot_pow_mod hω (m * ((k.val + 1) % n))]
          have : (m * (k.val + 1)) % n = (m * ((k.val + 1) % n)) % n := by
            rw [Nat.mul_mod m (k.val + 1) n, Nat.mul_mod m ((k.val + 1) % n) n, Nat.mod_mod]
          rw [this]
        rw [finSum_congr hstep]
        -- Cyclic shift invariance of finSum over Fin n (n > 0)
        cases n with
        | zero => exact absurd hω.hn (Nat.lt_irrefl 0)
        | succ d =>
          have hcyc : ∀ (g : Fin (d + 1) → Cpx F),
              OF.finSum (fun k : Fin (d + 1) => g ⟨(k.val + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩) =
              OF.finSum g := by
            intro g
            have hrec : ∀ (j : Nat) (hj : j ≤ d),
                OF.finSum (fun k : Fin j => g ⟨k.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ k.isLt) (Nat.succ_le_succ hj)⟩) +
                g ⟨0, Nat.succ_pos d⟩ =
                OF.finSum (fun k : Fin (j + 1) => g ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hj)⟩) := by
              intro j
              induction j with
              | zero =>
                intro hj
                change (0 : Cpx F) + g ⟨0, Nat.succ_pos d⟩ = 0 + g ⟨0, Nat.succ_pos d⟩
                rfl
              | succ r ihr =>
                intro hj
                have hrle : r ≤ d := Nat.le_of_succ_le hj
                change (OF.finSum (fun k : Fin r => g ⟨k.val + 1, _⟩) + g ⟨r + 1, _⟩) + g ⟨0, Nat.succ_pos d⟩ =
                       OF.finSum (fun k : Fin (r + 1) => g ⟨k.val, _⟩) + g ⟨r + 1, _⟩
                rw [add_assoc, add_comm (g ⟨r + 1, _⟩) (g ⟨0, Nat.succ_pos d⟩), ← add_assoc, ihr hrle]
            have hmain := hrec d (Nat.le_refl d)
            have hL : OF.finSum (fun k : Fin (d + 1) => g ⟨(k.val + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩) =
                      OF.finSum (fun k : Fin d => g ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) + g ⟨0, Nat.succ_pos d⟩ := by
              change OF.finSum (fun k : Fin d => g ⟨(k.val + 1) % (d + 1), _⟩) + g ⟨(d + 1) % (d + 1), _⟩ = _
              congr 1
              · apply finSum_congr; intro k
                have hlt : k.val + 1 < d + 1 := Nat.succ_lt_succ k.isLt
                have hmod : (k.val + 1) % (d + 1) = k.val + 1 := Nat.mod_eq_of_lt hlt
                exact congrArg g (Fin.ext hmod)
              · exact congrArg g (Fin.ext (Nat.mod_self (d + 1)))
            rw [hL, hmain]
          exact hcyc (fun k => pow ω (m * k.val))
      have h0 : (r - 1) * S = 0 := by
        rw [sub_eq_add_neg, right_distrib, neg_mul, one_mul, hshift, add_neg_cancel]
      rcases mul_eq_zero h0 with h1 | h2
      · exfalso
        have : r = 1 := by
          have := congrArg (· + (1 : Cpx F)) h1
          rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
          exact this
        exact hr_ne this
      · exact h2

-- ============================================================
-- Section 2.2: Complex Curve Derivative and Complex Exponential
-- ============================================================

def HasCpxDerivAt (g : F → Cpx F) (L : Cpx F) (t₀ : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ h : F, OF.abs h < δ → cnorm (g (t₀ + h) - g t₀ - smul h L) ≤ ε * OF.abs h

theorem hasCpxDerivAt_iff_comp {g : F → Cpx F} {L : Cpx F} {t₀ : F} :
    HasCpxDerivAt g L t₀ ↔
    OF.HasScalarDerivAt (fun t => (g t).re) L.re t₀ ∧
    OF.HasScalarDerivAt (fun t => (g t).im) L.im t₀ := by
  constructor
  · intro hg
    constructor
    · intro ε hε
      obtain ⟨δ, hδ, H⟩ := hg ε hε
      refine ⟨δ, hδ, fun h hh => ?_⟩
      have hb := H h hh
      have hre := abs_re_le_cnorm (g (t₀ + h) - g t₀ - smul h L)
      have heq : (g (t₀ + h) - g t₀ - smul h L).re = (g (t₀ + h)).re - (g t₀).re - L.re * h := by
        change (g (t₀ + h)).re - (g t₀).re - h * L.re = _
        rw [OF.mul_comm h L.re]
      rw [heq] at hre
      exact OF.le_trans hre hb
    · intro ε hε
      obtain ⟨δ, hδ, H⟩ := hg ε hε
      refine ⟨δ, hδ, fun h hh => ?_⟩
      have hb := H h hh
      have him := abs_im_le_cnorm (g (t₀ + h) - g t₀ - smul h L)
      have heq : (g (t₀ + h) - g t₀ - smul h L).im = (g (t₀ + h)).im - (g t₀).im - L.im * h := by
        change (g (t₀ + h)).im - (g t₀).im - h * L.im = _
        rw [OF.mul_comm h L.im]
      rw [heq] at him
      exact OF.le_trans him hb
  · rintro ⟨hre, him⟩ ε hε
    obtain ⟨δ₁, hδ₁, H1⟩ := hre (ε / (1 + 1)) (OF.half_pos hε)
    obtain ⟨δ₂, hδ₂, H2⟩ := him (ε / (1 + 1)) (OF.half_pos hε)
    refine ⟨OF.fmin δ₁ δ₂, OF.fmin_pos hδ₁ hδ₂, fun h hh => ?_⟩
    have b1 := H1 h (OF.lt_of_lt_of_le hh (OF.fmin_le_left δ₁ δ₂))
    have b2 := H2 h (OF.lt_of_lt_of_le hh (OF.fmin_le_right δ₁ δ₂))
    unfold cnorm
    change OF.abs ((g (t₀ + h)).re - (g t₀).re - h * L.re) +
           OF.abs ((g (t₀ + h)).im - (g t₀).im - h * L.im) ≤ ε * OF.abs h
    rw [OF.mul_comm h L.re, OF.mul_comm h L.im]
    have hsum := OF.add_le_add b1 b2
    rw [← OF.right_distrib, OF.half_add_half] at hsum; exact hsum

end CpxAlg

section CpxExp

variable {F : Type} [RealExpTrigField F]

def cexp (z : Cpx F) : Cpx F :=
  ⟨OF.rexp z.re * OF.rcos z.im, OF.rexp z.re * OF.rsin z.im⟩

theorem cexp_zero : cexp (0 : Cpx F) = 1 :=
  ext (by change OF.rexp (0 : F) * OF.rcos 0 = 1; rw [OF.rexp_zero, OF.rcos_zero, OF.one_mul])
      (by change OF.rexp (0 : F) * OF.rsin 0 = 0; rw [OF.rexp_zero, OF.rsin_zero, OF.mul_zero])

theorem cexp_add (z w : Cpx F) : cexp (z + w) = cexp z * cexp w := by
  apply ext
  · change OF.rexp (z.re + w.re) * OF.rcos (z.im + w.im) =
           (OF.rexp z.re * OF.rcos z.im) * (OF.rexp w.re * OF.rcos w.im) -
           (OF.rexp z.re * OF.rsin z.im) * (OF.rexp w.re * OF.rsin w.im)
    rw [OF.rexp_add, OF.rcos_add, OF.mul_sub]
    have h4 : ∀ a b c d : F, (a * b) * (c * d) = (a * c) * (b * d) := by
      intro a b c d
      rw [OF.mul_assoc a b (c * d), ← OF.mul_assoc b c d, OF.mul_comm b c,
          OF.mul_assoc c b d, ← OF.mul_assoc a c (b * d)]
    rw [h4 (OF.rexp z.re) (OF.rexp w.re) (OF.rcos z.im) (OF.rcos w.im),
        h4 (OF.rexp z.re) (OF.rexp w.re) (OF.rsin z.im) (OF.rsin w.im)]
  · change OF.rexp (z.re + w.re) * OF.rsin (z.im + w.im) =
           (OF.rexp z.re * OF.rcos z.im) * (OF.rexp w.re * OF.rsin w.im) +
           (OF.rexp z.re * OF.rsin z.im) * (OF.rexp w.re * OF.rcos w.im)
    rw [OF.rexp_add, OF.rsin_add, OF.left_distrib]
    have h4 : ∀ a b c d : F, (a * b) * (c * d) = (a * c) * (b * d) := by
      intro a b c d
      rw [OF.mul_assoc a b (c * d), ← OF.mul_assoc b c d, OF.mul_comm b c,
          OF.mul_assoc c b d, ← OF.mul_assoc a c (b * d)]
    rw [h4 (OF.rexp z.re) (OF.rexp w.re) (OF.rsin z.im) (OF.rcos w.im),
        h4 (OF.rexp z.re) (OF.rexp w.re) (OF.rcos z.im) (OF.rsin w.im),
        OF.add_comm]

theorem cexp_neg_mul (z : Cpx F) : cexp (-z) * cexp z = 1 := by
  rw [← cexp_add, neg_add_cancel, cexp_zero]

theorem cexp_ne_zero (z : Cpx F) : cexp z ≠ 0 := by
  intro h
  have h1 := cexp_neg_mul z
  rw [h, mul_zero] at h1
  have hre : (0 : F) = 1 := congrArg Cpx.re h1
  exact OrderedField.zero_ne_one hre

theorem cexp_line_deriv (a : Cpx F) (t : F) :
    HasCpxDerivAt (fun s => cexp (smul s a)) (a * cexp (smul t a)) t := by
  rw [hasCpxDerivAt_iff_comp]
  have he : OF.HasScalarDerivAt (fun s => OF.rexp (s * a.re)) (a.re * OF.rexp (t * a.re)) t := by
    have h1 := OF.hasScalarDerivAt_comp_linear a.re 0 t (OF.rexp_deriv (a.re * t + 0))
    have hfun : (fun s : F => OF.rexp (a.re * s + 0)) = (fun s => OF.rexp (s * a.re)) := by
      funext s; rw [OF.add_zero, OF.mul_comm]
    rw [hfun, OF.add_zero, OF.mul_comm a.re t] at h1; exact h1
  have hc : OF.HasScalarDerivAt (fun s => OF.rcos (s * a.im)) (-(a.im * OF.rsin (t * a.im))) t := by
    have h1 := OF.hasScalarDerivAt_comp_linear a.im 0 t (OF.rcos_deriv (a.im * t + 0))
    have hfun : (fun s : F => OF.rcos (a.im * s + 0)) = (fun s => OF.rcos (s * a.im)) := by
      funext s; rw [OF.add_zero, OF.mul_comm]
    rw [hfun, OF.add_zero, OF.mul_comm a.im t, OF.mul_neg] at h1; exact h1
  have hs : OF.HasScalarDerivAt (fun s => OF.rsin (s * a.im)) (a.im * OF.rcos (t * a.im)) t := by
    have h1 := OF.hasScalarDerivAt_comp_linear a.im 0 t (OF.rsin_deriv (a.im * t + 0))
    have hfun : (fun s : F => OF.rsin (a.im * s + 0)) = (fun s => OF.rsin (s * a.im)) := by
      funext s; rw [OF.add_zero, OF.mul_comm]
    rw [hfun, OF.add_zero, OF.mul_comm a.im t] at h1; exact h1
  constructor
  · have hp := OF.hasScalarDerivAt_mul he hc
    have hl : (a.re * OF.rexp (t * a.re)) * OF.rcos (t * a.im) +
              OF.rexp (t * a.re) * (-(a.im * OF.rsin (t * a.im))) =
              (a * cexp (smul t a)).re := by
      change (a.re * OF.rexp (t * a.re)) * OF.rcos (t * a.im) +
             OF.rexp (t * a.re) * (-(a.im * OF.rsin (t * a.im))) =
             a.re * (OF.rexp (t * a.re) * OF.rcos (t * a.im)) -
             a.im * (OF.rexp (t * a.re) * OF.rsin (t * a.im))
      rw [OF.mul_assoc, OF.mul_neg, ← OF.mul_assoc (OF.rexp (t * a.re)) a.im,
          OF.mul_comm (OF.rexp (t * a.re)) a.im, OF.mul_assoc a.im, OF.sub_eq_add_neg]
    rw [hl] at hp; exact hp
  · have hp := OF.hasScalarDerivAt_mul he hs
    have hl : (a.re * OF.rexp (t * a.re)) * OF.rsin (t * a.im) +
              OF.rexp (t * a.re) * (a.im * OF.rcos (t * a.im)) =
              (a * cexp (smul t a)).im := by
      change (a.re * OF.rexp (t * a.re)) * OF.rsin (t * a.im) +
             OF.rexp (t * a.re) * (a.im * OF.rcos (t * a.im)) =
             a.re * (OF.rexp (t * a.re) * OF.rsin (t * a.im)) +
             a.im * (OF.rexp (t * a.re) * OF.rcos (t * a.im))
      rw [OF.mul_assoc, ← OF.mul_assoc (OF.rexp (t * a.re)) a.im,
          OF.mul_comm (OF.rexp (t * a.re)) a.im, OF.mul_assoc a.im]
    rw [hl] at hp; exact hp

theorem cpx_zero_deriv_const {g : F → Cpx F} (hg : ∀ t, HasCpxDerivAt g 0 t) (t₀ t₁ : F) :
    g t₁ = g t₀ := by
  apply ext
  · exact OF.zero_deriv_const (fun t => (hasCpxDerivAt_iff_comp.mp (hg t)).1) t₀ t₁
  · exact OF.zero_deriv_const (fun t => (hasCpxDerivAt_iff_comp.mp (hg t)).2) t₀ t₁

end CpxExp

end Cpx

-- ============================================================
-- Section 3: n-Cyclic Refined Neutrosophic Real Algebra & Wedderburn-Fourier Isomorphism
-- ============================================================

namespace OF

def finMax {F : Type} [OrderedField F] : {m : Nat} → (Fin m → F) → F
  | 0, _ => 0
  | _ + 1, f => fmax (finMax (fun i => f i.castSucc)) (f (Fin.last _))

theorem finMax_nonneg {F : Type} [OrderedField F] {m : Nat} (f : Fin m → F) :
    0 ≤ finMax f := by
  induction m with
  | zero => exact le_refl 0
  | succ k ih =>
    unfold finMax
    exact le_trans (ih (fun i => f i.castSucc)) (le_fmax_left _ _)

theorem le_finMax {F : Type} [OrderedField F] {m : Nat} (f : Fin m → F) (i : Fin m) :
    f i ≤ finMax f := by
  induction m with
  | zero => exact i.elim0
  | succ k ih =>
    unfold finMax
    by_cases hi : i = Fin.last k
    · subst hi; exact le_fmax_right _ _
    · have hlt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
      let i' : Fin k := ⟨i.val, hlt⟩
      have hcast : i'.castSucc = i := Fin.ext rfl
      rw [← hcast]
      exact le_trans (ih (fun j => f j.castSucc) i') (le_fmax_left _ _)

theorem finMax_le {F : Type} [OrderedField F] {m : Nat} {f : Fin m → F} {B : F}
    (hB : 0 ≤ B) (h : ∀ i, f i ≤ B) : finMax f ≤ B := by
  induction m with
  | zero => exact hB
  | succ k ih =>
    unfold finMax
    exact fmax_le (ih (fun i => h i.castSucc)) (h (Fin.last k))

end OF

structure CyclicRing (F : Type) (n : Nat) where
  a₀ : F
  coeff : Fin n → F

namespace CyclicRing

theorem ext {F : Type} {n : Nat} {x y : CyclicRing F n}
    (h0 : x.a₀ = y.a₀) (hc : ∀ k, x.coeff k = y.coeff k) : x = y := by
  cases x; cases y; simp only at h0 hc; subst h0
  congr 1; funext k; exact hc k

section Alg

variable {F : Type} [OrderedField F] {n : Nat}

def zero : CyclicRing F n := ⟨0, fun _ => 0⟩
def one : CyclicRing F n := ⟨1, fun _ => 0⟩
def add (x y : CyclicRing F n) : CyclicRing F n := ⟨x.a₀ + y.a₀, fun k => x.coeff k + y.coeff k⟩
def neg (x : CyclicRing F n) : CyclicRing F n := ⟨-x.a₀, fun k => -x.coeff k⟩
def sub (x y : CyclicRing F n) : CyclicRing F n := ⟨x.a₀ - y.a₀, fun k => x.coeff k - y.coeff k⟩
def smul (c : F) (x : CyclicRing F n) : CyclicRing F n := ⟨c * x.a₀, fun k => c * x.coeff k⟩

def mul (x y : CyclicRing F n) : CyclicRing F n :=
  ⟨x.a₀ * y.a₀, fun k =>
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    x.a₀ * y.coeff k + y.a₀ * x.coeff k +
    OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hn⟩)⟩

def star (x : CyclicRing F n) : CyclicRing F n :=
  ⟨x.a₀, fun k =>
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    x.coeff ⟨(n - k.val) % n, Nat.mod_lt _ hn⟩⟩

def coeffNorm (x : CyclicRing F n) : F :=
  OF.abs x.a₀ + OF.finSum (fun k => OF.abs (x.coeff k))

def basisI (k : Fin n) : CyclicRing F n :=
  ⟨0, fun j => if j = k then 1 else 0⟩

instance : Zero (CyclicRing F n) := ⟨zero⟩
instance : One (CyclicRing F n) := ⟨one⟩
instance : Add (CyclicRing F n) := ⟨add⟩
instance : Neg (CyclicRing F n) := ⟨neg⟩
instance : Sub (CyclicRing F n) := ⟨sub⟩
instance : Mul (CyclicRing F n) := ⟨mul⟩

theorem add_assoc (a b c : CyclicRing F n) : (a + b) + c = a + (b + c) :=
  ext (OF.add_assoc _ _ _) (fun _ => OF.add_assoc _ _ _)

theorem add_comm (a b : CyclicRing F n) : a + b = b + a :=
  ext (OF.add_comm _ _) (fun _ => OF.add_comm _ _)

theorem zero_add (a : CyclicRing F n) : 0 + a = a :=
  ext (OF.zero_add _) (fun _ => OF.zero_add _)

theorem add_zero (a : CyclicRing F n) : a + 0 = a :=
  ext (OF.add_zero _) (fun _ => OF.add_zero _)

theorem neg_add_cancel (a : CyclicRing F n) : (-a) + a = 0 :=
  ext (OF.neg_add_cancel _) (fun _ => OF.neg_add_cancel _)

theorem add_neg_cancel (a : CyclicRing F n) : a + (-a) = 0 :=
  ext (OF.add_neg_cancel _) (fun _ => OF.add_neg_cancel _)

theorem sub_eq_add_neg (a b : CyclicRing F n) : a - b = a + (-b) := rfl

theorem sub_self (a : CyclicRing F n) : a - a = 0 := add_neg_cancel a

theorem smul_zero (c : F) : smul c (0 : CyclicRing F n) = 0 :=
  ext (OF.mul_zero c) (fun _ => OF.mul_zero c)

theorem zero_smul (x : CyclicRing F n) : smul (0 : F) x = 0 :=
  ext (OF.zero_mul _) (fun _ => OF.zero_mul _)

theorem one_smul (x : CyclicRing F n) : smul (1 : F) x = x :=
  ext (OF.one_mul _) (fun _ => OF.one_mul _)

theorem smul_add (c : F) (x y : CyclicRing F n) : smul c (x + y) = smul c x + smul c y :=
  ext (OF.left_distrib _ _ _) (fun _ => OF.left_distrib _ _ _)

theorem add_smul (a b : F) (x : CyclicRing F n) : smul (a + b) x = smul a x + smul b x :=
  ext (OF.right_distrib _ _ _) (fun _ => OF.right_distrib _ _ _)

theorem smul_smul (a b : F) (x : CyclicRing F n) : smul a (smul b x) = smul (a * b) x :=
  ext (OF.mul_assoc _ _ _).symm (fun _ => (OF.mul_assoc _ _ _).symm)

theorem coeffNorm_nonneg (x : CyclicRing F n) : 0 ≤ coeffNorm x :=
  OF.add_nonneg (OF.abs_nonneg _) (OF.finSum_nonneg (fun _ => OF.abs_nonneg _))

theorem coeffNorm_zero : coeffNorm (0 : CyclicRing F n) = 0 := by
  unfold coeffNorm
  change OF.abs (0 : F) + OF.finSum (fun _ : Fin n => OF.abs (0 : F)) = 0
  have h0 : OF.finSum (fun _ : Fin n => OF.abs (0 : F)) = 0 := by
    calc OF.finSum (fun _ : Fin n => OF.abs (0 : F))
        = OF.finSum (fun _ : Fin n => (0 : F)) := OF.finSum_congr (fun _ => OF.abs_zero)
      _ = 0 := OF.finSum_zero n
  rw [h0, OF.abs_zero, OF.add_zero]

theorem coeffNorm_neg (x : CyclicRing F n) : coeffNorm (-x) = coeffNorm x := by
  unfold coeffNorm
  change OF.abs (-x.a₀) + OF.finSum (fun k => OF.abs (-x.coeff k)) = _
  rw [OF.abs_neg]
  congr 1; exact OF.finSum_congr (fun _ => OF.abs_neg _)

theorem coeffNorm_add (x y : CyclicRing F n) : coeffNorm (x + y) ≤ coeffNorm x + coeffNorm y := by
  unfold coeffNorm
  have h1 := OF.abs_add x.a₀ y.a₀
  have h2 : OF.finSum (fun k => OF.abs (x.coeff k + y.coeff k)) ≤
            OF.finSum (fun k => OF.abs (x.coeff k)) + OF.finSum (fun k => OF.abs (y.coeff k)) := by
    rw [← OF.finSum_add]; exact OF.finSum_le (fun k => OF.abs_add _ _)
  have h3 := OF.add_le_add h1 h2
  have hswap : ∀ a b c d : F, (a + b) + (c + d) = (a + c) + (b + d) := by
    intro a b c d
    rw [OF.add_assoc a b (c + d), ← OF.add_assoc b c d, OF.add_comm b c,
        OF.add_assoc c b d, ← OF.add_assoc a c (b + d)]
  rw [hswap] at h3; exact h3

theorem coeffNorm_smul (c : F) (x : CyclicRing F n) : coeffNorm (smul c x) = OF.abs c * coeffNorm x := by
  unfold coeffNorm
  change OF.abs (c * x.a₀) + OF.finSum (fun k => OF.abs (c * x.coeff k)) =
         OF.abs c * (OF.abs x.a₀ + OF.finSum (fun k => OF.abs (x.coeff k)))
  rw [OF.abs_mul, OF.left_distrib]
  congr 1
  calc OF.finSum (fun k => OF.abs (c * x.coeff k))
      = OF.finSum (fun k => OF.abs c * OF.abs (x.coeff k)) := OF.finSum_congr (fun _ => OF.abs_mul _ _)
    _ = OF.abs c * OF.finSum (fun k => OF.abs (x.coeff k)) := OF.finSum_mul_left _ _

theorem coeffNorm_eq_zero {x : CyclicRing F n} : coeffNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0nn := OF.abs_nonneg x.a₀
    have hsnn : 0 ≤ OF.finSum (fun k => OF.abs (x.coeff k)) :=
      OF.finSum_nonneg (fun _ => OF.abs_nonneg _)
    have ha0 : OF.abs x.a₀ = 0 := by
      have h1 := OF.add_le_add_left hsnn (OF.abs x.a₀); rw [OF.add_zero] at h1
      exact OF.le_antisymm (by rw [← h]; exact h1) h0nn
    have hsum0 : OF.finSum (fun k => OF.abs (x.coeff k)) = 0 := by
      have h1 := OF.add_le_add_right h0nn (OF.finSum (fun k => OF.abs (x.coeff k))); rw [OF.zero_add] at h1
      exact OF.le_antisymm (by rw [← h]; exact h1) hsnn
    apply ext (OF.abs_eq_zero.mp ha0)
    intro k
    have hkle : OF.abs (x.coeff k) ≤ OF.finSum (fun j => OF.abs (x.coeff j)) := by
      have hsingle := OF.finSum_single k (OF.abs (x.coeff k))
      rw [← hsingle]
      apply OF.finSum_le; intro j
      split
      · rename_i hj; rw [hj]; exact OF.le_refl _
      · exact OF.abs_nonneg _
    rw [hsum0] at hkle
    exact OF.abs_eq_zero.mp (OF.le_antisymm hkle (OF.abs_nonneg _))
  · intro h; rw [h]; exact coeffNorm_zero

omit [OrderedField F] in
theorem star_le2 (hn : n ≤ 2) (x : CyclicRing F n) : star x = x := by
  apply ext
  · rfl
  · intro k
    unfold star
    dsimp only
    congr 1; apply Fin.ext; dsimp only
    have hk := k.isLt
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · rw [hk0, Nat.sub_zero, Nat.mod_self]
    · have hn2 : n = 2 := by omega
      have hk1 : k.val = 1 := by omega
      rw [hk1]
      have : (n - 1) % n = 1 := by
        have h1 : n - 1 = 1 := by omega
        rw [h1]; exact Nat.mod_eq_of_lt (by omega)
      exact this

-- Fourier character
def char (ω : Cpx F) (m : Nat) (x : CyclicRing F n) : Cpx F :=
  Cpx.ofF x.a₀ + OF.finSum (fun k : Fin n => Cpx.smul (x.coeff k) (Cpx.pow ω (m * k.val)))

theorem char_zero_val (ω : Cpx F) (m : Nat) : char ω m (0 : CyclicRing F n) = 0 := by
  unfold char
  have h0 : OF.finSum (fun k : Fin n => Cpx.smul (0 : F) (Cpx.pow ω (m * k.val))) = 0 := by
    calc OF.finSum (fun k : Fin n => Cpx.smul (0 : F) (Cpx.pow ω (m * k.val)))
        = OF.finSum (fun _ : Fin n => (0 : Cpx F)) := Cpx.finSum_congr (fun _ =>
            Cpx.ext (OF.zero_mul _) (OF.zero_mul _))
      _ = 0 := Cpx.finSum_zero n
  change Cpx.ofF (0 : F) + OF.finSum (fun k : Fin n => Cpx.smul (0 : F) (Cpx.pow ω (m * k.val))) = 0
  rw [h0, Cpx.add_zero]; rfl

theorem char_one_val (ω : Cpx F) (m : Nat) : char ω m (1 : CyclicRing F n) = 1 := by
  unfold char
  have h0 : OF.finSum (fun k : Fin n => Cpx.smul (0 : F) (Cpx.pow ω (m * k.val))) = 0 := by
    calc OF.finSum (fun k : Fin n => Cpx.smul (0 : F) (Cpx.pow ω (m * k.val)))
        = OF.finSum (fun _ : Fin n => (0 : Cpx F)) := Cpx.finSum_congr (fun _ =>
            Cpx.ext (OF.zero_mul _) (OF.zero_mul _))
      _ = 0 := Cpx.finSum_zero n
  change Cpx.ofF (1 : F) + OF.finSum (fun k : Fin n => Cpx.smul (0 : F) (Cpx.pow ω (m * k.val))) = 1
  rw [h0, Cpx.add_zero]; rfl

theorem char_add (ω : Cpx F) (m : Nat) (x y : CyclicRing F n) :
    char ω m (x + y) = char ω m x + char ω m y := by
  unfold char
  have h1 : Cpx.ofF (x.a₀ + y.a₀) = Cpx.ofF x.a₀ + Cpx.ofF y.a₀ :=
    Cpx.ext rfl (OF.add_zero 0).symm
  have h2 : OF.finSum (fun k : Fin n => Cpx.smul (x.coeff k + y.coeff k) (Cpx.pow ω (m * k.val))) =
            OF.finSum (fun k : Fin n => Cpx.smul (x.coeff k) (Cpx.pow ω (m * k.val))) +
            OF.finSum (fun k : Fin n => Cpx.smul (y.coeff k) (Cpx.pow ω (m * k.val))) := by
    rw [← Cpx.finSum_add]
    exact Cpx.finSum_congr (fun k => Cpx.ext (OF.right_distrib _ _ _) (OF.right_distrib _ _ _))
  change Cpx.ofF (x.a₀ + y.a₀) +
         OF.finSum (fun k : Fin n => Cpx.smul (x.coeff k + y.coeff k) (Cpx.pow ω (m * k.val))) = _
  rw [h1, h2]
  rw [Cpx.add_assoc, ← Cpx.add_assoc (Cpx.ofF y.a₀), Cpx.add_comm (Cpx.ofF y.a₀),
      Cpx.add_assoc _ (Cpx.ofF y.a₀), ← Cpx.add_assoc]

theorem char_neg (ω : Cpx F) (m : Nat) (x : CyclicRing F n) :
    char ω m (-x) = -char ω m x := by
  have h := char_add ω m (-x) x
  rw [neg_add_cancel, char_zero_val] at h
  have h2 := congrArg (· + (-char ω m x)) h
  rw [Cpx.zero_add, Cpx.add_assoc, Cpx.add_neg_cancel, Cpx.add_zero] at h2
  exact h2.symm

theorem char_smul (ω : Cpx F) (m : Nat) (c : F) (x : CyclicRing F n) :
    char ω m (smul c x) = Cpx.smul c (char ω m x) := by
  unfold char
  rw [Cpx.smul_eq_ofF_mul, Cpx.left_distrib, ← Cpx.finSum_mul_left]
  congr 1
  · exact Cpx.ext (by change c * x.a₀ = c * x.a₀ - 0 * 0; rw [OF.mul_zero, OF.sub_zero])
                  (by change (0 : F) = c * 0 + 0 * x.a₀; rw [OF.mul_zero, OF.zero_mul, OF.add_zero])
  · exact Cpx.finSum_congr (fun k => by
      rw [Cpx.smul_eq_ofF_mul, Cpx.smul_eq_ofF_mul, ← Cpx.mul_assoc]
      congr 1
      exact Cpx.ext (by change c * x.coeff k = c * x.coeff k - 0 * 0; rw [OF.mul_zero, OF.sub_zero])
                    (by change (0 : F) = c * 0 + 0 * x.coeff k; rw [OF.mul_zero, OF.zero_mul, OF.add_zero]))

theorem nat_add_mod_cancel_right {n a b c : Nat} (ha : a < n) (hb : b < n) (hc : c < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  have hmod : ∀ x : Nat, x < n → (x + c) % n = if x + c < n then x + c else x + c - n := by
    intro x hx
    split
    · rename_i hlt; exact Nat.mod_eq_of_lt hlt
    · rename_i hge
      have hsub : x + c - n < n := by omega
      have heq : x + c = (x + c - n) + n := by omega
      calc (x + c) % n = ((x + c - n) + n) % n := congrArg (· % n) heq
        _ = (x + c - n) % n := Nat.add_mod_right _ n
        _ = x + c - n := Nat.mod_eq_of_lt hsub
  rw [hmod a ha, hmod b hb] at h
  split at h <;> split at h <;> omega

theorem nat_add_mod_eq_zero_of_lt {n a b : Nat} (ha : a < n) (hb : b < n)
    (hsum : (a + b) % n = 0) (hbne : b ≠ 0) : a + b = n := by
  have hdiv := Nat.div_add_mod (a + b) n
  rw [hsum, Nat.add_zero] at hdiv
  have hq_pos : 0 < (a + b) / n := by
    apply Nat.pos_of_ne_zero; intro hq0
    rw [hq0, Nat.mul_zero] at hdiv; omega
  have hq_lt : (a + b) / n < 2 := by
    apply Nat.lt_of_not_le; intro hge
    have hmul : n * 2 ≤ n * ((a + b) / n) := Nat.mul_le_mul_left n hge
    rw [hdiv] at hmul; omega
  have hq1 : (a + b) / n = 1 := by omega
  rw [hq1, Nat.mul_one] at hdiv; exact hdiv.symm

theorem finSum_rev {n : Nat} (hn : 0 < n) (g : Fin n → Cpx F) :
    OF.finSum (fun k : Fin n => g ⟨(n - k.val) % n, Nat.mod_lt _ hn⟩) = OF.finSum g := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ d =>
    have hshift : ∀ (a : Nat) (t : Nat) (ht : a + t + 1 ≤ d + 1),
        OF.finSum (fun k : Fin t => g ⟨a + 1 + k.val, by omega⟩) + g ⟨a, by omega⟩ =
        OF.finSum (fun k : Fin t => g ⟨a + k.val, by omega⟩) + g ⟨a + t, by omega⟩ := by
      intro a t
      induction t with
      | zero =>
        intro ht
        rfl
      | succ u ihu =>
        intro ht
        change (OF.finSum (fun k : Fin u => g ⟨a + 1 + k.val, _⟩) + g ⟨a + 1 + u, _⟩) + g ⟨a, _⟩ =
               (OF.finSum (fun k : Fin u => g ⟨a + k.val, _⟩) + g ⟨a + u, _⟩) + g ⟨a + (u + 1), _⟩
        rw [Cpx.add_assoc, Cpx.add_comm (g ⟨a + 1 + u, _⟩) (g ⟨a, _⟩), ← Cpx.add_assoc, ihu (by omega)]
        congr 1; apply congrArg g; apply Fin.ext; dsimp only; omega
    have hrec : ∀ (q : Nat) (hq : q ≤ d),
        OF.finSum (fun k : Fin q => g ⟨d - k.val, by omega⟩) =
        OF.finSum (fun k : Fin q => g ⟨d + 1 - q + k.val, by omega⟩) := by
      intro q
      induction q with
      | zero => intro _; rfl
      | succ r ihr =>
        intro hq
        have hrle : r ≤ d := Nat.le_of_succ_le hq
        change OF.finSum (fun k : Fin r => g ⟨d - k.val, _⟩) + g ⟨d - r, _⟩ =
               OF.finSum (fun k : Fin r => g ⟨d + 1 - (r + 1) + k.val, _⟩) + g ⟨d + 1 - (r + 1) + r, _⟩
        rw [ihr hrle]
        have h1 := hshift (d - r) r (by omega)
        have heq1 : OF.finSum (fun k : Fin r => g ⟨d + 1 - r + k.val, by omega⟩) =
                    OF.finSum (fun k : Fin r => g ⟨d - r + 1 + k.val, by omega⟩) :=
          Cpx.finSum_congr (fun k => congrArg g (Fin.ext (by dsimp only; omega)))
        have heq2 : OF.finSum (fun k : Fin r => g ⟨d + 1 - (r + 1) + k.val, by omega⟩) =
                    OF.finSum (fun k : Fin r => g ⟨d - r + k.val, by omega⟩) :=
          Cpx.finSum_congr (fun k => congrArg g (Fin.ext (by dsimp only; omega)))
        have heq3 : g ⟨d + 1 - (r + 1) + r, by omega⟩ = g ⟨d - r + r, by omega⟩ :=
          congrArg g (Fin.ext (by dsimp only; omega))
        rw [heq1, heq2, heq3]; exact h1
    have hsep : ∀ (f : Fin (d + 1) → Cpx F),
        OF.finSum f = f ⟨0, Nat.succ_pos d⟩ + OF.finSum (fun k : Fin d => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
      intro f
      have hrec2 : ∀ (q : Nat) (hq : q ≤ d),
          OF.finSum (fun k : Fin (q + 1) => f ⟨k.val, by omega⟩) =
          f ⟨0, Nat.succ_pos d⟩ + OF.finSum (fun k : Fin q => f ⟨k.val + 1, by omega⟩) := by
        intro q
        induction q with
        | zero => intro _; change (0 : Cpx F) + f ⟨0, _⟩ = f ⟨0, _⟩ + 0; rw [Cpx.zero_add, Cpx.add_zero]
        | succ r ihr =>
          intro hq
          change OF.finSum (fun k : Fin (r + 1) => f ⟨k.val, _⟩) + f ⟨r + 1, _⟩ =
                 f ⟨0, _⟩ + (OF.finSum (fun k : Fin r => f ⟨k.val + 1, _⟩) + f ⟨r + 1, _⟩)
          rw [ihr (Nat.le_of_succ_le hq), Cpx.add_assoc]
      exact hrec2 d (Nat.le_refl d)
    rw [hsep (fun k : Fin (d + 1) => g ⟨(d + 1 - k.val) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩),
        hsep g]
    congr 1
    · apply congrArg g; apply Fin.ext; dsimp only; rw [Nat.sub_zero, Nat.mod_self]
    · have hL : OF.finSum (fun k : Fin d => g ⟨(d + 1 - (k.val + 1)) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩) =
                OF.finSum (fun k : Fin d => g ⟨d - k.val, by omega⟩) :=
        Cpx.finSum_congr (fun k => congrArg g (Fin.ext (by
          dsimp only
          have : d + 1 - (k.val + 1) = d - k.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)])))
      have hR : OF.finSum (fun k : Fin d => g ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) =
                OF.finSum (fun k : Fin d => g ⟨d + 1 - d + k.val, by omega⟩) :=
        Cpx.finSum_congr (fun k => congrArg g (Fin.ext (by dsimp only; omega)))
      rw [hL, hR]; exact hrec d (Nat.le_refl d)

theorem char_mul {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (m : Nat) (x y : CyclicRing F n) :
    char ω m (x * y) = char ω m x * char ω m y := by
  unfold char
  let Sx := OF.finSum (fun j : Fin n => Cpx.smul (x.coeff j) (Cpx.pow ω (m * j.val)))
  let Sy := OF.finSum (fun l : Fin n => Cpx.smul (y.coeff l) (Cpx.pow ω (m * l.val)))
  have hR : (Cpx.ofF x.a₀ + Sx) * (Cpx.ofF y.a₀ + Sy) =
            Cpx.ofF (x.a₀ * y.a₀) + (Cpx.ofF x.a₀ * Sy + Cpx.ofF y.a₀ * Sx + Sx * Sy) := by
    rw [Cpx.right_distrib, Cpx.left_distrib, Cpx.left_distrib]
    have h00 : Cpx.ofF x.a₀ * Cpx.ofF y.a₀ = Cpx.ofF (x.a₀ * y.a₀) :=
      Cpx.ext (by change x.a₀ * y.a₀ - 0 * 0 = x.a₀ * y.a₀; rw [OF.mul_zero, OF.sub_zero])
              (by change x.a₀ * 0 + 0 * y.a₀ = 0; rw [OF.mul_zero, OF.zero_mul, OF.add_zero])
    rw [h00, Cpx.mul_comm Sx (Cpx.ofF y.a₀), Cpx.add_assoc, Cpx.add_assoc]
  rw [hR]
  change Cpx.ofF (x.a₀ * y.a₀) + OF.finSum (fun k : Fin n =>
    Cpx.smul ((x * y).coeff k) (Cpx.pow ω (m * k.val))) = _
  congr 1
  -- Split the sum over k into 3 parts
  have hsplit : OF.finSum (fun k : Fin n => Cpx.smul ((x * y).coeff k) (Cpx.pow ω (m * k.val))) =
      OF.finSum (fun k : Fin n => Cpx.smul (x.a₀ * y.coeff k) (Cpx.pow ω (m * k.val))) +
      OF.finSum (fun k : Fin n => Cpx.smul (y.a₀ * x.coeff k) (Cpx.pow ω (m * k.val))) +
      OF.finSum (fun k : Fin n => Cpx.smul (OF.finSum (fun j : Fin n =>
        x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩)) (Cpx.pow ω (m * k.val))) := by
    rw [← Cpx.finSum_add, ← Cpx.finSum_add]
    apply Cpx.finSum_congr; intro k
    change Cpx.smul (x.a₀ * y.coeff k + y.a₀ * x.coeff k +
      OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩)) _ = _
    apply Cpx.ext
    · change (x.a₀ * y.coeff k + y.a₀ * x.coeff k +
        OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩)) *
        (Cpx.pow ω (m * k.val)).re =
        x.a₀ * y.coeff k * (Cpx.pow ω (m * k.val)).re +
        y.a₀ * x.coeff k * (Cpx.pow ω (m * k.val)).re +
        OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩) *
        (Cpx.pow ω (m * k.val)).re
      rw [OF.right_distrib, OF.right_distrib]
    · change (x.a₀ * y.coeff k + y.a₀ * x.coeff k +
        OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩)) *
        (Cpx.pow ω (m * k.val)).im =
        x.a₀ * y.coeff k * (Cpx.pow ω (m * k.val)).im +
        y.a₀ * x.coeff k * (Cpx.pow ω (m * k.val)).im +
        OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩) *
        (Cpx.pow ω (m * k.val)).im
      rw [OF.right_distrib, OF.right_distrib]
  rw [hsplit]
  have hp1 : OF.finSum (fun k : Fin n => Cpx.smul (x.a₀ * y.coeff k) (Cpx.pow ω (m * k.val))) =
             Cpx.ofF x.a₀ * Sy := by
    rw [← Cpx.finSum_mul_left]
    apply Cpx.finSum_congr; intro k
    rw [Cpx.smul_eq_ofF_mul, Cpx.smul_eq_ofF_mul, ← Cpx.mul_assoc]
    congr 1
    exact Cpx.ext (by change x.a₀ * y.coeff k = x.a₀ * y.coeff k - 0 * 0; rw [OF.mul_zero, OF.sub_zero])
                  (by change (0 : F) = x.a₀ * 0 + 0 * y.coeff k; rw [OF.mul_zero, OF.zero_mul, OF.add_zero])
  have hp2 : OF.finSum (fun k : Fin n => Cpx.smul (y.a₀ * x.coeff k) (Cpx.pow ω (m * k.val))) =
             Cpx.ofF y.a₀ * Sx := by
    rw [← Cpx.finSum_mul_left]
    apply Cpx.finSum_congr; intro k
    rw [Cpx.smul_eq_ofF_mul, Cpx.smul_eq_ofF_mul, ← Cpx.mul_assoc]
    congr 1
    exact Cpx.ext (by change y.a₀ * x.coeff k = y.a₀ * x.coeff k - 0 * 0; rw [OF.mul_zero, OF.sub_zero])
                  (by change (0 : F) = y.a₀ * 0 + 0 * x.coeff k; rw [OF.mul_zero, OF.zero_mul, OF.add_zero])
  have hp3 : OF.finSum (fun k : Fin n => Cpx.smul (OF.finSum (fun j : Fin n =>
        x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩)) (Cpx.pow ω (m * k.val))) =
      Sx * Sy := by
    -- Expand LHS by swapping sums and reindexing k = (j + l) % n
    have hL : OF.finSum (fun k : Fin n => Cpx.smul (OF.finSum (fun j : Fin n =>
        x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩)) (Cpx.pow ω (m * k.val))) =
      OF.finSum (fun j : Fin n => OF.finSum (fun k : Fin n =>
        Cpx.smul (x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩) (Cpx.pow ω (m * k.val)))) := by
      rw [← Cpx.finSum_swap]
      apply Cpx.finSum_congr; intro k
      apply Cpx.ext
      · change OF.finSum (fun j : Fin n => _) * (Cpx.pow ω (m * k.val)).re = _
        rw [Cpx.finSum_re, ← OF.finSum_mul_right]; rfl
      · change OF.finSum (fun j : Fin n => _) * (Cpx.pow ω (m * k.val)).im = _
        rw [Cpx.finSum_im, ← OF.finSum_mul_right]; rfl
    have hR2 : Sx * Sy = OF.finSum (fun j : Fin n => OF.finSum (fun l : Fin n =>
        Cpx.smul (x.coeff j * y.coeff l) (Cpx.pow ω (m * ((j.val + l.val) % n))))) := by
      rw [← Cpx.finSum_mul_right]
      apply Cpx.finSum_congr; intro j
      rw [← Cpx.finSum_mul_left]
      apply Cpx.finSum_congr; intro l
      rw [Cpx.smul_eq_ofF_mul, Cpx.smul_eq_ofF_mul, Cpx.smul_eq_ofF_mul]
      rw [Cpx.mul_assoc, ← Cpx.mul_assoc (Cpx.pow ω (m * j.val)) (Cpx.ofF (y.coeff l)),
          Cpx.mul_comm (Cpx.pow ω (m * j.val)) (Cpx.ofF (y.coeff l)),
          Cpx.mul_assoc (Cpx.ofF (y.coeff l)), ← Cpx.mul_assoc (Cpx.ofF (x.coeff j))]
      congr 1
      · exact Cpx.ext (by change x.coeff j * y.coeff l - 0 * 0 = x.coeff j * y.coeff l; rw [OF.mul_zero, OF.sub_zero])
                      (by change x.coeff j * 0 + 0 * y.coeff l = 0; rw [OF.mul_zero, OF.zero_mul, OF.add_zero])
      · rw [← Cpx.pow_add, ← Nat.mul_add, ← Cpx.primRoot_pow_mod hω (m * (j.val + l.val)),
            ← Cpx.primRoot_pow_mod hω (m * ((j.val + l.val) % n))]
        have hmod : (m * (j.val + l.val)) % n = (m * ((j.val + l.val) % n)) % n := by
          rw [Nat.mul_mod m (j.val + l.val) n, Nat.mul_mod m ((j.val + l.val) % n) n, Nat.mod_mod]
        rw [hmod]
    rw [hL, hR2]
    apply Cpx.finSum_congr; intro j
    -- Cyclic shift by j.val on Fin n
    have hshift_all : ∀ (s : Nat) (g : Fin n → Cpx F),
        OF.finSum (fun l : Fin n => g ⟨(s + l.val) % n, Nat.mod_lt _ hω.hn⟩) = OF.finSum g := by
      intro s
      induction s with
      | zero =>
        intro g
        apply Cpx.finSum_congr; intro l
        apply congrArg g; apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt l.isLt]
      | succ r ih =>
        intro g
        have h1 : (fun l : Fin n => g ⟨(r + 1 + l.val) % n, Nat.mod_lt _ hω.hn⟩) =
                  (fun l : Fin n => g ⟨(r + ((l.val + 1) % n)) % n, Nat.mod_lt _ hω.hn⟩) := by
          funext l; apply congrArg g; apply Fin.ext; dsimp only
          rw [Nat.add_mod r ((l.val + 1) % n) n, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [h1]
        have hstep : OF.finSum (fun l : Fin n => (fun u : Fin n => g ⟨(r + u.val) % n, Nat.mod_lt _ hω.hn⟩)
            ⟨(l.val + 1) % n, Nat.mod_lt _ hω.hn⟩) =
            OF.finSum (fun u : Fin n => g ⟨(r + u.val) % n, Nat.mod_lt _ hω.hn⟩) := by
          cases n with
          | zero => exact absurd hω.hn (Nat.lt_irrefl 0)
          | succ d =>
            let hfun : Fin (d + 1) → Cpx F := fun u => g ⟨(r + u.val) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩
            have hrec : ∀ (q : Nat) (hq : q ≤ d),
                OF.finSum (fun k : Fin q => hfun ⟨k.val + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ k.isLt) (Nat.succ_le_succ hq)⟩) +
                hfun ⟨0, Nat.succ_pos d⟩ =
                OF.finSum (fun k : Fin (q + 1) => hfun ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_succ hq)⟩) := by
              intro q
              induction q with
              | zero => intro _; rfl
              | succ t iht =>
                intro hq
                change (OF.finSum (fun k : Fin t => hfun ⟨k.val + 1, _⟩) + hfun ⟨t + 1, _⟩) + hfun ⟨0, _⟩ =
                       OF.finSum (fun k : Fin (t + 1) => hfun ⟨k.val, _⟩) + hfun ⟨t + 1, _⟩
                rw [Cpx.add_assoc, Cpx.add_comm (hfun ⟨t + 1, _⟩) (hfun ⟨0, _⟩), ← Cpx.add_assoc, iht (Nat.le_of_succ_le hq)]
            have hmain := hrec d (Nat.le_refl d)
            have hL2 : OF.finSum (fun l : Fin (d + 1) => hfun ⟨(l.val + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩) =
                       OF.finSum (fun k : Fin d => hfun ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) + hfun ⟨0, Nat.succ_pos d⟩ := by
              change OF.finSum (fun k : Fin d => hfun ⟨(k.val + 1) % (d + 1), _⟩) + hfun ⟨(d + 1) % (d + 1), _⟩ = _
              congr 1
              · apply Cpx.finSum_congr; intro k
                exact congrArg hfun (Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ k.isLt)))
              · exact congrArg hfun (Fin.ext (Nat.mod_self (d + 1)))
            exact hL2.trans hmain
        exact hstep.trans (ih g)
    have hinv := (hshift_all j.val (fun k : Fin n =>
      Cpx.smul (x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩)
               (Cpx.pow ω (m * k.val)))).symm
    rw [hinv]
    apply Cpx.finSum_congr; intro l
    have hidx : ((j.val + l.val) % n + n - j.val) % n = l.val := by
      have hj := j.isLt; have hl := l.isLt
      by_cases hsum : j.val + l.val < n
      · rw [Nat.mod_eq_of_lt hsum]
        have : j.val + l.val + n - j.val = l.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
      · have hge : n ≤ j.val + l.val := Nat.le_of_not_lt hsum
        have hlt2 : j.val + l.val - n < n := by omega
        have hmod : (j.val + l.val) % n = j.val + l.val - n := by
          have heq : j.val + l.val = (j.val + l.val - n) + n := by omega
          calc (j.val + l.val) % n = ((j.val + l.val - n) + n) % n := congrArg (· % n) heq
            _ = (j.val + l.val - n) % n := Nat.add_mod_right _ n
            _ = j.val + l.val - n := Nat.mod_eq_of_lt hlt2
        rw [hmod]
        have : j.val + l.val - n + n - j.val = l.val := by omega
        rw [this, Nat.mod_eq_of_lt hl]
    congr 1
    congr 1
    exact congrArg y.coeff (Fin.ext hidx)
  rw [hp1, hp2, hp3]

theorem char_star {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (m : Nat) (x : CyclicRing F n) :
    char ω m (star x) = Cpx.conj (char ω m x) := by
  unfold char
  rw [Cpx.conj_add, Cpx.finSum_conj]
  congr 1
  · exact Cpx.ext rfl OF.neg_zero.symm
  · have hmain := (finSum_rev hω.hn (fun k : Fin n => Cpx.conj (Cpx.smul (x.coeff k) (Cpx.pow ω (m * k.val))))).symm
    rw [hmain]
    apply Cpx.finSum_congr; intro k
    rw [Cpx.conj_smul]
    change Cpx.smul (x.coeff ⟨(n - k.val) % n, _⟩) (Cpx.pow ω (m * k.val)) =
           Cpx.smul (x.coeff ⟨(n - k.val) % n, _⟩) (Cpx.conj (Cpx.pow ω (m * ((n - k.val) % n))))
    congr 1
    rw [Cpx.primRoot_conj_eq_pow hω, ← Cpx.primRoot_pow_mod hω (m * k.val)]
    have hmod : (n - (m * ((n - k.val) % n)) % n) % n = (m * k.val) % n := by
      have hsum : (m * k.val + m * ((n - k.val) % n)) % n = 0 := by
        rw [← Nat.mul_add, Nat.mul_mod]
        have hk : (k.val + (n - k.val) % n) % n = 0 := by
          by_cases hk0 : k.val = 0
          · rw [hk0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
          · have hlt : n - k.val < n := Nat.sub_lt hω.hn (Nat.pos_of_ne_zero hk0)
            rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le (Nat.le_of_lt k.isLt), Nat.mod_self]
        rw [hk, Nat.mul_zero, Nat.zero_mod]
      have hmod_sum : ((m * k.val) % n + (m * ((n - k.val) % n)) % n) % n = 0 := by
        rw [← Nat.add_mod]; exact hsum
      have ha := Nat.mod_lt (m * k.val) hω.hn
      have hb := Nat.mod_lt (m * ((n - k.val) % n)) hω.hn
      by_cases hb0 : (m * ((n - k.val) % n)) % n = 0
      · rw [hb0, Nat.add_zero, Nat.mod_eq_of_lt ha] at hmod_sum
        rw [hb0, Nat.sub_zero, Nat.mod_self, hmod_sum]
      · have hgt : (m * k.val) % n + (m * ((n - k.val) % n)) % n = n :=
          nat_add_mod_eq_zero_of_lt ha hb hmod_sum hb0
        have hsub : n - (m * ((n - k.val) % n)) % n = (m * k.val) % n := by omega
        rw [hsub, Nat.mod_eq_of_lt ha]
    rw [hmod]

theorem char_conj_symm {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (m : Nat) (x : CyclicRing F n) :
    char ω ((n - m % n) % n) x = Cpx.conj (char ω m x) := by
  unfold char
  rw [Cpx.conj_add, Cpx.finSum_conj]
  congr 1
  · exact Cpx.ext rfl OF.neg_zero.symm
  · apply Cpx.finSum_congr; intro k
    rw [Cpx.conj_smul]
    congr 1
    rw [Cpx.primRoot_conj_eq_pow hω, ← Cpx.primRoot_pow_mod hω (((n - m % n) % n) * k.val)]
    have hmod : (((n - m % n) % n) * k.val) % n = (n - (m * k.val) % n) % n := by
      have hsum : (m * k.val + ((n - m % n) % n) * k.val) % n = 0 := by
        rw [← Nat.add_mul, Nat.mul_mod]
        have hm : (m + (n - m % n) % n) % n = 0 := by
          rw [Nat.add_mod m ((n - m % n) % n) n, Nat.mod_mod]
          by_cases hm0 : m % n = 0
          · rw [hm0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
          · have hlt : n - m % n < n := Nat.sub_lt hω.hn (Nat.pos_of_ne_zero hm0)
            rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt m hω.hn)), Nat.mod_self]
        rw [hm, Nat.zero_mul, Nat.zero_mod]
      have hmod_sum : ((m * k.val) % n + (((n - m % n) % n) * k.val) % n) % n = 0 := by
        rw [← Nat.add_mod]; exact hsum
      have ha := Nat.mod_lt (m * k.val) hω.hn
      have hb := Nat.mod_lt (((n - m % n) % n) * k.val) hω.hn
      by_cases ha0 : (m * k.val) % n = 0
      · rw [ha0, Nat.zero_add, Nat.mod_eq_of_lt hb] at hmod_sum
        rw [ha0, Nat.sub_zero, Nat.mod_self, hmod_sum]
      · have hgt : (((n - m % n) % n) * k.val) % n + (m * k.val) % n = n :=
          nat_add_mod_eq_zero_of_lt hb ha (by rw [Nat.add_comm]; exact hmod_sum) ha0
        have hsub : n - (m * k.val) % n = (((n - m % n) % n) * k.val) % n := by omega
        rw [hsub, Nat.mod_eq_of_lt hb]
    rw [hmod]

theorem char_half_im_zero {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (heven : n % 2 = 0)
    (x : CyclicRing F n) : (char ω (n / 2) x).im = 0 := by
  have hhalf_eq : (n - (n / 2) % n) % n = n / 2 := by
    have hlt : n / 2 < n := Nat.div_lt_self hω.hn (by omega)
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : n - n / 2 = n / 2 := by omega
    rw [hsub, Nat.mod_eq_of_lt hlt]
  have hsym := char_conj_symm hω (n / 2) x
  rw [hhalf_eq] at hsym
  have him : (char ω (n / 2) x).im = -(char ω (n / 2) x).im := congrArg Cpx.im hsym
  have h2 : (char ω (n / 2) x).im + (char ω (n / 2) x).im = 0 := by
    have := congrArg (· + (char ω (n / 2) x).im) him
    rw [OF.neg_add_cancel] at this; exact this
  have hfac : ((1 : F) + 1) * (char ω (n / 2) x).im = 0 := by
    rw [OF.right_distrib, OF.one_mul]; exact h2
  rcases OF.mul_eq_zero hfac with htwo | h0
  · exact absurd htwo OF.two_ne_zero
  · exact h0

end Alg

end CyclicRing

-- ============================================================
-- Section 3.2: Wedderburn-Fourier Space Wedderburn F n
-- ============================================================

def halfDim (n : Nat) : Nat := if n % 2 = 0 then 1 else 0
def cpxDim (n : Nat) : Nat := (n - 1) / 2

structure Wedderburn (F : Type) (n : Nat) where
  r0 : F
  r1 : F
  rHalf : Fin (halfDim n) → F
  cpx : Fin (cpxDim n) → Cpx F

namespace Wedderburn

theorem ext {F : Type} {n : Nat} {u v : Wedderburn F n}
    (h0 : u.r0 = v.r0) (h1 : u.r1 = v.r1)
    (hh : ∀ i, u.rHalf i = v.rHalf i) (hc : ∀ j, u.cpx j = v.cpx j) : u = v := by
  cases u; cases v; simp only at h0 h1 hh hc; subst h0; subst h1
  congr 1
  · funext i; exact hh i
  · funext j; exact hc j

section Alg

variable {F : Type} [OrderedField F] {n : Nat}

def zero : Wedderburn F n := ⟨0, 0, fun _ => 0, fun _ => 0⟩
def one : Wedderburn F n := ⟨1, 1, fun _ => 1, fun _ => 1⟩
def add (u v : Wedderburn F n) : Wedderburn F n :=
  ⟨u.r0 + v.r0, u.r1 + v.r1, fun i => u.rHalf i + v.rHalf i, fun j => u.cpx j + v.cpx j⟩
def neg (u : Wedderburn F n) : Wedderburn F n :=
  ⟨-u.r0, -u.r1, fun i => -u.rHalf i, fun j => -u.cpx j⟩
def sub (u v : Wedderburn F n) : Wedderburn F n :=
  ⟨u.r0 - v.r0, u.r1 - v.r1, fun i => u.rHalf i - v.rHalf i, fun j => u.cpx j - v.cpx j⟩
def mul (u v : Wedderburn F n) : Wedderburn F n :=
  ⟨u.r0 * v.r0, u.r1 * v.r1, fun i => u.rHalf i * v.rHalf i, fun j => u.cpx j * v.cpx j⟩
def smul (c : F) (u : Wedderburn F n) : Wedderburn F n :=
  ⟨c * u.r0, c * u.r1, fun i => c * u.rHalf i, fun j => Cpx.smul c (u.cpx j)⟩
def starW (u : Wedderburn F n) : Wedderburn F n :=
  ⟨u.r0, u.r1, u.rHalf, fun j => Cpx.conj (u.cpx j)⟩

def wedNorm (u : Wedderburn F n) : F :=
  OF.fmax (OF.fmax (OF.abs u.r0) (OF.abs u.r1))
          (OF.fmax (OF.finMax (fun i => OF.abs (u.rHalf i)))
                   (OF.finMax (fun j => Cpx.cnorm (u.cpx j))))

instance : Zero (Wedderburn F n) := ⟨zero⟩
instance : One (Wedderburn F n) := ⟨one⟩
instance : Add (Wedderburn F n) := ⟨add⟩
instance : Neg (Wedderburn F n) := ⟨neg⟩
instance : Sub (Wedderburn F n) := ⟨sub⟩
instance : Mul (Wedderburn F n) := ⟨mul⟩

theorem add_assoc (a b c : Wedderburn F n) : (a + b) + c = a + (b + c) :=
  ext (OF.add_assoc _ _ _) (OF.add_assoc _ _ _) (fun _ => OF.add_assoc _ _ _) (fun _ => Cpx.add_assoc _ _ _)
theorem add_comm (a b : Wedderburn F n) : a + b = b + a :=
  ext (OF.add_comm _ _) (OF.add_comm _ _) (fun _ => OF.add_comm _ _) (fun _ => Cpx.add_comm _ _)
theorem zero_add (a : Wedderburn F n) : 0 + a = a :=
  ext (OF.zero_add _) (OF.zero_add _) (fun _ => OF.zero_add _) (fun _ => Cpx.zero_add _)
theorem add_zero (a : Wedderburn F n) : a + 0 = a :=
  ext (OF.add_zero _) (OF.add_zero _) (fun _ => OF.add_zero _) (fun _ => Cpx.add_zero _)
theorem neg_add_cancel (a : Wedderburn F n) : (-a) + a = 0 :=
  ext (OF.neg_add_cancel _) (OF.neg_add_cancel _) (fun _ => OF.neg_add_cancel _) (fun _ => Cpx.neg_add_cancel _)
theorem add_neg_cancel (a : Wedderburn F n) : a + (-a) = 0 :=
  ext (OF.add_neg_cancel _) (OF.add_neg_cancel _) (fun _ => OF.add_neg_cancel _) (fun _ => Cpx.add_neg_cancel _)
theorem mul_assoc (a b c : Wedderburn F n) : (a * b) * c = a * (b * c) :=
  ext (OF.mul_assoc _ _ _) (OF.mul_assoc _ _ _) (fun _ => OF.mul_assoc _ _ _) (fun _ => Cpx.mul_assoc _ _ _)
theorem mul_comm (a b : Wedderburn F n) : a * b = b * a :=
  ext (OF.mul_comm _ _) (OF.mul_comm _ _) (fun _ => OF.mul_comm _ _) (fun _ => Cpx.mul_comm _ _)
theorem one_mul (a : Wedderburn F n) : 1 * a = a :=
  ext (OF.one_mul _) (OF.one_mul _) (fun _ => OF.one_mul _) (fun _ => Cpx.one_mul _)
theorem mul_one (a : Wedderburn F n) : a * 1 = a :=
  ext (OF.mul_one _) (OF.mul_one _) (fun _ => OF.mul_one _) (fun _ => Cpx.mul_one _)
theorem left_distrib (a b c : Wedderburn F n) : a * (b + c) = a * b + a * c :=
  ext (OF.left_distrib _ _ _) (OF.left_distrib _ _ _) (fun _ => OF.left_distrib _ _ _) (fun _ => Cpx.left_distrib _ _ _)
theorem right_distrib (a b c : Wedderburn F n) : (a + b) * c = a * c + b * c :=
  ext (OF.right_distrib _ _ _) (OF.right_distrib _ _ _) (fun _ => OF.right_distrib _ _ _) (fun _ => Cpx.right_distrib _ _ _)
theorem mul_zero (a : Wedderburn F n) : a * 0 = 0 :=
  ext (OF.mul_zero _) (OF.mul_zero _) (fun _ => OF.mul_zero _) (fun _ => Cpx.mul_zero _)
theorem zero_mul (a : Wedderburn F n) : 0 * a = 0 :=
  ext (OF.zero_mul _) (OF.zero_mul _) (fun _ => OF.zero_mul _) (fun _ => Cpx.zero_mul _)
theorem mul_neg (a b : Wedderburn F n) : a * (-b) = -(a * b) :=
  ext (OF.mul_neg _ _) (OF.mul_neg _ _) (fun _ => OF.mul_neg _ _) (fun _ => Cpx.mul_neg _ _)
theorem neg_mul (a b : Wedderburn F n) : (-a) * b = -(a * b) :=
  ext (OF.neg_mul _ _) (OF.neg_mul _ _) (fun _ => OF.neg_mul _ _) (fun _ => Cpx.neg_mul _ _)

theorem wedNorm_nonneg (u : Wedderburn F n) : 0 ≤ wedNorm u :=
  OF.le_trans (OF.abs_nonneg u.r0) (OF.le_trans (OF.le_fmax_left _ _) (OF.le_fmax_left _ _))

theorem abs_r0_le_wedNorm (u : Wedderburn F n) : OF.abs u.r0 ≤ wedNorm u :=
  OF.le_trans (OF.le_fmax_left _ _) (OF.le_fmax_left _ _)

theorem abs_r1_le_wedNorm (u : Wedderburn F n) : OF.abs u.r1 ≤ wedNorm u :=
  OF.le_trans (OF.le_fmax_right _ _) (OF.le_fmax_left _ _)

theorem abs_rHalf_le_wedNorm (u : Wedderburn F n) (i : Fin (halfDim n)) : OF.abs (u.rHalf i) ≤ wedNorm u :=
  OF.le_trans (OF.le_finMax (fun k => OF.abs (u.rHalf k)) i)
    (OF.le_trans (OF.le_fmax_left _ _) (OF.le_fmax_right _ _))

theorem cnorm_cpx_le_wedNorm (u : Wedderburn F n) (j : Fin (cpxDim n)) : Cpx.cnorm (u.cpx j) ≤ wedNorm u :=
  OF.le_trans (OF.le_finMax (fun k => Cpx.cnorm (u.cpx k)) j)
    (OF.le_trans (OF.le_fmax_right _ _) (OF.le_fmax_right _ _))

theorem wedNorm_le {u : Wedderburn F n} {B : F} (hB : 0 ≤ B)
    (h0 : OF.abs u.r0 ≤ B) (h1 : OF.abs u.r1 ≤ B)
    (hh : ∀ i, OF.abs (u.rHalf i) ≤ B) (hc : ∀ j, Cpx.cnorm (u.cpx j) ≤ B) :
    wedNorm u ≤ B :=
  OF.fmax_le (OF.fmax_le h0 h1) (OF.fmax_le (OF.finMax_le hB hh) (OF.finMax_le hB hc))

end Alg

end Wedderburn

-- ============================================================
-- Section 3.3: Explicit Real Wedderburn-Fourier Isomorphism Φ and Φ⁻¹
-- ============================================================

section WedderburnIso

variable {F : Type} [OrderedField F] {n : Nat}

def wedderburn (ω : Cpx F) (x : CyclicRing F n) : Wedderburn F n :=
  { r0 := x.a₀
    r1 := x.a₀ + OF.finSum x.coeff
    rHalf := fun _ => (CyclicRing.char ω (n / 2) x).re
    cpx := fun j => CyclicRing.char ω (j.val + 1) x }

def fullChar (n : Nat) (w : Wedderburn F n) (m : Fin n) : Cpx F :=
  if h0 : m.val = 0 then Cpx.ofF w.r1
  else if hlt : 2 * m.val < n then
    w.cpx ⟨m.val - 1, by unfold cpxDim; omega⟩
  else if heq : 2 * m.val = n then
    Cpx.ofF (w.rHalf ⟨0, by unfold halfDim; split; { exact Nat.zero_lt_one }; { rename_i hne; exact absurd (show n % 2 = 0 by omega) hne }⟩)
  else
    Cpx.conj (w.cpx ⟨n - m.val - 1, by unfold cpxDim; omega⟩)

def invWedderburn (ω : Cpx F) (w : Wedderburn F n) : CyclicRing F n :=
  { a₀ := w.r0
    coeff := fun k =>
      (OF.finSum (fun m : Fin n =>
        (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))).re / OF.ofNat n }

theorem wedderburn_zero (ω : Cpx F) : wedderburn ω (0 : CyclicRing F n) = 0 := by
  apply Wedderburn.ext
  · rfl
  · change (0 : F) + OF.finSum (fun _ : Fin n => (0 : F)) = 0
    rw [OF.finSum_zero, OF.add_zero]
  · intro _; change (CyclicRing.char ω (n / 2) 0).re = 0
    rw [CyclicRing.char_zero_val]; rfl
  · intro j; exact CyclicRing.char_zero_val ω (j.val + 1)

theorem wedderburn_one (ω : Cpx F) : wedderburn ω (1 : CyclicRing F n) = 1 := by
  apply Wedderburn.ext
  · rfl
  · change (1 : F) + OF.finSum (fun _ : Fin n => (0 : F)) = 1
    rw [OF.finSum_zero, OF.add_zero]
  · intro _; change (CyclicRing.char ω (n / 2) 1).re = 1
    rw [CyclicRing.char_one_val]; rfl
  · intro j; exact CyclicRing.char_one_val ω (j.val + 1)

theorem wedderburn_add (ω : Cpx F) (x y : CyclicRing F n) :
    wedderburn ω (x + y) = wedderburn ω x + wedderburn ω y := by
  apply Wedderburn.ext
  · rfl
  · change (x.a₀ + y.a₀) + OF.finSum (fun k => x.coeff k + y.coeff k) =
           (x.a₀ + OF.finSum x.coeff) + (y.a₀ + OF.finSum y.coeff)
    rw [OF.finSum_add, OF.add_assoc, ← OF.add_assoc y.a₀, OF.add_comm y.a₀,
        OF.add_assoc _ y.a₀, ← OF.add_assoc]
  · intro _; change (CyclicRing.char ω (n / 2) (x + y)).re =
                    (CyclicRing.char ω (n / 2) x).re + (CyclicRing.char ω (n / 2) y).re
    rw [CyclicRing.char_add]; rfl
  · intro j; exact CyclicRing.char_add ω (j.val + 1) x y

theorem wedderburn_neg (ω : Cpx F) (x : CyclicRing F n) :
    wedderburn ω (-x) = -wedderburn ω x := by
  apply Wedderburn.ext
  · rfl
  · change -x.a₀ + OF.finSum (fun k => -x.coeff k) = -(x.a₀ + OF.finSum x.coeff)
    rw [OF.finSum_neg, OF.neg_add]
  · intro _; change (CyclicRing.char ω (n / 2) (-x)).re = -(CyclicRing.char ω (n / 2) x).re
    rw [CyclicRing.char_neg]; rfl
  · intro j; exact CyclicRing.char_neg ω (j.val + 1) x

theorem wedderburn_sub (ω : Cpx F) (x y : CyclicRing F n) :
    wedderburn ω (x - y) = wedderburn ω x - wedderburn ω y := by
  change wedderburn ω (x + (-y)) = wedderburn ω x + (-wedderburn ω y)
  rw [wedderburn_add, wedderburn_neg]

theorem wedderburn_smul (ω : Cpx F) (c : F) (x : CyclicRing F n) :
    wedderburn ω (CyclicRing.smul c x) = Wedderburn.smul c (wedderburn ω x) := by
  apply Wedderburn.ext
  · rfl
  · change c * x.a₀ + OF.finSum (fun k => c * x.coeff k) = c * (x.a₀ + OF.finSum x.coeff)
    rw [OF.finSum_mul_left, OF.left_distrib]
  · intro _; change (CyclicRing.char ω (n / 2) (CyclicRing.smul c x)).re =
                    c * (CyclicRing.char ω (n / 2) x).re
    rw [CyclicRing.char_smul]; rfl
  · intro j; exact CyclicRing.char_smul ω (j.val + 1) c x

theorem wedderburn_mul {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x y : CyclicRing F n) :
    wedderburn ω (x * y) = wedderburn ω x * wedderburn ω y := by
  apply Wedderburn.ext
  · rfl
  · -- r1 = char ω 0
    have hchar0 : ∀ z : CyclicRing F n, CyclicRing.char ω 0 z = Cpx.ofF (z.a₀ + OF.finSum z.coeff) := by
      intro z; unfold CyclicRing.char
      apply Cpx.ext
      · change z.a₀ + (OF.finSum (fun k : Fin n => Cpx.smul (z.coeff k) (Cpx.pow ω (0 * k.val)))).re = _
        rw [Cpx.finSum_re]; congr 1
        apply OF.finSum_congr; intro k
        rw [Nat.zero_mul]; exact OF.mul_one (z.coeff k)
      · change (0 : F) + (OF.finSum (fun k : Fin n => Cpx.smul (z.coeff k) (Cpx.pow ω (0 * k.val)))).im = 0
        rw [OF.zero_add, Cpx.finSum_im]
        calc OF.finSum (fun k : Fin n => (Cpx.smul (z.coeff k) (Cpx.pow ω (0 * k.val))).im)
            = OF.finSum (fun _ : Fin n => (0 : F)) := OF.finSum_congr (fun k => by
                rw [Nat.zero_mul]; exact OF.mul_zero (z.coeff k))
          _ = 0 := OF.finSum_zero n
    have hm0 := CyclicRing.char_mul hω 0 x y
    rw [hchar0 (x * y), hchar0 x, hchar0 y] at hm0
    have hre := congrArg Cpx.re hm0
    change (x * y).a₀ + OF.finSum (x * y).coeff =
           (x.a₀ + OF.finSum x.coeff) * (y.a₀ + OF.finSum y.coeff) - 0 * 0 at hre
    rw [OF.mul_zero, OF.sub_zero] at hre; exact hre
  · intro i
    have heven : n % 2 = 0 := by
      have hi := i.isLt; unfold halfDim at hi
      by_cases h : n % 2 = 0
      · exact h
      · exfalso; split at hi
        · exact h ‹_›
        · exact Nat.not_lt_zero _ hi
    have hm := CyclicRing.char_mul hω (n / 2) x y
    have hre := congrArg Cpx.re hm
    change (CyclicRing.char ω (n / 2) (x * y)).re =
           (CyclicRing.char ω (n / 2) x).re * (CyclicRing.char ω (n / 2) y).re -
           (CyclicRing.char ω (n / 2) x).im * (CyclicRing.char ω (n / 2) y).im at hre
    rw [CyclicRing.char_half_im_zero hω heven x, OF.zero_mul, OF.sub_zero] at hre
    exact hre
  · intro j; exact CyclicRing.char_mul hω (j.val + 1) x y

theorem wedderburn_star {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    wedderburn ω (CyclicRing.star x) = Wedderburn.starW (wedderburn ω x) := by
  apply Wedderburn.ext
  · rfl
  · have hchar0 : ∀ z : CyclicRing F n, CyclicRing.char ω 0 z = Cpx.ofF (z.a₀ + OF.finSum z.coeff) := by
      intro z; unfold CyclicRing.char
      apply Cpx.ext
      · change z.a₀ + (OF.finSum (fun k : Fin n => Cpx.smul (z.coeff k) (Cpx.pow ω (0 * k.val)))).re = _
        rw [Cpx.finSum_re]; congr 1
        apply OF.finSum_congr; intro k; rw [Nat.zero_mul]; exact OF.mul_one _
      · change (0 : F) + (OF.finSum (fun k : Fin n => Cpx.smul (z.coeff k) (Cpx.pow ω (0 * k.val)))).im = 0
        rw [OF.zero_add, Cpx.finSum_im]
        calc OF.finSum (fun k : Fin n => (Cpx.smul (z.coeff k) (Cpx.pow ω (0 * k.val))).im)
            = OF.finSum (fun _ : Fin n => (0 : F)) := OF.finSum_congr (fun k => by rw [Nat.zero_mul]; exact OF.mul_zero _)
          _ = 0 := OF.finSum_zero n
    have hs0 := CyclicRing.char_star hω 0 x
    rw [hchar0 (CyclicRing.star x), hchar0 x] at hs0
    exact congrArg Cpx.re hs0
  · intro _
    have h := congrArg Cpx.re (CyclicRing.char_star hω (n / 2) x)
    exact h
  · intro j; exact CyclicRing.char_star hω (j.val + 1) x

theorem fullChar_wedderburn {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) (m : Fin n) :
    fullChar n (wedderburn ω x) m = CyclicRing.char ω m.val x := by
  unfold fullChar
  split
  · rename_i h0
    rw [h0]
    unfold CyclicRing.char
    apply Cpx.ext
    · change x.a₀ + OF.finSum x.coeff = x.a₀ + (OF.finSum (fun k : Fin n => Cpx.smul (x.coeff k) (Cpx.pow ω (0 * k.val)))).re
      rw [Cpx.finSum_re]; congr 1; apply OF.finSum_congr; intro k; rw [Nat.zero_mul]; exact (OF.mul_one _).symm
    · change (0 : F) = 0 + (OF.finSum (fun k : Fin n => Cpx.smul (x.coeff k) (Cpx.pow ω (0 * k.val)))).im
      rw [OF.zero_add, Cpx.finSum_im]
      symm
      calc OF.finSum (fun k : Fin n => (Cpx.smul (x.coeff k) (Cpx.pow ω (0 * k.val))).im)
          = OF.finSum (fun _ : Fin n => (0 : F)) := OF.finSum_congr (fun k => by rw [Nat.zero_mul]; exact OF.mul_zero _)
        _ = 0 := OF.finSum_zero n
  · rename_i h0
    split
    · rename_i hlt
      change CyclicRing.char ω (m.val - 1 + 1) x = CyclicRing.char ω m.val x
      have : m.val - 1 + 1 = m.val := by omega
      rw [this]
    · rename_i hlt
      split
      · rename_i heq
        have heven : n % 2 = 0 := by omega
        have hmhalf : n / 2 = m.val := by omega
        apply Cpx.ext
        · change (CyclicRing.char ω (n / 2) x).re = (CyclicRing.char ω m.val x).re
          rw [hmhalf]
        · change (0 : F) = (CyclicRing.char ω m.val x).im
          rw [← hmhalf, CyclicRing.char_half_im_zero hω heven x]
      · rename_i heq
        change Cpx.conj (CyclicRing.char ω (n - m.val - 1 + 1) x) = CyclicRing.char ω m.val x
        have hm1 : n - m.val - 1 + 1 = n - m.val := by omega
        rw [hm1]
        have hsym := CyclicRing.char_conj_symm hω (n - m.val) x
        have hidx : (n - (n - m.val) % n) % n = m.val := by
          have hlt1 : n - m.val < n := by omega
          rw [Nat.mod_eq_of_lt hlt1]
          have : n - (n - m.val) = m.val := by omega
          rw [this, Nat.mod_eq_of_lt m.isLt]
        rw [hidx] at hsym; exact hsym.symm

theorem invWedderburn_wedderburn {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    invWedderburn ω (wedderburn ω x) = x := by
  apply CyclicRing.ext
  · rfl
  intro k
  unfold invWedderburn
  dsimp only
  have hsum : OF.finSum (fun m : Fin n =>
      (fullChar n (wedderburn ω x) m - Cpx.ofF x.a₀) * Cpx.conj (Cpx.pow ω (m.val * k.val))) =
      Cpx.ofF (OF.ofNat n * x.coeff k) := by
    have h1 : OF.finSum (fun m : Fin n =>
        (fullChar n (wedderburn ω x) m - Cpx.ofF x.a₀) * Cpx.conj (Cpx.pow ω (m.val * k.val))) =
      OF.finSum (fun m : Fin n =>
        (OF.finSum (fun j : Fin n => Cpx.smul (x.coeff j) (Cpx.pow ω (m.val * j.val)))) *
        Cpx.conj (Cpx.pow ω (m.val * k.val))) := by
      apply Cpx.finSum_congr; intro m
      rw [fullChar_wedderburn hω x m]
      unfold CyclicRing.char
      rw [Cpx.sub_eq_add_neg, Cpx.add_comm (Cpx.ofF x.a₀), Cpx.add_assoc,
          Cpx.add_neg_cancel, Cpx.add_zero]
    rw [h1]
    have h2 : OF.finSum (fun m : Fin n =>
        (OF.finSum (fun j : Fin n => Cpx.smul (x.coeff j) (Cpx.pow ω (m.val * j.val)))) *
        Cpx.conj (Cpx.pow ω (m.val * k.val))) =
      OF.finSum (fun j : Fin n =>
        Cpx.ofF (x.coeff j) * OF.finSum (fun m : Fin n => Cpx.pow ω ((j.val + n - k.val) * m.val))) := by
      have hdist : ∀ m : Fin n,
          (OF.finSum (fun j : Fin n => Cpx.smul (x.coeff j) (Cpx.pow ω (m.val * j.val)))) *
          Cpx.conj (Cpx.pow ω (m.val * k.val)) =
          OF.finSum (fun j : Fin n => Cpx.ofF (x.coeff j) * Cpx.pow ω ((j.val + n - k.val) * m.val)) := by
        intro m
        rw [← Cpx.finSum_mul_right]
        apply Cpx.finSum_congr; intro j
        rw [Cpx.smul_eq_ofF_mul, Cpx.mul_assoc]
        congr 1
        rw [Cpx.primRoot_conj_eq_pow hω, ← Cpx.pow_add,
            ← Cpx.primRoot_pow_mod hω, ← Cpx.primRoot_pow_mod hω ((j.val + n - k.val) * m.val)]
        have hmod : (m.val * j.val + (n - (m.val * k.val) % n) % n) % n =
                    ((j.val + n - k.val) * m.val) % n := by
          have hk := k.isLt
          have h1' : (m.val * k.val + (n - (m.val * k.val) % n) % n) % n = 0 := by
            rw [Nat.add_mod (m.val * k.val), Nat.mod_mod]
            by_cases h0 : (m.val * k.val) % n = 0
            · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
            · have hlt : n - (m.val * k.val) % n < n := Nat.sub_lt hω.hn (Nat.pos_of_ne_zero h0)
              rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hω.hn)), Nat.mod_self]
          have h2' : ((j.val + n - k.val) * m.val + m.val * k.val) % n = (m.val * j.val) % n := by
            have heq : (j.val + n - k.val) * m.val + m.val * k.val = m.val * j.val + n * m.val := by
              have : j.val + n - k.val + k.val = j.val + n := by omega
              calc (j.val + n - k.val) * m.val + m.val * k.val
                  = (j.val + n - k.val) * m.val + k.val * m.val := by rw [Nat.mul_comm m.val k.val]
                _ = (j.val + n - k.val + k.val) * m.val := (Nat.add_mul _ _ _).symm
                _ = (j.val + n) * m.val := by rw [this]
                _ = j.val * m.val + n * m.val := Nat.add_mul _ _ _
                _ = m.val * j.val + n * m.val := by rw [Nat.mul_comm j.val m.val]
            rw [heq, Nat.mul_comm n m.val, Nat.add_mul_mod_self_right]
          have h3' : (((j.val + n - k.val) * m.val) % n + (m.val * k.val) % n) % n = (m.val * j.val) % n := by
            rw [← Nat.add_mod]; exact h2'
          have h4' : ((m.val * j.val + (n - (m.val * k.val) % n) % n) % n + (m.val * k.val) % n) % n = (m.val * j.val) % n := by
            rw [← Nat.add_mod, Nat.add_assoc, Nat.add_comm ((n - (m.val * k.val) % n) % n),
                Nat.add_mod (m.val * j.val), h1', Nat.add_zero, Nat.mod_mod]
          have ha := Nat.mod_lt (m.val * j.val + (n - (m.val * k.val) % n) % n) hω.hn
          have hb := Nat.mod_lt ((j.val + n - k.val) * m.val) hω.hn
          have hc := Nat.mod_lt (m.val * k.val) hω.hn
          exact CyclicRing.nat_add_mod_cancel_right ha hb hc (h4'.trans h3'.symm)
        rw [hmod]
      rw [Cpx.finSum_congr hdist, Cpx.finSum_swap]
      apply Cpx.finSum_congr; intro j
      exact Cpx.finSum_mul_left _ _
    rw [h2]
    have horth : ∀ j : Fin n,
        Cpx.ofF (x.coeff j) * OF.finSum (fun m : Fin n => Cpx.pow ω ((j.val + n - k.val) * m.val)) =
        if j = k then Cpx.ofF (OF.ofNat n * x.coeff k) else 0 := by
      intro j
      rw [Cpx.primRoot_sum_pow hω (j.val + n - k.val)]
      by_cases hjk : j = k
      · subst hjk
        have hmod0 : (j.val + n - j.val) % n = 0 := by
          have : j.val + n - j.val = n := by omega
          rw [this, Nat.mod_self]
        simp only [hmod0, ↓reduceIte]
        exact Cpx.ext (by change x.coeff j * OF.ofNat n - 0 * 0 = OF.ofNat n * x.coeff j; rw [OF.mul_zero, OF.sub_zero, OF.mul_comm])
                      (by change x.coeff j * 0 + 0 * OF.ofNat n = 0; rw [OF.mul_zero, OF.zero_mul, OF.add_zero])
      · have hmodne : (j.val + n - k.val) % n ≠ 0 := by
          intro h0
          have hj := j.isLt; have hk := k.isLt
          have hveq : j.val = k.val := by
            by_cases hle : k.val ≤ j.val
            · have heq : j.val + n - k.val = (j.val - k.val) + n := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
          exact hjk (Fin.ext hveq)
        simp only [hmodne, hjk, ↓reduceIte, Cpx.mul_zero]
    rw [Cpx.finSum_congr horth]
    apply Cpx.ext
    · rw [Cpx.finSum_re]
      have hcongr : ∀ j : Fin n,
          (if j = k then Cpx.ofF (OF.ofNat n * x.coeff k) else (0 : Cpx F)).re =
          (if j = k then OF.ofNat n * x.coeff k else 0) := by
        intro j; split <;> rfl
      rw [OF.finSum_congr hcongr]; exact OF.finSum_single k _
    · rw [Cpx.finSum_im]
      have hcongr : ∀ j : Fin n,
          (if j = k then Cpx.ofF (OF.ofNat n * x.coeff k) else (0 : Cpx F)).im = (0 : F) := by
        intro j; split <;> rfl
      rw [OF.finSum_congr hcongr]; exact OF.finSum_zero n
  change (OF.finSum (fun m : Fin n =>
      (fullChar n (wedderburn ω x) m - Cpx.ofF x.a₀) * Cpx.conj (Cpx.pow ω (m.val * k.val)))).re / OF.ofNat n = x.coeff k
  rw [hsum]
  change (OF.ofNat n * x.coeff k) / OF.ofNat n = x.coeff k
  rw [OF.mul_comm, OF.mul_div_cancel (x.coeff k) (OF.ofNat n) (OF.ofNat_ne_zero hω.hn)]

theorem fullChar_conj_symm {w : Wedderburn F n} (hn : 0 < n) (m : Fin n) :
    fullChar n w ⟨(n - m.val) % n, Nat.mod_lt _ hn⟩ = Cpx.conj (fullChar n w m) := by
  unfold fullChar
  dsimp only
  by_cases h0 : m.val = 0
  · have h0' : (n - 0) % n = 0 := by rw [Nat.sub_zero, Nat.mod_self]
    simp only [h0, h0', ↓reduceDIte]
    exact Cpx.ext rfl (by change (0 : F) = -0; exact OF.neg_zero.symm)
  · have hsub_lt : n - m.val < n := Nat.sub_lt hn (Nat.pos_of_ne_zero h0)
    have hmod : (n - m.val) % n = n - m.val := Nat.mod_eq_of_lt hsub_lt
    have hne0' : (n - m.val) % n ≠ 0 := by rw [hmod]; omega
    simp only [h0, hne0', ↓reduceDIte]
    by_cases hlt : 2 * m.val < n
    · have hnotlt' : ¬ (2 * ((n - m.val) % n) < n) := by rw [hmod]; omega
      have hnoteq' : ¬ (2 * ((n - m.val) % n) = n) := by rw [hmod]; omega
      simp only [hlt, hnotlt', hnoteq', ↓reduceDIte]
      congr 1; congr 1; apply Fin.ext; dsimp only; rw [hmod]; omega
    · by_cases heq : 2 * m.val = n
      · have heq' : 2 * ((n - m.val) % n) = n := by rw [hmod]; omega
        simp only [heq, heq', Nat.lt_irrefl, ↓reduceDIte]
        exact Cpx.ext rfl (by change (0 : F) = -0; exact OF.neg_zero.symm)
      · have hlt' : 2 * ((n - m.val) % n) < n := by rw [hmod]; omega
        simp only [hlt, heq, hlt', ↓reduceDIte, Cpx.conj_conj]
        have hidx : (⟨(n - m.val) % n - 1, by unfold cpxDim; omega⟩ : Fin (cpxDim n)) =
                    ⟨n - m.val - 1, by unfold cpxDim; omega⟩ := by
          apply Fin.ext; dsimp only; rw [hmod]
        exact congrArg w.cpx hidx

theorem wedderburn_invWedderburn {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (w : Wedderburn F n) :
    wedderburn ω (invWedderburn ω w) = w := by
  -- First show that for every k, the inverse DFT sum is REAL (im = 0)
  have him_zero : ∀ k : Fin n,
      (OF.finSum (fun m : Fin n =>
        (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))).im = 0 := by
    intro k
    let S := OF.finSum (fun m : Fin n =>
        (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))
    have hconj : Cpx.conj S = S := by
      change Cpx.conj (OF.finSum (fun m : Fin n =>
        (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))) =
        OF.finSum (fun m : Fin n =>
        (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))
      rw [Cpx.finSum_conj]
      rw [← CyclicRing.finSum_rev hω.hn (fun m : Fin n => (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))]
      apply Cpx.finSum_congr; intro m
      rw [Cpx.conj_mul, Cpx.conj_conj, fullChar_conj_symm hω.hn m]
      congr 1
      · rw [Cpx.sub_eq_add_neg, Cpx.sub_eq_add_neg, Cpx.conj_add, Cpx.conj_neg]
        congr 1; exact Cpx.ext rfl (by change -(-0 : F) = -0; rw [OF.neg_zero, OF.neg_zero])
      · rw [Cpx.primRoot_conj_eq_pow hω, ← Cpx.primRoot_pow_mod hω (m.val * k.val)]
        have hmod : (m.val * k.val) % n = (n - (((n - m.val) % n) * k.val) % n) % n := by
          have hsum : (m.val * k.val + ((n - m.val) % n) * k.val) % n = 0 := by
            rw [← Nat.add_mul, Nat.mul_mod]
            have hm : (m.val + (n - m.val) % n) % n = 0 := by
              by_cases hm0 : m.val = 0
              · rw [hm0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
              · have hlt : n - m.val < n := Nat.sub_lt hω.hn (Nat.pos_of_ne_zero hm0)
                rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le (Nat.le_of_lt m.isLt), Nat.mod_self]
            rw [hm, Nat.zero_mul, Nat.zero_mod]
          have hmod_sum : ((m.val * k.val) % n + (((n - m.val) % n) * k.val) % n) % n = 0 := by
            rw [← Nat.add_mod]; exact hsum
          have ha := Nat.mod_lt (m.val * k.val) hω.hn
          have hb := Nat.mod_lt (((n - m.val) % n) * k.val) hω.hn
          by_cases hb0 : (((n - m.val) % n) * k.val) % n = 0
          · rw [hb0, Nat.add_zero, Nat.mod_eq_of_lt ha] at hmod_sum
            rw [hb0, Nat.sub_zero, Nat.mod_self, hmod_sum]
          · have hgt : (m.val * k.val) % n + (((n - m.val) % n) * k.val) % n = n :=
              CyclicRing.nat_add_mod_eq_zero_of_lt ha hb hmod_sum hb0
            have hsub : n - (((n - m.val) % n) * k.val) % n = (m.val * k.val) % n := by omega
            rw [hsub, Nat.mod_eq_of_lt ha]
        rw [hmod]
    have him : -S.im = S.im := congrArg Cpx.im hconj
    have h2 : S.im + S.im = 0 := by
      have := congrArg (· + S.im) him
      rw [OF.neg_add_cancel] at this; exact this.symm
    have hfac : ((1 : F) + 1) * S.im = 0 := by rw [OF.right_distrib, OF.one_mul]; exact h2
    rcases OF.mul_eq_zero hfac with htwo | h0
    · exact absurd htwo OF.two_ne_zero
    · exact h0
  -- Now compute char ω l (invWedderburn ω w) = fullChar n w l for every l : Fin n
  have hchar_eq : ∀ l : Fin n, CyclicRing.char ω l.val (invWedderburn ω w) = fullChar n w l := by
    intro l
    unfold CyclicRing.char invWedderburn
    dsimp only
    have hofF : ∀ k : Fin n,
        Cpx.ofF ((OF.finSum (fun m : Fin n =>
          (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))).re / OF.ofNat n) =
        Cpx.smul (OrderedField.inv (OF.ofNat n)) (OF.finSum (fun m : Fin n =>
          (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))) := by
      intro k
      apply Cpx.ext
      · change _ / OF.ofNat n = OrderedField.inv (OF.ofNat n) * _
        rw [OF.div_eq_mul_inv, OF.mul_comm]
      · change (0 : F) = OrderedField.inv (OF.ofNat n) * _
        rw [him_zero k, OF.mul_zero]
    have hsum : OF.finSum (fun k : Fin n =>
        Cpx.smul ((OF.finSum (fun m : Fin n =>
          (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))).re / OF.ofNat n)
          (Cpx.pow ω (l.val * k.val))) =
        fullChar n w l - Cpx.ofF w.r0 := by
      have hstep1 : OF.finSum (fun k : Fin n =>
          Cpx.smul ((OF.finSum (fun m : Fin n =>
            (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))).re / OF.ofNat n)
            (Cpx.pow ω (l.val * k.val))) =
          Cpx.ofF (OrderedField.inv (OF.ofNat n)) *
          OF.finSum (fun m : Fin n =>
            (fullChar n w m - Cpx.ofF w.r0) *
            OF.finSum (fun k : Fin n => Cpx.pow ω ((l.val + n - m.val) * k.val))) := by
        rw [← Cpx.finSum_mul_left]
        have hinner : ∀ k : Fin n,
            Cpx.smul ((OF.finSum (fun m : Fin n =>
              (fullChar n w m - Cpx.ofF w.r0) * Cpx.conj (Cpx.pow ω (m.val * k.val)))).re / OF.ofNat n)
              (Cpx.pow ω (l.val * k.val)) =
            Cpx.ofF (OrderedField.inv (OF.ofNat n)) *
            OF.finSum (fun m : Fin n =>
              (fullChar n w m - Cpx.ofF w.r0) * Cpx.pow ω ((l.val + n - m.val) * k.val)) := by
          intro k
          rw [Cpx.smul_eq_ofF_mul, hofF k, Cpx.smul_eq_ofF_mul, Cpx.mul_assoc]
          congr 1
          rw [← Cpx.finSum_mul_right]
          apply Cpx.finSum_congr; intro m
          rw [Cpx.mul_assoc]; congr 1
          rw [Cpx.primRoot_conj_eq_pow hω, ← Cpx.pow_add,
              ← Cpx.primRoot_pow_mod hω, ← Cpx.primRoot_pow_mod hω ((l.val + n - m.val) * k.val)]
          have hmod : ((n - (m.val * k.val) % n) % n + l.val * k.val) % n =
                      ((l.val + n - m.val) * k.val) % n := by
            have hm := m.isLt
            have h1' : (m.val * k.val + (n - (m.val * k.val) % n) % n) % n = 0 := by
              rw [Nat.add_mod (m.val * k.val), Nat.mod_mod]
              by_cases h0 : (m.val * k.val) % n = 0
              · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
              · have hlt : n - (m.val * k.val) % n < n := Nat.sub_lt hω.hn (Nat.pos_of_ne_zero h0)
                rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hω.hn)), Nat.mod_self]
            have h2' : ((l.val + n - m.val) * k.val + m.val * k.val) % n = (l.val * k.val) % n := by
              have heq : (l.val + n - m.val) * k.val + m.val * k.val = l.val * k.val + n * k.val := by
                have : l.val + n - m.val + m.val = l.val + n := by omega
                rw [← Nat.add_mul, this, Nat.add_mul]
              rw [heq, Nat.mul_comm n k.val, Nat.add_mul_mod_self_right]
            have h3' : (((l.val + n - m.val) * k.val) % n + (m.val * k.val) % n) % n = (l.val * k.val) % n := by
              rw [← Nat.add_mod]; exact h2'
            have h4' : (((n - (m.val * k.val) % n) % n + l.val * k.val) % n + (m.val * k.val) % n) % n = (l.val * k.val) % n := by
              rw [← Nat.add_mod, Nat.add_comm ((n - (m.val * k.val) % n) % n), Nat.add_assoc,
                  Nat.add_comm ((n - (m.val * k.val) % n) % n), Nat.add_mod (l.val * k.val),
                  h1', Nat.add_zero, Nat.mod_mod]
            have ha := Nat.mod_lt ((n - (m.val * k.val) % n) % n + l.val * k.val) hω.hn
            have hb := Nat.mod_lt ((l.val + n - m.val) * k.val) hω.hn
            have hc := Nat.mod_lt (m.val * k.val) hω.hn
            exact CyclicRing.nat_add_mod_cancel_right ha hb hc (h4'.trans h3'.symm)
          rw [hmod]
        rw [Cpx.finSum_congr hinner, Cpx.finSum_mul_left, Cpx.finSum_swap]
        rw [← Cpx.finSum_mul_left]
        apply Cpx.finSum_congr; intro m; rw [Cpx.finSum_mul_left]
      rw [hstep1]
      have horth : ∀ m : Fin n,
          (fullChar n w m - Cpx.ofF w.r0) * OF.finSum (fun k : Fin n => Cpx.pow ω ((l.val + n - m.val) * k.val)) =
          if m = l then (fullChar n w l - Cpx.ofF w.r0) * Cpx.ofF (OF.ofNat n) else 0 := by
        intro m
        rw [Cpx.primRoot_sum_pow hω (l.val + n - m.val)]
        by_cases hml : m = l
        · subst hml
          have hmod0 : (m.val + n - m.val) % n = 0 := by
            have : m.val + n - m.val = n := by omega
            rw [this, Nat.mod_self]
          simp only [hmod0, ↓reduceIte]
        · have hmodne : (l.val + n - m.val) % n ≠ 0 := by
            intro h0
            have hm := m.isLt; have hl := l.isLt
            have hveq : m.val = l.val := by
              by_cases hle : m.val ≤ l.val
              · have heq : l.val + n - m.val = (l.val - m.val) + n := by omega
                rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
            exact hml (Fin.ext hveq)
          simp only [hmodne, hml, ↓reduceIte, Cpx.mul_zero]
      rw [Cpx.finSum_congr horth]
      have hsing : OF.finSum (fun m : Fin n =>
          if m = l then (fullChar n w l - Cpx.ofF w.r0) * Cpx.ofF (OF.ofNat n) else (0 : Cpx F)) =
          (fullChar n w l - Cpx.ofF w.r0) * Cpx.ofF (OF.ofNat n) := by
        apply Cpx.ext
        · rw [Cpx.finSum_re]
          have hcongr : ∀ m : Fin n,
              (if m = l then (fullChar n w l - Cpx.ofF w.r0) * Cpx.ofF (OF.ofNat n) else (0 : Cpx F)).re =
              (if m = l then ((fullChar n w l - Cpx.ofF w.r0) * Cpx.ofF (OF.ofNat n)).re else 0) := by
            intro m; split <;> rfl
          rw [OF.finSum_congr hcongr]; exact OF.finSum_single l _
        · rw [Cpx.finSum_im]
          have hcongr : ∀ m : Fin n,
              (if m = l then (fullChar n w l - Cpx.ofF w.r0) * Cpx.ofF (OF.ofNat n) else (0 : Cpx F)).im =
              (if m = l then ((fullChar n w l - Cpx.ofF w.r0) * Cpx.ofF (OF.ofNat n)).im else 0) := by
            intro m; split <;> rfl
          rw [OF.finSum_congr hcongr]; exact OF.finSum_single l _
      rw [hsing, Cpx.mul_comm (Cpx.ofF (OrderedField.inv (OF.ofNat n))), Cpx.mul_assoc]
      have hinv1 : Cpx.ofF (OF.ofNat (F := F) n) * Cpx.ofF (OrderedField.inv (OF.ofNat (F := F) n)) = 1 := by
        apply Cpx.ext
        · change (OF.ofNat (F := F) n) * OrderedField.inv (OF.ofNat (F := F) n) - 0 * 0 = 1
          rw [OF.mul_zero, OF.sub_zero, OF.mul_inv_cancel _ (OF.ofNat_ne_zero hω.hn)]
        · change (OF.ofNat (F := F) n) * 0 + 0 * OrderedField.inv (OF.ofNat (F := F) n) = 0
          rw [OF.mul_zero, OF.zero_mul, OF.add_zero]
      rw [hinv1, Cpx.mul_one]
    rw [hsum, Cpx.sub_eq_add_neg, Cpx.add_comm (fullChar n w l), ← Cpx.add_assoc,
        Cpx.add_neg_cancel, Cpx.zero_add]
  apply Wedderburn.ext
  · rfl
  · have h0 := hchar_eq ⟨0, hω.hn⟩
    unfold fullChar at h0; simp only [↓reduceDIte] at h0
    have hre := congrArg Cpx.re h0
    unfold CyclicRing.char at hre
    change (invWedderburn ω w).a₀ + (OF.finSum (fun k : Fin n => Cpx.smul ((invWedderburn ω w).coeff k) (Cpx.pow ω (0 * k.val)))).re = w.r1 at hre
    rw [Cpx.finSum_re] at hre
    have hcongr : OF.finSum (fun k : Fin n => (Cpx.smul ((invWedderburn ω w).coeff k) (Cpx.pow ω (0 * k.val))).re) =
                  OF.finSum (invWedderburn ω w).coeff :=
      OF.finSum_congr (fun k => by rw [Nat.zero_mul]; exact OF.mul_one _)
    rw [hcongr] at hre; exact hre
  · intro i
    have heven : n % 2 = 0 := by
      have hi := i.isLt; unfold halfDim at hi
      by_cases h : n % 2 = 0
      · exact h
      · exfalso; split at hi
        · exact h ‹_›
        · exact Nat.not_lt_zero _ hi
    have hlt : n / 2 < n := Nat.div_lt_self hω.hn (by omega)
    have hh := hchar_eq ⟨n / 2, hlt⟩
    unfold fullChar at hh; dsimp only at hh
    have hne0 : n / 2 ≠ 0 := by omega
    have heq2 : 2 * (n / 2) = n := by omega
    simp only [hne0, heq2, Nat.lt_irrefl, ↓reduceDIte] at hh
    have hre := congrArg Cpx.re hh
    have hi0 : i = ⟨0, by unfold halfDim; simp only [heven, ↓reduceIte]; decide⟩ := by
      apply Fin.ext; dsimp only; have hi := i.isLt; unfold halfDim at hi
      simp only [heven, ↓reduceIte] at hi; omega
    rw [hi0]; exact hre
  · intro j
    have hjlt : j.val + 1 < n := by have := j.isLt; unfold cpxDim at this; omega
    have hc := hchar_eq ⟨j.val + 1, hjlt⟩
    unfold fullChar at hc; dsimp only at hc
    have hne0 : j.val + 1 ≠ 0 := by omega
    have h2lt : 2 * (j.val + 1) < n := by have := j.isLt; unfold cpxDim at this; omega
    simp only [hne0, h2lt, ↓reduceDIte] at hc
    have hjeq : (⟨j.val + 1 - 1, by unfold cpxDim; omega⟩ : Fin (cpxDim n)) = j := Fin.ext (by dsimp only; omega)
    rw [hjeq] at hc; exact hc

-- Ring laws of CyclicRing F n via Wedderburn isomorphism
theorem cyclicRing_mul_comm {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x y : CyclicRing F n) :
    x * y = y * x := by
  rw [← invWedderburn_wedderburn hω (x * y), ← invWedderburn_wedderburn hω (y * x),
      wedderburn_mul hω, wedderburn_mul hω, Wedderburn.mul_comm]

theorem cyclicRing_mul_assoc {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x y z : CyclicRing F n) :
    (x * y) * z = x * (y * z) := by
  rw [← invWedderburn_wedderburn hω ((x * y) * z), ← invWedderburn_wedderburn hω (x * (y * z)),
      wedderburn_mul hω, wedderburn_mul hω, wedderburn_mul hω, wedderburn_mul hω, Wedderburn.mul_assoc]

theorem cyclicRing_one_mul {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    1 * x = x := by
  rw [← invWedderburn_wedderburn hω (1 * x), wedderburn_mul hω, wedderburn_one,
      Wedderburn.one_mul, invWedderburn_wedderburn hω]

theorem cyclicRing_mul_one {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    x * 1 = x := by rw [cyclicRing_mul_comm hω]; exact cyclicRing_one_mul hω x

theorem cyclicRing_left_distrib {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x y z : CyclicRing F n) :
    x * (y + z) = x * y + x * z := by
  rw [← invWedderburn_wedderburn hω (x * (y + z)), ← invWedderburn_wedderburn hω (x * y + x * z),
      wedderburn_mul hω, wedderburn_add, wedderburn_add, wedderburn_mul hω, wedderburn_mul hω,
      Wedderburn.left_distrib]

theorem cyclicRing_right_distrib {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x y z : CyclicRing F n) :
    (x + y) * z = x * z + y * z := by
  rw [cyclicRing_mul_comm hω, cyclicRing_left_distrib hω,
      cyclicRing_mul_comm hω z x, cyclicRing_mul_comm hω z y]

theorem cyclicRing_mul_zero {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    x * 0 = 0 := by
  rw [← invWedderburn_wedderburn hω (x * 0), wedderburn_mul hω, wedderburn_zero,
      Wedderburn.mul_zero, ← wedderburn_zero ω, invWedderburn_wedderburn hω]

theorem cyclicRing_zero_mul {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    0 * x = 0 := by rw [cyclicRing_mul_comm hω]; exact cyclicRing_mul_zero hω x

theorem cyclicRing_mul_neg {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x y : CyclicRing F n) :
    x * (-y) = -(x * y) := by
  rw [← invWedderburn_wedderburn hω (x * (-y)), ← invWedderburn_wedderburn hω (-(x * y)),
      wedderburn_mul hω, wedderburn_neg, wedderburn_neg, wedderburn_mul hω, Wedderburn.mul_neg]

theorem cyclicRing_neg_mul {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x y : CyclicRing F n) :
    (-x) * y = -(x * y) := by rw [cyclicRing_mul_comm hω, cyclicRing_mul_neg hω, cyclicRing_mul_comm hω]

theorem cyclicRing_smul_mul {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (c : F) (x y : CyclicRing F n) :
    CyclicRing.smul c (x * y) = CyclicRing.smul c x * y := by
  rw [← invWedderburn_wedderburn hω (CyclicRing.smul c (x * y)),
      ← invWedderburn_wedderburn hω (CyclicRing.smul c x * y),
      wedderburn_smul, wedderburn_mul hω, wedderburn_mul hω, wedderburn_smul]
  congr 1
  apply Wedderburn.ext
  · exact (OF.mul_assoc c (wedderburn ω x).r0 (wedderburn ω y).r0).symm
  · exact (OF.mul_assoc c (wedderburn ω x).r1 (wedderburn ω y).r1).symm
  · intro i; exact (OF.mul_assoc c ((wedderburn ω x).rHalf i) ((wedderburn ω y).rHalf i)).symm
  · intro j
    change Cpx.smul c ((wedderburn ω x).cpx j * (wedderburn ω y).cpx j) =
           Cpx.smul c ((wedderburn ω x).cpx j) * (wedderburn ω y).cpx j
    rw [Cpx.smul_eq_ofF_mul, Cpx.smul_eq_ofF_mul, Cpx.mul_assoc]

-- Bi-Lipschitz equivalence of coeffNorm and wedNorm
theorem wedNorm_le_two_coeffNorm {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    Wedderburn.wedNorm (wedderburn ω x) ≤ (1 + 1) * CyclicRing.coeffNorm x := by
  have hchar_bd : ∀ m : Nat, Cpx.cnorm (CyclicRing.char ω m x) ≤ (1 + 1) * CyclicRing.coeffNorm x := by
    intro m
    unfold CyclicRing.char CyclicRing.coeffNorm
    have hsum_bd : Cpx.cnorm (OF.finSum (fun k : Fin n => Cpx.smul (x.coeff k) (Cpx.pow ω (m * k.val)))) ≤
                   (1 + 1) * OF.finSum (fun k : Fin n => OF.abs (x.coeff k)) := by
      have htri : ∀ {r : Nat} (f : Fin r → Cpx F),
          Cpx.cnorm (OF.finSum f) ≤ OF.finSum (fun i => Cpx.cnorm (f i)) := by
        intro r f
        induction r with
        | zero => change Cpx.cnorm (0 : Cpx F) ≤ 0; rw [Cpx.cnorm_zero]; exact OF.le_refl 0
        | succ d ih =>
          change Cpx.cnorm (OF.finSum (fun i : Fin d => f i.castSucc) + f (Fin.last d)) ≤
                 OF.finSum (fun i : Fin d => Cpx.cnorm (f i.castSucc)) + Cpx.cnorm (f (Fin.last d))
          exact OF.le_trans (Cpx.cnorm_add _ _) (OF.add_le_add (ih _) (OF.le_refl _))
      have h1 := htri (fun k : Fin n => Cpx.smul (x.coeff k) (Cpx.pow ω (m * k.val)))
      have h2 : OF.finSum (fun k : Fin n => Cpx.cnorm (Cpx.smul (x.coeff k) (Cpx.pow ω (m * k.val)))) ≤
                OF.finSum (fun k : Fin n => (1 + 1) * OF.abs (x.coeff k)) := by
        apply OF.finSum_le; intro k
        rw [Cpx.cnorm_smul, OF.mul_comm (1 + 1)]
        exact OF.mul_le_mul_of_nonneg_left
          (Cpx.cnorm_le_two_of_normSq_one (Cpx.normSq_pow ω _ hω.unit)) (OF.abs_nonneg _)
      rw [OF.finSum_mul_left] at h2
      exact OF.le_trans h1 h2
    have h0_bd : Cpx.cnorm (Cpx.ofF x.a₀) ≤ (1 + 1) * OF.abs x.a₀ := by
      unfold Cpx.cnorm Cpx.ofF; dsimp only; rw [OF.abs_zero, OF.add_zero]
      rw [OF.right_distrib, OF.one_mul]
      have := OF.add_le_add_left (OF.abs_nonneg x.a₀) (OF.abs x.a₀)
      rw [OF.add_zero] at this; exact this
    rw [OF.left_distrib]
    exact OF.le_trans (Cpx.cnorm_add _ _) (OF.add_le_add h0_bd hsum_bd)
  apply Wedderburn.wedNorm_le (OF.mul_nonneg (OF.le_of_lt OF.two_pos) (CyclicRing.coeffNorm_nonneg x))
  · have h1 : OF.abs x.a₀ ≤ CyclicRing.coeffNorm x := by
      unfold CyclicRing.coeffNorm
      have hsnn : (0 : F) ≤ OF.finSum (fun k => OF.abs (x.coeff k)) :=
        OF.finSum_nonneg (fun _ => OF.abs_nonneg _)
      have := OF.add_le_add_left hsnn (OF.abs x.a₀)
      rw [OF.add_zero] at this; exact this
    rw [OF.right_distrib, OF.one_mul]
    exact OF.le_trans h1 (by have := OF.add_le_add_left (CyclicRing.coeffNorm_nonneg x) (CyclicRing.coeffNorm x); rw [OF.add_zero] at this; exact this)
  · change OF.abs (x.a₀ + OF.finSum x.coeff) ≤ _
    have h1 : OF.abs (x.a₀ + OF.finSum x.coeff) ≤ CyclicRing.coeffNorm x :=
      OF.le_trans (OF.abs_add _ _) (OF.add_le_add (OF.le_refl _) (OF.abs_finSum _))
    rw [OF.right_distrib, OF.one_mul]
    exact OF.le_trans h1 (by have := OF.add_le_add_left (CyclicRing.coeffNorm_nonneg x) (CyclicRing.coeffNorm x); rw [OF.add_zero] at this; exact this)
  · intro _; exact OF.le_trans (Cpx.abs_re_le_cnorm _) (hchar_bd (n / 2))
  · intro j; exact hchar_bd (j.val + 1)

theorem coeffNorm_le_const_wedNorm {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    CyclicRing.coeffNorm x ≤ (1 + (1 + 1 + 1 + 1) * OF.ofNat n) * Wedderburn.wedNorm (wedderburn ω x) := by
  let W := Wedderburn.wedNorm (wedderburn ω x)
  have hW : 0 ≤ W := Wedderburn.wedNorm_nonneg _
  have hfc_bd : ∀ m : Fin n, Cpx.cnorm (fullChar n (wedderburn ω x) m) ≤ W := by
    intro m; unfold fullChar
    split
    · unfold Cpx.cnorm Cpx.ofF; dsimp only; rw [OF.abs_zero, OF.add_zero]
      exact Wedderburn.abs_r1_le_wedNorm _
    · split
      · exact Wedderburn.cnorm_cpx_le_wedNorm _ _
      · split
        · unfold Cpx.cnorm Cpx.ofF; dsimp only; rw [OF.abs_zero, OF.add_zero]
          exact Wedderburn.abs_rHalf_le_wedNorm _ _
        · rw [Cpx.cnorm_conj]; exact Wedderburn.cnorm_cpx_le_wedNorm _ _
  have hcoeff_bd : ∀ k : Fin n, OF.abs (x.coeff k) ≤ (1 + 1 + 1 + 1) * W := by
    intro k
    have hx := congrArg (fun z : CyclicRing F n => z.coeff k) (invWedderburn_wedderburn hω x)
    rw [← hx]
    unfold invWedderburn; dsimp only
    rw [OF.div_eq_mul_inv, OF.abs_mul, OF.abs_of_nonneg (OF.le_of_lt (OF.inv_pos (OF.ofNat_pos hω.hn)))]
    have htri : ∀ {r : Nat} (f : Fin r → Cpx F),
        Cpx.cnorm (OF.finSum f) ≤ OF.finSum (fun i => Cpx.cnorm (f i)) := by
      intro r f
      induction r with
      | zero => change Cpx.cnorm (0 : Cpx F) ≤ 0; rw [Cpx.cnorm_zero]; exact OF.le_refl 0
      | succ d ih =>
        change Cpx.cnorm (OF.finSum (fun i : Fin d => f i.castSucc) + f (Fin.last d)) ≤
               OF.finSum (fun i : Fin d => Cpx.cnorm (f i.castSucc)) + Cpx.cnorm (f (Fin.last d))
        exact OF.le_trans (Cpx.cnorm_add _ _) (OF.add_le_add (ih _) (OF.le_refl _))
    have hre_le : OF.abs (OF.finSum (fun m : Fin n =>
        (fullChar n (wedderburn ω x) m - Cpx.ofF x.a₀) * Cpx.conj (Cpx.pow ω (m.val * k.val)))).re ≤
        OF.ofNat n * ((1 + 1 + 1 + 1) * W) := by
      let f : Fin n → Cpx F := fun m =>
        (fullChar n (wedderburn ω x) m - Cpx.ofF x.a₀) * Cpx.conj (Cpx.pow ω (m.val * k.val))
      have h1 : OF.abs (OF.finSum f).re ≤ OF.finSum (fun m => Cpx.cnorm (f m)) :=
        OF.le_trans (Cpx.abs_re_le_cnorm (OF.finSum f)) (htri f)
      have h2 : OF.finSum (fun m : Fin n =>
          Cpx.cnorm ((fullChar n (wedderburn ω x) m - Cpx.ofF x.a₀) * Cpx.conj (Cpx.pow ω (m.val * k.val)))) ≤
          OF.finSum (fun _ : Fin n => (1 + 1 + 1 + 1) * W) := by
        apply OF.finSum_le; intro m
        have hm1 : Cpx.cnorm (fullChar n (wedderburn ω x) m - Cpx.ofF x.a₀) ≤ (1 + 1) * W := by
          have ha0 : Cpx.cnorm (Cpx.ofF x.a₀) ≤ W := by
            unfold Cpx.cnorm Cpx.ofF; dsimp only; rw [OF.abs_zero, OF.add_zero]
            exact Wedderburn.abs_r0_le_wedNorm (wedderburn ω x)
          have hadd : Cpx.cnorm (fullChar n (wedderburn ω x) m - Cpx.ofF x.a₀) ≤ W + W :=
            OF.le_trans (Cpx.cnorm_add (fullChar n (wedderburn ω x) m) (-Cpx.ofF x.a₀))
              (OF.add_le_add (hfc_bd m) (by rw [Cpx.cnorm_neg]; exact ha0))
          have h2W : ((1 : F) + 1) * W = W + W := by rw [OF.right_distrib, OF.one_mul]
          rw [h2W]; exact hadd
        have hm2 : Cpx.cnorm (Cpx.conj (Cpx.pow ω (m.val * k.val))) ≤ 1 + 1 := by
          rw [Cpx.cnorm_conj]
          exact Cpx.cnorm_le_two_of_normSq_one (Cpx.normSq_pow ω _ hω.unit)
        have hm3 := OF.le_trans (Cpx.cnorm_mul _ _)
          (OF.le_trans (OF.mul_le_mul_of_nonneg_right hm1 (Cpx.cnorm_nonneg _))
                       (OF.mul_le_mul_of_nonneg_left hm2 (OF.mul_nonneg (OF.le_of_lt OF.two_pos) hW)))
        have h4 : (1 + 1) * W * (1 + 1) = (1 + 1 + 1 + 1) * W := by
          rw [OF.mul_comm ((1 + 1) * W) (1 + 1), ← OF.mul_assoc ((1 : F) + 1) (1 + 1) W]
          congr 1
          rw [OF.left_distrib ((1 : F) + 1) 1 1, OF.mul_one, ← OF.add_assoc ((1 : F) + 1) 1 1]
        rw [h4] at hm3; exact hm3
      rw [OF.finSum_const] at h2
      exact OF.le_trans h1 h2
    have hmul := OF.mul_le_mul_of_nonneg_right hre_le (OF.le_of_lt (OF.inv_pos (OF.ofNat_pos hω.hn)))
    rw [OF.mul_comm (OF.ofNat n), OF.mul_assoc, OF.mul_inv_cancel _ (OF.ofNat_ne_zero hω.hn), OF.mul_one] at hmul
    exact hmul
  unfold CyclicRing.coeffNorm
  have hsum : OF.finSum (fun k : Fin n => OF.abs (x.coeff k)) ≤ OF.ofNat n * ((1 + 1 + 1 + 1) * W) := by
    rw [← OF.finSum_const n ((1 + 1 + 1 + 1) * W)]
    exact OF.finSum_le hcoeff_bd
  have hall := OF.add_le_add (Wedderburn.abs_r0_le_wedNorm (wedderburn ω x)) hsum
  have hrearr : W + OF.ofNat n * ((1 + 1 + 1 + 1) * W) = (1 + (1 + 1 + 1 + 1) * OF.ofNat n) * W := by
    rw [OF.right_distrib (1 : F) ((1 + 1 + 1 + 1) * OF.ofNat n) W, OF.one_mul,
        OF.mul_assoc (1 + 1 + 1 + 1) (OF.ofNat n) W,
        OF.mul_comm (1 + 1 + 1 + 1) (OF.ofNat n * W),
        OF.mul_assoc (OF.ofNat n) W (1 + 1 + 1 + 1),
        OF.mul_comm W (1 + 1 + 1 + 1)]
  rw [← hrearr]; exact hall

-- ============================================================
-- Section 3.4: Theorem 1 (Real AH-Isometry Obstruction for n >= 3) &
--              Theorem 2 (Exact Unit / Zero-Divisor Criterion)
-- ============================================================

def wedderburnElemE1 (n : Nat) : Wedderburn F n :=
  { r0 := 0, r1 := 0, rHalf := fun _ => 0,
    cpx := fun j => if j.val = 0 then 1 else 0 }

def wedderburnElemV1 (n : Nat) : Wedderburn F n :=
  { r0 := 0, r1 := 0, rHalf := fun _ => 0,
    cpx := fun j => if j.val = 0 then Cpx.imag else 0 }

def elemE1 (n : Nat) (ω : Cpx F) : CyclicRing F n :=
  invWedderburn ω (wedderburnElemE1 n)

def elemV1 (n : Nat) (ω : Cpx F) : CyclicRing F n :=
  invWedderburn ω (wedderburnElemV1 n)

theorem elemV1_sq_add_elemE1_sq {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) :
    elemV1 n ω * elemV1 n ω + elemE1 n ω * elemE1 n ω = 0 := by
  rw [← invWedderburn_wedderburn hω (elemV1 n ω * elemV1 n ω + elemE1 n ω * elemE1 n ω)]
  rw [wedderburn_add, wedderburn_mul hω, wedderburn_mul hω]
  unfold elemV1 elemE1
  rw [wedderburn_invWedderburn hω, wedderburn_invWedderburn hω]
  have h0 : wedderburnElemV1 (F := F) n * wedderburnElemV1 n +
            wedderburnElemE1 n * wedderburnElemE1 n = 0 := by
    apply Wedderburn.ext
    · change (0 : F) * 0 + 0 * 0 = 0; rw [OF.mul_zero, OF.add_zero]
    · change (0 : F) * 0 + 0 * 0 = 0; rw [OF.mul_zero, OF.add_zero]
    · intro _; change (0 : F) * 0 + 0 * 0 = 0; rw [OF.mul_zero, OF.add_zero]
    · intro j
      change (if j.val = 0 then Cpx.imag else (0 : Cpx F)) * (if j.val = 0 then Cpx.imag else 0) +
             (if j.val = 0 then 1 else 0) * (if j.val = 0 then 1 else 0) = 0
      split
      · apply Cpx.ext
        · change (0 * 0 - 1 * 1) + (1 * 1 - 0 * 0) = 0
          rw [OF.mul_zero, OF.one_mul, OF.zero_sub, OF.sub_zero, OF.neg_add_cancel]
        · change (0 * 1 + 1 * 0) + (1 * 0 + 0 * 1) = 0
          rw [OF.zero_mul, OF.mul_zero, OF.add_zero, OF.add_zero]
      · rw [Cpx.mul_zero, Cpx.add_zero]
  rw [h0, ← wedderburn_zero ω, invWedderburn_wedderburn hω]

theorem elemE1_ne_zero {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (hn : 3 ≤ n) :
    elemE1 n ω ≠ 0 := by
  intro h
  have h1 := congrArg (wedderburn ω) h
  unfold elemE1 at h1
  rw [wedderburn_invWedderburn hω, wedderburn_zero] at h1
  have hj0 : 0 < cpxDim n := by unfold cpxDim; omega
  have h2 := congrArg (fun w : Wedderburn F n => (w.cpx ⟨0, hj0⟩).re) h1
  change (1 : F) = 0 at h2
  exact OrderedField.zero_ne_one h2.symm

-- Theorem 1: Real AH-Isometry Obstruction for every n >= 3
theorem no_real_ah_isometry_ge3 {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (hn : 3 ≤ n) :
    ¬ ∃ (ψ : CyclicRing F n → (Fin (n + 1) → F)),
      (∀ x y, ψ (x + y) = fun i => ψ x i + ψ y i) ∧
      (∀ x y, ψ (x * y) = fun i => ψ x i * ψ y i) ∧
      (∀ x y, ψ x = ψ y → x = y) := by
  rintro ⟨ψ, hadd, hmul, hinj⟩
  have hzero : ψ 0 = fun _ => 0 := by
    funext i
    have h := congrFun (hadd 0 0) i
    rw [CyclicRing.zero_add] at h
    have h2 := congrArg (· + -(ψ 0 i)) h
    rw [OF.add_neg_cancel, OF.add_assoc, OF.add_neg_cancel, OF.add_zero] at h2
    exact h2.symm
  have hsq : ∀ i : Fin (n + 1), ψ (elemV1 n ω) i * ψ (elemV1 n ω) i +
      ψ (elemE1 n ω) i * ψ (elemE1 n ω) i = 0 := by
    intro i
    have h := congrFun (congrArg ψ (elemV1_sq_add_elemE1_sq hω)) i
    rw [hadd, hmul, hmul, hzero] at h; exact h
  have he0 : ψ (elemE1 n ω) = ψ 0 := by
    funext i
    rw [hzero]
    have h1 := hsq i
    have hv := OF.mul_self_nonneg (ψ (elemV1 n ω) i)
    have he := OF.mul_self_nonneg (ψ (elemE1 n ω) i)
    have he2 : ψ (elemE1 n ω) i * ψ (elemE1 n ω) i = 0 := by
      have hle := OF.add_le_add_right hv (ψ (elemE1 n ω) i * ψ (elemE1 n ω) i)
      rw [OF.zero_add, h1] at hle
      exact OF.le_antisymm hle he
    rcases OF.mul_eq_zero he2 with h | h <;> exact h
  exact elemE1_ne_zero hω hn (hinj _ _ he0)

-- Theorem 2: Exact Unit / Zero-Divisor Criterion
def IsUnit (x : CyclicRing F n) : Prop := ∃ y : CyclicRing F n, x * y = 1

theorem isUnit_iff_wedderburn {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    IsUnit x ↔
    (wedderburn ω x).r0 ≠ 0 ∧ (wedderburn ω x).r1 ≠ 0 ∧
    (∀ i, (wedderburn ω x).rHalf i ≠ 0) ∧ (∀ j, (wedderburn ω x).cpx j ≠ 0) := by
  constructor
  · rintro ⟨y, hxy⟩
    have hw := congrArg (wedderburn ω) hxy
    rw [wedderburn_mul hω, wedderburn_one] at hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      have h := congrArg Wedderburn.r0 hw
      change (wedderburn ω x).r0 * (wedderburn ω y).r0 = 1 at h
      rw [h0, OF.zero_mul] at h; exact OrderedField.zero_ne_one h
    · intro h1
      have h := congrArg Wedderburn.r1 hw
      change (wedderburn ω x).r1 * (wedderburn ω y).r1 = 1 at h
      rw [h1, OF.zero_mul] at h; exact OrderedField.zero_ne_one h
    · intro i hi
      have h := congrArg (fun w : Wedderburn F n => w.rHalf i) hw
      change (wedderburn ω x).rHalf i * (wedderburn ω y).rHalf i = 1 at h
      rw [hi, OF.zero_mul] at h; exact OrderedField.zero_ne_one h
    · intro j hj
      have h := congrArg (fun w : Wedderburn F n => w.cpx j) hw
      change (wedderburn ω x).cpx j * (wedderburn ω y).cpx j = 1 at h
      rw [hj, Cpx.zero_mul] at h
      exact OrderedField.zero_ne_one (congrArg Cpx.re h)
  · rintro ⟨h0, h1, hh, hc⟩
    let wy : Wedderburn F n :=
      { r0 := OrderedField.inv (wedderburn ω x).r0
        r1 := OrderedField.inv (wedderburn ω x).r1
        rHalf := fun i => OrderedField.inv ((wedderburn ω x).rHalf i)
        cpx := fun j => Cpx.inv ((wedderburn ω x).cpx j) }
    refine ⟨invWedderburn ω wy, ?_⟩
    rw [← invWedderburn_wedderburn hω (x * invWedderburn ω wy),
        wedderburn_mul hω, wedderburn_invWedderburn hω]
    have hmul1 : wedderburn ω x * wy = 1 := by
      apply Wedderburn.ext
      · exact OF.mul_inv_cancel _ h0
      · exact OF.mul_inv_cancel _ h1
      · intro i; exact OF.mul_inv_cancel _ (hh i)
      · intro j; exact Cpx.mul_inv_cancel (hc j)
    rw [hmul1, ← wedderburn_one ω, invWedderburn_wedderburn hω]

end WedderburnIso

-- ============================================================
-- Section 4: Curve Differential Calculus and General n-Cyclic ODE Decoupling
-- ============================================================

section CurveCalculus

variable {F : Type} [OrderedField F] {n : Nat}

private theorem fin_exists_pos_delta {m : Nat} (P : Fin m → F → Prop)
    (hmono : ∀ i δ₁ δ₂, 0 < δ₁ → δ₁ ≤ δ₂ → P i δ₂ → P i δ₁)
    (hex : ∀ i : Fin m, ∃ δ : F, 0 < δ ∧ P i δ) :
    ∃ δ : F, 0 < δ ∧ ∀ i : Fin m, P i δ := by
  induction m with
  | zero => exact ⟨1, OF.zero_lt_one, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨δ₁, hδ₁, H1⟩ := ih (fun i => P i.castSucc)
      (fun i => hmono i.castSucc) (fun i => hex i.castSucc)
    obtain ⟨δ₂, hδ₂, H2⟩ := hex (Fin.last k)
    let δ := OF.fmin δ₁ δ₂
    have hδ : 0 < δ := OF.fmin_pos hδ₁ hδ₂
    refine ⟨δ, hδ, fun i => ?_⟩
    by_cases hi : i = Fin.last k
    · subst hi; exact hmono (Fin.last k) δ δ₂ hδ (OF.fmin_le_right δ₁ δ₂) H2
    · have hlt : i.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
      let i' : Fin k := ⟨i.val, hlt⟩
      have hcast : i'.castSucc = i := Fin.ext rfl
      rw [← hcast]
      exact hmono i'.castSucc δ δ₁ hδ (OF.fmin_le_left δ₁ δ₂) (H1 i')

def HasCurveDerivAt (y : F → CyclicRing F n) (L : CyclicRing F n) (t₀ : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ h : F, OF.abs h < δ →
      CyclicRing.coeffNorm (y (t₀ + h) - y t₀ - CyclicRing.smul h L) ≤ ε * OF.abs h

def HasWedDerivAt (w : F → Wedderburn F n) (L : Wedderburn F n) (t₀ : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ h : F, OF.abs h < δ →
      Wedderburn.wedNorm (w (t₀ + h) - w t₀ - Wedderburn.smul h L) ≤ ε * OF.abs h

-- Theorem 3a: Curve Derivative Decoupling (CyclicRing <-> Wedderburn)
theorem hasCurveDerivAt_iff_wedderburn {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {y : F → CyclicRing F n} {L : CyclicRing F n} {t₀ : F} :
    HasCurveDerivAt y L t₀ ↔
    HasWedDerivAt (fun t => wedderburn ω (y t)) (wedderburn ω L) t₀ := by
  constructor
  · intro hy ε hε
    obtain ⟨δ, hδ, H⟩ := hy (ε / (1 + 1)) (OF.half_pos hε)
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have heq : wedderburn ω (y (t₀ + h)) - wedderburn ω (y t₀) - Wedderburn.smul h (wedderburn ω L) =
               wedderburn ω (y (t₀ + h) - y t₀ - CyclicRing.smul h L) := by
      rw [wedderburn_sub, wedderburn_sub, wedderburn_smul]
    rw [heq]
    have h1 := wedNorm_le_two_coeffNorm hω (y (t₀ + h) - y t₀ - CyclicRing.smul h L)
    have h2 := OF.mul_le_mul_of_nonneg_left (H h hh) (OF.le_of_lt OF.two_pos)
    rw [← OF.mul_assoc, OF.mul_comm ((1 : F) + 1) (ε / (1 + 1)),
        OF.div_mul_cancel ε ((1 : F) + 1) OF.two_ne_zero] at h2
    exact OF.le_trans h1 h2
  · intro hw ε hε
    let C : F := 1 + (1 + 1 + 1 + 1) * OF.ofNat n
    have hC : 0 < C := OF.lt_of_lt_of_le OF.zero_lt_one (by
      have h4 : (0 : F) ≤ (1 + 1 + 1 + 1) * OF.ofNat n :=
        OF.mul_nonneg (OF.le_of_lt (OF.add_pos (OF.add_pos OF.two_pos OF.zero_lt_one) OF.zero_lt_one))
                      (OF.ofNat_nonneg n)
      have := OF.add_le_add_left h4 (1 : F); rw [OF.add_zero] at this; exact this)
    obtain ⟨δ, hδ, H⟩ := hw (ε / C) (OF.div_pos hε hC)
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have h1 := coeffNorm_le_const_wedNorm hω (y (t₀ + h) - y t₀ - CyclicRing.smul h L)
    have heq : wedderburn ω (y (t₀ + h) - y t₀ - CyclicRing.smul h L) =
               wedderburn ω (y (t₀ + h)) - wedderburn ω (y t₀) - Wedderburn.smul h (wedderburn ω L) := by
      rw [wedderburn_sub, wedderburn_sub, wedderburn_smul]
    rw [heq] at h1
    have h2 := OF.mul_le_mul_of_nonneg_left (H h hh) (OF.le_of_lt hC)
    rw [← OF.mul_assoc, OF.mul_comm C (ε / C), OF.div_mul_cancel ε C (OF.ne_of_gt hC)] at h2
    exact OF.le_trans h1 h2

-- Theorem 3b: Componentwise Characterization of Wedderburn Curve Derivative
theorem hasWedDerivAt_iff_comp {w : F → Wedderburn F n} {L : Wedderburn F n} {t₀ : F} :
    HasWedDerivAt w L t₀ ↔
    OF.HasScalarDerivAt (fun t => (w t).r0) L.r0 t₀ ∧
    OF.HasScalarDerivAt (fun t => (w t).r1) L.r1 t₀ ∧
    (∀ i, OF.HasScalarDerivAt (fun t => (w t).rHalf i) (L.rHalf i) t₀) ∧
    (∀ j, Cpx.HasCpxDerivAt (fun t => (w t).cpx j) (L.cpx j) t₀) := by
  constructor
  · intro hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ε hε; obtain ⟨δ, hδ, H⟩ := hw ε hε
      refine ⟨δ, hδ, fun h hh => ?_⟩
      have h1 := Wedderburn.abs_r0_le_wedNorm (w (t₀ + h) - w t₀ - Wedderburn.smul h L)
      have heq : (w (t₀ + h) - w t₀ - Wedderburn.smul h L).r0 = (w (t₀ + h)).r0 - (w t₀).r0 - L.r0 * h := by
        change (w (t₀ + h)).r0 - (w t₀).r0 - h * L.r0 = _; rw [OF.mul_comm h L.r0]
      rw [heq] at h1; exact OF.le_trans h1 (H h hh)
    · intro ε hε; obtain ⟨δ, hδ, H⟩ := hw ε hε
      refine ⟨δ, hδ, fun h hh => ?_⟩
      have h1 := Wedderburn.abs_r1_le_wedNorm (w (t₀ + h) - w t₀ - Wedderburn.smul h L)
      have heq : (w (t₀ + h) - w t₀ - Wedderburn.smul h L).r1 = (w (t₀ + h)).r1 - (w t₀).r1 - L.r1 * h := by
        change (w (t₀ + h)).r1 - (w t₀).r1 - h * L.r1 = _; rw [OF.mul_comm h L.r1]
      rw [heq] at h1; exact OF.le_trans h1 (H h hh)
    · intro i ε hε; obtain ⟨δ, hδ, H⟩ := hw ε hε
      refine ⟨δ, hδ, fun h hh => ?_⟩
      have h1 := Wedderburn.abs_rHalf_le_wedNorm (w (t₀ + h) - w t₀ - Wedderburn.smul h L) i
      have heq : (w (t₀ + h) - w t₀ - Wedderburn.smul h L).rHalf i =
                 (w (t₀ + h)).rHalf i - (w t₀).rHalf i - L.rHalf i * h := by
        change (w (t₀ + h)).rHalf i - (w t₀).rHalf i - h * L.rHalf i = _; rw [OF.mul_comm h (L.rHalf i)]
      rw [heq] at h1; exact OF.le_trans h1 (H h hh)
    · intro j ε hε; obtain ⟨δ, hδ, H⟩ := hw ε hε
      refine ⟨δ, hδ, fun h hh => ?_⟩
      exact OF.le_trans (Wedderburn.cnorm_cpx_le_wedNorm (w (t₀ + h) - w t₀ - Wedderburn.smul h L) j) (H h hh)
  · rintro ⟨h0, h1, hh, hc⟩ ε hε
    obtain ⟨δ0, hδ0, H0⟩ := h0 ε hε
    obtain ⟨δ1, hδ1, H1⟩ := h1 ε hε
    obtain ⟨δh, hδh, Hh⟩ := fin_exists_pos_delta
      (fun i δ => ∀ h, OF.abs h < δ → OF.abs ((w (t₀ + h)).rHalf i - (w t₀).rHalf i - L.rHalf i * h) ≤ ε * OF.abs h)
      (fun _ _ _ _ hle hp h hh' => hp h (OF.lt_of_lt_of_le hh' hle))
      (fun i => hh i ε hε)
    obtain ⟨δc, hδc, Hc⟩ := fin_exists_pos_delta
      (fun j δ => ∀ h, OF.abs h < δ → Cpx.cnorm ((w (t₀ + h)).cpx j - (w t₀).cpx j - Cpx.smul h (L.cpx j)) ≤ ε * OF.abs h)
      (fun _ _ _ _ hle hp h hh' => hp h (OF.lt_of_lt_of_le hh' hle))
      (fun j => hc j ε hε)
    let δ := OF.fmin (OF.fmin δ0 δ1) (OF.fmin δh δc)
    have hδ : 0 < δ := OF.fmin_pos (OF.fmin_pos hδ0 hδ1) (OF.fmin_pos hδh hδc)
    refine ⟨δ, hδ, fun h hh' => ?_⟩
    apply Wedderburn.wedNorm_le (OF.mul_nonneg (OF.le_of_lt hε) (OF.abs_nonneg h))
    · change OF.abs ((w (t₀ + h)).r0 - (w t₀).r0 - h * L.r0) ≤ ε * OF.abs h
      rw [OF.mul_comm h L.r0]
      exact H0 h (OF.lt_of_lt_of_le hh' (OF.le_trans (OF.fmin_le_left _ _) (OF.fmin_le_left _ _)))
    · change OF.abs ((w (t₀ + h)).r1 - (w t₀).r1 - h * L.r1) ≤ ε * OF.abs h
      rw [OF.mul_comm h L.r1]
      exact H1 h (OF.lt_of_lt_of_le hh' (OF.le_trans (OF.fmin_le_left _ _) (OF.fmin_le_right _ _)))
    · intro i
      change OF.abs ((w (t₀ + h)).rHalf i - (w t₀).rHalf i - h * L.rHalf i) ≤ ε * OF.abs h
      rw [OF.mul_comm h (L.rHalf i)]
      exact Hh i h (OF.lt_of_lt_of_le hh' (OF.le_trans (OF.fmin_le_right _ _) (OF.fmin_le_left _ _)))
    · intro j
      exact Hc j h (OF.lt_of_lt_of_le hh' (OF.le_trans (OF.fmin_le_right _ _) (OF.fmin_le_right _ _)))

-- Theorem 4: General First-Order n-Cyclic ODE Decoupling Theorem
theorem ode_iff_wedderburn {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    (G : F → CyclicRing F n → CyclicRing F n) (y : F → CyclicRing F n) :
    (∀ t : F, HasCurveDerivAt y (G t (y t)) t) ↔
    (∀ t : F, HasWedDerivAt (fun s => wedderburn ω (y s))
      (wedderburn ω (G t (invWedderburn ω (wedderburn ω (y t))))) t) := by
  constructor
  · intro h t
    rw [invWedderburn_wedderburn hω]
    exact (hasCurveDerivAt_iff_wedderburn hω).mp (h t)
  · intro h t
    have ht := h t
    rw [invWedderburn_wedderburn hω] at ht
    exact (hasCurveDerivAt_iff_wedderburn hω).mpr ht

-- Complex curve calculus helpers
theorem hasCpxDerivAt_unique {f : F → Cpx F} {L₁ L₂ : Cpx F} {t₀ : F}
    (h1 : Cpx.HasCpxDerivAt f L₁ t₀) (h2 : Cpx.HasCpxDerivAt f L₂ t₀) : L₁ = L₂ := by
  rw [Cpx.hasCpxDerivAt_iff_comp] at h1 h2
  exact Cpx.ext (OF.hasScalarDerivAt_unique h1.1 h2.1) (OF.hasScalarDerivAt_unique h1.2 h2.2)

theorem hasCpxDerivAt_const (c : Cpx F) (t₀ : F) : Cpx.HasCpxDerivAt (fun _ => c) 0 t₀ :=
  Cpx.hasCpxDerivAt_iff_comp.mpr ⟨OF.hasScalarDerivAt_const c.re t₀, OF.hasScalarDerivAt_const c.im t₀⟩

theorem hasCpxDerivAt_add {f g : F → Cpx F} {Lf Lg : Cpx F} {t₀ : F}
    (hf : Cpx.HasCpxDerivAt f Lf t₀) (hg : Cpx.HasCpxDerivAt g Lg t₀) :
    Cpx.HasCpxDerivAt (fun t => f t + g t) (Lf + Lg) t₀ := by
  rw [Cpx.hasCpxDerivAt_iff_comp] at hf hg ⊢
  exact ⟨OF.hasScalarDerivAt_add hf.1 hg.1, OF.hasScalarDerivAt_add hf.2 hg.2⟩

theorem hasCpxDerivAt_neg {f : F → Cpx F} {L : Cpx F} {t₀ : F}
    (hf : Cpx.HasCpxDerivAt f L t₀) : Cpx.HasCpxDerivAt (fun t => -f t) (-L) t₀ := by
  rw [Cpx.hasCpxDerivAt_iff_comp] at hf ⊢
  exact ⟨OF.hasScalarDerivAt_neg hf.1, OF.hasScalarDerivAt_neg hf.2⟩

theorem hasCpxDerivAt_smul {f : F → Cpx F} {L : Cpx F} {t₀ : F} (c : F)
    (hf : Cpx.HasCpxDerivAt f L t₀) : Cpx.HasCpxDerivAt (fun t => Cpx.smul c (f t)) (Cpx.smul c L) t₀ := by
  rw [Cpx.hasCpxDerivAt_iff_comp] at hf ⊢
  exact ⟨OF.hasScalarDerivAt_scale c hf.1, OF.hasScalarDerivAt_scale c hf.2⟩

theorem hasCpxDerivAt_mul {f g : F → Cpx F} {Lf Lg : Cpx F} {t₀ : F}
    (hf : Cpx.HasCpxDerivAt f Lf t₀) (hg : Cpx.HasCpxDerivAt g Lg t₀) :
    Cpx.HasCpxDerivAt (fun t => f t * g t) (Lf * g t₀ + f t₀ * Lg) t₀ := by
  rw [Cpx.hasCpxDerivAt_iff_comp] at hf hg ⊢
  constructor
  · have h1 := OF.hasScalarDerivAt_mul hf.1 hg.1
    have h2 := OF.hasScalarDerivAt_mul hf.2 hg.2
    have hsub := OF.hasScalarDerivAt_sub h1 h2
    have heq : (Lf.re * (g t₀).re + (f t₀).re * Lg.re) - (Lf.im * (g t₀).im + (f t₀).im * Lg.im) =
               (Lf * g t₀ + f t₀ * Lg).re := by
      change (Lf.re * (g t₀).re + (f t₀).re * Lg.re) - (Lf.im * (g t₀).im + (f t₀).im * Lg.im) =
             (Lf.re * (g t₀).re - Lf.im * (g t₀).im) + ((f t₀).re * Lg.re - (f t₀).im * Lg.im)
      have hswap : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) := by
        intro a b c d
        rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.neg_add,
            OF.add_assoc a b (-c + -d), ← OF.add_assoc b (-c) (-d), OF.add_comm b (-c),
            OF.add_assoc (-c) b (-d), ← OF.add_assoc a (-c)]
      exact hswap _ _ _ _
    rw [heq] at hsub; exact hsub
  · have h1 := OF.hasScalarDerivAt_mul hf.1 hg.2
    have h2 := OF.hasScalarDerivAt_mul hf.2 hg.1
    have hadd := OF.hasScalarDerivAt_add h1 h2
    have heq : (Lf.re * (g t₀).im + (f t₀).re * Lg.im) + (Lf.im * (g t₀).re + (f t₀).im * Lg.re) =
               (Lf * g t₀ + f t₀ * Lg).im := by
      change (Lf.re * (g t₀).im + (f t₀).re * Lg.im) + (Lf.im * (g t₀).re + (f t₀).im * Lg.re) =
             (Lf.re * (g t₀).im + Lf.im * (g t₀).re) + ((f t₀).re * Lg.im + (f t₀).im * Lg.re)
      rw [OF.add_assoc, ← OF.add_assoc ((f t₀).re * Lg.im), OF.add_comm ((f t₀).re * Lg.im),
          OF.add_assoc (Lf.im * (g t₀).re), ← OF.add_assoc]
    rw [heq] at hadd; exact hadd

-- Curve calculus rules in CyclicRing F n
theorem hasCurveDerivAt_unique {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {y : F → CyclicRing F n} {L₁ L₂ : CyclicRing F n} {t₀ : F}
    (h1 : HasCurveDerivAt y L₁ t₀) (h2 : HasCurveDerivAt y L₂ t₀) : L₁ = L₂ := by
  rw [hasCurveDerivAt_iff_wedderburn hω, hasWedDerivAt_iff_comp] at h1 h2
  rw [← invWedderburn_wedderburn hω L₁, ← invWedderburn_wedderburn hω L₂]
  congr 1
  exact Wedderburn.ext (OF.hasScalarDerivAt_unique h1.1 h2.1)
    (OF.hasScalarDerivAt_unique h1.2.1 h2.2.1)
    (fun i => OF.hasScalarDerivAt_unique (h1.2.2.1 i) (h2.2.2.1 i))
    (fun j => hasCpxDerivAt_unique (h1.2.2.2 j) (h2.2.2.2 j))

theorem hasCurveDerivAt_const {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    (c : CyclicRing F n) (t₀ : F) : HasCurveDerivAt (fun _ => c) 0 t₀ := by
  rw [hasCurveDerivAt_iff_wedderburn hω, hasWedDerivAt_iff_comp, wedderburn_zero]
  exact ⟨OF.hasScalarDerivAt_const _ t₀, OF.hasScalarDerivAt_const _ t₀,
         fun _ => OF.hasScalarDerivAt_const _ t₀, fun _ => hasCpxDerivAt_const _ t₀⟩

theorem hasCurveDerivAt_add {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {y z : F → CyclicRing F n} {Ly Lz : CyclicRing F n} {t₀ : F}
    (hy : HasCurveDerivAt y Ly t₀) (hz : HasCurveDerivAt z Lz t₀) :
    HasCurveDerivAt (fun t => y t + z t) (Ly + Lz) t₀ := by
  rw [hasCurveDerivAt_iff_wedderburn hω, hasWedDerivAt_iff_comp] at hy hz ⊢
  rw [wedderburn_add]
  have hfun : ∀ t, wedderburn ω (y t + z t) = wedderburn ω (y t) + wedderburn ω (z t) :=
    fun t => wedderburn_add ω (y t) (z t)
  simp only [hfun]
  exact ⟨OF.hasScalarDerivAt_add hy.1 hz.1, OF.hasScalarDerivAt_add hy.2.1 hz.2.1,
         fun i => OF.hasScalarDerivAt_add (hy.2.2.1 i) (hz.2.2.1 i),
         fun j => hasCpxDerivAt_add (hy.2.2.2 j) (hz.2.2.2 j)⟩

theorem hasCurveDerivAt_neg {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {y : F → CyclicRing F n} {Ly : CyclicRing F n} {t₀ : F}
    (hy : HasCurveDerivAt y Ly t₀) : HasCurveDerivAt (fun t => -y t) (-Ly) t₀ := by
  rw [hasCurveDerivAt_iff_wedderburn hω, hasWedDerivAt_iff_comp] at hy ⊢
  rw [wedderburn_neg]
  have hfun : ∀ t, wedderburn ω (-y t) = -wedderburn ω (y t) := fun t => wedderburn_neg ω (y t)
  simp only [hfun]
  exact ⟨OF.hasScalarDerivAt_neg hy.1, OF.hasScalarDerivAt_neg hy.2.1,
         fun i => OF.hasScalarDerivAt_neg (hy.2.2.1 i),
         fun j => hasCpxDerivAt_neg (hy.2.2.2 j)⟩

theorem hasCurveDerivAt_sub {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {y z : F → CyclicRing F n} {Ly Lz : CyclicRing F n} {t₀ : F}
    (hy : HasCurveDerivAt y Ly t₀) (hz : HasCurveDerivAt z Lz t₀) :
    HasCurveDerivAt (fun t => y t - z t) (Ly - Lz) t₀ := by
  have hfun : (fun t => y t - z t) = (fun t => y t + -z t) := rfl
  have hL : Ly - Lz = Ly + -Lz := rfl
  rw [hfun, hL]
  exact hasCurveDerivAt_add hω hy (hasCurveDerivAt_neg hω hz)

theorem hasCurveDerivAt_smul {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {y : F → CyclicRing F n} {Ly : CyclicRing F n} {t₀ : F} (c : F)
    (hy : HasCurveDerivAt y Ly t₀) :
    HasCurveDerivAt (fun t => CyclicRing.smul c (y t)) (CyclicRing.smul c Ly) t₀ := by
  rw [hasCurveDerivAt_iff_wedderburn hω, hasWedDerivAt_iff_comp] at hy ⊢
  rw [wedderburn_smul]
  have hfun : ∀ t, wedderburn ω (CyclicRing.smul c (y t)) = Wedderburn.smul c (wedderburn ω (y t)) :=
    fun t => wedderburn_smul ω c (y t)
  simp only [hfun]
  exact ⟨OF.hasScalarDerivAt_scale c hy.1, OF.hasScalarDerivAt_scale c hy.2.1,
         fun i => OF.hasScalarDerivAt_scale c (hy.2.2.1 i),
         fun j => hasCpxDerivAt_smul c (hy.2.2.2 j)⟩

theorem hasCurveDerivAt_mul {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {y z : F → CyclicRing F n} {Ly Lz : CyclicRing F n} {t₀ : F}
    (hy : HasCurveDerivAt y Ly t₀) (hz : HasCurveDerivAt z Lz t₀) :
    HasCurveDerivAt (fun t => y t * z t) (Ly * z t₀ + y t₀ * Lz) t₀ := by
  rw [hasCurveDerivAt_iff_wedderburn hω, hasWedDerivAt_iff_comp] at hy hz ⊢
  rw [wedderburn_add, wedderburn_mul hω, wedderburn_mul hω]
  have hfun : ∀ t, wedderburn ω (y t * z t) = wedderburn ω (y t) * wedderburn ω (z t) :=
    fun t => wedderburn_mul hω (y t) (z t)
  simp only [hfun]
  exact ⟨OF.hasScalarDerivAt_mul hy.1 hz.1, OF.hasScalarDerivAt_mul hy.2.1 hz.2.1,
         fun i => OF.hasScalarDerivAt_mul (hy.2.2.1 i) (hz.2.2.1 i),
         fun j => hasCpxDerivAt_mul (hy.2.2.2 j) (hz.2.2.2 j)⟩

theorem hasCurveDerivAt_mul_const {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {y : F → CyclicRing F n} {Ly : CyclicRing F n} {t₀ : F} (c : CyclicRing F n)
    (hy : HasCurveDerivAt y Ly t₀) :
    HasCurveDerivAt (fun t => y t * c) (Ly * c) t₀ := by
  have h := hasCurveDerivAt_mul hω hy (hasCurveDerivAt_const hω c t₀)
  rw [cyclicRing_mul_zero hω, CyclicRing.add_zero] at h; exact h

theorem hasCurveDerivAt_const_mul {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {y : F → CyclicRing F n} {Ly : CyclicRing F n} {t₀ : F} (c : CyclicRing F n)
    (hy : HasCurveDerivAt y Ly t₀) :
    HasCurveDerivAt (fun t => c * y t) (c * Ly) t₀ := by
  have h := hasCurveDerivAt_mul hω (hasCurveDerivAt_const hω c t₀) hy
  rw [cyclicRing_zero_mul hω, CyclicRing.zero_add] at h; exact h

theorem hasCurveDerivAt_smul_const {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {f : F → F} {Lf t₀ : F} (c : CyclicRing F n)
    (hf : OF.HasScalarDerivAt f Lf t₀) :
    HasCurveDerivAt (fun t => CyclicRing.smul (f t) c) (CyclicRing.smul Lf c) t₀ := by
  rw [hasCurveDerivAt_iff_wedderburn hω, hasWedDerivAt_iff_comp, wedderburn_smul]
  have hfun : ∀ t, wedderburn ω (CyclicRing.smul (f t) c) = Wedderburn.smul (f t) (wedderburn ω c) :=
    fun t => wedderburn_smul ω (f t) c
  simp only [hfun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := OF.hasScalarDerivAt_scale (wedderburn ω c).r0 hf
    have hcomm : (fun t => (wedderburn ω c).r0 * f t) = (fun t => f t * (wedderburn ω c).r0) := by
      funext t; exact OF.mul_comm _ _
    rw [hcomm, OF.mul_comm] at h; exact h
  · have h := OF.hasScalarDerivAt_scale (wedderburn ω c).r1 hf
    have hcomm : (fun t => (wedderburn ω c).r1 * f t) = (fun t => f t * (wedderburn ω c).r1) := by
      funext t; exact OF.mul_comm _ _
    rw [hcomm, OF.mul_comm] at h; exact h
  · intro i
    have h := OF.hasScalarDerivAt_scale ((wedderburn ω c).rHalf i) hf
    have hcomm : (fun t => (wedderburn ω c).rHalf i * f t) = (fun t => f t * (wedderburn ω c).rHalf i) := by
      funext t; exact OF.mul_comm _ _
    rw [hcomm, OF.mul_comm] at h; exact h
  · intro j
    rw [Cpx.hasCpxDerivAt_iff_comp]
    constructor
    · have h := OF.hasScalarDerivAt_scale ((wedderburn ω c).cpx j).re hf
      have hcomm : (fun t => ((wedderburn ω c).cpx j).re * f t) = (fun t => f t * ((wedderburn ω c).cpx j).re) := by
        funext t; exact OF.mul_comm _ _
      rw [hcomm, OF.mul_comm] at h; exact h
    · have h := OF.hasScalarDerivAt_scale ((wedderburn ω c).cpx j).im hf
      have hcomm : (fun t => ((wedderburn ω c).cpx j).im * f t) = (fun t => f t * ((wedderburn ω c).cpx j).im) := by
        funext t; exact OF.mul_comm _ _
      rw [hcomm, OF.mul_comm] at h; exact h

-- Scalar chain rule (needed for time-varying integrating factor exp_A(A(t)))
theorem hasScalarDerivAt_comp {f g : F → F} {Lf Lg t₀ : F}
    (hf : OF.HasScalarDerivAt f Lf (g t₀)) (hg : OF.HasScalarDerivAt g Lg t₀) :
    OF.HasScalarDerivAt (fun t => f (g t)) (Lf * Lg) t₀ := by
  intro ε hε
  let Mlg := OF.abs Lg + 1
  let Mlf := OF.abs Lf + 1
  have hMlg : 0 < Mlg := OF.lt_of_lt_of_le OF.zero_lt_one (by
    have := OF.add_le_add_right (OF.abs_nonneg Lg) (1 : F); rw [OF.zero_add] at this; exact this)
  have hMlf : 0 < Mlf := OF.lt_of_lt_of_le OF.zero_lt_one (by
    have := OF.add_le_add_right (OF.abs_nonneg Lf) (1 : F); rw [OF.zero_add] at this; exact this)
  obtain ⟨δf, hδf, Hf⟩ := hf (ε / ((1 + 1) * Mlg)) (OF.div_pos hε (OF.mul_pos OF.two_pos hMlg))
  obtain ⟨δg1, hδg1, Hg1⟩ := hg (ε / ((1 + 1) * Mlf)) (OF.div_pos hε (OF.mul_pos OF.two_pos hMlf))
  obtain ⟨δg2, hδg2, Hg2⟩ := hg (1 : F) OF.zero_lt_one
  let δ := OF.fmin (OF.fmin δg1 δg2) (δf / Mlg)
  have hδ : 0 < δ := OF.fmin_pos (OF.fmin_pos hδg1 hδg2) (OF.div_pos hδf hMlg)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  let dg := g (t₀ + h) - g t₀
  have hdg_le : OF.abs dg ≤ Mlg * OF.abs h := by
    have h2 := Hg2 h (OF.lt_of_lt_of_le hh (OF.le_trans (OF.fmin_le_left _ _) (OF.fmin_le_right _ _)))
    rw [OF.one_mul] at h2
    have htri : OF.abs dg ≤ OF.abs (dg - Lg * h) + OF.abs (Lg * h) := by
      have heq : dg = (dg - Lg * h) + Lg * h := (OF.sub_add_cancel dg (Lg * h)).symm
      calc OF.abs dg = OF.abs ((dg - Lg * h) + Lg * h) := congrArg OF.abs heq
        _ ≤ OF.abs (dg - Lg * h) + OF.abs (Lg * h) := OF.abs_add _ _
    rw [OF.abs_mul] at htri
    have hsum := OF.le_trans htri (OF.add_le_add h2 (OF.le_refl _))
    rw [OF.add_comm (OF.abs h)] at hsum
    have hfac : OF.abs Lg * OF.abs h + OF.abs h = Mlg * OF.abs h := by rw [OF.right_distrib, OF.one_mul]
    rw [hfac] at hsum; exact hsum
  have hdg_lt : OF.abs dg < δf := by
    have hlt := OF.lt_of_lt_of_le hh (OF.fmin_le_right _ _)
    have hmul := OF.mul_lt_mul_of_pos_left hlt hMlg
    rw [OF.mul_comm Mlg (δf / Mlg), OF.div_mul_cancel δf Mlg (OF.ne_of_gt hMlg)] at hmul
    exact OF.lt_of_le_of_lt hdg_le hmul
  have hga : g (t₀ + h) = g t₀ + dg := by rw [OF.add_comm (g t₀) dg, OF.sub_add_cancel]
  have hid : f (g (t₀ + h)) - f (g t₀) - (Lf * Lg) * h =
      (f (g t₀ + dg) - f (g t₀) - Lf * dg) + Lf * (dg - Lg * h) := by
    have haux : ∀ u v w : F, u - w = (u - v) + (v - w) := by
      intro u v w
      rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg,
          OF.add_assoc u (-v) (v + -w), ← OF.add_assoc (-v) v (-w),
          OF.neg_add_cancel, OF.zero_add]
    rw [hga, OF.mul_sub Lf dg (Lg * h), OF.mul_assoc Lf Lg h]
    exact haux (f (g t₀ + dg) - f (g t₀)) (Lf * dg) (Lf * (Lg * h))
  dsimp only
  rw [hid]
  have ht1 : OF.abs (f (g t₀ + dg) - f (g t₀) - Lf * dg) ≤ (ε / (1 + 1)) * OF.abs h := by
    have hb := Hf dg hdg_lt
    have hmul := OF.le_trans hb (OF.mul_le_mul_of_nonneg_left hdg_le
      (OF.le_of_lt (OF.div_pos hε (OF.mul_pos OF.two_pos hMlg))))
    have hsimp : ε / ((1 + 1) * Mlg) * (Mlg * OF.abs h) = ε / (1 + 1) * OF.abs h := by
      rw [← OF.mul_assoc]
      congr 1
      change ε * OrderedField.inv ((1 + 1) * Mlg) * Mlg = ε * OrderedField.inv (1 + 1)
      rw [OF.mul_assoc]
      congr 1
      have h1 := OF.inv_mul_cancel ((1 + 1) * Mlg) (OF.ne_of_gt (OF.mul_pos OF.two_pos hMlg))
      have h2 := congrArg (OrderedField.inv ((1 : F) + 1) * ·) h1
      rw [OF.mul_one] at h2
      have h3 : OrderedField.inv ((1 : F) + 1) *
                (OrderedField.inv ((1 + 1) * Mlg) * ((1 + 1) * Mlg)) =
                OrderedField.inv ((1 + 1) * Mlg) * Mlg := by
        rw [← OF.mul_assoc (OrderedField.inv ((1 : F) + 1)),
            OF.mul_comm (OrderedField.inv ((1 : F) + 1)),
            OF.mul_assoc (OrderedField.inv ((1 + 1) * Mlg)),
            ← OF.mul_assoc (OrderedField.inv ((1 : F) + 1)) (1 + 1) Mlg,
            OF.inv_mul_cancel ((1 : F) + 1) OF.two_ne_zero, OF.one_mul]
      rw [h3] at h2; exact h2
    rw [hsimp] at hmul; exact hmul
  have ht2 : OF.abs (Lf * (dg - Lg * h)) ≤ (ε / (1 + 1)) * OF.abs h := by
    rw [OF.abs_mul]
    have hb := Hg1 h (OF.lt_of_lt_of_le hh (OF.le_trans (OF.fmin_le_left _ _) (OF.fmin_le_left _ _)))
    have hlf_le : OF.abs Lf ≤ Mlf := by
      have := OF.add_le_add_left OF.zero_le_one (OF.abs Lf); rw [OF.add_zero] at this; exact this
    have hmul := OF.le_trans (OF.mul_le_mul_of_nonneg_left hb (OF.abs_nonneg Lf))
      (OF.mul_le_mul_of_nonneg_right hlf_le (OF.mul_nonneg (OF.le_of_lt (OF.div_pos hε (OF.mul_pos OF.two_pos hMlf))) (OF.abs_nonneg h)))
    have hsimp : Mlf * (ε / ((1 + 1) * Mlf) * OF.abs h) = ε / (1 + 1) * OF.abs h := by
      rw [← OF.mul_assoc]
      congr 1
      change Mlf * (ε * OrderedField.inv ((1 + 1) * Mlf)) = ε * OrderedField.inv (1 + 1)
      rw [OF.mul_comm Mlf (ε * OrderedField.inv ((1 + 1) * Mlf)), OF.mul_assoc]
      congr 1
      have h1 := OF.inv_mul_cancel ((1 + 1) * Mlf) (OF.ne_of_gt (OF.mul_pos OF.two_pos hMlf))
      have h2 := congrArg (OrderedField.inv ((1 : F) + 1) * ·) h1
      rw [OF.mul_one] at h2
      have h3 : OrderedField.inv ((1 : F) + 1) *
                (OrderedField.inv ((1 + 1) * Mlf) * ((1 + 1) * Mlf)) =
                OrderedField.inv ((1 + 1) * Mlf) * Mlf := by
        rw [← OF.mul_assoc (OrderedField.inv ((1 : F) + 1)),
            OF.mul_comm (OrderedField.inv ((1 : F) + 1)),
            OF.mul_assoc (OrderedField.inv ((1 + 1) * Mlf)),
            ← OF.mul_assoc (OrderedField.inv ((1 : F) + 1)) (1 + 1) Mlf,
            OF.inv_mul_cancel ((1 : F) + 1) OF.two_ne_zero, OF.one_mul]
      rw [h3] at h2; exact h2
    rw [hsimp] at hmul; exact hmul
  have hall := OF.le_trans (OF.abs_add _ _) (OF.add_le_add ht1 ht2)
  rw [← OF.right_distrib, OF.half_add_half] at hall; exact hall

end CurveCalculus

section CurveZeroDeriv

variable {F : Type} [CompleteOrderedField F] {n : Nat}

theorem curve_zero_deriv_const {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {y : F → CyclicRing F n} (hy : ∀ t : F, HasCurveDerivAt y 0 t) (t₀ t₁ : F) :
    y t₁ = y t₀ := by
  have hw : ∀ t : F, HasWedDerivAt (fun s => wedderburn ω (y s)) 0 t := by
    intro t; have h := (hasCurveDerivAt_iff_wedderburn hω).mp (hy t)
    rw [wedderburn_zero] at h; exact h
  rw [← invWedderburn_wedderburn hω (y t₁), ← invWedderburn_wedderburn hω (y t₀)]
  congr 1
  apply Wedderburn.ext
  · exact OF.zero_deriv_const (fun t => (hasWedDerivAt_iff_comp.mp (hw t)).1) t₀ t₁
  · exact OF.zero_deriv_const (fun t => (hasWedDerivAt_iff_comp.mp (hw t)).2.1) t₀ t₁
  · intro i; exact OF.zero_deriv_const (fun t => (hasWedDerivAt_iff_comp.mp (hw t)).2.2.1 i) t₀ t₁
  · intro j
    apply Cpx.ext
    · exact OF.zero_deriv_const (fun t => (Cpx.hasCpxDerivAt_iff_comp.mp ((hasWedDerivAt_iff_comp.mp (hw t)).2.2.2 j)).1) t₀ t₁
    · exact OF.zero_deriv_const (fun t => (Cpx.hasCpxDerivAt_iff_comp.mp ((hasWedDerivAt_iff_comp.mp (hw t)).2.2.2 j)).2) t₀ t₁

end CurveZeroDeriv

-- ============================================================
-- Section 5: The n-Cyclic Exponential exp_A & Complete First-Order Linear ODEs
-- ============================================================

section CyclicExpODE

variable {F : Type} [RealExpTrigField F] {n : Nat}

def expW (w : Wedderburn F n) : Wedderburn F n :=
  { r0 := OF.rexp w.r0
    r1 := OF.rexp w.r1
    rHalf := fun i => OF.rexp (w.rHalf i)
    cpx := fun j => Cpx.cexp (w.cpx j) }

def cexpA (ω : Cpx F) (x : CyclicRing F n) : CyclicRing F n :=
  invWedderburn ω (expW (wedderburn ω x))

theorem wedderburn_cexpA {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    wedderburn ω (cexpA ω x) = expW (wedderburn ω x) :=
  wedderburn_invWedderburn hω _

-- Theorem 5: Algebraic & Differential Properties of exp_A
theorem cexpA_zero {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) : cexpA ω (0 : CyclicRing F n) = 1 := by
  rw [← invWedderburn_wedderburn hω (cexpA ω 0), wedderburn_cexpA hω, wedderburn_zero]
  have h1 : expW (0 : Wedderburn F n) = 1 :=
    Wedderburn.ext OF.rexp_zero OF.rexp_zero (fun _ => OF.rexp_zero) (fun _ => Cpx.cexp_zero)
  rw [h1, ← wedderburn_one ω, invWedderburn_wedderburn hω]

theorem cexpA_add {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x y : CyclicRing F n) :
    cexpA ω (x + y) = cexpA ω x * cexpA ω y := by
  rw [← invWedderburn_wedderburn hω (cexpA ω (x + y)),
      ← invWedderburn_wedderburn hω (cexpA ω x * cexpA ω y),
      wedderburn_mul hω, wedderburn_cexpA hω, wedderburn_cexpA hω, wedderburn_cexpA hω, wedderburn_add]
  congr 1
  exact Wedderburn.ext (OF.rexp_add _ _) (OF.rexp_add _ _)
    (fun _ => OF.rexp_add _ _) (fun _ => Cpx.cexp_add _ _)

theorem cexpA_neg_mul {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    cexpA ω (-x) * cexpA ω x = 1 := by
  rw [← cexpA_add hω, CyclicRing.neg_add_cancel, cexpA_zero hω]

theorem cexpA_mul_neg {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    cexpA ω x * cexpA ω (-x) = 1 := by
  rw [cyclicRing_mul_comm hω]; exact cexpA_neg_mul hω x

theorem cexpA_isUnit {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (x : CyclicRing F n) :
    IsUnit (cexpA ω x) := ⟨cexpA ω (-x), cexpA_mul_neg hω x⟩

-- Complex exponential chain rule
theorem cexp_comp_deriv {g : F → Cpx F} {Lg : Cpx F} {t₀ : F}
    (hg : Cpx.HasCpxDerivAt g Lg t₀) :
    Cpx.HasCpxDerivAt (fun t => Cpx.cexp (g t)) (Lg * Cpx.cexp (g t₀)) t₀ := by
  rw [Cpx.hasCpxDerivAt_iff_comp] at hg ⊢
  have he : OF.HasScalarDerivAt (fun t => OF.rexp (g t).re) (OF.rexp (g t₀).re * Lg.re) t₀ :=
    hasScalarDerivAt_comp (OF.rexp_deriv (g t₀).re) hg.1
  have hc : OF.HasScalarDerivAt (fun t => OF.rcos (g t).im) ((-OF.rsin (g t₀).im) * Lg.im) t₀ :=
    hasScalarDerivAt_comp (OF.rcos_deriv (g t₀).im) hg.2
  have hs : OF.HasScalarDerivAt (fun t => OF.rsin (g t).im) (OF.rcos (g t₀).im * Lg.im) t₀ :=
    hasScalarDerivAt_comp (OF.rsin_deriv (g t₀).im) hg.2
  constructor
  · have hp := OF.hasScalarDerivAt_mul he hc
    have hl : (OF.rexp (g t₀).re * Lg.re) * OF.rcos (g t₀).im +
              OF.rexp (g t₀).re * ((-OF.rsin (g t₀).im) * Lg.im) =
              (Lg * Cpx.cexp (g t₀)).re := by
      change (OF.rexp (g t₀).re * Lg.re) * OF.rcos (g t₀).im +
             OF.rexp (g t₀).re * ((-OF.rsin (g t₀).im) * Lg.im) =
             Lg.re * (OF.rexp (g t₀).re * OF.rcos (g t₀).im) -
             Lg.im * (OF.rexp (g t₀).re * OF.rsin (g t₀).im)
      rw [OF.mul_comm (OF.rexp (g t₀).re) Lg.re, OF.mul_assoc Lg.re,
          OF.neg_mul, OF.mul_neg, OF.mul_comm (OF.rsin (g t₀).im) Lg.im,
          ← OF.mul_assoc (OF.rexp (g t₀).re) Lg.im, OF.mul_comm (OF.rexp (g t₀).re) Lg.im,
          OF.mul_assoc Lg.im, OF.sub_eq_add_neg]
    rw [hl] at hp; exact hp
  · have hp := OF.hasScalarDerivAt_mul he hs
    have hl : (OF.rexp (g t₀).re * Lg.re) * OF.rsin (g t₀).im +
              OF.rexp (g t₀).re * (OF.rcos (g t₀).im * Lg.im) =
              (Lg * Cpx.cexp (g t₀)).im := by
      change (OF.rexp (g t₀).re * Lg.re) * OF.rsin (g t₀).im +
             OF.rexp (g t₀).re * (OF.rcos (g t₀).im * Lg.im) =
             Lg.re * (OF.rexp (g t₀).re * OF.rsin (g t₀).im) +
             Lg.im * (OF.rexp (g t₀).re * OF.rcos (g t₀).im)
      rw [OF.mul_comm (OF.rexp (g t₀).re) Lg.re, OF.mul_assoc Lg.re,
          OF.mul_comm (OF.rcos (g t₀).im) Lg.im,
          ← OF.mul_assoc (OF.rexp (g t₀).re) Lg.im, OF.mul_comm (OF.rexp (g t₀).re) Lg.im,
          OF.mul_assoc Lg.im]
    rw [hl] at hp; exact hp

-- General chain rule for exp_A(A(t))
theorem cexpA_comp_deriv {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    {A : F → CyclicRing F n} {LA : CyclicRing F n} {t₀ : F}
    (hA : HasCurveDerivAt A LA t₀) :
    HasCurveDerivAt (fun t => cexpA ω (A t)) (LA * cexpA ω (A t₀)) t₀ := by
  rw [hasCurveDerivAt_iff_wedderburn hω, hasWedDerivAt_iff_comp] at hA ⊢
  rw [wedderburn_mul hω, wedderburn_cexpA hω]
  have hfun : ∀ t, wedderburn ω (cexpA ω (A t)) = expW (wedderburn ω (A t)) :=
    fun t => wedderburn_cexpA hω (A t)
  simp only [hfun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hasScalarDerivAt_comp (f := OF.rexp) (g := fun t => (wedderburn ω (A t)).r0)
      (OF.rexp_deriv (wedderburn ω (A t₀)).r0) hA.1
    rw [OF.mul_comm] at h; exact h
  · have h := hasScalarDerivAt_comp (f := OF.rexp) (g := fun t => (wedderburn ω (A t)).r1)
      (OF.rexp_deriv (wedderburn ω (A t₀)).r1) hA.2.1
    rw [OF.mul_comm] at h; exact h
  · intro i
    have h := hasScalarDerivAt_comp (f := OF.rexp) (g := fun t => (wedderburn ω (A t)).rHalf i)
      (OF.rexp_deriv ((wedderburn ω (A t₀)).rHalf i)) (hA.2.2.1 i)
    rw [OF.mul_comm] at h; exact h
  · intro j; exact cexp_comp_deriv (hA.2.2.2 j)

theorem cexpA_line_deriv {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (a : CyclicRing F n) (t : F) :
    HasCurveDerivAt (fun s => cexpA ω (CyclicRing.smul s a))
      (a * cexpA ω (CyclicRing.smul t a)) t := by
  have hline : HasCurveDerivAt (fun s => CyclicRing.smul s a) a t := by
    have h := hasCurveDerivAt_smul_const hω a (OF.hasScalarDerivAt_id t)
    rw [CyclicRing.one_smul] at h; exact h
  exact cexpA_comp_deriv hω hline

-- Theorem 6: Complete Existence & Uniqueness for First-Order Homogeneous Linear n-Cyclic ODE
theorem linear_homog_ivp_unique {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    (a y₀ : CyclicRing F n) (t₀ : F) :
    let ySol : F → CyclicRing F n := fun t => cexpA ω (CyclicRing.smul (t - t₀) a) * y₀
    ((∀ t, HasCurveDerivAt ySol (a * ySol t) t) ∧ ySol t₀ = y₀) ∧
    (∀ y : F → CyclicRing F n,
      (∀ t, HasCurveDerivAt y (a * y t) t) → y t₀ = y₀ → ∀ t, y t = ySol t) := by
  intro ySol
  have hsol_deriv : ∀ t, HasCurveDerivAt ySol (a * ySol t) t := by
    intro t
    have hlin : HasCurveDerivAt (fun s => CyclicRing.smul (s - t₀) a) a t := by
      have hid := OF.hasScalarDerivAt_sub (OF.hasScalarDerivAt_id t) (OF.hasScalarDerivAt_const t₀ t)
      rw [OF.sub_zero] at hid
      have h := hasCurveDerivAt_smul_const hω a hid
      rw [CyclicRing.one_smul] at h; exact h
    have hexp := cexpA_comp_deriv hω hlin
    have hmul := hasCurveDerivAt_mul_const hω y₀ hexp
    rw [cyclicRing_mul_assoc hω] at hmul; exact hmul
  have hsol_init : ySol t₀ = y₀ := by
    change cexpA ω (CyclicRing.smul (t₀ - t₀) a) * y₀ = y₀
    rw [OF.sub_self, CyclicRing.zero_smul, cexpA_zero hω, cyclicRing_one_mul hω]
  refine ⟨⟨hsol_deriv, hsol_init⟩, ?_⟩
  intro y hy hy0 t
  -- Integrating factor: g(s) = exp_A(-(s - t₀) * a) * y(s) has derivative 0
  have hg_deriv : ∀ s, HasCurveDerivAt (fun u => cexpA ω (-(CyclicRing.smul (u - t₀) a)) * y u) 0 s := by
    intro s
    have hlin : HasCurveDerivAt (fun u => -(CyclicRing.smul (u - t₀) a)) (-a) s := by
      have hid := OF.hasScalarDerivAt_sub (OF.hasScalarDerivAt_id s) (OF.hasScalarDerivAt_const t₀ s)
      rw [OF.sub_zero] at hid
      have h := hasCurveDerivAt_neg hω (hasCurveDerivAt_smul_const hω a hid)
      rw [CyclicRing.one_smul] at h; exact h
    have hexp := cexpA_comp_deriv hω hlin
    have hp := hasCurveDerivAt_mul hω hexp (hy s)
    have hz : (-a) * cexpA ω (-(CyclicRing.smul (s - t₀) a)) * y s +
              cexpA ω (-(CyclicRing.smul (s - t₀) a)) * (a * y s) = 0 := by
      rw [cyclicRing_neg_mul hω, cyclicRing_neg_mul hω,
          cyclicRing_mul_assoc hω a, cyclicRing_mul_comm hω a,
          cyclicRing_mul_assoc hω, cyclicRing_mul_comm hω (y s) a, CyclicRing.neg_add_cancel]
    rw [hz] at hp; exact hp
  have hconst := curve_zero_deriv_const hω hg_deriv t₀ t
  rw [OF.sub_self, CyclicRing.zero_smul] at hconst
  have hneg0 : -(0 : CyclicRing F n) = 0 :=
    CyclicRing.ext OF.neg_zero (fun _ => OF.neg_zero)
  rw [hneg0, cexpA_zero hω, cyclicRing_one_mul hω, hy0] at hconst
  have hmul := congrArg (cexpA ω (CyclicRing.smul (t - t₀) a) * ·) hconst
  rw [← cyclicRing_mul_assoc hω, cexpA_mul_neg hω, cyclicRing_one_mul hω] at hmul
  exact hmul

-- Theorem 7: Complete Existence & Uniqueness for First-Order Non-Homogeneous Linear ODE (Variation of Parameters)
theorem linear_nonhomog_ivp_unique {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    (a y₀ : CyclicRing F n) (t₀ : F) (b H : F → CyclicRing F n)
    (hH : ∀ t, HasCurveDerivAt H (cexpA ω (-(CyclicRing.smul t a)) * b t) t) :
    let ySol : F → CyclicRing F n := fun t =>
      cexpA ω (CyclicRing.smul (t - t₀) a) * y₀ + cexpA ω (CyclicRing.smul t a) * (H t - H t₀)
    ((∀ t, HasCurveDerivAt ySol (a * ySol t + b t) t) ∧ ySol t₀ = y₀) ∧
    (∀ y : F → CyclicRing F n,
      (∀ t, HasCurveDerivAt y (a * y t + b t) t) → y t₀ = y₀ → ∀ t, y t = ySol t) := by
  intro ySol
  have hsol_deriv : ∀ t, HasCurveDerivAt ySol (a * ySol t + b t) t := by
    intro t
    have h1 := (linear_homog_ivp_unique hω a y₀ t₀).1.1 t
    have hHsub : HasCurveDerivAt (fun s => H s - H t₀) (cexpA ω (-(CyclicRing.smul t a)) * b t) t := by
      have h := hasCurveDerivAt_sub hω (hH t) (hasCurveDerivAt_const hω (H t₀) t)
      have hsub0 : cexpA ω (-(CyclicRing.smul t a)) * b t - 0 = cexpA ω (-(CyclicRing.smul t a)) * b t := by
        change _ + -(0 : CyclicRing F n) = _
        have hneg0 : -(0 : CyclicRing F n) = 0 := CyclicRing.ext OF.neg_zero (fun _ => OF.neg_zero)
        rw [hneg0, CyclicRing.add_zero]
      rw [hsub0] at h; exact h
    have h2 := hasCurveDerivAt_mul hω (cexpA_line_deriv hω a t) hHsub
    have hsum := hasCurveDerivAt_add hω h1 h2
    have hsimp : a * (cexpA ω (CyclicRing.smul (t - t₀) a) * y₀) +
                 (a * cexpA ω (CyclicRing.smul t a) * (H t - H t₀) +
                  cexpA ω (CyclicRing.smul t a) * (cexpA ω (-(CyclicRing.smul t a)) * b t)) =
                 a * ySol t + b t := by
      rw [← cyclicRing_mul_assoc hω (cexpA ω (CyclicRing.smul t a)), cexpA_mul_neg hω,
          cyclicRing_one_mul hω, ← CyclicRing.add_assoc, cyclicRing_mul_assoc hω a,
          ← cyclicRing_left_distrib hω]
    rw [hsimp] at hsum; exact hsum
  have hsol_init : ySol t₀ = y₀ := by
    change cexpA ω (CyclicRing.smul (t₀ - t₀) a) * y₀ + cexpA ω (CyclicRing.smul t₀ a) * (H t₀ - H t₀) = y₀
    rw [OF.sub_self, CyclicRing.zero_smul, cexpA_zero hω, cyclicRing_one_mul hω,
        CyclicRing.sub_self, cyclicRing_mul_zero hω, CyclicRing.add_zero]
  refine ⟨⟨hsol_deriv, hsol_init⟩, ?_⟩
  intro y hy hy0 t
  -- Difference z = y - ySol satisfies homogeneous IVP z' = a * z, z(t₀) = 0
  have hz_deriv : ∀ s, HasCurveDerivAt (fun u => y u - ySol u) (a * (y s - ySol s)) s := by
    intro s
    have hd := hasCurveDerivAt_sub hω (hy s) (hsol_deriv s)
    have hsimp : (a * y s + b s) - (a * ySol s + b s) = a * (y s - ySol s) := by
      rw [CyclicRing.sub_eq_add_neg (a * y s + b s), CyclicRing.sub_eq_add_neg (y s),
          cyclicRing_left_distrib hω a (y s) (-ySol s), cyclicRing_mul_neg hω]
      have hneg_add : ∀ u v : CyclicRing F n, -(u + v) = -u + -v :=
        fun _ _ => CyclicRing.ext (OF.neg_add _ _) (fun _ => OF.neg_add _ _)
      rw [hneg_add, CyclicRing.add_assoc (a * y s) (b s),
          CyclicRing.add_comm (-(a * ySol s)) (-(b s)),
          ← CyclicRing.add_assoc (b s) (-(b s)), CyclicRing.add_neg_cancel, CyclicRing.zero_add]
    rw [hsimp] at hd; exact hd
  have hz0 : y t₀ - ySol t₀ = 0 := by rw [hy0, hsol_init, CyclicRing.sub_self]
  have huniq := (linear_homog_ivp_unique hω a 0 t₀).2 (fun u => y u - ySol u) hz_deriv hz0 t
  dsimp only at huniq
  rw [cyclicRing_mul_zero hω] at huniq
  have hadd := congrArg (· + ySol t) huniq
  rw [CyclicRing.sub_eq_add_neg, CyclicRing.add_assoc, CyclicRing.neg_add_cancel,
      CyclicRing.add_zero, CyclicRing.zero_add] at hadd
  exact hadd

-- Theorem 8: Time-Varying Linear n-Cyclic ODE via Integrating Factor
theorem time_varying_linear_ode_unique {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    (P Q A H : F → CyclicRing F n) (y₀ : CyclicRing F n) (t₀ : F)
    (hA : ∀ t, HasCurveDerivAt A (P t) t)
    (hH : ∀ t, HasCurveDerivAt H (cexpA ω (-A t) * Q t) t) :
    let ySol : F → CyclicRing F n := fun t =>
      cexpA ω (A t - A t₀) * y₀ + cexpA ω (A t) * (H t - H t₀)
    ((∀ t, HasCurveDerivAt ySol (P t * ySol t + Q t) t) ∧ ySol t₀ = y₀) ∧
    (∀ y : F → CyclicRing F n,
      (∀ t, HasCurveDerivAt y (P t * y t + Q t) t) → y t₀ = y₀ → ∀ t, y t = ySol t) := by
  intro ySol
  have hsol_deriv : ∀ t, HasCurveDerivAt ySol (P t * ySol t + Q t) t := by
    intro t
    have hAsub : HasCurveDerivAt (fun s => A s - A t₀) (P t) t := by
      have h := hasCurveDerivAt_sub hω (hA t) (hasCurveDerivAt_const hω (A t₀) t)
      have hsub0 : P t - 0 = P t := by
        change P t + -(0 : CyclicRing F n) = P t
        have hneg0 : -(0 : CyclicRing F n) = 0 := CyclicRing.ext OF.neg_zero (fun _ => OF.neg_zero)
        rw [hneg0, CyclicRing.add_zero]
      rw [hsub0] at h; exact h
    have h1 := hasCurveDerivAt_mul_const hω y₀ (cexpA_comp_deriv hω hAsub)
    have hHsub : HasCurveDerivAt (fun s => H s - H t₀) (cexpA ω (-A t) * Q t) t := by
      have h := hasCurveDerivAt_sub hω (hH t) (hasCurveDerivAt_const hω (H t₀) t)
      have hsub0 : cexpA ω (-A t) * Q t - 0 = cexpA ω (-A t) * Q t := by
        change _ + -(0 : CyclicRing F n) = _
        have hneg0 : -(0 : CyclicRing F n) = 0 := CyclicRing.ext OF.neg_zero (fun _ => OF.neg_zero)
        rw [hneg0, CyclicRing.add_zero]
      rw [hsub0] at h; exact h
    have h2 := hasCurveDerivAt_mul hω (cexpA_comp_deriv hω (hA t)) hHsub
    have hsum := hasCurveDerivAt_add hω h1 h2
    have hsimp : P t * cexpA ω (A t - A t₀) * y₀ +
                 (P t * cexpA ω (A t) * (H t - H t₀) +
                  cexpA ω (A t) * (cexpA ω (-A t) * Q t)) =
                 P t * ySol t + Q t := by
      rw [← cyclicRing_mul_assoc hω (cexpA ω (A t)), cexpA_mul_neg hω, cyclicRing_one_mul hω,
          ← CyclicRing.add_assoc, cyclicRing_mul_assoc hω (P t), cyclicRing_mul_assoc hω (P t),
          ← cyclicRing_left_distrib hω]
    rw [hsimp] at hsum; exact hsum
  have hsol_init : ySol t₀ = y₀ := by
    change cexpA ω (A t₀ - A t₀) * y₀ + cexpA ω (A t₀) * (H t₀ - H t₀) = y₀
    rw [CyclicRing.sub_self, cexpA_zero hω, cyclicRing_one_mul hω,
        CyclicRing.sub_self, cyclicRing_mul_zero hω, CyclicRing.add_zero]
  refine ⟨⟨hsol_deriv, hsol_init⟩, ?_⟩
  intro y hy hy0 t
  -- Integrating factor: g(s) = exp_A(-A(s)) * (y(s) - ySol(s)) has derivative 0
  have hg_deriv : ∀ s, HasCurveDerivAt (fun u => cexpA ω (-A u) * (y u - ySol u)) 0 s := by
    intro s
    have hnegA := hasCurveDerivAt_neg hω (hA s)
    have hexp := cexpA_comp_deriv hω hnegA
    have hz : HasCurveDerivAt (fun u => y u - ySol u) (P s * (y s - ySol s)) s := by
      have hd := hasCurveDerivAt_sub hω (hy s) (hsol_deriv s)
      have hsimp : (P s * y s + Q s) - (P s * ySol s + Q s) = P s * (y s - ySol s) := by
        rw [CyclicRing.sub_eq_add_neg (P s * y s + Q s), CyclicRing.sub_eq_add_neg (y s),
            cyclicRing_left_distrib hω (P s) (y s) (-ySol s), cyclicRing_mul_neg hω]
        have hneg_add : ∀ u v : CyclicRing F n, -(u + v) = -u + -v :=
          fun _ _ => CyclicRing.ext (OF.neg_add _ _) (fun _ => OF.neg_add _ _)
        rw [hneg_add, CyclicRing.add_assoc (P s * y s) (Q s),
            CyclicRing.add_comm (-(P s * ySol s)) (-(Q s)),
            ← CyclicRing.add_assoc (Q s) (-(Q s)), CyclicRing.add_neg_cancel, CyclicRing.zero_add]
      rw [hsimp] at hd; exact hd
    have hp := hasCurveDerivAt_mul hω hexp hz
    have hzero : (-P s) * cexpA ω (-A s) * (y s - ySol s) +
                 cexpA ω (-A s) * (P s * (y s - ySol s)) = 0 := by
      rw [cyclicRing_neg_mul hω, cyclicRing_neg_mul hω,
          cyclicRing_mul_assoc hω (P s), cyclicRing_mul_comm hω (P s),
          cyclicRing_mul_assoc hω, cyclicRing_mul_comm hω (y s - ySol s) (P s), CyclicRing.neg_add_cancel]
    rw [hzero] at hp; exact hp
  have hconst := curve_zero_deriv_const hω hg_deriv t₀ t
  rw [hy0, hsol_init, CyclicRing.sub_self, cyclicRing_mul_zero hω] at hconst
  have hmul := congrArg (cexpA ω (A t) * ·) hconst
  rw [← cyclicRing_mul_assoc hω, cexpA_mul_neg hω, cyclicRing_one_mul hω, cyclicRing_mul_zero hω] at hmul
  have hadd := congrArg (· + ySol t) hmul
  rw [CyclicRing.sub_eq_add_neg, CyclicRing.add_assoc, CyclicRing.neg_add_cancel,
      CyclicRing.add_zero, CyclicRing.zero_add] at hadd
  exact hadd

end CyclicExpODE

-- ============================================================
-- Section 6: Sharp n <= 2 vs. n >= 3 Oscillatory Phenomenon
-- ============================================================

section OscillatoryDichotomy

variable {F : Type} [RealExpTrigField F] {n : Nat}

-- Theorem 9: No Non-Constant Periodic First-Order Linear Homogeneous Solutions for n <= 2
theorem no_periodic_first_order_le2 {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (hn : n ≤ 2)
    (a y₀ : CyclicRing F n) {T : F} (hT : 0 < T)
    (hper : cexpA ω (CyclicRing.smul T a) * y₀ = y₀) :
    ∀ t : F, cexpA ω (CyclicRing.smul t a) * y₀ = y₀ := by
  intro t
  have hw_per := congrArg (wedderburn ω) hper
  rw [wedderburn_mul hω, wedderburn_cexpA hω, wedderburn_smul] at hw_per
  -- Helper: if exp(T * lam) * u = u with T > 0, then exp(t * lam) * u = u
  have hreal_per : ∀ (lam u : F), OF.rexp (T * lam) * u = u → OF.rexp (t * lam) * u = u := by
    intro lam u hu
    by_cases hu0 : u = 0
    · rw [hu0, OF.mul_zero]
    · have hexp1 : OF.rexp (T * lam) = 1 := by
        have h := congrArg (· * OrderedField.inv u) hu
        rw [OF.mul_assoc, OF.mul_inv_cancel u hu0, OF.mul_one] at h; exact h
      have hTlam : T * lam = 0 := OF.rexp_eq_one_iff.mp hexp1
      have hlam0 : lam = 0 := by
        rcases OF.mul_eq_zero hTlam with hT0 | h0
        · exact absurd hT0 (OF.ne_of_gt hT)
        · exact h0
      rw [hlam0, OF.mul_zero, OF.rexp_zero, OF.one_mul]
  rw [← invWedderburn_wedderburn hω (cexpA ω (CyclicRing.smul t a) * y₀),
      ← invWedderburn_wedderburn hω y₀]
  congr 1
  rw [wedderburn_mul hω, wedderburn_cexpA hω, wedderburn_smul, wedderburn_invWedderburn hω]
  apply Wedderburn.ext
  · exact hreal_per _ _ (congrArg Wedderburn.r0 hw_per)
  · exact hreal_per _ _ (congrArg Wedderburn.r1 hw_per)
  · intro i; exact hreal_per _ _ (congrArg (fun w : Wedderburn F n => w.rHalf i) hw_per)
  · intro j
    have hj := j.isLt; unfold cpxDim at hj; omega

-- Theorem 10: Existence of Non-Constant Periodic Oscillatory Solutions for Every n >= 3
theorem exists_periodic_first_order_ge3 {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (hn : 3 ≤ n) :
    let e₁ := elemE1 n ω
    let v₁ := elemV1 n ω
    let y : F → CyclicRing F n := fun t => CyclicRing.smul (OF.rcos t) e₁ + CyclicRing.smul (OF.rsin t) v₁
    CyclicRing.star v₁ = -v₁ ∧
    v₁ * v₁ = -e₁ ∧
    (∀ t : F, y t = cexpA ω (CyclicRing.smul t v₁) * e₁) ∧
    (∀ t : F, HasCurveDerivAt y (v₁ * y t) t) ∧
    y 0 = e₁ ∧
    (∀ t : F, y (t + (1 + 1) * OF.rpi) = y t) ∧
    y OF.rpi = -e₁ ∧
    y OF.rpi ≠ y 0 := by
  intro e₁ v₁ y
  have hstar_v1 : CyclicRing.star v₁ = -v₁ := by
    rw [← invWedderburn_wedderburn hω (CyclicRing.star v₁),
        ← invWedderburn_wedderburn hω (-v₁),
        wedderburn_star hω, wedderburn_neg]
    unfold v₁ elemV1
    rw [wedderburn_invWedderburn hω]
    congr 1
    apply Wedderburn.ext OF.neg_zero.symm OF.neg_zero.symm (fun _ => OF.neg_zero.symm)
    intro j
    change Cpx.conj (if j.val = 0 then Cpx.imag else (0 : Cpx F)) =
           -(if j.val = 0 then Cpx.imag else (0 : Cpx F))
    split
    · exact Cpx.ext OF.neg_zero.symm rfl
    · exact Cpx.ext OF.neg_zero.symm rfl
  have hv1_sq : v₁ * v₁ = -e₁ := by
    have h := elemV1_sq_add_elemE1_sq hω
    have he1_sq : e₁ * e₁ = e₁ := by
      rw [← invWedderburn_wedderburn hω (e₁ * e₁), wedderburn_mul hω]
      unfold e₁ elemE1; rw [wedderburn_invWedderburn hω]
      congr 1
      apply Wedderburn.ext (OF.mul_zero 0) (OF.mul_zero 0) (fun _ => OF.mul_zero 0)
      intro j
      change (if j.val = 0 then (1 : Cpx F) else 0) * (if j.val = 0 then 1 else 0) =
             (if j.val = 0 then 1 else 0)
      split
      · exact Cpx.one_mul 1
      · exact Cpx.mul_zero 0
    rw [he1_sq] at h
    have h2 := congrArg (· + (-e₁)) h
    rw [CyclicRing.add_assoc, CyclicRing.add_neg_cancel, CyclicRing.add_zero, CyclicRing.zero_add] at h2
    exact h2
  have hy_eq : ∀ t : F, y t = cexpA ω (CyclicRing.smul t v₁) * e₁ := by
    intro t
    rw [← invWedderburn_wedderburn hω (y t),
        ← invWedderburn_wedderburn hω (cexpA ω (CyclicRing.smul t v₁) * e₁)]
    congr 1
    unfold y e₁ v₁ elemE1 elemV1
    rw [wedderburn_add, wedderburn_smul, wedderburn_smul, wedderburn_mul hω,
        wedderburn_cexpA hω, wedderburn_smul, wedderburn_invWedderburn hω,
        wedderburn_invWedderburn hω]
    apply Wedderburn.ext
    · change OF.rcos t * 0 + OF.rsin t * 0 = OF.rexp (t * 0) * 0
      rw [OF.mul_zero, OF.mul_zero, OF.add_zero, OF.mul_zero]
    · change OF.rcos t * 0 + OF.rsin t * 0 = OF.rexp (t * 0) * 0
      rw [OF.mul_zero, OF.mul_zero, OF.add_zero, OF.mul_zero]
    · intro _; change OF.rcos t * 0 + OF.rsin t * 0 = OF.rexp (t * 0) * 0
      rw [OF.mul_zero, OF.mul_zero, OF.add_zero, OF.mul_zero]
    · intro j
      change Cpx.smul (OF.rcos t) (if j.val = 0 then (1 : Cpx F) else 0) +
             Cpx.smul (OF.rsin t) (if j.val = 0 then Cpx.imag else 0) =
             Cpx.cexp (Cpx.smul t (if j.val = 0 then Cpx.imag else 0)) * (if j.val = 0 then 1 else 0)
      split
      · rw [Cpx.mul_one]
        apply Cpx.ext
        · change OF.rcos t * 1 + OF.rsin t * 0 = OF.rexp (t * 0) * OF.rcos (t * 1)
          rw [OF.mul_one, OF.mul_zero, OF.add_zero, OF.mul_zero, OF.rexp_zero, OF.one_mul, OF.mul_one]
        · change OF.rcos t * 0 + OF.rsin t * 1 = OF.rexp (t * 0) * OF.rsin (t * 1)
          rw [OF.mul_zero, OF.mul_one, OF.zero_add, OF.mul_zero, OF.rexp_zero, OF.one_mul, OF.mul_one]
      · rw [Cpx.mul_zero]
        exact Cpx.ext (by change OF.rcos t * 0 + OF.rsin t * 0 = 0; rw [OF.mul_zero, OF.mul_zero, OF.add_zero])
                      (by change OF.rcos t * 0 + OF.rsin t * 0 = 0; rw [OF.mul_zero, OF.mul_zero, OF.add_zero])
  have hy_deriv : ∀ t : F, HasCurveDerivAt y (v₁ * y t) t := by
    intro t
    have hfun : y = fun s => cexpA ω (CyclicRing.smul (s - 0) v₁) * e₁ := by
      funext s; rw [OF.sub_zero]; exact hy_eq s
    rw [hfun]
    exact (linear_homog_ivp_unique hω v₁ e₁ 0).1.1 t
  have hy_zero : y 0 = e₁ := by
    change CyclicRing.smul (OF.rcos 0) e₁ + CyclicRing.smul (OF.rsin 0) v₁ = e₁
    rw [OF.rcos_zero, OF.rsin_zero, CyclicRing.one_smul, CyclicRing.zero_smul, CyclicRing.add_zero]
  have hy_per : ∀ t : F, y (t + (1 + 1) * OF.rpi) = y t := by
    intro t
    change CyclicRing.smul (OF.rcos (t + (1 + 1) * OF.rpi)) e₁ +
           CyclicRing.smul (OF.rsin (t + (1 + 1) * OF.rpi)) v₁ = _
    rw [OF.rcos_add_two_pi, OF.rsin_add_two_pi]
  have hy_pi : y OF.rpi = -e₁ := by
    change CyclicRing.smul (OF.rcos OF.rpi) e₁ + CyclicRing.smul (OF.rsin OF.rpi) v₁ = -e₁
    rw [OF.rcos_pi, OF.rsin_pi, CyclicRing.zero_smul, CyclicRing.add_zero]
    apply CyclicRing.ext
    · change (-1 : F) * e₁.a₀ = -e₁.a₀; rw [OF.neg_mul, OF.one_mul]
    · intro k; change (-1 : F) * e₁.coeff k = -e₁.coeff k; rw [OF.neg_mul, OF.one_mul]
  have hy_ne : y OF.rpi ≠ y 0 := by
    rw [hy_pi, hy_zero]
    intro heq
    have h2 : e₁ + e₁ = 0 := by
      have := congrArg (· + e₁) heq
      rw [CyclicRing.neg_add_cancel] at this; exact this.symm
    have hsmul : CyclicRing.smul ((1 : F) + 1) e₁ = 0 := by
      rw [CyclicRing.add_smul, CyclicRing.one_smul]; exact h2
    have hzero : e₁ = 0 := by
      have := congrArg (CyclicRing.smul (OrderedField.inv ((1 : F) + 1))) hsmul
      rw [CyclicRing.smul_smul, OF.inv_mul_cancel _ OF.two_ne_zero, CyclicRing.one_smul,
          CyclicRing.smul_zero] at this
      exact this
    exact elemE1_ne_zero hω hn hzero
  exact ⟨hstar_v1, hv1_sq, hy_eq, hy_deriv, hy_zero, hy_per, hy_pi, hy_ne⟩

end OscillatoryDichotomy

-- ============================================================
-- Section 7: Singular / Zero-Divisor Differential-Algebraic Degeneracy (DAE)
-- ============================================================

section SingularDAE

variable {F : Type} [RealExpTrigField F] {n : Nat}

def wedderburnE0 (n : Nat) : Wedderburn F n :=
  { r0 := 1, r1 := 0, rHalf := fun _ => 0, cpx := fun _ => 0 }

def wedderburnIn (n : Nat) : Wedderburn F n :=
  { r0 := 0, r1 := 1, rHalf := fun _ => 1, cpx := fun _ => 1 }

def elemE0 (n : Nat) (ω : Cpx F) : CyclicRing F n := invWedderburn ω (wedderburnE0 n)
def elemIn (n : Nat) (ω : Cpx F) : CyclicRing F n := invWedderburn ω (wedderburnIn n)

theorem elemE0_mul_elemIn {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) :
    elemE0 n ω * elemIn n ω = 0 := by
  rw [← invWedderburn_wedderburn hω (elemE0 n ω * elemIn n ω), wedderburn_mul hω]
  unfold elemE0 elemIn
  rw [wedderburn_invWedderburn hω, wedderburn_invWedderburn hω]
  have h0 : wedderburnE0 (F := F) n * wedderburnIn n = 0 :=
    Wedderburn.ext (OF.mul_zero 1) (OF.zero_mul 1) (fun _ => OF.zero_mul 1) (fun _ => Cpx.zero_mul 1)
  rw [h0, ← wedderburn_zero ω, invWedderburn_wedderburn hω]

theorem elemIn_ne_zero {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) : elemIn n ω ≠ 0 := by
  intro h
  have hw := congrArg (wedderburn ω) h
  unfold elemIn at hw
  rw [wedderburn_invWedderburn hω, wedderburn_zero] at hw
  have h1 : (1 : F) = 0 := congrArg Wedderburn.r1 hw
  exact OrderedField.zero_ne_one h1.symm

-- Theorem 11a: Algebraic Inconsistency of Singular DAE e₀ * y'(t) = I_n
theorem singular_ode_dae_inconsistent {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) :
    ¬ ∃ (y y' : F → CyclicRing F n),
      (∀ t, HasCurveDerivAt y (y' t) t) ∧ (∀ t, elemE0 n ω * y' t = elemIn n ω) := by
  rintro ⟨_, y', _, heq⟩
  have h0 := congrArg (wedderburn ω) (heq 0)
  rw [wedderburn_mul hω] at h0
  unfold elemE0 elemIn at h0
  rw [wedderburn_invWedderburn hω, wedderburn_invWedderburn hω] at h0
  have hr1 := congrArg Wedderburn.r1 h0
  change (0 : F) * (wedderburn ω (y' 0)).r1 = 1 at hr1
  rw [OF.zero_mul] at hr1
  exact OrderedField.zero_ne_one hr1

-- Theorem 11b: Failure of IVP Uniqueness for Singular DAE e₀ * y'(t) = 0, y(0) = 0
theorem singular_ode_dae_nonunique {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) :
    ∃ (y₁ y₂ y₁' y₂' : F → CyclicRing F n),
      (∀ t, HasCurveDerivAt y₁ (y₁' t) t) ∧ (∀ t, elemE0 n ω * y₁' t = 0) ∧ y₁ 0 = 0 ∧
      (∀ t, HasCurveDerivAt y₂ (y₂' t) t) ∧ (∀ t, elemE0 n ω * y₂' t = 0) ∧ y₂ 0 = 0 ∧
      y₂ 1 ≠ y₁ 1 := by
  refine ⟨fun _ => 0, fun t => CyclicRing.smul t (elemIn n ω),
          fun _ => 0, fun _ => elemIn n ω, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro t; exact hasCurveDerivAt_const hω 0 t
  · intro _; exact cyclicRing_mul_zero hω _
  · intro t
    have h := hasCurveDerivAt_smul_const hω (elemIn n ω) (OF.hasScalarDerivAt_id t)
    rw [CyclicRing.one_smul] at h; exact h
  · intro _; exact elemE0_mul_elemIn hω
  · exact CyclicRing.zero_smul _
  · dsimp only; rw [CyclicRing.one_smul]; exact elemIn_ne_zero hω

-- Theorem 11c: Unit Leading Coefficient Restores Global Existence & Uniqueness
theorem unit_leading_ode_unique {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    (a aInv b y₀ : CyclicRing F n) (ha : a * aInv = 1) (t₀ : F) :
    let ySol : F → CyclicRing F n := fun t => cexpA ω (CyclicRing.smul (t - t₀) (aInv * b)) * y₀
    ((∀ t, HasCurveDerivAt ySol ((aInv * b) * ySol t) t) ∧
     (∀ t, a * ((aInv * b) * ySol t) = b * ySol t) ∧ ySol t₀ = y₀) ∧
    (∀ y y' : F → CyclicRing F n,
      (∀ t, HasCurveDerivAt y (y' t) t) → (∀ t, a * y' t = b * y t) →
      y t₀ = y₀ → ∀ t, y t = ySol t) := by
  intro ySol
  have hhom := linear_homog_ivp_unique hω (aInv * b) y₀ t₀
  refine ⟨⟨hhom.1.1, ?_, hhom.1.2⟩, ?_⟩
  · intro t
    rw [← cyclicRing_mul_assoc hω a (aInv * b), ← cyclicRing_mul_assoc hω a aInv b,
        ha, cyclicRing_one_mul hω]
  · intro y y' hy heq hy0 t
    have hy_std : ∀ s, HasCurveDerivAt y ((aInv * b) * y s) s := by
      intro s
      have h1 := congrArg (aInv * ·) (heq s)
      rw [← cyclicRing_mul_assoc hω aInv a, cyclicRing_mul_comm hω aInv a, ha,
          cyclicRing_one_mul hω, ← cyclicRing_mul_assoc hω aInv b] at h1
      rw [← h1]; exact hy s
    exact hhom.2 y hy_std hy0 t

end SingularDAE

-- ============================================================
-- Section 8: Second-Order Linear n-Cyclic ODEs & Root Explosion
-- ============================================================

section SecondOrderODE

variable {F : Type} [RealExpTrigField F] {n : Nat}

def HasSecondDerivAt (y y' : F → CyclicRing F n) (y'' : CyclicRing F n) (t₀ : F) : Prop :=
  (∀ t, HasCurveDerivAt y (y' t) t) ∧ HasCurveDerivAt y' y'' t₀

-- Theorem 12: Characteristic Polynomial Criterion for Second-Order Linear n-Cyclic ODEs
theorem second_order_exp_sol_iff {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    (p q lam c : CyclicRing F n) :
    let y : F → CyclicRing F n := fun t => cexpA ω (CyclicRing.smul t lam) * c
    let y' : F → CyclicRing F n := fun t => lam * y t
    let y'' : F → CyclicRing F n := fun t => (lam * lam) * y t
    (∀ t, HasSecondDerivAt y y' (y'' t) t) ∧
    ((∀ t, y'' t + p * y' t + q * y t = 0) ↔ (lam * lam + p * lam + q) * c = 0) := by
  intro y y' y''
  have hy1 : ∀ t, HasCurveDerivAt y (y' t) t := by
    intro t
    have h := hasCurveDerivAt_mul_const hω c (cexpA_line_deriv hω lam t)
    rw [cyclicRing_mul_assoc hω] at h; exact h
  have hy2 : ∀ t, HasCurveDerivAt y' (y'' t) t := by
    intro t
    have h := hasCurveDerivAt_const_mul hω lam (hy1 t)
    rw [← cyclicRing_mul_assoc hω lam lam (y t)] at h; exact h
  refine ⟨fun t => ⟨hy1, hy2 t⟩, ?_⟩
  constructor
  · intro h
    have h0 := h 0
    have hy0 : y 0 = c := by
      change cexpA ω (CyclicRing.smul (0 : F) lam) * c = c
      rw [CyclicRing.zero_smul, cexpA_zero hω, cyclicRing_one_mul hω]
    change (lam * lam) * y 0 + p * (lam * y 0) + q * y 0 = 0 at h0
    rw [hy0, ← cyclicRing_mul_assoc hω p lam c, ← cyclicRing_right_distrib hω,
        ← cyclicRing_right_distrib hω] at h0
    exact h0
  · intro hchar t
    change (lam * lam) * (cexpA ω (CyclicRing.smul t lam) * c) +
           p * (lam * (cexpA ω (CyclicRing.smul t lam) * c)) +
           q * (cexpA ω (CyclicRing.smul t lam) * c) = 0
    rw [← cyclicRing_mul_assoc hω p lam,
        ← cyclicRing_right_distrib hω, ← cyclicRing_right_distrib hω,
        cyclicRing_mul_comm hω (cexpA ω (CyclicRing.smul t lam)) c,
        ← cyclicRing_mul_assoc hω, hchar, cyclicRing_zero_mul hω]

-- Theorem 13: Existence & Uniqueness for Second-Order IVP with Unit-Separated Roots
theorem second_order_ivp_unique_distinct_roots {ω : Cpx F} (hω : Cpx.PrimRoot F n ω)
    (p q lam₁ lam₂ u y₀ v₀ : CyclicRing F n)
    (h1 : lam₁ * lam₁ + p * lam₁ + q = 0)
    (h2 : lam₂ * lam₂ + p * lam₂ + q = 0)
    (hu : (lam₂ - lam₁) * u = 1) :
    let c₁ := u * (lam₂ * y₀ - v₀)
    let c₂ := u * (v₀ - lam₁ * y₀)
    let ySol : F → CyclicRing F n := fun t =>
      cexpA ω (CyclicRing.smul t lam₁) * c₁ + cexpA ω (CyclicRing.smul t lam₂) * c₂
    let ySol' : F → CyclicRing F n := fun t =>
      lam₁ * (cexpA ω (CyclicRing.smul t lam₁) * c₁) + lam₂ * (cexpA ω (CyclicRing.smul t lam₂) * c₂)
    let ySol'' : F → CyclicRing F n := fun t =>
      (lam₁ * lam₁) * (cexpA ω (CyclicRing.smul t lam₁) * c₁) +
      (lam₂ * lam₂) * (cexpA ω (CyclicRing.smul t lam₂) * c₂)
    ((∀ t, HasSecondDerivAt ySol ySol' (ySol'' t) t) ∧
     (∀ t, ySol'' t + p * ySol' t + q * ySol t = 0) ∧
     ySol 0 = y₀ ∧ ySol' 0 = v₀) ∧
    (∀ y y' y'' : F → CyclicRing F n,
      (∀ t, HasSecondDerivAt y y' (y'' t) t) →
      (∀ t, y'' t + p * y' t + q * y t = 0) →
      y 0 = y₀ → y' 0 = v₀ → ∀ t, y t = ySol t) := by
  intro c₁ c₂ ySol ySol' ySol''
  -- Vieta identities: p = -(lam₁ + lam₂) and q = lam₁ * lam₂
  have hp_vieta : p = -(lam₁ + lam₂) := by
    have hdiff : (lam₂ * lam₂ + p * lam₂ + q) - (lam₁ * lam₁ + p * lam₁ + q) = 0 := by
      rw [h2, h1, CyclicRing.sub_self]
    have hfac : (lam₂ - lam₁) * (lam₁ + lam₂ + p) = 0 := by
      have hsub_eq : (lam₂ - lam₁) * (lam₁ + lam₂ + p) =
                     (lam₂ * lam₂ + p * lam₂ + q) - (lam₁ * lam₁ + p * lam₁ + q) := by
        rw [← invWedderburn_wedderburn hω ((lam₂ - lam₁) * (lam₁ + lam₂ + p)),
            ← invWedderburn_wedderburn hω ((lam₂ * lam₂ + p * lam₂ + q) - (lam₁ * lam₁ + p * lam₁ + q))]
        congr 1
        rw [wedderburn_mul hω, wedderburn_sub, wedderburn_sub, wedderburn_add, wedderburn_add,
            wedderburn_add, wedderburn_add, wedderburn_add, wedderburn_add,
            wedderburn_mul hω, wedderburn_mul hω, wedderburn_mul hω, wedderburn_mul hω]
        -- Verify the polynomial identity (b - a)(a + b + p) = (b^2 + pb + q) - (a^2 + pa + q) in each factor
        have hidF : ∀ (a b pp qq : F), (b - a) * (a + b + pp) = (b * b + pp * b + qq) - (a * a + pp * a + qq) := by
          intro a b pp qq
          rw [OF.sub_mul, OF.left_distrib b, OF.left_distrib b, OF.left_distrib a, OF.left_distrib a,
              OF.mul_comm b a, OF.mul_comm b pp, OF.mul_comm a pp]
          rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.neg_add, OF.neg_add, OF.neg_add, OF.neg_add]
          -- Cancel a*b and qq cleanly
          have hL : (a * b + b * b + pp * b) + (-(a * a) + -(a * b) + -(pp * a)) =
                    (b * b + pp * b) + (-(a * a) + -(pp * a)) := by
            rw [OF.add_assoc (a * b) (b * b) (pp * b), OF.add_comm (a * b) (b * b + pp * b),
                OF.add_assoc (b * b + pp * b) (a * b),
                OF.add_comm (-(a * a)) (-(a * b)),
                OF.add_assoc (-(a * b)) (-(a * a)) (-(pp * a)),
                ← OF.add_assoc (a * b) (-(a * b)), OF.add_neg_cancel, OF.zero_add]
          have hR : (b * b + pp * b + qq) + (-(a * a) + -(pp * a) + -qq) =
                    (b * b + pp * b) + (-(a * a) + -(pp * a)) := by
            rw [OF.add_assoc (b * b + pp * b) qq, OF.add_comm (-(a * a) + -(pp * a)) (-qq),
                ← OF.add_assoc qq (-qq), OF.add_neg_cancel, OF.zero_add]
          rw [hL, hR]
        have hidC : ∀ (a b pp qq : Cpx F), (b - a) * (a + b + pp) = (b * b + pp * b + qq) - (a * a + pp * a + qq) := by
          intro a b pp qq
          have hneg_add : ∀ x y : Cpx F, -(x + y) = -x + -y :=
            fun _ _ => Cpx.ext (OF.neg_add _ _) (OF.neg_add _ _)
          rw [Cpx.sub_eq_add_neg b a, Cpx.right_distrib, Cpx.neg_mul,
              Cpx.left_distrib b, Cpx.left_distrib b, Cpx.left_distrib a, Cpx.left_distrib a,
              Cpx.mul_comm b a, Cpx.mul_comm b pp, Cpx.mul_comm a pp,
              Cpx.sub_eq_add_neg (b * b + pp * b + qq), hneg_add, hneg_add, hneg_add, hneg_add]
          have hL : (a * b + b * b + pp * b) + (-(a * a) + -(a * b) + -(pp * a)) =
                    (b * b + pp * b) + (-(a * a) + -(pp * a)) := by
            rw [Cpx.add_assoc (a * b) (b * b) (pp * b), Cpx.add_comm (a * b) (b * b + pp * b),
                Cpx.add_assoc (b * b + pp * b) (a * b),
                Cpx.add_comm (-(a * a)) (-(a * b)),
                Cpx.add_assoc (-(a * b)) (-(a * a)) (-(pp * a)),
                ← Cpx.add_assoc (a * b) (-(a * b)), Cpx.add_neg_cancel, Cpx.zero_add]
          have hR : (b * b + pp * b + qq) + (-(a * a) + -(pp * a) + -qq) =
                    (b * b + pp * b) + (-(a * a) + -(pp * a)) := by
            rw [Cpx.add_assoc (b * b + pp * b) qq, Cpx.add_comm (-(a * a) + -(pp * a)) (-qq),
                ← Cpx.add_assoc qq (-qq), Cpx.add_neg_cancel, Cpx.zero_add]
          rw [hL, hR]
        exact Wedderburn.ext (hidF _ _ _ _) (hidF _ _ _ _) (fun _ => hidF _ _ _ _) (fun _ => hidC _ _ _ _)
      rw [hsub_eq]; exact hdiff
    have hmul := congrArg (u * ·) hfac
    rw [← cyclicRing_mul_assoc hω, cyclicRing_mul_comm hω u, hu, cyclicRing_one_mul hω,
        cyclicRing_mul_zero hω] at hmul
    have hadd := congrArg (-(lam₁ + lam₂) + ·) hmul
    rw [← CyclicRing.add_assoc, CyclicRing.neg_add_cancel, CyclicRing.zero_add,
        CyclicRing.add_zero] at hadd
    exact hadd
  have hq_vieta : q = lam₁ * lam₂ := by
    have h1' := h1
    rw [hp_vieta, cyclicRing_neg_mul hω, cyclicRing_right_distrib hω] at h1'
    have hneg_add : ∀ x y : CyclicRing F n, -(x + y) = -x + -y :=
      fun _ _ => CyclicRing.ext (OF.neg_add _ _) (fun _ => OF.neg_add _ _)
    rw [hneg_add, ← CyclicRing.add_assoc (lam₁ * lam₁) (-(lam₁ * lam₁)),
        CyclicRing.add_neg_cancel, CyclicRing.zero_add, cyclicRing_mul_comm hω lam₂ lam₁] at h1'
    have hadd := congrArg ((lam₁ * lam₂) + ·) h1'
    rw [← CyclicRing.add_assoc, CyclicRing.add_neg_cancel, CyclicRing.zero_add,
        CyclicRing.add_zero] at hadd
    exact hadd
  -- Verify ySol solves the ODE and initial conditions
  have hbase1 := second_order_exp_sol_iff hω p q lam₁ c₁
  have hbase2 := second_order_exp_sol_iff hω p q lam₂ c₂
  have hderiv : ∀ t, HasSecondDerivAt ySol ySol' (ySol'' t) t := by
    intro t
    exact ⟨fun s => hasCurveDerivAt_add hω ((hbase1.1 s).1 s) ((hbase2.1 s).1 s),
           hasCurveDerivAt_add hω (hbase1.1 t).2 (hbase2.1 t).2⟩
  have hode : ∀ t, ySol'' t + p * ySol' t + q * ySol t = 0 := by
    intro t
    have hs1 : (lam₁ * lam₁) * (cexpA ω (CyclicRing.smul t lam₁) * c₁) +
               p * (lam₁ * (cexpA ω (CyclicRing.smul t lam₁) * c₁)) +
               q * (cexpA ω (CyclicRing.smul t lam₁) * c₁) = 0 :=
      hbase1.2.mpr (by rw [h1, cyclicRing_zero_mul hω]) t
    have hs2 : (lam₂ * lam₂) * (cexpA ω (CyclicRing.smul t lam₂) * c₂) +
               p * (lam₂ * (cexpA ω (CyclicRing.smul t lam₂) * c₂)) +
               q * (cexpA ω (CyclicRing.smul t lam₂) * c₂) = 0 :=
      hbase2.2.mpr (by rw [h2, cyclicRing_zero_mul hω]) t
    have hswap : ∀ a b c d : CyclicRing F n, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [CyclicRing.add_assoc a b (c + d), ← CyclicRing.add_assoc b c d, CyclicRing.add_comm b c,
          CyclicRing.add_assoc c b d, ← CyclicRing.add_assoc a c (b + d)]
    change ((lam₁ * lam₁) * (cexpA ω (CyclicRing.smul t lam₁) * c₁) +
            (lam₂ * lam₂) * (cexpA ω (CyclicRing.smul t lam₂) * c₂)) +
           p * (lam₁ * (cexpA ω (CyclicRing.smul t lam₁) * c₁) +
                lam₂ * (cexpA ω (CyclicRing.smul t lam₂) * c₂)) +
           q * (cexpA ω (CyclicRing.smul t lam₁) * c₁ +
                cexpA ω (CyclicRing.smul t lam₂) * c₂) = 0
    rw [cyclicRing_left_distrib hω p, cyclicRing_left_distrib hω q,
        hswap ((lam₁ * lam₁) * (cexpA ω (CyclicRing.smul t lam₁) * c₁))
              ((lam₂ * lam₂) * (cexpA ω (CyclicRing.smul t lam₂) * c₂))
              (p * (lam₁ * (cexpA ω (CyclicRing.smul t lam₁) * c₁)))
              (p * (lam₂ * (cexpA ω (CyclicRing.smul t lam₂) * c₂))),
        hswap ((lam₁ * lam₁) * (cexpA ω (CyclicRing.smul t lam₁) * c₁) +
               p * (lam₁ * (cexpA ω (CyclicRing.smul t lam₁) * c₁)))
              ((lam₂ * lam₂) * (cexpA ω (CyclicRing.smul t lam₂) * c₂) +
               p * (lam₂ * (cexpA ω (CyclicRing.smul t lam₂) * c₂)))
              (q * (cexpA ω (CyclicRing.smul t lam₁) * c₁))
              (q * (cexpA ω (CyclicRing.smul t lam₂) * c₂)),
        hs1, hs2, CyclicRing.add_zero]
  have hy0 : ySol 0 = y₀ := by
    change cexpA ω (CyclicRing.smul (0 : F) lam₁) * c₁ + cexpA ω (CyclicRing.smul (0 : F) lam₂) * c₂ = y₀
    rw [CyclicRing.zero_smul, CyclicRing.zero_smul, cexpA_zero hω, cyclicRing_one_mul hω,
        cyclicRing_one_mul hω]
    change u * (lam₂ * y₀ - v₀) + u * (v₀ - lam₁ * y₀) = y₀
    rw [← cyclicRing_left_distrib hω]
    have hsum : (lam₂ * y₀ - v₀) + (v₀ - lam₁ * y₀) = (lam₂ - lam₁) * y₀ := by
      rw [CyclicRing.sub_eq_add_neg, CyclicRing.sub_eq_add_neg, CyclicRing.sub_eq_add_neg,
          cyclicRing_right_distrib hω, cyclicRing_neg_mul hω,
          CyclicRing.add_assoc (lam₂ * y₀) (-v₀), ← CyclicRing.add_assoc (-v₀) v₀,
          CyclicRing.neg_add_cancel, CyclicRing.zero_add]
    rw [hsum, ← cyclicRing_mul_assoc hω, cyclicRing_mul_comm hω u, hu, cyclicRing_one_mul hω]
  have hv0 : ySol' 0 = v₀ := by
    change lam₁ * (cexpA ω (CyclicRing.smul (0 : F) lam₁) * c₁) +
           lam₂ * (cexpA ω (CyclicRing.smul (0 : F) lam₂) * c₂) = v₀
    rw [CyclicRing.zero_smul, CyclicRing.zero_smul, cexpA_zero hω, cyclicRing_one_mul hω,
        cyclicRing_one_mul hω]
    change lam₁ * (u * (lam₂ * y₀ - v₀)) + lam₂ * (u * (v₀ - lam₁ * y₀)) = v₀
    rw [← cyclicRing_mul_assoc hω lam₁ u, cyclicRing_mul_comm hω lam₁ u, cyclicRing_mul_assoc hω u,
        ← cyclicRing_mul_assoc hω lam₂ u, cyclicRing_mul_comm hω lam₂ u, cyclicRing_mul_assoc hω u,
        ← cyclicRing_left_distrib hω]
    have hsum : lam₁ * (lam₂ * y₀ - v₀) + lam₂ * (v₀ - lam₁ * y₀) = (lam₂ - lam₁) * v₀ := by
      rw [CyclicRing.sub_eq_add_neg, CyclicRing.sub_eq_add_neg, CyclicRing.sub_eq_add_neg,
          cyclicRing_left_distrib hω, cyclicRing_left_distrib hω,
          cyclicRing_mul_neg hω, cyclicRing_mul_neg hω, cyclicRing_right_distrib hω,
          cyclicRing_neg_mul hω, ← cyclicRing_mul_assoc hω lam₁ lam₂ y₀,
          ← cyclicRing_mul_assoc hω lam₂ lam₁ y₀, cyclicRing_mul_comm hω lam₂ lam₁]
      rw [CyclicRing.add_comm (lam₁ * lam₂ * y₀) (-(lam₁ * v₀)),
          CyclicRing.add_assoc (-(lam₁ * v₀)),
          CyclicRing.add_comm (lam₂ * v₀) (-(lam₁ * lam₂ * y₀)),
          ← CyclicRing.add_assoc (lam₁ * lam₂ * y₀) (-(lam₁ * lam₂ * y₀)),
          CyclicRing.add_neg_cancel, CyclicRing.zero_add, CyclicRing.add_comm]
    rw [hsum, ← cyclicRing_mul_assoc hω, cyclicRing_mul_comm hω u, hu, cyclicRing_one_mul hω]
  refine ⟨⟨hderiv, hode, hy0, hv0⟩, ?_⟩
  -- Uniqueness via operator factorization (D - lam₂)(D - lam₁) z = 0
  intro y y' y'' hy_sec hy_ode hy_init hv_init t
  let z : F → CyclicRing F n := fun s => y s - ySol s
  let z' : F → CyclicRing F n := fun s => y' s - ySol' s
  let w : F → CyclicRing F n := fun s => z' s - lam₁ * z s
  have hz_d : ∀ s, HasCurveDerivAt z (z' s) s := fun s =>
    hasCurveDerivAt_sub hω ((hy_sec s).1 s) ((hderiv s).1 s)
  have hz'_d : ∀ s, HasCurveDerivAt z' (y'' s - ySol'' s) s := fun s =>
    hasCurveDerivAt_sub hω (hy_sec s).2 (hderiv s).2
  have hw_ode : ∀ s, HasCurveDerivAt w (lam₂ * w s) s := by
    intro s
    have hd := hasCurveDerivAt_sub hω (hz'_d s) (hasCurveDerivAt_const_mul hω lam₁ (hz_d s))
    have hzeq : (y'' s - ySol'' s) + p * z' s + q * z s = 0 := by
      have hsub0 : (y'' s + p * y' s + q * y s) - (ySol'' s + p * ySol' s + q * ySol s) = 0 := by
        rw [hy_ode s, hode s, CyclicRing.sub_self]
      have hneg_add : ∀ a b : CyclicRing F n, -(a + b) = -a + -b :=
        fun _ _ => CyclicRing.ext (OF.neg_add _ _) (fun _ => OF.neg_add _ _)
      have hswap : ∀ a b c d : CyclicRing F n, (a + b) + (c + d) = (a + c) + (b + d) := by
        intro a b c d
        rw [CyclicRing.add_assoc a b (c + d), ← CyclicRing.add_assoc b c d, CyclicRing.add_comm b c,
            CyclicRing.add_assoc c b d, ← CyclicRing.add_assoc a c (b + d)]
      have hrearr : (y'' s + p * y' s + q * y s) - (ySol'' s + p * ySol' s + q * ySol s) =
                    (y'' s - ySol'' s) + p * z' s + q * z s := by
        change (y'' s + p * y' s + q * y s) + -(ySol'' s + p * ySol' s + q * ySol s) =
               (y'' s + -ySol'' s) + p * (y' s + -ySol' s) + q * (y s + -ySol s)
        rw [hneg_add, hneg_add,
            cyclicRing_left_distrib hω p (y' s) (-ySol' s),
            cyclicRing_left_distrib hω q (y s) (-ySol s),
            cyclicRing_mul_neg hω p (ySol' s), cyclicRing_mul_neg hω q (ySol s),
            hswap (y'' s + p * y' s) (q * y s) (-(ySol'' s) + -(p * ySol' s)) (-(q * ySol s)),
            hswap (y'' s) (p * y' s) (-(ySol'' s)) (-(p * ySol' s))]
      rw [← hrearr]; exact hsub0
    have hfactor : (y'' s - ySol'' s) - lam₁ * z' s = lam₂ * w s := by
      have hneg_add : ∀ a b : CyclicRing F n, -(a + b) = -a + -b :=
        fun _ _ => CyclicRing.ext (OF.neg_add _ _) (fun _ => OF.neg_add _ _)
      have h1' : y'' s - ySol'' s = -(p * z' s + q * z s) := by
        have := congrArg (· + -(p * z' s + q * z s)) hzeq
        rw [CyclicRing.zero_add, CyclicRing.add_assoc (y'' s - ySol'' s) (p * z' s) (q * z s),
            CyclicRing.add_assoc (y'' s - ySol'' s) (p * z' s + q * z s),
            CyclicRing.add_neg_cancel, CyclicRing.add_zero] at this
        exact this
      have hneg_neg : ∀ a : CyclicRing F n, -(-a) = a :=
        fun _ => CyclicRing.ext (OF.neg_neg _) (fun _ => OF.neg_neg _)
      rw [h1', hp_vieta, hq_vieta, cyclicRing_neg_mul hω, cyclicRing_right_distrib hω,
          hneg_add, hneg_neg]
      change (lam₁ * z' s + lam₂ * z' s) + -(lam₁ * lam₂ * z s) + -(lam₁ * z' s) =
             lam₂ * (z' s + -(lam₁ * z s))
      rw [cyclicRing_left_distrib hω lam₂, cyclicRing_mul_neg hω,
          ← cyclicRing_mul_assoc hω lam₂ lam₁ (z s), cyclicRing_mul_comm hω lam₂ lam₁,
          CyclicRing.add_comm (lam₁ * z' s) (lam₂ * z' s),
          CyclicRing.add_assoc (lam₂ * z' s) (lam₁ * z' s),
          CyclicRing.add_comm (lam₁ * z' s) (-(lam₁ * lam₂ * z s)),
          CyclicRing.add_assoc (lam₂ * z' s), CyclicRing.add_assoc (-(lam₁ * lam₂ * z s)),
          CyclicRing.add_neg_cancel, CyclicRing.add_zero]
    rw [hfactor] at hd; exact hd
  have hw0 : w 0 = 0 := by
    change (y' 0 - ySol' 0) - lam₁ * (y 0 - ySol 0) = 0
    rw [hy_init, hv_init, hy0, hv0, CyclicRing.sub_self, CyclicRing.sub_self,
        cyclicRing_mul_zero hω, CyclicRing.sub_self]
  have hw_zero : ∀ s, w s = 0 := by
    intro s
    have h := (linear_homog_ivp_unique hω lam₂ 0 0).2 w hw_ode hw0 s
    dsimp only at h; rw [cyclicRing_mul_zero hω] at h; exact h
  have hz_ode : ∀ s, HasCurveDerivAt z (lam₁ * z s) s := by
    intro s
    have hws := hw_zero s
    have hz'eq : z' s = lam₁ * z s := by
      have := congrArg (· + lam₁ * z s) hws
      change (z' s - lam₁ * z s) + lam₁ * z s = 0 + lam₁ * z s at this
      rw [CyclicRing.sub_eq_add_neg, CyclicRing.add_assoc, CyclicRing.neg_add_cancel,
          CyclicRing.add_zero, CyclicRing.zero_add] at this
      exact this
    rw [← hz'eq]; exact hz_d s
  have hz0 : z 0 = 0 := by change y 0 - ySol 0 = 0; rw [hy_init, hy0, CyclicRing.sub_self]
  have hz_zero := (linear_homog_ivp_unique hω lam₁ 0 0).2 z hz_ode hz0 t
  dsimp only at hz_zero; rw [cyclicRing_mul_zero hω] at hz_zero
  have hadd := congrArg (· + ySol t) hz_zero
  change (y t - ySol t) + ySol t = 0 + ySol t at hadd
  rw [CyclicRing.sub_eq_add_neg, CyclicRing.add_assoc, CyclicRing.neg_add_cancel,
      CyclicRing.add_zero, CyclicRing.zero_add] at hadd
  exact hadd

-- Theorem 14: Zero-Divisor Root Explosion (lambda^2 = 1 has at least 4 distinct roots for all n >= 1)
theorem char_poly_root_count_ge4 {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) :
    let r₁ : CyclicRing F n := 1
    let r₂ : CyclicRing F n := -1
    let r₃ : CyclicRing F n := elemE0 n ω - elemIn n ω
    let r₄ : CyclicRing F n := elemIn n ω - elemE0 n ω
    (r₁ * r₁ = 1 ∧ r₂ * r₂ = 1 ∧ r₃ * r₃ = 1 ∧ r₄ * r₄ = 1) ∧
    (r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄) := by
  intro r₁ r₂ r₃ r₄
  have h1ne_neg1 : (1 : F) ≠ -1 := by
    intro h
    have h2 : (1 : F) + 1 = 0 := by
      have := congrArg (· + (1 : F)) h
      rw [OF.neg_add_cancel] at this; exact this
    exact OF.two_ne_zero h2
  have hr3_w : wedderburn ω r₃ = ⟨1, -1, fun _ => -1, fun _ => -1⟩ := by
    unfold r₃ elemE0 elemIn
    rw [wedderburn_sub, wedderburn_invWedderburn hω, wedderburn_invWedderburn hω]
    exact Wedderburn.ext (OF.sub_zero 1) (OF.zero_sub 1) (fun _ => OF.zero_sub 1)
      (fun _ => Cpx.ext (OF.zero_sub 1) (OF.zero_sub (0 : F)))
  have hr4_w : wedderburn ω r₄ = ⟨-1, 1, fun _ => 1, fun _ => 1⟩ := by
    unfold r₄ elemE0 elemIn
    rw [wedderburn_sub, wedderburn_invWedderburn hω, wedderburn_invWedderburn hω]
    exact Wedderburn.ext (OF.zero_sub 1) (OF.sub_zero 1) (fun _ => OF.sub_zero 1)
      (fun _ => Cpx.ext (OF.sub_zero 1) (OF.sub_self (0 : F)))
  have hsq : r₁ * r₁ = 1 ∧ r₂ * r₂ = 1 ∧ r₃ * r₃ = 1 ∧ r₄ * r₄ = 1 := by
    refine ⟨cyclicRing_one_mul hω 1, ?_, ?_, ?_⟩
    · rw [cyclicRing_neg_mul hω, cyclicRing_mul_neg hω, cyclicRing_one_mul hω]
      exact CyclicRing.ext (OF.neg_neg 1) (fun _ => OF.neg_neg 0)
    · rw [← invWedderburn_wedderburn hω (r₃ * r₃), wedderburn_mul hω, hr3_w]
      have h1 : (⟨1, -1, fun _ => -1, fun _ => -1⟩ : Wedderburn F n) *
                ⟨1, -1, fun _ => -1, fun _ => -1⟩ = 1 :=
        Wedderburn.ext (OF.one_mul 1) (by change (-1 : F) * (-1) = 1; rw [OF.neg_mul_neg, OF.one_mul])
          (fun _ => by change (-1 : F) * (-1) = 1; rw [OF.neg_mul_neg, OF.one_mul])
          (fun _ => by change (-1 : Cpx F) * (-1) = 1; rw [Cpx.neg_mul, Cpx.mul_neg, Cpx.one_mul]
                       exact Cpx.ext (OF.neg_neg 1) (OF.neg_neg 0))
      rw [h1, ← wedderburn_one ω, invWedderburn_wedderburn hω]
    · rw [← invWedderburn_wedderburn hω (r₄ * r₄), wedderburn_mul hω, hr4_w]
      have h1 : (⟨-1, 1, fun _ => 1, fun _ => 1⟩ : Wedderburn F n) *
                ⟨-1, 1, fun _ => 1, fun _ => 1⟩ = 1 :=
        Wedderburn.ext (by change (-1 : F) * (-1) = 1; rw [OF.neg_mul_neg, OF.one_mul]) (OF.one_mul 1)
          (fun _ => OF.one_mul 1) (fun _ => Cpx.one_mul 1)
      rw [h1, ← wedderburn_one ω, invWedderburn_wedderburn hω]
  refine ⟨hsq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hw := congrArg (fun x => (wedderburn ω x).r0) h
    rw [wedderburn_neg, wedderburn_one] at hw; exact h1ne_neg1 hw
  · intro h; have hw := congrArg (fun x => (wedderburn ω x).r1) h
    rw [wedderburn_one, hr3_w] at hw; exact h1ne_neg1 hw
  · intro h; have hw := congrArg (fun x => (wedderburn ω x).r0) h
    rw [wedderburn_one, hr4_w] at hw; exact h1ne_neg1 hw
  · intro h; have hw := congrArg (fun x => (wedderburn ω x).r0) h
    rw [wedderburn_neg, wedderburn_one, hr3_w] at hw; exact h1ne_neg1 hw.symm
  · intro h; have hw := congrArg (fun x => (wedderburn ω x).r1) h
    rw [wedderburn_neg, wedderburn_one, hr4_w] at hw; exact h1ne_neg1 hw.symm
  · intro h; have hw := congrArg (fun x => (wedderburn ω x).r0) h
    rw [hr3_w, hr4_w] at hw; exact h1ne_neg1 hw

end SecondOrderODE

-- ============================================================
-- Section 9: Involution-Coupled Non-A-Linear ODE (y' = y*) — Sharp n <= 2 vs. n >= 3 Dichotomy
-- ============================================================

section InvolutionODE

variable {F : Type} [RealExpTrigField F] {n : Nat}

-- Theorem 15a: For n <= 2, y' = y* coincides with y' = y and has unique solution y(t) = exp(t) * y₀
theorem star_ode_le2 {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (hn : n ≤ 2) (y₀ : CyclicRing F n) :
    let ySol : F → CyclicRing F n := fun t => CyclicRing.smul (OF.rexp t) y₀
    ((∀ t, HasCurveDerivAt ySol (CyclicRing.star (ySol t)) t) ∧ ySol 0 = y₀) ∧
    (∀ y : F → CyclicRing F n,
      (∀ t, HasCurveDerivAt y (CyclicRing.star (y t)) t) → y 0 = y₀ → ∀ t, y t = ySol t) := by
  intro ySol
  have hy_eq : ∀ t, ySol t = cexpA ω (CyclicRing.smul (t - 0) 1) * y₀ := by
    intro t
    rw [OF.sub_zero, ← invWedderburn_wedderburn hω (ySol t),
        ← invWedderburn_wedderburn hω (cexpA ω (CyclicRing.smul t 1) * y₀)]
    congr 1
    rw [wedderburn_smul, wedderburn_mul hω, wedderburn_cexpA hω, wedderburn_smul, wedderburn_one]
    apply Wedderburn.ext
    · change OF.rexp t * (wedderburn ω y₀).r0 = OF.rexp (t * 1) * (wedderburn ω y₀).r0
      rw [OF.mul_one]
    · change OF.rexp t * (wedderburn ω y₀).r1 = OF.rexp (t * 1) * (wedderburn ω y₀).r1
      rw [OF.mul_one]
    · intro i; change OF.rexp t * (wedderburn ω y₀).rHalf i = OF.rexp (t * 1) * (wedderburn ω y₀).rHalf i
      rw [OF.mul_one]
    · intro j; have hj := j.isLt; unfold cpxDim at hj; omega
  have hhom := linear_homog_ivp_unique hω 1 y₀ 0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t
    rw [CyclicRing.star_le2 hn]
    have hfun : ySol = fun s => cexpA ω (CyclicRing.smul (s - 0) 1) * y₀ := funext hy_eq
    rw [hfun]
    have h := hhom.1.1 t
    rw [cyclicRing_one_mul hω] at h; exact h
  · change CyclicRing.smul (OF.rexp (0 : F)) y₀ = y₀
    rw [OF.rexp_zero, CyclicRing.one_smul]
  · intro y hy hy0 t
    have hy1 : ∀ s, HasCurveDerivAt y (1 * y s) s := by
      intro s; rw [cyclicRing_one_mul hω, ← CyclicRing.star_le2 hn (y s)]; exact hy s
    rw [hy_eq t]; exact hhom.2 y hy1 hy0 t

-- Theorem 15b: For every n >= 3, y' = y* with y(0) = v₁ has unique exponentially decaying solution y(t) = exp(-t) * v₁
theorem star_ode_ge3_saddle {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (hn : 3 ≤ n) :
    let v₁ := elemV1 n ω
    let ySol : F → CyclicRing F n := fun t => CyclicRing.smul (OF.rexp (-t)) v₁
    ((∀ t, HasCurveDerivAt ySol (CyclicRing.star (ySol t)) t) ∧ ySol 0 = v₁) ∧
    (∀ y : F → CyclicRing F n,
      (∀ t, HasCurveDerivAt y (CyclicRing.star (y t)) t) → y 0 = v₁ → ∀ t, y t = ySol t) ∧
    (∀ t : F, t ≠ 0 → ySol t ≠ CyclicRing.smul (OF.rexp t) v₁) := by
  intro v₁ ySol
  have hstar_v1 : CyclicRing.star v₁ = -v₁ := (exists_periodic_first_order_ge3 hω hn).1
  have hsol_deriv : ∀ t, HasCurveDerivAt ySol (CyclicRing.star (ySol t)) t := by
    intro t
    have hneg_exp : OF.HasScalarDerivAt (fun s => OF.rexp (-s)) (-OF.rexp (-t)) t := by
      have h1 := OF.hasScalarDerivAt_comp_linear (-1) 0 t (OF.rexp_deriv ((-1 : F) * t + 0))
      have hfun : (fun s : F => OF.rexp ((-1 : F) * s + 0)) = (fun s => OF.rexp (-s)) := by
        funext s; rw [OF.neg_mul, OF.one_mul, OF.add_zero]
      rw [hfun, OF.neg_mul, OF.one_mul, OF.add_zero, OF.neg_mul, OF.one_mul] at h1; exact h1
    have hd := hasCurveDerivAt_smul_const hω v₁ hneg_exp
    have hstar_eq : CyclicRing.star (ySol t) = CyclicRing.smul (-OF.rexp (-t)) v₁ := by
      rw [← invWedderburn_wedderburn hω (CyclicRing.star (ySol t)),
          ← invWedderburn_wedderburn hω (CyclicRing.smul (-OF.rexp (-t)) v₁)]
      congr 1
      change wedderburn ω (CyclicRing.star (CyclicRing.smul (OF.rexp (-t)) v₁)) = _
      rw [wedderburn_star hω, wedderburn_smul, wedderburn_smul]
      have hwv : Wedderburn.starW (wedderburn ω v₁) = -wedderburn ω v₁ := by
        rw [← wedderburn_star hω, hstar_v1, wedderburn_neg]
      apply Wedderburn.ext
      · change OF.rexp (-t) * (wedderburn ω v₁).r0 = (-OF.rexp (-t)) * (wedderburn ω v₁).r0
        have h0 := congrArg Wedderburn.r0 (wedderburn_invWedderburn hω (wedderburnElemV1 (F := F) n))
        change (wedderburn ω v₁).r0 = 0 at h0
        rw [h0, OF.mul_zero, OF.mul_zero]
      · change OF.rexp (-t) * (wedderburn ω v₁).r1 = (-OF.rexp (-t)) * (wedderburn ω v₁).r1
        have h1 := congrArg Wedderburn.r1 (wedderburn_invWedderburn hω (wedderburnElemV1 (F := F) n))
        change (wedderburn ω v₁).r1 = 0 at h1
        rw [h1, OF.mul_zero, OF.mul_zero]
      · intro i
        change OF.rexp (-t) * (wedderburn ω v₁).rHalf i = (-OF.rexp (-t)) * (wedderburn ω v₁).rHalf i
        have hh := congrArg (fun w : Wedderburn F n => w.rHalf i) (wedderburn_invWedderburn hω (wedderburnElemV1 (F := F) n))
        change (wedderburn ω v₁).rHalf i = 0 at hh
        rw [hh, OF.mul_zero, OF.mul_zero]
      · intro j
        change Cpx.conj (Cpx.smul (OF.rexp (-t)) ((wedderburn ω v₁).cpx j)) =
               Cpx.smul (-OF.rexp (-t)) ((wedderburn ω v₁).cpx j)
        rw [Cpx.conj_smul]
        have hj := congrArg (fun w : Wedderburn F n => w.cpx j) hwv
        change Cpx.conj ((wedderburn ω v₁).cpx j) = -((wedderburn ω v₁).cpx j) at hj
        rw [hj]
        exact Cpx.ext (by change OF.rexp (-t) * (-_) = (-OF.rexp (-t)) * _; rw [OF.mul_neg, OF.neg_mul])
                      (by change OF.rexp (-t) * (-_) = (-OF.rexp (-t)) * _; rw [OF.mul_neg, OF.neg_mul])
    rw [hstar_eq]; exact hd
  have hsol_init : ySol 0 = v₁ := by
    change CyclicRing.smul (OF.rexp (-0 : F)) v₁ = v₁
    rw [OF.neg_zero, OF.rexp_zero, CyclicRing.one_smul]
  refine ⟨⟨hsol_deriv, hsol_init⟩, ?_, ?_⟩
  · -- Uniqueness via Wedderburn real/imaginary decoupling: u' = u, v' = -v
    intro y hy hy0 t
    have hdiff_star : ∀ s, HasCurveDerivAt (fun u => y u - ySol u) (CyclicRing.star (y s - ySol s)) s := by
      intro s
      have hd := hasCurveDerivAt_sub hω (hy s) (hsol_deriv s)
      have hstar_sub : CyclicRing.star (y s) - CyclicRing.star (ySol s) = CyclicRing.star (y s - ySol s) := by
        rw [← invWedderburn_wedderburn hω (CyclicRing.star (y s) - CyclicRing.star (ySol s)),
            ← invWedderburn_wedderburn hω (CyclicRing.star (y s - ySol s)),
            wedderburn_sub, wedderburn_star hω, wedderburn_star hω, wedderburn_star hω, wedderburn_sub]
        congr 1
        exact Wedderburn.ext rfl rfl (fun _ => rfl) (fun j => by
          change Cpx.conj _ - Cpx.conj _ = Cpx.conj (_ - _)
          rw [Cpx.sub_eq_add_neg, Cpx.sub_eq_add_neg, Cpx.conj_add, Cpx.conj_neg])
      rw [hstar_sub] at hd; exact hd
    -- In Wedderburn coordinates, z = y - ySol has z(0) = 0 and:
    -- real parts satisfy u' = u -> (exp(-t) u)' = 0 -> u = 0
    -- imaginary parts satisfy v' = -v -> (exp(t) v)' = 0 -> v = 0
    let z : F → CyclicRing F n := fun s => y s - ySol s
    have hz0 : z 0 = 0 := by change y 0 - ySol 0 = 0; rw [hy0, hsol_init, CyclicRing.sub_self]
    have hscalar_plus : ∀ f : F → F, (∀ s, OF.HasScalarDerivAt f (f s) s) → f 0 = 0 → f t = 0 := by
      intro f hf hf0
      have hd : ∀ s, OF.HasScalarDerivAt (fun u => OF.rexp (-u) * f u) 0 s := by
        intro s
        have h1 : OF.HasScalarDerivAt (fun u => OF.rexp (-u)) (-OF.rexp (-s)) s := by
          have h := OF.hasScalarDerivAt_comp_linear (-1) 0 s (OF.rexp_deriv ((-1 : F) * s + 0))
          have hfun : (fun u : F => OF.rexp ((-1 : F) * u + 0)) = (fun u => OF.rexp (-u)) := by
            funext u; rw [OF.neg_mul, OF.one_mul, OF.add_zero]
          rw [hfun, OF.neg_mul, OF.one_mul, OF.add_zero, OF.neg_mul, OF.one_mul] at h; exact h
        have hp := OF.hasScalarDerivAt_mul h1 (hf s)
        rw [OF.neg_mul, OF.neg_add_cancel] at hp; exact hp
      have hc := OF.zero_deriv_const hd 0 t
      rw [hf0, OF.mul_zero] at hc
      have hmul := congrArg (OF.rexp t * ·) hc
      rw [← OF.mul_assoc, OF.rexp_mul_neg, OF.one_mul, OF.mul_zero] at hmul; exact hmul
    have hscalar_minus : ∀ f : F → F, (∀ s, OF.HasScalarDerivAt f (-f s) s) → f 0 = 0 → f t = 0 := by
      intro f hf hf0
      have hd : ∀ s, OF.HasScalarDerivAt (fun u => OF.rexp u * f u) 0 s := by
        intro s
        have hp := OF.hasScalarDerivAt_mul (OF.rexp_deriv s) (hf s)
        rw [OF.mul_neg, OF.add_neg_cancel] at hp; exact hp
      have hc := OF.zero_deriv_const hd 0 t
      rw [hf0, OF.mul_zero] at hc
      have hmul := congrArg (OF.rexp (-t) * ·) hc
      rw [← OF.mul_assoc, OF.rexp_neg_mul, OF.one_mul, OF.mul_zero] at hmul; exact hmul
    have hw_comp : ∀ s,
        OF.HasScalarDerivAt (fun u => (wedderburn ω (z u)).r0) (wedderburn ω (z s)).r0 s ∧
        OF.HasScalarDerivAt (fun u => (wedderburn ω (z u)).r1) (wedderburn ω (z s)).r1 s ∧
        (∀ i, OF.HasScalarDerivAt (fun u => (wedderburn ω (z u)).rHalf i) ((wedderburn ω (z s)).rHalf i) s) ∧
        (∀ j, Cpx.HasCpxDerivAt (fun u => (wedderburn ω (z u)).cpx j) (Cpx.conj ((wedderburn ω (z s)).cpx j)) s) := by
      intro s
      have h := (hasCurveDerivAt_iff_wedderburn hω).mp (hdiff_star s)
      rw [wedderburn_star hω] at h
      exact hasWedDerivAt_iff_comp.mp h
    have hwz0 : wedderburn ω (z 0) = 0 := by rw [hz0, wedderburn_zero]
    have hzt : z t = 0 := by
      rw [← invWedderburn_wedderburn hω (z t)]
      have hwzt : wedderburn ω (z t) = 0 := by
        apply Wedderburn.ext
        · exact hscalar_plus _ (fun s => (hw_comp s).1) (congrArg Wedderburn.r0 hwz0)
        · exact hscalar_plus _ (fun s => (hw_comp s).2.1) (congrArg Wedderburn.r1 hwz0)
        · intro i; exact hscalar_plus _ (fun s => (hw_comp s).2.2.1 i)
            (congrArg (fun w : Wedderburn F n => w.rHalf i) hwz0)
        · intro j
          apply Cpx.ext
          · exact hscalar_plus _ (fun s => (Cpx.hasCpxDerivAt_iff_comp.mp ((hw_comp s).2.2.2 j)).1)
              (congrArg (fun w : Wedderburn F n => (w.cpx j).re) hwz0)
          · exact hscalar_minus _ (fun s => (Cpx.hasCpxDerivAt_iff_comp.mp ((hw_comp s).2.2.2 j)).2)
              (congrArg (fun w : Wedderburn F n => (w.cpx j).im) hwz0)
      rw [hwzt, ← wedderburn_zero ω, invWedderburn_wedderburn hω]
    have hadd := congrArg (· + ySol t) hzt
    change (y t - ySol t) + ySol t = 0 + ySol t at hadd
    rw [CyclicRing.sub_eq_add_neg, CyclicRing.add_assoc, CyclicRing.neg_add_cancel,
        CyclicRing.add_zero, CyclicRing.zero_add] at hadd
    exact hadd
  · -- For t ≠ 0, exp(-t) * v₁ ≠ exp(t) * v₁
    intro t ht heq
    have hw := congrArg (wedderburn ω) heq
    change wedderburn ω (CyclicRing.smul (OF.rexp (-t)) v₁) =
           wedderburn ω (CyclicRing.smul (OF.rexp t) v₁) at hw
    rw [wedderburn_smul, wedderburn_smul] at hw
    unfold v₁ elemV1 at hw
    rw [wedderburn_invWedderburn hω] at hw
    have hj0 : 0 < cpxDim n := by unfold cpxDim; omega
    have him := congrArg (fun w : Wedderburn F n => (w.cpx ⟨0, hj0⟩).im) hw
    change OF.rexp (-t) * 1 = OF.rexp t * 1 at him
    rw [OF.mul_one, OF.mul_one] at him
    have hmul := congrArg (OF.rexp t * ·) him
    rw [OF.rexp_mul_neg, ← OF.rexp_add] at hmul
    have ht2 : t + t = 0 := OF.rexp_eq_one_iff.mp hmul.symm
    have hfac : ((1 : F) + 1) * t = 0 := by rw [OF.right_distrib, OF.one_mul]; exact ht2
    rcases OF.mul_eq_zero hfac with htwo | ht0
    · exact OF.two_ne_zero htwo
    · exact ht ht0

end InvolutionODE

end

-- ============================================================
-- Section 10: Axiom Audit
-- ============================================================

#print axioms invWedderburn_wedderburn
#print axioms wedderburn_invWedderburn
#print axioms no_real_ah_isometry_ge3
#print axioms isUnit_iff_wedderburn
#print axioms hasCurveDerivAt_iff_wedderburn
#print axioms hasWedDerivAt_iff_comp
#print axioms ode_iff_wedderburn
#print axioms cexpA_zero
#print axioms cexpA_add
#print axioms cexpA_isUnit
#print axioms cexpA_line_deriv
#print axioms linear_homog_ivp_unique
#print axioms linear_nonhomog_ivp_unique
#print axioms time_varying_linear_ode_unique
#print axioms no_periodic_first_order_le2
#print axioms exists_periodic_first_order_ge3
#print axioms singular_ode_dae_inconsistent
#print axioms singular_ode_dae_nonunique
#print axioms unit_leading_ode_unique
#print axioms second_order_exp_sol_iff
#print axioms second_order_ivp_unique_distinct_roots
#print axioms char_poly_root_count_ge4
#print axioms star_ode_le2
#print axioms star_ode_ge3_saddle

end CyclicNeutrosophicODE
