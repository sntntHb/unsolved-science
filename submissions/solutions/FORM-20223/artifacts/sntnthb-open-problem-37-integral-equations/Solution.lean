/-
  Complete Lean 4 Resolution of Open Problem 37 (FORM-20223, Part 14):
  n-Cyclic Refined Neutrosophic Integral Equations over R_n(I)
  for all n >= 1.

  Source: A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings
  And Number Theory", JNFS Vol. 3, No. 2, pp. 37-42 (2022),
  DOI: 10.54216/jnfs.030204.

  Standalone pure Lean 4 (v4.36.0), Init-only, zero external imports.
-/

namespace CyclicNeutrosophicIE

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


end CyclicExpODE

-- ============================================================
-- Section 6: Archimedean Property, Mean Value Inequality,
--            and n-Cyclic Riemann Integration
-- ============================================================

section IntegrationFoundation

variable {F : Type}

-- Basic ordered-field helper lemmas
private theorem neg_lt_zero_of_pos [OrderedField F] {a : F} (h : 0 < a) : -a < 0 := by
  have h1 := OF.add_lt_add_right h (-a)
  rw [OF.zero_add, OF.add_neg_cancel] at h1; exact h1

private theorem neg_pos_of_neg [OrderedField F] {a : F} (h : a < 0) : 0 < -a := by
  have h1 := OF.add_lt_add_right h (-a)
  rw [OF.zero_add, OF.add_neg_cancel] at h1; exact h1

private theorem neg_lt_neg [OrderedField F] {a b : F} (h : a < b) : -b < -a := by
  have h1 := OF.add_lt_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
  have hr : b + (-a + -b) = -a := by rw [OF.add_comm (-a) (-b), ← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
  rw [hl, hr] at h1; exact h1

private theorem lt_irrefl_of [OrderedField F] (a : F) : ¬(a < a) :=
  fun h => ((OF.lt_iff a a).mp h).2 rfl

private theorem neg_abs_le_self [OrderedField F] (a : F) : -OF.abs a ≤ a :=
  (OF.abs_le_iff.mp (OF.le_refl (OF.abs a))).1

private theorem add_lt_add_of [OrderedField F] {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OF.lt_trans (OF.add_lt_add_right h1 c) (OF.add_lt_add_left h2 b)

private theorem div_lt_iff_of [OrderedField F] {a b c : F} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have h1 := OF.mul_lt_mul_of_pos_right h hb
    rw [OF.div_mul_cancel a b (OF.ne_of_gt hb)] at h1; exact h1
  · intro h
    have h1 := OF.mul_lt_mul_of_pos_right h (OF.inv_pos hb)
    rw [OF.mul_assoc, OF.mul_inv_cancel b (OF.ne_of_gt hb), OF.mul_one] at h1
    exact h1

-- Archimedean property derived from Dedekind completeness
theorem archimedean_of_complete [CompleteOrderedField F] (x : F) :
    ∃ N : Nat, x < OF.ofNat N := by
  by_cases h : ∃ N : Nat, x < OF.ofNat N
  · exact h
  · exfalso
    have hbdd : ∀ y : F, (∃ N : Nat, y = OF.ofNat N) → y ≤ x := by
      intro y ⟨N, hy⟩
      subst hy
      exact OF.le_of_not_gt (fun hlt => h ⟨N, hlt⟩)
    obtain ⟨s, hs_ub, hs_lub⟩ :=
      CompleteOrderedField.exists_lub (fun y : F => ∃ N : Nat, y = OF.ofNat N)
        ⟨0, ⟨0, rfl⟩⟩ ⟨x, hbdd⟩
    have hnot_ub : ¬(∀ y : F, (∃ N : Nat, y = OF.ofNat N) → y ≤ s - 1) := by
      intro hub
      have hle := hs_lub (s - 1) hub
      have hlt : s - 1 < s := by
        have h1 := OF.add_lt_add_left (neg_lt_zero_of_pos OF.zero_lt_one) s
        rw [OF.add_zero] at h1; exact h1
      exact OF.not_le_of_gt hlt hle
    have hex : ∃ N : Nat, s - 1 < OF.ofNat N := by
      by_cases h1 : ∃ N : Nat, s - 1 < OF.ofNat N
      · exact h1
      · exfalso; apply hnot_ub; intro y ⟨N, hy⟩; subst hy
        exact OF.le_of_not_gt (fun hlt => h1 ⟨N, hlt⟩)
    rcases hex with ⟨N, hN⟩
    have hN1 : s < OF.ofNat (N + 1) := by
      change s < OF.ofNat N + 1
      have h2 := OF.add_lt_add_right hN 1
      rw [OF.sub_add_cancel] at h2; exact h2
    exact OF.not_le_of_gt hN1 (hs_ub (OF.ofNat (N + 1)) ⟨N + 1, rfl⟩)

-- Interval strict monotonicity from positive derivative on [a, b]
theorem strict_mono_of_pos_deriv_on [CompleteOrderedField F] {f g : F → F} {a b : F}
    (hf : ∀ t, a ≤ t → t ≤ b → OF.HasScalarDerivAt f (g t) t)
    (hg : ∀ t, a ≤ t → t ≤ b → 0 < g t)
    (hlt : a < b) : f a < f b := by
  let S : F → Prop := fun x =>
    a ≤ x ∧ x ≤ b ∧ ∀ u, a < u → u ≤ x → f a < f u
  have ha_in : S a := ⟨OF.le_refl a, OF.le_of_lt hlt, fun u h1 h2 =>
    absurd h2 (OF.not_le_of_gt h1)⟩
  have hbdd : ∀ x, S x → x ≤ b := fun _ hx => hx.2.1
  obtain ⟨c, hc_ub, hc_lub⟩ := CompleteOrderedField.exists_lub S ⟨a, ha_in⟩ ⟨b, hbdd⟩
  have hac : a ≤ c := hc_ub a ha_in
  have hcb : c ≤ b := hc_lub b hbdd
  obtain ⟨δ, hδ, H⟩ := hf c hac hcb (g c / (1 + 1)) (OF.half_pos (hg c hac hcb))
  have hright : ∀ h, 0 < h → h < δ → f c < f (c + h) := by
    intro h hh_pos hh_lt
    have habs : OF.abs h = h := OF.abs_of_nonneg (OF.le_of_lt hh_pos)
    have hb := H h (by rw [habs]; exact hh_lt)
    rw [habs] at hb
    have hlow := (OF.abs_le_iff.mp hb).1
    have hstep : g c / (1 + 1) * h ≤ f (c + h) - f c := by
      have h1 := OF.add_le_add_right hlow (g c * h)
      rw [OF.sub_add_cancel] at h1
      have h2 : -(g c / (1 + 1) * h) + g c * h = g c / (1 + 1) * h := by
        have hgc : g c * h = g c / (1 + 1) * h + g c / (1 + 1) * h := by
          rw [← OF.right_distrib, OF.half_add_half]
        rw [hgc, ← OF.add_assoc, OF.neg_add_cancel, OF.zero_add]
      rw [h2] at h1; exact h1
    exact OF.sub_pos.mp (OF.lt_of_lt_of_le (OF.mul_pos (OF.half_pos (hg c hac hcb)) hh_pos) hstep)
  have hleft : ∀ h, 0 < h → h < δ → f (c - h) < f c := by
    intro h hh_pos hh_lt
    have habs : OF.abs (-h) = h := by rw [OF.abs_neg, OF.abs_of_nonneg (OF.le_of_lt hh_pos)]
    have hb := H (-h) (by rw [habs]; exact hh_lt)
    rw [habs] at hb
    have hhi := (OF.abs_le_iff.mp hb).2
    have hstep : f (c - h) - f c ≤ -(g c / (1 + 1) * h) := by
      have h1 := OF.add_le_add_right hhi (g c * (-h))
      rw [OF.sub_add_cancel] at h1
      have h2 : g c / (1 + 1) * h + g c * (-h) = -(g c / (1 + 1) * h) := by
        rw [OF.mul_neg]
        have hgc : g c * h = g c / (1 + 1) * h + g c / (1 + 1) * h := by
          rw [← OF.right_distrib, OF.half_add_half]
        rw [hgc, OF.neg_add, ← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
      rw [h2] at h1; exact h1
    have hneg : f (c - h) - f c < 0 :=
      OF.lt_of_le_of_lt hstep (neg_lt_zero_of_pos (OF.mul_pos (OF.half_pos (hg c hac hcb)) hh_pos))
    exact OF.sub_pos.mp (by rw [← OF.neg_sub]; exact neg_pos_of_neg hneg)
  have hc_in : S c := by
    refine ⟨hac, hcb, fun u hau huc => ?_⟩
    by_cases hlt_u : u < c
    · have hnot : ¬(∀ x, S x → x ≤ u) := fun hub => OF.not_le_of_gt hlt_u (hc_lub u hub)
      have hex : ∃ x, S x ∧ u < x := by
        by_cases he : ∃ x, S x ∧ u < x
        · exact he
        · exfalso; apply hnot; intro x hx
          exact OF.le_of_not_gt (fun hgt => he ⟨x, hx, hgt⟩)
      rcases hex with ⟨x, hx, hux⟩
      exact hx.2.2 u hau (OF.le_of_lt hux)
    · have heq : u = c := OF.le_antisymm huc (OF.le_of_not_gt hlt_u)
      rw [heq]
      have hca : a < c := by rw [← heq]; exact hau
      let h := OF.fmin (c - a) δ / (1 + 1)
      have hh_pos : 0 < h := OF.half_pos (OF.lt_fmin (OF.sub_pos.mpr hca) hδ)
      have hh_lt_δ : h < δ := OF.lt_of_lt_of_le (OF.half_lt_self (OF.lt_fmin (OF.sub_pos.mpr hca) hδ)) (OF.fmin_le_right _ _)
      have hh_lt_ca : h < c - a := OF.lt_of_lt_of_le (OF.half_lt_self (OF.lt_fmin (OF.sub_pos.mpr hca) hδ)) (OF.fmin_le_left _ _)
      have ha_lt_ch : a < c - h := by
        have h1 := OF.add_lt_add_left (neg_lt_neg hh_lt_ca) c
        rw [OF.neg_sub, OF.add_comm c (a - c), OF.sub_add_cancel] at h1
        exact h1
      have hch_lt_c : c - h < c := by
        have h1 := OF.add_lt_add_left (neg_lt_zero_of_pos hh_pos) c
        rw [OF.add_zero] at h1; exact h1
      have hnot : ¬(∀ x, S x → x ≤ c - h) := fun hub => OF.not_le_of_gt hch_lt_c (hc_lub (c - h) hub)
      have hex : ∃ x, S x ∧ c - h < x := by
        by_cases he : ∃ x, S x ∧ c - h < x
        · exact he
        · exfalso; apply hnot; intro x hx
          exact OF.le_of_not_gt (fun hgt => he ⟨x, hx, hgt⟩)
      rcases hex with ⟨x, hx, hchx⟩
      exact OF.lt_trans (hx.2.2 (c - h) ha_lt_ch (OF.le_of_lt hchx)) (hleft h hh_pos hh_lt_δ)
  have hceqb : c = b := by
    by_cases hlt_cb : c < b
    · exfalso
      let h := OF.fmin (b - c) δ / (1 + 1)
      have hh_pos : 0 < h := OF.half_pos (OF.lt_fmin (OF.sub_pos.mpr hlt_cb) hδ)
      have hh_lt_δ : h < δ := OF.lt_of_lt_of_le (OF.half_lt_self (OF.lt_fmin (OF.sub_pos.mpr hlt_cb) hδ)) (OF.fmin_le_right _ _)
      have hh_lt_bc : h < b - c := OF.lt_of_lt_of_le (OF.half_lt_self (OF.lt_fmin (OF.sub_pos.mpr hlt_cb) hδ)) (OF.fmin_le_left _ _)
      have hch_le_b : c + h ≤ b := by
        have h1 := OF.add_lt_add_left hh_lt_bc c
        rw [OF.add_comm c (b - c), OF.sub_add_cancel] at h1
        exact OF.le_of_lt h1
      have hch_in : S (c + h) := by
        refine ⟨OF.le_trans hac (OF.le_of_lt (by have := OF.add_lt_add_left hh_pos c; rw [OF.add_zero] at this; exact this)), hch_le_b, fun u hau huch => ?_⟩
        rcases OF.le_total u c with huc | hcu
        · exact hc_in.2.2 u hau huc
        · by_cases heq : u = c
          · rw [heq]; exact hc_in.2.2 c (by rw [← heq]; exact hau) (OF.le_refl c)
          · have hcu_lt : c < u := (OF.lt_iff c u).mpr ⟨hcu, fun h' => heq h'.symm⟩
            have huc_pos : 0 < u - c := OF.sub_pos.mpr hcu_lt
            have huc_lt_δ : u - c < δ := by
              have h1 : u - c ≤ h := by
                have h2 := OF.add_le_add_right huch (-c)
                rw [OF.add_comm c h, OF.add_assoc, OF.add_neg_cancel, OF.add_zero] at h2
                exact h2
              exact OF.lt_of_le_of_lt h1 hh_lt_δ
            have hfc_lt_fu : f c < f u := by
              have h1 := hright (u - c) huc_pos huc_lt_δ
              rw [OF.add_comm c (u - c), OF.sub_add_cancel] at h1; exact h1
            by_cases hac_eq : a = c
            · rw [hac_eq]; exact hfc_lt_fu
            · exact OF.lt_trans (hc_in.2.2 c ((OF.lt_iff a c).mpr ⟨hac, hac_eq⟩) (OF.le_refl c)) hfc_lt_fu
      have hlt_c : c < c + h := by
        have := OF.add_lt_add_left hh_pos c; rw [OF.add_zero] at this; exact this
      exact OF.not_le_of_gt hlt_c (hc_ub (c + h) hch_in)
    · exact OF.le_antisymm hcb (OF.le_of_not_gt hlt_cb)
  rw [hceqb] at hc_in
  exact hc_in.2.2 b hlt (OF.le_refl b)

-- Mean Value Inequality: |f'(t)| ≤ M on [a, b] implies |f(b) - f(a)| ≤ M * (b - a)
theorem abs_sub_le_of_deriv_le [CompleteOrderedField F] {f g : F → F} {a b M : F}
    (hab : a ≤ b) (_hM : 0 ≤ M)
    (hf : ∀ t, a ≤ t → t ≤ b → OF.HasScalarDerivAt f (g t) t)
    (hbd : ∀ t, a ≤ t → t ≤ b → OF.abs (g t) ≤ M) :
    OF.abs (f b - f a) ≤ M * (b - a) := by
  by_cases heq : a = b
  · subst heq; rw [OF.sub_self, OF.abs_zero, OF.sub_self, OF.mul_zero]; exact OF.le_refl 0
  · have hlt : a < b := (OF.lt_iff a b).mpr ⟨hab, heq⟩
    have hba_pos : 0 < b - a := OF.sub_pos.mpr hlt
    have hupper : ∀ ε : F, 0 < ε → f b - f a ≤ (M + ε) * (b - a) := by
      intro ε hε
      let h : F → F := fun t => (M + ε) * t - f t
      have hh : ∀ t, a ≤ t → t ≤ b → OF.HasScalarDerivAt h ((M + ε) - g t) t := by
        intro t hat htb
        have hlin : OF.HasScalarDerivAt (fun s => (M + ε) * s) (M + ε) t := by
          have h1 := OF.hasScalarDerivAt_mul (OF.hasScalarDerivAt_const (M + ε) t) (OF.hasScalarDerivAt_id t)
          rw [OF.zero_mul, OF.zero_add, OF.mul_one] at h1; exact h1
        exact OF.hasScalarDerivAt_sub hlin (hf t hat htb)
      have hpos : ∀ t, a ≤ t → t ≤ b → 0 < (M + ε) - g t := by
        intro t hat htb
        have hle : g t ≤ M := (OF.abs_le_iff.mp (hbd t hat htb)).2
        have hlt1 : g t < M + ε := OF.lt_of_le_of_lt hle (by
          have h1 := OF.add_lt_add_left hε M; rw [OF.add_zero] at h1; exact h1)
        exact OF.sub_pos.mpr hlt1
      have hlt_h := strict_mono_of_pos_deriv_on hh hpos hlt
      have h1 : (M + ε) * a - f a < (M + ε) * b - f b := hlt_h
      have h2 : f b - f a < (M + ε) * (b - a) := by
        rw [OF.mul_sub]
        have h3 := OF.add_lt_add_right h1 (f b - (M + ε) * a)
        have hlhs : (M + ε) * a - f a + (f b - (M + ε) * a) = f b - f a := by
          simp only [OF.sub_eq_add_neg]
          rw [OF.add_comm ((M + ε) * a) (-f a), OF.add_assoc (-f a),
              OF.add_comm ((M + ε) * a), OF.add_assoc (f b), OF.neg_add_cancel, OF.add_zero,
              OF.add_comm (-f a)]
        have hrhs : (M + ε) * b - f b + (f b - (M + ε) * a) = (M + ε) * b - (M + ε) * a := by
          simp only [OF.sub_eq_add_neg]
          rw [OF.add_assoc ((M + ε) * b), ← OF.add_assoc (-f b) (f b), OF.neg_add_cancel, OF.zero_add]
        rw [hlhs, hrhs] at h3; exact h3
      exact OF.le_of_lt h2
    have hlower : ∀ ε : F, 0 < ε → -(f b - f a) ≤ (M + ε) * (b - a) := by
      intro ε hε
      let h : F → F := fun t => (M + ε) * t + f t
      have hh : ∀ t, a ≤ t → t ≤ b → OF.HasScalarDerivAt h ((M + ε) + g t) t := by
        intro t hat htb
        have hlin : OF.HasScalarDerivAt (fun s => (M + ε) * s) (M + ε) t := by
          have h1 := OF.hasScalarDerivAt_mul (OF.hasScalarDerivAt_const (M + ε) t) (OF.hasScalarDerivAt_id t)
          rw [OF.zero_mul, OF.zero_add, OF.mul_one] at h1; exact h1
        exact OF.hasScalarDerivAt_add hlin (hf t hat htb)
      have hpos : ∀ t, a ≤ t → t ≤ b → 0 < (M + ε) + g t := by
        intro t hat htb
        have hge : -M ≤ g t := (OF.abs_le_iff.mp (hbd t hat htb)).1
        have hlt1 : -(M + ε) < g t := OF.lt_of_lt_of_le (by
          rw [OF.neg_add]
          have h1 := OF.add_lt_add_left (neg_lt_zero_of_pos hε) (-M)
          rw [OF.add_zero] at h1; exact h1) hge
        have h1 := OF.add_lt_add_left hlt1 (M + ε)
        rw [OF.add_neg_cancel] at h1; exact h1
      have hlt_h := strict_mono_of_pos_deriv_on hh hpos hlt
      have h1 : (M + ε) * a + f a < (M + ε) * b + f b := hlt_h
      have h2 : f a - f b < (M + ε) * (b - a) := by
        rw [OF.mul_sub]
        have h3 := OF.add_lt_add_right h1 (-f b - (M + ε) * a)
        have hlhs : (M + ε) * a + f a + (-f b - (M + ε) * a) = f a - f b := by
          simp only [OF.sub_eq_add_neg]
          rw [OF.add_comm ((M + ε) * a) (f a), OF.add_assoc (f a),
              OF.add_comm ((M + ε) * a), OF.add_assoc (-f b), OF.neg_add_cancel, OF.add_zero]
        have hrhs : (M + ε) * b + f b + (-f b - (M + ε) * a) = (M + ε) * b - (M + ε) * a := by
          simp only [OF.sub_eq_add_neg]
          rw [OF.add_assoc ((M + ε) * b), ← OF.add_assoc (f b) (-f b), OF.add_neg_cancel, OF.zero_add]
        rw [hlhs, hrhs] at h3; exact h3
      rw [OF.neg_sub]; exact OF.le_of_lt h2
    have hle_all : ∀ ε : F, 0 < ε → OF.abs (f b - f a) ≤ M * (b - a) + ε := by
      intro ε hε
      let δ := ε / (b - a)
      have hδ : 0 < δ := OF.div_pos hε hba_pos
      have hmul : (M + δ) * (b - a) = M * (b - a) + ε := by
        rw [OF.right_distrib, OF.div_mul_cancel ε (b - a) (OF.ne_of_gt hba_pos)]
      rw [← hmul]
      unfold OF.abs; split
      · exact hupper δ hδ
      · exact hlower δ hδ
    exact OF.le_of_not_gt (fun hgt => by
      let ε := (OF.abs (f b - f a) - M * (b - a)) / (1 + 1)
      have hε : 0 < ε := OF.half_pos (OF.sub_pos.mpr hgt)
      have h1 := hle_all ε hε
      have h2 : M * (b - a) + ε < OF.abs (f b - f a) := by
        have hlt_half := OF.half_lt_self (OF.sub_pos.mpr hgt)
        have h3 := OF.add_lt_add_right hlt_half (M * (b - a))
        rw [OF.sub_add_cancel, OF.add_comm] at h3
        exact h3
      exact OF.not_le_of_gt h2 h1)

-- Helper finite sums and maxima over Nat
section NatSums

variable [OrderedField F] {n : Nat}

def natSumF (f : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => natSumF f k + f k

def natMaxF (f : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => OF.fmax (natMaxF f k) (f k)

def natSumA (f : Nat → CyclicRing F n) : Nat → CyclicRing F n
  | 0 => 0
  | k + 1 => natSumA f k + f k

def natSumW (f : Nat → Wedderburn F n) : Nat → Wedderburn F n
  | 0 => 0
  | k + 1 => natSumW f k + f k

theorem natSumF_congr {f g : Nat → F} {m : Nat} (h : ∀ k, k < m → f k = g k) :
    natSumF f m = natSumF g m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    simp only [natSumF, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h r (Nat.lt_succ_self r)]

theorem natSumA_congr {f g : Nat → CyclicRing F n} {m : Nat} (h : ∀ k, k < m → f k = g k) :
    natSumA f m = natSumA g m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    simp only [natSumA, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h r (Nat.lt_succ_self r)]

theorem natSumW_congr {f g : Nat → Wedderburn F n} {m : Nat} (h : ∀ k, k < m → f k = g k) :
    natSumW f m = natSumW g m := by
  induction m with
  | zero => rfl
  | succ r ih =>
    simp only [natSumW, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h r (Nat.lt_succ_self r)]

theorem natSumF_le {f g : Nat → F} {m : Nat} (h : ∀ k, k < m → f k ≤ g k) :
    natSumF f m ≤ natSumF g m := by
  induction m with
  | zero => exact OF.le_refl 0
  | succ r ih =>
    simp only [natSumF]
    exact OF.add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h r (Nat.lt_succ_self r))

theorem natSumF_mul_left (c : F) (f : Nat → F) (m : Nat) :
    natSumF (fun k => c * f k) m = c * natSumF f m := by
  induction m with
  | zero => exact (OF.mul_zero c).symm
  | succ r ih => simp only [natSumF, ih, OF.left_distrib]

theorem natSumF_telesc (p : Nat → F) (m : Nat) :
    natSumF (fun k => p (k + 1) - p k) m = p m - p 0 := by
  induction m with
  | zero => exact (OF.sub_self (p 0)).symm
  | succ r ih =>
    change natSumF (fun k => p (k + 1) - p k) r + (p (r + 1) - p r) = p (r + 1) - p 0
    rw [ih, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg,
        OF.add_comm (p r + -p 0) (p (r + 1) + -p r), OF.add_assoc (p (r + 1)),
        ← OF.add_assoc (-p r) (p r), OF.neg_add_cancel, OF.zero_add]

theorem natSumF_add (f g : Nat → F) (m : Nat) :
    natSumF (fun k => f k + g k) m = natSumF f m + natSumF g m := by
  induction m with
  | zero => exact (OF.add_zero 0).symm
  | succ r ih =>
    simp only [natSumF, ih]
    rw [OF.add_assoc, ← OF.add_assoc (natSumF g r) (f r) (g r),
        OF.add_comm (natSumF g r) (f r), OF.add_assoc (f r), ← OF.add_assoc]

theorem natSumF_abs_le (f : Nat → F) (m : Nat) :
    OF.abs (natSumF f m) ≤ natSumF (fun k => OF.abs (f k)) m := by
  induction m with
  | zero => simp only [natSumF, OF.abs_zero]; exact OF.le_refl 0
  | succ r ih =>
    simp only [natSumF]
    exact OF.le_trans (OF.abs_add _ _) (OF.add_le_add ih (OF.le_refl _))

theorem natMaxF_le {f : Nat → F} {m : Nat} {B : F} (hB : 0 ≤ B)
    (h : ∀ k, k < m → f k ≤ B) : natMaxF f m ≤ B := by
  induction m with
  | zero => exact hB
  | succ r ih =>
    simp only [natMaxF]
    exact OF.fmax_le (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h r (Nat.lt_succ_self r))

theorem le_natMaxF {f : Nat → F} {m k : Nat} (hk : k < m) : f k ≤ natMaxF f m := by
  induction m with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ r ih =>
    simp only [natMaxF]
    by_cases hkr : k = r
    · subst hkr; exact OF.le_fmax_right _ _
    · exact OF.le_trans (ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkr)) (OF.le_fmax_left _ _)

theorem wedderburn_natSumA (ω : Cpx F) (f : Nat → CyclicRing F n) (m : Nat) :
    wedderburn ω (natSumA f m) = natSumW (fun k => wedderburn ω (f k)) m := by
  induction m with
  | zero => exact wedderburn_zero ω
  | succ k ih => simp only [natSumA, natSumW, wedderburn_add, ih]

theorem coeffNorm_natSumA_le (f : Nat → CyclicRing F n) (m : Nat) :
    CyclicRing.coeffNorm (natSumA f m) ≤ natSumF (fun k => CyclicRing.coeffNorm (f k)) m := by
  induction m with
  | zero => simp only [natSumA, natSumF, CyclicRing.coeffNorm_zero]; exact OF.le_refl 0
  | succ k ih =>
    simp only [natSumA, natSumF]
    exact OF.le_trans (CyclicRing.coeffNorm_add _ _) (OF.add_le_add ih (OF.le_refl _))

theorem natSumA_zero (m : Nat) : natSumA (fun _ => (0 : CyclicRing F n)) m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [natSumA, ih, CyclicRing.add_zero]

theorem natSumA_add (f g : Nat → CyclicRing F n) (m : Nat) :
    natSumA (fun k => f k + g k) m = natSumA f m + natSumA g m := by
  induction m with
  | zero => exact (CyclicRing.add_zero 0).symm
  | succ k ih =>
    simp only [natSumA, ih]
    rw [CyclicRing.add_assoc, ← CyclicRing.add_assoc (natSumA g k) (f k) (g k),
        CyclicRing.add_comm (natSumA g k) (f k), CyclicRing.add_assoc (f k), ← CyclicRing.add_assoc]

theorem natSumA_neg (f : Nat → CyclicRing F n) (m : Nat) :
    natSumA (fun k => -(f k)) m = -(natSumA f m) := by
  induction m with
  | zero =>
    apply CyclicRing.ext
    · change (0 : F) = -0; exact OF.neg_zero.symm
    · intro _; change (0 : F) = -0; exact OF.neg_zero.symm
  | succ k ih =>
    simp only [natSumA, ih]
    apply CyclicRing.ext
    · change -(natSumA f k).a₀ + -(f k).a₀ = -((natSumA f k).a₀ + (f k).a₀)
      exact (OF.neg_add _ _).symm
    · intro j
      change -(natSumA f k).coeff j + -(f k).coeff j = -((natSumA f k).coeff j + (f k).coeff j)
      exact (OF.neg_add _ _).symm

theorem natSumA_smul (c : F) (f : Nat → CyclicRing F n) (m : Nat) :
    natSumA (fun k => CyclicRing.smul c (f k)) m = CyclicRing.smul c (natSumA f m) := by
  induction m with
  | zero => exact (CyclicRing.smul_zero c).symm
  | succ k ih => simp only [natSumA, ih, CyclicRing.smul_add]

theorem natSumA_smul_const (c : CyclicRing F n) (f : Nat → F) (m : Nat) :
    natSumA (fun k => CyclicRing.smul (f k) c) m = CyclicRing.smul (natSumF f m) c := by
  induction m with
  | zero => exact (CyclicRing.zero_smul c).symm
  | succ k ih => simp only [natSumA, natSumF, ih, CyclicRing.add_smul]

theorem natSumA_mul_left {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (c : CyclicRing F n)
    (f : Nat → CyclicRing F n) (m : Nat) :
    natSumA (fun k => c * f k) m = c * natSumA f m := by
  induction m with
  | zero => exact (cyclicRing_mul_zero hω c).symm
  | succ k ih => simp only [natSumA, ih, cyclicRing_left_distrib hω]

theorem natSumA_star (f : Nat → CyclicRing F n) (m : Nat) :
    natSumA (fun k => (f k).star) m = (natSumA f m).star := by
  induction m with
  | zero =>
    apply CyclicRing.ext
    · rfl
    · intro _; rfl
  | succ k ih =>
    simp only [natSumA, ih]
    apply CyclicRing.ext
    · rfl
    · intro _; rfl

theorem natSumA_a0 (f : Nat → CyclicRing F n) (m : Nat) :
    (natSumA f m).a₀ = natSumF (fun k => (f k).a₀) m := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [natSumA, natSumF, ← ih]; rfl

theorem natSumA_coeff (f : Nat → CyclicRing F n) (m : Nat) (j : Fin n) :
    (natSumA f m).coeff j = natSumF (fun k => (f k).coeff j) m := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [natSumA, natSumF, ← ih]; rfl

theorem natSumA_append (f : Nat → CyclicRing F n) (m₁ m₂ : Nat) :
    natSumA f (m₁ + m₂) = natSumA f m₁ + natSumA (fun k => f (m₁ + k)) m₂ := by
  induction m₂ with
  | zero => simp only [Nat.add_zero, natSumA, CyclicRing.add_zero]
  | succ r ih =>
    have h1 : m₁ + (r + 1) = (m₁ + r) + 1 := Nat.add_assoc m₁ r 1
    rw [h1, natSumA, ih, natSumA, CyclicRing.add_assoc]

-- Helper: finSum reindexing by a bijection on Fin n
theorem finSum_reindex {m : Nat} (σ τ : Fin m → Fin m)
    (hστ : ∀ k, σ (τ k) = k) (hτσ : ∀ k, τ (σ k) = k) (f : Fin m → F) :
    OF.finSum (fun k => f (σ k)) = OF.finSum f := by
  have h1 : OF.finSum (fun k => f (σ k)) =
      OF.finSum (fun k => OF.finSum (fun j => if j = σ k then f j else 0)) := by
    apply OF.finSum_congr; intro k
    have hcongr : OF.finSum (fun j => if j = σ k then f j else 0) =
        OF.finSum (fun j => if j = σ k then f (σ k) else 0) :=
      OF.finSum_congr (fun j => by by_cases hj : j = σ k <;> simp [hj])
    rw [hcongr, OF.finSum_single (σ k) (f (σ k))]
  rw [h1, OF.finSum_swap]
  apply OF.finSum_congr; intro j
  have h2 : (fun k : Fin m => if j = σ k then f j else 0) =
      (fun k : Fin m => if k = τ j then f j else 0) := by
    funext k
    by_cases hk : k = τ j
    · subst hk; rw [hστ j]; simp
    · have hne : j ≠ σ k := fun h => hk (by rw [h, hτσ k])
      simp [hk, hne]
  rw [h2]; exact OF.finSum_single (τ j) (f j)

private theorem le_finSum_of_nonneg {m : Nat} {f : Fin m → F}
    (hnn : ∀ i, 0 ≤ f i) (j : Fin m) : f j ≤ OF.finSum f := by
  have h1 : f j = OF.finSum (fun i => if i = j then f j else 0) := (OF.finSum_single j (f j)).symm
  rw [h1]
  apply OF.finSum_le; intro i
  by_cases hi : i = j
  · subst hi; simp only [↓reduceIte]; exact OF.le_refl _
  · simp only [hi, ↓reduceIte]; exact hnn i

-- Submultiplicativity and star-invariance of coeffNorm
theorem coeffNorm_star (x : CyclicRing F n) :
    CyclicRing.coeffNorm x.star = CyclicRing.coeffNorm x := by
  unfold CyclicRing.coeffNorm CyclicRing.star
  dsimp only
  congr 1
  by_cases hn : n = 0
  · subst hn; rfl
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hbij : ∀ (f : Fin n → F),
        OF.finSum (fun k : Fin n => f ⟨(n - k.val) % n, Nat.mod_lt _ hpos⟩) = OF.finSum f := by
      intro f
      exact finSum_reindex
        (fun k : Fin n => ⟨(n - k.val) % n, Nat.mod_lt _ hpos⟩)
        (fun k : Fin n => ⟨(n - k.val) % n, Nat.mod_lt _ hpos⟩)
        (fun k => by
          ext; dsimp only
          by_cases hk : k.val = 0
          · rw [hk, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
          · have h1 : n - k.val < n := Nat.sub_lt hpos (Nat.pos_of_ne_zero hk)
            rw [Nat.mod_eq_of_lt h1]
            have h2 : n - (n - k.val) = k.val := Nat.sub_sub_self (Nat.le_of_lt k.isLt)
            rw [h2, Nat.mod_eq_of_lt k.isLt])
        (fun k => by
          ext; dsimp only
          by_cases hk : k.val = 0
          · rw [hk, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
          · have h1 : n - k.val < n := Nat.sub_lt hpos (Nat.pos_of_ne_zero hk)
            rw [Nat.mod_eq_of_lt h1]
            have h2 : n - (n - k.val) = k.val := Nat.sub_sub_self (Nat.le_of_lt k.isLt)
            rw [h2, Nat.mod_eq_of_lt k.isLt])
        f
    exact hbij (fun k => OF.abs (x.coeff k))

theorem coeffNorm_mul_le (x y : CyclicRing F n) :
    CyclicRing.coeffNorm (x * y) ≤ CyclicRing.coeffNorm x * CyclicRing.coeffNorm y := by
  unfold CyclicRing.coeffNorm
  change OF.abs (x.a₀ * y.a₀) + OF.finSum (fun k : Fin n => OF.abs (x.a₀ * y.coeff k + y.a₀ * x.coeff k +
      OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))) ≤
    (OF.abs x.a₀ + OF.finSum (fun k => OF.abs (x.coeff k))) *
    (OF.abs y.a₀ + OF.finSum (fun k => OF.abs (y.coeff k)))
  have h1 : OF.finSum (fun k : Fin n => OF.abs (x.a₀ * y.coeff k + y.a₀ * x.coeff k +
      OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))) ≤
      OF.abs x.a₀ * OF.finSum (fun k => OF.abs (y.coeff k)) +
      OF.abs y.a₀ * OF.finSum (fun k => OF.abs (x.coeff k)) +
      OF.finSum (fun j => OF.abs (x.coeff j)) * OF.finSum (fun k => OF.abs (y.coeff k)) := by
    have hstep1 : OF.finSum (fun k : Fin n => OF.abs (x.a₀ * y.coeff k + y.a₀ * x.coeff k +
        OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))) ≤
        OF.finSum (fun k : Fin n => OF.abs x.a₀ * OF.abs (y.coeff k) + OF.abs y.a₀ * OF.abs (x.coeff k) +
          OF.finSum (fun j : Fin n => OF.abs (x.coeff j) * OF.abs (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))) := by
      apply OF.finSum_le; intro k
      have ha1 := OF.abs_add (x.a₀ * y.coeff k + y.a₀ * x.coeff k)
        (OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))
      have ha2 := OF.abs_add (x.a₀ * y.coeff k) (y.a₀ * x.coeff k)
      rw [OF.abs_mul, OF.abs_mul] at ha2
      have ha3 : OF.abs (OF.finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)) ≤
          OF.finSum (fun j : Fin n => OF.abs (x.coeff j) * OF.abs (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)) := by
        have h3 := OF.abs_finSum (fun j : Fin n => x.coeff j * y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)
        exact OF.le_trans h3 (OF.finSum_le (fun j => by rw [OF.abs_mul]; exact OF.le_refl _))
      exact OF.le_trans ha1 (OF.add_le_add ha2 ha3)
    have hsplit : OF.finSum (fun k : Fin n => OF.abs x.a₀ * OF.abs (y.coeff k) + OF.abs y.a₀ * OF.abs (x.coeff k) +
        OF.finSum (fun j : Fin n => OF.abs (x.coeff j) * OF.abs (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))) =
        OF.abs x.a₀ * OF.finSum (fun k => OF.abs (y.coeff k)) +
        OF.abs y.a₀ * OF.finSum (fun k => OF.abs (x.coeff k)) +
        OF.finSum (fun j => OF.abs (x.coeff j)) * OF.finSum (fun k => OF.abs (y.coeff k)) := by
      rw [OF.finSum_add, OF.finSum_add, OF.finSum_mul_left, OF.finSum_mul_left]
      congr 1
      by_cases hn : n = 0
      · subst hn; simp [OF.finSum, OF.mul_zero]
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn
        rw [OF.finSum_swap]
        have hinner : ∀ j : Fin n,
            OF.finSum (fun k : Fin n => OF.abs (x.coeff j) * OF.abs (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hpos⟩)) =
            OF.abs (x.coeff j) * OF.finSum (fun k : Fin n => OF.abs (y.coeff k)) := by
          intro j
          rw [OF.finSum_mul_left]
          congr 1
          exact finSum_reindex
            (fun k : Fin n => ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hpos⟩)
            (fun k : Fin n => ⟨(k.val + j.val) % n, Nat.mod_lt _ hpos⟩)
            (fun k => by
              ext; dsimp only
              have hk := k.isLt; have hj := j.isLt
              by_cases hlt : k.val + j.val < n
              · rw [Nat.mod_eq_of_lt hlt]
                have h1 : k.val + j.val + n - j.val = k.val + n := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
              · have h1 : (k.val + j.val) % n = k.val + j.val - n := by
                  have hlt2 : k.val + j.val - n < n := by omega
                  have hsp : k.val + j.val = (k.val + j.val - n) + n := by omega
                  rw [hsp, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]; omega
                rw [h1]
                have h2 : k.val + j.val - n + n - j.val = k.val := by omega
                rw [h2, Nat.mod_eq_of_lt hk])
            (fun k => by
              ext; dsimp only
              have hk := k.isLt; have hj := j.isLt
              by_cases hle : j.val ≤ k.val
              · have h1 : (k.val + n - j.val) % n = k.val - j.val := by
                  have hlt2 : k.val - j.val < n := by omega
                  have hsp : k.val + n - j.val = (k.val - j.val) + n := by omega
                  rw [hsp, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
                rw [h1]
                have h2 : k.val - j.val + j.val = k.val := by omega
                rw [h2, Nat.mod_eq_of_lt hk]
              · have hlt2 : k.val + n - j.val < n := by omega
                rw [Nat.mod_eq_of_lt hlt2]
                have h2 : k.val + n - j.val + j.val = k.val + n := by omega
                rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk])
            (fun k => OF.abs (y.coeff k))
        have hcongr : OF.finSum (fun j : Fin n =>
            OF.finSum (fun k : Fin n => OF.abs (x.coeff j) * OF.abs (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩))) =
            OF.finSum (fun j : Fin n => OF.abs (x.coeff j) * OF.finSum (fun k : Fin n => OF.abs (y.coeff k))) :=
          OF.finSum_congr (fun j => hinner j)
        rw [hcongr, OF.finSum_mul_right]
    rw [hsplit] at hstep1; exact hstep1
  rw [OF.abs_mul, OF.right_distrib, OF.left_distrib, OF.left_distrib]
  have hrhs : OF.abs x.a₀ * OF.abs y.a₀ + OF.abs x.a₀ * OF.finSum (fun k => OF.abs (y.coeff k)) +
      (OF.finSum (fun k => OF.abs (x.coeff k)) * OF.abs y.a₀ +
       OF.finSum (fun k => OF.abs (x.coeff k)) * OF.finSum (fun k => OF.abs (y.coeff k))) =
      OF.abs x.a₀ * OF.abs y.a₀ +
      (OF.abs x.a₀ * OF.finSum (fun k => OF.abs (y.coeff k)) +
       OF.abs y.a₀ * OF.finSum (fun k => OF.abs (x.coeff k)) +
       OF.finSum (fun j => OF.abs (x.coeff j)) * OF.finSum (fun k => OF.abs (y.coeff k))) := by
    rw [OF.mul_comm (OF.finSum (fun k => OF.abs (x.coeff k))) (OF.abs y.a₀),
        OF.add_assoc (OF.abs x.a₀ * OF.abs y.a₀), OF.add_assoc]
  rw [hrhs]
  exact OF.add_le_add (OF.le_refl _) h1

end NatSums

-- Tagged Partitions and Genuine Riemann Integration on F_n(I)
section RiemannIntegral

variable [OrderedField F] {n : Nat} {ω : Cpx F}

structure TaggedPartition (F : Type) [OrderedField F] (a b : F) where
  m : Nat
  pts : Nat → F
  tags : Nat → F
  pt0 : pts 0 = a
  ptm : pts m = b
  mono : ∀ k, k < m → pts k ≤ pts (k + 1)
  tag_lo : ∀ k, k < m → pts k ≤ tags k
  tag_hi : ∀ k, k < m → tags k ≤ pts (k + 1)

def TaggedPartition.mesh {a b : F} (P : TaggedPartition F a b) : F :=
  natMaxF (fun k => P.pts (k + 1) - P.pts k) P.m

def TaggedPartition.riemannSumA {a b : F} (g : F → CyclicRing F n) (P : TaggedPartition F a b) : CyclicRing F n :=
  natSumA (fun k => CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k))) P.m

def TaggedPartition.riemannSumW {a b : F} (g : F → Wedderburn F n) (P : TaggedPartition F a b) : Wedderburn F n :=
  natSumW (fun k => Wedderburn.smul (P.pts (k + 1) - P.pts k) (g (P.tags k))) P.m

theorem TaggedPartition.pts_ge_a {a b : F} (P : TaggedPartition F a b) (k : Nat) (hk : k ≤ P.m) :
    a ≤ P.pts k := by
  induction k with
  | zero => rw [P.pt0]; exact OF.le_refl a
  | succ r ihr => exact OF.le_trans (ihr (Nat.le_of_succ_le hk)) (P.mono r hk)

theorem TaggedPartition.pts_le_b {a b : F} (P : TaggedPartition F a b) (k : Nat) (hk : k ≤ P.m) :
    P.pts k ≤ b := by
  have haux : ∀ d, d ≤ P.m → P.pts (P.m - d) ≤ b := by
    intro d hd
    induction d with
    | zero => rw [Nat.sub_zero, P.ptm]; exact OF.le_refl b
    | succ r ihr =>
      have h1 : P.m - (r + 1) < P.m := by omega
      have h2 : P.m - (r + 1) + 1 = P.m - r := by omega
      have h3 := P.mono (P.m - (r + 1)) h1
      rw [h2] at h3
      exact OF.le_trans h3 (ihr (Nat.le_of_succ_le hd))
  have h := haux (P.m - k) (Nat.sub_le P.m k)
  rw [Nat.sub_sub_self hk] at h
  exact h

theorem TaggedPartition.tags_in {a b : F} (P : TaggedPartition F a b) (k : Nat) (hk : k < P.m) :
    a ≤ P.tags k ∧ P.tags k ≤ b :=
  ⟨OF.le_trans (P.pts_ge_a k (Nat.le_of_lt hk)) (P.tag_lo k hk),
   OF.le_trans (P.tag_hi k hk) (P.pts_le_b (k + 1) hk)⟩

theorem TaggedPartition.wedderburn_riemannSumA {a b : F} (g : F → CyclicRing F n) (P : TaggedPartition F a b) :
    wedderburn ω (P.riemannSumA g) = P.riemannSumW (fun t => wedderburn ω (g t)) := by
  unfold TaggedPartition.riemannSumA TaggedPartition.riemannSumW
  rw [wedderburn_natSumA]
  exact natSumW_congr (fun k _ => wedderburn_smul ω _ _)

def uniformPartition (a b : F) (hab : a ≤ b) (N : Nat) (hN : 0 < N) : TaggedPartition F a b :=
  let step := (b - a) / OF.ofNat N
  have hstep : 0 ≤ step := OF.div_nonneg (OF.sub_nonneg.mpr hab) (OF.ofNat_pos hN)
  { m := N
    pts := fun k => a + OF.ofNat k * step
    tags := fun k => a + OF.ofNat k * step
    pt0 := by change a + 0 * step = a; rw [OF.zero_mul, OF.add_zero]
    ptm := by
      change a + OF.ofNat N * ((b - a) / OF.ofNat N) = b
      rw [OF.mul_comm (OF.ofNat N), OF.div_mul_cancel (b - a) (OF.ofNat N) (OF.ofNat_ne_zero hN),
          OF.add_comm, OF.sub_add_cancel]
    mono := fun k _ => by
      change a + OF.ofNat k * step ≤ a + (OF.ofNat k + 1) * step
      rw [OF.right_distrib, OF.one_mul, ← OF.add_assoc]
      have h := OF.add_le_add_left hstep (a + OF.ofNat k * step)
      rw [OF.add_zero] at h; exact h
    tag_lo := fun _ _ => OF.le_refl _
    tag_hi := fun k _ => by
      change a + OF.ofNat k * step ≤ a + (OF.ofNat k + 1) * step
      rw [OF.right_distrib, OF.one_mul, ← OF.add_assoc]
      have h := OF.add_le_add_left hstep (a + OF.ofNat k * step)
      rw [OF.add_zero] at h; exact h }

theorem uniformPartition_mesh_le (a b : F) (hab : a ≤ b) (N : Nat) (hN : 0 < N) :
    (uniformPartition a b hab N hN).mesh ≤ (b - a) / OF.ofNat N := by
  unfold TaggedPartition.mesh uniformPartition
  dsimp only
  apply natMaxF_le (OF.div_nonneg (OF.sub_nonneg.mpr hab) (OF.ofNat_pos hN))
  intro k _
  have heq : (a + OF.ofNat (k + 1) * ((b - a) / OF.ofNat N)) - (a + OF.ofNat k * ((b - a) / OF.ofNat N)) =
      (b - a) / OF.ofNat N := by
    change (a + (OF.ofNat k + 1) * ((b - a) / OF.ofNat N)) - (a + OF.ofNat k * ((b - a) / OF.ofNat N)) = _
    rw [OF.right_distrib, OF.one_mul, ← OF.add_assoc, OF.add_comm (a + OF.ofNat k * ((b - a) / OF.ofNat N)),
        OF.add_sub_cancel]
  rw [heq]; exact OF.le_refl _

-- Concatenation of tagged partitions of [a, c] and [c, b]
def concatPartition {a c b : F} (P₁ : TaggedPartition F a c) (P₂ : TaggedPartition F c b) :
    TaggedPartition F a b where
  m := P₁.m + P₂.m
  pts := fun k => if k ≤ P₁.m then P₁.pts k else P₂.pts (k - P₁.m)
  tags := fun k => if k < P₁.m then P₁.tags k else P₂.tags (k - P₁.m)
  pt0 := by simp [P₁.pt0]
  ptm := by
    by_cases hm2 : P₂.m = 0
    · simp only [hm2, Nat.add_zero, Nat.le_refl, ↓reduceIte, P₁.ptm]
      have hc : c = b := by rw [← P₂.pt0, ← hm2, P₂.ptm]
      exact hc
    · have hgt : ¬(P₁.m + P₂.m ≤ P₁.m) := by omega
      simp only [hgt, ↓reduceIte, Nat.add_sub_cancel_left, P₂.ptm]
  mono := fun k hk => by
    by_cases h1 : k + 1 ≤ P₁.m
    · have h0 : k ≤ P₁.m := Nat.le_of_succ_le h1
      simp only [h0, h1, ↓reduceIte]
      exact P₁.mono k h1
    · by_cases h0 : k ≤ P₁.m
      · have hkeq : k = P₁.m := by omega
        have hk1 : P₁.m + 1 - P₁.m = 1 := by omega
        have hnot1 : ¬(P₁.m + 1 ≤ P₁.m) := by omega
        simp only [hkeq, Nat.le_refl, hnot1, ↓reduceIte, hk1, P₁.ptm]
        have h2 := P₂.mono 0 (by omega)
        rw [P₂.pt0] at h2; exact h2
      · simp only [h0, h1, ↓reduceIte]
        have hsub : k + 1 - P₁.m = (k - P₁.m) + 1 := by omega
        rw [hsub]
        exact P₂.mono (k - P₁.m) (by omega)
  tag_lo := fun k hk => by
    by_cases h1 : k < P₁.m
    · have h0 : k ≤ P₁.m := Nat.le_of_lt h1
      simp only [h0, h1, ↓reduceIte]
      exact P₁.tag_lo k h1
    · by_cases h0 : k ≤ P₁.m
      · have hkeq : k = P₁.m := by omega
        simp only [hkeq, Nat.le_refl, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, P₁.ptm]
        have h2 := P₂.tag_lo 0 (by omega)
        rw [P₂.pt0] at h2; exact h2
      · simp only [h0, h1, ↓reduceIte]
        exact P₂.tag_lo (k - P₁.m) (by omega)
  tag_hi := fun k hk => by
    by_cases h1 : k < P₁.m
    · have h2 : k + 1 ≤ P₁.m := h1
      simp only [h1, h2, ↓reduceIte]
      exact P₁.tag_hi k h1
    · have h2 : ¬(k + 1 ≤ P₁.m) := by omega
      simp only [h1, h2, ↓reduceIte]
      have hsub : k + 1 - P₁.m = (k - P₁.m) + 1 := by omega
      rw [hsub]
      exact P₂.tag_hi (k - P₁.m) (by omega)

theorem concatPartition_mesh_le {a c b : F} (P₁ : TaggedPartition F a c) (P₂ : TaggedPartition F c b)
    {δ : F} (hδ : 0 ≤ δ) (h1 : P₁.mesh ≤ δ) (h2 : P₂.mesh ≤ δ) :
    (concatPartition P₁ P₂).mesh ≤ δ := by
  unfold TaggedPartition.mesh concatPartition; dsimp only
  apply natMaxF_le hδ
  intro k hk
  by_cases hlt : k < P₁.m
  · have h0 : k ≤ P₁.m := Nat.le_of_lt hlt
    have h1' : k + 1 ≤ P₁.m := hlt
    simp only [h0, h1', ↓reduceIte]
    exact OF.le_trans (le_natMaxF (f := fun k => P₁.pts (k + 1) - P₁.pts k) hlt) h1
  · have h1' : ¬(k + 1 ≤ P₁.m) := by omega
    by_cases h0 : k ≤ P₁.m
    · have hkeq : k = P₁.m := by omega
      have hk1 : P₁.m + 1 - P₁.m = 1 := by omega
      have hnot1 : ¬(P₁.m + 1 ≤ P₁.m) := by omega
      simp only [hkeq, Nat.le_refl, hnot1, ↓reduceIte, hk1, P₁.ptm]
      have h3 := le_natMaxF (f := fun k => P₂.pts (k + 1) - P₂.pts k) (k := 0) (m := P₂.m) (by omega)
      rw [P₂.pt0] at h3
      exact OF.le_trans h3 h2
    · simp only [h0, h1', ↓reduceIte]
      have hsub : k + 1 - P₁.m = (k - P₁.m) + 1 := by omega
      rw [hsub]
      exact OF.le_trans (le_natMaxF (f := fun k => P₂.pts (k + 1) - P₂.pts k) (k := k - P₁.m) (m := P₂.m) (by omega)) h2

theorem concatPartition_riemannSumA {a c b : F} (g : F → CyclicRing F n)
    (P₁ : TaggedPartition F a c) (P₂ : TaggedPartition F c b) :
    (concatPartition P₁ P₂).riemannSumA g = P₁.riemannSumA g + P₂.riemannSumA g := by
  unfold TaggedPartition.riemannSumA concatPartition; dsimp only
  rw [natSumA_append]
  congr 1
  · apply natSumA_congr; intro k hk
    have h0 : k ≤ P₁.m := Nat.le_of_lt hk
    have h1 : k + 1 ≤ P₁.m := hk
    simp only [h0, h1, hk, ↓reduceIte]
  · apply natSumA_congr; intro k hk
    have hnot_lt : ¬(P₁.m + k < P₁.m) := by omega
    have hnot_le1 : ¬(P₁.m + k + 1 ≤ P₁.m) := by omega
    have hsub1 : P₁.m + k + 1 - P₁.m = k + 1 := by omega
    simp only [hnot_lt, hnot_le1, ↓reduceIte, Nat.add_sub_cancel_left, hsub1]
    by_cases hk0 : k = 0
    · simp only [hk0, Nat.add_zero, Nat.le_refl, ↓reduceIte, P₁.ptm, P₂.pt0]
    · have hnot_le0 : ¬(P₁.m + k ≤ P₁.m) := by omega
      simp only [hnot_le0, ↓reduceIte]

-- Riemann Integrability Definitions
def HasRiemannIntegral (g : F → CyclicRing F n) (a b : F) (L : CyclicRing F n) : Prop :=
  a ≤ b ∧ ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ P : TaggedPartition F a b, P.mesh < δ →
      CyclicRing.coeffNorm (P.riemannSumA g - L) < ε

def HasRiemannIntegralW (g : F → Wedderburn F n) (a b : F) (L : Wedderburn F n) : Prop :=
  a ≤ b ∧ ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ P : TaggedPartition F a b, P.mesh < δ →
      Wedderburn.wedNorm (P.riemannSumW g - L) < ε

-- Exact Wedderburn-Fourier Characterization of Riemann Integrability
theorem hasRiemannIntegral_iff_wedderburn (hω : Cpx.PrimRoot F n ω)
    {g : F → CyclicRing F n} {a b : F} {L : CyclicRing F n} :
    HasRiemannIntegral g a b L ↔
      HasRiemannIntegralW (fun t => wedderburn ω (g t)) a b (wedderburn ω L) := by
  constructor
  · intro ⟨hab, h⟩
    refine ⟨hab, fun ε hε => ?_⟩
    rcases h (ε / (1 + 1)) (OF.half_pos hε) with ⟨δ, hδ, hm⟩
    refine ⟨δ, hδ, fun P hP => ?_⟩
    rw [← P.wedderburn_riemannSumA, ← wedderburn_sub]
    have h1 := wedNorm_le_two_coeffNorm hω (P.riemannSumA g - L)
    have h2 := OF.mul_lt_mul_of_pos_left (hm P hP) OF.two_pos
    rw [OF.mul_comm (1 + 1) (ε / (1 + 1)), OF.div_mul_cancel ε (1 + 1) (OF.ne_of_gt OF.two_pos)] at h2
    exact OF.lt_of_le_of_lt h1 h2
  · intro ⟨hab, h⟩
    refine ⟨hab, fun ε hε => ?_⟩
    let C : F := 1 + (1 + 1 + 1 + 1) * OF.ofNat n
    have hC_pos : 0 < C := by
      have h4 : (0 : F) < 1 + 1 + 1 + 1 := OF.add_pos (OF.add_pos OF.two_pos OF.zero_lt_one) OF.zero_lt_one
      have hm : (0 : F) ≤ (1 + 1 + 1 + 1) * OF.ofNat n := OF.mul_nonneg (OF.le_of_lt h4) (OF.ofNat_nonneg n)
      exact OF.lt_of_lt_of_le OF.zero_lt_one (by have := OF.add_le_add_left hm 1; rw [OF.add_zero] at this; exact this)
    rcases h (ε / C) (OF.div_pos hε hC_pos) with ⟨δ, hδ, hm⟩
    refine ⟨δ, hδ, fun P hP => ?_⟩
    have hP' := hm P hP
    rw [← P.wedderburn_riemannSumA, ← wedderburn_sub] at hP'
    have h1 := coeffNorm_le_const_wedNorm hω (P.riemannSumA g - L)
    have h2 := OF.mul_lt_mul_of_pos_left hP' hC_pos
    rw [OF.mul_comm C (ε / C), OF.div_mul_cancel ε C (OF.ne_of_gt hC_pos)] at h2
    exact OF.lt_of_le_of_lt h1 h2

-- Congruence, Linearity, Bilinearity, Constants, and Star Commutation
theorem hasRiemannIntegral_congr {g₁ g₂ : F → CyclicRing F n} {a b : F} {L : CyclicRing F n}
    (heq : ∀ t, a ≤ t → t ≤ b → g₁ t = g₂ t) :
    HasRiemannIntegral g₁ a b L ↔ HasRiemannIntegral g₂ a b L := by
  have hsum : ∀ P : TaggedPartition F a b, P.riemannSumA g₁ = P.riemannSumA g₂ := by
    intro P; unfold TaggedPartition.riemannSumA
    exact natSumA_congr (fun k hk => by rw [heq (P.tags k) (P.tags_in k hk).1 (P.tags_in k hk).2])
  constructor <;> intro ⟨hab, h⟩ <;> refine ⟨hab, fun ε hε => ?_⟩
  · rcases h ε hε with ⟨δ, hδ, hm⟩; exact ⟨δ, hδ, fun P hP => by rw [← hsum P]; exact hm P hP⟩
  · rcases h ε hε with ⟨δ, hδ, hm⟩; exact ⟨δ, hδ, fun P hP => by rw [hsum P]; exact hm P hP⟩

theorem hasRiemannIntegral_zero {a b : F} (hab : a ≤ b) :
    HasRiemannIntegral (fun _ => (0 : CyclicRing F n)) a b 0 := by
  refine ⟨hab, fun ε hε => ⟨1, OF.zero_lt_one, fun P _ => ?_⟩⟩
  have h0 : P.riemannSumA (fun _ => (0 : CyclicRing F n)) = 0 := by
    unfold TaggedPartition.riemannSumA
    rw [natSumA_congr (fun k _ => CyclicRing.smul_zero _), natSumA_zero]
  rw [h0, CyclicRing.sub_self, CyclicRing.coeffNorm_zero]; exact hε

theorem hasRiemannIntegral_const {a b : F} (hab : a ≤ b) (c : CyclicRing F n) :
    HasRiemannIntegral (fun _ => c) a b (CyclicRing.smul (b - a) c) := by
  refine ⟨hab, fun ε hε => ⟨1, OF.zero_lt_one, fun P _ => ?_⟩⟩
  have hsum : P.riemannSumA (fun _ => c) = CyclicRing.smul (b - a) c := by
    unfold TaggedPartition.riemannSumA
    rw [natSumA_smul_const, natSumF_telesc, P.ptm, P.pt0]
  rw [hsum, CyclicRing.sub_self, CyclicRing.coeffNorm_zero]; exact hε

theorem hasRiemannIntegral_add {g₁ g₂ : F → CyclicRing F n} {a b : F} {L₁ L₂ : CyclicRing F n}
    (h1 : HasRiemannIntegral g₁ a b L₁) (h2 : HasRiemannIntegral g₂ a b L₂) :
    HasRiemannIntegral (fun t => g₁ t + g₂ t) a b (L₁ + L₂) := by
  refine ⟨h1.1, fun ε hε => ?_⟩
  rcases h1.2 (ε / (1 + 1)) (OF.half_pos hε) with ⟨δ₁, hδ₁, hm1⟩
  rcases h2.2 (ε / (1 + 1)) (OF.half_pos hε) with ⟨δ₂, hδ₂, hm2⟩
  refine ⟨OF.fmin δ₁ δ₂, OF.lt_fmin hδ₁ hδ₂, fun P hP => ?_⟩
  have hsum : P.riemannSumA (fun t => g₁ t + g₂ t) = P.riemannSumA g₁ + P.riemannSumA g₂ := by
    unfold TaggedPartition.riemannSumA
    rw [natSumA_congr (fun k _ => CyclicRing.smul_add _ _ _), natSumA_add]
  have heq : (P.riemannSumA g₁ + P.riemannSumA g₂) - (L₁ + L₂) =
      (P.riemannSumA g₁ - L₁) + (P.riemannSumA g₂ - L₂) := by
    apply CyclicRing.ext
    · change ((P.riemannSumA g₁).a₀ + (P.riemannSumA g₂).a₀) - (L₁.a₀ + L₂.a₀) =
             ((P.riemannSumA g₁).a₀ - L₁.a₀) + ((P.riemannSumA g₂).a₀ - L₂.a₀)
      simp only [OF.sub_eq_add_neg, OF.neg_add]
      rw [OF.add_assoc (P.riemannSumA g₁).a₀, ← OF.add_assoc (P.riemannSumA g₂).a₀ (-L₁.a₀),
          OF.add_comm (P.riemannSumA g₂).a₀ (-L₁.a₀), OF.add_assoc (-L₁.a₀), ← OF.add_assoc]
    · intro k
      change ((P.riemannSumA g₁).coeff k + (P.riemannSumA g₂).coeff k) - (L₁.coeff k + L₂.coeff k) =
             ((P.riemannSumA g₁).coeff k - L₁.coeff k) + ((P.riemannSumA g₂).coeff k - L₂.coeff k)
      simp only [OF.sub_eq_add_neg, OF.neg_add]
      rw [OF.add_assoc ((P.riemannSumA g₁).coeff k), ← OF.add_assoc ((P.riemannSumA g₂).coeff k) (-L₁.coeff k),
          OF.add_comm ((P.riemannSumA g₂).coeff k) (-L₁.coeff k), OF.add_assoc (-L₁.coeff k), ← OF.add_assoc]
  rw [hsum, heq]
  have htri := CyclicRing.coeffNorm_add (P.riemannSumA g₁ - L₁) (P.riemannSumA g₂ - L₂)
  have hlt := add_lt_add_of (hm1 P (OF.lt_of_lt_of_le hP (OF.fmin_le_left _ _)))
                            (hm2 P (OF.lt_of_lt_of_le hP (OF.fmin_le_right _ _)))
  rw [OF.half_add_half] at hlt
  exact OF.lt_of_le_of_lt htri hlt

theorem hasRiemannIntegral_neg {g : F → CyclicRing F n} {a b : F} {L : CyclicRing F n}
    (h : HasRiemannIntegral g a b L) :
    HasRiemannIntegral (fun t => -(g t)) a b (-L) := by
  refine ⟨h.1, fun ε hε => ?_⟩
  rcases h.2 ε hε with ⟨δ, hδ, hm⟩
  refine ⟨δ, hδ, fun P hP => ?_⟩
  have hsum : P.riemannSumA (fun t => -(g t)) = -(P.riemannSumA g) := by
    unfold TaggedPartition.riemannSumA
    rw [natSumA_congr (g := fun k => -(CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k)))) (fun k _ => by
      apply CyclicRing.ext
      · change (P.pts (k + 1) - P.pts k) * -(g (P.tags k)).a₀ = -((P.pts (k + 1) - P.pts k) * (g (P.tags k)).a₀)
        exact OF.mul_neg _ _
      · intro j
        change (P.pts (k + 1) - P.pts k) * -(g (P.tags k)).coeff j = -((P.pts (k + 1) - P.pts k) * (g (P.tags k)).coeff j)
        exact OF.mul_neg _ _), natSumA_neg]
  have heq : -(P.riemannSumA g) - (-L) = -(P.riemannSumA g - L) := by
    apply CyclicRing.ext
    · change -(P.riemannSumA g).a₀ - (-L.a₀) = -((P.riemannSumA g).a₀ - L.a₀)
      simp only [OF.sub_eq_add_neg, OF.neg_add]
    · intro j
      change -(P.riemannSumA g).coeff j - (-L.coeff j) = -((P.riemannSumA g).coeff j - L.coeff j)
      simp only [OF.sub_eq_add_neg, OF.neg_add]
  rw [hsum, heq, CyclicRing.coeffNorm_neg]
  exact hm P hP

theorem hasRiemannIntegral_sub {g₁ g₂ : F → CyclicRing F n} {a b : F} {L₁ L₂ : CyclicRing F n}
    (h1 : HasRiemannIntegral g₁ a b L₁) (h2 : HasRiemannIntegral g₂ a b L₂) :
    HasRiemannIntegral (fun t => g₁ t - g₂ t) a b (L₁ - L₂) := by
  have hsub : L₁ - L₂ = L₁ + -L₂ := rfl
  have hfun : ∀ t, a ≤ t → t ≤ b → g₁ t + -(g₂ t) = g₁ t - g₂ t := fun _ _ _ => rfl
  rw [hsub]
  exact (hasRiemannIntegral_congr hfun).mp (hasRiemannIntegral_add h1 (hasRiemannIntegral_neg h2))

theorem hasRiemannIntegral_mul_left (hω : Cpx.PrimRoot F n ω) (c : CyclicRing F n)
    {g : F → CyclicRing F n} {a b : F} {L : CyclicRing F n}
    (h : HasRiemannIntegral g a b L) :
    HasRiemannIntegral (fun t => c * g t) a b (c * L) := by
  refine ⟨h.1, fun ε hε => ?_⟩
  by_cases hc : CyclicRing.coeffNorm c = 0
  · have hc0 : c = 0 := CyclicRing.coeffNorm_eq_zero.mp hc
    subst hc0
    refine ⟨1, OF.zero_lt_one, fun P _ => ?_⟩
    have h0 : P.riemannSumA (fun t => (0 : CyclicRing F n) * g t) = 0 := by
      unfold TaggedPartition.riemannSumA
      rw [natSumA_congr (g := fun _ => (0 : CyclicRing F n)) (fun k _ => by
        dsimp only; rw [cyclicRing_zero_mul hω, CyclicRing.smul_zero]), natSumA_zero]
    rw [h0, cyclicRing_zero_mul hω, CyclicRing.sub_self, CyclicRing.coeffNorm_zero]; exact hε
  · have hc_pos : 0 < CyclicRing.coeffNorm c :=
      (OF.lt_iff 0 _).mpr ⟨CyclicRing.coeffNorm_nonneg c, fun heq => hc heq.symm⟩
    rcases h.2 (ε / CyclicRing.coeffNorm c) (OF.div_pos hε hc_pos) with ⟨δ, hδ, hm⟩
    refine ⟨δ, hδ, fun P hP => ?_⟩
    have hsum : P.riemannSumA (fun t => c * g t) = c * P.riemannSumA g := by
      unfold TaggedPartition.riemannSumA
      rw [natSumA_congr (g := fun k => c * CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k))) (fun k _ => by
        dsimp only
        rw [cyclicRing_mul_comm hω c (g (P.tags k)), cyclicRing_smul_mul hω,
            cyclicRing_mul_comm hω (CyclicRing.smul _ (g (P.tags k))) c]),
        natSumA_mul_left hω]
    have hsub : c * P.riemannSumA g - c * L = c * (P.riemannSumA g - L) := by
      have h1 : P.riemannSumA g - L = P.riemannSumA g + -L := rfl
      have h2 : c * P.riemannSumA g - c * L = c * P.riemannSumA g + -(c * L) := rfl
      rw [h1, h2, cyclicRing_left_distrib hω, cyclicRing_mul_neg hω]
    rw [hsum, hsub]
    have h1 := coeffNorm_mul_le c (P.riemannSumA g - L)
    have h2 := OF.mul_lt_mul_of_pos_left (hm P hP) hc_pos
    rw [OF.mul_comm (CyclicRing.coeffNorm c) (ε / CyclicRing.coeffNorm c),
        OF.div_mul_cancel ε (CyclicRing.coeffNorm c) hc] at h2
    exact OF.lt_of_le_of_lt h1 h2

theorem hasRiemannIntegral_mul_right (hω : Cpx.PrimRoot F n ω) (c : CyclicRing F n)
    {g : F → CyclicRing F n} {a b : F} {L : CyclicRing F n}
    (h : HasRiemannIntegral g a b L) :
    HasRiemannIntegral (fun t => g t * c) a b (L * c) := by
  have h1 := hasRiemannIntegral_mul_left hω c h
  have hcomm : c * L = L * c := cyclicRing_mul_comm hω c L
  rw [hcomm] at h1
  exact (hasRiemannIntegral_congr (fun t _ _ => cyclicRing_mul_comm hω c (g t))).mp h1

theorem hasRiemannIntegral_star {g : F → CyclicRing F n} {a b : F} {L : CyclicRing F n}
    (h : HasRiemannIntegral g a b L) :
    HasRiemannIntegral (fun t => (g t).star) a b L.star := by
  refine ⟨h.1, fun ε hε => ?_⟩
  rcases h.2 ε hε with ⟨δ, hδ, hm⟩
  refine ⟨δ, hδ, fun P hP => ?_⟩
  have hsum : P.riemannSumA (fun t => (g t).star) = (P.riemannSumA g).star := by
    unfold TaggedPartition.riemannSumA
    rw [natSumA_congr (g := fun k => (CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k))).star) (fun k _ => by
      apply CyclicRing.ext
      · rfl
      · intro _; rfl), natSumA_star]
  have hsub : (P.riemannSumA g).star - L.star = (P.riemannSumA g - L).star := by
    apply CyclicRing.ext
    · rfl
    · intro _; rfl
  rw [hsum, hsub, coeffNorm_star]
  exact hm P hP

-- Helper: Lipschitz functions are uniformly continuous
theorem unif_cont_of_lipschitz {g : F → CyclicRing F n} {a b L : F}
    (hL : 0 ≤ L) (hlip : ∀ s t, a ≤ s → s ≤ b → a ≤ t → t ≤ b →
      CyclicRing.coeffNorm (g s - g t) ≤ L * OF.abs (s - t)) :
    ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
      ∀ s t, a ≤ s → s ≤ b → a ≤ t → t ≤ b → OF.abs (s - t) < δ →
        CyclicRing.coeffNorm (g s - g t) ≤ ε := by
  intro ε hε
  have hL1 : 0 < L + 1 := OF.lt_of_lt_of_le OF.zero_lt_one (by
    have := OF.add_le_add_right hL 1; rw [OF.zero_add] at this; exact this)
  refine ⟨ε / (L + 1), OF.div_pos hε hL1, fun s t hsa hsb hta htb hlt => ?_⟩
  have h1 := hlip s t hsa hsb hta htb
  have h2 : L * OF.abs (s - t) ≤ (L + 1) * OF.abs (s - t) :=
    OF.mul_le_mul_of_nonneg_right (by have := OF.add_le_add_left OF.zero_le_one L; rw [OF.add_zero] at this; exact this) (OF.abs_nonneg _)
  have h3 : (L + 1) * OF.abs (s - t) < ε := by
    have h4 := OF.mul_lt_mul_of_pos_left hlt hL1
    rw [OF.mul_comm (L + 1) (ε / (L + 1)), OF.div_mul_cancel ε (L + 1) (OF.ne_of_gt hL1)] at h4; exact h4
  exact OF.le_of_lt (OF.lt_of_le_of_lt (OF.le_trans h1 h2) h3)

end RiemannIntegral

section RiemannComplete

variable [CompleteOrderedField F] {n : Nat} {ω : Cpx F}

-- Existence of fine uniform partition over any CompleteOrderedField
theorem exists_fine_partition {a b δ : F} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ P : TaggedPartition F a b, P.mesh < δ := by
  obtain ⟨N0, hN0⟩ := archimedean_of_complete ((b - a) / δ)
  let N := N0 + 1
  have hN : 0 < N := Nat.succ_pos N0
  have hN_gt : (b - a) / δ < OF.ofNat N := by
    have hlt1 : (OF.ofNat N0 : F) < OF.ofNat N := by
      change (OF.ofNat N0 : F) < OF.ofNat N0 + 1
      have h := OF.add_lt_add_left OF.zero_lt_one (OF.ofNat N0 : F); rw [OF.add_zero] at h; exact h
    exact OF.lt_trans hN0 hlt1
  have hstep_lt : (b - a) / OF.ofNat N < δ := by
    rw [div_lt_iff_of (OF.ofNat_pos hN)]
    have h1 := OF.mul_lt_mul_of_pos_right hN_gt hδ
    rw [OF.div_mul_cancel (b - a) δ (OF.ne_of_gt hδ), OF.mul_comm] at h1
    exact h1
  exact ⟨uniformPartition a b hab N hN, OF.lt_of_le_of_lt (uniformPartition_mesh_le a b hab N hN) hstep_lt⟩

-- Uniqueness of the n-Cyclic Riemann Integral
theorem hasRiemannIntegral_unique
    {g : F → CyclicRing F n} {a b : F} {L₁ L₂ : CyclicRing F n}
    (h1 : HasRiemannIntegral g a b L₁) (h2 : HasRiemannIntegral g a b L₂) : L₁ = L₂ := by
  suffices h0 : CyclicRing.coeffNorm (L₁ - L₂) = 0 by
    have heq : L₁ - L₂ = 0 := CyclicRing.coeffNorm_eq_zero.mp h0
    apply CyclicRing.ext
    · have ha := congrArg CyclicRing.a₀ heq
      change L₁.a₀ - L₂.a₀ = 0 at ha
      have h3 := congrArg (· + L₂.a₀) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3
    · intro k
      have ha := congrArg (fun x => x.coeff k) heq
      change L₁.coeff k - L₂.coeff k = 0 at ha
      have h3 := congrArg (· + L₂.coeff k) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3
  apply OF.le_antisymm _ (CyclicRing.coeffNorm_nonneg _)
  apply OF.le_of_not_gt; intro hpos
  let ε := CyclicRing.coeffNorm (L₁ - L₂) / (1 + 1)
  have hε : 0 < ε := OF.half_pos hpos
  rcases h1.2 ε hε with ⟨δ₁, hδ₁, hm1⟩
  rcases h2.2 ε hε with ⟨δ₂, hδ₂, hm2⟩
  obtain ⟨P, hP⟩ := exists_fine_partition h1.1 (OF.lt_fmin hδ₁ hδ₂)
  have hp1 := hm1 P (OF.lt_of_lt_of_le hP (OF.fmin_le_left _ _))
  have hp2 := hm2 P (OF.lt_of_lt_of_le hP (OF.fmin_le_right _ _))
  have hdiff : L₁ - L₂ = (P.riemannSumA g - L₂) + -(P.riemannSumA g - L₁) := by
    apply CyclicRing.ext
    · change L₁.a₀ - L₂.a₀ = ((P.riemannSumA g).a₀ - L₂.a₀) + -((P.riemannSumA g).a₀ - L₁.a₀)
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      rw [OF.add_comm ((P.riemannSumA g).a₀) (-L₂.a₀), OF.add_assoc (-L₂.a₀),
          ← OF.add_assoc ((P.riemannSumA g).a₀) (-(P.riemannSumA g).a₀),
          OF.add_neg_cancel, OF.zero_add, OF.add_comm]
    · intro k
      change L₁.coeff k - L₂.coeff k = ((P.riemannSumA g).coeff k - L₂.coeff k) + -((P.riemannSumA g).coeff k - L₁.coeff k)
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      rw [OF.add_comm ((P.riemannSumA g).coeff k) (-L₂.coeff k), OF.add_assoc (-L₂.coeff k),
          ← OF.add_assoc ((P.riemannSumA g).coeff k) (-(P.riemannSumA g).coeff k),
          OF.add_neg_cancel, OF.zero_add, OF.add_comm]
  have hle : CyclicRing.coeffNorm (L₁ - L₂) < CyclicRing.coeffNorm (L₁ - L₂) := by
    have htri := CyclicRing.coeffNorm_add (P.riemannSumA g - L₂) (-(P.riemannSumA g - L₁))
    rw [← hdiff, CyclicRing.coeffNorm_neg] at htri
    have hsum : CyclicRing.coeffNorm (P.riemannSumA g - L₂) + CyclicRing.coeffNorm (P.riemannSumA g - L₁) < ε + ε :=
      add_lt_add_of hp2 hp1
    rw [OF.half_add_half] at hsum
    exact OF.lt_of_le_of_lt htri hsum
  exact lt_irrefl_of _ hle

-- Exact Norm Bound for Riemann Integrals
theorem hasRiemannIntegral_norm_le
    {g : F → CyclicRing F n} {a b M : F} {L : CyclicRing F n}
    (_hM : 0 ≤ M) (hbd : ∀ t, a ≤ t → t ≤ b → CyclicRing.coeffNorm (g t) ≤ M)
    (hint : HasRiemannIntegral g a b L) :
    CyclicRing.coeffNorm L ≤ M * (b - a) := by
  apply OF.le_of_not_gt; intro hgt
  let ε := (CyclicRing.coeffNorm L - M * (b - a)) / (1 + 1)
  have hε : 0 < ε := OF.half_pos (OF.sub_pos.mpr hgt)
  rcases hint.2 ε hε with ⟨δ, hδ, hm⟩
  obtain ⟨P, hP⟩ := exists_fine_partition hint.1 hδ
  have hp := hm P hP
  have hsum_bd : CyclicRing.coeffNorm (P.riemannSumA g) ≤ M * (b - a) := by
    unfold TaggedPartition.riemannSumA
    have h1 := coeffNorm_natSumA_le (fun k => CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k))) P.m
    have h2 : natSumF (fun k => CyclicRing.coeffNorm (CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k)))) P.m ≤
              natSumF (fun k => M * (P.pts (k + 1) - P.pts k)) P.m := by
      apply natSumF_le; intro k hk
      rw [CyclicRing.coeffNorm_smul]
      have hdiff_nn : 0 ≤ P.pts (k + 1) - P.pts k := OF.sub_nonneg.mpr (P.mono k hk)
      rw [OF.abs_of_nonneg hdiff_nn, OF.mul_comm M]
      exact OF.mul_le_mul_of_nonneg_left (hbd (P.tags k) (P.tags_in k hk).1 (P.tags_in k hk).2) hdiff_nn
    rw [natSumF_mul_left, natSumF_telesc, P.ptm, P.pt0] at h2
    exact OF.le_trans h1 h2
  have hL_eq : L = P.riemannSumA g + -(P.riemannSumA g - L) := by
    apply CyclicRing.ext
    · change L.a₀ = (P.riemannSumA g).a₀ + -((P.riemannSumA g).a₀ - L.a₀)
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      rw [← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
    · intro k
      change L.coeff k = (P.riemannSumA g).coeff k + -((P.riemannSumA g).coeff k - L.coeff k)
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      rw [← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
  have hL_lt : CyclicRing.coeffNorm L < M * (b - a) + ε := by
    rw [hL_eq]
    have htri := CyclicRing.coeffNorm_add (P.riemannSumA g) (-(P.riemannSumA g - L))
    rw [CyclicRing.coeffNorm_neg] at htri
    exact OF.lt_of_le_of_lt htri (OF.lt_of_le_of_lt (OF.add_le_add_right hsum_bd _) (OF.add_lt_add_left hp _))
  have hlt_L : M * (b - a) + ε < CyclicRing.coeffNorm L := by
    have hhalf := OF.half_lt_self (OF.sub_pos.mpr hgt)
    have h3 := OF.add_lt_add_right hhalf (M * (b - a))
    rw [OF.sub_add_cancel, OF.add_comm] at h3
    exact h3
  exact lt_irrefl_of _ (OF.lt_trans hL_lt hlt_L)

-- Interval Additivity of Riemann Integrals: ∫_a^c + ∫_c^b = ∫_a^b
theorem hasRiemannIntegral_split
    {g : F → CyclicRing F n} {a c b : F} {L₁ L₂ L : CyclicRing F n}
    (h1 : HasRiemannIntegral g a c L₁)
    (h2 : HasRiemannIntegral g c b L₂)
    (hab : HasRiemannIntegral g a b L) : L = L₁ + L₂ := by
  suffices h0 : CyclicRing.coeffNorm (L - (L₁ + L₂)) = 0 by
    have heq := CyclicRing.coeffNorm_eq_zero.mp h0
    apply CyclicRing.ext
    · have ha := congrArg CyclicRing.a₀ heq
      change L.a₀ - (L₁.a₀ + L₂.a₀) = 0 at ha
      have h3 := congrArg (· + (L₁.a₀ + L₂.a₀)) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3
    · intro k
      have ha := congrArg (fun x => x.coeff k) heq
      change L.coeff k - (L₁.coeff k + L₂.coeff k) = 0 at ha
      have h3 := congrArg (· + (L₁.coeff k + L₂.coeff k)) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3
  apply OF.le_antisymm _ (CyclicRing.coeffNorm_nonneg _)
  apply OF.le_of_not_gt; intro hpos
  let ε := CyclicRing.coeffNorm (L - (L₁ + L₂)) / (1 + 1 + 1 + 1)
  have h4pos : (0 : F) < 1 + 1 + 1 + 1 := OF.add_pos (OF.add_pos OF.two_pos OF.zero_lt_one) OF.zero_lt_one
  have hε : 0 < ε := OF.div_pos hpos h4pos
  rcases h1.2 ε hε with ⟨δ₁, hδ₁, hm1⟩
  rcases h2.2 ε hε with ⟨δ₂, hδ₂, hm2⟩
  rcases hab.2 ε hε with ⟨δ₃, hδ₃, hm3⟩
  let δ := OF.fmin (OF.fmin δ₁ δ₂) δ₃
  have hδ : 0 < δ := OF.lt_fmin (OF.lt_fmin hδ₁ hδ₂) hδ₃
  obtain ⟨P₁, hP₁⟩ := exists_fine_partition h1.1 (OF.half_pos hδ)
  obtain ⟨P₂, hP₂⟩ := exists_fine_partition h2.1 (OF.half_pos hδ)
  let P := concatPartition P₁ P₂
  have hP_mesh : P.mesh < δ := by
    have hle := concatPartition_mesh_le P₁ P₂ (OF.le_of_lt (OF.half_pos hδ)) (OF.le_of_lt hP₁) (OF.le_of_lt hP₂)
    exact OF.lt_of_le_of_lt hle (OF.half_lt_self hδ)
  have hp1' : CyclicRing.coeffNorm (P₁.riemannSumA g - L₁) < ε :=
    hm1 P₁ (OF.lt_of_lt_of_le (OF.lt_trans hP₁ (OF.half_lt_self hδ))
      (OF.le_trans (OF.fmin_le_left _ _) (OF.fmin_le_left _ _)))
  have hp2' : CyclicRing.coeffNorm (P₂.riemannSumA g - L₂) < ε :=
    hm2 P₂ (OF.lt_of_lt_of_le (OF.lt_trans hP₂ (OF.half_lt_self hδ))
      (OF.le_trans (OF.fmin_le_left _ _) (OF.fmin_le_right _ _)))
  have hp3' : CyclicRing.coeffNorm (P.riemannSumA g - L) < ε :=
    hm3 P (OF.lt_of_lt_of_le hP_mesh (OF.fmin_le_right _ _))
  have hdiff : L - (L₁ + L₂) = -(P.riemannSumA g - L) + ((P₁.riemannSumA g - L₁) + (P₂.riemannSumA g - L₂)) := by
    rw [concatPartition_riemannSumA]
    apply CyclicRing.ext
    · change L.a₀ - (L₁.a₀ + L₂.a₀) =
             -((P₁.riemannSumA g).a₀ + (P₂.riemannSumA g).a₀ - L.a₀) +
             (((P₁.riemannSumA g).a₀ - L₁.a₀) + ((P₂.riemannSumA g).a₀ - L₂.a₀))
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      have hre : (-(P₁.riemannSumA g).a₀ + -(P₂.riemannSumA g).a₀ + L.a₀) +
          (((P₁.riemannSumA g).a₀ + -L₁.a₀) + ((P₂.riemannSumA g).a₀ + -L₂.a₀)) =
          L.a₀ + (-L₁.a₀ + -L₂.a₀) := by
        rw [OF.add_comm (-(P₁.riemannSumA g).a₀ + -(P₂.riemannSumA g).a₀) L.a₀,
            OF.add_assoc L.a₀, OF.add_assoc (-(P₁.riemannSumA g).a₀),
            ← OF.add_assoc (-(P₂.riemannSumA g).a₀), OF.add_comm (-(P₂.riemannSumA g).a₀) ((P₁.riemannSumA g).a₀ + -L₁.a₀),
            OF.add_assoc ((P₁.riemannSumA g).a₀ + -L₁.a₀),
            ← OF.add_assoc (-(P₂.riemannSumA g).a₀) ((P₂.riemannSumA g).a₀),
            OF.neg_add_cancel, OF.zero_add,
            ← OF.add_assoc (-(P₁.riemannSumA g).a₀), ← OF.add_assoc (-(P₁.riemannSumA g).a₀),
            OF.neg_add_cancel, OF.zero_add]
      exact hre.symm
    · intro k
      change L.coeff k - (L₁.coeff k + L₂.coeff k) =
             -((P₁.riemannSumA g).coeff k + (P₂.riemannSumA g).coeff k - L.coeff k) +
             (((P₁.riemannSumA g).coeff k - L₁.coeff k) + ((P₂.riemannSumA g).coeff k - L₂.coeff k))
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      have hre : (-(P₁.riemannSumA g).coeff k + -(P₂.riemannSumA g).coeff k + L.coeff k) +
          (((P₁.riemannSumA g).coeff k + -L₁.coeff k) + ((P₂.riemannSumA g).coeff k + -L₂.coeff k)) =
          L.coeff k + (-L₁.coeff k + -L₂.coeff k) := by
        rw [OF.add_comm (-(P₁.riemannSumA g).coeff k + -(P₂.riemannSumA g).coeff k) (L.coeff k),
            OF.add_assoc (L.coeff k), OF.add_assoc (-(P₁.riemannSumA g).coeff k),
            ← OF.add_assoc (-(P₂.riemannSumA g).coeff k),
            OF.add_comm (-(P₂.riemannSumA g).coeff k) ((P₁.riemannSumA g).coeff k + -L₁.coeff k),
            OF.add_assoc ((P₁.riemannSumA g).coeff k + -L₁.coeff k),
            ← OF.add_assoc (-(P₂.riemannSumA g).coeff k) ((P₂.riemannSumA g).coeff k),
            OF.neg_add_cancel, OF.zero_add,
            ← OF.add_assoc (-(P₁.riemannSumA g).coeff k), ← OF.add_assoc (-(P₁.riemannSumA g).coeff k),
            OF.neg_add_cancel, OF.zero_add]
      exact hre.symm
  have hlt_3e : CyclicRing.coeffNorm (L - (L₁ + L₂)) < ε + (ε + ε) := by
    rw [hdiff]
    have htri1 := CyclicRing.coeffNorm_add (-(P.riemannSumA g - L)) ((P₁.riemannSumA g - L₁) + (P₂.riemannSumA g - L₂))
    rw [CyclicRing.coeffNorm_neg] at htri1
    have htri2 := CyclicRing.coeffNorm_add (P₁.riemannSumA g - L₁) (P₂.riemannSumA g - L₂)
    exact OF.lt_of_le_of_lt (OF.le_trans htri1 (OF.add_le_add (OF.le_refl _) htri2))
      (add_lt_add_of hp3' (add_lt_add_of hp1' hp2'))
  have h3e_lt : ε + (ε + ε) < CyclicRing.coeffNorm (L - (L₁ + L₂)) := by
    have h4e : ε + (ε + ε) + ε = CyclicRing.coeffNorm (L - (L₁ + L₂)) := by
      have hmul : (1 + 1 + 1 + 1) * ε = CyclicRing.coeffNorm (L - (L₁ + L₂)) := by
        rw [OF.mul_comm, OF.div_mul_cancel _ _ (OF.ne_of_gt h4pos)]
      rw [← hmul, OF.right_distrib, OF.right_distrib, OF.right_distrib, OF.one_mul]
      rw [OF.add_assoc ε ε ε, OF.add_assoc]
    have hlt := OF.add_lt_add_left hε (ε + (ε + ε))
    rw [OF.add_zero, h4e] at hlt; exact hlt
  exact lt_irrefl_of _ (OF.lt_trans hlt_3e h3e_lt)

-- Fundamental Theorem of Calculus (Part II):
-- If G'(t) = g(t) on [a, b] and g is uniformly continuous on [a, b],
-- then g is Riemann integrable on [a, b] with integral G(b) - G(a).
theorem ftc_riemann_of_unif_deriv
    {G g : F → CyclicRing F n} {a b : F} (hab : a ≤ b)
    (hG : ∀ t, a ≤ t → t ≤ b → HasCurveDerivAt G (g t) t)
    (hunif : ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
      ∀ s t : F, a ≤ s → s ≤ b → a ≤ t → t ≤ b → OF.abs (s - t) < δ →
        CyclicRing.coeffNorm (g s - g t) ≤ ε) :
    HasRiemannIntegral g a b (G b - G a) := by
  refine ⟨hab, fun ε hε => ?_⟩
  by_cases heq : a = b
  · subst heq
    refine ⟨1, OF.zero_lt_one, fun P _ => ?_⟩
    have hsum0 : P.riemannSumA g = 0 := by
      unfold TaggedPartition.riemannSumA
      rw [natSumA_congr (fun k hk => by
        have hlo := P.pts_ge_a k (Nat.le_of_lt hk)
        have hhi := P.pts_le_b k (Nat.le_of_lt hk)
        have hlo1 := P.pts_ge_a (k + 1) hk
        have hhi1 := P.pts_le_b (k + 1) hk
        have hpk : P.pts k = a := OF.le_antisymm hhi hlo
        have hpk1 : P.pts (k + 1) = a := OF.le_antisymm hhi1 hlo1
        rw [hpk, hpk1, OF.sub_self, CyclicRing.zero_smul]), natSumA_zero]
    rw [hsum0, CyclicRing.sub_self, CyclicRing.sub_self, CyclicRing.coeffNorm_zero]; exact hε
  · have hba_pos : 0 < b - a := OF.sub_pos.mpr ((OF.lt_iff a b).mpr ⟨hab, heq⟩)
    let C : F := (1 + OF.ofNat n) * (b - a)
    have hC_pos : 0 < C := OF.mul_pos (OF.lt_of_lt_of_le OF.zero_lt_one (by
      have := OF.add_le_add_left (OF.ofNat_nonneg n) (1 : F); rw [OF.add_zero] at this; exact this)) hba_pos
    let ε' := ε / ((1 + 1) * C)
    have hε' : 0 < ε' := OF.div_pos hε (OF.mul_pos OF.two_pos hC_pos)
    rcases hunif ε' hε' with ⟨δ, hδ, hδ_unif⟩
    refine ⟨δ, hδ, fun P hP => ?_⟩
    -- Scalar coordinate MVI bound on each subinterval
    have hcoord_a0 : OF.abs ((P.riemannSumA g - (G b - G a)).a₀) ≤ ε' * (b - a) := by
      have htelesc : (G b - G a).a₀ = natSumF (fun k => (G (P.pts (k + 1))).a₀ - (G (P.pts k)).a₀) P.m := by
        have ht := natSumF_telesc (fun k => (G (P.pts k)).a₀) P.m
        rw [P.ptm, P.pt0] at ht; exact ht.symm
      have hdiff_eq : (P.riemannSumA g - (G b - G a)).a₀ =
          natSumF (fun k => (P.pts (k + 1) - P.pts k) * (g (P.tags k)).a₀ -
                            ((G (P.pts (k + 1))).a₀ - (G (P.pts k)).a₀)) P.m := by
        change (P.riemannSumA g).a₀ - (G b - G a).a₀ = _
        rw [htelesc]; unfold TaggedPartition.riemannSumA; rw [natSumA_a0]
        have hsub_sum : ∀ (f1 f2 : Nat → F) (m : Nat),
            natSumF f1 m - natSumF f2 m = natSumF (fun k => f1 k - f2 k) m := by
          intro f1 f2 m
          induction m with
          | zero => simp [natSumF, OF.sub_self]
          | succ r ih =>
            change (natSumF f1 r + f1 r) - (natSumF f2 r + f2 r) = natSumF (fun k => f1 k - f2 k) r + (f1 r - f2 r)
            rw [← ih]
            simp only [OF.sub_eq_add_neg, OF.neg_add]
            rw [OF.add_assoc (natSumF f1 r), ← OF.add_assoc (f1 r) (-natSumF f2 r),
                OF.add_comm (f1 r) (-natSumF f2 r), OF.add_assoc (-natSumF f2 r), ← OF.add_assoc]
        exact hsub_sum _ _ P.m
      rw [hdiff_eq]
      have htri := natSumF_abs_le (fun k => (P.pts (k + 1) - P.pts k) * (g (P.tags k)).a₀ -
          ((G (P.pts (k + 1))).a₀ - (G (P.pts k)).a₀)) P.m
      have hterm : natSumF (fun k => OF.abs ((P.pts (k + 1) - P.pts k) * (g (P.tags k)).a₀ -
          ((G (P.pts (k + 1))).a₀ - (G (P.pts k)).a₀))) P.m ≤
          natSumF (fun k => ε' * (P.pts (k + 1) - P.pts k)) P.m := by
        apply natSumF_le; intro k hk
        let h : F → F := fun s => (G s).a₀ - (g (P.tags k)).a₀ * s
        have hderiv : ∀ s, P.pts k ≤ s → s ≤ P.pts (k + 1) →
            OF.HasScalarDerivAt h ((g s).a₀ - (g (P.tags k)).a₀) s := by
          intro s hlo hhi
          have hs_a : a ≤ s := OF.le_trans (P.pts_ge_a k (Nat.le_of_lt hk)) hlo
          have hs_b : s ≤ b := OF.le_trans hhi (P.pts_le_b (k + 1) hk)
          have hGa0 : OF.HasScalarDerivAt (fun u => (G u).a₀) (g s).a₀ s := by
            have hd := hG s hs_a hs_b
            intro η hη
            rcases hd η hη with ⟨δ0, hδ0, h0⟩
            refine ⟨δ0, hδ0, fun d hd_lt => ?_⟩
            have hb0 := h0 d hd_lt
            have ha0_le : OF.abs ((G (s + d) - G s - CyclicRing.smul d (g s)).a₀) ≤
                CyclicRing.coeffNorm (G (s + d) - G s - CyclicRing.smul d (g s)) := by
              unfold CyclicRing.coeffNorm
              have hnn := OF.finSum_nonneg (fun j : Fin n => OF.abs_nonneg ((G (s + d) - G s - CyclicRing.smul d (g s)).coeff j))
              have h1 := OF.add_le_add_left hnn (OF.abs ((G (s + d) - G s - CyclicRing.smul d (g s)).a₀))
              rw [OF.add_zero] at h1; exact h1
            have heq0 : (G (s + d) - G s - CyclicRing.smul d (g s)).a₀ =
                (G (s + d)).a₀ - (G s).a₀ - (g s).a₀ * d := by
              change (G (s + d)).a₀ - (G s).a₀ - d * (g s).a₀ = _
              rw [OF.mul_comm d]
            rw [← heq0]; exact OF.le_trans ha0_le hb0
          have hlin : OF.HasScalarDerivAt (fun u => (g (P.tags k)).a₀ * u) (g (P.tags k)).a₀ s := by
            have h1 := OF.hasScalarDerivAt_mul (OF.hasScalarDerivAt_const (g (P.tags k)).a₀ s) (OF.hasScalarDerivAt_id s)
            rw [OF.zero_mul, OF.zero_add, OF.mul_one] at h1; exact h1
          exact OF.hasScalarDerivAt_sub hGa0 hlin
        have hbd : ∀ s, P.pts k ≤ s → s ≤ P.pts (k + 1) →
            OF.abs ((g s).a₀ - (g (P.tags k)).a₀) ≤ ε' := by
          intro s hlo hhi
          have hs_a : a ≤ s := OF.le_trans (P.pts_ge_a k (Nat.le_of_lt hk)) hlo
          have hs_b : s ≤ b := OF.le_trans hhi (P.pts_le_b (k + 1) hk)
          have hdist : OF.abs (s - P.tags k) < δ := by
            have hle_len : OF.abs (s - P.tags k) ≤ P.pts (k + 1) - P.pts k := by
              rw [OF.abs_le_iff]; constructor
              · rw [OF.neg_sub]
                have h1 := OF.add_le_add hlo (OF.neg_le_neg (P.tag_hi k hk))
                exact h1
              · exact OF.add_le_add hhi (OF.neg_le_neg (P.tag_lo k hk))
            exact OF.lt_of_le_of_lt hle_len (OF.lt_of_le_of_lt (le_natMaxF (f := fun k => P.pts (k + 1) - P.pts k) hk) hP)
          have hcn := hδ_unif s (P.tags k) hs_a hs_b (P.tags_in k hk).1 (P.tags_in k hk).2 hdist
          have ha0_le : OF.abs ((g s - g (P.tags k)).a₀) ≤ CyclicRing.coeffNorm (g s - g (P.tags k)) := by
            unfold CyclicRing.coeffNorm
            have hnn := OF.finSum_nonneg (fun j : Fin n => OF.abs_nonneg ((g s - g (P.tags k)).coeff j))
            have h1 := OF.add_le_add_left hnn (OF.abs ((g s - g (P.tags k)).a₀))
            rw [OF.add_zero] at h1; exact h1
          exact OF.le_trans ha0_le hcn
        have hmvi := abs_sub_le_of_deriv_le (P.mono k hk) (OF.le_of_lt hε') hderiv hbd
        have hdiff_h : h (P.pts (k + 1)) - h (P.pts k) =
            ((G (P.pts (k + 1))).a₀ - (G (P.pts k)).a₀) - (P.pts (k + 1) - P.pts k) * (g (P.tags k)).a₀ := by
          change ((G (P.pts (k + 1))).a₀ - (g (P.tags k)).a₀ * P.pts (k + 1)) -
                 ((G (P.pts k)).a₀ - (g (P.tags k)).a₀ * P.pts k) = _
          rw [OF.mul_comm (P.pts (k + 1) - P.pts k), OF.mul_sub]
          simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
          rw [OF.add_assoc (G (P.pts (k + 1))).a₀,
              ← OF.add_assoc (-((g (P.tags k)).a₀ * P.pts (k + 1))) (-(G (P.pts k)).a₀),
              OF.add_comm (-((g (P.tags k)).a₀ * P.pts (k + 1))) (-(G (P.pts k)).a₀),
              OF.add_assoc (-(G (P.pts k)).a₀), ← OF.add_assoc]
        rw [hdiff_h, ← OF.abs_neg, OF.neg_sub] at hmvi
        exact hmvi
      rw [natSumF_mul_left, natSumF_telesc, P.ptm, P.pt0] at hterm
      exact OF.le_trans htri hterm
    have hcoord_ac : ∀ j : Fin n, OF.abs ((P.riemannSumA g - (G b - G a)).coeff j) ≤ ε' * (b - a) := by
      intro j
      have htelesc : (G b - G a).coeff j = natSumF (fun k => (G (P.pts (k + 1))).coeff j - (G (P.pts k)).coeff j) P.m := by
        have ht := natSumF_telesc (fun k => (G (P.pts k)).coeff j) P.m
        rw [P.ptm, P.pt0] at ht; exact ht.symm
      have hdiff_eq : (P.riemannSumA g - (G b - G a)).coeff j =
          natSumF (fun k => (P.pts (k + 1) - P.pts k) * (g (P.tags k)).coeff j -
                            ((G (P.pts (k + 1))).coeff j - (G (P.pts k)).coeff j)) P.m := by
        change (P.riemannSumA g).coeff j - (G b - G a).coeff j = _
        rw [htelesc]; unfold TaggedPartition.riemannSumA; rw [natSumA_coeff]
        have hsub_sum : ∀ (f1 f2 : Nat → F) (m : Nat),
            natSumF f1 m - natSumF f2 m = natSumF (fun k => f1 k - f2 k) m := by
          intro f1 f2 m
          induction m with
          | zero => simp [natSumF, OF.sub_self]
          | succ r ih =>
            change (natSumF f1 r + f1 r) - (natSumF f2 r + f2 r) = natSumF (fun k => f1 k - f2 k) r + (f1 r - f2 r)
            rw [← ih]
            simp only [OF.sub_eq_add_neg, OF.neg_add]
            rw [OF.add_assoc (natSumF f1 r), ← OF.add_assoc (f1 r) (-natSumF f2 r),
                OF.add_comm (f1 r) (-natSumF f2 r), OF.add_assoc (-natSumF f2 r), ← OF.add_assoc]
        exact hsub_sum _ _ P.m
      rw [hdiff_eq]
      have htri := natSumF_abs_le (fun k => (P.pts (k + 1) - P.pts k) * (g (P.tags k)).coeff j -
          ((G (P.pts (k + 1))).coeff j - (G (P.pts k)).coeff j)) P.m
      have hterm : natSumF (fun k => OF.abs ((P.pts (k + 1) - P.pts k) * (g (P.tags k)).coeff j -
          ((G (P.pts (k + 1))).coeff j - (G (P.pts k)).coeff j))) P.m ≤
          natSumF (fun k => ε' * (P.pts (k + 1) - P.pts k)) P.m := by
        apply natSumF_le; intro k hk
        let h : F → F := fun s => (G s).coeff j - (g (P.tags k)).coeff j * s
        have hderiv : ∀ s, P.pts k ≤ s → s ≤ P.pts (k + 1) →
            OF.HasScalarDerivAt h ((g s).coeff j - (g (P.tags k)).coeff j) s := by
          intro s hlo hhi
          have hs_a : a ≤ s := OF.le_trans (P.pts_ge_a k (Nat.le_of_lt hk)) hlo
          have hs_b : s ≤ b := OF.le_trans hhi (P.pts_le_b (k + 1) hk)
          have hGac : OF.HasScalarDerivAt (fun u => (G u).coeff j) ((g s).coeff j) s := by
            have hd := hG s hs_a hs_b
            intro η hη
            rcases hd η hη with ⟨δ0, hδ0, h0⟩
            refine ⟨δ0, hδ0, fun d hd_lt => ?_⟩
            have hb0 := h0 d hd_lt
            have hac_le : OF.abs ((G (s + d) - G s - CyclicRing.smul d (g s)).coeff j) ≤
                CyclicRing.coeffNorm (G (s + d) - G s - CyclicRing.smul d (g s)) := by
              unfold CyclicRing.coeffNorm
              have hle1 : OF.abs ((G (s + d) - G s - CyclicRing.smul d (g s)).coeff j) ≤
                  OF.finSum (fun i : Fin n => OF.abs ((G (s + d) - G s - CyclicRing.smul d (g s)).coeff i)) :=
                le_finSum_of_nonneg (fun _ => OF.abs_nonneg _) j
              have h1 := OF.add_le_add_right (OF.abs_nonneg ((G (s + d) - G s - CyclicRing.smul d (g s)).a₀))
                (OF.finSum (fun i : Fin n => OF.abs ((G (s + d) - G s - CyclicRing.smul d (g s)).coeff i)))
              rw [OF.zero_add] at h1
              exact OF.le_trans hle1 h1
            have heq0 : (G (s + d) - G s - CyclicRing.smul d (g s)).coeff j =
                (G (s + d)).coeff j - (G s).coeff j - (g s).coeff j * d := by
              change (G (s + d)).coeff j - (G s).coeff j - d * (g s).coeff j = _
              rw [OF.mul_comm d]
            rw [← heq0]; exact OF.le_trans hac_le hb0
          have hlin : OF.HasScalarDerivAt (fun u => (g (P.tags k)).coeff j * u) ((g (P.tags k)).coeff j) s := by
            have h1 := OF.hasScalarDerivAt_mul (OF.hasScalarDerivAt_const ((g (P.tags k)).coeff j) s) (OF.hasScalarDerivAt_id s)
            rw [OF.zero_mul, OF.zero_add, OF.mul_one] at h1; exact h1
          exact OF.hasScalarDerivAt_sub hGac hlin
        have hbd : ∀ s, P.pts k ≤ s → s ≤ P.pts (k + 1) →
            OF.abs ((g s).coeff j - (g (P.tags k)).coeff j) ≤ ε' := by
          intro s hlo hhi
          have hs_a : a ≤ s := OF.le_trans (P.pts_ge_a k (Nat.le_of_lt hk)) hlo
          have hs_b : s ≤ b := OF.le_trans hhi (P.pts_le_b (k + 1) hk)
          have hdist : OF.abs (s - P.tags k) < δ := by
            have hle_len : OF.abs (s - P.tags k) ≤ P.pts (k + 1) - P.pts k := by
              rw [OF.abs_le_iff]; constructor
              · rw [OF.neg_sub]; exact OF.add_le_add hlo (OF.neg_le_neg (P.tag_hi k hk))
              · exact OF.add_le_add hhi (OF.neg_le_neg (P.tag_lo k hk))
            exact OF.lt_of_le_of_lt hle_len (OF.lt_of_le_of_lt (le_natMaxF (f := fun k => P.pts (k + 1) - P.pts k) hk) hP)
          have hcn := hδ_unif s (P.tags k) hs_a hs_b (P.tags_in k hk).1 (P.tags_in k hk).2 hdist
          have hac_le : OF.abs ((g s - g (P.tags k)).coeff j) ≤ CyclicRing.coeffNorm (g s - g (P.tags k)) := by
            unfold CyclicRing.coeffNorm
            have hle1 : OF.abs ((g s - g (P.tags k)).coeff j) ≤
                OF.finSum (fun i : Fin n => OF.abs ((g s - g (P.tags k)).coeff i)) :=
              le_finSum_of_nonneg (fun _ => OF.abs_nonneg _) j
            have h1 := OF.add_le_add_right (OF.abs_nonneg ((g s - g (P.tags k)).a₀))
              (OF.finSum (fun i : Fin n => OF.abs ((g s - g (P.tags k)).coeff i)))
            rw [OF.zero_add] at h1
            exact OF.le_trans hle1 h1
          exact OF.le_trans hac_le hcn
        have hmvi := abs_sub_le_of_deriv_le (P.mono k hk) (OF.le_of_lt hε') hderiv hbd
        have hdiff_h : h (P.pts (k + 1)) - h (P.pts k) =
            ((G (P.pts (k + 1))).coeff j - (G (P.pts k)).coeff j) - (P.pts (k + 1) - P.pts k) * (g (P.tags k)).coeff j := by
          change ((G (P.pts (k + 1))).coeff j - (g (P.tags k)).coeff j * P.pts (k + 1)) -
                 ((G (P.pts k)).coeff j - (g (P.tags k)).coeff j * P.pts k) = _
          rw [OF.mul_comm (P.pts (k + 1) - P.pts k), OF.mul_sub]
          simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
          rw [OF.add_assoc ((G (P.pts (k + 1))).coeff j),
              ← OF.add_assoc (-((g (P.tags k)).coeff j * P.pts (k + 1))) (-((G (P.pts k)).coeff j)),
              OF.add_comm (-((g (P.tags k)).coeff j * P.pts (k + 1))) (-((G (P.pts k)).coeff j)),
              OF.add_assoc (-((G (P.pts k)).coeff j)), ← OF.add_assoc]
        rw [hdiff_h, ← OF.abs_neg, OF.neg_sub] at hmvi
        exact hmvi
      rw [natSumF_mul_left, natSumF_telesc, P.ptm, P.pt0] at hterm
      exact OF.le_trans htri hterm
    unfold CyclicRing.coeffNorm
    have hsum_ac : OF.finSum (fun j : Fin n => OF.abs ((P.riemannSumA g - (G b - G a)).coeff j)) ≤
        OF.ofNat n * (ε' * (b - a)) := by
      have h1 := OF.finSum_le (fun j : Fin n => hcoord_ac j)
      rw [OF.finSum_const] at h1; exact h1
    have htot := OF.add_le_add hcoord_a0 hsum_ac
    have hsimp : ε' * (b - a) + OF.ofNat n * (ε' * (b - a)) = ε / (1 + 1) := by
      have h1 : ε' * (b - a) + OF.ofNat n * (ε' * (b - a)) = ε' * C := by
        change ε' * (b - a) + OF.ofNat n * (ε' * (b - a)) = ε' * ((1 + OF.ofNat n) * (b - a))
        rw [OF.right_distrib, OF.one_mul, OF.left_distrib, ← OF.mul_assoc ε', OF.mul_comm ε' (OF.ofNat n), OF.mul_assoc (OF.ofNat n)]
      rw [h1]
      change (ε / ((1 + 1) * C)) * C = ε / (1 + 1)
      rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv, OF.mul_assoc]
      have hinv : OrderedField.inv ((1 + 1) * C) * C = OrderedField.inv (1 + 1) := by
        have h2 : OrderedField.inv ((1 + 1) * C) * C * (1 + 1) = 1 := by
          rw [OF.mul_assoc, OF.mul_comm C (1 + 1), OF.inv_mul_cancel _ (OF.ne_of_gt (OF.mul_pos OF.two_pos hC_pos))]
        have h3 := congrArg (· * OrderedField.inv (1 + 1)) h2
        rw [OF.mul_assoc, OF.mul_inv_cancel _ (OF.ne_of_gt OF.two_pos), OF.mul_one, OF.one_mul] at h3
        exact h3
      rw [hinv]
    rw [hsimp] at htot
    exact OF.lt_of_le_of_lt htot (OF.half_lt_self hε)

-- Helper: Curve with bounded derivative on [a, b] is Lipschitz on [a, b]
theorem curve_lipschitz_of_deriv_bound
    {g g' : F → CyclicRing F n} {a b M : F} (hM : 0 ≤ M)
    (hg : ∀ t, a ≤ t → t ≤ b → HasCurveDerivAt g (g' t) t)
    (hbd : ∀ t, a ≤ t → t ≤ b → CyclicRing.coeffNorm (g' t) ≤ M) :
    ∀ s t, a ≤ s → s ≤ b → a ≤ t → t ≤ b →
      CyclicRing.coeffNorm (g s - g t) ≤ ((1 + OF.ofNat n) * M) * OF.abs (s - t) := by
  have hordered : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      CyclicRing.coeffNorm (g v - g u) ≤ ((1 + OF.ofNat n) * M) * (v - u) := by
    intro u v hau huv hvb
    have ha0 : OF.abs ((g v - g u).a₀) ≤ M * (v - u) := by
      apply abs_sub_le_of_deriv_le huv hM
      · intro s hus hsv
        have hd := hg s (OF.le_trans hau hus) (OF.le_trans hsv hvb)
        intro η hη; rcases hd η hη with ⟨δ, hδ, h0⟩
        refine ⟨δ, hδ, fun d hd_lt => ?_⟩
        have hb0 := h0 d hd_lt
        have ha0_le : OF.abs ((g (s + d) - g s - CyclicRing.smul d (g' s)).a₀) ≤
            CyclicRing.coeffNorm (g (s + d) - g s - CyclicRing.smul d (g' s)) := by
          unfold CyclicRing.coeffNorm
          have hnn := OF.finSum_nonneg (fun j : Fin n => OF.abs_nonneg ((g (s + d) - g s - CyclicRing.smul d (g' s)).coeff j))
          have h1 := OF.add_le_add_left hnn (OF.abs ((g (s + d) - g s - CyclicRing.smul d (g' s)).a₀))
          rw [OF.add_zero] at h1; exact h1
        have heq0 : (g (s + d) - g s - CyclicRing.smul d (g' s)).a₀ =
            (g (s + d)).a₀ - (g s).a₀ - (g' s).a₀ * d := by
          change (g (s + d)).a₀ - (g s).a₀ - d * (g' s).a₀ = _; rw [OF.mul_comm d]
        rw [← heq0]; exact OF.le_trans ha0_le hb0
      · intro s hus hsv
        have hcn := hbd s (OF.le_trans hau hus) (OF.le_trans hsv hvb)
        have ha0_le : OF.abs ((g' s).a₀) ≤ CyclicRing.coeffNorm (g' s) := by
          unfold CyclicRing.coeffNorm
          have hnn := OF.finSum_nonneg (fun j : Fin n => OF.abs_nonneg ((g' s).coeff j))
          have h1 := OF.add_le_add_left hnn (OF.abs ((g' s).a₀))
          rw [OF.add_zero] at h1; exact h1
        exact OF.le_trans ha0_le hcn
    have hac : ∀ j : Fin n, OF.abs ((g v - g u).coeff j) ≤ M * (v - u) := by
      intro j
      apply abs_sub_le_of_deriv_le huv hM
      · intro s hus hsv
        have hd := hg s (OF.le_trans hau hus) (OF.le_trans hsv hvb)
        intro η hη; rcases hd η hη with ⟨δ, hδ, h0⟩
        refine ⟨δ, hδ, fun d hd_lt => ?_⟩
        have hb0 := h0 d hd_lt
        have hac_le : OF.abs ((g (s + d) - g s - CyclicRing.smul d (g' s)).coeff j) ≤
            CyclicRing.coeffNorm (g (s + d) - g s - CyclicRing.smul d (g' s)) := by
          unfold CyclicRing.coeffNorm
          have hle1 : OF.abs ((g (s + d) - g s - CyclicRing.smul d (g' s)).coeff j) ≤
              OF.finSum (fun i : Fin n => OF.abs ((g (s + d) - g s - CyclicRing.smul d (g' s)).coeff i)) :=
            le_finSum_of_nonneg (fun _ => OF.abs_nonneg _) j
          have h1 := OF.add_le_add_right (OF.abs_nonneg ((g (s + d) - g s - CyclicRing.smul d (g' s)).a₀))
            (OF.finSum (fun i : Fin n => OF.abs ((g (s + d) - g s - CyclicRing.smul d (g' s)).coeff i)))
          rw [OF.zero_add] at h1; exact OF.le_trans hle1 h1
        have heq0 : (g (s + d) - g s - CyclicRing.smul d (g' s)).coeff j =
            (g (s + d)).coeff j - (g s).coeff j - (g' s).coeff j * d := by
          change (g (s + d)).coeff j - (g s).coeff j - d * (g' s).coeff j = _; rw [OF.mul_comm d]
        rw [← heq0]; exact OF.le_trans hac_le hb0
      · intro s hus hsv
        have hcn := hbd s (OF.le_trans hau hus) (OF.le_trans hsv hvb)
        have hac_le : OF.abs ((g' s).coeff j) ≤ CyclicRing.coeffNorm (g' s) := by
          unfold CyclicRing.coeffNorm
          have hle1 : OF.abs ((g' s).coeff j) ≤ OF.finSum (fun i : Fin n => OF.abs ((g' s).coeff i)) :=
            le_finSum_of_nonneg (fun _ => OF.abs_nonneg _) j
          have h1 := OF.add_le_add_right (OF.abs_nonneg ((g' s).a₀))
            (OF.finSum (fun i : Fin n => OF.abs ((g' s).coeff i)))
          rw [OF.zero_add] at h1; exact OF.le_trans hle1 h1
        exact OF.le_trans hac_le hcn
    unfold CyclicRing.coeffNorm
    have hsum := OF.finSum_le (fun j : Fin n => hac j)
    rw [OF.finSum_const] at hsum
    have htot := OF.add_le_add ha0 hsum
    have hsimp : M * (v - u) + OF.ofNat n * (M * (v - u)) = ((1 + OF.ofNat n) * M) * (v - u) := by
      rw [OF.right_distrib, OF.one_mul, OF.right_distrib, OF.mul_assoc]
    rw [hsimp] at htot; exact htot
  intro s t hsa hsb hta htb
  rcases OF.le_total t s with hts | hst
  · rw [OF.abs_of_nonneg (OF.sub_nonneg.mpr hts)]
    exact hordered t s hta hts hsb
  · rw [← OF.abs_neg, OF.neg_sub, OF.abs_of_nonneg (OF.sub_nonneg.mpr hst)]
    have hneg : g s - g t = -(g t - g s) := by
      apply CyclicRing.ext
      · exact (OF.neg_sub _ _).symm
      · intro _; exact (OF.neg_sub _ _).symm
    rw [hneg, CyclicRing.coeffNorm_neg]
    exact hordered s t hsa hst htb

end RiemannComplete

section RiemannExp

variable [RealExpTrigField F] {n : Nat} {ω : Cpx F}

-- Boundedness of exp_A(t * λ) on any compact interval [a, b]
theorem cexpA_line_bounded (hω : Cpx.PrimRoot F n ω)
    (lam : CyclicRing F n) (a b : F) :
    ∃ M : F, 0 ≤ M ∧ ∀ t, a ≤ t → t ≤ b →
      CyclicRing.coeffNorm (cexpA ω (CyclicRing.smul t lam)) ≤ M := by
  let B := OF.fmax (OF.abs a) (OF.abs b)
  have hB_nn : 0 ≤ B := OF.le_trans (OF.abs_nonneg a) (OF.le_fmax_left _ _)
  have ht_bd : ∀ t, a ≤ t → t ≤ b → OF.abs t ≤ B := by
    intro t hat htb
    rw [OF.abs_le_iff]; constructor
    · exact OF.le_trans (OF.neg_le_neg (OF.le_fmax_left (OF.abs a) (OF.abs b)))
        (OF.le_trans (neg_abs_le_self a) hat)
    · exact OF.le_trans htb (OF.le_trans (OF.le_abs_self b) (OF.le_fmax_right _ _))
  let Wlam := Wedderburn.wedNorm (wedderburn ω lam)
  have hWlam_nn : 0 ≤ Wlam := Wedderburn.wedNorm_nonneg _
  let E := (1 + 1) * OF.rexp (B * Wlam)
  have hE_nn : 0 ≤ E := OF.mul_nonneg (OF.le_of_lt OF.two_pos) (OF.le_of_lt (OF.rexp_pos _))
  have hwed_bd : ∀ t, a ≤ t → t ≤ b →
      Wedderburn.wedNorm (wedderburn ω (cexpA ω (CyclicRing.smul t lam))) ≤ E := by
    intro t hat htb
    rw [wedderburn_cexpA hω, wedderburn_smul]
    have hrexp_bd : ∀ r : F, OF.abs r ≤ Wlam → OF.rexp (t * r) ≤ OF.rexp (B * Wlam) := by
      intro r hr
      have htr : t * r ≤ B * Wlam := by
        have h1 : t * r ≤ OF.abs (t * r) := OF.le_abs_self _
        rw [OF.abs_mul] at h1
        have h2 := OF.mul_le_mul_of_nonneg_right (ht_bd t hat htb) (OF.abs_nonneg r)
        have h3 := OF.mul_le_mul_of_nonneg_left hr hB_nn
        exact OF.le_trans h1 (OF.le_trans h2 h3)
      by_cases heq : t * r = B * Wlam
      · rw [heq]; exact OF.le_refl _
      · exact OF.le_of_lt (OF.rexp_strict_mono ((OF.lt_iff _ _).mpr ⟨htr, heq⟩))
    have hsq_nn : ∀ x : F, 0 ≤ x * x := by
      intro x
      rcases OF.le_total 0 x with hx | hx
      · exact OF.mul_nonneg hx hx
      · have hneg : 0 ≤ -x := by
          have h1 := OF.add_le_add_right hx (-x); rw [OF.add_neg_cancel, OF.zero_add] at h1; exact h1
        have h2 := OF.mul_nonneg hneg hneg
        rw [OF.neg_mul_neg] at h2; exact h2
    have habs_le_one_of_sq : ∀ x : F, x * x ≤ 1 → OF.abs x ≤ 1 := by
      intro x hx
      apply OF.le_of_not_gt; intro hgt
      have h1 := OF.mul_lt_mul_of_pos_left hgt (OF.lt_trans OF.zero_lt_one hgt)
      rw [OF.mul_one] at h1
      have h2 := OF.lt_trans hgt h1
      have hsq : OF.abs x * OF.abs x = x * x := by
        rw [← OF.abs_mul, OF.abs_of_nonneg (hsq_nn x)]
      rw [hsq] at h2
      exact OF.not_le_of_gt h2 hx
    have h1le2 : ∀ x : F, 0 ≤ x → x ≤ (1 + 1) * x := by
      intro x hx; rw [OF.right_distrib, OF.one_mul]
      have := OF.add_le_add_left hx x; rw [OF.add_zero] at this; exact this
    apply Wedderburn.wedNorm_le hE_nn
    · change OF.abs (OF.rexp (t * (wedderburn ω lam).r0)) ≤ E
      rw [OF.abs_of_nonneg (OF.le_of_lt (OF.rexp_pos _))]
      exact OF.le_trans (hrexp_bd _ (Wedderburn.abs_r0_le_wedNorm _))
        (h1le2 _ (OF.le_of_lt (OF.rexp_pos _)))
    · change OF.abs (OF.rexp (t * (wedderburn ω lam).r1)) ≤ E
      rw [OF.abs_of_nonneg (OF.le_of_lt (OF.rexp_pos _))]
      exact OF.le_trans (hrexp_bd _ (Wedderburn.abs_r1_le_wedNorm _))
        (h1le2 _ (OF.le_of_lt (OF.rexp_pos _)))
    · intro i
      change OF.abs (OF.rexp (t * ((wedderburn ω lam).rHalf i))) ≤ E
      rw [OF.abs_of_nonneg (OF.le_of_lt (OF.rexp_pos _))]
      exact OF.le_trans (hrexp_bd _ (Wedderburn.abs_rHalf_le_wedNorm _ i))
        (h1le2 _ (OF.le_of_lt (OF.rexp_pos _)))
    · intro j
      change Cpx.cnorm (Cpx.cexp (Cpx.smul t ((wedderburn ω lam).cpx j))) ≤ E
      unfold Cpx.cnorm Cpx.cexp Cpx.smul; dsimp only
      rw [OF.abs_mul, OF.abs_mul, OF.abs_of_nonneg (OF.le_of_lt (OF.rexp_pos _))]
      have hre_le : OF.abs ((wedderburn ω lam).cpx j).re ≤ Wlam :=
        OF.le_trans (Cpx.abs_re_le_cnorm _) (Wedderburn.cnorm_cpx_le_wedNorm _ j)
      have hpyth := OF.rcos_sq_add_rsin_sq (t * ((wedderburn ω lam).cpx j).im)
      have hcos_le : OF.abs (OF.rcos (t * ((wedderburn ω lam).cpx j).im)) ≤ 1 := by
        apply habs_le_one_of_sq
        have h1 := OF.add_le_add_left (hsq_nn (OF.rsin (t * ((wedderburn ω lam).cpx j).im)))
          (OF.rcos (t * ((wedderburn ω lam).cpx j).im) * OF.rcos (t * ((wedderburn ω lam).cpx j).im))
        rw [OF.add_zero, hpyth] at h1; exact h1
      have hsin_le : OF.abs (OF.rsin (t * ((wedderburn ω lam).cpx j).im)) ≤ 1 := by
        apply habs_le_one_of_sq
        have h1 := OF.add_le_add_right (hsq_nn (OF.rcos (t * ((wedderburn ω lam).cpx j).im)))
          (OF.rsin (t * ((wedderburn ω lam).cpx j).im) * OF.rsin (t * ((wedderburn ω lam).cpx j).im))
        rw [OF.zero_add, hpyth] at h1; exact h1
      have hexp_nn : 0 ≤ OF.rexp (t * ((wedderburn ω lam).cpx j).re) := OF.le_of_lt (OF.rexp_pos _)
      have h1 := OF.mul_le_mul_of_nonneg_left hcos_le hexp_nn
      have h2 := OF.mul_le_mul_of_nonneg_left hsin_le hexp_nn
      rw [OF.mul_one] at h1 h2
      have h3 := OF.add_le_add h1 h2
      have h4 : OF.rexp (t * ((wedderburn ω lam).cpx j).re) + OF.rexp (t * ((wedderburn ω lam).cpx j).re) =
          (1 + 1) * OF.rexp (t * ((wedderburn ω lam).cpx j).re) := by rw [OF.right_distrib, OF.one_mul]
      rw [h4] at h3
      exact OF.le_trans h3 (OF.mul_le_mul_of_nonneg_left (hrexp_bd _ hre_le) (OF.le_of_lt OF.two_pos))
  let C : F := 1 + (1 + 1 + 1 + 1) * OF.ofNat n
  have hC_nn : 0 ≤ C := OF.le_of_lt (OF.lt_of_lt_of_le OF.zero_lt_one (by
    have h4 : (0 : F) ≤ 1 + 1 + 1 + 1 := OF.le_of_lt (OF.add_pos (OF.add_pos OF.two_pos OF.zero_lt_one) OF.zero_lt_one)
    have := OF.add_le_add_left (OF.mul_nonneg h4 (OF.ofNat_nonneg n)) 1; rw [OF.add_zero] at this; exact this))
  refine ⟨C * E, OF.mul_nonneg hC_nn hE_nn, fun t hat htb => ?_⟩
  exact OF.le_trans (coeffNorm_le_const_wedNorm hω _) (OF.mul_le_mul_of_nonneg_left (hwed_bd t hat htb) hC_nn)

end RiemannExp

end IntegrationFoundation

-- ============================================================
-- Section 7: Linear Fredholm Integral Equations of the Second Kind
--            over F_n(I) (Decoupling, Contraction, Rank-1 Resolvent,
--            Zero-Divisor Partial Resonance, and Skew-Adjoint Dichotomy)
-- ============================================================

section FredholmEquations

variable {F : Type}

-- Fredholm Integral Equation of the Second Kind on [a, b]:
--   u(t) - λ ∫_a^b K(t, s) u(s) ds = f(t)
def SolvesFredholm2 [OrderedField F] {n : Nat}
    (lam : CyclicRing F n) (K : F → F → CyclicRing F n)
    (f u : F → CyclicRing F n) (a b : F) : Prop :=
  ∀ t, a ≤ t → t ≤ b →
    ∃ I : CyclicRing F n,
      HasRiemannIntegral (fun s => K t s * u s) a b I ∧ u t - lam * I = f t

def SolvesFredholm2W [OrderedField F] {n : Nat}
    (lam : Wedderburn F n) (K : F → F → Wedderburn F n)
    (f u : F → Wedderburn F n) (a b : F) : Prop :=
  ∀ t, a ≤ t → t ≤ b →
    ∃ I : Wedderburn F n,
      HasRiemannIntegralW (fun s => K t s * u s) a b I ∧ u t - lam * I = f t

-- Theorem: Exact Wedderburn-Fourier Decoupling of Fredholm Equations of the Second Kind
theorem fredholm2_iff_wedderburn [OrderedField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω)
    (lam : CyclicRing F n) (K : F → F → CyclicRing F n)
    (f u : F → CyclicRing F n) (a b : F) :
    SolvesFredholm2 lam K f u a b ↔
      SolvesFredholm2W (wedderburn ω lam) (fun t s => wedderburn ω (K t s))
        (fun t => wedderburn ω (f t)) (fun t => wedderburn ω (u t)) a b := by
  constructor
  · intro h t hat htb
    rcases h t hat htb with ⟨I, hI, heq⟩
    refine ⟨wedderburn ω I, ?_, ?_⟩
    · have h1 := (hasRiemannIntegral_iff_wedderburn hω).mp hI
      have hcongr : ∀ s, wedderburn ω (K t s * u s) = wedderburn ω (K t s) * wedderburn ω (u s) :=
        fun s => wedderburn_mul hω (K t s) (u s)
      have hfun : (fun s => wedderburn ω (K t s * u s)) = (fun s => wedderburn ω (K t s) * wedderburn ω (u s)) :=
        funext hcongr
      rw [← hfun]; exact h1
    · rw [← wedderburn_mul hω, ← wedderburn_sub, heq]
  · intro h t hat htb
    rcases h t hat htb with ⟨IW, hIW, heq⟩
    let I := invWedderburn ω IW
    have hI_wed : wedderburn ω I = IW := wedderburn_invWedderburn hω IW
    refine ⟨I, ?_, ?_⟩
    · apply (hasRiemannIntegral_iff_wedderburn hω).mpr
      rw [hI_wed]
      have hfun : (fun s => wedderburn ω (K t s * u s)) = (fun s => wedderburn ω (K t s) * wedderburn ω (u s)) :=
        funext (fun s => wedderburn_mul hω (K t s) (u s))
      rw [hfun]; exact hIW
    · rw [← invWedderburn_wedderburn hω (u t - lam * I), ← invWedderburn_wedderburn hω (f t)]
      congr 1
      rw [wedderburn_sub, wedderburn_mul hω, hI_wed]; exact heq

-- Theorem: Contraction Uniqueness for General Fredholm Integral Equations of the Second Kind
theorem fredholm2_unique_contraction [CompleteOrderedField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω)
    {lam : CyclicRing F n} {K : F → F → CyclicRing F n} {f u₁ u₂ : F → CyclicRing F n}
    {a b M B : F} (hab : a ≤ b) (hM : 0 ≤ M)
    (hK : ∀ t s, a ≤ t → t ≤ b → a ≤ s → s ≤ b → CyclicRing.coeffNorm (K t s) ≤ M)
    (hq : CyclicRing.coeffNorm lam * M * (b - a) < 1)
    (hbd : ∀ t, a ≤ t → t ≤ b → CyclicRing.coeffNorm (u₁ t - u₂ t) ≤ B)
    (h1 : SolvesFredholm2 lam K f u₁ a b)
    (h2 : SolvesFredholm2 lam K f u₂ a b) :
    ∀ t, a ≤ t → t ≤ b → u₁ t = u₂ t := by
  let S_set : F → Prop := fun y => ∃ t, a ≤ t ∧ t ≤ b ∧ y = CyclicRing.coeffNorm (u₁ t - u₂ t)
  have hne : ∃ y, S_set y := ⟨CyclicRing.coeffNorm (u₁ a - u₂ a), ⟨a, OF.le_refl a, hab, rfl⟩⟩
  have hbdd : ∃ U, ∀ y, S_set y → y ≤ U := ⟨B, fun y ⟨t, hat, htb, hy⟩ => by rw [hy]; exact hbd t hat htb⟩
  obtain ⟨S, hS_ub, hS_lub⟩ := CompleteOrderedField.exists_lub S_set hne hbdd
  have hS_nn : 0 ≤ S := OF.le_trans (CyclicRing.coeffNorm_nonneg _) (hS_ub _ ⟨a, OF.le_refl a, hab, rfl⟩)
  have hS_le : S ≤ (CyclicRing.coeffNorm lam * M * (b - a)) * S := by
    apply hS_lub
    intro y ⟨t, hat, htb, hy⟩
    rw [hy]
    rcases h1 t hat htb with ⟨I₁, hI₁, heq1⟩
    rcases h2 t hat htb with ⟨I₂, hI₂, heq2⟩
    have hdiff_eq : u₁ t - u₂ t = lam * (I₁ - I₂) := by
      have hsub1 : u₁ t = f t + lam * I₁ := by
        have h' := congrArg (· + lam * I₁) heq1
        have hcancel : (u₁ t - lam * I₁) + lam * I₁ = u₁ t := by
          apply CyclicRing.ext
          · change (u₁ t).a₀ - (lam * I₁).a₀ + (lam * I₁).a₀ = (u₁ t).a₀; exact OF.sub_add_cancel _ _
          · intro k; change (u₁ t).coeff k - (lam * I₁).coeff k + (lam * I₁).coeff k = (u₁ t).coeff k; exact OF.sub_add_cancel _ _
        rw [hcancel] at h'; exact h'
      have hsub2 : u₂ t = f t + lam * I₂ := by
        have h' := congrArg (· + lam * I₂) heq2
        have hcancel : (u₂ t - lam * I₂) + lam * I₂ = u₂ t := by
          apply CyclicRing.ext
          · change (u₂ t).a₀ - (lam * I₂).a₀ + (lam * I₂).a₀ = (u₂ t).a₀; exact OF.sub_add_cancel _ _
          · intro k; change (u₂ t).coeff k - (lam * I₂).coeff k + (lam * I₂).coeff k = (u₂ t).coeff k; exact OF.sub_add_cancel _ _
        rw [hcancel] at h'; exact h'
      rw [hsub1, hsub2]
      have hld : lam * (I₁ - I₂) = lam * I₁ - lam * I₂ := by
        have h1' : I₁ - I₂ = I₁ + -I₂ := rfl
        have h2' : lam * I₁ - lam * I₂ = lam * I₁ + -(lam * I₂) := rfl
        rw [h1', h2', cyclicRing_left_distrib hω, cyclicRing_mul_neg hω]
      rw [hld]
      apply CyclicRing.ext
      · change ((f t).a₀ + (lam * I₁).a₀) - ((f t).a₀ + (lam * I₂).a₀) = (lam * I₁).a₀ - (lam * I₂).a₀
        simp only [OF.sub_eq_add_neg, OF.neg_add]
        rw [OF.add_assoc (f t).a₀, ← OF.add_assoc (lam * I₁).a₀ (-(f t).a₀),
            OF.add_comm (lam * I₁).a₀ (-(f t).a₀), OF.add_assoc (-(f t).a₀),
            ← OF.add_assoc (f t).a₀ (-(f t).a₀), OF.add_neg_cancel, OF.zero_add]
      · intro k
        change ((f t).coeff k + (lam * I₁).coeff k) - ((f t).coeff k + (lam * I₂).coeff k) = (lam * I₁).coeff k - (lam * I₂).coeff k
        simp only [OF.sub_eq_add_neg, OF.neg_add]
        rw [OF.add_assoc ((f t).coeff k), ← OF.add_assoc ((lam * I₁).coeff k) (-((f t).coeff k)),
            OF.add_comm ((lam * I₁).coeff k) (-((f t).coeff k)), OF.add_assoc (-((f t).coeff k)),
            ← OF.add_assoc ((f t).coeff k) (-((f t).coeff k)), OF.add_neg_cancel, OF.zero_add]
    have hI_diff : HasRiemannIntegral (fun s => K t s * (u₁ s - u₂ s)) a b (I₁ - I₂) := by
      have hsub := hasRiemannIntegral_sub hI₁ hI₂
      exact (hasRiemannIntegral_congr (fun s _ _ => by
        have h1' : u₁ s - u₂ s = u₁ s + -(u₂ s) := rfl
        have h2' : K t s * u₁ s - K t s * u₂ s = K t s * u₁ s + -(K t s * u₂ s) := rfl
        rw [h1', h2', cyclicRing_left_distrib hω, cyclicRing_mul_neg hω])).mp hsub
    have hI_bd : CyclicRing.coeffNorm (I₁ - I₂) ≤ (M * S) * (b - a) := by
      apply hasRiemannIntegral_norm_le (OF.mul_nonneg hM hS_nn) _ hI_diff
      intro s has hsb
      have hmul := coeffNorm_mul_le (K t s) (u₁ s - u₂ s)
      have hKs := hK t s hat htb has hsb
      have hus := hS_ub _ ⟨s, has, hsb, rfl⟩
      exact OF.le_trans hmul (OF.le_trans (OF.mul_le_mul_of_nonneg_right hKs (CyclicRing.coeffNorm_nonneg _))
        (OF.mul_le_mul_of_nonneg_left hus hM))
    rw [hdiff_eq]
    have hmul_lam := coeffNorm_mul_le lam (I₁ - I₂)
    have hstep := OF.mul_le_mul_of_nonneg_left hI_bd (CyclicRing.coeffNorm_nonneg lam)
    have hrhs : CyclicRing.coeffNorm lam * (M * S * (b - a)) = CyclicRing.coeffNorm lam * M * (b - a) * S := by
      rw [← OF.mul_assoc (CyclicRing.coeffNorm lam) (M * S) (b - a),
          ← OF.mul_assoc (CyclicRing.coeffNorm lam) M S,
          OF.mul_assoc (CyclicRing.coeffNorm lam * M) S (b - a),
          OF.mul_comm S (b - a), ← OF.mul_assoc (CyclicRing.coeffNorm lam * M)]
    rw [hrhs] at hstep
    exact OF.le_trans hmul_lam hstep
  have hS0 : S = 0 := by
    apply OF.le_antisymm _ hS_nn
    apply OF.le_of_not_gt; intro hS_pos
    have hlt := OF.mul_lt_mul_of_pos_right hq hS_pos
    rw [OF.one_mul] at hlt
    exact OF.not_le_of_gt hlt hS_le
  intro t hat htb
  have hnorm0 : CyclicRing.coeffNorm (u₁ t - u₂ t) = 0 := by
    apply OF.le_antisymm _ (CyclicRing.coeffNorm_nonneg _)
    rw [← hS0]; exact hS_ub _ ⟨t, hat, htb, rfl⟩
  have hdiff0 := CyclicRing.coeffNorm_eq_zero.mp hnorm0
  apply CyclicRing.ext
  · have ha := congrArg CyclicRing.a₀ hdiff0
    change (u₁ t).a₀ - (u₂ t).a₀ = 0 at ha
    have h3 := congrArg (· + (u₂ t).a₀) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3
  · intro k
    have ha := congrArg (fun x => x.coeff k) hdiff0
    change (u₁ t).coeff k - (u₂ t).coeff k = 0 at ha
    have h3 := congrArg (· + (u₂ t).coeff k) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3

-- Theorem: Exact Closed-Form Resolvent for Rank-1 Separable Fredholm Kernel K(t,s) = p(t) * q(s)
theorem fredholm2_rank1_resolvent [CompleteOrderedField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω)
    {lam g bf w : CyclicRing F n} {p q f : F → CyclicRing F n} {a b : F}
    (hg : HasRiemannIntegral (fun s => q s * p s) a b g)
    (hbf : HasRiemannIntegral (fun s => q s * f s) a b bf)
    (hw : (1 - lam * g) * w = 1) :
    let uSol : F → CyclicRing F n := fun t => f t + lam * w * bf * p t
    SolvesFredholm2 lam (fun t s => p t * q s) f uSol a b ∧
    (∀ u : F → CyclicRing F n, SolvesFredholm2 lam (fun t s => p t * q s) f u a b →
      (∃ c : CyclicRing F n, HasRiemannIntegral (fun s => q s * u s) a b c) →
      ∀ t, a ≤ t → t ≤ b → u t = uSol t) := by
  intro uSol
  have hsol : SolvesFredholm2 lam (fun t s => p t * q s) f uSol a b := by
    intro t _ _
    let c := w * bf
    have hqu : HasRiemannIntegral (fun s => q s * uSol s) a b c := by
      have h1 : HasRiemannIntegral (fun s => q s * f s + (lam * w * bf) * (q s * p s)) a b (bf + (lam * w * bf) * g) :=
        hasRiemannIntegral_add hbf (hasRiemannIntegral_mul_left hω (lam * w * bf) hg)
      have hcongr : ∀ s, a ≤ s → s ≤ b → q s * f s + (lam * w * bf) * (q s * p s) = q s * uSol s := by
        intro s _ _
        change q s * f s + (lam * w * bf) * (q s * p s) = q s * (f s + lam * w * bf * p s)
        rw [cyclicRing_left_distrib hω]
        congr 1
        rw [cyclicRing_mul_comm hω (lam * w * bf) (q s * p s),
            cyclicRing_mul_assoc hω (q s) (p s) (lam * w * bf),
            cyclicRing_mul_comm hω (p s) (lam * w * bf)]
      have hval : bf + (lam * w * bf) * g = c := by
        have hstep : bf + (lam * w * bf) * g = ((1 - lam * g) * w + lam * g * w) * bf := by
          rw [cyclicRing_right_distrib hω, hw, cyclicRing_one_mul hω]
          congr 1
          rw [cyclicRing_mul_assoc hω (lam * w) bf g, cyclicRing_mul_comm hω bf g,
              ← cyclicRing_mul_assoc hω (lam * w) g bf, cyclicRing_mul_assoc hω lam w g,
              cyclicRing_mul_comm hω w g, ← cyclicRing_mul_assoc hω lam g w]
        have h2' : ((1 - lam * g) * w + lam * g * w) * bf = w * bf := by
          have hsum1 : (1 - lam * g) * w + lam * g * w = w := by
            rw [← cyclicRing_right_distrib hω]
            have hc1 : (1 - lam * g) + lam * g = 1 := by
              apply CyclicRing.ext
              · change (1 - (lam * g).a₀) + (lam * g).a₀ = 1; exact OF.sub_add_cancel _ _
              · intro k; change (0 - (lam * g).coeff k) + (lam * g).coeff k = 0; exact OF.sub_add_cancel _ _
            rw [hc1, cyclicRing_one_mul hω]
          rw [hsum1]
        rw [hstep, h2']
      rw [hval] at h1
      exact (hasRiemannIntegral_congr hcongr).mp h1
    refine ⟨p t * c, ?_, ?_⟩
    · have h2 := hasRiemannIntegral_mul_left hω (p t) hqu
      exact (hasRiemannIntegral_congr (fun s _ _ => (cyclicRing_mul_assoc hω (p t) (q s) (uSol s)).symm)).mp h2
    · change (f t + lam * w * bf * p t) - lam * (p t * (w * bf)) = f t
      have hm : lam * (p t * (w * bf)) = lam * w * bf * p t := by
        rw [cyclicRing_mul_comm hω (p t) (w * bf), ← cyclicRing_mul_assoc hω lam (w * bf) (p t),
            ← cyclicRing_mul_assoc hω lam w bf]
      rw [hm]
      apply CyclicRing.ext
      · change ((f t).a₀ + (lam * w * bf * p t).a₀) - (lam * w * bf * p t).a₀ = (f t).a₀
        exact OF.add_sub_cancel _ _
      · intro k
        change ((f t).coeff k + (lam * w * bf * p t).coeff k) - (lam * w * bf * p t).coeff k = (f t).coeff k
        exact OF.add_sub_cancel _ _
  refine ⟨hsol, ?_⟩
  intro u hu ⟨c, hc⟩ t hat htb
  have hu_eq : ∀ s, a ≤ s → s ≤ b → u s = f s + lam * c * p s := by
    intro s has hsb
    rcases hu s has hsb with ⟨I, hI, heq⟩
    have hI2 : HasRiemannIntegral (fun r => (p s * q r) * u r) a b (p s * c) :=
      (hasRiemannIntegral_congr (fun r _ _ => (cyclicRing_mul_assoc hω (p s) (q r) (u r)).symm)).mp
        (hasRiemannIntegral_mul_left hω (p s) hc)
    have hIeq : I = p s * c := hasRiemannIntegral_unique hI hI2
    rw [hIeq] at heq
    have h' := congrArg (· + lam * (p s * c)) heq
    have hcancel : (u s - lam * (p s * c)) + lam * (p s * c) = u s := by
      apply CyclicRing.ext
      · change (u s).a₀ - (lam * (p s * c)).a₀ + (lam * (p s * c)).a₀ = (u s).a₀; exact OF.sub_add_cancel _ _
      · intro k; change (u s).coeff k - (lam * (p s * c)).coeff k + (lam * (p s * c)).coeff k = (u s).coeff k; exact OF.sub_add_cancel _ _
    rw [hcancel] at h'
    rw [h']
    congr 1
    rw [cyclicRing_mul_comm hω (p s) c, ← cyclicRing_mul_assoc hω lam c (p s)]
  have hc_eq : c = bf + (lam * c) * g := by
    have h1 : HasRiemannIntegral (fun s => q s * f s + (lam * c) * (q s * p s)) a b (bf + (lam * c) * g) :=
      hasRiemannIntegral_add hbf (hasRiemannIntegral_mul_left hω (lam * c) hg)
    have h2 : HasRiemannIntegral (fun s => q s * f s + (lam * c) * (q s * p s)) a b c := by
      refine (hasRiemannIntegral_congr (fun s has hsb => ?_)).mpr hc
      rw [hu_eq s has hsb, cyclicRing_left_distrib hω]
      congr 1
      rw [cyclicRing_mul_comm hω (lam * c) (q s * p s),
          cyclicRing_mul_assoc hω (q s) (p s) (lam * c),
          cyclicRing_mul_comm hω (p s) (lam * c)]
    exact hasRiemannIntegral_unique h2 h1
  have hc_sol : c = w * bf := by
    have h1 : (1 - lam * g) * c = bf := by
      have hsub : c - (lam * c) * g = bf := by
        have h1' : c - (lam * c) * g = (bf + (lam * c) * g) - (lam * c) * g := congrArg (· - (lam * c) * g) hc_eq
        rw [h1']
        apply CyclicRing.ext
        · change (bf.a₀ + ((lam * c) * g).a₀) - ((lam * c) * g).a₀ = bf.a₀; exact OF.add_sub_cancel _ _
        · intro k; change (bf.coeff k + ((lam * c) * g).coeff k) - ((lam * c) * g).coeff k = bf.coeff k; exact OF.add_sub_cancel _ _
      have hld : (1 - lam * g) * c = c - (lam * c) * g := by
        have h1' : (1 : CyclicRing F n) - lam * g = 1 + -(lam * g) := rfl
        have h2' : c - lam * c * g = c + -(lam * c * g) := rfl
        rw [h1', h2', cyclicRing_right_distrib hω, cyclicRing_one_mul hω, cyclicRing_neg_mul hω,
            cyclicRing_mul_assoc hω lam g c, cyclicRing_mul_comm hω g c, ← cyclicRing_mul_assoc hω lam c g]
      rw [hld]; exact hsub
    have h2 := congrArg (w * ·) h1
    rw [← cyclicRing_mul_assoc hω w (1 - lam * g) c, cyclicRing_mul_comm hω w (1 - lam * g),
        hw, cyclicRing_one_mul hω] at h2
    exact h2
  rw [hu_eq t hat htb, hc_sol]
  change f t + lam * (w * bf) * p t = f t + lam * w * bf * p t
  rw [← cyclicRing_mul_assoc hω lam w bf]

-- Canonical orthogonal idempotents e₀ = 1 - I_n and I_n = Φ⁻¹(0, 1, [1], (1,...,1))
def e0Idem [OrderedField F] (n : Nat) (ω : Cpx F) : CyclicRing F n :=
  invWedderburn ω ⟨1, 0, fun _ => 0, fun _ => 0⟩

def eInIdem [OrderedField F] (n : Nat) (ω : Cpx F) : CyclicRing F n :=
  invWedderburn ω ⟨0, 1, fun _ => 1, fun _ => 1⟩

theorem e0_mul_eIn [OrderedField F] {n : Nat} {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) :
    e0Idem n ω * eInIdem n ω = 0 := by
  rw [← invWedderburn_wedderburn hω (e0Idem n ω * eInIdem n ω), wedderburn_mul hω,
      e0Idem, eInIdem, wedderburn_invWedderburn hω, wedderburn_invWedderburn hω]
  have hz : (⟨1, 0, fun _ => 0, fun _ => 0⟩ : Wedderburn F n) * ⟨0, 1, fun _ => 1, fun _ => 1⟩ = 0 :=
    Wedderburn.ext (OF.mul_zero 1) (OF.zero_mul 1) (fun _ => OF.zero_mul 1) (fun _ => Cpx.zero_mul 1)
  rw [hz, ← wedderburn_zero ω, invWedderburn_wedderburn hω]

theorem eIn_mul_eIn [OrderedField F] {n : Nat} {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) :
    eInIdem n ω * eInIdem n ω = eInIdem n ω := by
  rw [← invWedderburn_wedderburn hω (eInIdem n ω * eInIdem n ω), wedderburn_mul hω,
      eInIdem, wedderburn_invWedderburn hω]
  congr 1
  exact Wedderburn.ext (OF.mul_zero 0) (OF.one_mul 1) (fun _ => OF.one_mul 1) (fun _ => Cpx.one_mul 1)

theorem eIn_ne_zero [OrderedField F] {n : Nat} {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) :
    eInIdem n ω ≠ 0 := by
  intro h
  have hw := congrArg (wedderburn ω) h
  rw [eInIdem, wedderburn_invWedderburn hω, wedderburn_zero] at hw
  have h1 := congrArg Wedderburn.r1 hw
  exact OrderedField.zero_ne_one h1.symm

-- Theorem: Zero-Divisor Partial Resonance (Breakdown of Classical Scalar Fredholm Dichotomy)
theorem fredholm2_partial_resonance_ge1 [CompleteOrderedField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω) :
    (∀ u : F → CyclicRing F n, ¬SolvesFredholm2 (eInIdem n ω) (fun _ _ => 1) (fun _ => eInIdem n ω) u 0 1) ∧
    (SolvesFredholm2 (eInIdem n ω) (fun _ _ => 1) (fun _ => e0Idem n ω) (fun _ => e0Idem n ω) 0 1 ∧
     SolvesFredholm2 (eInIdem n ω) (fun _ _ => 1) (fun _ => e0Idem n ω) (fun _ => e0Idem n ω + eInIdem n ω) 0 1 ∧
     e0Idem n ω + eInIdem n ω ≠ e0Idem n ω) ∧
    (∀ (f u : F → CyclicRing F n), SolvesFredholm2 (eInIdem n ω) (fun _ _ => 1) f u 0 1 →
      ∀ t, 0 ≤ t → t ≤ 1 → e0Idem n ω * u t = e0Idem n ω * f t) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- (1) Inconsistency for f ≡ I_n
    intro u hu
    rcases hu 0 (OF.le_refl 0) OF.zero_le_one with ⟨I₀, hI₀, _⟩
    have hI_const : ∀ t, 0 ≤ t → t ≤ 1 → u t = eInIdem n ω + eInIdem n ω * I₀ := by
      intro t ht0 ht1
      rcases hu t ht0 ht1 with ⟨I, hI, heq⟩
      have hIeq : I = I₀ := hasRiemannIntegral_unique hI hI₀
      rw [hIeq] at heq
      have h' := congrArg (· + eInIdem n ω * I₀) heq
      have hcancel : (u t - eInIdem n ω * I₀) + eInIdem n ω * I₀ = u t := by
        apply CyclicRing.ext
        · change (u t).a₀ - (eInIdem n ω * I₀).a₀ + (eInIdem n ω * I₀).a₀ = (u t).a₀; exact OF.sub_add_cancel _ _
        · intro k; change (u t).coeff k - (eInIdem n ω * I₀).coeff k + (eInIdem n ω * I₀).coeff k = (u t).coeff k; exact OF.sub_add_cancel _ _
      rw [hcancel] at h'; exact h'
    have hI_val : I₀ = eInIdem n ω + eInIdem n ω * I₀ := by
      have hc := hasRiemannIntegral_const OF.zero_le_one (eInIdem n ω + eInIdem n ω * I₀)
      rw [OF.sub_zero, CyclicRing.one_smul] at hc
      have h1u : HasRiemannIntegral (fun s => (1 : CyclicRing F n) * u s) 0 1 (eInIdem n ω + eInIdem n ω * I₀) :=
        (hasRiemannIntegral_congr (fun s hs0 hs1 => by rw [cyclicRing_one_mul hω, hI_const s hs0 hs1])).mpr hc
      exact hasRiemannIntegral_unique hI₀ h1u
    have hm := congrArg (eInIdem n ω * ·) hI_val
    rw [cyclicRing_left_distrib hω, eIn_mul_eIn hω, ← cyclicRing_mul_assoc hω, eIn_mul_eIn hω] at hm
    have hz : eInIdem n ω = 0 := by
      have h' := congrArg (· + -(eInIdem n ω * I₀)) hm
      rw [CyclicRing.add_neg_cancel, CyclicRing.add_assoc, CyclicRing.add_neg_cancel, CyclicRing.add_zero] at h'
      exact h'.symm
    exact eIn_ne_zero hω hz
  · -- (2a) u₁ ≡ e₀ solves for f ≡ e₀
    intro t _ _
    refine ⟨e0Idem n ω, ?_, ?_⟩
    · have hc := hasRiemannIntegral_const OF.zero_le_one (e0Idem n ω)
      rw [OF.sub_zero, CyclicRing.one_smul] at hc
      exact (hasRiemannIntegral_congr (fun _ _ _ => (cyclicRing_one_mul hω _).symm)).mp hc
    · rw [cyclicRing_mul_comm hω (eInIdem n ω) (e0Idem n ω), e0_mul_eIn hω]
      apply CyclicRing.ext
      · change (e0Idem n ω).a₀ - 0 = (e0Idem n ω).a₀; exact OF.sub_zero _
      · intro k; change (e0Idem n ω).coeff k - 0 = (e0Idem n ω).coeff k; exact OF.sub_zero _
  · -- (2b) u₂ ≡ e₀ + I_n also solves for f ≡ e₀
    intro t _ _
    refine ⟨e0Idem n ω + eInIdem n ω, ?_, ?_⟩
    · have hc := hasRiemannIntegral_const OF.zero_le_one (e0Idem n ω + eInIdem n ω)
      rw [OF.sub_zero, CyclicRing.one_smul] at hc
      exact (hasRiemannIntegral_congr (fun _ _ _ => (cyclicRing_one_mul hω _).symm)).mp hc
    · rw [cyclicRing_left_distrib hω, cyclicRing_mul_comm hω (eInIdem n ω) (e0Idem n ω),
          e0_mul_eIn hω, eIn_mul_eIn hω, CyclicRing.zero_add]
      apply CyclicRing.ext
      · change ((e0Idem n ω).a₀ + (eInIdem n ω).a₀) - (eInIdem n ω).a₀ = (e0Idem n ω).a₀; exact OF.add_sub_cancel _ _
      · intro k; change ((e0Idem n ω).coeff k + (eInIdem n ω).coeff k) - (eInIdem n ω).coeff k = (e0Idem n ω).coeff k; exact OF.add_sub_cancel _ _
  · -- (2c) e₀ + I_n ≠ e₀
    intro h
    have h' := congrArg (· + -(e0Idem n ω)) h
    rw [CyclicRing.add_comm (e0Idem n ω) (eInIdem n ω), CyclicRing.add_assoc, CyclicRing.add_neg_cancel,
        CyclicRing.add_zero] at h'
    exact eIn_ne_zero hω h'
  · -- (3) Complementary e₀-component is uniquely determined for ALL solutions
    intro f u hu t ht0 ht1
    rcases hu t ht0 ht1 with ⟨I, _, heq⟩
    have hm := congrArg (e0Idem n ω * ·) heq
    have hld : e0Idem n ω * (u t - eInIdem n ω * I) = e0Idem n ω * u t - (e0Idem n ω * eInIdem n ω) * I := by
      have h1' : u t - eInIdem n ω * I = u t + -(eInIdem n ω * I) := rfl
      have h2' : e0Idem n ω * u t - (e0Idem n ω * eInIdem n ω) * I = e0Idem n ω * u t + -((e0Idem n ω * eInIdem n ω) * I) := rfl
      rw [h1', h2', cyclicRing_left_distrib hω, cyclicRing_mul_neg hω, ← cyclicRing_mul_assoc hω]
    rw [hld, e0_mul_eIn hω, cyclicRing_zero_mul hω] at hm
    have hsub0 : e0Idem n ω * u t - 0 = e0Idem n ω * u t := by
      apply CyclicRing.ext
      · change (e0Idem n ω * u t).a₀ - 0 = (e0Idem n ω * u t).a₀; exact OF.sub_zero _
      · intro k; change (e0Idem n ω * u t).coeff k - 0 = (e0Idem n ω * u t).coeff k; exact OF.sub_zero _
    rw [hsub0] at hm; exact hm

-- Canonical complex-mode idempotent e₁ and skew-adjoint imaginary unit v₁ for n >= 3
def e1Mode [OrderedField F] {n : Nat} (hn : 3 ≤ n) (ω : Cpx F) : CyclicRing F n :=
  have hc : 0 < cpxDim n := by unfold cpxDim; omega
  invWedderburn ω ⟨0, 0, fun _ => 0, fun j => if j.val = 0 then 1 else 0⟩

def v1Mode [OrderedField F] {n : Nat} (hn : 3 ≤ n) (ω : Cpx F) : CyclicRing F n :=
  have hc : 0 < cpxDim n := by unfold cpxDim; omega
  invWedderburn ω ⟨0, 0, fun _ => 0, fun j => if j.val = 0 then ⟨0, 1⟩ else 0⟩

theorem v1Mode_ne_zero [OrderedField F] {n : Nat} (hn : 3 ≤ n) {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω) : v1Mode hn ω ≠ 0 := by
  intro h
  have hw := congrArg (wedderburn ω) h
  rw [v1Mode, wedderburn_invWedderburn hω, wedderburn_zero] at hw
  have hc : 0 < cpxDim n := by unfold cpxDim; omega
  have hj := congrArg (fun w : Wedderburn F n => (w.cpx ⟨0, hc⟩).im) hw
  simp only [↓reduceIte] at hj
  exact OrderedField.zero_ne_one hj.symm

theorem v1Mode_star [OrderedField F] {n : Nat} (hn : 3 ≤ n) {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω) : (v1Mode hn ω).star = -(v1Mode hn ω) := by
  rw [← invWedderburn_wedderburn hω (v1Mode hn ω).star,
      ← invWedderburn_wedderburn hω (-(v1Mode hn ω)),
      wedderburn_star hω, wedderburn_neg, v1Mode, wedderburn_invWedderburn hω]
  congr 1
  apply Wedderburn.ext
  · change (0 : F) = -0; exact OF.neg_zero.symm
  · change (0 : F) = -0; exact OF.neg_zero.symm
  · intro _; change (0 : F) = -0; exact OF.neg_zero.symm
  · intro j
    change Cpx.conj (if j.val = 0 then ⟨0, 1⟩ else 0) = -(if j.val = 0 then ⟨0, 1⟩ else 0)
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      apply Cpx.ext
      · change (0 : F) = -0; exact OF.neg_zero.symm
      · rfl
    · simp only [hj, ↓reduceIte]
      apply Cpx.ext
      · change (0 : F) = -0; exact OF.neg_zero.symm
      · change -(0 : F) = -0; rfl

-- Theorem: Sharp n <= 2 vs. n >= 3 Skew-Adjoint Fredholm Characteristic-Value Dichotomy
theorem fredholm2_no_skew_kernel_le2 [OrderedField F] {n : Nat} (hn : n ≤ 2)
    (k : CyclicRing F n) (hskew : k.star = -k) : k = 0 := by
  rw [CyclicRing.star_le2 hn] at hskew
  apply CyclicRing.ext
  · have ha : k.a₀ = -k.a₀ := congrArg CyclicRing.a₀ hskew
    have h2 : (1 + 1) * k.a₀ = 0 := by
      rw [OF.right_distrib, OF.one_mul]
      have h1 := congrArg (k.a₀ + ·) ha
      rw [OF.add_neg_cancel] at h1; exact h1
    rcases OF.mul_eq_zero h2 with h2z | hk0
    · exact absurd h2z (OF.ne_of_gt OF.two_pos)
    · exact hk0
  · intro j
    have ha : k.coeff j = -(k.coeff j) := congrArg (fun x => x.coeff j) hskew
    have h2 : (1 + 1) * k.coeff j = 0 := by
      rw [OF.right_distrib, OF.one_mul]
      have h1 := congrArg (k.coeff j + ·) ha
      rw [OF.add_neg_cancel] at h1; exact h1
    rcases OF.mul_eq_zero h2 with h2z | hk0
    · exact absurd h2z (OF.ne_of_gt OF.two_pos)
    · exact hk0

theorem fredholm2_skew_kernel_always_invertible_ge3 [CompleteOrderedField F] {n : Nat}
    (hn : 3 ≤ n) {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (mu : F) :
    v1Mode hn ω ≠ 0 ∧ (v1Mode hn ω).star = -(v1Mode hn ω) ∧
    IsUnit ((1 : CyclicRing F n) - CyclicRing.smul mu (v1Mode hn ω)) := by
  refine ⟨v1Mode_ne_zero hn hω, v1Mode_star hn hω, ?_⟩
  rw [isUnit_iff_wedderburn hω]
  rw [wedderburn_sub, wedderburn_one ω, wedderburn_smul, v1Mode, wedderburn_invWedderburn hω]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 : F) - mu * 0 ≠ 0; rw [OF.mul_zero, OF.sub_zero]; exact OrderedField.zero_ne_one.symm
  · change (1 : F) - mu * 0 ≠ 0; rw [OF.mul_zero, OF.sub_zero]; exact OrderedField.zero_ne_one.symm
  · intro _; change (1 : F) - mu * 0 ≠ 0; rw [OF.mul_zero, OF.sub_zero]; exact OrderedField.zero_ne_one.symm
  · intro j
    change (1 : Cpx F) - Cpx.smul mu (if j.val = 0 then ⟨0, 1⟩ else 0) ≠ 0
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      intro hzero
      have hre := congrArg Cpx.re hzero
      change (1 : F) - mu * 0 = 0 at hre
      rw [OF.mul_zero, OF.sub_zero] at hre
      exact OrderedField.zero_ne_one hre.symm
    · simp only [hj, ↓reduceIte]
      intro hzero
      have hre := congrArg Cpx.re hzero
      change (1 : F) - mu * 0 = 0 at hre
      rw [OF.mul_zero, OF.sub_zero] at hre
      exact OrderedField.zero_ne_one hre.symm

end FredholmEquations

-- ============================================================
-- Section 8: Linear Volterra Integral Equations of the Second Kind
--            (Wedderburn Decoupling, Unconditional Global Uniqueness,
--            Exact Exponential Resolvent, and n <= 2 vs n >= 3 Dichotomy)
-- ============================================================

section VolterraEquations

variable {F : Type}

-- Volterra Integral Equation of the Second Kind on [a, b]:
--   u(t) - λ ∫_a^t K(t, s) u(s) ds = f(t)
def SolvesVolterra2 [OrderedField F] {n : Nat}
    (lam : CyclicRing F n) (K : F → F → CyclicRing F n)
    (f u : F → CyclicRing F n) (a b : F) : Prop :=
  ∀ t, a ≤ t → t ≤ b →
    ∃ I : CyclicRing F n,
      HasRiemannIntegral (fun s => K t s * u s) a t I ∧ u t - lam * I = f t

def SolvesVolterra2W [OrderedField F] {n : Nat}
    (lam : Wedderburn F n) (K : F → F → Wedderburn F n)
    (f u : F → Wedderburn F n) (a b : F) : Prop :=
  ∀ t, a ≤ t → t ≤ b →
    ∃ I : Wedderburn F n,
      HasRiemannIntegralW (fun s => K t s * u s) a t I ∧ u t - lam * I = f t

-- Theorem: Exact Wedderburn-Fourier Decoupling of Volterra Equations of the Second Kind
theorem volterra2_iff_wedderburn [OrderedField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω)
    (lam : CyclicRing F n) (K : F → F → CyclicRing F n)
    (f u : F → CyclicRing F n) (a b : F) :
    SolvesVolterra2 lam K f u a b ↔
      SolvesVolterra2W (wedderburn ω lam) (fun t s => wedderburn ω (K t s))
        (fun t => wedderburn ω (f t)) (fun t => wedderburn ω (u t)) a b := by
  constructor
  · intro h t hat htb
    rcases h t hat htb with ⟨I, hI, heq⟩
    refine ⟨wedderburn ω I, ?_, ?_⟩
    · have h1 := (hasRiemannIntegral_iff_wedderburn hω).mp hI
      have hfun : (fun s => wedderburn ω (K t s * u s)) = (fun s => wedderburn ω (K t s) * wedderburn ω (u s)) :=
        funext (fun s => wedderburn_mul hω (K t s) (u s))
      rw [← hfun]; exact h1
    · rw [← wedderburn_mul hω, ← wedderburn_sub, heq]
  · intro h t hat htb
    rcases h t hat htb with ⟨IW, hIW, heq⟩
    let I := invWedderburn ω IW
    have hI_wed : wedderburn ω I = IW := wedderburn_invWedderburn hω IW
    refine ⟨I, ?_, ?_⟩
    · apply (hasRiemannIntegral_iff_wedderburn hω).mpr
      rw [hI_wed]
      have hfun : (fun s => wedderburn ω (K t s * u s)) = (fun s => wedderburn ω (K t s) * wedderburn ω (u s)) :=
        funext (fun s => wedderburn_mul hω (K t s) (u s))
      rw [hfun]; exact hIW
    · rw [← invWedderburn_wedderburn hω (u t - lam * I), ← invWedderburn_wedderburn hω (f t)]
      congr 1
      rw [wedderburn_sub, wedderburn_mul hω, hI_wed]; exact heq

-- Theorem: Unconditional Global Uniqueness for Volterra Integral Equations of the Second Kind
-- (NO smallness condition on ||λ|| * M * (b - a)!)
theorem volterra2_unique_global [CompleteOrderedField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω)
    {lam : CyclicRing F n} {K : F → F → CyclicRing F n} {f u₁ u₂ : F → CyclicRing F n}
    {a b M B : F} (hab : a ≤ b) (hM : 0 ≤ M)
    (hK : ∀ t s, a ≤ t → t ≤ b → a ≤ s → s ≤ t → CyclicRing.coeffNorm (K t s) ≤ M)
    (hbd : ∀ t, a ≤ t → t ≤ b → CyclicRing.coeffNorm (u₁ t - u₂ t) ≤ B)
    (hsplit : ∀ t c, a ≤ c → c ≤ t → t ≤ b →
      ∃ I₁ I₂ : CyclicRing F n,
        HasRiemannIntegral (fun s => K t s * (u₁ s - u₂ s)) a c I₁ ∧
        HasRiemannIntegral (fun s => K t s * (u₁ s - u₂ s)) c t I₂)
    (h1 : SolvesVolterra2 lam K f u₁ a b)
    (h2 : SolvesVolterra2 lam K f u₂ a b) :
    ∀ t, a ≤ t → t ≤ b → u₁ t = u₂ t := by
  -- Choose N large enough that C * (b - a) / N < 1 / 2 where C = ||lam|| * M + 1
  let C : F := CyclicRing.coeffNorm lam * M + 1
  have hC_pos : 0 < C := OF.lt_of_lt_of_le OF.zero_lt_one (by
    have hnn := OF.mul_nonneg (CyclicRing.coeffNorm_nonneg lam) hM
    have := OF.add_le_add_right hnn 1; rw [OF.zero_add] at this; exact this)
  obtain ⟨N0, hN0⟩ := archimedean_of_complete ((1 + 1) * C * (b - a))
  let N := N0 + 1
  have hN_pos : 0 < N := Nat.succ_pos N0
  let step := (b - a) / OF.ofNat N
  have hstep_nn : 0 ≤ step := OF.div_nonneg (OF.sub_nonneg.mpr hab) (OF.ofNat_pos hN_pos)
  have hq_lt : (CyclicRing.coeffNorm lam * M) * step < 1 := by
    have hN_gt : (1 + 1) * C * (b - a) < OF.ofNat N := by
      have hlt1 : (OF.ofNat N0 : F) < OF.ofNat N := by
        change (OF.ofNat N0 : F) < OF.ofNat N0 + 1
        have h := OF.add_lt_add_left OF.zero_lt_one (OF.ofNat N0 : F); rw [OF.add_zero] at h; exact h
      exact OF.lt_trans hN0 hlt1
    have hC_step : C * step < (1 : F) / (1 + 1) := by
      have h1' : C * (b - a) < OF.ofNat N / (1 + 1) := by
        rw [OF.div_eq_mul_inv]
        have h2' := OF.mul_lt_mul_of_pos_right hN_gt (OF.inv_pos OF.two_pos)
        have hl : (1 + 1) * C * (b - a) * OrderedField.inv (1 + 1) = C * (b - a) := by
          rw [OF.mul_assoc (1 + 1) C, OF.mul_comm (1 + 1), OF.mul_assoc (C * (b - a)),
              OF.mul_inv_cancel (1 + 1) (OF.ne_of_gt OF.two_pos), OF.mul_one]
        rw [hl] at h2'; exact h2'
      have h3' := OF.mul_lt_mul_of_pos_right h1' (OF.inv_pos (OF.ofNat_pos hN_pos))
      have hl : C * (b - a) * OrderedField.inv (OF.ofNat N) = C * step := by
        rw [OF.mul_assoc]; rfl
      have hr : OF.ofNat N / (1 + 1) * OrderedField.inv (OF.ofNat N) = (1 : F) / (1 + 1) := by
        change (OF.ofNat N * OrderedField.inv (1 + 1)) * OrderedField.inv (OF.ofNat N) = (1 : F) * OrderedField.inv (1 + 1)
        rw [OF.mul_comm (OF.ofNat N) (OrderedField.inv (1 + 1)), OF.mul_assoc,
            OF.mul_inv_cancel (OF.ofNat N) (OF.ofNat_ne_zero hN_pos), OF.mul_one, OF.one_mul]
      rw [hl, hr] at h3'; exact h3'
    have hle1 : (CyclicRing.coeffNorm lam * M) * step ≤ C * step :=
      OF.mul_le_mul_of_nonneg_right (by
        have := OF.add_le_add_left OF.zero_le_one (CyclicRing.coeffNorm lam * M); rw [OF.add_zero] at this; exact this) hstep_nn
    exact OF.lt_of_le_of_lt hle1 (OF.lt_trans hC_step (OF.half_lt_self OF.zero_lt_one))
  -- Stepping induction on k ≤ N: u₁ = u₂ on [a, a + k * step]
  have hind : ∀ k : Nat, k ≤ N → ∀ t, a ≤ t → t ≤ a + OF.ofNat k * step → u₁ t = u₂ t := by
    intro k hk
    induction k with
    | zero =>
      intro t hat hta
      change t ≤ a + (0 : F) * step at hta
      rw [OF.zero_mul, OF.add_zero] at hta
      have heq : t = a := OF.le_antisymm hta hat
      rw [heq]
      rcases h1 a (OF.le_refl a) hab with ⟨I₁, hI₁, heq1⟩
      rcases h2 a (OF.le_refl a) hab with ⟨I₂, hI₂, heq2⟩
      have hI₁z : I₁ = 0 := by
        have hnb := hasRiemannIntegral_norm_le (M := CyclicRing.coeffNorm (K a a * u₁ a))
          (CyclicRing.coeffNorm_nonneg _)
          (fun s hs1 hs2 => by rw [OF.le_antisymm hs2 hs1]; exact OF.le_refl _) hI₁
        rw [OF.sub_self, OF.mul_zero] at hnb
        exact CyclicRing.coeffNorm_eq_zero.mp (OF.le_antisymm hnb (CyclicRing.coeffNorm_nonneg _))
      have hI₂z : I₂ = 0 := by
        have hnb := hasRiemannIntegral_norm_le (M := CyclicRing.coeffNorm (K a a * u₂ a))
          (CyclicRing.coeffNorm_nonneg _)
          (fun s hs1 hs2 => by rw [OF.le_antisymm hs2 hs1]; exact OF.le_refl _) hI₂
        rw [OF.sub_self, OF.mul_zero] at hnb
        exact CyclicRing.coeffNorm_eq_zero.mp (OF.le_antisymm hnb (CyclicRing.coeffNorm_nonneg _))
      rw [hI₁z, cyclicRing_mul_zero hω] at heq1
      rw [hI₂z, cyclicRing_mul_zero hω] at heq2
      have hsub0 : ∀ x : CyclicRing F n, x - 0 = x := fun x => by
        apply CyclicRing.ext
        · change x.a₀ - 0 = x.a₀; exact OF.sub_zero _
        · intro j; change x.coeff j - 0 = x.coeff j; exact OF.sub_zero _
      rw [hsub0] at heq1 heq2
      rw [heq1, heq2]
    | succ r ihr =>
      have hr_le : r ≤ N := Nat.le_of_succ_le hk
      have ih := ihr hr_le
      let c := a + OF.ofNat r * step
      let d := a + OF.ofNat (r + 1) * step
      have hdc : d - c = step := by
        change (a + (OF.ofNat r + 1) * step) - (a + OF.ofNat r * step) = step
        rw [OF.right_distrib, OF.one_mul, ← OF.add_assoc, OF.add_comm (a + OF.ofNat r * step), OF.add_sub_cancel]
      have hac : a ≤ c := by
        have hnn := OF.mul_nonneg (OF.ofNat_nonneg r) hstep_nn
        have := OF.add_le_add_left hnn a; rw [OF.add_zero] at this; exact this
      have hcd : c ≤ d := OF.sub_nonneg.mp (by rw [hdc]; exact hstep_nn)
      have hdb : d ≤ b := by
        have hleN : (OF.ofNat (r + 1) : F) ≤ OF.ofNat N := by
          have haux : ∀ p q : Nat, p ≤ q → (OF.ofNat p : F) ≤ OF.ofNat q := by
            intro p q hpq
            induction hpq with
            | refl => exact OF.le_refl _
            | @step m _ ihq =>
              exact OF.le_trans ihq (by
                change (OF.ofNat m : F) ≤ OF.ofNat m + 1
                have := OF.add_le_add_left OF.zero_le_one (OF.ofNat m : F); rw [OF.add_zero] at this; exact this)
          exact haux (r + 1) N hk
        have h1' := OF.add_le_add_left (OF.mul_le_mul_of_nonneg_right hleN hstep_nn) a
        have hNstep : a + OF.ofNat N * step = b := by
          change a + OF.ofNat N * ((b - a) / OF.ofNat N) = b
          rw [OF.mul_comm (OF.ofNat N), OF.div_mul_cancel (b - a) (OF.ofNat N) (OF.ofNat_ne_zero hN_pos),
              OF.add_comm, OF.sub_add_cancel]
        rw [hNstep] at h1'; exact h1'
      -- Now show u₁ = u₂ on [c, d] via supremum contraction
      let S_set : F → Prop := fun y => ∃ t, c ≤ t ∧ t ≤ d ∧ y = CyclicRing.coeffNorm (u₁ t - u₂ t)
      have hne : ∃ y, S_set y := ⟨CyclicRing.coeffNorm (u₁ c - u₂ c), ⟨c, OF.le_refl c, hcd, rfl⟩⟩
      have hbdd : ∃ U, ∀ y, S_set y → y ≤ U :=
        ⟨B, fun y ⟨t, hct, htd, hy⟩ => by rw [hy]; exact hbd t (OF.le_trans hac hct) (OF.le_trans htd hdb)⟩
      obtain ⟨S, hS_ub, hS_lub⟩ := CompleteOrderedField.exists_lub S_set hne hbdd
      have hS_nn : 0 ≤ S := OF.le_trans (CyclicRing.coeffNorm_nonneg _) (hS_ub _ ⟨c, OF.le_refl c, hcd, rfl⟩)
      have hS_le : S ≤ ((CyclicRing.coeffNorm lam * M) * step) * S := by
        apply hS_lub
        intro y ⟨t, hct, htd, hy⟩
        rw [hy]
        have hat : a ≤ t := OF.le_trans hac hct
        have htb : t ≤ b := OF.le_trans htd hdb
        rcases h1 t hat htb with ⟨I₁, hI₁, heq1⟩
        rcases h2 t hat htb with ⟨I₂, hI₂, heq2⟩
        have hdiff_eq : u₁ t - u₂ t = lam * (I₁ - I₂) := by
          have hsub1 : u₁ t = f t + lam * I₁ := by
            have h' := congrArg (· + lam * I₁) heq1
            have hcancel : (u₁ t - lam * I₁) + lam * I₁ = u₁ t := by
              apply CyclicRing.ext
              · change (u₁ t).a₀ - (lam * I₁).a₀ + (lam * I₁).a₀ = (u₁ t).a₀; exact OF.sub_add_cancel _ _
              · intro j; change (u₁ t).coeff j - (lam * I₁).coeff j + (lam * I₁).coeff j = (u₁ t).coeff j; exact OF.sub_add_cancel _ _
            rw [hcancel] at h'; exact h'
          have hsub2 : u₂ t = f t + lam * I₂ := by
            have h' := congrArg (· + lam * I₂) heq2
            have hcancel : (u₂ t - lam * I₂) + lam * I₂ = u₂ t := by
              apply CyclicRing.ext
              · change (u₂ t).a₀ - (lam * I₂).a₀ + (lam * I₂).a₀ = (u₂ t).a₀; exact OF.sub_add_cancel _ _
              · intro j; change (u₂ t).coeff j - (lam * I₂).coeff j + (lam * I₂).coeff j = (u₂ t).coeff j; exact OF.sub_add_cancel _ _
            rw [hcancel] at h'; exact h'
          rw [hsub1, hsub2]
          have hld : lam * (I₁ - I₂) = lam * I₁ - lam * I₂ := by
            have h1' : I₁ - I₂ = I₁ + -I₂ := rfl
            have h2' : lam * I₁ - lam * I₂ = lam * I₁ + -(lam * I₂) := rfl
            rw [h1', h2', cyclicRing_left_distrib hω, cyclicRing_mul_neg hω]
          rw [hld]
          apply CyclicRing.ext
          · change ((f t).a₀ + (lam * I₁).a₀) - ((f t).a₀ + (lam * I₂).a₀) = (lam * I₁).a₀ - (lam * I₂).a₀
            simp only [OF.sub_eq_add_neg, OF.neg_add]
            rw [OF.add_assoc (f t).a₀, ← OF.add_assoc (lam * I₁).a₀ (-(f t).a₀),
                OF.add_comm (lam * I₁).a₀ (-(f t).a₀), OF.add_assoc (-(f t).a₀),
                ← OF.add_assoc (f t).a₀ (-(f t).a₀), OF.add_neg_cancel, OF.zero_add]
          · intro j
            change ((f t).coeff j + (lam * I₁).coeff j) - ((f t).coeff j + (lam * I₂).coeff j) = (lam * I₁).coeff j - (lam * I₂).coeff j
            simp only [OF.sub_eq_add_neg, OF.neg_add]
            rw [OF.add_assoc ((f t).coeff j), ← OF.add_assoc ((lam * I₁).coeff j) (-((f t).coeff j)),
                OF.add_comm ((lam * I₁).coeff j) (-((f t).coeff j)), OF.add_assoc (-((f t).coeff j)),
                ← OF.add_assoc ((f t).coeff j) (-((f t).coeff j)), OF.add_neg_cancel, OF.zero_add]
        have hI_diff : HasRiemannIntegral (fun s => K t s * (u₁ s - u₂ s)) a t (I₁ - I₂) := by
          have hsub := hasRiemannIntegral_sub hI₁ hI₂
          exact (hasRiemannIntegral_congr (fun s _ _ => by
            have h1' : u₁ s - u₂ s = u₁ s + -(u₂ s) := rfl
            have h2' : K t s * u₁ s - K t s * u₂ s = K t s * u₁ s + -(K t s * u₂ s) := rfl
            rw [h1', h2', cyclicRing_left_distrib hω, cyclicRing_mul_neg hω])).mp hsub
        rcases hsplit t c hac hct htb with ⟨J₁, J₂, hJ₁, hJ₂⟩
        have hJ₁_zero : J₁ = 0 := by
          have hz : HasRiemannIntegral (fun s => K t s * (u₁ s - u₂ s)) a c 0 :=
            (hasRiemannIntegral_congr (fun s has hsc => by
              rw [ih s has hsc, CyclicRing.sub_self, cyclicRing_mul_zero hω])).mpr (hasRiemannIntegral_zero hac)
          exact hasRiemannIntegral_unique hJ₁ hz
        have hI_eq_J2 : I₁ - I₂ = J₂ := by
          have hsp := hasRiemannIntegral_split hJ₁ hJ₂ hI_diff
          rw [hJ₁_zero, CyclicRing.zero_add] at hsp; exact hsp
        have hJ2_bd : CyclicRing.coeffNorm J₂ ≤ (M * S) * (t - c) := by
          apply hasRiemannIntegral_norm_le (OF.mul_nonneg hM hS_nn) _ hJ₂
          intro s hcs hst
          have hmul := coeffNorm_mul_le (K t s) (u₁ s - u₂ s)
          have hKs := hK t s hat htb (OF.le_trans hac hcs) hst
          have hus := hS_ub _ ⟨s, hcs, OF.le_trans hst htd, rfl⟩
          exact OF.le_trans hmul (OF.le_trans (OF.mul_le_mul_of_nonneg_right hKs (CyclicRing.coeffNorm_nonneg _))
            (OF.mul_le_mul_of_nonneg_left hus hM))
        have htc_le : t - c ≤ step := by
          rw [← hdc]; exact OF.add_le_add_right htd (-c)
        have hJ2_bd2 : CyclicRing.coeffNorm (I₁ - I₂) ≤ (M * S) * step := by
          rw [hI_eq_J2]
          exact OF.le_trans hJ2_bd (OF.mul_le_mul_of_nonneg_left htc_le (OF.mul_nonneg hM hS_nn))
        rw [hdiff_eq]
        have hmul_lam := coeffNorm_mul_le lam (I₁ - I₂)
        have hstep' := OF.mul_le_mul_of_nonneg_left hJ2_bd2 (CyclicRing.coeffNorm_nonneg lam)
        have hrhs : CyclicRing.coeffNorm lam * (M * S * step) = CyclicRing.coeffNorm lam * M * step * S := by
          rw [← OF.mul_assoc (CyclicRing.coeffNorm lam) (M * S) step,
              ← OF.mul_assoc (CyclicRing.coeffNorm lam) M S,
              OF.mul_assoc (CyclicRing.coeffNorm lam * M) S step,
              OF.mul_comm S step, ← OF.mul_assoc (CyclicRing.coeffNorm lam * M)]
        rw [hrhs] at hstep'
        exact OF.le_trans hmul_lam hstep'
      have hS0 : S = 0 := by
        apply OF.le_antisymm _ hS_nn
        apply OF.le_of_not_gt; intro hS_pos
        have hlt := OF.mul_lt_mul_of_pos_right hq_lt hS_pos
        rw [OF.one_mul] at hlt
        exact OF.not_le_of_gt hlt hS_le
      intro t hat htd
      rcases OF.le_total t c with htc | hct
      · exact ih t hat htc
      · have hnorm0 : CyclicRing.coeffNorm (u₁ t - u₂ t) = 0 := by
          apply OF.le_antisymm _ (CyclicRing.coeffNorm_nonneg _)
          rw [← hS0]; exact hS_ub _ ⟨t, hct, htd, rfl⟩
        have hdiff0 := CyclicRing.coeffNorm_eq_zero.mp hnorm0
        apply CyclicRing.ext
        · have ha := congrArg CyclicRing.a₀ hdiff0
          change (u₁ t).a₀ - (u₂ t).a₀ = 0 at ha
          have h3 := congrArg (· + (u₂ t).a₀) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3
        · intro j
          have ha := congrArg (fun x => x.coeff j) hdiff0
          change (u₁ t).coeff j - (u₂ t).coeff j = 0 at ha
          have h3 := congrArg (· + (u₂ t).coeff j) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3
  intro t hat htb
  have hNstep : a + OF.ofNat N * step = b := by
    change a + OF.ofNat N * ((b - a) / OF.ofNat N) = b
    rw [OF.mul_comm (OF.ofNat N), OF.div_mul_cancel (b - a) (OF.ofNat N) (OF.ofNat_ne_zero hN_pos),
        OF.add_comm, OF.sub_add_cancel]
  exact hind N (Nat.le_refl N) t hat (by rw [hNstep]; exact htb)

-- Theorem: Exact Closed-Form Exponential Resolvent for Constant-Kernel Volterra Equation
-- u(t) - λ ∫_a^t u(s) ds = c  <==>  u(t) = exp_A((t - a) λ) * c
open Classical in
theorem volterra2_const_kernel_resolvent [RealExpTrigField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω) (lam c : CyclicRing F n) {a b : F} (_hab : a ≤ b) :
    let uSol : F → CyclicRing F n := fun t => cexpA ω (CyclicRing.smul (t - a) lam) * c
    SolvesVolterra2 lam (fun _ _ => 1) (fun _ => c) uSol a b := by
  intro uSol t hat htb
  -- Wait: if lam is arbitrary (possibly a zero divisor!), we compute ∫_a^t uSol(s) ds directly!
  -- Actually, G(t) = exp_A((t - a) λ) * c satisfies G'(t) = λ * uSol(t),
  -- so we want HasRiemannIntegral uSol a t I with lam * I = uSol t - c!
  -- Wait: how do we get I when lam is not a unit? On each Wedderburn component w:
  -- if w_lam = 0, uSol_w(t) = c_w (constant), so I_w = (t - a) * c_w!
  -- if w_lam ≠ 0, I_w = w_lam⁻¹ * (exp(w_lam * (t - a)) - 1) * c_w!
  -- Let's construct G(t) = Φ⁻¹(G_w(t)) whose derivative is uSol(t) and G(a) = 0!
  let GW : F → Wedderburn F n := fun s =>
    let wl := wedderburn ω lam
    let wc := wedderburn ω c
    { r0 := if wl.r0 = 0 then (s - a) * wc.r0 else (OF.rexp ((s - a) * wl.r0) - 1) / wl.r0 * wc.r0
      r1 := if wl.r1 = 0 then (s - a) * wc.r1 else (OF.rexp ((s - a) * wl.r1) - 1) / wl.r1 * wc.r1
      rHalf := fun i => if wl.rHalf i = 0 then (s - a) * wc.rHalf i
                        else (OF.rexp ((s - a) * wl.rHalf i) - 1) / wl.rHalf i * wc.rHalf i
      cpx := fun j => if wl.cpx j = 0 then Cpx.smul (s - a) (wc.cpx j)
                      else (Cpx.cexp (Cpx.smul (s - a) (wl.cpx j)) - 1) * Cpx.inv (wl.cpx j) * wc.cpx j }
  let G : F → CyclicRing F n := fun s => invWedderburn ω (GW s)
  have hG_deriv : ∀ s, HasCurveDerivAt G (uSol s) s := by
    intro s
    rw [hasCurveDerivAt_iff_wedderburn hω, hasWedDerivAt_iff_comp]
    have hGw : ∀ u, wedderburn ω (G u) = GW u := fun u => wedderburn_invWedderburn hω _
    simp only [hGw]
    rw [wedderburn_mul hω, wedderburn_cexpA hω, wedderburn_smul]
    -- Helper for real scalar antiderivative
    have hreal_anti : ∀ (r k : F),
        OF.HasScalarDerivAt
          (fun u => if r = 0 then (u - a) * k else (OF.rexp ((u - a) * r) - 1) / r * k)
          (OF.rexp ((s - a) * r) * k) s := by
      intro r k
      by_cases hr : r = 0
      · simp only [hr, ↓reduceIte, OF.mul_zero, OF.rexp_zero, OF.one_mul]
        have hlin : OF.HasScalarDerivAt (fun u => u - a) 1 s := by
          have h1 := OF.hasScalarDerivAt_sub (OF.hasScalarDerivAt_id s) (OF.hasScalarDerivAt_const a s)
          rw [OF.sub_zero] at h1; exact h1
        have h2 := OF.hasScalarDerivAt_mul hlin (OF.hasScalarDerivAt_const k s)
        rw [OF.one_mul, OF.mul_zero, OF.add_zero] at h2; exact h2
      · simp only [hr, ↓reduceIte]
        have hlin : OF.HasScalarDerivAt (fun u => (u - a) * r) r s := by
          have h1 := OF.hasScalarDerivAt_sub (OF.hasScalarDerivAt_id s) (OF.hasScalarDerivAt_const a s)
          rw [OF.sub_zero] at h1
          have h2 := OF.hasScalarDerivAt_mul h1 (OF.hasScalarDerivAt_const r s)
          rw [OF.one_mul, OF.mul_zero, OF.add_zero] at h2; exact h2
        have hexp := hasScalarDerivAt_comp (f := OF.rexp) (g := fun u => (u - a) * r)
          (OF.rexp_deriv ((s - a) * r)) hlin
        have hsub := OF.hasScalarDerivAt_sub hexp (OF.hasScalarDerivAt_const 1 s)
        rw [OF.sub_zero] at hsub
        have hdiv := OF.hasScalarDerivAt_mul hsub (OF.hasScalarDerivAt_const (OrderedField.inv r) s)
        rw [OF.mul_zero, OF.add_zero, OF.mul_assoc, OF.mul_inv_cancel r hr, OF.mul_one] at hdiv
        have hmul := OF.hasScalarDerivAt_mul hdiv (OF.hasScalarDerivAt_const k s)
        rw [OF.mul_zero, OF.add_zero] at hmul; exact hmul
    refine ⟨hreal_anti _ _, hreal_anti _ _, fun i => hreal_anti _ _, fun j => ?_⟩
    -- Complex component antiderivative
    let z := (wedderburn ω lam).cpx j
    let k := (wedderburn ω c).cpx j
    change Cpx.HasCpxDerivAt
      (fun u => if z = 0 then Cpx.smul (u - a) k
                else (Cpx.cexp (Cpx.smul (u - a) z) - 1) * Cpx.inv z * k)
      (Cpx.cexp (Cpx.smul (s - a) z) * k) s
    by_cases hz : z = 0
    · simp only [hz, ↓reduceIte]
      have hsm0 : Cpx.smul (s - a) (0 : Cpx F) = 0 := by
        apply Cpx.ext <;> exact OF.mul_zero _
      rw [hsm0, Cpx.cexp_zero, Cpx.one_mul]
      have hlin : OF.HasScalarDerivAt (fun u => u - a) 1 s := by
        have h1 := OF.hasScalarDerivAt_sub (OF.hasScalarDerivAt_id s) (OF.hasScalarDerivAt_const a s)
        rw [OF.sub_zero] at h1; exact h1
      rw [Cpx.hasCpxDerivAt_iff_comp]
      constructor
      · have h2 := OF.hasScalarDerivAt_mul hlin (OF.hasScalarDerivAt_const k.re s)
        rw [OF.one_mul, OF.mul_zero, OF.add_zero] at h2; exact h2
      · have h2 := OF.hasScalarDerivAt_mul hlin (OF.hasScalarDerivAt_const k.im s)
        rw [OF.one_mul, OF.mul_zero, OF.add_zero] at h2; exact h2
    · simp only [hz, ↓reduceIte]
      have hlin : Cpx.HasCpxDerivAt (fun u => Cpx.smul (u - a) z) z s := by
        have h1 := OF.hasScalarDerivAt_sub (OF.hasScalarDerivAt_id s) (OF.hasScalarDerivAt_const a s)
        rw [OF.sub_zero] at h1
        rw [Cpx.hasCpxDerivAt_iff_comp]
        constructor
        · have h2 := OF.hasScalarDerivAt_mul h1 (OF.hasScalarDerivAt_const z.re s)
          rw [OF.one_mul, OF.mul_zero, OF.add_zero] at h2; exact h2
        · have h2 := OF.hasScalarDerivAt_mul h1 (OF.hasScalarDerivAt_const z.im s)
          rw [OF.one_mul, OF.mul_zero, OF.add_zero] at h2; exact h2
      have hexp := cexp_comp_deriv hlin
      have hsub : Cpx.HasCpxDerivAt (fun u => Cpx.cexp (Cpx.smul (u - a) z) - 1)
          (z * Cpx.cexp (Cpx.smul (s - a) z)) s := by
        have h1 := hasCpxDerivAt_add hexp (hasCpxDerivAt_neg (hasCpxDerivAt_const (1 : Cpx F) s))
        have hz0 : -(0 : Cpx F) = 0 := by apply Cpx.ext <;> exact OF.neg_zero
        rw [hz0, Cpx.add_zero] at h1; exact h1
      have hmul1 := hasCpxDerivAt_mul hsub (hasCpxDerivAt_const (Cpx.inv z) s)
      rw [Cpx.mul_zero, Cpx.add_zero, Cpx.mul_comm z, Cpx.mul_assoc, Cpx.mul_inv_cancel hz, Cpx.mul_one] at hmul1
      have hmul2 := hasCpxDerivAt_mul hmul1 (hasCpxDerivAt_const k s)
      rw [Cpx.mul_zero, Cpx.add_zero] at hmul2; exact hmul2
  -- Show uSol is Lipschitz on [a, t] (since its derivative lam * uSol is bounded on [a, t])
  have huSol_deriv : ∀ s, HasCurveDerivAt uSol (lam * uSol s) s := by
    intro s
    have hlin : HasCurveDerivAt (fun u => CyclicRing.smul (u - a) lam) lam s := by
      have hid := OF.hasScalarDerivAt_sub (OF.hasScalarDerivAt_id s) (OF.hasScalarDerivAt_const a s)
      rw [OF.sub_zero] at hid
      have h := hasCurveDerivAt_smul_const hω lam hid
      rw [CyclicRing.one_smul] at h; exact h
    have hexp := cexpA_comp_deriv hω hlin
    have hmul := hasCurveDerivAt_mul_const hω c hexp
    rw [cyclicRing_mul_assoc hω] at hmul; exact hmul
  obtain ⟨Mexp, hMexp_nn, hMexp⟩ := cexpA_line_bounded hω lam 0 (t - a)
  let Mder := CyclicRing.coeffNorm lam * (Mexp * CyclicRing.coeffNorm c)
  have hMder_nn : 0 ≤ Mder :=
    OF.mul_nonneg (CyclicRing.coeffNorm_nonneg _) (OF.mul_nonneg hMexp_nn (CyclicRing.coeffNorm_nonneg _))
  have hder_bd : ∀ s, a ≤ s → s ≤ t → CyclicRing.coeffNorm (lam * uSol s) ≤ Mder := by
    intro s has hst
    have h1 := coeffNorm_mul_le lam (uSol s)
    have h2 := coeffNorm_mul_le (cexpA ω (CyclicRing.smul (s - a) lam)) c
    have h3 := hMexp (s - a) (OF.sub_nonneg.mpr has) (OF.add_le_add_right hst (-a))
    exact OF.le_trans h1 (OF.mul_le_mul_of_nonneg_left
      (OF.le_trans h2 (OF.mul_le_mul_of_nonneg_right h3 (CyclicRing.coeffNorm_nonneg c)))
      (CyclicRing.coeffNorm_nonneg lam))
  have hlip := curve_lipschitz_of_deriv_bound hMder_nn (fun s _ _ => huSol_deriv s) hder_bd
  have hL_nn : 0 ≤ (1 + OF.ofNat n) * Mder := OF.mul_nonneg (OF.le_of_lt (OF.lt_of_lt_of_le OF.zero_lt_one (by
    have := OF.add_le_add_left (OF.ofNat_nonneg n) (1 : F); rw [OF.add_zero] at this; exact this))) hMder_nn
  have hint_u : HasRiemannIntegral uSol a t (G t - G a) :=
    ftc_riemann_of_unif_deriv hat (fun s _ _ => hG_deriv s) (unif_cont_of_lipschitz hL_nn hlip)
  have hGa : G a = 0 := by
    rw [← invWedderburn_wedderburn hω (G a), ← invWedderburn_wedderburn hω 0, wedderburn_zero]
    congr 1
    change wedderburn ω (invWedderburn ω (GW a)) = 0
    rw [wedderburn_invWedderburn hω]
    have hrz : ∀ r k : F, (if r = 0 then (a - a) * k else (OF.rexp ((a - a) * r) - 1) / r * k) = 0 := by
      intro r k; rw [OF.sub_self, OF.zero_mul, OF.zero_mul, OF.rexp_zero, OF.sub_self]
      split
      · rfl
      · rw [OF.div_eq_mul_inv, OF.zero_mul, OF.zero_mul]
    apply Wedderburn.ext (hrz _ _) (hrz _ _) (fun _ => hrz _ _)
    intro j; dsimp only [GW]
    rw [OF.sub_self]
    split
    · apply Cpx.ext <;> exact OF.zero_mul _
    · have hsm0 : Cpx.smul (0 : F) ((wedderburn ω lam).cpx j) = 0 := by apply Cpx.ext <;> exact OF.zero_mul _
      have hsub1 : (1 : Cpx F) - 1 = 0 := by apply Cpx.ext <;> exact OF.sub_self _
      rw [hsm0, Cpx.cexp_zero, hsub1, Cpx.zero_mul, Cpx.zero_mul]; rfl
  have hlamG : lam * (G t - G a) = uSol t - c := by
    rw [hGa]
    have hsub0 : G t - 0 = G t := by
      apply CyclicRing.ext
      · change (G t).a₀ - 0 = (G t).a₀; exact OF.sub_zero _
      · intro k; change (G t).coeff k - 0 = (G t).coeff k; exact OF.sub_zero _
    rw [hsub0]
    rw [← invWedderburn_wedderburn hω (lam * G t), ← invWedderburn_wedderburn hω (uSol t - c)]
    congr 1
    rw [wedderburn_mul hω, wedderburn_sub, wedderburn_mul hω, wedderburn_cexpA hω, wedderburn_smul]
    change wedderburn ω lam * wedderburn ω (invWedderburn ω (GW t)) = _
    rw [wedderburn_invWedderburn hω]
    have hrm : ∀ r k : F,
        r * (if r = 0 then (t - a) * k else (OF.rexp ((t - a) * r) - 1) / r * k) =
        OF.rexp ((t - a) * r) * k - k := by
      intro r k
      by_cases hr : r = 0
      · subst hr; simp only [↓reduceIte, OF.zero_mul, OF.mul_zero, OF.rexp_zero, OF.one_mul, OF.sub_self]
      · simp only [hr, ↓reduceIte]
        rw [← OF.mul_assoc, OF.mul_comm r, OF.div_mul_cancel _ r hr, OF.sub_mul, OF.one_mul]
    apply Wedderburn.ext (hrm _ _) (hrm _ _) (fun _ => hrm _ _)
    intro j; dsimp only [GW]
    let z := (wedderburn ω lam).cpx j
    let k := (wedderburn ω c).cpx j
    change z * (if z = 0 then Cpx.smul (t - a) k else (Cpx.cexp (Cpx.smul (t - a) z) - 1) * Cpx.inv z * k) =
           Cpx.cexp (Cpx.smul (t - a) z) * k - k
    by_cases hz : z = 0
    · simp only [hz, ↓reduceIte, Cpx.zero_mul]
      have hsm0 : Cpx.smul (t - a) (0 : Cpx F) = 0 := by apply Cpx.ext <;> exact OF.mul_zero _
      have hsubk : k - k = 0 := by apply Cpx.ext <;> exact OF.sub_self _
      rw [hsm0, Cpx.cexp_zero, Cpx.one_mul, hsubk]
    · simp only [hz, ↓reduceIte]
      have hsubm : (Cpx.cexp (Cpx.smul (t - a) z) - 1) * k = Cpx.cexp (Cpx.smul (t - a) z) * k - k := by
        have h1' : Cpx.cexp (Cpx.smul (t - a) z) - 1 = Cpx.cexp (Cpx.smul (t - a) z) + -(1 : Cpx F) := rfl
        have h2' : Cpx.cexp (Cpx.smul (t - a) z) * k - k = Cpx.cexp (Cpx.smul (t - a) z) * k + -k := rfl
        rw [h1', h2', Cpx.right_distrib, Cpx.neg_mul, Cpx.one_mul]
      rw [Cpx.mul_comm z, Cpx.mul_assoc ((Cpx.cexp (Cpx.smul (t - a) z) - 1) * Cpx.inv z) k z,
          Cpx.mul_comm k z, ← Cpx.mul_assoc ((Cpx.cexp (Cpx.smul (t - a) z) - 1) * Cpx.inv z) z k,
          Cpx.mul_assoc (Cpx.cexp (Cpx.smul (t - a) z) - 1) (Cpx.inv z) z, Cpx.inv_mul_cancel hz,
          Cpx.mul_one, hsubm]
  refine ⟨G t - G a, ?_, ?_⟩
  · exact (hasRiemannIntegral_congr (fun s _ _ => (cyclicRing_one_mul hω (uSol s)).symm)).mp hint_u
  · rw [hlamG]
    apply CyclicRing.ext
    · change (uSol t).a₀ - ((uSol t).a₀ - c.a₀) = c.a₀
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      rw [← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]
    · intro k
      change (uSol t).coeff k - ((uSol t).coeff k - c.coeff k) = c.coeff k
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      rw [← OF.add_assoc, OF.add_neg_cancel, OF.zero_add]

-- Theorem: Exact Non-Homogeneous Constant-Kernel Volterra Resolvent
-- For u(t) - λ ∫_a^t u(s) ds = f(t), if H'(t) = exp_A(-t λ) * f(t) and uSol(t) = f(t) + λ exp_A(t λ) (H(t) - H(a))
-- is uniformly continuous on [a, b], then uSol solves the Volterra equation on [a, b]!
theorem volterra2_nonhomog_resolvent [RealExpTrigField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω) (lam : CyclicRing F n) {f H : F → CyclicRing F n} {a b : F}
    (hH : ∀ t, a ≤ t → t ≤ b → HasCurveDerivAt H (cexpA ω (-(CyclicRing.smul t lam)) * f t) t)
    (hunif : ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
      ∀ s t, a ≤ s → s ≤ b → a ≤ t → t ≤ b → OF.abs (s - t) < δ →
        CyclicRing.coeffNorm ((f s + lam * (cexpA ω (CyclicRing.smul s lam) * (H s - H a))) -
                              (f t + lam * (cexpA ω (CyclicRing.smul t lam) * (H t - H a)))) ≤ ε) :
    let uSol : F → CyclicRing F n := fun t => f t + lam * (cexpA ω (CyclicRing.smul t lam) * (H t - H a))
    SolvesVolterra2 lam (fun _ _ => 1) f uSol a b := by
  intro uSol t hat htb
  let G : F → CyclicRing F n := fun s => cexpA ω (CyclicRing.smul s lam) * (H s - H a)
  have hG_deriv : ∀ s, a ≤ s → s ≤ t → HasCurveDerivAt G (uSol s) s := by
    intro s has hst
    have hsb : s ≤ b := OF.le_trans hst htb
    have hexp := cexpA_line_deriv hω lam s
    have hHsub : HasCurveDerivAt (fun u => H u - H a) (cexpA ω (-(CyclicRing.smul s lam)) * f s) s := by
      have h1 := hasCurveDerivAt_sub hω (hH s has hsb) (hasCurveDerivAt_const hω (H a) s)
      have hsub0 : cexpA ω (-(CyclicRing.smul s lam)) * f s - 0 = cexpA ω (-(CyclicRing.smul s lam)) * f s := by
        apply CyclicRing.ext
        · change (cexpA ω (-(CyclicRing.smul s lam)) * f s).a₀ - 0 = _; exact OF.sub_zero _
        · intro k; change (cexpA ω (-(CyclicRing.smul s lam)) * f s).coeff k - 0 = _; exact OF.sub_zero _
      rw [hsub0] at h1; exact h1
    have hp := hasCurveDerivAt_mul hω hexp hHsub
    have hsimp : (lam * cexpA ω (CyclicRing.smul s lam)) * (H s - H a) +
        cexpA ω (CyclicRing.smul s lam) * (cexpA ω (-(CyclicRing.smul s lam)) * f s) = uSol s := by
      rw [cyclicRing_mul_assoc hω lam, ← cyclicRing_mul_assoc hω (cexpA ω (CyclicRing.smul s lam)),
          cexpA_mul_neg hω, cyclicRing_one_mul hω, CyclicRing.add_comm]
    rw [hsimp] at hp; exact hp
  have hGa : G a = 0 := by
    change cexpA ω (CyclicRing.smul a lam) * (H a - H a) = 0
    rw [CyclicRing.sub_self, cyclicRing_mul_zero hω]
  have hint_u : HasRiemannIntegral uSol a t (G t) := by
    have h1 := ftc_riemann_of_unif_deriv hat hG_deriv (fun ε hε => by
      rcases hunif ε hε with ⟨δ, hδ, hδu⟩
      exact ⟨δ, hδ, fun s₁ s₂ hs₁a hs₁t hs₂a hs₂t hlt =>
        hδu s₁ s₂ hs₁a (OF.le_trans hs₁t htb) hs₂a (OF.le_trans hs₂t htb) hlt⟩)
    rw [hGa] at h1
    have hsub0 : G t - 0 = G t := by
      apply CyclicRing.ext
      · change (G t).a₀ - 0 = (G t).a₀; exact OF.sub_zero _
      · intro k; change (G t).coeff k - 0 = (G t).coeff k; exact OF.sub_zero _
    rw [hsub0] at h1; exact h1
  refine ⟨G t, ?_, ?_⟩
  · exact (hasRiemannIntegral_congr (fun s _ _ => (cyclicRing_one_mul hω (uSol s)).symm)).mp hint_u
  · change (f t + lam * G t) - lam * G t = f t
    apply CyclicRing.ext
    · change ((f t).a₀ + (lam * G t).a₀) - (lam * G t).a₀ = (f t).a₀; exact OF.add_sub_cancel _ _
    · intro k; change ((f t).coeff k + (lam * G t).coeff k) - (lam * G t).coeff k = (f t).coeff k; exact OF.add_sub_cancel _ _

-- Sharp n <= 2 vs. n >= 3 Oscillatory Volterra Resolvent Dichotomy
theorem volterra2_no_periodic_le2 [RealExpTrigField F] {n : Nat} (hn : n ≤ 2)
    {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (lam c : CyclicRing F n) {T : F} (hT : 0 < T)
    (hper : cexpA ω (CyclicRing.smul T lam) * c = c) :
    ∀ t : F, cexpA ω (CyclicRing.smul t lam) * c = c := by
  have hcpx0 : cpxDim n = 0 := by unfold cpxDim; omega
  have hreal_per : ∀ (r k : F), OF.rexp (T * r) * k = k → ∀ t : F, OF.rexp (t * r) * k = k := by
    intro r k hpk t
    by_cases hk : k = 0
    · subst hk; rw [OF.mul_zero]
    · have hexp1 : OF.rexp (T * r) = 1 := by
        have h1 := congrArg (· * OrderedField.inv k) hpk
        rw [OF.mul_assoc, OF.mul_inv_cancel k hk, OF.mul_one] at h1; exact h1
      have hTr0 : T * r = 0 := by
        by_cases h0 : T * r = 0
        · exact h0
        · rcases OF.le_total 0 (T * r) with hle | hle
          · have hlt := OF.rexp_strict_mono ((OF.lt_iff 0 (T * r)).mpr ⟨hle, fun h' => h0 h'.symm⟩)
            rw [OF.rexp_zero, hexp1] at hlt; exact absurd hlt (lt_irrefl_of 1)
          · have hlt := OF.rexp_strict_mono ((OF.lt_iff (T * r) 0).mpr ⟨hle, h0⟩)
            rw [OF.rexp_zero, hexp1] at hlt; exact absurd hlt (lt_irrefl_of 1)
      rcases OF.mul_eq_zero hTr0 with hTz | hr0
      · exact absurd hTz (OF.ne_of_gt hT)
      · rw [hr0, OF.mul_zero, OF.rexp_zero, OF.one_mul]
  intro t
  have hw_eq : wedderburn ω (cexpA ω (CyclicRing.smul t lam) * c) = wedderburn ω c := by
    have hwper := congrArg (wedderburn ω) hper
    rw [wedderburn_mul hω, wedderburn_cexpA hω, wedderburn_smul] at hwper
    rw [wedderburn_mul hω, wedderburn_cexpA hω, wedderburn_smul]
    apply Wedderburn.ext
    · exact hreal_per _ _ (congrArg Wedderburn.r0 hwper) t
    · exact hreal_per _ _ (congrArg Wedderburn.r1 hwper) t
    · intro i; exact hreal_per _ _ (congrArg (fun w : Wedderburn F n => w.rHalf i) hwper) t
    · intro j; exact absurd j.isLt (by omega)
  rw [← invWedderburn_wedderburn hω (cexpA ω (CyclicRing.smul t lam) * c), hw_eq, invWedderburn_wedderburn hω]

theorem volterra2_exists_periodic_ge3 [RealExpTrigField F] {n : Nat} (hn : 3 ≤ n)
    {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) :
    let uOsc : F → CyclicRing F n := fun t =>
      CyclicRing.smul (OF.rcos t) (e1Mode hn ω) + CyclicRing.smul (OF.rsin t) (v1Mode hn ω)
    (∀ b : F, 0 ≤ b → SolvesVolterra2 (v1Mode hn ω) (fun _ _ => 1) (fun _ => e1Mode hn ω) uOsc 0 b) ∧
    (∀ t : F, uOsc (t + (1 + 1) * OF.rpi) = uOsc t) ∧
    uOsc OF.rpi ≠ uOsc 0 := by
  intro uOsc
  -- First show uOsc(t) = exp_A(t * v1Mode) * e1Mode
  have hu_eq : ∀ t : F, uOsc t = cexpA ω (CyclicRing.smul (t - 0) (v1Mode hn ω)) * e1Mode hn ω := by
    intro t
    rw [OF.sub_zero]
    rw [← invWedderburn_wedderburn hω (uOsc t),
        ← invWedderburn_wedderburn hω (cexpA ω (CyclicRing.smul t (v1Mode hn ω)) * e1Mode hn ω)]
    congr 1
    rw [wedderburn_add, wedderburn_smul, wedderburn_smul, wedderburn_mul hω,
        wedderburn_cexpA hω, wedderburn_smul, e1Mode, v1Mode,
        wedderburn_invWedderburn hω, wedderburn_invWedderburn hω]
    apply Wedderburn.ext
    · change OF.rcos t * 0 + OF.rsin t * 0 = OF.rexp (t * 0) * 0
      rw [OF.mul_zero, OF.mul_zero, OF.mul_zero, OF.add_zero]
    · change OF.rcos t * 0 + OF.rsin t * 0 = OF.rexp (t * 0) * 0
      rw [OF.mul_zero, OF.mul_zero, OF.mul_zero, OF.add_zero]
    · intro _
      change OF.rcos t * 0 + OF.rsin t * 0 = OF.rexp (t * 0) * 0
      rw [OF.mul_zero, OF.mul_zero, OF.mul_zero, OF.add_zero]
    · intro j
      change Cpx.smul (OF.rcos t) (if j.val = 0 then (1 : Cpx F) else 0) +
             Cpx.smul (OF.rsin t) (if j.val = 0 then ⟨0, 1⟩ else 0) =
             Cpx.cexp (Cpx.smul t (if j.val = 0 then ⟨0, 1⟩ else 0)) * (if j.val = 0 then 1 else 0)
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte]
        apply Cpx.ext
        · change OF.rcos t * 1 + OF.rsin t * 0 = (OF.rexp (t * 0) * OF.rcos (t * 1)) * 1 - (OF.rexp (t * 0) * OF.rsin (t * 1)) * 0
          rw [OF.mul_one, OF.mul_zero, OF.add_zero, OF.mul_zero, OF.rexp_zero, OF.one_mul, OF.mul_one, OF.mul_one, OF.mul_zero, OF.sub_zero]
        · change OF.rcos t * 0 + OF.rsin t * 1 = (OF.rexp (t * 0) * OF.rcos (t * 1)) * 0 + (OF.rexp (t * 0) * OF.rsin (t * 1)) * 1
          rw [OF.mul_zero, OF.mul_one, OF.zero_add, OF.mul_zero, OF.mul_zero, OF.rexp_zero, OF.one_mul, OF.mul_one, OF.mul_one, OF.zero_add]
      · simp only [hj, ↓reduceIte]
        have hzero_l : Cpx.smul (OF.rcos t) (0 : Cpx F) + Cpx.smul (OF.rsin t) 0 = 0 := by
          apply Cpx.ext <;> (change _ * 0 + _ * 0 = 0; rw [OF.mul_zero, OF.mul_zero, OF.add_zero])
        rw [hzero_l, Cpx.mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    have hsol := volterra2_const_kernel_resolvent hω (v1Mode hn ω) (e1Mode hn ω) hb
    intro t ht0 htb
    rcases hsol t ht0 htb with ⟨I, hI, heq⟩
    refine ⟨I, ?_, ?_⟩
    · exact (hasRiemannIntegral_congr (fun s _ _ => by rw [hu_eq s])).mp hI
    · rw [hu_eq t]; exact heq
  · intro t
    change CyclicRing.smul (OF.rcos (t + (1 + 1) * OF.rpi)) (e1Mode hn ω) +
           CyclicRing.smul (OF.rsin (t + (1 + 1) * OF.rpi)) (v1Mode hn ω) =
           CyclicRing.smul (OF.rcos t) (e1Mode hn ω) + CyclicRing.smul (OF.rsin t) (v1Mode hn ω)
    rw [OF.rcos_add, OF.rsin_add, OF.rcos_two_pi, OF.rsin_two_pi,
        OF.mul_one, OF.mul_zero, OF.sub_zero, OF.mul_one, OF.mul_zero, OF.add_zero]
  · intro h
    have hw := congrArg (wedderburn ω) h
    have hc : 0 < cpxDim n := by unfold cpxDim; omega
    have hre := congrArg (fun w : Wedderburn F n => (w.cpx ⟨0, hc⟩).re) hw
    simp only [uOsc, wedderburn_add, wedderburn_smul, e1Mode, v1Mode, wedderburn_invWedderburn hω] at hre
    change OF.rcos OF.rpi * 1 + OF.rsin OF.rpi * 0 = OF.rcos 0 * 1 + OF.rsin 0 * 0 at hre
    rw [OF.rcos_pi, OF.rsin_pi, OF.rcos_zero, OF.rsin_zero, OF.mul_one, OF.mul_zero, OF.mul_one, OF.add_zero, OF.add_zero] at hre
    have h2 : (1 + 1 : F) = 0 := by
      have h1 := congrArg (· + 1) hre
      rw [OF.neg_add_cancel] at h1; exact h1.symm
    exact OF.ne_of_gt OF.two_pos h2

end VolterraEquations

-- ============================================================
-- Section 9: Volterra Integral Equations of the First Kind
--            & Zero-Divisor Ill-Posedness
-- ============================================================

section VolterraFirstKind

variable {F : Type}

-- Volterra Integral Equation of the First Kind on [a, b]:
--   ∫_a^t K(t, s) u(s) ds = f(t)
def SolvesVolterra1 [OrderedField F] {n : Nat}
    (K : F → F → CyclicRing F n) (f u : F → CyclicRing F n) (a b : F) : Prop :=
  ∀ t, a ≤ t → t ≤ b → HasRiemannIntegral (fun s => K t s * u s) a t (f t)

-- Theorem: Compatibility obstruction f(a) ≠ 0 => NO solution to any Volterra 1st-kind equation
theorem volterra1_inconsistent_of_init_ne_zero [CompleteOrderedField F] {n : Nat}
    {K : F → F → CyclicRing F n} {f : F → CyclicRing F n} {a b : F}
    (hab : a ≤ b) (hfa : f a ≠ 0) :
    ∀ u : F → CyclicRing F n, ¬SolvesVolterra1 K f u a b := by
  intro u hu
  have h0 := hu a (OF.le_refl a) hab
  have hbd := hasRiemannIntegral_norm_le (M := CyclicRing.coeffNorm (K a a * u a))
    (CyclicRing.coeffNorm_nonneg _)
    (fun s hs1 hs2 => by rw [OF.le_antisymm hs2 hs1]; exact OF.le_refl _) h0
  rw [OF.sub_self, OF.mul_zero] at hbd
  exact hfa (CyclicRing.coeffNorm_eq_zero.mp (OF.le_antisymm hbd (CyclicRing.coeffNorm_nonneg _)))

-- Theorem: Unit-Kernel Exact Inversion for Constant-Kernel Volterra Equation of the First Kind
theorem volterra1_unit_kernel_sol [CompleteOrderedField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω) {c cinv : CyclicRing F n} (hinv : c * cinv = 1)
    {f g : F → CyclicRing F n} {a b : F} (hfa : f a = 0)
    (hf : ∀ t, a ≤ t → t ≤ b → HasCurveDerivAt f (g t) t)
    (hunif : ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
      ∀ s t, a ≤ s → s ≤ b → a ≤ t → t ≤ b → OF.abs (s - t) < δ →
        CyclicRing.coeffNorm (g s - g t) ≤ ε) :
    SolvesVolterra1 (fun _ _ => c) f (fun t => cinv * g t) a b := by
  intro t hat htb
  have hftc := ftc_riemann_of_unif_deriv hat
    (fun s has hst => hf s has (OF.le_trans hst htb))
    (fun ε hε => by
      rcases hunif ε hε with ⟨δ, hδ, hδu⟩
      exact ⟨δ, hδ, fun s₁ s₂ hs₁a hs₁t hs₂a hs₂t hlt =>
        hδu s₁ s₂ hs₁a (OF.le_trans hs₁t htb) hs₂a (OF.le_trans hs₂t htb) hlt⟩)
  rw [hfa] at hftc
  have hsub0 : f t - 0 = f t := by
    apply CyclicRing.ext
    · change (f t).a₀ - 0 = (f t).a₀; exact OF.sub_zero _
    · intro k; change (f t).coeff k - 0 = (f t).coeff k; exact OF.sub_zero _
  rw [hsub0] at hftc
  exact (hasRiemannIntegral_congr (fun s _ _ => by
    rw [← cyclicRing_mul_assoc hω, hinv, cyclicRing_one_mul hω])).mpr hftc

-- Theorem: Zero-Divisor Ill-Posedness of Volterra Equations of the First Kind (for ALL n >= 1)
-- Even when f(0) = 0 and f is smooth, a nonzero zero-divisor kernel K = e₀ causes:
--   (1) Inconsistency for f(t) = t * I_n,
--   (2) Non-uniqueness for f(t) = 0 (distinct constant solutions u₁ = 0 and u₂ = I_n).
theorem volterra1_zd_illposed_ge1 [CompleteOrderedField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω) :
    (∀ u : F → CyclicRing F n,
      ¬SolvesVolterra1 (fun _ _ => e0Idem n ω) (fun t => CyclicRing.smul t (eInIdem n ω)) u 0 1) ∧
    (SolvesVolterra1 (fun _ _ => e0Idem n ω) (fun _ => 0) (fun _ => 0) 0 1 ∧
     SolvesVolterra1 (fun _ _ => e0Idem n ω) (fun _ => 0) (fun _ => eInIdem n ω) 0 1 ∧
     eInIdem n ω ≠ 0) := by
  refine ⟨?_, ?_, ?_, eIn_ne_zero hω⟩
  · intro u hu
    have h1 := hu 1 OF.zero_le_one (OF.le_refl 1)
    dsimp only at h1
    rw [CyclicRing.one_smul] at h1
    have hmul := hasRiemannIntegral_mul_left hω (eInIdem n ω) h1
    rw [eIn_mul_eIn hω] at hmul
    have hz : HasRiemannIntegral (fun s => eInIdem n ω * (e0Idem n ω * u s)) 0 1 0 :=
      (hasRiemannIntegral_congr (fun s _ _ => by
        rw [← cyclicRing_mul_assoc hω, cyclicRing_mul_comm hω (eInIdem n ω) (e0Idem n ω),
            e0_mul_eIn hω, cyclicRing_zero_mul hω])).mpr (hasRiemannIntegral_zero OF.zero_le_one)
    exact eIn_ne_zero hω (hasRiemannIntegral_unique hmul hz)
  · intro t ht0 _
    exact (hasRiemannIntegral_congr (fun _ _ _ => (cyclicRing_mul_zero hω _).symm)).mp
      (hasRiemannIntegral_zero ht0)
  · intro t ht0 _
    exact (hasRiemannIntegral_congr (fun _ _ _ => (e0_mul_eIn hω).symm)).mp
      (hasRiemannIntegral_zero ht0)

end VolterraFirstKind

-- ============================================================
-- Section 10: Involution-Coupled (*-Linear) Volterra Integral Equations
--             Sharp n <= 2 vs. n >= 3 Saddle-Point Dichotomy
-- ============================================================

section InvolutionVolterra

variable {F : Type}

-- Involution-coupled Volterra equation: u(t) = c + ∫_0^t u(s)* ds
def SolvesStarVolterra [OrderedField F] {n : Nat}
    (c : CyclicRing F n) (u : F → CyclicRing F n) (b : F) : Prop :=
  ∀ t, 0 ≤ t → t ≤ b → HasRiemannIntegral (fun s => (u s).star) 0 t (u t - c)

-- Theorem: For n <= 2, u(t) = exp(t) * c solves u(t) = c + ∫_0^t u(s)* ds
-- (indistinguishable from ordinary linear Volterra u(t) = c + ∫_0^t u(s) ds)
theorem star_volterra_le2 [RealExpTrigField F] {n : Nat} (hn : n ≤ 2)
    {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) (c : CyclicRing F n) {b : F} (_hb : 0 ≤ b) :
    let uSol : F → CyclicRing F n := fun t => CyclicRing.smul (OF.rexp t) c
    SolvesStarVolterra c uSol b := by
  intro uSol t ht0 _
  have hG_deriv : ∀ s, HasCurveDerivAt uSol (uSol s) s := by
    intro s
    exact hasCurveDerivAt_smul_const hω c (OF.rexp_deriv s)
  have hbd : ∀ s, 0 ≤ s → s ≤ t → CyclicRing.coeffNorm (uSol s) ≤ OF.rexp t * CyclicRing.coeffNorm c := by
    intro s _ hst
    rw [CyclicRing.coeffNorm_smul, OF.abs_of_nonneg (OF.le_of_lt (OF.rexp_pos s))]
    have hexp_le : OF.rexp s ≤ OF.rexp t := by
      by_cases heq : s = t
      · rw [heq]; exact OF.le_refl _
      · exact OF.le_of_lt (OF.rexp_strict_mono ((OF.lt_iff s t).mpr ⟨hst, heq⟩))
    exact OF.mul_le_mul_of_nonneg_right hexp_le (CyclicRing.coeffNorm_nonneg c)
  have hM_nn : 0 ≤ OF.rexp t * CyclicRing.coeffNorm c :=
    OF.mul_nonneg (OF.le_of_lt (OF.rexp_pos t)) (CyclicRing.coeffNorm_nonneg c)
  have hlip := curve_lipschitz_of_deriv_bound hM_nn (fun s _ _ => hG_deriv s) hbd
  have hL_nn : 0 ≤ (1 + OF.ofNat n) * (OF.rexp t * CyclicRing.coeffNorm c) :=
    OF.mul_nonneg (OF.le_of_lt (OF.lt_of_lt_of_le OF.zero_lt_one (by
      have := OF.add_le_add_left (OF.ofNat_nonneg n) (1 : F); rw [OF.add_zero] at this; exact this))) hM_nn
  have hftc := ftc_riemann_of_unif_deriv ht0 (fun s _ _ => hG_deriv s) (unif_cont_of_lipschitz hL_nn hlip)
  have hu0 : uSol 0 = c := by change CyclicRing.smul (OF.rexp 0) c = c; rw [OF.rexp_zero, CyclicRing.one_smul]
  rw [hu0] at hftc
  exact (hasRiemannIntegral_congr (fun s _ _ => (CyclicRing.star_le2 hn (uSol s)).symm)).mp hftc

-- Theorem: For EVERY n >= 3, u(t) = exp(-t) * v₁ solves u(t) = v₁ + ∫_0^t u(s)* ds
-- (strictly decaying saddle solution, distinct from exp(t) * v₁ for every t ≠ 0!)
theorem star_volterra_ge3_saddle [RealExpTrigField F] {n : Nat} (hn : 3 ≤ n)
    {ω : Cpx F} (hω : Cpx.PrimRoot F n ω) {b : F} (_hb : 0 ≤ b) :
    let uSad : F → CyclicRing F n := fun t => CyclicRing.smul (OF.rexp (-t)) (v1Mode hn ω)
    SolvesStarVolterra (v1Mode hn ω) uSad b ∧
    (∀ t : F, t ≠ 0 → uSad t ≠ CyclicRing.smul (OF.rexp t) (v1Mode hn ω)) := by
  intro uSad
  refine ⟨?_, ?_⟩
  · intro t ht0 _
    have hstar_eq : ∀ s, (uSad s).star = -(uSad s) := by
      intro s
      have h1 : (CyclicRing.smul (OF.rexp (-s)) (v1Mode hn ω)).star =
                CyclicRing.smul (OF.rexp (-s)) (v1Mode hn ω).star := by
        apply CyclicRing.ext
        · rfl
        · intro _; rfl
      rw [h1, v1Mode_star hn hω]
      apply CyclicRing.ext
      · change OF.rexp (-s) * -(v1Mode hn ω).a₀ = -(OF.rexp (-s) * (v1Mode hn ω).a₀); exact OF.mul_neg _ _
      · intro k; change OF.rexp (-s) * -(v1Mode hn ω).coeff k = -(OF.rexp (-s) * (v1Mode hn ω).coeff k); exact OF.mul_neg _ _
    have hG_deriv : ∀ s, HasCurveDerivAt uSad (-(uSad s)) s := by
      intro s
      have hneg : OF.HasScalarDerivAt (fun u => -u) (-1) s := by
        have h1 := OF.hasScalarDerivAt_sub (OF.hasScalarDerivAt_const 0 s) (OF.hasScalarDerivAt_id s)
        have hf : (fun u => (0 : F) - u) = (fun u => -u) := funext (fun u => OF.zero_add (-u))
        have hsub0 : (0 : F) - 1 = -1 := OF.zero_add (-1)
        rw [hf, hsub0] at h1; exact h1
      have hexp := hasScalarDerivAt_comp (OF.rexp_deriv (-s)) hneg
      rw [OF.mul_neg, OF.mul_one] at hexp
      have hsm := hasCurveDerivAt_smul_const hω (v1Mode hn ω) hexp
      have hneg_sm : CyclicRing.smul (-OF.rexp (-s)) (v1Mode hn ω) = -(uSad s) := by
        apply CyclicRing.ext
        · change -OF.rexp (-s) * (v1Mode hn ω).a₀ = -(OF.rexp (-s) * (v1Mode hn ω).a₀); exact OF.neg_mul _ _
        · intro k; change -OF.rexp (-s) * (v1Mode hn ω).coeff k = -(OF.rexp (-s) * (v1Mode hn ω).coeff k); exact OF.neg_mul _ _
      rw [hneg_sm] at hsm; exact hsm
    have hbd : ∀ s, 0 ≤ s → s ≤ t → CyclicRing.coeffNorm (-(uSad s)) ≤ CyclicRing.coeffNorm (v1Mode hn ω) := by
      intro s hs0 _
      rw [CyclicRing.coeffNorm_neg, CyclicRing.coeffNorm_smul, OF.abs_of_nonneg (OF.le_of_lt (OF.rexp_pos (-s)))]
      have hexp_le1 : OF.rexp (-s) ≤ 1 := by
        rw [← OF.rexp_zero]
        by_cases h0 : s = 0
        · rw [h0, OF.neg_zero]; exact OF.le_refl _
        · have hneg_lt : -s < 0 := neg_lt_zero_of_pos ((OF.lt_iff 0 s).mpr ⟨hs0, fun h' => h0 h'.symm⟩)
          exact OF.le_of_lt (OF.rexp_strict_mono hneg_lt)
      have h1 := OF.mul_le_mul_of_nonneg_right hexp_le1 (CyclicRing.coeffNorm_nonneg (v1Mode hn ω))
      rw [OF.one_mul] at h1; exact h1
    have hG2_deriv : ∀ s, HasCurveDerivAt (fun u => -(uSad u)) (uSad s) s := by
      intro s
      have h1 := hasCurveDerivAt_neg hω (hG_deriv s)
      have hnn : -(-(uSad s)) = uSad s := by
        apply CyclicRing.ext
        · exact OF.neg_neg _
        · intro _; exact OF.neg_neg _
      rw [hnn] at h1; exact h1
    have hbd2 : ∀ s, 0 ≤ s → s ≤ t → CyclicRing.coeffNorm (uSad s) ≤ CyclicRing.coeffNorm (v1Mode hn ω) := by
      intro s hs0 hst
      have h1 := hbd s hs0 hst; rw [CyclicRing.coeffNorm_neg] at h1; exact h1
    have hlip := curve_lipschitz_of_deriv_bound (CyclicRing.coeffNorm_nonneg (v1Mode hn ω))
      (fun s _ _ => hG2_deriv s) hbd2
    have hL_nn : 0 ≤ (1 + OF.ofNat n) * CyclicRing.coeffNorm (v1Mode hn ω) :=
      OF.mul_nonneg (OF.le_of_lt (OF.lt_of_lt_of_le OF.zero_lt_one (by
        have := OF.add_le_add_left (OF.ofNat_nonneg n) (1 : F); rw [OF.add_zero] at this; exact this)))
        (CyclicRing.coeffNorm_nonneg _)
    have hftc := ftc_riemann_of_unif_deriv ht0 (fun s _ _ => hG_deriv s) (unif_cont_of_lipschitz hL_nn hlip)
    have hu0 : uSad 0 = v1Mode hn ω := by
      change CyclicRing.smul (OF.rexp (-0)) (v1Mode hn ω) = v1Mode hn ω
      rw [OF.neg_zero, OF.rexp_zero, CyclicRing.one_smul]
    rw [hu0] at hftc
    exact (hasRiemannIntegral_congr (fun s _ _ => (hstar_eq s).symm)).mp hftc
  · intro t ht0 heq
    have hw := congrArg (wedderburn ω) heq
    have hc : 0 < cpxDim n := by unfold cpxDim; omega
    have him := congrArg (fun w : Wedderburn F n => (w.cpx ⟨0, hc⟩).im) hw
    simp only [uSad, wedderburn_smul, v1Mode, wedderburn_invWedderburn hω] at him
    change OF.rexp (-t) * 1 = OF.rexp t * 1 at him
    rw [OF.mul_one, OF.mul_one] at him
    rcases OF.le_total 0 t with hle | hle
    · have ht_pos : 0 < t := (OF.lt_iff 0 t).mpr ⟨hle, fun h' => ht0 h'.symm⟩
      have hlt := OF.rexp_strict_mono (OF.lt_trans (neg_lt_zero_of_pos ht_pos) ht_pos)
      rw [him] at hlt; exact lt_irrefl_of _ hlt
    · have ht_neg : t < 0 := (OF.lt_iff t 0).mpr ⟨hle, ht0⟩
      have hlt := OF.rexp_strict_mono (OF.lt_trans ht_neg (neg_pos_of_neg ht_neg))
      rw [← him] at hlt; exact lt_irrefl_of _ hlt

end InvolutionVolterra

-- ============================================================
-- Section 11: Nonlinear Hammerstein Integral Equations over F_n(I)
--             (Fredholm Contraction Uniqueness & Global Volterra Uniqueness)
-- ============================================================

section HammersteinEquations

variable {F : Type}

-- Nonlinear Fredholm-Hammerstein: u(t) = f(t) + ∫_a^b K(t, s) G(s, u(s)) ds
def SolvesFredholmHammerstein [OrderedField F] {n : Nat}
    (K : F → F → CyclicRing F n) (G : F → CyclicRing F n → CyclicRing F n)
    (f u : F → CyclicRing F n) (a b : F) : Prop :=
  ∀ t, a ≤ t → t ≤ b → HasRiemannIntegral (fun s => K t s * G s (u s)) a b (u t - f t)

-- Nonlinear Volterra-Hammerstein: u(t) = f(t) + ∫_a^t K(t, s) G(s, u(s)) ds
def SolvesVolterraHammerstein [OrderedField F] {n : Nat}
    (K : F → F → CyclicRing F n) (G : F → CyclicRing F n → CyclicRing F n)
    (f u : F → CyclicRing F n) (a b : F) : Prop :=
  ∀ t, a ≤ t → t ≤ b → HasRiemannIntegral (fun s => K t s * G s (u s)) a t (u t - f t)

-- Theorem: Contraction Uniqueness for Nonlinear Fredholm-Hammerstein Integral Equations
theorem fredholm_hammerstein_unique [CompleteOrderedField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω)
    {K : F → F → CyclicRing F n} {G : F → CyclicRing F n → CyclicRing F n}
    {f u₁ u₂ : F → CyclicRing F n} {a b M L B : F}
    (hab : a ≤ b) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hK : ∀ t s, a ≤ t → t ≤ b → a ≤ s → s ≤ b → CyclicRing.coeffNorm (K t s) ≤ M)
    (hG : ∀ s x y, a ≤ s → s ≤ b → CyclicRing.coeffNorm (G s x - G s y) ≤ L * CyclicRing.coeffNorm (x - y))
    (hq : M * L * (b - a) < 1)
    (hbd : ∀ t, a ≤ t → t ≤ b → CyclicRing.coeffNorm (u₁ t - u₂ t) ≤ B)
    (h1 : SolvesFredholmHammerstein K G f u₁ a b)
    (h2 : SolvesFredholmHammerstein K G f u₂ a b) :
    ∀ t, a ≤ t → t ≤ b → u₁ t = u₂ t := by
  let S_set : F → Prop := fun y => ∃ t, a ≤ t ∧ t ≤ b ∧ y = CyclicRing.coeffNorm (u₁ t - u₂ t)
  have hne : ∃ y, S_set y := ⟨CyclicRing.coeffNorm (u₁ a - u₂ a), ⟨a, OF.le_refl a, hab, rfl⟩⟩
  have hbdd : ∃ U, ∀ y, S_set y → y ≤ U := ⟨B, fun y ⟨t, hat, htb, hy⟩ => by rw [hy]; exact hbd t hat htb⟩
  obtain ⟨S, hS_ub, hS_lub⟩ := CompleteOrderedField.exists_lub S_set hne hbdd
  have hS_nn : 0 ≤ S := OF.le_trans (CyclicRing.coeffNorm_nonneg _) (hS_ub _ ⟨a, OF.le_refl a, hab, rfl⟩)
  have hS_le : S ≤ (M * L * (b - a)) * S := by
    apply hS_lub
    intro y ⟨t, hat, htb, hy⟩
    rw [hy]
    have hsub := hasRiemannIntegral_sub (h1 t hat htb) (h2 t hat htb)
    have hdiff_val : (u₁ t - f t) - (u₂ t - f t) = u₁ t - u₂ t := by
      apply CyclicRing.ext
      · change ((u₁ t).a₀ - (f t).a₀) - ((u₂ t).a₀ - (f t).a₀) = (u₁ t).a₀ - (u₂ t).a₀
        simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
        rw [OF.add_assoc (u₁ t).a₀, ← OF.add_assoc (-(f t).a₀) (-(u₂ t).a₀),
            OF.add_comm (-(f t).a₀) (-(u₂ t).a₀), OF.add_assoc (-(u₂ t).a₀),
            OF.neg_add_cancel, OF.add_zero]
      · intro k
        change ((u₁ t).coeff k - (f t).coeff k) - ((u₂ t).coeff k - (f t).coeff k) = (u₁ t).coeff k - (u₂ t).coeff k
        simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
        rw [OF.add_assoc ((u₁ t).coeff k), ← OF.add_assoc (-((f t).coeff k)) (-((u₂ t).coeff k)),
            OF.add_comm (-((f t).coeff k)) (-((u₂ t).coeff k)), OF.add_assoc (-((u₂ t).coeff k)),
            OF.neg_add_cancel, OF.add_zero]
    rw [hdiff_val] at hsub
    have hI_diff : HasRiemannIntegral (fun s => K t s * (G s (u₁ s) - G s (u₂ s))) a b (u₁ t - u₂ t) :=
      (hasRiemannIntegral_congr (fun s _ _ => by
        have h1' : G s (u₁ s) - G s (u₂ s) = G s (u₁ s) + -(G s (u₂ s)) := rfl
        have h2' : K t s * G s (u₁ s) - K t s * G s (u₂ s) = K t s * G s (u₁ s) + -(K t s * G s (u₂ s)) := rfl
        rw [h1', h2', cyclicRing_left_distrib hω, cyclicRing_mul_neg hω])).mp hsub
    have hnb := hasRiemannIntegral_norm_le (OF.mul_nonneg hM (OF.mul_nonneg hL hS_nn))
      (fun s has hsb => by
        have hmul := coeffNorm_mul_le (K t s) (G s (u₁ s) - G s (u₂ s))
        have hKs := hK t s hat htb has hsb
        have hGs := OF.le_trans (hG s (u₁ s) (u₂ s) has hsb)
          (OF.mul_le_mul_of_nonneg_left (hS_ub _ ⟨s, has, hsb, rfl⟩) hL)
        exact OF.le_trans hmul (OF.le_trans (OF.mul_le_mul_of_nonneg_right hKs (CyclicRing.coeffNorm_nonneg _))
          (OF.mul_le_mul_of_nonneg_left hGs hM)))
      hI_diff
    have hrhs : M * (L * S) * (b - a) = M * L * (b - a) * S := by
      rw [← OF.mul_assoc M L S, OF.mul_assoc (M * L) S (b - a), OF.mul_comm S (b - a), ← OF.mul_assoc (M * L)]
    rw [hrhs] at hnb; exact hnb
  have hS0 : S = 0 := by
    apply OF.le_antisymm _ hS_nn
    apply OF.le_of_not_gt; intro hS_pos
    have hlt := OF.mul_lt_mul_of_pos_right hq hS_pos
    rw [OF.one_mul] at hlt
    exact OF.not_le_of_gt hlt hS_le
  intro t hat htb
  have hnorm0 : CyclicRing.coeffNorm (u₁ t - u₂ t) = 0 := by
    apply OF.le_antisymm _ (CyclicRing.coeffNorm_nonneg _)
    rw [← hS0]; exact hS_ub _ ⟨t, hat, htb, rfl⟩
  have hdiff0 := CyclicRing.coeffNorm_eq_zero.mp hnorm0
  apply CyclicRing.ext
  · have ha := congrArg CyclicRing.a₀ hdiff0
    change (u₁ t).a₀ - (u₂ t).a₀ = 0 at ha
    have h3 := congrArg (· + (u₂ t).a₀) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3
  · intro k
    have ha := congrArg (fun x => x.coeff k) hdiff0
    change (u₁ t).coeff k - (u₂ t).coeff k = 0 at ha
    have h3 := congrArg (· + (u₂ t).coeff k) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3

-- Theorem: Unconditional Global Uniqueness for Nonlinear Volterra-Hammerstein Integral Equations
theorem volterra_hammerstein_unique_global [CompleteOrderedField F] {n : Nat} {ω : Cpx F}
    (hω : Cpx.PrimRoot F n ω)
    {K : F → F → CyclicRing F n} {G : F → CyclicRing F n → CyclicRing F n}
    {f u₁ u₂ : F → CyclicRing F n} {a b M L B : F}
    (hab : a ≤ b) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hK : ∀ t s, a ≤ t → t ≤ b → a ≤ s → s ≤ t → CyclicRing.coeffNorm (K t s) ≤ M)
    (hG : ∀ s x y, a ≤ s → s ≤ b → CyclicRing.coeffNorm (G s x - G s y) ≤ L * CyclicRing.coeffNorm (x - y))
    (hbd : ∀ t, a ≤ t → t ≤ b → CyclicRing.coeffNorm (u₁ t - u₂ t) ≤ B)
    (hsplit : ∀ t c, a ≤ c → c ≤ t → t ≤ b →
      ∃ I₁ I₂ : CyclicRing F n,
        HasRiemannIntegral (fun s => K t s * (G s (u₁ s) - G s (u₂ s))) a c I₁ ∧
        HasRiemannIntegral (fun s => K t s * (G s (u₁ s) - G s (u₂ s))) c t I₂)
    (h1 : SolvesVolterraHammerstein K G f u₁ a b)
    (h2 : SolvesVolterraHammerstein K G f u₂ a b) :
    ∀ t, a ≤ t → t ≤ b → u₁ t = u₂ t := by
  let C : F := M * L + 1
  have hC_pos : 0 < C := OF.lt_of_lt_of_le OF.zero_lt_one (by
    have := OF.add_le_add_right (OF.mul_nonneg hM hL) 1; rw [OF.zero_add] at this; exact this)
  obtain ⟨N0, hN0⟩ := archimedean_of_complete ((1 + 1) * C * (b - a))
  let N := N0 + 1
  have hN_pos : 0 < N := Nat.succ_pos N0
  let step := (b - a) / OF.ofNat N
  have hstep_nn : 0 ≤ step := OF.div_nonneg (OF.sub_nonneg.mpr hab) (OF.ofNat_pos hN_pos)
  have hq_lt : (M * L) * step < 1 := by
    have hN_gt : (1 + 1) * C * (b - a) < OF.ofNat N := by
      have hlt1 : (OF.ofNat N0 : F) < OF.ofNat N := by
        change (OF.ofNat N0 : F) < OF.ofNat N0 + 1
        have h := OF.add_lt_add_left OF.zero_lt_one (OF.ofNat N0 : F); rw [OF.add_zero] at h; exact h
      exact OF.lt_trans hN0 hlt1
    have hC_step : C * step < (1 : F) / (1 + 1) := by
      have h1' : C * (b - a) < OF.ofNat N / (1 + 1) := by
        rw [OF.div_eq_mul_inv]
        have h2' := OF.mul_lt_mul_of_pos_right hN_gt (OF.inv_pos OF.two_pos)
        have hl : (1 + 1) * C * (b - a) * OrderedField.inv (1 + 1) = C * (b - a) := by
          rw [OF.mul_assoc (1 + 1) C, OF.mul_comm (1 + 1), OF.mul_assoc (C * (b - a)),
              OF.mul_inv_cancel (1 + 1) (OF.ne_of_gt OF.two_pos), OF.mul_one]
        rw [hl] at h2'; exact h2'
      have h3' := OF.mul_lt_mul_of_pos_right h1' (OF.inv_pos (OF.ofNat_pos hN_pos))
      have hl : C * (b - a) * OrderedField.inv (OF.ofNat N) = C * step := by rw [OF.mul_assoc]; rfl
      have hr : OF.ofNat N / (1 + 1) * OrderedField.inv (OF.ofNat N) = (1 : F) / (1 + 1) := by
        change (OF.ofNat N * OrderedField.inv (1 + 1)) * OrderedField.inv (OF.ofNat N) = (1 : F) * OrderedField.inv (1 + 1)
        rw [OF.mul_comm (OF.ofNat N) (OrderedField.inv (1 + 1)), OF.mul_assoc,
            OF.mul_inv_cancel (OF.ofNat N) (OF.ofNat_ne_zero hN_pos), OF.mul_one, OF.one_mul]
      rw [hl, hr] at h3'; exact h3'
    have hle1 : (M * L) * step ≤ C * step :=
      OF.mul_le_mul_of_nonneg_right (by
        have := OF.add_le_add_left OF.zero_le_one (M * L); rw [OF.add_zero] at this; exact this) hstep_nn
    exact OF.lt_of_le_of_lt hle1 (OF.lt_trans hC_step (OF.half_lt_self OF.zero_lt_one))
  have hind : ∀ k : Nat, k ≤ N → ∀ t, a ≤ t → t ≤ a + OF.ofNat k * step → u₁ t = u₂ t := by
    intro k hk
    induction k with
    | zero =>
      intro t hat hta
      change t ≤ a + (0 : F) * step at hta
      rw [OF.zero_mul, OF.add_zero] at hta
      have heq : t = a := OF.le_antisymm hta hat
      rw [heq]
      have h1a := h1 a (OF.le_refl a) hab
      have h2a := h2 a (OF.le_refl a) hab
      have hnb1 := hasRiemannIntegral_norm_le (M := CyclicRing.coeffNorm (K a a * G a (u₁ a)))
        (CyclicRing.coeffNorm_nonneg _) (fun s hs1 hs2 => by rw [OF.le_antisymm hs2 hs1]; exact OF.le_refl _) h1a
      have hnb2 := hasRiemannIntegral_norm_le (M := CyclicRing.coeffNorm (K a a * G a (u₂ a)))
        (CyclicRing.coeffNorm_nonneg _) (fun s hs1 hs2 => by rw [OF.le_antisymm hs2 hs1]; exact OF.le_refl _) h2a
      rw [OF.sub_self, OF.mul_zero] at hnb1 hnb2
      have hz1 := CyclicRing.coeffNorm_eq_zero.mp (OF.le_antisymm hnb1 (CyclicRing.coeffNorm_nonneg _))
      have hz2 := CyclicRing.coeffNorm_eq_zero.mp (OF.le_antisymm hnb2 (CyclicRing.coeffNorm_nonneg _))
      apply CyclicRing.ext
      · have ha1 := congrArg CyclicRing.a₀ hz1; have ha2 := congrArg CyclicRing.a₀ hz2
        change (u₁ a).a₀ - (f a).a₀ = 0 at ha1; change (u₂ a).a₀ - (f a).a₀ = 0 at ha2
        have e1 := congrArg (· + (f a).a₀) ha1; have e2 := congrArg (· + (f a).a₀) ha2
        rw [OF.sub_add_cancel, OF.zero_add] at e1 e2; rw [e1, e2]
      · intro j
        have ha1 := congrArg (fun x => x.coeff j) hz1; have ha2 := congrArg (fun x => x.coeff j) hz2
        change (u₁ a).coeff j - (f a).coeff j = 0 at ha1; change (u₂ a).coeff j - (f a).coeff j = 0 at ha2
        have e1 := congrArg (· + (f a).coeff j) ha1; have e2 := congrArg (· + (f a).coeff j) ha2
        rw [OF.sub_add_cancel, OF.zero_add] at e1 e2; rw [e1, e2]
    | succ r ihr =>
      have ih := ihr (Nat.le_of_succ_le hk)
      let c := a + OF.ofNat r * step
      let d := a + OF.ofNat (r + 1) * step
      have hdc : d - c = step := by
        change (a + (OF.ofNat r + 1) * step) - (a + OF.ofNat r * step) = step
        rw [OF.right_distrib, OF.one_mul, ← OF.add_assoc, OF.add_comm (a + OF.ofNat r * step), OF.add_sub_cancel]
      have hac : a ≤ c := by
        have := OF.add_le_add_left (OF.mul_nonneg (OF.ofNat_nonneg r) hstep_nn) a; rw [OF.add_zero] at this; exact this
      have hcd : c ≤ d := OF.sub_nonneg.mp (by rw [hdc]; exact hstep_nn)
      have hdb : d ≤ b := by
        have hleN : (OF.ofNat (r + 1) : F) ≤ OF.ofNat N := by
          have haux : ∀ p q : Nat, p ≤ q → (OF.ofNat p : F) ≤ OF.ofNat q := by
            intro p q hpq
            induction hpq with
            | refl => exact OF.le_refl _
            | @step m _ ihq =>
              exact OF.le_trans ihq (by
                change (OF.ofNat m : F) ≤ OF.ofNat m + 1
                have := OF.add_le_add_left OF.zero_le_one (OF.ofNat m : F); rw [OF.add_zero] at this; exact this)
          exact haux (r + 1) N hk
        have h1' := OF.add_le_add_left (OF.mul_le_mul_of_nonneg_right hleN hstep_nn) a
        have hNstep : a + OF.ofNat N * step = b := by
          change a + OF.ofNat N * ((b - a) / OF.ofNat N) = b
          rw [OF.mul_comm (OF.ofNat N), OF.div_mul_cancel (b - a) (OF.ofNat N) (OF.ofNat_ne_zero hN_pos),
              OF.add_comm, OF.sub_add_cancel]
        rw [hNstep] at h1'; exact h1'
      let S_set : F → Prop := fun y => ∃ t, c ≤ t ∧ t ≤ d ∧ y = CyclicRing.coeffNorm (u₁ t - u₂ t)
      have hne : ∃ y, S_set y := ⟨CyclicRing.coeffNorm (u₁ c - u₂ c), ⟨c, OF.le_refl c, hcd, rfl⟩⟩
      have hbdd : ∃ U, ∀ y, S_set y → y ≤ U :=
        ⟨B, fun y ⟨t, hct, htd, hy⟩ => by rw [hy]; exact hbd t (OF.le_trans hac hct) (OF.le_trans htd hdb)⟩
      obtain ⟨S, hS_ub, hS_lub⟩ := CompleteOrderedField.exists_lub S_set hne hbdd
      have hS_nn : 0 ≤ S := OF.le_trans (CyclicRing.coeffNorm_nonneg _) (hS_ub _ ⟨c, OF.le_refl c, hcd, rfl⟩)
      have hS_le : S ≤ ((M * L) * step) * S := by
        apply hS_lub
        intro y ⟨t, hct, htd, hy⟩
        rw [hy]
        have hat : a ≤ t := OF.le_trans hac hct
        have htb : t ≤ b := OF.le_trans htd hdb
        have hsub := hasRiemannIntegral_sub (h1 t hat htb) (h2 t hat htb)
        have hdiff_val : (u₁ t - f t) - (u₂ t - f t) = u₁ t - u₂ t := by
          apply CyclicRing.ext
          · change ((u₁ t).a₀ - (f t).a₀) - ((u₂ t).a₀ - (f t).a₀) = (u₁ t).a₀ - (u₂ t).a₀
            simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
            rw [OF.add_assoc (u₁ t).a₀, ← OF.add_assoc (-(f t).a₀) (-(u₂ t).a₀),
                OF.add_comm (-(f t).a₀) (-(u₂ t).a₀), OF.add_assoc (-(u₂ t).a₀),
                OF.neg_add_cancel, OF.add_zero]
          · intro j
            change ((u₁ t).coeff j - (f t).coeff j) - ((u₂ t).coeff j - (f t).coeff j) = (u₁ t).coeff j - (u₂ t).coeff j
            simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
            rw [OF.add_assoc ((u₁ t).coeff j), ← OF.add_assoc (-((f t).coeff j)) (-((u₂ t).coeff j)),
                OF.add_comm (-((f t).coeff j)) (-((u₂ t).coeff j)), OF.add_assoc (-((u₂ t).coeff j)),
                OF.neg_add_cancel, OF.add_zero]
        rw [hdiff_val] at hsub
        have hI_diff : HasRiemannIntegral (fun s => K t s * (G s (u₁ s) - G s (u₂ s))) a t (u₁ t - u₂ t) :=
          (hasRiemannIntegral_congr (fun s _ _ => by
            have h1' : G s (u₁ s) - G s (u₂ s) = G s (u₁ s) + -(G s (u₂ s)) := rfl
            have h2' : K t s * G s (u₁ s) - K t s * G s (u₂ s) = K t s * G s (u₁ s) + -(K t s * G s (u₂ s)) := rfl
            rw [h1', h2', cyclicRing_left_distrib hω, cyclicRing_mul_neg hω])).mp hsub
        rcases hsplit t c hac hct htb with ⟨J₁, J₂, hJ₁, hJ₂⟩
        have hJ₁_zero : J₁ = 0 := by
          have hz : HasRiemannIntegral (fun s => K t s * (G s (u₁ s) - G s (u₂ s))) a c 0 :=
            (hasRiemannIntegral_congr (fun s has hsc => by
              rw [ih s has hsc, CyclicRing.sub_self, cyclicRing_mul_zero hω])).mpr (hasRiemannIntegral_zero hac)
          exact hasRiemannIntegral_unique hJ₁ hz
        have hdiff_eq : u₁ t - u₂ t = J₂ := by
          have hsp := hasRiemannIntegral_split hJ₁ hJ₂ hI_diff
          rw [hJ₁_zero, CyclicRing.zero_add] at hsp; exact hsp
        have hJ2_bd : CyclicRing.coeffNorm J₂ ≤ (M * (L * S)) * (t - c) := by
          apply hasRiemannIntegral_norm_le (OF.mul_nonneg hM (OF.mul_nonneg hL hS_nn)) _ hJ₂
          intro s hcs hst
          have hmul := coeffNorm_mul_le (K t s) (G s (u₁ s) - G s (u₂ s))
          have hKs := hK t s hat htb (OF.le_trans hac hcs) hst
          have hGs := OF.le_trans (hG s (u₁ s) (u₂ s) (OF.le_trans hac hcs) (OF.le_trans hst htb))
            (OF.mul_le_mul_of_nonneg_left (hS_ub _ ⟨s, hcs, OF.le_trans hst htd, rfl⟩) hL)
          exact OF.le_trans hmul (OF.le_trans (OF.mul_le_mul_of_nonneg_right hKs (CyclicRing.coeffNorm_nonneg _))
            (OF.mul_le_mul_of_nonneg_left hGs hM))
        have htc_le : t - c ≤ step := by rw [← hdc]; exact OF.add_le_add_right htd (-c)
        rw [hdiff_eq]
        have hnb2 := OF.le_trans hJ2_bd (OF.mul_le_mul_of_nonneg_left htc_le (OF.mul_nonneg hM (OF.mul_nonneg hL hS_nn)))
        have hrhs : M * (L * S) * step = M * L * step * S := by
          rw [← OF.mul_assoc M L S, OF.mul_assoc (M * L) S step, OF.mul_comm S step, ← OF.mul_assoc (M * L)]
        rw [hrhs] at hnb2; exact hnb2
      have hS0 : S = 0 := by
        apply OF.le_antisymm _ hS_nn
        apply OF.le_of_not_gt; intro hS_pos
        have hlt := OF.mul_lt_mul_of_pos_right hq_lt hS_pos
        rw [OF.one_mul] at hlt
        exact OF.not_le_of_gt hlt hS_le
      intro t hat htd
      rcases OF.le_total t c with htc | hct
      · exact ih t hat htc
      · have hnorm0 : CyclicRing.coeffNorm (u₁ t - u₂ t) = 0 := by
          apply OF.le_antisymm _ (CyclicRing.coeffNorm_nonneg _)
          rw [← hS0]; exact hS_ub _ ⟨t, hct, htd, rfl⟩
        have hdiff0 := CyclicRing.coeffNorm_eq_zero.mp hnorm0
        apply CyclicRing.ext
        · have ha := congrArg CyclicRing.a₀ hdiff0
          change (u₁ t).a₀ - (u₂ t).a₀ = 0 at ha
          have h3 := congrArg (· + (u₂ t).a₀) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3
        · intro j
          have ha := congrArg (fun x => x.coeff j) hdiff0
          change (u₁ t).coeff j - (u₂ t).coeff j = 0 at ha
          have h3 := congrArg (· + (u₂ t).coeff j) ha; rw [OF.sub_add_cancel, OF.zero_add] at h3; exact h3
  intro t hat htb
  have hNstep : a + OF.ofNat N * step = b := by
    change a + OF.ofNat N * ((b - a) / OF.ofNat N) = b
    rw [OF.mul_comm (OF.ofNat N), OF.div_mul_cancel (b - a) (OF.ofNat N) (OF.ofNat_ne_zero hN_pos),
        OF.add_comm, OF.sub_add_cancel]
  exact hind N (Nat.le_refl N) t hat (by rw [hNstep]; exact htb)

end HammersteinEquations

end

-- ============================================================
-- Section 12: Axiom Audit
-- ============================================================

#print axioms invWedderburn_wedderburn
#print axioms wedderburn_invWedderburn
#print axioms no_real_ah_isometry_ge3
#print axioms isUnit_iff_wedderburn
#print axioms hasRiemannIntegral_unique
#print axioms hasRiemannIntegral_iff_wedderburn
#print axioms hasRiemannIntegral_norm_le
#print axioms hasRiemannIntegral_split
#print axioms ftc_riemann_of_unif_deriv
#print axioms fredholm2_iff_wedderburn
#print axioms fredholm2_unique_contraction
#print axioms fredholm2_rank1_resolvent
#print axioms fredholm2_partial_resonance_ge1
#print axioms fredholm2_no_skew_kernel_le2
#print axioms fredholm2_skew_kernel_always_invertible_ge3
#print axioms volterra2_iff_wedderburn
#print axioms volterra2_unique_global
#print axioms volterra2_const_kernel_resolvent
#print axioms volterra2_nonhomog_resolvent
#print axioms volterra2_no_periodic_le2
#print axioms volterra2_exists_periodic_ge3
#print axioms volterra1_inconsistent_of_init_ne_zero
#print axioms volterra1_unit_kernel_sol
#print axioms volterra1_zd_illposed_ge1
#print axioms star_volterra_le2
#print axioms star_volterra_ge3_saddle
#print axioms fredholm_hammerstein_unique
#print axioms volterra_hammerstein_unique_global

end CyclicNeutrosophicIE
