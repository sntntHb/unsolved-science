/-
  Complete Lean 4 Resolution of Open Problem 22 (FORM-20223):
  Continuous, Differentiable, and Integrable Functions on the
  n-Cyclic Refined Neutrosophic Real Ring R_n(I) for all n >= 1.

  Source: A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings
  And Number Theory", JNFS Vol. 3, No. 2, pp. 37-42 (2022),
  DOI: 10.54216/jnfs.030204.

  Standalone pure Lean 4 (v4.36.0), Init-only, zero external imports.
-/

namespace CyclicNeutrosophicCalculus

noncomputable section

-- ============================================================
-- Section 1: Archimedean Ordered Fields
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

theorem add_zero (a : F) : a + 0 = a := by
  rw [add_comm]; exact zero_add a

theorem add_neg_cancel (a : F) : a + (-a) = 0 := by
  rw [add_comm]; exact neg_add_cancel a

theorem sub_eq_add_neg (a b : F) : a - b = a + (-b) := rfl

theorem sub_self (a : F) : a - a = 0 := add_neg_cancel a

theorem add_sub_cancel (a b : F) : (a + b) - b = a := by
  change (a + b) + (-b) = a
  rw [add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  change (a + (-b)) + b = a
  rw [add_assoc, neg_add_cancel, add_zero]

theorem neg_zero : -(0 : F) = 0 := by
  have h := zero_add (-(0 : F))
  rw [add_neg_cancel] at h
  exact h.symm

theorem neg_neg (a : F) : -(-a) = a := by
  have h1 : -(-a) + (-a) = 0 := neg_add_cancel (-a)
  have h2 : (-(-a) + (-a)) + a = 0 + a := congrArg (· + a) h1
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
  exact h2

theorem neg_add (a b : F) : -(a + b) = -a + (-b) := by
  have h1 : (-(a + b) + (a + b)) + (-a + (-b)) = 0 + (-a + (-b)) :=
    congrArg (· + (-a + (-b))) (neg_add_cancel (a + b))
  rw [zero_add] at h1
  have h2 : (a + b) + (-a + (-b)) = 0 := by
    calc (a + b) + (-a + (-b))
        = (a + (-a)) + (b + (-b)) := by
            rw [add_assoc, ← add_assoc b (-a) (-b),
                add_comm b (-a), add_assoc (-a) b (-b), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  rw [add_assoc, h2, add_zero] at h1
  exact h1

theorem neg_sub (a b : F) : -(a - b) = b - a := by
  change -(a + (-b)) = b + (-a)
  rw [neg_add, neg_neg, add_comm]

theorem mul_one (a : F) : a * 1 = a := by
  rw [mul_comm]; exact one_mul a

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : F) : a * 0 = 0 := by
  have h1 : a * 0 + a * 0 = a * 0 := by
    rw [← left_distrib, add_zero]
  have h2 := congrArg (· + -(a * 0)) h1
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem zero_mul (a : F) : 0 * a = 0 := by
  rw [mul_comm]; exact mul_zero a

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  have h1 : a * b + a * (-b) = 0 := by
    rw [← left_distrib, add_neg_cancel, mul_zero]
  have h2 := congrArg (-(a * b) + ·) h1
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  change a * (b + (-c)) = a * b + (-(a * c))
  rw [left_distrib, mul_neg]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  change (a + (-b)) * c = a * c + (-(b * c))
  rw [right_distrib, neg_mul]

theorem mul_inv_cancel (a : F) (ha : a ≠ 0) : a * OrderedField.inv a = 1 := by
  rw [mul_comm]; exact inv_mul_cancel a ha

theorem div_self (a : F) (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel a ha

theorem mul_div_cancel (a b : F) (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * OrderedField.inv b) * b = a
  rw [mul_assoc, inv_mul_cancel b hb, mul_one]

theorem div_mul_cancel (a b : F) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm]; exact mul_div_cancel a b hb

theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (OrderedField.inv a * ·) h
    rw [← mul_assoc, inv_mul_cancel a ha, one_mul, mul_zero] at h1
    exact h1

-- Order lemmas
theorem add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b := ((lt_iff a b).mp h).1

theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b := ((lt_iff a b).mp h).2

theorem lt_of_le_of_ne {a b : F} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  (lt_iff a b).mpr ⟨h1, h2⟩

theorem lt_irrefl (a : F) : ¬(a < a) := fun h => ne_of_lt h rfl

theorem lt_trans {a b c : F} (h1 : a < b) (h2 : b < c) : a < c := by
  apply lt_of_le_of_ne (le_trans (le_of_lt h1) (le_of_lt h2))
  intro heq; subst heq
  exact ne_of_lt h1 (le_antisymm (le_of_lt h1) (le_of_lt h2))

theorem lt_of_le_of_lt {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  apply lt_of_le_of_ne (le_trans h1 (le_of_lt h2))
  intro heq; subst heq
  exact ne_of_lt h2 (le_antisymm (le_of_lt h2) h1)

theorem lt_of_lt_of_le {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  apply lt_of_le_of_ne (le_trans (le_of_lt h1) h2)
  intro heq; subst heq
  exact ne_of_lt h1 (le_antisymm (le_of_lt h1) h2)

theorem not_lt_of_le {a b : F} (h : b ≤ a) : ¬(a < b) := fun hlt =>
  lt_irrefl a (lt_of_lt_of_le hlt h)

theorem not_le_of_lt {a b : F} (h : b < a) : ¬(a ≤ b) := fun hle =>
  lt_irrefl a (lt_of_le_of_lt hle h)

theorem le_of_not_lt {a b : F} (h : ¬(b < a)) : a ≤ b := by
  rcases le_total a b with h1 | h2
  · exact h1
  · by_cases heq : b = a
    · subst heq; exact le_refl _
    · exact absurd (lt_of_le_of_ne h2 heq) h

theorem lt_of_not_le {a b : F} (h : ¬(b ≤ a)) : a < b := by
  rcases le_total a b with h1 | h2
  · apply lt_of_le_of_ne h1
    intro heq; subst heq; exact h (le_refl _)
  · exact absurd h2 h

theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + (-b))
  have hl : (-a + (-b)) + a = -b := by
    rw [add_comm (-a) (-b), add_assoc, neg_add_cancel, add_zero]
  have hr : (-a + (-b)) + b = -a := by
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [hl, hr] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : F} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := neg_le_neg h; rw [neg_zero] at h1; exact h1

theorem sub_nonneg {a b : F} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_neg_cancel] at h1
    exact h1

theorem sub_pos {a b : F} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    apply lt_of_le_of_ne (sub_nonneg.mp (le_of_lt h))
    intro heq; subst heq; rw [sub_self] at h; exact lt_irrefl 0 h
  · intro h
    apply lt_of_le_of_ne (sub_nonneg.mpr (le_of_lt h))
    intro heq
    have h1 : a = b := by
      have h2 := congrArg (· + b) heq.symm
      rw [sub_add_cancel, zero_add] at h2
      exact h2
    exact ne_of_lt h h1.symm

theorem add_lt_add_left {a b : F} (h : a < b) (c : F) : c + a < c + b := by
  apply lt_of_le_of_ne (add_le_add_left (le_of_lt h) c)
  intro heq
  have h1 := congrArg (-c + ·) heq
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact ne_of_lt h h1

theorem add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := add_lt_add_left hb a
  rw [add_zero] at h1
  exact lt_trans ha h1

theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb; rw [add_zero] at h; exact h

theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -a := neg_nonneg_of_nonpos h
    rw [← neg_mul_neg]
    exact mul_nonneg hn hn

theorem zero_lt_one : (0 : F) < 1 := by
  have h : (0 : F) ≤ 1 := by
    have hsq := sq_nonneg (1 : F)
    rw [mul_one] at hsq
    exact hsq
  exact lt_of_le_of_ne h OrderedField.zero_ne_one

theorem zero_le_one : (0 : F) ≤ 1 := le_of_lt zero_lt_one

theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  apply lt_of_le_of_ne (mul_nonneg (le_of_lt ha) (le_of_lt hb))
  intro heq
  rcases mul_eq_zero heq.symm with h | h
  · exact ne_of_lt ha h.symm
  · exact ne_of_lt hb h.symm

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : F} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply sub_pos.mp
  rw [← mul_sub]
  exact mul_pos hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : F} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : F} (ha : 0 < a) : 0 < OrderedField.inv a := by
  apply lt_of_not_le
  intro hle
  have h1 : a * OrderedField.inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
  rw [mul_inv_cancel a (ne_of_lt ha).symm, mul_zero] at h1
  exact not_le_of_lt zero_lt_one h1

theorem div_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  mul_nonneg ha (le_of_lt (inv_pos hb))

theorem div_le_iff {a b c : F} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    rw [mul_div_cancel a b (ne_of_lt hb).symm] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
    rw [mul_assoc, mul_inv_cancel b (ne_of_lt hb).symm, mul_one] at h1
    exact h1

theorem div_lt_iff {a b c : F} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    rw [mul_div_cancel a b (ne_of_lt hb).symm] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [mul_assoc, mul_inv_cancel b (ne_of_lt hb).symm, mul_one] at h1
    exact h1

theorem two_pos : (0 : F) < ofNat 2 := by
  change (0 : F) < (0 + 1) + 1
  rw [zero_add]
  exact add_pos zero_lt_one zero_lt_one

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : F) < ofNat n := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      change (0 : F) < 0 + 1
      rw [zero_add]
      exact zero_lt_one
    | succ m =>
      change (0 : F) < ofNat (m + 1) + 1
      exact add_pos (ih (Nat.succ_pos m)) zero_lt_one

theorem ofNat_nonneg (n : Nat) : (0 : F) ≤ ofNat n := by
  cases n with
  | zero => exact le_refl 0
  | succ k => exact le_of_lt (ofNat_pos (Nat.succ_pos k))

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : F) = ofNat m + ofNat n := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    change ofNat (m + k) + 1 = ofNat m + (ofNat k + 1)
    rw [ih, add_assoc]

theorem half_pos {a : F} (ha : 0 < a) : 0 < a / ofNat 2 := div_pos ha two_pos

theorem half_add_half (a : F) : a / ofNat 2 + a / ofNat 2 = a := by
  change a * OrderedField.inv (ofNat 2) + a * OrderedField.inv (ofNat 2) = a
  have h2 : (ofNat 2 : F) = 1 + 1 := by
    change (0 + 1) + 1 = 1 + 1; rw [zero_add]
  have hne : (ofNat 2 : F) ≠ 0 := (ne_of_lt two_pos).symm
  calc a * OrderedField.inv (ofNat 2) + a * OrderedField.inv (ofNat 2)
      = (a * OrderedField.inv (ofNat 2)) * (1 + 1) := by
          rw [left_distrib, mul_one]
    _ = (a * OrderedField.inv (ofNat 2)) * ofNat 2 := by rw [← h2]
    _ = a := mul_div_cancel a (ofNat 2) hne

theorem half_lt_self {a : F} (ha : 0 < a) : a / ofNat 2 < a := by
  have h := add_lt_add_left (half_pos ha) (a / ofNat 2)
  rw [add_zero, half_add_half] at h
  exact h

-- Abs lemmas
theorem abs_of_nonneg {x : F} (h : 0 ≤ x) : abs x = x := by
  unfold abs; split
  · rfl
  · rename_i hn; exact absurd h hn

theorem abs_of_neg {x : F} (h : x < 0) : abs x = -x := by
  unfold abs; split
  · rename_i hp; exact absurd hp (not_le_of_lt h)
  · rfl

theorem abs_zero : abs (0 : F) = 0 := abs_of_nonneg (le_refl 0)

theorem abs_one : abs (1 : F) = 1 := abs_of_nonneg zero_le_one

theorem abs_nonneg (x : F) : 0 ≤ abs x := by
  unfold abs
  split
  · assumption
  · rename_i h
    exact neg_nonneg_of_nonpos (le_of_lt (lt_of_not_le h))

theorem le_abs_self (x : F) : x ≤ abs x := by
  unfold abs
  split
  · exact le_refl x
  · rename_i h
    have hx : x ≤ 0 := le_of_lt (lt_of_not_le h)
    exact le_trans hx (neg_nonneg_of_nonpos hx)

theorem neg_le_abs_self (x : F) : -x ≤ abs x := by
  unfold abs
  split
  · rename_i h
    have h1 : -x ≤ 0 := by
      have h2 := neg_le_neg h; rw [neg_zero] at h2; exact h2
    exact le_trans h1 h
  · exact le_refl (-x)

theorem abs_le_iff {x b : F} : abs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    constructor
    · have h1 := neg_le_neg (le_trans (neg_le_abs_self x) h)
      rw [neg_neg] at h1; exact h1
    · exact le_trans (le_abs_self x) h
  · rintro ⟨h1, h2⟩
    unfold abs
    split
    · exact h2
    · have h3 := neg_le_neg h1; rw [neg_neg] at h3; exact h3

theorem abs_neg (x : F) : abs (-x) = abs x := by
  apply le_antisymm
  · rw [abs_le_iff]
    exact ⟨neg_le_neg (le_abs_self x), neg_le_abs_self x⟩
  · rw [abs_le_iff]
    have h1 := neg_le_abs_self (-x); rw [neg_neg] at h1
    have h2 := neg_le_neg (le_abs_self (-x)); rw [neg_neg] at h2
    exact ⟨h2, h1⟩

theorem abs_add_le (x y : F) : abs (x + y) ≤ abs x + abs y := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]
    have hx : -abs x ≤ x := by have h := neg_le_neg (neg_le_abs_self x); rw [neg_neg] at h; exact h
    have hy : -abs y ≤ y := by have h := neg_le_neg (neg_le_abs_self y); rw [neg_neg] at h; exact h
    exact add_le_add hx hy
  · exact add_le_add (le_abs_self x) (le_abs_self y)

theorem abs_sub_comm (x y : F) : abs (x - y) = abs (y - x) := by
  rw [← neg_sub y x, abs_neg]

theorem abs_mul (x y : F) : abs (x * y) = abs x * abs y := by
  rcases le_total 0 x with hx | hx
  · rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
    · have hny : 0 ≤ -y := neg_nonneg_of_nonpos hy
      have hxy : 0 ≤ -(x * y) := by rw [← mul_neg]; exact mul_nonneg hx hny
      have h1 : abs (x * y) = -(x * y) := by rw [← abs_neg, abs_of_nonneg hxy]
      have h2 : abs y = -y := by rw [← abs_neg, abs_of_nonneg hny]
      rw [h1, abs_of_nonneg hx, h2, mul_neg]
  · have hnx : 0 ≤ -x := neg_nonneg_of_nonpos hx
    have h1 : abs x = -x := by rw [← abs_neg, abs_of_nonneg hnx]
    rcases le_total 0 y with hy | hy
    · have hxy : 0 ≤ -(x * y) := by rw [← neg_mul]; exact mul_nonneg hnx hy
      have h2 : abs (x * y) = -(x * y) := by rw [← abs_neg, abs_of_nonneg hxy]
      rw [h2, h1, abs_of_nonneg hy, neg_mul]
    · have hny : 0 ≤ -y := neg_nonneg_of_nonpos hy
      have h2 : abs y = -y := by rw [← abs_neg, abs_of_nonneg hny]
      have hxy : 0 ≤ x * y := by rw [← neg_mul_neg]; exact mul_nonneg hnx hny
      rw [abs_of_nonneg hxy, h1, h2, neg_mul_neg]

theorem abs_eq_zero {x : F} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : abs x ≤ 0 := by rw [h]; exact le_refl 0
    rw [abs_le_iff, neg_zero] at h1
    exact le_antisymm h1.2 h1.1
  · intro h; subst h; exact abs_zero

theorem sq_add_sq_eq_zero {a b : F} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha : 0 ≤ a * a := sq_nonneg a
  have hb : 0 ≤ b * b := sq_nonneg b
  have ha0 : a * a ≤ 0 := by
    have h1 := add_le_add_right hb (a * a)
    rw [zero_add, add_comm (b * b) (a * a), h] at h1
    exact h1
  have haeq : a * a = 0 := le_antisymm ha0 ha
  have ha_zero : a = 0 := by rcases mul_eq_zero haeq with h1 | h1 <;> exact h1
  rw [ha_zero, mul_zero, zero_add] at h
  have hb_zero : b = 0 := by rcases mul_eq_zero h with h1 | h1 <;> exact h1
  exact ⟨ha_zero, hb_zero⟩

-- fmax / fmin lemmas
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

theorem eq_zero_of_abs_le_all {x : F} (h : ∀ ε : F, 0 < ε → abs x ≤ ε) : x = 0 :=
  Classical.byContradiction fun hne => by
    have hpos : 0 < abs x := lt_of_le_of_ne (abs_nonneg x) (fun h0 => hne (abs_eq_zero.mp h0.symm))
    have hle := h (abs x / ofNat 2) (half_pos hpos)
    exact not_le_of_lt (half_lt_self hpos) hle

theorem eq_of_abs_sub_le_all {x y : F} (h : ∀ ε : F, 0 < ε → abs (x - y) ≤ ε) : x = y := by
  have h0 : x - y = 0 := eq_zero_of_abs_le_all h
  have h1 := congrArg (· + y) h0
  rw [sub_add_cancel, zero_add] at h1
  exact h1

end OF

class ArchimedeanOrderedField (F : Type) extends OrderedField F where
  archimedean : ∀ x : F, ∃ n : Nat, x < OF.ofNat n

-- ============================================================
-- Section 2: Complex Extension Cpx F = F[i] and Primitive Roots
-- ============================================================

structure Cpx (F : Type) where
  re : F
  im : F

namespace Cpx

variable {F : Type} [OrderedField F]

def zero : Cpx F := ⟨0, 0⟩
def one : Cpx F := ⟨1, 0⟩
def I : Cpx F := ⟨0, 1⟩
def ofReal (r : F) : Cpx F := ⟨r, 0⟩
def add (z w : Cpx F) : Cpx F := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : Cpx F) : Cpx F := ⟨-z.re, -z.im⟩
def sub (z w : Cpx F) : Cpx F := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : Cpx F) : Cpx F := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : Cpx F) : Cpx F := ⟨z.re, -z.im⟩
def normSq (z : Cpx F) : F := z.re * z.re + z.im * z.im
def norm1 (z : Cpx F) : F := OF.abs z.re + OF.abs z.im
def inv (z : Cpx F) : Cpx F := ⟨z.re / normSq z, (-z.im) / normSq z⟩
def pow (z : Cpx F) : Nat → Cpx F
  | 0 => one
  | k + 1 => mul (pow z k) z

instance : Zero (Cpx F) := ⟨Cpx.zero⟩
instance : One (Cpx F) := ⟨Cpx.one⟩
instance : Add (Cpx F) := ⟨Cpx.add⟩
instance : Neg (Cpx F) := ⟨Cpx.neg⟩
instance : Sub (Cpx F) := ⟨Cpx.sub⟩
instance : Mul (Cpx F) := ⟨Cpx.mul⟩

omit [OrderedField F] in
@[ext] theorem ext {z w : Cpx F} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

theorem add_assoc (a b c : Cpx F) : (a + b) + c = a + (b + c) := by
  ext <;> exact OF.add_assoc _ _ _

theorem add_comm (a b : Cpx F) : a + b = b + a := by
  ext <;> exact OF.add_comm _ _

theorem zero_add (a : Cpx F) : 0 + a = a := by
  ext <;> exact OF.zero_add _

theorem add_zero (a : Cpx F) : a + 0 = a := by
  ext <;> exact OF.add_zero _

theorem neg_add_cancel (a : Cpx F) : (-a) + a = 0 := by
  ext <;> exact OF.neg_add_cancel _

theorem add_neg_cancel (a : Cpx F) : a + (-a) = 0 := by
  ext <;> exact OF.add_neg_cancel _

theorem sub_eq_add_neg (a b : Cpx F) : a - b = a + (-b) := rfl

theorem mul_comm (a b : Cpx F) : a * b = b * a := by
  ext
  · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [OF.mul_comm a.re b.re, OF.mul_comm a.im b.im]
  · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [OF.mul_comm a.re b.im, OF.mul_comm a.im b.re, OF.add_comm]

theorem one_mul (a : Cpx F) : 1 * a = a := by
  ext
  · change 1 * a.re - 0 * a.im = a.re
    rw [OF.one_mul, OF.zero_mul, OF.sub_eq_add_neg, OF.neg_zero, OF.add_zero]
  · change 1 * a.im + 0 * a.re = a.im
    rw [OF.one_mul, OF.zero_mul, OF.add_zero]

theorem mul_one (a : Cpx F) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Cpx F) : 0 * a = 0 := by
  ext
  · change 0 * a.re - 0 * a.im = 0
    rw [OF.zero_mul, OF.zero_mul, OF.sub_self]
  · change 0 * a.im + 0 * a.re = 0
    rw [OF.zero_mul, OF.zero_mul, OF.add_zero]

theorem mul_zero (a : Cpx F) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Cpx F) : a * (b + c) = a * b + a * c := by
  ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [OF.left_distrib, OF.left_distrib]
    simp only [OF.sub_eq_add_neg, OF.neg_add]
    rw [OF.add_assoc, ← OF.add_assoc (a.re * c.re) (-(a.im * b.im)) (-(a.im * c.im)),
        OF.add_comm (a.re * c.re) (-(a.im * b.im)),
        OF.add_assoc (-(a.im * b.im)), ← OF.add_assoc]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [OF.left_distrib, OF.left_distrib]
    rw [OF.add_assoc, ← OF.add_assoc (a.re * c.im) (a.im * b.re) (a.im * c.re),
        OF.add_comm (a.re * c.im) (a.im * b.re),
        OF.add_assoc (a.im * b.re), ← OF.add_assoc]

theorem right_distrib (a b c : Cpx F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : Cpx F) : (a * b) * c = a * (b * c) := by
  ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [OF.sub_mul, OF.right_distrib, OF.mul_sub, OF.left_distrib]
    simp only [OF.sub_eq_add_neg, OF.neg_add, OF.mul_assoc]
    rw [OF.add_assoc, OF.add_assoc]
    congr 1
    rw [← OF.add_assoc, ← OF.add_assoc,
        OF.add_comm (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))),
        OF.add_assoc, OF.add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im))),
        ← OF.add_assoc]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [OF.sub_mul, OF.right_distrib, OF.left_distrib, OF.mul_sub]
    simp only [OF.sub_eq_add_neg, OF.mul_assoc]
    rw [OF.add_assoc, OF.add_assoc]
    congr 1
    rw [← OF.add_assoc, ← OF.add_assoc,
        OF.add_comm (-(a.im * (b.im * c.im))) (a.re * (b.im * c.re)),
        OF.add_assoc, OF.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re)),
        ← OF.add_assoc]

theorem neg_mul (a b : Cpx F) : (-a) * b = -(a * b) := by
  ext
  · change (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
    simp only [OF.sub_eq_add_neg, OF.neg_mul, OF.neg_add]
  · change (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
    simp only [OF.neg_mul, OF.neg_add]

theorem mul_neg (a b : Cpx F) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sub_mul (a b c : Cpx F) : (a - b) * c = a * c - b * c := by
  change (a + (-b)) * c = a * c + (-(b * c))
  rw [right_distrib, neg_mul]

theorem mul_sub (a b c : Cpx F) : a * (b - c) = a * b - a * c := by
  change a * (b + (-c)) = a * b + (-(a * c))
  rw [left_distrib, mul_neg]

theorem conj_conj (z : Cpx F) : conj (conj z) = z := by
  ext; rfl; exact OF.neg_neg z.im

theorem conj_add (z w : Cpx F) : conj (z + w) = conj z + conj w := by
  ext; rfl; exact OF.neg_add z.im w.im

theorem conj_sub (z w : Cpx F) : conj (z - w) = conj z - conj w := by
  ext; rfl; change -(z.im + (-w.im)) = (-z.im) + (-(-w.im)); rw [OF.neg_add]

theorem conj_mul (z w : Cpx F) : conj (z * w) = conj z * conj w := by
  ext
  · change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [OF.neg_mul_neg]
  · change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [OF.neg_add, OF.mul_neg, OF.neg_mul]

theorem conj_ofReal (r : F) : conj (ofReal r) = ofReal r := by
  ext; rfl; exact OF.neg_zero

theorem ofReal_add (r s : F) : ofReal (r + s) = ofReal r + ofReal s := by
  ext; rfl; exact (OF.add_zero 0).symm

theorem ofReal_mul (r s : F) : ofReal (r * s) = ofReal r * ofReal s := by
  ext
  · change r * s = r * s - 0 * 0; rw [OF.mul_zero, OF.sub_eq_add_neg, OF.neg_zero, OF.add_zero]
  · change 0 = r * 0 + 0 * s; rw [OF.mul_zero, OF.zero_mul, OF.add_zero]

theorem ofReal_mul_cpx (r : F) (z : Cpx F) : ofReal r * z = ⟨r * z.re, r * z.im⟩ := by
  ext
  · change r * z.re - 0 * z.im = r * z.re; rw [OF.zero_mul, OF.sub_eq_add_neg, OF.neg_zero, OF.add_zero]
  · change r * z.im + 0 * z.re = r * z.im; rw [OF.zero_mul, OF.add_zero]

theorem mul_conj (z : Cpx F) : z * conj z = ofReal (normSq z) := by
  ext
  · change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    rw [OF.mul_neg, OF.sub_eq_add_neg, OF.neg_neg]
  · change z.re * (-z.im) + z.im * z.re = 0
    rw [OF.mul_neg, OF.mul_comm z.im z.re, OF.neg_add_cancel]

theorem eq_ofReal_of_conj_eq {z : Cpx F} (h : conj z = z) : z = ofReal z.re := by
  have him : -z.im = z.im := congrArg Cpx.im h
  have h2 : z.im + z.im = 0 := by
    have h1 := congrArg (· + z.im) him
    rw [OF.neg_add_cancel] at h1
    exact h1.symm
  have hmul : OF.ofNat 2 * z.im = 0 := by
    change ((0 + 1) + 1) * z.im = 0
    rw [OF.zero_add, OF.right_distrib, OF.one_mul]
    exact h2
  have hz : z.im = 0 := by
    rcases OF.mul_eq_zero hmul with h2z | hz
    · exact absurd h2z (OF.ne_of_lt OF.two_pos).symm
    · exact hz
  ext; rfl; exact hz

theorem normSq_pos {z : Cpx F} (hz : z ≠ 0) : 0 < normSq z := by
  apply OF.lt_of_le_of_ne (OF.add_nonneg (OF.sq_nonneg z.re) (OF.sq_nonneg z.im))
  intro h0
  have ⟨hr, hi⟩ := OF.sq_add_sq_eq_zero h0.symm
  exact hz (ext hr hi)

theorem mul_inv_cancel {z : Cpx F} (hz : z ≠ 0) : z * inv z = 1 := by
  have hns : normSq z ≠ 0 := (OF.ne_of_lt (normSq_pos hz)).symm
  ext
  · change z.re * (z.re * OrderedField.inv (normSq z)) -
           z.im * ((-z.im) * OrderedField.inv (normSq z)) = 1
    rw [← OF.mul_assoc, ← OF.mul_assoc, OF.mul_neg,
        OF.neg_mul, OF.sub_eq_add_neg, OF.neg_neg, ← OF.right_distrib]
    exact OF.mul_inv_cancel (normSq z) hns
  · change z.re * ((-z.im) * OrderedField.inv (normSq z)) +
           z.im * (z.re * OrderedField.inv (normSq z)) = 0
    rw [← OF.mul_assoc, ← OF.mul_assoc, ← OF.right_distrib,
        OF.mul_neg, OF.mul_comm z.im z.re, OF.neg_add_cancel, OF.zero_mul]

theorem mul_eq_zero {z w : Cpx F} (h : z * w = 0) : z = 0 ∨ w = 0 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · right
    have h1 := congrArg (inv z * ·) h
    rw [← mul_assoc, mul_comm (inv z) z, mul_inv_cancel hz, one_mul, mul_zero] at h1
    exact h1

-- Power lemmas
theorem pow_zero (z : Cpx F) : pow z 0 = 1 := rfl
theorem pow_succ (z : Cpx F) (k : Nat) : pow z (k + 1) = pow z k * z := rfl
theorem pow_one (z : Cpx F) : pow z 1 = z := one_mul z

theorem pow_add (z : Cpx F) (m n : Nat) : pow z (m + n) = pow z m * pow z n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (z : Cpx F) (m n : Nat) : pow z (m * n) = pow (pow z m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem conj_pow (z : Cpx F) (k : Nat) : conj (pow z k) = pow (conj z) k := by
  induction k with
  | zero => exact conj_ofReal 1
  | succ m ih => rw [pow_succ, pow_succ, conj_mul, ih]

-- norm1 lemmas
theorem norm1_nonneg (z : Cpx F) : 0 ≤ norm1 z :=
  OF.add_nonneg (OF.abs_nonneg z.re) (OF.abs_nonneg z.im)

theorem norm1_zero : norm1 (0 : Cpx F) = 0 := by
  unfold norm1; change OF.abs (0 : F) + OF.abs (0 : F) = 0
  rw [OF.abs_zero, OF.add_zero]

theorem norm1_one : norm1 (1 : Cpx F) = 1 := by
  unfold norm1; change OF.abs (1 : F) + OF.abs (0 : F) = 1
  rw [OF.abs_one, OF.abs_zero, OF.add_zero]

theorem norm1_ofReal (r : F) : norm1 (ofReal r) = OF.abs r := by
  unfold norm1; change OF.abs r + OF.abs (0 : F) = OF.abs r
  rw [OF.abs_zero, OF.add_zero]

theorem norm1_conj (z : Cpx F) : norm1 (conj z) = norm1 z := by
  unfold norm1; change OF.abs z.re + OF.abs (-z.im) = OF.abs z.re + OF.abs z.im
  rw [OF.abs_neg]

theorem norm1_neg (z : Cpx F) : norm1 (-z) = norm1 z := by
  unfold norm1; change OF.abs (-z.re) + OF.abs (-z.im) = OF.abs z.re + OF.abs z.im
  rw [OF.abs_neg, OF.abs_neg]

theorem norm1_eq_zero {z : Cpx F} : norm1 z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold norm1 at h
    have hr0 : OF.abs z.re ≤ 0 := by
      have h1 := OF.add_le_add_right (OF.abs_nonneg z.im) (OF.abs z.re)
      rw [OF.zero_add, OF.add_comm (OF.abs z.im) (OF.abs z.re)] at h1
      exact OF.le_trans h1 (by rw [h]; exact OF.le_refl 0)
    have hr : z.re = 0 := OF.abs_eq_zero.mp (OF.le_antisymm hr0 (OF.abs_nonneg z.re))
    rw [hr, OF.abs_zero, OF.zero_add] at h
    exact ext hr (OF.abs_eq_zero.mp h)
  · intro h; subst h; exact norm1_zero

theorem norm1_add_le (z w : Cpx F) : norm1 (z + w) ≤ norm1 z + norm1 w := by
  unfold norm1
  have h1 := OF.abs_add_le z.re w.re
  have h2 := OF.abs_add_le z.im w.im
  have h := OF.add_le_add h1 h2
  have hr : (OF.abs z.re + OF.abs w.re) + (OF.abs z.im + OF.abs w.im) =
            (OF.abs z.re + OF.abs z.im) + (OF.abs w.re + OF.abs w.im) := by
    rw [OF.add_assoc, ← OF.add_assoc (OF.abs w.re) (OF.abs z.im) (OF.abs w.im),
        OF.add_comm (OF.abs w.re) (OF.abs z.im),
        OF.add_assoc (OF.abs z.im), ← OF.add_assoc]
  rw [hr] at h
  exact h

theorem norm1_mul_le (z w : Cpx F) : norm1 (z * w) ≤ norm1 z * norm1 w := by
  unfold norm1
  have h1 : OF.abs (z.re * w.re - z.im * w.im) ≤ OF.abs z.re * OF.abs w.re + OF.abs z.im * OF.abs w.im := by
    have ha := OF.abs_add_le (z.re * w.re) (-(z.im * w.im))
    rw [OF.abs_neg, OF.abs_mul, OF.abs_mul] at ha
    exact ha
  have h2 : OF.abs (z.re * w.im + z.im * w.re) ≤ OF.abs z.re * OF.abs w.im + OF.abs z.im * OF.abs w.re := by
    have ha := OF.abs_add_le (z.re * w.im) (z.im * w.re)
    rw [OF.abs_mul, OF.abs_mul] at ha
    exact ha
  have h := OF.add_le_add h1 h2
  have hexp : (OF.abs z.re + OF.abs z.im) * (OF.abs w.re + OF.abs w.im) =
      (OF.abs z.re * OF.abs w.re + OF.abs z.im * OF.abs w.im) +
      (OF.abs z.re * OF.abs w.im + OF.abs z.im * OF.abs w.re) := by
    rw [OF.right_distrib, OF.left_distrib, OF.left_distrib]
    rw [OF.add_assoc,
        ← OF.add_assoc (OF.abs z.re * OF.abs w.im) (OF.abs z.im * OF.abs w.re) (OF.abs z.im * OF.abs w.im),
        OF.add_comm (OF.abs z.re * OF.abs w.im) (OF.abs z.im * OF.abs w.re),
        OF.add_assoc (OF.abs z.im * OF.abs w.re),
        OF.add_comm (OF.abs z.re * OF.abs w.im) (OF.abs z.im * OF.abs w.im),
        ← OF.add_assoc (OF.abs z.im * OF.abs w.re) (OF.abs z.im * OF.abs w.im),
        OF.add_comm (OF.abs z.im * OF.abs w.re) (OF.abs z.im * OF.abs w.im),
        OF.add_assoc (OF.abs z.im * OF.abs w.im),
        OF.add_comm (OF.abs z.im * OF.abs w.re) (OF.abs z.re * OF.abs w.im),
        ← OF.add_assoc]
  rw [← hexp] at h
  exact h

theorem normSq_mul (z w : Cpx F) : normSq (z * w) = normSq z * normSq w := by
  have h : ofReal (normSq (z * w)) = ofReal (normSq z * normSq w) := by
    rw [ofReal_mul, ← mul_conj, ← mul_conj, ← mul_conj, conj_mul]
    rw [mul_assoc, ← mul_assoc w (conj z) (conj w), mul_comm w (conj z),
        mul_assoc (conj z) w (conj w), ← mul_assoc]
  exact congrArg Cpx.re h

theorem normSq_pow_one {z : Cpx F} (h : normSq z = 1) (k : Nat) : normSq (pow z k) = 1 := by
  induction k with
  | zero =>
    unfold normSq pow one
    simp only [OF.mul_one, OF.mul_zero, OF.add_zero]
  | succ m ih =>
    rw [pow_succ, normSq_mul, ih, h, OF.mul_one]

theorem abs_le_one_of_sq_le_one {a : F} (h : a * a ≤ 1) : OF.abs a ≤ 1 := by
  apply OF.le_of_not_lt
  intro hgt
  have h1 : (1 : F) < OF.abs a * OF.abs a := by
    have hmul := OF.mul_lt_mul_of_pos_left hgt (OF.lt_trans OF.zero_lt_one hgt)
    rw [OF.mul_one] at hmul
    exact OF.lt_trans hgt hmul
  rw [← OF.abs_mul, OF.abs_of_nonneg (OF.sq_nonneg a)] at h1
  exact OF.not_le_of_lt h1 h

theorem norm1_le_two_of_normSq_one {z : Cpx F} (h : normSq z = 1) : norm1 z ≤ OF.ofNat 2 := by
  unfold normSq at h
  have hr : z.re * z.re ≤ 1 := by
    have h1 := OF.add_le_add_right (OF.sq_nonneg z.im) (z.re * z.re)
    rw [OF.zero_add, OF.add_comm (z.im * z.im) (z.re * z.re)] at h1
    exact OF.le_trans h1 (by rw [h]; exact OF.le_refl 1)
  have hi : z.im * z.im ≤ 1 := by
    have h1 := OF.add_le_add_left (OF.sq_nonneg z.re) (z.im * z.im)
    rw [OF.add_zero, OF.add_comm (z.im * z.im) (z.re * z.re)] at h1
    exact OF.le_trans h1 (by rw [h]; exact OF.le_refl 1)
  have h2 : (OF.ofNat 2 : F) = 1 + 1 := by
    change (0 + 1) + 1 = 1 + 1; rw [OF.zero_add]
  rw [h2]
  exact OF.add_le_add (abs_le_one_of_sq_le_one hr) (abs_le_one_of_sq_le_one hi)

end Cpx

-- Primitive n-th root of unity in Cpx F
structure PrimRoot (F : Type) [OrderedField F] (n : Nat) (ω : Cpx F) : Prop where
  hn : 0 < n
  pow_n : Cpx.pow ω n = 1
  normSq_one : Cpx.normSq ω = 1
  prim : ∀ m : Nat, 0 < m → m < n → Cpx.pow ω m ≠ 1

-- ============================================================
-- Section 3: Finite Sums, Primitive Root Orthogonality, and R_n(I)
-- ============================================================

section FinOps

variable {F : Type} [OrderedField F]

def natSumF (f : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => natSumF f k + f k

def natSumC (f : Nat → Cpx F) : Nat → Cpx F
  | 0 => 0
  | k + 1 => natSumC f k + f k

def natMaxF (f : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => OF.fmax (natMaxF f k) (f k)

theorem natSumF_congr {f g : Nat → F} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    natSumF f n = natSumF g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSumF]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem natSumF_zero (n : Nat) : natSumF (fun _ => (0 : F)) n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natSumF, ih, OF.add_zero]

theorem natSumF_add (f g : Nat → F) (n : Nat) :
    natSumF (fun k => f k + g k) n = natSumF f n + natSumF g n := by
  induction n with
  | zero => exact (OF.add_zero 0).symm
  | succ m ih =>
    simp only [natSumF, ih]
    rw [OF.add_assoc, ← OF.add_assoc (natSumF g m) (f m) (g m),
        OF.add_comm (natSumF g m) (f m), OF.add_assoc (f m), ← OF.add_assoc]

theorem natSumF_mul_left (c : F) (f : Nat → F) (n : Nat) :
    natSumF (fun k => c * f k) n = c * natSumF f n := by
  induction n with
  | zero => exact (OF.mul_zero c).symm
  | succ m ih => simp only [natSumF, ih, OF.left_distrib]

theorem natSumF_mul_right (f : Nat → F) (c : F) (n : Nat) :
    natSumF (fun k => f k * c) n = natSumF f n * c := by
  induction n with
  | zero => exact (OF.zero_mul c).symm
  | succ m ih => simp only [natSumF, ih, OF.right_distrib]

theorem natSumF_nonneg {f : Nat → F} {n : Nat} (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ natSumF f n := by
  induction n with
  | zero => exact OF.le_refl 0
  | succ m ih =>
    exact OF.add_nonneg (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem natSumF_le {f g : Nat → F} {n : Nat} (h : ∀ k, k < n → f k ≤ g k) :
    natSumF f n ≤ natSumF g n := by
  induction n with
  | zero => exact OF.le_refl 0
  | succ m ih =>
    exact OF.add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem natSumF_const (c : F) (n : Nat) : natSumF (fun _ => c) n = OF.ofNat n * c := by
  induction n with
  | zero => exact (OF.zero_mul c).symm
  | succ m ih =>
    simp only [natSumF, ih, OF.ofNat]
    rw [OF.right_distrib, OF.one_mul]

theorem abs_natSumF_le (f : Nat → F) (n : Nat) :
    OF.abs (natSumF f n) ≤ natSumF (fun k => OF.abs (f k)) n := by
  induction n with
  | zero => rw [natSumF, natSumF, OF.abs_zero]; exact OF.le_refl 0
  | succ m ih =>
    simp only [natSumF]
    exact OF.le_trans (OF.abs_add_le _ _) (OF.add_le_add_right ih _)

theorem le_natSumF_of_nonneg {f : Nat → F} {n k : Nat} (hk : k < n)
    (hnn : ∀ j, j < n → 0 ≤ f j) : f k ≤ natSumF f n := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [natSumF]
    by_cases hkm : k = m
    · subst hkm
      have h1 := OF.add_le_add_right (natSumF_nonneg (fun j hj => hnn j (Nat.lt_succ_of_lt hj))) (f k)
      rw [OF.zero_add] at h1; exact h1
    · have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
      have h1 := ih hlt (fun j hj => hnn j (Nat.lt_succ_of_lt hj))
      have h2 := OF.add_le_add_left (hnn m (Nat.lt_succ_self m)) (natSumF f m)
      rw [OF.add_zero] at h2
      exact OF.le_trans h1 h2

theorem natSumF_swap (f : Nat → Nat → F) (m n : Nat) :
    natSumF (fun i => natSumF (fun j => f i j) n) m =
    natSumF (fun j => natSumF (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [natSumF]; exact (natSumF_zero n).symm
  | succ k ih =>
    simp only [natSumF, ih, ← natSumF_add]

theorem natSumF_eq_single {f : Nat → F} {n j : Nat} (hj : j < n)
    (hz : ∀ k, k < n → k ≠ j → f k = 0) : natSumF f n = f j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    simp only [natSumF]
    by_cases hjm : j = m
    · subst hjm
      have h0 : natSumF f j = 0 := by
        rw [natSumF_congr (fun k hk => hz k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk)), natSumF_zero]
      rw [h0, OF.zero_add]
    · have hlt : j < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjm
      rw [ih hlt (fun k hk hne => hz k (Nat.lt_succ_of_lt hk) hne),
          hz m (Nat.lt_succ_self m) (Ne.symm hjm), OF.add_zero]

-- Complex finite sums
theorem natSumC_congr {f g : Nat → Cpx F} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    natSumC f n = natSumC g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSumC]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem natSumC_zero (n : Nat) : natSumC (fun _ => (0 : Cpx F)) n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natSumC, ih, Cpx.add_zero]

theorem natSumC_add (f g : Nat → Cpx F) (n : Nat) :
    natSumC (fun k => f k + g k) n = natSumC f n + natSumC g n := by
  induction n with
  | zero => exact (Cpx.add_zero 0).symm
  | succ m ih =>
    simp only [natSumC, ih]
    rw [Cpx.add_assoc, ← Cpx.add_assoc (natSumC g m) (f m) (g m),
        Cpx.add_comm (natSumC g m) (f m), Cpx.add_assoc (f m), ← Cpx.add_assoc]

theorem natSumC_mul_left (c : Cpx F) (f : Nat → Cpx F) (n : Nat) :
    natSumC (fun k => c * f k) n = c * natSumC f n := by
  induction n with
  | zero => exact (Cpx.mul_zero c).symm
  | succ m ih => simp only [natSumC, ih, Cpx.left_distrib]

theorem natSumC_mul_right (f : Nat → Cpx F) (c : Cpx F) (n : Nat) :
    natSumC (fun k => f k * c) n = natSumC f n * c := by
  induction n with
  | zero => exact (Cpx.zero_mul c).symm
  | succ m ih => simp only [natSumC, ih, Cpx.right_distrib]

theorem natSumC_conj (f : Nat → Cpx F) (n : Nat) :
    Cpx.conj (natSumC f n) = natSumC (fun k => Cpx.conj (f k)) n := by
  induction n with
  | zero => exact Cpx.conj_ofReal 0
  | succ m ih => simp only [natSumC, Cpx.conj_add, ih]

theorem natSumC_ofReal (f : Nat → F) (n : Nat) :
    natSumC (fun k => Cpx.ofReal (f k)) n = Cpx.ofReal (natSumF f n) := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natSumC, natSumF, ih, Cpx.ofReal_add]

theorem natSumC_const (c : Cpx F) (n : Nat) :
    natSumC (fun _ => c) n = Cpx.ofReal (OF.ofNat n) * c := by
  induction n with
  | zero => exact (Cpx.zero_mul c).symm
  | succ m ih =>
    simp only [natSumC, ih, OF.ofNat, Cpx.ofReal_add, Cpx.right_distrib]
    change Cpx.ofReal (OF.ofNat m) * c + c = Cpx.ofReal (OF.ofNat m) * c + (1 : Cpx F) * c
    rw [Cpx.one_mul]

theorem natSumC_swap (f : Nat → Nat → Cpx F) (m n : Nat) :
    natSumC (fun i => natSumC (fun j => f i j) n) m =
    natSumC (fun j => natSumC (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [natSumC]; exact (natSumC_zero n).symm
  | succ k ih => simp only [natSumC, ih, ← natSumC_add]

theorem natSumC_eq_single {f : Nat → Cpx F} {n j : Nat} (hj : j < n)
    (hz : ∀ k, k < n → k ≠ j → f k = 0) : natSumC f n = f j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    simp only [natSumC]
    by_cases hjm : j = m
    · subst hjm
      have h0 : natSumC f j = 0 := by
        rw [natSumC_congr (fun k hk => hz k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk)), natSumC_zero]
      rw [h0, Cpx.zero_add]
    · have hlt : j < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjm
      rw [ih hlt (fun k hk hne => hz k (Nat.lt_succ_of_lt hk) hne),
          hz m (Nat.lt_succ_self m) (Ne.symm hjm), Cpx.add_zero]

theorem norm1_natSumC_le (f : Nat → Cpx F) (n : Nat) :
    Cpx.norm1 (natSumC f n) ≤ natSumF (fun k => Cpx.norm1 (f k)) n := by
  induction n with
  | zero => simp only [natSumC, natSumF, Cpx.norm1_zero]; exact OF.le_refl 0
  | succ m ih =>
    simp only [natSumC, natSumF]
    exact OF.le_trans (Cpx.norm1_add_le _ _) (OF.add_le_add_right ih _)

-- Reindexing a sum by an involution / bijection on {0, ..., n-1}
theorem natSumC_shift_mod (f : Nat → Cpx F) (n s : Nat) (hn : 0 < n) :
    natSumC (fun k => f ((k + s) % n)) n = natSumC (fun k => f (k % n)) n := by
  -- Prove for s = 1 first, then induct on s
  have h1 : ∀ g : Nat → Cpx F,
      natSumC (fun k => g ((k + 1) % n)) n = natSumC (fun k => g (k % n)) n := by
    intro g
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ m =>
      have hsplit : ∀ d, d ≤ m →
          natSumC (fun k => g ((k + 1) % (m + 1))) d + g 0 =
          natSumC (fun k => g (k % (m + 1))) (d + 1) := by
        intro d hd
        induction d with
        | zero =>
          simp only [natSumC, Cpx.zero_add, Nat.zero_mod]
        | succ r ihr =>
          change natSumC (fun k => g ((k + 1) % (m + 1))) r + g ((r + 1) % (m + 1)) + g 0 =
                 natSumC (fun k => g (k % (m + 1))) (r + 1) + g ((r + 1) % (m + 1))
          rw [Cpx.add_assoc, Cpx.add_comm (g ((r + 1) % (m + 1))) (g 0),
              ← Cpx.add_assoc, ihr (Nat.le_of_succ_le hd)]
      have hm := hsplit m (Nat.le_refl m)
      have hlast : (m + 1) % (m + 1) = 0 := Nat.mod_self (m + 1)
      change natSumC (fun k => g ((k + 1) % (m + 1))) m + g ((m + 1) % (m + 1)) = _
      rw [hlast]
      exact hm
  induction s with
  | zero => exact natSumC_congr (fun k _ => by simp)
  | succ r ih =>
    have hstep : natSumC (fun k => f ((k + (r + 1)) % n)) n =
                 natSumC (fun k => f ((((k + 1) % n) + r) % n)) n := by
      apply natSumC_congr
      intro k _
      have heq : (k + (r + 1)) % n = ((k + 1) % n + r) % n := by
        have h1 : k + (r + 1) = (k + 1) + r := by omega
        rw [h1, Nat.add_mod (k + 1) r, Nat.add_mod ((k + 1) % n) r, Nat.mod_mod]
      rw [heq]
    rw [hstep, h1 (fun j => f ((j + r) % n))]
    have h2 : natSumC (fun k => f ((k % n + r) % n)) n = natSumC (fun k => f ((k + r) % n)) n := by
      apply natSumC_congr; intro k _; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2, ih]

theorem natSumC_rev_mod (f : Nat → Cpx F) (n : Nat) (hn : 0 < n) :
    natSumC (fun k => f ((n - k) % n)) n = natSumC (fun k => f (k % n)) n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    -- Split off k = 0 (where (m+1 - 0) % (m+1) = 0) and reverse 1..m
    have hrev : ∀ d, d ≤ m →
        natSumC (fun k => f (m - k)) d = natSumC (fun k => f (m - d + 1 + k)) d := by
      intro d hd
      induction d with
      | zero => rfl
      | succ r ihr =>
        have hr : r ≤ m := Nat.le_of_succ_le hd
        have hshift : ∀ a s, natSumC (fun k => f (a + k)) (s + 1) =
            f a + natSumC (fun k => f (a + 1 + k)) s := by
          intro a s
          induction s with
          | zero => simp only [natSumC, Nat.add_zero, Cpx.zero_add, Cpx.add_zero]
          | succ t iht =>
            change natSumC (fun k => f (a + k)) (t + 1) + f (a + (t + 1)) =
                   f a + (natSumC (fun k => f (a + 1 + k)) t + f (a + 1 + t))
            rw [iht, Cpx.add_assoc]
            rw [show a + (t + 1) = a + 1 + t by omega]
        have hstep : natSumC (fun k => f (m - (r + 1) + 1 + k)) (r + 1) =
            f (m - r) + natSumC (fun k => f (m - r + 1 + k)) r := by
          rw [hshift (m - (r + 1) + 1) r]
          have h1 : m - (r + 1) + 1 = m - r := by omega
          rw [h1]
        rw [hstep]
        change natSumC (fun k => f (m - k)) r + f (m - r) = _
        rw [Cpx.add_comm, ihr hr]
    have hsplit : ∀ g : Nat → Cpx F,
        natSumC g (m + 1) = g 0 + natSumC (fun k => g (k + 1)) m := by
      intro g
      have hs : ∀ s, natSumC g (s + 1) = g 0 + natSumC (fun k => g (k + 1)) s := by
        intro s
        induction s with
        | zero => simp only [natSumC, Cpx.zero_add, Cpx.add_zero]
        | succ t iht =>
          change natSumC g (t + 1) + g (t + 1) = g 0 + (natSumC (fun k => g (k + 1)) t + g (t + 1))
          rw [iht, Cpx.add_assoc]
      exact hs m
    rw [hsplit (fun k => f ((m + 1 - k) % (m + 1))),
        hsplit (fun k => f (k % (m + 1)))]
    have h0 : (m + 1 - 0) % (m + 1) = 0 % (m + 1) := by simp
    rw [h0]
    congr 1
    have hl : natSumC (fun k => f ((m + 1 - (k + 1)) % (m + 1))) m =
              natSumC (fun k => f (m - k)) m := by
      apply natSumC_congr; intro k hk
      have h1 : m + 1 - (k + 1) = m - k := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hr : natSumC (fun k => f ((k + 1) % (m + 1))) m =
              natSumC (fun k => f (m - m + 1 + k)) m := by
      apply natSumC_congr; intro k hk
      have h1 : m - m + 1 + k = k + 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [hl, hr]
    exact hrev m (Nat.le_refl m)

-- natMaxF lemmas
theorem natMaxF_nonneg (f : Nat → F) (n : Nat) : 0 ≤ natMaxF f n := by
  induction n with
  | zero => exact OF.le_refl 0
  | succ m ih => exact OF.le_trans ih (OF.le_fmax_left _ _)

theorem le_natMaxF {f : Nat → F} {n k : Nat} (hk : k < n) : f k ≤ natMaxF f n := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [natMaxF]
    by_cases hkm : k = m
    · subst hkm; exact OF.le_fmax_right _ _
    · exact OF.le_trans (ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm)) (OF.le_fmax_left _ _)

theorem natMaxF_le {f : Nat → F} {n : Nat} {b : F} (hb : 0 ≤ b)
    (h : ∀ k, k < n → f k ≤ b) : natMaxF f n ≤ b := by
  induction n with
  | zero => exact hb
  | succ m ih =>
    exact OF.fmax_le (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

-- PrimRoot orthogonality lemmas
theorem PrimRoot.pow_mod {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) (k : Nat) :
    Cpx.pow ω (k % n) = Cpx.pow ω k := by
  have hdiv := Nat.div_add_mod k n
  conv => rhs; rw [← hdiv]
  rw [Cpx.pow_add, Cpx.pow_mul, hω.pow_n]
  have h1 : ∀ q : Nat, Cpx.pow (1 : Cpx F) q = 1 := by
    intro q; induction q with
    | zero => rfl
    | succ r ihr => rw [Cpx.pow_succ, ihr, Cpx.one_mul]
  rw [h1, Cpx.one_mul]

theorem PrimRoot.conj_mul_self {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) :
    ω * Cpx.conj ω = 1 := by
  rw [Cpx.mul_conj, hω.normSq_one]; rfl

theorem PrimRoot.conj_eq_pow {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) :
    Cpx.conj ω = Cpx.pow ω (n - 1) := by
  have h1 : ω * Cpx.pow ω (n - 1) = 1 := by
    rw [Cpx.mul_comm, ← Cpx.pow_succ, Nat.sub_add_cancel hω.hn, hω.pow_n]
  have h2 := congrArg (Cpx.conj ω * ·) h1
  rw [← Cpx.mul_assoc, Cpx.mul_comm (Cpx.conj ω) ω, hω.conj_mul_self,
      Cpx.one_mul, Cpx.mul_one] at h2
  exact h2.symm

theorem PrimRoot.pow_conj {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) (m k : Nat) :
    Cpx.pow (Cpx.conj ω) (m * k) = Cpx.pow ω (((n - m % n) % n) * k) := by
  rw [hω.conj_eq_pow, ← Cpx.pow_mul, ← hω.pow_mod, ← hω.pow_mod ((n - m % n) % n * k)]
  congr 1
  have hn := hω.hn
  have hmod1 : ((n - 1) * (m * k) + m * k) % n = 0 := by
    have heq : (n - 1) * (m * k) + m * k = n * (m * k) := by
      have h1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      conv => rhs; rw [h1]
      rw [Nat.add_mul, Nat.one_mul]
    rw [heq, Nat.mul_mod_right]
  have hmod2 : (((n - m % n) % n) * k + m * k) % n = 0 := by
    have h1 : ((n - m % n) % n * k + m * k) % n = ((n - m % n) * k + (m % n) * k) % n := by
      rw [Nat.add_mod, Nat.mul_mod ((n - m % n) % n) k, Nat.mod_mod, ← Nat.mul_mod (n - m % n) k,
          Nat.mul_mod m k, Nat.add_mod ((n - m % n) * k) ((m % n) * k),
          Nat.mul_mod (m % n) k, Nat.mod_mod]
    rw [h1, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt m hn)), Nat.mul_mod_right]
  have hlt1 := Nat.mod_lt ((n - 1) * (m * k)) hn
  have hlt2 := Nat.mod_lt ((n - m % n) % n * k) hn
  have hmk := Nat.mod_lt (m * k) hn
  have heq1 : ((n - 1) * (m * k) % n + m * k % n) % n = 0 := by rw [← Nat.add_mod, hmod1]
  have heq2 : ((n - m % n) % n * k % n + m * k % n) % n = 0 := by rw [← Nat.add_mod, hmod2]
  have hcancel : ∀ a b c : Nat, a < n → b < n → c < n →
      (a + c) % n = 0 → (b + c) % n = 0 → a = b := by
    intro a b c ha hb hc h1 h2
    have haux : ∀ x : Nat, x < n → (x + c) % n = 0 → x + c = 0 ∨ x + c = n := by
      intro x hx hxc
      by_cases hlt : x + c < n
      · left; rw [Nat.mod_eq_of_lt hlt] at hxc; exact hxc
      · right
        have hsub : (x + c - n) < n := by omega
        have hmod : (x + c - n) % n = 0 := by
          have hadd : x + c = (x + c - n) + n := by omega
          rw [hadd, Nat.add_mod_right] at hxc; exact hxc
        rw [Nat.mod_eq_of_lt hsub] at hmod; omega
    rcases haux a ha h1 with ha0 | han <;> rcases haux b hb h2 with hb0 | hbn <;> omega
  exact hcancel _ _ _ hlt1 hlt2 hmk heq1 heq2

theorem PrimRoot.geom_sum_zero {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω)
    {m : Nat} (hm1 : 0 < m) (hm2 : m < n) :
    natSumC (fun k => Cpx.pow ω (m * k)) n = 0 := by
  let z := Cpx.pow ω m
  have hz_ne : z ≠ 1 := hω.prim m hm1 hm2
  have hz_n : Cpx.pow z n = 1 := by
    rw [← Cpx.pow_mul, Nat.mul_comm, Cpx.pow_mul, hω.pow_n]
    have h1 : ∀ q : Nat, Cpx.pow (1 : Cpx F) q = 1 := by
      intro q; induction q with
      | zero => rfl
      | succ r ihr => rw [Cpx.pow_succ, ihr, Cpx.one_mul]
    exact h1 m
  let S := natSumC (fun k => Cpx.pow z k) n
  have hS_eq : natSumC (fun k => Cpx.pow ω (m * k)) n = S := by
    apply natSumC_congr; intro k _; exact Cpx.pow_mul ω m k
  rw [hS_eq]
  have htelesc : (z - 1) * S = Cpx.pow z n - 1 := by
    have haux : ∀ d, (z - 1) * natSumC (fun k => Cpx.pow z k) d = Cpx.pow z d - 1 := by
      intro d
      induction d with
      | zero =>
        simp only [natSumC, Cpx.mul_zero, Cpx.pow_zero, Cpx.sub_eq_add_neg, Cpx.add_neg_cancel]
      | succ r ihr =>
        simp only [natSumC, Cpx.left_distrib, ihr]
        rw [Cpx.sub_mul, Cpx.one_mul, Cpx.mul_comm z (Cpx.pow z r), ← Cpx.pow_succ]
        simp only [Cpx.sub_eq_add_neg]
        rw [Cpx.add_assoc, Cpx.add_comm (-(1 : Cpx F)) (Cpx.pow z (r + 1) + -Cpx.pow z r),
            ← Cpx.add_assoc, ← Cpx.add_assoc,
            Cpx.add_comm (Cpx.pow z r) (Cpx.pow z (r + 1)),
            Cpx.add_assoc (Cpx.pow z (r + 1)) (Cpx.pow z r) (-Cpx.pow z r),
            Cpx.add_neg_cancel, Cpx.add_zero]
    exact haux n
  rw [hz_n] at htelesc
  have h11 : (1 : Cpx F) - 1 = 0 := Cpx.add_neg_cancel 1
  rw [h11] at htelesc
  rcases Cpx.mul_eq_zero htelesc with h0 | h0
  · exfalso
    have h1 := congrArg (· + 1) h0
    rw [Cpx.sub_eq_add_neg, Cpx.add_assoc, Cpx.neg_add_cancel, Cpx.add_zero, Cpx.zero_add] at h1
    exact hz_ne h1
  · exact h0

theorem PrimRoot.orthogonality {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω)
    (a b : Nat) (ha : a < n) (hb : b < n) :
    natSumC (fun k => Cpx.pow ω (a * k) * Cpx.pow (Cpx.conj ω) (b * k)) n =
      if a = b then Cpx.ofReal (OF.ofNat n) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have h1 : natSumC (fun k => Cpx.pow ω (a * k) * Cpx.pow (Cpx.conj ω) (a * k)) n =
              natSumC (fun _ => (1 : Cpx F)) n := by
      apply natSumC_congr; intro k _
      rw [← Cpx.conj_pow, Cpx.mul_conj, Cpx.normSq_pow_one hω.normSq_one]; rfl
    rw [h1, natSumC_const, Cpx.mul_one]
  · simp only [hab, ite_false]
    have hterm : ∀ k, Cpx.pow ω (a * k) * Cpx.pow (Cpx.conj ω) (b * k) =
        Cpx.pow ω (((a + (n - b) % n) % n) * k) := by
      intro k
      rw [hω.pow_conj, Nat.mod_eq_of_lt hb,
          ← Cpx.pow_add, ← Nat.add_mul, ← hω.pow_mod, ← hω.pow_mod (((a + (n - b) % n) % n) * k)]
      congr 1
      rw [Nat.mul_mod (a + (n - b) % n) k, Nat.mul_mod ((a + (n - b) % n) % n) k, Nat.mod_mod]
    rw [natSumC_congr (fun k _ => hterm k)]
    have hm1 : 0 < (a + (n - b) % n) % n := by
      by_cases hb0 : b = 0
      · subst hb0; simp [Nat.mod_self, Nat.mod_eq_of_lt ha]; omega
      · have hnb : (n - b) % n = n - b := Nat.mod_eq_of_lt (by omega)
        rw [hnb]
        by_cases hlt : a < b
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have hsub : a + (n - b) = (a - b) + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hm2 : (a + (n - b) % n) % n < n := Nat.mod_lt _ hω.hn
    exact hω.geom_sum_zero hm1 hm2

theorem PrimRoot.pow_half_eq_neg_one {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω)
    (heven : n % 2 = 0) : Cpx.pow ω (n / 2) = -1 := by
  have hpos : 0 < n / 2 := by have := hω.hn; omega
  have hlt : n / 2 < n := by have := hω.hn; omega
  have hne : Cpx.pow ω (n / 2) ≠ 1 := hω.prim (n / 2) hpos hlt
  have hsq : Cpx.pow ω (n / 2) * Cpx.pow ω (n / 2) = 1 := by
    rw [← Cpx.pow_add]
    have hadd : n / 2 + n / 2 = n := by omega
    rw [hadd, hω.pow_n]
  have hfac : (Cpx.pow ω (n / 2) - 1) * (Cpx.pow ω (n / 2) + 1) = 0 := by
    rw [Cpx.sub_mul, Cpx.left_distrib, Cpx.one_mul, Cpx.mul_one, hsq]
    have hneg : -(Cpx.pow ω (n / 2) + 1) = -Cpx.pow ω (n / 2) + -(1 : Cpx F) := by
      ext <;> exact OF.neg_add _ _
    simp only [Cpx.sub_eq_add_neg, hneg]
    rw [Cpx.add_assoc, ← Cpx.add_assoc (Cpx.pow ω (n / 2)) (-Cpx.pow ω (n / 2)) (-(1 : Cpx F)),
        Cpx.add_neg_cancel, Cpx.zero_add, Cpx.add_neg_cancel]
  rcases Cpx.mul_eq_zero hfac with h0 | h0
  · exfalso
    have h1 := congrArg (· + 1) h0
    rw [Cpx.sub_eq_add_neg, Cpx.add_assoc, Cpx.neg_add_cancel, Cpx.add_zero, Cpx.zero_add] at h1
    exact hne h1
  · have h1 := congrArg (· + -(1 : Cpx F)) h0
    rw [Cpx.add_assoc, Cpx.add_neg_cancel, Cpx.add_zero, Cpx.zero_add] at h1
    exact h1

-- ============================================================
-- Section 3B: The n-Cyclic Refined Neutrosophic Real Ring R_n(I)
-- ============================================================

structure CyclicRing (F : Type) (n : Nat) where
  a0 : F
  ac : Fin n → F

namespace CyclicRing

variable {F : Type} [OrderedField F] {n : Nat}

def zero : CyclicRing F n := ⟨0, fun _ => 0⟩
def one : CyclicRing F n := ⟨1, fun _ => 0⟩
def ofScalar (r : F) : CyclicRing F n := ⟨r, fun _ => 0⟩
def add (x y : CyclicRing F n) : CyclicRing F n := ⟨x.a0 + y.a0, fun k => x.ac k + y.ac k⟩
def neg (x : CyclicRing F n) : CyclicRing F n := ⟨-x.a0, fun k => -x.ac k⟩
def sub (x y : CyclicRing F n) : CyclicRing F n := ⟨x.a0 - y.a0, fun k => x.ac k - y.ac k⟩
def smul (r : F) (x : CyclicRing F n) : CyclicRing F n := ⟨r * x.a0, fun k => r * x.ac k⟩

def mul (x y : CyclicRing F n) : CyclicRing F n :=
  ⟨x.a0 * y.a0,
   fun r =>
     x.a0 * y.ac r + y.a0 * x.ac r +
     natSumF (fun j =>
       if hj : j < n then
         x.ac ⟨j, hj⟩ * y.ac ⟨(r.val + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩
       else 0) n⟩

def star (x : CyclicRing F n) : CyclicRing F n :=
  ⟨x.a0, fun k => x.ac ⟨(n - k.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩⟩

def coeffNorm (x : CyclicRing F n) : F :=
  OF.abs x.a0 + natSumF (fun k => if hk : k < n then OF.abs (x.ac ⟨k, hk⟩) else 0) n

def pow (x : CyclicRing F n) : Nat → CyclicRing F n
  | 0 => one
  | k + 1 => mul (pow x k) x

instance : Zero (CyclicRing F n) := ⟨CyclicRing.zero⟩
instance : One (CyclicRing F n) := ⟨CyclicRing.one⟩
instance : Add (CyclicRing F n) := ⟨CyclicRing.add⟩
instance : Neg (CyclicRing F n) := ⟨CyclicRing.neg⟩
instance : Sub (CyclicRing F n) := ⟨CyclicRing.sub⟩
instance : Mul (CyclicRing F n) := ⟨CyclicRing.mul⟩

omit [OrderedField F] in
@[ext] theorem ext {x y : CyclicRing F n} (h0 : x.a0 = y.a0) (hc : ∀ k, x.ac k = y.ac k) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact ⟨h0, funext hc⟩

theorem add_assoc (x y z : CyclicRing F n) : (x + y) + z = x + (y + z) := by
  ext k
  · exact OF.add_assoc _ _ _
  · exact OF.add_assoc _ _ _

theorem add_comm (x y : CyclicRing F n) : x + y = y + x := by
  ext k
  · exact OF.add_comm _ _
  · exact OF.add_comm _ _

theorem zero_add (x : CyclicRing F n) : 0 + x = x := by
  ext k
  · exact OF.zero_add _
  · exact OF.zero_add _

theorem add_zero (x : CyclicRing F n) : x + 0 = x := by
  ext k
  · exact OF.add_zero _
  · exact OF.add_zero _

theorem neg_add_cancel (x : CyclicRing F n) : (-x) + x = 0 := by
  ext k
  · exact OF.neg_add_cancel _
  · exact OF.neg_add_cancel _

theorem add_neg_cancel (x : CyclicRing F n) : x + (-x) = 0 := by
  ext k
  · exact OF.add_neg_cancel _
  · exact OF.add_neg_cancel _

theorem sub_eq_add_neg (x y : CyclicRing F n) : x - y = x + (-y) := rfl

theorem sub_self (x : CyclicRing F n) : x - x = 0 := add_neg_cancel x

theorem smul_zero (r : F) : smul r (0 : CyclicRing F n) = 0 := by
  ext k
  · exact OF.mul_zero r
  · exact OF.mul_zero r

theorem zero_smul (x : CyclicRing F n) : smul (0 : F) x = 0 := by
  ext k
  · exact OF.zero_mul _
  · exact OF.zero_mul _

theorem one_smul (x : CyclicRing F n) : smul (1 : F) x = x := by
  ext k
  · exact OF.one_mul _
  · exact OF.one_mul _

theorem smul_add (r : F) (x y : CyclicRing F n) : smul r (x + y) = smul r x + smul r y := by
  ext k
  · exact OF.left_distrib _ _ _
  · exact OF.left_distrib _ _ _

theorem add_smul (r s : F) (x : CyclicRing F n) : smul (r + s) x = smul r x + smul s x := by
  ext k
  · exact OF.right_distrib _ _ _
  · exact OF.right_distrib _ _ _

theorem smul_smul (r s : F) (x : CyclicRing F n) : smul r (smul s x) = smul (r * s) x := by
  ext k
  · exact (OF.mul_assoc _ _ _).symm
  · exact (OF.mul_assoc _ _ _).symm

theorem smul_eq_ofScalar_mul (r : F) (x : CyclicRing F n) : smul r x = ofScalar r * x := by
  ext k
  · rfl
  · change r * x.ac k = r * x.ac k + x.a0 * 0 + natSumF _ n
    rw [OF.mul_zero, OF.add_zero]
    have h0 : natSumF (fun j =>
      if hj : j < n then
        (ofScalar r : CyclicRing F n).ac ⟨j, hj⟩ *
        x.ac ⟨(k.val + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
      else 0) n = 0 := by
      rw [natSumF_congr (g := fun _ => (0 : F)) (fun j hj => by
        simp only [ofScalar, hj, dite_true]; exact OF.zero_mul _), natSumF_zero]
    rw [h0, OF.add_zero]

omit [OrderedField F] in
theorem star_star (x : CyclicRing F n) : star (star x) = x := by
  ext k
  · rfl
  · change x.ac ⟨(n - (n - k.val) % n) % n, _⟩ = x.ac k
    congr 1; apply Fin.ext; dsimp
    have hk := k.isLt
    by_cases h0 : k.val = 0
    · simp [h0]
    · have h1 : (n - k.val) % n = n - k.val := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : n - (n - k.val) = k.val := by omega
      rw [h2, Nat.mod_eq_of_lt hk]

omit [OrderedField F] in
theorem star_eq_id_le2 (hn : n ≤ 2) (x : CyclicRing F n) : star x = x := by
  ext k
  · rfl
  · change x.ac ⟨(n - k.val) % n, _⟩ = x.ac k
    congr 1; apply Fin.ext; dsimp
    have hk := k.isLt
    by_cases h0 : k.val = 0
    · simp [h0]
    · have hn2 : n = 2 := by omega
      have hk1 : k.val = 1 := by omega
      simp [hn2, hk1]

-- coeffNorm lemmas
theorem coeffNorm_nonneg (x : CyclicRing F n) : 0 ≤ coeffNorm x :=
  OF.add_nonneg (OF.abs_nonneg x.a0) (natSumF_nonneg (fun k hk => by simp [hk, OF.abs_nonneg]))

theorem coeffNorm_zero : coeffNorm (0 : CyclicRing F n) = 0 := by
  unfold coeffNorm
  change OF.abs (0 : F) + natSumF (fun k => if hk : k < n then OF.abs (0 : F) else 0) n = 0
  rw [OF.abs_zero, OF.zero_add,
      natSumF_congr (g := fun _ => (0 : F)) (fun k hk => by simp only [hk, dite_true]),
      natSumF_zero]

theorem coeffNorm_one : coeffNorm (1 : CyclicRing F n) = 1 := by
  unfold coeffNorm
  change OF.abs (1 : F) + natSumF (fun k => if hk : k < n then OF.abs (0 : F) else 0) n = 1
  rw [OF.abs_one,
      natSumF_congr (g := fun _ => (0 : F)) (fun k hk => by simp only [hk, dite_true]; exact OF.abs_zero),
      natSumF_zero, OF.add_zero]

theorem coeffNorm_neg (x : CyclicRing F n) : coeffNorm (-x) = coeffNorm x := by
  unfold coeffNorm
  change OF.abs (-x.a0) + natSumF (fun k => if hk : k < n then OF.abs (-x.ac ⟨k, hk⟩) else 0) n = _
  rw [OF.abs_neg]
  congr 1
  exact natSumF_congr (fun k hk => by simp [hk, OF.abs_neg])

theorem coeffNorm_eq_zero {x : CyclicRing F n} : coeffNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold coeffNorm at h
    have hs_nn : 0 ≤ natSumF (fun k => if hk : k < n then OF.abs (x.ac ⟨k, hk⟩) else 0) n :=
      natSumF_nonneg (fun k hk => by simp [hk, OF.abs_nonneg])
    have ha0_le : OF.abs x.a0 ≤ 0 := by
      have h1 := OF.add_le_add_left hs_nn (OF.abs x.a0)
      rw [OF.add_zero, h] at h1; exact h1
    have ha0 : x.a0 = 0 := OF.abs_eq_zero.mp (OF.le_antisymm ha0_le (OF.abs_nonneg x.a0))
    rw [ha0, OF.abs_zero, OF.zero_add] at h
    ext k
    · exact ha0
    · have hk_le : OF.abs (x.ac k) ≤ 0 := by
        have h1 := le_natSumF_of_nonneg (f := fun j => if hj : j < n then OF.abs (x.ac ⟨j, hj⟩) else 0)
          k.isLt (fun j hj => by simp [hj, OF.abs_nonneg])
        simp only [k.isLt, dite_true, h] at h1
        exact h1
      exact OF.abs_eq_zero.mp (OF.le_antisymm hk_le (OF.abs_nonneg _))
  · intro h; subst h; exact coeffNorm_zero

theorem coeffNorm_add_le (x y : CyclicRing F n) :
    coeffNorm (x + y) ≤ coeffNorm x + coeffNorm y := by
  unfold coeffNorm
  have h0 := OF.abs_add_le x.a0 y.a0
  have hs : natSumF (fun k => if hk : k < n then OF.abs (x.ac ⟨k, hk⟩ + y.ac ⟨k, hk⟩) else 0) n ≤
      natSumF (fun k => if hk : k < n then OF.abs (x.ac ⟨k, hk⟩) else 0) n +
      natSumF (fun k => if hk : k < n then OF.abs (y.ac ⟨k, hk⟩) else 0) n := by
    rw [← natSumF_add]
    exact natSumF_le (fun k hk => by simp [hk, OF.abs_add_le])
  have h := OF.add_le_add h0 hs
  have hr : (OF.abs x.a0 + OF.abs y.a0) +
      (natSumF (fun k => if hk : k < n then OF.abs (x.ac ⟨k, hk⟩) else 0) n +
       natSumF (fun k => if hk : k < n then OF.abs (y.ac ⟨k, hk⟩) else 0) n) =
      (OF.abs x.a0 + natSumF (fun k => if hk : k < n then OF.abs (x.ac ⟨k, hk⟩) else 0) n) +
      (OF.abs y.a0 + natSumF (fun k => if hk : k < n then OF.abs (y.ac ⟨k, hk⟩) else 0) n) := by
    rw [OF.add_assoc, ← OF.add_assoc (OF.abs y.a0), OF.add_comm (OF.abs y.a0),
        OF.add_assoc, ← OF.add_assoc]
  rw [hr] at h
  exact h

theorem coeffNorm_smul (r : F) (x : CyclicRing F n) :
    coeffNorm (smul r x) = OF.abs r * coeffNorm x := by
  unfold coeffNorm smul
  simp only [OF.abs_mul]
  rw [OF.left_distrib]
  congr 1
  rw [← natSumF_mul_left]
  exact natSumF_congr (fun k hk => by simp only [hk, dite_true])

theorem coeffNorm_mul_le (x y : CyclicRing F n) :
    coeffNorm (x * y) ≤ coeffNorm x * coeffNorm y := by
  unfold coeffNorm
  let Sx := natSumF (fun k => if hk : k < n then OF.abs (x.ac ⟨k, hk⟩) else 0) n
  let Sy := natSumF (fun k => if hk : k < n then OF.abs (y.ac ⟨k, hk⟩) else 0) n
  have h0 : OF.abs (x * y).a0 = OF.abs x.a0 * OF.abs y.a0 := OF.abs_mul x.a0 y.a0
  -- Bound the convolution sum
  have hconv : natSumF (fun r => if hr : r < n then
      OF.abs (natSumF (fun j =>
        if hj : j < n then
          x.ac ⟨j, hj⟩ * y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩
        else 0) n) else 0) n ≤ Sx * Sy := by
    have hle1 : natSumF (fun r => if hr : r < n then
        OF.abs (natSumF (fun j =>
          if hj : j < n then
            x.ac ⟨j, hj⟩ * y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩
          else 0) n) else 0) n ≤
        natSumF (fun r => natSumF (fun j =>
          if hr : r < n then
            if hj : j < n then
              OF.abs (x.ac ⟨j, hj⟩) * OF.abs (y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩)
            else 0
          else 0) n) n := by
      apply natSumF_le; intro r hr
      simp only [hr, dite_true]
      refine OF.le_trans (abs_natSumF_le _ n) (natSumF_le ?_)
      intro j hj
      simp only [hj, dite_true, OF.abs_mul]
      exact OF.le_refl _
    refine OF.le_trans hle1 ?_
    rw [natSumF_swap]
    have hinner : ∀ j, j < n →
        natSumF (fun r =>
          if hr : r < n then
            if hj : j < n then
              OF.abs (x.ac ⟨j, hj⟩) * OF.abs (y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩)
            else 0
          else 0) n =
        (if hj : j < n then OF.abs (x.ac ⟨j, hj⟩) else 0) * Sy := by
      intro j hj
      simp only [hj, dite_true]
      have hpull : natSumF (fun r =>
          if hr : r < n then
            OF.abs (x.ac ⟨j, hj⟩) * OF.abs (y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩)
          else 0) n =
          OF.abs (x.ac ⟨j, hj⟩) * natSumF (fun r =>
            if hr : r < n then
              OF.abs (y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩)
            else 0) n := by
        rw [← natSumF_mul_left]
        exact natSumF_congr (fun r hr => by simp [hr])
      rw [hpull]
      congr 1
      -- Reindex r ↦ (r + (n - j)) % n via Cpx.ofReal + natSumC_shift_mod
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
      let g : Nat → F := fun m => if hm : m < n then OF.abs (y.ac ⟨m, hm⟩) else 0
      have hshift : natSumC (fun r => Cpx.ofReal (g ((r + (n - j)) % n))) n =
                    natSumC (fun r => Cpx.ofReal (g (r % n))) n :=
        natSumC_shift_mod (fun m => Cpx.ofReal (g m)) n (n - j) hn
      rw [natSumC_ofReal, natSumC_ofReal] at hshift
      have hre : natSumF (fun r => g ((r + (n - j)) % n)) n = natSumF (fun r => g (r % n)) n :=
        congrArg Cpx.re hshift
      have hl : natSumF (fun r => if hr : r < n then
            OF.abs (y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩)
          else 0) n = natSumF (fun r => g ((r + (n - j)) % n)) n := by
        apply natSumF_congr; intro r hr
        have hlt := Nat.mod_lt (r + (n - j)) hn
        simp [g, hr, hlt]
      have hr' : natSumF (fun r => g (r % n)) n = Sy := by
        apply natSumF_congr; intro r hr
        simp [g, hr, Nat.mod_eq_of_lt hr]
      rw [hl, hre, hr']
    rw [natSumF_congr hinner, natSumF_mul_right]
    exact OF.le_refl _
  -- Bound the full indeterminate sum
  have hsum : natSumF (fun r => if hr : r < n then OF.abs ((x * y).ac ⟨r, hr⟩) else 0) n ≤
      OF.abs x.a0 * Sy + OF.abs y.a0 * Sx + Sx * Sy := by
    have hstep1 : natSumF (fun r => if hr : r < n then OF.abs ((x * y).ac ⟨r, hr⟩) else 0) n ≤
        natSumF (fun r =>
          (if hr : r < n then OF.abs x.a0 * OF.abs (y.ac ⟨r, hr⟩) else 0) +
          (if hr : r < n then OF.abs y.a0 * OF.abs (x.ac ⟨r, hr⟩) else 0) +
          (if hr : r < n then OF.abs (natSumF (fun j =>
            if hj : j < n then
              x.ac ⟨j, hj⟩ * y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩
            else 0) n) else 0)) n := by
      apply natSumF_le; intro r hr
      simp only [hr, dite_true]
      change OF.abs (x.a0 * y.ac ⟨r, hr⟩ + y.a0 * x.ac ⟨r, hr⟩ + _) ≤ _
      refine OF.le_trans (OF.abs_add_le _ _) (OF.add_le_add_right ?_ _)
      have h2 := OF.abs_add_le (x.a0 * y.ac ⟨r, hr⟩) (y.a0 * x.ac ⟨r, hr⟩)
      rw [OF.abs_mul, OF.abs_mul] at h2
      exact h2
    refine OF.le_trans hstep1 ?_
    rw [natSumF_add, natSumF_add]
    have hA : natSumF (fun r => if hr : r < n then OF.abs x.a0 * OF.abs (y.ac ⟨r, hr⟩) else 0) n =
        OF.abs x.a0 * Sy := by
      rw [← natSumF_mul_left]; exact natSumF_congr (fun r hr => by simp [hr])
    have hB : natSumF (fun r => if hr : r < n then OF.abs y.a0 * OF.abs (x.ac ⟨r, hr⟩) else 0) n =
        OF.abs y.a0 * Sx := by
      rw [← natSumF_mul_left]; exact natSumF_congr (fun r hr => by simp [hr])
    rw [hA, hB]
    exact OF.add_le_add_left hconv _
  have h0_le : OF.abs (x * y).a0 ≤ OF.abs x.a0 * OF.abs y.a0 := by rw [h0]; exact OF.le_refl _
  have htot := OF.add_le_add h0_le hsum
  have hexp : (OF.abs x.a0 + Sx) * (OF.abs y.a0 + Sy) =
      OF.abs x.a0 * OF.abs y.a0 + (OF.abs x.a0 * Sy + OF.abs y.a0 * Sx + Sx * Sy) := by
    rw [OF.right_distrib, OF.left_distrib, OF.left_distrib, OF.mul_comm Sx (OF.abs y.a0)]
    rw [OF.add_assoc, OF.add_assoc]
  rw [hexp]
  exact htot

end CyclicRing

-- ============================================================
-- Section 4: Real Wedderburn-Fourier Isomorphism & n >= 3 Obstruction
-- ============================================================

structure Wedderburn (F : Type) (n : Nat) where
  r0 : F
  r1 : F
  rhalf : (n % 2 = 0) → F
  cpx : Fin ((n - 1) / 2) → Cpx F

namespace Wedderburn

variable {F : Type} [OrderedField F] {n : Nat}

def zero : Wedderburn F n := ⟨0, 0, fun _ => 0, fun _ => 0⟩
def one : Wedderburn F n := ⟨1, 1, fun _ => 1, fun _ => 1⟩
def add (u v : Wedderburn F n) : Wedderburn F n :=
  ⟨u.r0 + v.r0, u.r1 + v.r1, fun h => u.rhalf h + v.rhalf h, fun j => u.cpx j + v.cpx j⟩
def neg (u : Wedderburn F n) : Wedderburn F n :=
  ⟨-u.r0, -u.r1, fun h => -u.rhalf h, fun j => -u.cpx j⟩
def sub (u v : Wedderburn F n) : Wedderburn F n :=
  ⟨u.r0 - v.r0, u.r1 - v.r1, fun h => u.rhalf h - v.rhalf h, fun j => u.cpx j - v.cpx j⟩
def mul (u v : Wedderburn F n) : Wedderburn F n :=
  ⟨u.r0 * v.r0, u.r1 * v.r1, fun h => u.rhalf h * v.rhalf h, fun j => u.cpx j * v.cpx j⟩
def smul (r : F) (u : Wedderburn F n) : Wedderburn F n :=
  ⟨r * u.r0, r * u.r1, fun h => r * u.rhalf h, fun j => Cpx.ofReal r * u.cpx j⟩
def wStar (u : Wedderburn F n) : Wedderburn F n :=
  ⟨u.r0, u.r1, u.rhalf, fun j => Cpx.conj (u.cpx j)⟩

def wedNorm (u : Wedderburn F n) : F :=
  OF.fmax (OF.fmax (OF.abs u.r0) (OF.abs u.r1))
    (OF.fmax (if h : n % 2 = 0 then OF.abs (u.rhalf h) else 0)
      (natMaxF (fun j => if hj : j < (n - 1) / 2 then Cpx.norm1 (u.cpx ⟨j, hj⟩) else 0) ((n - 1) / 2)))

instance : Zero (Wedderburn F n) := ⟨Wedderburn.zero⟩
instance : One (Wedderburn F n) := ⟨Wedderburn.one⟩
instance : Add (Wedderburn F n) := ⟨Wedderburn.add⟩
instance : Neg (Wedderburn F n) := ⟨Wedderburn.neg⟩
instance : Sub (Wedderburn F n) := ⟨Wedderburn.sub⟩
instance : Mul (Wedderburn F n) := ⟨Wedderburn.mul⟩

omit [OrderedField F] in
theorem ext {u v : Wedderburn F n}
    (h0 : u.r0 = v.r0) (h1 : u.r1 = v.r1)
    (hh : ∀ h, u.rhalf h = v.rhalf h) (hc : ∀ j, u.cpx j = v.cpx j) : u = v := by
  cases u; cases v; simp only [mk.injEq]
  exact ⟨h0, h1, funext hh, funext hc⟩

theorem add_assoc (a b c : Wedderburn F n) : (a + b) + c = a + (b + c) := by
  apply Wedderburn.ext
  · exact OF.add_assoc _ _ _
  · exact OF.add_assoc _ _ _
  · intro _; exact OF.add_assoc _ _ _
  · intro _; exact Cpx.add_assoc _ _ _

theorem add_comm (a b : Wedderburn F n) : a + b = b + a := by
  apply Wedderburn.ext
  · exact OF.add_comm _ _
  · exact OF.add_comm _ _
  · intro _; exact OF.add_comm _ _
  · intro _; exact Cpx.add_comm _ _

theorem zero_add (a : Wedderburn F n) : 0 + a = a := by
  apply Wedderburn.ext
  · exact OF.zero_add _
  · exact OF.zero_add _
  · intro _; exact OF.zero_add _
  · intro _; exact Cpx.zero_add _

theorem add_zero (a : Wedderburn F n) : a + 0 = a := by
  apply Wedderburn.ext
  · exact OF.add_zero _
  · exact OF.add_zero _
  · intro _; exact OF.add_zero _
  · intro _; exact Cpx.add_zero _

theorem mul_assoc (a b c : Wedderburn F n) : (a * b) * c = a * (b * c) := by
  apply Wedderburn.ext
  · exact OF.mul_assoc _ _ _
  · exact OF.mul_assoc _ _ _
  · intro _; exact OF.mul_assoc _ _ _
  · intro _; exact Cpx.mul_assoc _ _ _

theorem mul_comm (a b : Wedderburn F n) : a * b = b * a := by
  apply Wedderburn.ext
  · exact OF.mul_comm _ _
  · exact OF.mul_comm _ _
  · intro _; exact OF.mul_comm _ _
  · intro _; exact Cpx.mul_comm _ _

theorem one_mul (a : Wedderburn F n) : 1 * a = a := by
  apply Wedderburn.ext
  · exact OF.one_mul _
  · exact OF.one_mul _
  · intro _; exact OF.one_mul _
  · intro _; exact Cpx.one_mul _

theorem mul_one (a : Wedderburn F n) : a * 1 = a := by
  apply Wedderburn.ext
  · exact OF.mul_one _
  · exact OF.mul_one _
  · intro _; exact OF.mul_one _
  · intro _; exact Cpx.mul_one _

theorem zero_mul (a : Wedderburn F n) : 0 * a = 0 := by
  apply Wedderburn.ext
  · exact OF.zero_mul _
  · exact OF.zero_mul _
  · intro _; exact OF.zero_mul _
  · intro _; exact Cpx.zero_mul _

theorem mul_zero (a : Wedderburn F n) : a * 0 = 0 := by
  apply Wedderburn.ext
  · exact OF.mul_zero _
  · exact OF.mul_zero _
  · intro _; exact OF.mul_zero _
  · intro _; exact Cpx.mul_zero _

theorem left_distrib (a b c : Wedderburn F n) : a * (b + c) = a * b + a * c := by
  apply Wedderburn.ext
  · exact OF.left_distrib _ _ _
  · exact OF.left_distrib _ _ _
  · intro _; exact OF.left_distrib _ _ _
  · intro _; exact Cpx.left_distrib _ _ _

theorem right_distrib (a b c : Wedderburn F n) : (a + b) * c = a * c + b * c := by
  apply Wedderburn.ext
  · exact OF.right_distrib _ _ _
  · exact OF.right_distrib _ _ _
  · intro _; exact OF.right_distrib _ _ _
  · intro _; exact Cpx.right_distrib _ _ _

theorem neg_mul (a b : Wedderburn F n) : (-a) * b = -(a * b) := by
  apply Wedderburn.ext
  · exact OF.neg_mul _ _
  · exact OF.neg_mul _ _
  · intro _; exact OF.neg_mul _ _
  · intro _; exact Cpx.neg_mul _ _

theorem mul_neg (a b : Wedderburn F n) : a * (-b) = -(a * b) := by
  apply Wedderburn.ext
  · exact OF.mul_neg _ _
  · exact OF.mul_neg _ _
  · intro _; exact OF.mul_neg _ _
  · intro _; exact Cpx.mul_neg _ _

theorem sub_mul (a b c : Wedderburn F n) : (a - b) * c = a * c - b * c := by
  apply Wedderburn.ext
  · exact OF.sub_mul _ _ _
  · exact OF.sub_mul _ _ _
  · intro _; exact OF.sub_mul _ _ _
  · intro _; exact Cpx.sub_mul _ _ _

theorem mul_sub (a b c : Wedderburn F n) : a * (b - c) = a * b - a * c := by
  apply Wedderburn.ext
  · exact OF.mul_sub _ _ _
  · exact OF.mul_sub _ _ _
  · intro _; exact OF.mul_sub _ _ _
  · intro _; exact Cpx.mul_sub _ _ _

-- wedNorm properties
theorem abs_r0_le_wedNorm (u : Wedderburn F n) : OF.abs u.r0 ≤ wedNorm u :=
  OF.le_trans (OF.le_fmax_left _ _) (OF.le_fmax_left _ _)

theorem abs_r1_le_wedNorm (u : Wedderburn F n) : OF.abs u.r1 ≤ wedNorm u :=
  OF.le_trans (OF.le_fmax_right _ _) (OF.le_fmax_left _ _)

theorem abs_rhalf_le_wedNorm (u : Wedderburn F n) (h : n % 2 = 0) : OF.abs (u.rhalf h) ≤ wedNorm u := by
  refine OF.le_trans ?_ (OF.le_trans (OF.le_fmax_left _ _) (OF.le_fmax_right _ _))
  simp only [h, dite_true]; exact OF.le_refl _

theorem norm1_cpx_le_wedNorm (u : Wedderburn F n) (j : Fin ((n - 1) / 2)) :
    Cpx.norm1 (u.cpx j) ≤ wedNorm u := by
  refine OF.le_trans ?_ (OF.le_trans (OF.le_fmax_right _ _) (OF.le_fmax_right _ _))
  have h := le_natMaxF (f := fun k => if hk : k < (n - 1) / 2 then Cpx.norm1 (u.cpx ⟨k, hk⟩) else 0) j.isLt
  simp only [j.isLt, dite_true] at h
  exact h

theorem wedNorm_le {u : Wedderburn F n} {b : F} (hb : 0 ≤ b)
    (h0 : OF.abs u.r0 ≤ b) (h1 : OF.abs u.r1 ≤ b)
    (hh : ∀ h : n % 2 = 0, OF.abs (u.rhalf h) ≤ b)
    (hc : ∀ j : Fin ((n - 1) / 2), Cpx.norm1 (u.cpx j) ≤ b) :
    wedNorm u ≤ b := by
  unfold wedNorm
  apply OF.fmax_le (OF.fmax_le h0 h1)
  apply OF.fmax_le
  · split
    · rename_i h; exact hh h
    · exact hb
  · apply natMaxF_le hb
    intro k hk; simp only [hk, dite_true]; exact hc ⟨k, hk⟩

theorem wedNorm_nonneg (u : Wedderburn F n) : 0 ≤ wedNorm u :=
  OF.le_trans (OF.abs_nonneg u.r0) (abs_r0_le_wedNorm u)

theorem wedNorm_zero : wedNorm (0 : Wedderburn F n) = 0 := by
  apply OF.le_antisymm _ (wedNorm_nonneg 0)
  apply wedNorm_le (OF.le_refl 0)
  · exact by rw [show (0 : Wedderburn F n).r0 = 0 from rfl, OF.abs_zero]; exact OF.le_refl 0
  · exact by rw [show (0 : Wedderburn F n).r1 = 0 from rfl, OF.abs_zero]; exact OF.le_refl 0
  · intro _; rw [show (0 : Wedderburn F n).rhalf _ = 0 from rfl, OF.abs_zero]; exact OF.le_refl 0
  · intro _; rw [show (0 : Wedderburn F n).cpx _ = 0 from rfl, Cpx.norm1_zero]; exact OF.le_refl 0

theorem wedNorm_eq_zero {u : Wedderburn F n} : wedNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    apply Wedderburn.ext
    · exact OF.abs_eq_zero.mp (OF.le_antisymm (by rw [← h]; exact abs_r0_le_wedNorm u) (OF.abs_nonneg _))
    · exact OF.abs_eq_zero.mp (OF.le_antisymm (by rw [← h]; exact abs_r1_le_wedNorm u) (OF.abs_nonneg _))
    · intro hh; exact OF.abs_eq_zero.mp (OF.le_antisymm (by rw [← h]; exact abs_rhalf_le_wedNorm u hh) (OF.abs_nonneg _))
    · intro j; exact Cpx.norm1_eq_zero.mp (OF.le_antisymm (by rw [← h]; exact norm1_cpx_le_wedNorm u j) (Cpx.norm1_nonneg _))
  · intro h; subst h; exact wedNorm_zero

theorem wedNorm_add_le (u v : Wedderburn F n) : wedNorm (u + v) ≤ wedNorm u + wedNorm v := by
  apply wedNorm_le (OF.add_nonneg (wedNorm_nonneg u) (wedNorm_nonneg v))
  · exact OF.le_trans (OF.abs_add_le _ _) (OF.add_le_add (abs_r0_le_wedNorm u) (abs_r0_le_wedNorm v))
  · exact OF.le_trans (OF.abs_add_le _ _) (OF.add_le_add (abs_r1_le_wedNorm u) (abs_r1_le_wedNorm v))
  · intro h; exact OF.le_trans (OF.abs_add_le _ _) (OF.add_le_add (abs_rhalf_le_wedNorm u h) (abs_rhalf_le_wedNorm v h))
  · intro j; exact OF.le_trans (Cpx.norm1_add_le _ _) (OF.add_le_add (norm1_cpx_le_wedNorm u j) (norm1_cpx_le_wedNorm v j))

theorem wedNorm_mul_le (u v : Wedderburn F n) : wedNorm (u * v) ≤ wedNorm u * wedNorm v := by
  apply wedNorm_le (OF.mul_nonneg (wedNorm_nonneg u) (wedNorm_nonneg v))
  · change OF.abs (u.r0 * v.r0) ≤ _
    rw [OF.abs_mul]
    exact OF.le_trans (OF.mul_le_mul_of_nonneg_right (abs_r0_le_wedNorm u) (OF.abs_nonneg v.r0))
      (OF.mul_le_mul_of_nonneg_left (abs_r0_le_wedNorm v) (wedNorm_nonneg u))
  · change OF.abs (u.r1 * v.r1) ≤ _
    rw [OF.abs_mul]
    exact OF.le_trans (OF.mul_le_mul_of_nonneg_right (abs_r1_le_wedNorm u) (OF.abs_nonneg v.r1))
      (OF.mul_le_mul_of_nonneg_left (abs_r1_le_wedNorm v) (wedNorm_nonneg u))
  · intro h; change OF.abs (u.rhalf h * v.rhalf h) ≤ _
    rw [OF.abs_mul]
    exact OF.le_trans (OF.mul_le_mul_of_nonneg_right (abs_rhalf_le_wedNorm u h) (OF.abs_nonneg (v.rhalf h)))
      (OF.mul_le_mul_of_nonneg_left (abs_rhalf_le_wedNorm v h) (wedNorm_nonneg u))
  · intro j; change Cpx.norm1 (u.cpx j * v.cpx j) ≤ _
    exact OF.le_trans (Cpx.norm1_mul_le _ _)
      (OF.le_trans (OF.mul_le_mul_of_nonneg_right (norm1_cpx_le_wedNorm u j) (Cpx.norm1_nonneg (v.cpx j)))
        (OF.mul_le_mul_of_nonneg_left (norm1_cpx_le_wedNorm v j) (wedNorm_nonneg u)))

theorem wedNorm_neg (u : Wedderburn F n) : wedNorm (-u) = wedNorm u := by
  apply OF.le_antisymm
  · apply wedNorm_le (wedNorm_nonneg u)
    · change OF.abs (-u.r0) ≤ _; rw [OF.abs_neg]; exact abs_r0_le_wedNorm u
    · change OF.abs (-u.r1) ≤ _; rw [OF.abs_neg]; exact abs_r1_le_wedNorm u
    · intro h; change OF.abs (-u.rhalf h) ≤ _; rw [OF.abs_neg]; exact abs_rhalf_le_wedNorm u h
    · intro j; change Cpx.norm1 (-u.cpx j) ≤ _; rw [Cpx.norm1_neg]; exact norm1_cpx_le_wedNorm u j
  · apply wedNorm_le (wedNorm_nonneg (-u))
    · have h := abs_r0_le_wedNorm (-u); change OF.abs (-u.r0) ≤ _ at h; rw [OF.abs_neg] at h; exact h
    · have h := abs_r1_le_wedNorm (-u); change OF.abs (-u.r1) ≤ _ at h; rw [OF.abs_neg] at h; exact h
    · intro hh; have h := abs_rhalf_le_wedNorm (-u) hh; change OF.abs (-u.rhalf hh) ≤ _ at h; rw [OF.abs_neg] at h; exact h
    · intro j; have h := norm1_cpx_le_wedNorm (-u) j; change Cpx.norm1 (-u.cpx j) ≤ _ at h; rw [Cpx.norm1_neg] at h; exact h

end Wedderburn

-- DFT Characters and Real Wedderburn-Fourier Isomorphism
section WedderburnIso

variable {F : Type} [OrderedField F] {n : Nat} {ω : Cpx F}

def chiM (ω : Cpx F) (m : Nat) (x : CyclicRing F n) : Cpx F :=
  Cpx.ofReal x.a0 + natSumC (fun k => if hk : k < n then Cpx.ofReal (x.ac ⟨k, hk⟩) * Cpx.pow ω (m * k) else 0) n

theorem chiM_zero (m : Nat) : chiM ω m (0 : CyclicRing F n) = 0 := by
  unfold chiM
  change Cpx.ofReal 0 + natSumC (fun k => if hk : k < n then Cpx.ofReal 0 * Cpx.pow ω (m * k) else 0) n = 0
  rw [natSumC_congr (g := fun _ => (0 : Cpx F)) (fun k hk => by
        simp only [hk, dite_true]; exact Cpx.zero_mul _),
      natSumC_zero, Cpx.add_zero]; rfl

theorem chiM_one (m : Nat) : chiM ω m (1 : CyclicRing F n) = 1 := by
  unfold chiM
  change Cpx.ofReal 1 + natSumC (fun k => if hk : k < n then Cpx.ofReal 0 * Cpx.pow ω (m * k) else 0) n = 1
  rw [natSumC_congr (g := fun _ => (0 : Cpx F)) (fun k hk => by
        simp only [hk, dite_true]; exact Cpx.zero_mul _),
      natSumC_zero, Cpx.add_zero]; rfl

theorem chiM_add (m : Nat) (x y : CyclicRing F n) :
    chiM ω m (x + y) = chiM ω m x + chiM ω m y := by
  unfold chiM
  change Cpx.ofReal (x.a0 + y.a0) +
    natSumC (fun k => if hk : k < n then Cpx.ofReal (x.ac ⟨k, hk⟩ + y.ac ⟨k, hk⟩) * Cpx.pow ω (m * k) else 0) n = _
  rw [Cpx.ofReal_add]
  have hs : natSumC (fun k => if hk : k < n then Cpx.ofReal (x.ac ⟨k, hk⟩ + y.ac ⟨k, hk⟩) * Cpx.pow ω (m * k) else 0) n =
      natSumC (fun k => if hk : k < n then Cpx.ofReal (x.ac ⟨k, hk⟩) * Cpx.pow ω (m * k) else 0) n +
      natSumC (fun k => if hk : k < n then Cpx.ofReal (y.ac ⟨k, hk⟩) * Cpx.pow ω (m * k) else 0) n := by
    rw [← natSumC_add]
    apply natSumC_congr; intro k hk
    simp only [hk, dite_true, Cpx.ofReal_add, Cpx.right_distrib]
  rw [hs, Cpx.add_assoc, ← Cpx.add_assoc (Cpx.ofReal y.a0), Cpx.add_comm (Cpx.ofReal y.a0),
      Cpx.add_assoc, ← Cpx.add_assoc]

theorem chiM_smul (m : Nat) (r : F) (x : CyclicRing F n) :
    chiM ω m (CyclicRing.smul r x) = Cpx.ofReal r * chiM ω m x := by
  unfold chiM CyclicRing.smul
  rw [Cpx.left_distrib, Cpx.ofReal_mul]
  congr 1
  rw [← natSumC_mul_left]
  apply natSumC_congr; intro k hk
  simp only [hk, dite_true, Cpx.ofReal_mul, Cpx.mul_assoc]

theorem chiM_mul (hω : PrimRoot F n ω) (m : Nat) (x y : CyclicRing F n) :
    chiM ω m (x * y) = chiM ω m x * chiM ω m y := by
  unfold chiM
  let Sx := natSumC (fun k => if hk : k < n then Cpx.ofReal (x.ac ⟨k, hk⟩) * Cpx.pow ω (m * k) else 0) n
  let Sy := natSumC (fun k => if hk : k < n then Cpx.ofReal (y.ac ⟨k, hk⟩) * Cpx.pow ω (m * k) else 0) n
  have hconv : natSumC (fun r => if hr : r < n then
      Cpx.ofReal (natSumF (fun j =>
        if hj : j < n then
          x.ac ⟨j, hj⟩ * y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩
        else 0) n) * Cpx.pow ω (m * r) else 0) n = Sx * Sy := by
    have h1 : natSumC (fun r => if hr : r < n then
        Cpx.ofReal (natSumF (fun j =>
          if hj : j < n then
            x.ac ⟨j, hj⟩ * y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩
          else 0) n) * Cpx.pow ω (m * r) else 0) n =
        natSumC (fun r => natSumC (fun j =>
          if hr : r < n then if hj : j < n then
            Cpx.ofReal (x.ac ⟨j, hj⟩) * Cpx.ofReal (y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩) * Cpx.pow ω (m * r)
          else 0 else 0) n) n := by
      apply natSumC_congr; intro r hr
      simp only [hr, dite_true, ← natSumC_ofReal, ← natSumC_mul_right]
      apply natSumC_congr; intro j hj
      simp only [hj, dite_true, Cpx.ofReal_mul]
    rw [h1, natSumC_swap]
    have hinner : ∀ j, j < n →
        natSumC (fun r =>
          if hr : r < n then if hj : j < n then
            Cpx.ofReal (x.ac ⟨j, hj⟩) * Cpx.ofReal (y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩) * Cpx.pow ω (m * r)
          else 0 else 0) n =
        (if hj : j < n then Cpx.ofReal (x.ac ⟨j, hj⟩) * Cpx.pow ω (m * j) else 0) * Sy := by
      intro j hj
      simp only [hj, dite_true]
      -- Write ω^(m*r) = ω^(m*j) * ω^(m * ((r + (n - j)) % n))
      have hpow : ∀ r, r < n →
          Cpx.pow ω (m * r) = Cpx.pow ω (m * j) * Cpx.pow ω (m * ((r + (n - j)) % n)) := by
        intro r hr
        rw [← Cpx.pow_add, ← Nat.mul_add, ← hω.pow_mod, ← hω.pow_mod (m * (j + (r + (n - j)) % n))]
        congr 1
        have hmod : (j + (r + (n - j)) % n) % n = r % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have heq : j + (r + (n - j)) = r + n := by omega
          rw [heq, Nat.add_mod_right]
        rw [Nat.mul_mod m r, Nat.mul_mod m (j + (r + (n - j)) % n), hmod]
      have hfact : natSumC (fun r =>
          if hr : r < n then
            Cpx.ofReal (x.ac ⟨j, hj⟩) * Cpx.ofReal (y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩) * Cpx.pow ω (m * r)
          else 0) n =
          (Cpx.ofReal (x.ac ⟨j, hj⟩) * Cpx.pow ω (m * j)) *
          natSumC (fun r => if hr : r < n then
            Cpx.ofReal (y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩) * Cpx.pow ω (m * ((r + (n - j)) % n))
          else 0) n := by
        rw [← natSumC_mul_left]
        apply natSumC_congr; intro r hr
        simp only [hr, dite_true, hpow r hr]
        rw [Cpx.mul_assoc, Cpx.mul_assoc]
        congr 1
        rw [← Cpx.mul_assoc (Cpx.ofReal (y.ac _)), Cpx.mul_comm (Cpx.ofReal (y.ac _)) (Cpx.pow ω (m * j)),
            Cpx.mul_assoc]
      rw [hfact]; congr 1
      let g : Nat → Cpx F := fun idx =>
        if hidx : idx < n then Cpx.ofReal (y.ac ⟨idx, hidx⟩) * Cpx.pow ω (m * idx) else 0
      have hshift := natSumC_shift_mod g n (n - j) hω.hn
      have hl : natSumC (fun r => if hr : r < n then
          Cpx.ofReal (y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩) * Cpx.pow ω (m * ((r + (n - j)) % n))
        else 0) n = natSumC (fun r => g ((r + (n - j)) % n)) n := by
        apply natSumC_congr; intro r hr
        have hlt := Nat.mod_lt (r + (n - j)) hω.hn
        simp [g, hr, hlt]
      have hr' : natSumC (fun r => g (r % n)) n = Sy := by
        apply natSumC_congr; intro r hr
        simp [g, hr, Nat.mod_eq_of_lt hr]
      rw [hl, hshift, hr']
    rw [natSumC_congr hinner, natSumC_mul_right]
  -- Now expand chiM ω m (x * y)
  have hsum : natSumC (fun r => if hr : r < n then Cpx.ofReal ((x * y).ac ⟨r, hr⟩) * Cpx.pow ω (m * r) else 0) n =
      Cpx.ofReal x.a0 * Sy + Cpx.ofReal y.a0 * Sx + Sx * Sy := by
    have hsplit : natSumC (fun r => if hr : r < n then Cpx.ofReal ((x * y).ac ⟨r, hr⟩) * Cpx.pow ω (m * r) else 0) n =
        natSumC (fun r => if hr : r < n then Cpx.ofReal x.a0 * (Cpx.ofReal (y.ac ⟨r, hr⟩) * Cpx.pow ω (m * r)) else 0) n +
        natSumC (fun r => if hr : r < n then Cpx.ofReal y.a0 * (Cpx.ofReal (x.ac ⟨r, hr⟩) * Cpx.pow ω (m * r)) else 0) n +
        natSumC (fun r => if hr : r < n then
          Cpx.ofReal (natSumF (fun j =>
            if hj : j < n then
              x.ac ⟨j, hj⟩ * y.ac ⟨(r + (n - j)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)⟩
            else 0) n) * Cpx.pow ω (m * r) else 0) n := by
      rw [← natSumC_add, ← natSumC_add]
      apply natSumC_congr; intro r hr
      simp only [hr, dite_true]
      change Cpx.ofReal (x.a0 * y.ac ⟨r, hr⟩ + y.a0 * x.ac ⟨r, hr⟩ + _) * Cpx.pow ω (m * r) = _
      simp only [Cpx.ofReal_add, Cpx.ofReal_mul, Cpx.right_distrib, Cpx.mul_assoc]
    rw [hsplit, hconv]
    have hA : natSumC (fun r => if hr : r < n then Cpx.ofReal x.a0 * (Cpx.ofReal (y.ac ⟨r, hr⟩) * Cpx.pow ω (m * r)) else 0) n =
        Cpx.ofReal x.a0 * Sy := by
      rw [← natSumC_mul_left]; exact natSumC_congr (fun r hr => by simp [hr])
    have hB : natSumC (fun r => if hr : r < n then Cpx.ofReal y.a0 * (Cpx.ofReal (x.ac ⟨r, hr⟩) * Cpx.pow ω (m * r)) else 0) n =
        Cpx.ofReal y.a0 * Sx := by
      rw [← natSumC_mul_left]; exact natSumC_congr (fun r hr => by simp [hr])
    rw [hA, hB]
  change Cpx.ofReal (x.a0 * y.a0) + _ = (Cpx.ofReal x.a0 + Sx) * (Cpx.ofReal y.a0 + Sy)
  rw [hsum, Cpx.ofReal_mul, Cpx.right_distrib, Cpx.left_distrib, Cpx.left_distrib,
      Cpx.mul_comm Sx (Cpx.ofReal y.a0), Cpx.add_assoc, Cpx.add_assoc]

theorem chiM_conj (hω : PrimRoot F n ω) (m : Nat) (x : CyclicRing F n) :
    Cpx.conj (chiM ω m x) = chiM ω ((n - m % n) % n) x := by
  unfold chiM
  rw [Cpx.conj_add, Cpx.conj_ofReal, natSumC_conj]
  congr 1
  apply natSumC_congr; intro k hk
  simp only [hk, dite_true, Cpx.conj_mul, Cpx.conj_ofReal, Cpx.conj_pow, hω.pow_conj]

theorem chiM_star (hω : PrimRoot F n ω) (m : Nat) (x : CyclicRing F n) :
    chiM ω m (CyclicRing.star x) = Cpx.conj (chiM ω m x) := by
  rw [chiM_conj hω]
  unfold chiM CyclicRing.star
  congr 1
  let g : Nat → Cpx F := fun k =>
    if hk : k < n then Cpx.ofReal (x.ac ⟨k, hk⟩) * Cpx.pow ω (((n - m % n) % n) * k) else 0
  have hrev := natSumC_rev_mod g n hω.hn
  have hl : natSumC (fun k => if hk : k < n then
      Cpx.ofReal (x.ac ⟨(n - k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)⟩) * Cpx.pow ω (m * k)
    else 0) n = natSumC (fun k => g ((n - k) % n)) n := by
    apply natSumC_congr; intro k hk
    have hlt := Nat.mod_lt (n - k) hω.hn
    simp only [g, hk, hlt, dite_true]
    congr 1
    calc Cpx.pow ω (m * k)
        = Cpx.conj (Cpx.conj (Cpx.pow ω (m * k))) := (Cpx.conj_conj _).symm
      _ = Cpx.conj (Cpx.pow (Cpx.conj ω) (m * k)) := by rw [Cpx.conj_pow]
      _ = Cpx.conj (Cpx.pow ω (((n - m % n) % n) * k)) := by rw [hω.pow_conj]
      _ = Cpx.pow (Cpx.conj ω) (k * ((n - m % n) % n)) := by rw [Cpx.conj_pow, Nat.mul_comm]
      _ = Cpx.pow ω (((n - k % n) % n) * ((n - m % n) % n)) := by rw [hω.pow_conj]
      _ = Cpx.pow ω (((n - m % n) % n) * ((n - k) % n)) := by rw [Nat.mod_eq_of_lt hk, Nat.mul_comm]
  have hr' : natSumC (fun k => g (k % n)) n =
      natSumC (fun k => if hk : k < n then Cpx.ofReal (x.ac ⟨k, hk⟩) * Cpx.pow ω (((n - m % n) % n) * k) else 0) n := by
    apply natSumC_congr; intro k hk
    simp only [g, hk, Nat.mod_eq_of_lt hk, dite_true]
  rw [hl, hrev, hr']

theorem chiM_zero_isReal (x : CyclicRing F n) :
    chiM ω 0 x = Cpx.ofReal (chiM ω 0 x).re := by
  have h : chiM ω 0 x = Cpx.ofReal (x.a0 + natSumF (fun k => if hk : k < n then x.ac ⟨k, hk⟩ else 0) n) := by
    unfold chiM
    rw [Cpx.ofReal_add, ← natSumC_ofReal]
    congr 1
    apply natSumC_congr; intro k hk
    simp only [hk, dite_true, Nat.zero_mul, Cpx.pow_zero, Cpx.mul_one]
  rw [h]; rfl

theorem chiM_half_isReal (hω : PrimRoot F n ω) (heven : n % 2 = 0) (x : CyclicRing F n) :
    chiM ω (n / 2) x = Cpx.ofReal (chiM ω (n / 2) x).re := by
  apply Cpx.eq_ofReal_of_conj_eq
  rw [chiM_conj hω]
  have hmod : (n - (n / 2) % n) % n = n / 2 := by
    have hn := hω.hn
    have hlt : n / 2 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : n - n / 2 = n / 2 := by omega
    rw [hsub, Nat.mod_eq_of_lt hlt]
  rw [hmod]

-- The Real Wedderburn-Fourier Isomorphism Φ : CyclicRing F n → Wedderburn F n
def wedderburn (ω : Cpx F) (x : CyclicRing F n) : Wedderburn F n :=
  { r0 := x.a0
    r1 := (chiM ω 0 x).re
    rhalf := fun _ => (chiM ω (n / 2) x).re
    cpx := fun j => chiM ω (j.val + 1) x }

-- Lift a Wedderburn tuple to the Hermitian-symmetric full DFT vector on {0, ..., n-1}
def wedLift (w : Wedderburn F n) (m : Nat) : Cpx F :=
  if h0 : m = 0 then Cpx.ofReal w.r1
  else if h1 : 2 * m < n then
    w.cpx ⟨m - 1, by omega⟩
  else if h2 : 2 * m = n then
    Cpx.ofReal (w.rhalf (by omega))
  else if h3 : m < n then
    Cpx.conj (w.cpx ⟨n - m - 1, by omega⟩)
  else 0

theorem wedLift_hermitian (hn : 0 < n) (w : Wedderburn F n) (m : Nat) (hm : m < n) :
    Cpx.conj (wedLift w m) = wedLift w ((n - m) % n) := by
  unfold wedLift
  by_cases hm0 : m = 0
  · subst hm0
    simp only [dite_true, Nat.sub_zero, Nat.mod_self, Cpx.conj_ofReal]
  · have hnm_mod : (n - m) % n = n - m := Nat.mod_eq_of_lt (by omega)
    have hnm_ne0 : n - m ≠ 0 := by omega
    have hnm_lt : n - m < n := by omega
    rw [hnm_mod]
    simp only [hm0, hnm_ne0, dite_false]
    by_cases h1 : 2 * m < n
    · have h2 : ¬(2 * (n - m) < n) := by omega
      have h3 : ¬(2 * (n - m) = n) := by omega
      simp only [h1, h2, h3, hnm_lt, dite_true, dite_false]
      congr 2; apply Fin.ext; dsimp; omega
    · by_cases h2 : 2 * m = n
      · have h1' : ¬(2 * (n - m) < n) := by omega
        have h2' : 2 * (n - m) = n := by omega
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2),
            dite_eq_right_of_eq_false (eq_false h1'), dite_eq_left_of_eq_true (eq_true h2'),
            Cpx.conj_ofReal]
      · have h1' : 2 * (n - m) < n := by omega
        rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
            dite_eq_left_of_eq_true (eq_true hm), dite_eq_left_of_eq_true (eq_true h1'),
            Cpx.conj_conj]

theorem wedLift_wedderburn (hω : PrimRoot F n ω) (x : CyclicRing F n) (m : Nat) (hm : m < n) :
    wedLift (wedderburn ω x) m = chiM ω m x := by
  unfold wedLift wedderburn
  by_cases hm0 : m = 0
  · subst hm0; simp only [dite_true]; exact (chiM_zero_isReal x).symm
  · simp only [hm0, dite_false]
    by_cases h1 : 2 * m < n
    · simp only [h1, dite_true]
      congr 1; omega
    · by_cases h2 : 2 * m = n
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
        have hmhalf : m = n / 2 := by omega
        rw [hmhalf]
        exact (chiM_half_isReal hω (by omega) x).symm
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
            dite_eq_left_of_eq_true (eq_true hm)]
        have hsub : n - m - 1 + 1 = n - m := by omega
        rw [hsub, chiM_conj hω]
        congr 1
        have h1' : (n - m) % n = n - m := Nat.mod_eq_of_lt (by omega)
        rw [h1']
        have h2' : n - (n - m) = m := by omega
        rw [h2', Nat.mod_eq_of_lt hm]

-- Inverse Wedderburn-Fourier Map Φ⁻¹ : Wedderburn F n → CyclicRing F n
def invWedderburnC (ω : Cpx F) (w : Wedderburn F n) (k : Nat) : Cpx F :=
  Cpx.ofReal (OrderedField.inv (OF.ofNat n)) *
    natSumC (fun m => (wedLift w m - Cpx.ofReal w.r0) * Cpx.pow (Cpx.conj ω) (m * k)) n

theorem invWedderburnC_isReal (hω : PrimRoot F n ω) (w : Wedderburn F n) (k : Nat) :
    invWedderburnC ω w k = Cpx.ofReal (invWedderburnC ω w k).re := by
  apply Cpx.eq_ofReal_of_conj_eq
  unfold invWedderburnC
  rw [Cpx.conj_mul, Cpx.conj_ofReal, natSumC_conj]
  congr 1
  let g : Nat → Cpx F := fun m =>
    if m < n then (wedLift w m - Cpx.ofReal w.r0) * Cpx.pow (Cpx.conj ω) (m * k) else 0
  have hrev := natSumC_rev_mod g n hω.hn
  have hl : natSumC (fun m => Cpx.conj ((wedLift w m - Cpx.ofReal w.r0) * Cpx.pow (Cpx.conj ω) (m * k))) n =
            natSumC (fun m => g ((n - m) % n)) n := by
    apply natSumC_congr; intro m hm
    have hlt := Nat.mod_lt (n - m) hω.hn
    simp only [g, hlt, ite_true, Cpx.conj_mul, Cpx.conj_sub, Cpx.conj_ofReal,
               wedLift_hermitian hω.hn w m hm, Cpx.conj_pow, Cpx.conj_conj]
    congr 1
    rw [hω.pow_conj]
    have hmod : (n - ((n - m) % n) % n) % n = m % n := by
      rw [Nat.mod_mod]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have h1 : (n - m) % n = n - m := Nat.mod_eq_of_lt (by omega)
        rw [h1, show n - (n - m) = m by omega, Nat.mod_eq_of_lt hm]
    rw [← hω.pow_mod (m * k), ← hω.pow_mod (((n - ((n - m) % n) % n) % n) * k)]
    congr 1
    rw [Nat.mul_mod m k, Nat.mul_mod ((n - ((n - m) % n) % n) % n) k, hmod, Nat.mod_mod]
  have hr : natSumC (fun m => g (m % n)) n =
            natSumC (fun m => (wedLift w m - Cpx.ofReal w.r0) * Cpx.pow (Cpx.conj ω) (m * k)) n := by
    apply natSumC_congr; intro m hm
    simp only [g, hm, Nat.mod_eq_of_lt hm, ite_true]
  rw [hl, hrev, hr]

def invWedderburn (ω : Cpx F) (w : Wedderburn F n) : CyclicRing F n :=
  { a0 := w.r0, ac := fun k => (invWedderburnC ω w k.val).re }

-- Key isomorphism theorems: invWedderburn ∘ wedderburn = id and wedderburn ∘ invWedderburn = id
theorem invWedderburn_wedderburn (hω : PrimRoot F n ω) (x : CyclicRing F n) :
    invWedderburn ω (wedderburn ω x) = x := by
  ext k
  · rfl
  · change (invWedderburnC ω (wedderburn ω x) k.val).re = x.ac k
    have hC : invWedderburnC ω (wedderburn ω x) k.val = Cpx.ofReal (x.ac k) := by
      unfold invWedderburnC
      have hsum : natSumC (fun m => (wedLift (wedderburn ω x) m - Cpx.ofReal (wedderburn ω x).r0) * Cpx.pow (Cpx.conj ω) (m * k.val)) n =
          Cpx.ofReal (OF.ofNat n) * Cpx.ofReal (x.ac k) := by
        have hstep1 : natSumC (fun m => (wedLift (wedderburn ω x) m - Cpx.ofReal (wedderburn ω x).r0) * Cpx.pow (Cpx.conj ω) (m * k.val)) n =
            natSumC (fun m => natSumC (fun j =>
              if hj : j < n then
                Cpx.ofReal (x.ac ⟨j, hj⟩) * (Cpx.pow ω (m * j) * Cpx.pow (Cpx.conj ω) (m * k.val))
              else 0) n) n := by
          apply natSumC_congr; intro m hm
          rw [wedLift_wedderburn hω x m hm]
          change (chiM ω m x - Cpx.ofReal x.a0) * Cpx.pow (Cpx.conj ω) (m * k.val) = _
          unfold chiM
          have hsub : (Cpx.ofReal x.a0 + natSumC (fun j => if hj : j < n then Cpx.ofReal (x.ac ⟨j, hj⟩) * Cpx.pow ω (m * j) else 0) n) - Cpx.ofReal x.a0 =
              natSumC (fun j => if hj : j < n then Cpx.ofReal (x.ac ⟨j, hj⟩) * Cpx.pow ω (m * j) else 0) n := by
            rw [Cpx.sub_eq_add_neg, Cpx.add_comm (Cpx.ofReal x.a0), Cpx.add_assoc, Cpx.add_neg_cancel, Cpx.add_zero]
          rw [hsub, ← natSumC_mul_right]
          apply natSumC_congr; intro j hj
          simp only [hj, dite_true, Cpx.mul_assoc]
        rw [hstep1, natSumC_swap]
        have hinner : ∀ j, j < n →
            natSumC (fun m => if hj : j < n then
              Cpx.ofReal (x.ac ⟨j, hj⟩) * (Cpx.pow ω (m * j) * Cpx.pow (Cpx.conj ω) (m * k.val))
            else 0) n =
            if j = k.val then Cpx.ofReal (OF.ofNat n) * Cpx.ofReal (x.ac k) else 0 := by
          intro j hj
          simp only [hj, dite_true]
          rw [natSumC_mul_left]
          have horth : natSumC (fun m => Cpx.pow ω (m * j) * Cpx.pow (Cpx.conj ω) (m * k.val)) n =
              if j = k.val then Cpx.ofReal (OF.ofNat n) else 0 := by
            rw [← hω.orthogonality j k.val hj k.isLt]
            apply natSumC_congr; intro m _
            rw [Nat.mul_comm m j, Nat.mul_comm m k.val]
          rw [horth]
          split
          · rename_i heq; subst heq; rw [Cpx.mul_comm]
          · exact Cpx.mul_zero _
        rw [natSumC_congr hinner]
        rw [natSumC_eq_single k.isLt (fun j _ hne => by simp only [hne, ite_false])]
        simp only [ite_true]
      rw [hsum, ← Cpx.mul_assoc, ← Cpx.ofReal_mul,
          OF.inv_mul_cancel (OF.ofNat n) (OF.ne_of_lt (OF.ofNat_pos hω.hn)).symm]
      exact Cpx.one_mul _
    rw [hC]; rfl

theorem chiM_invWedderburn (hω : PrimRoot F n ω) (w : Wedderburn F n) (m : Nat) (hm : m < n) :
    chiM ω m (invWedderburn ω w) = wedLift w m := by
  unfold chiM invWedderburn
  dsimp only
  have hsum : natSumC (fun k => if hk : k < n then Cpx.ofReal (invWedderburnC ω w k).re * Cpx.pow ω (m * k) else 0) n =
      wedLift w m - Cpx.ofReal w.r0 := by
    have hstep1 : natSumC (fun k => if hk : k < n then Cpx.ofReal (invWedderburnC ω w k).re * Cpx.pow ω (m * k) else 0) n =
        Cpx.ofReal (OrderedField.inv (OF.ofNat n)) *
        natSumC (fun k => natSumC (fun l =>
          (wedLift w l - Cpx.ofReal w.r0) * (Cpx.pow ω (m * k) * Cpx.pow (Cpx.conj ω) (l * k))) n) n := by
      rw [← natSumC_mul_left]
      apply natSumC_congr; intro k hk
      simp only [hk, dite_true, ← invWedderburnC_isReal hω w k]
      unfold invWedderburnC
      rw [Cpx.mul_assoc]
      congr 1
      rw [← natSumC_mul_right]
      apply natSumC_congr; intro l _
      rw [Cpx.mul_assoc, Cpx.mul_comm (Cpx.pow (Cpx.conj ω) (l * k)) (Cpx.pow ω (m * k))]
    rw [hstep1, natSumC_swap]
    have hinner : ∀ l, l < n →
        natSumC (fun k => (wedLift w l - Cpx.ofReal w.r0) * (Cpx.pow ω (m * k) * Cpx.pow (Cpx.conj ω) (l * k))) n =
        if m = l then Cpx.ofReal (OF.ofNat n) * (wedLift w m - Cpx.ofReal w.r0) else 0 := by
      intro l hl
      rw [natSumC_mul_left, hω.orthogonality m l hm hl]
      split
      · rename_i heq; subst heq; rw [Cpx.mul_comm]
      · exact Cpx.mul_zero _
    rw [natSumC_congr hinner,
        natSumC_eq_single hm (fun l _ hne => by simp only [Ne.symm hne, ite_false])]
    simp only [ite_true]
    rw [← Cpx.mul_assoc, ← Cpx.ofReal_mul,
        OF.inv_mul_cancel (OF.ofNat n) (OF.ne_of_lt (OF.ofNat_pos hω.hn)).symm]
    exact Cpx.one_mul _
  rw [hsum, Cpx.sub_eq_add_neg, Cpx.add_comm (Cpx.ofReal w.r0), Cpx.add_assoc,
      Cpx.neg_add_cancel, Cpx.add_zero]

theorem wedderburn_invWedderburn (hω : PrimRoot F n ω) (w : Wedderburn F n) :
    wedderburn ω (invWedderburn ω w) = w := by
  apply Wedderburn.ext
  · rfl
  · change (chiM ω 0 (invWedderburn ω w)).re = w.r1
    rw [chiM_invWedderburn hω w 0 hω.hn]; unfold wedLift; simp; rfl
  · intro hh
    change (chiM ω (n / 2) (invWedderburn ω w)).re = w.rhalf hh
    have hlt : n / 2 < n := by have := hω.hn; omega
    have hne0 : n / 2 ≠ 0 := by have := hω.hn; omega
    have hnotlt : ¬(2 * (n / 2) < n) := by omega
    have heq : 2 * (n / 2) = n := by omega
    rw [chiM_invWedderburn hω w (n / 2) hlt]
    unfold wedLift
    rw [dite_eq_right_of_eq_false (eq_false hne0), dite_eq_right_of_eq_false (eq_false hnotlt),
        dite_eq_left_of_eq_true (eq_true heq)]; rfl
  · intro j
    change chiM ω (j.val + 1) (invWedderburn ω w) = w.cpx j
    have hj := j.isLt
    have hlt : j.val + 1 < n := by omega
    have h2lt : 2 * (j.val + 1) < n := by omega
    rw [chiM_invWedderburn hω w (j.val + 1) hlt]
    unfold wedLift
    rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero j.val)),
        dite_eq_left_of_eq_true (eq_true h2lt)]
    rfl

-- Ring homomorphism properties of wedderburn
theorem wedderburn_zero : wedderburn ω (0 : CyclicRing F n) = 0 := by
  apply Wedderburn.ext
  · rfl
  · change (chiM ω 0 0).re = 0; rw [chiM_zero]; rfl
  · intro _; change (chiM ω (n / 2) 0).re = 0; rw [chiM_zero]; rfl
  · intro j; exact chiM_zero (j.val + 1)

theorem wedderburn_one : wedderburn ω (1 : CyclicRing F n) = 1 := by
  apply Wedderburn.ext
  · rfl
  · change (chiM ω 0 1).re = 1; rw [chiM_one]; rfl
  · intro _; change (chiM ω (n / 2) 1).re = 1; rw [chiM_one]; rfl
  · intro j; exact chiM_one (j.val + 1)

theorem wedderburn_add (x y : CyclicRing F n) :
    wedderburn ω (x + y) = wedderburn ω x + wedderburn ω y := by
  apply Wedderburn.ext
  · rfl
  · change (chiM ω 0 (x + y)).re = (chiM ω 0 x).re + (chiM ω 0 y).re; rw [chiM_add]; rfl
  · intro _; change (chiM ω (n / 2) (x + y)).re = (chiM ω (n / 2) x).re + (chiM ω (n / 2) y).re; rw [chiM_add]; rfl
  · intro j; exact chiM_add (j.val + 1) x y

theorem wedderburn_smul (r : F) (x : CyclicRing F n) :
    wedderburn ω (CyclicRing.smul r x) = Wedderburn.smul r (wedderburn ω x) := by
  apply Wedderburn.ext
  · rfl
  · change (chiM ω 0 (CyclicRing.smul r x)).re = r * (chiM ω 0 x).re
    rw [chiM_smul, Cpx.ofReal_mul_cpx]
  · intro _; change (chiM ω (n / 2) (CyclicRing.smul r x)).re = r * (chiM ω (n / 2) x).re
    rw [chiM_smul, Cpx.ofReal_mul_cpx]
  · intro j; exact chiM_smul (j.val + 1) r x

theorem wedderburn_neg (x : CyclicRing F n) :
    wedderburn ω (-x) = -wedderburn ω x := by
  have h : (-x) = CyclicRing.smul (-1) x := by
    ext k
    · change -x.a0 = (-1) * x.a0; rw [OF.neg_mul, OF.one_mul]
    · change -x.ac k = (-1) * x.ac k; rw [OF.neg_mul, OF.one_mul]
  rw [h, wedderburn_smul]
  apply Wedderburn.ext
  · change (-1) * x.a0 = -x.a0; rw [OF.neg_mul, OF.one_mul]
  · change (-1) * (chiM ω 0 x).re = -(chiM ω 0 x).re; rw [OF.neg_mul, OF.one_mul]
  · intro _; change (-1) * (chiM ω (n / 2) x).re = -(chiM ω (n / 2) x).re; rw [OF.neg_mul, OF.one_mul]
  · intro j; change Cpx.ofReal (-1) * chiM ω (j.val + 1) x = -chiM ω (j.val + 1) x
    rw [Cpx.ofReal_mul_cpx]
    apply Cpx.ext
    · change (-1) * (chiM ω (j.val + 1) x).re = -(chiM ω (j.val + 1) x).re; rw [OF.neg_mul, OF.one_mul]
    · change (-1) * (chiM ω (j.val + 1) x).im = -(chiM ω (j.val + 1) x).im; rw [OF.neg_mul, OF.one_mul]

theorem wedderburn_sub (x y : CyclicRing F n) :
    wedderburn ω (x - y) = wedderburn ω x - wedderburn ω y := by
  change wedderburn ω (x + (-y)) = wedderburn ω x + (-wedderburn ω y)
  rw [wedderburn_add, wedderburn_neg]

theorem wedderburn_mul (hω : PrimRoot F n ω) (x y : CyclicRing F n) :
    wedderburn ω (x * y) = wedderburn ω x * wedderburn ω y := by
  apply Wedderburn.ext
  · rfl
  · change (chiM ω 0 (x * y)).re = (chiM ω 0 x).re * (chiM ω 0 y).re
    rw [chiM_mul hω, chiM_zero_isReal x, chiM_zero_isReal y, ← Cpx.ofReal_mul]; rfl
  · intro hh; change (chiM ω (n / 2) (x * y)).re = (chiM ω (n / 2) x).re * (chiM ω (n / 2) y).re
    rw [chiM_mul hω, chiM_half_isReal hω hh x, chiM_half_isReal hω hh y, ← Cpx.ofReal_mul]; rfl
  · intro j; exact chiM_mul hω (j.val + 1) x y

theorem wedderburn_star (hω : PrimRoot F n ω) (x : CyclicRing F n) :
    wedderburn ω (CyclicRing.star x) = Wedderburn.wStar (wedderburn ω x) := by
  apply Wedderburn.ext
  · rfl
  · change (chiM ω 0 (CyclicRing.star x)).re = (chiM ω 0 x).re
    rw [chiM_star hω]; rfl
  · intro _; change (chiM ω (n / 2) (CyclicRing.star x)).re = (chiM ω (n / 2) x).re
    rw [chiM_star hω]; rfl
  · intro j; exact chiM_star hω (j.val + 1) x

theorem wedderburn_inj (hω : PrimRoot F n ω) {x y : CyclicRing F n}
    (h : wedderburn ω x = wedderburn ω y) : x = y := by
  have h1 := congrArg (invWedderburn ω) h
  rw [invWedderburn_wedderburn hω, invWedderburn_wedderburn hω] at h1
  exact h1

-- Ring axioms for CyclicRing F n via wedderburn_inj (1 line each!)
theorem CyclicRing.mul_comm (hω : PrimRoot F n ω) (x y : CyclicRing F n) : x * y = y * x :=
  wedderburn_inj hω (by rw [wedderburn_mul hω, wedderburn_mul hω, Wedderburn.mul_comm])

theorem CyclicRing.mul_assoc (hω : PrimRoot F n ω) (x y z : CyclicRing F n) : (x * y) * z = x * (y * z) :=
  wedderburn_inj hω (by simp only [wedderburn_mul hω, Wedderburn.mul_assoc])

theorem CyclicRing.one_mul (hω : PrimRoot F n ω) (x : CyclicRing F n) : 1 * x = x :=
  wedderburn_inj hω (by rw [wedderburn_mul hω, wedderburn_one, Wedderburn.one_mul])

theorem CyclicRing.mul_one (hω : PrimRoot F n ω) (x : CyclicRing F n) : x * 1 = x :=
  wedderburn_inj hω (by rw [wedderburn_mul hω, wedderburn_one, Wedderburn.mul_one])

theorem CyclicRing.zero_mul (hω : PrimRoot F n ω) (x : CyclicRing F n) : 0 * x = 0 :=
  wedderburn_inj hω (by rw [wedderburn_mul hω, wedderburn_zero, Wedderburn.zero_mul])

theorem CyclicRing.mul_zero (hω : PrimRoot F n ω) (x : CyclicRing F n) : x * 0 = 0 :=
  wedderburn_inj hω (by rw [wedderburn_mul hω, wedderburn_zero, Wedderburn.mul_zero])

theorem CyclicRing.left_distrib (hω : PrimRoot F n ω) (x y z : CyclicRing F n) :
    x * (y + z) = x * y + x * z :=
  wedderburn_inj hω (by simp only [wedderburn_mul hω, wedderburn_add, Wedderburn.left_distrib])

theorem CyclicRing.right_distrib (hω : PrimRoot F n ω) (x y z : CyclicRing F n) :
    (x + y) * z = x * z + y * z :=
  wedderburn_inj hω (by simp only [wedderburn_mul hω, wedderburn_add, Wedderburn.right_distrib])

theorem CyclicRing.neg_mul (hω : PrimRoot F n ω) (x y : CyclicRing F n) : (-x) * y = -(x * y) :=
  wedderburn_inj hω (by simp only [wedderburn_mul hω, wedderburn_neg, Wedderburn.neg_mul])

theorem CyclicRing.mul_neg (hω : PrimRoot F n ω) (x y : CyclicRing F n) : x * (-y) = -(x * y) :=
  wedderburn_inj hω (by simp only [wedderburn_mul hω, wedderburn_neg, Wedderburn.mul_neg])

theorem CyclicRing.sub_mul (hω : PrimRoot F n ω) (x y z : CyclicRing F n) :
    (x - y) * z = x * z - y * z :=
  wedderburn_inj hω (by simp only [wedderburn_mul hω, wedderburn_sub, Wedderburn.sub_mul])

theorem CyclicRing.mul_sub (hω : PrimRoot F n ω) (x y z : CyclicRing F n) :
    x * (y - z) = x * y - x * z :=
  wedderburn_inj hω (by simp only [wedderburn_mul hω, wedderburn_sub, Wedderburn.mul_sub])

-- Bi-Lipschitz Norm Equivalence between coeffNorm and wedNorm
theorem norm1_chiM_le (hω : PrimRoot F n ω) (m : Nat) (x : CyclicRing F n) :
    Cpx.norm1 (chiM ω m x) ≤ OF.ofNat 2 * CyclicRing.coeffNorm x := by
  unfold chiM CyclicRing.coeffNorm
  have h1 : Cpx.norm1 (Cpx.ofReal x.a0) ≤ OF.ofNat 2 * OF.abs x.a0 := by
    rw [Cpx.norm1_ofReal]
    have h12 : (1 : F) ≤ OF.ofNat 2 := by
      change 1 ≤ (0 + 1) + 1; rw [OF.zero_add]
      have h := OF.add_le_add_left OF.zero_le_one (1 : F); rw [OF.add_zero] at h; exact h
    have hm := OF.mul_le_mul_of_nonneg_right h12 (OF.abs_nonneg x.a0)
    rw [OF.one_mul] at hm; exact hm
  have h2 : Cpx.norm1 (natSumC (fun k => if hk : k < n then Cpx.ofReal (x.ac ⟨k, hk⟩) * Cpx.pow ω (m * k) else 0) n) ≤
      OF.ofNat 2 * natSumF (fun k => if hk : k < n then OF.abs (x.ac ⟨k, hk⟩) else 0) n := by
    refine OF.le_trans (norm1_natSumC_le _ n) ?_
    rw [← natSumF_mul_left]
    apply natSumF_le; intro k hk
    simp only [hk, dite_true]
    refine OF.le_trans (Cpx.norm1_mul_le _ _) ?_
    rw [Cpx.norm1_ofReal, OF.mul_comm (OF.ofNat 2)]
    exact OF.mul_le_mul_of_nonneg_left
      (Cpx.norm1_le_two_of_normSq_one (Cpx.normSq_pow_one hω.normSq_one (m * k)))
      (OF.abs_nonneg _)
  rw [OF.left_distrib]
  exact OF.le_trans (Cpx.norm1_add_le _ _) (OF.add_le_add h1 h2)

theorem wedNorm_le_two_coeffNorm (hω : PrimRoot F n ω) (x : CyclicRing F n) :
    Wedderburn.wedNorm (wedderburn ω x) ≤ OF.ofNat 2 * CyclicRing.coeffNorm x := by
  apply Wedderburn.wedNorm_le (OF.mul_nonneg (OF.le_of_lt OF.two_pos) (CyclicRing.coeffNorm_nonneg x))
  · change OF.abs x.a0 ≤ _
    have h0 : OF.abs x.a0 ≤ CyclicRing.coeffNorm x := by
      unfold CyclicRing.coeffNorm
      have hs : 0 ≤ natSumF (fun k => if hk : k < n then OF.abs (x.ac ⟨k, hk⟩) else 0) n :=
        natSumF_nonneg (fun k hk => by simp [hk, OF.abs_nonneg])
      have h := OF.add_le_add_left hs (OF.abs x.a0)
      rw [OF.add_zero] at h; exact h
    have h12 : (1 : F) ≤ OF.ofNat 2 := by
      change 1 ≤ (0 + 1) + 1; rw [OF.zero_add]
      have h := OF.add_le_add_left OF.zero_le_one (1 : F); rw [OF.add_zero] at h; exact h
    exact OF.le_trans h0 (by have hm := OF.mul_le_mul_of_nonneg_right h12 (CyclicRing.coeffNorm_nonneg x); rw [OF.one_mul] at hm; exact hm)
  · change OF.abs (chiM ω 0 x).re ≤ _
    have h := norm1_chiM_le hω 0 x
    have hr : OF.abs (chiM ω 0 x).re ≤ Cpx.norm1 (chiM ω 0 x) := by
      unfold Cpx.norm1; have h1 := OF.add_le_add_left (OF.abs_nonneg (chiM ω 0 x).im) (OF.abs (chiM ω 0 x).re); rw [OF.add_zero] at h1; exact h1
    exact OF.le_trans hr h
  · intro _; change OF.abs (chiM ω (n / 2) x).re ≤ _
    have h := norm1_chiM_le hω (n / 2) x
    have hr : OF.abs (chiM ω (n / 2) x).re ≤ Cpx.norm1 (chiM ω (n / 2) x) := by
      unfold Cpx.norm1; have h1 := OF.add_le_add_left (OF.abs_nonneg (chiM ω (n / 2) x).im) (OF.abs (chiM ω (n / 2) x).re); rw [OF.add_zero] at h1; exact h1
    exact OF.le_trans hr h
  · intro j; exact norm1_chiM_le hω (j.val + 1) x

theorem norm1_wedLift_le (w : Wedderburn F n) (m : Nat) :
    Cpx.norm1 (wedLift w m) ≤ Wedderburn.wedNorm w := by
  unfold wedLift
  split
  · rw [Cpx.norm1_ofReal]; exact Wedderburn.abs_r1_le_wedNorm w
  · split
    · exact Wedderburn.norm1_cpx_le_wedNorm w _
    · split
      · rw [Cpx.norm1_ofReal]; exact Wedderburn.abs_rhalf_le_wedNorm w _
      · split
        · rw [Cpx.norm1_conj]; exact Wedderburn.norm1_cpx_le_wedNorm w _
        · rw [Cpx.norm1_zero]; exact Wedderburn.wedNorm_nonneg w

theorem coeffNorm_invWedderburn_le (hω : PrimRoot F n ω) (w : Wedderburn F n) :
    CyclicRing.coeffNorm (invWedderburn ω w) ≤ (1 + OF.ofNat 4 * OF.ofNat n) * Wedderburn.wedNorm w := by
  unfold CyclicRing.coeffNorm invWedderburn
  dsimp only
  have h0 : OF.abs w.r0 ≤ Wedderburn.wedNorm w := Wedderburn.abs_r0_le_wedNorm w
  have hterm : ∀ k, k < n → OF.abs (invWedderburnC ω w k).re ≤ OF.ofNat 4 * Wedderburn.wedNorm w := by
    intro k _
    have hre : OF.abs (invWedderburnC ω w k).re ≤ Cpx.norm1 (invWedderburnC ω w k) := by
      unfold Cpx.norm1
      have h1 := OF.add_le_add_left (OF.abs_nonneg (invWedderburnC ω w k).im) (OF.abs (invWedderburnC ω w k).re)
      rw [OF.add_zero] at h1; exact h1
    refine OF.le_trans hre ?_
    unfold invWedderburnC
    refine OF.le_trans (Cpx.norm1_mul_le _ _) ?_
    rw [Cpx.norm1_ofReal, OF.abs_of_nonneg (OF.le_of_lt (OF.inv_pos (OF.ofNat_pos hω.hn)))]
    have hsum : Cpx.norm1 (natSumC (fun m => (wedLift w m - Cpx.ofReal w.r0) * Cpx.pow (Cpx.conj ω) (m * k)) n) ≤
        OF.ofNat n * (OF.ofNat 4 * Wedderburn.wedNorm w) := by
      refine OF.le_trans (norm1_natSumC_le _ n) ?_
      rw [← natSumF_const]
      apply natSumF_le; intro m _
      refine OF.le_trans (Cpx.norm1_mul_le _ _) ?_
      have h1 : Cpx.norm1 (wedLift w m - Cpx.ofReal w.r0) ≤ OF.ofNat 2 * Wedderburn.wedNorm w := by
        have ha := Cpx.norm1_add_le (wedLift w m) (-Cpx.ofReal w.r0)
        rw [Cpx.norm1_neg, Cpx.norm1_ofReal] at ha
        have h2 : Wedderburn.wedNorm w + Wedderburn.wedNorm w = OF.ofNat 2 * Wedderburn.wedNorm w := by
          change _ = ((0 + 1) + 1) * Wedderburn.wedNorm w
          rw [OF.zero_add, OF.right_distrib, OF.one_mul]
        rw [← h2]
        exact OF.le_trans ha (OF.add_le_add (norm1_wedLift_le w m) (Wedderburn.abs_r0_le_wedNorm w))
      have h2 : Cpx.norm1 (Cpx.pow (Cpx.conj ω) (m * k)) ≤ OF.ofNat 2 := by
        rw [← Cpx.conj_pow, Cpx.norm1_conj]
        exact Cpx.norm1_le_two_of_normSq_one (Cpx.normSq_pow_one hω.normSq_one (m * k))
      have hmul := OF.le_trans
        (OF.mul_le_mul_of_nonneg_right h1 (Cpx.norm1_nonneg _))
        (OF.mul_le_mul_of_nonneg_left h2 (OF.mul_nonneg (OF.le_of_lt OF.two_pos) (Wedderburn.wedNorm_nonneg w)))
      have h4 : (OF.ofNat 2 * Wedderburn.wedNorm w) * OF.ofNat 2 = OF.ofNat 4 * Wedderburn.wedNorm w := by
        rw [OF.mul_comm (OF.ofNat 2) (Wedderburn.wedNorm w), OF.mul_assoc, OF.mul_comm (Wedderburn.wedNorm w)]
        congr 1
        change ((0 + 1) + 1) * ((0 + 1) + 1) = ((((0 + 1) + 1) + 1) + 1)
        simp only [OF.zero_add, OF.left_distrib, OF.mul_one, OF.add_assoc]
      rw [h4] at hmul; exact hmul
    have hfin := OF.mul_le_mul_of_nonneg_left hsum (OF.le_of_lt (OF.inv_pos (OF.ofNat_pos hω.hn)))
    rw [← OF.mul_assoc, OF.inv_mul_cancel (OF.ofNat n) (OF.ne_of_lt (OF.ofNat_pos hω.hn)).symm,
        OF.one_mul] at hfin
    exact hfin
  have htot : natSumF (fun k => if hk : k < n then OF.abs (invWedderburnC ω w k).re else 0) n ≤
      OF.ofNat n * (OF.ofNat 4 * Wedderburn.wedNorm w) := by
    rw [← natSumF_const]
    apply natSumF_le; intro k hk
    simp only [hk, dite_true]; exact hterm k hk
  have hcomb := OF.add_le_add h0 htot
  have hexp : (1 + OF.ofNat 4 * OF.ofNat n) * Wedderburn.wedNorm w =
      Wedderburn.wedNorm w + OF.ofNat n * (OF.ofNat 4 * Wedderburn.wedNorm w) := by
    rw [OF.right_distrib, OF.one_mul, OF.mul_comm (OF.ofNat 4) (OF.ofNat n), OF.mul_assoc]
  rw [hexp]
  exact hcomb

theorem coeffNorm_le_bound_wedNorm (hω : PrimRoot F n ω) (x : CyclicRing F n) :
    CyclicRing.coeffNorm x ≤ (1 + OF.ofNat 4 * OF.ofNat n) * Wedderburn.wedNorm (wedderburn ω x) := by
  have h := coeffNorm_invWedderburn_le hω (wedderburn ω x)
  rw [invWedderburn_wedderburn hω] at h
  exact h

-- ============================================================
-- Theorem 1: Sharp n >= 3 Real AH-Isometry Obstruction
-- No injective ring homomorphism R_n(I) -> R^(n+1) exists for n >= 3!
-- ============================================================

theorem no_real_ah_isometry_ge3 (hω : PrimRoot F n ω) (hn3 : 3 ≤ n)
    (ψ : CyclicRing F n → (Fin (n + 1) → F))
    (h_add : ∀ x y, ψ (x + y) = fun i => ψ x i + ψ y i)
    (h_mul : ∀ x y, ψ (x * y) = fun i => ψ x i * ψ y i)
    (h_zero : ψ 0 = fun _ => 0)
    (h_inj : ∀ x y, ψ x = ψ y → x = y) : False := by
  have hc : 0 < (n - 1) / 2 := by omega
  let eW : Wedderburn F n :=
    { r0 := 0, r1 := 0, rhalf := fun _ => 0
      cpx := fun j => if j.val = 0 then 1 else 0 }
  let jW : Wedderburn F n :=
    { r0 := 0, r1 := 0, rhalf := fun _ => 0
      cpx := fun j => if j.val = 0 then Cpx.I else 0 }
  let e := invWedderburn ω eW
  let j := invWedderburn ω jW
  have he_ne : e ≠ 0 := by
    intro h0
    have hw : wedderburn ω e = wedderburn ω 0 := congrArg (wedderburn ω) h0
    rw [wedderburn_invWedderburn hω, wedderburn_zero] at hw
    have hc0 : eW.cpx ⟨0, hc⟩ = 0 := congrArg (fun w => w.cpx ⟨0, hc⟩) hw
    have h10 : (1 : F) = 0 := congrArg Cpx.re hc0
    exact OrderedField.zero_ne_one h10.symm
  have hsq : j * j + e * e = 0 := by
    apply wedderburn_inj hω
    rw [wedderburn_add, wedderburn_mul hω, wedderburn_mul hω,
        wedderburn_invWedderburn hω, wedderburn_invWedderburn hω, wedderburn_zero]
    apply Wedderburn.ext
    · change 0 * 0 + 0 * 0 = 0; rw [OF.mul_zero, OF.add_zero]
    · change 0 * 0 + 0 * 0 = 0; rw [OF.mul_zero, OF.add_zero]
    · intro _; change 0 * 0 + 0 * 0 = 0; rw [OF.mul_zero, OF.add_zero]
    · intro k; change jW.cpx k * jW.cpx k + eW.cpx k * eW.cpx k = 0
      by_cases hk : k.val = 0
      · simp only [jW, eW, hk, ite_true]
        ext
        · change (0 * 0 - 1 * 1) + (1 * 1 - 0 * 0) = 0
          rw [OF.mul_zero, OF.mul_one, OF.sub_eq_add_neg, OF.zero_add,
              OF.sub_eq_add_neg, OF.neg_zero, OF.add_zero, OF.neg_add_cancel]
        · change (0 * 1 + 1 * 0) + (1 * 0 + 0 * 1) = 0
          rw [OF.zero_mul, OF.mul_zero, OF.add_zero, OF.add_zero]
      · simp only [jW, eW, hk, ite_false, Cpx.mul_zero, Cpx.add_zero]
  have hψ_sq : ∀ i : Fin (n + 1), ψ j i * ψ j i + ψ e i * ψ e i = 0 := by
    intro i
    have h1 : ψ (j * j + e * e) i = ψ 0 i := congrArg (fun f => f i) (congrArg ψ hsq)
    rw [h_add, h_mul, h_mul, h_zero] at h1
    exact h1
  have hψe0 : ψ e = ψ 0 := by
    funext i
    rw [h_zero]
    exact (OF.sq_add_sq_eq_zero (hψ_sq i)).2
  exact he_ne (h_inj e 0 hψe0)

end WedderburnIso

-- ============================================================
-- Section 5: Continuous Functions on R_n(I) (Pillar 1 of OP22)
-- ============================================================

section Continuity

variable {F : Type} [OrderedField F] {n : Nat} {ω : Cpx F}

def IsContinuousAt (f : CyclicRing F n → CyclicRing F n) (x₀ : CyclicRing F n) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ x : CyclicRing F n, CyclicRing.coeffNorm (x - x₀) < δ →
      CyclicRing.coeffNorm (f x - f x₀) < ε

def IsContinuousAtW (g : Wedderburn F n → Wedderburn F n) (w₀ : Wedderburn F n) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ w : Wedderburn F n, Wedderburn.wedNorm (w - w₀) < δ →
      Wedderburn.wedNorm (g w - g w₀) < ε

-- Componentwise continuity of a Wedderburn map g : W → W
def IsCompContinuousAtW (g : Wedderburn F n → Wedderburn F n) (w₀ : Wedderburn F n) : Prop :=
  (∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧ ∀ w, Wedderburn.wedNorm (w - w₀) < δ → OF.abs ((g w).r0 - (g w₀).r0) < ε) ∧
  (∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧ ∀ w, Wedderburn.wedNorm (w - w₀) < δ → OF.abs ((g w).r1 - (g w₀).r1) < ε) ∧
  (∀ h : n % 2 = 0, ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧ ∀ w, Wedderburn.wedNorm (w - w₀) < δ → OF.abs ((g w).rhalf h - (g w₀).rhalf h) < ε) ∧
  (∀ j : Fin ((n - 1) / 2), ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧ ∀ w, Wedderburn.wedNorm (w - w₀) < δ → Cpx.norm1 ((g w).cpx j - (g w₀).cpx j) < ε)

theorem bound_pos (n : Nat) : (0 : F) < 1 + OF.ofNat 4 * OF.ofNat n := by
  have hnn : (0 : F) ≤ OF.ofNat 4 * OF.ofNat n := OF.mul_nonneg (OF.ofNat_nonneg 4) (OF.ofNat_nonneg n)
  exact OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_left hnn (1 : F); rw [OF.add_zero] at h; exact h)

-- Exact Wedderburn-Fourier Characterization of Continuity
theorem continuousAt_iff_wedderburn (hω : PrimRoot F n ω)
    (f : CyclicRing F n → CyclicRing F n) (x₀ : CyclicRing F n) :
    IsContinuousAt f x₀ ↔
      IsContinuousAtW (fun w => wedderburn ω (f (invWedderburn ω w))) (wedderburn ω x₀) := by
  let C : F := 1 + OF.ofNat 4 * OF.ofNat n
  have hC : 0 < C := bound_pos n
  constructor
  · intro hf ε hε
    rcases hf (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ, hδ, hmap⟩
    refine ⟨δ / C, OF.div_pos hδ hC, fun w hw => ?_⟩
    have hx : CyclicRing.coeffNorm (invWedderburn ω w - x₀) < δ := by
      have h1 : invWedderburn ω w - x₀ = invWedderburn ω (w - wedderburn ω x₀) := by
        apply wedderburn_inj hω
        rw [wedderburn_sub, wedderburn_invWedderburn hω, wedderburn_invWedderburn hω]
      rw [h1]
      have h2 := coeffNorm_invWedderburn_le hω (w - wedderburn ω x₀)
      have h3 : C * Wedderburn.wedNorm (w - wedderburn ω x₀) < C * (δ / C) :=
        OF.mul_lt_mul_of_pos_left hw hC
      rw [OF.div_mul_cancel δ C (OF.ne_of_lt hC).symm] at h3
      exact OF.lt_of_le_of_lt h2 h3
    have hfx := hmap (invWedderburn ω w) hx
    have h4 : wedderburn ω (f (invWedderburn ω w)) - wedderburn ω (f (invWedderburn ω (wedderburn ω x₀))) =
        wedderburn ω (f (invWedderburn ω w) - f x₀) := by
      rw [invWedderburn_wedderburn hω, wedderburn_sub]
    rw [h4]
    have h5 := wedNorm_le_two_coeffNorm hω (f (invWedderburn ω w) - f x₀)
    have h6 : OF.ofNat 2 * CyclicRing.coeffNorm (f (invWedderburn ω w) - f x₀) < OF.ofNat 2 * (ε / OF.ofNat 2) :=
      OF.mul_lt_mul_of_pos_left hfx OF.two_pos
    rw [OF.div_mul_cancel ε (OF.ofNat 2) (OF.ne_of_lt OF.two_pos).symm] at h6
    exact OF.lt_of_le_of_lt h5 h6
  · intro hg ε hε
    rcases hg (ε / C) (OF.div_pos hε hC) with ⟨δ, hδ, hmap⟩
    refine ⟨δ / OF.ofNat 2, OF.half_pos hδ, fun x hx => ?_⟩
    have hw : Wedderburn.wedNorm (wedderburn ω x - wedderburn ω x₀) < δ := by
      rw [← wedderburn_sub]
      have h1 := wedNorm_le_two_coeffNorm hω (x - x₀)
      have h2 : OF.ofNat 2 * CyclicRing.coeffNorm (x - x₀) < OF.ofNat 2 * (δ / OF.ofNat 2) :=
        OF.mul_lt_mul_of_pos_left hx OF.two_pos
      rw [OF.div_mul_cancel δ (OF.ofNat 2) (OF.ne_of_lt OF.two_pos).symm] at h2
      exact OF.lt_of_le_of_lt h1 h2
    have hgw := hmap (wedderburn ω x) hw
    dsimp only at hgw
    rw [invWedderburn_wedderburn hω, invWedderburn_wedderburn hω, ← wedderburn_sub] at hgw
    have h3 := coeffNorm_le_bound_wedNorm hω (f x - f x₀)
    have h4 : C * Wedderburn.wedNorm (wedderburn ω (f x - f x₀)) < C * (ε / C) :=
      OF.mul_lt_mul_of_pos_left hgw hC
    rw [OF.div_mul_cancel ε C (OF.ne_of_lt hC).symm] at h4
    exact OF.lt_of_le_of_lt h3 h4

-- Helper: finite minimum of positive deltas over Fin m
theorem exists_pos_forall_fin {m : Nat} {P : Nat → F → Prop}
    (hmono : ∀ j δ₁ δ₂, 0 < δ₁ → δ₁ ≤ δ₂ → P j δ₂ → P j δ₁)
    (hex : ∀ j, j < m → ∃ δ : F, 0 < δ ∧ P j δ) :
    ∃ δ : F, 0 < δ ∧ ∀ j, j < m → P j δ := by
  induction m with
  | zero => exact ⟨1, OF.zero_lt_one, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    rcases ih (fun j hj => hex j (Nat.lt_succ_of_lt hj)) with ⟨δ₁, hδ₁, hP1⟩
    rcases hex k (Nat.lt_succ_self k) with ⟨δ₂, hδ₂, hP2⟩
    refine ⟨OF.fmin δ₁ δ₂, OF.lt_fmin hδ₁ hδ₂, fun j hj => ?_⟩
    by_cases hjk : j = k
    · subst hjk
      exact hmono j (OF.fmin δ₁ δ₂) δ₂ (OF.lt_fmin hδ₁ hδ₂) (OF.fmin_le_right δ₁ δ₂) hP2
    · exact hmono j (OF.fmin δ₁ δ₂) δ₁ (OF.lt_fmin hδ₁ hδ₂) (OF.fmin_le_left δ₁ δ₂)
        (hP1 j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjk))

-- Equivalence of IsContinuousAtW with componentwise continuity on every Wedderburn factor
theorem continuousAtW_iff_comp (g : Wedderburn F n → Wedderburn F n) (w₀ : Wedderburn F n) :
    IsContinuousAtW g w₀ ↔ IsCompContinuousAtW g w₀ := by
  constructor
  · intro hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ε hε; rcases hg ε hε with ⟨δ, hδ, hm⟩
      exact ⟨δ, hδ, fun w hw => OF.lt_of_le_of_lt (Wedderburn.abs_r0_le_wedNorm (g w - g w₀)) (hm w hw)⟩
    · intro ε hε; rcases hg ε hε with ⟨δ, hδ, hm⟩
      exact ⟨δ, hδ, fun w hw => OF.lt_of_le_of_lt (Wedderburn.abs_r1_le_wedNorm (g w - g w₀)) (hm w hw)⟩
    · intro hh ε hε; rcases hg ε hε with ⟨δ, hδ, hm⟩
      exact ⟨δ, hδ, fun w hw => OF.lt_of_le_of_lt (Wedderburn.abs_rhalf_le_wedNorm (g w - g w₀) hh) (hm w hw)⟩
    · intro j ε hε; rcases hg ε hε with ⟨δ, hδ, hm⟩
      exact ⟨δ, hδ, fun w hw => OF.lt_of_le_of_lt (Wedderburn.norm1_cpx_le_wedNorm (g w - g w₀) j) (hm w hw)⟩
  · rintro ⟨h0, h1, hh, hc⟩ ε hε
    let ε' := ε / OF.ofNat 2
    have hε' : 0 < ε' := OF.half_pos hε
    have hε'lt : ε' < ε := OF.half_lt_self hε
    rcases h0 ε' hε' with ⟨δ0, hδ0, hm0⟩
    rcases h1 ε' hε' with ⟨δ1, hδ1, hm1⟩
    have hhalf_ex : ∃ δh : F, 0 < δh ∧ ∀ h : n % 2 = 0, ∀ w,
        Wedderburn.wedNorm (w - w₀) < δh → OF.abs ((g w).rhalf h - (g w₀).rhalf h) < ε' := by
      by_cases hev : n % 2 = 0
      · rcases hh hev ε' hε' with ⟨δh, hδh, hmh⟩
        exact ⟨δh, hδh, fun _ => hmh⟩
      · exact ⟨1, OF.zero_lt_one, fun h => absurd h hev⟩
    rcases hhalf_ex with ⟨δh, hδh, hmh⟩
    have hc_ex : ∃ δc : F, 0 < δc ∧ ∀ j : Fin ((n - 1) / 2), ∀ w,
        Wedderburn.wedNorm (w - w₀) < δc → Cpx.norm1 ((g w).cpx j - (g w₀).cpx j) < ε' := by
      have hex := exists_pos_forall_fin (m := (n - 1) / 2)
        (P := fun k δ => ∀ (hk : k < (n - 1) / 2) (w : Wedderburn F n),
          Wedderburn.wedNorm (w - w₀) < δ → Cpx.norm1 ((g w).cpx ⟨k, hk⟩ - (g w₀).cpx ⟨k, hk⟩) < ε')
        (fun k δ₁ δ₂ _ hle hP hk w hw => hP hk w (OF.lt_of_lt_of_le hw hle))
        (fun k hk => by
          rcases hc ⟨k, hk⟩ ε' hε' with ⟨δ, hδ, hm⟩
          exact ⟨δ, hδ, fun _ => hm⟩)
      rcases hex with ⟨δc, hδc, hPc⟩
      exact ⟨δc, hδc, fun j => hPc j.val j.isLt j.isLt⟩
    rcases hc_ex with ⟨δc, hδc, hmc⟩
    let δ := OF.fmin (OF.fmin δ0 δ1) (OF.fmin δh δc)
    have hδ : 0 < δ := OF.lt_fmin (OF.lt_fmin hδ0 hδ1) (OF.lt_fmin hδh hδc)
    refine ⟨δ, hδ, fun w hw => ?_⟩
    have hw0 : Wedderburn.wedNorm (w - w₀) < δ0 := OF.lt_of_lt_of_le hw (OF.le_trans (OF.fmin_le_left _ _) (OF.fmin_le_left _ _))
    have hw1 : Wedderburn.wedNorm (w - w₀) < δ1 := OF.lt_of_lt_of_le hw (OF.le_trans (OF.fmin_le_left _ _) (OF.fmin_le_right _ _))
    have hwh : Wedderburn.wedNorm (w - w₀) < δh := OF.lt_of_lt_of_le hw (OF.le_trans (OF.fmin_le_right _ _) (OF.fmin_le_left _ _))
    have hwc : Wedderburn.wedNorm (w - w₀) < δc := OF.lt_of_lt_of_le hw (OF.le_trans (OF.fmin_le_right _ _) (OF.fmin_le_right _ _))
    have hle : Wedderburn.wedNorm (g w - g w₀) ≤ ε' :=
      Wedderburn.wedNorm_le (OF.le_of_lt hε')
        (OF.le_of_lt (hm0 w hw0)) (OF.le_of_lt (hm1 w hw1))
        (fun h => OF.le_of_lt (hmh h w hwh))
        (fun j => OF.le_of_lt (hmc j w hwc))
    exact OF.lt_of_le_of_lt hle hε'lt

-- Algebra of Continuous Functions on R_n(I)
theorem continuousAt_const (c x₀ : CyclicRing F n) :
    IsContinuousAt (fun _ => c) x₀ := by
  intro ε hε
  refine ⟨1, OF.zero_lt_one, fun _ _ => ?_⟩
  rw [CyclicRing.sub_self, CyclicRing.coeffNorm_zero]; exact hε

theorem continuousAt_id (x₀ : CyclicRing F n) :
    IsContinuousAt (fun x => x) x₀ := by
  intro ε hε; exact ⟨ε, hε, fun _ hx => hx⟩

theorem continuousAt_add {f g : CyclicRing F n → CyclicRing F n} {x₀ : CyclicRing F n}
    (hf : IsContinuousAt f x₀) (hg : IsContinuousAt g x₀) :
    IsContinuousAt (fun x => f x + g x) x₀ := by
  intro ε hε
  rcases hf (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₁, hδ₁, hm1⟩
  rcases hg (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₂, hδ₂, hm2⟩
  refine ⟨OF.fmin δ₁ δ₂, OF.lt_fmin hδ₁ hδ₂, fun x hx => ?_⟩
  have h1 := hm1 x (OF.lt_of_lt_of_le hx (OF.fmin_le_left _ _))
  have h2 := hm2 x (OF.lt_of_lt_of_le hx (OF.fmin_le_right _ _))
  have heq : (f x + g x) - (f x₀ + g x₀) = (f x - f x₀) + (g x - g x₀) := by
    ext k
    · change (f x).a0 + (g x).a0 + -((f x₀).a0 + (g x₀).a0) = ((f x).a0 + -(f x₀).a0) + ((g x).a0 + -(g x₀).a0)
      rw [OF.neg_add, OF.add_assoc, ← OF.add_assoc (g x).a0, OF.add_comm (g x).a0 (-(f x₀).a0),
          OF.add_assoc (-(f x₀).a0), ← OF.add_assoc]
    · change (f x).ac k + (g x).ac k + -((f x₀).ac k + (g x₀).ac k) = ((f x).ac k + -(f x₀).ac k) + ((g x).ac k + -(g x₀).ac k)
      rw [OF.neg_add, OF.add_assoc, ← OF.add_assoc ((g x).ac k), OF.add_comm ((g x).ac k) (-((f x₀).ac k)),
          OF.add_assoc (-((f x₀).ac k)), ← OF.add_assoc]
  rw [heq]
  have hle := CyclicRing.coeffNorm_add_le (f x - f x₀) (g x - g x₀)
  have hlt := OF.lt_trans (OF.add_lt_add_right h1 _) (OF.add_lt_add_left h2 _)
  rw [OF.half_add_half] at hlt
  exact OF.lt_of_le_of_lt hle hlt

theorem continuousAt_mul (hω : PrimRoot F n ω)
    {f g : CyclicRing F n → CyclicRing F n} {x₀ : CyclicRing F n}
    (hf : IsContinuousAt f x₀) (hg : IsContinuousAt g x₀) :
    IsContinuousAt (fun x => f x * g x) x₀ := by
  intro ε hε
  let Mf := CyclicRing.coeffNorm (f x₀) + 1
  let Mg := CyclicRing.coeffNorm (g x₀) + 1
  have hMf : 0 < Mf := OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (CyclicRing.coeffNorm_nonneg (f x₀)) (1 : F); rw [OF.zero_add] at h; exact h)
  have hMg : 0 < Mg := OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (CyclicRing.coeffNorm_nonneg (g x₀)) (1 : F); rw [OF.zero_add] at h; exact h)
  let εf := OF.fmin 1 ((ε / OF.ofNat 2) / Mg)
  let εg := (ε / OF.ofNat 2) / Mf
  have hεf : 0 < εf := OF.lt_fmin OF.zero_lt_one (OF.div_pos (OF.half_pos hε) hMg)
  have hεg : 0 < εg := OF.div_pos (OF.half_pos hε) hMf
  rcases hf εf hεf with ⟨δ₁, hδ₁, hm1⟩
  rcases hg εg hεg with ⟨δ₂, hδ₂, hm2⟩
  refine ⟨OF.fmin δ₁ δ₂, OF.lt_fmin hδ₁ hδ₂, fun x hx => ?_⟩
  have h1 := hm1 x (OF.lt_of_lt_of_le hx (OF.fmin_le_left _ _))
  have h2 := hm2 x (OF.lt_of_lt_of_le hx (OF.fmin_le_right _ _))
  have hid : f x * g x - f x₀ * g x₀ = f x * (g x - g x₀) + (f x - f x₀) * g x₀ := by
    apply wedderburn_inj hω
    simp only [wedderburn_add, wedderburn_sub, wedderburn_mul hω,
               Wedderburn.mul_sub, Wedderburn.sub_mul]
    apply Wedderburn.ext
    · change _ = ((wedderburn ω (f x)).r0 * (wedderburn ω (g x)).r0 + -((wedderburn ω (f x)).r0 * (wedderburn ω (g x₀)).r0)) +
                 ((wedderburn ω (f x)).r0 * (wedderburn ω (g x₀)).r0 + -((wedderburn ω (f x₀)).r0 * (wedderburn ω (g x₀)).r0))
      rw [OF.add_assoc, ← OF.add_assoc (-((wedderburn ω (f x)).r0 * (wedderburn ω (g x₀)).r0)),
          OF.neg_add_cancel, OF.zero_add]; rfl
    · change _ = ((wedderburn ω (f x)).r1 * (wedderburn ω (g x)).r1 + -((wedderburn ω (f x)).r1 * (wedderburn ω (g x₀)).r1)) +
                 ((wedderburn ω (f x)).r1 * (wedderburn ω (g x₀)).r1 + -((wedderburn ω (f x₀)).r1 * (wedderburn ω (g x₀)).r1))
      rw [OF.add_assoc, ← OF.add_assoc (-((wedderburn ω (f x)).r1 * (wedderburn ω (g x₀)).r1)),
          OF.neg_add_cancel, OF.zero_add]; rfl
    · intro hh
      change _ = ((wedderburn ω (f x)).rhalf hh * (wedderburn ω (g x)).rhalf hh + -((wedderburn ω (f x)).rhalf hh * (wedderburn ω (g x₀)).rhalf hh)) +
                 ((wedderburn ω (f x)).rhalf hh * (wedderburn ω (g x₀)).rhalf hh + -((wedderburn ω (f x₀)).rhalf hh * (wedderburn ω (g x₀)).rhalf hh))
      rw [OF.add_assoc, ← OF.add_assoc (-((wedderburn ω (f x)).rhalf hh * (wedderburn ω (g x₀)).rhalf hh)),
          OF.neg_add_cancel, OF.zero_add]; rfl
    · intro j
      change _ = ((wedderburn ω (f x)).cpx j * (wedderburn ω (g x)).cpx j + -((wedderburn ω (f x)).cpx j * (wedderburn ω (g x₀)).cpx j)) +
                 ((wedderburn ω (f x)).cpx j * (wedderburn ω (g x₀)).cpx j + -((wedderburn ω (f x₀)).cpx j * (wedderburn ω (g x₀)).cpx j))
      rw [Cpx.add_assoc, ← Cpx.add_assoc (-((wedderburn ω (f x)).cpx j * (wedderburn ω (g x₀)).cpx j)),
          Cpx.neg_add_cancel, Cpx.zero_add]; rfl
  rw [hid]
  have hfx_le : CyclicRing.coeffNorm (f x) ≤ Mf := by
    have htri : CyclicRing.coeffNorm (f x) ≤ CyclicRing.coeffNorm (f x₀) + CyclicRing.coeffNorm (f x - f x₀) := by
      have heq : f x = f x₀ + (f x - f x₀) := by
        ext k
        · change (f x).a0 = (f x₀).a0 + ((f x).a0 - (f x₀).a0); rw [OF.add_comm, OF.sub_add_cancel]
        · change (f x).ac k = (f x₀).ac k + ((f x).ac k - (f x₀).ac k); rw [OF.add_comm, OF.sub_add_cancel]
      conv => lhs; rw [heq]
      exact CyclicRing.coeffNorm_add_le _ _
    exact OF.le_trans htri (OF.add_le_add_left (OF.le_of_lt (OF.lt_of_lt_of_le h1 (OF.fmin_le_left _ _))) _)
  have ht1 : CyclicRing.coeffNorm (f x * (g x - g x₀)) < ε / OF.ofNat 2 := by
    refine OF.lt_of_le_of_lt (CyclicRing.coeffNorm_mul_le _ _) ?_
    have hmul1 := OF.mul_le_mul_of_nonneg_right hfx_le (CyclicRing.coeffNorm_nonneg (g x - g x₀))
    have hmul2 := OF.mul_lt_mul_of_pos_left h2 hMf
    rw [OF.div_mul_cancel (ε / OF.ofNat 2) Mf (OF.ne_of_lt hMf).symm] at hmul2
    exact OF.lt_of_le_of_lt hmul1 hmul2
  have ht2 : CyclicRing.coeffNorm ((f x - f x₀) * g x₀) < ε / OF.ofNat 2 := by
    refine OF.lt_of_le_of_lt (CyclicRing.coeffNorm_mul_le _ _) ?_
    have hgx_le : CyclicRing.coeffNorm (g x₀) ≤ Mg := by
      have h := OF.add_le_add_left OF.zero_le_one (CyclicRing.coeffNorm (g x₀)); rw [OF.add_zero] at h; exact h
    have hmul1 := OF.mul_le_mul_of_nonneg_left hgx_le (CyclicRing.coeffNorm_nonneg (f x - f x₀))
    have h1' : CyclicRing.coeffNorm (f x - f x₀) < (ε / OF.ofNat 2) / Mg :=
      OF.lt_of_lt_of_le h1 (OF.fmin_le_right _ _)
    have hmul2 := OF.mul_lt_mul_of_pos_right h1' hMg
    rw [OF.mul_div_cancel (ε / OF.ofNat 2) Mg (OF.ne_of_lt hMg).symm] at hmul2
    exact OF.lt_of_le_of_lt hmul1 hmul2
  have hsum := OF.lt_trans (OF.add_lt_add_right ht1 _) (OF.add_lt_add_left ht2 _)
  rw [OF.half_add_half] at hsum
  exact OF.lt_of_le_of_lt (CyclicRing.coeffNorm_add_le _ _) hsum

theorem continuousAt_comp {f g : CyclicRing F n → CyclicRing F n} {x₀ : CyclicRing F n}
    (hf : IsContinuousAt f x₀) (hg : IsContinuousAt g (f x₀)) :
    IsContinuousAt (fun x => g (f x)) x₀ := by
  intro ε hε
  rcases hg ε hε with ⟨η, hη, hmg⟩
  rcases hf η hη with ⟨δ, hδ, hmf⟩
  exact ⟨δ, hδ, fun x hx => hmg (f x) (hmf x hx)⟩

theorem continuousAt_star (hω : PrimRoot F n ω) (x₀ : CyclicRing F n) :
    IsContinuousAt (CyclicRing.star (F := F) (n := n)) x₀ := by
  rw [continuousAt_iff_wedderburn hω]
  intro ε hε
  refine ⟨ε, hε, fun w hw => ?_⟩
  have h1 : wedderburn ω (CyclicRing.star (invWedderburn ω w)) -
            wedderburn ω (CyclicRing.star (invWedderburn ω (wedderburn ω x₀))) =
            Wedderburn.wStar (w - wedderburn ω x₀) := by
    rw [wedderburn_star hω, wedderburn_star hω, wedderburn_invWedderburn hω,
        wedderburn_invWedderburn hω]
    apply Wedderburn.ext
    · rfl
    · rfl
    · intro _; rfl
    · intro j; exact (Cpx.conj_sub _ _).symm
  rw [h1]
  have hnorm : Wedderburn.wedNorm (Wedderburn.wStar (w - wedderburn ω x₀)) ≤ Wedderburn.wedNorm (w - wedderburn ω x₀) := by
    apply Wedderburn.wedNorm_le (Wedderburn.wedNorm_nonneg _)
    · exact Wedderburn.abs_r0_le_wedNorm (w - wedderburn ω x₀)
    · exact Wedderburn.abs_r1_le_wedNorm (w - wedderburn ω x₀)
    · intro hh; exact Wedderburn.abs_rhalf_le_wedNorm (w - wedderburn ω x₀) hh
    · intro j; change Cpx.norm1 (Cpx.conj ((w - wedderburn ω x₀).cpx j)) ≤ _
      rw [Cpx.norm1_conj]; exact Wedderburn.norm1_cpx_le_wedNorm (w - wedderburn ω x₀) j
  exact OF.lt_of_le_of_lt hnorm hw

end Continuity

-- ============================================================
-- Section 6: Differentiable Functions on R_n(I) & Cauchy-Riemann Rigidity
--            (Pillar 2 of OP22)
-- ============================================================

section Differentiability

variable {F : Type} [OrderedField F] {n : Nat} {ω : Cpx F}

def HasADerivAt (f : CyclicRing F n → CyclicRing F n) (L x₀ : CyclicRing F n) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ h : CyclicRing F n, CyclicRing.coeffNorm h < δ →
      CyclicRing.coeffNorm (f (x₀ + h) - f x₀ - L * h) ≤ ε * CyclicRing.coeffNorm h

def HasWDerivAt (g : Wedderburn F n → Wedderburn F n) (L w₀ : Wedderburn F n) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ h : Wedderburn F n, Wedderburn.wedNorm h < δ →
      Wedderburn.wedNorm (g (w₀ + h) - g w₀ - L * h) ≤ ε * Wedderburn.wedNorm h

-- Classical 1D real derivative of a scalar function φ : F → F at 0
def HasRealDerivAt0 (φ : F → F) (d : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ t : F, OF.abs t < δ → OF.abs (φ t - φ 0 - d * t) ≤ ε * OF.abs t

-- Uniqueness of the A-derivative
theorem hasADerivAt_unique (hω : PrimRoot F n ω)
    {f : CyclicRing F n → CyclicRing F n} {L₁ L₂ x₀ : CyclicRing F n}
    (h1 : HasADerivAt f L₁ x₀) (h2 : HasADerivAt f L₂ x₀) : L₁ = L₂ := by
  suffices h0 : CyclicRing.coeffNorm (L₁ - L₂) = 0 by
    have heq : L₁ - L₂ = 0 := CyclicRing.coeffNorm_eq_zero.mp h0
    have hadd := congrArg (· + L₂) heq
    ext k
    · have ha := congrArg CyclicRing.a0 hadd
      change (L₁.a0 - L₂.a0) + L₂.a0 = 0 + L₂.a0 at ha
      rw [OF.sub_add_cancel, OF.zero_add] at ha; exact ha
    · have ha := congrArg (fun x => x.ac k) hadd
      change (L₁.ac k - L₂.ac k) + L₂.ac k = 0 + L₂.ac k at ha
      rw [OF.sub_add_cancel, OF.zero_add] at ha; exact ha
  apply OF.abs_eq_zero.mp
  rw [OF.abs_of_nonneg (CyclicRing.coeffNorm_nonneg _)]
  apply OF.eq_zero_of_abs_le_all
  intro ε hε
  rw [OF.abs_of_nonneg (CyclicRing.coeffNorm_nonneg _)]
  rcases h1 (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₁, hδ₁, hm1⟩
  rcases h2 (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₂, hδ₂, hm2⟩
  let t : F := OF.fmin δ₁ δ₂ / OF.ofNat 2
  have ht : 0 < t := OF.half_pos (OF.lt_fmin hδ₁ hδ₂)
  have ht1 : t < δ₁ := OF.lt_of_lt_of_le (OF.half_lt_self (OF.lt_fmin hδ₁ hδ₂)) (OF.fmin_le_left _ _)
  have ht2 : t < δ₂ := OF.lt_of_lt_of_le (OF.half_lt_self (OF.lt_fmin hδ₁ hδ₂)) (OF.fmin_le_right _ _)
  let h : CyclicRing F n := CyclicRing.smul t 1
  have hnorm : CyclicRing.coeffNorm h = t := by
    rw [CyclicRing.coeffNorm_smul, CyclicRing.coeffNorm_one, OF.mul_one, OF.abs_of_nonneg (OF.le_of_lt ht)]
  have hb1 := hm1 h (by rw [hnorm]; exact ht1)
  have hb2 := hm2 h (by rw [hnorm]; exact ht2)
  have hdiff : (L₁ - L₂) * h = (f (x₀ + h) - f x₀ - L₂ * h) - (f (x₀ + h) - f x₀ - L₁ * h) := by
    have hsubF' : ∀ a b c : F, a - b = (c - b) - (c - a) := by
      intro a b c
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      calc a + -b = (c + -c) + (-b + a) := by rw [OF.add_neg_cancel, OF.zero_add, OF.add_comm]
        _ = (c + -b) + (-c + a) := by
            rw [OF.add_assoc c (-c), ← OF.add_assoc (-c) (-b) a, OF.add_comm (-c) (-b),
                OF.add_assoc (-b) (-c) a, ← OF.add_assoc]
    rw [CyclicRing.sub_mul hω]
    ext k
    · exact hsubF' _ _ _
    · exact hsubF' _ _ _
  have hmul : (L₁ - L₂) * h = CyclicRing.smul t (L₁ - L₂) := by
    apply wedderburn_inj hω
    rw [wedderburn_mul hω, wedderburn_smul, wedderburn_smul, wedderburn_one]
    apply Wedderburn.ext
    · change _ * (t * 1) = t * _; rw [OF.mul_one, OF.mul_comm]
    · change _ * (t * 1) = t * _; rw [OF.mul_one, OF.mul_comm]
    · intro hh; change _ * (t * 1) = t * _; rw [OF.mul_one, OF.mul_comm]
    · intro j; change _ * (Cpx.ofReal t * 1) = Cpx.ofReal t * _; rw [Cpx.mul_one, Cpx.mul_comm]
  have hle : t * CyclicRing.coeffNorm (L₁ - L₂) ≤ ε * t := by
    have h1' : CyclicRing.coeffNorm ((L₁ - L₂) * h) = t * CyclicRing.coeffNorm (L₁ - L₂) := by
      rw [hmul, CyclicRing.coeffNorm_smul, OF.abs_of_nonneg (OF.le_of_lt ht)]
    rw [← h1', hdiff]
    have htri := CyclicRing.coeffNorm_add_le (f (x₀ + h) - f x₀ - L₂ * h) (-(f (x₀ + h) - f x₀ - L₁ * h))
    rw [CyclicRing.coeffNorm_neg] at htri
    have hsum := OF.add_le_add hb2 hb1
    rw [← OF.right_distrib, OF.half_add_half, hnorm] at hsum
    exact OF.le_trans htri hsum
  have hcancel := OF.mul_le_mul_of_nonneg_left hle (OF.le_of_lt (OF.inv_pos ht))
  rw [← OF.mul_assoc, OF.inv_mul_cancel t (OF.ne_of_lt ht).symm, OF.one_mul,
      OF.mul_comm (OrderedField.inv t) (ε * t), OF.mul_assoc,
      OF.mul_inv_cancel t (OF.ne_of_lt ht).symm, OF.mul_one] at hcancel
  exact hcancel

-- Differentiability implies Continuity
theorem hasADerivAt_continuousAt {f : CyclicRing F n → CyclicRing F n} {L x₀ : CyclicRing F n}
    (hf : HasADerivAt f L x₀) : IsContinuousAt f x₀ := by
  intro ε hε
  rcases hf 1 OF.zero_lt_one with ⟨δ₁, hδ₁, hm1⟩
  let M := CyclicRing.coeffNorm L + 1
  have hM : 0 < M := OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (CyclicRing.coeffNorm_nonneg L) (1 : F); rw [OF.zero_add] at h; exact h)
  let δ := OF.fmin δ₁ (ε / M)
  have hδ : 0 < δ := OF.lt_fmin hδ₁ (OF.div_pos hε hM)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hx1 : CyclicRing.coeffNorm (x - x₀) < δ₁ := OF.lt_of_lt_of_le hx (OF.fmin_le_left _ _)
  have hx2 : CyclicRing.coeffNorm (x - x₀) < ε / M := OF.lt_of_lt_of_le hx (OF.fmin_le_right _ _)
  have hadd : x₀ + (x - x₀) = x := by
    ext k
    · change x₀.a0 + (x.a0 - x₀.a0) = x.a0; rw [OF.add_comm, OF.sub_add_cancel]
    · change x₀.ac k + (x.ac k - x₀.ac k) = x.ac k; rw [OF.add_comm, OF.sub_add_cancel]
  have hb := hm1 (x - x₀) hx1
  rw [hadd, OF.one_mul] at hb
  have hsplit : f x - f x₀ = (f x - f x₀ - L * (x - x₀)) + L * (x - x₀) := by
    ext k
    · exact (OF.sub_add_cancel ((f x).a0 - (f x₀).a0) (L * (x - x₀)).a0).symm
    · exact (OF.sub_add_cancel ((f x).ac k - (f x₀).ac k) ((L * (x - x₀)).ac k)).symm
  rw [hsplit]
  have hle := OF.le_trans (CyclicRing.coeffNorm_add_le _ _)
    (OF.add_le_add hb (CyclicRing.coeffNorm_mul_le L (x - x₀)))
  have hfac : CyclicRing.coeffNorm (x - x₀) + CyclicRing.coeffNorm L * CyclicRing.coeffNorm (x - x₀) =
      M * CyclicRing.coeffNorm (x - x₀) := by
    rw [OF.right_distrib, OF.one_mul, OF.add_comm]
  rw [hfac] at hle
  have hlt := OF.mul_lt_mul_of_pos_left hx2 hM
  rw [OF.div_mul_cancel ε M (OF.ne_of_lt hM).symm] at hlt
  exact OF.lt_of_le_of_lt hle hlt

-- Differential Calculus Rules
theorem hasADerivAt_const (hω : PrimRoot F n ω) (c x₀ : CyclicRing F n) :
    HasADerivAt (fun _ => c) 0 x₀ := by
  intro ε hε
  refine ⟨1, OF.zero_lt_one, fun h _ => ?_⟩
  rw [CyclicRing.sub_self, CyclicRing.zero_mul hω, CyclicRing.sub_self, CyclicRing.coeffNorm_zero]
  exact OF.mul_nonneg (OF.le_of_lt hε) (CyclicRing.coeffNorm_nonneg h)

theorem hasADerivAt_id (hω : PrimRoot F n ω) (x₀ : CyclicRing F n) :
    HasADerivAt (fun x => x) 1 x₀ := by
  intro ε hε
  refine ⟨1, OF.zero_lt_one, fun h _ => ?_⟩
  have h0 : x₀ + h - x₀ - 1 * h = 0 := by
    apply wedderburn_inj hω
    rw [wedderburn_sub, wedderburn_sub, wedderburn_add, wedderburn_mul hω, wedderburn_one,
        Wedderburn.one_mul, wedderburn_zero]
    apply Wedderburn.ext
    · change ((wedderburn ω x₀).r0 + (wedderburn ω h).r0) - (wedderburn ω x₀).r0 - (wedderburn ω h).r0 = 0
      rw [OF.add_comm (wedderburn ω x₀).r0, OF.add_sub_cancel, OF.sub_self]
    · change ((wedderburn ω x₀).r1 + (wedderburn ω h).r1) - (wedderburn ω x₀).r1 - (wedderburn ω h).r1 = 0
      rw [OF.add_comm (wedderburn ω x₀).r1, OF.add_sub_cancel, OF.sub_self]
    · intro hh
      change ((wedderburn ω x₀).rhalf hh + (wedderburn ω h).rhalf hh) - (wedderburn ω x₀).rhalf hh - (wedderburn ω h).rhalf hh = 0
      rw [OF.add_comm ((wedderburn ω x₀).rhalf hh), OF.add_sub_cancel, OF.sub_self]
    · intro j
      change ((wedderburn ω x₀).cpx j + (wedderburn ω h).cpx j) - (wedderburn ω x₀).cpx j - (wedderburn ω h).cpx j = 0
      rw [Cpx.sub_eq_add_neg, Cpx.sub_eq_add_neg, Cpx.add_comm ((wedderburn ω x₀).cpx j),
          Cpx.add_assoc ((wedderburn ω h).cpx j) ((wedderburn ω x₀).cpx j),
          Cpx.add_neg_cancel, Cpx.add_zero, Cpx.add_neg_cancel]
  rw [h0, CyclicRing.coeffNorm_zero]
  exact OF.mul_nonneg (OF.le_of_lt hε) (CyclicRing.coeffNorm_nonneg h)

theorem hasADerivAt_add (hω : PrimRoot F n ω)
    {f g : CyclicRing F n → CyclicRing F n} {Lf Lg x₀ : CyclicRing F n}
    (hf : HasADerivAt f Lf x₀) (hg : HasADerivAt g Lg x₀) :
    HasADerivAt (fun x => f x + g x) (Lf + Lg) x₀ := by
  intro ε hε
  rcases hf (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₁, hδ₁, hm1⟩
  rcases hg (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₂, hδ₂, hm2⟩
  refine ⟨OF.fmin δ₁ δ₂, OF.lt_fmin hδ₁ hδ₂, fun h hh => ?_⟩
  have h1 := hm1 h (OF.lt_of_lt_of_le hh (OF.fmin_le_left _ _))
  have h2 := hm2 h (OF.lt_of_lt_of_le hh (OF.fmin_le_right _ _))
  have hid : (f (x₀ + h) + g (x₀ + h)) - (f x₀ + g x₀) - (Lf + Lg) * h =
      (f (x₀ + h) - f x₀ - Lf * h) + (g (x₀ + h) - g x₀ - Lg * h) := by
    have haddF : ∀ a b c d e f' : F, (a + b) - (c + d) - (e + f') = (a - c - e) + (b - d - f') := by
      intro a b c d e f'
      simp only [OF.sub_eq_add_neg, OF.neg_add]
      have h1 : (a + b) + (-c + -d) = (a + -c) + (b + -d) := by
        rw [OF.add_assoc a b, ← OF.add_assoc b (-c) (-d), OF.add_comm b (-c),
            OF.add_assoc (-c) b (-d), ← OF.add_assoc]
      rw [h1]
      rw [OF.add_assoc (a + -c) (b + -d), ← OF.add_assoc (b + -d) (-e) (-f'),
          OF.add_comm (b + -d) (-e), OF.add_assoc (-e) (b + -d) (-f'), ← OF.add_assoc]
    rw [CyclicRing.right_distrib hω]
    ext k
    · exact haddF _ _ _ _ _ _
    · exact haddF _ _ _ _ _ _
  rw [hid]
  have hsum := OF.add_le_add h1 h2
  rw [← OF.right_distrib, OF.half_add_half] at hsum
  exact OF.le_trans (CyclicRing.coeffNorm_add_le _ _) hsum

-- Product (Leibniz) Rule: (f * g)'(x₀) = f'(x₀) * g(x₀) + f(x₀) * g'(x₀)
theorem hasADerivAt_mul (hω : PrimRoot F n ω)
    {f g : CyclicRing F n → CyclicRing F n} {Lf Lg x₀ : CyclicRing F n}
    (hf : HasADerivAt f Lf x₀) (hg : HasADerivAt g Lg x₀) :
    HasADerivAt (fun x => f x * g x) (Lf * g x₀ + f x₀ * Lg) x₀ := by
  intro ε hε
  let Mf := CyclicRing.coeffNorm (f x₀) + 1
  let Mg := CyclicRing.coeffNorm (g x₀) + 1
  let MLg := CyclicRing.coeffNorm Lg + 1
  have hMf : 0 < Mf := OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (CyclicRing.coeffNorm_nonneg (f x₀)) (1 : F); rw [OF.zero_add] at h; exact h)
  have hMg : 0 < Mg := OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (CyclicRing.coeffNorm_nonneg (g x₀)) (1 : F); rw [OF.zero_add] at h; exact h)
  have hMLg : 0 < MLg := OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (CyclicRing.coeffNorm_nonneg Lg) (1 : F); rw [OF.zero_add] at h; exact h)
  let ε3 := ε / OF.ofNat 3
  have hε3 : 0 < ε3 := OF.div_pos hε (OF.ofNat_pos (by omega : 0 < 3))
  rcases hf (ε3 / Mg) (OF.div_pos hε3 hMg) with ⟨δ₁, hδ₁, hm1⟩
  rcases hg (ε3 / Mf) (OF.div_pos hε3 hMf) with ⟨δ₂, hδ₂, hm2⟩
  rcases (hasADerivAt_continuousAt hf) (OF.fmin 1 (ε3 / MLg)) (OF.lt_fmin OF.zero_lt_one (OF.div_pos hε3 hMLg)) with ⟨δ₃, hδ₃, hm3⟩
  rcases hg 1 OF.zero_lt_one with ⟨δ₄, hδ₄, hm4⟩
  let δ := OF.fmin (OF.fmin δ₁ δ₂) (OF.fmin δ₃ δ₄)
  have hδ : 0 < δ := OF.lt_fmin (OF.lt_fmin hδ₁ hδ₂) (OF.lt_fmin hδ₃ hδ₄)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have hh1 : CyclicRing.coeffNorm h < δ₁ := OF.lt_of_lt_of_le hh (OF.le_trans (OF.fmin_le_left _ _) (OF.fmin_le_left _ _))
  have hh2 : CyclicRing.coeffNorm h < δ₂ := OF.lt_of_lt_of_le hh (OF.le_trans (OF.fmin_le_left _ _) (OF.fmin_le_right _ _))
  have hh3 : CyclicRing.coeffNorm h < δ₃ := OF.lt_of_lt_of_le hh (OF.le_trans (OF.fmin_le_right _ _) (OF.fmin_le_left _ _))
  have hh4 : CyclicRing.coeffNorm h < δ₄ := OF.lt_of_lt_of_le hh (OF.le_trans (OF.fmin_le_right _ _) (OF.fmin_le_right _ _))
  -- Algebraic identity:
  -- f(x₀+h)g(x₀+h) - f(x₀)g(x₀) - (Lf g(x₀) + f(x₀) Lg) h
  -- = (f(x₀+h) - f(x₀) - Lf h) g(x₀) + f(x₀) (g(x₀+h) - g(x₀) - Lg h) + (f(x₀+h) - f(x₀)) (g(x₀+h) - g(x₀))
  have hid : f (x₀ + h) * g (x₀ + h) - f x₀ * g x₀ - (Lf * g x₀ + f x₀ * Lg) * h =
      (f (x₀ + h) - f x₀ - Lf * h) * g x₀ +
      f x₀ * (g (x₀ + h) - g x₀ - Lg * h) +
      (f (x₀ + h) - f x₀) * (g (x₀ + h) - g x₀) := by
    -- Direct algebraic expansion in CyclicRing F n using its ring axioms!
    have hsubA : ∀ a b c : CyclicRing F n, a - (b + c) = a - b - c := by
      intro a b c; ext k
      · change a.a0 + -(b.a0 + c.a0) = a.a0 + -b.a0 + -c.a0; rw [OF.neg_add, OF.add_assoc]
      · change a.ac k + -(b.ac k + c.ac k) = a.ac k + -b.ac k + -c.ac k; rw [OF.neg_add, OF.add_assoc]
    have hsplit_prod : f (x₀ + h) * g (x₀ + h) - f x₀ * g x₀ =
        (f (x₀ + h) - f x₀) * g x₀ + f x₀ * (g (x₀ + h) - g x₀) + (f (x₀ + h) - f x₀) * (g (x₀ + h) - g x₀) := by
      have h1 : (f (x₀ + h) - f x₀) * g x₀ + (f (x₀ + h) - f x₀) * (g (x₀ + h) - g x₀) =
                (f (x₀ + h) - f x₀) * g (x₀ + h) := by
        rw [← CyclicRing.left_distrib hω]
        congr 1; ext k
        · change (g x₀).a0 + ((g (x₀ + h)).a0 - (g x₀).a0) = (g (x₀ + h)).a0; rw [OF.add_comm, OF.sub_add_cancel]
        · change (g x₀).ac k + ((g (x₀ + h)).ac k - (g x₀).ac k) = (g (x₀ + h)).ac k; rw [OF.add_comm, OF.sub_add_cancel]
      have h2 : (f (x₀ + h) - f x₀) * g x₀ + f x₀ * (g (x₀ + h) - g x₀) + (f (x₀ + h) - f x₀) * (g (x₀ + h) - g x₀) =
                (f (x₀ + h) - f x₀) * g (x₀ + h) + f x₀ * (g (x₀ + h) - g x₀) := by
        rw [CyclicRing.add_assoc, CyclicRing.add_comm (f x₀ * (g (x₀ + h) - g x₀)),
            ← CyclicRing.add_assoc, h1]
      rw [h2, CyclicRing.sub_mul hω, CyclicRing.mul_sub hω]
      ext k
      · change (f (x₀ + h) * g (x₀ + h)).a0 - (f x₀ * g x₀).a0 =
               ((f (x₀ + h) * g (x₀ + h)).a0 - (f x₀ * g (x₀ + h)).a0) + ((f x₀ * g (x₀ + h)).a0 - (f x₀ * g x₀).a0)
        simp only [OF.sub_eq_add_neg]
        rw [OF.add_assoc, ← OF.add_assoc (-(f x₀ * g (x₀ + h)).a0), OF.neg_add_cancel, OF.zero_add]
      · change (f (x₀ + h) * g (x₀ + h)).ac k - (f x₀ * g x₀).ac k =
               ((f (x₀ + h) * g (x₀ + h)).ac k - (f x₀ * g (x₀ + h)).ac k) + ((f x₀ * g (x₀ + h)).ac k - (f x₀ * g x₀).ac k)
        simp only [OF.sub_eq_add_neg]
        rw [OF.add_assoc, ← OF.add_assoc (-((f x₀ * g (x₀ + h)).ac k)), OF.neg_add_cancel, OF.zero_add]
    rw [hsplit_prod, CyclicRing.right_distrib hω,
        CyclicRing.sub_mul hω (f (x₀ + h) - f x₀) (Lf * h) (g x₀),
        CyclicRing.mul_sub hω (f x₀) (g (x₀ + h) - g x₀) (Lg * h),
        CyclicRing.mul_assoc hω Lf (g x₀) h, CyclicRing.mul_comm hω (g x₀) h,
        ← CyclicRing.mul_assoc hω Lf h (g x₀), CyclicRing.mul_assoc hω (f x₀) Lg h]
    have hp : ∀ A B C D E : F, (A + B + C) - (D + E) = ((A - D) + (B - E)) + C := by
      intro A B C D E
      simp only [OF.sub_eq_add_neg, OF.neg_add]
      rw [OF.add_assoc (A + B) C, OF.add_comm C (-D + -E), ← OF.add_assoc (A + B)]
      congr 1
      rw [OF.add_assoc A B, ← OF.add_assoc B (-D) (-E), OF.add_comm B (-D),
          OF.add_assoc (-D) B (-E), ← OF.add_assoc]
    ext k
    · exact hp _ _ _ _ _
    · exact hp _ _ _ _ _
  rw [hid]
  -- Bound each of the 3 terms by ε3 * coeffNorm h
  have ht1 : CyclicRing.coeffNorm ((f (x₀ + h) - f x₀ - Lf * h) * g x₀) ≤ ε3 * CyclicRing.coeffNorm h := by
    refine OF.le_trans (CyclicRing.coeffNorm_mul_le _ _) ?_
    have hgx_le : CyclicRing.coeffNorm (g x₀) ≤ Mg := by
      have h' := OF.add_le_add_left OF.zero_le_one (CyclicRing.coeffNorm (g x₀)); rw [OF.add_zero] at h'; exact h'
    have hb1 := hm1 h hh1
    have hmul := OF.le_trans (OF.mul_le_mul_of_nonneg_right hb1 (CyclicRing.coeffNorm_nonneg (g x₀)))
      (OF.mul_le_mul_of_nonneg_left hgx_le (OF.mul_nonneg (OF.le_of_lt (OF.div_pos hε3 hMg)) (CyclicRing.coeffNorm_nonneg h)))
    rw [OF.mul_comm (ε3 / Mg * CyclicRing.coeffNorm h) Mg, ← OF.mul_assoc,
        OF.div_mul_cancel ε3 Mg (OF.ne_of_lt hMg).symm] at hmul
    exact hmul
  have ht2 : CyclicRing.coeffNorm (f x₀ * (g (x₀ + h) - g x₀ - Lg * h)) ≤ ε3 * CyclicRing.coeffNorm h := by
    refine OF.le_trans (CyclicRing.coeffNorm_mul_le _ _) ?_
    have hfx_le : CyclicRing.coeffNorm (f x₀) ≤ Mf := by
      have h' := OF.add_le_add_left OF.zero_le_one (CyclicRing.coeffNorm (f x₀)); rw [OF.add_zero] at h'; exact h'
    have hb2 := hm2 h hh2
    have hmul := OF.le_trans (OF.mul_le_mul_of_nonneg_left hb2 (CyclicRing.coeffNorm_nonneg (f x₀)))
      (OF.mul_le_mul_of_nonneg_right hfx_le (OF.mul_nonneg (OF.le_of_lt (OF.div_pos hε3 hMf)) (CyclicRing.coeffNorm_nonneg h)))
    rw [← OF.mul_assoc, OF.div_mul_cancel ε3 Mf (OF.ne_of_lt hMf).symm] at hmul
    exact hmul
  have ht3 : CyclicRing.coeffNorm ((f (x₀ + h) - f x₀) * (g (x₀ + h) - g x₀)) ≤ ε3 * CyclicRing.coeffNorm h := by
    refine OF.le_trans (CyclicRing.coeffNorm_mul_le _ _) ?_
    have hsub : (x₀ + h) - x₀ = h := by
      ext k
      · change (x₀.a0 + h.a0) - x₀.a0 = h.a0; rw [OF.add_comm, OF.add_sub_cancel]
      · change (x₀.ac k + h.ac k) - x₀.ac k = h.ac k; rw [OF.add_comm, OF.add_sub_cancel]
    have hfc : CyclicRing.coeffNorm (f (x₀ + h) - f x₀) ≤ ε3 / MLg :=
      OF.le_of_lt (OF.lt_of_lt_of_le (hm3 (x₀ + h) (by rw [hsub]; exact hh3)) (OF.fmin_le_right _ _))
    have hgc : CyclicRing.coeffNorm (g (x₀ + h) - g x₀) ≤ MLg * CyclicRing.coeffNorm h := by
      have hsplit : g (x₀ + h) - g x₀ = (g (x₀ + h) - g x₀ - Lg * h) + Lg * h := by
        ext k
        · exact (OF.sub_add_cancel ((g (x₀ + h)).a0 - (g x₀).a0) (Lg * h).a0).symm
        · exact (OF.sub_add_cancel ((g (x₀ + h)).ac k - (g x₀).ac k) ((Lg * h).ac k)).symm
      rw [hsplit]
      have hb4 := hm4 h hh4; rw [OF.one_mul] at hb4
      have hle := OF.le_trans (CyclicRing.coeffNorm_add_le _ _) (OF.add_le_add hb4 (CyclicRing.coeffNorm_mul_le Lg h))
      have hfac : CyclicRing.coeffNorm h + CyclicRing.coeffNorm Lg * CyclicRing.coeffNorm h = MLg * CyclicRing.coeffNorm h := by
        rw [OF.right_distrib, OF.one_mul, OF.add_comm]
      rw [hfac] at hle; exact hle
    have hmul := OF.le_trans
      (OF.mul_le_mul_of_nonneg_right hfc (CyclicRing.coeffNorm_nonneg _))
      (OF.mul_le_mul_of_nonneg_left hgc (OF.le_of_lt (OF.div_pos hε3 hMLg)))
    rw [← OF.mul_assoc, OF.mul_div_cancel ε3 MLg (OF.ne_of_lt hMLg).symm] at hmul
    exact hmul
  have htot := OF.le_trans (CyclicRing.coeffNorm_add_le _ _)
    (OF.add_le_add (OF.le_trans (CyclicRing.coeffNorm_add_le _ _) (OF.add_le_add ht1 ht2)) ht3)
  have h3 : ε3 * CyclicRing.coeffNorm h + ε3 * CyclicRing.coeffNorm h + ε3 * CyclicRing.coeffNorm h =
      ε * CyclicRing.coeffNorm h := by
    rw [← OF.right_distrib, ← OF.right_distrib]
    congr 1
    have h3eq : (OF.ofNat 3 : F) = 1 + 1 + 1 := by
      change ((0 + 1) + 1) + 1 = 1 + 1 + 1; rw [OF.zero_add]
    calc ε3 + ε3 + ε3 = ε3 * (1 + 1 + 1) := by
            rw [OF.left_distrib, OF.left_distrib, OF.mul_one]
      _ = ε3 * OF.ofNat 3 := by rw [← h3eq]
      _ = ε := OF.mul_div_cancel ε (OF.ofNat 3) (OF.ne_of_lt (OF.ofNat_pos (by omega : 0 < 3))).symm
  rw [h3] at htot
  exact htot

def powDeriv (k : Nat) (x₀ : CyclicRing F n) : CyclicRing F n :=
  match k with
  | 0 => 0
  | m + 1 => CyclicRing.smul (OF.ofNat (m + 1)) (CyclicRing.pow x₀ m)

-- Power Rule: (x^k)' = k * x^(k-1)
theorem hasADerivAt_pow (hω : PrimRoot F n ω) (k : Nat) (x₀ : CyclicRing F n) :
    HasADerivAt (fun x => CyclicRing.pow x k) (powDeriv k x₀) x₀ := by
  induction k with
  | zero => exact hasADerivAt_const hω 1 x₀
  | succ m ih =>
    have hder : powDeriv m x₀ * x₀ + CyclicRing.pow x₀ m * 1 = powDeriv (m + 1) x₀ := by
      cases m with
      | zero =>
        unfold powDeriv
        rw [CyclicRing.zero_mul hω, CyclicRing.zero_add, CyclicRing.mul_one hω]
        change (1 : CyclicRing F n) = CyclicRing.smul (0 + 1) 1
        rw [OF.zero_add, CyclicRing.one_smul]
      | succ r =>
        unfold powDeriv
        rw [CyclicRing.mul_one hω]
        have hsm : CyclicRing.smul (OF.ofNat (r + 1)) (CyclicRing.pow x₀ r) * x₀ =
            CyclicRing.smul (OF.ofNat (r + 1)) (CyclicRing.pow x₀ (r + 1)) := by
          apply wedderburn_inj hω
          change wedderburn ω (CyclicRing.smul (OF.ofNat (r + 1)) (CyclicRing.pow x₀ r) * x₀) =
                 wedderburn ω (CyclicRing.smul (OF.ofNat (r + 1)) (CyclicRing.pow x₀ r * x₀))
          rw [wedderburn_mul hω, wedderburn_smul, wedderburn_smul, wedderburn_mul hω]
          apply Wedderburn.ext
          · exact OF.mul_assoc _ _ _
          · exact OF.mul_assoc _ _ _
          · intro _; exact OF.mul_assoc _ _ _
          · intro _; exact Cpx.mul_assoc _ _ _
        rw [hsm]
        change CyclicRing.smul (OF.ofNat (r + 1)) (CyclicRing.pow x₀ (r + 1)) + CyclicRing.pow x₀ (r + 1) =
               CyclicRing.smul (OF.ofNat (r + 1) + 1) (CyclicRing.pow x₀ (r + 1))
        rw [CyclicRing.add_smul, CyclicRing.one_smul]
    have hmul := hasADerivAt_mul hω ih (hasADerivAt_id hω x₀)
    change HasADerivAt (fun x => CyclicRing.pow x m * x) (powDeriv (m + 1) x₀) x₀
    rw [← hder]
    exact hmul

-- Chain Rule: (g ∘ f)'(x₀) = g'(f(x₀)) * f'(x₀)
theorem hasADerivAt_comp (hω : PrimRoot F n ω)
    {f g : CyclicRing F n → CyclicRing F n} {Lf Lg x₀ : CyclicRing F n}
    (hf : HasADerivAt f Lf x₀) (hg : HasADerivAt g Lg (f x₀)) :
    HasADerivAt (fun x => g (f x)) (Lg * Lf) x₀ := by
  intro ε hε
  let MLf := CyclicRing.coeffNorm Lf + 1
  let MLg := CyclicRing.coeffNorm Lg + 1
  have hMLf : 0 < MLf := OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (CyclicRing.coeffNorm_nonneg Lf) (1 : F); rw [OF.zero_add] at h; exact h)
  have hMLg : 0 < MLg := OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (CyclicRing.coeffNorm_nonneg Lg) (1 : F); rw [OF.zero_add] at h; exact h)
  let εf := OF.fmin 1 ((ε / OF.ofNat 2) / MLg)
  let εg := (ε / OF.ofNat 2) / MLf
  have hεf : 0 < εf := OF.lt_fmin OF.zero_lt_one (OF.div_pos (OF.half_pos hε) hMLg)
  have hεg : 0 < εg := OF.div_pos (OF.half_pos hε) hMLf
  rcases hf εf hεf with ⟨δ₁, hδ₁, hm1⟩
  rcases hg εg hεg with ⟨η, hη, hm2⟩
  rcases (hasADerivAt_continuousAt hf) η hη with ⟨δ₂, hδ₂, hm3⟩
  let δ := OF.fmin δ₁ δ₂
  have hδ : 0 < δ := OF.lt_fmin hδ₁ hδ₂
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have hh1 : CyclicRing.coeffNorm h < δ₁ := OF.lt_of_lt_of_le hh (OF.fmin_le_left _ _)
  have hh2 : CyclicRing.coeffNorm h < δ₂ := OF.lt_of_lt_of_le hh (OF.fmin_le_right _ _)
  let k := f (x₀ + h) - f x₀
  have hfk : f (x₀ + h) = f x₀ + k := by
    ext j
    · change (f (x₀ + h)).a0 = (f x₀).a0 + ((f (x₀ + h)).a0 - (f x₀).a0); rw [OF.add_comm, OF.sub_add_cancel]
    · change (f (x₀ + h)).ac j = (f x₀).ac j + ((f (x₀ + h)).ac j - (f x₀).ac j); rw [OF.add_comm, OF.sub_add_cancel]
  have hsub : (x₀ + h) - x₀ = h := by
    ext j
    · change (x₀.a0 + h.a0) - x₀.a0 = h.a0; rw [OF.add_comm, OF.add_sub_cancel]
    · change (x₀.ac j + h.ac j) - x₀.ac j = h.ac j; rw [OF.add_comm, OF.add_sub_cancel]
  have hk_lt : CyclicRing.coeffNorm k < η := hm3 (x₀ + h) (by rw [hsub]; exact hh2)
  have hb1 := hm1 h hh1
  have hb2 := hm2 k hk_lt
  have hk_le : CyclicRing.coeffNorm k ≤ MLf * CyclicRing.coeffNorm h := by
    have hsplit : k = (k - Lf * h) + Lf * h := by
      ext j
      · change k.a0 = (k.a0 - (Lf * h).a0) + (Lf * h).a0; rw [OF.sub_add_cancel]
      · change k.ac j = (k.ac j - (Lf * h).ac j) + (Lf * h).ac j; rw [OF.sub_add_cancel]
    rw [hsplit]
    have hb1' : CyclicRing.coeffNorm (k - Lf * h) ≤ CyclicRing.coeffNorm h := by
      have h1 := OF.mul_le_mul_of_nonneg_right (OF.fmin_le_left 1 ((ε / OF.ofNat 2) / MLg)) (CyclicRing.coeffNorm_nonneg h)
      rw [OF.one_mul] at h1; exact OF.le_trans hb1 h1
    have hle := OF.le_trans (CyclicRing.coeffNorm_add_le _ _) (OF.add_le_add hb1' (CyclicRing.coeffNorm_mul_le Lf h))
    have hfac : CyclicRing.coeffNorm h + CyclicRing.coeffNorm Lf * CyclicRing.coeffNorm h = MLf * CyclicRing.coeffNorm h := by
      rw [OF.right_distrib, OF.one_mul, OF.add_comm]
    rw [hfac] at hle; exact hle
  have hid : g (f (x₀ + h)) - g (f x₀) - (Lg * Lf) * h =
      (g (f x₀ + k) - g (f x₀) - Lg * k) + Lg * (k - Lf * h) := by
    rw [hfk, CyclicRing.mul_sub hω Lg k (Lf * h), CyclicRing.mul_assoc hω]
    have hsub3 : ∀ a b c : F, a - c = (a - b) + (b - c) := by
      intro a b c
      simp only [OF.sub_eq_add_neg]
      rw [OF.add_assoc, ← OF.add_assoc (-b), OF.neg_add_cancel, OF.zero_add]
    ext j
    · exact hsub3 ((g (f x₀ + k)).a0 - (g (f x₀)).a0) (Lg * k).a0 (Lg * (Lf * h)).a0
    · exact hsub3 ((g (f x₀ + k)).ac j - (g (f x₀)).ac j) ((Lg * k).ac j) ((Lg * (Lf * h)).ac j)
  rw [hid]
  have ht1 : CyclicRing.coeffNorm (g (f x₀ + k) - g (f x₀) - Lg * k) ≤ (ε / OF.ofNat 2) * CyclicRing.coeffNorm h := by
    have hmul := OF.le_trans hb2 (OF.mul_le_mul_of_nonneg_left hk_le (OF.le_of_lt hεg))
    rw [← OF.mul_assoc, OF.mul_div_cancel (ε / OF.ofNat 2) MLf (OF.ne_of_lt hMLf).symm] at hmul
    exact hmul
  have ht2 : CyclicRing.coeffNorm (Lg * (k - Lf * h)) ≤ (ε / OF.ofNat 2) * CyclicRing.coeffNorm h := by
    refine OF.le_trans (CyclicRing.coeffNorm_mul_le _ _) ?_
    have hlg_le : CyclicRing.coeffNorm Lg ≤ MLg := by
      have h' := OF.add_le_add_left OF.zero_le_one (CyclicRing.coeffNorm Lg); rw [OF.add_zero] at h'; exact h'
    have hb1' : CyclicRing.coeffNorm (k - Lf * h) ≤ ((ε / OF.ofNat 2) / MLg) * CyclicRing.coeffNorm h :=
      OF.le_trans hb1 (OF.mul_le_mul_of_nonneg_right (OF.fmin_le_right _ _) (CyclicRing.coeffNorm_nonneg h))
    have hmul := OF.le_trans
      (OF.mul_le_mul_of_nonneg_left hb1' (CyclicRing.coeffNorm_nonneg Lg))
      (OF.mul_le_mul_of_nonneg_right hlg_le (OF.mul_nonneg (OF.le_of_lt (OF.div_pos (OF.half_pos hε) hMLg)) (CyclicRing.coeffNorm_nonneg h)))
    rw [← OF.mul_assoc, OF.div_mul_cancel (ε / OF.ofNat 2) MLg (OF.ne_of_lt hMLg).symm] at hmul
    exact hmul
  have hsum := OF.add_le_add ht1 ht2
  rw [← OF.right_distrib, OF.half_add_half] at hsum
  exact OF.le_trans (CyclicRing.coeffNorm_add_le _ _) hsum

-- Exact Wedderburn-Fourier Equivalence of Differentiability
theorem hasADerivAt_iff_wedderburn (hω : PrimRoot F n ω)
    (f : CyclicRing F n → CyclicRing F n) (L x₀ : CyclicRing F n) :
    HasADerivAt f L x₀ ↔
      HasWDerivAt (fun w => wedderburn ω (f (invWedderburn ω w))) (wedderburn ω L) (wedderburn ω x₀) := by
  let C : F := 1 + OF.ofNat 4 * OF.ofNat n
  have hC : 0 < C := bound_pos n
  have h2C : 0 < OF.ofNat 2 * C := OF.mul_pos OF.two_pos hC
  constructor
  · intro hf ε hε
    rcases hf (ε / (OF.ofNat 2 * C)) (OF.div_pos hε h2C) with ⟨δ, hδ, hm⟩
    refine ⟨δ / C, OF.div_pos hδ hC, fun h hh => ?_⟩
    let hA := invWedderburn ω h
    have hhA_le : CyclicRing.coeffNorm hA ≤ C * Wedderburn.wedNorm h := coeffNorm_invWedderburn_le hω h
    have hhA_lt : CyclicRing.coeffNorm hA < δ := by
      have h1 := OF.mul_lt_mul_of_pos_left hh hC
      rw [OF.div_mul_cancel δ C (OF.ne_of_lt hC).symm] at h1
      exact OF.lt_of_le_of_lt hhA_le h1
    have hb := hm hA hhA_lt
    have heq : wedderburn ω (f (invWedderburn ω (wedderburn ω x₀ + h))) -
               wedderburn ω (f (invWedderburn ω (wedderburn ω x₀))) - wedderburn ω L * h =
               wedderburn ω (f (x₀ + hA) - f x₀ - L * hA) := by
      have hadd : invWedderburn ω (wedderburn ω x₀ + h) = x₀ + hA := by
        apply wedderburn_inj hω
        rw [wedderburn_invWedderburn hω, wedderburn_add, wedderburn_invWedderburn hω]
      rw [hadd, invWedderburn_wedderburn hω, wedderburn_sub, wedderburn_sub,
          wedderburn_mul hω, wedderburn_invWedderburn hω]
    rw [heq]
    refine OF.le_trans (wedNorm_le_two_coeffNorm hω _) ?_
    have h1 := OF.mul_le_mul_of_nonneg_left (OF.le_trans hb (OF.mul_le_mul_of_nonneg_left hhA_le (OF.le_of_lt (OF.div_pos hε h2C)))) (OF.le_of_lt OF.two_pos)
    have hsimp : OF.ofNat 2 * (ε / (OF.ofNat 2 * C) * (C * Wedderburn.wedNorm h)) = ε * Wedderburn.wedNorm h := by
      rw [← OF.mul_assoc (OF.ofNat 2), ← OF.mul_assoc (OF.ofNat 2 * (ε / (OF.ofNat 2 * C))),
          OF.mul_comm (OF.ofNat 2) (ε / (OF.ofNat 2 * C)), OF.mul_assoc (ε / (OF.ofNat 2 * C)),
          OF.mul_div_cancel ε (OF.ofNat 2 * C) (OF.ne_of_lt h2C).symm]
    rw [hsimp] at h1; exact h1
  · intro hg ε hε
    rcases hg (ε / (OF.ofNat 2 * C)) (OF.div_pos hε h2C) with ⟨δ, hδ, hm⟩
    refine ⟨δ / OF.ofNat 2, OF.half_pos hδ, fun h hh => ?_⟩
    have hw_le : Wedderburn.wedNorm (wedderburn ω h) ≤ OF.ofNat 2 * CyclicRing.coeffNorm h :=
      wedNorm_le_two_coeffNorm hω h
    have hw_lt : Wedderburn.wedNorm (wedderburn ω h) < δ := by
      have h1 := OF.mul_lt_mul_of_pos_left hh OF.two_pos
      rw [OF.div_mul_cancel δ (OF.ofNat 2) (OF.ne_of_lt OF.two_pos).symm] at h1
      exact OF.lt_of_le_of_lt hw_le h1
    have hb := hm (wedderburn ω h) hw_lt
    have heq : wedderburn ω (f (invWedderburn ω (wedderburn ω x₀ + wedderburn ω h))) -
               wedderburn ω (f (invWedderburn ω (wedderburn ω x₀))) - wedderburn ω L * wedderburn ω h =
               wedderburn ω (f (x₀ + h) - f x₀ - L * h) := by
      rw [← wedderburn_add, invWedderburn_wedderburn hω, invWedderburn_wedderburn hω,
          ← wedderburn_mul hω, ← wedderburn_sub, ← wedderburn_sub]
    rw [heq] at hb
    refine OF.le_trans (coeffNorm_le_bound_wedNorm hω _) ?_
    have h1 := OF.mul_le_mul_of_nonneg_left (OF.le_trans hb (OF.mul_le_mul_of_nonneg_left hw_le (OF.le_of_lt (OF.div_pos hε h2C)))) (OF.le_of_lt hC)
    have hsimp : C * (ε / (OF.ofNat 2 * C) * (OF.ofNat 2 * CyclicRing.coeffNorm h)) = ε * CyclicRing.coeffNorm h := by
      rw [← OF.mul_assoc C, ← OF.mul_assoc (C * (ε / (OF.ofNat 2 * C))),
          OF.mul_comm C (ε / (OF.ofNat 2 * C)), OF.mul_assoc (ε / (OF.ofNat 2 * C)),
          OF.mul_comm C (OF.ofNat 2),
          OF.mul_div_cancel ε (OF.ofNat 2 * C) (OF.ne_of_lt h2C).symm]
    rw [hsimp] at h1; exact h1

-- ============================================================
-- Theorem 2: Cauchy-Riemann Rigidity on Complex Wedderburn Factors (n >= 3)
-- ============================================================

def cpxBasisRe (j : Fin ((n - 1) / 2)) : Wedderburn F n :=
  { r0 := 0, r1 := 0, rhalf := fun _ => 0,
    cpx := fun k => if k = j then 1 else 0 }

def cpxBasisIm (j : Fin ((n - 1) / 2)) : Wedderburn F n :=
  { r0 := 0, r1 := 0, rhalf := fun _ => 0,
    cpx := fun k => if k = j then Cpx.I else 0 }

theorem wedNorm_smul_cpxBasisRe (j : Fin ((n - 1) / 2)) (t : F) :
    Wedderburn.wedNorm (Wedderburn.smul t (cpxBasisRe j)) = OF.abs t := by
  apply OF.le_antisymm
  · apply Wedderburn.wedNorm_le (OF.abs_nonneg t)
    · change OF.abs (t * 0) ≤ _; rw [OF.mul_zero, OF.abs_zero]; exact OF.abs_nonneg t
    · change OF.abs (t * 0) ≤ _; rw [OF.mul_zero, OF.abs_zero]; exact OF.abs_nonneg t
    · intro _; change OF.abs (t * 0) ≤ _; rw [OF.mul_zero, OF.abs_zero]; exact OF.abs_nonneg t
    · intro k; change Cpx.norm1 (Cpx.ofReal t * (if k = j then 1 else 0)) ≤ _
      by_cases hkj : k = j
      · simp only [hkj, ite_true, Cpx.mul_one, Cpx.norm1_ofReal]; exact OF.le_refl _
      · simp only [hkj, ite_false, Cpx.mul_zero, Cpx.norm1_zero]; exact OF.abs_nonneg t
  · have h := Wedderburn.norm1_cpx_le_wedNorm (Wedderburn.smul t (cpxBasisRe j)) j
    change Cpx.norm1 (Cpx.ofReal t * (if j = j then 1 else 0)) ≤ _ at h
    simp only [ite_true, Cpx.mul_one, Cpx.norm1_ofReal] at h
    exact h

theorem wedNorm_smul_cpxBasisIm (j : Fin ((n - 1) / 2)) (t : F) :
    Wedderburn.wedNorm (Wedderburn.smul t (cpxBasisIm j)) = OF.abs t := by
  apply OF.le_antisymm
  · apply Wedderburn.wedNorm_le (OF.abs_nonneg t)
    · change OF.abs (t * 0) ≤ _; rw [OF.mul_zero, OF.abs_zero]; exact OF.abs_nonneg t
    · change OF.abs (t * 0) ≤ _; rw [OF.mul_zero, OF.abs_zero]; exact OF.abs_nonneg t
    · intro _; change OF.abs (t * 0) ≤ _; rw [OF.mul_zero, OF.abs_zero]; exact OF.abs_nonneg t
    · intro k; change Cpx.norm1 (Cpx.ofReal t * (if k = j then Cpx.I else 0)) ≤ _
      by_cases hkj : k = j
      · simp only [hkj, ite_true, Cpx.ofReal_mul_cpx]
        unfold Cpx.norm1 Cpx.I
        simp only [OF.mul_zero, OF.mul_one, OF.abs_zero, OF.zero_add]; exact OF.le_refl _
      · simp only [hkj, ite_false, Cpx.mul_zero, Cpx.norm1_zero]; exact OF.abs_nonneg t
  · have h := Wedderburn.norm1_cpx_le_wedNorm (Wedderburn.smul t (cpxBasisIm j)) j
    change Cpx.norm1 (Cpx.ofReal t * (if j = j then Cpx.I else 0)) ≤ _ at h
    simp only [ite_true, Cpx.ofReal_mul_cpx] at h
    unfold Cpx.norm1 Cpx.I at h
    simp only [OF.mul_zero, OF.mul_one, OF.abs_zero, OF.zero_add] at h
    exact h

-- Cauchy-Riemann Equations: For every A-differentiable f and every complex factor j,
-- writing g_j(w0 + u e_j + v i e_j) = P(u,v) + i Q(u,v):
--   ∂P/∂u = Re(L_j) = ∂Q/∂v   AND   ∂Q/∂u = Im(L_j) = -∂P/∂v
theorem hasADerivAt_cauchy_riemann (hω : PrimRoot F n ω)
    {f : CyclicRing F n → CyclicRing F n} {L x₀ : CyclicRing F n}
    (hf : HasADerivAt f L x₀) (j : Fin ((n - 1) / 2)) :
    let g := fun w => wedderburn ω (f (invWedderburn ω w))
    let w₀ := wedderburn ω x₀
    let Lj := (wedderburn ω L).cpx j
    HasRealDerivAt0 (fun u => ((g (w₀ + Wedderburn.smul u (cpxBasisRe j))).cpx j).re) Lj.re ∧
    HasRealDerivAt0 (fun v => ((g (w₀ + Wedderburn.smul v (cpxBasisIm j))).cpx j).im) Lj.re ∧
    HasRealDerivAt0 (fun u => ((g (w₀ + Wedderburn.smul u (cpxBasisRe j))).cpx j).im) Lj.im ∧
    HasRealDerivAt0 (fun v => ((g (w₀ + Wedderburn.smul v (cpxBasisIm j))).cpx j).re) (-Lj.im) := by
  have hw := (hasADerivAt_iff_wedderburn hω f L x₀).mp hf
  let g := fun w => wedderburn ω (f (invWedderburn ω w))
  let w₀ := wedderburn ω x₀
  let Lj := (wedderburn ω L).cpx j
  have hre_le : ∀ z : Cpx F, OF.abs z.re ≤ Cpx.norm1 z := fun z => by
    unfold Cpx.norm1; have h := OF.add_le_add_left (OF.abs_nonneg z.im) (OF.abs z.re); rw [OF.add_zero] at h; exact h
  have him_le : ∀ z : Cpx F, OF.abs z.im ≤ Cpx.norm1 z := fun z => by
    unfold Cpx.norm1; have h := OF.add_le_add_right (OF.abs_nonneg z.re) (OF.abs z.im); rw [OF.zero_add] at h; exact h
  have h0re : w₀ + Wedderburn.smul (0 : F) (cpxBasisRe j) = w₀ := by
    apply Wedderburn.ext
    · change w₀.r0 + 0 * 0 = w₀.r0; rw [OF.mul_zero, OF.add_zero]
    · change w₀.r1 + 0 * 0 = w₀.r1; rw [OF.mul_zero, OF.add_zero]
    · intro _; change w₀.rhalf _ + 0 * 0 = w₀.rhalf _; rw [OF.mul_zero, OF.add_zero]
    · intro k; change w₀.cpx k + Cpx.ofReal 0 * _ = w₀.cpx k; rw [show Cpx.ofReal (0 : F) = 0 from rfl, Cpx.zero_mul, Cpx.add_zero]
  have h0im : w₀ + Wedderburn.smul (0 : F) (cpxBasisIm j) = w₀ := by
    apply Wedderburn.ext
    · change w₀.r0 + 0 * 0 = w₀.r0; rw [OF.mul_zero, OF.add_zero]
    · change w₀.r1 + 0 * 0 = w₀.r1; rw [OF.mul_zero, OF.add_zero]
    · intro _; change w₀.rhalf _ + 0 * 0 = w₀.rhalf _; rw [OF.mul_zero, OF.add_zero]
    · intro k; change w₀.cpx k + Cpx.ofReal 0 * _ = w₀.cpx k; rw [show Cpx.ofReal (0 : F) = 0 from rfl, Cpx.zero_mul, Cpx.add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ∂P/∂u = Re(Lj)
    intro ε hε; rcases hw ε hε with ⟨δ, hδ, hm⟩
    refine ⟨δ, hδ, fun u hu => ?_⟩
    have hb := hm (Wedderburn.smul u (cpxBasisRe j)) (by rw [wedNorm_smul_cpxBasisRe]; exact hu)
    rw [wedNorm_smul_cpxBasisRe] at hb
    have hcomp := OF.le_trans (hre_le _) (OF.le_trans (Wedderburn.norm1_cpx_le_wedNorm _ j) hb)
    have heq : ((g (w₀ + Wedderburn.smul u (cpxBasisRe j)) - g w₀ - wedderburn ω L * Wedderburn.smul u (cpxBasisRe j)).cpx j).re =
        ((g (w₀ + Wedderburn.smul u (cpxBasisRe j))).cpx j).re - ((g (w₀ + Wedderburn.smul 0 (cpxBasisRe j))).cpx j).re - Lj.re * u := by
      rw [h0re]
      change ((g (w₀ + Wedderburn.smul u (cpxBasisRe j))).cpx j).re - ((g w₀).cpx j).re -
        (Lj * (Cpx.ofReal u * (if j = j then 1 else 0))).re = _
      simp only [ite_true, Cpx.mul_one, Cpx.mul_comm Lj (Cpx.ofReal u), Cpx.ofReal_mul_cpx]
      rw [OF.mul_comm u Lj.re]
    dsimp only; rw [← heq]; exact hcomp
  · -- ∂Q/∂v = Re(Lj)
    intro ε hε; rcases hw ε hε with ⟨δ, hδ, hm⟩
    refine ⟨δ, hδ, fun v hv => ?_⟩
    have hb := hm (Wedderburn.smul v (cpxBasisIm j)) (by rw [wedNorm_smul_cpxBasisIm]; exact hv)
    rw [wedNorm_smul_cpxBasisIm] at hb
    have hcomp := OF.le_trans (him_le _) (OF.le_trans (Wedderburn.norm1_cpx_le_wedNorm _ j) hb)
    have heq : ((g (w₀ + Wedderburn.smul v (cpxBasisIm j)) - g w₀ - wedderburn ω L * Wedderburn.smul v (cpxBasisIm j)).cpx j).im =
        ((g (w₀ + Wedderburn.smul v (cpxBasisIm j))).cpx j).im - ((g (w₀ + Wedderburn.smul 0 (cpxBasisIm j))).cpx j).im - Lj.re * v := by
      rw [h0im]
      change ((g (w₀ + Wedderburn.smul v (cpxBasisIm j))).cpx j).im - ((g w₀).cpx j).im -
        (Lj * (Cpx.ofReal v * (if j = j then Cpx.I else 0))).im = _
      simp only [ite_true, Cpx.ofReal_mul_cpx]
      change _ - (Lj.re * (v * 1) + Lj.im * (v * 0)) = _
      rw [OF.mul_one, OF.mul_zero, OF.mul_zero, OF.add_zero]
    dsimp only; rw [← heq]; exact hcomp
  · -- ∂Q/∂u = Im(Lj)
    intro ε hε; rcases hw ε hε with ⟨δ, hδ, hm⟩
    refine ⟨δ, hδ, fun u hu => ?_⟩
    have hb := hm (Wedderburn.smul u (cpxBasisRe j)) (by rw [wedNorm_smul_cpxBasisRe]; exact hu)
    rw [wedNorm_smul_cpxBasisRe] at hb
    have hcomp := OF.le_trans (him_le _) (OF.le_trans (Wedderburn.norm1_cpx_le_wedNorm _ j) hb)
    have heq : ((g (w₀ + Wedderburn.smul u (cpxBasisRe j)) - g w₀ - wedderburn ω L * Wedderburn.smul u (cpxBasisRe j)).cpx j).im =
        ((g (w₀ + Wedderburn.smul u (cpxBasisRe j))).cpx j).im - ((g (w₀ + Wedderburn.smul 0 (cpxBasisRe j))).cpx j).im - Lj.im * u := by
      rw [h0re]
      change ((g (w₀ + Wedderburn.smul u (cpxBasisRe j))).cpx j).im - ((g w₀).cpx j).im -
        (Lj * (Cpx.ofReal u * (if j = j then 1 else 0))).im = _
      simp only [ite_true, Cpx.mul_one, Cpx.mul_comm Lj (Cpx.ofReal u), Cpx.ofReal_mul_cpx]
      rw [OF.mul_comm u Lj.im]
    dsimp only; rw [← heq]; exact hcomp
  · -- ∂P/∂v = -Im(Lj)
    intro ε hε; rcases hw ε hε with ⟨δ, hδ, hm⟩
    refine ⟨δ, hδ, fun v hv => ?_⟩
    have hb := hm (Wedderburn.smul v (cpxBasisIm j)) (by rw [wedNorm_smul_cpxBasisIm]; exact hv)
    rw [wedNorm_smul_cpxBasisIm] at hb
    have hcomp := OF.le_trans (hre_le _) (OF.le_trans (Wedderburn.norm1_cpx_le_wedNorm _ j) hb)
    have heq : ((g (w₀ + Wedderburn.smul v (cpxBasisIm j)) - g w₀ - wedderburn ω L * Wedderburn.smul v (cpxBasisIm j)).cpx j).re =
        ((g (w₀ + Wedderburn.smul v (cpxBasisIm j))).cpx j).re - ((g (w₀ + Wedderburn.smul 0 (cpxBasisIm j))).cpx j).re - (-Lj.im) * v := by
      rw [h0im]
      change ((g (w₀ + Wedderburn.smul v (cpxBasisIm j))).cpx j).re - ((g w₀).cpx j).re -
        (Lj * (Cpx.ofReal v * (if j = j then Cpx.I else 0))).re = _
      simp only [ite_true, Cpx.ofReal_mul_cpx]
      change _ - (Lj.re * (v * 0) - Lj.im * (v * 1)) = _
      rw [OF.mul_zero, OF.mul_zero, OF.mul_one, OF.neg_mul]
      congr 1
      change 0 + -(Lj.im * v) = -(Lj.im * v)
      rw [OF.zero_add]
    dsimp only; rw [← heq]; exact hcomp

-- Uniqueness of 1D real derivative at 0
theorem hasRealDerivAt0_unique {φ : F → F} {d₁ d₂ : F}
    (h1 : HasRealDerivAt0 φ d₁) (h2 : HasRealDerivAt0 φ d₂) : d₁ = d₂ := by
  apply OF.eq_of_abs_sub_le_all
  intro ε hε
  rcases h1 (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₁, hδ₁, hm1⟩
  rcases h2 (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₂, hδ₂, hm2⟩
  let t : F := OF.fmin δ₁ δ₂ / OF.ofNat 2
  have ht : 0 < t := OF.half_pos (OF.lt_fmin hδ₁ hδ₂)
  have ht1 : OF.abs t < δ₁ := by
    rw [OF.abs_of_nonneg (OF.le_of_lt ht)]
    exact OF.lt_of_lt_of_le (OF.half_lt_self (OF.lt_fmin hδ₁ hδ₂)) (OF.fmin_le_left _ _)
  have ht2 : OF.abs t < δ₂ := by
    rw [OF.abs_of_nonneg (OF.le_of_lt ht)]
    exact OF.lt_of_lt_of_le (OF.half_lt_self (OF.lt_fmin hδ₁ hδ₂)) (OF.fmin_le_right _ _)
  have hb1 := hm1 t ht1
  have hb2 := hm2 t ht2
  have hdiff : (d₁ - d₂) * t = (φ t - φ 0 - d₂ * t) - (φ t - φ 0 - d₁ * t) := by
    have hsubF' : ∀ a b c : F, a - b = (c - b) - (c - a) := by
      intro a b c
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      calc a + -b = (c + -c) + (-b + a) := by rw [OF.add_neg_cancel, OF.zero_add, OF.add_comm]
        _ = (c + -b) + (-c + a) := by
            rw [OF.add_assoc c (-c), ← OF.add_assoc (-c) (-b) a, OF.add_comm (-c) (-b),
                OF.add_assoc (-b) (-c) a, ← OF.add_assoc]
    rw [OF.sub_mul]
    exact hsubF' (d₁ * t) (d₂ * t) (φ t - φ 0)
  have hle : OF.abs (d₁ - d₂) * t ≤ ε * t := by
    rw [← OF.abs_of_nonneg (OF.le_of_lt ht), ← OF.abs_mul, hdiff]
    have htri := OF.abs_add_le (φ t - φ 0 - d₂ * t) (-(φ t - φ 0 - d₁ * t))
    rw [OF.abs_neg] at htri
    have hsum := OF.add_le_add hb2 hb1
    rw [← OF.right_distrib, OF.half_add_half] at hsum
    exact OF.le_trans htri hsum
  have hcancel := OF.mul_le_mul_of_nonneg_right hle (OF.le_of_lt (OF.inv_pos ht))
  rw [OF.mul_assoc, OF.mul_assoc, OF.mul_inv_cancel t (OF.ne_of_lt ht).symm, OF.mul_one, OF.mul_one] at hcancel
  exact hcancel

-- ============================================================
-- Theorem 3: Sharp n <= 2 vs n >= 3 Differentiability Separation
-- star(x) is A-differentiable everywhere for n <= 2,
-- yet NOWHERE A-differentiable for every n >= 3!
-- ============================================================

theorem star_hasADerivAt_le2 (hω : PrimRoot F n ω) (hn : n ≤ 2) (x₀ : CyclicRing F n) :
    HasADerivAt (CyclicRing.star (F := F) (n := n)) 1 x₀ := by
  have heq : (CyclicRing.star (F := F) (n := n)) = fun x => x := funext (CyclicRing.star_eq_id_le2 hn)
  rw [heq]; exact hasADerivAt_id hω x₀

theorem star_not_hasADerivAt_ge3 (hω : PrimRoot F n ω) (hn3 : 3 ≤ n)
    (x₀ L : CyclicRing F n) :
    ¬ HasADerivAt (CyclicRing.star (F := F) (n := n)) L x₀ := by
  intro hder
  have hc : 0 < (n - 1) / 2 := by omega
  let j : Fin ((n - 1) / 2) := ⟨0, hc⟩
  have hcr := hasADerivAt_cauchy_riemann hω hder j
  have hPu : HasRealDerivAt0 (fun u => ((wedderburn ω (CyclicRing.star (invWedderburn ω (wedderburn ω x₀ + Wedderburn.smul u (cpxBasisRe j))))).cpx j).re) 1 := by
    intro ε hε
    refine ⟨1, OF.zero_lt_one, fun u _ => ?_⟩
    have hval : ∀ t : F, ((wedderburn ω (CyclicRing.star (invWedderburn ω (wedderburn ω x₀ + Wedderburn.smul t (cpxBasisRe j))))).cpx j).re =
        ((wedderburn ω x₀).cpx j).re + t := by
      intro t
      rw [wedderburn_star hω, wedderburn_invWedderburn hω]
      change ((wedderburn ω x₀).cpx j + Cpx.ofReal t * (if j = j then 1 else 0)).re = _
      simp only [ite_true, Cpx.mul_one]; rfl
    dsimp only
    rw [hval u, hval 0, OF.add_zero, OF.one_mul, OF.add_comm ((wedderburn ω x₀).cpx j).re,
        OF.add_sub_cancel, OF.sub_self, OF.abs_zero]
    exact OF.mul_nonneg (OF.le_of_lt hε) (OF.abs_nonneg u)
  have hQv : HasRealDerivAt0 (fun v => ((wedderburn ω (CyclicRing.star (invWedderburn ω (wedderburn ω x₀ + Wedderburn.smul v (cpxBasisIm j))))).cpx j).im) (-1) := by
    intro ε hε
    refine ⟨1, OF.zero_lt_one, fun v _ => ?_⟩
    have hval : ∀ t : F, ((wedderburn ω (CyclicRing.star (invWedderburn ω (wedderburn ω x₀ + Wedderburn.smul t (cpxBasisIm j))))).cpx j).im =
        -(((wedderburn ω x₀).cpx j).im + t) := by
      intro t
      rw [wedderburn_star hω, wedderburn_invWedderburn hω]
      change -((wedderburn ω x₀).cpx j + Cpx.ofReal t * (if j = j then Cpx.I else 0)).im = _
      simp only [ite_true, Cpx.ofReal_mul_cpx]
      change -(((wedderburn ω x₀).cpx j).im + t * 1) = _
      rw [OF.mul_one]
    dsimp only
    rw [hval v, hval 0, OF.add_zero, OF.neg_add, OF.neg_mul, OF.one_mul]
    have h0 : (-((wedderburn ω x₀).cpx j).im + -v) - (-((wedderburn ω x₀).cpx j).im) - (-v) = 0 := by
      rw [OF.add_comm (-((wedderburn ω x₀).cpx j).im), OF.add_sub_cancel, OF.sub_self]
    rw [h0, OF.abs_zero]
    exact OF.mul_nonneg (OF.le_of_lt hε) (OF.abs_nonneg v)
  have h1 : ((wedderburn ω L).cpx j).re = 1 := hasRealDerivAt0_unique hcr.1 hPu
  have h2 : ((wedderburn ω L).cpx j).re = -1 := hasRealDerivAt0_unique hcr.2.1 hQv
  have h1eq : (1 : F) = -1 := h1.symm.trans h2
  have h20 : OF.ofNat 2 = (0 : F) := by
    change (0 + 1) + 1 = 0
    rw [OF.zero_add]
    have h := congrArg (· + 1) h1eq
    rw [OF.neg_add_cancel] at h; exact h
  exact (OF.ne_of_lt OF.two_pos).symm h20

end Differentiability

-- ============================================================
-- Section 7: Integrable Functions on R_n(I), Path Integrals, FTC,
--            and the Sharp n >= 3 Non-Exactness Obstruction (Pillar 3 of OP22)
-- ============================================================

section Integration

variable {F : Type} [OrderedField F] {n : Nat} {ω : Cpx F}

def natSumA (f : Nat → CyclicRing F n) : Nat → CyclicRing F n
  | 0 => 0
  | k + 1 => natSumA f k + f k

def natSumW (f : Nat → Wedderburn F n) : Nat → Wedderburn F n
  | 0 => 0
  | k + 1 => natSumW f k + f k

theorem wedderburn_natSumA (f : Nat → CyclicRing F n) (m : Nat) :
    wedderburn ω (natSumA f m) = natSumW (fun k => wedderburn ω (f k)) m := by
  induction m with
  | zero => exact wedderburn_zero
  | succ k ih => simp only [natSumA, natSumW, wedderburn_add, ih]

theorem coeffNorm_natSumA_le (f : Nat → CyclicRing F n) (m : Nat) :
    CyclicRing.coeffNorm (natSumA f m) ≤ natSumF (fun k => CyclicRing.coeffNorm (f k)) m := by
  induction m with
  | zero => simp only [natSumA, natSumF, CyclicRing.coeffNorm_zero]; exact OF.le_refl 0
  | succ k ih =>
    simp only [natSumA, natSumF]
    exact OF.le_trans (CyclicRing.coeffNorm_add_le _ _) (OF.add_le_add_right ih _)

theorem natSumA_add (f g : Nat → CyclicRing F n) (m : Nat) :
    natSumA (fun k => f k + g k) m = natSumA f m + natSumA g m := by
  induction m with
  | zero => exact (CyclicRing.add_zero 0).symm
  | succ k ih =>
    simp only [natSumA, ih]
    rw [CyclicRing.add_assoc, ← CyclicRing.add_assoc (natSumA g k) (f k) (g k),
        CyclicRing.add_comm (natSumA g k) (f k), CyclicRing.add_assoc (f k), ← CyclicRing.add_assoc]

theorem natSumA_sub (f g : Nat → CyclicRing F n) (m : Nat) :
    natSumA (fun k => f k - g k) m = natSumA f m - natSumA g m := by
  induction m with
  | zero =>
    change (0 : CyclicRing F n) = 0 + -(0 : CyclicRing F n)
    ext j
    · change (0 : F) = 0 + -0; rw [OF.neg_zero, OF.add_zero]
    · change (0 : F) = 0 + -0; rw [OF.neg_zero, OF.add_zero]
  | succ k ih =>
    simp only [natSumA, ih]
    ext j
    · change ((natSumA f k).a0 - (natSumA g k).a0) + ((f k).a0 - (g k).a0) =
             ((natSumA f k).a0 + (f k).a0) - ((natSumA g k).a0 + (g k).a0)
      simp only [OF.sub_eq_add_neg, OF.neg_add]
      rw [OF.add_assoc (natSumA f k).a0, ← OF.add_assoc (-(natSumA g k).a0) (f k).a0 (-(g k).a0),
          OF.add_comm (-(natSumA g k).a0) (f k).a0, OF.add_assoc (f k).a0, ← OF.add_assoc]
    · change ((natSumA f k).ac j - (natSumA g k).ac j) + ((f k).ac j - (g k).ac j) =
             ((natSumA f k).ac j + (f k).ac j) - ((natSumA g k).ac j + (g k).ac j)
      simp only [OF.sub_eq_add_neg, OF.neg_add]
      rw [OF.add_assoc ((natSumA f k).ac j), ← OF.add_assoc (-((natSumA g k).ac j)) ((f k).ac j) (-((g k).ac j)),
          OF.add_comm (-((natSumA g k).ac j)) ((f k).ac j), OF.add_assoc ((f k).ac j), ← OF.add_assoc]

theorem natSumA_mul_left (hω : PrimRoot F n ω) (c : CyclicRing F n) (f : Nat → CyclicRing F n) (m : Nat) :
    natSumA (fun k => c * f k) m = c * natSumA f m := by
  induction m with
  | zero => exact (CyclicRing.mul_zero hω c).symm
  | succ k ih => simp only [natSumA, ih, CyclicRing.left_distrib hω]

theorem natSumA_telesc (G : Nat → CyclicRing F n) (m : Nat) :
    natSumA (fun k => G (k + 1) - G k) m = G m - G 0 := by
  induction m with
  | zero => exact (CyclicRing.sub_self (G 0)).symm
  | succ k ih =>
    simp only [natSumA, ih]
    ext j
    · change ((G k).a0 - (G 0).a0) + ((G (k + 1)).a0 - (G k).a0) = (G (k + 1)).a0 - (G 0).a0
      simp only [OF.sub_eq_add_neg]
      rw [OF.add_comm ((G k).a0 + -(G 0).a0), OF.add_assoc (G (k + 1)).a0,
          ← OF.add_assoc (-(G k).a0) (G k).a0, OF.neg_add_cancel, OF.zero_add]
    · change ((G k).ac j - (G 0).ac j) + ((G (k + 1)).ac j - (G k).ac j) = (G (k + 1)).ac j - (G 0).ac j
      simp only [OF.sub_eq_add_neg]
      rw [OF.add_comm ((G k).ac j + -((G 0).ac j)), OF.add_assoc ((G (k + 1)).ac j),
          ← OF.add_assoc (-((G k).ac j)) ((G k).ac j), OF.neg_add_cancel, OF.zero_add]

theorem natSumF_telesc (p : Nat → F) (m : Nat) :
    natSumF (fun k => p (k + 1) - p k) m = p m - p 0 := by
  induction m with
  | zero => exact (OF.sub_self (p 0)).symm
  | succ k ih =>
    change natSumF (fun k => p (k + 1) - p k) k + (p (k + 1) - p k) = p (k + 1) - p 0
    rw [ih, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    rw [OF.add_comm (p k + -p 0), OF.add_assoc (p (k + 1)),
        ← OF.add_assoc (-p k) (p k), OF.neg_add_cancel, OF.zero_add]

-- Tagged partitions of [a, b]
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

theorem TaggedPartition.wedderburn_riemannSumA {a b : F} (g : F → CyclicRing F n) (P : TaggedPartition F a b) :
    wedderburn ω (P.riemannSumA g) = P.riemannSumW (fun t => wedderburn ω (g t)) := by
  unfold TaggedPartition.riemannSumA TaggedPartition.riemannSumW
  rw [wedderburn_natSumA]
  have hcongr : ∀ (f1 f2 : Nat → Wedderburn F n) (m : Nat),
      (∀ k, k < m → f1 k = f2 k) → natSumW f1 m = natSumW f2 m := by
    intro f1 f2 m h
    induction m with
    | zero => rfl
    | succ r ihr =>
      simp only [natSumW, ihr (fun k hk => h k (Nat.lt_succ_of_lt hk)), h r (Nat.lt_succ_self r)]
  exact hcongr _ _ P.m (fun k _ => wedderburn_smul _ _)

-- Uniform partition of [a, b] into N subintervals
def uniformPartition (a b : F) (hab : a ≤ b) (N : Nat) (hN : 0 < N) : TaggedPartition F a b :=
  let step := (b - a) / OF.ofNat N
  have hstep : 0 ≤ step := OF.div_nonneg (OF.sub_nonneg.mpr hab) (OF.ofNat_pos hN)
  { m := N
    pts := fun k => a + OF.ofNat k * step
    tags := fun k => a + OF.ofNat k * step
    pt0 := by change a + 0 * step = a; rw [OF.zero_mul, OF.add_zero]
    ptm := by
      change a + OF.ofNat N * ((b - a) / OF.ofNat N) = b
      rw [OF.div_mul_cancel (b - a) (OF.ofNat N) (OF.ne_of_lt (OF.ofNat_pos hN)).symm,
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

-- Riemann Integrability Definitions
def HasRiemannIntegral (g : F → CyclicRing F n) (a b : F) (L : CyclicRing F n) : Prop :=
  a ≤ b ∧ ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ P : TaggedPartition F a b, P.mesh < δ →
      CyclicRing.coeffNorm (P.riemannSumA g - L) < ε

def HasRiemannIntegralW (g : F → Wedderburn F n) (a b : F) (L : Wedderburn F n) : Prop :=
  a ≤ b ∧ ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ P : TaggedPartition F a b, P.mesh < δ →
      Wedderburn.wedNorm (P.riemannSumW g - L) < ε

-- Uniqueness of Riemann Integral (over any Archimedean ordered field)
theorem hasRiemannIntegral_unique {F : Type} [ArchimedeanOrderedField F]
    {g : F → CyclicRing F n} {a b : F} {L₁ L₂ : CyclicRing F n}
    (h1 : HasRiemannIntegral g a b L₁) (h2 : HasRiemannIntegral g a b L₂) : L₁ = L₂ := by
  suffices h0 : CyclicRing.coeffNorm (L₁ - L₂) = 0 by
    have heq : L₁ - L₂ = 0 := CyclicRing.coeffNorm_eq_zero.mp h0
    have hadd := congrArg (· + L₂) heq
    ext k
    · have ha := congrArg CyclicRing.a0 hadd
      change (L₁.a0 - L₂.a0) + L₂.a0 = 0 + L₂.a0 at ha
      rw [OF.sub_add_cancel, OF.zero_add] at ha; exact ha
    · have ha := congrArg (fun x => x.ac k) hadd
      change (L₁.ac k - L₂.ac k) + L₂.ac k = 0 + L₂.ac k at ha
      rw [OF.sub_add_cancel, OF.zero_add] at ha; exact ha
  apply OF.abs_eq_zero.mp
  rw [OF.abs_of_nonneg (CyclicRing.coeffNorm_nonneg _)]
  apply OF.eq_zero_of_abs_le_all
  intro ε hε
  rw [OF.abs_of_nonneg (CyclicRing.coeffNorm_nonneg _)]
  rcases h1.2 (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₁, hδ₁, hm1⟩
  rcases h2.2 (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₂, hδ₂, hm2⟩
  let δ := OF.fmin δ₁ δ₂
  have hδ : 0 < δ := OF.lt_fmin hδ₁ hδ₂
  rcases ArchimedeanOrderedField.archimedean ((b - a) / δ) with ⟨N0, hN0⟩
  let N := N0 + 1
  have hN : 0 < N := Nat.succ_pos N0
  have hN_gt : (b - a) / δ < OF.ofNat N := by
    have hlt1 : (OF.ofNat N0 : F) < OF.ofNat N := by
      change (OF.ofNat N0 : F) < OF.ofNat N0 + 1
      have h := OF.add_lt_add_left OF.zero_lt_one (OF.ofNat N0 : F); rw [OF.add_zero] at h; exact h
    exact OF.lt_trans hN0 hlt1
  let P := uniformPartition a b h1.1 N hN
  have hmesh : P.mesh < δ := by
    refine OF.lt_of_le_of_lt (uniformPartition_mesh_le a b h1.1 N hN) ?_
    rw [OF.div_lt_iff (OF.ofNat_pos hN)]
    have h1' := (OF.div_lt_iff hδ).mp hN_gt
    rw [OF.mul_comm] at h1'; exact h1'
  have hb1 := hm1 P (OF.lt_of_lt_of_le hmesh (OF.fmin_le_left _ _))
  have hb2 := hm2 P (OF.lt_of_lt_of_le hmesh (OF.fmin_le_right _ _))
  have hdiff : L₁ - L₂ = (P.riemannSumA g - L₂) - (P.riemannSumA g - L₁) := by
    have hsubF : ∀ u v w : F, u - v = (w - v) - (w - u) := by
      intro u v w
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      calc u + -v = (w + -w) + (-v + u) := by rw [OF.add_neg_cancel, OF.zero_add, OF.add_comm]
        _ = (w + -v) + (-w + u) := by
            rw [OF.add_assoc w (-w), ← OF.add_assoc (-w) (-v) u, OF.add_comm (-w) (-v),
                OF.add_assoc (-v) (-w) u, ← OF.add_assoc]
    ext k
    · exact hsubF _ _ _
    · exact hsubF _ _ _
  rw [hdiff]
  have htri := CyclicRing.coeffNorm_add_le (P.riemannSumA g - L₂) (-(P.riemannSumA g - L₁))
  rw [CyclicRing.coeffNorm_neg] at htri
  have hsum := OF.lt_trans (OF.add_lt_add_right hb2 _) (OF.add_lt_add_left hb1 _)
  rw [OF.half_add_half] at hsum
  exact OF.le_of_lt (OF.lt_of_le_of_lt htri hsum)

-- Exact Wedderburn-Fourier Characterization of Riemann Integrability
theorem hasRiemannIntegral_iff_wedderburn (hω : PrimRoot F n ω)
    (g : F → CyclicRing F n) (a b : F) (L : CyclicRing F n) :
    HasRiemannIntegral g a b L ↔
      HasRiemannIntegralW (fun t => wedderburn ω (g t)) a b (wedderburn ω L) := by
  let C : F := 1 + OF.ofNat 4 * OF.ofNat n
  have hC : 0 < C := bound_pos n
  constructor
  · rintro ⟨hab, hg⟩
    refine ⟨hab, fun ε hε => ?_⟩
    rcases hg (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ, hδ, hm⟩
    refine ⟨δ, hδ, fun P hP => ?_⟩
    rw [← P.wedderburn_riemannSumA, ← wedderburn_sub]
    have h1 := wedNorm_le_two_coeffNorm hω (P.riemannSumA g - L)
    have h2 := OF.mul_lt_mul_of_pos_left (hm P hP) OF.two_pos
    rw [OF.div_mul_cancel ε (OF.ofNat 2) (OF.ne_of_lt OF.two_pos).symm] at h2
    exact OF.lt_of_le_of_lt h1 h2
  · rintro ⟨hab, hg⟩
    refine ⟨hab, fun ε hε => ?_⟩
    rcases hg (ε / C) (OF.div_pos hε hC) with ⟨δ, hδ, hm⟩
    refine ⟨δ, hδ, fun P hP => ?_⟩
    have hP' := hm P hP
    rw [← P.wedderburn_riemannSumA, ← wedderburn_sub] at hP'
    have h1 := coeffNorm_le_bound_wedNorm hω (P.riemannSumA g - L)
    have h2 := OF.mul_lt_mul_of_pos_left hP' hC
    rw [OF.div_mul_cancel ε C (OF.ne_of_lt hC).symm] at h2
    exact OF.lt_of_le_of_lt h1 h2

-- Linearity of Riemann Integrals
theorem hasRiemannIntegral_add {g₁ g₂ : F → CyclicRing F n} {a b : F} {L₁ L₂ : CyclicRing F n}
    (h1 : HasRiemannIntegral g₁ a b L₁) (h2 : HasRiemannIntegral g₂ a b L₂) :
    HasRiemannIntegral (fun t => g₁ t + g₂ t) a b (L₁ + L₂) := by
  refine ⟨h1.1, fun ε hε => ?_⟩
  rcases h1.2 (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₁, hδ₁, hm1⟩
  rcases h2.2 (ε / OF.ofNat 2) (OF.half_pos hε) with ⟨δ₂, hδ₂, hm2⟩
  refine ⟨OF.fmin δ₁ δ₂, OF.lt_fmin hδ₁ hδ₂, fun P hP => ?_⟩
  have hsum : P.riemannSumA (fun t => g₁ t + g₂ t) = P.riemannSumA g₁ + P.riemannSumA g₂ := by
    unfold TaggedPartition.riemannSumA
    rw [← natSumA_add]
    have hcongr : ∀ (f1 f2 : Nat → CyclicRing F n) (m : Nat),
        (∀ k, k < m → f1 k = f2 k) → natSumA f1 m = natSumA f2 m := by
      intro f1 f2 m h
      induction m with
      | zero => rfl
      | succ r ihr => simp only [natSumA, ihr (fun k hk => h k (Nat.lt_succ_of_lt hk)), h r (Nat.lt_succ_self r)]
    exact hcongr _ _ P.m (fun k _ => CyclicRing.smul_add _ _ _)
  rw [hsum]
  have heq : (P.riemannSumA g₁ + P.riemannSumA g₂) - (L₁ + L₂) =
      (P.riemannSumA g₁ - L₁) + (P.riemannSumA g₂ - L₂) := by
    ext k
    · change (P.riemannSumA g₁).a0 + (P.riemannSumA g₂).a0 + -(L₁.a0 + L₂.a0) =
             ((P.riemannSumA g₁).a0 + -L₁.a0) + ((P.riemannSumA g₂).a0 + -L₂.a0)
      rw [OF.neg_add, OF.add_assoc, ← OF.add_assoc (P.riemannSumA g₂).a0,
          OF.add_comm (P.riemannSumA g₂).a0 (-L₁.a0), OF.add_assoc (-L₁.a0), ← OF.add_assoc]
    · change (P.riemannSumA g₁).ac k + (P.riemannSumA g₂).ac k + -(L₁.ac k + L₂.ac k) =
             ((P.riemannSumA g₁).ac k + -L₁.ac k) + ((P.riemannSumA g₂).ac k + -L₂.ac k)
      rw [OF.neg_add, OF.add_assoc, ← OF.add_assoc ((P.riemannSumA g₂).ac k),
          OF.add_comm ((P.riemannSumA g₂).ac k) (-(L₁.ac k)), OF.add_assoc (-(L₁.ac k)), ← OF.add_assoc]
  rw [heq]
  have hb1 := hm1 P (OF.lt_of_lt_of_le hP (OF.fmin_le_left _ _))
  have hb2 := hm2 P (OF.lt_of_lt_of_le hP (OF.fmin_le_right _ _))
  have hlt := OF.lt_trans (OF.add_lt_add_right hb1 _) (OF.add_lt_add_left hb2 _)
  rw [OF.half_add_half] at hlt
  exact OF.lt_of_le_of_lt (CyclicRing.coeffNorm_add_le _ _) hlt

-- ============================================================
-- Theorem 4: Fundamental Theorem of Calculus for Uniformly Differentiable Curves
-- ============================================================

def IsUnifDerivOn (G g : F → CyclicRing F n) (a b : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ s t : F, a ≤ s → s ≤ b → a ≤ t → t ≤ b → OF.abs (s - t) < δ →
      CyclicRing.coeffNorm (G s - G t - CyclicRing.smul (s - t) (g t)) ≤ ε * OF.abs (s - t)

theorem ftc_unif_curve {G g : F → CyclicRing F n} {a b : F}
    (hab : a ≤ b) (hG : IsUnifDerivOn G g a b) :
    HasRiemannIntegral g a b (G b - G a) := by
  refine ⟨hab, fun ε hε => ?_⟩
  let L := b - a + 1
  have hL : 0 < L := OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (OF.sub_nonneg.mpr hab) (1 : F); rw [OF.zero_add] at h; exact h)
  rcases hG (ε / L) (OF.div_pos hε hL) with ⟨δ, hδ, hder⟩
  refine ⟨δ, hδ, fun P hP => ?_⟩
  have htelesc : G b - G a = natSumA (fun k => G (P.pts (k + 1)) - G (P.pts k)) P.m := by
    rw [natSumA_telesc (fun k => G (P.pts k)) P.m, P.ptm, P.pt0]
  have hdiff : P.riemannSumA g - (G b - G a) =
      natSumA (fun k => CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k)) - (G (P.pts (k + 1)) - G (P.pts k))) P.m := by
    rw [htelesc, TaggedPartition.riemannSumA, ← natSumA_sub]
  rw [hdiff]
  have hterm : ∀ k, k < P.m →
      CyclicRing.coeffNorm (CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k)) - (G (P.pts (k + 1)) - G (P.pts k))) ≤
      (ε / L) * (P.pts (k + 1) - P.pts k) := by
    intro k hk
    have hpt_k_a : a ≤ P.pts k := P.pts_ge_a k (Nat.le_of_lt hk)
    have hpt_k1_b : P.pts (k + 1) ≤ b := P.pts_le_b (k + 1) hk
    have hpt_k_b : P.pts k ≤ b := OF.le_trans (P.mono k hk) hpt_k1_b
    have hpt_k1_a : a ≤ P.pts (k + 1) := OF.le_trans hpt_k_a (P.mono k hk)
    have htag_a : a ≤ P.tags k := OF.le_trans hpt_k_a (P.tag_lo k hk)
    have htag_b : P.tags k ≤ b := OF.le_trans (P.tag_hi k hk) hpt_k1_b
    have hlen_lt : P.pts (k + 1) - P.pts k < δ :=
      OF.lt_of_le_of_lt (le_natMaxF (f := fun j => P.pts (j + 1) - P.pts j) hk) hP
    have hhi_nn : 0 ≤ P.pts (k + 1) - P.tags k := OF.sub_nonneg.mpr (P.tag_hi k hk)
    have hlo_nn : 0 ≤ P.tags k - P.pts k := OF.sub_nonneg.mpr (P.tag_lo k hk)
    have hsum_len : (P.pts (k + 1) - P.tags k) + (P.tags k - P.pts k) = P.pts (k + 1) - P.pts k := by
      simp only [OF.sub_eq_add_neg]
      rw [OF.add_assoc, ← OF.add_assoc (-P.tags k), OF.neg_add_cancel, OF.zero_add]
    have hhi_lt : OF.abs (P.pts (k + 1) - P.tags k) < δ := by
      rw [OF.abs_of_nonneg hhi_nn]
      have hle : P.pts (k + 1) - P.tags k ≤ P.pts (k + 1) - P.pts k := by
        rw [← hsum_len]; have h := OF.add_le_add_left hlo_nn (P.pts (k + 1) - P.tags k); rw [OF.add_zero] at h; exact h
      exact OF.lt_of_le_of_lt hle hlen_lt
    have hlo_lt : OF.abs (P.pts k - P.tags k) < δ := by
      rw [OF.abs_sub_comm, OF.abs_of_nonneg hlo_nn]
      have hle : P.tags k - P.pts k ≤ P.pts (k + 1) - P.pts k := by
        rw [← hsum_len]; have h := OF.add_le_add_right hhi_nn (P.tags k - P.pts k); rw [OF.zero_add] at h; exact h
      exact OF.lt_of_le_of_lt hle hlen_lt
    have hb_hi := hder (P.pts (k + 1)) (P.tags k) hpt_k1_a hpt_k1_b htag_a htag_b hhi_lt
    have hb_lo := hder (P.pts k) (P.tags k) hpt_k_a hpt_k_b htag_a htag_b hlo_lt
    rw [OF.abs_of_nonneg hhi_nn] at hb_hi
    rw [OF.abs_sub_comm, OF.abs_of_nonneg hlo_nn] at hb_lo
    have hsplit : CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k)) - (G (P.pts (k + 1)) - G (P.pts k)) =
        -(G (P.pts (k + 1)) - G (P.tags k) - CyclicRing.smul (P.pts (k + 1) - P.tags k) (g (P.tags k))) +
        (G (P.pts k) - G (P.tags k) - CyclicRing.smul (P.pts k - P.tags k) (g (P.tags k))) := by
      have hsm : CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k)) =
          CyclicRing.smul (P.pts (k + 1) - P.tags k) (g (P.tags k)) -
          CyclicRing.smul (P.pts k - P.tags k) (g (P.tags k)) := by
        have heq : P.pts (k + 1) - P.pts k = (P.pts (k + 1) - P.tags k) + -(P.pts k - P.tags k) := by
          rw [OF.neg_sub, hsum_len]
        rw [heq, CyclicRing.add_smul]
        ext j
        · change _ + (-(P.pts k - P.tags k)) * (g (P.tags k)).a0 = _ + -((P.pts k - P.tags k) * (g (P.tags k)).a0)
          rw [OF.neg_mul]
        · change _ + (-(P.pts k - P.tags k)) * (g (P.tags k)).ac j = _ + -((P.pts k - P.tags k) * (g (P.tags k)).ac j)
          rw [OF.neg_mul]
      rw [hsm]
      have halg : ∀ A B C D E : F, (D - E) - (A - B) = -(A - C - D) + (B - C - E) := by
        intro A B C D E
        simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
        have h1 : (-A + C + D) + (B + -C + -E) = (-A + D) + (B + -E) := by
          rw [OF.add_assoc (-A) C D, OF.add_comm C D, ← OF.add_assoc (-A) D C,
              OF.add_assoc (-A + D) C, OF.add_assoc B (-C) (-E),
              ← OF.add_assoc C B (-C + -E), OF.add_comm C B,
              OF.add_assoc B C (-C + -E), ← OF.add_assoc C (-C) (-E), OF.add_neg_cancel,
              OF.zero_add]
        rw [h1]
        -- Goal: D + -E + (-A + B) = (-A + D) + (B + -E)
        rw [OF.add_comm (-A) D, OF.add_assoc D (-A), OF.add_comm (-A) (B + -E),
            ← OF.add_assoc D (B + -E) (-A), OF.add_comm B (-E), ← OF.add_assoc D (-E) B,
            OF.add_assoc (D + -E) B (-A), OF.add_comm B (-A)]
      ext j
      · exact halg _ _ _ _ _
      · exact halg _ _ _ _ _
    rw [hsplit]
    have htri := CyclicRing.coeffNorm_add_le
      (-(G (P.pts (k + 1)) - G (P.tags k) - CyclicRing.smul (P.pts (k + 1) - P.tags k) (g (P.tags k))))
      (G (P.pts k) - G (P.tags k) - CyclicRing.smul (P.pts k - P.tags k) (g (P.tags k)))
    rw [CyclicRing.coeffNorm_neg] at htri
    have hsum := OF.add_le_add hb_hi hb_lo
    rw [← OF.left_distrib, hsum_len] at hsum
    exact OF.le_trans htri hsum
  have hsum_le : CyclicRing.coeffNorm (natSumA (fun k => CyclicRing.smul (P.pts (k + 1) - P.pts k) (g (P.tags k)) - (G (P.pts (k + 1)) - G (P.pts k))) P.m) ≤
      (ε / L) * (b - a) := by
    refine OF.le_trans (coeffNorm_natSumA_le _ P.m) ?_
    have h1 := natSumF_le hterm
    rw [natSumF_mul_left, natSumF_telesc P.pts P.m, P.ptm, P.pt0] at h1
    exact h1
  have hlt : (ε / L) * (b - a) < ε := by
    have hba_lt : b - a < L := by
      have h := OF.add_lt_add_left OF.zero_lt_one (b - a); rw [OF.add_zero] at h; exact h
    have hmul := OF.mul_lt_mul_of_pos_left hba_lt (OF.div_pos hε hL)
    rw [OF.mul_comm (ε / L) L, OF.div_mul_cancel ε L (OF.ne_of_lt hL).symm] at hmul
    exact hmul
  exact OF.lt_of_le_of_lt hsum_le hlt

-- ============================================================
-- Theorem 5: Path / Contour Integrals & Path FTC for A-Differentiable Functions
-- ============================================================

def HasPathIntegral (f : CyclicRing F n → CyclicRing F n)
    (γ γ' : F → CyclicRing F n) (a b : F) (L : CyclicRing F n) : Prop :=
  HasRiemannIntegral (fun t => f (γ t) * γ' t) a b L

def IsUnifADeriv (F_anti f : CyclicRing F n → CyclicRing F n) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ x h : CyclicRing F n, CyclicRing.coeffNorm h < δ →
      CyclicRing.coeffNorm (F_anti (x + h) - F_anti x - f x * h) ≤ ε * CyclicRing.coeffNorm h

theorem ftc_path_integral (hω : PrimRoot F n ω)
    {F_anti f : CyclicRing F n → CyclicRing F n} {γ γ' : F → CyclicRing F n} {a b : F}
    (hab : a ≤ b)
    (hF : IsUnifADeriv F_anti f)
    (hγ : IsUnifDerivOn γ γ' a b)
    (hγ'_bd : ∃ M : F, 0 < M ∧ ∀ t, a ≤ t → t ≤ b → CyclicRing.coeffNorm (γ' t) ≤ M)
    (hf_bd : ∃ Kf : F, 0 < Kf ∧ ∀ t, a ≤ t → t ≤ b → CyclicRing.coeffNorm (f (γ t)) ≤ Kf) :
    HasPathIntegral f γ γ' a b (F_anti (γ b) - F_anti (γ a)) := by
  apply ftc_unif_curve hab
  rcases hγ'_bd with ⟨M, hM, hMbd⟩
  rcases hf_bd with ⟨Kf, hKf, hKfbd⟩
  intro ε hε
  let M1 := M + 1
  have hM1 : 0 < M1 := OF.lt_of_lt_of_le hM (by have h := OF.add_le_add_left OF.zero_le_one M; rw [OF.add_zero] at h; exact h)
  rcases hF ((ε / OF.ofNat 2) / M1) (OF.div_pos (OF.half_pos hε) hM1) with ⟨η, hη, hFm⟩
  rcases hγ (OF.fmin 1 ((ε / OF.ofNat 2) / Kf)) (OF.lt_fmin OF.zero_lt_one (OF.div_pos (OF.half_pos hε) hKf)) with ⟨δ₁, hδ₁, hγm⟩
  let δ := OF.fmin δ₁ (η / M1)
  have hδ : 0 < δ := OF.lt_fmin hδ₁ (OF.div_pos hη hM1)
  refine ⟨δ, hδ, fun s t hsa hsb hta htb hst => ?_⟩
  have hst1 : OF.abs (s - t) < δ₁ := OF.lt_of_lt_of_le hst (OF.fmin_le_left _ _)
  have hst2 : OF.abs (s - t) < η / M1 := OF.lt_of_lt_of_le hst (OF.fmin_le_right _ _)
  let h := γ s - γ t
  have hγs : γ s = γ t + h := by
    ext k
    · change (γ s).a0 = (γ t).a0 + ((γ s).a0 - (γ t).a0); rw [OF.add_comm, OF.sub_add_cancel]
    · change (γ s).ac k = (γ t).ac k + ((γ s).ac k - (γ t).ac k); rw [OF.add_comm, OF.sub_add_cancel]
  have hbγ := hγm s t hsa hsb hta htb hst1
  have hh_le : CyclicRing.coeffNorm h ≤ M1 * OF.abs (s - t) := by
    have hsplit : h = (h - CyclicRing.smul (s - t) (γ' t)) + CyclicRing.smul (s - t) (γ' t) := by
      ext k
      · exact (OF.sub_add_cancel h.a0 (CyclicRing.smul (s - t) (γ' t)).a0).symm
      · exact (OF.sub_add_cancel (h.ac k) ((CyclicRing.smul (s - t) (γ' t)).ac k)).symm
    rw [hsplit]
    have hb1 : CyclicRing.coeffNorm (h - CyclicRing.smul (s - t) (γ' t)) ≤ OF.abs (s - t) := by
      have h1 := OF.mul_le_mul_of_nonneg_right (OF.fmin_le_left 1 ((ε / OF.ofNat 2) / Kf)) (OF.abs_nonneg (s - t))
      rw [OF.one_mul] at h1; exact OF.le_trans hbγ h1
    have hb2 : CyclicRing.coeffNorm (CyclicRing.smul (s - t) (γ' t)) ≤ M * OF.abs (s - t) := by
      rw [CyclicRing.coeffNorm_smul, OF.mul_comm]
      exact OF.mul_le_mul_of_nonneg_right (hMbd t hta htb) (OF.abs_nonneg (s - t))
    have hle := OF.le_trans (CyclicRing.coeffNorm_add_le _ _) (OF.add_le_add hb1 hb2)
    have hfac : OF.abs (s - t) + M * OF.abs (s - t) = M1 * OF.abs (s - t) := by
      rw [OF.right_distrib, OF.one_mul, OF.add_comm]
    rw [hfac] at hle; exact hle
  have hh_lt : CyclicRing.coeffNorm h < η := by
    have hmul := OF.mul_lt_mul_of_pos_left hst2 hM1
    rw [OF.div_mul_cancel η M1 (OF.ne_of_lt hM1).symm] at hmul
    exact OF.lt_of_le_of_lt hh_le hmul
  have hbF := hFm (γ t) h hh_lt
  have hsm_eq : CyclicRing.smul (s - t) (f (γ t) * γ' t) = f (γ t) * CyclicRing.smul (s - t) (γ' t) := by
    apply wedderburn_inj hω
    rw [wedderburn_smul, wedderburn_mul hω, wedderburn_mul hω, wedderburn_smul]
    apply Wedderburn.ext
    · change (s - t) * ((wedderburn ω (f (γ t))).r0 * (wedderburn ω (γ' t)).r0) =
             (wedderburn ω (f (γ t))).r0 * ((s - t) * (wedderburn ω (γ' t)).r0)
      rw [← OF.mul_assoc, OF.mul_comm (s - t), OF.mul_assoc]
    · change (s - t) * ((wedderburn ω (f (γ t))).r1 * (wedderburn ω (γ' t)).r1) =
             (wedderburn ω (f (γ t))).r1 * ((s - t) * (wedderburn ω (γ' t)).r1)
      rw [← OF.mul_assoc, OF.mul_comm (s - t), OF.mul_assoc]
    · intro hh
      change (s - t) * ((wedderburn ω (f (γ t))).rhalf hh * (wedderburn ω (γ' t)).rhalf hh) =
             (wedderburn ω (f (γ t))).rhalf hh * ((s - t) * (wedderburn ω (γ' t)).rhalf hh)
      rw [← OF.mul_assoc, OF.mul_comm (s - t), OF.mul_assoc]
    · intro j
      change Cpx.ofReal (s - t) * ((wedderburn ω (f (γ t))).cpx j * (wedderburn ω (γ' t)).cpx j) =
             (wedderburn ω (f (γ t))).cpx j * (Cpx.ofReal (s - t) * (wedderburn ω (γ' t)).cpx j)
      rw [← Cpx.mul_assoc, Cpx.mul_comm (Cpx.ofReal (s - t)), Cpx.mul_assoc]
  have hid : F_anti (γ s) - F_anti (γ t) - CyclicRing.smul (s - t) (f (γ t) * γ' t) =
      (F_anti (γ t + h) - F_anti (γ t) - f (γ t) * h) +
      f (γ t) * (h - CyclicRing.smul (s - t) (γ' t)) := by
    rw [hγs, hsm_eq, CyclicRing.mul_sub hω (f (γ t)) h (CyclicRing.smul (s - t) (γ' t))]
    have hsub3 : ∀ u v w : F, u - w = (u - v) + (v - w) := by
      intro u v w; simp only [OF.sub_eq_add_neg]; rw [OF.add_assoc, ← OF.add_assoc (-v), OF.neg_add_cancel, OF.zero_add]
    ext k
    · exact hsub3 ((F_anti (γ t + h)).a0 - (F_anti (γ t)).a0) (f (γ t) * h).a0 (f (γ t) * CyclicRing.smul (s - t) (γ' t)).a0
    · exact hsub3 ((F_anti (γ t + h)).ac k - (F_anti (γ t)).ac k) ((f (γ t) * h).ac k) ((f (γ t) * CyclicRing.smul (s - t) (γ' t)).ac k)
  rw [hid]
  have ht1 : CyclicRing.coeffNorm (F_anti (γ t + h) - F_anti (γ t) - f (γ t) * h) ≤ (ε / OF.ofNat 2) * OF.abs (s - t) := by
    have h1 := OF.le_trans hbF (OF.mul_le_mul_of_nonneg_left hh_le (OF.le_of_lt (OF.div_pos (OF.half_pos hε) hM1)))
    rw [← OF.mul_assoc, OF.mul_div_cancel (ε / OF.ofNat 2) M1 (OF.ne_of_lt hM1).symm] at h1
    exact h1
  have ht2 : CyclicRing.coeffNorm (f (γ t) * (h - CyclicRing.smul (s - t) (γ' t))) ≤ (ε / OF.ofNat 2) * OF.abs (s - t) := by
    refine OF.le_trans (CyclicRing.coeffNorm_mul_le _ _) ?_
    have hbγ' : CyclicRing.coeffNorm (h - CyclicRing.smul (s - t) (γ' t)) ≤ ((ε / OF.ofNat 2) / Kf) * OF.abs (s - t) :=
      OF.le_trans hbγ (OF.mul_le_mul_of_nonneg_right (OF.fmin_le_right _ _) (OF.abs_nonneg (s - t)))
    have h1 := OF.le_trans
      (OF.mul_le_mul_of_nonneg_left hbγ' (CyclicRing.coeffNorm_nonneg _))
      (OF.mul_le_mul_of_nonneg_right (hKfbd t hta htb) (OF.mul_nonneg (OF.le_of_lt (OF.div_pos (OF.half_pos hε) hKf)) (OF.abs_nonneg (s - t))))
    rw [← OF.mul_assoc, OF.div_mul_cancel (ε / OF.ofNat 2) Kf (OF.ne_of_lt hKf).symm] at h1
    exact h1
  have hsum := OF.add_le_add ht1 ht2
  rw [← OF.right_distrib, OF.half_add_half] at hsum
  exact OF.le_trans (CyclicRing.coeffNorm_add_le _ _) hsum

theorem ftc_closed_loop_zero (hω : PrimRoot F n ω)
    {F_anti f : CyclicRing F n → CyclicRing F n} {γ γ' : F → CyclicRing F n} {a b : F}
    (hab : a ≤ b) (hclosed : γ a = γ b)
    (hF : IsUnifADeriv F_anti f)
    (hγ : IsUnifDerivOn γ γ' a b)
    (hγ'_bd : ∃ M : F, 0 < M ∧ ∀ t, a ≤ t → t ≤ b → CyclicRing.coeffNorm (γ' t) ≤ M)
    (hf_bd : ∃ Kf : F, 0 < Kf ∧ ∀ t, a ≤ t → t ≤ b → CyclicRing.coeffNorm (f (γ t)) ≤ Kf) :
    HasPathIntegral f γ γ' a b 0 := by
  have h := ftc_path_integral hω hab hF hγ hγ'_bd hf_bd
  rw [hclosed, CyclicRing.sub_self] at h
  exact h

-- ============================================================
-- Theorem 6: Sharp n >= 3 Contour-Integral Non-Exactness Obstruction
-- Around the unit square in the first complex Wedderburn factor e_1 A ≅ C:
--   ∮_□ x^* dx = 2 v_1 ≠ 0, so x ↦ x^* has NO uniformly A-differentiable antiderivative!
-- ============================================================

-- Helper: linear function t ↦ c0 + t • c1 on [0, 1] has integral c0 + (1/2) • c1
theorem hasRiemannIntegral_affine_01 (c0 c1 : CyclicRing F n) :
    HasRiemannIntegral (fun t => c0 + CyclicRing.smul t c1) 0 1
      (c0 + CyclicRing.smul (1 / OF.ofNat 2) c1) := by
  let G : F → CyclicRing F n := fun t => CyclicRing.smul t c0 + CyclicRing.smul ((t * t) / OF.ofNat 2) c1
  have hG_end : G 1 - G 0 = c0 + CyclicRing.smul (1 / OF.ofNat 2) c1 := by
    have h0 : G 0 = 0 := by
      change CyclicRing.smul 0 c0 + CyclicRing.smul ((0 * 0) / OF.ofNat 2) c1 = 0
      rw [OF.zero_mul, show (0 : F) / OF.ofNat 2 = 0 from OF.zero_mul _,
          CyclicRing.zero_smul, CyclicRing.zero_smul, CyclicRing.add_zero]
    have h1 : G 1 = c0 + CyclicRing.smul (1 / OF.ofNat 2) c1 := by
      change CyclicRing.smul 1 c0 + CyclicRing.smul ((1 * 1) / OF.ofNat 2) c1 = _
      rw [CyclicRing.one_smul, OF.mul_one]
    rw [h1, h0]
    ext k
    · change (c0.a0 + (1 / OF.ofNat 2) * c1.a0) + -0 = _; rw [OF.neg_zero, OF.add_zero]; rfl
    · change (c0.ac k + (1 / OF.ofNat 2) * c1.ac k) + -0 = _; rw [OF.neg_zero, OF.add_zero]; rfl
  rw [← hG_end]
  apply ftc_unif_curve OF.zero_le_one
  intro ε hε
  let M1 := CyclicRing.coeffNorm c1 + 1
  have hM1 : 0 < M1 := OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (CyclicRing.coeffNorm_nonneg c1) (1 : F); rw [OF.zero_add] at h; exact h)
  refine ⟨ε / M1, OF.div_pos hε hM1, fun s t _ _ _ _ hst => ?_⟩
  have hdiff : G s - G t - CyclicRing.smul (s - t) (c0 + CyclicRing.smul t c1) =
      CyclicRing.smul (((s - t) * (s - t)) / OF.ofNat 2) c1 := by
    have hsq : (s * s) / OF.ofNat 2 - (t * t) / OF.ofNat 2 - (s - t) * t =
        ((s - t) * (s - t)) / OF.ofNat 2 := by
      have h2ne : (OF.ofNat 2 : F) ≠ 0 := (OF.ne_of_lt OF.two_pos).symm
      have hmul2 : ((s * s) / OF.ofNat 2 - (t * t) / OF.ofNat 2 - (s - t) * t) * OF.ofNat 2 =
          (s - t) * (s - t) := by
        rw [OF.sub_mul, OF.sub_mul, OF.mul_div_cancel _ _ h2ne, OF.mul_div_cancel _ _ h2ne]
        have h2eq : (OF.ofNat 2 : F) = 1 + 1 := by change (0 + 1) + 1 = 1 + 1; rw [OF.zero_add]
        rw [h2eq, OF.left_distrib, OF.mul_one, OF.sub_mul, OF.mul_sub, OF.sub_mul, OF.sub_mul]
        simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
        -- Goal: s*s + -(t*t) + ((-(s*t) + t*t) + (-(s*t) + t*t)) = (s*s + -(t*s)) + (-(s*t) + t*t)
        rw [OF.mul_comm t s]
        -- Cancel -(t*t) with one t*t
        have hc : s * s + -(t * t) + ((-(s * t) + t * t) + (-(s * t) + t * t)) =
                  (s * s + -(s * t)) + (-(s * t) + t * t) := by
          rw [← OF.add_assoc (s * s + -(t * t)), OF.add_assoc (s * s),
              OF.add_comm (-(t * t)) (-(s * t) + t * t), OF.add_assoc (-(s * t)) (t * t) (-(t * t)),
              OF.add_neg_cancel, OF.add_zero, ← OF.add_assoc]
        exact hc
      have hfin := congrArg (· / OF.ofNat 2) hmul2
      change (((s * s) / OF.ofNat 2 - (t * t) / OF.ofNat 2 - (s - t) * t) * OF.ofNat 2) * OrderedField.inv (OF.ofNat 2) = _ at hfin
      rw [OF.mul_assoc, OF.mul_inv_cancel _ h2ne, OF.mul_one] at hfin
      exact hfin
    have hlinF : ∀ a b : F, (s * a + (s * s / OF.ofNat 2) * b) - (t * a + (t * t / OF.ofNat 2) * b) -
        (s - t) * (a + t * b) = ((s - t) * (s - t) / OF.ofNat 2) * b := by
      intro a b
      rw [← hsq]
      have hL : (s - t) * (a + t * b) = (s * a - t * a) + ((s - t) * t) * b := by
        rw [OF.left_distrib, OF.sub_mul, OF.mul_assoc]
      have hR : ((s * s / OF.ofNat 2 - t * t / OF.ofNat 2) - (s - t) * t) * b =
          ((s * s / OF.ofNat 2) * b - (t * t / OF.ofNat 2) * b) - ((s - t) * t) * b := by
        rw [OF.sub_mul, OF.sub_mul]
      rw [hL, hR]
      simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      have h1 : (s * a + s * s / OF.ofNat 2 * b) + (-(t * a) + -(t * t / OF.ofNat 2 * b)) =
          (s * a + -(t * a)) + (s * s / OF.ofNat 2 * b + -(t * t / OF.ofNat 2 * b)) := by
        rw [OF.add_assoc (s * a), ← OF.add_assoc (s * s / OF.ofNat 2 * b),
            OF.add_comm (s * s / OF.ofNat 2 * b) (-(t * a)),
            OF.add_assoc (-(t * a)), ← OF.add_assoc]
      rw [h1, OF.add_assoc (s * a + -(t * a)),
          OF.add_comm (s * s / OF.ofNat 2 * b + -(t * t / OF.ofNat 2 * b)),
          ← OF.add_assoc (s * a + -(t * a)),
          ← OF.add_assoc (s * a + -(t * a)) (-(s * a) + t * a)]
      have hc0 : (s * a + -(t * a)) + (-(s * a) + t * a) = 0 := by
        rw [OF.add_assoc (s * a), ← OF.add_assoc (-(t * a)) (-(s * a)),
            OF.add_comm (-(t * a)) (-(s * a)), OF.add_assoc (-(s * a)),
            OF.neg_add_cancel, OF.add_zero, OF.add_neg_cancel]
      rw [hc0, OF.zero_add, OF.add_comm]
    ext k
    · exact hlinF c0.a0 c1.a0
    · exact hlinF (c0.ac k) (c1.ac k)
  rw [hdiff, CyclicRing.coeffNorm_smul]
  have hsq_nn : 0 ≤ ((s - t) * (s - t)) / OF.ofNat 2 := OF.div_nonneg (OF.sq_nonneg (s - t)) OF.two_pos
  rw [OF.abs_of_nonneg hsq_nn]
  have hhalf_le : ((s - t) * (s - t)) / OF.ofNat 2 ≤ OF.abs (s - t) * OF.abs (s - t) := by
    rw [← OF.abs_mul, OF.abs_of_nonneg (OF.sq_nonneg (s - t)), OF.div_le_iff OF.two_pos]
    have h12 : (1 : F) ≤ OF.ofNat 2 := by
      change 1 ≤ (0 + 1) + 1; rw [OF.zero_add]
      have h := OF.add_le_add_left OF.zero_le_one (1 : F); rw [OF.add_zero] at h; exact h
    have hm := OF.mul_le_mul_of_nonneg_left h12 (OF.sq_nonneg (s - t))
    rw [OF.mul_one] at hm; exact hm
  have hc1_le : CyclicRing.coeffNorm c1 ≤ M1 := by
    have h := OF.add_le_add_left OF.zero_le_one (CyclicRing.coeffNorm c1); rw [OF.add_zero] at h; exact h
  have hstep1 := OF.mul_le_mul_of_nonneg_right hhalf_le (CyclicRing.coeffNorm_nonneg c1)
  have hstep2 := OF.mul_le_mul_of_nonneg_left hc1_le (OF.mul_nonneg (OF.abs_nonneg (s - t)) (OF.abs_nonneg (s - t)))
  have hstep3 : OF.abs (s - t) * OF.abs (s - t) * M1 ≤ (ε / M1) * OF.abs (s - t) * M1 :=
    OF.mul_le_mul_of_nonneg_right
      (OF.mul_le_mul_of_nonneg_right (OF.le_of_lt hst) (OF.abs_nonneg (s - t)))
      (OF.le_of_lt hM1)
  have hsimp3 : (ε / M1) * OF.abs (s - t) * M1 = ε * OF.abs (s - t) := by
    rw [OF.mul_comm (ε / M1) (OF.abs (s - t)), OF.mul_assoc,
        OF.mul_div_cancel ε M1 (OF.ne_of_lt hM1).symm, OF.mul_comm]
  rw [hsimp3] at hstep3
  exact OF.le_trans hstep1 (OF.le_trans hstep2 hstep3)

-- Affine path γ(t) = p + t • d is uniformly differentiable with derivative d
theorem isUnifDerivOn_affine (p d : CyclicRing F n) (a b : F) :
    IsUnifDerivOn (fun t => p + CyclicRing.smul t d) (fun _ => d) a b := by
  intro ε hε
  refine ⟨1, OF.zero_lt_one, fun s t _ _ _ _ _ => ?_⟩
  have h0 : (p + CyclicRing.smul s d) - (p + CyclicRing.smul t d) - CyclicRing.smul (s - t) d = 0 := by
    have hlin0 : ∀ a b : F, (a + s * b) - (a + t * b) - (s - t) * b = 0 := by
      intro a b
      rw [OF.sub_mul]; simp only [OF.sub_eq_add_neg, OF.neg_add, OF.neg_neg]
      have h1 : (a + s * b) + (-a + -(t * b)) = s * b + -(t * b) := by
        rw [OF.add_assoc a (s * b), ← OF.add_assoc (s * b) (-a), OF.add_comm (s * b) (-a),
            OF.add_assoc (-a) (s * b), ← OF.add_assoc a (-a), OF.add_neg_cancel, OF.zero_add]
      rw [h1, OF.add_assoc (s * b), ← OF.add_assoc (-(t * b)) (-(s * b)),
          OF.add_comm (-(t * b)) (-(s * b)), OF.add_assoc (-(s * b)),
          OF.neg_add_cancel, OF.add_zero, OF.add_neg_cancel]
    ext k
    · exact hlin0 p.a0 d.a0
    · exact hlin0 (p.ac k) (d.ac k)
  rw [h0, CyclicRing.coeffNorm_zero]
  exact OF.mul_nonneg (OF.le_of_lt hε) (OF.abs_nonneg (s - t))

-- Main Contour-Integral Obstruction Theorem for all n >= 3:
-- Along the 4 edges of the unit square in the first complex Wedderburn factor e_1 A ≅ C,
-- ∮_□ x^* dx = 2 v_1 ≠ 0!
theorem star_square_integral_ne_zero (hω : PrimRoot F n ω) (hn3 : 3 ≤ n) :
    let hc : 0 < (n - 1) / 2 := by omega
    let j0 : Fin ((n - 1) / 2) := ⟨0, hc⟩
    let u1 := invWedderburn ω (cpxBasisRe j0)
    let v1 := invWedderburn ω (cpxBasisIm j0)
    ∃ L1 L2 L3 L4 : CyclicRing F n,
      HasPathIntegral (CyclicRing.star (F := F) (n := n)) (fun t => CyclicRing.smul t u1) (fun _ => u1) 0 1 L1 ∧
      HasPathIntegral (CyclicRing.star (F := F) (n := n)) (fun t => u1 + CyclicRing.smul t v1) (fun _ => v1) 0 1 L2 ∧
      HasPathIntegral (CyclicRing.star (F := F) (n := n)) (fun t => (u1 + v1) + CyclicRing.smul t (-u1)) (fun _ => -u1) 0 1 L3 ∧
      HasPathIntegral (CyclicRing.star (F := F) (n := n)) (fun t => v1 + CyclicRing.smul t (-v1)) (fun _ => -v1) 0 1 L4 ∧
      L1 + L2 + L3 + L4 = CyclicRing.smul (OF.ofNat 2) v1 ∧
      L1 + L2 + L3 + L4 ≠ 0 := by
  have hc : 0 < (n - 1) / 2 := by omega
  let j0 : Fin ((n - 1) / 2) := ⟨0, hc⟩
  let u1 := invWedderburn ω (cpxBasisRe j0)
  let v1 := invWedderburn ω (cpxBasisIm j0)
  -- Basic algebraic identities for u1, v1 via wedderburn_inj
  have hu1_star : CyclicRing.star u1 = u1 := by
    apply wedderburn_inj hω
    rw [wedderburn_star hω, wedderburn_invWedderburn hω]
    apply Wedderburn.ext
    · rfl
    · rfl
    · intro _; rfl
    · intro k; change Cpx.conj (if k = j0 then 1 else 0) = if k = j0 then 1 else 0
      by_cases hk : k = j0
      · simp only [hk, ite_true]; exact Cpx.conj_ofReal 1
      · simp only [hk, ite_false]; exact Cpx.conj_ofReal 0
  have hv1_star : CyclicRing.star v1 = -v1 := by
    apply wedderburn_inj hω
    rw [wedderburn_star hω, wedderburn_neg, wedderburn_invWedderburn hω]
    apply Wedderburn.ext
    · change (0 : F) = -0; exact OF.neg_zero.symm
    · change (0 : F) = -0; exact OF.neg_zero.symm
    · intro _; change (0 : F) = -0; exact OF.neg_zero.symm
    · intro k; change Cpx.conj (if k = j0 then Cpx.I else 0) = -(if k = j0 then Cpx.I else 0)
      by_cases hk : k = j0
      · simp only [hk, ite_true]; apply Cpx.ext
        · change (0 : F) = -0; exact OF.neg_zero.symm
        · rfl
      · simp only [hk, ite_false]; apply Cpx.ext
        · change (0 : F) = -0; exact OF.neg_zero.symm
        · change -(0 : F) = -0; rfl
  have hu1_sq : u1 * u1 = u1 := by
    apply wedderburn_inj hω
    rw [wedderburn_mul hω, wedderburn_invWedderburn hω]
    apply Wedderburn.ext
    · exact OF.mul_zero 0
    · exact OF.mul_zero 0
    · intro _; exact OF.mul_zero 0
    · intro k; change (if k = j0 then (1 : Cpx F) else 0) * (if k = j0 then 1 else 0) = if k = j0 then 1 else 0
      by_cases hk : k = j0
      · simp only [hk, ite_true, Cpx.mul_one]
      · simp only [hk, ite_false, Cpx.mul_zero]
  have hu1_v1 : u1 * v1 = v1 := by
    apply wedderburn_inj hω
    rw [wedderburn_mul hω, wedderburn_invWedderburn hω, wedderburn_invWedderburn hω]
    apply Wedderburn.ext
    · exact OF.mul_zero 0
    · exact OF.mul_zero 0
    · intro _; exact OF.mul_zero 0
    · intro k; change (if k = j0 then (1 : Cpx F) else 0) * (if k = j0 then Cpx.I else 0) = if k = j0 then Cpx.I else 0
      by_cases hk : k = j0
      · simp only [hk, ite_true, Cpx.one_mul]
      · simp only [hk, ite_false, Cpx.mul_zero]
  have hv1_sq : v1 * v1 = -u1 := by
    apply wedderburn_inj hω
    rw [wedderburn_mul hω, wedderburn_neg, wedderburn_invWedderburn hω, wedderburn_invWedderburn hω]
    apply Wedderburn.ext
    · change 0 * 0 = -0; rw [OF.mul_zero, OF.neg_zero]
    · change 0 * 0 = -0; rw [OF.mul_zero, OF.neg_zero]
    · intro _; change 0 * 0 = -0; rw [OF.mul_zero, OF.neg_zero]
    · intro k; change (if k = j0 then Cpx.I else 0) * (if k = j0 then Cpx.I else 0) = -(if k = j0 then (1 : Cpx F) else 0)
      by_cases hk : k = j0
      · simp only [hk, ite_true]; apply Cpx.ext
        · change 0 * 0 - 1 * 1 = -1; rw [OF.mul_zero, OF.mul_one, OF.sub_eq_add_neg, OF.zero_add]
        · change 0 * 1 + 1 * 0 = -0; rw [OF.zero_mul, OF.mul_zero, OF.add_zero, OF.neg_zero]
      · simp only [hk, ite_false, Cpx.mul_zero]; apply Cpx.ext <;> exact OF.neg_zero.symm
  have hstar_add : ∀ x y : CyclicRing F n, CyclicRing.star (x + y) = CyclicRing.star x + CyclicRing.star y := fun _ _ => rfl
  have hstar_smul : ∀ (r : F) (x : CyclicRing F n), CyclicRing.star (CyclicRing.smul r x) = CyclicRing.smul r (CyclicRing.star x) := fun _ _ => rfl
  have hstar_neg : ∀ x : CyclicRing F n, CyclicRing.star (-x) = -CyclicRing.star x := fun _ => rfl
  have hsmul_mul : ∀ (r : F) (x y : CyclicRing F n), CyclicRing.smul r x * y = CyclicRing.smul r (x * y) := by
    intro r x y; apply wedderburn_inj hω
    rw [wedderburn_mul hω, wedderburn_smul, wedderburn_smul, wedderburn_mul hω]
    apply Wedderburn.ext
    · exact OF.mul_assoc _ _ _
    · exact OF.mul_assoc _ _ _
    · intro _; exact OF.mul_assoc _ _ _
    · intro _; exact Cpx.mul_assoc _ _ _
  -- Compute the 4 edge integrals explicitly:
  let h2 : F := 1 / OF.ofNat 2
  let L1 := (0 : CyclicRing F n) + CyclicRing.smul h2 u1
  let L2 := v1 + CyclicRing.smul h2 u1
  let L3 := (-u1 + v1) + CyclicRing.smul h2 u1
  let L4 := (-u1) + CyclicRing.smul h2 u1
  -- Wait: check L3 and L4 carefully!
  -- Edge 3: γ3(t) = (u1 + v1) + t • (-u1), γ3'(t) = -u1
  --   γ3(t)^* = (u1 - v1) + t • (-u1)
  --   γ3(t)^* * (-u1) = (-u1 + v1) + t • u1  -> integral = (-u1 + v1) + (1/2) u1 = -(1/2) u1 + v1!
  -- Edge 4: γ4(t) = v1 + t • (-v1), γ4'(t) = -v1
  --   γ4(t)^* = -v1 + t • v1
  --   γ4(t)^* * (-v1) = v1^2 + t • (-v1^2) = -u1 + t • u1 -> integral = -u1 + (1/2) u1 = -(1/2) u1!
  -- Sum L1 + L2 + L3 + L4 = (0 + (1/2)u1) + (v1 + (1/2)u1) + (-u1 + v1 + (1/2)u1) + (-u1 + (1/2)u1)
  --   = (4 * (1/2) - 2) u1 + 2 v1 = 0 + 2 v1 = 2 v1 !!
  refine ⟨L1, L2, L3, L4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Edge 1
    have hf1 : (fun t => CyclicRing.star (CyclicRing.smul t u1) * u1) = (fun t => (0 : CyclicRing F n) + CyclicRing.smul t u1) := by
      funext t; rw [hstar_smul, hu1_star, hsmul_mul, hu1_sq, CyclicRing.zero_add]
    unfold HasPathIntegral; rw [hf1]; exact hasRiemannIntegral_affine_01 0 u1
  · -- Edge 2
    have hf2 : (fun t => CyclicRing.star (u1 + CyclicRing.smul t v1) * v1) = (fun t => v1 + CyclicRing.smul t u1) := by
      funext t
      rw [hstar_add, hu1_star, hstar_smul, hv1_star, CyclicRing.right_distrib hω, hu1_v1,
          hsmul_mul, CyclicRing.neg_mul hω, hv1_sq]
      congr 1; apply wedderburn_inj hω
      rw [wedderburn_smul, wedderburn_smul, wedderburn_neg, wedderburn_neg]
      apply Wedderburn.ext
      · change t * -(-(wedderburn ω u1).r0) = t * (wedderburn ω u1).r0; rw [OF.neg_neg]
      · change t * -(-(wedderburn ω u1).r1) = t * (wedderburn ω u1).r1; rw [OF.neg_neg]
      · intro hh; change t * -(-(wedderburn ω u1).rhalf hh) = t * (wedderburn ω u1).rhalf hh; rw [OF.neg_neg]
      · intro j; change Cpx.ofReal t * -(-(wedderburn ω u1).cpx j) = Cpx.ofReal t * (wedderburn ω u1).cpx j
        congr 1; apply Cpx.ext <;> exact OF.neg_neg _
    unfold HasPathIntegral; rw [hf2]; exact hasRiemannIntegral_affine_01 v1 u1
  · -- Edge 3
    have hf3 : (fun t => CyclicRing.star ((u1 + v1) + CyclicRing.smul t (-u1)) * (-u1)) =
        (fun t => (-u1 + v1) + CyclicRing.smul t u1) := by
      funext t
      rw [hstar_add, hstar_add, hu1_star, hv1_star, hstar_smul, hstar_neg, hu1_star,
          CyclicRing.right_distrib hω, CyclicRing.right_distrib hω,
          CyclicRing.mul_neg hω, hu1_sq, CyclicRing.neg_mul hω, CyclicRing.mul_neg hω,
          CyclicRing.mul_comm hω v1 u1, hu1_v1, hsmul_mul,
          CyclicRing.neg_mul hω, CyclicRing.mul_neg hω, hu1_sq]
      apply wedderburn_inj hω
      simp only [wedderburn_add, wedderburn_smul, wedderburn_neg]
      apply Wedderburn.ext
      · change (-(wedderburn ω u1).r0 + -(-(wedderburn ω v1).r0)) + t * -(-(wedderburn ω u1).r0) = _
        rw [OF.neg_neg, OF.neg_neg]; rfl
      · change (-(wedderburn ω u1).r1 + -(-(wedderburn ω v1).r1)) + t * -(-(wedderburn ω u1).r1) = _
        rw [OF.neg_neg, OF.neg_neg]; rfl
      · intro hh
        change (-(wedderburn ω u1).rhalf hh + -(-(wedderburn ω v1).rhalf hh)) + t * -(-(wedderburn ω u1).rhalf hh) = _
        rw [OF.neg_neg, OF.neg_neg]; rfl
      · intro j
        have hnn : ∀ z : Cpx F, -(-z) = z := fun z => by apply Cpx.ext <;> exact OF.neg_neg _
        change (-(wedderburn ω u1).cpx j + -(-(wedderburn ω v1).cpx j)) + Cpx.ofReal t * -(-(wedderburn ω u1).cpx j) = _
        rw [hnn, hnn]; rfl
    unfold HasPathIntegral; rw [hf3]; exact hasRiemannIntegral_affine_01 (-u1 + v1) u1
  · -- Edge 4
    have hf4 : (fun t => CyclicRing.star (v1 + CyclicRing.smul t (-v1)) * (-v1)) =
        (fun t => (-u1) + CyclicRing.smul t u1) := by
      funext t
      rw [hstar_add, hv1_star, hstar_smul, hstar_neg, hv1_star,
          CyclicRing.right_distrib hω, CyclicRing.neg_mul hω, CyclicRing.mul_neg hω, hv1_sq,
          hsmul_mul, CyclicRing.mul_neg hω]
      apply wedderburn_inj hω
      simp only [wedderburn_add, wedderburn_smul, wedderburn_neg, wedderburn_mul hω]
      have hvv : wedderburn ω v1 * wedderburn ω v1 = -wedderburn ω u1 := by
        rw [← wedderburn_mul hω, hv1_sq, wedderburn_neg]
      have hneg_neg_w : ∀ w : Wedderburn F n, -(-w) = w := fun w => by
        apply Wedderburn.ext
        · exact OF.neg_neg _
        · exact OF.neg_neg _
        · intro _; exact OF.neg_neg _
        · intro _; apply Cpx.ext <;> exact OF.neg_neg _
      rw [hneg_neg_w, hneg_neg_w, hvv, hneg_neg_w]
    unfold HasPathIntegral; rw [hf4]; exact hasRiemannIntegral_affine_01 (-u1) u1
  · -- Sum L1 + L2 + L3 + L4 = 2 • v1
    have hsum_val : L1 + L2 + L3 + L4 = CyclicRing.smul (OF.ofNat 2) v1 := by
      have h1 : h2 + h2 = (1 : F) := OF.half_add_half 1
      have hsm2 : CyclicRing.smul h2 u1 + CyclicRing.smul h2 u1 = u1 := by
        rw [← CyclicRing.add_smul, h1, CyclicRing.one_smul]
      have h2v : v1 + v1 = CyclicRing.smul (OF.ofNat 2) v1 := by
        change v1 + v1 = CyclicRing.smul ((0 + 1) + 1) v1
        rw [OF.zero_add, CyclicRing.add_smul, CyclicRing.one_smul]
      apply wedderburn_inj hω
      have hL1 : L1 = CyclicRing.smul h2 u1 := CyclicRing.zero_add _
      rw [hL1, ← h2v]
      simp only [L2, L3, L4, wedderburn_add, wedderburn_neg]
      have hhalf_w : wedderburn ω (CyclicRing.smul h2 u1) + wedderburn ω (CyclicRing.smul h2 u1) = wedderburn ω u1 := by
        rw [← wedderburn_add, hsm2]
      -- Simplify by grouping the four (h2 • u1) terms into two u1 terms which cancel the two (-u1) terms
      have halg : ∀ (a b c : Wedderburn F n), a + a = b →
          a + (c + a) + (-b + c + a) + (-b + a) = c + c := by
        intro a b c hab'
        have hneg : ∀ x : Wedderburn F n, x + (-x) = 0 := fun x => by
          apply Wedderburn.ext
          · exact OF.add_neg_cancel _
          · exact OF.add_neg_cancel _
          · intro _; exact OF.add_neg_cancel _
          · intro _; exact Cpx.add_neg_cancel _
        have h1' : a + (c + a) = c + b := by
          rw [Wedderburn.add_comm c a, ← Wedderburn.add_assoc, hab', Wedderburn.add_comm]
        have h2' : (-b + c + a) + (-b + a) = (-b + -b) + (c + b) := by
          rw [Wedderburn.add_assoc (-b) c a, Wedderburn.add_comm (-b) (c + a),
              Wedderburn.add_assoc (c + a) (-b) (-b + a),
              ← Wedderburn.add_assoc (-b) (-b) a,
              Wedderburn.add_comm (-b + -b) a,
              ← Wedderburn.add_assoc (c + a) a (-b + -b),
              Wedderburn.add_assoc c a a, hab', Wedderburn.add_comm]
        rw [h1', Wedderburn.add_assoc, h2']
        -- Goal: (c + b) + ((-b + -b) + (c + b)) = c + c
        have h3' : (c + b) + (-b + -b) = c + (-b) := by
          rw [Wedderburn.add_assoc c b, ← Wedderburn.add_assoc b (-b), hneg b, Wedderburn.zero_add]
        rw [← Wedderburn.add_assoc (c + b) (-b + -b) (c + b), h3',
            Wedderburn.add_assoc c (-b) (c + b), Wedderburn.add_comm c b,
            ← Wedderburn.add_assoc (-b) b c, Wedderburn.add_comm (-b) b, hneg b, Wedderburn.zero_add]
      exact halg _ _ _ hhalf_w
    exact hsum_val
  · -- 2 • v1 ≠ 0
    have hsum_val : L1 + L2 + L3 + L4 = CyclicRing.smul (OF.ofNat 2) v1 := by
      -- Reuse by proving directly that wedderburn at cpx j0 has im = 2 ≠ 0
      have h1 : h2 + h2 = (1 : F) := OF.half_add_half 1
      have hsm2 : CyclicRing.smul h2 u1 + CyclicRing.smul h2 u1 = u1 := by
        rw [← CyclicRing.add_smul, h1, CyclicRing.one_smul]
      have h2v : v1 + v1 = CyclicRing.smul (OF.ofNat 2) v1 := by
        change v1 + v1 = CyclicRing.smul ((0 + 1) + 1) v1
        rw [OF.zero_add, CyclicRing.add_smul, CyclicRing.one_smul]
      apply wedderburn_inj hω
      have hL1 : L1 = CyclicRing.smul h2 u1 := CyclicRing.zero_add _
      rw [hL1, ← h2v]
      simp only [L2, L3, L4, wedderburn_add, wedderburn_neg]
      have hhalf_w : wedderburn ω (CyclicRing.smul h2 u1) + wedderburn ω (CyclicRing.smul h2 u1) = wedderburn ω u1 := by
        rw [← wedderburn_add, hsm2]
      have hneg : ∀ x : Wedderburn F n, x + (-x) = 0 := fun x => by
        apply Wedderburn.ext
        · exact OF.add_neg_cancel _
        · exact OF.add_neg_cancel _
        · intro _; exact OF.add_neg_cancel _
        · intro _; exact Cpx.add_neg_cancel _
      have h1' : wedderburn ω (CyclicRing.smul h2 u1) + (wedderburn ω v1 + wedderburn ω (CyclicRing.smul h2 u1)) =
          wedderburn ω v1 + wedderburn ω u1 := by
        rw [Wedderburn.add_comm (wedderburn ω v1), ← Wedderburn.add_assoc, hhalf_w, Wedderburn.add_comm]
      have h2' : (-wedderburn ω u1 + wedderburn ω v1 + wedderburn ω (CyclicRing.smul h2 u1)) +
          (-wedderburn ω u1 + wedderburn ω (CyclicRing.smul h2 u1)) =
          (-wedderburn ω u1 + -wedderburn ω u1) + (wedderburn ω v1 + wedderburn ω u1) := by
        rw [Wedderburn.add_assoc (-wedderburn ω u1) (wedderburn ω v1),
            Wedderburn.add_comm (-wedderburn ω u1) (wedderburn ω v1 + wedderburn ω (CyclicRing.smul h2 u1)),
            Wedderburn.add_assoc (wedderburn ω v1 + wedderburn ω (CyclicRing.smul h2 u1)) (-wedderburn ω u1),
            ← Wedderburn.add_assoc (-wedderburn ω u1) (-wedderburn ω u1),
            Wedderburn.add_comm (-wedderburn ω u1 + -wedderburn ω u1),
            ← Wedderburn.add_assoc (wedderburn ω v1 + wedderburn ω (CyclicRing.smul h2 u1)),
            Wedderburn.add_assoc (wedderburn ω v1), hhalf_w, Wedderburn.add_comm]
      rw [h1', Wedderburn.add_assoc, h2']
      have h3' : (wedderburn ω v1 + wedderburn ω u1) + (-wedderburn ω u1 + -wedderburn ω u1) =
          wedderburn ω v1 + (-wedderburn ω u1) := by
        rw [Wedderburn.add_assoc (wedderburn ω v1), ← Wedderburn.add_assoc (wedderburn ω u1),
            hneg _, Wedderburn.zero_add]
      rw [← Wedderburn.add_assoc (wedderburn ω v1 + wedderburn ω u1), h3',
          Wedderburn.add_assoc (wedderburn ω v1), Wedderburn.add_comm (wedderburn ω v1) (wedderburn ω u1),
          ← Wedderburn.add_assoc (-wedderburn ω u1), Wedderburn.add_comm (-wedderburn ω u1),
          hneg _, Wedderburn.zero_add]
    rw [hsum_val]
    intro h0
    have hw := congrArg (wedderburn ω) h0
    rw [wedderburn_smul, wedderburn_invWedderburn hω, wedderburn_zero] at hw
    have him := congrArg (fun w => (w.cpx j0).im) hw
    change Cpx.im (Cpx.ofReal (OF.ofNat 2) * (if j0 = j0 then (Cpx.I : Cpx F) else 0)) = 0 at him
    simp only [ite_true, Cpx.ofReal_mul_cpx] at him
    change OF.ofNat 2 * (1 : F) = 0 at him
    rw [OF.mul_one] at him
    exact (OF.ne_of_lt OF.two_pos).symm him

-- Corollary: For every n >= 3 over any Archimedean ordered field,
-- star(x) has NO uniformly A-differentiable antiderivative on R_n(I)!
theorem star_no_antideriv_ge3 {F : Type} [ArchimedeanOrderedField F]
    {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) (hn3 : 3 ≤ n) :
    ¬ ∃ F_anti : CyclicRing F n → CyclicRing F n,
        IsUnifADeriv F_anti (CyclicRing.star (F := F) (n := n)) := by
  rintro ⟨F_anti, hF⟩
  rcases star_square_integral_ne_zero hω hn3 with ⟨L1, L2, L3, L4, h1, h2, h3, h4, _, hne⟩
  have hc : 0 < (n - 1) / 2 := by omega
  let j0 : Fin ((n - 1) / 2) := ⟨0, hc⟩
  let u1 := invWedderburn ω (cpxBasisRe j0)
  let v1 := invWedderburn ω (cpxBasisIm j0)
  have hstar_bd : ∀ (p d : CyclicRing F n),
      ∃ Kf : F, 0 < Kf ∧ ∀ t : F, 0 ≤ t → t ≤ 1 →
        CyclicRing.coeffNorm (CyclicRing.star (p + CyclicRing.smul t d)) ≤ Kf := by
    intro p d
    let Kf := CyclicRing.coeffNorm (CyclicRing.star p) + CyclicRing.coeffNorm (CyclicRing.star d) + 1
    have hKf : 0 < Kf := OF.lt_of_lt_of_le OF.zero_lt_one (by
      have h := OF.add_le_add_right (OF.add_nonneg (CyclicRing.coeffNorm_nonneg (CyclicRing.star p)) (CyclicRing.coeffNorm_nonneg (CyclicRing.star d))) (1 : F)
      rw [OF.zero_add] at h; exact h)
    refine ⟨Kf, hKf, fun t ht0 ht1 => ?_⟩
    have h1' : CyclicRing.star (p + CyclicRing.smul t d) = CyclicRing.star p + CyclicRing.smul t (CyclicRing.star d) := rfl
    rw [h1']
    refine OF.le_trans (CyclicRing.coeffNorm_add_le _ _) ?_
    rw [CyclicRing.coeffNorm_smul, OF.abs_of_nonneg ht0]
    have hmul := OF.mul_le_mul_of_nonneg_right ht1 (CyclicRing.coeffNorm_nonneg (CyclicRing.star d))
    rw [OF.one_mul] at hmul
    have h2' := OF.add_le_add_left hmul (CyclicRing.coeffNorm (CyclicRing.star p))
    have h3' := OF.add_le_add_left OF.zero_le_one (CyclicRing.coeffNorm (CyclicRing.star p) + CyclicRing.coeffNorm (CyclicRing.star d))
    rw [OF.add_zero] at h3'
    exact OF.le_trans h2' h3'
  have hconst_bd : ∀ d : CyclicRing F n,
      ∃ M : F, 0 < M ∧ ∀ t : F, 0 ≤ t → t ≤ 1 → CyclicRing.coeffNorm d ≤ M := by
    intro d
    refine ⟨CyclicRing.coeffNorm d + 1,
      OF.lt_of_lt_of_le OF.zero_lt_one (by have h := OF.add_le_add_right (CyclicRing.coeffNorm_nonneg d) (1 : F); rw [OF.zero_add] at h; exact h),
      fun _ _ _ => by have h := OF.add_le_add_left OF.zero_le_one (CyclicRing.coeffNorm d); rw [OF.add_zero] at h; exact h⟩
  -- Apply ftc_path_integral to each of the 4 edges!
  have hftc1 := ftc_path_integral hω OF.zero_le_one hF
    (γ := fun t => CyclicRing.smul t u1) (γ' := fun _ => u1)
    (by
      have heq : (fun t : F => CyclicRing.smul t u1) = (fun t : F => (0 : CyclicRing F n) + CyclicRing.smul t u1) :=
        funext (fun t => (CyclicRing.zero_add _).symm)
      rw [heq]; exact isUnifDerivOn_affine 0 u1 0 1)
    (hconst_bd u1)
    (by
      rcases hstar_bd 0 u1 with ⟨Kf, hKf, hbd⟩
      refine ⟨Kf, hKf, fun t ht0 ht1 => ?_⟩
      have h := hbd t ht0 ht1
      rw [CyclicRing.zero_add] at h
      exact h)
  have hftc2 := ftc_path_integral hω OF.zero_le_one hF (isUnifDerivOn_affine u1 v1 0 1) (hconst_bd v1) (hstar_bd u1 v1)
  have hftc3 := ftc_path_integral hω OF.zero_le_one hF (isUnifDerivOn_affine (u1 + v1) (-u1) 0 1) (hconst_bd (-u1)) (hstar_bd (u1 + v1) (-u1))
  have hftc4 := ftc_path_integral hω OF.zero_le_one hF (isUnifDerivOn_affine v1 (-v1) 0 1) (hconst_bd (-v1)) (hstar_bd v1 (-v1))
  -- Uniqueness gives L1 = F(u1) - F(0), L2 = F(u1+v1) - F(u1), L3 = F(v1) - F(u1+v1), L4 = F(0) - F(v1)
  have e1 : L1 = F_anti u1 - F_anti 0 := by
    have h := hasRiemannIntegral_unique h1 hftc1
    rw [CyclicRing.one_smul, CyclicRing.zero_smul] at h; exact h
  have e2 : L2 = F_anti (u1 + v1) - F_anti u1 := by
    have h := hasRiemannIntegral_unique h2 hftc2
    rw [CyclicRing.one_smul, CyclicRing.zero_smul, CyclicRing.add_zero] at h; exact h
  have e3 : L3 = F_anti v1 - F_anti (u1 + v1) := by
    have h := hasRiemannIntegral_unique h3 hftc3
    rw [CyclicRing.one_smul, CyclicRing.zero_smul, CyclicRing.add_zero] at h
    have hsimp : (u1 + v1) + (-u1) = v1 := by
      rw [CyclicRing.add_comm u1 v1, CyclicRing.add_assoc, CyclicRing.add_neg_cancel, CyclicRing.add_zero]
    rw [hsimp] at h; exact h
  have e4 : L4 = F_anti 0 - F_anti v1 := by
    have h := hasRiemannIntegral_unique h4 hftc4
    rw [CyclicRing.one_smul, CyclicRing.zero_smul, CyclicRing.add_zero, CyclicRing.add_neg_cancel] at h; exact h
  have hsum0 : L1 + L2 + L3 + L4 = 0 := by
    rw [e1, e2, e3, e4]
    have ht : ∀ a b c d : F, (b - a) + (c - b) + (d - c) + (a - d) = 0 := by
      intro a b c d
      have h12 : (b - a) + (c - b) = c - a := by
        simp only [OF.sub_eq_add_neg]; rw [OF.add_comm (b + -a), OF.add_assoc c, ← OF.add_assoc (-b) b, OF.neg_add_cancel, OF.zero_add]
      have h13 : (c - a) + (d - c) = d - a := by
        simp only [OF.sub_eq_add_neg]; rw [OF.add_comm (c + -a), OF.add_assoc d, ← OF.add_assoc (-c) c, OF.neg_add_cancel, OF.zero_add]
      rw [h12, h13]
      simp only [OF.sub_eq_add_neg]; rw [OF.add_comm (d + -a), OF.add_assoc a, ← OF.add_assoc (-d) d, OF.neg_add_cancel, OF.zero_add, OF.add_neg_cancel]
    ext k
    · exact ht _ _ _ _
    · exact ht _ _ _ _
  exact hne hsum0

end Integration

end FinOps

end

end CyclicNeutrosophicCalculus

-- ============================================================
-- Axiom Verification of All Main Theorems
-- ============================================================
#print axioms CyclicNeutrosophicCalculus.invWedderburn_wedderburn
#print axioms CyclicNeutrosophicCalculus.wedderburn_invWedderburn
#print axioms CyclicNeutrosophicCalculus.no_real_ah_isometry_ge3
#print axioms CyclicNeutrosophicCalculus.continuousAt_iff_wedderburn
#print axioms CyclicNeutrosophicCalculus.continuousAtW_iff_comp
#print axioms CyclicNeutrosophicCalculus.continuousAt_mul
#print axioms CyclicNeutrosophicCalculus.continuousAt_star
#print axioms CyclicNeutrosophicCalculus.hasADerivAt_unique
#print axioms CyclicNeutrosophicCalculus.hasADerivAt_continuousAt
#print axioms CyclicNeutrosophicCalculus.hasADerivAt_mul
#print axioms CyclicNeutrosophicCalculus.hasADerivAt_pow
#print axioms CyclicNeutrosophicCalculus.hasADerivAt_comp
#print axioms CyclicNeutrosophicCalculus.hasADerivAt_iff_wedderburn
#print axioms CyclicNeutrosophicCalculus.hasADerivAt_cauchy_riemann
#print axioms CyclicNeutrosophicCalculus.star_hasADerivAt_le2
#print axioms CyclicNeutrosophicCalculus.star_not_hasADerivAt_ge3
#print axioms CyclicNeutrosophicCalculus.hasRiemannIntegral_unique
#print axioms CyclicNeutrosophicCalculus.hasRiemannIntegral_iff_wedderburn
#print axioms CyclicNeutrosophicCalculus.ftc_unif_curve
#print axioms CyclicNeutrosophicCalculus.ftc_path_integral
#print axioms CyclicNeutrosophicCalculus.ftc_closed_loop_zero
#print axioms CyclicNeutrosophicCalculus.star_square_integral_ne_zero
#print axioms CyclicNeutrosophicCalculus.star_no_antideriv_ge3
