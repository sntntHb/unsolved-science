/-
  Resolution of Open Problem 22 (Section 17) of
  R. N. Ganikhodzhaev and U. A. Rozikov,
  "Quadratic Stochastic Operators: Results and Open Problems", arXiv:0902.4207
  (also Problem 2.47 in R. N. Ganikhodzhaev, F. M. Mukhamedov, and U. A. Rozikov,
   Infinite Dimensional Analysis, Quantum Probability and Related Topics 14(2), 2011).

  Main result: For every dimension m >= 2 (simplex S^{m-1}) and every Archimedean
  ordered field R (in particular R = ℝ), there does NOT exist a finite (or even
  infinite) complete system of closed-interval polynomial (or continuous) indicators
  for topological conjugacy of quadratic stochastic operators on S^{m-1}.
  Consequently, no basis of indicators exists.

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace QSOProblem22

/-! ## Section 1: Archimedean Ordered Field -/

class ArchimedeanOrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  archimedean : ∀ x : R, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

section FieldBasics

variable {R : Type} [F : ArchimedeanOrderedField R]

instance : Zero R := ⟨F.zero⟩
instance : One R := ⟨F.one⟩
instance : Add R := ⟨F.add⟩
instance : Neg R := ⟨F.neg⟩
instance : Sub R := ⟨fun a b => F.add a (F.neg b)⟩
instance : Mul R := ⟨F.mul⟩
instance : Div R := ⟨fun a b => F.mul a (F.inv b)⟩
instance : LE R := ⟨F.le⟩
instance : LT R := ⟨F.lt⟩

def ofNatR : Nat → R
  | 0 => 0
  | n + 1 => ofNatR n + 1

def powR (a : R) : Nat → R
  | 0 => 1
  | n + 1 => powR a n * a

def half : R := (1 : R) / ((1 : R) + 1)

theorem f_add_assoc (a b c : R) : (a + b) + c = a + (b + c) := F.add_assoc a b c
theorem f_add_comm (a b : R) : a + b = b + a := F.add_comm a b
theorem f_zero_add (a : R) : 0 + a = a := F.zero_add a
theorem f_add_zero (a : R) : a + 0 = a := by rw [f_add_comm, f_zero_add]
theorem f_add_left_neg (a : R) : -a + a = 0 := F.add_left_neg a
theorem f_add_right_neg (a : R) : a + -a = 0 := by rw [f_add_comm, f_add_left_neg]
theorem f_sub_eq (a b : R) : a - b = a + -b := rfl
theorem f_sub_self (a : R) : a - a = 0 := f_add_right_neg a
theorem f_mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := F.mul_assoc a b c
theorem f_mul_comm (a b : R) : a * b = b * a := F.mul_comm a b
theorem f_one_mul (a : R) : 1 * a = a := F.one_mul a
theorem f_mul_one (a : R) : a * 1 = a := by rw [f_mul_comm, f_one_mul]
theorem f_left_distrib (a b c : R) : a * (b + c) = a * b + a * c := F.left_distrib a b c
theorem f_right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [f_mul_comm, f_left_distrib, f_mul_comm c a, f_mul_comm c b]

theorem f_add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (F.add (-a)) h
  rw [← f_add_assoc, ← f_add_assoc, f_add_left_neg, f_zero_add, f_zero_add] at h1
  exact h1

theorem f_add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [f_add_comm a c, f_add_comm b c] at h
  exact f_add_left_cancel h

theorem f_neg_zero : -(0 : R) = 0 := by
  have h : -(0 : R) + 0 = 0 + 0 := by rw [f_add_left_neg, f_zero_add]
  exact f_add_right_cancel h

theorem f_neg_neg (a : R) : -(-a) = a := by
  have h : -a + -(-a) = -a + a := by rw [f_add_right_neg, f_add_left_neg]
  exact f_add_left_cancel h

theorem f_neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + -(a + b) = (a + b) + (-a + -b) := by
    rw [f_add_right_neg]
    calc (0 : R) = (a + -a) + (b + -b) := by rw [f_add_right_neg, f_add_right_neg, f_zero_add]
      _ = a + (-a + (b + -b)) := f_add_assoc _ _ _
      _ = a + ((b + -b) + -a) := by rw [f_add_comm (-a) (b + -b)]
      _ = a + (b + (-b + -a)) := by rw [f_add_assoc]
      _ = (a + b) + (-b + -a) := (f_add_assoc _ _ _).symm
      _ = (a + b) + (-a + -b) := by rw [f_add_comm (-b) (-a)]
  exact f_add_left_cancel h

theorem f_mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← f_left_distrib, f_zero_add, f_add_zero]
  exact f_add_left_cancel h

theorem f_zero_mul (a : R) : 0 * a = 0 := by rw [f_mul_comm, f_mul_zero]

theorem f_mul_neg (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = a * b + -(a * b) := by
    rw [← f_left_distrib, f_add_right_neg, f_mul_zero, f_add_right_neg]
  exact f_add_left_cancel h

theorem f_neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [f_mul_comm, f_mul_neg, f_mul_comm]

theorem f_neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [f_neg_mul, f_mul_neg, f_neg_neg]

theorem f_sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [f_sub_eq, f_add_assoc, f_add_left_neg, f_add_zero]

theorem f_add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [f_sub_eq, f_add_assoc, f_add_right_neg, f_add_zero]

theorem f_sub_eq_zero {a b : R} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) + b = 0 + b := congrArg (fun x => x + b) h
    rw [f_sub_add_cancel, f_zero_add] at h1
    exact h1
  · intro h; rw [h, f_sub_self]

theorem f_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [f_sub_eq, f_left_distrib, f_mul_neg, ← f_sub_eq]

theorem f_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [f_sub_eq, f_right_distrib, f_neg_mul, ← f_sub_eq]

theorem f_div_eq (a b : R) : a / b = a * F.inv b := rfl

theorem f_mul_inv_cancel {a : R} (ha : a ≠ 0) : a * F.inv a = 1 := F.mul_inv_cancel a ha
theorem f_inv_mul_cancel {a : R} (ha : a ≠ 0) : F.inv a * a = 1 := by rw [f_mul_comm, f_mul_inv_cancel ha]

theorem f_div_mul_cancel (a : R) {b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [f_div_eq, f_mul_assoc, f_inv_mul_cancel hb, f_mul_one]

theorem f_mul_div_cancel (a : R) {b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [f_div_eq, f_mul_assoc, f_mul_inv_cancel hb, f_mul_one]

theorem f_div_self {a : R} (ha : a ≠ 0) : a / a = 1 := f_mul_inv_cancel ha

/-! Order lemmas -/

theorem f_le_refl (a : R) : a ≤ a := F.le_refl a
theorem f_le_trans {a b c : R} : a ≤ b → b ≤ c → a ≤ c := F.le_trans a b c
theorem f_le_antisymm {a b : R} : a ≤ b → b ≤ a → a = b := F.le_antisymm a b
theorem f_le_total (a b : R) : a ≤ b ∨ b ≤ a := F.le_total a b
theorem f_lt_iff {a b : R} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := F.lt_iff_le_not_le a b

theorem f_le_of_lt {a b : R} (h : a < b) : a ≤ b := (f_lt_iff.mp h).1
theorem f_not_le_of_lt {a b : R} (h : a < b) : ¬ b ≤ a := (f_lt_iff.mp h).2
theorem f_ne_of_lt {a b : R} (h : a < b) : a ≠ b := by
  intro heq; exact f_not_le_of_lt h (heq ▸ f_le_refl b)
theorem f_ne_of_gt {a b : R} (h : a < b) : b ≠ a := (f_ne_of_lt h).symm

theorem f_lt_of_le_of_ne {a b : R} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  f_lt_iff.mpr ⟨hle, fun hba => hne (f_le_antisymm hle hba)⟩

theorem f_lt_of_not_le {a b : R} (h : ¬ b ≤ a) : a < b := by
  cases f_le_total a b with
  | inl hab => exact f_lt_iff.mpr ⟨hab, h⟩
  | inr hba => exact absurd hba h

theorem f_not_lt_of_le {a b : R} (h : b ≤ a) : ¬ a < b := fun hlt => f_not_le_of_lt hlt h

theorem f_lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  f_lt_iff.mpr ⟨f_le_trans (f_le_of_lt h1) (f_le_of_lt h2),
    fun hca => f_not_le_of_lt h1 (f_le_trans (f_le_of_lt h2) hca)⟩

theorem f_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  f_lt_iff.mpr ⟨f_le_trans (f_le_of_lt h1) h2,
    fun hca => f_not_le_of_lt h1 (f_le_trans h2 hca)⟩

theorem f_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  f_lt_iff.mpr ⟨f_le_trans h1 (f_le_of_lt h2),
    fun hca => f_not_le_of_lt h2 (f_le_trans hca h1)⟩

theorem f_add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b :=
  F.add_le_add_left a b c h

theorem f_add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [f_add_comm a c, f_add_comm b c]; exact f_add_le_add_left h c

theorem f_add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  f_le_trans (f_add_le_add_right h1 c) (f_add_le_add_left h2 b)

theorem f_add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  refine f_lt_iff.mpr ⟨f_add_le_add_left (f_le_of_lt h) c, fun hle => ?_⟩
  have h1 := f_add_le_add_left hle (-c)
  rw [← f_add_assoc, ← f_add_assoc, f_add_left_neg, f_zero_add, f_zero_add] at h1
  exact f_not_le_of_lt h h1

theorem f_add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [f_add_comm a c, f_add_comm b c]; exact f_add_lt_add_left h c

theorem f_add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  f_lt_trans (f_add_lt_add_right h1 c) (f_add_lt_add_left h2 b)

theorem f_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := f_add_le_add_left h (-a + -b)
  have lhs : (-a + -b) + a = -b := by
    rw [f_add_comm (-a) (-b), f_add_assoc, f_add_left_neg, f_add_zero]
  have rhs : (-a + -b) + b = -a := by
    rw [f_add_assoc, f_add_left_neg, f_add_zero]
  rw [lhs, rhs] at h1
  exact h1

theorem f_neg_lt_neg {a b : R} (h : a < b) : -b < -a :=
  f_lt_iff.mpr ⟨f_neg_le_neg (f_le_of_lt h), fun hle =>
    f_not_le_of_lt h (by simpa [f_neg_neg] using f_neg_le_neg hle)⟩

theorem f_sub_nonneg {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := f_add_le_add_right h b
    rw [f_zero_add, f_sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := f_add_le_add_right h (-b)
    rw [f_add_right_neg] at h1
    exact h1

theorem f_sub_pos {a b : R} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := f_add_lt_add_right h b
    rw [f_zero_add, f_sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := f_add_lt_add_right h (-b)
    rw [f_add_right_neg] at h1
    exact h1

theorem f_mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  F.mul_nonneg a b ha hb

theorem f_sq_nonneg (a : R) : 0 ≤ a * a := by
  cases f_le_total 0 a with
  | inl h => exact f_mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by
      have := f_neg_le_neg h
      rwa [f_neg_zero] at this
    have := f_mul_nonneg hn hn
    rwa [f_neg_mul_neg] at this

theorem f_zero_lt_one : (0 : R) < 1 := by
  have hle : (0 : R) ≤ 1 := by
    have := f_sq_nonneg (1 : R)
    rwa [f_one_mul] at this
  exact f_lt_of_le_of_ne hle F.zero_ne_one

theorem f_zero_le_one : (0 : R) ≤ 1 := f_le_of_lt f_zero_lt_one

theorem f_two_pos : (0 : R) < (1 : R) + 1 :=
  f_lt_trans f_zero_lt_one (by simpa [f_add_zero] using f_add_lt_add_left f_zero_lt_one (1 : R))

theorem f_two_ne_zero : ((1 : R) + 1) ≠ 0 := f_ne_of_gt f_two_pos

theorem f_mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hle := f_mul_nonneg (f_le_of_lt ha) (f_le_of_lt hb)
  refine f_lt_of_le_of_ne hle ?_
  intro heq
  have ha0 : a ≠ 0 := f_ne_of_gt ha
  have h1 : F.inv a * (a * b) = F.inv a * 0 := congrArg (F.mul (F.inv a)) heq.symm
  rw [← f_mul_assoc, f_inv_mul_cancel ha0, f_one_mul, f_mul_zero] at h1
  exact f_ne_of_gt hb h1

theorem f_mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 := f_mul_nonneg hc (f_sub_nonneg.mpr h)
  rw [f_mul_sub] at h1
  exact f_sub_nonneg.mp h1

theorem f_mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [f_mul_comm a c, f_mul_comm b c]; exact f_mul_le_mul_of_nonneg_left h hc

theorem f_mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 := f_mul_pos hc (f_sub_pos.mpr h)
  rw [f_mul_sub] at h1
  exact f_sub_pos.mp h1

theorem f_mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [f_mul_comm a c, f_mul_comm b c]; exact f_mul_lt_mul_of_pos_left h hc

theorem f_inv_pos {a : R} (ha : 0 < a) : 0 < F.inv a := by
  cases f_le_total (F.inv a) 0 with
  | inr h =>
    refine f_lt_of_le_of_ne h ?_
    intro heq
    have h1 := f_mul_inv_cancel (f_ne_of_gt ha)
    rw [← heq, f_mul_zero] at h1
    exact F.zero_ne_one h1
  | inl h =>
    have h1 := f_mul_le_mul_of_nonneg_left h (f_le_of_lt ha)
    rw [f_mul_inv_cancel (f_ne_of_gt ha), f_mul_zero] at h1
    exact absurd h1 (f_not_le_of_lt f_zero_lt_one)

theorem f_div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  f_mul_pos ha (f_inv_pos hb)

theorem f_div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  f_mul_nonneg ha (f_le_of_lt (f_inv_pos hb))

theorem f_half_pos : (0 : R) < half := f_div_pos f_zero_lt_one f_two_pos

theorem f_half_add_half : (half : R) + half = 1 := by
  calc half + half = (1 : R) * F.inv ((1 : R) + 1) + 1 * F.inv ((1 : R) + 1) := rfl
    _ = ((1 : R) + 1) * F.inv ((1 : R) + 1) := (f_right_distrib 1 1 _).symm
    _ = 1 := f_mul_inv_cancel f_two_ne_zero

theorem f_half_lt_one : (half : R) < 1 := by
  have h := f_add_lt_add_left (f_half_pos (R := R)) (half (R := R))
  rw [f_add_zero, f_half_add_half] at h
  exact h

theorem f_one_sub_half : (1 : R) - half = half := by
  have h : (1 : R) - half + half = half + half := by
    rw [f_sub_add_cancel, f_half_add_half]
  exact f_add_right_cancel h

/-! Abs, min, max (using Classical decidability on ≤) -/

noncomputable def absR (a : R) : R :=
  if Classical.propDecidable (0 ≤ a) |>.decide then a else -a

noncomputable def minR (a b : R) : R :=
  if Classical.propDecidable (a ≤ b) |>.decide then a else b

noncomputable def maxR (a b : R) : R :=
  if Classical.propDecidable (a ≤ b) |>.decide then b else a

theorem absR_nonneg (a : R) : 0 ≤ absR a := by
  unfold absR
  by_cases h : 0 ≤ a
  · simp [h]
  · simp [h]
    have hlt := f_lt_of_not_le h
    have := f_neg_lt_neg hlt
    rw [f_neg_zero] at this
    exact f_le_of_lt this

theorem absR_of_nonneg {a : R} (h : 0 ≤ a) : absR a = a := by
  unfold absR; simp [h]

theorem absR_of_nonpos {a : R} (h : a ≤ 0) : absR a = -a := by
  unfold absR
  by_cases h0 : 0 ≤ a
  · simp [h0]
    have heq := f_le_antisymm h h0
    rw [heq, f_neg_zero]
  · simp [h0]

theorem absR_zero : absR (0 : R) = 0 := absR_of_nonneg (f_le_refl 0)

theorem absR_neg (a : R) : absR (-a) = absR a := by
  cases f_le_total 0 a with
  | inl h =>
    have hn : -a ≤ 0 := by simpa [f_neg_zero] using f_neg_le_neg h
    rw [absR_of_nonneg h, absR_of_nonpos hn, f_neg_neg]
  | inr h =>
    have hn : 0 ≤ -a := by simpa [f_neg_zero] using f_neg_le_neg h
    rw [absR_of_nonpos h, absR_of_nonneg hn]

theorem absR_sub_comm (a b : R) : absR (a - b) = absR (b - a) := by
  have h : -(a - b) = b - a := by
    rw [f_sub_eq, f_neg_add, f_neg_neg, f_add_comm, ← f_sub_eq]
  rw [← absR_neg (a - b), h]

theorem le_absR_self (a : R) : a ≤ absR a := by
  cases f_le_total 0 a with
  | inl h => rw [absR_of_nonneg h]; exact f_le_refl a
  | inr h =>
    rw [absR_of_nonpos h]
    have hn : 0 ≤ -a := by simpa [f_neg_zero] using f_neg_le_neg h
    exact f_le_trans h hn

theorem neg_le_absR_self (a : R) : -a ≤ absR a := by
  rw [← absR_neg a]; exact le_absR_self (-a)

theorem absR_le {a b : R} : absR a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, f_le_trans (le_absR_self a) h⟩
    have h1 := f_neg_le_neg (f_le_trans (neg_le_absR_self a) h)
    rwa [f_neg_neg] at h1
  · rintro ⟨h1, h2⟩
    cases f_le_total 0 a with
    | inl h => rwa [absR_of_nonneg h]
    | inr h =>
      rw [absR_of_nonpos h]
      have := f_neg_le_neg h1
      rwa [f_neg_neg] at this

theorem absR_lt {a b : R} : absR a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, f_lt_of_le_of_lt (le_absR_self a) h⟩
    have h1 := f_neg_lt_neg (f_lt_of_le_of_lt (neg_le_absR_self a) h)
    rwa [f_neg_neg] at h1
  · rintro ⟨h1, h2⟩
    cases f_le_total 0 a with
    | inl h => rwa [absR_of_nonneg h]
    | inr h =>
      rw [absR_of_nonpos h]
      have := f_neg_lt_neg h1
      rwa [f_neg_neg] at this

theorem absR_add_le (a b : R) : absR (a + b) ≤ absR a + absR b := by
  refine absR_le.mpr ⟨?_, f_add_le_add (le_absR_self a) (le_absR_self b)⟩
  rw [f_neg_add]
  have ha : -absR a ≤ a := by
    have := f_neg_le_neg (neg_le_absR_self a); rwa [f_neg_neg] at this
  have hb : -absR b ≤ b := by
    have := f_neg_le_neg (neg_le_absR_self b); rwa [f_neg_neg] at this
  exact f_add_le_add ha hb

theorem absR_mul (a b : R) : absR (a * b) = absR a * absR b := by
  cases f_le_total 0 a with
  | inl ha =>
    cases f_le_total 0 b with
    | inl hb =>
      rw [absR_of_nonneg ha, absR_of_nonneg hb, absR_of_nonneg (f_mul_nonneg ha hb)]
    | inr hb =>
      have hnb : 0 ≤ -b := by simpa [f_neg_zero] using f_neg_le_neg hb
      have hprod : a * b ≤ 0 := by
        have h1 := f_mul_nonneg ha hnb
        rw [f_mul_neg] at h1
        have h2 := f_neg_le_neg h1
        rwa [f_neg_neg, f_neg_zero] at h2
      rw [absR_of_nonneg ha, absR_of_nonpos hb, absR_of_nonpos hprod, f_mul_neg]
  | inr ha =>
    have hna : 0 ≤ -a := by simpa [f_neg_zero] using f_neg_le_neg ha
    cases f_le_total 0 b with
    | inl hb =>
      have hprod : a * b ≤ 0 := by
        have h1 := f_mul_nonneg hna hb
        rw [f_neg_mul] at h1
        have h2 := f_neg_le_neg h1
        rwa [f_neg_neg, f_neg_zero] at h2
      rw [absR_of_nonpos ha, absR_of_nonneg hb, absR_of_nonpos hprod, f_neg_mul]
    | inr hb =>
      have hnb : 0 ≤ -b := by simpa [f_neg_zero] using f_neg_le_neg hb
      have hprod : 0 ≤ a * b := by
        have h1 := f_mul_nonneg hna hnb
        rwa [f_neg_mul_neg] at h1
      rw [absR_of_nonpos ha, absR_of_nonpos hb, absR_of_nonneg hprod, f_neg_mul_neg]

theorem minR_le_left (a b : R) : minR a b ≤ a := by
  unfold minR
  by_cases h : a ≤ b
  · simp [h]; exact f_le_refl a
  · simp [h]; exact f_le_of_lt (f_lt_of_not_le h)

theorem minR_le_right (a b : R) : minR a b ≤ b := by
  unfold minR
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]; exact f_le_refl b

theorem lt_minR {c a b : R} (ha : c < a) (hb : c < b) : c < minR a b := by
  unfold minR
  by_cases h : a ≤ b
  · simp [h]; exact ha
  · simp [h]; exact hb

theorem maxR_le_left (a b : R) : a ≤ maxR a b := by
  unfold maxR
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]; exact f_le_refl a

theorem maxR_le_right (a b : R) : b ≤ maxR a b := by
  unfold maxR
  by_cases h : a ≤ b
  · simp [h]; exact f_le_refl b
  · simp [h]; exact f_le_of_lt (f_lt_of_not_le h)

/-! Powers and Archimedean decay -/

theorem powR_pos {a : R} (ha : 0 < a) : ∀ n : Nat, 0 < powR a n
  | 0 => f_zero_lt_one
  | n + 1 => f_mul_pos (powR_pos ha n) ha

theorem powR_ne_zero {a : R} (ha : 0 < a) (n : Nat) : powR a n ≠ 0 :=
  f_ne_of_gt (powR_pos ha n)

theorem powR_le_one {a : R} (ha0 : 0 < a) (ha1 : a ≤ 1) : ∀ n : Nat, powR a n ≤ 1
  | 0 => f_le_refl 1
  | n + 1 => by
    have h1 := f_mul_le_mul_of_nonneg_right (powR_le_one ha0 ha1 n) (f_le_of_lt ha0)
    rw [f_one_mul] at h1
    exact f_le_trans h1 ha1

theorem powR_succ_lt {a : R} (ha0 : 0 < a) (ha1 : a < 1) (n : Nat) :
    powR a (n + 1) < powR a n := by
  have h := f_mul_lt_mul_of_pos_left ha1 (powR_pos ha0 n)
  rwa [f_mul_one] at h

theorem powR_antitone {a : R} (ha0 : 0 < a) (ha1 : a < 1) {n m : Nat} (h : n ≤ m) :
    powR a m ≤ powR a n := by
  induction h with
  | refl => exact f_le_refl _
  | step _ ih => exact f_le_trans (f_le_of_lt (powR_succ_lt ha0 ha1 _)) ih

theorem ofNatR_nonneg : ∀ n : Nat, (0 : R) ≤ ofNatR n
  | 0 => f_le_refl 0
  | n + 1 => by
    change (0 : R) ≤ ofNatR n + 1
    exact f_le_trans (ofNatR_nonneg n) (by
      simpa [f_add_zero] using f_add_le_add_left (f_zero_le_one (R := R)) (ofNatR n))

theorem bernoulli_ineq {a : R} (ha : 0 ≤ a) : ∀ n : Nat, 1 + ofNatR n * a ≤ powR (1 + a) n
  | 0 => by
    change 1 + 0 * a ≤ 1
    rw [f_zero_mul, f_add_zero]
    exact f_le_refl 1
  | n + 1 => by
    have ih := bernoulli_ineq ha n
    have h1a : (0 : R) ≤ 1 + a := by
      have := f_add_le_add (f_zero_le_one (R := R)) ha
      rwa [f_zero_add] at this
    have h1 := f_mul_le_mul_of_nonneg_right ih h1a
    have hexp : (1 + ofNatR n * a) * (1 + a) = (1 + (ofNatR n + 1) * a) + (ofNatR n * a) * a := by
      rw [f_left_distrib, f_mul_one, f_right_distrib, f_one_mul, f_right_distrib, f_one_mul]
      calc (1 + ofNatR n * a) + (a + (ofNatR n * a) * a)
          = 1 + (ofNatR n * a + (a + (ofNatR n * a) * a)) := f_add_assoc _ _ _
        _ = 1 + ((ofNatR n * a + a) + (ofNatR n * a) * a) := by rw [← f_add_assoc (ofNatR n * a) a]
        _ = (1 + (ofNatR n * a + a)) + (ofNatR n * a) * a := (f_add_assoc _ _ _).symm
    have hnn : (0 : R) ≤ (ofNatR n * a) * a :=
      f_mul_nonneg (f_mul_nonneg (ofNatR_nonneg n) ha) ha
    have h2 : 1 + (ofNatR n + 1) * a ≤ (1 + (ofNatR n + 1) * a) + (ofNatR n * a) * a := by
      simpa [f_add_zero] using f_add_le_add_left hnn (1 + (ofNatR n + 1) * a)
    rw [← hexp] at h2
    exact f_le_trans h2 h1

theorem powR_mul_inv (a : R) (ha : a ≠ 0) : ∀ n : Nat, powR a n * powR (F.inv a) n = 1
  | 0 => f_one_mul 1
  | n + 1 => by
    change (powR a n * a) * (powR (F.inv a) n * F.inv a) = 1
    calc (powR a n * a) * (powR (F.inv a) n * F.inv a)
        = (powR a n * powR (F.inv a) n) * (a * F.inv a) := by
          rw [f_mul_assoc, ← f_mul_assoc a, f_mul_comm a (powR (F.inv a) n),
              f_mul_assoc (powR (F.inv a) n), ← f_mul_assoc]
      _ = 1 * 1 := by rw [powR_mul_inv a ha n, f_mul_inv_cancel ha]
      _ = 1 := f_one_mul 1

theorem exists_powR_lt {a eps : R} (ha0 : 0 < a) (ha1 : a < 1) (heps : 0 < eps) :
    ∃ n : Nat, powR a n < eps := by
  have ha_ne : a ≠ 0 := f_ne_of_gt ha0
  have hinv_gt_one : (1 : R) < F.inv a := by
    have h := f_mul_lt_mul_of_pos_right ha1 (f_inv_pos ha0)
    rw [f_mul_inv_cancel ha_ne, f_one_mul] at h
    exact h
  let d : R := F.inv a - 1
  have hd_pos : 0 < d := f_sub_pos.mpr hinv_gt_one
  have h1d : (1 : R) + d = F.inv a := by
    change 1 + (F.inv a - 1) = F.inv a
    rw [f_add_comm, f_sub_add_cancel]
  obtain ⟨n, hn⟩ := F.archimedean ((1 / eps) / d)
  have hofNat : ∀ k : Nat, ofNatR (R := R) k = Nat.rec F.zero (fun _ acc => F.add acc F.one) k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih => change F.add (ofNatR j) F.one = F.add _ F.one; rw [ih]
  have hn' : (1 / eps) / d < ofNatR n := by
    rw [hofNat n]; exact hn
  have h1 : 1 / eps < ofNatR n * d := by
    have := f_mul_lt_mul_of_pos_right hn' hd_pos
    rwa [f_div_mul_cancel _ (f_ne_of_gt hd_pos)] at this
  have h2 : 1 / eps < 1 + ofNatR n * d :=
    f_lt_trans h1 (by simpa [f_zero_add] using f_add_lt_add_right f_zero_lt_one (ofNatR n * d))
  have h3 : 1 / eps < powR (F.inv a) n := by
    rw [← h1d]
    exact f_lt_of_lt_of_le h2 (bernoulli_ineq (f_le_of_lt hd_pos) n)
  refine ⟨n, ?_⟩
  have h4 := f_mul_lt_mul_of_pos_left h3 (f_mul_pos (powR_pos ha0 n) heps)
  have lhs_eq : (powR a n * eps) * (1 / eps) = powR a n := by
    rw [f_mul_assoc, f_mul_comm eps (1 / eps), f_div_mul_cancel 1 (f_ne_of_gt heps), f_mul_one]
  have rhs_eq : (powR a n * eps) * powR (F.inv a) n = eps := by
    rw [f_mul_comm (powR a n) eps, f_mul_assoc, powR_mul_inv a ha_ne n, f_mul_one]
  rw [lhs_eq, rhs_eq] at h4
  exact h4

/-! Finite sums over `Fin m` -/

def finSumAux {m : Nat} (f : Fin m → R) : (k : Nat) → k ≤ m → R
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {m : Nat} (f : Fin m → R) : R := finSumAux f m (Nat.le_refl m)

theorem finSumAux_congr {m : Nat} {f g : Fin m → R} (h : ∀ i, f i = g i) :
    ∀ (k : Nat) (hk : k ≤ m), finSumAux f k hk = finSumAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    change finSumAux f k _ + f ⟨k, hk⟩ = finSumAux g k _ + g ⟨k, hk⟩
    rw [finSumAux_congr h k _, h ⟨k, hk⟩]

theorem finSum_congr {m : Nat} {f g : Fin m → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := finSumAux_congr h m (Nat.le_refl m)

theorem finSumAux_zero {m : Nat} : ∀ (k : Nat) (hk : k ≤ m), finSumAux (fun _ : Fin m => (0 : R)) k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by
    change finSumAux _ k _ + 0 = 0
    rw [finSumAux_zero k _, f_zero_add]

theorem finSum_zero {m : Nat} : finSum (fun _ : Fin m => (0 : R)) = 0 :=
  finSumAux_zero m (Nat.le_refl m)

theorem finSumAux_add {m : Nat} (f g : Fin m → R) :
    ∀ (k : Nat) (hk : k ≤ m), finSumAux (fun i => f i + g i) k hk = finSumAux f k hk + finSumAux g k hk
  | 0, _ => (f_zero_add 0).symm
  | k + 1, hk => by
    change finSumAux (fun i => f i + g i) k _ + (f ⟨k, hk⟩ + g ⟨k, hk⟩) =
           (finSumAux f k _ + f ⟨k, hk⟩) + (finSumAux g k _ + g ⟨k, hk⟩)
    rw [finSumAux_add f g k _]
    calc (finSumAux f k _ + finSumAux g k _) + (f ⟨k, hk⟩ + g ⟨k, hk⟩)
        = finSumAux f k _ + (finSumAux g k _ + (f ⟨k, hk⟩ + g ⟨k, hk⟩)) := f_add_assoc _ _ _
      _ = finSumAux f k _ + ((f ⟨k, hk⟩ + finSumAux g k _) + g ⟨k, hk⟩) := by
            rw [← f_add_assoc (finSumAux g k _), f_add_comm (finSumAux g k _) (f ⟨k, hk⟩)]
      _ = finSumAux f k _ + (f ⟨k, hk⟩ + (finSumAux g k _ + g ⟨k, hk⟩)) := by rw [f_add_assoc]
      _ = (finSumAux f k _ + f ⟨k, hk⟩) + (finSumAux g k _ + g ⟨k, hk⟩) := (f_add_assoc _ _ _).symm

theorem finSum_add {m : Nat} (f g : Fin m → R) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  finSumAux_add f g m (Nat.le_refl m)

theorem finSumAux_mul_left {m : Nat} (c : R) (f : Fin m → R) :
    ∀ (k : Nat) (hk : k ≤ m), finSumAux (fun i => c * f i) k hk = c * finSumAux f k hk
  | 0, _ => (f_mul_zero c).symm
  | k + 1, hk => by
    change finSumAux (fun i => c * f i) k _ + c * f ⟨k, hk⟩ = c * (finSumAux f k _ + f ⟨k, hk⟩)
    rw [finSumAux_mul_left c f k _, f_left_distrib]

theorem finSum_mul_left {m : Nat} (c : R) (f : Fin m → R) :
    finSum (fun i => c * f i) = c * finSum f :=
  finSumAux_mul_left c f m (Nat.le_refl m)

theorem finSum_mul_right {m : Nat} (f : Fin m → R) (c : R) :
    finSum (fun i => f i * c) = finSum f * c := by
  calc finSum (fun i => f i * c) = finSum (fun i => c * f i) := finSum_congr (fun i => f_mul_comm _ _)
    _ = c * finSum f := finSum_mul_left c f
    _ = finSum f * c := f_mul_comm _ _

theorem finSumAux_nonneg {m : Nat} {f : Fin m → R} (h : ∀ i, 0 ≤ f i) :
    ∀ (k : Nat) (hk : k ≤ m), 0 ≤ finSumAux f k hk
  | 0, _ => f_le_refl 0
  | k + 1, hk => by
    change 0 ≤ finSumAux f k _ + f ⟨k, hk⟩
    have h1 := finSumAux_nonneg h k (Nat.le_of_succ_le hk)
    have h2 := h ⟨k, hk⟩
    simpa [f_zero_add] using f_add_le_add h1 h2

theorem finSum_nonneg {m : Nat} {f : Fin m → R} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f :=
  finSumAux_nonneg h m (Nat.le_refl m)

theorem finSumAux_comm {m n : Nat} (f : Fin m → Fin n → R) :
    ∀ (k : Nat) (hk : k ≤ m),
      finSumAux (fun i => finSum (fun j => f i j)) k hk =
      finSum (fun j => finSumAux (fun i => f i j) k hk)
  | 0, _ => finSum_zero.symm
  | k + 1, hk => by
    change finSumAux (fun i => finSum (fun j => f i j)) k _ + finSum (fun j => f ⟨k, hk⟩ j) =
           finSum (fun j => finSumAux (fun i => f i j) k _ + f ⟨k, hk⟩ j)
    rw [finSumAux_comm f k _, ← finSum_add]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) :=
  finSumAux_comm f m (Nat.le_refl m)

def kronecker {m : Nat} (a b : Fin m) : R := if a = b then 1 else 0

theorem finSumAux_kronecker {m : Nat} (a : Fin m) :
    ∀ (k : Nat) (hk : k ≤ m), finSumAux (fun i => kronecker (R := R) a i) k hk = if a.val < k then (1 : R) else 0
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    change finSumAux (fun i => kronecker (R := R) a i) k _ + kronecker (R := R) a ⟨k, hk⟩ =
           if a.val < k + 1 then (1 : R) else 0
    rw [finSumAux_kronecker a k (Nat.le_of_succ_le hk)]
    unfold kronecker
    by_cases hlt : a.val < k
    · have hne : a ≠ ⟨k, hk⟩ := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)
      have hlt2 : a.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hne, hlt2, f_add_zero]
    · by_cases heq : a.val = k
      · have hfeq : a = ⟨k, hk⟩ := Fin.ext heq
        simp [hfeq, f_zero_add]
      · have hne : a ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
        have hnotlt2 : ¬ a.val < k + 1 := by
          intro h
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
          | inl h1 => exact hlt h1
          | inr h1 => exact heq h1
        simp [hlt, hne, hnotlt2, f_zero_add]

theorem finSum_kronecker {m : Nat} (a : Fin m) :
    finSum (fun i => kronecker (R := R) a i) = 1 := by
  unfold finSum
  rw [finSumAux_kronecker (R := R) a m (Nat.le_refl m)]
  simp [a.isLt]

theorem finSumAux_kronecker_mul {m : Nat} (a : Fin m) (f : Fin m → R) :
    ∀ (k : Nat) (hk : k ≤ m),
      finSumAux (fun i => kronecker a i * f i) k hk = if a.val < k then f a else 0
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    change finSumAux (fun i => kronecker a i * f i) k _ + kronecker a ⟨k, hk⟩ * f ⟨k, hk⟩ =
           if a.val < k + 1 then f a else 0
    rw [finSumAux_kronecker_mul a f k (Nat.le_of_succ_le hk)]
    unfold kronecker
    by_cases hlt : a.val < k
    · have hne : a ≠ ⟨k, hk⟩ := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val heq)
      have hlt2 : a.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hne, hlt2, f_zero_mul, f_add_zero]
    · by_cases heq : a.val = k
      · have hfeq : a = ⟨k, hk⟩ := Fin.ext heq
        simp [hfeq, f_one_mul, f_zero_add]
      · have hne : a ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
        have hnotlt2 : ¬ a.val < k + 1 := by
          intro h
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
          | inl h1 => exact hlt h1
          | inr h1 => exact heq h1
        simp [hlt, hne, hnotlt2, f_zero_mul, f_zero_add]

theorem finSum_kronecker_mul {m : Nat} (a : Fin m) (f : Fin m → R) :
    finSum (fun i => kronecker a i * f i) = f a := by
  unfold finSum
  rw [finSumAux_kronecker_mul a f m (Nat.le_refl m)]
  simp [a.isLt]

theorem finSumAux_split_zero {m : Nat} (hm : 0 < m) (f : Fin m → R) :
    ∀ (k : Nat) (hk : k ≤ m), 1 ≤ k →
      finSumAux f k hk = f ⟨0, hm⟩ + finSumAux (fun i => if i.val = 0 then 0 else f i) k hk
  | 0, _, h1 => absurd h1 (Nat.not_le_of_lt Nat.zero_lt_one)
  | 1, hk, _ => by
    change (0 + f ⟨0, hk⟩) = f ⟨0, hm⟩ + (0 + (if (0 : Nat) = 0 then 0 else f ⟨0, hk⟩))
    simp [f_zero_add, f_add_zero]
  | k + 2, hk, _ => by
    change finSumAux f (k + 1) _ + f ⟨k + 1, hk⟩ =
           f ⟨0, hm⟩ + (finSumAux (fun i => if i.val = 0 then 0 else f i) (k + 1) _ +
                        (if k + 1 = 0 then 0 else f ⟨k + 1, hk⟩))
    rw [finSumAux_split_zero hm f (k + 1) (Nat.le_of_succ_le hk) (Nat.succ_le_succ (Nat.zero_le k))]
    simp [f_add_assoc]

theorem finSum_split_zero {m : Nat} (hm : 0 < m) (f : Fin m → R) :
    finSum f = f ⟨0, hm⟩ + finSum (fun i => if i.val = 0 then 0 else f i) :=
  finSumAux_split_zero hm f m (Nat.le_refl m) hm

theorem finSumAux_le_finSumAux {m : Nat} {f g : Fin m → R} (h : ∀ i, f i ≤ g i) :
    ∀ (k : Nat) (hk : k ≤ m), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => f_le_refl 0
  | k + 1, hk => f_add_le_add (finSumAux_le_finSumAux h k _) (h ⟨k, hk⟩)

theorem finSum_le_finSum {m : Nat} {f g : Fin m → R} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := finSumAux_le_finSumAux h m (Nat.le_refl m)

theorem single_le_finSum {m : Nat} {f : Fin m → R} (h : ∀ i, 0 ≤ f i) (a : Fin m) :
    f a ≤ finSum f := by
  have h1 : finSum (fun i => kronecker a i * f i) ≤ finSum f := by
    refine finSum_le_finSum (fun i => ?_)
    unfold kronecker
    by_cases heq : a = i
    · simp [heq, f_one_mul, f_le_refl]
    · simp [heq, f_zero_mul, h i]
  rwa [finSum_kronecker_mul] at h1

/-! ## Section 2: Simplex, QSO, and Topological Conjugacy -/

structure Simplex (m : Nat) (R : Type) [ArchimedeanOrderedField R] where
  coord : Fin m → R
  nonneg : ∀ i, 0 ≤ coord i
  sum_eq_one : finSum coord = 1

theorem Simplex.ext {m : Nat} {x y : Simplex m R} (h : ∀ i, x.coord i = y.coord i) : x = y := by
  cases x; cases y; simp only [Simplex.mk.injEq]; funext i; exact h i

theorem Simplex.coord_le_one {m : Nat} (x : Simplex m R) (i : Fin m) : x.coord i ≤ 1 := by
  have h := single_le_finSum x.nonneg i
  rwa [x.sum_eq_one] at h

theorem Simplex.coord_le_one_sub_zero {m : Nat} (hm : 0 < m) (x : Simplex m R)
    (k : Fin m) (hk : k.val ≠ 0) : x.coord k ≤ 1 - x.coord ⟨0, hm⟩ := by
  let g : Fin m → R := fun i => if i.val = 0 then 0 else x.coord i
  have hg_nn : ∀ i, 0 ≤ g i := fun i => by
    dsimp [g]; split
    · exact f_le_refl 0
    · exact x.nonneg i
  have hle : g k ≤ finSum g := single_le_finSum hg_nn k
  have hgk : g k = x.coord k := by dsimp [g]; simp [hk]
  rw [hgk] at hle
  have hsplit := finSum_split_zero hm x.coord
  rw [x.sum_eq_one] at hsplit
  have hsum : finSum g = 1 - x.coord ⟨0, hm⟩ := by
    have h1 : (x.coord ⟨0, hm⟩ + finSum g) - x.coord ⟨0, hm⟩ = 1 - x.coord ⟨0, hm⟩ :=
      congrArg (fun z => z - x.coord ⟨0, hm⟩) hsplit.symm
    rw [f_add_comm, f_add_sub_cancel] at h1
    exact h1
  rwa [hsum] at hle

def vertex {m : Nat} (a : Fin m) : Simplex m R where
  coord := fun i => kronecker a i
  nonneg := fun i => by
    unfold kronecker
    split
    · exact f_zero_le_one
    · exact f_le_refl 0
  sum_eq_one := finSum_kronecker a

structure QSO (m : Nat) (R : Type) [ArchimedeanOrderedField R] where
  P : Fin m → Fin m → Fin m → R
  P_nonneg : ∀ i j k, 0 ≤ P i j k
  P_symm : ∀ i j k, P i j k = P j i k
  P_sum_one : ∀ i j, finSum (fun k => P i j k) = 1

def QSO.eval {m : Nat} (V : QSO m R) (x : Simplex m R) : Simplex m R where
  coord := fun k => finSum (fun i => finSum (fun j => V.P i j k * x.coord i * x.coord j))
  nonneg := fun k => finSum_nonneg (fun i => finSum_nonneg (fun j =>
    f_mul_nonneg (f_mul_nonneg (V.P_nonneg i j k) (x.nonneg i)) (x.nonneg j)))
  sum_eq_one := by
    calc finSum (fun k => finSum (fun i => finSum (fun j => V.P i j k * x.coord i * x.coord j)))
        = finSum (fun i => finSum (fun k => finSum (fun j => V.P i j k * x.coord i * x.coord j))) :=
          finSum_comm _
      _ = finSum (fun i => finSum (fun j => finSum (fun k => V.P i j k * (x.coord i * x.coord j)))) := by
          refine finSum_congr (fun i => ?_)
          rw [finSum_comm]
          exact finSum_congr (fun j => finSum_congr (fun k => f_mul_assoc _ _ _))
      _ = finSum (fun i => finSum (fun j => 1 * (x.coord i * x.coord j))) := by
          refine finSum_congr (fun i => finSum_congr (fun j => ?_))
          rw [finSum_mul_right, V.P_sum_one i j]
      _ = finSum (fun i => x.coord i * finSum (fun j => x.coord j)) := by
          refine finSum_congr (fun i => ?_)
          rw [← finSum_mul_left]
          exact finSum_congr (fun j => f_one_mul _)
      _ = finSum (fun i => x.coord i) := by
          refine finSum_congr (fun i => ?_)
          rw [x.sum_eq_one, f_mul_one]
      _ = 1 := x.sum_eq_one

def ContinuousOnSimplex {m : Nat} (h : Simplex m R → Simplex m R) : Prop :=
  ∀ x : Simplex m R, ∀ eps : R, 0 < eps →
    ∃ delta : R, 0 < delta ∧
      ∀ y : Simplex m R, (∀ i, absR (y.coord i - x.coord i) < delta) →
        ∀ k, absR ((h y).coord k - (h x).coord k) < eps

structure SimplexHomeo (m : Nat) (R : Type) [ArchimedeanOrderedField R] where
  toFun : Simplex m R → Simplex m R
  invFun : Simplex m R → Simplex m R
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  continuous_toFun : ContinuousOnSimplex toFun
  continuous_invFun : ContinuousOnSimplex invFun

def TopConjugate {m : Nat} (V1 V2 : QSO m R) : Prop :=
  ∃ h : SimplexHomeo m R, ∀ x : Simplex m R, h.toFun (V1.eval x) = V2.eval (h.toFun x)

/-! ## Section 3: Polynomial & Continuous Indicators (Definitions 6 and 7) -/

def ContinuousOnQSO {m : Nat} (f : QSO m R → R) : Prop :=
  ∀ V : QSO m R, ∀ eps : R, 0 < eps →
    ∃ delta : R, 0 < delta ∧
      ∀ W : QSO m R, (∀ i j k, absR (W.P i j k - V.P i j k) < delta) →
        absR (f W - f V) < eps

inductive QPoly (m : Nat) (R : Type) where
  | const : R → QPoly m R
  | var : Fin m → Fin m → Fin m → QPoly m R
  | add : QPoly m R → QPoly m R → QPoly m R
  | mul : QPoly m R → QPoly m R → QPoly m R

def QPoly.eval {m : Nat} : QPoly m R → QSO m R → R
  | .const c, _ => c
  | .var i j k, V => V.P i j k
  | .add p q, V => p.eval V + q.eval V
  | .mul p q, V => p.eval V * q.eval V

theorem QPoly.continuous {m : Nat} (p : QPoly m R) : ContinuousOnQSO (p.eval (R := R)) := by
  induction p with
  | const c =>
    intro V eps heps
    refine ⟨1, f_zero_lt_one, fun W _ => ?_⟩
    change absR (c - c) < eps
    rw [f_sub_self, absR_zero]
    exact heps
  | var i j k =>
    intro V eps heps
    exact ⟨eps, heps, fun W hW => hW i j k⟩
  | add p q ihp ihq =>
    intro V eps heps
    have he2 : 0 < eps * half := f_mul_pos heps f_half_pos
    obtain ⟨d1, hd1, h1⟩ := ihp V (eps * half) he2
    obtain ⟨d2, hd2, h2⟩ := ihq V (eps * half) he2
    refine ⟨minR d1 d2, lt_minR hd1 hd2, fun W hW => ?_⟩
    have hp := h1 W (fun i j k => f_lt_of_lt_of_le (hW i j k) (minR_le_left d1 d2))
    have hq := h2 W (fun i j k => f_lt_of_lt_of_le (hW i j k) (minR_le_right d1 d2))
    have hdiff : (p.eval W + q.eval W) - (p.eval V + q.eval V) =
                 (p.eval W - p.eval V) + (q.eval W - q.eval V) := by
      rw [f_sub_eq, f_sub_eq, f_sub_eq, f_neg_add]
      calc (p.eval W + q.eval W) + (-p.eval V + -q.eval V)
          = p.eval W + (q.eval W + (-p.eval V + -q.eval V)) := f_add_assoc _ _ _
        _ = p.eval W + ((-p.eval V + q.eval W) + -q.eval V) := by
              rw [← f_add_assoc (q.eval W), f_add_comm (q.eval W) (-p.eval V)]
        _ = p.eval W + (-p.eval V + (q.eval W + -q.eval V)) := by rw [f_add_assoc]
        _ = (p.eval W + -p.eval V) + (q.eval W + -q.eval V) := (f_add_assoc _ _ _).symm
    change absR ((p.eval W + q.eval W) - (p.eval V + q.eval V)) < eps
    rw [hdiff]
    have hsum := f_add_lt_add hp hq
    rw [← f_left_distrib, f_half_add_half, f_mul_one] at hsum
    exact f_lt_of_le_of_lt (absR_add_le _ _) hsum
  | mul p q ihp ihq =>
    intro V eps heps
    let M : R := absR (p.eval V) + absR (q.eval V) + 1
    have hM_pos : 0 < M := by
      have hnn := f_add_le_add (absR_nonneg (p.eval V)) (absR_nonneg (q.eval V))
      rw [f_zero_add] at hnn
      exact f_lt_of_le_of_lt hnn (by simpa [f_add_zero] using f_add_lt_add_left f_zero_lt_one _)
    have heM : 0 < (eps * half) / M := f_div_pos (f_mul_pos heps f_half_pos) hM_pos
    have he1 : 0 < minR 1 ((eps * half) / M) := lt_minR f_zero_lt_one heM
    obtain ⟨d1, hd1, h1⟩ := ihp V (minR 1 ((eps * half) / M)) he1
    obtain ⟨d2, hd2, h2⟩ := ihq V (minR 1 ((eps * half) / M)) he1
    refine ⟨minR d1 d2, lt_minR hd1 hd2, fun W hW => ?_⟩
    have hp := h1 W (fun i j k => f_lt_of_lt_of_le (hW i j k) (minR_le_left d1 d2))
    have hq := h2 W (fun i j k => f_lt_of_lt_of_le (hW i j k) (minR_le_right d1 d2))
    have hp_lt_one : absR (p.eval W - p.eval V) < 1 :=
      f_lt_of_lt_of_le hp (minR_le_left _ _)
    have hp_lt_eps : absR (p.eval W - p.eval V) < (eps * half) / M :=
      f_lt_of_lt_of_le hp (minR_le_right _ _)
    have hq_lt_eps : absR (q.eval W - q.eval V) < (eps * half) / M :=
      f_lt_of_lt_of_le hq (minR_le_right _ _)
    have hdiff : p.eval W * q.eval W - p.eval V * q.eval V =
                 (p.eval W - p.eval V) * q.eval V + p.eval W * (q.eval W - q.eval V) := by
      rw [f_sub_mul, f_mul_sub, f_sub_eq, f_sub_eq, f_sub_eq]
      let a := p.eval W * q.eval W
      let b := p.eval V * q.eval V
      let c := p.eval W * q.eval V
      change a + -b = (c + -b) + (a + -c)
      calc a + -b = (a + 0) + -b := by rw [f_add_zero]
        _ = (a + (-c + c)) + -b := by rw [f_add_left_neg]
        _ = ((a + -c) + c) + -b := by rw [← f_add_assoc a (-c) c]
        _ = (a + -c) + (c + -b) := f_add_assoc _ _ _
        _ = (c + -b) + (a + -c) := f_add_comm _ _
    change absR (p.eval W * q.eval W - p.eval V * q.eval V) < eps
    rw [hdiff]
    have hpW_le : absR (p.eval W) ≤ M := by
      have htri : absR (p.eval W) ≤ absR (p.eval W - p.eval V) + absR (p.eval V) := by
        have h := absR_add_le (p.eval W - p.eval V) (p.eval V)
        rwa [f_sub_add_cancel] at h
      have hle1 : absR (p.eval W - p.eval V) + absR (p.eval V) ≤ 1 + absR (p.eval V) :=
        f_add_le_add_right (f_le_of_lt hp_lt_one) _
      have hle2 : 1 + absR (p.eval V) ≤ M := by
        dsimp [M]
        rw [f_add_comm (absR (p.eval V)) (absR (q.eval V)), f_add_assoc, f_add_comm (absR (p.eval V)) 1]
        simpa [f_zero_add] using f_add_le_add_right (absR_nonneg (q.eval V)) (1 + absR (p.eval V))
      exact f_le_trans htri (f_le_trans hle1 hle2)
    have hqV_le : absR (q.eval V) ≤ M := by
      dsimp [M]
      have h1 : absR (q.eval V) ≤ absR (p.eval V) + absR (q.eval V) := by
        simpa [f_zero_add] using f_add_le_add_right (absR_nonneg (p.eval V)) (absR (q.eval V))
      have h2 : absR (p.eval V) + absR (q.eval V) ≤ absR (p.eval V) + absR (q.eval V) + 1 := by
        simpa [f_add_zero] using f_add_le_add_left (f_zero_le_one (R := R)) _
      exact f_le_trans h1 h2
    have t1 : absR ((p.eval W - p.eval V) * q.eval V) < eps * half := by
      rw [absR_mul]
      have h1 := f_mul_le_mul_of_nonneg_left hqV_le (absR_nonneg (p.eval W - p.eval V))
      have h2 := f_mul_lt_mul_of_pos_right hp_lt_eps hM_pos
      rw [f_div_mul_cancel _ (f_ne_of_gt hM_pos)] at h2
      exact f_lt_of_le_of_lt h1 h2
    have t2 : absR (p.eval W * (q.eval W - q.eval V)) < eps * half := by
      rw [absR_mul]
      have h1 := f_mul_le_mul_of_nonneg_right hpW_le (absR_nonneg (q.eval W - q.eval V))
      have h2 := f_mul_lt_mul_of_pos_left hq_lt_eps hM_pos
      rw [f_mul_comm M (eps * half / M), f_div_mul_cancel _ (f_ne_of_gt hM_pos)] at h2
      exact f_lt_of_le_of_lt h1 h2
    have hsum := f_add_lt_add t1 t2
    rw [← f_left_distrib, f_half_add_half, f_mul_one] at hsum
    exact f_lt_of_le_of_lt (absR_add_le _ _) hsum

/-! ## Section 4: The Radial Contraction Family W_s (s ∈ [0, 1]) -/

def radialQSO (m : Nat) (hm : 2 ≤ m) (s : R) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : QSO m R where
  P := fun i j k =>
    (1 - s) * ((kronecker i k + kronecker j k) * half) + s * kronecker ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩ k
  P_nonneg := fun i j k => by
    have h1s : 0 ≤ 1 - s := f_sub_nonneg.mpr hs1
    have hki : 0 ≤ kronecker (R := R) i k := by
      unfold kronecker; split
      · exact f_zero_le_one
      · exact f_le_refl 0
    have hkj : 0 ≤ kronecker (R := R) j k := by
      unfold kronecker; split
      · exact f_zero_le_one
      · exact f_le_refl 0
    have hk0 : 0 ≤ kronecker (R := R) ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩ k := by
      unfold kronecker; split
      · exact f_zero_le_one
      · exact f_le_refl 0
    have hsum : 0 ≤ kronecker (R := R) i k + kronecker j k := by
      have := f_add_le_add hki hkj; rwa [f_zero_add] at this
    have t1 : 0 ≤ (1 - s) * ((kronecker i k + kronecker j k) * half) :=
      f_mul_nonneg h1s (f_mul_nonneg hsum (f_le_of_lt f_half_pos))
    have t2 : 0 ≤ s * kronecker ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩ k :=
      f_mul_nonneg hs0 hk0
    have := f_add_le_add t1 t2
    rwa [f_zero_add] at this
  P_symm := fun i j k => by rw [f_add_comm (kronecker i k) (kronecker j k)]
  P_sum_one := fun i j => by
    rw [finSum_add, finSum_mul_left, finSum_mul_left, finSum_kronecker, f_mul_one]
    rw [finSum_mul_right, finSum_add, finSum_kronecker, finSum_kronecker]
    have h2h : ((1 : R) + 1) * half = 1 := by
      change ((1 : R) + 1) * ((1 : R) * F.inv ((1 : R) + 1)) = 1
      rw [f_one_mul]; exact f_mul_inv_cancel f_two_ne_zero
    rw [h2h, f_mul_one, f_sub_add_cancel]

theorem radialQSO_eval {m : Nat} (hm : 2 ≤ m) (s : R) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (x : Simplex m R) (k : Fin m) :
    ((radialQSO m hm s hs0 hs1).eval x).coord k =
      (1 - s) * x.coord k + s * kronecker ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩ k := by
  let e0 : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩
  change finSum (fun i => finSum (fun j =>
    ((1 - s) * ((kronecker i k + kronecker j k) * half) + s * kronecker e0 k) * x.coord i * x.coord j)) =
    (1 - s) * x.coord k + s * kronecker e0 k
  have hstep1 : ∀ i j : Fin m,
      ((1 - s) * ((kronecker i k + kronecker j k) * half) + s * kronecker e0 k) * x.coord i * x.coord j =
      ((1 - s) * half) * (kronecker k i * x.coord i * x.coord j) +
      ((1 - s) * half) * (kronecker k j * x.coord j * x.coord i) +
      (s * kronecker e0 k) * (x.coord i * x.coord j) := by
    intro i j
    have hki : kronecker (R := R) i k = kronecker k i := by
      unfold kronecker; by_cases h : i = k
      · subst h; simp
      · have h' : k ≠ i := fun he => h he.symm
        simp [h, h']
    have hkj : kronecker (R := R) j k = kronecker k j := by
      unfold kronecker; by_cases h : j = k
      · subst h; simp
      · have h' : k ≠ j := fun he => h he.symm
        simp [h, h']
    rw [hki, hkj, f_right_distrib, f_right_distrib]
    rw [f_mul_assoc (s * kronecker e0 k)]
    congr 1
    rw [f_right_distrib, f_left_distrib, f_right_distrib, f_right_distrib]
    congr 1
    · rw [f_mul_comm (kronecker k i) half, ← f_mul_assoc (1 - s) half,
          f_mul_assoc ((1 - s) * half), f_mul_assoc ((1 - s) * half)]
    · rw [f_mul_comm (kronecker k j) half, ← f_mul_assoc (1 - s) half,
          f_mul_assoc ((1 - s) * half), f_mul_assoc ((1 - s) * half),
          f_mul_assoc (kronecker k j), f_mul_comm (x.coord i) (x.coord j),
          ← f_mul_assoc (kronecker k j)]
  rw [finSum_congr (fun i => finSum_congr (fun j => hstep1 i j))]
  rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
  rw [finSum_congr (fun i => finSum_add _ _), finSum_add]
  have hT1 : finSum (fun i => finSum (fun j => ((1 - s) * half) * (kronecker k i * x.coord i * x.coord j))) =
             ((1 - s) * half) * x.coord k := by
    rw [finSum_congr (fun i => finSum_mul_left _ _), finSum_mul_left]
    congr 1
    calc finSum (fun i => finSum (fun j => kronecker k i * x.coord i * x.coord j))
        = finSum (fun i => (kronecker k i * x.coord i) * finSum x.coord) :=
          finSum_congr (fun i => finSum_mul_left _ _)
      _ = finSum (fun i => kronecker k i * x.coord i) := by
          refine finSum_congr (fun i => ?_); rw [x.sum_eq_one, f_mul_one]
      _ = x.coord k := finSum_kronecker_mul k x.coord
  have hT2 : finSum (fun i => finSum (fun j => ((1 - s) * half) * (kronecker k j * x.coord j * x.coord i))) =
             ((1 - s) * half) * x.coord k := by
    rw [finSum_comm]
    rw [finSum_congr (fun j => finSum_mul_left _ _), finSum_mul_left]
    congr 1
    calc finSum (fun j => finSum (fun i => kronecker k j * x.coord j * x.coord i))
        = finSum (fun j => (kronecker k j * x.coord j) * finSum x.coord) :=
          finSum_congr (fun j => finSum_mul_left _ _)
      _ = finSum (fun j => kronecker k j * x.coord j) := by
          refine finSum_congr (fun j => ?_); rw [x.sum_eq_one, f_mul_one]
      _ = x.coord k := finSum_kronecker_mul k x.coord
  have hT3 : finSum (fun i => finSum (fun j => (s * kronecker e0 k) * (x.coord i * x.coord j))) =
             s * kronecker e0 k := by
    rw [finSum_congr (fun i => finSum_mul_left _ _), finSum_mul_left]
    have hsum : finSum (fun i => finSum (fun j => x.coord i * x.coord j)) = 1 := by
      calc finSum (fun i => finSum (fun j => x.coord i * x.coord j))
          = finSum (fun i => x.coord i * finSum x.coord) := finSum_congr (fun i => finSum_mul_left _ _)
        _ = finSum x.coord := finSum_congr (fun i => by rw [x.sum_eq_one, f_mul_one])
        _ = 1 := x.sum_eq_one
    rw [hsum, f_mul_one]
  rw [hT1, hT2, hT3]
  congr 1
  calc ((1 - s) * half) * x.coord k + ((1 - s) * half) * x.coord k
      = ((1 - s) * half + (1 - s) * half) * x.coord k := (f_right_distrib _ _ _).symm
    _ = ((1 - s) * (half + half)) * x.coord k := by rw [← f_left_distrib]
    _ = (1 - s) * x.coord k := by rw [f_half_add_half, f_mul_one]

theorem radialQSO_zero_eq_id {m : Nat} (hm : 2 ≤ m) (x : Simplex m R) :
    (radialQSO m hm 0 (f_le_refl 0) f_zero_le_one).eval x = x := by
  apply Simplex.ext; intro k
  rw [radialQSO_eval]
  have h10 : (1 : R) - 0 = 1 := by rw [f_sub_eq, f_neg_zero, f_add_zero]
  rw [h10, f_one_mul, f_zero_mul, f_add_zero]

theorem radialQSO_half_unique_fix {m : Nat} (hm : 2 ≤ m) (x : Simplex m R)
    (hfix : (radialQSO m hm half (f_le_of_lt f_half_pos) (f_le_of_lt f_half_lt_one)).eval x = x) :
    x = vertex ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩ := by
  apply Simplex.ext; intro k
  have hk := congrArg (fun z : Simplex m R => z.coord k) hfix
  rw [radialQSO_eval, f_one_sub_half] at hk
  -- half * x_k + half * delta_{0,k} = x_k = half * x_k + half * x_k
  have hx : x.coord k = half * x.coord k + half * x.coord k := by
    rw [← f_right_distrib, f_half_add_half, f_one_mul]
  have hk' : half * x.coord k + half * kronecker ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩ k =
             half * x.coord k + half * x.coord k := hk.trans hx
  have hcancel : half * kronecker ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩ k = half * x.coord k :=
    f_add_left_cancel hk'
  have hinv := congrArg (fun z => F.inv half * z) hcancel
  rw [← f_mul_assoc, ← f_mul_assoc, f_inv_mul_cancel (f_ne_of_gt f_half_pos), f_one_mul, f_one_mul] at hinv
  exact hinv.symm

theorem radialQSO_zero_not_topConjugate_half {m : Nat} (hm : 2 ≤ m) :
    ¬ TopConjugate
        (radialQSO (R := R) m hm 0 (f_le_refl 0) f_zero_le_one)
        (radialQSO (R := R) m hm half (f_le_of_lt f_half_pos) (f_le_of_lt f_half_lt_one)) := by
  rintro ⟨h, hconj⟩
  let e0 : Simplex m R := vertex ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩
  let e1 : Simplex m R := vertex ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hm⟩
  have he0_fix : (radialQSO m hm half (f_le_of_lt f_half_pos) (f_le_of_lt f_half_lt_one)).eval (h.toFun e0) = h.toFun e0 := by
    rw [← hconj e0, radialQSO_zero_eq_id]
  have he1_fix : (radialQSO m hm half (f_le_of_lt f_half_pos) (f_le_of_lt f_half_lt_one)).eval (h.toFun e1) = h.toFun e1 := by
    rw [← hconj e1, radialQSO_zero_eq_id]
  have h0 := radialQSO_half_unique_fix hm (h.toFun e0) he0_fix
  have h1 := radialQSO_half_unique_fix hm (h.toFun e1) he1_fix
  have heq : h.toFun e0 = h.toFun e1 := h0.trans h1.symm
  have he01 : e0 = e1 := by
    have := congrArg h.invFun heq
    rwa [h.left_inv, h.left_inv] at this
  let idx0 : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩
  let idx1 : Fin m := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hm⟩
  have hcoord := congrArg (fun z : Simplex m R => z.coord idx0) he01
  change kronecker (R := R) idx0 idx0 = kronecker (R := R) idx1 idx0 at hcoord
  unfold kronecker at hcoord
  have hne : idx1 ≠ idx0 := by
    intro he; exact Nat.succ_ne_zero 0 (congrArg Fin.val he)
  simp [hne] at hcoord
  exact F.zero_ne_one hcoord.symm

/-! ## Section 5: Explicit Piecewise-Linear Radial Homeomorphism -/

theorem exists_shell {a r : R} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ n : Nat, powR a (n + 1) < r ∧ r ≤ powR a n := by
  obtain ⟨N, hN⟩ := exists_powR_lt ha0 ha1 hr0
  -- Induct on N to find the least positive index where powR a k < r
  induction N with
  | zero =>
    change (1 : R) < r at hN
    exact absurd hr1 (f_not_le_of_lt hN)
  | succ k ih =>
    by_cases hk : powR a k < r
    · exact ih hk
    · refine ⟨k, hN, ?_⟩
      cases f_le_total r (powR a k) with
      | inl hle => exact hle
      | inr hge =>
        by_cases heq : powR a k = r
        · rw [heq]; exact f_le_refl r
        · exact absurd (f_lt_of_le_of_ne hge heq) hk

theorem shell_unique {a r : R} (ha0 : 0 < a) (ha1 : a < 1) {n1 n2 : Nat}
    (h1 : powR a (n1 + 1) < r ∧ r ≤ powR a n1)
    (h2 : powR a (n2 + 1) < r ∧ r ≤ powR a n2) : n1 = n2 := by
  by_cases hlt : n1 < n2
  · have hle : n1 + 1 ≤ n2 := hlt
    have hpow := powR_antitone ha0 ha1 hle
    exact absurd (f_lt_of_lt_of_le h1.1 (f_le_trans h2.2 hpow)) (f_not_lt_of_le (f_le_refl _))
  · by_cases hgt : n2 < n1
    · have hle : n2 + 1 ≤ n1 := hgt
      have hpow := powR_antitone ha0 ha1 hle
      exact absurd (f_lt_of_lt_of_le h2.1 (f_le_trans h1.2 hpow)) (f_not_lt_of_le (f_le_refl _))
    · exact Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt)

noncomputable def shellIdx (a r : R) : Nat :=
  @dite _ (0 < a ∧ a < 1 ∧ 0 < r ∧ r ≤ 1) (Classical.propDecidable _)
    (fun h => Classical.choose (exists_shell h.1 h.2.1 h.2.2.1 h.2.2.2))
    (fun _ => 0)

theorem shellIdx_spec {a r : R} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    powR a (shellIdx a r + 1) < r ∧ r ≤ powR a (shellIdx a r) := by
  unfold shellIdx
  have h : 0 < a ∧ a < 1 ∧ 0 < r ∧ r ≤ 1 := ⟨ha0, ha1, hr0, hr1⟩
  rw [dite_eq_left h]
  exact Classical.choose_spec (exists_shell ha0 ha1 hr0 hr1)

theorem shellIdx_eq_of {a r : R} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {n : Nat} (h1 : powR a (n + 1) < r) (h2 : r ≤ powR a n) : shellIdx a r = n :=
  shell_unique ha0 ha1 (shellIdx_spec ha0 ha1 hr0 hr1) ⟨h1, h2⟩

noncomputable def phiShell (a b : R) (n : Nat) (r : R) : R :=
  powR b (n + 1) + ((r - powR a (n + 1)) / (powR a n - powR a (n + 1))) * (powR b n - powR b (n + 1))

noncomputable def phi (a b r : R) : R :=
  if Classical.propDecidable (r ≤ 0) |>.decide then 0
  else phiShell a b (shellIdx a r) r

theorem phi_zero (a b : R) : phi a b 0 = 0 := by
  unfold phi; simp [f_le_refl]

theorem phi_of_pos {a b r : R} (hr0 : 0 < r) : phi a b r = phiShell a b (shellIdx a r) r := by
  unfold phi
  have hn : ¬ r ≤ 0 := f_not_le_of_lt hr0
  simp [hn]

theorem phiShell_bounds {a b r : R} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (n : Nat) (hlo : powR a (n + 1) < r) (hhi : r ≤ powR a n) :
    powR b (n + 1) < phiShell a b n r ∧ phiShell a b n r ≤ powR b n := by
  unfold phiShell
  have hda : 0 < powR a n - powR a (n + 1) := f_sub_pos.mpr (powR_succ_lt ha0 ha1 n)
  have hdb : 0 < powR b n - powR b (n + 1) := f_sub_pos.mpr (powR_succ_lt hb0 hb1 n)
  have hnum_pos : 0 < r - powR a (n + 1) := f_sub_pos.mpr hlo
  have hnum_le : r - powR a (n + 1) ≤ powR a n - powR a (n + 1) :=
    f_add_le_add_right hhi (-powR a (n + 1))
  have hfrac_pos : 0 < (r - powR a (n + 1)) / (powR a n - powR a (n + 1)) :=
    f_div_pos hnum_pos hda
  have hfrac_le : (r - powR a (n + 1)) / (powR a n - powR a (n + 1)) ≤ 1 := by
    have h1 := f_mul_le_mul_of_nonneg_right hnum_le (f_le_of_lt (f_inv_pos hda))
    rwa [f_mul_inv_cancel (f_ne_of_gt hda)] at h1
  constructor
  · have hterm := f_mul_pos hfrac_pos hdb
    simpa [f_add_zero] using f_add_lt_add_left hterm (powR b (n + 1))
  · have hterm := f_mul_le_mul_of_nonneg_right hfrac_le (f_le_of_lt hdb)
    rw [f_one_mul] at hterm
    have hsum := f_add_le_add_left hterm (powR b (n + 1))
    rw [f_add_comm (powR b (n + 1)) (powR b n - powR b (n + 1)), f_sub_add_cancel] at hsum
    exact hsum

theorem phi_pos {a b r : R} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : 0 < phi a b r := by
  rw [phi_of_pos hr0]
  have hs := shellIdx_spec ha0 ha1 hr0 hr1
  have hb := phiShell_bounds ha0 ha1 hb0 hb1 (shellIdx a r) hs.1 hs.2
  exact f_lt_trans (powR_pos hb0 _) hb.1

theorem phi_le_one {a b r : R} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : phi a b r ≤ 1 := by
  by_cases h0 : r ≤ 0
  · have heq := f_le_antisymm h0 hr0
    rw [heq, phi_zero]; exact f_zero_le_one
  · have hpos := f_lt_of_not_le h0
    rw [phi_of_pos hpos]
    have hs := shellIdx_spec ha0 ha1 hpos hr1
    have hb := phiShell_bounds ha0 ha1 hb0 hb1 (shellIdx a r) hs.1 hs.2
    exact f_le_trans hb.2 (powR_le_one hb0 (f_le_of_lt hb1) _)

theorem phi_nonneg {a b r : R} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ phi a b r := by
  by_cases h0 : r ≤ 0
  · have heq := f_le_antisymm h0 hr0
    rw [heq, phi_zero]; exact f_le_refl 0
  · exact f_le_of_lt (phi_pos ha0 ha1 hb0 hb1 (f_lt_of_not_le h0) hr1)

theorem phi_scale {a b r : R} (ha0 : 0 < a) (ha1 : a < 1) (_hb0 : 0 < b) (_hb1 : b < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : phi a b (a * r) = b * phi a b r := by
  by_cases h0 : r ≤ 0
  · have heq := f_le_antisymm h0 hr0
    rw [heq, f_mul_zero, phi_zero, f_mul_zero]
  · have hpos := f_lt_of_not_le h0
    have har_pos : 0 < a * r := f_mul_pos ha0 hpos
    have har_le1 : a * r ≤ 1 := by
      have h1 := f_mul_le_mul_of_nonneg_left hr1 (f_le_of_lt ha0)
      rw [f_mul_one] at h1
      exact f_le_trans h1 (f_le_of_lt ha1)
    rw [phi_of_pos har_pos, phi_of_pos hpos]
    let n := shellIdx a r
    have hs : powR a (n + 1) < r ∧ r ≤ powR a n := shellIdx_spec ha0 ha1 hpos hr1
    have hidx : shellIdx a (a * r) = n + 1 := by
      refine shellIdx_eq_of ha0 ha1 har_pos har_le1 ?_ ?_
      · change powR a (n + 1) * a < a * r
        rw [f_mul_comm a r]; exact f_mul_lt_mul_of_pos_right hs.1 ha0
      · change a * r ≤ powR a n * a
        rw [f_mul_comm a r]; exact f_mul_le_mul_of_nonneg_right hs.2 (f_le_of_lt ha0)
    rw [hidx]
    unfold phiShell
    have hda : powR a n - powR a (n + 1) ≠ 0 := f_ne_of_gt (f_sub_pos.mpr (powR_succ_lt ha0 ha1 n))
    have ha_ne : a ≠ 0 := f_ne_of_gt ha0
    have hratio : (a * r - powR a (n + 2)) / (powR a (n + 1) - powR a (n + 2)) =
                  (r - powR a (n + 1)) / (powR a n - powR a (n + 1)) := by
      have hnum : a * r - powR a (n + 2) = (r - powR a (n + 1)) * a := by
        change a * r - powR a (n + 1) * a = (r - powR a (n + 1)) * a
        rw [f_sub_mul, f_mul_comm a r]
      have hden : powR a (n + 1) - powR a (n + 2) = (powR a n - powR a (n + 1)) * a := by
        change powR a n * a - powR a (n + 1) * a = (powR a n - powR a (n + 1)) * a
        rw [f_sub_mul]
      have hden_ne : (powR a n - powR a (n + 1)) * a ≠ 0 :=
        f_ne_of_gt (f_mul_pos (f_sub_pos.mpr (powR_succ_lt ha0 ha1 n)) ha0)
      rw [hnum, hden]
      have heq : ((r - powR a (n + 1)) * a / ((powR a n - powR a (n + 1)) * a)) * ((powR a n - powR a (n + 1)) * a) =
                 ((r - powR a (n + 1)) / (powR a n - powR a (n + 1))) * ((powR a n - powR a (n + 1)) * a) := by
        rw [f_div_mul_cancel _ hden_ne, ← f_mul_assoc, f_div_mul_cancel _ hda]
      have hcancel := congrArg (fun z => z * F.inv ((powR a n - powR a (n + 1)) * a)) heq
      rw [f_mul_assoc _ ((powR a n - powR a (n + 1)) * a), f_mul_assoc _ ((powR a n - powR a (n + 1)) * a),
          f_mul_inv_cancel hden_ne, f_mul_one, f_mul_one] at hcancel
      exact hcancel
    rw [hratio]
    have hb1_eq : powR b (n + 2) = b * powR b (n + 1) := by
      change powR b (n + 1) * b = b * powR b (n + 1); exact f_mul_comm _ _
    have hb2_eq : powR b (n + 1) - powR b (n + 2) = b * (powR b n - powR b (n + 1)) := by
      change powR b n * b - powR b (n + 1) * b = b * (powR b n - powR b (n + 1))
      rw [← f_sub_mul, f_mul_comm]
    change powR b (n + 2) + ((r - powR a (n + 1)) / (powR a n - powR a (n + 1))) * (powR b (n + 1) - powR b (n + 2)) =
           b * (powR b (n + 1) + ((r - powR a (n + 1)) / (powR a n - powR a (n + 1))) * (powR b n - powR b (n + 1)))
    rw [hb2_eq, hb1_eq, f_left_distrib]
    congr 1
    rw [← f_mul_assoc, f_mul_comm _ b, f_mul_assoc]

theorem phi_inv {a b r : R} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : phi b a (phi a b r) = r := by
  by_cases h0 : r ≤ 0
  · have heq := f_le_antisymm h0 hr0
    rw [heq, phi_zero, phi_zero]
  · have hpos := f_lt_of_not_le h0
    have hy_pos : 0 < phi a b r := phi_pos ha0 ha1 hb0 hb1 hpos hr1
    have hy_le1 : phi a b r ≤ 1 := phi_le_one ha0 ha1 hb0 hb1 hr0 hr1
    rw [phi_of_pos hy_pos]
    let n := shellIdx a r
    have hs : powR a (n + 1) < r ∧ r ≤ powR a n := shellIdx_spec ha0 ha1 hpos hr1
    have hy_eq : phi a b r = phiShell a b n r := phi_of_pos hpos
    have hy_bnds : powR b (n + 1) < phi a b r ∧ phi a b r ≤ powR b n := by
      rw [hy_eq]; exact phiShell_bounds ha0 ha1 hb0 hb1 n hs.1 hs.2
    have hidx : shellIdx b (phi a b r) = n :=
      shellIdx_eq_of hb0 hb1 hy_pos hy_le1 hy_bnds.1 hy_bnds.2
    rw [hidx, hy_eq]
    unfold phiShell
    have hda : powR a n - powR a (n + 1) ≠ 0 := f_ne_of_gt (f_sub_pos.mpr (powR_succ_lt ha0 ha1 n))
    have hdb : powR b n - powR b (n + 1) ≠ 0 := f_ne_of_gt (f_sub_pos.mpr (powR_succ_lt hb0 hb1 n))
    rw [f_add_comm (powR b (n + 1)), f_add_sub_cancel, f_mul_div_cancel _ hdb,
        f_div_mul_cancel _ hda, f_add_comm (powR a (n + 1)), f_sub_add_cancel]

/-! Continuity of phi -/

theorem phiShell_eq_left {a b : R} (n : Nat) :
    phiShell a b n (powR a (n + 1)) = powR b (n + 1) := by
  unfold phiShell
  rw [f_sub_self, f_div_eq, f_zero_mul, f_zero_mul, f_add_zero]

theorem phiShell_eq_right {a b : R} (ha0 : 0 < a) (ha1 : a < 1) (n : Nat) :
    phiShell a b n (powR a n) = powR b n := by
  unfold phiShell
  have hda : powR a n - powR a (n + 1) ≠ 0 := f_ne_of_gt (f_sub_pos.mpr (powR_succ_lt ha0 ha1 n))
  rw [f_div_self hda, f_one_mul, f_add_comm (powR b (n + 1)), f_sub_add_cancel]

theorem phiShell_sub {a b : R} (n : Nat) (r1 r2 : R) :
    phiShell a b n r1 - phiShell a b n r2 =
      ((r1 - r2) / (powR a n - powR a (n + 1))) * (powR b n - powR b (n + 1)) := by
  unfold phiShell
  let c := powR b (n + 1)
  let da := powR a n - powR a (n + 1)
  let db := powR b n - powR b (n + 1)
  let t1 := ((r1 - powR a (n + 1)) / da) * db
  let t2 := ((r2 - powR a (n + 1)) / da) * db
  change (c + t1) - (c + t2) = ((r1 - r2) / da) * db
  have hc : (c + t1) - (c + t2) = t1 - t2 := by
    rw [f_sub_eq, f_sub_eq, f_neg_add]
    calc (c + t1) + (-c + -t2)
        = c + (t1 + (-c + -t2)) := f_add_assoc _ _ _
      _ = c + ((-c + t1) + -t2) := by rw [← f_add_assoc t1, f_add_comm t1 (-c)]
      _ = c + (-c + (t1 + -t2)) := by rw [f_add_assoc]
      _ = (c + -c) + (t1 + -t2) := (f_add_assoc _ _ _).symm
      _ = t1 + -t2 := by rw [f_add_right_neg, f_zero_add]
  rw [hc]
  dsimp [t1, t2]
  rw [← f_sub_mul, f_div_eq, f_div_eq, ← f_sub_mul, f_div_eq]
  congr 2
  rw [f_sub_eq, f_sub_eq, f_sub_eq, f_neg_add, f_neg_neg]
  calc (r1 + -powR a (n + 1)) + (-r2 + powR a (n + 1))
      = r1 + (-powR a (n + 1) + (-r2 + powR a (n + 1))) := f_add_assoc _ _ _
    _ = r1 + ((-r2 + -powR a (n + 1)) + powR a (n + 1)) := by
          rw [← f_add_assoc (-powR a (n + 1)), f_add_comm (-powR a (n + 1)) (-r2)]
    _ = r1 + (-r2 + (-powR a (n + 1) + powR a (n + 1))) := by rw [f_add_assoc]
    _ = r1 + -r2 := by rw [f_add_left_neg, f_add_zero]

theorem phi_continuous_at_zero {a b : R} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (eps : R) (heps : 0 < eps) :
    ∃ delta : R, 0 < delta ∧ ∀ r : R, 0 ≤ r → r ≤ 1 → r < delta → phi a b r < eps := by
  obtain ⟨N, hN⟩ := exists_powR_lt hb0 hb1 heps
  refine ⟨powR a N, powR_pos ha0 N, fun r hr0 hr1 hlt => ?_⟩
  by_cases h0 : r ≤ 0
  · have heq := f_le_antisymm h0 hr0
    rw [heq, phi_zero]; exact heps
  · have hpos := f_lt_of_not_le h0
    rw [phi_of_pos hpos]
    have hs := shellIdx_spec ha0 ha1 hpos hr1
    have hgeN : N ≤ shellIdx a r := by
      by_cases hltN : shellIdx a r < N
      · have hle : shellIdx a r + 1 ≤ N := hltN
        have hpow := powR_antitone ha0 ha1 hle
        exact absurd (f_lt_trans hlt (f_lt_of_le_of_lt hpow hs.1)) (f_not_lt_of_le (f_le_refl r))
      · exact Nat.le_of_not_lt hltN
    have hb := phiShell_bounds ha0 ha1 hb0 hb1 (shellIdx a r) hs.1 hs.2
    exact f_lt_of_le_of_lt (f_le_trans hb.2 (powR_antitone hb0 hb1 hgeN)) hN

theorem phi_continuous_at_pos {a b : R} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (r0 : R) (hr0 : 0 < r0) (hr1 : r0 ≤ 1) (eps : R) (heps : 0 < eps) :
    ∃ delta : R, 0 < delta ∧ ∀ r : R, 0 ≤ r → r ≤ 1 → absR (r - r0) < delta →
      absR (phi a b r - phi a b r0) < eps := by
  let n := shellIdx a r0
  have hs0 : powR a (n + 1) < r0 ∧ r0 ≤ powR a n := shellIdx_spec ha0 ha1 hr0 hr1
  let Kn : R := (powR b n - powR b (n + 1)) / (powR a n - powR a (n + 1))
  have hKn_pos : 0 < Kn := f_div_pos (f_sub_pos.mpr (powR_succ_lt hb0 hb1 n))
                                     (f_sub_pos.mpr (powR_succ_lt ha0 ha1 n))
  by_cases hlt : r0 < powR a n
  · -- Strictly inside (a^{n+1}, a^n)
    let d1 : R := minR (r0 - powR a (n + 1)) (powR a n - r0)
    have hd1 : 0 < d1 := lt_minR (f_sub_pos.mpr hs0.1) (f_sub_pos.mpr hlt)
    let delta : R := minR d1 (eps / Kn)
    have hdelta : 0 < delta := lt_minR hd1 (f_div_pos heps hKn_pos)
    refine ⟨delta, hdelta, fun r _ hr_le1 hdist => ?_⟩
    have hd_d1 : absR (r - r0) < d1 := f_lt_of_lt_of_le hdist (minR_le_left _ _)
    have hd_lo : absR (r - r0) < r0 - powR a (n + 1) := f_lt_of_lt_of_le hd_d1 (minR_le_left _ _)
    have hd_hi : absR (r - r0) < powR a n - r0 := f_lt_of_lt_of_le hd_d1 (minR_le_right _ _)
    have hr_lo : powR a (n + 1) < r := by
      have h1 := (absR_lt.mp hd_lo).1
      -- -(r0 - a^{n+1}) < r - r0  =>  a^{n+1} - r0 < r - r0
      have h2 := f_add_lt_add_right h1 r0
      rw [f_sub_add_cancel] at h2
      have hlhs : -(r0 - powR a (n + 1)) + r0 = powR a (n + 1) := by
        rw [f_sub_eq, f_neg_add, f_neg_neg, f_add_comm (-r0), f_add_assoc, f_add_left_neg, f_add_zero]
      rwa [hlhs] at h2
    have hr_hi : r < powR a n := by
      have h1 := (absR_lt.mp hd_hi).2
      have h2 := f_add_lt_add_right h1 r0
      rwa [f_sub_add_cancel, f_sub_add_cancel] at h2
    have hr_pos : 0 < r := f_lt_trans (powR_pos ha0 _) hr_lo
    have hidx : shellIdx a r = n := shellIdx_eq_of ha0 ha1 hr_pos hr_le1 hr_lo (f_le_of_lt hr_hi)
    rw [phi_of_pos hr_pos, phi_of_pos hr0, hidx]
    change absR (phiShell a b n r - phiShell a b n r0) < eps
    rw [phiShell_sub]
    have hrewrite : ((r - r0) / (powR a n - powR a (n + 1))) * (powR b n - powR b (n + 1)) =
                    (r - r0) * Kn := by
      dsimp [Kn]; rw [f_div_eq, f_div_eq, f_mul_assoc, f_mul_comm (F.inv _) (powR b n - powR b (n + 1))]
    rw [hrewrite, absR_mul, absR_of_nonneg (f_le_of_lt hKn_pos)]
    have hdist_eps : absR (r - r0) < eps / Kn := f_lt_of_lt_of_le hdist (minR_le_right _ _)
    have hmul := f_mul_lt_mul_of_pos_right hdist_eps hKn_pos
    rwa [f_div_mul_cancel _ (f_ne_of_gt hKn_pos)] at hmul
  · -- r0 = a^n (boundary between shells n and n-1)
    have hr0_eq : r0 = powR a n := by
      by_cases heq : r0 = powR a n
      · exact heq
      · exact absurd (f_lt_of_le_of_ne hs0.2 heq) hlt
    have hphi_r0 : phi a b r0 = powR b n := by
      rw [phi_of_pos hr0]
      change phiShell a b n r0 = powR b n
      rw [hr0_eq]
      exact phiShell_eq_right ha0 ha1 n
    have hn_eq : shellIdx a r0 = n := rfl
    clear_value n
    subst hn_eq
    generalize hgen : shellIdx a r0 = n' at hr0_eq hphi_r0 hs0
    cases n' with
    | zero =>
      -- r0 = 1, only r <= 1 = a^0 occurs, so r in (a, 1]
      let K0 : R := (powR b 0 - powR b 1) / (powR a 0 - powR a 1)
      have hK0_pos : 0 < K0 := f_div_pos (f_sub_pos.mpr (powR_succ_lt hb0 hb1 0))
                                         (f_sub_pos.mpr (powR_succ_lt ha0 ha1 0))
      let d1 : R := powR a 0 - powR a 1
      have hd1 : 0 < d1 := f_sub_pos.mpr (powR_succ_lt ha0 ha1 0)
      let delta : R := minR d1 (eps / K0)
      have hdelta : 0 < delta := lt_minR hd1 (f_div_pos heps hK0_pos)
      refine ⟨delta, hdelta, fun r _ hr_le1 hdist => ?_⟩
      have hd_d1 : absR (r - r0) < d1 := f_lt_of_lt_of_le hdist (minR_le_left _ _)
      have hr_lo : powR a 1 < r := by
        have h1 := (absR_lt.mp hd_d1).1
        have h2 := f_add_lt_add_right h1 r0
        rw [f_sub_add_cancel, hr0_eq] at h2
        have hlhs : -(powR a 0 - powR a 1) + powR a 0 = powR a 1 := by
          rw [f_sub_eq, f_neg_add, f_neg_neg, f_add_comm (-powR a 0), f_add_assoc, f_add_left_neg, f_add_zero]
        exact hlhs ▸ h2
      have hr_pos : 0 < r := f_lt_trans (powR_pos ha0 1) hr_lo
      have hidx : shellIdx a r = 0 := shellIdx_eq_of ha0 ha1 hr_pos hr_le1 hr_lo hr_le1
      rw [phi_of_pos hr_pos, hidx, hphi_r0, ← phiShell_eq_right ha0 ha1 0, ← hr0_eq]
      rw [phiShell_sub]
      have hrewrite : ((r - r0) / (powR a 0 - powR a 1)) * (powR b 0 - powR b 1) = (r - r0) * K0 := by
        dsimp [K0]; rw [f_div_eq, f_div_eq, f_mul_assoc, f_mul_comm (F.inv _) (powR b 0 - powR b 1)]
      rw [hrewrite, absR_mul, absR_of_nonneg (f_le_of_lt hK0_pos)]
      have hdist_eps : absR (r - r0) < eps / K0 := f_lt_of_lt_of_le hdist (minR_le_right _ _)
      have hmul := f_mul_lt_mul_of_pos_right hdist_eps hK0_pos
      rwa [f_div_mul_cancel _ (f_ne_of_gt hK0_pos)] at hmul
    | succ m =>
      -- r0 = a^{m+1}, neighborhood lies in (a^{m+2}, a^m]
      let K1 : R := (powR b (m + 1) - powR b (m + 2)) / (powR a (m + 1) - powR a (m + 2))
      have hK1_pos : 0 < K1 := f_div_pos (f_sub_pos.mpr (powR_succ_lt hb0 hb1 (m + 1)))
                                         (f_sub_pos.mpr (powR_succ_lt ha0 ha1 (m + 1)))
      let Km : R := (powR b m - powR b (m + 1)) / (powR a m - powR a (m + 1))
      have hKm_pos : 0 < Km := f_div_pos (f_sub_pos.mpr (powR_succ_lt hb0 hb1 m))
                                         (f_sub_pos.mpr (powR_succ_lt ha0 ha1 m))
      let L : R := maxR K1 Km
      have hL_pos : 0 < L := f_lt_of_lt_of_le hK1_pos (maxR_le_left K1 Km)
      let d1 : R := minR (powR a (m + 1) - powR a (m + 2)) (powR a m - powR a (m + 1))
      have hd1 : 0 < d1 := lt_minR (f_sub_pos.mpr (powR_succ_lt ha0 ha1 (m + 1)))
                                   (f_sub_pos.mpr (powR_succ_lt ha0 ha1 m))
      let delta : R := minR d1 (eps / L)
      have hdelta : 0 < delta := lt_minR hd1 (f_div_pos heps hL_pos)
      refine ⟨delta, hdelta, fun r _ hr_le1 hdist => ?_⟩
      have hd_d1 : absR (r - r0) < d1 := f_lt_of_lt_of_le hdist (minR_le_left _ _)
      have hd_lo : absR (r - r0) < powR a (m + 1) - powR a (m + 2) := f_lt_of_lt_of_le hd_d1 (minR_le_left _ _)
      have hd_hi : absR (r - r0) < powR a m - powR a (m + 1) := f_lt_of_lt_of_le hd_d1 (minR_le_right _ _)
      have hr_lo : powR a (m + 2) < r := by
        have h1 := (absR_lt.mp hd_lo).1
        have h2 := f_add_lt_add_right h1 r0
        rw [f_sub_add_cancel, hr0_eq] at h2
        have hlhs : -(powR a (m + 1) - powR a (m + 2)) + powR a (m + 1) = powR a (m + 2) := by
          rw [f_sub_eq, f_neg_add, f_neg_neg, f_add_comm (-powR a (m + 1)), f_add_assoc, f_add_left_neg, f_add_zero]
        exact hlhs ▸ h2
      have hr_hi : r < powR a m := by
        have h1 := (absR_lt.mp hd_hi).2
        have h2 := f_add_lt_add_right h1 r0
        rw [f_sub_add_cancel, hr0_eq, f_sub_add_cancel] at h2
        exact h2
      have hr_pos : 0 < r := f_lt_trans (powR_pos ha0 _) hr_lo
      have hdist_eps : absR (r - r0) < eps / L := f_lt_of_lt_of_le hdist (minR_le_right _ _)
      have hLmul : absR (r - r0) * L < eps := by
        have h := f_mul_lt_mul_of_pos_right hdist_eps hL_pos
        rwa [f_div_mul_cancel _ (f_ne_of_gt hL_pos)] at h
      cases f_le_total r (powR a (m + 1)) with
      | inl hr_le =>
        have hidx : shellIdx a r = m + 1 := shellIdx_eq_of ha0 ha1 hr_pos hr_le1 hr_lo hr_le
        rw [phi_of_pos hr_pos, hidx, hphi_r0, ← phiShell_eq_right ha0 ha1 (m + 1), ← hr0_eq]
        rw [phiShell_sub]
        have hrewrite : ((r - r0) / (powR a (m + 1) - powR a (m + 2))) * (powR b (m + 1) - powR b (m + 2)) =
                        (r - r0) * K1 := by
          dsimp [K1]; rw [f_div_eq, f_div_eq, f_mul_assoc, f_mul_comm (F.inv _) (powR b (m + 1) - powR b (m + 2))]
        rw [hrewrite, absR_mul, absR_of_nonneg (f_le_of_lt hK1_pos)]
        exact f_lt_of_le_of_lt (f_mul_le_mul_of_nonneg_left (maxR_le_left K1 Km) (absR_nonneg (r - r0))) hLmul
      | inr hr_ge =>
        by_cases heq : r = powR a (m + 1)
        · rw [heq, ← hr0_eq, f_sub_self, absR_zero]; exact heps
        · have hr_gt : powR a (m + 1) < r := f_lt_of_le_of_ne hr_ge (fun h => heq h.symm)
          have hidx : shellIdx a r = m := shellIdx_eq_of ha0 ha1 hr_pos hr_le1 hr_gt (f_le_of_lt hr_hi)
          rw [phi_of_pos hr_pos, hidx, hphi_r0, ← phiShell_eq_left (a := a) (b := b) m, ← hr0_eq]
          rw [phiShell_sub]
          have hrewrite : ((r - r0) / (powR a m - powR a (m + 1))) * (powR b m - powR b (m + 1)) =
                          (r - r0) * Km := by
            dsimp [Km]; rw [f_div_eq, f_div_eq, f_mul_assoc, f_mul_comm (F.inv _) (powR b m - powR b (m + 1))]
          rw [hrewrite, absR_mul, absR_of_nonneg (f_le_of_lt hKm_pos)]
          exact f_lt_of_le_of_lt (f_mul_le_mul_of_nonneg_left (maxR_le_right K1 Km) (absR_nonneg (r - r0))) hLmul

/-! The explicit radial homeomorphism on S^{m-1} -/

noncomputable def radialMap {m : Nat} (hm : 2 ≤ m) (a b : R)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (x : Simplex m R) : Simplex m R where
  coord := fun k =>
    let r := 1 - x.coord ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩
    if k.val = 0 then 1 - phi a b r
    else if Classical.propDecidable (r ≤ 0) |>.decide then 0
    else (phi a b r / r) * x.coord k
  nonneg := fun k => by
    have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 2) hm
    let r := 1 - x.coord ⟨0, hm0⟩
    have hr0 : 0 ≤ r := f_sub_nonneg.mpr (x.coord_le_one ⟨0, hm0⟩)
    have hr1 : r ≤ 1 := by
      have h := f_add_le_add_left (f_neg_le_neg (x.nonneg ⟨0, hm0⟩)) (1 : R)
      rwa [f_neg_zero, f_add_zero] at h
    dsimp only
    split
    · exact f_sub_nonneg.mpr (phi_le_one ha0 ha1 hb0 hb1 hr0 hr1)
    · split
      · exact f_le_refl 0
      · rename_i hnot
        have hrpos : 0 < r := f_lt_of_not_le (by simpa using hnot)
        exact f_mul_nonneg (f_div_nonneg (phi_nonneg ha0 ha1 hb0 hb1 hr0 hr1) hrpos) (x.nonneg k)
  sum_eq_one := by
    have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 2) hm
    let r := 1 - x.coord ⟨0, hm0⟩
    have hr0 : 0 ≤ r := f_sub_nonneg.mpr (x.coord_le_one ⟨0, hm0⟩)
    have hr1 : r ≤ 1 := by
      have h := f_add_le_add_left (f_neg_le_neg (x.nonneg ⟨0, hm0⟩)) (1 : R)
      rwa [f_neg_zero, f_add_zero] at h
    rw [finSum_split_zero hm0]
    simp only [↓reduceIte]
    by_cases h0 : r ≤ 0
    · have heq : r = 0 := f_le_antisymm h0 hr0
      have hphi0 : phi a b r = 0 := by rw [heq, phi_zero]
      have hsum0 : finSum (fun i : Fin m => if i.val = 0 then (0 : R) else
          if i.val = 0 then 1 - phi a b r
          else if (Classical.propDecidable (r ≤ 0)).decide = true then 0
          else phi a b r / r * x.coord i) = 0 := by
        have hpt : ∀ i : Fin m, (if i.val = 0 then (0 : R) else
            if i.val = 0 then 1 - phi a b r
            else if (Classical.propDecidable (r ≤ 0)).decide = true then 0
            else phi a b r / r * x.coord i) = 0 := fun i => by
          by_cases hi : i.val = 0
          · simp only [hi, ↓reduceIte]
          · simp only [hi, h0, decide_true, ↓reduceIte]
        rw [finSum_congr hpt]
        exact finSum_zero
      rw [hsum0, f_add_zero, hphi0, f_sub_eq, f_neg_zero, f_add_zero]
    · have hrpos : 0 < r := f_lt_of_not_le h0
      have hrest : finSum (fun i : Fin m => if i.val = 0 then (0 : R) else
          if i.val = 0 then 1 - phi a b r
          else if (Classical.propDecidable (r ≤ 0)).decide = true then 0
          else phi a b r / r * x.coord i) =
          (phi a b r / r) * finSum (fun i : Fin m => if i.val = 0 then 0 else x.coord i) := by
        rw [← finSum_mul_left]
        refine finSum_congr (fun i => ?_)
        by_cases hi : i.val = 0
        · simp [hi, f_mul_zero]
        · simp [hi, h0]
      have hsum_rest : finSum (fun i : Fin m => if i.val = 0 then (0 : R) else x.coord i) = r := by
        have hsplit := finSum_split_zero hm0 x.coord
        rw [x.sum_eq_one] at hsplit
        have h1 : (x.coord ⟨0, hm0⟩ + finSum (fun i : Fin m => if i.val = 0 then 0 else x.coord i)) -
                  x.coord ⟨0, hm0⟩ = 1 - x.coord ⟨0, hm0⟩ :=
          congrArg (fun z => z - x.coord ⟨0, hm0⟩) hsplit.symm
        rw [f_add_comm, f_add_sub_cancel] at h1
        exact h1
      rw [hrest, hsum_rest, f_div_mul_cancel _ (f_ne_of_gt hrpos), f_sub_add_cancel]

theorem radialMap_inv {m : Nat} (hm : 2 ≤ m) (a b : R)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (x : Simplex m R) :
    radialMap hm b a hb0 hb1 ha0 ha1 (radialMap hm a b ha0 ha1 hb0 hb1 x) = x := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 2) hm
  let r := 1 - x.coord ⟨0, hm0⟩
  have hr0 : 0 ≤ r := f_sub_nonneg.mpr (x.coord_le_one ⟨0, hm0⟩)
  have hr1 : r ≤ 1 := by
    have h := f_add_le_add_left (f_neg_le_neg (x.nonneg ⟨0, hm0⟩)) (1 : R)
    rwa [f_neg_zero, f_add_zero] at h
  have hr'_eq : 1 - (radialMap hm a b ha0 ha1 hb0 hb1 x).coord ⟨0, hm0⟩ = phi a b r := by
    change 1 - (1 - phi a b r) = phi a b r
    rw [f_sub_eq, f_sub_eq, f_neg_add, f_neg_neg, ← f_add_assoc, f_add_right_neg, f_zero_add]
  apply Simplex.ext; intro k
  change (if k.val = 0 then 1 - phi b a (1 - (radialMap hm a b ha0 ha1 hb0 hb1 x).coord ⟨0, hm0⟩)
    else if (Classical.propDecidable (1 - (radialMap hm a b ha0 ha1 hb0 hb1 x).coord ⟨0, hm0⟩ ≤ 0)).decide = true then 0
    else phi b a (1 - (radialMap hm a b ha0 ha1 hb0 hb1 x).coord ⟨0, hm0⟩) /
         (1 - (radialMap hm a b ha0 ha1 hb0 hb1 x).coord ⟨0, hm0⟩) *
         (radialMap hm a b ha0 ha1 hb0 hb1 x).coord k) = x.coord k
  rw [hr'_eq, phi_inv ha0 ha1 hb0 hb1 hr0 hr1]
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte]
    have hk0 : k = ⟨0, hm0⟩ := Fin.ext hk
    rw [hk0]
    change 1 - (1 - x.coord ⟨0, hm0⟩) = x.coord ⟨0, hm0⟩
    rw [f_sub_eq, f_sub_eq, f_neg_add, f_neg_neg, ← f_add_assoc, f_add_right_neg, f_zero_add]
  · simp only [hk, ↓reduceIte]
    by_cases h0 : r ≤ 0
    · have heq : r = 0 := f_le_antisymm h0 hr0
      have hphi0 : phi a b r = 0 := by rw [heq, phi_zero]
      simp only [hphi0, f_le_refl, decide_true, ↓reduceIte]
      have hxk_le : x.coord k ≤ r := x.coord_le_one_sub_zero hm0 k hk
      rw [heq] at hxk_le
      exact (f_le_antisymm hxk_le (x.nonneg k)).symm
    · have hrpos : 0 < r := f_lt_of_not_le h0
      have hphipos : 0 < phi a b r := phi_pos ha0 ha1 hb0 hb1 hrpos hr1
      have hnphi : ¬ phi a b r ≤ 0 := f_not_le_of_lt hphipos
      simp only [hnphi, decide_false, Bool.false_eq_true, ↓reduceIte]
      change (r / phi a b r) * (if k.val = 0 then 1 - phi a b r
        else if (Classical.propDecidable (r ≤ 0)).decide = true then 0
        else (phi a b r / r) * x.coord k) = x.coord k
      simp only [hk, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [← f_mul_assoc]
      have hprod : (r / phi a b r) * (phi a b r / r) = 1 := by
        rw [f_div_eq, f_div_eq, f_mul_assoc, ← f_mul_assoc (F.inv (phi a b r)),
            f_inv_mul_cancel (f_ne_of_gt hphipos), f_one_mul, f_mul_inv_cancel (f_ne_of_gt hrpos)]
      rw [hprod, f_one_mul]

theorem radialMap_continuous {m : Nat} (hm : 2 ≤ m) (a b : R)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ContinuousOnSimplex (radialMap (R := R) hm a b ha0 ha1 hb0 hb1) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 2) hm
  let e0 : Fin m := ⟨0, hm0⟩
  intro x eps heps
  let rx := 1 - x.coord e0
  have hrx0 : 0 ≤ rx := f_sub_nonneg.mpr (x.coord_le_one e0)
  have hrx1 : rx ≤ 1 := by
    have h := f_add_le_add_left (f_neg_le_neg (x.nonneg e0)) (1 : R)
    rwa [f_neg_zero, f_add_zero] at h
  by_cases hx0 : rx ≤ 0
  · -- x = e0
    have hrx_eq : rx = 0 := f_le_antisymm hx0 hrx0
    obtain ⟨delta, hdelta, hphi_small⟩ := phi_continuous_at_zero ha0 ha1 hb0 hb1 eps heps
    refine ⟨delta, hdelta, fun y hy k => ?_⟩
    let ry := 1 - y.coord e0
    have hry0 : 0 ≤ ry := f_sub_nonneg.mpr (y.coord_le_one e0)
    have hry1 : ry ≤ 1 := by
      have h := f_add_le_add_left (f_neg_le_neg (y.nonneg e0)) (1 : R)
      rwa [f_neg_zero, f_add_zero] at h
    have hry_lt : ry < delta := by
      have hx_e0 : x.coord e0 = 1 := by
        have h := f_sub_eq_zero.mp hrx_eq
        exact h.symm
      have hdiff : absR (y.coord e0 - 1) < delta := by rw [← hx_e0]; exact hy e0
      rw [absR_sub_comm] at hdiff
      rwa [absR_of_nonneg hry0] at hdiff
    have hphiy_lt : phi a b ry < eps := hphi_small ry hry0 hry1 hry_lt
    have hphiy_nn : 0 ≤ phi a b ry := phi_nonneg ha0 ha1 hb0 hb1 hry0 hry1
    by_cases hk : k.val = 0
    · change absR ((if k.val = 0 then 1 - phi a b ry else _) -
                   (if k.val = 0 then 1 - phi a b rx else _)) < eps
      simp only [hk, ↓reduceIte, hrx_eq, phi_zero]
      have hsimp : (1 - phi a b ry) - (1 - 0) = -phi a b ry := by
        rw [f_sub_eq, f_sub_eq, f_sub_eq, f_neg_zero, f_add_zero, f_add_comm 1 (-phi a b ry),
            f_add_assoc, f_add_right_neg, f_add_zero]
      rw [hsimp, absR_neg, absR_of_nonneg hphiy_nn]
      exact hphiy_lt
    · change absR ((if k.val = 0 then 1 - phi a b ry
                    else if (Classical.propDecidable (ry ≤ 0)).decide = true then 0
                    else (phi a b ry / ry) * y.coord k) -
                   (if k.val = 0 then 1 - phi a b rx
                    else if (Classical.propDecidable (rx ≤ 0)).decide = true then 0
                    else (phi a b rx / rx) * x.coord k)) < eps
      simp only [hk, hx0, decide_true, ↓reduceIte]
      rw [f_sub_eq, f_neg_zero, f_add_zero]
      by_cases hy0 : ry ≤ 0
      · simp only [hy0, decide_true, ↓reduceIte, absR_zero]; exact heps
      · simp only [hy0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hrypos : 0 < ry := f_lt_of_not_le hy0
        have hnn : 0 ≤ (phi a b ry / ry) * y.coord k :=
          f_mul_nonneg (f_div_nonneg hphiy_nn hrypos) (y.nonneg k)
        rw [absR_of_nonneg hnn]
        have hyk_le : y.coord k ≤ ry := y.coord_le_one_sub_zero hm0 k hk
        have hle := f_mul_le_mul_of_nonneg_left hyk_le (f_div_nonneg hphiy_nn hrypos)
        rw [f_div_mul_cancel _ (f_ne_of_gt hrypos)] at hle
        exact f_lt_of_le_of_lt hle hphiy_lt
  · -- rx > 0
    have hrxpos : 0 < rx := f_lt_of_not_le hx0
    have he3 : 0 < eps * half * half := f_mul_pos (f_mul_pos heps f_half_pos) f_half_pos
    -- Bound for phi(ry) - phi(rx): want |phi(ry) - phi(rx)| < min(eps, (eps * half) * (rx * half))
    let r2 : R := rx * half
    have hr2_pos : 0 < r2 := f_mul_pos hrxpos f_half_pos
    let e_phi : R := minR eps ((eps * half * half) * r2)
    have he_phi : 0 < e_phi := lt_minR heps (f_mul_pos he3 hr2_pos)
    obtain ⟨d_phi, hd_phi, hphi_cont⟩ := phi_continuous_at_pos ha0 ha1 hb0 hb1 rx hrxpos hrx1 e_phi he_phi
    -- Also need: |y_k - x_k| < (eps * half) * rx / (phi(rx) + 1)
    -- and |ry - rx| < (eps * half * half) * r2 * rx / (phi(rx) + 1)
    let M : R := phi a b rx + 1
    have hM_pos : 0 < M := f_lt_of_le_of_lt (phi_nonneg ha0 ha1 hb0 hb1 hrx0 hrx1)
      (by simpa [f_add_zero] using f_add_lt_add_left f_zero_lt_one (phi a b rx))
    let d_r : R := minR r2 ((eps * half * half) * (r2 * rx) / M)
    have hd_r : 0 < d_r := lt_minR hr2_pos (f_div_pos (f_mul_pos he3 (f_mul_pos hr2_pos hrxpos)) hM_pos)
    let d_x : R := (eps * half) * rx / M
    have hd_x : 0 < d_x := f_div_pos (f_mul_pos (f_mul_pos heps f_half_pos) hrxpos) hM_pos
    let delta : R := minR d_phi (minR d_r d_x)
    have hdelta : 0 < delta := lt_minR hd_phi (lt_minR hd_r hd_x)
    refine ⟨delta, hdelta, fun y hy k => ?_⟩
    let ry := 1 - y.coord e0
    have hry0 : 0 ≤ ry := f_sub_nonneg.mpr (y.coord_le_one e0)
    have hry1 : ry ≤ 1 := by
      have h := f_add_le_add_left (f_neg_le_neg (y.nonneg e0)) (1 : R)
      rwa [f_neg_zero, f_add_zero] at h
    have hry_diff : absR (ry - rx) = absR (y.coord e0 - x.coord e0) := by
      have h : ry - rx = -(y.coord e0 - x.coord e0) := by
        dsimp [ry, rx]
        rw [f_sub_eq, f_sub_eq, f_sub_eq, f_sub_eq, f_neg_add, f_neg_neg, f_neg_add, f_neg_neg]
        calc (1 + -y.coord e0) + (-1 + x.coord e0)
            = 1 + (-y.coord e0 + (-1 + x.coord e0)) := f_add_assoc _ _ _
          _ = 1 + ((-1 + -y.coord e0) + x.coord e0) := by
                rw [← f_add_assoc (-y.coord e0), f_add_comm (-y.coord e0) (-1)]
          _ = 1 + (-1 + (-y.coord e0 + x.coord e0)) := by rw [f_add_assoc]
          _ = (1 + -1) + (-y.coord e0 + x.coord e0) := (f_add_assoc _ _ _).symm
          _ = -y.coord e0 + x.coord e0 := by rw [f_add_right_neg, f_zero_add]
      rw [h, absR_neg]
    have hdist_r : absR (ry - rx) < delta := by rw [hry_diff]; exact hy e0
    have hdist_dphi : absR (ry - rx) < d_phi := f_lt_of_lt_of_le hdist_r (minR_le_left _ _)
    have hdist_dr : absR (ry - rx) < d_r := f_lt_of_lt_of_le (f_lt_of_lt_of_le hdist_r (minR_le_right _ _)) (minR_le_left _ _)
    have hphi_close : absR (phi a b ry - phi a b rx) < e_phi := hphi_cont ry hry0 hry1 hdist_dphi
    by_cases hk : k.val = 0
    · change absR ((if k.val = 0 then 1 - phi a b ry else _) -
                   (if k.val = 0 then 1 - phi a b rx else _)) < eps
      simp only [hk, ↓reduceIte]
      have hdiff0 : (1 - phi a b ry) - (1 - phi a b rx) = -(phi a b ry - phi a b rx) := by
        rw [f_sub_eq, f_sub_eq, f_sub_eq, f_sub_eq, f_neg_add, f_neg_neg, f_neg_add, f_neg_neg]
        calc (1 + -phi a b ry) + (-1 + phi a b rx)
            = 1 + (-phi a b ry + (-1 + phi a b rx)) := f_add_assoc _ _ _
          _ = 1 + ((-1 + -phi a b ry) + phi a b rx) := by
                rw [← f_add_assoc (-phi a b ry), f_add_comm (-phi a b ry) (-1)]
          _ = 1 + (-1 + (-phi a b ry + phi a b rx)) := by rw [f_add_assoc]
          _ = (1 + -1) + (-phi a b ry + phi a b rx) := (f_add_assoc _ _ _).symm
          _ = -phi a b ry + phi a b rx := by rw [f_add_right_neg, f_zero_add]
      rw [hdiff0, absR_neg]
      exact f_lt_of_lt_of_le hphi_close (minR_le_left _ _)
    · have hry_gt_r2 : r2 < ry := by
        have h1 := (absR_lt.mp (f_lt_of_lt_of_le hdist_dr (minR_le_left _ _))).1
        have h2 := f_add_lt_add_right h1 rx
        rw [f_sub_add_cancel] at h2
        have hlhs : -r2 + rx = r2 := by
          dsimp [r2]
          have hrx_split : rx = rx * half + rx * half := by
            rw [← f_left_distrib, f_half_add_half, f_mul_one]
          calc -(rx * half) + rx = -(rx * half) + (rx * half + rx * half) := by rw [← hrx_split]
            _ = (-(rx * half) + rx * half) + rx * half := (f_add_assoc _ _ _).symm
            _ = rx * half := by rw [f_add_left_neg, f_zero_add]
        rwa [hlhs] at h2
      have hrypos : 0 < ry := f_lt_trans hr2_pos hry_gt_r2
      have hny0 : ¬ ry ≤ 0 := f_not_le_of_lt hrypos
      change absR ((if k.val = 0 then 1 - phi a b ry
                    else if (Classical.propDecidable (ry ≤ 0)).decide = true then 0
                    else (phi a b ry / ry) * y.coord k) -
                   (if k.val = 0 then 1 - phi a b rx
                    else if (Classical.propDecidable (rx ≤ 0)).decide = true then 0
                    else (phi a b rx / rx) * x.coord k)) < eps
      simp only [hk, hny0, hx0, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Split: (phi(ry)/ry)*y_k - (phi(rx)/rx)*x_k
      --      = (phi(ry)/ry - phi(rx)/rx) * y_k + (phi(rx)/rx) * (y_k - x_k)
      let py := phi a b ry
      let px := phi a b rx
      have hsplit : (py / ry) * y.coord k - (px / rx) * x.coord k =
                    (py / ry - px / rx) * y.coord k + (px / rx) * (y.coord k - x.coord k) := by
        rw [f_sub_mul, f_mul_sub, f_sub_eq, f_sub_eq, f_sub_eq]
        let A := (py / ry) * y.coord k
        let B := (px / rx) * x.coord k
        let C := (px / rx) * y.coord k
        change A + -B = (A + -C) + (C + -B)
        calc A + -B = (A + 0) + -B := by rw [f_add_zero]
          _ = (A + (-C + C)) + -B := by rw [f_add_left_neg]
          _ = ((A + -C) + C) + -B := by rw [← f_add_assoc A (-C) C]
          _ = (A + -C) + (C + -B) := f_add_assoc _ _ _
      rw [hsplit]
      -- Bound term 2: |(px/rx) * (y_k - x_k)| < eps * half
      have hterm2 : absR ((px / rx) * (y.coord k - x.coord k)) < eps * half := by
        rw [absR_mul, absR_of_nonneg (f_div_nonneg (phi_nonneg ha0 ha1 hb0 hb1 hrx0 hrx1) hrxpos)]
        have hdist_dx : absR (y.coord k - x.coord k) < d_x :=
          f_lt_of_lt_of_le (f_lt_of_lt_of_le (hy k) (minR_le_right _ _)) (minR_le_right _ _)
        have hpx_le_M : px ≤ M := by
          dsimp [px, M]; simpa [f_add_zero] using f_add_le_add_left (f_zero_le_one (R := R)) (phi a b rx)
        have h1 : (px / rx) * absR (y.coord k - x.coord k) ≤ (M / rx) * absR (y.coord k - x.coord k) :=
          f_mul_le_mul_of_nonneg_right
            (f_mul_le_mul_of_nonneg_right hpx_le_M (f_le_of_lt (f_inv_pos hrxpos)))
            (absR_nonneg _)
        have h2 : (M / rx) * absR (y.coord k - x.coord k) < (M / rx) * d_x :=
          f_mul_lt_mul_of_pos_left hdist_dx (f_div_pos hM_pos hrxpos)
        have h3 : (M / rx) * d_x = eps * half := by
          dsimp [d_x]
          rw [f_div_eq, f_div_eq, f_mul_assoc, ← f_mul_assoc (F.inv rx),
              f_mul_comm (F.inv rx) ((eps * half) * rx), f_mul_assoc (eps * half),
              f_mul_inv_cancel (f_ne_of_gt hrxpos), f_mul_one,
              f_mul_comm (eps * half), ← f_mul_assoc, f_mul_inv_cancel (f_ne_of_gt hM_pos), f_one_mul]
        rw [h3] at h2
        exact f_lt_of_le_of_lt h1 h2
      -- Bound term 1: |(py/ry - px/rx) * y_k| <= |py/ry - px/rx| < eps * half
      have hterm1 : absR ((py / ry - px / rx) * y.coord k) < eps * half := by
        rw [absR_mul, absR_of_nonneg (y.nonneg k)]
        have hle_yk : absR (py / ry - px / rx) * y.coord k ≤ absR (py / ry - px / rx) := by
          have := f_mul_le_mul_of_nonneg_left (y.coord_le_one k) (absR_nonneg (py / ry - px / rx))
          rwa [f_mul_one] at this
        -- py/ry - px/rx = (py - px)/ry + px*(rx - ry)/(ry*rx)
        have hfrac_split : py / ry - px / rx = (py - px) / ry + (px * (rx - ry)) / (ry * rx) := by
          have hry_ne : ry ≠ 0 := f_ne_of_gt hrypos
          have hrx_ne : rx ≠ 0 := f_ne_of_gt hrxpos
          have hprod_ne : ry * rx ≠ 0 := f_ne_of_gt (f_mul_pos hrypos hrxpos)
          have hmul : (py / ry - px / rx) * (ry * rx) =
                      ((py - px) / ry + (px * (rx - ry)) / (ry * rx)) * (ry * rx) := by
            rw [f_sub_mul, f_right_distrib, f_div_mul_cancel _ hprod_ne]
            have hL1 : (py / ry) * (ry * rx) = py * rx := by
              rw [← f_mul_assoc, f_div_mul_cancel _ hry_ne]
            have hL2 : (px / rx) * (ry * rx) = px * ry := by
              rw [f_mul_comm ry rx, ← f_mul_assoc, f_div_mul_cancel _ hrx_ne]
            have hR1 : ((py - px) / ry) * (ry * rx) = (py - px) * rx := by
              rw [← f_mul_assoc, f_div_mul_cancel _ hry_ne]
            rw [hL1, hL2, hR1, f_sub_mul]
            rw [f_mul_sub px rx ry]
            let U := py * rx
            let V := px * ry
            let W := px * rx
            have hident : U - V = (U - W) + (W - V) := by
              rw [f_sub_eq, f_sub_eq, f_sub_eq]
              calc U + -V = (U + 0) + -V := by rw [f_add_zero]
                _ = (U + (-W + W)) + -V := by rw [f_add_left_neg]
                _ = ((U + -W) + W) + -V := by rw [← f_add_assoc U (-W) W]
                _ = (U + -W) + (W + -V) := f_add_assoc _ _ _
            exact hident
          have hc := congrArg (fun z => z * F.inv (ry * rx)) hmul
          rw [f_mul_assoc (py / ry - px / rx) (ry * rx),
              f_mul_assoc ((py - px) / ry + px * (rx - ry) / (ry * rx)) (ry * rx),
              f_mul_inv_cancel hprod_ne, f_mul_one, f_mul_one] at hc
          exact hc
        have hq1 : absR ((py - px) / ry) < eps * half * half := by
          rw [f_div_eq, absR_mul, absR_of_nonneg (f_le_of_lt (f_inv_pos hrypos))]
          have hphi_b : absR (py - px) < (eps * half * half) * r2 :=
            f_lt_of_lt_of_le hphi_close (minR_le_right _ _)
          have hinv_le : F.inv ry ≤ F.inv r2 := by
            have h1 := f_mul_le_mul_of_nonneg_right (f_le_of_lt hry_gt_r2) (f_le_of_lt (f_mul_pos (f_inv_pos hr2_pos) (f_inv_pos hrypos)))
            have hl : r2 * (F.inv r2 * F.inv ry) = F.inv ry := by
              rw [← f_mul_assoc, f_mul_inv_cancel (f_ne_of_gt hr2_pos), f_one_mul]
            have hr : ry * (F.inv r2 * F.inv ry) = F.inv r2 := by
              rw [f_mul_comm (F.inv r2), ← f_mul_assoc, f_mul_inv_cancel (f_ne_of_gt hrypos), f_one_mul]
            rwa [hl, hr] at h1
          have h1 := f_mul_le_mul_of_nonneg_left hinv_le (absR_nonneg (py - px))
          have h2 := f_mul_lt_mul_of_pos_right hphi_b (f_inv_pos hr2_pos)
          rw [f_mul_assoc, f_mul_inv_cancel (f_ne_of_gt hr2_pos), f_mul_one] at h2
          exact f_lt_of_le_of_lt h1 h2
        have hq2 : absR ((px * (rx - ry)) / (ry * rx)) < eps * half * half := by
          have hryx_pos : 0 < ry * rx := f_mul_pos hrypos hrxpos
          have hr2x_pos : 0 < r2 * rx := f_mul_pos hr2_pos hrxpos
          rw [f_div_eq, absR_mul, absR_mul, absR_of_nonneg (phi_nonneg ha0 ha1 hb0 hb1 hrx0 hrx1),
              absR_of_nonneg (f_le_of_lt (f_inv_pos hryx_pos)), absR_sub_comm]
          have hpx_le_M : px ≤ M := by
            dsimp [px, M]; simpa [f_add_zero] using f_add_le_add_left (f_zero_le_one (R := R)) (phi a b rx)
          have hinv_le : F.inv (ry * rx) ≤ F.inv (r2 * rx) := by
            have hle_prod : r2 * rx ≤ ry * rx := f_mul_le_mul_of_nonneg_right (f_le_of_lt hry_gt_r2) (f_le_of_lt hrxpos)
            have h1 := f_mul_le_mul_of_nonneg_right hle_prod (f_le_of_lt (f_mul_pos (f_inv_pos hr2x_pos) (f_inv_pos hryx_pos)))
            have hl : (r2 * rx) * (F.inv (r2 * rx) * F.inv (ry * rx)) = F.inv (ry * rx) := by
              rw [← f_mul_assoc, f_mul_inv_cancel (f_ne_of_gt hr2x_pos), f_one_mul]
            have hr : (ry * rx) * (F.inv (r2 * rx) * F.inv (ry * rx)) = F.inv (r2 * rx) := by
              rw [f_mul_comm (F.inv (r2 * rx)), ← f_mul_assoc, f_mul_inv_cancel (f_ne_of_gt hryx_pos), f_one_mul]
            rwa [hl, hr] at h1
          have h1 : (px * absR (ry - rx)) * F.inv (ry * rx) ≤ (M * absR (ry - rx)) * F.inv (r2 * rx) :=
            f_le_trans
              (f_mul_le_mul_of_nonneg_right (f_mul_le_mul_of_nonneg_right hpx_le_M (absR_nonneg _)) (f_le_of_lt (f_inv_pos hryx_pos)))
              (f_mul_le_mul_of_nonneg_left hinv_le (f_mul_nonneg (f_le_of_lt hM_pos) (absR_nonneg _)))
          have hdist_r2 : absR (ry - rx) < (eps * half * half) * (r2 * rx) / M :=
            f_lt_of_lt_of_le hdist_dr (minR_le_right _ _)
          have h2 : (M * absR (ry - rx)) * F.inv (r2 * rx) < (M * ((eps * half * half) * (r2 * rx) / M)) * F.inv (r2 * rx) :=
            f_mul_lt_mul_of_pos_right (f_mul_lt_mul_of_pos_left hdist_r2 hM_pos) (f_inv_pos hr2x_pos)
          have h3 : (M * ((eps * half * half) * (r2 * rx) / M)) * F.inv (r2 * rx) = eps * half * half := by
            rw [f_mul_comm M, f_div_mul_cancel _ (f_ne_of_gt hM_pos), f_mul_assoc,
                f_mul_inv_cancel (f_ne_of_gt hr2x_pos), f_mul_one]
          rw [h3] at h2
          exact f_lt_of_le_of_lt h1 h2
        have hsum_q : absR (py / ry - px / rx) < eps * half := by
          rw [hfrac_split]
          have h := f_add_lt_add hq1 hq2
          rw [← f_left_distrib, f_half_add_half, f_mul_one] at h
          exact f_lt_of_le_of_lt (absR_add_le _ _) h
        exact f_lt_of_le_of_lt hle_yk hsum_q
      have htot := f_add_lt_add hterm1 hterm2
      rw [← f_left_distrib, f_half_add_half, f_mul_one] at htot
      exact f_lt_of_le_of_lt (absR_add_le _ _) htot

noncomputable def radialHomeo {m : Nat} (hm : 2 ≤ m) (a b : R)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) : SimplexHomeo m R where
  toFun := radialMap hm a b ha0 ha1 hb0 hb1
  invFun := radialMap hm b a hb0 hb1 ha0 ha1
  left_inv := radialMap_inv hm a b ha0 ha1 hb0 hb1
  right_inv := radialMap_inv hm b a hb0 hb1 ha0 ha1
  continuous_toFun := radialMap_continuous hm a b ha0 ha1 hb0 hb1
  continuous_invFun := radialMap_continuous hm b a hb0 hb1 ha0 ha1

theorem radialQSO_topConjugate_half {m : Nat} (hm : 2 ≤ m) (s : R) (hs0 : 0 < s) (hs1 : s < 1) :
    TopConjugate
      (radialQSO (R := R) m hm s (f_le_of_lt hs0) (f_le_of_lt hs1))
      (radialQSO (R := R) m hm half (f_le_of_lt f_half_pos) (f_le_of_lt f_half_lt_one)) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 2) hm
  let e0 : Fin m := ⟨0, hm0⟩
  let a : R := 1 - s
  have ha0 : 0 < a := f_sub_pos.mpr hs1
  have ha1 : a < 1 := by
    have h := f_add_lt_add_left (f_neg_lt_neg hs0) (1 : R)
    rwa [f_neg_zero, f_add_zero] at h
  refine ⟨radialHomeo hm a half ha0 ha1 f_half_pos f_half_lt_one, fun x => ?_⟩
  let r := 1 - x.coord e0
  have hr0 : 0 ≤ r := f_sub_nonneg.mpr (x.coord_le_one e0)
  have hr1 : r ≤ 1 := by
    have h := f_add_le_add_left (f_neg_le_neg (x.nonneg e0)) (1 : R)
    rwa [f_neg_zero, f_add_zero] at h
  have hrW : 1 - ((radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1)).eval x).coord e0 = a * r := by
    rw [radialQSO_eval]
    have hk0 : kronecker (R := R) e0 e0 = 1 := by unfold kronecker; simp
    rw [hk0, f_mul_one]
    dsimp [a, r]
    rw [f_mul_sub, f_mul_one, f_sub_eq, f_sub_eq, f_sub_eq, f_neg_add]
    rw [f_add_comm (-((1 + -s) * x.coord e0)) (-s), ← f_add_assoc]
  apply Simplex.ext; intro k
  rw [radialQSO_eval]
  change (if k.val = 0 then 1 - phi a half (1 - ((radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1)).eval x).coord e0)
          else if (Classical.propDecidable (1 - ((radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1)).eval x).coord e0 ≤ 0)).decide = true then 0
          else (phi a half (1 - ((radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1)).eval x).coord e0) /
               (1 - ((radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1)).eval x).coord e0)) *
               ((radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1)).eval x).coord k) =
         (1 - half) * (if k.val = 0 then 1 - phi a half r
                       else if (Classical.propDecidable (r ≤ 0)).decide = true then 0
                       else (phi a half r / r) * x.coord k) + half * kronecker e0 k
  rw [hrW, phi_scale ha0 ha1 f_half_pos f_half_lt_one hr0 hr1, f_one_sub_half]
  by_cases hk : k.val = 0
  · have hke0 : k = e0 := Fin.ext hk
    have hkr : kronecker (R := R) e0 k = 1 := by rw [hke0]; unfold kronecker; simp
    simp only [hk, ↓reduceIte, hkr, f_mul_one]
    rw [f_mul_sub, f_mul_one, f_sub_eq, f_sub_eq]
    calc 1 + -(half * phi a half r)
        = (half + half) + -(half * phi a half r) := by rw [f_half_add_half]
      _ = (half + -(half * phi a half r)) + half := by
            rw [f_add_assoc, f_add_comm half (-(half * phi a half r)), ← f_add_assoc,
                f_add_comm (-(half * phi a half r)) half]
  · have hne : e0 ≠ k := fun h => hk (by rw [← h])
    have hkr : kronecker (R := R) e0 k = 0 := by unfold kronecker; simp [hne]
    simp only [hk, ↓reduceIte, hkr, f_mul_zero, f_add_zero]
    rw [radialQSO_eval, hkr, f_mul_zero, f_add_zero]
    by_cases h0 : r ≤ 0
    · have heq : r = 0 := f_le_antisymm h0 hr0
      have har0 : a * r ≤ 0 := by rw [heq, f_mul_zero]; exact f_le_refl 0
      simp only [h0, har0, decide_true, ↓reduceIte, f_mul_zero]
    · have hrpos : 0 < r := f_lt_of_not_le h0
      have harpos : 0 < a * r := f_mul_pos ha0 hrpos
      have hnar0 : ¬ a * r ≤ 0 := f_not_le_of_lt harpos
      simp only [h0, hnar0, decide_false, Bool.false_eq_true, ↓reduceIte]
      change (half * phi a half r / (a * r)) * (a * x.coord k) = half * (phi a half r / r * x.coord k)
      have ha_ne : a ≠ 0 := f_ne_of_gt ha0
      have hr_ne : r ≠ 0 := f_ne_of_gt hrpos
      have har_ne : a * r ≠ 0 := f_ne_of_gt harpos
      have hmul : ((half * phi a half r / (a * r)) * (a * x.coord k)) * (a * r) =
                  (half * (phi a half r / r * x.coord k)) * (a * r) := by
        calc ((half * phi a half r / (a * r)) * (a * x.coord k)) * (a * r)
            = ((half * phi a half r / (a * r)) * (a * r)) * (a * x.coord k) := by
              rw [f_mul_assoc, f_mul_comm (a * x.coord k) (a * r), ← f_mul_assoc]
          _ = (half * phi a half r) * (a * x.coord k) := by rw [f_div_mul_cancel _ har_ne]
          _ = half * (phi a half r * (x.coord k * a)) := by
              rw [f_mul_assoc, f_mul_comm a (x.coord k)]
          _ = half * ((phi a half r / r * r) * (x.coord k * a)) := by rw [f_div_mul_cancel _ hr_ne]
          _ = (half * (phi a half r / r * x.coord k)) * (a * r) := by
              rw [f_mul_assoc half (phi a half r / r * x.coord k) (a * r)]
              congr 1
              calc (phi a half r / r * r) * (x.coord k * a)
                  = (phi a half r / r) * (r * (x.coord k * a)) := f_mul_assoc _ _ _
                _ = (phi a half r / r) * ((x.coord k * a) * r) := by rw [f_mul_comm r (x.coord k * a)]
                _ = (phi a half r / r) * (x.coord k * (a * r)) := by rw [f_mul_assoc (x.coord k) a r]
                _ = (phi a half r / r * x.coord k) * (a * r) := (f_mul_assoc _ _ _).symm
      have hc := congrArg (fun z => z * F.inv (a * r)) hmul
      rw [f_mul_assoc (half * phi a half r / (a * r) * (a * x.coord k)) (a * r),
          f_mul_assoc (half * (phi a half r / r * x.coord k)) (a * r),
          f_mul_inv_cancel har_ne, f_mul_one, f_mul_one] at hc
      exact hc

/-! ## Section 6: Main Refutation Theorems for Problem 22 (and Problem 2.47) -/

theorem radialQSO_coeff_dist {m : Nat} (hm : 2 ≤ m) (s : R) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (i j k : Fin m) :
    absR ((radialQSO m hm s hs0 hs1).P i j k - (radialQSO m hm 0 (f_le_refl 0) f_zero_le_one).P i j k) ≤ s := by
  let e0 : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hm⟩
  let u : R := (kronecker i k + kronecker j k) * half
  let v : R := kronecker e0 k
  have hu0 : 0 ≤ u := by
    dsimp [u]
    have hki : 0 ≤ kronecker (R := R) i k := by
      unfold kronecker; split
      · exact f_zero_le_one
      · exact f_le_refl 0
    have hkj : 0 ≤ kronecker (R := R) j k := by
      unfold kronecker; split
      · exact f_zero_le_one
      · exact f_le_refl 0
    have hsum : 0 ≤ kronecker (R := R) i k + kronecker j k := by
      have := f_add_le_add hki hkj; rwa [f_zero_add] at this
    exact f_mul_nonneg hsum (f_le_of_lt f_half_pos)
  have hu1 : u ≤ 1 := by
    dsimp [u]
    have hki : kronecker (R := R) i k ≤ 1 := by
      unfold kronecker; split
      · exact f_le_refl 1
      · exact f_zero_le_one
    have hkj : kronecker (R := R) j k ≤ 1 := by
      unfold kronecker; split
      · exact f_le_refl 1
      · exact f_zero_le_one
    have hsum : kronecker (R := R) i k + kronecker j k ≤ (1 : R) + 1 := f_add_le_add hki hkj
    have hmul := f_mul_le_mul_of_nonneg_right hsum (f_le_of_lt f_half_pos)
    have h2h : ((1 : R) + 1) * half = 1 := by
      change ((1 : R) + 1) * ((1 : R) * F.inv ((1 : R) + 1)) = 1
      rw [f_one_mul]; exact f_mul_inv_cancel f_two_ne_zero
    rwa [h2h] at hmul
  have hv0 : 0 ≤ v := by
    dsimp [v]; unfold kronecker; split
    · exact f_zero_le_one
    · exact f_le_refl 0
  have hv1 : v ≤ 1 := by
    dsimp [v]; unfold kronecker; split
    · exact f_le_refl 1
    · exact f_zero_le_one
  change absR (((1 - s) * u + s * v) - ((1 - 0) * u + 0 * v)) ≤ s
  have hdiff : ((1 - s) * u + s * v) - ((1 - 0) * u + 0 * v) = s * (v - u) := by
    have h10 : (1 : R) - 0 = 1 := by rw [f_sub_eq, f_neg_zero, f_add_zero]
    rw [h10, f_one_mul, f_zero_mul, f_add_zero, f_sub_mul, f_one_mul, f_mul_sub]
    rw [f_sub_eq, f_sub_eq, f_sub_eq]
    calc ((u + -(s * u)) + s * v) + -u
        = (u + -u) + (-(s * u) + s * v) := by
          rw [f_add_assoc u (-(s * u)) (s * v), f_add_assoc u,
              f_add_comm (-(s * u) + s * v) (-u), ← f_add_assoc]
      _ = s * v + -(s * u) := by rw [f_add_right_neg, f_zero_add, f_add_comm]
  rw [hdiff, absR_mul, absR_of_nonneg hs0]
  have hvu_le1 : absR (v - u) ≤ 1 := by
    refine absR_le.mpr ⟨?_, ?_⟩
    · have h1 := f_add_le_add hv0 (f_neg_le_neg hu1)
      rwa [f_zero_add] at h1
    · have h1 := f_add_le_add hv1 (f_neg_le_neg hu0)
      rwa [f_neg_zero, f_add_zero] at h1
  have h := f_mul_le_mul_of_nonneg_left hvu_le1 hs0
  rwa [f_mul_one] at h

theorem continuous_closed_interval_at_zero {m : Nat} (hm : 2 ≤ m)
    (f : QSO m R → R) (hf : ContinuousOnQSO f) (alpha beta : R)
    (hbound : ∀ (s : R) (hs0 : 0 < s) (hs1 : s < 1),
      alpha ≤ f (radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1)) ∧
      f (radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1)) ≤ beta) :
    alpha ≤ f (radialQSO m hm 0 (f_le_refl 0) f_zero_le_one) ∧
    f (radialQSO m hm 0 (f_le_refl 0) f_zero_le_one) ≤ beta := by
  let V0 := radialQSO (R := R) m hm 0 (f_le_refl 0) f_zero_le_one
  constructor
  · by_cases h : alpha ≤ f V0
    · exact h
    · exfalso
      have hlt : f V0 < alpha := f_lt_of_not_le h
      have heps : 0 < alpha - f V0 := f_sub_pos.mpr hlt
      obtain ⟨delta, hdelta, hcont⟩ := hf V0 (alpha - f V0) heps
      let s : R := minR (delta * half) half
      have hs0 : 0 < s := lt_minR (f_mul_pos hdelta f_half_pos) f_half_pos
      have hs1 : s < 1 := f_lt_of_le_of_lt (minR_le_right _ _) f_half_lt_one
      have hs_lt_d : s < delta := by
        have h1 : s ≤ delta * half := minR_le_left _ _
        have h2 : delta * half < delta := by
          have := f_mul_lt_mul_of_pos_left (f_half_lt_one (R := R)) hdelta
          rwa [f_mul_one] at this
        exact f_lt_of_le_of_lt h1 h2
      have hnear := hcont (radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1))
        (fun i j k => f_lt_of_le_of_lt (radialQSO_coeff_dist hm s (f_le_of_lt hs0) (f_le_of_lt hs1) i j k) hs_lt_d)
      have hupper := (absR_lt.mp hnear).2
      have hfs_lt : f (radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1)) < alpha := by
        have h1 := f_add_lt_add_right hupper (f V0)
        rwa [f_sub_add_cancel, f_sub_add_cancel] at h1
      exact f_not_le_of_lt hfs_lt (hbound s hs0 hs1).1
  · by_cases h : f V0 ≤ beta
    · exact h
    · exfalso
      have hlt : beta < f V0 := f_lt_of_not_le h
      have heps : 0 < f V0 - beta := f_sub_pos.mpr hlt
      obtain ⟨delta, hdelta, hcont⟩ := hf V0 (f V0 - beta) heps
      let s : R := minR (delta * half) half
      have hs0 : 0 < s := lt_minR (f_mul_pos hdelta f_half_pos) f_half_pos
      have hs1 : s < 1 := f_lt_of_le_of_lt (minR_le_right _ _) f_half_lt_one
      have hs_lt_d : s < delta := by
        have h1 : s ≤ delta * half := minR_le_left _ _
        have h2 : delta * half < delta := by
          have := f_mul_lt_mul_of_pos_left (f_half_lt_one (R := R)) hdelta
          rwa [f_mul_one] at this
        exact f_lt_of_le_of_lt h1 h2
      have hnear := hcont (radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1))
        (fun i j k => f_lt_of_le_of_lt (radialQSO_coeff_dist hm s (f_le_of_lt hs0) (f_le_of_lt hs1) i j k) hs_lt_d)
      have hlower := (absR_lt.mp hnear).1
      have hfs_gt : beta < f (radialQSO m hm s (f_le_of_lt hs0) (f_le_of_lt hs1)) := by
        have h1 := f_add_lt_add_right hlower (f V0)
        rw [f_sub_add_cancel] at h1
        have hlhs : -(f V0 - beta) + f V0 = beta := by
          rw [f_sub_eq, f_neg_add, f_neg_neg, f_add_comm (-f V0), f_add_assoc, f_add_left_neg, f_add_zero]
        rwa [hlhs] at h1
      exact f_not_le_of_lt hfs_gt (hbound s hs0 hs1).2

/-!
  Formal definitions of the three readings of Definitions 6–7 & Problem 22:
  1. Per-class closed-interval system (strongest charitable reading of Def 6–7)
  2. Fixed closed-interval system (literal reading of Def 6–7)
  3. Exact continuous/polynomial invariant system (equality reading)
-/

def IsCompleteClosedIntervalSystem {m : Nat} {ι : Type} (f : ι → QSO m R → R) : Prop :=
  ∀ V0 : QSO m R, ∃ alpha beta : ι → R,
    (∀ V : QSO m R, TopConjugate V V0 → ∀ ν, alpha ν ≤ f ν V ∧ f ν V ≤ beta ν) ∧
    (∀ V : QSO m R, (∀ ν, alpha ν ≤ f ν V ∧ f ν V ≤ beta ν) → TopConjugate V V0)

def IsCompleteFixedIntervalSystem {m : Nat} {ι : Type} (f : ι → QSO m R → R) : Prop :=
  ∃ alpha beta : ι → R,
    (∀ V1 V2 : QSO m R, TopConjugate V1 V2 →
      ∀ ν, (alpha ν ≤ f ν V1 ∧ f ν V1 ≤ beta ν) ∧ (alpha ν ≤ f ν V2 ∧ f ν V2 ≤ beta ν)) ∧
    (∀ V1 V2 : QSO m R,
      (∀ ν, (alpha ν ≤ f ν V1 ∧ f ν V1 ≤ beta ν) ∧ (alpha ν ≤ f ν V2 ∧ f ν V2 ≤ beta ν)) →
      TopConjugate V1 V2)

def IsCompleteInvariantSystem {m : Nat} {ι : Type} (f : ι → QSO m R → R) : Prop :=
  ∀ V1 V2 : QSO m R, TopConjugate V1 V2 ↔ ∀ ν, f ν V1 = f ν V2

/-- Theorem 1 (General Continuous Refutation): For every dimension m >= 2,
    no family (finite or infinite) of continuous functions on QSOs forms a
    complete per-class closed-interval indicator system. -/
theorem no_complete_continuous_closed_interval_system {m : Nat} (hm : 2 ≤ m)
    {ι : Type} (f : ι → QSO m R → R) (hcont : ∀ ν, ContinuousOnQSO (f ν)) :
    ¬ IsCompleteClosedIntervalSystem f := by
  intro hcomp
  let Vhalf := radialQSO (R := R) m hm half (f_le_of_lt f_half_pos) (f_le_of_lt f_half_lt_one)
  let V0 := radialQSO (R := R) m hm 0 (f_le_refl 0) f_zero_le_one
  obtain ⟨alpha, beta, hnec, hsuff⟩ := hcomp Vhalf
  have hV0_in : ∀ ν, alpha ν ≤ f ν V0 ∧ f ν V0 ≤ beta ν := by
    intro ν
    exact continuous_closed_interval_at_zero hm (f ν) (hcont ν) (alpha ν) (beta ν)
      (fun s hs0 hs1 => hnec _ (radialQSO_topConjugate_half hm s hs0 hs1) ν)
  exact radialQSO_zero_not_topConjugate_half hm (hsuff V0 hV0_in)

/-- Theorem 2 (Problem 22 / Problem 2.47, Exact Polynomial Statement):
    For every dimension m >= 2 and every finite number t of polynomial indicators
    f_1, ..., f_t, the system is NOT complete. -/
theorem problem22_no_finite_complete_poly_system {m : Nat} (hm : 2 ≤ m)
    (t : Nat) (f : Fin t → QPoly m R) :
    ¬ IsCompleteClosedIntervalSystem (fun n V => (f n).eval V) :=
  no_complete_continuous_closed_interval_system hm _ (fun n => (f n).continuous)

/-- Theorem 3 (Literal Fixed-Interval Reading of Definitions 6–7):
    For every dimension m >= 2, no system (finite or infinite) of functions
    with fixed intervals [alpha_n, beta_n] is complete. -/
theorem problem22_no_fixed_interval_system {m : Nat} (hm : 2 ≤ m)
    {ι : Type} (f : ι → QSO m R → R) :
    ¬ IsCompleteFixedIntervalSystem f := by
  rintro ⟨alpha, beta, hnec, hsuff⟩
  have hrefl : ∀ V : QSO m R, TopConjugate V V := fun V =>
    ⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
       continuous_toFun := fun x eps heps => ⟨eps, heps, fun y hy k => hy k⟩,
       continuous_invFun := fun x eps heps => ⟨eps, heps, fun y hy k => hy k⟩ },
     fun _ => rfl⟩
  let V0 := radialQSO (R := R) m hm 0 (f_le_refl 0) f_zero_le_one
  let Vhalf := radialQSO (R := R) m hm half (f_le_of_lt f_half_pos) (f_le_of_lt f_half_lt_one)
  have h0 := hnec V0 V0 (hrefl V0)
  have hh := hnec Vhalf Vhalf (hrefl Vhalf)
  exact radialQSO_zero_not_topConjugate_half hm (hsuff V0 Vhalf (fun ν => ⟨(h0 ν).1, (hh ν).1⟩))

/-- Theorem 4 (Exact Continuous / Polynomial Invariants):
    For every dimension m >= 2, no family (finite or infinite) of continuous
    (in particular polynomial) functions separates topological conjugacy classes
    by exact equality. -/
theorem problem22_no_complete_continuous_invariant_system {m : Nat} (hm : 2 ≤ m)
    {ι : Type} (f : ι → QSO m R → R) (hcont : ∀ ν, ContinuousOnQSO (f ν)) :
    ¬ IsCompleteInvariantSystem f := by
  intro hinv
  apply no_complete_continuous_closed_interval_system hm f hcont
  intro V0
  refine ⟨fun ν => f ν V0, fun ν => f ν V0, ?_, ?_⟩
  · intro V hconj ν
    have heq := (hinv V V0).mp hconj ν
    rw [heq]
    exact ⟨f_le_refl _, f_le_refl _⟩
  · intro V hbounds
    exact (hinv V V0).mpr (fun ν => f_le_antisymm (hbounds ν).2 (hbounds ν).1)

theorem problem22_no_finite_complete_poly_invariant_system {m : Nat} (hm : 2 ≤ m)
    (t : Nat) (f : Fin t → QPoly m R) :
    ¬ IsCompleteInvariantSystem (fun n V => (f n).eval V) :=
  problem22_no_complete_continuous_invariant_system hm _ (fun n => (f n).continuous)

/-- Corollary (Nonexistence of a Basis of Indicators, Problem 22 Part 2):
    For every dimension m >= 2, there is no finite complete system of polynomial
    indicators, and hence no minimal complete system (basis). -/
theorem problem22_no_basis {m : Nat} (hm : 2 ≤ m) :
    ¬ ∃ (t : Nat) (f : Fin t → QPoly m R),
        IsCompleteClosedIntervalSystem (fun n V => (f n).eval V) := by
  rintro ⟨t, f, hcomp⟩
  exact problem22_no_finite_complete_poly_system hm t f hcomp

end FieldBasics

/-! ## Section 7: Concrete Non-Vacuity Witness (Rational Field QField) -/

structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEquiv (a b : QPair) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qEquiv_refl (a : QPair) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QPair} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QPair} (hab : qEquiv a b) (hbc : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have hbd : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have h1 : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbd h1

def qSetoid : Setoid QPair where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

abbrev QField : Type := Quotient qSetoid

def qZero : QField := Quotient.mk qSetoid ⟨0, 1, Nat.zero_lt_one⟩
def qOne : QField := Quotient.mk qSetoid ⟨1, 1, Nat.zero_lt_one⟩

def qAddPair (a b : QPair) : QPair :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNegPair (a : QPair) : QPair := ⟨-a.num, a.den, a.den_pos⟩

def qMulPair (a b : QPair) : QPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qInvPair (a : QPair) : QPair :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr (by omega)⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr (by omega)⟩
  else ⟨0, 1, Nat.zero_lt_one⟩

def qAdd : QField → QField → QField :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qAddPair a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    show qEquiv (qAddPair a1 b1) (qAddPair a2 b2)
    unfold qEquiv qAddPair at *
    have h1 : (a1.num * b1.den + b1.num * a1.den) * ((a2.den * b2.den : Nat) : Int) =
              (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by
      push_cast; rw [Int.add_mul]
      have p1 : a1.num * b1.den * (a2.den * b2.den) = a1.num * a2.den * (b1.den * b2.den) := by
        rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (b1.den : Int), Int.mul_comm (b1.den : Int) (a2.den : Int),
            Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
      have p2 : b1.num * a1.den * (a2.den * b2.den) = b1.num * b2.den * (a1.den * a2.den) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
            ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
            Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
      rw [p1, p2]
    have h2 : (a2.num * b2.den + b2.num * a2.den) * ((a1.den * b1.den : Nat) : Int) =
              (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
      push_cast; rw [Int.add_mul]
      have p1 : a2.num * b2.den * (a1.den * b1.den) = a2.num * a1.den * (b1.den * b2.den) := by
        rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (b2.den : Int), Int.mul_comm (b2.den : Int) (a1.den : Int),
            Int.mul_assoc (a1.den : Int), Int.mul_comm (b2.den : Int) (b1.den : Int), ← Int.mul_assoc]
      have p2 : b2.num * a2.den * (a1.den * b1.den) = b2.num * b1.den * (a1.den * a2.den) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a1.den : Int) (b1.den : Int),
            ← Int.mul_assoc (a2.den : Int), Int.mul_comm (a2.den : Int) (b1.den : Int),
            Int.mul_assoc (b1.den : Int), Int.mul_comm (a2.den : Int) (a1.den : Int), ← Int.mul_assoc]
      rw [p1, p2]
    rw [h1, h2, ha, hb])

def qNeg : QField → QField :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qNegPair a)) (by
    intro a1 a2 ha
    apply Quotient.sound
    show qEquiv (qNegPair a1) (qNegPair a2)
    unfold qEquiv qNegPair at *
    rw [Int.neg_mul, Int.neg_mul, ha])

def qMul : QField → QField → QField :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qMulPair a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    show qEquiv (qMulPair a1 b1) (qMulPair a2 b2)
    unfold qEquiv qMulPair at *
    have h1 : a1.num * b1.num * ((a2.den * b2.den : Nat) : Int) =
              (a1.num * a2.den) * (b1.num * b2.den) := by
      push_cast
      rw [Int.mul_assoc, ← Int.mul_assoc b1.num, Int.mul_comm b1.num (a2.den : Int),
          Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
    have h2 : a2.num * b2.num * ((a1.den * b1.den : Nat) : Int) =
              (a2.num * a1.den) * (b2.num * b1.den) := by
      push_cast
      rw [Int.mul_assoc, ← Int.mul_assoc b2.num, Int.mul_comm b2.num (a1.den : Int),
          Int.mul_assoc (a1.den : Int), ← Int.mul_assoc]
    rw [h1, h2, ha, hb])

def qInv : QField → QField :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qInvPair a)) (by
    intro a1 a2 ha
    apply Quotient.sound
    show qEquiv (qInvPair a1) (qInvPair a2)
    have ha' : a1.num * (a2.den : Int) = a2.num * (a1.den : Int) := ha
    unfold qEquiv qInvPair
    have hd1 : (0 : Int) < a1.den := Int.ofNat_lt.mpr a1.den_pos
    have hd2 : (0 : Int) < a2.den := Int.ofNat_lt.mpr a2.den_pos
    by_cases h1p : a1.num > 0
    · have h2p : a2.num > 0 := by
        have hpos : a1.num * (a2.den : Int) > 0 := Int.mul_pos h1p hd2
        rw [ha'] at hpos
        by_cases hle : a2.num ≤ 0
        · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hd1)
          omega
        · omega
      simp only [h1p, h2p, ↓reduceDIte]
      have heq1 : (a1.num.natAbs : Int) = a1.num := Int.natAbs_of_nonneg (Int.le_of_lt h1p)
      have heq2 : (a2.num.natAbs : Int) = a2.num := Int.natAbs_of_nonneg (Int.le_of_lt h2p)
      rw [heq1, heq2, Int.mul_comm (a1.den : Int) a2.num, Int.mul_comm (a2.den : Int) a1.num, ha']
    · by_cases h1n : a1.num < 0
      · have h2n : a2.num < 0 := by
          have hneg : a1.num * (a2.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
          rw [ha'] at hneg
          by_cases hge : 0 ≤ a2.num
          · have := Int.mul_nonneg hge (Int.le_of_lt hd1)
            omega
          · omega
        have h2np : ¬ a2.num > 0 := by omega
        simp only [h1p, h1n, h2np, h2n, ↓reduceDIte]
        have heq1 : (a1.num.natAbs : Int) = -a1.num := by omega
        have heq2 : (a2.num.natAbs : Int) = -a2.num := by omega
        rw [heq1, heq2, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
            Int.mul_comm (a1.den : Int) a2.num, Int.mul_comm (a2.den : Int) a1.num, ha']
      · have h1z : a1.num = 0 := by omega
        have h2z : a2.num = 0 := by
          rw [h1z, Int.zero_mul] at ha'
          cases Int.mul_eq_zero.mp ha'.symm with
          | inl h => exact h
          | inr h => omega
        have h2np : ¬ a2.num > 0 := by omega
        have h2nn : ¬ a2.num < 0 := by omega
        simp only [h1p, h1n, h2np, h2nn, ↓reduceDIte])

def qLe : QField → QField → Prop :=
  Quotient.lift₂ (fun a b => a.num * (b.den : Int) ≤ b.num * (a.den : Int)) (by
    intro a1 b1 a2 b2 ha hb
    apply propext
    have ha' : a1.num * (a2.den : Int) = a2.num * (a1.den : Int) := ha
    have hb' : b1.num * (b2.den : Int) = b2.num * (b1.den : Int) := hb
    have hd1 : (0 : Int) < a1.den := Int.ofNat_lt.mpr a1.den_pos
    have hd2 : (0 : Int) < a2.den := Int.ofNat_lt.mpr a2.den_pos
    have hbd1 : (0 : Int) < b1.den := Int.ofNat_lt.mpr b1.den_pos
    have hbd2 : (0 : Int) < b2.den := Int.ofNat_lt.mpr b2.den_pos
    have hprod1 : (0 : Int) < a2.den * b2.den := Int.mul_pos hd2 hbd2
    have hprod2 : (0 : Int) < a1.den * b1.den := Int.mul_pos hd1 hbd1
    have hL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a1.num * b1.den) * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (b1.den : Int), Int.mul_comm (b1.den : Int) (a2.den : Int),
                Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha']
        _ = (a2.num * b2.den) * (a1.den * b1.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) (b1.den : Int),
                Int.mul_assoc (b1.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                ← Int.mul_assoc (b1.den : Int), Int.mul_comm (b1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int), Int.mul_comm (b1.den : Int) (a1.den : Int), ← Int.mul_assoc]
    have hR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (b1.num * a1.den) * (a2.den * b2.den)
          = (b1.num * b2.den) * (a1.den * a2.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
                ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb']
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by grind
    constructor
    · intro hle
      have hmul : (a1.num * b1.den) * (a2.den * b2.den) ≤ (b1.num * a1.den) * (a2.den * b2.den) :=
        Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hprod1)
      rw [hL, hR] at hmul
      exact Int.le_of_mul_le_mul_right hmul hprod2
    · intro hle
      have hmul : (a2.num * b2.den) * (a1.den * b1.den) ≤ (b2.num * a2.den) * (a1.den * b1.den) :=
        Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hprod2)
      rw [← hL, ← hR] at hmul
      exact Int.le_of_mul_le_mul_right hmul hprod1)

def qLt (x y : QField) : Prop := qLe x y ∧ ¬ qLe y x

theorem qOfNat_eq (n : Nat) :
    Nat.rec qZero (fun _ acc => qAdd acc qOne) n = Quotient.mk qSetoid ⟨(n : Int), 1, Nat.zero_lt_one⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change qAdd (Nat.rec qZero (fun _ acc => qAdd acc qOne) k) qOne = _
    rw [ih]
    apply Quotient.sound
    show qEquiv (qAddPair ⟨(k : Int), 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩) ⟨((k + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
    unfold qEquiv qAddPair; dsimp only; omega

instance instArchimedeanOrderedFieldQField : ArchimedeanOrderedField QField where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  lt := qLt
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    show qEquiv (qAddPair (qAddPair a b) c) (qAddPair a (qAddPair b c))
    unfold qEquiv qAddPair; push_cast; grind)
  add_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    show qEquiv (qAddPair a b) (qAddPair b a)
    unfold qEquiv qAddPair; push_cast
    rw [Int.add_comm (a.num * b.den), Int.mul_comm (a.den : Int) (b.den : Int)])
  zero_add := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    show qEquiv (qAddPair ⟨0, 1, Nat.zero_lt_one⟩ a) a
    unfold qEquiv qAddPair; simp)
  add_left_neg := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    show qEquiv (qAddPair (qNegPair a) a) ⟨0, 1, Nat.zero_lt_one⟩
    unfold qEquiv qAddPair qNegPair; simp [Int.neg_mul, Int.add_left_neg])
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    show qEquiv (qMulPair (qMulPair a b) c) (qMulPair a (qMulPair b c))
    unfold qEquiv qMulPair; push_cast
    rw [Int.mul_assoc a.num, Int.mul_assoc (a.den : Int)])
  mul_comm := fun x y => Quotient.inductionOn₂ x y (fun a b => by
    apply Quotient.sound
    show qEquiv (qMulPair a b) (qMulPair b a)
    unfold qEquiv qMulPair; push_cast
    rw [Int.mul_comm a.num b.num, Int.mul_comm (a.den : Int) (b.den : Int)])
  one_mul := fun x => Quotient.inductionOn x (fun a => by
    apply Quotient.sound
    show qEquiv (qMulPair ⟨1, 1, Nat.zero_lt_one⟩ a) a
    unfold qEquiv qMulPair; simp)
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z (fun a b c => by
    apply Quotient.sound
    show qEquiv (qMulPair a (qAddPair b c)) (qAddPair (qMulPair a b) (qMulPair a c))
    unfold qEquiv qMulPair qAddPair; push_cast; grind)
  zero_ne_one := by
    intro h
    have heq : qEquiv ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ := Quotient.exact h
    unfold qEquiv at heq
    simp at heq
  mul_inv_cancel := fun x => Quotient.inductionOn x (fun a hne => by
    have hnz : a.num ≠ 0 := by
      intro hz
      apply hne
      apply Quotient.sound
      show qEquiv a ⟨0, 1, Nat.zero_lt_one⟩
      unfold qEquiv; rw [hz]; simp
    apply Quotient.sound
    show qEquiv (qMulPair a (qInvPair a)) ⟨1, 1, Nat.zero_lt_one⟩
    unfold qEquiv qMulPair qInvPair
    by_cases hp : a.num > 0
    · simp only [hp, ↓reduceDIte]
      have habs : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (Int.le_of_lt hp)
      push_cast; rw [habs, Int.mul_one, Int.one_mul, Int.mul_comm]
    · have hn : a.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have habs : (a.num.natAbs : Int) = -a.num := by omega
      push_cast; rw [habs, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm])
  inv_zero := by
    apply Quotient.sound
    show qEquiv (qInvPair ⟨0, 1, Nat.zero_lt_one⟩) ⟨0, 1, Nat.zero_lt_one⟩
    unfold qEquiv qInvPair; simp
  le_refl := fun x => Quotient.inductionOn x (fun a => Int.le_refl _)
  le_trans := fun x y z => Quotient.inductionOn₃ x y z (fun a b c h1 h2 => by
    change a.num * b.den ≤ b.num * a.den at h1
    change b.num * c.den ≤ c.num * b.den at h2
    change a.num * c.den ≤ c.num * a.den
    have hd : (0 : Int) < b.den := Int.ofNat_lt.mpr b.den_pos
    have hcd : (0 : Int) ≤ c.den := Int.natCast_nonneg c.den
    have had : (0 : Int) ≤ a.den := Int.natCast_nonneg a.den
    have m1 := Int.mul_le_mul_of_nonneg_right h1 hcd
    have m2 := Int.mul_le_mul_of_nonneg_right h2 had
    have heq : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int)]
    rw [heq] at m1
    have m3 := Int.le_trans m1 m2
    have hL : (a.num * b.den) * c.den = (a.num * c.den) * b.den := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
    have hR : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]
    rw [hL, hR] at m3
    exact Int.le_of_mul_le_mul_right m3 hd)
  le_antisymm := fun x y => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    apply Quotient.sound
    exact Int.le_antisymm h1 h2)
  le_total := fun x y => Quotient.inductionOn₂ x y (fun a b => Int.le_total _ _)
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun x y z => Quotient.inductionOn₃ x y z (fun a b c h => by
    change a.num * b.den ≤ b.num * a.den at h
    change (c.num * a.den + a.num * c.den) * ((c.den * b.den : Nat) : Int) ≤
           (c.num * b.den + b.num * c.den) * ((c.den * a.den : Nat) : Int)
    push_cast
    rw [Int.add_mul, Int.add_mul]
    have hc_eq : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (a.den : Int), Int.mul_comm (a.den : Int) (c.den : Int),
          Int.mul_assoc (c.den : Int), Int.mul_comm (a.den : Int) (b.den : Int),
          ← Int.mul_assoc (c.den : Int), Int.mul_comm (c.den : Int) (b.den : Int), Int.mul_assoc (b.den : Int)]
    rw [hc_eq]
    have hcc : (0 : Int) ≤ (c.den : Int) * c.den := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hm := Int.mul_le_mul_of_nonneg_right h hcc
    have hL : a.num * c.den * (c.den * b.den) = a.num * b.den * (c.den * c.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int),
          ← Int.mul_assoc (c.den : Int), Int.mul_comm (c.den : Int) (b.den : Int), Int.mul_assoc (b.den : Int)]
    have hR : b.num * c.den * (c.den * a.den) = b.num * a.den * (c.den * c.den) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (c.den : Int) (a.den : Int),
          ← Int.mul_assoc (c.den : Int), Int.mul_comm (c.den : Int) (a.den : Int), Int.mul_assoc (a.den : Int)]
    rw [hL, hR]
    exact Int.add_le_add_left hm _)
  mul_nonneg := fun x y => Quotient.inductionOn₂ x y (fun a b ha hb => by
    change (0 : Int) * a.den ≤ a.num * 1 at ha
    change (0 : Int) * b.den ≤ b.num * 1 at hb
    change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * 1
    simp only [Int.zero_mul, Int.mul_one] at ha hb ⊢
    exact Int.mul_nonneg ha hb)
  archimedean := fun x => Quotient.inductionOn x (fun a => by
    let n : Nat := a.num.natAbs + 1
    refine ⟨n, ?_⟩
    rw [qOfNat_eq n]
    refine ⟨?_, ?_⟩
    · change a.num * 1 ≤ (n : Int) * a.den
      have hd : (1 : Int) ≤ a.den := Int.ofNat_le.mpr a.den_pos
      have h1 : a.num ≤ (n : Int) := by dsimp [n]; omega
      have h2 : (n : Int) ≤ (n : Int) * a.den := by
        have := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg n)
        rwa [Int.mul_one] at this
      rw [Int.mul_one]
      exact Int.le_trans h1 h2
    · change ¬ ((n : Int) * a.den ≤ a.num * 1)
      have hd : (1 : Int) ≤ a.den := Int.ofNat_le.mpr a.den_pos
      have h1 : a.num < (n : Int) := by dsimp [n]; omega
      have h2 : (n : Int) ≤ (n : Int) * a.den := by
        have := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg n)
        rwa [Int.mul_one] at this
      rw [Int.mul_one]
      omega)

/-- Concrete specialization on QField verifying non-vacuity of the main theorem. -/
theorem problem22_no_basis_QField {m : Nat} (hm : 2 ≤ m) :
    ¬ ∃ (t : Nat) (f : Fin t → QPoly m QField),
        IsCompleteClosedIntervalSystem (fun n V => (f n).eval V) :=
  problem22_no_basis hm

end QSOProblem22

/-! ## Section 8: Axiom Audit -/

#print axioms QSOProblem22.no_complete_continuous_closed_interval_system
#print axioms QSOProblem22.problem22_no_finite_complete_poly_system
#print axioms QSOProblem22.problem22_no_fixed_interval_system
#print axioms QSOProblem22.problem22_no_complete_continuous_invariant_system
#print axioms QSOProblem22.problem22_no_finite_complete_poly_invariant_system
#print axioms QSOProblem22.problem22_no_basis
#print axioms QSOProblem22.problem22_no_basis_QField

