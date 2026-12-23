/-
  FORM-21871 (Part 1): Resolution of Open Questions 4 and 6 of
  E. Csaki and A. Foldes, "Some Open Questions About the Anisotropic Random Walks",
  Entropy 2024, 26(12), 1082 (https://doi.org/10.3390/e26121082).

  Main results proved in pure Lean 4 (v4.36.0, Init-only, zero imports, zero custom axioms):
  1. `syndetic_satisfies_condition_iii` (Question 4):
     Every uniformly elliptic, syndetic (bounded-gap non-half) anisotropic random walk
     satisfies Stenlund's Condition (iii) / (A4) of Theorem 15, with explicit bounds.
  2. `periodic_satisfies_condition_iii` & `periodic_satisfies_all_theorem15_conditions` (Question 6):
     Every periodic anisotropic random walk satisfies Conditions (i), (ii), and (iii) of
     Theorem 15; hence every periodic walk is periodic-like, and Theorem 15 strictly
     generalizes Theorem 12.
-/

namespace AnisotropicWalk

/-! ## Section 1: Linearly Ordered Field Interface and Derived Lemmas -/

class LinearOrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_comm : ∀ a b : R, add a b = add b a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)

section FieldOps
variable {R : Type} [LinearOrderedField R]

abbrev fZero : R := LinearOrderedField.zero
abbrev fOne : R := LinearOrderedField.one
abbrev fAdd (a b : R) : R := LinearOrderedField.add a b
abbrev fNeg (a : R) : R := LinearOrderedField.neg a
abbrev fSub (a b : R) : R := LinearOrderedField.add a (LinearOrderedField.neg b)
abbrev fMul (a b : R) : R := LinearOrderedField.mul a b
abbrev fInv (a : R) : R := LinearOrderedField.inv a
abbrev fDiv (a b : R) : R := LinearOrderedField.mul a (LinearOrderedField.inv b)
abbrev fLe (a b : R) : Prop := LinearOrderedField.le a b
abbrev fLt (a b : R) : Prop := LinearOrderedField.lt a b

instance : Zero R := ⟨fZero⟩
instance : One R := ⟨fOne⟩
instance : Add R := ⟨fAdd⟩
instance : Neg R := ⟨fNeg⟩
instance : Sub R := ⟨fSub⟩
instance : Mul R := ⟨fMul⟩
instance : Div R := ⟨fDiv⟩
instance : LE R := ⟨fLe⟩
instance : LT R := ⟨fLt⟩

def ofNatR : Nat → R
  | 0 => 0
  | n + 1 => ofNatR n + 1

def fSq (a : R) : R := a * a

noncomputable def fAbs (a : R) : R :=
  if Classical.propDecidable (0 ≤ a) |>.decide then a else -a

-- Basic ring identities
theorem fadd_assoc (a b c : R) : a + b + c = a + (b + c) := LinearOrderedField.add_assoc a b c
theorem fzero_add (a : R) : (0 : R) + a = a := LinearOrderedField.zero_add a
theorem fadd_comm (a b : R) : a + b = b + a := LinearOrderedField.add_comm a b
theorem fadd_zero (a : R) : a + 0 = a := by rw [fadd_comm, fzero_add]
theorem fadd_neg_cancel (a : R) : a + -a = 0 := LinearOrderedField.add_neg_cancel a
theorem fneg_add_cancel (a : R) : -a + a = 0 := by rw [fadd_comm, fadd_neg_cancel]
theorem fsub_eq_add_neg (a b : R) : a - b = a + -b := rfl
theorem fsub_self (a : R) : a - a = 0 := fadd_neg_cancel a

theorem fadd_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← fadd_assoc, ← fadd_assoc, fneg_add_cancel, fzero_add, fzero_add] at h1
  exact h1

theorem fadd_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [fadd_comm a c, fadd_comm b c] at h
  exact fadd_left_cancel h

theorem fneg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply fadd_left_cancel (a := a)
  rw [fadd_neg_cancel, h]

theorem fneg_neg (a : R) : -(-a) = a := fneg_eq_of_add_eq_zero (fneg_add_cancel a)
theorem fneg_zero : -(0 : R) = 0 := fneg_eq_of_add_eq_zero (fzero_add 0)

theorem fneg_add (a b : R) : -(a + b) = -a + -b := by
  apply fneg_eq_of_add_eq_zero
  rw [fadd_assoc, ← fadd_assoc b (-a) (-b), fadd_comm b (-a), fadd_assoc (-a) b (-b),
      fadd_neg_cancel, fadd_zero, fadd_neg_cancel]

theorem fsub_zero (a : R) : a - 0 = a := by rw [fsub_eq_add_neg, fneg_zero, fadd_zero]
theorem fzero_sub (a : R) : 0 - a = -a := by rw [fsub_eq_add_neg, fzero_add]
theorem fsub_add_cancel (a b : R) : a - b + b = a := by
  rw [fsub_eq_add_neg, fadd_assoc, fneg_add_cancel, fadd_zero]
theorem fadd_sub_cancel (a b : R) : a + b - b = a := by
  rw [fsub_eq_add_neg, fadd_assoc, fadd_neg_cancel, fadd_zero]
theorem fneg_sub (a b : R) : -(a - b) = b - a := by
  rw [fsub_eq_add_neg, fneg_add, fneg_neg, fadd_comm, fsub_eq_add_neg]

theorem fmul_assoc (a b c : R) : a * b * c = a * (b * c) := LinearOrderedField.mul_assoc a b c
theorem fone_mul (a : R) : (1 : R) * a = a := LinearOrderedField.one_mul a
theorem fmul_comm (a b : R) : a * b = b * a := LinearOrderedField.mul_comm a b
theorem fmul_one (a : R) : a * 1 = a := by rw [fmul_comm, fone_mul]
theorem fleft_distrib (a b c : R) : a * (b + c) = a * b + a * c := LinearOrderedField.left_distrib a b c
theorem fright_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

theorem fmul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← fleft_distrib, fzero_add, fadd_zero]
  exact fadd_left_cancel h

theorem fzero_mul (a : R) : (0 : R) * a = 0 := by rw [fmul_comm, fmul_zero]

theorem fmul_neg (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply fneg_eq_of_add_eq_zero
  rw [← fleft_distrib, fadd_neg_cancel, fmul_zero]

theorem fneg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [fmul_comm, fmul_neg, fmul_comm]

theorem fneg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [fneg_mul, fmul_neg, fneg_neg]

theorem fmul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [fsub_eq_add_neg, fleft_distrib, fmul_neg, fsub_eq_add_neg]

theorem fsub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [fsub_eq_add_neg, fright_distrib, fneg_mul, fsub_eq_add_neg]

theorem fmul_inv_cancel {a : R} (ha : a ≠ 0) : a * fInv a = 1 :=
  LinearOrderedField.mul_inv_cancel a ha

theorem finv_mul_cancel {a : R} (ha : a ≠ 0) : fInv a * a = 1 := by
  rw [fmul_comm, fmul_inv_cancel ha]

theorem fdiv_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  change a * fInv b * b = a
  rw [fmul_assoc, finv_mul_cancel hb, fmul_one]

theorem fmul_div_cancel {a b : R} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [fmul_comm, fdiv_mul_cancel hb]

theorem fdiv_self {a : R} (ha : a ≠ 0) : a / a = 1 := fmul_inv_cancel ha

theorem fone_div (a : R) : (1 : R) / a = fInv a := fone_mul (fInv a)

theorem fmul_div_assoc (a b c : R) : a * (b / c) = (a * b) / c := by
  change a * (b * fInv c) = (a * b) * fInv c
  rw [fmul_assoc]

theorem fdiv_add_div_same (a b c : R) : a / c + b / c = (a + b) / c := by
  change a * fInv c + b * fInv c = (a + b) * fInv c
  rw [fright_distrib]

theorem fdiv_sub_div_same (a b c : R) : a / c - b / c = (a - b) / c := by
  change a * fInv c - b * fInv c = (a - b) * fInv c
  rw [fsub_mul]

theorem fmul_eq_zero_iff {a b : R} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 : fInv a * (a * b) = fInv a * 0 := congrArg (fun x => fInv a * x) h
      rw [← fmul_assoc, finv_mul_cancel ha, fone_mul, fmul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, fzero_mul]
    | inr hb => rw [hb, fmul_zero]

-- Order lemmas
theorem fle_refl (a : R) : a ≤ a := LinearOrderedField.le_refl a
theorem fle_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  LinearOrderedField.le_trans a b c h1 h2
theorem fle_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  LinearOrderedField.le_antisymm a b h1 h2
theorem fle_total (a b : R) : a ≤ b ∨ b ≤ a := LinearOrderedField.le_total a b
theorem flt_iff_le_not_le {a b : R} : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  LinearOrderedField.lt_iff_le_not_le a b

theorem flt_irrefl (a : R) : ¬ (a < a) := by
  intro h
  exact (flt_iff_le_not_le.mp h).2 (fle_refl a)

theorem fle_of_lt {a b : R} (h : a < b) : a ≤ b := (flt_iff_le_not_le.mp h).1
theorem fne_of_lt {a b : R} (h : a < b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact flt_irrefl b h

theorem fne_of_gt {a b : R} (h : b < a) : a ≠ b := fun heq => fne_of_lt h heq.symm

theorem flt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [flt_iff_le_not_le] at h2 ⊢
  exact ⟨fle_trans h1 h2.1, fun hca => h2.2 (fle_trans hca h1)⟩

theorem flt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [flt_iff_le_not_le] at h1 ⊢
  exact ⟨fle_trans h1.1 h2, fun hca => h1.2 (fle_trans h2 hca)⟩

theorem flt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  flt_of_lt_of_le h1 (fle_of_lt h2)

theorem fnot_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) := (flt_iff_le_not_le.mp h).2

theorem flt_or_ge (a b : R) : a < b ∨ b ≤ a := by
  cases fle_total a b with
  | inl h =>
    by_cases hba : b ≤ a
    · exact Or.inr hba
    · exact Or.inl (flt_iff_le_not_le.mpr ⟨h, hba⟩)
  | inr h => exact Or.inr h

theorem fadd_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b :=
  LinearOrderedField.add_le_add_left a b c h

theorem fadd_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [fadd_comm a c, fadd_comm b c]
  exact fadd_le_add_left h c

theorem fadd_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  fle_trans (fadd_le_add_right h1 c) (fadd_le_add_left h2 b)

theorem fadd_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [flt_iff_le_not_le] at h ⊢
  refine ⟨fadd_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have h1 := fadd_le_add_left hle (-c)
  rw [← fadd_assoc, ← fadd_assoc, fneg_add_cancel, fzero_add, fzero_add] at h1
  exact h1

theorem fadd_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [fadd_comm a c, fadd_comm b c]
  exact fadd_lt_add_left h c

theorem fadd_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  flt_trans (fadd_lt_add_right h1 c) (fadd_lt_add_left h2 b)

theorem fadd_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := fadd_le_add ha hb
  rw [fzero_add] at h
  exact h

theorem fadd_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := fadd_lt_add ha hb
  rw [fzero_add] at h
  exact h

theorem fadd_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := fadd_le_add_left hb a
  rw [fadd_zero] at h
  exact flt_of_lt_of_le ha h

theorem fsub_nonneg {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := fadd_le_add_right h b
    rw [fzero_add, fsub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := fadd_le_add_right h (-b)
    rw [fadd_neg_cancel] at h1
    exact h1

theorem fsub_pos {a b : R} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := fadd_lt_add_right h b
    rw [fzero_add, fsub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := fadd_lt_add_right h (-b)
    rw [fadd_neg_cancel] at h1
    exact h1

theorem fneg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := fsub_nonneg.mpr h
  rw [fzero_sub] at h1
  exact h1

theorem fneg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := fsub_nonneg.mpr h
  have h2 := fadd_le_add_left h1 (-b)
  rw [fadd_zero, fsub_eq_add_neg, ← fadd_assoc, fneg_add_cancel, fzero_add] at h2
  exact h2

theorem fmul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  LinearOrderedField.mul_nonneg a b ha hb

theorem fmul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hle : 0 ≤ a * b := fmul_nonneg (fle_of_lt ha) (fle_of_lt hb)
  rw [flt_iff_le_not_le]
  refine ⟨hle, fun hba => ?_⟩
  have hzero : a * b = 0 := fle_antisymm hba hle
  cases fmul_eq_zero_iff.mp hzero with
  | inl h => exact fne_of_gt ha h
  | inr h => exact fne_of_gt hb h

theorem fmul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← fsub_nonneg, ← fmul_sub]
  exact fmul_nonneg hc (fsub_nonneg.mpr h)

theorem fmul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [fmul_comm a c, fmul_comm b c]
  exact fmul_le_mul_of_nonneg_left h hc

theorem fmul_le_mul {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  fle_trans (fmul_le_mul_of_nonneg_right h1 hc) (fmul_le_mul_of_nonneg_left h2 hb)

theorem fsq_nonneg (a : R) : 0 ≤ a * a := by
  cases fle_total 0 a with
  | inl h => exact fmul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := fneg_nonneg_of_nonpos h
    have h2 : 0 ≤ (-a) * (-a) := fmul_nonneg hn hn
    rw [fneg_mul_neg] at h2
    exact h2

theorem fzero_lt_one : (0 : R) < 1 := by
  have hle : (0 : R) ≤ 1 := by
    have h := fsq_nonneg (1 : R)
    rw [fone_mul] at h
    exact h
  rw [flt_iff_le_not_le]
  exact ⟨hle, fun h10 => LinearOrderedField.zero_ne_one (fle_antisymm hle h10)⟩

theorem ftwo_pos : (0 : R) < (1 : R) + 1 := fadd_pos fzero_lt_one fzero_lt_one
theorem ftwo_ne_zero : (1 : R) + 1 ≠ 0 := fne_of_gt ftwo_pos

theorem finv_pos {a : R} (ha : 0 < a) : 0 < fInv a := by
  cases flt_or_ge 0 (fInv a) with
  | inl h => exact h
  | inr h =>
    have hn : 0 ≤ -(fInv a) := fneg_nonneg_of_nonpos h
    have hm : 0 ≤ a * -(fInv a) := fmul_nonneg (fle_of_lt ha) hn
    rw [fmul_neg, fmul_inv_cancel (fne_of_gt ha)] at hm
    have h1 : (1 : R) ≤ 0 := by
      have := fadd_le_add_left hm 1
      rw [fadd_zero, fadd_neg_cancel] at this
      exact this
    exact False.elim (fnot_le_of_lt fzero_lt_one h1)

theorem fdiv_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  fmul_pos ha (finv_pos hb)

theorem fdiv_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  fmul_nonneg ha (fle_of_lt (finv_pos hb))

theorem fdiv_le_div_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  fmul_le_mul_of_nonneg_right h (fle_of_lt (finv_pos hc))

theorem finv_le_inv {a b : R} (ha : 0 < a) (h : a ≤ b) : fInv b ≤ fInv a := by
  have hb : 0 < b := flt_of_lt_of_le ha h
  have h1 := fmul_le_mul_of_nonneg_left h (fle_of_lt (finv_pos ha))
  rw [finv_mul_cancel (fne_of_gt ha)] at h1
  have h2 := fmul_le_mul_of_nonneg_right h1 (fle_of_lt (finv_pos hb))
  rw [fone_mul, fmul_assoc, fmul_inv_cancel (fne_of_gt hb), fmul_one] at h2
  exact h2

theorem fle_of_mul_le_mul_left {a b c : R} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  have h1 := fmul_le_mul_of_nonneg_left h (fle_of_lt (finv_pos hc))
  rw [← fmul_assoc, ← fmul_assoc, finv_mul_cancel (fne_of_gt hc), fone_mul, fone_mul] at h1
  exact h1

theorem fle_of_mul_le_mul_right {a b c : R} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rw [fmul_comm a c, fmul_comm b c] at h
  exact fle_of_mul_le_mul_left h hc

theorem fofNat_nonneg (n : Nat) : (0 : R) ≤ ofNatR n := by
  induction n with
  | zero => exact fle_refl 0
  | succ k ih => exact fadd_nonneg ih (fle_of_lt fzero_lt_one)

theorem fofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNatR n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k =>
    exact flt_of_lt_of_le fzero_lt_one (by
      have h := fadd_le_add_right (fofNat_nonneg k) (1 : R)
      rw [fzero_add] at h
      exact h)

theorem fofNat_add (m n : Nat) : (ofNatR (m + n) : R) = ofNatR m + ofNatR n := by
  induction n with
  | zero => simp [ofNatR, fadd_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    change ofNatR (m + k) + 1 = ofNatR m + (ofNatR k + 1)
    rw [ih, fadd_assoc]

theorem fofNat_le_ofNat {m n : Nat} (h : m ≤ n) : (ofNatR m : R) ≤ ofNatR n := by
  have hk : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  rw [hk, fofNat_add]
  have h1 := fadd_le_add_left (fofNat_nonneg (R := R) (n - m)) (ofNatR m)
  rw [fadd_zero] at h1
  exact h1

theorem fhalf_pos : (0 : R) < (1 : R) / ((1 : R) + 1) :=
  fdiv_pos fzero_lt_one ftwo_pos

theorem ftwo_mul_half : ((1 : R) + 1) * ((1 : R) / ((1 : R) + 1)) = 1 :=
  fmul_div_cancel ftwo_ne_zero

theorem fsq_add_le (a b : R) : (a + b) * (a + b) ≤ ((1 : R) + 1) * (a * a) + ((1 : R) + 1) * (b * b) := by
  rw [← fsub_nonneg]
  have h : ((1 : R) + 1) * (a * a) + ((1 : R) + 1) * (b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
    rw [fright_distrib 1 1 (a * a), fone_mul, fright_distrib 1 1 (b * b), fone_mul]
    rw [fleft_distrib, fright_distrib, fright_distrib, fmul_comm b a]
    rw [fsub_mul, fmul_sub, fmul_sub, fmul_comm b a]
    -- Both sides equal a*a + b*b - a*b - a*b
    -- Simplify cleanly via add_right_cancel
    apply fadd_right_cancel (c := (a * a + a * b) + (a * b + b * b))
    rw [fsub_add_cancel]
    -- Show: (a*a - a*b) - (a*b - b*b) + ((a*a + a*b) + (a*b + b*b)) = (a*a + a*a) + (b*b + b*b)
    have hstep1 : (a * a - a * b) - (a * b - b * b) = a * a + (- (a * b)) + (- (a * b)) + b * b := by
      rw [fsub_eq_add_neg, fsub_eq_add_neg, fneg_sub, fsub_eq_add_neg, fadd_assoc,
          fadd_comm (b * b) (-(a * b)), ← fadd_assoc, ← fadd_assoc]
    rw [hstep1]
    -- Rearrange sums
    rw [fadd_assoc (a * a + -(a * b) + -(a * b)) (b * b)]
    rw [← fadd_assoc (b * b) (a * a + a * b) (a * b + b * b)]
    rw [fadd_comm (b * b) (a * a + a * b)]
    rw [fadd_assoc (a * a + a * b) (b * b) (a * b + b * b)]
    rw [← fadd_assoc (a * a + -(a * b) + -(a * b)) (a * a + a * b)]
    rw [fadd_assoc (a * a + -(a * b)) (-(a * b)) (a * a + a * b)]
    rw [fadd_comm (a * a) (a * b), ← fadd_assoc (-(a * b)) (a * b) (a * a), fneg_add_cancel, fzero_add]
    rw [fadd_assoc (a * a + -(a * b)) (a * a) (b * b + (a * b + b * b))]
    rw [fadd_comm (b * b) (a * b + b * b), fadd_assoc (a * b) (b * b) (b * b)]
    rw [← fadd_assoc (a * a + -(a * b)) (a * a) (a * b + (b * b + b * b))]
    rw [fadd_assoc (a * a) (-(a * b)) (a * a)]
    rw [fadd_comm (-(a * b)) (a * a), ← fadd_assoc (a * a) (a * a) (-(a * b))]
    rw [fadd_assoc (a * a + a * a) (-(a * b)) (a * b + (b * b + b * b))]
    rw [← fadd_assoc (-(a * b)) (a * b) (b * b + b * b), fneg_add_cancel, fzero_add]
  rw [h]
  exact fsq_nonneg (a - b)

theorem fAbs_nonneg (a : R) : 0 ≤ fAbs a := by
  unfold fAbs
  by_cases h : 0 ≤ a
  · simp [h]
  · simp [h]
    cases fle_total 0 a with
    | inl h0 => exact False.elim (h h0)
    | inr ha => exact fneg_nonneg_of_nonpos ha

theorem fAbs_sq (a : R) : fAbs a * fAbs a = a * a := by
  unfold fAbs
  by_cases h : 0 ≤ a
  · simp [h]
  · simp [h, fneg_mul_neg]

theorem fle_fAbs (a : R) : a ≤ fAbs a := by
  unfold fAbs
  by_cases h : 0 ≤ a
  · simp [h, fle_refl]
  · simp [h]
    cases fle_total 0 a with
    | inl h0 => exact False.elim (h h0)
    | inr ha => exact fle_trans ha (fneg_nonneg_of_nonpos ha)

theorem fneg_le_fAbs (a : R) : -a ≤ fAbs a := by
  unfold fAbs
  by_cases h : 0 ≤ a
  · simp [h]
    have hn : -a ≤ 0 := by
      have := fneg_le_neg h
      rw [fneg_zero] at this
      exact this
    exact fle_trans hn h
  · simp [h, fle_refl]

theorem fAbs_of_nonneg {a : R} (h : 0 ≤ a) : fAbs a = a := by
  unfold fAbs; simp [h]

theorem fAbs_mul (a b : R) : fAbs (a * b) = fAbs a * fAbs b := by
  have hsq : fAbs (a * b) * fAbs (a * b) = (fAbs a * fAbs b) * (fAbs a * fAbs b) := by
    rw [fAbs_sq]
    rw [fmul_assoc (fAbs a) (fAbs b), ← fmul_assoc (fAbs b) (fAbs a) (fAbs b),
        fmul_comm (fAbs b) (fAbs a), fmul_assoc (fAbs a) (fAbs b) (fAbs b),
        ← fmul_assoc (fAbs a) (fAbs a), fAbs_sq, fAbs_sq]
    rw [fmul_assoc a b (a * b), ← fmul_assoc b a b, fmul_comm b a,
        fmul_assoc a b b, ← fmul_assoc a a]
  have h1 := fAbs_nonneg (a * b)
  have h2 := fmul_nonneg (fAbs_nonneg a) (fAbs_nonneg b)
  have hdiff : (fAbs (a * b) - fAbs a * fAbs b) * (fAbs (a * b) + fAbs a * fAbs b) = 0 := by
    rw [fsub_mul, fleft_distrib, fleft_distrib, fmul_comm (fAbs a * fAbs b) (fAbs (a * b))]
    rw [hsq]
    let hx := (fAbs a * fAbs b) * (fAbs a * fAbs b)
    let hy := fAbs (a * b) * (fAbs a * fAbs b)
    change (hx + hy) - (hy + hx) = 0
    rw [fsub_eq_add_neg, fneg_add, fadd_assoc, ← fadd_assoc hy (-hy), fadd_neg_cancel, fzero_add,
        fadd_neg_cancel]
  cases fmul_eq_zero_iff.mp hdiff with
  | inl hd =>
    have := congrArg (fun x => x + fAbs a * fAbs b) hd
    rw [fsub_add_cancel, fzero_add] at this
    exact this
  | inr hs =>
    have hle1 : fAbs (a * b) ≤ 0 := by
      have := fadd_le_add_left h2 (fAbs (a * b))
      rw [fadd_zero, hs] at this
      exact this
    have hz1 : fAbs (a * b) = 0 := fle_antisymm hle1 h1
    have hz2 : fAbs a * fAbs b = 0 := by
      rw [hz1, fzero_add] at hs
      exact hs
    rw [hz1, hz2]

end FieldOps

/-! ## Section 2: Finite Sums over Integers and Cauchy-Schwarz -/

section FiniteSums
variable {R : Type} [LinearOrderedField R]

def sumInt (lo : Int) : Nat → (Int → R) → R
  | 0, _ => 0
  | n + 1, f => sumInt lo n f + f (lo + (n : Int))

def sumSym (M : Nat) (f : Int → R) : R :=
  sumInt (-(M : Int)) (2 * M + 1) f

theorem sumInt_zero (lo : Int) (f : Int → R) : sumInt lo 0 f = 0 := rfl

theorem sumInt_succ (lo : Int) (n : Nat) (f : Int → R) :
    sumInt lo (n + 1) f = sumInt lo n f + f (lo + (n : Int)) := rfl

theorem sumInt_congr {lo : Int} {n : Nat} {f g : Int → R}
    (h : ∀ i : Nat, i < n → f (lo + (i : Int)) = g (lo + (i : Int))) :
    sumInt lo n f = sumInt lo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    rw [h k (Nat.lt_succ_self k)]

theorem sumInt_const_zero (lo : Int) (n : Nat) : sumInt lo n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumInt_succ, ih, fzero_add]

theorem sumInt_add (lo : Int) (n : Nat) (f g : Int → R) :
    sumInt lo n (fun k => f k + g k) = sumInt lo n f + sumInt lo n g := by
  induction n with
  | zero => simp [sumInt_zero, fzero_add]
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]
    rw [fadd_assoc, fadd_assoc, ← fadd_assoc (sumInt lo k g), fadd_comm (sumInt lo k g),
        fadd_assoc]

theorem sumInt_sub (lo : Int) (n : Nat) (f g : Int → R) :
    sumInt lo n (fun k => f k - g k) = sumInt lo n f - sumInt lo n g := by
  induction n with
  | zero => simp [sumInt_zero, fsub_self]
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]
    rw [fsub_eq_add_neg, fsub_eq_add_neg, fsub_eq_add_neg, fneg_add]
    rw [fadd_assoc, fadd_assoc, ← fadd_assoc (-sumInt lo k g), fadd_comm (-sumInt lo k g),
        fadd_assoc]

theorem sumInt_mul_left (lo : Int) (n : Nat) (c : R) (f : Int → R) :
    sumInt lo n (fun k => c * f k) = c * sumInt lo n f := by
  induction n with
  | zero => simp [sumInt_zero, fmul_zero]
  | succ k ih => rw [sumInt_succ, sumInt_succ, ih, fleft_distrib]

theorem sumInt_mul_right (lo : Int) (n : Nat) (c : R) (f : Int → R) :
    sumInt lo n (fun k => f k * c) = sumInt lo n f * c := by
  induction n with
  | zero => simp [sumInt_zero, fzero_mul]
  | succ k ih => rw [sumInt_succ, sumInt_succ, ih, fright_distrib]

theorem sumInt_le {lo : Int} {n : Nat} {f g : Int → R}
    (h : ∀ i : Nat, i < n → f (lo + (i : Int)) ≤ g (lo + (i : Int))) :
    sumInt lo n f ≤ sumInt lo n g := by
  induction n with
  | zero => exact fle_refl 0
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ]
    exact fadd_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumInt_nonneg {lo : Int} {n : Nat} {f : Int → R}
    (h : ∀ i : Nat, i < n → 0 ≤ f (lo + (i : Int))) :
    0 ≤ sumInt lo n f := by
  rw [← sumInt_const_zero lo n]
  exact sumInt_le h

theorem sumInt_split (lo : Int) (m n : Nat) (f : Int → R) :
    sumInt lo (m + n) f = sumInt lo m f + sumInt (lo + (m : Int)) n f := by
  induction n with
  | zero => simp [sumInt_zero, fadd_zero]
  | succ k ih =>
    rw [Nat.add_succ, sumInt_succ, sumInt_succ, ih, fadd_assoc]
    have hidx : lo + ((m + k : Nat) : Int) = lo + (m : Int) + (k : Int) := by omega
    rw [hidx]

theorem sumInt_succ_left (lo : Int) (n : Nat) (f : Int → R) :
    sumInt lo (n + 1) f = f lo + sumInt (lo + 1) n f := by
  have h := sumInt_split lo 1 n f
  rw [Nat.add_comm] at h
  rw [h]
  simp [sumInt, fzero_add]

theorem sumInt_shift (lo : Int) (n : Nat) (f : Int → R) :
    sumInt (lo + 1) n f = sumInt lo n (fun k => f (k + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, ih]
    have hidx : lo + 1 + (k : Int) = lo + (k : Int) + 1 := by omega
    rw [hidx]

theorem sumInt_telescope (lo : Int) (n : Nat) (g : Int → R) :
    sumInt lo n (fun k => g (k + 1) - g k) = g (lo + (n : Int)) - g lo := by
  induction n with
  | zero =>
    simp [sumInt_zero, fsub_self]
  | succ k ih =>
    rw [sumInt_succ, ih]
    have hidx : lo + ((k + 1 : Nat) : Int) = lo + (k : Int) + 1 := by omega
    rw [hidx]
    rw [fsub_eq_add_neg, fsub_eq_add_neg, fsub_eq_add_neg]
    rw [fadd_comm (g (lo + (k : Int))) (-g lo), fadd_assoc,
        fadd_comm (g (lo + (k : Int) + 1)) (-g (lo + (k : Int))),
        ← fadd_assoc (g (lo + (k : Int))), fadd_neg_cancel, fzero_add, fadd_comm]

theorem sumInt_const (lo : Int) (n : Nat) (c : R) :
    sumInt lo n (fun _ => c) = ofNatR n * c := by
  induction n with
  | zero => simp [sumInt_zero, ofNatR, fzero_mul]
  | succ k ih =>
    rw [sumInt_succ, ih]
    change ofNatR k * c + c = (ofNatR k + 1) * c
    rw [fright_distrib, fone_mul]

-- Cauchy-Schwarz for finite sums: (∑ f_i g_i)^2 ≤ (∑ f_i^2)(∑ g_i^2)
theorem sumInt_cauchy_schwarz (lo : Int) (n : Nat) (f g : Int → R) :
    (sumInt lo n (fun k => f k * g k)) * (sumInt lo n (fun k => f k * g k)) ≤
    (sumInt lo n (fun k => f k * f k)) * (sumInt lo n (fun k => g k * g k)) := by
  induction n with
  | zero =>
    simp [sumInt_zero, fmul_zero]
    exact fle_refl 0
  | succ k ih =>
    rw [sumInt_succ, sumInt_succ, sumInt_succ]
    have hA : 0 ≤ sumInt lo k (fun j => f j * f j) := sumInt_nonneg (fun _ _ => fsq_nonneg _)
    have hB : 0 ≤ sumInt lo k (fun j => g j * g j) := sumInt_nonneg (fun _ _ => fsq_nonneg _)
    generalize sumInt lo k (fun j => f j * g j) = S at ih ⊢
    generalize sumInt lo k (fun j => f j * f j) = A at ih hA ⊢
    generalize sumInt lo k (fun j => g j * g j) = B at ih hB ⊢
    generalize f (lo + (k : Int)) = x
    generalize g (lo + (k : Int)) = y
    rw [← fsub_nonneg]
    have hdiff : (A + x * x) * (B + y * y) - (S + x * y) * (S + x * y) =
        (A * B - S * S) + (A * (y * y) + B * (x * x) - ((1 : R) + 1) * (S * (x * y))) := by
      rw [fleft_distrib, fright_distrib, fright_distrib]
      rw [fleft_distrib, fright_distrib, fright_distrib]
      rw [fright_distrib 1 1 (S * (x * y)), fone_mul]
      have hxy : (x * x) * (y * y) = (x * y) * (x * y) := by
        rw [fmul_assoc, ← fmul_assoc x y y, fmul_comm x y, fmul_assoc y x y, ← fmul_assoc x y,
            fmul_comm x y]
      have hsxy : (x * y) * S = S * (x * y) := fmul_comm _ _
      rw [hxy, hsxy]
      apply fadd_right_cancel (c := (S * S + S * (x * y)) + (S * (x * y) + (x * y) * (x * y)))
      rw [fsub_add_cancel]
      generalize S * (x * y) = T1
      generalize (x * y) * (x * y) = T2
      rw [fsub_eq_add_neg (A * B), fsub_eq_add_neg (A * (y * y) + B * (x * x)), fneg_add]
      rw [fadd_assoc (A * B + -(S * S))]
      rw [fadd_assoc (A * (y * y) + B * (x * x)) (-T1 + -T1)]
      rw [← fadd_assoc (-T1 + -T1) (S * S + T1) (T1 + T2)]
      rw [fadd_comm (S * S) T1, fadd_assoc (-T1) (-T1) (T1 + S * S),
          ← fadd_assoc (-T1) T1 (S * S), fneg_add_cancel, fzero_add]
      rw [fadd_assoc (-T1) (S * S) (T1 + T2), fadd_comm (S * S) (T1 + T2),
          ← fadd_assoc (-T1) (T1 + T2) (S * S), ← fadd_assoc (-T1) T1 T2,
          fneg_add_cancel, fzero_add]
      rw [fadd_comm T2 (S * S), ← fadd_assoc (A * (y * y) + B * (x * x)) (S * S) T2]
      rw [fadd_comm (A * (y * y) + B * (x * x)) (S * S)]
      rw [← fadd_assoc (A * B + -(S * S)) (S * S + (A * (y * y) + B * (x * x))) T2]
      rw [← fadd_assoc (A * B + -(S * S)) (S * S) (A * (y * y) + B * (x * x))]
      rw [fadd_assoc (A * B) (-(S * S)) (S * S), fneg_add_cancel, fadd_zero]
      rw [fadd_assoc (A * B) (A * (y * y) + B * (x * x)) T2,
          fadd_assoc (A * (y * y)) (B * (x * x)) T2,
          fadd_comm (A * (y * y)) (B * (x * x) + T2),
          fadd_assoc (B * (x * x)) T2 (A * (y * y)),
          fadd_comm T2 (A * (y * y)),
          ← fadd_assoc (A * B) (B * (x * x)) (A * (y * y) + T2),
          fmul_comm B (x * x)]
    rw [hdiff]
    have hAB : 0 ≤ A * B - S * S := fsub_nonneg.mpr ih
    apply fadd_nonneg hAB
    cases flt_or_ge 0 A with
    | inl hApos =>
      apply fle_of_mul_le_mul_left (c := A) _ hApos
      rw [fmul_zero]
      have hquad : A * (A * (y * y) + B * (x * x) - ((1 : R) + 1) * (S * (x * y))) =
          (A * y - S * x) * (A * y - S * x) + (A * B - S * S) * (x * x) := by
        rw [fmul_sub, fleft_distrib, fsub_mul, fmul_sub, fmul_sub, fsub_mul]
        rw [fright_distrib 1 1 (S * (x * y)), fone_mul, fleft_distrib]
        have h1 : A * (A * (y * y)) = (A * y) * (A * y) := by
          rw [fmul_assoc, ← fmul_assoc A y y, fmul_comm A y, fmul_assoc y A y,
              fmul_comm A y, ← fmul_assoc A y (y * A), fmul_comm y A]
        have h2 : A * (B * (x * x)) = (A * B) * (x * x) := by rw [fmul_assoc]
        have h3 : (S * x) * (S * x) = (S * S) * (x * x) := by
          rw [fmul_assoc, ← fmul_assoc x S x, fmul_comm x S, fmul_assoc S x x, ← fmul_assoc]
        have h4 : (A * y) * (S * x) = A * (S * (x * y)) := by
          rw [fmul_assoc, ← fmul_assoc y S x, fmul_comm y S, fmul_assoc S y x, fmul_comm y x]
        have h5 : (S * x) * (A * y) = A * (S * (x * y)) := by rw [fmul_comm, h4]
        rw [h1, h2, h3, h4, h5]
        generalize (A * y) * (A * y) = P
        generalize (A * B) * (x * x) = Q
        generalize A * (S * (x * y)) = U
        generalize (S * S) * (x * x) = V
        rw [fsub_eq_add_neg (P - U), fneg_sub, fsub_eq_add_neg P U, fsub_eq_add_neg V U,
            fsub_eq_add_neg Q V, fsub_eq_add_neg (P + Q), fneg_add]
        rw [fadd_assoc (P + -U) (V + -U) (Q + -V)]
        rw [fadd_comm V (-U), fadd_assoc (-U) V (Q + -V), fadd_comm Q (-V),
            ← fadd_assoc V (-V) Q, fadd_neg_cancel, fzero_add]
        rw [← fadd_assoc (P + -U) (-U) Q, fadd_assoc P (-U) (-U),
            fadd_comm (P + (-U + -U)) Q, ← fadd_assoc Q P (-U + -U), fadd_comm Q P]
      rw [hquad]
      exact fadd_nonneg (fsq_nonneg _) (fmul_nonneg hAB (fsq_nonneg x))
    | inr hA0 =>
      have hAz : A = 0 := fle_antisymm hA0 hA
      rw [hAz, fzero_mul] at ih
      have hS0 : S = 0 := by
        have hsq : S * S = 0 := fle_antisymm ih (fsq_nonneg S)
        cases fmul_eq_zero_iff.mp hsq with
        | inl h => exact h
        | inr h => exact h
      rw [hAz, hS0, fzero_mul, fzero_mul, fmul_zero, fzero_add, fsub_zero]
      exact fmul_nonneg hB (fsq_nonneg x)

-- Corollary: (∑_{i=0}^{n-1} f(lo+i))^2 ≤ n * ∑_{i=0}^{n-1} f(lo+i)^2
theorem sumInt_sq_le_card_mul (lo : Int) (n : Nat) (f : Int → R) :
    (sumInt lo n f) * (sumInt lo n f) ≤ ofNatR n * sumInt lo n (fun k => f k * f k) := by
  have h := sumInt_cauchy_schwarz lo n (fun _ => (1 : R)) f
  have h1 : sumInt lo n (fun k => (1 : R) * f k) = sumInt lo n f :=
    sumInt_congr (fun _ _ => fone_mul _)
  have h2 : sumInt lo n (fun _ => (1 : R) * (1 : R)) = ofNatR n := by
    rw [sumInt_congr (g := fun _ => (1 : R)) (fun _ _ => fone_mul (1 : R)), sumInt_const, fmul_one]
  rw [h1, h2] at h
  exact h

end FiniteSums

/-! ## Section 3: Anisotropic Walk Second Coordinate, Inner Product, and Self-Adjointness -/

section AnisotropicChain
variable {R : Type} [LinearOrderedField R]

/-- Valid transition probabilities for the second coordinate C_2 of an anisotropic walk:
    0 < p(j) ≤ 1/2 for all j ∈ ℤ. -/
structure AnisotropicParams (R : Type) [LinearOrderedField R] where
  p : Int → R
  pos : ∀ j : Int, (0 : R) < p j
  le_half : ∀ j : Int, p j ≤ (1 : R) / ((1 : R) + 1)

/-- The reversible measure π_j = 1 / p_j. -/
def piWeight (ap : AnisotropicParams R) (j : Int) : R := (1 : R) / ap.p j

theorem piWeight_pos (ap : AnisotropicParams R) (j : Int) : 0 < piWeight ap j :=
  fdiv_pos fzero_lt_one (ap.pos j)

theorem piWeight_ge_two (ap : AnisotropicParams R) (j : Int) :
    ((1 : R) + 1) ≤ piWeight ap j := by
  unfold piWeight
  rw [fone_div]
  have h := finv_le_inv (ap.pos j) (ap.le_half j)
  have hinv : fInv ((1 : R) / ((1 : R) + 1)) = (1 : R) + 1 := by
    apply fle_antisymm
    · have := fmul_le_mul_of_nonneg_right (fle_refl (fInv ((1 : R) / ((1 : R) + 1)))) (fle_of_lt fhalf_pos)
      -- simpler: use uniqueness of inverse
      have h1 : fInv ((1 : R) / ((1 : R) + 1)) * ((1 : R) / ((1 : R) + 1)) = 1 :=
        finv_mul_cancel (fne_of_gt fhalf_pos)
      have h2 : ((1 : R) + 1) * ((1 : R) / ((1 : R) + 1)) = 1 := ftwo_mul_half
      have heq : fInv ((1 : R) / ((1 : R) + 1)) = (1 : R) + 1 := by
        apply fle_antisymm
        · apply fle_of_mul_le_mul_right _ fhalf_pos
          rw [h1, h2]; exact fle_refl 1
        · apply fle_of_mul_le_mul_right _ fhalf_pos
          rw [h1, h2]; exact fle_refl 1
      rw [heq]; exact fle_refl _
    · have h1 : fInv ((1 : R) / ((1 : R) + 1)) * ((1 : R) / ((1 : R) + 1)) = 1 :=
        finv_mul_cancel (fne_of_gt fhalf_pos)
      have h2 : ((1 : R) + 1) * ((1 : R) / ((1 : R) + 1)) = 1 := ftwo_mul_half
      apply fle_of_mul_le_mul_right _ fhalf_pos
      rw [h1, h2]; exact fle_refl 1
  rw [hinv] at h
  exact h

theorem one_sub_two_p_nonneg (ap : AnisotropicParams R) (j : Int) :
    0 ≤ (1 : R) - ((1 : R) + 1) * ap.p j := by
  rw [fsub_nonneg]
  have h := fmul_le_mul_of_nonneg_left (ap.le_half j) (fle_of_lt ftwo_pos)
  rw [ftwo_mul_half] at h
  exact h

/-- Markov transition operator (P u)(k) = p(k) u(k+1) + p(k) u(k-1) + (1 - 2 p(k)) u(k). -/
def markovP (ap : AnisotropicParams R) (u : Int → R) (k : Int) : R :=
  ap.p k * u (k + 1) + ap.p k * u (k - 1) + ((1 : R) - ((1 : R) + 1) * ap.p k) * u k

/-- Reversed heat-kernel solution a(n, k) = (P^n)_{k, 0} = P^k(C_2(n) = 0). -/
def heatA (ap : AnisotropicParams R) : Nat → Int → R
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => markovP ap (heatA ap n) k

/-- Forward distribution fwd(n, k) = (P^n)_{0, k} = P^0(C_2(n) = k). -/
def fwdP (ap : AnisotropicParams R) : Nat → Int → R
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      ap.p (k - 1) * fwdP ap n (k - 1) +
      ap.p (k + 1) * fwdP ap n (k + 1) +
      ((1 : R) - ((1 : R) + 1) * ap.p k) * fwdP ap n k

/-- Return probability P(C_2(n) = 0 | C_2(0) = 0). -/
def retProb (ap : AnisotropicParams R) (n : Nat) : R := heatA ap n 0

/-- Partial sum in Stenlund's condition (iii) / (A4):
    ∑_{m=n}^N (P(C_2(2m+2) = 0) - P(C_2(2m+1) = 0)). -/
def condIIISum (ap : AnisotropicParams R) (n N : Nat) : R :=
  sumInt (Int.ofNat n) (N + 1 - n) (fun m =>
    retProb ap (2 * m.toNat + 2) - retProb ap (2 * m.toNat + 1))

/-- Reversibility: p(k) * P^0(C_2(n) = k) = p(0) * P^k(C_2(n) = 0). -/
theorem fwdP_reversible (ap : AnisotropicParams R) (n : Nat) (k : Int) :
    ap.p k * fwdP ap n k = ap.p 0 * heatA ap n k := by
  induction n generalizing k with
  | zero =>
    unfold fwdP heatA
    by_cases hk : k = 0
    · subst hk; simp [fmul_one]
    · simp [hk, fmul_zero]
  | succ m ih =>
    unfold fwdP heatA markovP
    rw [fleft_distrib, fleft_distrib, fleft_distrib, fleft_distrib]
    have h1 : ap.p k * (ap.p (k - 1) * fwdP ap m (k - 1)) = ap.p 0 * (ap.p k * heatA ap m (k - 1)) := by
      rw [ih (k - 1), ← fmul_assoc, fmul_comm (ap.p k) (ap.p 0), fmul_assoc]
    have h2 : ap.p k * (ap.p (k + 1) * fwdP ap m (k + 1)) = ap.p 0 * (ap.p k * heatA ap m (k + 1)) := by
      rw [ih (k + 1), ← fmul_assoc, fmul_comm (ap.p k) (ap.p 0), fmul_assoc]
    have h3 : ap.p k * (((1 : R) - ((1 : R) + 1) * ap.p k) * fwdP ap m k) =
        ap.p 0 * (((1 : R) - ((1 : R) + 1) * ap.p k) * heatA ap m k) := by
      rw [← fmul_assoc, fmul_comm (ap.p k), fmul_assoc, ih k,
          ← fmul_assoc, fmul_comm _ (ap.p 0), fmul_assoc]
    rw [h1, h2, h3, fadd_comm (ap.p 0 * (ap.p k * heatA ap m (k - 1)))]

/-- Forward and reversed return probabilities at 0 coincide. -/
theorem fwdP_zero_eq_retProb (ap : AnisotropicParams R) (n : Nat) :
    fwdP ap n 0 = retProb ap n := by
  have h := fwdP_reversible ap n 0
  have hne := fne_of_gt (ap.pos 0)
  have h1 := congrArg (fun x => fInv (ap.p 0) * x) h
  rw [← fmul_assoc, ← fmul_assoc, finv_mul_cancel hne, fone_mul, fone_mul] at h1
  exact h1

/-- Non-negativity of a(n, k). -/
theorem heatA_nonneg (ap : AnisotropicParams R) (n : Nat) (k : Int) : 0 ≤ heatA ap n k := by
  induction n generalizing k with
  | zero =>
    unfold heatA
    by_cases hk : k = 0
    · simp [hk]; exact fle_of_lt fzero_lt_one
    · simp [hk]; exact fle_refl 0
  | succ m ih =>
    unfold heatA markovP
    exact fadd_nonneg
      (fadd_nonneg (fmul_nonneg (fle_of_lt (ap.pos k)) (ih (k + 1)))
                   (fmul_nonneg (fle_of_lt (ap.pos k)) (ih (k - 1))))
      (fmul_nonneg (one_sub_two_p_nonneg ap k) (ih k))

/-- Support predicate: u vanishes outside [-M, M]. -/
def SuppIn (M : Nat) (u : Int → R) : Prop :=
  ∀ k : Int, k < -(M : Int) ∨ (M : Int) < k → u k = 0

theorem suppIn_mono {M1 M2 : Nat} {u : Int → R} (hM : M1 ≤ M2) (hu : SuppIn M1 u) :
    SuppIn M2 u := by
  intro k hk
  apply hu k
  omega

theorem suppIn_markovP {M : Nat} {u : Int → R} (ap : AnisotropicParams R) (hu : SuppIn M u) :
    SuppIn (M + 1) (markovP ap u) := by
  intro k hk
  unfold markovP
  have h1 : u (k + 1) = 0 := hu (k + 1) (by omega)
  have h2 : u (k - 1) = 0 := hu (k - 1) (by omega)
  have h3 : u k = 0 := hu k (by omega)
  rw [h1, h2, h3, fmul_zero, fmul_zero, fadd_zero, fadd_zero]

theorem suppIn_heatA (ap : AnisotropicParams R) (n : Nat) : SuppIn n (heatA ap n) := by
  induction n with
  | zero =>
    intro k hk
    unfold heatA
    have hne : k ≠ 0 := by omega
    simp [hne]
  | succ m ih =>
    exact suppIn_markovP ap ih

theorem suppIn_fwdP (ap : AnisotropicParams R) (n : Nat) : SuppIn n (fwdP ap n) := by
  intro k hk
  have h := fwdP_reversible ap n k
  rw [suppIn_heatA ap n k hk, fmul_zero] at h
  cases fmul_eq_zero_iff.mp h with
  | inl hp => exact False.elim (fne_of_gt (ap.pos k) hp)
  | inr hf => exact hf

theorem sumSym_succ_of_suppIn {M : Nat} {f : Int → R} (hf : SuppIn M f) :
    sumSym (M + 1) f = sumSym M f := by
  unfold sumSym
  have hlen : 2 * (M + 1) + 1 = 1 + ((2 * M + 1) + 1) := by omega
  rw [hlen, sumInt_split]
  have h1 : sumInt (-((M + 1 : Nat) : Int)) 1 f = 0 := by
    rw [sumInt_succ, sumInt_zero, fzero_add]
    apply hf
    omega
  have hlo : -((M + 1 : Nat) : Int) + ((1 : Nat) : Int) = -(M : Int) := by omega
  rw [h1, fzero_add, hlo, sumInt_succ]
  have h2 : f (-(M : Int) + ((2 * M + 1 : Nat) : Int)) = 0 := by
    apply hf
    omega
  rw [h2, fadd_zero]

theorem sumSym_eq_of_suppIn {M1 M2 : Nat} {f : Int → R} (hM : M1 ≤ M2) (hf : SuppIn M1 f) :
    sumSym M2 f = sumSym M1 f := by
  have hk : M2 = M1 + (M2 - M1) := (Nat.add_sub_of_le hM).symm
  rw [hk]
  generalize M2 - M1 = d
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ]
    rw [sumSym_succ_of_suppIn (suppIn_mono (Nat.le_add_right M1 k) hf), ih]

theorem sumSym_shift_of_suppIn {M : Nat} {f : Int → R} (hf : SuppIn M f) :
    sumSym (M + 1) (fun k => f (k + 1)) = sumSym (M + 1) f := by
  unfold sumSym
  rw [← sumInt_shift]
  have h1 := sumInt_succ_left (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) f
  have h2 := sumInt_succ (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) f
  have hleft : f (-((M + 1 : Nat) : Int)) = 0 := hf _ (by omega)
  have hright : f (-((M + 1 : Nat) : Int) + ((2 * (M + 1) + 1 : Nat) : Int)) = 0 := hf _ (by omega)
  rw [hleft, fzero_add] at h1
  rw [hright, fadd_zero] at h2
  rw [← h1, h2]

theorem sumSym_shift_neg_of_suppIn {M : Nat} {f : Int → R} (hf : SuppIn M f) :
    sumSym (M + 1) (fun k => f (k - 1)) = sumSym (M + 1) f := by
  have hsupp : SuppIn (M + 1) (fun k => f (k - 1)) := fun k hk => hf (k - 1) (by omega)
  have h := sumSym_shift_of_suppIn (M := M + 1) (f := fun k => f (k - 1)) hsupp
  have hcongr : sumSym (M + 2) (fun k => f (k + 1 - 1)) = sumSym (M + 2) f := by
    unfold sumSym
    apply sumInt_congr
    intro i _
    have : -((M + 2 : Nat) : Int) + (i : Int) + 1 - 1 = -((M + 2 : Nat) : Int) + (i : Int) := by omega
    rw [this]
  rw [← sumSym_succ_of_suppIn hsupp, ← h, hcongr, sumSym_succ_of_suppIn (suppIn_mono (Nat.le_succ M) hf)]

/-- Forward probabilities sum to 1 (total mass conservation). -/
theorem sumSym_fwdP_eq_one (ap : AnisotropicParams R) (n : Nat) :
    sumSym n (fwdP ap n) = 1 := by
  induction n with
  | zero =>
    unfold sumSym
    simp [sumInt, fwdP, fzero_add]
  | succ m ih =>
    have hfun : fwdP ap (m + 1) = (fun k =>
        ap.p (k - 1) * fwdP ap m (k - 1) +
        ap.p (k + 1) * fwdP ap m (k + 1) +
        ((1 : R) - ((1 : R) + 1) * ap.p k) * fwdP ap m k) := rfl
    rw [hfun]
    have hadd : sumSym (m + 1) (fun k =>
        ap.p (k - 1) * fwdP ap m (k - 1) +
        ap.p (k + 1) * fwdP ap m (k + 1) +
        ((1 : R) - ((1 : R) + 1) * ap.p k) * fwdP ap m k) =
      sumSym (m + 1) (fun k => ap.p (k - 1) * fwdP ap m (k - 1)) +
      sumSym (m + 1) (fun k => ap.p (k + 1) * fwdP ap m (k + 1)) +
      sumSym (m + 1) (fun k => ((1 : R) - ((1 : R) + 1) * ap.p k) * fwdP ap m k) := by
      unfold sumSym
      rw [sumInt_add, sumInt_add]
    rw [hadd]
    have hsuppPF : SuppIn m (fun k => ap.p k * fwdP ap m k) := by
      intro k hk; dsimp only; rw [suppIn_fwdP ap m k hk, fmul_zero]
    rw [sumSym_shift_neg_of_suppIn hsuppPF, sumSym_shift_of_suppIn hsuppPF]
    have hcomb : sumSym (m + 1) (fun k => ap.p k * fwdP ap m k) +
        sumSym (m + 1) (fun k => ap.p k * fwdP ap m k) +
        sumSym (m + 1) (fun k => ((1 : R) - ((1 : R) + 1) * ap.p k) * fwdP ap m k) =
        sumSym (m + 1) (fwdP ap m) := by
      unfold sumSym
      rw [← sumInt_add, ← sumInt_add]
      apply sumInt_congr
      intro i _
      generalize ap.p (-((m + 1 : Nat) : Int) + (i : Int)) = pk
      generalize fwdP ap m (-((m + 1 : Nat) : Int) + (i : Int)) = fk
      rw [fsub_mul, fone_mul, fright_distrib 1 1 pk, fone_mul, fright_distrib]
      rw [fsub_eq_add_neg, fadd_comm fk, ← fadd_assoc, fadd_neg_cancel, fzero_add]
    rw [hcomb, sumSym_succ_of_suppIn (suppIn_fwdP ap m), ih]

/-- Weighted inner product ⟨u, v⟩_π = ∑_{k=-M}^M (1/p_k) u(k) v(k). -/
def ipPi (ap : AnisotropicParams R) (M : Nat) (u v : Int → R) : R :=
  sumSym M (fun k => piWeight ap k * u k * v k)

theorem ipPi_comm (ap : AnisotropicParams R) (M : Nat) (u v : Int → R) :
    ipPi ap M u v = ipPi ap M v u := by
  unfold ipPi sumSym
  apply sumInt_congr
  intro i _
  rw [fmul_assoc, fmul_comm (u _), ← fmul_assoc]

theorem ipPi_add_right (ap : AnisotropicParams R) (M : Nat) (u v w : Int → R) :
    ipPi ap M u (fun k => v k + w k) = ipPi ap M u v + ipPi ap M u w := by
  unfold ipPi sumSym
  rw [← sumInt_add]
  apply sumInt_congr
  intro i _
  rw [fleft_distrib]

theorem ipPi_sub_right (ap : AnisotropicParams R) (M : Nat) (u v w : Int → R) :
    ipPi ap M u (fun k => v k - w k) = ipPi ap M u v - ipPi ap M u w := by
  unfold ipPi sumSym
  rw [← sumInt_sub]
  apply sumInt_congr
  intro i _
  rw [fmul_sub]

theorem ipPi_scale_right (ap : AnisotropicParams R) (M : Nat) (c : R) (u v : Int → R) :
    ipPi ap M u (fun k => c * v k) = c * ipPi ap M u v := by
  unfold ipPi sumSym
  rw [← sumInt_mul_left]
  apply sumInt_congr
  intro i _
  rw [← fmul_assoc, ← fmul_assoc, fmul_comm c, fmul_assoc, fmul_assoc]

theorem ipPi_scale_left (ap : AnisotropicParams R) (M : Nat) (c : R) (u v : Int → R) :
    ipPi ap M (fun k => c * u k) v = c * ipPi ap M u v := by
  rw [ipPi_comm, ipPi_scale_right, ipPi_comm]

theorem ipPi_eq_of_suppIn {M1 M2 : Nat} (ap : AnisotropicParams R) (hM : M1 ≤ M2)
    {u v : Int → R} (hu : SuppIn M1 u) :
    ipPi ap M2 u v = ipPi ap M1 u v := by
  unfold ipPi
  apply sumSym_eq_of_suppIn hM
  intro k hk
  dsimp only
  rw [hu k hk, fmul_zero, fzero_mul]

/-- Self-adjointness of P in ⟨·, ·⟩_π on finitely supported functions. -/
theorem ipPi_markovP_selfadj (ap : AnisotropicParams R) {M : Nat} {u v : Int → R}
    (hu : SuppIn M u) (hv : SuppIn M v) :
    ipPi ap (M + 1) (markovP ap u) v = ipPi ap (M + 1) u (markovP ap v) := by
  have expand : ∀ (x y : Int → R),
      ipPi ap (M + 1) x (markovP ap y) =
      sumSym (M + 1) (fun k => x k * y (k + 1)) +
      sumSym (M + 1) (fun k => x k * y (k - 1)) +
      sumSym (M + 1) (fun k => piWeight ap k * (((1 : R) - ((1 : R) + 1) * ap.p k) * x k * y k)) := by
    intro x y
    unfold ipPi markovP sumSym
    rw [← sumInt_add, ← sumInt_add]
    apply sumInt_congr
    intro i _
    generalize (-((M + 1 : Nat) : Int) + (i : Int)) = k
    have hp : piWeight ap k * ap.p k = 1 := by
      unfold piWeight; exact fdiv_mul_cancel (fne_of_gt (ap.pos k))
    rw [fleft_distrib, fleft_distrib]
    have h1 : piWeight ap k * x k * (ap.p k * y (k + 1)) = x k * y (k + 1) := by
      rw [fmul_assoc (piWeight ap k) (x k), ← fmul_assoc (x k) (ap.p k), fmul_comm (x k) (ap.p k),
          fmul_assoc (ap.p k) (x k), ← fmul_assoc (piWeight ap k) (ap.p k), hp, fone_mul]
    have h2 : piWeight ap k * x k * (ap.p k * y (k - 1)) = x k * y (k - 1) := by
      rw [fmul_assoc (piWeight ap k) (x k), ← fmul_assoc (x k) (ap.p k), fmul_comm (x k) (ap.p k),
          fmul_assoc (ap.p k) (x k), ← fmul_assoc (piWeight ap k) (ap.p k), hp, fone_mul]
    have h3 : piWeight ap k * x k * (((1 : R) - ((1 : R) + 1) * ap.p k) * y k) =
        piWeight ap k * (((1 : R) - ((1 : R) + 1) * ap.p k) * x k * y k) := by
      rw [fmul_assoc (piWeight ap k) (x k), ← fmul_assoc (x k), fmul_comm (x k)]
    rw [h1, h2, h3]
  rw [ipPi_comm, expand v u, expand u v]
  have h1 : sumSym (M + 1) (fun k => v k * u (k + 1)) = sumSym (M + 1) (fun k => u k * v (k - 1)) := by
    have hsupp : SuppIn M (fun k => u k * v (k - 1)) := by
      intro k hk; dsimp only; rw [hu k hk, fzero_mul]
    rw [← sumSym_shift_of_suppIn hsupp]
    unfold sumSym
    apply sumInt_congr
    intro i _
    have hk : -((M + 1 : Nat) : Int) + (i : Int) + 1 - 1 = -((M + 1 : Nat) : Int) + (i : Int) := by omega
    rw [hk, fmul_comm]
  have h2 : sumSym (M + 1) (fun k => v k * u (k - 1)) = sumSym (M + 1) (fun k => u k * v (k + 1)) := by
    have hsupp : SuppIn M (fun k => v k * u (k - 1)) := by
      intro k hk; dsimp only; rw [hv k hk, fzero_mul]
    rw [← sumSym_shift_of_suppIn hsupp]
    unfold sumSym
    apply sumInt_congr
    intro i _
    have hk : -((M + 1 : Nat) : Int) + (i : Int) + 1 - 1 = -((M + 1 : Nat) : Int) + (i : Int) := by omega
    rw [hk, fmul_comm]
  have h3 : sumSym (M + 1) (fun k => piWeight ap k * (((1 : R) - ((1 : R) + 1) * ap.p k) * v k * u k)) =
      sumSym (M + 1) (fun k => piWeight ap k * (((1 : R) - ((1 : R) + 1) * ap.p k) * u k * v k)) := by
    unfold sumSym
    apply sumInt_congr
    intro i _
    rw [fmul_assoc ((1 : R) - ((1 : R) + 1) * ap.p _) (v _), fmul_comm (v _),
        ← fmul_assoc ((1 : R) - ((1 : R) + 1) * ap.p _)]
  rw [h1, h2, h3, fadd_comm (sumSym (M + 1) (fun k => u k * v (k - 1)))]

/-- Fundamental identity: p(0) * ⟨a(m), a(m+r)⟩_π = P(C_2(2m+r) = 0). -/
theorem retProb_eq_p0_mul_ipPi (ap : AnisotropicParams R) (m r M : Nat) (hM : m + r ≤ M) :
    ap.p 0 * ipPi ap M (heatA ap m) (heatA ap (m + r)) = retProb ap (2 * m + r) := by
  induction m generalizing r M with
  | zero =>
    rw [ipPi_eq_of_suppIn ap (Nat.zero_le M) (suppIn_heatA ap 0)]
    unfold ipPi sumSym retProb piWeight
    simp [sumInt, fzero_add]
    have h0 : heatA ap 0 0 = 1 := rfl
    rw [h0, fmul_one, ← fmul_assoc, fmul_div_cancel (fne_of_gt (ap.pos 0)), fone_mul]
  | succ k ih =>
    have hM1 : k + (r + 1) ≤ M := by omega
    have hstep : ipPi ap M (heatA ap (k + 1)) (heatA ap (k + 1 + r)) =
        ipPi ap M (heatA ap k) (heatA ap (k + (r + 2))) := by
      have hM' : (k + 1 + r) + 1 ≤ M + 1 := by omega
      have h1 : ipPi ap M (heatA ap (k + 1)) (heatA ap (k + 1 + r)) =
          ipPi ap (M + 1) (heatA ap (k + 1)) (heatA ap (k + 1 + r)) :=
        (ipPi_eq_of_suppIn ap (Nat.le_succ M) (suppIn_mono (by omega) (suppIn_heatA ap (k + 1)))).symm
      rw [h1]
      change ipPi ap (M + 1) (markovP ap (heatA ap k)) (heatA ap (k + 1 + r)) = _
      rw [ipPi_markovP_selfadj ap
          (suppIn_mono (by omega) (suppIn_heatA ap k))
          (suppIn_mono (by omega) (suppIn_heatA ap (k + 1 + r)))]
      have heq : markovP ap (heatA ap (k + 1 + r)) = heatA ap (k + (r + 2)) := by
        have hidx : k + (r + 2) = (k + 1 + r) + 1 := by omega
        rw [hidx]; rfl
      rw [heq]
      exact ipPi_eq_of_suppIn ap (Nat.le_succ M) (suppIn_mono (by omega) (suppIn_heatA ap k))
    rw [hstep]
    have hM2 : k + (r + 2) ≤ M + 1 := by omega
    rw [← ipPi_eq_of_suppIn ap (Nat.le_succ M) (suppIn_mono (by omega) (suppIn_heatA ap k))]
    have hres := ih (r + 2) (M + 1) hM2
    have hidx : 2 * k + (r + 2) = 2 * (k + 1) + r := by omega
    rw [hidx] at hres
    exact hres

/-- Dirichlet quadratic form: ⟨u, (I - P) u⟩_π = ∑ (u(k+1) - u(k))^2 ≥ 0. -/
theorem ipPi_sub_markovP (ap : AnisotropicParams R) {M : Nat} {u : Int → R} (hu : SuppIn M u) :
    ipPi ap (M + 1) u (fun k => u k - markovP ap u k) =
    sumSym (M + 1) (fun k => (u (k + 1) - u k) * (u (k + 1) - u k)) := by
  have h1 : ipPi ap (M + 1) u (fun k => u k - markovP ap u k) =
      sumSym (M + 1) (fun k => ((1 : R) + 1) * (u k * u k) - u k * u (k + 1) - u k * u (k - 1)) := by
    unfold ipPi markovP sumSym
    apply sumInt_congr
    intro i _
    generalize (-((M + 1 : Nat) : Int) + (i : Int)) = k
    have hp : piWeight ap k * ap.p k = 1 := by
      unfold piWeight; exact fdiv_mul_cancel (fne_of_gt (ap.pos k))
    rw [fmul_sub, fleft_distrib, fleft_distrib]
    have ha : piWeight ap k * u k * (ap.p k * u (k + 1)) = u k * u (k + 1) := by
      rw [fmul_assoc (piWeight ap k), ← fmul_assoc (u k) (ap.p k), fmul_comm (u k) (ap.p k),
          fmul_assoc (ap.p k) (u k), ← fmul_assoc (piWeight ap k) (ap.p k), hp, fone_mul]
    have hb : piWeight ap k * u k * (ap.p k * u (k - 1)) = u k * u (k - 1) := by
      rw [fmul_assoc (piWeight ap k), ← fmul_assoc (u k) (ap.p k), fmul_comm (u k) (ap.p k),
          fmul_assoc (ap.p k) (u k), ← fmul_assoc (piWeight ap k) (ap.p k), hp, fone_mul]
    have hc : piWeight ap k * u k * (((1 : R) - ((1 : R) + 1) * ap.p k) * u k) =
        piWeight ap k * u k * u k - ((1 : R) + 1) * (u k * u k) := by
      rw [fsub_mul, fone_mul, fmul_sub]
      congr 1
      rw [fmul_assoc (piWeight ap k) (u k), ← fmul_assoc (u k) (((1 : R) + 1) * ap.p k),
          fmul_comm (u k) (((1 : R) + 1) * ap.p k), ← fmul_assoc (piWeight ap k),
          ← fmul_assoc (piWeight ap k) (((1 : R) + 1) * ap.p k) (u k),
          fmul_comm ((1 : R) + 1) (ap.p k), ← fmul_assoc (piWeight ap k) (ap.p k) ((1 : R) + 1),
          hp, fone_mul, fmul_assoc]
    rw [ha, hb, hc]
    generalize piWeight ap k * u k * u k = A
    generalize ((1 : R) + 1) * (u k * u k) = B
    generalize u k * u (k + 1) = C
    generalize u k * u (k - 1) = D
    rw [fsub_eq_add_neg A, fneg_add, fneg_add, fneg_sub, fsub_eq_add_neg B A,
        fsub_eq_add_neg B C, fsub_eq_add_neg (B + -C) D]
    rw [fadd_comm (-C + -D) (B + -A), ← fadd_assoc A (B + -A),
        fadd_comm B (-A), ← fadd_assoc A (-A) B, fadd_neg_cancel, fzero_add, ← fadd_assoc]
  rw [h1]
  have hshift1 : sumSym (M + 1) (fun k => u k * u (k - 1)) =
      sumSym (M + 1) (fun k => u k * u (k + 1)) := by
    have hsupp : SuppIn M (fun k => u k * u (k - 1)) := by
      intro k hk; dsimp only; rw [hu k hk, fzero_mul]
    rw [← sumSym_shift_of_suppIn hsupp]
    unfold sumSym
    apply sumInt_congr
    intro i _
    have hk : -((M + 1 : Nat) : Int) + (i : Int) + 1 - 1 = -((M + 1 : Nat) : Int) + (i : Int) := by omega
    rw [hk, fmul_comm]
  have hshift2 : sumSym (M + 1) (fun k => u (k + 1) * u (k + 1)) =
      sumSym (M + 1) (fun k => u k * u k) := by
    have hsupp : SuppIn M (fun k => u k * u k) := by
      intro k hk; dsimp only; rw [hu k hk, fzero_mul]
    exact sumSym_shift_of_suppIn hsupp
  unfold sumSym at hshift1 hshift2 ⊢
  rw [sumInt_sub, sumInt_sub, hshift1]
  have hrhs : sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1)
      (fun k => (u (k + 1) - u k) * (u (k + 1) - u k)) =
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u (k + 1) * u (k + 1)) +
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u k * u k) -
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u k * u (k + 1)) -
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u k * u (k + 1)) := by
    rw [← sumInt_add, ← sumInt_sub, ← sumInt_sub]
    apply sumInt_congr
    intro i _
    generalize u (-((M + 1 : Nat) : Int) + (i : Int) + 1) = a
    generalize u (-((M + 1 : Nat) : Int) + (i : Int)) = b
    rw [fsub_mul, fmul_sub, fmul_sub, fmul_comm a b]
    rw [fsub_eq_add_neg (a * a - b * a), fneg_sub, fsub_eq_add_neg (a * a),
        fsub_eq_add_neg (b * b), fsub_eq_add_neg (a * a + b * b), fsub_eq_add_neg (a * a + b * b + -(b * a))]
    rw [fadd_assoc (a * a) (-(b * a)), ← fadd_assoc (-(b * a)) (b * b),
        fadd_comm (-(b * a)) (b * b), fadd_assoc (b * b), ← fadd_assoc (a * a) (b * b),
        ← fadd_assoc (a * a + b * b)]
  rw [hrhs, hshift2]
  have htwo : sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => ((1 : R) + 1) * (u k * u k)) =
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u k * u k) +
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u k * u k) := by
    rw [← sumInt_add]
    apply sumInt_congr
    intro i _
    rw [fright_distrib 1 1, fone_mul]
  rw [htwo]

theorem ipPi_sub_markovP_nonneg (ap : AnisotropicParams R) {M : Nat} {u : Int → R} (hu : SuppIn M u) :
    0 ≤ ipPi ap (M + 1) u (fun k => u k - markovP ap u k) := by
  rw [ipPi_sub_markovP ap hu]
  exact sumInt_nonneg (fun _ _ => fsq_nonneg _)

/-- Sign-flipped quadratic form:
    ⟨u, (I + P) u⟩_π = ∑ (u(k+1) + u(k))^2 + ∑ 2 (1/p_k - 2) u(k)^2. -/
theorem ipPi_add_markovP (ap : AnisotropicParams R) {M : Nat} {u : Int → R} (hu : SuppIn M u) :
    ipPi ap (M + 1) u (fun k => u k + markovP ap u k) =
    sumSym (M + 1) (fun k => (u (k + 1) + u k) * (u (k + 1) + u k)) +
    sumSym (M + 1) (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k)) := by
  have h1 : ipPi ap (M + 1) u (fun k => u k + markovP ap u k) =
      sumSym (M + 1) (fun k =>
        ((1 : R) + 1) * (u k * u k) + u k * u (k + 1) + u k * u (k - 1) +
        ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k)) := by
    unfold ipPi markovP sumSym
    apply sumInt_congr
    intro i _
    generalize (-((M + 1 : Nat) : Int) + (i : Int)) = k
    have hp : piWeight ap k * ap.p k = 1 := by
      unfold piWeight; exact fdiv_mul_cancel (fne_of_gt (ap.pos k))
    rw [fleft_distrib, fleft_distrib, fleft_distrib]
    have ha : piWeight ap k * u k * (ap.p k * u (k + 1)) = u k * u (k + 1) := by
      rw [fmul_assoc (piWeight ap k), ← fmul_assoc (u k) (ap.p k), fmul_comm (u k) (ap.p k),
          fmul_assoc (ap.p k) (u k), ← fmul_assoc (piWeight ap k) (ap.p k), hp, fone_mul]
    have hb : piWeight ap k * u k * (ap.p k * u (k - 1)) = u k * u (k - 1) := by
      rw [fmul_assoc (piWeight ap k), ← fmul_assoc (u k) (ap.p k), fmul_comm (u k) (ap.p k),
          fmul_assoc (ap.p k) (u k), ← fmul_assoc (piWeight ap k) (ap.p k), hp, fone_mul]
    have hc : piWeight ap k * u k * (((1 : R) - ((1 : R) + 1) * ap.p k) * u k) =
        piWeight ap k * u k * u k - ((1 : R) + 1) * (u k * u k) := by
      rw [fsub_mul, fone_mul, fmul_sub]
      congr 1
      rw [fmul_assoc (piWeight ap k) (u k), ← fmul_assoc (u k) (((1 : R) + 1) * ap.p k),
          fmul_comm (u k) (((1 : R) + 1) * ap.p k), ← fmul_assoc (piWeight ap k),
          ← fmul_assoc (piWeight ap k) (((1 : R) + 1) * ap.p k) (u k),
          fmul_comm ((1 : R) + 1) (ap.p k), ← fmul_assoc (piWeight ap k) (ap.p k) ((1 : R) + 1),
          hp, fone_mul, fmul_assoc]
    rw [ha, hb, hc]
    have hd : ((1 : R) + 1) * (u k * u k) + ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k) =
        piWeight ap k * u k * u k + (piWeight ap k * u k * u k - ((1 : R) + 1) * (u k * u k)) := by
      rw [fmul_sub, fsub_mul, fmul_assoc ((1 : R) + 1) (piWeight ap k),
          fright_distrib 1 1 (piWeight ap k * (u k * u k)), fone_mul,
          fmul_assoc ((1 : R) + 1) ((1 : R) + 1), fright_distrib 1 1 (((1 : R) + 1) * (u k * u k)), fone_mul,
          ← fmul_assoc (piWeight ap k) (u k) (u k)]
      generalize piWeight ap k * u k * u k = X
      generalize ((1 : R) + 1) * (u k * u k) = Y
      rw [fsub_eq_add_neg (X + X), fneg_add, ← fadd_assoc Y (X + X), fadd_comm Y (X + X),
          fadd_assoc (X + X) Y (-Y + -Y), ← fadd_assoc Y (-Y) (-Y), fadd_neg_cancel, fzero_add,
          fadd_assoc X X (-Y), fsub_eq_add_neg X Y]
    generalize u k * u (k + 1) = C
    generalize u k * u (k - 1) = D
    generalize piWeight ap k * u k * u k = X at hd ⊢
    generalize ((1 : R) + 1) * (u k * u k) = Y at hd ⊢
    generalize ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k) = Z at hd ⊢
    rw [fadd_assoc Y C D, fadd_assoc Y (C + D) Z, fadd_comm (C + D) Z,
        ← fadd_assoc Y Z (C + D), hd, fadd_assoc X (X - Y) (C + D), fadd_comm (X - Y) (C + D)]
  rw [h1]
  have hshift1 : sumSym (M + 1) (fun k => u k * u (k - 1)) =
      sumSym (M + 1) (fun k => u k * u (k + 1)) := by
    have hsupp : SuppIn M (fun k => u k * u (k - 1)) := by
      intro k hk; dsimp only; rw [hu k hk, fzero_mul]
    rw [← sumSym_shift_of_suppIn hsupp]
    unfold sumSym
    apply sumInt_congr
    intro i _
    have hk : -((M + 1 : Nat) : Int) + (i : Int) + 1 - 1 = -((M + 1 : Nat) : Int) + (i : Int) := by omega
    rw [hk, fmul_comm]
  have hshift2 : sumSym (M + 1) (fun k => u (k + 1) * u (k + 1)) =
      sumSym (M + 1) (fun k => u k * u k) := by
    have hsupp : SuppIn M (fun k => u k * u k) := by
      intro k hk; dsimp only; rw [hu k hk, fzero_mul]
    exact sumSym_shift_of_suppIn hsupp
  unfold sumSym at hshift1 hshift2 ⊢
  rw [sumInt_add, sumInt_add, sumInt_add, hshift1]
  congr 1
  have hrhs : sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1)
      (fun k => (u (k + 1) + u k) * (u (k + 1) + u k)) =
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u (k + 1) * u (k + 1)) +
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u k * u k) +
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u k * u (k + 1)) +
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u k * u (k + 1)) := by
    rw [← sumInt_add, ← sumInt_add, ← sumInt_add]
    apply sumInt_congr
    intro i _
    generalize u (-((M + 1 : Nat) : Int) + (i : Int) + 1) = a
    generalize u (-((M + 1 : Nat) : Int) + (i : Int)) = b
    rw [fleft_distrib, fright_distrib, fright_distrib, fmul_comm a b]
    rw [fadd_assoc (a * a) (b * a), ← fadd_assoc (b * a) (b * a),
        fadd_comm (b * a + b * a) (b * b), ← fadd_assoc (a * a) (b * b),
        ← fadd_assoc (a * a + b * b)]
  rw [hrhs, hshift2]
  have htwo : sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => ((1 : R) + 1) * (u k * u k)) =
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u k * u k) +
      sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (fun k => u k * u k) := by
    rw [← sumInt_add]
    apply sumInt_congr
    intro i _
    rw [fright_distrib 1 1, fone_mul]
  rw [htwo]

end AnisotropicChain

/-! ## Section 4: Syndetic (Bounded-Gap) Poincaré Inequality and Spectral Gap at -1 -/

section SpectralGap
variable {R : Type} [LinearOrderedField R]

/-- A uniformly elliptic, syndetic (bounded-gap non-half) anisotropic walk:
    - uniform ellipticity: ω ≤ p(k) for all k ∈ ℤ
    - bounded-gap non-half: in every block {m*L, ..., m*L + L - 1}, some site has p ≤ 1/2 - ε.
    Note: L = 1, ε = 1/4 recovers the lazy class; any periodic anisotropic walk satisfies this
    with its period L. -/
structure Syndetic (ap : AnisotropicParams R) (ω ε : R) (L : Nat) : Prop where
  L_pos : 0 < L
  omega_pos : 0 < ω
  eps_pos : 0 < ε
  eps_lt_half : ε < (1 : R) / ((1 : R) + 1)
  unif_elliptic : ∀ k : Int, ω ≤ ap.p k
  bounded_gap : ∀ m : Int, ∃ r : Nat, r < L ∧
    ap.p (m * (L : Int) + (r : Int)) ≤ (1 : R) / ((1 : R) + 1) - ε

/-- Alternating sign function (-1)^k * f(k). -/
def altSign (f : Int → R) (k : Int) : R :=
  if k % 2 = 0 then f k else -(f k)

theorem altSign_sq (f : Int → R) (k : Int) : altSign f k * altSign f k = f k * f k := by
  unfold altSign
  split
  · rfl
  · exact fneg_mul_neg (f k) (f k)

theorem altSign_diff_sq (f : Int → R) (k : Int) :
    (altSign f (k + 1) - altSign f k) * (altSign f (k + 1) - altSign f k) =
    (f (k + 1) + f k) * (f (k + 1) + f k) := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
    rw [fsub_eq_add_neg, ← fneg_add, fneg_mul_neg]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]
    rw [fsub_eq_add_neg, fneg_neg]

/-- 1D block Poincaré inequality on a block of length L containing a pinned site a + r. -/
theorem block_poincare (f : Int → R) (a : Int) (L r : Nat) (hr : r < L) :
    sumInt a L (fun k => f k * f k) ≤
    ((1 : R) + 1) * ofNatR L * (f (a + (r : Int)) * f (a + (r : Int))) +
    ((1 : R) + 1) * ofNatR L * ofNatR (L - 1) *
      sumInt a (L - 1) (fun k => (f (k + 1) + f k) * (f (k + 1) + f k)) := by
  let g := altSign f
  have hpoint : ∀ i : Nat, i < L →
      f (a + (i : Int)) * f (a + (i : Int)) ≤
      ((1 : R) + 1) * (f (a + (r : Int)) * f (a + (r : Int))) +
      ((1 : R) + 1) * ofNatR (L - 1) *
        sumInt a (L - 1) (fun k => (f (k + 1) + f k) * (f (k + 1) + f k)) := by
    intro i hi
    rw [← altSign_sq f (a + (i : Int)), ← altSign_sq f (a + (r : Int))]
    have hsplit : g (a + (i : Int)) = g (a + (r : Int)) + (g (a + (i : Int)) - g (a + (r : Int))) := by
      rw [fadd_comm, fsub_add_cancel]
    have hsq := fsq_add_le (g (a + (r : Int))) (g (a + (i : Int)) - g (a + (r : Int)))
    rw [← hsplit] at hsq
    refine fle_trans hsq (fadd_le_add_left ?_ _)
    -- Bound (g(a+i) - g(a+r))^2 ≤ (L-1) * ∑_{k=a}^{a+L-2} (g(k+1) - g(k))^2
    have hdiff_bound : (g (a + (i : Int)) - g (a + (r : Int))) * (g (a + (i : Int)) - g (a + (r : Int))) ≤
        ofNatR (L - 1) * sumInt a (L - 1) (fun k => (g (k + 1) - g k) * (g (k + 1) - g k)) := by
      -- Handle r ≤ i and i ≤ r symmetrically via sub-interval telescoping
      have sub_bound : ∀ lo d : Nat, lo + d ≤ L - 1 →
          (g (a + ((lo + d : Nat) : Int)) - g (a + (lo : Int))) *
          (g (a + ((lo + d : Nat) : Int)) - g (a + (lo : Int))) ≤
          ofNatR (L - 1) * sumInt a (L - 1) (fun k => (g (k + 1) - g k) * (g (k + 1) - g k)) := by
        intro lo d hld
        have htel := sumInt_telescope (a + (lo : Int)) d g
        have hidx : a + (lo : Int) + (d : Int) = a + ((lo + d : Nat) : Int) := by omega
        rw [hidx] at htel
        rw [← htel]
        have hcs := sumInt_sq_le_card_mul (a + (lo : Int)) d (fun k => g (k + 1) - g k)
        refine fle_trans hcs ?_
        have hd_le : ofNatR d ≤ (ofNatR (L - 1) : R) := fofNat_le_ofNat (by omega)
        have hsum_le : sumInt (a + (lo : Int)) d (fun k => (g (k + 1) - g k) * (g (k + 1) - g k)) ≤
            sumInt a (L - 1) (fun k => (g (k + 1) - g k) * (g (k + 1) - g k)) := by
          have hlen : L - 1 = lo + (d + (L - 1 - (lo + d))) := by omega
          rw [hlen, sumInt_split, sumInt_split]
          have hnonneg1 : 0 ≤ sumInt a lo (fun k => (g (k + 1) - g k) * (g (k + 1) - g k)) :=
            sumInt_nonneg (fun _ _ => fsq_nonneg _)
          have hnonneg2 : 0 ≤ sumInt (a + (lo : Int) + (d : Int)) (L - 1 - (lo + d))
              (fun k => (g (k + 1) - g k) * (g (k + 1) - g k)) :=
            sumInt_nonneg (fun _ _ => fsq_nonneg _)
          have hstep1 := fadd_le_add_left hnonneg2 (sumInt (a + (lo : Int)) d (fun k => (g (k + 1) - g k) * (g (k + 1) - g k)))
          rw [fadd_zero] at hstep1
          have hstep2 := fadd_le_add_right hnonneg1 (sumInt (a + (lo : Int)) d (fun k => (g (k + 1) - g k) * (g (k + 1) - g k)) +
            sumInt (a + (lo : Int) + (d : Int)) (L - 1 - (lo + d)) (fun k => (g (k + 1) - g k) * (g (k + 1) - g k)))
          rw [fzero_add] at hstep2
          exact fle_trans hstep1 hstep2
        exact fmul_le_mul hd_le hsum_le (sumInt_nonneg (fun _ _ => fsq_nonneg _)) (fofNat_nonneg (L - 1))
      cases Nat.le_total r i with
      | inl hri =>
        have h := sub_bound r (i - r) (by omega)
        have heq : r + (i - r) = i := Nat.add_sub_of_le hri
        rw [heq] at h
        exact h
      | inr hir =>
        have h := sub_bound i (r - i) (by omega)
        have heq : i + (r - i) = r := Nat.add_sub_of_le hir
        rw [heq] at h
        have hneg : (g (a + (i : Int)) - g (a + (r : Int))) * (g (a + (i : Int)) - g (a + (r : Int))) =
            (g (a + (r : Int)) - g (a + (i : Int))) * (g (a + (r : Int)) - g (a + (i : Int))) := by
          rw [← fneg_sub (g (a + (r : Int))) (g (a + (i : Int))), fneg_mul_neg]
        rw [hneg]
        exact h
    have hcongr : sumInt a (L - 1) (fun k => (g (k + 1) - g k) * (g (k + 1) - g k)) =
        sumInt a (L - 1) (fun k => (f (k + 1) + f k) * (f (k + 1) + f k)) :=
      sumInt_congr (fun j _ => altSign_diff_sq f (a + (j : Int)))
    rw [hcongr] at hdiff_bound
    rw [fmul_assoc ((1 : R) + 1)]
    exact fmul_le_mul_of_nonneg_left hdiff_bound (fle_of_lt ftwo_pos)
  have hsum := sumInt_le (lo := a) (n := L) (f := fun k => f k * f k)
    (g := fun _ => ((1 : R) + 1) * (f (a + (r : Int)) * f (a + (r : Int))) +
      ((1 : R) + 1) * ofNatR (L - 1) *
        sumInt a (L - 1) (fun k => (f (k + 1) + f k) * (f (k + 1) + f k))) hpoint
  rw [sumInt_const, fleft_distrib] at hsum
  have hterm1 : ofNatR L * (((1 : R) + 1) * (f (a + (r : Int)) * f (a + (r : Int)))) =
      ((1 : R) + 1) * ofNatR L * (f (a + (r : Int)) * f (a + (r : Int))) := by
    rw [← fmul_assoc, fmul_comm (ofNatR L)]
  have hterm2 : ofNatR L * (((1 : R) + 1) * ofNatR (L - 1) *
      sumInt a (L - 1) (fun k => (f (k + 1) + f k) * (f (k + 1) + f k))) =
      ((1 : R) + 1) * ofNatR L * ofNatR (L - 1) *
      sumInt a (L - 1) (fun k => (f (k + 1) + f k) * (f (k + 1) + f k)) := by
    rw [← fmul_assoc, ← fmul_assoc, fmul_comm (ofNatR L) ((1 : R) + 1)]
  rw [hterm1, hterm2] at hsum
  exact hsum

/-- Partitioning a sum of length B * L into B blocks of length L. -/
theorem sumInt_blocks (lo : Int) (B L : Nat) (f : Int → R) :
    sumInt lo (B * L) f =
    sumInt 0 B (fun b => sumInt (lo + b * (L : Int)) L f) := by
  induction B with
  | zero => simp [sumInt_zero]
  | succ k ih =>
    have hmul : (k + 1) * L = k * L + L := Nat.succ_mul k L
    rw [hmul, sumInt_split, ih, sumInt_succ]
    congr 1
    have hidx : lo + ((k * L : Nat) : Int) = lo + (0 + (k : Int)) * (L : Int) := by
      rw [Int.zero_add]; exact (Int.natCast_mul k L) ▸ rfl
    rw [hidx]

/-- Explicit spectral gap constant δ for a syndetic walk. -/
def syndeticC0 (ε : R) : R :=
  ((1 : R) + 1) * ((1 : R) / ((1 : R) / ((1 : R) + 1) - ε) - ((1 : R) + 1))

def syndeticCP (ε : R) (L : Nat) : R :=
  ((1 : R) + 1) * ofNatR L / syndeticC0 ε + ((1 : R) + 1) * ofNatR L * ofNatR (L - 1)

def syndeticDelta (ω ε : R) (L : Nat) : R :=
  ω / syndeticCP ε L

theorem syndeticC0_pos {ε : R} (hpos : 0 < ε) (hlt : ε < (1 : R) / ((1 : R) + 1)) :
    0 < syndeticC0 ε := by
  unfold syndeticC0
  apply fmul_pos ftwo_pos
  rw [fsub_pos]
  have hden : 0 < (1 : R) / ((1 : R) + 1) - ε := fsub_pos.mpr hlt
  have h1 : (1 : R) / ((1 : R) + 1) - ε < (1 : R) / ((1 : R) + 1) := by
    rw [← fsub_pos]
    have : (1 : R) / ((1 : R) + 1) - ((1 : R) / ((1 : R) + 1) - ε) = ε := by
      rw [fsub_eq_add_neg, fneg_sub, fsub_eq_add_neg, fadd_comm ε, ← fadd_assoc, fadd_neg_cancel, fzero_add]
    rw [this]; exact hpos
  -- Multiply both sides by ((1/2 - ε)) > 0
  have hmul : ((1 : R) + 1) * ((1 : R) / ((1 : R) + 1) - ε) < 1 := by
    rw [fmul_sub, ftwo_mul_half, ← fsub_pos]
    have : (1 : R) - ((1 : R) - ((1 : R) + 1) * ε) = ((1 : R) + 1) * ε := by
      rw [fsub_eq_add_neg, fneg_sub, fsub_eq_add_neg, fadd_comm (((1 : R) + 1) * ε), ← fadd_assoc,
          fadd_neg_cancel, fzero_add]
    rw [this]
    exact fmul_pos ftwo_pos hpos
  have hmul2 : ((1 : R) + 1) * ((1 : R) / ((1 : R) + 1) - ε) * fInv ((1 : R) / ((1 : R) + 1) - ε) <
      1 * fInv ((1 : R) / ((1 : R) + 1) - ε) := by
    rw [← fsub_pos, ← fsub_mul]
    exact fmul_pos (fsub_pos.mpr hmul) (finv_pos hden)
  rw [fmul_assoc, fmul_inv_cancel (fne_of_gt hden), fmul_one] at hmul2
  exact hmul2

theorem syndeticCP_pos {ε : R} {L : Nat} (hL : 0 < L) (hpos : 0 < ε)
    (hlt : ε < (1 : R) / ((1 : R) + 1)) : 0 < syndeticCP ε L := by
  unfold syndeticCP
  apply fadd_pos_of_pos_of_nonneg
  · exact fdiv_pos (fmul_pos ftwo_pos (fofNat_pos hL)) (syndeticC0_pos hpos hlt)
  · exact fmul_nonneg (fmul_nonneg (fle_of_lt ftwo_pos) (fofNat_nonneg L)) (fofNat_nonneg (L - 1))

theorem syndeticDelta_pos {ap : AnisotropicParams R} {ω ε : R} {L : Nat}
    (hs : Syndetic ap ω ε L) : 0 < syndeticDelta ω ε L :=
  fdiv_pos hs.omega_pos (syndeticCP_pos hs.L_pos hs.eps_pos hs.eps_lt_half)

/-- Key Spectral Gap Theorem:
    For any uniformly elliptic, syndetic anisotropic walk,
    δ * ⟨u, u⟩_π ≤ ⟨u, (I + P) u⟩_π for all finitely supported u. -/
theorem spectral_gap_of_syndetic {ap : AnisotropicParams R} {ω ε : R} {L : Nat}
    (hs : Syndetic ap ω ε L) {M : Nat} {u : Int → R} (hu : SuppIn M u) :
    syndeticDelta ω ε L * ipPi ap (M + 1) u u ≤
    ipPi ap (M + 1) u (fun k => u k + markovP ap u k) := by
  have hCPpos := syndeticCP_pos hs.L_pos hs.eps_pos hs.eps_lt_half
  have hC0pos := syndeticC0_pos hs.eps_pos hs.eps_lt_half
  -- First prove: ∑ u_k^2 ≤ C_P * ⟨u, (I+P) u⟩_π
  have hl2_bound : sumSym (M + 1) (fun k => u k * u k) ≤
      syndeticCP ε L * ipPi ap (M + 1) u (fun k => u k + markovP ap u k) := by
    rw [ipPi_add_markovP ap hu]
    -- Enlarge symmetric sum to K * L where K = M + 2, so u vanishes outside [-(K*L), K*L - 1]
    let K : Nat := M + 2
    have hKL : M + 1 ≤ K * L := by
      have h1 : 1 ≤ L := hs.L_pos
      have h2 : K * 1 ≤ K * L := Nat.mul_le_mul_left K h1
      omega
    have hsupp_u2 : SuppIn (M + 1) (fun k => u k * u k) := by
      intro k hk; dsimp only; rw [hu k (by omega), fzero_mul]
    have hsupp_diff : SuppIn (M + 1) (fun k => (u (k + 1) + u k) * (u (k + 1) + u k)) := by
      intro k hk; dsimp only
      have h1 : u (k + 1) = 0 := hu (k + 1) (by omega)
      have h2 : u k = 0 := hu k (by omega)
      rw [h1, h2, fzero_add, fzero_mul]
    have hsupp_w : SuppIn (M + 1) (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k)) := by
      intro k hk; dsimp only; rw [hu k (by omega), fzero_mul, fmul_zero]
    -- Replace sumSym (M+1) by sumInt (-(K*L)) (2*K*L) for each of the three sums
    have toBlocks : ∀ f : Int → R, SuppIn (M + 1) f →
        sumSym (M + 1) f = sumInt (-((K * L : Nat) : Int)) ((2 * K) * L) f := by
      intro f hf
      rw [← sumSym_eq_of_suppIn hKL hf]
      unfold sumSym
      have hlen : 2 * (K * L) + 1 = (2 * K) * L + 1 := by
        rw [Nat.mul_assoc]
      rw [hlen, sumInt_succ]
      have hlast : f (-((K * L : Nat) : Int) + (((2 * K) * L : Nat) : Int)) = 0 := by
        apply hf
        have hKLgt : M + 1 < K * L := by
          have h1 : 1 ≤ L := hs.L_pos
          have h2 : K * 1 ≤ K * L := Nat.mul_le_mul_left K h1
          omega
        have hmul : ((2 * K) * L : Nat) = 2 * (K * L) := Nat.mul_assoc 2 K L
        omega
      rw [hlast, fadd_zero]
    rw [toBlocks _ hsupp_u2, toBlocks _ hsupp_diff, toBlocks _ hsupp_w]
    rw [sumInt_blocks (-((K * L : Nat) : Int)) (2 * K) L,
        sumInt_blocks (-((K * L : Nat) : Int)) (2 * K) L,
        sumInt_blocks (-((K * L : Nat) : Int)) (2 * K) L]
    rw [← sumInt_add, ← sumInt_mul_left]
    apply sumInt_le
    intro b _
    -- Block index m = b - K
    let m : Int := (b : Int) - (K : Int)
    have hlo : -((K * L : Nat) : Int) + (0 + (b : Int)) * (L : Int) = m * (L : Int) := by
      rw [Int.zero_add]
      have hKLcast : ((K * L : Nat) : Int) = (K : Int) * (L : Int) := Int.natCast_mul K L
      rw [hKLcast]
      change -((K : Int) * (L : Int)) + (b : Int) * (L : Int) = ((b : Int) - (K : Int)) * (L : Int)
      rw [Int.sub_mul]
      omega
    rw [hlo]
    obtain ⟨r, hrL, hrp⟩ := hs.bounded_gap m
    have hpoinc := block_poincare u (m * (L : Int)) L r hrL
    refine fle_trans hpoinc ?_
    -- Bound (f(a+r))^2 ≤ (1/c0) * ∑_{j=0}^{L-1} w(a+j) * f(a+j)^2
    have hwr : syndeticC0 ε ≤ ((1 : R) + 1) * (piWeight ap (m * (L : Int) + (r : Int)) - ((1 : R) + 1)) := by
      unfold syndeticC0 piWeight
      apply fmul_le_mul_of_nonneg_left _ (fle_of_lt ftwo_pos)
      rw [← fsub_nonneg]
      have hsubeq : (1 : R) / ap.p (m * (L : Int) + (r : Int)) - ((1 : R) + 1) -
          ((1 : R) / ((1 : R) / ((1 : R) + 1) - ε) - ((1 : R) + 1)) =
          (1 : R) / ap.p (m * (L : Int) + (r : Int)) - (1 : R) / ((1 : R) / ((1 : R) + 1) - ε) := by
        generalize (1 : R) / ap.p (m * (L : Int) + (r : Int)) = A
        generalize (1 : R) / ((1 : R) / ((1 : R) + 1) - ε) = B
        generalize ((1 : R) + 1) = T
        rw [fsub_eq_add_neg (A - T), fneg_sub, fsub_eq_add_neg A T, fsub_eq_add_neg T B,
            fadd_assoc A (-T), ← fadd_assoc (-T) T (-B), fneg_add_cancel, fzero_add, fsub_eq_add_neg]
      rw [hsubeq, fsub_nonneg]
      change (1 : R) * fInv ((1 : R) / ((1 : R) + 1) - ε) ≤ (1 : R) * fInv (ap.p (m * (L : Int) + (r : Int)))
      rw [fone_mul, fone_mul]
      exact finv_le_inv (ap.pos _) hrp
    have hterm_r_le : syndeticC0 ε * (u (m * (L : Int) + (r : Int)) * u (m * (L : Int) + (r : Int))) ≤
        sumInt (m * (L : Int)) L (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k)) := by
      have h1 : syndeticC0 ε * (u (m * (L : Int) + (r : Int)) * u (m * (L : Int) + (r : Int))) ≤
          ((1 : R) + 1) * (piWeight ap (m * (L : Int) + (r : Int)) - ((1 : R) + 1)) *
          (u (m * (L : Int) + (r : Int)) * u (m * (L : Int) + (r : Int))) :=
        fmul_le_mul_of_nonneg_right hwr (fsq_nonneg _)
      refine fle_trans h1 ?_
      -- Single nonneg term ≤ sum over block
      let lo0 : Int := m * (L : Int)
      have hlen : L = r + (1 + (L - 1 - r)) := by omega
      have hsplit : sumInt lo0 L (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k)) =
          sumInt lo0 r (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k)) +
          (sumInt (lo0 + (r : Int)) 1 (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k)) +
           sumInt (lo0 + (r : Int) + ((1 : Nat) : Int)) (L - 1 - r)
            (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k))) := by
        conv => lhs; rw [hlen]
        rw [sumInt_split, sumInt_split]
      change _ ≤ sumInt lo0 L _
      rw [hsplit]
      have hnn : ∀ lo' len', 0 ≤ sumInt lo' len' (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k)) := by
        intro lo' len'
        apply sumInt_nonneg
        intro j _
        exact fmul_nonneg (fmul_nonneg (fle_of_lt ftwo_pos) (fsub_nonneg.mpr (piWeight_ge_two ap _))) (fsq_nonneg _)
      have hsingle : sumInt (lo0 + (r : Int)) 1
          (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k)) =
          ((1 : R) + 1) * (piWeight ap (lo0 + (r : Int)) - ((1 : R) + 1)) *
          (u (lo0 + (r : Int)) * u (lo0 + (r : Int))) := by
        simp [sumInt, fzero_add]
      rw [hsingle]
      have hs1 := fadd_le_add_left (hnn (lo0 + (r : Int) + ((1 : Nat) : Int)) (L - 1 - r))
        (((1 : R) + 1) * (piWeight ap (lo0 + (r : Int)) - ((1 : R) + 1)) *
          (u (lo0 + (r : Int)) * u (lo0 + (r : Int))))
      rw [fadd_zero] at hs1
      have hs2 := fadd_le_add_right (hnn lo0 r)
        (((1 : R) + 1) * (piWeight ap (lo0 + (r : Int)) - ((1 : R) + 1)) *
          (u (lo0 + (r : Int)) * u (lo0 + (r : Int))) +
         sumInt (lo0 + (r : Int) + ((1 : Nat) : Int)) (L - 1 - r)
          (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k)))
      rw [fzero_add] at hs2
      exact fle_trans hs1 hs2
    have hdiff_le : sumInt (m * (L : Int)) (L - 1) (fun k => (u (k + 1) + u k) * (u (k + 1) + u k)) ≤
        sumInt (m * (L : Int)) L (fun k => (u (k + 1) + u k) * (u (k + 1) + u k)) := by
      let lo0 : Int := m * (L : Int)
      have hlen : L = (L - 1) + 1 := by omega
      change sumInt lo0 (L - 1) _ ≤ sumInt lo0 L _
      conv => rhs; rw [hlen]
      rw [sumInt_succ]
      have h := fadd_le_add_left (fsq_nonneg (u (lo0 + ((L - 1 : Nat) : Int) + 1) +
        u (lo0 + ((L - 1 : Nat) : Int))))
        (sumInt lo0 (L - 1) (fun k => (u (k + 1) + u k) * (u (k + 1) + u k)))
      rw [fadd_zero] at h
      exact h
    -- Combine: A1 * ur^2 + A2 * D_{L-1} ≤ (A1/c0 + A2) * (D_L + W_L)
    let W_L := sumInt (m * (L : Int)) L (fun k => ((1 : R) + 1) * (piWeight ap k - ((1 : R) + 1)) * (u k * u k))
    let D_L := sumInt (m * (L : Int)) L (fun k => (u (k + 1) + u k) * (u (k + 1) + u k))
    have hWL : 0 ≤ W_L := sumInt_nonneg (fun _ _ =>
      fmul_nonneg (fmul_nonneg (fle_of_lt ftwo_pos) (fsub_nonneg.mpr (piWeight_ge_two ap _))) (fsq_nonneg _))
    have hDL : 0 ≤ D_L := sumInt_nonneg (fun _ _ => fsq_nonneg _)
    have hterm1 : ((1 : R) + 1) * ofNatR L * (u (m * (L : Int) + (r : Int)) * u (m * (L : Int) + (r : Int))) ≤
        (((1 : R) + 1) * ofNatR L / syndeticC0 ε) * W_L := by
      have hdiv := fdiv_le_div_of_nonneg_right hterm_r_le hC0pos
      have hsimp : syndeticC0 ε * (u (m * (L : Int) + (r : Int)) * u (m * (L : Int) + (r : Int))) / syndeticC0 ε =
          u (m * (L : Int) + (r : Int)) * u (m * (L : Int) + (r : Int)) := by
        rw [fmul_comm (syndeticC0 ε), ← fmul_div_assoc, fdiv_self (fne_of_gt hC0pos), fmul_one]
      rw [hsimp] at hdiv
      have hm := fmul_le_mul_of_nonneg_left hdiv (fmul_nonneg (fle_of_lt ftwo_pos) (fofNat_nonneg L))
      have hrew : ((1 : R) + 1) * ofNatR L * (W_L / syndeticC0 ε) =
          (((1 : R) + 1) * ofNatR L / syndeticC0 ε) * W_L := by
        change ((1 : R) + 1) * ofNatR L * (W_L * fInv (syndeticC0 ε)) =
          (((1 : R) + 1) * ofNatR L * fInv (syndeticC0 ε)) * W_L
        rw [fmul_comm W_L, ← fmul_assoc]
      rw [hrew] at hm
      exact hm
    have hterm2 : ((1 : R) + 1) * ofNatR L * ofNatR (L - 1) *
        sumInt (m * (L : Int)) (L - 1) (fun k => (u (k + 1) + u k) * (u (k + 1) + u k)) ≤
        ((1 : R) + 1) * ofNatR L * ofNatR (L - 1) * D_L :=
      fmul_le_mul_of_nonneg_left hdiff_le
        (fmul_nonneg (fmul_nonneg (fle_of_lt ftwo_pos) (fofNat_nonneg L)) (fofNat_nonneg (L - 1)))
    have hcomb := fadd_le_add hterm1 hterm2
    refine fle_trans hcomb ?_
    unfold syndeticCP
    have h1_le : (((1 : R) + 1) * ofNatR L / syndeticC0 ε) ≤
        ((1 : R) + 1) * ofNatR L / syndeticC0 ε + ((1 : R) + 1) * ofNatR L * ofNatR (L - 1) := by
      have h := fadd_le_add_left (fmul_nonneg (fmul_nonneg (fle_of_lt ftwo_pos) (fofNat_nonneg L)) (fofNat_nonneg (L - 1)))
        (((1 : R) + 1) * ofNatR L / syndeticC0 ε)
      rw [fadd_zero] at h; exact h
    have h2_le : ((1 : R) + 1) * ofNatR L * ofNatR (L - 1) ≤
        ((1 : R) + 1) * ofNatR L / syndeticC0 ε + ((1 : R) + 1) * ofNatR L * ofNatR (L - 1) := by
      have h := fadd_le_add_right (fle_of_lt (fdiv_pos (fmul_pos ftwo_pos (fofNat_pos hs.L_pos)) hC0pos))
        (((1 : R) + 1) * ofNatR L * ofNatR (L - 1))
      rw [fzero_add] at h; exact h
    rw [fleft_distrib, fadd_comm (_ * D_L)]
    exact fadd_le_add (fmul_le_mul_of_nonneg_right h1_le hWL) (fmul_le_mul_of_nonneg_right h2_le hDL)
  -- Now use ⟨u, u⟩_π ≤ (1/ω) * ∑ u_k^2
  have hip_le_l2 : ω * ipPi ap (M + 1) u u ≤ sumSym (M + 1) (fun k => u k * u k) := by
    unfold ipPi sumSym
    rw [← sumInt_mul_left]
    apply sumInt_le
    intro i _
    generalize (-((M + 1 : Nat) : Int) + (i : Int)) = k
    rw [fmul_assoc (piWeight ap k), ← fmul_assoc ω (piWeight ap k)]
    have hle : ω * piWeight ap k ≤ 1 := by
      unfold piWeight
      rw [fmul_div_assoc, fmul_one]
      have h := fdiv_le_div_of_nonneg_right (hs.unif_elliptic k) (ap.pos k)
      rw [fdiv_self (fne_of_gt (ap.pos k))] at h
      exact h
    have hm := fmul_le_mul_of_nonneg_right hle (fsq_nonneg (u k))
    rw [fone_mul] at hm
    exact hm
  -- Combine: ω * ⟨u, u⟩_π ≤ C_P * ⟨u, (I+P) u⟩_π, then divide by C_P
  have hcomb := fle_trans hip_le_l2 hl2_bound
  have hdiv := fdiv_le_div_of_nonneg_right hcomb hCPpos
  unfold syndeticDelta
  have hlhs : ω * ipPi ap (M + 1) u u / syndeticCP ε L = (ω / syndeticCP ε L) * ipPi ap (M + 1) u u := by
    change (ω * ipPi ap (M + 1) u u) * fInv (syndeticCP ε L) = (ω * fInv (syndeticCP ε L)) * ipPi ap (M + 1) u u
    rw [fmul_assoc, fmul_comm (ipPi ap (M + 1) u u), ← fmul_assoc]
  have hrhs : syndeticCP ε L * ipPi ap (M + 1) u (fun k => u k + markovP ap u k) / syndeticCP ε L =
      ipPi ap (M + 1) u (fun k => u k + markovP ap u k) := by
    rw [fmul_comm (syndeticCP ε L), ← fmul_div_assoc, fdiv_self (fne_of_gt hCPpos), fmul_one]
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- Also show δ ≤ 1 (in fact δ < 2) so 2 - δ > 0 automatically. -/
theorem syndeticDelta_le_one {ap : AnisotropicParams R} {ω ε : R} {L : Nat}
    (hs : Syndetic ap ω ε L) : syndeticDelta ω ε L ≤ 1 := by
  -- Evaluate spectral_gap_of_syndetic on δ_0, or directly check ω ≤ C_P!
  -- Direct check is 5 lines: pick r < L with p(r) ≤ 1/2 - ε, then ω ≤ p(r) < 1/2 - ε.
  -- Wait: c0 = 2*(1/(1/2 - ε) - 2) < 2/(1/2 - ε) ≤ 2/ω, so 2*L/c0 > L*ω ≥ ω!
  have hCPpos := syndeticCP_pos hs.L_pos hs.eps_pos hs.eps_lt_half
  have hC0pos := syndeticC0_pos hs.eps_pos hs.eps_lt_half
  unfold syndeticDelta
  rw [← fdiv_self (fne_of_gt hCPpos)]
  apply fdiv_le_div_of_nonneg_right _ hCPpos
  -- Show ω ≤ syndeticCP ε L
  obtain ⟨r, hrL, hrp⟩ := hs.bounded_gap 0
  have hpr_ge : ω ≤ (1 : R) / ((1 : R) + 1) - ε := fle_trans (hs.unif_elliptic _) hrp
  have hinv_le : (1 : R) / ((1 : R) / ((1 : R) + 1) - ε) ≤ (1 : R) / ω := by
    change (1 : R) * fInv ((1 : R) / ((1 : R) + 1) - ε) ≤ (1 : R) * fInv ω
    rw [fone_mul, fone_mul]
    exact finv_le_inv hs.omega_pos hpr_ge
  have hc0_le : syndeticC0 ε ≤ ((1 : R) + 1) / ω := by
    unfold syndeticC0
    have hsub : (1 : R) / ((1 : R) / ((1 : R) + 1) - ε) - ((1 : R) + 1) ≤ (1 : R) / ω := by
      have h1 : (1 : R) / ((1 : R) / ((1 : R) + 1) - ε) - ((1 : R) + 1) ≤ (1 : R) / ((1 : R) / ((1 : R) + 1) - ε) := by
        rw [← fsub_nonneg]
        generalize (1 : R) / ((1 : R) / ((1 : R) + 1) - ε) = T
        have : T - (T - ((1 : R) + 1)) = (1 : R) + 1 := by
          rw [fsub_eq_add_neg, fneg_sub, fsub_eq_add_neg, fadd_comm ((1 : R) + 1),
              ← fadd_assoc, fadd_neg_cancel, fzero_add]
        rw [this]; exact fle_of_lt ftwo_pos
      exact fle_trans h1 hinv_le
    have hm := fmul_le_mul_of_nonneg_left hsub (fle_of_lt ftwo_pos)
    rw [fmul_div_assoc, fmul_one] at hm
    exact hm
  have h1 : ω ≤ ((1 : R) + 1) * ofNatR L / syndeticC0 ε := by
    apply fle_of_mul_le_mul_right _ hC0pos
    rw [fdiv_mul_cancel (fne_of_gt hC0pos)]
    have h2 := fmul_le_mul_of_nonneg_left hc0_le (fle_of_lt hs.omega_pos)
    rw [fmul_div_cancel (fne_of_gt hs.omega_pos)] at h2
    refine fle_trans h2 ?_
    have hL1 : (1 : R) ≤ ofNatR L := by
      have h := fofNat_le_ofNat (R := R) hs.L_pos
      change (0 : R) + 1 ≤ ofNatR L at h
      rw [fzero_add] at h
      exact h
    have h3 := fmul_le_mul_of_nonneg_left hL1 (fle_of_lt ftwo_pos)
    rw [fmul_one] at h3
    exact h3
  unfold syndeticCP
  have hnn : 0 ≤ ((1 : R) + 1) * ofNatR L * ofNatR (L - 1) :=
    fmul_nonneg (fmul_nonneg (fle_of_lt ftwo_pos) (fofNat_nonneg L)) (fofNat_nonneg (L - 1))
  have hadd := fadd_le_add_left hnn (((1 : R) + 1) * ofNatR L / syndeticC0 ε)
  rw [fadd_zero] at hadd
  exact fle_trans h1 hadd

end SpectralGap

/-! ## Section 5: Elementary Commuting-Positivity and Telescoping Bound -/

section Telescoping
variable {R : Type} [LinearOrderedField R]

/-- Operator A(u) = (I - P)u. -/
def opA (ap : AnisotropicParams R) (u : Int → R) (k : Int) : R :=
  u k - markovP ap u k

/-- Operator B_δ(u) = (I + P - δ I)u. -/
def opB (ap : AnisotropicParams R) (δ : R) (u : Int → R) (k : Int) : R :=
  u k + markovP ap u k - δ * u k

theorem suppIn_opA (ap : AnisotropicParams R) {M : Nat} {u : Int → R} (hu : SuppIn M u) :
    SuppIn (M + 1) (opA ap u) := by
  intro k hk; unfold opA
  rw [hu k (by omega), suppIn_markovP ap hu k hk, fsub_self]

theorem suppIn_opB (ap : AnisotropicParams R) (δ : R) {M : Nat} {u : Int → R} (hu : SuppIn M u) :
    SuppIn (M + 1) (opB ap δ u) := by
  intro k hk; unfold opB
  rw [hu k (by omega), suppIn_markovP ap hu k hk, fmul_zero, fzero_add, fsub_self]

theorem markovP_linear_add (ap : AnisotropicParams R) (u v : Int → R) (k : Int) :
    markovP ap (fun j => u j + v j) k = markovP ap u k + markovP ap v k := by
  unfold markovP
  rw [fleft_distrib, fleft_distrib, fleft_distrib]
  generalize ap.p k * u (k + 1) = a1
  generalize ap.p k * v (k + 1) = b1
  generalize ap.p k * u (k - 1) = a2
  generalize ap.p k * v (k - 1) = b2
  generalize ((1 : R) - ((1 : R) + 1) * ap.p k) * u k = a3
  generalize ((1 : R) - ((1 : R) + 1) * ap.p k) * v k = b3
  rw [fadd_assoc a1 b1 (a2 + b2), ← fadd_assoc b1 a2 b2, fadd_comm b1 a2,
      fadd_assoc a2 b1 b2, ← fadd_assoc a1 a2 (b1 + b2)]
  rw [fadd_assoc (a1 + a2) (b1 + b2) (a3 + b3), ← fadd_assoc (b1 + b2) a3 b3,
      fadd_comm (b1 + b2) a3, fadd_assoc a3 (b1 + b2) b3, ← fadd_assoc (a1 + a2) a3]

theorem markovP_linear_sub (ap : AnisotropicParams R) (u v : Int → R) (k : Int) :
    markovP ap (fun j => u j - v j) k = markovP ap u k - markovP ap v k := by
  unfold markovP
  rw [fmul_sub, fmul_sub, fmul_sub]
  generalize ap.p k * u (k + 1) = a1
  generalize ap.p k * v (k + 1) = b1
  generalize ap.p k * u (k - 1) = a2
  generalize ap.p k * v (k - 1) = b2
  generalize ((1 : R) - ((1 : R) + 1) * ap.p k) * u k = a3
  generalize ((1 : R) - ((1 : R) + 1) * ap.p k) * v k = b3
  rw [fsub_eq_add_neg a1 b1, fsub_eq_add_neg a2 b2, fsub_eq_add_neg a3 b3,
      fsub_eq_add_neg (a1 + a2 + a3), fneg_add, fneg_add]
  rw [fadd_assoc a1 (-b1) (a2 + -b2), ← fadd_assoc (-b1) a2 (-b2), fadd_comm (-b1) a2,
      fadd_assoc a2 (-b1) (-b2), ← fadd_assoc a1 a2 (-b1 + -b2)]
  rw [fadd_assoc (a1 + a2) (-b1 + -b2) (a3 + -b3), ← fadd_assoc (-b1 + -b2) a3 (-b3),
      fadd_comm (-b1 + -b2) a3, fadd_assoc a3 (-b1 + -b2) (-b3), ← fadd_assoc (a1 + a2) a3]

theorem markovP_linear_scale (ap : AnisotropicParams R) (c : R) (u : Int → R) (k : Int) :
    markovP ap (fun j => c * u j) k = c * markovP ap u k := by
  unfold markovP
  rw [fleft_distrib, fleft_distrib]
  have h1 : ap.p k * (c * u (k + 1)) = c * (ap.p k * u (k + 1)) := by
    rw [← fmul_assoc, fmul_comm (ap.p k) c, fmul_assoc]
  have h2 : ap.p k * (c * u (k - 1)) = c * (ap.p k * u (k - 1)) := by
    rw [← fmul_assoc, fmul_comm (ap.p k) c, fmul_assoc]
  have h3 : ((1 : R) - ((1 : R) + 1) * ap.p k) * (c * u k) =
      c * (((1 : R) - ((1 : R) + 1) * ap.p k) * u k) := by
    rw [← fmul_assoc, fmul_comm _ c, fmul_assoc]
  rw [h1, h2, h3]

theorem opA_add_opB (ap : AnisotropicParams R) (δ : R) (u : Int → R) (k : Int) :
    opA ap u k + opB ap δ u k = (((1 : R) + 1) - δ) * u k := by
  unfold opA opB
  rw [fsub_mul, fright_distrib 1 1, fone_mul]
  generalize u k = x
  generalize markovP ap u k = y
  rw [fsub_eq_add_neg x y, fsub_eq_add_neg (x + y) (δ * x), fsub_eq_add_neg (x + x) (δ * x)]
  rw [← fadd_assoc (x + -y) (x + y) (-(δ * x)), fadd_assoc x (-y) (x + y),
      fadd_comm x y, ← fadd_assoc (-y) y x, fneg_add_cancel, fzero_add]

theorem opA_opB_comm (ap : AnisotropicParams R) (δ : R) (u : Int → R) (k : Int) :
    opA ap (opB ap δ u) k = opB ap δ (opA ap u) k := by
  unfold opA opB
  dsimp only
  rw [markovP_linear_sub, markovP_linear_add, markovP_linear_scale]
  rw [markovP_linear_sub, fmul_sub]
  generalize u k = x
  generalize markovP ap u k = y
  generalize markovP ap (markovP ap u) k = z
  -- LHS: (x + y - δ*x) - (y + z - δ*y) = x - z - δ*x + δ*y
  -- RHS: (x - y) + (y - z) - (δ*x - δ*y) = x - z - δ*x + δ*y
  generalize δ * x = dx
  generalize δ * y = dy
  rw [fsub_eq_add_neg (x + y) dx, fsub_eq_add_neg (y + z) dy, fsub_eq_add_neg (x + y + -dx),
      fneg_add, fneg_add, fneg_neg]
  rw [fsub_eq_add_neg x y, fsub_eq_add_neg y z, fsub_eq_add_neg dx dy, fsub_eq_add_neg ((x + -y) + (y + -z)),
      fneg_add, fneg_neg]
  rw [fadd_assoc x (-y) (y + -z), ← fadd_assoc (-y) y (-z), fneg_add_cancel, fzero_add]
  rw [fadd_assoc (x + y) (-dx) ((-y + -z) + dy),
      fadd_comm (-dx) ((-y + -z) + dy),
      fadd_assoc (-y + -z) dy (-dx), fadd_comm dy (-dx),
      ← fadd_assoc (x + y) (-y + -z) (-dx + dy)]
  congr 1
  rw [fadd_assoc x y (-y + -z), ← fadd_assoc y (-y) (-z), fadd_neg_cancel, fzero_add]

theorem opA_selfadj (ap : AnisotropicParams R) {M : Nat} {u v : Int → R}
    (hu : SuppIn M u) (hv : SuppIn M v) :
    ipPi ap (M + 1) (opA ap u) v = ipPi ap (M + 1) u (opA ap v) := by
  have h1 : ipPi ap (M + 1) (opA ap u) v = ipPi ap (M + 1) u v - ipPi ap (M + 1) (markovP ap u) v := by
    rw [ipPi_comm]
    change ipPi ap (M + 1) v (fun k => u k - markovP ap u k) = _
    rw [ipPi_sub_right, ipPi_comm _ _ v u, ipPi_comm _ _ v (markovP ap u)]
  have h2 : ipPi ap (M + 1) u (opA ap v) = ipPi ap (M + 1) u v - ipPi ap (M + 1) u (markovP ap v) :=
    ipPi_sub_right ap (M + 1) u v (markovP ap v)
  rw [h1, h2, ipPi_markovP_selfadj ap hu hv]

theorem opB_selfadj (ap : AnisotropicParams R) (δ : R) {M : Nat} {u v : Int → R}
    (hu : SuppIn M u) (hv : SuppIn M v) :
    ipPi ap (M + 1) (opB ap δ u) v = ipPi ap (M + 1) u (opB ap δ v) := by
  have h1 : ipPi ap (M + 1) (opB ap δ u) v =
      ipPi ap (M + 1) u v + ipPi ap (M + 1) (markovP ap u) v - δ * ipPi ap (M + 1) u v := by
    rw [ipPi_comm]
    change ipPi ap (M + 1) v (fun k => u k + markovP ap u k - δ * u k) = _
    rw [ipPi_sub_right, ipPi_add_right, ipPi_scale_right,
        ipPi_comm _ _ v u, ipPi_comm _ _ v (markovP ap u)]
  have h2 : ipPi ap (M + 1) u (opB ap δ v) =
      ipPi ap (M + 1) u v + ipPi ap (M + 1) u (markovP ap v) - δ * ipPi ap (M + 1) u v := by
    change ipPi ap (M + 1) u (fun k => v k + markovP ap v k - δ * v k) = _
    rw [ipPi_sub_right, ipPi_add_right, ipPi_scale_right]
  rw [h1, h2, ipPi_markovP_selfadj ap hu hv]

/-- Elementary 3-line Commuting-Positivity Lemma (NO spectral theorem needed!):
    If δ < 2 and ⟨v, (I + P - δ I) v⟩_π ≥ 0 for all finitely supported v,
    then ⟨u, (I - P)(I + P - δ I) u⟩_π ≥ 0 for all finitely supported u. -/
theorem ipPi_commuting_pos (ap : AnisotropicParams R) {δ : R} (hδ_lt : δ < (1 : R) + 1)
    (hgap : ∀ (K : Nat) (v : Int → R), SuppIn K v →
      δ * ipPi ap (K + 1) v v ≤ ipPi ap (K + 1) v (fun k => v k + markovP ap v k))
    {M : Nat} {u : Int → R} (hu : SuppIn M u) :
    0 ≤ ipPi ap (M + 2) u (opA ap (opB ap δ u)) := by
  have h2d : 0 < ((1 : R) + 1) - δ := fsub_pos.mpr hδ_lt
  apply fle_of_mul_le_mul_left (c := ((1 : R) + 1) - δ) _ h2d
  rw [fmul_zero]
  -- (2 - δ) ⟨u, A(B u)⟩ = ⟨u, A(B(A u))⟩ + ⟨u, B(A(B u))⟩ = ⟨A u, B(A u)⟩ + ⟨B u, A(B u)⟩ ≥ 0
  have hM23 : ipPi ap (M + 2) u (opA ap (opB ap δ u)) = ipPi ap (M + 3) u (opA ap (opB ap δ u)) :=
    (ipPi_eq_of_suppIn ap (Nat.le_succ (M + 2)) (suppIn_mono (by omega) hu)).symm
  rw [hM23, ← ipPi_scale_right]
  have hfun : (fun k => (((1 : R) + 1) - δ) * opA ap (opB ap δ u) k) =
      (fun k => opA ap (opB ap δ (opA ap u)) k + opB ap δ (opA ap (opB ap δ u)) k) := by
    funext k
    rw [← opA_add_opB ap δ (opA ap (opB ap δ u)) k]
    congr 1
    have hcomm : opB ap δ (opA ap u) = opA ap (opB ap δ u) :=
      funext (fun j => (opA_opB_comm ap δ u j).symm)
    rw [hcomm]
  rw [hfun, ipPi_add_right]
  have h1 : ipPi ap (M + 3) u (opA ap (opB ap δ (opA ap u))) =
      ipPi ap (M + 3) (opA ap u) (opB ap δ (opA ap u)) :=
    (opA_selfadj ap (suppIn_mono (by omega) hu) (suppIn_opB ap δ (suppIn_opA ap hu))).symm
  have h2 : ipPi ap (M + 3) u (opB ap δ (opA ap (opB ap δ u))) =
      ipPi ap (M + 3) (opB ap δ u) (opA ap (opB ap δ u)) :=
    (opB_selfadj ap δ (suppIn_mono (by omega) hu) (suppIn_opA ap (suppIn_opB ap δ hu))).symm
  rw [h1, h2]
  have hterm1 : 0 ≤ ipPi ap (M + 3) (opA ap u) (opB ap δ (opA ap u)) := by
    rw [ipPi_eq_of_suppIn ap (Nat.le_succ (M + 2)) (suppIn_mono (by omega) (suppIn_opA ap hu))]
    have hsub : ipPi ap (M + 2) (opA ap u) (opB ap δ (opA ap u)) =
        ipPi ap (M + 2) (opA ap u) (fun k => opA ap u k + markovP ap (opA ap u) k) -
        δ * ipPi ap (M + 2) (opA ap u) (opA ap u) := by
      unfold opB
      rw [ipPi_sub_right, ipPi_scale_right]
    rw [hsub, fsub_nonneg]
    exact hgap (M + 1) (opA ap u) (suppIn_opA ap hu)
  have hterm2 : 0 ≤ ipPi ap (M + 3) (opB ap δ u) (opA ap (opB ap δ u)) := by
    rw [ipPi_eq_of_suppIn ap (Nat.le_succ (M + 2)) (suppIn_mono (by omega) (suppIn_opB ap δ hu))]
    exact ipPi_sub_markovP_nonneg ap (suppIn_opB ap δ hu)
  exact fadd_nonneg hterm1 hterm2

/-- Operator bound: ⟨u, (P^2 - P) u⟩_π ≤ (1/δ - 1) ⟨u, (I - P^2) u⟩_π. -/
theorem ipPi_p2_sub_p_le (ap : AnisotropicParams R) {δ : R} (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : R) + 1)
    (hgap : ∀ (K : Nat) (v : Int → R), SuppIn K v →
      δ * ipPi ap (K + 1) v v ≤ ipPi ap (K + 1) v (fun k => v k + markovP ap v k))
    {M : Nat} {u : Int → R} (hu : SuppIn M u) :
    ipPi ap (M + 2) u (fun k => markovP ap (markovP ap u) k - markovP ap u k) ≤
    ((1 : R) / δ - 1) * ipPi ap (M + 2) u (fun k => u k - markovP ap (markovP ap u) k) := by
  rw [← fsub_nonneg]
  have hident : ((1 : R) / δ - 1) * ipPi ap (M + 2) u (fun k => u k - markovP ap (markovP ap u) k) -
      ipPi ap (M + 2) u (fun k => markovP ap (markovP ap u) k - markovP ap u k) =
      ((1 : R) / δ) * ipPi ap (M + 2) u (opA ap (opB ap δ u)) := by
    rw [← ipPi_scale_right, ← ipPi_scale_right, ← ipPi_sub_right]
    congr 1
    funext k
    unfold opA opB
    rw [markovP_linear_sub, markovP_linear_add, markovP_linear_scale]
    generalize u k = x
    generalize markovP ap u k = y
    generalize markovP ap (markovP ap u) k = z
    have hδ : ((1 : R) / δ) * δ = 1 := fdiv_mul_cancel (fne_of_gt hδ_pos)
    rw [fsub_mul, fone_mul, fmul_sub ((1 : R) / δ), fmul_sub ((1 : R) / δ),
        fmul_sub ((1 : R) / δ), fmul_sub ((1 : R) / δ), fleft_distrib ((1 : R) / δ), fleft_distrib ((1 : R) / δ),
        ← fmul_assoc ((1 : R) / δ) δ x, ← fmul_assoc ((1 : R) / δ) δ y, hδ, fone_mul, fone_mul]
    -- Simplify both sides to (1/δ)*x - (1/δ)*z - x + y
    generalize ((1 : R) / δ) * x = ax
    generalize ((1 : R) / δ) * y = ay
    generalize ((1 : R) / δ) * z = az
    -- LHS: (ax - az - (x - z)) - (z - y)
    -- RHS: (ax + ay - x) - (ay + az - y)
    rw [fsub_eq_add_neg (ax - az) (x - z), fneg_sub, fsub_eq_add_neg ax az, fsub_eq_add_neg z x,
        fsub_eq_add_neg ((ax + -az) + (z + -x)) (z - y), fneg_sub, fsub_eq_add_neg y z]
    rw [fsub_eq_add_neg (ax + ay) x, fsub_eq_add_neg (ay + az) y, fsub_eq_add_neg (ax + ay + -x),
        fneg_add, fneg_add, fneg_neg]
    -- Simplify LHS: ax + -az + (z + -x) + (y + -z) = ax + -az + -x + y
    rw [fadd_assoc (ax + -az) (z + -x) (y + -z), fadd_comm z (-x),
        fadd_assoc (-x) z (y + -z), fadd_comm y (-z), ← fadd_assoc z (-z) y, fadd_neg_cancel, fzero_add]
    -- Simplify RHS: ax + ay + -x + ((-ay + -az) + y) = ax + -az + -x + y
    rw [fadd_assoc (ax + ay) (-x) ((-ay + -az) + y),
        fadd_comm (-x) ((-ay + -az) + y), fadd_assoc (-ay + -az) y (-x),
        fadd_comm y (-x), ← fadd_assoc (ax + ay) (-ay + -az) (-x + y)]
    congr 1
    rw [fadd_assoc ax ay (-ay + -az), ← fadd_assoc ay (-ay) (-az), fadd_neg_cancel, fzero_add]
  rw [hident]
  exact fmul_nonneg (fle_of_lt (fdiv_pos fzero_lt_one hδ_pos)) (ipPi_commuting_pos ap hδ_lt hgap hu)

/-- Exact Telescoping Bound for Condition (iii):
    For all n ≤ N, ∑_{m=n}^N (P(C_2(2m+2)=0) - P(C_2(2m+1)=0)) ≤ (1/δ - 1) * P(C_2(2n)=0). -/
theorem condIIISum_le_telescoping {ap : AnisotropicParams R} {ω ε : R} {L : Nat}
    (hs : Syndetic ap ω ε L) (n N : Nat) (hnN : n ≤ N) :
    condIIISum ap n N ≤ ((1 : R) / syndeticDelta ω ε L - 1) * retProb ap (2 * n) := by
  let δ := syndeticDelta ω ε L
  have hδ_pos : 0 < δ := syndeticDelta_pos hs
  have hδ_le : δ ≤ 1 := syndeticDelta_le_one hs
  have hδ_lt : δ < (1 : R) + 1 := flt_of_le_of_lt hδ_le (by
    have h := fadd_lt_add_left fzero_lt_one (1 : R); rw [fadd_zero] at h; exact h)
  have hgap : ∀ (K : Nat) (v : Int → R), SuppIn K v →
      δ * ipPi ap (K + 1) v v ≤ ipPi ap (K + 1) v (fun k => v k + markovP ap v k) :=
    fun _ _ hv => spectral_gap_of_syndetic hs hv
  -- Pointwise bound: P(2m+2) - P(2m+1) ≤ (1/δ - 1) * (P(2m) - P(2m+2))
  have hstep : ∀ m : Nat,
      retProb ap (2 * m + 2) - retProb ap (2 * m + 1) ≤
      ((1 : R) / δ - 1) * (retProb ap (2 * m) - retProb ap (2 * m + 2)) := by
    intro m
    have hle := ipPi_p2_sub_p_le ap hδ_pos hδ_lt hgap (suppIn_heatA ap m)
    have hmul := fmul_le_mul_of_nonneg_left hle (fle_of_lt (ap.pos 0))
    rw [ipPi_sub_right, ipPi_sub_right, fmul_sub] at hmul
    rw [← fmul_assoc, fmul_comm (ap.p 0) ((1 : R) / δ - 1), fmul_assoc, fmul_sub] at hmul
    have h0 := retProb_eq_p0_mul_ipPi ap m 0 (m + 2) (by omega)
    have h1 := retProb_eq_p0_mul_ipPi ap m 1 (m + 2) (by omega)
    have h2 := retProb_eq_p0_mul_ipPi ap m 2 (m + 2) (by omega)
    have ha1 : markovP ap (heatA ap m) = heatA ap (m + 1) := rfl
    have ha2 : markovP ap (heatA ap (m + 1)) = heatA ap (m + 2) := rfl
    rw [ha1, ha2] at hmul
    have hz0 : m + 0 = m := Nat.add_zero m
    rw [hz0, Nat.add_zero] at h0
    rw [h0, h1, h2] at hmul
    exact hmul
  -- Sum over m = n .. N
  unfold condIIISum
  have hsum_le : sumInt (n : Int) (N + 1 - n) (fun m => retProb ap (2 * m.toNat + 2) - retProb ap (2 * m.toNat + 1)) ≤
      sumInt (n : Int) (N + 1 - n) (fun m => ((1 : R) / δ - 1) * (retProb ap (2 * m.toNat) - retProb ap (2 * m.toNat + 2))) := by
    apply sumInt_le
    intro i _
    exact hstep ((n : Int) + (i : Int)).toNat
  refine fle_trans hsum_le ?_
  rw [sumInt_mul_left]
  -- Telescope ∑_{m=n}^N (retProb(2m) - retProb(2m+2)) = retProb(2n) - retProb(2(N+1)) ≤ retProb(2n)
  have htel : sumInt (n : Int) (N + 1 - n) (fun m => retProb ap (2 * m.toNat) - retProb ap (2 * m.toNat + 2)) =
      retProb ap (2 * n) - retProb ap (2 * (N + 1)) := by
    have hrew : sumInt (n : Int) (N + 1 - n) (fun m => retProb ap (2 * m.toNat) - retProb ap (2 * m.toNat + 2)) =
        sumInt (n : Int) (N + 1 - n) (fun m => -(retProb ap (2 * (m + 1).toNat)) - -(retProb ap (2 * m.toNat))) := by
      apply sumInt_congr
      intro i _
      have hm : ((n : Int) + (i : Int) + 1).toNat = ((n : Int) + (i : Int)).toNat + 1 := by omega
      rw [hm]
      have hidx : 2 * (((n : Int) + (i : Int)).toNat + 1) = 2 * ((n : Int) + (i : Int)).toNat + 2 := by omega
      rw [hidx, fsub_eq_add_neg (-retProb ap _), fneg_neg, fadd_comm, fsub_eq_add_neg]
    rw [hrew, sumInt_telescope (n : Int) (N + 1 - n) (fun m => -(retProb ap (2 * m.toNat)))]
    have hhi : ((n : Int) + ((N + 1 - n : Nat) : Int)).toNat = N + 1 := by omega
    have hlo : (n : Int).toNat = n := by omega
    rw [hhi, hlo, fsub_eq_add_neg, fneg_neg, fadd_comm, fsub_eq_add_neg]
  rw [htel]
  have hcoeff_nn : 0 ≤ (1 : R) / δ - 1 := by
    rw [fsub_nonneg, fone_div]
    have h := finv_le_inv hδ_pos hδ_le
    have h1 : fInv (1 : R) = 1 := by
      have := fmul_inv_cancel (fne_of_gt (fzero_lt_one (R := R)))
      rw [fone_mul] at this
      exact this
    rw [h1] at h
    exact h
  apply fmul_le_mul_of_nonneg_left _ hcoeff_nn
  rw [← fsub_nonneg]
  have : retProb ap (2 * n) - (retProb ap (2 * n) - retProb ap (2 * (N + 1))) = retProb ap (2 * (N + 1)) := by
    rw [fsub_eq_add_neg, fneg_sub, fsub_eq_add_neg, fadd_comm (retProb ap (2 * (N + 1))),
        ← fadd_assoc, fadd_neg_cancel, fzero_add]
  rw [this]
  exact heatA_nonneg ap (2 * (N + 1)) 0

/-- Coercivity of the two-step Dirichlet form:
    δ * ∑ (u(k+1) - u(k))^2 ≤ ⟨u, (I - P^2) u⟩_π. -/
theorem ipPi_sub_p2_ge_delta_grad {ap : AnisotropicParams R} {ω ε : R} {L : Nat}
    (hs : Syndetic ap ω ε L) {M : Nat} {u : Int → R} (hu : SuppIn M u) :
    syndeticDelta ω ε L * sumSym (M + 1) (fun k => (u (k + 1) - u k) * (u (k + 1) - u k)) ≤
    ipPi ap (M + 2) u (fun k => u k - markovP ap (markovP ap u) k) := by
  let δ := syndeticDelta ω ε L
  have hδ_lt : δ < (1 : R) + 1 := flt_of_le_of_lt (syndeticDelta_le_one hs) (by
    have h := fadd_lt_add_left fzero_lt_one (1 : R); rw [fadd_zero] at h; exact h)
  have hgap : ∀ (K : Nat) (v : Int → R), SuppIn K v →
      δ * ipPi ap (K + 1) v v ≤ ipPi ap (K + 1) v (fun k => v k + markovP ap v k) :=
    fun _ _ hv => spectral_gap_of_syndetic hs hv
  rw [← ipPi_sub_markovP ap hu]
  rw [← ipPi_eq_of_suppIn ap (Nat.le_succ (M + 1)) (suppIn_mono (by omega) hu)]
  rw [← fsub_nonneg]
  have hident : ipPi ap (M + 2) u (fun k => u k - markovP ap (markovP ap u) k) -
      δ * ipPi ap (M + 2) u (fun k => u k - markovP ap u k) =
      ipPi ap (M + 2) u (opA ap (opB ap δ u)) := by
    rw [← ipPi_scale_right, ← ipPi_sub_right]
    congr 1
    funext k
    unfold opA opB
    rw [markovP_linear_sub, markovP_linear_add, markovP_linear_scale, fmul_sub]
    generalize u k = x
    generalize markovP ap u k = y
    generalize markovP ap (markovP ap u) k = z
    rw [fsub_eq_add_neg x z, fsub_eq_add_neg (δ * x) (δ * y), fsub_eq_add_neg (x + -z), fneg_add, fneg_neg]
    rw [fsub_eq_add_neg (x + y) (δ * x), fsub_eq_add_neg (y + z) (δ * y), fsub_eq_add_neg (x + y + -(δ * x)),
        fneg_add, fneg_add, fneg_neg]
    rw [fadd_assoc (x + y) (-(δ * x)) ((-y + -z) + δ * y), fadd_comm (-(δ * x)) ((-y + -z) + δ * y),
        fadd_assoc (-y + -z) (δ * y) (-(δ * x)), fadd_comm (δ * y) (-(δ * x)),
        ← fadd_assoc (x + y) (-y + -z) (-(δ * x) + δ * y)]
    congr 1
    rw [fadd_assoc x y (-y + -z), ← fadd_assoc y (-y) (-z), fadd_neg_cancel, fzero_add]
  rw [hident]
  exact ipPi_commuting_pos ap hδ_lt hgap hu

end Telescoping

/-! ## Section 6: 1D Discrete Nash Inequality and Return-Probability Decay O(1/√n) -/

section NashDecay
variable {R : Type} [LinearOrderedField R]

/-- Maximum of a function on {lo, ..., lo + len - 1} for len ≥ 1. -/
theorem exists_max_on_interval (lo : Int) (n : Nat) (hn : 0 < n) (u : Int → R) :
    ∃ k0 : Int, lo ≤ k0 ∧ k0 < lo + (n : Int) ∧
      ∀ i : Nat, i < n → u (lo + (i : Int)) ≤ u k0 := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨lo, Int.le_refl lo, by omega, ?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [fle_refl]
    | succ m' =>
      obtain ⟨k0, hlo, hhi, hmax⟩ := ih (Nat.zero_lt_succ m')
      let kLast : Int := lo + ((m' + 1 : Nat) : Int)
      cases fle_total (u k0) (u kLast) with
      | inl hle =>
        refine ⟨kLast, by omega, by omega, ?_⟩
        intro i hi
        by_cases hil : i < m' + 1
        · exact fle_trans (hmax i hil) hle
        · have heq : i = m' + 1 := by omega
          subst heq
          exact fle_refl _
      | inr hle =>
        refine ⟨k0, hlo, by omega, ?_⟩
        intro i hi
        by_cases hil : i < m' + 1
        · exact hmax i hil
        · have heq : i = m' + 1 := by omega
          subst heq
          exact hle

/-- 1D Discrete Nash Inequality for non-negative finitely supported u:
    (∑ u_k^2)^3 ≤ (∑ (u(k+1) - u(k))^2) * (∑ u_k)^4. -/
theorem discrete_nash_1d {M : Nat} {u : Int → R} (hu : SuppIn M u) (hnn : ∀ k : Int, 0 ≤ u k) :
    let L2 := sumSym (M + 1) (fun k => u k * u k)
    let L1 := sumSym (M + 1) u
    let G := sumSym (M + 1) (fun k => (u (k + 1) - u k) * (u (k + 1) - u k))
    L2 * L2 * L2 ≤ G * (L1 * L1 * (L1 * L1)) := by
  intro L2 L1 G
  have hL2_nn : 0 ≤ L2 := sumInt_nonneg (fun _ _ => fsq_nonneg _)
  have hL1_nn : 0 ≤ L1 := sumInt_nonneg (fun _ _ => hnn _)
  have hG_nn : 0 ≤ G := sumInt_nonneg (fun _ _ => fsq_nonneg _)
  -- Step 1: Pointwise bound u(k)^4 ≤ L2 * G for every k ∈ [-(M+1), M+1]
  have hpoint : ∀ k : Int, -((M + 1 : Nat) : Int) ≤ k → k ≤ ((M + 1 : Nat) : Int) →
      (u k * u k) * (u k * u k) ≤ L2 * G := by
    intro k hlo hhi
    -- 2 * u(k)^2 ≤ ∑_{j=-(M+1)}^{M+1} (u(j+1) + u(j)) * |u(j+1) - u(j)|
    have h2uk : ((1 : R) + 1) * (u k * u k) ≤
        sumSym (M + 1) (fun j => (u (j + 1) + u j) * fAbs (u (j + 1) - u j)) := by
      let len1 : Nat := (k - (-((M + 1 : Nat) : Int))).toNat
      let len2 : Nat := (((M + 1 : Nat) : Int) - k).toNat
      have hleft : u k * u k = sumInt (-((M + 1 : Nat) : Int)) len1 (fun j => u (j + 1) * u (j + 1) - u j * u j) := by
        rw [sumInt_telescope (-((M + 1 : Nat) : Int)) len1 (fun j => u j * u j)]
        have hidx : -((M + 1 : Nat) : Int) + (len1 : Int) = k := by omega
        have hzero : u (-((M + 1 : Nat) : Int)) = 0 := hu _ (by omega)
        rw [hidx, hzero, fzero_mul, fsub_zero]
      have hright : u k * u k = sumInt k (len2 + 1) (fun j => u j * u j - u (j + 1) * u (j + 1)) := by
        have htel := sumInt_telescope k (len2 + 1) (fun j => -(u j * u j))
        have hcongr : sumInt k (len2 + 1) (fun j => u j * u j - u (j + 1) * u (j + 1)) =
            sumInt k (len2 + 1) (fun j => -(u (j + 1) * u (j + 1)) - -(u j * u j)) := by
          apply sumInt_congr
          intro i _
          rw [fsub_eq_add_neg (-(u _ * u _)), fneg_neg, fadd_comm, fsub_eq_add_neg]
        rw [hcongr, htel]
        have hidx : k + ((len2 + 1 : Nat) : Int) = ((M + 2 : Nat) : Int) := by omega
        have hzero : u ((M + 2 : Nat) : Int) = 0 := hu _ (by omega)
        rw [hidx, hzero, fzero_mul, fneg_zero, fsub_eq_add_neg, fneg_neg, fzero_add]
      have hbound1 : sumInt (-((M + 1 : Nat) : Int)) len1 (fun j => u (j + 1) * u (j + 1) - u j * u j) ≤
          sumInt (-((M + 1 : Nat) : Int)) len1 (fun j => (u (j + 1) + u j) * fAbs (u (j + 1) - u j)) := by
        apply sumInt_le
        intro i _
        have ha_nn : 0 ≤ u (-((M + 1 : Nat) : Int) + (i : Int) + 1) := hnn _
        have hb_nn : 0 ≤ u (-((M + 1 : Nat) : Int) + (i : Int)) := hnn _
        generalize u (-((M + 1 : Nat) : Int) + (i : Int) + 1) = a at ha_nn ⊢
        generalize u (-((M + 1 : Nat) : Int) + (i : Int)) = b at hb_nn ⊢
        have hfac : a * a - b * b = (a + b) * (a - b) := by
          rw [fright_distrib, fmul_sub, fmul_sub, fmul_comm b a]
          rw [fsub_eq_add_neg (a * a) (a * b), fsub_eq_add_neg (a * b) (b * b),
              fadd_assoc (a * a) (-(a * b)), ← fadd_assoc (-(a * b)) (a * b),
              fneg_add_cancel, fzero_add, fsub_eq_add_neg]
        rw [hfac]
        exact fmul_le_mul_of_nonneg_left (fle_fAbs (a - b)) (fadd_nonneg ha_nn hb_nn)
      have hbound2 : sumInt k (len2 + 1) (fun j => u j * u j - u (j + 1) * u (j + 1)) ≤
          sumInt k (len2 + 1) (fun j => (u (j + 1) + u j) * fAbs (u (j + 1) - u j)) := by
        apply sumInt_le
        intro i _
        have ha_nn : 0 ≤ u (k + (i : Int) + 1) := hnn _
        have hb_nn : 0 ≤ u (k + (i : Int)) := hnn _
        generalize u (k + (i : Int) + 1) = a at ha_nn ⊢
        generalize u (k + (i : Int)) = b at hb_nn ⊢
        have hfac : b * b - a * a = (a + b) * (-(a - b)) := by
          rw [fmul_neg, fright_distrib, fmul_sub, fmul_sub, fmul_comm b a,
              fsub_eq_add_neg (a * a) (a * b), fsub_eq_add_neg (a * b) (b * b),
              fadd_assoc (a * a) (-(a * b)), ← fadd_assoc (-(a * b)) (a * b),
              fneg_add_cancel, fzero_add, ← fsub_eq_add_neg, fneg_sub]
        rw [hfac]
        exact fmul_le_mul_of_nonneg_left (fneg_le_fAbs (a - b)) (fadd_nonneg ha_nn hb_nn)
      have hsum_eq : sumSym (M + 1) (fun j => (u (j + 1) + u j) * fAbs (u (j + 1) - u j)) =
          sumInt (-((M + 1 : Nat) : Int)) len1 (fun j => (u (j + 1) + u j) * fAbs (u (j + 1) - u j)) +
          sumInt k (len2 + 1) (fun j => (u (j + 1) + u j) * fAbs (u (j + 1) - u j)) := by
        unfold sumSym
        have hlen : 2 * (M + 1) + 1 = len1 + (len2 + 1) := by omega
        rw [hlen, sumInt_split]
        have hidx : -((M + 1 : Nat) : Int) + (len1 : Int) = k := by omega
        rw [hidx]
      rw [fright_distrib 1 1, fone_mul, hsum_eq]
      have hsum_lr := fadd_le_add hbound1 hbound2
      rw [← hleft, ← hright] at hsum_lr
      exact hsum_lr
    -- Square both sides and apply Cauchy-Schwarz
    have hsq_le : (((1 : R) + 1) * (u k * u k)) * (((1 : R) + 1) * (u k * u k)) ≤
        (sumSym (M + 1) (fun j => (u (j + 1) + u j) * fAbs (u (j + 1) - u j))) *
        (sumSym (M + 1) (fun j => (u (j + 1) + u j) * fAbs (u (j + 1) - u j))) :=
      fmul_le_mul h2uk h2uk (fmul_nonneg (fle_of_lt ftwo_pos) (fsq_nonneg _))
        (sumInt_nonneg (fun _ _ => fmul_nonneg (fadd_nonneg (hnn _) (hnn _)) (fAbs_nonneg _)))
    have hcs := sumInt_cauchy_schwarz (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1)
      (fun j => u (j + 1) + u j) (fun j => fAbs (u (j + 1) - u j))
    have hcs_rhs2 : sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1)
        (fun j => fAbs (u (j + 1) - u j) * fAbs (u (j + 1) - u j)) = G :=
      sumInt_congr (fun _ _ => fAbs_sq _)
    have hcs_rhs1 : sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1)
        (fun j => (u (j + 1) + u j) * (u (j + 1) + u j)) ≤ (((1 : R) + 1) * ((1 : R) + 1)) * L2 := by
      have h1 : sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1)
          (fun j => (u (j + 1) + u j) * (u (j + 1) + u j)) ≤
          sumInt (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1)
          (fun j => ((1 : R) + 1) * (u (j + 1) * u (j + 1)) + ((1 : R) + 1) * (u j * u j)) :=
        sumInt_le (fun _ _ => fsq_add_le _ _)
      refine fle_trans h1 ?_
      rw [sumInt_add, sumInt_mul_left, sumInt_mul_left]
      have hshift : sumSym (M + 1) (fun j => u (j + 1) * u (j + 1)) = L2 := by
        have hsupp : SuppIn M (fun j => u j * u j) := by
          intro j hj; dsimp only; rw [hu j hj, fzero_mul]
        exact sumSym_shift_of_suppIn hsupp
      change ((1 : R) + 1) * sumSym (M + 1) (fun j => u (j + 1) * u (j + 1)) + ((1 : R) + 1) * L2 ≤ _
      rw [hshift, ← fright_distrib, fleft_distrib ((1 : R) + 1) 1 1, fmul_one]
      exact fle_refl _
    rw [hcs_rhs2] at hcs
    have hcomb := fle_trans hsq_le (fle_trans hcs (fmul_le_mul_of_nonneg_right hcs_rhs1 hG_nn))
    have h4pos : (0 : R) < ((1 : R) + 1) * ((1 : R) + 1) := fmul_pos ftwo_pos ftwo_pos
    apply fle_of_mul_le_mul_left (c := ((1 : R) + 1) * ((1 : R) + 1)) _ h4pos
    have hlhs : (((1 : R) + 1) * ((1 : R) + 1)) * ((u k * u k) * (u k * u k)) =
        (((1 : R) + 1) * (u k * u k)) * (((1 : R) + 1) * (u k * u k)) := by
      generalize ((1 : R) + 1) = T
      generalize u k * u k = X
      rw [fmul_assoc T T (X * X), ← fmul_assoc T X X, fmul_comm T X, fmul_assoc X T X,
          ← fmul_assoc T X (T * X), fmul_comm T X]
    rw [hlhs, ← fmul_assoc (((1 : R) + 1) * ((1 : R) + 1)) L2 G]
    exact hcomb
  -- Step 2: Take the maximum k0 of u on [-(M+1), M+1]
  obtain ⟨k0, hk0_lo, hk0_hi, hk0_max⟩ :=
    exists_max_on_interval (-((M + 1 : Nat) : Int)) (2 * (M + 1) + 1) (by omega) u
  have hL2_le_max : L2 ≤ u k0 * L1 := by
    unfold L2 L1 sumSym
    rw [← sumInt_mul_left]
    apply sumInt_le
    intro i hi
    exact fmul_le_mul_of_nonneg_right (hk0_max i hi) (hnn _)
  -- Raise to 4th power: L2^4 ≤ u(k0)^4 * L1^4 ≤ L2 * G * L1^4
  have hL2_sq : L2 * L2 ≤ (u k0 * u k0) * (L1 * L1) := by
    have h := fmul_le_mul hL2_le_max hL2_le_max hL2_nn (fmul_nonneg (hnn k0) hL1_nn)
    have hr : (u k0 * L1) * (u k0 * L1) = (u k0 * u k0) * (L1 * L1) := by
      rw [fmul_assoc, ← fmul_assoc L1 (u k0) L1, fmul_comm L1 (u k0), fmul_assoc (u k0) L1 L1, ← fmul_assoc]
    rw [hr] at h
    exact h
  have hL2_4 : (L2 * L2) * (L2 * L2) ≤ ((u k0 * u k0) * (u k0 * u k0)) * ((L1 * L1) * (L1 * L1)) := by
    have h := fmul_le_mul hL2_sq hL2_sq (fmul_nonneg hL2_nn hL2_nn)
      (fmul_nonneg (fsq_nonneg (u k0)) (fsq_nonneg L1))
    have hr : ((u k0 * u k0) * (L1 * L1)) * ((u k0 * u k0) * (L1 * L1)) =
        ((u k0 * u k0) * (u k0 * u k0)) * ((L1 * L1) * (L1 * L1)) := by
      rw [fmul_assoc, ← fmul_assoc (L1 * L1) (u k0 * u k0), fmul_comm (L1 * L1) (u k0 * u k0),
          fmul_assoc (u k0 * u k0) (L1 * L1), ← fmul_assoc]
    rw [hr] at h
    exact h
  have hk0_bound : (u k0 * u k0) * (u k0 * u k0) ≤ L2 * G := hpoint k0 hk0_lo (by omega)
  have hL2_4_le : (L2 * L2) * (L2 * L2) ≤ (L2 * G) * ((L1 * L1) * (L1 * L1)) :=
    fle_trans hL2_4 (fmul_le_mul_of_nonneg_right hk0_bound (fsq_nonneg (L1 * L1)))
  -- Cancel L2
  cases flt_or_ge 0 L2 with
  | inl hL2_pos =>
    apply fle_of_mul_le_mul_left (c := L2) _ hL2_pos
    have hl : L2 * (L2 * L2 * L2) = (L2 * L2) * (L2 * L2) := by rw [fmul_assoc, fmul_assoc, ← fmul_assoc L2 L2]
    have hr : L2 * (G * (L1 * L1 * (L1 * L1))) = (L2 * G) * ((L1 * L1) * (L1 * L1)) := by
      rw [← fmul_assoc L2 G]
    rw [hl, hr]
    exact hL2_4_le
  | inr hL2_le0 =>
    have hL2_0 : L2 = 0 := fle_antisymm hL2_le0 hL2_nn
    rw [hL2_0, fzero_mul, fzero_mul]
    exact fmul_nonneg hG_nn (fsq_nonneg (L1 * L1))

/-- L1 bound on heatA: ∑_k a(m, k) ≤ 1 / (2 * p(0)). -/
theorem heatA_l1_le (ap : AnisotropicParams R) (m : Nat) :
    sumSym (m + 1) (heatA ap m) ≤ (1 : R) / (((1 : R) + 1) * ap.p 0) := by
  -- 2 * p(0) * ∑ a(m, k) ≤ ∑ p(k) * (1/p(k)) * ... actually:
  -- 2 * a(m, k) ≤ piWeight k * a(m, k) = (1/p(0)) * fwdP(m, k)
  have hle : ((1 : R) + 1) * ap.p 0 * sumSym (m + 1) (heatA ap m) ≤ sumSym (m + 1) (fwdP ap m) := by
    unfold sumSym
    rw [← sumInt_mul_left]
    apply sumInt_le
    intro i _
    generalize (-((m + 1 : Nat) : Int) + (i : Int)) = k
    rw [fmul_assoc ((1 : R) + 1) (ap.p 0), ← fwdP_reversible ap m k]
    rw [← fmul_assoc ((1 : R) + 1) (ap.p k)]
    have h2p : ((1 : R) + 1) * ap.p k ≤ 1 := by
      have h := fmul_le_mul_of_nonneg_left (ap.le_half k) (fle_of_lt ftwo_pos)
      rw [ftwo_mul_half] at h; exact h
    have hfnn : 0 ≤ fwdP ap m k := by
      have hrev := fwdP_reversible ap m k
      have hnn := fmul_nonneg (fle_of_lt (ap.pos 0)) (heatA_nonneg ap m k)
      rw [← hrev] at hnn
      apply fle_of_mul_le_mul_left (c := ap.p k) _ (ap.pos k)
      rw [fmul_zero]; exact hnn
    have hm := fmul_le_mul_of_nonneg_right h2p hfnn
    rw [fone_mul] at hm
    exact hm
  rw [sumSym_succ_of_suppIn (suppIn_fwdP ap m), sumSym_fwdP_eq_one ap m] at hle
  have h2p0 : 0 < ((1 : R) + 1) * ap.p 0 := fmul_pos ftwo_pos (ap.pos 0)
  have hdiv := fdiv_le_div_of_nonneg_right hle h2p0
  have hlhs : ((1 : R) + 1) * ap.p 0 * sumSym (m + 1) (heatA ap m) / (((1 : R) + 1) * ap.p 0) =
      sumSym (m + 1) (heatA ap m) := by
    rw [fmul_comm (((1 : R) + 1) * ap.p 0), ← fmul_div_assoc, fdiv_self (fne_of_gt h2p0), fmul_one]
  rw [hlhs] at hdiv
  exact hdiv

/-- Return probability P(C_2(2m) = 0) is strictly positive for every m ≥ 0. -/
theorem retProb_even_pos (ap : AnisotropicParams R) (m : Nat) : 0 < retProb ap (2 * m) := by
  -- P(C_2(2m) = 0) = p(0) * ⟨a(m), a(m)⟩_π ≥ p(0) * (1/p(0)) * a(m,0)^2...
  -- Even simpler: ∑_k fwdP(m, k) = 1, so by Cauchy-Schwarz on [-m, m] or just:
  -- a(m, k) cannot be identically zero since ∑ fwdP(m, k) = 1!
  have hsum1 := sumSym_fwdP_eq_one ap m
  have hE : retProb ap (2 * m) = ap.p 0 * ipPi ap m (heatA ap m) (heatA ap m) := by
    have h := retProb_eq_p0_mul_ipPi ap m 0 m (by omega)
    rw [Nat.add_zero, Nat.add_zero] at h
    exact h.symm
  rw [hE]
  apply fmul_pos (ap.pos 0)
  -- Show ipPi ap m (heatA ap m) (heatA ap m) > 0 since otherwise heatA ap m = 0 on [-m, m] contradicting sumSym = 1
  have hip_nn : 0 ≤ ipPi ap m (heatA ap m) (heatA ap m) :=
    sumInt_nonneg (fun _ _ => fmul_nonneg (fmul_nonneg (fle_of_lt (piWeight_pos ap _)) (heatA_nonneg ap m _)) (heatA_nonneg ap m _))
  cases flt_or_ge 0 (ipPi ap m (heatA ap m) (heatA ap m)) with
  | inl hpos => exact hpos
  | inr hle0 =>
    have hzero : ipPi ap m (heatA ap m) (heatA ap m) = 0 := fle_antisymm hle0 hip_nn
    -- If a sum of nonneg terms is 0, every term is 0
    have hall : ∀ i : Nat, i < 2 * m + 1 → fwdP ap m (-(m : Int) + (i : Int)) = 0 := by
      intro i hi
      have hterm_le : piWeight ap (-(m : Int) + (i : Int)) * heatA ap m (-(m : Int) + (i : Int)) *
          heatA ap m (-(m : Int) + (i : Int)) ≤ ipPi ap m (heatA ap m) (heatA ap m) := by
        unfold ipPi sumSym
        let lo0 : Int := -(m : Int)
        have hlen : 2 * m + 1 = i + (1 + (2 * m - i)) := by omega
        conv => rhs; rw [hlen]
        rw [sumInt_split, sumInt_split]
        have hnn : ∀ lo' len', 0 ≤ sumInt lo' len' (fun k => piWeight ap k * heatA ap m k * heatA ap m k) :=
          fun _ _ => sumInt_nonneg (fun _ _ => fmul_nonneg (fmul_nonneg (fle_of_lt (piWeight_pos ap _)) (heatA_nonneg ap m _)) (heatA_nonneg ap m _))
        have hsingle : sumInt (lo0 + (i : Int)) 1 (fun k => piWeight ap k * heatA ap m k * heatA ap m k) =
            piWeight ap (lo0 + (i : Int)) * heatA ap m (lo0 + (i : Int)) * heatA ap m (lo0 + (i : Int)) := by
          simp [sumInt, fzero_add]
        rw [hsingle]
        have hs1 := fadd_le_add_left (hnn (lo0 + (i : Int) + ((1 : Nat) : Int)) (2 * m - i))
          (piWeight ap (lo0 + (i : Int)) * heatA ap m (lo0 + (i : Int)) * heatA ap m (lo0 + (i : Int)))
        rw [fadd_zero] at hs1
        have hs2 := fadd_le_add_right (hnn lo0 i)
          (piWeight ap (lo0 + (i : Int)) * heatA ap m (lo0 + (i : Int)) * heatA ap m (lo0 + (i : Int)) +
           sumInt (lo0 + (i : Int) + ((1 : Nat) : Int)) (2 * m - i) (fun k => piWeight ap k * heatA ap m k * heatA ap m k))
        rw [fzero_add] at hs2
        exact fle_trans hs1 hs2
      rw [hzero] at hterm_le
      have hterm_nn : 0 ≤ piWeight ap (-(m : Int) + (i : Int)) * heatA ap m (-(m : Int) + (i : Int)) *
          heatA ap m (-(m : Int) + (i : Int)) :=
        fmul_nonneg (fmul_nonneg (fle_of_lt (piWeight_pos ap _)) (heatA_nonneg ap m _)) (heatA_nonneg ap m _)
      have ht0 : piWeight ap (-(m : Int) + (i : Int)) * heatA ap m (-(m : Int) + (i : Int)) *
          heatA ap m (-(m : Int) + (i : Int)) = 0 := fle_antisymm hterm_le hterm_nn
      have ha0 : heatA ap m (-(m : Int) + (i : Int)) = 0 := by
        cases fmul_eq_zero_iff.mp ht0 with
        | inl h1 =>
          cases fmul_eq_zero_iff.mp h1 with
          | inl hp => exact False.elim (fne_of_gt (piWeight_pos ap _) hp)
          | inr ha => exact ha
        | inr ha => exact ha
      have hrev := fwdP_reversible ap m (-(m : Int) + (i : Int))
      rw [ha0, fmul_zero] at hrev
      cases fmul_eq_zero_iff.mp hrev with
      | inl hp => exact False.elim (fne_of_gt (ap.pos _) hp)
      | inr hf => exact hf
    have hsum0 : sumSym m (fwdP ap m) = 0 := by
      unfold sumSym
      rw [sumInt_congr (g := fun _ => (0 : R)) hall, sumInt_const_zero]
    rw [hsum0] at hsum1
    exact False.elim (LinearOrderedField.zero_ne_one hsum1)

/-- Discrete ODE lemma: if E(m) > 0 and E(m) - E(m+1) ≥ c * E(m)^3 for all m, with c > 0,
    then 2 * c * n * E(n)^2 ≤ 1 for all n ≥ 0. -/
theorem discrete_ode_decay (E : Nat → R) (c : R) (hc : 0 < c)
    (hpos : ∀ m : Nat, 0 < E m)
    (hstep : ∀ m : Nat, c * (E m * E m * E m) ≤ E m - E (m + 1)) :
    ∀ n : Nat, ((1 : R) + 1) * c * ofNatR n * (E n * E n) ≤ 1 := by
  -- Prove 1 / E(n)^2 ≥ 1 / E(0)^2 + 2 * c * n by induction on n
  have hinv_grow : ∀ n : Nat,
      (1 : R) / (E 0 * E 0) + ((1 : R) + 1) * c * ofNatR n ≤ (1 : R) / (E n * E n) := by
    intro n
    induction n with
    | zero =>
      simp [ofNatR, fmul_zero, fadd_zero, fle_refl]
    | succ m ih =>
      -- Step: 1 / E(m+1)^2 - 1 / E(m)^2 ≥ 2 * c
      have hEm : 0 < E m := hpos m
      have hEm1 : 0 < E (m + 1) := hpos (m + 1)
      have hEm_ge : E (m + 1) ≤ E m := by
        rw [← fsub_nonneg]
        exact fle_trans (fmul_nonneg (fle_of_lt hc) (fmul_nonneg (fsq_nonneg (E m)) (fle_of_lt hEm))) (hstep m)
      have hdiff_ge : ((1 : R) + 1) * c ≤ (1 : R) / (E (m + 1) * E (m + 1)) - (1 : R) / (E m * E m) := by
        have hden : 0 < (E m * E m) * (E (m + 1) * E (m + 1)) :=
          fmul_pos (fmul_pos hEm hEm) (fmul_pos hEm1 hEm1)
        apply fle_of_mul_le_mul_right (c := (E m * E m) * (E (m + 1) * E (m + 1))) _ hden
        have hrhs : ((1 : R) / (E (m + 1) * E (m + 1)) - (1 : R) / (E m * E m)) *
            ((E m * E m) * (E (m + 1) * E (m + 1))) = E m * E m - E (m + 1) * E (m + 1) := by
          rw [fsub_mul]
          have h1 : (1 : R) / (E (m + 1) * E (m + 1)) * ((E m * E m) * (E (m + 1) * E (m + 1))) = E m * E m := by
            rw [fmul_comm (E m * E m), ← fmul_assoc, fdiv_mul_cancel (fne_of_gt (fmul_pos hEm1 hEm1)), fone_mul]
          have h2 : (1 : R) / (E m * E m) * ((E m * E m) * (E (m + 1) * E (m + 1))) = E (m + 1) * E (m + 1) := by
            rw [← fmul_assoc, fdiv_mul_cancel (fne_of_gt (fmul_pos hEm hEm)), fone_mul]
          rw [h1, h2]
        rw [hrhs]
        have hfac : E m * E m - E (m + 1) * E (m + 1) = (E m - E (m + 1)) * (E m + E (m + 1)) := by
          rw [fleft_distrib, fsub_mul, fsub_mul, fmul_comm (E (m + 1)) (E m)]
          rw [fsub_eq_add_neg (E m * E m) (E m * E (m + 1)),
              fsub_eq_add_neg (E m * E (m + 1)) (E (m + 1) * E (m + 1)),
              fadd_assoc (E m * E m) (-(E m * E (m + 1))),
              ← fadd_assoc (-(E m * E (m + 1))) (E m * E (m + 1)),
              fneg_add_cancel, fzero_add, fsub_eq_add_neg]
        rw [hfac]
        have hsum_ge : ((1 : R) + 1) * E (m + 1) ≤ E m + E (m + 1) := by
          rw [fright_distrib 1 1, fone_mul]
          exact fadd_le_add_right hEm_ge (E (m + 1))
        have hprod1 : c * (E m * E m * E m) * (((1 : R) + 1) * E (m + 1)) ≤
            (E m - E (m + 1)) * (E m + E (m + 1)) :=
          fmul_le_mul (hstep m) hsum_ge (fmul_nonneg (fle_of_lt ftwo_pos) (fle_of_lt hEm1))
            (fle_trans (fmul_nonneg (fle_of_lt hc) (fmul_nonneg (fsq_nonneg (E m)) (fle_of_lt hEm))) (hstep m))
        refine fle_trans ?_ hprod1
        -- Show 2 * c * (Em^2 * Em1^2) ≤ c * Em^3 * (2 * Em1)
        have hrewL : ((1 : R) + 1) * c * ((E m * E m) * (E (m + 1) * E (m + 1))) =
            (((1 : R) + 1) * c * (E m * E m) * E (m + 1)) * E (m + 1) := by
          rw [← fmul_assoc (((1 : R) + 1) * c) (E m * E m) (E (m + 1) * E (m + 1)),
              ← fmul_assoc (((1 : R) + 1) * c * (E m * E m)) (E (m + 1)) (E (m + 1))]
        have hrewR : c * (E m * E m * E m) * (((1 : R) + 1) * E (m + 1)) =
            (((1 : R) + 1) * c * (E m * E m) * E (m + 1)) * E m := by
          rw [fmul_comm (c * (E m * E m * E m)) (((1 : R) + 1) * E (m + 1))]
          rw [fmul_assoc ((1 : R) + 1) (E (m + 1)), ← fmul_assoc (E (m + 1)) c,
              fmul_comm (E (m + 1)) c, fmul_assoc c (E (m + 1)), ← fmul_assoc ((1 : R) + 1) c]
          rw [fmul_comm (E (m + 1)) (E m * E m * E m),
              ← fmul_assoc (((1 : R) + 1) * c) (E m * E m * E m) (E (m + 1)),
              ← fmul_assoc (((1 : R) + 1) * c) (E m * E m) (E m),
              fmul_assoc (((1 : R) + 1) * c * (E m * E m)) (E m) (E (m + 1)),
              fmul_comm (E m) (E (m + 1)),
              ← fmul_assoc (((1 : R) + 1) * c * (E m * E m)) (E (m + 1)) (E m)]
        rw [hrewL, hrewR]
        exact fmul_le_mul_of_nonneg_left hEm_ge
          (fmul_nonneg (fmul_nonneg (fmul_nonneg (fle_of_lt ftwo_pos) (fle_of_lt hc)) (fsq_nonneg (E m))) (fle_of_lt hEm1))
      have hadd := fadd_le_add ih hdiff_ge
      have hrew1 : (1 : R) / (E 0 * E 0) + ((1 : R) + 1) * c * ofNatR (m + 1) =
          (1 : R) / (E 0 * E 0) + ((1 : R) + 1) * c * ofNatR m + ((1 : R) + 1) * c := by
        change (1 : R) / (E 0 * E 0) + ((1 : R) + 1) * c * (ofNatR m + 1) = _
        rw [fleft_distrib, fmul_one, ← fadd_assoc]
      have hrew2 : (1 : R) / (E m * E m) + ((1 : R) / (E (m + 1) * E (m + 1)) - (1 : R) / (E m * E m)) =
          (1 : R) / (E (m + 1) * E (m + 1)) := by
        rw [fadd_comm, fsub_add_cancel]
      rw [hrew1, ← hrew2]
      exact hadd
  intro n
  have h1 := hinv_grow n
  have h0pos : 0 ≤ (1 : R) / (E 0 * E 0) :=
    fle_of_lt (fdiv_pos fzero_lt_one (fmul_pos (hpos 0) (hpos 0)))
  have h2 : ((1 : R) + 1) * c * ofNatR n ≤ (1 : R) / (E n * E n) := by
    have h := fadd_le_add_right h0pos (((1 : R) + 1) * c * ofNatR n)
    rw [fzero_add] at h
    exact fle_trans h h1
  have hm := fmul_le_mul_of_nonneg_right h2 (fsq_nonneg (E n))
  rw [fdiv_mul_cancel (fne_of_gt (fmul_pos (hpos n) (hpos n)))] at hm
  exact hm

/-- Explicit Nash decay bound for any uniformly elliptic, syndetic anisotropic walk:
    n * P(C_2(2n) = 0)^2 ≤ 1 / (32 * δ * ω^3 * p(0)^2). -/
theorem retProb_nash_bound {ap : AnisotropicParams R} {ω ε : R} {L : Nat}
    (hs : Syndetic ap ω ε L) (n : Nat) :
    let δ := syndeticDelta ω ε L
    let two : R := (1 : R) + 1
    let c32 : R := two * two * two * two * two
    ofNatR n * (retProb ap (2 * n) * retProb ap (2 * n)) ≤
    (1 : R) / (c32 * δ * (ω * ω * ω) * (ap.p 0 * ap.p 0)) := by
  intro δ two c32
  have hδ_pos : 0 < δ := syndeticDelta_pos hs
  have h2_pos : 0 < two := ftwo_pos
  have h16_pos : 0 < two * two * two * two := fmul_pos (fmul_pos (fmul_pos h2_pos h2_pos) h2_pos) h2_pos
  have h32_pos : 0 < c32 := fmul_pos h16_pos h2_pos
  have hp0_pos : 0 < ap.p 0 := ap.pos 0
  have hω_pos : 0 < ω := hs.omega_pos
  let c : R := (two * two * two * two) * δ * (ω * ω * ω) * (ap.p 0 * ap.p 0)
  have hc_pos : 0 < c :=
    fmul_pos (fmul_pos (fmul_pos h16_pos hδ_pos) (fmul_pos (fmul_pos hω_pos hω_pos) hω_pos)) (fmul_pos hp0_pos hp0_pos)
  let E : Nat → R := fun m => retProb ap (2 * m)
  have hE_pos : ∀ m : Nat, 0 < E m := fun m => retProb_even_pos ap m
  have hE_step : ∀ m : Nat, c * (E m * E m * E m) ≤ E m - E (m + 1) := by
    intro m
    let u := heatA ap m
    have hu : SuppIn m u := suppIn_heatA ap m
    have hunn : ∀ k : Int, 0 ≤ u k := heatA_nonneg ap m
    let L2 := sumSym (m + 1) (fun k => u k * u k)
    let L1 := sumSym (m + 1) u
    let G := sumSym (m + 1) (fun k => (u (k + 1) - u k) * (u (k + 1) - u k))
    have hnash : L2 * L2 * L2 ≤ G * (L1 * L1 * (L1 * L1)) := discrete_nash_1d hu hunn
    have hL1_le : L1 ≤ (1 : R) / (two * ap.p 0) := heatA_l1_le ap m
    have hL1_nn : 0 ≤ L1 := sumInt_nonneg (fun _ _ => hunn _)
    have hG_nn : 0 ≤ G := sumInt_nonneg (fun _ _ => fsq_nonneg _)
    -- Relate E(m) = p(0) * ⟨u, u⟩_π to L2: ω * E(m) ≤ p(0) * L2
    have hE_eq : E m = ap.p 0 * ipPi ap (m + 1) u u := by
      have h := retProb_eq_p0_mul_ipPi ap m 0 (m + 1) (by omega)
      rw [Nat.add_zero, Nat.add_zero] at h
      exact h.symm
    have hωE_le : ω * E m ≤ ap.p 0 * L2 := by
      rw [hE_eq, ← fmul_assoc, fmul_comm ω (ap.p 0), fmul_assoc]
      apply fmul_le_mul_of_nonneg_left _ (fle_of_lt hp0_pos)
      unfold ipPi L2 sumSym
      rw [← sumInt_mul_left]
      apply sumInt_le
      intro i _
      generalize (-((m + 1 : Nat) : Int) + (i : Int)) = k
      rw [fmul_assoc (piWeight ap k), ← fmul_assoc ω (piWeight ap k)]
      have hle : ω * piWeight ap k ≤ 1 := by
        unfold piWeight
        rw [fmul_div_assoc, fmul_one]
        have h := fdiv_le_div_of_nonneg_right (hs.unif_elliptic k) (ap.pos k)
        rw [fdiv_self (fne_of_gt (ap.pos k))] at h
        exact h
      have hm := fmul_le_mul_of_nonneg_right hle (fsq_nonneg (u k))
      rw [fone_mul] at hm
      exact hm
    -- Relate E(m) - E(m+1) = p(0) * ⟨u, (I - P^2) u⟩_π ≥ p(0) * δ * G
    have hE_diff : ap.p 0 * (δ * G) ≤ E m - E (m + 1) := by
      have hcoerc := ipPi_sub_p2_ge_delta_grad hs hu
      have hm := fmul_le_mul_of_nonneg_left hcoerc (fle_of_lt hp0_pos)
      refine fle_trans hm ?_
      rw [ipPi_sub_right, fmul_sub]
      have h0 : ap.p 0 * ipPi ap (m + 2) (heatA ap m) (heatA ap m) = retProb ap (2 * m) := by
        have h := retProb_eq_p0_mul_ipPi ap m 0 (m + 2) (by omega)
        rw [Nat.add_zero, Nat.add_zero] at h
        exact h
      have h2 := retProb_eq_p0_mul_ipPi ap m 2 (m + 2) (by omega)
      have ha2 : markovP ap (markovP ap u) = heatA ap (m + 2) := rfl
      rw [ha2]
      change ap.p 0 * ipPi ap (m + 2) (heatA ap m) (heatA ap m) -
        ap.p 0 * ipPi ap (m + 2) (heatA ap m) (heatA ap (m + 2)) ≤ E m - E (m + 1)
      rw [h0, h2]
      have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
      change retProb ap (2 * m) - retProb ap (2 * m + 2) ≤ retProb ap (2 * m) - retProb ap (2 * (m + 1))
      rw [hidx]
      exact fle_refl _
    -- Combine: (ω * E m)^3 ≤ p(0)^3 * L2^3 ≤ p(0)^3 * G * L1^4 ≤ p(0)^3 * G / (16 * p(0)^4)
    have hL1_4 : L1 * L1 * (L1 * L1) ≤ (1 : R) / ((two * two * two * two) * (ap.p 0 * ap.p 0 * (ap.p 0 * ap.p 0))) := by
      have hinv_pos : 0 < (1 : R) / (two * ap.p 0) := fdiv_pos fzero_lt_one (fmul_pos h2_pos hp0_pos)
      have hsq : L1 * L1 ≤ ((1 : R) / (two * ap.p 0)) * ((1 : R) / (two * ap.p 0)) :=
        fmul_le_mul hL1_le hL1_le hL1_nn (fle_of_lt hinv_pos)
      have h4 : L1 * L1 * (L1 * L1) ≤
          (((1 : R) / (two * ap.p 0)) * ((1 : R) / (two * ap.p 0))) *
          (((1 : R) / (two * ap.p 0)) * ((1 : R) / (two * ap.p 0))) :=
        fmul_le_mul hsq hsq (fsq_nonneg L1) (fsq_nonneg _)
      refine fle_trans h4 ?_
      have hden_pos : 0 < (two * two * two * two) * (ap.p 0 * ap.p 0 * (ap.p 0 * ap.p 0)) :=
        fmul_pos h16_pos (fmul_pos (fmul_pos hp0_pos hp0_pos) (fmul_pos hp0_pos hp0_pos))
      apply fle_of_mul_le_mul_right (c := (two * two * two * two) * (ap.p 0 * ap.p 0 * (ap.p 0 * ap.p 0))) _ hden_pos
      rw [fdiv_mul_cancel (fne_of_gt hden_pos)]
      have h1 : ((1 : R) / (two * ap.p 0)) * (two * ap.p 0) = 1 :=
        fdiv_mul_cancel (fne_of_gt (fmul_pos h2_pos hp0_pos))
      have hprod : (two * two * two * two) * (ap.p 0 * ap.p 0 * (ap.p 0 * ap.p 0)) =
          ((two * ap.p 0) * (two * ap.p 0)) * ((two * ap.p 0) * (two * ap.p 0)) := by
        have hpair : (two * two) * (ap.p 0 * ap.p 0) = (two * ap.p 0) * (two * ap.p 0) := by
          rw [fmul_assoc two two, ← fmul_assoc two (ap.p 0) (ap.p 0), fmul_comm two (ap.p 0),
              fmul_assoc (ap.p 0) two (ap.p 0), ← fmul_assoc two (ap.p 0) (two * ap.p 0),
              fmul_comm two (ap.p 0)]
        have h4a : two * two * two * two = (two * two) * (two * two) := by rw [fmul_assoc (two * two)]
        rw [h4a, ← hpair]
        generalize (two * two) = A
        generalize (ap.p 0 * ap.p 0) = B
        rw [fmul_assoc A A (B * B), ← fmul_assoc A B B, fmul_comm A B, fmul_assoc B A B,
            ← fmul_assoc A B (A * B), fmul_comm A B]
      rw [hprod]
      generalize ((1 : R) / (two * ap.p 0)) = x at h1 ⊢
      generalize (two * ap.p 0) = y at h1 ⊢
      have h2 : (x * x) * (y * y) = 1 := by
        rw [fmul_assoc, ← fmul_assoc x y y, h1, fone_mul, h1]
      have h4eq : ((x * x) * (x * x)) * ((y * y) * (y * y)) = 1 := by
        rw [fmul_assoc, ← fmul_assoc (x * x) (y * y) (y * y), h2, fone_mul, h2]
      rw [h4eq]
      exact fle_refl 1
    -- Cube hωE_le: (ω * E m)^3 ≤ (p(0) * L2)^3
    have hcube : (ω * ω * ω) * (E m * E m * E m) ≤ (ap.p 0 * ap.p 0 * ap.p 0) * (L2 * L2 * L2) := by
      have hnnL : 0 ≤ ω * E m := fmul_nonneg (fle_of_lt hω_pos) (fle_of_lt (hE_pos m))
      have hnnR : 0 ≤ ap.p 0 * L2 := fmul_nonneg (fle_of_lt hp0_pos) (sumInt_nonneg (fun _ _ => fsq_nonneg _))
      have h2 := fmul_le_mul hωE_le hωE_le hnnL hnnR
      have h3 := fmul_le_mul h2 hωE_le hnnL (fmul_nonneg hnnR hnnR)
      have hl : (ω * E m) * (ω * E m) * (ω * E m) = (ω * ω * ω) * (E m * E m * E m) := by
        have hp2 : (ω * E m) * (ω * E m) = (ω * ω) * (E m * E m) := by
          rw [fmul_assoc, ← fmul_assoc (E m) ω (E m), fmul_comm (E m) ω, fmul_assoc ω (E m) (E m), ← fmul_assoc]
        rw [hp2, fmul_assoc, ← fmul_assoc (E m * E m) ω (E m), fmul_comm (E m * E m) ω,
            fmul_assoc ω (E m * E m) (E m), ← fmul_assoc]
      have hr : (ap.p 0 * L2) * (ap.p 0 * L2) * (ap.p 0 * L2) = (ap.p 0 * ap.p 0 * ap.p 0) * (L2 * L2 * L2) := by
        have hp2 : (ap.p 0 * L2) * (ap.p 0 * L2) = (ap.p 0 * ap.p 0) * (L2 * L2) := by
          rw [fmul_assoc, ← fmul_assoc L2 (ap.p 0) L2, fmul_comm L2 (ap.p 0), fmul_assoc (ap.p 0) L2 L2, ← fmul_assoc]
        rw [hp2, fmul_assoc, ← fmul_assoc (L2 * L2) (ap.p 0) L2, fmul_comm (L2 * L2) (ap.p 0),
            fmul_assoc (ap.p 0) (L2 * L2) L2, ← fmul_assoc]
      rw [hl, hr] at h3
      exact h3
    -- Chain everything: c * E(m)^3 ≤ p(0) * δ * G ≤ E(m) - E(m+1)
    refine fle_trans ?_ hE_diff
    -- Multiply (ω^3 * E(m)^3) ≤ p(0)^3 * L2^3 ≤ p(0)^3 * G * L1^4 ≤ p(0)^3 * G / (16 * p(0)^4)
    -- by 16 * δ * p(0)^2!
    have hstep1 : (ω * ω * ω) * (E m * E m * E m) ≤
        (ap.p 0 * ap.p 0 * ap.p 0) * (G * ((1 : R) / ((two * two * two * two) * (ap.p 0 * ap.p 0 * (ap.p 0 * ap.p 0))))) :=
      fle_trans hcube (fmul_le_mul_of_nonneg_left (fle_trans hnash (fmul_le_mul_of_nonneg_left hL1_4 hG_nn))
        (fmul_nonneg (fsq_nonneg (ap.p 0)) (fle_of_lt hp0_pos)))
    have hmult := fmul_le_mul_of_nonneg_left hstep1
      (fmul_nonneg (fmul_nonneg (fle_of_lt h16_pos) (fle_of_lt hδ_pos)) (fsq_nonneg (ap.p 0)))
    have hlhs : ((two * two * two * two) * δ * (ap.p 0 * ap.p 0)) * ((ω * ω * ω) * (E m * E m * E m)) =
        c * (E m * E m * E m) := by
      unfold c
      rw [← fmul_assoc ((two * two * two * two) * δ * (ap.p 0 * ap.p 0)) (ω * ω * ω),
          fmul_assoc ((two * two * two * two) * δ) (ap.p 0 * ap.p 0) (ω * ω * ω),
          fmul_comm (ap.p 0 * ap.p 0) (ω * ω * ω),
          ← fmul_assoc ((two * two * two * two) * δ) (ω * ω * ω) (ap.p 0 * ap.p 0)]
    have hrhs : ((two * two * two * two) * δ * (ap.p 0 * ap.p 0)) *
        ((ap.p 0 * ap.p 0 * ap.p 0) * (G * ((1 : R) / ((two * two * two * two) * (ap.p 0 * ap.p 0 * (ap.p 0 * ap.p 0)))))) =
        ap.p 0 * (δ * G) := by
      have hden_ne : (two * two * two * two) * (ap.p 0 * ap.p 0 * (ap.p 0 * ap.p 0)) ≠ 0 :=
        fne_of_gt (fmul_pos h16_pos (fmul_pos (fmul_pos hp0_pos hp0_pos) (fmul_pos hp0_pos hp0_pos)))
      -- Simplify by multiplying both sides by den or cancelling directly
      generalize (two * two * two * two) = S16 at hden_ne ⊢
      generalize ap.p 0 = p0 at hden_ne ⊢
      have hcan : (S16 * (p0 * p0 * (p0 * p0))) * ((1 : R) / (S16 * (p0 * p0 * (p0 * p0)))) = 1 :=
        fmul_div_cancel hden_ne
      have hnum : (S16 * δ * (p0 * p0)) * ((p0 * p0 * p0) * G) =
          (p0 * (δ * G)) * (S16 * (p0 * p0 * (p0 * p0))) := by
        rw [fmul_assoc (S16 * δ) (p0 * p0), ← fmul_assoc (p0 * p0) (p0 * p0 * p0) G]
        have hp5 : (p0 * p0) * (p0 * p0 * p0) = p0 * (p0 * p0 * (p0 * p0)) := by
          rw [← fmul_assoc (p0 * p0) (p0 * p0) p0, fmul_comm ((p0 * p0) * (p0 * p0)) p0]
        rw [hp5, fmul_assoc p0 (p0 * p0 * (p0 * p0)) G, fmul_comm (p0 * p0 * (p0 * p0)) G,
            ← fmul_assoc p0 G (p0 * p0 * (p0 * p0))]
        rw [← fmul_assoc (S16 * δ) (p0 * G) (p0 * p0 * (p0 * p0)),
            fmul_assoc S16 δ (p0 * G), fmul_comm δ (p0 * G),
            fmul_assoc p0 G δ, fmul_comm G δ,
            fmul_comm S16 (p0 * (δ * G)), fmul_assoc (p0 * (δ * G)) S16 (p0 * p0 * (p0 * p0))]
      rw [← fmul_assoc (p0 * p0 * p0) G, ← fmul_assoc (S16 * δ * (p0 * p0)) ((p0 * p0 * p0) * G),
          hnum, fmul_assoc (p0 * (δ * G)), hcan, fmul_one]
    rw [hlhs, hrhs] at hmult
    exact hmult
  -- Apply discrete_ode_decay!
  have hode := discrete_ode_decay E c hc_pos hE_pos hE_step n
  have h2c_pos : 0 < two * c := fmul_pos h2_pos hc_pos
  have h2c_eq : two * c = c32 * δ * (ω * ω * ω) * (ap.p 0 * ap.p 0) := by
    unfold c c32
    rw [← fmul_assoc two, ← fmul_assoc two, ← fmul_assoc two, fmul_comm two (two * two * two * two)]
  have hden_pos : 0 < c32 * δ * (ω * ω * ω) * (ap.p 0 * ap.p 0) := by
    rw [← h2c_eq]; exact h2c_pos
  rw [h2c_eq] at hode
  have hdiv := fdiv_le_div_of_nonneg_right hode hden_pos
  have hlhs : c32 * δ * (ω * ω * ω) * (ap.p 0 * ap.p 0) * ofNatR n * (E n * E n) /
      (c32 * δ * (ω * ω * ω) * (ap.p 0 * ap.p 0)) =
      ofNatR n * (E n * E n) := by
    have hne := fne_of_gt hden_pos
    rw [fmul_assoc (c32 * δ * (ω * ω * ω) * (ap.p 0 * ap.p 0)),
        fmul_comm (c32 * δ * (ω * ω * ω) * (ap.p 0 * ap.p 0)),
        ← fmul_div_assoc, fdiv_self hne, fmul_one]
  rw [hlhs] at hdiv
  exact hdiv

end NashDecay

/-! ## Section 7: Main Theorems — Resolution of Questions 4 and 6 -/

section MainTheorems
variable {R : Type} [LinearOrderedField R]

/-- Algebraic formulation of Stenlund's Condition (iii) / (A4):
    sup_{n ≥ 0} √n sup_{N ≥ n} ∑_{m=n}^N (P(C_2(2m+2)=0) - P(C_2(2m+1)=0)) < ∞.
    Over any ordered field (including ℝ), for B ≥ 0,
      √n · S ≤ √B  ↔  S ≤ 0 ∨ n · S^2 ≤ B.
    We also include the uniform bound at n = 0 (sup_{N ≥ 0} S(0, N) ≤ B0) so there is
    no 0 · ∞ ambiguity. -/
def SatisfiesConditionIII (ap : AnisotropicParams R) : Prop :=
  ∃ B0 B : R, 0 ≤ B0 ∧ 0 ≤ B ∧
    (∀ N : Nat, condIIISum ap 0 N ≤ B0) ∧
    (∀ n N : Nat, n ≤ N →
      condIIISum ap n N ≤ 0 ∨
      ofNatR n * (condIIISum ap n N * condIIISum ap n N) ≤ B)

/-- Exact √n formulation of Condition (iii) for any ordered field equipped with square roots
    (in particular, ℝ). -/
def SatisfiesConditionIIISqrt (ap : AnisotropicParams R) (sqrt : R → R) : Prop :=
  ∃ C : R, 0 ≤ C ∧
    (∀ N : Nat, condIIISum ap 0 N ≤ C) ∧
    (∀ n N : Nat, n ≤ N → sqrt (ofNatR n) * condIIISum ap n N ≤ C)

/-- Equivalence between SatisfiesConditionIII and SatisfiesConditionIIISqrt whenever R has
    square roots (∀ x ≥ 0, 0 ≤ sqrt x ∧ sqrt x * sqrt x = x). -/
theorem conditionIII_implies_sqrt (ap : AnisotropicParams R) (sqrt : R → R)
    (hsqrt : ∀ x : R, 0 ≤ x → 0 ≤ sqrt x ∧ sqrt x * sqrt x = x)
    (h : SatisfiesConditionIII ap) :
    SatisfiesConditionIIISqrt ap sqrt := by
  obtain ⟨B0, B, hB0, hB, h0, hmain⟩ := h
  have hsqB := hsqrt B hB
  let C : R := B0 + sqrt B
  have hC_nn : 0 ≤ C := fadd_nonneg hB0 hsqB.1
  have hB0_le_C : B0 ≤ C := by
    have h1 := fadd_le_add_left hsqB.1 B0; rw [fadd_zero] at h1; exact h1
  have hsqB_le_C : sqrt B ≤ C := by
    have h1 := fadd_le_add_right hB0 (sqrt B); rw [fzero_add] at h1; exact h1
  refine ⟨C, hC_nn, fun N => fle_trans (h0 N) hB0_le_C, ?_⟩
  intro n N hnN
  have hsqn := hsqrt (ofNatR n) (fofNat_nonneg n)
  cases hmain n N hnN with
  | inl hle0 =>
    -- sqrt(n) * S ≤ 0 ≤ C
    have hneg : 0 ≤ -(condIIISum ap n N) := fneg_nonneg_of_nonpos hle0
    have hm : 0 ≤ sqrt (ofNatR n) * -(condIIISum ap n N) := fmul_nonneg hsqn.1 hneg
    rw [fmul_neg] at hm
    have hle : sqrt (ofNatR n) * condIIISum ap n N ≤ 0 := by
      have h1 := fadd_le_add_left hm (sqrt (ofNatR n) * condIIISum ap n N)
      rw [fadd_zero, fadd_neg_cancel] at h1
      exact h1
    exact fle_trans hle hC_nn
  | inr hsq =>
    -- (sqrt(n) * S)^2 = n * S^2 ≤ B = (sqrt B)^2, so sqrt(n) * S ≤ sqrt B ≤ C
    cases fle_total (condIIISum ap n N) 0 with
    | inl hle0 =>
      have hneg : 0 ≤ -(condIIISum ap n N) := fneg_nonneg_of_nonpos hle0
      have hm : 0 ≤ sqrt (ofNatR n) * -(condIIISum ap n N) := fmul_nonneg hsqn.1 hneg
      rw [fmul_neg] at hm
      have hle : sqrt (ofNatR n) * condIIISum ap n N ≤ 0 := by
        have h1 := fadd_le_add_left hm (sqrt (ofNatR n) * condIIISum ap n N)
        rw [fadd_zero, fadd_neg_cancel] at h1
        exact h1
      exact fle_trans hle hC_nn
    | inr hge0 =>
      have hX_nn : 0 ≤ sqrt (ofNatR n) * condIIISum ap n N := fmul_nonneg hsqn.1 hge0
      have hX_sq : (sqrt (ofNatR n) * condIIISum ap n N) * (sqrt (ofNatR n) * condIIISum ap n N) ≤
          sqrt B * sqrt B := by
        have hrew : (sqrt (ofNatR n) * condIIISum ap n N) * (sqrt (ofNatR n) * condIIISum ap n N) =
            (sqrt (ofNatR n) * sqrt (ofNatR n)) * (condIIISum ap n N * condIIISum ap n N) := by
          generalize sqrt (ofNatR n) = a
          generalize condIIISum ap n N = b
          rw [fmul_assoc a b (a * b), ← fmul_assoc b a b, fmul_comm b a, fmul_assoc a b b, ← fmul_assoc]
        rw [hrew, hsqn.2, hsqB.2]
        exact hsq
      -- If X ≥ 0, Y ≥ 0, X^2 ≤ Y^2, then X ≤ Y
      have hXY : sqrt (ofNatR n) * condIIISum ap n N ≤ sqrt B := by
        cases fle_total (sqrt (ofNatR n) * condIIISum ap n N) (sqrt B) with
        | inl hle => exact hle
        | inr hge =>
          have hsq2 : sqrt B * sqrt B ≤
              (sqrt (ofNatR n) * condIIISum ap n N) * (sqrt (ofNatR n) * condIIISum ap n N) :=
            fmul_le_mul hge hge hsqB.1 hX_nn
          have heq : (sqrt (ofNatR n) * condIIISum ap n N) * (sqrt (ofNatR n) * condIIISum ap n N) =
              sqrt B * sqrt B := fle_antisymm hX_sq hsq2
          have hdiff : (sqrt (ofNatR n) * condIIISum ap n N - sqrt B) *
              (sqrt (ofNatR n) * condIIISum ap n N + sqrt B) = 0 := by
            generalize sqrt (ofNatR n) * condIIISum ap n N = X at heq ⊢
            generalize sqrt B = Y at heq ⊢
            rw [fsub_mul, fleft_distrib, fleft_distrib, fmul_comm Y X, heq]
            rw [fsub_eq_add_neg (Y * Y + X * Y), fneg_add, fadd_assoc (Y * Y) (X * Y),
                ← fadd_assoc (X * Y) (-(X * Y)), fadd_neg_cancel, fzero_add, fadd_neg_cancel]
          cases fmul_eq_zero_iff.mp hdiff with
          | inl hd =>
            have h1 := congrArg (fun x => x + sqrt B) hd
            rw [fsub_add_cancel, fzero_add] at h1
            rw [h1]; exact fle_refl _
          | inr hs =>
            have h1 := fadd_le_add_left hsqB.1 (sqrt (ofNatR n) * condIIISum ap n N)
            rw [fadd_zero, hs] at h1
            exact fle_trans h1 hsqB.1
      exact fle_trans hXY hsqB_le_C

/-- **MAIN THEOREM 1 (Resolution of Open Question 4 of Csáki & Földes 2024, p. 9):**
    Every uniformly elliptic, syndetic (bounded-gap non-half) anisotropic random walk
    satisfies Stenlund's Condition (iii) / (A4) of Theorem 15, with explicit bounds.
    This class strictly extends the lazy class (L = 1, ε = 1/4) and contains all
    periodic anisotropic random walks as well as non-periodic bounded-gap walks. -/
theorem syndetic_satisfies_condition_iii {ap : AnisotropicParams R} {ω ε : R} {L : Nat}
    (hs : Syndetic ap ω ε L) :
    SatisfiesConditionIII ap := by
  let δ := syndeticDelta ω ε L
  let two : R := (1 : R) + 1
  let c32 : R := two * two * two * two * two
  let K : R := (1 : R) / δ - 1
  let B0 : R := K
  let B : R := (K * K) * ((1 : R) / (c32 * δ * (ω * ω * ω) * (ap.p 0 * ap.p 0)))
  have hδ_pos : 0 < δ := syndeticDelta_pos hs
  have hδ_le : δ ≤ 1 := syndeticDelta_le_one hs
  have hK_nn : 0 ≤ K := by
    unfold K
    rw [fsub_nonneg, fone_div]
    have h := finv_le_inv hδ_pos hδ_le
    have h1 : fInv (1 : R) = 1 := by
      have := fmul_inv_cancel (fne_of_gt (fzero_lt_one (R := R)))
      rw [fone_mul] at this; exact this
    rw [h1] at h; exact h
  have h32_pos : 0 < c32 :=
    fmul_pos (fmul_pos (fmul_pos (fmul_pos ftwo_pos ftwo_pos) ftwo_pos) ftwo_pos) ftwo_pos
  have hden_pos : 0 < c32 * δ * (ω * ω * ω) * (ap.p 0 * ap.p 0) :=
    fmul_pos (fmul_pos (fmul_pos h32_pos hδ_pos) (fmul_pos (fmul_pos hs.omega_pos hs.omega_pos) hs.omega_pos))
      (fmul_pos (ap.pos 0) (ap.pos 0))
  have hB_nn : 0 ≤ B := fmul_nonneg (fsq_nonneg K) (fle_of_lt (fdiv_pos fzero_lt_one hden_pos))
  refine ⟨B0, B, hK_nn, hB_nn, ?_, ?_⟩
  · intro N
    have htel := condIIISum_le_telescoping hs 0 N (Nat.zero_le N)
    have h0 : retProb ap (2 * 0) = 1 := rfl
    rw [h0, fmul_one] at htel
    exact htel
  · intro n N hnN
    cases fle_total (condIIISum ap n N) 0 with
    | inl hle0 => exact Or.inl hle0
    | inr hge0 =>
      right
      have htel : condIIISum ap n N ≤ K * retProb ap (2 * n) := condIIISum_le_telescoping hs n N hnN
      have hsq : condIIISum ap n N * condIIISum ap n N ≤
          (K * K) * (retProb ap (2 * n) * retProb ap (2 * n)) := by
        have h := fmul_le_mul htel htel hge0 (fmul_nonneg hK_nn (heatA_nonneg ap (2 * n) 0))
        have hrew : (K * retProb ap (2 * n)) * (K * retProb ap (2 * n)) =
            (K * K) * (retProb ap (2 * n) * retProb ap (2 * n)) := by
          generalize retProb ap (2 * n) = P
          rw [fmul_assoc K P (K * P), ← fmul_assoc P K P, fmul_comm P K, fmul_assoc K P P, ← fmul_assoc]
        rw [hrew] at h
        exact h
      have hn_mul := fmul_le_mul_of_nonneg_left hsq (fofNat_nonneg n)
      have hrew2 : ofNatR n * ((K * K) * (retProb ap (2 * n) * retProb ap (2 * n))) =
          (K * K) * (ofNatR n * (retProb ap (2 * n) * retProb ap (2 * n))) := by
        rw [← fmul_assoc, fmul_comm (ofNatR n) (K * K), fmul_assoc]
      rw [hrew2] at hn_mul
      exact fle_trans hn_mul (fmul_le_mul_of_nonneg_left (retProb_nash_bound hs n) (fsq_nonneg K))

/-- Square-root form of Main Theorem 1 (Question 4) for any ordered field with square roots (e.g., ℝ). -/
theorem syndetic_satisfies_condition_iii_sqrt {ap : AnisotropicParams R} {ω ε : R} {L : Nat}
    (hs : Syndetic ap ω ε L) (sqrt : R → R)
    (hsqrt : ∀ x : R, 0 ≤ x → 0 ≤ sqrt x ∧ sqrt x * sqrt x = x) :
    SatisfiesConditionIIISqrt ap sqrt :=
  conditionIII_implies_sqrt ap sqrt hsqrt (syndetic_satisfies_condition_iii hs)

/-! ### Specialization to Periodic Anisotropic Random Walks (Question 6) -/

/-- Definition of a periodic anisotropic random walk (Csáki & Földes 2024, pp. 1 & 3):
    0 < p_j ≤ 1/2 for all j ∈ ℤ, p_{j + L} = p_j for some L ≥ 1, and min_j p_j < 1/2. -/
structure PeriodicWalk (ap : AnisotropicParams R) (L : Nat) : Prop where
  L_pos : 0 < L
  periodic : ∀ k : Int, ap.p (k + (L : Int)) = ap.p k
  non_degenerate : ∃ j0 : Int, ap.p j0 < (1 : R) / ((1 : R) + 1)

/-- Periodicity implies p(k + m * L) = p(k) for every integer m. -/
theorem periodic_add_mul {ap : AnisotropicParams R} {L : Nat}
    (hp : PeriodicWalk ap L) (k : Int) (m : Int) :
    ap.p (k + m * (L : Int)) = ap.p k := by
  have hnat : ∀ n : Nat, ∀ x : Int, ap.p (x + ((n : Int) * (L : Int))) = ap.p x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ d ih =>
      intro x
      have hidx : x + (((d + 1 : Nat) : Int) * (L : Int)) = (x + (d : Int) * (L : Int)) + (L : Int) := by
        have h1 : ((d + 1 : Nat) : Int) = (d : Int) + 1 := rfl
        rw [h1, Int.add_mul, Int.one_mul, Int.add_assoc]
      rw [hidx, hp.periodic, ih x]
  cases m with
  | ofNat n => exact hnat n k
  | negSucc n =>
    have h := hnat (n + 1) (k + Int.negSucc n * (L : Int))
    have hidx : k + Int.negSucc n * (L : Int) + ((n + 1 : Nat) : Int) * (L : Int) = k := by
      have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [hneg, Int.neg_mul, Int.add_assoc, Int.add_comm (-(↑(n + 1) * ↑L)), Int.add_right_neg, Int.add_zero]
    rw [hidx] at h
    exact h.symm

/-- Minimum of a function on {0, ..., n - 1} for n ≥ 1. -/
theorem exists_min_on_nat (n : Nat) (hn : 0 < n) (f : Nat → R) :
    ∃ r : Nat, r < n ∧ ∀ i : Nat, i < n → f r ≤ f i := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨0, Nat.zero_lt_one, ?_⟩
      intro i hi
      have : i = 0 := by omega
      subst this; exact fle_refl _
    | succ m' =>
      obtain ⟨r, hr, hmin⟩ := ih (Nat.zero_lt_succ m')
      cases fle_total (f r) (f (m' + 1)) with
      | inl hle =>
        refine ⟨r, Nat.lt_succ_of_lt hr, ?_⟩
        intro i hi
        by_cases hil : i < m' + 1
        · exact hmin i hil
        · have : i = m' + 1 := by omega
          subst this; exact hle
      | inr hle =>
        refine ⟨m' + 1, Nat.lt_succ_self _, ?_⟩
        intro i hi
        by_cases hil : i < m' + 1
        · exact fle_trans hle (hmin i hil)
        · have : i = m' + 1 := by omega
          subst this; exact fle_refl _

/-- Every periodic anisotropic random walk is uniformly elliptic and syndetic. -/
theorem periodic_is_syndetic {ap : AnisotropicParams R} {L : Nat}
    (hp : PeriodicWalk ap L) :
    ∃ ω ε : R, Syndetic ap ω ε L := by
  obtain ⟨rMin, hrMin, hmin⟩ := exists_min_on_nat L hp.L_pos (fun i => ap.p (i : Int))
  obtain ⟨j0, hj0⟩ := hp.non_degenerate
  let ω : R := ap.p (rMin : Int)
  let ε : R := (1 : R) / ((1 : R) + 1) - ap.p j0
  have hω_pos : 0 < ω := ap.pos (rMin : Int)
  have hε_pos : 0 < ε := fsub_pos.mpr hj0
  have hε_lt : ε < (1 : R) / ((1 : R) + 1) := by
    unfold ε
    rw [← fsub_pos]
    have : (1 : R) / ((1 : R) + 1) - ((1 : R) / ((1 : R) + 1) - ap.p j0) = ap.p j0 := by
      rw [fsub_eq_add_neg, fneg_sub, fsub_eq_add_neg, fadd_comm (ap.p j0),
          ← fadd_assoc, fadd_neg_cancel, fzero_add]
    rw [this]; exact ap.pos j0
  -- Find r0 = j0 mod L in {0, ..., L-1}
  let r0 : Nat := (j0 % (L : Int)).toNat
  have hL_int : (0 : Int) < (L : Int) := by have := hp.L_pos; omega
  have hr0_lt : r0 < L := by
    have h1 : 0 ≤ j0 % (L : Int) := Int.emod_nonneg j0 (Int.ne_of_gt hL_int)
    have h2 : j0 % (L : Int) < (L : Int) := Int.emod_lt_of_pos j0 hL_int
    omega
  have hp_r0 : ap.p (r0 : Int) = ap.p j0 := by
    have hdiv : (r0 : Int) + (j0 / (L : Int)) * (L : Int) = j0 := by
      have h1 : 0 ≤ j0 % (L : Int) := Int.emod_nonneg j0 (Int.ne_of_gt hL_int)
      have hr0_eq : (r0 : Int) = j0 % (L : Int) := Int.toNat_of_nonneg h1
      rw [hr0_eq]
      have hmod := Int.ediv_mul_add_emod j0 (L : Int)
      omega
    have hper := periodic_add_mul hp (r0 : Int) (j0 / (L : Int))
    rw [hdiv] at hper
    exact hper.symm
  refine ⟨ω, ε, ⟨hp.L_pos, hω_pos, hε_pos, hε_lt, ?_, ?_⟩⟩
  · -- Uniform ellipticity: ω ≤ p(k) for all k ∈ ℤ
    intro k
    let rk : Nat := (k % (L : Int)).toNat
    have hrk_lt : rk < L := by
      have h1 : 0 ≤ k % (L : Int) := Int.emod_nonneg k (Int.ne_of_gt hL_int)
      have h2 : k % (L : Int) < (L : Int) := Int.emod_lt_of_pos k hL_int
      omega
    have hpk : ap.p (rk : Int) = ap.p k := by
      have hdiv : (rk : Int) + (k / (L : Int)) * (L : Int) = k := by
        have h1 : 0 ≤ k % (L : Int) := Int.emod_nonneg k (Int.ne_of_gt hL_int)
        have hrk_eq : (rk : Int) = k % (L : Int) := Int.toNat_of_nonneg h1
        rw [hrk_eq]
        have hmod := Int.ediv_mul_add_emod k (L : Int)
        omega
      have hper := periodic_add_mul hp (rk : Int) (k / (L : Int))
      rw [hdiv] at hper
      exact hper.symm
    rw [← hpk]
    exact hmin rk hrk_lt
  · -- Bounded gap: in every block {m*L, ..., m*L + L - 1}, site m*L + r0 has p ≤ 1/2 - ε
    intro m
    refine ⟨r0, hr0_lt, ?_⟩
    have hcomm : m * (L : Int) + (r0 : Int) = (r0 : Int) + m * (L : Int) := Int.add_comm _ _
    rw [hcomm, periodic_add_mul hp (r0 : Int) m, hp_r0]
    unfold ε
    have : (1 : R) / ((1 : R) + 1) - ((1 : R) / ((1 : R) + 1) - ap.p j0) = ap.p j0 := by
      rw [fsub_eq_add_neg, fneg_sub, fsub_eq_add_neg, fadd_comm (ap.p j0),
          ← fadd_assoc, fadd_neg_cancel, fzero_add]
    rw [this]
    exact fle_refl _

/-- **MAIN THEOREM 2 (Resolution of the Periodic-Walk Problem & Open Question 6 of Csáki & Földes 2024, p. 9):**
    Every periodic anisotropic random walk satisfies Condition (iii) of Theorem 15.
    Consequently, every periodic walk is periodic-like, and Theorem 15 strictly generalizes Theorem 12. -/
theorem periodic_satisfies_condition_iii {ap : AnisotropicParams R} {L : Nat}
    (hp : PeriodicWalk ap L) :
    SatisfiesConditionIII ap := by
  obtain ⟨ω, ε, hs⟩ := periodic_is_syndetic hp
  exact syndetic_satisfies_condition_iii hs

/-- Square-root form of Main Theorem 2 (Question 6) for any ordered field with square roots (e.g., ℝ). -/
theorem periodic_satisfies_condition_iii_sqrt {ap : AnisotropicParams R} {L : Nat}
    (hp : PeriodicWalk ap L) (sqrt : R → R)
    (hsqrt : ∀ x : R, 0 ≤ x → 0 ≤ sqrt x ∧ sqrt x * sqrt x = x) :
    SatisfiesConditionIIISqrt ap sqrt :=
  conditionIII_implies_sqrt ap sqrt hsqrt (periodic_satisfies_condition_iii hp)

/-- Complete verification that every periodic anisotropic walk satisfies ALL THREE conditions
    (i), (ii), and (iii) of Theorem 15:
    (i) γ = (1 / (2L)) ∑_{j=1}^L p_j^{-1} > 1, and both Cesàro means satisfy
        |(1/n) ∑_{j=1}^n p_j^{-1} - 2γ| ≤ C_per / n and
        |(1/n) ∑_{j=1}^n p_{-j}^{-1} - 2γ| ≤ C_per / n  (= O(n^{-1}) = o(n^{-η}) for all η < 1).
    (ii) ∃ ω > 0, ∀ j, ω ≤ p_j.
    (iii) SatisfiesConditionIII ap. -/
theorem periodic_satisfies_all_theorem15_conditions {ap : AnisotropicParams R} {L : Nat}
    (hp : PeriodicWalk ap L) :
    let S_per := sumInt 1 L (fun j => piWeight ap j)
    let γ := S_per / (((1 : R) + 1) * ofNatR L)
    ((1 : R) < γ) ∧
    (∃ C_per : R, 0 ≤ C_per ∧ ∀ n : Nat, 0 < n →
      fAbs (sumInt 1 n (fun j => piWeight ap j) / ofNatR n - ((1 : R) + 1) * γ) ≤ C_per / ofNatR n ∧
      fAbs (sumInt (-(n : Int)) n (fun j => piWeight ap j) / ofNatR n - ((1 : R) + 1) * γ) ≤ C_per / ofNatR n) ∧
    (∃ ω : R, 0 < ω ∧ ∀ j : Int, ω ≤ ap.p j) ∧
    SatisfiesConditionIII ap := by
  intro S_per γ
  obtain ⟨ω, ε, hs⟩ := periodic_is_syndetic hp
  -- First show (1 : R) < γ, i.e. 2 * L < S_per
  have h2L_pos : 0 < ((1 : R) + 1) * ofNatR L := fmul_pos ftwo_pos (fofNat_pos hp.L_pos)
  have hgamma_gt_one : (1 : R) < γ := by
    unfold γ
    -- Equivalently 2 * L < S_per
    have hgt : ((1 : R) + 1) * ofNatR L < S_per := by
      obtain ⟨j0, hj0⟩ := hp.non_degenerate
      -- Find r1 in {0, ..., L-1} such that 1 + r1 ≡ j0 (mod L)
      let r1 : Nat := ((j0 - 1) % (L : Int)).toNat
      have hL_int : (0 : Int) < (L : Int) := by have := hp.L_pos; omega
      have hr1_lt : r1 < L := by
        have h1 : 0 ≤ (j0 - 1) % (L : Int) := Int.emod_nonneg (j0 - 1) (Int.ne_of_gt hL_int)
        have h2 : (j0 - 1) % (L : Int) < (L : Int) := Int.emod_lt_of_pos (j0 - 1) hL_int
        omega
      have hp_r1 : ap.p (1 + (r1 : Int)) = ap.p j0 := by
        have hdiv : (1 + (r1 : Int)) + ((j0 - 1) / (L : Int)) * (L : Int) = j0 := by
          have h1 : 0 ≤ (j0 - 1) % (L : Int) := Int.emod_nonneg (j0 - 1) (Int.ne_of_gt hL_int)
          have hr1_eq : (r1 : Int) = (j0 - 1) % (L : Int) := Int.toNat_of_nonneg h1
          rw [hr1_eq]
          have hmod := Int.ediv_mul_add_emod (j0 - 1) (L : Int)
          omega
        have hper := periodic_add_mul hp (1 + (r1 : Int)) ((j0 - 1) / (L : Int))
        rw [hdiv] at hper
        exact hper.symm
      have hstrict : (1 : R) + 1 < piWeight ap (1 + (r1 : Int)) := by
        unfold piWeight
        rw [hp_r1]
        have hmul : ((1 : R) + 1) * ap.p j0 < 1 := by
          have h := fsub_pos.mpr hj0
          have hm := fmul_pos ftwo_pos h
          rw [fmul_sub, ftwo_mul_half] at hm
          exact fsub_pos.mp hm
        have hm2 : ((1 : R) + 1) * ap.p j0 * fInv (ap.p j0) < 1 * fInv (ap.p j0) := by
          rw [← fsub_pos, ← fsub_mul]
          exact fmul_pos (fsub_pos.mpr hmul) (finv_pos (ap.pos j0))
        rw [fmul_assoc, fmul_inv_cancel (fne_of_gt (ap.pos j0)), fmul_one] at hm2
        exact hm2
      -- Split S_per at r1: every term ≥ 2, and term r1 is > 2
      unfold S_per
      have hlen : L = r1 + (1 + (L - 1 - r1)) := by omega
      have hS_split : sumInt 1 L (fun j => piWeight ap j) =
          sumInt 1 r1 (fun j => piWeight ap j) +
          (piWeight ap (1 + (r1 : Int)) + sumInt (1 + (r1 : Int) + ((1 : Nat) : Int)) (L - 1 - r1) (fun j => piWeight ap j)) := by
        conv => lhs; rw [hlen]
        rw [sumInt_split, sumInt_split]
        simp [sumInt, fzero_add]
      have h2L_eq : ((1 : R) + 1) * ofNatR L =
          sumInt 1 r1 (fun _ => ((1 : R) + 1)) +
          (((1 : R) + 1) + sumInt (1 + (r1 : Int) + ((1 : Nat) : Int)) (L - 1 - r1) (fun _ => ((1 : R) + 1))) := by
        rw [fmul_comm, ← sumInt_const (lo := 1) L ((1 : R) + 1)]
        conv => lhs; rw [hlen]
        rw [sumInt_split, sumInt_split]
        simp [sumInt, fzero_add]
      rw [hS_split, h2L_eq]
      have hge1 : sumInt 1 r1 (fun _ => ((1 : R) + 1)) ≤ sumInt 1 r1 (fun j => piWeight ap j) :=
        sumInt_le (fun _ _ => piWeight_ge_two ap _)
      have hge2 : sumInt (1 + (r1 : Int) + ((1 : Nat) : Int)) (L - 1 - r1) (fun _ => ((1 : R) + 1)) ≤
          sumInt (1 + (r1 : Int) + ((1 : Nat) : Int)) (L - 1 - r1) (fun j => piWeight ap j) :=
        sumInt_le (fun _ _ => piWeight_ge_two ap _)
      have hmid : ((1 : R) + 1) + sumInt (1 + (r1 : Int) + ((1 : Nat) : Int)) (L - 1 - r1) (fun _ => ((1 : R) + 1)) <
          piWeight ap (1 + (r1 : Int)) + sumInt (1 + (r1 : Int) + ((1 : Nat) : Int)) (L - 1 - r1) (fun j => piWeight ap j) :=
        flt_of_lt_of_le (fadd_lt_add_right hstrict _) (fadd_le_add_left hge2 _)
      exact flt_of_le_of_lt (fadd_le_add_right hge1 _) (fadd_lt_add_left hmid _)
    have hm : ((1 : R) + 1) * ofNatR L * fInv (((1 : R) + 1) * ofNatR L) <
        S_per * fInv (((1 : R) + 1) * ofNatR L) := by
      rw [← fsub_pos, ← fsub_mul]
      exact fmul_pos (fsub_pos.mpr hgt) (finv_pos h2L_pos)
    rw [fmul_inv_cancel (fne_of_gt h2L_pos)] at hm
    exact hm
  -- Next show Cesàro mean error bound O(1/n) with C_per = S_per
  have hS_nn : 0 ≤ S_per := sumInt_nonneg (fun _ _ => fle_of_lt (piWeight_pos ap _))
  -- Any block of L consecutive integers has the same sum S_per
  have hblock_eq : ∀ a : Int, sumInt a L (fun j => piWeight ap j) = S_per := by
    intro a
    -- First show shifting by 1 preserves the sum over L consecutive integers
    have hshift1 : ∀ x : Int, sumInt (x + 1) L (fun j => piWeight ap j) = sumInt x L (fun j => piWeight ap j) := by
      intro x
      have h1 := sumInt_succ_left x L (fun j => piWeight ap j)
      have h2 := sumInt_succ x L (fun j => piWeight ap j)
      have hper : piWeight ap (x + (L : Int)) = piWeight ap x := by
        unfold piWeight; rw [hp.periodic]
      rw [hper] at h2
      have heq : piWeight ap x + sumInt (x + 1) L (fun j => piWeight ap j) =
          piWeight ap x + sumInt x L (fun j => piWeight ap j) := by
        rw [← h1, h2, fadd_comm]
      exact fadd_left_cancel heq
    -- By induction on |a - 1|
    have hnat : ∀ d : Nat, ∀ x : Int, sumInt (x + (d : Int)) L (fun j => piWeight ap j) = sumInt x L (fun j => piWeight ap j) := by
      intro d
      induction d with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have hidx : x + ((k + 1 : Nat) : Int) = (x + (k : Int)) + 1 := by omega
        rw [hidx, hshift1, ih]
    cases Int.le_total 1 a with
    | inl hle =>
      have ha : a = 1 + ((a - 1).toNat : Int) := by omega
      rw [ha]; exact hnat (a - 1).toNat 1
    | inr hle =>
      have ha : (1 : Int) = a + ((1 - a).toNat : Int) := by omega
      have h := hnat (1 - a).toNat a
      rw [← ha] at h
      exact h.symm
  -- Any partial block of length r < L has 0 ≤ sumInt a r piWeight ≤ S_per
  have hpart_le : ∀ (a : Int) (r : Nat), r < L →
      0 ≤ sumInt a r (fun j => piWeight ap j) ∧ sumInt a r (fun j => piWeight ap j) ≤ S_per := by
    intro a r hr
    refine ⟨sumInt_nonneg (fun _ _ => fle_of_lt (piWeight_pos ap _)), ?_⟩
    rw [← hblock_eq a]
    have hlen : L = r + (L - r) := by omega
    conv => rhs; rw [hlen]
    rw [sumInt_split]
    have hnn := sumInt_nonneg (lo := a + (r : Int)) (n := L - r) (f := fun j => piWeight ap j)
      (fun _ _ => fle_of_lt (piWeight_pos ap _))
    have h := fadd_le_add_left hnn (sumInt a r (fun j => piWeight ap j))
    rw [fadd_zero] at h
    exact h
  -- General Cesàro bound for any starting point a and length n > 0:
  -- |sumInt a n piWeight / n - 2γ| ≤ S_per / n
  have hcesaro : ∀ (a : Int) (n : Nat), 0 < n →
      fAbs (sumInt a n (fun j => piWeight ap j) / ofNatR n - ((1 : R) + 1) * γ) ≤ S_per / ofNatR n := by
    intro a n hn
    let q : Nat := n / L
    let r : Nat := n % L
    have hqr : n = q * L + r := by
      have h := Nat.div_add_mod n L
      rw [Nat.mul_comm] at h
      exact h.symm
    have hr_lt : r < L := Nat.mod_lt n hp.L_pos
    have hsum_split : sumInt a n (fun j => piWeight ap j) =
        ofNatR q * S_per + sumInt (a + ((q * L : Nat) : Int)) r (fun j => piWeight ap j) := by
      conv => lhs; rw [hqr]
      rw [sumInt_split, sumInt_blocks]
      congr 1
      rw [sumInt_congr (g := fun _ => S_per) (fun _ _ => hblock_eq _), sumInt_const]
    have h2γ : ((1 : R) + 1) * γ = S_per / ofNatR L := by
      unfold γ
      change ((1 : R) + 1) * (S_per * fInv (((1 : R) + 1) * ofNatR L)) = S_per * fInv (ofNatR L)
      have hL_ne := fne_of_gt (fofNat_pos (R := R) hp.L_pos)
      have h2L_ne := fne_of_gt h2L_pos
      have hcan1 : ((1 : R) + 1) * (S_per * fInv (((1 : R) + 1) * ofNatR L)) * (((1 : R) + 1) * ofNatR L) =
          ((1 : R) + 1) * S_per := by
        rw [fmul_assoc ((1 : R) + 1) (S_per * _) _, fmul_assoc S_per (fInv _) _,
            finv_mul_cancel h2L_ne, fmul_one]
      have hcan2 : S_per * fInv (ofNatR L) * (((1 : R) + 1) * ofNatR L) = ((1 : R) + 1) * S_per := by
        rw [fmul_comm ((1 : R) + 1) (ofNatR L), ← fmul_assoc (S_per * fInv (ofNatR L)) (ofNatR L),
            fmul_assoc S_per (fInv (ofNatR L)) (ofNatR L), finv_mul_cancel hL_ne, fmul_one, fmul_comm]
      apply fle_antisymm
      · apply fle_of_mul_le_mul_right (c := ((1 : R) + 1) * ofNatR L) _ h2L_pos
        rw [hcan1, hcan2]; exact fle_refl _
      · apply fle_of_mul_le_mul_right (c := ((1 : R) + 1) * ofNatR L) _ h2L_pos
        rw [hcan1, hcan2]; exact fle_refl _
    -- Now: sumInt a n / n - S_per / L = (rem - (r / L) * S_per) / n, and both rem and (r/L)*S_per are in [0, S_per]!
    have hrem := hpart_le (a + ((q * L : Nat) : Int)) r hr_lt
    have hn_pos : (0 : R) < ofNatR n := fofNat_pos hn
    have hL_pos : (0 : R) < ofNatR L := fofNat_pos hp.L_pos
    have hofNat_mul : ∀ x y : Nat, (ofNatR (x * y) : R) = ofNatR x * ofNatR y := by
      intro x y
      induction x with
      | zero => simp [ofNatR, fzero_mul]
      | succ k ih =>
        rw [Nat.succ_mul, fofNat_add, ih]
        change ofNatR k * ofNatR y + ofNatR y = (ofNatR k + 1) * ofNatR y
        rw [fright_distrib, fone_mul]
    have hnum : sumInt a n (fun j => piWeight ap j) - ofNatR n * (S_per / ofNatR L) =
        sumInt (a + ((q * L : Nat) : Int)) r (fun j => piWeight ap j) - (ofNatR r / ofNatR L) * S_per := by
      rw [hsum_split]
      have hn_eq : (ofNatR n : R) = ofNatR q * ofNatR L + ofNatR r := by
        conv => lhs; rw [hqr]
        rw [fofNat_add, hofNat_mul]
      rw [hn_eq, fright_distrib]
      have hqL : ofNatR q * ofNatR L * (S_per / ofNatR L) = ofNatR q * S_per := by
        rw [fmul_assoc, fmul_div_cancel (fne_of_gt hL_pos)]
      have hrL : ofNatR r * (S_per / ofNatR L) = (ofNatR r / ofNatR L) * S_per := by
        change ofNatR r * (S_per * fInv (ofNatR L)) = (ofNatR r * fInv (ofNatR L)) * S_per
        rw [fmul_comm S_per (fInv (ofNatR L)), ← fmul_assoc]
      rw [hqL, hrL]
      generalize ofNatR q * S_per = A
      generalize sumInt (a + ((q * L : Nat) : Int)) r (fun j => piWeight ap j) = B
      generalize (ofNatR r / ofNatR L) * S_per = C
      rw [fsub_eq_add_neg (A + B), fneg_add, fadd_assoc A B (-A + -C), fadd_comm B (-A + -C),
          fadd_assoc (-A) (-C) B, fadd_comm (-C) B, ← fadd_assoc A (-A) (B + -C),
          fadd_neg_cancel, fzero_add, fsub_eq_add_neg]
    have hrS_nn : 0 ≤ (ofNatR r / ofNatR L) * S_per :=
      fmul_nonneg (fdiv_nonneg (fofNat_nonneg r) hL_pos) hS_nn
    have hrS_le : (ofNatR r / ofNatR L) * S_per ≤ S_per := by
      have hr_le : ofNatR r / ofNatR L ≤ (1 : R) := by
        rw [← fdiv_self (fne_of_gt hL_pos)]
        exact fdiv_le_div_of_nonneg_right (fofNat_le_ofNat (Nat.le_of_lt hr_lt)) hL_pos
      have hm := fmul_le_mul_of_nonneg_right hr_le hS_nn
      rw [fone_mul] at hm; exact hm
    -- Since 0 ≤ rem ≤ S_per and 0 ≤ hrS ≤ S_per, we have -S_per ≤ rem - hrS ≤ S_per
    have hdiff_le : sumInt a n (fun j => piWeight ap j) - ofNatR n * (S_per / ofNatR L) ≤ S_per := by
      rw [hnum]
      have h1 : sumInt (a + ((q * L : Nat) : Int)) r (fun j => piWeight ap j) - (ofNatR r / ofNatR L) * S_per ≤
          sumInt (a + ((q * L : Nat) : Int)) r (fun j => piWeight ap j) := by
        rw [← fsub_nonneg]
        generalize sumInt (a + ((q * L : Nat) : Int)) r (fun j => piWeight ap j) = B
        generalize (ofNatR r / ofNatR L) * S_per = C at hrS_nn ⊢
        have : B - (B - C) = C := by
          rw [fsub_eq_add_neg, fneg_sub, fsub_eq_add_neg, fadd_comm C, ← fadd_assoc, fadd_neg_cancel, fzero_add]
        rw [this]; exact hrS_nn
      exact fle_trans h1 hrem.2
    have hneg_diff_le : -(sumInt a n (fun j => piWeight ap j) - ofNatR n * (S_per / ofNatR L)) ≤ S_per := by
      rw [hnum, fneg_sub]
      have h1 : (ofNatR r / ofNatR L) * S_per - sumInt (a + ((q * L : Nat) : Int)) r (fun j => piWeight ap j) ≤
          (ofNatR r / ofNatR L) * S_per := by
        rw [← fsub_nonneg]
        generalize (ofNatR r / ofNatR L) * S_per = C
        generalize sumInt (a + ((q * L : Nat) : Int)) r (fun j => piWeight ap j) = B at hrem ⊢
        have : C - (C - B) = B := by
          rw [fsub_eq_add_neg, fneg_sub, fsub_eq_add_neg, fadd_comm B, ← fadd_assoc, fadd_neg_cancel, fzero_add]
        rw [this]; exact hrem.1
      exact fle_trans h1 hrS_le
    rw [h2γ]
    have hquot : sumInt a n (fun j => piWeight ap j) / ofNatR n - S_per / ofNatR L =
        (sumInt a n (fun j => piWeight ap j) - ofNatR n * (S_per / ofNatR L)) / ofNatR n := by
      rw [← fdiv_sub_div_same]
      congr 1
      rw [fmul_comm (ofNatR n), ← fmul_div_assoc, fdiv_self (fne_of_gt hn_pos), fmul_one]
    rw [hquot]
    unfold fAbs
    by_cases hsign : 0 ≤ (sumInt a n (fun j => piWeight ap j) - ofNatR n * (S_per / ofNatR L)) / ofNatR n
    · simp [hsign]
      exact fdiv_le_div_of_nonneg_right hdiff_le hn_pos
    · simp [hsign]
      have hneg_div : -((sumInt a n (fun j => piWeight ap j) - ofNatR n * (S_per / ofNatR L)) / ofNatR n) =
          (-(sumInt a n (fun j => piWeight ap j) - ofNatR n * (S_per / ofNatR L))) / ofNatR n := by
        exact (fneg_mul (sumInt a n (fun j => piWeight ap j) - ofNatR n * (S_per / ofNatR L)) (fInv (ofNatR n))).symm
      rw [hneg_div]
      exact fdiv_le_div_of_nonneg_right hneg_diff_le hn_pos
  exact ⟨hgamma_gt_one, ⟨S_per, hS_nn, fun n hn => ⟨hcesaro 1 n hn, hcesaro (-(n : Int)) n hn⟩⟩,
    ⟨ω, hs.omega_pos, hs.unif_elliptic⟩, syndetic_satisfies_condition_iii hs⟩

end MainTheorems

/-! ## Section 8: Constructive Rational Instance (Proving Non-Vacuity of LinearOrderedField) -/

section RatInstance

/-- Fraction pair (num, den) with den > 0. -/
structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def QEquiv (a b : QPair) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QEquiv.refl (a : QPair) : QEquiv a a := rfl
theorem QEquiv.symm {a b : QPair} (h : QEquiv a b) : QEquiv b a := Eq.symm h
theorem QEquiv.trans {a b c : QPair} (h1 : QEquiv a b) (h2 : QEquiv b c) : QEquiv a c := by
  unfold QEquiv at h1 h2 ⊢
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance QSetoid : Setoid QPair where
  r := QEquiv
  iseqv := ⟨QEquiv.refl, QEquiv.symm, QEquiv.trans⟩

def Q : Type := Quotient QSetoid

def qZero : Q := Quotient.mk QSetoid ⟨0, 1, Nat.zero_lt_one⟩
def qOne : Q := Quotient.mk QSetoid ⟨1, 1, Nat.zero_lt_one⟩

def qAddPair (a b : QPair) : QPair :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNegPair (a : QPair) : QPair := ⟨-a.num, a.den, a.den_pos⟩

def qMulPair (a b : QPair) : QPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qInvPair (a : QPair) : QPair :=
  if h : a.num = 0 then ⟨0, 1, Nat.zero_lt_one⟩
  else if h2 : 0 < a.num then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else ⟨-(a.den : Int), (-a.num).toNat, by omega⟩

def qLePair (a b : QPair) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem qAdd_wd (a1 b1 a2 b2 : QPair) (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (qAddPair a1 b1) (qAddPair a2 b2) := by
  unfold QEquiv at ha hb ⊢
  unfold qAddPair
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc a1.num, ← Int.mul_assoc (b1.den : Int) (a2.den : Int),
                Int.mul_comm (b1.den : Int) (a2.den : Int), Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc a2.num, Int.mul_comm (b1.den : Int) (b2.den : Int),
                ← Int.mul_assoc (a1.den : Int) (b2.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_assoc b1.num, Int.mul_comm (a2.den : Int) (b2.den : Int),
                ← Int.mul_assoc (a1.den : Int) (b2.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc b2.num, Int.mul_comm (a1.den : Int) (a2.den : Int),
                ← Int.mul_assoc (b1.den : Int) (a2.den : Int), Int.mul_comm (b1.den : Int) (a2.den : Int),
                Int.mul_assoc (a2.den : Int), ← Int.mul_assoc, Int.mul_comm (b1.den : Int) (a1.den : Int)]
  rw [h1, h2]

theorem qNeg_wd (a b : QPair) (h : QEquiv a b) : QEquiv (qNegPair a) (qNegPair b) := by
  unfold QEquiv at h ⊢
  unfold qNegPair
  rw [Int.neg_mul, Int.neg_mul, h]

theorem qMul_wd (a1 b1 a2 b2 : QPair) (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (qMulPair a1 b1) (qMulPair a2 b2) := by
  unfold QEquiv at ha hb ⊢
  unfold qMulPair
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
          rw [Int.mul_assoc a1.num, ← Int.mul_assoc b1.num (a2.den : Int),
              Int.mul_comm b1.num (a2.den : Int), Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc a2.num, ← Int.mul_assoc (a1.den : Int) b2.num,
              Int.mul_comm (a1.den : Int) b2.num, Int.mul_assoc b2.num, ← Int.mul_assoc]

theorem qInv_wd (a b : QPair) (h : QEquiv a b) : QEquiv (qInvPair a) (qInvPair b) := by
  unfold QEquiv at h
  have ha_pos := a.den_pos
  have hb_pos := b.den_pos
  unfold qInvPair
  by_cases ha0 : a.num = 0
  · have hb0 : b.num = 0 := by
      rw [ha0, Int.zero_mul] at h
      have hne : (a.den : Int) ≠ 0 := by omega
      cases Int.mul_eq_zero.mp h.symm with
      | inl hb => exact hb
      | inr ha => exact False.elim (hne ha)
    simp [ha0, hb0, QEquiv]
  · have hb0 : b.num ≠ 0 := by
      intro hb0
      rw [hb0, Int.zero_mul] at h
      have hne : (b.den : Int) ≠ 0 := by omega
      cases Int.mul_eq_zero.mp h with
      | inl ha => exact ha0 ha
      | inr hb => exact hne hb
    by_cases hap : 0 < a.num
    · have hbp : 0 < b.num := by
        have hpos : 0 < a.num * (b.den : Int) := Int.mul_pos hap (by omega)
        rw [h] at hpos
        by_cases hlt : 0 < b.num
        · exact hlt
        · have hle : b.num ≤ 0 := by omega
          have : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
          omega
      simp only [ha0, hb0, hap, hbp, ↓reduceDIte, QEquiv]
      have hna : ((a.num.toNat : Nat) : Int) = a.num := by omega
      have hnb : ((b.num.toNat : Nat) : Int) = b.num := by omega
      rw [hna, hnb, Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
      exact h.symm
    · have hbp : ¬ (0 < b.num) := by
        intro hbp
        have hpos : 0 < b.num * (a.den : Int) := Int.mul_pos hbp (by omega)
        rw [← h] at hpos
        have hle : a.num ≤ 0 := by omega
        have : a.num * (b.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      simp only [ha0, hb0, hap, hbp, ↓reduceDIte, QEquiv]
      have hna : (((-a.num).toNat : Nat) : Int) = -a.num := by omega
      have hnb : (((-b.num).toNat : Nat) : Int) = -b.num := by omega
      rw [hna, hnb, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (a.den : Int) b.num,
          Int.mul_comm (b.den : Int) a.num]
      exact h.symm

theorem qLe_wd (a1 b1 a2 b2 : QPair) (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    qLePair a1 b1 = qLePair a2 b2 := by
  apply propext
  unfold QEquiv at ha hb
  unfold qLePair
  have ha1 : (0 : Int) < (a1.den : Int) := by have := a1.den_pos; omega
  have hb1 : (0 : Int) < (b1.den : Int) := by have := b1.den_pos; omega
  have ha2 : (0 : Int) < (a2.den : Int) := by have := a2.den_pos; omega
  have hb2 : (0 : Int) < (b2.den : Int) := by have := b2.den_pos; omega
  have hL : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc a1.num, ← Int.mul_assoc (b1.den : Int) (a2.den : Int),
                Int.mul_comm (b1.den : Int) (a2.den : Int), Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc a2.num, Int.mul_comm (b1.den : Int) (b2.den : Int),
                ← Int.mul_assoc (a1.den : Int) (b2.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
  have hR : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_assoc b1.num, Int.mul_comm (a2.den : Int) (b2.den : Int),
                ← Int.mul_assoc (a1.den : Int) (b2.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
                Int.mul_assoc (b2.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc b2.num, Int.mul_comm (a1.den : Int) (a2.den : Int),
                ← Int.mul_assoc (b1.den : Int) (a2.den : Int), Int.mul_comm (b1.den : Int) (a2.den : Int),
                Int.mul_assoc (a2.den : Int), ← Int.mul_assoc, Int.mul_comm (b1.den : Int) (a1.den : Int)]
  constructor
  · intro h
    have hm : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) ≤
        b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos ha2 hb2))
    rw [hL, hR] at hm
    exact Int.le_of_mul_le_mul_right hm (Int.mul_pos ha1 hb1)
  · intro h
    have hm : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) ≤
        b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos ha1 hb1))
    rw [← hL, ← hR] at hm
    exact Int.le_of_mul_le_mul_right hm (Int.mul_pos ha2 hb2)

def qAdd : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk QSetoid (qAddPair a b))
  (fun _ _ _ _ ha hb => Quotient.sound (qAdd_wd _ _ _ _ ha hb))
def qNeg : Q → Q := Quotient.lift (fun a => Quotient.mk QSetoid (qNegPair a))
  (fun _ _ h => Quotient.sound (qNeg_wd _ _ h))
def qMul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk QSetoid (qMulPair a b))
  (fun _ _ _ _ ha hb => Quotient.sound (qMul_wd _ _ _ _ ha hb))
def qInv : Q → Q := Quotient.lift (fun a => Quotient.mk QSetoid (qInvPair a))
  (fun _ _ h => Quotient.sound (qInv_wd _ _ h))
def qLe : Q → Q → Prop := Quotient.lift₂ qLePair qLe_wd
def qLt (a b : Q) : Prop := qLe a b ∧ ¬ qLe b a

instance : LinearOrderedField Q where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  lt := qLt
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change QEquiv (qAddPair (qAddPair x y) z) (qAddPair x (qAddPair y z))
    unfold QEquiv qAddPair
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have h1 : x.num * ↑y.den * ↑z.den * (↑x.den * (↑y.den * ↑z.den)) =
        x.num * (↑y.den * ↑z.den) * (↑x.den * ↑y.den * ↑z.den) := by rw [Int.mul_assoc x.num, Int.mul_assoc (↑x.den)]
    have h2 : y.num * ↑x.den * ↑z.den * (↑x.den * (↑y.den * ↑z.den)) =
        y.num * ↑z.den * ↑x.den * (↑x.den * ↑y.den * ↑z.den) := by
      rw [Int.mul_assoc y.num, Int.mul_comm (↑x.den) (↑z.den), ← Int.mul_assoc y.num, Int.mul_assoc (↑x.den)]
    have h3 : z.num * (↑x.den * ↑y.den) * (↑x.den * (↑y.den * ↑z.den)) =
        z.num * ↑y.den * ↑x.den * (↑x.den * ↑y.den * ↑z.den) := by
      rw [Int.mul_comm (↑x.den) (↑y.den), ← Int.mul_assoc z.num,
          Int.mul_comm (↑y.den) (↑x.den), Int.mul_assoc (↑x.den) (↑y.den) (↑z.den)]
    rw [h1, h2, h3, Int.add_assoc])
  zero_add := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    change QEquiv (qAddPair ⟨0, 1, Nat.zero_lt_one⟩ x) x
    unfold QEquiv qAddPair; simp)
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change QEquiv (qAddPair x y) (qAddPair y x)
    unfold QEquiv qAddPair
    simp only [Int.natCast_mul]
    rw [Int.add_comm (x.num * ↑y.den), Int.mul_comm (↑x.den) (↑y.den)])
  add_neg_cancel := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    change QEquiv (qAddPair x (qNegPair x)) ⟨0, 1, Nat.zero_lt_one⟩
    unfold QEquiv qAddPair qNegPair
    simp only [Int.natCast_mul, Int.neg_mul]
    rw [Int.add_right_neg, Int.zero_mul, Int.zero_mul])
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change QEquiv (qMulPair (qMulPair x y) z) (qMulPair x (qMulPair y z))
    unfold QEquiv qMulPair
    simp only [Int.natCast_mul]
    rw [Int.mul_assoc x.num, Int.mul_assoc (↑x.den)])
  one_mul := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    change QEquiv (qMulPair ⟨1, 1, Nat.zero_lt_one⟩ x) x
    unfold QEquiv qMulPair; simp)
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change QEquiv (qMulPair x y) (qMulPair y x)
    unfold QEquiv qMulPair
    simp only [Int.natCast_mul]
    rw [Int.mul_comm x.num, Int.mul_comm (↑x.den)])
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change QEquiv (qMulPair x (qAddPair y z)) (qAddPair (qMulPair x y) (qMulPair x z))
    unfold QEquiv qAddPair qMulPair
    simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have h1 : x.num * (y.num * ↑z.den) * (↑x.den * ↑y.den * (↑x.den * ↑z.den)) =
        x.num * y.num * (↑x.den * ↑z.den) * (↑x.den * (↑y.den * ↑z.den)) := by
      rw [← Int.mul_assoc x.num y.num, Int.mul_assoc (x.num * y.num), Int.mul_assoc (x.num * y.num)]
      congr 1
      generalize (↑x.den : Int) = dx
      generalize (↑y.den : Int) = dy
      generalize (↑z.den : Int) = dz
      rw [Int.mul_comm dz (dx * dy * (dx * dz)), Int.mul_assoc (dx * dy) (dx * dz) dz,
          Int.mul_comm (dx * dz) dz, ← Int.mul_assoc (dx * dy) dz (dx * dz),
          Int.mul_assoc dx dy dz, Int.mul_comm (dx * (dy * dz)) (dx * dz)]
    have h2 : x.num * (z.num * ↑y.den) * (↑x.den * ↑y.den * (↑x.den * ↑z.den)) =
        x.num * z.num * (↑x.den * ↑y.den) * (↑x.den * (↑y.den * ↑z.den)) := by
      rw [← Int.mul_assoc x.num z.num, Int.mul_assoc (x.num * z.num), Int.mul_assoc (x.num * z.num)]
      congr 1
      generalize (↑x.den : Int) = dx
      generalize (↑y.den : Int) = dy
      generalize (↑z.den : Int) = dz
      rw [Int.mul_comm dy (dx * dy * (dx * dz)), Int.mul_assoc (dx * dy) (dx * dz) dy,
          Int.mul_assoc dx dz dy, Int.mul_comm dz dy]
    rw [h1, h2])
  mul_inv_cancel := fun a => Quotient.inductionOn a fun x hne => Quotient.sound (by
    have hx0 : x.num ≠ 0 := by
      intro h0
      apply hne
      apply Quotient.sound
      change QEquiv x ⟨0, 1, Nat.zero_lt_one⟩
      unfold QEquiv
      simp [h0]
    change QEquiv (qMulPair x (qInvPair x)) ⟨1, 1, Nat.zero_lt_one⟩
    unfold QEquiv qMulPair qInvPair
    by_cases hxp : 0 < x.num
    · simp only [hx0, hxp, ↓reduceDIte, Int.natCast_mul]
      have hna : ((x.num.toNat : Nat) : Int) = x.num := by omega
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [hna, h1, Int.mul_one, Int.one_mul, Int.mul_comm]
    · simp only [hx0, hxp, ↓reduceDIte, Int.natCast_mul]
      have hna : (((-x.num).toNat : Nat) : Int) = -x.num := by omega
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [hna, h1, Int.mul_neg, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_comm])
  zero_ne_one := by
    intro h
    have heq : QEquiv ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ := Quotient.exact h
    unfold QEquiv at heq
    simp at heq
  le_refl := fun a => Quotient.inductionOn a fun x => Int.le_refl _
  le_trans := fun a b c => Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change qLePair x y at h1
    change qLePair y z at h2
    change qLePair x z
    unfold qLePair at h1 h2 ⊢
    have hy : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
    have hm1 := Int.mul_le_mul_of_nonneg_right h1 (by have := z.den_pos; omega : (0 : Int) ≤ (z.den : Int))
    have hm2 := Int.mul_le_mul_of_nonneg_right h2 (by have := x.den_pos; omega : (0 : Int) ≤ (x.den : Int))
    have hmid : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    rw [hmid] at hm1
    have htr := Int.le_trans hm1 hm2
    have hl : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (z.den : Int), ← Int.mul_assoc]
    have hr : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
    rw [hl, hr] at htr
    exact Int.le_of_mul_le_mul_right htr hy
  le_antisymm := fun a b => Quotient.inductionOn₂ a b fun x y h1 h2 => Quotient.sound (by
    change qLePair x y at h1
    change qLePair y x at h2
    change QEquiv x y
    unfold qLePair at h1 h2
    unfold QEquiv
    exact Int.le_antisymm h1 h2)
  le_total := fun a b => Quotient.inductionOn₂ a b fun x y => Int.le_total _ _
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun a b c => Quotient.inductionOn₃ a b c fun x y z h => by
    change qLePair x y at h
    change qLePair (qAddPair z x) (qAddPair z y)
    unfold qLePair at h ⊢
    unfold qAddPair
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul]
    have h1 : z.num * ↑x.den * (↑z.den * ↑y.den) = z.num * ↑y.den * (↑z.den * ↑x.den) := by
      rw [Int.mul_assoc z.num, ← Int.mul_assoc (↑x.den) (↑z.den), Int.mul_comm (↑x.den) (↑z.den),
          Int.mul_assoc (↑z.den), Int.mul_comm (↑x.den) (↑y.den), ← Int.mul_assoc (↑z.den),
          Int.mul_comm (↑z.den) (↑y.den), Int.mul_assoc (↑y.den), ← Int.mul_assoc z.num]
    have h2 : x.num * ↑z.den * (↑z.den * ↑y.den) ≤ y.num * ↑z.den * (↑z.den * ↑x.den) := by
      have hz2 : (0 : Int) ≤ (z.den : Int) * (z.den : Int) :=
        Int.mul_nonneg (by have := z.den_pos; omega) (by have := z.den_pos; omega)
      have hm := Int.mul_le_mul_of_nonneg_right h hz2
      have hl : x.num * ↑y.den * (↑z.den * ↑z.den) = x.num * ↑z.den * (↑z.den * ↑y.den) := by
        rw [Int.mul_assoc x.num, ← Int.mul_assoc (↑y.den) (↑z.den), Int.mul_comm (↑y.den) (↑z.den),
            Int.mul_assoc (↑z.den), Int.mul_comm (↑y.den) (↑z.den), ← Int.mul_assoc x.num]
      have hr : y.num * ↑x.den * (↑z.den * ↑z.den) = y.num * ↑z.den * (↑z.den * ↑x.den) := by
        rw [Int.mul_assoc y.num, ← Int.mul_assoc (↑x.den) (↑z.den), Int.mul_comm (↑x.den) (↑z.den),
            Int.mul_assoc (↑z.den), Int.mul_comm (↑x.den) (↑z.den), ← Int.mul_assoc y.num]
      rw [hl, hr] at hm
      exact hm
    rw [h1]
    exact Int.add_le_add_left h2 _
  mul_nonneg := fun a b => Quotient.inductionOn₂ a b fun x y hx hy => by
    change qLePair ⟨0, 1, Nat.zero_lt_one⟩ x at hx
    change qLePair ⟨0, 1, Nat.zero_lt_one⟩ y at hy
    change qLePair ⟨0, 1, Nat.zero_lt_one⟩ (qMulPair x y)
    unfold qLePair at hx hy ⊢
    unfold qMulPair
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    simp only [Int.zero_mul, h1, Int.mul_one, Int.natCast_mul] at hx hy ⊢
    exact Int.mul_nonneg hx hy

end RatInstance

end AnisotropicWalk

-- Axiom audit: strictly standard Lean 4 axioms only!
#print axioms AnisotropicWalk.syndetic_satisfies_condition_iii
#print axioms AnisotropicWalk.syndetic_satisfies_condition_iii_sqrt
#print axioms AnisotropicWalk.periodic_satisfies_condition_iii
#print axioms AnisotropicWalk.periodic_satisfies_condition_iii_sqrt
#print axioms AnisotropicWalk.periodic_satisfies_all_theorem15_conditions

