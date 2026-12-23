/-
  FORM-20223 — Open Problem 27 (Basheer, Ahmad, and Ali, JNFS 3(2), 2022, DOI: 10.54216/jnfs.030204)
  "Define Banach and Hillbert n-cyclic refined neutrosophic vector spaces."

  Complete standalone pure Lean 4 (v4.36.0, Init-only) formalization.
-/

namespace CyclicBanachHilbert

/-! ## Section 1: Ordered Field with Square Roots -/

class OrderedSqrtField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  sqrt : F → F
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  sqrt_nonneg : ∀ a, le zero a → le zero (sqrt a)
  sq_sqrt : ∀ a, le zero a → mul (sqrt a) (sqrt a) = a

namespace OSF

variable {F : Type} [OrderedSqrtField F]

def fZero : F := OrderedSqrtField.zero
def fOne : F := OrderedSqrtField.one
def fAdd (a b : F) : F := OrderedSqrtField.add a b
def fNeg (a : F) : F := OrderedSqrtField.neg a
def fSub (a b : F) : F := OrderedSqrtField.add a (OrderedSqrtField.neg b)
def fMul (a b : F) : F := OrderedSqrtField.mul a b
def fInv (a : F) : F := OrderedSqrtField.inv a
def fLe (a b : F) : Prop := OrderedSqrtField.le a b
def fLt (a b : F) : Prop := fLe a b ∧ a ≠ b
def fSqrt (a : F) : F := OrderedSqrtField.sqrt a

theorem add_comm (a b : F) : fAdd a b = fAdd b a := OrderedSqrtField.add_comm a b
theorem add_assoc (a b c : F) : fAdd (fAdd a b) c = fAdd a (fAdd b c) := OrderedSqrtField.add_assoc a b c
theorem zero_add (a : F) : fAdd fZero a = a := OrderedSqrtField.zero_add a
theorem add_neg_cancel (a : F) : fAdd a (fNeg a) = fZero := OrderedSqrtField.add_neg_cancel a
theorem mul_comm (a b : F) : fMul a b = fMul b a := OrderedSqrtField.mul_comm a b
theorem mul_assoc (a b c : F) : fMul (fMul a b) c = fMul a (fMul b c) := OrderedSqrtField.mul_assoc a b c
theorem one_mul (a : F) : fMul fOne a = a := OrderedSqrtField.one_mul a
theorem left_distrib (a b c : F) : fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) :=
  OrderedSqrtField.left_distrib a b c
theorem zero_ne_one : (fZero : F) ≠ fOne := OrderedSqrtField.zero_ne_one
theorem mul_inv_cancel {a : F} (ha : a ≠ fZero) : fMul a (fInv a) = fOne :=
  OrderedSqrtField.mul_inv_cancel a ha
theorem inv_zero : fInv (fZero : F) = fZero := OrderedSqrtField.inv_zero
theorem le_refl (a : F) : fLe a a := OrderedSqrtField.le_refl a
theorem le_trans {a b c : F} (h1 : fLe a b) (h2 : fLe b c) : fLe a c :=
  OrderedSqrtField.le_trans a b c h1 h2
theorem le_antisymm {a b : F} (h1 : fLe a b) (h2 : fLe b a) : a = b :=
  OrderedSqrtField.le_antisymm a b h1 h2
theorem le_total (a b : F) : fLe a b ∨ fLe b a := OrderedSqrtField.le_total a b
theorem add_le_add_left {a b : F} (h : fLe a b) (c : F) : fLe (fAdd c a) (fAdd c b) :=
  OrderedSqrtField.add_le_add_left a b c h
theorem mul_nonneg {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) : fLe fZero (fMul a b) :=
  OrderedSqrtField.mul_nonneg a b ha hb
theorem sqrt_nonneg {a : F} (ha : fLe fZero a) : fLe fZero (fSqrt a) :=
  OrderedSqrtField.sqrt_nonneg a ha
theorem sq_sqrt {a : F} (ha : fLe fZero a) : fMul (fSqrt a) (fSqrt a) = a :=
  OrderedSqrtField.sq_sqrt a ha

theorem add_zero (a : F) : fAdd a fZero = a := by rw [add_comm, zero_add]
theorem neg_add_cancel (a : F) : fAdd (fNeg a) a = fZero := by rw [add_comm, add_neg_cancel]
theorem mul_one (a : F) : fMul a fOne = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : F) : fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : fAdd c a = fAdd c b) : a = b := by
  have h1 := congrArg (fAdd (fNeg c)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : fAdd a c = fAdd b c) : a = b := by
  apply add_left_cancel (c := c)
  rw [add_comm c a, add_comm c b]; exact h

theorem neg_eq_of_add_eq_zero {a b : F} (h : fAdd a b = fZero) : fNeg a = b := by
  apply add_left_cancel (c := a)
  rw [add_neg_cancel, h]

theorem neg_zero : fNeg (fZero : F) = fZero := neg_eq_of_add_eq_zero (add_zero fZero)
theorem neg_neg (a : F) : fNeg (fNeg a) = a := neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : F) : fNeg (fAdd a b) = fAdd (fNeg a) (fNeg b) := by
  apply neg_eq_of_add_eq_zero
  calc fAdd (fAdd a b) (fAdd (fNeg a) (fNeg b))
      = fAdd (fAdd a (fNeg a)) (fAdd b (fNeg b)) := by
        rw [add_assoc, ← add_assoc b (fNeg a), add_comm b (fNeg a), add_assoc (fNeg a) b, ← add_assoc]
    _ = fAdd fZero fZero := by rw [add_neg_cancel, add_neg_cancel]
    _ = fZero := add_zero fZero

theorem sub_def (a b : F) : fSub a b = fAdd a (fNeg b) := rfl
theorem sub_self (a : F) : fSub a a = fZero := add_neg_cancel a
theorem sub_zero (a : F) : fSub a fZero = a := by rw [sub_def, neg_zero, add_zero]
theorem zero_sub (a : F) : fSub fZero a = fNeg a := zero_add (fNeg a)
theorem add_sub_cancel (a b : F) : fSub (fAdd a b) b = a := by
  rw [sub_def, add_assoc, add_neg_cancel, add_zero]
theorem sub_add_cancel (a b : F) : fAdd (fSub a b) b = a := by
  rw [sub_def, add_assoc, neg_add_cancel, add_zero]
theorem neg_sub (a b : F) : fNeg (fSub a b) = fSub b a := by
  rw [sub_def, neg_add, neg_neg, add_comm]; rfl

theorem eq_of_sub_eq_zero {a b : F} (h : fSub a b = fZero) : a = b := by
  have h1 := congrArg (fun x => fAdd x b) h
  rw [sub_add_cancel, zero_add] at h1; exact h1

theorem sub_eq_zero_iff (a b : F) : fSub a b = fZero ↔ a = b :=
  ⟨eq_of_sub_eq_zero, fun h => h ▸ sub_self a⟩

theorem mul_zero (a : F) : fMul a fZero = fZero := by
  have h : fAdd (fMul a fZero) (fMul a fZero) = fAdd (fMul a fZero) fZero := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : fMul fZero a = fZero := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : fMul a (fNeg b) = fNeg (fMul a b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : F) : fMul (fNeg a) b = fNeg (fMul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : F) : fMul (fNeg a) (fNeg b) = fMul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : F) : fMul a (fSub b c) = fSub (fMul a b) (fMul a c) := by
  rw [sub_def, left_distrib, mul_neg]; rfl

theorem sub_mul (a b c : F) : fMul (fSub a b) c = fSub (fMul a c) (fMul b c) := by
  rw [sub_def, right_distrib, neg_mul]; rfl

theorem inv_mul_cancel {a : F} (ha : a ≠ fZero) : fMul (fInv a) a = fOne := by
  rw [mul_comm, mul_inv_cancel ha]

theorem mul_eq_zero {a b : F} (h : fMul a b = fZero) : a = fZero ∨ b = fZero := by
  by_cases ha : a = fZero
  · exact Or.inl ha
  · right
    have h1 := congrArg (fMul (fInv a)) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ fZero) (hb : b ≠ fZero) : fMul a b ≠ fZero := by
  intro h; cases mul_eq_zero h with | inl h1 => exact ha h1 | inr h2 => exact hb h2

theorem mul_left_cancel {a b c : F} (hc : c ≠ fZero) (h : fMul c a = fMul c b) : a = b := by
  have h1 : fMul c (fSub a b) = fZero := by rw [mul_sub, h, sub_self]
  cases mul_eq_zero h1 with
  | inl h2 => exact absurd h2 hc
  | inr h2 => exact eq_of_sub_eq_zero h2

/-! Order lemmas -/

theorem add_le_add_right {a b : F} (h : fLe a b) (c : F) : fLe (fAdd a c) (fAdd b c) := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : F} (h1 : fLe a b) (h2 : fLe c d) : fLe (fAdd a c) (fAdd b d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem le_of_sub_nonneg {a b : F} (h : fLe fZero (fSub b a)) : fLe a b := by
  have h1 := add_le_add_right h a
  rw [zero_add, sub_add_cancel] at h1; exact h1

theorem sub_nonneg_of_le {a b : F} (h : fLe a b) : fLe fZero (fSub b a) := by
  have h1 := add_le_add_right h (fNeg a)
  rw [add_neg_cancel] at h1; exact h1

theorem neg_le_neg {a b : F} (h : fLe a b) : fLe (fNeg b) (fNeg a) := by
  have h1 := add_le_add_right (add_le_add_left h (fNeg b)) (fNeg a)
  rw [neg_add_cancel, zero_add, add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : F} (h : fLe a fZero) : fLe fZero (fNeg a) := by
  have h1 := neg_le_neg h; rw [neg_zero] at h1; exact h1

theorem nonpos_of_neg_nonneg {a : F} (h : fLe fZero (fNeg a)) : fLe a fZero := by
  have h1 := neg_le_neg h; rw [neg_neg, neg_zero] at h1; exact h1

theorem sq_nonneg (a : F) : fLe fZero (fMul a a) := by
  cases le_total fZero a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hn := neg_nonneg_of_nonpos h
    have hmul := mul_nonneg hn hn
    rw [neg_mul_neg] at hmul; exact hmul

theorem zero_le_one : fLe (fZero : F) fOne := by
  have h := sq_nonneg (fOne : F); rw [mul_one] at h; exact h

theorem zero_lt_one : fLt (fZero : F) fOne := ⟨zero_le_one, zero_ne_one⟩
theorem lt_irrefl (a : F) : ¬ fLt a a := fun h => h.2 rfl
theorem le_of_lt {a b : F} (h : fLt a b) : fLe a b := h.1

theorem lt_trans {a b c : F} (h1 : fLt a b) (h2 : fLt b c) : fLt a c := by
  refine ⟨le_trans h1.1 h2.1, fun heq => ?_⟩
  subst heq; exact h1.2 (le_antisymm h1.1 h2.1)

theorem lt_of_le_of_lt {a b c : F} (h1 : fLe a b) (h2 : fLt b c) : fLt a c := by
  refine ⟨le_trans h1 h2.1, fun heq => ?_⟩
  subst heq; exact h2.2 (le_antisymm h2.1 h1)

theorem lt_of_lt_of_le {a b c : F} (h1 : fLt a b) (h2 : fLe b c) : fLt a c := by
  refine ⟨le_trans h1.1 h2, fun heq => ?_⟩
  subst heq; exact h1.2 (le_antisymm h1.1 h2)

theorem not_le_of_lt {a b : F} (h : fLt a b) : ¬ fLe b a :=
  fun hba => h.2 (le_antisymm h.1 hba)

theorem not_lt_of_le {a b : F} (h : fLe a b) : ¬ fLt b a :=
  fun hba => not_le_of_lt hba h

theorem lt_or_ge (a b : F) : fLt a b ∨ fLe b a := by
  cases le_total a b with
  | inl h =>
    by_cases heq : a = b
    · right; rw [heq]; exact le_refl b
    · left; exact ⟨h, heq⟩
  | inr h => exact Or.inr h

theorem add_lt_add_left {a b : F} (h : fLt a b) (c : F) : fLt (fAdd c a) (fAdd c b) :=
  ⟨add_le_add_left h.1 c, fun heq => h.2 (add_left_cancel heq)⟩

theorem add_lt_add_right {a b : F} (h : fLt a b) (c : F) : fLt (fAdd a c) (fAdd b c) := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_pos {a b : F} (ha : fLt fZero a) (hb : fLt fZero b) : fLt fZero (fAdd a b) := by
  have h1 := add_lt_add_left hb a; rw [add_zero] at h1; exact lt_trans ha h1

theorem add_nonneg {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) : fLe fZero (fAdd a b) := by
  have h := add_le_add ha hb; rw [add_zero] at h; exact h

theorem mul_pos {a b : F} (ha : fLt fZero a) (hb : fLt fZero b) : fLt fZero (fMul a b) :=
  ⟨mul_nonneg ha.1 hb.1, fun heq => mul_ne_zero (Ne.symm ha.2) (Ne.symm hb.2) heq.symm⟩

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : fLe a b) (hc : fLe fZero c) :
    fLe (fMul c a) (fMul c b) := by
  apply le_of_sub_nonneg; rw [← mul_sub]; exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : fLe a b) (hc : fLe fZero c) :
    fLe (fMul a c) (fMul b c) := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : F} (h : fLt a b) (hc : fLt fZero c) :
    fLt (fMul c a) (fMul c b) :=
  ⟨mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 (mul_left_cancel (Ne.symm hc.2) heq)⟩

theorem inv_pos {a : F} (ha : fLt fZero a) : fLt fZero (fInv a) := by
  cases lt_or_ge fZero (fInv a) with
  | inl h => exact h
  | inr h =>
    have hn := neg_nonneg_of_nonpos h
    have hmul := mul_nonneg ha.1 hn
    rw [mul_neg, mul_inv_cancel (Ne.symm ha.2)] at hmul
    exact absurd (nonpos_of_neg_nonneg hmul) (not_le_of_lt zero_lt_one)

theorem inv_nonneg {a : F} (ha : fLe fZero a) : fLe fZero (fInv a) := by
  by_cases h0 : a = fZero
  · rw [h0, inv_zero]; exact le_refl fZero
  · exact (inv_pos ⟨ha, Ne.symm h0⟩).1

def fTwo : F := fAdd fOne fOne
def fHalf : F := fInv fTwo

theorem two_pos : fLt (fZero : F) fTwo := add_pos zero_lt_one zero_lt_one
theorem two_ne_zero : (fTwo : F) ≠ fZero := Ne.symm two_pos.2
theorem half_pos : fLt (fZero : F) fHalf := inv_pos two_pos
theorem two_mul_half : fMul (fTwo : F) fHalf = fOne := mul_inv_cancel two_ne_zero

theorem half_add_half (a : F) : fAdd (fMul fHalf a) (fMul fHalf a) = a := by
  rw [← right_distrib]
  have h : fAdd (fHalf : F) fHalf = fOne := by
    calc fAdd fHalf fHalf = fAdd (fMul fOne fHalf) (fMul fOne fHalf) := by rw [one_mul]
      _ = fMul fTwo fHalf := (right_distrib fOne fOne fHalf).symm
      _ = fOne := two_mul_half
  rw [h, one_mul]

def natCast : Nat → F
  | 0 => fZero
  | n + 1 => fAdd (natCast n) fOne

theorem natCast_nonneg (n : Nat) : fLe (fZero : F) (natCast n) := by
  induction n with
  | zero => exact le_refl fZero
  | succ k ih => exact add_nonneg ih zero_le_one

theorem natCast_pos {n : Nat} (hn : 0 < n) : fLt (fZero : F) (natCast n) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    have h1 := lt_of_le_of_lt (add_le_add_right (natCast_nonneg (F := F) k) (fZero : F))
      (add_lt_add_left (zero_lt_one (F := F)) (natCast k))
    rw [add_zero] at h1; exact h1

theorem natCast_ne_zero {n : Nat} (hn : 0 < n) : (natCast n : F) ≠ fZero :=
  Ne.symm (natCast_pos hn).2

/-! Square root & absolute value lemmas -/

theorem sqrt_zero : fSqrt (fZero : F) = fZero := by
  have h := sq_sqrt (le_refl (fZero : F))
  cases mul_eq_zero h with | inl h1 => exact h1 | inr h1 => exact h1

theorem sqrt_eq_zero {a : F} (ha : fLe fZero a) : fSqrt a = fZero ↔ a = fZero := by
  constructor
  · intro h; have h1 := sq_sqrt ha; rw [h, mul_zero] at h1; exact h1.symm
  · intro h; rw [h]; exact sqrt_zero

theorem sqrt_pos {a : F} (ha : fLt fZero a) : fLt fZero (fSqrt a) :=
  ⟨sqrt_nonneg ha.1, fun h => ha.2 ((sqrt_eq_zero ha.1).mp h.symm).symm⟩

theorem sq_le_sq_iff {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) :
    fLe (fMul a a) (fMul b b) ↔ fLe a b := by
  constructor
  · intro h
    cases lt_or_ge b a with
    | inr hle => exact hle
    | inl hlt =>
      have h1 := mul_le_mul_of_nonneg_left hlt.1 hb
      have h2 : fLt (fMul b a) (fMul a a) := by
        rw [mul_comm b a]
        exact mul_lt_mul_of_pos_left hlt (lt_of_le_of_lt hb hlt)
      exact absurd h (not_le_of_lt (lt_of_le_of_lt h1 h2))
  · intro h
    exact le_trans (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_right h hb)

theorem sq_eq_sq_of_nonneg {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) (h : fMul a a = fMul b b) :
    a = b :=
  le_antisymm ((sq_le_sq_iff ha hb).mp (h ▸ le_refl _))
              ((sq_le_sq_iff hb ha).mp (h.symm ▸ le_refl _))

theorem sqrt_sq {a : F} (ha : fLe fZero a) : fSqrt (fMul a a) = a :=
  sq_eq_sq_of_nonneg (sqrt_nonneg (sq_nonneg a)) ha (sq_sqrt (sq_nonneg a))

theorem sqrt_one : fSqrt (fOne : F) = fOne := by
  have h := sqrt_sq (zero_le_one (F := F)); rw [mul_one] at h; exact h

theorem sqrt_mul {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) :
    fSqrt (fMul a b) = fMul (fSqrt a) (fSqrt b) := by
  apply sq_eq_sq_of_nonneg (sqrt_nonneg (mul_nonneg ha hb))
    (mul_nonneg (sqrt_nonneg ha) (sqrt_nonneg hb))
  rw [sq_sqrt (mul_nonneg ha hb)]
  calc fMul a b = fMul (fMul (fSqrt a) (fSqrt a)) (fMul (fSqrt b) (fSqrt b)) := by
        rw [sq_sqrt ha, sq_sqrt hb]
    _ = fMul (fMul (fSqrt a) (fSqrt b)) (fMul (fSqrt a) (fSqrt b)) := by
        rw [mul_assoc, ← mul_assoc (fSqrt a) (fSqrt b), mul_comm (fSqrt a) (fSqrt b),
            mul_assoc (fSqrt b), ← mul_assoc, mul_comm (fSqrt b) (fSqrt a)]

theorem sqrt_mono {a b : F} (ha : fLe fZero a) (h : fLe a b) : fLe (fSqrt a) (fSqrt b) := by
  have hb := le_trans ha h
  apply (sq_le_sq_iff (sqrt_nonneg ha) (sqrt_nonneg hb)).mp
  rw [sq_sqrt ha, sq_sqrt hb]; exact h

def fAbs (a : F) : F := fSqrt (fMul a a)

theorem abs_nonneg (a : F) : fLe fZero (fAbs a) := sqrt_nonneg (sq_nonneg a)
theorem abs_sq (a : F) : fMul (fAbs a) (fAbs a) = fMul a a := sq_sqrt (sq_nonneg a)
theorem abs_of_nonneg {a : F} (ha : fLe fZero a) : fAbs a = a := sqrt_sq ha
theorem abs_of_nonpos {a : F} (ha : fLe a fZero) : fAbs a = fNeg a := by
  unfold fAbs; rw [← neg_mul_neg a a]; exact sqrt_sq (neg_nonneg_of_nonpos ha)

theorem le_abs (a : F) : fLe a (fAbs a) := by
  cases le_total fZero a with
  | inl h => rw [abs_of_nonneg h]; exact le_refl a
  | inr h => rw [abs_of_nonpos h]; exact le_trans h (neg_nonneg_of_nonpos h)

theorem neg_le_abs (a : F) : fLe (fNeg a) (fAbs a) := by
  have h : fAbs (fNeg a) = fAbs a := by unfold fAbs; rw [neg_mul_neg]
  rw [← h]; exact le_abs (fNeg a)

theorem abs_le_iff {a b : F} : fLe (fAbs a) b ↔ (fLe (fNeg b) a ∧ fLe a b) := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs a) h⟩
    have h1 := neg_le_neg (le_trans (neg_le_abs a) h)
    rw [neg_neg] at h1; exact h1
  · rintro ⟨h1, h2⟩
    cases le_total fZero a with
    | inl ha => rw [abs_of_nonneg ha]; exact h2
    | inr ha =>
      rw [abs_of_nonpos ha]
      have h3 := neg_le_neg h1; rw [neg_neg] at h3; exact h3

theorem abs_sub_symm (a b : F) : fAbs (fSub a b) = fAbs (fSub b a) := by
  unfold fAbs; rw [← neg_sub a b, neg_mul_neg]

/-! Finite minima and maxima -/

noncomputable def fMin (a b : F) : F :=
  if Classical.propDecidable (fLe a b) |>.decide then a else b

theorem fMin_le_left (a b : F) : fLe (fMin a b) a := by
  unfold fMin
  by_cases h : fLe a b
  · simp [h]; exact le_refl a
  · simp [h]
    cases le_total a b with
    | inl hab => exact absurd hab h
    | inr hba => exact hba

theorem fMin_le_right (a b : F) : fLe (fMin a b) b := by
  unfold fMin
  by_cases h : fLe a b
  · simp [h]
  · simp [h]; exact le_refl b

theorem fMin_pos {a b : F} (ha : fLt fZero a) (hb : fLt fZero b) : fLt fZero (fMin a b) := by
  unfold fMin
  by_cases h : fLe a b
  · simp [h, ha]
  · simp [h, hb]

noncomputable def finMinF : {n : Nat} → F → (Fin n → F) → F
  | 0, a, _ => a
  | _ + 1, a, f => fMin (f 0) (finMinF a (fun i => f i.succ))

theorem finMinF_le_base {n : Nat} (a : F) (f : Fin n → F) : fLe (finMinF a f) a := by
  induction n with
  | zero => exact le_refl a
  | succ k ih => exact le_trans (fMin_le_right _ _) (ih (fun i => f i.succ))

theorem finMinF_le_at {n : Nat} (a : F) (f : Fin n → F) (i : Fin n) : fLe (finMinF a f) (f i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact fMin_le_left _ _
    | succ j => exact le_trans (fMin_le_right _ _) (ih (fun r => f r.succ) j)

theorem finMinF_pos {n : Nat} {a : F} {f : Fin n → F}
    (ha : fLt fZero a) (hf : ∀ i, fLt fZero (f i)) : fLt fZero (finMinF a f) := by
  induction n with
  | zero => exact ha
  | succ k ih => exact fMin_pos (hf 0) (ih (fun i => hf i.succ))

def finMaxNat : {n : Nat} → Nat → (Fin n → Nat) → Nat
  | 0, a, _ => a
  | _ + 1, a, f => Nat.max (f 0) (finMaxNat a (fun i => f i.succ))

theorem le_finMaxNat_base {n : Nat} (a : Nat) (f : Fin n → Nat) : a ≤ finMaxNat a f := by
  induction n with
  | zero => exact Nat.le_refl a
  | succ k ih => exact Nat.le_trans (ih (fun i => f i.succ)) (Nat.le_max_right _ _)

theorem le_finMaxNat_at {n : Nat} (a : Nat) (f : Fin n → Nat) (i : Fin n) : f i ≤ finMaxNat a f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ j => exact Nat.le_trans (ih (fun r => f r.succ) j) (Nat.le_max_right _ _)

end OSF

/-! ## Section 2: Complex Extension K = F(i) -/

structure Cpx (F : Type) where
  re : F
  im : F

namespace Cpx

open OSF

variable {F : Type} [OrderedSqrtField F]

def zero : Cpx F := ⟨fZero, fZero⟩
def one : Cpx F := ⟨fOne, fZero⟩
def Iu : Cpx F := ⟨fZero, fOne⟩
def ofReal (r : F) : Cpx F := ⟨r, fZero⟩
def add (z w : Cpx F) : Cpx F := ⟨fAdd z.re w.re, fAdd z.im w.im⟩
def neg (z : Cpx F) : Cpx F := ⟨fNeg z.re, fNeg z.im⟩
def sub (z w : Cpx F) : Cpx F := add z (neg w)
def mul (z w : Cpx F) : Cpx F :=
  ⟨fSub (fMul z.re w.re) (fMul z.im w.im), fAdd (fMul z.re w.im) (fMul z.im w.re)⟩
def conj (z : Cpx F) : Cpx F := ⟨z.re, fNeg z.im⟩
def normSq (z : Cpx F) : F := fAdd (fMul z.re z.re) (fMul z.im z.im)
def cpxAbs (z : Cpx F) : F := fSqrt (normSq z)
def inv (z : Cpx F) : Cpx F :=
  ⟨fMul z.re (fInv (normSq z)), fMul (fNeg z.im) (fInv (normSq z))⟩

omit [OrderedSqrtField F] in
theorem ext {z w : Cpx F} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp at hr hi; subst hr; subst hi; rfl

theorem add_comm (z w : Cpx F) : add z w = add w z :=
  ext (OSF.add_comm _ _) (OSF.add_comm _ _)

theorem add_assoc (a b c : Cpx F) : add (add a b) c = add a (add b c) :=
  ext (OSF.add_assoc _ _ _) (OSF.add_assoc _ _ _)

theorem zero_add (z : Cpx F) : add zero z = z :=
  ext (OSF.zero_add _) (OSF.zero_add _)

theorem add_zero (z : Cpx F) : add z zero = z :=
  ext (OSF.add_zero _) (OSF.add_zero _)

theorem add_neg_cancel (z : Cpx F) : add z (neg z) = zero :=
  ext (OSF.add_neg_cancel _) (OSF.add_neg_cancel _)

theorem neg_add_cancel (z : Cpx F) : add (neg z) z = zero :=
  ext (OSF.neg_add_cancel _) (OSF.neg_add_cancel _)

theorem neg_neg (z : Cpx F) : neg (neg z) = z :=
  ext (OSF.neg_neg _) (OSF.neg_neg _)

theorem neg_add (z w : Cpx F) : neg (add z w) = add (neg z) (neg w) :=
  ext (OSF.neg_add _ _) (OSF.neg_add _ _)

theorem sub_self (z : Cpx F) : sub z z = zero := add_neg_cancel z

theorem sub_add_cancel (z w : Cpx F) : add (sub z w) w = z := by
  rw [sub, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (z w : Cpx F) : sub (add z w) w = z := by
  rw [sub, add_assoc, add_neg_cancel, add_zero]

theorem mul_comm (z w : Cpx F) : mul z w = mul w z := by
  apply ext
  · show fSub (fMul z.re w.re) (fMul z.im w.im) = fSub (fMul w.re z.re) (fMul w.im z.im)
    rw [OSF.mul_comm z.re w.re, OSF.mul_comm z.im w.im]
  · show fAdd (fMul z.re w.im) (fMul z.im w.re) = fAdd (fMul w.re z.im) (fMul w.im z.re)
    rw [OSF.mul_comm z.re w.im, OSF.mul_comm z.im w.re, OSF.add_comm]

theorem one_mul (z : Cpx F) : mul one z = z := by
  apply ext
  · show fSub (fMul fOne z.re) (fMul fZero z.im) = z.re
    rw [OSF.one_mul, OSF.zero_mul, OSF.sub_zero]
  · show fAdd (fMul fOne z.im) (fMul fZero z.re) = z.im
    rw [OSF.one_mul, OSF.zero_mul, OSF.add_zero]

theorem mul_one (z : Cpx F) : mul z one = z := by rw [mul_comm, one_mul]

theorem zero_mul (z : Cpx F) : mul zero z = zero := by
  apply ext
  · show fSub (fMul fZero z.re) (fMul fZero z.im) = fZero
    rw [OSF.zero_mul, OSF.zero_mul, OSF.sub_self]
  · show fAdd (fMul fZero z.im) (fMul fZero z.re) = fZero
    rw [OSF.zero_mul, OSF.zero_mul, OSF.add_zero]

theorem mul_zero (z : Cpx F) : mul z zero = zero := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Cpx F) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply ext
  · show fSub (fMul a.re (fAdd b.re c.re)) (fMul a.im (fAdd b.im c.im)) =
         fAdd (fSub (fMul a.re b.re) (fMul a.im b.im)) (fSub (fMul a.re c.re) (fMul a.im c.im))
    rw [OSF.left_distrib, OSF.left_distrib, OSF.sub_def, OSF.sub_def, OSF.sub_def, OSF.neg_add,
        OSF.add_assoc, ← OSF.add_assoc (fMul a.re c.re),
        OSF.add_comm (fMul a.re c.re) (fNeg (fMul a.im b.im)),
        OSF.add_assoc (fNeg (fMul a.im b.im)), ← OSF.add_assoc]
  · show fAdd (fMul a.re (fAdd b.im c.im)) (fMul a.im (fAdd b.re c.re)) =
         fAdd (fAdd (fMul a.re b.im) (fMul a.im b.re)) (fAdd (fMul a.re c.im) (fMul a.im c.re))
    rw [OSF.left_distrib, OSF.left_distrib, OSF.add_assoc, ← OSF.add_assoc (fMul a.re c.im),
        OSF.add_comm (fMul a.re c.im) (fMul a.im b.re),
        OSF.add_assoc (fMul a.im b.re), ← OSF.add_assoc]

theorem right_distrib (a b c : Cpx F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : Cpx F) : mul (mul a b) c = mul a (mul b c) := by
  apply ext
  · show fSub (fMul (fSub (fMul a.re b.re) (fMul a.im b.im)) c.re)
              (fMul (fAdd (fMul a.re b.im) (fMul a.im b.re)) c.im) =
         fSub (fMul a.re (fSub (fMul b.re c.re) (fMul b.im c.im)))
              (fMul a.im (fAdd (fMul b.re c.im) (fMul b.im c.re)))
    rw [OSF.sub_mul, OSF.right_distrib, OSF.mul_sub, OSF.left_distrib]
    simp only [OSF.sub_def, OSF.neg_add, OSF.mul_assoc, OSF.add_assoc]
    congr 1
    rw [← OSF.add_assoc,
        OSF.add_comm (fNeg (fMul a.im (fMul b.im c.re))) (fNeg (fMul a.re (fMul b.im c.im))),
        OSF.add_assoc, OSF.add_comm (fNeg (fMul a.im (fMul b.im c.re)))]
  · show fAdd (fMul (fSub (fMul a.re b.re) (fMul a.im b.im)) c.im)
              (fMul (fAdd (fMul a.re b.im) (fMul a.im b.re)) c.re) =
         fAdd (fMul a.re (fAdd (fMul b.re c.im) (fMul b.im c.re)))
              (fMul a.im (fSub (fMul b.re c.re) (fMul b.im c.im)))
    rw [OSF.sub_mul, OSF.right_distrib, OSF.left_distrib, OSF.mul_sub]
    simp only [OSF.sub_def, OSF.mul_assoc, OSF.add_assoc]
    congr 1
    rw [OSF.add_comm (fNeg (fMul a.im (fMul b.im c.im))), OSF.add_assoc]

theorem mul_neg (z w : Cpx F) : mul z (neg w) = neg (mul z w) := by
  apply ext
  · show fSub (fMul z.re (fNeg w.re)) (fMul z.im (fNeg w.im)) =
         fNeg (fSub (fMul z.re w.re) (fMul z.im w.im))
    simp only [OSF.sub_def, OSF.mul_neg, OSF.neg_add, OSF.neg_neg]
  · show fAdd (fMul z.re (fNeg w.im)) (fMul z.im (fNeg w.re)) =
         fNeg (fAdd (fMul z.re w.im) (fMul z.im w.re))
    rw [OSF.mul_neg, OSF.mul_neg, OSF.neg_add]

theorem neg_mul (z w : Cpx F) : mul (neg z) w = neg (mul z w) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : Cpx F) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  rw [sub, left_distrib, mul_neg]; rfl

theorem sub_mul (a b c : Cpx F) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [sub, right_distrib, neg_mul]; rfl

theorem conj_conj (z : Cpx F) : conj (conj z) = z := ext rfl (OSF.neg_neg z.im)
theorem conj_zero : conj (zero (F := F)) = zero := ext rfl OSF.neg_zero
theorem conj_one : conj (one (F := F)) = one := ext rfl OSF.neg_zero
theorem conj_ofReal (r : F) : conj (ofReal r) = ofReal r := ext rfl OSF.neg_zero
theorem conj_add (z w : Cpx F) : conj (add z w) = add (conj z) (conj w) := ext rfl (OSF.neg_add z.im w.im)
theorem conj_neg (z : Cpx F) : conj (neg z) = neg (conj z) := ext rfl rfl
theorem conj_sub (z w : Cpx F) : conj (sub z w) = sub (conj z) (conj w) := by
  rw [sub, conj_add, conj_neg]; rfl

theorem conj_mul (z w : Cpx F) : conj (mul z w) = mul (conj z) (conj w) := by
  apply ext
  · show fSub (fMul z.re w.re) (fMul z.im w.im) =
         fSub (fMul z.re w.re) (fMul (fNeg z.im) (fNeg w.im))
    rw [OSF.neg_mul_neg]
  · show fNeg (fAdd (fMul z.re w.im) (fMul z.im w.re)) =
         fAdd (fMul z.re (fNeg w.im)) (fMul (fNeg z.im) w.re)
    rw [OSF.neg_add, OSF.mul_neg, OSF.neg_mul]

theorem mul_conj (z : Cpx F) : mul z (conj z) = ofReal (normSq z) := by
  apply ext
  · show fSub (fMul z.re z.re) (fMul z.im (fNeg z.im)) = fAdd (fMul z.re z.re) (fMul z.im z.im)
    simp only [OSF.sub_def, OSF.mul_neg, OSF.neg_neg]
  · show fAdd (fMul z.re (fNeg z.im)) (fMul z.im z.re) = fZero
    rw [OSF.mul_neg, OSF.mul_comm z.im z.re, OSF.neg_add_cancel]

theorem conj_mul_self (z : Cpx F) : mul (conj z) z = ofReal (normSq z) := by
  rw [mul_comm, mul_conj]

theorem normSq_nonneg (z : Cpx F) : fLe fZero (normSq z) :=
  OSF.add_nonneg (OSF.sq_nonneg z.re) (OSF.sq_nonneg z.im)

theorem normSq_eq_zero {z : Cpx F} : normSq z = fZero ↔ z = zero := by
  constructor
  · intro h
    have hre_le : fLe (fMul z.re z.re) fZero := by
      have h1 := OSF.add_le_add_left (OSF.sq_nonneg z.im) (fMul z.re z.re)
      rw [OSF.add_zero] at h1; exact h ▸ h1
    have hre_sq : fMul z.re z.re = fZero := OSF.le_antisymm hre_le (OSF.sq_nonneg z.re)
    have hre : z.re = fZero := by
      cases OSF.mul_eq_zero hre_sq with | inl h1 => exact h1 | inr h1 => exact h1
    have him_sq : fMul z.im z.im = fZero := by
      unfold normSq at h; rw [hre_sq, OSF.zero_add] at h; exact h
    have him : z.im = fZero := by
      cases OSF.mul_eq_zero him_sq with | inl h1 => exact h1 | inr h1 => exact h1
    exact ext hre him
  · intro h; rw [h]; unfold normSq zero; simp only [OSF.mul_zero, OSF.add_zero]

theorem normSq_conj (z : Cpx F) : normSq (conj z) = normSq z := by
  unfold normSq conj; simp only [OSF.neg_mul_neg]

theorem normSq_neg (z : Cpx F) : normSq (neg z) = normSq z := by
  unfold normSq neg; simp only [OSF.neg_mul_neg]

theorem ofReal_add (a b : F) : ofReal (fAdd a b) = add (ofReal a) (ofReal b) :=
  ext rfl (OSF.add_zero fZero).symm

theorem ofReal_mul (a b : F) : ofReal (fMul a b) = mul (ofReal a) (ofReal b) := by
  apply ext
  · show fMul a b = fSub (fMul a b) (fMul fZero fZero)
    rw [OSF.mul_zero, OSF.sub_zero]
  · show fZero = fAdd (fMul a fZero) (fMul fZero b)
    rw [OSF.mul_zero, OSF.zero_mul, OSF.add_zero]

theorem normSq_mul (z w : Cpx F) : normSq (mul z w) = fMul (normSq z) (normSq w) := by
  have h : ofReal (normSq (mul z w)) = ofReal (fMul (normSq z) (normSq w)) := by
    calc ofReal (normSq (mul z w))
        = mul (mul z w) (conj (mul z w)) := (mul_conj _).symm
      _ = mul (mul z w) (mul (conj z) (conj w)) := by rw [conj_mul]
      _ = mul (mul z (conj z)) (mul w (conj w)) := by
          rw [mul_assoc, ← mul_assoc w (conj z), mul_comm w (conj z),
              mul_assoc (conj z), ← mul_assoc]
      _ = mul (ofReal (normSq z)) (ofReal (normSq w)) := by rw [mul_conj, mul_conj]
      _ = ofReal (fMul (normSq z) (normSq w)) := (ofReal_mul _ _).symm
  exact congrArg Cpx.re h

theorem mul_inv_cancel {z : Cpx F} (hz : z ≠ zero) : mul z (inv z) = one := by
  have hns : normSq z ≠ fZero := fun h => hz (normSq_eq_zero.mp h)
  have hinv : inv z = mul (conj z) (ofReal (fInv (normSq z))) := by
    apply ext
    · show fMul z.re (fInv (normSq z)) = fSub (fMul z.re (fInv (normSq z))) (fMul (fNeg z.im) fZero)
      rw [OSF.mul_zero, OSF.sub_zero]
    · show fMul (fNeg z.im) (fInv (normSq z)) = fAdd (fMul z.re fZero) (fMul (fNeg z.im) (fInv (normSq z)))
      rw [OSF.mul_zero, OSF.zero_add]
  rw [hinv, ← mul_assoc, mul_conj, ← ofReal_mul, OSF.mul_inv_cancel hns]
  rfl

theorem cpxAbs_nonneg (z : Cpx F) : fLe fZero (cpxAbs z) := OSF.sqrt_nonneg (normSq_nonneg z)
theorem cpxAbs_sq (z : Cpx F) : fMul (cpxAbs z) (cpxAbs z) = normSq z := OSF.sq_sqrt (normSq_nonneg z)

theorem cpxAbs_eq_zero {z : Cpx F} : cpxAbs z = fZero ↔ z = zero := by
  rw [cpxAbs, OSF.sqrt_eq_zero (normSq_nonneg z), normSq_eq_zero]

theorem cpxAbs_zero : cpxAbs (zero (F := F)) = fZero := cpxAbs_eq_zero.mpr rfl

theorem cpxAbs_one : cpxAbs (one (F := F)) = fOne := by
  unfold cpxAbs normSq one
  rw [OSF.mul_one, OSF.mul_zero, OSF.add_zero]
  exact OSF.sqrt_one

theorem cpxAbs_conj (z : Cpx F) : cpxAbs (conj z) = cpxAbs z := by unfold cpxAbs; rw [normSq_conj]
theorem cpxAbs_neg (z : Cpx F) : cpxAbs (neg z) = cpxAbs z := by unfold cpxAbs; rw [normSq_neg]

theorem cpxAbs_mul (z w : Cpx F) : cpxAbs (mul z w) = fMul (cpxAbs z) (cpxAbs w) := by
  unfold cpxAbs; rw [normSq_mul, OSF.sqrt_mul (normSq_nonneg z) (normSq_nonneg w)]

theorem cpxAbs_ofReal (r : F) : cpxAbs (ofReal r) = fAbs r := by
  unfold cpxAbs normSq ofReal fAbs; simp only [OSF.mul_zero, OSF.add_zero]

theorem re_le_cpxAbs (z : Cpx F) : fLe z.re (cpxAbs z) := by
  have h1 : fLe (fMul z.re z.re) (normSq z) := by
    have h := OSF.add_le_add_left (OSF.sq_nonneg z.im) (fMul z.re z.re)
    rw [OSF.add_zero] at h; exact h
  exact OSF.le_trans (OSF.le_abs z.re) (OSF.sqrt_mono (OSF.sq_nonneg z.re) h1)

theorem cpxAbs_add (z w : Cpx F) : fLe (cpxAbs (add z w)) (fAdd (cpxAbs z) (cpxAbs w)) := by
  apply (OSF.sq_le_sq_iff (cpxAbs_nonneg _) (OSF.add_nonneg (cpxAbs_nonneg z) (cpxAbs_nonneg w))).mp
  rw [cpxAbs_sq]
  have h1 : ofReal (normSq (add z w)) =
      add (add (ofReal (normSq z)) (ofReal (normSq w)))
          (add (mul z (conj w)) (mul w (conj z))) := by
    calc ofReal (normSq (add z w))
        = mul (add z w) (conj (add z w)) := (mul_conj _).symm
      _ = mul (add z w) (add (conj z) (conj w)) := by rw [conj_add]
      _ = add (mul z (add (conj z) (conj w))) (mul w (add (conj z) (conj w))) := right_distrib _ _ _
      _ = add (add (mul z (conj z)) (mul z (conj w))) (add (mul w (conj z)) (mul w (conj w))) := by
          rw [left_distrib, left_distrib]
      _ = add (add (mul z (conj z)) (mul w (conj w))) (add (mul z (conj w)) (mul w (conj z))) := by
          rw [add_assoc, ← add_assoc (mul z (conj w)), add_comm (mul z (conj w)) (mul w (conj z)),
              add_assoc (mul w (conj z)), add_comm (mul z (conj w)) (mul w (conj w)),
              ← add_assoc (mul w (conj z)), add_comm (mul w (conj z)) (mul w (conj w)),
              add_assoc (mul w (conj w)), ← add_assoc (mul z (conj z)),
              add_comm (mul w (conj z)) (mul z (conj w))]
      _ = add (add (ofReal (normSq z)) (ofReal (normSq w)))
              (add (mul z (conj w)) (mul w (conj z))) := by rw [mul_conj, mul_conj]
  have hre_eq : (mul w (conj z)).re = (mul z (conj w)).re := by
    have hconj : conj (mul z (conj w)) = mul w (conj z) := by
      rw [conj_mul, conj_conj, mul_comm]
    rw [← hconj]; rfl
  have hlhs : normSq (add z w) =
      fAdd (fAdd (normSq z) (normSq w)) (fAdd (mul z (conj w)).re (mul z (conj w)).re) := by
    have hre := congrArg Cpx.re h1
    simpa [ofReal, add, hre_eq] using hre
  have hrhs : fMul (fAdd (cpxAbs z) (cpxAbs w)) (fAdd (cpxAbs z) (cpxAbs w)) =
      fAdd (fAdd (normSq z) (normSq w))
           (fAdd (fMul (cpxAbs z) (cpxAbs w)) (fMul (cpxAbs z) (cpxAbs w))) := by
    rw [OSF.left_distrib, OSF.right_distrib, OSF.right_distrib,
        cpxAbs_sq, cpxAbs_sq, OSF.mul_comm (cpxAbs w) (cpxAbs z),
        OSF.add_assoc, ← OSF.add_assoc (fMul (cpxAbs z) (cpxAbs w)),
        OSF.add_comm (fAdd (fMul (cpxAbs z) (cpxAbs w)) (fMul (cpxAbs z) (cpxAbs w))) (normSq w),
        ← OSF.add_assoc]
  rw [hlhs, hrhs]
  have hbound : fLe (mul z (conj w)).re (fMul (cpxAbs z) (cpxAbs w)) := by
    have h2 := re_le_cpxAbs (mul z (conj w))
    rw [cpxAbs_mul, cpxAbs_conj] at h2; exact h2
  exact OSF.add_le_add_left (OSF.add_le_add hbound hbound) _

theorem cpxAbs_sub_symm (z w : Cpx F) : cpxAbs (sub z w) = cpxAbs (sub w z) := by
  have h : sub w z = neg (sub z w) := by
    apply ext
    · show fSub w.re z.re = fNeg (fSub z.re w.re); exact (OSF.neg_sub z.re w.re).symm
    · show fSub w.im z.im = fNeg (fSub z.im w.im); exact (OSF.neg_sub z.im w.im).symm
  rw [h, cpxAbs_neg]

/-! Finite sums and powers in Cpx F -/

def finSumCpx : {n : Nat} → (Fin n → Cpx F) → Cpx F
  | 0, _ => zero
  | _ + 1, f => add (f 0) (finSumCpx (fun i => f i.succ))

theorem finSumCpx_zero (n : Nat) : finSumCpx (fun _ : Fin n => (zero : Cpx F)) = zero := by
  induction n with
  | zero => rfl
  | succ k ih => unfold finSumCpx; rw [ih, add_zero]

theorem finSumCpx_congr {n : Nat} {f g : Fin n → Cpx F} (h : ∀ i, f i = g i) :
    finSumCpx f = finSumCpx g := by
  induction n with
  | zero => rfl
  | succ k ih => unfold finSumCpx; rw [h 0, ih (fun i => h i.succ)]

theorem finSumCpx_add {n : Nat} (f g : Fin n → Cpx F) :
    finSumCpx (fun i => add (f i) (g i)) = add (finSumCpx f) (finSumCpx g) := by
  induction n with
  | zero => exact (add_zero zero).symm
  | succ k ih =>
    unfold finSumCpx
    rw [ih (fun i => f i.succ) (fun i => g i.succ),
        add_assoc, ← add_assoc (g 0),
        add_comm (g 0) (finSumCpx (fun i => f i.succ)),
        add_assoc (finSumCpx (fun i => f i.succ)), ← add_assoc]

theorem finSumCpx_mul_left {n : Nat} (c : Cpx F) (f : Fin n → Cpx F) :
    mul c (finSumCpx f) = finSumCpx (fun i => mul c (f i)) := by
  induction n with
  | zero => exact mul_zero c
  | succ k ih => unfold finSumCpx; rw [left_distrib, ih (fun i => f i.succ)]

theorem finSumCpx_mul_right {n : Nat} (f : Fin n → Cpx F) (c : Cpx F) :
    mul (finSumCpx f) c = finSumCpx (fun i => mul (f i) c) := by
  rw [mul_comm, finSumCpx_mul_left]
  exact finSumCpx_congr (fun i => mul_comm c (f i))

theorem finSumCpx_conj {n : Nat} (f : Fin n → Cpx F) :
    conj (finSumCpx f) = finSumCpx (fun i => conj (f i)) := by
  induction n with
  | zero => exact conj_zero
  | succ k ih => unfold finSumCpx; rw [conj_add, ih (fun i => f i.succ)]

theorem finSumCpx_neg {n : Nat} (f : Fin n → Cpx F) :
    neg (finSumCpx f) = finSumCpx (fun i => neg (f i)) := by
  induction n with
  | zero => exact ext OSF.neg_zero OSF.neg_zero
  | succ k ih => unfold finSumCpx; rw [neg_add, ih (fun i => f i.succ)]

theorem finSumCpx_swap {m n : Nat} (f : Fin m → Fin n → Cpx F) :
    finSumCpx (fun i => finSumCpx (fun j => f i j)) =
    finSumCpx (fun j => finSumCpx (fun i => f i j)) := by
  induction m with
  | zero => exact (finSumCpx_zero n).symm
  | succ k ih =>
    change add (finSumCpx (fun j => f 0 j)) (finSumCpx (fun i => finSumCpx (fun j => f i.succ j))) =
           finSumCpx (fun j => add (f 0 j) (finSumCpx (fun i => f i.succ j)))
    rw [ih (fun i j => f i.succ j), finSumCpx_add]

theorem finSumCpx_single {n : Nat} (k : Fin n) (v : Cpx F) :
    finSumCpx (fun i : Fin n => if i = k then v else zero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    change add (if (0 : Fin (m + 1)) = k then v else zero)
               (finSumCpx (fun i : Fin m => if i.succ = k then v else zero)) = v
    cases k using Fin.cases with
    | zero =>
      simp only [ite_true]
      have h0 : finSumCpx (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then v else zero) = zero := by
        rw [finSumCpx_congr (g := fun _ => zero)]
        · exact finSumCpx_zero m
        · intro i
          have hne : i.succ ≠ (0 : Fin (m + 1)) := by
            intro h; have := congrArg Fin.val h; exact Nat.succ_ne_zero i.val this
          simp [hne]
      rw [h0, add_zero]
    | succ j =>
      have hne0 : (0 : Fin (m + 1)) ≠ j.succ := by
        intro h; have := congrArg Fin.val h; exact Nat.succ_ne_zero j.val this.symm
      simp only [hne0, ite_false, zero_add]
      have hcongr : finSumCpx (fun i : Fin m => if i.succ = j.succ then v else zero) =
          finSumCpx (fun i : Fin m => if i = j then v else zero) := by
        apply finSumCpx_congr; intro i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.succ ≠ j.succ := fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp [hij, hne]
      rw [hcongr, ih j]

theorem finSumCpx_const {n : Nat} (c : Cpx F) :
    finSumCpx (fun _ : Fin n => c) = mul (ofReal (natCast n)) c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ k ih =>
    change add c (finSumCpx (fun _ : Fin k => c)) = mul (ofReal (fAdd (natCast k) fOne)) c
    rw [ih, ofReal_add, right_distrib]
    change add c (mul (ofReal (natCast k)) c) = add (mul (ofReal (natCast k)) c) (mul one c)
    rw [one_mul, add_comm]

theorem finSumCpx_bij {n : Nat} (σ : Fin n → Fin n) (σinv : Fin n → Fin n)
    (h1 : ∀ i, σinv (σ i) = i) (h2 : ∀ i, σ (σinv i) = i) (f : Fin n → Cpx F) :
    finSumCpx (fun i => f (σ i)) = finSumCpx f := by
  have hdelta : ∀ i : Fin n, f (σ i) = finSumCpx (fun j : Fin n => if j = σ i then f j else zero) := by
    intro i; symm
    have hcongr : finSumCpx (fun j : Fin n => if j = σ i then f j else zero) =
        finSumCpx (fun j : Fin n => if j = σ i then f (σ i) else zero) := by
      apply finSumCpx_congr; intro j; by_cases h : j = σ i <;> simp [h]
    rw [hcongr, finSumCpx_single]
  calc finSumCpx (fun i => f (σ i))
      = finSumCpx (fun i => finSumCpx (fun j => if j = σ i then f j else zero)) :=
        finSumCpx_congr hdelta
    _ = finSumCpx (fun j => finSumCpx (fun i => if j = σ i then f j else zero)) :=
        finSumCpx_swap _
    _ = finSumCpx f := by
        apply finSumCpx_congr; intro j
        have hcongr : finSumCpx (fun i => if j = σ i then f j else zero) =
            finSumCpx (fun i => if i = σinv j then f j else zero) := by
          apply finSumCpx_congr; intro i
          have hiff : j = σ i ↔ i = σinv j :=
            ⟨fun h => by rw [h, h1], fun h => by rw [h, h2]⟩
          split
          · next h1 =>
            split
            · rfl
            · next h2 => exact absurd (hiff.mp h1) h2
          · next h1 =>
            split
            · next h2 => exact absurd (hiff.mpr h2) h1
            · rfl
        rw [hcongr, finSumCpx_single]

def cpxPow (z : Cpx F) : Nat → Cpx F
  | 0 => one
  | k + 1 => mul z (cpxPow z k)

theorem cpxPow_zero (z : Cpx F) : cpxPow z 0 = one := rfl
theorem cpxPow_succ (z : Cpx F) (k : Nat) : cpxPow z (k + 1) = mul z (cpxPow z k) := rfl

theorem cpxPow_add (z : Cpx F) (a b : Nat) :
    cpxPow z (a + b) = mul (cpxPow z a) (cpxPow z b) := by
  induction a with
  | zero => rw [Nat.zero_add, cpxPow_zero, one_mul]
  | succ k ih => rw [Nat.succ_add, cpxPow_succ, cpxPow_succ, ih, mul_assoc]

theorem cpxPow_mul (z : Cpx F) (a b : Nat) :
    cpxPow z (a * b) = cpxPow (cpxPow z a) b := by
  induction b with
  | zero => rw [Nat.mul_zero, cpxPow_zero, cpxPow_zero]
  | succ k ih => rw [Nat.mul_succ, cpxPow_add, cpxPow_succ, ih, mul_comm]

theorem cpxPow_conj (z : Cpx F) (k : Nat) :
    conj (cpxPow z k) = cpxPow (conj z) k := by
  induction k with
  | zero => exact conj_one
  | succ m ih => rw [cpxPow_succ, cpxPow_succ, conj_mul, ih]

theorem cpxPow_one (k : Nat) : cpxPow (one (F := F)) k = one := by
  induction k with
  | zero => rfl
  | succ m ih => rw [cpxPow_succ, one_mul, ih]

/-! Primitive n-th root of unity and geometric sum orthogonality -/

structure PrimRoot (F : Type) [OrderedSqrtField F] (n : Nat) (ω : Cpx F) : Prop where
  hn : 0 < n
  normSq_one : normSq ω = fOne
  pow_n : cpxPow ω n = one
  prim : ∀ k, 0 < k → k < n → cpxPow ω k ≠ one

theorem primRoot_conj_mul {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) :
    mul ω (conj ω) = one := by
  rw [mul_conj, hω.normSq_one]; rfl

theorem primRoot_pow_mod {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) (k : Nat) :
    cpxPow ω (k % n) = cpxPow ω k := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  have hrhs : cpxPow ω (n * (k / n) + k % n) = cpxPow ω (k % n) := by
    rw [cpxPow_add, cpxPow_mul, hω.pow_n, cpxPow_one, one_mul]
  rw [← hrhs, ← hdiv]

theorem primRoot_pow_conj {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) (k : Nat) :
    cpxPow (conj ω) k = cpxPow ω ((n - k % n) % n) := by
  have h1 : mul (cpxPow ω (k % n)) (cpxPow (conj ω) k) = one := by
    rw [primRoot_pow_mod hω k, ← cpxPow_conj]
    induction k with
    | zero => rw [cpxPow_zero, conj_one, mul_one]
    | succ m ih =>
      rw [cpxPow_succ, conj_mul]
      calc mul (mul ω (cpxPow ω m)) (mul (conj ω) (conj (cpxPow ω m)))
          = mul (mul ω (conj ω)) (mul (cpxPow ω m) (conj (cpxPow ω m))) := by
            rw [mul_assoc, ← mul_assoc (cpxPow ω m) (conj ω),
                mul_comm (cpxPow ω m) (conj ω), mul_assoc (conj ω), ← mul_assoc]
        _ = mul one one := by rw [primRoot_conj_mul hω, ih]
        _ = one := mul_one one
  have h2 : mul (cpxPow ω (k % n)) (cpxPow ω ((n - k % n) % n)) = one := by
    rw [primRoot_pow_mod hω (n - k % n), ← cpxPow_add]
    have hlt : k % n < n := Nat.mod_lt k hω.hn
    rw [Nat.add_sub_of_le (Nat.le_of_lt hlt), hω.pow_n]
  have h3 := congrArg (mul (cpxPow (conj ω) k)) h2
  rw [← mul_assoc, mul_comm (cpxPow (conj ω) k) (cpxPow ω (k % n)), h1, one_mul, mul_one] at h3
  exact h3.symm

theorem geom_sum_omega {n : Nat} {ω : Cpx F} (hω : PrimRoot F n ω) (m : Nat) :
    finSumCpx (fun k : Fin n => cpxPow ω (m * k.val)) =
    if m % n = 0 then ofReal (natCast n) else zero := by
  by_cases hdiv : m % n = 0
  · simp only [hdiv, ite_true]
    have hconst : ∀ k : Fin n, cpxPow ω (m * k.val) = one := by
      intro k
      rw [← primRoot_pow_mod hω (m * k.val)]
      have hmod : (m * k.val) % n = 0 := by
        rw [Nat.mul_mod, hdiv, Nat.zero_mul, Nat.zero_mod]
      rw [hmod]; rfl
    rw [finSumCpx_congr hconst, finSumCpx_const, mul_one]
  · simp only [hdiv, ite_false]
    let r := cpxPow ω m
    have hr_ne : r ≠ one := by
      show cpxPow ω m ≠ one
      rw [← primRoot_pow_mod hω m]
      exact hω.prim (m % n) (Nat.pos_of_ne_zero hdiv) (Nat.mod_lt m hω.hn)
    let S := finSumCpx (fun k : Fin n => cpxPow ω (m * k.val))
    have hshift : mul r S = S := by
      change mul (cpxPow ω m) (finSumCpx (fun k : Fin n => cpxPow ω (m * k.val))) =
             finSumCpx (fun k : Fin n => cpxPow ω (m * k.val))
      rw [finSumCpx_mul_left]
      have hcongr : finSumCpx (fun k : Fin n => mul (cpxPow ω m) (cpxPow ω (m * k.val))) =
          finSumCpx (fun k : Fin n => cpxPow ω (m * ((k.val + 1) % n))) := by
        apply finSumCpx_congr; intro k
        rw [← cpxPow_add, ← primRoot_pow_mod hω (m + m * k.val),
            ← primRoot_pow_mod hω (m * ((k.val + 1) % n))]
        have hmod : (m + m * k.val) % n = (m * ((k.val + 1) % n)) % n := by
          have h1 : m + m * k.val = m * (k.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
          rw [h1, Nat.mul_mod m (k.val + 1) n, Nat.mul_mod m ((k.val + 1) % n) n, Nat.mod_mod]
        rw [hmod]
      rw [hcongr]
      exact finSumCpx_bij
        (fun k => ⟨(k.val + 1) % n, Nat.mod_lt _ hω.hn⟩)
        (fun k => ⟨(k.val + n - 1) % n, Nat.mod_lt _ hω.hn⟩)
        (fun k => by
          apply Fin.ext; dsimp only
          have hk := k.isLt
          by_cases hlast : k.val + 1 = n
          · rw [hlast, Nat.mod_self, Nat.zero_add]
            have h1 : n - 1 = k.val := by omega
            rw [h1, Nat.mod_eq_of_lt hk]
          · have hlt : k.val + 1 < n := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have h1 : k.val + 1 + n - 1 = k.val + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk])
        (fun k => by
          apply Fin.ext; dsimp only
          have hk := k.isLt
          by_cases h0 : k.val = 0
          · rw [h0, Nat.zero_add]
            have hlt : n - 1 < n := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have h1 : n - 1 + 1 = n := by omega
            rw [h1, Nat.mod_self]
          · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
            have hlt : k.val - 1 < n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
            have h2 : k.val - 1 + 1 = k.val := by omega
            rw [h2, Nat.mod_eq_of_lt hk])
        (fun k => cpxPow ω (m * k.val))
    have hmul_zero : mul (sub r one) S = zero := by
      rw [sub_mul, one_mul, hshift, sub_self]
    have hne : sub r one ≠ zero := by
      intro h
      have h1 := congrArg (fun x => add x one) h
      rw [sub_add_cancel, zero_add] at h1
      exact hr_ne h1
    have hfin := congrArg (mul (inv (sub r one))) hmul_zero
    rw [← mul_assoc, mul_comm (inv (sub r one)), mul_inv_cancel hne, one_mul, mul_zero] at hfin
    exact hfin

end Cpx

/-! ## Section 3: n-Cyclic Refined Neutrosophic *-Algebra K_n(I) and Spectral Calculus -/

structure CyclicRing (F : Type) (n : Nat) where
  base : Cpx F
  coeff : Fin n → Cpx F

namespace CyclicRing

open OSF Cpx

variable {F : Type} [OrderedSqrtField F] {n : Nat}

omit [OrderedSqrtField F] in
theorem ext {x y : CyclicRing F n} (hb : x.base = y.base) (hc : ∀ k, x.coeff k = y.coeff k) :
    x = y := by
  cases x; cases y; simp at hb hc; subst hb; congr; funext k; exact hc k

def zero : CyclicRing F n := ⟨Cpx.zero, fun _ => Cpx.zero⟩
def one : CyclicRing F n := ⟨Cpx.one, fun _ => Cpx.zero⟩
def ofCpx (c : Cpx F) : CyclicRing F n := ⟨c, fun _ => Cpx.zero⟩
def ofReal (r : F) : CyclicRing F n := ofCpx (Cpx.ofReal r)

def add (x y : CyclicRing F n) : CyclicRing F n :=
  ⟨Cpx.add x.base y.base, fun k => Cpx.add (x.coeff k) (y.coeff k)⟩

def neg (x : CyclicRing F n) : CyclicRing F n :=
  ⟨Cpx.neg x.base, fun k => Cpx.neg (x.coeff k)⟩

def sub (x y : CyclicRing F n) : CyclicRing F n := add x (neg y)

def cpxSmul (c : Cpx F) (x : CyclicRing F n) : CyclicRing F n :=
  ⟨Cpx.mul c x.base, fun k => Cpx.mul c (x.coeff k)⟩

def mul (x y : CyclicRing F n) : CyclicRing F n :=
  ⟨Cpx.mul x.base y.base, fun k =>
    Cpx.add (Cpx.add (Cpx.mul x.base (y.coeff k)) (Cpx.mul (x.coeff k) y.base))
      (finSumCpx (fun j : Fin n =>
        Cpx.mul (x.coeff j)
          (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)))⟩

/-- Canonical group-ring *-involution: (a_0 + sum_k a_k I_k)* = conj(a_0) + sum_k conj(a_{(n-k) mod n}) I_k. -/
def star (x : CyclicRing F n) : CyclicRing F n :=
  ⟨Cpx.conj x.base, fun k =>
    Cpx.conj (x.coeff ⟨(n - k.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩)⟩

/-- Basis indeterminacy I_k (with index 0 denoting I_n). -/
def Ielem (k : Fin n) : CyclicRing F n :=
  ⟨Cpx.zero, fun j => if j = k then Cpx.one else Cpx.zero⟩

/-! Discrete Fourier Transform characters chi_0 and chi_m -/

def chi0 (x : CyclicRing F n) : Cpx F := x.base

def chiM (ω : Cpx F) (m : Fin n) (x : CyclicRing F n) : Cpx F :=
  Cpx.add x.base (finSumCpx (fun k : Fin n => Cpx.mul (x.coeff k) (cpxPow ω (m.val * k.val))))

theorem chi0_zero : chi0 (zero (F := F) (n := n)) = Cpx.zero := rfl
theorem chi0_one : chi0 (one (F := F) (n := n)) = Cpx.one := rfl
theorem chi0_ofCpx (c : Cpx F) : chi0 (ofCpx (n := n) c) = c := rfl
theorem chi0_add (x y : CyclicRing F n) : chi0 (add x y) = Cpx.add (chi0 x) (chi0 y) := rfl
theorem chi0_neg (x : CyclicRing F n) : chi0 (neg x) = Cpx.neg (chi0 x) := rfl
theorem chi0_sub (x y : CyclicRing F n) : chi0 (sub x y) = Cpx.sub (chi0 x) (chi0 y) := rfl
theorem chi0_mul (x y : CyclicRing F n) : chi0 (mul x y) = Cpx.mul (chi0 x) (chi0 y) := rfl
theorem chi0_star (x : CyclicRing F n) : chi0 (star x) = Cpx.conj (chi0 x) := rfl
theorem chi0_cpxSmul (c : Cpx F) (x : CyclicRing F n) :
    chi0 (cpxSmul c x) = Cpx.mul c (chi0 x) := rfl

theorem chiM_zero (ω : Cpx F) (m : Fin n) : chiM ω m (zero (F := F) (n := n)) = Cpx.zero := by
  unfold chiM zero
  rw [finSumCpx_congr (fun _ => Cpx.zero_mul _), finSumCpx_zero, Cpx.add_zero]

theorem chiM_ofCpx (ω : Cpx F) (m : Fin n) (c : Cpx F) : chiM ω m (ofCpx c) = c := by
  unfold chiM ofCpx
  rw [finSumCpx_congr (fun _ => Cpx.zero_mul _), finSumCpx_zero, Cpx.add_zero]

theorem chiM_one (ω : Cpx F) (m : Fin n) : chiM ω m (one (F := F) (n := n)) = Cpx.one :=
  chiM_ofCpx ω m Cpx.one

theorem chiM_add (ω : Cpx F) (m : Fin n) (x y : CyclicRing F n) :
    chiM ω m (add x y) = Cpx.add (chiM ω m x) (chiM ω m y) := by
  unfold chiM add
  have hsum : finSumCpx (fun k : Fin n => Cpx.mul (Cpx.add (x.coeff k) (y.coeff k)) (cpxPow ω (m.val * k.val))) =
      Cpx.add (finSumCpx (fun k => Cpx.mul (x.coeff k) (cpxPow ω (m.val * k.val))))
              (finSumCpx (fun k => Cpx.mul (y.coeff k) (cpxPow ω (m.val * k.val)))) := by
    rw [finSumCpx_congr (fun k => Cpx.right_distrib _ _ _), finSumCpx_add]
  rw [hsum, Cpx.add_assoc, ← Cpx.add_assoc y.base,
      Cpx.add_comm y.base (finSumCpx (fun k => Cpx.mul (x.coeff k) (cpxPow ω (m.val * k.val)))),
      Cpx.add_assoc (finSumCpx (fun k => Cpx.mul (x.coeff k) (cpxPow ω (m.val * k.val)))),
      ← Cpx.add_assoc]

theorem chiM_neg (ω : Cpx F) (m : Fin n) (x : CyclicRing F n) :
    chiM ω m (neg x) = Cpx.neg (chiM ω m x) := by
  unfold chiM neg
  rw [finSumCpx_congr (fun k => Cpx.neg_mul _ _), ← finSumCpx_neg, Cpx.neg_add]

theorem chiM_sub (ω : Cpx F) (m : Fin n) (x y : CyclicRing F n) :
    chiM ω m (sub x y) = Cpx.sub (chiM ω m x) (chiM ω m y) := by
  rw [sub, chiM_add, chiM_neg]; rfl

theorem chiM_cpxSmul (ω : Cpx F) (m : Fin n) (c : Cpx F) (x : CyclicRing F n) :
    chiM ω m (cpxSmul c x) = Cpx.mul c (chiM ω m x) := by
  unfold chiM cpxSmul
  rw [Cpx.left_distrib, finSumCpx_mul_left]
  congr 1
  exact finSumCpx_congr (fun k => Cpx.mul_assoc c (x.coeff k) _)

theorem chiM_Ielem (ω : Cpx F) (m k : Fin n) :
    chiM ω m (Ielem k) = cpxPow ω (m.val * k.val) := by
  unfold chiM Ielem
  rw [Cpx.zero_add]
  have hcongr : finSumCpx (fun j : Fin n => Cpx.mul (if j = k then Cpx.one else Cpx.zero) (cpxPow ω (m.val * j.val))) =
      finSumCpx (fun j : Fin n => if j = k then cpxPow ω (m.val * k.val) else Cpx.zero) := by
    apply finSumCpx_congr; intro j
    by_cases hj : j = k
    · subst hj; simp only [ite_true, Cpx.one_mul]
    · simp only [hj, ite_false, Cpx.zero_mul]
  rw [hcongr, finSumCpx_single]

theorem chiM_star {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) (x : CyclicRing F n) :
    chiM ω m (star x) = Cpx.conj (chiM ω m x) := by
  unfold chiM star
  rw [Cpx.conj_add, finSumCpx_conj]
  congr 1
  have h1 : finSumCpx (fun k : Fin n =>
      Cpx.mul (Cpx.conj (x.coeff ⟨(n - k.val) % n, Nat.mod_lt _ hω.hn⟩)) (cpxPow ω (m.val * k.val))) =
    finSumCpx (fun k : Fin n =>
      Cpx.conj (Cpx.mul (x.coeff ⟨(n - k.val) % n, Nat.mod_lt _ hω.hn⟩)
        (cpxPow ω (m.val * ((n - k.val) % n))))) := by
    apply finSumCpx_congr; intro k
    rw [Cpx.conj_mul, cpxPow_conj, primRoot_pow_conj hω]
    congr 1
    rw [← primRoot_pow_mod hω (m.val * k.val)]
    have hk := k.isLt
    have hmod : (m.val * k.val) % n = (n - (m.val * ((n - k.val) % n)) % n) % n := by
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · have hsub : (n - k.val) % n = n - k.val := Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        have hsum : m.val * k.val + m.val * (n - k.val) = m.val * n := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hk)]
        have hrem : (m.val * k.val + m.val * (n - k.val)) % n = 0 := by
          rw [hsum, Nat.mul_mod_left]
        have ha : (m.val * k.val) % n < n := Nat.mod_lt _ hω.hn
        have hb : (m.val * (n - k.val)) % n < n := Nat.mod_lt _ hω.hn
        have hadd : ((m.val * k.val) % n + (m.val * (n - k.val)) % n) % n = 0 := by
          rw [← Nat.add_mod, hrem]
        by_cases hb0 : (m.val * (n - k.val)) % n = 0
        · rw [hb0, Nat.sub_zero, Nat.mod_self]
          rw [hb0, Nat.add_zero, Nat.mod_eq_of_lt ha] at hadd; exact hadd
        · have hlt2 : (m.val * k.val) % n + (m.val * (n - k.val)) % n < n + n := by omega
          have hge : n ≤ (m.val * k.val) % n + (m.val * (n - k.val)) % n := by
            by_cases hlt1 : (m.val * k.val) % n + (m.val * (n - k.val)) % n < n
            · rw [Nat.mod_eq_of_lt hlt1] at hadd; omega
            · omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hadd
          have hgoal : n - (m.val * (n - k.val)) % n = (m.val * k.val) % n := by omega
          rw [hgoal, Nat.mod_eq_of_lt ha]
    rw [hmod]
  rw [h1]
  exact finSumCpx_bij
    (fun k => ⟨(n - k.val) % n, Nat.mod_lt _ hω.hn⟩)
    (fun k => ⟨(n - k.val) % n, Nat.mod_lt _ hω.hn⟩)
    (fun k => by
      apply Fin.ext; dsimp only; have hk := k.isLt
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · rw [Nat.mod_eq_of_lt (by omega : n - k.val < n)]
        have h2 : n - (n - k.val) = k.val := by omega
        rw [h2, Nat.mod_eq_of_lt hk])
    (fun k => by
      apply Fin.ext; dsimp only; have hk := k.isLt
      by_cases hk0 : k.val = 0
      · simp [hk0]
      · rw [Nat.mod_eq_of_lt (by omega : n - k.val < n)]
        have h2 : n - (n - k.val) = k.val := by omega
        rw [h2, Nat.mod_eq_of_lt hk])
    (fun k => Cpx.conj (Cpx.mul (x.coeff k) (cpxPow ω (m.val * k.val))))

theorem chiM_mul {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) (x y : CyclicRing F n) :
    chiM ω m (mul x y) = Cpx.mul (chiM ω m x) (chiM ω m y) := by
  unfold chiM mul
  dsimp only
  -- Expand RHS = x.base*y.base + x.base*Sy + Sx*y.base + Sx*Sy
  let Sx := finSumCpx (fun k : Fin n => Cpx.mul (x.coeff k) (cpxPow ω (m.val * k.val)))
  let Sy := finSumCpx (fun k : Fin n => Cpx.mul (y.coeff k) (cpxPow ω (m.val * k.val)))
  have hconv : finSumCpx (fun k : Fin n =>
      Cpx.mul (finSumCpx (fun j : Fin n =>
        Cpx.mul (x.coeff j) (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩)))
        (cpxPow ω (m.val * k.val))) = Cpx.mul Sx Sy := by
    rw [finSumCpx_congr (fun k => finSumCpx_mul_right _ _), finSumCpx_swap]
    have hinner : ∀ j : Fin n,
        finSumCpx (fun k : Fin n =>
          Cpx.mul (Cpx.mul (x.coeff j) (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩))
            (cpxPow ω (m.val * k.val))) =
        Cpx.mul (Cpx.mul (x.coeff j) (cpxPow ω (m.val * j.val))) Sy := by
      intro j
      have hreidx : finSumCpx (fun k : Fin n =>
          Cpx.mul (Cpx.mul (x.coeff j) (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩))
            (cpxPow ω (m.val * k.val))) =
        finSumCpx (fun r : Fin n =>
          Cpx.mul (Cpx.mul (x.coeff j) (cpxPow ω (m.val * j.val)))
            (Cpx.mul (y.coeff r) (cpxPow ω (m.val * r.val)))) := by
        have hstep : ∀ k : Fin n,
            Cpx.mul (Cpx.mul (x.coeff j) (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩))
              (cpxPow ω (m.val * k.val)) =
            Cpx.mul (Cpx.mul (x.coeff j) (cpxPow ω (m.val * j.val)))
              (Cpx.mul (y.coeff ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩)
                (cpxPow ω (m.val * ((k.val + n - j.val) % n)))) := by
          intro k
          have hpow : cpxPow ω (m.val * k.val) =
              Cpx.mul (cpxPow ω (m.val * j.val)) (cpxPow ω (m.val * ((k.val + n - j.val) % n))) := by
            rw [← cpxPow_add, ← primRoot_pow_mod hω (m.val * k.val),
                ← primRoot_pow_mod hω (m.val * j.val + m.val * ((k.val + n - j.val) % n))]
            have hmod : (m.val * k.val) % n = (m.val * j.val + m.val * ((k.val + n - j.val) % n)) % n := by
              rw [← Nat.mul_add]
              have hk := k.isLt; have hj := j.isLt
              have h1 : (j.val + (k.val + n - j.val) % n) % n = k.val % n := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have h2 : j.val + (k.val + n - j.val) = k.val + n := by omega
                rw [h2, Nat.add_mod_right]
              rw [Nat.mul_mod m.val k.val n, Nat.mul_mod m.val (j.val + (k.val + n - j.val) % n) n, h1]
            rw [hmod]
          rw [hpow, Cpx.mul_assoc, Cpx.mul_assoc,
              ← Cpx.mul_assoc (y.coeff _) (cpxPow ω (m.val * j.val)),
              Cpx.mul_comm (y.coeff _) (cpxPow ω (m.val * j.val)),
              Cpx.mul_assoc (cpxPow ω (m.val * j.val)), ← Cpx.mul_assoc]
        rw [finSumCpx_congr hstep]
        exact finSumCpx_bij
          (fun k => ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hω.hn⟩)
          (fun r => ⟨(r.val + j.val) % n, Nat.mod_lt _ hω.hn⟩)
          (fun k => by
            apply Fin.ext; dsimp only; have hk := k.isLt; have hj := j.isLt
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h1 : k.val + n - j.val + j.val = k.val + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk])
          (fun r => by
            apply Fin.ext; dsimp only; have hr := r.isLt; have hj := j.isLt
            by_cases hlt : r.val + j.val < n
            · rw [Nat.mod_eq_of_lt hlt]
              have h1 : r.val + j.val + n - j.val = r.val + n := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
            · have h2 : (r.val + j.val) % n = r.val + j.val - n := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [h2]
              have h3 : r.val + j.val - n + n - j.val = r.val := by omega
              rw [h3, Nat.mod_eq_of_lt hr])
          (fun r => Cpx.mul (Cpx.mul (x.coeff j) (cpxPow ω (m.val * j.val)))
            (Cpx.mul (y.coeff r) (cpxPow ω (m.val * r.val))))
      rw [hreidx, ← finSumCpx_mul_left]
    rw [finSumCpx_congr hinner, ← finSumCpx_mul_right]
  -- Now combine the three terms in the LHS sum
  rw [finSumCpx_congr (fun k => Cpx.right_distrib _ _ _), finSumCpx_add,
      finSumCpx_congr (fun k => Cpx.right_distrib _ _ _), finSumCpx_add, hconv]
  have hterm1 : finSumCpx (fun k : Fin n => Cpx.mul (Cpx.mul x.base (y.coeff k)) (cpxPow ω (m.val * k.val))) =
      Cpx.mul x.base Sy := by
    rw [finSumCpx_mul_left]; exact finSumCpx_congr (fun k => Cpx.mul_assoc _ _ _)
  have hterm2 : finSumCpx (fun k : Fin n => Cpx.mul (Cpx.mul (x.coeff k) y.base) (cpxPow ω (m.val * k.val))) =
      Cpx.mul Sx y.base := by
    rw [finSumCpx_mul_right]
    exact finSumCpx_congr (fun k => by rw [Cpx.mul_assoc, Cpx.mul_comm y.base, ← Cpx.mul_assoc])
  rw [hterm1, hterm2]
  show Cpx.add (Cpx.mul x.base y.base) (Cpx.add (Cpx.add (Cpx.mul x.base Sy) (Cpx.mul Sx y.base)) (Cpx.mul Sx Sy)) =
       Cpx.mul (Cpx.add x.base Sx) (Cpx.add y.base Sy)
  rw [Cpx.right_distrib, Cpx.left_distrib, Cpx.left_distrib,
      Cpx.add_assoc, Cpx.add_assoc]

/-! Inverse DFT and DFT Isomorphism -/

private theorem mod_add_cancel {a b c n : Nat} (hn : 0 < n) (h : (a + c) % n = (b + c) % n) :
    a % n = b % n := by
  have ha := Nat.mod_lt a hn
  have hb := Nat.mod_lt b hn
  have hc := Nat.mod_lt c hn
  have h1 : (a % n + c % n) % n = (b % n + c % n) % n := by
    rw [← Nat.add_mod, ← Nat.add_mod, h]
  have hmod_ge : ∀ x y : Nat, x < n → y < n → ¬ (x + y < n) → (x + y) % n = x + y - n := by
    intro x y hx hy hge
    have hle : n ≤ x + y := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
  by_cases ha_lt : a % n + c % n < n <;> by_cases hb_lt : b % n + c % n < n
  · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at h1; omega
  · rw [Nat.mod_eq_of_lt ha_lt, hmod_ge _ _ hb hc hb_lt] at h1; omega
  · rw [hmod_ge _ _ ha hc ha_lt, Nat.mod_eq_of_lt hb_lt] at h1; omega
  · rw [hmod_ge _ _ ha hc ha_lt, hmod_ge _ _ hb hc hb_lt] at h1; omega

def invDFT (ω : Cpx F) (c0 : Cpx F) (cM : Fin n → Cpx F) : CyclicRing F n :=
  ⟨c0, fun k =>
    Cpx.mul (Cpx.ofReal (fInv (natCast n)))
      (finSumCpx (fun m : Fin n => Cpx.mul (Cpx.sub (cM m) c0) (cpxPow (Cpx.conj ω) (m.val * k.val))))⟩

theorem chi0_invDFT (ω : Cpx F) (c0 : Cpx F) (cM : Fin n → Cpx F) :
    chi0 (invDFT ω c0 cM) = c0 := rfl

theorem chiM_invDFT {ω : Cpx F} (hω : PrimRoot F n ω) (c0 : Cpx F) (cM : Fin n → Cpx F) (r : Fin n) :
    chiM ω r (invDFT ω c0 cM) = cM r := by
  unfold chiM invDFT
  dsimp only
  have hpull : finSumCpx (fun k : Fin n =>
      Cpx.mul (Cpx.mul (Cpx.ofReal (fInv (natCast n)))
        (finSumCpx (fun m : Fin n => Cpx.mul (Cpx.sub (cM m) c0) (cpxPow (Cpx.conj ω) (m.val * k.val)))))
        (cpxPow ω (r.val * k.val))) =
    Cpx.mul (Cpx.ofReal (fInv (natCast n)))
      (finSumCpx (fun m : Fin n =>
        Cpx.mul (Cpx.sub (cM m) c0)
          (finSumCpx (fun k : Fin n => Cpx.mul (cpxPow (Cpx.conj ω) (m.val * k.val)) (cpxPow ω (r.val * k.val)))))) := by
    rw [finSumCpx_congr (fun k => Cpx.mul_assoc _ _ _), ← finSumCpx_mul_left]
    congr 1
    rw [finSumCpx_congr (fun k => finSumCpx_mul_right _ _), finSumCpx_swap]
    apply finSumCpx_congr; intro m
    rw [finSumCpx_mul_left]
    exact finSumCpx_congr (fun k => Cpx.mul_assoc _ _ _)
  rw [hpull]
  have horth : ∀ m : Fin n,
      finSumCpx (fun k : Fin n => Cpx.mul (cpxPow (Cpx.conj ω) (m.val * k.val)) (cpxPow ω (r.val * k.val))) =
      if m = r then Cpx.ofReal (natCast n) else Cpx.zero := by
    intro m
    have hpow : ∀ k : Fin n,
        Cpx.mul (cpxPow (Cpx.conj ω) (m.val * k.val)) (cpxPow ω (r.val * k.val)) =
        cpxPow ω (((r.val + n - m.val) % n) * k.val) := by
      intro k
      rw [primRoot_pow_conj hω, ← cpxPow_add,
          ← primRoot_pow_mod hω ((n - (m.val * k.val) % n) % n + r.val * k.val),
          ← primRoot_pow_mod hω (((r.val + n - m.val) % n) * k.val)]
      have hmod : ((n - (m.val * k.val) % n) % n + r.val * k.val) % n =
          (((r.val + n - m.val) % n) * k.val) % n := by
        have hm := m.isLt; have hr := r.isLt
        have hmodR : (((r.val + n - m.val) % n) * k.val) % n = ((r.val + n - m.val) * k.val) % n := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [hmodR]
        apply mod_add_cancel hω.hn (c := m.val * k.val)
        have hrem1 : ((n - (m.val * k.val) % n) % n + r.val * k.val + m.val * k.val) % n = (r.val * k.val) % n := by
          have hrearr : (n - (m.val * k.val) % n) % n + r.val * k.val + m.val * k.val =
              ((n - (m.val * k.val) % n) % n + m.val * k.val) + r.val * k.val := by omega
          rw [hrearr, Nat.add_mod]
          have hcancel : ((n - (m.val * k.val) % n) % n + m.val * k.val) % n = 0 := by
            have hlt : (m.val * k.val) % n < n := Nat.mod_lt _ hω.hn
            have hstep1 : ((n - (m.val * k.val) % n) % n + m.val * k.val) % n =
                ((n - (m.val * k.val) % n) + (m.val * k.val) % n) % n := by
              rw [Nat.add_mod ((n - (m.val * k.val) % n) % n), Nat.mod_mod,
                  Nat.add_mod (n - (m.val * k.val) % n), Nat.mod_mod]
            rw [hstep1, Nat.sub_add_cancel (Nat.le_of_lt hlt), Nat.mod_self]
          rw [hcancel, Nat.zero_add, Nat.mod_mod]
        have hrem2 : ((r.val + n - m.val) * k.val + m.val * k.val) % n = (r.val * k.val) % n := by
          have hstep : (r.val + n - m.val) * k.val + m.val * k.val = r.val * k.val + n * k.val := by
            rw [← Nat.add_mul]
            have h1 : r.val + n - m.val + m.val = r.val + n := by omega
            rw [h1, Nat.add_mul]
          rw [hstep, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
        rw [hrem1, hrem2]
      rw [hmod]
    rw [finSumCpx_congr hpow, geom_sum_omega hω]
    have hiff : ((r.val + n - m.val) % n) % n = 0 ↔ m = r := by
      rw [Nat.mod_mod]
      have hm := m.isLt; have hr := r.isLt
      constructor
      · intro h
        apply Fin.ext
        by_cases hle : m.val ≤ r.val
        · have h1 : r.val + n - m.val = (r.val - m.val) + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          omega
        · rw [Nat.mod_eq_of_lt (by omega : r.val + n - m.val < n)] at h
          omega
      · intro h; subst h
        have h1 : m.val + n - m.val = n := by omega
        rw [h1, Nat.mod_self]
    by_cases h : m = r
    · have h' := hiff.mpr h; rw [h']; simp only [h, ite_true]
    · have h' : ¬ (((r.val + n - m.val) % n) % n = 0) := fun hc => h (hiff.mp hc)
      simp only [h', h, ite_false]
  rw [finSumCpx_congr (fun m => by rw [horth m])]
  have hsingle : finSumCpx (fun m : Fin n =>
      Cpx.mul (Cpx.sub (cM m) c0) (if m = r then Cpx.ofReal (natCast n) else Cpx.zero)) =
    Cpx.mul (Cpx.sub (cM r) c0) (Cpx.ofReal (natCast n)) := by
    have hcongr : finSumCpx (fun m : Fin n =>
        Cpx.mul (Cpx.sub (cM m) c0) (if m = r then Cpx.ofReal (natCast n) else Cpx.zero)) =
      finSumCpx (fun m : Fin n =>
        if m = r then Cpx.mul (Cpx.sub (cM r) c0) (Cpx.ofReal (natCast n)) else Cpx.zero) := by
      apply finSumCpx_congr; intro m
      by_cases hm : m = r
      · subst hm; simp only [ite_true]
      · simp only [hm, ite_false, Cpx.mul_zero]
    rw [hcongr, finSumCpx_single]
  rw [hsingle, Cpx.mul_comm (Cpx.sub (cM r) c0), ← Cpx.mul_assoc, ← Cpx.ofReal_mul,
      OSF.inv_mul_cancel (OSF.natCast_ne_zero hω.hn)]
  change Cpx.add c0 (Cpx.mul Cpx.one (Cpx.sub (cM r) c0)) = cM r
  rw [Cpx.one_mul, Cpx.add_comm, Cpx.sub_add_cancel]

theorem invDFT_dft {ω : Cpx F} (hω : PrimRoot F n ω) (x : CyclicRing F n) :
    invDFT ω (chi0 x) (fun m => chiM ω m x) = x := by
  apply ext
  · rfl
  · intro k
    unfold invDFT chi0 chiM
    dsimp only
    have hsub : ∀ m : Fin n,
        Cpx.sub (Cpx.add x.base (finSumCpx (fun j : Fin n => Cpx.mul (x.coeff j) (cpxPow ω (m.val * j.val))))) x.base =
        finSumCpx (fun j : Fin n => Cpx.mul (x.coeff j) (cpxPow ω (m.val * j.val))) := by
      intro m; rw [Cpx.add_comm, Cpx.add_sub_cancel]
    rw [finSumCpx_congr (fun m => by rw [hsub m]),
        finSumCpx_congr (fun m => finSumCpx_mul_right _ _), finSumCpx_swap]
    have horth : ∀ j : Fin n,
        finSumCpx (fun m : Fin n => Cpx.mul (Cpx.mul (x.coeff j) (cpxPow ω (m.val * j.val))) (cpxPow (Cpx.conj ω) (m.val * k.val))) =
        if j = k then Cpx.mul (x.coeff k) (Cpx.ofReal (natCast n)) else Cpx.zero := by
      intro j
      rw [finSumCpx_congr (fun m => Cpx.mul_assoc _ _ _), ← finSumCpx_mul_left]
      have hpow : ∀ m : Fin n,
          Cpx.mul (cpxPow ω (m.val * j.val)) (cpxPow (Cpx.conj ω) (m.val * k.val)) =
          cpxPow ω (((j.val + n - k.val) % n) * m.val) := by
        intro m
        rw [primRoot_pow_conj hω, ← cpxPow_add,
            ← primRoot_pow_mod hω (m.val * j.val + (n - (m.val * k.val) % n) % n),
            ← primRoot_pow_mod hω (((j.val + n - k.val) % n) * m.val)]
        have hmod : (m.val * j.val + (n - (m.val * k.val) % n) % n) % n =
            (((j.val + n - k.val) % n) * m.val) % n := by
          have hj := j.isLt; have hk := k.isLt
          have hmodR : (((j.val + n - k.val) % n) * m.val) % n = ((j.val + n - k.val) * m.val) % n := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [hmodR]
          apply mod_add_cancel hω.hn (c := m.val * k.val)
          have hrem1 : (m.val * j.val + (n - (m.val * k.val) % n) % n + m.val * k.val) % n = (m.val * j.val) % n := by
            rw [Nat.add_assoc, Nat.add_mod]
            have hcancel : ((n - (m.val * k.val) % n) % n + m.val * k.val) % n = 0 := by
              have hlt : (m.val * k.val) % n < n := Nat.mod_lt _ hω.hn
              have hstep1 : ((n - (m.val * k.val) % n) % n + m.val * k.val) % n =
                  ((n - (m.val * k.val) % n) + (m.val * k.val) % n) % n := by
                rw [Nat.add_mod ((n - (m.val * k.val) % n) % n), Nat.mod_mod,
                    Nat.add_mod (n - (m.val * k.val) % n), Nat.mod_mod]
              rw [hstep1, Nat.sub_add_cancel (Nat.le_of_lt hlt), Nat.mod_self]
            rw [hcancel, Nat.add_zero, Nat.mod_mod]
          have hrem2 : ((j.val + n - k.val) * m.val + m.val * k.val) % n = (m.val * j.val) % n := by
            have hstep : (j.val + n - k.val) * m.val + m.val * k.val = m.val * j.val + n * m.val := by
              rw [Nat.mul_comm m.val k.val, ← Nat.add_mul]
              have h1 : j.val + n - k.val + k.val = j.val + n := by omega
              rw [h1, Nat.add_mul, Nat.mul_comm j.val m.val]
            rw [hstep, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
          rw [hrem1, hrem2]
        rw [hmod]
      rw [finSumCpx_congr hpow, geom_sum_omega hω]
      have hiff : ((j.val + n - k.val) % n) % n = 0 ↔ j = k := by
        rw [Nat.mod_mod]
        have hj := j.isLt; have hk := k.isLt
        constructor
        · intro h
          apply Fin.ext
          by_cases hle : k.val ≤ j.val
          · have h1 : j.val + n - k.val = (j.val - k.val) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Nat.mod_eq_of_lt (by omega : j.val + n - k.val < n)] at h; omega
        · intro h; subst h
          have h1 : j.val + n - j.val = n := by omega
          rw [h1, Nat.mod_self]
      by_cases h : j = k
      · have h' := hiff.mpr h; rw [h']; simp only [h, ite_true]
      · have h' : ¬ (((j.val + n - k.val) % n) % n = 0) := fun hc => h (hiff.mp hc)
        simp only [h', h, ite_false, Cpx.mul_zero]
    rw [finSumCpx_congr horth, finSumCpx_single, Cpx.mul_comm (x.coeff k), ← Cpx.mul_assoc,
        ← Cpx.ofReal_mul, OSF.inv_mul_cancel (OSF.natCast_ne_zero hω.hn)]
    exact Cpx.one_mul (x.coeff k)

theorem dft_inj {ω : Cpx F} (hω : PrimRoot F n ω) {x y : CyclicRing F n}
    (h0 : chi0 x = chi0 y) (hM : ∀ m, chiM ω m x = chiM ω m y) : x = y := by
  rw [← invDFT_dft hω x, ← invDFT_dft hω y, h0]
  congr 1; funext m; exact hM m

/-! Ring & *-algebra laws via DFT injectivity -/

theorem add_comm (x y : CyclicRing F n) : add x y = add y x :=
  ext (Cpx.add_comm _ _) (fun _ => Cpx.add_comm _ _)

theorem add_assoc (x y z : CyclicRing F n) : add (add x y) z = add x (add y z) :=
  ext (Cpx.add_assoc _ _ _) (fun _ => Cpx.add_assoc _ _ _)

theorem zero_add (x : CyclicRing F n) : add zero x = x :=
  ext (Cpx.zero_add _) (fun _ => Cpx.zero_add _)

theorem add_zero (x : CyclicRing F n) : add x zero = x :=
  ext (Cpx.add_zero _) (fun _ => Cpx.add_zero _)

theorem add_neg_cancel (x : CyclicRing F n) : add x (neg x) = zero :=
  ext (Cpx.add_neg_cancel _) (fun _ => Cpx.add_neg_cancel _)

theorem neg_add_cancel (x : CyclicRing F n) : add (neg x) x = zero :=
  ext (Cpx.neg_add_cancel _) (fun _ => Cpx.neg_add_cancel _)

theorem sub_self (x : CyclicRing F n) : sub x x = zero := add_neg_cancel x
theorem sub_add_cancel (x y : CyclicRing F n) : add (sub x y) y = x := by
  rw [sub, add_assoc, neg_add_cancel, add_zero]

theorem mul_comm {ω : Cpx F} (hω : PrimRoot F n ω) (x y : CyclicRing F n) : mul x y = mul y x :=
  dft_inj hω (by rw [chi0_mul, chi0_mul, Cpx.mul_comm])
    (fun m => by rw [chiM_mul hω, chiM_mul hω, Cpx.mul_comm])

theorem mul_assoc {ω : Cpx F} (hω : PrimRoot F n ω) (x y z : CyclicRing F n) :
    mul (mul x y) z = mul x (mul y z) :=
  dft_inj hω (by simp only [chi0_mul, Cpx.mul_assoc])
    (fun m => by simp only [chiM_mul hω, Cpx.mul_assoc])

theorem one_mul {ω : Cpx F} (hω : PrimRoot F n ω) (x : CyclicRing F n) : mul one x = x :=
  dft_inj hω (by rw [chi0_mul, chi0_one, Cpx.one_mul])
    (fun m => by rw [chiM_mul hω, chiM_one, Cpx.one_mul])

theorem mul_one {ω : Cpx F} (hω : PrimRoot F n ω) (x : CyclicRing F n) : mul x one = x := by
  rw [mul_comm hω, one_mul hω]

theorem zero_mul {ω : Cpx F} (hω : PrimRoot F n ω) (x : CyclicRing F n) : mul zero x = zero :=
  dft_inj hω (by rw [chi0_mul, chi0_zero, Cpx.zero_mul])
    (fun m => by rw [chiM_mul hω, chiM_zero, Cpx.zero_mul])

theorem mul_zero {ω : Cpx F} (hω : PrimRoot F n ω) (x : CyclicRing F n) : mul x zero = zero := by
  rw [mul_comm hω, zero_mul hω]

theorem left_distrib {ω : Cpx F} (hω : PrimRoot F n ω) (x y z : CyclicRing F n) :
    mul x (add y z) = add (mul x y) (mul x z) :=
  dft_inj hω (by simp only [chi0_mul, chi0_add, Cpx.left_distrib])
    (fun m => by simp only [chiM_mul hω, chiM_add, Cpx.left_distrib])

theorem right_distrib {ω : Cpx F} (hω : PrimRoot F n ω) (x y z : CyclicRing F n) :
    mul (add x y) z = add (mul x z) (mul y z) :=
  dft_inj hω (by simp only [chi0_mul, chi0_add, Cpx.right_distrib])
    (fun m => by simp only [chiM_mul hω, chiM_add, Cpx.right_distrib])

theorem star_star {ω : Cpx F} (hω : PrimRoot F n ω) (x : CyclicRing F n) : star (star x) = x :=
  dft_inj hω (by rw [chi0_star, chi0_star, Cpx.conj_conj])
    (fun m => by rw [chiM_star hω, chiM_star hω, Cpx.conj_conj])

theorem star_add {ω : Cpx F} (hω : PrimRoot F n ω) (x y : CyclicRing F n) :
    star (add x y) = add (star x) (star y) :=
  dft_inj hω (by rw [chi0_star, chi0_add, chi0_add, chi0_star, chi0_star, Cpx.conj_add])
    (fun m => by rw [chiM_star hω, chiM_add, chiM_add, chiM_star hω, chiM_star hω, Cpx.conj_add])

theorem star_mul {ω : Cpx F} (hω : PrimRoot F n ω) (x y : CyclicRing F n) :
    star (mul x y) = mul (star x) (star y) :=
  dft_inj hω (by rw [chi0_star, chi0_mul, chi0_mul, chi0_star, chi0_star, Cpx.conj_mul])
    (fun m => by rw [chiM_star hω, chiM_mul hω, chiM_mul hω, chiM_star hω, chiM_star hω, Cpx.conj_mul])

theorem star_one {ω : Cpx F} (hω : PrimRoot F n ω) : star (one (F := F) (n := n)) = one :=
  dft_inj hω (by rw [chi0_star, chi0_one, Cpx.conj_one])
    (fun m => by rw [chiM_star hω, chiM_one, Cpx.conj_one])

theorem star_zero {ω : Cpx F} (hω : PrimRoot F n ω) : star (zero (F := F) (n := n)) = zero :=
  dft_inj hω (by rw [chi0_star, chi0_zero, Cpx.conj_zero])
    (fun m => by rw [chiM_star hω, chiM_zero, Cpx.conj_zero])

theorem mul_neg {ω : Cpx F} (hω : PrimRoot F n ω) (x y : CyclicRing F n) :
    mul x (neg y) = neg (mul x y) :=
  dft_inj hω (by rw [chi0_mul, chi0_neg, chi0_neg, chi0_mul, Cpx.mul_neg])
    (fun m => by rw [chiM_mul hω, chiM_neg, chiM_neg, chiM_mul hω, Cpx.mul_neg])

theorem neg_mul {ω : Cpx F} (hω : PrimRoot F n ω) (x y : CyclicRing F n) :
    mul (neg x) y = neg (mul x y) := by
  rw [mul_comm hω, mul_neg hω, mul_comm hω]

theorem mul_sub {ω : Cpx F} (hω : PrimRoot F n ω) (x y z : CyclicRing F n) :
    mul x (sub y z) = sub (mul x y) (mul x z) := by
  rw [sub, left_distrib hω, mul_neg hω]; rfl

theorem sub_mul {ω : Cpx F} (hω : PrimRoot F n ω) (x y z : CyclicRing F n) :
    mul (sub x y) z = sub (mul x z) (mul y z) := by
  rw [sub, right_distrib hω, neg_mul hω]; rfl

/-! Finite sums in CyclicRing and Spectral Idempotents -/

def finSumCR : {k : Nat} → (Fin k → CyclicRing F n) → CyclicRing F n
  | 0, _ => zero
  | _ + 1, f => add (f 0) (finSumCR (fun i => f i.succ))

theorem chi0_finSumCR {k : Nat} (f : Fin k → CyclicRing F n) :
    chi0 (finSumCR f) = finSumCpx (fun i => chi0 (f i)) := by
  induction k with
  | zero => rfl
  | succ m ih => change Cpx.add (chi0 (f 0)) (chi0 (finSumCR (fun i => f i.succ))) = _; rw [ih]; rfl

theorem chiM_finSumCR {k : Nat} (ω : Cpx F) (r : Fin n) (f : Fin k → CyclicRing F n) :
    chiM ω r (finSumCR f) = finSumCpx (fun i => chiM ω r (f i)) := by
  induction k with
  | zero => exact chiM_zero ω r
  | succ m ih =>
    change chiM ω r (add (f 0) (finSumCR (fun i => f i.succ))) = _
    rw [chiM_add, ih]; rfl

def e0 (ω : Cpx F) : CyclicRing F n := invDFT ω Cpx.one (fun _ => Cpx.zero)
def eM (ω : Cpx F) (m : Fin n) : CyclicRing F n :=
  invDFT ω Cpx.zero (fun j => if j = m then Cpx.one else Cpx.zero)

theorem chi0_e0 (ω : Cpx F) : chi0 (e0 (n := n) ω) = Cpx.one := rfl
theorem chiM_e0 {ω : Cpx F} (hω : PrimRoot F n ω) (r : Fin n) : chiM ω r (e0 ω) = Cpx.zero :=
  chiM_invDFT hω _ _ r

theorem chi0_eM (ω : Cpx F) (m : Fin n) : chi0 (eM ω m) = Cpx.zero := rfl
theorem chiM_eM {ω : Cpx F} (hω : PrimRoot F n ω) (m r : Fin n) :
    chiM ω r (eM ω m) = if r = m then Cpx.one else Cpx.zero :=
  chiM_invDFT hω _ _ r

theorem e0_idemp {ω : Cpx F} (hω : PrimRoot F n ω) : mul (e0 (n := n) ω) (e0 ω) = e0 ω :=
  dft_inj hω (by rw [chi0_mul, chi0_e0, Cpx.mul_one])
    (fun r => by rw [chiM_mul hω, chiM_e0 hω, Cpx.mul_zero])

theorem eM_idemp {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) : mul (eM ω m) (eM ω m) = eM ω m :=
  dft_inj hω (by rw [chi0_mul, chi0_eM, Cpx.mul_zero])
    (fun r => by
      rw [chiM_mul hω, chiM_eM hω]
      by_cases h : r = m
      · simp [h, Cpx.mul_one]
      · simp [h, Cpx.mul_zero])

theorem e0_eM_mul {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) : mul (e0 (n := n) ω) (eM ω m) = zero :=
  dft_inj hω (by rw [chi0_mul, chi0_e0, chi0_eM, Cpx.mul_zero, chi0_zero])
    (fun r => by rw [chiM_mul hω, chiM_e0 hω, Cpx.zero_mul, chiM_zero])

theorem eM_eM_mul_ne {ω : Cpx F} (hω : PrimRoot F n ω) {m1 m2 : Fin n} (hne : m1 ≠ m2) :
    mul (eM ω m1) (eM ω m2) = zero :=
  dft_inj hω (by rw [chi0_mul, chi0_eM, Cpx.zero_mul, chi0_zero])
    (fun r => by
      rw [chiM_mul hω, chiM_eM hω, chiM_eM hω, chiM_zero]
      by_cases h1 : r = m1
      · subst h1; simp [hne, Cpx.mul_zero]
      · simp [h1, Cpx.zero_mul])

theorem e0_star {ω : Cpx F} (hω : PrimRoot F n ω) : star (e0 (n := n) ω) = e0 ω :=
  dft_inj hω (by rw [chi0_star, chi0_e0, Cpx.conj_one])
    (fun r => by rw [chiM_star hω, chiM_e0 hω, Cpx.conj_zero])

theorem eM_star {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) : star (eM ω m) = eM ω m :=
  dft_inj hω (by rw [chi0_star, chi0_eM, Cpx.conj_zero])
    (fun r => by
      rw [chiM_star hω, chiM_eM hω]
      by_cases h : r = m <;> simp [h, Cpx.conj_one, Cpx.conj_zero])

theorem partition_of_unity {ω : Cpx F} (hω : PrimRoot F n ω) :
    add (e0 (n := n) ω) (finSumCR (fun m : Fin n => eM ω m)) = one := by
  apply dft_inj hω
  · rw [chi0_add, chi0_e0, chi0_finSumCR, finSumCpx_congr (fun _ => chi0_eM ω _),
        finSumCpx_zero, Cpx.add_zero, chi0_one]
  · intro r
    rw [chiM_add, chiM_e0 hω, Cpx.zero_add, chiM_finSumCR,
        finSumCpx_congr (fun m => chiM_eM hω m r)]
    have hcongr : finSumCpx (fun m : Fin n => if r = m then (Cpx.one : Cpx F) else Cpx.zero) =
        finSumCpx (fun m : Fin n => if m = r then (Cpx.one : Cpx F) else Cpx.zero) := by
      apply finSumCpx_congr; intro m
      by_cases h : m = r
      · subst h; simp
      · have h' : r ≠ m := Ne.symm h; simp [h, h']
    rw [hcongr, finSumCpx_single, chiM_one]

/-! Spectral Positive Cone A_+, Strictly Positive Cone A_{++}, Partial Order, Sqrt, Modulus, Order Unit -/

def IsRealNonneg (z : Cpx F) : Prop := fLe fZero z.re ∧ z.im = fZero
def IsRealPos (z : Cpx F) : Prop := fLt fZero z.re ∧ z.im = fZero

def IsSpecPos (ω : Cpx F) (x : CyclicRing F n) : Prop :=
  IsRealNonneg (chi0 x) ∧ ∀ m : Fin n, IsRealNonneg (chiM ω m x)

def IsSpecStrictPos (ω : Cpx F) (x : CyclicRing F n) : Prop :=
  IsRealPos (chi0 x) ∧ ∀ m : Fin n, IsRealPos (chiM ω m x)

def specLe (ω : Cpx F) (x y : CyclicRing F n) : Prop := IsSpecPos ω (sub y x)

theorem isRealNonneg_ofReal {r : F} (hr : fLe fZero r) : IsRealNonneg (Cpx.ofReal r) := ⟨hr, rfl⟩
theorem isRealPos_ofReal {r : F} (hr : fLt fZero r) : IsRealPos (Cpx.ofReal r) := ⟨hr, rfl⟩

theorem isRealNonneg_add {z w : Cpx F} (hz : IsRealNonneg z) (hw : IsRealNonneg w) :
    IsRealNonneg (Cpx.add z w) :=
  ⟨OSF.add_nonneg hz.1 hw.1, by show fAdd z.im w.im = fZero; rw [hz.2, hw.2, OSF.add_zero]⟩

theorem isRealNonneg_mul {z w : Cpx F} (hz : IsRealNonneg z) (hw : IsRealNonneg w) :
    IsRealNonneg (Cpx.mul z w) :=
  ⟨by show fLe fZero (fSub (fMul z.re w.re) (fMul z.im w.im))
      rw [hz.2, hw.2, OSF.mul_zero, OSF.sub_zero]; exact OSF.mul_nonneg hz.1 hw.1,
   by show fAdd (fMul z.re w.im) (fMul z.im w.re) = fZero
      rw [hz.2, hw.2, OSF.mul_zero, OSF.zero_mul, OSF.add_zero]⟩

theorem specLe_refl (ω : Cpx F) (x : CyclicRing F n) : specLe ω x x := by
  unfold specLe; rw [sub_self]
  exact ⟨⟨OSF.le_refl fZero, rfl⟩, fun m => by rw [chiM_zero]; exact ⟨OSF.le_refl fZero, rfl⟩⟩

theorem specLe_trans (ω : Cpx F) {x y z : CyclicRing F n}
    (h1 : specLe ω x y) (h2 : specLe ω y z) : specLe ω x z := by
  unfold specLe at *
  have hsub : sub z x = add (sub z y) (sub y x) := by
    apply ext
    · show Cpx.sub z.base x.base = Cpx.add (Cpx.sub z.base y.base) (Cpx.sub y.base x.base)
      rw [Cpx.sub, Cpx.sub, Cpx.sub, Cpx.add_assoc, ← Cpx.add_assoc (Cpx.neg y.base),
          Cpx.neg_add_cancel, Cpx.zero_add]
    · intro k
      show Cpx.sub (z.coeff k) (x.coeff k) =
           Cpx.add (Cpx.sub (z.coeff k) (y.coeff k)) (Cpx.sub (y.coeff k) (x.coeff k))
      rw [Cpx.sub, Cpx.sub, Cpx.sub, Cpx.add_assoc, ← Cpx.add_assoc (Cpx.neg (y.coeff k)),
          Cpx.neg_add_cancel, Cpx.zero_add]
  rw [hsub]
  exact ⟨by rw [chi0_add]; exact isRealNonneg_add h2.1 h1.1,
         fun m => by rw [chiM_add]; exact isRealNonneg_add (h2.2 m) (h1.2 m)⟩

theorem specLe_antisymm {ω : Cpx F} (hω : PrimRoot F n ω) {x y : CyclicRing F n}
    (h1 : specLe ω x y) (h2 : specLe ω y x) : x = y := by
  apply dft_inj hω
  · have hre : (chi0 y).re = (chi0 x).re :=
      OSF.le_antisymm (OSF.le_of_sub_nonneg h2.1.1) (OSF.le_of_sub_nonneg h1.1.1)
    have him : (chi0 y).im = (chi0 x).im := OSF.eq_of_sub_eq_zero h1.1.2
    exact Cpx.ext hre.symm him.symm
  · intro m
    have h1m := h1.2 m; have h2m := h2.2 m
    rw [chiM_sub] at h1m h2m
    have hre : (chiM ω m y).re = (chiM ω m x).re :=
      OSF.le_antisymm (OSF.le_of_sub_nonneg h2m.1) (OSF.le_of_sub_nonneg h1m.1)
    have him : (chiM ω m y).im = (chiM ω m x).im := OSF.eq_of_sub_eq_zero h1m.2
    exact Cpx.ext hre.symm him.symm

theorem specLe_iff_chi {ω : Cpx F} {x y : CyclicRing F n} :
    specLe ω x y ↔
    (fLe (chi0 x).re (chi0 y).re ∧ (chi0 x).im = (chi0 y).im) ∧
    (∀ m, fLe (chiM ω m x).re (chiM ω m y).re ∧ (chiM ω m x).im = (chiM ω m y).im) := by
  unfold specLe IsSpecPos IsRealNonneg
  constructor
  · rintro ⟨⟨h0r, h0i⟩, hm⟩
    refine ⟨⟨OSF.le_of_sub_nonneg h0r, (OSF.eq_of_sub_eq_zero h0i).symm⟩, fun m => ?_⟩
    have h := hm m; rw [chiM_sub] at h
    exact ⟨OSF.le_of_sub_nonneg h.1, (OSF.eq_of_sub_eq_zero h.2).symm⟩
  · rintro ⟨⟨h0r, h0i⟩, hm⟩
    refine ⟨⟨OSF.sub_nonneg_of_le h0r, (OSF.sub_eq_zero_iff _ _).mpr h0i.symm⟩, fun m => ?_⟩
    rw [chiM_sub]
    exact ⟨OSF.sub_nonneg_of_le (hm m).1, (OSF.sub_eq_zero_iff _ _).mpr (hm m).2.symm⟩

theorem specPos_add {ω : Cpx F} {x y : CyclicRing F n} (hx : IsSpecPos ω x) (hy : IsSpecPos ω y) :
    IsSpecPos ω (add x y) :=
  ⟨by rw [chi0_add]; exact isRealNonneg_add hx.1 hy.1,
   fun m => by rw [chiM_add]; exact isRealNonneg_add (hx.2 m) (hy.2 m)⟩

theorem specPos_mul {ω : Cpx F} (hω : PrimRoot F n ω) {x y : CyclicRing F n}
    (hx : IsSpecPos ω x) (hy : IsSpecPos ω y) : IsSpecPos ω (mul x y) :=
  ⟨by rw [chi0_mul]; exact isRealNonneg_mul hx.1 hy.1,
   fun m => by rw [chiM_mul hω]; exact isRealNonneg_mul (hx.2 m) (hy.2 m)⟩

theorem specLe_add_left (ω : Cpx F) {x y : CyclicRing F n} (h : specLe ω x y) (z : CyclicRing F n) :
    specLe ω (add z x) (add z y) := by
  rw [specLe_iff_chi] at h ⊢
  refine ⟨⟨?_, ?_⟩, fun m => ⟨?_, ?_⟩⟩
  · exact OSF.add_le_add_left h.1.1 (chi0 z).re
  · show fAdd (chi0 z).im (chi0 x).im = fAdd (chi0 z).im (chi0 y).im; rw [h.1.2]
  · rw [chiM_add, chiM_add]; exact OSF.add_le_add_left (h.2 m).1 (chiM ω m z).re
  · rw [chiM_add, chiM_add]; show fAdd (chiM ω m z).im (chiM ω m x).im = fAdd (chiM ω m z).im (chiM ω m y).im
    rw [(h.2 m).2]

theorem specLe_add {ω : Cpx F} {a b c d : CyclicRing F n}
    (h1 : specLe ω a b) (h2 : specLe ω c d) : specLe ω (add a c) (add b d) := by
  apply specLe_trans ω (y := add b c)
  · rw [add_comm a c, add_comm b c]; exact specLe_add_left ω h1 c
  · exact specLe_add_left ω h2 b

theorem specPos_star_mul_self {ω : Cpx F} (hω : PrimRoot F n ω) (x : CyclicRing F n) :
    IsSpecPos ω (mul (star x) x) := by
  refine ⟨?_, fun m => ?_⟩
  · rw [chi0_mul, chi0_star, Cpx.conj_mul_self]; exact isRealNonneg_ofReal (Cpx.normSq_nonneg _)
  · rw [chiM_mul hω, chiM_star hω, Cpx.conj_mul_self]; exact isRealNonneg_ofReal (Cpx.normSq_nonneg _)

/-- Spectral square root in K_n(I). -/
def specSqrt (ω : Cpx F) (x : CyclicRing F n) : CyclicRing F n :=
  invDFT ω (Cpx.ofReal (fSqrt (chi0 x).re)) (fun m => Cpx.ofReal (fSqrt (chiM ω m x).re))

/-- Spectral modulus |x|_A = sqrt(x* x) in A_+. -/
def specAbs (ω : Cpx F) (x : CyclicRing F n) : CyclicRing F n :=
  specSqrt ω (mul (star x) x)

theorem chi0_specSqrt (ω : Cpx F) (x : CyclicRing F n) :
    chi0 (specSqrt ω x) = Cpx.ofReal (fSqrt (chi0 x).re) := rfl

theorem chiM_specSqrt {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) (x : CyclicRing F n) :
    chiM ω m (specSqrt ω x) = Cpx.ofReal (fSqrt (chiM ω m x).re) :=
  chiM_invDFT hω _ _ m

theorem chi0_specAbs (ω : Cpx F) (x : CyclicRing F n) :
    chi0 (specAbs ω x) = Cpx.ofReal (Cpx.cpxAbs (chi0 x)) := by
  unfold specAbs
  rw [chi0_specSqrt, chi0_mul, chi0_star, Cpx.conj_mul_self]; rfl

theorem chiM_specAbs {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) (x : CyclicRing F n) :
    chiM ω m (specAbs ω x) = Cpx.ofReal (Cpx.cpxAbs (chiM ω m x)) := by
  unfold specAbs
  rw [chiM_specSqrt hω, chiM_mul hω, chiM_star hω, Cpx.conj_mul_self]; rfl

theorem specSqrt_pos {ω : Cpx F} (hω : PrimRoot F n ω) {x : CyclicRing F n} (hx : IsSpecPos ω x) :
    IsSpecPos ω (specSqrt ω x) :=
  ⟨by rw [chi0_specSqrt]; exact isRealNonneg_ofReal (OSF.sqrt_nonneg hx.1.1),
   fun m => by rw [chiM_specSqrt hω]; exact isRealNonneg_ofReal (OSF.sqrt_nonneg (hx.2 m).1)⟩

theorem specSqrt_sq {ω : Cpx F} (hω : PrimRoot F n ω) {x : CyclicRing F n} (hx : IsSpecPos ω x) :
    mul (specSqrt ω x) (specSqrt ω x) = x := by
  apply dft_inj hω
  · rw [chi0_mul, chi0_specSqrt, ← Cpx.ofReal_mul, OSF.sq_sqrt hx.1.1]
    exact Cpx.ext rfl hx.1.2.symm
  · intro m
    rw [chiM_mul hω, chiM_specSqrt hω, ← Cpx.ofReal_mul, OSF.sq_sqrt (hx.2 m).1]
    exact Cpx.ext rfl (hx.2 m).2.symm

theorem specSqrt_mul {ω : Cpx F} (hω : PrimRoot F n ω) {x y : CyclicRing F n}
    (hx : IsSpecPos ω x) (hy : IsSpecPos ω y) :
    specSqrt ω (mul x y) = mul (specSqrt ω x) (specSqrt ω y) := by
  apply dft_inj hω
  · rw [chi0_specSqrt, chi0_mul, chi0_mul, chi0_specSqrt, chi0_specSqrt, ← Cpx.ofReal_mul]
    have hre : (Cpx.mul (chi0 x) (chi0 y)).re = fMul (chi0 x).re (chi0 y).re := by
      show fSub (fMul (chi0 x).re (chi0 y).re) (fMul (chi0 x).im (chi0 y).im) = _
      rw [hx.1.2, hy.1.2, OSF.mul_zero, OSF.sub_zero]
    rw [hre, OSF.sqrt_mul hx.1.1 hy.1.1]
  · intro m
    rw [chiM_specSqrt hω, chiM_mul hω, chiM_mul hω, chiM_specSqrt hω, chiM_specSqrt hω, ← Cpx.ofReal_mul]
    have hre : (Cpx.mul (chiM ω m x) (chiM ω m y)).re = fMul (chiM ω m x).re (chiM ω m y).re := by
      show fSub (fMul (chiM ω m x).re (chiM ω m y).re) (fMul (chiM ω m x).im (chiM ω m y).im) = _
      rw [(hx.2 m).2, (hy.2 m).2, OSF.mul_zero, OSF.sub_zero]
    rw [hre, OSF.sqrt_mul (hx.2 m).1 (hy.2 m).1]

theorem specSqrt_mono {ω : Cpx F} (hω : PrimRoot F n ω) {x y : CyclicRing F n}
    (hx : IsSpecPos ω x) (h : specLe ω x y) : specLe ω (specSqrt ω x) (specSqrt ω y) := by
  rw [specLe_iff_chi] at h ⊢
  refine ⟨⟨?_, rfl⟩, fun m => ⟨?_, ?_⟩⟩
  · rw [chi0_specSqrt, chi0_specSqrt]; exact OSF.sqrt_mono hx.1.1 h.1.1
  · rw [chiM_specSqrt hω, chiM_specSqrt hω]; exact OSF.sqrt_mono (hx.2 m).1 (h.2 m).1
  · rw [chiM_specSqrt hω, chiM_specSqrt hω]; rfl

theorem specAbs_pos {ω : Cpx F} (hω : PrimRoot F n ω) (x : CyclicRing F n) :
    IsSpecPos ω (specAbs ω x) :=
  specSqrt_pos hω (specPos_star_mul_self hω x)

theorem specAbs_sq {ω : Cpx F} (hω : PrimRoot F n ω) (x : CyclicRing F n) :
    mul (specAbs ω x) (specAbs ω x) = mul (star x) x :=
  specSqrt_sq hω (specPos_star_mul_self hω x)

theorem specAbs_eq_zero {ω : Cpx F} (hω : PrimRoot F n ω) {x : CyclicRing F n} :
    specAbs ω x = zero ↔ x = zero := by
  constructor
  · intro h
    apply dft_inj hω
    · have h0 := congrArg chi0 h
      rw [chi0_specAbs, chi0_zero] at h0
      exact Cpx.cpxAbs_eq_zero.mp (congrArg Cpx.re h0)
    · intro m
      have hm := congrArg (chiM ω m) h
      rw [chiM_specAbs hω, chiM_zero] at hm
      rw [chiM_zero]
      exact Cpx.cpxAbs_eq_zero.mp (congrArg Cpx.re hm)
  · intro h; rw [h]
    apply dft_inj hω
    · rw [chi0_specAbs, chi0_zero, Cpx.cpxAbs_zero]; rfl
    · intro m; rw [chiM_specAbs hω, chiM_zero, Cpx.cpxAbs_zero]; rfl

theorem specAbs_mul {ω : Cpx F} (hω : PrimRoot F n ω) (x y : CyclicRing F n) :
    specAbs ω (mul x y) = mul (specAbs ω x) (specAbs ω y) := by
  apply dft_inj hω
  · rw [chi0_specAbs, chi0_mul, chi0_mul, chi0_specAbs, chi0_specAbs, ← Cpx.ofReal_mul, Cpx.cpxAbs_mul]
  · intro m
    rw [chiM_specAbs hω, chiM_mul hω, chiM_mul hω, chiM_specAbs hω, chiM_specAbs hω,
        ← Cpx.ofReal_mul, Cpx.cpxAbs_mul]

theorem specAbs_add {ω : Cpx F} (hω : PrimRoot F n ω) (x y : CyclicRing F n) :
    specLe ω (specAbs ω (add x y)) (add (specAbs ω x) (specAbs ω y)) := by
  rw [specLe_iff_chi]
  refine ⟨⟨?_, ?_⟩, fun m => ⟨?_, ?_⟩⟩
  · rw [chi0_add, chi0_specAbs, chi0_add, chi0_specAbs, chi0_specAbs]; exact Cpx.cpxAbs_add _ _
  · rw [chi0_add, chi0_specAbs, chi0_specAbs, chi0_specAbs]; exact (OSF.add_zero fZero).symm
  · rw [chiM_add, chiM_specAbs hω, chiM_add, chiM_specAbs hω, chiM_specAbs hω]; exact Cpx.cpxAbs_add _ _
  · rw [chiM_add, chiM_specAbs hω, chiM_specAbs hω, chiM_specAbs hω]; exact (OSF.add_zero fZero).symm

theorem specAbs_e0 {ω : Cpx F} (hω : PrimRoot F n ω) : specAbs ω (e0 (n := n) ω) = e0 ω := by
  apply dft_inj hω
  · rw [chi0_specAbs, chi0_e0, Cpx.cpxAbs_one]; rfl
  · intro m; rw [chiM_specAbs hω, chiM_e0 hω, Cpx.cpxAbs_zero]; rfl

theorem specAbs_eM {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) : specAbs ω (eM ω m) = eM ω m := by
  apply dft_inj hω
  · rw [chi0_specAbs, chi0_eM, Cpx.cpxAbs_zero]; rfl
  · intro r
    rw [chiM_specAbs hω, chiM_eM hω]
    by_cases h : r = m
    · simp only [h, ite_true, Cpx.cpxAbs_one]; rfl
    · simp only [h, ite_false, Cpx.cpxAbs_zero]; rfl

theorem specAbs_neg {ω : Cpx F} (hω : PrimRoot F n ω) (x : CyclicRing F n) :
    specAbs ω (neg x) = specAbs ω x := by
  apply dft_inj hω
  · rw [chi0_specAbs, chi0_neg, chi0_specAbs, Cpx.cpxAbs_neg]
  · intro m; rw [chiM_specAbs hω, chiM_neg, chiM_specAbs hω, Cpx.cpxAbs_neg]

theorem specAbs_one {ω : Cpx F} (hω : PrimRoot F n ω) : specAbs ω (one (F := F) (n := n)) = one := by
  apply dft_inj hω
  · rw [chi0_specAbs, chi0_one, Cpx.cpxAbs_one]; rfl
  · intro m; rw [chiM_specAbs hω, chiM_one, Cpx.cpxAbs_one]; rfl

/-- Order-Unit Theorem (Part 1): Every positive scalar delta > 0 embeds as a strictly positive element delta * 1_A in A_{++}. -/
theorem scalar_pos_strictPos {ω : Cpx F} {δ : F} (hδ : fLt fZero δ) :
    IsSpecStrictPos (n := n) ω (ofReal δ) :=
  ⟨isRealPos_ofReal hδ, fun m => by rw [ofReal, chiM_ofCpx]; exact isRealPos_ofReal hδ⟩

/-- Order-Unit Theorem (Part 2): Every strictly positive eps in A_{++} dominates some scalar order-unit delta * 1_A with delta > 0. -/
theorem order_unit_exists {ω : Cpx F} {ε : CyclicRing F n} (hε : IsSpecStrictPos ω ε) :
    ∃ δ : F, fLt fZero δ ∧ specLe ω (ofReal δ) ε := by
  refine ⟨finMinF (chi0 ε).re (fun m => (chiM ω m ε).re),
          finMinF_pos hε.1.1 (fun m => (hε.2 m).1), ?_⟩
  rw [specLe_iff_chi]
  refine ⟨⟨finMinF_le_base _ _, hε.1.2.symm⟩, fun m => ?_⟩
  rw [ofReal, chiM_ofCpx]
  exact ⟨finMinF_le_at _ _ m, (hε.2 m).2.symm⟩

/-! ## Section 4: Sharp n >= 3 Obstructions -/

/-- Naive coefficient-wise conjugation (without cyclic index inversion). -/
def naiveConj (x : CyclicRing F n) : CyclicRing F n :=
  ⟨Cpx.conj x.base, fun k => Cpx.conj (x.coeff k)⟩

/-- Obstruction 1: For every n >= 3, naive coefficient-wise conjugation fails spectral positivity:
    I_1 * naiveConj(I_1) is NOT in A_+ because chi_1(I_1 * I_1^dagger) = omega^2 is not in F_{>= 0}. -/
theorem naive_conj_obstruction {ω : Cpx F} (hω : PrimRoot F n ω) (hn3 : 3 ≤ n) :
    ¬ IsSpecPos ω (mul (Ielem (n := n) ⟨1, by omega⟩) (naiveConj (Ielem ⟨1, by omega⟩))) := by
  intro hpos
  have hm := hpos.2 ⟨1, by omega⟩
  have hnc : naiveConj (Ielem (F := F) (n := n) ⟨1, by omega⟩) = Ielem ⟨1, by omega⟩ := by
    apply ext Cpx.conj_zero
    intro k; unfold naiveConj Ielem; dsimp only
    by_cases h : k = ⟨1, by omega⟩
    · simp [h, Cpx.conj_one]
    · simp [h, Cpx.conj_zero]
  rw [hnc, chiM_mul hω, chiM_Ielem] at hm
  have hpow2 : Cpx.mul (cpxPow ω (1 * 1)) (cpxPow ω (1 * 1)) = cpxPow ω 2 := by
    rw [← cpxPow_add]
  rw [hpow2] at hm
  -- |omega^2|^2 = 1 and omega^2 in F_{>= 0} implies omega^2 = 1, contradicting PrimRoot for n >= 3!
  have hns : Cpx.normSq (cpxPow ω 2) = fOne := by
    rw [cpxPow_succ, cpxPow_succ, cpxPow_zero, Cpx.mul_one, Cpx.normSq_mul, hω.normSq_one, OSF.mul_one]
  have hsq : fMul (cpxPow ω 2).re (cpxPow ω 2).re = fOne := by
    unfold Cpx.normSq at hns
    rw [hm.2, OSF.mul_zero, OSF.add_zero] at hns
    exact hns
  have hre_one : (cpxPow ω 2).re = fOne :=
    OSF.sq_eq_sq_of_nonneg hm.1 OSF.zero_le_one (by rw [hsq, OSF.mul_one])
  have hw2_one : cpxPow ω 2 = Cpx.one := Cpx.ext hre_one hm.2
  exact hω.prim 2 (by omega) (by omega) hw2_one

/-- Obstruction 2: Even for purely real elements x = I_1 - I_{n-1} in R_n(I) subset K_n(I),
    for every n >= 3 we have x^2 NOT in A_+, whereas x* x in A_+ with chi_1(x* x) > 0.
    This proves why the canonical group-ring *-involution is forced even in the real case for n >= 3. -/
theorem real_sq_obstruction {ω : Cpx F} (hω : PrimRoot F n ω) (hn3 : 3 ≤ n) :
    let x : CyclicRing F n := sub (Ielem ⟨1, by omega⟩) (Ielem ⟨n - 1, by omega⟩)
    ¬ IsSpecPos ω (mul x x) ∧ IsSpecPos ω (mul (star x) x) ∧
    fLt fZero (chiM ω ⟨1, by omega⟩ (mul (star x) x)).re := by
  intro x
  have hchi_x : chiM ω ⟨1, by omega⟩ x = Cpx.sub ω (Cpx.conj ω) := by
    show chiM ω ⟨1, by omega⟩ (sub (Ielem ⟨1, by omega⟩) (Ielem ⟨n - 1, by omega⟩)) = _
    rw [chiM_sub, chiM_Ielem, chiM_Ielem]
    have h1 : cpxPow ω (1 * 1) = ω := by
      rw [Nat.mul_one, cpxPow_succ, cpxPow_zero, Cpx.mul_one]
    have h2 : cpxPow ω (1 * (n - 1)) = Cpx.conj ω := by
      rw [Nat.one_mul]
      have hconj := primRoot_pow_conj hω 1
      rw [cpxPow_succ, cpxPow_zero, Cpx.mul_one, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hconj
      exact hconj.symm
    rw [h1, h2]
  have hdiff : Cpx.sub ω (Cpx.conj ω) = ⟨fZero, fAdd ω.im ω.im⟩ := by
    apply Cpx.ext
    · exact OSF.sub_self ω.re
    · show fSub ω.im (fNeg ω.im) = fAdd ω.im ω.im
      rw [OSF.sub_def, OSF.neg_neg]
  have him_ne : ω.im ≠ fZero := by
    intro him0
    -- If ω.im = 0 and normSq ω = 1, then ω^2 = 1, contradicting PrimRoot for n >= 3!
    have hre_sq : fMul ω.re ω.re = fOne := by
      have hns := hω.normSq_one
      unfold Cpx.normSq at hns
      rw [him0, OSF.mul_zero, OSF.add_zero] at hns
      exact hns
    have hw2 : cpxPow ω 2 = Cpx.one := by
      rw [cpxPow_succ, cpxPow_succ, cpxPow_zero, Cpx.mul_one]
      apply Cpx.ext
      · show fSub (fMul ω.re ω.re) (fMul ω.im ω.im) = fOne
        rw [him0, OSF.mul_zero, OSF.sub_zero, hre_sq]
      · show fAdd (fMul ω.re ω.im) (fMul ω.im ω.re) = fZero
        rw [him0, OSF.mul_zero, OSF.zero_mul, OSF.add_zero]
    exact hω.prim 2 (by omega) (by omega) hw2
  have h2im_ne : fAdd ω.im ω.im ≠ fZero := by
    have h1 : fAdd ω.im ω.im = fMul fTwo ω.im := by
      unfold fTwo; rw [OSF.right_distrib, OSF.one_mul]
    rw [h1]; exact OSF.mul_ne_zero OSF.two_ne_zero him_ne
  have hsq_pos : fLt fZero (fMul (fAdd ω.im ω.im) (fAdd ω.im ω.im)) :=
    ⟨OSF.sq_nonneg _, fun h => h2im_ne (by cases OSF.mul_eq_zero h.symm with | inl h1 => exact h1 | inr h1 => exact h1)⟩
  refine ⟨?_, specPos_star_mul_self hω x, ?_⟩
  · intro hpos
    have hm := (hpos.2 ⟨1, by omega⟩).1
    rw [chiM_mul hω, hchi_x, hdiff] at hm
    have hre : (Cpx.mul ⟨fZero, fAdd ω.im ω.im⟩ ⟨fZero, fAdd ω.im ω.im⟩).re =
        fNeg (fMul (fAdd ω.im ω.im) (fAdd ω.im ω.im)) := by
      show fSub (fMul fZero fZero) _ = _
      rw [OSF.mul_zero, OSF.zero_sub]
    rw [hre] at hm
    exact OSF.not_le_of_lt hsq_pos (OSF.nonpos_of_neg_nonneg hm)
  · rw [chiM_mul hω, chiM_star hω, Cpx.conj_mul_self, hchi_x, hdiff]
    show fLt fZero (Cpx.normSq ⟨fZero, fAdd ω.im ω.im⟩)
    unfold Cpx.normSq; dsimp only
    rw [OSF.mul_zero, OSF.zero_add]
    exact hsq_pos

end CyclicRing

/-! ## Section 5: Modules, Peirce Decomposition, Normed Spaces, and Banach Spaces -/

class CyclicModule (F : outParam Type) [OrderedSqrtField F] (n : outParam Nat) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : CyclicRing F n → M → M
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (CyclicRing.add a b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (CyclicRing.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul CyclicRing.one x = x

namespace CyclicModule

open OSF Cpx CyclicRing

variable {F : Type} [OrderedSqrtField F] {n : Nat} {M : Type} [CyclicModule F n M]

def mZero : M := CyclicModule.zero
def mAdd (x y : M) : M := CyclicModule.add x y
def mNeg (x : M) : M := CyclicModule.neg x
def mSmul (a : CyclicRing F n) (x : M) : M := CyclicModule.smul a x
def mSub (x y : M) : M := mAdd x (mNeg y)

theorem mAdd_comm (x y : M) : mAdd x y = mAdd y x := CyclicModule.add_comm x y
theorem mAdd_assoc (x y z : M) : mAdd (mAdd x y) z = mAdd x (mAdd y z) := CyclicModule.add_assoc x y z
theorem mZero_add (x : M) : mAdd mZero x = x := CyclicModule.zero_add x
theorem mAdd_neg_cancel (x : M) : mAdd x (mNeg x) = mZero := CyclicModule.add_neg_cancel x
theorem mSmul_add (a : CyclicRing F n) (x y : M) : mSmul a (mAdd x y) = mAdd (mSmul a x) (mSmul a y) :=
  CyclicModule.smul_add a x y
theorem add_mSmul (a b : CyclicRing F n) (x : M) : mSmul (CyclicRing.add a b) x = mAdd (mSmul a x) (mSmul b x) :=
  CyclicModule.add_smul a b x
theorem mul_mSmul (a b : CyclicRing F n) (x : M) : mSmul (CyclicRing.mul a b) x = mSmul a (mSmul b x) :=
  CyclicModule.mul_smul a b x
theorem one_mSmul (x : M) : mSmul CyclicRing.one x = x := CyclicModule.one_smul x

theorem mAdd_zero (x : M) : mAdd x mZero = x := by rw [mAdd_comm, mZero_add]
theorem mNeg_add_cancel (x : M) : mAdd (mNeg x) x = mZero := by rw [mAdd_comm, mAdd_neg_cancel]

theorem mAdd_left_cancel {x y z : M} (h : mAdd z x = mAdd z y) : x = y := by
  have h1 := congrArg (mAdd (mNeg z)) h
  rw [← mAdd_assoc, ← mAdd_assoc, mNeg_add_cancel, mZero_add, mZero_add] at h1
  exact h1

theorem mNeg_eq_of_add_eq_zero {x y : M} (h : mAdd x y = mZero) : mNeg x = y := by
  apply mAdd_left_cancel (z := x); rw [mAdd_neg_cancel, h]

theorem mNeg_zero : mNeg (mZero : M) = mZero := mNeg_eq_of_add_eq_zero (mAdd_zero mZero)
theorem mNeg_neg (x : M) : mNeg (mNeg x) = x := mNeg_eq_of_add_eq_zero (mNeg_add_cancel x)

theorem mNeg_add (x y : M) : mNeg (mAdd x y) = mAdd (mNeg x) (mNeg y) := by
  apply mNeg_eq_of_add_eq_zero
  calc mAdd (mAdd x y) (mAdd (mNeg x) (mNeg y))
      = mAdd (mAdd x (mNeg x)) (mAdd y (mNeg y)) := by
        rw [mAdd_assoc, ← mAdd_assoc y (mNeg x), mAdd_comm y (mNeg x),
            mAdd_assoc (mNeg x) y, ← mAdd_assoc]
    _ = mAdd mZero mZero := by rw [mAdd_neg_cancel, mAdd_neg_cancel]
    _ = mZero := mAdd_zero mZero

theorem mSub_self (x : M) : mSub x x = mZero := mAdd_neg_cancel x
theorem mSub_zero (x : M) : mSub x mZero = x := by unfold mSub; rw [mNeg_zero, mAdd_zero]
theorem mSub_add_cancel (x y : M) : mAdd (mSub x y) y = x := by
  unfold mSub; rw [mAdd_assoc, mNeg_add_cancel, mAdd_zero]

theorem mEq_of_sub_eq_zero {x y : M} (h : mSub x y = mZero) : x = y := by
  have h1 := congrArg (fun z => mAdd z y) h
  rw [mSub_add_cancel, mZero_add] at h1; exact h1

theorem mSmul_zero (a : CyclicRing F n) : mSmul a (mZero : M) = mZero := by
  have h : mAdd (mSmul a (mZero : M)) (mSmul a mZero) = mAdd (mSmul a mZero) mZero := by
    rw [← mSmul_add, mAdd_zero, mAdd_zero]
  exact mAdd_left_cancel h

theorem zero_mSmul (x : M) : mSmul (CyclicRing.zero (F := F) (n := n)) x = mZero := by
  have h : mAdd (mSmul (CyclicRing.zero (F := F) (n := n)) x) (mSmul CyclicRing.zero x) =
           mAdd (mSmul CyclicRing.zero x) mZero := by
    rw [← add_mSmul, CyclicRing.add_zero, mAdd_zero]
  exact mAdd_left_cancel h

theorem mSmul_neg (a : CyclicRing F n) (x : M) : mSmul a (mNeg x) = mNeg (mSmul a x) := by
  symm; apply mNeg_eq_of_add_eq_zero
  rw [← mSmul_add, mAdd_neg_cancel, mSmul_zero]

theorem neg_mSmul (a : CyclicRing F n) (x : M) : mSmul (CyclicRing.neg a) x = mNeg (mSmul a x) := by
  symm; apply mNeg_eq_of_add_eq_zero
  rw [← add_mSmul, CyclicRing.add_neg_cancel, zero_mSmul]

theorem mSmul_sub (a : CyclicRing F n) (x y : M) :
    mSmul a (mSub x y) = mSub (mSmul a x) (mSmul a y) := by
  unfold mSub; rw [mSmul_add, mSmul_neg]

theorem sub_mSmul (a b : CyclicRing F n) (x : M) :
    mSmul (CyclicRing.sub a b) x = mSub (mSmul a x) (mSmul b x) := by
  unfold mSub CyclicRing.sub; rw [add_mSmul, neg_mSmul]

def finSumM : {k : Nat} → (Fin k → M) → M
  | 0, _ => mZero
  | _ + 1, f => mAdd (f 0) (finSumM (fun i => f i.succ))

theorem finSumM_congr {k : Nat} {f g : Fin k → M} (h : ∀ i, f i = g i) :
    finSumM f = finSumM g := by
  induction k with
  | zero => rfl
  | succ m ih => change mAdd (f 0) _ = mAdd (g 0) _; rw [h 0, ih (fun i => h i.succ)]

theorem finSumM_add {k : Nat} (f g : Fin k → M) :
    finSumM (fun i => mAdd (f i) (g i)) = mAdd (finSumM f) (finSumM g) := by
  induction k with
  | zero => exact (mAdd_zero mZero).symm
  | succ m ih =>
    change mAdd (mAdd (f 0) (g 0)) (finSumM (fun i => mAdd (f i.succ) (g i.succ))) =
           mAdd (mAdd (f 0) (finSumM (fun i => f i.succ))) (mAdd (g 0) (finSumM (fun i => g i.succ)))
    rw [ih (fun i => f i.succ) (fun i => g i.succ),
        mAdd_assoc, ← mAdd_assoc (g 0), mAdd_comm (g 0) (finSumM (fun i => f i.succ)),
        mAdd_assoc (finSumM (fun i => f i.succ)), ← mAdd_assoc]

theorem finSumM_zero (k : Nat) : finSumM (fun _ : Fin k => (mZero : M)) = mZero := by
  induction k with
  | zero => rfl
  | succ m ih => change mAdd mZero _ = mZero; rw [ih, mAdd_zero]

theorem finSumM_single {k : Nat} (j : Fin k) (v : M) :
    finSumM (fun i : Fin k => if i = j then v else mZero) = v := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k' ih =>
    change mAdd (if (0 : Fin (k' + 1)) = j then v else mZero)
                (finSumM (fun i : Fin k' => if i.succ = j then v else mZero)) = v
    cases j using Fin.cases with
    | zero =>
      simp only [ite_true]
      have hc : finSumM (fun i : Fin k' => if i.succ = (0 : Fin (k' + 1)) then v else mZero) =
          finSumM (fun _ : Fin k' => (mZero : M)) := by
        apply finSumM_congr; intro i
        have hne : i.succ ≠ (0 : Fin (k' + 1)) := fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h)
        simp [hne]
      rw [hc, finSumM_zero, mAdd_zero]
    | succ j' =>
      have hne0 : (0 : Fin (k' + 1)) ≠ j'.succ := fun h => Nat.succ_ne_zero j'.val (congrArg Fin.val h).symm
      simp only [hne0, ite_false, mZero_add]
      have hc : finSumM (fun i : Fin k' => if i.succ = j'.succ then v else mZero) =
          finSumM (fun i : Fin k' => if i = j' then v else mZero) := by
        apply finSumM_congr; intro i
        by_cases hij : i = j'
        · subst hij; simp
        · have hne : i.succ ≠ j'.succ := fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp [hij, hne]
      rw [hc, ih j']

theorem finSumCR_mSmul {k : Nat} (a : Fin k → CyclicRing F n) (x : M) :
    mSmul (finSumCR a) x = finSumM (fun i => mSmul (a i) x) := by
  induction k with
  | zero => exact zero_mSmul x
  | succ m ih =>
    change mSmul (CyclicRing.add (a 0) (finSumCR (fun i => a i.succ))) x = _
    rw [add_mSmul, ih (fun i => a i.succ)]; rfl

theorem mSmul_finSumM {k : Nat} (a : CyclicRing F n) (f : Fin k → M) :
    mSmul a (finSumM f) = finSumM (fun i => mSmul a (f i)) := by
  induction k with
  | zero => exact mSmul_zero a
  | succ m ih =>
    change mSmul a (mAdd (f 0) (finSumM (fun i => f i.succ))) = _
    rw [mSmul_add, ih (fun i => f i.succ)]; rfl

/-! Peirce Decomposition of a Unital K_n(I)-Module -/

structure Peirce0 (F : Type) [OrderedSqrtField F] {n : Nat} (ω : Cpx F) (M : Type)
    [CyclicModule F n M] where
  val : M
  prop : mSmul (e0 (n := n) ω) val = val

structure PeirceM (F : Type) [OrderedSqrtField F] {n : Nat} (ω : Cpx F) (M : Type)
    [CyclicModule F n M] (m : Fin n) where
  val : M
  prop : mSmul (eM ω m) val = val

theorem Peirce0.ext {ω : Cpx F} {x y : Peirce0 F (n := n) ω M} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

theorem PeirceM.ext {ω : Cpx F} {m : Fin n} {x y : PeirceM F ω M m} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

def proj0 {ω : Cpx F} (hω : PrimRoot F n ω) (x : M) : Peirce0 F (n := n) ω M :=
  ⟨mSmul (e0 (n := n) ω) x, by rw [← mul_mSmul, e0_idemp hω]⟩

def projM {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) (x : M) : PeirceM F ω M m :=
  ⟨mSmul (eM ω m) x, by rw [← mul_mSmul, eM_idemp hω]⟩

theorem peirce_decomp {ω : Cpx F} (hω : PrimRoot F n ω) (x : M) :
    x = mAdd (proj0 hω x).val (finSumM (fun m => (projM hω m x).val)) := by
  calc x = mSmul CyclicRing.one x := (one_mSmul x).symm
    _ = mSmul (CyclicRing.add (e0 (n := n) ω) (finSumCR (fun m => eM ω m))) x := by
        rw [partition_of_unity hω]
    _ = mAdd (mSmul (e0 (n := n) ω) x) (mSmul (finSumCR (fun m => eM ω m)) x) := add_mSmul _ _ _
    _ = mAdd (proj0 hω x).val (finSumM (fun m => (projM hω m x).val)) := by
        rw [finSumCR_mSmul]; rfl

theorem peirce_ext {ω : Cpx F} (hω : PrimRoot F n ω) {x y : M}
    (h0 : proj0 hω x = proj0 hω y) (hM : ∀ m, projM hω m x = projM hω m y) : x = y := by
  rw [peirce_decomp hω x, peirce_decomp hω y, h0]
  congr 1; apply finSumM_congr; intro m; rw [hM m]

/-! Classical K-Vector Spaces and Peirce Instances -/

class CpxVecSpace (F : outParam Type) [OrderedSqrtField F] (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : Cpx F → V → V
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (Cpx.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (Cpx.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul Cpx.one x = x

def vZero {F : Type} [OrderedSqrtField F] {V : Type} [CpxVecSpace F V] : V := CpxVecSpace.zero
def vAdd {F : Type} [OrderedSqrtField F] {V : Type} [CpxVecSpace F V] (x y : V) : V := CpxVecSpace.add x y
def vNeg {F : Type} [OrderedSqrtField F] {V : Type} [CpxVecSpace F V] (x : V) : V := CpxVecSpace.neg x
def vSmul {F : Type} [OrderedSqrtField F] {V : Type} [CpxVecSpace F V] (c : Cpx F) (x : V) : V := CpxVecSpace.smul c x
def vSub {F : Type} [OrderedSqrtField F] {V : Type} [CpxVecSpace F V] (x y : V) : V := vAdd x (vNeg y)

private theorem ofCpx_mul_comm (c : Cpx F) (x : CyclicRing F n) :
    CyclicRing.mul (ofCpx c) x = CyclicRing.mul x (ofCpx c) := by
  apply CyclicRing.ext (Cpx.mul_comm _ _)
  intro k
  show Cpx.add (Cpx.add (Cpx.mul c (x.coeff k)) (Cpx.mul Cpx.zero x.base))
        (finSumCpx (fun j => Cpx.mul Cpx.zero _)) =
       Cpx.add (Cpx.add (Cpx.mul x.base Cpx.zero) (Cpx.mul (x.coeff k) c))
        (finSumCpx (fun j => Cpx.mul _ Cpx.zero))
  rw [Cpx.zero_mul, Cpx.mul_zero, Cpx.add_zero, Cpx.zero_add,
      finSumCpx_congr (fun _ => Cpx.zero_mul _), finSumCpx_congr (fun _ => Cpx.mul_zero _),
      finSumCpx_zero, Cpx.mul_comm]

private theorem ofCpx_mul_ofCpx (c d : Cpx F) :
    ofCpx (n := n) (Cpx.mul c d) = CyclicRing.mul (ofCpx c) (ofCpx d) := by
  apply CyclicRing.ext
  · rfl
  · intro k
    show Cpx.zero = Cpx.add (Cpx.add (Cpx.mul c Cpx.zero) (Cpx.mul Cpx.zero d))
      (finSumCpx (fun _ => Cpx.mul Cpx.zero Cpx.zero))
    rw [Cpx.mul_zero, Cpx.zero_mul, Cpx.add_zero,
        finSumCpx_congr (fun _ => Cpx.zero_mul _), finSumCpx_zero, Cpx.add_zero]

instance peirce0VecSpace {ω : Cpx F} : CpxVecSpace F (Peirce0 F (n := n) ω M) where
  zero := ⟨mZero, mSmul_zero _⟩
  add x y := ⟨mAdd x.val y.val, by rw [mSmul_add, x.prop, y.prop]⟩
  neg x := ⟨mNeg x.val, by rw [mSmul_neg, x.prop]⟩
  smul c x := ⟨mSmul (ofCpx c) x.val, by
    rw [← mul_mSmul, ← ofCpx_mul_comm, mul_mSmul, x.prop]⟩
  add_comm x y := Peirce0.ext (mAdd_comm _ _)
  add_assoc x y z := Peirce0.ext (mAdd_assoc _ _ _)
  zero_add x := Peirce0.ext (mZero_add _)
  add_neg_cancel x := Peirce0.ext (mAdd_neg_cancel _)
  smul_add c x y := Peirce0.ext (mSmul_add _ _ _)
  add_smul c d x := Peirce0.ext (by
    dsimp only
    have h : ofCpx (n := n) (Cpx.add c d) = CyclicRing.add (ofCpx c) (ofCpx d) :=
      CyclicRing.ext rfl (fun _ => (Cpx.add_zero Cpx.zero).symm)
    rw [h, add_mSmul])
  mul_smul c d x := Peirce0.ext (by dsimp only; rw [ofCpx_mul_ofCpx, mul_mSmul])
  one_smul x := Peirce0.ext (one_mSmul _)

instance peirceMVecSpace {ω : Cpx F} (m : Fin n) : CpxVecSpace F (PeirceM F ω M m) where
  zero := ⟨mZero, mSmul_zero _⟩
  add x y := ⟨mAdd x.val y.val, by rw [mSmul_add, x.prop, y.prop]⟩
  neg x := ⟨mNeg x.val, by rw [mSmul_neg, x.prop]⟩
  smul c x := ⟨mSmul (ofCpx c) x.val, by
    rw [← mul_mSmul, ← ofCpx_mul_comm, mul_mSmul, x.prop]⟩
  add_comm x y := PeirceM.ext (mAdd_comm _ _)
  add_assoc x y z := PeirceM.ext (mAdd_assoc _ _ _)
  zero_add x := PeirceM.ext (mZero_add _)
  add_neg_cancel x := PeirceM.ext (mAdd_neg_cancel _)
  smul_add c x y := PeirceM.ext (mSmul_add _ _ _)
  add_smul c d x := PeirceM.ext (by
    dsimp only
    have h : ofCpx (n := n) (Cpx.add c d) = CyclicRing.add (ofCpx c) (ofCpx d) :=
      CyclicRing.ext rfl (fun _ => (Cpx.add_zero Cpx.zero).symm)
    rw [h, add_mSmul])
  mul_smul c d x := PeirceM.ext (by dsimp only; rw [ofCpx_mul_ofCpx, mul_mSmul])
  one_smul x := PeirceM.ext (one_mSmul _)

theorem proj0_add {ω : Cpx F} (hω : PrimRoot F n ω) (x y : M) :
    proj0 hω (mAdd x y) = vAdd (proj0 hω x) (proj0 hω y) :=
  Peirce0.ext (mSmul_add _ _ _)

theorem proj0_sub {ω : Cpx F} (hω : PrimRoot F n ω) (x y : M) :
    proj0 hω (mSub x y) = vSub (proj0 hω x) (proj0 hω y) :=
  Peirce0.ext (mSmul_sub _ _ _)

theorem proj0_smul {ω : Cpx F} (hω : PrimRoot F n ω) (a : CyclicRing F n) (x : M) :
    proj0 hω (mSmul a x) = vSmul (chi0 a) (proj0 hω x) := by
  apply Peirce0.ext
  change mSmul (e0 (n := n) ω) (mSmul a x) = mSmul (ofCpx (chi0 a)) (mSmul (e0 (n := n) ω) x)
  rw [← mul_mSmul, ← mul_mSmul]
  have h : CyclicRing.mul (e0 (n := n) ω) a = CyclicRing.mul (ofCpx (chi0 a)) (e0 (n := n) ω) :=
    dft_inj hω (by rw [chi0_mul, chi0_mul, chi0_e0, chi0_ofCpx, Cpx.one_mul, Cpx.mul_one])
      (fun r => by rw [chiM_mul hω, chiM_mul hω, chiM_e0 hω, Cpx.zero_mul, Cpx.mul_zero])
  rw [h]

theorem projM_add {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) (x y : M) :
    projM hω m (mAdd x y) = vAdd (projM hω m x) (projM hω m y) :=
  PeirceM.ext (mSmul_add _ _ _)

theorem projM_sub {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) (x y : M) :
    projM hω m (mSub x y) = vSub (projM hω m x) (projM hω m y) :=
  PeirceM.ext (mSmul_sub _ _ _)

theorem projM_smul {ω : Cpx F} (hω : PrimRoot F n ω) (m : Fin n) (a : CyclicRing F n) (x : M) :
    projM hω m (mSmul a x) = vSmul (chiM ω m a) (projM hω m x) := by
  apply PeirceM.ext
  change mSmul (eM ω m) (mSmul a x) = mSmul (ofCpx (chiM ω m a)) (mSmul (eM ω m) x)
  rw [← mul_mSmul, ← mul_mSmul]
  have h : CyclicRing.mul (eM ω m) a = CyclicRing.mul (ofCpx (chiM ω m a)) (eM ω m) :=
    dft_inj hω (by rw [chi0_mul, chi0_mul, chi0_eM, Cpx.zero_mul, Cpx.mul_zero])
      (fun r => by
        rw [chiM_mul hω, chiM_mul hω, chiM_eM hω, chiM_ofCpx]
        by_cases hr : r = m
        · subst hr; simp [Cpx.one_mul, Cpx.mul_one]
        · simp [hr, Cpx.zero_mul, Cpx.mul_zero])
  rw [h]

end CyclicModule

/-! Classical Normed & Banach Spaces over K = F(i) -/

section ClassicalBanach

open OSF Cpx CyclicModule

variable {F : Type} [OrderedSqrtField F]

structure ClassicalNorm (F : Type) [OrderedSqrtField F] (V : Type) [CpxVecSpace F V] where
  norm : V → F
  norm_nonneg : ∀ x, fLe fZero (norm x)
  norm_eq_zero : ∀ x, norm x = fZero → x = vZero (F := F)
  norm_smul : ∀ c x, norm (vSmul c x) = fMul (cpxAbs c) (norm x)
  norm_add : ∀ x y, fLe (norm (vAdd (F := F) x y)) (fAdd (norm x) (norm y))

theorem ClassicalNorm.ext {V : Type} [CpxVecSpace F V] {c1 c2 : ClassicalNorm F V}
    (h : ∀ x, c1.norm x = c2.norm x) : c1 = c2 := by
  cases c1; cases c2; simp at h; congr; funext x; exact h x

def ClassicalConvergesTo {V : Type} [CpxVecSpace F V] (cn : ClassicalNorm F V)
    (seq : Nat → V) (L : V) : Prop :=
  ∀ δ : F, fLt fZero δ → ∃ N : Nat, ∀ k : Nat, N ≤ k → fLe (cn.norm (vSub (seq k) L)) δ

def ClassicalIsCauchy {V : Type} [CpxVecSpace F V] (cn : ClassicalNorm F V)
    (seq : Nat → V) : Prop :=
  ∀ δ : F, fLt fZero δ → ∃ N : Nat, ∀ p q : Nat, N ≤ p → N ≤ q →
    fLe (cn.norm (vSub (seq p) (seq q))) δ

def ClassicalBanach {V : Type} [CpxVecSpace F V] (cn : ClassicalNorm F V) : Prop :=
  ∀ seq : Nat → V, ClassicalIsCauchy cn seq → ∃ L : V, ClassicalConvergesTo cn seq L

end ClassicalBanach

/-! Normed and Banach n-Cyclic Refined Neutrosophic Vector Spaces -/

section CyclicBanach

open OSF Cpx CyclicRing CyclicModule

variable {F : Type} [OrderedSqrtField F] {n : Nat} {M : Type} [CyclicModule F n M]

/-- Definition of a Normed n-Cyclic Refined Neutrosophic Vector Space (A_+-valued norm). -/
structure CyclicNorm (F : Type) [OrderedSqrtField F] {n : Nat} (ω : Cpx F) (M : Type)
    [CyclicModule F n M] where
  cnorm : M → CyclicRing F n
  cnorm_pos : ∀ x, IsSpecPos ω (cnorm x)
  cnorm_eq_zero : ∀ x, cnorm x = CyclicRing.zero → x = mZero
  cnorm_smul : ∀ a x, cnorm (mSmul a x) = CyclicRing.mul (specAbs ω a) (cnorm x)
  cnorm_add : ∀ x y, specLe ω (cnorm (mAdd x y)) (CyclicRing.add (cnorm x) (cnorm y))

theorem CyclicNorm.ext {ω : Cpx F} {c1 c2 : CyclicNorm F (n := n) ω M}
    (h : ∀ x, c1.cnorm x = c2.cnorm x) : c1 = c2 := by
  cases c1; cases c2; simp at h; congr; funext x; exact h x

theorem CyclicNorm.cnorm_zero {ω : Cpx F} (hω : PrimRoot F n ω) (cn : CyclicNorm F (n := n) ω M) :
    cn.cnorm mZero = CyclicRing.zero := by
  have h := cn.cnorm_smul CyclicRing.zero mZero
  rw [zero_mSmul, (specAbs_eq_zero hω).mpr rfl, CyclicRing.zero_mul hω] at h
  exact h

theorem CyclicNorm.cnorm_neg {ω : Cpx F} (hω : PrimRoot F n ω) (cn : CyclicNorm F (n := n) ω M) (x : M) :
    cn.cnorm (mNeg x) = cn.cnorm x := by
  have hneg : mNeg x = mSmul (CyclicRing.neg CyclicRing.one) x := by
    rw [neg_mSmul, one_mSmul]
  rw [hneg, cn.cnorm_smul, specAbs_neg hω, specAbs_one hω, CyclicRing.one_mul hω]

theorem CyclicNorm.cnorm_sub_symm {ω : Cpx F} (hω : PrimRoot F n ω)
    (cn : CyclicNorm F (n := n) ω M) (x y : M) :
    cn.cnorm (mSub x y) = cn.cnorm (mSub y x) := by
  have h : mSub y x = mNeg (mSub x y) := by
    unfold mSub; rw [mNeg_add, mNeg_neg, mAdd_comm]
  rw [h, cn.cnorm_neg hω]

/-- Reverse triangle inequality in the spectral partial order. -/
theorem CyclicNorm.reverse_triangle {ω : Cpx F} (hω : PrimRoot F n ω)
    (cn : CyclicNorm F (n := n) ω M) (x y : M) :
    specLe ω (specAbs ω (CyclicRing.sub (cn.cnorm x) (cn.cnorm y))) (cn.cnorm (mSub x y)) := by
  have h1 : specLe ω (cn.cnorm x) (CyclicRing.add (cn.cnorm (mSub x y)) (cn.cnorm y)) := by
    have htri := cn.cnorm_add (mSub x y) y
    rw [mSub_add_cancel] at htri
    exact htri
  have h2 : specLe ω (cn.cnorm y) (CyclicRing.add (cn.cnorm (mSub x y)) (cn.cnorm x)) := by
    have hy : y = mAdd (mSub y x) x := (mSub_add_cancel y x).symm
    have htri := cn.cnorm_add (mSub y x) x
    rw [← hy, cn.cnorm_sub_symm hω y x] at htri
    exact htri
  rw [specLe_iff_chi] at h1 h2 ⊢
  refine ⟨⟨?_, ?_⟩, fun m => ⟨?_, ?_⟩⟩
  · rw [chi0_specAbs, chi0_sub]
    have him : (Cpx.sub (chi0 (cn.cnorm x)) (chi0 (cn.cnorm y))).im = fZero := by
      show fSub (chi0 (cn.cnorm x)).im (chi0 (cn.cnorm y)).im = fZero
      rw [(cn.cnorm_pos x).1.2, (cn.cnorm_pos y).1.2, OSF.sub_self]
    have habs : Cpx.cpxAbs (Cpx.sub (chi0 (cn.cnorm x)) (chi0 (cn.cnorm y))) =
        fAbs (fSub (chi0 (cn.cnorm x)).re (chi0 (cn.cnorm y)).re) := by
      unfold Cpx.cpxAbs Cpx.normSq fAbs
      rw [him, OSF.mul_zero, OSF.add_zero]; rfl
    rw [habs]
    apply OSF.abs_le_iff.mpr
    constructor
    · have h2r := h2.1.1
      rw [chi0_add] at h2r
      have hsub := OSF.sub_nonneg_of_le h2r
      have hle : fLe (fSub (chi0 (cn.cnorm y)).re (chi0 (cn.cnorm x)).re) (chi0 (cn.cnorm (mSub x y))).re := by
        apply OSF.le_of_sub_nonneg
        have heq : fSub (chi0 (cn.cnorm (mSub x y))).re (fSub (chi0 (cn.cnorm y)).re (chi0 (cn.cnorm x)).re) =
            fSub (fAdd (chi0 (cn.cnorm (mSub x y))).re (chi0 (cn.cnorm x)).re) (chi0 (cn.cnorm y)).re := by
          simp only [OSF.sub_def, OSF.neg_add, OSF.neg_neg, OSF.add_assoc]
          rw [OSF.add_comm (fNeg (chi0 (cn.cnorm y)).re)]
        rw [heq]; exact hsub
      have hneg := OSF.neg_le_neg hle
      rw [OSF.neg_sub] at hneg; exact hneg
    · have h1r := h1.1.1
      rw [chi0_add] at h1r
      apply OSF.le_of_sub_nonneg
      have heq : fSub (chi0 (cn.cnorm (mSub x y))).re (fSub (chi0 (cn.cnorm x)).re (chi0 (cn.cnorm y)).re) =
          fSub (fAdd (chi0 (cn.cnorm (mSub x y))).re (chi0 (cn.cnorm y)).re) (chi0 (cn.cnorm x)).re := by
        simp only [OSF.sub_def, OSF.neg_add, OSF.neg_neg, OSF.add_assoc]
        rw [OSF.add_comm (fNeg (chi0 (cn.cnorm x)).re)]
      rw [heq]; exact OSF.sub_nonneg_of_le h1r
  · rw [chi0_specAbs]; exact (cn.cnorm_pos (mSub x y)).1.2.symm
  · rw [chiM_specAbs hω, chiM_sub]
    have him : (Cpx.sub (chiM ω m (cn.cnorm x)) (chiM ω m (cn.cnorm y))).im = fZero := by
      show fSub (chiM ω m (cn.cnorm x)).im (chiM ω m (cn.cnorm y)).im = fZero
      rw [(cn.cnorm_pos x).2 m |>.2, (cn.cnorm_pos y).2 m |>.2, OSF.sub_self]
    have habs : Cpx.cpxAbs (Cpx.sub (chiM ω m (cn.cnorm x)) (chiM ω m (cn.cnorm y))) =
        fAbs (fSub (chiM ω m (cn.cnorm x)).re (chiM ω m (cn.cnorm y)).re) := by
      unfold Cpx.cpxAbs Cpx.normSq fAbs
      rw [him, OSF.mul_zero, OSF.add_zero]; rfl
    rw [habs]
    apply OSF.abs_le_iff.mpr
    constructor
    · have h2r := (h2.2 m).1
      rw [chiM_add] at h2r
      have hsub := OSF.sub_nonneg_of_le h2r
      have hle : fLe (fSub (chiM ω m (cn.cnorm y)).re (chiM ω m (cn.cnorm x)).re)
                     (chiM ω m (cn.cnorm (mSub x y))).re := by
        apply OSF.le_of_sub_nonneg
        have heq : fSub (chiM ω m (cn.cnorm (mSub x y))).re
                        (fSub (chiM ω m (cn.cnorm y)).re (chiM ω m (cn.cnorm x)).re) =
            fSub (fAdd (chiM ω m (cn.cnorm (mSub x y))).re (chiM ω m (cn.cnorm x)).re)
                 (chiM ω m (cn.cnorm y)).re := by
          simp only [OSF.sub_def, OSF.neg_add, OSF.neg_neg, OSF.add_assoc]
          rw [OSF.add_comm (fNeg (chiM ω m (cn.cnorm y)).re)]
        rw [heq]; exact hsub
      have hneg := OSF.neg_le_neg hle
      rw [OSF.neg_sub] at hneg; exact hneg
    · have h1r := (h1.2 m).1
      rw [chiM_add] at h1r
      apply OSF.le_of_sub_nonneg
      have heq : fSub (chiM ω m (cn.cnorm (mSub x y))).re
                      (fSub (chiM ω m (cn.cnorm x)).re (chiM ω m (cn.cnorm y)).re) =
          fSub (fAdd (chiM ω m (cn.cnorm (mSub x y))).re (chiM ω m (cn.cnorm y)).re)
               (chiM ω m (cn.cnorm x)).re := by
        simp only [OSF.sub_def, OSF.neg_add, OSF.neg_neg, OSF.add_assoc]
        rw [OSF.add_comm (fNeg (chiM ω m (cn.cnorm x)).re)]
      rw [heq]; exact OSF.sub_nonneg_of_le h1r
  · rw [chiM_specAbs hω]; exact (cn.cnorm_pos (mSub x y)).2 m |>.2.symm

/-! Norm Peirce-Equivariance & Exact Classification Bijection for Normed Spaces -/

theorem chi0_cnorm_proj0 {ω : Cpx F} (hω : PrimRoot F n ω)
    (cn : CyclicNorm F (n := n) ω M) (x : M) :
    chi0 (cn.cnorm (proj0 hω x).val) = chi0 (cn.cnorm x) := by
  change chi0 (cn.cnorm (mSmul (e0 (n := n) ω) x)) = chi0 (cn.cnorm x)
  rw [cn.cnorm_smul, specAbs_e0 hω, chi0_mul, chi0_e0, Cpx.one_mul]

theorem chiM_cnorm_projM {ω : Cpx F} (hω : PrimRoot F n ω)
    (cn : CyclicNorm F (n := n) ω M) (m : Fin n) (x : M) :
    chiM ω m (cn.cnorm (projM hω m x).val) = chiM ω m (cn.cnorm x) := by
  change chiM ω m (cn.cnorm (mSmul (eM ω m) x)) = chiM ω m (cn.cnorm x)
  rw [cn.cnorm_smul, specAbs_eM hω, chiM_mul hω, chiM_eM hω]
  simp only [ite_true, Cpx.one_mul]

def toClassicalNorm0 {ω : Cpx F} (hω : PrimRoot F n ω) (cn : CyclicNorm F (n := n) ω M) :
    ClassicalNorm F (Peirce0 F (n := n) ω M) where
  norm x := (chi0 (cn.cnorm x.val)).re
  norm_nonneg x := (cn.cnorm_pos x.val).1.1
  norm_eq_zero x hx := by
    apply Peirce0.ext
    apply cn.cnorm_eq_zero
    apply dft_inj hω
    · rw [chi0_zero]
      exact Cpx.ext hx (cn.cnorm_pos x.val).1.2
    · intro r
      rw [chiM_zero, ← x.prop, cn.cnorm_smul, specAbs_e0 hω, chiM_mul hω, chiM_e0 hω, Cpx.zero_mul]
  norm_smul c x := by
    change (chi0 (cn.cnorm (mSmul (ofCpx c) x.val))).re = fMul (cpxAbs c) (chi0 (cn.cnorm x.val)).re
    rw [cn.cnorm_smul, chi0_mul, chi0_specAbs, chi0_ofCpx]
    show fSub (fMul (cpxAbs c) (chi0 (cn.cnorm x.val)).re) (fMul fZero (chi0 (cn.cnorm x.val)).im) = _
    rw [OSF.zero_mul, OSF.sub_zero]
  norm_add x y := by
    have h := (specLe_iff_chi.mp (cn.cnorm_add x.val y.val)).1.1
    rw [chi0_add] at h; exact h

def toClassicalNormM {ω : Cpx F} (hω : PrimRoot F n ω) (cn : CyclicNorm F (n := n) ω M) (m : Fin n) :
    ClassicalNorm F (PeirceM F ω M m) where
  norm x := (chiM ω m (cn.cnorm x.val)).re
  norm_nonneg x := (cn.cnorm_pos x.val).2 m |>.1
  norm_eq_zero x hx := by
    apply PeirceM.ext
    apply cn.cnorm_eq_zero
    apply dft_inj hω
    · rw [chi0_zero, ← x.prop, cn.cnorm_smul, specAbs_eM hω, chi0_mul, chi0_eM, Cpx.zero_mul]
    · intro r
      rw [chiM_zero]
      by_cases hr : r = m
      · subst hr; exact Cpx.ext hx ((cn.cnorm_pos x.val).2 r).2
      · rw [← x.prop, cn.cnorm_smul, specAbs_eM hω, chiM_mul hω, chiM_eM hω]
        simp only [hr, ite_false, Cpx.zero_mul]
  norm_smul c x := by
    change (chiM ω m (cn.cnorm (mSmul (ofCpx c) x.val))).re = fMul (cpxAbs c) (chiM ω m (cn.cnorm x.val)).re
    rw [cn.cnorm_smul, chiM_mul hω, chiM_specAbs hω, chiM_ofCpx]
    show fSub (fMul (cpxAbs c) (chiM ω m (cn.cnorm x.val)).re) (fMul fZero (chiM ω m (cn.cnorm x.val)).im) = _
    rw [OSF.zero_mul, OSF.sub_zero]
  norm_add x y := by
    have h := (specLe_iff_chi.mp (cn.cnorm_add x.val y.val)).2 m |>.1
    rw [chiM_add] at h; exact h

def ofClassicalNorms {ω : Cpx F} (hω : PrimRoot F n ω)
    (n0 : ClassicalNorm F (Peirce0 F (n := n) ω M))
    (nM : ∀ m : Fin n, ClassicalNorm F (PeirceM F ω M m)) :
    CyclicNorm F (n := n) ω M where
  cnorm x := invDFT ω (Cpx.ofReal (n0.norm (proj0 hω x)))
                      (fun m => Cpx.ofReal ((nM m).norm (projM hω m x)))
  cnorm_pos x :=
    ⟨by rw [chi0_invDFT]; exact isRealNonneg_ofReal (n0.norm_nonneg _),
     fun m => by rw [chiM_invDFT hω]; exact isRealNonneg_ofReal ((nM m).norm_nonneg _)⟩
  cnorm_eq_zero x hx := by
    apply peirce_ext hω
    · have h0 := congrArg (fun z => (chi0 z).re) hx
      rw [chi0_invDFT, chi0_zero] at h0
      exact (n0.norm_eq_zero (proj0 hω x) h0).trans (Peirce0.ext (mSmul_zero _).symm)
    · intro m
      have hm := congrArg (fun z => (chiM ω m z).re) hx
      rw [chiM_invDFT hω, chiM_zero] at hm
      exact ((nM m).norm_eq_zero (projM hω m x) hm).trans (PeirceM.ext (mSmul_zero _).symm)
  cnorm_smul a x := by
    apply dft_inj hω
    · rw [chi0_invDFT, chi0_mul, chi0_specAbs, chi0_invDFT, ← Cpx.ofReal_mul,
          proj0_smul hω, n0.norm_smul]
    · intro m
      rw [chiM_invDFT hω, chiM_mul hω, chiM_specAbs hω, chiM_invDFT hω, ← Cpx.ofReal_mul,
          projM_smul hω, (nM m).norm_smul]
  cnorm_add x y := by
    rw [specLe_iff_chi]
    refine ⟨⟨?_, ?_⟩, fun m => ⟨?_, ?_⟩⟩
    · rw [chi0_invDFT, chi0_add, chi0_invDFT, chi0_invDFT, proj0_add hω]; exact n0.norm_add _ _
    · rw [chi0_invDFT, chi0_add, chi0_invDFT, chi0_invDFT]; exact (OSF.add_zero fZero).symm
    · rw [chiM_invDFT hω, chiM_add, chiM_invDFT hω, chiM_invDFT hω, projM_add hω]
      exact (nM m).norm_add _ _
    · rw [chiM_invDFT hω, chiM_add, chiM_invDFT hω, chiM_invDFT hω]; exact (OSF.add_zero fZero).symm

theorem norm_roundtrip_cyclic {ω : Cpx F} (hω : PrimRoot F n ω) (cn : CyclicNorm F (n := n) ω M) :
    ofClassicalNorms hω (toClassicalNorm0 hω cn) (toClassicalNormM hω cn) = cn := by
  apply CyclicNorm.ext; intro x
  apply dft_inj hω
  · change chi0 (invDFT ω _ _) = chi0 (cn.cnorm x)
    rw [chi0_invDFT]; change Cpx.ofReal (chi0 (cn.cnorm (proj0 hω x).val)).re = chi0 (cn.cnorm x)
    rw [chi0_cnorm_proj0 hω]; exact Cpx.ext rfl (cn.cnorm_pos x).1.2.symm
  · intro m
    change chiM ω m (invDFT ω _ _) = chiM ω m (cn.cnorm x)
    rw [chiM_invDFT hω]
    change Cpx.ofReal (chiM ω m (cn.cnorm (projM hω m x).val)).re = chiM ω m (cn.cnorm x)
    rw [chiM_cnorm_projM hω]; exact Cpx.ext rfl ((cn.cnorm_pos x).2 m).2.symm

theorem norm_roundtrip_0 {ω : Cpx F} (hω : PrimRoot F n ω)
    (n0 : ClassicalNorm F (Peirce0 F (n := n) ω M))
    (nM : ∀ m : Fin n, ClassicalNorm F (PeirceM F ω M m)) :
    toClassicalNorm0 hω (ofClassicalNorms hω n0 nM) = n0 := by
  apply ClassicalNorm.ext; intro x
  change n0.norm (proj0 hω x.val) = n0.norm x
  congr 1; exact Peirce0.ext x.prop

theorem norm_roundtrip_M {ω : Cpx F} (hω : PrimRoot F n ω)
    (n0 : ClassicalNorm F (Peirce0 F (n := n) ω M))
    (nM : ∀ m : Fin n, ClassicalNorm F (PeirceM F ω M m))
    (m : Fin n) :
    toClassicalNormM hω (ofClassicalNorms hω n0 nM) m = nM m := by
  apply ClassicalNorm.ext; intro x
  change (chiM ω m (invDFT ω _ _)).re = (nM m).norm x
  rw [chiM_invDFT hω]
  change (nM m).norm (projM hω m x.val) = (nM m).norm x
  congr 1; exact PeirceM.ext x.prop

/-! Neutrosophic Convergence, Cauchy Sequences, and Banach Spaces -/

/-- A sequence converges in a normed n-cyclic refined neutrosophic vector space if for every
    strictly positive eps in A_{++}, eventually ||seq k - L||_A <= eps. -/
def CyclicConvergesTo {ω : Cpx F} (cn : CyclicNorm F (n := n) ω M)
    (seq : Nat → M) (L : M) : Prop :=
  ∀ ε : CyclicRing F n, IsSpecStrictPos ω ε →
    ∃ N : Nat, ∀ k : Nat, N ≤ k → specLe ω (cn.cnorm (mSub (seq k) L)) ε

/-- A sequence is Cauchy in a normed n-cyclic refined neutrosophic vector space if for every
    strictly positive eps in A_{++}, eventually ||seq p - seq q||_A <= eps. -/
def CyclicIsCauchy {ω : Cpx F} (cn : CyclicNorm F (n := n) ω M) (seq : Nat → M) : Prop :=
  ∀ ε : CyclicRing F n, IsSpecStrictPos ω ε →
    ∃ N : Nat, ∀ p q : Nat, N ≤ p → N ≤ q → specLe ω (cn.cnorm (mSub (seq p) (seq q))) ε

/-- Definition of a Banach n-Cyclic Refined Neutrosophic Vector Space:
    a normed n-cyclic refined neutrosophic vector space in which every Cauchy sequence converges. -/
def CyclicBanach {ω : Cpx F} (cn : CyclicNorm F (n := n) ω M) : Prop :=
  ∀ seq : Nat → M, CyclicIsCauchy cn seq → ∃ L : M, CyclicConvergesTo cn seq L

/-- Order-Unit Equivalence for Convergence: A_{++}-convergence iff scalar F_{>0}-convergence. -/
theorem cyclicConverges_iff_scalar {ω : Cpx F} (cn : CyclicNorm F (n := n) ω M)
    (seq : Nat → M) (L : M) :
    CyclicConvergesTo cn seq L ↔
    ∀ δ : F, fLt fZero δ → ∃ N : Nat, ∀ k : Nat, N ≤ k →
      specLe ω (cn.cnorm (mSub (seq k) L)) (CyclicRing.ofReal δ) := by
  constructor
  · intro h δ hδ; exact h (CyclicRing.ofReal δ) (scalar_pos_strictPos hδ)
  · intro h ε hε
    obtain ⟨δ, hδ, hle⟩ := order_unit_exists hε
    obtain ⟨N, hN⟩ := h δ hδ
    exact ⟨N, fun k hk => specLe_trans ω (hN k hk) hle⟩

/-- Order-Unit Equivalence for Cauchy Sequences: A_{++}-Cauchy iff scalar F_{>0}-Cauchy. -/
theorem cyclicCauchy_iff_scalar {ω : Cpx F} (cn : CyclicNorm F (n := n) ω M) (seq : Nat → M) :
    CyclicIsCauchy cn seq ↔
    ∀ δ : F, fLt fZero δ → ∃ N : Nat, ∀ p q : Nat, N ≤ p → N ≤ q →
      specLe ω (cn.cnorm (mSub (seq p) (seq q))) (CyclicRing.ofReal δ) := by
  constructor
  · intro h δ hδ; exact h (CyclicRing.ofReal δ) (scalar_pos_strictPos hδ)
  · intro h ε hε
    obtain ⟨δ, hδ, hle⟩ := order_unit_exists hε
    obtain ⟨N, hN⟩ := h δ hδ
    exact ⟨N, fun p q hp hq => specLe_trans ω (hN p q hp hq) hle⟩

/-- Peirce Equivalence for Convergence: seq -> L iff every Peirce component converges classically. -/
theorem cyclicConverges_iff_peirce {ω : Cpx F} (hω : PrimRoot F n ω)
    (cn : CyclicNorm F (n := n) ω M) (seq : Nat → M) (L : M) :
    CyclicConvergesTo cn seq L ↔
    (ClassicalConvergesTo (toClassicalNorm0 hω cn) (fun k => proj0 hω (seq k)) (proj0 hω L) ∧
     ∀ m : Fin n, ClassicalConvergesTo (toClassicalNormM hω cn m)
      (fun k => projM hω m (seq k)) (projM hω m L)) := by
  rw [cyclicConverges_iff_scalar]
  constructor
  · intro h
    refine ⟨fun δ hδ => ?_, fun m δ hδ => ?_⟩
    · obtain ⟨N, hN⟩ := h δ hδ
      refine ⟨N, fun k hk => ?_⟩
      have hle := (specLe_iff_chi.mp (hN k hk)).1.1
      change fLe (chi0 (cn.cnorm (vSub (proj0 hω (seq k)) (proj0 hω L)).val)).re δ
      rw [← proj0_sub hω, chi0_cnorm_proj0 hω]; exact hle
    · obtain ⟨N, hN⟩ := h δ hδ
      refine ⟨N, fun k hk => ?_⟩
      have hle := ((specLe_iff_chi.mp (hN k hk)).2 m).1
      rw [CyclicRing.ofReal, chiM_ofCpx] at hle
      change fLe (chiM ω m (cn.cnorm (vSub (projM hω m (seq k)) (projM hω m L)).val)).re δ
      rw [← projM_sub hω, chiM_cnorm_projM hω]; exact hle
  · rintro ⟨h0, hM⟩ δ hδ
    obtain ⟨N0, hN0⟩ := h0 δ hδ
    have hNM : ∀ m : Fin n, ∃ Nm : Nat, ∀ k : Nat, Nm ≤ k →
        fLe (chiM ω m (cn.cnorm (mSub (seq k) L))).re δ := by
      intro m
      obtain ⟨Nm, hNm⟩ := hM m δ hδ
      refine ⟨Nm, fun k hk => ?_⟩
      have h1 := hNm k hk
      change fLe (chiM ω m (cn.cnorm (vSub (projM hω m (seq k)) (projM hω m L)).val)).re δ at h1
      rw [← projM_sub hω, chiM_cnorm_projM hω] at h1; exact h1
    let NM : Fin n → Nat := fun m => Classical.choose (hNM m)
    have hNM_spec : ∀ m k, NM m ≤ k → fLe (chiM ω m (cn.cnorm (mSub (seq k) L))).re δ :=
      fun m => Classical.choose_spec (hNM m)
    refine ⟨finMaxNat N0 NM, fun k hk => ?_⟩
    rw [specLe_iff_chi]
    refine ⟨⟨?_, (cn.cnorm_pos _).1.2⟩, fun m => ?_⟩
    · have h1 := hN0 k (Nat.le_trans (le_finMaxNat_base N0 NM) hk)
      change fLe (chi0 (cn.cnorm (vSub (proj0 hω (seq k)) (proj0 hω L)).val)).re δ at h1
      rw [← proj0_sub hω, chi0_cnorm_proj0 hω] at h1; exact h1
    · rw [CyclicRing.ofReal, chiM_ofCpx]
      exact ⟨hNM_spec m k (Nat.le_trans (le_finMaxNat_at N0 NM m) hk), ((cn.cnorm_pos _).2 m).2⟩

/-- Peirce Equivalence for Cauchy Sequences: seq is Cauchy iff every Peirce component is classically Cauchy. -/
theorem cyclicCauchy_iff_peirce {ω : Cpx F} (hω : PrimRoot F n ω)
    (cn : CyclicNorm F (n := n) ω M) (seq : Nat → M) :
    CyclicIsCauchy cn seq ↔
    (ClassicalIsCauchy (toClassicalNorm0 hω cn) (fun k => proj0 hω (seq k)) ∧
     ∀ m : Fin n, ClassicalIsCauchy (toClassicalNormM hω cn m) (fun k => projM hω m (seq k))) := by
  rw [cyclicCauchy_iff_scalar]
  constructor
  · intro h
    refine ⟨fun δ hδ => ?_, fun m δ hδ => ?_⟩
    · obtain ⟨N, hN⟩ := h δ hδ
      refine ⟨N, fun p q hp hq => ?_⟩
      have hle := (specLe_iff_chi.mp (hN p q hp hq)).1.1
      change fLe (chi0 (cn.cnorm (vSub (proj0 hω (seq p)) (proj0 hω (seq q))).val)).re δ
      rw [← proj0_sub hω, chi0_cnorm_proj0 hω]; exact hle
    · obtain ⟨N, hN⟩ := h δ hδ
      refine ⟨N, fun p q hp hq => ?_⟩
      have hle := ((specLe_iff_chi.mp (hN p q hp hq)).2 m).1
      rw [CyclicRing.ofReal, chiM_ofCpx] at hle
      change fLe (chiM ω m (cn.cnorm (vSub (projM hω m (seq p)) (projM hω m (seq q))).val)).re δ
      rw [← projM_sub hω, chiM_cnorm_projM hω]; exact hle
  · rintro ⟨h0, hM⟩ δ hδ
    obtain ⟨N0, hN0⟩ := h0 δ hδ
    have hNM : ∀ m : Fin n, ∃ Nm : Nat, ∀ p q : Nat, Nm ≤ p → Nm ≤ q →
        fLe (chiM ω m (cn.cnorm (mSub (seq p) (seq q)))).re δ := by
      intro m
      obtain ⟨Nm, hNm⟩ := hM m δ hδ
      refine ⟨Nm, fun p q hp hq => ?_⟩
      have h1 := hNm p q hp hq
      change fLe (chiM ω m (cn.cnorm (vSub (projM hω m (seq p)) (projM hω m (seq q))).val)).re δ at h1
      rw [← projM_sub hω, chiM_cnorm_projM hω] at h1; exact h1
    let NM : Fin n → Nat := fun m => Classical.choose (hNM m)
    have hNM_spec : ∀ m p q, NM m ≤ p → NM m ≤ q →
        fLe (chiM ω m (cn.cnorm (mSub (seq p) (seq q)))).re δ :=
      fun m => Classical.choose_spec (hNM m)
    refine ⟨finMaxNat N0 NM, fun p q hp hq => ?_⟩
    rw [specLe_iff_chi]
    refine ⟨⟨?_, (cn.cnorm_pos _).1.2⟩, fun m => ?_⟩
    · have h1 := hN0 p q (Nat.le_trans (le_finMaxNat_base N0 NM) hp) (Nat.le_trans (le_finMaxNat_base N0 NM) hq)
      change fLe (chi0 (cn.cnorm (vSub (proj0 hω (seq p)) (proj0 hω (seq q))).val)).re δ at h1
      rw [← proj0_sub hω, chi0_cnorm_proj0 hω] at h1; exact h1
    · rw [CyclicRing.ofReal, chiM_ofCpx]
      exact ⟨hNM_spec m p q (Nat.le_trans (le_finMaxNat_at N0 NM m) hp)
                             (Nat.le_trans (le_finMaxNat_at N0 NM m) hq),
             ((cn.cnorm_pos _).2 m).2⟩

/-- COMPLETE CLASSIFICATION THEOREM FOR BANACH n-CYCLIC REFINED NEUTROSOPHIC VECTOR SPACES:
    A normed n-cyclic refined neutrosophic vector space M is Banach iff every Peirce summand
    M_0, M_1, ..., M_n is a classical Banach space over K = F(i). -/
theorem cyclicBanach_iff_peirce_banach {ω : Cpx F} (hω : PrimRoot F n ω)
    (cn : CyclicNorm F (n := n) ω M) :
    CyclicBanach cn ↔
    (ClassicalBanach (toClassicalNorm0 hω cn) ∧
     ∀ m : Fin n, ClassicalBanach (toClassicalNormM hω cn m)) := by
  constructor
  · intro hB
    refine ⟨fun seq0 hc0 => ?_, fun m seqM hcM => ?_⟩
    · have hc : CyclicIsCauchy cn (fun k => (seq0 k).val) := by
        rw [cyclicCauchy_iff_peirce hω]
        refine ⟨?_, fun r => ?_⟩
        · have heq : (fun k => proj0 hω (seq0 k).val) = seq0 := by
            funext k; exact Peirce0.ext (seq0 k).prop
          rw [heq]; exact hc0
        · intro δ hδ
          refine ⟨0, fun p q _ _ => ?_⟩
          dsimp only
          have h0 : projM hω r (seq0 p).val = vZero := by
            apply PeirceM.ext
            change mSmul (eM ω r) (seq0 p).val = mZero
            rw [← (seq0 p).prop, ← mul_mSmul, CyclicRing.mul_comm hω, e0_eM_mul hω, zero_mSmul]
          have h0q : projM hω r (seq0 q).val = vZero := by
            apply PeirceM.ext
            change mSmul (eM ω r) (seq0 q).val = mZero
            rw [← (seq0 q).prop, ← mul_mSmul, CyclicRing.mul_comm hω, e0_eM_mul hω, zero_mSmul]
          rw [h0, h0q]
          have hsub0 : vSub (vZero : PeirceM F ω M r) vZero = vZero := PeirceM.ext (mSub_self mZero)
          rw [hsub0]
          change fLe (chiM ω r (cn.cnorm mZero)).re δ
          rw [cn.cnorm_zero hω, chiM_zero]; exact hδ.1
      obtain ⟨L, hL⟩ := hB (fun k => (seq0 k).val) hc
      rw [cyclicConverges_iff_peirce hω] at hL
      refine ⟨proj0 hω L, ?_⟩
      have heq : (fun k => proj0 hω (seq0 k).val) = seq0 := by
        funext k; exact Peirce0.ext (seq0 k).prop
      rw [heq] at hL; exact hL.1
    · have hc : CyclicIsCauchy cn (fun k => (seqM k).val) := by
        rw [cyclicCauchy_iff_peirce hω]
        refine ⟨fun δ hδ => ?_, fun r => ?_⟩
        · refine ⟨0, fun p q _ _ => ?_⟩
          dsimp only
          have h0p : proj0 hω (seqM p).val = vZero := by
            apply Peirce0.ext
            change mSmul (e0 (n := n) ω) (seqM p).val = mZero
            rw [← (seqM p).prop, ← mul_mSmul, e0_eM_mul hω, zero_mSmul]
          have h0q : proj0 hω (seqM q).val = vZero := by
            apply Peirce0.ext
            change mSmul (e0 (n := n) ω) (seqM q).val = mZero
            rw [← (seqM q).prop, ← mul_mSmul, e0_eM_mul hω, zero_mSmul]
          rw [h0p, h0q]
          have hsub0 : vSub (vZero : Peirce0 F (n := n) ω M) vZero = vZero := Peirce0.ext (mSub_self mZero)
          rw [hsub0]
          change fLe (chi0 (cn.cnorm mZero)).re δ
          rw [cn.cnorm_zero hω, chi0_zero]; exact hδ.1
        · by_cases hr : r = m
          · subst hr
            have heq : (fun k => projM hω r (seqM k).val) = seqM := by
              funext k; exact PeirceM.ext (seqM k).prop
            rw [heq]; exact hcM
          · intro δ hδ
            refine ⟨0, fun p q _ _ => ?_⟩
            dsimp only
            have h0p : projM hω r (seqM p).val = vZero := by
              apply PeirceM.ext
              change mSmul (eM ω r) (seqM p).val = mZero
              rw [← (seqM p).prop, ← mul_mSmul, eM_eM_mul_ne hω hr, zero_mSmul]
            have h0q : projM hω r (seqM q).val = vZero := by
              apply PeirceM.ext
              change mSmul (eM ω r) (seqM q).val = mZero
              rw [← (seqM q).prop, ← mul_mSmul, eM_eM_mul_ne hω hr, zero_mSmul]
            rw [h0p, h0q]
            have hsub0 : vSub (vZero : PeirceM F ω M r) vZero = vZero := PeirceM.ext (mSub_self mZero)
            rw [hsub0]
            change fLe (chiM ω r (cn.cnorm mZero)).re δ
            rw [cn.cnorm_zero hω, chiM_zero]; exact hδ.1
      obtain ⟨L, hL⟩ := hB (fun k => (seqM k).val) hc
      rw [cyclicConverges_iff_peirce hω] at hL
      refine ⟨projM hω m L, ?_⟩
      have heq : (fun k => projM hω m (seqM k).val) = seqM := by
        funext k; exact PeirceM.ext (seqM k).prop
      have hLm := hL.2 m
      rw [heq] at hLm; exact hLm
  · rintro ⟨hB0, hBM⟩ seq hc
    rw [cyclicCauchy_iff_peirce hω] at hc
    obtain ⟨L0, hL0⟩ := hB0 (fun k => proj0 hω (seq k)) hc.1
    have hLM_ex : ∀ m : Fin n, ∃ Lm : PeirceM F ω M m,
        ClassicalConvergesTo (toClassicalNormM hω cn m) (fun k => projM hω m (seq k)) Lm :=
      fun m => hBM m (fun k => projM hω m (seq k)) (hc.2 m)
    let LM : (m : Fin n) → PeirceM F ω M m := fun m => Classical.choose (hLM_ex m)
    have hLM : ∀ m : Fin n,
        ClassicalConvergesTo (toClassicalNormM hω cn m) (fun k => projM hω m (seq k)) (LM m) :=
      fun m => Classical.choose_spec (hLM_ex m)
    let L : M := mAdd L0.val (finSumM (fun m => (LM m).val))
    refine ⟨L, ?_⟩
    rw [cyclicConverges_iff_peirce hω]
    have hp0 : proj0 hω L = L0 := by
      apply Peirce0.ext
      change mSmul (e0 (n := n) ω) (mAdd L0.val (finSumM (fun m => (LM m).val))) = L0.val
      rw [mSmul_add, L0.prop, mSmul_finSumM]
      have hcongr : finSumM (fun m : Fin n => mSmul (e0 (n := n) ω) (LM m).val) =
          finSumM (fun _ : Fin n => (mZero : M)) := by
        apply finSumM_congr; intro m
        rw [← (LM m).prop, ← mul_mSmul, e0_eM_mul hω, zero_mSmul]
      rw [hcongr, finSumM_zero, mAdd_zero]
    have hpM : ∀ r : Fin n, projM hω r L = LM r := by
      intro r
      apply PeirceM.ext
      change mSmul (eM ω r) (mAdd L0.val (finSumM (fun m => (LM m).val))) = (LM r).val
      rw [mSmul_add, ← L0.prop, ← mul_mSmul, CyclicRing.mul_comm hω, e0_eM_mul hω,
          zero_mSmul, mZero_add, mSmul_finSumM]
      have hcongr : finSumM (fun m : Fin n => mSmul (eM ω r) (LM m).val) =
          finSumM (fun m : Fin n => if m = r then (LM r).val else mZero) := by
        apply finSumM_congr; intro m
        by_cases hmr : m = r
        · subst hmr; simp only [ite_true, (LM m).prop]
        · simp only [hmr, ite_false]
          rw [← (LM m).prop, ← mul_mSmul, eM_eM_mul_ne hω (Ne.symm hmr), zero_mSmul]
      rw [hcongr, finSumM_single r (LM r).val]
    rw [hp0]
    exact ⟨hL0, fun m => by rw [hpM m]; exact hLM m⟩

/-! Fundamental Convergence Theorems in Normed n-Cyclic Refined Neutrosophic Spaces -/

/-- Uniqueness of limits in any normed n-cyclic refined neutrosophic vector space. -/
theorem cyclicLimit_unique {ω : Cpx F} (hω : PrimRoot F n ω) (cn : CyclicNorm F (n := n) ω M)
    {seq : Nat → M} {L1 L2 : M}
    (h1 : CyclicConvergesTo cn seq L1) (h2 : CyclicConvergesTo cn seq L2) : L1 = L2 := by
  rw [cyclicConverges_iff_scalar] at h1 h2
  apply mEq_of_sub_eq_zero
  apply cn.cnorm_eq_zero
  apply dft_inj hω
  · rw [chi0_zero]
    have hre : (chi0 (cn.cnorm (mSub L1 L2))).re = fZero := by
      cases OSF.lt_or_ge fZero (chi0 (cn.cnorm (mSub L1 L2))).re with
      | inr hle => exact OSF.le_antisymm hle (cn.cnorm_pos _).1.1
      | inl hpos =>
        -- Choose delta = (1/2) * (1/2) * r < (1/2) * r so 2 * delta < r, contradiction!
        let r := (chi0 (cn.cnorm (mSub L1 L2))).re
        let δ := fMul fHalf (fMul fHalf r)
        have hδ : fLt fZero δ := OSF.mul_pos OSF.half_pos (OSF.mul_pos OSF.half_pos hpos)
        obtain ⟨N1, hN1⟩ := h1 δ hδ
        obtain ⟨N2, hN2⟩ := h2 δ hδ
        let N := Nat.max N1 N2
        have htri : specLe ω (cn.cnorm (mSub L1 L2))
            (CyclicRing.add (cn.cnorm (mSub (seq N) L1)) (cn.cnorm (mSub (seq N) L2))) := by
          have heq : mSub L1 L2 = mAdd (mSub L1 (seq N)) (mSub (seq N) L2) := by
            unfold mSub
            rw [mAdd_assoc, ← mAdd_assoc (mNeg (seq N)), mNeg_add_cancel, mZero_add]
          rw [heq, cn.cnorm_sub_symm hω (seq N) L1]
          exact cn.cnorm_add _ _
        have hbound : fLe r (fAdd δ δ) := by
          have hb1 := (specLe_iff_chi.mp (hN1 N (Nat.le_max_left _ _))).1.1
          have hb2 := (specLe_iff_chi.mp (hN2 N (Nat.le_max_right _ _))).1.1
          have htr := (specLe_iff_chi.mp htri).1.1
          rw [chi0_add] at htr
          exact OSF.le_trans htr (OSF.add_le_add hb1 hb2)
        have h2d : fAdd δ δ = fMul fHalf r := OSF.half_add_half (fMul fHalf r)
        rw [h2d] at hbound
        have hlt : fLt (fMul fHalf r) r := by
          have hhh : fAdd (fMul fHalf r) (fMul fHalf r) = r := OSF.half_add_half r
          have hpos2 : fLt fZero (fMul fHalf r) := OSF.mul_pos OSF.half_pos hpos
          have hadd := OSF.add_lt_add_left hpos2 (fMul fHalf r)
          rw [OSF.add_zero, hhh] at hadd; exact hadd
        exact absurd hbound (OSF.not_le_of_lt hlt)
    exact Cpx.ext hre (cn.cnorm_pos _).1.2
  · intro m
    rw [chiM_zero]
    have hre : (chiM ω m (cn.cnorm (mSub L1 L2))).re = fZero := by
      cases OSF.lt_or_ge fZero (chiM ω m (cn.cnorm (mSub L1 L2))).re with
      | inr hle => exact OSF.le_antisymm hle ((cn.cnorm_pos _).2 m).1
      | inl hpos =>
        let r := (chiM ω m (cn.cnorm (mSub L1 L2))).re
        let δ := fMul fHalf (fMul fHalf r)
        have hδ : fLt fZero δ := OSF.mul_pos OSF.half_pos (OSF.mul_pos OSF.half_pos hpos)
        obtain ⟨N1, hN1⟩ := h1 δ hδ
        obtain ⟨N2, hN2⟩ := h2 δ hδ
        let N := Nat.max N1 N2
        have htri : specLe ω (cn.cnorm (mSub L1 L2))
            (CyclicRing.add (cn.cnorm (mSub (seq N) L1)) (cn.cnorm (mSub (seq N) L2))) := by
          have heq : mSub L1 L2 = mAdd (mSub L1 (seq N)) (mSub (seq N) L2) := by
            unfold mSub
            rw [mAdd_assoc, ← mAdd_assoc (mNeg (seq N)), mNeg_add_cancel, mZero_add]
          rw [heq, cn.cnorm_sub_symm hω (seq N) L1]
          exact cn.cnorm_add _ _
        have hbound : fLe r (fAdd δ δ) := by
          have hb1 := ((specLe_iff_chi.mp (hN1 N (Nat.le_max_left _ _))).2 m).1
          have hb2 := ((specLe_iff_chi.mp (hN2 N (Nat.le_max_right _ _))).2 m).1
          rw [CyclicRing.ofReal, chiM_ofCpx] at hb1 hb2
          have htr := ((specLe_iff_chi.mp htri).2 m).1
          rw [chiM_add] at htr
          exact OSF.le_trans htr (OSF.add_le_add hb1 hb2)
        have h2d : fAdd δ δ = fMul fHalf r := OSF.half_add_half (fMul fHalf r)
        rw [h2d] at hbound
        have hlt : fLt (fMul fHalf r) r := by
          have hhh : fAdd (fMul fHalf r) (fMul fHalf r) = r := OSF.half_add_half r
          have hpos2 : fLt fZero (fMul fHalf r) := OSF.mul_pos OSF.half_pos hpos
          have hadd := OSF.add_lt_add_left hpos2 (fMul fHalf r)
          rw [OSF.add_zero, hhh] at hadd; exact hadd
        exact absurd hbound (OSF.not_le_of_lt hlt)
    exact Cpx.ext hre ((cn.cnorm_pos _).2 m).2

/-- Every convergent sequence in a normed n-cyclic refined neutrosophic vector space is Cauchy. -/
theorem cyclicConverges_imp_cauchy {ω : Cpx F} (hω : PrimRoot F n ω)
    (cn : CyclicNorm F (n := n) ω M) {seq : Nat → M} {L : M}
    (h : CyclicConvergesTo cn seq L) : CyclicIsCauchy cn seq := by
  rw [cyclicConverges_iff_scalar] at h
  rw [cyclicCauchy_iff_scalar]
  intro δ hδ
  obtain ⟨N, hN⟩ := h (fMul fHalf δ) (OSF.mul_pos OSF.half_pos hδ)
  refine ⟨N, fun p q hp hq => ?_⟩
  have heq : mSub (seq p) (seq q) = mAdd (mSub (seq p) L) (mSub L (seq q)) := by
    unfold mSub; rw [mAdd_assoc, ← mAdd_assoc (mNeg L), mNeg_add_cancel, mZero_add]
  have htri : specLe ω (cn.cnorm (mSub (seq p) (seq q)))
      (CyclicRing.add (cn.cnorm (mSub (seq p) L)) (cn.cnorm (mSub (seq q) L))) := by
    rw [heq, cn.cnorm_sub_symm hω (seq q) L]; exact cn.cnorm_add _ _
  have hsum : CyclicRing.add (CyclicRing.ofReal (n := n) (fMul fHalf δ))
      (CyclicRing.ofReal (fMul fHalf δ)) = CyclicRing.ofReal δ := by
    apply CyclicRing.ext
    · exact Cpx.ext (OSF.half_add_half δ) (OSF.add_zero fZero)
    · intro _; exact Cpx.add_zero Cpx.zero
  rw [← hsum]
  exact specLe_trans ω htri (specLe_add (hN p hp) (hN q hq))

/-- Linearity of limits: addition. -/
theorem cyclicConverges_add {ω : Cpx F} (cn : CyclicNorm F (n := n) ω M)
    {s1 s2 : Nat → M} {L1 L2 : M}
    (h1 : CyclicConvergesTo cn s1 L1) (h2 : CyclicConvergesTo cn s2 L2) :
    CyclicConvergesTo cn (fun k => mAdd (s1 k) (s2 k)) (mAdd L1 L2) := by
  rw [cyclicConverges_iff_scalar] at h1 h2 ⊢
  intro δ hδ
  obtain ⟨N1, hN1⟩ := h1 (fMul fHalf δ) (OSF.mul_pos OSF.half_pos hδ)
  obtain ⟨N2, hN2⟩ := h2 (fMul fHalf δ) (OSF.mul_pos OSF.half_pos hδ)
  refine ⟨Nat.max N1 N2, fun k hk => ?_⟩
  have heq : mSub (mAdd (s1 k) (s2 k)) (mAdd L1 L2) = mAdd (mSub (s1 k) L1) (mSub (s2 k) L2) := by
    unfold mSub
    rw [mNeg_add, mAdd_assoc, ← mAdd_assoc (s2 k), mAdd_comm (s2 k) (mNeg L1),
        mAdd_assoc (mNeg L1), ← mAdd_assoc]
  have hsum : CyclicRing.add (CyclicRing.ofReal (n := n) (fMul fHalf δ))
      (CyclicRing.ofReal (fMul fHalf δ)) = CyclicRing.ofReal δ := by
    apply CyclicRing.ext
    · exact Cpx.ext (OSF.half_add_half δ) (OSF.add_zero fZero)
    · intro _; exact Cpx.add_zero Cpx.zero
  rw [heq, ← hsum]
  exact specLe_trans ω (cn.cnorm_add _ _)
    (specLe_add (hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk))
                (hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk)))

/-- Sequential continuity of the A_+-valued norm. -/
theorem cyclicNorm_continuous {ω : Cpx F} (hω : PrimRoot F n ω) (cn : CyclicNorm F (n := n) ω M)
    {seq : Nat → M} {L : M} (h : CyclicConvergesTo cn seq L) :
    ∀ ε : CyclicRing F n, IsSpecStrictPos ω ε →
      ∃ N : Nat, ∀ k : Nat, N ≤ k →
        specLe ω (specAbs ω (CyclicRing.sub (cn.cnorm (seq k)) (cn.cnorm L))) ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun k hk => specLe_trans ω (cn.reverse_triangle hω (seq k) L) (hN k hk)⟩

end CyclicBanach

/-! ## Section 6: Inner Product Spaces and Hilbert n-Cyclic Refined Neutrosophic Vector Spaces -/

section ClassicalHilbert

open OSF Cpx CyclicRing CyclicModule

variable {F : Type} [OrderedSqrtField F]

structure ClassicalInnerProduct (F : Type) [OrderedSqrtField F] (V : Type) [CpxVecSpace F V] where
  inner : V → V → Cpx F
  inner_add_left : ∀ x y z, inner (vAdd x y) z = Cpx.add (inner x z) (inner y z)
  inner_smul_left : ∀ c x y, inner (vSmul c x) y = Cpx.mul c (inner x y)
  inner_conj_symm : ∀ x y, inner x y = Cpx.conj (inner y x)
  inner_self_nonneg : ∀ x, IsRealNonneg (inner x x)
  inner_self_eq_zero : ∀ x, inner x x = Cpx.zero → x = vZero

theorem ClassicalInnerProduct.ext {V : Type} [CpxVecSpace F V] {i1 i2 : ClassicalInnerProduct F V}
    (h : ∀ x y, i1.inner x y = i2.inner x y) : i1 = i2 := by
  cases i1; cases i2; simp at h; congr; funext x y; exact h x y

theorem ClassicalInnerProduct.inner_zero_left {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) (y : V) : ip.inner vZero y = Cpx.zero := by
  have hv0 : vSmul (Cpx.zero : Cpx F) (vZero : V) = vZero := by
    unfold vSmul vZero
    have h1 : CpxVecSpace.add (CpxVecSpace.smul (Cpx.zero : Cpx F) (CpxVecSpace.zero : V))
                (CpxVecSpace.smul Cpx.zero CpxVecSpace.zero) =
              CpxVecSpace.add (CpxVecSpace.smul Cpx.zero CpxVecSpace.zero) CpxVecSpace.zero := by
      rw [← CpxVecSpace.add_smul, Cpx.add_zero, CpxVecSpace.add_comm _ CpxVecSpace.zero, CpxVecSpace.zero_add]
    have h2 := congrArg (CpxVecSpace.add (CpxVecSpace.neg (CpxVecSpace.smul (Cpx.zero : Cpx F) (CpxVecSpace.zero : V)))) h1
    rw [← CpxVecSpace.add_assoc, ← CpxVecSpace.add_assoc,
        CpxVecSpace.add_comm (CpxVecSpace.neg _), CpxVecSpace.add_neg_cancel,
        CpxVecSpace.zero_add, CpxVecSpace.zero_add] at h2
    exact h2
  rw [← hv0, ip.inner_smul_left, Cpx.zero_mul]

theorem ClassicalInnerProduct.inner_zero_right {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) (x : V) : ip.inner x vZero = Cpx.zero := by
  rw [ip.inner_conj_symm, ip.inner_zero_left, Cpx.conj_zero]

theorem ClassicalInnerProduct.inner_add_right {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) (x y z : V) :
    ip.inner x (vAdd y z) = Cpx.add (ip.inner x y) (ip.inner x z) := by
  rw [ip.inner_conj_symm, ip.inner_add_left, Cpx.conj_add,
      ← ip.inner_conj_symm, ← ip.inner_conj_symm]

theorem ClassicalInnerProduct.inner_smul_right {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) (c : Cpx F) (x y : V) :
    ip.inner x (vSmul c y) = Cpx.mul (Cpx.conj c) (ip.inner x y) := by
  rw [ip.inner_conj_symm, ip.inner_smul_left, Cpx.conj_mul, ← ip.inner_conj_symm]

theorem ClassicalInnerProduct.inner_neg_left {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) (x y : V) :
    ip.inner (vNeg x) y = Cpx.neg (ip.inner x y) := by
  have h1 : Cpx.add (ip.inner x y) (ip.inner (vNeg x) y) = Cpx.zero := by
    rw [← ip.inner_add_left]
    have h0 : vAdd x (vNeg x) = vZero := CpxVecSpace.add_neg_cancel x
    rw [h0, ip.inner_zero_left]
  have h2 := congrArg (Cpx.add (Cpx.neg (ip.inner x y))) h1
  rw [← Cpx.add_assoc, Cpx.neg_add_cancel, Cpx.zero_add, Cpx.add_zero] at h2
  exact h2

theorem ClassicalInnerProduct.inner_neg_right {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) (x y : V) :
    ip.inner x (vNeg y) = Cpx.neg (ip.inner x y) := by
  rw [ip.inner_conj_symm, ip.inner_neg_left, Cpx.conj_neg, ← ip.inner_conj_symm]

theorem ClassicalInnerProduct.inner_sub_left {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) (x y z : V) :
    ip.inner (vSub x y) z = Cpx.sub (ip.inner x z) (ip.inner y z) := by
  unfold vSub; rw [ip.inner_add_left, ip.inner_neg_left]; rfl

theorem ClassicalInnerProduct.inner_sub_right {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) (x y z : V) :
    ip.inner x (vSub y z) = Cpx.sub (ip.inner x y) (ip.inner x z) := by
  unfold vSub; rw [ip.inner_add_right, ip.inner_neg_right]; rfl

/-- Classical Cauchy-Schwarz inequality (squared form). -/
theorem classical_cauchy_schwarz_sq {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) (x y : V) :
    fLe (Cpx.normSq (ip.inner x y)) (fMul (ip.inner x x).re (ip.inner y y).re) := by
  by_cases hy : ip.inner y y = Cpx.zero
  · have hy0 : y = vZero := ip.inner_self_eq_zero y hy
    rw [hy0, ip.inner_zero_right, ip.inner_zero_left]
    unfold Cpx.normSq Cpx.zero; simp only [OSF.mul_zero, OSF.add_zero]
    exact OSF.le_refl fZero
  · have hy_re_ne : (ip.inner y y).re ≠ fZero := by
      intro hre; exact hy (Cpx.ext hre (ip.inner_self_nonneg y).2)
    have hy_pos : fLt fZero (ip.inner y y).re := ⟨(ip.inner_self_nonneg y).1, Ne.symm hy_re_ne⟩
    let b := (ip.inner y y).re
    let c := Cpx.mul (ip.inner x y) (Cpx.ofReal (fInv b))
    have hnonneg : fLe fZero (ip.inner (vSub x (vSmul c y)) (vSub x (vSmul c y))).re :=
      (ip.inner_self_nonneg _).1
    have hexp : ip.inner (vSub x (vSmul c y)) (vSub x (vSmul c y)) =
        Cpx.sub (ip.inner x x) (Cpx.ofReal (fMul (Cpx.normSq (ip.inner x y)) (fInv b))) := by
      rw [ip.inner_sub_left, ip.inner_sub_right, ip.inner_sub_right,
          ip.inner_smul_left, ip.inner_smul_right, ip.inner_smul_left, ip.inner_smul_right]
      have hyy : ip.inner y y = Cpx.ofReal b := Cpx.ext rfl (ip.inner_self_nonneg y).2
      have hterm1 : Cpx.mul (Cpx.conj c) (ip.inner x y) =
          Cpx.ofReal (fMul (Cpx.normSq (ip.inner x y)) (fInv b)) := by
        show Cpx.mul (Cpx.conj (Cpx.mul (ip.inner x y) (Cpx.ofReal (fInv b)))) (ip.inner x y) = _
        rw [Cpx.conj_mul, Cpx.conj_ofReal, Cpx.mul_comm _ (Cpx.ofReal (fInv b)),
            Cpx.mul_assoc, Cpx.conj_mul_self, ← Cpx.ofReal_mul, OSF.mul_comm]
      have hterm2 : Cpx.mul c (ip.inner y x) =
          Cpx.ofReal (fMul (Cpx.normSq (ip.inner x y)) (fInv b)) := by
        show Cpx.mul (Cpx.mul (ip.inner x y) (Cpx.ofReal (fInv b))) (ip.inner y x) = _
        rw [ip.inner_conj_symm y x, Cpx.mul_comm (ip.inner x y), Cpx.mul_assoc,
            Cpx.mul_conj, ← Cpx.ofReal_mul, OSF.mul_comm]
      have hterm3 : Cpx.mul c (Cpx.mul (Cpx.conj c) (ip.inner y y)) =
          Cpx.ofReal (fMul (Cpx.normSq (ip.inner x y)) (fInv b)) := by
        rw [hyy]
        show Cpx.mul (Cpx.mul (ip.inner x y) (Cpx.ofReal (fInv b)))
          (Cpx.mul (Cpx.conj (Cpx.mul (ip.inner x y) (Cpx.ofReal (fInv b)))) (Cpx.ofReal b)) = _
        rw [Cpx.conj_mul, Cpx.conj_ofReal, Cpx.mul_assoc (Cpx.conj (ip.inner x y)),
            ← Cpx.ofReal_mul, OSF.inv_mul_cancel hy_re_ne]
        change Cpx.mul (Cpx.mul (ip.inner x y) (Cpx.ofReal (fInv b))) (Cpx.mul (Cpx.conj (ip.inner x y)) Cpx.one) = _
        rw [Cpx.mul_one, Cpx.mul_comm (ip.inner x y), Cpx.mul_assoc, Cpx.mul_conj,
            ← Cpx.ofReal_mul, OSF.mul_comm]
      rw [hterm1, hterm2, hterm3, Cpx.sub_self, Cpx.sub,
          show Cpx.neg Cpx.zero = Cpx.zero from Cpx.ext OSF.neg_zero OSF.neg_zero, Cpx.add_zero]
    rw [hexp] at hnonneg
    have hsub : fLe (fMul (Cpx.normSq (ip.inner x y)) (fInv b)) (ip.inner x x).re :=
      OSF.le_of_sub_nonneg hnonneg
    have hmul := OSF.mul_le_mul_of_nonneg_right hsub hy_pos.1
    rw [OSF.mul_assoc, OSF.inv_mul_cancel hy_re_ne, OSF.mul_one] at hmul
    exact hmul

theorem classical_cauchy_schwarz {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) (x y : V) :
    fLe (Cpx.cpxAbs (ip.inner x y)) (fMul (fSqrt (ip.inner x x).re) (fSqrt (ip.inner y y).re)) := by
  unfold Cpx.cpxAbs
  rw [← OSF.sqrt_mul (ip.inner_self_nonneg x).1 (ip.inner_self_nonneg y).1]
  exact OSF.sqrt_mono (Cpx.normSq_nonneg _) (classical_cauchy_schwarz_sq ip x y)

def ClassicalInnerProduct.toClassicalNorm {V : Type} [CpxVecSpace F V]
    (ip : ClassicalInnerProduct F V) : ClassicalNorm F V where
  norm x := fSqrt (ip.inner x x).re
  norm_nonneg x := OSF.sqrt_nonneg (ip.inner_self_nonneg x).1
  norm_eq_zero x hx := by
    have hre : (ip.inner x x).re = fZero := (OSF.sqrt_eq_zero (ip.inner_self_nonneg x).1).mp hx
    exact ip.inner_self_eq_zero x (Cpx.ext hre (ip.inner_self_nonneg x).2)
  norm_smul c x := by
    rw [ip.inner_smul_left, ip.inner_smul_right, ← Cpx.mul_assoc, Cpx.mul_conj]
    have hre : (Cpx.mul (Cpx.ofReal (Cpx.normSq c)) (ip.inner x x)).re =
        fMul (Cpx.normSq c) (ip.inner x x).re := by
      show fSub (fMul (Cpx.normSq c) (ip.inner x x).re) (fMul fZero (ip.inner x x).im) = _
      rw [OSF.zero_mul, OSF.sub_zero]
    rw [hre, OSF.sqrt_mul (Cpx.normSq_nonneg c) (ip.inner_self_nonneg x).1]; rfl
  norm_add x y := by
    apply (OSF.sq_le_sq_iff (OSF.sqrt_nonneg (ip.inner_self_nonneg _).1)
      (OSF.add_nonneg (OSF.sqrt_nonneg (ip.inner_self_nonneg x).1)
                      (OSF.sqrt_nonneg (ip.inner_self_nonneg y).1))).mp
    rw [OSF.sq_sqrt (ip.inner_self_nonneg _).1]
    have hexp : (ip.inner (vAdd x y) (vAdd x y)).re =
        fAdd (fAdd (ip.inner x x).re (ip.inner y y).re) (fAdd (ip.inner x y).re (ip.inner x y).re) := by
      have h1 : ip.inner (vAdd x y) (vAdd x y) =
          Cpx.add (Cpx.add (ip.inner x x) (ip.inner y y))
                  (Cpx.add (ip.inner x y) (ip.inner y x)) := by
        rw [ip.inner_add_left, ip.inner_add_right, ip.inner_add_right,
            Cpx.add_assoc, ← Cpx.add_assoc (ip.inner x y),
            Cpx.add_comm (ip.inner x y) (ip.inner y x),
            Cpx.add_assoc (ip.inner y x), Cpx.add_comm (ip.inner x y) (ip.inner y y),
            ← Cpx.add_assoc (ip.inner y x), Cpx.add_comm (ip.inner y x) (ip.inner y y),
            Cpx.add_assoc (ip.inner y y), ← Cpx.add_assoc (ip.inner x x),
            Cpx.add_comm (ip.inner y x) (ip.inner x y)]
      have hre_symm : (ip.inner y x).re = (ip.inner x y).re := by
        rw [ip.inner_conj_symm y x]; rfl
      have hre := congrArg Cpx.re h1
      simpa [Cpx.add, hre_symm] using hre
    have hrhs : fMul (fAdd (fSqrt (ip.inner x x).re) (fSqrt (ip.inner y y).re))
                     (fAdd (fSqrt (ip.inner x x).re) (fSqrt (ip.inner y y).re)) =
        fAdd (fAdd (ip.inner x x).re (ip.inner y y).re)
             (fAdd (fMul (fSqrt (ip.inner x x).re) (fSqrt (ip.inner y y).re))
                   (fMul (fSqrt (ip.inner x x).re) (fSqrt (ip.inner y y).re))) := by
      rw [OSF.left_distrib, OSF.right_distrib, OSF.right_distrib,
          OSF.sq_sqrt (ip.inner_self_nonneg x).1, OSF.sq_sqrt (ip.inner_self_nonneg y).1,
          OSF.mul_comm (fSqrt (ip.inner y y).re) (fSqrt (ip.inner x x).re),
          OSF.add_assoc, ← OSF.add_assoc (fMul (fSqrt (ip.inner x x).re) (fSqrt (ip.inner y y).re)),
          OSF.add_comm (fAdd (fMul (fSqrt (ip.inner x x).re) (fSqrt (ip.inner y y).re))
                             (fMul (fSqrt (ip.inner x x).re) (fSqrt (ip.inner y y).re))) (ip.inner y y).re,
          ← OSF.add_assoc]
    rw [hexp, hrhs]
    have hcs : fLe (ip.inner x y).re (fMul (fSqrt (ip.inner x x).re) (fSqrt (ip.inner y y).re)) :=
      OSF.le_trans (Cpx.re_le_cpxAbs (ip.inner x y)) (classical_cauchy_schwarz ip x y)
    exact OSF.add_le_add_left (OSF.add_le_add hcs hcs) _

def ClassicalHilbert {V : Type} [CpxVecSpace F V] (ip : ClassicalInnerProduct F V) : Prop :=
  ClassicalBanach ip.toClassicalNorm

end ClassicalHilbert

section CyclicHilbert

open OSF Cpx CyclicRing CyclicModule

variable {F : Type} [OrderedSqrtField F] {n : Nat} {M : Type} [CyclicModule F n M]

/-- Definition of an Inner Product n-Cyclic Refined Neutrosophic Vector Space (A-valued inner product). -/
structure CyclicInnerProduct (F : Type) [OrderedSqrtField F] {n : Nat} (ω : Cpx F) (M : Type)
    [CyclicModule F n M] where
  cinner : M → M → CyclicRing F n
  cinner_add_left : ∀ x y z, cinner (mAdd x y) z = CyclicRing.add (cinner x z) (cinner y z)
  cinner_smul_left : ∀ a x y, cinner (mSmul a x) y = CyclicRing.mul a (cinner x y)
  cinner_star_symm : ∀ x y, cinner x y = CyclicRing.star (cinner y x)
  cinner_self_pos : ∀ x, IsSpecPos ω (cinner x x)
  cinner_self_eq_zero : ∀ x, cinner x x = CyclicRing.zero → x = mZero

theorem CyclicInnerProduct.ext {ω : Cpx F} {i1 i2 : CyclicInnerProduct F (n := n) ω M}
    (h : ∀ x y, i1.cinner x y = i2.cinner x y) : i1 = i2 := by
  cases i1; cases i2; simp at h; congr; funext x y; exact h x y

theorem CyclicInnerProduct.cinner_zero_left {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (y : M) : ip.cinner mZero y = CyclicRing.zero := by
  have h := ip.cinner_smul_left CyclicRing.zero mZero y
  rw [zero_mSmul, CyclicRing.zero_mul hω] at h; exact h

theorem CyclicInnerProduct.cinner_zero_right {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x : M) : ip.cinner x mZero = CyclicRing.zero := by
  rw [ip.cinner_star_symm, ip.cinner_zero_left hω, star_zero hω]

theorem CyclicInnerProduct.cinner_add_right {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x y z : M) :
    ip.cinner x (mAdd y z) = CyclicRing.add (ip.cinner x y) (ip.cinner x z) := by
  rw [ip.cinner_star_symm, ip.cinner_add_left, star_add hω,
      ← ip.cinner_star_symm, ← ip.cinner_star_symm]

theorem CyclicInnerProduct.cinner_smul_right {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (a : CyclicRing F n) (x y : M) :
    ip.cinner x (mSmul a y) = CyclicRing.mul (CyclicRing.star a) (ip.cinner x y) := by
  rw [ip.cinner_star_symm, ip.cinner_smul_left, star_mul hω, ← ip.cinner_star_symm]

theorem CyclicInnerProduct.cinner_neg_left {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x y : M) :
    ip.cinner (mNeg x) y = CyclicRing.neg (ip.cinner x y) := by
  have h : mNeg x = mSmul (CyclicRing.neg CyclicRing.one) x := by rw [neg_mSmul, one_mSmul]
  rw [h, ip.cinner_smul_left, CyclicRing.neg_mul hω, CyclicRing.one_mul hω]

theorem CyclicInnerProduct.cinner_neg_right {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x y : M) :
    ip.cinner x (mNeg y) = CyclicRing.neg (ip.cinner x y) := by
  have h : mNeg y = mSmul (CyclicRing.neg CyclicRing.one) y := by rw [neg_mSmul, one_mSmul]
  rw [h, ip.cinner_smul_right hω]
  have hsn : CyclicRing.star (CyclicRing.neg (CyclicRing.one (F := F) (n := n))) = CyclicRing.neg CyclicRing.one :=
    dft_inj hω (by rw [chi0_star, chi0_neg, chi0_one, Cpx.conj_neg, Cpx.conj_one])
      (fun m => by rw [chiM_star hω, chiM_neg, chiM_one, Cpx.conj_neg, Cpx.conj_one])
  rw [hsn, CyclicRing.neg_mul hω, CyclicRing.one_mul hω]

theorem CyclicInnerProduct.cinner_sub_left {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x y z : M) :
    ip.cinner (mSub x y) z = CyclicRing.sub (ip.cinner x z) (ip.cinner y z) := by
  unfold mSub; rw [ip.cinner_add_left, ip.cinner_neg_left hω]; rfl

theorem CyclicInnerProduct.cinner_sub_right {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x y z : M) :
    ip.cinner x (mSub y z) = CyclicRing.sub (ip.cinner x y) (ip.cinner x z) := by
  unfold mSub; rw [ip.cinner_add_right hω, ip.cinner_neg_right hω]; rfl

/-! Peirce Decomposition of CyclicInnerProduct -/

theorem chi0_cinner_proj0 {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x y : M) :
    chi0 (ip.cinner (proj0 hω x).val (proj0 hω y).val) = chi0 (ip.cinner x y) := by
  change chi0 (ip.cinner (mSmul (e0 (n := n) ω) x) (mSmul (e0 (n := n) ω) y)) = _
  rw [ip.cinner_smul_left, ip.cinner_smul_right hω, e0_star hω, chi0_mul, chi0_mul, chi0_e0,
      Cpx.one_mul, Cpx.one_mul]

theorem chiM_cinner_projM {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (m : Fin n) (x y : M) :
    chiM ω m (ip.cinner (projM hω m x).val (projM hω m y).val) = chiM ω m (ip.cinner x y) := by
  change chiM ω m (ip.cinner (mSmul (eM ω m) x) (mSmul (eM ω m) y)) = _
  rw [ip.cinner_smul_left, ip.cinner_smul_right hω, eM_star hω, chiM_mul hω, chiM_mul hω, chiM_eM hω]
  simp only [ite_true, Cpx.one_mul]

def toClassicalInner0 {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) :
    ClassicalInnerProduct F (Peirce0 F (n := n) ω M) where
  inner x y := chi0 (ip.cinner x.val y.val)
  inner_add_left x y z := by change chi0 (ip.cinner (mAdd x.val y.val) z.val) = _; rw [ip.cinner_add_left]; rfl
  inner_smul_left c x y := by
    change chi0 (ip.cinner (mSmul (ofCpx c) x.val) y.val) = _; rw [ip.cinner_smul_left]; rfl
  inner_conj_symm x y := by rw [ip.cinner_star_symm]; rfl
  inner_self_nonneg x := (ip.cinner_self_pos x.val).1
  inner_self_eq_zero x hx := by
    apply Peirce0.ext
    apply ip.cinner_self_eq_zero
    apply dft_inj hω
    · exact hx
    · intro r
      rw [chiM_zero, ← x.prop, ip.cinner_smul_left, chiM_mul hω, chiM_e0 hω, Cpx.zero_mul]

def toClassicalInnerM {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (m : Fin n) :
    ClassicalInnerProduct F (PeirceM F ω M m) where
  inner x y := chiM ω m (ip.cinner x.val y.val)
  inner_add_left x y z := by
    change chiM ω m (ip.cinner (mAdd x.val y.val) z.val) = _; rw [ip.cinner_add_left, chiM_add]
  inner_smul_left c x y := by
    change chiM ω m (ip.cinner (mSmul (ofCpx c) x.val) y.val) = _
    rw [ip.cinner_smul_left, chiM_mul hω, chiM_ofCpx]
  inner_conj_symm x y := by rw [ip.cinner_star_symm, chiM_star hω]
  inner_self_nonneg x := (ip.cinner_self_pos x.val).2 m
  inner_self_eq_zero x hx := by
    apply PeirceM.ext
    apply ip.cinner_self_eq_zero
    apply dft_inj hω
    · rw [chi0_zero, ← x.prop, ip.cinner_smul_left, chi0_mul, chi0_eM, Cpx.zero_mul]
    · intro r
      rw [chiM_zero]
      by_cases hr : r = m
      · subst hr; exact hx
      · rw [← x.prop, ip.cinner_smul_left, chiM_mul hω, chiM_eM hω]; simp [hr, Cpx.zero_mul]

def ofClassicalInners {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip0 : ClassicalInnerProduct F (Peirce0 F (n := n) ω M))
    (ipM : ∀ m : Fin n, ClassicalInnerProduct F (PeirceM F ω M m)) :
    CyclicInnerProduct F (n := n) ω M where
  cinner x y := invDFT ω (ip0.inner (proj0 hω x) (proj0 hω y))
                         (fun m => (ipM m).inner (projM hω m x) (projM hω m y))
  cinner_add_left x y z := by
    apply dft_inj hω
    · rw [chi0_invDFT, chi0_add, chi0_invDFT, chi0_invDFT, proj0_add hω, ip0.inner_add_left]
    · intro m
      rw [chiM_invDFT hω, chiM_add, chiM_invDFT hω, chiM_invDFT hω, projM_add hω, (ipM m).inner_add_left]
  cinner_smul_left a x y := by
    apply dft_inj hω
    · rw [chi0_invDFT, chi0_mul, chi0_invDFT, proj0_smul hω, ip0.inner_smul_left]
    · intro m
      rw [chiM_invDFT hω, chiM_mul hω, chiM_invDFT hω, projM_smul hω, (ipM m).inner_smul_left]
  cinner_star_symm x y := by
    apply dft_inj hω
    · rw [chi0_invDFT, chi0_star, chi0_invDFT, ip0.inner_conj_symm]
    · intro m
      rw [chiM_invDFT hω, chiM_star hω, chiM_invDFT hω, (ipM m).inner_conj_symm]
  cinner_self_pos x :=
    ⟨by rw [chi0_invDFT]; exact ip0.inner_self_nonneg _,
     fun m => by rw [chiM_invDFT hω]; exact (ipM m).inner_self_nonneg _⟩
  cinner_self_eq_zero x hx := by
    apply peirce_ext hω
    · have h0 := congrArg chi0 hx; rw [chi0_invDFT, chi0_zero] at h0
      exact (ip0.inner_self_eq_zero _ h0).trans (Peirce0.ext (mSmul_zero _).symm)
    · intro m
      have hm := congrArg (chiM ω m) hx; rw [chiM_invDFT hω, chiM_zero] at hm
      exact ((ipM m).inner_self_eq_zero _ hm).trans (PeirceM.ext (mSmul_zero _).symm)

theorem inner_roundtrip_cyclic {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) :
    ofClassicalInners hω (toClassicalInner0 hω ip) (toClassicalInnerM hω ip) = ip := by
  apply CyclicInnerProduct.ext; intro x y
  apply dft_inj hω
  · change chi0 (invDFT ω _ _) = chi0 (ip.cinner x y)
    rw [chi0_invDFT]; exact chi0_cinner_proj0 hω ip x y
  · intro m
    change chiM ω m (invDFT ω _ _) = chiM ω m (ip.cinner x y)
    rw [chiM_invDFT hω]; exact chiM_cinner_projM hω ip m x y

theorem inner_roundtrip_0 {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip0 : ClassicalInnerProduct F (Peirce0 F (n := n) ω M))
    (ipM : ∀ m : Fin n, ClassicalInnerProduct F (PeirceM F ω M m)) :
    toClassicalInner0 hω (ofClassicalInners hω ip0 ipM) = ip0 := by
  apply ClassicalInnerProduct.ext; intro x y
  change ip0.inner (proj0 hω x.val) (proj0 hω y.val) = ip0.inner x y
  congr 1; exact Peirce0.ext x.prop; exact Peirce0.ext y.prop

theorem inner_roundtrip_M {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip0 : ClassicalInnerProduct F (Peirce0 F (n := n) ω M))
    (ipM : ∀ m : Fin n, ClassicalInnerProduct F (PeirceM F ω M m)) (m : Fin n) :
    toClassicalInnerM hω (ofClassicalInners hω ip0 ipM) m = ipM m := by
  apply ClassicalInnerProduct.ext; intro x y
  change chiM ω m (invDFT ω _ _) = (ipM m).inner x y
  rw [chiM_invDFT hω]
  change (ipM m).inner (projM hω m x.val) (projM hω m y.val) = (ipM m).inner x y
  congr 1; exact PeirceM.ext x.prop; exact PeirceM.ext y.prop

/-! Spectral Cauchy-Schwarz, Induced Norm, Parallelogram Law, Polarization, Pythagoras -/

/-- Spectral Cauchy-Schwarz inequality (squared form): <x,y>* <x,y> <= <x,x> <y,y>. -/
theorem cyclic_cauchy_schwarz_sq {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x y : M) :
    specLe ω (CyclicRing.mul (CyclicRing.star (ip.cinner x y)) (ip.cinner x y))
             (CyclicRing.mul (ip.cinner x x) (ip.cinner y y)) := by
  rw [specLe_iff_chi]
  refine ⟨⟨?_, ?_⟩, fun m => ⟨?_, ?_⟩⟩
  · rw [chi0_mul, chi0_star, Cpx.conj_mul_self, chi0_mul]
    have hre : (Cpx.mul (chi0 (ip.cinner x x)) (chi0 (ip.cinner y y))).re =
        fMul (chi0 (ip.cinner x x)).re (chi0 (ip.cinner y y)).re := by
      show fSub (fMul _ _) (fMul _ _) = _
      rw [(ip.cinner_self_pos x).1.2, (ip.cinner_self_pos y).1.2, OSF.mul_zero, OSF.sub_zero]
    rw [hre, ← chi0_cinner_proj0 hω ip x y, ← chi0_cinner_proj0 hω ip x x, ← chi0_cinner_proj0 hω ip y y]
    exact classical_cauchy_schwarz_sq (toClassicalInner0 hω ip) (proj0 hω x) (proj0 hω y)
  · rw [chi0_mul, chi0_star, Cpx.conj_mul_self, chi0_mul]
    show fZero = fAdd (fMul (chi0 (ip.cinner x x)).re (chi0 (ip.cinner y y)).im)
                      (fMul (chi0 (ip.cinner x x)).im (chi0 (ip.cinner y y)).re)
    rw [(ip.cinner_self_pos x).1.2, (ip.cinner_self_pos y).1.2, OSF.mul_zero, OSF.zero_mul, OSF.add_zero]
  · rw [chiM_mul hω, chiM_star hω, Cpx.conj_mul_self, chiM_mul hω]
    have hre : (Cpx.mul (chiM ω m (ip.cinner x x)) (chiM ω m (ip.cinner y y))).re =
        fMul (chiM ω m (ip.cinner x x)).re (chiM ω m (ip.cinner y y)).re := by
      show fSub (fMul _ _) (fMul _ _) = _
      rw [((ip.cinner_self_pos x).2 m).2, ((ip.cinner_self_pos y).2 m).2, OSF.mul_zero, OSF.sub_zero]
    rw [hre, ← chiM_cinner_projM hω ip m x y, ← chiM_cinner_projM hω ip m x x, ← chiM_cinner_projM hω ip m y y]
    exact classical_cauchy_schwarz_sq (toClassicalInnerM hω ip m) (projM hω m x) (projM hω m y)
  · rw [chiM_mul hω, chiM_star hω, Cpx.conj_mul_self, chiM_mul hω]
    show fZero = fAdd (fMul (chiM ω m (ip.cinner x x)).re (chiM ω m (ip.cinner y y)).im)
                      (fMul (chiM ω m (ip.cinner x x)).im (chiM ω m (ip.cinner y y)).re)
    rw [((ip.cinner_self_pos x).2 m).2, ((ip.cinner_self_pos y).2 m).2, OSF.mul_zero, OSF.zero_mul, OSF.add_zero]

/-- Canonical A_+-valued norm induced by a CyclicInnerProduct: ||x||_A = sqrt(<x, x>). -/
def CyclicInnerProduct.toCyclicNorm {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) : CyclicNorm F (n := n) ω M :=
  ofClassicalNorms hω (toClassicalInner0 hω ip).toClassicalNorm
                      (fun m => (toClassicalInnerM hω ip m).toClassicalNorm)

theorem CyclicInnerProduct.toCyclicNorm_eq_specSqrt {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x : M) :
    (ip.toCyclicNorm hω).cnorm x = specSqrt ω (ip.cinner x x) := by
  apply dft_inj hω
  · change chi0 (invDFT ω _ _) = chi0 (specSqrt ω (ip.cinner x x))
    rw [chi0_invDFT, chi0_specSqrt]
    change Cpx.ofReal (fSqrt (chi0 (ip.cinner (proj0 hω x).val (proj0 hω x).val)).re) = _
    rw [chi0_cinner_proj0 hω]
  · intro m
    change chiM ω m (invDFT ω _ _) = chiM ω m (specSqrt ω (ip.cinner x x))
    rw [chiM_invDFT hω, chiM_specSqrt hω]
    change Cpx.ofReal (fSqrt (chiM ω m (ip.cinner (projM hω m x).val (projM hω m x).val)).re) = _
    rw [chiM_cinner_projM hω]

theorem CyclicInnerProduct.toCyclicNorm_sq {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x : M) :
    CyclicRing.mul ((ip.toCyclicNorm hω).cnorm x) ((ip.toCyclicNorm hω).cnorm x) = ip.cinner x x := by
  rw [ip.toCyclicNorm_eq_specSqrt hω, specSqrt_sq hω (ip.cinner_self_pos x)]

/-- Spectral Cauchy-Schwarz inequality (modulus form): |<x,y>|_A <= ||x||_A ||y||_A. -/
theorem cyclic_cauchy_schwarz {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x y : M) :
    specLe ω (specAbs ω (ip.cinner x y))
             (CyclicRing.mul ((ip.toCyclicNorm hω).cnorm x) ((ip.toCyclicNorm hω).cnorm y)) := by
  rw [ip.toCyclicNorm_eq_specSqrt hω, ip.toCyclicNorm_eq_specSqrt hω,
      ← specSqrt_mul hω (ip.cinner_self_pos x) (ip.cinner_self_pos y)]
  exact specSqrt_mono hω (specPos_star_mul_self hω _) (cyclic_cauchy_schwarz_sq hω ip x y)

/-- Parallelogram Law in any Inner Product n-Cyclic Refined Neutrosophic Vector Space. -/
theorem cyclic_parallelogram_law {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) (x y : M) :
    CyclicRing.add (CyclicRing.mul ((ip.toCyclicNorm hω).cnorm (mAdd x y)) ((ip.toCyclicNorm hω).cnorm (mAdd x y)))
                   (CyclicRing.mul ((ip.toCyclicNorm hω).cnorm (mSub x y)) ((ip.toCyclicNorm hω).cnorm (mSub x y))) =
    CyclicRing.add (CyclicRing.add (CyclicRing.mul ((ip.toCyclicNorm hω).cnorm x) ((ip.toCyclicNorm hω).cnorm x))
                                   (CyclicRing.mul ((ip.toCyclicNorm hω).cnorm x) ((ip.toCyclicNorm hω).cnorm x)))
                   (CyclicRing.add (CyclicRing.mul ((ip.toCyclicNorm hω).cnorm y) ((ip.toCyclicNorm hω).cnorm y))
                                   (CyclicRing.mul ((ip.toCyclicNorm hω).cnorm y) ((ip.toCyclicNorm hω).cnorm y))) := by
  rw [ip.toCyclicNorm_sq hω, ip.toCyclicNorm_sq hω, ip.toCyclicNorm_sq hω, ip.toCyclicNorm_sq hω]
  rw [ip.cinner_add_left, ip.cinner_add_right hω, ip.cinner_add_right hω,
      ip.cinner_sub_left hω, ip.cinner_sub_right hω, ip.cinner_sub_right hω]
  -- Cancel +<x,y> with -<x,y> and +<y,x> with -<y,x> via DFT!
  apply dft_inj hω
  · simp only [chi0_add, chi0_sub, Cpx.sub]
    let a := chi0 (ip.cinner x x)
    let b := chi0 (ip.cinner x y)
    let c := chi0 (ip.cinner y x)
    let d := chi0 (ip.cinner y y)
    change Cpx.add (Cpx.add (Cpx.add a b) (Cpx.add c d))
                   (Cpx.add (Cpx.add a (Cpx.neg b)) (Cpx.neg (Cpx.add c (Cpx.neg d)))) =
           Cpx.add (Cpx.add a a) (Cpx.add d d)
    rw [Cpx.neg_add, Cpx.neg_neg]
    -- (a + b) + (c + d) + ((a + -b) + (-c + d)) = (a + a) + (d + d)
    have hstep1 : Cpx.add (Cpx.add a b) (Cpx.add a (Cpx.neg b)) = Cpx.add a a := by
      rw [Cpx.add_assoc, ← Cpx.add_assoc b a, Cpx.add_comm b a, Cpx.add_assoc a b,
          Cpx.add_neg_cancel, Cpx.add_zero]
    have hstep2 : Cpx.add (Cpx.add c d) (Cpx.add (Cpx.neg c) d) = Cpx.add d d := by
      rw [Cpx.add_assoc, ← Cpx.add_assoc d (Cpx.neg c), Cpx.add_comm d (Cpx.neg c),
          Cpx.add_assoc (Cpx.neg c) d, ← Cpx.add_assoc, Cpx.add_neg_cancel, Cpx.zero_add]
    calc Cpx.add (Cpx.add (Cpx.add a b) (Cpx.add c d)) (Cpx.add (Cpx.add a (Cpx.neg b)) (Cpx.add (Cpx.neg c) d))
        = Cpx.add (Cpx.add (Cpx.add a b) (Cpx.add a (Cpx.neg b)))
                  (Cpx.add (Cpx.add c d) (Cpx.add (Cpx.neg c) d)) := by
          rw [Cpx.add_assoc, ← Cpx.add_assoc (Cpx.add c d),
              Cpx.add_comm (Cpx.add c d) (Cpx.add a (Cpx.neg b)),
              Cpx.add_assoc (Cpx.add a (Cpx.neg b)), ← Cpx.add_assoc]
      _ = Cpx.add (Cpx.add a a) (Cpx.add d d) := by rw [hstep1, hstep2]
  · intro m
    simp only [chiM_add, chiM_sub, Cpx.sub]
    let a := chiM ω m (ip.cinner x x)
    let b := chiM ω m (ip.cinner x y)
    let c := chiM ω m (ip.cinner y x)
    let d := chiM ω m (ip.cinner y y)
    change Cpx.add (Cpx.add (Cpx.add a b) (Cpx.add c d))
                   (Cpx.add (Cpx.add a (Cpx.neg b)) (Cpx.neg (Cpx.add c (Cpx.neg d)))) =
           Cpx.add (Cpx.add a a) (Cpx.add d d)
    rw [Cpx.neg_add, Cpx.neg_neg]
    have hstep1 : Cpx.add (Cpx.add a b) (Cpx.add a (Cpx.neg b)) = Cpx.add a a := by
      rw [Cpx.add_assoc, ← Cpx.add_assoc b a, Cpx.add_comm b a, Cpx.add_assoc a b,
          Cpx.add_neg_cancel, Cpx.add_zero]
    have hstep2 : Cpx.add (Cpx.add c d) (Cpx.add (Cpx.neg c) d) = Cpx.add d d := by
      rw [Cpx.add_assoc, ← Cpx.add_assoc d (Cpx.neg c), Cpx.add_comm d (Cpx.neg c),
          Cpx.add_assoc (Cpx.neg c) d, ← Cpx.add_assoc, Cpx.add_neg_cancel, Cpx.zero_add]
    calc Cpx.add (Cpx.add (Cpx.add a b) (Cpx.add c d)) (Cpx.add (Cpx.add a (Cpx.neg b)) (Cpx.add (Cpx.neg c) d))
        = Cpx.add (Cpx.add (Cpx.add a b) (Cpx.add a (Cpx.neg b)))
                  (Cpx.add (Cpx.add c d) (Cpx.add (Cpx.neg c) d)) := by
          rw [Cpx.add_assoc, ← Cpx.add_assoc (Cpx.add c d),
              Cpx.add_comm (Cpx.add c d) (Cpx.add a (Cpx.neg b)),
              Cpx.add_assoc (Cpx.add a (Cpx.neg b)), ← Cpx.add_assoc]
      _ = Cpx.add (Cpx.add a a) (Cpx.add d d) := by rw [hstep1, hstep2]

/-- Pythagorean Theorem in any Inner Product n-Cyclic Refined Neutrosophic Vector Space. -/
theorem cyclic_pythagoras {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) {x y : M}
    (horth : ip.cinner x y = CyclicRing.zero) :
    CyclicRing.mul ((ip.toCyclicNorm hω).cnorm (mAdd x y)) ((ip.toCyclicNorm hω).cnorm (mAdd x y)) =
    CyclicRing.add (CyclicRing.mul ((ip.toCyclicNorm hω).cnorm x) ((ip.toCyclicNorm hω).cnorm x))
                   (CyclicRing.mul ((ip.toCyclicNorm hω).cnorm y) ((ip.toCyclicNorm hω).cnorm y)) := by
  rw [ip.toCyclicNorm_sq hω, ip.toCyclicNorm_sq hω, ip.toCyclicNorm_sq hω,
      ip.cinner_add_left, ip.cinner_add_right hω, ip.cinner_add_right hω, horth]
  have hyx : ip.cinner y x = CyclicRing.zero := by
    rw [ip.cinner_star_symm, horth, star_zero hω]
  rw [hyx, CyclicRing.add_zero, CyclicRing.zero_add]

/-- Definition of a Hilbert n-Cyclic Refined Neutrosophic Vector Space:
    an inner product n-cyclic refined neutrosophic vector space that is complete (Banach)
    with respect to its canonically induced A_+-valued norm ||x||_A = sqrt(<x, x>). -/
def CyclicHilbert {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) : Prop :=
  CyclicBanach (ip.toCyclicNorm hω)

/-- COMPLETE CLASSIFICATION THEOREM FOR HILBERT n-CYCLIC REFINED NEUTROSOPHIC VECTOR SPACES:
    An inner product n-cyclic refined neutrosophic vector space M is Hilbert iff every Peirce summand
    M_0, M_1, ..., M_n is a classical Hilbert space over K = F(i). -/
theorem cyclicHilbert_iff_peirce_hilbert {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) :
    CyclicHilbert hω ip ↔
    (ClassicalHilbert (toClassicalInner0 hω ip) ∧
     ∀ m : Fin n, ClassicalHilbert (toClassicalInnerM hω ip m)) := by
  unfold CyclicHilbert ClassicalHilbert
  rw [cyclicBanach_iff_peirce_banach hω (ip.toCyclicNorm hω)]
  unfold CyclicInnerProduct.toCyclicNorm
  rw [norm_roundtrip_0 hω]
  constructor
  · rintro ⟨h0, hM⟩
    refine ⟨h0, fun m => ?_⟩
    have hm := hM m; rw [norm_roundtrip_M hω] at hm; exact hm
  · rintro ⟨h0, hM⟩
    refine ⟨h0, fun m => ?_⟩
    rw [norm_roundtrip_M hω]; exact hM m

/-! Orthogonal Projection Characterization & Uniqueness -/

structure IsCyclicSubmodule (F : Type) [OrderedSqrtField F] {n : Nat} {M : Type}
    [CyclicModule F n M] (W : M → Prop) : Prop where
  zero_mem : W mZero
  add_mem : ∀ {x y}, W x → W y → W (mAdd x y)
  smul_mem : ∀ (a : CyclicRing F n) {x}, W x → W (mSmul a x)

theorem IsCyclicSubmodule.sub_mem {W : M → Prop} (hW : IsCyclicSubmodule F W)
    {x y : M} (hx : W x) (hy : W y) : W (mSub x y) := by
  unfold mSub
  have hneg : mNeg y = mSmul (CyclicRing.neg CyclicRing.one) y := by rw [neg_mSmul, one_mSmul]
  rw [hneg]; exact hW.add_mem hx (hW.smul_mem _ hy)

/-- Orthogonal Projection Characterization Theorem:
    For any K_n(I)-submodule W <= M, x in M, and p in W, p minimizes ||x - w||_A^2 over all w in W
    in the spectral order iff x - p is orthogonal to every w in W (<x - p, w> = 0). -/
theorem ortho_proj_iff_best_approx {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) {W : M → Prop} (hW : IsCyclicSubmodule F W)
    (x : M) {p : M} (hp : W p) :
    (∀ w, W w → specLe ω (ip.cinner (mSub x p) (mSub x p)) (ip.cinner (mSub x w) (mSub x w))) ↔
    (∀ w, W w → ip.cinner (mSub x p) w = CyclicRing.zero) := by
  constructor
  · intro hmin w hw
    -- For every u = mSmul a w in W, w' = p + u in W gives ||x - p||^2 <= ||(x - p) - u||^2
    -- Apply componentwise via DFT!
    apply dft_inj hω
    · rw [chi0_zero]
      by_cases hww : chi0 (ip.cinner w w) = Cpx.zero
      · have hcs := (specLe_iff_chi.mp (cyclic_cauchy_schwarz_sq hω ip (mSub x p) w)).1.1
        rw [chi0_mul, chi0_star, Cpx.conj_mul_self, chi0_mul, hww, Cpx.mul_zero] at hcs
        exact Cpx.normSq_eq_zero.mp (OSF.le_antisymm hcs (Cpx.normSq_nonneg _))
      · have hww_re_ne : (chi0 (ip.cinner w w)).re ≠ fZero := fun h => hww (Cpx.ext h (ip.cinner_self_pos w).1.2)
        have hww_pos : fLt fZero (chi0 (ip.cinner w w)).re := ⟨(ip.cinner_self_pos w).1.1, Ne.symm hww_re_ne⟩
        let c := Cpx.mul (chi0 (ip.cinner (mSub x p) w)) (Cpx.ofReal (fInv (chi0 (ip.cinner w w)).re))
        let w' := mAdd p (mSmul (ofCpx c) w)
        have hw' : W w' := hW.add_mem hp (hW.smul_mem _ hw)
        have hle := (specLe_iff_chi.mp (hmin w' hw')).1.1
        have hsub_eq : mSub x w' = mSub (mSub x p) (mSmul (ofCpx c) w) := by
          unfold mSub; rw [mNeg_add, mAdd_assoc]
        rw [hsub_eq] at hle
        have h0_calc : (chi0 (ip.cinner (mSub (mSub x p) (mSmul (ofCpx c) w))
                                        (mSub (mSub x p) (mSmul (ofCpx c) w)))).re =
            fSub (chi0 (ip.cinner (mSub x p) (mSub x p))).re
                 (fMul (Cpx.normSq (chi0 (ip.cinner (mSub x p) w))) (fInv (chi0 (ip.cinner w w)).re)) := by
          generalize hu : mSub x p = u
          have hc_eq : c = Cpx.mul (chi0 (ip.cinner u w)) (Cpx.ofReal (fInv (chi0 (ip.cinner w w)).re)) := by
            rw [← hu]
          rw [ip.cinner_sub_left hω, ip.cinner_sub_right hω, ip.cinner_sub_right hω,
              ip.cinner_smul_left, ip.cinner_smul_right hω, ip.cinner_smul_left, ip.cinner_smul_right hω]
          simp only [chi0_sub, chi0_mul, chi0_star, chi0_ofCpx]
          have hww_real : chi0 (ip.cinner w w) = Cpx.ofReal (chi0 (ip.cinner w w)).re :=
            Cpx.ext rfl (ip.cinner_self_pos w).1.2
          have hstar_yx : chi0 (ip.cinner w u) = Cpx.conj (chi0 (ip.cinner u w)) := by
            rw [ip.cinner_star_symm w u]; rfl
          have ht1 : Cpx.mul (Cpx.conj c) (chi0 (ip.cinner u w)) =
              Cpx.ofReal (fMul (Cpx.normSq (chi0 (ip.cinner u w))) (fInv (chi0 (ip.cinner w w)).re)) := by
            rw [hc_eq, Cpx.conj_mul, Cpx.conj_ofReal, Cpx.mul_comm _ (Cpx.ofReal _),
                Cpx.mul_assoc, Cpx.conj_mul_self, ← Cpx.ofReal_mul, OSF.mul_comm]
          have ht2 : Cpx.mul c (chi0 (ip.cinner w u)) =
              Cpx.ofReal (fMul (Cpx.normSq (chi0 (ip.cinner u w))) (fInv (chi0 (ip.cinner w w)).re)) := by
            rw [hc_eq, hstar_yx, Cpx.mul_comm (chi0 (ip.cinner u w)), Cpx.mul_assoc,
                Cpx.mul_conj, ← Cpx.ofReal_mul, OSF.mul_comm]
          have ht3 : Cpx.mul c (Cpx.mul (Cpx.conj c) (chi0 (ip.cinner w w))) =
              Cpx.ofReal (fMul (Cpx.normSq (chi0 (ip.cinner u w))) (fInv (chi0 (ip.cinner w w)).re)) := by
            rw [hc_eq, hww_real, Cpx.conj_mul, Cpx.conj_ofReal, Cpx.mul_assoc (Cpx.conj _),
                ← Cpx.ofReal_mul]
            dsimp only [Cpx.ofReal]
            rw [OSF.inv_mul_cancel hww_re_ne]
            change Cpx.mul (Cpx.mul _ _) (Cpx.mul _ Cpx.one) = _
            rw [Cpx.mul_one, Cpx.mul_comm (chi0 (ip.cinner u w)), Cpx.mul_assoc, Cpx.mul_conj]
            change Cpx.mul (Cpx.ofReal _) (Cpx.ofReal _) = Cpx.ofReal _
            rw [← Cpx.ofReal_mul, OSF.mul_comm]
          rw [ht1, ht2, ht3, Cpx.sub_self, Cpx.sub,
              show Cpx.neg Cpx.zero = Cpx.zero from Cpx.ext OSF.neg_zero OSF.neg_zero, Cpx.add_zero]
          rfl
        rw [h0_calc] at hle
        have hle0 : fLe (fMul (Cpx.normSq (chi0 (ip.cinner (mSub x p) w))) (fInv (chi0 (ip.cinner w w)).re)) fZero := by
          have h1 := OSF.sub_nonneg_of_le hle
          have heq : fSub (fSub (chi0 (ip.cinner (mSub x p) (mSub x p))).re
                       (fMul (Cpx.normSq (chi0 (ip.cinner (mSub x p) w))) (fInv (chi0 (ip.cinner w w)).re)))
                       (chi0 (ip.cinner (mSub x p) (mSub x p))).re =
              fNeg (fMul (Cpx.normSq (chi0 (ip.cinner (mSub x p) w))) (fInv (chi0 (ip.cinner w w)).re)) := by
            simp only [OSF.sub_def]
            rw [OSF.add_comm _ (fNeg (chi0 (ip.cinner (mSub x p) (mSub x p))).re),
                ← OSF.add_assoc, OSF.neg_add_cancel, OSF.zero_add]
          rw [heq] at h1; exact OSF.nonpos_of_neg_nonneg h1
        have hns0 : Cpx.normSq (chi0 (ip.cinner (mSub x p) w)) = fZero := by
          have hmul0 : fMul (Cpx.normSq (chi0 (ip.cinner (mSub x p) w))) (fInv (chi0 (ip.cinner w w)).re) = fZero :=
            OSF.le_antisymm hle0 (OSF.mul_nonneg (Cpx.normSq_nonneg _) (OSF.inv_pos hww_pos).1)
          cases OSF.mul_eq_zero hmul0 with
          | inl h1 => exact h1
          | inr h2 => exact absurd h2 (Ne.symm (OSF.inv_pos hww_pos).2)
        exact Cpx.normSq_eq_zero.mp hns0
    · intro m
      rw [chiM_zero]
      by_cases hww : chiM ω m (ip.cinner w w) = Cpx.zero
      · have hcs := ((specLe_iff_chi.mp (cyclic_cauchy_schwarz_sq hω ip (mSub x p) w)).2 m).1
        rw [chiM_mul hω, chiM_star hω, Cpx.conj_mul_self, chiM_mul hω, hww, Cpx.mul_zero] at hcs
        exact Cpx.normSq_eq_zero.mp (OSF.le_antisymm hcs (Cpx.normSq_nonneg _))
      · have hww_re_ne : (chiM ω m (ip.cinner w w)).re ≠ fZero :=
          fun h => hww (Cpx.ext h ((ip.cinner_self_pos w).2 m).2)
        have hww_pos : fLt fZero (chiM ω m (ip.cinner w w)).re :=
          ⟨((ip.cinner_self_pos w).2 m).1, Ne.symm hww_re_ne⟩
        let c := Cpx.mul (chiM ω m (ip.cinner (mSub x p) w)) (Cpx.ofReal (fInv (chiM ω m (ip.cinner w w)).re))
        let w' := mAdd p (mSmul (ofCpx c) w)
        have hw' : W w' := hW.add_mem hp (hW.smul_mem _ hw)
        have hle := ((specLe_iff_chi.mp (hmin w' hw')).2 m).1
        have hsub_eq : mSub x w' = mSub (mSub x p) (mSmul (ofCpx c) w) := by
          unfold mSub; rw [mNeg_add, mAdd_assoc]
        rw [hsub_eq] at hle
        have hm_calc : (chiM ω m (ip.cinner (mSub (mSub x p) (mSmul (ofCpx c) w))
                                            (mSub (mSub x p) (mSmul (ofCpx c) w)))).re =
            fSub (chiM ω m (ip.cinner (mSub x p) (mSub x p))).re
                 (fMul (Cpx.normSq (chiM ω m (ip.cinner (mSub x p) w))) (fInv (chiM ω m (ip.cinner w w)).re)) := by
          generalize hu : mSub x p = u
          have hc_eq : c = Cpx.mul (chiM ω m (ip.cinner u w)) (Cpx.ofReal (fInv (chiM ω m (ip.cinner w w)).re)) := by
            rw [← hu]
          rw [ip.cinner_sub_left hω, ip.cinner_sub_right hω, ip.cinner_sub_right hω,
              ip.cinner_smul_left, ip.cinner_smul_right hω, ip.cinner_smul_left, ip.cinner_smul_right hω]
          simp only [chiM_sub, chiM_mul hω, chiM_star hω, chiM_ofCpx]
          have hww_real : chiM ω m (ip.cinner w w) = Cpx.ofReal (chiM ω m (ip.cinner w w)).re :=
            Cpx.ext rfl ((ip.cinner_self_pos w).2 m).2
          have hstar_yx : chiM ω m (ip.cinner w u) = Cpx.conj (chiM ω m (ip.cinner u w)) := by
            rw [ip.cinner_star_symm w u, chiM_star hω]
          have ht1 : Cpx.mul (Cpx.conj c) (chiM ω m (ip.cinner u w)) =
              Cpx.ofReal (fMul (Cpx.normSq (chiM ω m (ip.cinner u w))) (fInv (chiM ω m (ip.cinner w w)).re)) := by
            rw [hc_eq, Cpx.conj_mul, Cpx.conj_ofReal, Cpx.mul_comm _ (Cpx.ofReal _),
                Cpx.mul_assoc, Cpx.conj_mul_self, ← Cpx.ofReal_mul, OSF.mul_comm]
          have ht2 : Cpx.mul c (chiM ω m (ip.cinner w u)) =
              Cpx.ofReal (fMul (Cpx.normSq (chiM ω m (ip.cinner u w))) (fInv (chiM ω m (ip.cinner w w)).re)) := by
            rw [hc_eq, hstar_yx, Cpx.mul_comm (chiM ω m (ip.cinner u w)), Cpx.mul_assoc,
                Cpx.mul_conj, ← Cpx.ofReal_mul, OSF.mul_comm]
          have ht3 : Cpx.mul c (Cpx.mul (Cpx.conj c) (chiM ω m (ip.cinner w w))) =
              Cpx.ofReal (fMul (Cpx.normSq (chiM ω m (ip.cinner u w))) (fInv (chiM ω m (ip.cinner w w)).re)) := by
            rw [hc_eq, hww_real, Cpx.conj_mul, Cpx.conj_ofReal, Cpx.mul_assoc (Cpx.conj _),
                ← Cpx.ofReal_mul]
            dsimp only [Cpx.ofReal]
            rw [OSF.inv_mul_cancel hww_re_ne]
            change Cpx.mul (Cpx.mul _ _) (Cpx.mul _ Cpx.one) = _
            rw [Cpx.mul_one, Cpx.mul_comm (chiM ω m (ip.cinner u w)), Cpx.mul_assoc, Cpx.mul_conj]
            change Cpx.mul (Cpx.ofReal _) (Cpx.ofReal _) = Cpx.ofReal _
            rw [← Cpx.ofReal_mul, OSF.mul_comm]
          rw [ht1, ht2, ht3, Cpx.sub_self, Cpx.sub,
              show Cpx.neg Cpx.zero = Cpx.zero from Cpx.ext OSF.neg_zero OSF.neg_zero, Cpx.add_zero]
          rfl
        rw [hm_calc] at hle
        have hle0 : fLe (fMul (Cpx.normSq (chiM ω m (ip.cinner (mSub x p) w))) (fInv (chiM ω m (ip.cinner w w)).re)) fZero := by
          have h1 := OSF.sub_nonneg_of_le hle
          have heq : fSub (fSub (chiM ω m (ip.cinner (mSub x p) (mSub x p))).re
                       (fMul (Cpx.normSq (chiM ω m (ip.cinner (mSub x p) w))) (fInv (chiM ω m (ip.cinner w w)).re)))
                       (chiM ω m (ip.cinner (mSub x p) (mSub x p))).re =
              fNeg (fMul (Cpx.normSq (chiM ω m (ip.cinner (mSub x p) w))) (fInv (chiM ω m (ip.cinner w w)).re)) := by
            simp only [OSF.sub_def]
            rw [OSF.add_comm _ (fNeg (chiM ω m (ip.cinner (mSub x p) (mSub x p))).re),
                ← OSF.add_assoc, OSF.neg_add_cancel, OSF.zero_add]
          rw [heq] at h1; exact OSF.nonpos_of_neg_nonneg h1
        have hns0 : Cpx.normSq (chiM ω m (ip.cinner (mSub x p) w)) = fZero := by
          have hmul0 : fMul (Cpx.normSq (chiM ω m (ip.cinner (mSub x p) w))) (fInv (chiM ω m (ip.cinner w w)).re) = fZero :=
            OSF.le_antisymm hle0 (OSF.mul_nonneg (Cpx.normSq_nonneg _) (OSF.inv_pos hww_pos).1)
          cases OSF.mul_eq_zero hmul0 with
          | inl h1 => exact h1
          | inr h2 => exact absurd h2 (Ne.symm (OSF.inv_pos hww_pos).2)
        exact Cpx.normSq_eq_zero.mp hns0
  · intro horth w hw
    have hdecomp : mSub x w = mAdd (mSub x p) (mSub p w) := by
      unfold mSub; rw [mAdd_assoc, ← mAdd_assoc (mNeg p), mNeg_add_cancel, mZero_add]
    have hpw : W (mSub p w) := hW.sub_mem hp hw
    have hpyth := cyclic_pythagoras hω ip (horth (mSub p w) hpw)
    rw [ip.toCyclicNorm_sq hω, ip.toCyclicNorm_sq hω, ip.toCyclicNorm_sq hω, ← hdecomp] at hpyth
    rw [hpyth]
    unfold specLe
    have hsub : CyclicRing.sub (CyclicRing.add (ip.cinner (mSub x p) (mSub x p)) (ip.cinner (mSub p w) (mSub p w)))
                               (ip.cinner (mSub x p) (mSub x p)) = ip.cinner (mSub p w) (mSub p w) := by
      unfold CyclicRing.sub
      rw [CyclicRing.add_comm (ip.cinner (mSub x p) (mSub x p)), CyclicRing.add_assoc,
          CyclicRing.add_neg_cancel, CyclicRing.add_zero]
    rw [hsub]
    exact ip.cinner_self_pos (mSub p w)

/-- Uniqueness of Orthogonal Projection onto any K_n(I)-submodule W. -/
theorem ortho_proj_unique {ω : Cpx F} (hω : PrimRoot F n ω)
    (ip : CyclicInnerProduct F (n := n) ω M) {W : M → Prop} (hW : IsCyclicSubmodule F W)
    (x : M) {p1 p2 : M} (hp1 : W p1) (hp2 : W p2)
    (h1 : ∀ w, W w → ip.cinner (mSub x p1) w = CyclicRing.zero)
    (h2 : ∀ w, W w → ip.cinner (mSub x p2) w = CyclicRing.zero) : p1 = p2 := by
  have hd : W (mSub p2 p1) := hW.sub_mem hp2 hp1
  have hdiff : mSub p2 p1 = mSub (mSub x p1) (mSub x p2) := by
    unfold mSub; rw [mNeg_add, mNeg_neg, mAdd_assoc, ← mAdd_assoc (mNeg p1),
      mAdd_comm (mNeg p1) (mNeg x), mAdd_assoc (mNeg x), ← mAdd_assoc,
      mAdd_neg_cancel, mZero_add, mAdd_comm]
  have hzero : ip.cinner (mSub p2 p1) (mSub p2 p1) = CyclicRing.zero := by
    calc ip.cinner (mSub p2 p1) (mSub p2 p1)
        = ip.cinner (mSub (mSub x p1) (mSub x p2)) (mSub p2 p1) := by rw [← hdiff]
      _ = CyclicRing.sub (ip.cinner (mSub x p1) (mSub p2 p1)) (ip.cinner (mSub x p2) (mSub p2 p1)) :=
          ip.cinner_sub_left hω _ _ _
      _ = CyclicRing.sub CyclicRing.zero CyclicRing.zero := by rw [h1 _ hd, h2 _ hd]
      _ = CyclicRing.zero := CyclicRing.sub_self CyclicRing.zero
  exact (mEq_of_sub_eq_zero (ip.cinner_self_eq_zero _ hzero)).symm

end CyclicHilbert

/-! ## Section 7: Concrete Banach & Hilbert Models, Riesz Representation, and Strict Separation -/

section ConcreteModels

open OSF Cpx CyclicRing CyclicModule

variable {F : Type} [OrderedSqrtField F]

/-- Cauchy completeness of the base ordered field F (satisfied by the real numbers R). -/
def IsCompleteField (F : Type) [OrderedSqrtField F] : Prop :=
  ∀ seq : Nat → F,
    (∀ δ : F, fLt fZero δ → ∃ N : Nat, ∀ p q : Nat, N ≤ p → N ≤ q → fLe (fAbs (fSub (seq p) (seq q))) δ) →
    ∃ L : F, ∀ δ : F, fLt fZero δ → ∃ N : Nat, ∀ k : Nat, N ≤ k → fLe (fAbs (fSub (seq k) L)) δ

theorem cpxAbs_re_le (z : Cpx F) : fLe (fAbs z.re) (Cpx.cpxAbs z) := by
  have h1 : fLe (fMul z.re z.re) (Cpx.normSq z) := by
    have h := OSF.add_le_add_left (OSF.sq_nonneg z.im) (fMul z.re z.re)
    rw [OSF.add_zero] at h; exact h
  exact OSF.sqrt_mono (OSF.sq_nonneg z.re) h1

theorem cpxAbs_im_le (z : Cpx F) : fLe (fAbs z.im) (Cpx.cpxAbs z) := by
  have h1 : fLe (fMul z.im z.im) (Cpx.normSq z) := by
    have h := OSF.add_le_add_right (OSF.sq_nonneg z.re) (fMul z.im z.im)
    rw [OSF.zero_add] at h; exact h
  exact OSF.sqrt_mono (OSF.sq_nonneg z.im) h1

theorem cpxAbs_le_abs_re_add_abs_im (z : Cpx F) :
    fLe (Cpx.cpxAbs z) (fAdd (fAbs z.re) (fAbs z.im)) := by
  have hz : z = Cpx.add (Cpx.ofReal z.re) (Cpx.mul Cpx.Iu (Cpx.ofReal z.im)) := by
    apply Cpx.ext
    · show z.re = fAdd z.re (fSub (fMul fZero z.im) (fMul fOne fZero))
      rw [OSF.zero_mul, OSF.mul_zero, OSF.sub_self, OSF.add_zero]
    · show z.im = fAdd fZero (fAdd (fMul fZero fZero) (fMul fOne z.im))
      rw [OSF.mul_zero, OSF.one_mul, OSF.zero_add, OSF.zero_add]
  have htri := Cpx.cpxAbs_add (Cpx.ofReal z.re) (Cpx.mul Cpx.Iu (Cpx.ofReal z.im))
  rw [← hz, Cpx.cpxAbs_mul, Cpx.cpxAbs_ofReal, Cpx.cpxAbs_ofReal] at htri
  have hIu : Cpx.cpxAbs (Cpx.Iu (F := F)) = fOne := by
    unfold Cpx.cpxAbs Cpx.normSq Cpx.Iu
    rw [OSF.mul_zero, OSF.mul_one, OSF.zero_add]; exact OSF.sqrt_one
  rw [hIu, OSF.one_mul] at htri; exact htri

theorem cpx_complete (hF : IsCompleteField F) (seq : Nat → Cpx F)
    (hc : ∀ δ : F, fLt fZero δ → ∃ N : Nat, ∀ p q : Nat, N ≤ p → N ≤ q →
      fLe (Cpx.cpxAbs (Cpx.sub (seq p) (seq q))) δ) :
    ∃ L : Cpx F, ∀ δ : F, fLt fZero δ → ∃ N : Nat, ∀ k : Nat, N ≤ k →
      fLe (Cpx.cpxAbs (Cpx.sub (seq k) L)) δ := by
  have hre : ∃ Lr : F, ∀ δ : F, fLt fZero δ → ∃ N : Nat, ∀ k : Nat, N ≤ k → fLe (fAbs (fSub (seq k).re Lr)) δ := by
    apply hF (fun k => (seq k).re)
    intro δ hδ; obtain ⟨N, hN⟩ := hc δ hδ
    exact ⟨N, fun p q hp hq => OSF.le_trans (cpxAbs_re_le (Cpx.sub (seq p) (seq q))) (hN p q hp hq)⟩
  have him : ∃ Li : F, ∀ δ : F, fLt fZero δ → ∃ N : Nat, ∀ k : Nat, N ≤ k → fLe (fAbs (fSub (seq k).im Li)) δ := by
    apply hF (fun k => (seq k).im)
    intro δ hδ; obtain ⟨N, hN⟩ := hc δ hδ
    exact ⟨N, fun p q hp hq => OSF.le_trans (cpxAbs_im_le (Cpx.sub (seq p) (seq q))) (hN p q hp hq)⟩
  obtain ⟨Lr, hLr⟩ := hre
  obtain ⟨Li, hLi⟩ := him
  refine ⟨⟨Lr, Li⟩, fun δ hδ => ?_⟩
  obtain ⟨N1, hN1⟩ := hLr (fMul fHalf δ) (OSF.mul_pos OSF.half_pos hδ)
  obtain ⟨N2, hN2⟩ := hLi (fMul fHalf δ) (OSF.mul_pos OSF.half_pos hδ)
  refine ⟨Nat.max N1 N2, fun k hk => ?_⟩
  have h1 := hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk)
  have h2 := hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk)
  have hle := OSF.le_trans (cpxAbs_le_abs_re_add_abs_im (Cpx.sub (seq k) ⟨Lr, Li⟩)) (OSF.add_le_add h1 h2)
  rw [OSF.half_add_half] at hle; exact hle

/-! Standard d-dimensional module Fin d -> CyclicRing F n -/

variable {n : Nat} {ω : Cpx F}

@[instance_reducible]
def cyclicModuleFin (hω : PrimRoot F n ω) (d : Nat) : CyclicModule F n (Fin d → CyclicRing F n) where
  zero := fun _ => CyclicRing.zero
  add x y := fun j => CyclicRing.add (x j) (y j)
  neg x := fun j => CyclicRing.neg (x j)
  smul a x := fun j => CyclicRing.mul a (x j)
  add_comm _ _ := funext (fun _ => CyclicRing.add_comm _ _)
  add_assoc _ _ _ := funext (fun _ => CyclicRing.add_assoc _ _ _)
  zero_add _ := funext (fun _ => CyclicRing.zero_add _)
  add_neg_cancel _ := funext (fun _ => CyclicRing.add_neg_cancel _)
  smul_add _ _ _ := funext (fun _ => CyclicRing.left_distrib hω _ _ _)
  add_smul _ _ _ := funext (fun _ => CyclicRing.right_distrib hω _ _ _)
  mul_smul _ _ _ := funext (fun _ => CyclicRing.mul_assoc hω _ _ _)
  one_smul _ := funext (fun _ => CyclicRing.one_mul hω _)

def stdBasis {d : Nat} (j : Fin d) : Fin d → CyclicRing F n :=
  fun i => if i = j then CyclicRing.one else CyclicRing.zero

/-! Helper lemmas on finSumCR and finSumCpx for concrete models -/

theorem finSumCR_add {k : Nat} (f g : Fin k → CyclicRing F n) :
    finSumCR (fun i => CyclicRing.add (f i) (g i)) = CyclicRing.add (finSumCR f) (finSumCR g) := by
  induction k with
  | zero => exact (CyclicRing.add_zero CyclicRing.zero).symm
  | succ m ih =>
    change CyclicRing.add (CyclicRing.add (f 0) (g 0)) (finSumCR (fun i => CyclicRing.add (f i.succ) (g i.succ))) =
           CyclicRing.add (CyclicRing.add (f 0) (finSumCR (fun i => f i.succ)))
                          (CyclicRing.add (g 0) (finSumCR (fun i => g i.succ)))
    rw [ih (fun i => f i.succ) (fun i => g i.succ),
        CyclicRing.add_assoc, ← CyclicRing.add_assoc (g 0),
        CyclicRing.add_comm (g 0) (finSumCR (fun i => f i.succ)),
        CyclicRing.add_assoc (finSumCR (fun i => f i.succ)), ← CyclicRing.add_assoc]

theorem finSumCR_mul_left (hω : PrimRoot F n ω) {k : Nat} (a : CyclicRing F n) (f : Fin k → CyclicRing F n) :
    CyclicRing.mul a (finSumCR f) = finSumCR (fun i => CyclicRing.mul a (f i)) := by
  induction k with
  | zero => exact CyclicRing.mul_zero hω a
  | succ m ih =>
    change CyclicRing.mul a (CyclicRing.add (f 0) (finSumCR (fun i => f i.succ))) = _
    rw [CyclicRing.left_distrib hω, ih (fun i => f i.succ)]; rfl

theorem finSumCR_star (hω : PrimRoot F n ω) {k : Nat} (f : Fin k → CyclicRing F n) :
    CyclicRing.star (finSumCR f) = finSumCR (fun i => CyclicRing.star (f i)) := by
  induction k with
  | zero => exact star_zero hω
  | succ m ih =>
    change CyclicRing.star (CyclicRing.add (f 0) (finSumCR (fun i => f i.succ))) = _
    rw [star_add hω, ih (fun i => f i.succ)]; rfl

theorem finSumCR_congr {k : Nat} {f g : Fin k → CyclicRing F n} (h : ∀ i, f i = g i) :
    finSumCR f = finSumCR g := by
  induction k with
  | zero => rfl
  | succ m ih => change CyclicRing.add (f 0) _ = CyclicRing.add (g 0) _; rw [h 0, ih (fun i => h i.succ)]

theorem finSumCR_zero (k : Nat) : finSumCR (fun _ : Fin k => (CyclicRing.zero : CyclicRing F n)) = CyclicRing.zero := by
  induction k with
  | zero => rfl
  | succ m ih => change CyclicRing.add CyclicRing.zero _ = CyclicRing.zero; rw [ih, CyclicRing.add_zero]

theorem finSumCR_single {k : Nat} (j : Fin k) (v : CyclicRing F n) :
    finSumCR (fun i : Fin k => if i = j then v else CyclicRing.zero) = v := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    change CyclicRing.add (if (0 : Fin (m + 1)) = j then v else CyclicRing.zero)
                          (finSumCR (fun i : Fin m => if i.succ = j then v else CyclicRing.zero)) = v
    cases j using Fin.cases with
    | zero =>
      simp only [ite_true]
      have hc : finSumCR (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then v else CyclicRing.zero) =
          finSumCR (fun _ : Fin m => (CyclicRing.zero : CyclicRing F n)) := by
        apply finSumCR_congr; intro i
        have hne : i.succ ≠ (0 : Fin (m + 1)) := fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h)
        simp [hne]
      rw [hc, finSumCR_zero, CyclicRing.add_zero]
    | succ j' =>
      have hne0 : (0 : Fin (m + 1)) ≠ j'.succ := fun h => Nat.succ_ne_zero j'.val (congrArg Fin.val h).symm
      simp only [hne0, ite_false, CyclicRing.zero_add]
      have hc : finSumCR (fun i : Fin m => if i.succ = j'.succ then v else CyclicRing.zero) =
          finSumCR (fun i : Fin m => if i = j' then v else CyclicRing.zero) := by
        apply finSumCR_congr; intro i
        by_cases hij : i = j'
        · subst hij; simp
        · have hne : i.succ ≠ j'.succ := fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp [hij, hne]
      rw [hc, ih j']

theorem finSumCR_specPos {k : Nat} (f : Fin k → CyclicRing F n) (h : ∀ i, IsSpecPos ω (f i)) :
    IsSpecPos ω (finSumCR f) := by
  induction k with
  | zero =>
    change IsSpecPos ω CyclicRing.zero
    exact ⟨⟨OSF.le_refl fZero, rfl⟩, fun m => by rw [chiM_zero]; exact ⟨OSF.le_refl fZero, rfl⟩⟩
  | succ m ih => exact specPos_add (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

theorem finSumCR_specLe {k : Nat} (f g : Fin k → CyclicRing F n) (h : ∀ i, specLe ω (f i) (g i)) :
    specLe ω (finSumCR f) (finSumCR g) := by
  induction k with
  | zero => exact specLe_refl ω CyclicRing.zero
  | succ m ih => exact specLe_add (h 0) (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

theorem finSumCR_eq_zero_of_pos (hω : PrimRoot F n ω) {k : Nat} (f : Fin k → CyclicRing F n)
    (hpos : ∀ i, IsSpecPos ω (f i)) (hsum : finSumCR f = CyclicRing.zero) (i : Fin k) :
    f i = CyclicRing.zero := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have hrest_pos : IsSpecPos ω (finSumCR (fun j : Fin m => f j.succ)) :=
      finSumCR_specPos _ (fun j => hpos j.succ)
    have hf0 : f 0 = CyclicRing.zero := by
      apply specLe_antisymm hω
      · have hle : specLe ω (f 0) (CyclicRing.add (f 0) (finSumCR (fun j : Fin m => f j.succ))) := by
          unfold specLe
          have hsub : CyclicRing.sub (CyclicRing.add (f 0) (finSumCR (fun j : Fin m => f j.succ))) (f 0) =
              finSumCR (fun j : Fin m => f j.succ) := by
            unfold CyclicRing.sub
            rw [CyclicRing.add_comm (f 0), CyclicRing.add_assoc, CyclicRing.add_neg_cancel, CyclicRing.add_zero]
          rw [hsub]; exact hrest_pos
        exact hsum ▸ hle
      · unfold specLe; rw [CyclicRing.sub,
          show CyclicRing.neg (CyclicRing.zero (F := F) (n := n)) = CyclicRing.zero from
            CyclicRing.ext (Cpx.ext OSF.neg_zero OSF.neg_zero) (fun _ => Cpx.ext OSF.neg_zero OSF.neg_zero),
          CyclicRing.add_zero]
        exact hpos 0
    have hrest0 : finSumCR (fun j : Fin m => f j.succ) = CyclicRing.zero := by
      change CyclicRing.add (f 0) (finSumCR (fun j : Fin m => f j.succ)) = CyclicRing.zero at hsum
      rw [hf0, CyclicRing.zero_add] at hsum; exact hsum
    cases i using Fin.cases with
    | zero => exact hf0
    | succ j => exact ih (fun r => f r.succ) (fun r => hpos r.succ) hrest0 j

theorem finSumCR_le_of_pos {k : Nat} (f : Fin k → CyclicRing F n) (hpos : ∀ i, IsSpecPos ω (f i)) (j : Fin k) :
    specLe ω (f j) (finSumCR f) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      change specLe ω (f 0) (CyclicRing.add (f 0) (finSumCR (fun i : Fin m => f i.succ)))
      unfold specLe
      have hsub : CyclicRing.sub (CyclicRing.add (f 0) (finSumCR (fun i : Fin m => f i.succ))) (f 0) =
          finSumCR (fun i : Fin m => f i.succ) := by
        unfold CyclicRing.sub
        rw [CyclicRing.add_comm (f 0), CyclicRing.add_assoc, CyclicRing.add_neg_cancel, CyclicRing.add_zero]
      rw [hsub]; exact finSumCR_specPos _ (fun i => hpos i.succ)
    | succ j' =>
      change specLe ω (f j'.succ) (CyclicRing.add (f 0) (finSumCR (fun i : Fin m => f i.succ)))
      have h1 := ih (fun i => f i.succ) (fun i => hpos i.succ) j'
      have h2 : specLe ω (finSumCR (fun i : Fin m => f i.succ))
                         (CyclicRing.add (f 0) (finSumCR (fun i : Fin m => f i.succ))) := by
        unfold specLe
        have hsub : CyclicRing.sub (CyclicRing.add (f 0) (finSumCR (fun i : Fin m => f i.succ)))
                                   (finSumCR (fun i : Fin m => f i.succ)) = f 0 := by
          unfold CyclicRing.sub
          rw [CyclicRing.add_assoc, CyclicRing.add_neg_cancel, CyclicRing.add_zero]
        rw [hsub]; exact hpos 0
      exact specLe_trans ω h1 h2

/-! Concrete Model 1: l^2_d(K_n(I)) is a Hilbert n-Cyclic Refined Neutrosophic Vector Space -/

def l2Inner (hω : PrimRoot F n ω) (d : Nat) :
    @CyclicInnerProduct F _ n ω (Fin d → CyclicRing F n) (cyclicModuleFin hω d) :=
  let _ : CyclicModule F n (Fin d → CyclicRing F n) := cyclicModuleFin hω d
  { cinner := fun x y => finSumCR (fun j : Fin d => CyclicRing.mul (x j) (CyclicRing.star (y j)))
    cinner_add_left := fun x y z => by
      change finSumCR (fun j => CyclicRing.mul (CyclicRing.add (x j) (y j)) (CyclicRing.star (z j))) = _
      rw [finSumCR_congr (fun j => CyclicRing.right_distrib hω _ _ _), finSumCR_add]
    cinner_smul_left := fun a x y => by
      change finSumCR (fun j => CyclicRing.mul (CyclicRing.mul a (x j)) (CyclicRing.star (y j))) = _
      rw [finSumCR_congr (fun j => CyclicRing.mul_assoc hω _ _ _), ← finSumCR_mul_left hω]
    cinner_star_symm := fun x y => by
      rw [finSumCR_star hω]
      apply finSumCR_congr; intro j
      rw [star_mul hω, star_star hω, CyclicRing.mul_comm hω]
    cinner_self_pos := fun x =>
      finSumCR_specPos _ (fun j => by rw [CyclicRing.mul_comm hω]; exact specPos_star_mul_self hω (x j))
    cinner_self_eq_zero := fun x hx => by
      funext j
      have hj := finSumCR_eq_zero_of_pos hω
        (fun i => CyclicRing.mul (x i) (CyclicRing.star (x i)))
        (fun i => by rw [CyclicRing.mul_comm hω]; exact specPos_star_mul_self hω (x i)) hx j
      rw [CyclicRing.mul_comm hω, ← specAbs_sq hω] at hj
      apply (specAbs_eq_zero hω).mp
      apply dft_inj hω
      · have h0 := congrArg chi0 hj
        rw [chi0_mul, chi0_zero] at h0
        rw [chi0_zero]
        have hsq : fMul (Cpx.cpxAbs (chi0 (x j))) (Cpx.cpxAbs (chi0 (x j))) = fZero := by
          rw [chi0_specAbs, ← Cpx.ofReal_mul] at h0; exact congrArg Cpx.re h0
        cases OSF.mul_eq_zero hsq with
        | inl h1 => rw [chi0_specAbs, h1]; rfl
        | inr h1 => rw [chi0_specAbs, h1]; rfl
      · intro m
        have hm := congrArg (chiM ω m) hj
        rw [chiM_mul hω, chiM_zero] at hm
        rw [chiM_zero]
        have hsq : fMul (Cpx.cpxAbs (chiM ω m (x j))) (Cpx.cpxAbs (chiM ω m (x j))) = fZero := by
          rw [chiM_specAbs hω, ← Cpx.ofReal_mul] at hm; exact congrArg Cpx.re hm
        cases OSF.mul_eq_zero hsq with
        | inl h1 => rw [chiM_specAbs hω, h1]; rfl
        | inr h1 => rw [chiM_specAbs hω, h1]; rfl }

/-- Completeness of l^2_d(K_n(I)): For any Cauchy-complete ordered field F (e.g., R),
    every n >= 1, and every d >= 0, l^2_d(K_n(I)) is a CyclicHilbert space! -/
theorem l2_is_cyclicHilbert (hF : IsCompleteField F) (hω : PrimRoot F n ω) (d : Nat) :
    @CyclicHilbert F _ n (Fin d → CyclicRing F n) (cyclicModuleFin hω d) ω hω (l2Inner hω d) := by
  let _ := cyclicModuleFin hω d
  intro seq hc
  rw [cyclicCauchy_iff_scalar] at hc
  -- Each coordinate j and each Fourier channel (chi0, chiM m) is Cauchy in Cpx F!
  have hcoord0 : ∀ j : Fin d, ∃ L0j : Cpx F, ∀ δ : F, fLt fZero δ →
      ∃ N : Nat, ∀ k : Nat, N ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chi0 (seq k j)) L0j)) δ := by
    intro j
    apply cpx_complete hF (fun k => chi0 (seq k j))
    intro δ hδ
    obtain ⟨N, hN⟩ := hc δ hδ
    refine ⟨N, fun p q hp hq => ?_⟩
    have hnorm := hN p q hp hq
    have hle_j : specLe ω (specAbs ω (CyclicRing.sub (seq p j) (seq q j)))
        (((l2Inner hω d).toCyclicNorm hω).cnorm (mSub (seq p) (seq q))) := by
      rw [(l2Inner hω d).toCyclicNorm_eq_specSqrt hω]
      apply specSqrt_mono hω (specPos_star_mul_self hω _)
      have hterm := finSumCR_le_of_pos
        (fun i : Fin d => CyclicRing.mul (CyclicRing.sub (seq p i) (seq q i))
                                         (CyclicRing.star (CyclicRing.sub (seq p i) (seq q i))))
        (fun i => by rw [CyclicRing.mul_comm hω]; exact specPos_star_mul_self hω _) j
      rw [CyclicRing.mul_comm hω] at hterm; exact hterm
    have h1 := (specLe_iff_chi.mp (specLe_trans ω hle_j hnorm)).1.1
    rw [chi0_specAbs, chi0_sub] at h1; exact h1
  have hcoordM : ∀ (j : Fin d) (m : Fin n), ∃ Lmj : Cpx F, ∀ δ : F, fLt fZero δ →
      ∃ N : Nat, ∀ k : Nat, N ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chiM ω m (seq k j)) Lmj)) δ := by
    intro j m
    apply cpx_complete hF (fun k => chiM ω m (seq k j))
    intro δ hδ
    obtain ⟨N, hN⟩ := hc δ hδ
    refine ⟨N, fun p q hp hq => ?_⟩
    have hnorm := hN p q hp hq
    have hle_j : specLe ω (specAbs ω (CyclicRing.sub (seq p j) (seq q j)))
        (((l2Inner hω d).toCyclicNorm hω).cnorm (mSub (seq p) (seq q))) := by
      rw [(l2Inner hω d).toCyclicNorm_eq_specSqrt hω]
      apply specSqrt_mono hω (specPos_star_mul_self hω _)
      have hterm := finSumCR_le_of_pos
        (fun i : Fin d => CyclicRing.mul (CyclicRing.sub (seq p i) (seq q i))
                                         (CyclicRing.star (CyclicRing.sub (seq p i) (seq q i))))
        (fun i => by rw [CyclicRing.mul_comm hω]; exact specPos_star_mul_self hω _) j
      rw [CyclicRing.mul_comm hω] at hterm; exact hterm
    have h1 := ((specLe_iff_chi.mp (specLe_trans ω hle_j hnorm)).2 m).1
    rw [chiM_specAbs hω, chiM_sub, CyclicRing.ofReal, chiM_ofCpx] at h1; exact h1
  let L0 : Fin d → Cpx F := fun j => Classical.choose (hcoord0 j)
  have hL0 : ∀ j δ, fLt fZero δ → ∃ N, ∀ k, N ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chi0 (seq k j)) (L0 j))) δ :=
    fun j => Classical.choose_spec (hcoord0 j)
  let LM : Fin d → Fin n → Cpx F := fun j m => Classical.choose (hcoordM j m)
  have hLM : ∀ j m δ, fLt fZero δ → ∃ N, ∀ k, N ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chiM ω m (seq k j)) (LM j m))) δ :=
    fun j m => Classical.choose_spec (hcoordM j m)
  let L : Fin d → CyclicRing F n := fun j => invDFT ω (L0 j) (fun m => LM j m)
  refine ⟨L, ?_⟩
  rw [cyclicConverges_iff_scalar]
  intro δ hδ
  cases d with
  | zero =>
    refine ⟨0, fun k _ => ?_⟩
    rw [(l2Inner hω 0).toCyclicNorm_eq_specSqrt hω]
    have hz : (l2Inner hω 0).cinner (mSub (seq k) L) (mSub (seq k) L) = CyclicRing.zero := rfl
    rw [hz]
    have hsq0 : specSqrt ω (CyclicRing.zero (F := F) (n := n)) = CyclicRing.zero := by
      apply dft_inj hω
      · rw [chi0_specSqrt, chi0_zero]; exact Cpx.ext OSF.sqrt_zero rfl
      · intro m; rw [chiM_specSqrt hω, chiM_zero]; exact Cpx.ext OSF.sqrt_zero rfl
    rw [hsq0, specLe_iff_chi]
    refine ⟨⟨hδ.1, rfl⟩, fun m => ?_⟩
    rw [chiM_zero, CyclicRing.ofReal, chiM_ofCpx]; exact ⟨hδ.1, rfl⟩
  | succ d' =>
    -- Choose eta = delta / (d' + 1) > 0 so sum_{j=0}^{d'} eta^2 <= (d'+1)*eta^2 <= delta^2!
    let η := fMul δ (fInv (natCast (d' + 1)))
    have hd_pos : fLt fZero (natCast (d' + 1) : F) := OSF.natCast_pos (Nat.zero_lt_succ d')
    have hη : fLt fZero η := OSF.mul_pos hδ (OSF.inv_pos hd_pos)
    have hN0_ex : ∀ j : Fin (d' + 1), ∃ N, ∀ k, N ≤ k →
        fLe (Cpx.cpxAbs (Cpx.sub (chi0 (seq k j)) (L0 j))) η := fun j => hL0 j η hη
    let N0 : Fin (d' + 1) → Nat := fun j => Classical.choose (hN0_ex j)
    have hN0 : ∀ j k, N0 j ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chi0 (seq k j)) (L0 j))) η :=
      fun j => Classical.choose_spec (hN0_ex j)
    have hNM_ex : ∀ (j : Fin (d' + 1)) (m : Fin n), ∃ N, ∀ k, N ≤ k →
        fLe (Cpx.cpxAbs (Cpx.sub (chiM ω m (seq k j)) (LM j m))) η := fun j m => hLM j m η hη
    let NM : Fin (d' + 1) → Fin n → Nat := fun j m => Classical.choose (hNM_ex j m)
    have hNM : ∀ j m k, NM j m ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chiM ω m (seq k j)) (LM j m))) η :=
      fun j m => Classical.choose_spec (hNM_ex j m)
    let Nall := finMaxNat (finMaxNat 0 N0) (fun j => finMaxNat 0 (fun m => NM j m))
    -- Helper: sum of k terms each <= η^2 is <= natCast k * η^2
    have hsum_le : ∀ {t : Nat} (g : Fin t → Cpx F),
        (∀ i, (g i).im = fZero ∧ fLe (g i).re (fMul η η)) →
        fLe (finSumCpx g).re (fMul (natCast t) (fMul η η)) := by
      intro t g hg
      induction t with
      | zero => show fLe fZero (fMul fZero (fMul η η)); rw [OSF.zero_mul]; exact OSF.le_refl fZero
      | succ s ih =>
        have h1 := OSF.add_le_add (hg 0).2 (ih (fun i => g i.succ) (fun i => hg i.succ))
        show fLe (fAdd (g 0).re (finSumCpx (fun i => g i.succ)).re)
                 (fMul (fAdd (natCast s) fOne) (fMul η η))
        rw [OSF.right_distrib, OSF.one_mul, OSF.add_comm (fMul (natCast s) (fMul η η))]; exact h1
    have hbound_sq : fLe (fMul (natCast (d' + 1)) (fMul η η)) (fMul δ δ) := by
      have h1 : fMul (natCast (d' + 1)) (fMul η η) = fMul (fMul δ δ) (fInv (natCast (d' + 1))) := by
        show fMul (natCast (d' + 1)) (fMul (fMul δ (fInv (natCast (d' + 1)))) (fMul δ (fInv (natCast (d' + 1))))) = _
        rw [← OSF.mul_assoc, ← OSF.mul_assoc (natCast (d' + 1)), OSF.mul_comm (natCast (d' + 1)) δ,
            OSF.mul_assoc δ (natCast (d' + 1)), OSF.mul_inv_cancel (OSF.natCast_ne_zero (Nat.zero_lt_succ d')),
            OSF.mul_one, OSF.mul_assoc]
      rw [h1]
      have hge1 : fLe fOne (natCast (d' + 1) : F) := by
        have h := OSF.add_le_add_right (OSF.natCast_nonneg (F := F) d') fOne
        rw [OSF.zero_add] at h; exact h
      have hinv_le1 : fLe (fInv (natCast (d' + 1) : F)) fOne := by
        have h := OSF.mul_le_mul_of_nonneg_left hge1 (OSF.inv_pos hd_pos).1
        rw [OSF.mul_one, OSF.inv_mul_cancel (OSF.natCast_ne_zero (Nat.zero_lt_succ d'))] at h; exact h
      have h2 := OSF.mul_le_mul_of_nonneg_left hinv_le1 (OSF.sq_nonneg δ)
      rw [OSF.mul_one] at h2; exact h2
    refine ⟨Nall, fun k hk => ?_⟩
    rw [(l2Inner hω (d' + 1)).toCyclicNorm_eq_specSqrt hω, specLe_iff_chi]
    refine ⟨⟨?_, rfl⟩, fun m => ?_⟩
    · rw [chi0_specSqrt]
      show fLe (fSqrt (chi0 ((l2Inner hω (d' + 1)).cinner (mSub (seq k) L) (mSub (seq k) L))).re) δ
      rw [← OSF.sqrt_sq hδ.1]
      apply OSF.sqrt_mono ((l2Inner hω (d' + 1)).cinner_self_pos _).1.1
      change fLe (chi0 (finSumCR (fun j : Fin (d' + 1) =>
        CyclicRing.mul (CyclicRing.sub (seq k j) (L j)) (CyclicRing.star (CyclicRing.sub (seq k j) (L j)))))).re
        (fMul δ δ)
      rw [chi0_finSumCR]
      apply OSF.le_trans (hsum_le _ (fun j => ?_)) hbound_sq
      rw [chi0_mul, chi0_star, Cpx.mul_conj, chi0_sub]
      refine ⟨rfl, ?_⟩
      change fLe (Cpx.normSq (Cpx.sub (chi0 (seq k j)) (L0 j))) (fMul η η)
      rw [← Cpx.cpxAbs_sq]
      exact (OSF.sq_le_sq_iff (Cpx.cpxAbs_nonneg _) hη.1).mpr
        (hN0 j k (Nat.le_trans (Nat.le_trans (le_finMaxNat_at 0 N0 j) (le_finMaxNat_base _ _)) hk))
    · rw [chiM_specSqrt hω, CyclicRing.ofReal, chiM_ofCpx]
      refine ⟨?_, rfl⟩
      show fLe (fSqrt (chiM ω m ((l2Inner hω (d' + 1)).cinner (mSub (seq k) L) (mSub (seq k) L))).re) δ
      rw [← OSF.sqrt_sq hδ.1]
      apply OSF.sqrt_mono (((l2Inner hω (d' + 1)).cinner_self_pos _).2 m).1
      change fLe (chiM ω m (finSumCR (fun j : Fin (d' + 1) =>
        CyclicRing.mul (CyclicRing.sub (seq k j) (L j)) (CyclicRing.star (CyclicRing.sub (seq k j) (L j)))))).re
        (fMul δ δ)
      rw [chiM_finSumCR]
      apply OSF.le_trans (hsum_le _ (fun j => ?_)) hbound_sq
      rw [chiM_mul hω, chiM_star hω, Cpx.mul_conj, chiM_sub]
      refine ⟨rfl, ?_⟩
      have hLm : chiM ω m (L j) = LM j m := chiM_invDFT hω _ _ m
      rw [hLm]
      change fLe (Cpx.normSq (Cpx.sub (chiM ω m (seq k j)) (LM j m))) (fMul η η)
      rw [← Cpx.cpxAbs_sq]
      exact (OSF.sq_le_sq_iff (Cpx.cpxAbs_nonneg _) hη.1).mpr
        (hNM j m k (Nat.le_trans (Nat.le_trans (le_finMaxNat_at 0 (fun r => NM j r) m)
          (le_finMaxNat_at (finMaxNat 0 N0) (fun j => finMaxNat 0 (fun r => NM j r)) j)) hk))

/-! Finite-Dimensional Riesz Representation Theorem on l^2_d(K_n(I)) -/

/-- Every K_n(I)-linear functional f : A^d -> A is represented as f(x) = <x, y_f>
    where (y_f)_j = (f(stdBasis j))*. -/
theorem riesz_repr_fin (hω : PrimRoot F n ω) (d : Nat)
    (f : (Fin d → CyclicRing F n) → CyclicRing F n)
    (hf_add : ∀ x y, f (fun j => CyclicRing.add (x j) (y j)) = CyclicRing.add (f x) (f y))
    (hf_smul : ∀ a x, f (fun j => CyclicRing.mul a (x j)) = CyclicRing.mul a (f x)) :
    let _ := cyclicModuleFin hω d
    let yf : Fin d → CyclicRing F n := fun j => CyclicRing.star (f (stdBasis j))
    ∀ x : Fin d → CyclicRing F n, f x = (l2Inner hω d).cinner x yf := by
  intro _ yf x
  have hf_zero : f (fun _ => CyclicRing.zero) = CyclicRing.zero := by
    have h := hf_smul CyclicRing.zero (fun _ => CyclicRing.zero)
    have harg : (fun _ : Fin d => CyclicRing.mul (CyclicRing.zero (F := F) (n := n)) CyclicRing.zero) =
        (fun _ => CyclicRing.zero) := funext (fun _ => CyclicRing.zero_mul hω _)
    rw [harg, CyclicRing.zero_mul hω] at h; exact h
  have hf_finSum : ∀ {k : Nat} (g : Fin k → (Fin d → CyclicRing F n)),
      f (fun j => finSumCR (fun i => g i j)) = finSumCR (fun i => f (g i)) := by
    intro k g
    induction k with
    | zero => exact hf_zero
    | succ m ih =>
      have harg : (fun j => finSumCR (fun i : Fin (m + 1) => g i j)) =
          (fun j => CyclicRing.add (g 0 j) (finSumCR (fun i : Fin m => g i.succ j))) := rfl
      rw [harg, hf_add, ih (fun i => g i.succ)]; rfl
  have hx_decomp : x = fun j => finSumCR (fun i : Fin d => CyclicRing.mul (x i) (stdBasis i j)) := by
    funext j
    have hcongr : finSumCR (fun i : Fin d => CyclicRing.mul (x i) (stdBasis i j)) =
        finSumCR (fun i : Fin d => if i = j then x j else CyclicRing.zero) := by
      apply finSumCR_congr; intro i
      unfold stdBasis
      by_cases h : i = j
      · subst h; simp only [ite_true, CyclicRing.mul_one hω]
      · have h' : j ≠ i := Ne.symm h; simp only [h, h', ite_false, CyclicRing.mul_zero hω]
    rw [hcongr, finSumCR_single]
  have hfx : f x = f (fun j => finSumCR (fun i : Fin d => CyclicRing.mul (x i) (stdBasis i j))) :=
    congrArg f hx_decomp
  rw [hfx, hf_finSum (fun i j => CyclicRing.mul (x i) (stdBasis i j))]
  apply finSumCR_congr; intro i
  rw [hf_smul (x i) (stdBasis i)]
  change CyclicRing.mul (x i) (f (stdBasis i)) = CyclicRing.mul (x i) (CyclicRing.star (CyclicRing.star (f (stdBasis i))))
  rw [star_star hω]

/-- Uniqueness of the Riesz representer in l^2_d(K_n(I)). -/
theorem riesz_repr_fin_unique (hω : PrimRoot F n ω) (d : Nat)
    {y1 y2 : Fin d → CyclicRing F n}
    (h : let _ := cyclicModuleFin hω d
         ∀ x : Fin d → CyclicRing F n, (l2Inner hω d).cinner x y1 = (l2Inner hω d).cinner x y2) :
    y1 = y2 := by
  let _ := cyclicModuleFin hω d
  funext j
  have hj := h (stdBasis j)
  have heval : ∀ y : Fin d → CyclicRing F n, (l2Inner hω d).cinner (stdBasis j) y = CyclicRing.star (y j) := by
    intro y
    change finSumCR (fun i : Fin d => CyclicRing.mul (stdBasis j i) (CyclicRing.star (y i))) = _
    have hc : finSumCR (fun i : Fin d => CyclicRing.mul (stdBasis j i) (CyclicRing.star (y i))) =
        finSumCR (fun i : Fin d => if i = j then CyclicRing.star (y j) else CyclicRing.zero) := by
      apply finSumCR_congr; intro i
      unfold stdBasis
      by_cases hi : i = j
      · subst hi; simp only [ite_true, CyclicRing.one_mul hω]
      · simp only [hi, ite_false, CyclicRing.zero_mul hω]
    rw [hc, finSumCR_single]
  rw [heval y1, heval y2] at hj
  have hst := congrArg CyclicRing.star hj
  rw [star_star hω, star_star hω] at hst; exact hst

/-- Sharp operator-norm bound for the Riesz representation: |f(x)|_A <= ||y_f||_A ||x||_A. -/
theorem riesz_repr_fin_bound (hω : PrimRoot F n ω) (d : Nat)
    (f : (Fin d → CyclicRing F n) → CyclicRing F n)
    (hf_add : ∀ x y, f (fun j => CyclicRing.add (x j) (y j)) = CyclicRing.add (f x) (f y))
    (hf_smul : ∀ a x, f (fun j => CyclicRing.mul a (x j)) = CyclicRing.mul a (f x))
    (x : Fin d → CyclicRing F n) :
    let _ := cyclicModuleFin hω d
    let yf : Fin d → CyclicRing F n := fun j => CyclicRing.star (f (stdBasis j))
    specLe ω (specAbs ω (f x))
      (CyclicRing.mul (((l2Inner hω d).toCyclicNorm hω).cnorm x)
                      (((l2Inner hω d).toCyclicNorm hω).cnorm yf)) := by
  intro _ yf
  rw [riesz_repr_fin hω d f hf_add hf_smul x]
  exact cyclic_cauchy_schwarz hω (l2Inner hω d) x yf

/-! Concrete Model 2: l^1_d(K_n(I)) is a Banach Space that is NOT Hilbert for d >= 2 -/

def l1Norm (hω : PrimRoot F n ω) (d : Nat) :
    @CyclicNorm F _ n ω (Fin d → CyclicRing F n) (cyclicModuleFin hω d) :=
  let _ : CyclicModule F n (Fin d → CyclicRing F n) := cyclicModuleFin hω d
  { cnorm := fun x => finSumCR (fun j : Fin d => specAbs ω (x j))
    cnorm_pos := fun x => finSumCR_specPos _ (fun j => specAbs_pos hω (x j))
    cnorm_eq_zero := fun x hx => by
      funext j
      have hj := finSumCR_eq_zero_of_pos hω (fun i => specAbs ω (x i))
        (fun i => specAbs_pos hω (x i)) hx j
      exact (specAbs_eq_zero hω).mp hj
    cnorm_smul := fun a x => by
      change finSumCR (fun j => specAbs ω (CyclicRing.mul a (x j))) = _
      rw [finSumCR_congr (fun j => specAbs_mul hω a (x j)), ← finSumCR_mul_left hω]
    cnorm_add := fun x y => by
      change specLe ω (finSumCR (fun j => specAbs ω (CyclicRing.add (x j) (y j))))
                      (CyclicRing.add (finSumCR (fun j => specAbs ω (x j))) (finSumCR (fun j => specAbs ω (y j))))
      rw [← finSumCR_add]
      exact finSumCR_specLe _ _ (fun j => specAbs_add hω (x j) (y j)) }

/-- Completeness of l^1_d(K_n(I)): For any Cauchy-complete ordered field F (e.g., R),
    every n >= 1, and every d >= 0, l^1_d(K_n(I)) is a CyclicBanach space! -/
theorem l1_is_cyclicBanach (hF : IsCompleteField F) (hω : PrimRoot F n ω) (d : Nat) :
    @CyclicBanach F _ n (Fin d → CyclicRing F n) (cyclicModuleFin hω d) ω (l1Norm hω d) := by
  let _ := cyclicModuleFin hω d
  intro seq hc
  rw [cyclicCauchy_iff_scalar] at hc
  have hcoord0 : ∀ j : Fin d, ∃ L0j : Cpx F, ∀ δ : F, fLt fZero δ →
      ∃ N : Nat, ∀ k : Nat, N ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chi0 (seq k j)) L0j)) δ := by
    intro j
    apply cpx_complete hF (fun k => chi0 (seq k j))
    intro δ hδ; obtain ⟨N, hN⟩ := hc δ hδ
    refine ⟨N, fun p q hp hq => ?_⟩
    have hle_j := finSumCR_le_of_pos (fun i : Fin d => specAbs ω (CyclicRing.sub (seq p i) (seq q i)))
      (fun i => specAbs_pos hω _) j
    have h1 := (specLe_iff_chi.mp (specLe_trans ω hle_j (hN p q hp hq))).1.1
    rw [chi0_specAbs, chi0_sub] at h1; exact h1
  have hcoordM : ∀ (j : Fin d) (m : Fin n), ∃ Lmj : Cpx F, ∀ δ : F, fLt fZero δ →
      ∃ N : Nat, ∀ k : Nat, N ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chiM ω m (seq k j)) Lmj)) δ := by
    intro j m
    apply cpx_complete hF (fun k => chiM ω m (seq k j))
    intro δ hδ; obtain ⟨N, hN⟩ := hc δ hδ
    refine ⟨N, fun p q hp hq => ?_⟩
    have hle_j := finSumCR_le_of_pos (fun i : Fin d => specAbs ω (CyclicRing.sub (seq p i) (seq q i)))
      (fun i => specAbs_pos hω _) j
    have h1 := ((specLe_iff_chi.mp (specLe_trans ω hle_j (hN p q hp hq))).2 m).1
    rw [chiM_specAbs hω, chiM_sub, CyclicRing.ofReal, chiM_ofCpx] at h1; exact h1
  let L0 : Fin d → Cpx F := fun j => Classical.choose (hcoord0 j)
  have hL0 : ∀ j δ, fLt fZero δ → ∃ N, ∀ k, N ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chi0 (seq k j)) (L0 j))) δ :=
    fun j => Classical.choose_spec (hcoord0 j)
  let LM : Fin d → Fin n → Cpx F := fun j m => Classical.choose (hcoordM j m)
  have hLM : ∀ j m δ, fLt fZero δ → ∃ N, ∀ k, N ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chiM ω m (seq k j)) (LM j m))) δ :=
    fun j m => Classical.choose_spec (hcoordM j m)
  let L : Fin d → CyclicRing F n := fun j => invDFT ω (L0 j) (fun m => LM j m)
  refine ⟨L, ?_⟩
  rw [cyclicConverges_iff_scalar]
  intro δ hδ
  cases d with
  | zero =>
    refine ⟨0, fun k _ => ?_⟩
    change specLe ω CyclicRing.zero (CyclicRing.ofReal δ)
    rw [specLe_iff_chi]
    refine ⟨⟨hδ.1, rfl⟩, fun m => ?_⟩
    rw [chiM_zero, CyclicRing.ofReal, chiM_ofCpx]; exact ⟨hδ.1, rfl⟩
  | succ d' =>
    let η := fMul δ (fInv (natCast (d' + 1)))
    have hd_pos : fLt fZero (natCast (d' + 1) : F) := OSF.natCast_pos (Nat.zero_lt_succ d')
    have hη : fLt fZero η := OSF.mul_pos hδ (OSF.inv_pos hd_pos)
    have hN0_ex : ∀ j : Fin (d' + 1), ∃ N, ∀ k, N ≤ k →
        fLe (Cpx.cpxAbs (Cpx.sub (chi0 (seq k j)) (L0 j))) η := fun j => hL0 j η hη
    let N0 : Fin (d' + 1) → Nat := fun j => Classical.choose (hN0_ex j)
    have hN0 : ∀ j k, N0 j ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chi0 (seq k j)) (L0 j))) η :=
      fun j => Classical.choose_spec (hN0_ex j)
    have hNM_ex : ∀ (j : Fin (d' + 1)) (m : Fin n), ∃ N, ∀ k, N ≤ k →
        fLe (Cpx.cpxAbs (Cpx.sub (chiM ω m (seq k j)) (LM j m))) η := fun j m => hLM j m η hη
    let NM : Fin (d' + 1) → Fin n → Nat := fun j m => Classical.choose (hNM_ex j m)
    have hNM : ∀ j m k, NM j m ≤ k → fLe (Cpx.cpxAbs (Cpx.sub (chiM ω m (seq k j)) (LM j m))) η :=
      fun j m => Classical.choose_spec (hNM_ex j m)
    let Nall := finMaxNat (finMaxNat 0 N0) (fun j => finMaxNat 0 (fun m => NM j m))
    have hsum_le : ∀ {t : Nat} (g : Fin t → Cpx F),
        (∀ i, fLe (g i).re η) → fLe (finSumCpx g).re (fMul (natCast t) η) := by
      intro t g hg
      induction t with
      | zero => show fLe fZero (fMul fZero η); rw [OSF.zero_mul]; exact OSF.le_refl fZero
      | succ s ih =>
        have h1 := OSF.add_le_add (hg 0) (ih (fun i => g i.succ) (fun i => hg i.succ))
        show fLe (fAdd (g 0).re (finSumCpx (fun i => g i.succ)).re) (fMul (fAdd (natCast s) fOne) η)
        rw [OSF.right_distrib, OSF.one_mul, OSF.add_comm (fMul (natCast s) η)]; exact h1
    have hmul_eq : fMul (natCast (d' + 1)) η = δ := by
      show fMul (natCast (d' + 1)) (fMul δ (fInv (natCast (d' + 1)))) = δ
      rw [← OSF.mul_assoc, OSF.mul_comm (natCast (d' + 1)) δ, OSF.mul_assoc,
          OSF.mul_inv_cancel (OSF.natCast_ne_zero (Nat.zero_lt_succ d')), OSF.mul_one]
    refine ⟨Nall, fun k hk => ?_⟩
    rw [specLe_iff_chi]
    refine ⟨⟨?_, ((l1Norm hω (d' + 1)).cnorm_pos _).1.2⟩, fun m => ?_⟩
    · change fLe (chi0 (finSumCR (fun j : Fin (d' + 1) => specAbs ω (CyclicRing.sub (seq k j) (L j))))).re δ
      rw [chi0_finSumCR, ← hmul_eq]
      apply hsum_le; intro j
      rw [chi0_specAbs, chi0_sub]
      exact hN0 j k (Nat.le_trans (Nat.le_trans (le_finMaxNat_at 0 N0 j) (le_finMaxNat_base _ _)) hk)
    · rw [CyclicRing.ofReal, chiM_ofCpx]
      refine ⟨?_, (((l1Norm hω (d' + 1)).cnorm_pos _).2 m).2⟩
      change fLe (chiM ω m (finSumCR (fun j : Fin (d' + 1) => specAbs ω (CyclicRing.sub (seq k j) (L j))))).re δ
      rw [chiM_finSumCR, ← hmul_eq]
      apply hsum_le; intro j
      rw [chiM_specAbs hω, chiM_sub, chiM_invDFT hω]
      exact hNM j m k (Nat.le_trans (Nat.le_trans (le_finMaxNat_at 0 (fun r => NM j r) m)
        (le_finMaxNat_at (finMaxNat 0 N0) (fun j => finMaxNat 0 (fun r => NM j r)) j)) hk)

/-- STRICT SEPARATION THEOREM:
    For every n >= 1 and every d >= 2, the Banach n-cyclic refined neutrosophic vector space
    l^1_d(K_n(I)) CANNOT be induced by any CyclicInnerProduct (violates the Parallelogram Law).
    Hence CyclicHilbertSpace is strictly contained in CyclicBanachSpace for every n >= 1. -/
theorem l1_not_hilbert (hω : PrimRoot F n ω) {d : Nat} (hd2 : 2 ≤ d) :
    let _ := cyclicModuleFin hω d
    ¬ ∃ ip : CyclicInnerProduct F (n := n) ω (Fin d → CyclicRing F n),
        ip.toCyclicNorm hω = l1Norm hω d := by
  intro _
  rintro ⟨ip, hip⟩
  let u : Fin d → CyclicRing F n := stdBasis ⟨0, by omega⟩
  let v : Fin d → CyclicRing F n := stdBasis ⟨1, by omega⟩
  have hpara := cyclic_parallelogram_law hω ip u v
  rw [hip] at hpara
  have hnorm_basis : ∀ j : Fin d, (l1Norm hω d).cnorm (stdBasis j) = CyclicRing.one := by
    intro j
    change finSumCR (fun i : Fin d => specAbs ω (stdBasis (n := n) j i)) = CyclicRing.one
    have hc : finSumCR (fun i : Fin d => specAbs ω (stdBasis (n := n) j i)) =
        finSumCR (fun i : Fin d => if i = j then (CyclicRing.one : CyclicRing F n) else CyclicRing.zero) := by
      apply finSumCR_congr; intro i
      unfold stdBasis
      by_cases hi : i = j
      · subst hi; simp only [ite_true, specAbs_one hω]
      · simp only [hi, ite_false, (specAbs_eq_zero hω).mpr rfl]
    rw [hc, finSumCR_single]
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hnorm_add : (l1Norm hω d).cnorm (mAdd u v) = CyclicRing.add CyclicRing.one CyclicRing.one := by
    change finSumCR (fun i : Fin d => specAbs ω (CyclicRing.add (u i) (v i))) = _
    have hc : finSumCR (fun i : Fin d => specAbs ω (CyclicRing.add (u i) (v i))) =
        CyclicRing.add (finSumCR (fun i : Fin d => if i = ⟨0, by omega⟩ then CyclicRing.one else CyclicRing.zero))
                       (finSumCR (fun i : Fin d => if i = ⟨1, by omega⟩ then CyclicRing.one else CyclicRing.zero)) := by
      rw [← finSumCR_add]
      apply finSumCR_congr; intro i
      show specAbs ω (CyclicRing.add (stdBasis ⟨0, by omega⟩ i) (stdBasis ⟨1, by omega⟩ i)) = _
      unfold stdBasis
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; simp only [ite_true, h01, ite_false, CyclicRing.add_zero, specAbs_one hω]
      · by_cases hi1 : i = ⟨1, by omega⟩
        · subst hi1; simp only [ite_true, hi0, ite_false, CyclicRing.zero_add, specAbs_one hω]
        · simp only [hi0, hi1, ite_false, CyclicRing.add_zero, (specAbs_eq_zero hω).mpr rfl]
    rw [hc, finSumCR_single, finSumCR_single]
  have hnorm_sub : (l1Norm hω d).cnorm (mSub u v) = CyclicRing.add CyclicRing.one CyclicRing.one := by
    change finSumCR (fun i : Fin d => specAbs ω (CyclicRing.sub (u i) (v i))) = _
    have hc : finSumCR (fun i : Fin d => specAbs ω (CyclicRing.sub (u i) (v i))) =
        CyclicRing.add (finSumCR (fun i : Fin d => if i = ⟨0, by omega⟩ then CyclicRing.one else CyclicRing.zero))
                       (finSumCR (fun i : Fin d => if i = ⟨1, by omega⟩ then CyclicRing.one else CyclicRing.zero)) := by
      rw [← finSumCR_add]
      apply finSumCR_congr; intro i
      show specAbs ω (CyclicRing.sub (stdBasis ⟨0, by omega⟩ i) (stdBasis ⟨1, by omega⟩ i)) = _
      unfold stdBasis
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0
        simp only [ite_true, h01, ite_false, CyclicRing.add_zero]
        have hz : CyclicRing.sub (CyclicRing.one (F := F) (n := n)) CyclicRing.zero = CyclicRing.one := by
          unfold CyclicRing.sub
          rw [show CyclicRing.neg (CyclicRing.zero (F := F) (n := n)) = CyclicRing.zero from
                CyclicRing.ext (Cpx.ext OSF.neg_zero OSF.neg_zero) (fun _ => Cpx.ext OSF.neg_zero OSF.neg_zero),
              CyclicRing.add_zero]
        rw [hz, specAbs_one hω]
      · by_cases hi1 : i = ⟨1, by omega⟩
        · subst hi1
          simp only [ite_true, hi0, ite_false, CyclicRing.zero_add]
          have hneg : CyclicRing.sub (CyclicRing.zero (F := F) (n := n)) CyclicRing.one = CyclicRing.neg CyclicRing.one :=
            CyclicRing.zero_add _
          rw [hneg, specAbs_neg hω, specAbs_one hω]
        · simp only [hi0, hi1, ite_false, CyclicRing.sub_self, CyclicRing.add_zero, (specAbs_eq_zero hω).mpr rfl]
    rw [hc, finSumCR_single, finSumCR_single]
  rw [hnorm_add, hnorm_sub, hnorm_basis ⟨0, by omega⟩, hnorm_basis ⟨1, by omega⟩] at hpara
  have hre := congrArg (fun z => (chi0 z).re) hpara
  simp only [chi0_add, chi0_mul, chi0_one] at hre
  -- LHS is (1+1)*(1+1) + (1+1)*(1+1) = 8; RHS is 1*1 + 1*1 + (1*1 + 1*1) = 4
  have h2 : fAdd (fOne : F) fOne = fTwo := rfl
  have hlhs : fAdd (Cpx.mul (Cpx.add (Cpx.one : Cpx F) Cpx.one) (Cpx.add Cpx.one Cpx.one)).re
                   (Cpx.mul (Cpx.add Cpx.one Cpx.one) (Cpx.add Cpx.one Cpx.one)).re =
              fAdd (fAdd fTwo fTwo) (fAdd fTwo fTwo) := by
    have hmul2 : (Cpx.mul (Cpx.add (Cpx.one : Cpx F) Cpx.one) (Cpx.add Cpx.one Cpx.one)).re = fAdd fTwo fTwo := by
      show fSub (fMul fTwo fTwo) (fMul (fAdd fZero fZero) (fAdd fZero fZero)) = fAdd fTwo fTwo
      rw [OSF.add_zero, OSF.mul_zero, OSF.sub_zero]
      show fMul (fAdd fOne fOne) fTwo = fAdd fTwo fTwo
      rw [OSF.right_distrib, OSF.one_mul]
    rw [hmul2]
  have hrhs : fAdd (fAdd (Cpx.mul (Cpx.one : Cpx F) Cpx.one).re (Cpx.mul Cpx.one Cpx.one).re)
                   (fAdd (Cpx.mul Cpx.one Cpx.one).re (Cpx.mul Cpx.one Cpx.one).re) =
              fAdd fTwo fTwo := by
    have h1 : (Cpx.mul (Cpx.one : Cpx F) Cpx.one).re = fOne := by
      rw [Cpx.mul_one]; rfl
    rw [h1]; rfl
  change fAdd (Cpx.mul (Cpx.add Cpx.one Cpx.one) (Cpx.add Cpx.one Cpx.one)).re
              (Cpx.mul (Cpx.add Cpx.one Cpx.one) (Cpx.add Cpx.one Cpx.one)).re =
         fAdd (fAdd (Cpx.mul (Cpx.one : Cpx F) Cpx.one).re (Cpx.mul Cpx.one Cpx.one).re)
              (fAdd (Cpx.mul Cpx.one Cpx.one).re (Cpx.mul Cpx.one Cpx.one).re) at hre
  rw [hlhs, hrhs] at hre
  have h4zero : fAdd (fTwo : F) fTwo = fZero := by
    have h1 : fAdd (fAdd (fTwo : F) fTwo) (fAdd fTwo fTwo) = fAdd (fAdd fTwo fTwo) fZero := by
      rw [OSF.add_zero]; exact hre
    exact OSF.add_left_cancel h1
  have h4pos : fLt (fZero : F) (fAdd fTwo fTwo) := OSF.add_pos OSF.two_pos OSF.two_pos
  exact h4pos.2 h4zero.symm

end ConcreteModels

end CyclicBanachHilbert

#print axioms CyclicBanachHilbert.CyclicRing.naive_conj_obstruction
#print axioms CyclicBanachHilbert.CyclicRing.real_sq_obstruction
#print axioms CyclicBanachHilbert.CyclicRing.order_unit_exists
#print axioms CyclicBanachHilbert.norm_roundtrip_cyclic
#print axioms CyclicBanachHilbert.cyclicConverges_iff_peirce
#print axioms CyclicBanachHilbert.cyclicCauchy_iff_peirce
#print axioms CyclicBanachHilbert.cyclicBanach_iff_peirce_banach
#print axioms CyclicBanachHilbert.cyclicLimit_unique
#print axioms CyclicBanachHilbert.cyclicConverges_imp_cauchy
#print axioms CyclicBanachHilbert.cyclicNorm_continuous
#print axioms CyclicBanachHilbert.inner_roundtrip_cyclic
#print axioms CyclicBanachHilbert.cyclic_cauchy_schwarz
#print axioms CyclicBanachHilbert.cyclic_parallelogram_law
#print axioms CyclicBanachHilbert.cyclic_pythagoras
#print axioms CyclicBanachHilbert.cyclicHilbert_iff_peirce_hilbert
#print axioms CyclicBanachHilbert.ortho_proj_iff_best_approx
#print axioms CyclicBanachHilbert.ortho_proj_unique
#print axioms CyclicBanachHilbert.l2_is_cyclicHilbert
#print axioms CyclicBanachHilbert.riesz_repr_fin
#print axioms CyclicBanachHilbert.riesz_repr_fin_unique
#print axioms CyclicBanachHilbert.riesz_repr_fin_bound
#print axioms CyclicBanachHilbert.l1_is_cyclicBanach
#print axioms CyclicBanachHilbert.l1_not_hilbert




