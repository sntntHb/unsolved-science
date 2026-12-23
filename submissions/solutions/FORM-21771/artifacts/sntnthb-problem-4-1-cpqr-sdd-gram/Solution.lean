/-
  FORM-21771 (arXiv:2602.05394, Problem 4.1):
  Quasi-Optimal Column-Pivoted QR (CPQR) for Matrices with
  Symmetric Diagonally Dominant (SDD) Gram Matrices.

  Pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

set_option autoImplicit false

namespace Form21771Problem41

/-! ## Section 1: Ordered Field Abstraction -/

class OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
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

section OrderedFieldProps

open Classical

variable {K : Type} [F : OrderedField K]

local notation "𝟎" => OrderedField.zero (K := K)
local notation "𝟏" => OrderedField.one (K := K)
local infixl:65 " ⊞ " => OrderedField.add
local prefix:75 "⊖ " => OrderedField.neg
local infixl:70 " ⊠ " => OrderedField.mul
local infix:50 " ≼ " => OrderedField.le

def sub (a b : K) : K := a ⊞ (⊖ b)
local infixl:65 " ⊟ " => sub

def div (a b : K) : K := a ⊠ (OrderedField.inv b)
local infixl:70 " ⊘ " => div

def lt (a b : K) : Prop := a ≼ b ∧ a ≠ b
local infix:50 " ≺ " => lt

def ofNat : Nat → K
  | 0 => 𝟎
  | n + 1 => ofNat n ⊞ 𝟏

def sq (a : K) : K := a ⊠ a

noncomputable def kabs (a : K) : K :=
  if 𝟎 ≼ a then a else ⊖ a

theorem add_zero (a : K) : a ⊞ 𝟎 = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : K) : a ⊞ (⊖ a) = 𝟎 := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one (a : K) : a ⊠ 𝟏 = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 : (⊖ c) ⊞ (c ⊞ a) = (⊖ c) ⊞ (c ⊞ b) := congrArg (F.add (⊖ c)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a ⊞ c = b ⊞ c) : a = b := by
  apply add_left_cancel (c := c)
  rw [F.add_comm c a, F.add_comm c b]
  exact h

theorem mul_zero (a : K) : a ⊠ 𝟎 = 𝟎 := by
  have h : (a ⊠ 𝟎) ⊞ (a ⊠ 𝟎) = (a ⊠ 𝟎) ⊞ 𝟎 := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 𝟎 ⊠ a = 𝟎 := by
  rw [F.mul_comm, mul_zero]

theorem neg_neg (a : K) : ⊖ (⊖ a) = a := by
  apply add_left_cancel (c := ⊖ a)
  rw [add_right_neg, F.add_left_neg]

theorem neg_zero : (⊖ 𝟎 : K) = 𝟎 := by
  apply add_left_cancel (c := 𝟎)
  rw [add_right_neg, F.zero_add]

theorem neg_add (a b : K) : ⊖ (a ⊞ b) = (⊖ a) ⊞ (⊖ b) := by
  apply add_left_cancel (c := a ⊞ b)
  rw [add_right_neg]
  rw [F.add_assoc, ← F.add_assoc b (⊖ a), F.add_comm b (⊖ a), F.add_assoc (⊖ a) b (⊖ b),
      add_right_neg, add_zero, add_right_neg]

theorem neg_mul (a b : K) : (⊖ a) ⊠ b = ⊖ (a ⊠ b) := by
  apply add_left_cancel (c := a ⊠ b)
  rw [add_right_neg, ← right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : K) : a ⊠ (⊖ b) = ⊖ (a ⊠ b) := by
  rw [F.mul_comm, neg_mul, F.mul_comm]

theorem neg_mul_neg (a b : K) : (⊖ a) ⊠ (⊖ b) = a ⊠ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : a ⊟ a = 𝟎 := add_right_neg a

theorem sub_zero (a : K) : a ⊟ 𝟎 = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : K) : 𝟎 ⊟ a = ⊖ a := by
  unfold sub; rw [F.zero_add]

theorem add_sub_cancel (a b : K) : (a ⊞ b) ⊟ b = a := by
  unfold sub; rw [F.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : K) : (a ⊟ b) ⊞ b = a := by
  unfold sub; rw [F.add_assoc, F.add_left_neg, add_zero]

theorem mul_sub (a b c : K) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  unfold sub; rw [F.left_distrib, mul_neg]

theorem sub_mul (a b c : K) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem inv_mul_cancel {a : K} (ha : a ≠ 𝟎) : (OrderedField.inv a) ⊠ a = 𝟏 := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem div_mul_cancel {a b : K} (hb : b ≠ 𝟎) : (a ⊘ b) ⊠ b = a := by
  unfold div; rw [F.mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ 𝟎) : (a ⊠ b) ⊘ b = a := by
  unfold div; rw [F.mul_assoc, F.mul_inv_cancel b hb, mul_one]

theorem mul_eq_zero {a b : K} (h : a ⊠ b = 𝟎) : a = 𝟎 ∨ b = 𝟎 := by
  by_cases ha : a = 𝟎
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (OrderedField.inv a)) h
    rw [← F.mul_assoc, inv_mul_cancel ha, F.one_mul, mul_zero] at h1
    exact h1

theorem add_le_add_right {a b : K} (h : a ≼ b) (c : K) : (a ⊞ c) ≼ (b ⊞ c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊞ c) ≼ (b ⊞ d) :=
  F.le_trans _ (b ⊞ c) _ (add_le_add_right h1 c) (F.add_le_add_left c d b h2)

theorem neg_le_neg {a b : K} (h : a ≼ b) : (⊖ b) ≼ (⊖ a) := by
  have h1 := F.add_le_add_left a b ((⊖ a) ⊞ (⊖ b)) h
  have hl : ((⊖ a) ⊞ (⊖ b)) ⊞ a = ⊖ b := by
    rw [F.add_comm (⊖ a) (⊖ b), F.add_assoc, F.add_left_neg, add_zero]
  have hr : ((⊖ a) ⊞ (⊖ b)) ⊞ b = ⊖ a := by
    rw [F.add_assoc, F.add_left_neg, add_zero]
  rw [hl, hr] at h1
  exact h1

theorem neg_nonneg {a : K} (h : a ≼ 𝟎) : 𝟎 ≼ (⊖ a) := by
  have h1 := neg_le_neg h
  rw [neg_zero] at h1
  exact h1

theorem neg_nonpos {a : K} (h : 𝟎 ≼ a) : (⊖ a) ≼ 𝟎 := by
  have h1 := neg_le_neg h
  rw [neg_zero] at h1
  exact h1

theorem sub_nonneg {a b : K} : 𝟎 ≼ (a ⊟ b) ↔ b ≼ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [F.zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (⊖ b)
    rw [add_right_neg] at h1
    exact h1

theorem sub_le_sub {a b c d : K} (h1 : a ≼ b) (h2 : d ≼ c) : (a ⊟ c) ≼ (b ⊟ d) :=
  add_le_add h1 (neg_le_neg h2)

theorem le_of_add_le_add_left {a b c : K} (h : (c ⊞ a) ≼ (c ⊞ b)) : a ≼ b := by
  have h1 := F.add_le_add_left _ _ (⊖ c) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≼ b) (hc : 𝟎 ≼ c) :
    (c ⊠ a) ≼ (c ⊠ b) := by
  have h1 : 𝟎 ≼ (b ⊟ a) := sub_nonneg.mpr h
  have h2 := F.mul_nonneg c (b ⊟ a) hc h1
  rw [mul_sub] at h2
  exact sub_nonneg.mp h2

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≼ b) (hc : 𝟎 ≼ c) :
    (a ⊠ c) ≼ (b ⊠ c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : K} (h1 : a ≼ b) (h2 : c ≼ d) (hc : 𝟎 ≼ c) (hb : 𝟎 ≼ b) :
    (a ⊠ c) ≼ (b ⊠ d) :=
  F.le_trans _ (b ⊠ c) _ (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem sq_nonneg (a : K) : 𝟎 ≼ sq a := by
  unfold sq
  rcases F.le_total 𝟎 a with h | h
  · exact F.mul_nonneg a a h h
  · have h1 := neg_nonneg h
    rw [← neg_mul_neg]
    exact F.mul_nonneg (⊖ a) (⊖ a) h1 h1

theorem zero_le_one : (𝟎 : K) ≼ 𝟏 := by
  have h := sq_nonneg (𝟏 : K)
  unfold sq at h
  rw [F.one_mul] at h
  exact h

theorem zero_lt_one : (𝟎 : K) ≺ 𝟏 := ⟨zero_le_one, F.zero_ne_one⟩

theorem ofNat_one : (ofNat 1 : K) = 𝟏 := by
  simp [ofNat, F.zero_add]

theorem ofNat_two : (ofNat 2 : K) = 𝟏 ⊞ 𝟏 := by
  change (ofNat 1 : K) ⊞ 𝟏 = 𝟏 ⊞ 𝟏
  rw [ofNat_one]

theorem ofNat_nonneg (n : Nat) : (𝟎 : K) ≼ ofNat n := by
  induction n with
  | zero => exact F.le_refl 𝟎
  | succ k ih =>
    unfold ofNat
    have h := add_le_add ih zero_le_one
    rw [F.zero_add] at h
    exact h

theorem ofNat_add (a b : Nat) : (ofNat (a + b) : K) = ofNat a ⊞ ofNat b := by
  induction b with
  | zero => simp only [Nat.add_zero, ofNat, add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [ofNat]
    rw [ih, F.add_assoc]

theorem ofNat_mul (a b : Nat) : (ofNat (a * b) : K) = ofNat a ⊠ ofNat b := by
  induction b with
  | zero => simp only [Nat.mul_zero, ofNat, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    simp only [ofNat]
    rw [F.left_distrib, mul_one]

theorem inv_pos {a : K} (ha : 𝟎 ≺ a) : 𝟎 ≺ OrderedField.inv a := by
  have hne : a ≠ 𝟎 := Ne.symm ha.2
  have hinv_ne : OrderedField.inv a ≠ 𝟎 := by
    intro h0
    have h1 := F.mul_inv_cancel a hne
    rw [h0, mul_zero] at h1
    exact F.zero_ne_one h1
  refine ⟨?_, Ne.symm hinv_ne⟩
  rcases F.le_total 𝟎 (OrderedField.inv a) with h | h
  · exact h
  · exfalso
    have h1 := F.mul_nonneg a (⊖ OrderedField.inv a) ha.1 (neg_nonneg h)
    rw [mul_neg, F.mul_inv_cancel a hne] at h1
    have h2 : (𝟏 : K) ≼ 𝟎 := by
      have := neg_le_neg h1
      rw [neg_neg, neg_zero] at this
      exact this
    exact F.zero_ne_one (F.le_antisymm 𝟎 𝟏 zero_le_one h2)

theorem inv_nonneg {a : K} (ha : 𝟎 ≼ a) : 𝟎 ≼ OrderedField.inv a := by
  by_cases h0 : a = 𝟎
  · rw [h0, F.inv_zero]; exact F.le_refl 𝟎
  · exact (inv_pos ⟨ha, Ne.symm h0⟩).1

theorem div_nonneg {a b : K} (ha : 𝟎 ≼ a) (hb : 𝟎 ≼ b) : 𝟎 ≼ (a ⊘ b) :=
  F.mul_nonneg a (OrderedField.inv b) ha (inv_nonneg hb)

theorem div_le_div_of_nonneg_right {a b c : K} (h : a ≼ b) (hc : 𝟎 ≼ c) :
    (a ⊘ c) ≼ (b ⊘ c) :=
  mul_le_mul_of_nonneg_right h (inv_nonneg hc)

theorem le_div_iff {a b c : K} (hc : 𝟎 ≺ c) : a ≼ (b ⊘ c) ↔ (a ⊠ c) ≼ b := by
  have hne : c ≠ 𝟎 := Ne.symm hc.2
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hc.1
    rw [div_mul_cancel hne] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (inv_pos hc).1
    change (a ⊠ c) ⊘ c ≼ b ⊘ c at h1
    rw [mul_div_cancel hne] at h1
    exact h1

theorem div_le_iff {a b c : K} (hc : 𝟎 ≺ c) : (a ⊘ c) ≼ b ↔ a ≼ (b ⊠ c) := by
  have hne : c ≠ 𝟎 := Ne.symm hc.2
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hc.1
    rw [div_mul_cancel hne] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (inv_pos hc).1
    change a ⊘ c ≼ (b ⊠ c) ⊘ c at h1
    rw [mul_div_cancel hne] at h1
    exact h1

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  refine ⟨F.le_trans a b c h1 h2.1, ?_⟩
  intro heq
  rw [heq] at h1
  exact h2.2 (F.le_antisymm b c h2.1 h1)

theorem lt_of_lt_of_le {a b c : K} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  refine ⟨F.le_trans a b c h1.1 h2, ?_⟩
  intro heq
  rw [← heq] at h2
  exact h1.2 (F.le_antisymm a b h1.1 h2)

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : 𝟎 ≺ a) (hb : 𝟎 ≼ b) : 𝟎 ≺ (a ⊞ b) := by
  have hle : a ≼ (a ⊞ b) := by
    have h := F.add_le_add_left 𝟎 b a hb
    rw [add_zero] at h
    exact h
  exact lt_of_lt_of_le ha hle

theorem mul_pos {a b : K} (ha : 𝟎 ≺ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ (a ⊠ b) := by
  refine ⟨F.mul_nonneg a b ha.1 hb.1, ?_⟩
  intro h0
  rcases mul_eq_zero h0.symm with h | h
  · exact ha.2 h.symm
  · exact hb.2 h.symm

theorem le_of_mul_le_mul_right {a b c : K} (h : (a ⊠ c) ≼ (b ⊠ c)) (hc : 𝟎 ≺ c) : a ≼ b := by
  have hne : c ≠ 𝟎 := Ne.symm hc.2
  have h1 := mul_le_mul_of_nonneg_right h (inv_pos hc).1
  change (a ⊠ c) ⊘ c ≼ (b ⊠ c) ⊘ c at h1
  rw [mul_div_cancel hne, mul_div_cancel hne] at h1
  exact h1

theorem le_of_sq_le_sq {a b : K} (hb : 𝟎 ≼ b) (h : sq a ≼ sq b) : a ≼ b := by
  rcases F.le_total a b with hab | hba
  · exact hab
  · have ha : 𝟎 ≼ a := F.le_trans 𝟎 b a hb hba
    have hdiff : (a ⊟ b) ⊠ (a ⊞ b) = sq a ⊟ sq b := by
      unfold sq
      rw [sub_mul, F.left_distrib, F.left_distrib, F.mul_comm b a]
      unfold sub
      rw [neg_add, F.add_assoc, ← F.add_assoc (a ⊠ b), add_right_neg, F.zero_add]
    have hle0 : (sq a ⊟ sq b) ≼ 𝟎 := by
      have := add_le_add_right h (⊖ sq b)
      rw [add_right_neg] at this
      exact this
    have hge0 : 𝟎 ≼ ((a ⊟ b) ⊠ (a ⊞ b)) := by
      have hab0 : 𝟎 ≼ (a ⊟ b) := sub_nonneg.mpr hba
      have hapb : 𝟎 ≼ (a ⊞ b) := by
        have := add_le_add ha hb
        rw [F.zero_add] at this
        exact this
      exact F.mul_nonneg _ _ hab0 hapb
    rw [hdiff] at hge0
    have heq0 : sq a ⊟ sq b = 𝟎 := F.le_antisymm _ _ hle0 hge0
    rw [← hdiff] at heq0
    rcases mul_eq_zero heq0 with h1 | h2
    · have := congrArg (fun t => t ⊞ b) h1
      rw [sub_add_cancel, F.zero_add] at this
      rw [this]; exact F.le_refl b
    · have ha0 : a = 𝟎 := by
        have hle : a ≼ 𝟎 := by
          have := add_le_add_right hb a
          rw [F.zero_add, F.add_comm b a, h2] at this
          exact this
        exact F.le_antisymm a 𝟎 hle ha
      rw [ha0]; exact hb

/-! ### Absolute value lemmas -/

theorem kabs_nonneg (a : K) : 𝟎 ≼ kabs a := by
  unfold kabs
  split
  · assumption
  · rename_i h
    rcases F.le_total 𝟎 a with h1 | h2
    · exact absurd h1 h
    · exact neg_nonneg h2

theorem le_kabs (a : K) : a ≼ kabs a := by
  unfold kabs
  split
  · exact F.le_refl a
  · rename_i h
    rcases F.le_total 𝟎 a with h1 | h2
    · exact absurd h1 h
    · exact F.le_trans a 𝟎 (⊖ a) h2 (neg_nonneg h2)

theorem neg_le_kabs (a : K) : (⊖ a) ≼ kabs a := by
  unfold kabs
  split
  · rename_i h
    exact F.le_trans (⊖ a) 𝟎 a (neg_nonpos h) h
  · exact F.le_refl (⊖ a)

theorem kabs_le_iff {a b : K} : kabs a ≼ b ↔ (a ≼ b ∧ (⊖ a) ≼ b) := by
  constructor
  · intro h
    exact ⟨F.le_trans _ _ _ (le_kabs a) h, F.le_trans _ _ _ (neg_le_kabs a) h⟩
  · intro ⟨h1, h2⟩
    unfold kabs
    split
    · exact h1
    · exact h2

theorem kabs_of_nonneg {a : K} (h : 𝟎 ≼ a) : kabs a = a := by
  unfold kabs
  split
  · rfl
  · contradiction

theorem kabs_of_nonpos {a : K} (h : a ≼ 𝟎) : kabs a = ⊖ a := by
  unfold kabs
  split
  · rename_i h2
    have h0 := F.le_antisymm 𝟎 a h2 h
    rw [← h0, neg_zero]
  · rfl

theorem kabs_zero : kabs (𝟎 : K) = 𝟎 := kabs_of_nonneg (F.le_refl 𝟎)

theorem kabs_neg (a : K) : kabs (⊖ a) = kabs a := by
  apply F.le_antisymm
  · rw [kabs_le_iff]
    exact ⟨neg_le_kabs a, by rw [neg_neg]; exact le_kabs a⟩
  · rw [kabs_le_iff]
    exact ⟨by have := neg_le_kabs (⊖ a); rw [neg_neg] at this; exact this, le_kabs (⊖ a)⟩

theorem kabs_add (a b : K) : kabs (a ⊞ b) ≼ (kabs a ⊞ kabs b) := by
  rw [kabs_le_iff]
  constructor
  · exact add_le_add (le_kabs a) (le_kabs b)
  · rw [neg_add]; exact add_le_add (neg_le_kabs a) (neg_le_kabs b)

theorem kabs_sub (a b : K) : kabs (a ⊟ b) ≼ (kabs a ⊞ kabs b) := by
  unfold sub
  have h := kabs_add a (⊖ b)
  rw [kabs_neg] at h
  exact h

theorem kabs_mul (a b : K) : kabs (a ⊠ b) = kabs a ⊠ kabs b := by
  rcases F.le_total 𝟎 a with ha | ha <;> rcases F.le_total 𝟎 b with hb | hb
  · rw [kabs_of_nonneg ha, kabs_of_nonneg hb, kabs_of_nonneg (F.mul_nonneg a b ha hb)]
  · rw [kabs_of_nonneg ha, kabs_of_nonpos hb, mul_neg]
    have h : (a ⊠ b) ≼ 𝟎 := by
      have := F.mul_nonneg a (⊖ b) ha (neg_nonneg hb)
      rw [mul_neg] at this
      have := neg_le_neg this
      rw [neg_neg, neg_zero] at this
      exact this
    rw [kabs_of_nonpos h]
  · rw [kabs_of_nonpos ha, kabs_of_nonneg hb, neg_mul]
    have h : (a ⊠ b) ≼ 𝟎 := by
      have := F.mul_nonneg (⊖ a) b (neg_nonneg ha) hb
      rw [neg_mul] at this
      have := neg_le_neg this
      rw [neg_neg, neg_zero] at this
      exact this
    rw [kabs_of_nonpos h]
  · rw [kabs_of_nonpos ha, kabs_of_nonpos hb, neg_mul_neg]
    have h : 𝟎 ≼ (a ⊠ b) := by
      rw [← neg_mul_neg]
      exact F.mul_nonneg (⊖ a) (⊖ b) (neg_nonneg ha) (neg_nonneg hb)
    rw [kabs_of_nonneg h]

theorem kabs_div (a b : K) : kabs (a ⊘ b) = kabs a ⊘ kabs b := by
  unfold div
  rw [kabs_mul]
  congr 1
  by_cases hb0 : b = 𝟎
  · rw [hb0, kabs_zero, F.inv_zero, kabs_zero]
  · rcases F.le_total 𝟎 b with hb | hb
    · rw [kabs_of_nonneg hb, kabs_of_nonneg (inv_nonneg hb)]
    · rw [kabs_of_nonpos hb]
      have hnb : 𝟎 ≺ (⊖ b) := ⟨neg_nonneg hb, fun h => hb0 (by
        have := congrArg F.neg h
        rw [neg_zero, neg_neg] at this; exact this.symm)⟩
      have hinv : OrderedField.inv (⊖ b) = ⊖ (OrderedField.inv b) := by
        have h1 : (⊖ b) ⊠ (⊖ OrderedField.inv b) = 𝟏 := by
          rw [neg_mul_neg, F.mul_inv_cancel b hb0]
        have h2 : (⊖ b) ⊠ OrderedField.inv (⊖ b) = 𝟏 :=
          F.mul_inv_cancel (⊖ b) (Ne.symm hnb.2)
        have h3 := congrArg (F.mul (OrderedField.inv (⊖ b))) (h1.trans h2.symm)
        rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel (Ne.symm hnb.2), F.one_mul, F.one_mul] at h3
        exact h3.symm
      rw [hinv, kabs_of_nonpos]
      have := inv_pos hnb
      rw [hinv] at this
      have := neg_le_neg this.1
      rw [neg_neg, neg_zero] at this
      exact this

theorem sq_kabs (a : K) : sq (kabs a) = sq a := by
  unfold sq; rw [← kabs_mul]; exact kabs_of_nonneg (sq_nonneg a)

theorem two_mul_le_sq_add_sq (a b : K) : (ofNat 2 ⊠ (a ⊠ b)) ≼ (sq a ⊞ sq b) := by
  have h : 𝟎 ≼ sq (a ⊟ b) := sq_nonneg (a ⊟ b)
  have hexp : sq (a ⊟ b) = (sq a ⊞ sq b) ⊟ (ofNat 2 ⊠ (a ⊠ b)) := by
    unfold sq
    rw [ofNat_two, sub_mul, mul_sub, mul_sub, F.mul_comm b a]
    rw [right_distrib, F.one_mul]
    unfold sub
    rw [neg_add, neg_add, neg_neg, F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc, F.add_comm (⊖ (a ⊠ b) ⊞ ⊖ (a ⊠ b)) (b ⊠ b)]
  rw [hexp] at h
  exact sub_nonneg.mp h

/-! ## Section 2: Finite Sums over Fin n -/

def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 𝟎
  | n + 1, f => finSum n (fun i => f i.castSucc) ⊞ f (Fin.last n)

theorem finSum_zero (n : Nat) : finSum n (fun _ => (𝟎 : K)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, add_zero]

theorem finSum_eq_zero {n : Nat} {f : Fin n → K} (h : ∀ i, f i = 𝟎) : finSum n f = 𝟎 := by
  have hc : finSum n f = finSum n (fun _ => (𝟎 : K)) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [finSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]
  rw [hc, finSum_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → K) :
    finSum m f = finSum n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  apply finSum_congr
  intro i; rfl

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i ⊞ g i) = finSum n f ⊞ finSum n g := by
  induction n with
  | zero => simp [finSum, F.zero_add]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc, F.add_comm (finSum k (fun i => g i.castSucc)) (f (Fin.last k)), F.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum n (fun i => ⊖ f i) = ⊖ finSum n f := by
  induction n with
  | zero => simp [finSum, neg_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i ⊟ g i) = finSum n f ⊟ finSum n g := by
  unfold sub
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => c ⊠ f i) = c ⊠ finSum n f := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), F.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => f i ⊠ c) = finSum n f ⊠ c := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), right_distrib]

theorem finSum_le {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≼ g i) :
    finSum n f ≼ finSum n g := by
  induction n with
  | zero => exact F.le_refl 𝟎
  | succ k ih =>
    simp only [finSum]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 𝟎 ≼ f i) :
    𝟎 ≼ finSum n f := by
  rw [← finSum_zero n]
  exact finSum_le h

theorem finSum_const (n : Nat) (c : K) : finSum n (fun _ => c) = ofNat n ⊠ c := by
  induction n with
  | zero => simp [finSum, ofNat, zero_mul]
  | succ k ih =>
    simp only [finSum, ofNat]
    rw [ih, right_distrib, F.one_mul]

theorem kabs_finSum_le {n : Nat} (f : Fin n → K) :
    kabs (finSum n f) ≼ finSum n (fun i => kabs (f i)) := by
  induction n with
  | zero => simp [finSum, kabs_zero]; exact F.le_refl 𝟎
  | succ k ih =>
    simp only [finSum]
    exact F.le_trans _ _ _ (kabs_add _ _) (add_le_add (ih _) (F.le_refl _))

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    rw [finSum_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_succ_first {n : Nat} (f : Fin (n + 1) → K) :
    finSum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ ⊞ finSum n (fun i => f i.succ) := by
  induction n with
  | zero =>
    simp only [finSum, F.zero_add, add_zero]
    rfl
  | succ k ih =>
    change finSum (k + 1) (fun i => f i.castSucc) ⊞ f (Fin.last (k + 1)) = _
    rw [ih (fun i => f i.castSucc), F.add_assoc]
    rfl

theorem finSum_single {n : Nat} (j : Fin n) (f : Fin n → K)
    (h : ∀ i, i ≠ j → f i = 𝟎) : finSum n f = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finSum]
    by_cases hj : j = Fin.last k
    · subst hj
      have hz : finSum k (fun i => f i.castSucc) = 𝟎 := by
        rw [← finSum_zero k]
        apply finSum_congr
        intro i
        apply h i.castSucc
        intro heq
        have := congrArg Fin.val heq
        exact Nat.ne_of_lt i.isLt this
      rw [hz, F.zero_add]
    · have hlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun heq =>
        hj (Fin.ext heq))
      have hlast : f (Fin.last k) = 𝟎 := h (Fin.last k) (Ne.symm hj)
      rw [hlast, add_zero]
      have hsub := ih ⟨j.val, hlt⟩ (fun i => f i.castSucc) (fun i hi => by
        apply h i.castSucc
        intro heq
        have hv : i.val = j.val := congrArg Fin.val heq
        exact hi (Fin.ext hv))
      exact hsub

theorem finSum_le_term {n : Nat} (j : Fin n) {f : Fin n → K} (h : ∀ i, 𝟎 ≼ f i) :
    f j ≼ finSum n f := by
  have h1 : f j = finSum n (fun i => if i = j then f i else 𝟎) := by
    rw [finSum_single j]
    · simp
    · intro i hi; simp [hi]
  rw [h1]
  apply finSum_le
  intro i
  split
  · exact F.le_refl _
  · exact h i

theorem finSum_split {n : Nat} (k : Nat) (hk : k ≤ n) (f : Fin n → K) :
    finSum n f =
      finSum k (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) ⊞
      finSum (n - k) (fun j => f ⟨k + j.val, by omega⟩) := by
  induction n with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp [finSum, F.zero_add]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · simp only [finSum]
      have hsub := ih hkm (fun i => f i.castSucc)
      rw [hsub, F.add_assoc]
      congr 1
      have hsucc : m + 1 - k = (m - k) + 1 := by omega
      rw [finSum_cast hsucc]
      simp only [finSum]
      congr 1
      apply congrArg f
      apply Fin.ext
      simp only [Fin.last]
      omega
    · have heq : k = m + 1 := by omega
      subst heq
      rw [finSum_cast (Nat.sub_self (m + 1))]
      simp only [finSum, add_zero]

theorem finSum_perm {n : Nat} (p pInv : Fin n → Fin n)
    (hl : ∀ i, pInv (p i) = i) (hr : ∀ i, p (pInv i) = i) (f : Fin n → K) :
    finSum n (fun i => f (p i)) = finSum n f := by
  have h1 : finSum n (fun i => f (p i)) =
      finSum n (fun i => finSum n (fun j => if p i = j then f j else 𝟎)) := by
    apply finSum_congr
    intro i
    symm
    have hs := finSum_single (p i) (fun j => if p i = j then f j else 𝟎) (fun j hj => by
      simp [Ne.symm hj])
    simpa using hs
  rw [h1, finSum_swap]
  apply finSum_congr
  intro j
  have hs := finSum_single (pInv j) (fun i => if p i = j then f j else 𝟎) (fun i hi => by
    have hne : p i ≠ j := fun heq => hi (by rw [← heq, hl])
    simp [hne])
  rw [hs, hr j]
  simp

theorem cauchy_schwarz_finSum {n : Nat} (u v : Fin n → K) :
    sq (finSum n (fun i => u i ⊠ v i)) ≼
    (finSum n (fun i => sq (u i)) ⊠ finSum n (fun i => sq (v i))) := by
  have hnonneg : 𝟎 ≼ finSum n (fun i => finSum n (fun j => sq ((u i ⊠ v j) ⊟ (u j ⊠ v i)))) :=
    finSum_nonneg (fun _ => finSum_nonneg (fun _ => sq_nonneg _))
  have hexp : ∀ i j, sq ((u i ⊠ v j) ⊟ (u j ⊠ v i)) =
      ((sq (u i) ⊠ sq (v j)) ⊞ (sq (u j) ⊠ sq (v i))) ⊟
      (ofNat 2 ⊠ ((u i ⊠ v i) ⊠ (u j ⊠ v j))) := by
    intro i j
    unfold sq
    rw [ofNat_two, sub_mul, mul_sub, mul_sub, right_distrib, F.one_mul]
    have h1 : (u i ⊠ v j) ⊠ (u i ⊠ v j) = (u i ⊠ u i) ⊠ (v j ⊠ v j) := by
      rw [F.mul_assoc, ← F.mul_assoc (v j) (u i), F.mul_comm (v j) (u i), F.mul_assoc (u i), ← F.mul_assoc]
    have h2 : (u j ⊠ v i) ⊠ (u j ⊠ v i) = (u j ⊠ u j) ⊠ (v i ⊠ v i) := by
      rw [F.mul_assoc, ← F.mul_assoc (v i) (u j), F.mul_comm (v i) (u j), F.mul_assoc (u j), ← F.mul_assoc]
    have h3 : (u i ⊠ v j) ⊠ (u j ⊠ v i) = (u i ⊠ v i) ⊠ (u j ⊠ v j) := by
      rw [F.mul_assoc, ← F.mul_assoc (v j) (u j), F.mul_comm (v j) (u j), F.mul_assoc (u j),
          F.mul_comm (v j) (v i), ← F.mul_assoc (u j), F.mul_comm (u j) (v i), F.mul_assoc (v i), ← F.mul_assoc]
    have h4 : (u j ⊠ v i) ⊠ (u i ⊠ v j) = (u i ⊠ v i) ⊠ (u j ⊠ v j) := by
      rw [F.mul_comm, h3]
    rw [h1, h2, h3, h4]
    unfold sub
    rw [neg_add, neg_add, neg_neg, F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc, F.add_comm (⊖ _ ⊞ ⊖ _) ((u j ⊠ u j) ⊠ (v i ⊠ v i))]
  have hsum : finSum n (fun i => finSum n (fun j => sq ((u i ⊠ v j) ⊟ (u j ⊠ v i)))) =
      (ofNat 2 ⊠ (finSum n (fun i => sq (u i)) ⊠ finSum n (fun j => sq (v j)))) ⊟
      (ofNat 2 ⊠ sq (finSum n (fun i => u i ⊠ v i))) := by
    have hstep1 : finSum n (fun i => finSum n (fun j => sq ((u i ⊠ v j) ⊟ (u j ⊠ v i)))) =
        finSum n (fun i => finSum n (fun j =>
          ((sq (u i) ⊠ sq (v j)) ⊞ (sq (u j) ⊠ sq (v i))) ⊟
          (ofNat 2 ⊠ ((u i ⊠ v i) ⊠ (u j ⊠ v j))))) :=
      finSum_congr (fun i => finSum_congr (fun j => hexp i j))
    rw [hstep1]
    have hsub1 : ∀ i, finSum n (fun j =>
          ((sq (u i) ⊠ sq (v j)) ⊞ (sq (u j) ⊠ sq (v i))) ⊟
          (ofNat 2 ⊠ ((u i ⊠ v i) ⊠ (u j ⊠ v j)))) =
        (finSum n (fun j => sq (u i) ⊠ sq (v j)) ⊞ finSum n (fun j => sq (u j) ⊠ sq (v i))) ⊟
        finSum n (fun j => ofNat 2 ⊠ ((u i ⊠ v i) ⊠ (u j ⊠ v j))) := by
      intro i
      rw [finSum_sub, finSum_add]
    rw [finSum_congr hsub1, finSum_sub, finSum_add]
    have hA : finSum n (fun i => finSum n (fun j => sq (u i) ⊠ sq (v j))) =
        finSum n (fun i => sq (u i)) ⊠ finSum n (fun j => sq (v j)) := by
      rw [finSum_congr (fun i => finSum_mul_left (sq (u i)) (fun j => sq (v j)))]
      rw [finSum_mul_right]
    have hB : finSum n (fun i => finSum n (fun j => sq (u j) ⊠ sq (v i))) =
        finSum n (fun i => sq (u i)) ⊠ finSum n (fun j => sq (v j)) := by
      rw [finSum_swap]
      rw [finSum_congr (fun j => finSum_mul_left (sq (u j)) (fun i => sq (v i)))]
      rw [finSum_mul_right]
    have hC : finSum n (fun i => finSum n (fun j => ofNat 2 ⊠ ((u i ⊠ v i) ⊠ (u j ⊠ v j)))) =
        ofNat 2 ⊠ sq (finSum n (fun i => u i ⊠ v i)) := by
      rw [finSum_congr (fun i => finSum_mul_left (ofNat 2) _), finSum_mul_left]
      congr 1
      rw [finSum_congr (fun i => finSum_mul_left (u i ⊠ v i) (fun j => u j ⊠ v j))]
      rw [finSum_mul_right]; rfl
    rw [hA, hB, hC]
    rw [ofNat_two, right_distrib, F.one_mul]
    rw [right_distrib, F.one_mul]
  rw [hsum] at hnonneg
  have h2le := sub_nonneg.mp hnonneg
  have h2pos : (𝟎 : K) ≺ ofNat 2 := by
    rw [ofNat_two]
    exact add_pos_of_pos_of_nonneg zero_lt_one zero_le_one
  rw [F.mul_comm (ofNat 2), F.mul_comm (ofNat 2)] at h2le
  exact le_of_mul_le_mul_right h2le h2pos

/-! ## Section 3: Vectors, Matrices, Norms, Kernel Lemma, and SDD Schur Complements -/

abbrev Vec (K : Type) (n : Nat) := Fin n → K
abbrev Mat (K : Type) (m n : Nat) := Fin m → Fin n → K

def vecZero (n : Nat) : Vec K n := fun _ => 𝟎
def vecAdd {n : Nat} (x y : Vec K n) : Vec K n := fun i => x i ⊞ y i
def vecSub {n : Nat} (x y : Vec K n) : Vec K n := fun i => x i ⊟ y i
def vecScale {n : Nat} (c : K) (x : Vec K n) : Vec K n := fun i => c ⊠ x i

def dot {n : Nat} (x y : Vec K n) : K := finSum n (fun i => x i ⊠ y i)
def normSq {n : Nat} (x : Vec K n) : K := finSum n (fun i => sq (x i))

def transpose {m n : Nat} (A : Mat K m n) : Mat K n m := fun j i => A i j
def matVec {m n : Nat} (A : Mat K m n) (x : Vec K n) : Vec K m :=
  fun i => finSum n (fun j => A i j ⊠ x j)
def matMul {m p n : Nat} (A : Mat K m p) (B : Mat K p n) : Mat K m n :=
  fun i j => finSum p (fun t => A i t ⊠ B t j)
def matSub {m n : Nat} (A B : Mat K m n) : Mat K m n := fun i j => A i j ⊟ B i j
def matId (n : Nat) : Mat K n n := fun i j => if i = j then 𝟏 else 𝟎
def frobNormSq {m n : Nat} (A : Mat K m n) : K :=
  finSum m (fun i => finSum n (fun j => sq (A i j)))
def gram {m n : Nat} (A : Mat K m n) : Mat K n n := matMul (transpose A) A

def IsOrtho {m : Nat} (Q : Mat K m m) : Prop :=
  matMul (transpose Q) Q = matId m ∧ matMul Q (transpose Q) = matId m

theorem normSq_nonneg {n : Nat} (x : Vec K n) : 𝟎 ≼ normSq x :=
  finSum_nonneg (fun _ => sq_nonneg _)

theorem normSq_pos_of_exists_ne_zero {n : Nat} (x : Vec K n)
    (h : ∃ j : Fin n, x j ≠ 𝟎) : 𝟎 ≺ normSq x := by
  rcases h with ⟨j, hj⟩
  have hsq : 𝟎 ≺ sq (x j) := by
    refine ⟨sq_nonneg (x j), ?_⟩
    intro h0
    rcases mul_eq_zero h0.symm with h1 | h1 <;> exact hj h1
  have hle : sq (x j) ≼ normSq x := finSum_le_term j (fun _ => sq_nonneg _)
  exact lt_of_lt_of_le hsq hle

theorem dot_comm {n : Nat} (x y : Vec K n) : dot x y = dot y x := by
  unfold dot
  exact finSum_congr (fun i => F.mul_comm (x i) (y i))

theorem dot_self {n : Nat} (x : Vec K n) : dot x x = normSq x := rfl

theorem cauchy_schwarz_dot {n : Nat} (x y : Vec K n) :
    sq (dot x y) ≼ (normSq x ⊠ normSq y) :=
  cauchy_schwarz_finSum x y

theorem normSq_vecSub {n : Nat} (p q : Vec K n) :
    normSq (vecSub p q) = (normSq p ⊞ normSq q) ⊟ (ofNat 2 ⊠ dot p q) := by
  unfold normSq vecSub dot
  have hterm : ∀ i, sq (p i ⊟ q i) = (sq (p i) ⊞ sq (q i)) ⊟ (ofNat 2 ⊠ (p i ⊠ q i)) := by
    intro i
    unfold sq
    rw [ofNat_two, sub_mul, mul_sub, mul_sub, F.mul_comm (q i) (p i), right_distrib, F.one_mul]
    unfold sub
    rw [neg_add, neg_add, neg_neg, F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc, F.add_comm (⊖ (p i ⊠ q i) ⊞ ⊖ (p i ⊠ q i)) (q i ⊠ q i)]
  rw [finSum_congr hterm, finSum_sub, finSum_add, finSum_mul_left]

/-- Division-free, square-root-free weighted triangle inequality for squared norms. -/
theorem normSq_vecSub_le_weighted {n : Nat} (p q : Vec K n) (c1 c2 P Q : K)
    (hc1 : 𝟎 ≼ c1) (hc2 : 𝟎 ≼ c2) (hP : 𝟎 ≼ P) (hQ : 𝟎 ≼ Q)
    (hp : normSq p ≼ (c1 ⊠ P)) (hq : normSq q ≼ (c2 ⊠ Q)) :
    normSq (vecSub p q) ≼ ((c1 ⊞ c2) ⊠ (P ⊞ Q)) := by
  rw [normSq_vecSub]
  have hRHS : (c1 ⊞ c2) ⊠ (P ⊞ Q) = ((c1 ⊠ P) ⊞ (c2 ⊠ Q)) ⊞ ((c1 ⊠ Q) ⊞ (c2 ⊠ P)) := by
    rw [right_distrib, F.left_distrib, F.left_distrib]
    rw [F.add_assoc (c1 ⊠ P), F.add_assoc (c1 ⊠ P)]
    congr 1
    rw [F.add_comm (c2 ⊠ Q) ((c1 ⊠ Q) ⊞ (c2 ⊠ P)), ← F.add_assoc (c1 ⊠ Q)]
  rw [hRHS]
  have hcross : (⊖ (ofNat 2 ⊠ dot p q)) ≼ ((c1 ⊠ Q) ⊞ (c2 ⊠ P)) := by
    have hsum_nn : 𝟎 ≼ ((c1 ⊠ Q) ⊞ (c2 ⊠ P)) := by
      have := add_le_add (F.mul_nonneg c1 Q hc1 hQ) (F.mul_nonneg c2 P hc2 hP)
      rw [F.zero_add] at this; exact this
    apply le_of_sq_le_sq hsum_nn
    have hsq_lhs : sq (⊖ (ofNat 2 ⊠ dot p q)) = sq (ofNat 2) ⊠ sq (dot p q) := by
      unfold sq
      rw [neg_mul_neg, F.mul_assoc, ← F.mul_assoc (dot p q) (ofNat 2), F.mul_comm (dot p q) (ofNat 2),
          F.mul_assoc (ofNat 2), ← F.mul_assoc]
    rw [hsq_lhs]
    have hcs := cauchy_schwarz_dot p q
    have hprod : (normSq p ⊠ normSq q) ≼ ((c1 ⊠ Q) ⊠ (c2 ⊠ P)) := by
      have h1 := mul_le_mul hp hq (normSq_nonneg q) (F.mul_nonneg c1 P hc1 hP)
      have heq : (c1 ⊠ P) ⊠ (c2 ⊠ Q) = (c1 ⊠ Q) ⊠ (c2 ⊠ P) := by
        rw [F.mul_assoc, ← F.mul_assoc P c2, F.mul_comm P c2, F.mul_assoc c2,
            F.mul_comm P Q, ← F.mul_assoc c2, F.mul_comm c2 Q, F.mul_assoc Q, ← F.mul_assoc]
      rw [heq] at h1
      exact h1
    have hstep1 : (sq (ofNat 2) ⊠ sq (dot p q)) ≼ (sq (ofNat 2) ⊠ ((c1 ⊠ Q) ⊠ (c2 ⊠ P))) :=
      mul_le_mul_of_nonneg_left (F.le_trans _ _ _ hcs hprod) (sq_nonneg _)
    have hstep2 : (sq (ofNat 2) ⊠ ((c1 ⊠ Q) ⊠ (c2 ⊠ P))) ≼ sq ((c1 ⊠ Q) ⊞ (c2 ⊠ P)) := by
      let a : K := c1 ⊠ Q
      let b : K := c2 ⊠ P
      have hsq_ab : sq (a ⊞ b) = (sq a ⊞ sq b) ⊞ (ofNat 2 ⊠ (a ⊠ b)) := by
        unfold sq
        rw [ofNat_two, right_distrib, F.left_distrib, F.left_distrib, F.mul_comm b a]
        rw [right_distrib, F.one_mul, F.add_assoc, F.add_assoc (a ⊠ a)]
        congr 1
        rw [F.add_comm (b ⊠ b) ((a ⊠ b) ⊞ (a ⊠ b)), ← F.add_assoc (a ⊠ b)]
      change (sq (ofNat 2) ⊠ (a ⊠ b)) ≼ sq (a ⊞ b)
      rw [hsq_ab]
      have h2ab := two_mul_le_sq_add_sq a b
      have hsum2 := add_le_add h2ab (F.le_refl (ofNat 2 ⊠ (a ⊠ b)))
      have heq4 : sq (ofNat 2) ⊠ (a ⊠ b) = (ofNat 2 ⊠ (a ⊠ b)) ⊞ (ofNat 2 ⊠ (a ⊠ b)) := by
        calc sq (ofNat 2) ⊠ (a ⊠ b)
            = ((𝟏 ⊞ 𝟏) ⊠ ofNat 2) ⊠ (a ⊠ b) := by unfold sq; rw [← ofNat_two]
          _ = (ofNat 2 ⊞ ofNat 2) ⊠ (a ⊠ b) := by rw [right_distrib, F.one_mul]
          _ = (ofNat 2 ⊠ (a ⊠ b)) ⊞ (ofNat 2 ⊠ (a ⊠ b)) := right_distrib _ _ _
      rw [heq4]
      exact hsum2
    exact F.le_trans _ _ _ hstep1 hstep2
  unfold sub
  exact add_le_add (add_le_add hp hq) hcross

theorem matMul_assoc {m p q n : Nat} (A : Mat K m p) (B : Mat K p q) (C : Mat K q n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have h1 : finSum q (fun s => finSum p (fun t => A i t ⊠ B t s) ⊠ C s j) =
      finSum q (fun s => finSum p (fun t => (A i t ⊠ B t s) ⊠ C s j)) :=
    finSum_congr (fun s => (finSum_mul_right _ _).symm)
  rw [h1, finSum_swap]
  apply finSum_congr
  intro t
  rw [← finSum_mul_left]
  exact finSum_congr (fun s => F.mul_assoc _ _ _)

theorem matVec_matMul {m p n : Nat} (A : Mat K m p) (B : Mat K p n) (x : Vec K n) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  unfold matVec matMul
  have h1 : finSum n (fun j => finSum p (fun t => A i t ⊠ B t j) ⊠ x j) =
      finSum n (fun j => finSum p (fun t => (A i t ⊠ B t j) ⊠ x j)) :=
    finSum_congr (fun j => (finSum_mul_right _ _).symm)
  rw [h1, finSum_swap]
  apply finSum_congr
  intro t
  rw [← finSum_mul_left]
  exact finSum_congr (fun j => F.mul_assoc _ _ _)

theorem matVec_id {n : Nat} (x : Vec K n) : matVec (matId n) x = x := by
  funext i
  unfold matVec matId
  have hs := finSum_single i (fun j => (if i = j then 𝟏 else 𝟎) ⊠ x j) (fun j hj => by
    simp [Ne.symm hj, zero_mul])
  rw [hs]; simp [F.one_mul]

theorem dot_matVec {m n : Nat} (A : Mat K m n) (x : Vec K n) (y : Vec K m) :
    dot y (matVec A x) = dot (matVec (transpose A) y) x := by
  unfold dot matVec transpose
  have h1 : finSum m (fun i => y i ⊠ finSum n (fun j => A i j ⊠ x j)) =
      finSum m (fun i => finSum n (fun j => y i ⊠ (A i j ⊠ x j))) :=
    finSum_congr (fun i => (finSum_mul_left _ _).symm)
  rw [h1, finSum_swap]
  apply finSum_congr
  intro j
  rw [← finSum_mul_right]
  apply finSum_congr
  intro i
  rw [← F.mul_assoc, F.mul_comm (y i) (A i j)]

theorem normSq_ortho {m : Nat} {Q : Mat K m m} (hQ : IsOrtho Q) (x : Vec K m) :
    normSq (matVec Q x) = normSq x := by
  rw [← dot_self, dot_matVec, ← matVec_matMul, hQ.1, matVec_id, dot_self]

theorem normSq_matVec_le_frob {m n : Nat} (A : Mat K m n) (x : Vec K n) :
    normSq (matVec A x) ≼ (frobNormSq A ⊠ normSq x) := by
  unfold normSq matVec frobNormSq
  rw [← finSum_mul_right]
  apply finSum_le
  intro i
  exact cauchy_schwarz_finSum (fun j => A i j) x

theorem frobNormSq_transpose {m n : Nat} (A : Mat K m n) :
    frobNormSq (transpose A) = frobNormSq A := by
  unfold frobNormSq transpose
  exact finSum_swap _

theorem frobNormSq_eq_sum_col_normSq {m n : Nat} (A : Mat K m n) :
    frobNormSq A = finSum n (fun j => normSq (fun i => A i j)) := by
  unfold frobNormSq normSq
  exact finSum_swap _

theorem frobNormSq_ortho_left {m n : Nat} {Q : Mat K m m} (hQ : IsOrtho Q) (A : Mat K m n) :
    frobNormSq (matMul Q A) = frobNormSq A := by
  rw [frobNormSq_eq_sum_col_normSq, frobNormSq_eq_sum_col_normSq]
  apply finSum_congr
  intro j
  have hcol : (fun i => matMul Q A i j) = matVec Q (fun t => A t j) := rfl
  rw [hcol, normSq_ortho hQ]

theorem frobNormSq_ortho_right {m n : Nat} (A : Mat K m n) {V : Mat K n n} (hV : IsOrtho V) :
    frobNormSq (matMul A V) = frobNormSq A := by
  rw [← frobNormSq_transpose (matMul A V)]
  have htr : transpose (matMul A V) = matMul (transpose V) (transpose A) := by
    funext j i
    unfold transpose matMul
    exact finSum_congr (fun t => F.mul_comm _ _)
  rw [htr]
  have hVt : IsOrtho (transpose V) := ⟨hV.2, hV.1⟩
  rw [frobNormSq_ortho_left hVt, frobNormSq_transpose]

/-! ### Kernel of a Short-Fat Matrix (p < q) via Gaussian Elimination -/

/-- Every p × q matrix over an ordered field with p < q has a nonzero vector in its kernel. -/
theorem exists_nonzero_ker_of_lt :
    ∀ {p q : Nat}, p < q → ∀ (M : Mat K p q),
      ∃ x : Vec K q, (∃ j : Fin q, x j ≠ 𝟎) ∧ matVec M x = vecZero p
  | 0, q, hlt, _ => by
    refine ⟨fun j => if j.val = 0 then 𝟏 else 𝟎, ?_, ?_⟩
    · refine ⟨⟨0, hlt⟩, ?_⟩
      simp [Ne.symm F.zero_ne_one]
    · funext i; exact Fin.elim0 i
  | p + 1, q, hlt, M => by
    by_cases hrow0 : ∀ j : Fin q, M ⟨0, Nat.zero_lt_succ p⟩ j = 𝟎
    · -- Row 0 is identically zero; recurse on rows 1..p
      have hlt' : p < q := Nat.lt_of_succ_lt hlt
      let M' : Mat K p q := fun i j => M i.succ j
      rcases exists_nonzero_ker_of_lt hlt' M' with ⟨x, hxne, hxker⟩
      refine ⟨x, hxne, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero =>
        unfold matVec vecZero
        rw [← finSum_zero q]
        apply finSum_congr
        intro j
        change M ⟨0, Nat.zero_lt_succ p⟩ j ⊠ x j = 𝟎
        rw [hrow0 j, zero_mul]
      | succ i' =>
        have hi := congrFun hxker i'
        exact hi
    · -- Some entry M 0 j0 ≠ 0; eliminate column j0 from rows 1..p
      have hex : ∃ j0 : Fin q, M ⟨0, Nat.zero_lt_succ p⟩ j0 ≠ 𝟎 :=
        Classical.byContradiction fun hnot => hrow0 fun j =>
          Classical.byContradiction fun hne => hnot ⟨j, hne⟩
      rcases hex with ⟨j0, hj0⟩
      -- q ≥ 2 since p + 1 < q implies q ≥ 2 (if p = 0, q ≥ 2; if p ≥ 1, q ≥ 3)
      have hq_ge : 1 ≤ q := by omega
      -- Embed Fin (q - 1) → Fin q skipping j0
      let skip : Fin (q - 1) → Fin q := fun t =>
        if h : t.val < j0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
      have hskip_ne : ∀ t : Fin (q - 1), skip t ≠ j0 := by
        intro t heq
        have hv := congrArg Fin.val heq
        dsimp only [skip] at hv
        split at hv <;> simp only [] at hv <;> omega
      have hskip_inj : ∀ t1 t2 : Fin (q - 1), skip t1 = skip t2 → t1 = t2 := by
        intro t1 t2 heq
        have hv := congrArg Fin.val heq
        dsimp only [skip] at hv
        split at hv <;> split at hv <;> simp only [] at hv <;> exact Fin.ext (by omega)
      -- Reduced p × (q - 1) matrix
      let piv := M ⟨0, Nat.zero_lt_succ p⟩ j0
      let M' : Mat K p (q - 1) := fun i t =>
        M i.succ (skip t) ⊟ (M i.succ j0 ⊠ (M ⟨0, Nat.zero_lt_succ p⟩ (skip t) ⊘ piv))
      have hlt' : p < q - 1 := by omega
      rcases exists_nonzero_ker_of_lt hlt' M' with ⟨y, hyne, hyker⟩
      -- Construct x : Vec K q with x (skip t) = y t and x j0 = - (∑_t M 0 (skip t) * y t) / piv
      let xj0 : K := ⊖ (finSum (q - 1) (fun t => M ⟨0, Nat.zero_lt_succ p⟩ (skip t) ⊠ y t) ⊘ piv)
      let x : Vec K q := fun j =>
        if h1 : j.val < j0.val then y ⟨j.val, by omega⟩
        else if h2 : j.val = j0.val then xj0
        else y ⟨j.val - 1, by omega⟩
      have hx_skip : ∀ t : Fin (q - 1), x (skip t) = y t := by
        intro t
        dsimp only [x, skip]
        split
        · rfl
        · rename_i hge_t
          have h1 : ¬ (t.val + 1 < j0.val) := by omega
          have h2 : ¬ (t.val + 1 = j0.val) := by omega
          simp only [h1, h2, ↓reduceDIte]
          rfl
      have hx_j0 : x j0 = xj0 := by
        dsimp only [x]
        have h1 : ¬ (j0.val < j0.val) := Nat.lt_irrefl _
        simp only [h1, ↓reduceDIte]
      -- Helper: sum over Fin q splits into term at j0 plus sum over skip t
      have hsplit_sum : ∀ (f : Fin q → K),
          finSum q f = f j0 ⊞ finSum (q - 1) (fun t => f (skip t)) := by
        intro f
        have hsum_eq : finSum q f =
            finSum q (fun j => if j = j0 then f j0 else 𝟎) ⊞
            finSum q (fun j => if j = j0 then 𝟎 else f j) := by
          rw [← finSum_add]
          apply finSum_congr
          intro j
          split
          · rename_i heq; subst heq; rw [add_zero]
          · rw [F.zero_add]
        rw [hsum_eq]
        congr 1
        · rw [finSum_single j0]
          · simp
          · intro j hj; simp [hj]
        · -- Bijection between {j ≠ j0} and Fin (q - 1) via skip
          have h1 : finSum (q - 1) (fun t => f (skip t)) =
              finSum (q - 1) (fun t => finSum q (fun j => if skip t = j then f j else 𝟎)) := by
            apply finSum_congr
            intro t
            symm
            have hs := finSum_single (skip t) (fun j => if skip t = j then f j else 𝟎)
              (fun j hj => by simp [Ne.symm hj])
            simpa using hs
          rw [h1, finSum_swap]
          apply finSum_congr
          intro j
          by_cases hjj : j = j0
          · subst hjj
            simp only [↓reduceIte]
            symm
            have hz : finSum (q - 1) (fun t => if skip t = j then f j else 𝟎) =
                finSum (q - 1) (fun _ => (𝟎 : K)) :=
              finSum_congr (fun t => by simp [hskip_ne t])
            rw [hz, finSum_zero]
          · simp only [hjj, ↓reduceIte]
            let t0 : Fin (q - 1) :=
              if hlt_j : j.val < j0.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩
            have ht0 : skip t0 = j := by
              dsimp only [skip, t0]
              have hne_val : j.val ≠ j0.val := fun h => hjj (Fin.ext h)
              split
              · rfl
              · rename_i hge_j
                have hnot : ¬ (j.val - 1 < j0.val) := by omega
                simp only [hnot, ↓reduceDIte]
                apply Fin.ext
                simp only []
                omega
            symm
            have hs := finSum_single t0 (fun t => if skip t = j then f j else 𝟎) (fun t ht => by
              have hne : skip t ≠ j := fun heq => ht (hskip_inj t t0 (heq.trans ht0.symm))
              simp [hne])
            rw [hs, ht0]; simp
      refine ⟨x, ?_, ?_⟩
      · rcases hyne with ⟨t0, ht0⟩
        exact ⟨skip t0, by rw [hx_skip t0]; exact ht0⟩
      · funext i
        cases i using Fin.cases with
        | zero =>
          unfold matVec vecZero
          rw [hsplit_sum]
          rw [hx_j0]
          change M ⟨0, Nat.zero_lt_succ p⟩ j0 ⊠ xj0 ⊞
            finSum (q - 1) (fun t => M ⟨0, Nat.zero_lt_succ p⟩ (skip t) ⊠ x (skip t)) = 𝟎
          have hrest : finSum (q - 1) (fun t => M ⟨0, Nat.zero_lt_succ p⟩ (skip t) ⊠ x (skip t)) =
              finSum (q - 1) (fun t => M ⟨0, Nat.zero_lt_succ p⟩ (skip t) ⊠ y t) :=
            finSum_congr (fun t => by rw [hx_skip t])
          rw [hrest]
          dsimp only [xj0]
          rw [mul_neg, F.mul_comm piv, div_mul_cancel hj0, F.add_left_neg]
        | succ i' =>
          unfold matVec vecZero
          rw [hsplit_sum, hx_j0]
          have hrest : finSum (q - 1) (fun t => M i'.succ (skip t) ⊠ x (skip t)) =
              finSum (q - 1) (fun t => M i'.succ (skip t) ⊠ y t) :=
            finSum_congr (fun t => by rw [hx_skip t])
          rw [hrest]
          have hyi : finSum (q - 1) (fun t => M' i' t ⊠ y t) = 𝟎 := congrFun hyker i'
          have hM' : finSum (q - 1) (fun t => M' i' t ⊠ y t) =
              finSum (q - 1) (fun t => M i'.succ (skip t) ⊠ y t) ⊟
              (M i'.succ j0 ⊠ (finSum (q - 1) (fun t => M ⟨0, Nat.zero_lt_succ p⟩ (skip t) ⊠ y t) ⊘ piv)) := by
            have h1 : ∀ t, M' i' t ⊠ y t =
                (M i'.succ (skip t) ⊠ y t) ⊟
                ((M i'.succ j0 ⊠ OrderedField.inv piv) ⊠ (M ⟨0, Nat.zero_lt_succ p⟩ (skip t) ⊠ y t)) := by
              intro t
              dsimp only [M']
              rw [sub_mul]
              congr 1
              unfold div
              rw [F.mul_assoc, F.mul_assoc, F.mul_assoc]
              congr 1
              rw [← F.mul_assoc (M ⟨0, Nat.zero_lt_succ p⟩ (skip t)), F.mul_comm (M ⟨0, Nat.zero_lt_succ p⟩ (skip t)) (OrderedField.inv piv),
                  F.mul_assoc]
            rw [finSum_congr h1, finSum_sub, finSum_mul_left]
            congr 1
            unfold div
            rw [F.mul_assoc, F.mul_comm (OrderedField.inv piv), ← F.mul_assoc]
          rw [hM'] at hyi
          dsimp only [xj0]
          rw [mul_neg, F.add_comm]
          exact hyi

/-! ### Symmetric Diagonally Dominant (SDD) Matrices and Schur Complement Preservation -/

def IsSDD {n : Nat} (G : Mat K n n) : Prop :=
  (∀ i j, G i j = G j i) ∧
  (∀ i : Fin n, finSum n (fun j => if j = i then 𝟎 else kabs (G i j)) ≼ G i i)

theorem sdd_diag_nonneg {n : Nat} {G : Mat K n n} (hG : IsSDD G) (i : Fin n) :
    𝟎 ≼ G i i :=
  F.le_trans _ _ _ (finSum_nonneg (fun j => by
    split
    · exact F.le_refl 𝟎
    · exact kabs_nonneg _)) (hG.2 i)

theorem sdd_perm {n : Nat} {G : Mat K n n} (hG : IsSDD G)
    (p pInv : Fin n → Fin n) (hl : ∀ i, pInv (p i) = i) (hr : ∀ i, p (pInv i) = i) :
    IsSDD (fun i j => G (p i) (p j)) := by
  refine ⟨fun i j => hG.1 (p i) (p j), fun i => ?_⟩
  have hsum : finSum n (fun j => if j = i then 𝟎 else kabs (G (p i) (p j))) =
      finSum n (fun j => if p j = p i then 𝟎 else kabs (G (p i) (p j))) := by
    apply finSum_congr
    intro j
    have hiff : j = i ↔ p j = p i := ⟨fun h => by rw [h], fun h => by
      have := congrArg pInv h; rw [hl, hl] at this; exact this⟩
    by_cases hj : j = i
    · simp [hj]
    · have hpne : p j ≠ p i := fun h => hj (hiff.mpr h)
      simp [hj, hpne]
  rw [hsum]
  rw [finSum_perm p pInv hl hr (fun k => if k = p i then 𝟎 else kabs (G (p i) k))]
  exact hG.2 (p i)

/-- The Schur complement of an SDD matrix with positive (0,0) pivot is SDD. -/
theorem sdd_schur_complement {n : Nat} {G : Mat K (n + 1) (n + 1)}
    (hG : IsSDD G) (hpiv : 𝟎 ≺ G ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩) :
    IsSDD (fun i j : Fin n =>
      G i.succ j.succ ⊟ (G i.succ ⟨0, Nat.zero_lt_succ n⟩ ⊠ G ⟨0, Nat.zero_lt_succ n⟩ j.succ ⊘
        G ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩)) := by
  let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let g00 := G z0 z0
  have hg00_ne : g00 ≠ 𝟎 := Ne.symm hpiv.2
  constructor
  · intro i j
    dsimp only
    rw [hG.1 i.succ j.succ, hG.1 i.succ z0, hG.1 z0 j.succ, F.mul_comm (G z0 i.succ) (G j.succ z0)]
  · intro i
    -- Step 1: triangle inequality on each off-diagonal term
    have htri : finSum n (fun j => if j = i then 𝟎 else
          kabs (G i.succ j.succ ⊟ (G i.succ z0 ⊠ G z0 j.succ ⊘ g00))) ≼
        (finSum n (fun j => if j = i then 𝟎 else kabs (G i.succ j.succ)) ⊞
         ((kabs (G i.succ z0) ⊘ g00) ⊠
          finSum n (fun j => if j = i then 𝟎 else kabs (G z0 j.succ)))) := by
      rw [← finSum_mul_left, ← finSum_add]
      apply finSum_le
      intro j
      by_cases hji : j = i
      · simp [hji, mul_zero, add_zero]; exact F.le_refl 𝟎
      · simp only [hji, ↓reduceIte]
        have h1 := kabs_sub (G i.succ j.succ) (G i.succ z0 ⊠ G z0 j.succ ⊘ g00)
        rw [kabs_div, kabs_mul, kabs_of_nonneg hpiv.1] at h1
        have heq : (kabs (G i.succ z0) ⊠ kabs (G z0 j.succ)) ⊘ g00 =
            (kabs (G i.succ z0) ⊘ g00) ⊠ kabs (G z0 j.succ) := by
          unfold div
          rw [F.mul_assoc, F.mul_comm (kabs (G z0 j.succ)), ← F.mul_assoc]
        rw [heq] at h1
        exact h1
    -- Step 2: bound row i.succ off-diagonal sum by G i.succ i.succ - |G i.succ z0|
    have hrow_i : finSum n (fun j => if j = i then 𝟎 else kabs (G i.succ j.succ)) ≼
        (G i.succ i.succ ⊟ kabs (G i.succ z0)) := by
      have hi := hG.2 i.succ
      rw [finSum_succ_first] at hi
      have hne0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ i.succ :=
        fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h).symm
      simp only [hne0, ↓reduceIte] at hi
      have hrest : finSum n (fun j => if j.succ = i.succ then 𝟎 else kabs (G i.succ j.succ)) =
          finSum n (fun j => if j = i then 𝟎 else kabs (G i.succ j.succ)) := by
        apply finSum_congr
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · have hsne : j.succ ≠ i.succ := fun h => hji (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
          simp [hji, hsne]
      rw [hrest] at hi
      have h2 := add_le_add_right hi (⊖ kabs (G i.succ z0))
      rw [F.add_comm (kabs (G i.succ z0)), F.add_assoc, add_right_neg, add_zero] at h2
      exact h2
    -- Step 3: bound row z0 off-diagonal sum (excluding i.succ) by g00 - |G z0 i.succ|
    have hrow_0 : finSum n (fun j => if j = i then 𝟎 else kabs (G z0 j.succ)) ≼
        (g00 ⊟ kabs (G i.succ z0)) := by
      have h0 := hG.2 z0
      rw [finSum_succ_first] at h0
      have h0eq : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = z0 := rfl
      simp only [h0eq, ↓reduceIte, F.zero_add] at h0
      have hne_s : ∀ j : Fin n, j.succ ≠ z0 := fun j h => Nat.succ_ne_zero j.val (congrArg Fin.val h)
      have h0' : finSum n (fun j => kabs (G z0 j.succ)) ≼ g00 := by
        have heq : finSum n (fun j => if j.succ = z0 then 𝟎 else kabs (G z0 j.succ)) =
            finSum n (fun j => kabs (G z0 j.succ)) :=
          finSum_congr (fun j => by simp [hne_s j])
        rw [← heq]; exact h0
      have hsplit_i : finSum n (fun j => kabs (G z0 j.succ)) =
          kabs (G i.succ z0) ⊞ finSum n (fun j => if j = i then 𝟎 else kabs (G z0 j.succ)) := by
        have h1 : kabs (G i.succ z0) = finSum n (fun j => if j = i then kabs (G z0 j.succ) else 𝟎) := by
          rw [finSum_single i]
          · simp [hG.1 i.succ z0]
          · intro j hj; simp [hj]
        rw [h1, ← finSum_add]
        apply finSum_congr
        intro j
        by_cases hji : j = i
        · simp [hji, add_zero]
        · simp [hji, F.zero_add]
      rw [hsplit_i] at h0'
      have h2 := add_le_add_right h0' (⊖ kabs (G i.succ z0))
      rw [F.add_comm (kabs (G i.succ z0)), F.add_assoc, add_right_neg, add_zero] at h2
      exact h2
    -- Step 4: combine
    have hcomb : (finSum n (fun j => if j = i then 𝟎 else kabs (G i.succ j.succ)) ⊞
         ((kabs (G i.succ z0) ⊘ g00) ⊠
          finSum n (fun j => if j = i then 𝟎 else kabs (G z0 j.succ)))) ≼
        (G i.succ i.succ ⊟ (G i.succ z0 ⊠ G z0 i.succ ⊘ g00)) := by
      have hmul := mul_le_mul_of_nonneg_left hrow_0 (div_nonneg (kabs_nonneg (G i.succ z0)) hpiv.1)
      have hadd := add_le_add hrow_i hmul
      have hsimp : (G i.succ i.succ ⊟ kabs (G i.succ z0)) ⊞
          ((kabs (G i.succ z0) ⊘ g00) ⊠ (g00 ⊟ kabs (G i.succ z0))) =
          G i.succ i.succ ⊟ (G i.succ z0 ⊠ G z0 i.succ ⊘ g00) := by
        rw [mul_sub, div_mul_cancel hg00_ne]
        have hsq : (kabs (G i.succ z0) ⊘ g00) ⊠ kabs (G i.succ z0) =
            (G i.succ z0 ⊠ G z0 i.succ) ⊘ g00 := by
          unfold div
          rw [F.mul_assoc, F.mul_comm (OrderedField.inv g00), ← F.mul_assoc]
          have hk : kabs (G i.succ z0) ⊠ kabs (G i.succ z0) = G i.succ z0 ⊠ G z0 i.succ := by
            rw [hG.1 z0 i.succ]; exact sq_kabs (G i.succ z0)
          rw [hk]
        rw [hsq]
        unfold sub
        rw [F.add_assoc, ← F.add_assoc (⊖ kabs (G i.succ z0)), F.add_left_neg, F.zero_add]
      rw [hsimp] at hadd
      exact hadd
    exact F.le_trans _ _ _ htri hcomb

/-! ## Section 4: Standard Greedy CPQR and Exact SDD-Gram Bounds -/

/-- A k-step standard greedy Column-Pivoted QR (Businger-Golub) factorization of A ∈ K^{m × n}. -/
structure CPQR {m n : Nat} (A : Mat K m n) (k : Nat) (hk : k ≤ m) (hkn : k ≤ n) where
  perm : Fin n → Fin n
  permInv : Fin n → Fin n
  perm_left : ∀ j, permInv (perm j) = j
  perm_right : ∀ j, perm (permInv j) = j
  Q : Mat K m m
  Q_ortho : IsOrtho Q
  R : Mat K m n
  R_upper : ∀ (i : Fin m) (j : Fin n), j.val < k → j.val < i.val → R i j = 𝟎
  factor : (fun i j => A i (perm j)) = matMul Q R
  diag_nonneg : ∀ i : Fin k,
    𝟎 ≼ R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩
  pivot_cond : ∀ (i : Fin k) (j : Fin n), i.val ≤ j.val →
    finSum (m - i.val) (fun r => sq (R ⟨i.val + r.val, by omega⟩ j)) ≼
    sq (R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)

def cpqrR11 {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n} (C : CPQR A k hk hkn) :
    Mat K k k :=
  fun i j => C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩

def cpqrR12 {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n} (C : CPQR A k hk hkn) :
    Mat K k (n - k) :=
  fun i j => C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨k + j.val, by omega⟩

def cpqrR22 {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n} (C : CPQR A k hk hkn) :
    Mat K (m - k) (n - k) :=
  fun i j => C.R ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩

def cpqrDiag {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n} (C : CPQR A k hk hkn)
    (i : Fin k) : K :=
  C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩

def cpqrRk {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n} (C : CPQR A k hk hkn) :
    Mat K m n :=
  fun i j => if i.val < k then C.R i j else 𝟎

def cpqrRrem {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n} (C : CPQR A k hk hkn) :
    Mat K m n :=
  fun i j => if i.val < k then 𝟎 else C.R i j

/-- Rank-k column-space projection approximation A_k = Π_J A = Q R_k Πᵀ. -/
def cpqrApprox {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n} (C : CPQR A k hk hkn) :
    Mat K m n :=
  fun i j => matMul C.Q (cpqrRk C) i (C.permInv j)

/-- Residual matrix A - A_k = Q R_rem Πᵀ. -/
theorem cpqr_residual_eq {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) :
    matSub A (cpqrApprox C) = fun i j => matMul C.Q (cpqrRrem C) i (C.permInv j) := by
  funext i j
  unfold matSub cpqrApprox
  have hA : A i j = matMul C.Q C.R i (C.permInv j) := by
    have h1 := congrFun (congrFun C.factor i) (C.permInv j)
    rw [C.perm_right j] at h1
    exact h1
  rw [hA]
  unfold matMul cpqrRk cpqrRrem
  rw [← finSum_sub]
  apply finSum_congr
  intro t
  rw [← mul_sub]
  split
  · rw [sub_self]
  · rw [sub_zero]

theorem sq_div_mul_sq_le {a b r : K} (hb : 𝟎 ≺ b) (hle : sq r ≼ sq b) :
    (sq (a ⊘ b) ⊠ sq r) ≼ sq a := by
  have hbne : b ≠ 𝟎 := Ne.symm hb.2
  have hsqb_pos : 𝟎 ≺ sq b := mul_pos hb hb
  have hinv_sq : OrderedField.inv b ⊠ OrderedField.inv b = OrderedField.inv (sq b) := by
    have h1 : sq b ⊠ (OrderedField.inv b ⊠ OrderedField.inv b) = 𝟏 := by
      unfold sq
      rw [F.mul_assoc, ← F.mul_assoc b (OrderedField.inv b), F.mul_inv_cancel b hbne, F.one_mul, F.mul_inv_cancel b hbne]
    have h2 : sq b ⊠ OrderedField.inv (sq b) = 𝟏 := F.mul_inv_cancel (sq b) (Ne.symm hsqb_pos.2)
    have h3 := congrArg (F.mul (OrderedField.inv (sq b))) (h1.trans h2.symm)
    rw [← F.mul_assoc, inv_mul_cancel (Ne.symm hsqb_pos.2), F.one_mul,
        ← F.mul_assoc, inv_mul_cancel (Ne.symm hsqb_pos.2), F.one_mul] at h3
    exact h3
  have hdiv : sq (a ⊘ b) ⊠ sq r = sq a ⊠ (sq r ⊘ sq b) := by
    unfold sq div
    calc (a ⊠ OrderedField.inv b) ⊠ (a ⊠ OrderedField.inv b) ⊠ (r ⊠ r)
        = (a ⊠ (OrderedField.inv b ⊠ (a ⊠ OrderedField.inv b))) ⊠ (r ⊠ r) := by
            rw [F.mul_assoc a (OrderedField.inv b) (a ⊠ OrderedField.inv b)]
      _ = (a ⊠ ((OrderedField.inv b ⊠ a) ⊠ OrderedField.inv b)) ⊠ (r ⊠ r) := by
            rw [← F.mul_assoc (OrderedField.inv b) a (OrderedField.inv b)]
      _ = (a ⊠ ((a ⊠ OrderedField.inv b) ⊠ OrderedField.inv b)) ⊠ (r ⊠ r) := by
            rw [F.mul_comm (OrderedField.inv b) a]
      _ = (a ⊠ (a ⊠ (OrderedField.inv b ⊠ OrderedField.inv b))) ⊠ (r ⊠ r) := by
            rw [F.mul_assoc a (OrderedField.inv b) (OrderedField.inv b)]
      _ = ((a ⊠ a) ⊠ (OrderedField.inv b ⊠ OrderedField.inv b)) ⊠ (r ⊠ r) := by
            rw [← F.mul_assoc a a]
      _ = (a ⊠ a) ⊠ ((OrderedField.inv b ⊠ OrderedField.inv b) ⊠ (r ⊠ r)) := by
            rw [F.mul_assoc (a ⊠ a)]
      _ = (a ⊠ a) ⊠ ((r ⊠ r) ⊠ (OrderedField.inv b ⊠ OrderedField.inv b)) := by
            rw [F.mul_comm (OrderedField.inv b ⊠ OrderedField.inv b) (r ⊠ r)]
      _ = (a ⊠ a) ⊠ ((r ⊠ r) ⊠ OrderedField.inv (b ⊠ b)) := by
            rw [hinv_sq]; rfl
  rw [hdiv]
  have hratio : (sq r ⊘ sq b) ≼ 𝟏 := by
    rw [div_le_iff hsqb_pos, F.one_mul]
    exact hle
  have hmul := mul_le_mul_of_nonneg_left hratio (sq_nonneg a)
  rw [mul_one] at hmul
  exact hmul

/-- Monotonicity of CPQR diagonal pivots: r_{ii}^2 ≥ r_{jj}^2 for i ≤ j < k. -/
theorem cpqr_diag_sq_antitone {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (i j : Fin k) (hij : i.val ≤ j.val) :
    sq (cpqrDiag C j) ≼ sq (cpqrDiag C i) := by
  have hpiv := C.pivot_cond i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ hij
  have hterm : sq (cpqrDiag C j) ≼
      finSum (m - i.val) (fun r => sq (C.R ⟨i.val + r.val, by omega⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩)) := by
    have hr_lt : j.val - i.val < m - i.val := by omega
    have hle := finSum_le_term (⟨j.val - i.val, hr_lt⟩ : Fin (m - i.val))
      (fun r => sq_nonneg (C.R ⟨i.val + r.val, by omega⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩))
    have heq : C.R ⟨i.val + (j.val - i.val), by omega⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ = cpqrDiag C j := by
      unfold cpqrDiag
      congr 1
      apply Fin.ext
      simp only []
      omega
    rw [heq] at hle
    exact hle
  exact F.le_trans _ _ _ hterm hpiv

/-- Trailing Gram matrix after s steps of CPQR. -/
def trailGram {m n : Nat} (R : Mat K m n) (s : Nat) (hsm : s ≤ m) (hsn : s ≤ n) :
    Mat K (n - s) (n - s) :=
  fun a b => finSum (m - s) (fun r =>
    R ⟨s + r.val, by omega⟩ ⟨s + a.val, by omega⟩ ⊠ R ⟨s + r.val, by omega⟩ ⟨s + b.val, by omega⟩)

theorem cpqr_gram_R_eq {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) :
    gram C.R = fun i j => gram A (C.perm i) (C.perm j) := by
  have hQ : matMul (transpose (matMul C.Q C.R)) (matMul C.Q C.R) = gram C.R := by
    have htr : transpose (matMul C.Q C.R) = matMul (transpose C.R) (transpose C.Q) := by
      funext i j; unfold transpose matMul
      exact finSum_congr (fun t => F.mul_comm _ _)
    rw [htr, matMul_assoc, ← matMul_assoc (transpose C.Q) C.Q C.R, C.Q_ortho.1]
    funext i j
    unfold gram matMul matId
    apply finSum_congr
    intro t
    congr 1
    have hs := finSum_single t (fun s => (if t = s then 𝟏 else 𝟎) ⊠ C.R s j) (fun s hs => by
      simp [Ne.symm hs, zero_mul])
    rw [hs]; simp [F.one_mul]
  rw [← hQ, ← C.factor]
  funext i j
  rfl

/-- Trailing Gram matrix at step s ≤ k is SDD whenever Aᵀ A is SDD and all pivots up to s are positive. -/
theorem cpqr_trailGram_sdd {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hSDD : IsSDD (gram A)) :
    ∀ (s : Nat) (hs : s ≤ k),
      (∀ t : Fin s, 𝟎 ≺ cpqrDiag C ⟨t.val, Nat.lt_of_lt_of_le t.isLt hs⟩) →
      IsSDD (trailGram C.R s (Nat.le_trans hs hk) (Nat.le_trans hs hkn)) := by
  intro s
  induction s with
  | zero =>
    intro _ _
    have hG0 : trailGram C.R 0 (Nat.le_trans (Nat.zero_le k) hk) (Nat.le_trans (Nat.zero_le k) hkn) =
        fun a b => gram A (C.perm ⟨a.val, by omega⟩) (C.perm ⟨b.val, by omega⟩) := by
      funext a b
      unfold trailGram
      have h0 : m - 0 = m := Nat.sub_zero m
      rw [finSum_cast h0]
      have hg := congrFun (congrFun (cpqr_gram_R_eq C) ⟨a.val, by omega⟩) ⟨b.val, by omega⟩
      rw [← hg]
      unfold gram matMul transpose
      apply finSum_congr
      intro r
      have hr_eq : (⟨0 + r.val, by omega⟩ : Fin m) = r := Fin.ext (Nat.zero_add r.val)
      have ha_eq : (⟨0 + a.val, by omega⟩ : Fin n) = ⟨a.val, by omega⟩ := Fin.ext (Nat.zero_add a.val)
      have hb_eq : (⟨0 + b.val, by omega⟩ : Fin n) = ⟨b.val, by omega⟩ := Fin.ext (Nat.zero_add b.val)
      simp only []
      rw [hr_eq, ha_eq, hb_eq]
    have hpermSDD := sdd_perm hSDD C.perm C.permInv C.perm_left C.perm_right
    have hcast : IsSDD (fun a b : Fin (n - 0) => gram A (C.perm ⟨a.val, by omega⟩) (C.perm ⟨b.val, by omega⟩)) := by
      have h0 : n - 0 = n := Nat.sub_zero n
      cases h0
      exact hpermSDD
    rw [hG0]
    exact hcast
  | succ s ih =>
    intro hsk hpos
    have hs_lt : s < k := hsk
    have hs_le : s ≤ k := Nat.le_of_lt hs_lt
    have hprev := ih hs_le (fun t => hpos ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
    have hns : n - s = (n - (s + 1)) + 1 := by omega
    have hms : m - s = (m - (s + 1)) + 1 := by omega
    -- Cast trailGram C.R s to Mat K ((n - (s + 1)) + 1) ((n - (s + 1)) + 1)
    let G : Mat K ((n - (s + 1)) + 1) ((n - (s + 1)) + 1) :=
      fun a b => trailGram C.R s (Nat.le_trans hs_le hk) (Nat.le_trans hs_le hkn)
        ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
    have hG_sdd : IsSDD G := by
      refine ⟨fun a b => hprev.1 _ _, fun a => ?_⟩
      have ha := hprev.2 ⟨a.val, by omega⟩
      rw [finSum_cast hns] at ha
      have hcongr : finSum ((n - (s + 1)) + 1) (fun b => if b = a then 𝟎 else kabs (G a b)) =
          finSum ((n - (s + 1)) + 1) (fun b =>
            if (⟨b.val, by omega⟩ : Fin (n - s)) = ⟨a.val, by omega⟩ then 𝟎
            else kabs (trailGram C.R s (Nat.le_trans hs_le hk) (Nat.le_trans hs_le hkn)
              ⟨a.val, by omega⟩ ⟨b.val, by omega⟩)) := by
        apply finSum_congr
        intro b
        by_cases hba : b = a
        · subst hba; simp
        · have hne : (⟨b.val, by omega⟩ : Fin (n - s)) ≠ ⟨a.val, by omega⟩ := by
            intro h
            exact hba (Fin.ext (by simpa using congrArg Fin.val h))
          simp [hba, hne]; rfl
      rw [hcongr]; exact ha
    -- Evaluate G 0 0, G 0 (b+1), G (a+1) (b+1)
    let rs := cpqrDiag C ⟨s, hs_lt⟩
    have hrs_pos : 𝟎 ≺ rs := hpos ⟨s, Nat.lt_succ_self s⟩
    have hrs_ne : rs ≠ 𝟎 := Ne.symm hrs_pos.2
    have hG00 : G ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ = sq rs := by
      dsimp only [G, trailGram]
      rw [finSum_cast hms, finSum_succ_first]
      have hrest0 : finSum (m - (s + 1)) (fun i =>
          C.R ⟨s + (⟨i.succ.val, by omega⟩ : Fin (m - s)).val, by omega⟩ ⟨s + 0, by omega⟩ ⊠
          C.R ⟨s + (⟨i.succ.val, by omega⟩ : Fin (m - s)).val, by omega⟩ ⟨s + 0, by omega⟩) = 𝟎 := by
        apply finSum_eq_zero
        intro r
        have hz := C.R_upper ⟨s + (⟨r.succ.val, by omega⟩ : Fin (m - s)).val, by omega⟩ ⟨s + 0, by omega⟩
          (by simp only []; omega) (by simp only [Fin.succ]; omega)
        rw [hz, zero_mul]
      rw [hrest0, add_zero]
      unfold sq rs cpqrDiag
      congr 1 <;> (congr 1 <;> exact Fin.ext (by simp))
    have hG0b : ∀ b : Fin (n - (s + 1)),
        G ⟨0, Nat.zero_lt_succ _⟩ b.succ =
        rs ⊠ C.R ⟨s, Nat.lt_of_lt_of_le hs_lt hk⟩ ⟨s + 1 + b.val, by omega⟩ := by
      intro b
      dsimp only [G, trailGram]
      rw [finSum_cast hms, finSum_succ_first]
      have hrest0 : finSum (m - (s + 1)) (fun i =>
          C.R ⟨s + (⟨i.succ.val, by omega⟩ : Fin (m - s)).val, by omega⟩ ⟨s + 0, by omega⟩ ⊠
          C.R ⟨s + (⟨i.succ.val, by omega⟩ : Fin (m - s)).val, by omega⟩ ⟨s + b.succ.val, by omega⟩) = 𝟎 := by
        apply finSum_eq_zero
        intro r
        have hz := C.R_upper ⟨s + (⟨r.succ.val, by omega⟩ : Fin (m - s)).val, by omega⟩ ⟨s + 0, by omega⟩
          (by simp only []; omega) (by simp only [Fin.succ]; omega)
        rw [hz, zero_mul]
      rw [hrest0, add_zero]
      unfold rs cpqrDiag
      congr 1
      congr 1
      exact Fin.ext (by simp only [Fin.val_succ]; omega)
    have hGab : ∀ a b : Fin (n - (s + 1)),
        G a.succ b.succ =
        (C.R ⟨s, Nat.lt_of_lt_of_le hs_lt hk⟩ ⟨s + 1 + a.val, by omega⟩ ⊠
         C.R ⟨s, Nat.lt_of_lt_of_le hs_lt hk⟩ ⟨s + 1 + b.val, by omega⟩) ⊞
        trailGram C.R (s + 1) (Nat.le_trans hsk hk) (Nat.le_trans hsk hkn) a b := by
      intro a b
      dsimp only [G, trailGram]
      rw [finSum_cast hms, finSum_succ_first]
      congr 1
      · congr 1 <;> (congr 1 <;> exact Fin.ext (by simp [Fin.succ]; omega))
      · apply finSum_congr
        intro r
        congr 1 <;> (congr 1 <;> exact Fin.ext (by simp [Fin.succ]; omega))
    have hschur := sdd_schur_complement hG_sdd (by rw [hG00]; exact mul_pos hrs_pos hrs_pos)
    have hEq : trailGram C.R (s + 1) (Nat.le_trans hsk hk) (Nat.le_trans hsk hkn) =
        fun a b => G a.succ b.succ ⊟
          (G a.succ ⟨0, Nat.zero_lt_succ _⟩ ⊠ G ⟨0, Nat.zero_lt_succ _⟩ b.succ ⊘
            G ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩) := by
      funext a b
      rw [hGab a b, hG_sdd.1 a.succ ⟨0, Nat.zero_lt_succ _⟩, hG0b a, hG0b b, hG00]
      have hterm : (rs ⊠ C.R ⟨s, Nat.lt_of_lt_of_le hs_lt hk⟩ ⟨s + 1 + a.val, by omega⟩) ⊠
          (rs ⊠ C.R ⟨s, Nat.lt_of_lt_of_le hs_lt hk⟩ ⟨s + 1 + b.val, by omega⟩) ⊘ sq rs =
          C.R ⟨s, Nat.lt_of_lt_of_le hs_lt hk⟩ ⟨s + 1 + a.val, by omega⟩ ⊠
          C.R ⟨s, Nat.lt_of_lt_of_le hs_lt hk⟩ ⟨s + 1 + b.val, by omega⟩ := by
        let x : K := C.R ⟨s, Nat.lt_of_lt_of_le hs_lt hk⟩ ⟨s + 1 + a.val, by omega⟩
        let y : K := C.R ⟨s, Nat.lt_of_lt_of_le hs_lt hk⟩ ⟨s + 1 + b.val, by omega⟩
        change ((rs ⊠ x) ⊠ (rs ⊠ y)) ⊘ sq rs = x ⊠ y
        have hre : (rs ⊠ x) ⊠ (rs ⊠ y) = (x ⊠ y) ⊠ sq rs := by
          unfold sq
          rw [F.mul_assoc, ← F.mul_assoc x rs, F.mul_comm x rs, F.mul_assoc rs,
              ← F.mul_assoc rs rs, F.mul_comm (rs ⊠ rs) (x ⊠ y)]
        rw [hre]
        exact mul_div_cancel (Ne.symm (mul_pos hrs_pos hrs_pos).2)
      rw [hterm, F.add_comm, add_sub_cancel]
    rw [hEq]
    exact hschur

/-- Normalized row-sum bound: for every i < k, ∑_{j > i} |R_{ij} / r_{ii}| ≤ 1. -/
theorem cpqr_sdd_row_sum_bound {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hSDD : IsSDD (gram A))
    (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i) (i : Fin k) :
    finSum n (fun j => if i.val < j.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ j ⊘ cpqrDiag C i) else 𝟎) ≼ 𝟏 := by
  have hi_le : i.val ≤ k := Nat.le_of_lt i.isLt
  have hG := cpqr_trailGram_sdd C hSDD i.val hi_le (fun t => hpos ⟨t.val, Nat.lt_of_lt_of_le t.isLt hi_le⟩)
  have hni : n - i.val = (n - (i.val + 1)) + 1 := by omega
  have hmi : m - i.val = (m - (i.val + 1)) + 1 := by omega
  let rii := cpqrDiag C i
  have hrii_pos : 𝟎 ≺ rii := hpos i
  have hrii_ne : rii ≠ 𝟎 := Ne.symm hrii_pos.2
  have h0_lt : 0 < n - i.val := by omega
  have hrow0 := hG.2 ⟨0, h0_lt⟩
  -- Evaluate diagonal G 0 0 = rii^2
  have hdiag : trailGram C.R i.val (Nat.le_trans hi_le hk) (Nat.le_trans hi_le hkn) ⟨0, h0_lt⟩ ⟨0, h0_lt⟩ = sq rii := by
    unfold trailGram
    rw [finSum_cast hmi, finSum_succ_first]
    have hrest0 : finSum (m - (i.val + 1)) (fun r =>
        C.R ⟨i.val + (⟨r.succ.val, by omega⟩ : Fin (m - i.val)).val, by omega⟩ ⟨i.val + (⟨0, h0_lt⟩ : Fin (n - i.val)).val, by omega⟩ ⊠
        C.R ⟨i.val + (⟨r.succ.val, by omega⟩ : Fin (m - i.val)).val, by omega⟩ ⟨i.val + (⟨0, h0_lt⟩ : Fin (n - i.val)).val, by omega⟩) = 𝟎 := by
      apply finSum_eq_zero
      intro r
      have hz := C.R_upper ⟨i.val + (⟨r.succ.val, by omega⟩ : Fin (m - i.val)).val, by omega⟩
        ⟨i.val + (⟨0, h0_lt⟩ : Fin (n - i.val)).val, by omega⟩
        (by simp only []; omega) (by simp only [Fin.succ]; omega)
      rw [hz, zero_mul]
    rw [hrest0, add_zero]
    unfold sq rii cpqrDiag
    congr 1 <;> (congr 1 <;> exact Fin.ext (by simp))
  -- Evaluate off-diagonal G 0 (b+1) = rii * R i (i + 1 + b)
  have hoff : ∀ b : Fin (n - (i.val + 1)),
      trailGram C.R i.val (Nat.le_trans hi_le hk) (Nat.le_trans hi_le hkn) ⟨0, h0_lt⟩ ⟨b.succ.val, by omega⟩ =
      rii ⊠ C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨i.val + 1 + b.val, by omega⟩ := by
    intro b
    unfold trailGram
    rw [finSum_cast hmi, finSum_succ_first]
    have hrest0 : finSum (m - (i.val + 1)) (fun r =>
        C.R ⟨i.val + (⟨r.succ.val, by omega⟩ : Fin (m - i.val)).val, by omega⟩ ⟨i.val + (⟨0, h0_lt⟩ : Fin (n - i.val)).val, by omega⟩ ⊠
        C.R ⟨i.val + (⟨r.succ.val, by omega⟩ : Fin (m - i.val)).val, by omega⟩ ⟨i.val + (⟨b.succ.val, by omega⟩ : Fin (n - i.val)).val, by omega⟩) = 𝟎 := by
      apply finSum_eq_zero
      intro r
      have hz := C.R_upper ⟨i.val + (⟨r.succ.val, by omega⟩ : Fin (m - i.val)).val, by omega⟩
        ⟨i.val + (⟨0, h0_lt⟩ : Fin (n - i.val)).val, by omega⟩
        (by simp only []; omega) (by simp only [Fin.succ]; omega)
      rw [hz, zero_mul]
    rw [hrest0, add_zero]
    unfold rii cpqrDiag
    congr 1
    congr 1
    exact Fin.ext (by simp only [Fin.val_succ]; omega)
  rw [hdiag, finSum_cast hni, finSum_succ_first] at hrow0
  simp only [↓reduceIte, F.zero_add] at hrow0
  have hsum_eq : finSum (n - (i.val + 1)) (fun b =>
        if (⟨b.succ.val, by omega⟩ : Fin (n - i.val)) = ⟨0, h0_lt⟩ then 𝟎
        else kabs (trailGram C.R i.val (Nat.le_trans hi_le hk) (Nat.le_trans hi_le hkn) ⟨0, h0_lt⟩ ⟨b.succ.val, by omega⟩)) =
      rii ⊠ finSum (n - (i.val + 1)) (fun b => kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨i.val + 1 + b.val, by omega⟩)) := by
    rw [← finSum_mul_left]
    apply finSum_congr
    intro b
    have hne : (⟨b.succ.val, by omega⟩ : Fin (n - i.val)) ≠ ⟨0, h0_lt⟩ :=
      fun h => Nat.succ_ne_zero b.val (by simpa [Fin.succ] using congrArg Fin.val h)
    simp only [hne, ↓reduceIte]
    rw [hoff b, kabs_mul, kabs_of_nonneg hrii_pos.1]
  rw [hsum_eq] at hrow0
  -- Cancel rii > 0
  have hrow_raw : finSum (n - (i.val + 1)) (fun b => kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨i.val + 1 + b.val, by omega⟩)) ≼ rii := by
    apply le_of_mul_le_mul_right _ hrii_pos
    rw [F.mul_comm _ rii]
    exact hrow0
  -- Connect to full sum over Fin n split at i.val + 1
  have hsplit := finSum_split (i.val + 1) (by omega : i.val + 1 ≤ n)
    (fun j : Fin n => if i.val < j.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ j ⊘ rii) else 𝟎)
  rw [hsplit]
  have hleft0 : finSum (i.val + 1) (fun j =>
      if i.val < j.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨j.val, by omega⟩ ⊘ rii) else 𝟎) = 𝟎 := by
    apply finSum_eq_zero
    intro j
    have hnot : ¬ (i.val < j.val) := by omega
    simp [hnot]
  rw [hleft0, F.zero_add]
  have hright : finSum (n - (i.val + 1)) (fun b =>
      if i.val < i.val + 1 + b.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨i.val + 1 + b.val, by omega⟩ ⊘ rii) else 𝟎) =
      finSum (n - (i.val + 1)) (fun b => kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨i.val + 1 + b.val, by omega⟩)) ⊘ rii := by
    unfold div
    rw [← finSum_mul_right]
    apply finSum_congr
    intro b
    have hlt_b : i.val < i.val + 1 + b.val := by omega
    simp only [hlt_b, ↓reduceIte]
    rw [kabs_mul, kabs_of_nonneg (inv_pos hrii_pos).1]
  rw [hright, div_le_iff hrii_pos, F.one_mul]
  exact hrow_raw

/-! ### Backward Substitution and Exact Bounds on W = R11⁻¹ R12 and U = R̃11⁻¹ -/

def backSubAux {k : Nat} (T : Mat K k k) (b : Vec K k) :
    (d : Nat) → (i : Fin k) → (k - 1 - i.val ≤ d) → K
  | 0, i, _ => b i
  | d + 1, i, _ =>
      b i ⊟ finSum k (fun l =>
        if h : i.val < l.val then T i l ⊠ backSubAux T b d l (by omega) else 𝟎)

theorem backSubAux_eq {k : Nat} (T : Mat K k k) (b : Vec K k) :
    ∀ (d1 d2 : Nat) (i : Fin k) (h1 : k - 1 - i.val ≤ d1) (h2 : k - 1 - i.val ≤ d2),
      backSubAux T b d1 i h1 = backSubAux T b d2 i h2 := by
  intro d1
  induction d1 with
  | zero =>
    intro d2 i h1 h2
    cases d2 with
    | zero => rfl
    | succ d2' =>
      simp only [backSubAux]
      have hz : finSum k (fun l => if h : i.val < l.val then T i l ⊠ backSubAux T b d2' l (by omega) else 𝟎) = 𝟎 := by
        apply finSum_eq_zero
        intro l
        have hnot : ¬ (i.val < l.val) := by omega
        simp [hnot]
      rw [hz, sub_zero]
  | succ d1' ih =>
    intro d2 i h1 h2
    cases d2 with
    | zero =>
      simp only [backSubAux]
      have hz : finSum k (fun l => if h : i.val < l.val then T i l ⊠ backSubAux T b d1' l (by omega) else 𝟎) = 𝟎 := by
        apply finSum_eq_zero
        intro l
        have hnot : ¬ (i.val < l.val) := by omega
        simp [hnot]
      rw [hz, sub_zero]
    | succ d2' =>
      simp only [backSubAux]
      congr 1
      apply finSum_congr
      intro l
      split
      · congr 1
        exact ih d2' l (by omega) (by omega)
      · rfl

def backSub {k : Nat} (T : Mat K k k) (b : Vec K k) (i : Fin k) : K :=
  backSubAux T b (k - 1 - i.val) i (Nat.le_refl _)

theorem backSub_rec {k : Nat} (T : Mat K k k) (b : Vec K k) (i : Fin k) :
    backSub T b i = b i ⊟ finSum k (fun l => if i.val < l.val then T i l ⊠ backSub T b l else 𝟎) := by
  unfold backSub
  rw [backSubAux_eq T b (k - 1 - i.val) ((k - 1 - i.val) + 1) i (Nat.le_refl _) (Nat.le_succ _)]
  simp only [backSubAux]
  congr 1
  apply finSum_congr
  intro l
  split
  · congr 1
    exact backSubAux_eq T b (k - 1 - i.val) (k - 1 - l.val) l (by omega) (Nat.le_refl _)
  · rfl

theorem matVec_backSub {k : Nat} (T : Mat K k k)
    (hdiag : ∀ i : Fin k, T i i = 𝟏)
    (hupper : ∀ i j : Fin k, j.val < i.val → T i j = 𝟎)
    (b : Vec K k) :
    matVec T (backSub T b) = b := by
  funext i
  unfold matVec
  have hsplit : finSum k (fun j => T i j ⊠ backSub T b j) =
      backSub T b i ⊞ finSum k (fun l => if i.val < l.val then T i l ⊠ backSub T b l else 𝟎) := by
    have hterm : backSub T b i = finSum k (fun j => if j = i then T i j ⊠ backSub T b j else 𝟎) := by
      rw [finSum_single i]
      · simp [hdiag i, F.one_mul]
      · intro j hj; simp [hj]
    rw [hterm, ← finSum_add]
    apply finSum_congr
    intro j
    by_cases hji : j = i
    · subst hji
      have hnot : ¬ (j.val < j.val) := Nat.lt_irrefl _
      simp [hnot, add_zero]
    · by_cases hlt : i.val < j.val
      · simp [hji, hlt, F.zero_add]
      · have hgt : j.val < i.val := by
          have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          omega
        simp [hji, hlt, hupper i j hgt, zero_mul, F.zero_add]
  rw [hsplit, backSub_rec T b i, sub_add_cancel]

/-- Normalized upper-triangular block R̃11 = D⁻¹ R11 and R̃12 = D⁻¹ R12. -/
def cpqrR11Tilde {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) : Mat K k k :=
  fun i j => cpqrR11 C i j ⊘ cpqrDiag C i

def cpqrR12Tilde {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) : Mat K k (n - k) :=
  fun i j => cpqrR12 C i j ⊘ cpqrDiag C i

/-- W = R11⁻¹ R12 = R̃11⁻¹ R̃12 computed by backward substitution. -/
def cpqrW {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) : Mat K k (n - k) :=
  fun i j => backSub (cpqrR11Tilde C) (fun r => cpqrR12Tilde C r j) i

/-- U = R̃11⁻¹ computed by backward substitution. -/
def cpqrU {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) : Mat K k k :=
  fun i j => backSub (cpqrR11Tilde C) (fun r => if r = j then 𝟏 else 𝟎) i

/-- R11⁻¹ = R̃11⁻¹ D⁻¹ = U D⁻¹. -/
def cpqrR11Inv {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) : Mat K k k :=
  fun i j => cpqrU C i j ⊘ cpqrDiag C j

theorem cpqrR11Tilde_diag {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i) (i : Fin k) :
    cpqrR11Tilde C i i = 𝟏 := by
  unfold cpqrR11Tilde cpqrR11 cpqrDiag div
  exact F.mul_inv_cancel _ (Ne.symm (hpos i).2)

theorem cpqrR11Tilde_upper {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (i j : Fin k) (hji : j.val < i.val) :
    cpqrR11Tilde C i j = 𝟎 := by
  unfold cpqrR11Tilde cpqrR11 div
  rw [C.R_upper _ _ j.isLt hji, zero_mul]

theorem cpqr_R11_mul_W {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i) :
    matMul (cpqrR11 C) (cpqrW C) = cpqrR12 C := by
  funext i j
  have h1 := congrFun (matVec_backSub (cpqrR11Tilde C) (cpqrR11Tilde_diag C hpos)
    (cpqrR11Tilde_upper C) (fun r => cpqrR12Tilde C r j)) i
  unfold matMul
  have hne : cpqrDiag C i ≠ 𝟎 := Ne.symm (hpos i).2
  have h2 := congrArg (fun t => t ⊠ cpqrDiag C i) h1
  unfold matVec cpqrR11Tilde cpqrR12Tilde at h2
  rw [div_mul_cancel hne, ← finSum_mul_right] at h2
  rw [← h2]
  apply finSum_congr
  intro l
  change cpqrR11 C i l ⊠ cpqrW C l j = (cpqrR11 C i l ⊘ cpqrDiag C i) ⊠ cpqrW C l j ⊠ cpqrDiag C i
  unfold div
  rw [F.mul_assoc (cpqrR11 C i l ⊠ OrderedField.inv (cpqrDiag C i)),
      F.mul_comm (cpqrW C l j) (cpqrDiag C i),
      ← F.mul_assoc (cpqrR11 C i l ⊠ OrderedField.inv (cpqrDiag C i)),
      F.mul_assoc (cpqrR11 C i l), inv_mul_cancel hne, mul_one]

theorem cpqr_R11_mul_R11Inv {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i) :
    matMul (cpqrR11 C) (cpqrR11Inv C) = matId k := by
  funext i j
  have h1 := congrFun (matVec_backSub (cpqrR11Tilde C) (cpqrR11Tilde_diag C hpos)
    (cpqrR11Tilde_upper C) (fun r => if r = j then 𝟏 else 𝟎)) i
  unfold matMul cpqrR11Inv div
  have hi_ne : cpqrDiag C i ≠ 𝟎 := Ne.symm (hpos i).2
  have hj_ne : cpqrDiag C j ≠ 𝟎 := Ne.symm (hpos j).2
  have hmul : finSum k (fun l => cpqrR11 C i l ⊠ (cpqrU C l j ⊠ OrderedField.inv (cpqrDiag C j))) =
      (finSum k (fun l => cpqrR11Tilde C i l ⊠ cpqrU C l j) ⊠ cpqrDiag C i) ⊠ OrderedField.inv (cpqrDiag C j) := by
    rw [← finSum_mul_right, ← finSum_mul_right]
    apply finSum_congr
    intro l
    unfold cpqrR11Tilde div
    rw [F.mul_assoc, F.mul_assoc, F.mul_assoc]
    congr 1
    rw [← F.mul_assoc (OrderedField.inv (cpqrDiag C i)), F.mul_comm (OrderedField.inv (cpqrDiag C i)) (cpqrU C l j),
        F.mul_assoc (cpqrU C l j), ← F.mul_assoc (OrderedField.inv (cpqrDiag C i)), inv_mul_cancel hi_ne, F.one_mul]
  rw [hmul]
  have h1' : finSum k (fun l => cpqrR11Tilde C i l ⊠ cpqrU C l j) = (if i = j then 𝟏 else 𝟎) := h1
  rw [h1']
  unfold matId
  split
  · rename_i heq; subst heq
    rw [F.one_mul, F.mul_inv_cancel _ hi_ne]
  · rw [zero_mul, zero_mul]

/-- Exact ℓ∞ row-sum bound: ‖W‖_∞ ≤ 1 for all SDD-Gram matrices! -/
theorem cpqr_sdd_W_linf_bound {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hSDD : IsSDD (gram A))
    (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i) :
    ∀ i : Fin k, finSum (n - k) (fun j => kabs (cpqrW C i j)) ≼ 𝟏 := by
  have haux : ∀ (d : Nat) (i : Fin k), k - 1 - i.val ≤ d →
      finSum (n - k) (fun j => kabs (cpqrW C i j)) ≼ 𝟏 := by
    intro d
    induction d with
    | zero =>
      intro i hd
      have hterm : ∀ j : Fin (n - k), cpqrW C i j = cpqrR12Tilde C i j := by
        intro j
        unfold cpqrW
        rw [backSub_rec]
        have hz : finSum k (fun l => if i.val < l.val then cpqrR11Tilde C i l ⊠ backSub (cpqrR11Tilde C) (fun r => cpqrR12Tilde C r j) l else 𝟎) = 𝟎 := by
          apply finSum_eq_zero
          intro l
          have hnot : ¬ (i.val < l.val) := by omega
          simp [hnot]
        rw [hz, sub_zero]
      rw [finSum_congr (fun j => by rw [hterm j])]
      have hrow := cpqr_sdd_row_sum_bound C hSDD hpos i
      rw [finSum_split k hkn] at hrow
      have hnn : 𝟎 ≼ finSum k (fun l => if i.val < l.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨l.val, Nat.lt_of_lt_of_le l.isLt hkn⟩ ⊘ cpqrDiag C i) else 𝟎) :=
        finSum_nonneg (fun l => by
          split
          · exact kabs_nonneg _
          · exact F.le_refl 𝟎)
      have hle_right : finSum (n - k) (fun j => kabs (cpqrR12Tilde C i j)) ≼
          finSum (n - k) (fun j => if i.val < k + j.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨k + j.val, by omega⟩ ⊘ cpqrDiag C i) else 𝟎) := by
        apply finSum_le
        intro j
        have hlt : i.val < k + j.val := by omega
        simp only [hlt, ↓reduceIte]
        exact F.le_refl _
      have hle2 : finSum (n - k) (fun j => if i.val < k + j.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨k + j.val, by omega⟩ ⊘ cpqrDiag C i) else 𝟎) ≼ 𝟏 := by
        have h1 := add_le_add hnn (F.le_refl (finSum (n - k) (fun j => if i.val < k + j.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨k + j.val, by omega⟩ ⊘ cpqrDiag C i) else 𝟎)))
        rw [F.zero_add] at h1
        exact F.le_trans _ _ _ h1 hrow
      exact F.le_trans _ _ _ hle_right hle2
    | succ d' ih =>
      intro i hd
      have hstep : ∀ j : Fin (n - k), kabs (cpqrW C i j) ≼
          (kabs (cpqrR12Tilde C i j) ⊞
           finSum k (fun l => if i.val < l.val then kabs (cpqrR11Tilde C i l) ⊠ kabs (cpqrW C l j) else 𝟎)) := by
        intro j
        have hrec : cpqrW C i j = cpqrR12Tilde C i j ⊟
            finSum k (fun l => if i.val < l.val then cpqrR11Tilde C i l ⊠ cpqrW C l j else 𝟎) :=
          backSub_rec (cpqrR11Tilde C) (fun r => cpqrR12Tilde C r j) i
        rw [hrec]
        have h1 := kabs_sub (cpqrR12Tilde C i j)
          (finSum k (fun l => if i.val < l.val then cpqrR11Tilde C i l ⊠ cpqrW C l j else 𝟎))
        have h2 := kabs_finSum_le (fun l => if i.val < l.val then cpqrR11Tilde C i l ⊠ cpqrW C l j else 𝟎)
        have h3 : finSum k (fun l => kabs (if i.val < l.val then cpqrR11Tilde C i l ⊠ cpqrW C l j else 𝟎)) =
            finSum k (fun l => if i.val < l.val then kabs (cpqrR11Tilde C i l) ⊠ kabs (cpqrW C l j) else 𝟎) := by
          apply finSum_congr
          intro l
          split
          · exact kabs_mul _ _
          · exact kabs_zero
        rw [h3] at h2
        exact F.le_trans _ _ _ h1 (add_le_add (F.le_refl _) h2)
      have hsum1 := finSum_le hstep
      rw [finSum_add, finSum_swap] at hsum1
      have hsum2 : finSum k (fun l => finSum (n - k) (fun j =>
            if i.val < l.val then kabs (cpqrR11Tilde C i l) ⊠ kabs (cpqrW C l j) else 𝟎)) ≼
          finSum k (fun l => if i.val < l.val then kabs (cpqrR11Tilde C i l) else 𝟎) := by
        apply finSum_le
        intro l
        by_cases hlt : i.val < l.val
        · simp only [hlt, ↓reduceIte]
          rw [finSum_mul_left]
          have hih := ih l (by omega)
          have hmul := mul_le_mul_of_nonneg_left hih (kabs_nonneg (cpqrR11Tilde C i l))
          rw [mul_one] at hmul
          exact hmul
        · simp only [hlt, ↓reduceIte]
          rw [finSum_zero]
          exact F.le_refl 𝟎
      have hrow := cpqr_sdd_row_sum_bound C hSDD hpos i
      rw [finSum_split k hkn] at hrow
      have hmatch : (finSum (n - k) (fun j => kabs (cpqrR12Tilde C i j)) ⊞
            finSum k (fun l => if i.val < l.val then kabs (cpqrR11Tilde C i l) else 𝟎)) =
          (finSum k (fun l => if i.val < l.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨l.val, Nat.lt_of_lt_of_le l.isLt hkn⟩ ⊘ cpqrDiag C i) else 𝟎) ⊞
           finSum (n - k) (fun j => if i.val < k + j.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨k + j.val, by omega⟩ ⊘ cpqrDiag C i) else 𝟎)) := by
        rw [F.add_comm]
        congr 1
        apply finSum_congr
        intro j
        have hlt : i.val < k + j.val := by omega
        simp only [hlt, ↓reduceIte]; rfl
      have htot := F.le_trans _ _ _ hsum1 (add_le_add (F.le_refl _) hsum2)
      rw [hmatch] at htot
      exact F.le_trans _ _ _ htot hrow
  intro i
  exact haux (k - 1 - i.val) i (Nat.le_refl _)

/-- Frobenius norm bound on W: ‖W‖_F^2 ≤ k. -/
theorem cpqr_sdd_W_frob_bound {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hSDD : IsSDD (gram A))
    (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i) :
    frobNormSq (cpqrW C) ≼ ofNat k := by
  unfold frobNormSq
  have hrow : ∀ i : Fin k, finSum (n - k) (fun j => sq (cpqrW C i j)) ≼ 𝟏 := by
    intro i
    have hlinf := cpqr_sdd_W_linf_bound C hSDD hpos i
    have hle1 : finSum (n - k) (fun j => sq (cpqrW C i j)) ≼
        finSum (n - k) (fun j => kabs (cpqrW C i j)) := by
      apply finSum_le
      intro j
      rw [← sq_kabs]
      unfold sq
      have hj1 : kabs (cpqrW C i j) ≼ 𝟏 :=
        F.le_trans _ _ _ (finSum_le_term j (fun _ => kabs_nonneg _)) hlinf
      have hmul := mul_le_mul_of_nonneg_left hj1 (kabs_nonneg (cpqrW C i j))
      rw [mul_one] at hmul
      exact hmul
    exact F.le_trans _ _ _ hle1 hlinf
  have hsum := finSum_le hrow
  rw [finSum_const, mul_one] at hsum
  exact hsum

/-- Exact entrywise bound on U = R̃11⁻¹: U_{ij} = 0 for i > j, and |U_{ij}| ≤ 1 for all i, j. -/
theorem cpqr_sdd_U_bounds {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hSDD : IsSDD (gram A))
    (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i) :
    (∀ i j : Fin k, j.val < i.val → cpqrU C i j = 𝟎) ∧
    (∀ i j : Fin k, kabs (cpqrU C i j) ≼ 𝟏) := by
  have haux : ∀ (d : Nat) (i j : Fin k), k - 1 - i.val ≤ d →
      (j.val < i.val → cpqrU C i j = 𝟎) ∧ kabs (cpqrU C i j) ≼ 𝟏 := by
    intro d
    induction d with
    | zero =>
      intro i j hd
      have hrec : cpqrU C i j = (if i = j then 𝟏 else 𝟎) := by
        unfold cpqrU
        rw [backSub_rec]
        have hz : finSum k (fun l => if i.val < l.val then cpqrR11Tilde C i l ⊠ backSub (cpqrR11Tilde C) (fun r => if r = j then 𝟏 else 𝟎) l else 𝟎) = 𝟎 := by
          apply finSum_eq_zero
          intro l
          have hnot : ¬ (i.val < l.val) := by omega
          simp [hnot]
        rw [hz, sub_zero]
      rw [hrec]
      constructor
      · intro hlt
        have hne : i ≠ j := fun h => Nat.ne_of_gt hlt (congrArg Fin.val h)
        simp [hne]
      · split
        · rw [kabs_of_nonneg zero_le_one]; exact F.le_refl 𝟏
        · rw [kabs_zero]; exact zero_le_one
    | succ d' ih =>
      intro i j hd
      have hrec : cpqrU C i j = (if i = j then 𝟏 else 𝟎) ⊟
          finSum k (fun l => if i.val < l.val then cpqrR11Tilde C i l ⊠ cpqrU C l j else 𝟎) :=
        backSub_rec (cpqrR11Tilde C) (fun r => if r = j then 𝟏 else 𝟎) i
      constructor
      · intro hlt
        rw [hrec]
        have hne : i ≠ j := fun h => Nat.ne_of_gt hlt (congrArg Fin.val h)
        simp only [hne, ↓reduceIte]
        have hz : finSum k (fun l => if i.val < l.val then cpqrR11Tilde C i l ⊠ cpqrU C l j else 𝟎) = 𝟎 := by
          apply finSum_eq_zero
          intro l
          split
          · rename_i hil
            rw [(ih l j (by omega)).1 (by omega), mul_zero]
          · rfl
        rw [hz, sub_zero]
      · by_cases hij : i = j
        · subst hij
          rw [hrec]
          simp only [↓reduceIte]
          have hz : finSum k (fun l => if i.val < l.val then cpqrR11Tilde C i l ⊠ cpqrU C l i else 𝟎) = 𝟎 := by
            apply finSum_eq_zero
            intro l
            split
            · rename_i hil
              rw [(ih l i (by omega)).1 hil, mul_zero]
            · rfl
          rw [hz, sub_zero, kabs_of_nonneg zero_le_one]
          exact F.le_refl 𝟏
        · rw [hrec]
          simp only [hij, ↓reduceIte]
          rw [zero_sub, kabs_neg]
          have h1 := kabs_finSum_le (fun l => if i.val < l.val then cpqrR11Tilde C i l ⊠ cpqrU C l j else 𝟎)
          have h2 : finSum k (fun l => kabs (if i.val < l.val then cpqrR11Tilde C i l ⊠ cpqrU C l j else 𝟎)) ≼
              finSum k (fun l => if i.val < l.val then kabs (cpqrR11Tilde C i l) else 𝟎) := by
            apply finSum_le
            intro l
            split
            · rename_i hil
              rw [kabs_mul]
              have hmul := mul_le_mul_of_nonneg_left (ih l j (by omega)).2 (kabs_nonneg (cpqrR11Tilde C i l))
              rw [mul_one] at hmul
              exact hmul
            · rw [kabs_zero]; exact F.le_refl 𝟎
          have hrow := cpqr_sdd_row_sum_bound C hSDD hpos i
          rw [finSum_split k hkn] at hrow
          have hnn : 𝟎 ≼ finSum (n - k) (fun t => if i.val < k + t.val then kabs (C.R ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ ⟨k + t.val, by omega⟩ ⊘ cpqrDiag C i) else 𝟎) :=
            finSum_nonneg (fun t => by
              split
              · exact kabs_nonneg _
              · exact F.le_refl 𝟎)
          have h3 : finSum k (fun l => if i.val < l.val then kabs (cpqrR11Tilde C i l) else 𝟎) ≼ 𝟏 := by
            have ha := add_le_add (F.le_refl (finSum k (fun l => if i.val < l.val then kabs (cpqrR11Tilde C i l) else 𝟎))) hnn
            rw [add_zero] at ha
            exact F.le_trans _ _ _ ha hrow
          exact F.le_trans _ _ _ (F.le_trans _ _ _ h1 h2) h3
  exact ⟨fun i j hlt => (haux (k - 1 - i.val) i j (Nat.le_refl _)).1 hlt,
         fun i j => (haux (k - 1 - i.val) i j (Nat.le_refl _)).2⟩

theorem triangular_nat_sum (k : Nat) :
    finSum k (fun i : Fin k => (ofNat (k - i.val) : K)) = ofNat (k * (k + 1) / 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ_first]
    have h1 : (ofNat (k + 1 - 0) : K) = ofNat (k + 1) := rfl
    rw [h1]
    have h2 : finSum k (fun i : Fin k => (ofNat (k + 1 - i.succ.val) : K)) =
        finSum k (fun i : Fin k => (ofNat (k - i.val) : K)) := by
      apply finSum_congr
      intro i
      have heq : k + 1 - i.succ.val = k - i.val := by simp [Fin.succ]
      rw [heq]
    rw [h2, ih, ← ofNat_add]
    congr 1
    have hdiv : (k + 1) + k * (k + 1) / 2 = (k + 1) * (k + 1 + 1) / 2 := by
      have hnum : (k + 1) * (k + 1 + 1) = 2 * (k + 1) + k * (k + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm k (k + 1)]
        omega
      rw [hnum, Nat.mul_add_div (by decide : 0 < 2)]
    exact hdiv

/-- Frobenius norm bound on U = R̃11⁻¹: ‖U‖_F^2 ≤ k(k+1)/2. -/
theorem cpqr_sdd_U_frob_bound {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hSDD : IsSDD (gram A))
    (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i) :
    frobNormSq (cpqrU C) ≼ ofNat (k * (k + 1) / 2) := by
  have ⟨hU0, hU1⟩ := cpqr_sdd_U_bounds C hSDD hpos
  unfold frobNormSq
  rw [← triangular_nat_sum k]
  apply finSum_le
  intro i
  rw [finSum_split i.val (Nat.le_of_lt i.isLt)]
  have hleft : finSum i.val (fun j => sq (cpqrU C i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt i.isLt)⟩)) = 𝟎 := by
    rw [← finSum_zero i.val]
    apply finSum_congr
    intro j
    rw [hU0 i ⟨j.val, _⟩ j.isLt]
    unfold sq; exact mul_zero 𝟎
  rw [hleft, F.zero_add]
  have hright : finSum (k - i.val) (fun j => sq (cpqrU C i ⟨i.val + j.val, by omega⟩)) ≼
      finSum (k - i.val) (fun _ => (𝟏 : K)) := by
    apply finSum_le
    intro j
    rw [← sq_kabs]
    unfold sq
    have hb := hU1 i ⟨i.val + j.val, by omega⟩
    have hmul := mul_le_mul hb hb (kabs_nonneg _) zero_le_one
    rw [F.one_mul] at hmul
    exact hmul
  rw [finSum_const, mul_one] at hright
  exact hright

/-- Operator norm bound on R11⁻¹ scaled by r_{kk}: ‖R11⁻¹ a‖₂² · r_{kk}² ≤ (k(k+1)/2) ‖a‖₂². -/
theorem cpqr_sdd_R11Inv_norm_bound {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hSDD : IsSDD (gram A)) (hk_pos : 0 < k)
    (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i) (a : Vec K k) :
    (normSq (matVec (cpqrR11Inv C) a) ⊠ sq (cpqrDiag C ⟨k - 1, by omega⟩)) ≼
    (ofNat (k * (k + 1) / 2) ⊠ normSq a) := by
  let rkk := cpqrDiag C ⟨k - 1, by omega⟩
  have hrkk_pos : 𝟎 ≺ rkk := hpos ⟨k - 1, by omega⟩
  -- Factor R11Inv * a = U * (D⁻¹ a)
  let da : Vec K k := fun j => a j ⊘ cpqrDiag C j
  have hvec : matVec (cpqrR11Inv C) a = matVec (cpqrU C) da := by
    funext i
    unfold matVec cpqrR11Inv da div
    apply finSum_congr
    intro j
    rw [F.mul_assoc, F.mul_comm (OrderedField.inv (cpqrDiag C j)) (a j), ← F.mul_assoc]
  rw [hvec]
  have h1 := normSq_matVec_le_frob (cpqrU C) da
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg rkk)
  have hda : (normSq da ⊠ sq rkk) ≼ normSq a := by
    unfold normSq da
    rw [← finSum_mul_right]
    apply finSum_le
    intro j
    have hj_pos : 𝟎 ≺ cpqrDiag C j := hpos j
    have hsq_le : sq rkk ≼ sq (cpqrDiag C j) :=
      cpqr_diag_sq_antitone C j ⟨k - 1, by omega⟩ (by simp only []; omega)
    exact sq_div_mul_sq_le hj_pos hsq_le
  have hU_frob := cpqr_sdd_U_frob_bound C hSDD hpos
  have h3 : ((frobNormSq (cpqrU C) ⊠ normSq da) ⊠ sq rkk) ≼ (ofNat (k * (k + 1) / 2) ⊠ normSq a) := by
    rw [F.mul_assoc]
    exact mul_le_mul hU_frob hda (F.mul_nonneg _ _ (normSq_nonneg _) (sq_nonneg _)) (ofNat_nonneg _)
  exact F.le_trans _ _ _ h2 h3

/-- Transpose operator norm bound on (R11⁻¹)ᵀ scaled by r_{kk}: ‖(R11⁻¹)ᵀ u‖₂² · r_{kk}² ≤ (k(k+1)/2) ‖u‖₂². -/
theorem cpqr_sdd_R11InvT_norm_bound {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hSDD : IsSDD (gram A)) (hk_pos : 0 < k)
    (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i) (u : Vec K k) :
    (normSq (matVec (transpose (cpqrR11Inv C)) u) ⊠ sq (cpqrDiag C ⟨k - 1, by omega⟩)) ≼
    (ofNat (k * (k + 1) / 2) ⊠ normSq u) := by
  let rkk := cpqrDiag C ⟨k - 1, by omega⟩
  have h1 : normSq (matVec (transpose (cpqrR11Inv C)) u) ⊠ sq rkk ≼
      normSq (matVec (transpose (cpqrU C)) u) := by
    unfold normSq matVec transpose cpqrR11Inv
    rw [← finSum_mul_right]
    apply finSum_le
    intro j
    have hj_pos : 𝟎 ≺ cpqrDiag C j := hpos j
    have hj_ne : cpqrDiag C j ≠ 𝟎 := Ne.symm hj_pos.2
    have hpull : finSum k (fun i => (cpqrU C i j ⊘ cpqrDiag C j) ⊠ u i) =
        finSum k (fun i => cpqrU C i j ⊠ u i) ⊘ cpqrDiag C j := by
      unfold div
      rw [← finSum_mul_right]
      apply finSum_congr
      intro i
      rw [F.mul_assoc, F.mul_comm (OrderedField.inv (cpqrDiag C j)) (u i), ← F.mul_assoc]
    rw [hpull]
    let s := finSum k (fun i => cpqrU C i j ⊠ u i)
    have hsq_le : sq rkk ≼ sq (cpqrDiag C j) :=
      cpqr_diag_sq_antitone C j ⟨k - 1, by omega⟩ (by simp only []; omega)
    exact sq_div_mul_sq_le hj_pos hsq_le
  have h2 := normSq_matVec_le_frob (transpose (cpqrU C)) u
  rw [frobNormSq_transpose] at h2
  have h3 := mul_le_mul_of_nonneg_right (cpqr_sdd_U_frob_bound C hSDD hpos) (normSq_nonneg u)
  exact F.le_trans _ _ _ h1 (F.le_trans _ _ _ h2 h3)

/-- Frobenius norm bound on R22 from column pivoting: ‖R22‖_F^2 ≤ (n - k) · r_{kk}^2. -/
theorem cpqr_R22_frob_bound {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hk_pos : 0 < k) :
    frobNormSq (cpqrR22 C) ≼ (ofNat (n - k) ⊠ sq (cpqrDiag C ⟨k - 1, by omega⟩)) := by
  rw [frobNormSq_eq_sum_col_normSq, ← finSum_const (n - k)]
  apply finSum_le
  intro j
  have hpiv := C.pivot_cond ⟨k - 1, by omega⟩ ⟨k + j.val, by omega⟩ (by simp only []; omega)
  have hle : normSq (fun i : Fin (m - k) => cpqrR22 C i j) ≼
      finSum (m - (k - 1)) (fun r => sq (C.R ⟨(k - 1) + r.val, by omega⟩ ⟨k + j.val, by omega⟩)) := by
    have hm : m - (k - 1) = (m - k) + 1 := by omega
    rw [finSum_cast hm, finSum_succ_first]
    have hnn := sq_nonneg (C.R ⟨(k - 1) + 0, by omega⟩ ⟨k + j.val, by omega⟩)
    have htail : finSum (m - k) (fun r => sq (C.R ⟨(k - 1) + r.succ.val, by omega⟩ ⟨k + j.val, by omega⟩)) =
        normSq (fun i : Fin (m - k) => cpqrR22 C i j) := by
      unfold normSq cpqrR22
      apply finSum_congr
      intro r
      congr 1; congr 1; exact Fin.ext (by simp [Fin.succ]; omega)
    rw [htail]
    have hadd := add_le_add hnn (F.le_refl (normSq (fun i : Fin (m - k) => cpqrR22 C i j)))
    rw [F.zero_add] at hadd
    exact hadd
  exact F.le_trans _ _ _ hle hpiv

/-! ## Section 5: Main Theorems — Resolution of Problem 4.1 (CSSP & RRQR) -/

/-- The explicit polynomial quasi-optimality factor squared: μ(n, k)² = 1 + k + (k(k+1)/2)(n - k). -/
def muSq (n k : Nat) : K :=
  ofNat (1 + k + (k * (k + 1) / 2) * (n - k))

/-- Explicit rank ≤ k factorization predicate B = X Y. -/
def HasRankLe {m n : Nat} (B : Mat K m n) (k : Nat) : Prop :=
  ∃ (X : Mat K m k) (Y : Mat K k n), B = matMul X Y

/-- Helper: splitting a vector x ∈ K^n via permutation into top k and bottom n-k parts. -/
def vecTop {n : Nat} (k : Nat) (hkn : k ≤ n) (x : Vec K n) : Vec K k :=
  fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩

def vecBot {n : Nat} (k : Nat) (hkn : k ≤ n) (x : Vec K n) : Vec K (n - k) :=
  fun j => x ⟨k + j.val, by omega⟩

def vecJoin {n : Nat} (k : Nat) (hkn : k ≤ n) (u : Vec K k) (v : Vec K (n - k)) : Vec K n :=
  fun j => if h : j.val < k then u ⟨j.val, h⟩ else v ⟨j.val - k, by omega⟩

theorem normSq_vecJoin {n k : Nat} (hkn : k ≤ n) (u : Vec K k) (v : Vec K (n - k)) :
    normSq (vecJoin k hkn u v) = normSq u ⊞ normSq v := by
  unfold normSq
  rw [finSum_split k hkn]
  congr 1
  · apply finSum_congr
    intro i
    dsimp only [vecJoin]
    simp only [i.isLt, ↓reduceDIte]
  · apply finSum_congr
    intro j
    dsimp only [vecJoin]
    have hnot : ¬ (k + j.val < k) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; congr 1; exact Fin.ext (by simp only []; omega)

theorem normSq_perm {n : Nat} (p pInv : Fin n → Fin n)
    (hl : ∀ j, pInv (p j) = j) (hr : ∀ j, p (pInv j) = j) (x : Vec K n) :
    normSq (fun j => x (p j)) = normSq x :=
  finSum_perm p pInv hl hr (fun j => sq (x j))

theorem cpqr_matVec_A {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (x : Vec K n) :
    matVec A x = matVec C.Q (matVec C.R (fun j => x (C.perm j))) := by
  rw [← matVec_matMul, ← C.factor]
  funext i
  unfold matVec
  exact (finSum_perm C.perm C.permInv C.perm_left C.perm_right (fun j => A i j ⊠ x j)).symm

theorem cpqr_matVec_approx {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (x : Vec K n) :
    matVec (cpqrApprox C) x = matVec C.Q (matVec (cpqrRk C) (fun j => x (C.perm j))) := by
  rw [← matVec_matMul]
  funext i
  unfold matVec cpqrApprox
  rw [← finSum_perm C.perm C.permInv C.perm_left C.perm_right
    (fun j => matMul C.Q (cpqrRk C) i (C.permInv j) ⊠ x j)]
  apply finSum_congr
  intro j
  rw [C.perm_left j]

theorem cpqr_matVec_residual {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (x : Vec K n) :
    matVec (matSub A (cpqrApprox C)) x =
    matVec C.Q (matVec (cpqrRrem C) (fun j => x (C.perm j))) := by
  rw [cpqr_residual_eq C, ← matVec_matMul]
  funext i
  unfold matVec
  rw [← finSum_perm C.perm C.permInv C.perm_left C.perm_right
    (fun j => matMul C.Q (cpqrRrem C) i (C.permInv j) ⊠ x j)]
  apply finSum_congr
  intro j
  rw [C.perm_left j]

/-- Norm splitting: ‖A x‖₂² = ‖R11 u + R12 v‖₂² + ‖R22 v‖₂² where (u, v) = Πᵀ x. -/
theorem cpqr_normSq_A_split {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (u : Vec K k) (v : Vec K (n - k)) :
    normSq (matVec A (fun j => vecJoin k hkn u v (C.permInv j))) =
    normSq (vecAdd (matVec (cpqrR11 C) u) (matVec (cpqrR12 C) v)) ⊞
    normSq (matVec (cpqrR22 C) v) := by
  rw [cpqr_matVec_A C, normSq_ortho C.Q_ortho]
  have hxp : (fun j => vecJoin k hkn u v (C.permInv (C.perm j))) = vecJoin k hkn u v := by
    funext j; rw [C.perm_left j]
  rw [hxp]
  unfold normSq
  rw [finSum_split k hk]
  congr 1
  · apply finSum_congr
    intro i
    congr 1
    unfold matVec vecAdd cpqrR11 cpqrR12
    rw [finSum_split k hkn]
    congr 1
    · apply finSum_congr
      intro j
      dsimp only [vecJoin]
      simp only [j.isLt, ↓reduceDIte]
    · apply finSum_congr
      intro j
      dsimp only [vecJoin]
      have hnot : ¬ (k + j.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; congr 1; exact Fin.ext (by simp only []; omega)
  · apply finSum_congr
    intro i
    congr 1
    unfold matVec cpqrR22
    rw [finSum_split k hkn]
    have hleft0 : finSum k (fun j => C.R ⟨k + i.val, by omega⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ ⊠
        vecJoin k hkn u v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩) = 𝟎 := by
      apply finSum_eq_zero
      intro j
      rw [C.R_upper _ _ j.isLt (by simp only []; omega), zero_mul]
    rw [hleft0, F.zero_add]
    apply finSum_congr
    intro j
    dsimp only [vecJoin]
    have hnot : ¬ (k + j.val < k) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; congr 1; exact Fin.ext (by simp only []; omega)

/-- Residual norm equals ‖R22 v‖₂² where v is the trailing (n-k) part of Πᵀ x. -/
theorem cpqr_normSq_residual {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (x : Vec K n) :
    normSq (matVec (matSub A (cpqrApprox C)) x) =
    normSq (matVec (cpqrR22 C) (vecBot k hkn (fun j => x (C.perm j)))) := by
  rw [cpqr_matVec_residual C, normSq_ortho C.Q_ortho]
  unfold normSq
  rw [finSum_split k hk]
  have htop0 : finSum k (fun i => sq (matVec (cpqrRrem C) (fun j => x (C.perm j)) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)) = 𝟎 := by
    apply finSum_eq_zero
    intro i
    have h0 : matVec (cpqrRrem C) (fun j => x (C.perm j)) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ = 𝟎 := by
      unfold matVec cpqrRrem
      apply finSum_eq_zero
      intro j
      simp only [i.isLt, ↓reduceIte, zero_mul]
    rw [h0]; unfold sq; exact mul_zero 𝟎
  rw [htop0, F.zero_add]
  apply finSum_congr
  intro i
  congr 1
  unfold matVec cpqrRrem cpqrR22 vecBot
  have hnot : ¬ (k + i.val < k) := by omega
  rw [finSum_split k hkn]
  have hleft0 : finSum k (fun j => (if k + i.val < k then 𝟎 else C.R ⟨k + i.val, by omega⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩) ⊠
      x (C.perm ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩)) = 𝟎 := by
    apply finSum_eq_zero
    intro j
    simp only [hnot, ↓reduceIte]
    rw [C.R_upper _ _ j.isLt (by simp only []; omega), zero_mul]
  rw [hleft0, F.zero_add]
  apply finSum_congr
  intro j
  simp only [hnot, ↓reduceIte]

/-- Core algebraic inequality for SDD-Gram CPQR:
    if a = R11 u + R12 v, then for ANY s ≥ 0 with s ≼ ‖R22‖_F²,
    s · (‖u‖₂² + ‖v‖₂²) ≼ μ(n,k)² · (‖a‖₂² + s · ‖v‖₂²)?
    More precisely, if s · ‖v‖₂² ≼ Q and ‖R22‖_F² ≥ s, then
    s · (‖u‖₂² + ‖v‖₂²) ≼ μ(n,k)² · (‖a‖₂² + Q). -/
theorem cpqr_sdd_core_ineq {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) (hSDD : IsSDD (gram A)) (hk_pos : 0 < k)
    (hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i)
    (u : Vec K k) (v : Vec K (n - k)) (s Q : K)
    (hs_nn : 𝟎 ≼ s) (hs_le : s ≼ (ofNat (n - k) ⊠ sq (cpqrDiag C ⟨k - 1, by omega⟩)))
    (hQ_le : (s ⊠ normSq v) ≼ Q) :
    (s ⊠ (normSq u ⊞ normSq v)) ≼
    (muSq n k ⊠ (normSq (vecAdd (matVec (cpqrR11 C) u) (matVec (cpqrR12 C) v)) ⊞ Q)) := by
  let a : Vec K k := vecAdd (matVec (cpqrR11 C) u) (matVec (cpqrR12 C) v)
  -- Express u = R11⁻¹ a - W v
  have hu_eq : u = vecSub (matVec (cpqrR11Inv C) a) (matVec (cpqrW C) v) := by
    have hR11u : matVec (cpqrR11 C) u = vecSub a (matVec (cpqrR12 C) v) := by
      funext i; unfold vecSub a vecAdd; rw [add_sub_cancel]
    have hleft : matVec (cpqrR11Inv C) (matVec (cpqrR11 C) u) = u := by
      -- R11Inv * R11 = I_k since R11 * R11Inv = I_k and R11Inv is right-inverse of upper triangular R11
      -- Prove directly: R11 * (R11Inv a - W v) = a - R12 v = R11 u, and R11 is injective!
      rw [← matVec_matMul]
      -- Wait: let's prove R11 is injective on Vec K k (by downward induction) and conclude directly!
      have hinj : ∀ w : Vec K k, matVec (cpqrR11 C) w = vecZero k → w = vecZero k := by
        intro w hw
        have haux : ∀ (d : Nat) (i : Fin k), k - 1 - i.val ≤ d → w i = 𝟎 := by
          intro d
          induction d with
          | zero =>
            intro i hd
            have hi := congrFun hw i
            unfold matVec vecZero at hi
            have hs := finSum_single i (fun j => cpqrR11 C i j ⊠ w j) (fun j hj => by
              have hlt : j.val < i.val := by
                have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
                omega
              unfold cpqrR11
              rw [C.R_upper _ _ j.isLt hlt, zero_mul])
            rw [hs] at hi
            rcases mul_eq_zero hi with h0 | h0
            · exact absurd h0 (Ne.symm (hpos i).2)
            · exact h0
          | succ d' ih =>
            intro i hd
            have hi := congrFun hw i
            unfold matVec vecZero at hi
            have hs := finSum_single i (fun j => cpqrR11 C i j ⊠ w j) (fun j hj => by
              by_cases hlt : j.val < i.val
              · unfold cpqrR11; rw [C.R_upper _ _ j.isLt hlt, zero_mul]
              · have hgt : i.val < j.val := by
                  have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
                  omega
                rw [ih j (by omega), mul_zero])
            rw [hs] at hi
            rcases mul_eq_zero hi with h0 | h0
            · exact absurd h0 (Ne.symm (hpos i).2)
            · exact h0
        funext i
        exact haux (k - 1 - i.val) i (Nat.le_refl _)
      have hdiff : matVec (cpqrR11 C) (vecSub (matVec (matMul (cpqrR11Inv C) (cpqrR11 C)) u) u) = vecZero k := by
        funext i
        have hlin : matVec (cpqrR11 C) (vecSub (matVec (matMul (cpqrR11Inv C) (cpqrR11 C)) u) u) i =
            matVec (cpqrR11 C) (matVec (matMul (cpqrR11Inv C) (cpqrR11 C)) u) i ⊟ matVec (cpqrR11 C) u i := by
          unfold matVec vecSub
          rw [← finSum_sub]
          apply finSum_congr; intro j; exact mul_sub _ _ _
        rw [hlin, ← matVec_matMul (cpqrR11 C), ← matMul_assoc, cpqr_R11_mul_R11Inv C hpos]
        have hid : matMul (matId k) (cpqrR11 C) = cpqrR11 C := by
          funext r c; unfold matMul matId
          have hs := finSum_single r (fun t => (if r = t then 𝟏 else 𝟎) ⊠ cpqrR11 C t c)
            (fun t ht => by simp [Ne.symm ht, zero_mul])
          rw [hs]; simp [F.one_mul]
        rw [hid, sub_self]; rfl
      have h0 := hinj _ hdiff
      funext i
      have hi := congrFun h0 i
      unfold vecSub vecZero at hi
      have := congrArg (fun t => t ⊞ u i) hi
      rw [sub_add_cancel, F.zero_add] at this
      exact this
    -- Now apply R11Inv to R11 u = a - R12 v
    have hmul := congrArg (matVec (cpqrR11Inv C)) hR11u
    rw [hleft] at hmul
    rw [hmul]
    have hW : matVec (cpqrR11Inv C) (matVec (cpqrR12 C) v) = matVec (cpqrW C) v := by
      rw [← cpqr_R11_mul_W C hpos, matVec_matMul]
      have hR11_inv_left : ∀ z : Vec K k, matVec (cpqrR11Inv C) (matVec (cpqrR11 C) z) = z := by
        intro z
        have hdiff2 : matVec (cpqrR11 C) (vecSub (matVec (cpqrR11Inv C) (matVec (cpqrR11 C) z)) z) = vecZero k := by
          funext r
          have hlin : matVec (cpqrR11 C) (vecSub (matVec (cpqrR11Inv C) (matVec (cpqrR11 C) z)) z) r =
              matVec (cpqrR11 C) (matVec (cpqrR11Inv C) (matVec (cpqrR11 C) z)) r ⊟ matVec (cpqrR11 C) z r := by
            unfold matVec vecSub; rw [← finSum_sub]
            apply finSum_congr; intro j; exact mul_sub _ _ _
          rw [hlin, ← matVec_matMul (cpqrR11 C) (cpqrR11Inv C), cpqr_R11_mul_R11Inv C hpos, matVec_id, sub_self]; rfl
        have hinj2 : ∀ w : Vec K k, matVec (cpqrR11 C) w = vecZero k → w = vecZero k := by
          intro w hw
          have haux : ∀ (d : Nat) (r : Fin k), k - 1 - r.val ≤ d → w r = 𝟎 := by
            intro d
            induction d with
            | zero =>
              intro r hd
              have hr := congrFun hw r
              unfold matVec vecZero at hr
              have hs := finSum_single r (fun j => cpqrR11 C r j ⊠ w j) (fun j hj => by
                have hlt : j.val < r.val := by
                  have hne : j.val ≠ r.val := fun h => hj (Fin.ext h)
                  omega
                unfold cpqrR11; rw [C.R_upper _ _ j.isLt hlt, zero_mul])
              rw [hs] at hr
              rcases mul_eq_zero hr with h0 | h0
              · exact absurd h0 (Ne.symm (hpos r).2)
              · exact h0
            | succ d' ih =>
              intro r hd
              have hr := congrFun hw r
              unfold matVec vecZero at hr
              have hs := finSum_single r (fun j => cpqrR11 C r j ⊠ w j) (fun j hj => by
                by_cases hlt : j.val < r.val
                · unfold cpqrR11; rw [C.R_upper _ _ j.isLt hlt, zero_mul]
                · have hgt : r.val < j.val := by
                    have hne : j.val ≠ r.val := fun h => hj (Fin.ext h)
                    omega
                  rw [ih j (by omega), mul_zero])
              rw [hs] at hr
              rcases mul_eq_zero hr with h0 | h0
              · exact absurd h0 (Ne.symm (hpos r).2)
              · exact h0
          funext r; exact haux (k - 1 - r.val) r (Nat.le_refl _)
        have h0 := hinj2 _ hdiff2
        funext r
        have hr := congrFun h0 r
        unfold vecSub vecZero at hr
        have := congrArg (fun t => t ⊞ z r) hr
        rw [sub_add_cancel, F.zero_add] at this
        exact this
      exact hR11_inv_left (matVec (cpqrW C) v)
    rw [← hW]
    funext i
    unfold vecSub matVec
    rw [← finSum_sub]
    apply finSum_congr; intro j; exact mul_sub _ _ _
  -- Now bound s * ‖u‖₂² via normSq_vecSub_le_weighted
  let c1 : K := ofNat ((k * (k + 1) / 2) * (n - k))
  let c2 : K := ofNat k
  have hQ_nn : 𝟎 ≼ Q := F.le_trans _ _ _ (F.mul_nonneg s (normSq v) hs_nn (normSq_nonneg v)) hQ_le
  -- Bound s * ‖R11⁻¹ a‖₂² ≤ c1 * ‖a‖₂²
  have hp_bound : (s ⊠ normSq (matVec (cpqrR11Inv C) a)) ≼ (c1 ⊠ normSq a) := by
    have h1 := mul_le_mul_of_nonneg_right hs_le (normSq_nonneg (matVec (cpqrR11Inv C) a))
    have h2 := cpqr_sdd_R11Inv_norm_bound C hSDD hk_pos hpos a
    have h3 : (ofNat (n - k) ⊠ sq (cpqrDiag C ⟨k - 1, by omega⟩)) ⊠ normSq (matVec (cpqrR11Inv C) a) =
        ofNat (n - k) ⊠ (normSq (matVec (cpqrR11Inv C) a) ⊠ sq (cpqrDiag C ⟨k - 1, by omega⟩)) := by
      rw [F.mul_assoc, F.mul_comm (sq (cpqrDiag C ⟨k - 1, by omega⟩))]
    rw [h3] at h1
    have h4 := mul_le_mul_of_nonneg_left h2 (ofNat_nonneg (n - k))
    have h5 : ofNat (n - k) ⊠ (ofNat (k * (k + 1) / 2) ⊠ normSq a) = c1 ⊠ normSq a := by
      dsimp only [c1]
      rw [← F.mul_assoc, F.mul_comm (ofNat (n - k)), ← ofNat_mul]
    rw [h5] at h4
    exact F.le_trans _ _ _ h1 h4
  -- Bound s * ‖W v‖₂² ≤ c2 * Q
  have hq_bound : (s ⊠ normSq (matVec (cpqrW C) v)) ≼ (c2 ⊠ Q) := by
    have h1 := normSq_matVec_le_frob (cpqrW C) v
    have h2 := mul_le_mul_of_nonneg_right (cpqr_sdd_W_frob_bound C hSDD hpos) (normSq_nonneg v)
    have h3 := F.le_trans _ _ _ h1 h2
    have h4 := mul_le_mul_of_nonneg_left h3 hs_nn
    have h5 : s ⊠ (ofNat k ⊠ normSq v) = c2 ⊠ (s ⊠ normSq v) := by
      dsimp only [c2]; rw [← F.mul_assoc, F.mul_comm s, F.mul_assoc]
    rw [h5] at h4
    exact F.le_trans _ _ _ h4 (mul_le_mul_of_nonneg_left hQ_le (ofNat_nonneg k))
  -- Combine using normSq_vecSub_le_weighted on scaled vectors? Even simpler:
  -- s * ‖p - q‖₂² ≤ (c1 + c2) * (‖a‖₂² + Q) directly from s * ‖p - q‖₂² = ...
  have hsu_bound : (s ⊠ normSq u) ≼ ((c1 ⊞ c2) ⊠ (normSq a ⊞ Q)) := by
    rw [hu_eq, normSq_vecSub]
    -- Use normSq_vecSub_le_weighted on vectors! Wait: we want s * normSq (p - q) ≤ (c1 + c2)(P + Q)
    -- Multiply normSq_vecSub by s:
    let p := matVec (cpqrR11Inv C) a
    let q := matVec (cpqrW C) v
    change (s ⊠ ((normSq p ⊞ normSq q) ⊟ (ofNat 2 ⊠ dot p q))) ≼ ((c1 ⊞ c2) ⊠ (normSq a ⊞ Q))
    rw [mul_sub, F.left_distrib]
    have hRHS : (c1 ⊞ c2) ⊠ (normSq a ⊞ Q) = ((c1 ⊠ normSq a) ⊞ (c2 ⊠ Q)) ⊞ ((c1 ⊠ Q) ⊞ (c2 ⊠ normSq a)) := by
      rw [right_distrib, F.left_distrib, F.left_distrib, F.add_assoc (c1 ⊠ normSq a), F.add_assoc (c1 ⊠ normSq a)]
      congr 1
      rw [F.add_comm (c2 ⊠ Q) ((c1 ⊠ Q) ⊞ (c2 ⊠ normSq a)), ← F.add_assoc (c1 ⊠ Q)]
    rw [hRHS]
    have hcross : (⊖ (s ⊠ (ofNat 2 ⊠ dot p q))) ≼ ((c1 ⊠ Q) ⊞ (c2 ⊠ normSq a)) := by
      have hsum_nn : 𝟎 ≼ ((c1 ⊠ Q) ⊞ (c2 ⊠ normSq a)) := by
        have := add_le_add (F.mul_nonneg c1 Q (ofNat_nonneg _) hQ_nn) (F.mul_nonneg c2 (normSq a) (ofNat_nonneg _) (normSq_nonneg a))
        rw [F.zero_add] at this; exact this
      apply le_of_sq_le_sq hsum_nn
      have hsq_lhs : sq (⊖ (s ⊠ (ofNat 2 ⊠ dot p q))) = sq (ofNat 2) ⊠ (sq s ⊠ sq (dot p q)) := by
        unfold sq
        rw [neg_mul_neg]
        calc s ⊠ (ofNat 2 ⊠ dot p q) ⊠ (s ⊠ (ofNat 2 ⊠ dot p q))
            = (ofNat 2 ⊠ (s ⊠ dot p q)) ⊠ (ofNat 2 ⊠ (s ⊠ dot p q)) := by
                have h1 : s ⊠ (ofNat 2 ⊠ dot p q) = ofNat 2 ⊠ (s ⊠ dot p q) := by
                  rw [← F.mul_assoc, F.mul_comm s, F.mul_assoc]
                rw [h1]
          _ = (ofNat 2 ⊠ ofNat 2) ⊠ ((s ⊠ dot p q) ⊠ (s ⊠ dot p q)) := by
                rw [F.mul_assoc, ← F.mul_assoc (s ⊠ dot p q) (ofNat 2), F.mul_comm (s ⊠ dot p q) (ofNat 2),
                    F.mul_assoc (ofNat 2), ← F.mul_assoc]
          _ = (ofNat 2 ⊠ ofNat 2) ⊠ ((s ⊠ s) ⊠ (dot p q ⊠ dot p q)) := by
                congr 1
                rw [F.mul_assoc, ← F.mul_assoc (dot p q) s, F.mul_comm (dot p q) s,
                    F.mul_assoc s, ← F.mul_assoc]
      rw [hsq_lhs]
      have hcs := cauchy_schwarz_dot p q
      have hcs_s : (sq s ⊠ sq (dot p q)) ≼ ((s ⊠ normSq p) ⊠ (s ⊠ normSq q)) := by
        have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg s)
        have h2 : sq s ⊠ (normSq p ⊠ normSq q) = (s ⊠ normSq p) ⊠ (s ⊠ normSq q) := by
          unfold sq
          rw [F.mul_assoc s s, ← F.mul_assoc s (normSq p) (normSq q), F.mul_comm s (normSq p),
              F.mul_assoc (normSq p) s (normSq q), ← F.mul_assoc s (normSq p), F.mul_comm s (normSq p)]
        rw [h2] at h1; exact h1
      have hprod : ((s ⊠ normSq p) ⊠ (s ⊠ normSq q)) ≼ ((c1 ⊠ Q) ⊠ (c2 ⊠ normSq a)) := by
        have h1 := mul_le_mul hp_bound hq_bound (F.mul_nonneg s (normSq q) hs_nn (normSq_nonneg q))
          (F.mul_nonneg c1 (normSq a) (ofNat_nonneg _) (normSq_nonneg a))
        have h2 : (c1 ⊠ normSq a) ⊠ (c2 ⊠ Q) = (c1 ⊠ Q) ⊠ (c2 ⊠ normSq a) := by
          rw [F.mul_assoc, ← F.mul_assoc (normSq a) c2, F.mul_comm (normSq a) c2, F.mul_assoc c2,
              F.mul_comm (normSq a) Q, ← F.mul_assoc c2, F.mul_comm c2 Q, F.mul_assoc Q, ← F.mul_assoc]
        rw [h2] at h1; exact h1
      have hstep1 := mul_le_mul_of_nonneg_left (F.le_trans _ _ _ hcs_s hprod) (sq_nonneg (ofNat 2 : K))
      have hstep2 : (sq (ofNat 2) ⊠ ((c1 ⊠ Q) ⊠ (c2 ⊠ normSq a))) ≼ sq ((c1 ⊠ Q) ⊞ (c2 ⊠ normSq a)) := by
        let x0 : K := c1 ⊠ Q
        let y0 : K := c2 ⊠ normSq a
        change (sq (ofNat 2) ⊠ (x0 ⊠ y0)) ≼ sq (x0 ⊞ y0)
        have hsq_xy : sq (x0 ⊞ y0) = (sq x0 ⊞ sq y0) ⊞ (ofNat 2 ⊠ (x0 ⊠ y0)) := by
          unfold sq
          rw [ofNat_two, right_distrib, F.left_distrib, F.left_distrib, F.mul_comm y0 x0]
          rw [right_distrib, F.one_mul, F.add_assoc, F.add_assoc (x0 ⊠ x0)]
          congr 1
          rw [F.add_comm (y0 ⊠ y0) ((x0 ⊠ y0) ⊞ (x0 ⊠ y0)), ← F.add_assoc (x0 ⊠ y0)]
        rw [hsq_xy]
        have h2xy := two_mul_le_sq_add_sq x0 y0
        have hsum2 := add_le_add h2xy (F.le_refl (ofNat 2 ⊠ (x0 ⊠ y0)))
        have heq4 : sq (ofNat 2) ⊠ (x0 ⊠ y0) = (ofNat 2 ⊠ (x0 ⊠ y0)) ⊞ (ofNat 2 ⊠ (x0 ⊠ y0)) := by
          calc sq (ofNat 2) ⊠ (x0 ⊠ y0)
              = ((𝟏 ⊞ 𝟏) ⊠ ofNat 2) ⊠ (x0 ⊠ y0) := by unfold sq; rw [← ofNat_two]
            _ = (ofNat 2 ⊞ ofNat 2) ⊠ (x0 ⊠ y0) := by rw [right_distrib, F.one_mul]
            _ = (ofNat 2 ⊠ (x0 ⊠ y0)) ⊞ (ofNat 2 ⊠ (x0 ⊠ y0)) := right_distrib _ _ _
        rw [heq4]; exact hsum2
      exact F.le_trans _ _ _ hstep1 hstep2
    unfold sub
    exact add_le_add (add_le_add hp_bound hq_bound) hcross
  -- Add s * ‖v‖₂² ≤ 1 * (‖a‖₂² + Q)
  have hsv_bound : (s ⊠ normSq v) ≼ (𝟏 ⊠ (normSq a ⊞ Q)) := by
    rw [F.one_mul]
    have h1 := add_le_add (normSq_nonneg a) hQ_le
    rw [F.zero_add] at h1
    exact h1
  rw [F.left_distrib]
  have htot := add_le_add hsu_bound hsv_bound
  rw [← right_distrib] at htot
  have hmu : (c1 ⊞ c2) ⊞ 𝟏 = muSq n k := by
    dsimp only [c1, c2, muSq]
    rw [← ofNat_one, ← ofNat_add, ← ofNat_add]
    congr 1; omega
  rw [hmu] at htot
  exact htot

/-- Theorem 1 (Spectral-Norm CSSP Bound for SDD-Gram Matrices — ZERO SVD needed!):
    For any A ∈ K^{m×n} with SDD Gram matrix Aᵀ A, any k-step standard greedy CPQR factorization,
    and any rank ≤ k matrix B = X Y with ‖(A - B) z‖₂² ≤ η² ‖z‖₂² for all z,
    ‖(A - A_k) x‖₂² ≤ μ(n, k)² η² ‖x‖₂² for all x. -/
theorem cpqr_sdd_cssp_spectral {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n}
    (hk_pos : 0 < k) {A : Mat K m n} (hSDD : IsSDD (gram A))
    (C : CPQR A k hk hkn) {B : Mat K m n} (hB : HasRankLe B k)
    {etaSq : K} (heta_nn : 𝟎 ≼ etaSq)
    (hB_err : ∀ z : Vec K n, normSq (matVec (matSub A B) z) ≼ (etaSq ⊠ normSq z)) :
    ∀ x : Vec K n, normSq (matVec (matSub A (cpqrApprox C)) x) ≼ ((muSq n k ⊠ etaSq) ⊠ normSq x) := by
  intro x
  let rkk := cpqrDiag C ⟨k - 1, by omega⟩
  by_cases hrkk0 : rkk = 𝟎
  · -- Degenerate case: r_{kk} = 0 implies R22 = 0, so residual is 0
    rw [cpqr_normSq_residual C x]
    have hR22_0 : frobNormSq (cpqrR22 C) ≼ 𝟎 := by
      have hb := cpqr_R22_frob_bound C hk_pos
      change frobNormSq (cpqrR22 C) ≼ (ofNat (n - k) ⊠ sq rkk) at hb
      rw [hrkk0] at hb
      unfold sq at hb
      rw [mul_zero, mul_zero] at hb
      exact hb
    have hnorm0 : normSq (matVec (cpqrR22 C) (vecBot k hkn (fun j => x (C.perm j)))) ≼ 𝟎 := by
      have h1 := normSq_matVec_le_frob (cpqrR22 C) (vecBot k hkn (fun j => x (C.perm j)))
      have h2 := mul_le_mul_of_nonneg_right hR22_0 (normSq_nonneg (vecBot k hkn (fun j => x (C.perm j))))
      rw [zero_mul] at h2
      exact F.le_trans _ _ _ h1 h2
    have hrhs_nn : 𝟎 ≼ ((muSq n k ⊠ etaSq) ⊠ normSq x) :=
      F.mul_nonneg _ _ (F.mul_nonneg _ _ (ofNat_nonneg _) heta_nn) (normSq_nonneg x)
    exact F.le_trans _ _ _ hnorm0 hrhs_nn
  · -- Non-degenerate case: all pivots r_{ii} > 0
    have hrkk_pos : 𝟎 ≺ rkk := ⟨C.diag_nonneg ⟨k - 1, by omega⟩, Ne.symm hrkk0⟩
    have hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i := by
      intro i
      refine ⟨C.diag_nonneg i, ?_⟩
      intro h0
      have hsq := cpqr_diag_sq_antitone C i ⟨k - 1, by omega⟩ (by simp only []; omega)
      rw [← h0] at hsq
      unfold sq at hsq
      rw [mul_zero] at hsq
      have hpos_sq := mul_pos hrkk_pos hrkk_pos
      exact hpos_sq.2 (F.le_antisymm 𝟎 (sq rkk) hpos_sq.1 hsq)
    rw [cpqr_normSq_residual C x]
    let v : Vec K (n - k) := vecBot k hkn (fun j => x (C.perm j))
    have hv_le_x : normSq v ≼ normSq x := by
      rw [← normSq_perm C.perm C.permInv C.perm_left C.perm_right x]
      unfold normSq
      rw [finSum_split k hkn]
      have htop_nn : 𝟎 ≼ finSum k (fun i => sq (x (C.perm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩))) :=
        finSum_nonneg (fun _ => sq_nonneg _)
      have h1 := add_le_add htop_nn (F.le_refl (normSq v))
      rw [F.zero_add] at h1
      exact h1
    by_cases hv0 : normSq v = 𝟎
    · have h1 := normSq_matVec_le_frob (cpqrR22 C) v
      rw [hv0, mul_zero] at h1
      have hrhs_nn : 𝟎 ≼ ((muSq n k ⊠ etaSq) ⊠ normSq x) :=
        F.mul_nonneg _ _ (F.mul_nonneg _ _ (ofNat_nonneg _) heta_nn) (normSq_nonneg x)
      exact F.le_trans _ _ _ h1 hrhs_nn
    · have hv_pos : 𝟎 ≺ normSq v := ⟨normSq_nonneg v, Ne.symm hv0⟩
      -- Construct k × (k + 1) matrix from Y of B = X Y
      rcases hB with ⟨X, Y, hB_eq⟩
      let M : Mat K k (k + 1) := fun r c =>
        if h : c.val < k then Y r (C.perm ⟨c.val, Nat.lt_of_lt_of_le h hkn⟩)
        else finSum (n - k) (fun j => Y r (C.perm ⟨k + j.val, by omega⟩) ⊠ v j)
      rcases exists_nonzero_ker_of_lt (Nat.lt_succ_self k) M with ⟨w, hwne, hwker⟩
      let u : Vec K k := fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let t : K := w (Fin.last k)
      let tv : Vec K (n - k) := vecScale t v
      let z : Vec K n := fun j => vecJoin k hkn u tv (C.permInv j)
      -- Show normSq z > 0
      have hz_norm : normSq z = normSq u ⊞ (sq t ⊠ normSq v) := by
        rw [← normSq_perm C.perm C.permInv C.perm_left C.perm_right z]
        have hzp : (fun j => z (C.perm j)) = vecJoin k hkn u tv := by
          funext j; dsimp only [z]; rw [C.perm_left j]
        rw [hzp, normSq_vecJoin hkn u tv]
        congr 1
        dsimp only [tv]
        unfold normSq vecScale
        rw [← finSum_mul_left]
        apply finSum_congr; intro j; unfold sq
        rw [F.mul_assoc, ← F.mul_assoc (v j) t, F.mul_comm (v j) t, F.mul_assoc t, ← F.mul_assoc]
      have hz_pos : 𝟎 ≺ normSq z := by
        rw [hz_norm]
        rcases hwne with ⟨j0, hj0⟩
        by_cases hlt : j0.val < k
        · have hu_pos : 𝟎 ≺ normSq u := normSq_pos_of_exists_ne_zero u ⟨⟨j0.val, hlt⟩, hj0⟩
          exact add_pos_of_pos_of_nonneg hu_pos (F.mul_nonneg _ _ (sq_nonneg t) (normSq_nonneg v))
        · have hlast : j0 = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
          subst hlast
          have ht_sq : 𝟎 ≺ sq t := ⟨sq_nonneg t, fun h0 => by
            rcases mul_eq_zero h0.symm with h | h <;> exact hj0 h⟩
          rw [F.add_comm]
          exact add_pos_of_pos_of_nonneg (mul_pos ht_sq hv_pos) (normSq_nonneg u)
      -- Show B z = 0
      have hYz : matVec Y z = vecZero k := by
        funext r
        unfold matVec vecZero
        rw [← finSum_perm C.perm C.permInv C.perm_left C.perm_right (fun j => Y r j ⊠ z j)]
        rw [finSum_split k hkn]
        have hleft : finSum k (fun i => Y r (C.perm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩) ⊠ z (C.perm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkn⟩)) =
            finSum k (fun i => M r i.castSucc ⊠ w i.castSucc) := by
          apply finSum_congr; intro i
          dsimp only [M, z, vecJoin, u, Fin.castSucc]
          rw [C.perm_left]
          simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]
          congr 1
        have hright : finSum (n - k) (fun j => Y r (C.perm ⟨k + j.val, by omega⟩) ⊠ z (C.perm ⟨k + j.val, by omega⟩)) =
            M r (Fin.last k) ⊠ w (Fin.last k) := by
          dsimp only [M, Fin.last]
          have hnot : ¬ (k < k) := Nat.lt_irrefl k
          simp only [hnot, ↓reduceDIte]
          rw [← finSum_mul_right]
          apply finSum_congr; intro j
          dsimp only [z, vecJoin, tv, vecScale, t]
          rw [C.perm_left]
          have hnot2 : ¬ (k + j.val < k) := by omega
          simp only [hnot2, ↓reduceDIte]
          have heq_idx : (⟨k + j.val - k, by omega⟩ : Fin (n - k)) = j := Fin.ext (by simp only []; omega)
          rw [heq_idx, F.mul_assoc, F.mul_comm (v j)]
          rfl
        rw [hleft, hright]
        exact congrFun hwker r
      have hBz : matVec B z = vecZero m := by
        rw [hB_eq, matVec_matMul, hYz]
        funext i; unfold matVec vecZero
        apply finSum_eq_zero; intro r; exact mul_zero _
      have hABz : matVec (matSub A B) z = matVec A z := by
        funext i
        have h0 := congrFun hBz i
        unfold matVec vecZero at h0
        unfold matVec matSub
        have hsub : finSum n (fun j => (A i j ⊟ B i j) ⊠ z j) =
            finSum n (fun j => A i j ⊠ z j) ⊟ finSum n (fun j => B i j ⊠ z j) := by
          rw [← finSum_sub]; apply finSum_congr; intro j; exact sub_mul _ _ _
        rw [hsub, h0, sub_zero]
      -- Apply cpqr_sdd_core_ineq with s = normSq (R22 v) / normSq v and Q = sq t * normSq (R22 v)
      let s : K := normSq (matVec (cpqrR22 C) v) ⊘ normSq v
      have hs_nn : 𝟎 ≼ s := div_nonneg (normSq_nonneg _) hv_pos.1
      have hs_le : s ≼ (ofNat (n - k) ⊠ sq rkk) := by
        rw [div_le_iff hv_pos]
        have h1 := normSq_matVec_le_frob (cpqrR22 C) v
        have h2 := mul_le_mul_of_nonneg_right (cpqr_R22_frob_bound C hk_pos) (normSq_nonneg v)
        exact F.le_trans _ _ _ h1 h2
      have htv_norm : normSq tv = sq t ⊠ normSq v := by
        unfold normSq tv vecScale
        rw [← finSum_mul_left]
        apply finSum_congr; intro j; unfold sq
        rw [F.mul_assoc, ← F.mul_assoc (v j) t, F.mul_comm (v j) t, F.mul_assoc t, ← F.mul_assoc]
      have hR22_tv : normSq (matVec (cpqrR22 C) tv) = sq t ⊠ normSq (matVec (cpqrR22 C) v) := by
        have hsc : matVec (cpqrR22 C) tv = vecScale t (matVec (cpqrR22 C) v) := by
          funext i; unfold matVec tv vecScale
          rw [← finSum_mul_left]
          apply finSum_congr; intro j
          rw [← F.mul_assoc, F.mul_comm (cpqrR22 C i j) t, F.mul_assoc]
        rw [hsc]
        unfold normSq vecScale
        rw [← finSum_mul_left]
        apply finSum_congr; intro i; unfold sq
        rw [F.mul_assoc, ← F.mul_assoc _ t, F.mul_comm _ t, F.mul_assoc t, ← F.mul_assoc]
      have hQ_eq : s ⊠ normSq tv = normSq (matVec (cpqrR22 C) tv) := by
        rw [htv_norm, hR22_tv]
        dsimp only [s]
        rw [← F.mul_assoc, F.mul_comm (normSq (matVec (cpqrR22 C) v) ⊘ normSq v) (sq t),
            F.mul_assoc, div_mul_cancel (Ne.symm hv_pos.2)]
      have hcore := cpqr_sdd_core_ineq C hSDD hk_pos hpos u tv s (normSq (matVec (cpqrR22 C) tv))
        hs_nn hs_le (by rw [hQ_eq]; exact F.le_refl _)
      rw [← cpqr_normSq_A_split C u tv] at hcore
      have hz_eq2 : normSq u ⊞ normSq tv = normSq z := by rw [hz_norm, htv_norm]
      rw [hz_eq2] at hcore
      have hAz_err := hB_err z
      rw [hABz] at hAz_err
      have hcomb := F.le_trans _ _ _ hcore (mul_le_mul_of_nonneg_left hAz_err (ofNat_nonneg _))
      rw [← F.mul_assoc] at hcomb
      have hs_le_eta : s ≼ (muSq n k ⊠ etaSq) := le_of_mul_le_mul_right hcomb hz_pos
      have hfinal := (div_le_iff hv_pos).mp hs_le_eta
      exact F.le_trans _ _ _ hfinal (mul_le_mul_of_nonneg_left hv_le_x
        (F.mul_nonneg _ _ (ofNat_nonneg _) heta_nn))

/-! ### Singular Value Decomposition (SVD) & All Four RRQR Bounds + Frobenius CSSP -/

structure SVD {m n : Nat} (M : Mat K m n) where
  U : Mat K m m
  V : Mat K n n
  U_ortho : IsOrtho U
  V_ortho : IsOrtho V
  sv : Fin (min m n) → K
  sv_nonneg : ∀ i, 𝟎 ≼ sv i
  sv_antitone : ∀ i j : Fin (min m n), i.val ≤ j.val → sv j ≼ sv i
  decomp : ∀ (i : Fin m) (j : Fin n),
    M i j = finSum (min m n) (fun t => U i ⟨t.val, by omega⟩ ⊠ sv t ⊠ V j ⟨t.val, by omega⟩)

/-- SVD action on vectors: ‖M x‖₂² = ∑_{t < min m n} σ_t² (Vᵀ x)_t². -/
theorem svd_normSq_matVec {m n : Nat} {M : Mat K m n} (S : SVD M) (x : Vec K n) :
    normSq (matVec M x) =
    finSum (min m n) (fun t => sq (S.sv t) ⊠ sq (matVec (transpose S.V) x ⟨t.val, by omega⟩)) := by
  let y : Vec K m := fun r =>
    if h : r.val < min m n then S.sv ⟨r.val, h⟩ ⊠ matVec (transpose S.V) x ⟨r.val, by omega⟩ else 𝟎
  have hMx : matVec M x = matVec S.U y := by
    funext i
    unfold matVec
    have h1 : finSum n (fun j => M i j ⊠ x j) =
        finSum n (fun j => finSum (min m n) (fun t => (S.U i ⟨t.val, by omega⟩ ⊠ S.sv t) ⊠ (S.V j ⟨t.val, by omega⟩ ⊠ x j))) := by
      apply finSum_congr; intro j
      rw [S.decomp i j, ← finSum_mul_right]
      apply finSum_congr; intro t; exact F.mul_assoc _ _ _
    rw [h1, finSum_swap]
    have h2 : finSum (min m n) (fun t => finSum n (fun j => (S.U i ⟨t.val, by omega⟩ ⊠ S.sv t) ⊠ (S.V j ⟨t.val, by omega⟩ ⊠ x j))) =
        finSum (min m n) (fun t => S.U i ⟨t.val, by omega⟩ ⊠ (S.sv t ⊠ matVec (transpose S.V) x ⟨t.val, by omega⟩)) := by
      apply finSum_congr; intro t
      rw [finSum_mul_left, F.mul_assoc]
      rfl
    rw [h2]
    symm
    rw [finSum_split (min m n) (Nat.min_le_left m n)]
    have htail0 : finSum (m - min m n) (fun r => S.U i ⟨min m n + r.val, by omega⟩ ⊠ y ⟨min m n + r.val, by omega⟩) = 𝟎 := by
      apply finSum_eq_zero; intro r
      dsimp only [y]
      have hnot : ¬ (min m n + r.val < min m n) := by omega
      simp only [hnot, ↓reduceDIte, mul_zero]
    rw [htail0, add_zero]
    apply finSum_congr; intro t
    dsimp only [y]
    simp only [t.isLt, ↓reduceDIte]
  rw [hMx, normSq_ortho S.U_ortho]
  unfold normSq
  rw [finSum_split (min m n) (Nat.min_le_left m n)]
  have htail0 : finSum (m - min m n) (fun r => sq (y ⟨min m n + r.val, by omega⟩)) = 𝟎 := by
    apply finSum_eq_zero; intro r
    dsimp only [y]
    have hnot : ¬ (min m n + r.val < min m n) := by omega
    simp only [hnot, ↓reduceDIte]; unfold sq; exact mul_zero 𝟎
  rw [htail0, add_zero]
  apply finSum_congr; intro t
  dsimp only [y]
  simp only [t.isLt, ↓reduceDIte]
  unfold sq
  rw [F.mul_assoc, ← F.mul_assoc (matVec (transpose S.V) x _) (S.sv t),
      F.mul_comm (matVec (transpose S.V) x _) (S.sv t), F.mul_assoc (S.sv t), ← F.mul_assoc]

/-- SVD transpose action on vectors: ‖Mᵀ w‖₂² = ∑_{t < min m n} σ_t² (Uᵀ w)_t². -/
theorem svd_normSq_matVecT {m n : Nat} {M : Mat K m n} (S : SVD M) (w : Vec K m) :
    normSq (matVec (transpose M) w) =
    finSum (min m n) (fun t => sq (S.sv t) ⊠ sq (matVec (transpose S.U) w ⟨t.val, by omega⟩)) := by
  let ST : SVD (transpose M) := {
    U := S.V
    V := S.U
    U_ortho := S.V_ortho
    V_ortho := S.U_ortho
    sv := fun t => S.sv ⟨t.val, by omega⟩
    sv_nonneg := fun t => S.sv_nonneg ⟨t.val, by omega⟩
    sv_antitone := fun i j hij => S.sv_antitone ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    decomp := fun j i => by
      unfold transpose
      rw [S.decomp i j]
      have hmin : min m n = min n m := Nat.min_comm m n
      rw [finSum_cast hmin]
      apply finSum_congr; intro t
      rw [F.mul_comm (S.U i _), F.mul_assoc (S.sv _), F.mul_comm (S.U i _) (S.V j _), ← F.mul_assoc, F.mul_comm (S.sv _)]
  }
  have h := svd_normSq_matVec ST w
  rw [h]
  have hmin : min n m = min m n := Nat.min_comm n m
  rw [finSum_cast hmin]

/-- Frobenius norm squared equals sum of squared singular values. -/
theorem svd_frobNormSq {m n : Nat} {M : Mat K m n} (S : SVD M) :
    frobNormSq M = finSum (min m n) (fun t => sq (S.sv t)) := by
  rw [← frobNormSq_ortho_right M S.V_ortho]
  rw [frobNormSq_eq_sum_col_normSq]
  have hcol : ∀ j : Fin n, normSq (fun i => matMul M S.V i j) =
      if h : j.val < min m n then sq (S.sv ⟨j.val, h⟩) else 𝟎 := by
    intro j
    have hvec : (fun i => matMul M S.V i j) = matVec M (fun r => S.V r j) := rfl
    rw [hvec, svd_normSq_matVec S]
    have hVtV : ∀ t : Fin (min m n), matVec (transpose S.V) (fun r => S.V r j) ⟨t.val, by omega⟩ =
        if (⟨t.val, by omega⟩ : Fin n) = j then 𝟏 else 𝟎 := by
      intro t
      exact congrFun (congrFun S.V_ortho.1 ⟨t.val, by omega⟩) j
    by_cases hlt : j.val < min m n
    · simp only [hlt, ↓reduceDIte]
      rw [finSum_single ⟨j.val, hlt⟩]
      · rw [hVtV ⟨j.val, hlt⟩]; simp [sq, mul_one]
      · intro t ht
        rw [hVtV t]
        have hne : (⟨t.val, by omega⟩ : Fin n) ≠ j := fun h => ht (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hne, sq, mul_zero]
    · simp only [hlt, ↓reduceDIte]
      apply finSum_eq_zero; intro t
      rw [hVtV t]
      have hne : (⟨t.val, by omega⟩ : Fin n) ≠ j := fun h => hlt (by have hv := congrArg Fin.val h; simp only [] at hv; omega)
      simp [hne, sq, mul_zero]
  rw [finSum_congr hcol, finSum_split (min m n) (Nat.min_le_right m n)]
  have htail0 : finSum (n - min m n) (fun j => if h : min m n + j.val < min m n then sq (S.sv ⟨min m n + j.val, h⟩) else 𝟎) = 𝟎 := by
    apply finSum_eq_zero; intro j
    have hnot : ¬ (min m n + j.val < min m n) := by omega
    simp [hnot]
  rw [htail0, add_zero]
  apply finSum_congr; intro t
  simp only [t.isLt, ↓reduceDIte]

/-- Courant-Fischer lower bound: if x = ∑_{t ≤ i} c_t v_t, then σ_i² ‖x‖₂² ≤ ‖M x‖₂². -/
theorem svd_cf_lower {m n : Nat} {M : Mat K m n} (S : SVD M)
    (i : Fin (min m n)) (c : Vec K (i.val + 1)) :
    let x : Vec K n := fun r => finSum (i.val + 1) (fun t => S.V r ⟨t.val, by omega⟩ ⊠ c t)
    (sq (S.sv i) ⊠ normSq x) ≼ normSq (matVec M x) ∧ normSq x = normSq c := by
  let x : Vec K n := fun r => finSum (i.val + 1) (fun t => S.V r ⟨t.val, by omega⟩ ⊠ c t)
  let cPad : Vec K n := fun r => if h : r.val < i.val + 1 then c ⟨r.val, h⟩ else 𝟎
  have hx_eq : x = matVec S.V cPad := by
    funext r
    unfold matVec
    rw [finSum_split (i.val + 1) (by omega : i.val + 1 ≤ n)]
    have htail0 : finSum (n - (i.val + 1)) (fun j => S.V r ⟨i.val + 1 + j.val, by omega⟩ ⊠ cPad ⟨i.val + 1 + j.val, by omega⟩) = 𝟎 := by
      apply finSum_eq_zero; intro j
      dsimp only [cPad]
      have hnot : ¬ (i.val + 1 + j.val < i.val + 1) := by omega
      simp [hnot, mul_zero]
    rw [htail0, add_zero]
    apply finSum_congr; intro t
    dsimp only [cPad]
    simp only [t.isLt, ↓reduceDIte]
  have hVtx : matVec (transpose S.V) x = cPad := by
    rw [hx_eq, ← matVec_matMul, S.V_ortho.1, matVec_id]
  have hx_norm : normSq x = normSq c := by
    rw [hx_eq, normSq_ortho S.V_ortho]
    unfold normSq
    rw [finSum_split (i.val + 1) (by omega : i.val + 1 ≤ n)]
    have htail0 : finSum (n - (i.val + 1)) (fun j => sq (cPad ⟨i.val + 1 + j.val, by omega⟩)) = 𝟎 := by
      apply finSum_eq_zero; intro j
      dsimp only [cPad]
      have hnot : ¬ (i.val + 1 + j.val < i.val + 1) := by omega
      simp [hnot, sq, mul_zero]
    rw [htail0, add_zero]
    apply finSum_congr; intro t
    dsimp only [cPad]; simp only [t.isLt, ↓reduceDIte]
  refine ⟨?_, hx_norm⟩
  rw [svd_normSq_matVec S x, hVtx, hx_norm]
  rw [finSum_split (i.val + 1) (by omega : i.val + 1 ≤ min m n)]
  have htail_nn : 𝟎 ≼ finSum (min m n - (i.val + 1)) (fun j =>
      sq (S.sv ⟨i.val + 1 + j.val, by omega⟩) ⊠ sq (cPad ⟨i.val + 1 + j.val, by omega⟩)) :=
    finSum_nonneg (fun _ => F.mul_nonneg _ _ (sq_nonneg _) (sq_nonneg _))
  have hhead : (sq (S.sv i) ⊠ normSq c) ≼
      finSum (i.val + 1) (fun t => sq (S.sv ⟨t.val, by omega⟩) ⊠ sq (cPad ⟨t.val, by omega⟩)) := by
    unfold normSq
    rw [← finSum_mul_left]
    apply finSum_le; intro t
    dsimp only [cPad]; simp only [t.isLt, ↓reduceDIte]
    have hsv_le : S.sv i ≼ S.sv ⟨t.val, by omega⟩ := S.sv_antitone ⟨t.val, by omega⟩ i (by simp only []; omega)
    have hsq_le : sq (S.sv i) ≼ sq (S.sv ⟨t.val, by omega⟩) :=
      mul_le_mul hsv_le hsv_le (S.sv_nonneg i) (S.sv_nonneg _)
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (c t))
  have hadd := add_le_add hhead htail_nn
  rw [add_zero] at hadd
  exact hadd

/-- Courant-Fischer upper bound: if (Vᵀ x)_t = 0 for all t < i, then ‖M x‖₂² ≤ σ_i² ‖x‖₂². -/
theorem svd_cf_upper {m n : Nat} {M : Mat K m n} (S : SVD M)
    (i : Fin (min m n)) (x : Vec K n)
    (horth : ∀ t : Fin i.val, matVec (transpose S.V) x ⟨t.val, by omega⟩ = 𝟎) :
    normSq (matVec M x) ≼ (sq (S.sv i) ⊠ normSq x) := by
  rw [svd_normSq_matVec S x]
  have hVt_norm : normSq (matVec (transpose S.V) x) = normSq x :=
    normSq_ortho ⟨S.V_ortho.2, S.V_ortho.1⟩ x
  rw [← hVt_norm]
  rw [finSum_split i.val (Nat.le_of_lt i.isLt)]
  have hhead0 : finSum i.val (fun t => sq (S.sv ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt i.isLt)⟩) ⊠
      sq (matVec (transpose S.V) x ⟨t.val, by omega⟩)) = 𝟎 := by
    apply finSum_eq_zero; intro t
    rw [horth t]; unfold sq; rw [mul_zero, mul_zero]
  rw [hhead0, F.zero_add]
  have htail_le : finSum (min m n - i.val) (fun j =>
        sq (S.sv ⟨i.val + j.val, by omega⟩) ⊠ sq (matVec (transpose S.V) x ⟨i.val + j.val, by omega⟩)) ≼
      (sq (S.sv i) ⊠ finSum (min m n - i.val) (fun j => sq (matVec (transpose S.V) x ⟨i.val + j.val, by omega⟩))) := by
    rw [← finSum_mul_left]
    apply finSum_le; intro j
    have hsv_le : S.sv ⟨i.val + j.val, by omega⟩ ≼ S.sv i := S.sv_antitone i ⟨i.val + j.val, by omega⟩ (by simp only []; omega)
    have hsq_le : sq (S.sv ⟨i.val + j.val, by omega⟩) ≼ sq (S.sv i) :=
      mul_le_mul hsv_le hsv_le (S.sv_nonneg _) (S.sv_nonneg i)
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hsum_le : finSum (min m n - i.val) (fun j => sq (matVec (transpose S.V) x ⟨i.val + j.val, by omega⟩)) ≼
      normSq (matVec (transpose S.V) x) := by
    unfold normSq
    rw [finSum_split (min m n) (Nat.min_le_right m n), finSum_split i.val (Nat.le_of_lt i.isLt)]
    have h1 := add_le_add (finSum_nonneg (fun t : Fin i.val => sq_nonneg (matVec (transpose S.V) x ⟨t.val, by omega⟩)))
      (F.le_refl (finSum (min m n - i.val) (fun j => sq (matVec (transpose S.V) x ⟨i.val + j.val, by omega⟩))))
    rw [F.zero_add] at h1
    have h2 := add_le_add h1 (finSum_nonneg (fun j : Fin (n - min m n) => sq_nonneg (matVec (transpose S.V) x ⟨min m n + j.val, by omega⟩)))
    rw [add_zero] at h2
    exact h2
  exact F.le_trans _ _ _ htail_le (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _))

/-- Eckart-Young / Weyl singular value interlacing for any rank ≤ k perturbation:
    σ_{k+i}(A) ≤ σ_i(A - B) for any B with HasRankLe B k. -/
theorem svd_rank_le_interlacing {m n k : Nat} {A B : Mat K m n}
    (SA : SVD A) (SE : SVD (matSub A B)) (hB : HasRankLe B k)
    (i : Fin (min m n - k)) :
    SA.sv ⟨k + i.val, by omega⟩ ≼ SE.sv ⟨i.val, by omega⟩ := by
  rcases hB with ⟨X, Y, hB_eq⟩
  -- Find nonzero c ∈ K^{k+i+1} such that x = ∑_{t ≤ k+i} c_t v_t(A) satisfies:
  -- (1) Y x = 0 (k equations), and (2) (V_Eᵀ x)_t = 0 for t < i (i equations)
  -- Total equations: k + i < k + i + 1!
  let M : Mat K (k + i.val) (k + i.val + 1) := fun r c =>
    if hr : r.val < k then
      finSum n (fun s => Y ⟨r.val, hr⟩ s ⊠ SA.V s ⟨c.val, by omega⟩)
    else
      finSum n (fun s => SE.V s ⟨r.val - k, by omega⟩ ⊠ SA.V s ⟨c.val, by omega⟩)
  rcases exists_nonzero_ker_of_lt (Nat.lt_succ_self (k + i.val)) M with ⟨c, hcne, hcker⟩
  let x : Vec K n := fun s => finSum (k + i.val + 1) (fun t => SA.V s ⟨t.val, by omega⟩ ⊠ c t)
  have ⟨hlow, hxnorm⟩ := svd_cf_lower SA ⟨k + i.val, by omega⟩ c
  have hx_pos : 𝟎 ≺ normSq x := by rw [hxnorm]; exact normSq_pos_of_exists_ne_zero c hcne
  -- Show Y x = 0
  have hYx : matVec Y x = vecZero k := by
    funext r
    unfold matVec vecZero
    have h1 : finSum n (fun s => Y r s ⊠ x s) =
        finSum (k + i.val + 1) (fun t => M ⟨r.val, by omega⟩ t ⊠ c t) := by
      have hsw : finSum n (fun s => Y r s ⊠ finSum (k + i.val + 1) (fun t => SA.V s ⟨t.val, by omega⟩ ⊠ c t)) =
          finSum n (fun s => finSum (k + i.val + 1) (fun t => Y r s ⊠ (SA.V s ⟨t.val, by omega⟩ ⊠ c t))) :=
        finSum_congr (fun s => (finSum_mul_left _ _).symm)
      rw [hsw, finSum_swap]
      apply finSum_congr; intro t
      dsimp only [M]
      simp only [r.isLt, ↓reduceDIte]
      rw [← finSum_mul_right]
      apply finSum_congr; intro s; exact (F.mul_assoc _ _ _).symm
    rw [h1]
    exact congrFun hcker ⟨r.val, by omega⟩
  have hBx : matVec B x = vecZero m := by
    rw [hB_eq, matVec_matMul, hYx]
    funext r; unfold matVec vecZero; apply finSum_eq_zero; intro j; exact mul_zero _
  have hEx : matVec (matSub A B) x = matVec A x := by
    funext r
    have h0 := congrFun hBx r
    unfold matVec vecZero at h0
    unfold matVec matSub
    have hsub : finSum n (fun j => (A r j ⊟ B r j) ⊠ x j) =
        finSum n (fun j => A r j ⊠ x j) ⊟ finSum n (fun j => B r j ⊠ x j) := by
      rw [← finSum_sub]; apply finSum_congr; intro j; exact sub_mul _ _ _
    rw [hsub, h0, sub_zero]
  -- Show (V_Eᵀ x)_t = 0 for t < i
  have horth : ∀ t : Fin i.val, matVec (transpose SE.V) x ⟨t.val, by omega⟩ = 𝟎 := by
    intro t
    unfold matVec transpose
    have h1 : finSum n (fun s => SE.V s ⟨t.val, by omega⟩ ⊠ x s) =
        finSum (k + i.val + 1) (fun l => M ⟨k + t.val, by omega⟩ l ⊠ c l) := by
      have hsw : finSum n (fun s => SE.V s ⟨t.val, by omega⟩ ⊠ finSum (k + i.val + 1) (fun l => SA.V s ⟨l.val, by omega⟩ ⊠ c l)) =
          finSum n (fun s => finSum (k + i.val + 1) (fun l => SE.V s ⟨t.val, by omega⟩ ⊠ (SA.V s ⟨l.val, by omega⟩ ⊠ c l))) :=
        finSum_congr (fun s => (finSum_mul_left _ _).symm)
      rw [hsw, finSum_swap]
      apply finSum_congr; intro l
      dsimp only [M]
      have hnot : ¬ (k + t.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
      rw [← finSum_mul_right]
      apply finSum_congr; intro s
      have heq_idx : (⟨k + t.val - k, by omega⟩ : Fin n) = ⟨t.val, by omega⟩ := Fin.ext (by simp only []; omega)
      rw [heq_idx]; exact (F.mul_assoc _ _ _).symm
    rw [h1]
    exact congrFun hcker ⟨k + t.val, by omega⟩
  have hup := svd_cf_upper SE ⟨i.val, by omega⟩ x horth
  rw [hEx] at hup
  have hsq := le_of_mul_le_mul_right (F.le_trans _ _ _ hlow hup) hx_pos
  exact le_of_sq_le_sq (SE.sv_nonneg _) hsq

/-- cpqrApprox C explicitly has rank ≤ k. -/
theorem cpqrApprox_hasRankLe {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n} {A : Mat K m n}
    (C : CPQR A k hk hkn) : HasRankLe (cpqrApprox C) k := by
  refine ⟨fun i t => C.Q i ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩,
          fun t j => C.R ⟨t.val, Nat.lt_of_lt_of_le t.isLt hk⟩ (C.permInv j), ?_⟩
  funext i j
  unfold cpqrApprox matMul cpqrRk
  rw [finSum_split k hk]
  have htail0 : finSum (m - k) (fun t => C.Q i ⟨k + t.val, by omega⟩ ⊠ (if k + t.val < k then C.R ⟨k + t.val, by omega⟩ (C.permInv j) else 𝟎)) = 𝟎 := by
    apply finSum_eq_zero; intro t
    have hnot : ¬ (k + t.val < k) := by omega
    simp [hnot, mul_zero]
  rw [htail0, add_zero]
  apply finSum_congr; intro t
  simp only [t.isLt, ↓reduceIte]

/-- Theorem 2 (All Four RRQR Singular Value Bounds (eq:RRQR1)-(eq:RRQR2) for SDD-Gram Matrices):
    For any A ∈ K^{m×n} with SDD Gram matrix Aᵀ A, any k-step standard greedy CPQR factorization
    (1 ≤ k ≤ min(m, n)), and SVDs of A, A_k, A - A_k:
    (1) σ_i(A_k) ≤ σ_i(A)                                    for all i < k,
    (2) σ_i(A)² ≤ μ(n, k)² · σ_i(A_k)²                       for all i < k,
    (3) σ_{k+i}(A) ≤ σ_i(A - A_k)                            for all i < min(m, n) - k,
    (4) σ_i(A - A_k)² ≤ μ(n, k)² · σ_{k+i}(A)²               for all i < min(m, n) - k. -/
theorem cpqr_sdd_rrqr {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n}
    (hk_pos : 0 < k) {A : Mat K m n} (hSDD : IsSDD (gram A))
    (C : CPQR A k hk hkn)
    (SA : SVD A) (SAk : SVD (cpqrApprox C)) (SRem : SVD (matSub A (cpqrApprox C))) :
    (∀ i : Fin k, SAk.sv ⟨i.val, by omega⟩ ≼ SA.sv ⟨i.val, by omega⟩) ∧
    (∀ i : Fin k, sq (SA.sv ⟨i.val, by omega⟩) ≼ (muSq n k ⊠ sq (SAk.sv ⟨i.val, by omega⟩))) ∧
    (∀ i : Fin (min m n - k), SA.sv ⟨k + i.val, by omega⟩ ≼ SRem.sv ⟨i.val, by omega⟩) ∧
    (∀ i : Fin (min m n - k), sq (SRem.sv ⟨i.val, by omega⟩) ≼ (muSq n k ⊠ sq (SA.sv ⟨k + i.val, by omega⟩))) := by
  -- Helper: ‖A x‖₂² = ‖A_k x‖₂² + ‖(A - A_k) x‖₂² (Pythagorean orthogonal projection!)
  have hpyth : ∀ x : Vec K n,
      normSq (matVec A x) = normSq (matVec (cpqrApprox C) x) ⊞ normSq (matVec (matSub A (cpqrApprox C)) x) := by
    intro x
    rw [cpqr_matVec_A C x, cpqr_matVec_approx C x, cpqr_matVec_residual C x,
        normSq_ortho C.Q_ortho, normSq_ortho C.Q_ortho, normSq_ortho C.Q_ortho]
    unfold normSq
    rw [finSum_split k hk, finSum_split k hk, finSum_split k hk]
    have hRk_bot : finSum (m - k) (fun r => sq (matVec (cpqrRk C) (fun j => x (C.perm j)) ⟨k + r.val, by omega⟩)) = 𝟎 := by
      apply finSum_eq_zero; intro r
      have h0 : matVec (cpqrRk C) (fun j => x (C.perm j)) ⟨k + r.val, by omega⟩ = 𝟎 := by
        unfold matVec cpqrRk; apply finSum_eq_zero; intro j
        have hnot : ¬ (k + r.val < k) := by omega
        simp [hnot, zero_mul]
      rw [h0]; unfold sq; exact mul_zero 𝟎
    have hRrem_top : finSum k (fun r => sq (matVec (cpqrRrem C) (fun j => x (C.perm j)) ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩)) = 𝟎 := by
      apply finSum_eq_zero; intro r
      have h0 : matVec (cpqrRrem C) (fun j => x (C.perm j)) ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ = 𝟎 := by
        unfold matVec cpqrRrem; apply finSum_eq_zero; intro j
        simp [r.isLt, zero_mul]
      rw [h0]; unfold sq; exact mul_zero 𝟎
    rw [hRk_bot, add_zero, hRrem_top, F.zero_add]
    congr 1
    · apply finSum_congr; intro r; congr 1
      unfold matVec cpqrRk; apply finSum_congr; intro j; simp [r.isLt]
    · apply finSum_congr; intro r; congr 1
      unfold matVec cpqrRrem; apply finSum_congr; intro j
      have hnot : ¬ (k + r.val < k) := by omega
      simp [hnot]
  -- Part (1): σ_i(A_k) ≤ σ_i(A)
  have hPart1 : ∀ i : Fin k, SAk.sv ⟨i.val, by omega⟩ ≼ SA.sv ⟨i.val, by omega⟩ := by
    intro i
    let M : Mat K i.val (i.val + 1) := fun r c =>
      finSum n (fun s => SA.V s ⟨r.val, by omega⟩ ⊠ SAk.V s ⟨c.val, by omega⟩)
    rcases exists_nonzero_ker_of_lt (Nat.lt_succ_self i.val) M with ⟨c, hcne, hcker⟩
    let x : Vec K n := fun s => finSum (i.val + 1) (fun t => SAk.V s ⟨t.val, by omega⟩ ⊠ c t)
    have ⟨hlow, hxnorm⟩ := svd_cf_lower SAk ⟨i.val, by omega⟩ c
    have hx_pos : 𝟎 ≺ normSq x := by rw [hxnorm]; exact normSq_pos_of_exists_ne_zero c hcne
    have horth : ∀ t : Fin i.val, matVec (transpose SA.V) x ⟨t.val, by omega⟩ = 𝟎 := by
      intro t
      unfold matVec transpose
      have h1 : finSum n (fun s => SA.V s ⟨t.val, by omega⟩ ⊠ x s) =
          finSum (i.val + 1) (fun l => M t l ⊠ c l) := by
        have hsw : finSum n (fun s => SA.V s ⟨t.val, by omega⟩ ⊠ finSum (i.val + 1) (fun l => SAk.V s ⟨l.val, by omega⟩ ⊠ c l)) =
            finSum n (fun s => finSum (i.val + 1) (fun l => SA.V s ⟨t.val, by omega⟩ ⊠ (SAk.V s ⟨l.val, by omega⟩ ⊠ c l))) :=
          finSum_congr (fun s => (finSum_mul_left _ _).symm)
        rw [hsw, finSum_swap]
        apply finSum_congr; intro l; dsimp only [M]; rw [← finSum_mul_right]
        apply finSum_congr; intro s; exact (F.mul_assoc _ _ _).symm
      rw [h1]; exact congrFun hcker t
    have hup := svd_cf_upper SA ⟨i.val, by omega⟩ x horth
    have hle_A : normSq (matVec (cpqrApprox C) x) ≼ normSq (matVec A x) := by
      rw [hpyth x]
      have h1 := add_le_add (F.le_refl (normSq (matVec (cpqrApprox C) x)))
        (normSq_nonneg (matVec (matSub A (cpqrApprox C)) x))
      rw [add_zero] at h1; exact h1
    have hsq := le_of_mul_le_mul_right (F.le_trans _ _ _ (F.le_trans _ _ _ hlow hle_A) hup) hx_pos
    exact le_of_sq_le_sq (SA.sv_nonneg _) hsq
  -- Part (3): σ_{k+i}(A) ≤ σ_i(A - A_k)
  have hPart3 : ∀ i : Fin (min m n - k), SA.sv ⟨k + i.val, by omega⟩ ≼ SRem.sv ⟨i.val, by omega⟩ :=
    fun i => svd_rank_le_interlacing SA SRem (cpqrApprox_hasRankLe C) i
  -- Case split on degenerate r_{kk} = 0 vs non-degenerate r_{kk} > 0 for Parts (2) and (4)
  let rkk := cpqrDiag C ⟨k - 1, by omega⟩
  by_cases hrkk0 : rkk = 𝟎
  · -- Degenerate case: R22 = 0, so A - A_k = 0 and A_k = A
    have hR22_0 : frobNormSq (cpqrR22 C) ≼ 𝟎 := by
      have hb := cpqr_R22_frob_bound C hk_pos
      change frobNormSq (cpqrR22 C) ≼ (ofNat (n - k) ⊠ sq rkk) at hb
      rw [hrkk0] at hb; unfold sq at hb; rw [mul_zero, mul_zero] at hb; exact hb
    have hRem_zero : ∀ x : Vec K n, normSq (matVec (matSub A (cpqrApprox C)) x) = 𝟎 := by
      intro x
      rw [cpqr_normSq_residual C x]
      have h1 := normSq_matVec_le_frob (cpqrR22 C) (vecBot k hkn (fun j => x (C.perm j)))
      have h2 := mul_le_mul_of_nonneg_right hR22_0 (normSq_nonneg (vecBot k hkn (fun j => x (C.perm j))))
      rw [zero_mul] at h2
      exact F.le_antisymm _ _ (F.le_trans _ _ _ h1 h2) (normSq_nonneg _)
    have hmu_ge1 : (𝟏 : K) ≼ muSq n k := by
      unfold muSq
      have h1 : 1 + k + k * (k + 1) / 2 * (n - k) = 1 + (k + k * (k + 1) / 2 * (n - k)) := by omega
      rw [h1, ofNat_add, ofNat_one]
      have h2 := add_le_add (F.le_refl (𝟏 : K)) (ofNat_nonneg (k + k * (k + 1) / 2 * (n - k)))
      rw [add_zero] at h2; exact h2
    refine ⟨hPart1, ?_, hPart3, ?_⟩
    · intro i
      -- σ_i(A) ≤ σ_i(A_k) since ‖A x‖₂² = ‖A_k x‖₂²
      let M : Mat K i.val (i.val + 1) := fun r c =>
        finSum n (fun s => SAk.V s ⟨r.val, by omega⟩ ⊠ SA.V s ⟨c.val, by omega⟩)
      rcases exists_nonzero_ker_of_lt (Nat.lt_succ_self i.val) M with ⟨c, hcne, hcker⟩
      let x : Vec K n := fun s => finSum (i.val + 1) (fun t => SA.V s ⟨t.val, by omega⟩ ⊠ c t)
      have ⟨hlow, hxnorm⟩ := svd_cf_lower SA ⟨i.val, by omega⟩ c
      have hx_pos : 𝟎 ≺ normSq x := by rw [hxnorm]; exact normSq_pos_of_exists_ne_zero c hcne
      have horth : ∀ t : Fin i.val, matVec (transpose SAk.V) x ⟨t.val, by omega⟩ = 𝟎 := by
        intro t; unfold matVec transpose
        have h1 : finSum n (fun s => SAk.V s ⟨t.val, by omega⟩ ⊠ x s) =
            finSum (i.val + 1) (fun l => M t l ⊠ c l) := by
          have hsw : finSum n (fun s => SAk.V s ⟨t.val, by omega⟩ ⊠ finSum (i.val + 1) (fun l => SA.V s ⟨l.val, by omega⟩ ⊠ c l)) =
              finSum n (fun s => finSum (i.val + 1) (fun l => SAk.V s ⟨t.val, by omega⟩ ⊠ (SA.V s ⟨l.val, by omega⟩ ⊠ c l))) :=
            finSum_congr (fun s => (finSum_mul_left _ _).symm)
          rw [hsw, finSum_swap]
          apply finSum_congr; intro l; dsimp only [M]; rw [← finSum_mul_right]
          apply finSum_congr; intro s; exact (F.mul_assoc _ _ _).symm
        rw [h1]; exact congrFun hcker t
      have hup := svd_cf_upper SAk ⟨i.val, by omega⟩ x horth
      have heq_norm : normSq (matVec A x) = normSq (matVec (cpqrApprox C) x) := by
        rw [hpyth x, hRem_zero x, add_zero]
      rw [heq_norm] at hlow
      have hsq := le_of_mul_le_mul_right (F.le_trans _ _ _ hlow hup) hx_pos
      have hmul := mul_le_mul_of_nonneg_right hmu_ge1 (sq_nonneg (SAk.sv ⟨i.val, by omega⟩))
      rw [F.one_mul] at hmul
      exact F.le_trans _ _ _ hsq hmul
    · intro i
      -- σ_i(A - A_k)² = 0 ≤ μ² σ_{k+i}(A)²
      have hrem_frob : frobNormSq (matSub A (cpqrApprox C)) = 𝟎 := by
        rw [frobNormSq_eq_sum_col_normSq]
        apply finSum_eq_zero; intro j
        let ej : Vec K n := fun r => if r = j then 𝟏 else 𝟎
        have hcol : (fun r => matSub A (cpqrApprox C) r j) = matVec (matSub A (cpqrApprox C)) ej := by
          funext r; unfold matVec ej
          symm
          have hs := finSum_single j (fun c => matSub A (cpqrApprox C) r c ⊠ (if c = j then 𝟏 else 𝟎))
            (fun c hc => by simp [hc, mul_zero])
          rw [hs]; simp [mul_one]
        rw [hcol, hRem_zero ej]
      rw [svd_frobNormSq SRem] at hrem_frob
      have hle0 : sq (SRem.sv ⟨i.val, by omega⟩) ≼ 𝟎 := by
        rw [← hrem_frob]
        exact finSum_le_term ⟨i.val, by omega⟩ (fun _ => sq_nonneg _)
      exact F.le_trans _ _ _ hle0 (F.mul_nonneg _ _ (ofNat_nonneg _) (sq_nonneg _))
  · -- Non-degenerate case: all pivots r_{ii} > 0
    have hrkk_pos : 𝟎 ≺ rkk := ⟨C.diag_nonneg ⟨k - 1, by omega⟩, Ne.symm hrkk0⟩
    have hpos : ∀ i : Fin k, 𝟎 ≺ cpqrDiag C i := by
      intro i
      refine ⟨C.diag_nonneg i, ?_⟩
      intro h0
      have hsq := cpqr_diag_sq_antitone C i ⟨k - 1, by omega⟩ (by simp only []; omega)
      rw [← h0] at hsq; unfold sq at hsq; rw [mul_zero] at hsq
      have hpos_sq := mul_pos hrkk_pos hrkk_pos
      exact hpos_sq.2 (F.le_antisymm 𝟎 (sq rkk) hpos_sq.1 hsq)
    -- Key lower bound on σ_{k-1}(A_k)²: (k(k+1)/2) * σ_{k-1}(A_k)² ≥ r_{kk}²
    have hAk_min_sv : sq rkk ≼ (ofNat (k * (k + 1) / 2) ⊠ sq (SAk.sv ⟨k - 1, by omega⟩)) := by
      -- Find nonzero w ∈ K^k such that y = Q_1 w is orthogonal to u_0(A_k), ..., u_{k-2}(A_k)
      let M : Mat K (k - 1) k := fun r c =>
        finSum m (fun s => SAk.U s ⟨r.val, by omega⟩ ⊠ C.Q s ⟨c.val, Nat.lt_of_lt_of_le c.isLt hk⟩)
      rcases exists_nonzero_ker_of_lt (by omega : k - 1 < k) M with ⟨w, hwne, hwker⟩
      let wPad : Vec K m := fun r => if h : r.val < k then w ⟨r.val, h⟩ else 𝟎
      let y : Vec K m := matVec C.Q wPad
      have hy_norm : normSq y = normSq w := by
        rw [normSq_ortho C.Q_ortho]
        unfold normSq; rw [finSum_split k hk]
        have htail0 : finSum (m - k) (fun r => sq (wPad ⟨k + r.val, by omega⟩)) = 𝟎 := by
          apply finSum_eq_zero; intro r; dsimp only [wPad]
          have hnot : ¬ (k + r.val < k) := by omega
          simp [hnot, sq, mul_zero]
        rw [htail0, add_zero]
        apply finSum_congr; intro r; dsimp only [wPad]; simp [r.isLt]
      have hw_pos : 𝟎 ≺ normSq w := normSq_pos_of_exists_ne_zero w hwne
      -- Show (U_Akᵀ y)_t = 0 for all t < k - 1
      have horth : ∀ t : Fin (k - 1), matVec (transpose SAk.U) y ⟨t.val, by omega⟩ = 𝟎 := by
        intro t
        unfold matVec transpose
        have hy_eq : ∀ s : Fin m, y s = finSum k (fun c => C.Q s ⟨c.val, Nat.lt_of_lt_of_le c.isLt hk⟩ ⊠ w c) := by
          intro s; dsimp only [y]; unfold matVec
          rw [finSum_split k hk]
          have htail0 : finSum (m - k) (fun r => C.Q s ⟨k + r.val, by omega⟩ ⊠ wPad ⟨k + r.val, by omega⟩) = 𝟎 := by
            apply finSum_eq_zero; intro r; dsimp only [wPad]
            have hnot : ¬ (k + r.val < k) := by omega
            simp [hnot, mul_zero]
          rw [htail0, add_zero]
          apply finSum_congr; intro c; dsimp only [wPad]; simp [c.isLt]
        have h1 : finSum m (fun s => SAk.U s ⟨t.val, by omega⟩ ⊠ y s) =
            finSum k (fun c => M t c ⊠ w c) := by
          have hsw : finSum m (fun s => SAk.U s ⟨t.val, by omega⟩ ⊠ y s) =
              finSum m (fun s => finSum k (fun c => SAk.U s ⟨t.val, by omega⟩ ⊠ (C.Q s ⟨c.val, Nat.lt_of_lt_of_le c.isLt hk⟩ ⊠ w c))) :=
            finSum_congr (fun s => by rw [hy_eq s, ← finSum_mul_left])
          rw [hsw, finSum_swap]
          apply finSum_congr; intro c; dsimp only [M]; rw [← finSum_mul_right]
          apply finSum_congr; intro s; exact (F.mul_assoc _ _ _).symm
        rw [h1]; exact congrFun hwker t
      -- Upper bound: ‖A_kᵀ y‖₂² ≤ σ_{k-1}(A_k)² ‖y‖₂²
      have hupT : normSq (matVec (transpose (cpqrApprox C)) y) ≼ (sq (SAk.sv ⟨k - 1, by omega⟩) ⊠ normSq w) := by
        rw [← hy_norm, svd_normSq_matVecT SAk y]
        have hUt_norm : normSq (matVec (transpose SAk.U) y) = normSq y :=
          normSq_ortho ⟨SAk.U_ortho.2, SAk.U_ortho.1⟩ y
        rw [← hUt_norm, finSum_split (k - 1) (by omega : k - 1 ≤ min m n)]
        have hhead0 : finSum (k - 1) (fun t => sq (SAk.sv ⟨t.val, by omega⟩) ⊠
            sq (matVec (transpose SAk.U) y ⟨t.val, by omega⟩)) = 𝟎 := by
          apply finSum_eq_zero; intro t; rw [horth t]; unfold sq; rw [mul_zero, mul_zero]
        rw [hhead0, F.zero_add]
        have htail_le : finSum (min m n - (k - 1)) (fun j =>
              sq (SAk.sv ⟨k - 1 + j.val, by omega⟩) ⊠ sq (matVec (transpose SAk.U) y ⟨k - 1 + j.val, by omega⟩)) ≼
            (sq (SAk.sv ⟨k - 1, by omega⟩) ⊠
             finSum (min m n - (k - 1)) (fun j => sq (matVec (transpose SAk.U) y ⟨k - 1 + j.val, by omega⟩))) := by
          rw [← finSum_mul_left]
          apply finSum_le; intro j
          have hsv_le := SAk.sv_antitone ⟨k - 1, by omega⟩ ⟨k - 1 + j.val, by omega⟩ (by simp only []; omega)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hsv_le hsv_le (SAk.sv_nonneg _) (SAk.sv_nonneg _)) (sq_nonneg _)
        have hsum_le : finSum (min m n - (k - 1)) (fun j => sq (matVec (transpose SAk.U) y ⟨k - 1 + j.val, by omega⟩)) ≼
            normSq (matVec (transpose SAk.U) y) := by
          unfold normSq
          rw [finSum_split (min m n) (Nat.min_le_left m n), finSum_split (k - 1) (by omega : k - 1 ≤ min m n)]
          have h1 := add_le_add (finSum_nonneg (fun t : Fin (k - 1) => sq_nonneg (matVec (transpose SAk.U) y ⟨t.val, by omega⟩)))
            (F.le_refl (finSum (min m n - (k - 1)) (fun j => sq (matVec (transpose SAk.U) y ⟨k - 1 + j.val, by omega⟩))))
          rw [F.zero_add] at h1
          have h2 := add_le_add h1 (finSum_nonneg (fun j : Fin (m - min m n) => sq_nonneg (matVec (transpose SAk.U) y ⟨min m n + j.val, by omega⟩)))
          rw [add_zero] at h2; exact h2
        exact F.le_trans _ _ _ htail_le (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _))
      -- Lower bound: ‖R11ᵀ w‖₂² ≤ ‖A_kᵀ y‖₂²
      have hlowT : normSq (matVec (transpose (cpqrR11 C)) w) ≼ normSq (matVec (transpose (cpqrApprox C)) y) := by
        rw [← normSq_perm C.perm C.permInv C.perm_left C.perm_right (matVec (transpose (cpqrApprox C)) y)]
        have hperm_eq : ∀ j : Fin n, matVec (transpose (cpqrApprox C)) y (C.perm j) =
            matVec (transpose (cpqrRk C)) wPad j := by
          intro j
          unfold matVec transpose cpqrApprox
          rw [C.perm_left j]
          have h1 : finSum m (fun r => matMul C.Q (cpqrRk C) r j ⊠ y r) =
              finSum m (fun s => cpqrRk C s j ⊠ matVec (transpose C.Q) y s) := by
            unfold matMul
            have hsw : finSum m (fun r => finSum m (fun s => C.Q r s ⊠ cpqrRk C s j) ⊠ y r) =
                finSum m (fun r => finSum m (fun s => (C.Q r s ⊠ cpqrRk C s j) ⊠ y r)) :=
              finSum_congr (fun r => (finSum_mul_right _ _).symm)
            rw [hsw, finSum_swap]
            apply finSum_congr; intro s
            unfold matVec transpose
            rw [← finSum_mul_left]
            apply finSum_congr; intro r
            rw [F.mul_comm (C.Q r s) (cpqrRk C s j), F.mul_assoc]
          rw [h1]
          have hQty : matVec (transpose C.Q) y = wPad := by
            dsimp only [y]; rw [← matVec_matMul, C.Q_ortho.1, matVec_id]
          rw [hQty]
        have hnorm_eq : normSq (fun j => matVec (transpose (cpqrApprox C)) y (C.perm j)) =
            normSq (matVec (transpose (cpqrRk C)) wPad) := by
          unfold normSq; apply finSum_congr; intro j; dsimp only; rw [hperm_eq j]
        rw [hnorm_eq]
        unfold normSq
        rw [finSum_split k hkn]
        have hhead : finSum k (fun j => sq (matVec (transpose (cpqrRk C)) wPad ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩)) =
            normSq (matVec (transpose (cpqrR11 C)) w) := by
          unfold normSq; apply finSum_congr; intro j; congr 1
          unfold matVec transpose cpqrRk cpqrR11
          rw [finSum_split k hk]
          have htail0 : finSum (m - k) (fun r => (if k + r.val < k then C.R ⟨k + r.val, by omega⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩ else 𝟎) ⊠ wPad ⟨k + r.val, by omega⟩) = 𝟎 := by
            apply finSum_eq_zero; intro r
            have hnot : ¬ (k + r.val < k) := by omega
            simp [hnot, zero_mul]
          rw [htail0, add_zero]
          apply finSum_congr; intro r; dsimp only [wPad]; simp [r.isLt]
        rw [hhead]
        have hadd := add_le_add (F.le_refl (normSq (matVec (transpose (cpqrR11 C)) w)))
          (finSum_nonneg (fun j : Fin (n - k) => sq_nonneg (matVec (transpose (cpqrRk C)) wPad ⟨k + j.val, by omega⟩)))
        rw [add_zero] at hadd; exact hadd
      -- Combine with cpqr_sdd_R11InvT_norm_bound applied to u = R11ᵀ w:
      -- (R11⁻¹)ᵀ (R11ᵀ w) = (R11 * R11⁻¹)ᵀ w = w!
      have hinvT_w : matVec (transpose (cpqrR11Inv C)) (matVec (transpose (cpqrR11 C)) w) = w := by
        rw [← matVec_matMul]
        have htr : matMul (transpose (cpqrR11Inv C)) (transpose (cpqrR11 C)) = transpose (matMul (cpqrR11 C) (cpqrR11Inv C)) := by
          funext i j; unfold matMul transpose
          exact finSum_congr (fun t => F.mul_comm _ _)
        rw [htr, cpqr_R11_mul_R11Inv C hpos]
        have hidT : transpose (matId (K := K) k) = matId (K := K) k := by
          funext i j; unfold transpose matId
          by_cases h : j = i
          · subst h; simp
          · have hne : i ≠ j := Ne.symm h; simp [h, hne]
        rw [hidT, matVec_id]
      have hR11T := cpqr_sdd_R11InvT_norm_bound C hSDD hk_pos hpos (matVec (transpose (cpqrR11 C)) w)
      rw [hinvT_w] at hR11T
      have hchain : (normSq w ⊠ sq rkk) ≼ (ofNat (k * (k + 1) / 2) ⊠ (sq (SAk.sv ⟨k - 1, by omega⟩) ⊠ normSq w)) :=
        F.le_trans _ _ _ hR11T (mul_le_mul_of_nonneg_left (F.le_trans _ _ _ hlowT hupT) (ofNat_nonneg _))
      rw [F.mul_comm (normSq w) (sq rkk), ← F.mul_assoc] at hchain
      exact le_of_mul_le_mul_right hchain hw_pos
    -- Part (2): σ_i(A)² ≤ μ(n, k)² σ_i(A_k)² for all i < k
    have hPart2 : ∀ i : Fin k, sq (SA.sv ⟨i.val, by omega⟩) ≼ (muSq n k ⊠ sq (SAk.sv ⟨i.val, by omega⟩)) := by
      intro i
      let M : Mat K i.val (i.val + 1) := fun r c =>
        finSum n (fun s => SAk.V s ⟨r.val, by omega⟩ ⊠ SA.V s ⟨c.val, by omega⟩)
      rcases exists_nonzero_ker_of_lt (Nat.lt_succ_self i.val) M with ⟨c, hcne, hcker⟩
      let x : Vec K n := fun s => finSum (i.val + 1) (fun t => SA.V s ⟨t.val, by omega⟩ ⊠ c t)
      have ⟨hlow, hxnorm⟩ := svd_cf_lower SA ⟨i.val, by omega⟩ c
      have hx_pos : 𝟎 ≺ normSq x := by rw [hxnorm]; exact normSq_pos_of_exists_ne_zero c hcne
      have horth : ∀ t : Fin i.val, matVec (transpose SAk.V) x ⟨t.val, by omega⟩ = 𝟎 := by
        intro t; unfold matVec transpose
        have h1 : finSum n (fun s => SAk.V s ⟨t.val, by omega⟩ ⊠ x s) =
            finSum (i.val + 1) (fun l => M t l ⊠ c l) := by
          have hsw : finSum n (fun s => SAk.V s ⟨t.val, by omega⟩ ⊠ finSum (i.val + 1) (fun l => SA.V s ⟨l.val, by omega⟩ ⊠ c l)) =
              finSum n (fun s => finSum (i.val + 1) (fun l => SAk.V s ⟨t.val, by omega⟩ ⊠ (SA.V s ⟨l.val, by omega⟩ ⊠ c l))) :=
            finSum_congr (fun s => (finSum_mul_left _ _).symm)
          rw [hsw, finSum_swap]
          apply finSum_congr; intro l; dsimp only [M]; rw [← finSum_mul_right]
          apply finSum_congr; intro s; exact (F.mul_assoc _ _ _).symm
        rw [h1]; exact congrFun hcker t
      have hupAk := svd_cf_upper SAk ⟨i.val, by omega⟩ x horth
      have hrem_x : normSq (matVec (matSub A (cpqrApprox C)) x) ≼
          ((ofNat ((k * (k + 1) / 2) * (n - k)) ⊠ sq (SAk.sv ⟨i.val, by omega⟩)) ⊠ normSq x) := by
        rw [cpqr_normSq_residual C x]
        have hv_le : normSq (vecBot k hkn (fun j => x (C.perm j))) ≼ normSq x := by
          rw [← normSq_perm C.perm C.permInv C.perm_left C.perm_right x]
          unfold normSq; rw [finSum_split k hkn]
          have h1 := add_le_add (finSum_nonneg (fun t : Fin k => sq_nonneg (x (C.perm ⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩))))
            (F.le_refl (normSq (vecBot k hkn (fun j => x (C.perm j)))))
          rw [F.zero_add] at h1; exact h1
        have h1 := normSq_matVec_le_frob (cpqrR22 C) (vecBot k hkn (fun j => x (C.perm j)))
        have h2 := mul_le_mul (cpqr_R22_frob_bound C hk_pos) hv_le (normSq_nonneg _)
          (F.mul_nonneg _ _ (ofNat_nonneg _) (sq_nonneg _))
        have hsv_i : sq (SAk.sv ⟨k - 1, by omega⟩) ≼ sq (SAk.sv ⟨i.val, by omega⟩) :=
          mul_le_mul (SAk.sv_antitone ⟨i.val, by omega⟩ ⟨k - 1, by omega⟩ (by simp only []; omega))
            (SAk.sv_antitone ⟨i.val, by omega⟩ ⟨k - 1, by omega⟩ (by simp only []; omega)) (SAk.sv_nonneg _) (SAk.sv_nonneg _)
        have h3 : (ofNat (n - k) ⊠ sq rkk) ≼ (ofNat ((k * (k + 1) / 2) * (n - k)) ⊠ sq (SAk.sv ⟨i.val, by omega⟩)) := by
          have hm1 := mul_le_mul_of_nonneg_left (F.le_trans _ _ _ hAk_min_sv (mul_le_mul_of_nonneg_left hsv_i (ofNat_nonneg _)))
            (ofNat_nonneg (n - k))
          have heq : ofNat (n - k) ⊠ (ofNat (k * (k + 1) / 2) ⊠ sq (SAk.sv ⟨i.val, by omega⟩)) =
              ofNat ((k * (k + 1) / 2) * (n - k)) ⊠ sq (SAk.sv ⟨i.val, by omega⟩) := by
            rw [← F.mul_assoc, F.mul_comm (ofNat (n - k)), ← ofNat_mul]
          rw [heq] at hm1; exact hm1
        exact F.le_trans _ _ _ (F.le_trans _ _ _ h1 h2) (mul_le_mul_of_nonneg_right h3 (normSq_nonneg x))
      have htot : normSq (matVec A x) ≼
          ((ofNat (1 + (k * (k + 1) / 2) * (n - k)) ⊠ sq (SAk.sv ⟨i.val, by omega⟩)) ⊠ normSq x) := by
        rw [hpyth x]
        have hadd := add_le_add hupAk hrem_x
        rw [← right_distrib] at hadd
        have hcoeff : sq (SAk.sv ⟨i.val, by omega⟩) ⊞ (ofNat ((k * (k + 1) / 2) * (n - k)) ⊠ sq (SAk.sv ⟨i.val, by omega⟩)) =
            ofNat (1 + (k * (k + 1) / 2) * (n - k)) ⊠ sq (SAk.sv ⟨i.val, by omega⟩) := by
          rw [ofNat_add, ofNat_one, right_distrib, F.one_mul]
        rw [hcoeff] at hadd
        exact hadd
      have hsq1 := le_of_mul_le_mul_right (F.le_trans _ _ _ hlow htot) hx_pos
      have hmu_le : (ofNat (1 + (k * (k + 1) / 2) * (n - k)) : K) ≼ muSq n k := by
        unfold muSq
        have heq : 1 + k + k * (k + 1) / 2 * (n - k) = (1 + k * (k + 1) / 2 * (n - k)) + k := by omega
        rw [heq, ofNat_add (1 + k * (k + 1) / 2 * (n - k)) k]
        have h1 := add_le_add (F.le_refl (ofNat (1 + k * (k + 1) / 2 * (n - k)) : K)) (ofNat_nonneg k)
        rw [add_zero] at h1; exact h1
      exact F.le_trans _ _ _ hsq1 (mul_le_mul_of_nonneg_right hmu_le (sq_nonneg _))
    -- Part (4): σ_i(A - A_k)² ≤ μ(n, k)² σ_{k+i}(A)² for all i < min(m, n) - k
    have hPart4 : ∀ i : Fin (min m n - k),
        sq (SRem.sv ⟨i.val, by omega⟩) ≼ (muSq n k ⊠ sq (SA.sv ⟨k + i.val, by omega⟩)) := by
      intro i
      -- Find nonzero (u, c) ∈ K^k × K^{i+1} such that z = Π (u, v_bot) is orthogonal to v_0(A), ..., v_{k+i-1}(A),
      -- where v_bot is the trailing (n-k) part of w_rem = ∑_{t ≤ i} c_t v_t(A - A_k)!
      -- Wait: even simpler! In fact, (A - A_k) x only depends on v_bot = vecBot (Πᵀ x).
      -- Let z = Π (u, vecBot (Πᵀ w_rem))? Wait: let's check that w_rem = ∑_{t ≤ i} c_t v_t(A - A_k)
      -- satisfies ‖(A - A_k) w_rem‖₂² ≥ σ_i(A - A_k)² ‖w_rem‖₂² ≥ σ_i(A - A_k)² ‖vecBot (Πᵀ w_rem)‖₂²!
      -- YES!! Because ‖w_rem‖₂² ≥ ‖vecBot (Πᵀ w_rem)‖₂²!!
      -- Wait: we need ‖R22 v_bot‖₂² ≥ σ_i(A - A_k)² ‖v_bot‖₂²!
      -- Since ‖R22 v_bot‖₂² = ‖(A - A_k) w_rem‖₂² ≥ σ_i(A - A_k)² ‖w_rem‖₂² ≥ σ_i(A - A_k)² ‖v_bot‖₂², THAT HOLDS AUTOMATICALLY!!
      -- AND what if (u, c) ≠ 0 has u = 0 and v_bot = 0? If v_bot = 0, then ‖(A - A_k) w_rem‖₂² = ‖R22 v_bot‖₂² = 0,
      -- which forces σ_i(A - A_k)² = 0 (since ‖w_rem‖₂² = ‖c‖₂² > 0), in which case the inequality 0 ≤ μ² σ_{k+i}² is TRIVIAL!!
      -- OH! THAT'S SO CLEAN!
      by_cases hsi0 : SRem.sv ⟨i.val, by omega⟩ = 𝟎
      · rw [hsi0]; unfold sq; rw [mul_zero]
        exact F.mul_nonneg _ _ (ofNat_nonneg _) (sq_nonneg _)
      · have hsi_pos : 𝟎 ≺ SRem.sv ⟨i.val, by omega⟩ := ⟨SRem.sv_nonneg _, Ne.symm hsi0⟩
        -- Build (k + i) × (k + i + 1) matrix enforcing z ⊥ v_0(A), ..., v_{k+i-1}(A)
        -- where z = Π (u, v_bot(c)) and v_bot(c)_j = ∑_{t ≤ i} SRem.V (C.perm (k + j)) t * c_t
        let M : Mat K (k + i.val) (k + i.val + 1) := fun r col =>
          if hc : col.val < k then
            SA.V (C.perm ⟨col.val, Nat.lt_of_lt_of_le hc hkn⟩) ⟨r.val, by omega⟩
          else
            finSum (n - k) (fun j =>
              SA.V (C.perm ⟨k + j.val, by omega⟩) ⟨r.val, by omega⟩ ⊠
              SRem.V (C.perm ⟨k + j.val, by omega⟩) ⟨col.val - k, by omega⟩)
        rcases exists_nonzero_ker_of_lt (Nat.lt_succ_self (k + i.val)) M with ⟨w, hwne, hwker⟩
        let u : Vec K k := fun t => w ⟨t.val, by omega⟩
        let c : Vec K (i.val + 1) := fun t => w ⟨k + t.val, by omega⟩
        let wrem : Vec K n := fun s => finSum (i.val + 1) (fun t => SRem.V s ⟨t.val, by omega⟩ ⊠ c t)
        let v : Vec K (n - k) := vecBot k hkn (fun j => wrem (C.perm j))
        let z : Vec K n := fun j => vecJoin k hkn u v (C.permInv j)
        have ⟨hlow_rem, hwrem_norm⟩ := svd_cf_lower SRem ⟨i.val, by omega⟩ c
        -- Key: ‖R22 v‖₂² = ‖(A - A_k) wrem‖₂² ≥ σ_i(A - A_k)² ‖wrem‖₂² ≥ σ_i(A - A_k)² ‖v‖₂²
        have hR22v_eq : normSq (matVec (cpqrR22 C) v) = normSq (matVec (matSub A (cpqrApprox C)) wrem) :=
          (cpqr_normSq_residual C wrem).symm
        have hv_le_wrem : normSq v ≼ normSq wrem := by
          rw [← normSq_perm C.perm C.permInv C.perm_left C.perm_right wrem]
          unfold normSq; rw [finSum_split k hkn]
          have h1 := add_le_add (finSum_nonneg (fun t : Fin k => sq_nonneg (wrem (C.perm ⟨t.val, Nat.lt_of_lt_of_le t.isLt hkn⟩)))) (F.le_refl (normSq v))
          rw [F.zero_add] at h1; exact h1
        have hQ_le : (sq (SRem.sv ⟨i.val, by omega⟩) ⊠ normSq v) ≼ normSq (matVec (cpqrR22 C) v) := by
          rw [hR22v_eq]
          exact F.le_trans _ _ _ (mul_le_mul_of_nonneg_left hv_le_wrem (sq_nonneg _)) hlow_rem
        -- Show normSq z > 0
        have hz_norm : normSq z = normSq u ⊞ normSq v := by
          rw [← normSq_perm C.perm C.permInv C.perm_left C.perm_right z]
          have hzp : (fun j => z (C.perm j)) = vecJoin k hkn u v := by
            funext j; dsimp only [z]; rw [C.perm_left j]
          rw [hzp, normSq_vecJoin hkn u v]
        have hz_pos : 𝟎 ≺ normSq z := by
          rw [hz_norm]
          rcases hwne with ⟨j0, hj0⟩
          by_cases hlt : j0.val < k
          · exact add_pos_of_pos_of_nonneg (normSq_pos_of_exists_ne_zero u ⟨⟨j0.val, hlt⟩, hj0⟩) (normSq_nonneg v)
          · have hc_pos : 𝟎 ≺ normSq c := normSq_pos_of_exists_ne_zero c ⟨⟨j0.val - k, by omega⟩, by
              dsimp only [c]; have heq : (⟨k + (j0.val - k), by omega⟩ : Fin (k + i.val + 1)) = j0 := Fin.ext (by simp only []; omega)
              rw [heq]; exact hj0⟩
            have hrem_pos : 𝟎 ≺ normSq (matVec (cpqrR22 C) v) := by
              rw [hR22v_eq]
              have h1 := mul_pos (mul_pos hsi_pos hsi_pos) (by rw [← hwrem_norm] at hc_pos; exact hc_pos)
              exact lt_of_lt_of_le h1 hlow_rem
            have hv_pos : 𝟎 ≺ normSq v := by
              refine ⟨normSq_nonneg v, fun hv0 => ?_⟩
              have hle := normSq_matVec_le_frob (cpqrR22 C) v
              rw [← hv0, mul_zero] at hle
              exact hrem_pos.2 (F.le_antisymm 𝟎 _ hrem_pos.1 hle)
            rw [F.add_comm]
            exact add_pos_of_pos_of_nonneg hv_pos (normSq_nonneg u)
        -- Show z ⊥ v_0(A), ..., v_{k+i-1}(A)
        have horth : ∀ r : Fin (k + i.val), matVec (transpose SA.V) z ⟨r.val, by omega⟩ = 𝟎 := by
          intro r
          unfold matVec transpose
          rw [← finSum_perm C.perm C.permInv C.perm_left C.perm_right (fun s => SA.V s ⟨r.val, by omega⟩ ⊠ z s)]
          rw [finSum_split k hkn]
          have h1 : finSum k (fun j => SA.V (C.perm ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩) ⟨r.val, by omega⟩ ⊠
                z (C.perm ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkn⟩)) =
              finSum k (fun j => M r ⟨j.val, by omega⟩ ⊠ w ⟨j.val, by omega⟩) := by
            apply finSum_congr; intro j
            dsimp only [M, z, vecJoin, u]
            rw [C.perm_left]
            simp only [j.isLt, ↓reduceDIte]
          have h2 : finSum (n - k) (fun j => SA.V (C.perm ⟨k + j.val, by omega⟩) ⟨r.val, by omega⟩ ⊠
                z (C.perm ⟨k + j.val, by omega⟩)) =
              finSum (i.val + 1) (fun t => M r ⟨k + t.val, by omega⟩ ⊠ w ⟨k + t.val, by omega⟩) := by
            have hstep : ∀ j : Fin (n - k),
                SA.V (C.perm ⟨k + j.val, by omega⟩) ⟨r.val, by omega⟩ ⊠ z (C.perm ⟨k + j.val, by omega⟩) =
                finSum (i.val + 1) (fun t => (SA.V (C.perm ⟨k + j.val, by omega⟩) ⟨r.val, by omega⟩ ⊠
                  SRem.V (C.perm ⟨k + j.val, by omega⟩) ⟨t.val, by omega⟩) ⊠ w ⟨k + t.val, by omega⟩) := by
              intro j
              dsimp only [z, vecJoin, v, vecBot, wrem, c]
              rw [C.perm_left]
              have hnot : ¬ (k + j.val < k) := by omega
              simp only [hnot, ↓reduceDIte]
              have heq_idx : (⟨k + (k + j.val - k), by omega⟩ : Fin n) = ⟨k + j.val, by omega⟩ := Fin.ext (by simp only []; omega)
              rw [heq_idx, ← finSum_mul_left]
              apply finSum_congr; intro t; exact (F.mul_assoc _ _ _).symm
            rw [finSum_congr hstep, finSum_swap]
            apply finSum_congr; intro t
            dsimp only [M]
            have hnot : ¬ (k + t.val < k) := by omega
            simp only [hnot, ↓reduceDIte]
            rw [← finSum_mul_right]
            apply finSum_congr; intro j
            have heq_t : (⟨k + t.val - k, by omega⟩ : Fin n) = ⟨t.val, by omega⟩ := Fin.ext (by simp only []; omega)
            rw [heq_t]
          rw [h1, h2]
          have hker := congrFun hwker r
          unfold matVec vecZero at hker
          rw [finSum_split k (by omega : k ≤ k + i.val + 1)] at hker
          have hsub_eq : k + i.val + 1 - k = i.val + 1 := by omega
          rw [finSum_cast hsub_eq] at hker
          exact hker
        have hupA := svd_cf_upper SA ⟨k + i.val, by omega⟩ z horth
        -- Bound σ_i(A - A_k)² ≤ ‖R22‖_F² ≤ (n - k) r_{kk}²
        have hsi_le : sq (SRem.sv ⟨i.val, by omega⟩) ≼ (ofNat (n - k) ⊠ sq rkk) := by
          have h1 : sq (SRem.sv ⟨i.val, by omega⟩) ≼ frobNormSq (matSub A (cpqrApprox C)) := by
            rw [svd_frobNormSq SRem]
            exact finSum_le_term ⟨i.val, by omega⟩ (fun _ => sq_nonneg _)
          have hfrob_eq : frobNormSq (matSub A (cpqrApprox C)) = frobNormSq (cpqrR22 C) := by
            rw [frobNormSq_eq_sum_col_normSq, ← finSum_perm C.perm C.permInv C.perm_left C.perm_right
              (fun j => normSq (fun r => matSub A (cpqrApprox C) r j))]
            have hcol : ∀ j : Fin n, normSq (fun r => matSub A (cpqrApprox C) r (C.perm j)) =
                if h : j.val < k then 𝟎 else normSq (fun r => cpqrR22 C r ⟨j.val - k, by omega⟩) := by
              intro j
              let ej : Vec K n := fun c => if c = C.perm j then 𝟏 else 𝟎
              have hv : (fun r => matSub A (cpqrApprox C) r (C.perm j)) = matVec (matSub A (cpqrApprox C)) ej := by
                funext r; unfold matVec ej; symm
                have hs := finSum_single (C.perm j) (fun c => matSub A (cpqrApprox C) r c ⊠ (if c = C.perm j then 𝟏 else 𝟎))
                  (fun c hc => by simp [hc, mul_zero])
                rw [hs]; simp [mul_one]
              rw [hv, cpqr_normSq_residual C ej]
              by_cases hlt : j.val < k
              · simp only [hlt, ↓reduceDIte]
                have hbot0 : vecBot k hkn (fun c => ej (C.perm c)) = vecZero (n - k) := by
                  funext t; unfold vecBot ej vecZero
                  have hne : C.perm ⟨k + t.val, by omega⟩ ≠ C.perm j := fun h => by
                    have h1 := congrArg C.permInv h; rw [C.perm_left, C.perm_left] at h1
                    have hv2 := congrArg Fin.val h1; simp only [] at hv2; omega
                  simp [hne]
                rw [hbot0]
                apply finSum_eq_zero; intro r
                have h0 : matVec (cpqrR22 C) (vecZero (n - k)) r = 𝟎 := by
                  unfold matVec vecZero; apply finSum_eq_zero; intro c; exact mul_zero _
                rw [h0]; unfold sq; exact mul_zero 𝟎
              · simp only [hlt, ↓reduceDIte]
                have hbot1 : matVec (cpqrR22 C) (vecBot k hkn (fun c => ej (C.perm c))) =
                    fun r => cpqrR22 C r ⟨j.val - k, by omega⟩ := by
                  funext r; unfold matVec vecBot ej
                  have hs := finSum_single (⟨j.val - k, by omega⟩ : Fin (n - k))
                    (fun t => cpqrR22 C r t ⊠ (if C.perm ⟨k + t.val, by omega⟩ = C.perm j then 𝟏 else 𝟎))
                    (fun t ht => by
                      have hne : C.perm ⟨k + t.val, by omega⟩ ≠ C.perm j := fun h => by
                        have h1 := congrArg C.permInv h; rw [C.perm_left, C.perm_left] at h1
                        have hv2 := congrArg Fin.val h1; simp only [] at hv2
                        exact ht (Fin.ext (by simp only []; omega))
                      simp [hne, mul_zero])
                  rw [hs]
                  have heq_j : (⟨k + (j.val - k), by omega⟩ : Fin n) = j := Fin.ext (by simp only []; omega)
                  rw [heq_j]; simp [mul_one]
                rw [hbot1]
            rw [finSum_congr hcol, finSum_split k hkn]
            have hhead0 : finSum k (fun j => if h : j.val < k then 𝟎 else normSq (fun r => cpqrR22 C r ⟨j.val - k, by omega⟩)) = 𝟎 := by
              apply finSum_eq_zero; intro j; simp [j.isLt]
            rw [hhead0, F.zero_add, frobNormSq_eq_sum_col_normSq]
            apply finSum_congr; intro j
            have hnot : ¬ (k + j.val < k) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; funext r; congr 1; exact Fin.ext (by simp only []; omega)
          rw [hfrob_eq] at h1
          exact F.le_trans _ _ _ h1 (cpqr_R22_frob_bound C hk_pos)
        -- Apply cpqr_sdd_core_ineq!
        have hcore := cpqr_sdd_core_ineq C hSDD hk_pos hpos u v
          (sq (SRem.sv ⟨i.val, by omega⟩)) (normSq (matVec (cpqrR22 C) v))
          (sq_nonneg _) hsi_le hQ_le
        rw [← hz_norm, ← cpqr_normSq_A_split C u v] at hcore
        have hcomb := F.le_trans _ _ _ hcore (mul_le_mul_of_nonneg_left hupA (ofNat_nonneg _))
        rw [← F.mul_assoc] at hcomb
        exact le_of_mul_le_mul_right hcomb hz_pos
    exact ⟨hPart1, hPart2, hPart3, hPart4⟩

/-- Theorem 3 (Frobenius-Norm CSSP Bound (eq:CSSP) for SDD-Gram Matrices):
    For any A ∈ K^{m×n} with SDD Gram matrix Aᵀ A, any k-step standard greedy CPQR factorization
    (1 ≤ k ≤ min(m, n)), and any rank ≤ k matrix B = X Y:
    ‖A - A_k‖_F² ≤ μ(n, k)² · ‖A - B‖_F². -/
theorem cpqr_sdd_cssp_frobenius {m n k : Nat} {hk : k ≤ m} {hkn : k ≤ n}
    (hk_pos : 0 < k) {A : Mat K m n} (hSDD : IsSDD (gram A))
    (C : CPQR A k hk hkn) {B : Mat K m n} (hB : HasRankLe B k)
    (SA : SVD A) (SAk : SVD (cpqrApprox C))
    (SRem : SVD (matSub A (cpqrApprox C))) (SE : SVD (matSub A B)) :
    frobNormSq (matSub A (cpqrApprox C)) ≼ (muSq n k ⊠ frobNormSq (matSub A B)) := by
  have ⟨_, _, _, hRRQR4⟩ := cpqr_sdd_rrqr hk_pos hSDD C SA SAk SRem
  -- First show rank(A - A_k) ≤ min(m, n) - k, i.e., σ_j(A - A_k) = 0 for j ≥ min(m, n) - k
  -- Actually, even simpler: ∑_{i < min(m,n) - k} σ_i(A - A_k)² = ‖A - A_k‖_F²!
  -- Wait: does A - A_k have at most min(m, n) - k nonzero singular values?
  -- YES! Because A - A_k = Q * R_rem * Πᵀ where R_rem has k zero rows AND k zero columns,
  -- so (A - A_k) vanishes on a k-dimensional subspace (the first k permuted columns),
  -- hence by svd_cf_lower, σ_{min(m,n) - k}(A - A_k) = 0!
  have hSRem_tail : ∀ j : Fin (min m n), min m n - k ≤ j.val → SRem.sv j = 𝟎 := by
    intro j hj
    -- Wait: (A - A_k) has rank ≤ min(m, n) - k because its first k permuted columns are 0
    -- AND its first k Q-rows are 0! So dim ker(A - A_k) ≥ k (if m ≥ n) or dim ker((A - A_k)ᵀ) ≥ k (if m < n).
    -- Specifically, if n ≤ m (so min m n = n): first k permuted columns are 0, so a k-dim subspace is in ker(A - A_k).
    -- Wait: let's handle both m ≤ n and n ≤ m cleanly!
    by_cases hmn : n ≤ m
    · -- min m n = n, so j.val + 1 > n - k, meaning (n - k) equations in (j.val + 1) unknowns
      have hlt : n - k < j.val + 1 := by omega
      let M : Mat K (n - k) (j.val + 1) := fun r c =>
        SRem.V (C.perm ⟨k + r.val, by omega⟩) ⟨c.val, by omega⟩
      rcases exists_nonzero_ker_of_lt hlt M with ⟨c, hcne, hcker⟩
      let x : Vec K n := fun s => finSum (j.val + 1) (fun t => SRem.V s ⟨t.val, by omega⟩ ⊠ c t)
      have ⟨hlow, hxnorm⟩ := svd_cf_lower SRem j c
      have hx_pos : 𝟎 ≺ normSq x := by rw [hxnorm]; exact normSq_pos_of_exists_ne_zero c hcne
      have hbot0 : vecBot k hkn (fun r => x (C.perm r)) = vecZero (n - k) := by
        funext r; unfold vecBot vecZero; exact congrFun hcker r
      have hrem0 : normSq (matVec (matSub A (cpqrApprox C)) x) = 𝟎 := by
        rw [cpqr_normSq_residual C x, hbot0]
        apply finSum_eq_zero; intro r
        have h0 : matVec (cpqrR22 C) (vecZero (n - k)) r = 𝟎 := by
          unfold matVec vecZero; apply finSum_eq_zero; intro t; exact mul_zero _
        rw [h0]; unfold sq; exact mul_zero 𝟎
      rw [hrem0] at hlow
      have hsq0 : sq (SRem.sv j) ≼ 𝟎 :=
        le_of_mul_le_mul_right (by rw [zero_mul]; exact hlow) hx_pos
      have heq0 : sq (SRem.sv j) = 𝟎 := F.le_antisymm _ _ hsq0 (sq_nonneg _)
      rcases mul_eq_zero heq0 with h | h <;> exact h
    · -- m < n, so min m n = m, and (A - A_k)ᵀ = Π R_remᵀ Qᵀ vanishes on first k columns of Q!
      have hlt : m - k < j.val + 1 := by omega
      let M : Mat K (m - k) (j.val + 1) := fun r c =>
        finSum m (fun s => C.Q s ⟨k + r.val, by omega⟩ ⊠ SRem.U s ⟨c.val, by omega⟩)
      rcases exists_nonzero_ker_of_lt hlt M with ⟨c, hcne, hcker⟩
      let y : Vec K m := fun s => finSum (j.val + 1) (fun t => SRem.U s ⟨t.val, by omega⟩ ⊠ c t)
      -- Use transpose SVD!
      let SRemT : SVD (transpose (matSub A (cpqrApprox C))) := {
        U := SRem.V
        V := SRem.U
        U_ortho := SRem.V_ortho
        V_ortho := SRem.U_ortho
        sv := fun t => SRem.sv ⟨t.val, by omega⟩
        sv_nonneg := fun t => SRem.sv_nonneg ⟨t.val, by omega⟩
        sv_antitone := fun a b hab => SRem.sv_antitone ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
        decomp := fun r col => by
          unfold transpose; rw [SRem.decomp col r]
          rw [finSum_cast (Nat.min_comm m n)]
          apply finSum_congr; intro t
          rw [F.mul_comm (SRem.U col _), F.mul_assoc (SRem.sv _), F.mul_comm (SRem.U col _) (SRem.V r _), ← F.mul_assoc, F.mul_comm (SRem.sv _)]
      }
      have ⟨hlow, hynorm⟩ := svd_cf_lower SRemT ⟨j.val, by omega⟩ c
      have hy_pos : 𝟎 ≺ normSq y := by rw [hynorm]; exact normSq_pos_of_exists_ne_zero c hcne
      -- Show (Qᵀ y)_{k+r} = 0 for all r < m - k, hence (A - A_k)ᵀ y = 0
      have hQty_bot : ∀ r : Fin (m - k), matVec (transpose C.Q) y ⟨k + r.val, by omega⟩ = 𝟎 := by
        intro r; unfold matVec transpose
        have h1 : finSum m (fun s => C.Q s ⟨k + r.val, by omega⟩ ⊠ y s) =
            finSum (j.val + 1) (fun t => M r t ⊠ c t) := by
          have hsw : finSum m (fun s => C.Q s ⟨k + r.val, by omega⟩ ⊠ finSum (j.val + 1) (fun t => SRem.U s ⟨t.val, by omega⟩ ⊠ c t)) =
              finSum m (fun s => finSum (j.val + 1) (fun t => C.Q s ⟨k + r.val, by omega⟩ ⊠ (SRem.U s ⟨t.val, by omega⟩ ⊠ c t))) :=
            finSum_congr (fun s => (finSum_mul_left _ _).symm)
          rw [hsw, finSum_swap]
          apply finSum_congr; intro t; dsimp only [M]; rw [← finSum_mul_right]
          apply finSum_congr; intro s; exact (F.mul_assoc _ _ _).symm
        rw [h1]; exact congrFun hcker r
      have hremT0 : normSq (matVec (transpose (matSub A (cpqrApprox C))) y) = 𝟎 := by
        apply finSum_eq_zero; intro col
        have hcol0 : matVec (transpose (matSub A (cpqrApprox C))) y col = 𝟎 := by
          rw [cpqr_residual_eq C]
          unfold matVec transpose
          have hsw : finSum m (fun r => matMul C.Q (cpqrRrem C) r (C.permInv col) ⊠ y r) =
              finSum m (fun s => cpqrRrem C s (C.permInv col) ⊠ matVec (transpose C.Q) y s) := by
            unfold matMul
            have h1 : finSum m (fun r => finSum m (fun s => C.Q r s ⊠ cpqrRrem C s (C.permInv col)) ⊠ y r) =
                finSum m (fun r => finSum m (fun s => (C.Q r s ⊠ cpqrRrem C s (C.permInv col)) ⊠ y r)) :=
              finSum_congr (fun r => (finSum_mul_right _ _).symm)
            rw [h1, finSum_swap]
            apply finSum_congr; intro s; unfold matVec transpose; rw [← finSum_mul_left]
            apply finSum_congr; intro r; rw [F.mul_comm (C.Q r s), F.mul_assoc]
          rw [hsw]
          apply finSum_eq_zero; intro s
          by_cases hs : s.val < k
          · unfold cpqrRrem; simp [hs, zero_mul]
          · have hbot := hQty_bot ⟨s.val - k, by omega⟩
            have heq_s : (⟨k + (s.val - k), by omega⟩ : Fin m) = s := Fin.ext (by simp only []; omega)
            rw [heq_s] at hbot
            rw [hbot, mul_zero]
        rw [hcol0]; unfold sq; exact mul_zero 𝟎
      rw [hremT0] at hlow
      have hsq0 : sq (SRem.sv j) ≼ 𝟎 :=
        le_of_mul_le_mul_right (by rw [zero_mul]; exact hlow) hy_pos
      have heq0 : sq (SRem.sv j) = 𝟎 := F.le_antisymm _ _ hsq0 (sq_nonneg _)
      rcases mul_eq_zero heq0 with h | h <;> exact h
  -- Now sum over i < min(m, n) - k
  rw [svd_frobNormSq SRem, svd_frobNormSq SE]
  rw [finSum_split (min m n - k) (Nat.sub_le (min m n) k)]
  have htail0 : finSum (min m n - (min m n - k)) (fun j => sq (SRem.sv ⟨min m n - k + j.val, by omega⟩)) = 𝟎 := by
    apply finSum_eq_zero; intro j
    rw [hSRem_tail ⟨min m n - k + j.val, by omega⟩ (by simp only []; omega)]
    unfold sq; exact mul_zero 𝟎
  rw [htail0, add_zero]
  have hsum1 : finSum (min m n - k) (fun i => sq (SRem.sv ⟨i.val, by omega⟩)) ≼
      (muSq n k ⊠ finSum (min m n - k) (fun i => sq (SA.sv ⟨k + i.val, by omega⟩))) := by
    rw [← finSum_mul_left]
    exact finSum_le hRRQR4
  have hsum2 : finSum (min m n - k) (fun i => sq (SA.sv ⟨k + i.val, by omega⟩)) ≼
      finSum (min m n) (fun i => sq (SE.sv i)) := by
    rw [finSum_split (min m n - k) (Nat.sub_le (min m n) k)]
    have hhead : finSum (min m n - k) (fun i => sq (SA.sv ⟨k + i.val, by omega⟩)) ≼
        finSum (min m n - k) (fun i => sq (SE.sv ⟨i.val, by omega⟩)) := by
      apply finSum_le; intro i
      have hle := svd_rank_le_interlacing SA SE hB i
      exact mul_le_mul hle hle (SA.sv_nonneg _) (SE.sv_nonneg _)
    have hadd := add_le_add hhead (finSum_nonneg (fun j : Fin (min m n - (min m n - k)) => sq_nonneg (SE.sv ⟨min m n - k + j.val, by omega⟩)))
    rw [add_zero] at hadd; exact hadd
  exact F.le_trans _ _ _ hsum1 (mul_le_mul_of_nonneg_left hsum2 (ofNat_nonneg _))

/-! ## Section 6: Non-Triviality Witnesses (Arbitrary Condition Number & Unpivoted Failure) -/

/-- Weighted path-graph edge-vertex incidence matrix B ∈ K^{(n-1)×n}:
    B_{e, e} = w_e, B_{e, e+1} = -w_e, and 0 otherwise. -/
def pathIncidence {n : Nat} (w : Vec K (n - 1)) : Mat K (n - 1) n :=
  fun e v => if v.val = e.val then w e else if v.val = e.val + 1 then ⊖ (w e) else 𝟎

/-- Witness 1: Every weighted path-graph incidence matrix has an SDD Gram matrix (weighted Laplacian)
    AND is singular (B · 1 = 0, so κ(B) = ∞) for all n ≥ 2 and arbitrary weights! -/
theorem pathIncidence_sdd_and_singular {n : Nat} (hn : 2 ≤ n) (w : Vec K (n - 1)) :
    IsSDD (gram (pathIncidence w)) ∧ matVec (pathIncidence w) (fun _ => 𝟏) = vecZero (n - 1) := by
  constructor
  · constructor
    · intro i j
      unfold gram matMul transpose
      exact finSum_congr (fun e => F.mul_comm _ _)
    · intro i
      -- For every edge e, |B_{e, i}| * ∑_{j ≠ i} |B_{e, j}| ≤ B_{e, i}²
      have hedge : ∀ e : Fin (n - 1),
          finSum n (fun j => if j = i then 𝟎 else kabs (pathIncidence w e i ⊠ pathIncidence w e j)) ≼
          sq (pathIncidence w e i) := by
        intro e
        by_cases h1 : i.val = e.val
        · have hj1 : (⟨e.val + 1, by omega⟩ : Fin n) ≠ i := fun h => by
            have hv := congrArg Fin.val h; simp only [] at hv; omega
          have hs := finSum_single ⟨e.val + 1, by omega⟩
            (fun j => if j = i then 𝟎 else kabs (pathIncidence w e i ⊠ pathIncidence w e j))
            (fun j hj => by
              by_cases hji : j = i
              · simp [hji]
              · simp only [hji, ↓reduceIte]
                unfold pathIncidence
                have hne1 : j.val ≠ e.val := fun h => hji (Fin.ext (by omega))
                have hne2 : j.val ≠ e.val + 1 := fun h => hj (Fin.ext h)
                simp [hne1, hne2, mul_zero, kabs_zero])
          rw [hs]
          simp only [hj1, ↓reduceIte]
          unfold pathIncidence
          have hne_s : e.val + 1 ≠ e.val := by omega
          simp only [h1, hne_s, ↓reduceIte]
          rw [mul_neg, kabs_neg, kabs_mul]
          change sq (kabs (w e)) ≼ sq (w e)
          rw [sq_kabs]; exact F.le_refl _
        · by_cases h2 : i.val = e.val + 1
          · have hj0 : (⟨e.val, by omega⟩ : Fin n) ≠ i := fun h => by
              have hv := congrArg Fin.val h; simp only [] at hv; omega
            have hs := finSum_single ⟨e.val, by omega⟩
              (fun j => if j = i then 𝟎 else kabs (pathIncidence w e i ⊠ pathIncidence w e j))
              (fun j hj => by
                by_cases hji : j = i
                · simp [hji]
                · simp only [hji, ↓reduceIte]
                  unfold pathIncidence
                  have hne1 : j.val ≠ e.val := fun h => hj (Fin.ext h)
                  have hne2 : j.val ≠ e.val + 1 := fun h => hji (Fin.ext (by omega))
                  simp [hne1, hne2, mul_zero, kabs_zero])
            rw [hs]
            simp only [hj0, ↓reduceIte]
            unfold pathIncidence
            have hne_s : e.val + 1 ≠ e.val := by omega
            simp only [h2, hne_s, ↓reduceIte]
            rw [neg_mul, kabs_neg, kabs_mul]
            change sq (kabs (w e)) ≼ sq (⊖ w e)
            rw [sq_kabs]; unfold sq; rw [neg_mul_neg]; exact F.le_refl _
          · have hzero : pathIncidence w e i = 𝟎 := by
              unfold pathIncidence; simp [h1, h2]
            rw [hzero]
            have hz : finSum n (fun j => if j = i then 𝟎 else kabs (𝟎 ⊠ pathIncidence w e j)) = 𝟎 := by
              apply finSum_eq_zero; intro j
              split
              · rfl
              · rw [zero_mul, kabs_zero]
            rw [hz]; unfold sq; rw [mul_zero]; exact F.le_refl 𝟎
      have htri : finSum n (fun j => if j = i then 𝟎 else kabs (gram (pathIncidence w) i j)) ≼
          finSum (n - 1) (fun e => finSum n (fun j => if j = i then 𝟎 else kabs (pathIncidence w e i ⊠ pathIncidence w e j))) := by
        rw [finSum_swap]
        apply finSum_le; intro j
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte]; rw [finSum_zero]; exact F.le_refl 𝟎
        · simp only [hji, ↓reduceIte]
          unfold gram matMul transpose
          exact kabs_finSum_le (fun e => pathIncidence w e i ⊠ pathIncidence w e j)
      have hsum := finSum_le hedge
      exact F.le_trans _ _ _ htri hsum
  · funext e
    unfold matVec vecZero
    have hsplit : finSum n (fun v => pathIncidence w e v ⊠ 𝟏) =
        w e ⊞ (⊖ w e) := by
      have h1 : finSum n (fun v => pathIncidence w e v ⊠ 𝟏) =
          finSum n (fun v => (if v.val = e.val then w e else 𝟎) ⊞ (if v.val = e.val + 1 then ⊖ w e else 𝟎)) := by
        apply finSum_congr; intro v
        rw [mul_one]
        unfold pathIncidence
        by_cases hv1 : v.val = e.val
        · simp [hv1, add_zero]
        · by_cases hv2 : v.val = e.val + 1
          · simp [hv2, F.zero_add]
          · simp [hv1, hv2, F.zero_add]
      rw [h1, finSum_add]
      congr 1
      · rw [finSum_single ⟨e.val, by omega⟩]
        · simp
        · intro v hv
          have hne : v.val ≠ e.val := fun h => hv (Fin.ext h)
          simp [hne]
      · rw [finSum_single ⟨e.val + 1, by omega⟩]
        · simp
        · intro v hv
          have hne : v.val ≠ e.val + 1 := fun h => hv (Fin.ext h)
          simp [hne]
    rw [hsplit, add_right_neg]

/-- Witness 2: For any M > 0, there exists a 2×2 SDD-Gram matrix A = diag(1, M) whose
    unpivoted column-0 projection error is M² while the optimal rank-1 error is 1,
    demonstrating that column pivoting is essential even on SDD-Gram matrices. -/
theorem unpivoted_fails_on_sdd (M : K) (_hM : 𝟎 ≺ M) :
    let A : Mat K 2 2 := fun i j => if i = j then (if i.val = 0 then 𝟏 else M) else 𝟎
    let A_unpiv : Mat K 2 2 := fun i j => if i.val = 0 ∧ j.val = 0 then 𝟏 else 𝟎
    let A_opt : Mat K 2 2 := fun i j => if i.val = 1 ∧ j.val = 1 then M else 𝟎
    IsSDD (gram A) ∧ HasRankLe A_opt 1 ∧
    frobNormSq (matSub A A_unpiv) = sq M ∧ frobNormSq (matSub A A_opt) = 𝟏 := by
  let A : Mat K 2 2 := fun i j => if i = j then (if i.val = 0 then 𝟏 else M) else 𝟎
  let A_unpiv : Mat K 2 2 := fun i j => if i.val = 0 ∧ j.val = 0 then 𝟏 else 𝟎
  let A_opt : Mat K 2 2 := fun i j => if i.val = 1 ∧ j.val = 1 then M else 𝟎
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- IsSDD (gram A)
    constructor
    · intro i j; unfold gram matMul transpose; exact finSum_congr (fun t => F.mul_comm _ _)
    · intro i
      have hoff0 : finSum 2 (fun j => if j = i then 𝟎 else kabs (gram A i j)) = 𝟎 := by
        apply finSum_eq_zero; intro j
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ↓reduceIte]
          have hg0 : gram A i j = 𝟎 := by
            unfold gram matMul transpose
            apply finSum_eq_zero; intro t
            dsimp only [A]
            by_cases ht : t = i
            · subst ht; simp [Ne.symm hji, mul_zero]
            · simp [ht, zero_mul]
          rw [hg0, kabs_zero]
      rw [hoff0]
      unfold gram matMul transpose
      exact finSum_nonneg (fun t => sq_nonneg (A t i))
  · -- HasRankLe A_opt 1
    refine ⟨fun i _ => if i.val = 1 then M else 𝟎, fun _ j => if j.val = 1 then 𝟏 else 𝟎, ?_⟩
    funext i j
    unfold matMul
    simp only [finSum, F.zero_add]
    by_cases hi : i.val = 1 <;> by_cases hj : j.val = 1 <;> simp [hi, hj, mul_one, mul_zero]
  · -- frobNormSq (matSub A A_unpiv) = sq M
    unfold frobNormSq matSub
    simp only [finSum, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, F.zero_add]
    simp [sub_self, sub_zero, sq, mul_zero, F.zero_add]
  · -- frobNormSq (matSub A A_opt) = 1
    unfold frobNormSq matSub
    simp only [finSum, Fin.last, Fin.castSucc, Fin.castAdd, Fin.castLE, F.zero_add]
    simp [sub_self, sub_zero, sq, F.one_mul, mul_zero, F.zero_add, add_zero]

end OrderedFieldProps

/-! ## Section 7: Axiom Audit -/

#print axioms cpqr_sdd_W_linf_bound
#print axioms cpqr_sdd_U_bounds
#print axioms cpqr_sdd_cssp_spectral
#print axioms cpqr_sdd_rrqr
#print axioms cpqr_sdd_cssp_frobenius
#print axioms pathIncidence_sdd_and_singular
#print axioms unpivoted_fails_on_sdd

end Form21771Problem41
