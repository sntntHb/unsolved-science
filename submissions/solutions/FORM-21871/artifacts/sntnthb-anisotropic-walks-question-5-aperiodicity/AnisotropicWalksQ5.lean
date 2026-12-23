/-
Complete Formal Resolution of Question 5 (and Remark 5 Conjecture) of:
Endre Csáki and Antónia Földes,
"Some Open Questions About the Anisotropic Random Walks",
Entropy 2024, 26(12), 1082.

Main Theorem (`question5_equivalence`):
For any two-dimensional anisotropic random walk with vertical transition
probabilities `p : Int → Real` satisfying `0 < ω ≤ p j ≤ 1/2` for all `j : Int`
(Condition (ii) of Theorem 15), Stenlund's Condition (iii):
  `sup_{n ≥ 0} sqrt(n) * sup_{N ≥ n} ∑_{m=n}^N (P(C_2(2m+2) = 0) - P(C_2(2m+1) = 0)) < ∞`
holds if and only if the vertical Markov chain `C_2` is aperiodic, i.e.,
  `∃ k : Int, p k < 1/2`.

Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace AnisotropicRW

/-! ## Section 1: Archimedean Ordered Field Interface -/

class Zero (R : Type) where zero : R
class One (R : Type) where one : R
instance {R : Type} [Zero R] : OfNat R 0 where ofNat := Zero.zero
instance {R : Type} [One R] : OfNat R 1 where ofNat := One.one

class OrderedField (R : Type) extends Add R, Sub R, Mul R, Div R, Neg R, LE R, LT R, Zero R, One R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, (0 : R) + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, (1 : R) * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  div_mul_cancel : ∀ a b : R, b ≠ 0 → (a / b) * b = a
  div_zero : ∀ a : R, a / 0 = 0
  zero_lt_one : (0 : R) < 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬(b ≤ a)
  add_le_add_left : ∀ {a b : R}, a ≤ b → ∀ c : R, c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, (0 : R) ≤ a → (0 : R) ≤ b → (0 : R) ≤ a * b

def ofNatR {R : Type} [OrderedField R] : Nat → R
  | 0 => 0
  | n + 1 => ofNatR n + 1

class ArchimedeanOrderedField (R : Type) extends OrderedField R where
  arch : ∀ x : R, ∃ n : Nat, x ≤ ofNatR n

section OrderedFieldTheory

variable {R : Type} [OrderedField R]

def ofIntR : Int → R
  | Int.ofNat n => ofNatR n
  | Int.negSucc n => -(ofNatR (n + 1))

def powR (a : R) : Nat → R
  | 0 => 1
  | n + 1 => powR a n * a

theorem add_zero_r (a : R) : a + 0 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem neg_add_cancel_r (a : R) : (-a) + a = 0 := by
  rw [OrderedField.add_comm, OrderedField.add_neg_cancel]

theorem mul_one_r (a : R) : a * 1 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib_r (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem add_left_cancel_r {a b c : R} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := congrArg (fun x => (-c) + x) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, neg_add_cancel_r,
      OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem add_right_cancel_r {a b c : R} (h : a + c = b + c) : a = b := by
  apply add_left_cancel_r (c := c)
  rw [OrderedField.add_comm c a, OrderedField.add_comm c b]
  exact h

theorem zero_mul_r (a : R) : (0 : R) * a = 0 := by
  have h : (0 : R) * a + (0 : R) * a = (0 : R) * a + 0 := by
    rw [← right_distrib_r, OrderedField.zero_add, add_zero_r]
  exact add_left_cancel_r h

theorem mul_zero_r (a : R) : a * (0 : R) = 0 := by
  rw [OrderedField.mul_comm, zero_mul_r]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply add_left_cancel_r (c := a)
  rw [OrderedField.add_neg_cancel, h]

theorem neg_zero_r : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (OrderedField.zero_add 0)

theorem neg_neg_r (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel_r a)

theorem neg_add_r (a b : R) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  rw [OrderedField.add_assoc, ← OrderedField.add_assoc b (-a), OrderedField.add_comm b (-a),
      OrderedField.add_assoc (-a) b (-b), OrderedField.add_neg_cancel, add_zero_r,
      OrderedField.add_neg_cancel]

theorem neg_mul_r (a b : R) : (-a) * b = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib_r, OrderedField.add_neg_cancel, zero_mul_r]

theorem mul_neg_r (a b : R) : a * (-b) = -(a * b) := by
  rw [OrderedField.mul_comm, neg_mul_r, OrderedField.mul_comm]

theorem neg_mul_neg_r (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul_r, mul_neg_r, neg_neg_r]

theorem sub_self_r (a : R) : a - a = 0 := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.add_neg_cancel]

theorem sub_zero_r (a : R) : a - 0 = a := by
  rw [OrderedField.sub_eq_add_neg, neg_zero_r, add_zero_r]

theorem zero_sub_r (a : R) : 0 - a = -a := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.zero_add]

theorem left_distrib_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg_r, ← OrderedField.sub_eq_add_neg]

theorem right_distrib_sub (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [OrderedField.mul_comm, left_distrib_sub, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem le_of_lt_r {a b : R} (h : a < b) : a ≤ b :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt_r {a b : R} (h : a < b) : ¬(b ≤ a) :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).2

theorem lt_irrefl_r (a : R) : ¬(a < a) := fun h => not_le_of_lt_r h (OrderedField.le_refl a)

theorem ne_of_lt_r {a b : R} (h : a < b) : a ≠ b := fun heq => lt_irrefl_r a (heq ▸ h)

theorem ne_of_gt_r {a b : R} (h : b < a) : a ≠ b := fun heq => lt_irrefl_r a (heq ▸ h)

theorem lt_of_le_of_lt_r {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le]
  exact ⟨OrderedField.le_trans h1 (le_of_lt_r h2), fun hca => not_le_of_lt_r h2 (OrderedField.le_trans hca h1)⟩

theorem lt_of_lt_of_le_r {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le]
  exact ⟨OrderedField.le_trans (le_of_lt_r h1) h2, fun hca => not_le_of_lt_r h1 (OrderedField.le_trans h2 hca)⟩

theorem lt_trans_r {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt_r (le_of_lt_r h1) h2

theorem lt_of_not_le_r {a b : R} (h : ¬(b ≤ a)) : a < b := by
  rw [OrderedField.lt_iff_le_not_le]
  rcases OrderedField.le_total a b with hab | hba
  · exact ⟨hab, h⟩
  · exact False.elim (h hba)

theorem add_le_add_right_r {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left h c

theorem add_le_add_r {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedField.le_trans (add_le_add_right_r h1 c) (OrderedField.add_le_add_left h2 b)

theorem add_lt_add_left_r {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.add_le_add_left (le_of_lt_r h) c, fun hcb => not_le_of_lt_r h ?_⟩
  have h1 := OrderedField.add_le_add_left hcb (-c)
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, neg_add_cancel_r,
      OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem add_lt_add_right_r {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact add_lt_add_left_r h c

theorem add_lt_add_r {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans_r (add_lt_add_right_r h1 c) (add_lt_add_left_r h2 b)

theorem sub_nonneg_r {a b : R} : (0 : R) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right_r h b
    rw [OrderedField.zero_add, OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        neg_add_cancel_r, add_zero_r] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right_r h (-b)
    rw [OrderedField.add_neg_cancel, ← OrderedField.sub_eq_add_neg] at h1
    exact h1

theorem sub_pos_r {a b : R} : (0 : R) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right_r h b
    rw [OrderedField.zero_add, OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        neg_add_cancel_r, add_zero_r] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right_r h (-b)
    rw [OrderedField.add_neg_cancel, ← OrderedField.sub_eq_add_neg] at h1
    exact h1

theorem neg_le_neg_r {a b : R} (h : a ≤ b) : -b ≤ -a := by
  rw [← sub_nonneg_r, OrderedField.sub_eq_add_neg, neg_neg_r, OrderedField.add_comm,
      ← OrderedField.sub_eq_add_neg, sub_nonneg_r]
  exact h

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : (0 : R) ≤ -a := by
  have h1 := neg_le_neg_r h
  rw [neg_zero_r] at h1
  exact h1

theorem neg_pos_of_neg {a : R} (h : a < 0) : (0 : R) < -a := by
  rw [← zero_sub_r, sub_pos_r]
  exact h

theorem mul_le_mul_of_nonneg_left_r {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  rw [← sub_nonneg_r, ← left_distrib_sub]
  exact OrderedField.mul_nonneg hc (sub_nonneg_r.mpr h)

theorem mul_le_mul_of_nonneg_right_r {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left_r h hc

theorem mul_pos_r {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.mul_nonneg (le_of_lt_r ha) (le_of_lt_r hb), fun hle => ?_⟩
  have hzero : a * b = 0 := OrderedField.le_antisymm hle (OrderedField.mul_nonneg (le_of_lt_r ha) (le_of_lt_r hb))
  have h1 : (1 / a) * (a * b) = (1 / a) * 0 := congrArg (fun x => (1 / a) * x) hzero
  rw [← OrderedField.mul_assoc, OrderedField.div_mul_cancel 1 a (ne_of_gt_r ha),
      OrderedField.one_mul, mul_zero_r] at h1
  exact ne_of_gt_r hb h1

theorem mul_lt_mul_of_pos_left_r {a b c : R} (h : a < b) (hc : (0 : R) < c) : c * a < c * b := by
  rw [← sub_pos_r, ← left_distrib_sub]
  exact mul_pos_r hc (sub_pos_r.mpr h)

theorem mul_lt_mul_of_pos_right_r {a b c : R} (h : a < b) (hc : (0 : R) < c) : a * c < b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_lt_mul_of_pos_left_r h hc

theorem mul_left_cancel_r {a b c : R} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h1 : (1 / c) * (c * a) = (1 / c) * (c * b) := congrArg (fun x => (1 / c) * x) h
  rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
      OrderedField.div_mul_cancel 1 c hc, OrderedField.one_mul, OrderedField.one_mul] at h1
  exact h1

theorem mul_div_cancel_r (a b : R) (hb : b ≠ 0) : (a * b) / b = a := by
  apply mul_left_cancel_r hb
  rw [OrderedField.mul_comm b ((a * b) / b), OrderedField.div_mul_cancel (a * b) b hb, OrderedField.mul_comm]

theorem div_self_r (a : R) (ha : a ≠ 0) : a / a = 1 := by
  have h := mul_div_cancel_r 1 a ha
  rw [OrderedField.one_mul] at h
  exact h

theorem div_pos_r {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b := by
  apply lt_of_not_le_r
  intro hle
  have h1 := mul_le_mul_of_nonneg_right_r hle (le_of_lt_r hb)
  rw [OrderedField.div_mul_cancel a b (ne_of_gt_r hb), zero_mul_r] at h1
  exact not_le_of_lt_r ha h1

theorem div_nonneg_r {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) ≤ a / b := by
  rcases OrderedField.le_total 0 (a / b) with h | h
  · exact h
  · have h1 := mul_le_mul_of_nonneg_right_r h (le_of_lt_r hb)
    rw [OrderedField.div_mul_cancel a b (ne_of_gt_r hb), zero_mul_r] at h1
    have ha0 : a = 0 := OrderedField.le_antisymm h1 ha
    subst ha0
    have h0 : (0 : R) / b = 0 := by
      apply mul_left_cancel_r (ne_of_gt_r hb)
      rw [OrderedField.mul_comm b ((0 : R) / b), OrderedField.div_mul_cancel 0 b (ne_of_gt_r hb), mul_zero_r]
    rw [h0]
    exact OrderedField.le_refl 0

theorem div_le_div_of_nonneg_right_r {a b c : R} (h : a ≤ b) (hc : (0 : R) < c) : a / c ≤ b / c := by
  rcases OrderedField.le_total (a / c) (b / c) with hle | hle
  · exact hle
  · have h1 := mul_le_mul_of_nonneg_right_r hle (le_of_lt_r hc)
    rw [OrderedField.div_mul_cancel b c (ne_of_gt_r hc), OrderedField.div_mul_cancel a c (ne_of_gt_r hc)] at h1
    have heq := OrderedField.le_antisymm h h1
    rw [heq]
    exact OrderedField.le_refl (b / c)

theorem le_div_iff_r {a b c : R} (hc : (0 : R) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right_r h (le_of_lt_r hc)
    rw [OrderedField.div_mul_cancel b c (ne_of_gt_r hc)] at h1
    exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_right_r h hc
    rw [mul_div_cancel_r a c (ne_of_gt_r hc)] at h1
    exact h1

theorem div_le_iff_r {a b c : R} (hc : (0 : R) < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right_r h (le_of_lt_r hc)
    rw [OrderedField.div_mul_cancel a c (ne_of_gt_r hc)] at h1
    exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_right_r h hc
    rw [mul_div_cancel_r b c (ne_of_gt_r hc)] at h1
    exact h1

theorem sq_nonneg_r (a : R) : (0 : R) ≤ a * a := by
  rcases OrderedField.le_total 0 a with h | h
  · exact OrderedField.mul_nonneg h h
  · rw [← neg_mul_neg_r]
    exact OrderedField.mul_nonneg (neg_nonneg_of_nonpos h) (neg_nonneg_of_nonpos h)

theorem ofNatR_nonneg (n : Nat) : (0 : R) ≤ ofNatR n := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ k ih =>
    exact OrderedField.le_trans ih (by
      have h1 := OrderedField.add_le_add_left (le_of_lt_r (OrderedField.zero_lt_one (R := R))) (ofNatR k)
      rw [add_zero_r] at h1
      exact h1)

theorem ofNatR_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNatR n := by
  cases n with
  | zero => cases hn
  | succ k =>
    have h1 := ofNatR_nonneg (R := R) k
    have h2 := add_lt_add_left_r (OrderedField.zero_lt_one (R := R)) (ofNatR (R := R) k)
    rw [add_zero_r] at h2
    exact lt_of_le_of_lt_r h1 h2

theorem ofNatR_add (m n : Nat) : ofNatR (R := R) (m + n) = ofNatR m + ofNatR n := by
  induction n with
  | zero => simp [ofNatR, add_zero_r]
  | succ k ih =>
    rw [Nat.add_succ, ofNatR, ih, ofNatR, OrderedField.add_assoc]

theorem ofNatR_mul (m n : Nat) : ofNatR (R := R) (m * n) = ofNatR m * ofNatR n := by
  induction n with
  | zero => simp [ofNatR, mul_zero_r]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatR_add, ih, ofNatR, OrderedField.left_distrib, mul_one_r]

theorem ofNatR_mono {m n : Nat} (h : m ≤ n) : ofNatR (R := R) m ≤ ofNatR n := by
  have hk : ∃ k, n = m + k := ⟨n - m, (Nat.add_sub_cancel' h).symm⟩
  rcases hk with ⟨k, rfl⟩
  rw [ofNatR_add]
  have h1 := OrderedField.add_le_add_left (ofNatR_nonneg (R := R) k) (ofNatR m)
  rw [add_zero_r] at h1
  exact h1

instance {R : Type} [OrderedField R] : Std.Associative (α := R) (· + ·) where
  assoc := OrderedField.add_assoc
instance {R : Type} [OrderedField R] : Std.Commutative (α := R) (· + ·) where
  comm := OrderedField.add_comm
instance {R : Type} [OrderedField R] : Std.Associative (α := R) (· * ·) where
  assoc := OrderedField.mul_assoc
instance {R : Type} [OrderedField R] : Std.Commutative (α := R) (· * ·) where
  comm := OrderedField.mul_comm

end OrderedFieldTheory

/-! ## Section 2: Concrete Rationals `Q` -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def RawQ.equiv (a b : RawQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem RawQ.equiv_refl (a : RawQ) : RawQ.equiv a a := rfl

theorem RawQ.equiv_symm {a b : RawQ} (h : RawQ.equiv a b) : RawQ.equiv b a := h.symm

theorem RawQ.equiv_trans {a b c : RawQ} (h1 : RawQ.equiv a b) (h2 : RawQ.equiv b c) :
    RawQ.equiv a c := by
  unfold RawQ.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have h : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h

instance rawQSetoid : Setoid RawQ where
  r := RawQ.equiv
  iseqv := ⟨RawQ.equiv_refl, RawQ.equiv_symm, RawQ.equiv_trans⟩

def Q : Type := Quotient rawQSetoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk rawQSetoid ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (by decide)

def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

def RawQ.add (a b : RawQ) : RawQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RawQ.neg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩

def RawQ.mul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RawQ.inv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩

def RawQ.le (a b : RawQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem int_mul_cancel_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hyx : y < x := Int.lt_of_not_ge hxy
    have hdiff : 0 < (x - y) * d := Int.mul_pos (Int.sub_pos.mpr hyx) hd
    rw [Int.sub_mul] at hdiff
    omega

private theorem rawQ_add_compat {a1 a2 b1 b2 : RawQ} (ha : RawQ.equiv a1 a2) (hb : RawQ.equiv b1 b2) :
    RawQ.equiv (RawQ.add a1 b1) (RawQ.add a2 b2) := by
  unfold RawQ.equiv RawQ.add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  rw [h1, h2]

private theorem rawQ_neg_compat {a1 a2 : RawQ} (ha : RawQ.equiv a1 a2) :
    RawQ.equiv (RawQ.neg a1) (RawQ.neg a2) := by
  unfold RawQ.equiv RawQ.neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem rawQ_mul_compat {a1 a2 b1 b2 : RawQ} (ha : RawQ.equiv a1 a2) (hb : RawQ.equiv b1 b2) :
    RawQ.equiv (RawQ.mul a1 b1) (RawQ.mul a2 b2) := by
  unfold RawQ.equiv RawQ.mul at *
  simp only [Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl

private theorem rawQ_inv_compat {a1 a2 : RawQ} (ha : RawQ.equiv a1 a2) :
    RawQ.equiv (RawQ.inv a1) (RawQ.inv a2) := by
  unfold RawQ.equiv RawQ.inv at *
  have hd1 : (0 : Int) < (a1.den : Int) := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < (a2.den : Int) := by have := a2.den_pos; omega
  by_cases h1 : a1.num > 0
  · have h2 : a2.num > 0 := by
      have : a2.num * (a1.den : Int) > 0 := ha ▸ Int.mul_pos h1 hd2
      by_cases hle : a2.num ≤ 0
      · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hd1); omega
      · omega
    simp only [h1, h2, ↓reduceDIte]
    have e1 : (a1.num.natAbs : Int) = a1.num := by omega
    have e2 : (a2.num.natAbs : Int) = a2.num := by omega
    rw [e1, e2, Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int)]
    exact ha.symm
  · by_cases h1n : a1.num < 0
    · have h2n : a2.num < 0 := by
        have : a2.num * (a1.den : Int) < 0 := ha ▸ Int.mul_neg_of_neg_of_pos h1n hd2
        by_cases hge : 0 ≤ a2.num
        · have := Int.mul_nonneg hge (Int.le_of_lt hd1); omega
        · omega
      have h2p : ¬(a2.num > 0) := by omega
      simp only [h1, h1n, h2p, h2n, ↓reduceDIte]
      have e1 : (a1.num.natAbs : Int) = -a1.num := by omega
      have e2 : (a2.num.natAbs : Int) = -a2.num := by omega
      rw [e1, e2, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int)]
      exact ha.symm
    · have ha1 : a1.num = 0 := by omega
      have ha2 : a2.num = 0 := by
        rw [ha1, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · omega
      have h2p : ¬(a2.num > 0) := by omega
      have h2n : ¬(a2.num < 0) := by omega
      simp only [h1, h1n, h2p, h2n, ↓reduceDIte]

private theorem rawQ_le_compat {a1 a2 b1 b2 : RawQ} (ha : RawQ.equiv a1 a2) (hb : RawQ.equiv b1 b2) :
    RawQ.le a1 b1 = RawQ.le a2 b2 := by
  apply propext
  unfold RawQ.equiv RawQ.le at *
  have ha1d := a1.den_pos; have ha2d := a2.den_pos; have hb1d := b1.den_pos; have hb2d := b2.den_pos
  have hd1 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos (by omega) (by omega)
  have hd2 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos (by omega) (by omega)
  have hL : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  have hR : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  constructor
  · intro h
    apply int_mul_cancel_pos hd1
    rw [← hL, ← hR]
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
  · intro h
    apply int_mul_cancel_pos hd2
    rw [hL, hR]
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)

instance : Zero Q where zero := Q.ofInt 0
instance : One Q where one := Q.ofInt 1

instance : Add Q where
  add := Quotient.lift₂ (fun a b => Quotient.mk rawQSetoid (RawQ.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawQ_add_compat ha hb))

instance : Neg Q where
  neg := Quotient.lift (fun a => Quotient.mk rawQSetoid (RawQ.neg a))
    (fun _ _ ha => Quotient.sound (rawQ_neg_compat ha))

instance : Sub Q where
  sub a b := a + (-b)

instance : Mul Q where
  mul := Quotient.lift₂ (fun a b => Quotient.mk rawQSetoid (RawQ.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawQ_mul_compat ha hb))

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk rawQSetoid (RawQ.inv a))
    (fun _ _ ha => Quotient.sound (rawQ_inv_compat ha))

instance : Div Q where
  div a b := a * Q.inv b

instance : LE Q where
  le := Quotient.lift₂ RawQ.le (fun _ _ _ _ ha hb => rawQ_le_compat ha hb)

instance : LT Q where
  lt a b := a ≤ b ∧ ¬(b ≤ a)

instance : OrderedField Q where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    change RawQ.equiv (RawQ.add (RawQ.add a b) c) (RawQ.add a (RawQ.add b c))
    unfold RawQ.equiv RawQ.add
    simp only [Int.natCast_mul, Int.add_mul]
    have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    rw [h1, h2, h3, Int.add_assoc]
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun a b => Quotient.sound ?_)
    change RawQ.equiv (RawQ.add a b) (RawQ.add b a)
    unfold RawQ.equiv RawQ.add
    simp only [Int.natCast_mul]
    rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (b.den : Int) (a.den : Int)]
  zero_add a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    change RawQ.equiv (RawQ.add ⟨0, 1, by decide⟩ a) a
    unfold RawQ.equiv RawQ.add
    simp only [Int.natCast_one, Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_neg_cancel a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    change RawQ.equiv (RawQ.add a (RawQ.neg a)) ⟨0, 1, by decide⟩
    unfold RawQ.equiv RawQ.add RawQ.neg
    simp only [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul, Int.add_right_neg]
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    change RawQ.equiv (RawQ.mul (RawQ.mul a b) c) (RawQ.mul a (RawQ.mul b c))
    unfold RawQ.equiv RawQ.mul
    simp only [Int.natCast_mul]
    ac_rfl
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun a b => Quotient.sound ?_)
    change RawQ.equiv (RawQ.mul a b) (RawQ.mul b a)
    unfold RawQ.equiv RawQ.mul
    simp only [Int.natCast_mul]
    ac_rfl
  one_mul a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    change RawQ.equiv (RawQ.mul ⟨1, 1, by decide⟩ a) a
    unfold RawQ.equiv RawQ.mul
    simp only [Int.one_mul, Nat.one_mul]
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    change RawQ.equiv (RawQ.mul a (RawQ.add b c)) (RawQ.add (RawQ.mul a b) (RawQ.mul a c))
    unfold RawQ.equiv RawQ.add RawQ.mul
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
              a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
    have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
              a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
    rw [h1, h2]
  div_mul_cancel a b hb := by
    refine Quotient.inductionOn₂ a b (fun a b hb => Quotient.sound ?_) hb
    have hbnz : b.num ≠ 0 := by
      intro h0
      apply hb
      apply Quotient.sound
      change RawQ.equiv b ⟨0, 1, by decide⟩
      unfold RawQ.equiv
      simp [h0]
    change RawQ.equiv (RawQ.mul (RawQ.mul a (RawQ.inv b)) b) a
    unfold RawQ.equiv RawQ.mul RawQ.inv
    by_cases hbp : b.num > 0
    · simp only [hbp, ↓reduceDIte, Int.natCast_mul]
      have eb : (b.num.natAbs : Int) = b.num := by omega
      rw [eb]; ac_rfl
    · have hbn : b.num < 0 := by omega
      simp only [hbp, hbn, ↓reduceDIte, Int.natCast_mul]
      have eb : (b.num.natAbs : Int) = -b.num := by omega
      rw [eb, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg]
      congr 1; ac_rfl
  div_zero a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    change RawQ.equiv (RawQ.mul a (RawQ.inv ⟨0, 1, by decide⟩)) ⟨0, 1, by decide⟩
    unfold RawQ.equiv RawQ.mul RawQ.inv
    simp
  zero_lt_one := by
    constructor
    · change (0 : Int) * 1 ≤ 1 * 1; omega
    · change ¬((1 : Int) * 1 ≤ 0 * 1); omega
  le_refl a := by
    refine Quotient.inductionOn a (fun a => ?_)
    exact Int.le_refl _
  le_trans {a b c} h1 h2 := by
    refine Quotient.inductionOn₃ a b c (fun a b c h1 h2 => ?_) h1 h2
    change RawQ.le a b at h1; change RawQ.le b c at h2; change RawQ.le a c
    unfold RawQ.le at *
    have hbdp := b.den_pos; have hadp := a.den_pos; have hcdp := c.den_pos
    have hbd : (0 : Int) < (b.den : Int) := by omega
    apply int_mul_cancel_pos hbd
    have m1 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (c.den : Int))
    have m2 := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ (a.den : Int))
    calc a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := m1
      _ = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := m2
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  le_antisymm {a b} h1 h2 := by
    refine Quotient.inductionOn₂ a b (fun a b h1 h2 => Quotient.sound ?_) h1 h2
    change RawQ.le a b at h1; change RawQ.le b a at h2; change RawQ.equiv a b
    unfold RawQ.equiv RawQ.le at *
    exact Int.le_antisymm h1 h2
  le_total a b := by
    refine Quotient.inductionOn₂ a b (fun a b => ?_)
    change RawQ.le a b ∨ RawQ.le b a
    unfold RawQ.le
    exact Int.le_total _ _
  lt_iff_le_not_le _ _ := Iff.rfl
  add_le_add_left {a b} h c := by
    refine Quotient.inductionOn₃ a b c (fun a b c h => ?_) h
    change RawQ.le a b at h; change RawQ.le (RawQ.add c a) (RawQ.add c b)
    unfold RawQ.le RawQ.add at *
    simp only [Int.natCast_mul, Int.add_mul]
    have hcdp := c.den_pos
    have hcd : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg (by omega) (by omega)
    have h1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
              c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by ac_rfl
    have h2 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) ≤
              b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) := by
      have hm := Int.mul_le_mul_of_nonneg_right h hcd
      have eL : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
                a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
      have eR : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
                b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
      rw [eL, eR]
      exact hm
    rw [h1]
    exact Int.add_le_add_left h2 _
  mul_nonneg {a b} ha hb := by
    refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
    change RawQ.le ⟨0, 1, by decide⟩ a at ha
    change RawQ.le ⟨0, 1, by decide⟩ b at hb
    change RawQ.le ⟨0, 1, by decide⟩ (RawQ.mul a b)
    unfold RawQ.le RawQ.mul at *
    simp only [Int.natCast_one, Int.zero_mul, Int.mul_one] at ha hb ⊢
    exact Int.mul_nonneg ha hb

instance : ArchimedeanOrderedField Q where
  arch x := by
    refine Quotient.inductionOn x (fun a => ?_)
    refine ⟨a.num.natAbs, ?_⟩
    have hnat : ∀ n : Nat, ofNatR (R := Q) n = Q.ofNat n := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [ofNatR, ih]
        apply Quotient.sound
        change RawQ.equiv (RawQ.add ⟨(k : Int), 1, by decide⟩ ⟨1, 1, by decide⟩) ⟨((k + 1 : Nat) : Int), 1, by decide⟩
        unfold RawQ.equiv RawQ.add
        dsimp; omega
    rw [hnat]
    change a.num * 1 ≤ (a.num.natAbs : Int) * (a.den : Int)
    have hadp := a.den_pos
    have h1 : a.num ≤ (a.num.natAbs : Int) := by omega
    have h2 : (a.num.natAbs : Int) * 1 ≤ (a.num.natAbs : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-! ## Section 3: Finite Sums, Vertical Markov Chain C₂, and Converse (Periodic Case) -/

section FiniteSums

variable {R : Type} [OrderedField R]

def sumFin : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

def sumRange (a b : Nat) (f : Nat → R) : R :=
  if a ≤ b then sumFin (b + 1 - a) (fun i => f (a + i)) else 0

theorem sumFin_zero (n : Nat) : sumFin (R := R) n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumFin, ih, add_zero_r]

theorem sumFin_add (n : Nat) (f g : Nat → R) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin, OrderedField.zero_add]
  | succ k ih =>
    rw [sumFin, sumFin, sumFin, ih]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (sumFin k g),
        OrderedField.add_comm (sumFin k g) (f k), OrderedField.add_assoc, OrderedField.add_assoc]

theorem sumFin_sub (n : Nat) (f g : Nat → R) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin, sub_zero_r]
  | succ k ih =>
    rw [sumFin, sumFin, sumFin, ih, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.sub_eq_add_neg, neg_add_r]
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (-sumFin k g),
        OrderedField.add_comm (-sumFin k g) (f k), OrderedField.add_assoc, OrderedField.add_assoc]

theorem sumFin_mul_left (n : Nat) (c : R) (f : Nat → R) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin, mul_zero_r]
  | succ k ih => rw [sumFin, sumFin, ih, OrderedField.left_distrib]

theorem sumFin_mul_right (n : Nat) (f : Nat → R) (c : R) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin, zero_mul_r]
  | succ k ih => rw [sumFin, sumFin, ih, right_distrib_r]

theorem sumFin_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumFin, sumFin, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFin_le {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ k ih =>
    rw [sumFin, sumFin]
    exact add_le_add_r (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumFin_nonneg {n : Nat} {f : Nat → R} (h : ∀ i, i < n → (0 : R) ≤ f i) :
    (0 : R) ≤ sumFin n f := by
  rw [← sumFin_zero (R := R) n]
  exact sumFin_le h

theorem sumFin_const (n : Nat) (c : R) :
    sumFin n (fun _ => c) = ofNatR n * c := by
  induction n with
  | zero => simp [sumFin, ofNatR, zero_mul_r]
  | succ k ih =>
    rw [sumFin, ih, ofNatR, right_distrib_r, OrderedField.one_mul]

theorem sumFin_split (a b : Nat) (f : Nat → R) :
    sumFin (a + b) f = sumFin a f + sumFin b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumFin, add_zero_r]
  | succ k ih =>
    rw [Nat.add_succ, sumFin, ih, sumFin, OrderedField.add_assoc]

theorem sumFin_single (n j : Nat) (hj : j < n) (c : R) :
    sumFin n (fun i => if i = j then c else 0) = c := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [sumFin]
    by_cases hjk : j = k
    · subst hjk
      have h0 : sumFin j (fun i => if i = j then c else 0) = 0 := by
        calc sumFin j (fun i => if i = j then c else 0)
            = sumFin j (fun _ => (0 : R)) := by
              apply sumFin_congr; intro i hi
              have hne : i ≠ j := by omega
              simp [hne]
          _ = 0 := sumFin_zero j
      rw [h0, OrderedField.zero_add]
      simp
    · have hjlt : j < k := by omega
      rw [ih hjlt]
      have hne : k ≠ j := by omega
      simp [hne, add_zero_r]

theorem sumFin_swap (m n : Nat) (f : Nat → Nat → R) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumFin]
    symm
    rw [← sumFin_zero (R := R) n]
    apply sumFin_congr
    intro j _
    rfl
  | succ k ih =>
    rw [sumFin, ih, ← sumFin_add]
    apply sumFin_congr
    intro j _
    rw [sumFin]

theorem sumFin_telescope (n : Nat) (f : Nat → R) :
    sumFin n (fun i => f i - f (i + 1)) = f 0 - f n := by
  induction n with
  | zero => simp [sumFin, sub_self_r]
  | succ k ih =>
    rw [sumFin, ih, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.sub_eq_add_neg, OrderedField.add_assoc, ← OrderedField.add_assoc (-f k),
        neg_add_cancel_r, OrderedField.zero_add]

theorem two_pos_r : (0 : R) < (1 : R) + 1 :=
  lt_trans_r OrderedField.zero_lt_one (by
    have h := add_lt_add_left_r (OrderedField.zero_lt_one (R := R)) (1 : R)
    rw [add_zero_r] at h
    exact h)

theorem half_pos_r : (0 : R) < (1 : R) / ((1 : R) + 1) :=
  div_pos_r OrderedField.zero_lt_one two_pos_r

theorem two_mul_half_r : ((1 : R) + 1) * ((1 : R) / ((1 : R) + 1)) = 1 := by
  rw [OrderedField.mul_comm, OrderedField.div_mul_cancel 1 ((1 : R) + 1) (ne_of_gt_r two_pos_r)]

end FiniteSums

section MarkovChain

variable {R : Type} [OrderedField R]

/-- Distribution of the vertical coordinate `C_2(k)` starting from `C_2(0) = 0`:
    `prob p k j = P(C_2(k) = j | C_2(0) = 0)`. -/
def prob (p : Int → R) : Nat → Int → R
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j =>
      prob p k j * (1 - ((1 : R) + 1) * p j) +
      prob p k (j - 1) * p (j - 1) +
      prob p k (j + 1) * p (j + 1)

/-- The `k`-step return probability `P(C_2(k) = 0 | C_2(0) = 0)`. -/
def returnProb (p : Int → R) (k : Nat) : R := prob p k 0

/-- The partial sum in Stenlund's Condition (iii):
    `∑_{m=n}^N (P(C_2(2m+2) = 0) - P(C_2(2m+1) = 0))`. -/
def partialSum (p : Int → R) (n N : Nat) : R :=
  sumRange n N (fun m => returnProb p (2 * m + 2) - returnProb p (2 * m + 1))

theorem prob_zero_outside (p : Int → R) (k : Nat) (j : Int) (hj : k < j.natAbs) :
    prob p k j = 0 := by
  induction k generalizing j with
  | zero =>
    unfold prob
    have hne : j ≠ 0 := by omega
    simp [hne]
  | succ m ih =>
    unfold prob
    have h1 : m < j.natAbs := by omega
    have h2 : m < (j - 1).natAbs := by omega
    have h3 : m < (j + 1).natAbs := by omega
    rw [ih j h1, ih (j - 1) h2, ih (j + 1) h3]
    simp [zero_mul_r, OrderedField.zero_add]

theorem prob_nonneg (p : Int → R)
    (hp0 : ∀ j, (0 : R) ≤ p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (k : Nat) (j : Int) : (0 : R) ≤ prob p k j := by
  induction k generalizing j with
  | zero =>
    unfold prob
    split
    · exact le_of_lt_r OrderedField.zero_lt_one
    · exact OrderedField.le_refl 0
  | succ m ih =>
    unfold prob
    have hstay : (0 : R) ≤ 1 - ((1 : R) + 1) * p j := by
      rw [sub_nonneg_r]
      have h1 := mul_le_mul_of_nonneg_left_r (hp_le j) (le_of_lt_r two_pos_r)
      rw [two_mul_half_r] at h1
      exact h1
    have t1 := OrderedField.mul_nonneg (ih j) hstay
    have t2 := OrderedField.mul_nonneg (ih (j - 1)) (hp0 (j - 1))
    have t3 := OrderedField.mul_nonneg (ih (j + 1)) (hp0 (j + 1))
    exact add_le_add_r (add_le_add_r t1 t2) t3 |> fun h => by
      rw [OrderedField.zero_add, OrderedField.zero_add] at h
      exact h

/-! ### Converse Direction: Periodic Case `∀ j, p j = 1/2` -/

section PeriodicConverse

private theorem prob_half_step (p : Int → R) (hp_half : ∀ j : Int, p j = (1 : R) / ((1 : R) + 1)) (k : Nat) (j : Int) :
    prob p (k + 1) j =
      (prob p k (j - 1) + prob p k (j + 1)) * ((1 : R) / ((1 : R) + 1)) := by
  simp only [prob]
  rw [hp_half j, hp_half (j - 1), hp_half (j + 1), two_mul_half_r, sub_self_r,
      mul_zero_r, OrderedField.zero_add, ← right_distrib_r]

private theorem prob_half_parity (p : Int → R) (hp_half : ∀ j : Int, p j = (1 : R) / ((1 : R) + 1))
    (k : Nat) (j : Int) (h : (k : Int) % 2 ≠ j % 2) :
    prob p k j = 0 := by
  induction k generalizing j with
  | zero =>
    unfold prob
    have hne : j ≠ 0 := by omega
    simp [hne]
  | succ m ih =>
    rw [prob_half_step p hp_half]
    have h1 : (m : Int) % 2 ≠ (j - 1) % 2 := by omega
    have h2 : (m : Int) % 2 ≠ (j + 1) % 2 := by omega
    rw [ih (j - 1) h1, ih (j + 1) h2, OrderedField.zero_add, zero_mul_r]

private theorem prob_half_symm (p : Int → R) (hp_half : ∀ j : Int, p j = (1 : R) / ((1 : R) + 1))
    (k : Nat) (j : Int) :
    prob p k (-j) = prob p k j := by
  induction k generalizing j with
  | zero =>
    unfold prob
    by_cases hj : j = 0
    · subst hj; simp
    · have hnj : -j ≠ 0 := by omega
      simp [hj, hnj]
  | succ m ih =>
    rw [prob_half_step p hp_half, prob_half_step p hp_half]
    have e1 : -j - 1 = -(j + 1) := by omega
    have e2 : -j + 1 = -(j - 1) := by omega
    rw [e1, e2, ih (j + 1), ih (j - 1), OrderedField.add_comm]

private theorem prob_half_sum_eq_one (p : Int → R) (hp_half : ∀ j : Int, p j = (1 : R) / ((1 : R) + 1)) (k : Nat) :
    sumFin (2 * k + 1) (fun i => prob p k ((i : Int) - (k : Int))) = 1 := by
  induction k with
  | zero =>
    simp [sumFin, prob, OrderedField.zero_add]
  | succ m ih =>
    -- Expand prob p (m+1) j = (prob p m (j-1) + prob p m (j+1)) * (1/2)
    have hstep : sumFin (2 * (m + 1) + 1) (fun i => prob p (m + 1) ((i : Int) - ((m + 1 : Nat) : Int))) =
        (sumFin (2 * (m + 1) + 1) (fun i => prob p m ((i : Int) - ((m + 1 : Nat) : Int) - 1)) +
         sumFin (2 * (m + 1) + 1) (fun i => prob p m ((i : Int) - ((m + 1 : Nat) : Int) + 1))) *
        ((1 : R) / ((1 : R) + 1)) := by
      rw [← sumFin_add, ← sumFin_mul_right]
      apply sumFin_congr
      intro i _
      exact prob_half_step p hp_half m _
    rw [hstep]
    -- First sum: shift i = r + 2 for r in 0..2m; terms i=0,1 are 0
    have hS1 : sumFin (2 * (m + 1) + 1) (fun i => prob p m ((i : Int) - ((m + 1 : Nat) : Int) - 1)) = 1 := by
      have hsplit : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
      rw [hsplit, sumFin_split]
      have h0 : sumFin 2 (fun i => prob p m ((i : Int) - ((m + 1 : Nat) : Int) - 1)) = 0 := by
        rw [sumFin, sumFin, sumFin, OrderedField.zero_add]
        have z0 := prob_zero_outside p m (((0 : Nat) : Int) - ((m + 1 : Nat) : Int) - 1) (by omega)
        have z1 := prob_zero_outside p m (((1 : Nat) : Int) - ((m + 1 : Nat) : Int) - 1) (by omega)
        rw [z0, z1, OrderedField.zero_add]
      rw [h0, OrderedField.zero_add]
      rw [← ih]
      apply sumFin_congr
      intro i _
      congr 1; omega
    -- Second sum: terms i=0..2m match ih; terms i=2m+1, 2m+2 are 0
    have hS2 : sumFin (2 * (m + 1) + 1) (fun i => prob p m ((i : Int) - ((m + 1 : Nat) : Int) + 1)) = 1 := by
      have hsplit : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [hsplit, sumFin_split]
      have htail : sumFin 2 (fun i => prob p m (((2 * m + 1 + i : Nat) : Int) - ((m + 1 : Nat) : Int) + 1)) = 0 := by
        rw [sumFin, sumFin, sumFin, OrderedField.zero_add]
        have z0 := prob_zero_outside p m (((2 * m + 1 + 0 : Nat) : Int) - ((m + 1 : Nat) : Int) + 1) (by omega)
        have z1 := prob_zero_outside p m (((2 * m + 1 + 1 : Nat) : Int) - ((m + 1 : Nat) : Int) + 1) (by omega)
        rw [z0, z1, OrderedField.zero_add]
      rw [htail, add_zero_r, ← ih]
      apply sumFin_congr
      intro i _
      congr 1; omega
    rw [hS1, hS2, two_mul_half_r]

-- Convolution for simple symmetric random walk:
-- prob p (a + b) j = ∑_{i=0}^{2a} prob p a (i - a) * prob p b (j - (i - a))
private theorem prob_half_conv (p : Int → R) (hp_half : ∀ j : Int, p j = (1 : R) / ((1 : R) + 1)) (a b : Nat) (j : Int) :
    prob p (a + b) j =
      sumFin (2 * a + 1) (fun i => prob p a ((i : Int) - (a : Int)) * prob p b (j - ((i : Int) - (a : Int)))) := by
  induction b generalizing j with
  | zero =>
    simp only [Nat.add_zero]
    by_cases hj : j.natAbs ≤ a
    · -- j = (j + a) - a with 0 ≤ j + a < 2a + 1
      have hidx : (j + (a : Int)).toNat < 2 * a + 1 := by omega
      have heq : sumFin (2 * a + 1) (fun i => prob p a ((i : Int) - (a : Int)) * prob p 0 (j - ((i : Int) - (a : Int)))) =
                 sumFin (2 * a + 1) (fun i => if i = (j + (a : Int)).toNat then prob p a j else 0) := by
        apply sumFin_congr
        intro i hi
        by_cases hcond : j - ((i : Int) - (a : Int)) = 0
        · have he : i = (j + (a : Int)).toNat := by omega
          have hej : (i : Int) - (a : Int) = j := by omega
          rw [hej]
          simp [prob, he, mul_one_r]
        · have hne : i ≠ (j + (a : Int)).toNat := by omega
          simp [prob, hcond, hne, mul_zero_r]
      rw [heq, sumFin_single (2 * a + 1) (j + (a : Int)).toNat hidx]
    · have hz := prob_zero_outside p a j (by omega)
      rw [hz]
      symm
      rw [← sumFin_zero (R := R) (2 * a + 1)]
      apply sumFin_congr
      intro i hi
      unfold prob
      have hne : j - ((i : Int) - (a : Int)) ≠ 0 := by omega
      simp [hne, mul_zero_r]
  | succ m ih =>
    rw [Nat.add_succ, prob_half_step p hp_half, ih (j - 1), ih (j + 1),
        ← sumFin_add, ← sumFin_mul_right]
    apply sumFin_congr
    intro i _
    rw [prob_half_step p hp_half]
    have e1 : j - 1 - ((i : Int) - (a : Int)) = j - ((i : Int) - (a : Int)) - 1 := by omega
    have e2 : j + 1 - ((i : Int) - (a : Int)) = j - ((i : Int) - (a : Int)) + 1 := by omega
    rw [e1, e2, ← OrderedField.left_distrib, OrderedField.mul_assoc]

private theorem two_mul_le_sq_add_sq (a b : R) :
    ((1 : R) + 1) * (a * b) ≤ a * a + b * b := by
  have h : (0 : R) ≤ (a - b) * (a - b) := sq_nonneg_r (a - b)
  have hexp : (a - b) * (a - b) = (a * a + b * b) - ((1 : R) + 1) * (a * b) := by
    rw [right_distrib_sub, left_distrib_sub, left_distrib_sub, OrderedField.mul_comm b a]
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r, right_distrib_r, OrderedField.one_mul,
        neg_add_r]
    -- Rearrange (a*a + -(a*b)) + (-(a*b) + b*b) = (a*a + b*b) + (-(a*b) + -(a*b))
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc (-(a * b)),
        OrderedField.add_comm (-(a * b) + -(a * b)) (b * b),
        ← OrderedField.add_assoc (a * a), OrderedField.add_assoc (a * a) (b * b)]
  rw [hexp, sub_nonneg_r] at h
  exact h

private theorem prob_half_le_return (p : Int → R) (hp_half : ∀ j : Int, p j = (1 : R) / ((1 : R) + 1)) (k : Nat) (j : Int) :
    prob p (2 * k) j ≤ returnProb p (2 * k) := by
  unfold returnProb
  have h2k : 2 * k = k + k := by omega
  rw [h2k, prob_half_conv p hp_half k k j, prob_half_conv p hp_half k k 0]
  -- By AM-GM: 2 * a_i * b_i ≤ a_i^2 + b_i^2
  -- First show ∑_i prob p k (j - (i - k))^2 ≤ ∑_i prob p k (i - k)^2
  -- Actually, ∑_{i=0}^{2k} prob p k (j - (i-k))^2 ≤ ∑_{r=0}^{2k} prob p k (r-k)^2
  -- because every nonzero term j - (i-k) has |j - (i-k)| ≤ k, and the map i ↦ (j - (i-k) + k) is injective!
  -- Even simpler: sum over a bigger window `M = k + j.natAbs`!
  have hconv_big : ∀ (M : Nat), k ≤ M → ∀ (z : Int),
      sumFin (2 * k + 1) (fun i => prob p k ((i : Int) - (k : Int)) * prob p k (z - ((i : Int) - (k : Int)))) =
      sumFin (2 * M + 1) (fun i => prob p k ((i : Int) - (M : Int)) * prob p k (z - ((i : Int) - (M : Int)))) := by
    intro M hM z
    have hsplit1 : 2 * M + 1 = (M - k) + ((2 * k + 1) + (M - k)) := by omega
    symm
    rw [hsplit1, sumFin_split, sumFin_split]
    have zL : sumFin (M - k) (fun i => prob p k ((i : Int) - (M : Int)) * prob p k (z - ((i : Int) - (M : Int)))) = 0 := by
      rw [← sumFin_zero (R := R) (M - k)]
      apply sumFin_congr; intro i hi
      rw [prob_zero_outside p k ((i : Int) - (M : Int)) (by omega), zero_mul_r]
    have zR : sumFin (M - k) (fun i => prob p k (((M - k + (2 * k + 1 + i) : Nat) : Int) - (M : Int)) *
                                       prob p k (z - (((M - k + (2 * k + 1 + i) : Nat) : Int) - (M : Int)))) = 0 := by
      rw [← sumFin_zero (R := R) (M - k)]
      apply sumFin_congr; intro i hi
      rw [prob_zero_outside p k (((M - k + (2 * k + 1 + i) : Nat) : Int) - (M : Int)) (by omega), zero_mul_r]
    rw [zL, OrderedField.zero_add, zR, add_zero_r]
    apply sumFin_congr; intro i _
    have he : (((M - k + i : Nat) : Int) - (M : Int)) = (i : Int) - (k : Int) := by omega
    rw [he]
  let M := k + j.natAbs
  have hkM : k ≤ M := by omega
  rw [hconv_big M hkM j, hconv_big M hkM 0]
  -- Now compare 2 * LHS ≤ 2 * RHS
  have h2pos : (0 : R) < (1 : R) + 1 := two_pos_r
  have hle2 : ((1 : R) + 1) * sumFin (2 * M + 1) (fun i => prob p k ((i : Int) - (M : Int)) * prob p k (j - ((i : Int) - (M : Int)))) ≤
              ((1 : R) + 1) * sumFin (2 * M + 1) (fun i => prob p k ((i : Int) - (M : Int)) * prob p k (0 - ((i : Int) - (M : Int)))) := by
    rw [← sumFin_mul_left]
    have h1 : sumFin (2 * M + 1) (fun i => ((1 : R) + 1) * (prob p k ((i : Int) - (M : Int)) * prob p k (j - ((i : Int) - (M : Int))))) ≤
              sumFin (2 * M + 1) (fun i => prob p k ((i : Int) - (M : Int)) * prob p k ((i : Int) - (M : Int)) +
                                           prob p k (j - ((i : Int) - (M : Int))) * prob p k (j - ((i : Int) - (M : Int)))) := by
      apply sumFin_le; intro i _
      exact two_mul_le_sq_add_sq _ _
    -- Both sums of squares equal ∑_{r=0}^{2k} prob p k (r - k)^2
    have hsq1 : sumFin (2 * M + 1) (fun i => prob p k ((i : Int) - (M : Int)) * prob p k ((i : Int) - (M : Int))) =
                sumFin (2 * M + 1) (fun i => prob p k ((i : Int) - (M : Int)) * prob p k (0 - ((i : Int) - (M : Int)))) := by
      apply sumFin_congr; intro i _
      have e : (0 : Int) - ((i : Int) - (M : Int)) = -((i : Int) - (M : Int)) := by omega
      rw [e, prob_half_symm p hp_half]
    have hsq2 : sumFin (2 * M + 1) (fun i => prob p k (j - ((i : Int) - (M : Int))) * prob p k (j - ((i : Int) - (M : Int)))) =
                sumFin (2 * k + 1) (fun r => prob p k ((r : Int) - (k : Int)) * prob p k ((r : Int) - (k : Int))) := by
      -- Map r ↦ (M + j - (r - k)) = (M + k + j - r) in [0, 2M]
      -- Split [0, 2M+1) around [j + M - k, j + M + k]
      have hlo : 0 ≤ j + (M : Int) - (k : Int) := by omega
      let a := (j + (M : Int) - (k : Int)).toNat
      let b := 2 * M + 1 - a - (2 * k + 1)
      have hsp : 2 * M + 1 = a + ((2 * k + 1) + b) := by omega
      rw [hsp, sumFin_split, sumFin_split]
      have zL : sumFin a (fun i => prob p k (j - ((i : Int) - (M : Int))) * prob p k (j - ((i : Int) - (M : Int)))) = 0 := by
        rw [← sumFin_zero (R := R) a]
        apply sumFin_congr; intro i hi
        rw [prob_zero_outside p k (j - ((i : Int) - (M : Int))) (by omega), zero_mul_r]
      have zR : sumFin b (fun i => prob p k (j - (((a + (2 * k + 1 + i) : Nat) : Int) - (M : Int))) *
                                   prob p k (j - (((a + (2 * k + 1 + i) : Nat) : Int) - (M : Int)))) = 0 := by
        rw [← sumFin_zero (R := R) b]
        apply sumFin_congr; intro i hi
        rw [prob_zero_outside p k (j - (((a + (2 * k + 1 + i) : Nat) : Int) - (M : Int))) (by omega), zero_mul_r]
      rw [zL, OrderedField.zero_add, zR, add_zero_r]
      -- Now reverse index i ↦ 2k - i via symm: prob p k (j - (a + i - M)) = prob p k (k - i) = prob p k (i - k)!
      apply sumFin_congr; intro i hi
      have he : j - (((a + i : Nat) : Int) - (M : Int)) = -((i : Int) - (k : Int)) := by omega
      rw [he, prob_half_symm p hp_half]
    have hsq3 : sumFin (2 * M + 1) (fun i => prob p k ((i : Int) - (M : Int)) * prob p k (0 - ((i : Int) - (M : Int)))) =
                sumFin (2 * k + 1) (fun r => prob p k ((r : Int) - (k : Int)) * prob p k ((r : Int) - (k : Int))) := by
      rw [← hconv_big M hkM 0]
      apply sumFin_congr; intro r _
      have e : (0 : Int) - ((r : Int) - (k : Int)) = -((r : Int) - (k : Int)) := by omega
      rw [e, prob_half_symm p hp_half]
    rw [sumFin_add, hsq1, hsq2, ← hsq3] at h1
    rw [right_distrib_r, OrderedField.one_mul]
    exact h1
  -- Cancel factor of 2 > 0
  have hdiv := div_le_div_of_nonneg_right_r hle2 h2pos
  rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.mul_comm ((1 : R) + 1),
      mul_div_cancel_r _ _ (ne_of_gt_r h2pos), mul_div_cancel_r _ _ (ne_of_gt_r h2pos)] at hdiv
  exact hdiv

private theorem returnProb_half_ge (p : Int → R) (hp_half : ∀ j : Int, p j = (1 : R) / ((1 : R) + 1)) (k : Nat) :
    (1 : R) / ofNatR (4 * k + 1) ≤ returnProb p (2 * k) := by
  have hpos : (0 : R) < ofNatR (4 * k + 1) := ofNatR_pos (by omega)
  rw [div_le_iff_r hpos]
  have hsum := prob_half_sum_eq_one p hp_half (2 * k)
  rw [← hsum]
  have hle : sumFin (2 * (2 * k) + 1) (fun i => prob p (2 * k) ((i : Int) - ((2 * k : Nat) : Int))) ≤
             sumFin (2 * (2 * k) + 1) (fun _ => returnProb p (2 * k)) := by
    apply sumFin_le; intro i _
    exact prob_half_le_return p hp_half k _
  rw [sumFin_const, OrderedField.mul_comm] at hle
  have heq : 2 * (2 * k) + 1 = 4 * k + 1 := by omega
  rw [heq] at hle ⊢
  exact hle

end PeriodicConverse

end MarkovChain

/-- In the periodic case `∀ j, p j = 1/2`, the partial sum `partialSum p 1 N`
    is unbounded above as `N → ∞`, so Condition (iii) fails. -/
theorem periodic_partialSum_unbounded {R : Type} [ArchimedeanOrderedField R]
    (p : Int → R) (hp_half : ∀ j : Int, p j = (1 : R) / ((1 : R) + 1)) :
    ∀ B : R, ∃ N : Nat, 1 ≤ N ∧ B < partialSum p 1 N := by
  intro B
  -- Each dyadic block m ∈ [2^r, 2^(r+1) - 1] (for r ≥ 0) has 2^r terms,
  -- each ≥ 1 / (4 * (2^(r+1) + 1) + 1) ≥ 1 / (13 * 2^r), so block sum ≥ 1 / 13.
  have hterm : ∀ m : Nat, (1 : R) / ofNatR (4 * m + 5) ≤
      returnProb p (2 * m + 2) - returnProb p (2 * m + 1) := by
    intro m
    have hodd : returnProb p (2 * m + 1) = 0 :=
      prob_half_parity p hp_half (2 * m + 1) 0 (by omega)
    rw [hodd, sub_zero_r]
    have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
    have h4 : 4 * (m + 1) + 1 = 4 * m + 5 := by omega
    rw [h2, ← h4]
    exact returnProb_half_ge p hp_half (m + 1)
  have hblock : ∀ r : Nat, (1 : R) / ofNatR 13 ≤
      sumFin (2 ^ r) (fun i => returnProb p (2 * (2 ^ r + i) + 2) - returnProb p (2 * (2 ^ r + i) + 1)) := by
    intro r
    have hpow_pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have h13_pos : (0 : R) < ofNatR 13 := ofNatR_pos (by decide)
    have hle1 : sumFin (2 ^ r) (fun _ => (1 : R) / ofNatR (13 * 2 ^ r)) ≤
        sumFin (2 ^ r) (fun i => returnProb p (2 * (2 ^ r + i) + 2) - returnProb p (2 * (2 ^ r + i) + 1)) := by
      apply sumFin_le; intro i hi
      apply OrderedField.le_trans _ (hterm (2 ^ r + i))
      have hd1 : (0 : R) < ofNatR (4 * (2 ^ r + i) + 5) := ofNatR_pos (by omega)
      have hd2 : (0 : R) < ofNatR (13 * 2 ^ r) := ofNatR_pos (by omega)
      rw [div_le_iff_r hd2, OrderedField.mul_comm]
      -- Need: 1 ≤ ofNatR (13 * 2^r) * (1 / ofNatR (4 * (2^r + i) + 5))
      have hle_den : ofNatR (R := R) (4 * (2 ^ r + i) + 5) ≤ ofNatR (13 * 2 ^ r) := ofNatR_mono (by omega)
      have hdiv := div_le_div_of_nonneg_right_r hle_den hd1
      rw [div_self_r _ (ne_of_gt_r hd1)] at hdiv
      have hmul : ofNatR (R := R) (13 * 2 ^ r) / ofNatR (4 * (2 ^ r + i) + 5) =
                  ofNatR (13 * 2 ^ r) * ((1 : R) / ofNatR (4 * (2 ^ r + i) + 5)) := by
        apply mul_left_cancel_r (ne_of_gt_r hd1)
        rw [OrderedField.mul_comm (ofNatR (4 * (2 ^ r + i) + 5)),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r hd1),
            OrderedField.mul_comm (ofNatR (13 * 2 ^ r)), ← OrderedField.mul_assoc,
            OrderedField.mul_comm (ofNatR (4 * (2 ^ r + i) + 5)),
            OrderedField.div_mul_cancel 1 _ (ne_of_gt_r hd1), OrderedField.one_mul]
      rw [← hmul]
      exact hdiv
    rw [sumFin_const] at hle1
    have hsimp : ofNatR (R := R) (2 ^ r) * ((1 : R) / ofNatR (13 * 2 ^ r)) = (1 : R) / ofNatR 13 := by
      have hd2 : (0 : R) < ofNatR (13 * 2 ^ r) := ofNatR_pos (by omega)
      apply mul_left_cancel_r (ne_of_gt_r h13_pos)
      rw [OrderedField.mul_comm (ofNatR 13) ((1 : R) / ofNatR 13),
          OrderedField.div_mul_cancel 1 (ofNatR 13) (ne_of_gt_r h13_pos),
          ← OrderedField.mul_assoc, ← ofNatR_mul, OrderedField.mul_comm (ofNatR (13 * 2 ^ r)),
          OrderedField.div_mul_cancel 1 (ofNatR (13 * 2 ^ r)) (ne_of_gt_r hd2)]
    rw [hsimp] at hle1
    exact hle1
  -- By induction on K: sumFin (2^K - 1) (fun i => f (1 + i)) ≥ K / 13
  have hK : ∀ K : Nat, ofNatR K * ((1 : R) / ofNatR 13) ≤
      sumFin (2 ^ K - 1) (fun i => returnProb p (2 * (1 + i) + 2) - returnProb p (2 * (1 + i) + 1)) := by
    intro K
    induction K with
    | zero =>
      simp [sumFin, ofNatR, zero_mul_r]
      exact OrderedField.le_refl 0
    | succ r ih =>
      have hpow_pos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
      have hsp : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + 2 ^ r := by
        rw [Nat.pow_succ]; omega
      rw [hsp, sumFin_split, ofNatR, right_distrib_r, OrderedField.one_mul]
      apply add_le_add_r ih
      have hcongr : sumFin (2 ^ r) (fun i => returnProb p (2 * (1 + (2 ^ r - 1 + i)) + 2) -
                                             returnProb p (2 * (1 + (2 ^ r - 1 + i)) + 1)) =
                    sumFin (2 ^ r) (fun i => returnProb p (2 * (2 ^ r + i) + 2) -
                                             returnProb p (2 * (2 ^ r + i) + 1)) := by
        apply sumFin_congr; intro i _
        have he : 1 + (2 ^ r - 1 + i) = 2 ^ r + i := by omega
        rw [he]
      rw [hcongr]
      exact hblock r
  -- Pick K via Archimedean property so that B < K / 13
  rcases ArchimedeanOrderedField.arch (ofNatR (R := R) 13 * B + 1) with ⟨K0, hK0⟩
  let K := K0 + 1
  have hpow : 2 ≤ 2 ^ K := by
    have : 1 ≤ 2 ^ K0 := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]; omega
  refine ⟨2 ^ K - 1, by omega, ?_⟩
  unfold partialSum sumRange
  have h1le : 1 ≤ 2 ^ K - 1 := by omega
  simp only [h1le, ↓reduceIte]
  have hlen : 2 ^ K - 1 + 1 - 1 = 2 ^ K - 1 := by omega
  rw [hlen]
  apply lt_of_lt_of_le_r _ (hK K)
  have h13_pos : (0 : R) < ofNatR 13 := ofNatR_pos (by decide)
  have hlt1 : ofNatR (R := R) 13 * B < ofNatR K := by
    have hlt0 : ofNatR (R := R) 13 * B < ofNatR (R := R) 13 * B + 1 := by
      have h := add_lt_add_left_r (OrderedField.zero_lt_one (R := R)) (ofNatR (R := R) 13 * B)
      rw [add_zero_r] at h; exact h
    have hK0K : ofNatR (R := R) K0 ≤ ofNatR K := ofNatR_mono (by omega)
    exact lt_of_lt_of_le_r hlt0 (OrderedField.le_trans hK0 hK0K)
  have hlt2 := mul_lt_mul_of_pos_right_r hlt1 (div_pos_r OrderedField.zero_lt_one h13_pos)
  rw [OrderedField.mul_comm (ofNatR 13) B, OrderedField.mul_assoc,
      OrderedField.mul_comm (ofNatR 13) ((1 : R) / ofNatR 13),
      OrderedField.div_mul_cancel 1 (ofNatR 13) (ne_of_gt_r h13_pos), mul_one_r] at hlt2
  exact hlt2

/-! ## Section 4: Truncated Operator P_M, Weighted Inner Product, and Algebraic Positivity -/

section TruncatedOperator

variable {R : Type} [OrderedField R]

def site (M i : Nat) : Int := (i : Int) - (M : Int)

def vAdd (u v : Nat → R) (i : Nat) : R := u i + v i
def vSub (u v : Nat → R) (i : Nat) : R := u i - v i
def vScale (c : R) (u : Nat → R) (i : Nat) : R := c * u i
def vZero : Nat → R := fun _ => 0

def delta0 (M i : Nat) : R := if i = M then 1 else 0

def applyP (p : Int → R) (M : Nat) (v : Nat → R) (i : Nat) : R :=
  if i < 2 * M + 1 then
    let pj := p (site M i)
    (1 - ((1 : R) + 1) * pj) * v i +
    (if 0 < i then pj * v (i - 1) else 0) +
    (if i + 1 < 2 * M + 1 then pj * v (i + 1) else 0)
  else 0

def applyIter (T : (Nat → R) → (Nat → R)) : Nat → (Nat → R) → (Nat → R)
  | 0, v => v
  | k + 1, v => T (applyIter T k v)

def applyH (p : Int → R) (M : Nat) (v : Nat → R) (i : Nat) : R :=
  v i + applyP p M v i

def applyX (p : Int → R) (M : Nat) (v : Nat → R) (i : Nat) : R :=
  (v i + applyP p M v i) / ((1 : R) + 1)

def applyY (p : Int → R) (M : Nat) (v : Nat → R) (i : Nat) : R :=
  (v i - applyP p M v i) / ((1 : R) + 1)

def innerPi (p : Int → R) (M : Nat) (u v : Nat → R) : R :=
  sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * (u i * v i))

def normPiSq (p : Int → R) (M : Nat) (u : Nat → R) : R :=
  innerPi p M u u

-- Basic innerPi properties
theorem innerPi_congr (p : Int → R) (M : Nat) {u1 u2 v1 v2 : Nat → R}
    (hu : ∀ i, i < 2 * M + 1 → u1 i = u2 i) (hv : ∀ i, i < 2 * M + 1 → v1 i = v2 i) :
    innerPi p M u1 v1 = innerPi p M u2 v2 := by
  unfold innerPi
  apply sumFin_congr; intro i hi
  rw [hu i hi, hv i hi]

theorem innerPi_comm (p : Int → R) (M : Nat) (u v : Nat → R) :
    innerPi p M u v = innerPi p M v u := by
  unfold innerPi
  apply sumFin_congr; intro i _
  rw [OrderedField.mul_comm (u i) (v i)]

theorem innerPi_add_left (p : Int → R) (M : Nat) (u1 u2 v : Nat → R) :
    innerPi p M (vAdd u1 u2) v = innerPi p M u1 v + innerPi p M u2 v := by
  unfold innerPi vAdd
  rw [← sumFin_add]
  apply sumFin_congr; intro i _
  rw [right_distrib_r, OrderedField.left_distrib]

theorem innerPi_add_right (p : Int → R) (M : Nat) (u v1 v2 : Nat → R) :
    innerPi p M u (vAdd v1 v2) = innerPi p M u v1 + innerPi p M u v2 := by
  rw [innerPi_comm, innerPi_add_left, innerPi_comm p M v1 u, innerPi_comm p M v2 u]

theorem innerPi_sub_left (p : Int → R) (M : Nat) (u1 u2 v : Nat → R) :
    innerPi p M (vSub u1 u2) v = innerPi p M u1 v - innerPi p M u2 v := by
  unfold innerPi vSub
  rw [← sumFin_sub]
  apply sumFin_congr; intro i _
  rw [right_distrib_sub, left_distrib_sub]

theorem innerPi_sub_right (p : Int → R) (M : Nat) (u v1 v2 : Nat → R) :
    innerPi p M u (vSub v1 v2) = innerPi p M u v1 - innerPi p M u v2 := by
  rw [innerPi_comm, innerPi_sub_left, innerPi_comm p M v1 u, innerPi_comm p M v2 u]

theorem innerPi_scale_left (p : Int → R) (M : Nat) (c : R) (u v : Nat → R) :
    innerPi p M (vScale c u) v = c * innerPi p M u v := by
  unfold innerPi vScale
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro i _
  rw [OrderedField.mul_assoc c (u i) (v i), ← OrderedField.mul_assoc ((1 : R) / p (site M i)) c,
      OrderedField.mul_comm ((1 : R) / p (site M i)) c, OrderedField.mul_assoc]

theorem innerPi_scale_right (p : Int → R) (M : Nat) (c : R) (u v : Nat → R) :
    innerPi p M u (vScale c v) = c * innerPi p M u v := by
  rw [innerPi_comm, innerPi_scale_left, innerPi_comm]

theorem innerPi_zero_left (p : Int → R) (M : Nat) (v : Nat → R) :
    innerPi p M vZero v = 0 := by
  unfold innerPi vZero
  calc sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * (0 * v i))
      = sumFin (2 * M + 1) (fun _ => (0 : R)) := by
        apply sumFin_congr; intro i _
        rw [zero_mul_r, mul_zero_r]
    _ = 0 := sumFin_zero (2 * M + 1)

theorem innerPi_nonneg (p : Int → R) (M : Nat) (hp_pos : ∀ j, (0 : R) < p j) (u : Nat → R) :
    (0 : R) ≤ innerPi p M u u := by
  unfold innerPi
  apply sumFin_nonneg; intro i _
  exact OrderedField.mul_nonneg (le_of_lt_r (div_pos_r OrderedField.zero_lt_one (hp_pos (site M i)))) (sq_nonneg_r (u i))

theorem innerPi_delta0 (p : Int → R) (M : Nat) (u : Nat → R) :
    innerPi p M u (delta0 M) = ((1 : R) / p 0) * u M := by
  unfold innerPi delta0
  have heq : sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * (u i * if i = M then 1 else 0)) =
             sumFin (2 * M + 1) (fun i => if i = M then ((1 : R) / p 0) * u M else 0) := by
    apply sumFin_congr; intro i _
    by_cases h : i = M
    · subst h
      have hs : site i i = 0 := by unfold site; omega
      simp [hs, mul_one_r]
    · simp [h, mul_zero_r]
  rw [heq, sumFin_single (2 * M + 1) M (by omega)]

-- Exact correspondence between `prob p k` and `applyIter (applyP p M) k (delta0 M)` for `k ≤ M`
theorem prob_eq_applyP_iter (p : Int → R) (M : Nat) (k : Nat) (hk : k ≤ M) :
    ∀ i : Nat, i < 2 * M + 1 →
      p (site M i) * prob p k (site M i) = p 0 * applyIter (applyP p M) k (delta0 M) i := by
  induction k with
  | zero =>
    intro i hi
    unfold applyIter delta0 prob
    by_cases h : i = M
    · subst h
      have hs : site i i = 0 := by unfold site; omega
      simp [hs]
    · have hs : site M i ≠ 0 := by unfold site; omega
      simp [h, hs, mul_zero_r]
  | succ m ih =>
    intro i hi
    have hm : m ≤ M := by omega
    simp only [applyIter]
    change p (site M i) * prob p (m + 1) (site M i) =
           p 0 * (if i < 2 * M + 1 then
             (1 - ((1 : R) + 1) * p (site M i)) * applyIter (applyP p M) m (delta0 M) i +
             (if 0 < i then p (site M i) * applyIter (applyP p M) m (delta0 M) (i - 1) else 0) +
             (if i + 1 < 2 * M + 1 then p (site M i) * applyIter (applyP p M) m (delta0 M) (i + 1) else 0)
           else 0)
    simp only [hi, ↓reduceIte]
    simp only [prob]
    have hL : p (site M i) * (prob p m (site M i) * (1 - ((1 : R) + 1) * p (site M i))) =
              p 0 * ((1 - ((1 : R) + 1) * p (site M i)) * applyIter (applyP p M) m (delta0 M) i) := by
      rw [← OrderedField.mul_assoc, ih hm i hi, OrderedField.mul_assoc,
          OrderedField.mul_comm (applyIter (applyP p M) m (delta0 M) i)]
    have hM1 : p (site M i) * (prob p m (site M i - 1) * p (site M i - 1)) =
               p 0 * (if 0 < i then p (site M i) * applyIter (applyP p M) m (delta0 M) (i - 1) else 0) := by
      by_cases h0 : 0 < i
      · simp only [h0, ↓reduceIte]
        have hs : site M (i - 1) = site M i - 1 := by unfold site; omega
        rw [← hs, OrderedField.mul_comm (prob p m (site M (i - 1))) (p (site M (i - 1))),
            ih hm (i - 1) (by omega)]
        rw [← OrderedField.mul_assoc, OrderedField.mul_comm (p (site M i)) (p 0), OrderedField.mul_assoc]
      · simp only [h0, ↓reduceIte, mul_zero_r]
        have hz := prob_zero_outside p m (site M i - 1) (by unfold site; omega)
        rw [hz, zero_mul_r, mul_zero_r]
    have hM2 : p (site M i) * (prob p m (site M i + 1) * p (site M i + 1)) =
               p 0 * (if i + 1 < 2 * M + 1 then p (site M i) * applyIter (applyP p M) m (delta0 M) (i + 1) else 0) := by
      by_cases hhi : i + 1 < 2 * M + 1
      · simp only [hhi, ↓reduceIte]
        have hs : site M (i + 1) = site M i + 1 := by unfold site; omega
        rw [← hs, OrderedField.mul_comm (prob p m (site M (i + 1))) (p (site M (i + 1))),
            ih hm (i + 1) hhi]
        rw [← OrderedField.mul_assoc, OrderedField.mul_comm (p (site M i)) (p 0), OrderedField.mul_assoc]
      · simp only [hhi, ↓reduceIte, mul_zero_r]
        have hz := prob_zero_outside p m (site M i + 1) (by unfold site; omega)
        rw [hz, zero_mul_r, mul_zero_r]
    rw [OrderedField.left_distrib, OrderedField.left_distrib, hL, hM1, hM2,
        ← OrderedField.left_distrib, ← OrderedField.left_distrib]

theorem returnProb_eq_innerPi (p : Int → R) (hp0 : (0 : R) < p 0) (M k : Nat) (hk : k ≤ M) :
    returnProb p k = p 0 * innerPi p M (applyIter (applyP p M) k (delta0 M)) (delta0 M) := by
  have h := prob_eq_applyP_iter p M k hk M (by omega)
  have hs : site M M = 0 := by unfold site; omega
  rw [hs] at h
  have hret : returnProb p k = applyIter (applyP p M) k (delta0 M) M :=
    mul_left_cancel_r (ne_of_gt_r hp0) h
  rw [hret, innerPi_delta0, ← OrderedField.mul_assoc, OrderedField.mul_comm (p 0),
      OrderedField.div_mul_cancel 1 (p 0) (ne_of_gt_r hp0), OrderedField.one_mul]

-- Linearity of applyP
theorem applyP_add (p : Int → R) (M : Nat) (u v : Nat → R) (i : Nat) :
    applyP p M (vAdd u v) i = applyP p M u i + applyP p M v i := by
  unfold applyP vAdd
  by_cases hi : i < 2 * M + 1
  · simp only [hi, ↓reduceIte]
    rw [OrderedField.left_distrib]
    by_cases h0 : 0 < i <;> by_cases hhi : i + 1 < 2 * M + 1 <;> simp only [h0, hhi, ↓reduceIte]
    · rw [OrderedField.left_distrib, OrderedField.left_distrib]
      -- (a1+a2) + (b1+b2) + (c1+c2) = (a1+b1+c1) + (a2+b2+c2)
      rw [OrderedField.add_assoc ((1 - ((1 : R) + 1) * p (site M i)) * u i),
          ← OrderedField.add_assoc ((1 - ((1 : R) + 1) * p (site M i)) * v i),
          OrderedField.add_comm ((1 - ((1 : R) + 1) * p (site M i)) * v i) (p (site M i) * u (i - 1)),
          OrderedField.add_assoc (p (site M i) * u (i - 1)),
          ← OrderedField.add_assoc ((1 - ((1 : R) + 1) * p (site M i)) * u i),
          OrderedField.add_assoc _ ((1 - ((1 : R) + 1) * p (site M i)) * v i + p (site M i) * v (i - 1)),
          ← OrderedField.add_assoc ((1 - ((1 : R) + 1) * p (site M i)) * v i + p (site M i) * v (i - 1)),
          OrderedField.add_comm ((1 - ((1 : R) + 1) * p (site M i)) * v i + p (site M i) * v (i - 1)) (p (site M i) * u (i + 1)),
          OrderedField.add_assoc (p (site M i) * u (i + 1)),
          ← OrderedField.add_assoc]
    · rw [OrderedField.left_distrib, add_zero_r, add_zero_r, add_zero_r]
      rw [OrderedField.add_assoc ((1 - ((1 : R) + 1) * p (site M i)) * u i),
          ← OrderedField.add_assoc ((1 - ((1 : R) + 1) * p (site M i)) * v i),
          OrderedField.add_comm ((1 - ((1 : R) + 1) * p (site M i)) * v i) (p (site M i) * u (i - 1)),
          OrderedField.add_assoc (p (site M i) * u (i - 1)),
          ← OrderedField.add_assoc]
    · rw [OrderedField.left_distrib, add_zero_r, add_zero_r, add_zero_r]
      rw [OrderedField.add_assoc ((1 - ((1 : R) + 1) * p (site M i)) * u i),
          ← OrderedField.add_assoc ((1 - ((1 : R) + 1) * p (site M i)) * v i),
          OrderedField.add_comm ((1 - ((1 : R) + 1) * p (site M i)) * v i) (p (site M i) * u (i + 1)),
          OrderedField.add_assoc (p (site M i) * u (i + 1)),
          ← OrderedField.add_assoc]
    · rw [add_zero_r, add_zero_r, add_zero_r, add_zero_r, add_zero_r, add_zero_r]
  · simp [hi, add_zero_r]

theorem applyP_scale (p : Int → R) (M : Nat) (c : R) (u : Nat → R) (i : Nat) :
    applyP p M (vScale c u) i = c * applyP p M u i := by
  unfold applyP vScale
  by_cases hi : i < 2 * M + 1
  · simp only [hi, ↓reduceIte]
    rw [OrderedField.left_distrib, OrderedField.left_distrib]
    congr 1
    · congr 1
      · rw [← OrderedField.mul_assoc, OrderedField.mul_comm _ c, OrderedField.mul_assoc]
      · split
        · rw [← OrderedField.mul_assoc, OrderedField.mul_comm _ c, OrderedField.mul_assoc]
        · rw [mul_zero_r]
    · split
      · rw [← OrderedField.mul_assoc, OrderedField.mul_comm _ c, OrderedField.mul_assoc]
      · rw [mul_zero_r]
  · simp [hi, mul_zero_r]

theorem applyP_sub (p : Int → R) (M : Nat) (u v : Nat → R) (i : Nat) :
    applyP p M (vSub u v) i = applyP p M u i - applyP p M v i := by
  have h1 : vSub u v = vAdd u (vScale (-(1 : R)) v) := by
    funext j; unfold vSub vAdd vScale
    rw [neg_mul_r, OrderedField.one_mul, OrderedField.sub_eq_add_neg]
  rw [h1, applyP_add, applyP_scale, neg_mul_r, OrderedField.one_mul, OrderedField.sub_eq_add_neg]

-- Symmetry of applyP in innerPi
theorem innerPi_applyP_symm (p : Int → R) (M : Nat) (hp_pos : ∀ j, (0 : R) < p j) (u v : Nat → R) :
    innerPi p M (applyP p M u) v = innerPi p M u (applyP p M v) := by
  -- Expand both sides into diagonal + off-diagonal sums
  have hcancel : ∀ i, i < 2 * M + 1 → ((1 : R) / p (site M i)) * p (site M i) = 1 :=
    fun i _ => OrderedField.div_mul_cancel 1 (p (site M i)) (ne_of_gt_r (hp_pos (site M i)))
  have hexpand : ∀ a b : Nat → R,
      innerPi p M (applyP p M a) b =
        sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * a i * b i)) +
        sumFin (2 * M) (fun i => a i * b (i + 1)) +
        sumFin (2 * M) (fun i => a (i + 1) * b i) := by
    intro a b
    unfold innerPi
    have hsplit : sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * (applyP p M a i * b i)) =
        sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * a i * b i)) +
        sumFin (2 * M + 1) (fun i => if 0 < i then a (i - 1) * b i else 0) +
        sumFin (2 * M + 1) (fun i => if i + 1 < 2 * M + 1 then a (i + 1) * b i else 0) := by
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro i hi
      unfold applyP
      simp only [hi, ↓reduceIte]
      rw [right_distrib_r, right_distrib_r, OrderedField.left_distrib, OrderedField.left_distrib]
      congr 1
      · congr 1
        · split
          · rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc, hcancel i hi, OrderedField.one_mul]
          · rw [zero_mul_r, mul_zero_r]
      · split
        · rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc, hcancel i hi, OrderedField.one_mul]
        · rw [zero_mul_r, mul_zero_r]
    rw [hsplit]
    have hS1 : sumFin (2 * M + 1) (fun i => if 0 < i then a (i - 1) * b i else 0) =
               sumFin (2 * M) (fun i => a i * b (i + 1)) := by
      have h1 : 2 * M + 1 = 1 + 2 * M := by omega
      rw [h1, sumFin_split]
      have hz : sumFin 1 (fun i => if 0 < i then a (i - 1) * b i else (0 : R)) = 0 := by
        simp [sumFin, OrderedField.zero_add]
      rw [hz, OrderedField.zero_add]
      apply sumFin_congr; intro i _
      have hadd : 1 + i = i + 1 := by omega
      simp [hadd]
    have hS2 : sumFin (2 * M + 1) (fun i => if i + 1 < 2 * M + 1 then a (i + 1) * b i else 0) =
               sumFin (2 * M) (fun i => a (i + 1) * b i) := by
      rw [sumFin]
      have hnot : ¬(2 * M + 1 < 2 * M + 1) := by omega
      simp only [hnot, ↓reduceIte, add_zero_r]
      apply sumFin_congr; intro i hi
      have hlt : i + 1 < 2 * M + 1 := by omega
      simp [hlt]
    rw [hS1, hS2]
  rw [innerPi_comm p M u (applyP p M v), hexpand u v, hexpand v u]
  have hD : sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * u i * v i)) =
            sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * v i * u i)) := by
    apply sumFin_congr; intro i _
    ac_rfl
  have hO1 : sumFin (2 * M) (fun i => u i * v (i + 1)) = sumFin (2 * M) (fun i => v (i + 1) * u i) := by
    apply sumFin_congr; intro i _; exact OrderedField.mul_comm _ _
  have hO2 : sumFin (2 * M) (fun i => u (i + 1) * v i) = sumFin (2 * M) (fun i => v i * u (i + 1)) := by
    apply sumFin_congr; intro i _; exact OrderedField.mul_comm _ _
  rw [hD, hO1, hO2, OrderedField.add_assoc, OrderedField.add_assoc]
  congr 1
  exact OrderedField.add_comm _ _

-- Helper: quadratic form of H = I + P and 2Y = I - P
theorem innerPi_applyH_nonneg (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1)) (u : Nat → R) :
    (0 : R) ≤ innerPi p M (applyH p M u) u := by
  -- Expand innerPi (u + P u) u = ∑ (2/p_i - 4) u_i^2 + u_0^2 + u_{2M}^2 + ∑_{i=0}^{2M-1} (u_i + u_{i+1})^2
  have hcancel : ∀ i, ((1 : R) / p (site M i)) * p (site M i) = 1 :=
    fun i => OrderedField.div_mul_cancel 1 (p (site M i)) (ne_of_gt_r (hp_pos (site M i)))
  have h2 : ((1 : R) + 1) * ((1 : R) + 1) = (1 : R) + 1 + ((1 : R) + 1) := by
    rw [OrderedField.left_distrib, mul_one_r]
  have hform : innerPi p M (applyH p M u) u =
      sumFin (2 * M + 1) (fun i => (((1 : R) + 1) / p (site M i) - ((1 : R) + 1 + ((1 : R) + 1))) * (u i * u i)) +
      (u 0 * u 0 + u (2 * M) * u (2 * M)) +
      sumFin (2 * M) (fun i => (u i + u (i + 1)) * (u i + u (i + 1))) := by
    -- Expand (u_i + u_{i+1})^2 = u_i^2 + u_{i+1}^2 + 2 u_i u_{i+1}
    have hsq_sum : sumFin (2 * M) (fun i => (u i + u (i + 1)) * (u i + u (i + 1))) =
        sumFin (2 * M) (fun i => u i * u i) + sumFin (2 * M) (fun i => u (i + 1) * u (i + 1)) +
        sumFin (2 * M) (fun i => u i * u (i + 1)) + sumFin (2 * M) (fun i => u (i + 1) * u i) := by
      rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr; intro i _
      rw [OrderedField.left_distrib, right_distrib_r, right_distrib_r]
      ac_rfl
    -- And (u_0^2 + u_{2M}^2) + ∑_{0..2M-1} u_i^2 + ∑_{0..2M-1} u_{i+1}^2 = 2 * ∑_{0..2M} u_i^2
    have hdiag2 : (u 0 * u 0 + u (2 * M) * u (2 * M)) +
        (sumFin (2 * M) (fun i => u i * u i) + sumFin (2 * M) (fun i => u (i + 1) * u (i + 1))) =
        sumFin (2 * M + 1) (fun i => ((1 : R) + 1) * (u i * u i)) := by
      have hA : sumFin (2 * M) (fun i => u i * u i) + u (2 * M) * u (2 * M) =
                sumFin (2 * M + 1) (fun i => u i * u i) := rfl
      have hB : u 0 * u 0 + sumFin (2 * M) (fun i => u (i + 1) * u (i + 1)) =
                sumFin (2 * M + 1) (fun i => u i * u i) := by
        have h1 : 2 * M + 1 = 1 + 2 * M := by omega
        rw [h1, sumFin_split]
        simp only [sumFin, OrderedField.zero_add]
        congr 1
        apply sumFin_congr; intro i _
        have hadd : 1 + i = i + 1 := by omega
        rw [hadd]
      have hC : sumFin (2 * M + 1) (fun i => ((1 : R) + 1) * (u i * u i)) =
                sumFin (2 * M + 1) (fun i => u i * u i) + sumFin (2 * M + 1) (fun i => u i * u i) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro i _
        rw [right_distrib_r, OrderedField.one_mul]
      calc (u 0 * u 0 + u (2 * M) * u (2 * M)) +
            (sumFin (2 * M) (fun i => u i * u i) + sumFin (2 * M) (fun i => u (i + 1) * u (i + 1)))
          = (sumFin (2 * M) (fun i => u i * u i) + u (2 * M) * u (2 * M)) +
            (u 0 * u 0 + sumFin (2 * M) (fun i => u (i + 1) * u (i + 1))) := by ac_rfl
        _ = sumFin (2 * M + 1) (fun i => u i * u i) + sumFin (2 * M + 1) (fun i => u i * u i) := by rw [hA, hB]
        _ = sumFin (2 * M + 1) (fun i => ((1 : R) + 1) * (u i * u i)) := hC.symm
    -- Now expand LHS = innerPi u u + innerPi (P u) u
    have hLHS : innerPi p M (applyH p M u) u =
        sumFin (2 * M + 1) (fun i => (((1 : R) + 1) / p (site M i) - ((1 : R) + 1)) * (u i * u i)) +
        sumFin (2 * M) (fun i => u i * u (i + 1)) +
        sumFin (2 * M) (fun i => u (i + 1) * u i) := by
      have hHadd : applyH p M u = vAdd u (applyP p M u) := rfl
      rw [hHadd, innerPi_add_left]
      -- Reuse expansion of innerPi (P u) u
      unfold innerPi
      have hPexp : sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * (applyP p M u i * u i)) =
          sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * u i * u i)) +
          sumFin (2 * M) (fun i => u i * u (i + 1)) +
          sumFin (2 * M) (fun i => u (i + 1) * u i) := by
        have hsplit : sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * (applyP p M u i * u i)) =
            sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * u i * u i)) +
            sumFin (2 * M + 1) (fun i => if 0 < i then u (i - 1) * u i else 0) +
            sumFin (2 * M + 1) (fun i => if i + 1 < 2 * M + 1 then u (i + 1) * u i else 0) := by
          rw [← sumFin_add, ← sumFin_add]
          apply sumFin_congr; intro i hi
          unfold applyP
          simp only [hi, ↓reduceIte]
          rw [right_distrib_r, right_distrib_r, OrderedField.left_distrib, OrderedField.left_distrib]
          congr 1
          · congr 1
            · split
              · rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc, hcancel i, OrderedField.one_mul]
              · rw [zero_mul_r, mul_zero_r]
          · split
            · rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc, hcancel i, OrderedField.one_mul]
            · rw [zero_mul_r, mul_zero_r]
        rw [hsplit]
        have hS1 : sumFin (2 * M + 1) (fun i => if 0 < i then u (i - 1) * u i else 0) =
                   sumFin (2 * M) (fun i => u i * u (i + 1)) := by
          have h1 : 2 * M + 1 = 1 + 2 * M := by omega
          rw [h1, sumFin_split]
          have hz : sumFin 1 (fun i => if 0 < i then u (i - 1) * u i else (0 : R)) = 0 := by
            simp [sumFin, OrderedField.zero_add]
          rw [hz, OrderedField.zero_add]
          apply sumFin_congr; intro i _
          have hadd : 1 + i = i + 1 := by omega
          simp [hadd]
        have hS2 : sumFin (2 * M + 1) (fun i => if i + 1 < 2 * M + 1 then u (i + 1) * u i else 0) =
                   sumFin (2 * M) (fun i => u (i + 1) * u i) := by
          rw [sumFin]
          have hnot : ¬(2 * M + 1 < 2 * M + 1) := by omega
          simp only [hnot, ↓reduceIte, add_zero_r]
          apply sumFin_congr; intro i hi
          have hlt : i + 1 < 2 * M + 1 := by omega
          simp [hlt]
        rw [hS1, hS2]
      rw [hPexp, ← OrderedField.add_assoc, ← OrderedField.add_assoc]
      congr 1; congr 1
      rw [← sumFin_add]
      apply sumFin_congr; intro i _
      have hterm : ((1 : R) / p (site M i)) * (u i * u i) +
          ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * u i * u i) =
          (((1 : R) + 1) / p (site M i) - ((1 : R) + 1)) * (u i * u i) := by
        have hmul : ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * u i * u i) =
                    (((1 : R) / p (site M i)) * (1 - ((1 : R) + 1) * p (site M i))) * (u i * u i) := by ac_rfl
        rw [hmul, ← right_distrib_r]
        congr 1
        rw [left_distrib_sub, mul_one_r, ← OrderedField.mul_assoc ((1 : R) / p (site M i)),
            OrderedField.mul_comm ((1 : R) / p (site M i)) ((1 : R) + 1), OrderedField.mul_assoc,
            hcancel i, mul_one_r]
        have h2div : ((1 : R) / p (site M i)) + ((1 : R) / p (site M i)) = ((1 : R) + 1) / p (site M i) := by
          apply mul_left_cancel_r (ne_of_gt_r (hp_pos (site M i)))
          rw [OrderedField.left_distrib, OrderedField.mul_comm (p (site M i)) ((1 : R) / p (site M i)),
              OrderedField.div_mul_cancel 1 _ (ne_of_gt_r (hp_pos (site M i))),
              OrderedField.mul_comm (p (site M i)),
              OrderedField.div_mul_cancel _ _ (ne_of_gt_r (hp_pos (site M i)))]
        rw [OrderedField.sub_eq_add_neg, ← OrderedField.add_assoc, h2div, ← OrderedField.sub_eq_add_neg]
      exact hterm
    -- Combine RHS using hsq_sum and hdiag2
    rw [hLHS, hsq_sum]
    -- RHS = ∑ (2/p_i - 4) u_i^2 + ((u_0^2 + u_{2M}^2) + (∑ u_i^2 + ∑ u_{i+1}^2)) + ∑ u_i u_{i+1} + ∑ u_{i+1} u_i
    rw [← OrderedField.add_assoc (sumFin (2 * M + 1) (fun i => (((1 : R) + 1) / p (site M i) - ((1 : R) + 1 + ((1 : R) + 1))) * (u i * u i)) + (u 0 * u 0 + u (2 * M) * u (2 * M))),
        ← OrderedField.add_assoc (sumFin (2 * M + 1) (fun i => (((1 : R) + 1) / p (site M i) - ((1 : R) + 1 + ((1 : R) + 1))) * (u i * u i)) + (u 0 * u 0 + u (2 * M) * u (2 * M))),
        OrderedField.add_assoc (sumFin (2 * M + 1) (fun i => (((1 : R) + 1) / p (site M i) - ((1 : R) + 1 + ((1 : R) + 1))) * (u i * u i))),
        hdiag2]
    congr 1; congr 1
    rw [← sumFin_add]
    apply sumFin_congr; intro i _
    rw [← right_distrib_r]
    congr 1
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        neg_add_r ((1 : R) + 1) ((1 : R) + 1), OrderedField.add_assoc (-((1 : R) + 1)),
        neg_add_cancel_r, add_zero_r]
  rw [hform]
  have hT1 : (0 : R) ≤ sumFin (2 * M + 1) (fun i => (((1 : R) + 1) / p (site M i) - ((1 : R) + 1 + ((1 : R) + 1))) * (u i * u i)) := by
    apply sumFin_nonneg; intro i _
    apply OrderedField.mul_nonneg _ (sq_nonneg_r (u i))
    rw [sub_nonneg_r, le_div_iff_r (hp_pos (site M i))]
    have h4pos : (0 : R) < ((1 : R) + 1) + ((1 : R) + 1) := by
      have h := add_lt_add_r (two_pos_r (R := R)) (two_pos_r (R := R))
      rw [OrderedField.zero_add] at h; exact h
    have h1 := mul_le_mul_of_nonneg_left_r (hp_le (site M i)) (le_of_lt_r h4pos)
    rw [right_distrib_r ((1 : R) + 1) ((1 : R) + 1) ((1 : R) / ((1 : R) + 1)), two_mul_half_r] at h1
    exact h1
  have hT2 : (0 : R) ≤ u 0 * u 0 + u (2 * M) * u (2 * M) := by
    have h := add_le_add_r (sq_nonneg_r (u 0)) (sq_nonneg_r (u (2 * M)))
    rw [OrderedField.zero_add] at h; exact h
  have hT3 : (0 : R) ≤ sumFin (2 * M) (fun i => (u i + u (i + 1)) * (u i + u (i + 1))) :=
    sumFin_nonneg (fun i _ => sq_nonneg_r _)
  have h := add_le_add_r (add_le_add_r hT1 hT2) hT3
  rw [OrderedField.zero_add, OrderedField.zero_add] at h
  exact h

theorem innerPi_applyX_nonneg (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1)) (u : Nat → R) :
    (0 : R) ≤ innerPi p M (applyX p M u) u := by
  have hX : applyX p M u = vScale ((1 : R) / ((1 : R) + 1)) (applyH p M u) := by
    funext i; unfold applyX applyH vScale
    apply mul_left_cancel_r (ne_of_gt_r two_pos_r)
    rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
        ← OrderedField.mul_assoc, OrderedField.mul_comm ((1 : R) + 1),
        OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r), OrderedField.one_mul]
  rw [hX, innerPi_scale_left]
  exact OrderedField.mul_nonneg (le_of_lt_r half_pos_r) (innerPi_applyH_nonneg p M hp_pos hp_le u)

theorem innerPi_applyY_nonneg (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (u : Nat → R) :
    (0 : R) ≤ innerPi p M (applyY p M u) u := by
  have hcancel : ∀ i, ((1 : R) / p (site M i)) * p (site M i) = 1 :=
    fun i => OrderedField.div_mul_cancel 1 (p (site M i)) (ne_of_gt_r (hp_pos (site M i)))
  have hY : applyY p M u = vScale ((1 : R) / ((1 : R) + 1)) (vSub u (applyP p M u)) := by
    funext i; unfold applyY vSub vScale
    apply mul_left_cancel_r (ne_of_gt_r two_pos_r)
    rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
        ← OrderedField.mul_assoc, OrderedField.mul_comm ((1 : R) + 1),
        OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r), OrderedField.one_mul]
  rw [hY, innerPi_scale_left]
  apply OrderedField.mul_nonneg (le_of_lt_r half_pos_r)
  -- Show innerPi (u - P u) u = u_0^2 + u_{2M}^2 + ∑ (u_i - u_{i+1})^2 ≥ 0
  have hform : innerPi p M (vSub u (applyP p M u)) u =
      (u 0 * u 0 + u (2 * M) * u (2 * M)) +
      sumFin (2 * M) (fun i => (u i - u (i + 1)) * (u i - u (i + 1))) := by
    have hsq_sum : sumFin (2 * M) (fun i => (u i - u (i + 1)) * (u i - u (i + 1))) =
        (sumFin (2 * M) (fun i => u i * u i) + sumFin (2 * M) (fun i => u (i + 1) * u (i + 1))) -
        (sumFin (2 * M) (fun i => u i * u (i + 1)) + sumFin (2 * M) (fun i => u (i + 1) * u i)) := by
      rw [← sumFin_add, ← sumFin_add, ← sumFin_sub]
      apply sumFin_congr; intro i _
      rw [right_distrib_sub, left_distrib_sub, left_distrib_sub]
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          OrderedField.sub_eq_add_neg, neg_add_r, neg_add_r, neg_neg_r]
      ac_rfl
    have hdiag2 : (u 0 * u 0 + u (2 * M) * u (2 * M)) +
        (sumFin (2 * M) (fun i => u i * u i) + sumFin (2 * M) (fun i => u (i + 1) * u (i + 1))) =
        sumFin (2 * M + 1) (fun i => ((1 : R) + 1) * (u i * u i)) := by
      have hA : sumFin (2 * M) (fun i => u i * u i) + u (2 * M) * u (2 * M) =
                sumFin (2 * M + 1) (fun i => u i * u i) := rfl
      have hB : u 0 * u 0 + sumFin (2 * M) (fun i => u (i + 1) * u (i + 1)) =
                sumFin (2 * M + 1) (fun i => u i * u i) := by
        have h1 : 2 * M + 1 = 1 + 2 * M := by omega
        rw [h1, sumFin_split]
        simp only [sumFin, OrderedField.zero_add]
        congr 1; apply sumFin_congr; intro i _
        have hadd : 1 + i = i + 1 := by omega
        rw [hadd]
      have hC : sumFin (2 * M + 1) (fun i => ((1 : R) + 1) * (u i * u i)) =
                sumFin (2 * M + 1) (fun i => u i * u i) + sumFin (2 * M + 1) (fun i => u i * u i) := by
        rw [← sumFin_add]; apply sumFin_congr; intro i _
        rw [right_distrib_r, OrderedField.one_mul]
      calc (u 0 * u 0 + u (2 * M) * u (2 * M)) +
            (sumFin (2 * M) (fun i => u i * u i) + sumFin (2 * M) (fun i => u (i + 1) * u (i + 1)))
          = (sumFin (2 * M) (fun i => u i * u i) + u (2 * M) * u (2 * M)) +
            (u 0 * u 0 + sumFin (2 * M) (fun i => u (i + 1) * u (i + 1))) := by ac_rfl
        _ = sumFin (2 * M + 1) (fun i => u i * u i) + sumFin (2 * M + 1) (fun i => u i * u i) := by rw [hA, hB]
        _ = sumFin (2 * M + 1) (fun i => ((1 : R) + 1) * (u i * u i)) := hC.symm
    rw [hsq_sum, OrderedField.sub_eq_add_neg, ← OrderedField.add_assoc, hdiag2, ← OrderedField.sub_eq_add_neg]
    rw [innerPi_sub_left]
    unfold innerPi
    have hPexp : sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * (applyP p M u i * u i)) =
        sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * u i * u i)) +
        (sumFin (2 * M) (fun i => u i * u (i + 1)) + sumFin (2 * M) (fun i => u (i + 1) * u i)) := by
      have hsplit : sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * (applyP p M u i * u i)) =
          sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * u i * u i)) +
          sumFin (2 * M + 1) (fun i => if 0 < i then u (i - 1) * u i else 0) +
          sumFin (2 * M + 1) (fun i => if i + 1 < 2 * M + 1 then u (i + 1) * u i else 0) := by
        rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro i hi
        unfold applyP
        simp only [hi, ↓reduceIte]
        rw [right_distrib_r, right_distrib_r, OrderedField.left_distrib, OrderedField.left_distrib]
        congr 1
        · congr 1
          · split
            · rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc, hcancel i, OrderedField.one_mul]
            · rw [zero_mul_r, mul_zero_r]
        · split
          · rw [← OrderedField.mul_assoc, ← OrderedField.mul_assoc, hcancel i, OrderedField.one_mul]
          · rw [zero_mul_r, mul_zero_r]
      rw [hsplit, OrderedField.add_assoc]
      congr 1; congr 1
      · have h1 : 2 * M + 1 = 1 + 2 * M := by omega
        rw [h1, sumFin_split]
        have hz : sumFin 1 (fun i => if 0 < i then u (i - 1) * u i else (0 : R)) = 0 := by
          simp [sumFin, OrderedField.zero_add]
        rw [hz, OrderedField.zero_add]
        apply sumFin_congr; intro i _
        have hadd : 1 + i = i + 1 := by omega
        simp [hadd]
      · rw [sumFin]
        have hnot : ¬(2 * M + 1 < 2 * M + 1) := by omega
        simp only [hnot, ↓reduceIte, add_zero_r]
        apply sumFin_congr; intro i hi
        have hlt : i + 1 < 2 * M + 1 := by omega
        simp [hlt]
    rw [hPexp, OrderedField.sub_eq_add_neg, neg_add_r, ← OrderedField.add_assoc,
        ← OrderedField.sub_eq_add_neg, ← OrderedField.sub_eq_add_neg]
    congr 1
    rw [← sumFin_sub]
    apply sumFin_congr; intro i _
    have hmul : ((1 : R) / p (site M i)) * ((1 - ((1 : R) + 1) * p (site M i)) * u i * u i) =
                (((1 : R) / p (site M i)) * (1 - ((1 : R) + 1) * p (site M i))) * (u i * u i) := by ac_rfl
    rw [hmul, ← right_distrib_sub]
    congr 1
    rw [left_distrib_sub, mul_one_r, ← OrderedField.mul_assoc ((1 : R) / p (site M i)),
        OrderedField.mul_comm ((1 : R) / p (site M i)) ((1 : R) + 1), OrderedField.mul_assoc,
        hcancel i, mul_one_r]
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r,
        ← OrderedField.add_assoc, OrderedField.add_neg_cancel, OrderedField.zero_add]
  rw [hform]
  have h1 := add_le_add_r (sq_nonneg_r (u 0)) (sq_nonneg_r (u (2 * M)))
  rw [OrderedField.zero_add] at h1
  have h2 : (0 : R) ≤ sumFin (2 * M) (fun i => (u i - u (i + 1)) * (u i - u (i + 1))) :=
    sumFin_nonneg (fun i _ => sq_nonneg_r (u i - u (i + 1)))
  have h3 := add_le_add_r h1 h2
  rw [OrderedField.zero_add] at h3
  exact h3

/-! ### Section 4b: Commuting Operator Algebra and Step 1 Resolvent Bound -/

theorem applyP_congr (p : Int → R) (M : Nat) {u v : Nat → R}
    (h : ∀ i, i < 2 * M + 1 → u i = v i) (i : Nat) :
    applyP p M u i = applyP p M v i := by
  unfold applyP
  by_cases hi : i < 2 * M + 1
  · simp only [hi, ↓reduceIte]
    rw [h i hi]
    congr 1
    · congr 1
      by_cases h0 : 0 < i
      · simp only [h0, ↓reduceIte]; rw [h (i - 1) (by omega)]
      · simp [h0]
    · by_cases hhi : i + 1 < 2 * M + 1
      · simp only [hhi, ↓reduceIte]; rw [h (i + 1) hhi]
      · simp [hhi]
  · simp [hi]

theorem applyP_iter_congr (p : Int → R) (M : Nat) (k : Nat) {u v : Nat → R}
    (h : ∀ i, i < 2 * M + 1 → u i = v i) :
    ∀ i, i < 2 * M + 1 → applyIter (applyP p M) k u i = applyIter (applyP p M) k v i := by
  induction k with
  | zero => exact h
  | succ m ih =>
    intro i _
    exact applyP_congr p M ih i

omit [OrderedField R] in
theorem applyIter_add (T : (Nat → R) → (Nat → R)) (a b : Nat) (u : Nat → R) :
    applyIter T (a + b) u = applyIter T a (applyIter T b u) := by
  induction a with
  | zero => simp [applyIter]
  | succ k ih => rw [Nat.succ_add, applyIter, applyIter, ih]

omit [OrderedField R] in
theorem applyIter_comm_step (T : (Nat → R) → (Nat → R)) (k : Nat) (u : Nat → R) :
    applyIter T k (T u) = T (applyIter T k u) := by
  induction k with
  | zero => rfl
  | succ m ih => rw [applyIter, applyIter, ih]

theorem applyP_iter_add (p : Int → R) (M k : Nat) (u v : Nat → R) :
    applyIter (applyP p M) k (vAdd u v) = vAdd (applyIter (applyP p M) k u) (applyIter (applyP p M) k v) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    funext i
    simp only [applyIter, ih]
    exact applyP_add p M _ _ i

theorem applyP_iter_sub (p : Int → R) (M k : Nat) (u v : Nat → R) :
    applyIter (applyP p M) k (vSub u v) = vSub (applyIter (applyP p M) k u) (applyIter (applyP p M) k v) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    funext i
    simp only [applyIter, ih]
    exact applyP_sub p M _ _ i

theorem applyP_iter_scale (p : Int → R) (M k : Nat) (c : R) (u : Nat → R) :
    applyIter (applyP p M) k (vScale c u) = vScale c (applyIter (applyP p M) k u) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    funext i
    simp only [applyIter, ih]
    exact applyP_scale p M c _ i

theorem innerPi_applyP_iter_symm (p : Int → R) (M : Nat) (hp_pos : ∀ j, (0 : R) < p j)
    (k : Nat) (u v : Nat → R) :
    innerPi p M (applyIter (applyP p M) k u) v = innerPi p M u (applyIter (applyP p M) k v) := by
  induction k generalizing u v with
  | zero => rfl
  | succ m ih =>
    simp only [applyIter]
    rw [innerPi_applyP_symm p M hp_pos, ih, ← applyIter_comm_step (applyP p M)]

-- Identities relating X, Y, H, P
private theorem div_two_add (a b : R) :
    a / ((1 : R) + 1) + b / ((1 : R) + 1) = (a + b) / ((1 : R) + 1) := by
  apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
  rw [OrderedField.left_distrib,
      OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
      OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
      OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r)]

private theorem div_two_sub (a b : R) :
    a / ((1 : R) + 1) - b / ((1 : R) + 1) = (a - b) / ((1 : R) + 1) := by
  apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
  rw [left_distrib_sub,
      OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
      OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
      OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r)]

private theorem mul_two_div_two (a : R) : (((1 : R) + 1) * a) / ((1 : R) + 1) = a := by
  rw [OrderedField.mul_comm, mul_div_cancel_r a ((1 : R) + 1) (ne_of_gt_r two_pos_r)]

theorem applyX_add_applyY (p : Int → R) (M : Nat) (u : Nat → R) :
    vAdd (applyX p M u) (applyY p M u) = u := by
  funext i
  unfold vAdd applyX applyY
  rw [div_two_add]
  have h : (u i + applyP p M u i) + (u i - applyP p M u i) = ((1 : R) + 1) * u i := by
    rw [OrderedField.sub_eq_add_neg]
    calc (u i + applyP p M u i) + (u i + -applyP p M u i)
        = (u i + u i) + (applyP p M u i + -applyP p M u i) := by ac_rfl
      _ = ((1 : R) + 1) * u i := by
          rw [OrderedField.add_neg_cancel, add_zero_r, right_distrib_r, OrderedField.one_mul]
  rw [h, mul_two_div_two]

theorem applyX_sub_applyY (p : Int → R) (M : Nat) (u : Nat → R) :
    vSub (applyX p M u) (applyY p M u) = applyP p M u := by
  funext i
  unfold vSub applyX applyY
  rw [div_two_sub]
  have h : (u i + applyP p M u i) - (u i - applyP p M u i) = ((1 : R) + 1) * applyP p M u i := by
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]
    calc (u i + applyP p M u i) + (-u i + applyP p M u i)
        = (u i + -u i) + (applyP p M u i + applyP p M u i) := by ac_rfl
      _ = ((1 : R) + 1) * applyP p M u i := by
          rw [OrderedField.add_neg_cancel, OrderedField.zero_add, right_distrib_r, OrderedField.one_mul]
  rw [h, mul_two_div_two]

theorem applyH_eq_two_X (p : Int → R) (M : Nat) (u : Nat → R) :
    applyH p M u = vScale ((1 : R) + 1) (applyX p M u) := by
  funext i; unfold applyH vScale applyX
  rw [OrderedField.mul_comm, OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r)]

theorem applyX_add (p : Int → R) (M : Nat) (u v : Nat → R) :
    applyX p M (vAdd u v) = vAdd (applyX p M u) (applyX p M v) := by
  funext i
  change (u i + v i + applyP p M (vAdd u v) i) / ((1 : R) + 1) =
         (u i + applyP p M u i) / ((1 : R) + 1) + (v i + applyP p M v i) / ((1 : R) + 1)
  rw [applyP_add, div_two_add]
  congr 1; ac_rfl

theorem applyX_scale (p : Int → R) (M : Nat) (c : R) (u : Nat → R) :
    applyX p M (vScale c u) = vScale c (applyX p M u) := by
  funext i
  change (c * u i + applyP p M (vScale c u) i) / ((1 : R) + 1) =
         c * ((u i + applyP p M u i) / ((1 : R) + 1))
  rw [applyP_scale, ← OrderedField.left_distrib]
  apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
  rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
      ← OrderedField.mul_assoc, OrderedField.mul_comm ((1 : R) + 1) c, OrderedField.mul_assoc,
      OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r)]

theorem applyY_add (p : Int → R) (M : Nat) (u v : Nat → R) :
    applyY p M (vAdd u v) = vAdd (applyY p M u) (applyY p M v) := by
  funext i
  change (u i + v i - applyP p M (vAdd u v) i) / ((1 : R) + 1) =
         (u i - applyP p M u i) / ((1 : R) + 1) + (v i - applyP p M v i) / ((1 : R) + 1)
  rw [applyP_add, div_two_add]
  congr 1
  rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, neg_add_r]
  ac_rfl

theorem applyY_scale (p : Int → R) (M : Nat) (c : R) (u : Nat → R) :
    applyY p M (vScale c u) = vScale c (applyY p M u) := by
  funext i
  change (c * u i - applyP p M (vScale c u) i) / ((1 : R) + 1) =
         c * ((u i - applyP p M u i) / ((1 : R) + 1))
  rw [applyP_scale, ← left_distrib_sub]
  apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
  rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
      ← OrderedField.mul_assoc, OrderedField.mul_comm ((1 : R) + 1) c, OrderedField.mul_assoc,
      OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r)]

theorem applyH_add (p : Int → R) (M : Nat) (u v : Nat → R) :
    applyH p M (vAdd u v) = vAdd (applyH p M u) (applyH p M v) := by
  funext i
  change (u i + v i) + applyP p M (vAdd u v) i = (u i + applyP p M u i) + (v i + applyP p M v i)
  rw [applyP_add]; ac_rfl

theorem applyH_scale (p : Int → R) (M : Nat) (c : R) (u : Nat → R) :
    applyH p M (vScale c u) = vScale c (applyH p M u) := by
  funext i
  change c * u i + applyP p M (vScale c u) i = c * (u i + applyP p M u i)
  rw [applyP_scale, ← OrderedField.left_distrib]

theorem applyX_comm_P (p : Int → R) (M : Nat) (u : Nat → R) :
    applyX p M (applyP p M u) = applyP p M (applyX p M u) := by
  funext i; unfold applyX
  have hscale : (fun j => (u j + applyP p M u j) / ((1 : R) + 1)) =
                vScale ((1 : R) / ((1 : R) + 1)) (vAdd u (applyP p M u)) := by
    funext j; unfold vScale vAdd
    apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
    rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
        ← OrderedField.mul_assoc, OrderedField.mul_comm ((1 : R) + 1),
        OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r), OrderedField.one_mul]
  rw [hscale, applyP_scale, applyP_add]
  apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
  rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
      ← OrderedField.mul_assoc, OrderedField.mul_comm ((1 : R) + 1),
      OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r), OrderedField.one_mul]

theorem applyY_comm_P (p : Int → R) (M : Nat) (u : Nat → R) :
    applyY p M (applyP p M u) = applyP p M (applyY p M u) := by
  funext i; unfold applyY
  have hscale : (fun j => (u j - applyP p M u j) / ((1 : R) + 1)) =
                vScale ((1 : R) / ((1 : R) + 1)) (vSub u (applyP p M u)) := by
    funext j; unfold vScale vSub
    apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
    rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
        ← OrderedField.mul_assoc, OrderedField.mul_comm ((1 : R) + 1),
        OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r), OrderedField.one_mul]
  rw [hscale, applyP_scale, applyP_sub]
  apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
  rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
      ← OrderedField.mul_assoc, OrderedField.mul_comm ((1 : R) + 1),
      OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r), OrderedField.one_mul]

theorem applyX_comm_Y (p : Int → R) (M : Nat) (u : Nat → R) :
    applyX p M (applyY p M u) = applyY p M (applyX p M u) := by
  funext i
  have h1 : applyX p M (applyY p M u) i = (applyY p M u i + applyY p M (applyP p M u) i) / ((1 : R) + 1) := by
    unfold applyX; rw [applyY_comm_P]
  have h2 : applyY p M (applyX p M u) i = (applyX p M u i - applyX p M (applyP p M u) i) / ((1 : R) + 1) := by
    unfold applyY; rw [applyX_comm_P]
  rw [h1, h2]
  unfold applyX applyY
  rw [div_two_add, div_two_sub]
  congr 1; congr 1
  rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, neg_add_r]
  calc (u i + -applyP p M u i) + (applyP p M u i + -applyP p M (applyP p M u) i)
      = u i + (-applyP p M u i + applyP p M u i) + -applyP p M (applyP p M u) i := by ac_rfl
    _ = u i + -applyP p M (applyP p M u) i := by rw [neg_add_cancel_r, add_zero_r]
    _ = u i + (applyP p M u i + -applyP p M u i) + -applyP p M (applyP p M u) i := by
        rw [OrderedField.add_neg_cancel, add_zero_r]
    _ = (u i + applyP p M u i) + (-applyP p M u i + -applyP p M (applyP p M u) i) := by ac_rfl

theorem innerPi_applyX_symm (p : Int → R) (M : Nat) (hp_pos : ∀ j, (0 : R) < p j) (u v : Nat → R) :
    innerPi p M (applyX p M u) v = innerPi p M u (applyX p M v) := by
  have hX : ∀ w, applyX p M w = vScale ((1 : R) / ((1 : R) + 1)) (vAdd w (applyP p M w)) := by
    intro w; funext i; unfold applyX vScale vAdd
    apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
    rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
        ← OrderedField.mul_assoc, OrderedField.mul_comm ((1 : R) + 1),
        OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r), OrderedField.one_mul]
  rw [hX u, hX v, innerPi_scale_left, innerPi_scale_right, innerPi_add_left, innerPi_add_right,
      innerPi_applyP_symm p M hp_pos]

theorem innerPi_applyY_symm (p : Int → R) (M : Nat) (hp_pos : ∀ j, (0 : R) < p j) (u v : Nat → R) :
    innerPi p M (applyY p M u) v = innerPi p M u (applyY p M v) := by
  have hY : ∀ w, applyY p M w = vScale ((1 : R) / ((1 : R) + 1)) (vSub w (applyP p M w)) := by
    intro w; funext i; unfold applyY vScale vSub
    apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
    rw [OrderedField.mul_comm ((1 : R) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
        ← OrderedField.mul_assoc, OrderedField.mul_comm ((1 : R) + 1),
        OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r), OrderedField.one_mul]
  rw [hY u, hY v, innerPi_scale_left, innerPi_scale_right, innerPi_sub_left, innerPi_sub_right,
      innerPi_applyP_symm p M hp_pos]

theorem innerPi_applyH_symm (p : Int → R) (M : Nat) (hp_pos : ∀ j, (0 : R) < p j) (u v : Nat → R) :
    innerPi p M (applyH p M u) v = innerPi p M u (applyH p M v) := by
  rw [applyH_eq_two_X, applyH_eq_two_X, innerPi_scale_left, innerPi_scale_right,
      innerPi_applyX_symm p M hp_pos]

theorem four_XY_eq_I_sub_P2 (p : Int → R) (M : Nat) (u : Nat → R) :
    vScale (((1 : R) + 1) * ((1 : R) + 1)) (applyX p M (applyY p M u)) =
    vSub u (applyP p M (applyP p M u)) := by
  funext i; unfold vScale vSub
  have h1 : applyX p M (applyY p M u) i = (u i - applyP p M (applyP p M u) i) / (((1 : R) + 1) * ((1 : R) + 1)) := by
    have hX : applyX p M (applyY p M u) i = (applyY p M u i + applyY p M (applyP p M u) i) / ((1 : R) + 1) := by
      unfold applyX; rw [applyY_comm_P]
    rw [hX]
    unfold applyY
    rw [div_two_add]
    have hnum : (u i - applyP p M u i) + (applyP p M u i - applyP p M (applyP p M u) i) =
                u i - applyP p M (applyP p M u) i := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
      calc (u i + -applyP p M u i) + (applyP p M u i + -applyP p M (applyP p M u) i)
          = u i + (-applyP p M u i + applyP p M u i) + -applyP p M (applyP p M u) i := by ac_rfl
        _ = u i + -applyP p M (applyP p M u) i := by rw [neg_add_cancel_r, add_zero_r]
    rw [hnum]
    have h2pos : (0 : R) < (1 : R) + 1 := two_pos_r
    have h4pos : (0 : R) < ((1 : R) + 1) * ((1 : R) + 1) := mul_pos_r h2pos h2pos
    apply mul_left_cancel_r (ne_of_gt_r h4pos)
    rw [OrderedField.mul_comm (((1 : R) + 1) * ((1 : R) + 1)),
        OrderedField.mul_comm (((1 : R) + 1) * ((1 : R) + 1)),
        OrderedField.div_mul_cancel _ _ (ne_of_gt_r h4pos)]
    calc (u i - applyP p M (applyP p M u) i) / ((1 : R) + 1) / ((1 : R) + 1) * (((1 : R) + 1) * ((1 : R) + 1))
        = ((u i - applyP p M (applyP p M u) i) / ((1 : R) + 1) / ((1 : R) + 1) * ((1 : R) + 1)) * ((1 : R) + 1) := by ac_rfl
      _ = (u i - applyP p M (applyP p M u) i) / ((1 : R) + 1) * ((1 : R) + 1) := by
          rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2pos)]
      _ = u i - applyP p M (applyP p M u) i := by
          rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2pos)]
  rw [h1, OrderedField.mul_comm,
      OrderedField.div_mul_cancel _ _ (ne_of_gt_r (mul_pos_r two_pos_r two_pos_r))]

-- Key 4-line positivity lemma: ⟨X^a Y^b u, u⟩_π ≥ 0 for all a, b : Nat!
theorem innerPi_X_pow_Y_pow_nonneg (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1)) :
    ∀ (s a b : Nat), a + b = s → ∀ u : Nat → R,
      (0 : R) ≤ innerPi p M (applyIter (applyX p M) a (applyIter (applyY p M) b u)) u := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro a b hab u
    cases a with
    | zero =>
      cases b with
      | zero => exact innerPi_nonneg p M hp_pos u
      | succ b1 =>
        cases b1 with
        | zero => exact innerPi_applyY_nonneg p M hp_pos u
        | succ b2 =>
          -- Y^(b2+2) u = Y (Y^b2 (Y u))
          have hstep : innerPi p M (applyIter (applyY p M) (b2 + 2) u) u =
                       innerPi p M (applyIter (applyY p M) b2 (applyY p M u)) (applyY p M u) := by
            simp only [applyIter]
            rw [innerPi_applyY_symm p M hp_pos, ← applyIter_comm_step (applyY p M)]
          simp only [applyIter] at hstep ⊢
          rw [hstep]
          exact ih b2 (by omega) 0 b2 (by omega) (applyY p M u)
    | succ a1 =>
      cases a1 with
      | zero =>
        cases b with
        | zero => exact innerPi_applyX_nonneg p M hp_pos hp_le u
        | succ b1 =>
          cases b1 with
          | zero =>
            -- Base case (1, 1): X Y = X (X + Y) Y = X^2 Y + X Y^2!
            have hXY : applyX p M (applyY p M u) =
                       vAdd (applyX p M (applyX p M (applyY p M u))) (applyX p M (applyY p M (applyY p M u))) := by
              have h1 := applyX_add_applyY p M (applyY p M u)
              have h2 := congrArg (applyX p M) h1
              rw [applyX_add] at h2
              exact h2.symm
            simp only [applyIter]
            rw [hXY, innerPi_add_left]
            have hT1 : (0 : R) ≤ innerPi p M (applyX p M (applyX p M (applyY p M u))) u := by
              rw [innerPi_applyX_symm p M hp_pos, applyX_comm_Y]
              exact innerPi_applyY_nonneg p M hp_pos (applyX p M u)
            have hT2 : (0 : R) ≤ innerPi p M (applyX p M (applyY p M (applyY p M u))) u := by
              rw [applyX_comm_Y, innerPi_applyY_symm p M hp_pos]
              exact innerPi_applyX_nonneg p M hp_pos hp_le (applyY p M u)
            have hsum := add_le_add_r hT1 hT2
            rw [OrderedField.zero_add] at hsum
            exact hsum
          | succ b2 =>
            -- a = 1, b = b2 + 2: pull one Y to the right and one Y inside
            have hstep : innerPi p M (applyX p M (applyIter (applyY p M) (b2 + 2) u)) u =
                         innerPi p M (applyX p M (applyIter (applyY p M) b2 (applyY p M u))) (applyY p M u) := by
              simp only [applyIter]
              rw [applyX_comm_Y, innerPi_applyY_symm p M hp_pos, ← applyIter_comm_step (applyY p M)]
            simp only [applyIter] at hstep ⊢
            rw [hstep]
            exact ih (1 + b2) (by omega) 1 b2 (by omega) (applyY p M u)
      | succ a2 =>
        -- a = a2 + 2: pull one X to the right and one X inside
        have hXcomm : ∀ k v, applyIter (applyX p M) k (applyY p M v) = applyY p M (applyIter (applyX p M) k v) := by
          intro k; induction k with
          | zero => intro v; rfl
          | succ m ihm => intro v; simp only [applyIter]; rw [ihm v, applyX_comm_Y]
        have hYcomm : ∀ k v, applyX p M (applyIter (applyY p M) k v) = applyIter (applyY p M) k (applyX p M v) := by
          intro k; induction k with
          | zero => intro v; rfl
          | succ m ihm => intro v; simp only [applyIter]; rw [applyX_comm_Y, ihm v]
        have hstep : innerPi p M (applyIter (applyX p M) (a2 + 2) (applyIter (applyY p M) b u)) u =
                     innerPi p M (applyIter (applyX p M) a2 (applyIter (applyY p M) b (applyX p M u))) (applyX p M u) := by
          simp only [applyIter]
          rw [innerPi_applyX_symm p M hp_pos, ← applyIter_comm_step (applyX p M), hYcomm b u]
        rw [hstep]
        exact ih (a2 + b) (by omega) a2 b (by omega) (applyX p M u)

theorem innerPi_X_pow_Y_pow_P2k_nonneg (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (a b k : Nat) (u : Nat → R) :
    (0 : R) ≤ innerPi p M (applyIter (applyX p M) a (applyIter (applyY p M) b (applyIter (applyP p M) (2 * k) u))) u := by
  have hXP : ∀ r v, applyIter (applyX p M) r (applyP p M v) = applyP p M (applyIter (applyX p M) r v) := by
    intro r; induction r with
    | zero => intro v; rfl
    | succ m ihm => intro v; simp only [applyIter]; rw [ihm v, applyX_comm_P]
  have hYP : ∀ r v, applyIter (applyY p M) r (applyP p M v) = applyP p M (applyIter (applyY p M) r v) := by
    intro r; induction r with
    | zero => intro v; rfl
    | succ m ihm => intro v; simp only [applyIter]; rw [ihm v, applyY_comm_P]
  have hXPk : ∀ r m v, applyIter (applyX p M) r (applyIter (applyP p M) m v) =
                       applyIter (applyP p M) m (applyIter (applyX p M) r v) := by
    intro r m; induction m with
    | zero => intro v; rfl
    | succ m' ihm => intro v; simp only [applyIter]; rw [hXP r, ihm v]
  have hYPk : ∀ r m v, applyIter (applyY p M) r (applyIter (applyP p M) m v) =
                       applyIter (applyP p M) m (applyIter (applyY p M) r v) := by
    intro r m; induction m with
    | zero => intro v; rfl
    | succ m' ihm => intro v; simp only [applyIter]; rw [hYP r, ihm v]
  have h2k : 2 * k = k + k := by omega
  rw [h2k, applyIter_add, hYPk b k, hXPk a k, innerPi_applyP_iter_symm p M hp_pos]
  exact innerPi_X_pow_Y_pow_nonneg p M hp_pos hp_le (a + b) a b rfl (applyIter (applyP p M) k u)

-- Helper: telescoping sum ∑_{j=0}^{k-1} (I - P^2) P^{2j} u = u - P^{2k} u
theorem sum_I_sub_P2_P2j (p : Int → R) (M : Nat) (k : Nat) (u v : Nat → R) :
    sumFin k (fun j => innerPi p M (vSub (applyIter (applyP p M) (2 * j) u) (applyIter (applyP p M) (2 * (j + 1)) u)) v) =
    innerPi p M (vSub u (applyIter (applyP p M) (2 * k) u)) v := by
  have htel := sumFin_telescope k (fun j => innerPi p M (applyIter (applyP p M) (2 * j) u) v)
  have heq : sumFin k (fun j => innerPi p M (vSub (applyIter (applyP p M) (2 * j) u) (applyIter (applyP p M) (2 * (j + 1)) u)) v) =
             sumFin k (fun j => innerPi p M (applyIter (applyP p M) (2 * j) u) v -
                                innerPi p M (applyIter (applyP p M) (2 * (j + 1)) u) v) := by
    apply sumFin_congr; intro j _
    exact innerPi_sub_left p M _ _ v
  rw [heq, htel, innerPi_sub_left]
  rfl

-- Helper: ⟨X^a Y^b (I - P^{2k}) P^{2r} u, u⟩ ≥ 0
theorem innerPi_X_pow_Y_pow_I_sub_P2k_nonneg (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (a b k r : Nat) (u : Nat → R) :
    (0 : R) ≤ innerPi p M (applyIter (applyX p M) a (applyIter (applyY p M) b
                (vSub (applyIter (applyP p M) (2 * r) u) (applyIter (applyP p M) (2 * (r + k)) u)))) u := by
  -- Pull X^a Y^b to v = X^a Y^b u on the right (wait: X^a Y^b is symmetric!)
  have hXY_symm : ∀ w, innerPi p M (applyIter (applyX p M) a (applyIter (applyY p M) b w)) u =
                       innerPi p M w (applyIter (applyX p M) a (applyIter (applyY p M) b u)) := by
    intro w
    have hX : ∀ c w1 w2, innerPi p M (applyIter (applyX p M) c w1) w2 = innerPi p M w1 (applyIter (applyX p M) c w2) := by
      intro c; induction c with
      | zero => intro _ _; rfl
      | succ m ihm => intro w1 w2; simp only [applyIter]; rw [innerPi_applyX_symm p M hp_pos, ihm, ← applyIter_comm_step (applyX p M)]
    have hY : ∀ c w1 w2, innerPi p M (applyIter (applyY p M) c w1) w2 = innerPi p M w1 (applyIter (applyY p M) c w2) := by
      intro c; induction c with
      | zero => intro _ _; rfl
      | succ m ihm => intro w1 w2; simp only [applyIter]; rw [innerPi_applyY_symm p M hp_pos, ihm, ← applyIter_comm_step (applyY p M)]
    have hcomm : ∀ w1, applyIter (applyY p M) b (applyIter (applyX p M) a w1) =
                       applyIter (applyX p M) a (applyIter (applyY p M) b w1) := by
      have h1 : ∀ c w1, applyIter (applyX p M) c (applyY p M w1) = applyY p M (applyIter (applyX p M) c w1) := by
        intro c; induction c with
        | zero => intro _; rfl
        | succ m ihm => intro w1; simp only [applyIter]; rw [ihm, applyX_comm_Y]
      induction b with
      | zero => intro _; rfl
      | succ m ihm => intro w1; simp only [applyIter]; rw [ihm, h1]
    rw [hX, hY, hcomm]
  rw [hXY_symm]
  have hshift : vSub (applyIter (applyP p M) (2 * r) u) (applyIter (applyP p M) (2 * (r + k)) u) =
                vSub (applyIter (applyP p M) (2 * r) u) (applyIter (applyP p M) (2 * k) (applyIter (applyP p M) (2 * r) u)) := by
    have he : 2 * (r + k) = 2 * k + 2 * r := by omega
    rw [he, applyIter_add]
  rw [hshift, ← sum_I_sub_P2_P2j p M k (applyIter (applyP p M) (2 * r) u)]
  apply sumFin_nonneg; intro j _
  have hdiff : vSub (applyIter (applyP p M) (2 * j) (applyIter (applyP p M) (2 * r) u))
                    (applyIter (applyP p M) (2 * (j + 1)) (applyIter (applyP p M) (2 * r) u)) =
               vScale (((1 : R) + 1) * ((1 : R) + 1))
                 (applyX p M (applyY p M (applyIter (applyP p M) (2 * (j + r)) u))) := by
    rw [four_XY_eq_I_sub_P2]
    have e1 : 2 * (j + r) = 2 * j + 2 * r := by omega
    have e2 : 2 * (j + 1) = 2 + 2 * j := by omega
    rw [e1, e2, applyIter_add, applyIter_add]
    rfl
  rw [hdiff, innerPi_scale_left, ← hXY_symm]
  apply OrderedField.mul_nonneg (le_of_lt_r (mul_pos_r two_pos_r two_pos_r))
  have hcombine : applyIter (applyX p M) a (applyIter (applyY p M) b (applyX p M (applyY p M (applyIter (applyP p M) (2 * (j + r)) u)))) =
                  applyIter (applyX p M) (a + 1) (applyIter (applyY p M) (b + 1) (applyIter (applyP p M) (2 * (j + r)) u)) := by
    have hYcomm : ∀ c v, applyIter (applyY p M) c (applyX p M v) = applyX p M (applyIter (applyY p M) c v) := by
      intro c; induction c with
      | zero => intro _; rfl
      | succ m ihm => intro v; simp only [applyIter]; rw [ihm, applyX_comm_Y]
    rw [hYcomm b, applyIter_comm_step (applyX p M), applyIter_comm_step (applyY p M)]
    rfl
  rw [hcombine]
  exact innerPi_X_pow_Y_pow_P2k_nonneg p M hp_pos hp_le (a + 1) (b + 1) (j + r) u

-- Key polynomial inequality: for any a ≥ 0 and n ≥ 1,
-- ⟨X^a (I - (I + 2n X) Y P^{2n}) u, u⟩_π ≥ 0!
theorem innerPi_X_pow_key_poly_nonneg (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (a n : Nat) (u : Nat → R) :
    (0 : R) ≤ innerPi p M (applyIter (applyX p M) a
                (vSub u (vAdd (applyY p M (applyIter (applyP p M) (2 * n) u))
                              (vScale (ofNatR (2 * n)) (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) u))))))) u := by
  -- Use: I - Y P^{2n} - 2n X Y P^{2n}
  --    = X P^{2n} + 2n X Y P^{2n} + (I - P^{2n} - 4n X Y P^{2n})
  --    = X P^{2n} + 2n X Y P^{2n} + 4 X Y ∑_{j=0}^{n-1} (P^{2j} - P^{2n})!
  have hdecomp :
      innerPi p M (applyIter (applyX p M) a
        (vSub u (vAdd (applyY p M (applyIter (applyP p M) (2 * n) u))
                      (vScale (ofNatR (2 * n)) (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) u))))))) u =
      innerPi p M (applyIter (applyX p M) (a + 1) (applyIter (applyP p M) (2 * n) u)) u +
      ofNatR (2 * n) * innerPi p M (applyIter (applyX p M) (a + 1) (applyY p M (applyIter (applyP p M) (2 * n) u))) u +
      (((1 : R) + 1) * ((1 : R) + 1)) *
        sumFin n (fun j => innerPi p M (applyIter (applyX p M) (a + 1) (applyIter (applyY p M) 1
          (vSub (applyIter (applyP p M) (2 * j) u) (applyIter (applyP p M) (2 * (j + (n - j))) u)))) u) := by
    have hX_symm : ∀ w, innerPi p M (applyIter (applyX p M) a w) u =
                        innerPi p M w (applyIter (applyX p M) a u) := by
      intro w
      have hX : ∀ c w1 w2, innerPi p M (applyIter (applyX p M) c w1) w2 = innerPi p M w1 (applyIter (applyX p M) c w2) := by
        intro c; induction c with
        | zero => intro _ _; rfl
        | succ m ihm => intro w1 w2; simp only [applyIter]; rw [innerPi_applyX_symm p M hp_pos, ihm, ← applyIter_comm_step (applyX p M)]
      exact hX a w u
    let v := applyIter (applyX p M) a u
    -- Rewrite LHS in terms of v
    rw [hX_symm]
    -- Rewrite each term on RHS in terms of v
    have hR1 : innerPi p M (applyIter (applyX p M) (a + 1) (applyIter (applyP p M) (2 * n) u)) u =
               innerPi p M (applyX p M (applyIter (applyP p M) (2 * n) u)) v := by
      rw [applyIter_add, applyIter, applyIter, hX_symm]
    have hR2 : innerPi p M (applyIter (applyX p M) (a + 1) (applyY p M (applyIter (applyP p M) (2 * n) u))) u =
               innerPi p M (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) u))) v := by
      rw [applyIter_add, applyIter, applyIter, hX_symm]
    have hR3 : (((1 : R) + 1) * ((1 : R) + 1)) *
        sumFin n (fun j => innerPi p M (applyIter (applyX p M) (a + 1) (applyIter (applyY p M) 1
          (vSub (applyIter (applyP p M) (2 * j) u) (applyIter (applyP p M) (2 * (j + (n - j))) u)))) u) =
        innerPi p M (vSub u (applyIter (applyP p M) (2 * n) u)) v -
        ofNatR (4 * n) * innerPi p M (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) u))) v := by
      rw [← sumFin_mul_left]
      have hcongr : sumFin n (fun j => (((1 : R) + 1) * ((1 : R) + 1)) *
            innerPi p M (applyIter (applyX p M) (a + 1) (applyIter (applyY p M) 1
              (vSub (applyIter (applyP p M) (2 * j) u) (applyIter (applyP p M) (2 * (j + (n - j))) u)))) u) =
          sumFin n (fun j => innerPi p M (vSub (applyIter (applyP p M) (2 * j) u) (applyIter (applyP p M) (2 * (j + 1)) u)) v -
                             (((1 : R) + 1) * ((1 : R) + 1)) * innerPi p M (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) u))) v) := by
        apply sumFin_congr; intro j hj
        have hnj : j + (n - j) = n := by omega
        rw [hnj, applyIter_add, applyIter, applyIter, applyIter, applyIter, hX_symm]
        rw [← innerPi_scale_left, four_XY_eq_I_sub_P2]
        -- vSub (vSub P^{2j} u P^{2n} u) (P^2 (vSub P^{2j} u P^{2n} u))
        -- = (P^{2j} u - P^{2j+2} u) - (P^{2n} u - P^{2n+2} u)
        have hPsub : ∀ u1 u2, applyP p M (vSub u1 u2) = vSub (applyP p M u1) (applyP p M u2) :=
          fun u1 u2 => funext (applyP_sub p M u1 u2)
        rw [hPsub, hPsub, innerPi_sub_left, innerPi_sub_left, innerPi_sub_left]
        have hP2n : innerPi p M (vSub (applyIter (applyP p M) (2 * n) u) (applyP p M (applyP p M (applyIter (applyP p M) (2 * n) u)))) v =
                    (((1 : R) + 1) * ((1 : R) + 1)) * innerPi p M (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) u))) v := by
          rw [← four_XY_eq_I_sub_P2, innerPi_scale_left]
        rw [innerPi_sub_left] at hP2n
        rw [← hP2n, innerPi_sub_left]
        have hj1 : 2 * (j + 1) = 2 + 2 * j := by omega
        rw [hj1, applyIter_add]
        simp only [applyIter, OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]
        ac_rfl
      rw [hcongr, sumFin_sub, sum_I_sub_P2_P2j, sumFin_const]
      congr 1
      rw [← OrderedField.mul_assoc]
      congr 1
      have h4 : ofNatR (R := R) 4 = ((1 : R) + 1) * ((1 : R) + 1) := by
        simp only [ofNatR, OrderedField.zero_add, OrderedField.left_distrib, mul_one_r, OrderedField.add_assoc]
      rw [ofNatR_mul, OrderedField.mul_comm (ofNatR 4), h4]
    rw [hR1, hR2, hR3]
    -- Now pure field algebra on innerPi!
    rw [innerPi_sub_left, innerPi_add_left, innerPi_scale_left, innerPi_sub_left]
    -- Use P^{2n} u = X P^{2n} u + Y P^{2n} u
    have hPXY : innerPi p M (applyIter (applyP p M) (2 * n) u) v =
                innerPi p M (applyX p M (applyIter (applyP p M) (2 * n) u)) v +
                innerPi p M (applyY p M (applyIter (applyP p M) (2 * n) u)) v := by
      rw [← innerPi_add_left, applyX_add_applyY]
    have h4n : ofNatR (R := R) (4 * n) = ofNatR (2 * n) + ofNatR (2 * n) := by
      have he : 4 * n = 2 * n + 2 * n := by omega
      rw [he, ofNatR_add]
    rw [hPXY, h4n, right_distrib_r]
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
        neg_add_r, neg_add_r, neg_add_r]
    let A := innerPi p M u v
    let B := innerPi p M (applyX p M (applyIter (applyP p M) (2 * n) u)) v
    let C := innerPi p M (applyY p M (applyIter (applyP p M) (2 * n) u)) v
    let D := ofNatR (2 * n) * innerPi p M (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) u))) v
    change A + (-C + -D) = B + D + (A + (-B + -C) + (-D + -D))
    calc A + (-C + -D)
        = (B + -B) + (D + -D) + (A + (-C + -D)) := by
          rw [OrderedField.add_neg_cancel, OrderedField.add_neg_cancel, OrderedField.zero_add, OrderedField.zero_add]
      _ = B + D + (A + (-B + -C) + (-D + -D)) := by ac_rfl
  rw [hdecomp]
  have h1 : (0 : R) ≤ innerPi p M (applyIter (applyX p M) (a + 1) (applyIter (applyP p M) (2 * n) u)) u := by
    have h := innerPi_X_pow_Y_pow_P2k_nonneg p M hp_pos hp_le (a + 1) 0 n u
    exact h
  have h2 : (0 : R) ≤ ofNatR (2 * n) * innerPi p M (applyIter (applyX p M) (a + 1) (applyY p M (applyIter (applyP p M) (2 * n) u))) u := by
    apply OrderedField.mul_nonneg (ofNatR_nonneg (2 * n))
    exact innerPi_X_pow_Y_pow_P2k_nonneg p M hp_pos hp_le (a + 1) 1 n u
  have h3 : (0 : R) ≤ (((1 : R) + 1) * ((1 : R) + 1)) *
      sumFin n (fun j => innerPi p M (applyIter (applyX p M) (a + 1) (applyIter (applyY p M) 1
        (vSub (applyIter (applyP p M) (2 * j) u) (applyIter (applyP p M) (2 * (j + (n - j))) u)))) u) := by
    apply OrderedField.mul_nonneg (le_of_lt_r (mul_pos_r two_pos_r two_pos_r))
    apply sumFin_nonneg; intro j _
    exact innerPi_X_pow_Y_pow_I_sub_P2k_nonneg p M hp_pos hp_le (a + 1) 1 (n - j) j u
  have h12 := add_le_add_r h1 h2
  rw [OrderedField.zero_add] at h12
  have h123 := add_le_add_r h12 h3
  rw [OrderedField.zero_add] at h123
  exact h123

/-- Step 1 Operator Bound:
    If `w` solves `H w = delta0 M` and `y` solves `y + n * H y = w` on `{0, ..., 2M}`,
    then for all `1 ≤ n ≤ N` with `2 * N + 2 ≤ M`:
      `partialSum p n N ≤ p 0 * innerPi p M y (delta0 M)`. -/
theorem step1_resolvent_bound (p : Int → R) (M n N : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (hnN : n ≤ N) (hM : 2 * N + 2 ≤ M)
    (w y : Nat → R)
    (hw : ∀ i, i < 2 * M + 1 → applyH p M w i = delta0 M i)
    (hy : ∀ i, i < 2 * M + 1 → y i + ofNatR n * applyH p M y i = w i) :
    partialSum p n N ≤ p 0 * innerPi p M y (delta0 M) := by
  -- Express partialSum p n N = p 0 * ∑_{m=n}^N ⟨P^{2m+1}(P - I) delta0, delta0⟩
  unfold partialSum sumRange
  simp only [hnN, ↓reduceIte]
  let k := N + 1 - n
  have hps : sumFin k (fun i => returnProb p (2 * (n + i) + 2) - returnProb p (2 * (n + i) + 1)) =
             p 0 * sumFin k (fun i => innerPi p M (vSub (applyIter (applyP p M) (2 * (n + i) + 2) (delta0 M))
                                                        (applyIter (applyP p M) (2 * (n + i) + 1) (delta0 M))) (delta0 M)) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro i hi
    have h1 : 2 * (n + i) + 2 ≤ M := by omega
    have h2 : 2 * (n + i) + 1 ≤ M := by omega
    rw [returnProb_eq_innerPi p (hp_pos 0) M _ h1, returnProb_eq_innerPi p (hp_pos 0) M _ h2,
        innerPi_sub_left, left_distrib_sub]
  rw [hps]
  apply mul_le_mul_of_nonneg_left_r _ (le_of_lt_r (hp_pos 0))
  -- Define d := applyH p M (vAdd y (vScale (ofNatR n) (applyH p M y))) = delta0 M on i < 2M+1
  let z := vAdd y (vScale (ofNatR n) (applyH p M y))
  have hzw : ∀ i, i < 2 * M + 1 → z i = w i := fun i hi => hy i hi
  have hHz : ∀ i, i < 2 * M + 1 → applyH p M z i = delta0 M i := by
    intro i hi
    have h1 : applyH p M z i = applyH p M w i := by
      unfold applyH; rw [hzw i hi, applyP_congr p M hzw i]
    rw [h1, hw i hi]
  -- Rewrite LHS by replacing delta0 M with applyH p M z
  have hLHS : sumFin k (fun i => innerPi p M (vSub (applyIter (applyP p M) (2 * (n + i) + 2) (delta0 M))
                                                    (applyIter (applyP p M) (2 * (n + i) + 1) (delta0 M))) (delta0 M)) =
              innerPi p M (applyH p M (vSub (applyIter (applyP p M) (2 * (n + k) + 1) z)
                                            (applyIter (applyP p M) (2 * n + 1) z))) z := by
    -- Telescope: H (P^{2m+2} - P^{2m+1}) = (P^{2m+3} - P^{2m+1})!
    have hstep : ∀ i, i < k →
        innerPi p M (vSub (applyIter (applyP p M) (2 * (n + i) + 2) (delta0 M))
                          (applyIter (applyP p M) (2 * (n + i) + 1) (delta0 M))) (delta0 M) =
        innerPi p M (applyH p M (applyIter (applyP p M) (2 * (n + (i + 1)) + 1) z)) z -
        innerPi p M (applyH p M (applyIter (applyP p M) (2 * (n + i) + 1) z)) z := by
      intro i _
      -- Replace delta0 M by applyH p M z
      have hr1 : innerPi p M (vSub (applyIter (applyP p M) (2 * (n + i) + 2) (delta0 M))
                                   (applyIter (applyP p M) (2 * (n + i) + 1) (delta0 M))) (delta0 M) =
                 innerPi p M (vSub (applyIter (applyP p M) (2 * (n + i) + 2) (applyH p M z))
                                   (applyIter (applyP p M) (2 * (n + i) + 1) (applyH p M z))) (applyH p M z) := by
        apply innerPi_congr p M
        · intro j hj; unfold vSub
          rw [applyP_iter_congr p M _ (fun r hr => (hHz r hr).symm) j hj,
              applyP_iter_congr p M _ (fun r hr => (hHz r hr).symm) j hj]
        · intro j hj; exact (hHz j hj).symm
      rw [hr1]
      -- Now use H (P^{2m+2} - P^{2m+1}) = P^{2m+3} - P^{2m+1}
      have hcommH : ∀ r v, applyIter (applyP p M) r (applyH p M v) = applyH p M (applyIter (applyP p M) r v) := by
        intro r v; unfold applyH
        have hadd : (fun j => v j + applyP p M v j) = vAdd v (applyP p M v) := rfl
        rw [hadd, applyP_iter_add, applyIter_comm_step (applyP p M)]
        rfl
      have hLHS_step : innerPi p M (vSub (applyIter (applyP p M) (2 * (n + i) + 2) (applyH p M z))
                                         (applyIter (applyP p M) (2 * (n + i) + 1) (applyH p M z))) (applyH p M z) =
                       innerPi p M (applyH p M (vSub (applyIter (applyP p M) (2 * (n + i) + 2) (applyH p M z))
                                                     (applyIter (applyP p M) (2 * (n + i) + 1) (applyH p M z)))) z :=
        (innerPi_applyH_symm p M hp_pos _ z).symm
      rw [hLHS_step, ← innerPi_sub_left]
      congr 1
      funext j
      have e1 : 2 * (n + (i + 1)) + 1 = 2 * (n + i) + 3 := by omega
      rw [e1]
      change (applyIter (applyP p M) (2 * (n + i) + 2) (applyH p M z) j -
              applyIter (applyP p M) (2 * (n + i) + 1) (applyH p M z) j) +
             applyP p M (vSub (applyIter (applyP p M) (2 * (n + i) + 2) (applyH p M z))
                              (applyIter (applyP p M) (2 * (n + i) + 1) (applyH p M z))) j =
             applyH p M (applyIter (applyP p M) (2 * (n + i) + 3) z) j -
             applyH p M (applyIter (applyP p M) (2 * (n + i) + 1) z) j
      rw [applyP_sub]
      have h23 : applyP p M (applyIter (applyP p M) (2 * (n + i) + 2) (applyH p M z)) j =
                 applyIter (applyP p M) (2 * (n + i) + 3) (applyH p M z) j := rfl
      have h12 : applyP p M (applyIter (applyP p M) (2 * (n + i) + 1) (applyH p M z)) j =
                 applyIter (applyP p M) (2 * (n + i) + 2) (applyH p M z) j := rfl
      rw [h23, h12, hcommH (2 * (n + i) + 3) z, hcommH (2 * (n + i) + 1) z]
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
      let A := applyIter (applyP p M) (2 * (n + i) + 2) (applyH p M z) j
      let B := applyH p M (applyIter (applyP p M) (2 * (n + i) + 1) z) j
      let C := applyH p M (applyIter (applyP p M) (2 * (n + i) + 3) z) j
      change (A + -B) + (C + -A) = C + -B
      calc (A + -B) + (C + -A)
          = (A + -A) + (C + -B) := by ac_rfl
        _ = C + -B := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
    -- Now telescope sumFin k
    have hsum_tel : sumFin k (fun i => innerPi p M (applyH p M (applyIter (applyP p M) (2 * (n + (i + 1)) + 1) z)) z -
                                       innerPi p M (applyH p M (applyIter (applyP p M) (2 * (n + i) + 1) z)) z) =
                    innerPi p M (applyH p M (applyIter (applyP p M) (2 * (n + k) + 1) z)) z -
                    innerPi p M (applyH p M (applyIter (applyP p M) (2 * n + 1) z)) z := by
      induction k with
      | zero => simp [sumFin, sub_self_r]
      | succ r ihr =>
        rw [sumFin, ihr, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
        let A := innerPi p M (applyH p M (applyIter (applyP p M) (2 * (n + r) + 1) z)) z
        let B := innerPi p M (applyH p M (applyIter (applyP p M) (2 * n + 1) z)) z
        let C := innerPi p M (applyH p M (applyIter (applyP p M) (2 * (n + (r + 1)) + 1) z)) z
        change (A + -B) + (C + -A) = C + -B
        calc (A + -B) + (C + -A)
            = (A + -A) + (C + -B) := by ac_rfl
          _ = C + -B := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
    rw [sumFin_congr hstep, hsum_tel, ← innerPi_sub_left]
    congr 1; funext j
    change applyH p M (applyIter (applyP p M) (2 * (n + k) + 1) z) j -
           applyH p M (applyIter (applyP p M) (2 * n + 1) z) j =
           (applyIter (applyP p M) (2 * (n + k) + 1) z j - applyIter (applyP p M) (2 * n + 1) z j) +
           applyP p M (vSub (applyIter (applyP p M) (2 * (n + k) + 1) z) (applyIter (applyP p M) (2 * n + 1) z)) j
    rw [applyP_sub]; unfold applyH
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, neg_add_r]
    ac_rfl
  rw [hLHS]
  -- Rewrite RHS = innerPi y (H z) = innerPi (H y) z = innerPi (H y) (y + n H y)
  have hRHS : innerPi p M y (delta0 M) = innerPi p M (applyH p M z) y := by
    rw [innerPi_comm]
    exact innerPi_congr p M (fun i hi => (hHz i hi).symm) (fun _ _ => rfl)
  rw [hRHS, ← sub_nonneg_r]
  -- Expand z = (I + 2n X) y and H = 2 X!
  have hz_eq : z = vAdd y (vScale (ofNatR (2 * n)) (applyX p M y)) := by
    funext i; unfold z vAdd vScale
    rw [applyH_eq_two_X]; unfold vScale
    rw [← OrderedField.mul_assoc]
    congr 1; congr 1
    have h2 : ofNatR (R := R) 2 = (1 : R) + 1 := by simp [ofNatR, OrderedField.zero_add]
    rw [ofNatR_mul, h2, OrderedField.mul_comm]
  -- Show RHS - LHS = innerPi (2X (I + 2nX) [ I + (I + 2nX) P^{2n+1}(I - P^{2k}) ] y) y ≥ 0
  -- First rewrite RHS - LHS as innerPi (H (y + P^{2n+1} (z - P^{2k} z))) z?
  -- Wait: RHS = innerPi (H z) y = innerPi (H y) z!
  -- And LHS = innerPi (H (P^{2(n+k)+1} z - P^{2n+1} z)) z = - innerPi (H (P^{2n+1}(z - P^{2k} z))) z!
  -- So RHS - LHS = innerPi (H y) z + innerPi (H (P^{2n+1}(z - P^{2k} z))) z
  --              = innerPi (H (y + P^{2n+1}(z - P^{2k} z))) z!
  -- And since P^{2n+1} = (X - Y) P^{2n} and z = (I + 2nX) y:
  -- Let B u := u - P^{2k} u. Then:
  -- y + (X - Y) P^{2n} B z = X P^{2n} B z + Y P^{2n} (I - B) z + (y - Y P^{2n} z)
  -- = X P^{2n} B z + Y P^{2n} P^{2k} z + (I - (I + 2nX) Y P^{2n}) y!
  -- Now apply H = 2X and take innerPi with z = (I + 2nX) y!
  -- Wait: for ANY symmetric commuting operator T with ⟨X^a T u, u⟩ ≥ 0 for all a and u:
  -- 1. Term 1: ⟨H X P^{2n} B z, z⟩ = 2 ⟨X^2 (I - P^{2k}) P^{2n} z, z⟩ ≥ 0!
  -- 2. Term 2: ⟨H Y P^{2n+2k} z, z⟩ = 2 ⟨X Y P^{2(n+k)} z, z⟩ ≥ 0!
  -- 3. Term 3: ⟨H (y - Y P^{2n} z), z⟩ = ⟨2X (I - (I + 2nX) Y P^{2n}) y, (I + 2nX) y⟩
  --          = 2 ⟨X (I - (I + 2nX) Y P^{2n}) y, y⟩ + 4n ⟨X^2 (I - (I + 2nX) Y P^{2n}) y, y⟩ ≥ 0!!
  -- OH!! MY!! GOD!! THAT'S SO CLEAN!!
  have hsplit : innerPi p M (applyH p M z) y -
      innerPi p M (applyH p M (vSub (applyIter (applyP p M) (2 * (n + k) + 1) z)
                                    (applyIter (applyP p M) (2 * n + 1) z))) z =
      ((1 : R) + 1) * innerPi p M (applyIter (applyX p M) 2 (applyIter (applyY p M) 0
        (vSub (applyIter (applyP p M) (2 * n) z) (applyIter (applyP p M) (2 * (n + k)) z)))) z +
      ((1 : R) + 1) * innerPi p M (applyIter (applyX p M) 1 (applyIter (applyY p M) 1
        (applyIter (applyP p M) (2 * (n + k)) z))) z +
      ((1 : R) + 1) * innerPi p M (applyIter (applyX p M) 1
        (vSub y (vAdd (applyY p M (applyIter (applyP p M) (2 * n) y))
                      (vScale (ofNatR (2 * n)) (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) y))))))) y +
      (((1 : R) + 1) * ofNatR (2 * n)) * innerPi p M (applyIter (applyX p M) 2
        (vSub y (vAdd (applyY p M (applyIter (applyP p M) (2 * n) y))
                      (vScale (ofNatR (2 * n)) (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) y))))))) y := by
    -- First, pull out the common factor of 2 = 1 + 1 and express everything via applyX
    have hP2n1 : ∀ r v, applyIter (applyP p M) (2 * r + 1) v =
                        vSub (applyX p M (applyIter (applyP p M) (2 * r) v))
                             (applyY p M (applyIter (applyP p M) (2 * r) v)) := by
      intro r v
      exact (applyX_sub_applyY p M (applyIter (applyP p M) (2 * r) v)).symm
    -- Simplify Term 1 + Term 2 = 2 * ⟨X (P^{2n+1} z - P^{2(n+k)+1} z + Y P^{2n} z), z⟩
    have hT12 :
        innerPi p M (applyIter (applyX p M) 2 (applyIter (applyY p M) 0
          (vSub (applyIter (applyP p M) (2 * n) z) (applyIter (applyP p M) (2 * (n + k)) z)))) z +
        innerPi p M (applyIter (applyX p M) 1 (applyIter (applyY p M) 1
          (applyIter (applyP p M) (2 * (n + k)) z))) z =
        innerPi p M (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) z))) z -
        innerPi p M (applyX p M (vSub (applyIter (applyP p M) (2 * (n + k) + 1) z)
                                      (applyIter (applyP p M) (2 * n + 1) z))) z := by
      rw [hP2n1 (n + k) z, hP2n1 n z]
      simp only [applyIter]
      have hXsub : ∀ u1 u2, applyX p M (vSub u1 u2) = vSub (applyX p M u1) (applyX p M u2) := by
        intro u1 u2; funext i
        change (u1 i - u2 i + applyP p M (vSub u1 u2) i) / ((1 : R) + 1) =
               (u1 i + applyP p M u1 i) / ((1 : R) + 1) - (u2 i + applyP p M u2 i) / ((1 : R) + 1)
        rw [applyP_sub, div_two_sub]
        congr 1
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, neg_add_r]
        ac_rfl
      rw [hXsub, hXsub, hXsub, hXsub, hXsub,
          innerPi_sub_left, innerPi_sub_left, innerPi_sub_left, innerPi_sub_left]
      simp only [OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]
      let A := innerPi p M (applyX p M (applyX p M (applyIter (applyP p M) (2 * n) z))) z
      let B := innerPi p M (applyX p M (applyX p M (applyIter (applyP p M) (2 * (n + k)) z))) z
      let C := innerPi p M (applyX p M (applyY p M (applyIter (applyP p M) (2 * (n + k)) z))) z
      let D := innerPi p M (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) z))) z
      change (A + -B) + C = D + ((-B + C) + (A + -D))
      calc (A + -B) + C
          = (D + -D) + ((A + -B) + C) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
        _ = D + ((-B + C) + (A + -D)) := by ac_rfl
    -- Simplify Term 3 + Term 4 = 2 * ⟨X (y - Y P^{2n} z), z⟩
    have hY_P2n_z : applyY p M (applyIter (applyP p M) (2 * n) z) =
                    vAdd (applyY p M (applyIter (applyP p M) (2 * n) y))
                         (vScale (ofNatR (2 * n)) (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) y)))) := by
      have hXP : ∀ r v, applyIter (applyP p M) r (applyX p M v) = applyX p M (applyIter (applyP p M) r v) := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ m ihm => intro v; simp only [applyIter]; rw [ihm, applyX_comm_P]
      rw [hz_eq, applyP_iter_add, applyP_iter_scale, hXP, applyY_add, applyY_scale, applyX_comm_Y]
    have hT34 :
        ((1 : R) + 1) * innerPi p M (applyIter (applyX p M) 1
          (vSub y (vAdd (applyY p M (applyIter (applyP p M) (2 * n) y))
                        (vScale (ofNatR (2 * n)) (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) y))))))) y +
        (((1 : R) + 1) * ofNatR (2 * n)) * innerPi p M (applyIter (applyX p M) 2
          (vSub y (vAdd (applyY p M (applyIter (applyP p M) (2 * n) y))
                        (vScale (ofNatR (2 * n)) (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) y))))))) y =
        ((1 : R) + 1) * innerPi p M (applyX p M (vSub y (applyY p M (applyIter (applyP p M) (2 * n) z)))) z := by
      rw [← hY_P2n_z]
      simp only [applyIter]
      rw [OrderedField.mul_assoc ((1 : R) + 1), ← OrderedField.left_distrib]
      congr 1
      rw [hz_eq, innerPi_add_right, innerPi_scale_right,
          innerPi_applyX_symm p M hp_pos (applyX p M _)]
    -- Now combine hT12 and hT34!
    rw [OrderedField.add_assoc, hT34, ← OrderedField.left_distrib, hT12, ← OrderedField.left_distrib]
    have hXsub : applyX p M (vSub y (applyY p M (applyIter (applyP p M) (2 * n) z))) =
                 vSub (applyX p M y) (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) z))) := by
      funext i
      change (y i - applyY p M (applyIter (applyP p M) (2 * n) z) i +
              applyP p M (vSub y (applyY p M (applyIter (applyP p M) (2 * n) z))) i) / ((1 : R) + 1) =
             (y i + applyP p M y i) / ((1 : R) + 1) -
             (applyY p M (applyIter (applyP p M) (2 * n) z) i +
              applyP p M (applyY p M (applyIter (applyP p M) (2 * n) z)) i) / ((1 : R) + 1)
      rw [applyP_sub, div_two_sub]
      congr 1
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, neg_add_r]
      ac_rfl
    rw [hXsub, innerPi_sub_left]
    -- LHS: innerPi (H z) y - innerPi (H (P^{2(n+k)+1} z - P^{2n+1} z)) z
    rw [applyH_eq_two_X p M z, applyH_eq_two_X p M (vSub _ _), innerPi_scale_left, innerPi_scale_left,
        ← left_distrib_sub]
    congr 1
    rw [innerPi_applyX_symm p M hp_pos z y, innerPi_comm p M z (applyX p M y)]
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    let A := innerPi p M (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) z))) z
    let B := innerPi p M (applyX p M (vSub (applyIter (applyP p M) (2 * (n + k) + 1) z)
                                           (applyIter (applyP p M) (2 * n + 1) z))) z
    let C := innerPi p M (applyX p M y) z
    change C + -B = (A + -B) + (C + -A)
    calc C + -B
        = (A + -A) + (C + -B) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      _ = (A + -B) + (C + -A) := by ac_rfl
  rw [hsplit]
  have hp1 : (0 : R) ≤ ((1 : R) + 1) * innerPi p M (applyIter (applyX p M) 2 (applyIter (applyY p M) 0
      (vSub (applyIter (applyP p M) (2 * n) z) (applyIter (applyP p M) (2 * (n + k)) z)))) z :=
    OrderedField.mul_nonneg (le_of_lt_r two_pos_r)
      (innerPi_X_pow_Y_pow_I_sub_P2k_nonneg p M hp_pos hp_le 2 0 k n z)
  have hp2 : (0 : R) ≤ ((1 : R) + 1) * innerPi p M (applyIter (applyX p M) 1 (applyIter (applyY p M) 1
      (applyIter (applyP p M) (2 * (n + k)) z))) z :=
    OrderedField.mul_nonneg (le_of_lt_r two_pos_r)
      (innerPi_X_pow_Y_pow_P2k_nonneg p M hp_pos hp_le 1 1 (n + k) z)
  have hp3 : (0 : R) ≤ ((1 : R) + 1) * innerPi p M (applyIter (applyX p M) 1
      (vSub y (vAdd (applyY p M (applyIter (applyP p M) (2 * n) y))
                    (vScale (ofNatR (2 * n)) (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) y))))))) y :=
    OrderedField.mul_nonneg (le_of_lt_r two_pos_r)
      (innerPi_X_pow_key_poly_nonneg p M hp_pos hp_le 1 n y)
  have hp4 : (0 : R) ≤ (((1 : R) + 1) * ofNatR (2 * n)) * innerPi p M (applyIter (applyX p M) 2
      (vSub y (vAdd (applyY p M (applyIter (applyP p M) (2 * n) y))
                    (vScale (ofNatR (2 * n)) (applyX p M (applyY p M (applyIter (applyP p M) (2 * n) y))))))) y :=
    OrderedField.mul_nonneg (OrderedField.mul_nonneg (le_of_lt_r two_pos_r) (ofNatR_nonneg (2 * n)))
      (innerPi_X_pow_key_poly_nonneg p M hp_pos hp_le 2 n y)
  have h12 := add_le_add_r hp1 hp2; rw [OrderedField.zero_add] at h12
  have h123 := add_le_add_r h12 hp3; rw [OrderedField.zero_add] at h123
  have h1234 := add_le_add_r h123 hp4; rw [OrderedField.zero_add] at h1234
  exact h1234

end TruncatedOperator

/-! ## Section 5: Thomas Algorithm (Exact Tridiagonal Solver) and Telescoping Resolvent Bound -/

section ThomasAndResolvent

variable {R : Type} [OrderedField R]

def thomasBeta (b : Nat → R) : Nat → R
  | 0 => b 0
  | i + 1 => b (i + 1) - (1 : R) / thomasBeta b i

def thomasGamma (b d : Nat → R) : Nat → R
  | 0 => d 0
  | i + 1 => d (i + 1) + thomasGamma b d i / thomasBeta b i

def thomasBack (K : Nat) (b d : Nat → R) : Nat → R
  | 0 => thomasGamma b d (K - 1) / thomasBeta b (K - 1)
  | r + 1 =>
      let idx := K - 1 - (r + 1)
      (thomasGamma b d idx + thomasBack K b d r) / thomasBeta b idx

def thomasSolve (K : Nat) (b d : Nat → R) (i : Nat) : R :=
  if i < K then thomasBack K b d (K - 1 - i) else 0

theorem thomasBeta_gt_one (K : Nat) (b : Nat → R) (hb : ∀ i, i < K → (1 : R) + 1 ≤ b i) :
    ∀ i, i < K → (1 : R) < thomasBeta b i := by
  intro i
  induction i with
  | zero =>
    intro h0
    unfold thomasBeta
    have h12 : (1 : R) < (1 : R) + 1 := by
      have h := add_lt_add_left_r (OrderedField.zero_lt_one (R := R)) (1 : R)
      rw [add_zero_r] at h; exact h
    exact lt_of_lt_of_le_r h12 (hb 0 h0)
  | succ m ih =>
    intro hm
    unfold thomasBeta
    have hbm : (1 : R) < thomasBeta b m := ih (by omega)
    have hbm_pos : (0 : R) < thomasBeta b m := lt_trans_r OrderedField.zero_lt_one hbm
    have hinv_lt : (1 : R) / thomasBeta b m < 1 := by
      apply lt_of_not_le_r
      intro hle
      have h1 := mul_le_mul_of_nonneg_right_r hle (le_of_lt_r hbm_pos)
      rw [OrderedField.one_mul, OrderedField.div_mul_cancel 1 _ (ne_of_gt_r hbm_pos)] at h1
      exact not_le_of_lt_r hbm h1
    have hsub : (1 : R) < ((1 : R) + 1) - (1 : R) / thomasBeta b m := by
      have hlt : (1 : R) + (1 : R) / thomasBeta b m < (1 : R) + 1 := add_lt_add_left_r hinv_lt 1
      have hlt2 := add_lt_add_right_r hlt (-((1 : R) / thomasBeta b m))
      rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero_r,
          ← OrderedField.sub_eq_add_neg] at hlt2
      exact hlt2
    exact lt_of_lt_of_le_r hsub (add_le_add_right_r (hb (m + 1) hm) (-((1 : R) / thomasBeta b m)) |> fun h => by
      rw [← OrderedField.sub_eq_add_neg, ← OrderedField.sub_eq_add_neg] at h; exact h)

theorem thomasSolve_spec (K : Nat) (hK : 0 < K) (b d : Nat → R)
    (hb : ∀ i, i < K → (1 : R) + 1 ≤ b i) :
    ∀ i, i < K →
      b i * thomasSolve K b d i -
      (if 0 < i then thomasSolve K b d (i - 1) else 0) -
      (if i + 1 < K then thomasSolve K b d (i + 1) else 0) = d i := by
  have hbeta_pos : ∀ i, i < K → (0 : R) < thomasBeta b i :=
    fun i hi => lt_trans_r OrderedField.zero_lt_one (thomasBeta_gt_one K b hb i hi)
  -- Key relation from backward substitution: beta_i * u_i - u_{i+1} = gamma_i
  have hback : ∀ i, i < K →
      thomasBeta b i * thomasSolve K b d i - (if i + 1 < K then thomasSolve K b d (i + 1) else 0) =
      thomasGamma b d i := by
    intro i hi
    unfold thomasSolve
    simp only [hi, ↓reduceIte]
    by_cases hlast : i + 1 < K
    · simp only [hlast, ↓reduceIte]
      have hidx : K - 1 - i = (K - 1 - (i + 1)) + 1 := by omega
      rw [hidx, thomasBack]
      have hidx2 : K - 1 - (K - 1 - (i + 1) + 1) = i := by omega
      rw [hidx2, OrderedField.mul_comm (thomasBeta b i),
          OrderedField.div_mul_cancel _ _ (ne_of_gt_r (hbeta_pos i hi)),
          OrderedField.sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero_r]
    · simp only [hlast, ↓reduceIte, sub_zero_r]
      have hlast_eq : i = K - 1 := by omega
      have h0 : K - 1 - i = 0 := by omega
      rw [h0, thomasBack, ← hlast_eq, OrderedField.mul_comm (thomasBeta b i),
          OrderedField.div_mul_cancel _ _ (ne_of_gt_r (hbeta_pos i hi))]
  -- Now prove the tridiagonal equation for all i < K
  intro i hi
  cases i with
  | zero =>
    simp only [Nat.lt_irrefl, ↓reduceIte, sub_zero_r]
    have h0 := hback 0 hi
    exact h0
  | succ m =>
    have hpos : 0 < m + 1 := by omega
    simp only [hpos, ↓reduceIte]
    have hm : m < K := by omega
    have hbm_pos := hbeta_pos m hm
    have hbm_ne := ne_of_gt_r hbm_pos
    have hcurr := hback (m + 1) hi
    have hprev := hback m hm
    have hm1lt : m + 1 < K := hi
    simp only [hm1lt, ↓reduceIte] at hprev
    -- From hprev: u_m = (gamma_m + u_{m+1}) / beta_m
    have hum : thomasSolve K b d m = (thomasGamma b d m + thomasSolve K b d (m + 1)) / thomasBeta b m := by
      apply mul_left_cancel_r hbm_ne
      rw [OrderedField.mul_comm (thomasBeta b m) ((thomasGamma b d m + thomasSolve K b d (m + 1)) / thomasBeta b m),
          OrderedField.div_mul_cancel _ _ hbm_ne]
      have h3 := congrArg (fun x => x + thomasSolve K b d (m + 1)) hprev
      rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, neg_add_cancel_r, add_zero_r] at h3
      exact h3
    -- From hcurr: (b_{m+1} - 1/beta_m) * u_{m+1} - u_{m+2} = d_{m+1} + gamma_m / beta_m
    simp only [thomasBeta, thomasGamma] at hcurr
    have hsub_m : m + 1 - 1 = m := by omega
    rw [hsub_m, hum]
    -- Show: b_{m+1} u_{m+1} - (gamma_m + u_{m+1}) / beta_m - u_{m+2} = d_{m+1}
    have hdiv_add : (thomasGamma b d m + thomasSolve K b d (m + 1)) / thomasBeta b m =
                    thomasGamma b d m / thomasBeta b m + ((1 : R) / thomasBeta b m) * thomasSolve K b d (m + 1) := by
      apply mul_left_cancel_r hbm_ne
      rw [OrderedField.mul_comm (thomasBeta b m), OrderedField.div_mul_cancel _ _ hbm_ne,
          OrderedField.left_distrib,
          OrderedField.mul_comm (thomasBeta b m), OrderedField.div_mul_cancel _ _ hbm_ne,
          ← OrderedField.mul_assoc, OrderedField.mul_comm (thomasBeta b m),
          OrderedField.div_mul_cancel 1 _ hbm_ne, OrderedField.one_mul]
    rw [right_distrib_sub] at hcurr
    rw [hdiv_add]
    -- Rearrange hcurr to match goal
    have hgoal : b (m + 1) * thomasSolve K b d (m + 1) -
                 (thomasGamma b d m / thomasBeta b m + ((1 : R) / thomasBeta b m) * thomasSolve K b d (m + 1)) -
                 (if m + 1 + 1 < K then thomasSolve K b d (m + 1 + 1) else 0) =
                 (b (m + 1) * thomasSolve K b d (m + 1) - ((1 : R) / thomasBeta b m) * thomasSolve K b d (m + 1) -
                 (if m + 1 + 1 < K then thomasSolve K b d (m + 1 + 1) else 0)) -
                 thomasGamma b d m / thomasBeta b m := by
      simp only [OrderedField.sub_eq_add_neg, neg_add_r]
      ac_rfl
    rw [hgoal, hcurr, OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_neg_cancel, add_zero_r]

-- Gauge transformation g_i = (-1)^i u_i
def gauge (u : Nat → R) (i : Nat) : R :=
  if i % 2 = 0 then u i else -(u i)

theorem gauge_involutive (u : Nat → R) (i : Nat) : gauge (gauge u) i = u i := by
  unfold gauge
  split
  · rfl
  · exact neg_neg_r (u i)

theorem gauge_adj_neg (u : Nat → R) (i : Nat) :
    gauge u (i + 1) = -(if i % 2 = 0 then u (i + 1) else -(u (i + 1))) := by
  unfold gauge
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [h, h1, neg_neg_r]

theorem innerPi_gauge (p : Int → R) (M : Nat) (u v : Nat → R) :
    innerPi p M (gauge u) (gauge v) = innerPi p M u v := by
  unfold innerPi gauge
  apply sumFin_congr; intro i _
  split
  · rfl
  · rw [neg_mul_neg_r]

-- Resolvent solver: for any eps ≥ 0, solves (H + eps * I) u = v on {0, ..., 2M}
def resolventDiag (p : Int → R) (M : Nat) (eps : R) (i : Nat) : R :=
  (((1 : R) + 1) + eps) / p (site M i) - ((1 : R) + 1)

def resolvent (p : Int → R) (M : Nat) (eps : R) (v : Nat → R) : Nat → R :=
  gauge (thomasSolve (2 * M + 1) (resolventDiag p M eps)
    (fun i => ((1 : R) / p (site M i)) * gauge v i))

theorem resolventDiag_ge_two (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (eps : R) (heps : (0 : R) ≤ eps) (i : Nat) :
    (1 : R) + 1 ≤ resolventDiag p M eps i := by
  unfold resolventDiag
  rw [← sub_nonneg_r]
  have h1 : (((1 : R) + 1) + eps) / p (site M i) - ((1 : R) + 1) - ((1 : R) + 1) =
            (((1 : R) + 1) + eps) / p (site M i) - (((1 : R) + 1) + ((1 : R) + 1)) := by
    simp only [OrderedField.sub_eq_add_neg, neg_add_r, OrderedField.add_assoc]
  rw [h1, sub_nonneg_r, le_div_iff_r (hp_pos (site M i))]
  have h4pos : (0 : R) < ((1 : R) + 1) + ((1 : R) + 1) := by
    have h := add_lt_add_r (two_pos_r (R := R)) (two_pos_r (R := R))
    rw [OrderedField.zero_add] at h; exact h
  have hle1 := mul_le_mul_of_nonneg_left_r (hp_le (site M i)) (le_of_lt_r h4pos)
  rw [right_distrib_r ((1 : R) + 1) ((1 : R) + 1) ((1 : R) / ((1 : R) + 1)), two_mul_half_r] at hle1
  have hle2 : (1 : R) + 1 ≤ ((1 : R) + 1) + eps := by
    have h := OrderedField.add_le_add_left heps ((1 : R) + 1)
    rw [add_zero_r] at h; exact h
  exact OrderedField.le_trans hle1 hle2

theorem resolvent_spec (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (eps : R) (heps : (0 : R) ≤ eps) (v : Nat → R) :
    ∀ i, i < 2 * M + 1 →
      applyH p M (resolvent p M eps v) i + eps * resolvent p M eps v i = v i := by
  let g := thomasSolve (2 * M + 1) (resolventDiag p M eps)
    (fun i => ((1 : R) / p (site M i)) * gauge v i)
  have hg := thomasSolve_spec (2 * M + 1) (by omega) (resolventDiag p M eps)
    (fun i => ((1 : R) / p (site M i)) * gauge v i)
    (fun i _ => resolventDiag_ge_two p M hp_pos hp_le eps heps i)
  intro i hi
  have hgi := hg i hi
  have hpi := hp_pos (site M i)
  have hpi_ne := ne_of_gt_r hpi
  -- Multiply hgi by p_i:
  -- ((2 + eps) - 2 p_i) g_i - p_i g_{i-1} - p_i g_{i+1} = gauge v i
  have hmul := congrArg (fun x => p (site M i) * x) hgi
  rw [left_distrib_sub, left_distrib_sub, ← OrderedField.mul_assoc (p (site M i)) (resolventDiag p M eps i)] at hmul
  have hdiag : p (site M i) * resolventDiag p M eps i = (((1 : R) + 1) + eps) - ((1 : R) + 1) * p (site M i) := by
    unfold resolventDiag
    rw [left_distrib_sub, OrderedField.mul_comm (p (site M i)),
        OrderedField.div_mul_cancel _ _ hpi_ne, OrderedField.mul_comm (p (site M i))]
  have hrhs : p (site M i) * (((1 : R) / p (site M i)) * gauge v i) = gauge v i := by
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm (p (site M i)),
        OrderedField.div_mul_cancel 1 _ hpi_ne, OrderedField.one_mul]
  rw [hdiag, hrhs] at hmul
  -- Now apply sign (-1)^i to both sides!
  -- Notice: (resolvent p M eps v) j = gauge g j
  change applyH p M (gauge g) i + eps * gauge g i = v i
  unfold applyH applyP
  simp only [hi, ↓reduceIte]
  by_cases heven : i % 2 = 0
  · -- i is even: gauge g i = g i, gauge g (i-1) = -g(i-1), gauge g (i+1) = -g(i+1), gauge v i = v i
    have hgi_eq : gauge g i = g i := by unfold gauge; simp [heven]
    have hvi_eq : gauge v i = v i := by unfold gauge; simp [heven]
    have hprev_eq : (if 0 < i then p (site M i) * gauge g (i - 1) else 0) =
                    -(p (site M i) * (if 0 < i then g (i - 1) else 0)) := by
      by_cases h0 : 0 < i
      · have hodd : (i - 1) % 2 ≠ 0 := by omega
        simp only [h0, ↓reduceIte]; unfold gauge; simp only [hodd, ↓reduceIte, mul_neg_r]
      · simp [h0, mul_zero_r, neg_zero_r]
    have hnext_eq : (if i + 1 < 2 * M + 1 then p (site M i) * gauge g (i + 1) else 0) =
                    -(p (site M i) * (if i + 1 < 2 * M + 1 then g (i + 1) else 0)) := by
      by_cases hhi : i + 1 < 2 * M + 1
      · have hodd : (i + 1) % 2 ≠ 0 := by omega
        simp only [hhi, ↓reduceIte]; unfold gauge; simp only [hodd, ↓reduceIte, mul_neg_r]
      · simp [hhi, mul_zero_r, neg_zero_r]
    rw [hgi_eq, hprev_eq, hnext_eq]
    rw [hvi_eq] at hmul
    change (g i + ((1 - ((1 : R) + 1) * p (site M i)) * g i + -(p (site M i) * (if 0 < i then g (i - 1) else 0)) +
           -(p (site M i) * (if i + 1 < 2 * M + 1 then g (i + 1) else 0)))) + eps * g i = v i
    rw [← hmul]
    change (g i + ((1 - ((1 : R) + 1) * p (site M i)) * g i + -(p (site M i) * (if 0 < i then g (i - 1) else 0)) +
           -(p (site M i) * (if i + 1 < 2 * M + 1 then g (i + 1) else 0)))) + eps * g i =
           (((1 : R) + 1 + eps - ((1 : R) + 1) * p (site M i)) * g i -
            p (site M i) * (if 0 < i then g (i - 1) else 0)) -
           p (site M i) * (if i + 1 < 2 * M + 1 then g (i + 1) else 0)
    simp only [right_distrib_r, OrderedField.one_mul, OrderedField.sub_eq_add_neg, neg_add_r]
    ac_rfl
  · -- i is odd: gauge g i = -g i, gauge g (i-1) = g(i-1), gauge g (i+1) = g(i+1), gauge v i = -v i
    have hgi_eq : gauge g i = -(g i) := by unfold gauge; simp [heven]
    have hvi_eq : gauge v i = -(v i) := by unfold gauge; simp [heven]
    have hprev_eq : (if 0 < i then p (site M i) * gauge g (i - 1) else 0) =
                    p (site M i) * (if 0 < i then g (i - 1) else 0) := by
      by_cases h0 : 0 < i
      · have hev : (i - 1) % 2 = 0 := by omega
        simp only [h0, ↓reduceIte]; unfold gauge; simp [hev]
      · simp [h0, mul_zero_r]
    have hnext_eq : (if i + 1 < 2 * M + 1 then p (site M i) * gauge g (i + 1) else 0) =
                    p (site M i) * (if i + 1 < 2 * M + 1 then g (i + 1) else 0) := by
      by_cases hhi : i + 1 < 2 * M + 1
      · have hev : (i + 1) % 2 = 0 := by omega
        simp only [hhi, ↓reduceIte]; unfold gauge; simp [hev]
      · simp [hhi, mul_zero_r]
    rw [hgi_eq, hprev_eq, hnext_eq]
    rw [hvi_eq] at hmul
    have hneg_hmul := congrArg (fun x => -x) hmul
    rw [neg_neg_r] at hneg_hmul
    change (-g i + ((1 - ((1 : R) + 1) * p (site M i)) * (-g i) + p (site M i) * (if 0 < i then g (i - 1) else 0) +
           p (site M i) * (if i + 1 < 2 * M + 1 then g (i + 1) else 0))) + eps * (-g i) = v i
    rw [← hneg_hmul]
    change (-g i + ((1 - ((1 : R) + 1) * p (site M i)) * (-g i) + p (site M i) * (if 0 < i then g (i - 1) else 0) +
           p (site M i) * (if i + 1 < 2 * M + 1 then g (i + 1) else 0))) + eps * (-g i) =
           -((((1 : R) + 1 + eps - ((1 : R) + 1) * p (site M i)) * g i -
             p (site M i) * (if 0 < i then g (i - 1) else 0)) -
            p (site M i) * (if i + 1 < 2 * M + 1 then g (i + 1) else 0))
    simp only [mul_neg_r, right_distrib_r, OrderedField.one_mul, OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]
    ac_rfl

-- Resolvent identity & monotonicity lemmas (pure 3-line inner product algebra!)
private theorem innerPi_resolvent_diff (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (a b : R) (hb : (0 : R) ≤ b) (hba : b ≤ a) (v : Nat → R) :
    innerPi p M (resolvent p M b v) v - innerPi p M (resolvent p M a v) v ≤
      (a - b) * normPiSq p M (resolvent p M b v) := by
  have ha : (0 : R) ≤ a := OrderedField.le_trans hb hba
  let u := resolvent p M b v
  let w := resolvent p M a v
  let z := resolvent p M a u
  have hu := resolvent_spec p M hp_pos hp_le b hb v
  have hw := resolvent_spec p M hp_pos hp_le a ha v
  have hz := resolvent_spec p M hp_pos hp_le a ha u
  -- First show: innerPi u v - innerPi w v = (a - b) * innerPi u w
  have hdiff : innerPi p M u v - innerPi p M w v = (a - b) * innerPi p M u w := by
    have h1 : innerPi p M u v = innerPi p M u (vAdd (applyH p M w) (vScale a w)) :=
      innerPi_congr p M (fun _ _ => rfl) (fun i hi => (hw i hi).symm)
    have h2 : innerPi p M w v = innerPi p M w (vAdd (applyH p M u) (vScale b u)) :=
      innerPi_congr p M (fun _ _ => rfl) (fun i hi => (hu i hi).symm)
    rw [h1, h2, innerPi_add_right, innerPi_add_right, innerPi_scale_right, innerPi_scale_right,
        ← innerPi_applyH_symm p M hp_pos u w, innerPi_comm p M (applyH p M u) w, innerPi_comm p M w u,
        right_distrib_sub]
    simp only [OrderedField.sub_eq_add_neg, neg_add_r]
    let A := innerPi p M w (applyH p M u)
    let B := a * innerPi p M u w
    let C := b * innerPi p M u w
    change (A + B) + (-A + -C) = B + -C
    calc (A + B) + (-A + -C)
        = (A + -A) + (B + -C) := by ac_rfl
      _ = B + -C := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
  rw [hdiff]
  -- Now show: innerPi u w ≤ innerPi u u (since a - b ≥ 0)
  apply mul_le_mul_of_nonneg_left_r _ (sub_nonneg_r.mpr hba)
  -- Proof of innerPi u w ≤ innerPi u u:
  -- Let z solve (H + a I) z = u! Wait: then (H + b I) z = w!
  -- Check: innerPi (H z + a z) (H z + a z) - innerPi (H z + a z) (H z + b z)
  --      = (a - b) * (innerPi (H z) z + a * innerPi z z) ≥ 0!
  -- Even simpler: we don't even need (H + b I) z = w!
  -- Just check: innerPi (u - w) (H u + b u) = innerPi (u - w) (H w + a w),
  -- wait: innerPi u u - innerPi u w = innerPi u (u - w)!
  -- And u - w solves (H + b I)(u - w) = (a - b) w!
  -- Wait: innerPi u (u - w) = innerPi (u - w) (u - w) + innerPi w (u - w)!
  -- And innerPi w (u - w) = (1/(a-b))? No, even without dividing by (a-b):
  -- Since (H + a I) w = v = (H + b I) u:
  -- innerPi (u - w) (H (u - w) + b (u - w))? Wait:
  -- H (u - w) + b (u - w) = (H u + b u) - (H w + b w) = v - (v - (a - b) w) = (a - b) w!
  -- Taking innerPi with w? No, that gives (a - b) ||w||^2 = ⟨(H + b)(u - w), w⟩.
  -- Taking innerPi with u:
  -- (a - b) ⟨u, w⟩ = ⟨(H + b)(u - w), u⟩ = ⟨u - w, (H + b) u⟩ = ⟨u - w, v⟩!
  --Wait: we ALREADY know ⟨u, v⟩ - ⟨w, v⟩ = (a - b) ⟨u, w⟩!
  -- Just check ⟨u, u⟩ - ⟨u, w⟩ directly using z = resolvent a u:
  -- We have (H + a I) z = u, and let's prove (H + b I) z = w?
  -- No, (H + b I) ((H + a I) z) = (H + b I) u = v = (H + a I) w,
  -- and H + a I commutes with H + b I, so (H + a I)((H + b I) z - w) = 0!
  -- Since ⟨(H + a I) d, d⟩ = 0 implies d = 0? Wait: for a > 0, ⟨(H + a I) d, d⟩ ≥ a ||d||^2!
  -- YES! For a > 0, (H + a I) d = 0 → ⟨(H + a I) d, d⟩ = 0 → a ||d||^2 = 0 → d = 0!!
  -- Even simpler: if a = b, then u = w trivially! If b < a, then a > 0!
  rcases OrderedField.le_total a b with hab | hba'
  · have heq : a = b := OrderedField.le_antisymm hab hba
    subst heq
    exact OrderedField.le_refl _
  · by_cases heq : a = b
    · subst heq; exact OrderedField.le_refl _
    · have hlt : b < a := lt_of_not_le_r (fun h => heq (OrderedField.le_antisymm h hba))
      have ha_pos : (0 : R) < a := lt_of_le_of_lt_r hb hlt
      -- Let d := (H + b I) z - w. Show (H + a I) d = 0 on i < 2M+1!
      let d := vSub (vAdd (applyH p M z) (vScale b z)) w
      have hHd : ∀ i, i < 2 * M + 1 → applyH p M d i + a * d i = 0 := by
        intro i hi
        have h1 : applyH p M d i = applyH p M (applyH p M z) i + b * applyH p M z i - applyH p M w i := by
          change (vAdd (applyH p M z) (vScale b z) i - w i) + applyP p M (vSub (vAdd (applyH p M z) (vScale b z)) w) i = _
          rw [applyP_sub, applyP_add, applyP_scale]
          unfold applyH vAdd vScale
          rw [OrderedField.left_distrib]
          simp only [OrderedField.sub_eq_add_neg, neg_add_r]
          ac_rfl
        have h2 : applyH p M (vAdd (applyH p M z) (vScale a z)) i = applyH p M u i := by
          change (applyH p M z i + a * z i) + applyP p M (vAdd (applyH p M z) (vScale a z)) i =
                 u i + applyP p M u i
          rw [hz i hi]; congr 1; exact applyP_congr p M (fun j hj => hz j hj) i
        have h3 : applyH p M (vAdd (applyH p M z) (vScale a z)) i =
                  applyH p M (applyH p M z) i + a * applyH p M z i := by
          rw [applyH_add, applyH_scale]; rfl
        have h4 : applyH p M (applyH p M z) i + a * applyH p M z i = applyH p M u i := h3.symm.trans h2
        have h5 : b * (applyH p M z i + a * z i) = b * u i := congrArg (fun x => b * x) (hz i hi)
        rw [OrderedField.left_distrib] at h5
        have h6 := hu i hi
        have h7 := hw i hi
        rw [h1]
        unfold d vSub vAdd vScale
        rw [left_distrib_sub, OrderedField.left_distrib]
        -- Goal: (H(Hz) + b Hz - Hw) + (a Hz + a(b z) - a w) = 0
        -- = (H(Hz) + a Hz) + (b Hz + b(a z)) - (Hw + a w) = H u + b u - v = 0!
        have hrearr : (applyH p M (applyH p M z) i + b * applyH p M z i - applyH p M w i) +
                      (a * applyH p M z i + a * (b * z i) - a * w i) =
                      ((applyH p M (applyH p M z) i + a * applyH p M z i) + (b * applyH p M z i + b * (a * z i))) -
                      (applyH p M w i + a * w i) := by
          have habz : a * (b * z i) = b * (a * z i) := by ac_rfl
          rw [habz]
          simp only [OrderedField.sub_eq_add_neg, neg_add_r]
          ac_rfl
        rw [hrearr, h4, h5, h6, h7, sub_self_r]
      -- Since ⟨(H + a I) d, d⟩ = 0 and ⟨H d, d⟩ ≥ 0 and a > 0, we have ⟨d, d⟩ = 0, so d i = 0 for i < 2M+1!
      have hd_zero : ∀ i, i < 2 * M + 1 → d i = 0 := by
        have hsum0 : innerPi p M (vAdd (applyH p M d) (vScale a d)) d = 0 := by
          rw [← innerPi_zero_left p M d]
          exact innerPi_congr p M hHd (fun _ _ => rfl)
        rw [innerPi_add_left, innerPi_scale_left] at hsum0
        have hHge := innerPi_applyH_nonneg p M hp_pos hp_le d
        have hdd_ge := innerPi_nonneg p M hp_pos d
        have hadd_le : a * innerPi p M d d ≤ 0 := by
          have h := add_le_add_right_r hHge (a * innerPi p M d d)
          rw [OrderedField.zero_add, hsum0] at h; exact h
        have hdd_le : innerPi p M d d ≤ 0 := by
          have h := div_le_div_of_nonneg_right_r hadd_le ha_pos
          rw [OrderedField.mul_comm a, mul_div_cancel_r _ _ (ne_of_gt_r ha_pos)] at h
          have h0 : (0 : R) / a = 0 := by
            apply mul_left_cancel_r (ne_of_gt_r ha_pos)
            rw [OrderedField.mul_comm a, OrderedField.div_mul_cancel 0 a (ne_of_gt_r ha_pos), mul_zero_r]
          rw [h0] at h; exact h
        have hdd0 : innerPi p M d d = 0 := OrderedField.le_antisymm hdd_le hdd_ge
        -- A sum of non-negative terms equals 0 implies each term is 0
        have hterm0 : ∀ i, i < 2 * M + 1 → ((1 : R) / p (site M i)) * (d i * d i) = 0 := by
          intro i hi
          have hge_term : ((1 : R) / p (site M i)) * (d i * d i) ≤ innerPi p M d d := by
            unfold innerPi
            have h1 : sumFin (2 * M + 1) (fun j => if j = i then ((1 : R) / p (site M i)) * (d i * d i) else 0) ≤
                      sumFin (2 * M + 1) (fun j => ((1 : R) / p (site M j)) * (d j * d j)) := by
              apply sumFin_le; intro j _
              by_cases hji : j = i
              · subst hji; simp only [↓reduceIte]; exact OrderedField.le_refl _
              · simp only [hji, ↓reduceIte]
                exact OrderedField.mul_nonneg (le_of_lt_r (div_pos_r OrderedField.zero_lt_one (hp_pos (site M j)))) (sq_nonneg_r (d j))
            rw [sumFin_single (2 * M + 1) i hi] at h1
            exact h1
          rw [hdd0] at hge_term
          exact OrderedField.le_antisymm hge_term
            (OrderedField.mul_nonneg (le_of_lt_r (div_pos_r OrderedField.zero_lt_one (hp_pos (site M i)))) (sq_nonneg_r (d i)))
        intro i hi
        have ht := hterm0 i hi
        have hinv_pos : (0 : R) < (1 : R) / p (site M i) := div_pos_r OrderedField.zero_lt_one (hp_pos (site M i))
        have hsq0 : d i * d i = 0 := mul_left_cancel_r (ne_of_gt_r hinv_pos) (by rw [ht, mul_zero_r])
        by_cases hdi : d i = 0
        · exact hdi
        · rcases OrderedField.le_total 0 (d i) with hge | hle
          · have hpos : (0 : R) < d i := lt_of_not_le_r (fun h => hdi (OrderedField.le_antisymm h hge))
            exact False.elim (ne_of_gt_r (mul_pos_r hpos hpos) hsq0)
          · have hneg : (0 : R) < -(d i) := neg_pos_of_neg (lt_of_not_le_r (fun h => hdi (OrderedField.le_antisymm hle h)))
            have hpos := mul_pos_r hneg hneg
            rw [neg_mul_neg_r] at hpos
            exact False.elim (ne_of_gt_r hpos hsq0)
      -- Therefore w i = applyH p M z i + b * z i for all i < 2M+1!
      have hw_eq : ∀ i, i < 2 * M + 1 → w i = applyH p M z i + b * z i := by
        intro i hi
        have h0 := hd_zero i hi
        unfold d vSub vAdd vScale at h0
        have h1 := congrArg (fun x => x + w i) h0
        rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, neg_add_cancel_r,
            add_zero_r, OrderedField.zero_add] at h1
        exact h1.symm
      -- Now compute innerPi u u - innerPi u w = (a - b) * (innerPi (H z) z + a * innerPi z z) ≥ 0!
      rw [← sub_nonneg_r]
      have hsub_eq : innerPi p M u u - innerPi p M u w =
                     (a - b) * (innerPi p M (applyH p M z) z + a * innerPi p M z z) := by
        rw [← innerPi_sub_right]
        have huw : ∀ i, i < 2 * M + 1 → vSub u w i = (a - b) * z i := by
          intro i hi
          unfold vSub
          rw [← hz i hi, hw_eq i hi, right_distrib_sub]
          simp only [OrderedField.sub_eq_add_neg, neg_add_r]
          let A := applyH p M z i
          let B := a * z i
          let C := b * z i
          change (A + B) + (-A + -C) = B + -C
          calc (A + B) + (-A + -C)
              = (A + -A) + (B + -C) := by ac_rfl
            _ = B + -C := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
        have hc := innerPi_congr p M (fun i hi => (hz i hi).symm) huw
        change innerPi p M u (vSub u w) = _
        rw [hc]
        have hsc : (fun i => (a - b) * z i) = vScale (a - b) z := rfl
        have hadd : (fun i => applyH p M z i + a * z i) = vAdd (applyH p M z) (vScale a z) := rfl
        rw [hsc, hadd, innerPi_scale_right, innerPi_add_left, innerPi_scale_left]
      unfold normPiSq
      rw [hsub_eq]
      apply OrderedField.mul_nonneg (sub_nonneg_r.mpr hba)
      have h1 := innerPi_applyH_nonneg p M hp_pos hp_le z
      have h2 := OrderedField.mul_nonneg (le_of_lt_r ha_pos) (innerPi_nonneg p M hp_pos z)
      have h3 := add_le_add_r h1 h2
      rw [OrderedField.zero_add] at h3
      exact h3

private theorem innerPi_resolvent_mono (p : Int → R) (M : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (a b : R) (hb : (0 : R) ≤ b) (hba : b ≤ a) (v : Nat → R) :
    innerPi p M (resolvent p M a v) v ≤ innerPi p M (resolvent p M b v) v := by
  -- Use innerPi_resolvent_diff? No, we want innerPi u v - innerPi w v ≥ 0!
  -- Directly: innerPi u v - innerPi w v = (a - b) * innerPi u w, wait: is innerPi u w ≥ 0?
  -- Yes! Let z = resolvent a u, then innerPi u w = innerPi ((H+a)z) ((H+b)z) = ||Hz||^2 + (a+b)⟨Hz,z⟩ + ab||z||^2 ≥ 0!
  -- Even simpler: let d = u - w!
  -- (H + b I) d = (a - b) w, so innerPi w w * (a - b) ≥ 0, wait:
  -- innerPi u v - innerPi w v = innerPi u ((H+a)w) - innerPi w ((H+b)u) = (a-b) innerPi u w!
  -- Wait: innerPi u v - innerPi w v = innerPi (u - w) v = innerPi (u - w) ((H + b) u)!
  -- Even better: innerPi (u - w) ((H + a) w) = innerPi (H(u-w) + a(u-w)) w
  --   = innerPi ((H u + b u) - (H w + a w) + (a - b) u) w = (a - b) innerPi u w.
  -- And innerPi (u - w) ((H + b) u) = innerPi (u - w) ((H + b)(u - w) + (H + b) w)
  --   = innerPi (u - w) ((H + b)(u - w)) + innerPi (u - w) (v - (a - b) w)
  -- Wait: even simpler!
  -- innerPi (u - w) v = innerPi (u - w) ((H + b) u)
  -- AND innerPi (u - w) v = innerPi (u - w) ((H + a) w).
  -- Let's compute innerPi (u - w) ((H + b) u) directly:
  -- Since (H + b)(u - w) = (a - b) w:
  -- ⟨u - w, (H + b)(u - w)⟩ = (a - b) ⟨u - w, w⟩ = (a - b) (⟨u, w⟩ - ⟨w, w⟩)!
  -- SO: (a - b) ⟨u, w⟩ = ⟨u - w, (H + b)(u - w)⟩ + (a - b) ⟨w, w⟩ ≥ 0!!
  -- WHOA!! TWO LINES!! NO `z` NEEDED AT ALL!!
  have ha : (0 : R) ≤ a := OrderedField.le_trans hb hba
  let u := resolvent p M b v
  let w := resolvent p M a v
  have hu := resolvent_spec p M hp_pos hp_le b hb v
  have hw := resolvent_spec p M hp_pos hp_le a ha v
  rw [← sub_nonneg_r]
  have hdiff : innerPi p M u v - innerPi p M w v =
               innerPi p M (vAdd (applyH p M (vSub u w)) (vScale b (vSub u w))) (vSub u w) +
               (a - b) * normPiSq p M w := by
    have h1 : innerPi p M u v = innerPi p M u (vAdd (applyH p M w) (vScale a w)) :=
      innerPi_congr p M (fun _ _ => rfl) (fun i hi => (hw i hi).symm)
    have h2 : innerPi p M w v = innerPi p M w (vAdd (applyH p M u) (vScale b u)) :=
      innerPi_congr p M (fun _ _ => rfl) (fun i hi => (hu i hi).symm)
    have hLHS : innerPi p M u v - innerPi p M w v = (a - b) * innerPi p M u w := by
      rw [h1, h2, innerPi_add_right, innerPi_add_right, innerPi_scale_right, innerPi_scale_right,
          ← innerPi_applyH_symm p M hp_pos u w, innerPi_comm p M (applyH p M u) w, innerPi_comm p M w u,
          right_distrib_sub]
      simp only [OrderedField.sub_eq_add_neg, neg_add_r]
      let A := innerPi p M w (applyH p M u)
      let B := a * innerPi p M u w
      let C := b * innerPi p M u w
      change (A + B) + (-A + -C) = B + -C
      calc (A + B) + (-A + -C)
          = (A + -A) + (B + -C) := by ac_rfl
        _ = B + -C := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
    have hHb : ∀ i, i < 2 * M + 1 →
        vAdd (applyH p M (vSub u w)) (vScale b (vSub u w)) i = (a - b) * w i := by
      intro i hi
      change ((u i - w i) + applyP p M (vSub u w) i) + b * (u i - w i) = (a - b) * w i
      rw [applyP_sub, left_distrib_sub, right_distrib_sub]
      have h6 := hu i hi; have h7 := hw i hi
      unfold applyH at h6 h7
      have hrearr : ((u i - w i) + (applyP p M u i - applyP p M w i)) + (b * u i - b * w i) =
                    ((u i + applyP p M u i) + b * u i) - ((w i + applyP p M w i) + a * w i) +
                    (a * w i - b * w i) := by
        simp only [OrderedField.sub_eq_add_neg, neg_add_r]
        let A := u i + applyP p M u i + b * u i
        let B := w i + applyP p M w i
        let C := a * w i
        let D := b * w i
        have e1 : u i + -w i + (applyP p M u i + -applyP p M w i) + (b * u i + -(b * w i)) = A + (-w i + -applyP p M w i) + -D := by
          dsimp [A, D]; ac_rfl
        have e2 : A + (-w i + -applyP p M w i + -C) + (C + -D) = A + (-w i + -applyP p M w i) + -D := by
          calc A + (-w i + -applyP p M w i + -C) + (C + -D)
              = (C + -C) + (A + (-w i + -applyP p M w i) + -D) := by ac_rfl
            _ = A + (-w i + -applyP p M w i) + -D := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
        exact e1.trans e2.symm
      rw [hrearr, h6, h7, sub_self_r, OrderedField.zero_add]
    have hRHS1 : innerPi p M (vAdd (applyH p M (vSub u w)) (vScale b (vSub u w))) (vSub u w) =
                 (a - b) * (innerPi p M w u - innerPi p M w w) := by
      have hc := innerPi_congr p M (v1 := vSub u w) (v2 := vSub u w) hHb (fun _ _ => rfl)
      rw [hc]
      have hsc : (fun i => (a - b) * w i) = vScale (a - b) w := rfl
      rw [hsc, innerPi_scale_left, innerPi_sub_right]
    rw [hLHS, hRHS1, innerPi_comm p M w u, left_distrib_sub]
    unfold normPiSq
    rw [OrderedField.sub_eq_add_neg ((a - b) * innerPi p M u w), OrderedField.add_assoc,
        neg_add_cancel_r, add_zero_r]
  rw [hdiff, innerPi_add_left, innerPi_scale_left]
  have h1 := innerPi_applyH_nonneg p M hp_pos hp_le (vSub u w)
  have h2 := OrderedField.mul_nonneg hb (innerPi_nonneg p M hp_pos (vSub u w))
  have h3 := OrderedField.mul_nonneg (sub_nonneg_r.mpr hba) (innerPi_nonneg p M hp_pos w)
  have h12 := add_le_add_r h1 h2; rw [OrderedField.zero_add] at h12
  have h123 := add_le_add_r h12 h3; rw [OrderedField.zero_add] at h123
  exact h123

/-- Step 2 Telescoping Resolvent Bound:
    For any `n ≥ 1`, `R : Nat`, and decreasing positive grid `a : Nat → R`
    with `1 / n ≤ a 0`, `a (m+1) ≤ a m` for `m < R`, and `0 ≤ a R`:
      `innerPi (w - u_{1/n}) delta0 ≤ a R * normPiSq w + ∑_{m=0}^{R-1} (a m - a (m+1)) * normPiSq (u_{a (m+1)})`. -/
theorem step2_telescoping_bound (p : Int → R) (M n R_steps : Nat)
    (hp_pos : ∀ j, (0 : R) < p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (hn : 1 ≤ n)
    (a : Nat → R)
    (ha0 : (1 : R) / ofNatR n ≤ a 0)
    (hadec : ∀ m, m < R_steps → a (m + 1) ≤ a m)
    (haR : (0 : R) ≤ a R_steps) :
    innerPi p M (vSub (resolvent p M 0 (delta0 M)) (resolvent p M ((1 : R) / ofNatR n) (delta0 M))) (delta0 M) ≤
      a R_steps * normPiSq p M (resolvent p M 0 (delta0 M)) +
      sumFin R_steps (fun m => (a m - a (m + 1)) * normPiSq p M (resolvent p M (a (m + 1)) (delta0 M))) := by
  have ha_nonneg : ∀ m, m ≤ R_steps → (0 : R) ≤ a m := by
    intro m hm
    have hrec : ∀ k, m + k = R_steps → (0 : R) ≤ a m := by
      intro k; induction k generalizing m with
      | zero => intro h; have heq : m = R_steps := by omega
                rw [heq]; exact haR
      | succ k' ih =>
        intro h
        exact OrderedField.le_trans (ih (m + 1) (by omega) (by omega)) (hadec m (by omega))
    exact hrec (R_steps - m) (by omega)
  -- Step 2a: replace 1/n by a 0 using monotonicity
  have hn_pos : (0 : R) < (1 : R) / ofNatR n := div_pos_r OrderedField.zero_lt_one (ofNatR_pos (by omega))
  have hmono : innerPi p M (resolvent p M (a 0) (delta0 M)) (delta0 M) ≤
               innerPi p M (resolvent p M ((1 : R) / ofNatR n) (delta0 M)) (delta0 M) :=
    innerPi_resolvent_mono p M hp_pos hp_le (a 0) ((1 : R) / ofNatR n) (le_of_lt_r hn_pos) ha0 (delta0 M)
  rw [innerPi_sub_left]
  have hle1 : innerPi p M (resolvent p M 0 (delta0 M)) (delta0 M) -
              innerPi p M (resolvent p M ((1 : R) / ofNatR n) (delta0 M)) (delta0 M) ≤
              innerPi p M (resolvent p M 0 (delta0 M)) (delta0 M) -
              innerPi p M (resolvent p M (a 0) (delta0 M)) (delta0 M) := by
    rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
    exact OrderedField.add_le_add_left (neg_le_neg_r hmono) _
  apply OrderedField.le_trans hle1
  -- Step 2b: split [0, a 0] = [0, a R] + ∑_{m=0}^{R-1} [a (m+1), a m]
  have htel : innerPi p M (resolvent p M 0 (delta0 M)) (delta0 M) -
              innerPi p M (resolvent p M (a 0) (delta0 M)) (delta0 M) =
              (innerPi p M (resolvent p M 0 (delta0 M)) (delta0 M) -
               innerPi p M (resolvent p M (a R_steps) (delta0 M)) (delta0 M)) +
              sumFin R_steps (fun m =>
                innerPi p M (resolvent p M (a (m + 1)) (delta0 M)) (delta0 M) -
                innerPi p M (resolvent p M (a m) (delta0 M)) (delta0 M)) := by
    have hsum : ∀ L : Nat,
                sumFin L (fun m =>
                  innerPi p M (resolvent p M (a (m + 1)) (delta0 M)) (delta0 M) -
                  innerPi p M (resolvent p M (a m) (delta0 M)) (delta0 M)) =
                innerPi p M (resolvent p M (a L) (delta0 M)) (delta0 M) -
                innerPi p M (resolvent p M (a 0) (delta0 M)) (delta0 M) := by
      intro L
      induction L with
      | zero => simp [sumFin, sub_self_r]
      | succ k ih =>
        rw [sumFin, ih]
        simp only [OrderedField.sub_eq_add_neg]
        let A := innerPi p M (resolvent p M (a k) (delta0 M)) (delta0 M)
        let B := innerPi p M (resolvent p M (a 0) (delta0 M)) (delta0 M)
        let C := innerPi p M (resolvent p M (a (k + 1)) (delta0 M)) (delta0 M)
        change (A + -B) + (C + -A) = C + -B
        calc (A + -B) + (C + -A)
            = (A + -A) + (C + -B) := by ac_rfl
          _ = C + -B := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
    rw [hsum R_steps]
    simp only [OrderedField.sub_eq_add_neg]
    let A := innerPi p M (resolvent p M 0 (delta0 M)) (delta0 M)
    let B := innerPi p M (resolvent p M (a R_steps) (delta0 M)) (delta0 M)
    let C := innerPi p M (resolvent p M (a 0) (delta0 M)) (delta0 M)
    change A + -C = (A + -B) + (B + -C)
    calc A + -C
        = (B + -B) + (A + -C) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      _ = (A + -B) + (B + -C) := by ac_rfl
  rw [htel]
  apply add_le_add_r
  · have htail := innerPi_resolvent_diff p M hp_pos hp_le (a R_steps) 0 (OrderedField.le_refl 0) haR (delta0 M)
    rw [sub_zero_r] at htail
    exact htail
  · apply sumFin_le; intro m hm
    exact innerPi_resolvent_diff p M hp_pos hp_le (a m) (a (m + 1)) (ha_nonneg (m + 1) (by omega)) (hadec m hm) (delta0 M)

end ThomasAndResolvent

/-! ## Section 6: Discrete Maximum Principle, Single-Impurity Green's Function, and Sufficiency -/

section MaximumPrincipleAndGreen

variable {R : Type} [OrderedField R]

-- Minimum index of a function on {0, ..., K-1}
private theorem exists_min_fin (K : Nat) (hK : 0 < K) (w : Nat → R) :
    ∃ j : Nat, j < K ∧ ∀ i : Nat, i < K → w j ≤ w i := by
  induction K with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨0, by omega, fun i hi => ?_⟩
      have h0 : i = 0 := by omega
      subst h0; exact OrderedField.le_refl _
    | succ m' =>
      rcases ih (by omega) with ⟨j, hj, hmin⟩
      rcases OrderedField.le_total (w j) (w (m' + 1)) with hle | hle
      · refine ⟨j, by omega, fun i hi => ?_⟩
        by_cases hilt : i < m' + 1
        · exact hmin i hilt
        · have heq : i = m' + 1 := by omega
          subst heq; exact hle
      · refine ⟨m' + 1, by omega, fun i hi => ?_⟩
        by_cases hilt : i < m' + 1
        · exact OrderedField.le_trans hle (hmin i hilt)
        · have heq : i = m' + 1 := by omega
          subst heq; exact OrderedField.le_refl _

/-- Discrete Maximum Principle for strictly diagonally dominant tridiagonal operators. -/
theorem discrete_max_principle (K : Nat) (hK : 0 < K) (b w : Nat → R)
    (hb : ∀ i, i < K → (1 : R) + 1 < b i)
    (hw : ∀ i, i < K →
      (0 : R) ≤ b i * w i - (if 0 < i then w (i - 1) else 0) - (if i + 1 < K then w (i + 1) else 0)) :
    ∀ i, i < K → (0 : R) ≤ w i := by
  rcases exists_min_fin K hK w with ⟨j, hj, hmin⟩
  have hwj : (0 : R) ≤ w j := by
    rcases OrderedField.le_total 0 (w j) with hge | hle
    · exact hge
    · by_cases h0 : w j = 0
      · rw [h0]; exact OrderedField.le_refl 0
      · have hneg : w j < 0 := lt_of_not_le_r (fun h => h0 (OrderedField.le_antisymm hle h))
        have hprev : w j ≤ (if 0 < j then w (j - 1) else 0) := by
          split
          · exact hmin (j - 1) (by omega)
          · exact le_of_lt_r hneg
        have hnext : w j ≤ (if j + 1 < K then w (j + 1) else 0) := by
          split
          · exact hmin (j + 1) (by omega)
          · exact le_of_lt_r hneg
        have hsum_le : ((1 : R) + 1) * w j ≤
            (if 0 < j then w (j - 1) else 0) + (if j + 1 < K then w (j + 1) else 0) := by
          rw [right_distrib_r, OrderedField.one_mul]
          exact add_le_add_r hprev hnext
        have hlt_b : b j * w j < ((1 : R) + 1) * w j := by
          have hpos_diff : (0 : R) < b j - ((1 : R) + 1) := sub_pos_r.mpr (hb j hj)
          have hpos_neg : (0 : R) < -(w j) := neg_pos_of_neg hneg
          have hprod := mul_pos_r hpos_diff hpos_neg
          rw [mul_neg_r, right_distrib_sub] at hprod
          have hneg_sub : -(b j * w j - ((1 : R) + 1) * w j) = ((1 : R) + 1) * w j - b j * w j := by
            simp only [OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]; ac_rfl
          rw [hneg_sub, sub_pos_r] at hprod
          exact hprod
        have hlt_total : b j * w j < (if 0 < j then w (j - 1) else 0) + (if j + 1 < K then w (j + 1) else 0) :=
          lt_of_lt_of_le_r hlt_b hsum_le
        have hneg_rhs : b j * w j - (if 0 < j then w (j - 1) else 0) - (if j + 1 < K then w (j + 1) else 0) < 0 := by
          have h1 : b j * w j - (if 0 < j then w (j - 1) else 0) - (if j + 1 < K then w (j + 1) else 0) =
                    b j * w j - ((if 0 < j then w (j - 1) else 0) + (if j + 1 < K then w (j + 1) else 0)) := by
            simp only [OrderedField.sub_eq_add_neg, neg_add_r, OrderedField.add_assoc]
          rw [h1]
          have h2 := sub_pos_r.mpr hlt_total
          have h3 := add_lt_add_left_r h2 (b j * w j - ((if 0 < j then w (j - 1) else 0) + (if j + 1 < K then w (j + 1) else 0)))
          rw [add_zero_r] at h3
          have h4 : (b j * w j - ((if 0 < j then w (j - 1) else 0) + (if j + 1 < K then w (j + 1) else 0))) +
                    (((if 0 < j then w (j - 1) else 0) + (if j + 1 < K then w (j + 1) else 0)) - b j * w j) = 0 := by
            simp only [OrderedField.sub_eq_add_neg]
            let A := b j * w j
            let B := (if 0 < j then w (j - 1) else 0) + (if j + 1 < K then w (j + 1) else 0)
            change (A + -B) + (B + -A) = 0
            calc (A + -B) + (B + -A)
                = (A + -A) + (B + -B) := by ac_rfl
              _ = 0 := by rw [OrderedField.add_neg_cancel, OrderedField.add_neg_cancel, OrderedField.zero_add]
          rw [h4] at h3
          exact h3
        exact False.elim (not_le_of_lt_r hneg_rhs (hw j hj))
  intro i hi
  exact OrderedField.le_trans hwj (hmin i hi)

-- Properties of powR
theorem powR_nonneg {r : R} (hr : (0 : R) ≤ r) (n : Nat) : (0 : R) ≤ powR r n := by
  induction n with
  | zero => exact le_of_lt_r OrderedField.zero_lt_one
  | succ k ih => exact OrderedField.mul_nonneg ih hr

theorem powR_pos {r : R} (hr : (0 : R) < r) (n : Nat) : (0 : R) < powR r n := by
  induction n with
  | zero => exact OrderedField.zero_lt_one
  | succ k ih => exact mul_pos_r ih hr

theorem powR_le_one {r : R} (hr0 : (0 : R) ≤ r) (hr1 : r ≤ 1) (n : Nat) : powR r n ≤ 1 := by
  induction n with
  | zero => exact OrderedField.le_refl 1
  | succ k ih =>
    rw [powR]
    exact OrderedField.le_trans (mul_le_mul_of_nonneg_right_r ih hr0) (by rw [OrderedField.one_mul]; exact hr1)

theorem powR_add (r : R) (a b : Nat) : powR r (a + b) = powR r a * powR r b := by
  induction b with
  | zero => simp [powR, mul_one_r]
  | succ k ih => rw [Nat.add_succ, powR, powR, ih, OrderedField.mul_assoc]

theorem powR_antitone {r : R} (hr0 : (0 : R) ≤ r) (hr1 : r ≤ 1) {a b : Nat} (hab : a ≤ b) :
    powR r b ≤ powR r a := by
  have hk : ∃ k, b = a + k := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
  rcases hk with ⟨k, rfl⟩
  rw [powR_add]
  have h1 := mul_le_mul_of_nonneg_left_r (powR_le_one hr0 hr1 k) (powR_nonneg hr0 a)
  rw [mul_one_r] at h1
  exact h1

-- Geometric sum bound: ∑_{i=0}^{K-1} r^i ≤ 1 / (1 - r) for 0 ≤ r < 1
theorem sumFin_powR_le {r : R} (hr0 : (0 : R) ≤ r) (hr1 : r < 1) (K : Nat) :
    sumFin K (fun i => powR r i) ≤ (1 : R) / (1 - r) := by
  have h1r : (0 : R) < 1 - r := sub_pos_r.mpr hr1
  rw [le_div_iff_r h1r]
  have htel : sumFin K (fun i => powR r i) * (1 - r) = 1 - powR r K := by
    rw [← sumFin_mul_right]
    have hcongr : sumFin K (fun i => powR r i * (1 - r)) =
                  sumFin K (fun i => powR r i - powR r (i + 1)) := by
      apply sumFin_congr; intro i _
      rw [left_distrib_sub, mul_one_r, powR]
    rw [hcongr, sumFin_telescope]
    rfl
  rw [htel]
  have h0 := powR_nonneg hr0 K
  rw [OrderedField.sub_eq_add_neg]
  have h2 := OrderedField.add_le_add_left (neg_le_neg_r h0) (1 : R)
  rw [neg_zero_r, add_zero_r] at h2
  exact h2

-- Free Green's function for (-Δ + 2*eps(r)) where eps(r) = (1-r)^2 / (2r)
def epsOfR (r : R) : R := ((1 - r) * (1 - r)) / (((1 : R) + 1) * r)

def freeGreen (r : R) (j : Int) : R :=
  (powR r (j.natAbs + 1)) / (1 - r * r)

theorem epsOfR_pos {r : R} (hr0 : (0 : R) < r) (hr1 : r < 1) : (0 : R) < epsOfR r := by
  unfold epsOfR
  exact div_pos_r (mul_pos_r (sub_pos_r.mpr hr1) (sub_pos_r.mpr hr1)) (mul_pos_r two_pos_r hr0)

theorem one_sub_sq_pos {r : R} (hr0 : (0 : R) < r) (hr1 : r < 1) : (0 : R) < 1 - r * r := by
  have h1 : 1 - r * r = (1 - r) * (1 + r) := by
    rw [OrderedField.left_distrib, right_distrib_sub, right_distrib_sub, mul_one_r, mul_one_r, OrderedField.one_mul]
    simp only [OrderedField.sub_eq_add_neg]
    symm
    calc (1 + -r) + (r + -(r * r))
        = 1 + (-r + r) + -(r * r) := by ac_rfl
      _ = 1 + -(r * r) := by rw [neg_add_cancel_r, add_zero_r]
  rw [h1]
  have h1pr : (0 : R) < 1 + r := lt_trans_r OrderedField.zero_lt_one (by
    have h := add_lt_add_left_r hr0 (1 : R); rw [add_zero_r] at h; exact h)
  exact mul_pos_r (sub_pos_r.mpr hr1) h1pr

theorem two_add_two_eps (r : R) (hr0 : (0 : R) < r) :
    ((1 : R) + 1) + ((1 : R) + 1) * epsOfR r = r + (1 : R) / r := by
  unfold epsOfR
  have h2r : (0 : R) < ((1 : R) + 1) * r := mul_pos_r two_pos_r hr0
  apply mul_left_cancel_r (ne_of_gt_r hr0)
  rw [OrderedField.left_distrib, OrderedField.left_distrib r r ((1 : R) / r),
      OrderedField.mul_comm r ((1 : R) / r), OrderedField.div_mul_cancel 1 r (ne_of_gt_r hr0)]
  have hterm : r * (((1 : R) + 1) * (((1 - r) * (1 - r)) / (((1 : R) + 1) * r))) = (1 - r) * (1 - r) := by
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm r ((1 : R) + 1),
        OrderedField.mul_comm (((1 : R) + 1) * r), OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2r)]
  rw [hterm]
  rw [right_distrib_sub, left_distrib_sub, left_distrib_sub, mul_one_r, OrderedField.one_mul,
      OrderedField.left_distrib, mul_one_r]
  simp only [OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]
  calc (r + r) + ((1 + -r) + (-r + r * r))
      = (r + -r) + (r + -r) + (r * r + 1) := by ac_rfl
    _ = r * r + 1 := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add, OrderedField.zero_add]

theorem freeGreen_eq {r : R} (hr0 : (0 : R) < r) (hr1 : r < 1) (j : Int) :
    (((1 : R) + 1) + ((1 : R) + 1) * epsOfR r) * freeGreen r j -
    freeGreen r (j - 1) - freeGreen r (j + 1) = if j = 0 then 1 else 0 := by
  rw [two_add_two_eps r hr0]
  unfold freeGreen
  have hden : (0 : R) < 1 - r * r := one_sub_sq_pos hr0 hr1
  have hden_ne := ne_of_gt_r hden
  have hr_ne := ne_of_gt_r hr0
  apply mul_left_cancel_r hden_ne
  rw [left_distrib_sub, left_distrib_sub]
  have hc : ∀ x : R, (1 - r * r) * (x / (1 - r * r)) = x := by
    intro x; rw [OrderedField.mul_comm, OrderedField.div_mul_cancel _ _ hden_ne]
  have h1 : (1 - r * r) * ((r + (1 : R) / r) * (powR r (j.natAbs + 1) / (1 - r * r))) =
            (r + (1 : R) / r) * powR r (j.natAbs + 1) := by
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm (1 - r * r), OrderedField.mul_assoc, hc]
  rw [h1, hc, hc]
  -- Expand (r + 1/r) * r^{|j|+1} = r^{|j|+2} + r^{|j|}
  have hexp : (r + (1 : R) / r) * powR r (j.natAbs + 1) = powR r (j.natAbs + 2) + powR r j.natAbs := by
    rw [right_distrib_r]
    congr 1
    · rw [OrderedField.mul_comm, ← powR]
    · rw [powR, OrderedField.mul_comm ((1 : R) / r), OrderedField.mul_assoc,
          OrderedField.mul_comm r ((1 : R) / r), OrderedField.div_mul_cancel 1 r hr_ne, mul_one_r]
  rw [hexp]
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, mul_one_r]
    have h0 : (0 : Int).natAbs = 0 := by decide
    have h1a : ((0 : Int) - 1).natAbs = 1 := by decide
    have h1b : ((0 : Int) + 1).natAbs = 1 := by decide
    rw [h0, h1a, h1b]
    simp only [powR, OrderedField.one_mul]
    simp only [OrderedField.sub_eq_add_neg]
    calc (r * r + 1) + -(r * r) + -(r * r)
        = (r * r + -(r * r)) + (1 + -(r * r)) := by ac_rfl
      _ = 1 + -(r * r) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
  · simp only [hj, ↓reduceIte, mul_zero_r]
    -- One of |j-1|, |j+1| is |j|-1 and the other is |j|+1!
    have hcase : ((j - 1).natAbs + 1 = j.natAbs ∧ (j + 1).natAbs + 1 = j.natAbs + 2) ∨
                 ((j - 1).natAbs + 1 = j.natAbs + 2 ∧ (j + 1).natAbs + 1 = j.natAbs) := by omega
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; simp only [OrderedField.sub_eq_add_neg]
      calc (powR r (j.natAbs + 2) + powR r j.natAbs) + -powR r j.natAbs + -powR r (j.natAbs + 2)
          = (powR r (j.natAbs + 2) + -powR r (j.natAbs + 2)) + (powR r j.natAbs + -powR r j.natAbs) := by ac_rfl
        _ = 0 := by rw [OrderedField.add_neg_cancel, OrderedField.add_neg_cancel, OrderedField.zero_add]
    · rw [e1, e2]; simp only [OrderedField.sub_eq_add_neg]
      calc (powR r (j.natAbs + 2) + powR r j.natAbs) + -powR r (j.natAbs + 2) + -powR r j.natAbs
          = (powR r (j.natAbs + 2) + -powR r (j.natAbs + 2)) + (powR r j.natAbs + -powR r j.natAbs) := by ac_rfl
        _ = 0 := by rw [OrderedField.add_neg_cancel, OrderedField.add_neg_cancel, OrderedField.zero_add]

-- Single-impurity supersolution uTilde
def uTilde (p0 c0 : R) (k0 : Int) (r : R) (j : Int) : R :=
  ((1 : R) / p0) * (freeGreen r j - (c0 * freeGreen r k0 / (1 + c0 * freeGreen r 0)) * freeGreen r (j - k0))

theorem freeGreen_pos {r : R} (hr0 : (0 : R) < r) (hr1 : r < 1) (j : Int) :
    (0 : R) < freeGreen r j :=
  div_pos_r (powR_pos hr0 _) (one_sub_sq_pos hr0 hr1)

theorem uTilde_nonneg {p0 c0 r : R} (hp0 : (0 : R) < p0) (hc0 : (0 : R) < c0)
    (hr0 : (0 : R) < r) (hr1 : r < 1) (k0 j : Int) :
    (0 : R) ≤ uTilde p0 c0 k0 r j := by
  unfold uTilde
  apply OrderedField.mul_nonneg (le_of_lt_r (div_pos_r OrderedField.zero_lt_one hp0))
  rw [sub_nonneg_r]
  have hg0 : (0 : R) < freeGreen r 0 := freeGreen_pos hr0 hr1 0
  have hden : (0 : R) < 1 + c0 * freeGreen r 0 :=
    lt_trans_r OrderedField.zero_lt_one (by
      have h := add_lt_add_left_r (mul_pos_r hc0 hg0) (1 : R); rw [add_zero_r] at h; exact h)
  -- Show c0 * g(k0) / (1 + c0 * g(0)) ≤ r^{|k0|}
  have hcoef : c0 * freeGreen r k0 / (1 + c0 * freeGreen r 0) ≤ powR r k0.natAbs := by
    rw [div_le_iff_r hden, OrderedField.left_distrib, mul_one_r]
    have hgk : freeGreen r k0 = powR r k0.natAbs * freeGreen r 0 := by
      unfold freeGreen
      have h0 : (0 : Int).natAbs + 1 = 1 := by decide
      rw [h0, powR_add]
      have hden_ne := ne_of_gt_r (one_sub_sq_pos hr0 hr1)
      apply mul_left_cancel_r hden_ne
      rw [OrderedField.mul_comm (1 - r * r), OrderedField.div_mul_cancel _ _ hden_ne,
          ← OrderedField.mul_assoc, OrderedField.mul_comm (1 - r * r), OrderedField.mul_assoc,
          OrderedField.mul_comm (1 - r * r), OrderedField.div_mul_cancel _ _ hden_ne]
    rw [hgk, ← OrderedField.mul_assoc, OrderedField.mul_comm c0 (powR r k0.natAbs), OrderedField.mul_assoc]
    have hle := OrderedField.add_le_add_left (powR_nonneg (le_of_lt_r hr0) k0.natAbs) (c0 * freeGreen r 0 * powR r k0.natAbs)
    rw [add_zero_r] at hle
    rw [OrderedField.add_comm]
    have hcomm : powR r k0.natAbs * (c0 * freeGreen r 0) = c0 * freeGreen r 0 * powR r k0.natAbs := by ac_rfl
    rw [hcomm]
    exact hle
  -- Multiply by g(j - k0) > 0 and use r^{|k0|} * g(j - k0) ≤ g(j)
  have hstep1 := mul_le_mul_of_nonneg_right_r hcoef (le_of_lt_r (freeGreen_pos hr0 hr1 (j - k0)))
  apply OrderedField.le_trans hstep1
  unfold freeGreen
  have hden2 := one_sub_sq_pos hr0 hr1
  have hmul : powR r k0.natAbs * (powR r ((j - k0).natAbs + 1) / (1 - r * r)) =
              powR r (k0.natAbs + (j - k0).natAbs + 1) / (1 - r * r) := by
    apply mul_left_cancel_r (ne_of_gt_r hden2)
    rw [← OrderedField.mul_assoc, OrderedField.mul_comm (1 - r * r), OrderedField.mul_assoc,
        OrderedField.mul_comm (1 - r * r), OrderedField.div_mul_cancel _ _ (ne_of_gt_r hden2),
        OrderedField.mul_comm (1 - r * r), OrderedField.div_mul_cancel _ _ (ne_of_gt_r hden2),
        Nat.add_assoc, ← powR_add]
  rw [hmul]
  apply div_le_div_of_nonneg_right_r _ hden2
  exact powR_antitone (le_of_lt_r hr0) (le_of_lt_r hr1) (by omega)

theorem uTilde_eq {p0 c0 r : R} (_hp0 : (0 : R) < p0) (hc0 : (0 : R) < c0)
    (hr0 : (0 : R) < r) (hr1 : r < 1) (k0 j : Int) :
    (((1 : R) + 1) + (if j = k0 then c0 else 0) + ((1 : R) + 1) * epsOfR r) * uTilde p0 c0 k0 r j -
    uTilde p0 c0 k0 r (j - 1) - uTilde p0 c0 k0 r (j + 1) =
    if j = 0 then (1 : R) / p0 else 0 := by
  let A := ((1 : R) + 1) + ((1 : R) + 1) * epsOfR r
  let alpha := c0 * freeGreen r k0 / (1 + c0 * freeGreen r 0)
  have hg0 : (0 : R) < freeGreen r 0 := freeGreen_pos hr0 hr1 0
  have hden : (0 : R) < 1 + c0 * freeGreen r 0 :=
    lt_trans_r OrderedField.zero_lt_one (by
      have h := add_lt_add_left_r (mul_pos_r hc0 hg0) (1 : R); rw [add_zero_r] at h; exact h)
  -- Pull out 1/p0
  have hlin : ∀ z : Int, uTilde p0 c0 k0 r z = ((1 : R) / p0) * (freeGreen r z - alpha * freeGreen r (z - k0)) :=
    fun _ => rfl
  rw [hlin j, hlin (j - 1), hlin (j + 1)]
  have hL : (((1 : R) + 1) + (if j = k0 then c0 else 0) + ((1 : R) + 1) * epsOfR r) =
            A + (if j = k0 then c0 else 0) := by dsimp [A]; ac_rfl
  rw [hL]
  -- Factor out 1/p0 from the whole LHS
  have hfac : (A + (if j = k0 then c0 else 0)) * (((1 : R) / p0) * (freeGreen r j - alpha * freeGreen r (j - k0))) -
              ((1 : R) / p0) * (freeGreen r (j - 1) - alpha * freeGreen r (j - 1 - k0)) -
              ((1 : R) / p0) * (freeGreen r (j + 1) - alpha * freeGreen r (j + 1 - k0)) =
              ((1 : R) / p0) *
              ((A * freeGreen r j - freeGreen r (j - 1) - freeGreen r (j + 1)) -
               alpha * (A * freeGreen r (j - k0) - freeGreen r (j - k0 - 1) - freeGreen r (j - k0 + 1)) +
               (if j = k0 then c0 else 0) * (freeGreen r j - alpha * freeGreen r (j - k0))) := by
    have e1 : j - 1 - k0 = j - k0 - 1 := by omega
    have e2 : j + 1 - k0 = j - k0 + 1 := by omega
    rw [e1, e2]
    rw [← OrderedField.mul_assoc (A + _), OrderedField.mul_comm (A + _) ((1 : R) / p0), OrderedField.mul_assoc,
        ← left_distrib_sub, ← left_distrib_sub]
    congr 1
    rw [right_distrib_r, left_distrib_sub, left_distrib_sub, left_distrib_sub, left_distrib_sub,
        ← OrderedField.mul_assoc A alpha, OrderedField.mul_comm A alpha, OrderedField.mul_assoc alpha A]
    simp only [OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]
    ac_rfl
  rw [hfac, freeGreen_eq hr0 hr1 j, freeGreen_eq hr0 hr1 (j - k0)]
  -- Show: -alpha * (if j - k0 = 0 then 1 else 0) + (if j = k0 then c0 else 0) * (g(j) - alpha * g(j - k0)) = 0!
  have hcancel_k0 : -(alpha * (if j - k0 = 0 then (1 : R) else 0)) +
      (if j = k0 then c0 else 0) * (freeGreen r j - alpha * freeGreen r (j - k0)) = 0 := by
    by_cases hjk : j = k0
    · subst hjk
      have hsub0 : j - j = 0 := by omega
      simp only [hsub0, ↓reduceIte, mul_one_r]
      -- Goal: -alpha + c0 * (g(j) - alpha * g(0)) = 0 ↔ c0 * g(j) = alpha * (1 + c0 * g(0))!
      have hdef : alpha * (1 + c0 * freeGreen r 0) = c0 * freeGreen r j :=
        OrderedField.div_mul_cancel _ _ (ne_of_gt_r hden)
      rw [OrderedField.left_distrib, mul_one_r] at hdef
      rw [left_distrib_sub, ← hdef]
      have hcomm : c0 * (alpha * freeGreen r 0) = alpha * (c0 * freeGreen r 0) := by ac_rfl
      rw [hcomm]
      simp only [OrderedField.sub_eq_add_neg]
      calc -alpha + ((alpha + alpha * (c0 * freeGreen r 0)) + -(alpha * (c0 * freeGreen r 0)))
          = (-alpha + alpha) + (alpha * (c0 * freeGreen r 0) + -(alpha * (c0 * freeGreen r 0))) := by ac_rfl
        _ = 0 := by rw [neg_add_cancel_r, OrderedField.add_neg_cancel, OrderedField.zero_add]
    · have hsubne : j - k0 ≠ 0 := by omega
      simp [hjk, hsubne, mul_zero_r, zero_mul_r, neg_zero_r, OrderedField.zero_add]
  have hrearr : ((if j = 0 then (1 : R) else 0) - alpha * (if j - k0 = 0 then 1 else 0) +
                 (if j = k0 then c0 else 0) * (freeGreen r j - alpha * freeGreen r (j - k0))) =
                (if j = 0 then (1 : R) else 0) +
                (-(alpha * (if j - k0 = 0 then 1 else 0)) +
                 (if j = k0 then c0 else 0) * (freeGreen r j - alpha * freeGreen r (j - k0))) := by
    rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc]
  rw [hrearr, hcancel_k0, add_zero_r]
  split
  · exact mul_one_r _
  · exact mul_zero_r _

-- Pointwise upper bound on uTilde:
-- uTilde p0 c0 k0 r j ≤ (1/p0) * (ofNatR k0.natAbs * (r^|j| + r^|j - k0|) + (1/c0) * r^|j - k0|)
theorem uTilde_pointwise_le {p0 c0 r : R} (hp0 : (0 : R) < p0) (hc0 : (0 : R) < c0)
    (hr0 : (0 : R) < r) (hr1 : r < 1) (k0 j : Int) :
    uTilde p0 c0 k0 r j ≤
      ((1 : R) / p0) * (ofNatR k0.natAbs * (powR r j.natAbs + powR r (j - k0).natAbs) +
                        ((1 : R) / c0) * powR r (j - k0).natAbs) := by
  unfold uTilde
  apply mul_le_mul_of_nonneg_left_r _ (le_of_lt_r (div_pos_r OrderedField.zero_lt_one hp0))
  have hden := one_sub_sq_pos hr0 hr1
  have hden_ne := ne_of_gt_r hden
  have hg0 : (0 : R) < freeGreen r 0 := freeGreen_pos hr0 hr1 0
  have h1cg0 : (0 : R) < 1 + c0 * freeGreen r 0 :=
    lt_trans_r OrderedField.zero_lt_one (by
      have h := add_lt_add_left_r (mul_pos_r hc0 hg0) (1 : R); rw [add_zero_r] at h; exact h)
  -- Split: g(j) - (c0 g(k0)/(1 + c0 g(0))) g(j - k0)
  --      = (g(j) - r^{|k0|} g(j - k0)) + (r^{|k0|} / (1 + c0 g(0))) g(j - k0)!
  have hsplit : freeGreen r j - (c0 * freeGreen r k0 / (1 + c0 * freeGreen r 0)) * freeGreen r (j - k0) =
                (freeGreen r j - powR r k0.natAbs * freeGreen r (j - k0)) +
                (powR r k0.natAbs / (1 + c0 * freeGreen r 0)) * freeGreen r (j - k0) := by
    have hgk : freeGreen r k0 = powR r k0.natAbs * freeGreen r 0 := by
      unfold freeGreen
      have h0 : (0 : Int).natAbs + 1 = 1 := by decide
      rw [h0, powR_add]
      apply mul_left_cancel_r hden_ne
      rw [OrderedField.mul_comm (1 - r * r), OrderedField.div_mul_cancel _ _ hden_ne,
          ← OrderedField.mul_assoc, OrderedField.mul_comm (1 - r * r), OrderedField.mul_assoc,
          OrderedField.mul_comm (1 - r * r), OrderedField.div_mul_cancel _ _ hden_ne]
    have hcoef : powR r k0.natAbs - c0 * freeGreen r k0 / (1 + c0 * freeGreen r 0) =
                 powR r k0.natAbs / (1 + c0 * freeGreen r 0) := by
      apply mul_left_cancel_r (ne_of_gt_r h1cg0)
      rw [OrderedField.mul_comm (1 + c0 * freeGreen r 0) (_ / _),
          OrderedField.div_mul_cancel _ _ (ne_of_gt_r h1cg0),
          left_distrib_sub, OrderedField.mul_comm (1 + c0 * freeGreen r 0) (c0 * freeGreen r k0 / _),
          OrderedField.div_mul_cancel _ _ (ne_of_gt_r h1cg0),
          right_distrib_r, OrderedField.one_mul, hgk]
      have hcomm : c0 * freeGreen r 0 * powR r k0.natAbs = c0 * (powR r k0.natAbs * freeGreen r 0) := by ac_rfl
      rw [hcomm, OrderedField.sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero_r]
    rw [← hcoef, right_distrib_sub]
    simp only [OrderedField.sub_eq_add_neg]
    let A := freeGreen r j
    let B := powR r k0.natAbs * freeGreen r (j - k0)
    let C := c0 * freeGreen r k0 / (1 + c0 * freeGreen r 0) * freeGreen r (j - k0)
    change A + -C = (A + -B) + (B + -C)
    calc A + -C
        = (B + -B) + (A + -C) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      _ = (A + -B) + (B + -C) := by ac_rfl
  rw [hsplit]
  apply add_le_add_r
  · -- Term 1: g(j) - r^{|k0|} g(j - k0) ≤ |k0| * (r^{|j|} + r^{|j - k0|})
    -- Note: |k0| + |j - k0| - |j| ≤ 2 * |k0| and |j| ≤ |k0| + |j - k0|!
    -- So (r^{|j|+1} - r^{|k0|+|j-k0|+1}) / (1 - r^2) = r^{|j|+1} * (1 - r^d) / (1 - r^2)
    -- where d = |k0| + |j - k0| - |j| ≤ 2 * |k0|!
    -- And (1 - r^{2m}) / (1 - r^2) = ∑_{i=0}^{m-1} r^{2i} ≤ m = |k0|!
    have hd_le : k0.natAbs + (j - k0).natAbs - j.natAbs ≤ 2 * k0.natAbs := by omega
    have hj_le : j.natAbs ≤ k0.natAbs + (j - k0).natAbs := by omega
    unfold freeGreen
    have hnum : powR r (j.natAbs + 1) / (1 - r * r) - powR r k0.natAbs * (powR r ((j - k0).natAbs + 1) / (1 - r * r)) =
                (powR r (j.natAbs + 1) - powR r (k0.natAbs + (j - k0).natAbs + 1)) / (1 - r * r) := by
      apply mul_left_cancel_r hden_ne
      rw [left_distrib_sub, OrderedField.mul_comm (1 - r * r) (_ / _), OrderedField.div_mul_cancel _ _ hden_ne,
          OrderedField.mul_comm (1 - r * r) (_ / _), OrderedField.div_mul_cancel _ _ hden_ne,
          ← OrderedField.mul_assoc, OrderedField.mul_comm (1 - r * r), OrderedField.mul_assoc,
          OrderedField.mul_comm (1 - r * r), OrderedField.div_mul_cancel _ _ hden_ne,
          Nat.add_assoc, ← powR_add]
    rw [hnum, div_le_iff_r hden]
    -- Show: r^{|j|+1} - r^{|k0|+|j-k0|+1} ≤ r^{|j|} * (1 - r^{2*|k0|}) ≤ |k0| * (r^{|j|} + r^{|j-k0|}) * (1 - r^2)
    have hstepA : powR r (j.natAbs + 1) - powR r (k0.natAbs + (j - k0).natAbs + 1) ≤
                  powR r (j.natAbs + 1) * (1 - powR r (2 * k0.natAbs)) := by
      rw [left_distrib_sub, mul_one_r, ← powR_add]
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
      apply OrderedField.add_le_add_left
      apply neg_le_neg_r
      exact powR_antitone (le_of_lt_r hr0) (le_of_lt_r hr1) (by omega)
    have h1r2 : 1 - powR r (2 * k0.natAbs) ≤ ofNatR k0.natAbs * (1 - r * r) := by
      -- 1 - r^{2m} = (1 - r^2) * ∑_{i=0}^{m-1} r^{2i} ≤ m * (1 - r^2)!
      have htel : 1 - powR r (2 * k0.natAbs) = sumFin k0.natAbs (fun i => powR r (2 * i)) * (1 - r * r) := by
        rw [← sumFin_mul_right]
        have hc : sumFin k0.natAbs (fun i => powR r (2 * i) * (1 - r * r)) =
                  sumFin k0.natAbs (fun i => powR r (2 * i) - powR r (2 * (i + 1))) := by
          apply sumFin_congr; intro i _
          rw [left_distrib_sub, mul_one_r]
          congr 1
          have e : 2 * (i + 1) = 2 * i + 2 := by omega
          rw [e, powR_add]; simp only [powR, OrderedField.one_mul]
        rw [hc, sumFin_telescope]; rfl
      rw [htel]
      apply mul_le_mul_of_nonneg_right_r _ (le_of_lt_r hden)
      rw [← mul_one_r (ofNatR k0.natAbs), ← sumFin_const]
      apply sumFin_le; intro i _
      exact powR_le_one (le_of_lt_r hr0) (le_of_lt_r hr1) (2 * i)
    have hstepB := mul_le_mul_of_nonneg_left_r h1r2 (powR_nonneg (le_of_lt_r hr0) (j.natAbs + 1))
    apply OrderedField.le_trans (OrderedField.le_trans hstepA hstepB)
    have hrearr : powR r (j.natAbs + 1) * (ofNatR k0.natAbs * (1 - r * r)) =
                  (ofNatR k0.natAbs * powR r (j.natAbs + 1)) * (1 - r * r) := by ac_rfl
    rw [hrearr]
    apply mul_le_mul_of_nonneg_right_r _ (le_of_lt_r hden)
    apply mul_le_mul_of_nonneg_left_r _ (ofNatR_nonneg k0.natAbs)
    have hle_j : powR r (j.natAbs + 1) ≤ powR r j.natAbs :=
      powR_antitone (le_of_lt_r hr0) (le_of_lt_r hr1) (by omega)
    have hadd_pos := OrderedField.add_le_add_left (powR_nonneg (le_of_lt_r hr0) (j - k0).natAbs) (powR r j.natAbs)
    rw [add_zero_r] at hadd_pos
    exact OrderedField.le_trans hle_j hadd_pos
  · -- Term 2: (r^{|k0|} / (1 + c0 g(0))) * g(j - k0) ≤ (1 / c0) * r^{|j - k0|}
    have h0_eq : freeGreen r 0 = r / (1 - r * r) := by
      unfold freeGreen; have h0 : (0 : Int).natAbs + 1 = 1 := by decide
      rw [h0, powR, powR, OrderedField.one_mul]
    have hgj_eq : freeGreen r (j - k0) = powR r (j - k0).natAbs * freeGreen r 0 := by
      unfold freeGreen; have h0 : (0 : Int).natAbs + 1 = 1 := by decide
      rw [h0, powR_add]
      apply mul_left_cancel_r hden_ne
      rw [OrderedField.mul_comm (1 - r * r), OrderedField.div_mul_cancel _ _ hden_ne,
          ← OrderedField.mul_assoc, OrderedField.mul_comm (1 - r * r), OrderedField.mul_assoc,
          OrderedField.mul_comm (1 - r * r), OrderedField.div_mul_cancel _ _ hden_ne]
    rw [hgj_eq]
    have hrearr : (powR r k0.natAbs / (1 + c0 * freeGreen r 0)) * (powR r (j - k0).natAbs * freeGreen r 0) =
                  (powR r k0.natAbs * (freeGreen r 0 / (1 + c0 * freeGreen r 0))) * powR r (j - k0).natAbs := by
      apply mul_left_cancel_r (ne_of_gt_r h1cg0)
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm (1 + c0 * freeGreen r 0) (_ / _), OrderedField.div_mul_cancel _ _ (ne_of_gt_r h1cg0)]
      have hR : (1 + c0 * freeGreen r 0) * ((powR r k0.natAbs * (freeGreen r 0 / (1 + c0 * freeGreen r 0))) * powR r (j - k0).natAbs) =
                powR r k0.natAbs * freeGreen r 0 * powR r (j - k0).natAbs := by
        calc (1 + c0 * freeGreen r 0) * ((powR r k0.natAbs * (freeGreen r 0 / (1 + c0 * freeGreen r 0))) * powR r (j - k0).natAbs)
            = ((freeGreen r 0 / (1 + c0 * freeGreen r 0)) * (1 + c0 * freeGreen r 0)) * (powR r k0.natAbs * powR r (j - k0).natAbs) := by ac_rfl
          _ = freeGreen r 0 * (powR r k0.natAbs * powR r (j - k0).natAbs) := by rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r h1cg0)]
          _ = powR r k0.natAbs * freeGreen r 0 * powR r (j - k0).natAbs := by ac_rfl
      rw [hR]; ac_rfl
    rw [hrearr]
    apply mul_le_mul_of_nonneg_right_r _ (powR_nonneg (le_of_lt_r hr0) _)
    -- Show: r^{|k0|} * (g(0) / (1 + c0 g(0))) ≤ 1 * (1 / c0) = 1 / c0!
    have hg_le : freeGreen r 0 / (1 + c0 * freeGreen r 0) ≤ (1 : R) / c0 := by
      rw [div_le_iff_r h1cg0]
      have h1 := OrderedField.add_le_add_left (le_of_lt_r (OrderedField.zero_lt_one (R := R))) (c0 * freeGreen r 0)
      rw [add_zero_r, OrderedField.add_comm] at h1
      have h2 := mul_le_mul_of_nonneg_left_r h1 (le_of_lt_r (div_pos_r OrderedField.zero_lt_one hc0))
      have hL : ((1 : R) / c0) * (c0 * freeGreen r 0) = freeGreen r 0 := by
        rw [← OrderedField.mul_assoc, OrderedField.div_mul_cancel 1 c0 (ne_of_gt_r hc0), OrderedField.one_mul]
      rw [hL] at h2
      exact h2
    have hstep := mul_le_mul_of_nonneg_left_r hg_le (powR_nonneg (le_of_lt_r hr0) k0.natAbs)
    apply OrderedField.le_trans hstep
    have hstep2 := mul_le_mul_of_nonneg_right_r (powR_le_one (le_of_lt_r hr0) (le_of_lt_r hr1) k0.natAbs)
                     (le_of_lt_r (div_pos_r OrderedField.zero_lt_one hc0))
    rw [OrderedField.one_mul] at hstep2
    exact hstep2

-- Bound on ∑_{i=0}^{2M} (uTilde p0 c0 k0 r (site M i))^2
theorem sumFin_powR_abs_le {r : R} (hr0 : (0 : R) ≤ r) (hr1 : r < 1) (M : Nat) (shift : Int) :
    sumFin (2 * M + 1) (fun i => powR r (site M i - shift).natAbs) ≤ ((1 : R) + 1) / (1 - r) := by
  -- Split indices into site M i - shift ≥ 0 and site M i - shift < 0, or simpler:
  -- For every j ∈ Z, powR r |j| ≤ (if 0 ≤ j then r^j else 0) + (if j < 0 then r^(-j) else 0)
  -- Even simpler: bound by sum over 0 ≤ i < 2M+1 where site M i ≥ shift + sum where site M i < shift!
  -- Actually, let's prove for ANY a ≤ b : Int, ∑_{t=0}^{K-1} r^{|a + t|} ≤ 2 / (1 - r)!
  have hgen : ∀ (K : Nat) (a : Int),
      sumFin K (fun t => powR r (a + (t : Int)).natAbs) ≤ ((1 : R) + 1) / (1 - r) := by
    intro K a
    by_cases ha : 0 ≤ a
    · -- All terms have a + t ≥ t ≥ 0, so r^{|a+t|} ≤ r^t!
      have h1 : sumFin K (fun t => powR r (a + (t : Int)).natAbs) ≤ sumFin K (fun t => powR r t) := by
        apply sumFin_le; intro t _
        exact powR_antitone hr0 (le_of_lt_r hr1) (by omega)
      apply OrderedField.le_trans h1
      apply OrderedField.le_trans (sumFin_powR_le hr0 hr1 K)
      apply div_le_div_of_nonneg_right_r _ (sub_pos_r.mpr hr1)
      have h12 := OrderedField.add_le_add_left (le_of_lt_r (OrderedField.zero_lt_one (R := R))) (1 : R)
      rw [add_zero_r] at h12; exact h12
    · -- a < 0: split at m = min K (-a).toNat
      let m := Nat.min K (-a).toNat
      have hm_le_K : m ≤ K := Nat.min_le_left K (-a).toNat
      have hm_le_a : m ≤ (-a).toNat := Nat.min_le_right K (-a).toNat
      have hsp : K = m + (K - m) := by omega
      rw [hsp, sumFin_split]
      -- First part: t < m ≤ (-a).toNat, so a + t < 0 and |a + t| ≥ m - 1 - t
      have hP1 : sumFin m (fun t => powR r (a + (t : Int)).natAbs) ≤ (1 : R) / (1 - r) := by
        have hrev : sumFin m (fun t => powR r (a + (t : Int)).natAbs) ≤
                    sumFin m (fun t => powR r (m - 1 - t)) := by
          apply sumFin_le; intro t ht
          exact powR_antitone hr0 (le_of_lt_r hr1) (by omega)
        have hsum_rev : ∀ L : Nat, sumFin L (fun t => powR r (L - 1 - t)) = sumFin L (fun t => powR r t) := by
          intro L
          induction L with
          | zero => rfl
          | succ q ihq =>
            have h1 : q + 1 = 1 + q := by omega
            have hL : sumFin (q + 1) (fun t => powR r (q + 1 - 1 - t)) =
                      sumFin (1 + q) (fun t => powR r (1 + q - 1 - t)) := by rw [h1]
            rw [hL, sumFin_split, sumFin, sumFin, OrderedField.zero_add, sumFin, ← ihq]
            have h0 : 1 + q - 1 - 0 = q := by omega
            rw [h0, OrderedField.add_comm]
            congr 1
            apply sumFin_congr; intro t _
            have he : 1 + q - 1 - (1 + t) = q - 1 - t := by omega
            rw [he]
        rw [hsum_rev m] at hrev
        exact OrderedField.le_trans hrev (sumFin_powR_le hr0 hr1 m)
      -- Second part: t ≥ 0 with a + m + t ≥ t (when K > m, m = (-a).toNat so a + m = 0!)
      have hP2 : sumFin (K - m) (fun t => powR r (a + ((m + t : Nat) : Int)).natAbs) ≤ (1 : R) / (1 - r) := by
        by_cases hKm : K - m = 0
        · rw [hKm, sumFin]
          exact le_of_lt_r (div_pos_r OrderedField.zero_lt_one (sub_pos_r.mpr hr1))
        · have hm_eq : m = (-a).toNat := by
            dsimp [m]
            have hlt : (-a).toNat ≤ K := by
              by_cases h : K ≤ (-a).toNat
              · have : Nat.min K (-a).toNat = K := Nat.min_eq_left h
                omega
              · omega
            exact Nat.min_eq_right hlt
          have h1 : sumFin (K - m) (fun t => powR r (a + ((m + t : Nat) : Int)).natAbs) ≤
                    sumFin (K - m) (fun t => powR r t) := by
            apply sumFin_le; intro t _
            exact powR_antitone hr0 (le_of_lt_r hr1) (by omega)
          exact OrderedField.le_trans h1 (sumFin_powR_le hr0 hr1 (K - m))
      have htot := add_le_add_r hP1 hP2
      have hdiv2 : (1 : R) / (1 - r) + (1 : R) / (1 - r) = ((1 : R) + 1) / (1 - r) := by
        have h1r := ne_of_gt_r (sub_pos_r.mpr hr1)
        apply mul_left_cancel_r h1r
        rw [OrderedField.left_distrib,
            OrderedField.mul_comm (1 - r), OrderedField.div_mul_cancel _ _ h1r,
            OrderedField.mul_comm (1 - r), OrderedField.div_mul_cancel _ _ h1r]
      rw [hdiv2] at htot
      exact htot
  have hcongr : sumFin (2 * M + 1) (fun i => powR r (site M i - shift).natAbs) =
                sumFin (2 * M + 1) (fun t => powR r ((-(M : Int) - shift) + (t : Int)).natAbs) := by
    apply sumFin_congr; intro i _
    unfold site; congr 2; omega
  rw [hcongr]
  exact hgen (2 * M + 1) (-(M : Int) - shift)

theorem uTilde_norm_bound (p : Int → R) (M : Nat) (k0 : Int) (ω : R)
    (hω_pos : (0 : R) < ω) (hω_le : ∀ j, ω ≤ p j) (hp_le : ∀ j, p j ≤ (1 : R) / ((1 : R) + 1))
    (hk0_lt : p k0 < (1 : R) / ((1 : R) + 1))
    (hk0_in : k0.natAbs ≤ M) (hMeven : M % 2 = 0)
    (r : R) (hr0 : (0 : R) < r) (hr1 : r < 1) :
    let c0 := ((1 : R) + 1) / p k0 - (((1 : R) + 1) + ((1 : R) + 1))
    let C := ((1 : R) / (ω * (p 0 * p 0))) *
             (ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
              ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0)))
    normPiSq p M (resolvent p M (epsOfR r) (delta0 M)) ≤ C / (1 - r) := by
  intro c0 C
  have hp_pos : ∀ j, (0 : R) < p j := fun j => lt_of_lt_of_le_r hω_pos (hω_le j)
  have hc0_pos : (0 : R) < c0 := by
    dsimp [c0]
    rw [sub_pos_r]
    have h4pos : (0 : R) < ((1 : R) + 1) + ((1 : R) + 1) := by
      have h := add_lt_add_r (two_pos_r (R := R)) (two_pos_r (R := R))
      rw [OrderedField.zero_add] at h; exact h
    have hlt := mul_lt_mul_of_pos_left_r hk0_lt h4pos
    rw [right_distrib_r ((1 : R) + 1) ((1 : R) + 1) ((1 : R) / ((1 : R) + 1)), two_mul_half_r] at hlt
    have hdiv := mul_lt_mul_of_pos_right_r hlt (div_pos_r OrderedField.zero_lt_one (hp_pos k0))
    have eL : ((((1 : R) + 1) + ((1 : R) + 1)) * p k0) * ((1 : R) / p k0) = ((1 : R) + 1) + ((1 : R) + 1) := by
      rw [OrderedField.mul_assoc, OrderedField.mul_comm (p k0) ((1 : R) / p k0),
          OrderedField.div_mul_cancel 1 _ (ne_of_gt_r (hp_pos k0)), mul_one_r]
    have eR : ((1 : R) + 1) * ((1 : R) / p k0) = ((1 : R) + 1) / p k0 := by
      apply mul_left_cancel_r (ne_of_gt_r (hp_pos k0))
      rw [OrderedField.mul_comm (p k0) (((1 : R) + 1) / p k0),
          OrderedField.div_mul_cancel _ _ (ne_of_gt_r (hp_pos k0)),
          ← OrderedField.mul_assoc, OrderedField.mul_comm (p k0) ((1 : R) + 1), OrderedField.mul_assoc,
          OrderedField.mul_comm (p k0) ((1 : R) / p k0), OrderedField.div_mul_cancel 1 _ (ne_of_gt_r (hp_pos k0)),
          mul_one_r]
    rw [eL, eR] at hdiv
    exact hdiv
  -- Let g_sol be the Thomas solution for resolventDiag p M (epsOfR r)
  let eps := epsOfR r
  have heps : (0 : R) < eps := epsOfR_pos hr0 hr1
  let g_sol := thomasSolve (2 * M + 1) (resolventDiag p M eps)
    (fun i => ((1 : R) / p (site M i)) * gauge (delta0 M) i)
  have hnorm_eq : normPiSq p M (resolvent p M eps (delta0 M)) = normPiSq p M g_sol := by
    unfold normPiSq resolvent
    exact innerPi_gauge p M g_sol g_sol
  rw [hnorm_eq]
  -- Since M is even, gauge (delta0 M) i = delta0 M i!
  have hgauge_d0 : ∀ i, gauge (delta0 (R := R) M) i = delta0 (R := R) M i := by
    intro i; unfold gauge delta0
    by_cases h : i = M
    · subst h; simp [hMeven]
    · simp [h, neg_zero_r]
  -- Show resolventDiag p M eps i > 2 for all i
  have hb_gt2 : ∀ i, i < 2 * M + 1 → (1 : R) + 1 < resolventDiag p M eps i := by
    intro i _
    have hge := resolventDiag_ge_two p M hp_pos hp_le 0 (OrderedField.le_refl 0) i
    have hdiff : resolventDiag p M eps i - resolventDiag p M 0 i = eps / p (site M i) := by
      unfold resolventDiag
      rw [add_zero_r]
      have hne := ne_of_gt_r (hp_pos (site M i))
      apply mul_left_cancel_r hne
      rw [left_distrib_sub, left_distrib_sub, left_distrib_sub,
          OrderedField.mul_comm (p (site M i)) (((1 : R) + 1 + eps) / p (site M i)), OrderedField.div_mul_cancel _ _ hne,
          OrderedField.mul_comm (p (site M i)) (((1 : R) + 1) / p (site M i)), OrderedField.div_mul_cancel _ _ hne,
          OrderedField.mul_comm (p (site M i)) (eps / p (site M i)), OrderedField.div_mul_cancel _ _ hne]
      rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
          neg_add_r, neg_neg_r]
      let A := (1 : R) + 1
      let B := p (site M i) * ((1 : R) + 1)
      change (A + eps + -B) + (-A + B) = eps
      calc (A + eps + -B) + (-A + B)
          = (A + -A) + (-B + B) + eps := by ac_rfl
        _ = eps := by rw [OrderedField.add_neg_cancel, neg_add_cancel_r, OrderedField.zero_add, OrderedField.zero_add]
    have hpos_d := div_pos_r heps (hp_pos (site M i))
    rw [← hdiff, sub_pos_r] at hpos_d
    exact lt_of_le_of_lt_r hge hpos_d
  -- Apply discrete_max_principle to g_sol: 0 ≤ g_sol i
  have hg_spec := thomasSolve_spec (2 * M + 1) (by omega) (resolventDiag p M eps)
    (fun i => ((1 : R) / p (site M i)) * gauge (delta0 M) i)
    (fun i hi => le_of_lt_r (hb_gt2 i hi))
  have hg_nonneg : ∀ i, i < 2 * M + 1 → (0 : R) ≤ g_sol i := by
    apply discrete_max_principle (2 * M + 1) (by omega) (resolventDiag p M eps) g_sol hb_gt2
    intro i hi
    rw [hg_spec i hi, hgauge_d0 i]
    unfold delta0
    split
    · rw [mul_one_r]; exact le_of_lt_r (div_pos_r OrderedField.zero_lt_one (hp_pos (site M i)))
    · rw [mul_zero_r]; exact OrderedField.le_refl 0
  -- Apply discrete_max_principle to w i := uTilde p 0 c0 k0 r (site M i) - g_sol i!
  have hg_le_tilde : ∀ i, i < 2 * M + 1 → g_sol i ≤ uTilde (p 0) c0 k0 r (site M i) := by
    intro i hi
    rw [← sub_nonneg_r]
    have hw_nonneg : ∀ t, t < 2 * M + 1 → (0 : R) ≤ uTilde (p 0) c0 k0 r (site M t) - g_sol t := by
      apply discrete_max_principle (2 * M + 1) (by omega) (resolventDiag p M eps)
        (fun t => uTilde (p 0) c0 k0 r (site M t) - g_sol t) hb_gt2
      intro t ht
      -- Expand L (uTilde - g_sol) = L uTilde - L g_sol
      have htilde_ge : (if site M t = 0 then (1 : R) / p 0 else 0) ≤
          resolventDiag p M eps t * uTilde (p 0) c0 k0 r (site M t) -
          (if 0 < t then uTilde (p 0) c0 k0 r (site M (t - 1)) else 0) -
          (if t + 1 < 2 * M + 1 then uTilde (p 0) c0 k0 r (site M (t + 1)) else 0) := by
        rw [← uTilde_eq (hp_pos 0) hc0_pos hr0 hr1 k0 (site M t)]
        -- Compare diag: 2 + (if site M t = k0 then c0 else 0) + 2*eps ≤ resolventDiag p M eps t
        have hdiag_le : ((1 : R) + 1) + (if site M t = k0 then c0 else 0) + ((1 : R) + 1) * eps ≤
                        resolventDiag p M eps t := by
          unfold resolventDiag
          have h2eps : ((1 : R) + 1) * eps ≤ eps / p (site M t) := by
            rw [le_div_iff_r (hp_pos (site M t))]
            have h1 := mul_le_mul_of_nonneg_left_r (hp_le (site M t)) (le_of_lt_r two_pos_r)
            rw [two_mul_half_r] at h1
            have h2 := mul_le_mul_of_nonneg_left_r h1 (le_of_lt_r heps)
            rw [mul_one_r] at h2
            have h3 : eps * (((1 : R) + 1) * p (site M t)) = (((1 : R) + 1) * eps) * p (site M t) := by ac_rfl
            rw [h3] at h2; exact h2
          have hsplit_d : (((1 : R) + 1) + eps) / p (site M t) - ((1 : R) + 1) =
                          (((1 : R) + 1) / p (site M t) - ((1 : R) + 1)) + eps / p (site M t) := by
            have hne := ne_of_gt_r (hp_pos (site M t))
            apply mul_left_cancel_r hne
            rw [left_distrib_sub, OrderedField.mul_comm (p (site M t)) (((1 : R) + 1 + eps) / p (site M t)),
                OrderedField.div_mul_cancel _ _ hne,
                OrderedField.left_distrib (p (site M t)) (((1 : R) + 1) / p (site M t) - ((1 : R) + 1)),
                left_distrib_sub,
                OrderedField.mul_comm (p (site M t)) (((1 : R) + 1) / p (site M t)), OrderedField.div_mul_cancel _ _ hne,
                OrderedField.mul_comm (p (site M t)) (eps / p (site M t)), OrderedField.div_mul_cancel _ _ hne]
            simp only [OrderedField.sub_eq_add_neg]; ac_rfl
          rw [hsplit_d]
          apply add_le_add_r _ h2eps
          by_cases htk : site M t = k0
          · rw [htk]; simp only [↓reduceIte]; dsimp [c0]
            let A := (1 : R) + 1
            let B := ((1 : R) + 1) / p k0
            change A + (B - (A + A)) ≤ B - A
            have heq : A + (B - (A + A)) = B - A := by
              rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg, neg_add_r]
              calc A + (B + (-A + -A))
                  = (A + -A) + (B + -A) := by ac_rfl
                _ = B + -A := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
            rw [heq]; exact OrderedField.le_refl _
          · simp only [htk, ↓reduceIte, add_zero_r]
            exact resolventDiag_ge_two p M hp_pos hp_le 0 (OrderedField.le_refl 0) t |> fun h => by
              unfold resolventDiag at h; rw [add_zero_r] at h; exact h
        have hmul_le := mul_le_mul_of_nonneg_right_r hdiag_le (uTilde_nonneg (hp_pos 0) hc0_pos hr0 hr1 k0 (site M t))
        have hprev_le : (if 0 < t then uTilde (p 0) c0 k0 r (site M (t - 1)) else 0) ≤
                        uTilde (p 0) c0 k0 r (site M t - 1) := by
          by_cases h0 : 0 < t
          · simp only [h0, ↓reduceIte]
            have he : site M (t - 1) = site M t - 1 := by unfold site; omega
            rw [he]; exact OrderedField.le_refl _
          · simp only [h0, ↓reduceIte]; exact uTilde_nonneg (hp_pos 0) hc0_pos hr0 hr1 k0 _
        have hnext_le : (if t + 1 < 2 * M + 1 then uTilde (p 0) c0 k0 r (site M (t + 1)) else 0) ≤
                        uTilde (p 0) c0 k0 r (site M t + 1) := by
          by_cases hhi : t + 1 < 2 * M + 1
          · simp only [hhi, ↓reduceIte]
            have he : site M (t + 1) = site M t + 1 := by unfold site; omega
            rw [he]; exact OrderedField.le_refl _
          · simp only [hhi, ↓reduceIte]; exact uTilde_nonneg (hp_pos 0) hc0_pos hr0 hr1 k0 _
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg,
            OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
        exact add_le_add_r (add_le_add_r hmul_le (neg_le_neg_r hprev_le)) (neg_le_neg_r hnext_le)
      -- Subtract hg_spec t ht from htilde_ge!
      have hg_eq_rhs : ((1 : R) / p (site M t)) * gauge (delta0 M) t =
                       if site M t = 0 then (1 : R) / p 0 else 0 := by
        rw [hgauge_d0 t]; unfold delta0
        by_cases htM : t = M
        · subst htM
          have hs : site t t = 0 := by unfold site; omega
          simp [hs, mul_one_r]
        · have hs : site M t ≠ 0 := by unfold site; omega
          simp [htM, hs, mul_zero_r]
      have hlin_sub : resolventDiag p M eps t * (uTilde (p 0) c0 k0 r (site M t) - g_sol t) -
          (if 0 < t then uTilde (p 0) c0 k0 r (site M (t - 1)) - g_sol (t - 1) else 0) -
          (if t + 1 < 2 * M + 1 then uTilde (p 0) c0 k0 r (site M (t + 1)) - g_sol (t + 1) else 0) =
          (resolventDiag p M eps t * uTilde (p 0) c0 k0 r (site M t) -
           (if 0 < t then uTilde (p 0) c0 k0 r (site M (t - 1)) else 0) -
           (if t + 1 < 2 * M + 1 then uTilde (p 0) c0 k0 r (site M (t + 1)) else 0)) -
          (resolventDiag p M eps t * g_sol t -
           (if 0 < t then g_sol (t - 1) else 0) -
           (if t + 1 < 2 * M + 1 then g_sol (t + 1) else 0)) := by
        have hif1 : (if 0 < t then uTilde (p 0) c0 k0 r (site M (t - 1)) - g_sol (t - 1) else 0) =
                    (if 0 < t then uTilde (p 0) c0 k0 r (site M (t - 1)) else 0) - (if 0 < t then g_sol (t - 1) else 0) := by
          split <;> simp [sub_zero_r]
        have hif2 : (if t + 1 < 2 * M + 1 then uTilde (p 0) c0 k0 r (site M (t + 1)) - g_sol (t + 1) else 0) =
                    (if t + 1 < 2 * M + 1 then uTilde (p 0) c0 k0 r (site M (t + 1)) else 0) -
                    (if t + 1 < 2 * M + 1 then g_sol (t + 1) else 0) := by
          split <;> simp [sub_zero_r]
        rw [hif1, hif2, left_distrib_sub]
        simp only [OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]
        ac_rfl
      rw [hlin_sub, hg_spec t ht, hg_eq_rhs, sub_nonneg_r]
      exact htilde_ge
    exact hw_nonneg i hi
  -- Now bound normPiSq p M g_sol ≤ (1/ω) * ∑ uTilde(site M i)^2 ≤ C / (1 - r)!
  unfold normPiSq innerPi
  have hstep1 : sumFin (2 * M + 1) (fun i => ((1 : R) / p (site M i)) * (g_sol i * g_sol i)) ≤
                ((1 : R) / ω) * sumFin (2 * M + 1) (fun i => uTilde (p 0) c0 k0 r (site M i) * uTilde (p 0) c0 k0 r (site M i)) := by
    rw [← sumFin_mul_left]
    apply sumFin_le; intro i hi
    have hinv_le : (1 : R) / p (site M i) ≤ (1 : R) / ω := by
      rw [div_le_iff_r (hp_pos (site M i))]
      have h1 := mul_le_mul_of_nonneg_left_r (hω_le (site M i)) (le_of_lt_r (div_pos_r OrderedField.zero_lt_one hω_pos))
      rw [OrderedField.div_mul_cancel 1 ω (ne_of_gt_r hω_pos)] at h1
      exact h1
    have hsq_le : g_sol i * g_sol i ≤ uTilde (p 0) c0 k0 r (site M i) * uTilde (p 0) c0 k0 r (site M i) :=
      OrderedField.le_trans
        (mul_le_mul_of_nonneg_left_r (hg_le_tilde i hi) (hg_nonneg i hi))
        (mul_le_mul_of_nonneg_right_r (hg_le_tilde i hi) (uTilde_nonneg (hp_pos 0) hc0_pos hr0 hr1 k0 (site M i)))
    exact OrderedField.le_trans
      (mul_le_mul_of_nonneg_right_r hinv_le (sq_nonneg_r (g_sol i)))
      (mul_le_mul_of_nonneg_left_r hsq_le (le_of_lt_r (div_pos_r OrderedField.zero_lt_one hω_pos)))
  apply OrderedField.le_trans hstep1
  -- Bound uTilde(j)^2 using (a + b)^2 ≤ 2 a^2 + 2 b^2 and uTilde_pointwise_le!
  have hsq_add : ∀ a b : R, (a + b) * (a + b) ≤ ((1 : R) + 1) * (a * a + b * b) := by
    intro a b
    have h := two_mul_le_sq_add_sq a b
    rw [OrderedField.left_distrib, right_distrib_r, right_distrib_r, OrderedField.left_distrib]
    have hL : (a * a + b * a) + (a * b + b * b) = (a * a + b * b) + ((1 : R) + 1) * (a * b) := by
      rw [right_distrib_r, OrderedField.one_mul, OrderedField.mul_comm b a]; ac_rfl
    have hR : ((1 : R) + 1) * (a * a) + ((1 : R) + 1) * (b * b) = (a * a + b * b) + (a * a + b * b) := by
      rw [right_distrib_r, right_distrib_r, OrderedField.one_mul, OrderedField.one_mul]; ac_rfl
    rw [hL, hR]
    exact OrderedField.add_le_add_left h (a * a + b * b)
  -- For each i: uTilde(j)^2 ≤ (1/p0^2) * (4 k0^2 * (r^{2|j|} + r^{2|j-k0|}) + 2/c0^2 * r^{2|j-k0|})
  -- and r^{2|m|} ≤ r^{|m|}!
  have hpt_sq : ∀ i, i < 2 * M + 1 →
      uTilde (p 0) c0 k0 r (site M i) * uTilde (p 0) c0 k0 r (site M i) ≤
      ((1 : R) / (p 0 * p 0)) *
        (ofNatR 4 * (ofNatR k0.natAbs * ofNatR k0.natAbs) * (powR r (site M i).natAbs + powR r (site M i - k0).natAbs) +
         ((1 : R) + 1) * (((1 : R) / c0) * ((1 : R) / c0)) * powR r (site M i - k0).natAbs) := by
    intro i _
    have hpt := uTilde_pointwise_le (hp_pos 0) hc0_pos hr0 hr1 k0 (site M i)
    have hu0 := uTilde_nonneg (hp_pos 0) hc0_pos hr0 hr1 k0 (site M i)
    let X1 := ofNatR (R := R) k0.natAbs * (powR r (site M i).natAbs + powR r (site M i - k0).natAbs)
    let X2 := ((1 : R) / c0) * powR r (site M i - k0).natAbs
    have hX_nonneg : (0 : R) ≤ ((1 : R) / p 0) * (X1 + X2) := OrderedField.le_trans hu0 hpt
    have hsq1 : uTilde (p 0) c0 k0 r (site M i) * uTilde (p 0) c0 k0 r (site M i) ≤
                (((1 : R) / p 0) * (X1 + X2)) * (((1 : R) / p 0) * (X1 + X2)) :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_left_r hpt hu0) (mul_le_mul_of_nonneg_right_r hpt hX_nonneg)
    have hp0sq : ((1 : R) / p 0) * ((1 : R) / p 0) = (1 : R) / (p 0 * p 0) := by
      have hp0_ne := ne_of_gt_r (hp_pos 0)
      have hp0sq_ne := ne_of_gt_r (mul_pos_r (hp_pos 0) (hp_pos 0))
      apply mul_left_cancel_r hp0sq_ne
      rw [OrderedField.mul_comm (p 0 * p 0) ((1 : R) / (p 0 * p 0)), OrderedField.div_mul_cancel 1 _ hp0sq_ne]
      calc (p 0 * p 0) * (((1 : R) / p 0) * ((1 : R) / p 0))
          = (((1 : R) / p 0) * p 0) * (((1 : R) / p 0) * p 0) := by ac_rfl
        _ = 1 := by rw [OrderedField.div_mul_cancel 1 _ hp0_ne, OrderedField.one_mul]
    have hrearr1 : (((1 : R) / p 0) * (X1 + X2)) * (((1 : R) / p 0) * (X1 + X2)) =
                   ((1 : R) / (p 0 * p 0)) * ((X1 + X2) * (X1 + X2)) := by
      rw [← hp0sq]; ac_rfl
    rw [hrearr1] at hsq1
    apply OrderedField.le_trans hsq1
    apply mul_le_mul_of_nonneg_left_r _ (le_of_lt_r (div_pos_r OrderedField.zero_lt_one (mul_pos_r (hp_pos 0) (hp_pos 0))))
    apply OrderedField.le_trans (hsq_add X1 X2)
    rw [OrderedField.left_distrib]
    apply add_le_add_r
    · -- 2 * X1^2 ≤ 4 * k0^2 * (r^{|j|} + r^{|j-k0|})
      dsimp [X1]
      have hsq_r : (powR r (site M i).natAbs + powR r (site M i - k0).natAbs) *
                   (powR r (site M i).natAbs + powR r (site M i - k0).natAbs) ≤
                   ((1 : R) + 1) * (powR r (site M i).natAbs + powR r (site M i - k0).natAbs) := by
        apply OrderedField.le_trans (hsq_add _ _)
        apply mul_le_mul_of_nonneg_left_r _ (le_of_lt_r two_pos_r)
        apply add_le_add_r
        · rw [← powR_add]; exact powR_antitone (le_of_lt_r hr0) (le_of_lt_r hr1) (by omega)
        · rw [← powR_add]; exact powR_antitone (le_of_lt_r hr0) (le_of_lt_r hr1) (by omega)
      have hre : ((1 : R) + 1) * ((ofNatR k0.natAbs * (powR r (site M i).natAbs + powR r (site M i - k0).natAbs)) *
                                  (ofNatR k0.natAbs * (powR r (site M i).natAbs + powR r (site M i - k0).natAbs))) =
                 (((1 : R) + 1) * (ofNatR k0.natAbs * ofNatR k0.natAbs)) *
                 ((powR r (site M i).natAbs + powR r (site M i - k0).natAbs) *
                  (powR r (site M i).natAbs + powR r (site M i - k0).natAbs)) := by ac_rfl
      rw [hre]
      have hstep := mul_le_mul_of_nonneg_left_r hsq_r
        (OrderedField.mul_nonneg (le_of_lt_r two_pos_r) (sq_nonneg_r (ofNatR k0.natAbs)))
      have h4eq : ofNatR (R := R) 4 = ((1 : R) + 1) * ((1 : R) + 1) := by
        simp only [ofNatR, OrderedField.zero_add, OrderedField.left_distrib, mul_one_r, OrderedField.add_assoc]
      have hre2 : (((1 : R) + 1) * (ofNatR k0.natAbs * ofNatR k0.natAbs)) *
                  (((1 : R) + 1) * (powR r (site M i).natAbs + powR r (site M i - k0).natAbs)) =
                  ofNatR 4 * (ofNatR k0.natAbs * ofNatR k0.natAbs) *
                  (powR r (site M i).natAbs + powR r (site M i - k0).natAbs) := by rw [h4eq]; ac_rfl
      rw [hre2] at hstep; exact hstep
    · -- 2 * X2^2 ≤ 2 * (1/c0)^2 * r^{|j-k0|}
      dsimp [X2]
      have hre : ((1 : R) + 1) * ((((1 : R) / c0) * powR r (site M i - k0).natAbs) *
                                  (((1 : R) / c0) * powR r (site M i - k0).natAbs)) =
                 (((1 : R) + 1) * (((1 : R) / c0) * ((1 : R) / c0))) *
                 (powR r (site M i - k0).natAbs * powR r (site M i - k0).natAbs) := by ac_rfl
      rw [hre]
      apply mul_le_mul_of_nonneg_left_r _
        (OrderedField.mul_nonneg (le_of_lt_r two_pos_r) (sq_nonneg_r ((1 : R) / c0)))
      rw [← powR_add]
      exact powR_antitone (le_of_lt_r hr0) (le_of_lt_r hr1) (by omega)
  -- Sum hpt_sq over i = 0 .. 2M
  have hsum_u := sumFin_le hpt_sq
  rw [sumFin_mul_left, sumFin_add, sumFin_mul_left, sumFin_add, sumFin_mul_left] at hsum_u
  have hS1 := sumFin_powR_abs_le (le_of_lt_r hr0) hr1 M 0
  have hS1' : sumFin (2 * M + 1) (fun i => powR r (site M i).natAbs) ≤ ((1 : R) + 1) / (1 - r) := by
    have heq : sumFin (2 * M + 1) (fun i => powR r (site M i).natAbs) =
               sumFin (2 * M + 1) (fun i => powR r (site M i - 0).natAbs) := by
      apply sumFin_congr; intro i _; congr 2; omega
    rw [heq]; exact hS1
  have hS2 := sumFin_powR_abs_le (le_of_lt_r hr0) hr1 M k0
  have hsum_comb :
      ofNatR 4 * (ofNatR k0.natAbs * ofNatR k0.natAbs) *
        (sumFin (2 * M + 1) (fun i => powR r (site M i).natAbs) +
         sumFin (2 * M + 1) (fun i => powR r (site M i - k0).natAbs)) +
      ((1 : R) + 1) * (((1 : R) / c0) * ((1 : R) / c0)) *
        sumFin (2 * M + 1) (fun i => powR r (site M i - k0).natAbs) ≤
      (ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
       ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0))) / (1 - r) := by
    have h1r := sub_pos_r.mpr hr1
    have h1r_ne := ne_of_gt_r h1r
    rw [le_div_iff_r h1r, right_distrib_r]
    have hT1 : ofNatR 4 * (ofNatR k0.natAbs * ofNatR k0.natAbs) *
               (sumFin (2 * M + 1) (fun i => powR r (site M i).natAbs) +
                sumFin (2 * M + 1) (fun i => powR r (site M i - k0).natAbs)) * (1 - r) ≤
               ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) := by
      have hs12 := add_le_add_r hS1' hS2
      have hm1 := mul_le_mul_of_nonneg_left_r hs12
        (OrderedField.mul_nonneg (ofNatR_nonneg 4) (sq_nonneg_r (ofNatR k0.natAbs)))
      have hm2 := mul_le_mul_of_nonneg_right_r hm1 (le_of_lt_r h1r)
      apply OrderedField.le_trans hm2
      have hdiv_add : (((1 : R) + 1) / (1 - r) + ((1 : R) + 1) / (1 - r)) * (1 - r) = ofNatR 4 := by
        rw [right_distrib_r, OrderedField.div_mul_cancel _ _ h1r_ne]
        simp only [ofNatR, OrderedField.zero_add, OrderedField.add_assoc]
      have h16 : ofNatR (R := R) 4 * ofNatR 4 = ofNatR 16 := by
        rw [← ofNatR_mul]
      have hre : ofNatR 4 * (ofNatR k0.natAbs * ofNatR k0.natAbs) *
                 (((1 : R) + 1) / (1 - r) + ((1 : R) + 1) / (1 - r)) * (1 - r) =
                 (ofNatR 4 * ((((1 : R) + 1) / (1 - r) + ((1 : R) + 1) / (1 - r)) * (1 - r))) *
                 (ofNatR k0.natAbs * ofNatR k0.natAbs) := by ac_rfl
      rw [hre, hdiv_add, h16]
      exact OrderedField.le_refl _
    have hT2 : ((1 : R) + 1) * (((1 : R) / c0) * ((1 : R) / c0)) *
               sumFin (2 * M + 1) (fun i => powR r (site M i - k0).natAbs) * (1 - r) ≤
               ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0)) := by
      have hm1 := mul_le_mul_of_nonneg_left_r hS2
        (OrderedField.mul_nonneg (le_of_lt_r two_pos_r) (sq_nonneg_r ((1 : R) / c0)))
      have hm2 := mul_le_mul_of_nonneg_right_r hm1 (le_of_lt_r h1r)
      apply OrderedField.le_trans hm2
      have h4 : ((1 : R) + 1) * ((1 : R) + 1) = ofNatR 4 := by
        simp only [ofNatR, OrderedField.zero_add, OrderedField.left_distrib, mul_one_r, OrderedField.add_assoc]
      have hre : ((1 : R) + 1) * (((1 : R) / c0) * ((1 : R) / c0)) * (((1 : R) + 1) / (1 - r)) * (1 - r) =
                 (((1 : R) + 1) * ((((1 : R) + 1) / (1 - r)) * (1 - r))) * (((1 : R) / c0) * ((1 : R) / c0)) := by ac_rfl
      rw [hre, OrderedField.div_mul_cancel _ _ h1r_ne, h4]
      exact OrderedField.le_refl _
    exact add_le_add_r hT1 hT2
  have hcomb1 := OrderedField.le_trans hsum_u
    (mul_le_mul_of_nonneg_left_r hsum_comb
      (le_of_lt_r (div_pos_r OrderedField.zero_lt_one (mul_pos_r (hp_pos 0) (hp_pos 0)))))
  have hcomb2 := mul_le_mul_of_nonneg_left_r hcomb1 (le_of_lt_r (div_pos_r OrderedField.zero_lt_one hω_pos))
  apply OrderedField.le_trans hcomb2
  -- Show (1/ω) * ((1/(p0*p0)) * (X / (1-r))) = ((1/(ω*(p0*p0))) * X) / (1-r)
  have h1r := sub_pos_r.mpr hr1
  have h1r_ne := ne_of_gt_r h1r
  have hω_ne := ne_of_gt_r hω_pos
  have hp0sq_ne := ne_of_gt_r (mul_pos_r (hp_pos 0) (hp_pos 0))
  have hprod_ne := ne_of_gt_r (mul_pos_r hω_pos (mul_pos_r (hp_pos 0) (hp_pos 0)))
  have heq_final : ((1 : R) / ω) * (((1 : R) / (p 0 * p 0)) *
        ((ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
          ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0))) / (1 - r))) = C / (1 - r) := by
    dsimp [C]
    apply mul_left_cancel_r h1r_ne
    rw [OrderedField.mul_comm (1 - r) (_ / (1 - r)), OrderedField.div_mul_cancel _ _ h1r_ne]
    apply mul_left_cancel_r hprod_ne
    have hL : (ω * (p 0 * p 0)) * ((1 - r) * (((1 : R) / ω) * (((1 : R) / (p 0 * p 0)) *
              ((ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
                ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0))) / (1 - r))))) =
              (ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
               ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0))) := by
      calc (ω * (p 0 * p 0)) * ((1 - r) * (((1 : R) / ω) * (((1 : R) / (p 0 * p 0)) *
                ((ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
                  ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0))) / (1 - r)))))
          = (((1 : R) / ω) * ω) * (((1 : R) / (p 0 * p 0)) * (p 0 * p 0)) *
            (((ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
               ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0))) / (1 - r)) * (1 - r)) := by ac_rfl
        _ = (ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
             ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0))) := by
            rw [OrderedField.div_mul_cancel 1 _ hω_ne, OrderedField.div_mul_cancel 1 _ hp0sq_ne,
                OrderedField.div_mul_cancel _ _ h1r_ne, OrderedField.one_mul, OrderedField.one_mul]
    have hR : (ω * (p 0 * p 0)) * (((1 : R) / (ω * (p 0 * p 0))) *
              (ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
               ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0)))) =
              (ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
               ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0))) := by
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm (ω * (p 0 * p 0)),
          OrderedField.div_mul_cancel 1 _ hprod_ne, OrderedField.one_mul]
    rw [hL, hR]
  rw [heq_final]
  exact OrderedField.le_refl _

end MaximumPrincipleAndGreen

/-! ## Section 7: Final Assembly over Any Archimedean Ordered Field -/

section MainArchimedean

variable {R : Type} [ArchimedeanOrderedField R]

/-- Sufficiency Direction over any Archimedean ordered field `R`:
    If `0 < ω ≤ p j ≤ 1/2` for all `j : Int` and `p k0 < 1/2` for some `k0 : Int`,
    then `∃ B : R, ∀ n N : Nat, n ≤ N → ofNatR (Nat.sqrt n) * partialSum p n N ≤ B`. -/
theorem aperiodic_partialSum_bounded
    (p : Int → R)
    (hp_le : ∀ j : Int, p j ≤ (1 : R) / ((1 : R) + 1))
    (ω : R) (hω_pos : (0 : R) < ω) (hω_le : ∀ j : Int, ω ≤ p j)
    (k0 : Int) (hk0_lt : p k0 < (1 : R) / ((1 : R) + 1)) :
    ∃ B : R, ∀ n N : Nat, n ≤ N → ofNatR (Nat.sqrt n) * partialSum p n N ≤ B := by
  have hp_pos : ∀ j, (0 : R) < p j := fun j => lt_of_lt_of_le_r hω_pos (hω_le j)
  let c0 : R := ((1 : R) + 1) / p k0 - (((1 : R) + 1) + ((1 : R) + 1))
  let C : R := ((1 : R) / (ω * (p 0 * p 0))) *
               (ofNatR 16 * (ofNatR k0.natAbs * ofNatR k0.natAbs) +
                ofNatR 4 * (((1 : R) / c0) * ((1 : R) / c0)))
  have hC_nonneg : (0 : R) ≤ C := by
    dsimp [C]
    apply OrderedField.mul_nonneg
    · exact le_of_lt_r (div_pos_r OrderedField.zero_lt_one (mul_pos_r hω_pos (mul_pos_r (hp_pos 0) (hp_pos 0))))
    · have h1 := OrderedField.mul_nonneg (ofNatR_nonneg (R := R) 16) (sq_nonneg_r (ofNatR (R := R) k0.natAbs))
      have h2 := OrderedField.mul_nonneg (ofNatR_nonneg (R := R) 4) (sq_nonneg_r ((1 : R) / c0))
      have h3 := add_le_add_r h1 h2; rw [OrderedField.zero_add] at h3; exact h3
  let B : R := p 0 * (1 + ofNatR 12 * C)
  refine ⟨B, ?_⟩
  intro n N hnN
  cases n with
  | zero =>
    have h0 : Nat.sqrt 0 = 0 := by decide
    rw [h0, ofNatR, zero_mul_r]
    dsimp [B]
    apply OrderedField.mul_nonneg (le_of_lt_r (hp_pos 0))
    have h1 := OrderedField.mul_nonneg (ofNatR_nonneg (R := R) 12) hC_nonneg
    have h2 := add_le_add_r (le_of_lt_r (OrderedField.zero_lt_one (R := R))) h1
    rw [OrderedField.zero_add] at h2; exact h2
  | succ n' =>
    let n1 := n' + 1
    let s := Nat.sqrt n1
    have hs_pos : 1 ≤ s := by
      dsimp [s]
      by_cases h0 : Nat.sqrt n1 = 0
      · have hlt := Nat.lt_succ_sqrt n1
        rw [h0] at hlt
        omega
      · omega
    have hs_sq_le : s * s ≤ n1 := Nat.sqrt_le n1
    have hs_R_pos : (0 : R) < ofNatR s := ofNatR_pos (by omega)
    -- Choose M even, ≥ 2N+2, and ≥ |k0|
    let M := 2 * (N + 1 + k0.natAbs)
    have hMeven : M % 2 = 0 := by omega
    have hM_ge : 2 * N + 2 ≤ M := by omega
    have hk0_in : k0.natAbs ≤ M := by omega
    -- Step 1: partialSum p n1 N ≤ p 0 * innerPi (w - u_{1/n1}) delta0
    let w := resolvent p M 0 (delta0 M)
    let u_inv := resolvent p M ((1 : R) / ofNatR n1) (delta0 M)
    let y := vSub w u_inv
    have hw_spec : ∀ i, i < 2 * M + 1 → applyH p M w i = delta0 M i := by
      intro i hi
      have h := resolvent_spec p M hp_pos hp_le 0 (OrderedField.le_refl 0) (delta0 M) i hi
      rw [zero_mul_r, add_zero_r] at h; exact h
    have hy_spec : ∀ i, i < 2 * M + 1 → y i + ofNatR n1 * applyH p M y i = w i := by
      intro i hi
      have h1 := hw_spec i hi
      have h2 := resolvent_spec p M hp_pos hp_le ((1 : R) / ofNatR n1)
        (le_of_lt_r (div_pos_r OrderedField.zero_lt_one (ofNatR_pos (by omega)))) (delta0 M) i hi
      have hHy : applyH p M y i = applyH p M w i - applyH p M u_inv i := by
        change (w i - u_inv i) + applyP p M (vSub w u_inv) i = _
        rw [applyP_sub]; unfold applyH
        simp only [OrderedField.sub_eq_add_neg, neg_add_r]; ac_rfl
      have hdiffH : applyH p M w i - applyH p M u_inv i = ((1 : R) / ofNatR n1) * u_inv i := by
        rw [h1, ← h2]
        simp only [OrderedField.sub_eq_add_neg]
        let A := applyH p M u_inv i
        let D := ((1 : R) / ofNatR n1) * u_inv i
        change (A + D) + -A = D
        calc (A + D) + -A
            = (A + -A) + D := by ac_rfl
          _ = D := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      rw [hHy, hdiffH, ← OrderedField.mul_assoc, OrderedField.mul_comm (ofNatR n1),
          OrderedField.div_mul_cancel 1 _ (ne_of_gt_r (ofNatR_pos (by omega))), OrderedField.one_mul]
      unfold y vSub
      rw [OrderedField.sub_eq_add_neg, OrderedField.add_assoc, neg_add_cancel_r, add_zero_r]
    have hstep1 := step1_resolvent_bound p M n1 N hp_pos hp_le hnN hM_ge w y hw_spec hy_spec
    -- Step 2: define rational grid r_m = (2^m * s) / (2^m * s + 3) and a_m = epsOfR r_m
    let rSeq : Nat → R := fun m => ofNatR (2 ^ m * s) / ofNatR (2 ^ m * s + 3)
    let aSeq : Nat → R := fun m => epsOfR (rSeq m)
    have hr_pos : ∀ m, (0 : R) < rSeq m := fun m =>
      div_pos_r (ofNatR_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))) (ofNatR_pos (by omega))
    have hr_lt1 : ∀ m, rSeq m < 1 := by
      intro m; dsimp [rSeq]
      have hd : (0 : R) < ofNatR (2 ^ m * s + 3) := ofNatR_pos (by omega)
      apply lt_of_not_le_r; intro hle
      have h1 := mul_le_mul_of_nonneg_right_r hle (le_of_lt_r hd)
      rw [OrderedField.one_mul, OrderedField.div_mul_cancel _ _ (ne_of_gt_r hd)] at h1
      have hlt : ofNatR (R := R) (2 ^ m * s) < ofNatR (2 ^ m * s + 3) := by
        rw [ofNatR_add]
        have h3 : (0 : R) < ofNatR 3 := ofNatR_pos (by decide)
        have h := add_lt_add_left_r h3 (ofNatR (R := R) (2 ^ m * s))
        rw [add_zero_r] at h; exact h
      exact not_le_of_lt_r hlt h1
    have h1_sub_r : ∀ m, 1 - rSeq m = ofNatR 3 / ofNatR (2 ^ m * s + 3) := by
      intro m; dsimp [rSeq]
      have hd := ofNatR_pos (R := R) (n := 2 ^ m * s + 3) (by omega)
      have hd_ne := ne_of_gt_r hd
      apply mul_left_cancel_r hd_ne
      rw [OrderedField.mul_comm (ofNatR (2 ^ m * s + 3)) (ofNatR 3 / _), OrderedField.div_mul_cancel _ _ hd_ne,
          left_distrib_sub, mul_one_r, OrderedField.mul_comm (ofNatR (2 ^ m * s + 3)),
          OrderedField.div_mul_cancel _ _ hd_ne, ofNatR_add, OrderedField.sub_eq_add_neg,
          OrderedField.add_comm (ofNatR (2 ^ m * s)) (ofNatR 3), OrderedField.add_assoc,
          OrderedField.add_neg_cancel, add_zero_r]
    -- Exact formula: aSeq m = 9 / (2 * (2^m * s) * (2^m * s + 3))
    have ha_eq : ∀ m, aSeq m = ofNatR 9 / ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3)) := by
      intro m; dsimp [aSeq]; unfold epsOfR
      rw [h1_sub_r m]; dsimp [rSeq]
      have hd1 := ofNatR_pos (R := R) (n := 2 ^ m * s) (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
      have hd2 := ofNatR_pos (R := R) (n := 2 ^ m * s + 3) (by omega)
      have hdenR := ofNatR_pos (R := R) (n := 2 * (2 ^ m * s) * (2 ^ m * s + 3)) (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))) (by omega))
      have hdenL : (0 : R) < ((1 : R) + 1) * (ofNatR (2 ^ m * s) / ofNatR (2 ^ m * s + 3)) :=
        mul_pos_r two_pos_r (div_pos_r hd1 hd2)
      apply mul_left_cancel_r (ne_of_gt_r hdenL)
      rw [OrderedField.mul_comm _ (_ / _), OrderedField.div_mul_cancel _ _ (ne_of_gt_r hdenL)]
      apply mul_left_cancel_r (ne_of_gt_r hd2)
      apply mul_left_cancel_r (ne_of_gt_r hd2)
      have hL : ofNatR (R := R) (2 ^ m * s + 3) * (ofNatR (2 ^ m * s + 3) *
                ((ofNatR 3 / ofNatR (2 ^ m * s + 3)) * (ofNatR 3 / ofNatR (2 ^ m * s + 3)))) = ofNatR 9 := by
        calc ofNatR (2 ^ m * s + 3) * (ofNatR (2 ^ m * s + 3) *
                  ((ofNatR 3 / ofNatR (2 ^ m * s + 3)) * (ofNatR 3 / ofNatR (2 ^ m * s + 3))))
            = ((ofNatR 3 / ofNatR (2 ^ m * s + 3)) * ofNatR (2 ^ m * s + 3)) *
              ((ofNatR 3 / ofNatR (2 ^ m * s + 3)) * ofNatR (2 ^ m * s + 3)) := by ac_rfl
          _ = ofNatR 3 * ofNatR 3 := by rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hd2)]
          _ = ofNatR 9 := by rw [← ofNatR_mul]
      have h2eq : ((1 : R) + 1) = ofNatR 2 := by simp [ofNatR, OrderedField.zero_add]
      have hR : ofNatR (2 ^ m * s + 3) * (ofNatR (2 ^ m * s + 3) *
                ((((1 : R) + 1) * (ofNatR (2 ^ m * s) / ofNatR (2 ^ m * s + 3))) *
                 (ofNatR 9 / ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3))))) = ofNatR 9 := by
        have hmul_den : ofNatR (R := R) (2 * (2 ^ m * s) * (2 ^ m * s + 3)) =
                        ((1 : R) + 1) * ofNatR (2 ^ m * s) * ofNatR (2 ^ m * s + 3) := by
          rw [ofNatR_mul, ofNatR_mul, h2eq]
        calc ofNatR (2 ^ m * s + 3) * (ofNatR (2 ^ m * s + 3) *
                  ((((1 : R) + 1) * (ofNatR (2 ^ m * s) / ofNatR (2 ^ m * s + 3))) *
                   (ofNatR 9 / ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3)))))
            = (ofNatR 9 / ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3))) *
              (((1 : R) + 1) * ((ofNatR (2 ^ m * s) / ofNatR (2 ^ m * s + 3)) * ofNatR (2 ^ m * s + 3)) *
               ofNatR (2 ^ m * s + 3)) := by ac_rfl
          _ = (ofNatR 9 / ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3))) *
              ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3)) := by
              rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hd2), ← hmul_den]
          _ = ofNatR 9 := OrderedField.div_mul_cancel _ _ (ne_of_gt_r hdenR)
      rw [hL, hR]
    -- Check a0 ≥ 1 / n1: 9 / (2 * s * (s + 3)) ≥ 1 / n1 because 2 * s * (s + 3) ≤ 8 * s^2 ≤ 8 * n1 ≤ 9 * n1!
    have ha0_ge : (1 : R) / ofNatR n1 ≤ aSeq 0 := by
      rw [ha_eq 0]
      have hn1_pos : (0 : R) < ofNatR n1 := ofNatR_pos (by omega)
      have hd0_pos : (0 : R) < ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3)) :=
        ofNatR_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
      have hcross : ofNatR (R := R) (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3)) ≤ ofNatR 9 * ofNatR n1 := by
        rw [← ofNatR_mul]
        apply ofNatR_mono
        have h1 : 2 ^ 0 * s = s := by simp
        rw [h1]
        have h2 : s * (s + 3) ≤ 4 * (s * s) := by
          have : 3 * s ≤ 3 * (s * s) := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right s (by omega))
          have hexp : s * (s + 3) = s * s + 3 * s := by rw [Nat.mul_add, Nat.mul_comm s 3]
          omega
        have h3 : 2 * s * (s + 3) = 2 * (s * (s + 3)) := Nat.mul_assoc 2 s (s + 3)
        omega
      rw [div_le_iff_r hn1_pos]
      have hmul := mul_le_mul_of_nonneg_right_r hcross (le_of_lt_r (div_pos_r OrderedField.zero_lt_one hd0_pos))
      have hL : ofNatR (R := R) (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3)) *
                ((1 : R) / ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3))) = 1 := by
        rw [OrderedField.mul_comm, OrderedField.div_mul_cancel 1 _ (ne_of_gt_r hd0_pos)]
      have hR : (ofNatR (R := R) 9 * ofNatR n1) * ((1 : R) / ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3))) =
                (ofNatR 9 / ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3))) * ofNatR n1 := by
        apply mul_left_cancel_r (ne_of_gt_r hd0_pos)
        calc ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3)) *
             ((ofNatR 9 * ofNatR n1) * ((1 : R) / ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3))))
            = (((1 : R) / ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3))) *
               ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3))) * (ofNatR 9 * ofNatR n1) := by ac_rfl
          _ = ofNatR 9 * ofNatR n1 := by rw [OrderedField.div_mul_cancel 1 _ (ne_of_gt_r hd0_pos), OrderedField.one_mul]
          _ = ((ofNatR 9 / ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3))) *
               ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3))) * ofNatR n1 := by
              rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hd0_pos)]
          _ = ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3)) *
              ((ofNatR 9 / ofNatR (2 * (2 ^ 0 * s) * (2 ^ 0 * s + 3))) * ofNatR n1) := by ac_rfl
      rw [hL, hR] at hmul
      exact hmul
    -- Check aSeq is decreasing: aSeq (m+1) ≤ aSeq m
    have ha_dec : ∀ m, aSeq (m + 1) ≤ aSeq m := by
      intro m
      rw [ha_eq (m + 1), ha_eq m]
      have hd1 : (0 : R) < ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3)) :=
        ofNatR_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))) (by omega))
      have hd2 : (0 : R) < ofNatR (2 * (2 ^ (m + 1) * s) * (2 ^ (m + 1) * s + 3)) :=
        ofNatR_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))) (by omega))
      rw [div_le_iff_r hd2]
      have hre : (ofNatR (R := R) 9 / ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3))) *
                 ofNatR (2 * (2 ^ (m + 1) * s) * (2 ^ (m + 1) * s + 3)) =
                 (ofNatR 9 * ofNatR (2 * (2 ^ (m + 1) * s) * (2 ^ (m + 1) * s + 3))) /
                 ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3)) := by
        apply mul_left_cancel_r (ne_of_gt_r hd1)
        rw [OrderedField.mul_comm (ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3))) (_ / _),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r hd1)]
        calc _ = ((ofNatR (R := R) 9 / ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3))) *
                  ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3))) *
                 ofNatR (2 * (2 ^ (m + 1) * s) * (2 ^ (m + 1) * s + 3)) := by ac_rfl
          _ = ofNatR 9 * ofNatR (2 * (2 ^ (m + 1) * s) * (2 ^ (m + 1) * s + 3)) := by
              rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hd1)]
      rw [hre, le_div_iff_r hd1]
      apply mul_le_mul_of_nonneg_left_r _ (ofNatR_nonneg 9)
      apply ofNatR_mono
      have hp : 2 ^ m * s ≤ 2 ^ (m + 1) * s := by
        rw [Nat.pow_succ]; have : 2 ^ m ≤ 2 ^ m * 2 := by omega
        exact Nat.mul_le_mul_right s this
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) (by omega)
    -- Choose R_steps via Archimedean property so that aSeq R_steps * normPiSq w ≤ 1 / ofNatR s
    have hR_exists : ∃ R_steps : Nat, aSeq R_steps * normPiSq p M w ≤ (1 : R) / ofNatR s := by
      rcases ArchimedeanOrderedField.arch (ofNatR (R := R) 9 * normPiSq p M w) with ⟨K, hK⟩
      refine ⟨K, ?_⟩
      rw [ha_eq K]
      have hdK : (0 : R) < ofNatR (2 * (2 ^ K * s) * (2 ^ K * s + 3)) :=
        ofNatR_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))) (by omega))
      rw [le_div_iff_r hs_R_pos]
      have hre : (ofNatR (R := R) 9 / ofNatR (2 * (2 ^ K * s) * (2 ^ K * s + 3))) * normPiSq p M w * ofNatR s =
                 (ofNatR 9 * normPiSq p M w * ofNatR s) / ofNatR (2 * (2 ^ K * s) * (2 ^ K * s + 3)) := by
        apply mul_left_cancel_r (ne_of_gt_r hdK)
        rw [OrderedField.mul_comm (ofNatR (2 * (2 ^ K * s) * (2 ^ K * s + 3))) (_ / _),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r hdK)]
        calc ofNatR (2 * (2 ^ K * s) * (2 ^ K * s + 3)) *
             ((ofNatR 9 / ofNatR (2 * (2 ^ K * s) * (2 ^ K * s + 3))) * normPiSq p M w * ofNatR s)
            = ((ofNatR 9 / ofNatR (2 * (2 ^ K * s) * (2 ^ K * s + 3))) *
               ofNatR (2 * (2 ^ K * s) * (2 ^ K * s + 3))) * (normPiSq p M w * ofNatR s) := by ac_rfl
          _ = ofNatR 9 * normPiSq p M w * ofNatR s := by
              rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hdK)]; ac_rfl
      rw [hre, div_le_iff_r hdK, OrderedField.one_mul]
      have h1 := mul_le_mul_of_nonneg_right_r hK (le_of_lt_r hs_R_pos)
      apply OrderedField.le_trans h1
      rw [← ofNatR_mul]
      apply ofNatR_mono
      have hpowK : ∀ q : Nat, q ≤ 2 ^ q := by
        intro q; induction q with
        | zero => decide
        | succ q' ihq => rw [Nat.pow_succ]; have : 1 ≤ 2 ^ q' := Nat.pow_pos (by decide); omega
      have hle1 : K * s ≤ 2 ^ K * s := Nat.mul_le_mul_right s (hpowK K)
      have hle2 : 2 ^ K * s ≤ 2 * (2 ^ K * s) * (2 ^ K * s + 3) := by
        have h1 : 1 ≤ 2 * (2 ^ K * s + 3) := by omega
        have h2 : (2 ^ K * s) * 1 ≤ (2 ^ K * s) * (2 * (2 ^ K * s + 3)) := Nat.mul_le_mul_left (2 ^ K * s) h1
        have h3 : (2 ^ K * s) * (2 * (2 ^ K * s + 3)) = 2 * (2 ^ K * s) * (2 ^ K * s + 3) := by ac_rfl
        rw [Nat.mul_one, h3] at h2
        exact h2
      exact Nat.le_trans hle1 hle2
    rcases hR_exists with ⟨R_steps, hR_tail⟩
    -- Apply Step 2 telescoping bound!
    have hstep2 := step2_telescoping_bound p M n1 R_steps hp_pos hp_le (by omega) aSeq ha0_ge
      (fun m _ => ha_dec m) (le_of_lt_r (epsOfR_pos (hr_pos R_steps) (hr_lt1 R_steps)))
    -- Bound each term in sumFin R_steps:
    -- (aSeq m - aSeq (m+1)) * normPiSq (resolvent (aSeq (m+1)) delta0)
    -- ≤ aSeq m * (C / (1 - rSeq (m+1))) ≤ C * (6 / (2^m * s))!
    have hterm_le : ∀ m, m < R_steps →
        (aSeq m - aSeq (m + 1)) * normPiSq p M (resolvent p M (aSeq (m + 1)) (delta0 M)) ≤
        C * (ofNatR 6 / ofNatR (2 ^ m * s)) := by
      intro m _
      have hnorm := uTilde_norm_bound p M k0 ω hω_pos hω_le hp_le hk0_lt hk0_in hMeven
        (rSeq (m + 1)) (hr_pos (m + 1)) (hr_lt1 (m + 1))
      have hdiff_le : aSeq m - aSeq (m + 1) ≤ aSeq m := by
        rw [OrderedField.sub_eq_add_neg]
        have hpos := le_of_lt_r (epsOfR_pos (hr_pos (m + 1)) (hr_lt1 (m + 1)))
        have h1 := OrderedField.add_le_add_left (neg_le_neg_r hpos) (aSeq m)
        rw [neg_zero_r, add_zero_r] at h1; exact h1
      have h1 := mul_le_mul_of_nonneg_left_r hnorm (sub_nonneg_r.mpr (ha_dec m))
      have h2 := mul_le_mul_of_nonneg_right_r hdiff_le
        (div_nonneg_r hC_nonneg (sub_pos_r.mpr (hr_lt1 (m + 1))))
      apply OrderedField.le_trans (OrderedField.le_trans h1 h2)
      -- Show: aSeq m * (C / (1 - rSeq (m+1))) = C * (aSeq m / (1 - rSeq (m+1))) ≤ C * (6 / (2^m * s))
      have h1r := sub_pos_r.mpr (hr_lt1 (m + 1))
      have h1r_ne := ne_of_gt_r h1r
      have hre : aSeq m * (C / (1 - rSeq (m + 1))) = C * (aSeq m / (1 - rSeq (m + 1))) := by
        apply mul_left_cancel_r h1r_ne
        calc (1 - rSeq (m + 1)) * (aSeq m * (C / (1 - rSeq (m + 1))))
            = aSeq m * ((C / (1 - rSeq (m + 1))) * (1 - rSeq (m + 1))) := by ac_rfl
          _ = aSeq m * C := by rw [OrderedField.div_mul_cancel _ _ h1r_ne]
          _ = C * ((aSeq m / (1 - rSeq (m + 1))) * (1 - rSeq (m + 1))) := by
              rw [OrderedField.div_mul_cancel _ _ h1r_ne]; ac_rfl
          _ = (1 - rSeq (m + 1)) * (C * (aSeq m / (1 - rSeq (m + 1)))) := by ac_rfl
      rw [hre]
      apply mul_le_mul_of_nonneg_left_r _ hC_nonneg
      -- Bound aSeq m / (1 - rSeq (m+1)) ≤ 6 / (2^m * s)!
      rw [ha_eq m, h1_sub_r (m + 1)]
      have hA_pos : (0 : R) < ofNatR (2 ^ m * s) := ofNatR_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
      have hB_pos : (0 : R) < ofNatR (2 ^ m * s + 3) := ofNatR_pos (by omega)
      have hC_pos : (0 : R) < ofNatR (2 ^ (m + 1) * s + 3) := ofNatR_pos (by omega)
      have hD_pos : (0 : R) < ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3)) :=
        ofNatR_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))) (by omega))
      have h3_pos : (0 : R) < ofNatR 3 := ofNatR_pos (by decide)
      have hfrac_pos : (0 : R) < ofNatR 3 / ofNatR (2 ^ (m + 1) * s + 3) := div_pos_r h3_pos hC_pos
      rw [div_le_iff_r hfrac_pos, div_le_iff_r hD_pos]
      -- Goal: 9 ≤ (6 / (2^m * s)) * (3 / (2^{m+1}*s + 3)) * (2 * (2^m * s) * (2^m * s + 3))
      -- Multiply by (2^{m+1}*s + 3) > 0:
      -- LHS = 9 * (2^{m+1}*s + 3)
      -- RHS = 6 * 3 * 2 * (2^m * s + 3) = 36 * (2^m * s + 3) ≥ 18 * (2^m * s) + 27 = 9 * (2^{m+1}*s + 3)!!
      have hRHS_eq : (ofNatR (R := R) 6 / ofNatR (2 ^ m * s)) * (ofNatR 3 / ofNatR (2 ^ (m + 1) * s + 3)) *
                     ofNatR (2 * (2 ^ m * s) * (2 ^ m * s + 3)) =
                     ofNatR (36 * (2 ^ m * s + 3)) / ofNatR (2 ^ (m + 1) * s + 3) := by
        apply mul_left_cancel_r (ne_of_gt_r hC_pos)
        rw [OrderedField.mul_comm (ofNatR (2 ^ (m + 1) * s + 3)) (_ / _),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r hC_pos)]
        have hD_fac : ofNatR (R := R) (2 * (2 ^ m * s) * (2 ^ m * s + 3)) =
                      ofNatR 2 * ofNatR (2 ^ m * s) * ofNatR (2 ^ m * s + 3) := by
          rw [ofNatR_mul, ofNatR_mul]
        have h36 : ofNatR (R := R) 6 * ofNatR 3 * ofNatR 2 = ofNatR 36 := by
          rw [← ofNatR_mul, ← ofNatR_mul]
        rw [hD_fac, ofNatR_mul (36) (2 ^ m * s + 3), ← h36]
        calc ofNatR (2 ^ (m + 1) * s + 3) *
             ((ofNatR 6 / ofNatR (2 ^ m * s)) * (ofNatR 3 / ofNatR (2 ^ (m + 1) * s + 3)) *
              (ofNatR 2 * ofNatR (2 ^ m * s) * ofNatR (2 ^ m * s + 3)))
            = ((ofNatR 6 / ofNatR (2 ^ m * s)) * ofNatR (2 ^ m * s)) *
              ((ofNatR 3 / ofNatR (2 ^ (m + 1) * s + 3)) * ofNatR (2 ^ (m + 1) * s + 3)) *
              (ofNatR 2 * ofNatR (2 ^ m * s + 3)) := by ac_rfl
          _ = ofNatR 6 * ofNatR 3 * (ofNatR 2 * ofNatR (2 ^ m * s + 3)) := by
              rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hA_pos),
                  OrderedField.div_mul_cancel _ _ (ne_of_gt_r hC_pos)]
          _ = ofNatR 6 * ofNatR 3 * ofNatR 2 * ofNatR (2 ^ m * s + 3) := by ac_rfl
      rw [hRHS_eq, le_div_iff_r hC_pos, ← ofNatR_mul]
      apply ofNatR_mono
      have hpow2 : 2 ^ (m + 1) * s = 2 * (2 ^ m * s) := by
        rw [Nat.pow_succ]; rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      omega
    -- Sum hterm_le over m = 0 .. R_steps - 1:
    -- ∑_{m=0}^{R_steps-1} C * (6 / (2^m * s)) ≤ C * (12 / s)!
    have hsum_terms : sumFin R_steps (fun m => (aSeq m - aSeq (m + 1)) * normPiSq p M (resolvent p M (aSeq (m + 1)) (delta0 M))) ≤
                      C * (ofNatR 12 / ofNatR s) := by
      have h1 := sumFin_le hterm_le
      rw [sumFin_mul_left] at h1
      apply OrderedField.le_trans h1
      apply mul_le_mul_of_nonneg_left_r _ hC_nonneg
      -- Show: ∑_{m=0}^{R_steps-1} 6 / (2^m * s) ≤ 12 / s
      have h2 : sumFin R_steps (fun m => ofNatR (R := R) 6 / ofNatR (2 ^ m * s)) =
                (ofNatR 6 / ofNatR s) * sumFin R_steps (fun m => powR ((1 : R) / ((1 : R) + 1)) m) := by
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro m _
        have hpow_eq : ∀ q : Nat, powR ((1 : R) / ((1 : R) + 1)) q = (1 : R) / ofNatR (2 ^ q) := by
          intro q
          induction q with
          | zero =>
            simp only [powR, Nat.pow_zero, ofNatR, OrderedField.zero_add]
            exact (div_self_r 1 (ne_of_gt_r OrderedField.zero_lt_one)).symm
          | succ q' ihq =>
            rw [powR, ihq, Nat.pow_succ, ofNatR_mul]
            have h2q := ofNatR_pos (R := R) (n := 2 ^ q') (Nat.pow_pos (by decide))
            have h2eq : ofNatR (R := R) 2 = (1 : R) + 1 := by simp [ofNatR, OrderedField.zero_add]
            rw [h2eq]
            have hprod_pos := mul_pos_r h2q two_pos_r
            apply mul_left_cancel_r (ne_of_gt_r hprod_pos)
            rw [OrderedField.mul_comm (ofNatR (2 ^ q') * ((1 : R) + 1)) ((1 : R) / _),
                OrderedField.div_mul_cancel 1 _ (ne_of_gt_r hprod_pos)]
            calc (ofNatR (2 ^ q') * ((1 : R) + 1)) * (((1 : R) / ofNatR (2 ^ q')) * ((1 : R) / ((1 : R) + 1)))
                = (((1 : R) / ofNatR (2 ^ q')) * ofNatR (2 ^ q')) * (((1 : R) / ((1 : R) + 1)) * ((1 : R) + 1)) := by ac_rfl
              _ = 1 := by
                  rw [OrderedField.div_mul_cancel 1 _ (ne_of_gt_r h2q),
                      OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r), OrderedField.one_mul]
        rw [hpow_eq m, ofNatR_mul]
        have h2m := ofNatR_pos (R := R) (n := 2 ^ m) (Nat.pow_pos (by decide))
        have hprod := mul_pos_r h2m hs_R_pos
        apply mul_left_cancel_r (ne_of_gt_r hprod)
        rw [OrderedField.mul_comm (ofNatR (2 ^ m) * ofNatR s) (ofNatR 6 / _),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r hprod)]
        symm
        calc (ofNatR (2 ^ m) * ofNatR s) * ((ofNatR 6 / ofNatR s) * ((1 : R) / ofNatR (2 ^ m)))
            = ((ofNatR 6 / ofNatR s) * ofNatR s) * (((1 : R) / ofNatR (2 ^ m)) * ofNatR (2 ^ m)) := by ac_rfl
          _ = ofNatR 6 := by
              rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hs_R_pos),
                  OrderedField.div_mul_cancel 1 _ (ne_of_gt_r h2m), mul_one_r]
      rw [h2]
      have hhalf_lt1 : (1 : R) / ((1 : R) + 1) < 1 := by
        apply lt_of_not_le_r; intro hle
        have h1 := mul_le_mul_of_nonneg_right_r hle (le_of_lt_r two_pos_r)
        rw [OrderedField.one_mul, OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r)] at h1
        have h12 : (1 : R) < (1 : R) + 1 := by
          have h := add_lt_add_left_r (OrderedField.zero_lt_one (R := R)) (1 : R)
          rw [add_zero_r] at h; exact h
        exact not_le_of_lt_r h12 h1
      have hgeo := sumFin_powR_le (le_of_lt_r half_pos_r) hhalf_lt1 R_steps
      have h1sub_half : (1 : R) / (1 - (1 : R) / ((1 : R) + 1)) = (1 : R) + 1 := by
        have h1mh : 1 - (1 : R) / ((1 : R) + 1) = (1 : R) / ((1 : R) + 1) := by
          apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := R)))
          rw [left_distrib_sub, mul_one_r, OrderedField.mul_comm ((1 : R) + 1),
              OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r),
              OrderedField.sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero_r]
        rw [h1mh]
        apply mul_left_cancel_r (ne_of_gt_r (half_pos_r (R := R)))
        rw [OrderedField.mul_comm ((1 : R) / ((1 : R) + 1)) ((1 : R) / _),
            OrderedField.div_mul_cancel 1 _ (ne_of_gt_r half_pos_r),
            OrderedField.mul_comm, two_mul_half_r]
      rw [h1sub_half] at hgeo
      have hmul := mul_le_mul_of_nonneg_left_r hgeo (le_of_lt_r (div_pos_r (ofNatR_pos (n := 6) (by decide)) hs_R_pos))
      apply OrderedField.le_trans hmul
      have h12 : (ofNatR (R := R) 6 / ofNatR s) * ((1 : R) + 1) = ofNatR 12 / ofNatR s := by
        apply mul_left_cancel_r (ne_of_gt_r hs_R_pos)
        rw [OrderedField.mul_comm (ofNatR s) (ofNatR 12 / _),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r hs_R_pos),
            ← OrderedField.mul_assoc, OrderedField.mul_comm (ofNatR s),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r hs_R_pos)]
        have h2eq : ((1 : R) + 1) = ofNatR 2 := by simp [ofNatR, OrderedField.zero_add]
        rw [h2eq, ← ofNatR_mul]
      rw [h12]; exact OrderedField.le_refl _
    -- Combine Step 1, Step 2, hR_tail, and hsum_terms!
    have hcomb := OrderedField.le_trans hstep1
      (mul_le_mul_of_nonneg_left_r
        (OrderedField.le_trans hstep2 (add_le_add_r hR_tail hsum_terms))
        (le_of_lt_r (hp_pos 0)))
    -- Multiply by ofNatR s > 0!
    have hfinal := mul_le_mul_of_nonneg_left_r hcomb (le_of_lt_r hs_R_pos)
    apply OrderedField.le_trans hfinal
    have heq_B : ofNatR s * (p 0 * ((1 : R) / ofNatR s + C * (ofNatR 12 / ofNatR s))) = B := by
      dsimp [B]
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm (ofNatR s) (p 0), OrderedField.mul_assoc]
      congr 1
      rw [OrderedField.left_distrib,
          OrderedField.mul_comm (ofNatR s) ((1 : R) / ofNatR s),
          OrderedField.div_mul_cancel 1 _ (ne_of_gt_r hs_R_pos)]
      congr 1
      calc ofNatR s * (C * (ofNatR 12 / ofNatR s))
          = ((ofNatR 12 / ofNatR s) * ofNatR s) * C := by ac_rfl
        _ = ofNatR 12 * C := by rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hs_R_pos)]
    rw [heq_B]
    exact OrderedField.le_refl B

/-- Complete Equivalence for Question 5 over any Archimedean ordered field `R`:
    Under Condition (ii) (`∃ ω > 0, ∀ j, ω ≤ p j`) and `p j ≤ 1/2`,
    Stenlund's Condition (iii) holds if and only if `∃ k : Int, p k < 1/2` (aperiodicity). -/
theorem question5_equivalence_arch
    (p : Int → R)
    (hp_le : ∀ j : Int, p j ≤ (1 : R) / ((1 : R) + 1))
    (hp_omega : ∃ ω : R, (0 : R) < ω ∧ ∀ j : Int, ω ≤ p j) :
    (∃ B : R, ∀ n N : Nat, n ≤ N → ofNatR (Nat.sqrt n) * partialSum p n N ≤ B) ↔
    (∃ k : Int, p k < (1 : R) / ((1 : R) + 1)) := by
  constructor
  · rintro ⟨B, hB⟩
    -- Proof by contradiction: if ∀ j, ¬(p j < 1/2), then ∀ j, p j = 1/2!
    by_cases hex : ∃ k : Int, p k < (1 : R) / ((1 : R) + 1)
    · exact hex
    · have hp_half : ∀ j : Int, p j = (1 : R) / ((1 : R) + 1) := by
        intro j
        have hnotlt : ¬(p j < (1 : R) / ((1 : R) + 1)) := fun h => hex ⟨j, h⟩
        have hge : (1 : R) / ((1 : R) + 1) ≤ p j := by
          by_cases h : (1 : R) / ((1 : R) + 1) ≤ p j
          · exact h
          · exact False.elim (hnotlt (lt_of_not_le_r h))
        exact OrderedField.le_antisymm (hp_le j) hge
      rcases periodic_partialSum_unbounded p hp_half B with ⟨N, h1N, hgt⟩
      have hle := hB 1 N h1N
      have hsq1 : Nat.sqrt 1 = 1 := by decide
      rw [hsq1, ofNatR, ofNatR, OrderedField.zero_add, OrderedField.one_mul] at hle
      exact False.elim (not_le_of_lt_r hgt hle)
  · rintro ⟨k0, hk0⟩
    rcases hp_omega with ⟨ω, hω_pos, hω_le⟩
    exact aperiodic_partialSum_bounded p hp_le ω hω_pos hω_le k0 hk0

end MainArchimedean

/-! ## Section 8: Concrete Cauchy Reals `Real`, `Real.sqrt`, and Exact Resolution of Question 5 -/

section CauchyReals

open Classical

noncomputable def absQ (q : Q) : Q := if (0 : Q) ≤ q then q else -q

private theorem absQ_nonneg (q : Q) : (0 : Q) ≤ absQ q := by
  unfold absQ
  split
  · assumption
  · rename_i h
    exact neg_nonneg_of_nonpos (le_of_lt_r (lt_of_not_le_r h))

private theorem absQ_neg (q : Q) : absQ (-q) = absQ q := by
  unfold absQ
  by_cases h0 : q = 0
  · subst h0; simp [neg_zero_r]
  · by_cases h : (0 : Q) ≤ q
    · have hpos : (0 : Q) < q := lt_of_not_le_r (fun hle => h0 (OrderedField.le_antisymm hle h))
      have hneg : ¬((0 : Q) ≤ -q) := by
        intro hle
        have h1 := neg_le_neg_r hle
        rw [neg_neg_r, neg_zero_r] at h1
        exact not_le_of_lt_r hpos h1
      simp [h, hneg, neg_neg_r]
    · have hneg : q < 0 := lt_of_not_le_r h
      have hpos : (0 : Q) ≤ -q := le_of_lt_r (neg_pos_of_neg hneg)
      simp [h, hpos]

private theorem le_absQ (q : Q) : q ≤ absQ q := by
  unfold absQ
  split
  · exact OrderedField.le_refl q
  · rename_i h
    have hlt := lt_of_not_le_r h
    exact OrderedField.le_trans (le_of_lt_r hlt) (le_of_lt_r (neg_pos_of_neg hlt))

private theorem neg_le_absQ (q : Q) : -q ≤ absQ q := by
  rw [← absQ_neg]; exact le_absQ (-q)

private theorem absQ_le_iff {q b : Q} : absQ q ≤ b ↔ -b ≤ q ∧ q ≤ b := by
  constructor
  · intro h
    refine ⟨?_, OrderedField.le_trans (le_absQ q) h⟩
    have h1 := neg_le_neg_r (OrderedField.le_trans (neg_le_absQ q) h)
    rw [neg_neg_r] at h1; exact h1
  · rintro ⟨h1, h2⟩
    unfold absQ
    split
    · exact h2
    · have h3 := neg_le_neg_r h1
      rw [neg_neg_r] at h3; exact h3

private theorem absQ_lt_iff {q b : Q} : absQ q < b ↔ -b < q ∧ q < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt_r (le_absQ q) h⟩
    have h1 := lt_of_le_of_lt_r (neg_le_absQ q) h
    have h2 := sub_pos_r.mpr h1
    rw [OrderedField.sub_eq_add_neg, neg_neg_r, OrderedField.add_comm] at h2
    have h3 : q - (-b) = q + b := by rw [OrderedField.sub_eq_add_neg, neg_neg_r]
    rw [← h3, sub_pos_r] at h2; exact h2
  · rintro ⟨h1, h2⟩
    unfold absQ
    split
    · exact h2
    · have h3 := sub_pos_r.mpr h1
      have h4 : b - (-q) = q - (-b) := by
        simp only [OrderedField.sub_eq_add_neg, neg_neg_r]; ac_rfl
      rw [← h4, sub_pos_r] at h3; exact h3

private theorem absQ_triangle (a b : Q) : absQ (a + b) ≤ absQ a + absQ b := by
  rw [absQ_le_iff]
  refine ⟨?_, add_le_add_r (le_absQ a) (le_absQ b)⟩
  rw [neg_add_r]
  have ha : -absQ a ≤ a := by have h := neg_le_neg_r (neg_le_absQ a); rw [neg_neg_r] at h; exact h
  have hb : -absQ b ≤ b := by have h := neg_le_neg_r (neg_le_absQ b); rw [neg_neg_r] at h; exact h
  exact add_le_add_r ha hb

private theorem absQ_mul (a b : Q) : absQ (a * b) = absQ a * absQ b := by
  unfold absQ
  by_cases ha : (0 : Q) ≤ a <;> by_cases hb : (0 : Q) ≤ b
  · have hab := OrderedField.mul_nonneg ha hb
    simp [ha, hb, hab]
  · have hbn : (0 : Q) ≤ -b := neg_nonneg_of_nonpos (le_of_lt_r (lt_of_not_le_r hb))
    have hab : a * b ≤ 0 := by
      have h := OrderedField.mul_nonneg ha hbn
      rw [mul_neg_r] at h
      have h2 := neg_le_neg_r h; rw [neg_neg_r, neg_zero_r] at h2; exact h2
    by_cases hab0 : a * b = 0
    · simp only [ha, hb, hab0, ↓reduceIte, OrderedField.le_refl, mul_neg_r, neg_zero_r]
    · have hnot : ¬((0 : Q) ≤ a * b) := fun h => hab0 (OrderedField.le_antisymm hab h)
      simp [ha, hb, hnot, mul_neg_r]
  · have han : (0 : Q) ≤ -a := neg_nonneg_of_nonpos (le_of_lt_r (lt_of_not_le_r ha))
    have hab : a * b ≤ 0 := by
      have h := OrderedField.mul_nonneg han hb
      rw [neg_mul_r] at h
      have h2 := neg_le_neg_r h; rw [neg_neg_r, neg_zero_r] at h2; exact h2
    by_cases hab0 : a * b = 0
    · simp only [ha, hb, hab0, ↓reduceIte, OrderedField.le_refl, neg_mul_r, neg_zero_r]
    · have hnot : ¬((0 : Q) ≤ a * b) := fun h => hab0 (OrderedField.le_antisymm hab h)
      simp [ha, hb, hnot, neg_mul_r]
  · have han : (0 : Q) ≤ -a := neg_nonneg_of_nonpos (le_of_lt_r (lt_of_not_le_r ha))
    have hbn : (0 : Q) ≤ -b := neg_nonneg_of_nonpos (le_of_lt_r (lt_of_not_le_r hb))
    have hab : (0 : Q) ≤ a * b := by
      rw [← neg_mul_neg_r]; exact OrderedField.mul_nonneg han hbn
    simp [ha, hb, hab, neg_mul_neg_r]

private theorem absQ_zero : absQ (0 : Q) = 0 := by
  unfold absQ; simp [OrderedField.le_refl]

private theorem absQ_sub_comm (a b : Q) : absQ (a - b) = absQ (b - a) := by
  rw [← absQ_neg (a - b)]
  congr 1
  simp only [OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]; ac_rfl

private theorem half_pos_q {ε : Q} (h : (0 : Q) < ε) : (0 : Q) < ε / ((1 : Q) + 1) :=
  div_pos_r h two_pos_r

private theorem half_add_half_q (ε : Q) : ε / ((1 : Q) + 1) + ε / ((1 : Q) + 1) = ε := by
  apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := Q)))
  rw [OrderedField.left_distrib,
      OrderedField.mul_comm ((1 : Q) + 1), OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
      right_distrib_r, OrderedField.one_mul]

/-- Cauchy sequences of rationals `Q`. -/
structure CauchySeq where
  seq : Nat → Q
  cauchy : ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → absQ (seq m - seq n) < ε

def CauchySeq.equiv (a b : CauchySeq) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absQ (a.seq n - b.seq n) < ε

theorem CauchySeq.equiv_refl (a : CauchySeq) : CauchySeq.equiv a a := by
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  rw [sub_self_r, absQ_zero]; exact hε

theorem CauchySeq.equiv_symm {a b : CauchySeq} (h : CauchySeq.equiv a b) : CauchySeq.equiv b a := by
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [absQ_sub_comm]; exact hN n hn

theorem CauchySeq.equiv_trans {a b c : CauchySeq} (h1 : CauchySeq.equiv a b) (h2 : CauchySeq.equiv b c) :
    CauchySeq.equiv a c := by
  intro ε hε
  rcases h1 (ε / ((1 : Q) + 1)) (half_pos_q hε) with ⟨N1, hN1⟩
  rcases h2 (ε / ((1 : Q) + 1)) (half_pos_q hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1n := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2n := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have htri : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    simp only [OrderedField.sub_eq_add_neg]
    calc a.seq n + -c.seq n
        = (-b.seq n + b.seq n) + (a.seq n + -c.seq n) := by rw [neg_add_cancel_r, OrderedField.zero_add]
      _ = (a.seq n + -b.seq n) + (b.seq n + -c.seq n) := by ac_rfl
  rw [htri]
  have hle := absQ_triangle (a.seq n - b.seq n) (b.seq n - c.seq n)
  have hlt := add_lt_add_r h1n h2n
  rw [half_add_half_q] at hlt
  exact lt_of_le_of_lt_r hle hlt

instance cauchySetoid : Setoid CauchySeq where
  r := CauchySeq.equiv
  iseqv := ⟨CauchySeq.equiv_refl, CauchySeq.equiv_symm, CauchySeq.equiv_trans⟩

/-- Concrete Cauchy real numbers constructed from `Q` with zero custom axioms. -/
def Real : Type := Quotient cauchySetoid

def CauchySeq.const (q : Q) : CauchySeq where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [sub_self_r, absQ_zero]; exact hε⟩

def Real.ofQ (q : Q) : Real := Quotient.mk cauchySetoid (CauchySeq.const q)

-- Every Cauchy sequence is bounded!
private theorem cauchy_bounded (a : CauchySeq) : ∃ B : Q, (0 : Q) < B ∧ ∀ n : Nat, absQ (a.seq n) ≤ B := by
  rcases a.cauchy 1 OrderedField.zero_lt_one with ⟨N, hN⟩
  have hfin : ∀ K : Nat, ∃ M : Q, (0 : Q) < M ∧ ∀ n : Nat, n < K → absQ (a.seq n) ≤ M := by
    intro K
    induction K with
    | zero => exact ⟨1, OrderedField.zero_lt_one, fun _ h => by omega⟩
    | succ k ih =>
      rcases ih with ⟨M, hM, hkle⟩
      refine ⟨M + absQ (a.seq k), lt_of_lt_of_le_r hM (by
        have h := OrderedField.add_le_add_left (absQ_nonneg (a.seq k)) M; rw [add_zero_r] at h; exact h), ?_⟩
      intro n hn
      by_cases hnk : n < k
      · exact OrderedField.le_trans (hkle n hnk) (by
          have h := OrderedField.add_le_add_left (absQ_nonneg (a.seq k)) M; rw [add_zero_r] at h; exact h)
      · have heq : n = k := by omega
        subst heq
        have h := add_le_add_right_r (le_of_lt_r hM) (absQ (a.seq n))
        rw [OrderedField.zero_add] at h; exact h
  rcases hfin (N + 1) with ⟨M, hM, hMle⟩
  refine ⟨M + 1, lt_trans_r hM (by
    have h := add_lt_add_left_r (OrderedField.zero_lt_one (R := Q)) M; rw [add_zero_r] at h; exact h), ?_⟩
  intro n
  by_cases hn : n < N + 1
  · exact OrderedField.le_trans (hMle n hn) (by
      have h := OrderedField.add_le_add_left (le_of_lt_r (OrderedField.zero_lt_one (R := Q))) M
      rw [add_zero_r] at h; exact h)
  · have hge : N ≤ n := by omega
    have hdiff := le_of_lt_r (hN n N hge (Nat.le_refl N))
    have htri : a.seq n = a.seq N + (a.seq n - a.seq N) := by
      rw [OrderedField.sub_eq_add_neg, OrderedField.add_comm (a.seq n), ← OrderedField.add_assoc,
          OrderedField.add_neg_cancel, OrderedField.zero_add]
    rw [htri]
    exact OrderedField.le_trans (absQ_triangle _ _) (add_le_add_r (hMle N (by omega)) hdiff)

-- Operations on CauchySeq
def CauchySeq.add (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n + b.seq n
  cauchy := by
    intro ε hε
    rcases a.cauchy (ε / ((1 : Q) + 1)) (half_pos_q hε) with ⟨N1, hN1⟩
    rcases b.cauchy (ε / ((1 : Q) + 1)) (half_pos_q hε) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add_r]; ac_rfl
    rw [heq]
    have hlt := add_lt_add_r h1 h2
    rw [half_add_half_q] at hlt
    exact lt_of_le_of_lt_r (absQ_triangle _ _) hlt

def CauchySeq.neg (a : CauchySeq) : CauchySeq where
  seq := fun n => -(a.seq n)
  cauchy := by
    intro ε hε
    rcases a.cauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -(a.seq m) - -(a.seq n) = -(a.seq m - a.seq n) := by
      simp only [OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]
    rw [heq, absQ_neg]
    exact hN m n hm hn

def CauchySeq.mul (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n * b.seq n
  cauchy := by
    intro ε hε
    rcases cauchy_bounded a with ⟨Ba, hBa, hBa_le⟩
    rcases cauchy_bounded b with ⟨Bb, hBb, hBb_le⟩
    have hε1 : (0 : Q) < (ε / ((1 : Q) + 1)) / Bb := div_pos_r (half_pos_q hε) hBb
    have hε2 : (0 : Q) < (ε / ((1 : Q) + 1)) / Ba := div_pos_r (half_pos_q hε) hBa
    rcases a.cauchy _ hε1 with ⟨N1, hN1⟩
    rcases b.cauchy _ hε2 with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
               (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [right_distrib_sub, left_distrib_sub]
      simp only [OrderedField.sub_eq_add_neg]
      let A := a.seq m * b.seq m
      let B := a.seq n * b.seq m
      let C := a.seq n * b.seq n
      change A + -C = (A + -B) + (B + -C)
      calc A + -C
          = (B + -B) + (A + -C) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
        _ = (A + -B) + (B + -C) := by ac_rfl
    rw [heq]
    have ht1 : absQ ((a.seq m - a.seq n) * b.seq m) < ε / ((1 : Q) + 1) := by
      rw [absQ_mul]
      have hle := mul_le_mul_of_nonneg_left_r (hBb_le m) (absQ_nonneg (a.seq m - a.seq n))
      have hlt := mul_lt_mul_of_pos_right_r h1 hBb
      rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hBb)] at hlt
      exact lt_of_le_of_lt_r hle hlt
    have ht2 : absQ (a.seq n * (b.seq m - b.seq n)) < ε / ((1 : Q) + 1) := by
      rw [absQ_mul]
      have hle := mul_le_mul_of_nonneg_right_r (hBa_le n) (absQ_nonneg (b.seq m - b.seq n))
      have hlt := mul_lt_mul_of_pos_left_r h2 hBa
      rw [OrderedField.mul_comm Ba (ε / ((1 : Q) + 1) / Ba), OrderedField.div_mul_cancel _ _ (ne_of_gt_r hBa)] at hlt
      exact lt_of_le_of_lt_r hle hlt
    have hlt := add_lt_add_r ht1 ht2
    rw [half_add_half_q] at hlt
    exact lt_of_le_of_lt_r (absQ_triangle _ _) hlt

-- Nonzero Cauchy sequence is eventually bounded away from 0
private theorem cauchy_away_from_zero {a : CauchySeq} (hne : ¬CauchySeq.equiv a (CauchySeq.const 0)) :
    ∃ δ : Q, (0 : Q) < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ absQ (a.seq n) := by
  -- From ¬equiv a 0: ∃ ε > 0, ∀ N, ∃ n ≥ N, ε ≤ |a_n|
  have hex : ∃ ε : Q, (0 : Q) < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ absQ (a.seq n) := by
    apply Classical.byContradiction; intro h
    apply hne
    intro ε hε
    apply Classical.byContradiction; intro hN
    apply h
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro hn
    apply hN
    refine ⟨N, fun n hNn => ?_⟩
    have h1 : ¬(ε ≤ absQ (a.seq n)) := fun hle => hn ⟨n, hNn, hle⟩
    change absQ (a.seq n - 0) < ε
    rw [sub_zero_r]
    exact lt_of_not_le_r h1
  rcases hex with ⟨ε, hε, hinf⟩
  let δ := ε / ((1 : Q) + 1)
  have hδ : (0 : Q) < δ := half_pos_q hε
  rcases a.cauchy δ hδ with ⟨N, hN⟩
  rcases hinf N with ⟨m, hNm, hm_ge⟩
  refine ⟨δ, hδ, N, fun n hNn => ?_⟩
  have hdiff := le_of_lt_r (hN m n hNm hNn)
  have htri : a.seq m = a.seq n + (a.seq m - a.seq n) := by
    rw [OrderedField.sub_eq_add_neg, OrderedField.add_comm (a.seq m), ← OrderedField.add_assoc,
        OrderedField.add_neg_cancel, OrderedField.zero_add]
  have h1 : ε ≤ absQ (a.seq n) + δ := by
    have ha : absQ (a.seq m) = absQ (a.seq n + (a.seq m - a.seq n)) := by rw [← htri]
    exact OrderedField.le_trans hm_ge (ha ▸ OrderedField.le_trans (absQ_triangle _ _) (OrderedField.add_le_add_left hdiff _))
  have h2 := add_le_add_right_r h1 (-δ)
  rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero_r] at h2
  have h3 : ε + -δ = δ := by
    have h := half_add_half_q ε
    dsimp [δ]
    calc ε + -(ε / ((1 : Q) + 1))
        = (ε / ((1 : Q) + 1) + ε / ((1 : Q) + 1)) + -(ε / ((1 : Q) + 1)) := by rw [h]
      _ = ε / ((1 : Q) + 1) := by rw [OrderedField.add_assoc, OrderedField.add_neg_cancel, add_zero_r]
  rw [h3] at h2
  exact h2

noncomputable def CauchySeq.inv (a : CauchySeq) : CauchySeq :=
  if h : CauchySeq.equiv a (CauchySeq.const 0) then CauchySeq.const 0
  else
    let haway := cauchy_away_from_zero h
    let δ := Classical.choose haway
    let hδ_spec := Classical.choose_spec haway
    let N0 := Classical.choose hδ_spec.2
    { seq := fun n => if n < N0 then 0 else (1 : Q) / a.seq n
      cauchy := by
        intro ε hε
        have hδ : (0 : Q) < δ := hδ_spec.1
        have hN0 : ∀ n, N0 ≤ n → δ ≤ absQ (a.seq n) := Classical.choose_spec hδ_spec.2
        rcases a.cauchy (ε * (δ * δ)) (mul_pos_r hε (mul_pos_r hδ hδ)) with ⟨N1, hN1⟩
        refine ⟨Nat.max N0 N1, fun m n hm hn => ?_⟩
        have hm0 : ¬(m < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hm; omega
        have hn0 : ¬(n < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hn; omega
        simp only [hm0, hn0, ↓reduceIte]
        have ham : δ ≤ absQ (a.seq m) := hN0 m (by omega)
        have han : δ ≤ absQ (a.seq n) := hN0 n (by omega)
        have ham_pos : (0 : Q) < absQ (a.seq m) := lt_of_lt_of_le_r hδ ham
        have han_pos : (0 : Q) < absQ (a.seq n) := lt_of_lt_of_le_r hδ han
        have ham_ne : a.seq m ≠ 0 := fun h0 => by rw [h0, absQ_zero] at ham_pos; exact lt_irrefl_r 0 ham_pos
        have han_ne : a.seq n ≠ 0 := fun h0 => by rw [h0, absQ_zero] at han_pos; exact lt_irrefl_r 0 han_pos
        have hdiff_eq : (1 : Q) / a.seq m - (1 : Q) / a.seq n = (a.seq n - a.seq m) / (a.seq m * a.seq n) := by
          have hprod_ne : a.seq m * a.seq n ≠ 0 := by
            intro h0
            have h1 := congrArg (fun x => ((1 : Q) / a.seq m) * x) h0
            rw [← OrderedField.mul_assoc, OrderedField.div_mul_cancel 1 _ ham_ne,
                OrderedField.one_mul, mul_zero_r] at h1
            exact han_ne h1
          apply mul_left_cancel_r hprod_ne
          rw [OrderedField.mul_comm (a.seq m * a.seq n) (_ / _),
              OrderedField.div_mul_cancel _ _ hprod_ne, left_distrib_sub]
          have e1 : (a.seq m * a.seq n) * ((1 : Q) / a.seq m) = a.seq n := by
            calc (a.seq m * a.seq n) * ((1 : Q) / a.seq m)
                = (((1 : Q) / a.seq m) * a.seq m) * a.seq n := by ac_rfl
              _ = a.seq n := by rw [OrderedField.div_mul_cancel 1 _ ham_ne, OrderedField.one_mul]
          have e2 : (a.seq m * a.seq n) * ((1 : Q) / a.seq n) = a.seq m := by
            calc (a.seq m * a.seq n) * ((1 : Q) / a.seq n)
                = (((1 : Q) / a.seq n) * a.seq n) * a.seq m := by ac_rfl
              _ = a.seq m := by rw [OrderedField.div_mul_cancel 1 _ han_ne, OrderedField.one_mul]
          rw [e1, e2]
        rw [hdiff_eq]
        have habs_div : absQ ((a.seq n - a.seq m) / (a.seq m * a.seq n)) * (absQ (a.seq m) * absQ (a.seq n)) =
                        absQ (a.seq n - a.seq m) := by
          rw [← absQ_mul (a.seq m) (a.seq n), ← absQ_mul]
          have hprod_ne : a.seq m * a.seq n ≠ 0 := by
            intro h0; have h1 := congrArg (fun x => ((1 : Q) / a.seq m) * x) h0
            rw [← OrderedField.mul_assoc, OrderedField.div_mul_cancel 1 _ ham_ne, OrderedField.one_mul, mul_zero_r] at h1
            exact han_ne h1
          rw [OrderedField.div_mul_cancel _ _ hprod_ne]
        have hlt_num := hN1 n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)
        have hprod_ge : δ * δ ≤ absQ (a.seq m) * absQ (a.seq n) :=
          OrderedField.le_trans (mul_le_mul_of_nonneg_left_r han (le_of_lt_r hδ))
                                (mul_le_mul_of_nonneg_right_r ham (le_of_lt_r han_pos))
        have hprod_pos : (0 : Q) < absQ (a.seq m) * absQ (a.seq n) := mul_pos_r ham_pos han_pos
        apply lt_of_not_le_r; intro hle
        have h1 := mul_le_mul_of_nonneg_right_r hle (le_of_lt_r hprod_pos)
        rw [habs_div] at h1
        have h2 := mul_le_mul_of_nonneg_left_r hprod_ge (le_of_lt_r hε)
        exact not_le_of_lt_r hlt_num (OrderedField.le_trans h2 h1) }

def CauchySeq.le (a b : CauchySeq) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

-- Compatibility lemmas for Quotient lifting
private theorem cauchy_add_compat {a1 a2 b1 b2 : CauchySeq}
    (ha : CauchySeq.equiv a1 a2) (hb : CauchySeq.equiv b1 b2) :
    CauchySeq.equiv (CauchySeq.add a1 b1) (CauchySeq.add a2 b2) := by
  intro ε hε
  rcases ha (ε / ((1 : Q) + 1)) (half_pos_q hε) with ⟨N1, hN1⟩
  rcases hb (ε / ((1 : Q) + 1)) (half_pos_q hε) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change absQ ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) < ε
  have heq : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) = (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
    simp only [OrderedField.sub_eq_add_neg, neg_add_r]; ac_rfl
  rw [heq]
  have hlt := add_lt_add_r h1 h2; rw [half_add_half_q] at hlt
  exact lt_of_le_of_lt_r (absQ_triangle _ _) hlt

private theorem cauchy_neg_compat {a1 a2 : CauchySeq} (ha : CauchySeq.equiv a1 a2) :
    CauchySeq.equiv (CauchySeq.neg a1) (CauchySeq.neg a2) := by
  intro ε hε
  rcases ha ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  change absQ (-(a1.seq n) - -(a2.seq n)) < ε
  have heq : -(a1.seq n) - -(a2.seq n) = -(a1.seq n - a2.seq n) := by
    simp only [OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]
  rw [heq, absQ_neg]; exact hN n hn

private theorem cauchy_mul_compat {a1 a2 b1 b2 : CauchySeq}
    (ha : CauchySeq.equiv a1 a2) (hb : CauchySeq.equiv b1 b2) :
    CauchySeq.equiv (CauchySeq.mul a1 b1) (CauchySeq.mul a2 b2) := by
  intro ε hε
  rcases cauchy_bounded a2 with ⟨Ba, hBa, hBa_le⟩
  rcases cauchy_bounded b1 with ⟨Bb, hBb, hBb_le⟩
  rcases ha ((ε / ((1 : Q) + 1)) / Bb) (div_pos_r (half_pos_q hε) hBb) with ⟨N1, hN1⟩
  rcases hb ((ε / ((1 : Q) + 1)) / Ba) (div_pos_r (half_pos_q hε) hBa) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change absQ (a1.seq n * b1.seq n - a2.seq n * b2.seq n) < ε
  have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
             (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by
    rw [right_distrib_sub, left_distrib_sub]; simp only [OrderedField.sub_eq_add_neg]
    let A := a1.seq n * b1.seq n; let B := a2.seq n * b1.seq n; let C := a2.seq n * b2.seq n
    change A + -C = (A + -B) + (B + -C)
    calc A + -C = (B + -B) + (A + -C) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      _ = (A + -B) + (B + -C) := by ac_rfl
  rw [heq]
  have ht1 : absQ ((a1.seq n - a2.seq n) * b1.seq n) < ε / ((1 : Q) + 1) := by
    rw [absQ_mul]
    have hle := mul_le_mul_of_nonneg_left_r (hBb_le n) (absQ_nonneg (a1.seq n - a2.seq n))
    have hlt := mul_lt_mul_of_pos_right_r h1 hBb
    rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hBb)] at hlt
    exact lt_of_le_of_lt_r hle hlt
  have ht2 : absQ (a2.seq n * (b1.seq n - b2.seq n)) < ε / ((1 : Q) + 1) := by
    rw [absQ_mul]
    have hle := mul_le_mul_of_nonneg_right_r (hBa_le n) (absQ_nonneg (b1.seq n - b2.seq n))
    have hlt := mul_lt_mul_of_pos_left_r h2 hBa
    rw [OrderedField.mul_comm Ba (ε / ((1 : Q) + 1) / Ba), OrderedField.div_mul_cancel _ _ (ne_of_gt_r hBa)] at hlt
    exact lt_of_le_of_lt_r hle hlt
  have hlt := add_lt_add_r ht1 ht2; rw [half_add_half_q] at hlt
  exact lt_of_le_of_lt_r (absQ_triangle _ _) hlt

private theorem cauchy_inv_mul_cancel {a : CauchySeq} (hne : ¬CauchySeq.equiv a (CauchySeq.const 0)) :
    CauchySeq.equiv (CauchySeq.mul (CauchySeq.inv a) a) (CauchySeq.const 1) := by
  intro ε hε
  unfold CauchySeq.inv
  simp only [hne, ↓reduceDIte]
  let haway := cauchy_away_from_zero hne
  let δ := Classical.choose haway
  let hδ_spec := Classical.choose_spec haway
  let N0 := Classical.choose hδ_spec.2
  have hN0 : ∀ n, N0 ≤ n → δ ≤ absQ (a.seq n) := Classical.choose_spec hδ_spec.2
  refine ⟨N0, fun n hn => ?_⟩
  have hn0 : ¬(n < N0) := by omega
  change absQ ((if n < N0 then 0 else (1 : Q) / a.seq n) * a.seq n - 1) < ε
  simp only [hn0, ↓reduceIte]
  have han_pos : (0 : Q) < absQ (a.seq n) := lt_of_lt_of_le_r hδ_spec.1 (hN0 n hn)
  have han_ne : a.seq n ≠ 0 := fun h0 => by rw [h0, absQ_zero] at han_pos; exact lt_irrefl_r 0 han_pos
  rw [OrderedField.div_mul_cancel 1 _ han_ne, sub_self_r, absQ_zero]
  exact hε

private theorem cauchy_inv_compat {a1 a2 : CauchySeq} (ha : CauchySeq.equiv a1 a2) :
    CauchySeq.equiv (CauchySeq.inv a1) (CauchySeq.inv a2) := by
  by_cases h1 : CauchySeq.equiv a1 (CauchySeq.const 0)
  · have h2 : CauchySeq.equiv a2 (CauchySeq.const 0) := CauchySeq.equiv_trans (CauchySeq.equiv_symm ha) h1
    unfold CauchySeq.inv; simp only [h1, h2, ↓reduceDIte]; exact CauchySeq.equiv_refl _
  · have h2 : ¬CauchySeq.equiv a2 (CauchySeq.const 0) := fun h => h1 (CauchySeq.equiv_trans ha h)
    -- inv(a1) ≈ inv(a1) * (a2 * inv(a2)) ≈ (inv(a1) * a1) * inv(a2) ≈ 1 * inv(a2) = inv(a2)
    have hmul1 : CauchySeq.equiv (CauchySeq.mul (CauchySeq.inv a1) (CauchySeq.mul (CauchySeq.inv a2) a2))
                                 (CauchySeq.mul (CauchySeq.inv a1) (CauchySeq.const 1)) :=
      cauchy_mul_compat (CauchySeq.equiv_refl _) (cauchy_inv_mul_cancel h2)
    have hmul2 : CauchySeq.equiv (CauchySeq.mul (CauchySeq.inv a1) (CauchySeq.mul (CauchySeq.inv a2) a2))
                                 (CauchySeq.mul (CauchySeq.mul (CauchySeq.inv a1) a1) (CauchySeq.inv a2)) := by
      have hcomm : CauchySeq.equiv (CauchySeq.mul (CauchySeq.inv a1) (CauchySeq.mul (CauchySeq.inv a2) a2))
                                   (CauchySeq.mul (CauchySeq.mul (CauchySeq.inv a1) a2) (CauchySeq.inv a2)) := by
        intro ε hε; refine ⟨0, fun n _ => ?_⟩
        change absQ ((CauchySeq.inv a1).seq n * ((CauchySeq.inv a2).seq n * a2.seq n) -
                     ((CauchySeq.inv a1).seq n * a2.seq n) * (CauchySeq.inv a2).seq n) < ε
        have e : (CauchySeq.inv a1).seq n * ((CauchySeq.inv a2).seq n * a2.seq n) =
                 ((CauchySeq.inv a1).seq n * a2.seq n) * (CauchySeq.inv a2).seq n := by ac_rfl
        rw [e, sub_self_r, absQ_zero]; exact hε
      exact CauchySeq.equiv_trans hcomm
        (cauchy_mul_compat (cauchy_mul_compat (CauchySeq.equiv_refl _) (CauchySeq.equiv_symm ha)) (CauchySeq.equiv_refl _))
    have hmul3 : CauchySeq.equiv (CauchySeq.mul (CauchySeq.mul (CauchySeq.inv a1) a1) (CauchySeq.inv a2))
                                 (CauchySeq.mul (CauchySeq.const 1) (CauchySeq.inv a2)) :=
      cauchy_mul_compat (cauchy_inv_mul_cancel h1) (CauchySeq.equiv_refl _)
    have hid1 : CauchySeq.equiv (CauchySeq.inv a1) (CauchySeq.mul (CauchySeq.inv a1) (CauchySeq.const 1)) := by
      intro ε hε; refine ⟨0, fun n _ => ?_⟩
      change absQ ((CauchySeq.inv a1).seq n - (CauchySeq.inv a1).seq n * 1) < ε
      rw [mul_one_r, sub_self_r, absQ_zero]; exact hε
    have hid2 : CauchySeq.equiv (CauchySeq.mul (CauchySeq.const 1) (CauchySeq.inv a2)) (CauchySeq.inv a2) := by
      intro ε hε; refine ⟨0, fun n _ => ?_⟩
      change absQ (1 * (CauchySeq.inv a2).seq n - (CauchySeq.inv a2).seq n) < ε
      rw [OrderedField.one_mul, sub_self_r, absQ_zero]; exact hε
    exact CauchySeq.equiv_trans hid1
      (CauchySeq.equiv_trans (CauchySeq.equiv_symm hmul1)
        (CauchySeq.equiv_trans hmul2 (CauchySeq.equiv_trans hmul3 hid2)))

private theorem cauchy_le_compat {a1 a2 b1 b2 : CauchySeq}
    (ha : CauchySeq.equiv a1 a2) (hb : CauchySeq.equiv b1 b2) :
    CauchySeq.le a1 b1 = CauchySeq.le a2 b2 := by
  have himp : ∀ {x1 x2 y1 y2 : CauchySeq}, CauchySeq.equiv x1 x2 → CauchySeq.equiv y1 y2 →
      CauchySeq.le x1 y1 → CauchySeq.le x2 y2 := by
    intro x1 x2 y1 y2 hx hy hle ε hε
    have h3 : (0 : Q) < ε / ofNatR 3 := div_pos_r hε (ofNatR_pos (by decide))
    rcases hx (ε / ofNatR 3) h3 with ⟨N1, hN1⟩
    rcases hy (ε / ofNatR 3) h3 with ⟨N2, hN2⟩
    rcases hle (ε / ofNatR 3) h3 with ⟨N3, hN3⟩
    refine ⟨Nat.max (Nat.max N1 N2) N3, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have e1 : x2.seq n - x1.seq n ≤ ε / ofNatR 3 := by
      have h := le_of_lt_r (hN1 n hn1)
      rw [absQ_sub_comm] at h; exact OrderedField.le_trans (le_absQ _) h
    have e2 : y1.seq n - y2.seq n ≤ ε / ofNatR 3 :=
      OrderedField.le_trans (le_absQ _) (le_of_lt_r (hN2 n hn2))
    have e3 := hN3 n hn3
    have hsum := add_le_add_r (add_le_add_r e1 e2) e3
    -- x2 - x1 + (y1 - y2) + x1 ≤ 2*(ε/3) + (y1 + ε/3) → x2 ≤ y2 + ε!
    have h3eq : ε / ofNatR 3 + ε / ofNatR 3 + ε / ofNatR 3 = ε := by
      have h3p := ofNatR_pos (R := Q) (n := 3) (by decide)
      apply mul_left_cancel_r (ne_of_gt_r h3p)
      rw [OrderedField.left_distrib, OrderedField.left_distrib,
          OrderedField.mul_comm (ofNatR 3), OrderedField.div_mul_cancel _ _ (ne_of_gt_r h3p)]
      simp only [ofNatR, OrderedField.zero_add, right_distrib_r, OrderedField.one_mul, OrderedField.add_assoc]
    have hL : (x2.seq n - x1.seq n) + (y1.seq n - y2.seq n) + x1.seq n = x2.seq n + y1.seq n - y2.seq n := by
      simp only [OrderedField.sub_eq_add_neg]
      calc x2.seq n + -x1.seq n + (y1.seq n + -y2.seq n) + x1.seq n
          = (-x1.seq n + x1.seq n) + (x2.seq n + y1.seq n + -y2.seq n) := by ac_rfl
        _ = x2.seq n + y1.seq n + -y2.seq n := by rw [neg_add_cancel_r, OrderedField.zero_add]
    have hR : ε / ofNatR 3 + ε / ofNatR 3 + (y1.seq n + ε / ofNatR 3) = y1.seq n + ε := by
      calc ε / ofNatR 3 + ε / ofNatR 3 + (y1.seq n + ε / ofNatR 3)
          = y1.seq n + (ε / ofNatR 3 + ε / ofNatR 3 + ε / ofNatR 3) := by ac_rfl
        _ = y1.seq n + ε := by rw [h3eq]
    rw [hL, hR] at hsum
    have hfin := add_le_add_right_r hsum (y2.seq n - y1.seq n)
    have hL2 : (x2.seq n + y1.seq n - y2.seq n) + (y2.seq n - y1.seq n) = x2.seq n := by
      simp only [OrderedField.sub_eq_add_neg]
      calc x2.seq n + y1.seq n + -y2.seq n + (y2.seq n + -y1.seq n)
          = x2.seq n + (y1.seq n + -y1.seq n) + (-y2.seq n + y2.seq n) := by ac_rfl
        _ = x2.seq n := by rw [OrderedField.add_neg_cancel, neg_add_cancel_r, add_zero_r, add_zero_r]
    have hR2 : (y1.seq n + ε) + (y2.seq n - y1.seq n) = y2.seq n + ε := by
      simp only [OrderedField.sub_eq_add_neg]
      calc y1.seq n + ε + (y2.seq n + -y1.seq n)
          = (y1.seq n + -y1.seq n) + (y2.seq n + ε) := by ac_rfl
        _ = y2.seq n + ε := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
    rw [hL2, hR2] at hfin
    exact hfin
  exact propext ⟨himp ha hb, himp (CauchySeq.equiv_symm ha) (CauchySeq.equiv_symm hb)⟩

instance : Zero Real where zero := Real.ofQ 0
instance : One Real where one := Real.ofQ 1

instance : Add Real where
  add := Quotient.lift₂ (fun a b => Quotient.mk cauchySetoid (CauchySeq.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (cauchy_add_compat ha hb))

instance : Neg Real where
  neg := Quotient.lift (fun a => Quotient.mk cauchySetoid (CauchySeq.neg a))
    (fun _ _ ha => Quotient.sound (cauchy_neg_compat ha))

instance : Sub Real where sub a b := a + (-b)

instance : Mul Real where
  mul := Quotient.lift₂ (fun a b => Quotient.mk cauchySetoid (CauchySeq.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (cauchy_mul_compat ha hb))

noncomputable def Real.inv : Real → Real :=
  Quotient.lift (fun a => Quotient.mk cauchySetoid (CauchySeq.inv a))
    (fun _ _ ha => Quotient.sound (cauchy_inv_compat ha))

noncomputable instance : Div Real where div a b := a * Real.inv b

instance : LE Real where
  le := Quotient.lift₂ CauchySeq.le (fun _ _ _ _ ha hb => cauchy_le_compat ha hb)

instance : LT Real where lt a b := a ≤ b ∧ ¬(b ≤ a)

noncomputable instance : OrderedField Real where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change absQ (((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n))) < ε
    rw [OrderedField.add_assoc, sub_self_r, absQ_zero]; exact hε
  add_comm a b := by
    refine Quotient.inductionOn₂ a b (fun a b => Quotient.sound ?_)
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change absQ ((a.seq n + b.seq n) - (b.seq n + a.seq n)) < ε
    rw [OrderedField.add_comm, sub_self_r, absQ_zero]; exact hε
  zero_add a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change absQ ((0 + a.seq n) - a.seq n) < ε
    rw [OrderedField.zero_add, sub_self_r, absQ_zero]; exact hε
  add_neg_cancel a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change absQ ((a.seq n + -a.seq n) - 0) < ε
    rw [OrderedField.add_neg_cancel, sub_self_r, absQ_zero]; exact hε
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change absQ (((a.seq n * b.seq n) * c.seq n) - (a.seq n * (b.seq n * c.seq n))) < ε
    rw [OrderedField.mul_assoc, sub_self_r, absQ_zero]; exact hε
  mul_comm a b := by
    refine Quotient.inductionOn₂ a b (fun a b => Quotient.sound ?_)
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change absQ ((a.seq n * b.seq n) - (b.seq n * a.seq n)) < ε
    rw [OrderedField.mul_comm, sub_self_r, absQ_zero]; exact hε
  one_mul a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change absQ ((1 * a.seq n) - a.seq n) < ε
    rw [OrderedField.one_mul, sub_self_r, absQ_zero]; exact hε
  left_distrib a b c := by
    refine Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound ?_)
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change absQ ((a.seq n * (b.seq n + c.seq n)) - (a.seq n * b.seq n + a.seq n * c.seq n)) < ε
    rw [OrderedField.left_distrib, sub_self_r, absQ_zero]; exact hε
  div_mul_cancel a b hb := by
    refine Quotient.inductionOn₂ a b (fun a b hb => Quotient.sound ?_) hb
    have hbnz : ¬CauchySeq.equiv b (CauchySeq.const 0) := fun h => hb (Quotient.sound h)
    have h1 : CauchySeq.equiv (CauchySeq.mul (CauchySeq.mul a (CauchySeq.inv b)) b)
                              (CauchySeq.mul a (CauchySeq.mul (CauchySeq.inv b) b)) := by
      intro ε hε; refine ⟨0, fun n _ => ?_⟩
      change absQ (((a.seq n * (CauchySeq.inv b).seq n) * b.seq n) - (a.seq n * ((CauchySeq.inv b).seq n * b.seq n))) < ε
      rw [OrderedField.mul_assoc, sub_self_r, absQ_zero]; exact hε
    have h2 : CauchySeq.equiv (CauchySeq.mul a (CauchySeq.mul (CauchySeq.inv b) b))
                              (CauchySeq.mul a (CauchySeq.const 1)) :=
      cauchy_mul_compat (CauchySeq.equiv_refl a) (cauchy_inv_mul_cancel hbnz)
    have h3 : CauchySeq.equiv (CauchySeq.mul a (CauchySeq.const 1)) a := by
      intro ε hε; refine ⟨0, fun n _ => ?_⟩
      change absQ (a.seq n * 1 - a.seq n) < ε
      rw [mul_one_r, sub_self_r, absQ_zero]; exact hε
    exact CauchySeq.equiv_trans h1 (CauchySeq.equiv_trans h2 h3)
  div_zero a := by
    refine Quotient.inductionOn a (fun a => Quotient.sound ?_)
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    have h0 : CauchySeq.inv (CauchySeq.const 0) = CauchySeq.const 0 := by
      unfold CauchySeq.inv; simp [CauchySeq.equiv_refl]
    change absQ (a.seq n * (CauchySeq.inv (CauchySeq.const 0)).seq n - 0) < ε
    rw [h0]; change absQ (a.seq n * 0 - 0) < ε
    rw [mul_zero_r, sub_self_r, absQ_zero]; exact hε
  zero_lt_one := by
    constructor
    · change CauchySeq.le (CauchySeq.const 0) (CauchySeq.const 1)
      intro ε hε; refine ⟨0, fun _ _ => ?_⟩
      change (0 : Q) ≤ 1 + ε
      exact le_of_lt_r (lt_trans_r OrderedField.zero_lt_one (by
        have h := add_lt_add_left_r hε (1 : Q); rw [add_zero_r] at h; exact h))
    · intro hle
      change CauchySeq.le (CauchySeq.const 1) (CauchySeq.const 0) at hle
      rcases hle ((1 : Q) / ((1 : Q) + 1)) half_pos_r with ⟨N, hN⟩
      have h1 := hN N (Nat.le_refl N)
      change (1 : Q) ≤ 0 + (1 : Q) / ((1 : Q) + 1) at h1
      rw [OrderedField.zero_add] at h1
      have h2 := mul_le_mul_of_nonneg_right_r h1 (le_of_lt_r (two_pos_r (R := Q)))
      rw [OrderedField.one_mul, OrderedField.div_mul_cancel 1 _ (ne_of_gt_r two_pos_r)] at h2
      have h12 : (1 : Q) < (1 : Q) + 1 := by
        have h := add_lt_add_left_r (OrderedField.zero_lt_one (R := Q)) (1 : Q); rw [add_zero_r] at h; exact h
      exact not_le_of_lt_r h12 h2
  le_refl a := by
    refine Quotient.inductionOn a (fun a => ?_)
    change CauchySeq.le a a
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    have h := OrderedField.add_le_add_left (le_of_lt_r hε) (a.seq n)
    rw [add_zero_r] at h; exact h
  le_trans {a b c} h1 h2 := by
    refine Quotient.inductionOn₃ a b c (fun a b c h1 h2 => ?_) h1 h2
    change CauchySeq.le a b at h1; change CauchySeq.le b c at h2; change CauchySeq.le a c
    intro ε hε
    rcases h1 (ε / ((1 : Q) + 1)) (half_pos_q hε) with ⟨N1, hN1⟩
    rcases h2 (ε / ((1 : Q) + 1)) (half_pos_q hε) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have p1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have p2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have p3 := add_le_add_right_r p2 (ε / ((1 : Q) + 1))
    rw [OrderedField.add_assoc, half_add_half_q] at p3
    exact OrderedField.le_trans p1 p3
  le_antisymm {a b} h1 h2 := by
    refine Quotient.inductionOn₂ a b (fun a b h1 h2 => Quotient.sound ?_) h1 h2
    change CauchySeq.le a b at h1; change CauchySeq.le b a at h2
    intro ε hε
    rcases h1 (ε / ((1 : Q) + 1)) (half_pos_q hε) with ⟨N1, hN1⟩
    rcases h2 (ε / ((1 : Q) + 1)) (half_pos_q hε) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have p1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have p2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hhalf_lt : ε / ((1 : Q) + 1) < ε := by
      have h := add_lt_add_left_r (half_pos_q hε) (ε / ((1 : Q) + 1))
      rw [add_zero_r, half_add_half_q] at h; exact h
    rw [absQ_lt_iff]
    constructor
    · -- -ε < a_n - b_n from b_n ≤ a_n + ε/2
      have h3 := add_le_add_right_r p2 (-b.seq n - ε / ((1 : Q) + 1))
      have hL : b.seq n + (-b.seq n - ε / ((1 : Q) + 1)) = -(ε / ((1 : Q) + 1)) := by
        simp only [OrderedField.sub_eq_add_neg]
        calc b.seq n + (-b.seq n + -(ε / ((1 : Q) + 1)))
            = (b.seq n + -b.seq n) + -(ε / ((1 : Q) + 1)) := by ac_rfl
          _ = -(ε / ((1 : Q) + 1)) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      have hR : (a.seq n + ε / ((1 : Q) + 1)) + (-b.seq n - ε / ((1 : Q) + 1)) = a.seq n - b.seq n := by
        simp only [OrderedField.sub_eq_add_neg]
        calc a.seq n + ε / ((1 : Q) + 1) + (-b.seq n + -(ε / ((1 : Q) + 1)))
            = (ε / ((1 : Q) + 1) + -(ε / ((1 : Q) + 1))) + (a.seq n + -b.seq n) := by ac_rfl
          _ = a.seq n + -b.seq n := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      rw [hL, hR] at h3
      have hneg_lt : -ε < -(ε / ((1 : Q) + 1)) := by
        rw [← sub_pos_r]
        have heq : -(ε / ((1 : Q) + 1)) - (-ε) = ε - ε / ((1 : Q) + 1) := by
          simp only [OrderedField.sub_eq_add_neg, neg_neg_r]; ac_rfl
        rw [heq, sub_pos_r]; exact hhalf_lt
      exact lt_of_lt_of_le_r hneg_lt h3
    · -- a_n - b_n < ε from a_n ≤ b_n + ε/2
      have h3 := add_le_add_right_r p1 (-b.seq n)
      have hR : (b.seq n + ε / ((1 : Q) + 1)) + -b.seq n = ε / ((1 : Q) + 1) := by
        calc b.seq n + ε / ((1 : Q) + 1) + -b.seq n
            = (b.seq n + -b.seq n) + ε / ((1 : Q) + 1) := by ac_rfl
          _ = ε / ((1 : Q) + 1) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      rw [← OrderedField.sub_eq_add_neg, hR] at h3
      exact lt_of_le_of_lt_r h3 hhalf_lt
  le_total a b := by
    refine Quotient.inductionOn₂ a b (fun a b => ?_)
    change CauchySeq.le a b ∨ CauchySeq.le b a
    by_cases h : CauchySeq.le a b
    · exact Or.inl h
    · right
      -- ¬(a ≤ b) means ∃ δ > 0, ∀ N, ∃ n ≥ N, b_n + δ < a_n
      have hex : ∃ δ : Q, (0 : Q) < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ b.seq n + δ < a.seq n := by
        apply Classical.byContradiction; intro hno
        apply h; intro ε hε
        apply Classical.byContradiction; intro hN
        apply hno; refine ⟨ε, hε, fun N => ?_⟩
        apply Classical.byContradiction; intro hn
        apply hN; refine ⟨N, fun n hNn => ?_⟩
        by_cases hle : a.seq n ≤ b.seq n + ε
        · exact hle
        · exact False.elim (hn ⟨n, hNn, lt_of_not_le_r hle⟩)
      rcases hex with ⟨δ, hδ, hinf⟩
      rcases a.cauchy (δ / ofNatR 3) (div_pos_r hδ (ofNatR_pos (by decide))) with ⟨Na, hNa⟩
      rcases b.cauchy (δ / ofNatR 3) (div_pos_r hδ (ofNatR_pos (by decide))) with ⟨Nb, hNb⟩
      let N := Nat.max Na Nb
      rcases hinf N with ⟨m, hNm, hm⟩
      intro ε hε
      refine ⟨N, fun n hNn => ?_⟩
      -- For all n ≥ N: b_n ≤ b_m + δ/3 < a_m - 2δ/3 ≤ a_n - δ/3 < a_n + ε
      have ha_diff := le_of_lt_r (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hNm) (Nat.le_trans (Nat.le_max_left _ _) hNn))
      have hb_diff := le_of_lt_r (hNb n m (Nat.le_trans (Nat.le_max_right _ _) hNn) (Nat.le_trans (Nat.le_max_right _ _) hNm))
      have h1 : a.seq m - a.seq n ≤ δ / ofNatR 3 := OrderedField.le_trans (le_absQ _) ha_diff
      have h2 : b.seq n - b.seq m ≤ δ / ofNatR 3 := OrderedField.le_trans (le_absQ _) hb_diff
      have h3 : b.seq m + δ ≤ a.seq m := le_of_lt_r hm
      have hsum := add_le_add_r (add_le_add_r h1 h2) h3
      have h3eq : δ / ofNatR 3 + δ / ofNatR 3 + δ / ofNatR 3 = δ := by
        have h3p := ofNatR_pos (R := Q) (n := 3) (by decide)
        apply mul_left_cancel_r (ne_of_gt_r h3p)
        rw [OrderedField.left_distrib, OrderedField.left_distrib,
            OrderedField.mul_comm (ofNatR 3), OrderedField.div_mul_cancel _ _ (ne_of_gt_r h3p)]
        simp only [ofNatR, OrderedField.zero_add, right_distrib_r, OrderedField.one_mul, OrderedField.add_assoc]
      have hbn_le_an : b.seq n ≤ a.seq n := by
        have hstep := add_le_add_right_r hsum (a.seq n - a.seq m - (δ / ofNatR 3 + δ / ofNatR 3))
        have hL : ((a.seq m - a.seq n) + (b.seq n - b.seq m) + (b.seq m + δ)) +
                  (a.seq n - a.seq m - (δ / ofNatR 3 + δ / ofNatR 3)) = b.seq n + δ / ofNatR 3 := by
          let d := δ / ofNatR 3
          have hδ_eq : δ = d + d + d := h3eq.symm
          change ((a.seq m - a.seq n) + (b.seq n - b.seq m) + (b.seq m + δ)) +
                 (a.seq n - a.seq m - (d + d)) = b.seq n + d
          rw [hδ_eq]
          simp only [OrderedField.sub_eq_add_neg, neg_add_r]
          calc a.seq m + -a.seq n + (b.seq n + -b.seq m) + (b.seq m + (d + d + d)) +
               (a.seq n + -a.seq m + (-d + -d))
              = (a.seq m + -a.seq m) + (-a.seq n + a.seq n) + (-b.seq m + b.seq m) +
                (d + -d) + (d + -d) + (b.seq n + d) := by ac_rfl
            _ = b.seq n + d := by
                rw [OrderedField.add_neg_cancel, neg_add_cancel_r, neg_add_cancel_r,
                    OrderedField.add_neg_cancel, OrderedField.zero_add, OrderedField.zero_add,
                    OrderedField.zero_add, OrderedField.zero_add, OrderedField.zero_add]
        have hR : ((δ / ofNatR 3 + δ / ofNatR 3) + a.seq m) +
                  (a.seq n - a.seq m - (δ / ofNatR 3 + δ / ofNatR 3)) = a.seq n := by
          simp only [OrderedField.sub_eq_add_neg, neg_add_r]
          let d := δ / ofNatR 3
          calc d + d + a.seq m + (a.seq n + -a.seq m + (-d + -d))
              = (d + -d) + (d + -d) + (a.seq m + -a.seq m) + a.seq n := by ac_rfl
            _ = a.seq n := by
                rw [OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
                    OrderedField.zero_add, OrderedField.zero_add, OrderedField.zero_add]
        rw [hL, hR] at hstep
        have hd0 : (0 : Q) ≤ δ / ofNatR 3 := le_of_lt_r (div_pos_r hδ (ofNatR_pos (by decide)))
        have h0 := OrderedField.add_le_add_left hd0 (b.seq n)
        rw [add_zero_r] at h0
        exact OrderedField.le_trans h0 hstep
      exact OrderedField.le_trans hbn_le_an (by
        have h0 := OrderedField.add_le_add_left (le_of_lt_r hε) (a.seq n)
        rw [add_zero_r] at h0; exact h0)
  lt_iff_le_not_le _ _ := Iff.rfl
  add_le_add_left {a b} h c := by
    refine Quotient.inductionOn₃ a b c (fun a b c h => ?_) h
    change CauchySeq.le a b at h; change CauchySeq.le (CauchySeq.add c a) (CauchySeq.add c b)
    intro ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    change c.seq n + a.seq n ≤ c.seq n + b.seq n + ε
    rw [OrderedField.add_assoc]
    exact OrderedField.add_le_add_left (hN n hn) (c.seq n)
  mul_nonneg {a b} ha hb := by
    refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
    change CauchySeq.le (CauchySeq.const 0) a at ha
    change CauchySeq.le (CauchySeq.const 0) b at hb
    change CauchySeq.le (CauchySeq.const 0) (CauchySeq.mul a b)
    intro ε hε
    rcases cauchy_bounded a with ⟨Ba, hBa, hBa_le⟩
    rcases cauchy_bounded b with ⟨Bb, hBb, hBb_le⟩
    have hδa : (0 : Q) < (ε / ((1 : Q) + 1)) / Bb := div_pos_r (half_pos_q hε) hBb
    have hδb : (0 : Q) < (ε / ((1 : Q) + 1)) / Ba := div_pos_r (half_pos_q hε) hBa
    rcases ha _ hδa with ⟨Na, hNa⟩
    rcases hb _ hδb with ⟨Nb, hNb⟩
    refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
    change (0 : Q) ≤ a.seq n * b.seq n + ε
    have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
    change (0 : Q) ≤ a.seq n + (ε / ((1 : Q) + 1)) / Bb at h1
    change (0 : Q) ≤ b.seq n + (ε / ((1 : Q) + 1)) / Ba at h2
    rcases OrderedField.le_total 0 (a.seq n) with ha0 | ha0
    · rcases OrderedField.le_total 0 (b.seq n) with hb0 | hb0
      · have hprod := OrderedField.mul_nonneg ha0 hb0
        exact OrderedField.le_trans hprod (by
          have h := OrderedField.add_le_add_left (le_of_lt_r hε) (a.seq n * b.seq n)
          rw [add_zero_r] at h; exact h)
      · -- a_n ≥ 0, b_n ≤ 0, so -b_n ≤ (ε/2)/Ba and a_n ≤ Ba, hence -(a_n * b_n) ≤ ε/2 < ε!
        have hneg_b : -(b.seq n) ≤ (ε / ((1 : Q) + 1)) / Ba := by
          have h := add_le_add_right_r h2 (-(b.seq n))
          rw [OrderedField.zero_add, OrderedField.add_comm (b.seq n), OrderedField.add_assoc,
              OrderedField.add_neg_cancel, add_zero_r] at h; exact h
        have ha_le : a.seq n ≤ Ba := OrderedField.le_trans (le_absQ _) (hBa_le n)
        have hprod := OrderedField.le_trans
          (mul_le_mul_of_nonneg_left_r hneg_b ha0)
          (mul_le_mul_of_nonneg_right_r ha_le (le_of_lt_r hδb))
        rw [OrderedField.mul_comm Ba, OrderedField.div_mul_cancel _ _ (ne_of_gt_r hBa), mul_neg_r] at hprod
        have hhalf_le : ε / ((1 : Q) + 1) ≤ ε := le_of_lt_r (by
          have h := add_lt_add_left_r (half_pos_q hε) (ε / ((1 : Q) + 1))
          rw [add_zero_r, half_add_half_q] at h; exact h)
        have hfin := OrderedField.le_trans hprod hhalf_le
        have hadd := OrderedField.add_le_add_left hfin (a.seq n * b.seq n)
        rw [OrderedField.add_neg_cancel] at hadd; exact hadd
    · rcases OrderedField.le_total 0 (b.seq n) with hb0 | hb0
      · -- a_n ≤ 0, b_n ≥ 0: symmetric!
        have hneg_a : -(a.seq n) ≤ (ε / ((1 : Q) + 1)) / Bb := by
          have h := add_le_add_right_r h1 (-(a.seq n))
          rw [OrderedField.zero_add, OrderedField.add_comm (a.seq n), OrderedField.add_assoc,
              OrderedField.add_neg_cancel, add_zero_r] at h; exact h
        have hb_le : b.seq n ≤ Bb := OrderedField.le_trans (le_absQ _) (hBb_le n)
        have hprod := OrderedField.le_trans
          (mul_le_mul_of_nonneg_right_r hneg_a hb0)
          (mul_le_mul_of_nonneg_left_r hb_le (le_of_lt_r hδa))
        rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hBb), neg_mul_r] at hprod
        have hhalf_le : ε / ((1 : Q) + 1) ≤ ε := le_of_lt_r (by
          have h := add_lt_add_left_r (half_pos_q hε) (ε / ((1 : Q) + 1))
          rw [add_zero_r, half_add_half_q] at h; exact h)
        have hfin := OrderedField.le_trans hprod hhalf_le
        have hadd := OrderedField.add_le_add_left hfin (a.seq n * b.seq n)
        rw [OrderedField.add_neg_cancel] at hadd; exact hadd
      · -- a_n ≤ 0, b_n ≤ 0: a_n * b_n ≥ 0!
        have hprod : (0 : Q) ≤ a.seq n * b.seq n := by
          rw [← neg_mul_neg_r]; exact OrderedField.mul_nonneg (neg_nonneg_of_nonpos ha0) (neg_nonneg_of_nonpos hb0)
        exact OrderedField.le_trans hprod (by
          have h := OrderedField.add_le_add_left (le_of_lt_r hε) (a.seq n * b.seq n)
          rw [add_zero_r] at h; exact h)

private theorem Real.ofQ_add (a b : Q) : Real.ofQ (a + b) = Real.ofQ a + Real.ofQ b :=
  Quotient.sound (CauchySeq.equiv_refl _)

private theorem Real.ofQ_mul (a b : Q) : Real.ofQ (a * b) = Real.ofQ a * Real.ofQ b :=
  Quotient.sound (CauchySeq.equiv_refl _)

private theorem Real.ofQ_ofNat (n : Nat) : ofNatR (R := Real) n = Real.ofQ (ofNatR (R := Q) n) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [ofNatR, ofNatR, ih, Real.ofQ_add]; rfl

private theorem Real.ofQ_le_iff {a b : Q} : Real.ofQ a ≤ Real.ofQ b ↔ a ≤ b := by
  constructor
  · intro hle
    change CauchySeq.le (CauchySeq.const a) (CauchySeq.const b) at hle
    apply Classical.byContradiction; intro hnot
    have hlt : b < a := lt_of_not_le_r hnot
    have hdiff : (0 : Q) < (a - b) / ((1 : Q) + 1) := half_pos_q (sub_pos_r.mpr hlt)
    rcases hle _ hdiff with ⟨N, hN⟩
    have h1 := hN N (Nat.le_refl N)
    change a ≤ b + (a - b) / ((1 : Q) + 1) at h1
    have h2 := add_le_add_right_r h1 (-b)
    have hR : (b + (a - b) / ((1 : Q) + 1)) + -b = (a - b) / ((1 : Q) + 1) := by
      calc b + (a - b) / ((1 : Q) + 1) + -b
          = (b + -b) + (a - b) / ((1 : Q) + 1) := by ac_rfl
        _ = (a - b) / ((1 : Q) + 1) := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
    rw [← OrderedField.sub_eq_add_neg, hR] at h2
    have hlt2 : (a - b) / ((1 : Q) + 1) < a - b := by
      have h := add_lt_add_left_r hdiff ((a - b) / ((1 : Q) + 1))
      rw [add_zero_r, half_add_half_q] at h; exact h
    exact not_le_of_lt_r hlt2 h2
  · intro hab
    change CauchySeq.le (CauchySeq.const a) (CauchySeq.const b)
    intro ε hε; refine ⟨0, fun _ _ => ?_⟩
    change a ≤ b + ε
    exact OrderedField.le_trans hab (by
      have h := OrderedField.add_le_add_left (le_of_lt_r hε) b; rw [add_zero_r] at h; exact h)

noncomputable instance : ArchimedeanOrderedField Real where
  arch x := by
    refine Quotient.inductionOn x (fun a => ?_)
    rcases cauchy_bounded a with ⟨B, _, hBle⟩
    rcases ArchimedeanOrderedField.arch B with ⟨N, hBN⟩
    refine ⟨N, ?_⟩
    rw [Real.ofQ_ofNat]
    change CauchySeq.le a (CauchySeq.const (ofNatR N))
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change a.seq n ≤ ofNatR N + ε
    have h1 := OrderedField.le_trans (OrderedField.le_trans (le_absQ (a.seq n)) (hBle n)) hBN
    exact OrderedField.le_trans h1 (by
      have h := OrderedField.add_le_add_left (le_of_lt_r hε) (ofNatR (R := Q) N)
      rw [add_zero_r] at h; exact h)

/-- Concrete square root `Real.sqrt : Real → Real` constructed via rational bisection. -/
private noncomputable def bisectStep (x : Real) (p : Q × Q) : Q × Q :=
  let mid := (p.1 + p.2) / ((1 : Q) + 1)
  if Real.ofQ (mid * mid) ≤ x then (mid, p.2) else (p.1, mid)

private noncomputable def bisectPair (x : Real) (M : Nat) : Nat → Q × Q
  | 0 => (0, ofNatR M)
  | k + 1 => bisectStep x (bisectPair x M k)

private theorem bisectPair_inv (x : Real) (hx : (0 : Real) ≤ x) (M : Nat)
    (hM : x ≤ ofNatR M) (hM1 : 1 ≤ M) :
    ∀ k : Nat,
      (0 : Q) ≤ (bisectPair x M k).1 ∧
      (bisectPair x M k).1 ≤ (bisectPair x M k).2 ∧
      (bisectPair x M k).2 - (bisectPair x M k).1 = ofNatR M / ofNatR (2 ^ k) ∧
      Real.ofQ ((bisectPair x M k).1 * (bisectPair x M k).1) ≤ x ∧
      x ≤ Real.ofQ ((bisectPair x M k).2 * (bisectPair x M k).2) := by
  intro k
  induction k with
  | zero =>
    unfold bisectPair
    refine ⟨OrderedField.le_refl 0, ofNatR_nonneg M, ?_, ?_, ?_⟩
    · rw [sub_zero_r, Nat.pow_zero]
      have h1 : ofNatR (R := Q) 1 = 1 := by simp [ofNatR, OrderedField.zero_add]
      rw [h1]
      apply mul_left_cancel_r (ne_of_gt_r (OrderedField.zero_lt_one (R := Q)))
      rw [OrderedField.mul_comm (1 : Q) (ofNatR M / 1),
          OrderedField.div_mul_cancel _ 1 (ne_of_gt_r OrderedField.zero_lt_one),
          OrderedField.one_mul]
    · rw [zero_mul_r]; exact hx
    · rw [← ofNatR_mul, ← Real.ofQ_ofNat]
      exact OrderedField.le_trans hM (ofNatR_mono (Nat.le_mul_of_pos_right M (by omega)))
  | succ r ih =>
    rcases ih with ⟨hlo0, hlohi, hwidth, hlo_sq, hhi_sq⟩
    unfold bisectPair bisectStep
    let lo := (bisectPair x M r).1
    let hi := (bisectPair x M r).2
    let mid := (lo + hi) / ((1 : Q) + 1)
    have hlo_mid : lo ≤ mid := by
      dsimp [mid]; rw [le_div_iff_r two_pos_r, OrderedField.left_distrib, mul_one_r]
      exact OrderedField.add_le_add_left hlohi lo
    have hmid_hi : mid ≤ hi := by
      dsimp [mid]; rw [div_le_iff_r two_pos_r, OrderedField.left_distrib, mul_one_r]
      exact add_le_add_right_r hlohi hi
    have hhalf_w : hi - mid = ofNatR M / ofNatR (2 ^ (r + 1)) ∧
                   mid - lo = ofNatR M / ofNatR (2 ^ (r + 1)) := by
      have h2r := ofNatR_pos (R := Q) (n := 2 ^ r) (Nat.pow_pos (by decide))
      have h2r1 := ofNatR_pos (R := Q) (n := 2 ^ (r + 1)) (Nat.pow_pos (by decide))
      have h2eq : ofNatR (R := Q) (2 ^ (r + 1)) = ofNatR (2 ^ r) * ((1 : Q) + 1) := by
        rw [Nat.pow_succ, ofNatR_mul]
        simp [ofNatR, OrderedField.zero_add]
      have hsub1 : hi - mid = (hi - lo) / ((1 : Q) + 1) := by
        dsimp [mid]
        apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := Q)))
        rw [left_distrib_sub, OrderedField.mul_comm ((1 : Q) + 1) ((lo + hi) / _),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
            OrderedField.mul_comm ((1 : Q) + 1) ((hi - lo) / _),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
            right_distrib_r, OrderedField.one_mul]
        simp only [OrderedField.sub_eq_add_neg, neg_add_r]
        calc hi + hi + (-lo + -hi) = (hi + -hi) + (hi + -lo) := by ac_rfl
          _ = hi + -lo := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      have hsub2 : mid - lo = (hi - lo) / ((1 : Q) + 1) := by
        dsimp [mid]
        apply mul_left_cancel_r (ne_of_gt_r (two_pos_r (R := Q)))
        rw [left_distrib_sub, OrderedField.mul_comm ((1 : Q) + 1) ((lo + hi) / _),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
            OrderedField.mul_comm ((1 : Q) + 1) ((hi - lo) / _),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r),
            right_distrib_r, OrderedField.one_mul]
        simp only [OrderedField.sub_eq_add_neg, neg_add_r]
        calc lo + hi + (-lo + -lo) = (lo + -lo) + (hi + -lo) := by ac_rfl
          _ = hi + -lo := by rw [OrderedField.add_neg_cancel, OrderedField.zero_add]
      have hdiv_w : (hi - lo) / ((1 : Q) + 1) = ofNatR M / ofNatR (2 ^ (r + 1)) := by
        rw [hwidth]
        apply mul_left_cancel_r (ne_of_gt_r h2r1)
        rw [OrderedField.mul_comm (ofNatR (2 ^ (r + 1))) (ofNatR M / _),
            OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2r1), h2eq]
        calc (ofNatR (2 ^ r) * ((1 : Q) + 1)) * (ofNatR M / ofNatR (2 ^ r) / ((1 : Q) + 1))
            = ofNatR (2 ^ r) * ((ofNatR M / ofNatR (2 ^ r) / ((1 : Q) + 1)) * ((1 : Q) + 1)) := by ac_rfl
          _ = ofNatR (2 ^ r) * (ofNatR M / ofNatR (2 ^ r)) := by
              rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r two_pos_r)]
          _ = ofNatR M := by rw [OrderedField.mul_comm, OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2r)]
      exact ⟨hsub1.trans hdiv_w, hsub2.trans hdiv_w⟩
    by_cases hcond : Real.ofQ (mid * mid) ≤ x
    · change (0 : Q) ≤ (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 ∧
             (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 ≤ (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2 ∧
             (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2 - (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 = ofNatR M / ofNatR (2 ^ (r + 1)) ∧
             Real.ofQ ((if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 * (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1) ≤ x ∧
             x ≤ Real.ofQ ((if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2 * (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2)
      simp only [hcond, ↓reduceIte]
      exact ⟨OrderedField.le_trans hlo0 hlo_mid, hmid_hi, hhalf_w.1, trivial, hhi_sq⟩
    · change (0 : Q) ≤ (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 ∧
             (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 ≤ (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2 ∧
             (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2 - (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 = ofNatR M / ofNatR (2 ^ (r + 1)) ∧
             Real.ofQ ((if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 * (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1) ≤ x ∧
             x ≤ Real.ofQ ((if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2 * (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2)
      simp only [hcond, ↓reduceIte]
      exact ⟨hlo0, hlo_mid, hhalf_w.2, hlo_sq, le_of_lt_r (lt_of_not_le_r hcond)⟩

private theorem bisectPair_mono (x : Real) (M : Nat) :
    ∀ k m : Nat, k ≤ m →
      (bisectPair x M k).1 ≤ (bisectPair x M m).1 ∧
      (bisectPair x M m).2 ≤ (bisectPair x M k).2 := by
  intro k m hkm
  have hstep : ∀ r : Nat, (bisectPair x M r).1 ≤ (bisectPair x M r).2 →
      (bisectPair x M r).1 ≤ (bisectPair x M (r + 1)).1 ∧
      (bisectPair x M (r + 1)).2 ≤ (bisectPair x M r).2 := by
    intro r hle
    let lo := (bisectPair x M r).1; let hi := (bisectPair x M r).2
    let mid := (lo + hi) / ((1 : Q) + 1)
    have h1 : lo ≤ mid := by
      dsimp [mid]; rw [le_div_iff_r two_pos_r, OrderedField.left_distrib, mul_one_r]
      exact OrderedField.add_le_add_left hle lo
    have h2 : mid ≤ hi := by
      dsimp [mid]; rw [div_le_iff_r two_pos_r, OrderedField.left_distrib, mul_one_r]
      exact add_le_add_right_r hle hi
    change lo ≤ (bisectStep x (lo, hi)).1 ∧ (bisectStep x (lo, hi)).2 ≤ hi
    unfold bisectStep
    by_cases hc : Real.ofQ (mid * mid) ≤ x
    · change lo ≤ (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 ∧
             (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2 ≤ hi
      simp only [hc, ↓reduceIte]; exact ⟨h1, OrderedField.le_refl hi⟩
    · change lo ≤ (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 ∧
             (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2 ≤ hi
      simp only [hc, ↓reduceIte]; exact ⟨OrderedField.le_refl lo, h2⟩
  -- Need (bisectPair x M r).1 ≤ (bisectPair x M r).2, which holds whenever M ≥ 0!
  have hle_all : ∀ r : Nat, (bisectPair x M r).1 ≤ (bisectPair x M r).2 := by
    intro r; induction r with
    | zero => exact ofNatR_nonneg M
    | succ q ihq =>
      unfold bisectPair bisectStep
      let lo := (bisectPair x M q).1; let hi := (bisectPair x M q).2
      let mid := (lo + hi) / ((1 : Q) + 1)
      have h1 : lo ≤ mid := by
        dsimp [mid]; rw [le_div_iff_r two_pos_r, OrderedField.left_distrib, mul_one_r]
        exact OrderedField.add_le_add_left ihq lo
      have h2 : mid ≤ hi := by
        dsimp [mid]; rw [div_le_iff_r two_pos_r, OrderedField.left_distrib, mul_one_r]
        exact add_le_add_right_r ihq hi
      by_cases hc : Real.ofQ (mid * mid) ≤ x
      · change (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 ≤
               (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2
        simp only [hc, ↓reduceIte]; exact h2
      · change (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).1 ≤
               (if Real.ofQ (mid * mid) ≤ x then (mid, hi) else (lo, mid)).2
        simp only [hc, ↓reduceIte]; exact h1
  have hrec : ∀ d : Nat,
      (bisectPair x M k).1 ≤ (bisectPair x M (k + d)).1 ∧
      (bisectPair x M (k + d)).2 ≤ (bisectPair x M k).2 := by
    intro d; induction d with
    | zero => exact ⟨OrderedField.le_refl _, OrderedField.le_refl _⟩
    | succ d' ihd =>
      have hs := hstep (k + d') (hle_all (k + d'))
      exact ⟨OrderedField.le_trans ihd.1 hs.1, OrderedField.le_trans hs.2 ihd.2⟩
  have heq : m = k + (m - k) := by omega
  rw [heq]; exact hrec (m - k)

noncomputable def Real.sqrt (x : Real) : Real :=
  if hx : (0 : Real) ≤ x then
    let harch := ArchimedeanOrderedField.arch x
    let M := Classical.choose harch + 1
    Quotient.mk cauchySetoid
      { seq := fun k => (bisectPair x M k).1
        cauchy := by
          intro ε hε
          have hM1 : 1 ≤ M := by omega
          have hMx : x ≤ ofNatR M := OrderedField.le_trans (Classical.choose_spec harch) (ofNatR_mono (by omega))
          have hinv := bisectPair_inv x hx M hMx hM1
          rcases ArchimedeanOrderedField.arch (ofNatR (R := Q) M / ε + 1) with ⟨N, hN⟩
          refine ⟨N, fun m n hm hn => ?_⟩
          -- For m, n ≥ N, both lo m and lo n are in [lo N, hi N], so |lo m - lo n| ≤ hi N - lo N = M / 2^N < ε!
          have hlo_in : ∀ k, N ≤ k → (bisectPair x M N).1 ≤ (bisectPair x M k).1 ∧
                                      (bisectPair x M k).1 ≤ (bisectPair x M N).2 := by
            intro k hk
            have hm := bisectPair_mono x M N k hk
            exact ⟨hm.1, OrderedField.le_trans (hinv k).2.1 hm.2⟩
          have h1 := hlo_in m hm
          have h2 := hlo_in n hn
          have hdiff_le : absQ ((bisectPair x M m).1 - (bisectPair x M n).1) ≤
                          (bisectPair x M N).2 - (bisectPair x M N).1 := by
            rw [absQ_le_iff]
            constructor
            · have h := add_le_add_r h1.1 (neg_le_neg_r h2.2)
              have hL : (bisectPair x M N).1 + -(bisectPair x M N).2 = -((bisectPair x M N).2 - (bisectPair x M N).1) := by
                simp only [OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]; ac_rfl
              rw [hL, ← OrderedField.sub_eq_add_neg] at h; exact h
            · have h := add_le_add_r h1.2 (neg_le_neg_r h2.1)
              rw [← OrderedField.sub_eq_add_neg, ← OrderedField.sub_eq_add_neg] at h; exact h
          rw [(hinv N).2.2.1] at hdiff_le
          have hlt_eps : ofNatR (R := Q) M / ofNatR (2 ^ N) < ε := by
            have h2N := ofNatR_pos (R := Q) (n := 2 ^ N) (Nat.pow_pos (by decide))
            have hpowN : ∀ q : Nat, q ≤ 2 ^ q := by
              intro q; induction q with
              | zero => decide
              | succ q' ihq => rw [Nat.pow_succ]; have : 1 ≤ 2 ^ q' := Nat.pow_pos (by decide); omega
            have hlt1 : ofNatR (R := Q) M / ε < ofNatR (2 ^ N) := by
              have h0 : ofNatR (R := Q) M / ε < ofNatR (R := Q) M / ε + 1 := by
                have h := add_lt_add_left_r (OrderedField.zero_lt_one (R := Q)) (ofNatR (R := Q) M / ε)
                rw [add_zero_r] at h; exact h
              exact lt_of_lt_of_le_r h0 (OrderedField.le_trans hN (ofNatR_mono (hpowN N)))
            have hmul := mul_lt_mul_of_pos_right_r hlt1 hε
            rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hε)] at hmul
            have hdiv := mul_lt_mul_of_pos_right_r hmul (div_pos_r OrderedField.zero_lt_one h2N)
            have eL : ofNatR (R := Q) M * ((1 : Q) / ofNatR (2 ^ N)) = ofNatR M / ofNatR (2 ^ N) := by
              apply mul_left_cancel_r (ne_of_gt_r h2N)
              rw [OrderedField.mul_comm (ofNatR (2 ^ N)) (ofNatR M / _), OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2N)]
              calc ofNatR (2 ^ N) * (ofNatR M * ((1 : Q) / ofNatR (2 ^ N)))
                  = (((1 : Q) / ofNatR (2 ^ N)) * ofNatR (2 ^ N)) * ofNatR M := by ac_rfl
                _ = ofNatR M := by rw [OrderedField.div_mul_cancel 1 _ (ne_of_gt_r h2N), OrderedField.one_mul]
            have eR : (ofNatR (R := Q) (2 ^ N) * ε) * ((1 : Q) / ofNatR (2 ^ N)) = ε := by
              calc (ofNatR (R := Q) (2 ^ N) * ε) * ((1 : Q) / ofNatR (2 ^ N))
                  = (((1 : Q) / ofNatR (2 ^ N)) * ofNatR (2 ^ N)) * ε := by ac_rfl
                _ = ε := by rw [OrderedField.div_mul_cancel 1 _ (ne_of_gt_r h2N), OrderedField.one_mul]
            rw [eL, eR] at hdiv; exact hdiv
          exact lt_of_le_of_lt_r hdiff_le hlt_eps }
  else 0

theorem Real.sqrt_nonneg (x : Real) : (0 : Real) ≤ Real.sqrt x := by
  unfold Real.sqrt
  by_cases hx : (0 : Real) ≤ x
  · simp only [hx, ↓reduceDIte]
    let harch := ArchimedeanOrderedField.arch x
    let M := Classical.choose harch + 1
    have hinv := bisectPair_inv x hx M (OrderedField.le_trans (Classical.choose_spec harch) (ofNatR_mono (by omega))) (by omega)
    change CauchySeq.le (CauchySeq.const 0) _
    intro ε hε; refine ⟨0, fun k _ => ?_⟩
    change (0 : Q) ≤ (bisectPair x M k).1 + ε
    exact OrderedField.le_trans (hinv k).1 (by
      have h := OrderedField.add_le_add_left (le_of_lt_r hε) (bisectPair x M k).1
      rw [add_zero_r] at h; exact h)
  · simp only [hx, ↓reduceDIte]; exact OrderedField.le_refl 0

theorem Real.sqrt_mul_self {x : Real} (hx : (0 : Real) ≤ x) : Real.sqrt x * Real.sqrt x = x := by
  unfold Real.sqrt
  simp only [hx, ↓reduceDIte]
  let harch := ArchimedeanOrderedField.arch x
  let M := Classical.choose harch + 1
  have hinv := bisectPair_inv x hx M (OrderedField.le_trans (Classical.choose_spec harch) (ofNatR_mono (by omega))) (by omega)
  let s_seq : CauchySeq :=
    { seq := fun k => (bisectPair x M k).1
      cauchy := by
        intro ε hε
        rcases ArchimedeanOrderedField.arch (ofNatR (R := Q) M / ε + 1) with ⟨N, hN⟩
        refine ⟨N, fun m n hm hn => ?_⟩
        have hlo_in : ∀ k, N ≤ k → (bisectPair x M N).1 ≤ (bisectPair x M k).1 ∧
                                    (bisectPair x M k).1 ≤ (bisectPair x M N).2 := by
          intro k hk
          have hm := bisectPair_mono x M N k hk
          exact ⟨hm.1, OrderedField.le_trans (hinv k).2.1 hm.2⟩
        have h1 := hlo_in m hm; have h2 := hlo_in n hn
        have hdiff_le : absQ ((bisectPair x M m).1 - (bisectPair x M n).1) ≤ (bisectPair x M N).2 - (bisectPair x M N).1 := by
          rw [absQ_le_iff]; constructor
          · have h := add_le_add_r h1.1 (neg_le_neg_r h2.2)
            have hL : (bisectPair x M N).1 + -(bisectPair x M N).2 = -((bisectPair x M N).2 - (bisectPair x M N).1) := by
              simp only [OrderedField.sub_eq_add_neg, neg_add_r, neg_neg_r]; ac_rfl
            rw [hL, ← OrderedField.sub_eq_add_neg] at h; exact h
          · have h := add_le_add_r h1.2 (neg_le_neg_r h2.1)
            rw [← OrderedField.sub_eq_add_neg, ← OrderedField.sub_eq_add_neg] at h; exact h
        rw [(hinv N).2.2.1] at hdiff_le
        have h2N := ofNatR_pos (R := Q) (n := 2 ^ N) (Nat.pow_pos (by decide))
        have hpowN : ∀ q : Nat, q ≤ 2 ^ q := by
          intro q; induction q with
          | zero => decide
          | succ q' ihq => rw [Nat.pow_succ]; have : 1 ≤ 2 ^ q' := Nat.pow_pos (by decide); omega
        have hlt1 : ofNatR (R := Q) M / ε < ofNatR (2 ^ N) := by
          have h0 : ofNatR (R := Q) M / ε < ofNatR (R := Q) M / ε + 1 := by
            have h := add_lt_add_left_r (OrderedField.zero_lt_one (R := Q)) (ofNatR (R := Q) M / ε)
            rw [add_zero_r] at h; exact h
          exact lt_of_lt_of_le_r h0 (OrderedField.le_trans hN (ofNatR_mono (hpowN N)))
        have hmul := mul_lt_mul_of_pos_right_r hlt1 hε
        rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hε)] at hmul
        have hdiv := mul_lt_mul_of_pos_right_r hmul (div_pos_r OrderedField.zero_lt_one h2N)
        have eL : ofNatR (R := Q) M * ((1 : Q) / ofNatR (2 ^ N)) = ofNatR M / ofNatR (2 ^ N) := by
          apply mul_left_cancel_r (ne_of_gt_r h2N)
          rw [OrderedField.mul_comm (ofNatR (2 ^ N)) (ofNatR M / _), OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2N)]
          calc ofNatR (2 ^ N) * (ofNatR M * ((1 : Q) / ofNatR (2 ^ N)))
              = (((1 : Q) / ofNatR (2 ^ N)) * ofNatR (2 ^ N)) * ofNatR M := by ac_rfl
            _ = ofNatR M := by rw [OrderedField.div_mul_cancel 1 _ (ne_of_gt_r h2N), OrderedField.one_mul]
        have eR : (ofNatR (R := Q) (2 ^ N) * ε) * ((1 : Q) / ofNatR (2 ^ N)) = ε := by
          calc (ofNatR (R := Q) (2 ^ N) * ε) * ((1 : Q) / ofNatR (2 ^ N))
              = (((1 : Q) / ofNatR (2 ^ N)) * ofNatR (2 ^ N)) * ε := by ac_rfl
            _ = ε := by rw [OrderedField.div_mul_cancel 1 _ (ne_of_gt_r h2N), OrderedField.one_mul]
        rw [eL, eR] at hdiv
        exact lt_of_le_of_lt_r hdiff_le hdiv }
  -- Show s^2 ≤ x and x ≤ s^2!
  let sR : Real := Quotient.mk cauchySetoid s_seq
  have hle_s : ∀ k : Nat, Real.ofQ (bisectPair x M k).1 ≤ sR := by
    intro k; change CauchySeq.le (CauchySeq.const (bisectPair x M k).1) s_seq
    intro ε hε; refine ⟨k, fun n hn => ?_⟩
    change (bisectPair x M k).1 ≤ (bisectPair x M n).1 + ε
    exact OrderedField.le_trans (bisectPair_mono x M k n hn).1 (by
      have h := OrderedField.add_le_add_left (le_of_lt_r hε) (bisectPair x M n).1
      rw [add_zero_r] at h; exact h)
  have hs_le : ∀ k : Nat, sR ≤ Real.ofQ (bisectPair x M k).2 := by
    intro k; change CauchySeq.le s_seq (CauchySeq.const (bisectPair x M k).2)
    intro ε hε; refine ⟨k, fun n hn => ?_⟩
    change (bisectPair x M n).1 ≤ (bisectPair x M k).2 + ε
    exact OrderedField.le_trans (OrderedField.le_trans (hinv n).2.1 (bisectPair_mono x M k n hn).2) (by
      have h := OrderedField.add_le_add_left (le_of_lt_r hε) (bisectPair x M k).2
      rw [add_zero_r] at h; exact h)
  -- For every k: lo k ≤ sR ≤ hi k and lo k^2 ≤ x ≤ hi k^2, and hi k - lo k = M / 2^k, hi k ≤ M.
  -- So |sR^2 - x| ≤ hi k^2 - lo k^2 = (hi k + lo k)(hi k - lo k) ≤ 2 M^2 / 2^k → 0!
  have hs_nonneg : (0 : Real) ≤ sR :=
    OrderedField.le_trans (Real.ofQ_le_iff.mpr (hinv 0).1) (hle_s 0)
  have hdiff_bound : ∀ k : Nat,
      sR * sR - x ≤ Real.ofQ (ofNatR (2 * M * M) / ofNatR (2 ^ k)) ∧
      x - sR * sR ≤ Real.ofQ (ofNatR (2 * M * M) / ofNatR (2 ^ k)) := by
    intro k
    have hlo_le_M : (bisectPair x M k).1 ≤ ofNatR M :=
      OrderedField.le_trans (hinv k).2.1 (bisectPair_mono x M 0 k (Nat.zero_le k)).2
    have hhi_le_M : (bisectPair x M k).2 ≤ ofNatR M :=
      (bisectPair_mono x M 0 k (Nat.zero_le k)).2
    have hsq_diff : (bisectPair x M k).2 * (bisectPair x M k).2 - (bisectPair x M k).1 * (bisectPair x M k).1 ≤
                    ofNatR (2 * M * M) / ofNatR (2 ^ k) := by
      have hfac : (bisectPair x M k).2 * (bisectPair x M k).2 - (bisectPair x M k).1 * (bisectPair x M k).1 =
                  ((bisectPair x M k).2 + (bisectPair x M k).1) * ((bisectPair x M k).2 - (bisectPair x M k).1) := by
        rw [right_distrib_r, left_distrib_sub, left_distrib_sub]
        simp only [OrderedField.sub_eq_add_neg]
        let A := (bisectPair x M k).2; let B := (bisectPair x M k).1
        calc A * A + -(B * B)
            = (B * A + -(A * B)) + (A * A + -(B * B)) := by rw [OrderedField.mul_comm B A, OrderedField.add_neg_cancel, OrderedField.zero_add]
          _ = (A * A + -(A * B)) + (B * A + -(B * B)) := by ac_rfl
      rw [hfac, (hinv k).2.2.1]
      have hsum_le : (bisectPair x M k).2 + (bisectPair x M k).1 ≤ ofNatR (2 * M) := by
        have h := add_le_add_r hhi_le_M hlo_le_M
        have h2M : ofNatR (R := Q) M + ofNatR M = ofNatR (2 * M) := by
          rw [← ofNatR_add]; congr 1; omega
        rw [h2M] at h; exact h
      have h2k := ofNatR_pos (R := Q) (n := 2 ^ k) (Nat.pow_pos (by decide))
      have hm := mul_le_mul_of_nonneg_right_r hsum_le (le_of_lt_r (div_pos_r (ofNatR_pos (n := M) (by omega)) h2k))
      apply OrderedField.le_trans hm
      have heq : ofNatR (R := Q) (2 * M) * (ofNatR M / ofNatR (2 ^ k)) = ofNatR (2 * M * M) / ofNatR (2 ^ k) := by
        apply mul_left_cancel_r (ne_of_gt_r h2k)
        rw [OrderedField.mul_comm (ofNatR (2 ^ k)) (_ / _), OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2k),
            ofNatR_mul (2 * M) M]
        calc ofNatR (2 ^ k) * (ofNatR (2 * M) * (ofNatR M / ofNatR (2 ^ k)))
            = ofNatR (2 * M) * ((ofNatR M / ofNatR (2 ^ k)) * ofNatR (2 ^ k)) := by ac_rfl
          _ = ofNatR (2 * M) * ofNatR M := by rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2k)]
      rw [heq]; exact OrderedField.le_refl _
    have hlo_sq_le_s : Real.ofQ ((bisectPair x M k).1 * (bisectPair x M k).1) ≤ sR * sR := by
      rw [Real.ofQ_mul]
      exact OrderedField.le_trans
        (mul_le_mul_of_nonneg_left_r (hle_s k) (Real.ofQ_le_iff.mpr (hinv k).1))
        (mul_le_mul_of_nonneg_right_r (hle_s k) hs_nonneg)
    have hs_le_hi_sq : sR * sR ≤ Real.ofQ ((bisectPair x M k).2 * (bisectPair x M k).2) := by
      rw [Real.ofQ_mul]
      exact OrderedField.le_trans
        (mul_le_mul_of_nonneg_left_r (hs_le k) hs_nonneg)
        (mul_le_mul_of_nonneg_right_r (hs_le k) (Real.ofQ_le_iff.mpr (OrderedField.le_trans (hinv k).1 (hinv k).2.1)))
    have hofQ_sub : ∀ a b : Q, Real.ofQ a - Real.ofQ b = Real.ofQ (a - b) := by
      intro a b; apply Quotient.sound; exact CauchySeq.equiv_refl _
    constructor
    · have h1 : sR * sR - x ≤ Real.ofQ ((bisectPair x M k).2 * (bisectPair x M k).2) -
                              Real.ofQ ((bisectPair x M k).1 * (bisectPair x M k).1) := by
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
        exact add_le_add_r hs_le_hi_sq (neg_le_neg_r (hinv k).2.2.2.1)
      rw [hofQ_sub] at h1
      exact OrderedField.le_trans h1 (Real.ofQ_le_iff.mpr hsq_diff)
    · have h1 : x - sR * sR ≤ Real.ofQ ((bisectPair x M k).2 * (bisectPair x M k).2) -
                              Real.ofQ ((bisectPair x M k).1 * (bisectPair x M k).1) := by
        rw [OrderedField.sub_eq_add_neg, OrderedField.sub_eq_add_neg]
        exact add_le_add_r (hinv k).2.2.2.2 (neg_le_neg_r hlo_sq_le_s)
      rw [hofQ_sub] at h1
      exact OrderedField.le_trans h1 (Real.ofQ_le_iff.mpr hsq_diff)
  -- Conclude sR * sR = x by Archimedean property!
  have hzero_of_all_le : ∀ z : Real, (∀ k : Nat, z ≤ Real.ofQ (ofNatR (2 * M * M) / ofNatR (2 ^ k))) → z ≤ 0 := by
    intro z hz
    apply Classical.byContradiction; intro hnot
    have hz_pos : (0 : Real) < z := lt_of_not_le_r hnot
    rcases ArchimedeanOrderedField.arch (ofNatR (R := Real) (2 * M * M) / z + 1) with ⟨K, hK⟩
    have hpowK : ∀ q : Nat, q ≤ 2 ^ q := by
      intro q; induction q with
      | zero => decide
      | succ q' ihq => rw [Nat.pow_succ]; have : 1 ≤ 2 ^ q' := Nat.pow_pos (by decide); omega
    have hlt1 : ofNatR (R := Real) (2 * M * M) / z < ofNatR (2 ^ K) := by
      have h0 : ofNatR (R := Real) (2 * M * M) / z < ofNatR (R := Real) (2 * M * M) / z + 1 := by
        have h := add_lt_add_left_r (OrderedField.zero_lt_one (R := Real)) (ofNatR (R := Real) (2 * M * M) / z)
        rw [add_zero_r] at h; exact h
      exact lt_of_lt_of_le_r h0 (OrderedField.le_trans hK (ofNatR_mono (hpowK K)))
    have h2K_R := ofNatR_pos (R := Real) (n := 2 ^ K) (Nat.pow_pos (by decide))
    have h2K_Q := ofNatR_pos (R := Q) (n := 2 ^ K) (Nat.pow_pos (by decide))
    have hofQ_div : Real.ofQ (ofNatR (2 * M * M) / ofNatR (2 ^ K)) = ofNatR (R := Real) (2 * M * M) / ofNatR (2 ^ K) := by
      apply mul_left_cancel_r (ne_of_gt_r h2K_R)
      rw [OrderedField.mul_comm (ofNatR (2 ^ K)) (_ / _), OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2K_R),
          Real.ofQ_ofNat, Real.ofQ_ofNat, ← Real.ofQ_mul, OrderedField.mul_comm (ofNatR (R := Q) (2 ^ K)),
          OrderedField.div_mul_cancel _ _ (ne_of_gt_r h2K_Q)]
    have hzk := hz K
    rw [hofQ_div, le_div_iff_r h2K_R] at hzk
    have hmul := mul_lt_mul_of_pos_right_r hlt1 hz_pos
    rw [OrderedField.div_mul_cancel _ _ (ne_of_gt_r hz_pos), OrderedField.mul_comm (ofNatR (2 ^ K)) z] at hmul
    exact not_le_of_lt_r hmul hzk
  have h1 : sR * sR ≤ x := by
    have h := hzero_of_all_le (sR * sR - x) (fun k => (hdiff_bound k).1)
    have h2 := add_le_add_right_r h x
    rw [OrderedField.zero_add, OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        neg_add_cancel_r, add_zero_r] at h2; exact h2
  have h2 : x ≤ sR * sR := by
    have h := hzero_of_all_le (x - sR * sR) (fun k => (hdiff_bound k).2)
    have h3 := add_le_add_right_r h (sR * sR)
    rw [OrderedField.zero_add, OrderedField.sub_eq_add_neg, OrderedField.add_assoc,
        neg_add_cancel_r, add_zero_r] at h3; exact h3
  exact OrderedField.le_antisymm h1 h2

end CauchyReals

/-! ## Section 9: Main Theorem — Exact Resolution of Question 5 (Csáki & Földes 2024) -/

/-- Stenlund's Condition (iii) from Theorem 15 of Csáki & Földes (Entropy 2024, 26(12), 1082):
    `sup_{n ≥ 0} √n · sup_{N ≥ n} ∑_{m=n}^N (P(C_2(2m+2) = 0) - P(C_2(2m+1) = 0)) < ∞`. -/
def satisfiesConditionIII (p : Int → Real) : Prop :=
  ∃ B : Real, ∀ n N : Nat, n ≤ N →
    Real.sqrt (ofNatR n) * partialSum p n N ≤ B

private theorem sqrt_nat_bounds (n : Nat) (hn : 1 ≤ n) :
    ofNatR (R := Real) (Nat.sqrt n) ≤ Real.sqrt (ofNatR n) ∧
    Real.sqrt (ofNatR n) ≤ ((1 : Real) + 1) * ofNatR (Nat.sqrt n) := by
  let s := Nat.sqrt n
  have hs_pos : 1 ≤ s := by
    dsimp [s]; by_cases h0 : Nat.sqrt n = 0
    · have hlt := Nat.lt_succ_sqrt n; rw [h0] at hlt; omega
    · omega
  have h1 : s * s ≤ n := Nat.sqrt_le n
  have h2 : n ≤ (2 * s) * (2 * s) := by
    have hlt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have hle : s + 1 ≤ 2 * s := by omega
    have hsq : (s + 1) * (s + 1) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul hle hle
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hsq)
  have hsq_eq := Real.sqrt_mul_self (ofNatR_nonneg (R := Real) n)
  have hsq_nonneg := Real.sqrt_nonneg (ofNatR n)
  constructor
  · apply Classical.byContradiction; intro hnot
    have hlt := lt_of_not_le_r hnot
    have hm : Real.sqrt (ofNatR n) * Real.sqrt (ofNatR n) < ofNatR (R := Real) s * ofNatR s := by
      have ha := mul_le_mul_of_nonneg_left_r (le_of_lt_r hlt) hsq_nonneg
      have hb := mul_lt_mul_of_pos_right_r hlt (ofNatR_pos (n := s) (by omega))
      exact lt_of_le_of_lt_r ha hb
    rw [hsq_eq, ← ofNatR_mul] at hm
    exact not_le_of_lt_r hm (ofNatR_mono h1)
  · apply Classical.byContradiction; intro hnot
    have hlt := lt_of_not_le_r hnot
    have h2s_pos : (0 : Real) < ((1 : Real) + 1) * ofNatR s := mul_pos_r two_pos_r (ofNatR_pos (n := s) (by omega))
    have hm : (((1 : Real) + 1) * ofNatR s) * (((1 : Real) + 1) * ofNatR s) <
              Real.sqrt (ofNatR n) * Real.sqrt (ofNatR n) := by
      have ha := mul_lt_mul_of_pos_left_r hlt h2s_pos
      have hb := mul_le_mul_of_nonneg_right_r (le_of_lt_r hlt) hsq_nonneg
      exact lt_of_lt_of_le_r ha hb
    have h2eq : ((1 : Real) + 1) * ofNatR (R := Real) s = ofNatR (2 * s) := by
      rw [ofNatR_mul]; simp [ofNatR, OrderedField.zero_add]
    rw [hsq_eq, h2eq, ← ofNatR_mul] at hm
    exact not_le_of_lt_r hm (ofNatR_mono h2)

/-- **Main Theorem (Complete Resolution of Question 5 & Remark 5 of Csáki & Földes 2024)**:
    For any anisotropic random walk on `Z^2` whose vertical transition probabilities
    `p : Int → Real` satisfy `0 < ω ≤ p j ≤ 1/2` for all `j : Int` (Condition (ii) of Theorem 15),
    Stenlund's Condition (iii) holds if and only if the vertical Markov chain `C_2` is aperiodic,
    i.e., `∃ k : Int, p k < 1/2`. -/
theorem question5_equivalence
    (p : Int → Real)
    (hp_le : ∀ j : Int, p j ≤ (1 : Real) / ((1 : Real) + 1))
    (hp_omega : ∃ ω : Real, (0 : Real) < ω ∧ ∀ j : Int, ω ≤ p j) :
    satisfiesConditionIII p ↔ ∃ k : Int, p k < (1 : Real) / ((1 : Real) + 1) := by
  rw [← question5_equivalence_arch p hp_le hp_omega]
  constructor
  · rintro ⟨B, hB⟩
    have hB' : ∃ B' : Real, (0 : Real) ≤ B' ∧ B ≤ B' := by
      rcases OrderedField.le_total (0 : Real) B with h | h
      · exact ⟨B, h, OrderedField.le_refl B⟩
      · exact ⟨0, OrderedField.le_refl 0, h⟩
    rcases hB' with ⟨B', hB'0, hBB'⟩
    refine ⟨B', fun n N hnN => ?_⟩
    cases n with
    | zero =>
      have h0 : Nat.sqrt 0 = 0 := by decide
      rw [h0, ofNatR, zero_mul_r]; exact hB'0
    | succ n' =>
      rcases OrderedField.le_total 0 (partialSum p (n' + 1) N) with hps | hps
      · have hsq := (sqrt_nat_bounds (n' + 1) (by omega)).1
        exact OrderedField.le_trans (mul_le_mul_of_nonneg_right_r hsq hps)
          (OrderedField.le_trans (hB (n' + 1) N hnN) hBB')
      · have hle0 : ofNatR (R := Real) (Nat.sqrt (n' + 1)) * partialSum p (n' + 1) N ≤ 0 := by
          have h := mul_le_mul_of_nonneg_left_r hps (ofNatR_nonneg (Nat.sqrt (n' + 1)))
          rw [mul_zero_r] at h; exact h
        exact OrderedField.le_trans hle0 hB'0
  · rintro ⟨B, hB⟩
    have hB' : ∃ B' : Real, (0 : Real) ≤ B' ∧ B ≤ B' := by
      rcases OrderedField.le_total (0 : Real) B with h | h
      · exact ⟨B, h, OrderedField.le_refl B⟩
      · exact ⟨0, OrderedField.le_refl 0, h⟩
    rcases hB' with ⟨B', hB'0, hBB'⟩
    refine ⟨((1 : Real) + 1) * B', fun n N hnN => ?_⟩
    cases n with
    | zero =>
      have h0 : Real.sqrt (ofNatR 0) = 0 := by
        have hsq := Real.sqrt_mul_self (OrderedField.le_refl (0 : Real))
        have hnn := Real.sqrt_nonneg (0 : Real)
        apply Classical.byContradiction; intro hne
        have hpos : (0 : Real) < Real.sqrt 0 := lt_of_not_le_r (fun h => hne (OrderedField.le_antisymm h hnn))
        exact ne_of_gt_r (mul_pos_r hpos hpos) hsq
      rw [h0, zero_mul_r]
      exact OrderedField.mul_nonneg (le_of_lt_r two_pos_r) hB'0
    | succ n' =>
      rcases OrderedField.le_total 0 (partialSum p (n' + 1) N) with hps | hps
      · have hsq := (sqrt_nat_bounds (n' + 1) (by omega)).2
        have h1 := mul_le_mul_of_nonneg_right_r hsq hps
        rw [OrderedField.mul_assoc] at h1
        have h2 := mul_le_mul_of_nonneg_left_r (OrderedField.le_trans (hB (n' + 1) N hnN) hBB') (le_of_lt_r two_pos_r)
        exact OrderedField.le_trans h1 h2
      · have hle0 : Real.sqrt (ofNatR (n' + 1)) * partialSum p (n' + 1) N ≤ 0 := by
          have h := mul_le_mul_of_nonneg_left_r hps (Real.sqrt_nonneg (ofNatR (n' + 1)))
          rw [mul_zero_r] at h; exact h
        exact OrderedField.le_trans hle0 (OrderedField.mul_nonneg (le_of_lt_r two_pos_r) hB'0)

/-- Corollary for Theorem 15 of Csáki & Földes (2024):
    Under Condition (ii) (`0 < ω ≤ p j ≤ 1/2`), aperiodicity (`∃ k0, p k0 < 1/2`)
    automatically implies Stenlund's Condition (iii). -/
theorem theorem15_conditionIII_of_aperiodic
    (p : Int → Real)
    (hp_le : ∀ j : Int, p j ≤ (1 : Real) / ((1 : Real) + 1))
    (ω : Real) (hω_pos : (0 : Real) < ω) (hω_le : ∀ j : Int, ω ≤ p j)
    (k0 : Int) (hk0_lt : p k0 < (1 : Real) / ((1 : Real) + 1)) :
    satisfiesConditionIII p :=
  (question5_equivalence p hp_le ⟨ω, hω_pos, hω_le⟩).mpr ⟨k0, hk0_lt⟩

end AnisotropicRW

#print axioms AnisotropicRW.question5_equivalence
#print axioms AnisotropicRW.theorem15_conditionIII_of_aperiodic
#print axioms AnisotropicRW.question5_equivalence_arch
