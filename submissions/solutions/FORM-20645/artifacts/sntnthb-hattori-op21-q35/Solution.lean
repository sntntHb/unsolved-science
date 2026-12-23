/-
  Complete Negative Resolution of Open Problem 2.1 (Eqs. (28)-(33) and (35))
  from Tetsuya Hattori, "Open problems to an infinite system of quasi-linear
  partial differential equations with non-local terms",
  RIMS Kokyuroku Vol. 1952 (2015), pp. 9-16.

  Pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

set_option autoImplicit false

namespace HattoriOpenProblem21

/-- Standard axioms of an Archimedean ordered field (e.g., the real numbers). -/
structure OrderedArchField where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  -- Additive abelian group
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  -- Multiplicative commutative monoid + distributive law + inverses
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  -- Linear order
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  -- Order compatibility
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  -- Archimedean property
  archimedean : ∀ x, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

namespace OrderedArchField

variable (F : OrderedArchField)

def sub (a b : F.R) : F.R := F.add a (F.neg b)
def div (a b : F.R) : F.R := F.mul a (F.inv b)
def ofNat : Nat → F.R
  | 0 => F.zero
  | n + 1 => F.add (ofNat n) F.one

def two : F.R := F.add F.one F.one

def pow2 : Nat → F.R
  | 0 => F.one
  | n + 1 => F.mul (F.two) (pow2 n)

noncomputable def minR (a b : F.R) : F.R :=
  @ite _ (F.le a b) (Classical.propDecidable _) a b

noncomputable def maxR (a b : F.R) : F.R :=
  @ite _ (F.le a b) (Classical.propDecidable _) b a

theorem add_zero (a : F.R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : F.R) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one (a : F.R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : F.R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : F.R} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F.R} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact F.add_left_cancel h

theorem mul_zero (a : F.R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.add_zero, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (a : F.R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_neg (a : F.R) : F.neg (F.neg a) = a := by
  have h : F.add (F.neg a) (F.neg (F.neg a)) = F.add (F.neg a) a := by
    rw [F.add_right_neg, F.add_left_neg]
  exact F.add_left_cancel h

theorem neg_zero : F.neg F.zero = F.zero := by
  have h : F.add F.zero (F.neg F.zero) = F.add F.zero F.zero := by
    rw [F.add_right_neg, F.add_zero]
  exact F.add_left_cancel h

theorem mul_neg (a b : F.R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← F.left_distrib, F.add_right_neg, F.mul_zero, F.add_right_neg]
  exact F.add_left_cancel h

theorem neg_mul (a b : F.R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem sub_self (a : F.R) : F.sub a a = F.zero := F.add_right_neg a

theorem sub_zero (a : F.R) : F.sub a F.zero = a := by
  unfold sub; rw [F.neg_zero, F.add_zero]

theorem sub_add_cancel (a b : F.R) : F.add (F.sub a b) b = a := by
  unfold sub; rw [F.add_assoc, F.add_left_neg, F.add_zero]

theorem add_sub_cancel (a b : F.R) : F.sub (F.add a b) b = a := by
  unfold sub; rw [F.add_assoc, F.add_right_neg, F.add_zero]

theorem sub_sub_self_cancel (a b : F.R) : F.sub a (F.sub a b) = b := by
  have h : F.add (F.sub a (F.sub a b)) (F.sub a b) = F.add b (F.sub a b) := by
    rw [F.sub_add_cancel, F.add_comm b, F.sub_add_cancel]
  exact F.add_right_cancel h

theorem add_le_add_right {a b : F.R} (h : F.le a b) (c : F.R) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : F.R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ (F.add b c) _ (F.add_le_add_right h1 c) (F.add_le_add_left c d b h2)

theorem le_of_add_le_add_left {a b c : F.R} (h : F.le (F.add c a) (F.add c b)) : F.le a b := by
  have h1 := F.add_le_add_left _ _ (F.neg c) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem sub_nonneg_of_le {a b : F.R} (h : F.le a b) : F.le F.zero (F.sub b a) := by
  have h1 := F.add_le_add_right h (F.neg a)
  rw [F.add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : F.R} (h : F.le F.zero (F.sub b a)) : F.le a b := by
  have h1 := F.add_le_add_right h a
  rw [F.zero_add, F.sub_add_cancel] at h1
  exact h1

theorem sub_le_sub {a b c d : F.R} (h1 : F.le a b) (h2 : F.le d c) :
    F.le (F.sub a c) (F.sub b d) := by
  have hneg : F.le (F.neg c) (F.neg d) := by
    have h3 := F.add_le_add_left d c (F.neg c) h2
    rw [F.add_left_neg] at h3
    have h4 := F.add_le_add_right h3 (F.neg d)
    rw [F.add_assoc, F.add_right_neg, F.add_zero, F.zero_add] at h4
    exact h4
  exact F.add_le_add h1 hneg

theorem le_of_lt {a b : F.R} (h : F.lt a b) : F.le a b := (F.lt_iff_le_not_le a b).mp h |>.1

theorem not_le_of_lt {a b : F.R} (h : F.lt a b) : ¬ F.le b a := (F.lt_iff_le_not_le a b).mp h |>.2

theorem lt_of_not_le {a b : F.R} (h : ¬ F.le b a) : F.lt a b := by
  rw [F.lt_iff_le_not_le]
  cases F.le_total a b with
  | inl hab => exact ⟨hab, h⟩
  | inr hba => exact absurd hba h

theorem ne_of_lt {a b : F.R} (h : F.lt a b) : a ≠ b := by
  intro heq; subst heq; exact (F.not_le_of_lt h) (F.le_refl a)

theorem ne_of_gt {a b : F.R} (h : F.lt b a) : a ≠ b :=
  fun heq => F.ne_of_lt h heq.symm

theorem lt_of_le_of_lt {a b c : F.R} (h1 : F.le a b) (h2 : F.lt b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.le_trans a b c h1 (F.le_of_lt h2), ?_⟩
  intro hca
  exact F.not_le_of_lt h2 (F.le_trans c a b hca h1)

theorem lt_of_lt_of_le {a b c : F.R} (h1 : F.lt a b) (h2 : F.le b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.le_trans a b c (F.le_of_lt h1) h2, ?_⟩
  intro hca
  exact F.not_le_of_lt h1 (F.le_trans b c a h2 hca)

theorem lt_trans {a b c : F.R} (h1 : F.lt a b) (h2 : F.lt b c) : F.lt a c :=
  F.lt_of_le_of_lt (F.le_of_lt h1) h2

theorem add_lt_add_left {a b : F.R} (h : F.lt a b) (c : F.R) : F.lt (F.add c a) (F.add c b) := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.add_le_add_left a b c (F.le_of_lt h), ?_⟩
  intro hba
  exact F.not_le_of_lt h (F.le_of_add_le_add_left hba)

theorem add_lt_add_right {a b : F.R} (h : F.lt a b) (c : F.R) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left h c

theorem zero_lt_one : F.lt F.zero F.one := by
  cases F.le_total F.zero F.one with
  | inl h =>
    rw [F.lt_iff_le_not_le]
    refine ⟨h, ?_⟩
    intro h1
    exact F.zero_ne_one (F.le_antisymm F.zero F.one h h1)
  | inr h =>
    -- If 1 ≤ 0, then 0 ≤ -1, so 0 ≤ (-1)*(-1) = 1, contradiction
    have hneg1 : F.le F.zero (F.neg F.one) := by
      have h1 := F.add_le_add_right h (F.neg F.one)
      rw [F.add_right_neg, F.zero_add] at h1
      exact h1
    have hsq := F.mul_nonneg _ _ hneg1 hneg1
    rw [F.neg_mul, F.mul_neg, F.neg_neg, F.one_mul] at hsq
    exact absurd (F.le_antisymm F.zero F.one hsq h) F.zero_ne_one

theorem zero_le_one : F.le F.zero F.one := F.le_of_lt F.zero_lt_one

theorem zero_lt_two : F.lt F.zero F.two := by
  unfold two
  have h1 := F.add_lt_add_left F.zero_lt_one F.one
  rw [F.add_zero] at h1
  exact F.lt_trans F.zero_lt_one h1

theorem mul_le_mul_of_nonneg_left {a b c : F.R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  have hsub := F.sub_nonneg_of_le h
  have hm := F.mul_nonneg c (F.sub b a) hc hsub
  unfold sub at hm
  rw [F.left_distrib, F.mul_neg] at hm
  exact F.le_of_sub_nonneg hm

theorem mul_le_mul_of_nonneg_right {a b c : F.R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : F.R} (ha : F.lt F.zero a) (hb : F.lt F.zero b) : F.lt F.zero (F.mul a b) := by
  have hnn := F.mul_nonneg a b (F.le_of_lt ha) (F.le_of_lt hb)
  rw [F.lt_iff_le_not_le]
  refine ⟨hnn, ?_⟩
  intro hle
  have h0 : F.mul a b = F.zero := F.le_antisymm _ _ hle hnn
  have ha0 : a ≠ F.zero := F.ne_of_gt ha
  have hb0 : b = F.zero := by
    have h1 := congrArg (F.mul (F.inv a)) h0
    rw [F.mul_zero, ← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha0, F.one_mul] at h1
    exact h1
  exact F.ne_of_gt hb hb0

theorem inv_pos {a : F.R} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  apply F.lt_of_not_le
  intro hle
  have hneg : F.le F.zero (F.neg (F.inv a)) := by
    have h1 := F.add_le_add_right hle (F.neg (F.inv a))
    rw [F.add_right_neg, F.zero_add] at h1
    exact h1
  have hm := F.mul_nonneg a (F.neg (F.inv a)) (F.le_of_lt ha) hneg
  rw [F.mul_neg, F.mul_inv_cancel a (F.ne_of_gt ha)] at hm
  have h1 := F.add_le_add_right hm F.one
  rw [F.zero_add, F.add_left_neg] at h1
  exact F.not_le_of_lt F.zero_lt_one h1

theorem mul_lt_mul_of_pos_left {a b c : F.R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul c a) (F.mul c b) := by
  have hle := F.mul_le_mul_of_nonneg_left (F.le_of_lt h) (F.le_of_lt hc)
  rw [F.lt_iff_le_not_le]
  refine ⟨hle, ?_⟩
  intro hge
  have heq : F.mul c a = F.mul c b := F.le_antisymm _ _ hle hge
  have h1 := congrArg (F.mul (F.inv c)) heq
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv c) c, F.mul_inv_cancel c (F.ne_of_gt hc),
      F.one_mul, F.one_mul] at h1
  exact F.ne_of_lt h h1

theorem mul_lt_mul_of_pos_right {a b c : F.R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_lt_mul_of_pos_left h hc

theorem div_pos {a b : F.R} (ha : F.lt F.zero a) (hb : F.lt F.zero b) : F.lt F.zero (F.div a b) :=
  F.mul_pos ha (F.inv_pos hb)

theorem div_nonneg {a b : F.R} (ha : F.le F.zero a) (hb : F.lt F.zero b) :
    F.le F.zero (F.div a b) :=
  F.mul_nonneg a (F.inv b) ha (F.le_of_lt (F.inv_pos hb))

theorem div_mul_cancel {a b : F.R} (hb : b ≠ F.zero) : F.mul (F.div a b) b = a := by
  unfold div
  rw [F.mul_assoc, F.mul_comm (F.inv b) b, F.mul_inv_cancel b hb, F.mul_one]

theorem mul_div_cancel {a b : F.R} (hb : b ≠ F.zero) : F.div (F.mul a b) b = a := by
  unfold div
  rw [F.mul_assoc, F.mul_inv_cancel b hb, F.mul_one]

theorem div_le_div_of_nonneg_right {a b c : F.R} (h : F.le a b) (hc : F.lt F.zero c) :
    F.le (F.div a c) (F.div b c) :=
  F.mul_le_mul_of_nonneg_right h (F.le_of_lt (F.inv_pos hc))

theorem le_div_iff_mul_le {a b c : F.R} (hc : F.lt F.zero c) :
    F.le a (F.div b c) ↔ F.le (F.mul a c) b := by
  constructor
  · intro h
    have h1 := F.mul_le_mul_of_nonneg_right h (F.le_of_lt hc)
    rw [F.div_mul_cancel (F.ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := F.mul_le_mul_of_nonneg_right h (F.le_of_lt (F.inv_pos hc))
    rw [F.mul_assoc, F.mul_inv_cancel c (F.ne_of_gt hc), F.mul_one] at h1
    exact h1

theorem div_le_iff_le_mul {a b c : F.R} (hc : F.lt F.zero c) :
    F.le (F.div a c) b ↔ F.le a (F.mul b c) := by
  constructor
  · intro h
    have h1 := F.mul_le_mul_of_nonneg_right h (F.le_of_lt hc)
    rw [F.div_mul_cancel (F.ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := F.mul_le_mul_of_nonneg_right h (F.le_of_lt (F.inv_pos hc))
    rw [F.mul_assoc, F.mul_inv_cancel c (F.ne_of_gt hc), F.mul_one] at h1
    exact h1

theorem pow2_pos (n : Nat) : F.lt F.zero (F.pow2 n) := by
  induction n with
  | zero => exact F.zero_lt_one
  | succ k ih => exact F.mul_pos F.zero_lt_two ih

theorem one_le_pow2 (n : Nat) : F.le F.one (F.pow2 n) := by
  induction n with
  | zero => exact F.le_refl F.one
  | succ k ih =>
    change F.le F.one (F.mul (F.add F.one F.one) (F.pow2 k))
    rw [F.right_distrib, F.one_mul]
    have h1 : F.le F.one (F.add (F.pow2 k) F.zero) := by rw [F.add_zero]; exact ih
    exact F.le_trans _ _ _ h1 (F.add_le_add_left F.zero (F.pow2 k) (F.pow2 k) (F.le_of_lt (F.pow2_pos k)))

theorem ofNat_lt_pow2 (n : Nat) : F.lt (F.ofNat n) (F.pow2 n) := by
  induction n with
  | zero => exact F.zero_lt_one
  | succ k ih =>
    change F.lt (F.add (F.ofNat k) F.one) (F.mul (F.add F.one F.one) (F.pow2 k))
    rw [F.right_distrib, F.one_mul]
    have h1 := F.add_lt_add_right ih F.one
    have h2 := F.add_le_add_left F.one (F.pow2 k) (F.pow2 k) (F.one_le_pow2 k)
    exact F.lt_of_lt_of_le h1 h2

theorem ofNat_eq_rec (n : Nat) :
    F.ofNat n = Nat.rec F.zero (fun _ acc => F.add acc F.one) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [ofNat, ih]

theorem eq_zero_of_le_div_pow2 {x B : F.R} (hx : F.le F.zero x)
    (h : ∀ n : Nat, F.le x (F.div B (F.pow2 n))) : x = F.zero := by
  cases F.le_total x F.zero with
  | inl hxz => exact F.le_antisymm x F.zero hxz hx
  | inr _ =>
    by_cases hx0 : x = F.zero
    · exact hx0
    · exfalso
      have hpos : F.lt F.zero x := by
        rw [F.lt_iff_le_not_le]
        exact ⟨hx, fun hle => hx0 (F.le_antisymm x F.zero hle hx)⟩
      obtain ⟨n, hn⟩ := F.archimedean (F.div B x)
      rw [← F.ofNat_eq_rec] at hn
      have hlt : F.lt (F.div B x) (F.pow2 n) := F.lt_trans hn (F.ofNat_lt_pow2 n)
      have hmul := F.mul_lt_mul_of_pos_right hlt hpos
      rw [F.div_mul_cancel hx0] at hmul
      have hle := (F.le_div_iff_mul_le (F.pow2_pos n)).mp (h n)
      rw [F.mul_comm] at hle
      exact F.not_le_of_lt hmul hle

theorem exists_nat_mul_ge {T d : F.R} (hd : F.lt F.zero d) :
    ∃ N : Nat, F.le T (F.mul (F.ofNat N) d) := by
  obtain ⟨N, hN⟩ := F.archimedean (F.div T d)
  rw [← F.ofNat_eq_rec] at hN
  refine ⟨N, ?_⟩
  have h1 := F.mul_le_mul_of_nonneg_right (F.le_of_lt hN) (F.le_of_lt hd)
  rw [F.div_mul_cancel (F.ne_of_gt hd)] at h1
  exact h1

theorem minR_le_left (a b : F.R) : F.le (F.minR a b) a := by
  unfold minR
  split
  · exact F.le_refl a
  · rename_i h
    cases F.le_total a b with
    | inl hab => exact absurd hab h
    | inr hba => exact hba

theorem minR_le_right (a b : F.R) : F.le (F.minR a b) b := by
  unfold minR
  split
  · assumption
  · exact F.le_refl b

theorem le_minR {c a b : F.R} (ha : F.le c a) (hb : F.le c b) : F.le c (F.minR a b) := by
  unfold minR
  split
  · exact ha
  · exact hb

theorem le_maxR_left (a b : F.R) : F.le a (F.maxR a b) := by
  unfold maxR
  split
  · assumption
  · exact F.le_refl a

theorem le_maxR_right (a b : F.R) : F.le b (F.maxR a b) := by
  unfold maxR
  split
  · exact F.le_refl b
  · rename_i h
    cases F.le_total a b with
    | inl hab => exact absurd hab h
    | inr hba => exact hba

theorem maxR_le {a b c : F.R} (ha : F.le a c) (hb : F.le b c) : F.le (F.maxR a b) c := by
  unfold maxR
  split
  · exact hb
  · exact ha

theorem minR_lt_pos {a b : F.R} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.minR a b) := by
  unfold minR
  split
  · exact ha
  · exact hb

end OrderedArchField

/--
  Minimal textbook axioms of real analysis with Lebesgue integration on [a, b]
  and the exponential function:
  - Archimedean ordered field R
  - exp satisfying exp(0) = 1 and 0 ≤ 1 - exp(-x) ≤ x for x ≥ 0
  - Integral operator `int a b g` satisfying constant integration, monotonicity,
    domain additivity, non-negative scaling, and Tonelli's inequality.
-/
structure LebesgueAnalysisModel extends OrderedArchField where
  exp : R → R
  exp_zero : exp zero = one
  one_sub_exp_neg_nonneg : ∀ x, le zero x → le zero (toOrderedArchField.sub one (exp (neg x)))
  one_sub_exp_neg_le : ∀ x, le zero x → le (toOrderedArchField.sub one (exp (neg x))) x
  int : R → R → (R → R) → R
  int_const : ∀ a b c, le a b → int a b (fun _ => c) = mul c (toOrderedArchField.sub b a)
  int_mono : ∀ a b g1 g2, le a b →
    (∀ x, le a x → le x b → le (g1 x) (g2 x)) →
    le (int a b g1) (int a b g2)
  int_split : ∀ a c b g, le a c → le c b →
    int a b g = add (int a c g) (int c b g)
  int_scale : ∀ a b c g, le a b → le zero c →
    int a b (fun x => mul c (g x)) = mul c (int a b g)
  tonelli_le : ∀ a1 b1 a2 b2 (K : R → R → R),
    le a1 b1 → le a2 b2 →
    (∀ z, le a1 z → le z b1 → ∀ a, le a2 a → le a b2 → le zero (K z a)) →
    le (int a1 b1 (fun z => int a2 b2 (fun a => K z a)))
       (int a2 b2 (fun a => int a1 b1 (fun z => K z a)))

namespace LebesgueAnalysisModel

variable (M : LebesgueAnalysisModel)

theorem int_self (a : M.R) (g : M.R → M.R) : M.int a a g = M.zero := by
  have h := M.int_split a a a g (M.le_refl a) (M.le_refl a)
  have h1 : M.add (M.int a a g) M.zero = M.add (M.int a a g) (M.int a a g) := by
    rw [M.add_zero]; exact h
  exact (M.add_left_cancel h1).symm

theorem int_nonneg {a b : M.R} {g : M.R → M.R} (hab : M.le a b)
    (hg : ∀ x, M.le a x → M.le x b → M.le M.zero (g x)) :
    M.le M.zero (M.int a b g) := by
  have h1 := M.int_mono a b (fun _ => M.zero) g hab hg
  rw [M.int_const a b M.zero hab, M.zero_mul] at h1
  exact h1

theorem int_zero {a b : M.R} {g : M.R → M.R} (hab : M.le a b)
    (hg : ∀ x, M.le a x → M.le x b → g x = M.zero) :
    M.int a b g = M.zero := by
  have hlo : M.le M.zero (M.int a b g) :=
    M.int_nonneg hab (fun x hax hxb => by rw [hg x hax hxb]; exact M.le_refl M.zero)
  have hhi : M.le (M.int a b g) M.zero := by
    have h1 := M.int_mono a b g (fun _ => M.zero) hab
      (fun x hax hxb => by rw [hg x hax hxb]; exact M.le_refl M.zero)
    rw [M.int_const a b M.zero hab, M.zero_mul] at h1
    exact h1
  exact M.le_antisymm _ _ hhi hlo

theorem int_const_le {a b c : M.R} {g : M.R → M.R} (hab : M.le a b)
    (hg : ∀ x, M.le a x → M.le x b → M.le (g x) c) :
    M.le (M.int a b g) (M.mul c (M.sub b a)) := by
  have h1 := M.int_mono a b g (fun _ => c) hab hg
  rw [M.int_const a b c hab] at h1
  exact h1

/-- If `g ≤ c` on `(p, q)` and `g ≤ 0` outside `(p, q)`, then `∫_a^b g ≤ c * (q - p)`. -/
theorem int_indicator_le {a b p q c : M.R} {g : M.R → M.R}
    (hab : M.le a b) (hpq : M.le p q) (hc : M.le M.zero c)
    (hin : ∀ x, M.le a x → M.le x b → M.lt p x → M.lt x q → M.le (g x) c)
    (hout : ∀ x, M.le a x → M.le x b → ¬ (M.lt p x ∧ M.lt x q) → M.le (g x) M.zero) :
    M.le (M.int a b g) (M.mul c (M.sub q p)) := by
  let p' := M.maxR a (M.minR b p)
  let q' := M.maxR a (M.minR b q)
  have hap' : M.le a p' := M.le_maxR_left a (M.minR b p)
  have hq'b : M.le q' b := M.maxR_le hab (M.minR_le_left b q)
  have hp'q' : M.le p' q' := by
    apply M.maxR_le
    · exact M.le_maxR_left a (M.minR b q)
    · apply M.le_trans _ (M.minR b q) _ _ (M.le_maxR_right a (M.minR b q))
      exact M.le_minR (M.minR_le_left b p) (M.le_trans _ p _ (M.minR_le_right b p) hpq)
  have hp'b : M.le p' b := M.le_trans p' q' b hp'q' hq'b
  have hsplit1 := M.int_split a p' b g hap' hp'b
  have hsplit2 := M.int_split p' q' b g hp'q' hq'b
  -- Part 1: ∫_a^{p'} g ≤ 0
  have hpart1 : M.le (M.int a p' g) M.zero := by
    cases M.le_total p a with
    | inl hpa =>
      have hp'a : p' = a := M.le_antisymm _ _ (M.maxR_le (M.le_refl a) (M.le_trans _ p _ (M.minR_le_right b p) hpa)) hap'
      rw [hp'a, M.int_self]
      exact M.le_refl M.zero
    | inr hap =>
      have hp'p : M.le p' p := M.maxR_le hap (M.minR_le_right b p)
      have h1 := M.int_const_le hap' (c := M.zero) (g := g) (fun x hax hxp' => by
        apply hout x hax (M.le_trans x p' b hxp' hp'b)
        intro ⟨hpx, _⟩
        exact M.not_le_of_lt hpx (M.le_trans x p' p hxp' hp'p))
      rw [M.zero_mul] at h1
      exact h1
  -- Part 3: ∫_{q'}^b g ≤ 0
  have hpart3 : M.le (M.int q' b g) M.zero := by
    cases M.le_total b q with
    | inl hbq =>
      have hq'eq : q' = b := by
        apply M.le_antisymm _ _ hq'b
        exact M.le_trans b (M.minR b q) q' (M.le_minR (M.le_refl b) hbq) (M.le_maxR_right a (M.minR b q))
      rw [hq'eq, M.int_self]
      exact M.le_refl M.zero
    | inr hqb =>
      have hqq' : M.le q q' :=
        M.le_trans q (M.minR b q) q' (M.le_minR hqb (M.le_refl q)) (M.le_maxR_right a (M.minR b q))
      have h1 := M.int_const_le hq'b (c := M.zero) (g := g) (fun x hq'x hxb => by
        apply hout x (M.le_trans a q' x (M.le_trans a p' q' hap' hp'q') hq'x) hxb
        intro ⟨_, hxq⟩
        exact M.not_le_of_lt hxq (M.le_trans q q' x hqq' hq'x))
      rw [M.zero_mul] at h1
      exact h1
  -- Part 2: ∫_{p'}^{q'} g ≤ c * (q' - p') ≤ c * (q - p)
  have hpart2 : M.le (M.int p' q' g) (M.mul c (M.sub q p)) := by
    have hle_c : ∀ x, M.le p' x → M.le x q' → M.le (g x) c := by
      intro x hp'x hxq'
      have hax := M.le_trans a p' x hap' hp'x
      have hxb := M.le_trans x q' b hxq' hq'b
      by_cases hcond : M.lt p x ∧ M.lt x q
      · exact hin x hax hxb hcond.1 hcond.2
      · exact M.le_trans _ M.zero _ (hout x hax hxb hcond) hc
    have h1 := M.int_const_le hp'q' hle_c
    -- Show q' - p' ≤ q - p
    have hdiff : M.le (M.sub q' p') (M.sub q p) := by
      cases M.le_total p a with
      | inl hpa =>
        cases M.le_total q a with
        | inl hqa =>
          have hq'a : q' = a := M.le_antisymm _ _ (M.maxR_le (M.le_refl a) (M.le_trans _ q _ (M.minR_le_right b q) hqa)) (M.le_maxR_left a _)
          have hp'a : p' = a := M.le_antisymm _ _ (M.maxR_le (M.le_refl a) (M.le_trans _ p _ (M.minR_le_right b p) hpa)) hap'
          rw [hq'a, hp'a, M.sub_self]
          exact M.sub_nonneg_of_le hpq
        | inr haq =>
          have hq'q : M.le q' q := M.maxR_le haq (M.minR_le_right b q)
          exact M.sub_le_sub hq'q (M.le_trans p a p' hpa hap')
      | inr hap =>
        cases M.le_total b p with
        | inl hbp =>
          have hp'b' : p' = b := M.le_antisymm _ _ hp'b
            (M.le_trans b (M.minR b p) p' (M.le_minR (M.le_refl b) hbp) (M.le_maxR_right a _))
          have hq'b' : q' = b := M.le_antisymm _ _ hq'b (hp'b' ▸ hp'q')
          rw [hq'b', hp'b', M.sub_self]
          exact M.sub_nonneg_of_le hpq
        | inr hpb =>
          have hp'eq : p' = p := by
            apply M.le_antisymm _ _ (M.maxR_le hap (M.minR_le_right b p))
            exact M.le_trans p (M.minR b p) p' (M.le_minR hpb (M.le_refl p)) (M.le_maxR_right a _)
          have haq : M.le a q := M.le_trans a p q hap hpq
          have hq'q : M.le q' q := M.maxR_le haq (M.minR_le_right b q)
          rw [hp'eq]
          exact M.sub_le_sub hq'q (M.le_refl p)
    exact M.le_trans _ _ _ h1 (M.mul_le_mul_of_nonneg_left hdiff hc)
  -- Combine all three parts
  rw [hsplit1, hsplit2]
  have h23 := M.add_le_add hpart2 hpart3
  rw [M.add_zero] at h23
  have h123 := M.add_le_add hpart1 h23
  rw [M.zero_add] at h123
  exact h123

end LebesgueAnalysisModel

/--
  Parameter profile for Hattori's Open Problem 2.1 (Section 2.1, eqs. (28)-(32)):
  - δ ∈ (0, 1/2), T > 0
  - A(a) > 0 and w*(a) ≥ 0 for a ∈ [δ, 1]
  - M_W = ∫_δ^1 w*(a) da (finite, condition (32))
  - f : R → R satisfying (30): f(x) = 0 for x ≤ 0, and 0 ≤ f(x) ≤ 1 everywhere.
-/
structure HattoriProfile (M : LebesgueAnalysisModel) where
  delta : M.R
  T : M.R
  A : M.R → M.R
  wStar : M.R → M.R
  f : M.R → M.R
  delta_pos : M.lt M.zero delta
  delta_lt_half : M.lt (M.add delta delta) M.one
  T_pos : M.lt M.zero T
  A_pos : ∀ a, M.le delta a → M.le a M.one → M.lt M.zero (A a)
  wStar_nonneg : ∀ a, M.le delta a → M.le a M.one → M.le M.zero (wStar a)
  f_zero_of_nonpos : ∀ x, M.le x M.zero → f x = M.zero
  f_nonneg : ∀ x, M.le M.zero (f x)
  f_le_one : ∀ x, M.le (f x) M.one

namespace HattoriProfile

variable {M : LebesgueAnalysisModel} (P : HattoriProfile M)

theorem delta_le_one : M.le P.delta M.one := by
  have h1 : M.le P.delta (M.add P.delta P.delta) := by
    have h := M.add_le_add_left M.zero P.delta P.delta (M.le_of_lt P.delta_pos)
    rw [M.add_zero] at h
    exact h
  exact M.le_trans _ _ _ h1 (M.le_of_lt P.delta_lt_half)

/-- Total evaporation mass M_W = ∫_δ^1 w_a^* da from condition (32). -/
def M_W : M.R := M.int P.delta M.one P.wStar

theorem M_W_nonneg : M.le M.zero P.M_W :=
  M.int_nonneg P.delta_le_one P.wStar_nonneg

/--
  Kernel integrand in eq. (25) under choices (28)-(31):
  K_θ(t, z, a) = 1_{a - δ ≤ z < a} * (1 - exp(-w*(a) * ∫_0^t f((θ(z, u) - a) / A(a)) du)).
-/
noncomputable def kernel (θ : M.R → M.R → M.R) (t z a : M.R) : M.R :=
  @ite _ (M.le (M.sub a P.delta) z ∧ M.lt z a) (Classical.propDecidable _)
    (M.sub M.one (M.exp (M.neg (M.mul (P.wStar a)
      (M.int M.zero t (fun u => P.f (M.div (M.sub (θ z u) a) (P.A a))))))))
    M.zero

/--
  The exact fixed-point operator G(θ)((y0, 0), t) from eq. (25) with (28)-(31):
  G(θ)(y0, t) = y0 + (1/δ) ∫_{y0}^1 (∫_δ^1 K_θ(t, z, a) da) dz.
-/
noncomputable def G (θ : M.R → M.R → M.R) (y0 t : M.R) : M.R :=
  M.add y0 (M.div
    (M.int y0 M.one (fun z => M.int P.delta M.one (fun a => P.kernel θ t z a)))
    P.delta)

theorem kernel_nonneg (θ : M.R → M.R → M.R) {t z a : M.R}
    (ht : M.le M.zero t) (ha1 : M.le P.delta a) (ha2 : M.le a M.one) :
    M.le M.zero (P.kernel θ t z a) := by
  unfold kernel
  split
  · apply M.one_sub_exp_neg_nonneg
    apply M.mul_nonneg (P.wStar a) _ (P.wStar_nonneg a ha1 ha2)
    exact M.int_nonneg ht (fun u _ _ => P.f_nonneg _)
  · exact M.le_refl M.zero

theorem G_ge_id (θ : M.R → M.R → M.R) {y0 t : M.R}
    (hy1 : M.le y0 M.one) (ht : M.le M.zero t) :
    M.le y0 (P.G θ y0 t) := by
  unfold G
  have h1 : M.le M.zero (M.div
      (M.int y0 M.one (fun z => M.int P.delta M.one (fun a => P.kernel θ t z a))) P.delta) := by
    apply M.div_nonneg _ P.delta_pos
    apply M.int_nonneg hy1
    intro z _ _
    exact M.int_nonneg P.delta_le_one (fun a ha1 ha2 => P.kernel_nonneg θ ht ha1 ha2)
  have h2 := M.add_le_add_left M.zero _ y0 h1
  rw [M.add_zero] at h2
  exact h2

/--
  Core Contraction Bound:
  Suppose on [0, 1] × [0, t_k], θ(z, u) ≤ z (e.g. θ(z, u) = z),
  and on [0, 1] × [t_k, t], θ(z, u) - z ≤ B (with B ≥ 0).
  Then for every y0 ∈ [0, 1] and s ∈ [t_k, t]:
    G(θ)(y0, s) - y0 ≤ (M_W / δ) * (s - t_k) * B.
-/
theorem step_bound (θ : M.R → M.R → M.R) {tk t B : M.R}
    (htk0 : M.le M.zero tk) (_htkt : M.le tk t) (hB : M.le M.zero B)
    (hprev : ∀ z, M.le M.zero z → M.le z M.one → ∀ u, M.le M.zero u → M.le u tk →
      M.le (θ z u) z)
    (hcur : ∀ z, M.le M.zero z → M.le z M.one → ∀ u, M.le tk u → M.le u t →
      M.le (M.sub (θ z u) z) B) :
    ∀ y0, M.le M.zero y0 → M.le y0 M.one → ∀ s, M.le tk s → M.le s t →
      M.le (M.sub (P.G θ y0 s) y0) (M.mul (M.div P.M_W P.delta) (M.mul (M.sub s tk) B)) := by
  intro y0 hy00 hy01 s htks hst
  have hs0 : M.le M.zero s := M.le_trans M.zero tk s htk0 htks
  have hstk_nn : M.le M.zero (M.sub s tk) := M.sub_nonneg_of_le htks
  have hGsub : M.sub (P.G θ y0 s) y0 =
      M.div (M.int y0 M.one (fun z => M.int P.delta M.one (fun a => P.kernel θ s z a))) P.delta := by
    unfold G
    rw [M.add_comm, M.add_sub_cancel]
  rw [hGsub]
  let U : M.R → M.R → M.R := fun z a =>
    @ite _ (M.lt (M.sub a B) z ∧ M.lt z a) (Classical.propDecidable _)
      (M.mul (P.wStar a) (M.sub s tk)) M.zero
  have hU_nonneg : ∀ z, M.le y0 z → M.le z M.one → ∀ a, M.le P.delta a → M.le a M.one →
      M.le M.zero (U z a) := by
    intro z _ _ a ha1 ha2
    dsimp only [U]
    split
    · exact M.mul_nonneg _ _ (P.wStar_nonneg a ha1 ha2) hstk_nn
    · exact M.le_refl M.zero
  have hK_le_U : ∀ z, M.le y0 z → M.le z M.one → ∀ a, M.le P.delta a → M.le a M.one →
      M.le (P.kernel θ s z a) (U z a) := by
    intro z hy0z hz1 a ha1 ha2
    have hz0 : M.le M.zero z := M.le_trans M.zero y0 z hy00 hy0z
    have hAa : M.lt M.zero (P.A a) := P.A_pos a ha1 ha2
    unfold kernel
    split
    · rename_i hsupp
      have hint_prev : M.int M.zero tk (fun u => P.f (M.div (M.sub (θ z u) a) (P.A a))) = M.zero := by
        apply M.int_zero htk0
        intro u hu0 hutk
        apply P.f_zero_of_nonpos
        have hle_a : M.le (θ z u) a := M.le_trans _ z _ (hprev z hz0 hz1 u hu0 hutk) (M.le_of_lt hsupp.2)
        have hsub_le : M.le (M.sub (θ z u) a) M.zero := by
          have h1 := M.add_le_add_right hle_a (M.neg a)
          rw [M.add_right_neg] at h1
          exact h1
        have hdiv := M.div_le_div_of_nonneg_right hsub_le hAa
        unfold OrderedArchField.div at hdiv
        rw [M.zero_mul] at hdiv
        exact hdiv
      by_cases hwin : M.lt (M.sub a B) z
      · have hUeq : U z a = M.mul (P.wStar a) (M.sub s tk) := by
          dsimp only [U]
          split
          · rfl
          · rename_i h; exact absurd ⟨hwin, hsupp.2⟩ h
        rw [hUeq]
        have hint_split := M.int_split M.zero tk s (fun u => P.f (M.div (M.sub (θ z u) a) (P.A a))) htk0 htks
        have hint_cur_le : M.le (M.int tk s (fun u => P.f (M.div (M.sub (θ z u) a) (P.A a)))) (M.sub s tk) := by
          have h1 := M.int_const_le htks (c := M.one)
            (g := fun u => P.f (M.div (M.sub (θ z u) a) (P.A a)))
            (fun u _ _ => P.f_le_one _)
          rw [M.one_mul] at h1
          exact h1
        have hint_tot_le : M.le (M.int M.zero s (fun u => P.f (M.div (M.sub (θ z u) a) (P.A a)))) (M.sub s tk) := by
          rw [hint_split, hint_prev, M.zero_add]
          exact hint_cur_le
        have hint_tot_nn : M.le M.zero (M.int M.zero s (fun u => P.f (M.div (M.sub (θ z u) a) (P.A a)))) :=
          M.int_nonneg hs0 (fun u _ _ => P.f_nonneg _)
        have hexp_nn := M.mul_nonneg _ _ (P.wStar_nonneg a ha1 ha2) hint_tot_nn
        have h1 := M.one_sub_exp_neg_le _ hexp_nn
        have h2 := M.mul_le_mul_of_nonneg_left hint_tot_le (P.wStar_nonneg a ha1 ha2)
        exact M.le_trans _ _ _ h1 h2
      · have hzaB : M.le z (M.sub a B) := by
          cases M.le_total z (M.sub a B) with
          | inl h => exact h
          | inr h =>
            by_cases heq : z = M.sub a B
            · rw [heq]; exact M.le_refl _
            · exfalso; apply hwin
              rw [M.lt_iff_le_not_le]
              exact ⟨h, fun hle => heq (M.le_antisymm _ _ hle h)⟩
        have hint_cur : M.int tk s (fun u => P.f (M.div (M.sub (θ z u) a) (P.A a))) = M.zero := by
          apply M.int_zero htks
          intro u htku hus
          apply P.f_zero_of_nonpos
          have h1 := hcur z hz0 hz1 u htku (M.le_trans u s t hus hst)
          have h2 : M.le (θ z u) (M.add B z) := by
            have h3 := M.add_le_add_right h1 z
            rw [M.sub_add_cancel] at h3
            exact h3
          have h3 : M.le (M.add B z) a := by
            have h4 := M.add_le_add_left z (M.sub a B) B hzaB
            rw [M.add_comm B (M.sub a B), M.sub_add_cancel] at h4
            exact h4
          have hle_a : M.le (θ z u) a := M.le_trans _ _ _ h2 h3
          have hsub_le : M.le (M.sub (θ z u) a) M.zero := by
            have h4 := M.add_le_add_right hle_a (M.neg a)
            rw [M.add_right_neg] at h4
            exact h4
          have hdiv := M.div_le_div_of_nonneg_right hsub_le hAa
          unfold OrderedArchField.div at hdiv
          rw [M.zero_mul] at hdiv
          exact hdiv
        have hint_tot : M.int M.zero s (fun u => P.f (M.div (M.sub (θ z u) a) (P.A a))) = M.zero := by
          rw [M.int_split M.zero tk s _ htk0 htks, hint_prev, hint_cur, M.zero_add]
        rw [hint_tot, M.mul_zero, M.neg_zero, M.exp_zero, M.sub_self]
        exact hU_nonneg z hy0z hz1 a ha1 ha2
    · exact hU_nonneg z hy0z hz1 a ha1 ha2
  have hstep1 : M.le (M.int y0 M.one (fun z => M.int P.delta M.one (fun a => P.kernel θ s z a)))
                     (M.int y0 M.one (fun z => M.int P.delta M.one (fun a => U z a))) := by
    apply M.int_mono y0 M.one _ _ hy01
    intro z hy0z hz1
    exact M.int_mono P.delta M.one _ _ P.delta_le_one (fun a ha1 ha2 => hK_le_U z hy0z hz1 a ha1 ha2)
  have hstep2 : M.le (M.int y0 M.one (fun z => M.int P.delta M.one (fun a => U z a)))
                     (M.int P.delta M.one (fun a => M.int y0 M.one (fun z => U z a))) :=
    M.tonelli_le y0 M.one P.delta M.one U hy01 P.delta_le_one hU_nonneg
  have hstep3 : M.le (M.int P.delta M.one (fun a => M.int y0 M.one (fun z => U z a)))
                     (M.int P.delta M.one (fun a => M.mul (M.mul (M.sub s tk) B) (P.wStar a))) := by
    apply M.int_mono P.delta M.one _ _ P.delta_le_one
    intro a ha1 ha2
    have haB_le_a : M.le (M.sub a B) a := by
      have h1 := M.add_le_add_left M.zero B (M.sub a B) hB
      rw [M.add_zero, M.sub_add_cancel] at h1
      exact h1
    have hcoeff_nn : M.le M.zero (M.mul (P.wStar a) (M.sub s tk)) :=
      M.mul_nonneg _ _ (P.wStar_nonneg a ha1 ha2) hstk_nn
    have hinner := M.int_indicator_le hy01 haB_le_a hcoeff_nn (g := fun z => U z a)
      (fun z _ _ hlo hhi => by
        dsimp only [U]; split
        · exact M.le_refl _
        · rename_i h; exact absurd ⟨hlo, hhi⟩ h)
      (fun z _ _ hnot => by
        dsimp only [U]; split
        · rename_i h; exact absurd h hnot
        · exact M.le_refl _)
    rw [M.sub_sub_self_cancel] at hinner
    have hrearr : M.mul (M.mul (P.wStar a) (M.sub s tk)) B =
                  M.mul (M.mul (M.sub s tk) B) (P.wStar a) := by
      rw [M.mul_assoc, M.mul_comm (P.wStar a)]
    rw [hrearr] at hinner
    exact hinner
  have hstep4 : M.int P.delta M.one (fun a => M.mul (M.mul (M.sub s tk) B) (P.wStar a)) =
                M.mul P.M_W (M.mul (M.sub s tk) B) := by
    rw [M.int_scale P.delta M.one _ P.wStar P.delta_le_one (M.mul_nonneg _ _ hstk_nn hB)]
    rw [M.mul_comm]
    rfl
  have hcomb : M.le (M.int y0 M.one (fun z => M.int P.delta M.one (fun a => P.kernel θ s z a)))
                    (M.mul P.M_W (M.mul (M.sub s tk) B)) := by
    rw [← hstep4]
    exact M.le_trans _ _ _ hstep1 (M.le_trans _ _ _ hstep2 hstep3)
  have hdiv := M.div_le_div_of_nonneg_right hcomb P.delta_pos
  have hrearr2 : M.div (M.mul P.M_W (M.mul (M.sub s tk) B)) P.delta =
                 M.mul (M.div P.M_W P.delta) (M.mul (M.sub s tk) B) := by
    unfold OrderedArchField.div
    rw [M.mul_assoc, M.mul_comm (M.mul (M.sub s tk) B) (M.inv P.delta), ← M.mul_assoc]
  rw [hrearr2] at hdiv
  exact hdiv

/-- Time step Δt = δ / (2 * (M_W + 1)) > 0, giving contraction factor ≤ 1/2. -/
def stepSize : M.R := M.div P.delta (M.mul M.two (M.add P.M_W M.one))

theorem stepSize_pos : M.lt M.zero P.stepSize := by
  unfold stepSize
  apply M.div_pos P.delta_pos
  apply M.mul_pos M.zero_lt_two
  exact M.lt_of_lt_of_le M.zero_lt_one (by
    have h := M.add_le_add_right P.M_W_nonneg M.one
    rw [M.zero_add] at h
    exact h)

theorem contraction_factor_le_half {dt : M.R} (hdt : M.le dt P.stepSize) :
    M.le (M.mul (M.div P.M_W P.delta) dt) (M.div M.one M.two) := by
  have hMW_div_nn : M.le M.zero (M.div P.M_W P.delta) := M.div_nonneg P.M_W_nonneg P.delta_pos
  have h1 := M.mul_le_mul_of_nonneg_left hdt hMW_div_nn
  have hdenom_pos : M.lt M.zero (M.mul M.two (M.add P.M_W M.one)) :=
    M.mul_pos M.zero_lt_two (M.lt_of_lt_of_le M.zero_lt_one (by
      have h := M.add_le_add_right P.M_W_nonneg M.one; rw [M.zero_add] at h; exact h))
  have hsimp : M.mul (M.div P.M_W P.delta) P.stepSize =
               M.div P.M_W (M.mul M.two (M.add P.M_W M.one)) := by
    unfold stepSize OrderedArchField.div
    rw [M.mul_assoc, ← M.mul_assoc (M.inv P.delta) P.delta,
        M.mul_comm (M.inv P.delta) P.delta, M.mul_inv_cancel P.delta (M.ne_of_gt P.delta_pos),
        M.one_mul]
  rw [hsimp] at h1
  have h2 : M.le (M.div P.M_W (M.mul M.two (M.add P.M_W M.one))) (M.div M.one M.two) := by
    rw [M.div_le_iff_le_mul hdenom_pos]
    have hrhs : M.mul (M.div M.one M.two) (M.mul M.two (M.add P.M_W M.one)) =
                M.add P.M_W M.one := by
      rw [← M.mul_assoc, M.div_mul_cancel (M.ne_of_gt M.zero_lt_two), M.one_mul]
    rw [hrhs]
    have h := M.add_le_add_left M.zero M.one P.M_W M.zero_le_one
    rw [M.add_zero] at h
    exact h
  exact M.le_trans _ _ _ h1 h2

/--
  Single-step propagation: if θ is a fixed point of G bounded by θ(z, u) - z ≤ B0,
  and θ(z, u) = z on [0, 1] × [0, tk], then θ(z, u) = z on [0, 1] × [0, t]
  for any t ∈ [tk, T] with t - tk ≤ stepSize.
-/
theorem propagate_zero (θ : M.R → M.R → M.R) {tk t B0 : M.R}
    (htk0 : M.le M.zero tk) (htkt : M.le tk t) (htT : M.le t P.T)
    (hstep : M.le (M.sub t tk) P.stepSize)
    (hB0 : M.le M.zero B0)
    (hfix : ∀ y0, M.le M.zero y0 → M.le y0 M.one → ∀ s, M.le M.zero s → M.le s P.T →
      θ y0 s = P.G θ y0 s)
    (hbound : ∀ z, M.le M.zero z → M.le z M.one → ∀ u, M.le tk u → M.le u t →
      M.le (M.sub (θ z u) z) B0)
    (hprev : ∀ z, M.le M.zero z → M.le z M.one → ∀ u, M.le M.zero u → M.le u tk →
      θ z u = z) :
    ∀ z, M.le M.zero z → M.le z M.one → ∀ u, M.le M.zero u → M.le u t → θ z u = z := by
  have hdecay : ∀ n : Nat, ∀ z, M.le M.zero z → M.le z M.one → ∀ u, M.le tk u → M.le u t →
      M.le (M.sub (θ z u) z) (M.div B0 (M.pow2 n)) := by
    intro n
    induction n with
    | zero =>
      intro z hz0 hz1 u htku hut
      change M.le (M.sub (θ z u) z) (M.div B0 M.one)
      have hdiv1 : M.div B0 M.one = B0 := by
        have h := M.mul_div_cancel (a := B0) (b := M.one) (M.ne_of_gt M.zero_lt_one)
        rw [M.mul_one] at h
        exact h
      rw [hdiv1]
      exact hbound z hz0 hz1 u htku hut
    | succ m ih =>
      intro z hz0 hz1 u htku hut
      have hBn_nn : M.le M.zero (M.div B0 (M.pow2 m)) := M.div_nonneg hB0 (M.pow2_pos m)
      have hsb := P.step_bound θ htk0 htkt hBn_nn
        (fun z' hz'0 hz'1 u' hu'0 hu'tk => by rw [hprev z' hz'0 hz'1 u' hu'0 hu'tk]; exact M.le_refl z')
        ih z hz0 hz1 u htku hut
      have hu0 : M.le M.zero u := M.le_trans M.zero tk u htk0 htku
      have huT : M.le u P.T := M.le_trans u t P.T hut htT
      rw [← hfix z hz0 hz1 u hu0 huT] at hsb
      have hdt_le : M.le (M.sub u tk) P.stepSize :=
        M.le_trans _ (M.sub t tk) _ (M.sub_le_sub hut (M.le_refl tk)) hstep
      have hcf := P.contraction_factor_le_half hdt_le
      have hmul : M.le (M.mul (M.div P.M_W P.delta) (M.mul (M.sub u tk) (M.div B0 (M.pow2 m))))
                       (M.mul (M.div M.one M.two) (M.div B0 (M.pow2 m))) := by
        rw [← M.mul_assoc]
        exact M.mul_le_mul_of_nonneg_right hcf hBn_nn
      have hpow : M.mul (M.div M.one M.two) (M.div B0 (M.pow2 m)) = M.div B0 (M.pow2 (m + 1)) := by
        change M.mul (M.div M.one M.two) (M.div B0 (M.pow2 m)) = M.div B0 (M.mul M.two (M.pow2 m))
        have h2pos := M.zero_lt_two
        have hppos := M.pow2_pos m
        have h2p_ne : M.mul M.two (M.pow2 m) ≠ M.zero := M.ne_of_gt (M.mul_pos h2pos hppos)
        have hmul_eq : M.mul (M.mul (M.div M.one M.two) (M.div B0 (M.pow2 m))) (M.mul M.two (M.pow2 m)) =
                       M.mul (M.div B0 (M.mul M.two (M.pow2 m))) (M.mul M.two (M.pow2 m)) := by
          rw [M.div_mul_cancel h2p_ne]
          calc M.mul (M.mul (M.div M.one M.two) (M.div B0 (M.pow2 m))) (M.mul M.two (M.pow2 m))
              = M.mul (M.mul (M.div M.one M.two) M.two) (M.mul (M.div B0 (M.pow2 m)) (M.pow2 m)) := by
                rw [M.mul_assoc, ← M.mul_assoc (M.div B0 (M.pow2 m)) M.two (M.pow2 m),
                    M.mul_comm (M.div B0 (M.pow2 m)) M.two, M.mul_assoc M.two, ← M.mul_assoc]
            _ = M.mul M.one B0 := by
                rw [M.div_mul_cancel (M.ne_of_gt h2pos), M.div_mul_cancel (M.ne_of_gt hppos)]
            _ = B0 := M.one_mul B0
        have hinv := congrArg (fun x => M.mul x (M.inv (M.mul M.two (M.pow2 m)))) hmul_eq
        rw [M.mul_assoc, M.mul_inv_cancel _ h2p_ne, M.mul_one] at hinv
        rw [M.mul_assoc, M.mul_inv_cancel _ h2p_ne, M.mul_one] at hinv
        exact hinv
      rw [hpow] at hmul
      exact M.le_trans _ _ _ hsb hmul
  intro z hz0 hz1 u hu0 hut
  cases M.le_total u tk with
  | inl hutk => exact hprev z hz0 hz1 u hu0 hutk
  | inr htku =>
    have hge : M.le z (θ z u) := by
      rw [hfix z hz0 hz1 u hu0 (M.le_trans u t P.T hut htT)]
      exact P.G_ge_id θ hz1 hu0
    have hsub0 : M.sub (θ z u) z = M.zero :=
      M.eq_zero_of_le_div_pow2 (M.sub_nonneg_of_le hge) (fun n => hdecay n z hz0 hz1 u htku hut)
    have h1 := congrArg (fun x => M.add x z) hsub0
    rw [M.sub_add_cancel, M.zero_add] at h1
    exact h1

/--
  MAIN THEOREM 1 (Complete Negative Resolution of Hattori's Open Problem 2.1, eqs. (28)-(33)):
  For EVERY δ ∈ (0, 1/2), EVERY T > 0, EVERY positive A_a and non-negative w_a^* with
  M_W = ∫_δ^1 w_a^* da < ∞, and EVERY f satisfying (30),
  ANY bounded fixed point θ of G on [0, 1] × [0, T] MUST be the constant flow θ(y0, t) = y0.
-/
theorem hattori_open_problem_2_1_unique_constant_flow
    (θ : M.R → M.R → M.R) {B0 : M.R} (hB0 : M.le M.zero B0)
    (hbound : ∀ z, M.le M.zero z → M.le z M.one → ∀ u, M.le M.zero u → M.le u P.T →
      M.le (M.sub (θ z u) z) B0)
    (hfix : ∀ y0, M.le M.zero y0 → M.le y0 M.one → ∀ t, M.le M.zero t → M.le t P.T →
      θ y0 t = P.G θ y0 t) :
    ∀ y0, M.le M.zero y0 → M.le y0 M.one → ∀ t, M.le M.zero t → M.le t P.T →
      θ y0 t = y0 := by
  have hind : ∀ k : Nat, ∀ z, M.le M.zero z → M.le z M.one →
      ∀ u, M.le M.zero u → M.le u (M.minR P.T (M.mul (M.ofNat k) P.stepSize)) →
      θ z u = z := by
    intro k
    induction k with
    | zero =>
      intro z hz0 hz1 u hu0 humin
      have h0 : M.minR P.T (M.mul (M.ofNat 0) P.stepSize) = M.zero := by
        change M.minR P.T (M.mul M.zero P.stepSize) = M.zero
        rw [M.zero_mul]
        apply M.le_antisymm _ _ (M.minR_le_right P.T M.zero)
        exact M.le_minR (M.le_of_lt P.T_pos) (M.le_refl M.zero)
      rw [h0] at humin
      have hu_eq : u = M.zero := M.le_antisymm u M.zero humin hu0
      rw [hu_eq, hfix z hz0 hz1 M.zero (M.le_refl M.zero) (M.le_of_lt P.T_pos)]
      unfold G
      have hint0 : M.int z M.one (fun z' => M.int P.delta M.one (fun a => P.kernel θ M.zero z' a)) = M.zero := by
        apply M.int_zero hz1
        intro z' _ _
        apply M.int_zero P.delta_le_one
        intro a _ _
        unfold kernel
        split
        · rw [M.int_self, M.mul_zero, M.neg_zero, M.exp_zero, M.sub_self]
        · rfl
      rw [hint0]
      unfold OrderedArchField.div
      rw [M.zero_mul, M.add_zero]
    | succ m ih =>
      let tk := M.minR P.T (M.mul (M.ofNat m) P.stepSize)
      let tn := M.minR P.T (M.mul (M.ofNat (m + 1)) P.stepSize)
      have hofNat_nn : ∀ j : Nat, M.le M.zero (M.ofNat j) := by
        intro j; induction j with
        | zero => exact M.le_refl M.zero
        | succ r ihr =>
          change M.le M.zero (M.add (M.ofNat r) M.one)
          have h := M.add_le_add ihr M.zero_le_one
          rw [M.zero_add] at h
          exact h
      have htk0 : M.le M.zero tk :=
        M.le_minR (M.le_of_lt P.T_pos) (M.mul_nonneg _ _ (hofNat_nn m) (M.le_of_lt P.stepSize_pos))
      have hm_le : M.le (M.mul (M.ofNat m) P.stepSize) (M.mul (M.ofNat (m + 1)) P.stepSize) := by
        apply M.mul_le_mul_of_nonneg_right _ (M.le_of_lt P.stepSize_pos)
        change M.le (M.ofNat m) (M.add (M.ofNat m) M.one)
        have h := M.add_le_add_left M.zero M.one (M.ofNat m) M.zero_le_one
        rw [M.add_zero] at h
        exact h
      have htkt : M.le tk tn :=
        M.le_minR (M.minR_le_left P.T _) (M.le_trans _ _ _ (M.minR_le_right P.T _) hm_le)
      have htnT : M.le tn P.T := M.minR_le_left P.T _
      have hstep : M.le (M.sub tn tk) P.stepSize := by
        cases M.le_total P.T (M.mul (M.ofNat m) P.stepSize) with
        | inl hTm =>
          have htk_eq : tk = P.T := M.le_antisymm _ _ (M.minR_le_left _ _) (M.le_minR (M.le_refl P.T) hTm)
          have htn_eq : tn = P.T := M.le_antisymm _ _ htnT (htk_eq ▸ htkt)
          rw [htn_eq, htk_eq, M.sub_self]
          exact M.le_of_lt P.stepSize_pos
        | inr hmT =>
          have htk_eq : tk = M.mul (M.ofNat m) P.stepSize :=
            M.le_antisymm _ _ (M.minR_le_right _ _) (M.le_minR hmT (M.le_refl _))
          have htn_le : M.le tn (M.mul (M.ofNat (m + 1)) P.stepSize) := M.minR_le_right _ _
          have h1 := M.sub_le_sub htn_le (M.le_refl tk)
          rw [htk_eq] at h1
          have hdiff : M.sub (M.mul (M.ofNat (m + 1)) P.stepSize) (M.mul (M.ofNat m) P.stepSize) =
                       P.stepSize := by
            change M.sub (M.mul (M.add (M.ofNat m) M.one) P.stepSize) (M.mul (M.ofNat m) P.stepSize) =
                   P.stepSize
            rw [M.right_distrib, M.one_mul, M.add_comm, M.add_sub_cancel]
          rw [hdiff] at h1
          rw [htk_eq]
          exact h1
      exact P.propagate_zero θ htk0 htkt htnT hstep hB0 hfix
        (fun z hz0 hz1 u htku hut =>
          hbound z hz0 hz1 u (M.le_trans M.zero tk u htk0 htku) (M.le_trans u tn P.T hut htnT))
        ih
  obtain ⟨N, hN⟩ := M.exists_nat_mul_ge (T := P.T) P.stepSize_pos
  intro y0 hy00 hy01 t ht0 htT
  have htmin : M.le t (M.minR P.T (M.mul (M.ofNat N) P.stepSize)) :=
    M.le_minR htT (M.le_trans t P.T _ htT hN)
  exact hind N y0 hy00 hy01 t ht0 htmin

/--
  Corollary: No non-constant flow in [0, 1] can satisfy Hattori's fixed-point equation (25)/(33).
-/
theorem hattori_open_problem_2_1_no_nonconstant_flow
    (θ : M.R → M.R → M.R)
    (hle1 : ∀ z, M.le M.zero z → M.le z M.one → ∀ u, M.le M.zero u → M.le u P.T →
      M.le (θ z u) M.one)
    (hfix : ∀ y0, M.le M.zero y0 → M.le y0 M.one → ∀ t, M.le M.zero t → M.le t P.T →
      θ y0 t = P.G θ y0 t) :
    ¬ (∃ y0, M.le M.zero y0 ∧ M.le y0 M.one ∧
       ∃ t, M.le M.zero t ∧ M.le t P.T ∧ θ y0 t ≠ y0) := by
  intro ⟨y0, hy00, hy01, t, ht0, htT, hne⟩
  have hbound : ∀ z, M.le M.zero z → M.le z M.one → ∀ u, M.le M.zero u → M.le u P.T →
      M.le (M.sub (θ z u) z) M.one := by
    intro z hz0 hz1 u hu0 huT
    have h1 := M.sub_le_sub (hle1 z hz0 hz1 u hu0 huT) hz0
    rw [M.sub_zero] at h1
    exact h1
  exact hne (P.hattori_open_problem_2_1_unique_constant_flow θ M.zero_le_one hbound hfix y0 hy00 hy01 t ht0 htT)

/--
  Verification that the constant flow θ(y0, t) = y0 is indeed a fixed point of G.
-/
theorem hattori_constant_flow_is_fixed_point :
    ∀ y0, M.le M.zero y0 → M.le y0 M.one → ∀ t, M.le M.zero t → M.le t P.T →
      y0 = P.G (fun y _ => y) y0 t := by
  intro y0 _ hy01 t ht0 _
  unfold G
  have hint0 : M.int y0 M.one (fun z => M.int P.delta M.one (fun a => P.kernel (fun y _ => y) t z a)) = M.zero := by
    apply M.int_zero hy01
    intro z _ _
    apply M.int_zero P.delta_le_one
    intro a ha1 ha2
    unfold kernel
    split
    · rename_i hsupp
      have hAa := P.A_pos a ha1 ha2
      have hint_u : M.int M.zero t (fun _ => P.f (M.div (M.sub z a) (P.A a))) = M.zero := by
        apply M.int_zero ht0
        intro _ _ _
        apply P.f_zero_of_nonpos
        have hsub_le : M.le (M.sub z a) M.zero := by
          have h1 := M.add_le_add_right (M.le_of_lt hsupp.2) (M.neg a)
          rw [M.add_right_neg] at h1
          exact h1
        have hdiv := M.div_le_div_of_nonneg_right hsub_le hAa
        unfold OrderedArchField.div at hdiv
        rw [M.zero_mul] at hdiv
        exact hdiv
      rw [hint_u, M.mul_zero, M.neg_zero, M.exp_zero, M.sub_self]
    · rfl
  rw [hint0]
  unfold OrderedArchField.div
  rw [M.zero_mul, M.add_zero]

/--
  MAIN THEOREM 2 (Complete Negative Resolution of Hattori's Question (35)):
  For EVERY ε > 0 and EVERY flow θ uniformly continuous at t = 0 with θ(z, 0) = z,
  there exists t0 ∈ (0, min(T, ε)] such that G(θ)(0, t0) < 0 + ε * t0.
  In particular, G(Θ̃_T) ∩ Θ̃_T = ∅, so G(Θ̃_T) ⊂ Θ̃_T fails for every nonempty Θ̃_T
  and every choice of δ, A_a, w_a^*, f, ε, M.
-/
theorem hattori_question_35_disjoint
    (θ : M.R → M.R → M.R) {eps : M.R} (heps : M.lt M.zero eps)
    (hinit : ∀ z, M.le M.zero z → M.le z M.one → θ z M.zero = z)
    (huc : ∀ eta, M.lt M.zero eta → ∃ tau, M.lt M.zero tau ∧
      ∀ z, M.le M.zero z → M.le z M.one → ∀ u, M.le M.zero u → M.le u tau →
        M.le (M.sub (θ z u) z) eta) :
    ∃ t0, M.lt M.zero t0 ∧ M.le t0 P.T ∧ M.le t0 eps ∧
      M.lt (P.G θ M.zero t0) (M.mul eps t0) := by
  have hMW1_pos : M.lt M.zero (M.add P.M_W M.one) :=
    M.lt_of_lt_of_le M.zero_lt_one (by
      have h := M.add_le_add_right P.M_W_nonneg M.one; rw [M.zero_add] at h; exact h)
  have hdenom_pos : M.lt M.zero (M.mul M.two (M.add P.M_W M.one)) :=
    M.mul_pos M.zero_lt_two hMW1_pos
  let eta := M.div (M.mul eps P.delta) (M.mul M.two (M.add P.M_W M.one))
  have heta_pos : M.lt M.zero eta := M.div_pos (M.mul_pos heps P.delta_pos) hdenom_pos
  obtain ⟨tau, htau_pos, htau⟩ := huc eta heta_pos
  let t0 := M.minR (M.minR P.T eps) tau
  have ht0_pos : M.lt M.zero t0 :=
    M.minR_lt_pos (M.minR_lt_pos P.T_pos heps) htau_pos
  have ht0_T : M.le t0 P.T := M.le_trans _ _ _ (M.minR_le_left _ _) (M.minR_le_left _ _)
  have ht0_eps : M.le t0 eps := M.le_trans _ _ _ (M.minR_le_left _ _) (M.minR_le_right _ _)
  have ht0_tau : M.le t0 tau := M.minR_le_right _ _
  refine ⟨t0, ht0_pos, ht0_T, ht0_eps, ?_⟩
  have hsb := P.step_bound θ (M.le_refl M.zero) (M.le_of_lt ht0_pos) (M.le_of_lt heta_pos)
    (fun z hz0 hz1 u hu0 hu_le0 => by
      have hu_eq : u = M.zero := M.le_antisymm u M.zero hu_le0 hu0
      rw [hu_eq, hinit z hz0 hz1]; exact M.le_refl z)
    (fun z hz0 hz1 u hu0 hut0 => htau z hz0 hz1 u hu0 (M.le_trans u t0 tau hut0 ht0_tau))
    M.zero (M.le_refl M.zero) M.zero_le_one t0 (M.le_of_lt ht0_pos) (M.le_refl t0)
  rw [M.sub_zero, M.sub_zero] at hsb
  have hstrict : M.lt (M.mul (M.div P.M_W P.delta) eta) eps := by
    have hD_pos := hdenom_pos
    have hD_ne := M.ne_of_gt hD_pos
    have hdel_ne := M.ne_of_gt P.delta_pos
    have hcoeff_lt : M.lt (M.div P.M_W (M.mul M.two (M.add P.M_W M.one))) M.one := by
      have h1 : M.lt P.M_W (M.mul M.two (M.add P.M_W M.one)) := by
        have hlt1 : M.lt P.M_W (M.add P.M_W M.one) := by
          have h := M.add_lt_add_left M.zero_lt_one P.M_W
          rw [M.add_zero] at h
          exact h
        have hle2 : M.le (M.add P.M_W M.one) (M.mul M.two (M.add P.M_W M.one)) := by
          unfold OrderedArchField.two
          rw [M.right_distrib, M.one_mul]
          have h := M.add_le_add_left M.zero (M.add P.M_W M.one) (M.add P.M_W M.one) (M.le_of_lt hMW1_pos)
          rw [M.add_zero] at h
          exact h
        exact M.lt_of_lt_of_le hlt1 hle2
      have h2 := M.mul_lt_mul_of_pos_right h1 (M.inv_pos hD_pos)
      rw [M.mul_inv_cancel _ hD_ne] at h2
      exact h2
    have h3 := M.mul_lt_mul_of_pos_left hcoeff_lt heps
    rw [M.mul_one] at h3
    have hLHS : M.mul (M.div P.M_W P.delta) eta =
                M.mul eps (M.div P.M_W (M.mul M.two (M.add P.M_W M.one))) := by
      dsimp only [eta]
      unfold OrderedArchField.div
      calc M.mul (M.mul P.M_W (M.inv P.delta)) (M.mul (M.mul eps P.delta) (M.inv (M.mul M.two (M.add P.M_W M.one))))
          = M.mul (M.mul (M.mul P.M_W (M.inv P.delta)) (M.mul eps P.delta)) (M.inv (M.mul M.two (M.add P.M_W M.one))) := by
            rw [← M.mul_assoc]
        _ = M.mul (M.mul (M.mul P.M_W eps) (M.mul (M.inv P.delta) P.delta)) (M.inv (M.mul M.two (M.add P.M_W M.one))) := by
            congr 1
            rw [M.mul_assoc, ← M.mul_assoc (M.inv P.delta) eps P.delta,
                M.mul_comm (M.inv P.delta) eps, M.mul_assoc eps (M.inv P.delta) P.delta, ← M.mul_assoc]
        _ = M.mul (M.mul P.M_W eps) (M.inv (M.mul M.two (M.add P.M_W M.one))) := by
            rw [M.mul_comm (M.inv P.delta) P.delta, M.mul_inv_cancel P.delta hdel_ne, M.mul_one]
        _ = M.mul eps (M.mul P.M_W (M.inv (M.mul M.two (M.add P.M_W M.one)))) := by
            rw [M.mul_comm P.M_W eps, M.mul_assoc]
    rw [hLHS]
    exact h3
  have hmul_lt := M.mul_lt_mul_of_pos_right hstrict ht0_pos
  have hrearr : M.mul (M.div P.M_W P.delta) (M.mul t0 eta) =
                M.mul (M.mul (M.div P.M_W P.delta) eta) t0 := by
    rw [M.mul_comm t0 eta, ← M.mul_assoc]
  rw [hrearr] at hsb
  exact M.lt_of_le_of_lt hsb hmul_lt

end HattoriProfile

end HattoriOpenProblem21

#print axioms HattoriOpenProblem21.HattoriProfile.hattori_constant_flow_is_fixed_point
#print axioms HattoriOpenProblem21.HattoriProfile.hattori_open_problem_2_1_unique_constant_flow
#print axioms HattoriOpenProblem21.HattoriProfile.hattori_open_problem_2_1_no_nonconstant_flow
#print axioms HattoriOpenProblem21.HattoriProfile.hattori_question_35_disjoint
