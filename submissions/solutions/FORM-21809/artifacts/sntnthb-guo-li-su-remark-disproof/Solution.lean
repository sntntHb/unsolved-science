/-!
# Disproof of the Open Question in Guo–Li–Su (SpringerPlus 2016, Remark after Theorem 7)

This standalone pure Lean 4 (`Init`-only, zero external imports) file resolves the explicit
open question left in the Remark following Theorem 7 of:

  M. Guo, X. Li, Y. Su,
  "On an open question of V. Colao and G. Marino presented in the paper
   'Krasnoselskii–Mann method for non-self mappings'",
  SpringerPlus 5:1328 (2016), DOI: 10.1186/s40064-016-2977-8.

The Remark states:
  "The proved theorem is a partial answer to the open question that it is not completely
   satisfactory. In fact the assumption that [α_n] can not approach to 1, imposes a
   restriction a priori on α_n. It remains an open question whether the thesis holds
   without assumptions a priori on [α_n]."

We prove a **definitive negative answer** via two completely explicit, purely algebraic
counterexamples in the 2D Euclidean Hilbert space `H = R × R` on the strictly convex
ellipse `C = {(u, v) : u² + 4v² ≤ 1}` (valid over ANY Archimedean ordered field `R`,
including `ℝ`, and witnessed non-vacuously by our constructed rational field `RatF`):

1. `guo_li_su_remark_counterexample_regime_B`:
   A countable family `{T_n}` of strictly non-self, isometric (hence nonexpansive),
   inward planar rotations with unique common fixed point `F = {(0, 0)}` and uniform
   displacement lower bound `‖T_n x - x‖² ≥ (36/25)‖x‖²` (strongest uniform weak
   closedness). Algorithm (4) from `x_0 = (21/29, 10/29) ∈ ∂C` stays on `∂C`, satisfies
   `α_n ↑ 1` with `∑ (1 - α_n) < ∞`, and satisfies `‖x_n - (0,0)‖² > 5/8` for all `n`,
   so `{x_n}` fails to converge (weakly or strongly) to `F`. This disproves Theorem 7(1)
   without the a priori assumption on `α_n` and simultaneously proves the S-condition in
   Theorem 7(2) is strictly necessary.

2. `guo_li_su_remark_counterexample_regime_C`:
   A stuttered family `{S_n}` (`S_{k²} = T_k`, `S_n = id` otherwise) satisfying all
   hypotheses of Theorem 7 (including Definition 5: uniformly weakly closed), where
   Algorithm (4) produces `α'_n ↑ 1` AND `∑ (1 - α'_n) = +∞` (strictly outside BOTH
   Case (1) and Case (2) of Theorem 7), yet `‖x'_n - (0,0)‖² > 5/8` for all `n`, so
   `{x'_n}` fails to converge (weakly or strongly) to `F`.
-/

namespace GuoLiSuCounterexample

/-! ## Section 1: Archimedean Ordered Fields -/

class OrderedField (R : Type) where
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
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  zero_lt_one : lt zero one
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_pos : ∀ a b : R, lt zero a → lt zero b → lt zero (mul a b)

section FieldInstances
variable {R : Type} [OrderedField R]

instance : Zero R := ⟨OrderedField.zero⟩
instance : One R := ⟨OrderedField.one⟩
instance : Add R := ⟨OrderedField.add⟩
instance : Neg R := ⟨OrderedField.neg⟩
instance : Sub R := ⟨fun a b => OrderedField.add a (OrderedField.neg b)⟩
instance : Mul R := ⟨OrderedField.mul⟩
instance : Div R := ⟨fun a b => OrderedField.mul a (OrderedField.inv b)⟩
instance : LE R := ⟨OrderedField.le⟩
instance : LT R := ⟨OrderedField.lt⟩

def ofNatR : Nat → R
  | 0 => OrderedField.zero
  | 1 => OrderedField.one
  | n + 1 => OrderedField.add (ofNatR n) OrderedField.one

instance (n : Nat) : OfNat R n := ⟨ofNatR n⟩

end FieldInstances

class ArchimedeanOrderedField (R : Type) extends OrderedField R where
  arch : ∀ x : R, ∃ n : Nat, x < ofNatR n

/-! ## Section 2: Basic Ordered Field Lemmas -/

section FieldLemmas
variable {R : Type} [OrderedField R]

theorem add_assoc' (a b c : R) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm' (a b : R) : a + b = b + a := OrderedField.add_comm a b
theorem zero_add' (a : R) : (0 : R) + a = a := OrderedField.zero_add a
theorem add_zero' (a : R) : a + (0 : R) = a := by rw [add_comm', zero_add']
theorem add_left_neg' (a : R) : -a + a = (0 : R) := OrderedField.add_left_neg a
theorem add_right_neg' (a : R) : a + -a = (0 : R) := by rw [add_comm', add_left_neg']
theorem sub_eq_add_neg (a b : R) : a - b = a + -b := rfl
theorem sub_self' (a : R) : a - a = (0 : R) := add_right_neg' a

theorem mul_assoc' (a b c : R) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm' (a b : R) : a * b = b * a := OrderedField.mul_comm a b
theorem one_mul' (a : R) : (1 : R) * a = a := OrderedField.one_mul a
theorem mul_one' (a : R) : a * (1 : R) = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : R) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem right_distrib' (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', add_left_neg', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm' a c, add_comm' b c] at h
  exact add_left_cancel' h

theorem neg_zero' : -(0 : R) = (0 : R) := by
  apply add_left_cancel' (a := (0 : R))
  rw [add_right_neg', add_zero']

theorem neg_neg' (a : R) : -(-a) = a := by
  apply add_left_cancel' (a := -a)
  rw [add_right_neg', add_left_neg']

theorem neg_add' (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel' (a := a + b)
  rw [add_right_neg']
  symm
  calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
        rw [add_assoc', ← add_assoc' b (-a), add_comm' b (-a), add_assoc' (-a) b, ← add_assoc']
    _ = 0 + 0 := by rw [add_right_neg', add_right_neg']
    _ = 0 := add_zero' 0

theorem mul_zero' (a : R) : a * (0 : R) = (0 : R) := by
  apply add_left_cancel' (a := a * 0)
  rw [← left_distrib', add_zero', add_zero']

theorem zero_mul' (a : R) : (0 : R) * a = (0 : R) := by rw [mul_comm', mul_zero']

theorem mul_neg' (a b : R) : a * (-b) = -(a * b) := by
  apply add_left_cancel' (a := a * b)
  rw [← left_distrib', add_right_neg', mul_zero', add_right_neg']

theorem neg_mul' (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm', mul_neg', mul_comm']

theorem neg_mul_neg' (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

theorem mul_sub' (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib', mul_neg', ← sub_eq_add_neg]

theorem sub_mul' (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib', neg_mul', ← sub_eq_add_neg]

theorem sub_add_cancel' (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc', add_left_neg', add_zero']

theorem add_sub_cancel' (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc', add_right_neg', add_zero']

theorem div_eq_mul_inv (a b : R) : a / b = a * OrderedField.inv b := rfl

theorem mul_inv_cancel' {a : R} (ha : a ≠ 0) : a * OrderedField.inv a = 1 :=
  OrderedField.mul_inv_cancel a ha

theorem inv_mul_cancel' {a : R} (ha : a ≠ 0) : OrderedField.inv a * a = 1 := by
  rw [mul_comm', mul_inv_cancel' ha]

theorem div_mul_cancel' (a : R) {b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc', inv_mul_cancel' hb, mul_one']

theorem mul_div_cancel' (a : R) {b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc', mul_inv_cancel' hb, mul_one']

theorem zero_lt_one' : (0 : R) < (1 : R) := OrderedField.zero_lt_one
theorem le_refl' (a : R) : a ≤ a := OrderedField.le_refl a
theorem le_trans' {a b c : R} : a ≤ b → b ≤ c → a ≤ c := OrderedField.le_trans a b c
theorem le_antisymm' {a b : R} : a ≤ b → b ≤ a → a = b := OrderedField.le_antisymm a b
theorem le_total' (a b : R) : a ≤ b ∨ b ≤ a := OrderedField.le_total a b
theorem lt_iff' {a b : R} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := OrderedField.lt_iff_le_not_le a b

theorem le_of_lt' {a b : R} (h : a < b) : a ≤ b := (lt_iff'.mp h).1
theorem not_le_of_lt' {a b : R} (h : a < b) : ¬ b ≤ a := (lt_iff'.mp h).2
theorem lt_irrefl' (a : R) : ¬ a < a := fun h => not_le_of_lt' h (le_refl' a)
theorem ne_of_lt' {a b : R} (h : a < b) : a ≠ b := fun heq => lt_irrefl' a (heq ▸ h)
theorem ne_of_gt' {a b : R} (h : b < a) : a ≠ b := fun heq => lt_irrefl' a (heq ▸ h)

theorem lt_of_not_le' {a b : R} (h : ¬ b ≤ a) : a < b := by
  rcases le_total' a b with hab | hba
  · exact lt_iff'.mpr ⟨hab, h⟩
  · exact absurd hba h

theorem le_of_not_lt' {a b : R} (h : ¬ b < a) : a ≤ b := by
  rcases le_total' a b with hab | hba
  · exact hab
  · by_cases hab' : a ≤ b
    · exact hab'
    · exact absurd (lt_iff'.mpr ⟨hba, hab'⟩) h

theorem lt_trans' {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := by
  refine lt_iff'.mpr ⟨le_trans' (le_of_lt' h1) (le_of_lt' h2), fun hca => ?_⟩
  exact not_le_of_lt' h1 (le_trans' (le_of_lt' h2) hca)

theorem lt_of_lt_of_le' {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine lt_iff'.mpr ⟨le_trans' (le_of_lt' h1) h2, fun hca => ?_⟩
  exact not_le_of_lt' h1 (le_trans' h2 hca)

theorem lt_of_le_of_lt' {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine lt_iff'.mpr ⟨le_trans' h1 (le_of_lt' h2), fun hca => ?_⟩
  exact not_le_of_lt' h2 (le_trans' hca h1)

theorem add_le_add_left' {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b :=
  OrderedField.add_le_add_left a b c h

theorem add_le_add_right' {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]
  exact add_le_add_left' h c

theorem add_le_add' {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' h1 c) (add_le_add_left' h2 b)

theorem add_lt_add_left' {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  refine lt_iff'.mpr ⟨add_le_add_left' (le_of_lt' h) c, fun hle => ?_⟩
  have h2 := add_le_add_left' hle (-c)
  rw [← add_assoc', ← add_assoc', add_left_neg', zero_add', zero_add'] at h2
  exact not_le_of_lt' h h2

theorem add_lt_add_right' {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]
  exact add_lt_add_left' h c

theorem add_lt_add' {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans' (add_lt_add_right' h1 c) (add_lt_add_left' h2 b)

theorem add_lt_add_of_le_of_lt' {a b c d : R} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt' (add_le_add_right' h1 c) (add_lt_add_left' h2 b)

theorem add_lt_add_of_lt_of_le' {a b c d : R} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le' (add_lt_add_right' h1 c) (add_le_add_left' h2 b)

theorem sub_nonneg_of_le' {a b : R} (h : b ≤ a) : (0 : R) ≤ a - b := by
  have h1 := add_le_add_right' h (-b)
  rw [add_right_neg'] at h1
  exact h1

theorem le_of_sub_nonneg' {a b : R} (h : (0 : R) ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right' h b
  rw [zero_add', sub_add_cancel'] at h1
  exact h1

theorem sub_pos_of_lt' {a b : R} (h : b < a) : (0 : R) < a - b := by
  have h1 := add_lt_add_right' h (-b)
  rw [add_right_neg'] at h1
  exact h1

theorem lt_of_sub_pos' {a b : R} (h : (0 : R) < a - b) : b < a := by
  have h1 := add_lt_add_right' h b
  rw [zero_add', sub_add_cancel'] at h1
  exact h1

theorem neg_le_neg' {a b : R} (h : a ≤ b) : -b ≤ -a := by
  apply le_of_sub_nonneg'
  rw [sub_eq_add_neg, neg_neg', add_comm']
  exact sub_nonneg_of_le' h

theorem neg_lt_neg' {a b : R} (h : a < b) : -b < -a := by
  apply lt_of_sub_pos'
  rw [sub_eq_add_neg, neg_neg', add_comm']
  exact sub_pos_of_lt' h

theorem neg_pos_of_neg' {a : R} (h : a < 0) : (0 : R) < -a := by
  have h1 := neg_lt_neg' h
  rw [neg_zero'] at h1
  exact h1

theorem neg_nonneg_of_nonpos' {a : R} (h : a ≤ 0) : (0 : R) ≤ -a := by
  have h1 := neg_le_neg' h
  rw [neg_zero'] at h1
  exact h1

theorem mul_pos' {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b :=
  OrderedField.mul_pos a b ha hb

theorem mul_nonneg' {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul']; exact le_refl' 0
  · by_cases hb0 : b = 0
    · rw [hb0, mul_zero']; exact le_refl' 0
    · have ha' : 0 < a := lt_iff'.mpr ⟨ha, fun h => ha0 (le_antisymm' h ha)⟩
      have hb' : 0 < b := lt_iff'.mpr ⟨hb, fun h => hb0 (le_antisymm' h hb)⟩
      exact le_of_lt' (mul_pos' ha' hb')

theorem mul_lt_mul_of_pos_left' {a b c : R} (h : a < b) (hc : (0 : R) < c) : c * a < c * b := by
  apply lt_of_sub_pos'
  rw [← mul_sub']
  exact mul_pos' hc (sub_pos_of_lt' h)

theorem mul_lt_mul_of_pos_right' {a b c : R} (h : a < b) (hc : (0 : R) < c) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]
  exact mul_lt_mul_of_pos_left' h hc

theorem mul_le_mul_of_nonneg_left' {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg'
  rw [← mul_sub']
  exact mul_nonneg' hc (sub_nonneg_of_le' h)

theorem mul_le_mul_of_nonneg_right' {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]
  exact mul_le_mul_of_nonneg_left' h hc

theorem sq_nonneg' (a : R) : (0 : R) ≤ a * a := by
  rcases le_total' (0 : R) a with ha | ha
  · exact mul_nonneg' ha ha
  · rw [← neg_mul_neg']
    exact mul_nonneg' (neg_nonneg_of_nonpos' ha) (neg_nonneg_of_nonpos' ha)

theorem sq_pos_of_ne_zero' {a : R} (ha : a ≠ 0) : (0 : R) < a * a := by
  rcases le_total' (0 : R) a with h | h
  · have h' : 0 < a := lt_iff'.mpr ⟨h, fun h0 => ha (le_antisymm' h0 h)⟩
    exact mul_pos' h' h'
  · have h' : 0 < -a := neg_pos_of_neg' (lt_iff'.mpr ⟨h, fun h0 => ha (le_antisymm' h h0)⟩)
    rw [← neg_mul_neg']
    exact mul_pos' h' h'

theorem inv_pos_of_pos' {a : R} (ha : (0 : R) < a) : (0 : R) < OrderedField.inv a := by
  apply lt_of_not_le'
  intro hle
  have h1 : a * OrderedField.inv a ≤ a * 0 := mul_le_mul_of_nonneg_left' hle (le_of_lt' ha)
  rw [mul_inv_cancel' (ne_of_gt' ha), mul_zero'] at h1
  exact not_le_of_lt' zero_lt_one' h1

theorem div_pos' {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b :=
  mul_pos' ha (inv_pos_of_pos' hb)

theorem div_nonneg' {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) ≤ a / b :=
  mul_nonneg' ha (le_of_lt' (inv_pos_of_pos' hb))

theorem lt_div_iff' {a b c : R} (hc : (0 : R) < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h hc
    rw [div_mul_cancel' b (ne_of_gt' hc)] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h (inv_pos_of_pos' hc)
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hc), mul_one'] at h1
    exact h1

theorem div_lt_iff' {a b c : R} (hc : (0 : R) < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h hc
    rw [div_mul_cancel' a (ne_of_gt' hc)] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h (inv_pos_of_pos' hc)
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hc), mul_one'] at h1
    exact h1

theorem le_div_iff' {a b c : R} (hc : (0 : R) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' hc)
    rw [div_mul_cancel' b (ne_of_gt' hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' (inv_pos_of_pos' hc))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hc), mul_one'] at h1
    exact h1

theorem div_le_iff' {a b c : R} (hc : (0 : R) < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' hc)
    rw [div_mul_cancel' a (ne_of_gt' hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' (inv_pos_of_pos' hc))
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' hc), mul_one'] at h1
    exact h1

theorem div_mul_div' (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := fun h => by
    have h1 : (b * d) * (OrderedField.inv b * OrderedField.inv d) = 0 := by rw [h, zero_mul']
    have h2 : (b * d) * (OrderedField.inv b * OrderedField.inv d) = 1 := by
      calc (b * d) * (OrderedField.inv b * OrderedField.inv d)
          = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' d, mul_comm' d (OrderedField.inv b), mul_assoc' (OrderedField.inv b), ← mul_assoc']
        _ = 1 * 1 := by rw [mul_inv_cancel' hb, mul_inv_cancel' hd]
        _ = 1 := one_mul' 1
    rw [h2] at h1
    exact ne_of_gt' zero_lt_one' h1
  have hinv : OrderedField.inv b * OrderedField.inv d = OrderedField.inv (b * d) := by
    have h1 : (b * d) * (OrderedField.inv b * OrderedField.inv d) = (b * d) * OrderedField.inv (b * d) := by
      rw [mul_inv_cancel' hbd]
      calc (b * d) * (OrderedField.inv b * OrderedField.inv d)
          = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' d, mul_comm' d (OrderedField.inv b), mul_assoc' (OrderedField.inv b), ← mul_assoc']
        _ = 1 * 1 := by rw [mul_inv_cancel' hb, mul_inv_cancel' hd]
        _ = 1 := one_mul' 1
    have h2 : OrderedField.inv (b * d) * ((b * d) * (OrderedField.inv b * OrderedField.inv d)) =
              OrderedField.inv (b * d) * ((b * d) * OrderedField.inv (b * d)) :=
      congrArg (fun x => OrderedField.inv (b * d) * x) h1
    rw [← mul_assoc', inv_mul_cancel' hbd, one_mul', ← mul_assoc', inv_mul_cancel' hbd, one_mul'] at h2
    exact h2
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← hinv]
  rw [mul_assoc', ← mul_assoc' (OrderedField.inv b), mul_comm' (OrderedField.inv b) c,
      mul_assoc' c, ← mul_assoc']

theorem div_add_div_same' (a b c : R) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← right_distrib']

theorem div_sub_div_same' (a b c : R) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul']

theorem ofNatR_zero : ofNatR (R := R) 0 = 0 := rfl
theorem ofNatR_one : ofNatR (R := R) 1 = 1 := rfl
theorem ofNatR_succ (n : Nat) : ofNatR (R := R) (n + 1) = ofNatR n + 1 := by
  cases n with
  | zero => exact (zero_add' (1 : R)).symm
  | succ k => rfl

theorem ofNatR_add (m n : Nat) : ofNatR (R := R) (m + n) = ofNatR m + ofNatR n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNatR_zero, add_zero']
  | succ n ih => rw [Nat.add_succ, ofNatR_succ, ih, ofNatR_succ, add_assoc']

theorem ofNatR_mul (m n : Nat) : ofNatR (R := R) (m * n) = ofNatR m * ofNatR n := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNatR_zero, mul_zero']
  | succ n ih => rw [Nat.mul_succ, ofNatR_add, ih, ofNatR_succ, left_distrib', mul_one']

theorem ofNatR_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNatR n := by
  induction n with
  | zero => cases hn
  | succ k ih =>
    cases k with
    | zero => exact zero_lt_one'
    | succ m =>
      rw [ofNatR_succ]
      have h := add_lt_add' (ih (Nat.zero_lt_succ m)) zero_lt_one'
      rw [add_zero'] at h
      exact h

theorem ofNatR_nonneg (n : Nat) : (0 : R) ≤ ofNatR n := by
  cases n with
  | zero => exact le_refl' 0
  | succ k => exact le_of_lt' (ofNatR_pos (Nat.zero_lt_succ k))

theorem ofNatR_lt_ofNatR {m n : Nat} (h : m < n) : ofNatR (R := R) m < ofNatR n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
  have hk' : n = m + (k + 1) := by omega
  rw [hk', ofNatR_add]
  have hpos : (0 : R) < ofNatR (k + 1) := ofNatR_pos (Nat.succ_pos k)
  have h1 := add_lt_add_left' hpos (ofNatR m)
  rw [add_zero'] at h1
  exact h1

theorem ofNatR_le_ofNatR {m n : Nat} (h : m ≤ n) : ofNatR (R := R) m ≤ ofNatR n := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_refl' _
  · exact le_of_lt' (ofNatR_lt_ofNatR hlt)

theorem le_of_eq' {a b : R} (h : a = b) : a ≤ b := h ▸ le_refl' a

theorem nat_pos {n : Nat} (h : 0 < n) : (0 : R) < OfNat.ofNat n := ofNatR_pos h
theorem nat_nonneg (n : Nat) : (0 : R) ≤ OfNat.ofNat n := ofNatR_nonneg n
theorem nat_lt {m n : Nat} (h : m < n) : (OfNat.ofNat m : R) < OfNat.ofNat n := ofNatR_lt_ofNatR h
theorem nat_le {m n : Nat} (h : m ≤ n) : (OfNat.ofNat m : R) ≤ OfNat.ofNat n := ofNatR_le_ofNatR h

theorem sub_sub_self' (a b : R) : a - (a - b) = b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', ← add_assoc', add_right_neg', zero_add']

theorem sub_le_self_of_nonneg' {a b : R} (hb : (0 : R) ≤ b) : a - b ≤ a := by
  apply le_of_sub_nonneg'
  rw [sub_sub_self']
  exact hb

theorem sub_lt_self_of_pos' {a b : R} (hb : (0 : R) < b) : a - b < a := by
  apply lt_of_sub_pos'
  rw [sub_sub_self']
  exact hb

theorem div_le_div_of_nonneg_right' {a b c : R} (h : a ≤ b) (hc : (0 : R) < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right' h (le_of_lt' (inv_pos_of_pos' hc))

theorem div_le_div_of_nonneg_left' {a b c : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : (0 : R) < c := lt_of_lt_of_le' hb hbc
  have h1 := mul_le_mul_of_nonneg_left' hbc ha
  rw [div_le_iff' hc]
  have h2 : a / b * c = (a * c) / b := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc', mul_comm' (OrderedField.inv b) c, ← mul_assoc']
  rw [h2, le_div_iff' hb]
  exact h1

theorem div_le_div_of_nat {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (OfNat.ofNat a : R) / OfNat.ofNat b ≤ (OfNat.ofNat c : R) / OfNat.ofNat d := by
  rw [div_le_iff' (nat_pos hb)]
  rw [mul_comm' ((OfNat.ofNat c : R) / OfNat.ofNat d) (OfNat.ofNat b : R)]
  rw [div_eq_mul_inv, ← mul_assoc', ← div_eq_mul_inv, le_div_iff' (nat_pos hd)]
  have h1 : (OfNat.ofNat a : R) * OfNat.ofNat d = ofNatR (a * d) := (ofNatR_mul a d).symm
  have h2 : (OfNat.ofNat b : R) * OfNat.ofNat c = ofNatR (c * b) := by
    rw [mul_comm']; exact (ofNatR_mul c b).symm
  rw [h1, h2]
  exact ofNatR_le_ofNatR h

theorem div_lt_div_of_nat {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (OfNat.ofNat a : R) / OfNat.ofNat b < (OfNat.ofNat c : R) / OfNat.ofNat d := by
  rw [div_lt_iff' (nat_pos hb)]
  rw [mul_comm' ((OfNat.ofNat c : R) / OfNat.ofNat d) (OfNat.ofNat b : R)]
  rw [div_eq_mul_inv, ← mul_assoc', ← div_eq_mul_inv, lt_div_iff' (nat_pos hd)]
  have h1 : (OfNat.ofNat a : R) * OfNat.ofNat d = ofNatR (a * d) := (ofNatR_mul a d).symm
  have h2 : (OfNat.ofNat b : R) * OfNat.ofNat c = ofNatR (c * b) := by
    rw [mul_comm']; exact (ofNatR_mul c b).symm
  rw [h1, h2]
  exact ofNatR_lt_ofNatR h

noncomputable def maxR (a b : R) : R := by
  classical
  exact if a ≤ b then b else a

theorem le_maxR_left (a b : R) : a ≤ maxR a b := by
  unfold maxR
  split
  · assumption
  · exact le_refl' a

theorem le_maxR_right (a b : R) : b ≤ maxR a b := by
  unfold maxR
  split
  · exact le_refl' b
  · next h => exact le_of_lt' (lt_of_not_le' h)

theorem maxR_eq_left {a b : R} (h : b ≤ a) : maxR a b = a := by
  unfold maxR
  split
  · next hab => exact le_antisymm' h hab
  · rfl

theorem maxR_eq_right {a b : R} (h : a ≤ b) : maxR a b = b := by
  unfold maxR
  split
  · rfl
  · next hab => exact absurd h hab

noncomputable def absR (a : R) : R := by
  classical
  exact if (0 : R) ≤ a then a else -a

theorem absR_nonneg (a : R) : (0 : R) ≤ absR a := by
  unfold absR
  split
  · assumption
  · next h => exact le_of_lt' (neg_pos_of_neg' (lt_of_not_le' h))

theorem le_absR_self (a : R) : a ≤ absR a := by
  unfold absR
  split
  · exact le_refl' a
  · next h =>
    have ha : a < 0 := lt_of_not_le' h
    exact le_of_lt' (lt_trans' ha (neg_pos_of_neg' ha))

theorem neg_le_absR (a : R) : -a ≤ absR a := by
  unfold absR
  split
  · next h =>
    have h1 := neg_le_neg' h
    rw [neg_zero'] at h1
    exact le_trans' h1 h
  · exact le_refl' (-a)

theorem absR_sq (a : R) : absR a * absR a = a * a := by
  unfold absR
  split
  · rfl
  · exact neg_mul_neg' a a

theorem sq_le_of_absR_le {a b : R} (h : absR a ≤ b) : a * a ≤ b * b := by
  rw [← absR_sq a]
  exact le_trans' (mul_le_mul_of_nonneg_left' h (absR_nonneg a))
    (mul_le_mul_of_nonneg_right' h (le_trans' (absR_nonneg a) h))

theorem absR_le_of_sq_le {a b : R} (hb : (0 : R) ≤ b) (h : a * a ≤ b * b) : absR a ≤ b := by
  apply le_of_not_lt'
  intro hlt
  have h1 : b * b < absR a * absR a := by
    by_cases hb0 : b = 0
    · rw [hb0, mul_zero']
      have ha : 0 < absR a := hb0 ▸ hlt
      exact mul_pos' ha ha
    · have hb' : 0 < b := lt_iff'.mpr ⟨hb, fun h0 => hb0 (le_antisymm' h0 hb)⟩
      exact lt_trans' (mul_lt_mul_of_pos_left' hlt hb')
        (mul_lt_mul_of_pos_right' hlt (lt_trans' hb' hlt))
  rw [absR_sq] at h1
  exact not_le_of_lt' h1 h

def intCastR (i : Int) : R :=
  match i with
  | Int.ofNat n => ofNatR n
  | Int.negSucc n => -(ofNatR (n + 1))

def npowR (a : R) : Nat → R
  | 0 => 1
  | n + 1 => npowR a n * a

instance : NatCast R := ⟨ofNatR⟩
instance : IntCast R := ⟨intCastR⟩
instance : SMul Nat R := ⟨fun n a => ofNatR n * a⟩
instance : SMul Int R := ⟨fun i a => intCastR i * a⟩
instance : HPow R Nat R := ⟨npowR⟩

theorem intCastR_neg (i : Int) : intCastR (R := R) (-i) = -(intCastR i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero'.symm
    | succ k => rfl
  | negSucc n =>
    change ofNatR (n + 1) = -(-(ofNatR (n + 1)))
    exact (neg_neg' _).symm

instance : Lean.Grind.CommRing R where
  add_zero := add_zero'
  add_comm := add_comm'
  add_assoc := add_assoc'
  mul_assoc := mul_assoc'
  mul_one := mul_one'
  one_mul := one_mul'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := ofNatR_succ n
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := add_left_neg'
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul i a := by
    change intCastR (-i) * a = -(intCastR i * a)
    rw [intCastR_neg, neg_mul']
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg := intCastR_neg
  mul_comm := mul_comm'

instance : Inv R := ⟨OrderedField.inv⟩

def zpowR (a : R) : Int → R
  | Int.ofNat n => npowR a n
  | Int.negSucc n => OrderedField.inv (npowR a (n + 1))

instance : HPow R Int R := ⟨zpowR⟩

theorem inv_zero' : OrderedField.inv (0 : R) = 0 := OrderedField.inv_zero

theorem inv_inv' (a : R) : OrderedField.inv (OrderedField.inv a) = a := by
  by_cases ha : a = 0
  · rw [ha, inv_zero', inv_zero']
  · have hia : OrderedField.inv a ≠ 0 := fun h0 => by
      have h1 : a * OrderedField.inv a = 0 := by rw [h0, mul_zero']
      rw [mul_inv_cancel' ha] at h1
      exact ne_of_gt' zero_lt_one' h1
    have h1 : OrderedField.inv a * OrderedField.inv (OrderedField.inv a) = OrderedField.inv a * a := by
      rw [mul_inv_cancel' hia, inv_mul_cancel' ha]
    have h2 : a * (OrderedField.inv a * OrderedField.inv (OrderedField.inv a)) =
              a * (OrderedField.inv a * a) := congrArg (fun z => a * z) h1
    rw [← mul_assoc', mul_inv_cancel' ha, one_mul', ← mul_assoc', mul_inv_cancel' ha, one_mul'] at h2
    exact h2

instance : Lean.Grind.Field R where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := ne_of_lt' zero_lt_one'
  inv_zero := OrderedField.inv_zero
  mul_inv_cancel := mul_inv_cancel'
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a i := by
    cases i with
    | ofNat n =>
      cases n with
      | zero =>
        change (1 : R) = OrderedField.inv (1 : R)
        have h := mul_inv_cancel' (ne_of_gt' zero_lt_one' (R := R))
        rw [one_mul'] at h; exact h.symm
      | succ k => rfl
    | negSucc n =>
      change npowR a (n + 1) = OrderedField.inv (OrderedField.inv (npowR a (n + 1)))
      exact (inv_inv' _).symm

instance : Lean.Grind.IsCharP R 0 where
  ofNat_ext_iff {x y} := by
    simp only [Nat.mod_zero]
    constructor
    · intro h
      by_cases hlt : x < y
      · exact absurd h (ne_of_lt' (ofNatR_lt_ofNatR hlt))
      · by_cases hgt : y < x
        · exact absurd h (ne_of_gt' (ofNatR_lt_ofNatR hgt))
        · omega
    · intro h; rw [h]

end FieldLemmas

/-! ## Section 3: Exact Rational Field `RatF` (Witnessing `ArchimedeanOrderedField`) -/

structure RatRep where
  num : Int
  den : Int
  den_pos : 0 < den

def ratEquiv (a b : RatRep) : Prop := a.num * b.den = b.num * a.den

theorem ratEquiv_refl (a : RatRep) : ratEquiv a a := rfl
theorem ratEquiv_symm {a b : RatRep} (h : ratEquiv a b) : ratEquiv b a := h.symm
theorem ratEquiv_trans {a b c : RatRep} (h1 : ratEquiv a b) (h2 : ratEquiv b c) :
    ratEquiv a c := by
  have hb : b.den ≠ 0 := Int.ne_of_gt b.den_pos
  have h : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    have : a.num * b.den = b.num * a.den := h1
    have : b.num * c.den = c.num * b.den := h2
    grind
  exact Int.eq_of_mul_eq_mul_right hb h

instance ratSetoid : Setoid RatRep where
  r := ratEquiv
  iseqv := ⟨ratEquiv_refl, ratEquiv_symm, ratEquiv_trans⟩

def RatF := Quotient ratSetoid

def ratMk (n d : Int) (hd : 0 < d) : RatF := Quotient.mk ratSetoid ⟨n, d, hd⟩

def ratZero : RatF := ratMk 0 1 (by decide)
def ratOne : RatF := ratMk 1 1 (by decide)

def ratAdd : RatF → RatF → RatF :=
  Quotient.lift₂
    (fun a b => ratMk (a.num * b.den + b.num * a.den) (a.den * b.den)
      (Int.mul_pos a.den_pos b.den_pos))
    (fun a1 b1 a2 b2 ha hb => Quotient.sound (by
      show (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
           (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
      have : a1.num * a2.den = a2.num * a1.den := ha
      have : b1.num * b2.den = b2.num * b1.den := hb
      grind))

def ratNeg : RatF → RatF :=
  Quotient.lift (fun a => ratMk (-a.num) a.den a.den_pos)
    (fun a b h => Quotient.sound (by
      show (-a.num) * b.den = (-b.num) * a.den
      have : a.num * b.den = b.num * a.den := h
      grind))

def ratMul : RatF → RatF → RatF :=
  Quotient.lift₂
    (fun a b => ratMk (a.num * b.num) (a.den * b.den) (Int.mul_pos a.den_pos b.den_pos))
    (fun a1 b1 a2 b2 ha hb => Quotient.sound (by
      show (a1.num * b1.num) * (a2.den * b2.den) = (a2.num * b2.num) * (a1.den * b1.den)
      have : a1.num * a2.den = a2.num * a1.den := ha
      have : b1.num * b2.den = b2.num * b1.den := hb
      grind))

def ratInvRep (a : RatRep) : RatF :=
  if hpos : 0 < a.num then ratMk a.den a.num hpos
  else if hneg : a.num < 0 then ratMk (-a.den) (-a.num) (Int.neg_pos_of_neg hneg)
  else ratZero

def ratInv : RatF → RatF :=
  Quotient.lift ratInvRep (fun a b h => by
    unfold ratInvRep
    have ha_den : 0 < a.den := a.den_pos
    have hb_den : 0 < b.den := b.den_pos
    have heq : a.num * b.den = b.num * a.den := h
    by_cases hap : 0 < a.num
    · have hbp : 0 < b.num := by
        have h1 : 0 < b.num * a.den := by rw [← heq]; exact Int.mul_pos hap hb_den
        exact Int.pos_of_mul_pos_left h1 (by omega)
      simp only [hap, hbp, ↓reduceDIte]
      exact Quotient.sound (by show a.den * b.num = b.den * a.num; grind)
    · by_cases han : a.num < 0
      · have hbn : b.num < 0 := by
          have h1 : b.num * a.den < 0 := by rw [← heq]; exact Int.mul_neg_of_neg_of_pos han hb_den
          have h2 : 0 < (-b.num) * a.den := by rw [Int.neg_mul]; exact Int.neg_pos_of_neg h1
          exact Int.neg_of_neg_pos (Int.pos_of_mul_pos_left h2 (by omega))
        have hbp : ¬ 0 < b.num := by omega
        simp only [hap, hbp, han, hbn, ↓reduceDIte]
        exact Quotient.sound (by show (-a.den) * (-b.num) = (-b.den) * (-a.num); grind)
      · have ha0 : a.num = 0 := by omega
        have hb0 : b.num = 0 := by
          have h1 : b.num * a.den = 0 := by rw [← heq, ha0, Int.zero_mul]
          rcases Int.mul_eq_zero.mp h1 with hb | hd
          · exact hb
          · omega
        simp only [ha0, hb0, Int.lt_irrefl, ↓reduceDIte])

def ratLe : RatF → RatF → Prop :=
  Quotient.lift₂ (fun a b => a.num * b.den ≤ b.num * a.den)
    (fun a1 b1 a2 b2 ha hb => propext (by
      have hpos1 : 0 < a1.den * b1.den := Int.mul_pos a1.den_pos b1.den_pos
      have hpos2 : 0 < a2.den * b2.den := Int.mul_pos a2.den_pos b2.den_pos
      have ha' : a1.num * a2.den = a2.num * a1.den := ha
      have hb' : b1.num * b2.den = b2.num * b1.den := hb
      constructor <;> intro h
      · have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
        have hL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by grind
        have hR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by grind
        rw [hL, hR] at h1
        exact Int.le_of_mul_le_mul_right h1 hpos1
      · have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
        have hL : (a2.num * b2.den) * (a1.den * b1.den) = (a1.num * b1.den) * (a2.den * b2.den) := by grind
        have hR : (b2.num * a2.den) * (a1.den * b1.den) = (b1.num * a1.den) * (a2.den * b2.den) := by grind
        rw [hL, hR] at h1
        exact Int.le_of_mul_le_mul_right h1 hpos2))

def ratLt (a b : RatF) : Prop := ratLe a b ∧ ¬ ratLe b a

instance : OrderedField RatF where
  zero := ratZero
  one := ratOne
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  inv := ratInv
  le := ratLe
  lt := ratLt
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) *
           (x.den * (y.den * z.den)) =
         (x.num * (y.den * z.den) + (y.num * z.den + z.num * y.den) * x.den) *
           ((x.den * y.den) * z.den)
    grind)
  add_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show (x.num * y.den + y.num * x.den) * (y.den * x.den) =
         (y.num * x.den + x.num * y.den) * (x.den * y.den)
    grind)
  zero_add a := Quotient.inductionOn a fun x => Quotient.sound (by
    show (0 * x.den + x.num * 1) * x.den = x.num * (1 * x.den)
    grind)
  add_left_neg a := Quotient.inductionOn a fun x => Quotient.sound (by
    show ((-x.num) * x.den + x.num * x.den) * 1 = 0 * (x.den * x.den)
    grind)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show (x.num * y.num * z.num) * (x.den * (y.den * z.den)) =
         (x.num * (y.num * z.num)) * (x.den * y.den * z.den)
    grind)
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show (x.num * y.num) * (y.den * x.den) = (y.num * x.num) * (x.den * y.den)
    grind)
  one_mul a := Quotient.inductionOn a fun x => Quotient.sound (by
    show (1 * x.num) * x.den = x.num * (1 * x.den)
    grind)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show (x.num * (y.num * z.den + z.num * y.den)) * ((x.den * y.den) * (x.den * z.den)) =
         ((x.num * y.num) * (x.den * z.den) + (x.num * z.num) * (x.den * y.den)) *
           (x.den * (y.den * z.den))
    grind)
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => by
    have hne : x.num ≠ 0 := fun h0 => hx (Quotient.sound (by
      show x.num * 1 = 0 * x.den; rw [h0, Int.zero_mul, Int.zero_mul]))
    change ratMul (Quotient.mk ratSetoid x) (ratInvRep x) = ratOne
    unfold ratInvRep
    by_cases hp : 0 < x.num
    · simp only [hp, ↓reduceDIte]
      exact Quotient.sound (by show (x.num * x.den) * 1 = 1 * (x.den * x.num); grind)
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      exact Quotient.sound (by show (x.num * (-x.den)) * 1 = 1 * (x.den * (-x.num)); grind)) ha
  inv_zero := by
    change ratInvRep ⟨0, 1, by decide⟩ = ratZero
    unfold ratInvRep
    simp only [Int.lt_irrefl, ↓reduceDIte]
  zero_lt_one := ⟨show (0 : Int) * 1 ≤ 1 * 1 by omega, show ¬ (1 : Int) * 1 ≤ 0 * 1 by omega⟩
  le_refl a := Quotient.inductionOn a fun x => Int.le_refl _
  le_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt z.den_pos)
    have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt x.den_pos)
    have hmid : y.num * x.den * z.den = y.num * z.den * x.den := by grind
    have h3 : x.num * y.den * z.den ≤ z.num * y.den * x.den :=
      Int.le_trans h1' (hmid ▸ h2')
    have hL : x.num * y.den * z.den = (x.num * z.den) * y.den := by grind
    have hR : z.num * y.den * x.den = (z.num * x.den) * y.den := by grind
    rw [hL, hR] at h3
    exact Int.le_of_mul_le_mul_right h3 y.den_pos
  le_antisymm a b := Quotient.inductionOn₂ a b fun x y h1 h2 =>
    Quotient.sound (Int.le_antisymm h1 h2)
  le_total a b := Quotient.inductionOn₂ a b fun x y => Int.le_total _ _
  lt_iff_le_not_le _ _ := Iff.rfl
  add_le_add_left a b c := Quotient.inductionOn₃ a b c fun x y z h => by
    show (z.num * x.den + x.num * z.den) * (z.den * y.den) ≤
         (z.num * y.den + y.num * z.den) * (z.den * x.den)
    rw [Int.add_mul, Int.add_mul]
    have heq : z.num * x.den * (z.den * y.den) = z.num * y.den * (z.den * x.den) := by grind
    have hle : x.num * z.den * (z.den * y.den) ≤ y.num * z.den * (z.den * x.den) := by
      have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos z.den_pos z.den_pos))
      have hL : (x.num * y.den) * (z.den * z.den) = x.num * z.den * (z.den * y.den) := by grind
      have hR : (y.num * x.den) * (z.den * z.den) = y.num * z.den * (z.den * x.den) := by grind
      rw [← hL, ← hR]; exact h1
    rw [heq]
    exact Int.add_le_add_left hle _
  mul_pos a b := Quotient.inductionOn₂ a b fun x y ha hb => by
    have hax : 0 < x.num := by
      have h1 : (0 : Int) * x.den ≤ x.num * 1 := ha.1
      have h2 : ¬ x.num * 1 ≤ 0 * x.den := ha.2
      omega
    have hby : 0 < y.num := by
      have h1 : (0 : Int) * y.den ≤ y.num * 1 := hb.1
      have h2 : ¬ y.num * 1 ≤ 0 * y.den := hb.2
      omega
    have hp : 0 < x.num * y.num := Int.mul_pos hax hby
    constructor
    · show (0 : Int) * (x.den * y.den) ≤ (x.num * y.num) * 1
      omega
    · show ¬ (x.num * y.num) * 1 ≤ (0 : Int) * (x.den * y.den)
      omega

theorem ofNatR_ratF (n : Nat) : ofNatR (R := RatF) n = ratMk (n : Int) 1 (by decide) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [ofNatR_succ, ih]
    exact Quotient.sound (by
      show ((k : Int) * 1 + 1 * 1) * 1 = ((k + 1 : Nat) : Int) * (1 * 1)
      omega)

instance : ArchimedeanOrderedField RatF where
  arch x := Quotient.inductionOn x fun r => by
    refine ⟨r.num.toNat + 1, ?_⟩
    rw [ofNatR_ratF]
    have hd : 0 < r.den := r.den_pos
    have hlt : r.num < ((r.num.toNat + 1 : Nat) : Int) * r.den := by
      have h1 : r.num ≤ (r.num.toNat : Int) := Int.self_le_toNat r.num
      have h2 : (1 : Int) ≤ r.den := by omega
      have h3 : ((r.num.toNat + 1 : Nat) : Int) * 1 ≤ ((r.num.toNat + 1 : Nat) : Int) * r.den :=
        Int.mul_le_mul_of_nonneg_left h2 (by omega)
      omega
    exact ⟨show r.num * 1 ≤ ((r.num.toNat + 1 : Nat) : Int) * r.den by omega,
           show ¬ ((r.num.toNat + 1 : Nat) : Int) * r.den ≤ r.num * 1 by omega⟩

/-! ## Section 4: 2D Euclidean Space, Strictly Convex Ellipse `C`, and Paper Definitions -/

section Definitions
variable {R : Type} [OrderedField R]

abbrev Vec2 (R : Type) := R × R

def vzero : Vec2 R := (0, 0)
def vadd (x y : Vec2 R) : Vec2 R := (x.1 + y.1, x.2 + y.2)
def vsub (x y : Vec2 R) : Vec2 R := (x.1 - y.1, x.2 - y.2)
def vsmul (a : R) (x : Vec2 R) : Vec2 R := (a * x.1, a * x.2)

/-- Convex combination `t • x + (1 - t) • y`. -/
def vcomb (t : R) (x y : Vec2 R) : Vec2 R :=
  vadd (vsmul t x) (vsmul (1 - t) y)

/-- Standard Euclidean inner product on `R²`. -/
def vinner (x y : Vec2 R) : R := x.1 * y.1 + x.2 * y.2

/-- Squared Euclidean norm `‖x‖²`. -/
def normSq (x : Vec2 R) : R := x.1 * x.1 + x.2 * x.2

/-- Squared Euclidean distance `‖x - y‖²`. -/
def distSq (x y : Vec2 R) : R := normSq (vsub x y)

/-- Quadratic form defining the ellipse `C = {(u, v) : u² + 4v² ≤ 1}`. -/
def qEll (x : Vec2 R) : R := x.1 * x.1 + 4 * (x.2 * x.2)

/-- Bilinear form associated with `qEll`. -/
def bEll (x y : Vec2 R) : R := x.1 * y.1 + 4 * (x.2 * y.2)

/-- The ellipse `C = {(u, v) ∈ R² : u² + 4v² ≤ 1}`. -/
def inC (x : Vec2 R) : Prop := qEll x ≤ 1

/-- The interior `C° = {(u, v) ∈ R² : u² + 4v² < 1}`. -/
def inCInt (x : Vec2 R) : Prop := qEll x < 1

/-- The boundary `∂C = {(u, v) ∈ R² : u² + 4v² = 1}`. -/
def onBoundaryC (x : Vec2 R) : Prop := qEll x = 1

/-- Convergence of a sequence in `R²` (in finite dimensions, strong = weak convergence). -/
def ConvergesVec (z : Nat → Vec2 R) (zStar : Vec2 R) : Prop :=
  ∀ eps : R, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → distSq (z n) zStar < eps

/-- Weak convergence in `R²` (testing against all linear functionals `v ↦ ⟨v, w⟩`). -/
def WeaklyConvergesVec (z : Nat → Vec2 R) (zStar : Vec2 R) : Prop :=
  ∀ w : Vec2 R, ∀ eps : R, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    absR (vinner (vsub (z n) zStar) w) < eps

/-- Convergence of a scalar sequence `a_n → L`. -/
def ConvergesScalar (a : Nat → R) (L : R) : Prop :=
  ∀ eps : R, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (a n - L) < eps

/-- Partial sum `∑_{k=0}^{n-1} f k`. -/
def partialSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => partialSum f n + f n

/-- Definition 1 (Inward mapping): `T x ∈ I_C(x) = {x + c(u - x) : c ≥ 0, u ∈ C}`. -/
def IsInward (T : Vec2 R → Vec2 R) : Prop :=
  ∀ x : Vec2 R, inC x → ∃ c : R, ∃ u : Vec2 R, 0 ≤ c ∧ inC u ∧
    T x = vadd x (vsmul c (vsub u x))

/-- Nonexpansive mapping on `C`: `‖T x - T y‖² ≤ ‖x - y‖²` for all `x, y ∈ C`. -/
def IsNonexpansive (T : Vec2 R → Vec2 R) : Prop :=
  ∀ x y : Vec2 R, inC x → inC y → distSq (T x) (T y) ≤ distSq x y

/-- Strictly non-self mapping on `C`: there exists `x ∈ C` with `T x ∉ C`. -/
def IsNonSelf (T : Vec2 R → Vec2 R) : Prop :=
  ∃ x : Vec2 R, inC x ∧ ¬ inC (T x)

/-- Common fixed point set `F = ⋂_{n=0}^∞ F(T_n)` (inside `C`). -/
def IsCommonFixedPoint (T : Nat → Vec2 R → Vec2 R) (p : Vec2 R) : Prop :=
  inC p ∧ ∀ n : Nat, T n p = p

/-- Definition 5 (Uniformly weakly closed family `{T_n}`):
    for any convergent sequence `{z_n} ⊂ C` with `‖T_n z_n - z_n‖ → 0`, its limit lies in `F`. -/
def IsUniformlyWeaklyClosed (T : Nat → Vec2 R → Vec2 R) : Prop :=
  ∀ (z : Nat → Vec2 R) (zStar : Vec2 R),
    (∀ n, inC (z n)) →
    ConvergesVec z zStar →
    (∀ eps : R, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → distSq (T n (z n)) (z n) < eps) →
    IsCommonFixedPoint T zStar

/-- Exact order-theoretic infimum `m = inf S`. -/
def IsInfimum (S : R → Prop) (m : R) : Prop :=
  (∀ y : R, S y → m ≤ y) ∧ (∀ b : R, (∀ y : R, S y → b ≤ y) → b ≤ m)

/-- The set `{λ ≥ 0 : λ x + (1 - λ) T x ∈ C}` defining `h_T(x)`. -/
def hSet (T : Vec2 R → Vec2 R) (x : Vec2 R) (lam : R) : Prop :=
  0 ≤ lam ∧ inC (vcomb lam x (T x))

/-- Exact Algorithm (4) from Guo–Li–Su (2016):
    `x_0 ∈ C`, `α_0 = max(1/2, h_0(x_0))`,
    `x_{n+1} = α_n x_n + (1 - α_n) T_n x_n`,
    `α_{n+1} = max(α_n, h_{n+1}(x_{n+1}))`,
    where `h_n(x_n)` is the exact infimum of `hSet (T n) (x n)`. -/
def IsAlgorithm4 (T : Nat → Vec2 R → Vec2 R) (x : Nat → Vec2 R) (alpha h : Nat → R) : Prop :=
  inC (x 0) ∧
  (∀ n, IsInfimum (hSet (T n) (x n)) (h n)) ∧
  alpha 0 = maxR (1 / 2) (h 0) ∧
  (∀ n, x (n + 1) = vcomb (alpha n) (x n) (T n (x n))) ∧
  (∀ n, alpha (n + 1) = maxR (alpha n) (h (n + 1)))

/-! ### Basic geometric properties of `Vec2 R` and the ellipse `C` -/

theorem normSq_nonneg (x : Vec2 R) : (0 : R) ≤ normSq x := by
  unfold normSq
  have h1 := sq_nonneg' x.1
  have h2 := sq_nonneg' x.2
  have h := add_le_add' h1 h2
  rw [add_zero'] at h
  exact h

theorem distSq_nonneg (x y : Vec2 R) : (0 : R) ≤ distSq x y := normSq_nonneg _

theorem qEll_nonneg (x : Vec2 R) : (0 : R) ≤ qEll x := by
  unfold qEll
  have h1 := sq_nonneg' x.1
  have h2 := mul_nonneg' (ofNatR_nonneg 4) (sq_nonneg' x.2)
  have h := add_le_add' h1 h2
  rw [add_zero'] at h
  exact h

theorem qEll_pos_of_ne_zero {x : Vec2 R} (hx : x ≠ vzero) : (0 : R) < qEll x := by
  unfold qEll
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
    rw [h1, zero_mul', zero_add']
    exact mul_pos' (ofNatR_pos (by decide)) (sq_pos_of_ne_zero' h2)
  · have hp : (0 : R) < x.1 * x.1 := sq_pos_of_ne_zero' h1
    have h2 : (0 : R) ≤ 4 * (x.2 * x.2) := mul_nonneg' (ofNatR_nonneg 4) (sq_nonneg' x.2)
    have h := add_lt_add_of_lt_of_le' hp h2
    rw [add_zero'] at h
    exact h

theorem qEll_vadd (x y : Vec2 R) : qEll (vadd x y) = qEll x + 2 * bEll x y + qEll y := by
  unfold qEll bEll vadd; dsimp; grind

theorem qEll_vsmul (a : R) (x : Vec2 R) : qEll (vsmul a x) = (a * a) * qEll x := by
  unfold qEll vsmul; dsimp; grind

theorem bEll_vsmul_right (a : R) (x y : Vec2 R) : bEll x (vsmul a y) = a * bEll x y := by
  unfold bEll vsmul; dsimp; grind

theorem qEll_vadd_vsmul (x d : Vec2 R) (s : R) :
    qEll (vadd x (vsmul s d)) = qEll x + s * (2 * bEll x d + s * qEll d) := by
  rw [qEll_vadd, bEll_vsmul_right, qEll_vsmul]; grind

/-- Exact convexity identity: `q(t x + (1-t) y) = t q(x) + (1-t) q(y) - t(1-t) q(x - y)`. -/
theorem qEll_vcomb (t : R) (x y : Vec2 R) :
    qEll (vcomb t x y) = t * qEll x + (1 - t) * qEll y - t * (1 - t) * qEll (vsub x y) := by
  unfold qEll vcomb vadd vsmul vsub; dsimp; grind

theorem C_nonempty : ∃ x : Vec2 R, inC x := by
  refine ⟨vzero, ?_⟩
  show (0 : R) * 0 + 4 * (0 * 0) ≤ 1
  rw [mul_zero', mul_zero', add_zero']
  exact le_of_lt' zero_lt_one'

theorem C_convex {x y : Vec2 R} {t : R} (hx : inC x) (hy : inC y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    inC (vcomb t x y) := by
  unfold inC
  rw [qEll_vcomb]
  have h1t : (0 : R) ≤ 1 - t := sub_nonneg_of_le' ht1
  have hsub : (0 : R) ≤ t * (1 - t) * qEll (vsub x y) :=
    mul_nonneg' (mul_nonneg' ht0 h1t) (qEll_nonneg _)
  have hle1 : t * qEll x + (1 - t) * qEll y - t * (1 - t) * qEll (vsub x y) ≤
      t * qEll x + (1 - t) * qEll y := sub_le_self_of_nonneg' hsub
  have hle2 : t * qEll x + (1 - t) * qEll y ≤ t * 1 + (1 - t) * 1 :=
    add_le_add' (mul_le_mul_of_nonneg_left' hx ht0) (mul_le_mul_of_nonneg_left' hy h1t)
  rw [mul_one', mul_one', add_comm' t (1 - t), sub_add_cancel'] at hle2
  exact le_trans' hle1 hle2

/-- Definition 2: `C` is strictly convex (`x, y ∈ ∂C`, `x ≠ y`, `t ∈ (0,1)` ⇒ `tx + (1-t)y ∈ C°`). -/
theorem C_strictly_convex {x y : Vec2 R} {t : R}
    (hx : onBoundaryC x) (hy : onBoundaryC y) (hne : x ≠ y) (ht0 : 0 < t) (ht1 : t < 1) :
    inCInt (vcomb t x y) := by
  unfold inCInt
  rw [qEll_vcomb, hx, hy, mul_one', mul_one', add_comm' t (1 - t), sub_add_cancel']
  have hne' : vsub x y ≠ vzero := by
    intro h0
    apply hne
    have h1 : x.1 - y.1 = 0 := congrArg Prod.fst h0
    have h2 : x.2 - y.2 = 0 := congrArg Prod.snd h0
    have e1 : x.1 = y.1 := by
      have := congrArg (· + y.1) h1; rw [sub_add_cancel', zero_add'] at this; exact this
    have e2 : x.2 = y.2 := by
      have := congrArg (· + y.2) h2; rw [sub_add_cancel', zero_add'] at this; exact this
    exact Prod.ext e1 e2
  have hpos : (0 : R) < t * (1 - t) * qEll (vsub x y) :=
    mul_pos' (mul_pos' ht0 (sub_pos_of_lt' ht1)) (qEll_pos_of_ne_zero hne')
  exact sub_lt_self_of_pos' hpos

/-- `C` is closed under convergence in `R²`. -/
theorem C_closed {z : Nat → Vec2 R} {zStar : Vec2 R}
    (hz : ∀ n, inC (z n)) (hconv : ConvergesVec z zStar) : inC zStar := by
  apply le_of_not_lt'
  intro hgt
  let eps := qEll zStar - 1
  have heps : (0 : R) < eps := sub_pos_of_lt' hgt
  let M := (1 : R) + absR zStar.1 + 4 * absR zStar.2
  have hM : (0 : R) < M := by
    have h1 : (0 : R) ≤ absR zStar.1 + 4 * absR zStar.2 := by
      have := add_le_add' (absR_nonneg zStar.1) (mul_nonneg' (nat_nonneg 4) (absR_nonneg zStar.2))
      rw [add_zero'] at this; exact this
    have := add_lt_add_of_lt_of_le' zero_lt_one' h1
    rw [add_zero', ← add_assoc'] at this; exact this
  let d1 := eps / (16 * M)
  have hd1 : (0 : R) < d1 := div_pos' heps (mul_pos' (nat_pos (by decide)) hM)
  let delta : R := by classical exact if (1 : R) ≤ d1 then (1 : R) else d1
  have hdelta_pos : (0 : R) < delta := by
    dsimp only [delta]; split; exact zero_lt_one'; exact hd1
  have hdelta_led1 : delta ≤ d1 := by
    dsimp only [delta]; split; assumption; exact le_refl' d1
  obtain ⟨N, hN⟩ := hconv (delta * delta) (mul_pos' hdelta_pos hdelta_pos)
  have hdist : distSq (z N) zStar < delta * delta := hN N (Nat.le_refl N)
  let dx := (z N).1 - zStar.1
  let dy := (z N).2 - zStar.2
  have hdx_sq : dx * dx ≤ delta * delta := by
    have h := add_le_add_left' (sq_nonneg' dy) (dx * dx)
    rw [add_zero'] at h
    exact le_trans' h (le_of_lt' hdist)
  have hdy_sq : dy * dy ≤ delta * delta := by
    have h := add_le_add_right' (sq_nonneg' dx) (dy * dy)
    rw [zero_add'] at h
    exact le_trans' h (le_of_lt' hdist)
  have hdx : absR dx ≤ delta := absR_le_of_sq_le (le_of_lt' hdelta_pos) hdx_sq
  have hdy : absR dy ≤ delta := absR_le_of_sq_le (le_of_lt' hdelta_pos) hdy_sq
  -- qEll zStar - qEll (z N) = -2 * bEll zStar (dx, dy) - qEll (dx, dy)
  have hdiff : qEll zStar - qEll (z N) ≤ delta * (10 * M) := by
    have hzN : z N = vadd zStar (dx, dy) := by
      apply Prod.ext
      · show (z N).1 = zStar.1 + ((z N).1 - zStar.1); rw [add_comm', sub_add_cancel']
      · show (z N).2 = zStar.2 + ((z N).2 - zStar.2); rw [add_comm', sub_add_cancel']
    have hqN : qEll (z N) = qEll zStar + 2 * bEll zStar (dx, dy) + qEll (dx, dy) := by
      rw [hzN, qEll_vadd]
    -- So qEll zStar - qEll (z N) = -(2 * bEll zStar (dx, dy)) - qEll (dx, dy) ≤ -(2 * bEll zStar (dx, dy))
    have hle_b : qEll zStar - qEll (z N) ≤ -(2 * bEll zStar (dx, dy)) := by
      rw [hqN]
      apply le_of_sub_nonneg'
      have : -(2 * bEll zStar (dx, dy)) - (qEll zStar - (qEll zStar + 2 * bEll zStar (dx, dy) + qEll (dx, dy))) =
          qEll (dx, dy) := by grind
      rw [this]
      exact qEll_nonneg _
    -- Bound -(bEll zStar (dx, dy)) = (-dx)*zStar.1 + 4*(-dy)*zStar.2
    have hprod_le : ∀ a b : R, -(a * b) ≤ absR a * absR b := by
      intro a b
      rcases le_total' (0 : R) a with ha | ha <;> rcases le_total' (0 : R) b with hb | hb
      · have h1 : (0 : R) ≤ a * b := mul_nonneg' ha hb
        have h2 : -(a * b) ≤ 0 := by have := neg_le_neg' h1; rw [neg_zero'] at this; exact this
        exact le_trans' h2 (mul_nonneg' (absR_nonneg a) (absR_nonneg b))
      · rw [← mul_neg']
        exact le_trans' (mul_le_mul_of_nonneg_left' (neg_le_absR b) ha)
          (mul_le_mul_of_nonneg_right' (le_absR_self a) (absR_nonneg b))
      · rw [← neg_mul']
        exact le_trans' (mul_le_mul_of_nonneg_left' (le_absR_self b) (neg_nonneg_of_nonpos' ha))
          (mul_le_mul_of_nonneg_right' (neg_le_absR a) (absR_nonneg b))
      · have h1 : (0 : R) ≤ a * b := by
          rw [← neg_mul_neg']; exact mul_nonneg' (neg_nonneg_of_nonpos' ha) (neg_nonneg_of_nonpos' hb)
        have h2 : -(a * b) ≤ 0 := by have := neg_le_neg' h1; rw [neg_zero'] at this; exact this
        exact le_trans' h2 (mul_nonneg' (absR_nonneg a) (absR_nonneg b))
    have hb1 : -(zStar.1 * dx) ≤ delta * absR zStar.1 := by
      rw [mul_comm' delta]
      exact le_trans' (hprod_le zStar.1 dx) (mul_le_mul_of_nonneg_left' hdx (absR_nonneg zStar.1))
    have hb2 : -(zStar.2 * dy) ≤ delta * absR zStar.2 := by
      rw [mul_comm' delta]
      exact le_trans' (hprod_le zStar.2 dy) (mul_le_mul_of_nonneg_left' hdy (absR_nonneg zStar.2))
    have hb_all : -(bEll zStar (dx, dy)) ≤ delta * M := by
      have hLHS : -(bEll zStar (dx, dy)) = -(zStar.1 * dx) + 4 * -(zStar.2 * dy) := by
        unfold bEll; dsimp; grind
      rw [hLHS]
      have h4b2 : (4 : R) * -(zStar.2 * dy) ≤ (4 : R) * (delta * absR zStar.2) :=
        mul_le_mul_of_nonneg_left' hb2 (nat_nonneg 4)
      have hsum := add_le_add' hb1 h4b2
      have hRHS : delta * absR zStar.1 + 4 * (delta * absR zStar.2) =
          delta * (absR zStar.1 + 4 * absR zStar.2) := by grind
      rw [hRHS] at hsum
      have hMle : absR zStar.1 + 4 * absR zStar.2 ≤ M := by
        have : M = 1 + (absR zStar.1 + 4 * absR zStar.2) := by grind
        rw [this]
        have := add_le_add_right' (le_of_lt' zero_lt_one') (absR zStar.1 + 4 * absR zStar.2)
        rw [zero_add'] at this; exact this
      exact le_trans' hsum (mul_le_mul_of_nonneg_left' hMle (le_of_lt' hdelta_pos))
    have h2b : -(2 * bEll zStar (dx, dy)) ≤ delta * (10 * M) := by
      have hLHS : -(2 * bEll zStar (dx, dy)) = 2 * -(bEll zStar (dx, dy)) := by grind
      rw [hLHS]
      have h1 := mul_le_mul_of_nonneg_left' hb_all (nat_nonneg 2)
      have h2 : (2 : R) * (delta * M) = delta * (2 * M) := by grind
      rw [h2] at h1
      have h210 : (2 : R) * M ≤ 10 * M :=
        mul_le_mul_of_nonneg_right' (nat_le (by decide)) (le_of_lt' hM)
      exact le_trans' h1 (mul_le_mul_of_nonneg_left' h210 (le_of_lt' hdelta_pos))
    exact le_trans' hle_b h2b
  -- Also delta * (10 * M) < eps because delta ≤ eps / (16 * M)
  have hlt_eps : delta * (10 * M) < eps := by
    have h1 : delta * (16 * M) ≤ eps := (le_div_iff' (mul_pos' (nat_pos (by decide)) hM)).mp hdelta_led1
    have h2 : delta * (10 * M) < delta * (16 * M) :=
      mul_lt_mul_of_pos_left'
        (mul_lt_mul_of_pos_right' (nat_lt (by decide)) hM) hdelta_pos
    exact lt_of_lt_of_le' h2 h1
  -- Contradiction: qEll (z N) ≤ 1 implies eps = qEll zStar - 1 ≤ qEll zStar - qEll (z N) < eps
  have hge_eps : eps ≤ qEll zStar - qEll (z N) := by
    show qEll zStar - 1 ≤ qEll zStar - qEll (z N)
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left' (neg_le_neg' (hz N)) (qEll zStar)
  exact lt_irrefl' eps (lt_of_le_of_lt' (le_trans' hge_eps hdiff) hlt_eps)

/-- In `R²`, weak convergence implies strong convergence (and hence if `‖x_n - p‖² > 5/8`,
    `{x_n}` cannot converge weakly to `p` either!). -/
theorem not_weakly_converges_of_distSq_ge {z : Nat → Vec2 R} {p : Vec2 R} {c : R}
    (hc : (0 : R) < c) (hfar : ∀ n, c ≤ distSq (z n) p) : ¬ WeaklyConvergesVec z p := by
  intro hw
  let e1 := c / 4
  have he1 : (0 : R) < e1 := div_pos' hc (nat_pos (by decide))
  let eps : R := by classical exact if (1 : R) ≤ e1 then (1 : R) else e1
  have heps_pos : (0 : R) < eps := by dsimp only [eps]; split; exact zero_lt_one'; exact he1
  have heps_le1 : eps ≤ 1 := by dsimp only [eps]; split; exact le_refl' 1; next h => exact le_of_lt' (lt_of_not_le' h)
  have heps_lee1 : eps ≤ e1 := by dsimp only [eps]; split; assumption; exact le_refl' e1
  obtain ⟨N1, hN1⟩ := hw (1, 0) eps heps_pos
  obtain ⟨N2, hN2⟩ := hw (0, 1) eps heps_pos
  let N := max N1 N2
  have h1 : absR ((z N).1 - p.1) < eps := by
    have := hN1 N (Nat.le_max_left N1 N2)
    unfold vinner vsub at this; dsimp at this
    rw [mul_one', mul_zero', add_zero'] at this
    exact this
  have h2 : absR ((z N).2 - p.2) < eps := by
    have := hN2 N (Nat.le_max_right N1 N2)
    unfold vinner vsub at this; dsimp at this
    rw [mul_zero', mul_one', zero_add'] at this
    exact this
  have hsq1 : ((z N).1 - p.1) * ((z N).1 - p.1) ≤ eps * eps := sq_le_of_absR_le (le_of_lt' h1)
  have hsq2 : ((z N).2 - p.2) * ((z N).2 - p.2) ≤ eps * eps := sq_le_of_absR_le (le_of_lt' h2)
  have hsum : distSq (z N) p ≤ eps * eps + eps * eps := add_le_add' hsq1 hsq2
  have heps_sq : eps * eps ≤ eps := by
    have := mul_le_mul_of_nonneg_left' heps_le1 (le_of_lt' heps_pos)
    rw [mul_one'] at this; exact this
  have h2eps : eps * eps + eps * eps < c := by
    have hle : eps * eps + eps * eps ≤ e1 + e1 :=
      add_le_add' (le_trans' heps_sq heps_lee1) (le_trans' heps_sq heps_lee1)
    have he1_sum : e1 + e1 < c := by
      show c / 4 + c / 4 < c
      rw [div_add_div_same']
      have h2c : c + c = 2 * c := by
        have h2 : (2 : R) = 1 + 1 := rfl
        rw [h2, right_distrib', one_mul']
      rw [h2c, div_lt_iff' (nat_pos (by decide))]
      rw [mul_comm' c 4]
      exact mul_lt_mul_of_pos_right' (nat_lt (by decide)) hc
    exact lt_of_le_of_lt' hle he1_sum
  exact not_le_of_lt' (lt_of_le_of_lt' hsum h2eps) (hfar N)

end Definitions

/-! ## Section 5: Rational Planar Rotations `rot t` on the Ellipse `C` -/

section Rotations
variable {R : Type} [OrderedField R]

def cosR (t : R) : R := (1 - t * t) / (1 + t * t)
def sinR (t : R) : R := (2 * t) / (1 + t * t)

/-- Planar rotation by angle `2 arctan(t)`. -/
def rot (t : R) (x : Vec2 R) : Vec2 R :=
  (cosR t * x.1 - sinR t * x.2, sinR t * x.1 + cosR t * x.2)

theorem one_add_sq_pos (t : R) : (0 : R) < 1 + t * t := by
  have h := add_lt_add_of_lt_of_le' zero_lt_one' (sq_nonneg' t)
  rw [add_zero'] at h
  exact h

theorem one_add_sq_ne_zero (t : R) : 1 + t * t ≠ (0 : R) := ne_of_gt' (one_add_sq_pos t)

theorem cosR_sq_add_sinR_sq (t : R) : cosR t * cosR t + sinR t * sinR t = 1 := by
  unfold cosR sinR
  have hd : 1 + t * t ≠ 0 := one_add_sq_ne_zero t
  rw [div_mul_div' _ _ _ _ hd hd, div_mul_div' _ _ _ _ hd hd, div_add_div_same']
  have hnum : (1 - t * t) * (1 - t * t) + (2 * t) * (2 * t) = (1 + t * t) * (1 + t * t) := by grind
  rw [hnum]
  have hd2 : (1 + t * t) * (1 + t * t) ≠ 0 := ne_of_gt' (mul_pos' (one_add_sq_pos t) (one_add_sq_pos t))
  rw [div_eq_mul_inv, mul_inv_cancel' hd2]

theorem rot_isometry (t : R) (x y : Vec2 R) : distSq (rot t x) (rot t y) = distSq x y := by
  unfold distSq normSq vsub rot; dsimp
  have hcs := cosR_sq_add_sinR_sq t
  grind

theorem rot_nonexpansive (t : R) : IsNonexpansive (rot t) := fun x y _ _ =>
  le_of_eq' (rot_isometry t x y)

theorem rot_non_self {t : R} (ht : (0 : R) < t) : IsNonSelf (rot t) := by
  refine ⟨(1, 0), ?_, ?_⟩
  · show (1 : R) * 1 + 4 * (0 * 0) ≤ 1
    have : (1 : R) * 1 + 4 * (0 * 0) = 1 := by grind
    rw [this]; exact le_refl' 1
  · show ¬ (qEll (rot t (1, 0)) ≤ 1)
    unfold qEll rot; dsimp
    have hcs := cosR_sq_add_sinR_sq t
    have hq : (cosR t * 1 - sinR t * 0) * (cosR t * 1 - sinR t * 0) +
        4 * ((sinR t * 1 + cosR t * 0) * (sinR t * 1 + cosR t * 0)) =
        1 + 3 * (sinR t * sinR t) := by grind
    rw [hq]
    have hs : (0 : R) < sinR t := div_pos' (mul_pos' (nat_pos (by decide)) ht) (one_add_sq_pos t)
    have hpos : (0 : R) < 3 * (sinR t * sinR t) :=
      mul_pos' (nat_pos (by decide)) (mul_pos' hs hs)
    have hlt := add_lt_add_left' hpos (1 : R)
    rw [add_zero'] at hlt
    exact not_le_of_lt' hlt

theorem cosR_sub_one (t : R) : cosR t - 1 = -(2 * (t * t)) / (1 + t * t) := by
  unfold cosR
  have hd : 1 + t * t ≠ 0 := one_add_sq_ne_zero t
  have h1 : (1 : R) = (1 + t * t) / (1 + t * t) := by rw [div_eq_mul_inv, mul_inv_cancel' hd]
  have hsub : (1 - t * t) / (1 + t * t) - 1 = (1 - t * t) / (1 + t * t) - (1 + t * t) / (1 + t * t) := by
    rw [← h1]
  rw [hsub, div_sub_div_same']
  congr 1; grind

theorem rot_distSq_self (t : R) (x : Vec2 R) :
    distSq (rot t x) x = (4 * (t * t) / (1 + t * t)) * normSq x := by
  have hcs := cosR_sq_add_sinR_sq t
  have hc1 := cosR_sub_one t
  have h2 : 2 * (1 - cosR t) = 4 * (t * t) / (1 + t * t) := by
    rw [div_eq_mul_inv] at hc1 ⊢
    grind
  unfold distSq normSq vsub rot; dsimp
  grind

/-- Uniform displacement lower bound: for `t ≥ 3/4`, `‖rot t x - x‖² ≥ (36/25) ‖x‖²`. -/
theorem rot_disp_lower {t : R} (ht : (3 : R) / 4 ≤ t) (x : Vec2 R) :
    ((36 : R) / 25) * normSq x ≤ distSq (rot t x) x := by
  rw [rot_distSq_self]
  apply mul_le_mul_of_nonneg_right' _ (normSq_nonneg x)
  rw [div_le_iff' (nat_pos (by decide))]
  rw [mul_comm' (4 * (t * t) / (1 + t * t)) 25]
  rw [div_eq_mul_inv, ← mul_assoc', ← div_eq_mul_inv]
  rw [le_div_iff' (one_add_sq_pos t)]
  -- Need 36 * (1 + t^2) ≤ 25 * (4 * t^2) = 100 * t^2, i.e. 36 ≤ 64 * t^2
  have hht : (3 : R) ≤ 4 * t := by
    have := (div_le_iff' (nat_pos (n := 4) (by decide))).mp ht
    rw [mul_comm' t 4] at this; exact this
  have hsq : (9 : R) ≤ (4 * t) * (4 * t) := by
    have h3 : (3 : R) * 3 = 9 := by grind
    rw [← h3]
    exact le_trans' (mul_le_mul_of_nonneg_left' hht (nat_nonneg 3))
      (mul_le_mul_of_nonneg_right' hht (le_trans' (nat_nonneg 3) hht))
  have h4sq : (4 * t) * (4 * t) = 16 * (t * t) := by grind
  rw [h4sq] at hsq
  have h36 : (36 : R) ≤ 64 * (t * t) := by
    have := mul_le_mul_of_nonneg_left' hsq (nat_nonneg 4)
    have c1 : (4 : R) * 9 = 36 := by grind
    have c2 : (4 : R) * (16 * (t * t)) = 64 * (t * t) := by grind
    rw [c1, c2] at this
    exact this
  have hL : (36 : R) * (1 + t * t) = 36 + 36 * (t * t) := by grind
  have hR : (25 : R) * (4 * (t * t)) = 64 * (t * t) + 36 * (t * t) := by grind
  rw [hL, hR]
  exact add_le_add_right' h36 (36 * (t * t))

theorem rot_fixed_iff {t : R} (ht : (3 : R) / 4 ≤ t) (x : Vec2 R) :
    rot t x = x ↔ x = vzero := by
  constructor
  · intro hfix
    have h0 : distSq (rot t x) x = 0 := by
      rw [hfix]; unfold distSq normSq vsub; dsimp; grind
    have hle := rot_disp_lower ht x
    rw [h0] at hle
    have hns0 : normSq x = 0 := by
      apply le_antisymm' _ (normSq_nonneg x)
      have hpos : (0 : R) < (36 : R) / 25 := div_pos' (nat_pos (by decide)) (nat_pos (by decide))
      apply le_of_not_lt'
      intro hlt
      exact not_le_of_lt' (mul_pos' hpos hlt) hle
    have hx1 : x.1 = 0 := Classical.byContradiction fun hne => by
      have hpos : (0 : R) < normSq x := by
        have := add_lt_add_of_lt_of_le' (sq_pos_of_ne_zero' hne) (sq_nonneg' x.2)
        rw [add_zero'] at this; exact this
      exact ne_of_gt' hpos hns0
    have hx2 : x.2 = 0 := Classical.byContradiction fun hne => by
      have hpos : (0 : R) < normSq x := by
        have := add_lt_add_of_le_of_lt' (sq_nonneg' x.1) (sq_pos_of_ne_zero' hne)
        rw [zero_add'] at this; exact this
      exact ne_of_gt' hpos hns0
    exact Prod.ext hx1 hx2
  · intro hx
    rw [hx]; unfold rot vzero; dsimp
    rw [mul_zero', mul_zero', sub_self', add_zero']

/-- Key exact bilinear identity on `∂C`:
    `bEll x (rot t x - x) = (-2 * t * (t - 3/4 + (3/4) * (x.1 - 2*x.2)^2)) / (1 + t^2)`. -/
theorem bEll_rot_sub_on_boundary (t : R) {x : Vec2 R} (hx : onBoundaryC x) :
    bEll x (vsub (rot t x) x) =
      -((2 * t) * ((t - 3 / 4) + (3 / 4) * ((x.1 - 2 * x.2) * (x.1 - 2 * x.2)))) / (1 + t * t) := by
  have hq : x.1 * x.1 + 4 * (x.2 * x.2) = 1 := hx
  have hc1 := cosR_sub_one t
  have hs : sinR t = (2 * t) * OrderedField.inv (1 + t * t) := rfl
  have h4 : (4 : R) * OrderedField.inv (4 : R) = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
  unfold bEll vsub rot; dsimp
  rw [div_eq_mul_inv] at hc1 ⊢
  have h34 : (3 : R) / 4 = 3 * OrderedField.inv 4 := rfl
  rw [h34]
  grind

/-- Every rotation `rot t` with `t > 3/4` is strictly inward on the ellipse `C`. -/
theorem rot_inward {t : R} (ht : (3 : R) / 4 < t) : IsInward (rot t) := by
  intro x hx
  let d := vsub (rot t x) x
  have hrot : rot t x = vadd x d := by
    apply Prod.ext <;> (unfold d vadd vsub; dsimp; grind)
  by_cases hself : inC (rot t x)
  · refine ⟨1, rot t x, le_of_lt' zero_lt_one', hself, ?_⟩
    apply Prod.ext <;> (unfold vadd vsmul vsub; dsimp; grind)
  · have hdx_ne : d ≠ vzero := by
      intro hd0
      have heq : rot t x = x := by
        rw [hrot, hd0]; apply Prod.ext <;> (unfold vadd vzero; dsimp; grind)
      exact hself (heq.symm ▸ hx)
    have hqd_pos : (0 : R) < qEll d := qEll_pos_of_ne_zero hdx_ne
    by_cases hbd : qEll x = 1
    · -- Case 1: x ∈ ∂C. Then bEll x d < 0!
      have ht_pos : (0 : R) < t := lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht
      have hB_neg : bEll x d < 0 := by
        rw [bEll_rot_sub_on_boundary t hbd]
        have h1 : (0 : R) < t - 3 / 4 := sub_pos_of_lt' ht
        have h2 : (0 : R) ≤ (3 / 4) * ((x.1 - 2 * x.2) * (x.1 - 2 * x.2)) :=
          mul_nonneg' (le_of_lt' (div_pos' (nat_pos (by decide)) (nat_pos (by decide)))) (sq_nonneg' _)
        have h3 : (0 : R) < (t - 3 / 4) + (3 / 4) * ((x.1 - 2 * x.2) * (x.1 - 2 * x.2)) := by
          have := add_lt_add_of_lt_of_le' h1 h2; rw [add_zero'] at this; exact this
        have h4 : (0 : R) < (2 * t) * ((t - 3 / 4) + (3 / 4) * ((x.1 - 2 * x.2) * (x.1 - 2 * x.2))) :=
          mul_pos' (mul_pos' (nat_pos (by decide)) ht_pos) h3
        have h5 : (0 : R) < ((2 * t) * ((t - 3 / 4) + (3 / 4) * ((x.1 - 2 * x.2) * (x.1 - 2 * x.2)))) / (1 + t * t) :=
          div_pos' h4 (one_add_sq_pos t)
        have h6 := neg_lt_neg' h5
        rw [neg_zero'] at h6
        have hneg_div : -(((2 * t) * ((t - 3 / 4) + (3 / 4) * ((x.1 - 2 * x.2) * (x.1 - 2 * x.2)))) / (1 + t * t)) =
            -((2 * t) * ((t - 3 / 4) + (3 / 4) * ((x.1 - 2 * x.2) * (x.1 - 2 * x.2)))) / (1 + t * t) := by
          simp only [div_eq_mul_inv]; grind
        rw [← hneg_div]; exact h6
      let lam := (-bEll x d) / qEll d
      have hlam_pos : (0 : R) < lam := div_pos' (neg_pos_of_neg' hB_neg) hqd_pos
      let u := vadd x (vsmul lam d)
      have hu_inC : inC u := by
        unfold inC u
        rw [qEll_vadd_vsmul, hbd]
        have hinner : 2 * bEll x d + lam * qEll d = bEll x d := by
          have hc : lam * qEll d = -bEll x d := div_mul_cancel' (-bEll x d) (ne_of_gt' hqd_pos)
          grind
        rw [hinner]
        have hneg : lam * bEll x d < 0 := by
          have hp : (0 : R) < lam * (-bEll x d) := mul_pos' hlam_pos (neg_pos_of_neg' hB_neg)
          rw [mul_neg'] at hp
          have := neg_lt_neg' hp; rw [neg_neg', neg_zero'] at this; exact this
        have := add_lt_add_left' hneg (1 : R)
        rw [add_zero'] at this
        exact le_of_lt' this
      refine ⟨1 / lam, u, le_of_lt' (div_pos' zero_lt_one' hlam_pos), hu_inC, ?_⟩
      have hsub : vsub u x = vsmul lam d := by
        apply Prod.ext <;> (unfold u vadd vsmul vsub; dsimp; grind)
      rw [hsub, hrot]
      have hinv : (1 / lam) * lam = 1 := div_mul_cancel' (1 : R) (ne_of_gt' hlam_pos)
      apply Prod.ext <;> (unfold vadd vsmul; dsimp; grind)
    · -- Case 2: qEll x < 1 (interior point).
      have hq_lt : qEll x < 1 := lt_iff'.mpr ⟨hx, fun h1 => hbd (le_antisymm' hx h1)⟩
      let M := 2 * absR (bEll x d) + qEll d + 1
      have hM_pos : (0 : R) < M := by
        have h1 : (0 : R) ≤ 2 * absR (bEll x d) + qEll d := by
          have := add_le_add' (mul_nonneg' (nat_nonneg 2) (absR_nonneg (bEll x d))) (le_of_lt' hqd_pos)
          rw [add_zero'] at this; exact this
        have := add_lt_add_of_le_of_lt' h1 zero_lt_one'
        rw [zero_add'] at this; exact this
      let lam := (1 - qEll x) / M
      have hlam_pos : (0 : R) < lam := div_pos' (sub_pos_of_lt' hq_lt) hM_pos
      have hlam_le1 : lam ≤ 1 := by
        rw [div_le_iff' hM_pos, one_mul']
        have h1 : 1 - qEll x ≤ 1 := sub_le_self_of_nonneg' (qEll_nonneg x)
        have h2 : (1 : R) ≤ M := by
          have h0 : (0 : R) ≤ 2 * absR (bEll x d) + qEll d := by
            have := add_le_add' (mul_nonneg' (nat_nonneg 2) (absR_nonneg (bEll x d))) (le_of_lt' hqd_pos)
            rw [add_zero'] at this; exact this
          have := add_le_add_right' h0 (1 : R); rw [zero_add'] at this; exact this
        exact le_trans' h1 h2
      let u := vadd x (vsmul lam d)
      have hu_inC : inC u := by
        unfold inC u
        rw [qEll_vadd_vsmul]
        have hterm : 2 * bEll x d + lam * qEll d ≤ M := by
          have h1 : 2 * bEll x d ≤ 2 * absR (bEll x d) :=
            mul_le_mul_of_nonneg_left' (le_absR_self _) (nat_nonneg 2)
          have h2 : lam * qEll d ≤ qEll d := by
            have := mul_le_mul_of_nonneg_right' hlam_le1 (le_of_lt' hqd_pos)
            rw [one_mul'] at this; exact this
          have h3 := add_le_add' h1 h2
          have h4 := add_le_add_left' (le_of_lt' zero_lt_one') (2 * absR (bEll x d) + qEll d)
          rw [add_zero'] at h4
          exact le_trans' h3 h4
        have hprod : lam * (2 * bEll x d + lam * qEll d) ≤ 1 - qEll x := by
          have h1 := mul_le_mul_of_nonneg_left' hterm (le_of_lt' hlam_pos)
          have hc : lam * M = 1 - qEll x := div_mul_cancel' (1 - qEll x) (ne_of_gt' hM_pos)
          rw [hc] at h1; exact h1
        have hsum := add_le_add_left' hprod (qEll x)
        have : qEll x + (1 - qEll x) = 1 := by grind
        rw [this] at hsum; exact hsum
      refine ⟨1 / lam, u, le_of_lt' (div_pos' zero_lt_one' hlam_pos), hu_inC, ?_⟩
      have hsub : vsub u x = vsmul lam d := by
        apply Prod.ext <;> (unfold u vadd vsmul vsub; dsimp; grind)
      rw [hsub, hrot]
      have hinv : (1 / lam) * lam = 1 := div_mul_cancel' (1 : R) (ne_of_gt' hlam_pos)
      apply Prod.ext <;> (unfold vadd vsmul; dsimp; grind)

/-- Exact infimum of `hSet (rot t) x` for `x ∈ ∂C`:
    when `bEll x d < 0` and `smax = (-2 * bEll x d) / qEll d < 1`,
    the exact infimum (indeed minimum) of `{λ ≥ 0 : λ x + (1 - λ) rot t x ∈ C}` is `1 - smax`. -/
theorem hSet_infimum_on_boundary (t : R) {x : Vec2 R} (hx : onBoundaryC x)
    (hB : bEll x (vsub (rot t x) x) < 0)
    (hsmax_lt1 : (-(2 * bEll x (vsub (rot t x) x))) / qEll (vsub (rot t x) x) < 1) :
    IsInfimum (hSet (rot t) x) (1 - (-(2 * bEll x (vsub (rot t x) x))) / qEll (vsub (rot t x) x)) := by
  let d := vsub (rot t x) x
  have hqd_pos : (0 : R) < qEll d := by
    apply qEll_pos_of_ne_zero
    intro hd0
    have hB0 : bEll x d = 0 := by rw [hd0]; unfold bEll vzero; dsimp; grind
    exact lt_irrefl' 0 (hB0 ▸ hB)
  let smax := (-(2 * bEll x d)) / qEll d
  have hsmax_pos : (0 : R) < smax :=
    div_pos' (neg_pos_of_neg' (by
      have hp : (0 : R) < 2 * (-bEll x d) := mul_pos' (nat_pos (by decide)) (neg_pos_of_neg' hB)
      rw [mul_neg'] at hp
      have := neg_lt_neg' hp; rw [neg_neg', neg_zero'] at this; exact this)) hqd_pos
  have hcomb_eq : ∀ lam : R, vcomb lam x (rot t x) = vadd x (vsmul (1 - lam) d) := by
    intro lam
    apply Prod.ext <;> (unfold vcomb vadd vsmul d vsub; dsimp; grind)
  have h1_sub_smax_in : hSet (rot t) x (1 - smax) := by
    refine ⟨le_of_lt' (sub_pos_of_lt' hsmax_lt1), ?_⟩
    unfold inC
    rw [hcomb_eq, qEll_vadd_vsmul, hx]
    have h1s : 1 - (1 - smax) = smax := by grind
    have hc : smax * qEll d = -(2 * bEll x d) := div_mul_cancel' (-(2 * bEll x d)) (ne_of_gt' hqd_pos)
    have hq1 : 1 + (1 - (1 - smax)) * (2 * bEll x d + (1 - (1 - smax)) * qEll d) = 1 := by
      rw [h1s, hc]; grind
    rw [hq1]; exact le_refl' 1
  constructor
  · intro lam hlam
    apply le_of_not_lt'
    intro hlt
    have hs_gt : smax < 1 - lam := by
      have h1 := neg_lt_neg' hlt
      have h2 := add_lt_add_left' h1 (1 : R)
      have hl : 1 + -(1 - smax) = smax := by grind
      have hr : 1 + -lam = 1 - lam := by grind
      rw [hl, hr] at h2; exact h2
    have hs_pos : (0 : R) < 1 - lam := lt_trans' hsmax_pos hs_gt
    have hquad_pos : (0 : R) < 2 * bEll x d + (1 - lam) * qEll d := by
      have h1 := mul_lt_mul_of_pos_right' hs_gt hqd_pos
      have hc : smax * qEll d = -(2 * bEll x d) := div_mul_cancel' (-(2 * bEll x d)) (ne_of_gt' hqd_pos)
      rw [hc] at h1
      have h2 := add_lt_add_left' h1 (2 * bEll x d)
      rw [add_right_neg'] at h2; exact h2
    have hq_gt1 : 1 < qEll (vcomb lam x (rot t x)) := by
      rw [hcomb_eq, qEll_vadd_vsmul, hx]
      have h := add_lt_add_left' (mul_pos' hs_pos hquad_pos) (1 : R)
      rw [add_zero'] at h; exact h
    exact not_le_of_lt' hq_gt1 hlam.2
  · intro b hb
    exact hb (1 - smax) h1_sub_smax_in

end Rotations

/-! ## Section 6: Exact Iteration on `∂C` and Master Invariant -/

section Iteration
variable {R : Type} [OrderedField R]

/-- Gap to the critical boundary point `u = 2v`. -/
def deltaOf (x : Vec2 R) : R := x.1 - 2 * x.2

/-- Sum coordinate `u + 2v`. -/
def sigmaOf (x : Vec2 R) : R := x.1 + 2 * x.2

/-- Rotation parameter `t(x) = 3/4 + Δ(x)² / 4`. -/
def tOf (x : Vec2 R) : R := (3 : R) / 4 + (deltaOf x * deltaOf x) / 4

/-- Displacement `d(x) = rot (t(x)) x - x`. -/
def dispOf (x : Vec2 R) : Vec2 R := vsub (rot (tOf x) x) x

/-- Exact step size `smax(x) = -2 B(x, d(x)) / q(d(x)) = 1 - h(x)`. -/
def smaxOf (x : Vec2 R) : R := (-(2 * bEll x (dispOf x))) / qEll (dispOf x)

/-- Exact next iterate `x' = x + smax(x) • d(x)`. -/
def nextX (x : Vec2 R) : Vec2 R := vadd x (vsmul (smaxOf x) (dispOf x))

/-- Initial rational point `x_0 = (21/29, 10/29) ∈ ∂C`. -/
def x0 : Vec2 R := ((21 : R) / 29, (10 : R) / 29)

/-- Sequence of iterates `{x_n}` of Algorithm (4). -/
def seqX : Nat → Vec2 R
  | 0 => x0
  | n + 1 => nextX (seqX n)

/-- Countable family of rotation parameters `t_n = t(x_n)`. -/
def tSeq (n : Nat) : R := tOf (seqX n)

/-- Countable family of planar rotations `T_n = rot (t_n)`. -/
def TSeq (n : Nat) : Vec2 R → Vec2 R := rot (tSeq n)

/-- Exact step-size parameters `smax_n = smax(x_n) = 1 - α_n`. -/
def smaxSeq (n : Nat) : R := smaxOf (seqX n)

/-- Exact control coefficients `α_n = 1 - smax_n`. -/
def alphaSeq (n : Nat) : R := 1 - smaxSeq n

/-- The polynomial factor `P(t, Δ, σ) = t² - (3/2)t(1 - Δ²) + 17/8 + (15/8)Δσ`. -/
def pFactor (x : Vec2 R) : R :=
  let t := tOf x
  let Δ := deltaOf x
  let σ := sigmaOf x
  t * t - ((3 : R) / 2) * t * (1 - Δ * Δ) + (17 : R) / 8 + ((15 : R) / 8) * (Δ * σ)

/-- Exact identity: `qEll (dispOf x) = (4 t² / (1 + t²)²) * pFactor x` on `∂C`. -/
theorem qEll_dispOf_eq {x : Vec2 R} (hx : onBoundaryC x) :
    qEll (dispOf x) =
      ((4 * (tOf x * tOf x)) / ((1 + tOf x * tOf x) * (1 + tOf x * tOf x))) * pFactor x := by
  have hq : x.1 * x.1 + 4 * (x.2 * x.2) = 1 := hx
  have hd : 1 + tOf x * tOf x ≠ 0 := one_add_sq_ne_zero (tOf x)
  have hd2 : (1 + tOf x * tOf x) * (1 + tOf x * tOf x) ≠ 0 :=
    ne_of_gt' (mul_pos' (one_add_sq_pos _) (one_add_sq_pos _))
  have hc1 := cosR_sub_one (tOf x)
  unfold qEll dispOf vsub rot pFactor deltaOf sigmaOf sinR
  dsimp
  grind

/-- Exact identity: `-(2 * bEll x (dispOf x)) = (4 t / (1 + t²)) * Δ²` on `∂C`. -/
theorem neg_two_bEll_dispOf_eq {x : Vec2 R} (hx : onBoundaryC x) :
    -(2 * bEll x (dispOf x)) = ((4 * tOf x) / (1 + tOf x * tOf x)) * (deltaOf x * deltaOf x) := by
  have hB := bEll_rot_sub_on_boundary (tOf x) hx
  have h4 : (4 : R) * OrderedField.inv 4 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
  unfold dispOf tOf deltaOf at hB ⊢
  simp only [div_eq_mul_inv] at hB ⊢
  grind

/-- Exact identity: `(dispOf x).1 - 2 * (dispOf x).2 = -(2 t / (1 + t²)) * (t Δ + 2 u + v)`. -/
theorem deltaOf_dispOf_eq (x : Vec2 R) :
    deltaOf (dispOf x) =
      -((2 * tOf x) / (1 + tOf x * tOf x)) * (tOf x * deltaOf x + 2 * x.1 + x.2) := by
  have hc1 := cosR_sub_one (tOf x)
  unfold deltaOf dispOf vsub rot sinR
  dsimp
  simp only [div_eq_mul_inv] at hc1 ⊢
  grind

/-- Exact identity: `σ² + Δ² = 2` on `∂C`. -/
theorem sigma_sq_add_delta_sq {x : Vec2 R} (hx : onBoundaryC x) :
    sigmaOf x * sigmaOf x + deltaOf x * deltaOf x = 2 := by
  have hq : x.1 * x.1 + 4 * (x.2 * x.2) = 1 := hx
  unfold sigmaOf deltaOf; grind

/-- Invariant predicate on `x ∈ ∂C`: `qEll x = 1`, `0 < u`, `0 < v`, `0 < Δ ≤ 1/29`. -/
def GoodPoint (x : Vec2 R) : Prop :=
  onBoundaryC x ∧ 0 < x.1 ∧ 0 < x.2 ∧ 0 < deltaOf x ∧ deltaOf x ≤ (1 : R) / 29

theorem x0_good : GoodPoint (x0 (R := R)) := by
  unfold GoodPoint onBoundaryC qEll deltaOf x0; dsimp
  have h29 : (0 : R) < 29 := nat_pos (by decide)
  have h29_ne : (29 : R) ≠ 0 := ne_of_gt' h29
  have h29_inv : (29 : R) * OrderedField.inv 29 = 1 := mul_inv_cancel' h29_ne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [div_eq_mul_inv]; grind
  · exact div_pos' (nat_pos (by decide)) h29
  · exact div_pos' (nat_pos (by decide)) h29
  · have : (21 : R) / 29 - 2 * (10 / 29) = 1 / 29 := by grind
    rw [this]; exact div_pos' zero_lt_one' h29
  · have : (21 : R) / 29 - 2 * (10 / 29) = 1 / 29 := by grind
    rw [this]; exact le_refl' _

/-- Bounds on `σ = u + 2v` for a `GoodPoint x`: `1 < σ < 3/2`. -/
theorem sigma_bounds {x : Vec2 R} (hg : GoodPoint x) :
    (1 : R) < sigmaOf x ∧ sigmaOf x < (3 : R) / 2 := by
  have hsig_pos : (0 : R) < sigmaOf x := by
    unfold sigmaOf
    have h1 := add_lt_add' hg.2.1 (mul_pos' (nat_pos (n := 2) (by decide)) hg.2.2.1)
    rw [add_zero'] at h1; exact h1
  have hsd := sigma_sq_add_delta_sq hg.1
  have hd_lt1 : deltaOf x < 1 := lt_of_le_of_lt' hg.2.2.2.2 (by
    rw [div_lt_iff' (nat_pos (n := 29) (by decide)), one_mul']; exact nat_lt (by decide))
  have hd2_lt1 : deltaOf x * deltaOf x < 1 := by
    have := mul_lt_mul_of_pos_left' hd_lt1 hg.2.2.2.1
    rw [mul_one'] at this
    exact lt_trans' this hd_lt1
  constructor
  · apply lt_of_not_le'
    intro hle
    have hsq : sigmaOf x * sigmaOf x ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left' hle (le_of_lt' hsig_pos)
      rw [mul_one'] at h1
      exact le_trans' h1 hle
    have hsum := add_lt_add_of_le_of_lt' hsq hd2_lt1
    have h11 : (1 : R) + 1 = 2 := by grind
    rw [hsd, h11] at hsum
    exact lt_irrefl' 2 hsum
  · apply lt_of_not_le'
    intro hle
    have h32_pos : (0 : R) < (3 : R) / 2 := div_pos' (nat_pos (by decide)) (nat_pos (by decide))
    have hsq : ((3 : R) / 2) * ((3 : R) / 2) ≤ sigmaOf x * sigmaOf x :=
      le_trans' (mul_le_mul_of_nonneg_left' hle (le_of_lt' h32_pos))
        (mul_le_mul_of_nonneg_right' hle (le_of_lt' hsig_pos))
    have h2lt : (2 : R) < ((3 : R) / 2) * ((3 : R) / 2) := by
      have h4 : (4 : R) * (((3 : R) / 2) * ((3 : R) / 2)) = 9 := by grind
      have h8 : (4 : R) * 2 = 8 := by grind
      have hlt : (4 : R) * 2 < (4 : R) * (((3 : R) / 2) * ((3 : R) / 2)) := by
        rw [h8, h4]; exact nat_lt (by decide)
      have := mul_lt_mul_of_pos_left' hlt (inv_pos_of_pos' (nat_pos (n := 4) (by decide)))
      rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' (nat_pos (n := 4) (by decide))), one_mul',
          ← mul_assoc', inv_mul_cancel' (ne_of_gt' (nat_pos (n := 4) (by decide))), one_mul'] at this
      exact this
    have hle2 : sigmaOf x * sigmaOf x ≤ 2 := by
      have := add_le_add_left' (sq_nonneg' (deltaOf x)) (sigmaOf x * sigmaOf x)
      rw [add_zero', hsd] at this; exact this
    exact not_le_of_lt' (lt_of_lt_of_le' h2lt hsq) hle2

/-- Bounds on `tOf x` for a `GoodPoint x`: `3/4 < tOf x < 4/5`. -/
theorem tOf_bounds {x : Vec2 R} (hg : GoodPoint x) :
    (3 : R) / 4 < tOf x ∧ tOf x < (4 : R) / 5 := by
  have hd_pos := hg.2.2.2.1
  have hd_le := hg.2.2.2.2
  have h4pos : (0 : R) < 4 := nat_pos (by decide)
  constructor
  · unfold tOf
    have hp : (0 : R) < (deltaOf x * deltaOf x) / 4 := div_pos' (mul_pos' hd_pos hd_pos) h4pos
    have := add_lt_add_left' hp ((3 : R) / 4)
    rw [add_zero'] at this; exact this
  · unfold tOf
    have hd2_le : deltaOf x * deltaOf x ≤ ((1 : R) / 29) * ((1 : R) / 29) :=
      le_trans' (mul_le_mul_of_nonneg_left' hd_le (le_of_lt' hd_pos))
        (mul_le_mul_of_nonneg_right' hd_le (le_of_lt' (div_pos' zero_lt_one' (nat_pos (by decide)))))
    have h15 : ((1 : R) / 29) * ((1 : R) / 29) < (1 : R) / 5 := by
      have h29p : (0 : R) < 29 := nat_pos (by decide)
      have h29i : (29 : R) * OrderedField.inv 29 = 1 := mul_inv_cancel' (ne_of_gt' h29p)
      have h5p : (0 : R) < 5 := nat_pos (by decide)
      have h5i : (5 : R) * OrderedField.inv 5 = 1 := mul_inv_cancel' (ne_of_gt' h5p)
      have hc : (0 : R) < (29 : R) * 29 * 5 := mul_pos' (mul_pos' h29p h29p) h5p
      have hlt : (29 : R) * 29 * 5 * (((1 : R) / 29) * ((1 : R) / 29)) <
          (29 : R) * 29 * 5 * ((1 : R) / 5) := by
        have hL : (29 : R) * 29 * 5 * (((1 : R) / 29) * ((1 : R) / 29)) = 5 := by
          simp only [div_eq_mul_inv]; grind
        have hR : (29 : R) * 29 * 5 * ((1 : R) / 5) = 841 := by
          simp only [div_eq_mul_inv]; grind
        rw [hL, hR]; exact nat_lt (by decide)
      have := mul_lt_mul_of_pos_left' hlt (inv_pos_of_pos' hc)
      rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' hc), one_mul',
          ← mul_assoc', inv_mul_cancel' (ne_of_gt' hc), one_mul'] at this
      exact this
    have hlt2 : (deltaOf x * deltaOf x) / 4 < ((1 : R) / 5) / 4 :=
      mul_lt_mul_of_pos_right' (lt_of_le_of_lt' hd2_le h15) (inv_pos_of_pos' h4pos)
    have hsum := add_lt_add_left' hlt2 ((3 : R) / 4)
    have heq : (3 : R) / 4 + ((1 : R) / 5) / 4 = (4 : R) / 5 := by
      have h4i : (4 : R) * OrderedField.inv 4 = 1 := mul_inv_cancel' (ne_of_gt' h4pos)
      have h5i : (5 : R) * OrderedField.inv 5 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
      simp only [div_eq_mul_inv]; grind
    rw [heq] at hsum
    exact hsum

/-- Bounds on `pFactor x` for a `GoodPoint x`: `25/16 ≤ pFactor x ≤ 2`. -/
theorem pFactor_bounds {x : Vec2 R} (hg : GoodPoint x) :
    (25 : R) / 16 ≤ pFactor x ∧ pFactor x ≤ 2 := by
  have ht := tOf_bounds hg
  have hsig := sigma_bounds hg
  have hd_pos := hg.2.2.2.1
  have hd_le := hg.2.2.2.2
  have hrewrite : pFactor x =
      (25 : R) / 16 + (tOf x - 3 / 4) * (tOf x - 3 / 4) +
      ((3 : R) / 2) * (tOf x * (deltaOf x * deltaOf x)) +
      ((15 : R) / 8) * (deltaOf x * sigmaOf x) := by
    unfold pFactor; dsimp; grind
  rw [hrewrite]
  have h32p : (0 : R) < (3 : R) / 2 := div_pos' (nat_pos (by decide)) (nat_pos (by decide))
  have h158p : (0 : R) < (15 : R) / 8 := div_pos' (nat_pos (by decide)) (nat_pos (by decide))
  have ht_pos : (0 : R) < tOf x :=
    lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht.1
  constructor
  · have h1 : (0 : R) ≤ (tOf x - 3 / 4) * (tOf x - 3 / 4) := sq_nonneg' _
    have h2 : (0 : R) ≤ ((3 : R) / 2) * (tOf x * (deltaOf x * deltaOf x)) :=
      mul_nonneg' (le_of_lt' h32p) (mul_nonneg' (le_of_lt' ht_pos) (sq_nonneg' _))
    have h3 : (0 : R) ≤ ((15 : R) / 8) * (deltaOf x * sigmaOf x) :=
      mul_nonneg' (le_of_lt' h158p) (mul_nonneg' (le_of_lt' hd_pos) (le_of_lt' (lt_trans' zero_lt_one' hsig.1)))
    have h12 : (0 : R) ≤ (tOf x - 3 / 4) * (tOf x - 3 / 4) + ((3 : R) / 2) * (tOf x * (deltaOf x * deltaOf x)) := by
      have := add_le_add' h1 h2; rw [add_zero'] at this; exact this
    have h123 : (0 : R) ≤ (tOf x - 3 / 4) * (tOf x - 3 / 4) + ((3 : R) / 2) * (tOf x * (deltaOf x * deltaOf x)) +
        ((15 : R) / 8) * (deltaOf x * sigmaOf x) := by
      have := add_le_add' h12 h3; rw [add_zero'] at this; exact this
    have hfin := add_le_add_left' h123 ((25 : R) / 16)
    rw [add_zero'] at hfin
    have heq : (25 : R) / 16 + ((tOf x - 3 / 4) * (tOf x - 3 / 4) +
        ((3 : R) / 2) * (tOf x * (deltaOf x * deltaOf x)) +
        ((15 : R) / 8) * (deltaOf x * sigmaOf x)) =
        (25 : R) / 16 + (tOf x - 3 / 4) * (tOf x - 3 / 4) +
        ((3 : R) / 2) * (tOf x * (deltaOf x * deltaOf x)) +
        ((15 : R) / 8) * (deltaOf x * sigmaOf x) := by grind
    rw [heq] at hfin; exact hfin
  · have ht_diff : tOf x - 3 / 4 ≤ (1 : R) / 4 := by
      have h1 : tOf x ≤ 1 := le_of_lt' (lt_trans' ht.2 (by
        rw [div_lt_iff' (nat_pos (by decide)), one_mul']; exact nat_lt (by decide)))
      have h2 := add_le_add_right' h1 (-(3 / 4 : R))
      have heq : (1 : R) + -(3 / 4) = 1 / 4 := by grind
      rw [← sub_eq_add_neg, heq] at h2; exact h2
    have hterm1 : (tOf x - 3 / 4) * (tOf x - 3 / 4) ≤ (1 : R) / 16 := by
      have hp : (0 : R) ≤ tOf x - 3 / 4 := le_of_lt' (sub_pos_of_lt' ht.1)
      have h := le_trans' (mul_le_mul_of_nonneg_left' ht_diff hp)
        (mul_le_mul_of_nonneg_right' ht_diff (le_of_lt' (div_pos' zero_lt_one' (nat_pos (by decide)))))
      have heq : ((1 : R) / 4) * ((1 : R) / 4) = 1 / 16 := by grind
      rw [heq] at h; exact h
    have hd_le10 : deltaOf x ≤ (1 : R) / 10 :=
      le_trans' hd_le (div_le_div_of_nat (by decide) (by decide) (by decide))
    have ht_le1 : tOf x ≤ 1 := le_of_lt' (lt_trans' ht.2 (by
      rw [div_lt_iff' (nat_pos (by decide)), one_mul']; exact nat_lt (by decide)))
    have hd2_le : deltaOf x * deltaOf x ≤ (1 : R) / 100 := by
      have h := le_trans' (mul_le_mul_of_nonneg_left' hd_le10 (le_of_lt' hd_pos))
        (mul_le_mul_of_nonneg_right' hd_le10 (le_of_lt' (div_pos' zero_lt_one' (nat_pos (by decide)))))
      have heq : ((1 : R) / 10) * ((1 : R) / 10) = 1 / 100 := by grind
      rw [heq] at h; exact h
    have hterm2 : ((3 : R) / 2) * (tOf x * (deltaOf x * deltaOf x)) ≤ (3 : R) / 200 := by
      have h1 : tOf x * (deltaOf x * deltaOf x) ≤ (1 : R) / 100 := by
        have h := mul_le_mul_of_nonneg_right' ht_le1 (sq_nonneg' (deltaOf x))
        rw [one_mul'] at h; exact le_trans' h hd2_le
      have h2 := mul_le_mul_of_nonneg_left' h1 (le_of_lt' h32p)
      have heq : ((3 : R) / 2) * ((1 : R) / 100) = 3 / 200 := by grind
      rw [heq] at h2; exact h2
    have hterm3 : ((15 : R) / 8) * (deltaOf x * sigmaOf x) ≤ (45 : R) / 160 := by
      have h1 : deltaOf x * sigmaOf x ≤ ((1 : R) / 10) * ((3 : R) / 2) :=
        le_trans' (mul_le_mul_of_nonneg_left' (le_of_lt' hsig.2) (le_of_lt' hd_pos))
          (mul_le_mul_of_nonneg_right' hd_le10 (le_of_lt' h32p))
      have h2 := mul_le_mul_of_nonneg_left' h1 (le_of_lt' h158p)
      have heq : ((15 : R) / 8) * (((1 : R) / 10) * ((3 : R) / 2)) = 45 / 160 := by grind
      rw [heq] at h2; exact h2
    have hsum := add_le_add' (add_le_add' (add_le_add_left' hterm1 ((25 : R) / 16)) hterm2) hterm3
    have hsum_eq : (25 : R) / 16 + 1 / 16 + 3 / 200 + 45 / 160 = 1537 / 800 := by grind
    rw [hsum_eq] at hsum
    have h1537 : (1537 : R) / 800 ≤ 2 := by
      rw [div_le_iff' (nat_pos (by decide))]
      have : (2 : R) * 800 = 1600 := by grind
      rw [this]; exact nat_le (by decide)
    exact le_trans' hsum h1537

/-- Exact simplified formula for `smaxOf x` on `∂C`:
    `smaxOf x = ((1 + t²) / t) * (Δ² / pFactor x)`. -/
theorem smaxOf_eq {x : Vec2 R} (hg : GoodPoint x) :
    smaxOf x = ((1 + tOf x * tOf x) / tOf x) * ((deltaOf x * deltaOf x) / pFactor x) := by
  have ht := tOf_bounds hg
  have ht_pos : (0 : R) < tOf x :=
    lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht.1
  have hp_pos : (0 : R) < pFactor x :=
    lt_of_lt_of_le' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) (pFactor_bounds hg).1
  unfold smaxOf
  rw [neg_two_bEll_dispOf_eq hg.1, qEll_dispOf_eq hg.1]
  have hd_pos : (0 : R) < 1 + tOf x * tOf x := one_add_sq_pos (tOf x)
  have hqd_pos : (0 : R) <
      ((4 * (tOf x * tOf x)) / ((1 + tOf x * tOf x) * (1 + tOf x * tOf x))) * pFactor x :=
    mul_pos' (div_pos' (mul_pos' (nat_pos (by decide)) (mul_pos' ht_pos ht_pos))
      (mul_pos' hd_pos hd_pos)) hp_pos
  -- Multiply both sides by the positive denominator
  have hmul : (((4 * tOf x) / (1 + tOf x * tOf x)) * (deltaOf x * deltaOf x)) =
      (((1 + tOf x * tOf x) / tOf x) * ((deltaOf x * deltaOf x) / pFactor x)) *
      (((4 * (tOf x * tOf x)) / ((1 + tOf x * tOf x) * (1 + tOf x * tOf x))) * pFactor x) := by
    have hti : tOf x * OrderedField.inv (tOf x) = 1 := mul_inv_cancel' (ne_of_gt' ht_pos)
    have hpi : pFactor x * OrderedField.inv (pFactor x) = 1 := mul_inv_cancel' (ne_of_gt' hp_pos)
    have hdi : (1 + tOf x * tOf x) * OrderedField.inv (1 + tOf x * tOf x) = 1 :=
      mul_inv_cancel' (ne_of_gt' hd_pos)
    have hdi2 : ((1 + tOf x * tOf x) * (1 + tOf x * tOf x)) *
        OrderedField.inv ((1 + tOf x * tOf x) * (1 + tOf x * tOf x)) = 1 :=
      mul_inv_cancel' (ne_of_gt' (mul_pos' hd_pos hd_pos))
    simp only [div_eq_mul_inv]
    have hinv_sq : OrderedField.inv ((1 + tOf x * tOf x) * (1 + tOf x * tOf x)) =
        OrderedField.inv (1 + tOf x * tOf x) * OrderedField.inv (1 + tOf x * tOf x) := by
      have hd := ne_of_gt' hd_pos
      have h := div_mul_div' (1 : R) (1 + tOf x * tOf x) (1 : R) (1 + tOf x * tOf x) hd hd
      simp only [div_eq_mul_inv, one_mul'] at h
      exact h.symm
    rw [hinv_sq]
    grind
  rw [hmul, mul_div_cancel' _ (ne_of_gt' hqd_pos)]

/-- Bounds on `(1 + t²) / t` for `t ∈ (3/4, 4/5)`: `41/20 < (1 + t²)/t < 25/12`. -/
theorem t_ratio_bounds {t : R} (ht1 : (3 : R) / 4 < t) (ht2 : t < (4 : R) / 5) :
    (41 : R) / 20 < (1 + t * t) / t ∧ (1 + t * t) / t < (25 : R) / 12 := by
  have ht_pos : (0 : R) < t := lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht1
  have hlt1 : t < 1 := lt_trans' ht2 (by rw [div_lt_iff' (nat_pos (by decide)), one_mul']; exact nat_lt (by decide))
  -- For 0 < a < b < 1, (1 + b^2)/b < (1 + a^2)/a since (1+a^2)*b - (1+b^2)*a = (b - a)*(1 - a*b) > 0
  have decr : ∀ a b : R, 0 < a → a < b → b < 1 → (1 + b * b) / b < (1 + a * a) / a := by
    intro a b ha hab hb1
    have hb : 0 < b := lt_trans' ha hab
    rw [div_lt_iff' hb, mul_comm' ((1 + a * a) / a) b, div_eq_mul_inv, ← mul_assoc', ← div_eq_mul_inv,
        lt_div_iff' ha]
    apply lt_of_sub_pos'
    have hfac : b * (1 + a * a) - (1 + b * b) * a = (b - a) * (1 - a * b) := by grind
    rw [hfac]
    have hab1 : a * b < 1 := by
      have h := mul_lt_mul_of_pos_left' hb1 ha
      rw [mul_one'] at h
      exact lt_trans' h (lt_trans' hab hb1)
    exact mul_pos' (sub_pos_of_lt' hab) (sub_pos_of_lt' hab1)
  constructor
  · have h := decr t ((4 : R) / 5) ht_pos ht2 (by
      rw [div_lt_iff' (nat_pos (by decide)), one_mul']; exact nat_lt (by decide))
    have heq : (1 + ((4 : R) / 5) * ((4 : R) / 5)) / ((4 : R) / 5) = 41 / 20 := by
      have h4i : (4 : R) * OrderedField.inv 4 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
      have h5i : (5 : R) * OrderedField.inv 5 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
      have h20i : (20 : R) * OrderedField.inv 20 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
      have h45i : ((4 : R) / 5) * OrderedField.inv ((4 : R) / 5) = 1 :=
        mul_inv_cancel' (ne_of_gt' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))))
      simp only [div_eq_mul_inv] at h45i ⊢; grind
    rw [heq] at h; exact h
  · have h := decr ((3 : R) / 4) t (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht1 hlt1
    have heq : (1 + ((3 : R) / 4) * ((3 : R) / 4)) / ((3 : R) / 4) = 25 / 12 := by
      have h3i : (3 : R) * OrderedField.inv 3 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
      have h4i : (4 : R) * OrderedField.inv 4 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
      have h12i : (12 : R) * OrderedField.inv 12 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
      have h34i : ((3 : R) / 4) * OrderedField.inv ((3 : R) / 4) = 1 :=
        mul_inv_cancel' (ne_of_gt' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))))
      simp only [div_eq_mul_inv] at h34i ⊢; grind
    rw [heq] at h; exact h

/-- Clean rational bounds on `smaxOf x` for any `GoodPoint x`:
    `Δ² < smaxOf x < (4/3) * Δ²`. -/
theorem smaxOf_bounds {x : Vec2 R} (hg : GoodPoint x) :
    deltaOf x * deltaOf x < smaxOf x ∧
    smaxOf x < ((4 : R) / 3) * (deltaOf x * deltaOf x) := by
  rw [smaxOf_eq hg]
  have ht := tOf_bounds hg
  have htr := t_ratio_bounds ht.1 ht.2
  have hp := pFactor_bounds hg
  have hd2_pos : (0 : R) < deltaOf x * deltaOf x := mul_pos' hg.2.2.2.1 hg.2.2.2.1
  have hp_pos : (0 : R) < pFactor x :=
    lt_of_lt_of_le' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) hp.1
  have h2p : (0 : R) < (2 : R) := nat_pos (by decide)
  have h25p : (0 : R) < (25 : R) / 16 := div_pos' (nat_pos (by decide)) (nat_pos (by decide))
  constructor
  · -- Lower bound: 1 < (41/20) / 2 = 41/40
    have h1 : (deltaOf x * deltaOf x) / 2 ≤ (deltaOf x * deltaOf x) / pFactor x :=
      div_le_div_of_nonneg_left' (le_of_lt' hd2_pos) hp_pos hp.2
    have h2 : ((41 : R) / 20) * ((deltaOf x * deltaOf x) / 2) <
        ((1 + tOf x * tOf x) / tOf x) * ((deltaOf x * deltaOf x) / pFactor x) :=
      lt_of_lt_of_le'
        (mul_lt_mul_of_pos_right' htr.1 (div_pos' hd2_pos h2p))
        (mul_le_mul_of_nonneg_left' h1 (le_of_lt' (lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) htr.1)))
    have hcoef : ((41 : R) / 20) * ((deltaOf x * deltaOf x) / 2) =
        ((41 : R) / 40) * (deltaOf x * deltaOf x) := by grind
    rw [hcoef] at h2
    have h1lt : (1 : R) < (41 : R) / 40 := by
      have : (1 : R) = 1 / 1 := by grind
      rw [this]; exact div_lt_div_of_nat (by decide) (by decide) (by decide)
    have hlt := mul_lt_mul_of_pos_right' h1lt hd2_pos
    rw [one_mul'] at hlt
    exact lt_trans' hlt h2
  · -- Upper bound: (25/12) / (25/16) = 4/3
    have h1 : (deltaOf x * deltaOf x) / pFactor x ≤ (deltaOf x * deltaOf x) / ((25 : R) / 16) :=
      div_le_div_of_nonneg_left' (le_of_lt' hd2_pos) h25p hp.1
    have h2 : ((1 + tOf x * tOf x) / tOf x) * ((deltaOf x * deltaOf x) / pFactor x) <
        ((25 : R) / 12) * ((deltaOf x * deltaOf x) / ((25 : R) / 16)) :=
      lt_of_le_of_lt'
        (mul_le_mul_of_nonneg_left' h1 (le_of_lt' (lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) htr.1)))
        (mul_lt_mul_of_pos_right' htr.2 (div_pos' hd2_pos h25p))
    have hcoef : ((25 : R) / 12) * ((deltaOf x * deltaOf x) / ((25 : R) / 16)) =
        ((4 : R) / 3) * (deltaOf x * deltaOf x) := by grind
    rw [hcoef] at h2
    exact h2

/-- Bounds on `deltaOf (dispOf x)` for a `GoodPoint x`: `-3 < deltaOf (dispOf x) < -6/5`. -/
theorem deltaOf_dispOf_bounds {x : Vec2 R} (hg : GoodPoint x) :
    -(3 : R) < deltaOf (dispOf x) ∧ deltaOf (dispOf x) < -((6 : R) / 5) := by
  rw [deltaOf_dispOf_eq]
  have ht := tOf_bounds hg
  have hsig := sigma_bounds hg
  have htr := t_ratio_bounds ht.1 ht.2
  have ht_pos : (0 : R) < tOf x :=
    lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht.1
  -- 2t/(1+t^2) = 2 / ((1+t^2)/t), so 24/25 < 2t/(1+t^2) < 40/41 < 1
  have hsin_gt : (24 : R) / 25 < (2 * tOf x) / (1 + tOf x * tOf x) := by
    rw [div_lt_iff' (nat_pos (by decide))]
    have h1 : (1 + tOf x * tOf x) * 12 < 25 * tOf x := by
      have h' := htr.2
      rw [div_lt_iff' ht_pos] at h'
      have h'' := mul_lt_mul_of_pos_right' h' (nat_pos (n := 12) (by decide))
      have heq : (25 : R) / 12 * tOf x * 12 = 25 * tOf x := by grind
      rw [heq] at h''; exact h''
    have h2 := mul_lt_mul_of_pos_left' h1 (nat_pos (n := 2) (by decide))
    have hL : (2 : R) * ((1 + tOf x * tOf x) * 12) = 24 * (1 + tOf x * tOf x) := by grind
    have hR : (2 : R) * (25 * tOf x) = (2 * tOf x) * 25 := by grind
    rw [hL, hR] at h2
    have h3 : (24 : R) < ((2 * tOf x) * 25) / (1 + tOf x * tOf x) :=
      (lt_div_iff' (one_add_sq_pos (tOf x))).mpr h2
    have h4 : ((2 * tOf x) * 25) / (1 + tOf x * tOf x) = ((2 * tOf x) / (1 + tOf x * tOf x)) * 25 := by grind
    rw [h4] at h3; exact h3
  have hsin_le1 : (2 * tOf x) / (1 + tOf x * tOf x) ≤ 1 := by
    rw [div_le_iff' (one_add_sq_pos (tOf x)), one_mul']
    apply le_of_sub_nonneg'
    have h : 1 + tOf x * tOf x - 2 * tOf x = (1 - tOf x) * (1 - tOf x) := by grind
    rw [h]; exact sq_nonneg' _
  -- Bounds on W = t*Δ + 2*u + v: 5/4 < W < 3
  have hW_eq : tOf x * deltaOf x + 2 * x.1 + x.2 =
      tOf x * deltaOf x + (((5 : R) / 4) * sigmaOf x + ((3 : R) / 4) * deltaOf x) := by
    unfold sigmaOf deltaOf; grind
  have hW_gt : (5 : R) / 4 < tOf x * deltaOf x + 2 * x.1 + x.2 := by
    rw [hW_eq]
    have h1 : (5 : R) / 4 < ((5 : R) / 4) * sigmaOf x := by
      have h := mul_lt_mul_of_pos_left' hsig.1 (div_pos' (nat_pos (n := 5) (by decide)) (nat_pos (n := 4) (by decide)))
      rw [mul_one'] at h; exact h
    have h2 : (0 : R) < tOf x * deltaOf x := mul_pos' ht_pos hg.2.2.2.1
    have h3 : (0 : R) < ((3 : R) / 4) * deltaOf x :=
      mul_pos' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) hg.2.2.2.1
    have h4 := add_lt_add' h2 (add_lt_add' h1 h3)
    have hL : (0 : R) + (5 / 4 + 0) = 5 / 4 := by grind
    rw [hL] at h4; exact h4
  have hW_lt : tOf x * deltaOf x + 2 * x.1 + x.2 < 3 := by
    rw [hW_eq]
    have h1 : ((5 : R) / 4) * sigmaOf x < (15 : R) / 8 := by
      have h := mul_lt_mul_of_pos_left' hsig.2 (div_pos' (nat_pos (n := 5) (by decide)) (nat_pos (n := 4) (by decide)))
      have he : ((5 : R) / 4) * ((3 : R) / 2) = 15 / 8 := by grind
      rw [he] at h; exact h
    have hd_lt1 : deltaOf x < 1 / 2 := lt_of_le_of_lt' hg.2.2.2.2 (div_lt_div_of_nat (by decide) (by decide) (by decide))
    have ht_lt1 : tOf x < 1 := lt_trans' ht.2 (by rw [div_lt_iff' (nat_pos (by decide)), one_mul']; exact nat_lt (by decide))
    have h2 : tOf x * deltaOf x < 1 / 2 := by
      have h := mul_lt_mul_of_pos_right' ht_lt1 hg.2.2.2.1
      rw [one_mul'] at h; exact lt_trans' h hd_lt1
    have h3 : ((3 : R) / 4) * deltaOf x < 1 / 2 := by
      have h := mul_lt_mul_of_pos_left' hd_lt1 (div_pos' (nat_pos (n := 3) (by decide)) (nat_pos (n := 4) (by decide)))
      have he : ((3 : R) / 4) * ((1 : R) / 2) = 3 / 8 := by grind
      rw [he] at h
      exact lt_trans' h (div_lt_div_of_nat (by decide) (by decide) (by decide))
    have h4 := add_lt_add' h2 (add_lt_add' h1 h3)
    have hR : (1 : R) / 2 + (15 / 8 + 1 / 2) = 23 / 8 := by grind
    rw [hR] at h4
    have h23 : (23 : R) / 8 < 3 := by
      rw [div_lt_iff' (nat_pos (by decide))]
      have : (3 : R) * 8 = 24 := by grind
      rw [this]; exact nat_lt (by decide)
    exact lt_trans' h4 h23
  constructor
  · -- -3 < -((2t/(1+t^2)) * W)
    have hpos_W : (0 : R) < tOf x * deltaOf x + 2 * x.1 + x.2 :=
      lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) hW_gt
    have hprod : ((2 * tOf x) / (1 + tOf x * tOf x)) * (tOf x * deltaOf x + 2 * x.1 + x.2) < 3 := by
      have h1 := mul_le_mul_of_nonneg_right' hsin_le1 (le_of_lt' hpos_W)
      rw [one_mul'] at h1
      exact lt_of_le_of_lt' h1 hW_lt
    have hneg := neg_lt_neg' hprod
    have heq : -(((2 * tOf x) / (1 + tOf x * tOf x)) * (tOf x * deltaOf x + 2 * x.1 + x.2)) =
        -((2 * tOf x) / (1 + tOf x * tOf x)) * (tOf x * deltaOf x + 2 * x.1 + x.2) := by grind
    rw [heq] at hneg; exact hneg
  · -- -((2t/(1+t^2)) * W) < -6/5
    have hprod : (6 : R) / 5 < ((2 * tOf x) / (1 + tOf x * tOf x)) * (tOf x * deltaOf x + 2 * x.1 + x.2) := by
      have h1 := mul_lt_mul_of_pos_right' hsin_gt (div_pos' (nat_pos (n := 5) (by decide)) (nat_pos (n := 4) (by decide)))
      have h2 := mul_lt_mul_of_pos_left' hW_gt (lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) hsin_gt)
      have h3 := lt_trans' h1 h2
      have h25i : (25 : R) * OrderedField.inv 25 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
      have h4i : (4 : R) * OrderedField.inv 4 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
      have h5i : (5 : R) * OrderedField.inv 5 = 1 := mul_inv_cancel' (ne_of_gt' (nat_pos (by decide)))
      have heq : ((24 : R) / 25) * ((5 : R) / 4) = 6 / 5 := by simp only [div_eq_mul_inv]; grind
      rw [heq] at h3; exact h3
    have hneg := neg_lt_neg' hprod
    have heq : -(((2 * tOf x) / (1 + tOf x * tOf x)) * (tOf x * deltaOf x + 2 * x.1 + x.2)) =
        -((2 * tOf x) / (1 + tOf x * tOf x)) * (tOf x * deltaOf x + 2 * x.1 + x.2) := by grind
    rw [heq] at hneg; exact hneg

/-- One-step preservation of `GoodPoint` and exact contraction bounds on `Δ`:
    `Δ * (1 - 4 * Δ) < deltaOf (nextX x) < Δ * (1 - (6/5) * Δ)`. -/
theorem nextX_delta_bounds {x : Vec2 R} (hg : GoodPoint x) :
    deltaOf x * (1 - 4 * deltaOf x) < deltaOf (nextX x) ∧
    deltaOf (nextX x) < deltaOf x * (1 - ((6 : R) / 5) * deltaOf x) := by
  have hs := smaxOf_bounds hg
  have hd := deltaOf_dispOf_bounds hg
  have hd_pos := hg.2.2.2.1
  have hs_pos : (0 : R) < smaxOf x := lt_trans' (mul_pos' hd_pos hd_pos) hs.1
  have hnext_delta : deltaOf (nextX x) = deltaOf x + smaxOf x * deltaOf (dispOf x) := by
    unfold deltaOf nextX vadd vsmul; dsimp; grind
  rw [hnext_delta]
  constructor
  · -- smax * deltaOf(disp) > (4/3 * Δ^2) * (-3) = -4 * Δ^2
    have h1 : -(3 : R) * smaxOf x < deltaOf (dispOf x) * smaxOf x :=
      mul_lt_mul_of_pos_right' hd.1 hs_pos
    have h2 : -(4 : R) * (deltaOf x * deltaOf x) < -(3 : R) * smaxOf x := by
      have h := mul_lt_mul_of_pos_left' hs.2 (nat_pos (n := 3) (by decide))
      have he : (3 : R) * (((4 : R) / 3) * (deltaOf x * deltaOf x)) = 4 * (deltaOf x * deltaOf x) := by grind
      rw [he] at h
      have hn := neg_lt_neg' h
      have hL : -(4 * (deltaOf x * deltaOf x)) = -(4 : R) * (deltaOf x * deltaOf x) := by grind
      have hR : -(3 * smaxOf x) = -(3 : R) * smaxOf x := by grind
      rw [hL, hR] at hn; exact hn
    have h3 : -(4 : R) * (deltaOf x * deltaOf x) < smaxOf x * deltaOf (dispOf x) := by
      rw [mul_comm' (smaxOf x)]; exact lt_trans' h2 h1
    have h4 := add_lt_add_left' h3 (deltaOf x)
    have hL : deltaOf x + -(4 : R) * (deltaOf x * deltaOf x) = deltaOf x * (1 - 4 * deltaOf x) := by grind
    rw [hL] at h4; exact h4
  · -- smax * deltaOf(disp) < Δ^2 * (-6/5) = -(6/5) * Δ^2
    have h1 : deltaOf (dispOf x) * smaxOf x < -((6 : R) / 5) * smaxOf x :=
      mul_lt_mul_of_pos_right' hd.2 hs_pos
    have h2 : -((6 : R) / 5) * smaxOf x < -((6 : R) / 5) * (deltaOf x * deltaOf x) := by
      have h := mul_lt_mul_of_pos_left' hs.1 (div_pos' (nat_pos (n := 6) (by decide)) (nat_pos (n := 5) (by decide)))
      have hn := neg_lt_neg' h
      have hL : -((6 : R) / 5 * smaxOf x) = -((6 : R) / 5) * smaxOf x := by grind
      have hR : -((6 : R) / 5 * (deltaOf x * deltaOf x)) = -((6 : R) / 5) * (deltaOf x * deltaOf x) := by grind
      rw [hL, hR] at hn; exact hn
    have h3 : smaxOf x * deltaOf (dispOf x) < -((6 : R) / 5) * (deltaOf x * deltaOf x) := by
      rw [mul_comm' (smaxOf x)]; exact lt_trans' h1 h2
    have h4 := add_lt_add_left' h3 (deltaOf x)
    have hR : deltaOf x + -((6 : R) / 5) * (deltaOf x * deltaOf x) =
        deltaOf x * (1 - ((6 : R) / 5) * deltaOf x) := by grind
    rw [hR] at h4; exact h4

/-- `nextX x` remains a `GoodPoint` whenever `x` is a `GoodPoint`. -/
theorem nextX_good {x : Vec2 R} (hg : GoodPoint x) : GoodPoint (nextX x) := by
  have hd_pos := hg.2.2.2.1
  have hd_le := hg.2.2.2.2
  have hnb := nextX_delta_bounds hg
  -- 1. qEll (nextX x) = 1
  have hbd : onBoundaryC (nextX x) := by
    unfold onBoundaryC nextX smaxOf
    rw [qEll_vadd_vsmul, hg.1]
    have hqd_pos : (0 : R) < qEll (dispOf x) := by
      rw [qEll_dispOf_eq hg.1]
      have ht := tOf_bounds hg
      have ht_pos : (0 : R) < tOf x :=
        lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht.1
      have hp_pos : (0 : R) < pFactor x :=
        lt_of_lt_of_le' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) (pFactor_bounds hg).1
      exact mul_pos' (div_pos' (mul_pos' (nat_pos (by decide)) (mul_pos' ht_pos ht_pos))
        (mul_pos' (one_add_sq_pos _) (one_add_sq_pos _))) hp_pos
    have hqd_ne := ne_of_gt' hqd_pos
    grind
  -- 2. 0 < deltaOf (nextX x) < deltaOf x ≤ 1/29
  have h1_4d : (0 : R) < 1 - 4 * deltaOf x := by
    apply sub_pos_of_lt'
    have h1 := mul_le_mul_of_nonneg_left' hd_le (nat_nonneg 4)
    have h2 : (4 : R) * ((1 : R) / 29) < 1 := by
      have he : (4 : R) * ((1 : R) / 29) = 4 / 29 := by grind
      rw [he, div_lt_iff' (nat_pos (n := 29) (by decide)), one_mul']
      exact nat_lt (by decide)
    exact lt_of_le_of_lt' h1 h2
  have hdn_pos : (0 : R) < deltaOf (nextX x) := lt_trans' (mul_pos' hd_pos h1_4d) hnb.1
  have hdn_lt : deltaOf (nextX x) < deltaOf x := by
    have h1 : 1 - ((6 : R) / 5) * deltaOf x < 1 :=
      sub_lt_self_of_pos' (mul_pos' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) hd_pos)
    have h2 := mul_lt_mul_of_pos_left' h1 hd_pos
    rw [mul_one'] at h2
    exact lt_trans' hnb.2 h2
  have hdn_le : deltaOf (nextX x) ≤ (1 : R) / 29 := le_trans' (le_of_lt' hdn_lt) hd_le
  -- 3. 0 < (nextX x).1 and 0 < (nextX x).2
  -- Note: x_2 = (σ - Δ)/4; show (nextX x).2 > x.2 > 0!
  -- Actually (dispOf x).2 = s*u + (c-1)*v = (2t/(1+t^2))*(u - t*v) > 0 since u > 2v > t*v!
  have hv_inc : x.2 < (nextX x).2 := by
    have hs_pos : (0 : R) < smaxOf x := lt_trans' (mul_pos' hd_pos hd_pos) (smaxOf_bounds hg).1
    have ht := tOf_bounds hg
    have ht_pos : (0 : R) < tOf x :=
      lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht.1
    have hdisp2 : (dispOf x).2 = ((2 * tOf x) / (1 + tOf x * tOf x)) * (x.1 - tOf x * x.2) := by
      have hc1 := cosR_sub_one (tOf x)
      unfold dispOf vsub rot sinR; dsimp; grind
    have hu_gt_tv : (0 : R) < x.1 - tOf x * x.2 := by
      have htv : tOf x * x.2 < 2 * x.2 :=
        mul_lt_mul_of_pos_right' (lt_trans' ht.2 (by
          rw [div_lt_iff' (nat_pos (by decide))]
          have : (2 : R) * 5 = 10 := by grind
          rw [this]; exact nat_lt (by decide))) hg.2.2.1
      have h2v_lt_u : 2 * x.2 < x.1 := lt_of_sub_pos' hd_pos
      exact sub_pos_of_lt' (lt_trans' htv h2v_lt_u)
    have hd2_pos : (0 : R) < (dispOf x).2 := by
      rw [hdisp2]
      exact mul_pos' (div_pos' (mul_pos' (nat_pos (by decide)) ht_pos) (one_add_sq_pos _)) hu_gt_tv
    have hstep_pos : (0 : R) < smaxOf x * (dispOf x).2 := mul_pos' hs_pos hd2_pos
    have h := add_lt_add_left' hstep_pos x.2
    rw [add_zero'] at h; exact h
  have hv_pos : (0 : R) < (nextX x).2 := lt_trans' hg.2.2.1 hv_inc
  have hu_pos : (0 : R) < (nextX x).1 :=
    lt_trans' (mul_pos' (nat_pos (n := 2) (by decide)) hv_pos) (lt_of_sub_pos' hdn_pos)
  exact ⟨hbd, hu_pos, hv_pos, hdn_pos, hdn_le⟩

/-- Strict monotonicity of `smaxOf`: `smaxOf (nextX x) < smaxOf x` for every `GoodPoint x`.
    Hence `alphaSeq` is strictly increasing and `α_{n+1} = max(α_n, h_{n+1}(x_{n+1})) = h_{n+1}(x_{n+1})`. -/
theorem smaxOf_nextX_lt {x : Vec2 R} (hg : GoodPoint x) :
    smaxOf (nextX x) < smaxOf x := by
  have hg' := nextX_good hg
  rw [smaxOf_eq hg', smaxOf_eq hg]
  have hd_pos := hg.2.2.2.1
  have hd_le := hg.2.2.2.2
  have hd'_pos := hg'.2.2.2.1
  have hnb := nextX_delta_bounds hg
  have ht := tOf_bounds hg
  have ht' := tOf_bounds hg'
  have hsig := sigma_bounds hg
  have hsig' := sigma_bounds hg'
  have hp := pFactor_bounds hg
  have hp' := pFactor_bounds hg'
  have hd_decr : deltaOf (nextX x) < deltaOf x := by
    have h1 : 1 - ((6 : R) / 5) * deltaOf x < 1 :=
      sub_lt_self_of_pos' (mul_pos' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) hd_pos)
    have h2 := mul_lt_mul_of_pos_left' h1 hd_pos
    rw [mul_one'] at h2
    exact lt_trans' hnb.2 h2
  have ht_decr : tOf (nextX x) < tOf x := by
    unfold tOf
    have hd2_lt : deltaOf (nextX x) * deltaOf (nextX x) < deltaOf x * deltaOf x :=
      lt_trans' (mul_lt_mul_of_pos_left' hd_decr hd'_pos) (mul_lt_mul_of_pos_right' hd_decr hd_pos)
    exact add_lt_add_left' (mul_lt_mul_of_pos_right' hd2_lt (inv_pos_of_pos' (nat_pos (n := 4) (by decide)))) _
  have hsig_incr : sigmaOf x < sigmaOf (nextX x) := by
    apply lt_of_not_le'
    intro hle
    have hsig_pos : (0 : R) < sigmaOf x := lt_trans' zero_lt_one' hsig.1
    have hsig'_pos : (0 : R) < sigmaOf (nextX x) := lt_trans' zero_lt_one' hsig'.1
    have hsq : sigmaOf (nextX x) * sigmaOf (nextX x) ≤ sigmaOf x * sigmaOf x :=
      le_trans' (mul_le_mul_of_nonneg_left' hle (le_of_lt' hsig'_pos))
        (mul_le_mul_of_nonneg_right' hle (le_of_lt' hsig_pos))
    have hd2_lt : deltaOf (nextX x) * deltaOf (nextX x) < deltaOf x * deltaOf x :=
      lt_trans' (mul_lt_mul_of_pos_left' hd_decr hd'_pos) (mul_lt_mul_of_pos_right' hd_decr hd_pos)
    have hsum := add_lt_add_of_le_of_lt' hsq hd2_lt
    rw [sigma_sq_add_delta_sq hg'.1, sigma_sq_add_delta_sq hg.1] at hsum
    exact lt_irrefl' 2 hsum
  -- Factor 1: ((1 + t'^2)/t') / ((1 + t^2)/t) < 1 + Δ^2
  -- Directly: (1 + t'^2)/t' < (1 + Δ^2) * ((1 + t^2)/t)
  have ht_pos : (0 : R) < tOf x := lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht.1
  have ht'_pos : (0 : R) < tOf (nextX x) := lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht'.1
  have hfac1 : (1 + tOf (nextX x) * tOf (nextX x)) / tOf (nextX x) <
      (1 + deltaOf x * deltaOf x) * ((1 + tOf x * tOf x) / tOf x) := by
    have hdiff : (1 + tOf (nextX x) * tOf (nextX x)) / tOf (nextX x) - (1 + tOf x * tOf x) / tOf x =
        (tOf x - tOf (nextX x)) * ((1 - tOf x * tOf (nextX x)) / (tOf x * tOf (nextX x))) := by
      have h1 := ne_of_gt' ht_pos
      have h2 := ne_of_gt' ht'_pos
      have h3 := ne_of_gt' (mul_pos' ht_pos ht'_pos)
      grind
    have htdiff : tOf x - tOf (nextX x) < deltaOf x * deltaOf x := by
      unfold tOf
      have h : (3 : R) / 4 + deltaOf x * deltaOf x / 4 - ((3 : R) / 4 + deltaOf (nextX x) * deltaOf (nextX x) / 4) =
          (deltaOf x * deltaOf x - deltaOf (nextX x) * deltaOf (nextX x)) / 4 := by grind
      rw [h]
      have h1 : deltaOf x * deltaOf x - deltaOf (nextX x) * deltaOf (nextX x) < deltaOf x * deltaOf x :=
        sub_lt_self_of_pos' (mul_pos' hd'_pos hd'_pos)
      have h2 : (deltaOf x * deltaOf x - deltaOf (nextX x) * deltaOf (nextX x)) / 4 < (deltaOf x * deltaOf x) / 4 :=
        mul_lt_mul_of_pos_right' h1 (inv_pos_of_pos' (nat_pos (n := 4) (by decide)))
      have h3 : (deltaOf x * deltaOf x) / 4 < deltaOf x * deltaOf x := by
        rw [div_lt_iff' (nat_pos (n := 4) (by decide))]
        have := mul_lt_mul_of_pos_left' (nat_lt (n := 4) (m := 1) (by decide)) (mul_pos' hd_pos hd_pos)
        rw [mul_one'] at this; exact this
      exact lt_trans' h2 h3
    have hfrac : (1 - tOf x * tOf (nextX x)) / (tOf x * tOf (nextX x)) < 2 := by
      rw [div_lt_iff' (mul_pos' ht_pos ht'_pos)]
      -- 1 - t*t' < 2*t*t' ↔ 1 < 3*t*t' (and t, t' > 3/4 ⇒ 3*t*t' > 27/16 > 1!)
      have hprod : (9 : R) / 16 < tOf x * tOf (nextX x) := by
        have h1 := mul_lt_mul_of_pos_right' ht.1 (div_pos' (nat_pos (n := 3) (by decide)) (nat_pos (n := 4) (by decide)))
        have h2 := mul_lt_mul_of_pos_left' ht'.1 ht_pos
        have he : ((3 : R) / 4) * ((3 : R) / 4) = 9 / 16 := by grind
        rw [he] at h1
        exact lt_trans' h1 h2
      have h3p : (1 : R) < 3 * (tOf x * tOf (nextX x)) := by
        have h1 := mul_lt_mul_of_pos_left' hprod (nat_pos (n := 3) (by decide))
        have he : (3 : R) * ((9 : R) / 16) = 27 / 16 := by grind
        rw [he] at h1
        have h1lt : (1 : R) < 27 / 16 := by
          rw [lt_div_iff' (nat_pos (by decide)), one_mul']; exact nat_lt (by decide)
        exact lt_trans' h1lt h1
      apply lt_of_sub_pos'
      have h : 2 * (tOf x * tOf (nextX x)) - (1 - tOf x * tOf (nextX x)) = 3 * (tOf x * tOf (nextX x)) - 1 := by grind
      rw [h]; exact sub_pos_of_lt' h3p
    have hprod_lt : (tOf x - tOf (nextX x)) * ((1 - tOf x * tOf (nextX x)) / (tOf x * tOf (nextX x))) <
        2 * (deltaOf x * deltaOf x) := by
      have htd_pos : (0 : R) < tOf x - tOf (nextX x) := sub_pos_of_lt' ht_decr
      have h1 := mul_lt_mul_of_pos_left' hfrac htd_pos
      have h2 := mul_lt_mul_of_pos_left' htdiff (nat_pos (n := 2) (by decide))
      rw [mul_comm' (tOf x - tOf (nextX x)) 2] at h1
      exact lt_trans' h1 h2
    have htr := t_ratio_bounds ht.1 ht.2
    have h2lt_ratio : (2 : R) < (1 + tOf x * tOf x) / tOf x := by
      have h2_41 : (2 : R) < (41 : R) / 20 := by
        rw [lt_div_iff' (nat_pos (by decide))]
        have : (2 : R) * 20 = 40 := by grind
        rw [this]; exact nat_lt (by decide)
      exact lt_trans' h2_41 htr.1
    have hstep : (1 + tOf (nextX x) * tOf (nextX x)) / tOf (nextX x) - (1 + tOf x * tOf x) / tOf x <
        (deltaOf x * deltaOf x) * ((1 + tOf x * tOf x) / tOf x) := by
      rw [hdiff]
      have h := mul_lt_mul_of_pos_left' h2lt_ratio (mul_pos' hd_pos hd_pos)
      rw [mul_comm' (deltaOf x * deltaOf x) 2] at h
      exact lt_trans' hprod_lt h
    have hfin := add_lt_add_right' hstep ((1 + tOf x * tOf x) / tOf x)
    have hL : (1 + tOf (nextX x) * tOf (nextX x)) / tOf (nextX x) - (1 + tOf x * tOf x) / tOf x +
        (1 + tOf x * tOf x) / tOf x = (1 + tOf (nextX x) * tOf (nextX x)) / tOf (nextX x) := by grind
    have hR : deltaOf x * deltaOf x * ((1 + tOf x * tOf x) / tOf x) + (1 + tOf x * tOf x) / tOf x =
        (1 + deltaOf x * deltaOf x) * ((1 + tOf x * tOf x) / tOf x) := by grind
    rw [hL, hR] at hfin; exact hfin
  -- Factor 2: pFactor x < (1 + 12 * Δ^2) * pFactor (nextX x)
  have hfac2 : pFactor x < (1 + 12 * (deltaOf x * deltaOf x)) * pFactor (nextX x) := by
    have hdiff_eq : pFactor x - pFactor (nextX x) =
        ((tOf x - 3 / 4) * (tOf x - 3 / 4) - (tOf (nextX x) - 3 / 4) * (tOf (nextX x) - 3 / 4)) +
        ((3 : R) / 2) * (tOf x * (deltaOf x * deltaOf x) - tOf (nextX x) * (deltaOf (nextX x) * deltaOf (nextX x))) +
        ((15 : R) / 8) * (deltaOf x * sigmaOf x - deltaOf (nextX x) * sigmaOf (nextX x)) := by
      unfold pFactor; dsimp; grind
    -- Bound each of the 3 pieces in terms of Δ^2:
    have hp1 : (tOf x - 3 / 4) * (tOf x - 3 / 4) - (tOf (nextX x) - 3 / 4) * (tOf (nextX x) - 3 / 4) ≤
        deltaOf x * deltaOf x := by
      have ht_d : tOf x - 3 / 4 = (deltaOf x * deltaOf x) / 4 := by unfold tOf; grind
      rw [ht_d]
      have hsub := sub_le_self_of_nonneg' (a := ((deltaOf x * deltaOf x) / 4) * ((deltaOf x * deltaOf x) / 4))
        (sq_nonneg' (tOf (nextX x) - 3 / 4))
      have hd2_le1 : deltaOf x * deltaOf x ≤ 1 := by
        have hd_le1 : deltaOf x ≤ 1 := le_trans' hd_le (by
          rw [div_le_iff' (nat_pos (n := 29) (by decide)), one_mul']; exact nat_le (by decide))
        have h := mul_le_mul_of_nonneg_left' hd_le1 (le_of_lt' hd_pos)
        rw [mul_one'] at h; exact le_trans' h hd_le1
      have hsq : ((deltaOf x * deltaOf x) / 4) * ((deltaOf x * deltaOf x) / 4) ≤ deltaOf x * deltaOf x := by
        have h1 : (deltaOf x * deltaOf x) / 4 ≤ deltaOf x * deltaOf x := by
          rw [div_le_iff' (nat_pos (n := 4) (by decide))]
          have := mul_le_mul_of_nonneg_left' (nat_le (m := 1) (n := 4) (by decide)) (sq_nonneg' (deltaOf x))
          rw [mul_one'] at this; exact this
        have h2 : (deltaOf x * deltaOf x) / 4 ≤ 1 := le_trans' h1 hd2_le1
        have h3 := mul_le_mul_of_nonneg_right' h2 (div_nonneg' (sq_nonneg' (deltaOf x)) (nat_pos (n := 4) (by decide)))
        rw [one_mul'] at h3
        exact le_trans' h3 h1
      exact le_trans' hsub hsq
    have hp2 : ((3 : R) / 2) * (tOf x * (deltaOf x * deltaOf x) - tOf (nextX x) * (deltaOf (nextX x) * deltaOf (nextX x))) ≤
        ((3 : R) / 2) * (deltaOf x * deltaOf x) := by
      apply mul_le_mul_of_nonneg_left' _ (le_of_lt' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))))
      have hsub := sub_le_self_of_nonneg' (a := tOf x * (deltaOf x * deltaOf x))
        (mul_nonneg' (le_of_lt' ht'_pos) (sq_nonneg' (deltaOf (nextX x))))
      have ht_le1 : tOf x ≤ 1 := le_of_lt' (lt_trans' ht.2 (by
        rw [div_lt_iff' (nat_pos (by decide)), one_mul']; exact nat_lt (by decide)))
      have h1 := mul_le_mul_of_nonneg_right' ht_le1 (sq_nonneg' (deltaOf x))
      rw [one_mul'] at h1
      exact le_trans' hsub h1
    have hp3 : ((15 : R) / 8) * (deltaOf x * sigmaOf x - deltaOf (nextX x) * sigmaOf (nextX x)) <
        12 * (deltaOf x * deltaOf x) := by
      -- Δ σ - Δ' σ' < (Δ - Δ') σ < (4 Δ^2) * (3/2) = 6 Δ^2, and (15/8) * 6 = 45/4 < 12!
      have h1 : deltaOf x * sigmaOf x - deltaOf (nextX x) * sigmaOf (nextX x) <
          (deltaOf x - deltaOf (nextX x)) * sigmaOf x := by
        apply lt_of_sub_pos'
        have h : (deltaOf x - deltaOf (nextX x)) * sigmaOf x -
            (deltaOf x * sigmaOf x - deltaOf (nextX x) * sigmaOf (nextX x)) =
            deltaOf (nextX x) * (sigmaOf (nextX x) - sigmaOf x) := by grind
        rw [h]
        exact mul_pos' hd'_pos (sub_pos_of_lt' hsig_incr)
      have hdd : deltaOf x - deltaOf (nextX x) < 4 * (deltaOf x * deltaOf x) := by
        have h := neg_lt_neg' hnb.1
        have h' := add_lt_add_left' h (deltaOf x)
        have hL : deltaOf x + -(deltaOf (nextX x)) = deltaOf x - deltaOf (nextX x) := by grind
        have hR : deltaOf x + -(deltaOf x * (1 - 4 * deltaOf x)) = 4 * (deltaOf x * deltaOf x) := by grind
        rw [hL, hR] at h'; exact h'
      have h2 : (deltaOf x - deltaOf (nextX x)) * sigmaOf x < (4 * (deltaOf x * deltaOf x)) * ((3 : R) / 2) :=
        lt_trans' (mul_lt_mul_of_pos_right' hdd (lt_trans' zero_lt_one' hsig.1))
          (mul_lt_mul_of_pos_left' hsig.2 (mul_pos' (nat_pos (by decide)) (mul_pos' hd_pos hd_pos)))
      have h3 := mul_lt_mul_of_pos_left' (lt_trans' h1 h2)
        (div_pos' (nat_pos (n := 15) (by decide)) (nat_pos (n := 8) (by decide)))
      have he : ((15 : R) / 8) * (4 * (deltaOf x * deltaOf x) * ((3 : R) / 2)) =
          ((45 : R) / 4) * (deltaOf x * deltaOf x) := by grind
      rw [he] at h3
      have h45 : ((45 : R) / 4) < 12 := by
        rw [div_lt_iff' (nat_pos (by decide))]
        have : (12 : R) * 4 = 48 := by grind
        rw [this]; exact nat_lt (by decide)
      exact lt_trans' h3 (mul_lt_mul_of_pos_right' h45 (mul_pos' hd_pos hd_pos))
    -- Total: pFactor x - pFactor (nextX x) < (1 + 3/2 + 12) Δ^2 = (29/2) Δ^2 < 12 * (25/16) Δ^2 = (75/4) Δ^2 ≤ 12 Δ^2 * pFactor (nextX x)!
    have htot : pFactor x - pFactor (nextX x) < ((29 : R) / 2) * (deltaOf x * deltaOf x) := by
      rw [hdiff_eq]
      have h := add_lt_add_of_le_of_lt' (add_le_add' hp1 hp2) hp3
      have hR : deltaOf x * deltaOf x + ((3 : R) / 2) * (deltaOf x * deltaOf x) + 12 * (deltaOf x * deltaOf x) =
          ((29 : R) / 2) * (deltaOf x * deltaOf x) := by grind
      rw [hR] at h; exact h
    have h29_75 : ((29 : R) / 2) * (deltaOf x * deltaOf x) < 12 * (deltaOf x * deltaOf x) * pFactor (nextX x) := by
      have h1 : ((29 : R) / 2) * (deltaOf x * deltaOf x) < ((75 : R) / 4) * (deltaOf x * deltaOf x) :=
        mul_lt_mul_of_pos_right' (div_lt_div_of_nat (by decide) (by decide) (by decide)) (mul_pos' hd_pos hd_pos)
      have h2 : ((75 : R) / 4) * (deltaOf x * deltaOf x) ≤ 12 * (deltaOf x * deltaOf x) * pFactor (nextX x) := by
        have h := mul_le_mul_of_nonneg_left' hp'.1 (mul_nonneg' (nat_nonneg 12) (sq_nonneg' (deltaOf x)))
        have he : 12 * (deltaOf x * deltaOf x) * ((25 : R) / 16) = ((75 : R) / 4) * (deltaOf x * deltaOf x) := by grind
        rw [he] at h; exact h
      exact lt_of_lt_of_le' h1 h2
    have hfin := add_lt_add_right' (lt_trans' htot h29_75) (pFactor (nextX x))
    have hL : pFactor x - pFactor (nextX x) + pFactor (nextX x) = pFactor x := by grind
    have hR : 12 * (deltaOf x * deltaOf x) * pFactor (nextX x) + pFactor (nextX x) =
        (1 + 12 * (deltaOf x * deltaOf x)) * pFactor (nextX x) := by grind
    rw [hL, hR] at hfin; exact hfin
  -- Factor 3: (1 + Δ^2) * (1 + 12 Δ^2) * (1 - (6/5) Δ)^2 < 1 for 0 < Δ ≤ 1/29!
  have hfac3 : (1 + deltaOf x * deltaOf x) * (1 + 12 * (deltaOf x * deltaOf x)) *
      ((1 - ((6 : R) / 5) * deltaOf x) * (1 - ((6 : R) / 5) * deltaOf x)) < 1 := by
    have hd2_le_d : deltaOf x * deltaOf x ≤ ((1 : R) / 29) * deltaOf x :=
      mul_le_mul_of_nonneg_right' hd_le (le_of_lt' hd_pos)
    have h12 : (1 + deltaOf x * deltaOf x) * (1 + 12 * (deltaOf x * deltaOf x)) ≤ 1 + deltaOf x := by
      -- (1 + Δ^2)(1 + 12 Δ^2) = 1 + 13 Δ^2 + 12 Δ^4 ≤ 1 + 14 Δ^2 ≤ 1 + (14/29) Δ ≤ 1 + Δ!
      have hd2_le1 : deltaOf x * deltaOf x ≤ 1 := by
        have hd_le1 : deltaOf x ≤ 1 := le_trans' hd_le (by
          rw [div_le_iff' (nat_pos (n := 29) (by decide)), one_mul']; exact nat_le (by decide))
        have h := mul_le_mul_of_nonneg_left' hd_le1 (le_of_lt' hd_pos)
        rw [mul_one'] at h; exact le_trans' h hd_le1
      have hd4 : (deltaOf x * deltaOf x) * (deltaOf x * deltaOf x) ≤ deltaOf x * deltaOf x := by
        have h := mul_le_mul_of_nonneg_right' hd2_le1 (sq_nonneg' (deltaOf x))
        rw [one_mul'] at h; exact h
      have hexp : (1 + deltaOf x * deltaOf x) * (1 + 12 * (deltaOf x * deltaOf x)) =
          1 + 13 * (deltaOf x * deltaOf x) + 12 * ((deltaOf x * deltaOf x) * (deltaOf x * deltaOf x)) := by grind
      rw [hexp]
      have h1 : 1 + 13 * (deltaOf x * deltaOf x) + 12 * ((deltaOf x * deltaOf x) * (deltaOf x * deltaOf x)) ≤
          1 + 25 * (deltaOf x * deltaOf x) := by
        have := add_le_add_left' (mul_le_mul_of_nonneg_left' hd4 (nat_nonneg 12)) (1 + 13 * (deltaOf x * deltaOf x))
        have hR : 1 + 13 * (deltaOf x * deltaOf x) + 12 * (deltaOf x * deltaOf x) =
            1 + 25 * (deltaOf x * deltaOf x) := by grind
        rw [hR] at this; exact this
      have h2 : 25 * (deltaOf x * deltaOf x) ≤ deltaOf x := by
        have h := mul_le_mul_of_nonneg_left' hd2_le_d (nat_nonneg 25)
        have h25 : (25 : R) * (((1 : R) / 29) * deltaOf x) ≤ deltaOf x := by
          have hle : (25 : R) * ((1 : R) / 29) ≤ 1 := by
            have he : (25 : R) * ((1 : R) / 29) = 25 / 29 := by grind
            rw [he, div_le_iff' (nat_pos (by decide)), one_mul']; exact nat_le (by decide)
          have h' := mul_le_mul_of_nonneg_right' hle (le_of_lt' hd_pos)
          rw [one_mul', mul_assoc'] at h'; exact h'
        exact le_trans' h h25
      exact le_trans' h1 (add_le_add_left' h2 1)
    have hsq : (1 - ((6 : R) / 5) * deltaOf x) * (1 - ((6 : R) / 5) * deltaOf x) ≤ 1 - 2 * deltaOf x := by
      -- (1 - (6/5)Δ)^2 = 1 - (12/5)Δ + (36/25)Δ^2 ≤ 1 - (12/5)Δ + (2/5)Δ = 1 - 2Δ
      have hexp : (1 - ((6 : R) / 5) * deltaOf x) * (1 - ((6 : R) / 5) * deltaOf x) =
          1 - ((12 : R) / 5) * deltaOf x + ((36 : R) / 25) * (deltaOf x * deltaOf x) := by grind
      rw [hexp]
      have h36 : ((36 : R) / 25) * (deltaOf x * deltaOf x) ≤ ((2 : R) / 5) * deltaOf x := by
        have h := mul_le_mul_of_nonneg_left' hd2_le_d (le_of_lt' (div_pos' (nat_pos (n := 36) (by decide)) (nat_pos (n := 25) (by decide))))
        have hle : ((36 : R) / 25) * ((1 : R) / 29) ≤ (2 : R) / 5 := by
          have he : ((36 : R) / 25) * ((1 : R) / 29) = 36 / 725 := by grind
          rw [he]; exact div_le_div_of_nat (by decide) (by decide) (by decide)
        have h' := mul_le_mul_of_nonneg_right' hle (le_of_lt' hd_pos)
        rw [mul_assoc'] at h'
        exact le_trans' h h'
      have hsum := add_le_add_left' h36 (1 - ((12 : R) / 5) * deltaOf x)
      have hR : 1 - ((12 : R) / 5) * deltaOf x + ((2 : R) / 5) * deltaOf x = 1 - 2 * deltaOf x := by grind
      rw [hR] at hsum; exact hsum
    have h1_2d_pos : (0 : R) < 1 - 2 * deltaOf x := by
      apply sub_pos_of_lt'
      have h := mul_le_mul_of_nonneg_left' hd_le (nat_nonneg 2)
      have h2 : (2 : R) * ((1 : R) / 29) < 1 := by
        have he : (2 : R) * ((1 : R) / 29) = 2 / 29 := by grind
        rw [he, div_lt_iff' (nat_pos (by decide)), one_mul']; exact nat_lt (by decide)
      exact lt_of_le_of_lt' h h2
    have hprod_le : (1 + deltaOf x * deltaOf x) * (1 + 12 * (deltaOf x * deltaOf x)) *
        ((1 - ((6 : R) / 5) * deltaOf x) * (1 - ((6 : R) / 5) * deltaOf x)) ≤
        (1 + deltaOf x) * (1 - 2 * deltaOf x) := by
      have hp1 : (0 : R) ≤ (1 + deltaOf x * deltaOf x) * (1 + 12 * (deltaOf x * deltaOf x)) := by
        have ha : (0 : R) < 1 + deltaOf x * deltaOf x := one_add_sq_pos _
        have hb : (0 : R) < 1 + 12 * (deltaOf x * deltaOf x) := by
          have := add_lt_add_of_lt_of_le' zero_lt_one' (mul_nonneg' (nat_nonneg 12) (sq_nonneg' (deltaOf x)))
          rw [add_zero'] at this; exact this
        exact le_of_lt' (mul_pos' ha hb)
      exact le_trans' (mul_le_mul_of_nonneg_left' hsq hp1)
        (mul_le_mul_of_nonneg_right' h12 (le_of_lt' h1_2d_pos))
    have hlt1 : (1 + deltaOf x) * (1 - 2 * deltaOf x) < 1 := by
      have he : (1 + deltaOf x) * (1 - 2 * deltaOf x) = 1 - (deltaOf x + 2 * (deltaOf x * deltaOf x)) := by grind
      rw [he]
      have hpos : (0 : R) < deltaOf x + 2 * (deltaOf x * deltaOf x) := by
        have := add_lt_add_of_lt_of_le' hd_pos (mul_nonneg' (nat_nonneg 2) (sq_nonneg' (deltaOf x)))
        rw [add_zero'] at this; exact this
      exact sub_lt_self_of_pos' hpos
    exact lt_of_le_of_lt' hprod_le hlt1
  -- Combine all 3 factors!
  have hp_pos : (0 : R) < pFactor x := lt_of_lt_of_le' (div_pos' (nat_pos (n := 25) (by decide)) (nat_pos (n := 16) (by decide))) hp.1
  have hp'_pos : (0 : R) < pFactor (nextX x) := lt_of_lt_of_le' (div_pos' (nat_pos (n := 25) (by decide)) (nat_pos (n := 16) (by decide))) hp'.1
  have htr_pos : (0 : R) < (1 + tOf x * tOf x) / tOf x := div_pos' (one_add_sq_pos _) ht_pos
  have htr'_pos : (0 : R) < (1 + tOf (nextX x) * tOf (nextX x)) / tOf (nextX x) := div_pos' (one_add_sq_pos _) ht'_pos
  have hd'_sq_lt : deltaOf (nextX x) * deltaOf (nextX x) <
      ((1 - ((6 : R) / 5) * deltaOf x) * (1 - ((6 : R) / 5) * deltaOf x)) * (deltaOf x * deltaOf x) := by
    have h := lt_trans' (mul_lt_mul_of_pos_left' hnb.2 hd'_pos)
      (mul_lt_mul_of_pos_right' hnb.2 (lt_trans' hd'_pos hnb.2))
    have he : (deltaOf x * (1 - ((6 : R) / 5) * deltaOf x)) * (deltaOf x * (1 - ((6 : R) / 5) * deltaOf x)) =
        ((1 - ((6 : R) / 5) * deltaOf x) * (1 - ((6 : R) / 5) * deltaOf x)) * (deltaOf x * deltaOf x) := by grind
    rw [he] at h; exact h
  -- Prove LHS * pFactor (nextX x) * pFactor x < RHS * pFactor (nextX x) * pFactor x
  have hstep1 : ((1 + tOf (nextX x) * tOf (nextX x)) / tOf (nextX x)) *
      (deltaOf (nextX x) * deltaOf (nextX x)) * pFactor x <
      ((1 + deltaOf x * deltaOf x) * (1 + 12 * (deltaOf x * deltaOf x)) *
        ((1 - ((6 : R) / 5) * deltaOf x) * (1 - ((6 : R) / 5) * deltaOf x))) *
      (((1 + tOf x * tOf x) / tOf x) * (deltaOf x * deltaOf x) * pFactor (nextX x)) := by
    have ha := mul_lt_mul_of_pos_right' hfac1 (mul_pos' hd'_pos hd'_pos)
    have hb := mul_lt_mul_of_pos_left' hd'_sq_lt (mul_pos' (one_add_sq_pos (deltaOf x)) htr_pos)
    have hab := lt_trans' ha hb
    have hc := mul_lt_mul_of_pos_right' hab hp_pos
    have hd_f := mul_lt_mul_of_pos_left' hfac2
      (mul_pos' (mul_pos' (one_add_sq_pos (deltaOf x)) htr_pos)
        (mul_pos' (mul_pos' (sub_pos_of_lt' (by
          have h := mul_le_mul_of_nonneg_left' hd_le (le_of_lt' (div_pos' (nat_pos (n := 6) (by decide)) (nat_pos (n := 5) (by decide))))
          have h2 : ((6 : R) / 5) * ((1 : R) / 29) < 1 := by
            have he : ((6 : R) / 5) * ((1 : R) / 29) = 6 / 145 := by grind
            rw [he, div_lt_iff' (nat_pos (by decide)), one_mul']; exact nat_lt (by decide)
          exact lt_of_le_of_lt' h h2)) (sub_pos_of_lt' (by
          have h := mul_le_mul_of_nonneg_left' hd_le (le_of_lt' (div_pos' (nat_pos (n := 6) (by decide)) (nat_pos (n := 5) (by decide))))
          have h2 : ((6 : R) / 5) * ((1 : R) / 29) < 1 := by
            have he : ((6 : R) / 5) * ((1 : R) / 29) = 6 / 145 := by grind
            rw [he, div_lt_iff' (nat_pos (by decide)), one_mul']; exact nat_lt (by decide)
          exact lt_of_le_of_lt' h h2))) (mul_pos' hd_pos hd_pos)))
    have hfin := lt_trans' hc hd_f
    have hR : (1 + deltaOf x * deltaOf x) * ((1 + tOf x * tOf x) / tOf x) *
        ((1 - ((6 : R) / 5) * deltaOf x) * (1 - ((6 : R) / 5) * deltaOf x) * (deltaOf x * deltaOf x)) *
        ((1 + 12 * (deltaOf x * deltaOf x)) * pFactor (nextX x)) =
        (1 + deltaOf x * deltaOf x) * (1 + 12 * (deltaOf x * deltaOf x)) *
        ((1 - ((6 : R) / 5) * deltaOf x) * (1 - ((6 : R) / 5) * deltaOf x)) *
        ((1 + tOf x * tOf x) / tOf x * (deltaOf x * deltaOf x) * pFactor (nextX x)) := by grind
    rw [hR] at hfin; exact hfin
  have hstep2 : ((1 + tOf (nextX x) * tOf (nextX x)) / tOf (nextX x)) *
      (deltaOf (nextX x) * deltaOf (nextX x)) * pFactor x <
      ((1 + tOf x * tOf x) / tOf x) * (deltaOf x * deltaOf x) * pFactor (nextX x) := by
    have h := mul_lt_mul_of_pos_right' hfac3 (mul_pos' (mul_pos' htr_pos (mul_pos' hd_pos hd_pos)) hp'_pos)
    rw [one_mul'] at h
    exact lt_trans' hstep1 h
  -- Divide by pFactor (nextX x) * pFactor x > 0
  have hpp_pos : (0 : R) < pFactor (nextX x) * pFactor x := mul_pos' hp'_pos hp_pos
  have hdiv := mul_lt_mul_of_pos_right' hstep2 (inv_pos_of_pos' hpp_pos)
  have hp_ne := ne_of_gt' hp_pos
  have hp'_ne := ne_of_gt' hp'_pos
  have hpp_ne := ne_of_gt' hpp_pos
  have hL : (1 + tOf (nextX x) * tOf (nextX x)) / tOf (nextX x) * (deltaOf (nextX x) * deltaOf (nextX x)) *
      pFactor x * (pFactor (nextX x) * pFactor x)⁻¹ =
      (1 + tOf (nextX x) * tOf (nextX x)) / tOf (nextX x) *
      ((deltaOf (nextX x) * deltaOf (nextX x)) / pFactor (nextX x)) := by grind
  have hR : (1 + tOf x * tOf x) / tOf x * (deltaOf x * deltaOf x) * pFactor (nextX x) *
      (pFactor (nextX x) * pFactor x)⁻¹ =
      (1 + tOf x * tOf x) / tOf x * ((deltaOf x * deltaOf x) / pFactor x) := by grind
  change _ * OrderedField.inv _ < _ * OrderedField.inv _ at hdiv
  change _ * (pFactor (nextX x) * pFactor x)⁻¹ < _ * (pFactor (nextX x) * pFactor x)⁻¹ at hdiv
  rw [hL, hR] at hdiv
  exact hdiv

/-- Master induction: every iterate `seqX n` is a `GoodPoint`. -/
theorem seqX_good (n : Nat) : GoodPoint (seqX (R := R) n) := by
  induction n with
  | zero => exact x0_good
  | succ k ih => exact nextX_good ih

/-- Every iterate `seqX n` stays uniformly bounded away from `(0, 0)`: `‖seqX n‖² > 5/8`. -/
theorem seqX_normSq_gt (n : Nat) : (5 : R) / 8 < normSq (seqX (R := R) n) := by
  let x : Vec2 R := seqX (R := R) n
  have hg : GoodPoint x := seqX_good (R := R) n
  have hq : x.1 * x.1 + 4 * (x.2 * x.2) = 1 := hg.1
  have hu_gt : 2 * x.2 < x.1 := lt_of_sub_pos' hg.2.2.2.1
  have hv_pos : (0 : R) < x.2 := hg.2.2.1
  have h4v2_lt : 4 * (x.2 * x.2) < x.1 * x.1 := by
    have h := lt_trans' (mul_lt_mul_of_pos_left' hu_gt (mul_pos' (nat_pos (n := 2) (by decide)) hv_pos))
      (mul_lt_mul_of_pos_right' hu_gt hg.2.1)
    have he : (2 * x.2) * (2 * x.2) = 4 * (x.2 * x.2) := by grind
    rw [he] at h; exact h
  have h8v2 : 8 * (x.2 * x.2) < 1 := by
    have h := add_lt_add_right' h4v2_lt (4 * (x.2 * x.2))
    have hL : 4 * (x.2 * x.2) + 4 * (x.2 * x.2) = 8 * (x.2 * x.2) := by grind
    rw [hL, hq] at h; exact h
  have hv2_lt : x.2 * x.2 < (1 : R) / 8 :=
    (lt_div_iff' (nat_pos (n := 8) (by decide))).mpr (by rw [mul_comm']; exact h8v2)
  have hns : normSq x = 1 - 3 * (x.2 * x.2) := by
    unfold normSq; grind
  change (5 : R) / 8 < normSq x
  rw [hns]
  have h3v2 : 3 * (x.2 * x.2) < (3 : R) / 8 := by
    have h := mul_lt_mul_of_pos_left' hv2_lt (nat_pos (n := 3) (by decide))
    have he : (3 : R) * ((1 : R) / 8) = 3 / 8 := by grind
    rw [he] at h; exact h
  have hneg := add_lt_add_left' (neg_lt_neg' h3v2) (1 : R)
  have hL : (1 : R) + -((3 : R) / 8) = 5 / 8 := by grind
  have hR : (1 : R) + -(3 * (x.2 * x.2)) = 1 - 3 * (x.2 * x.2) := by grind
  rw [hL, hR] at hneg; exact hneg

/-- Upper bound on `Δ_n`: `deltaOf (seqX n) ≤ 1 / (n + 29)`. -/
theorem delta_upper_bound (n : Nat) : deltaOf (seqX (R := R) n) ≤ 1 / ofNatR (n + 29) := by
  induction n with
  | zero =>
    have h29 : ofNatR (R := R) (0 + 29) = 29 := rfl
    rw [h29]; exact (seqX_good 0).2.2.2.2
  | succ k ih =>
    let xk : Vec2 R := seqX (R := R) k
    have hg : GoodPoint xk := seqX_good (R := R) k
    have hnb := nextX_delta_bounds hg
    have hd_pos : (0 : R) < deltaOf xk := hg.2.2.2.1
    have hstep : deltaOf (nextX xk) < deltaOf xk * (1 - deltaOf xk) := by
      have h1 : 1 - ((6 : R) / 5) * deltaOf xk < 1 - deltaOf xk := by
        apply lt_of_sub_pos'
        have he : (1 - deltaOf xk) - (1 - ((6 : R) / 5) * deltaOf xk) =
            ((1 : R) / 5) * deltaOf xk := by grind
        rw [he]; exact mul_pos' (div_pos' zero_lt_one' (nat_pos (by decide))) hd_pos
      exact lt_trans' hnb.2 (mul_lt_mul_of_pos_left' h1 hd_pos)
    have h1_d_pos : (0 : R) < 1 - deltaOf xk := by
      apply sub_pos_of_lt'
      exact lt_of_le_of_lt' hg.2.2.2.2 (by
        rw [div_lt_iff' (nat_pos (n := 29) (by decide)), one_mul']; exact nat_lt (by decide))
    have hinv_k : ofNatR (k + 29) ≤ 1 / deltaOf xk := by
      have hkpos : (0 : R) < ofNatR (k + 29) := ofNatR_pos (by omega)
      have h2 := (le_div_iff' hkpos).mp ih
      rw [mul_comm'] at h2
      exact (le_div_iff' hd_pos).mpr h2
    have hkp1_pos : (0 : R) < ofNatR (k + 1 + 29) := ofNatR_pos (by omega)
    rw [le_div_iff' hkp1_pos]
    have hrec_step : ofNatR (k + 1 + 29) * deltaOf (nextX xk) < 1 := by
      have h1 : (1 / deltaOf xk + 1) * (deltaOf xk * (1 - deltaOf xk)) < 1 := by
        have hd_ne := ne_of_gt' hd_pos
        have he : (1 / deltaOf xk + 1) * (deltaOf xk * (1 - deltaOf xk)) =
            1 - deltaOf xk * deltaOf xk := by grind
        rw [he]; exact sub_lt_self_of_pos' (mul_pos' hd_pos hd_pos)
      have hsum : ofNatR (k + 1 + 29) ≤ 1 / deltaOf xk + 1 := by
        have he : k + 1 + 29 = (k + 29) + 1 := by omega
        rw [he, ofNatR_succ]
        exact add_le_add_right' hinv_k 1
      have h2 := mul_lt_mul_of_pos_left' hstep hkp1_pos
      have h3 := mul_le_mul_of_nonneg_right' hsum (le_of_lt' (mul_pos' hd_pos h1_d_pos))
      exact lt_trans' (lt_of_lt_of_le' h2 h3) h1
    change deltaOf (nextX xk) * ofNatR (k + 1 + 29) ≤ 1
    rw [mul_comm']
    exact le_of_lt' hrec_step

/-- Lower bound on `Δ_n`: `1 / (5 * (n + 10)) ≤ deltaOf (seqX n)`. -/
theorem delta_lower_bound (n : Nat) : 1 / (5 * ofNatR (n + 10)) ≤ deltaOf (seqX (R := R) n) := by
  induction n with
  | zero =>
    have h10 : ofNatR (R := R) (0 + 10) = 10 := rfl
    rw [h10]
    have h50 : (5 : R) * 10 = 50 := by grind
    rw [h50]
    have h0 : deltaOf (seqX (R := R) 0) = 1 / 29 := by
      show (21 : R) / 29 - 2 * (10 / 29) = 1 / 29; grind
    rw [h0]
    exact div_le_div_of_nat (by decide) (by decide) (by decide)
  | succ k ih =>
    have hg := seqX_good (R := R) k
    have hnb := nextX_delta_bounds hg
    have hd_le := hg.2.2.2.2
    -- f(x) = x*(1 - 4*x) is strictly increasing on [0, 1/8], and 1/(5*(k+10)) ≤ Δ_k ≤ 1/29 < 1/8!
    let a := (1 : R) / (5 * ofNatR (k + 10))
    have ha_pos : (0 : R) < a := div_pos' zero_lt_one' (mul_pos' (nat_pos (by decide)) (ofNatR_pos (by omega)))
    have hf_mono : a * (1 - 4 * a) ≤ deltaOf (seqX k) * (1 - 4 * deltaOf (seqX k)) := by
      apply le_of_sub_nonneg'
      have hfac : deltaOf (seqX k) * (1 - 4 * deltaOf (seqX k)) - a * (1 - 4 * a) =
          (deltaOf (seqX k) - a) * (1 - 4 * (deltaOf (seqX k) + a)) := by grind
      rw [hfac]
      have h1 : (0 : R) ≤ deltaOf (seqX k) - a := sub_nonneg_of_le' ih
      have h2 : (0 : R) ≤ 1 - 4 * (deltaOf (seqX k) + a) := by
        apply sub_nonneg_of_le'
        have ha_le : a ≤ (1 : R) / 29 := le_trans' ih hd_le
        have hsum : deltaOf (seqX k) + a ≤ (2 : R) / 29 := by
          have := add_le_add' hd_le ha_le
          have he : (1 : R) / 29 + 1 / 29 = 2 / 29 := by grind
          rw [he] at this; exact this
        have h4 := mul_le_mul_of_nonneg_left' hsum (nat_nonneg 4)
        have h8 : (4 : R) * ((2 : R) / 29) ≤ 1 := by
          have he : (4 : R) * ((2 : R) / 29) = 8 / 29 := by grind
          rw [he, div_le_iff' (nat_pos (by decide)), one_mul']; exact nat_le (by decide)
        exact le_trans' h4 h8
      exact mul_nonneg' h1 h2
    -- And 1 / (5 * (k + 11)) ≤ a * (1 - 4 * a)!
    have hstep_le : 1 / (5 * ofNatR (k + 1 + 10)) ≤ a * (1 - 4 * a) := by
      let m : R := ofNatR (k + 10)
      let m1 : R := ofNatR (k + 1 + 10)
      have hm_pos : (0 : R) < m := ofNatR_pos (by omega)
      have hm1_pos : (0 : R) < m1 := ofNatR_pos (by omega)
      have hm_ne := ne_of_gt' hm_pos
      have hm1_ne := ne_of_gt' hm1_pos
      have hm1_eq : m1 = m + 1 := by
        show ofNatR (R := R) (k + 1 + 10) = ofNatR (k + 10) + 1
        have : k + 1 + 10 = (k + 10) + 1 := by omega
        rw [this, ofNatR_succ]
      have hden_pos : (0 : R) < 25 * (m * m) * m1 :=
        mul_pos' (mul_pos' (nat_pos (by decide)) (mul_pos' hm_pos hm_pos)) hm1_pos
      have hge4 : (4 : R) ≤ m := ofNatR_le_ofNatR (m := 4) (n := k + 10) (by omega)
      have hnum : (5 : R) * (m * m) ≤ (5 * m - 4) * m1 := by
        apply le_of_sub_nonneg'
        have he : (5 * m - 4) * m1 - 5 * (m * m) = m - 4 := by rw [hm1_eq]; grind
        rw [he]; exact sub_nonneg_of_le' hge4
      have hdiv := mul_le_mul_of_nonneg_right' hnum (le_of_lt' (inv_pos_of_pos' hden_pos))
      have hden_ne := ne_of_gt' hden_pos
      have hL : (5 : R) * (m * m) * (25 * (m * m) * m1)⁻¹ = 1 / (5 * m1) := by grind
      have hR : (5 * m - 4) * m1 * (25 * (m * m) * m1)⁻¹ = a * (1 - 4 * a) := by
        dsimp only [a]; grind
      change _ * (25 * (m * m) * m1)⁻¹ ≤ _ * (25 * (m * m) * m1)⁻¹ at hdiv
      rw [hL, hR] at hdiv; exact hdiv
    exact le_trans' hstep_le (le_trans' hf_mono (le_of_lt' hnb.1))

/-- Telescoping bound: `∑_{k=0}^{n-1} (1 - α_k) ≤ 4/3` (so `∑ (1 - α_n) < +∞`). -/
theorem smaxSeq_partialSum_le (n : Nat) : partialSum smaxSeq n ≤ (4 : R) / 3 := by
  -- Prove partialSum smaxSeq n ≤ (4/3) * (1 / 28 - 1 / (n + 28)) ≤ 4/3!
  have htele : ∀ m : Nat, partialSum smaxSeq m ≤
      ((4 : R) / 3) * (1 / 28 - 1 / ofNatR (m + 28)) := by
    intro m
    induction m with
    | zero =>
      show (0 : R) ≤ ((4 : R) / 3) * (1 / 28 - 1 / 28)
      have : ((4 : R) / 3) * ((1 : R) / 28 - 1 / 28) = 0 := by grind
      rw [this]; exact le_refl' 0
    | succ k ih =>
      unfold partialSum
      have hsk : smaxSeq (R := R) k ≤ ((4 : R) / 3) * (1 / ofNatR (k + 28) - 1 / ofNatR (k + 1 + 28)) := by
        let xk : Vec2 R := seqX (R := R) k
        let m28 : R := ofNatR (k + 28)
        let m29 : R := ofNatR (k + 29)
        have h1 : smaxSeq (R := R) k < ((4 : R) / 3) * (deltaOf xk * deltaOf xk) :=
          (smaxOf_bounds (seqX_good (R := R) k)).2
        have hd_le : deltaOf xk ≤ 1 / m29 := delta_upper_bound (R := R) k
        have hd_pos : (0 : R) < deltaOf xk := (seqX_good (R := R) k).2.2.2.1
        have hk29_pos : (0 : R) < m29 := ofNatR_pos (by omega)
        have hk28_pos : (0 : R) < m28 := ofNatR_pos (by omega)
        have hd2_le : deltaOf xk * deltaOf xk ≤ (1 / m29) * (1 / m29) :=
          le_trans' (mul_le_mul_of_nonneg_left' hd_le (le_of_lt' hd_pos))
            (mul_le_mul_of_nonneg_right' hd_le (le_of_lt' (div_pos' zero_lt_one' hk29_pos)))
        have hsq_le : (1 / m29) * (1 / m29) ≤ 1 / m28 - 1 / ofNatR (k + 1 + 28) := by
          have heq1 : k + 1 + 28 = k + 29 := by omega
          rw [heq1]
          change (1 / m29) * (1 / m29) ≤ 1 / m28 - 1 / m29
          have hsucc : m29 = m28 + 1 := by
            show ofNatR (R := R) (k + 29) = ofNatR (k + 28) + 1
            have : k + 29 = (k + 28) + 1 := by omega
            rw [this, ofNatR_succ]
          have h28_ne := ne_of_gt' hk28_pos
          have h29_ne := ne_of_gt' hk29_pos
          have hdiff : 1 / m28 - 1 / m29 = 1 / (m28 * m29) := by rw [hsucc]; grind
          rw [hdiff]
          have hmul_eq : (1 / m29) * (1 / m29) = 1 / (m29 * m29) := by grind
          rw [hmul_eq]
          exact div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one')
            (mul_pos' hk28_pos hk29_pos)
            (mul_le_mul_of_nonneg_right' (ofNatR_le_ofNatR (m := k + 28) (n := k + 29) (by omega)) (le_of_lt' hk29_pos))
        exact le_trans' (le_of_lt' h1)
          (mul_le_mul_of_nonneg_left' (le_trans' hd2_le hsq_le)
            (le_of_lt' (div_pos' (nat_pos (by decide)) (nat_pos (by decide)))))
      have hsum := add_le_add' ih hsk
      have he : ((4 : R) / 3) * (1 / 28 - 1 / ofNatR (k + 28)) +
          ((4 : R) / 3) * (1 / ofNatR (k + 28) - 1 / ofNatR (k + 1 + 28)) =
          ((4 : R) / 3) * (1 / 28 - 1 / ofNatR (k + 1 + 28)) := by grind
      rw [he] at hsum; exact hsum
  have h1 := htele n
  have h2 : (1 : R) / 28 - 1 / ofNatR (n + 28) ≤ 1 := by
    have ha := sub_le_self_of_nonneg' (a := (1 : R) / 28)
      (le_of_lt' (div_pos' zero_lt_one' (ofNatR_pos (n := n + 28) (by omega))))
    have hb : (1 : R) / 28 ≤ 1 := by
      rw [div_le_iff' (nat_pos (by decide)), one_mul']; exact nat_le (by decide)
    exact le_trans' ha hb
  have h3 := mul_le_mul_of_nonneg_left' h2 (le_of_lt' (div_pos' (nat_pos (n := 4) (by decide)) (nat_pos (n := 3) (by decide))))
  rw [mul_one'] at h3
  exact le_trans' h1 h3

/-- `alphaSeq n` satisfies `1/2 ≤ alphaSeq n < 1` and `alphaSeq n < alphaSeq (n + 1)`. -/
theorem alphaSeq_props (n : Nat) :
    (1 : R) / 2 ≤ alphaSeq (R := R) n ∧ alphaSeq (R := R) n < 1 ∧ alphaSeq (R := R) n < alphaSeq (R := R) (n + 1) := by
  let xn : Vec2 R := seqX (R := R) n
  have hg : GoodPoint xn := seqX_good (R := R) n
  have hs := smaxOf_bounds hg
  have hd_pos : (0 : R) < deltaOf xn := hg.2.2.2.1
  have hd_le : deltaOf xn ≤ (1 : R) / 29 := hg.2.2.2.2
  have hs_pos : (0 : R) < smaxSeq (R := R) n := lt_trans' (mul_pos' hd_pos hd_pos) hs.1
  have hs_le_half : smaxSeq (R := R) n ≤ (1 : R) / 2 := by
    have hd2_le : deltaOf xn * deltaOf xn ≤ (1 : R) / 29 := by
      have hd_le1 : deltaOf xn ≤ 1 := le_trans' hd_le (by
        rw [div_le_iff' (nat_pos (n := 29) (by decide)), one_mul']; exact nat_le (by decide))
      have h := mul_le_mul_of_nonneg_left' hd_le1 (le_of_lt' hd_pos)
      rw [mul_one'] at h; exact le_trans' h hd_le
    have h1 := mul_le_mul_of_nonneg_left' hd2_le (le_of_lt' (div_pos' (nat_pos (n := 4) (by decide)) (nat_pos (n := 3) (by decide))))
    have h2 : ((4 : R) / 3) * ((1 : R) / 29) ≤ (1 : R) / 2 := by
      have he : ((4 : R) / 3) * ((1 : R) / 29) = 4 / 87 := by grind
      rw [he]; exact div_le_div_of_nat (by decide) (by decide) (by decide)
    exact le_of_lt' (lt_of_lt_of_le' hs.2 (le_trans' h1 h2))
  refine ⟨?_, ?_, ?_⟩
  · unfold alphaSeq
    have h := add_le_add_left' (neg_le_neg' hs_le_half) (1 : R)
    have hL : (1 : R) + -((1 : R) / 2) = 1 / 2 := by grind
    have hR : (1 : R) + -(smaxSeq (R := R) n) = 1 - smaxSeq (R := R) n := by grind
    rw [hL, hR] at h; exact h
  · unfold alphaSeq; exact sub_lt_self_of_pos' hs_pos
  · unfold alphaSeq
    have hdecr : smaxSeq (R := R) (n + 1) < smaxSeq (R := R) n := smaxOf_nextX_lt hg
    have h := add_lt_add_left' (neg_lt_neg' hdecr) (1 : R)
    have hL : (1 : R) + -(smaxSeq (R := R) n) = 1 - smaxSeq (R := R) n := by grind
    have hR : (1 : R) + -(smaxSeq (R := R) (n + 1)) = 1 - smaxSeq (R := R) (n + 1) := by grind
    rw [hL, hR] at h; exact h

/-- `seqX` and `alphaSeq` satisfy Algorithm (4) with exact infima `h_n = alphaSeq n`. -/
theorem seqX_is_algorithm4 : IsAlgorithm4 (R := R) TSeq seqX alphaSeq alphaSeq := by
  have hinf : ∀ n, IsInfimum (hSet (TSeq (R := R) n) (seqX (R := R) n)) (alphaSeq (R := R) n) := by
    intro n
    let xn : Vec2 R := seqX (R := R) n
    have hg : GoodPoint xn := seqX_good (R := R) n
    have hB : bEll xn (dispOf xn) < 0 := by
      have hneg := neg_two_bEll_dispOf_eq hg.1
      have ht := tOf_bounds hg
      have ht_pos : (0 : R) < tOf xn :=
        lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))) ht.1
      have hpos : (0 : R) < -(2 * bEll xn (dispOf xn)) := by
        rw [hneg]
        exact mul_pos' (div_pos' (mul_pos' (nat_pos (by decide)) ht_pos) (one_add_sq_pos _))
          (mul_pos' hg.2.2.2.1 hg.2.2.2.1)
      have h2B_neg : (2 : R) * bEll xn (dispOf xn) < 0 := by
        have := neg_lt_neg' hpos; rw [neg_neg', neg_zero'] at this; exact this
      have h := mul_lt_mul_of_pos_left' h2B_neg (inv_pos_of_pos' (nat_pos (n := 2) (by decide)))
      have hL : (2 : R)⁻¹ * (2 * bEll xn (dispOf xn)) = bEll xn (dispOf xn) := by grind
      have hR : (2 : R)⁻¹ * 0 = 0 := by grind
      change (2 : R)⁻¹ * (2 * bEll xn (dispOf xn)) < (2 : R)⁻¹ * 0 at h
      rw [hL, hR] at h; exact h
    have hs_lt1 : smaxOf xn < 1 := by
      have h1 : (1 : R) / 2 ≤ 1 - smaxOf xn := (alphaSeq_props (R := R) n).1
      apply lt_of_sub_pos'
      exact lt_of_lt_of_le' (div_pos' zero_lt_one' (nat_pos (by decide))) h1
    exact hSet_infimum_on_boundary (tSeq (R := R) n) hg.1 hB hs_lt1
  refine ⟨le_of_eq' (seqX_good 0).1, hinf, ?_, ?_, ?_⟩
  · exact (maxR_eq_right (alphaSeq_props 0).1).symm
  · intro n
    show nextX (seqX n) = vcomb (alphaSeq n) (seqX n) (TSeq n (seqX n))
    unfold nextX vcomb vadd vsmul alphaSeq smaxSeq dispOf TSeq tSeq vsub; dsimp
    apply Prod.ext <;> grind
  · intro n
    exact (maxR_eq_right (le_of_lt' (alphaSeq_props n).2.2)).symm

end Iteration

/-! ## Section 7: Main Theorem 1 — Counterexample in Regime B (Pure Isometric Rotations) -/

section RegimeB
variable {R : Type} [ArchimedeanOrderedField R]

/-- `alphaSeq n → 1` as `n → ∞`. -/
theorem alphaSeq_converges_one : ConvergesScalar (R := R) alphaSeq 1 := by
  intro eps heps
  obtain ⟨N, hN⟩ := ArchimedeanOrderedField.arch (2 / eps)
  refine ⟨N, fun n hn => ?_⟩
  let xn : Vec2 R := seqX (R := R) n
  have hg : GoodPoint xn := seqX_good (R := R) n
  have hs := smaxOf_bounds hg
  have hd_le : deltaOf xn ≤ 1 / ofNatR (n + 29) := delta_upper_bound (R := R) n
  have hd_pos : (0 : R) < deltaOf xn := hg.2.2.2.1
  have hs_pos : (0 : R) < smaxSeq (R := R) n := lt_trans' (mul_pos' hd_pos hd_pos) hs.1
  have habs : absR (alphaSeq (R := R) n - 1) = smaxSeq (R := R) n := by
    unfold alphaSeq absR
    have he : (1 : R) - smaxSeq n - 1 = -smaxSeq n := by grind
    rw [he]
    have hnot : ¬ (0 : R) ≤ -smaxSeq (R := R) n := by
      intro hle
      have h := neg_le_neg' hle; rw [neg_neg', neg_zero'] at h
      exact not_le_of_lt' hs_pos h
    simp only [hnot, ↓reduceIte, neg_neg']
  rw [habs]
  have h1 : smaxSeq (R := R) n < (2 : R) / ofNatR (n + 29) := by
    have hd_le1 : deltaOf xn ≤ 1 := le_trans' hg.2.2.2.2 (by
      rw [div_le_iff' (nat_pos (n := 29) (by decide)), one_mul']; exact nat_le (by decide))
    have hd2_le : deltaOf xn * deltaOf xn ≤ deltaOf xn := by
      have h := mul_le_mul_of_nonneg_left' hd_le1 (le_of_lt' hd_pos)
      rw [mul_one'] at h; exact h
    have h43 : ((4 : R) / 3) * (deltaOf xn * deltaOf xn) ≤
        ((4 : R) / 3) * (1 / ofNatR (n + 29)) :=
      mul_le_mul_of_nonneg_left' (le_trans' hd2_le hd_le)
        (le_of_lt' (div_pos' (nat_pos (by decide)) (nat_pos (by decide))))
    have hlt2 : ((4 : R) / 3) * (1 / ofNatR (n + 29)) < 2 / ofNatR (n + 29) := by
      have h43_2 : (4 : R) / 3 < 2 := by
        rw [div_lt_iff' (nat_pos (by decide))]
        have : (2 : R) * 3 = 6 := by grind
        rw [this]; exact nat_lt (by decide)
      have h := mul_lt_mul_of_pos_right' h43_2 (div_pos' zero_lt_one' (ofNatR_pos (n := n + 29) (by omega)))
      have he : (2 : R) * (1 / ofNatR (n + 29)) = 2 / ofNatR (n + 29) := by grind
      rw [he] at h; exact h
    exact lt_trans' (lt_of_lt_of_le' hs.2 h43) hlt2
  have h2 : (2 : R) / ofNatR (n + 29) < eps := by
    have hn29 : (2 : R) / eps < ofNatR (n + 29) :=
      lt_of_lt_of_le' hN (ofNatR_le_ofNatR (m := N) (n := n + 29) (by omega))
    have hmul := (div_lt_iff' heps).mp hn29
    rw [div_lt_iff' (ofNatR_pos (n := n + 29) (by omega)), mul_comm']
    exact hmul
  exact lt_trans' h1 h2

/-- `{TSeq n}` is uniformly weakly closed (Definition 5) — in fact with uniform lower bound
    `‖T_n x - x‖² ≥ (36/25)‖x‖²`. -/
theorem TSeq_uniformly_weakly_closed : IsUniformlyWeaklyClosed (R := R) TSeq := by
  intro z zStar hz hconv hdisp
  refine ⟨C_closed hz hconv, ?_⟩
  -- Prove zStar = vzero
  have hz0 : zStar = vzero := Classical.byContradiction fun hne => by
    have hns_pos : (0 : R) < normSq zStar := by
      by_cases h1 : zStar.1 = 0
      · have h2 : zStar.2 ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
        unfold normSq; rw [h1, zero_mul', zero_add']; exact sq_pos_of_ne_zero' h2
      · unfold normSq
        have h := add_lt_add_of_lt_of_le' (sq_pos_of_ne_zero' h1) (sq_nonneg' zStar.2)
        rw [add_zero'] at h; exact h
    -- For large n, distSq (z n) zStar < normSq zStar / 4 ⇒ normSq (z n) ≥ normSq zStar / 4
    -- Since ‖zStar‖² ≤ 2‖z_n‖² + 2‖z_n - zStar‖² (parallelogram / Cauchy-Schwarz)!
    obtain ⟨N1, hN1⟩ := hconv (normSq zStar / 4) (div_pos' hns_pos (nat_pos (by decide)))
    obtain ⟨N2, hN2⟩ := hdisp (normSq zStar / 4) (div_pos' hns_pos (nat_pos (by decide)))
    let N := max N1 N2
    have h1 : distSq (z N) zStar < normSq zStar / 4 := hN1 N (Nat.le_max_left N1 N2)
    have h2 : distSq (TSeq N (z N)) (z N) < normSq zStar / 4 := hN2 N (Nat.le_max_right N1 N2)
    -- ‖zStar‖² ≤ 2‖z N‖² + 2‖z N - zStar‖²
    have htri : normSq zStar ≤ 2 * normSq (z N) + 2 * distSq (z N) zStar := by
      apply le_of_sub_nonneg'
      have he : 2 * normSq (z N) + 2 * distSq (z N) zStar - normSq zStar =
          (2 * (z N).1 - zStar.1) * (2 * (z N).1 - zStar.1) +
          (2 * (z N).2 - zStar.2) * (2 * (z N).2 - zStar.2) := by
        unfold distSq normSq vsub; dsimp; grind
      rw [he]
      have h := add_le_add' (sq_nonneg' (2 * (z N).1 - zStar.1)) (sq_nonneg' (2 * (z N).2 - zStar.2))
      rw [add_zero'] at h; exact h
    -- Also (36/25) * normSq (z N) ≤ distSq (TSeq N (z N)) (z N) < normSq zStar / 4, so normSq (z N) < normSq zStar / 4
    have hdisp_lo : normSq (z N) ≤ distSq (TSeq N (z N)) (z N) := by
      have hlo := rot_disp_lower (le_of_lt' (tOf_bounds (seqX_good N)).1) (z N)
      have h1le : (1 : R) ≤ (36 : R) / 25 := by
        rw [le_div_iff' (nat_pos (by decide)), one_mul']; exact nat_le (by decide)
      have h := mul_le_mul_of_nonneg_right' h1le (normSq_nonneg (z N))
      rw [one_mul'] at h
      exact le_trans' h hlo
    have hzn_lt : normSq (z N) < normSq zStar / 4 := lt_of_le_of_lt' hdisp_lo h2
    have hsum : 2 * normSq (z N) + 2 * distSq (z N) zStar < normSq zStar := by
      have ha := mul_lt_mul_of_pos_left' hzn_lt (nat_pos (n := 2) (by decide))
      have hb := mul_lt_mul_of_pos_left' h1 (nat_pos (n := 2) (by decide))
      have hc := add_lt_add' ha hb
      have he : (2 : R) * (normSq zStar / 4) + 2 * (normSq zStar / 4) = normSq zStar := by grind
      rw [he] at hc; exact hc
    exact not_le_of_lt' hsum htri
  intro n
  rw [hz0]
  exact (rot_fixed_iff (le_of_lt' (tOf_bounds (seqX_good n)).1) vzero).mpr rfl

/-- **MAIN THEOREM 1 (Regime B Counterexample — Negative Answer to Guo–Li–Su 2016 Remark)**:
    In `H = R²` with the strictly convex ellipse `C = {(u, v) : u² + 4v² ≤ 1}`:
    - `{TSeq n}` is a countable family of strictly non-self, isometric (hence nonexpansive),
      inward mappings with unique common fixed point `F = {(0, 0)}` and uniform displacement
      bound `‖T_n x - x‖² ≥ (36/25)‖x‖²` (hence uniformly weakly closed per Definition 5).
    - Algorithm (4) from `x_0 = (21/29, 10/29) ∈ C` produces `{seqX n} ⊂ C` and
      `{alphaSeq n}` with `α_n ↑ 1` and `∑ (1 - α_n) ≤ 4/3 < +∞`.
    - Yet for EVERY common fixed point `p ∈ F`, `{seqX n}` does NOT converge weakly
      (nor strongly) to `p` (indeed `‖seqX n - p‖² > 5/8` for all `n`). -/
theorem guo_li_su_remark_counterexample_regime_B :
    (∃ x : Vec2 R, inC x) ∧
    (∀ x y : Vec2 R, ∀ t : R, onBoundaryC x → onBoundaryC y → x ≠ y → 0 < t → t < 1 →
      inCInt (vcomb t x y)) ∧
    (∀ n, IsNonexpansive (R := R) (TSeq n)) ∧
    (∀ n, IsNonSelf (R := R) (TSeq n)) ∧
    (∀ n, IsInward (R := R) (TSeq n)) ∧
    IsCommonFixedPoint (R := R) TSeq vzero ∧
    (∀ p : Vec2 R, IsCommonFixedPoint (R := R) TSeq p → p = vzero) ∧
    IsUniformlyWeaklyClosed (R := R) TSeq ∧
    IsAlgorithm4 (R := R) TSeq seqX alphaSeq alphaSeq ∧
    ConvergesScalar (R := R) alphaSeq 1 ∧
    (∀ n, partialSum (fun k => 1 - alphaSeq k) n ≤ (4 : R) / 3) ∧
    (∀ p : Vec2 R, IsCommonFixedPoint (R := R) TSeq p → ¬ WeaklyConvergesVec (R := R) seqX p) := by
  refine ⟨C_nonempty, fun x y t hx hy hne ht0 ht1 => C_strictly_convex hx hy hne ht0 ht1,
    fun n => rot_nonexpansive (tSeq n),
    fun n => rot_non_self (lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide)))
      (tOf_bounds (seqX_good n)).1),
    fun n => rot_inward (tOf_bounds (seqX_good n)).1,
    ⟨by show (0 : R) * 0 + 4 * (0 * 0) ≤ 1
        have h0 : (0 : R) * 0 + 4 * (0 * 0) = 0 := by grind
        rw [h0]; exact le_of_lt' zero_lt_one',
     fun n => (rot_fixed_iff (le_of_lt' (tOf_bounds (seqX_good n)).1) vzero).mpr rfl⟩,
    fun p hp => (rot_fixed_iff (le_of_lt' (tOf_bounds (seqX_good 0)).1) p).mp (hp.2 0),
    TSeq_uniformly_weakly_closed,
    seqX_is_algorithm4,
    alphaSeq_converges_one,
    ?_,
    ?_⟩
  · intro n
    have hfun : (fun k => (1 : R) - alphaSeq k) = smaxSeq := by
      funext k; unfold alphaSeq; grind
    rw [hfun]
    exact smaxSeq_partialSum_le n
  · intro p hp
    have hp0 : p = vzero := (rot_fixed_iff (le_of_lt' (tOf_bounds (seqX_good 0)).1) p).mp (hp.2 0)
    rw [hp0]
    apply not_weakly_converges_of_distSq_ge (c := (5 : R) / 8)
      (div_pos' (nat_pos (by decide)) (nat_pos (by decide)))
    intro n
    have hdist : distSq (seqX (R := R) n) vzero = normSq (seqX (R := R) n) := by
      unfold distSq normSq vsub vzero; dsimp; grind
    rw [hdist]
    exact le_of_lt' (seqX_normSq_gt (R := R) n)

end RegimeB

/-! ## Section 8: Main Theorem 2 — Counterexample in Regime C (`α'_n ↑ 1` AND `∑(1 - α'_n) = +∞`) -/

section RegimeC
variable {R : Type} [ArchimedeanOrderedField R]

/-- Helper: `Nat.sqrt (k * k) = k`. -/
theorem nat_sqrt_sq (k : Nat) : Nat.sqrt (k * k) = k := by
  have h1 : Nat.sqrt (k * k) * Nat.sqrt (k * k) ≤ k * k := Nat.sqrt_le (k * k)
  have h2 : k * k < (Nat.sqrt (k * k) + 1) * (Nat.sqrt (k * k) + 1) := Nat.lt_succ_sqrt (k * k)
  by_cases hlt : Nat.sqrt (k * k) < k
  · have hle : Nat.sqrt (k * k) + 1 ≤ k := hlt
    have hmul := Nat.mul_le_mul hle hle
    omega
  · by_cases hgt : k < Nat.sqrt (k * k)
    · have hle : k + 1 ≤ Nat.sqrt (k * k) := hgt
      have hmul := Nat.mul_le_mul hle hle
      have : k * k < (k + 1) * (k + 1) := by
        have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by grind
        omega
      omega
    · omega

/-- Helper: for `k² ≤ n < (k + 1)²`, `Nat.sqrt n = k`. -/
theorem nat_sqrt_eq_of_bounds {k n : Nat} (h1 : k * k ≤ n) (h2 : n < (k + 1) * (k + 1)) :
    Nat.sqrt n = k := by
  have hs1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hs2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  by_cases hlt : Nat.sqrt n < k
  · have hle : Nat.sqrt n + 1 ≤ k := hlt
    have hmul := Nat.mul_le_mul hle hle
    omega
  · by_cases hgt : k < Nat.sqrt n
    · have hle : k + 1 ≤ Nat.sqrt n := hgt
      have hmul := Nat.mul_le_mul hle hle
      omega
    · omega

/-- Stuttered countable family `{S_n}`: `S_{k²} = T_k`, and `S_n = id` for non-square `n`. -/
def SSeq (n : Nat) : Vec2 R → Vec2 R :=
  if Nat.sqrt n * Nat.sqrt n = n then TSeq (Nat.sqrt n) else id

/-- Iterates `{x'_n}` of Algorithm (4) for `{S_n}`. -/
def seqX' (n : Nat) : Vec2 R :=
  if Nat.sqrt n * Nat.sqrt n = n then seqX (Nat.sqrt n) else seqX (Nat.sqrt n + 1)

/-- Control coefficients `α'_n = α_{⌊√n⌋}` of Algorithm (4) for `{S_n}`. -/
def alphaSeq' (n : Nat) : R := alphaSeq (Nat.sqrt n)

/-- Exact boundary infima `h'_n` of Algorithm (4) for `{S_n}`. -/
def hSeq' (n : Nat) : R :=
  if Nat.sqrt n * Nat.sqrt n = n then alphaSeq (Nat.sqrt n) else 0

theorem id_nonexpansive : IsNonexpansive (R := R) id := fun _ _ _ _ => le_refl' _

theorem id_inward : IsInward (R := R) id := fun x hx =>
  ⟨0, x, le_refl' 0, hx, by
    apply Prod.ext <;> (unfold id vadd vsmul vsub; dsimp; grind)⟩

theorem hSet_infimum_id {x : Vec2 R} (hx : inC x) : IsInfimum (hSet (R := R) id x) 0 := by
  have h0in : hSet (R := R) id x 0 := by
    refine ⟨le_refl' 0, ?_⟩
    have hcomb : vcomb (0 : R) x (id x) = x := by
      apply Prod.ext <;> (unfold vcomb vadd vsmul id; dsimp; grind)
    rw [hcomb]; exact hx
  exact ⟨fun _ hlam => hlam.1, fun _ hb => hb 0 h0in⟩

theorem SSeq_nonexpansive (n : Nat) : IsNonexpansive (R := R) (SSeq n) := by
  unfold SSeq; split
  · exact rot_nonexpansive _
  · exact id_nonexpansive

theorem SSeq_inward (n : Nat) : IsInward (R := R) (SSeq n) := by
  unfold SSeq; split
  · exact rot_inward (tOf_bounds (seqX_good (R := R) _)).1
  · exact id_inward

theorem SSeq_sq (k : Nat) : SSeq (R := R) (k * k) = TSeq k := by
  unfold SSeq
  rw [nat_sqrt_sq k]
  simp only [↓reduceIte]

theorem SSeq_common_fixed_iff (p : Vec2 R) :
    IsCommonFixedPoint (R := R) SSeq p ↔ p = vzero := by
  constructor
  · intro hp
    have h0 : TSeq (R := R) 0 p = p := by
      have := hp.2 0
      have hsq : SSeq (R := R) (0 * 0) = TSeq 0 := SSeq_sq 0
      rw [← hsq]; exact this
    exact (rot_fixed_iff (le_of_lt' (tOf_bounds (seqX_good (R := R) 0)).1) p).mp h0
  · intro hp
    rw [hp]
    refine ⟨by show (0 : R) * 0 + 4 * (0 * 0) ≤ 1
               have h0 : (0 : R) * 0 + 4 * (0 * 0) = 0 := by grind
               rw [h0]; exact le_of_lt' zero_lt_one', fun n => ?_⟩
    unfold SSeq; split
    · exact (rot_fixed_iff (le_of_lt' (tOf_bounds (seqX_good (R := R) _)).1) vzero).mpr rfl
    · rfl

/-- `{SSeq n}` is uniformly weakly closed (Definition 5): along the subsequence `n = k²`,
    `S_{k²} = T_k` satisfies `‖T_k z_{k²} - z_{k²}‖² ≥ (36/25)‖z_{k²}‖²`. -/
theorem SSeq_uniformly_weakly_closed : IsUniformlyWeaklyClosed (R := R) SSeq := by
  intro z zStar hz hconv hdisp
  rw [SSeq_common_fixed_iff]
  apply Classical.byContradiction
  intro hne
  have hns_pos : (0 : R) < normSq zStar := by
    by_cases h1 : zStar.1 = 0
    · have h2 : zStar.2 ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
      unfold normSq; rw [h1, zero_mul', zero_add']; exact sq_pos_of_ne_zero' h2
    · unfold normSq
      have h := add_lt_add_of_lt_of_le' (sq_pos_of_ne_zero' h1) (sq_nonneg' zStar.2)
      rw [add_zero'] at h; exact h
  obtain ⟨N1, hN1⟩ := hconv (normSq zStar / 4) (div_pos' hns_pos (nat_pos (by decide)))
  obtain ⟨N2, hN2⟩ := hdisp (normSq zStar / 4) (div_pos' hns_pos (nat_pos (by decide)))
  let k := max N1 N2
  have hkk_ge : max N1 N2 ≤ k * k := by
    cases hk : k with
    | zero => omega
    | succ m =>
      have : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self (m + 1)
      omega
  have h1 : distSq (z (k * k)) zStar < normSq zStar / 4 :=
    hN1 (k * k) (Nat.le_trans (Nat.le_max_left N1 N2) hkk_ge)
  have h2 : distSq (TSeq (R := R) k (z (k * k))) (z (k * k)) < normSq zStar / 4 := by
    rw [← SSeq_sq k]
    exact hN2 (k * k) (Nat.le_trans (Nat.le_max_right N1 N2) hkk_ge)
  have htri : normSq zStar ≤ 2 * normSq (z (k * k)) + 2 * distSq (z (k * k)) zStar := by
    apply le_of_sub_nonneg'
    have he : 2 * normSq (z (k * k)) + 2 * distSq (z (k * k)) zStar - normSq zStar =
        (2 * (z (k * k)).1 - zStar.1) * (2 * (z (k * k)).1 - zStar.1) +
        (2 * (z (k * k)).2 - zStar.2) * (2 * (z (k * k)).2 - zStar.2) := by
      unfold distSq normSq vsub; dsimp; grind
    rw [he]
    have h := add_le_add' (sq_nonneg' (2 * (z (k * k)).1 - zStar.1)) (sq_nonneg' (2 * (z (k * k)).2 - zStar.2))
    rw [add_zero'] at h; exact h
  have hdisp_lo : normSq (z (k * k)) ≤ distSq (TSeq (R := R) k (z (k * k))) (z (k * k)) := by
    have hlo := rot_disp_lower (le_of_lt' (tOf_bounds (seqX_good (R := R) k)).1) (z (k * k))
    have h1le : (1 : R) ≤ (36 : R) / 25 := by
      rw [le_div_iff' (nat_pos (by decide)), one_mul']; exact nat_le (by decide)
    have h := mul_le_mul_of_nonneg_right' h1le (normSq_nonneg (z (k * k)))
    rw [one_mul'] at h; exact le_trans' h hlo
  have hzn_lt : normSq (z (k * k)) < normSq zStar / 4 := lt_of_le_of_lt' hdisp_lo h2
  have hsum : 2 * normSq (z (k * k)) + 2 * distSq (z (k * k)) zStar < normSq zStar := by
    have ha := mul_lt_mul_of_pos_left' hzn_lt (nat_pos (n := 2) (by decide))
    have hb := mul_lt_mul_of_pos_left' h1 (nat_pos (n := 2) (by decide))
    have hc := add_lt_add' ha hb
    have he : (2 : R) * (normSq zStar / 4) + 2 * (normSq zStar / 4) = normSq zStar := by grind
    rw [he] at hc; exact hc
  exact not_le_of_lt' hsum htri

/-- `{seqX'}` and `{alphaSeq'}` satisfy Algorithm (4) for `{SSeq}` with exact infima `{hSeq'}`. -/
theorem seqX'_is_algorithm4 : IsAlgorithm4 (R := R) SSeq seqX' alphaSeq' hSeq' := by
  have halg := seqX_is_algorithm4 (R := R)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show inC (seqX' (R := R) 0)
    unfold seqX'
    have h0 : Nat.sqrt 0 * Nat.sqrt 0 = 0 := by decide
    simp only [h0, ↓reduceIte]
    exact halg.1
  · intro n
    unfold SSeq seqX' hSeq'
    split
    · exact halg.2.1 (Nat.sqrt n)
    · exact hSet_infimum_id (le_of_eq' (seqX_good (R := R) (Nat.sqrt n + 1)).1)
  · unfold alphaSeq' hSeq'
    have h0 : Nat.sqrt 0 * Nat.sqrt 0 = 0 := by decide
    simp only [h0, ↓reduceIte]
    exact halg.2.2.1
  · intro n
    let k := Nat.sqrt n
    have hk1 : k * k ≤ n := Nat.sqrt_le n
    have hk2 : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    by_cases hsq : k * k = n
    · -- Case n = k^2: SSeq n = TSeq k, seqX' n = seqX k, alphaSeq' n = alphaSeq k.
      have hLHS : seqX' (R := R) (n + 1) = seqX (k + 1) := by
        unfold seqX'
        by_cases hk0 : k = 0
        · have hn0 : n = 0 := by rw [← hsq, hk0]
          subst hn0
          have h1 : Nat.sqrt 1 = 1 := by decide
          simp only [h1, ↓reduceIte, hk0]
        · have hlt : n + 1 < (k + 1) * (k + 1) := by
            have : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by grind
            omega
          have hsq1 : Nat.sqrt (n + 1) = k := nat_sqrt_eq_of_bounds (by omega) hlt
          have hne : k * k ≠ n + 1 := by omega
          rw [hsq1]; simp only [hne, ↓reduceIte]
      have hRHS : vcomb (alphaSeq' (R := R) n) (seqX' n) (SSeq n (seqX' n)) =
          vcomb (alphaSeq k) (seqX k) (TSeq k (seqX k)) := by
        unfold alphaSeq' seqX' SSeq
        have hsq' : Nat.sqrt n * Nat.sqrt n = n := hsq
        simp only [hsq', ↓reduceIte]; rfl
      rw [hLHS, hRHS]
      exact halg.2.2.2.1 k
    · -- Case k^2 < n < (k+1)^2: SSeq n = id, seqX' n = seqX (k+1), seqX' (n+1) = seqX (k+1).
      have hLHS : seqX' (R := R) (n + 1) = seqX (k + 1) := by
        unfold seqX'
        by_cases hnext : n + 1 = (k + 1) * (k + 1)
        · rw [hnext, nat_sqrt_sq (k + 1)]
          simp only [↓reduceIte]
        · have hlt : n + 1 < (k + 1) * (k + 1) := by omega
          have hsq1 : Nat.sqrt (n + 1) = k := nat_sqrt_eq_of_bounds (by omega) hlt
          have hne : k * k ≠ n + 1 := by omega
          rw [hsq1]; simp only [hne, ↓reduceIte]
      have hRHS : vcomb (alphaSeq' (R := R) n) (seqX' n) (SSeq n (seqX' n)) = seqX (k + 1) := by
        unfold seqX' SSeq
        have hsq' : ¬ Nat.sqrt n * Nat.sqrt n = n := hsq
        simp only [hsq', ↓reduceIte]
        apply Prod.ext <;> (unfold vcomb vadd vsmul id; dsimp; grind)
      rw [hLHS, hRHS]
  · intro n
    let k := Nat.sqrt n
    have hk1 : k * k ≤ n := Nat.sqrt_le n
    have hk2 : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    by_cases hnext : n + 1 = (k + 1) * (k + 1)
    · unfold alphaSeq' hSeq'
      rw [hnext, nat_sqrt_sq (k + 1)]
      simp only [↓reduceIte]
      exact halg.2.2.2.2 k
    · have hlt : n + 1 < (k + 1) * (k + 1) := by omega
      have hsq1 : Nat.sqrt (n + 1) = k := nat_sqrt_eq_of_bounds (by omega) hlt
      have hne : k * k ≠ n + 1 := by omega
      unfold alphaSeq' hSeq'
      rw [hsq1]; simp only [hne, ↓reduceIte]
      have h0le : (0 : R) ≤ alphaSeq (R := R) k :=
        le_trans' (le_of_lt' (div_pos' zero_lt_one' (nat_pos (by decide)))) (alphaSeq_props (R := R) k).1
      exact (maxR_eq_left h0le).symm

/-- `alphaSeq' n → 1` as `n → ∞`. -/
theorem alphaSeq'_converges_one : ConvergesScalar (R := R) alphaSeq' 1 := by
  intro eps heps
  obtain ⟨N, hN⟩ := alphaSeq_converges_one (R := R) eps heps
  refine ⟨N * N, fun n hn => ?_⟩
  have hge : N ≤ Nat.sqrt n := by
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    by_cases h : Nat.sqrt n < N
    · have hle : Nat.sqrt n + 1 ≤ N := h
      have hmul := Nat.mul_le_mul hle hle
      omega
    · omega
  exact hN (Nat.sqrt n) hge

/-- Partial sum shift: `partialSum f (a + b) = partialSum f a + partialSum (fun j => f (a + j)) b`. -/
theorem partialSum_add (f : Nat → R) (a b : Nat) :
    partialSum f (a + b) = partialSum f a + partialSum (fun j => f (a + j)) b := by
  induction b with
  | zero => rw [Nat.add_zero]; exact (add_zero' _).symm
  | succ k ih =>
    rw [Nat.add_succ]
    show partialSum f (a + k) + f (a + k) = partialSum f a + (partialSum (fun j => f (a + j)) k + f (a + k))
    rw [ih, add_assoc']

/-- Monotonicity of `partialSum`. -/
theorem partialSum_le_partialSum {f g : Nat → R} {n : Nat} (h : ∀ k, k < n → f k ≤ g k) :
    partialSum f n ≤ partialSum g n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih =>
    unfold partialSum
    exact add_le_add' (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

/-- Partial sum of a constant: `partialSum (fun _ => c) n = ofNatR n * c`. -/
theorem partialSum_const (c : R) (n : Nat) : partialSum (fun _ => c) n = ofNatR n * c := by
  induction n with
  | zero => show (0 : R) = 0 * c; grind
  | succ k ih =>
    unfold partialSum
    rw [ih, ofNatR_succ]; grind

/-- Dyadic harmonic lower bound: `∑_{k=0}^{2^m - 1} 1/(k + 1) ≥ m / 2`. -/
theorem harmonic_dyadic_ge (m : Nat) :
    ofNatR m / 2 ≤ partialSum (R := R) (fun k => 1 / ofNatR (k + 1)) (2 ^ m) := by
  induction m with
  | zero =>
    show (0 : R) / 2 ≤ partialSum (fun k => 1 / ofNatR (k + 1)) 1
    have hL : (0 : R) / 2 = 0 := by grind
    have hR : partialSum (R := R) (fun k => 1 / ofNatR (k + 1)) 1 = 1 := by
      unfold partialSum; show (0 : R) + 1 / 1 = 1; grind
    rw [hL, hR]; exact le_of_lt' zero_lt_one'
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    rw [hpow, partialSum_add]
    have hblock : (1 : R) / 2 ≤
        partialSum (R := R) (fun j => 1 / ofNatR (2 ^ k + j + 1)) (2 ^ k) := by
      have hterm : ∀ j, j < 2 ^ k →
          (1 : R) / ofNatR (2 * 2 ^ k) ≤ 1 / ofNatR (2 ^ k + j + 1) := by
        intro j hj
        exact div_le_div_of_nonneg_left' (le_of_lt' zero_lt_one')
          (ofNatR_pos (n := 2 ^ k + j + 1) (by omega))
          (ofNatR_le_ofNatR (m := 2 ^ k + j + 1) (n := 2 * 2 ^ k) (by omega))
      have hle := partialSum_le_partialSum hterm
      rw [partialSum_const] at hle
      have h2k_pos : (0 : R) < ofNatR (2 ^ k) := ofNatR_pos (Nat.two_pow_pos k)
      have h2k_ne := ne_of_gt' h2k_pos
      have heq : ofNatR (R := R) (2 ^ k) * (1 / ofNatR (2 * 2 ^ k)) = 1 / 2 := by
        rw [ofNatR_mul]; change ofNatR (2 ^ k) * (1 / (2 * ofNatR (2 ^ k))) = 1 / 2; grind
      rw [heq] at hle; exact hle
    have hsum := add_le_add' ih hblock
    have hL : ofNatR (R := R) (k + 1) / 2 = ofNatR k / 2 + 1 / 2 := by
      rw [ofNatR_succ]; grind
    rw [hL]; exact hsum

/-- Divergence of `∑ (1 - α'_n) = +∞` for the stuttered Regime C counterexample! -/
theorem alphaSeq'_series_diverges :
    ∀ M : R, ∃ N : Nat, M ≤ partialSum (R := R) (fun n => 1 - alphaSeq' n) N := by
  -- First show that each block [k², (k+1)²) contributes (2k + 1) * smaxSeq k ≥ 1 / (25 * (k + 10)) for k ≥ 10
  have hblock : ∀ k : Nat,
      partialSum (R := R) (fun n => 1 - alphaSeq' n) ((k + 1) * (k + 1)) =
      partialSum (R := R) (fun n => 1 - alphaSeq' n) (k * k) + ofNatR (2 * k + 1) * smaxSeq k := by
    intro k
    have hsplit : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by grind
    rw [hsplit, partialSum_add]
    congr 1
    have hconst : partialSum (R := R) (fun j => 1 - alphaSeq' (k * k + j)) (2 * k + 1) =
        partialSum (R := R) (fun _ => smaxSeq k) (2 * k + 1) := by
      apply le_antisymm'
      · apply partialSum_le_partialSum; intro j hj
        have hsq : Nat.sqrt (k * k + j) = k := nat_sqrt_eq_of_bounds (by omega) (by grind)
        unfold alphaSeq'; rw [hsq]; unfold alphaSeq
        have he : (1 : R) - (1 - smaxSeq k) = smaxSeq k := by grind
        rw [he]; exact le_refl' _
      · apply partialSum_le_partialSum; intro j hj
        have hsq : Nat.sqrt (k * k + j) = k := nat_sqrt_eq_of_bounds (by omega) (by grind)
        unfold alphaSeq'; rw [hsq]; unfold alphaSeq
        have he : (1 : R) - (1 - smaxSeq k) = smaxSeq k := by grind
        rw [he]; exact le_refl' _
    rw [hconst, partialSum_const]
  -- By induction on m, partialSum at (m + 10)² ≥ (1/25) * ∑_{j=0}^{m-1} 1/(j + 20)
  have hsum_blocks : ∀ m : Nat,
      ((1 : R) / 25) * partialSum (R := R) (fun j => 1 / ofNatR (j + 20)) m ≤
      partialSum (R := R) (fun n => 1 - alphaSeq' n) ((m + 10) * (m + 10)) := by
    intro m
    induction m with
    | zero =>
      have hL : ((1 : R) / 25) * partialSum (R := R) (fun j => 1 / ofNatR (j + 20)) 0 = 0 := by
        unfold partialSum; grind
      rw [hL]
      -- partialSum of nonnegative terms is ≥ 0
      have hnonneg : ∀ r : Nat, (0 : R) ≤ partialSum (R := R) (fun n => 1 - alphaSeq' n) r := by
        intro r
        induction r with
        | zero => exact le_refl' 0
        | succ t iht =>
          unfold partialSum
          have h1 : (0 : R) ≤ 1 - alphaSeq' (R := R) t :=
            le_of_lt' (sub_pos_of_lt' (alphaSeq_props (R := R) (Nat.sqrt t)).2.1)
          have h := add_le_add' iht h1; rw [add_zero'] at h; exact h
      exact hnonneg _
    | succ k ih =>
      have heq : k + 1 + 10 = (k + 10) + 1 := by omega
      rw [heq, hblock (k + 10)]
      unfold partialSum
      rw [left_distrib']
      apply add_le_add' ih
      -- Need (1/25) * (1 / (k + 20)) ≤ (2*(k+10) + 1) * smaxSeq (k + 10)
      have hdl := delta_lower_bound (R := R) (k + 10)
      have hs := (smaxOf_bounds (seqX_good (R := R) (k + 10))).1
      have hm_pos : (0 : R) < ofNatR (k + 20) := ofNatR_pos (by omega)
      have h5m_pos : (0 : R) < 5 * ofNatR (k + 20) := mul_pos' (nat_pos (by decide)) hm_pos
      have hkk : k + 10 + 10 = k + 20 := by omega
      rw [hkk] at hdl
      have hdl_sq : (1 / (5 * ofNatR (k + 20))) * (1 / (5 * ofNatR (k + 20))) ≤
          deltaOf (seqX (R := R) (k + 10)) * deltaOf (seqX (R := R) (k + 10)) :=
        le_trans' (mul_le_mul_of_nonneg_left' hdl (le_of_lt' (div_pos' zero_lt_one' h5m_pos)))
          (mul_le_mul_of_nonneg_right' hdl (le_of_lt' (seqX_good (R := R) (k + 10)).2.2.2.1))
      have hs_ge : (1 : R) / (25 * (ofNatR (k + 20) * ofNatR (k + 20))) ≤ smaxSeq (R := R) (k + 10) := by
        have hm_ne := ne_of_gt' hm_pos
        have hsq_eq : (1 / (5 * ofNatR (R := R) (k + 20))) * (1 / (5 * ofNatR (k + 20))) =
            1 / (25 * (ofNatR (k + 20) * ofNatR (k + 20))) := by grind
        rw [← hsq_eq]
        exact le_trans' hdl_sq (le_of_lt' hs)
      have h2k_ge : ofNatR (R := R) (k + 20) ≤ ofNatR (2 * (k + 10) + 1) :=
        ofNatR_le_ofNatR (by omega)
      have hprod := le_trans'
        (mul_le_mul_of_nonneg_right' h2k_ge (le_of_lt' (div_pos' zero_lt_one'
          (mul_pos' (nat_pos (by decide)) (mul_pos' hm_pos hm_pos)))))
        (mul_le_mul_of_nonneg_left' hs_ge (ofNatR_nonneg (2 * (k + 10) + 1)))
      have hm_ne := ne_of_gt' hm_pos
      have hL : ofNatR (R := R) (k + 20) * (1 / (25 * (ofNatR (k + 20) * ofNatR (k + 20)))) =
          ((1 : R) / 25) * (1 / ofNatR (k + 20)) := by grind
      rw [hL] at hprod; exact hprod
  -- Now compare ∑_{j=0}^{m-1} 1/(j + 20) with the harmonic sum up to 2^p!
  intro M
  obtain ⟨K, hK⟩ := ArchimedeanOrderedField.arch (50 * M + 40)
  let p := K + 5
  -- 2^p ≥ 32 > 19, and ∑_{k=0}^{2^p - 1} 1/(k+1) = ∑_{k=0}^{18} 1/(k+1) + ∑_{j=0}^{2^p - 20} 1/(j+20)
  have hpow_ge : 20 ≤ 2 ^ p := by
    have : 2 ^ 5 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    have h32 : 2 ^ 5 = 32 := by decide
    omega
  let m := 2 ^ p - 19
  have hsplit_harm : 2 ^ p = 19 + m := by omega
  have hharm := harmonic_dyadic_ge (R := R) p
  rw [hsplit_harm, partialSum_add] at hharm
  -- Bound the first 19 terms by 19 (each 1/(k+1) ≤ 1)
  have hhead : partialSum (R := R) (fun k => 1 / ofNatR (k + 1)) 19 ≤ 19 := by
    have hle := partialSum_le_partialSum (f := fun k => (1 : R) / ofNatR (k + 1)) (g := fun _ => (1 : R))
      (n := 19) (fun k _ => by
        rw [div_le_iff' (ofNatR_pos (n := k + 1) (by omega)), one_mul']
        exact ofNatR_le_ofNatR (m := 1) (n := k + 1) (by omega))
    rw [partialSum_const, mul_one'] at hle
    exact hle
  -- Note (fun j => 1 / ofNatR (19 + j + 1)) = (fun j => 1 / ofNatR (j + 20))
  have htail_eq : partialSum (R := R) (fun j => 1 / ofNatR (19 + j + 1)) m =
      partialSum (R := R) (fun j => 1 / ofNatR (j + 20)) m := by
    congr 1; funext j; congr 1; congr 1; omega
  rw [htail_eq] at hharm
  -- So tail ≥ p / 2 - 19 ≥ (50*M + 40)/2 - 19 = 25*M + 1 > 25*M!
  have htail_ge : 25 * M ≤ partialSum (R := R) (fun j => 1 / ofNatR (j + 20)) m := by
    have hp_ge : 50 * M + 40 < ofNatR p :=
      lt_of_lt_of_le' hK (ofNatR_le_ofNatR (m := K) (n := p) (by omega))
    have hp2 : 25 * M + 20 < ofNatR p / 2 := by
      have h := mul_lt_mul_of_pos_right' hp_ge (inv_pos_of_pos' (nat_pos (n := 2) (by decide)))
      have hL : (50 * M + 40) * (2 : R)⁻¹ = 25 * M + 20 := by grind
      have hR : ofNatR (R := R) p * (2 : R)⁻¹ = ofNatR p / 2 := by grind
      change (50 * M + 40) * (2 : R)⁻¹ < ofNatR p * (2 : R)⁻¹ at h
      rw [hL, hR] at h; exact h
    have h1 := le_trans' (le_of_lt' hp2) hharm
    have h2 := le_trans' h1 (add_le_add_right' hhead _)
    -- 25*M + 20 ≤ 19 + tail ⇒ 25*M ≤ tail
    have h3 := add_le_add_right' h2 (-19)
    have hL : 25 * M + 20 + -19 = 25 * M + 1 := by grind
    have hR : 19 + partialSum (R := R) (fun j => 1 / ofNatR (j + 20)) m + -19 =
        partialSum (R := R) (fun j => 1 / ofNatR (j + 20)) m := by grind
    rw [hL, hR] at h3
    have h25le : 25 * M ≤ 25 * M + 1 := by
      have := add_le_add_left' (le_of_lt' zero_lt_one') (25 * M)
      rw [add_zero'] at this; exact this
    exact le_trans' h25le h3
  refine ⟨(m + 10) * (m + 10), ?_⟩
  have h1 := mul_le_mul_of_nonneg_left' htail_ge (le_of_lt' (div_pos' zero_lt_one' (nat_pos (n := 25) (by decide))))
  have hM : ((1 : R) / 25) * (25 * M) = M := by grind
  rw [hM] at h1
  exact le_trans' h1 (hsum_blocks m)

/-- **MAIN THEOREM 2 (Regime C Counterexample — `α'_n ↑ 1` AND `∑(1 - α'_n) = +∞`)**:
    In `H = R²` with the strictly convex ellipse `C = {(u, v) : u² + 4v² ≤ 1}`:
    - `{SSeq n}` is a countable family of nonexpansive, inward mappings (infinitely many
      strictly non-self: `S_{k²} = T_k`) with unique common fixed point `F = {(0, 0)}` and
      satisfying Definition 5 (`IsUniformlyWeaklyClosed`).
    - Algorithm (4) from `x_0 = (21/29, 10/29) ∈ C` produces `{seqX' n} ⊂ C` and
      `{alphaSeq' n}` with `α'_n ↑ 1` AND `∑_{n=0}^∞ (1 - α'_n) = +∞` (strictly outside
      BOTH Case (1) and Case (2) of Theorem 7).
    - Yet for EVERY common fixed point `p ∈ F`, `{seqX' n}` does NOT converge weakly
      (nor strongly) to `p` (indeed `‖seqX' n - p‖² > 5/8` for all `n`). -/
theorem guo_li_su_remark_counterexample_regime_C :
    (∃ x : Vec2 R, inC x) ∧
    (∀ x y : Vec2 R, ∀ t : R, onBoundaryC x → onBoundaryC y → x ≠ y → 0 < t → t < 1 →
      inCInt (vcomb t x y)) ∧
    (∀ n, IsNonexpansive (R := R) (SSeq n)) ∧
    (∀ k, IsNonSelf (R := R) (SSeq (k * k))) ∧
    (∀ n, IsInward (R := R) (SSeq n)) ∧
    IsCommonFixedPoint (R := R) SSeq vzero ∧
    (∀ p : Vec2 R, IsCommonFixedPoint (R := R) SSeq p → p = vzero) ∧
    IsUniformlyWeaklyClosed (R := R) SSeq ∧
    IsAlgorithm4 (R := R) SSeq seqX' alphaSeq' hSeq' ∧
    ConvergesScalar (R := R) alphaSeq' 1 ∧
    (∀ M : R, ∃ N : Nat, M ≤ partialSum (R := R) (fun n => 1 - alphaSeq' n) N) ∧
    (∀ p : Vec2 R, IsCommonFixedPoint (R := R) SSeq p → ¬ WeaklyConvergesVec (R := R) seqX' p) := by
  refine ⟨C_nonempty, fun x y t hx hy hne ht0 ht1 => C_strictly_convex hx hy hne ht0 ht1,
    SSeq_nonexpansive,
    fun k => by rw [SSeq_sq k]; exact rot_non_self (lt_trans' (div_pos' (nat_pos (by decide)) (nat_pos (by decide)))
      (tOf_bounds (seqX_good (R := R) k)).1),
    SSeq_inward,
    (SSeq_common_fixed_iff vzero).mpr rfl,
    fun p hp => (SSeq_common_fixed_iff p).mp hp,
    SSeq_uniformly_weakly_closed,
    seqX'_is_algorithm4,
    alphaSeq'_converges_one,
    alphaSeq'_series_diverges,
    ?_⟩
  intro p hp
  have hp0 : p = vzero := (SSeq_common_fixed_iff p).mp hp
  rw [hp0]
  apply not_weakly_converges_of_distSq_ge (c := (5 : R) / 8)
    (div_pos' (nat_pos (by decide)) (nat_pos (by decide)))
  intro n
  have hdist : distSq (seqX' (R := R) n) vzero = normSq (seqX' (R := R) n) := by
    unfold distSq normSq vsub vzero; dsimp; grind
  rw [hdist]
  unfold seqX'
  split
  · exact le_of_lt' (seqX_normSq_gt (R := R) (Nat.sqrt n))
  · exact le_of_lt' (seqX_normSq_gt (R := R) (Nat.sqrt n + 1))

end RegimeC

/-! ## Section 9: Concrete Non-Vacuity Instantiation on `RatF` & Axiom Audit -/

theorem concrete_regime_B_on_RatF :
    (∃ x : Vec2 RatF, inC x) ∧
    (∀ x y : Vec2 RatF, ∀ t : RatF, onBoundaryC x → onBoundaryC y → x ≠ y → 0 < t → t < 1 →
      inCInt (vcomb t x y)) ∧
    (∀ n, IsNonexpansive (R := RatF) (TSeq n)) ∧
    (∀ n, IsNonSelf (R := RatF) (TSeq n)) ∧
    (∀ n, IsInward (R := RatF) (TSeq n)) ∧
    IsCommonFixedPoint (R := RatF) TSeq vzero ∧
    (∀ p : Vec2 RatF, IsCommonFixedPoint (R := RatF) TSeq p → p = vzero) ∧
    IsUniformlyWeaklyClosed (R := RatF) TSeq ∧
    IsAlgorithm4 (R := RatF) TSeq seqX alphaSeq alphaSeq ∧
    ConvergesScalar (R := RatF) alphaSeq 1 ∧
    (∀ n, partialSum (fun k => 1 - alphaSeq k) n ≤ (4 : RatF) / 3) ∧
    (∀ p : Vec2 RatF, IsCommonFixedPoint (R := RatF) TSeq p → ¬ WeaklyConvergesVec (R := RatF) seqX p) :=
  guo_li_su_remark_counterexample_regime_B (R := RatF)

theorem concrete_regime_C_on_RatF :
    (∃ x : Vec2 RatF, inC x) ∧
    (∀ x y : Vec2 RatF, ∀ t : RatF, onBoundaryC x → onBoundaryC y → x ≠ y → 0 < t → t < 1 →
      inCInt (vcomb t x y)) ∧
    (∀ n, IsNonexpansive (R := RatF) (SSeq n)) ∧
    (∀ k, IsNonSelf (R := RatF) (SSeq (k * k))) ∧
    (∀ n, IsInward (R := RatF) (SSeq n)) ∧
    IsCommonFixedPoint (R := RatF) SSeq vzero ∧
    (∀ p : Vec2 RatF, IsCommonFixedPoint (R := RatF) SSeq p → p = vzero) ∧
    IsUniformlyWeaklyClosed (R := RatF) SSeq ∧
    IsAlgorithm4 (R := RatF) SSeq seqX' alphaSeq' hSeq' ∧
    ConvergesScalar (R := RatF) alphaSeq' 1 ∧
    (∀ M : RatF, ∃ N : Nat, M ≤ partialSum (R := RatF) (fun n => 1 - alphaSeq' n) N) ∧
    (∀ p : Vec2 RatF, IsCommonFixedPoint (R := RatF) SSeq p → ¬ WeaklyConvergesVec (R := RatF) seqX' p) :=
  guo_li_su_remark_counterexample_regime_C (R := RatF)

end GuoLiSuCounterexample

#print axioms GuoLiSuCounterexample.guo_li_su_remark_counterexample_regime_B
#print axioms GuoLiSuCounterexample.guo_li_su_remark_counterexample_regime_C
#print axioms GuoLiSuCounterexample.concrete_regime_B_on_RatF
#print axioms GuoLiSuCounterexample.concrete_regime_C_on_RatF


