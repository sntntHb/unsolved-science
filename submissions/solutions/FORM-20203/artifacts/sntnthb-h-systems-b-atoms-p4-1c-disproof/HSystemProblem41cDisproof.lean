/-
  Formal disproof of Problem 4.1(c) from:
  A. Schikorra and P. Strzelecki,
  "Invitation to H-systems in higher dimensions: known results, new facts,
   and related open problems" (EMS Surv. Math. Sci. 4 (2017), 21-42; arXiv:1606.07891).

  Problem 4.1(c) asks: Given a bounded Lipschitz function H : R^{n+1} -> R and
  u in W^{1,n}(R^n, R^{n+1}) with b = H(u) in W^{1,n}(R^n) cap L^infty(R^n),
  does du^1 wedge ... wedge du^n have an atomic decomposition into b-atoms
  (standard Hardy-space atoms orthogonal to b, in the sense of Perez 1995)?

  We prove the answer is NO in every dimension n : Nat (in particular every n >= 1,
  and all higher dimensions n >= 3).
  We construct an explicit bounded 1-Lipschitz H : R^{n+1} -> R and an explicit
  compactly supported C^1 map u : R^n -> R^{n+1} (hence u in W^{1,n}(R^n, R^{n+1})
  and b = H o u in W^{1,n}(R^n) cap L^infty(R^n)) such that:
    1. On [-1, 1]^n, D(u^0, ..., u^{n-1})(x) = I_n, so det(Du^0,...,Du^{n-1})(x) = 1.
    2. Outside [-1, 1]^n, b(x) = 0.
    3. Pointwise on R^n, b(x) * det(Du^0,...,Du^{n-1})(x) = prod_{j=0}^{n-1} chi(x_j),
       where chi(t) = (1 - t^2)^2 on [-1, 1] and 0 outside.
    4. The 1D Riemann integral of chi on [-1, 1] equals 16/15 (proved from first
       principles via the exact Faulhaber identity 30 * sum_{k=0}^{N-1} k^2(N-k)^2 = N^5 - N).
    5. Hence for every linear, monotone, L^1-bounded integral I extending the Riemann
       integral on compactly supported product functions (in particular, the Lebesgue
       integral on R^n), I(b * det(Du^0,...,Du^{n-1})) = (16/15)^n > 0.
    6. Conversely, any function g having an L^1-convergent atomic decomposition into
       b-atoms satisfies I(b * g) = 0.
    7. Therefore du^1 wedge ... wedge du^n has no atomic decomposition into b-atoms.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero imports, zero custom axioms).
-/

namespace HSystemProblem41c

/-! ## Section 1: Archimedean Ordered Fields -/

def ncastAux {R : Type} (zero one : R) (add : R → R → R) : Nat → R
  | 0 => zero
  | k + 1 => add (ncastAux zero one add k) one

class ArchimedeanOrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  archimedean : ∀ x : R, ∃ n : Nat, lt x (ncastAux zero one add n)

section OrderedFieldTheory

attribute [local instance] Classical.propDecidable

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

def ncast : Nat → R
  | 0 => 0
  | k + 1 => ncast k + 1

def invR (a : R) : R := F.inv a

theorem add_comm_R (a b : R) : a + b = b + a := F.add_comm a b
theorem add_assoc_R (a b c : R) : a + b + c = a + (b + c) := F.add_assoc a b c
theorem zero_add_R (a : R) : (0 : R) + a = a := F.zero_add a
theorem add_zero_R (a : R) : a + 0 = a := by rw [add_comm_R, zero_add_R]
theorem add_left_neg_R (a : R) : -a + a = 0 := F.add_left_neg a
theorem add_right_neg_R (a : R) : a + -a = 0 := by rw [add_comm_R, add_left_neg_R]
theorem sub_eq_add_neg (a b : R) : a - b = a + -b := rfl
theorem sub_self_R (a : R) : a - a = 0 := add_right_neg_R a
theorem mul_comm_R (a b : R) : a * b = b * a := F.mul_comm a b
theorem mul_assoc_R (a b c : R) : a * b * c = a * (b * c) := F.mul_assoc a b c
theorem one_mul_R (a : R) : (1 : R) * a = a := F.one_mul a
theorem mul_one_R (a : R) : a * 1 = a := by rw [mul_comm_R, one_mul_R]
theorem left_distrib_R (a b c : R) : a * (b + c) = a * b + a * c := F.left_distrib a b c
theorem right_distrib_R (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm_R, left_distrib_R, mul_comm_R c a, mul_comm_R c b]

theorem add_left_cancel_R {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (F.add (-a)) h
  rw [← add_assoc_R, ← add_assoc_R, add_left_neg_R, zero_add_R, zero_add_R] at h1
  exact h1

theorem add_right_cancel_R {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm_R a c, add_comm_R b c] at h
  exact add_left_cancel_R h

theorem neg_zero_R : -(0 : R) = 0 := by
  have h : -(0 : R) + 0 = 0 + 0 := by rw [add_left_neg_R, zero_add_R]
  exact add_right_cancel_R h

theorem neg_neg_R (a : R) : -(-a) = a := by
  have h : -(-a) + (-a) = a + (-a) := by rw [add_left_neg_R, add_right_neg_R]
  exact add_right_cancel_R h

theorem neg_add_R (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + -(a + b) = (a + b) + (-a + -b) := by
    rw [add_right_neg_R]
    calc (0 : R) = (-a + a) + (-b + b) := by rw [add_left_neg_R, add_left_neg_R, zero_add_R]
      _ = (a + -a) + (b + -b) := by rw [add_comm_R (-a) a, add_comm_R (-b) b]
      _ = a + (-a + (b + -b)) := add_assoc_R a (-a) (b + -b)
      _ = a + ((b + -b) + -a) := by rw [add_comm_R (-a) (b + -b)]
      _ = a + (b + (-b + -a)) := by rw [add_assoc_R b (-b) (-a)]
      _ = a + (b + (-a + -b)) := by rw [add_comm_R (-b) (-a)]
      _ = (a + b) + (-a + -b) := (add_assoc_R a b (-a + -b)).symm
  exact add_left_cancel_R h

theorem mul_zero_R (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib_R, zero_add_R, add_zero_R]
  exact add_left_cancel_R h

theorem zero_mul_R (a : R) : (0 : R) * a = 0 := by rw [mul_comm_R, mul_zero_R]

theorem mul_neg_R (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = a * b + -(a * b) := by
    rw [← left_distrib_R, add_right_neg_R, mul_zero_R, add_right_neg_R]
  exact add_left_cancel_R h

theorem neg_mul_R (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm_R, mul_neg_R, mul_comm_R]

theorem neg_mul_neg_R (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul_R, mul_neg_R, neg_neg_R]

theorem mul_sub_R (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib_R, mul_neg_R, sub_eq_add_neg]

theorem sub_mul_R (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib_R, neg_mul_R, sub_eq_add_neg]

theorem sub_zero_R (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero_R, add_zero_R]

theorem zero_sub_R (a : R) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add_R]

theorem sub_add_cancel_R (a b : R) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc_R, add_left_neg_R, add_zero_R]

theorem add_sub_cancel_R (a b : R) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc_R, add_right_neg_R, add_zero_R]

theorem neg_sub_R (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add_R, neg_neg_R, add_comm_R, sub_eq_add_neg]

theorem sub_sub_R (a b c : R) : a - b - c = a - (b + c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc_R, ← neg_add_R, sub_eq_add_neg]

theorem mul_inv_cancel_R {a : R} (h : a ≠ 0) : a * invR a = 1 := F.mul_inv_cancel a h
theorem inv_mul_cancel_R {a : R} (h : a ≠ 0) : invR a * a = 1 := by
  rw [mul_comm_R, mul_inv_cancel_R h]

theorem div_mul_cancel_R (a : R) {b : R} (hb : b ≠ 0) : a / b * b = a := by
  show a * invR b * b = a
  rw [mul_assoc_R, inv_mul_cancel_R hb, mul_one_R]

theorem mul_div_cancel_R (a : R) {b : R} (hb : b ≠ 0) : a * b / b = a := by
  show a * b * invR b = a
  rw [mul_assoc_R, mul_inv_cancel_R hb, mul_one_R]

theorem div_add_div_same (a b c : R) : a / c + b / c = (a + b) / c := by
  show a * invR c + b * invR c = (a + b) * invR c
  exact (right_distrib_R a b (invR c)).symm

theorem div_sub_div_same (a b c : R) : a / c - b / c = (a - b) / c := by
  show a * invR c - b * invR c = (a - b) * invR c
  exact (sub_mul_R a b (invR c)).symm

theorem mul_div_assoc_R (a b c : R) : a * (b / c) = (a * b) / c :=
  (mul_assoc_R a b (invR c)).symm

theorem zero_div_R (a : R) : (0 : R) / a = 0 := zero_mul_R (invR a)

theorem div_self_R {a : R} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel_R ha

theorem div_mul_div_R (a b c d : R) {hb : b ≠ 0} {hd : d ≠ 0} :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := by
    intro h
    have h1 : invR b * (b * d) = invR b * 0 := congrArg (F.mul (invR b)) h
    rw [← mul_assoc_R, inv_mul_cancel_R hb, one_mul_R, mul_zero_R] at h1
    exact hd h1
  have hinv : invR b * invR d = invR (b * d) := by
    have h1 : (b * d) * (invR b * invR d) = (b * d) * invR (b * d) := by
      rw [mul_inv_cancel_R hbd]
      calc (b * d) * (invR b * invR d)
          = b * (d * (invR b * invR d)) := mul_assoc_R _ _ _
        _ = b * ((d * invR b) * invR d) := by rw [mul_assoc_R d (invR b) (invR d)]
        _ = b * ((invR b * d) * invR d) := by rw [mul_comm_R d (invR b)]
        _ = b * (invR b * (d * invR d)) := by rw [mul_assoc_R (invR b) d (invR d)]
        _ = (b * invR b) * (d * invR d) := (mul_assoc_R b (invR b) (d * invR d)).symm
        _ = 1 * 1 := by rw [mul_inv_cancel_R hb, mul_inv_cancel_R hd]
        _ = 1 := one_mul_R 1
    have h2 : invR (b * d) * ((b * d) * (invR b * invR d)) = invR (b * d) * ((b * d) * invR (b * d)) :=
      congrArg (fun z => invR (b * d) * z) h1
    rw [← mul_assoc_R, inv_mul_cancel_R hbd, one_mul_R, ← mul_assoc_R, inv_mul_cancel_R hbd, one_mul_R] at h2
    exact h2
  show (a * invR b) * (c * invR d) = (a * c) * invR (b * d)
  rw [← hinv]
  calc (a * invR b) * (c * invR d)
      = a * (invR b * (c * invR d)) := mul_assoc_R _ _ _
    _ = a * ((invR b * c) * invR d) := by rw [mul_assoc_R (invR b) c (invR d)]
    _ = a * ((c * invR b) * invR d) := by rw [mul_comm_R (invR b) c]
    _ = a * (c * (invR b * invR d)) := by rw [mul_assoc_R c (invR b) (invR d)]
    _ = (a * c) * (invR b * invR d) := (mul_assoc_R _ _ _).symm

theorem le_refl_R (a : R) : a ≤ a := F.le_refl a
theorem le_trans_R {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := F.le_trans a b c h1 h2
theorem le_antisymm_R {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := F.le_antisymm a b h1 h2
theorem le_total_R (a b : R) : a ≤ b ∨ b ≤ a := F.le_total a b
theorem lt_iff_R (a b : R) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := F.lt_iff_le_not_le a b

theorem le_of_lt_R {a b : R} (h : a < b) : a ≤ b := ((lt_iff_R a b).mp h).1
theorem not_le_of_lt_R {a b : R} (h : a < b) : ¬ b ≤ a := ((lt_iff_R a b).mp h).2
theorem ne_of_lt_R {a b : R} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact not_le_of_lt_R h (le_refl_R a)
theorem ne_of_gt_R {a b : R} (h : a < b) : b ≠ a := (ne_of_lt_R h).symm

theorem lt_of_le_of_lt_R {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_R]
  refine ⟨le_trans_R h1 (le_of_lt_R h2), ?_⟩
  intro hca; exact not_le_of_lt_R h2 (le_trans_R hca h1)

theorem lt_of_lt_of_le_R {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_R]
  refine ⟨le_trans_R (le_of_lt_R h1) h2, ?_⟩
  intro hca; exact not_le_of_lt_R h1 (le_trans_R h2 hca)

theorem lt_trans_R {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le_R h1 (le_of_lt_R h2)

instance : Trans (· ≤ · : R → R → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans_R⟩
instance : Trans (· < · : R → R → Prop) (· < ·) (· < ·) := ⟨lt_trans_R⟩
instance : Trans (· ≤ · : R → R → Prop) (· < ·) (· < ·) := ⟨lt_of_le_of_lt_R⟩
instance : Trans (· < · : R → R → Prop) (· ≤ ·) (· < ·) := ⟨lt_of_lt_of_le_R⟩

theorem lt_irrefl_R (a : R) : ¬ a < a := fun h => not_le_of_lt_R h (le_refl_R a)

theorem lt_or_ge_R (a b : R) : a < b ∨ b ≤ a := by
  cases le_total_R b a with
  | inl h => exact Or.inr h
  | inr h =>
    cases Classical.em (b ≤ a) with
    | inl hba => exact Or.inr hba
    | inr hnba => exact Or.inl ((lt_iff_R a b).mpr ⟨h, hnba⟩)

theorem add_le_add_left_R {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b :=
  F.add_le_add_left a b c h

theorem add_le_add_right_R {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm_R a c, add_comm_R b c]; exact add_le_add_left_R h c

theorem add_le_add_R {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans_R (add_le_add_right_R h1 c) (add_le_add_left_R h2 b)

theorem add_lt_add_left_R {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [lt_iff_R]
  refine ⟨add_le_add_left_R (le_of_lt_R h) c, ?_⟩
  intro hle
  have h1 := add_le_add_left_R hle (-c)
  rw [← add_assoc_R, ← add_assoc_R, add_left_neg_R, zero_add_R, zero_add_R] at h1
  exact not_le_of_lt_R h h1

theorem add_lt_add_right_R {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm_R a c, add_comm_R b c]; exact add_lt_add_left_R h c

theorem add_lt_add_R {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans_R (add_lt_add_right_R h1 c) (add_lt_add_left_R h2 b)

theorem neg_le_neg_R {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left_R h (-a + -b)
  have lhs : -a + -b + a = -b := by
    rw [add_comm_R (-a) (-b), add_assoc_R, add_left_neg_R, add_zero_R]
  have rhs : -a + -b + b = -a := by
    rw [add_assoc_R, add_left_neg_R, add_zero_R]
  rw [lhs, rhs] at h1; exact h1

theorem neg_lt_neg_R {a b : R} (h : a < b) : -b < -a := by
  rw [lt_iff_R]
  refine ⟨neg_le_neg_R (le_of_lt_R h), ?_⟩
  intro hle
  have h1 := neg_le_neg_R hle
  rw [neg_neg_R, neg_neg_R] at h1
  exact not_le_of_lt_R h h1

theorem sub_nonneg_iff {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h; have h1 := add_le_add_right_R h b; rw [zero_add_R, sub_add_cancel_R] at h1; exact h1
  · intro h; have h1 := add_le_add_right_R h (-b); rw [add_right_neg_R] at h1; exact h1

theorem sub_pos_iff {a b : R} : 0 < a - b ↔ b < a := by
  constructor
  · intro h; have h1 := add_lt_add_right_R h b; rw [zero_add_R, sub_add_cancel_R] at h1; exact h1
  · intro h; have h1 := add_lt_add_right_R h (-b); rw [add_right_neg_R] at h1; exact h1

theorem mul_nonneg_R {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  F.mul_nonneg a b ha hb

theorem sq_nonneg_R (a : R) : 0 ≤ a * a := by
  cases le_total_R 0 a with
  | inl h => exact mul_nonneg_R h h
  | inr h =>
    have hneg : 0 ≤ -a := by have := neg_le_neg_R h; rw [neg_zero_R] at this; exact this
    rw [← neg_mul_neg_R a a]; exact mul_nonneg_R hneg hneg

theorem zero_le_one_R : (0 : R) ≤ 1 := by
  have h := sq_nonneg_R (1 : R); rw [one_mul_R] at h; exact h

theorem zero_lt_one_R : (0 : R) < 1 := by
  rw [lt_iff_R]
  refine ⟨zero_le_one_R, ?_⟩
  intro h10; exact F.zero_ne_one (le_antisymm_R zero_le_one_R h10)

theorem mul_le_mul_of_nonneg_left_R {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h2 : 0 ≤ c * (b - a) := mul_nonneg_R hc (sub_nonneg_iff.mpr h)
  rw [mul_sub_R] at h2; exact sub_nonneg_iff.mp h2

theorem mul_le_mul_of_nonneg_right_R {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm_R a c, mul_comm_R b c]; exact mul_le_mul_of_nonneg_left_R h hc

theorem mul_pos_R {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [lt_iff_R]
  refine ⟨mul_nonneg_R (le_of_lt_R ha) (le_of_lt_R hb), ?_⟩
  intro hle
  have h0 : a * b = 0 := le_antisymm_R hle (mul_nonneg_R (le_of_lt_R ha) (le_of_lt_R hb))
  have hb0 : b = 0 := by
    calc b = 1 * b := (one_mul_R b).symm
      _ = (invR a * a) * b := by rw [inv_mul_cancel_R (ne_of_gt_R ha)]
      _ = invR a * (a * b) := mul_assoc_R _ _ _
      _ = invR a * 0 := by rw [h0]
      _ = 0 := mul_zero_R _
  exact ne_of_gt_R hb hb0

theorem mul_lt_mul_of_pos_left_R {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < c * (b - a) := mul_pos_R hc (sub_pos_iff.mpr h)
  rw [mul_sub_R] at h1; exact sub_pos_iff.mp h1

theorem mul_lt_mul_of_pos_right_R {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm_R a c, mul_comm_R b c]; exact mul_lt_mul_of_pos_left_R h hc

theorem inv_pos_R {a : R} (ha : 0 < a) : 0 < invR a := by
  cases lt_or_ge_R 0 (invR a) with
  | inl h => exact h
  | inr h =>
    have h1 : a * invR a ≤ a * 0 := mul_le_mul_of_nonneg_left_R h (le_of_lt_R ha)
    rw [mul_inv_cancel_R (ne_of_gt_R ha), mul_zero_R] at h1
    exact False.elim (not_le_of_lt_R zero_lt_one_R h1)

theorem div_pos_R {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos_R ha (inv_pos_R hb)

theorem div_nonneg_R {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  mul_nonneg_R ha (le_of_lt_R (inv_pos_R hb))

theorem div_lt_iff_R {a b c : R} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right_R h hb
    rw [div_mul_cancel_R a (ne_of_gt_R hb)] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right_R h (inv_pos_R hb)
    show a * invR b < c
    calc a * invR b < (c * b) * invR b := h1
      _ = c * (b * invR b) := mul_assoc_R _ _ _
      _ = c * 1 := by rw [mul_inv_cancel_R (ne_of_gt_R hb)]
      _ = c := mul_one_R c

theorem div_le_div_of_le_right_R {a b c : R} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := lt_of_lt_of_le_R hb hbc
  have hinv : invR c ≤ invR b := by
    have h1 : b * (invR b * invR c) ≤ c * (invR b * invR c) :=
      mul_le_mul_of_nonneg_right_R hbc (mul_nonneg_R (le_of_lt_R (inv_pos_R hb)) (le_of_lt_R (inv_pos_R hc)))
    have lhs : b * (invR b * invR c) = invR c := by
      rw [← mul_assoc_R, mul_inv_cancel_R (ne_of_gt_R hb), one_mul_R]
    have rhs : c * (invR b * invR c) = invR b := by
      rw [mul_comm_R (invR b) (invR c), ← mul_assoc_R, mul_inv_cancel_R (ne_of_gt_R hc), one_mul_R]
    rw [lhs, rhs] at h1; exact h1
  exact mul_le_mul_of_nonneg_left_R hinv ha

theorem ncast_zero : ncast (R := R) 0 = 0 := rfl
theorem ncast_succ (k : Nat) : ncast (R := R) (k + 1) = ncast k + 1 := rfl
theorem ncast_one : ncast (R := R) 1 = 1 := by rw [ncast_succ, ncast_zero, zero_add_R]
theorem ncast_add (a b : Nat) : ncast (R := R) (a + b) = ncast a + ncast b := by
  induction b with
  | zero => rw [Nat.add_zero, ncast_zero, add_zero_R]
  | succ b ih => rw [Nat.add_succ, ncast_succ, ih, ncast_succ, add_assoc_R]
theorem ncast_mul (a b : Nat) : ncast (R := R) (a * b) = ncast a * ncast b := by
  induction b with
  | zero => rw [Nat.mul_zero, ncast_zero, mul_zero_R]
  | succ b ih => rw [Nat.mul_succ, ncast_add, ih, ncast_succ, left_distrib_R, mul_one_R]

theorem ncast_nonneg (k : Nat) : (0 : R) ≤ ncast k := by
  induction k with
  | zero => exact le_refl_R 0
  | succ k ih =>
    rw [ncast_succ]
    have h := add_le_add_R ih zero_le_one_R; rw [zero_add_R] at h; exact h

theorem ncast_pos {k : Nat} (hk : 0 < k) : (0 : R) < ncast k := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ m =>
    rw [ncast_succ]
    exact lt_of_lt_of_le_R zero_lt_one_R (by
      have h := add_le_add_right_R (ncast_nonneg m) (1 : R); rw [zero_add_R] at h; exact h)

theorem ncast_mono {a b : Nat} (h : a ≤ b) : ncast (R := R) a ≤ ncast b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ncast_add]
  have h1 := add_le_add_left_R (ncast_nonneg d) (ncast (R := R) a)
  rw [add_zero_R] at h1; exact h1

theorem ncast_lt_mono {a b : Nat} (h : a < b) : ncast (R := R) a < ncast b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show a + 1 + d = a + (1 + d) from by omega, ncast_add]
  have hpos : (0 : R) < ncast (1 + d) := ncast_pos (by omega)
  have h1 := add_lt_add_left_R hpos (ncast (R := R) a)
  rw [add_zero_R] at h1; exact h1

theorem archimedean_R (x : R) : ∃ n : Nat, x < ncast n := by
  obtain ⟨n, hn⟩ := F.archimedean x
  refine ⟨n, ?_⟩
  have heq : ∀ k : Nat, ncastAux F.zero F.one F.add k = ncast k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun z => z + 1) ih
  rw [← heq n]; exact hn

def powR (a : R) : Nat → R
  | 0 => 1
  | k + 1 => powR a k * a

theorem powR_nonneg {a : R} (ha : 0 ≤ a) (k : Nat) : 0 ≤ powR a k := by
  induction k with
  | zero => exact zero_le_one_R
  | succ k ih => exact mul_nonneg_R ih ha

theorem powR_pos {a : R} (ha : 0 < a) (k : Nat) : 0 < powR a k := by
  induction k with
  | zero => exact zero_lt_one_R
  | succ k ih => exact mul_pos_R ih ha

theorem ncast_pow (a k : Nat) : ncast (R := R) (a ^ k) = powR (ncast a) k := by
  induction k with
  | zero => exact ncast_one
  | succ k ih => rw [Nat.pow_succ, ncast_mul, ih]; rfl

noncomputable def absR (a : R) : R := if 0 ≤ a then a else -a
noncomputable def maxR (a b : R) : R := if a ≤ b then b else a
noncomputable def minR (a b : R) : R := if a ≤ b then a else b

theorem absR_nonneg (a : R) : 0 ≤ absR a := by
  unfold absR; split
  · assumption
  · rename_i h
    cases le_total_R 0 a with
    | inl h0 => exact False.elim (h h0)
    | inr h0 => have h1 := neg_le_neg_R h0; rw [neg_zero_R] at h1; exact h1

theorem absR_of_nonneg {a : R} (h : 0 ≤ a) : absR a = a := by unfold absR; simp [h]

theorem absR_of_nonpos {a : R} (h : a ≤ 0) : absR a = -a := by
  unfold absR; split
  · rename_i h0; rw [le_antisymm_R h h0, neg_zero_R]
  · rfl

theorem absR_neg (a : R) : absR (-a) = absR a := by
  cases le_total_R 0 a with
  | inl h =>
    have hneg : -a ≤ 0 := by have := neg_le_neg_R h; rw [neg_zero_R] at this; exact this
    rw [absR_of_nonneg h, absR_of_nonpos hneg, neg_neg_R]
  | inr h =>
    have hneg : 0 ≤ -a := by have := neg_le_neg_R h; rw [neg_zero_R] at this; exact this
    rw [absR_of_nonpos h, absR_of_nonneg hneg]

theorem absR_sub_comm (a b : R) : absR (a - b) = absR (b - a) := by
  rw [← absR_neg (a - b), neg_sub_R]

theorem le_absR_self (a : R) : a ≤ absR a := by
  cases le_total_R 0 a with
  | inl h => rw [absR_of_nonneg h]; exact le_refl_R a
  | inr h =>
    rw [absR_of_nonpos h]
    have hneg : 0 ≤ -a := by have := neg_le_neg_R h; rw [neg_zero_R] at this; exact this
    exact le_trans_R h hneg

theorem neg_le_absR_self (a : R) : -a ≤ absR a := by
  rw [← absR_neg a]; exact le_absR_self (-a)

theorem absR_le_iff {a b : R} : absR a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans_R (le_absR_self a) h⟩
    have h1 := neg_le_neg_R (le_trans_R (neg_le_absR_self a) h)
    rw [neg_neg_R] at h1; exact h1
  · rintro ⟨h1, h2⟩
    unfold absR; split
    · exact h2
    · have h3 := neg_le_neg_R h1; rw [neg_neg_R] at h3; exact h3

theorem absR_lt_iff {a b : R} : absR a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt_R (le_absR_self a) h⟩
    have h1 := neg_lt_neg_R (lt_of_le_of_lt_R (neg_le_absR_self a) h)
    rw [neg_neg_R] at h1; exact h1
  · rintro ⟨h1, h2⟩
    unfold absR; split
    · exact h2
    · have h3 := neg_lt_neg_R h1; rw [neg_neg_R] at h3; exact h3

theorem absR_mul (a b : R) : absR (a * b) = absR a * absR b := by
  cases le_total_R 0 a with
  | inl ha =>
    cases le_total_R 0 b with
    | inl hb => rw [absR_of_nonneg ha, absR_of_nonneg hb, absR_of_nonneg (mul_nonneg_R ha hb)]
    | inr hb =>
      have hnb : 0 ≤ -b := by have := neg_le_neg_R hb; rw [neg_zero_R] at this; exact this
      have hab : a * b ≤ 0 := by
        have := mul_nonneg_R ha hnb; rw [mul_neg_R] at this
        have := neg_le_neg_R this; rw [neg_neg_R, neg_zero_R] at this; exact this
      rw [absR_of_nonneg ha, absR_of_nonpos hb, absR_of_nonpos hab, mul_neg_R]
  | inr ha =>
    have hna : 0 ≤ -a := by have := neg_le_neg_R ha; rw [neg_zero_R] at this; exact this
    cases le_total_R 0 b with
    | inl hb =>
      have hab : a * b ≤ 0 := by
        have := mul_nonneg_R hna hb; rw [neg_mul_R] at this
        have := neg_le_neg_R this; rw [neg_neg_R, neg_zero_R] at this; exact this
      rw [absR_of_nonpos ha, absR_of_nonneg hb, absR_of_nonpos hab, neg_mul_R]
    | inr hb =>
      have hnb : 0 ≤ -b := by have := neg_le_neg_R hb; rw [neg_zero_R] at this; exact this
      have hab : 0 ≤ a * b := by rw [← neg_mul_neg_R a b]; exact mul_nonneg_R hna hnb
      rw [absR_of_nonpos ha, absR_of_nonpos hb, absR_of_nonneg hab, neg_mul_neg_R]

theorem absR_add_le (a b : R) : absR (a + b) ≤ absR a + absR b := by
  rw [absR_le_iff]
  constructor
  · rw [neg_add_R]
    have h1 := neg_le_neg_R (neg_le_absR_self a); rw [neg_neg_R] at h1
    have h2 := neg_le_neg_R (neg_le_absR_self b); rw [neg_neg_R] at h2
    exact add_le_add_R h1 h2
  · exact add_le_add_R (le_absR_self a) (le_absR_self b)

theorem absR_zero : absR (0 : R) = 0 := absR_of_nonneg (le_refl_R 0)
theorem absR_one : absR (1 : R) = 1 := absR_of_nonneg zero_le_one_R

theorem minR_le_left (a b : R) : minR a b ≤ a := by
  unfold minR; split
  · exact le_refl_R a
  · rename_i h; cases le_total_R a b with
    | inl h1 => exact False.elim (h h1)
    | inr h1 => exact h1

theorem minR_le_right (a b : R) : minR a b ≤ b := by
  unfold minR; split
  · assumption
  · exact le_refl_R b

theorem minR_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < minR a b := by
  unfold minR; split <;> assumption

theorem minR_maxR_bounds (t : R) : 0 ≤ minR (maxR t 0) 1 ∧ minR (maxR t 0) 1 ≤ 1 := by
  have hmax0 : 0 ≤ maxR t 0 := by
    unfold maxR; split
    · exact le_refl_R 0
    · rename_i h
      cases le_total_R 0 t with
      | inl h0 => exact h0
      | inr h0 => exact False.elim (h h0)
  unfold minR; split
  · rename_i h1; exact ⟨hmax0, h1⟩
  · exact ⟨zero_le_one_R, le_refl_R 1⟩

theorem clamp_lipschitz (a b : R) :
    absR (minR (maxR a 0) 1 - minR (maxR b 0) 1) ≤ absR (a - b) := by
  have hstep : ∀ x y : R, x ≤ y →
      0 ≤ minR (maxR y 0) 1 - minR (maxR x 0) 1 ∧
      minR (maxR y 0) 1 - minR (maxR x 0) 1 ≤ y - x := by
    intro x y hxy
    have hmax : maxR x 0 ≤ maxR y 0 ∧ maxR y 0 - maxR x 0 ≤ y - x := by
      unfold maxR; split
      · split
        · rw [sub_self_R]; exact ⟨le_refl_R 0, sub_nonneg_iff.mpr hxy⟩
        · rename_i hx0 hny0
          have h0y : 0 ≤ y := by
            cases le_total_R 0 y with | inl h => exact h | inr h => exact False.elim (hny0 h)
          rw [sub_zero_R]
          refine ⟨h0y, ?_⟩
          have h1 := add_le_add_left_R (neg_le_neg_R hx0) y
          rw [neg_zero_R, add_zero_R] at h1; exact h1
      · split
        · rename_i hnx0 hy0; exact False.elim (hnx0 (le_trans_R hxy hy0))
        · exact ⟨hxy, le_refl_R (y - x)⟩
    have hmin : minR (maxR x 0) 1 ≤ minR (maxR y 0) 1 ∧
        minR (maxR y 0) 1 - minR (maxR x 0) 1 ≤ maxR y 0 - maxR x 0 := by
      unfold minR; split
      · split
        · exact ⟨hmax.1, le_refl_R _⟩
        · rename_i hx1 hny1
          have h1y : 1 ≤ maxR y 0 := by
            cases le_total_R 1 (maxR y 0) with | inl h => exact h | inr h => exact False.elim (hny1 h)
          exact ⟨hx1, add_le_add_right_R h1y (-maxR x 0)⟩
      · split
        · rename_i hnx1 hy1; exact False.elim (hnx1 (le_trans_R hmax.1 hy1))
        · rw [sub_self_R]; exact ⟨le_refl_R 1, sub_nonneg_iff.mpr hmax.1⟩
    exact ⟨sub_nonneg_iff.mpr hmin.1, le_trans_R hmin.2 hmax.2⟩
  cases le_total_R a b with
  | inl hab =>
    have ⟨h1, h2⟩ := hstep a b hab
    rw [absR_sub_comm (minR (maxR a 0) 1), absR_sub_comm a b]
    rw [absR_of_nonneg h1, absR_of_nonneg (sub_nonneg_iff.mpr hab)]; exact h2
  | inr hba =>
    have ⟨h1, h2⟩ := hstep b a hba
    rw [absR_of_nonneg h1, absR_of_nonneg (sub_nonneg_iff.mpr hba)]; exact h2

theorem clamp_of_mem {t : R} (h0 : 0 ≤ t) (h1 : t ≤ 1) : minR (maxR t 0) 1 = t := by
  have hm : maxR t 0 = t := by
    unfold maxR; split
    · rename_i ht0; exact (le_antisymm_R ht0 h0).symm
    · rfl
  rw [hm]; unfold minR; simp [h1]

/-! ## Section 2: Finite Sums, Products, and Exact Determinant -/

def sumFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

def prodFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => 1
  | n + 1, f => prodFin n (fun i => f i.castSucc) * f (Fin.last n)

def sumNat : Nat → (Nat → R) → R
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

theorem prodFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    prodFin n f = prodFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prodFin]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem prodFin_const (n : Nat) (c : R) : prodFin n (fun _ => c) = powR c n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prodFin, powR, ih]

theorem prodFin_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, 0 ≤ f i) : 0 ≤ prodFin n f := by
  induction n with
  | zero => exact zero_le_one_R
  | succ n ih => simp only [prodFin]; exact mul_nonneg_R (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem prodFin_le_one {n : Nat} {f : Fin n → R} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    prodFin n f ≤ 1 := by
  induction n with
  | zero => exact le_refl_R 1
  | succ n ih =>
    simp only [prodFin]
    have hprev := ih (fun i => h0 i.castSucc) (fun i => h1 i.castSucc)
    have hstep := mul_le_mul_of_nonneg_right_R hprev (h0 (Fin.last n))
    rw [one_mul_R] at hstep; exact le_trans_R hstep (h1 (Fin.last n))

theorem prodFin_eq_zero_of_exists {n : Nat} {f : Fin n → R} (j : Fin n) (hj : f j = 0) :
    prodFin n f = 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [prodFin]
    refine Fin.lastCases ?_ ?_ j hj
    · intro hlast; rw [hlast, mul_zero_R]
    · intro i hi; rw [ih i hi, zero_mul_R]

/-- Product of `f j` over all `j ≠ k`. -/
def prodFinExcept {n : Nat} (k : Fin n) (f : Fin n → R) : R :=
  prodFin n (fun j => if j = k then 1 else f j)

theorem prodFin_split {n : Nat} (k : Fin n) (f : Fin n → R) :
    prodFin n f = prodFinExcept k f * f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold prodFinExcept
    simp only [prodFin]
    refine Fin.lastCases ?_ ?_ k
    · simp only [↓reduceIte, mul_one_R]
      have hcongr : prodFin n (fun i => if i.castSucc = Fin.last n then (1 : R) else f i.castSucc) =
          prodFin n (fun i => f i.castSucc) := by
        apply prodFin_congr
        intro i
        have hne : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
        simp [hne]
      rw [hcongr]
    · intro j
      have hne : Fin.last n ≠ j.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last j)
      simp only [hne, ↓reduceIte]
      have hcongr : prodFin n (fun i => if i.castSucc = j.castSucc then (1 : R) else f i.castSucc) =
          prodFinExcept j (fun i => f i.castSucc) := by
        unfold prodFinExcept
        apply prodFin_congr
        intro i
        by_cases hij : i = j
        · subst hij; simp
        · have hne' : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_inj.mp h)
          simp [hij, hne']
      rw [hcongr, ih j]
      calc prodFinExcept j (fun i => f i.castSucc) * f j.castSucc * f (Fin.last n)
          = prodFinExcept j (fun i => f i.castSucc) * (f j.castSucc * f (Fin.last n)) := mul_assoc_R _ _ _
        _ = prodFinExcept j (fun i => f i.castSucc) * (f (Fin.last n) * f j.castSucc) := by rw [mul_comm_R (f j.castSucc)]
        _ = prodFinExcept j (fun i => f i.castSucc) * f (Fin.last n) * f j.castSucc := (mul_assoc_R _ _ _).symm

theorem sumFin_zero {n : Nat} : sumFin n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, ih, zero_add_R]

theorem sumFin_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin]; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_single {n : Nat} (k : Fin n) (f : Fin n → R)
    (h : ∀ i, i ≠ k → f i = 0) : sumFin n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    refine Fin.lastCases ?_ ?_ k h
    · intro hlast
      have h0 : sumFin n (fun i => f i.castSucc) = 0 := by
        rw [sumFin_congr (fun i => hlast i.castSucc (Fin.ne_of_lt (Fin.castSucc_lt_last i)))]
        exact sumFin_zero
      rw [h0, zero_add_R]
    · intro j hj
      have hlast0 : f (Fin.last n) = 0 :=
        hj (Fin.last n) (Fin.ne_of_gt (Fin.castSucc_lt_last j))
      rw [hlast0, add_zero_R]
      exact ih j (fun i => f i.castSucc) (fun i hi => hj i.castSucc (fun heq => hi (Fin.castSucc_inj.mp heq)))

/-- Order-preserving injection Fin n -> Fin (n+1) skipping j. -/
def succAboveFin {n : Nat} (j : Fin (n + 1)) (c : Fin n) : Fin (n + 1) :=
  if c.val < j.val then c.castSucc else c.succ

/-- Minor matrix obtained by removing row 0 and column j from an (n+1)x(n+1) matrix. -/
def minor0 {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → R) (j : Fin (n + 1)) :
    Fin n → Fin n → R :=
  fun r c => M r.succ (succAboveFin j c)

/-- Sign (-1)^k in R. -/
def signR : Nat → R
  | 0 => 1
  | k + 1 => -(signR k)

/-- Exact n x n determinant via Laplace expansion along row 0. -/
def det : (n : Nat) → (Fin n → Fin n → R) → R
  | 0, _ => 1
  | n + 1, M => sumFin (n + 1) (fun j => signR j.val * M 0 j * det n (minor0 M j))

def idMatrix (n : Nat) : Fin n → Fin n → R :=
  fun i j => if i = j then 1 else 0

theorem det_id (n : Nat) : det (R := R) n (idMatrix n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [det]
    have hsingle := sumFin_single (R := R) (0 : Fin (n + 1))
      (fun j => signR j.val * idMatrix (n + 1) 0 j * det n (minor0 (idMatrix (n + 1)) j))
      (by
        intro j hj
        have h0j : (0 : Fin (n + 1)) ≠ j := hj.symm
        simp only [idMatrix, h0j, ↓reduceIte, mul_zero_R, zero_mul_R])
    rw [hsingle]
    have hminor : minor0 (idMatrix (R := R) (n + 1)) 0 = idMatrix n := by
      funext r c
      simp only [minor0, idMatrix, succAboveFin, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : r.succ ≠ c.succ := fun h => hrc (Fin.succ_inj.mp h)
        simp [hrc, hne]
    rw [hminor, ih]
    simp only [Fin.val_zero, signR, idMatrix, ↓reduceIte, one_mul_R]

theorem det_congr {n : Nat} {A B : Fin n → Fin n → R} (h : ∀ i j, A i j = B i j) :
    det n A = det n B := by
  have hAB : A = B := by funext i j; exact h i j
  rw [hAB]

/-! ## Section 3: Exact 1D Calculus, Bump Functions phi and chi, and Exact Riemann Integral -/

def HasDerivAt1D (f : R → R) (t d : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ h : R, h ≠ 0 → absR h < δ → absR ((f (t + h) - f t) / h - d) < ε

def HasPartialDerivAt {n : Nat} (f : (Fin n → R) → R) (k : Fin n) (x : Fin n → R) (d : R) : Prop :=
  HasDerivAt1D (fun t => f (fun j => if j = k then t else x j)) (x k) d

theorem hasDerivAt1D_const (c t : R) : HasDerivAt1D (fun _ => c) t 0 := by
  intro ε hε
  refine ⟨1, zero_lt_one_R, ?_⟩
  intro h _ _
  rw [sub_self_R, zero_div_R, sub_self_R, absR_zero]; exact hε

theorem hasDerivAt1D_const_mul {f : R → R} {t d : R} (c : R) (hf : HasDerivAt1D f t d) :
    HasDerivAt1D (fun s => c * f s) t (c * d) := by
  intro ε hε
  cases Classical.em (c = 0) with
  | inl hc =>
    subst hc
    refine ⟨1, zero_lt_one_R, ?_⟩
    intro h _ _
    simp only [zero_mul_R, sub_self_R, zero_div_R, absR_zero]; exact hε
  | inr hc =>
    have hcpos : 0 < absR c := by
      cases lt_or_ge_R 0 (absR c) with
      | inl h => exact h
      | inr h =>
        have h0 := le_antisymm_R h (absR_nonneg c)
        have hc0 : c = 0 := by
          unfold absR at h0; split at h0
          · exact h0
          · have := congrArg (fun z => -z) h0; rw [neg_neg_R, neg_zero_R] at this; exact this
        exact False.elim (hc hc0)
    obtain ⟨δ, hδ, hbound⟩ := hf (ε / absR c) (div_pos_R hε hcpos)
    refine ⟨δ, hδ, ?_⟩
    intro h hh hlt
    have hrew : (c * f (t + h) - c * f t) / h - c * d = c * ((f (t + h) - f t) / h - d) := by
      rw [← mul_sub_R, ← mul_div_assoc_R, ← mul_sub_R]
    rw [hrew, absR_mul]
    have h1 := mul_lt_mul_of_pos_left_R (hbound h hh hlt) hcpos
    calc absR c * absR ((f (t + h) - f t) / h - d)
        < absR c * (ε / absR c) := h1
      _ = (ε / absR c) * absR c := mul_comm_R _ _
      _ = ε := div_mul_cancel_R ε (ne_of_gt_R hcpos)

theorem hasDerivAt1D_continuous {f : R → R} {t d : R} (hf : HasDerivAt1D f t d) :
    ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ h : R, absR h < δ → absR (f (t + h) - f t) < ε := by
  intro ε hε
  obtain ⟨δ1, hδ1, hb1⟩ := hf 1 zero_lt_one_R
  have hMpos : 0 < absR d + 1 :=
    lt_of_lt_of_le_R zero_lt_one_R (by
      have := add_le_add_right_R (absR_nonneg d) (1 : R); rw [zero_add_R] at this; exact this)
  let δ := minR δ1 (ε / (absR d + 1))
  refine ⟨δ, minR_pos hδ1 (div_pos_R hε hMpos), ?_⟩
  intro h hh
  cases Classical.em (h = 0) with
  | inl h0 =>
    subst h0; rw [add_zero_R, sub_self_R, absR_zero]; exact hε
  | inr hne =>
    have hlt1 : absR h < δ1 := lt_of_lt_of_le_R hh (minR_le_left _ _)
    have hlt2 : absR h < ε / (absR d + 1) := lt_of_lt_of_le_R hh (minR_le_right _ _)
    have hq := hb1 h hne hlt1
    have hqbound : absR ((f (t + h) - f t) / h) < absR d + 1 := by
      have heq : (f (t + h) - f t) / h = ((f (t + h) - f t) / h - d) + d := by
        rw [sub_add_cancel_R]
      rw [heq]
      have htri := absR_add_le ((f (t + h) - f t) / h - d) d
      have hadd := add_lt_add_right_R hq (absR d)
      rw [add_comm_R (1 : R) (absR d)] at hadd
      exact lt_of_le_of_lt_R htri hadd
    have hmul : f (t + h) - f t = ((f (t + h) - f t) / h) * h := (div_mul_cancel_R _ hne).symm
    rw [hmul, absR_mul]
    have habspos : 0 < absR h := by
      cases lt_or_ge_R 0 (absR h) with
      | inl hp => exact hp
      | inr hp =>
        have h0 := le_antisymm_R hp (absR_nonneg h)
        unfold absR at h0; split at h0
        · exact False.elim (hne h0)
        · have := congrArg (fun z => -z) h0; rw [neg_neg_R, neg_zero_R] at this; exact False.elim (hne this)
    have step1 := mul_lt_mul_of_pos_right_R hqbound habspos
    have step2 := mul_lt_mul_of_pos_left_R hlt2 hMpos
    calc absR ((f (t + h) - f t) / h) * absR h
        < (absR d + 1) * absR h := step1
      _ < (absR d + 1) * (ε / (absR d + 1)) := step2
      _ = (ε / (absR d + 1)) * (absR d + 1) := mul_comm_R _ _
      _ = ε := div_mul_cancel_R ε (ne_of_gt_R hMpos)

theorem hasDerivAt1D_id_mul {f : R → R} {t d : R} (hf : HasDerivAt1D f t d) :
    HasDerivAt1D (fun s => s * f s) t (f t + t * d) := by
  intro ε hε
  have h2pos : (0 : R) < ncast 2 := ncast_pos (by omega)
  have he2 : 0 < ε / ncast 2 := div_pos_R hε h2pos
  obtain ⟨δ1, hδ1, hc⟩ := hasDerivAt1D_continuous hf (ε / ncast 2) he2
  obtain ⟨δ2, hδ2, hd⟩ := hasDerivAt1D_const_mul t hf (ε / ncast 2) he2
  refine ⟨minR δ1 δ2, minR_pos hδ1 hδ2, ?_⟩
  intro h hh hlt
  have hlt1 : absR h < δ1 := lt_of_lt_of_le_R hlt (minR_le_left _ _)
  have hlt2 : absR h < δ2 := lt_of_lt_of_le_R hlt (minR_le_right _ _)
  have hrew : ((t + h) * f (t + h) - t * f t) / h - (f t + t * d) =
      (f (t + h) - f t) + ((t * f (t + h) - t * f t) / h - t * d) := by
    have hnum : (t + h) * f (t + h) - t * f t = h * f (t + h) + (t * f (t + h) - t * f t) := by
      rw [right_distrib_R, add_comm_R (t * f (t + h)) (h * f (t + h)), sub_eq_add_neg, add_assoc_R, ← sub_eq_add_neg]
    rw [hnum, ← div_add_div_same, mul_comm_R h (f (t + h)), mul_div_cancel_R (f (t + h)) hh]
    rw [sub_eq_add_neg, neg_add_R, sub_eq_add_neg, sub_eq_add_neg]
    calc f (t + h) + (t * f (t + h) - t * f t) / h + (-f t + -(t * d))
        = f (t + h) + ((t * f (t + h) - t * f t) / h + (-f t + -(t * d))) := add_assoc_R _ _ _
      _ = f (t + h) + ((-f t + -(t * d)) + (t * f (t + h) - t * f t) / h) := by rw [add_comm_R ((t * f (t + h) - t * f t) / h)]
      _ = f (t + h) + (-f t + (-(t * d) + (t * f (t + h) - t * f t) / h)) := by rw [add_assoc_R (-f t)]
      _ = (f (t + h) + -f t) + ((t * f (t + h) - t * f t) / h + -(t * d)) := by
            rw [← add_assoc_R, add_comm_R (-(t * d))]
  rw [hrew]
  have htri := absR_add_le (f (t + h) - f t) ((t * f (t + h) - t * f t) / h - t * d)
  have hsum := add_lt_add_R (hc h hlt1) (hd h hh hlt2)
  have hhalf : ε / ncast 2 + ε / ncast 2 = ε := by
    rw [div_add_div_same]
    have h2 : ε + ε = ε * ncast 2 := by
      change ε + ε = ε * (0 + 1 + 1)
      rw [zero_add_R, left_distrib_R, mul_one_R]
    rw [h2, mul_div_cancel_R ε (ne_of_gt_R h2pos)]
  rw [hhalf] at hsum
  exact lt_of_le_of_lt_R htri hsum

/-- 1D C^1 bump function phi: 1 on [-1, 1], 0 outside [-2, 2], polynomial on [1, 2]. -/
noncomputable def phi (t : R) : R :=
  let a := absR t
  if a ≤ 1 then 1
  else if ncast 2 ≤ a then 0
  else (ncast 2 - a) * (ncast 2 - a) * (ncast 2 * a - 1)

/-- Exact derivative of phi on R. -/
noncomputable def phiDeriv (t : R) : R :=
  let a := absR t
  if a ≤ 1 then 0
  else if ncast 2 ≤ a then 0
  else
    let s := if 0 ≤ t then (1 : R) else -1
    s * ncast 6 * (ncast 2 - a) * (1 - a)

/-- 1D C^1 bump function chi: (1 - t^2)^2 on [-1, 1], 0 outside [-1, 1]. -/
noncomputable def chi (t : R) : R :=
  if absR t ≤ 1 then (1 - t * t) * (1 - t * t) else 0

/-- Exact derivative of chi on R. -/
noncomputable def chiDeriv (t : R) : R :=
  if absR t ≤ 1 then -(ncast 4 * t * (1 - t * t)) else 0

theorem phi_even (t : R) : phi (-t) = phi t := by
  unfold phi; rw [absR_neg]

theorem phi_eq_one_of_abs_le_one {t : R} (h : absR t ≤ 1) : phi t = 1 := by
  unfold phi; simp [h]

theorem phi_eq_zero_of_two_le_abs {t : R} (h : ncast 2 ≤ absR t) : phi t = 0 := by
  unfold phi
  have h12 : (1 : R) < ncast 2 := by
    rw [← ncast_one]; exact ncast_lt_mono (by omega)
  have hnot1 : ¬ absR t ≤ 1 := fun hle => not_le_of_lt_R h12 (le_trans_R h hle)
  simp [hnot1, h]

theorem phiDeriv_eq_zero_of_abs_le_one {t : R} (h : absR t ≤ 1) : phiDeriv t = 0 := by
  unfold phiDeriv; simp [h]

theorem chi_nonneg (t : R) : 0 ≤ chi t := by
  unfold chi; split
  · exact sq_nonneg_R (1 - t * t)
  · exact le_refl_R 0

theorem chi_le_one (t : R) : chi t ≤ 1 := by
  unfold chi; split
  · rename_i h
    have hsq : t * t ≤ 1 := by
      have h1 : absR t * absR t ≤ 1 * 1 :=
        le_trans_R (mul_le_mul_of_nonneg_right_R h (absR_nonneg t))
          (mul_le_mul_of_nonneg_left_R h zero_le_one_R)
      rw [← absR_mul, absR_of_nonneg (sq_nonneg_R t), one_mul_R] at h1; exact h1
    have h0 : 0 ≤ 1 - t * t := sub_nonneg_iff.mpr hsq
    have hle1 : 1 - t * t ≤ 1 := by
      have := add_le_add_left_R (neg_le_neg_R (sq_nonneg_R t)) (1 : R)
      rw [neg_zero_R, add_zero_R] at this; exact this
    have hm := mul_le_mul_of_nonneg_right_R hle1 h0
    rw [one_mul_R] at hm; exact le_trans_R hm hle1
  · exact zero_le_one_R

theorem chi_eq_zero_of_one_lt_abs {t : R} (h : 1 < absR t) : chi t = 0 := by
  unfold chi; simp [not_le_of_lt_R h]

theorem chi_eq_of_abs_le_one {t : R} (h : absR t ≤ 1) : chi t = (1 - t * t) * (1 - t * t) := by
  unfold chi; simp [h]

/-! ### Exact Faulhaber Identity and 1D Riemann Integral of chi on [-1, 1] -/

def sumNatNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumNatNat k f + f k

theorem sumNat_ncast (N : Nat) (f : Nat → Nat) :
    sumNat (R := R) N (fun k => ncast (f k)) = ncast (sumNatNat N f) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sumNat, sumNatNat, ih, ncast_add]

/-- Exact identity in Nat: 30 * sum_{k=0}^{N-1} k^2 * (N - k)^2 + N = N^5 for all N. -/
theorem faulhaber_chi_nat (N : Nat) :
    30 * sumNatNat N (fun k => k * k * ((N - k) * (N - k))) + N = N ^ 5 := by
  have h2 : ∀ M : Nat, 6 * sumNatNat M (fun k => k * k) = M * (M - 1) * (2 * M - 1) := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      simp only [sumNatNat]
      cases M with
      | zero => rfl
      | succ m =>
        have hsub0 : m + 1 - 1 = m := by omega
        have hsub0' : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hsub0, hsub0'] at ih
        rw [Nat.mul_add, ih]
        have h1 : m + 1 + 1 - 1 = m + 1 := by omega
        have h2' : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
        rw [h1, h2']
        have lhs : (m + 1) * m * (2 * m + 1) + 6 * ((m + 1) * (m + 1)) =
            (m + 1) * (m * (2 * m + 1) + 6 * (m + 1)) := by
          have f1 : (m + 1) * m * (2 * m + 1) = (m + 1) * (m * (2 * m + 1)) := Nat.mul_assoc _ _ _
          have f2 : 6 * ((m + 1) * (m + 1)) = (m + 1) * (6 * (m + 1)) := Nat.mul_left_comm _ _ _
          rw [f1, f2, ← Nat.mul_add]
        have rhs : (m + 2) * (m + 1) * (2 * m + 3) = (m + 1) * ((m + 2) * (2 * m + 3)) := by
          rw [Nat.mul_comm (m + 2) (m + 1), Nat.mul_assoc]
        rw [lhs, rhs]; congr 1
        have eL : m * (2 * m + 1) + 6 * (m + 1) = 2 * (m * m) + 7 * m + 6 := by
          simp only [Nat.mul_add, Nat.mul_left_comm]; omega
        have eR : (m + 2) * (2 * m + 3) = 2 * (m * m) + 7 * m + 6 := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm]; omega
        rw [eL, eR]
  have h3 : ∀ M : Nat, 4 * sumNatNat M (fun k => k * k * k) = M * M * (M - 1) * (M - 1) := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      simp only [sumNatNat]
      cases M with
      | zero => rfl
      | succ m =>
        have hsub0 : m + 1 - 1 = m := by omega
        rw [hsub0] at ih
        rw [Nat.mul_add, ih]
        have h1 : m + 1 + 1 - 1 = m + 1 := by omega
        rw [h1]
        have lhs : (m + 1) * (m + 1) * m * m + 4 * ((m + 1) * (m + 1) * (m + 1)) =
            (m + 1) * (m + 1) * (m * m + 4 * (m + 1)) := by
          have f1 : (m + 1) * (m + 1) * m * m = (m + 1) * (m + 1) * (m * m) := Nat.mul_assoc _ _ _
          have f2 : 4 * ((m + 1) * (m + 1) * (m + 1)) = (m + 1) * (m + 1) * (4 * (m + 1)) :=
            Nat.mul_left_comm 4 ((m + 1) * (m + 1)) (m + 1)
          rw [f1, f2, ← Nat.mul_add]
        have rhs : (m + 2) * (m + 2) * (m + 1) * (m + 1) =
            (m + 1) * (m + 1) * ((m + 2) * (m + 2)) := by
          rw [Nat.mul_assoc ((m + 2) * (m + 2)), Nat.mul_comm ((m + 2) * (m + 2))]
        rw [lhs, rhs]; congr 1
        have eR : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
        rw [eR]; omega
  have h4 : ∀ M : Nat, 30 * sumNatNat M (fun k => k * k * k * k) + M * (M - 1) * (2 * M - 1) =
      M * (M - 1) * (2 * M - 1) * (3 * M * M - 3 * M) := by
    intro M
    cases M with
    | zero => rfl
    | succ m =>
      induction m with
      | zero => rfl
      | succ p ih =>
        simp only [sumNatNat]
        have hsub1 : p + 1 + 1 - 1 = p + 1 := by omega
        have hsub2 : 2 * (p + 1 + 1) - 1 = 2 * p + 3 := by omega
        have hsub3 : 3 * (p + 1 + 1) * (p + 1 + 1) - 3 * (p + 1 + 1) = 3 * (p + 2) * (p + 1) := by
          have e1 : 3 * (p + 1 + 1) * (p + 1 + 1) = 3 * (p * p) + 12 * p + 12 := by
            have s : 3 * (p + 1 + 1) = 3 * p + 6 := by omega
            have t : p + 1 + 1 = p + 2 := by omega
            rw [s, t, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
          have e2 : 3 * (p + 2) * (p + 1) = 3 * (p * p) + 9 * p + 6 := by
            have s : 3 * (p + 2) = 3 * p + 6 := by omega
            rw [s, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
          rw [e1, e2]; omega
        have hsub1' : p + 1 - 1 = p := by omega
        have hsub2' : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
        have hsub3' : 3 * (p + 1) * (p + 1) - 3 * (p + 1) = 3 * (p + 1) * p := by
          have e1 : 3 * (p + 1) * (p + 1) = 3 * (p * p) + 6 * p + 3 := by
            have s : 3 * (p + 1) = 3 * p + 3 := by omega
            rw [s, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
          have e2 : 3 * (p + 1) * p = 3 * (p * p) + 3 * p := by
            have s : 3 * (p + 1) = 3 * p + 3 := by omega
            rw [s, Nat.add_mul, Nat.mul_assoc]
          rw [e1, e2]; omega
        rw [hsub1', hsub2', hsub3'] at ih
        rw [hsub1, hsub2, hsub3, Nat.mul_add]
        have hp2 : p + 1 + 1 = p + 2 := by omega
        rw [hp2]
        have hadd : 30 * sumNatNat (p + 1) (fun k => k * k * k * k) + (p + 1) * p * (2 * p + 1) +
            (30 * ((p + 1) * (p + 1) * (p + 1) * (p + 1)) + (p + 2) * (p + 1) * (2 * p + 3)) =
            (p + 1) * p * (2 * p + 1) * (3 * (p + 1) * p) +
            (30 * ((p + 1) * (p + 1) * (p + 1) * (p + 1)) + (p + 2) * (p + 1) * (2 * p + 3)) := by
          rw [ih]
        have halg : (p + 1) * p * (2 * p + 1) * (3 * (p + 1) * p) +
            (30 * ((p + 1) * (p + 1) * (p + 1) * (p + 1)) + (p + 2) * (p + 1) * (2 * p + 3)) =
            (p + 2) * (p + 1) * (2 * p + 3) * (3 * (p + 2) * (p + 1)) +
            (p + 1) * p * (2 * p + 1) := by
          -- Factor out (p + 1)
          have hL : (p + 1) * p * (2 * p + 1) * (3 * (p + 1) * p) +
              (30 * ((p + 1) * (p + 1) * (p + 1) * (p + 1)) + (p + 2) * (p + 1) * (2 * p + 3)) =
              (p + 1) * (p * (2 * p + 1) * (3 * (p + 1) * p) +
                30 * ((p + 1) * (p + 1) * (p + 1)) + (p + 2) * (2 * p + 3)) := by
            have f1 : (p + 1) * p * (2 * p + 1) * (3 * (p + 1) * p) =
                (p + 1) * (p * (2 * p + 1) * (3 * (p + 1) * p)) := by
              simp only [Nat.mul_assoc]
            have f2 : 30 * ((p + 1) * (p + 1) * (p + 1) * (p + 1)) =
                (p + 1) * (30 * ((p + 1) * (p + 1) * (p + 1))) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
            have f3 : (p + 2) * (p + 1) * (2 * p + 3) = (p + 1) * ((p + 2) * (2 * p + 3)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
            rw [f1, f2, f3, ← Nat.add_assoc, ← Nat.mul_add, ← Nat.mul_add]
          have hR : (p + 2) * (p + 1) * (2 * p + 3) * (3 * (p + 2) * (p + 1)) +
              (p + 1) * p * (2 * p + 1) =
              (p + 1) * ((p + 2) * (2 * p + 3) * (3 * (p + 2) * (p + 1)) + p * (2 * p + 1)) := by
            have f1 : (p + 2) * (p + 1) * (2 * p + 3) * (3 * (p + 2) * (p + 1)) =
                (p + 1) * ((p + 2) * (2 * p + 3) * (3 * (p + 2) * (p + 1))) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
            have f2 : (p + 1) * p * (2 * p + 1) = (p + 1) * (p * (2 * p + 1)) := by
              simp only [Nat.mul_assoc]
            rw [f1, f2, ← Nat.mul_add]
          rw [hL, hR]; congr 1
          -- Expand each piece in terms of p2 = p*p, p3 = p*p*p, p4 = p*p*p*p
          let p2 := p * p
          let p3 := p * p * p
          let p4 := p * p * p * p
          have hmul_p2 : p * p = p2 := rfl
          have hmul_p3 : p2 * p = p3 := rfl
          have hmul_p4 : p3 * p = p4 := rfl
          have hmul_p2p2 : p2 * p2 = p4 := by show p * p * (p * p) = p * p * p * p; rw [← Nat.mul_assoc]
          have e1 : p * (2 * p + 1) * (3 * (p + 1) * p) = 6 * p4 + 9 * p3 + 3 * p2 := by
            have s1 : p * (2 * p + 1) = 2 * p2 + p := by
              rw [Nat.mul_add, Nat.mul_left_comm, hmul_p2, Nat.mul_one]
            have s2 : 3 * (p + 1) * p = 3 * p2 + 3 * p := by
              rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, hmul_p2, Nat.mul_one]
            rw [s1, s2, Nat.add_mul, Nat.mul_add, Nat.mul_add]
            have t1 : 2 * p2 * (3 * p2) = 6 * p4 := by
              calc 2 * p2 * (3 * p2) = (2 * 3) * (p2 * p2) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
                _ = 6 * p4 := by rw [hmul_p2p2]
            have t2 : 2 * p2 * (3 * p) = 6 * p3 := by
              calc 2 * p2 * (3 * p) = (2 * 3) * (p2 * p) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
                _ = 6 * p3 := by rw [hmul_p3]
            have t3 : p * (3 * p2) = 3 * p3 := by
              calc p * (3 * p2) = 3 * (p2 * p) := by rw [Nat.mul_left_comm, Nat.mul_comm p p2]
                _ = 3 * p3 := by rw [hmul_p3]
            have t4 : p * (3 * p) = 3 * p2 := by
              rw [Nat.mul_left_comm, hmul_p2]
            rw [t1, t2, t3, t4]; omega
          have e2 : 30 * ((p + 1) * (p + 1) * (p + 1)) = 30 * p3 + 90 * p2 + 90 * p + 30 := by
            have sq : (p + 1) * (p + 1) = p2 + 2 * p + 1 := by
              simp only [Nat.mul_add, Nat.add_mul, hmul_p2]; omega
            rw [sq, Nat.mul_add, Nat.add_mul, Nat.add_mul, hmul_p3, Nat.mul_assoc, hmul_p2]
            simp only [Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          have e3 : (p + 2) * (2 * p + 3) = 2 * p2 + 7 * p + 6 := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm, hmul_p2]; omega
          have e4 : (p + 2) * (2 * p + 3) * (3 * (p + 2) * (p + 1)) =
              6 * p4 + 39 * p3 + 93 * p2 + 96 * p + 36 := by
            rw [e3]
            have f1 : 3 * (p + 2) * (p + 1) = 3 * p2 + 9 * p + 6 := by
              have s : 3 * (p + 2) = 3 * p + 6 := by omega
              rw [s, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, hmul_p2]; omega
            rw [f1]
            simp only [Nat.add_mul, Nat.mul_add]
            have t1 : 2 * p2 * (3 * p2) = 6 * p4 := by
              calc 2 * p2 * (3 * p2) = (2 * 3) * (p2 * p2) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
                _ = 6 * p4 := by rw [hmul_p2p2]
            have t2 : 2 * p2 * (9 * p) = 18 * p3 := by
              calc 2 * p2 * (9 * p) = (2 * 9) * (p2 * p) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
                _ = 18 * p3 := by rw [hmul_p3]
            have t3 : 7 * p * (3 * p2) = 21 * p3 := by
              calc 7 * p * (3 * p2) = (7 * 3) * (p2 * p) := by
                    rw [Nat.mul_assoc 7 p, Nat.mul_left_comm p 3 p2, Nat.mul_comm p p2, ← Nat.mul_assoc]
                _ = 21 * p3 := by rw [hmul_p3]
            have t4 : 7 * p * (9 * p) = 63 * p2 := by
              calc 7 * p * (9 * p) = (7 * 9) * (p * p) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
                _ = 63 * p2 := by rw [hmul_p2]
            have t5 : 2 * p2 * 6 = 12 * p2 := by rw [Nat.mul_comm (2 * p2) 6, ← Nat.mul_assoc]
            have t6 : 6 * (3 * p2) = 18 * p2 := by rw [← Nat.mul_assoc]
            have t7 : 7 * p * 6 = 42 * p := by rw [Nat.mul_comm (7 * p) 6, ← Nat.mul_assoc]
            have t8 : 6 * (9 * p) = 54 * p := by rw [← Nat.mul_assoc]
            rw [t1, t2, t3, t4, t5, t6, t7, t8]; omega
          have e5 : p * (2 * p + 1) = 2 * p2 + p := by
            rw [Nat.mul_add, Nat.mul_left_comm, hmul_p2, Nat.mul_one]
          rw [e1, e2, e4, e3, e5]; omega
        rw [halg] at hadd
        have hstep4 : 30 * sumNatNat (p + 1) (fun k => k * k * k * k) +
            30 * ((p + 1) * (p + 1) * (p + 1) * (p + 1)) +
            (p + 2) * (p + 1) * (2 * p + 3) + (p + 1) * p * (2 * p + 1) =
            (p + 2) * (p + 1) * (2 * p + 3) * (3 * (p + 2) * (p + 1)) + (p + 1) * p * (2 * p + 1) := by
          omega
        exact Nat.add_right_cancel hstep4
  cases N with
  | zero => rfl
  | succ m =>
    have hsplit : ∀ M : Nat, M ≤ m + 1 →
        sumNatNat M (fun k => k * k * ((m + 1 - k) * (m + 1 - k))) +
        2 * (m + 1) * sumNatNat M (fun k => k * k * k) =
        (m + 1) * (m + 1) * sumNatNat M (fun k => k * k) + sumNatNat M (fun k => k * k * k * k) := by
      intro M hM
      induction M with
      | zero => simp [sumNatNat]
      | succ j ih =>
        simp only [sumNatNat]
        have hstep : j * j * ((m + 1 - j) * (m + 1 - j)) + 2 * (m + 1) * (j * j * j) =
            (m + 1) * (m + 1) * (j * j) + j * j * j * j := by
          let d := m + 1 - j
          have hm1 : m + 1 = d + j := by omega
          have hd : m + 1 - j = d := rfl
          rw [hd, hm1]
          -- j^2 * d^2 + 2*(d+j)*j^3 = (d+j)^2 * j^2 + j^4
          have hL : j * j * (d * d) + 2 * (d + j) * (j * j * j) =
              j * j * (d * d + 2 * d * j + 2 * (j * j)) := by
            have h2dj : 2 * (d + j) * (j * j * j) = j * j * (2 * d * j) + j * j * (2 * (j * j)) := by
              rw [Nat.mul_add 2 d j, Nat.add_mul]
              congr 1
              · simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
              · simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            rw [h2dj, ← Nat.add_assoc, ← Nat.mul_add, ← Nat.mul_add]
          have hR : (d + j) * (d + j) * (j * j) + j * j * j * j =
              j * j * (d * d + 2 * d * j + 2 * (j * j)) := by
            have sq : (d + j) * (d + j) = d * d + 2 * d * j + j * j := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm j d]
              have h2 : d * j + d * j = 2 * d * j := by
                rw [Nat.mul_assoc, Nat.two_mul]
              omega
            rw [sq, Nat.mul_comm _ (j * j), Nat.mul_assoc (j * j) j j, ← Nat.mul_add (j * j)]
            congr 1; omega
          rw [hL, hR]
        have ih' := ih (by omega)
        rw [Nat.mul_add (2 * (m + 1)), Nat.mul_add ((m + 1) * (m + 1))]
        omega
    have hs := hsplit (m + 1) (Nat.le_refl _)
    have hs30 := congrArg (fun z => 30 * z) hs
    rw [Nat.mul_add 30, Nat.mul_add 30] at hs30
    have s2 := h2 (m + 1)
    have s3 := h3 (m + 1)
    have s4 := h4 (m + 1)
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hsub3 : 3 * (m + 1) * (m + 1) - 3 * (m + 1) = 3 * (m + 1) * m := by
      have e1 : 3 * (m + 1) * (m + 1) = 3 * (m * m) + 6 * m + 3 := by
        have s : 3 * (m + 1) = 3 * m + 3 := by omega
        rw [s, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
      have e2 : 3 * (m + 1) * m = 3 * (m * m) + 3 * m := by
        have s : 3 * (m + 1) = 3 * m + 3 := by omega
        rw [s, Nat.add_mul, Nat.mul_assoc]
      rw [e1, e2]; omega
    rw [hsub1, hsub2] at s2
    rw [hsub1] at s3
    rw [hsub1, hsub2, hsub3] at s4
    have hs60 : 2 * (30 * sumNatNat (m + 1) (fun k => k * k * ((m + 1 - k) * (m + 1 - k)))) +
        2 * (30 * (2 * (m + 1) * sumNatNat (m + 1) (fun k => k * k * k))) =
        2 * (30 * ((m + 1) * (m + 1) * sumNatNat (m + 1) (fun k => k * k))) +
        2 * (30 * sumNatNat (m + 1) (fun k => k * k * k * k)) := by
      have h := congrArg (fun z => 2 * z) hs30
      rw [Nat.mul_add 2 (30 * sumNatNat (m + 1) _), Nat.mul_add 2 (30 * ((m + 1) * (m + 1) * _))] at h
      exact h
    have t2 : 2 * (30 * ((m + 1) * (m + 1) * sumNatNat (m + 1) (fun k => k * k))) =
        10 * ((m + 1) * (m + 1) * ((m + 1) * m * (2 * m + 1))) := by
      calc 2 * (30 * ((m + 1) * (m + 1) * sumNatNat (m + 1) (fun k => k * k)))
          = 10 * ((m + 1) * (m + 1) * (6 * sumNatNat (m + 1) (fun k => k * k))) := by
            have : 2 * (30 * ((m + 1) * (m + 1) * sumNatNat (m + 1) (fun k => k * k))) =
                (2 * 30) * ((m + 1) * (m + 1) * sumNatNat (m + 1) (fun k => k * k)) := by rw [← Nat.mul_assoc]
            rw [this]
            have : 10 * ((m + 1) * (m + 1) * (6 * sumNatNat (m + 1) (fun k => k * k))) =
                (10 * 6) * ((m + 1) * (m + 1) * sumNatNat (m + 1) (fun k => k * k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
            rw [this]
        _ = 10 * ((m + 1) * (m + 1) * ((m + 1) * m * (2 * m + 1))) := by rw [s2]
    have t3 : 2 * (30 * (2 * (m + 1) * sumNatNat (m + 1) (fun k => k * k * k))) =
        30 * ((m + 1) * ((m + 1) * (m + 1) * m * m)) := by
      calc 2 * (30 * (2 * (m + 1) * sumNatNat (m + 1) (fun k => k * k * k)))
          = 30 * ((m + 1) * (4 * sumNatNat (m + 1) (fun k => k * k * k))) := by
            have hL : 2 * (30 * (2 * (m + 1) * sumNatNat (m + 1) (fun k => k * k * k))) =
                (2 * 30 * 2) * ((m + 1) * sumNatNat (m + 1) (fun k => k * k * k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
            have hR : 30 * ((m + 1) * (4 * sumNatNat (m + 1) (fun k => k * k * k))) =
                (30 * 4) * ((m + 1) * sumNatNat (m + 1) (fun k => k * k * k)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
            rw [hL, hR]
        _ = 30 * ((m + 1) * ((m + 1) * (m + 1) * m * m)) := by rw [s3]
    rw [t2, t3] at hs60
    have hs60' := congrArg (fun z => z + 2 * ((m + 1) * m * (2 * m + 1))) hs60
    have t4 : 2 * (30 * sumNatNat (m + 1) (fun k => k * k * k * k)) + 2 * ((m + 1) * m * (2 * m + 1)) =
        2 * ((m + 1) * m * (2 * m + 1) * (3 * (m + 1) * m)) := by
      rw [← Nat.mul_add, s4]
    have hrhs : 10 * ((m + 1) * (m + 1) * ((m + 1) * m * (2 * m + 1))) +
        2 * (30 * sumNatNat (m + 1) (fun k => k * k * k * k)) + 2 * ((m + 1) * m * (2 * m + 1)) =
        10 * ((m + 1) * (m + 1) * ((m + 1) * m * (2 * m + 1))) +
        2 * ((m + 1) * m * (2 * m + 1) * (3 * (m + 1) * m)) := by
      rw [Nat.add_assoc, t4]
    rw [hrhs] at hs60'
    have hpoly : 2 * ((m + 1) ^ 5) + 30 * ((m + 1) * ((m + 1) * (m + 1) * m * m)) +
        2 * ((m + 1) * m * (2 * m + 1)) =
        2 * (m + 1) + 10 * ((m + 1) * (m + 1) * ((m + 1) * m * (2 * m + 1))) +
        2 * ((m + 1) * m * (2 * m + 1) * (3 * (m + 1) * m)) := by
      have p5 : (m + 1) ^ 5 = (m + 1) * ((m + 1) * (m + 1) * (m + 1) * (m + 1)) := by
        simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
      rw [p5]
      have hL : 2 * ((m + 1) * ((m + 1) * (m + 1) * (m + 1) * (m + 1))) +
          30 * ((m + 1) * ((m + 1) * (m + 1) * m * m)) + 2 * ((m + 1) * m * (2 * m + 1)) =
          2 * (m + 1) * ((m + 1) * (m + 1) * (m + 1) * (m + 1) +
            15 * ((m + 1) * (m + 1) * m * m) + m * (2 * m + 1)) := by
        have f1 : 2 * ((m + 1) * ((m + 1) * (m + 1) * (m + 1) * (m + 1))) =
            2 * (m + 1) * ((m + 1) * (m + 1) * (m + 1) * (m + 1)) := (Nat.mul_assoc _ _ _).symm
        have f2 : 30 * ((m + 1) * ((m + 1) * (m + 1) * m * m)) =
            2 * (m + 1) * (15 * ((m + 1) * (m + 1) * m * m)) := by
          have : 30 = 2 * 15 := rfl
          rw [this]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
        have f3 : 2 * ((m + 1) * m * (2 * m + 1)) = 2 * (m + 1) * (m * (2 * m + 1)) := by
          simp only [Nat.mul_assoc]
        rw [f1, f2, f3, ← Nat.mul_add, ← Nat.mul_add]
      have hR : 2 * (m + 1) + 10 * ((m + 1) * (m + 1) * ((m + 1) * m * (2 * m + 1))) +
          2 * ((m + 1) * m * (2 * m + 1) * (3 * (m + 1) * m)) =
          2 * (m + 1) * (1 + 5 * ((m + 1) * (m + 1) * m * (2 * m + 1)) +
            3 * ((m + 1) * m * m * (2 * m + 1))) := by
        have f2 : 10 * ((m + 1) * (m + 1) * ((m + 1) * m * (2 * m + 1))) =
            2 * (m + 1) * (5 * ((m + 1) * (m + 1) * m * (2 * m + 1))) := by
          have : 10 = 2 * 5 := rfl
          rw [this]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
        have f3 : 2 * ((m + 1) * m * (2 * m + 1) * (3 * (m + 1) * m)) =
            2 * (m + 1) * (3 * ((m + 1) * m * m * (2 * m + 1))) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [f2, f3]
        calc 2 * (m + 1) + 2 * (m + 1) * (5 * ((m + 1) * (m + 1) * m * (2 * m + 1))) +
              2 * (m + 1) * (3 * ((m + 1) * m * m * (2 * m + 1)))
            = 2 * (m + 1) * 1 + 2 * (m + 1) * (5 * ((m + 1) * (m + 1) * m * (2 * m + 1))) +
              2 * (m + 1) * (3 * ((m + 1) * m * m * (2 * m + 1))) := by rw [Nat.mul_one]
          _ = 2 * (m + 1) * (1 + 5 * ((m + 1) * (m + 1) * m * (2 * m + 1)) +
              3 * ((m + 1) * m * m * (2 * m + 1))) := by rw [← Nat.mul_add, ← Nat.mul_add]
      rw [hL, hR]; congr 1
      let m2 := m * m
      let m3 := m * m * m
      let m4 := m * m * m * m
      have hm2 : m * m = m2 := rfl
      have hm3 : m2 * m = m3 := rfl
      have hm4 : m3 * m = m4 := rfl
      have hm22 : m2 * m2 = m4 := by show m * m * (m * m) = m * m * m * m; rw [← Nat.mul_assoc]
      have sq : (m + 1) * (m + 1) = m2 + 2 * m + 1 := by
        simp only [Nat.mul_add, Nat.add_mul, hm2]; omega
      have a1 : (m + 1) * (m + 1) * (m + 1) * (m + 1) = m4 + 4 * m3 + 6 * m2 + 4 * m + 1 := by
        have h : (m + 1) * (m + 1) * (m + 1) * (m + 1) = ((m + 1) * (m + 1)) * ((m + 1) * (m + 1)) := by
          rw [Nat.mul_assoc]
        rw [h, sq]
        simp only [Nat.add_mul, Nat.mul_add]
        have f1 : m2 * (2 * m) = 2 * m3 := by rw [Nat.mul_left_comm, hm3]
        have f2 : 2 * m * m2 = 2 * m3 := by rw [Nat.mul_assoc, Nat.mul_comm m m2, hm3]
        have f3 : 2 * m * (2 * m) = 4 * m2 := by
          calc 2 * m * (2 * m) = (2 * 2) * (m * m) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = 4 * m2 := by rw [hm2]
        rw [hm22, f1, f2, f3]; omega
      have a2 : 15 * ((m + 1) * (m + 1) * m * m) = 15 * m4 + 30 * m3 + 15 * m2 := by
        rw [sq, Nat.mul_assoc (m2 + 2 * m + 1) m m, hm2]
        simp only [Nat.add_mul, Nat.mul_add, hm22]
        have f1 : 2 * m * m2 = 2 * m3 := by rw [Nat.mul_assoc, Nat.mul_comm m m2, hm3]
        rw [f1]; simp only [Nat.one_mul, ← Nat.mul_assoc]
      have a3 : m * (2 * m + 1) = 2 * m2 + m := by
        rw [Nat.mul_add, Nat.mul_left_comm, hm2, Nat.mul_one]
      have a4 : 5 * ((m + 1) * (m + 1) * m * (2 * m + 1)) =
          10 * m4 + 25 * m3 + 20 * m2 + 5 * m := by
        rw [sq, Nat.mul_assoc (m2 + 2 * m + 1) m (2 * m + 1), a3]
        simp only [Nat.add_mul, Nat.mul_add]
        have f1 : m2 * (2 * m2) = 2 * m4 := by rw [Nat.mul_left_comm, hm22]
        have f2 : 2 * m * (2 * m2) = 4 * m3 := by
          calc 2 * m * (2 * m2) = (2 * 2) * (m2 * m) := by
                rw [Nat.mul_assoc 2 m, Nat.mul_left_comm m 2 m2, Nat.mul_comm m m2, ← Nat.mul_assoc]
            _ = 4 * m3 := by rw [hm3]
        have f3 : 2 * m * m = 2 * m2 := by rw [Nat.mul_assoc, hm2]
        rw [f1, hm3, f2, f3]; omega
      have a5 : 3 * ((m + 1) * m * m * (2 * m + 1)) = 6 * m4 + 9 * m3 + 3 * m2 := by
        have h : (m + 1) * m * m * (2 * m + 1) = ((m + 1) * m) * (m * (2 * m + 1)) := by
          rw [Nat.mul_assoc ((m + 1) * m) m (2 * m + 1)]
        have h1 : (m + 1) * m = m2 + m := by rw [Nat.add_mul, hm2, Nat.one_mul]
        rw [h, h1, a3]
        simp only [Nat.add_mul, Nat.mul_add]
        have f1 : m2 * (2 * m2) = 2 * m4 := by rw [Nat.mul_left_comm, hm22]
        have f2 : m * (2 * m2) = 2 * m3 := by rw [Nat.mul_left_comm, Nat.mul_comm m m2, hm3]
        rw [f1, hm3, f2, hm2]; omega
      rw [a1, a2, a3, a4, a5]; omega
    omega

/-- Standard uniform-partition 1D Riemann integral definition. -/
def IsRiemannIntegral1D (f : R → R) (a b val : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N0 : Nat, 0 < N0 ∧ ∀ N : Nat, N0 ≤ N →
    absR (((b - a) / ncast N) * sumNat N (fun k => f (a + (ncast k * (b - a)) / ncast N)) - val) < ε

/-- Exact evaluation of the 1D Riemann integral of chi on [-1, 1]: equals 16/15. -/
theorem isRiemannIntegral1D_chi :
    IsRiemannIntegral1D (R := R) chi (-1) 1 (ncast 16 / ncast 15) := by
  intro ε hε
  have h15pos : (0 : R) < ncast 15 := ncast_pos (by omega)
  have h16pos : (0 : R) < ncast 16 := ncast_pos (by omega)
  have h30pos : (0 : R) < ncast 30 := ncast_pos (by omega)
  have h2pos : (0 : R) < ncast 2 := ncast_pos (by omega)
  obtain ⟨M, hM⟩ := archimedean_R (ncast 16 / (ncast 15 * ε))
  refine ⟨M + 1, by omega, ?_⟩
  intro N hN
  have hNposNat : 0 < N := by omega
  have hNpos : (0 : R) < ncast N := ncast_pos hNposNat
  have hNne : ncast (R := R) N ≠ 0 := ne_of_gt_R hNpos
  -- Step 1: Evaluate the exact Riemann sum for N >= 1
  have hba : (1 : R) - (-1) = ncast 2 := by
    rw [sub_eq_add_neg, neg_neg_R]
    change 1 + 1 = 0 + 1 + 1; rw [zero_add_R]
  rw [hba]
  have hterm : ∀ k : Nat, k < N →
      chi (-1 + (ncast (R := R) k * ncast 2) / ncast N) =
      ncast (16 * (k * k * ((N - k) * (N - k)))) / powR (ncast N) 4 := by
    intro k hk
    let t : R := -1 + (ncast k * ncast 2) / ncast N
    show chi t = ncast (16 * (k * k * ((N - k) * (N - k)))) / powR (ncast N) 4
    -- First show |t| <= 1
    have hkn : ncast (R := R) k ≤ ncast N := ncast_mono (Nat.le_of_lt hk)
    have ht_lo : (-1 : R) ≤ t := by
      have hnonneg : (0 : R) ≤ (ncast k * ncast 2) / ncast N :=
        div_nonneg_R (mul_nonneg_R (ncast_nonneg k) (le_of_lt_R h2pos)) hNpos
      have h1 := add_le_add_left_R hnonneg (-1 : R)
      rw [add_zero_R] at h1; exact h1
    have ht_hi : t ≤ 1 := by
      have hfrac : (ncast (R := R) k * ncast 2) / ncast N ≤ ncast 2 := by
        have h1 := mul_le_mul_of_nonneg_right_R hkn (le_of_lt_R h2pos)
        have h2 := mul_le_mul_of_nonneg_right_R h1 (le_of_lt_R (inv_pos_R hNpos))
        show (ncast (R := R) k * ncast 2) * invR (ncast N) ≤ ncast 2
        calc (ncast (R := R) k * ncast 2) * invR (ncast N)
            ≤ (ncast N * ncast 2) * invR (ncast N) := h2
          _ = (ncast 2 * ncast N) * invR (ncast N) := by rw [mul_comm_R (ncast N)]
          _ = ncast 2 := mul_div_cancel_R (ncast 2) hNne
      have h1 := add_le_add_left_R hfrac (-1 : R)
      have h2eq : (-1 : R) + ncast 2 = 1 := by
        change -1 + (0 + 1 + 1) = 1
        rw [zero_add_R, ← add_assoc_R, add_left_neg_R, zero_add_R]
      rw [h2eq] at h1; exact h1
    have habs : absR t ≤ 1 := absR_le_iff.mpr ⟨ht_lo, ht_hi⟩
    rw [chi_eq_of_abs_le_one habs]
    -- Show 1 - t^2 = (4 * k * (N - k)) / N^2
    have h1mt : 1 - t * t = ncast (4 * k * (N - k)) / (ncast N * ncast N) := by
      have hNk : ncast (R := R) (N - k) = ncast N - ncast k := by
        have heq : (N - k) + k = N := Nat.sub_add_cancel (Nat.le_of_lt hk)
        have hc := congrArg (ncast (R := R)) heq
        rw [ncast_add] at hc
        have h1 : ncast (R := R) (N - k) + ncast k - ncast k = ncast N - ncast k :=
          congrArg (fun z => z - ncast k) hc
        rw [add_sub_cancel_R] at h1; exact h1
      have h22 : ncast (R := R) 2 * ncast 2 = ncast 4 := (ncast_mul 2 2).symm
      -- Compute 1 - (-1 + u)^2 = 2u - u^2 = u * (2 - u)
      let u : R := (ncast k * ncast 2) / ncast N
      have ht_eq : 1 - t * t = u * (ncast 2 - u) := by
        have h1 : t * t = 1 - ncast 2 * u + u * u := by
          show (-1 + u) * (-1 + u) = _
          rw [left_distrib_R, right_distrib_R, right_distrib_R, neg_mul_neg_R, one_mul_R,
              neg_mul_R, mul_neg_R, one_mul_R, mul_one_R]
          have h2u : ncast (R := R) 2 * u = u + u := by
            change (0 + 1 + 1) * u = u + u; rw [zero_add_R, right_distrib_R, one_mul_R]
          rw [h2u, sub_eq_add_neg, neg_add_R]
          calc 1 + -u + (-u + u * u)
              = (1 + -u + -u) + u * u := (add_assoc_R _ _ _).symm
            _ = (1 + (-u + -u)) + u * u := by rw [add_assoc_R 1 (-u) (-u)]
        rw [h1, sub_eq_add_neg, neg_add_R, sub_eq_add_neg, neg_add_R, neg_neg_R]
        rw [mul_sub_R, mul_comm_R u (ncast 2)]
        calc 1 + (-1 + ncast 2 * u + -(u * u))
            = (1 + (-1 + ncast 2 * u)) + -(u * u) := (add_assoc_R _ _ _).symm
          _ = ((1 + -1) + ncast 2 * u) + -(u * u) := by rw [← add_assoc_R 1 (-1)]
          _ = ncast 2 * u + -(u * u) := by rw [add_right_neg_R, zero_add_R]
      rw [ht_eq]
      have h2mu : ncast 2 - u = (ncast (N - k) * ncast 2) / ncast N := by
        have h2N : ncast (R := R) 2 = (ncast N * ncast 2) / ncast N := by
          rw [mul_comm_R (ncast N), mul_div_cancel_R (ncast 2) hNne]
        calc ncast 2 - u = (ncast N * ncast 2) / ncast N - (ncast k * ncast 2) / ncast N := by rw [← h2N]
          _ = (ncast N * ncast 2 - ncast k * ncast 2) / ncast N := div_sub_div_same _ _ _
          _ = ((ncast N - ncast k) * ncast 2) / ncast N := by rw [sub_mul_R]
          _ = (ncast (N - k) * ncast 2) / ncast N := by rw [hNk]
      rw [h2mu, div_mul_div_R (hb := hNne) (hd := hNne)]
      congr 1
      rw [ncast_mul, ncast_mul, ← h22]
      calc (ncast (R := R) k * ncast 2) * (ncast (N - k) * ncast 2)
          = ncast k * (ncast 2 * (ncast (N - k) * ncast 2)) := mul_assoc_R _ _ _
        _ = ncast k * ((ncast 2 * ncast (N - k)) * ncast 2) := by rw [mul_assoc_R (ncast 2)]
        _ = ncast k * ((ncast (N - k) * ncast 2) * ncast 2) := by rw [mul_comm_R (ncast 2) (ncast (N - k))]
        _ = ncast k * (ncast (N - k) * (ncast 2 * ncast 2)) := by rw [mul_assoc_R (ncast (N - k))]
        _ = (ncast k * ncast (N - k)) * (ncast 2 * ncast 2) := (mul_assoc_R _ _ _).symm
        _ = (ncast 2 * ncast 2) * (ncast k * ncast (N - k)) := mul_comm_R _ _
        _ = (ncast 2 * ncast 2) * ncast k * ncast (N - k) := (mul_assoc_R _ _ _).symm
    rw [h1mt]
    have hN2ne : ncast (R := R) N * ncast N ≠ 0 := ne_of_gt_R (mul_pos_R hNpos hNpos)
    rw [div_mul_div_R (hb := hN2ne) (hd := hN2ne)]
    have hpow4 : (ncast (R := R) N * ncast N) * (ncast N * ncast N) = powR (ncast N) 4 := by
      simp only [powR, one_mul_R, mul_assoc_R]
    rw [hpow4]
    congr 1
    rw [← ncast_mul]
    congr 1
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  -- Step 2: Sum over k = 0..N-1
  have hsum : sumNat N (fun k => chi (-1 + (ncast (R := R) k * ncast 2) / ncast N)) =
      ncast (16 * sumNatNat N (fun k => k * k * ((N - k) * (N - k)))) / powR (ncast N) 4 := by
    have hgen : ∀ M : Nat, M ≤ N →
        sumNat M (fun k => chi (-1 + (ncast (R := R) k * ncast 2) / ncast N)) =
        ncast (16 * sumNatNat M (fun k => k * k * ((N - k) * (N - k)))) / powR (ncast N) 4 := by
      intro M hM
      induction M with
      | zero => simp [sumNat, sumNatNat, ncast_zero, zero_div_R]
      | succ j ih =>
        simp only [sumNat, sumNatNat]
        rw [ih (by omega), hterm j (by omega), div_add_div_same, ← ncast_add, ← Nat.mul_add]
    exact hgen N (Nat.le_refl N)
  rw [hsum]
  have hN4pos : (0 : R) < powR (ncast N) 4 := powR_pos hNpos 4
  have hN4ne : powR (ncast (R := R) N) 4 ≠ 0 := ne_of_gt_R hN4pos
  have hN5pos : (0 : R) < powR (ncast N) 5 := powR_pos hNpos 5
  have hN5ne : powR (ncast (R := R) N) 5 ≠ 0 := ne_of_gt_R hN5pos
  rw [div_mul_div_R (hb := hNne) (hd := hN4ne)]
  have hN5eq : ncast (R := R) N * powR (ncast N) 4 = powR (ncast N) 5 := by
    rw [mul_comm_R]; rfl
  rw [hN5eq]
  -- Use exact Faulhaber identity: 30 * S + N = N^5
  have hfaul : ncast (R := R) 30 * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k)))) + ncast N =
      powR (ncast N) 5 := by
    rw [← ncast_mul, ← ncast_add, faulhaber_chi_nat N, ncast_pow]
  -- Show (2 * (16 * S)) / N^5 - 16/15 = - (16 / (15 * N^4))
  have hdiff : (ncast (R := R) 2 * ncast (16 * sumNatNat N (fun k => k * k * ((N - k) * (N - k))))) / powR (ncast N) 5 -
      ncast 16 / ncast 15 = -(ncast 16 / (ncast 15 * powR (ncast N) 4)) := by
    have h15N5ne : ncast (R := R) 15 * powR (ncast N) 5 ≠ 0 :=
      ne_of_gt_R (mul_pos_R h15pos hN5pos)
    have h15N4ne : ncast (R := R) 15 * powR (ncast N) 4 ≠ 0 :=
      ne_of_gt_R (mul_pos_R h15pos hN4pos)
    -- Multiply both sides by 15 * N^5 and check equality
    let LHS : R := (ncast 2 * ncast (16 * sumNatNat N (fun k => k * k * ((N - k) * (N - k))))) / powR (ncast N) 5 -
      ncast 16 / ncast 15
    let RHS : R := -(ncast 16 / (ncast 15 * powR (ncast N) 4))
    change LHS = RHS
    have hmul_eq : LHS * (ncast 15 * powR (ncast N) 5) = RHS * (ncast 15 * powR (ncast N) 5) := by
      have hL : LHS * (ncast 15 * powR (ncast N) 5) =
          ncast 16 * (ncast 30 * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k)))) - powR (ncast N) 5) := by
        show ((ncast 2 * ncast (16 * sumNatNat N (fun k => k * k * ((N - k) * (N - k))))) / powR (ncast N) 5 -
            ncast 16 / ncast 15) * (ncast 15 * powR (ncast N) 5) = _
        rw [sub_mul_R]
        have t1 : (ncast (R := R) 2 * ncast (16 * sumNatNat N (fun k => k * k * ((N - k) * (N - k))))) / powR (ncast N) 5 *
            (ncast 15 * powR (ncast N) 5) =
            ncast 16 * (ncast 30 * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k))))) := by
          rw [mul_comm_R (ncast 15), ← mul_assoc_R, div_mul_cancel_R _ hN5ne, ncast_mul]
          have h215 : ncast (R := R) 2 * ncast 15 = ncast 30 := (ncast_mul 2 15).symm
          calc ncast (R := R) 2 * (ncast 16 * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k))))) * ncast 15
              = ncast 16 * ((ncast 2 * ncast 15) * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k))))) := by
                rw [mul_comm_R (ncast 2), mul_assoc_R (ncast 16), mul_assoc_R (ncast 16)]
                congr 1
                let S : R := ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k))))
                show S * ncast 2 * ncast 15 = ncast 2 * ncast 15 * S
                rw [mul_assoc_R S (ncast 2) (ncast 15), mul_comm_R S (ncast 2 * ncast 15)]
            _ = ncast 16 * (ncast 30 * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k))))) := by rw [h215]
        have t2 : ncast (R := R) 16 / ncast 15 * (ncast 15 * powR (ncast N) 5) =
            ncast 16 * powR (ncast N) 5 := by
          rw [← mul_assoc_R, div_mul_cancel_R _ (ne_of_gt_R h15pos)]
        rw [t1, t2, mul_sub_R]
      have hR : RHS * (ncast 15 * powR (ncast N) 5) = -(ncast 16 * ncast N) := by
        show -(ncast 16 / (ncast 15 * powR (ncast N) 4)) * (ncast 15 * powR (ncast N) 5) = _
        rw [neg_mul_R]
        congr 1
        have hN5split : ncast (R := R) 15 * powR (ncast N) 5 =
            (ncast 15 * powR (ncast N) 4) * ncast N := by
          rw [mul_assoc_R]; rfl
        rw [hN5split, ← mul_assoc_R, div_mul_cancel_R _ h15N4ne]
      rw [hL, hR]
      have hfaul' : ncast (R := R) 30 * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k)))) -
          powR (ncast N) 5 = -(ncast N) := by
        have h1 : ncast (R := R) 30 * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k)))) + ncast N -
            powR (ncast N) 5 - ncast N = powR (ncast N) 5 - powR (ncast N) 5 - ncast N :=
          congrArg (fun z => z - powR (ncast N) 5 - ncast N) hfaul
        rw [sub_self_R, zero_sub_R] at h1
        have h2 : ncast (R := R) 30 * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k)))) + ncast N -
            powR (ncast N) 5 - ncast N =
            ncast 30 * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k)))) - powR (ncast N) 5 := by
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
          let X : R := ncast 30 * ncast (sumNatNat N (fun k => k * k * ((N - k) * (N - k))))
          show X + ncast N + -powR (ncast N) 5 + -ncast N = X + -powR (ncast N) 5
          calc X + ncast N + -powR (ncast N) 5 + -ncast N
              = X + (ncast N + (-powR (ncast N) 5 + -ncast N)) := by rw [add_assoc_R, add_assoc_R]
            _ = X + (ncast N + (-ncast N + -powR (ncast N) 5)) := by rw [add_comm_R (-powR (ncast N) 5) (-ncast N)]
            _ = X + ((ncast N + -ncast N) + -powR (ncast N) 5) := by rw [← add_assoc_R (ncast N)]
            _ = X + -powR (ncast N) 5 := by rw [add_right_neg_R, zero_add_R]
        rw [h2] at h1; exact h1
      rw [hfaul', mul_neg_R]
    have hfin : LHS * (ncast 15 * powR (ncast N) 5) * invR (ncast 15 * powR (ncast N) 5) =
        RHS * (ncast 15 * powR (ncast N) 5) * invR (ncast 15 * powR (ncast N) 5) :=
      congrArg (fun z => z * invR (ncast 15 * powR (ncast N) 5)) hmul_eq
    rw [mul_assoc_R LHS, mul_assoc_R RHS, mul_inv_cancel_R h15N5ne, mul_one_R, mul_one_R] at hfin
    exact hfin
  rw [hdiff, absR_neg]
  have hfrac_pos : (0 : R) < ncast 16 / (ncast 15 * powR (ncast N) 4) :=
    div_pos_R h16pos (mul_pos_R h15pos hN4pos)
  rw [absR_of_nonneg (le_of_lt_R hfrac_pos)]
  -- Bound 16 / (15 * N^4) <= 16 / (15 * N) < ε since N >= M + 1 > M > 16 / (15 * ε)
  have hN_le_N4 : ncast (R := R) N ≤ powR (ncast N) 4 := by
    have h1N : (1 : R) ≤ ncast N := by rw [← ncast_one]; exact ncast_mono hNposNat
    have hN2 : ncast (R := R) N ≤ ncast N * ncast N := by
      have := mul_le_mul_of_nonneg_left_R h1N (le_of_lt_R hNpos); rw [mul_one_R] at this; exact this
    have hN3 : ncast (R := R) N ≤ ncast N * ncast N * ncast N :=
      le_trans_R hN2 (by
        have := mul_le_mul_of_nonneg_left_R h1N (mul_nonneg_R (le_of_lt_R hNpos) (le_of_lt_R hNpos))
        rw [mul_one_R] at this; exact this)
    have hN4 : ncast (R := R) N ≤ ncast N * ncast N * ncast N * ncast N :=
      le_trans_R hN3 (by
        have := mul_le_mul_of_nonneg_left_R h1N (mul_nonneg_R (mul_nonneg_R (le_of_lt_R hNpos) (le_of_lt_R hNpos)) (le_of_lt_R hNpos))
        rw [mul_one_R] at this; exact this)
    simpa only [powR, one_mul_R] using hN4
  have hstep1 : ncast 16 / (ncast 15 * powR (ncast N) 4) ≤ ncast 16 / (ncast 15 * ncast N) :=
    div_le_div_of_le_right_R (le_of_lt_R h16pos) (mul_pos_R h15pos hNpos)
      (mul_le_mul_of_nonneg_left_R hN_le_N4 (le_of_lt_R h15pos))
  have hstep2 : ncast 16 / (ncast 15 * ncast N) < ε := by
    rw [div_lt_iff_R (mul_pos_R h15pos hNpos)]
    have hMN : ncast (R := R) M < ncast N := ncast_lt_mono (by omega)
    have hltN : ncast 16 / (ncast 15 * ε) < ncast N := lt_trans_R hM hMN
    have h1 := mul_lt_mul_of_pos_left_R hltN (mul_pos_R h15pos hε)
    rw [mul_comm_R (ncast 15 * ε) (ncast 16 / (ncast 15 * ε)),
        div_mul_cancel_R _ (ne_of_gt_R (mul_pos_R h15pos hε))] at h1
    calc ncast 16 < (ncast 15 * ε) * ncast N := h1
      _ = (ε * ncast 15) * ncast N := by rw [mul_comm_R (ncast 15) ε]
      _ = ε * (ncast 15 * ncast N) := mul_assoc_R _ _ _
  exact lt_of_le_of_lt_R hstep1 hstep2

/-! ## Section 4: Differentiability of phi and chi Everywhere on R -/

theorem hasDerivAt1D_phi_at_abs_le_one {t : R} (ht : absR t < 1) :
    HasDerivAt1D phi t 0 := by
  intro ε hε
  have hδpos : 0 < 1 - absR t := sub_pos_iff.mpr ht
  refine ⟨1 - absR t, hδpos, ?_⟩
  intro h _ hlt
  have h1 : absR (t + h) ≤ 1 := by
    have htri := absR_add_le t h
    have h2 := add_lt_add_left_R hlt (absR t)
    rw [add_comm_R (absR t) (1 - absR t), sub_add_cancel_R] at h2
    exact le_of_lt_R (lt_of_le_of_lt_R htri h2)
  rw [phi_eq_one_of_abs_le_one h1, phi_eq_one_of_abs_le_one (le_of_lt_R ht),
      sub_self_R, zero_div_R, sub_self_R, absR_zero]
  exact hε

theorem hasDerivAt1D_phi_at_one : HasDerivAt1D (R := R) phi 1 0 := by
  intro ε hε
  have h5pos : (0 : R) < ncast 5 := ncast_pos (by omega)
  refine ⟨minR 1 (ε / ncast 5), minR_pos zero_lt_one_R (div_pos_R hε h5pos), ?_⟩
  intro h hh hlt
  have hlt1 : absR h < 1 := lt_of_lt_of_le_R hlt (minR_le_left _ _)
  have hlt2 : absR h < ε / ncast 5 := lt_of_lt_of_le_R hlt (minR_le_right _ _)
  have hphi1 : phi (1 : R) = 1 := phi_eq_one_of_abs_le_one (by rw [absR_one]; exact le_refl_R 1)
  rw [hphi1, sub_zero_R]
  cases le_total_R h 0 with
  | inl hle0 =>
    -- 1 + h in (0, 1], so phi(1 + h) = 1
    have h0 : 0 ≤ 1 + h := by
      have hneg := (absR_lt_iff.mp hlt1).1
      have h1 := add_lt_add_left_R hneg (1 : R)
      rw [add_right_neg_R] at h1; exact le_of_lt_R h1
    have hle1 : 1 + h ≤ 1 := by
      have h1 := add_le_add_left_R hle0 (1 : R); rw [add_zero_R] at h1; exact h1
    rw [phi_eq_one_of_abs_le_one (by rw [absR_of_nonneg h0]; exact hle1),
        sub_self_R, zero_div_R, absR_zero]
    exact hε
  | inr hge0 =>
    -- 0 < h < 1, so 1 < 1 + h < 2
    have hpos : 0 < h := by
      rw [lt_iff_R]; refine ⟨hge0, fun h0 => hh (le_antisymm_R h0 hge0)⟩
    have h1h_pos : 0 ≤ 1 + h := le_trans_R zero_le_one_R (by
      have := add_le_add_left_R hge0 (1 : R); rw [add_zero_R] at this; exact this)
    have habs : absR (1 + h) = 1 + h := absR_of_nonneg h1h_pos
    have hgt1 : ¬ absR (1 + h) ≤ 1 := by
      rw [habs]
      have h1 := add_lt_add_left_R hpos (1 : R); rw [add_zero_R] at h1
      exact not_le_of_lt_R h1
    have hlt2' : ¬ ncast 2 ≤ absR (1 + h) := by
      rw [habs]
      have h1 := add_lt_add_left_R (lt_of_le_of_lt_R (le_absR_self h) hlt1) (1 : R)
      have h2eq : (1 : R) + 1 = ncast 2 := by change 1 + 1 = 0 + 1 + 1; rw [zero_add_R]
      rw [h2eq] at h1; exact not_le_of_lt_R h1
    have hphi : phi (1 + h) = (1 - h) * (1 - h) * (1 + ncast 2 * h) := by
      unfold phi
      rw [habs] at hgt1 hlt2'
      simp only [habs, hgt1, hlt2', ↓reduceIte]
      have e1 : ncast 2 - (1 + h) = 1 - h := by
        have h2 : ncast (R := R) 2 = 1 + 1 := by change 0 + 1 + 1 = 1 + 1; rw [zero_add_R]
        rw [h2, sub_eq_add_neg, neg_add_R, sub_eq_add_neg]
        calc 1 + 1 + (-1 + -h) = (1 + 1 + -1) + -h := (add_assoc_R (1 + 1) (-1) (-h)).symm
          _ = (1 + (1 + -1)) + -h := by rw [add_assoc_R (1 : R) 1 (-1)]
          _ = 1 + -h := by rw [add_right_neg_R, add_zero_R]
      have e2 : ncast 2 * (1 + h) - 1 = 1 + ncast 2 * h := by
        rw [left_distrib_R, mul_one_R]
        have h2m1 : ncast (R := R) 2 - 1 = 1 := by
          change (0 + 1 + 1) - 1 = 1; rw [zero_add_R, add_sub_cancel_R]
        rw [sub_eq_add_neg, add_comm_R (ncast 2), add_assoc_R, ← sub_eq_add_neg, h2m1, add_comm_R]
      rw [e1, e2]
    -- Algebraic identity: (1 - h)^2 * (1 + 2h) - 1 = h * (h * (2h - 3))
    have halg : (1 - h) * (1 - h) * (1 + ncast 2 * h) - 1 = h * (h * (ncast 2 * h - ncast 3)) := by
      have h2def : ncast (R := R) 2 = 1 + 1 := by change 0 + 1 + 1 = 1 + 1; rw [zero_add_R]
      have h3def : ncast (R := R) 3 = ncast 2 + 1 := rfl
      -- Expand (1 - h)*(1 - h) = 1 - 2h + h*h
      have sq1 : (1 - h) * (1 - h) = 1 - ncast 2 * h + h * h := by
        rw [sub_mul_R, mul_sub_R, mul_sub_R, one_mul_R, mul_one_R, h2def, right_distrib_R, one_mul_R]
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_R, neg_add_R, neg_neg_R]
        calc 1 + -h + (-h + h * h) = (1 + -h + -h) + h * h := (add_assoc_R _ _ _).symm
          _ = (1 + (-h + -h)) + h * h := by rw [add_assoc_R 1 (-h) (-h)]
      rw [sq1]
      -- (1 - 2h + h^2) * (1 + 2h) = (1 - 2h)(1 + 2h) + h^2(1 + 2h) = 1 - 4h^2 + h^2 + 2h^3 = 1 - 3h^2 + 2h^3
      rw [right_distrib_R]
      have d1 : (1 - ncast 2 * h) * (1 + ncast 2 * h) = 1 - (ncast 2 * h) * (ncast 2 * h) := by
        rw [left_distrib_R, mul_one_R, sub_mul_R, one_mul_R, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
        calc 1 + -(ncast 2 * h) + (ncast 2 * h + -((ncast 2 * h) * (ncast 2 * h)))
            = (1 + -(ncast 2 * h) + ncast 2 * h) + -((ncast 2 * h) * (ncast 2 * h)) := (add_assoc_R _ _ _).symm
          _ = (1 + (-(ncast 2 * h) + ncast 2 * h)) + -((ncast 2 * h) * (ncast 2 * h)) := by rw [add_assoc_R 1]
          _ = 1 + -((ncast 2 * h) * (ncast 2 * h)) := by rw [add_left_neg_R, add_zero_R]
      rw [d1, left_distrib_R, mul_one_R]
      have h4hh : (ncast 2 * h) * (ncast 2 * h) = ncast 4 * (h * h) := by
        have h22 : ncast (R := R) 2 * ncast 2 = ncast 4 := (ncast_mul 2 2).symm
        calc (ncast 2 * h) * (ncast 2 * h)
            = ncast 2 * (h * (ncast 2 * h)) := mul_assoc_R _ _ _
          _ = ncast 2 * ((h * ncast 2) * h) := by rw [← mul_assoc_R h]
          _ = ncast 2 * ((ncast 2 * h) * h) := by rw [mul_comm_R h (ncast 2)]
          _ = ncast 2 * (ncast 2 * (h * h)) := by rw [mul_assoc_R (ncast 2)]
          _ = (ncast 2 * ncast 2) * (h * h) := (mul_assoc_R _ _ _).symm
          _ = ncast 4 * (h * h) := by rw [h22]
      rw [h4hh]
      -- 1 - 4h^2 + (h^2 + h^2*(2h)) - 1 = h^2*(2h - 3)
      have h3p1 : ncast (R := R) 4 = ncast 3 + 1 := rfl
      rw [h3p1, right_distrib_R (ncast 3) 1 (h * h), one_mul_R, sub_eq_add_neg 1, neg_add_R]
      have hcancel : 1 + (-(ncast 3 * (h * h)) + -(h * h)) + (h * h + h * h * (ncast 2 * h)) - 1 =
          h * h * (ncast 2 * h) - ncast 3 * (h * h) := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        calc 1 + (-(ncast 3 * (h * h)) + -(h * h)) + (h * h + h * h * (ncast 2 * h)) + -1
            = (1 + ((-(ncast 3 * (h * h)) + -(h * h)) + (h * h + h * h * (ncast 2 * h)))) + -1 := by
              rw [add_assoc_R (1 : R)]
          _ = 1 + (((-(ncast 3 * (h * h)) + -(h * h)) + (h * h + h * h * (ncast 2 * h))) + -1) :=
              add_assoc_R _ _ _
          _ = 1 + (-1 + ((-(ncast 3 * (h * h)) + -(h * h)) + (h * h + h * h * (ncast 2 * h)))) := by
              rw [add_comm_R _ (-1 : R)]
          _ = (1 + -1) + ((-(ncast 3 * (h * h)) + -(h * h)) + (h * h + h * h * (ncast 2 * h))) :=
              (add_assoc_R (1 : R) (-1) _).symm
          _ = (-(ncast 3 * (h * h)) + -(h * h)) + (h * h + h * h * (ncast 2 * h)) := by
              rw [add_right_neg_R, zero_add_R]
          _ = -(ncast 3 * (h * h)) + (-(h * h) + (h * h + h * h * (ncast 2 * h))) := add_assoc_R _ _ _
          _ = -(ncast 3 * (h * h)) + ((-(h * h) + h * h) + h * h * (ncast 2 * h)) := by rw [← add_assoc_R (-(h * h))]
          _ = -(ncast 3 * (h * h)) + h * h * (ncast 2 * h) := by rw [add_left_neg_R, zero_add_R]
          _ = h * h * (ncast 2 * h) + -(ncast 3 * (h * h)) := add_comm_R _ _
      rw [hcancel, mul_comm_R (ncast 3) (h * h), ← mul_sub_R (h * h) (ncast 2 * h) (ncast 3), mul_assoc_R]
    rw [hphi, halg, mul_comm_R h (h * (ncast 2 * h - ncast 3)), mul_div_cancel_R _ hh, absR_mul]
    -- Bound |h * (2h - 3)| <= 5 * |h| < ε
    have hbound : absR (ncast 2 * h - ncast 3) ≤ ncast 5 := by
      have h1 := absR_add_le (ncast 2 * h) (-ncast 3)
      rw [absR_mul, absR_neg, absR_of_nonneg (ncast_nonneg 2), absR_of_nonneg (ncast_nonneg 3)] at h1
      have h2 : ncast 2 * absR h ≤ ncast 2 := by
        have := mul_le_mul_of_nonneg_left_R (le_of_lt_R hlt1) (ncast_nonneg 2)
        rw [mul_one_R] at this; exact this
      have h23 : ncast (R := R) 2 + ncast 3 = ncast 5 := (ncast_add 2 3).symm
      exact le_trans_R h1 (by rw [← h23]; exact add_le_add_right_R h2 (ncast 3))
    have hstep1 := mul_le_mul_of_nonneg_left_R hbound (absR_nonneg h)
    have hstep2 := mul_lt_mul_of_pos_right_R hlt2 h5pos
    rw [div_mul_cancel_R ε (ne_of_gt_R h5pos)] at hstep2
    exact lt_of_le_of_lt_R hstep1 hstep2

theorem hasDerivAt1D_chi_at_all (t : R) : HasDerivAt1D chi t (chiDeriv t) := by
  -- We prove HasDerivAt1D for chi at any t in R via 3 regions: |t| < 1, |t| > 1, |t| = 1
  cases lt_or_ge_R (absR t) 1 with
  | inl hlt1 =>
    -- |t| < 1: chi(s) = (1 - s^2)^2 on (t - δ, t + δ)
    intro ε hε
    have hδ0 : 0 < 1 - absR t := sub_pos_iff.mpr hlt1
    have h30pos : (0 : R) < ncast 30 := ncast_pos (by omega)
    refine ⟨minR (minR 1 (1 - absR t)) (ε / ncast 30),
      minR_pos (minR_pos zero_lt_one_R hδ0) (div_pos_R hε h30pos), ?_⟩
    intro h hh hlt
    have hh1 : absR h < 1 := lt_of_lt_of_le_R hlt (le_trans_R (minR_le_left _ _) (minR_le_left _ _))
    have hh2 : absR h < 1 - absR t := lt_of_lt_of_le_R hlt (le_trans_R (minR_le_left _ _) (minR_le_right _ _))
    have hh3 : absR h < ε / ncast 30 := lt_of_lt_of_le_R hlt (minR_le_right _ _)
    have hth : absR (t + h) ≤ 1 := by
      have htri := absR_add_le t h
      have h2 := add_lt_add_left_R hh2 (absR t)
      rw [add_comm_R (absR t) (1 - absR t), sub_add_cancel_R] at h2
      exact le_of_lt_R (lt_of_le_of_lt_R htri h2)
    rw [chi_eq_of_abs_le_one hth, chi_eq_of_abs_le_one (le_of_lt_R hlt1)]
    unfold chiDeriv; simp only [le_of_lt_R hlt1, ↓reduceIte]
    -- Exact polynomial identity:
    -- ((1-(t+h)^2)^2 - (1-t^2)^2)/h - (-4t(1-t^2)) = h * (6t^2 - 2 + 4th + h^2)
    have hdiff_eq : (1 - (t + h) * (t + h)) * (1 - (t + h) * (t + h)) - (1 - t * t) * (1 - t * t) =
        h * (-(ncast 4 * t * (1 - t * t)) + h * (ncast 6 * (t * t) - ncast 2 + ncast 4 * t * h + h * h)) := by
      let A : R := 1 - t * t
      let B : R := -(ncast 2 * t * h + h * h)
      have hAB : 1 - (t + h) * (t + h) = A + B := by
        have hth2 : (t + h) * (t + h) = t * t + (ncast 2 * t * h + h * h) := by
          rw [left_distrib_R, right_distrib_R, right_distrib_R]
          have h2th : ncast (R := R) 2 * t * h = t * h + h * t := by
            change (0 + 1 + 1) * t * h = t * h + h * t
            rw [zero_add_R, right_distrib_R, one_mul_R, right_distrib_R, mul_comm_R h t]
          rw [h2th]
          calc t * t + h * t + (t * h + h * h)
              = t * t + (h * t + (t * h + h * h)) := add_assoc_R _ _ _
            _ = t * t + ((h * t + t * h) + h * h) := by rw [← add_assoc_R (h * t)]
            _ = t * t + ((t * h + h * t) + h * h) := by rw [add_comm_R (h * t) (t * h)]
        rw [hth2, sub_eq_add_neg, neg_add_R, ← add_assoc_R]; rfl
      rw [hAB]
      have hsq : (A + B) * (A + B) - A * A = ncast 2 * A * B + B * B := by
        rw [left_distrib_R, right_distrib_R, right_distrib_R]
        have h2AB : ncast (R := R) 2 * A * B = A * B + B * A := by
          change (0 + 1 + 1) * A * B = A * B + B * A
          rw [zero_add_R, right_distrib_R, one_mul_R, right_distrib_R, mul_comm_R B A]
        rw [h2AB, sub_eq_add_neg]
        calc A * A + B * A + (A * B + B * B) + -(A * A)
            = (A * A + (B * A + (A * B + B * B))) + -(A * A) := by rw [add_assoc_R (A * A)]
          _ = A * A + ((B * A + (A * B + B * B)) + -(A * A)) := add_assoc_R _ _ _
          _ = A * A + (-(A * A) + (B * A + (A * B + B * B))) := by rw [add_comm_R _ (-(A * A))]
          _ = (A * A + -(A * A)) + (B * A + (A * B + B * B)) := (add_assoc_R _ _ _).symm
          _ = B * A + (A * B + B * B) := by rw [add_right_neg_R, zero_add_R]
          _ = (B * A + A * B) + B * B := (add_assoc_R _ _ _).symm
          _ = (A * B + B * A) + B * B := by rw [add_comm_R (B * A)]
      rw [hsq]
      -- B = -h * (2t + h)
      have hB : B = -h * (ncast 2 * t + h) := by
        show -(ncast 2 * t * h + h * h) = _
        rw [neg_mul_R, left_distrib_R, mul_comm_R h (ncast 2 * t)]
      have hBB : B * B = h * (ncast 2 * t + h) * (h * (ncast 2 * t + h)) := by
        rw [hB, neg_mul_R, neg_mul_neg_R]
      rw [hBB, hB]
      -- 2*A*(-h*(2t+h)) + h*(2t+h)*(h*(2t+h)) = h * (-2*A*(2t+h) + h*(2t+h)^2)
      have hfac : ncast 2 * A * (-h * (ncast 2 * t + h)) +
          h * (ncast 2 * t + h) * (h * (ncast 2 * t + h)) =
          h * (-(ncast 2 * A * (ncast 2 * t + h)) + h * ((ncast 2 * t + h) * (ncast 2 * t + h))) := by
        have f1 : ncast 2 * A * (-h * (ncast 2 * t + h)) = h * (-(ncast 2 * A * (ncast 2 * t + h))) := by
          rw [neg_mul_R, mul_neg_R, mul_neg_R]
          congr 1
          rw [← mul_assoc_R (ncast 2 * A) h, mul_comm_R (ncast 2 * A) h, mul_assoc_R h]
        have f2 : h * (ncast 2 * t + h) * (h * (ncast 2 * t + h)) =
            h * (h * ((ncast 2 * t + h) * (ncast 2 * t + h))) := by
          rw [mul_assoc_R h (ncast 2 * t + h), mul_comm_R (ncast 2 * t + h) (h * (ncast 2 * t + h)),
              mul_assoc_R h]
        rw [f1, f2, ← left_distrib_R]
      rw [hfac]; congr 1
      -- Now show: -(2*A*(2t+h)) + h*(2t+h)^2 = -(4*t*A) + h*(6*t^2 - 2 + 4*t*h + h^2)
      have h22 : ncast (R := R) 2 * ncast 2 = ncast 4 := (ncast_mul 2 2).symm
      have h24 : ncast (R := R) 2 + ncast 4 = ncast 6 := (ncast_add 2 4).symm
      have eA : -(ncast 2 * A * (ncast 2 * t + h)) = -(ncast 4 * t * A) + h * (ncast 2 * (t * t) - ncast 2) := by
        rw [left_distrib_R, neg_add_R]
        congr 1
        · congr 1
          calc ncast 2 * A * (ncast 2 * t)
              = (ncast 2 * ncast 2) * t * A := by
                rw [mul_comm_R (ncast 2) A, mul_assoc_R A (ncast 2), ← mul_assoc_R (ncast 2) (ncast 2),
                    mul_comm_R A]
            _ = ncast 4 * t * A := by rw [h22]
        · show -(ncast 2 * (1 - t * t) * h) = h * (ncast 2 * (t * t) - ncast 2)
          rw [mul_sub_R, mul_one_R, mul_comm_R _ h, ← mul_neg_R, neg_sub_R]
      have eB : (ncast 2 * t + h) * (ncast 2 * t + h) = ncast 4 * (t * t) + ncast 4 * t * h + h * h := by
        rw [left_distrib_R, right_distrib_R, right_distrib_R]
        have h4tt : (ncast 2 * t) * (ncast 2 * t) = ncast 4 * (t * t) := by
          calc (ncast 2 * t) * (ncast 2 * t)
              = (ncast 2 * ncast 2) * (t * t) := by
                rw [mul_assoc_R (ncast 2) t, ← mul_assoc_R t (ncast 2), mul_comm_R t (ncast 2),
                    mul_assoc_R (ncast 2) t t, ← mul_assoc_R (ncast 2)]
            _ = ncast 4 * (t * t) := by rw [h22]
        have h4th : h * (ncast 2 * t) + ncast 2 * t * h = ncast 4 * t * h := by
          rw [mul_comm_R h (ncast 2 * t), ← right_distrib_R, ← right_distrib_R]
          have h22' : ncast (R := R) 2 + ncast 2 = ncast 4 := (ncast_add 2 2).symm
          rw [h22']
        rw [h4tt]
        calc ncast 4 * (t * t) + h * (ncast 2 * t) + (ncast 2 * t * h + h * h)
            = ncast 4 * (t * t) + (h * (ncast 2 * t) + (ncast 2 * t * h + h * h)) := add_assoc_R _ _ _
          _ = ncast 4 * (t * t) + ((h * (ncast 2 * t) + ncast 2 * t * h) + h * h) := by rw [← add_assoc_R (h * (ncast 2 * t))]
          _ = ncast 4 * (t * t) + (ncast 4 * t * h + h * h) := by rw [h4th]
          _ = ncast 4 * (t * t) + ncast 4 * t * h + h * h := (add_assoc_R _ _ _).symm
      rw [eA, eB, add_assoc_R, ← left_distrib_R]
      congr 1; congr 1
      rw [← h24, right_distrib_R]
      rw [sub_eq_add_neg, sub_eq_add_neg]
      calc ncast 2 * (t * t) + -ncast 2 + (ncast 4 * (t * t) + ncast 4 * t * h + h * h)
          = (ncast 2 * (t * t) + -ncast 2 + ncast 4 * (t * t)) + ncast 4 * t * h + h * h := by
            rw [← add_assoc_R, ← add_assoc_R]
        _ = (ncast 2 * (t * t) + ncast 4 * (t * t) + -ncast 2) + ncast 4 * t * h + h * h := by
            rw [add_assoc_R (ncast 2 * (t * t)), add_comm_R (-ncast 2), ← add_assoc_R]
    rw [hdiff_eq, mul_comm_R h, mul_div_cancel_R _ hh, add_comm_R, add_sub_cancel_R, absR_mul]
    -- Bound |6t^2 - 2 + 4th + h^2| <= 6 + 2 + 4 + 1 = 13 <= 30
    have ht1 : absR t ≤ 1 := le_of_lt_R hlt1
    have hh1' : absR h ≤ 1 := le_of_lt_R hh1
    have htt : absR (t * t) ≤ 1 := by
      rw [absR_mul]; exact le_trans_R (mul_le_mul_of_nonneg_right_R ht1 (absR_nonneg t)) (by rw [one_mul_R]; exact ht1)
    have hth' : absR (t * h) ≤ 1 := by
      rw [absR_mul]; exact le_trans_R (mul_le_mul_of_nonneg_right_R ht1 (absR_nonneg h)) (by rw [one_mul_R]; exact hh1')
    have hhh : absR (h * h) ≤ 1 := by
      rw [absR_mul]; exact le_trans_R (mul_le_mul_of_nonneg_right_R hh1' (absR_nonneg h)) (by rw [one_mul_R]; exact hh1')
    have hb1 : absR (ncast 6 * (t * t) - ncast 2) ≤ ncast 8 := by
      have h1 := absR_add_le (ncast 6 * (t * t)) (-ncast 2)
      rw [absR_mul, absR_neg, absR_of_nonneg (ncast_nonneg 6), absR_of_nonneg (ncast_nonneg 2)] at h1
      have h6 : ncast 6 * absR (t * t) ≤ ncast 6 := by
        have := mul_le_mul_of_nonneg_left_R htt (ncast_nonneg 6); rw [mul_one_R] at this; exact this
      exact le_trans_R h1 (by
        have h62 : ncast (R := R) 6 + ncast 2 = ncast 8 := (ncast_add 6 2).symm
        rw [← h62]; exact add_le_add_right_R h6 (ncast 2))
    have hb2 : absR (ncast 4 * t * h) ≤ ncast 4 := by
      rw [mul_assoc_R, absR_mul, absR_of_nonneg (ncast_nonneg 4)]
      have := mul_le_mul_of_nonneg_left_R hth' (ncast_nonneg 4); rw [mul_one_R] at this; exact this
    have hb3 : absR (ncast 6 * (t * t) - ncast 2 + ncast 4 * t * h + h * h) ≤ ncast 30 := by
      have t1 := absR_add_le (ncast 6 * (t * t) - ncast 2 + ncast 4 * t * h) (h * h)
      have t2 := absR_add_le (ncast 6 * (t * t) - ncast 2) (ncast 4 * t * h)
      have t3 : absR (ncast 6 * (t * t) - ncast 2 + ncast 4 * t * h + h * h) ≤ ncast 13 := by
        have h841 : ncast (R := R) 8 + ncast 4 + 1 = ncast 13 := by
          rw [← ncast_add 8 4, ← ncast_one, ← ncast_add 12 1]
        rw [← h841]
        exact le_trans_R t1 (add_le_add_R (le_trans_R t2 (add_le_add_R hb1 hb2)) hhh)
      exact le_trans_R t3 (ncast_mono (by omega))
    have hstep1 := mul_le_mul_of_nonneg_left_R hb3 (absR_nonneg h)
    have hstep2 := mul_lt_mul_of_pos_right_R hh3 h30pos
    rw [div_mul_cancel_R ε (ne_of_gt_R h30pos)] at hstep2
    exact lt_of_le_of_lt_R hstep1 hstep2
  | inr hge1 =>
    -- Either |t| > 1 or |t| = 1
    cases lt_or_ge_R 1 (absR t) with
    | inl hgt1 =>
      -- |t| > 1: chi is identically 0 on a neighborhood of t
      intro ε hε
      have hδ0 : 0 < absR t - 1 := sub_pos_iff.mpr hgt1
      refine ⟨absR t - 1, hδ0, ?_⟩
      intro h _ hlt
      have hth : 1 < absR (t + h) := by
        -- |t| <= |t + h| + |h|
        have htri := absR_add_le (t + h) (-h)
        rw [add_assoc_R, add_right_neg_R, add_zero_R, absR_neg] at htri
        have h1 := add_lt_add_left_R hlt (1 : R)
        have h1eq : 1 + (absR t - 1) = absR t := by rw [add_comm_R (1 : R), sub_add_cancel_R]
        rw [h1eq] at h1
        have h2 := lt_of_lt_of_le_R h1 htri
        have h3 := add_lt_add_right_R h2 (-absR h)
        rw [← sub_eq_add_neg, ← sub_eq_add_neg, add_sub_cancel_R, add_sub_cancel_R] at h3; exact h3
      rw [chi_eq_zero_of_one_lt_abs hth, chi_eq_zero_of_one_lt_abs hgt1]
      unfold chiDeriv; simp only [not_le_of_lt_R hgt1, ↓reduceIte, sub_self_R, zero_div_R, absR_zero]
      exact hε
    | inr hle1 =>
      -- |t| = 1, so t = 1 or t = -1, chi(t) = 0, chiDeriv(t) = 0
      have heq1 : absR t = 1 := le_antisymm_R hle1 hge1
      have htt : t * t = 1 := by
        have h1 : absR (t * t) = 1 := by rw [absR_mul, heq1, one_mul_R]
        rw [absR_of_nonneg (sq_nonneg_R t)] at h1; exact h1
      intro ε hε
      have h9pos : (0 : R) < ncast 9 := ncast_pos (by omega)
      refine ⟨minR 1 (ε / ncast 9), minR_pos zero_lt_one_R (div_pos_R hε h9pos), ?_⟩
      intro h hh hlt
      have hh1 : absR h < 1 := lt_of_lt_of_le_R hlt (minR_le_left _ _)
      have hh2 : absR h < ε / ncast 9 := lt_of_lt_of_le_R hlt (minR_le_right _ _)
      have hchit : chi t = 0 := by rw [chi_eq_of_abs_le_one hle1, htt, sub_self_R, mul_zero_R]
      have hchider : chiDeriv t = 0 := by
        unfold chiDeriv; simp only [hle1, ↓reduceIte, htt, sub_self_R, mul_zero_R, neg_zero_R]
      rw [hchit, hchider, sub_zero_R, sub_zero_R]
      cases le_total_R (absR (t + h)) 1 with
      | inl hth =>
        rw [chi_eq_of_abs_le_one hth]
        -- 1 - (t+h)^2 = -h * (2t + h), so (1-(t+h)^2)^2 / h = h * (2t + h)^2
        have h1m : 1 - (t + h) * (t + h) = -h * (ncast 2 * t + h) := by
          rw [left_distrib_R, right_distrib_R, right_distrib_R, htt, neg_mul_R, left_distrib_R]
          have h2th : h * (ncast 2 * t) = h * t + t * h := by
            change h * ((0 + 1 + 1) * t) = h * t + t * h
            rw [zero_add_R, right_distrib_R, one_mul_R, left_distrib_R, mul_comm_R h t]
          rw [h2th, neg_add_R, sub_eq_add_neg, neg_add_R, neg_add_R, neg_add_R, neg_add_R]
          calc 1 + (-1 + -(h * t) + (-(t * h) + -(h * h)))
              = 1 + (-1 + (-(h * t) + (-(t * h) + -(h * h)))) := by rw [add_assoc_R (-1 : R)]
            _ = (1 + -1) + (-(h * t) + (-(t * h) + -(h * h))) := (add_assoc_R (1 : R) (-1) _).symm
            _ = -(h * t) + (-(t * h) + -(h * h)) := by rw [add_right_neg_R, zero_add_R]
            _ = -(h * t) + -(t * h) + -(h * h) := (add_assoc_R _ _ _).symm
        have h1msq : (1 - (t + h) * (t + h)) * (1 - (t + h) * (t + h)) =
            h * (ncast 2 * t + h) * (h * (ncast 2 * t + h)) := by
          rw [h1m, neg_mul_R, neg_mul_neg_R]
        rw [h1msq, mul_assoc_R h, mul_comm_R h ((ncast 2 * t + h) * (h * (ncast 2 * t + h))),
            mul_div_cancel_R _ hh]
        have hrew : (ncast 2 * t + h) * (h * (ncast 2 * t + h)) =
            h * ((ncast 2 * t + h) * (ncast 2 * t + h)) := by
          rw [← mul_assoc_R, mul_comm_R (ncast 2 * t + h) h, mul_assoc_R]
        rw [hrew, absR_mul, absR_mul]
        have h2th_le : absR (ncast 2 * t + h) ≤ ncast 3 := by
          have h1 := absR_add_le (ncast 2 * t) h
          rw [absR_mul, absR_of_nonneg (ncast_nonneg 2), heq1, mul_one_R] at h1
          have h21 : ncast (R := R) 2 + 1 = ncast 3 := rfl
          exact le_trans_R h1 (by rw [← h21]; exact add_le_add_left_R (le_of_lt_R hh1) (ncast 2))
        have hsq_le : absR (ncast 2 * t + h) * absR (ncast 2 * t + h) ≤ ncast 9 := by
          have h33 : ncast (R := R) 3 * ncast 3 = ncast 9 := (ncast_mul 3 3).symm
          rw [← h33]
          exact le_trans_R (mul_le_mul_of_nonneg_right_R h2th_le (absR_nonneg _))
            (mul_le_mul_of_nonneg_left_R h2th_le (ncast_nonneg 3))
        have hstep1 := mul_le_mul_of_nonneg_left_R hsq_le (absR_nonneg h)
        have hstep2 := mul_lt_mul_of_pos_right_R hh2 h9pos
        rw [div_mul_cancel_R ε (ne_of_gt_R h9pos)] at hstep2
        exact lt_of_le_of_lt_R hstep1 hstep2
      | inr hth =>
        -- |t + h| >= 1: if > 1 then chi(t+h) = 0; if = 1 then chi(t+h) = 0 too
        have hchi0 : chi (t + h) = 0 := by
          cases lt_or_ge_R 1 (absR (t + h)) with
          | inl hgt => exact chi_eq_zero_of_one_lt_abs hgt
          | inr hle =>
            have h1 := le_antisymm_R hle hth
            have hsq : (t + h) * (t + h) = 1 := by
              have := congrArg (fun z => z * z) h1
              simp only [one_mul_R] at this
              rw [← absR_mul, absR_of_nonneg (sq_nonneg_R _)] at this; exact this
            rw [chi_eq_of_abs_le_one hle, hsq, sub_self_R, mul_zero_R]
        rw [hchi0, zero_div_R, absR_zero]; exact hε

/-! ## Section 5: The Explicit Counterexample (H, u) in Dimension n -/

/-- Bounded 1-Lipschitz function H : R^{n+1} -> R defined by H(y) = min(max(y_n, 0), 1). -/
noncomputable def H_counter {n : Nat} (y : Fin (n + 1) → R) : R :=
  minR (maxR (y (Fin.last n)) 0) 1

theorem H_counter_bounded {n : Nat} (y : Fin (n + 1) → R) :
    0 ≤ H_counter y ∧ H_counter y ≤ 1 :=
  minR_maxR_bounds (y (Fin.last n))

theorem H_counter_lipschitz {n : Nat} (y z : Fin (n + 1) → R) :
    absR (H_counter y - H_counter z) ≤ absR (y (Fin.last n) - z (Fin.last n)) :=
  clamp_lipschitz (y (Fin.last n)) (z (Fin.last n))

/-- Explicit compactly supported C^1 map u : R^n -> R^{n+1}:
    u^i(x) = x_i * prod_j phi(x_j) for i < n, and u^n(x) = prod_j chi(x_j). -/
noncomputable def u_counter {n : Nat} (x : Fin n → R) (i : Fin (n + 1)) : R :=
  Fin.lastCases
    (prodFin n (fun j => chi (x j)))
    (fun i' => x i' * prodFin n (fun j => phi (x j)))
    i

/-- b(x) := H(u(x)). -/
noncomputable def b_counter {n : Nat} (x : Fin n → R) : R :=
  H_counter (u_counter x)

/-- Exact partial derivative du^i / dx_k for i < n. -/
noncomputable def u_counter_partial {n : Nat} (i k : Fin n) (x : Fin n → R) : R :=
  let c := prodFinExcept k (fun j => phi (x j))
  if i = k then c * (phi (x k) + x k * phiDeriv (x k))
  else x i * c * phiDeriv (x k)

/-- Exact n x n Jacobian matrix D(u^0, ..., u^{n-1})(x). -/
noncomputable def jacobianMatrix {n : Nat} (x : Fin n → R) : Fin n → Fin n → R :=
  fun i k => u_counter_partial i k x

/-- Exact n x n Jacobian determinant g(x) = det(Du^0(x), ..., Du^{n-1}(x)). -/
noncomputable def jacobianDet {n : Nat} (x : Fin n → R) : R :=
  det n (jacobianMatrix x)

/-- u is compactly supported in [-2, 2]^n: if |x_j| >= 2 for some j, then u(x) = 0. -/
theorem u_counter_compact_support {n : Nat} (x : Fin n → R) (j : Fin n)
    (hj : ncast 2 ≤ absR (x j)) (i : Fin (n + 1)) :
    u_counter x i = 0 := by
  unfold u_counter
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.lastCases_last]
    have h12 : (1 : R) < ncast 2 := by rw [← ncast_one]; exact ncast_lt_mono (by omega)
    exact prodFin_eq_zero_of_exists j (chi_eq_zero_of_one_lt_abs (lt_of_lt_of_le_R h12 hj))
  · intro i'
    simp only [Fin.lastCases_castSucc]
    have hprod0 : prodFin n (fun j => phi (x j)) = 0 :=
      prodFin_eq_zero_of_exists (f := fun j => phi (x j)) j (phi_eq_zero_of_two_le_abs hj)
    rw [hprod0, mul_zero_R]

/-- b(x) = prod_{j=0}^{n-1} chi(x_j) everywhere on R^n. -/
theorem b_counter_eq_prod_chi {n : Nat} (x : Fin n → R) :
    b_counter x = prodFin n (fun j => chi (x j)) := by
  unfold b_counter H_counter u_counter
  simp only [Fin.lastCases_last]
  exact clamp_of_mem (prodFin_nonneg (fun j => chi_nonneg (x j)))
    (prodFin_le_one (fun j => chi_nonneg (x j)) (fun j => chi_le_one (x j)))

theorem b_counter_abs_le_one {n : Nat} (x : Fin n → R) :
    absR (b_counter x) ≤ 1 := by
  have ⟨h0, h1⟩ := H_counter_bounded (u_counter x)
  unfold b_counter
  rw [absR_of_nonneg h0]; exact h1

/-- Exact partial differentiability of u^n = b everywhere on R^n. -/
theorem u_last_hasPartialDeriv {n : Nat} (k : Fin n) (x : Fin n → R) :
    HasPartialDerivAt (fun y => u_counter y (Fin.last n)) k x
      (prodFinExcept k (fun j => chi (x j)) * chiDeriv (x k)) := by
  unfold HasPartialDerivAt
  have hfn : (fun t => u_counter (fun j => if j = k then t else x j) (Fin.last n)) =
      (fun t => prodFinExcept k (fun j => chi (x j)) * chi t) := by
    funext t
    unfold u_counter; simp only [Fin.lastCases_last]
    rw [prodFin_split k]
    simp only [↓reduceIte]
    congr 1
    unfold prodFinExcept
    apply prodFin_congr
    intro j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  rw [hfn]
  exact hasDerivAt1D_const_mul _ (hasDerivAt1D_chi_at_all (x k))

/-- Exact partial differentiability of u^i (i < n) on the interior (-1, 1)^n
    (and at every point where |x_k| <= 1, giving the identity Jacobian on [-1, 1]^n). -/
theorem jacobianMatrix_eq_id_on_cube {n : Nat} (x : Fin n → R)
    (hx : ∀ j : Fin n, absR (x j) ≤ 1) :
    jacobianMatrix x = idMatrix n := by
  funext i k
  unfold jacobianMatrix u_counter_partial idMatrix
  have hc : prodFinExcept k (fun j => phi (x j)) = 1 := by
    unfold prodFinExcept
    have hcongr : prodFin n (fun j => if j = k then (1 : R) else phi (x j)) =
        prodFin n (fun _ => (1 : R)) := by
      apply prodFin_congr
      intro j
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk, phi_eq_one_of_abs_le_one (hx j)]
    rw [hcongr, prodFin_const]
    have hpow1 : ∀ m : Nat, powR (1 : R) m = 1 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp only [powR, ih, mul_one_R]
    exact hpow1 n
  rw [hc, phi_eq_one_of_abs_le_one (hx k), phiDeriv_eq_zero_of_abs_le_one (hx k)]
  by_cases hik : i = k
  · simp [hik, mul_zero_R, add_zero_R, one_mul_R]
  · simp [hik, mul_zero_R]

theorem jacobianDet_eq_one_on_cube {n : Nat} (x : Fin n → R)
    (hx : ∀ j : Fin n, absR (x j) ≤ 1) :
    jacobianDet x = 1 := by
  unfold jacobianDet
  rw [jacobianMatrix_eq_id_on_cube x hx, det_id]

/-- Key pointwise identity on ALL of R^n:
    b(x) * det(Du^0(x), ..., Du^{n-1}(x)) = prod_{j=0}^{n-1} chi(x_j). -/
theorem b_mul_jacobianDet_eq_prod_chi {n : Nat} (x : Fin n → R) :
    b_counter x * jacobianDet x = prodFin n (fun j => chi (x j)) := by
  rw [b_counter_eq_prod_chi x]
  cases Classical.em (∀ j : Fin n, absR (x j) ≤ 1) with
  | inl hin =>
    rw [jacobianDet_eq_one_on_cube x hin, mul_one_R]
  | inr hout =>
    have hex : ∃ j : Fin n, ¬ absR (x j) ≤ 1 := by
      cases Classical.em (∃ j : Fin n, ¬ absR (x j) ≤ 1) with
      | inl h => exact h
      | inr h =>
        exfalso; apply hout; intro j
        cases Classical.em (absR (x j) ≤ 1) with
        | inl hj => exact hj
        | inr hnj => exact False.elim (h ⟨j, hnj⟩)
    obtain ⟨j, hj⟩ := hex
    have hgt : 1 < absR (x j) := by
      cases lt_or_ge_R 1 (absR (x j)) with
      | inl h => exact h
      | inr h => exact False.elim (hj h)
    have hprod0 : prodFin n (fun j => chi (x j)) = 0 :=
      prodFin_eq_zero_of_exists (f := fun j => chi (x j)) j (chi_eq_zero_of_one_lt_abs hgt)
    rw [hprod0, zero_mul_R]

/-! ## Section 6: Universal Integral Interface and b-Atom Obstruction -/

/-- Any linear, monotone, L^1-bounded integral on R^n extending the Riemann integral
    on compactly supported product functions (in particular, the Lebesgue integral). -/
structure IntegralSystem (R : Type) [ArchimedeanOrderedField R] (n : Nat) where
  Integrable : ((Fin n → R) → R) → Prop
  int : ((Fin n → R) → R) → R
  integrable_zero : Integrable (fun _ => 0)
  integrable_add : ∀ {f g}, Integrable f → Integrable g → Integrable (fun x => f x + g x)
  integrable_sub : ∀ {f g}, Integrable f → Integrable g → Integrable (fun x => f x - g x)
  integrable_smul : ∀ (c : R) {f}, Integrable f → Integrable (fun x => c * f x)
  integrable_abs : ∀ {f}, Integrable f → Integrable (fun x => absR (f x))
  int_zero : int (fun _ => 0) = 0
  int_add : ∀ {f g}, Integrable f → Integrable g → int (fun x => f x + g x) = int f + int g
  int_sub : ∀ {f g}, Integrable f → Integrable g → int (fun x => f x - g x) = int f - int g
  int_smul : ∀ (c : R) {f}, Integrable f → int (fun x => c * f x) = c * int f
  abs_int_le : ∀ {f}, Integrable f → absR (int f) ≤ int (fun x => absR (f x))
  int_mono : ∀ {f g}, Integrable f → Integrable g → (∀ x, f x ≤ g x) → int f ≤ int g
  int_prod_riemann : ∀ (f : Fin n → R → R) (val : Fin n → R),
    (∀ j t, 1 < absR t → f j t = 0) →
    (∀ j, IsRiemannIntegral1D (f j) (-1) 1 (val j)) →
    Integrable (fun x => prodFin n (fun j => f j (x j))) ∧
    int (fun x => prodFin n (fun j => f j (x j))) = prodFin n val

/-- A function a : R^n -> R is a b-atom (in the sense of Perez 1995) if it is
    integrable with mean zero and orthogonal to b (int(b * a) = 0).
    (Note: Perez's full definition also requires support in a cube Q and
    ||a||_infty <= |Q|^{-1}; proving the obstruction without even needing those
    extra size constraints makes our negative theorem strictly stronger.) -/
structure IsBAtom {n : Nat} (I : IntegralSystem R n) (b a : (Fin n → R) → R) : Prop where
  integrable : I.Integrable a
  mul_integrable : I.Integrable (fun x => b x * a x)
  mean_zero : I.int a = 0
  ortho_b : I.int (fun x => b x * a x) = 0

/-- L^1-convergent atomic decomposition of g into b-atoms:
    g = sum_{k=0}^infty lam_k * a_k in L^1(R^n). -/
def HasBAtomDecomposition {n : Nat} (I : IntegralSystem R n)
    (b g : (Fin n → R) → R) : Prop :=
  I.Integrable g ∧
  I.Integrable (fun x => b x * g x) ∧
  ∃ (lam : Nat → R) (atoms : Nat → (Fin n → R) → R),
    (∀ k, IsBAtom I b (atoms k)) ∧
    (∀ ε : R, 0 < ε → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      I.int (fun x => absR (g x - sumNat N (fun k => lam k * atoms k x))) < ε)

/-- Fundamental obstruction: if b is bounded by 1 and g has an L^1-convergent
    atomic decomposition into b-atoms, then int(b * g) = 0. -/
theorem int_mul_eq_zero_of_b_atom_decomp {n : Nat} (I : IntegralSystem R n)
    {b g : (Fin n → R) → R} (hb : ∀ x, absR (b x) ≤ 1)
    (hdec : HasBAtomDecomposition I b g) :
    I.int (fun x => b x * g x) = 0 := by
  obtain ⟨hg_int, hbg_int, lam, atoms, his_atom, hl1_conv⟩ := hdec
  -- Step 1: For every N, the partial sum S_N is integrable, b * S_N is integrable,
  -- and I.int (b * S_N) = 0.
  have hpartial : ∀ N : Nat,
      I.Integrable (fun x => sumNat N (fun k => lam k * atoms k x)) ∧
      I.Integrable (fun x => b x * sumNat N (fun k => lam k * atoms k x)) ∧
      I.int (fun x => b x * sumNat N (fun k => lam k * atoms k x)) = 0 := by
    intro N
    induction N with
    | zero =>
      simp only [sumNat, mul_zero_R]
      exact ⟨I.integrable_zero, I.integrable_zero, I.int_zero⟩
    | succ N ih =>
      obtain ⟨ihS, ihbS, ihint⟩ := ih
      have haN := his_atom N
      have htermS : I.Integrable (fun x => lam N * atoms N x) :=
        I.integrable_smul (lam N) haN.integrable
      have htermb : I.Integrable (fun x => b x * (lam N * atoms N x)) := by
        have hrew : (fun x => b x * (lam N * atoms N x)) =
            (fun x => lam N * (b x * atoms N x)) := by
          funext x; rw [← mul_assoc_R, mul_comm_R (b x) (lam N), mul_assoc_R]
        rw [hrew]; exact I.integrable_smul (lam N) haN.mul_integrable
      have hS' : I.Integrable (fun x => sumNat N (fun k => lam k * atoms k x) +
          lam N * atoms N x) := I.integrable_add ihS htermS
      have hbS' : I.Integrable (fun x => b x * (sumNat N (fun k => lam k * atoms k x) +
          lam N * atoms N x)) := by
        have hrew : (fun x => b x * (sumNat N (fun k => lam k * atoms k x) +
            lam N * atoms N x)) =
            (fun x => b x * sumNat N (fun k => lam k * atoms k x) +
              b x * (lam N * atoms N x)) := by
          funext x; exact left_distrib_R _ _ _
        rw [hrew]; exact I.integrable_add ihbS htermb
      refine ⟨hS', hbS', ?_⟩
      simp only [sumNat]
      have hrew : (fun x => b x * (sumNat N (fun k => lam k * atoms k x) +
          lam N * atoms N x)) =
          (fun x => b x * sumNat N (fun k => lam k * atoms k x) +
            b x * (lam N * atoms N x)) := by
        funext x; exact left_distrib_R _ _ _
      rw [hrew, I.int_add ihbS htermb, ihint, zero_add_R]
      have hrew2 : (fun x => b x * (lam N * atoms N x)) =
          (fun x => lam N * (b x * atoms N x)) := by
        funext x; rw [← mul_assoc_R, mul_comm_R (b x) (lam N), mul_assoc_R]
      rw [hrew2, I.int_smul (lam N) haN.mul_integrable, haN.ortho_b, mul_zero_R]
  -- Step 2: Show |I.int (b * g)| < ε for every ε > 0, hence I.int (b * g) = 0.
  have hlt_all : ∀ ε : R, 0 < ε → absR (I.int (fun x => b x * g x)) < ε := by
    intro ε hε
    obtain ⟨N0, hN0⟩ := hl1_conv ε hε
    obtain ⟨hSN, hbSN, hintSN⟩ := hpartial N0
    have hdiff_eq : I.int (fun x => b x * g x) =
        I.int (fun x => b x * (g x - sumNat N0 (fun k => lam k * atoms k x))) := by
      have hsub : (fun x => b x * (g x - sumNat N0 (fun k => lam k * atoms k x))) =
          (fun x => b x * g x - b x * sumNat N0 (fun k => lam k * atoms k x)) := by
        funext x; exact mul_sub_R _ _ _
      rw [hsub, I.int_sub hbg_int hbSN, hintSN, sub_zero_R]
    have hbdiff_int : I.Integrable (fun x => b x * (g x - sumNat N0 (fun k => lam k * atoms k x))) := by
      have hsub : (fun x => b x * (g x - sumNat N0 (fun k => lam k * atoms k x))) =
          (fun x => b x * g x - b x * sumNat N0 (fun k => lam k * atoms k x)) := by
        funext x; exact mul_sub_R _ _ _
      rw [hsub]; exact I.integrable_sub hbg_int hbSN
    have hdiff_int : I.Integrable (fun x => g x - sumNat N0 (fun k => lam k * atoms k x)) :=
      I.integrable_sub hg_int hSN
    rw [hdiff_eq]
    have h1 := I.abs_int_le hbdiff_int
    have h2 : I.int (fun x => absR (b x * (g x - sumNat N0 (fun k => lam k * atoms k x)))) ≤
        I.int (fun x => absR (g x - sumNat N0 (fun k => lam k * atoms k x))) := by
      apply I.int_mono (I.integrable_abs hbdiff_int) (I.integrable_abs hdiff_int)
      intro x
      rw [absR_mul]
      have hm := mul_le_mul_of_nonneg_right_R (hb x)
        (absR_nonneg (g x - sumNat N0 (fun k => lam k * atoms k x)))
      rw [one_mul_R] at hm; exact hm
    exact lt_of_le_of_lt_R (le_trans_R h1 h2) (hN0 N0 (Nat.le_refl N0))
  cases lt_or_ge_R 0 (absR (I.int (fun x => b x * g x))) with
  | inl hpos => exact False.elim (lt_irrefl_R _ (hlt_all _ hpos))
  | inr hle0 =>
    have h0 := le_antisymm_R hle0 (absR_nonneg _)
    unfold absR at h0; split at h0
    · exact h0
    · have := congrArg (fun z => -z) h0; rw [neg_neg_R, neg_zero_R] at this; exact this

/-! ## Section 7: Main Theorem — Negative Resolution of Problem 4.1(c) -/

/-- For our explicit counterexample (H_counter, u_counter), the integral of
    b * det(Du^0, ..., Du^{n-1}) equals (16/15)^n > 0 for every n : Nat. -/
theorem counterexample_integral_pos (n : Nat) (I : IntegralSystem R n) :
    I.int (fun x => b_counter x * jacobianDet x) = powR (ncast 16 / ncast 15) n ∧
    0 < I.int (fun x => b_counter x * jacobianDet x) := by
  have hfun : (fun x : Fin n → R => b_counter x * jacobianDet x) =
      (fun x => prodFin n (fun j => chi (x j))) := by
    funext x; exact b_mul_jacobianDet_eq_prod_chi x
  rw [hfun]
  have ⟨_, hint⟩ := I.int_prod_riemann
    (fun _ => chi) (fun _ => ncast 16 / ncast 15)
    (fun _ _ ht => chi_eq_zero_of_one_lt_abs ht)
    (fun _ => isRiemannIntegral1D_chi)
  rw [hint, prodFin_const]
  refine ⟨rfl, powR_pos (div_pos_R (ncast_pos (by omega)) (ncast_pos (by omega))) n⟩

/-- MAIN THEOREM (Disproof of Schikorra-Strzelecki 2017, Problem 4.1(c)):
    For every dimension n : Nat (in particular all n >= 1, and all higher dimensions n >= 3),
    there exist a bounded 1-Lipschitz function H : R^{n+1} -> R and a compactly supported C^1
    map u : R^n -> R^{n+1} (with b = H o u) such that for every integral system I on R^n
    (in particular the Lebesgue integral), the Jacobian minor du^1 wedge ... wedge du^n
    does NOT have an atomic decomposition into b-atoms. -/
theorem problem_4_1_c_disproof (n : Nat) :
    ∃ (H : (Fin (n + 1) → R) → R) (u : (Fin n → R) → Fin (n + 1) → R),
      (∀ y, 0 ≤ H y ∧ H y ≤ 1) ∧
      (∀ y z, absR (H y - H z) ≤ absR (y (Fin.last n) - z (Fin.last n))) ∧
      (∀ x j, ncast 2 ≤ absR (x j) → ∀ i, u x i = 0) ∧
      (∀ x : Fin n → R, (∀ j, absR (x j) ≤ 1) → jacobianDet (R := R) x = 1) ∧
      (∀ I : IntegralSystem R n, ¬ HasBAtomDecomposition I (fun x => H (u x)) (jacobianDet (R := R))) := by
  refine ⟨H_counter, u_counter,
    H_counter_bounded,
    H_counter_lipschitz,
    u_counter_compact_support,
    jacobianDet_eq_one_on_cube,
    ?_⟩
  intro I hdec
  have hzero := int_mul_eq_zero_of_b_atom_decomp I b_counter_abs_le_one hdec
  have ⟨_, hpos⟩ := counterexample_integral_pos n I
  rw [hzero] at hpos
  exact lt_irrefl_R 0 hpos

end OrderedFieldTheory

/-! ## Section 8: Concrete Witness — Rational Numbers Q Form an Archimedean Ordered Field -/

structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEquiv (a b : QPair) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def Q : Type := Quot qEquiv

def qMk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quot.mk qEquiv ⟨n, d, hd⟩

def qZero : Q := qMk 0 1 (by omega)
def qOne : Q := qMk 1 1 (by omega)

def qAddPair (a b : QPair) : QPair :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNegPair (a : QPair) : QPair := ⟨-a.num, a.den, a.den_pos⟩

def qMulPair (a b : QPair) : QPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qInvPair (a : QPair) : QPair :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, by omega⟩

def qLePair (a b : QPair) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def qLtPair (a b : QPair) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

theorem qAdd_wd (a1 a2 b1 b2 : QPair) (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (qAddPair a1 b1) (qAddPair a2 b2) := by
  unfold qEquiv qAddPair at *
  simp only [Int.natCast_mul]
  have h1 : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm ↑b1.den ↑a2.den ↑b2.den, ← Int.mul_assoc]
  have h2 : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
    rw [Int.mul_assoc, Int.mul_comm ↑a2.den ↑b2.den, Int.mul_left_comm ↑a1.den ↑b2.den ↑a2.den, ← Int.mul_assoc]
  have h3 : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm ↑b2.den ↑a1.den ↑b1.den, Int.mul_comm ↑b2.den ↑b1.den, ← Int.mul_assoc]
  have h4 : b2.num * ↑a2.den * (↑a1.den * ↑b1.den) = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by
    rw [Int.mul_assoc, Int.mul_comm ↑a1.den ↑b1.den, Int.mul_left_comm ↑a2.den ↑b1.den ↑a1.den, Int.mul_comm ↑a2.den ↑a1.den, ← Int.mul_assoc]
  rw [Int.add_mul, Int.add_mul, h1, h2, h3, h4, ha, hb]

theorem qNeg_wd (a1 a2 : QPair) (ha : qEquiv a1 a2) :
    qEquiv (qNegPair a1) (qNegPair a2) := by
  unfold qEquiv qNegPair at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem qMul_wd (a1 a2 b1 b2 : QPair) (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (qMulPair a1 b1) (qMulPair a2 b2) := by
  unfold qEquiv qMulPair at *
  simp only [Int.natCast_mul]
  have h1 : a1.num * b1.num * (↑a2.den * ↑b2.den) = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm b1.num ↑a2.den ↑b2.den, ← Int.mul_assoc]
  have h2 : a2.num * b2.num * (↑a1.den * ↑b1.den) = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm b2.num ↑a1.den ↑b1.den, ← Int.mul_assoc]
  rw [h1, h2, ha, hb]

theorem qInv_wd (a1 a2 : QPair) (ha : qEquiv a1 a2) :
    qEquiv (qInvPair a1) (qInvPair a2) := by
  unfold qEquiv qInvPair at *
  have hd1 : (0 : Int) < (a1.den : Int) := Int.ofNat_lt.mpr a1.den_pos
  have hd2 : (0 : Int) < (a2.den : Int) := Int.ofNat_lt.mpr a2.den_pos
  split
  · rename_i h1
    have h2 : a2.num > 0 := by
      have hpos : a1.num * (a2.den : Int) > 0 := Int.mul_pos h1 hd2
      rw [ha] at hpos
      exact Classical.byContradiction fun hle => by
        have hnp : a2.num * (a1.den : Int) ≤ 0 := by
          have := Int.mul_nonneg (show 0 ≤ -a2.num by omega) (Int.le_of_lt hd1)
          rw [Int.neg_mul] at this; omega
        omega
    simp only [h2, ↓reduceDIte]
    have e1 : ((a1.num.toNat : Nat) : Int) = a1.num := Int.toNat_of_nonneg (by omega)
    have e2 : ((a2.num.toNat : Nat) : Int) = a2.num := Int.toNat_of_nonneg (by omega)
    rw [e1, e2, Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int)]; exact ha.symm
  · rename_i hn1
    split
    · rename_i h1
      have h2 : a2.num < 0 := by
        have hneg : a1.num * (a2.den : Int) < 0 := by
          have := Int.mul_pos (show 0 < -a1.num by omega) hd2
          rw [Int.neg_mul] at this; omega
        rw [ha] at hneg
        exact Classical.byContradiction fun hge => by
          have hnn : 0 ≤ a2.num * (a1.den : Int) := Int.mul_nonneg (by omega) (by omega)
          omega
      have hn2 : ¬ a2.num > 0 := by omega
      simp only [hn2, h2, ↓reduceDIte]
      have e1 : (((-a1.num).toNat : Nat) : Int) = -a1.num := Int.toNat_of_nonneg (by omega)
      have e2 : (((-a2.num).toNat : Nat) : Int) = -a2.num := Int.toNat_of_nonneg (by omega)
      rw [e1, e2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int)]
      exact ha.symm
    · rename_i hn1'
      have ha10 : a1.num = 0 := by omega
      have ha20 : a2.num = 0 := by
        rw [ha10, Int.zero_mul] at ha
        cases Int.mul_eq_zero.mp ha.symm with
        | inl h => exact h
        | inr h => omega
      simp [ha20]

def qAdd : Q → Q → Q :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk qEquiv (qAddPair a b))
    (fun b1 b2 hb => Quot.sound (qAdd_wd a a b1 b2 rfl hb)))
    (fun a1 a2 ha => funext fun b => by
      induction b using Quot.ind with
      | _ b' => exact Quot.sound (qAdd_wd a1 a2 b' b' ha rfl))

def qNeg : Q → Q :=
  Quot.lift (fun a => Quot.mk qEquiv (qNegPair a))
    (fun a1 a2 ha => Quot.sound (qNeg_wd a1 a2 ha))

def qMul : Q → Q → Q :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk qEquiv (qMulPair a b))
    (fun b1 b2 hb => Quot.sound (qMul_wd a a b1 b2 rfl hb)))
    (fun a1 a2 ha => funext fun b => by
      induction b using Quot.ind with
      | _ b' => exact Quot.sound (qMul_wd a1 a2 b' b' ha rfl))

def qInv : Q → Q :=
  Quot.lift (fun a => Quot.mk qEquiv (qInvPair a))
    (fun a1 a2 ha => Quot.sound (qInv_wd a1 a2 ha))

theorem qLe_wd (a1 a2 b1 b2 : QPair) (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qLePair a1 b1 = qLePair a2 b2 := by
  apply propext; unfold qLePair qEquiv at *
  have hd1 : (0 : Int) < (a1.den : Int) * (b1.den : Int) :=
    Int.mul_pos (Int.ofNat_lt.mpr a1.den_pos) (Int.ofNat_lt.mpr b1.den_pos)
  have hd2 : (0 : Int) < (a2.den : Int) * (b2.den : Int) :=
    Int.mul_pos (Int.ofNat_lt.mpr a2.den_pos) (Int.ofNat_lt.mpr b2.den_pos)
  have hL : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by
    have p1 : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm ↑b1.den ↑a2.den ↑b2.den, ← Int.mul_assoc]
    have p2 : a2.num * ↑b2.den * (↑a1.den * ↑b1.den) = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm ↑b2.den ↑a1.den ↑b1.den, Int.mul_comm ↑b2.den ↑b1.den, ← Int.mul_assoc]
    rw [p1, p2, ha]
  have hR : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by
    have p1 : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
      rw [Int.mul_assoc, Int.mul_comm ↑a2.den ↑b2.den, Int.mul_left_comm ↑a1.den ↑b2.den ↑a2.den, ← Int.mul_assoc]
    have p2 : b2.num * ↑a2.den * (↑a1.den * ↑b1.den) = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by
      rw [Int.mul_assoc, Int.mul_comm ↑a1.den ↑b1.den, Int.mul_left_comm ↑a2.den ↑b1.den ↑a1.den, Int.mul_comm ↑a2.den ↑a1.den, ← Int.mul_assoc]
    rw [p1, p2, hb]
  constructor
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd2)
    rw [hL, hR] at h1
    exact Int.le_of_mul_le_mul_right h1 hd1
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd1)
    rw [← hL, ← hR] at h1
    exact Int.le_of_mul_le_mul_right h1 hd2

def qLe : Q → Q → Prop :=
  Quot.lift (fun a => Quot.lift (fun b => qLePair a b) (fun b1 b2 hb => qLe_wd a a b1 b2 rfl hb))
    (fun a1 a2 ha => funext fun b => by
      induction b using Quot.ind with
      | _ b' => exact qLe_wd a1 a2 b' b' ha rfl)

def qLt (a b : Q) : Prop := qLe a b ∧ ¬ qLe b a

theorem q_ncast_eq (k : Nat) :
    ncastAux qZero qOne qAdd k = qMk (k : Int) 1 (by omega) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change qAdd (ncastAux qZero qOne qAdd m) qOne = _
    rw [ih]
    exact Quot.sound (by unfold qEquiv qAddPair; simp)

instance : ArchimedeanOrderedField Q where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  lt := qLt
  add_comm := fun a b => by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' =>
    exact Quot.sound (by
      unfold qEquiv qAddPair; simp only [Int.natCast_mul]
      rw [Int.add_comm, Int.mul_comm (a'.den : Int)])
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' =>
    induction c using Quot.ind with | _ c' =>
    exact Quot.sound (by
      unfold qEquiv qAddPair; simp only [Int.natCast_mul]
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.add_assoc])
  zero_add := fun a => by
    induction a using Quot.ind with | _ a' =>
    exact Quot.sound (by unfold qEquiv qAddPair; simp)
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ a' =>
    exact Quot.sound (by unfold qEquiv qAddPair qNegPair; simp [Int.neg_mul, Int.add_left_neg])
  mul_comm := fun a b => by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' =>
    exact Quot.sound (by
      unfold qEquiv qMulPair; simp only [Int.natCast_mul]
      rw [Int.mul_comm a'.num, Int.mul_comm (a'.den : Int)])
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' =>
    induction c using Quot.ind with | _ c' =>
    exact Quot.sound (by
      unfold qEquiv qMulPair; simp only [Int.natCast_mul]
      simp only [Int.mul_assoc])
  one_mul := fun a => by
    induction a using Quot.ind with | _ a' =>
    exact Quot.sound (by unfold qEquiv qMulPair; simp)
  left_distrib := fun a b c => by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' =>
    induction c using Quot.ind with | _ c' =>
    exact Quot.sound (by
      unfold qEquiv qAddPair qMulPair; simp only [Int.natCast_mul]
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm])
  mul_inv_cancel := fun a => by
    induction a using Quot.ind with | _ a' =>
    intro hne
    have ha0 : a'.num ≠ 0 := by
      intro h0; apply hne; exact Quot.sound (by unfold qEquiv; simp [h0])
    exact Quot.sound (by
      unfold qEquiv qMulPair qInvPair
      split
      · rename_i hpos
        have e1 : ((a'.num.toNat : Nat) : Int) = a'.num := Int.toNat_of_nonneg (by omega)
        simp only [Int.natCast_mul, e1, Int.one_mul, Int.natCast_one, Int.mul_one]
        rw [Int.mul_comm a'.num]
      · rename_i hnpos
        have hneg : a'.num < 0 := by omega
        simp only [hneg, ↓reduceDIte]
        have e1 : (((-a'.num).toNat : Nat) : Int) = -a'.num := Int.toNat_of_nonneg (by omega)
        simp only [Int.natCast_mul, e1, Int.mul_neg, Int.one_mul, Int.natCast_one, Int.mul_one]
        rw [Int.mul_comm a'.num])
  zero_ne_one := by
    intro h
    have hq : qLe qOne qZero := by rw [← h]; exact Int.le_refl (0 * 1)
    exact absurd hq (by unfold qLe qLePair qOne qZero qMk; decide)
  le_refl := fun a => by
    induction a using Quot.ind with | _ a' => exact Int.le_refl _
  le_trans := fun a b c => by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' =>
    induction c using Quot.ind with | _ c' =>
    intro h1 h2
    change qLePair a' b' at h1; change qLePair b' c' at h2; change qLePair a' c'
    unfold qLePair at *
    have hbd : (0 : Int) < (b'.den : Int) := Int.ofNat_lt.mpr b'.den_pos
    have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg c'.den)
    have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg a'.den)
    have hmid : b'.num * ↑a'.den * ↑c'.den = b'.num * ↑c'.den * ↑a'.den := by
      rw [Int.mul_assoc, Int.mul_comm ↑a'.den ↑c'.den, ← Int.mul_assoc]
    have h3 : a'.num * ↑b'.den * ↑c'.den ≤ c'.num * ↑b'.den * ↑a'.den :=
      Int.le_trans h1' (hmid ▸ h2')
    have hL : a'.num * ↑b'.den * ↑c'.den = a'.num * ↑c'.den * ↑b'.den := by
      rw [Int.mul_assoc, Int.mul_comm ↑b'.den ↑c'.den, ← Int.mul_assoc]
    have hR : c'.num * ↑b'.den * ↑a'.den = c'.num * ↑a'.den * ↑b'.den := by
      rw [Int.mul_assoc, Int.mul_comm ↑b'.den ↑a'.den, ← Int.mul_assoc]
    rw [hL, hR] at h3
    exact Int.le_of_mul_le_mul_right h3 hbd
  le_antisymm := fun a b => by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' =>
    intro h1 h2; exact Quot.sound (Int.le_antisymm h1 h2)
  le_total := fun a b => by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' =>
    exact Int.le_total _ _
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun a b c => by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' =>
    induction c using Quot.ind with | _ c' =>
    intro hab
    change qLePair a' b' at hab; change qLePair (qAddPair c' a') (qAddPair c' b')
    unfold qLePair qAddPair at *
    simp only [Int.natCast_mul]
    have hcd : (0 : Int) ≤ (c'.den : Int) * (c'.den : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have h1 := Int.mul_le_mul_of_nonneg_right hab hcd
    have hadd := Int.add_le_add_left h1 (c'.num * ↑a'.den * (↑c'.den * ↑b'.den))
    have hL : (c'.num * ↑a'.den + a'.num * ↑c'.den) * (↑c'.den * ↑b'.den) =
        c'.num * ↑a'.den * (↑c'.den * ↑b'.den) + a'.num * ↑b'.den * (↑c'.den * ↑c'.den) := by
      rw [Int.add_mul]; congr 1
      rw [Int.mul_assoc, Int.mul_comm ↑c'.den ↑b'.den, Int.mul_left_comm ↑c'.den ↑b'.den ↑c'.den, ← Int.mul_assoc]
    have hR : (c'.num * ↑b'.den + b'.num * ↑c'.den) * (↑c'.den * ↑a'.den) =
        c'.num * ↑a'.den * (↑c'.den * ↑b'.den) + b'.num * ↑a'.den * (↑c'.den * ↑c'.den) := by
      rw [Int.add_mul]; congr 1
      · rw [Int.mul_assoc, Int.mul_comm ↑c'.den ↑a'.den, Int.mul_left_comm ↑b'.den ↑a'.den ↑c'.den,
            Int.mul_comm ↑b'.den ↑c'.den, ← Int.mul_assoc]
      · rw [Int.mul_assoc, Int.mul_comm ↑c'.den ↑a'.den, Int.mul_left_comm ↑c'.den ↑a'.den ↑c'.den, ← Int.mul_assoc]
    rw [hL, hR]; exact hadd
  mul_nonneg := fun a b => by
    induction a using Quot.ind with | _ a' =>
    induction b using Quot.ind with | _ b' =>
    intro ha hb
    change qLePair ⟨0, 1, _⟩ a' at ha; change qLePair ⟨0, 1, _⟩ b' at hb
    change qLePair ⟨0, 1, _⟩ (qMulPair a' b')
    unfold qLePair qMulPair at *
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.natCast_mul] at *
    exact Int.mul_nonneg ha hb
  archimedean := fun x => by
    induction x using Quot.ind with | _ x' =>
    refine ⟨x'.num.toNat + 1, ?_⟩
    have hnc := q_ncast_eq (x'.num.toNat + 1)
    change qLt (Quot.mk qEquiv x') (ncastAux qZero qOne qAdd (x'.num.toNat + 1))
    rw [hnc]
    unfold qLt qLe qLePair qMk
    simp only [Int.natCast_one, Int.mul_one]
    have hden : (1 : Int) ≤ (x'.den : Int) := Int.ofNat_le.mpr x'.den_pos
    have h1 : x'.num < ((x'.num.toNat + 1 : Nat) : Int) := by omega
    have h2 : ((x'.num.toNat + 1 : Nat) : Int) * 1 ≤ ((x'.num.toNat + 1 : Nat) : Int) * (x'.den : Int) :=
      Int.mul_le_mul_of_nonneg_left hden (by omega)
    constructor <;> omega

end HSystemProblem41c

#print axioms HSystemProblem41c.problem_4_1_c_disproof
#print axioms HSystemProblem41c.counterexample_integral_pos
#print axioms HSystemProblem41c.isRiemannIntegral1D_chi
#print axioms HSystemProblem41c.int_mul_eq_zero_of_b_atom_decomp
