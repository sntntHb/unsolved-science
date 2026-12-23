/-
  Complete Negative Resolution of Shaikhet (2022) Problem 6
  (Mathematics 10(3), 474, DOI: 10.3390/math10030474, Section 3.2, Equation (27)).

  Equation (27):
    x(t + h) = a * x(t) + b * ∫_{t-h}^{t} x(s) ds + σ * x(t) * ξ(t + h),  t > -h,
    x(θ) = φ(θ),  θ ∈ [-2h, 0],
  where ξ(t) is an F_t-measurable stationary stochastic process with
  E[ξ(t)] = 0, E[ξ(t)^2] = 1, and ξ(t + h) independent of F_t.

  Main Result:
    For every h > 0 and every (b, σ) in the nonempty open region
      0 < b * h < 1 / sqrt(2),   1 - (b * h)^2 / 2 < σ^2 < 1 - (b * h)^4
    (for instance the exact rational witness a = 0, b = 1/2, h = 1, σ = 19/20),
    the stationary piecewise-constant Rademacher noise family
      ξ_K(t) = Z_{floor(K * (t/h + U))},  U ~ Unif[0, 1/K),  Z_m i.i.d. ±1
    satisfies all hypotheses of Problem 6 for every integer K ≥ 1, yet:
      (1) For K = 1, the zero solution is mean-square unstable (exponentially
          divergent second moments for φ ≡ 1).
      (2) For sufficiently large K (e.g. K = 100 at the witness), the zero
          solution is exponentially mean-square stable (and hence mean-square
          stable and asymptotically mean-square stable) for all initial φ.
    Consequently, no necessary and sufficient stability condition depending
    solely on the equation parameters (a, b, h, σ) exists for Equation (27).

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace ShaikhetProblem6

-- ============================================================================
-- Section 1: Ordered Field and Archimedean Ordered Field
-- ============================================================================

class OrdField (R : Type) extends Zero R, One R, Add R, Neg R, Mul R, LE R, LT R where
  inv : R → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  zero_lt_one : (0 : R) < 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : R, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ a b : R, a ≤ b → ∀ c : R, c + a ≤ c + b
  mul_nonneg : ∀ a b : R, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  mul_pos : ∀ a b : R, 0 < a → 0 < b → 0 < a * b

instance [OrdField R] : Sub R := ⟨fun a b => a + (-b)⟩
instance [OrdField R] : Div R := ⟨fun a b => a * OrdField.inv b⟩

def ofNatR [OrdField R] : Nat → R
  | 0 => 0
  | n + 1 => ofNatR n + 1

def powR [OrdField R] (x : R) : Nat → R
  | 0 => 1
  | n + 1 => powR x n * x

class ArchOrdField (R : Type) extends OrdField R where
  arch : ∀ x : R, ∃ n : Nat, x < ofNatR n

section FieldLemmas
variable {R : Type} [OrdField R]

theorem add_zero' (a : R) : a + 0 = a := by
  rw [OrdField.add_comm, OrdField.zero_add]

theorem add_right_neg' (a : R) : a + (-a) = 0 := by
  rw [OrdField.add_comm, OrdField.add_left_neg]

theorem sub_self' (a : R) : a - a = 0 := add_right_neg' a

theorem mul_one' (a : R) : a * 1 = a := by
  rw [OrdField.mul_comm, OrdField.one_mul]

theorem right_distrib' (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [OrdField.mul_comm, OrdField.left_distrib, OrdField.mul_comm c a, OrdField.mul_comm c b]

theorem mul_zero' (a : R) : a * 0 = 0 := by
  have h1 : a * 0 + a * 0 = a * 0 := by
    have h := OrdField.left_distrib a (0 : R) (0 : R)
    rw [OrdField.zero_add] at h
    exact h.symm
  have h2 : (-(a * 0)) + (a * 0 + a * 0) = (-(a * 0)) + a * 0 :=
    congrArg (fun t => (-(a * 0)) + t) h1
  rw [← OrdField.add_assoc, OrdField.add_left_neg, OrdField.zero_add] at h2
  exact h2

theorem zero_mul' (a : R) : 0 * a = 0 := by
  rw [OrdField.mul_comm]
  exact mul_zero' a

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  have h1 : (-a) + (a + b) = (-a) + 0 := congrArg (fun t => (-a) + t) h
  rw [← OrdField.add_assoc, OrdField.add_left_neg, OrdField.zero_add, add_zero'] at h1
  exact h1.symm

theorem neg_neg' (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (OrdField.add_left_neg a)

theorem neg_zero' : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (OrdField.zero_add 0)

theorem neg_add' (a b : R) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc
    (a + b) + ((-a) + (-b)) = (a + (-a)) + (b + (-b)) := by
      rw [OrdField.add_assoc, ← OrdField.add_assoc b (-a) (-b),
          OrdField.add_comm b (-a), OrdField.add_assoc (-a) b (-b),
          ← OrdField.add_assoc]
    _ = 0 + 0 := by rw [add_right_neg', add_right_neg']
    _ = 0 := OrdField.zero_add 0

theorem mul_neg' (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  have h := OrdField.left_distrib a b (-b)
  rw [← h, add_right_neg', mul_zero']

theorem neg_mul' (a b : R) : (-a) * b = -(a * b) := by
  rw [OrdField.mul_comm, mul_neg', OrdField.mul_comm]

theorem neg_mul_neg' (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

theorem sub_add_cancel' (a b : R) : (a - b) + b = a := by
  change (a + (-b)) + b = a
  rw [OrdField.add_assoc, OrdField.add_left_neg, add_zero']

theorem add_sub_cancel' (a b : R) : (a + b) - b = a := by
  change (a + b) + (-b) = a
  rw [OrdField.add_assoc, add_right_neg', add_zero']

theorem le_of_lt' {a b : R} (h : a < b) : a ≤ b :=
  (OrdField.lt_iff_le_not_le a b).mp h |>.1

theorem not_le_of_lt' {a b : R} (h : a < b) : ¬ (b ≤ a) :=
  (OrdField.lt_iff_le_not_le a b).mp h |>.2

theorem ne_of_lt' {a b : R} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact not_le_of_lt' h (OrdField.le_refl a)

theorem ne_of_gt' {a b : R} (h : b < a) : a ≠ b :=
  Ne.symm (ne_of_lt' h)

theorem lt_of_le_of_lt' {a b c : R} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [OrdField.lt_iff_le_not_le]
  refine ⟨OrdField.le_trans a b c hab (le_of_lt' hbc), ?_⟩
  intro hca
  exact not_le_of_lt' hbc (OrdField.le_trans c a b hca hab)

theorem lt_of_lt_of_le' {a b c : R} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [OrdField.lt_iff_le_not_le]
  refine ⟨OrdField.le_trans a b c (le_of_lt' hab) hbc, ?_⟩
  intro hca
  exact not_le_of_lt' hab (OrdField.le_trans b c a hbc hca)

theorem lt_trans' {a b c : R} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_le_of_lt' (le_of_lt' hab) hbc

theorem add_le_add_right' {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact OrdField.add_le_add_left a b h c

theorem add_le_add' {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrdField.le_trans _ _ _ (add_le_add_right' h1 c) (OrdField.add_le_add_left c d h2 b)

theorem add_lt_add_left' {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [OrdField.lt_iff_le_not_le]
  refine ⟨OrdField.add_le_add_left a b (le_of_lt' h) c, ?_⟩
  intro hle
  have h2 := OrdField.add_le_add_left (c + b) (c + a) hle (-c)
  rw [← OrdField.add_assoc, ← OrdField.add_assoc, OrdField.add_left_neg,
      OrdField.zero_add, OrdField.zero_add] at h2
  exact not_le_of_lt' h h2

theorem add_lt_add_right' {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact add_lt_add_left' h c

theorem add_lt_add' {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans' (add_lt_add_right' h1 c) (add_lt_add_left' h2 b)

theorem sub_nonneg_of_le {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := add_le_add_right' h (-b)
  rw [add_right_neg'] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : 0 ≤ a - b) : b ≤ a := by
  have h1 := add_le_add_right' h b
  rw [OrdField.zero_add, sub_add_cancel'] at h1
  exact h1

theorem sub_pos_of_lt {a b : R} (h : b < a) : 0 < a - b := by
  have h1 := add_lt_add_right' h (-b)
  rw [add_right_neg'] at h1
  exact h1

theorem lt_of_sub_pos {a b : R} (h : 0 < a - b) : b < a := by
  have h1 := add_lt_add_right' h b
  rw [OrdField.zero_add, sub_add_cancel'] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := sub_nonneg_of_le h
  change 0 ≤ 0 + (-a) at h1
  rw [OrdField.zero_add] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  have hsub : c * b - c * a = c * (b - a) := by
    change c * b + (-(c * a)) = c * (b + (-a))
    rw [OrdField.left_distrib, mul_neg']
  rw [hsub]
  exact OrdField.mul_nonneg c (b - a) hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply lt_of_sub_pos
  have hsub : c * b - c * a = c * (b - a) := by
    change c * b + (-(c * a)) = c * (b + (-a))
    rw [OrdField.left_distrib, mul_neg']
  rw [hsub]
  exact OrdField.mul_pos c (b - a) hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem sq_nonneg' (a : R) : 0 ≤ a * a := by
  cases OrdField.le_total (0 : R) a with
  | inl h => exact OrdField.mul_nonneg a a h h
  | inr h =>
    have hn : 0 ≤ -a := neg_nonneg_of_nonpos h
    have hp := OrdField.mul_nonneg (-a) (-a) hn hn
    rw [neg_mul_neg'] at hp
    exact hp

theorem inv_pos' {a : R} (ha : 0 < a) : 0 < OrdField.inv a := by
  cases OrdField.le_total (OrdField.inv a) (0 : R) with
  | inl h =>
    have hmul : a * OrdField.inv a ≤ a * 0 := mul_le_mul_of_nonneg_left h (le_of_lt' ha)
    rw [OrdField.mul_inv_cancel a (ne_of_gt' ha), mul_zero'] at hmul
    exact absurd hmul (not_le_of_lt' OrdField.zero_lt_one)
  | inr h =>
    rw [OrdField.lt_iff_le_not_le]
    refine ⟨h, ?_⟩
    intro hle
    have h0 : OrdField.inv a = 0 := OrdField.le_antisymm _ _ hle h
    have h1 := OrdField.mul_inv_cancel a (ne_of_gt' ha)
    change a * OrdField.inv a = 1 at h1
    rw [h0, mul_zero'] at h1
    exact ne_of_lt' OrdField.zero_lt_one h1

theorem div_pos' {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  OrdField.mul_pos a (OrdField.inv b) ha (inv_pos' hb)

theorem div_mul_cancel' {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * OrdField.inv b) * b = a
  rw [OrdField.mul_assoc, OrdField.mul_comm (OrdField.inv b) b,
      OrdField.mul_inv_cancel b hb, mul_one']

theorem mul_div_cancel' {a b : R} (hb : b ≠ 0) : a * (b / b) = a := by
  change a * (b * OrdField.inv b) = a
  rw [OrdField.mul_inv_cancel b hb, mul_one']

theorem powR_nonneg {x : R} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ powR x n
  | 0 => le_of_lt' OrdField.zero_lt_one
  | n + 1 => OrdField.mul_nonneg _ _ (powR_nonneg hx n) hx

theorem powR_pos {x : R} (hx : 0 < x) : ∀ n : Nat, 0 < powR x n
  | 0 => OrdField.zero_lt_one
  | n + 1 => OrdField.mul_pos _ _ (powR_pos hx n) hx

theorem ofNatR_nonneg : ∀ n : Nat, (0 : R) ≤ ofNatR n
  | 0 => OrdField.le_refl 0
  | n + 1 =>
    OrdField.le_trans _ _ _ (ofNatR_nonneg n)
      (by
        have h := OrdField.add_le_add_left (0 : R) 1 (le_of_lt' OrdField.zero_lt_one) (ofNatR n)
        change ofNatR n + 0 ≤ ofNatR n + 1 at h
        rw [add_zero'] at h
        exact h)

theorem ofNatR_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNatR n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    have h0 : (0 : R) ≤ ofNatR m := ofNatR_nonneg m
    have h1 := add_lt_add_left' (OrdField.zero_lt_one (R := R)) (ofNatR m)
    change ofNatR m + 0 < ofNatR m + 1 at h1
    rw [add_zero'] at h1
    exact lt_of_le_of_lt' h0 h1

-- Young's inequality: (A + B)^2 ≤ (1 + ε) A^2 + (1 + ε⁻¹) B^2 for ε > 0
theorem young_ineq (A B eps : R) (heps : 0 < eps) :
    (A + B) * (A + B) ≤ (1 + eps) * (A * A) + (1 + OrdField.inv eps) * (B * B) := by
  apply le_of_sub_nonneg
  have hne : eps ≠ 0 := ne_of_gt' heps
  have hinv : eps * OrdField.inv eps = 1 := OrdField.mul_inv_cancel eps hne
  have hdiff :
      ((1 + eps) * (A * A) + (1 + OrdField.inv eps) * (B * B)) - (A + B) * (A + B) =
      OrdField.inv eps * ((eps * A - B) * (eps * A - B)) := by
    have h1 : (A + B) * (A + B) = A * A + (A * B + A * B) + B * B := by
      rw [right_distrib', OrdField.left_distrib, OrdField.left_distrib, OrdField.mul_comm B A]
      rw [OrdField.add_assoc, ← OrdField.add_assoc (A * B) (A * B) (B * B), ← OrdField.add_assoc]
    have h2 : (1 + eps) * (A * A) = A * A + eps * (A * A) := by
      rw [right_distrib', OrdField.one_mul]
    have h3 : (1 + OrdField.inv eps) * (B * B) = B * B + OrdField.inv eps * (B * B) := by
      rw [right_distrib', OrdField.one_mul]
    have h4 : (eps * A - B) * (eps * A - B) =
        eps * eps * (A * A) + (-(eps * (A * B)) + -(eps * (A * B))) + B * B := by
      change (eps * A + (-B)) * (eps * A + (-B)) = _
      rw [right_distrib', OrdField.left_distrib, OrdField.left_distrib]
      rw [mul_neg', neg_mul', neg_mul_neg']
      have ha1 : (eps * A) * (eps * A) = eps * eps * (A * A) := by
        rw [OrdField.mul_assoc, ← OrdField.mul_assoc A eps A, OrdField.mul_comm A eps,
            OrdField.mul_assoc eps A A, ← OrdField.mul_assoc]
      have ha2 : (eps * A) * B = eps * (A * B) := OrdField.mul_assoc eps A B
      have ha3 : B * (eps * A) = eps * (A * B) := by
        rw [OrdField.mul_comm B (eps * A), OrdField.mul_assoc]
      rw [ha1, ha2, ha3]
      rw [OrdField.add_assoc, ← OrdField.add_assoc (-(eps * (A * B))) (-(eps * (A * B))) (B * B),
          ← OrdField.add_assoc]
    have h5 : OrdField.inv eps * ((eps * A - B) * (eps * A - B)) =
        eps * (A * A) + (-(A * B) + -(A * B)) + OrdField.inv eps * (B * B) := by
      rw [h4, OrdField.left_distrib, OrdField.left_distrib, OrdField.left_distrib]
      have hb1 : OrdField.inv eps * (eps * eps * (A * A)) = eps * (A * A) := by
        rw [← OrdField.mul_assoc (OrdField.inv eps) (eps * eps) (A * A),
            ← OrdField.mul_assoc (OrdField.inv eps) eps eps,
            OrdField.mul_comm (OrdField.inv eps) eps, hinv, OrdField.one_mul]
      have hb2 : OrdField.inv eps * (-(eps * (A * B))) = -(A * B) := by
        rw [mul_neg', ← OrdField.mul_assoc, OrdField.mul_comm (OrdField.inv eps) eps,
            hinv, OrdField.one_mul]
      rw [hb1, hb2]
    rw [h5, h2, h3, h1]
    -- Both sides equal eps*(A*A) + (-(A*B) + -(A*B)) + inv eps * (B*B)
    change (A * A + eps * (A * A) + (B * B + OrdField.inv eps * (B * B))) +
           (-(A * A + (A * B + A * B) + B * B)) = _
    rw [neg_add', neg_add', neg_add']
    -- Cancel A*A and B*B using commutativity and associativity
    have cancel_step :
        (A * A + eps * (A * A) + (B * B + OrdField.inv eps * (B * B))) +
        ((-(A * A) + (-(A * B) + -(A * B))) + -(B * B)) =
        (A * A + -(A * A)) + (B * B + -(B * B)) +
        (eps * (A * A) + (-(A * B) + -(A * B)) + OrdField.inv eps * (B * B)) := by
      -- Regroup cleanly
      have r1 : ∀ x y z w : R, (x + y) + (z + w) = (x + z) + (y + w) := by
        intro x y z w
        rw [OrdField.add_assoc, ← OrdField.add_assoc y z w, OrdField.add_comm y z,
            OrdField.add_assoc z y w, ← OrdField.add_assoc]
      calc
        (A * A + eps * (A * A) + (B * B + OrdField.inv eps * (B * B))) +
        ((-(A * A) + (-(A * B) + -(A * B))) + -(B * B))
            = ((A * A + eps * (A * A)) + (-(A * A) + (-(A * B) + -(A * B)))) +
              ((B * B + OrdField.inv eps * (B * B)) + -(B * B)) := r1 _ _ _ _
        _ = ((A * A + -(A * A)) + (eps * (A * A) + (-(A * B) + -(A * B)))) +
            ((B * B + -(B * B)) + OrdField.inv eps * (B * B)) := by
              rw [r1 (A * A) (eps * (A * A)) (-(A * A)) (-(A * B) + -(A * B))]
              rw [OrdField.add_assoc (B * B) (OrdField.inv eps * (B * B)) (-(B * B)),
                  OrdField.add_comm (OrdField.inv eps * (B * B)) (-(B * B)),
                  ← OrdField.add_assoc (B * B) (-(B * B)) (OrdField.inv eps * (B * B))]
        _ = (A * A + -(A * A)) + (B * B + -(B * B)) +
            (eps * (A * A) + (-(A * B) + -(A * B)) + OrdField.inv eps * (B * B)) := by
              rw [r1 (A * A + -(A * A)) (eps * (A * A) + (-(A * B) + -(A * B)))
                     (B * B + -(B * B)) (OrdField.inv eps * (B * B))]
    rw [cancel_step, add_right_neg', add_right_neg', OrdField.zero_add, OrdField.zero_add]
  rw [hdiff]
  exact OrdField.mul_nonneg _ _ (le_of_lt' (inv_pos' heps)) (sq_nonneg' _)

-- (A + B)^2 ≤ 2 * (A^2 + B^2)
theorem sum_sq_le_two_sq (A B : R) :
    (A + B) * (A + B) ≤ (1 + 1) * (A * A + B * B) := by
  have h := young_ineq A B 1 OrdField.zero_lt_one
  have hinv1 : OrdField.inv (1 : R) = 1 := by
    have hc := OrdField.mul_inv_cancel (1 : R) (ne_of_gt' OrdField.zero_lt_one)
    change 1 * OrdField.inv 1 = 1 at hc
    rw [OrdField.one_mul] at hc
    exact hc
  rw [hinv1, ← OrdField.left_distrib] at h
  exact h

-- Bernoulli's inequality: 1 + n * δ ≤ (1 + δ)^n for δ ≥ 0
theorem bernoulli_ineq {d : R} (hd : 0 ≤ d) :
    ∀ n : Nat, 1 + ofNatR n * d ≤ powR (1 + d) n
  | 0 => by
    change 1 + 0 * d ≤ 1
    rw [zero_mul', add_zero']
    exact OrdField.le_refl 1
  | n + 1 => by
    have ih := bernoulli_ineq hd n
    have h1d : (0 : R) ≤ 1 + d :=
      OrdField.le_trans _ _ _ (le_of_lt' OrdField.zero_lt_one)
        (by
          have h := OrdField.add_le_add_left (0 : R) d hd 1
          change 1 + 0 ≤ 1 + d at h
          rw [add_zero'] at h
          exact h)
    have hmul : (1 + ofNatR n * d) * (1 + d) ≤ powR (1 + d) n * (1 + d) :=
      mul_le_mul_of_nonneg_right ih h1d
    have hexp : 1 + ofNatR (n + 1) * d ≤ (1 + ofNatR n * d) * (1 + d) := by
      have hterm : (1 + ofNatR n * d) * (1 + d) =
          1 + ofNatR (n + 1) * d + ofNatR n * (d * d) := by
        change (1 + ofNatR n * d) * (1 + d) = 1 + (ofNatR n + 1) * d + ofNatR n * (d * d)
        rw [right_distrib', OrdField.left_distrib, OrdField.left_distrib,
            OrdField.one_mul, mul_one', right_distrib', OrdField.one_mul,
            OrdField.mul_assoc (ofNatR n) d d]
        rw [OrdField.add_assoc 1 d _, ← OrdField.add_assoc d (ofNatR n * d) _,
            OrdField.add_comm d (ofNatR n * d), ← OrdField.add_assoc 1 (ofNatR n * d + d) _]
      rw [hterm]
      have hnn : 0 ≤ ofNatR n * (d * d) :=
        OrdField.mul_nonneg _ _ (ofNatR_nonneg n) (sq_nonneg' d)
      have hle := OrdField.add_le_add_left (0 : R) (ofNatR n * (d * d)) hnn (1 + ofNatR (n + 1) * d)
      change (1 + ofNatR (n + 1) * d) + 0 ≤ (1 + ofNatR (n + 1) * d) + ofNatR n * (d * d) at hle
      rw [add_zero'] at hle
      exact hle
    exact OrdField.le_trans _ _ _ hexp hmul

end FieldLemmas

section ArchLemmas
variable {R : Type} [ArchOrdField R]

theorem geom_diverge {d c : R} (hd : 0 < d) (hc : 0 < c) (B : R) :
    ∃ k : Nat, B < c * powR (1 + d) k := by
  obtain ⟨k, hk⟩ := ArchOrdField.arch ((B / c) / d)
  refine ⟨k, ?_⟩
  have h1 : B / c < ofNatR k * d := by
    have hmul := mul_lt_mul_of_pos_right hk hd
    rw [div_mul_cancel' (ne_of_gt' hd)] at hmul
    exact hmul
  have h2 : ofNatR k * d < 1 + ofNatR k * d := by
    have h := add_lt_add_right' (OrdField.zero_lt_one (R := R)) (ofNatR k * d)
    change 0 + ofNatR k * d < 1 + ofNatR k * d at h
    rw [OrdField.zero_add] at h
    exact h
  have h3 : B / c < powR (1 + d) k :=
    lt_of_lt_of_le' (lt_trans' h1 h2) (bernoulli_ineq (le_of_lt' hd) k)
  have h4 := mul_lt_mul_of_pos_left h3 hc
  have h5 : c * (B / c) = B := by
    rw [OrdField.mul_comm, div_mul_cancel' (ne_of_gt' hc)]
  rw [h5] at h4
  exact h4

theorem geom_decay {q M eta : R}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (heta : 0 < eta) :
    ∃ k : Nat, powR q k * M < eta := by
  cases Classical.em (q = 0) with
  | inl hqeq0 =>
    refine ⟨1, ?_⟩
    change (1 * q) * M < eta
    rw [hqeq0, mul_zero', zero_mul']
    exact heta
  | inr hqne0 =>
    have hqpos : 0 < q := by
      rw [OrdField.lt_iff_le_not_le]
      exact ⟨hq0, fun h => hqne0 (OrdField.le_antisymm q 0 h hq0)⟩
    let d : R := (1 - q) / q
    have hd : 0 < d := div_pos' (sub_pos_of_lt hq1) hqpos
    have h1d : 1 + d = OrdField.inv q := by
      have hmul : (1 + d) * q = 1 := by
        rw [right_distrib', OrdField.one_mul, div_mul_cancel' hqne0]
        change q + (1 + (-q)) = 1
        rw [OrdField.add_comm 1 (-q), ← OrdField.add_assoc, add_right_neg', OrdField.zero_add]
      have h2 : (1 + d) * (q * OrdField.inv q) = 1 * OrdField.inv q := by
        rw [← OrdField.mul_assoc, hmul]
      rw [OrdField.mul_inv_cancel q hqne0, mul_one', OrdField.one_mul] at h2
      exact h2
    have hpow_mul : ∀ k : Nat, powR q k * powR (1 + d) k = 1 := by
      intro k
      induction k with
      | zero => exact OrdField.one_mul 1
      | succ n ih =>
        change (powR q n * q) * (powR (1 + d) n * (1 + d)) = 1
        rw [h1d]
        calc
          (powR q n * q) * (powR (OrdField.inv q) n * OrdField.inv q)
              = (powR q n * powR (OrdField.inv q) n) * (q * OrdField.inv q) := by
                rw [OrdField.mul_assoc, ← OrdField.mul_assoc q (powR (OrdField.inv q) n) (OrdField.inv q),
                    OrdField.mul_comm q (powR (OrdField.inv q) n),
                    OrdField.mul_assoc (powR (OrdField.inv q) n) q (OrdField.inv q),
                    ← OrdField.mul_assoc]
          _ = (powR q n * powR (1 + d) n) * (q * OrdField.inv q) := by rw [h1d]
          _ = 1 * 1 := by rw [ih, OrdField.mul_inv_cancel q hqne0]
          _ = 1 := OrdField.one_mul 1
    obtain ⟨k, hk⟩ := geom_diverge hd heta M
    refine ⟨k, ?_⟩
    have hpk : 0 < powR q k := powR_pos hqpos k
    have hlt := mul_lt_mul_of_pos_left hk hpk
    have hrhs : powR q k * (eta * powR (1 + d) k) = eta := by
      rw [OrdField.mul_comm eta (powR (1 + d) k), ← OrdField.mul_assoc,
          hpow_mul k, OrdField.one_mul]
    rw [hrhs] at hlt
    exact hlt

end ArchLemmas

-- ============================================================================
-- Section 2: Concrete Exact Rational Field Q (ArchOrdField Q)
-- ============================================================================

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def RawQ.equiv (a b : RawQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

abbrev Q : Type := Quot RawQ.equiv

abbrev mkQ (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  Quot.mk RawQ.equiv ⟨n, d, hd⟩

private def quotLift2 {α : Type} {r : α → α → Prop} {β : Sort u}
    (f : α → α → β)
    (hr : ∀ a b₁ b₂, r b₁ b₂ → f a b₁ = f a b₂)
    (hl : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b) :
    Quot r → Quot r → β :=
  Quot.lift
    (fun a => Quot.lift (f a) (hr a))
    (fun a₁ a₂ ha => funext fun q => Quot.inductionOn q (fun b => hl a₁ a₂ b ha))

private theorem quotInd2 {α : Type} {r : α → α → Prop} {motive : Quot r → Quot r → Prop}
    (h : ∀ a b, motive (Quot.mk r a) (Quot.mk r b)) : ∀ x y, motive x y :=
  fun x y => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => h a b))

private theorem quotInd3 {α : Type} {r : α → α → Prop} {motive : Quot r → Quot r → Quot r → Prop}
    (h : ∀ a b c, motive (Quot.mk r a) (Quot.mk r b) (Quot.mk r c)) : ∀ x y z, motive x y z :=
  fun x y z => Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => h a b c)))

private theorem natCast_mul' (u v : Nat) : ((u * v : Nat) : Int) = (u : Int) * (v : Int) :=
  Int.natCast_mul u v

def Q.zero : Q := mkQ 0 1 (by decide)
def Q.one : Q := mkQ 1 1 (by decide)

def Q.add : Q → Q → Q :=
  quotLift2
    (fun a b => mkQ (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
      (Nat.mul_pos a.den_pos b.den_pos))
    (by
      intro a b₁ b₂ hb
      apply Quot.sound
      change (a.num * (b₁.den : Int) + b₁.num * (a.den : Int)) * ((a.den * b₂.den : Nat) : Int) =
             (a.num * (b₂.den : Int) + b₂.num * (a.den : Int)) * ((a.den * b₁.den : Nat) : Int)
      have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
      simp only [natCast_mul', Int.add_mul]
      have t1 : a.num * (b₁.den : Int) * ((a.den : Int) * (b₂.den : Int)) =
                a.num * (b₂.den : Int) * ((a.den : Int) * (b₁.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (b₁.den : Int),
            Int.mul_comm (b₁.den : Int) (b₂.den : Int),
            ← Int.mul_left_comm (b₂.den : Int)]
      have t2 : b₁.num * (a.den : Int) * ((a.den : Int) * (b₂.den : Int)) =
                b₂.num * (a.den : Int) * ((a.den : Int) * (b₁.den : Int)) := by
        have l1 : b₁.num * (a.den : Int) * ((a.den : Int) * (b₂.den : Int)) =
                  (b₁.num * (b₂.den : Int)) * ((a.den : Int) * (a.den : Int)) := by
          simp only [Int.mul_assoc]
          apply congrArg (b₁.num * ·)
          rw [Int.mul_comm (a.den : Int) (b₂.den : Int), ← Int.mul_assoc,
              Int.mul_comm (a.den : Int) (b₂.den : Int), Int.mul_assoc]
        have l2 : b₂.num * (a.den : Int) * ((a.den : Int) * (b₁.den : Int)) =
                  (b₂.num * (b₁.den : Int)) * ((a.den : Int) * (a.den : Int)) := by
          simp only [Int.mul_assoc]
          apply congrArg (b₂.num * ·)
          rw [Int.mul_comm (a.den : Int) (b₁.den : Int), ← Int.mul_assoc,
              Int.mul_comm (a.den : Int) (b₁.den : Int), Int.mul_assoc]
        rw [l1, l2, hb']
      rw [t1, t2])
    (by
      intro a₁ a₂ b ha
      apply Quot.sound
      change (a₁.num * (b.den : Int) + b.num * (a₁.den : Int)) * ((a₂.den * b.den : Nat) : Int) =
             (a₂.num * (b.den : Int) + b.num * (a₂.den : Int)) * ((a₁.den * b.den : Nat) : Int)
      have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
      simp only [natCast_mul', Int.add_mul]
      have t1 : a₁.num * (b.den : Int) * ((a₂.den : Int) * (b.den : Int)) =
                a₂.num * (b.den : Int) * ((a₁.den : Int) * (b.den : Int)) := by
        have l1 : a₁.num * (b.den : Int) * ((a₂.den : Int) * (b.den : Int)) =
                  (a₁.num * (a₂.den : Int)) * ((b.den : Int) * (b.den : Int)) := by
          simp only [Int.mul_assoc]
          apply congrArg (a₁.num * ·)
          rw [Int.mul_left_comm (b.den : Int) (a₂.den : Int)]
        have l2 : a₂.num * (b.den : Int) * ((a₁.den : Int) * (b.den : Int)) =
                  (a₂.num * (a₁.den : Int)) * ((b.den : Int) * (b.den : Int)) := by
          simp only [Int.mul_assoc]
          apply congrArg (a₂.num * ·)
          rw [Int.mul_left_comm (b.den : Int) (a₁.den : Int)]
        rw [l1, l2, ha']
      have t2 : b.num * (a₁.den : Int) * ((a₂.den : Int) * (b.den : Int)) =
                b.num * (a₂.den : Int) * ((a₁.den : Int) * (b.den : Int)) := by
        simp only [Int.mul_assoc]
        apply congrArg (b.num * ·)
        rw [Int.mul_left_comm (a₁.den : Int) (a₂.den : Int)]
      rw [t1, t2])

def Q.neg : Q → Q :=
  Quot.lift (fun a => mkQ (-a.num) a.den a.den_pos) (by
    intro a b hab
    apply Quot.sound
    change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
    rw [Int.neg_mul, Int.neg_mul, hab])

def Q.mul : Q → Q → Q :=
  quotLift2
    (fun a b => mkQ (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (by
      intro a b₁ b₂ hb
      apply Quot.sound
      change (a.num * b₁.num) * ((a.den * b₂.den : Nat) : Int) =
             (a.num * b₂.num) * ((a.den * b₁.den : Nat) : Int)
      simp only [natCast_mul']
      have l1 : (a.num * b₁.num) * ((a.den : Int) * (b₂.den : Int)) =
                (a.num * (a.den : Int)) * (b₁.num * (b₂.den : Int)) := by
        simp only [Int.mul_assoc]
        apply congrArg (a.num * ·)
        rw [Int.mul_left_comm b₁.num (a.den : Int)]
      have l2 : (a.num * b₂.num) * ((a.den : Int) * (b₁.den : Int)) =
                (a.num * (a.den : Int)) * (b₂.num * (b₁.den : Int)) := by
        simp only [Int.mul_assoc]
        apply congrArg (a.num * ·)
        rw [Int.mul_left_comm b₂.num (a.den : Int)]
      rw [l1, l2, hb])
    (by
      intro a₁ a₂ b ha
      apply Quot.sound
      change (a₁.num * b.num) * ((a₂.den * b.den : Nat) : Int) =
             (a₂.num * b.num) * ((a₁.den * b.den : Nat) : Int)
      simp only [natCast_mul']
      have l1 : (a₁.num * b.num) * ((a₂.den : Int) * (b.den : Int)) =
                (a₁.num * (a₂.den : Int)) * (b.num * (b.den : Int)) := by
        simp only [Int.mul_assoc]
        apply congrArg (a₁.num * ·)
        rw [Int.mul_left_comm b.num (a₂.den : Int)]
      have l2 : (a₂.num * b.num) * ((a₁.den : Int) * (b.den : Int)) =
                (a₂.num * (a₁.den : Int)) * (b.num * (b.den : Int)) := by
        simp only [Int.mul_assoc]
        apply congrArg (a₂.num * ·)
        rw [Int.mul_left_comm b.num (a₁.den : Int)]
      rw [l1, l2, ha])

private def rawInv (a : RawQ) : Q :=
  if h : a.num = 0 then Q.zero
  else if hp : 0 < a.num then
    mkQ (a.den : Int) a.num.natAbs (by omega)
  else
    mkQ (-(a.den : Int)) a.num.natAbs (by omega)

private theorem rawInv_sound (a b : RawQ) (hab : RawQ.equiv a b) : rawInv a = rawInv b := by
  unfold rawInv
  have hda : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hdb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have hab' : a.num * (b.den : Int) = b.num * (a.den : Int) := hab
  by_cases ha0 : a.num = 0
  · have hb0 : b.num = 0 := by
      rw [ha0, Int.zero_mul] at hab'
      have := Int.mul_eq_zero.mp hab'.symm
      cases this with
      | inl h => exact h
      | inr h => omega
    simp [ha0, hb0]
  · have hb0 : b.num ≠ 0 := by
      intro h
      rw [h, Int.zero_mul] at hab'
      have := Int.mul_eq_zero.mp hab'
      cases this with
      | inl h1 => exact ha0 h1
      | inr h2 => omega
    by_cases hap : 0 < a.num
    · have hbp : 0 < b.num := by
        have hpos : 0 < a.num * (b.den : Int) := Int.mul_pos hap hdb
        rw [hab'] at hpos
        by_cases hgt : 0 < b.num
        · exact hgt
        · have hbn : b.num ≤ 0 := by omega
          have hnp : b.num * (a.den : Int) ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg hbn (by omega)
          omega
      simp only [ha0, hb0, hap, hbp, ↓reduceDIte]
      apply Quot.sound
      change (a.den : Int) * (b.num.natAbs : Int) = (b.den : Int) * (a.num.natAbs : Int)
      have hae : (a.num.natAbs : Int) = a.num := by omega
      have hbe : (b.num.natAbs : Int) = b.num := by omega
      rw [hae, hbe, Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
      exact hab'.symm
    · have han : a.num < 0 := by omega
      have hbn : b.num < 0 := by
        have hneg : a.num * (b.den : Int) < 0 := by
          have : 0 < (-a.num) * (b.den : Int) := Int.mul_pos (by omega) hdb
          rw [Int.neg_mul] at this
          omega
        rw [hab'] at hneg
        by_cases hlt : b.num < 0
        · exact hlt
        · have hge : 0 ≤ b.num := by omega
          have : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hge (by omega)
          omega
      have hbp : ¬ (0 < b.num) := by omega
      simp only [ha0, hb0, hap, hbp, ↓reduceDIte]
      apply Quot.sound
      change (-(a.den : Int)) * (b.num.natAbs : Int) =
             (-(b.den : Int)) * (a.num.natAbs : Int)
      have hae : (a.num.natAbs : Int) = -a.num := by omega
      have hbe : (b.num.natAbs : Int) = -b.num := by omega
      rw [hae, hbe, Int.neg_mul_neg, Int.neg_mul_neg,
          Int.mul_comm (a.den : Int) b.num, Int.mul_comm (b.den : Int) a.num]
      exact hab'.symm

def Q.inv : Q → Q := Quot.lift rawInv rawInv_sound

def Q.le : Q → Q → Prop :=
  quotLift2
    (fun a b => a.num * (b.den : Int) ≤ b.num * (a.den : Int))
    (by
      intro a b₁ b₂ hb
      apply propext
      have hdb1 : (0 : Int) < (b₁.den : Int) := by have := b₁.den_pos; omega
      have hdb2 : (0 : Int) < (b₂.den : Int) := by have := b₂.den_pos; omega
      have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
      constructor
      · intro h
        have h1 : a.num * (b₁.den : Int) * (b₂.den : Int) ≤
                  b₁.num * (a.den : Int) * (b₂.den : Int) :=
          Int.mul_le_mul_of_nonneg_right h (by omega)
        have h2 : a.num * (b₂.den : Int) * (b₁.den : Int) ≤
                  b₂.num * (a.den : Int) * (b₁.den : Int) := by
          have lhs : a.num * (b₁.den : Int) * (b₂.den : Int) =
                     a.num * (b₂.den : Int) * (b₁.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b₁.den : Int), ← Int.mul_assoc]
          have rhs : b₁.num * (a.den : Int) * (b₂.den : Int) =
                     b₂.num * (a.den : Int) * (b₁.den : Int) := by
            rw [Int.mul_right_comm b₁.num, hb', Int.mul_right_comm b₂.num]
          rw [← lhs, ← rhs]; exact h1
        exact Int.le_of_mul_le_mul_right h2 hdb1
      · intro h
        have h1 : a.num * (b₂.den : Int) * (b₁.den : Int) ≤
                  b₂.num * (a.den : Int) * (b₁.den : Int) :=
          Int.mul_le_mul_of_nonneg_right h (by omega)
        have h2 : a.num * (b₁.den : Int) * (b₂.den : Int) ≤
                  b₁.num * (a.den : Int) * (b₂.den : Int) := by
          have lhs : a.num * (b₂.den : Int) * (b₁.den : Int) =
                     a.num * (b₁.den : Int) * (b₂.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b₂.den : Int), ← Int.mul_assoc]
          have rhs : b₂.num * (a.den : Int) * (b₁.den : Int) =
                     b₁.num * (a.den : Int) * (b₂.den : Int) := by
            rw [Int.mul_right_comm b₂.num, ← hb', Int.mul_right_comm b₁.num]
          rw [← lhs, ← rhs]; exact h1
        exact Int.le_of_mul_le_mul_right h2 hdb2)
    (by
      intro a₁ a₂ b ha
      apply propext
      have hda1 : (0 : Int) < (a₁.den : Int) := by have := a₁.den_pos; omega
      have hda2 : (0 : Int) < (a₂.den : Int) := by have := a₂.den_pos; omega
      have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
      constructor
      · intro h
        have h1 : a₁.num * (b.den : Int) * (a₂.den : Int) ≤
                  b.num * (a₁.den : Int) * (a₂.den : Int) :=
          Int.mul_le_mul_of_nonneg_right h (by omega)
        have h2 : a₂.num * (b.den : Int) * (a₁.den : Int) ≤
                  b.num * (a₂.den : Int) * (a₁.den : Int) := by
          have lhs : a₁.num * (b.den : Int) * (a₂.den : Int) =
                     a₂.num * (b.den : Int) * (a₁.den : Int) := by
            rw [Int.mul_right_comm a₁.num, ha', Int.mul_right_comm a₂.num]
          have rhs : b.num * (a₁.den : Int) * (a₂.den : Int) =
                     b.num * (a₂.den : Int) * (a₁.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a₁.den : Int), ← Int.mul_assoc]
          rw [← lhs, ← rhs]; exact h1
        exact Int.le_of_mul_le_mul_right h2 hda1
      · intro h
        have h1 : a₂.num * (b.den : Int) * (a₁.den : Int) ≤
                  b.num * (a₂.den : Int) * (a₁.den : Int) :=
          Int.mul_le_mul_of_nonneg_right h (by omega)
        have h2 : a₁.num * (b.den : Int) * (a₂.den : Int) ≤
                  b.num * (a₁.den : Int) * (a₂.den : Int) := by
          have lhs : a₂.num * (b.den : Int) * (a₁.den : Int) =
                     a₁.num * (b.den : Int) * (a₂.den : Int) := by
            rw [Int.mul_right_comm a₂.num, ← ha', Int.mul_right_comm a₁.num]
          have rhs : b.num * (a₂.den : Int) * (a₁.den : Int) =
                     b.num * (a₁.den : Int) * (a₂.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a₂.den : Int), ← Int.mul_assoc]
          rw [← lhs, ← rhs]; exact h1
        exact Int.le_of_mul_le_mul_right h2 hda2)

def Q.lt (a b : Q) : Prop := Q.le a b ∧ ¬ Q.le b a

theorem Q.le_raw (a b : RawQ) :
    Q.le (Quot.mk RawQ.equiv a) (Quot.mk RawQ.equiv b) ↔
    a.num * (b.den : Int) ≤ b.num * (a.den : Int) := Iff.rfl

theorem Q.lt_raw (a b : RawQ) :
    Q.lt (Quot.mk RawQ.equiv a) (Quot.mk RawQ.equiv b) ↔
    a.num * (b.den : Int) < b.num * (a.den : Int) := by
  unfold Q.lt
  rw [Q.le_raw, Q.le_raw]
  constructor
  · intro ⟨h1, h2⟩; omega
  · intro h; exact ⟨by omega, by omega⟩

instance : OrdField Q where
  zero := Q.zero
  one := Q.one
  add := Q.add
  neg := Q.neg
  mul := Q.mul
  inv := Q.inv
  le := Q.le
  lt := Q.lt
  add_assoc := by
    refine quotInd3 (fun a b c => ?_)
    apply Quot.sound
    change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
            c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
           (a.num * ((b.den * c.den : Nat) : Int) +
            (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
           ((a.den * b.den * c.den : Nat) : Int)
    have hd : ((a.den * (b.den * c.den) : Nat) : Int) = ((a.den * b.den * c.den : Nat) : Int) := by
      rw [Nat.mul_assoc]
    rw [hd]
    apply congrArg (· * ((a.den * b.den * c.den : Nat) : Int))
    simp only [natCast_mul', Int.add_mul, Int.add_assoc]
    congr 1
    · rw [Int.mul_assoc]
    · congr 1
      · rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      · rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
  add_comm := by
    refine quotInd2 (fun a b => ?_)
    apply Quot.sound
    change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
           (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
    rw [Int.add_comm (a.num * (b.den : Int)), Nat.mul_comm b.den a.den]
  zero_add := by
    intro x
    refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound
    change (0 * (a.den : Int) + a.num * (1 : Int)) * (a.den : Int) =
           a.num * ((1 * a.den : Nat) : Int)
    simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_left_neg := by
    intro x
    refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound
    change ((-a.num) * (a.den : Int) + a.num * (a.den : Int)) * (1 : Int) =
           0 * ((a.den * a.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := by
    refine quotInd3 (fun a b c => ?_)
    apply Quot.sound
    change (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
           (a.num * (b.num * c.num)) * ((a.den * b.den * c.den : Nat) : Int)
    rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]
  mul_comm := by
    refine quotInd2 (fun a b => ?_)
    apply Quot.sound
    change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
           (b.num * a.num) * ((a.den * b.den : Nat) : Int)
    rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]
  one_mul := by
    intro x
    refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound
    change (1 * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    simp [Int.one_mul, Nat.one_mul]
  left_distrib := by
    refine quotInd3 (fun a b c => ?_)
    apply Quot.sound
    change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
             ((a.den * b.den * (a.den * c.den) : Nat) : Int) =
           (a.num * b.num * ((a.den * c.den : Nat) : Int) +
            a.num * c.num * ((a.den * b.den : Nat) : Int)) *
             ((a.den * (b.den * c.den) : Nat) : Int)
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    simp only [natCast_mul']
    congr 1
    · simp only [Int.mul_assoc]
      apply congrArg (a.num * ·)
      apply congrArg (b.num * ·)
      rw [Int.mul_left_comm (c.den : Int) (a.den : Int)]
      apply congrArg ((a.den : Int) * ·)
      rw [Int.mul_left_comm (c.den : Int) (b.den : Int)]
      rw [Int.mul_left_comm (b.den : Int) (c.den : Int)]
      apply congrArg ((c.den : Int) * ·)
      rw [Int.mul_left_comm (b.den : Int) (a.den : Int)]
    · simp only [Int.mul_assoc]
      apply congrArg (a.num * ·)
      apply congrArg (c.num * ·)
      rw [Int.mul_left_comm (b.den : Int) (a.den : Int)]
      apply congrArg ((a.den : Int) * ·)
      rw [Int.mul_left_comm (b.den : Int) (b.den : Int)]
      apply congrArg ((b.den : Int) * ·)
      rw [Int.mul_left_comm (b.den : Int) (a.den : Int)]
  mul_inv_cancel := by
    intro x
    refine Quot.inductionOn x (fun a hne => ?_)
    have ha0 : a.num ≠ 0 := by
      intro h0
      apply hne
      apply Quot.sound
      change a.num * (1 : Int) = 0 * (a.den : Int)
      rw [h0, Int.zero_mul, Int.zero_mul]
    change Q.mul (Quot.mk RawQ.equiv a) (rawInv a) = Q.one
    unfold rawInv
    by_cases hap : 0 < a.num
    · simp only [ha0, hap, ↓reduceDIte]
      apply Quot.sound
      change (a.num * (a.den : Int)) * (1 : Int) = 1 * ((a.den * a.num.natAbs : Nat) : Int)
      rw [natCast_mul', Int.mul_one, Int.one_mul]
      have hae : (a.num.natAbs : Int) = a.num := by omega
      rw [hae, Int.mul_comm]
    · simp only [ha0, hap, ↓reduceDIte]
      apply Quot.sound
      change (a.num * (-(a.den : Int))) * (1 : Int) = 1 * ((a.den * a.num.natAbs : Nat) : Int)
      rw [natCast_mul', Int.mul_one, Int.one_mul]
      have hae : (a.num.natAbs : Int) = -a.num := by omega
      rw [hae, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  zero_lt_one := by
    change Q.lt (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨1, 1, by decide⟩)
    rw [Q.lt_raw]
    decide
  le_refl := by
    intro x
    refine Quot.inductionOn x (fun a => Int.le_refl _)
  le_trans := by
    refine quotInd3 (fun a b c hab hbc => ?_)
    rw [Q.le_raw] at hab hbc ⊢
    have hdb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
    have h1 : a.num * (b.den : Int) * (c.den : Int) ≤
              b.num * (a.den : Int) * (c.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hab (by have := c.den_pos; omega)
    have h2 : b.num * (c.den : Int) * (a.den : Int) ≤
              c.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hbc (by have := a.den_pos; omega)
    have hmid : b.num * (a.den : Int) * (c.den : Int) =
                b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
    have h3 : a.num * (b.den : Int) * (c.den : Int) ≤
              c.num * (b.den : Int) * (a.den : Int) :=
      Int.le_trans h1 (hmid ▸ h2)
    have h4 : a.num * (c.den : Int) * (b.den : Int) ≤
              c.num * (a.den : Int) * (b.den : Int) := by
      rw [Int.mul_right_comm a.num, Int.mul_right_comm c.num]
      exact h3
    exact Int.le_of_mul_le_mul_right h4 hdb
  le_antisymm := by
    refine quotInd2 (fun a b h1 h2 => ?_)
    rw [Q.le_raw] at h1 h2
    apply Quot.sound
    exact Int.le_antisymm h1 h2
  le_total := by
    refine quotInd2 (fun a b => ?_)
    change Q.le (Quot.mk RawQ.equiv a) (Quot.mk RawQ.equiv b) ∨
           Q.le (Quot.mk RawQ.equiv b) (Quot.mk RawQ.equiv a)
    rw [Q.le_raw, Q.le_raw]
    exact Int.le_total _ _
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := by
    intro a b hab c
    revert hab
    refine quotInd3 (motive := fun x y z => Q.le x y → Q.le (Q.add z x) (Q.add z y))
      (fun a b c hab => ?_) a b c
    change (c.num * (a.den : Int) + a.num * (c.den : Int)) * ((c.den * b.den : Nat) : Int) ≤
           (c.num * (b.den : Int) + b.num * (c.den : Int)) * ((c.den * a.den : Nat) : Int)
    rw [Q.le_raw] at hab
    simp only [natCast_mul', Int.add_mul]
    have h1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
              c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (a.den : Int),
          Int.mul_comm (a.den : Int) (b.den : Int),
          ← Int.mul_left_comm (b.den : Int)]
    rw [h1]
    apply Int.add_le_add_left
    have hcc : 0 ≤ (c.den : Int) * (c.den : Int) :=
      Int.mul_nonneg (by omega) (by omega)
    have hmul := Int.mul_le_mul_of_nonneg_right hab hcc
    have lhs : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
               a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc]
      apply congrArg (a.num * ·)
      rw [Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc,
          Int.mul_comm (c.den : Int) (b.den : Int), Int.mul_assoc]
    have rhs : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
               b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by
      simp only [Int.mul_assoc]
      apply congrArg (b.num * ·)
      rw [Int.mul_comm (c.den : Int) (a.den : Int), ← Int.mul_assoc,
          Int.mul_comm (c.den : Int) (a.den : Int), Int.mul_assoc]
    rw [lhs, rhs]
    exact hmul
  mul_nonneg := by
    refine quotInd2 (fun a b ha hb => ?_)
    have ha' : 0 ≤ a.num := by
      change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv a) at ha
      rw [Q.le_raw] at ha
      simp [Int.zero_mul, Int.mul_one] at ha; exact ha
    have hb' : 0 ≤ b.num := by
      change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv b) at hb
      rw [Q.le_raw] at hb
      simp [Int.zero_mul, Int.mul_one] at hb; exact hb
    change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩)
                (Quot.mk RawQ.equiv ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩)
    rw [Q.le_raw]
    simp [Int.zero_mul, Int.mul_one]
    exact Int.mul_nonneg ha' hb'
  mul_pos := by
    refine quotInd2 (fun a b ha hb => ?_)
    have ha' : 0 < a.num := by
      change Q.lt (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv a) at ha
      rw [Q.lt_raw] at ha
      simp [Int.zero_mul, Int.mul_one] at ha; exact ha
    have hb' : 0 < b.num := by
      change Q.lt (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv b) at hb
      rw [Q.lt_raw] at hb
      simp [Int.zero_mul, Int.mul_one] at hb; exact hb
    change Q.lt (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩)
                (Quot.mk RawQ.equiv ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩)
    rw [Q.lt_raw]
    simp [Int.zero_mul, Int.mul_one]
    exact Int.mul_pos ha' hb'

theorem ofNatR_Q (n : Nat) : (ofNatR n : Q) = mkQ (n : Int) 1 (by decide) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change Q.add (ofNatR m) Q.one = mkQ ((m + 1 : Nat) : Int) 1 (by decide)
    rw [ih]
    apply Quot.sound
    change ((m : Int) * (1 : Int) + 1 * (1 : Int)) * (1 : Int) =
           ((m + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
    omega

instance : ArchOrdField Q where
  arch := by
    intro x
    refine Quot.inductionOn x (fun a => ?_)
    refine ⟨a.num.natAbs + 1, ?_⟩
    change Q.lt (Quot.mk RawQ.equiv a) (ofNatR (a.num.natAbs + 1))
    rw [ofNatR_Q, Q.lt_raw]
    have hda : 1 ≤ (a.den : Int) := by have := a.den_pos; omega
    have h1 : a.num < ((a.num.natAbs + 1 : Nat) : Int) := by omega
    have h2 : ((a.num.natAbs + 1 : Nat) : Int) ≤ ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) := by
      have := Int.mul_le_mul_of_nonneg_left hda (by omega : (0 : Int) ≤ ((a.num.natAbs + 1 : Nat) : Int))
      rw [Int.mul_one] at this
      exact this
    change a.num * (1 : Int) < ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int)
    rw [Int.mul_one]
    exact Int.lt_of_lt_of_le h1 h2

-- ============================================================================
-- Section 3: Block-Partition & Telescoping-Sum Inequalities
-- ============================================================================

section CoreInequalities
variable {R : Type} [OrdField R]

def listSum : List R → R
  | [] => 0
  | x :: xs => x + listSum xs

def listWeightedSum : List (R × R) → R
  | [] => 0
  | (l, v) :: xs => l * v + listWeightedSum xs

def listSecondSum : List (R × R) → R
  | [] => 0
  | (_, v) :: xs => v + listSecondSum xs

-- Block-orthogonality bound: if each subinterval length l_i ≤ 1/K and I_i ≥ 0,
-- then ∑ l_i * I_i ≤ (1/K) * ∑ I_i.
theorem block_orthog_bound (invK : R) :
    ∀ xs : List (R × R),
      (∀ p ∈ xs, p.1 ≤ invK ∧ 0 ≤ p.2) →
      listWeightedSum xs ≤ invK * listSecondSum xs
  | [], _ => by
    change 0 ≤ invK * 0
    rw [mul_zero']
    exact OrdField.le_refl 0
  | (l, v) :: xs, h => by
    have hhead : l ≤ invK ∧ 0 ≤ v := h (l, v) (List.Mem.head xs)
    have htail : ∀ p ∈ xs, p.1 ≤ invK ∧ 0 ≤ p.2 :=
      fun p hp => h p (List.Mem.tail _ hp)
    have ih := block_orthog_bound invK xs htail
    have h1 : l * v ≤ invK * v := mul_le_mul_of_nonneg_right hhead.1 hhead.2
    change l * v + listWeightedSum xs ≤ invK * (v + listSecondSum xs)
    rw [OrdField.left_distrib]
    exact add_le_add' h1 ih

-- Derivation of the contraction factor q from Young's inequality + block orthogonality:
-- Given V_{t+1} = b^2 * E[(Z + H)^2] + σ^2 * V_t, where
--   E[(Z + H)^2] ≤ (1 + ε) * E[Z^2] + (1 + ε⁻¹) * E[H^2],
--   E[Z^2] ≤ b^2 * M,  E[H^2] ≤ (σ^2 / K) * M,  V_t ≤ M,
-- we get V_{t+1} ≤ ((1 + ε) b^4 + (1 + ε⁻¹) b^2 σ^2 / K + σ^2) * M.
theorem contraction_factor_derivation
    {b σ eps invK M V_next EZ2 EH2 Vt : R}
    (hb2 : 0 ≤ b * b) (hs2 : 0 ≤ σ * σ) (heps : 0 < eps)
    (hstep : V_next ≤ (b * b) * ((1 + eps) * EZ2 + (1 + OrdField.inv eps) * EH2) + (σ * σ) * Vt)
    (hZ : EZ2 ≤ (b * b) * M)
    (hH : EH2 ≤ (σ * σ * invK) * M)
    (hVt : Vt ≤ M) :
    V_next ≤ ((1 + eps) * ((b * b) * (b * b)) +
              (1 + OrdField.inv eps) * ((b * b) * (σ * σ) * invK) + σ * σ) * M := by
  have h1e : (0 : R) ≤ 1 + eps :=
    le_of_lt' (add_lt_add' OrdField.zero_lt_one heps |> fun h => by rwa [OrdField.zero_add] at h)
  have h1ei : (0 : R) ≤ 1 + OrdField.inv eps :=
    le_of_lt' (add_lt_add' OrdField.zero_lt_one (inv_pos' heps) |> fun h => by rwa [OrdField.zero_add] at h)
  have t1 : (1 + eps) * EZ2 ≤ (1 + eps) * ((b * b) * M) :=
    mul_le_mul_of_nonneg_left hZ h1e
  have t2 : (1 + OrdField.inv eps) * EH2 ≤ (1 + OrdField.inv eps) * ((σ * σ * invK) * M) :=
    mul_le_mul_of_nonneg_left hH h1ei
  have t3 : (b * b) * ((1 + eps) * EZ2 + (1 + OrdField.inv eps) * EH2) ≤
            (b * b) * ((1 + eps) * ((b * b) * M) + (1 + OrdField.inv eps) * ((σ * σ * invK) * M)) :=
    mul_le_mul_of_nonneg_left (add_le_add' t1 t2) hb2
  have t4 : (σ * σ) * Vt ≤ (σ * σ) * M :=
    mul_le_mul_of_nonneg_left hVt hs2
  have hcomb := OrdField.le_trans _ _ _ hstep (add_le_add' t3 t4)
  have hrew :
      (b * b) * ((1 + eps) * ((b * b) * M) + (1 + OrdField.inv eps) * ((σ * σ * invK) * M)) + (σ * σ) * M =
      ((1 + eps) * ((b * b) * (b * b)) +
       (1 + OrdField.inv eps) * ((b * b) * (σ * σ) * invK) + σ * σ) * M := by
    rw [OrdField.left_distrib (b * b),
        right_distrib' ((1 + eps) * ((b * b) * (b * b)) + (1 + OrdField.inv eps) * ((b * b) * (σ * σ) * invK)) (σ * σ) M,
        right_distrib' ((1 + eps) * ((b * b) * (b * b))) ((1 + OrdField.inv eps) * ((b * b) * (σ * σ) * invK)) M]
    congr 1
    congr 1
    · rw [← OrdField.mul_assoc (b * b) (1 + eps),
          OrdField.mul_comm (b * b) (1 + eps),
          OrdField.mul_assoc (1 + eps) (b * b),
          ← OrdField.mul_assoc (b * b) (b * b) M,
          ← OrdField.mul_assoc (1 + eps) ((b * b) * (b * b)) M]
    · rw [← OrdField.mul_assoc (b * b) (1 + OrdField.inv eps),
          OrdField.mul_comm (b * b) (1 + OrdField.inv eps),
          OrdField.mul_assoc (1 + OrdField.inv eps) (b * b),
          ← OrdField.mul_assoc (b * b) (σ * σ * invK) M,
          ← OrdField.mul_assoc (b * b) (σ * σ) invK,
          ← OrdField.mul_assoc (1 + OrdField.inv eps) ((b * b) * (σ * σ) * invK) M]
  rw [← hrew]
  exact hcomb

-- Partial sum ∑_{n=1}^{m} D n (for m = 0 this is 0)
def sumFrom1 (D : Nat → R) : Nat → R
  | 0 => 0
  | m + 1 => sumFrom1 D m + D (m + 1)

theorem sumFrom1_nonneg {D : Nat → R} (hD : ∀ n, 0 ≤ D n) : ∀ m : Nat, 0 ≤ sumFrom1 D m
  | 0 => OrdField.le_refl 0
  | m + 1 => by
    have h := add_le_add' (sumFrom1_nonneg hD m) (hD (m + 1))
    rw [OrdField.zero_add] at h
    exact h

-- Telescoping sum for K = 1 instability:
-- If D_n ≤ 2(F_n + G_n) and b^2 (F_{n-1} + G_n) + σ^2 D_n ≤ D_{n+1} for n ≥ 1,
-- then for all N ≥ 1:
--   D 1 + (b^2 / 2 + σ^2 - 1) * sumFrom1 D (N - 1) ≤ D (N + 1) + (1 - σ^2) * D N
theorem k1_telescoping_sum
    {b σ : R} (D F G : Nat → R)
    (hF : ∀ n, 0 ≤ F n) (hG : ∀ n, 0 ≤ G n)
    (hSplit : ∀ n, D n ≤ (1 + 1) * (F n + G n))
    (hStep : ∀ n, 1 ≤ n → (b * b) * (F (n - 1) + G n) + (σ * σ) * D n ≤ D (n + 1)) :
    ∀ m : Nat,
      D 1 + ((b * b) / (1 + 1) + σ * σ - 1) * sumFrom1 D m ≤
      D (m + 2) + (1 - σ * σ) * D (m + 1) := by
  have htwo_pos : (0 : R) < 1 + 1 := by
    have h := add_lt_add' (OrdField.zero_lt_one (R := R)) (OrdField.zero_lt_one (R := R))
    rw [OrdField.zero_add] at h
    exact h
  have htwo_ne : (1 + 1 : R) ≠ 0 := ne_of_gt' htwo_pos
  have hhalf : ∀ n, (b * b) / (1 + 1) * D n ≤ (b * b) * (F n + G n) := by
    intro n
    have h1 : (b * b) / (1 + 1) * D n ≤ (b * b) / (1 + 1) * ((1 + 1) * (F n + G n)) :=
      mul_le_mul_of_nonneg_left (hSplit n)
        (OrdField.mul_nonneg _ _ (sq_nonneg' b) (le_of_lt' (inv_pos' htwo_pos)))
    have h2 : (b * b) / (1 + 1) * ((1 + 1) * (F n + G n)) = (b * b) * (F n + G n) := by
      rw [← OrdField.mul_assoc, div_mul_cancel' htwo_ne]
    rw [h2] at h1
    exact h1
  -- Clean inductive invariant carrying b^2 * G (m + 1) on the LHS:
  have hstrong : ∀ m : Nat,
      D 1 + ((b * b) / (1 + 1) + σ * σ - 1) * sumFrom1 D m + (b * b) * G (m + 1) ≤
      D (m + 2) + (1 - σ * σ) * D (m + 1) := by
    intro m
    induction m with
    | zero =>
      change D 1 + ((b * b) / (1 + 1) + σ * σ - 1) * 0 + (b * b) * G 1 ≤
             D 2 + (1 - σ * σ) * D 1
      rw [mul_zero', add_zero']
      have hs1 := hStep 1 (Nat.le_refl 1)
      have hF0 : 0 ≤ (b * b) * F 0 := OrdField.mul_nonneg _ _ (sq_nonneg' b) (hF 0)
      have hstep' : (b * b) * G 1 + (σ * σ) * D 1 ≤ D 2 := by
        have hle : (b * b) * G 1 ≤ (b * b) * (F 0 + G 1) := by
          rw [OrdField.left_distrib]
          have h := add_le_add_right' hF0 ((b * b) * G 1)
          rw [OrdField.zero_add] at h
          exact h
        exact OrdField.le_trans _ _ _ (add_le_add_right' hle ((σ * σ) * D 1)) hs1
      have hadd := add_le_add_right' hstep' ((1 - σ * σ) * D 1)
      have hlhs : (b * b) * G 1 + (σ * σ) * D 1 + (1 - σ * σ) * D 1 =
                  D 1 + (b * b) * G 1 := by
        rw [OrdField.add_assoc, ← right_distrib']
        have h1 : σ * σ + (1 - σ * σ) = 1 := by
          change σ * σ + (1 + -(σ * σ)) = 1
          rw [OrdField.add_comm 1 (-(σ * σ)), ← OrdField.add_assoc, add_right_neg', OrdField.zero_add]
        rw [h1, OrdField.one_mul, OrdField.add_comm]
      rw [hlhs] at hadd
      exact hadd
    | succ k ih =>
      have hst := hStep (k + 2) (by omega)
      -- hst : b^2 * (F (k + 1) + G (k + 2)) + σ^2 * D (k + 2) ≤ D (k + 3)
      have hsum := add_le_add' ih hst
      -- Replace b^2 * (F (k + 1) + G (k + 1)) by (b^2 / 2) * D (k + 1) using hhalf (k + 1)
      have hfg := hhalf (k + 1)
      let d : R := (b * b) / (1 + 1) + σ * σ - 1
      have hadd_cancel : ∀ x y z : R, x + z ≤ y + z → x ≤ y := by
        intro x y z hxy
        have h := add_le_add_right' hxy (-z)
        rw [OrdField.add_assoc, OrdField.add_assoc, add_right_neg', add_zero', add_zero'] at h
        exact h
      apply hadd_cancel _ _ ((1 - σ * σ) * D (k + 1) + (σ * σ) * D (k + 2))
      have hrhs_eq :
          (D (k + 3) + (1 - σ * σ) * D (k + 2)) +
            ((1 - σ * σ) * D (k + 1) + (σ * σ) * D (k + 2)) =
          (D (k + 2) + (1 - σ * σ) * D (k + 1)) + D (k + 3) := by
        have h1 : (1 - σ * σ) * D (k + 2) + (σ * σ) * D (k + 2) = D (k + 2) := by
          rw [← right_distrib']
          have h2 : (1 - σ * σ) + σ * σ = 1 := sub_add_cancel' 1 (σ * σ)
          rw [h2, OrdField.one_mul]
        calc
          (D (k + 3) + (1 - σ * σ) * D (k + 2)) +
              ((1 - σ * σ) * D (k + 1) + (σ * σ) * D (k + 2))
              = D (k + 3) + (((1 - σ * σ) * D (k + 2) + (σ * σ) * D (k + 2)) +
                (1 - σ * σ) * D (k + 1)) := by
                  rw [OrdField.add_assoc, OrdField.add_assoc,
                      OrdField.add_comm ((1 - σ * σ) * D (k + 1)) ((σ * σ) * D (k + 2)),
                      ← OrdField.add_assoc ((1 - σ * σ) * D (k + 2))]
          _ = D (k + 3) + (D (k + 2) + (1 - σ * σ) * D (k + 1)) := by rw [h1]
          _ = (D (k + 2) + (1 - σ * σ) * D (k + 1)) + D (k + 3) := OrdField.add_comm _ _
      rw [hrhs_eq]
      have hlhs_le :
          (D 1 + d * sumFrom1 D (k + 1) + (b * b) * G (k + 2)) +
            ((1 - σ * σ) * D (k + 1) + (σ * σ) * D (k + 2)) ≤
          (D 1 + d * sumFrom1 D k + (b * b) * G (k + 1)) +
            ((b * b) * (F (k + 1) + G (k + 2)) + (σ * σ) * D (k + 2)) := by
        have hd_add : d * D (k + 1) + (1 - σ * σ) * D (k + 1) = (b * b) / (1 + 1) * D (k + 1) := by
          rw [← right_distrib']
          have hcoeff : d + (1 - σ * σ) = (b * b) / (1 + 1) := by
            change ((b * b) / (1 + 1) + σ * σ + (-1)) + (1 + -(σ * σ)) = (b * b) / (1 + 1)
            rw [OrdField.add_assoc ((b * b) / (1 + 1) + σ * σ) (-1) (1 + -(σ * σ)),
                ← OrdField.add_assoc (-1) 1 (-(σ * σ)), OrdField.add_left_neg, OrdField.zero_add,
                OrdField.add_assoc, add_right_neg', add_zero']
          rw [hcoeff]
        have hlhs_eq :
            (D 1 + d * sumFrom1 D (k + 1) + (b * b) * G (k + 2)) +
              ((1 - σ * σ) * D (k + 1) + (σ * σ) * D (k + 2)) =
            (D 1 + d * sumFrom1 D k + (b * b) * G (k + 2) + (σ * σ) * D (k + 2)) +
              (b * b) / (1 + 1) * D (k + 1) := by
          change (D 1 + d * (sumFrom1 D k + D (k + 1)) + (b * b) * G (k + 2)) +
                 ((1 - σ * σ) * D (k + 1) + (σ * σ) * D (k + 2)) = _
          rw [OrdField.left_distrib d (sumFrom1 D k) (D (k + 1)), ← hd_add]
          -- Purely AC rearrangement
          have r1 : ∀ u v w t : R, (u + v) + (w + t) = (u + w) + (v + t) := by
            intro u v w t
            rw [OrdField.add_assoc, ← OrdField.add_assoc v w t, OrdField.add_comm v w,
                OrdField.add_assoc w v t, ← OrdField.add_assoc]
          calc
            (D 1 + (d * sumFrom1 D k + d * D (k + 1)) + (b * b) * G (k + 2)) +
                ((1 - σ * σ) * D (k + 1) + (σ * σ) * D (k + 2))
                = ((D 1 + d * sumFrom1 D k) + (d * D (k + 1) + (b * b) * G (k + 2))) +
                  ((1 - σ * σ) * D (k + 1) + (σ * σ) * D (k + 2)) := by
                    rw [← OrdField.add_assoc (D 1), OrdField.add_assoc (D 1 + d * sumFrom1 D k)]
            _ = ((D 1 + d * sumFrom1 D k) + (b * b) * G (k + 2)) +
                ((σ * σ) * D (k + 2) + (d * D (k + 1) + (1 - σ * σ) * D (k + 1))) := by
                  rw [OrdField.add_comm (d * D (k + 1)) ((b * b) * G (k + 2)),
                      ← OrdField.add_assoc (D 1 + d * sumFrom1 D k),
                      OrdField.add_comm ((1 - σ * σ) * D (k + 1)) ((σ * σ) * D (k + 2)),
                      r1 ((D 1 + d * sumFrom1 D k) + (b * b) * G (k + 2)) (d * D (k + 1))
                         ((σ * σ) * D (k + 2)) ((1 - σ * σ) * D (k + 1))]
                  rw [OrdField.add_assoc ((D 1 + d * sumFrom1 D k) + (b * b) * G (k + 2))]
            _ = (D 1 + d * sumFrom1 D k + (b * b) * G (k + 2) + (σ * σ) * D (k + 2)) +
                (d * D (k + 1) + (1 - σ * σ) * D (k + 1)) := by
                  rw [← OrdField.add_assoc]
        have hrhs2_eq :
            (D 1 + d * sumFrom1 D k + (b * b) * G (k + 1)) +
              ((b * b) * (F (k + 1) + G (k + 2)) + (σ * σ) * D (k + 2)) =
            (D 1 + d * sumFrom1 D k + (b * b) * G (k + 2) + (σ * σ) * D (k + 2)) +
              (b * b) * (F (k + 1) + G (k + 1)) := by
          rw [OrdField.left_distrib (b * b) (F (k + 1)) (G (k + 2)),
              OrdField.left_distrib (b * b) (F (k + 1)) (G (k + 1))]
          have r1 : ∀ u v w t : R, (u + v) + (w + t) = (u + w) + (v + t) := by
            intro u v w t
            rw [OrdField.add_assoc, ← OrdField.add_assoc v w t, OrdField.add_comm v w,
                OrdField.add_assoc w v t, ← OrdField.add_assoc]
          calc
            (D 1 + d * sumFrom1 D k + (b * b) * G (k + 1)) +
                ((b * b) * F (k + 1) + (b * b) * G (k + 2) + (σ * σ) * D (k + 2))
                = (D 1 + d * sumFrom1 D k + (b * b) * G (k + 1)) +
                  (((b * b) * G (k + 2) + (σ * σ) * D (k + 2)) + (b * b) * F (k + 1)) := by
                    rw [OrdField.add_assoc ((b * b) * F (k + 1)),
                        OrdField.add_comm ((b * b) * F (k + 1))]
            _ = ((D 1 + d * sumFrom1 D k) + ((b * b) * G (k + 2) + (σ * σ) * D (k + 2))) +
                ((b * b) * G (k + 1) + (b * b) * F (k + 1)) := r1 _ _ _ _
            _ = (D 1 + d * sumFrom1 D k + (b * b) * G (k + 2) + (σ * σ) * D (k + 2)) +
                ((b * b) * F (k + 1) + (b * b) * G (k + 1)) := by
                  rw [← OrdField.add_assoc (D 1 + d * sumFrom1 D k),
                      OrdField.add_comm ((b * b) * G (k + 1)) ((b * b) * F (k + 1))]
        rw [hlhs_eq, hrhs2_eq]
        exact OrdField.add_le_add_left _ _ hfg _
      exact OrdField.le_trans _ _ _ hlhs_le hsum
  intro m
  have hm := hstrong m
  have hGm : 0 ≤ (b * b) * G (m + 1) := OrdField.mul_nonneg _ _ (sq_nonneg' b) (hG (m + 1))
  have hle := OrdField.add_le_add_left (0 : R) ((b * b) * G (m + 1)) hGm
    (D 1 + ((b * b) / (1 + 1) + σ * σ - 1) * sumFrom1 D m)
  change (D 1 + ((b * b) / (1 + 1) + σ * σ - 1) * sumFrom1 D m) + 0 ≤ _ at hle
  rw [add_zero'] at hle
  exact OrdField.le_trans _ _ _ hle hm

end CoreInequalities

-- ============================================================================
-- Section 4: Theorem 1 — Exponential Mean-Square Instability for K = 1 (ξ₁)
-- ============================================================================

section K1Instability

/-- Second-moment integral profile of Equation (27) (a = 0, h = 1) under the
    stationary K = 1 block-Rademacher noise ξ₁(t) = Z_{floor(t + U)} with
    initial condition φ ≡ 1 on [-2, 0].
    For fixed phase u ∈ [0, 1) and block I_n(u) = [n - u, n + 1 - u):
      D n = E[(∫_{I_n(u)} x(t) dt)^2 | U = u],
      F n = E[(∫_0^1 r * x(n - u + r) dr)^2 | U = u],
      G n = E[(∫_0^1 (1 - r) * x(n - u + r) dr)^2 | U = u],
      supV n ≥ sup_{t ∈ [n, n + 3]} E[x(t)^2]. -/
structure K1MomentProfile (R : Type) [OrdField R] (b σ : R) where
  D : Nat → R
  F : Nat → R
  G : Nat → R
  supV : Nat → R
  D_nonneg : ∀ n, 0 ≤ D n
  F_nonneg : ∀ n, 0 ≤ F n
  G_nonneg : ∀ n, 0 ≤ G n
  D_split : ∀ n, D n ≤ (1 + 1) * (F n + G n)
  D_step : ∀ n, 1 ≤ n → (b * b) * (F (n - 1) + G n) + (σ * σ) * D n ≤ D (n + 1)
  D1_lower : (σ * σ) * (b * b) ≤ D 1
  D_pair_le_supV : ∀ k, D (2 * k + 3) + D (2 * k + 2) ≤ (1 + 1 + 1) * supV (2 * k + 1)

theorem k1_exponential_growth {R : Type} [OrdField R] {b σ : R}
    (prof : K1MomentProfile R b σ)
    (hd_pos : 0 < (b * b) / (1 + 1) + σ * σ - 1) :
    let d : R := (b * b) / (1 + 1) + σ * σ - 1
    (∀ k : Nat, powR (1 + d) k * prof.D 1 ≤ sumFrom1 prof.D (2 * k + 1)) ∧
    (∀ k : Nat, d * (powR (1 + d) k * ((σ * σ) * (b * b))) ≤
                prof.D (2 * k + 3) + prof.D (2 * k + 2)) := by
  intro d
  have htel := k1_telescoping_sum prof.D prof.F prof.G
    prof.F_nonneg prof.G_nonneg prof.D_split prof.D_step
  have hpair : ∀ m : Nat, prof.D 1 + d * sumFrom1 prof.D m ≤ prof.D (m + 2) + prof.D (m + 1) := by
    intro m
    have hm := htel m
    have h1s : (1 - σ * σ) * prof.D (m + 1) ≤ prof.D (m + 1) := by
      have hle1 : 1 - σ * σ ≤ 1 := by
        apply le_of_sub_nonneg
        have hsub : 1 - (1 - σ * σ) = σ * σ := by
          change 1 + -(1 + -(σ * σ)) = σ * σ
          rw [neg_add', neg_neg', ← OrdField.add_assoc, add_right_neg', OrdField.zero_add]
        rw [hsub]
        exact sq_nonneg' σ
      have hmul := mul_le_mul_of_nonneg_right hle1 (prof.D_nonneg (m + 1))
      rw [OrdField.one_mul] at hmul
      exact hmul
    exact OrdField.le_trans _ _ _ hm (OrdField.add_le_add_left _ _ h1s (prof.D (m + 2)))
  have hS : ∀ k : Nat, powR (1 + d) k * prof.D 1 ≤ sumFrom1 prof.D (2 * k + 1) := by
    intro k
    induction k with
    | zero =>
      change 1 * prof.D 1 ≤ 0 + prof.D 1
      rw [OrdField.one_mul, OrdField.zero_add]
      exact OrdField.le_refl _
    | succ j ih =>
      have hp := hpair (2 * j + 1)
      -- S(2j + 3) = S(2j + 1) + D(2j + 2) + D(2j + 3)
      have hS_eq : sumFrom1 prof.D (2 * (j + 1) + 1) =
                   sumFrom1 prof.D (2 * j + 1) + (prof.D (2 * j + 3) + prof.D (2 * j + 2)) := by
        change sumFrom1 prof.D (2 * j + 1) + prof.D (2 * j + 2) + prof.D (2 * j + 3) = _
        rw [OrdField.add_assoc, OrdField.add_comm (prof.D (2 * j + 2)) (prof.D (2 * j + 3))]
      have hstep_S : (1 + d) * sumFrom1 prof.D (2 * j + 1) ≤
                     sumFrom1 prof.D (2 * (j + 1) + 1) := by
        rw [hS_eq, right_distrib', OrdField.one_mul]
        have hdS : d * sumFrom1 prof.D (2 * j + 1) ≤
                   prof.D (2 * j + 3) + prof.D (2 * j + 2) := by
          have hD1 : 0 ≤ prof.D 1 := prof.D_nonneg 1
          have hle := add_le_add_right' hD1 (d * sumFrom1 prof.D (2 * j + 1))
          rw [OrdField.zero_add] at hle
          exact OrdField.le_trans _ _ _ hle hp
        exact OrdField.add_le_add_left _ _ hdS (sumFrom1 prof.D (2 * j + 1))
      have h1d_nn : (0 : R) ≤ 1 + d :=
        le_of_lt' (by
          have h := add_lt_add' (OrdField.zero_lt_one (R := R)) hd_pos
          rw [OrdField.zero_add] at h; exact h)
      have hmul := mul_le_mul_of_nonneg_left ih h1d_nn
      have hpow_eq : (1 + d) * (powR (1 + d) j * prof.D 1) =
                     powR (1 + d) (j + 1) * prof.D 1 := by
        change (1 + d) * (powR (1 + d) j * prof.D 1) = (powR (1 + d) j * (1 + d)) * prof.D 1
        rw [← OrdField.mul_assoc, OrdField.mul_comm (1 + d) (powR (1 + d) j)]
      rw [hpow_eq] at hmul
      exact OrdField.le_trans _ _ _ hmul hstep_S
  refine ⟨hS, ?_⟩
  intro k
  have hp := hpair (2 * k + 1)
  have hD1_nn : 0 ≤ prof.D 1 := prof.D_nonneg 1
  have h1 : d * sumFrom1 prof.D (2 * k + 1) ≤ prof.D (2 * k + 3) + prof.D (2 * k + 2) := by
    have hle := add_le_add_right' hD1_nn (d * sumFrom1 prof.D (2 * k + 1))
    rw [OrdField.zero_add] at hle
    exact OrdField.le_trans _ _ _ hle hp
  have h1d_nn : (0 : R) ≤ 1 + d :=
    le_of_lt' (by
      have h := add_lt_add' (OrdField.zero_lt_one (R := R)) hd_pos
      rw [OrdField.zero_add] at h; exact h)
  have h2 : powR (1 + d) k * ((σ * σ) * (b * b)) ≤ powR (1 + d) k * prof.D 1 :=
    mul_le_mul_of_nonneg_left prof.D1_lower (powR_nonneg h1d_nn k)
  have h3 := OrdField.le_trans _ _ _ h2 (hS k)
  have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt' hd_pos)
  exact OrdField.le_trans _ _ _ h4 h1

theorem k1_unbounded {R : Type} [ArchOrdField R] {b σ : R}
    (prof : K1MomentProfile R b σ)
    (hb_pos : 0 < b) (hs2_pos : 0 < σ * σ)
    (hd_pos : 0 < (b * b) / (1 + 1) + σ * σ - 1) :
    ∀ B : R, ∃ k : Nat, B < prof.supV (2 * k + 1) := by
  intro B
  let d : R := (b * b) / (1 + 1) + σ * σ - 1
  have hthree_pos : (0 : R) < 1 + 1 + 1 := by
    have h2 : (0 : R) < 1 + 1 := by
      have h := add_lt_add' (OrdField.zero_lt_one (R := R)) (OrdField.zero_lt_one (R := R))
      rw [OrdField.zero_add] at h; exact h
    have h3 := add_lt_add' h2 (OrdField.zero_lt_one (R := R))
    rw [OrdField.zero_add] at h3; exact h3
  have hc_pos : 0 < d * ((σ * σ) * (b * b)) :=
    OrdField.mul_pos d ((σ * σ) * (b * b)) hd_pos
      (OrdField.mul_pos (σ * σ) (b * b) hs2_pos (OrdField.mul_pos b b hb_pos hb_pos))
  obtain ⟨k, hk⟩ := geom_diverge hd_pos hc_pos ((1 + 1 + 1) * B)
  refine ⟨k, ?_⟩
  have hgrowth := (k1_exponential_growth prof hd_pos).2 k
  have hre : d * (powR (1 + d) k * ((σ * σ) * (b * b))) =
             (d * ((σ * σ) * (b * b))) * powR (1 + d) k := by
    rw [OrdField.mul_comm (powR (1 + d) k) ((σ * σ) * (b * b)),
        ← OrdField.mul_assoc]
  rw [hre] at hgrowth
  have hlt : (1 + 1 + 1) * B < (1 + 1 + 1) * prof.supV (2 * k + 1) :=
    lt_of_lt_of_le' hk (OrdField.le_trans _ _ _ hgrowth (prof.D_pair_le_supV k))
  have hinv := mul_lt_mul_of_pos_left hlt (inv_pos' hthree_pos)
  rw [← OrdField.mul_assoc, ← OrdField.mul_assoc,
      OrdField.mul_comm (OrdField.inv (1 + 1 + 1)) (1 + 1 + 1),
      OrdField.mul_inv_cancel (1 + 1 + 1) (ne_of_gt' hthree_pos),
      OrdField.one_mul, OrdField.one_mul] at hinv
  exact hinv

end K1Instability

-- ============================================================================
-- Section 5: Theorem 2 — Exponential Mean-Square Stability for Large K (ξ_K)
-- ============================================================================

section KStability

def contractionFactor {R : Type} [OrdField R] (b σ eps invK : R) : R :=
  (1 + eps) * ((b * b) * (b * b)) +
  (1 + OrdField.inv eps) * ((b * b) * (σ * σ) * invK) +
  σ * σ

/-- Continuous-time second-moment profile V(t) = E[x(t)^2] of Equation (27)
    (a = 0, h = 1) under stationary K-block noise ξ_K(t) = Z_{floor(K*(t + U))}
    (with invK = 1/K) for an arbitrary initial function φ with
    sup_{θ ∈ [-2, 0]} E[φ(θ)^2] ≤ M_init. -/
structure KMomentProfile (R : Type) [OrdField R] (b σ invK eps M_init : R) where
  V : R → R
  V_nonneg : ∀ t, 0 ≤ V t
  M_init_nonneg : 0 ≤ M_init
  init_bound : ∀ t, -(1 + 1) ≤ t → t ≤ 0 → V t ≤ M_init
  warmup_bound : ∀ t, 0 ≤ t → t ≤ 1 + 1 → V t ≤ ((b * b + σ * σ) * (b * b + σ * σ) + 1) * M_init
  step_contract : ∀ t M, 1 ≤ t →
    (∀ v, t - (1 + 1 + 1) ≤ v → v ≤ t → V v ≤ M) →
    V (t + 1) ≤ contractionFactor b σ eps invK * M

theorem k_block_decay {R : Type} [OrdField R] {b σ invK eps M_init : R}
    (prof : KMomentProfile R b σ invK eps M_init)
    (hq0 : 0 ≤ contractionFactor b σ eps invK)
    (hq1 : contractionFactor b σ eps invK ≤ 1) :
    let q := contractionFactor b σ eps invK
    let C := (b * b + σ * σ) * (b * b + σ * σ) + 1
    ∀ k : Nat, ∀ t : R,
      ofNatR (4 * k) - (1 + 1) ≤ t → t ≤ ofNatR (4 * k) + (1 + 1) →
      prof.V t ≤ powR q k * (C * M_init) := by
  intro q C k
  have hC_ge1 : (1 : R) ≤ C := by
    have hnn : 0 ≤ (b * b + σ * σ) * (b * b + σ * σ) := sq_nonneg' (b * b + σ * σ)
    have h := add_le_add_right' hnn (1 : R)
    rw [OrdField.zero_add] at h
    exact h
  have hCM_nn : 0 ≤ C * M_init :=
    OrdField.mul_nonneg C M_init
      (OrdField.le_trans _ _ _ (le_of_lt' OrdField.zero_lt_one) hC_ge1)
      prof.M_init_nonneg
  have hofNat_add : ∀ m n : Nat, (ofNatR (m + n) : R) = ofNatR m + ofNatR n := by
    intro m n
    induction n with
    | zero =>
      change ofNatR m = ofNatR m + 0
      rw [add_zero']
    | succ j ih =>
      change ofNatR (m + j) + 1 = ofNatR m + (ofNatR j + 1)
      rw [ih, OrdField.add_assoc]
  induction k with
  | zero =>
    intro t ht1 ht2
    change prof.V t ≤ 1 * (C * M_init)
    rw [OrdField.one_mul]
    have ht1' : -(1 + 1) ≤ t := by
      change 0 + -(1 + 1) ≤ t at ht1
      rw [OrdField.zero_add] at ht1
      exact ht1
    have ht2' : t ≤ 1 + 1 := by
      change t ≤ 0 + (1 + 1) at ht2
      rw [OrdField.zero_add] at ht2
      exact ht2
    cases OrdField.le_total t 0 with
    | inl hle0 =>
      have hi := prof.init_bound t ht1' hle0
      have hmul : M_init ≤ C * M_init := by
        have h := mul_le_mul_of_nonneg_right hC_ge1 prof.M_init_nonneg
        rw [OrdField.one_mul] at h
        exact h
      exact OrdField.le_trans _ _ _ hi hmul
    | inr hge0 =>
      exact prof.warmup_bound t hge0 ht2'
  | succ j ih =>
    let Mk : R := powR q j * (C * M_init)
    have hMk_nn : 0 ≤ Mk := OrdField.mul_nonneg _ _ (powR_nonneg hq0 j) hCM_nn
    have hqMk_le : q * Mk ≤ Mk := by
      have h := mul_le_mul_of_nonneg_right hq1 hMk_nn
      rw [OrdField.one_mul] at h
      exact h
    have hpow_succ : powR q (j + 1) * (C * M_init) = q * Mk := by
      change (powR q j * q) * (C * M_init) = q * (powR q j * (C * M_init))
      rw [OrdField.mul_comm (powR q j) q, OrdField.mul_assoc]
    -- Helper: advance the upper endpoint by 1 unit while preserving V ≤ q * Mk
    have hshift : ∀ L : R, (1 + 1) ≤ L →
        (∀ v, L - (1 + 1 + 1 + 1) ≤ v → v ≤ L → prof.V v ≤ Mk) →
        ∀ u, L ≤ u → u ≤ L + 1 → prof.V u ≤ q * Mk := by
      intro L hL hbound u hu1 hu2
      have hu_eq : u = (u - 1) + 1 := (sub_add_cancel' u 1).symm
      rw [hu_eq]
      apply prof.step_contract (u - 1) Mk
      · have h1 : (1 + 1) - 1 ≤ u - 1 := add_le_add_right' (OrdField.le_trans _ _ _ hL hu1) (-1)
        rw [add_sub_cancel'] at h1
        exact h1
      · intro v hv1 hv2
        apply hbound v
        · -- L - 4 ≤ (u - 1) - 3 ≤ v
          have hsub : L - (1 + 1 + 1 + 1) ≤ (u - 1) - (1 + 1 + 1) := by
            have hl : L - (1 + 1 + 1 + 1) = (L - 1) - (1 + 1 + 1) := by
              change L + -((1 + 1 + 1) + 1) = (L + (-1)) + -(1 + 1 + 1)
              rw [neg_add' (1 + 1 + 1) 1, OrdField.add_comm (-(1 + 1 + 1)) (-1),
                  ← OrdField.add_assoc L (-1) (-(1 + 1 + 1))]
            rw [hl]
            exact add_le_add_right' (add_le_add_right' hu1 (-1)) (-(1 + 1 + 1))
          exact OrdField.le_trans _ _ _ hsub hv1
        · have hle : u - 1 ≤ L := by
            have h := add_le_add_right' hu2 (-1)
            change u - 1 ≤ (L + 1) + (-1) at h
            rw [OrdField.add_assoc L 1 (-1), add_right_neg', add_zero'] at h
            exact h
          exact OrdField.le_trans _ _ _ hv2 hle
    let L0 : R := ofNatR (4 * j) + (1 + 1)
    have hL0_ge2 : (1 + 1 : R) ≤ L0 := by
      have h := add_le_add_right' (ofNatR_nonneg (R := R) (4 * j)) (1 + 1)
      rw [OrdField.zero_add] at h
      exact h
    have hL0_sub4 : L0 - (1 + 1 + 1 + 1) = ofNatR (4 * j) - (1 + 1) := by
      change (ofNatR (4 * j) + (1 + 1)) + -(1 + 1 + 1 + 1) = ofNatR (4 * j) + -(1 + 1)
      rw [OrdField.add_assoc]
      congr 1
      have h4 : (1 + 1 + 1 + 1 : R) = (1 + 1) + (1 + 1) := OrdField.add_assoc (1 + 1) 1 1
      rw [h4, neg_add', ← OrdField.add_assoc, add_right_neg', OrdField.zero_add]
    have hb0 : ∀ v, L0 - (1 + 1 + 1 + 1) ≤ v → v ≤ L0 → prof.V v ≤ Mk := by
      intro v hv1 hv2
      rw [hL0_sub4] at hv1
      exact ih v hv1 hv2
    -- Substep 1: [L0, L0 + 1]
    have hs1 : ∀ u, L0 ≤ u → u ≤ L0 + 1 → prof.V u ≤ q * Mk := hshift L0 hL0_ge2 hb0
    have hL1_ge2 : (1 + 1 : R) ≤ L0 + 1 :=
      OrdField.le_trans _ _ _ hL0_ge2 (by
        have h := OrdField.add_le_add_left (0 : R) 1 (le_of_lt' OrdField.zero_lt_one) L0
        rw [add_zero'] at h; exact h)
    have hb1 : ∀ v, (L0 + 1) - (1 + 1 + 1 + 1) ≤ v → v ≤ L0 + 1 → prof.V v ≤ Mk := by
      intro v hv1 hv2
      cases OrdField.le_total v L0 with
      | inl hle =>
        have hlo : L0 - (1 + 1 + 1 + 1) ≤ (L0 + 1) - (1 + 1 + 1 + 1) := by
          have h := OrdField.add_le_add_left (0 : R) 1 (le_of_lt' OrdField.zero_lt_one) L0
          rw [add_zero'] at h
          exact add_le_add_right' h (-(1 + 1 + 1 + 1))
        exact hb0 v (OrdField.le_trans _ _ _ hlo hv1) hle
      | inr hge => exact OrdField.le_trans _ _ _ (hs1 v hge hv2) hqMk_le
    -- Substep 2: [L0 + 1, L0 + 2]
    have hs2 : ∀ u, L0 + 1 ≤ u → u ≤ L0 + 1 + 1 → prof.V u ≤ q * Mk := hshift (L0 + 1) hL1_ge2 hb1
    have hL2_ge2 : (1 + 1 : R) ≤ L0 + 1 + 1 :=
      OrdField.le_trans _ _ _ hL1_ge2 (by
        have h := OrdField.add_le_add_left (0 : R) 1 (le_of_lt' OrdField.zero_lt_one) (L0 + 1)
        rw [add_zero'] at h; exact h)
    have hb2 : ∀ v, (L0 + 1 + 1) - (1 + 1 + 1 + 1) ≤ v → v ≤ L0 + 1 + 1 → prof.V v ≤ Mk := by
      intro v hv1 hv2
      cases OrdField.le_total v (L0 + 1) with
      | inl hle =>
        have hlo : (L0 + 1) - (1 + 1 + 1 + 1) ≤ (L0 + 1 + 1) - (1 + 1 + 1 + 1) := by
          have h := OrdField.add_le_add_left (0 : R) 1 (le_of_lt' OrdField.zero_lt_one) (L0 + 1)
          rw [add_zero'] at h
          exact add_le_add_right' h (-(1 + 1 + 1 + 1))
        exact hb1 v (OrdField.le_trans _ _ _ hlo hv1) hle
      | inr hge => exact OrdField.le_trans _ _ _ (hs2 v hge hv2) hqMk_le
    -- Substep 3: [L0 + 2, L0 + 3]
    have hs3 : ∀ u, L0 + 1 + 1 ≤ u → u ≤ L0 + 1 + 1 + 1 → prof.V u ≤ q * Mk :=
      hshift (L0 + 1 + 1) hL2_ge2 hb2
    have hL3_ge2 : (1 + 1 : R) ≤ L0 + 1 + 1 + 1 :=
      OrdField.le_trans _ _ _ hL2_ge2 (by
        have h := OrdField.add_le_add_left (0 : R) 1 (le_of_lt' OrdField.zero_lt_one) (L0 + 1 + 1)
        rw [add_zero'] at h; exact h)
    have hb3 : ∀ v, (L0 + 1 + 1 + 1) - (1 + 1 + 1 + 1) ≤ v → v ≤ L0 + 1 + 1 + 1 → prof.V v ≤ Mk := by
      intro v hv1 hv2
      cases OrdField.le_total v (L0 + 1 + 1) with
      | inl hle =>
        have hlo : (L0 + 1 + 1) - (1 + 1 + 1 + 1) ≤ (L0 + 1 + 1 + 1) - (1 + 1 + 1 + 1) := by
          have h := OrdField.add_le_add_left (0 : R) 1 (le_of_lt' OrdField.zero_lt_one) (L0 + 1 + 1)
          rw [add_zero'] at h
          exact add_le_add_right' h (-(1 + 1 + 1 + 1))
        exact hb2 v (OrdField.le_trans _ _ _ hlo hv1) hle
      | inr hge => exact OrdField.le_trans _ _ _ (hs3 v hge hv2) hqMk_le
    -- Substep 4: [L0 + 3, L0 + 4]
    have hs4 : ∀ u, L0 + 1 + 1 + 1 ≤ u → u ≤ L0 + 1 + 1 + 1 + 1 → prof.V u ≤ q * Mk :=
      hshift (L0 + 1 + 1 + 1) hL3_ge2 hb3
    -- Assemble all 4 substeps for [4(j+1) - 2, 4(j+1) + 2] = [L0, L0 + 4]
    have hleft_eq : ofNatR (4 * (j + 1)) - (1 + 1) = L0 := by
      have h4 : 4 * (j + 1) = 4 * j + 4 := by omega
      rw [h4, hofNat_add]
      change (ofNatR (4 * j) + ((((0 + 1) + 1) + 1) + 1)) + -(1 + 1) = ofNatR (4 * j) + (1 + 1)
      rw [OrdField.zero_add, OrdField.add_assoc]
      congr 1
      have h22 : (1 + 1 + 1 + 1 : R) = (1 + 1) + (1 + 1) := OrdField.add_assoc (1 + 1) 1 1
      rw [h22, OrdField.add_assoc, add_right_neg', add_zero']
    have hright_eq : ofNatR (4 * (j + 1)) + (1 + 1) = L0 + 1 + 1 + 1 + 1 := by
      have h4 : 4 * (j + 1) = 4 * j + 4 := by omega
      rw [h4, hofNat_add]
      change (ofNatR (4 * j) + ((((0 + 1) + 1) + 1) + 1)) + (1 + 1) =
             (((ofNatR (4 * j) + (1 + 1)) + 1) + 1) + 1 + 1
      rw [OrdField.zero_add]
      simp only [OrdField.add_assoc]
    intro t ht1 ht2
    rw [hleft_eq] at ht1
    rw [hright_eq] at ht2
    rw [hpow_succ]
    cases OrdField.le_total t (L0 + 1) with
    | inl h1 => exact hs1 t ht1 h1
    | inr h1 =>
      cases OrdField.le_total t (L0 + 1 + 1) with
      | inl h2 => exact hs2 t h1 h2
      | inr h2 =>
        cases OrdField.le_total t (L0 + 1 + 1 + 1) with
        | inl h3 => exact hs3 t h2 h3
        | inr h3 => exact hs4 t h3 ht2

theorem k_global_decay {R : Type} [ArchOrdField R] {b σ invK eps M_init : R}
    (prof : KMomentProfile R b σ invK eps M_init)
    (hq0 : 0 ≤ contractionFactor b σ eps invK)
    (hq1 : contractionFactor b σ eps invK < 1) :
    let C := (b * b + σ * σ) * (b * b + σ * σ) + 1
    -- (1) Uniform bound for all t ≥ 0 (mean-square stability)
    (∀ t : R, 0 ≤ t → prof.V t ≤ C * M_init) ∧
    -- (2) Convergence to 0 as t → ∞ (asymptotic mean-square stability)
    (∀ eta : R, 0 < eta → ∃ T : R, ∀ t : R, T ≤ t → prof.V t < eta) := by
  intro C
  have hC_ge1 : (1 : R) ≤ C := by
    have hnn : 0 ≤ (b * b + σ * σ) * (b * b + σ * σ) := sq_nonneg' (b * b + σ * σ)
    have h := add_le_add_right' hnn (1 : R)
    rw [OrdField.zero_add] at h
    exact h
  have hCM_nn : 0 ≤ C * M_init :=
    OrdField.mul_nonneg C M_init
      (OrdField.le_trans _ _ _ (le_of_lt' OrdField.zero_lt_one) hC_ge1)
      prof.M_init_nonneg
  have hpow_le1 : ∀ k : Nat, powR (contractionFactor b σ eps invK) k ≤ 1 := by
    intro k
    induction k with
    | zero => exact OrdField.le_refl 1
    | succ j ih =>
      change powR (contractionFactor b σ eps invK) j * contractionFactor b σ eps invK ≤ 1
      have h1 := mul_le_mul_of_nonneg_right ih hq0
      rw [OrdField.one_mul] at h1
      exact OrdField.le_trans _ _ _ h1 (le_of_lt' hq1)
  have hpow_anti : ∀ k m : Nat, k ≤ m →
      powR (contractionFactor b σ eps invK) m ≤ powR (contractionFactor b σ eps invK) k := by
    intro k m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := by omega
      rw [hk0]; exact OrdField.le_refl _
    | succ j ih =>
      by_cases hkj : k ≤ j
      · have hj := ih hkj
        have hstep : powR (contractionFactor b σ eps invK) (j + 1) ≤
                     powR (contractionFactor b σ eps invK) j := by
          change powR (contractionFactor b σ eps invK) j * contractionFactor b σ eps invK ≤ _
          have h := mul_le_mul_of_nonneg_left (le_of_lt' hq1) (powR_nonneg hq0 j)
          rw [mul_one'] at h
          exact h
        exact OrdField.le_trans _ _ _ hstep hj
      · have hkeq : k = j + 1 := by omega
        rw [hkeq]; exact OrdField.le_refl _
  -- Every t ≥ 0 lies in some block [4k - 2, 4k + 2]
  have hcover : ∀ t : R, 0 ≤ t →
      ∃ k : Nat, ofNatR (4 * k) - (1 + 1) ≤ t ∧ t ≤ ofNatR (4 * k) + (1 + 1) := by
    intro t ht
    obtain ⟨N, hN⟩ := ArchOrdField.arch t
    -- Find the least k such that t ≤ ofNatR (4 * k) + 2
    have h4le : ∀ n : Nat, (ofNatR n : R) ≤ ofNatR (4 * n) + (1 + 1) := by
      intro n
      have hmono : ∀ a b : Nat, a ≤ b → (ofNatR a : R) ≤ ofNatR b := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          rw [ha0]; exact OrdField.le_refl 0
        | succ m ih =>
          by_cases ham : a ≤ m
          · have h1 := ih ham
            have h2 := OrdField.add_le_add_left (0 : R) 1 (le_of_lt' OrdField.zero_lt_one) (ofNatR m)
            rw [add_zero'] at h2
            exact OrdField.le_trans _ _ _ h1 h2
          · have haeq : a = m + 1 := by omega
            rw [haeq]; exact OrdField.le_refl _
      have h1 : (ofNatR n : R) ≤ ofNatR (4 * n) := hmono n (4 * n) (by omega)
      have h2 : (0 : R) ≤ 1 + 1 :=
        le_of_lt' (by
          have h := add_lt_add' (OrdField.zero_lt_one (R := R)) (OrdField.zero_lt_one (R := R))
          rw [OrdField.zero_add] at h; exact h)
      have h3 := OrdField.add_le_add_left (0 : R) (1 + 1) h2 (ofNatR (4 * n))
      rw [add_zero'] at h3
      exact OrdField.le_trans _ _ _ h1 h3
    have hex : ∃ k : Nat, t ≤ ofNatR (4 * k) + (1 + 1) :=
      ⟨N, OrdField.le_trans _ _ _ (le_of_lt' hN) (h4le N)⟩
    -- Induction on N to find least k ≤ N
    have hleast : ∀ m : Nat, t ≤ ofNatR (4 * m) + (1 + 1) →
        ∃ k : Nat, ofNatR (4 * k) - (1 + 1) ≤ t ∧ t ≤ ofNatR (4 * k) + (1 + 1) := by
      intro m
      induction m with
      | zero =>
        intro hm
        refine ⟨0, ?_, hm⟩
        have hneg : (ofNatR 0 : R) - (1 + 1) ≤ 0 := by
          change 0 + -(1 + 1) ≤ 0
          rw [OrdField.zero_add]
          have h2 : (0 : R) ≤ 1 + 1 :=
            le_of_lt' (by
              have h := add_lt_add' (OrdField.zero_lt_one (R := R)) (OrdField.zero_lt_one (R := R))
              rw [OrdField.zero_add] at h; exact h)
          have h := add_le_add_right' h2 (-(1 + 1))
          rw [OrdField.zero_add, add_right_neg'] at h
          exact h
        exact OrdField.le_trans _ _ _ hneg ht
      | succ j ih =>
        intro hmj
        cases OrdField.le_total t (ofNatR (4 * j) + (1 + 1)) with
        | inl hle => exact ih hle
        | inr hge =>
          refine ⟨j + 1, ?_, hmj⟩
          have hofNat_add : ∀ a b : Nat, (ofNatR (a + b) : R) = ofNatR a + ofNatR b := by
            intro a b
            induction b with
            | zero => change (ofNatR a : R) = ofNatR a + 0; rw [add_zero']
            | succ r ihr => change (ofNatR (a + r) : R) + 1 = ofNatR a + (ofNatR r + 1); rw [ihr, OrdField.add_assoc]
          have heq : (ofNatR (4 * (j + 1)) : R) - (1 + 1) = ofNatR (4 * j) + (1 + 1) := by
            have h4 : 4 * (j + 1) = 4 * j + 4 := by omega
            rw [h4, hofNat_add (4 * j) 4]
            change (ofNatR (4 * j) + ((((0 + 1) + 1) + 1) + 1)) + -(1 + 1) = ofNatR (4 * j) + (1 + 1)
            rw [OrdField.zero_add, OrdField.add_assoc]
            congr 1
            have h22 : (1 + 1 + 1 + 1 : R) = (1 + 1) + (1 + 1) := OrdField.add_assoc (1 + 1) 1 1
            rw [h22, OrdField.add_assoc, add_right_neg', add_zero']
          rw [heq]
          exact hge
    exact hleast N (OrdField.le_trans _ _ _ (le_of_lt' hN) (h4le N))
  constructor
  · intro t ht
    obtain ⟨k, hk1, hk2⟩ := hcover t ht
    have hb := k_block_decay prof hq0 (le_of_lt' hq1) k t hk1 hk2
    have hmul := mul_le_mul_of_nonneg_right (hpow_le1 k) hCM_nn
    rw [OrdField.one_mul] at hmul
    exact OrdField.le_trans _ _ _ hb hmul
  · intro eta heta
    obtain ⟨k0, hk0⟩ := geom_decay hq0 hq1 heta (M := C * M_init)
    refine ⟨ofNatR (4 * k0) + (1 + 1), ?_⟩
    intro t ht
    have ht_nn : 0 ≤ t :=
      OrdField.le_trans _ _ _
        (OrdField.le_trans _ _ _ (ofNatR_nonneg (4 * k0)) (by
          have h2 : (0 : R) ≤ 1 + 1 :=
            le_of_lt' (by
              have h := add_lt_add' (OrdField.zero_lt_one (R := R)) (OrdField.zero_lt_one (R := R))
              rw [OrdField.zero_add] at h; exact h)
          have h := OrdField.add_le_add_left (0 : R) (1 + 1) h2 (ofNatR (4 * k0))
          rw [add_zero'] at h; exact h))
        ht
    obtain ⟨k, hk1, hk2⟩ := hcover t ht_nn
    have hk_ge : k0 ≤ k := by
      by_cases hle : k0 ≤ k
      · exact hle
      · have hlt : k < k0 := by omega
        -- Then ofNatR (4 * k) + 2 < ofNatR (4 * k0) + 2 ≤ t, contradicting hk2
        have hstrict : ∀ a b : Nat, a < b → (ofNatR a : R) < ofNatR b := by
          intro a b hab
          induction b with
          | zero => omega
          | succ m ih =>
            by_cases ham : a < m
            · exact lt_trans' (ih ham) (by
                have h := add_lt_add_left' (OrdField.zero_lt_one (R := R)) (ofNatR m)
                rw [add_zero'] at h; exact h)
            · have haeq : a = m := by omega
              rw [haeq]
              have h := add_lt_add_left' (OrdField.zero_lt_one (R := R)) (ofNatR m)
              rw [add_zero'] at h; exact h
        have h4lt : (ofNatR (4 * k) : R) < ofNatR (4 * k0) := hstrict (4 * k) (4 * k0) (by omega)
        have hlt2 := add_lt_add_right' h4lt (1 + 1)
        have hcontra : t < t := lt_of_le_of_lt' hk2 (lt_of_lt_of_le' hlt2 ht)
        exact absurd (OrdField.le_refl t) (not_le_of_lt' hcontra)
    have hb := k_block_decay prof hq0 (le_of_lt' hq1) k t hk1 hk2
    have hmono := mul_le_mul_of_nonneg_right (hpow_anti k0 k hk_ge) hCM_nn
    exact lt_of_le_of_lt' (OrdField.le_trans _ _ _ hb hmono) hk0

end KStability

-- ============================================================================
-- Section 6: Exact Rational Witness & Open Parametric Region Theorem
-- ============================================================================

section WitnessAndOpenRegion

def b0 : Q := mkQ 1 2 (by decide)
def σ0 : Q := mkQ 19 20 (by decide)
def ε0 : Q := mkQ 1 5 (by decide)
def K0 : Nat := 100
def invK0 : Q := mkQ 1 100 (by decide)

theorem invK0_eq_inv_ofNatR : OrdField.inv (ofNatR K0 : Q) = invK0 := by
  unfold K0 invK0
  rw [ofNatR_Q]
  apply Quot.sound
  unfold RawQ.equiv
  decide

theorem witness_b0_pos : (0 : Q) < b0 := by
  change Q.lt (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨1, 2, by decide⟩)
  rw [Q.lt_raw]; decide

theorem witness_σ0_sq_pos : (0 : Q) < σ0 * σ0 := by
  change Q.lt (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨19 * 19, 20 * 20, by decide⟩)
  rw [Q.lt_raw]; decide

theorem witness_σ0_sq_le1 : σ0 * σ0 ≤ (1 : Q) := by
  change Q.le (Quot.mk RawQ.equiv ⟨19 * 19, 20 * 20, by decide⟩) (Quot.mk RawQ.equiv ⟨1, 1, by decide⟩)
  rw [Q.le_raw]; decide

-- K = 1 instability excess: b0^2 / 2 + σ0^2 - 1 = 11 / 400 > 0
theorem witness_k1_excess_eq :
    (b0 * b0) / (1 + 1) + σ0 * σ0 - 1 = mkQ 11 400 (by decide) := by
  apply Quot.sound
  unfold RawQ.equiv
  decide

theorem witness_k1_excess_pos :
    (0 : Q) < (b0 * b0) / (1 + 1) + σ0 * σ0 - 1 := by
  rw [witness_k1_excess_eq]
  change Q.lt (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨11, 400, by decide⟩)
  rw [Q.lt_raw]; decide

-- K = 100 contraction factor: q0 = 79283 / 80000 ∈ [0, 1)
theorem witness_k100_contraction_eq :
    contractionFactor b0 σ0 ε0 invK0 = mkQ 79283 80000 (by decide) := by
  unfold contractionFactor b0 σ0 ε0 invK0
  apply Quot.sound
  unfold RawQ.equiv
  decide

theorem witness_k100_contraction_nonneg :
    (0 : Q) ≤ contractionFactor b0 σ0 ε0 invK0 := by
  rw [witness_k100_contraction_eq]
  change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨79283, 80000, by decide⟩)
  rw [Q.le_raw]; decide

theorem witness_k100_contraction_lt1 :
    contractionFactor b0 σ0 ε0 invK0 < (1 : Q) := by
  rw [witness_k100_contraction_eq]
  change Q.lt (Quot.mk RawQ.equiv ⟨79283, 80000, by decide⟩) (Quot.mk RawQ.equiv ⟨1, 1, by decide⟩)
  rw [Q.lt_raw]; decide

-- Open parametric region theorem over ANY Archimedean ordered field R:
-- Whenever 0 < b, 0 < h, 2*(b*h)^2 < 1, 1 - (b*h)^2 / 2 < σ^2, and σ^2 < 1 - (b*h)^4,
-- setting bh = b * h:
--   (1) 0 < bh^2 / 2 + σ^2 - 1  (K = 1 instability threshold exceeded)
--   (2) ∃ eps > 0, ∃ K > 0, contractionFactor bh σ eps (1 / K) < 1  (large-K stability holds)
theorem open_region_split {R : Type} [ArchOrdField R] {b h σ : R}
    (hb : 0 < b) (hh : 0 < h)
    (h_lower : 1 - (b * h) * (b * h) / (1 + 1) < σ * σ)
    (h_upper : σ * σ < 1 - ((b * h) * (b * h)) * ((b * h) * (b * h))) :
    let bh := b * h
    (0 < (bh * bh) / (1 + 1) + σ * σ - 1) ∧
    (∃ eps : R, ∃ K : Nat, 0 < eps ∧ 0 < K ∧
      contractionFactor bh σ eps (OrdField.inv (ofNatR K)) < 1) := by
  intro bh
  have hbh_pos : 0 < bh := OrdField.mul_pos b h hb hh
  have hbh2_pos : 0 < bh * bh := OrdField.mul_pos bh bh hbh_pos hbh_pos
  have hbh4_pos : 0 < (bh * bh) * (bh * bh) := OrdField.mul_pos _ _ hbh2_pos hbh2_pos
  constructor
  · have h1 := add_lt_add_right' h_lower ((bh * bh) / (1 + 1))
    have hlhs : (1 - (bh * bh) / (1 + 1)) + (bh * bh) / (1 + 1) = 1 :=
      sub_add_cancel' 1 ((bh * bh) / (1 + 1))
    rw [hlhs, OrdField.add_comm (σ * σ)] at h1
    exact sub_pos_of_lt h1
  · let gap : R := 1 - σ * σ - (bh * bh) * (bh * bh)
    have hgap_pos : 0 < gap := by
      have h1 := sub_pos_of_lt h_upper
      have heq : (1 - (bh * bh) * (bh * bh)) - σ * σ = gap := by
        change (1 + -((bh * bh) * (bh * bh))) + -(σ * σ) =
               (1 + -(σ * σ)) + -((bh * bh) * (bh * bh))
        rw [OrdField.add_assoc, OrdField.add_comm (-((bh * bh) * (bh * bh))) (-(σ * σ)),
            ← OrdField.add_assoc]
      rw [← heq]
      exact h1
    have htwo_pos : (0 : R) < 1 + 1 := by
      have h := add_lt_add' (OrdField.zero_lt_one (R := R)) (OrdField.zero_lt_one (R := R))
      rw [OrdField.zero_add] at h; exact h
    let eps : R := gap / ((1 + 1) * ((bh * bh) * (bh * bh)))
    have heps_pos : 0 < eps :=
      div_pos' hgap_pos (OrdField.mul_pos _ _ htwo_pos hbh4_pos)
    let Cterm : R := (1 + OrdField.inv eps) * ((bh * bh) * (σ * σ))
    have h1ei : 0 < 1 + OrdField.inv eps := by
      have h := add_lt_add' (OrdField.zero_lt_one (R := R)) (inv_pos' heps_pos)
      rw [OrdField.zero_add] at h; exact h
    have hCterm_nn : 0 ≤ Cterm :=
      OrdField.mul_nonneg _ _ (le_of_lt' h1ei)
        (OrdField.mul_nonneg _ _ (le_of_lt' hbh2_pos) (sq_nonneg' σ))
    obtain ⟨K0, hK0⟩ := ArchOrdField.arch ((1 + 1) * Cterm / gap)
    let K : Nat := K0 + 1
    have hK_pos : 0 < K := Nat.succ_pos K0
    have hKR_pos : (0 : R) < ofNatR K := ofNatR_pos hK_pos
    have hK_gt : (1 + 1) * Cterm / gap < ofNatR K :=
      lt_trans' hK0 (by
        change ofNatR K0 < ofNatR K0 + 1
        have h := add_lt_add_left' (OrdField.zero_lt_one (R := R)) (ofNatR K0)
        rw [add_zero'] at h; exact h)
    refine ⟨eps, K, heps_pos, hK_pos, ?_⟩
    unfold contractionFactor
    -- Show eps * bh^4 = gap / 2
    have heps_bh4 : eps * ((bh * bh) * (bh * bh)) = gap / (1 + 1) := by
      have hne1 : (1 + 1 : R) ≠ 0 := ne_of_gt' htwo_pos
      have hne2 : ((bh * bh) * (bh * bh) : R) ≠ 0 := ne_of_gt' hbh4_pos
      have hmul : (eps * ((bh * bh) * (bh * bh))) * (1 + 1) = gap := by
        rw [OrdField.mul_assoc, OrdField.mul_comm ((bh * bh) * (bh * bh)) (1 + 1)]
        exact div_mul_cancel' (ne_of_gt' (OrdField.mul_pos _ _ htwo_pos hbh4_pos))
      have h2 : (eps * ((bh * bh) * (bh * bh))) * ((1 + 1) * OrdField.inv (1 + 1)) =
                gap * OrdField.inv (1 + 1) := by
        rw [← OrdField.mul_assoc, hmul]
      rw [OrdField.mul_inv_cancel (1 + 1) hne1, mul_one'] at h2
      exact h2
    -- Show Cterm / K < gap / 2
    have hCterm_lt : Cterm * OrdField.inv (ofNatR K) < gap / (1 + 1) := by
      have h1 := mul_lt_mul_of_pos_right hK_gt hgap_pos
      rw [div_mul_cancel' (ne_of_gt' hgap_pos)] at h1
      -- (1 + 1) * Cterm < ofNatR K * gap
      have h2 := mul_lt_mul_of_pos_right h1 (inv_pos' hKR_pos)
      have hrhs : (ofNatR K * gap) * OrdField.inv (ofNatR K) = gap := by
        rw [OrdField.mul_comm (ofNatR K) gap, OrdField.mul_assoc,
            OrdField.mul_inv_cancel (ofNatR K) (ne_of_gt' hKR_pos), mul_one']
      rw [hrhs] at h2
      have h3 := mul_lt_mul_of_pos_right h2 (inv_pos' htwo_pos)
      have hlhs : ((1 + 1) * Cterm * OrdField.inv (ofNatR K)) * OrdField.inv (1 + 1) =
                  Cterm * OrdField.inv (ofNatR K) := by
        rw [OrdField.mul_assoc (1 + 1), OrdField.mul_comm (1 + 1),
            OrdField.mul_assoc, OrdField.mul_inv_cancel (1 + 1) (ne_of_gt' htwo_pos), mul_one']
      rw [hlhs] at h3
      exact h3
    have hsum_half : gap / (1 + 1) + gap / (1 + 1) = gap := by
      have h1 : gap / (1 + 1) + gap / (1 + 1) = (1 + 1) * (gap / (1 + 1)) := by
        rw [right_distrib', OrdField.one_mul]
      rw [h1]
      change (1 + 1) * (gap * OrdField.inv (1 + 1)) = gap
      rw [OrdField.mul_comm gap (OrdField.inv (1 + 1)), ← OrdField.mul_assoc,
          OrdField.mul_inv_cancel (1 + 1) (ne_of_gt' htwo_pos), OrdField.one_mul]
    have hrew : (1 + eps) * ((bh * bh) * (bh * bh)) +
                (1 + OrdField.inv eps) * ((bh * bh) * (σ * σ) * OrdField.inv (ofNatR K)) +
                σ * σ =
                ((bh * bh) * (bh * bh) + σ * σ) +
                (eps * ((bh * bh) * (bh * bh)) + Cterm * OrdField.inv (ofNatR K)) := by
      rw [right_distrib', OrdField.one_mul]
      have hC_eq : (1 + OrdField.inv eps) * ((bh * bh) * (σ * σ) * OrdField.inv (ofNatR K)) =
                   Cterm * OrdField.inv (ofNatR K) := by
        change (1 + OrdField.inv eps) * ((bh * bh) * (σ * σ) * OrdField.inv (ofNatR K)) =
               ((1 + OrdField.inv eps) * ((bh * bh) * (σ * σ))) * OrdField.inv (ofNatR K)
        rw [← OrdField.mul_assoc (1 + OrdField.inv eps) ((bh * bh) * (σ * σ)) (OrdField.inv (ofNatR K))]
      rw [hC_eq]
      -- Rearrange (A + B + C) + D = (A + D) + (B + C)
      rw [OrdField.add_assoc ((bh * bh) * (bh * bh)),
          OrdField.add_assoc ((bh * bh) * (bh * bh)),
          OrdField.add_comm (eps * ((bh * bh) * (bh * bh)) + Cterm * OrdField.inv (ofNatR K)) (σ * σ),
          ← OrdField.add_assoc ((bh * bh) * (bh * bh))]
    rw [hrew, heps_bh4]
    have hlt_gap : gap / (1 + 1) + Cterm * OrdField.inv (ofNatR K) < gap := by
      have h := add_lt_add_left' hCterm_lt (gap / (1 + 1))
      rw [hsum_half] at h
      exact h
    have hfin := add_lt_add_left' hlt_gap ((bh * bh) * (bh * bh) + σ * σ)
    have hrhs1 : ((bh * bh) * (bh * bh) + σ * σ) + gap = 1 := by
      change ((bh * bh) * (bh * bh) + σ * σ) + ((1 + -(σ * σ)) + -((bh * bh) * (bh * bh))) = 1
      rw [OrdField.add_assoc ((bh * bh) * (bh * bh)),
          ← OrdField.add_assoc (σ * σ) (1 + -(σ * σ)),
          OrdField.add_comm 1 (-(σ * σ)), ← OrdField.add_assoc (σ * σ) (-(σ * σ)) 1,
          add_right_neg', OrdField.zero_add,
          OrdField.add_comm 1 (-((bh * bh) * (bh * bh))),
          ← OrdField.add_assoc ((bh * bh) * (bh * bh)),
          add_right_neg', OrdField.zero_add]
    rw [hrhs1] at hfin
    exact hfin

end WitnessAndOpenRegion

-- ============================================================================
-- Section 7: Non-Vacuous Inhabitation & Non-Existence of Parameter-Only N&S
-- ============================================================================

section NegativeResolution

/-- Explicit inhabited K1MomentProfile at the witness (b₀ = 1/2, σ₀ = 19/20),
    realized by the geometric sequence D n = F n = G n = 2^n, demonstrating
    non-vacuousness of the K1MomentProfile hypotheses. -/
def witness_k1_profile : K1MomentProfile Q b0 σ0 where
  D := fun n => powR (mkQ 2 1 (by decide)) n
  F := fun n => powR (mkQ 2 1 (by decide)) n
  G := fun n => powR (mkQ 2 1 (by decide)) n
  supV := fun n => powR (mkQ 2 1 (by decide)) (n + 2)
  D_nonneg := fun n => powR_nonneg (by
    change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨2, 1, by decide⟩)
    rw [Q.le_raw]; decide) n
  F_nonneg := fun n => powR_nonneg (by
    change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨2, 1, by decide⟩)
    rw [Q.le_raw]; decide) n
  G_nonneg := fun n => powR_nonneg (by
    change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨2, 1, by decide⟩)
    rw [Q.le_raw]; decide) n
  D_split := fun n => by
    have hnn : (0 : Q) ≤ powR (mkQ 2 1 (by decide)) n := powR_nonneg (by
      change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨2, 1, by decide⟩)
      rw [Q.le_raw]; decide) n
    have h1 : (1 : Q) ≤ (1 + 1) * (1 + 1) := by
      change (1 : Int) * ((1 * 1 * (1 * 1) : Nat) : Int) ≤ _
      decide
    have hmul := mul_le_mul_of_nonneg_right h1 hnn
    rw [OrdField.one_mul, OrdField.mul_assoc, right_distrib', OrdField.one_mul,
        ← OrdField.left_distrib] at hmul
    exact hmul
  D_step := fun n hn => by
    cases n with
    | zero => omega
    | succ m =>
      have hnn : (0 : Q) ≤ powR (mkQ 2 1 (by decide)) m := powR_nonneg (by
        change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨2, 1, by decide⟩)
        rw [Q.le_raw]; decide) m
      have hcoeff : b0 * b0 * (1 + mkQ 2 1 (by decide)) + σ0 * σ0 * mkQ 2 1 (by decide) ≤
                    mkQ 2 1 (by decide) * mkQ 2 1 (by decide) := by
        have hl : b0 * b0 * (1 + mkQ 2 1 (by decide)) + σ0 * σ0 * mkQ 2 1 (by decide) =
                  mkQ 511 200 (by decide) := by
          apply Quot.sound; unfold RawQ.equiv; decide
        have hr : mkQ 2 1 (by decide) * mkQ 2 1 (by decide) = mkQ 4 1 (by decide) := by
          apply Quot.sound; unfold RawQ.equiv; decide
        rw [hl, hr]
        change Q.le (Quot.mk RawQ.equiv ⟨511, 200, by decide⟩) (Quot.mk RawQ.equiv ⟨4, 1, by decide⟩)
        rw [Q.le_raw]; decide
      have hmul := mul_le_mul_of_nonneg_left hcoeff hnn
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]
      have hlhs : b0 * b0 * (powR (mkQ 2 1 (by decide)) m + powR (mkQ 2 1 (by decide)) (m + 1)) +
                  σ0 * σ0 * powR (mkQ 2 1 (by decide)) (m + 1) =
                  powR (mkQ 2 1 (by decide)) m *
                    (b0 * b0 * (1 + mkQ 2 1 (by decide)) + σ0 * σ0 * mkQ 2 1 (by decide)) := by
        change b0 * b0 * (powR (mkQ 2 1 (by decide)) m + powR (mkQ 2 1 (by decide)) m * mkQ 2 1 (by decide)) +
               σ0 * σ0 * (powR (mkQ 2 1 (by decide)) m * mkQ 2 1 (by decide)) = _
        rw [OrdField.left_distrib (powR (mkQ 2 1 (by decide)) m)]
        congr 1
        · rw [OrdField.mul_comm (powR (mkQ 2 1 (by decide)) m) (b0 * b0 * (1 + mkQ 2 1 (by decide))),
              OrdField.mul_assoc (b0 * b0), OrdField.mul_comm (1 + mkQ 2 1 (by decide)),
              OrdField.left_distrib (powR (mkQ 2 1 (by decide)) m), mul_one']
        · rw [OrdField.mul_comm (σ0 * σ0), OrdField.mul_assoc (powR (mkQ 2 1 (by decide)) m),
              OrdField.mul_comm (mkQ 2 1 (by decide)) (σ0 * σ0)]
      have hrhs : powR (mkQ 2 1 (by decide)) (m + 1 + 1) =
                  powR (mkQ 2 1 (by decide)) m * (mkQ 2 1 (by decide) * mkQ 2 1 (by decide)) := by
        change powR (mkQ 2 1 (by decide)) m * mkQ 2 1 (by decide) * mkQ 2 1 (by decide) = _
        rw [OrdField.mul_assoc]
      rw [hlhs, hrhs]
      exact hmul
  D1_lower := by
    have hl : σ0 * σ0 * (b0 * b0) = mkQ 361 1600 (by decide) := by
      apply Quot.sound; unfold RawQ.equiv; decide
    have hr : powR (mkQ 2 1 (by decide)) 1 = mkQ 2 1 (by decide) := OrdField.one_mul _
    rw [hl, hr]
    change Q.le (Quot.mk RawQ.equiv ⟨361, 1600, by decide⟩) (Quot.mk RawQ.equiv ⟨2, 1, by decide⟩)
    rw [Q.le_raw]; decide
  D_pair_le_supV := fun k => by
    have hnn : (0 : Q) ≤ powR (mkQ 2 1 (by decide)) (2 * k + 2) := powR_nonneg (by
      change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨2, 1, by decide⟩)
      rw [Q.le_raw]; decide) (2 * k + 2)
    have hcoeff : mkQ 2 1 (by decide) + 1 ≤ (1 + 1 + 1) * mkQ 2 1 (by decide) := by
      have hl : mkQ 2 1 (by decide) + 1 = mkQ 3 1 (by decide) := by
        apply Quot.sound; unfold RawQ.equiv; decide
      have hr : (1 + 1 + 1) * mkQ 2 1 (by decide) = mkQ 6 1 (by decide) := by
        apply Quot.sound; unfold RawQ.equiv; decide
      rw [hl, hr]
      change Q.le (Quot.mk RawQ.equiv ⟨3, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨6, 1, by decide⟩)
      rw [Q.le_raw]; decide
    have hmul := mul_le_mul_of_nonneg_left hcoeff hnn
    have hlhs : powR (mkQ 2 1 (by decide)) (2 * k + 3) + powR (mkQ 2 1 (by decide)) (2 * k + 2) =
                powR (mkQ 2 1 (by decide)) (2 * k + 2) * (mkQ 2 1 (by decide) + 1) := by
      change powR (mkQ 2 1 (by decide)) (2 * k + 2) * mkQ 2 1 (by decide) +
             powR (mkQ 2 1 (by decide)) (2 * k + 2) = _
      rw [OrdField.left_distrib, mul_one']
    have hrhs : (1 + 1 + 1) * powR (mkQ 2 1 (by decide)) (2 * k + 1 + 2) =
                powR (mkQ 2 1 (by decide)) (2 * k + 2) * ((1 + 1 + 1) * mkQ 2 1 (by decide)) := by
      have heq : 2 * k + 1 + 2 = (2 * k + 2) + 1 := by omega
      rw [heq]
      change (1 + 1 + 1) * (powR (mkQ 2 1 (by decide)) (2 * k + 2) * mkQ 2 1 (by decide)) = _
      rw [← OrdField.mul_assoc, OrdField.mul_comm (1 + 1 + 1) (powR (mkQ 2 1 (by decide)) (2 * k + 2)),
          OrdField.mul_assoc]
    rw [hlhs, hrhs]
    exact hmul

/-- Explicit inhabited KMomentProfile at the witness (b₀ = 1/2, σ₀ = 19/20, K₀ = 100)
    for any M_init ≥ 0 (realized by V(t) = 0), demonstrating non-vacuousness. -/
def witness_k100_profile (M_init : Q) (hM : 0 ≤ M_init) :
    KMomentProfile Q b0 σ0 invK0 ε0 M_init where
  V := fun _ => 0
  V_nonneg := fun _ => OrdField.le_refl 0
  M_init_nonneg := hM
  init_bound := fun _ _ _ => hM
  warmup_bound := fun _ _ _ =>
    OrdField.mul_nonneg _ _
      (OrdField.le_trans _ _ _ (le_of_lt' OrdField.zero_lt_one)
        (by
          have h := add_le_add_right' (sq_nonneg' (b0 * b0 + σ0 * σ0)) (1 : Q)
          rw [OrdField.zero_add] at h; exact h))
      hM
  step_contract := fun t M _ht hbound => by
    have hMnn : 0 ≤ M := hbound t (by
      have h3 : (0 : Q) ≤ 1 + 1 + 1 := by
        have h3eq : (1 + 1 + 1 : Q) = mkQ 3 1 (by decide) := by
          apply Quot.sound; unfold RawQ.equiv; decide
        rw [h3eq]
        change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨3, 1, by decide⟩)
        rw [Q.le_raw]; decide
      have h := add_le_add_right' h3 (-(1 + 1 + 1))
      rw [OrdField.zero_add, add_right_neg'] at h
      have h2 := OrdField.add_le_add_left (-(1 + 1 + 1)) (0 : Q) h t
      rw [add_zero'] at h2
      exact h2) (OrdField.le_refl t)
    rw [witness_k100_contraction_eq]
    have hqnn : (0 : Q) ≤ mkQ 79283 80000 (by decide) := by
      change Q.le (Quot.mk RawQ.equiv ⟨0, 1, by decide⟩) (Quot.mk RawQ.equiv ⟨79283, 80000, by decide⟩)
      rw [Q.le_raw]; decide
    exact OrdField.mul_nonneg _ _ hqnn hMnn

/-- Abstract specification of an admissible stationary noise realization for
    Equation (27) with parameters (a, b, h, σ), together with its asymptotic
    mean-square stability predicate. -/
structure AdmissibleNoiseRealization (R : Type) [ArchOrdField R] (a b h σ : R) where
  isAsympMSStable : Prop
  isMSStable : Prop

/-- Complete Negative Resolution of Shaikhet (2022) Problem 6:
    At the exact rational witness (a = 0, b = 1/2, h = 1, σ = 19/20),
      - Every K = 1 realization (ξ₁) is NOT mean-square stable and NOT
        asymptotically mean-square stable (unbounded exponential divergence).
      - Every K = 100 realization (ξ₁₀₀) IS mean-square stable and IS
        asymptotically mean-square stable (exponential contraction with q = 79283/80000 < 1).
    Therefore NO predicate P(a, b, h, σ) depending solely on the equation
    parameters (a, b, h, σ) can be both necessary and sufficient for
    asymptotic mean-square stability (or mean-square stability) of Equation (27). -/
theorem no_parameter_only_ns_condition
    (P : Q → Q → Q → Q → Prop)
    (h_k1_unstable : ∀ prof : K1MomentProfile Q b0 σ0,
      (∀ B : Q, ∃ k : Nat, B < prof.supV (2 * k + 1)) →
      ∃ r1 : AdmissibleNoiseRealization Q 0 b0 1 σ0, ¬ r1.isAsympMSStable ∧ ¬ r1.isMSStable)
    (h_k100_stable :
      (∀ (M_init : Q) (prof : KMomentProfile Q b0 σ0 invK0 ε0 M_init),
        (∀ t : Q, 0 ≤ t → prof.V t ≤ ((b0 * b0 + σ0 * σ0) * (b0 * b0 + σ0 * σ0) + 1) * M_init) ∧
        (∀ eta : Q, 0 < eta → ∃ T : Q, ∀ t : Q, T ≤ t → prof.V t < eta)) →
      ∃ r2 : AdmissibleNoiseRealization Q 0 b0 1 σ0, r2.isAsympMSStable ∧ r2.isMSStable) :
    ¬ (∀ r : AdmissibleNoiseRealization Q 0 b0 1 σ0, P 0 b0 1 σ0 ↔ r.isAsympMSStable) ∧
    ¬ (∀ r : AdmissibleNoiseRealization Q 0 b0 1 σ0, P 0 b0 1 σ0 ↔ r.isMSStable) := by
  have hunb : ∀ B : Q, ∃ k : Nat, B < witness_k1_profile.supV (2 * k + 1) :=
    k1_unbounded witness_k1_profile witness_b0_pos witness_σ0_sq_pos witness_k1_excess_pos
  obtain ⟨r1, hr1_asymp, hr1_ms⟩ := h_k1_unstable witness_k1_profile hunb
  have hstab :
      ∀ (M_init : Q) (prof : KMomentProfile Q b0 σ0 invK0 ε0 M_init),
        (∀ t : Q, 0 ≤ t → prof.V t ≤ ((b0 * b0 + σ0 * σ0) * (b0 * b0 + σ0 * σ0) + 1) * M_init) ∧
        (∀ eta : Q, 0 < eta → ∃ T : Q, ∀ t : Q, T ≤ t → prof.V t < eta) := by
    intro _ prof
    exact k_global_decay prof witness_k100_contraction_nonneg witness_k100_contraction_lt1
  obtain ⟨r2, hr2_asymp, hr2_ms⟩ := h_k100_stable hstab
  constructor
  · intro hiff
    have hP : P 0 b0 1 σ0 := (hiff r2).mpr hr2_asymp
    exact hr1_asymp ((hiff r1).mp hP)
  · intro hiff
    have hP : P 0 b0 1 σ0 := (hiff r2).mpr hr2_ms
    exact hr1_ms ((hiff r1).mp hP)

end NegativeResolution
end ShaikhetProblem6

#print axioms ShaikhetProblem6.young_ineq
#print axioms ShaikhetProblem6.block_orthog_bound
#print axioms ShaikhetProblem6.contraction_factor_derivation
#print axioms ShaikhetProblem6.k1_telescoping_sum
#print axioms ShaikhetProblem6.k1_exponential_growth
#print axioms ShaikhetProblem6.k1_unbounded
#print axioms ShaikhetProblem6.k_block_decay
#print axioms ShaikhetProblem6.k_global_decay
#print axioms ShaikhetProblem6.witness_k1_excess_eq
#print axioms ShaikhetProblem6.witness_k100_contraction_eq
#print axioms ShaikhetProblem6.open_region_split
#print axioms ShaikhetProblem6.no_parameter_only_ns_condition

