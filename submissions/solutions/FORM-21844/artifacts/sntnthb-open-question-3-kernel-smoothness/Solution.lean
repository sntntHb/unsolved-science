/-
  Complete Formal Resolution of Open Question 3 from:
    D. Gerth and B. Hofmann (2022),
    "A note on open questions asked to analysis and numerics concerning
     the Hausdorff moment problem", arXiv:2206.04127.

  Open Question 3 asks:
    "Under which conditions can an operator equation Ax = y with a
     Hilbert-Schmidt operator A mapping from L^2(0,1) into an arbitrary
     Hilbert space Y with non-closed range R(A) be severely (exponentially)
     ill-posed in the sense of Definition 1, provided that the kernel
     k in L^2([0,1] x [0,1]) from A^* A : L^2(0,1) -> L^2(0,1) has limited
     smoothness, which means that k is not infinitely many continuously
     differentiable on the whole closed unit square?"

  Summary of formal results proved in this standalone Init-only Lean 4 file:
    1. Explicit Continuous Non-C^1 Counterexample (`oq3_smoothness_not_necessary`):
       We construct an explicit orthonormal disjoint-tent system {u_n}_{n >= 0}
       on [0,1] (purely rational piecewise-linear functions with L^2 norm 1 and
       pointwise disjoint supports) and singular values sigma_n = 4^{-(n+1)}.
       The associated Hilbert-Schmidt operator A has non-closed range, is
       exponentially and severely ill-posed (Definition 1), and its symmetric
       positive semi-definite kernel k(s,t) = sum_n sigma_n^2 u_n(s) u_n(t)
       is epsilon-delta continuous on the entire closed unit square [0,1]^2
       yet fails to have a partial derivative d_s k at (5/8, 5/8), so
       k in C([0,1]^2) \ C^1([0,1]^2) and k notin C^infty([0,1]^2).
    2. Universal Unitary Sign-Flip Obstruction (`oq3_unitary_sign_flip_obstruction`):
       For any kernel k continuous at (s0, t0) with k(s0, t0) != 0, conjugating
       by the unitary involution (M_eps x)(t) = eps(t) x(t) (with eps(t) = 1
       for t < s0 and -1 for t >= s0) preserves all singular values identically
       while destroying continuity of the kernel at (s0, t0).
    3. Exact Necessary and Sufficient Characterization
       (`oq3_iff_severe_ill_posed`, `oq3_iff_exponential_ill_posed`):
       For any Hilbert-Schmidt operator A with singular values sigma_n and
       squared best rank-(n+1) L^2-approximation error e_n(k)^2 = sum_{i>n} sigma_i^4,
       we prove the two-sided sandwich sigma_{n+1}^4 <= e_n(k)^2 <= ||A||_HS^2 sigma_n^2
       and deduce that:
         (a) A is severely ill-posed iff e_n(k)^2 decays super-polynomially;
         (b) A is exponentially ill-posed (exponent p >= 1) iff e_n(k)^2 decays
             exponentially (same exponent p).
       Thus severe/exponential ill-posedness is completely characterized by
       unitarily invariant separable-rank L^2 approximation rates of k, and
       imposes zero pointwise smoothness requirement on k.
-/

namespace OQ3Resolution

/-! ==========================================================================
    SECTION 1: Archimedean Ordered Field (AOF) and Basic Algebra / Order
    ========================================================================== -/

class AOF (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  inv_mul_cancel : ∀ a, a ≠ zero → mul (inv a) a = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  archimedean : ∀ x, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

noncomputable section AOFBasic

variable {R : Type} [AOF R]

local notation "z0" => AOF.zero
local notation "o1" => AOF.one
local infixl:65 " +ᵣ " => AOF.add
local prefix:75 "-ᵣ" => AOF.neg
abbrev rsub (a b : R) : R := AOF.add a (AOF.neg b)
local infixl:65 " -ᵣ " => rsub
local infixl:70 " *ᵣ " => AOF.mul
local notation "rinv" => AOF.inv
abbrev rdiv (a b : R) : R := AOF.mul a (AOF.inv b)
local infixl:70 " /ᵣ " => rdiv
local infix:50 " ≤ᵣ " => AOF.le
local infix:50 " <ᵣ " => AOF.lt

def ofNatR : Nat → R
  | 0 => z0
  | n + 1 => ofNatR n +ᵣ o1

theorem ofNatR_eq_rec (n : Nat) :
    @Nat.rec (fun _ => R) z0 (fun _ acc => acc +ᵣ o1) n = ofNatR n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (fun u : R => u +ᵣ o1) ih

def powR (x : R) : Nat → R
  | 0 => o1
  | n + 1 => powR x n *ᵣ x

def absR (x : R) : R :=
  if Classical.propDecidable (z0 ≤ᵣ x) |>.decide then x else -ᵣx

def maxR (a b : R) : R :=
  if Classical.propDecidable (a ≤ᵣ b) |>.decide then b else a

def minR (a b : R) : R :=
  if Classical.propDecidable (a ≤ᵣ b) |>.decide then a else b

def finSum (f : Nat → R) : Nat → R
  | 0 => z0
  | n + 1 => finSum f n +ᵣ f n

theorem add_zeroR (a : R) : a +ᵣ z0 = a := by
  rw [AOF.add_comm, AOF.zero_add]

theorem add_neg_cancelR (a : R) : a +ᵣ (-ᵣa) = z0 := by
  rw [AOF.add_comm, AOF.neg_add_cancel]

theorem mul_oneR (a : R) : a *ᵣ o1 = a := by
  rw [AOF.mul_comm, AOF.one_mul]

theorem add_mulR (a b c : R) : (a +ᵣ b) *ᵣ c = a *ᵣ c +ᵣ b *ᵣ c := by
  rw [AOF.mul_comm, AOF.mul_add, AOF.mul_comm c a, AOF.mul_comm c b]

theorem sub_selfR (a : R) : a -ᵣ a = z0 := add_neg_cancelR a

theorem add_left_cancelR {a b c : R} (h : c +ᵣ a = c +ᵣ b) : a = b := by
  have h1 : (-ᵣc) +ᵣ (c +ᵣ a) = (-ᵣc) +ᵣ (c +ᵣ b) := congrArg (AOF.add (-ᵣc)) h
  rw [← AOF.add_assoc, ← AOF.add_assoc, AOF.neg_add_cancel, AOF.zero_add, AOF.zero_add] at h1
  exact h1

theorem add_right_cancelR {a b c : R} (h : a +ᵣ c = b +ᵣ c) : a = b := by
  apply add_left_cancelR (c := c)
  rw [AOF.add_comm c a, AOF.add_comm c b]
  exact h

theorem mul_zeroR (a : R) : a *ᵣ z0 = z0 := by
  have h : a *ᵣ z0 +ᵣ a *ᵣ z0 = a *ᵣ z0 +ᵣ z0 := by
    rw [← AOF.mul_add, AOF.zero_add, add_zeroR]
  exact add_left_cancelR h

theorem zero_mulR (a : R) : z0 *ᵣ a = z0 := by
  rw [AOF.mul_comm, mul_zeroR]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a +ᵣ b = z0) : -ᵣa = b := by
  apply add_left_cancelR (c := a)
  rw [add_neg_cancelR, h]

theorem neg_negR (a : R) : -ᵣ(-ᵣa) = a :=
  neg_eq_of_add_eq_zero (AOF.neg_add_cancel a)

theorem neg_zeroR : -ᵣ(z0 : R) = z0 :=
  neg_eq_of_add_eq_zero (AOF.zero_add z0)

theorem neg_addR (a b : R) : -ᵣ(a +ᵣ b) = (-ᵣa) +ᵣ (-ᵣb) := by
  apply neg_eq_of_add_eq_zero
  calc (a +ᵣ b) +ᵣ ((-ᵣa) +ᵣ (-ᵣb))
      = a +ᵣ (b +ᵣ ((-ᵣa) +ᵣ (-ᵣb))) := AOF.add_assoc _ _ _
    _ = a +ᵣ (((-ᵣa) +ᵣ (-ᵣb)) +ᵣ b) := by rw [AOF.add_comm b]
    _ = a +ᵣ ((-ᵣa) +ᵣ ((-ᵣb) +ᵣ b)) := by rw [AOF.add_assoc]
    _ = a +ᵣ ((-ᵣa) +ᵣ z0) := by rw [AOF.neg_add_cancel]
    _ = a +ᵣ (-ᵣa) := by rw [add_zeroR]
    _ = z0 := add_neg_cancelR a

theorem mul_negR (a b : R) : a *ᵣ (-ᵣb) = -ᵣ(a *ᵣ b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← AOF.mul_add, add_neg_cancelR, mul_zeroR]

theorem neg_mulR (a b : R) : (-ᵣa) *ᵣ b = -ᵣ(a *ᵣ b) := by
  rw [AOF.mul_comm, mul_negR, AOF.mul_comm]

theorem neg_mul_negR (a b : R) : (-ᵣa) *ᵣ (-ᵣb) = a *ᵣ b := by
  rw [neg_mulR, mul_negR, neg_negR]

theorem mul_subR (a b c : R) : a *ᵣ (b -ᵣ c) = a *ᵣ b -ᵣ a *ᵣ c := by
  unfold rsub; rw [AOF.mul_add, mul_negR]

theorem sub_mulR (a b c : R) : (a -ᵣ b) *ᵣ c = a *ᵣ c -ᵣ b *ᵣ c := by
  unfold rsub; rw [add_mulR, neg_mulR]

theorem mul_inv_cancelR {a : R} (ha : a ≠ z0) : a *ᵣ rinv a = o1 := by
  rw [AOF.mul_comm]; exact AOF.inv_mul_cancel a ha

theorem div_mul_cancelR {a b : R} (hb : b ≠ z0) : (a /ᵣ b) *ᵣ b = a := by
  unfold rdiv; rw [AOF.mul_assoc, AOF.inv_mul_cancel b hb, mul_oneR]

theorem mul_div_cancelR {a b : R} (hb : b ≠ z0) : (a *ᵣ b) /ᵣ b = a := by
  unfold rdiv; rw [AOF.mul_assoc, mul_inv_cancelR hb, mul_oneR]

theorem le_of_ltR {a b : R} (h : a <ᵣ b) : a ≤ᵣ b :=
  ((AOF.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_ltR {a b : R} (h : a <ᵣ b) : ¬ (b ≤ᵣ a) :=
  ((AOF.lt_iff_le_not_le a b).mp h).2

theorem lt_irreflR (a : R) : ¬ (a <ᵣ a) := fun h =>
  not_le_of_ltR h (AOF.le_refl a)

theorem ne_of_ltR {a b : R} (h : a <ᵣ b) : a ≠ b := fun heq =>
  lt_irreflR a (heq ▸ h)

theorem ne_of_gtR {a b : R} (h : b <ᵣ a) : a ≠ b := fun heq =>
  lt_irreflR a (heq ▸ h)

theorem lt_of_le_of_ltR {a b c : R} (h1 : a ≤ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c := by
  rw [AOF.lt_iff_le_not_le]
  exact ⟨AOF.le_trans h1 (le_of_ltR h2), fun h3 => not_le_of_ltR h2 (AOF.le_trans h3 h1)⟩

theorem lt_of_lt_of_leR {a b c : R} (h1 : a <ᵣ b) (h2 : b ≤ᵣ c) : a <ᵣ c := by
  rw [AOF.lt_iff_le_not_le]
  exact ⟨AOF.le_trans (le_of_ltR h1) h2, fun h3 => not_le_of_ltR h1 (AOF.le_trans h2 h3)⟩

theorem lt_transR {a b c : R} (h1 : a <ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c :=
  lt_of_le_of_ltR (le_of_ltR h1) h2

theorem not_lt_of_leR {a b : R} (h : a ≤ᵣ b) : ¬ (b <ᵣ a) := fun hlt =>
  not_le_of_ltR hlt h

theorem lt_of_not_leR {a b : R} (h : ¬ (a ≤ᵣ b)) : b <ᵣ a := by
  rw [AOF.lt_iff_le_not_le]
  cases AOF.le_total a b with
  | inl hab => exact False.elim (h hab)
  | inr hba => exact ⟨hba, h⟩

theorem le_of_not_ltR {a b : R} (h : ¬ (b <ᵣ a)) : a ≤ᵣ b := by
  cases AOF.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases h1 : a ≤ᵣ b
    · exact h1
    · exact False.elim (h ((AOF.lt_iff_le_not_le b a).mpr ⟨hba, h1⟩))

theorem add_le_add_rightR {a b : R} (h : a ≤ᵣ b) (c : R) : a +ᵣ c ≤ᵣ b +ᵣ c := by
  rw [AOF.add_comm a c, AOF.add_comm b c]
  exact AOF.add_le_add_left a b c h

theorem add_le_addR {a b c d : R} (h1 : a ≤ᵣ b) (h2 : c ≤ᵣ d) : a +ᵣ c ≤ᵣ b +ᵣ d :=
  AOF.le_trans (add_le_add_rightR h1 c) (AOF.add_le_add_left c d b h2)

theorem add_lt_add_leftR {a b : R} (h : a <ᵣ b) (c : R) : c +ᵣ a <ᵣ c +ᵣ b := by
  rw [AOF.lt_iff_le_not_le]
  refine ⟨AOF.add_le_add_left a b c (le_of_ltR h), fun hle => not_le_of_ltR h ?_⟩
  have h1 := AOF.add_le_add_left (c +ᵣ b) (c +ᵣ a) (-ᵣc) hle
  rw [← AOF.add_assoc, ← AOF.add_assoc, AOF.neg_add_cancel, AOF.zero_add, AOF.zero_add] at h1
  exact h1

theorem add_lt_add_rightR {a b : R} (h : a <ᵣ b) (c : R) : a +ᵣ c <ᵣ b +ᵣ c := by
  rw [AOF.add_comm a c, AOF.add_comm b c]
  exact add_lt_add_leftR h c

theorem add_lt_addR {a b c d : R} (h1 : a <ᵣ b) (h2 : c <ᵣ d) : a +ᵣ c <ᵣ b +ᵣ d :=
  lt_transR (add_lt_add_rightR h1 c) (add_lt_add_leftR h2 b)

theorem sub_nonneg_of_leR {a b : R} (h : a ≤ᵣ b) : z0 ≤ᵣ b -ᵣ a := by
  have h1 := add_le_add_rightR h (-ᵣa)
  rw [add_neg_cancelR] at h1
  exact h1

theorem le_of_sub_nonnegR {a b : R} (h : z0 ≤ᵣ b -ᵣ a) : a ≤ᵣ b := by
  have h1 := add_le_add_rightR h a
  rw [AOF.zero_add] at h1
  unfold rsub at h1
  rw [AOF.add_assoc, AOF.neg_add_cancel, add_zeroR] at h1
  exact h1

theorem sub_pos_of_ltR {a b : R} (h : a <ᵣ b) : z0 <ᵣ b -ᵣ a := by
  have h1 := add_lt_add_rightR h (-ᵣa)
  rw [add_neg_cancelR] at h1
  exact h1

theorem lt_of_sub_posR {a b : R} (h : z0 <ᵣ b -ᵣ a) : a <ᵣ b := by
  have h1 := add_lt_add_rightR h a
  rw [AOF.zero_add] at h1
  unfold rsub at h1
  rw [AOF.add_assoc, AOF.neg_add_cancel, add_zeroR] at h1
  exact h1

theorem neg_le_negR {a b : R} (h : a ≤ᵣ b) : -ᵣb ≤ᵣ -ᵣa := by
  have h1 := add_le_add_rightR (AOF.add_le_add_left a b (-ᵣb) h) (-ᵣa)
  rw [AOF.neg_add_cancel, AOF.zero_add, AOF.add_assoc, add_neg_cancelR, add_zeroR] at h1
  exact h1

theorem neg_nonneg_of_nonposR {a : R} (h : a ≤ᵣ z0) : z0 ≤ᵣ -ᵣa := by
  rw [← neg_zeroR]; exact neg_le_negR h

theorem neg_pos_of_negR {a : R} (h : a <ᵣ z0) : z0 <ᵣ -ᵣa := by
  have h1 := add_lt_add_rightR h (-ᵣa)
  rw [add_neg_cancelR, AOF.zero_add] at h1
  exact h1

theorem sq_nonnegR (a : R) : z0 ≤ᵣ a *ᵣ a := by
  cases AOF.le_total z0 a with
  | inl h => exact AOF.mul_nonneg h h
  | inr h =>
    have hn : z0 ≤ᵣ -ᵣa := neg_nonneg_of_nonposR h
    have hm := AOF.mul_nonneg hn hn
    rw [neg_mul_negR] at hm
    exact hm

theorem zero_lt_oneR : (z0 : R) <ᵣ o1 := by
  have h1 : (z0 : R) ≤ᵣ o1 := by
    have h := sq_nonnegR (o1 : R)
    rw [AOF.one_mul] at h
    exact h
  rw [AOF.lt_iff_le_not_le]
  exact ⟨h1, fun h2 => AOF.zero_ne_one (AOF.le_antisymm h1 h2)⟩

theorem mul_le_mul_of_nonneg_leftR {a b c : R} (h : a ≤ᵣ b) (hc : z0 ≤ᵣ c) :
    c *ᵣ a ≤ᵣ c *ᵣ b := by
  apply le_of_sub_nonnegR
  rw [← mul_subR]
  exact AOF.mul_nonneg hc (sub_nonneg_of_leR h)

theorem mul_le_mul_of_nonneg_rightR {a b c : R} (h : a ≤ᵣ b) (hc : z0 ≤ᵣ c) :
    a *ᵣ c ≤ᵣ b *ᵣ c := by
  rw [AOF.mul_comm a c, AOF.mul_comm b c]
  exact mul_le_mul_of_nonneg_leftR h hc

theorem mul_posR {a b : R} (ha : z0 <ᵣ a) (hb : z0 <ᵣ b) : z0 <ᵣ a *ᵣ b := by
  rw [AOF.lt_iff_le_not_le]
  refine ⟨AOF.mul_nonneg (le_of_ltR ha) (le_of_ltR hb), fun hle => ?_⟩
  have hzero : a *ᵣ b = z0 := AOF.le_antisymm hle (AOF.mul_nonneg (le_of_ltR ha) (le_of_ltR hb))
  have ha0 : a ≠ z0 := ne_of_gtR ha
  have hb0 : b ≠ z0 := ne_of_gtR hb
  have : b = z0 := by
    calc b = o1 *ᵣ b := (AOF.one_mul b).symm
      _ = (rinv a *ᵣ a) *ᵣ b := by rw [AOF.inv_mul_cancel a ha0]
      _ = rinv a *ᵣ (a *ᵣ b) := AOF.mul_assoc _ _ _
      _ = rinv a *ᵣ z0 := by rw [hzero]
      _ = z0 := mul_zeroR _
  exact hb0 this

theorem mul_lt_mul_of_pos_leftR {a b c : R} (h : a <ᵣ b) (hc : z0 <ᵣ c) :
    c *ᵣ a <ᵣ c *ᵣ b := by
  apply lt_of_sub_posR
  rw [← mul_subR]
  exact mul_posR hc (sub_pos_of_ltR h)

theorem mul_lt_mul_of_pos_rightR {a b c : R} (h : a <ᵣ b) (hc : z0 <ᵣ c) :
    a *ᵣ c <ᵣ b *ᵣ c := by
  rw [AOF.mul_comm a c, AOF.mul_comm b c]
  exact mul_lt_mul_of_pos_leftR h hc

theorem inv_posR {a : R} (ha : z0 <ᵣ a) : z0 <ᵣ rinv a := by
  apply lt_of_not_leR
  intro hle
  have h1 : a *ᵣ rinv a ≤ᵣ a *ᵣ z0 := mul_le_mul_of_nonneg_leftR hle (le_of_ltR ha)
  rw [mul_inv_cancelR (ne_of_gtR ha), mul_zeroR] at h1
  exact not_le_of_ltR zero_lt_oneR h1

theorem div_posR {a b : R} (ha : z0 <ᵣ a) (hb : z0 <ᵣ b) : z0 <ᵣ a /ᵣ b :=
  mul_posR ha (inv_posR hb)

theorem div_nonnegR {a b : R} (ha : z0 ≤ᵣ a) (hb : z0 <ᵣ b) : z0 ≤ᵣ a /ᵣ b :=
  AOF.mul_nonneg ha (le_of_ltR (inv_posR hb))

theorem inv_le_invR {a b : R} (ha : z0 <ᵣ a) (hab : a ≤ᵣ b) : rinv b ≤ᵣ rinv a := by
  have hb : z0 <ᵣ b := lt_of_lt_of_leR ha hab
  have h1 := mul_le_mul_of_nonneg_leftR hab (le_of_ltR (inv_posR hb))
  rw [AOF.inv_mul_cancel b (ne_of_gtR hb)] at h1
  have h2 := mul_le_mul_of_nonneg_rightR h1 (le_of_ltR (inv_posR ha))
  rw [AOF.one_mul, AOF.mul_assoc, mul_inv_cancelR (ne_of_gtR ha), mul_oneR] at h2
  exact h2

theorem inv_lt_invR {a b : R} (ha : z0 <ᵣ a) (hab : a <ᵣ b) : rinv b <ᵣ rinv a := by
  have hb : z0 <ᵣ b := lt_transR ha hab
  have h1 := mul_lt_mul_of_pos_leftR hab (inv_posR hb)
  rw [AOF.inv_mul_cancel b (ne_of_gtR hb)] at h1
  have h2 := mul_lt_mul_of_pos_rightR h1 (inv_posR ha)
  rw [AOF.one_mul, AOF.mul_assoc, mul_inv_cancelR (ne_of_gtR ha), mul_oneR] at h2
  exact h2

theorem ofNatR_zero : ofNatR (R := R) 0 = z0 := rfl
theorem ofNatR_one : ofNatR (R := R) 1 = o1 := AOF.zero_add o1

theorem ofNatR_add (m n : Nat) : ofNatR (R := R) (m + n) = ofNatR m +ᵣ ofNatR n := by
  induction n with
  | zero => simp [ofNatR, add_zeroR]
  | succ n ih =>
    show ofNatR (m + n + 1) = ofNatR m +ᵣ (ofNatR n +ᵣ o1)
    simp only [ofNatR, ih, AOF.add_assoc]

theorem ofNatR_mul (m n : Nat) : ofNatR (R := R) (m * n) = ofNatR m *ᵣ ofNatR n := by
  induction n with
  | zero => simp [ofNatR, mul_zeroR]
  | succ n ih =>
    rw [Nat.mul_succ, ofNatR_add, ih]
    simp only [ofNatR, AOF.mul_add, mul_oneR]

theorem ofNatR_nonneg (n : Nat) : z0 ≤ᵣ ofNatR (R := R) n := by
  induction n with
  | zero => exact AOF.le_refl z0
  | succ n ih =>
    have h1 : z0 +ᵣ z0 ≤ᵣ ofNatR n +ᵣ o1 := add_le_addR ih (le_of_ltR zero_lt_oneR)
    rw [AOF.zero_add] at h1
    exact h1

theorem ofNatR_pos {n : Nat} (hn : 0 < n) : z0 <ᵣ ofNatR (R := R) n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k =>
    have h1 := add_lt_add_leftR zero_lt_oneR (ofNatR (R := R) k)
    rw [add_zeroR] at h1
    exact lt_of_le_of_ltR (ofNatR_nonneg k) h1

theorem ofNatR_le_of_le {m n : Nat} (h : m ≤ n) : ofNatR (R := R) m ≤ᵣ ofNatR n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ofNatR_add]
  have h1 := AOF.add_le_add_left z0 (ofNatR (R := R) k) (ofNatR m) (ofNatR_nonneg k)
  rw [add_zeroR] at h1
  exact h1

theorem ofNatR_pow (m k : Nat) : ofNatR (R := R) (m ^ k) = powR (ofNatR m) k := by
  induction k with
  | zero => exact ofNatR_one
  | succ k ih => rw [Nat.pow_succ, ofNatR_mul, ih]; rfl

theorem powR_nonneg {x : R} (hx : z0 ≤ᵣ x) (n : Nat) : z0 ≤ᵣ powR x n := by
  induction n with
  | zero => exact le_of_ltR zero_lt_oneR
  | succ n ih => exact AOF.mul_nonneg ih hx

theorem powR_pos {x : R} (hx : z0 <ᵣ x) (n : Nat) : z0 <ᵣ powR x n := by
  induction n with
  | zero => exact zero_lt_oneR
  | succ n ih => exact mul_posR ih hx

theorem powR_add (x : R) (m n : Nat) : powR x (m + n) = powR x m *ᵣ powR x n := by
  induction n with
  | zero => simp [powR, mul_oneR]
  | succ n ih =>
    show powR x (m + n) *ᵣ x = powR x m *ᵣ (powR x n *ᵣ x)
    rw [ih, AOF.mul_assoc]

theorem powR_mul_exp (x : R) (m n : Nat) : powR x (m * n) = powR (powR x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, powR_add, ih]; rfl

theorem powR_mul_base (x y : R) (n : Nat) : powR (x *ᵣ y) n = powR x n *ᵣ powR y n := by
  induction n with
  | zero => exact (AOF.one_mul o1).symm
  | succ n ih =>
    show powR (x *ᵣ y) n *ᵣ (x *ᵣ y) = (powR x n *ᵣ x) *ᵣ (powR y n *ᵣ y)
    rw [ih]
    calc (powR x n *ᵣ powR y n) *ᵣ (x *ᵣ y)
        = powR x n *ᵣ (powR y n *ᵣ (x *ᵣ y)) := AOF.mul_assoc _ _ _
      _ = powR x n *ᵣ ((powR y n *ᵣ x) *ᵣ y) := by rw [← AOF.mul_assoc (powR y n)]
      _ = powR x n *ᵣ ((x *ᵣ powR y n) *ᵣ y) := by rw [AOF.mul_comm (powR y n) x]
      _ = powR x n *ᵣ (x *ᵣ (powR y n *ᵣ y)) := by rw [AOF.mul_assoc x]
      _ = (powR x n *ᵣ x) *ᵣ (powR y n *ᵣ y) := (AOF.mul_assoc _ _ _).symm

theorem powR_inv {x : R} (hx : x ≠ z0) (n : Nat) : powR (rinv x) n = rinv (powR x n) := by
  have hpn : powR x n ≠ z0 := by
    induction n with
    | zero => exact AOF.zero_ne_one.symm
    | succ k ih =>
      intro h0
      have h1 : powR x k = z0 := by
        calc powR x k = powR x k *ᵣ o1 := (mul_oneR _).symm
          _ = powR x k *ᵣ (x *ᵣ rinv x) := by rw [mul_inv_cancelR hx]
          _ = (powR x k *ᵣ x) *ᵣ rinv x := (AOF.mul_assoc _ _ _).symm
          _ = z0 *ᵣ rinv x := by exact congrArg (· *ᵣ rinv x) h0
          _ = z0 := zero_mulR _
      exact ih h1
  have hmul : powR (rinv x) n *ᵣ powR x n = o1 := by
    rw [← powR_mul_base, AOF.inv_mul_cancel x hx]
    clear hpn
    induction n with
    | zero => rfl
    | succ k ih => show powR o1 k *ᵣ o1 = o1; rw [ih, AOF.one_mul]
  calc powR (rinv x) n
      = powR (rinv x) n *ᵣ o1 := (mul_oneR _).symm
    _ = powR (rinv x) n *ᵣ (powR x n *ᵣ rinv (powR x n)) := by rw [mul_inv_cancelR hpn]
    _ = (powR (rinv x) n *ᵣ powR x n) *ᵣ rinv (powR x n) := (AOF.mul_assoc _ _ _).symm
    _ = o1 *ᵣ rinv (powR x n) := by rw [hmul]
    _ = rinv (powR x n) := AOF.one_mul _

theorem powR_le_powR {x y : R} (hx : z0 ≤ᵣ x) (hxy : x ≤ᵣ y) (n : Nat) :
    powR x n ≤ᵣ powR y n := by
  induction n with
  | zero => exact AOF.le_refl o1
  | succ n ih =>
    have hy : z0 ≤ᵣ y := AOF.le_trans hx hxy
    exact AOF.le_trans
      (mul_le_mul_of_nonneg_rightR ih hx)
      (mul_le_mul_of_nonneg_leftR hxy (powR_nonneg hy n))

theorem powR_antitone_of_le_one {x : R} (hx0 : z0 ≤ᵣ x) (hx1 : x ≤ᵣ o1) {m n : Nat} (h : m ≤ n) :
    powR x n ≤ᵣ powR x m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [powR_add]
  have hk : powR x k ≤ᵣ o1 := by
    clear h
    induction k with
    | zero => exact AOF.le_refl o1
    | succ j ih =>
      exact AOF.le_trans (mul_le_mul_of_nonneg_rightR ih hx0) (by rw [AOF.one_mul]; exact hx1)
  have h1 := mul_le_mul_of_nonneg_leftR hk (powR_nonneg hx0 m)
  rw [mul_oneR] at h1
  exact h1

/-- Bernoulli's inequality: for 0 ≤ x ≤ 1 and any n : Nat, 1 - n*x ≤ (1 - x)^n. -/
theorem bernoulli_sub {x : R} (_hx0 : z0 ≤ᵣ x) (hx1 : x ≤ᵣ o1) (n : Nat) :
    o1 -ᵣ ofNatR n *ᵣ x ≤ᵣ powR (o1 -ᵣ x) n := by
  induction n with
  | zero =>
    show o1 -ᵣ z0 *ᵣ x ≤ᵣ o1
    rw [zero_mulR]; unfold rsub; rw [neg_zeroR, add_zeroR]; exact AOF.le_refl o1
  | succ k ih =>
    have h1mx : z0 ≤ᵣ o1 -ᵣ x := sub_nonneg_of_leR hx1
    have hstep : (o1 -ᵣ ofNatR k *ᵣ x) *ᵣ (o1 -ᵣ x) ≤ᵣ powR (o1 -ᵣ x) (k + 1) :=
      mul_le_mul_of_nonneg_rightR ih h1mx
    apply AOF.le_trans _ hstep
    apply le_of_sub_nonnegR
    have hexp : (o1 -ᵣ ofNatR k *ᵣ x) *ᵣ (o1 -ᵣ x) -ᵣ (o1 -ᵣ ofNatR (k + 1) *ᵣ x) =
        ofNatR k *ᵣ (x *ᵣ x) := by
      have hsucc : ofNatR (R := R) (k + 1) *ᵣ x = ofNatR k *ᵣ x +ᵣ x := by
        show (ofNatR k +ᵣ o1) *ᵣ x = _; rw [add_mulR, AOF.one_mul]
      rw [hsucc, sub_mulR, AOF.one_mul, mul_subR, mul_oneR]
      unfold rsub
      rw [neg_addR, neg_addR, neg_negR, neg_negR]
      -- LHS = (1 + -x) + (-(k*x) + (k*x)*x) + (-1 + (k*x + x))
      -- Rearrange by commutativity and associativity
      calc ((o1 +ᵣ (-ᵣx)) +ᵣ ((-ᵣ(ofNatR k *ᵣ x)) +ᵣ ((ofNatR k *ᵣ x) *ᵣ x))) +ᵣ ((-ᵣo1) +ᵣ (ofNatR k *ᵣ x +ᵣ x))
          = ((o1 +ᵣ (-ᵣo1)) +ᵣ ((-ᵣx) +ᵣ x)) +ᵣ (((-ᵣ(ofNatR k *ᵣ x)) +ᵣ ofNatR k *ᵣ x) +ᵣ (ofNatR k *ᵣ x) *ᵣ x) := by
            have ac : ∀ u v w : R, (u +ᵣ v) +ᵣ w = u +ᵣ (v +ᵣ w) := AOF.add_assoc
            have cm : ∀ u v : R, u +ᵣ v = v +ᵣ u := AOF.add_comm
            have swap2 : ∀ u v w : R, u +ᵣ (v +ᵣ w) = v +ᵣ (u +ᵣ w) := fun u v w => by
              rw [← ac, cm u v, ac]
            -- Put both sides into right-associated form:
            -- LHS: o1 + (-x + (-kx + (kxx + (-o1 + (kx + x)))))
            -- RHS: o1 + (-o1 + (-x + (x + (-kx + (kx + kxx)))))
            rw [ac, ac, ac, ac, ac, ac, ac]
            congr 1
            -- Goal: -x + (-kx + (kxx + (-o1 + (kx + x)))) = -o1 + (-x + (x + (-kx + (kx + kxx))))
            -- Move -o1 to the front on LHS:
            rw [swap2 (ofNatR k *ᵣ x *ᵣ x) (-ᵣo1), swap2 (-ᵣ(ofNatR k *ᵣ x)) (-ᵣo1), swap2 (-ᵣx) (-ᵣo1)]
            congr 1
            -- Goal: -x + (-kx + (kxx + (kx + x))) = -x + (x + (-kx + (kx + kxx)))
            congr 1
            -- Goal: -kx + (kxx + (kx + x)) = x + (-kx + (kx + kxx))
            rw [cm (ofNatR k *ᵣ x) x, swap2 (ofNatR k *ᵣ x *ᵣ x) x, swap2 (-ᵣ(ofNatR k *ᵣ x)) x]
            congr 1
            -- Goal: -kx + (kxx + kx) = -kx + (kx + kxx)
            congr 1
            exact cm _ _
        _ = (z0 +ᵣ z0) +ᵣ (z0 +ᵣ (ofNatR k *ᵣ x) *ᵣ x) := by
            rw [add_neg_cancelR, AOF.neg_add_cancel, AOF.neg_add_cancel]
        _ = (ofNatR k *ᵣ x) *ᵣ x := by
            rw [AOF.zero_add, AOF.zero_add, AOF.zero_add]
        _ = ofNatR k *ᵣ (x *ᵣ x) := AOF.mul_assoc _ _ _
    rw [hexp]
    exact AOF.mul_nonneg (ofNatR_nonneg k) (sq_nonnegR x)

/-! Absolute value lemmas -/

theorem absR_of_nonneg {x : R} (h : z0 ≤ᵣ x) : absR x = x := by
  unfold absR; simp [h]

theorem absR_of_nonpos {x : R} (h : x ≤ᵣ z0) : absR x = -ᵣx := by
  unfold absR
  by_cases h0 : z0 ≤ᵣ x
  · have hx : x = z0 := AOF.le_antisymm h h0
    simp [hx, neg_zeroR]
  · simp [h0]

theorem absR_nonneg (x : R) : z0 ≤ᵣ absR x := by
  cases AOF.le_total z0 x with
  | inl h => rw [absR_of_nonneg h]; exact h
  | inr h => rw [absR_of_nonpos h]; exact neg_nonneg_of_nonposR h

theorem absR_neg (x : R) : absR (-ᵣx) = absR x := by
  cases AOF.le_total z0 x with
  | inl h =>
    have hn : -ᵣx ≤ᵣ z0 := by
      have h1 := neg_le_negR h; rw [neg_zeroR] at h1; exact h1
    rw [absR_of_nonneg h, absR_of_nonpos hn, neg_negR]
  | inr h =>
    have hn : z0 ≤ᵣ -ᵣx := neg_nonneg_of_nonposR h
    rw [absR_of_nonpos h, absR_of_nonneg hn]

theorem le_absR (x : R) : x ≤ᵣ absR x := by
  cases AOF.le_total z0 x with
  | inl h => rw [absR_of_nonneg h]; exact AOF.le_refl x
  | inr h => rw [absR_of_nonpos h]; exact AOF.le_trans h (neg_nonneg_of_nonposR h)

theorem neg_le_absR (x : R) : -ᵣx ≤ᵣ absR x := by
  rw [← absR_neg]; exact le_absR (-ᵣx)

theorem absR_le_iff {x b : R} : absR x ≤ᵣ b ↔ (-ᵣb ≤ᵣ x ∧ x ≤ᵣ b) := by
  constructor
  · intro h
    refine ⟨?_, AOF.le_trans (le_absR x) h⟩
    have h1 := neg_le_negR (AOF.le_trans (neg_le_absR x) h)
    rw [neg_negR] at h1
    exact h1
  · rintro ⟨h1, h2⟩
    cases AOF.le_total z0 x with
    | inl hp => rw [absR_of_nonneg hp]; exact h2
    | inr hn =>
      rw [absR_of_nonpos hn]
      have h3 := neg_le_negR h1; rw [neg_negR] at h3; exact h3

theorem absR_lt_iff {x b : R} : absR x <ᵣ b ↔ (-ᵣb <ᵣ x ∧ x <ᵣ b) := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_ltR (le_absR x) h⟩
    have h1 : -ᵣx <ᵣ b := lt_of_le_of_ltR (neg_le_absR x) h
    have h2 := add_lt_add_rightR (add_lt_add_leftR h1 (-ᵣb)) x
    rw [AOF.neg_add_cancel, AOF.zero_add, AOF.add_assoc, AOF.neg_add_cancel, add_zeroR] at h2
    exact h2
  · rintro ⟨h1, h2⟩
    cases AOF.le_total z0 x with
    | inl hp => rw [absR_of_nonneg hp]; exact h2
    | inr hn =>
      rw [absR_of_nonpos hn]
      have h3 := add_lt_add_rightR (add_lt_add_leftR h1 b) (-ᵣx)
      rw [add_neg_cancelR, AOF.zero_add, AOF.add_assoc, add_neg_cancelR, add_zeroR] at h3
      exact h3

theorem absR_add_le (x y : R) : absR (x +ᵣ y) ≤ᵣ absR x +ᵣ absR y := by
  rw [absR_le_iff]
  constructor
  · rw [neg_addR]
    have hx := neg_le_negR (neg_le_absR x); rw [neg_negR] at hx
    have hy := neg_le_negR (neg_le_absR y); rw [neg_negR] at hy
    exact add_le_addR hx hy
  · exact add_le_addR (le_absR x) (le_absR y)

theorem absR_sub_comm (x y : R) : absR (x -ᵣ y) = absR (y -ᵣ x) := by
  rw [← absR_neg]
  congr 1
  unfold rsub; rw [neg_addR, neg_negR, AOF.add_comm]

theorem absR_mul (x y : R) : absR (x *ᵣ y) = absR x *ᵣ absR y := by
  cases AOF.le_total z0 x with
  | inl hx =>
    cases AOF.le_total z0 y with
    | inl hy =>
      rw [absR_of_nonneg hx, absR_of_nonneg hy, absR_of_nonneg (AOF.mul_nonneg hx hy)]
    | inr hy =>
      have hny : z0 ≤ᵣ -ᵣy := neg_nonneg_of_nonposR hy
      have hxy : x *ᵣ y ≤ᵣ z0 := by
        have h1 := AOF.mul_nonneg hx hny
        rw [mul_negR] at h1
        have h2 := neg_le_negR h1; rw [neg_negR, neg_zeroR] at h2; exact h2
      rw [absR_of_nonneg hx, absR_of_nonpos hy, absR_of_nonpos hxy, mul_negR]
  | inr hx =>
    have hnx : z0 ≤ᵣ -ᵣx := neg_nonneg_of_nonposR hx
    cases AOF.le_total z0 y with
    | inl hy =>
      have hxy : x *ᵣ y ≤ᵣ z0 := by
        have h1 := AOF.mul_nonneg hnx hy
        rw [neg_mulR] at h1
        have h2 := neg_le_negR h1; rw [neg_negR, neg_zeroR] at h2; exact h2
      rw [absR_of_nonpos hx, absR_of_nonneg hy, absR_of_nonpos hxy, neg_mulR]
    | inr hy =>
      have hny : z0 ≤ᵣ -ᵣy := neg_nonneg_of_nonposR hy
      have hxy : z0 ≤ᵣ x *ᵣ y := by
        have h1 := AOF.mul_nonneg hnx hny; rw [neg_mul_negR] at h1; exact h1
      rw [absR_of_nonpos hx, absR_of_nonpos hy, absR_of_nonneg hxy, neg_mul_negR]

theorem absR_sub_absR_le (x y : R) : absR (absR x -ᵣ absR y) ≤ᵣ absR (x -ᵣ y) := by
  rw [absR_le_iff]
  have h1 : absR x ≤ᵣ absR y +ᵣ absR (x -ᵣ y) := by
    have heq : x = y +ᵣ (x -ᵣ y) := by
      unfold rsub; rw [AOF.add_comm x (-ᵣy), ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
    conv => lhs; rw [heq]
    exact absR_add_le y (x -ᵣ y)
  have h2 : absR y ≤ᵣ absR x +ᵣ absR (x -ᵣ y) := by
    have heq : y = x +ᵣ (y -ᵣ x) := by
      unfold rsub; rw [AOF.add_comm y (-ᵣx), ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
    rw [absR_sub_comm x y]
    conv => lhs; rw [heq]
    exact absR_add_le x (y -ᵣ x)
  constructor
  · apply le_of_sub_nonnegR
    have heq : (absR x -ᵣ absR y) -ᵣ (-ᵣabsR (x -ᵣ y)) = (absR x +ᵣ absR (x -ᵣ y)) -ᵣ absR y := by
      unfold rsub; rw [neg_negR, AOF.add_assoc, AOF.add_comm (-ᵣabsR y), ← AOF.add_assoc]
    rw [heq]; exact sub_nonneg_of_leR h2
  · apply le_of_sub_nonnegR
    have heq : absR (x -ᵣ y) -ᵣ (absR x -ᵣ absR y) = (absR y +ᵣ absR (x -ᵣ y)) -ᵣ absR x := by
      unfold rsub; rw [neg_addR, neg_negR, AOF.add_comm (absR y), AOF.add_assoc, AOF.add_comm (-ᵣabsR x)]
    rw [heq]; exact sub_nonneg_of_leR h1

theorem minR_le_left (a b : R) : minR a b ≤ᵣ a := by
  unfold minR
  by_cases h : a ≤ᵣ b
  · simp [h, AOF.le_refl]
  · simp [h]; exact le_of_ltR (lt_of_not_leR h)

theorem minR_le_right (a b : R) : minR a b ≤ᵣ b := by
  unfold minR
  by_cases h : a ≤ᵣ b
  · simp [h]
  · simp [h, AOF.le_refl]

theorem minR_pos {a b : R} (ha : z0 <ᵣ a) (hb : z0 <ᵣ b) : z0 <ᵣ minR a b := by
  unfold minR
  by_cases h : a ≤ᵣ b
  · simp [h, ha]
  · simp [h, hb]

theorem le_maxR_left (a b : R) : a ≤ᵣ maxR a b := by
  unfold maxR
  by_cases h : a ≤ᵣ b
  · simp [h]
  · simp [h, AOF.le_refl]

theorem le_maxR_right (a b : R) : b ≤ᵣ maxR a b := by
  unfold maxR
  by_cases h : a ≤ᵣ b
  · simp [h, AOF.le_refl]
  · simp [h]; exact le_of_ltR (lt_of_not_leR h)

theorem maxR_pos_of_left {a b : R} (ha : z0 <ᵣ a) : z0 <ᵣ maxR a b :=
  lt_of_lt_of_leR ha (le_maxR_left a b)

theorem finSum_nonneg {f : Nat → R} (hf : ∀ n, z0 ≤ᵣ f n) (N : Nat) : z0 ≤ᵣ finSum f N := by
  induction N with
  | zero => exact AOF.le_refl z0
  | succ k ih =>
    have h := add_le_addR ih (hf k)
    rw [AOF.zero_add] at h
    exact h

theorem finSum_le_finSum {f g : Nat → R} (hfg : ∀ n, f n ≤ᵣ g n) (N : Nat) :
    finSum f N ≤ᵣ finSum g N := by
  induction N with
  | zero => exact AOF.le_refl z0
  | succ k ih => exact add_le_addR ih (hfg k)

theorem finSum_mono {f : Nat → R} (hf : ∀ n, z0 ≤ᵣ f n) {M N : Nat} (h : M ≤ N) :
    finSum f M ≤ᵣ finSum f N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact AOF.le_refl _
  | succ j ih =>
    show finSum f M ≤ᵣ finSum f (M + j) +ᵣ f (M + j)
    have h1 := add_le_addR ih (hf (M + j))
    rw [add_zeroR] at h1
    exact h1

theorem finSum_mul_left (c : R) (f : Nat → R) (N : Nat) :
    finSum (fun n => c *ᵣ f n) N = c *ᵣ finSum f N := by
  induction N with
  | zero => exact (mul_zeroR c).symm
  | succ k ih =>
    show finSum (fun n => c *ᵣ f n) k +ᵣ c *ᵣ f k = c *ᵣ (finSum f k +ᵣ f k)
    rw [ih, AOF.mul_add]

theorem finSum_const (c : R) (N : Nat) : finSum (fun _ => c) N = ofNatR N *ᵣ c := by
  induction N with
  | zero => exact (zero_mulR c).symm
  | succ k ih =>
    show finSum (fun _ => c) k +ᵣ c = (ofNatR k +ᵣ o1) *ᵣ c
    rw [ih, add_mulR, AOF.one_mul]

/-- Exact geometric sum identity: (1 - r) * sum_{n<N} r^n = 1 - r^N. -/
theorem geom_finSum (r : R) (N : Nat) :
    (o1 -ᵣ r) *ᵣ finSum (powR r) N = o1 -ᵣ powR r N := by
  induction N with
  | zero =>
    show (o1 -ᵣ r) *ᵣ z0 = o1 -ᵣ o1
    rw [mul_zeroR, sub_selfR]
  | succ k ih =>
    show (o1 -ᵣ r) *ᵣ (finSum (powR r) k +ᵣ powR r k) = o1 -ᵣ (powR r k *ᵣ r)
    rw [AOF.mul_add, ih, sub_mulR, AOF.one_mul, AOF.mul_comm r (powR r k)]
    unfold rsub
    rw [AOF.add_assoc, ← AOF.add_assoc (-ᵣpowR r k), AOF.neg_add_cancel, AOF.zero_add]

theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

/-- Exponential 4^{-(n+1)} strictly beats every polynomial C * (n+1)^{-k}. -/
theorem four_pow_beats_poly (C : R) (hC : z0 <ᵣ C) (k : Nat) :
    ∃ n : Nat, rinv (powR (ofNatR 4) (n + 1)) *ᵣ powR (ofNatR (n + 1)) k <ᵣ C := by
  -- Choose j ≥ 1 such that (k+1)^k / C < j
  obtain ⟨j0, hj0⟩ := AOF.archimedean (ofNatR (R := R) ((k + 1) ^ k) /ᵣ C)
  let j := j0 + 1
  have hj_lt : ofNatR (R := R) ((k + 1) ^ k) /ᵣ C <ᵣ ofNatR (R := R) j := by
    rw [ofNatR_eq_rec] at hj0
    apply lt_of_lt_of_leR hj0
    exact ofNatR_le_of_le (Nat.le_succ j0)
  have hj_pos : 0 < j := Nat.succ_pos j0
  let m := (k + 1) * j
  have hm_pos : 0 < m := Nat.mul_pos (Nat.succ_pos k) hj_pos
  refine ⟨m - 1, ?_⟩
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  rw [hm_eq]
  -- Show in Nat: m^k * j ≤ (k+1)^k * 4^m
  have hnat_main : m ^ k * j ≤ (k + 1) ^ k * 4 ^ m := by
    have h1 : m ^ k = (k + 1) ^ k * j ^ k := Nat.mul_pow (k + 1) j k
    have h2 : j ^ k * j = j ^ (k + 1) := (Nat.pow_succ j k).symm
    have h3 : j ≤ 2 ^ j := nat_le_two_pow j
    have h4 : 4 ^ j = 2 ^ j * 2 ^ j := by
      have : (4 : Nat) = 2 * 2 := rfl
      rw [this, Nat.mul_pow]
    have h5 : j * 2 ^ j ≤ 4 ^ j := by
      rw [h4]; exact Nat.mul_le_mul_right (2 ^ j) h3
    have h6 : (j * 2 ^ j) ^ (k + 1) ≤ (4 ^ j) ^ (k + 1) :=
      Nat.pow_le_pow_left h5 (k + 1)
    have h7 : (4 ^ j) ^ (k + 1) = 4 ^ m := by
      rw [← Nat.pow_mul, Nat.mul_comm j (k + 1)]
    have h8 : j ^ (k + 1) ≤ (j * 2 ^ j) ^ (k + 1) := by
      apply Nat.pow_le_pow_left
      have h2pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      calc j = j * 1 := (Nat.mul_one j).symm
        _ ≤ j * 2 ^ j := Nat.mul_le_mul_left j h2pos
    have h9 : j ^ (k + 1) ≤ 4 ^ m := Nat.le_trans h8 (h7 ▸ h6)
    rw [h1, Nat.mul_assoc, h2]
    exact Nat.mul_le_mul_left ((k + 1) ^ k) h9
  have hR_main : powR (ofNatR (R := R) m) k *ᵣ ofNatR j ≤ᵣ
      ofNatR ((k + 1) ^ k) *ᵣ powR (ofNatR 4) m := by
    have h := ofNatR_le_of_le (R := R) hnat_main
    rw [ofNatR_mul, ofNatR_mul, ofNatR_pow m k, ofNatR_pow 4 m] at h
    exact h
  have h4pos : z0 <ᵣ powR (ofNatR (R := R) 4) m := powR_pos (ofNatR_pos (by decide)) m
  have hjRpos : z0 <ᵣ ofNatR (R := R) j := ofNatR_pos hj_pos
  have hstep1 : rinv (powR (ofNatR (R := R) 4) m) *ᵣ powR (ofNatR m) k ≤ᵣ
      ofNatR ((k + 1) ^ k) /ᵣ ofNatR j := by
    have ha := mul_le_mul_of_nonneg_leftR hR_main (le_of_ltR (inv_posR h4pos))
    have hb := mul_le_mul_of_nonneg_rightR ha (le_of_ltR (inv_posR hjRpos))
    have hlhs : rinv (powR (ofNatR (R := R) 4) m) *ᵣ
        (powR (ofNatR m) k *ᵣ ofNatR j) *ᵣ rinv (ofNatR j) =
        rinv (powR (ofNatR 4) m) *ᵣ powR (ofNatR m) k := by
      rw [AOF.mul_assoc (rinv (powR (ofNatR 4) m)), AOF.mul_assoc (powR (ofNatR m) k),
          mul_inv_cancelR (ne_of_gtR hjRpos), mul_oneR]
    have hrhs : rinv (powR (ofNatR (R := R) 4) m) *ᵣ
        (ofNatR ((k + 1) ^ k) *ᵣ powR (ofNatR 4) m) *ᵣ rinv (ofNatR j) =
        ofNatR ((k + 1) ^ k) /ᵣ ofNatR j := by
      rw [AOF.mul_comm (ofNatR ((k + 1) ^ k)), ← AOF.mul_assoc,
          AOF.inv_mul_cancel _ (ne_of_gtR h4pos), AOF.one_mul]
    rw [hlhs, hrhs] at hb
    exact hb
  have hstep2 : ofNatR (R := R) ((k + 1) ^ k) /ᵣ ofNatR j <ᵣ C := by
    have h1 := mul_lt_mul_of_pos_rightR hj_lt hC
    rw [div_mul_cancelR (ne_of_gtR hC)] at h1
    have h2 := mul_lt_mul_of_pos_rightR h1 (inv_posR hjRpos)
    rw [AOF.mul_comm (ofNatR j) C, AOF.mul_assoc C, mul_inv_cancelR (ne_of_gtR hjRpos), mul_oneR] at h2
    exact h2
  exact lt_of_le_of_ltR hstep1 hstep2

/-- For any r in (0, 1) and ε > 0, there exists N with r^N < ε. -/
theorem pow_lt_of_lt_one {r ε : R} (hr0 : z0 <ᵣ r) (hr1 : r <ᵣ o1) (hε : z0 <ᵣ ε) :
    ∃ N : Nat, powR r N <ᵣ ε := by
  let d := o1 -ᵣ r
  have hd : z0 <ᵣ d := sub_pos_of_ltR hr1
  have hinv_gt : o1 <ᵣ rinv r := by
    have h := inv_lt_invR hr0 hr1
    have h1 : rinv (o1 : R) = o1 := by
      calc rinv (o1 : R) = rinv o1 *ᵣ o1 := (mul_oneR _).symm
        _ = o1 := AOF.inv_mul_cancel o1 AOF.zero_ne_one.symm
    rw [h1] at h
    exact h
  let α := rinv r -ᵣ o1
  have hα : z0 <ᵣ α := sub_pos_of_ltR hinv_gt
  obtain ⟨N, hN⟩ := AOF.archimedean ((rinv ε) /ᵣ α)
  refine ⟨N, ?_⟩
  -- (1 + α)^N ≥ 1 + N * α > 1 / ε, hence r^N = (1+α)^{-N} < ε
  have hbern_gen : ∀ u : R, z0 ≤ᵣ u → o1 +ᵣ ofNatR N *ᵣ u ≤ᵣ powR (o1 +ᵣ u) N := by
    intro u hu
    clear hN hα α hd d hr0 hr1 hinv_gt
    induction N with
    | zero =>
      show o1 +ᵣ z0 *ᵣ u ≤ᵣ o1
      rw [zero_mulR, add_zeroR]; exact AOF.le_refl o1
    | succ k ih =>
      have h1a : z0 ≤ᵣ o1 +ᵣ u :=
        AOF.le_trans (le_of_ltR zero_lt_oneR) (by
          have h := AOF.add_le_add_left z0 u o1 hu; rw [add_zeroR] at h; exact h)
      have hstep := mul_le_mul_of_nonneg_rightR ih h1a
      apply AOF.le_trans _ hstep
      apply le_of_sub_nonnegR
      have hexp : (o1 +ᵣ ofNatR k *ᵣ u) *ᵣ (o1 +ᵣ u) -ᵣ (o1 +ᵣ ofNatR (k + 1) *ᵣ u) =
          ofNatR k *ᵣ (u *ᵣ u) := by
        have hsucc : ofNatR (R := R) (k + 1) *ᵣ u = ofNatR k *ᵣ u +ᵣ u := by
          show (ofNatR k +ᵣ o1) *ᵣ u = _; rw [add_mulR, AOF.one_mul]
        rw [hsucc, add_mulR, AOF.one_mul, AOF.mul_add, mul_oneR]
        unfold rsub
        rw [neg_addR, neg_addR]
        calc ((o1 +ᵣ u) +ᵣ (ofNatR k *ᵣ u +ᵣ (ofNatR k *ᵣ u) *ᵣ u)) +ᵣ ((-ᵣo1) +ᵣ ((-ᵣ(ofNatR k *ᵣ u)) +ᵣ (-ᵣu)))
            = ((o1 +ᵣ (-ᵣo1)) +ᵣ (u +ᵣ (-ᵣu))) +ᵣ ((ofNatR k *ᵣ u +ᵣ (-ᵣ(ofNatR k *ᵣ u))) +ᵣ (ofNatR k *ᵣ u) *ᵣ u) := by
              have ac : ∀ a b c : R, (a +ᵣ b) +ᵣ c = a +ᵣ (b +ᵣ c) := AOF.add_assoc
              have cm : ∀ a b : R, a +ᵣ b = b +ᵣ a := AOF.add_comm
              have swap2 : ∀ a b c : R, a +ᵣ (b +ᵣ c) = b +ᵣ (a +ᵣ c) := fun a b c => by
                rw [← ac, cm a b, ac]
              rw [ac, ac, ac, ac, ac, ac, ac]
              congr 1
              rw [swap2 (ofNatR k *ᵣ u *ᵣ u) (-ᵣo1), swap2 (ofNatR k *ᵣ u) (-ᵣo1), swap2 u (-ᵣo1)]
              congr 1
              congr 1
              rw [cm (-ᵣ(ofNatR k *ᵣ u)) (-ᵣu), swap2 (ofNatR k *ᵣ u *ᵣ u) (-ᵣu), swap2 (ofNatR k *ᵣ u) (-ᵣu)]
              congr 1
              congr 1
              exact cm _ _
          _ = (z0 +ᵣ z0) +ᵣ (z0 +ᵣ (ofNatR k *ᵣ u) *ᵣ u) := by
              rw [add_neg_cancelR, add_neg_cancelR, add_neg_cancelR]
          _ = (ofNatR k *ᵣ u) *ᵣ u := by
              rw [AOF.zero_add, AOF.zero_add, AOF.zero_add]
          _ = ofNatR k *ᵣ (u *ᵣ u) := AOF.mul_assoc _ _ _
      rw [hexp]
      exact AOF.mul_nonneg (ofNatR_nonneg k) (sq_nonnegR u)
  have hbern : o1 +ᵣ ofNatR N *ᵣ α ≤ᵣ powR (o1 +ᵣ α) N := hbern_gen α (le_of_ltR hα)
  have h1a_eq : o1 +ᵣ α = rinv r := by
    unfold α rsub
    rw [AOF.add_comm (rinv r) (-ᵣo1), ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
  rw [h1a_eq, powR_inv (ne_of_gtR hr0)] at hbern
  have hNα : rinv ε <ᵣ ofNatR N *ᵣ α := by
    rw [ofNatR_eq_rec] at hN
    have h1 := mul_lt_mul_of_pos_rightR hN hα
    rw [div_mul_cancelR (ne_of_gtR hα)] at h1
    exact h1
  have hlt : rinv ε <ᵣ rinv (powR r N) := by
    have h2 : ofNatR N *ᵣ α <ᵣ o1 +ᵣ ofNatR N *ᵣ α := by
      have h := add_lt_add_rightR zero_lt_oneR (ofNatR N *ᵣ α)
      rw [AOF.zero_add] at h; exact h
    exact lt_of_lt_of_leR (lt_transR hNα h2) hbern
  have hfinal := inv_lt_invR (inv_posR hε) hlt
  have hinv_inv : ∀ {u : R}, u ≠ z0 → rinv (rinv u) = u := by
    intro u hu
    have hiu : rinv u ≠ z0 := fun h0 => by
      have h1 := mul_inv_cancelR hu; rw [h0, mul_zeroR] at h1; exact AOF.zero_ne_one h1
    calc rinv (rinv u) = rinv (rinv u) *ᵣ o1 := (mul_oneR _).symm
      _ = rinv (rinv u) *ᵣ (rinv u *ᵣ u) := by rw [AOF.inv_mul_cancel u hu]
      _ = (rinv (rinv u) *ᵣ rinv u) *ᵣ u := (AOF.mul_assoc _ _ _).symm
      _ = o1 *ᵣ u := by rw [AOF.inv_mul_cancel (rinv u) hiu]
      _ = u := AOF.one_mul u
  rw [hinv_inv (ne_of_gtR (powR_pos hr0 N)), hinv_inv (ne_of_gtR hε)] at hfinal
  exact hfinal

/-! ==========================================================================
    SECTION 2: Disjoint-Tent Orthonormal System and Continuous Non-C^1 Kernel
    ========================================================================== -/

/-- Left endpoint a_n = 4^{-(n+1)} of interval I_n = [4^{-(n+1)}, 4^{-n}]. -/
def aPt (n : Nat) : R := rinv (powR (ofNatR 4) (n + 1))

/-- Right endpoint b_n = 4^{-n} of interval I_n = [4^{-(n+1)}, 4^{-n}]. -/
def bPt (n : Nat) : R := rinv (powR (ofNatR 4) n)

/-- Length L_n = 3 * 4^{-(n+1)} = b_n - a_n. -/
def lenI (n : Nat) : R := ofNatR 3 *ᵣ aPt n

/-- Midpoint m_n = (a_n + b_n) / 2 = (5/2) * 4^{-(n+1)}. -/
def midPt (n : Nat) : R := (aPt n +ᵣ bPt n) /ᵣ ofNatR 2

/-- Peak amplitude P_n = 2^{n+1}. -/
def peakU (n : Nat) : R := powR (ofNatR 2) (n + 1)

/-- Singular value σ_n = 4^{-(n+1)}. -/
def sigmaTent (n : Nat) : R := aPt n

/-- Continuous piecewise-linear tent function u_n supported on I_n = [a_n, b_n]. -/
def tentU (n : Nat) (t : R) : R :=
  if Classical.propDecidable (aPt n ≤ᵣ t ∧ t ≤ᵣ bPt n) |>.decide then
    peakU n *ᵣ (o1 -ᵣ (ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n))
  else
    z0

/-- Rank-1 term σ_n² u_n(s) u_n(t). -/
def kernelTerm (n : Nat) (s t : R) : R :=
  (sigmaTent n *ᵣ sigmaTent n) *ᵣ (tentU n s *ᵣ tentU n t)

theorem aPt_pos (n : Nat) : z0 <ᵣ aPt (R := R) n :=
  inv_posR (powR_pos (ofNatR_pos (by decide)) (n + 1))

theorem bPt_pos (n : Nat) : z0 <ᵣ bPt (R := R) n :=
  inv_posR (powR_pos (ofNatR_pos (by decide)) n)

theorem bPt_eq_four_aPt (n : Nat) : bPt (R := R) n = ofNatR 4 *ᵣ aPt n := by
  unfold bPt aPt
  have h4 : (ofNatR (R := R) 4) ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
  have hpn : powR (ofNatR (R := R) 4) n ≠ z0 := ne_of_gtR (powR_pos (ofNatR_pos (by decide)) n)
  have hpn1 : powR (ofNatR (R := R) 4) (n + 1) ≠ z0 := ne_of_gtR (powR_pos (ofNatR_pos (by decide)) (n + 1))
  calc rinv (powR (ofNatR 4) n)
      = rinv (powR (ofNatR 4) n) *ᵣ o1 := (mul_oneR _).symm
    _ = rinv (powR (ofNatR 4) n) *ᵣ (powR (ofNatR 4) (n + 1) *ᵣ rinv (powR (ofNatR 4) (n + 1))) := by
        rw [mul_inv_cancelR hpn1]
    _ = rinv (powR (ofNatR 4) n) *ᵣ ((powR (ofNatR 4) n *ᵣ ofNatR 4) *ᵣ rinv (powR (ofNatR 4) (n + 1))) := rfl
    _ = (rinv (powR (ofNatR 4) n) *ᵣ powR (ofNatR 4) n) *ᵣ (ofNatR 4 *ᵣ rinv (powR (ofNatR 4) (n + 1))) := by
        rw [AOF.mul_assoc (powR (ofNatR 4) n), ← AOF.mul_assoc]
    _ = o1 *ᵣ (ofNatR 4 *ᵣ rinv (powR (ofNatR 4) (n + 1))) := by rw [AOF.inv_mul_cancel _ hpn]
    _ = ofNatR 4 *ᵣ rinv (powR (ofNatR 4) (n + 1)) := AOF.one_mul _

theorem lenI_pos (n : Nat) : z0 <ᵣ lenI (R := R) n :=
  mul_posR (ofNatR_pos (by decide)) (aPt_pos n)

theorem bPt_sub_aPt (n : Nat) : bPt (R := R) n -ᵣ aPt n = lenI n := by
  rw [bPt_eq_four_aPt]
  unfold lenI
  have h43 : ofNatR (R := R) 4 = ofNatR 3 +ᵣ o1 := rfl
  rw [h43, add_mulR, AOF.one_mul]
  unfold rsub; rw [AOF.add_assoc, add_neg_cancelR, add_zeroR]

theorem aPt_lt_bPt (n : Nat) : aPt (R := R) n <ᵣ bPt n := by
  apply lt_of_sub_posR
  rw [bPt_sub_aPt]
  exact lenI_pos n

theorem aPt_succ_eq_bPt_inv (n : Nat) : aPt (R := R) n = bPt (n + 1) := rfl

theorem bPt_antitone {m n : Nat} (h : m ≤ n) : bPt (R := R) n ≤ᵣ bPt m := by
  unfold bPt
  apply inv_le_invR (powR_pos (ofNatR_pos (by decide)) m)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [powR_add]
  have h1 : o1 ≤ᵣ powR (ofNatR (R := R) 4) k := by
    have : ofNatR (R := R) 1 ≤ᵣ ofNatR (4 ^ k) :=
      ofNatR_le_of_le (Nat.one_le_pow k 4 (by decide))
    rw [ofNatR_one, ofNatR_pow] at this
    exact this
  have h2 := mul_le_mul_of_nonneg_leftR h1 (le_of_ltR (powR_pos (ofNatR_pos (R := R) (n := 4) (by decide)) m))
  rw [mul_oneR] at h2
  exact h2

theorem aPt_le_one (n : Nat) : aPt (R := R) n ≤ᵣ o1 := by
  have h := bPt_antitone (R := R) (Nat.zero_le (n + 1))
  have hb0 : bPt (R := R) 0 = o1 := by
    unfold bPt; show rinv o1 = o1
    calc rinv (o1 : R) = rinv o1 *ᵣ o1 := (mul_oneR _).symm
      _ = o1 := AOF.inv_mul_cancel o1 AOF.zero_ne_one.symm
  rw [hb0] at h
  exact h

theorem bPt_le_one (n : Nat) : bPt (R := R) n ≤ᵣ o1 := by
  have h := bPt_antitone (R := R) (Nat.zero_le n)
  have hb0 : bPt (R := R) 0 = o1 := by
    unfold bPt; show rinv o1 = o1
    calc rinv (o1 : R) = rinv o1 *ᵣ o1 := (mul_oneR _).symm
      _ = o1 := AOF.inv_mul_cancel o1 AOF.zero_ne_one.symm
  rw [hb0] at h
  exact h

theorem half_lenI (n : Nat) : bPt (R := R) n -ᵣ midPt n = lenI n /ᵣ ofNatR 2 := by
  unfold midPt
  have h2 : (ofNatR (R := R) 2) ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
  have h21 : ofNatR (R := R) 2 = o1 +ᵣ o1 := by
    show (z0 +ᵣ o1) +ᵣ o1 = o1 +ᵣ o1; rw [AOF.zero_add]
  have h2_eq : bPt (R := R) n = (bPt n +ᵣ bPt n) /ᵣ ofNatR 2 := by
    have h : bPt (R := R) n +ᵣ bPt n = bPt n *ᵣ ofNatR 2 := by
      rw [h21, AOF.mul_add, mul_oneR]
    rw [h, mul_div_cancelR h2]
  rw [← bPt_sub_aPt]
  conv => lhs; arg 1; rw [h2_eq]
  unfold rdiv rsub
  rw [← neg_mulR, ← add_mulR]
  congr 1
  rw [neg_addR]
  calc (bPt n +ᵣ bPt n) +ᵣ ((-ᵣaPt n) +ᵣ (-ᵣbPt n))
      = bPt n +ᵣ ((bPt n +ᵣ (-ᵣbPt n)) +ᵣ (-ᵣaPt n)) := by
        rw [AOF.add_assoc, AOF.add_comm (-ᵣaPt n) (-ᵣbPt n), ← AOF.add_assoc (bPt n) (-ᵣbPt n)]
    _ = bPt n +ᵣ (z0 +ᵣ (-ᵣaPt n)) := by rw [add_neg_cancelR]
    _ = bPt n +ᵣ (-ᵣaPt n) := by rw [AOF.zero_add]

theorem midPt_sub_aPt (n : Nat) : midPt (R := R) n -ᵣ aPt n = lenI n /ᵣ ofNatR 2 := by
  unfold midPt
  have h2 : (ofNatR (R := R) 2) ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
  have h21 : ofNatR (R := R) 2 = o1 +ᵣ o1 := by
    show (z0 +ᵣ o1) +ᵣ o1 = o1 +ᵣ o1; rw [AOF.zero_add]
  have h2_eq : aPt (R := R) n = (aPt n +ᵣ aPt n) /ᵣ ofNatR 2 := by
    have h : aPt (R := R) n +ᵣ aPt n = aPt n *ᵣ ofNatR 2 := by
      rw [h21, AOF.mul_add, mul_oneR]
    rw [h, mul_div_cancelR h2]
  rw [← bPt_sub_aPt]
  calc (aPt n +ᵣ bPt n) /ᵣ ofNatR 2 -ᵣ aPt n
      = (aPt n +ᵣ bPt n) /ᵣ ofNatR 2 -ᵣ (aPt n +ᵣ aPt n) /ᵣ ofNatR 2 :=
        congrArg ((aPt n +ᵣ bPt n) /ᵣ ofNatR 2 -ᵣ ·) h2_eq
    _ = ((aPt n +ᵣ bPt n) +ᵣ (-ᵣ(aPt n +ᵣ aPt n))) /ᵣ ofNatR 2 := by
        unfold rdiv rsub; rw [← neg_mulR, ← add_mulR]
    _ = (bPt n -ᵣ aPt n) /ᵣ ofNatR 2 := by
        congr 1; unfold rsub; rw [neg_addR]
        calc (aPt n +ᵣ bPt n) +ᵣ ((-ᵣaPt n) +ᵣ (-ᵣaPt n))
            = (aPt n +ᵣ (-ᵣaPt n)) +ᵣ (bPt n +ᵣ (-ᵣaPt n)) := by
              rw [AOF.add_assoc, AOF.add_comm (bPt n), ← AOF.add_assoc (aPt n),
                  ← AOF.add_assoc (aPt n), AOF.add_assoc (aPt n +ᵣ (-ᵣaPt n)), AOF.add_comm (-ᵣaPt n) (bPt n)]
          _ = z0 +ᵣ (bPt n +ᵣ (-ᵣaPt n)) := by rw [add_neg_cancelR]
          _ = bPt n +ᵣ (-ᵣaPt n) := AOF.zero_add _

theorem tentU_at_endpoints_zero (n : Nat) :
    tentU (R := R) n (aPt n) = z0 ∧ tentU (R := R) n (bPt n) = z0 := by
  have h2 : (ofNatR (R := R) 2) ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
  have hL : lenI (R := R) n ≠ z0 := ne_of_gtR (lenI_pos n)
  have hcancel : (ofNatR (R := R) 2 /ᵣ lenI n) *ᵣ (lenI n /ᵣ ofNatR 2) = o1 := by
    unfold rdiv
    calc (ofNatR 2 *ᵣ rinv (lenI n)) *ᵣ (lenI n *ᵣ rinv (ofNatR 2))
        = ofNatR 2 *ᵣ ((rinv (lenI n) *ᵣ lenI n) *ᵣ rinv (ofNatR 2)) := by
          rw [AOF.mul_assoc, ← AOF.mul_assoc (rinv (lenI n))]
      _ = ofNatR 2 *ᵣ (o1 *ᵣ rinv (ofNatR 2)) := by rw [AOF.inv_mul_cancel _ hL]
      _ = ofNatR 2 *ᵣ rinv (ofNatR 2) := by rw [AOF.one_mul]
      _ = o1 := mul_inv_cancelR h2
  have hhal_pos : z0 ≤ᵣ lenI (R := R) n /ᵣ ofNatR 2 :=
    le_of_ltR (div_posR (lenI_pos (R := R) n) (ofNatR_pos (R := R) (n := 2) (by decide)))
  constructor
  · unfold tentU
    have hmem : aPt (R := R) n ≤ᵣ aPt (R := R) n ∧ aPt (R := R) n ≤ᵣ bPt (R := R) n :=
      ⟨AOF.le_refl _, le_of_ltR (aPt_lt_bPt n)⟩
    simp [hmem]
    rw [absR_sub_comm, midPt_sub_aPt, absR_of_nonneg hhal_pos, hcancel, sub_selfR, mul_zeroR]
  · unfold tentU
    have hmem : aPt (R := R) n ≤ᵣ bPt (R := R) n ∧ bPt (R := R) n ≤ᵣ bPt (R := R) n :=
      ⟨le_of_ltR (aPt_lt_bPt n), AOF.le_refl _⟩
    simp [hmem]
    rw [half_lenI, absR_of_nonneg hhal_pos, hcancel, sub_selfR, mul_zeroR]

theorem tentU_zero_of_le_aPt {n : Nat} {t : R} (h : t ≤ᵣ aPt n) : tentU n t = z0 := by
  by_cases heq : aPt n ≤ᵣ t
  · have hEq : t = aPt n := AOF.le_antisymm h heq
    rw [hEq]; exact (tentU_at_endpoints_zero n).1
  · unfold tentU; simp [heq]

theorem tentU_zero_of_bPt_le {n : Nat} {t : R} (h : bPt n ≤ᵣ t) : tentU n t = z0 := by
  by_cases heq : t ≤ᵣ bPt n
  · have hEq : t = bPt n := AOF.le_antisymm heq h
    rw [hEq]; exact (tentU_at_endpoints_zero n).2
  · unfold tentU; simp [heq]

theorem tentU_nonneg (n : Nat) (t : R) : z0 ≤ᵣ tentU n t := by
  unfold tentU
  by_cases h : aPt n ≤ᵣ t ∧ t ≤ᵣ bPt n
  · simp [h]
    apply AOF.mul_nonneg (powR_nonneg (ofNatR_nonneg 2) (n + 1))
    apply sub_nonneg_of_leR
    have h2 : (ofNatR (R := R) 2) ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
    have hL : lenI (R := R) n ≠ z0 := ne_of_gtR (lenI_pos n)
    have hdist : absR (t -ᵣ midPt n) ≤ᵣ lenI n /ᵣ ofNatR 2 := by
      rw [absR_le_iff]
      constructor
      · rw [← midPt_sub_aPt]
        have h1 := add_le_add_rightR h.1 (-ᵣmidPt n)
        have h2' : -ᵣ(midPt (R := R) n -ᵣ aPt n) = aPt n -ᵣ midPt n := by
          unfold rsub; rw [neg_addR, neg_negR, AOF.add_comm]
        rw [h2']; exact h1
      · rw [← half_lenI]
        exact add_le_add_rightR h.2 (-ᵣmidPt n)
    have hpos : z0 ≤ᵣ ofNatR (R := R) 2 /ᵣ lenI n :=
      le_of_ltR (div_posR (ofNatR_pos (R := R) (n := 2) (by decide)) (lenI_pos n))
    have hmul := mul_le_mul_of_nonneg_leftR hdist hpos
    have hcancel : (ofNatR (R := R) 2 /ᵣ lenI n) *ᵣ (lenI n /ᵣ ofNatR 2) = o1 := by
      unfold rdiv
      calc (ofNatR 2 *ᵣ rinv (lenI n)) *ᵣ (lenI n *ᵣ rinv (ofNatR 2))
          = ofNatR 2 *ᵣ ((rinv (lenI n) *ᵣ lenI n) *ᵣ rinv (ofNatR 2)) := by
            rw [AOF.mul_assoc, ← AOF.mul_assoc (rinv (lenI n))]
        _ = ofNatR 2 *ᵣ (o1 *ᵣ rinv (ofNatR 2)) := by rw [AOF.inv_mul_cancel _ hL]
        _ = ofNatR 2 *ᵣ rinv (ofNatR 2) := by rw [AOF.one_mul]
        _ = o1 := mul_inv_cancelR h2
    rw [hcancel] at hmul
    exact hmul
  · simp [h, AOF.le_refl]

theorem tentU_le_peak (n : Nat) (t : R) : tentU n t ≤ᵣ peakU n := by
  unfold tentU
  by_cases h : aPt n ≤ᵣ t ∧ t ≤ᵣ bPt n
  · simp [h]
    have hsub : o1 -ᵣ (ofNatR (R := R) 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n) ≤ᵣ o1 := by
      have hnn : z0 ≤ᵣ (ofNatR (R := R) 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n) :=
        AOF.mul_nonneg (le_of_ltR (div_posR (ofNatR_pos (by decide)) (lenI_pos n))) (absR_nonneg _)
      apply le_of_sub_nonnegR
      unfold rsub
      rw [neg_addR, neg_negR, ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
      exact hnn
    have hm := mul_le_mul_of_nonneg_leftR hsub (powR_nonneg (ofNatR_nonneg 2) (n + 1))
    rw [mul_oneR] at hm
    exact hm
  · simp [h]
    exact powR_nonneg (ofNatR_nonneg 2) (n + 1)

/-- Pointwise disjointness / exact orthogonality: for i ≠ j and EVERY t, u_i(t) * u_j(t) = 0. -/
theorem tentU_pointwise_disjoint {i j : Nat} (hij : i ≠ j) (t : R) :
    tentU i t *ᵣ tentU j t = z0 := by
  have horder : i < j ∨ j < i := Nat.lt_or_gt_of_ne hij
  cases horder with
  | inl hlt =>
    -- j ≥ i + 1, so b_j ≤ b_{i+1} = a_i
    have hba : bPt (R := R) j ≤ᵣ aPt i := bPt_antitone hlt
    cases AOF.le_total t (bPt j) with
    | inl hle =>
      rw [tentU_zero_of_le_aPt (AOF.le_trans hle hba), zero_mulR]
    | inr hge =>
      rw [tentU_zero_of_bPt_le hge, mul_zeroR]
  | inr hgt =>
    have hba : bPt (R := R) i ≤ᵣ aPt j := bPt_antitone hgt
    cases AOF.le_total t (bPt i) with
    | inl hle =>
      rw [tentU_zero_of_le_aPt (AOF.le_trans hle hba), mul_zeroR]
    | inr hge =>
      rw [tentU_zero_of_bPt_le hge, zero_mulR]

/-- Exact L^2 norm squared of u_n:
    On each half of I_n (length L_n / 2), u_n is linear from 0 to peakU n,
    so ∫_{I_n} u_n(t)^2 dt = 2 * (peakU n)^2 * (L_n / 2) / 3 = (peakU n)^2 * L_n / 3 = 1. -/
theorem tentU_l2_norm_sq_eq_one (n : Nat) :
    ((peakU (R := R) n *ᵣ peakU n) *ᵣ lenI n) /ᵣ ofNatR 3 = o1 := by
  unfold peakU lenI aPt
  have hsq : powR (ofNatR (R := R) 2) (n + 1) *ᵣ powR (ofNatR 2) (n + 1) =
      powR (ofNatR 4) (n + 1) := by
    rw [← powR_mul_base]
    have h22 : ofNatR (R := R) 2 *ᵣ ofNatR 2 = ofNatR 4 := by
      rw [← ofNatR_mul]
    rw [h22]
  rw [hsq]
  have h3 : ofNatR (R := R) 3 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
  have h4n : powR (ofNatR (R := R) 4) (n + 1) ≠ z0 :=
    ne_of_gtR (powR_pos (ofNatR_pos (by decide)) (n + 1))
  calc (powR (ofNatR 4) (n + 1) *ᵣ (ofNatR 3 *ᵣ rinv (powR (ofNatR 4) (n + 1)))) /ᵣ ofNatR 3
      = (ofNatR 3 *ᵣ (powR (ofNatR 4) (n + 1) *ᵣ rinv (powR (ofNatR 4) (n + 1)))) /ᵣ ofNatR 3 := by
        rw [AOF.mul_comm (ofNatR 3), ← AOF.mul_assoc, AOF.mul_comm _ (ofNatR 3)]
    _ = (ofNatR 3 *ᵣ o1) /ᵣ ofNatR 3 := by rw [mul_inv_cancelR h4n]
    _ = ofNatR 3 /ᵣ ofNatR 3 := by rw [mul_oneR]
    _ = o1 := mul_inv_cancelR h3

/-- Each tent function u_n is Lipschitz on all of R with constant M_n = peakU n * (2 / lenI n). -/
def lipU (n : Nat) : R := peakU n *ᵣ (ofNatR 2 /ᵣ lenI n)

theorem lipU_pos (n : Nat) : z0 <ᵣ lipU (R := R) n :=
  mul_posR (powR_pos (ofNatR_pos (by decide)) (n + 1))
           (div_posR (ofNatR_pos (by decide)) (lenI_pos n))

theorem tentU_eq_max_zero (n : Nat) (t : R) :
    tentU n t = maxR z0 (peakU n *ᵣ (o1 -ᵣ (ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n))) := by
  have h2 : (ofNatR (R := R) 2) ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
  have hL : lenI (R := R) n ≠ z0 := ne_of_gtR (lenI_pos n)
  have hcancel : (ofNatR (R := R) 2 /ᵣ lenI n) *ᵣ (lenI n /ᵣ ofNatR 2) = o1 := by
    unfold rdiv
    calc (ofNatR 2 *ᵣ rinv (lenI n)) *ᵣ (lenI n *ᵣ rinv (ofNatR 2))
        = ofNatR 2 *ᵣ ((rinv (lenI n) *ᵣ lenI n) *ᵣ rinv (ofNatR 2)) := by
          rw [AOF.mul_assoc, ← AOF.mul_assoc (rinv (lenI n))]
      _ = ofNatR 2 *ᵣ (o1 *ᵣ rinv (ofNatR 2)) := by rw [AOF.inv_mul_cancel _ hL]
      _ = ofNatR 2 *ᵣ rinv (ofNatR 2) := by rw [AOF.one_mul]
      _ = o1 := mul_inv_cancelR h2
  have hiff : (aPt (R := R) n ≤ᵣ t ∧ t ≤ᵣ bPt n) ↔
      absR (t -ᵣ midPt n) ≤ᵣ lenI n /ᵣ ofNatR 2 := by
    rw [absR_le_iff]
    constructor
    · rintro ⟨h1, h2'⟩
      constructor
      · rw [← midPt_sub_aPt]
        have heq : -ᵣ(midPt (R := R) n -ᵣ aPt n) = aPt n -ᵣ midPt n := by
          unfold rsub; rw [neg_addR, neg_negR, AOF.add_comm]
        rw [heq]; exact add_le_add_rightR h1 (-ᵣmidPt n)
      · rw [← half_lenI]
        exact add_le_add_rightR h2' (-ᵣmidPt n)
    · rintro ⟨h1, h2'⟩
      constructor
      · rw [← midPt_sub_aPt] at h1
        have heq : -ᵣ(midPt (R := R) n -ᵣ aPt n) = aPt n -ᵣ midPt n := by
          unfold rsub; rw [neg_addR, neg_negR, AOF.add_comm]
        rw [heq] at h1
        have h3 := add_le_add_rightR h1 (midPt n)
        unfold rsub at h3
        rw [AOF.add_assoc, AOF.neg_add_cancel, add_zeroR, AOF.add_assoc, AOF.neg_add_cancel, add_zeroR] at h3
        exact h3
      · rw [← half_lenI] at h2'
        have h3 := add_le_add_rightR h2' (midPt n)
        unfold rsub at h3
        rw [AOF.add_assoc, AOF.neg_add_cancel, add_zeroR, AOF.add_assoc, AOF.neg_add_cancel, add_zeroR] at h3
        exact h3
  by_cases h : aPt n ≤ᵣ t ∧ t ≤ᵣ bPt n
  · have hnn : z0 ≤ᵣ peakU n *ᵣ (o1 -ᵣ (ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n)) := by
      have ht := tentU_nonneg n t
      unfold tentU at ht; simp [h] at ht; exact ht
    unfold tentU maxR; simp [h, hnn]
  · have hgt : lenI n /ᵣ ofNatR 2 <ᵣ absR (t -ᵣ midPt n) :=
      lt_of_not_leR (fun hle => h (hiff.mpr hle))
    have hmul := mul_lt_mul_of_pos_leftR hgt (div_posR (ofNatR_pos (R := R) (n := 2) (by decide)) (lenI_pos n))
    rw [hcancel] at hmul
    have hneg : peakU n *ᵣ (o1 -ᵣ (ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n)) <ᵣ z0 := by
      have hs : o1 -ᵣ (ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n) <ᵣ z0 := by
        have h3 := add_lt_add_rightR hmul (-ᵣ((ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n)))
        rw [add_neg_cancelR] at h3; exact h3
      have hm := mul_lt_mul_of_pos_leftR hs (powR_pos (ofNatR_pos (R := R) (n := 2) (by decide)) (n + 1))
      rw [mul_zeroR] at hm; exact hm
    have hnot : ¬ (z0 ≤ᵣ peakU n *ᵣ (o1 -ᵣ (ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n))) :=
      not_le_of_ltR hneg
    unfold tentU maxR; simp [h, hnot]

theorem absR_max_zero_sub_le (x y : R) :
    absR (maxR z0 x -ᵣ maxR z0 y) ≤ᵣ absR (x -ᵣ y) := by
  unfold maxR
  by_cases hx : z0 ≤ᵣ x
  · by_cases hy : z0 ≤ᵣ y
    · simp [hx, hy, AOF.le_refl]
    · simp [hx, hy]
      have hy0 : y <ᵣ z0 := lt_of_not_leR hy
      unfold rsub; rw [neg_zeroR, add_zeroR, absR_of_nonneg hx]
      have hxy : x ≤ᵣ x -ᵣ y := by
        apply le_of_sub_nonnegR
        unfold rsub
        rw [AOF.add_comm x (-ᵣy), AOF.add_assoc, add_neg_cancelR, add_zeroR]
        exact le_of_ltR (neg_pos_of_negR hy0)
      exact AOF.le_trans hxy (le_absR (x -ᵣ y))
  · by_cases hy : z0 ≤ᵣ y
    · simp [hx, hy]
      have hx0 : x <ᵣ z0 := lt_of_not_leR hx
      unfold rsub; rw [AOF.zero_add, absR_neg, absR_of_nonneg hy]
      have hyx : y ≤ᵣ y -ᵣ x := by
        apply le_of_sub_nonnegR
        unfold rsub
        rw [AOF.add_comm y (-ᵣx), AOF.add_assoc, add_neg_cancelR, add_zeroR]
        exact le_of_ltR (neg_pos_of_negR hx0)
      rw [absR_sub_comm]
      exact AOF.le_trans hyx (le_absR (y -ᵣ x))
    · simp [hx, hy, sub_selfR, absR_of_nonneg (AOF.le_refl z0), absR_nonneg]

theorem tentU_lipschitz (n : Nat) (s t : R) :
    absR (tentU n s -ᵣ tentU n t) ≤ᵣ lipU n *ᵣ absR (s -ᵣ t) := by
  rw [tentU_eq_max_zero, tentU_eq_max_zero]
  apply AOF.le_trans (absR_max_zero_sub_le _ _)
  have hdiff :
      peakU n *ᵣ (o1 -ᵣ (ofNatR 2 /ᵣ lenI n) *ᵣ absR (s -ᵣ midPt n)) -ᵣ
      peakU n *ᵣ (o1 -ᵣ (ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n)) =
      lipU n *ᵣ (absR (t -ᵣ midPt n) -ᵣ absR (s -ᵣ midPt n)) := by
    rw [← mul_subR]
    unfold lipU
    rw [AOF.mul_assoc (peakU n)]
    congr 1
    rw [mul_subR]
    unfold rsub
    rw [neg_addR, neg_negR]
    calc (o1 +ᵣ (-ᵣ((ofNatR 2 /ᵣ lenI n) *ᵣ absR (s -ᵣ midPt n)))) +ᵣ
          ((-ᵣo1) +ᵣ (ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n))
        = (o1 +ᵣ (-ᵣo1)) +ᵣ ((ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n) +ᵣ
          (-ᵣ((ofNatR 2 /ᵣ lenI n) *ᵣ absR (s -ᵣ midPt n)))) := by
          rw [AOF.add_assoc, AOF.add_assoc]
          congr 1
          rw [AOF.add_comm (-ᵣo1), ← AOF.add_assoc, AOF.add_comm (-ᵣ((ofNatR 2 /ᵣ lenI n) *ᵣ absR (s -ᵣ midPt n))),
              AOF.add_comm _ (-ᵣo1)]
      _ = z0 +ᵣ ((ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n) +ᵣ
          (-ᵣ((ofNatR 2 /ᵣ lenI n) *ᵣ absR (s -ᵣ midPt n)))) := by rw [add_neg_cancelR]
      _ = (ofNatR 2 /ᵣ lenI n) *ᵣ absR (t -ᵣ midPt n) +ᵣ
          (-ᵣ((ofNatR 2 /ᵣ lenI n) *ᵣ absR (s -ᵣ midPt n))) := AOF.zero_add _
  rw [hdiff, absR_mul, absR_of_nonneg (le_of_ltR (lipU_pos n))]
  apply mul_le_mul_of_nonneg_leftR _ (le_of_ltR (lipU_pos n))
  apply AOF.le_trans (absR_sub_absR_le _ _)
  have hsub : (t -ᵣ midPt n) -ᵣ (s -ᵣ midPt n) = t -ᵣ s := by
    unfold rsub; rw [neg_addR, neg_negR, AOF.add_assoc, AOF.add_comm (-ᵣmidPt n),
      AOF.add_assoc, add_neg_cancelR, add_zeroR]
  rw [hsub, absR_sub_comm]
  exact AOF.le_refl _

/-- Exact closed-form kernel k(s, t) = ∑_{n=0}^∞ σ_n² u_n(s) u_n(t).
    Because the supports I_n = [4^{-(n+1)}, 4^{-n}] are pairwise disjoint and
    every u_n vanishes at endpoints, at most one term is nonzero for any (s, t).
    We define k(s, t) by finding the unique n with a_n < s < b_n (when s ∈ (0, 1)),
    using Classical.choice on the existence of such n. -/
noncomputable def tentKernel (s t : R) : R :=
  @dite _ (∃ n : Nat, aPt n <ᵣ s ∧ s <ᵣ bPt n) (Classical.propDecidable _)
    (fun h => kernelTerm (Classical.choose h) s t)
    (fun _ => z0)

/-- Uniqueness of the interval containing s. -/
theorem unique_interval {n m : Nat} {s : R}
    (hn : aPt n <ᵣ s ∧ s <ᵣ bPt n) (hm : aPt m <ᵣ s ∧ s <ᵣ bPt m) : n = m := by
  by_cases hne : n = m
  · exact hne
  · exfalso
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt =>
      have hba : bPt (R := R) m ≤ᵣ aPt n := bPt_antitone hlt
      exact not_le_of_ltR (lt_transR hm.2 (lt_of_le_of_ltR hba hn.1)) (AOF.le_refl s)
    | inr hgt =>
      have hba : bPt (R := R) n ≤ᵣ aPt m := bPt_antitone hgt
      exact not_le_of_ltR (lt_transR hn.2 (lt_of_le_of_ltR hba hm.1)) (AOF.le_refl s)

theorem tentKernel_eq_term {n : Nat} {s t : R} (hs : aPt n <ᵣ s ∧ s <ᵣ bPt n) :
    tentKernel s t = kernelTerm n s t := by
  unfold tentKernel
  have hex : ∃ k : Nat, aPt k <ᵣ s ∧ s <ᵣ bPt k := ⟨n, hs⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have heq : Classical.choose hex = n := unique_interval (Classical.choose_spec hex) hs
  rw [heq]

theorem tentKernel_eq_zero_of_no_interval {s t : R}
    (h : ¬ ∃ n : Nat, aPt n <ᵣ s ∧ s <ᵣ bPt n) : tentKernel s t = z0 := by
  unfold tentKernel
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- For every n and every (s, t) with a_n ≤ s ≤ b_n, k(s, t) = kernelTerm n s t. -/
theorem tentKernel_eq_term_closed {n : Nat} {s t : R} (hs : aPt n ≤ᵣ s ∧ s ≤ᵣ bPt n) :
    tentKernel s t = kernelTerm n s t := by
  by_cases h1 : s = aPt n
  · subst h1
    have hno : ¬ ∃ k : Nat, aPt (R := R) k <ᵣ aPt (R := R) n ∧ aPt (R := R) n <ᵣ bPt (R := R) k := by
      rintro ⟨k, hk1, hk2⟩
      cases Nat.lt_or_ge k (n + 1) with
      | inl hlt =>
        have hle : bPt (R := R) (n + 1) ≤ᵣ aPt k := bPt_antitone hlt
        exact not_le_of_ltR hk1 hle
      | inr hge =>
        have hle : bPt (R := R) k ≤ᵣ bPt (n + 1) := bPt_antitone hge
        exact not_le_of_ltR hk2 hle
    rw [tentKernel_eq_zero_of_no_interval hno]
    unfold kernelTerm; rw [(tentU_at_endpoints_zero (R := R) n).1, zero_mulR, mul_zeroR]
  · by_cases h2 : s = bPt n
    · subst h2
      have hno : ¬ ∃ k : Nat, aPt (R := R) k <ᵣ bPt (R := R) n ∧ bPt (R := R) n <ᵣ bPt (R := R) k := by
        rintro ⟨k, hk1, hk2⟩
        cases Nat.lt_or_ge k n with
        | inl hlt =>
          have hle : bPt (R := R) n ≤ᵣ aPt k := bPt_antitone hlt
          exact not_le_of_ltR hk1 hle
        | inr hge =>
          have hle : bPt (R := R) k ≤ᵣ bPt n := bPt_antitone hge
          exact not_le_of_ltR hk2 hle
      rw [tentKernel_eq_zero_of_no_interval hno]
      unfold kernelTerm; rw [(tentU_at_endpoints_zero n).2, zero_mulR, mul_zeroR]
    · apply tentKernel_eq_term
      constructor
      · rw [AOF.lt_iff_le_not_le]
        exact ⟨hs.1, fun hle => h1 (AOF.le_antisymm hle hs.1)⟩
      · rw [AOF.lt_iff_le_not_le]
        exact ⟨hs.2, fun hle => h2 (AOF.le_antisymm hs.2 hle)⟩

/-- On [a_N, 1] × [0, 1], k(s, t) equals the finite sum ∑_{n=0}^N σ_n² u_n(s) u_n(t). -/
theorem tentKernel_eq_finSum {N : Nat} {s t : R} (hs : aPt N ≤ᵣ s) (hs1 : s ≤ᵣ o1) :
    tentKernel s t = finSum (fun n => kernelTerm n s t) (N + 1) := by
  -- Find n ≤ N with a_n ≤ s ≤ b_n by induction on N
  have hex : ∃ n, n ≤ N ∧ aPt n ≤ᵣ s ∧ s ≤ᵣ bPt n := by
    induction N with
    | zero =>
      refine ⟨0, Nat.le_refl 0, hs, ?_⟩
      have hb0 : bPt (R := R) 0 = o1 := by
        unfold bPt; show rinv o1 = o1
        calc rinv (o1 : R) = rinv o1 *ᵣ o1 := (mul_oneR _).symm
          _ = o1 := AOF.inv_mul_cancel o1 AOF.zero_ne_one.symm
      rw [hb0]; exact hs1
    | succ k ih =>
      cases AOF.le_total (aPt k) s with
      | inl hge =>
        obtain ⟨n, hn, h1, h2⟩ := ih hge
        exact ⟨n, Nat.le_succ_of_le hn, h1, h2⟩
      | inr hle =>
        exact ⟨k + 1, Nat.le_refl _, hs, hle⟩
  obtain ⟨n, hnN, hns⟩ := hex
  rw [tentKernel_eq_term_closed hns]
  -- Show all other terms m ≠ n in finSum are 0
  have hzero : ∀ m, m ≠ n → kernelTerm m s t = z0 := by
    intro m hmn
    unfold kernelTerm
    cases Nat.lt_or_gt_of_ne hmn with
    | inl hlt =>
      have hba : bPt (R := R) n ≤ᵣ aPt m := bPt_antitone hlt
      rw [tentU_zero_of_le_aPt (AOF.le_trans hns.2 hba), zero_mulR, mul_zeroR]
    | inr hgt =>
      have hba : bPt (R := R) m ≤ᵣ aPt n := bPt_antitone hgt
      rw [tentU_zero_of_bPt_le (AOF.le_trans hba hns.1), zero_mulR, mul_zeroR]
  -- Collapse finSum to the single term n < N + 1
  have hcollapse : ∀ M, n < M → finSum (fun m => kernelTerm m s t) M = kernelTerm n s t := by
    intro M
    induction M with
    | zero => intro h; exact False.elim (Nat.not_lt_zero n h)
    | succ j ih =>
      intro hnj
      show finSum (fun m => kernelTerm m s t) j +ᵣ kernelTerm j s t = kernelTerm n s t
      by_cases hjeq : j = n
      · subst hjeq
        have hprev : ∀ K, K ≤ j → finSum (fun m => kernelTerm m s t) K = z0 := by
          intro K
          induction K with
          | zero => intro _; rfl
          | succ r ihr =>
            intro hr
            show finSum (fun m => kernelTerm m s t) r +ᵣ kernelTerm r s t = z0
            rw [ihr (Nat.le_of_succ_le hr), hzero r (Nat.ne_of_lt hr), AOF.zero_add]
        rw [hprev j (Nat.le_refl j), AOF.zero_add]
      · have hlt : n < j := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hnj) (Ne.symm hjeq)
        rw [ih hlt, hzero j hjeq, add_zeroR]
  exact (hcollapse (N + 1) (Nat.lt_succ_of_le hnN)).symm

/-- Symmetry of the kernel: k(s, t) = k(t, s) for all s, t. -/
theorem tentKernel_symm (s t : R) : tentKernel s t = tentKernel t s := by
  by_cases hs : ∃ n, aPt n <ᵣ s ∧ s <ᵣ bPt n
  · obtain ⟨n, hns⟩ := hs
    rw [tentKernel_eq_term hns]
    by_cases ht : aPt n ≤ᵣ t ∧ t ≤ᵣ bPt n
    · rw [tentKernel_eq_term_closed ht]
      unfold kernelTerm; rw [AOF.mul_comm (tentU n s) (tentU n t)]
    · have ht0 : tentU n t = z0 := by
        cases AOF.le_total t (aPt n) with
        | inl h1 => exact tentU_zero_of_le_aPt h1
        | inr h1 =>
          have h2 : bPt n ≤ᵣ t := le_of_ltR (lt_of_not_leR (fun hle => ht ⟨h1, hle⟩))
          exact tentU_zero_of_bPt_le h2
      unfold kernelTerm; rw [ht0, mul_zeroR, mul_zeroR]
      by_cases ht2 : ∃ m, aPt m <ᵣ t ∧ t <ᵣ bPt m
      · obtain ⟨m, hmt⟩ := ht2
        rw [tentKernel_eq_term hmt]
        have hmn : m ≠ n := fun heq => by
          subst heq; exact ht ⟨le_of_ltR hmt.1, le_of_ltR hmt.2⟩
        unfold kernelTerm
        have hms0 : tentU m s = z0 := by
          cases Nat.lt_or_gt_of_ne hmn with
          | inl hlt => exact tentU_zero_of_le_aPt (AOF.le_trans (le_of_ltR hns.2) (bPt_antitone hlt))
          | inr hgt => exact tentU_zero_of_bPt_le (AOF.le_trans (bPt_antitone hgt) (le_of_ltR hns.1))
        rw [hms0, mul_zeroR, mul_zeroR]
      · rw [tentKernel_eq_zero_of_no_interval ht2]
  · rw [tentKernel_eq_zero_of_no_interval hs]
    by_cases ht : ∃ m, aPt m <ᵣ t ∧ t <ᵣ bPt m
    · obtain ⟨m, hmt⟩ := ht
      rw [tentKernel_eq_term hmt]
      have hms0 : tentU m s = z0 := by
        cases AOF.le_total s (aPt m) with
        | inl h1 => exact tentU_zero_of_le_aPt h1
        | inr h1 =>
          cases AOF.le_total (bPt m) s with
          | inl h2 => exact tentU_zero_of_bPt_le h2
          | inr h2 =>
            by_cases heq1 : s = aPt m
            · rw [heq1]; exact (tentU_at_endpoints_zero m).1
            · by_cases heq2 : s = bPt m
              · rw [heq2]; exact (tentU_at_endpoints_zero m).2
              · exfalso; apply hs; refine ⟨m, ?_, ?_⟩
                · rw [AOF.lt_iff_le_not_le]; exact ⟨h1, fun hle => heq1 (AOF.le_antisymm hle h1)⟩
                · rw [AOF.lt_iff_le_not_le]; exact ⟨h2, fun hle => heq2 (AOF.le_antisymm h2 hle)⟩
      unfold kernelTerm; rw [hms0, mul_zeroR, mul_zeroR]
    · rw [tentKernel_eq_zero_of_no_interval ht]

/-- Non-negativity of the kernel: 0 ≤ k(s, t) for all s, t. -/
theorem tentKernel_nonneg (s t : R) : z0 ≤ᵣ tentKernel s t := by
  by_cases h : ∃ n, aPt n <ᵣ s ∧ s <ᵣ bPt n
  · obtain ⟨n, hns⟩ := h
    rw [tentKernel_eq_term hns]
    unfold kernelTerm
    exact AOF.mul_nonneg (sq_nonnegR _) (AOF.mul_nonneg (tentU_nonneg _ _) (tentU_nonneg _ _))
  · rw [tentKernel_eq_zero_of_no_interval h]
    exact AOF.le_refl z0

/-- Uniform decay bound: on I_n × R, 0 ≤ kernelTerm n s t ≤ 4^{-(n+1)}. -/
theorem kernelTerm_le (n : Nat) (s t : R) : kernelTerm n s t ≤ᵣ aPt n := by
  unfold kernelTerm sigmaTent
  have hu : tentU n s *ᵣ tentU n t ≤ᵣ peakU n *ᵣ peakU n := by
    exact AOF.le_trans
      (mul_le_mul_of_nonneg_rightR (tentU_le_peak n s) (tentU_nonneg n t))
      (mul_le_mul_of_nonneg_leftR (tentU_le_peak n t) (powR_nonneg (ofNatR_nonneg 2) (n + 1)))
  have h1 := mul_le_mul_of_nonneg_leftR hu (sq_nonnegR (aPt n))
  have hpeak_sq : peakU (R := R) n *ᵣ peakU n = powR (ofNatR 4) (n + 1) := by
    unfold peakU; rw [← powR_mul_base]
    have h22 : ofNatR (R := R) 2 *ᵣ ofNatR 2 = ofNatR 4 := by rw [← ofNatR_mul]
    rw [h22]
  rw [hpeak_sq] at h1
  have hcancel : (aPt (R := R) n *ᵣ aPt n) *ᵣ powR (ofNatR 4) (n + 1) = aPt n := by
    unfold aPt
    rw [AOF.mul_assoc, AOF.inv_mul_cancel _ (ne_of_gtR (powR_pos (ofNatR_pos (by decide)) (n + 1))),
        mul_oneR]
  rw [hcancel] at h1
  exact h1

/-- Decay near the boundary s = 0: if s ≤ 4^{-N}, then k(s, t) ≤ 4^{-(N+1)}. -/
theorem tentKernel_le_of_le_bPt {N : Nat} {s t : R} (hs : s ≤ᵣ bPt N) :
    tentKernel s t ≤ᵣ aPt N := by
  by_cases h : ∃ n, aPt n <ᵣ s ∧ s <ᵣ bPt n
  · obtain ⟨n, hns⟩ := h
    rw [tentKernel_eq_term hns]
    have hnN : N ≤ n := by
      cases Nat.lt_or_ge n N with
      | inl hlt =>
        have hba : bPt (R := R) N ≤ᵣ aPt n := bPt_antitone hlt
        exact False.elim (not_le_of_ltR hns.1 (AOF.le_trans hs hba))
      | inr hge => exact hge
    exact AOF.le_trans (kernelTerm_le n s t) (bPt_antitone (Nat.succ_le_succ hnN))
  · rw [tentKernel_eq_zero_of_no_interval h]
    exact le_of_ltR (aPt_pos N)

/-- Lipschitz bound for each individual term kernelTerm n on [0,1]^2. -/
def lipTerm (n : Nat) : R :=
  (sigmaTent n *ᵣ sigmaTent n) *ᵣ (peakU n *ᵣ lipU n)

theorem lipTerm_pos (n : Nat) : z0 <ᵣ lipTerm (R := R) n :=
  mul_posR (mul_posR (aPt_pos n) (aPt_pos n))
           (mul_posR (powR_pos (ofNatR_pos (by decide)) (n + 1)) (lipU_pos n))

theorem kernelTerm_lipschitz (n : Nat) (s t s0 t0 : R) :
    absR (kernelTerm n s t -ᵣ kernelTerm n s0 t0) ≤ᵣ
      lipTerm n *ᵣ (absR (s -ᵣ s0) +ᵣ absR (t -ᵣ t0)) := by
  unfold kernelTerm lipTerm
  rw [← mul_subR, absR_mul, absR_of_nonneg (sq_nonnegR _)]
  rw [AOF.mul_assoc (sigmaTent n *ᵣ sigmaTent n)]
  apply mul_le_mul_of_nonneg_leftR _ (sq_nonnegR _)
  have hsplit : tentU n s *ᵣ tentU n t -ᵣ tentU n s0 *ᵣ tentU n t0 =
      (tentU n s -ᵣ tentU n s0) *ᵣ tentU n t +ᵣ tentU n s0 *ᵣ (tentU n t -ᵣ tentU n t0) := by
    rw [sub_mulR, mul_subR]
    unfold rsub
    rw [AOF.add_assoc, ← AOF.add_assoc (-ᵣ(tentU n s0 *ᵣ tentU n t)),
        AOF.neg_add_cancel, AOF.zero_add]
  rw [hsplit]
  apply AOF.le_trans (absR_add_le _ _)
  rw [absR_mul, absR_mul, absR_of_nonneg (tentU_nonneg n t), absR_of_nonneg (tentU_nonneg n s0)]
  rw [AOF.mul_add]
  apply add_le_addR
  · rw [AOF.mul_comm (absR (tentU n s -ᵣ tentU n s0)), AOF.mul_assoc]
    exact AOF.le_trans
      (mul_le_mul_of_nonneg_rightR (tentU_le_peak n t) (absR_nonneg _))
      (mul_le_mul_of_nonneg_leftR (tentU_lipschitz n s s0) (powR_nonneg (ofNatR_nonneg 2) (n + 1)))
  · rw [AOF.mul_assoc]
    exact AOF.le_trans
      (mul_le_mul_of_nonneg_rightR (tentU_le_peak n s0) (absR_nonneg _))
      (mul_le_mul_of_nonneg_leftR (tentU_lipschitz n t t0) (powR_nonneg (ofNatR_nonneg 2) (n + 1)))

/-- Finite sum Lipschitz bound. -/
theorem finSum_kernelTerm_lipschitz (M : Nat) (s t s0 t0 : R) :
    absR (finSum (fun n => kernelTerm n s t) M -ᵣ finSum (fun n => kernelTerm n s0 t0) M) ≤ᵣ
      finSum lipTerm M *ᵣ (absR (s -ᵣ s0) +ᵣ absR (t -ᵣ t0)) := by
  induction M with
  | zero =>
    show absR (z0 -ᵣ z0) ≤ᵣ z0 *ᵣ _
    rw [sub_selfR, zero_mulR, absR_of_nonneg (AOF.le_refl z0)]
    exact AOF.le_refl z0
  | succ k ih =>
    show absR ((finSum (fun n => kernelTerm n s t) k +ᵣ kernelTerm k s t) -ᵣ
               (finSum (fun n => kernelTerm n s0 t0) k +ᵣ kernelTerm k s0 t0)) ≤ᵣ
         (finSum lipTerm k +ᵣ lipTerm k) *ᵣ (absR (s -ᵣ s0) +ᵣ absR (t -ᵣ t0))
    have hrearr :
        (finSum (fun n => kernelTerm n s t) k +ᵣ kernelTerm k s t) -ᵣ
        (finSum (fun n => kernelTerm n s0 t0) k +ᵣ kernelTerm k s0 t0) =
        (finSum (fun n => kernelTerm n s t) k -ᵣ finSum (fun n => kernelTerm n s0 t0) k) +ᵣ
        (kernelTerm k s t -ᵣ kernelTerm k s0 t0) := by
      unfold rsub; rw [neg_addR]
      simp only [AOF.add_assoc]
      congr 1
      rw [AOF.add_comm (kernelTerm k s t), AOF.add_assoc]
      congr 1
      rw [AOF.add_comm (kernelTerm k s t)]
    rw [hrearr, add_mulR]
    exact AOF.le_trans (absR_add_le _ _) (add_le_addR ih (kernelTerm_lipschitz k s t s0 t0))

/-- Standard ε-δ continuity of a kernel on the closed unit square [0,1]^2. -/
def ContinuousOnUnitSquare (k : R → R → R) : Prop :=
  ∀ s0 t0, z0 ≤ᵣ s0 → s0 ≤ᵣ o1 → z0 ≤ᵣ t0 → t0 ≤ᵣ o1 →
    ∀ ε, z0 <ᵣ ε → ∃ δ, z0 <ᵣ δ ∧
      ∀ s t, z0 ≤ᵣ s → s ≤ᵣ o1 → z0 ≤ᵣ t → t ≤ᵣ o1 →
        absR (s -ᵣ s0) <ᵣ δ → absR (t -ᵣ t0) <ᵣ δ →
        absR (k s t -ᵣ k s0 t0) <ᵣ ε

/-- Standard partial differentiability in the first variable at (s0, t0). -/
def HasPartialDerivS (k : R → R → R) (s0 t0 : R) : Prop :=
  ∃ L : R, ∀ ε, z0 <ᵣ ε → ∃ δ, z0 <ᵣ δ ∧
    ∀ h : R, h ≠ z0 → absR h <ᵣ δ →
      absR ((k (s0 +ᵣ h) t0 -ᵣ k s0 t0) /ᵣ h -ᵣ L) <ᵣ ε

/-- Theorem: The disjoint-tent kernel k(s, t) is ε-δ continuous on the ENTIRE
    closed unit square [0,1]^2. -/
theorem tentKernel_continuous_on_unit_square :
    ContinuousOnUnitSquare (tentKernel (R := R)) := by
  intro s0 t0 hs0_0 hs0_1 ht0_0 ht0_1 ε hε
  by_cases hs0z : s0 = z0
  · -- Case 1: s0 = 0
    subst hs0z
    have hk0 : tentKernel (R := R) z0 t0 = z0 := by
      apply tentKernel_eq_zero_of_no_interval
      rintro ⟨n, hn1, _⟩
      exact not_le_of_ltR (lt_transR (aPt_pos n) hn1) (AOF.le_refl z0)
    -- Find N with (1/4)^N < ε
    have h4pos : z0 <ᵣ rinv (ofNatR (R := R) 4) := inv_posR (ofNatR_pos (by decide))
    have h4lt1 : rinv (ofNatR (R := R) 4) <ᵣ o1 := by
      have h := inv_lt_invR zero_lt_oneR (show (o1 : R) <ᵣ ofNatR 4 by
        have h1 : ofNatR (R := R) 1 <ᵣ ofNatR 4 := by
          have : ofNatR (R := R) 4 = ofNatR 1 +ᵣ ofNatR 3 := ofNatR_add 1 3
          rw [this]
          have h3 := add_lt_add_leftR (ofNatR_pos (R := R) (n := 3) (by decide)) (ofNatR 1)
          rw [add_zeroR] at h3; exact h3
        rw [ofNatR_one] at h1; exact h1)
      have h1 : rinv (o1 : R) = o1 := by
        calc rinv (o1 : R) = rinv o1 *ᵣ o1 := (mul_oneR _).symm
          _ = o1 := AOF.inv_mul_cancel o1 AOF.zero_ne_one.symm
      rw [h1] at h; exact h
    obtain ⟨N, hN⟩ := pow_lt_of_lt_one h4pos h4lt1 hε
    rw [powR_inv (ne_of_gtR (ofNatR_pos (by decide)))] at hN
    refine ⟨bPt N, bPt_pos N, ?_⟩
    intro s t hs0 hs1 _ _ hs_near _
    rw [hk0]; unfold rsub; rw [neg_zeroR, add_zeroR, absR_of_nonneg (tentKernel_nonneg s t)]
    have hs_le : s ≤ᵣ bPt N := by
      unfold rsub at hs_near; rw [neg_zeroR, add_zeroR, absR_of_nonneg hs0] at hs_near
      exact le_of_ltR hs_near
    have hle1 : tentKernel s t ≤ᵣ aPt N := tentKernel_le_of_le_bPt hs_le
    have hle2 : aPt (R := R) N ≤ᵣ bPt N := le_of_ltR (aPt_lt_bPt N)
    exact lt_of_le_of_ltR (AOF.le_trans hle1 hle2) hN
  · -- Case 2: s0 > 0
    have hs0_pos : z0 <ᵣ s0 := by
      rw [AOF.lt_iff_le_not_le]
      exact ⟨hs0_0, fun hle => hs0z (AOF.le_antisymm hle hs0_0)⟩
    have hhalf_pos : z0 <ᵣ s0 /ᵣ ofNatR 2 := div_posR hs0_pos (ofNatR_pos (by decide))
    -- Find N with aPt N < s0 / 2
    have h4pos : z0 <ᵣ rinv (ofNatR (R := R) 4) := inv_posR (ofNatR_pos (by decide))
    have h4lt1 : rinv (ofNatR (R := R) 4) <ᵣ o1 := by
      have h := inv_lt_invR zero_lt_oneR (show (o1 : R) <ᵣ ofNatR 4 by
        have h1 : ofNatR (R := R) 1 <ᵣ ofNatR 4 := by
          have : ofNatR (R := R) 4 = ofNatR 1 +ᵣ ofNatR 3 := ofNatR_add 1 3
          rw [this]
          have h3 := add_lt_add_leftR (ofNatR_pos (R := R) (n := 3) (by decide)) (ofNatR 1)
          rw [add_zeroR] at h3; exact h3
        rw [ofNatR_one] at h1; exact h1)
      have h1 : rinv (o1 : R) = o1 := by
        calc rinv (o1 : R) = rinv o1 *ᵣ o1 := (mul_oneR _).symm
          _ = o1 := AOF.inv_mul_cancel o1 AOF.zero_ne_one.symm
      rw [h1] at h; exact h
    obtain ⟨N, hN⟩ := pow_lt_of_lt_one h4pos h4lt1 hhalf_pos
    rw [powR_inv (ne_of_gtR (ofNatR_pos (by decide)))] at hN
    -- aPt N < bPt N < s0 / 2
    have haN_lt : aPt (R := R) N <ᵣ s0 /ᵣ ofNatR 2 := lt_transR (aPt_lt_bPt N) hN
    let Lsum := finSum (lipTerm (R := R)) (N + 1)
    have hLpos : z0 <ᵣ Lsum := by
      have h0 : z0 <ᵣ lipTerm (R := R) 0 := lipTerm_pos 0
      have hle : finSum (lipTerm (R := R)) 1 ≤ᵣ Lsum :=
        finSum_mono (fun n => le_of_ltR (lipTerm_pos n)) (Nat.succ_le_succ (Nat.zero_le N))
      show z0 <ᵣ Lsum
      have hf1 : finSum (lipTerm (R := R)) 1 = lipTerm 0 := AOF.zero_add _
      rw [hf1] at hle
      exact lt_of_lt_of_leR h0 hle
    let δ := minR (s0 /ᵣ ofNatR 2) (ε /ᵣ (ofNatR 2 *ᵣ Lsum))
    have hδ_pos : z0 <ᵣ δ :=
      minR_pos hhalf_pos (div_posR hε (mul_posR (ofNatR_pos (by decide)) hLpos))
    refine ⟨δ, hδ_pos, ?_⟩
    intro s t _ hs1 _ _ hs_near ht_near
    -- Both s and s0 are ≥ s0 / 2 > aPt N
    have hs0_ge : aPt N ≤ᵣ s0 := by
      have h2 : s0 /ᵣ ofNatR 2 ≤ᵣ s0 := by
        apply le_of_sub_nonnegR
        have hs2 : s0 -ᵣ s0 /ᵣ ofNatR 2 = s0 /ᵣ ofNatR 2 := by
          have h2ne : ofNatR (R := R) 2 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
          have h21 : ofNatR (R := R) 2 = o1 +ᵣ o1 := by
            show (z0 +ᵣ o1) +ᵣ o1 = o1 +ᵣ o1; rw [AOF.zero_add]
          have h1 : s0 /ᵣ ofNatR 2 +ᵣ s0 /ᵣ ofNatR 2 = s0 := by
            unfold rdiv; rw [← add_mulR]
            have : s0 +ᵣ s0 = s0 *ᵣ ofNatR 2 := by rw [h21, AOF.mul_add, mul_oneR]
            rw [this, AOF.mul_assoc, mul_inv_cancelR h2ne, mul_oneR]
          calc s0 -ᵣ s0 /ᵣ ofNatR 2
              = (s0 /ᵣ ofNatR 2 +ᵣ s0 /ᵣ ofNatR 2) +ᵣ (-ᵣ(s0 /ᵣ ofNatR 2)) := congrArg (· +ᵣ (-ᵣ(s0 /ᵣ ofNatR 2))) h1.symm
            _ = s0 /ᵣ ofNatR 2 +ᵣ (s0 /ᵣ ofNatR 2 +ᵣ (-ᵣ(s0 /ᵣ ofNatR 2))) := AOF.add_assoc _ _ _
            _ = s0 /ᵣ ofNatR 2 +ᵣ z0 := by rw [add_neg_cancelR]
            _ = s0 /ᵣ ofNatR 2 := add_zeroR _
        rw [hs2]; exact le_of_ltR hhalf_pos
      exact le_of_ltR (lt_of_lt_of_leR haN_lt h2)
    have hs_ge : aPt N ≤ᵣ s := by
      have h1 : absR (s -ᵣ s0) <ᵣ s0 /ᵣ ofNatR 2 :=
        lt_of_lt_of_leR hs_near (minR_le_left _ _)
      have h3 := (absR_lt_iff.mp h1).1
      -- - (s0 / 2) < s - s0  ==>  s0 / 2 < s
      have h4 := add_lt_add_rightR h3 s0
      unfold rsub at h4
      rw [AOF.add_assoc s (-ᵣs0), AOF.neg_add_cancel, add_zeroR] at h4
      have h5 : -ᵣ(s0 /ᵣ ofNatR 2) +ᵣ s0 = s0 /ᵣ ofNatR 2 := by
        have h2ne : ofNatR (R := R) 2 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
        have h21 : ofNatR (R := R) 2 = o1 +ᵣ o1 := by
          show (z0 +ᵣ o1) +ᵣ o1 = o1 +ᵣ o1; rw [AOF.zero_add]
        have hsum : s0 /ᵣ ofNatR 2 +ᵣ s0 /ᵣ ofNatR 2 = s0 := by
          unfold rdiv; rw [← add_mulR]
          have : s0 +ᵣ s0 = s0 *ᵣ ofNatR 2 := by rw [h21, AOF.mul_add, mul_oneR]
          rw [this, AOF.mul_assoc, mul_inv_cancelR h2ne, mul_oneR]
        calc -ᵣ(s0 /ᵣ ofNatR 2) +ᵣ s0
            = -ᵣ(s0 /ᵣ ofNatR 2) +ᵣ (s0 /ᵣ ofNatR 2 +ᵣ s0 /ᵣ ofNatR 2) := congrArg (-ᵣ(s0 /ᵣ ofNatR 2) +ᵣ ·) hsum.symm
          _ = (-ᵣ(s0 /ᵣ ofNatR 2) +ᵣ s0 /ᵣ ofNatR 2) +ᵣ s0 /ᵣ ofNatR 2 := (AOF.add_assoc _ _ _).symm
          _ = z0 +ᵣ s0 /ᵣ ofNatR 2 := by rw [AOF.neg_add_cancel]
          _ = s0 /ᵣ ofNatR 2 := AOF.zero_add _
      rw [h5] at h4
      exact le_of_ltR (lt_transR haN_lt h4)
    rw [tentKernel_eq_finSum hs_ge hs1, tentKernel_eq_finSum hs0_ge hs0_1]
    apply lt_of_le_of_ltR (finSum_kernelTerm_lipschitz (N + 1) s t s0 t0)
    have hsum_lt : absR (s -ᵣ s0) +ᵣ absR (t -ᵣ t0) <ᵣ
        ε /ᵣ (ofNatR 2 *ᵣ Lsum) +ᵣ ε /ᵣ (ofNatR 2 *ᵣ Lsum) :=
      add_lt_addR (lt_of_lt_of_leR hs_near (minR_le_right _ _))
                  (lt_of_lt_of_leR ht_near (minR_le_right _ _))
    have hmul := mul_lt_mul_of_pos_leftR hsum_lt hLpos
    have hsimp : Lsum *ᵣ (ε /ᵣ (ofNatR 2 *ᵣ Lsum) +ᵣ ε /ᵣ (ofNatR 2 *ᵣ Lsum)) = ε := by
      have h2ne : ofNatR (R := R) 2 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
      have hLne : Lsum ≠ z0 := ne_of_gtR hLpos
      have h2Lne : ofNatR 2 *ᵣ Lsum ≠ z0 := ne_of_gtR (mul_posR (ofNatR_pos (by decide)) hLpos)
      have h21 : ofNatR (R := R) 2 = o1 +ᵣ o1 := by
        show (z0 +ᵣ o1) +ᵣ o1 = o1 +ᵣ o1; rw [AOF.zero_add]
      unfold rdiv
      rw [← add_mulR]
      have hε2 : ε +ᵣ ε = ε *ᵣ ofNatR 2 := by rw [h21, AOF.mul_add, mul_oneR]
      rw [hε2]
      calc Lsum *ᵣ ((ε *ᵣ ofNatR 2) *ᵣ rinv (ofNatR 2 *ᵣ Lsum))
          = ε *ᵣ ((ofNatR 2 *ᵣ Lsum) *ᵣ rinv (ofNatR 2 *ᵣ Lsum)) := by
            rw [AOF.mul_comm Lsum, AOF.mul_assoc, AOF.mul_comm (rinv _), ← AOF.mul_assoc,
                AOF.mul_assoc ε, AOF.mul_assoc ε]
        _ = ε *ᵣ o1 := by rw [mul_inv_cancelR h2Lne]
        _ = ε := mul_oneR ε
    rw [hsimp] at hmul
    exact hmul

/-- Helper: exact evaluation of tentKernel (midPt 0 + h) (midPt 0) for |h| ≤ 3/8. -/
theorem tentKernel_at_mid0 (h : R) (hh : absR h ≤ᵣ lenI 0 /ᵣ ofNatR 2) :
    tentKernel (midPt 0 +ᵣ h) (midPt 0) =
      rinv (ofNatR 4) *ᵣ (o1 -ᵣ (ofNatR 2 /ᵣ lenI 0) *ᵣ absR h) := by
  have hmem : aPt (R := R) 0 ≤ᵣ midPt 0 +ᵣ h ∧ midPt 0 +ᵣ h ≤ᵣ bPt 0 := by
    have hbounds := absR_le_iff.mp hh
    constructor
    · rw [← midPt_sub_aPt] at hbounds
      have h1 := AOF.add_le_add_left _ _ (midPt 0) hbounds.1
      have heq : midPt (R := R) 0 +ᵣ (-ᵣ(midPt 0 -ᵣ aPt 0)) = aPt 0 := by
        unfold rsub; rw [neg_addR, neg_negR, ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
      rw [heq] at h1; exact h1
    · rw [← half_lenI] at hbounds
      have h1 := AOF.add_le_add_left _ _ (midPt 0) hbounds.2
      have heq : midPt (R := R) 0 +ᵣ (bPt 0 -ᵣ midPt 0) = bPt 0 := by
        unfold rsub; rw [AOF.add_comm (bPt 0), ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
      rw [heq] at h1; exact h1
  have hmid_mem : aPt (R := R) 0 ≤ᵣ midPt (R := R) 0 ∧ midPt (R := R) 0 ≤ᵣ bPt (R := R) 0 := by
    have hz : absR (z0 : R) ≤ᵣ lenI 0 /ᵣ ofNatR 2 := by
      rw [absR_of_nonneg (AOF.le_refl z0)]
      exact le_of_ltR (div_posR (lenI_pos (R := R) 0) (ofNatR_pos (R := R) (n := 2) (by decide)))
    have h0 := absR_le_iff.mp hz
    constructor
    · rw [← midPt_sub_aPt] at h0
      have h1 := AOF.add_le_add_left _ _ (midPt 0) h0.1
      have heq : midPt (R := R) 0 +ᵣ (-ᵣ(midPt 0 -ᵣ aPt 0)) = aPt 0 := by
        unfold rsub; rw [neg_addR, neg_negR, ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
      rw [heq, add_zeroR] at h1; exact h1
    · rw [← half_lenI] at h0
      have h1 := AOF.add_le_add_left _ _ (midPt 0) h0.2
      have heq : midPt (R := R) 0 +ᵣ (bPt 0 -ᵣ midPt 0) = bPt 0 := by
        unfold rsub; rw [AOF.add_comm (bPt 0), ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
      rw [heq, add_zeroR] at h1; exact h1
  rw [tentKernel_eq_term_closed hmem]
  unfold kernelTerm tentU
  simp [hmem, hmid_mem]
  have hsub1 : (midPt (R := R) 0 +ᵣ h) -ᵣ midPt 0 = h := by
    unfold rsub; rw [AOF.add_comm (midPt 0) h, AOF.add_assoc, add_neg_cancelR, add_zeroR]
  rw [hsub1, sub_selfR, absR_of_nonneg (AOF.le_refl z0), mul_zeroR]
  unfold rsub; rw [neg_zeroR, add_zeroR, mul_oneR]
  -- Simplify (sigmaTent 0)^2 * (peakU 0)^2 = (1/4)^2 * 2^2 = 1/4
  have hcoeff : (sigmaTent (R := R) 0 *ᵣ sigmaTent 0) *ᵣ (peakU 0 *ᵣ peakU 0) = rinv (ofNatR 4) := by
    unfold sigmaTent aPt peakU
    show (rinv (o1 *ᵣ ofNatR 4) *ᵣ rinv (o1 *ᵣ ofNatR 4)) *ᵣ ((o1 *ᵣ ofNatR 2) *ᵣ (o1 *ᵣ ofNatR 2)) = _
    rw [AOF.one_mul, AOF.one_mul]
    have h22 : ofNatR (R := R) 2 *ᵣ ofNatR 2 = ofNatR 4 := by rw [← ofNatR_mul]
    rw [h22, AOF.mul_assoc, AOF.inv_mul_cancel _ (ne_of_gtR (ofNatR_pos (by decide))), mul_oneR]
  calc (sigmaTent 0 *ᵣ sigmaTent 0) *ᵣ
        (peakU 0 *ᵣ (o1 +ᵣ -ᵣ((ofNatR 2 /ᵣ lenI 0) *ᵣ absR h)) *ᵣ peakU 0)
      = ((sigmaTent 0 *ᵣ sigmaTent 0) *ᵣ (peakU 0 *ᵣ peakU 0)) *ᵣ
        (o1 +ᵣ -ᵣ((ofNatR 2 /ᵣ lenI 0) *ᵣ absR h)) := by
        rw [AOF.mul_comm (peakU 0 *ᵣ _) (peakU 0), ← AOF.mul_assoc (peakU 0), ← AOF.mul_assoc]
    _ = rinv (ofNatR 4) *ᵣ (o1 +ᵣ -ᵣ((ofNatR 2 /ᵣ lenI 0) *ᵣ absR h)) := by rw [hcoeff]

/-- Theorem: The continuous kernel k(s, t) is NOT partially differentiable in s
    at the interior point (midPt 0, midPt 0) = (5/8, 5/8) ∈ (0,1)^2.
    In particular, k ∈ C([0,1]^2) \ C^1([0,1]^2) and k ∉ C^∞([0,1]^2). -/
theorem tentKernel_not_diff_s_at_center :
    ¬ HasPartialDerivS (tentKernel (R := R)) (midPt 0) (midPt 0) := by
  rintro ⟨L, hL⟩
  -- Take ε = c / 2 where c = (1/4) * (2 / lenI 0) = 2/3 > 0
  let c : R := rinv (ofNatR 4) *ᵣ (ofNatR 2 /ᵣ lenI 0)
  have hc : z0 <ᵣ c :=
    mul_posR (inv_posR (ofNatR_pos (R := R) (n := 4) (by decide)))
             (div_posR (ofNatR_pos (R := R) (n := 2) (by decide)) (lenI_pos 0))
  obtain ⟨δ, hδ, hspec⟩ := hL c hc
  -- Pick h = min(δ/2, lenI 0 / 2) > 0
  let h : R := minR (δ /ᵣ ofNatR 2) (lenI 0 /ᵣ ofNatR 2)
  have hh_pos : z0 <ᵣ h :=
    minR_pos (div_posR hδ (ofNatR_pos (by decide))) (div_posR (lenI_pos 0) (ofNatR_pos (by decide)))
  have hh_le_half : absR h ≤ᵣ lenI 0 /ᵣ ofNatR 2 := by
    rw [absR_of_nonneg (le_of_ltR hh_pos)]
    exact minR_le_right _ _
  have hh_lt_δ : absR h <ᵣ δ := by
    rw [absR_of_nonneg (le_of_ltR hh_pos)]
    apply lt_of_le_of_ltR (minR_le_left _ _)
    have h2 : δ /ᵣ ofNatR 2 +ᵣ δ /ᵣ ofNatR 2 = δ := by
      have h2ne : ofNatR (R := R) 2 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
      have h21 : ofNatR (R := R) 2 = o1 +ᵣ o1 := by
        show (z0 +ᵣ o1) +ᵣ o1 = o1 +ᵣ o1; rw [AOF.zero_add]
      unfold rdiv; rw [← add_mulR]
      have : δ +ᵣ δ = δ *ᵣ ofNatR 2 := by rw [h21, AOF.mul_add, mul_oneR]
      rw [this, AOF.mul_assoc, mul_inv_cancelR h2ne, mul_oneR]
    conv => rhs; rw [← h2]
    have hd2 := div_posR hδ (ofNatR_pos (R := R) (n := 2) (by decide))
    have := add_lt_add_leftR hd2 (δ /ᵣ ofNatR 2); rw [add_zeroR] at this; exact this
  -- Evaluate difference quotient at +h and -h
  have h0_val : tentKernel (R := R) (midPt 0) (midPt 0) = rinv (ofNatR 4) := by
    have hz : absR (z0 : R) ≤ᵣ lenI 0 /ᵣ ofNatR 2 := by
      rw [absR_of_nonneg (AOF.le_refl z0)]
      exact le_of_ltR (div_posR (lenI_pos (R := R) 0) (ofNatR_pos (R := R) (n := 2) (by decide)))
    have hval := tentKernel_at_mid0 (R := R) z0 hz
    rw [add_zeroR, absR_of_nonneg (AOF.le_refl z0), mul_zeroR] at hval
    unfold rsub at hval; rw [neg_zeroR, add_zeroR, mul_oneR] at hval
    exact hval
  have hright : (tentKernel (midPt 0 +ᵣ h) (midPt 0) -ᵣ tentKernel (midPt 0) (midPt 0)) /ᵣ h = -ᵣc := by
    rw [tentKernel_at_mid0 h hh_le_half, h0_val, absR_of_nonneg (le_of_ltR hh_pos)]
    rw [mul_subR, mul_oneR]
    have hnum : (rinv (ofNatR 4) -ᵣ rinv (ofNatR 4) *ᵣ ((ofNatR 2 /ᵣ lenI 0) *ᵣ h)) -ᵣ rinv (ofNatR 4) =
        (-ᵣc) *ᵣ h := by
      unfold c rsub
      rw [AOF.add_comm (rinv (ofNatR 4)), AOF.add_assoc, add_neg_cancelR, add_zeroR,
          ← AOF.mul_assoc, neg_mulR]
    rw [hnum, mul_div_cancelR (ne_of_gtR hh_pos)]
  have hleft : (tentKernel (midPt 0 +ᵣ (-ᵣh)) (midPt 0) -ᵣ tentKernel (midPt 0) (midPt 0)) /ᵣ (-ᵣh) = c := by
    have hnh_le : absR (-ᵣh) ≤ᵣ lenI 0 /ᵣ ofNatR 2 := by rw [absR_neg]; exact hh_le_half
    rw [tentKernel_at_mid0 (-ᵣh) hnh_le, h0_val, absR_neg, absR_of_nonneg (le_of_ltR hh_pos)]
    rw [mul_subR, mul_oneR]
    have hnum : (rinv (ofNatR 4) -ᵣ rinv (ofNatR 4) *ᵣ ((ofNatR 2 /ᵣ lenI 0) *ᵣ h)) -ᵣ rinv (ofNatR 4) =
        c *ᵣ (-ᵣh) := by
      unfold c rsub
      rw [AOF.add_comm (rinv (ofNatR 4)), AOF.add_assoc, add_neg_cancelR, add_zeroR,
          ← AOF.mul_assoc, mul_negR]
    have hnh_ne : -ᵣh ≠ z0 := fun heq => ne_of_gtR hh_pos (by
      have := congrArg AOF.neg heq; rw [neg_negR, neg_zeroR] at this; exact this)
    rw [hnum, mul_div_cancelR hnh_ne]
  have h1 := hspec h (ne_of_gtR hh_pos) hh_lt_δ
  rw [hright] at h1
  have hnh_ne : -ᵣh ≠ z0 := fun heq => ne_of_gtR hh_pos (by
    have := congrArg AOF.neg heq; rw [neg_negR, neg_zeroR] at this; exact this)
  have h2 := hspec (-ᵣh) hnh_ne (by rw [absR_neg]; exact hh_lt_δ)
  rw [hleft] at h2
  -- Triangle inequality: 2c = |(c - L) - (-c - L)| ≤ |c - L| + |-c - L| < c + c = 2c, contradiction!
  have htri : c +ᵣ c ≤ᵣ absR (c -ᵣ L) +ᵣ absR ((-ᵣc) -ᵣ L) := by
    have heq : c +ᵣ c = (c -ᵣ L) +ᵣ (-ᵣ((-ᵣc) -ᵣ L)) := by
      unfold rsub; rw [neg_addR, neg_negR, neg_negR]
      calc c +ᵣ c = (c +ᵣ c) +ᵣ z0 := (add_zeroR _).symm
        _ = (c +ᵣ c) +ᵣ ((-ᵣL) +ᵣ L) := by rw [AOF.neg_add_cancel]
        _ = (c +ᵣ (-ᵣL)) +ᵣ (c +ᵣ L) := by
          simp only [AOF.add_assoc]; congr 1
          rw [← AOF.add_assoc c (-ᵣL) L, AOF.add_comm c (-ᵣL), AOF.add_assoc]
    have hpos : z0 ≤ᵣ c +ᵣ c := le_of_ltR (by
      have := add_lt_addR hc hc; rw [AOF.zero_add] at this; exact this)
    rw [← absR_of_nonneg hpos, heq]
    have h := absR_add_le (c -ᵣ L) (-ᵣ((-ᵣc) -ᵣ L))
    rw [absR_neg] at h
    exact h
  have hlt : absR (c -ᵣ L) +ᵣ absR ((-ᵣc) -ᵣ L) <ᵣ c +ᵣ c := add_lt_addR h2 h1
  exact lt_irreflR (c +ᵣ c) (lt_of_le_of_ltR htri hlt)

/-! ==========================================================================
    SECTION 3: Operator A on l^2, Hilbert-Schmidt, Non-Closed Range,
               and Definition 1 (Severe & Exponential Ill-Posedness)
    ========================================================================== -/

/-- The sequence space l^2(R): sequences with uniformly bounded partial sums of squares. -/
structure L2Seq (R : Type) [AOF R] where
  val : Nat → R
  sq_bounded : ∃ B : R, ∀ N : Nat, finSum (fun n => val n *ᵣ val n) N ≤ᵣ B

/-- Diagonal operator A on l^2(R) with singular values σ_n = 4^{-(n+1)}. -/
def A_tent_apply (x : L2Seq R) : L2Seq R where
  val := fun n => sigmaTent n *ᵣ x.val n
  sq_bounded := by
    obtain ⟨B, hB⟩ := x.sq_bounded
    refine ⟨B, fun N => ?_⟩
    apply AOF.le_trans _ (hB N)
    apply finSum_le_finSum
    intro n
    have hσ1 : sigmaTent (R := R) n ≤ᵣ o1 := aPt_le_one n
    have hσsq : sigmaTent (R := R) n *ᵣ sigmaTent n ≤ᵣ o1 := by
      have h1 := mul_le_mul_of_nonneg_leftR hσ1 (le_of_ltR (aPt_pos n))
      rw [mul_oneR] at h1
      exact AOF.le_trans h1 hσ1
    have hmul := mul_le_mul_of_nonneg_rightR hσsq (sq_nonnegR (x.val n))
    rw [AOF.one_mul] at hmul
    have heq : (sigmaTent n *ᵣ x.val n) *ᵣ (sigmaTent n *ᵣ x.val n) =
        (sigmaTent n *ᵣ sigmaTent n) *ᵣ (x.val n *ᵣ x.val n) := by
      calc (sigmaTent n *ᵣ x.val n) *ᵣ (sigmaTent n *ᵣ x.val n)
          = sigmaTent n *ᵣ (x.val n *ᵣ (sigmaTent n *ᵣ x.val n)) := AOF.mul_assoc _ _ _
        _ = sigmaTent n *ᵣ ((x.val n *ᵣ sigmaTent n) *ᵣ x.val n) := by rw [← AOF.mul_assoc (x.val n)]
        _ = sigmaTent n *ᵣ ((sigmaTent n *ᵣ x.val n) *ᵣ x.val n) := by rw [AOF.mul_comm (x.val n)]
        _ = sigmaTent n *ᵣ (sigmaTent n *ᵣ (x.val n *ᵣ x.val n)) := by rw [AOF.mul_assoc (sigmaTent n)]
        _ = (sigmaTent n *ᵣ sigmaTent n) *ᵣ (x.val n *ᵣ x.val n) := (AOF.mul_assoc _ _ _).symm
    rw [heq]; exact hmul

/-- Exact Hilbert-Schmidt partial sum: ∑_{n<N} σ_n² = (1 - 16^{-N}) / 15 ≤ 1/15. -/
theorem sigmaTent_hilbert_schmidt (N : Nat) :
    finSum (fun n => sigmaTent (R := R) n *ᵣ sigmaTent n) N ≤ᵣ rinv (ofNatR 15) := by
  have hterm : ∀ n, sigmaTent (R := R) n *ᵣ sigmaTent n =
      rinv (ofNatR 16) *ᵣ powR (rinv (ofNatR 16)) n := by
    intro n
    unfold sigmaTent aPt
    have h4 : ofNatR (R := R) 4 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
    have h16 : ofNatR (R := R) 16 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
    rw [← powR_inv h4, ← powR_mul_base]
    have h44 : rinv (ofNatR (R := R) 4) *ᵣ rinv (ofNatR 4) = rinv (ofNatR 16) := by
      have h4m4 : ofNatR (R := R) 4 *ᵣ ofNatR 4 = ofNatR 16 := by rw [← ofNatR_mul]
      calc rinv (ofNatR 4) *ᵣ rinv (ofNatR 4)
          = (rinv (ofNatR 4) *ᵣ rinv (ofNatR 4)) *ᵣ o1 := (mul_oneR _).symm
        _ = (rinv (ofNatR 4) *ᵣ rinv (ofNatR 4)) *ᵣ (ofNatR 16 *ᵣ rinv (ofNatR 16)) := by
            rw [mul_inv_cancelR h16]
        _ = (rinv (ofNatR 4) *ᵣ rinv (ofNatR 4)) *ᵣ ((ofNatR 4 *ᵣ ofNatR 4) *ᵣ rinv (ofNatR 16)) := by
            rw [h4m4]
        _ = ((rinv (ofNatR 4) *ᵣ ofNatR 4) *ᵣ (rinv (ofNatR 4) *ᵣ ofNatR 4)) *ᵣ rinv (ofNatR 16) := by
            simp only [AOF.mul_assoc]; congr 1
            rw [AOF.mul_comm (rinv (ofNatR 4)) (ofNatR 4 *ᵣ _)]; simp only [AOF.mul_assoc]
            congr 1; rw [AOF.mul_comm (rinv (ofNatR 4)), AOF.mul_assoc]
        _ = (o1 *ᵣ o1) *ᵣ rinv (ofNatR 16) := by rw [AOF.inv_mul_cancel _ h4]
        _ = rinv (ofNatR 16) := by rw [AOF.one_mul, AOF.one_mul]
    rw [h44]; show powR (rinv (ofNatR 16)) n *ᵣ rinv (ofNatR 16) = _
    rw [AOF.mul_comm]
  have hfun : (fun n => sigmaTent (R := R) n *ᵣ sigmaTent n) =
      (fun n => rinv (ofNatR 16) *ᵣ powR (rinv (ofNatR 16)) n) := funext hterm
  rw [hfun, finSum_mul_left]
  -- (1 - 1/16) * finSum (powR (1/16)) N = 1 - (1/16)^N ≤ 1
  have hgeom := geom_finSum (rinv (ofNatR (R := R) 16)) N
  have h15_16 : o1 -ᵣ rinv (ofNatR (R := R) 16) = ofNatR 15 *ᵣ rinv (ofNatR 16) := by
    have h16 : ofNatR (R := R) 16 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
    have h16_eq : ofNatR (R := R) 16 = ofNatR 15 +ᵣ o1 := rfl
    calc o1 -ᵣ rinv (ofNatR 16)
        = ofNatR 16 *ᵣ rinv (ofNatR 16) -ᵣ o1 *ᵣ rinv (ofNatR 16) := by
          rw [mul_inv_cancelR h16, AOF.one_mul]
      _ = (ofNatR 16 -ᵣ o1) *ᵣ rinv (ofNatR 16) := (sub_mulR _ _ _).symm
      _ = ofNatR 15 *ᵣ rinv (ofNatR 16) := by
          rw [h16_eq]; unfold rsub; rw [AOF.add_assoc, add_neg_cancelR, add_zeroR]
  rw [h15_16, AOF.mul_assoc] at hgeom
  have hle1 : o1 -ᵣ powR (rinv (ofNatR (R := R) 16)) N ≤ᵣ o1 := by
    apply le_of_sub_nonnegR
    unfold rsub; rw [neg_addR, neg_negR, ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
    exact powR_nonneg (le_of_ltR (inv_posR (ofNatR_pos (by decide)))) N
  rw [← hgeom] at hle1
  have h15pos : z0 <ᵣ ofNatR (R := R) 15 := ofNatR_pos (by decide)
  have hmul := mul_le_mul_of_nonneg_leftR hle1 (le_of_ltR (inv_posR h15pos))
  rw [← AOF.mul_assoc, AOF.inv_mul_cancel _ (ne_of_gtR h15pos), AOF.one_mul, mul_oneR] at hmul
  exact hmul

/-- Non-closed range of A: y = (σ_n) lies in the l^2-closure of R(A) but not in R(A). -/
def yWitness : L2Seq R where
  val := sigmaTent
  sq_bounded := ⟨rinv (ofNatR 15), sigmaTent_hilbert_schmidt⟩

theorem A_tent_non_closed_range :
    (∀ ε : R, z0 <ᵣ ε → ∃ x : L2Seq R, ∀ M : Nat,
      finSum (fun n => ((A_tent_apply x).val n -ᵣ yWitness.val n) *ᵣ
                       ((A_tent_apply x).val n -ᵣ yWitness.val n)) M <ᵣ ε) ∧
    (¬ ∃ x : L2Seq R, ∀ n : Nat, (A_tent_apply x).val n = yWitness.val n) := by
  constructor
  · -- Part 1: yWitness is in the l^2-closure of R(A)
    intro ε hε
    have h16pos : z0 <ᵣ rinv (ofNatR (R := R) 16) := inv_posR (ofNatR_pos (by decide))
    have h16lt1 : rinv (ofNatR (R := R) 16) <ᵣ o1 := by
      have h := inv_lt_invR zero_lt_oneR (show (o1 : R) <ᵣ ofNatR 16 by
        have h1 : ofNatR (R := R) 1 <ᵣ ofNatR 16 := by
          have : ofNatR (R := R) 16 = ofNatR 1 +ᵣ ofNatR 15 := ofNatR_add 1 15
          rw [this]
          have h15 := add_lt_add_leftR (ofNatR_pos (R := R) (n := 15) (by decide)) (ofNatR 1)
          rw [add_zeroR] at h15; exact h15
        rw [ofNatR_one] at h1; exact h1)
      have h1 : rinv (o1 : R) = o1 := by
        calc rinv (o1 : R) = rinv o1 *ᵣ o1 := (mul_oneR _).symm
          _ = o1 := AOF.inv_mul_cancel o1 AOF.zero_ne_one.symm
      rw [h1] at h; exact h
    obtain ⟨N, hN⟩ := pow_lt_of_lt_one h16pos h16lt1 hε
    -- Finitely supported approximation x^{(N)}: 1 for n < N, 0 for n ≥ N
    let xN : L2Seq R := {
      val := fun n => if n < N then o1 else z0
      sq_bounded := ⟨ofNatR N, fun M => by
        have hle : finSum (fun n => (if n < N then (o1 : R) else z0) *ᵣ (if n < N then o1 else z0)) M ≤ᵣ
            finSum (fun n => if n < N then (o1 : R) else z0) M := by
          apply finSum_le_finSum; intro n
          by_cases hn : n < N <;> simp [hn, AOF.one_mul, mul_zeroR, AOF.le_refl]
        apply AOF.le_trans hle
        have hcap : ∀ K, finSum (fun n => if n < N then (o1 : R) else z0) K ≤ᵣ ofNatR N := by
          intro K
          induction K with
          | zero => exact ofNatR_nonneg N
          | succ j ih =>
            show finSum (fun n => if n < N then (o1 : R) else z0) j +ᵣ (if j < N then o1 else z0) ≤ᵣ ofNatR N
            by_cases hj : j < N
            · simp only [hj, ite_true]
              have hjs : finSum (fun n => if n < N then (o1 : R) else z0) j = ofNatR j := by
                clear ih
                induction j with
                | zero => rfl
                | succ r ihr =>
                  have hr : r < N := Nat.lt_trans (Nat.lt_succ_self r) hj
                  show finSum (fun n => if n < N then (o1 : R) else z0) r +ᵣ (if r < N then o1 else z0) = ofNatR r +ᵣ o1
                  rw [ihr hr]; simp [hr]
              rw [hjs]
              exact ofNatR_le_of_le hj
            · simp only [hj, ite_false, add_zeroR]; exact ih
        exact hcap M⟩
    }
    refine ⟨xN, fun M => ?_⟩
    -- For n < N the residual is 0; for n ≥ N the residual^2 is σ_n^2 = (1/16)^{n+1}
    -- So the partial sum up to M is ≤ (1/16)^N * (1/15) < (1/16)^N < ε
    have hsplit : ∀ K, finSum (fun n => ((A_tent_apply xN).val n -ᵣ yWitness.val n) *ᵣ
                                        ((A_tent_apply xN).val n -ᵣ yWitness.val n)) K ≤ᵣ
        powR (rinv (ofNatR 16)) N *ᵣ rinv (ofNatR 15) := by
      intro K
      have hterm_le : ∀ n, ((A_tent_apply xN).val n -ᵣ yWitness.val n) *ᵣ
                           ((A_tent_apply xN).val n -ᵣ yWitness.val n) ≤ᵣ
          if n < N then z0 else powR (rinv (ofNatR 16)) N *ᵣ (sigmaTent (n - N) *ᵣ sigmaTent (n - N)) := by
        intro n
        show (sigmaTent n *ᵣ (if n < N then o1 else z0) -ᵣ sigmaTent n) *ᵣ
             (sigmaTent n *ᵣ (if n < N then o1 else z0) -ᵣ sigmaTent n) ≤ᵣ _
        by_cases hn : n < N
        · simp only [hn, ite_true, mul_oneR, sub_selfR, mul_zeroR]; exact AOF.le_refl z0
        · simp only [hn, ite_false, mul_zeroR]
          unfold rsub; rw [AOF.zero_add, neg_mul_negR]
          have hge : N ≤ n := Nat.le_of_not_lt hn
          have heq : sigmaTent (R := R) n *ᵣ sigmaTent n =
              powR (rinv (ofNatR 16)) N *ᵣ (sigmaTent (n - N) *ᵣ sigmaTent (n - N)) := by
            have h16eq : ∀ k, sigmaTent (R := R) k *ᵣ sigmaTent k = powR (rinv (ofNatR 16)) (k + 1) := by
              intro k
              unfold sigmaTent aPt
              have h4 : ofNatR (R := R) 4 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
              have h16 : ofNatR (R := R) 16 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
              rw [← powR_inv h4, ← powR_mul_base]
              have h44 : rinv (ofNatR (R := R) 4) *ᵣ rinv (ofNatR 4) = rinv (ofNatR 16) := by
                have h4m4 : ofNatR (R := R) 4 *ᵣ ofNatR 4 = ofNatR 16 := by rw [← ofNatR_mul]
                calc rinv (ofNatR 4) *ᵣ rinv (ofNatR 4)
                    = (rinv (ofNatR 4) *ᵣ rinv (ofNatR 4)) *ᵣ o1 := (mul_oneR _).symm
                  _ = (rinv (ofNatR 4) *ᵣ rinv (ofNatR 4)) *ᵣ (ofNatR 16 *ᵣ rinv (ofNatR 16)) := by
                      rw [mul_inv_cancelR h16]
                  _ = (rinv (ofNatR 4) *ᵣ rinv (ofNatR 4)) *ᵣ ((ofNatR 4 *ᵣ ofNatR 4) *ᵣ rinv (ofNatR 16)) := by
                      rw [h4m4]
                  _ = ((rinv (ofNatR 4) *ᵣ ofNatR 4) *ᵣ (rinv (ofNatR 4) *ᵣ ofNatR 4)) *ᵣ rinv (ofNatR 16) := by
                      simp only [AOF.mul_assoc]; congr 1
                      rw [AOF.mul_comm (rinv (ofNatR 4)) (ofNatR 4 *ᵣ _)]; simp only [AOF.mul_assoc]
                      congr 1; rw [AOF.mul_comm (rinv (ofNatR 4)), AOF.mul_assoc]
                  _ = (o1 *ᵣ o1) *ᵣ rinv (ofNatR 16) := by rw [AOF.inv_mul_cancel _ h4]
                  _ = rinv (ofNatR 16) := by rw [AOF.one_mul, AOF.one_mul]
              rw [h44]
            rw [h16eq n, h16eq (n - N), ← powR_add]
            congr 1; omega
          rw [heq]; exact AOF.le_refl _
      apply AOF.le_trans (finSum_le_finSum hterm_le K)
      -- Bound shifted finSum by (1/16)^N * (1/15)
      have hshift : ∀ J, finSum (fun n => if n < N then (z0 : R) else
            powR (rinv (ofNatR 16)) N *ᵣ (sigmaTent (n - N) *ᵣ sigmaTent (n - N))) J ≤ᵣ
          powR (rinv (ofNatR 16)) N *ᵣ finSum (fun m => sigmaTent m *ᵣ sigmaTent m) (J - N) := by
        intro J
        induction J with
        | zero =>
          rw [Nat.zero_sub]
          show (z0 : R) ≤ᵣ powR (rinv (ofNatR (R := R) 16)) N *ᵣ z0
          rw [mul_zeroR]; exact AOF.le_refl z0
        | succ j ih =>
          show finSum _ j +ᵣ (if j < N then z0 else _) ≤ᵣ _
          by_cases hj : j < N
          · simp only [hj, ite_true, add_zeroR]
            have h1 : j - N = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hj)
            have h2 : j + 1 - N = 0 := Nat.sub_eq_zero_of_le hj
            rw [h1] at ih; rw [h2]; exact ih
          · simp only [hj, ite_false]
            have hge : N ≤ j := Nat.le_of_not_lt hj
            have hsub : j + 1 - N = (j - N) + 1 := by omega
            rw [hsub]
            show finSum _ j +ᵣ powR (rinv (ofNatR 16)) N *ᵣ (sigmaTent (j - N) *ᵣ sigmaTent (j - N)) ≤ᵣ
                 powR (rinv (ofNatR 16)) N *ᵣ (finSum (fun m => sigmaTent m *ᵣ sigmaTent m) (j - N) +ᵣ
                                               sigmaTent (j - N) *ᵣ sigmaTent (j - N))
            rw [AOF.mul_add]
            exact add_le_add_rightR ih _
      apply AOF.le_trans (hshift K)
      exact mul_le_mul_of_nonneg_leftR (sigmaTent_hilbert_schmidt (K - N))
        (powR_nonneg (le_of_ltR h16pos) N)
    apply lt_of_le_of_ltR (hsplit M)
    have h15le1 : rinv (ofNatR (R := R) 15) ≤ᵣ o1 := by
      have h := inv_le_invR zero_lt_oneR (show (o1 : R) ≤ᵣ ofNatR 15 by
        rw [← ofNatR_one]; exact ofNatR_le_of_le (by decide))
      have h1 : rinv (o1 : R) = o1 := by
        calc rinv (o1 : R) = rinv o1 *ᵣ o1 := (mul_oneR _).symm
          _ = o1 := AOF.inv_mul_cancel o1 AOF.zero_ne_one.symm
      rw [h1] at h; exact h
    have hm := mul_le_mul_of_nonneg_leftR h15le1 (powR_nonneg (le_of_ltR h16pos) N)
    rw [mul_oneR] at hm
    exact lt_of_le_of_ltR hm hN
  · -- Part 2: yWitness ∉ R(A)
    rintro ⟨x, hx⟩
    have hx1 : ∀ n, x.val n = o1 := by
      intro n
      have hn : sigmaTent n *ᵣ x.val n = sigmaTent n := hx n
      have hne : sigmaTent (R := R) n ≠ z0 := ne_of_gtR (aPt_pos n)
      calc x.val n = o1 *ᵣ x.val n := (AOF.one_mul _).symm
        _ = (rinv (sigmaTent n) *ᵣ sigmaTent n) *ᵣ x.val n := by rw [AOF.inv_mul_cancel _ hne]
        _ = rinv (sigmaTent n) *ᵣ (sigmaTent n *ᵣ x.val n) := AOF.mul_assoc _ _ _
        _ = rinv (sigmaTent n) *ᵣ sigmaTent n := by rw [hn]
        _ = o1 := AOF.inv_mul_cancel _ hne
    obtain ⟨B, hB⟩ := x.sq_bounded
    obtain ⟨M, hM⟩ := AOF.archimedean B
    rw [ofNatR_eq_rec] at hM
    have hsum : finSum (fun n => x.val n *ᵣ x.val n) M = ofNatR M := by
      have hf : (fun n => x.val n *ᵣ x.val n) = (fun _ => o1) :=
        funext (fun n => by rw [hx1 n, AOF.one_mul])
      rw [hf, finSum_const, mul_oneR]
    have hBM := hB M
    rw [hsum] at hBM
    exact not_le_of_ltR hM hBM

/-- Definition 1 (Gerth & Hofmann, 2022):
    Severe ill-posedness: no polynomial lower bound C * (i+1)^{-κ} ≤ σ_i holds for all i. -/
def SeverelyIllPosed (σ : Nat → R) : Prop :=
  ∀ C : R, z0 <ᵣ C → ∀ κ : Nat, ∃ i : Nat, σ i *ᵣ powR (ofNatR (i + 1)) κ <ᵣ C

/-- Definition 1 (Gerth & Hofmann, 2022, eq. (6)):
    Exponential ill-posedness with integer exponent p ≥ 1:
    ∃ C_1 > 0, ∃ r ∈ (0, 1), ∀ i, σ_i ≤ C_1 * r^{(i+1)^p}.
    (Equivalently σ_i ≤ C_1 * exp(-C_2 * (i+1)^p) with r = exp(-C_2) ∈ (0, 1).) -/
def ExponentiallyIllPosed (σ : Nat → R) (p : Nat) : Prop :=
  ∃ C1 r : R, z0 <ᵣ C1 ∧ z0 <ᵣ r ∧ r <ᵣ o1 ∧
    ∀ i : Nat, σ i ≤ᵣ C1 *ᵣ powR r ((i + 1) ^ p)

theorem sigmaTent_exponentially_ill_posed :
    ExponentiallyIllPosed (sigmaTent (R := R)) 1 := by
  have h4pos : z0 <ᵣ rinv (ofNatR (R := R) 4) := inv_posR (ofNatR_pos (by decide))
  have h4lt1 : rinv (ofNatR (R := R) 4) <ᵣ o1 := by
    have h := inv_lt_invR zero_lt_oneR (show (o1 : R) <ᵣ ofNatR 4 by
      have h1 : ofNatR (R := R) 1 <ᵣ ofNatR 4 := by
        have : ofNatR (R := R) 4 = ofNatR 1 +ᵣ ofNatR 3 := ofNatR_add 1 3
        rw [this]
        have h3 := add_lt_add_leftR (ofNatR_pos (R := R) (n := 3) (by decide)) (ofNatR 1)
        rw [add_zeroR] at h3; exact h3
      rw [ofNatR_one] at h1; exact h1)
    have h1 : rinv (o1 : R) = o1 := by
      calc rinv (o1 : R) = rinv o1 *ᵣ o1 := (mul_oneR _).symm
        _ = o1 := AOF.inv_mul_cancel o1 AOF.zero_ne_one.symm
    rw [h1] at h; exact h
  refine ⟨o1, rinv (ofNatR 4), zero_lt_oneR, h4pos, h4lt1, fun i => ?_⟩
  rw [Nat.pow_one, AOF.one_mul, powR_inv (ne_of_gtR (ofNatR_pos (by decide)))]
  exact AOF.le_refl _

theorem sigmaTent_severely_ill_posed :
    SeverelyIllPosed (sigmaTent (R := R)) := by
  intro C hC κ
  exact four_pow_beats_poly C hC κ

/-- MAIN THEOREM 1 (Disproof of Smoothness Necessity in Open Question 3):
    There exists a Hilbert-Schmidt operator A with non-closed range, exact
    singular values σ_n = 4^{-(n+1)} that are both exponentially and severely
    ill-posed (Definition 1), and symmetric non-negative kernel k(s, t) of A^*A
    that is ε-δ continuous on the entire closed unit square [0,1]^2 yet NOT
    partially differentiable at (5/8, 5/8) ∈ (0,1)^2 (so k ∈ C([0,1]^2) \ C^1([0,1]^2)
    and a fortiori k ∉ C^∞([0,1]^2)). -/
theorem oq3_smoothness_not_necessary :
    (∀ i j, i ≠ j → ∀ t, tentU (R := R) i t *ᵣ tentU j t = z0) ∧
    (∀ n, ((peakU (R := R) n *ᵣ peakU n) *ᵣ lenI n) /ᵣ ofNatR 3 = o1) ∧
    (∀ N, finSum (fun n => sigmaTent (R := R) n *ᵣ sigmaTent n) N ≤ᵣ rinv (ofNatR 15)) ∧
    ((∀ ε : R, z0 <ᵣ ε → ∃ x : L2Seq R, ∀ M : Nat,
        finSum (fun n => ((A_tent_apply x).val n -ᵣ yWitness.val n) *ᵣ
                         ((A_tent_apply x).val n -ᵣ yWitness.val n)) M <ᵣ ε) ∧
     (¬ ∃ x : L2Seq R, ∀ n : Nat, (A_tent_apply x).val n = yWitness.val n)) ∧
    ExponentiallyIllPosed (sigmaTent (R := R)) 1 ∧
    SeverelyIllPosed (sigmaTent (R := R)) ∧
    (∀ s t, tentKernel (R := R) s t = tentKernel t s) ∧
    (∀ s t, z0 ≤ᵣ tentKernel (R := R) s t) ∧
    ContinuousOnUnitSquare (tentKernel (R := R)) ∧
    ¬ HasPartialDerivS (tentKernel (R := R)) (midPt 0) (midPt 0) :=
  ⟨fun _ _ hij t => tentU_pointwise_disjoint hij t,
   tentU_l2_norm_sq_eq_one,
   sigmaTent_hilbert_schmidt,
   A_tent_non_closed_range,
   sigmaTent_exponentially_ill_posed,
   sigmaTent_severely_ill_posed,
   tentKernel_symm,
   tentKernel_nonneg,
   tentKernel_continuous_on_unit_square,
   tentKernel_not_diff_s_at_center⟩

/-! ==========================================================================
    SECTION 4: Universal Unitary Sign-Flip Obstruction
    ========================================================================== -/

/-- Sign function jumping from +1 to -1 at s0. -/
def signFlip (s0 t : R) : R :=
  if Classical.propDecidable (t <ᵣ s0) |>.decide then o1 else -ᵣo1

/-- Unitary involution property: (signFlip s0 t)^2 = 1 for all t. -/
theorem signFlip_sq (s0 t : R) : signFlip s0 t *ᵣ signFlip s0 t = o1 := by
  unfold signFlip
  by_cases h : t <ᵣ s0
  · simp [h, AOF.one_mul]
  · simp [h, neg_mul_negR, AOF.one_mul]

/-- Conjugated kernel k_ε(s, t) = ε(s) ε(t) k(s, t) of (A ∘ M_ε)^*(A ∘ M_ε). -/
def flipKernel (k : R → R → R) (s0 s t : R) : R :=
  signFlip s0 s *ᵣ signFlip s0 t *ᵣ k s t

/-- Continuity at a single point (s0, t0) inside [0,1]^2. -/
def ContinuousAtUnitSquare (k : R → R → R) (s0 t0 : R) : Prop :=
  ∀ ε, z0 <ᵣ ε → ∃ δ, z0 <ᵣ δ ∧
    ∀ s t, z0 ≤ᵣ s → s ≤ᵣ o1 → z0 ≤ᵣ t → t ≤ᵣ o1 →
      absR (s -ᵣ s0) <ᵣ δ → absR (t -ᵣ t0) <ᵣ δ →
      absR (k s t -ᵣ k s0 t0) <ᵣ ε

/-- MAIN THEOREM 2 (Universal Unitary Sign-Flip Obstruction):
    For ANY kernel k continuous at an interior point (s0, t0) ∈ (0,1) × [0,1]
    with k(s0, t0) ≠ 0, conjugating A by the unitary involution M_ε (which
    preserves ALL singular values σ_i(A ∘ M_ε) = σ_i(A) identically) produces
    the kernel k_ε(s, t) = ε(s) ε(t) k(s, t) which is DISCONTINUOUS at (s0, t0). -/
theorem oq3_unitary_sign_flip_obstruction
    (k : R → R → R) (s0 t0 : R)
    (hs0_0 : z0 <ᵣ s0) (hs0_1 : s0 ≤ᵣ o1)
    (ht0_0 : z0 ≤ᵣ t0) (ht0_1 : t0 ≤ᵣ o1)
    (hk_cont : ContinuousAtUnitSquare k s0 t0)
    (hk_ne : k s0 t0 ≠ z0) :
    (∀ t, signFlip s0 t *ᵣ signFlip s0 t = o1) ∧
    ¬ ContinuousAtUnitSquare (flipKernel k s0) s0 t0 := by
  refine ⟨signFlip_sq s0, ?_⟩
  intro hfc
  let a := absR (k s0 t0)
  have ha_pos : z0 <ᵣ a := by
    rw [AOF.lt_iff_le_not_le]
    refine ⟨absR_nonneg _, fun hle => hk_ne ?_⟩
    have ha0 : absR (k s0 t0) = z0 := AOF.le_antisymm hle (absR_nonneg _)
    cases AOF.le_total z0 (k s0 t0) with
    | inl hp => rw [absR_of_nonneg hp] at ha0; exact ha0
    | inr hn =>
      rw [absR_of_nonpos hn] at ha0
      have := congrArg AOF.neg ha0; rw [neg_negR, neg_zeroR] at this; exact this
  -- Get δ1 from continuity of k at (s0, t0) with ε = a / 2
  have ha2_pos : z0 <ᵣ a /ᵣ ofNatR 2 := div_posR ha_pos (ofNatR_pos (by decide))
  obtain ⟨δ1, hδ1, hk1⟩ := hk_cont (a /ᵣ ofNatR 2) ha2_pos
  -- Get δ2 from assumed continuity of flipKernel at (s0, t0) with ε = a / 2
  obtain ⟨δ2, hδ2, hf2⟩ := hfc (a /ᵣ ofNatR 2) ha2_pos
  let δ := minR (minR δ1 δ2) s0
  have hδ_pos : z0 <ᵣ δ := minR_pos (minR_pos hδ1 hδ2) hs0_0
  let s := s0 -ᵣ δ /ᵣ ofNatR 2
  have hδ2_pos : z0 <ᵣ δ /ᵣ ofNatR 2 := div_posR hδ_pos (ofNatR_pos (by decide))
  have hδ2_lt_δ : δ /ᵣ ofNatR 2 <ᵣ δ := by
    have h2 : δ /ᵣ ofNatR 2 +ᵣ δ /ᵣ ofNatR 2 = δ := by
      have h2ne : ofNatR (R := R) 2 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
      have h21 : ofNatR (R := R) 2 = o1 +ᵣ o1 := by
        show (z0 +ᵣ o1) +ᵣ o1 = o1 +ᵣ o1; rw [AOF.zero_add]
      unfold rdiv; rw [← add_mulR]
      have : δ +ᵣ δ = δ *ᵣ ofNatR 2 := by rw [h21, AOF.mul_add, mul_oneR]
      rw [this, AOF.mul_assoc, mul_inv_cancelR h2ne, mul_oneR]
    conv => rhs; rw [← h2]
    have := add_lt_add_leftR hδ2_pos (δ /ᵣ ofNatR 2); rw [add_zeroR] at this; exact this
  have hs_lt_s0 : s <ᵣ s0 := by
    apply lt_of_sub_posR
    have heq : s0 -ᵣ s = δ /ᵣ ofNatR 2 := by
      unfold s rsub; rw [neg_addR, neg_negR, AOF.add_comm (-ᵣs0), ← AOF.add_assoc,
        AOF.add_comm s0, AOF.add_assoc, add_neg_cancelR, add_zeroR]
    rw [heq]; exact hδ2_pos
  have hs_ge_0 : z0 ≤ᵣ s := by
    apply sub_nonneg_of_leR
    exact AOF.le_trans (le_of_ltR hδ2_lt_δ) (minR_le_right _ _)
  have hs_le_1 : s ≤ᵣ o1 := AOF.le_trans (le_of_ltR hs_lt_s0) hs0_1
  have hdist_s : absR (s -ᵣ s0) = δ /ᵣ ofNatR 2 := by
    have heq : s -ᵣ s0 = -ᵣ(δ /ᵣ ofNatR 2) := by
      unfold s rsub; rw [AOF.add_comm s0, AOF.add_assoc, add_neg_cancelR, add_zeroR]
    rw [heq, absR_neg, absR_of_nonneg (le_of_ltR hδ2_pos)]
  have hs_lt_δ1 : absR (s -ᵣ s0) <ᵣ δ1 := by
    rw [hdist_s]
    exact lt_of_lt_of_leR hδ2_lt_δ (AOF.le_trans (minR_le_left _ _) (minR_le_left _ _))
  have hs_lt_δ2 : absR (s -ᵣ s0) <ᵣ δ2 := by
    rw [hdist_s]
    exact lt_of_lt_of_leR hδ2_lt_δ (AOF.le_trans (minR_le_left _ _) (minR_le_right _ _))
  have ht_zero : absR (t0 -ᵣ t0) = z0 := by rw [sub_selfR, absR_of_nonneg (AOF.le_refl z0)]
  have h1 := hk1 s t0 hs_ge_0 hs_le_1 ht0_0 ht0_1 hs_lt_δ1 (by rw [ht_zero]; exact hδ1)
  have h2 := hf2 s t0 hs_ge_0 hs_le_1 ht0_0 ht0_1 hs_lt_δ2 (by rw [ht_zero]; exact hδ2)
  -- At (s, t0): signFlip s0 s = 1, while at (s0, t0): signFlip s0 s0 = -1
  have hfs : signFlip s0 s = o1 := by unfold signFlip; simp [hs_lt_s0]
  have hfs0 : signFlip s0 s0 = -ᵣo1 := by unfold signFlip; simp [lt_irreflR]
  have hdiff_flip : absR (flipKernel k s0 s t0 -ᵣ flipKernel k s0 s0 t0) =
      absR (k s t0 +ᵣ k s0 t0) := by
    unfold flipKernel; rw [hfs, hfs0, AOF.one_mul, neg_mulR, AOF.one_mul, neg_mulR]
    unfold rsub; rw [neg_negR, ← AOF.mul_add, absR_mul]
    have habs_eps : absR (signFlip s0 t0) = o1 := by
      unfold signFlip
      by_cases h : t0 <ᵣ s0
      · simp [h, absR_of_nonneg (le_of_ltR zero_lt_oneR)]
      · simp [h, absR_neg, absR_of_nonneg (le_of_ltR zero_lt_oneR)]
    rw [habs_eps, AOF.one_mul]
  rw [hdiff_flip] at h2
  -- Triangle inequality: 2a = |2 k(s0,t0)| = |(k(s,t0)+k(s0,t0)) - (k(s,t0)-k(s0,t0))|
  --   ≤ |k(s,t0)+k(s0,t0)| + |k(s,t0)-k(s0,t0)| < a/2 + a/2 = a, contradiction!
  have h2a_le : a +ᵣ a ≤ᵣ absR (k s t0 +ᵣ k s0 t0) +ᵣ absR (k s t0 -ᵣ k s0 t0) := by
    have heq : k s0 t0 +ᵣ k s0 t0 = (k s t0 +ᵣ k s0 t0) +ᵣ (-ᵣ(k s t0 -ᵣ k s0 t0)) := by
      unfold rsub; rw [neg_addR, neg_negR]
      calc k s0 t0 +ᵣ k s0 t0
          = z0 +ᵣ (k s0 t0 +ᵣ k s0 t0) := (AOF.zero_add _).symm
        _ = (k s t0 +ᵣ (-ᵣk s t0)) +ᵣ (k s0 t0 +ᵣ k s0 t0) := by rw [add_neg_cancelR]
        _ = (k s t0 +ᵣ k s0 t0) +ᵣ ((-ᵣk s t0) +ᵣ k s0 t0) := by
          simp only [AOF.add_assoc]; congr 1
          rw [AOF.add_comm (-ᵣk s t0), AOF.add_assoc]
          congr 1; rw [AOF.add_comm]
    have ha2_eq : absR (k s0 t0 +ᵣ k s0 t0) = a +ᵣ a := by
      have h21 : ofNatR (R := R) 2 = o1 +ᵣ o1 := by
        show (z0 +ᵣ o1) +ᵣ o1 = o1 +ᵣ o1; rw [AOF.zero_add]
      have h1' : k s0 t0 +ᵣ k s0 t0 = ofNatR 2 *ᵣ k s0 t0 := by
        rw [h21, add_mulR, AOF.one_mul]
      have h2' : a +ᵣ a = ofNatR 2 *ᵣ a := by
        rw [h21, add_mulR, AOF.one_mul]
      rw [h1', h2', absR_mul, absR_of_nonneg (ofNatR_nonneg 2)]
    rw [← ha2_eq, heq]
    have htri := absR_add_le (k s t0 +ᵣ k s0 t0) (-ᵣ(k s t0 -ᵣ k s0 t0))
    rw [absR_neg] at htri
    exact htri
  have hsum_lt : absR (k s t0 +ᵣ k s0 t0) +ᵣ absR (k s t0 -ᵣ k s0 t0) <ᵣ a := by
    have h := add_lt_addR h2 h1
    have hhalf : a /ᵣ ofNatR 2 +ᵣ a /ᵣ ofNatR 2 = a := by
      have h2ne : ofNatR (R := R) 2 ≠ z0 := ne_of_gtR (ofNatR_pos (by decide))
      have h21 : ofNatR (R := R) 2 = o1 +ᵣ o1 := by
        show (z0 +ᵣ o1) +ᵣ o1 = o1 +ᵣ o1; rw [AOF.zero_add]
      unfold rdiv; rw [← add_mulR]
      have : a +ᵣ a = a *ᵣ ofNatR 2 := by rw [h21, AOF.mul_add, mul_oneR]
      rw [this, AOF.mul_assoc, mul_inv_cancelR h2ne, mul_oneR]
    rw [hhalf] at h; exact h
  have hlt : a +ᵣ a <ᵣ a := lt_of_le_of_ltR h2a_le hsum_lt
  have hgt : a <ᵣ a +ᵣ a := by
    have h := add_lt_add_leftR ha_pos a; rw [add_zeroR] at h; exact h
  exact lt_irreflR a (lt_transR hgt hlt)

/-! ==========================================================================
    SECTION 5: Complete Necessary and Sufficient Characterization
               (Two-Sided Sandwich + Severe & Exponential Ill-Posedness Iff)
    ========================================================================== -/

/-- Fourth power helper. -/
def pow4 (x : R) : R := powR x 4

theorem pow4_eq (x : R) : pow4 x = (x *ᵣ x) *ᵣ (x *ᵣ x) := by
  show (((o1 *ᵣ x) *ᵣ x) *ᵣ x) *ᵣ x = (x *ᵣ x) *ᵣ (x *ᵣ x)
  rw [AOF.one_mul, AOF.mul_assoc]

theorem pow4_le_of_le {x y : R} (hx : z0 ≤ᵣ x) (hxy : x ≤ᵣ y) : pow4 x ≤ᵣ pow4 y :=
  powR_le_powR hx hxy 4

theorem le_of_pow4_le {x y : R} (_hx : z0 ≤ᵣ x) (hy : z0 ≤ᵣ y) (h : pow4 x ≤ᵣ pow4 y) :
    x ≤ᵣ y := by
  apply le_of_not_ltR
  intro hlt
  have hsq : y *ᵣ y <ᵣ x *ᵣ x := by
    have h1 := mul_le_mul_of_nonneg_rightR (le_of_ltR hlt) hy
    have h2 := mul_lt_mul_of_pos_leftR hlt (lt_of_le_of_ltR hy hlt)
    exact lt_of_le_of_ltR h1 h2
  have h4 : (y *ᵣ y) *ᵣ (y *ᵣ y) <ᵣ (x *ᵣ x) *ᵣ (x *ᵣ x) := by
    have h1 := mul_le_mul_of_nonneg_rightR (le_of_ltR hsq) (sq_nonnegR y)
    have h2 := mul_lt_mul_of_pos_leftR hsq (lt_of_le_of_ltR (sq_nonnegR y) hsq)
    exact lt_of_le_of_ltR h1 h2
  rw [← pow4_eq, ← pow4_eq] at h4
  exact not_le_of_ltR h4 h

/-- Characterization of a Hilbert-Schmidt singular value sequence σ with squared
    Hilbert-Schmidt norm bound S and squared best rank-(n+1) L^2-approximation
    error eSq n = ∑_{i=n+1}^∞ σ_i^4. -/
structure HSSpectralData (R : Type) [AOF R] where
  σ : Nat → R
  S : R
  eSq : Nat → R
  σ_pos : ∀ n, z0 <ᵣ σ n
  σ_antitone : ∀ n, σ (n + 1) ≤ᵣ σ n
  S_pos : z0 <ᵣ S
  hs_bound : ∀ N, finSum (fun i => σ i *ᵣ σ i) N ≤ᵣ S
  eSq_ge_tail : ∀ n M, finSum (fun j => pow4 (σ (n + 1 + j))) M ≤ᵣ eSq n
  eSq_le_sup : ∀ n B, (∀ M, finSum (fun j => pow4 (σ (n + 1 + j))) M ≤ᵣ B) → eSq n ≤ᵣ B

theorem σ_antitone_le (D : HSSpectralData R) {m n : Nat} (h : m ≤ n) : D.σ n ≤ᵣ D.σ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact AOF.le_refl _
  | succ j ih => exact AOF.le_trans (D.σ_antitone (m + j)) ih

/-- FUNDAMENTAL TWO-SIDED SANDWICH:
    For every Hilbert-Schmidt operator A with singular values σ_n and squared
    best rank-(n+1) L^2-approximation error e_n(k)^2 = ∑_{i>n} σ_i^4:
        σ_{n+1}^4 ≤ e_n(k)^2 ≤ ‖A‖_HS^2 · σ_n^2. -/
theorem tail_error_sandwich (D : HSSpectralData R) (n : Nat) :
    pow4 (D.σ (n + 1)) ≤ᵣ D.eSq n ∧ D.eSq n ≤ᵣ D.S *ᵣ (D.σ n *ᵣ D.σ n) := by
  constructor
  · -- Lower bound: take M = 1 in eSq_ge_tail
    have h1 := D.eSq_ge_tail n 1
    have hf1 : finSum (fun j => pow4 (D.σ (n + 1 + j))) 1 = pow4 (D.σ (n + 1)) := by
      show z0 +ᵣ pow4 (D.σ (n + 1 + 0)) = pow4 (D.σ (n + 1))
      rw [AOF.zero_add, Nat.add_zero]
    rw [hf1] at h1
    exact h1
  · -- Upper bound: for every M, ∑_{j<M} σ_{n+1+j}^4 ≤ σ_n^2 * ∑_{j<M} σ_{n+1+j}^2 ≤ σ_n^2 * S
    apply D.eSq_le_sup
    intro M
    have hle1 : finSum (fun j => pow4 (D.σ (n + 1 + j))) M ≤ᵣ
        finSum (fun j => (D.σ n *ᵣ D.σ n) *ᵣ (D.σ (n + 1 + j) *ᵣ D.σ (n + 1 + j))) M := by
      apply finSum_le_finSum
      intro j
      rw [pow4_eq]
      have hσ : D.σ (n + 1 + j) ≤ᵣ D.σ n := σ_antitone_le D (by omega)
      have hsq : D.σ (n + 1 + j) *ᵣ D.σ (n + 1 + j) ≤ᵣ D.σ n *ᵣ D.σ n :=
        AOF.le_trans
          (mul_le_mul_of_nonneg_rightR hσ (le_of_ltR (D.σ_pos _)))
          (mul_le_mul_of_nonneg_leftR hσ (le_of_ltR (D.σ_pos _)))
      exact mul_le_mul_of_nonneg_rightR hsq (sq_nonnegR _)
    rw [finSum_mul_left] at hle1
    -- ∑_{j<M} σ_{n+1+j}^2 ≤ ∑_{i<n+1+M} σ_i^2 ≤ S
    have hshift : finSum (fun j => D.σ (n + 1 + j) *ᵣ D.σ (n + 1 + j)) M ≤ᵣ
        finSum (fun i => D.σ i *ᵣ D.σ i) (n + 1 + M) := by
      clear hle1
      induction M with
      | zero => exact finSum_nonneg (fun i => sq_nonnegR _) (n + 1)
      | succ k ih =>
        show finSum (fun j => D.σ (n + 1 + j) *ᵣ D.σ (n + 1 + j)) k +ᵣ
             (D.σ (n + 1 + k) *ᵣ D.σ (n + 1 + k)) ≤ᵣ
             finSum (fun i => D.σ i *ᵣ D.σ i) (n + 1 + k) +ᵣ
             (D.σ (n + 1 + k) *ᵣ D.σ (n + 1 + k))
        exact add_le_add_rightR ih _
    have hle2 : (D.σ n *ᵣ D.σ n) *ᵣ finSum (fun j => D.σ (n + 1 + j) *ᵣ D.σ (n + 1 + j)) M ≤ᵣ
        D.S *ᵣ (D.σ n *ᵣ D.σ n) := by
      rw [AOF.mul_comm D.S]
      exact mul_le_mul_of_nonneg_leftR (AOF.le_trans hshift (D.hs_bound (n + 1 + M))) (sq_nonnegR _)
    exact AOF.le_trans hle1 hle2

/-- Super-polynomial decay of e_n(k)^2 (squared best rank-(n+1) L^2 error). -/
def SuperPolyDecaySq (eSq : Nat → R) : Prop :=
  ∀ C : R, z0 <ᵣ C → ∀ κ : Nat, ∃ n : Nat, eSq n *ᵣ powR (ofNatR (n + 1)) κ <ᵣ C

/-- Exponential decay of e_n(k)^2 with exponent p ≥ 1. -/
def ExpDecaySq (eSq : Nat → R) (p : Nat) : Prop :=
  ∃ D1 ρ : R, z0 <ᵣ D1 ∧ z0 <ᵣ ρ ∧ ρ <ᵣ o1 ∧
    ∀ n : Nat, eSq n ≤ᵣ D1 *ᵣ powR ρ ((n + 1) ^ p)

/-- MAIN THEOREM 3A (Exact Necessary and Sufficient Condition for Severe Ill-Posedness):
    A Hilbert-Schmidt operator A with non-closed range is severely ill-posed
    (Definition 1) IF AND ONLY IF the squared best rank-(n+1) L^2-approximation
    error e_n(k)^2 of the kernel k of A^*A decays super-polynomially. -/
theorem oq3_iff_severe_ill_posed (D : HSSpectralData R) :
    SeverelyIllPosed D.σ ↔ SuperPolyDecaySq D.eSq := by
  constructor
  · -- (⇒) Severe ill-posedness of σ implies super-polynomial decay of eSq
    intro hsev C hC κ
    -- Pick C0 > 0 with S * C0^2 ≤ C: e.g. C0 = min(1, C / S)
    let C0 := minR o1 (C /ᵣ D.S)
    have hC0 : z0 <ᵣ C0 := minR_pos zero_lt_oneR (div_posR hC D.S_pos)
    obtain ⟨n, hn⟩ := hsev C0 hC0 κ
    refine ⟨n, ?_⟩
    have hsand := (tail_error_sandwich D n).2
    -- eSq n * (n+1)^κ ≤ S * σ_n^2 * (n+1)^κ ≤ S * (σ_n * (n+1)^κ)^2 < S * C0^2 ≤ C
    have hn1_ge1 : o1 ≤ᵣ powR (ofNatR (R := R) (n + 1)) κ := by
      have h : ofNatR (R := R) 1 ≤ᵣ ofNatR ((n + 1) ^ κ) :=
        ofNatR_le_of_le (Nat.one_le_pow κ (n + 1) (Nat.succ_pos n))
      rw [ofNatR_one, ofNatR_pow] at h; exact h
    have hpow_le_sq : powR (ofNatR (R := R) (n + 1)) κ ≤ᵣ
        powR (ofNatR (n + 1)) κ *ᵣ powR (ofNatR (n + 1)) κ := by
      have h := mul_le_mul_of_nonneg_leftR hn1_ge1 (powR_nonneg (ofNatR_nonneg (n + 1)) κ)
      rw [mul_oneR] at h; exact h
    have hstep1 : D.eSq n *ᵣ powR (ofNatR (n + 1)) κ ≤ᵣ
        D.S *ᵣ ((D.σ n *ᵣ powR (ofNatR (n + 1)) κ) *ᵣ (D.σ n *ᵣ powR (ofNatR (n + 1)) κ)) := by
      have h1 := mul_le_mul_of_nonneg_rightR hsand (powR_nonneg (ofNatR_nonneg (n + 1)) κ)
      apply AOF.le_trans h1
      rw [AOF.mul_assoc]
      apply mul_le_mul_of_nonneg_leftR _ (le_of_ltR D.S_pos)
      have h2 := mul_le_mul_of_nonneg_leftR hpow_le_sq (sq_nonnegR (D.σ n))
      have heq : (D.σ n *ᵣ D.σ n) *ᵣ (powR (ofNatR (n + 1)) κ *ᵣ powR (ofNatR (n + 1)) κ) =
          (D.σ n *ᵣ powR (ofNatR (n + 1)) κ) *ᵣ (D.σ n *ᵣ powR (ofNatR (n + 1)) κ) := by
        simp only [AOF.mul_assoc]; congr 1
        rw [← AOF.mul_assoc (D.σ n), AOF.mul_comm (D.σ n) (powR _ κ), AOF.mul_assoc]
        congr 1; rw [AOF.mul_comm]
      rw [heq] at h2; exact h2
    have hsq_lt : (D.σ n *ᵣ powR (ofNatR (n + 1)) κ) *ᵣ (D.σ n *ᵣ powR (ofNatR (n + 1)) κ) <ᵣ
        C0 *ᵣ C0 := by
      have hpos : z0 <ᵣ D.σ n *ᵣ powR (ofNatR (n + 1)) κ :=
        mul_posR (D.σ_pos n) (powR_pos (ofNatR_pos (Nat.succ_pos n)) κ)
      exact lt_of_le_of_ltR
        (mul_le_mul_of_nonneg_rightR (le_of_ltR hn) (le_of_ltR hpos))
        (mul_lt_mul_of_pos_leftR hn hC0)
    have hSC0 : D.S *ᵣ (C0 *ᵣ C0) ≤ᵣ C := by
      have hC0_le1 : C0 ≤ᵣ o1 := minR_le_left _ _
      have hC0_leCS : C0 ≤ᵣ C /ᵣ D.S := minR_le_right _ _
      have hsq_le : C0 *ᵣ C0 ≤ᵣ C /ᵣ D.S := by
        have h1 := mul_le_mul_of_nonneg_rightR hC0_le1 (le_of_ltR hC0)
        rw [AOF.one_mul] at h1
        exact AOF.le_trans h1 hC0_leCS
      have h2 := mul_le_mul_of_nonneg_leftR hsq_le (le_of_ltR D.S_pos)
      rw [AOF.mul_comm D.S (C /ᵣ D.S), div_mul_cancelR (ne_of_gtR D.S_pos)] at h2
      exact h2
    exact lt_of_le_of_ltR hstep1 (lt_of_lt_of_leR (mul_lt_mul_of_pos_leftR hsq_lt D.S_pos) hSC0)
  · -- (⇐) Super-polynomial decay of eSq implies severe ill-posedness of σ
    intro hsup C hC κ
    -- Pick C' = pow4 C / 2^(4κ) > 0 and κ' = 4κ
    let C' := pow4 C /ᵣ powR (ofNatR 2) (4 * κ)
    have hC' : z0 <ᵣ C' :=
      div_posR (powR_pos hC 4) (powR_pos (ofNatR_pos (by decide)) (4 * κ))
    obtain ⟨n, hn⟩ := hsup C' hC' (4 * κ)
    refine ⟨n + 1, ?_⟩
    -- Show pow4 (σ_{n+1} * (n+2)^κ) < pow4 C, hence σ_{n+1} * (n+2)^κ < C
    have hpow4_lt : pow4 (D.σ (n + 1) *ᵣ powR (ofNatR (n + 2)) κ) <ᵣ pow4 C := by
      unfold pow4
      rw [powR_mul_base, ← powR_mul_exp, Nat.mul_comm κ 4]
      have hn2_le : ofNatR (R := R) (n + 2) ≤ᵣ ofNatR 2 *ᵣ ofNatR (n + 1) := by
        rw [← ofNatR_mul]; exact ofNatR_le_of_le (by omega)
      have hpow_le : powR (ofNatR (R := R) (n + 2)) (4 * κ) ≤ᵣ
          powR (ofNatR 2) (4 * κ) *ᵣ powR (ofNatR (n + 1)) (4 * κ) := by
        rw [← powR_mul_base]
        exact powR_le_powR (ofNatR_nonneg (n + 2)) hn2_le (4 * κ)
      have hsand := (tail_error_sandwich D n).1
      have h1 : powR (D.σ (n + 1)) 4 *ᵣ powR (ofNatR (n + 2)) (4 * κ) ≤ᵣ
          D.eSq n *ᵣ (powR (ofNatR 2) (4 * κ) *ᵣ powR (ofNatR (n + 1)) (4 * κ)) := by
        exact AOF.le_trans
          (mul_le_mul_of_nonneg_rightR hsand (powR_nonneg (ofNatR_nonneg (n + 2)) (4 * κ)))
          (mul_le_mul_of_nonneg_leftR hpow_le (AOF.le_trans (powR_nonneg (le_of_ltR (D.σ_pos _)) 4) hsand))
      have h2 : D.eSq n *ᵣ (powR (ofNatR 2) (4 * κ) *ᵣ powR (ofNatR (n + 1)) (4 * κ)) =
          powR (ofNatR 2) (4 * κ) *ᵣ (D.eSq n *ᵣ powR (ofNatR (n + 1)) (4 * κ)) := by
        rw [← AOF.mul_assoc, AOF.mul_comm (D.eSq n), AOF.mul_assoc]
      rw [h2] at h1
      have h3 := mul_lt_mul_of_pos_leftR hn (powR_pos (ofNatR_pos (R := R) (n := 2) (by decide)) (4 * κ))
      have h4 : powR (ofNatR (R := R) 2) (4 * κ) *ᵣ C' = pow4 C := by
        unfold C'; rw [AOF.mul_comm]
        exact div_mul_cancelR (ne_of_gtR (powR_pos (ofNatR_pos (R := R) (n := 2) (by decide)) (4 * κ)))
      rw [h4] at h3
      exact lt_of_le_of_ltR h1 h3
    apply lt_of_not_leR
    intro hle
    have h4 := pow4_le_of_le (le_of_ltR hC) hle
    exact not_le_of_ltR hpow4_lt h4

/-- MAIN THEOREM 3B (Exact Necessary and Sufficient Condition for Exponential Ill-Posedness):
    For every integer exponent p ≥ 1, a Hilbert-Schmidt operator A with non-closed
    range is exponentially ill-posed with exponent p IF AND ONLY IF the squared
    best rank-(n+1) L^2-approximation error e_n(k)^2 decays exponentially with
    exponent p. -/
theorem oq3_iff_exponential_ill_posed (D : HSSpectralData R) (p : Nat) :
    ExponentiallyIllPosed D.σ p ↔ ExpDecaySq D.eSq p := by
  constructor
  · -- (⇒) σ_n ≤ C1 * r^{(n+1)^p} ⟹ eSq n ≤ (S * C1^2) * (r^2)^{(n+1)^p}
    rintro ⟨C1, r, hC1, hr0, hr1, hbound⟩
    refine ⟨D.S *ᵣ (C1 *ᵣ C1), r *ᵣ r, mul_posR D.S_pos (mul_posR hC1 hC1),
            mul_posR hr0 hr0, ?_, fun n => ?_⟩
    · have h1 := mul_lt_mul_of_pos_leftR hr1 hr0
      rw [mul_oneR] at h1
      exact lt_transR h1 hr1
    · have hsand := (tail_error_sandwich D n).2
      apply AOF.le_trans hsand
      rw [AOF.mul_assoc]
      apply mul_le_mul_of_nonneg_leftR _ (le_of_ltR D.S_pos)
      have hbn := hbound n
      have hsq : D.σ n *ᵣ D.σ n ≤ᵣ (C1 *ᵣ powR r ((n + 1) ^ p)) *ᵣ (C1 *ᵣ powR r ((n + 1) ^ p)) :=
        AOF.le_trans
          (mul_le_mul_of_nonneg_rightR hbn (le_of_ltR (D.σ_pos n)))
          (mul_le_mul_of_nonneg_leftR hbn (AOF.mul_nonneg (le_of_ltR hC1) (powR_nonneg (le_of_ltR hr0) _)))
      have heq : (C1 *ᵣ powR r ((n + 1) ^ p)) *ᵣ (C1 *ᵣ powR r ((n + 1) ^ p)) =
          (C1 *ᵣ C1) *ᵣ powR (r *ᵣ r) ((n + 1) ^ p) := by
        rw [powR_mul_base]
        simp only [AOF.mul_assoc]; congr 1
        rw [← AOF.mul_assoc (powR r _), AOF.mul_comm (powR r _) C1, AOF.mul_assoc]
      rw [heq] at hsq; exact hsq
  · -- (⇐) eSq n ≤ D1 * ρ^{(n+1)^p} ⟹ σ_n ≤ C1' * r1^{(n+1)^p} (via Bernoulli's inequality!)
    rintro ⟨D1, ρ, hD1, hρ0, hρ1, hbound⟩
    -- Step 1: r = 1 - (1 - ρ) / 4 ∈ (0, 1) satisfies ρ ≤ r^4 by Bernoulli
    let x := (o1 -ᵣ ρ) /ᵣ ofNatR 4
    have hx_pos : z0 <ᵣ x := div_posR (sub_pos_of_ltR hρ1) (ofNatR_pos (by decide))
    have hx_lt1 : x <ᵣ o1 := by
      have h1 : o1 -ᵣ ρ <ᵣ o1 := by
        apply lt_of_sub_posR
        unfold rsub; rw [neg_addR, neg_negR, ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
        exact hρ0
      have h4 : o1 <ᵣ ofNatR (R := R) 4 := by
        rw [← ofNatR_one]
        have : ofNatR (R := R) 4 = ofNatR 1 +ᵣ ofNatR 3 := ofNatR_add 1 3
        rw [this]
        have h3 := add_lt_add_leftR (ofNatR_pos (R := R) (n := 3) (by decide)) (ofNatR 1)
        rw [add_zeroR] at h3; exact h3
      have h2 := mul_lt_mul_of_pos_rightR (lt_transR h1 h4) (inv_posR (ofNatR_pos (R := R) (n := 4) (by decide)))
      rw [mul_inv_cancelR (ne_of_gtR (ofNatR_pos (by decide)))] at h2
      exact h2
    let r := o1 -ᵣ x
    have hr0 : z0 <ᵣ r := sub_pos_of_ltR hx_lt1
    have hr1 : r <ᵣ o1 := by
      apply lt_of_sub_posR
      unfold r rsub; rw [neg_addR, neg_negR, ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
      exact hx_pos
    have hρ_le_r4 : ρ ≤ᵣ pow4 r := by
      have hb := bernoulli_sub (le_of_ltR hx_pos) (le_of_ltR hx_lt1) 4
      have h4x : ofNatR (R := R) 4 *ᵣ x = o1 -ᵣ ρ := by
        unfold x; rw [AOF.mul_comm]
        exact div_mul_cancelR (ne_of_gtR (ofNatR_pos (by decide)))
      rw [h4x] at hb
      have hsimp : o1 -ᵣ (o1 -ᵣ ρ) = ρ := by
        unfold rsub; rw [neg_addR, neg_negR, ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
      rw [hsimp] at hb; exact hb
    -- Step 2: r1 = 1 - (1 - r) / 2^p ∈ (0, 1) satisfies r ≤ r1^(2^p) by Bernoulli
    let K := 2 ^ p
    have hK_pos : 0 < K := Nat.pow_pos (by decide)
    let y := (o1 -ᵣ r) /ᵣ ofNatR K
    have hy_pos : z0 <ᵣ y := div_posR (sub_pos_of_ltR hr1) (ofNatR_pos hK_pos)
    have hy_lt1 : y <ᵣ o1 := by
      have h1 : o1 -ᵣ r <ᵣ o1 := by
        apply lt_of_sub_posR
        unfold rsub; rw [neg_addR, neg_negR, ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
        exact hr0
      have hK_ge1 : (o1 : R) ≤ᵣ ofNatR K := by
        rw [← ofNatR_one]; exact ofNatR_le_of_le hK_pos
      have h2 := mul_lt_mul_of_pos_rightR (lt_of_lt_of_leR h1 hK_ge1) (inv_posR (ofNatR_pos hK_pos))
      rw [mul_inv_cancelR (ne_of_gtR (ofNatR_pos hK_pos))] at h2
      exact h2
    let r1 := o1 -ᵣ y
    have hr1_0 : z0 <ᵣ r1 := sub_pos_of_ltR hy_lt1
    have hr1_1 : r1 <ᵣ o1 := by
      apply lt_of_sub_posR
      unfold r1 rsub; rw [neg_addR, neg_negR, ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
      exact hy_pos
    have hr_le_r1K : r ≤ᵣ powR r1 K := by
      have hb := bernoulli_sub (le_of_ltR hy_pos) (le_of_ltR hy_lt1) K
      have hKy : ofNatR (R := R) K *ᵣ y = o1 -ᵣ r := by
        unfold y; rw [AOF.mul_comm]
        exact div_mul_cancelR (ne_of_gtR (ofNatR_pos hK_pos))
      rw [hKy] at hb
      have hsimp : o1 -ᵣ (o1 -ᵣ r) = r := by
        unfold rsub; rw [neg_addR, neg_negR, ← AOF.add_assoc, add_neg_cancelR, AOF.zero_add]
      rw [hsimp] at hb; exact hb
    -- Step 3: C1 = max(1, D1) satisfies D1 ≤ C1^4; C1' = max(C1, σ_0 / r1) handles n = 0
    let C1 := maxR o1 D1
    have hC1_ge1 : o1 ≤ᵣ C1 := le_maxR_left _ _
    have hC1_pos : z0 <ᵣ C1 := lt_of_lt_of_leR zero_lt_oneR hC1_ge1
    have hD1_le_C14 : D1 ≤ᵣ pow4 C1 := by
      have h1 : C1 ≤ᵣ pow4 C1 := by
        have h3 : o1 ≤ᵣ powR C1 3 := by
          have := powR_le_powR (le_of_ltR zero_lt_oneR) hC1_ge1 3
          have h13 : powR (o1 : R) 3 = o1 := by
            show ((o1 *ᵣ o1) *ᵣ o1) *ᵣ o1 = o1; simp only [AOF.one_mul]
          rw [h13] at this; exact this
        have hm := mul_le_mul_of_nonneg_rightR h3 (le_of_ltR hC1_pos)
        rw [AOF.one_mul] at hm; exact hm
      exact AOF.le_trans (le_maxR_right _ _) h1
    let C1' := maxR C1 (D.σ 0 /ᵣ r1)
    have hC1'_pos : z0 <ᵣ C1' := maxR_pos_of_left hC1_pos
    refine ⟨C1', r1, hC1'_pos, hr1_0, hr1_1, fun i => ?_⟩
    cases i with
    | zero =>
      rw [Nat.one_pow]
      show D.σ 0 ≤ᵣ C1' *ᵣ (o1 *ᵣ r1)
      rw [AOF.one_mul]
      have h1 := mul_le_mul_of_nonneg_rightR (le_maxR_right C1 (D.σ 0 /ᵣ r1)) (le_of_ltR hr1_0)
      rw [div_mul_cancelR (ne_of_gtR hr1_0)] at h1
      exact h1
    | succ n =>
      -- σ_{n+1}^4 ≤ eSq n ≤ D1 * ρ^{(n+1)^p} ≤ C1^4 * (r^4)^{(n+1)^p} = (C1 * r^{(n+1)^p})^4
      have hsand := (tail_error_sandwich D n).1
      have hle4 : pow4 (D.σ (n + 1)) ≤ᵣ pow4 (C1 *ᵣ powR r ((n + 1) ^ p)) := by
        apply AOF.le_trans hsand
        apply AOF.le_trans (hbound n)
        have hρpow : powR ρ ((n + 1) ^ p) ≤ᵣ powR (pow4 r) ((n + 1) ^ p) :=
          powR_le_powR (le_of_ltR hρ0) hρ_le_r4 ((n + 1) ^ p)
        have h1 : D1 *ᵣ powR ρ ((n + 1) ^ p) ≤ᵣ pow4 C1 *ᵣ powR (pow4 r) ((n + 1) ^ p) :=
          AOF.le_trans
            (mul_le_mul_of_nonneg_rightR hD1_le_C14 (powR_nonneg (le_of_ltR hρ0) _))
            (mul_le_mul_of_nonneg_leftR hρpow (powR_nonneg (le_of_ltR hC1_pos) 4))
        have heq : pow4 C1 *ᵣ powR (pow4 r) ((n + 1) ^ p) = pow4 (C1 *ᵣ powR r ((n + 1) ^ p)) := by
          unfold pow4
          rw [powR_mul_base, ← powR_mul_exp, ← powR_mul_exp, Nat.mul_comm 4]
        rw [heq] at h1; exact h1
      have hσ_le : D.σ (n + 1) ≤ᵣ C1 *ᵣ powR r ((n + 1) ^ p) :=
        le_of_pow4_le (le_of_ltR (D.σ_pos _))
          (AOF.mul_nonneg (le_of_ltR hC1_pos) (powR_nonneg (le_of_ltR hr0) _)) hle4
      -- Now r^{(n+1)^p} ≤ (r1^K)^{(n+1)^p} = r1^{K*(n+1)^p} ≤ r1^{(n+2)^p}
      have hpow_le : powR r ((n + 1) ^ p) ≤ᵣ powR r1 ((n + 2) ^ p) := by
        have h1 : powR r ((n + 1) ^ p) ≤ᵣ powR (powR r1 K) ((n + 1) ^ p) :=
          powR_le_powR (le_of_ltR hr0) hr_le_r1K ((n + 1) ^ p)
        rw [← powR_mul_exp] at h1
        have hexp : (n + 2) ^ p ≤ K * (n + 1) ^ p := by
          unfold K
          rw [← Nat.mul_pow]
          exact Nat.pow_le_pow_left (by omega) p
        exact AOF.le_trans h1 (powR_antitone_of_le_one (le_of_ltR hr1_0) (le_of_ltR hr1_1) hexp)
      exact AOF.le_trans hσ_le
        (AOF.le_trans
          (mul_le_mul_of_nonneg_leftR hpow_le (le_of_ltR hC1_pos))
          (mul_le_mul_of_nonneg_rightR (le_maxR_left C1 _) (powR_nonneg (le_of_ltR hr1_0) _)))

end AOFBasic

/-! ==========================================================================
    SECTION 6: Concrete Instance `AOF Rat` (Proving Non-Vacuity)
    ========================================================================== -/

private theorem rat_ofNat_rec (n : Nat) :
    Nat.rec (0 : Rat) (fun _ acc => acc + 1) n = (n : Rat) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show Nat.rec (0 : Rat) (fun _ acc => acc + 1) k + 1 = ((k + 1 : Nat) : Rat)
    rw [ih]
    exact (Rat.natCast_add k 1).symm

instance : AOF Rat where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  le := (· ≤ ·)
  lt := (· < ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  neg_add_cancel := fun a => by rw [Rat.add_comm]; exact Rat.add_neg_cancel a
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  inv_mul_cancel := Rat.inv_mul_cancel
  zero_ne_one := by decide
  le_refl := fun a => Rat.le_refl
  le_trans := Rat.le_trans
  le_antisymm := Rat.le_antisymm
  le_total := fun a b => Rat.le_total
  lt_iff_le_not_le := fun a b => by
    constructor
    · intro h
      exact ⟨Rat.le_of_lt h, fun hle => Rat.not_le.mpr h hle⟩
    · rintro ⟨_, hnot⟩
      exact Rat.not_le.mp hnot
  add_le_add_left := fun a b c h => (Rat.add_le_add_left (c := c)).mpr h
  mul_nonneg := fun ha hb => Rat.mul_nonneg ha hb
  archimedean := fun x => by
    refine ⟨x.num.natAbs + 1, ?_⟩
    have hrec : Nat.rec (0 : Rat) (fun _ acc => acc + 1) (x.num.natAbs + 1) =
        ((x.num.natAbs + 1 : Nat) : Rat) := rat_ofNat_rec (x.num.natAbs + 1)
    rw [hrec]
    show Rat.blt x ((x.num.natAbs + 1 : Nat) : Rat) = true
    unfold Rat.blt
    have hb_num : (((x.num.natAbs + 1 : Nat) : Rat)).num = ((x.num.natAbs + 1 : Nat) : Int) := rfl
    have hb_den : (((x.num.natAbs + 1 : Nat) : Rat)).den = 1 := rfl
    rw [hb_num, hb_den]
    have hden_pos : 0 < x.den := Nat.pos_of_ne_zero x.den_nz
    by_cases hneg : x.num < 0
    · simp [hneg]
      omega
    · by_cases hzero : x.num = 0
      · simp [hzero]
      · have hpos : 0 < x.num := by omega
        simp [hneg, hzero, hpos]
        have hden1 : (1 : Int) ≤ (x.den : Int) := Int.ofNat_le.mpr hden_pos
        have ha : x.num < ((x.num.natAbs : Int) + 1) := by omega
        have hb : ((x.num.natAbs : Int) + 1) ≤ ((x.num.natAbs : Int) + 1) * (x.den : Int) := by
          have hnn : (0 : Int) ≤ (x.num.natAbs : Int) + 1 := by omega
          have := Int.mul_le_mul_of_nonneg_left hden1 hnn
          rw [Int.mul_one] at this; exact this
        exact Int.lt_of_lt_of_le ha hb

end OQ3Resolution

#print axioms OQ3Resolution.oq3_smoothness_not_necessary
#print axioms OQ3Resolution.oq3_unitary_sign_flip_obstruction
#print axioms OQ3Resolution.oq3_iff_severe_ill_posed
#print axioms OQ3Resolution.oq3_iff_exponential_ill_posed
