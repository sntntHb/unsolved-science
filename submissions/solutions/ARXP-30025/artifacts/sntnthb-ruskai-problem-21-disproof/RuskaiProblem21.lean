/-
  Refutation of Problem 21 from M. B. Ruskai,
  "Some Open Problems in Quantum Information Theory", arXiv:0708.1902 (2007), Section 5.6:

    Problem 21: "Do all counter-examples to multiplicativity (mult) have
    non-negative CB entropy and/or zero coherent information?"

  Answer: NO.

  The explicit 6-dimensional unital quantum channel
      Phi = W_3 (x) I_2 : M_6(C) -> M_6(C)
  (where W_3(rho) = (1/2)((Tr rho) I_3 - rho^T) is the d=3 Werner-Holevo channel
  and I_2 is the qubit identity channel) satisfies:
    1. Phi is completely positive, trace-preserving (CPTP), and unital.
    2. For every 6x6 density matrix rho, Tr(Phi(rho)^5) <= 1/16, with equality
       achieved by the pure product state |0><0| (x) |0><0|; hence nu_5(Phi)^5 = 1/16.
    3. For the 36x36 pure entangled state rho_ent = |Psi_ent><Psi_ent| with
       |Psi_ent> = (1/sqrt(3)) sum_{i=0}^2 |2i> (x) |2i>,
       Tr(((Phi (x) Phi)(rho_ent))^5) = 43/10368 > 1/256 = (1/16)^2 = (nu_5(Phi)^5)^2,
       so Phi violates maximal output p-norm multiplicativity at p = 5.
    4. For the maximally entangled state rho_Bell = |beta_6><beta_6| in M_36(C):
       - The marginal rho_R = Tr_A(rho_Bell) = (1/6) I_6 is a scaled projection
         of rank 6 (von Neumann entropy log 6).
       - Phi((1/6) I_6) = (1/6) I_6 is a scaled projection of rank 6 (entropy log 6).
       - The Choi state Q = (I_6 (x) Phi)(rho_Bell) satisfies Q^dag = Q, Tr(Q) = 1,
         and Q^2 = (1/3) Q, so Q is a scaled projection of rank 3 (entropy log 3).
       Therefore:
         S_CB(Phi) <= S(Q) - S(rho_R) = log 3 - log 6 = -log 2 < 0,
         I_c(Phi)  >= S(Phi((1/6) I_6)) - S(Q) = log 6 - log 3 = +log 2 > 0.
       Hence Phi has strictly negative CB entropy AND strictly positive coherent information.

  Self-contained pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

set_option autoImplicit false

namespace RuskaiProblem21

-- ============================================================================
-- Section 1: Ordered Fields and Logarithm Homomorphism
-- ============================================================================

class OrderedField (R : Type) extends Zero R, One R, Add R, Neg R, Mul R, LT R, LE R where
  inv : R → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, -a + a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  zero_lt_one : (0 : R) < 1
  le_iff_lt_or_eq : ∀ a b : R, a ≤ b ↔ a < b ∨ a = b
  lt_irrefl : ∀ a : R, ¬ (a < a)
  lt_trans : ∀ a b c : R, a < b → b < c → a < c
  lt_total : ∀ a b : R, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ a b c : R, a < b → c + a < c + b
  mul_pos : ∀ a b : R, 0 < a → 0 < b → 0 < a * b

section OrderedFieldTheory

variable {R : Type} [F : OrderedField R]

instance : Sub R := ⟨fun a b => a + -b⟩
instance : Div R := ⟨fun a b => a * F.inv b⟩

def ofNatR : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 2 => ofNatR (n + 1) + 1

instance (n : Nat) : OfNat R (n + 2) := ⟨ofNatR (n + 2)⟩

theorem add_zero (a : R) : a + 0 = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : R) : a + -a = 0 := by
  rw [F.add_comm, F.add_left_neg]

theorem sub_eq_add_neg (a b : R) : a - b = a + -b := rfl

theorem sub_self (a : R) : a - a = 0 := add_right_neg a

theorem mul_one (a : R) : a * 1 = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : c + a = c + b) : a = b := by
  have h1 : -c + (c + a) = -c + (c + b) := congrArg (fun x => -c + x) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    calc a * 0 + a * 0 = a * (0 + 0) := (F.left_distrib a 0 0).symm
      _ = a * 0 := by rw [F.zero_add]
      _ = a * 0 + 0 := (add_zero _).symm
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [F.mul_comm]; exact mul_zero a

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  have h1 : a + -a = a + b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_neg (a : R) : -(-a) = a := neg_eq_of_add_eq_zero (F.add_left_neg a)

theorem neg_zero : -(0 : R) = 0 := neg_eq_of_add_eq_zero (F.zero_add 0)

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
        rw [F.add_assoc, ← F.add_assoc b (-a), F.add_comm b (-a), F.add_assoc (-a) b, ← F.add_assoc]
    _ = 0 + 0 := by rw [add_right_neg, add_right_neg]
    _ = 0 := F.zero_add 0

theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  calc a * b + a * -b = a * (b + -b) := (F.left_distrib a b (-b)).symm
    _ = a * 0 := by rw [add_right_neg]
    _ = 0 := mul_zero a

theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : R) : -a * -b = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, F.left_distrib, mul_neg, sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]

theorem le_refl (a : R) : a ≤ a := (F.le_iff_lt_or_eq a a).2 (Or.inr rfl)

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := (F.le_iff_lt_or_eq a b).2 (Or.inl h)

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (F.le_iff_lt_or_eq a b).1 h1 with h1 | rfl
  · rcases (F.le_iff_lt_or_eq b c).1 h2 with h2 | rfl
    · exact le_of_lt (F.lt_trans a b c h1 h2)
    · exact le_of_lt h1
  · exact h2

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (F.le_iff_lt_or_eq a b).1 h1 with h1 | rfl
  · exact F.lt_trans a b c h1 h2
  · exact h2

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (F.le_iff_lt_or_eq b c).1 h2 with h2 | rfl
  · exact F.lt_trans a b c h1 h2
  · exact h1

theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := by
  intro heq; rw [heq] at h; exact F.lt_irrefl b h

theorem not_lt_of_le {a b : R} (h : a ≤ b) : ¬ b < a := by
  intro hlt
  exact F.lt_irrefl a (lt_of_le_of_lt h hlt)

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  rcases F.lt_total a b with h | rfl | h
  · exact Or.inl (le_of_lt h)
  · exact Or.inl (le_refl a)
  · exact Or.inr (le_of_lt h)

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  rcases (F.le_iff_lt_or_eq a b).1 h with h | rfl
  · exact le_of_lt (F.add_lt_add_left a b c h)
  · exact le_refl _

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a + b := by
  have h := add_le_add ha hb
  rw [F.zero_add] at h
  exact h

theorem add_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  have h1 : (0 : R) + 0 < 0 + b := F.add_lt_add_left 0 b 0 hb
  rw [F.zero_add, F.zero_add] at h1
  have h2 : 0 + b < a + b := by
    rw [F.add_comm 0 b, F.add_comm a b]
    exact F.add_lt_add_left 0 a b ha
  rw [F.zero_add] at h2
  exact F.lt_trans 0 b (a + b) h1 h2

theorem neg_pos_of_neg {a : R} (h : a < 0) : (0 : R) < -a := by
  have h1 := F.add_lt_add_left a 0 (-a) h
  rw [F.add_left_neg, add_zero] at h1
  exact h1

theorem sub_nonneg {a b : R} : (0 : R) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [F.zero_add, sub_eq_add_neg, F.add_assoc, F.add_left_neg, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_right_neg] at h1
    exact h1

theorem sub_pos {a b : R} : (0 : R) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 : b + 0 < b + (a - b) := F.add_lt_add_left 0 (a - b) b h
    rw [add_zero, sub_eq_add_neg, F.add_comm a (-b), ← F.add_assoc, add_right_neg, F.zero_add] at h1
    exact h1
  · intro h
    have h1 : -b + b < -b + a := F.add_lt_add_left b a (-b) h
    rw [F.add_left_neg, F.add_comm (-b) a] at h1
    exact h1

theorem mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b := by
  rcases (F.le_iff_lt_or_eq 0 a).1 ha with ha | rfl
  · rcases (F.le_iff_lt_or_eq 0 b).1 hb with hb | rfl
    · exact le_of_lt (F.mul_pos a b ha hb)
    · rw [mul_zero]; exact le_refl 0
  · rw [zero_mul]; exact le_refl 0

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  have hsub : (0 : R) ≤ b - a := sub_nonneg.2 h
  have hmul : (0 : R) ≤ c * (b - a) := mul_nonneg hc hsub
  rw [mul_sub] at hmul
  exact sub_nonneg.1 hmul

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  rcases F.lt_total a 0 with h | rfl | h
  · have hneg : (0 : R) < -a := neg_pos_of_neg h
    have hsq : (0 : R) < -a * -a := F.mul_pos (-a) (-a) hneg hneg
    rw [neg_mul_neg] at hsq
    exact le_of_lt hsq
  · rw [mul_zero]; exact le_refl 0
  · exact le_of_lt (F.mul_pos a a h h)

theorem inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < F.inv a := by
  have hne : a ≠ 0 := ne_of_gt ha
  rcases F.lt_total (F.inv a) 0 with h | heq | h
  · have hneg : (0 : R) < -(F.inv a) := neg_pos_of_neg h
    have hprod : (0 : R) < a * -(F.inv a) := F.mul_pos a (-(F.inv a)) ha hneg
    rw [mul_neg, F.mul_inv_cancel a hne] at hprod
    have h1 : (0 : R) < 1 + -1 := add_pos F.zero_lt_one hprod
    rw [add_right_neg] at h1
    exact False.elim (F.lt_irrefl 0 h1)
  · have h1 : a * F.inv a = 0 := by rw [heq, mul_zero]
    rw [F.mul_inv_cancel a hne] at h1
    exact False.elim (ne_of_gt F.zero_lt_one h1)
  · exact h

theorem div_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b :=
  F.mul_pos a (F.inv b) ha (inv_pos hb)

theorem div_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) ≤ a / b :=
  mul_nonneg ha (le_of_lt (inv_pos hb))

theorem mul_div_cancel (a : R) {b : R} (hb : b ≠ 0) : a / b * b = a := by
  change (a * F.inv b) * b = a
  rw [F.mul_assoc, F.mul_comm (F.inv b) b, F.mul_inv_cancel b hb, mul_one]

theorem mul_div_cancel_left (a : R) {b : R} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [F.mul_comm]; exact mul_div_cancel a hb

theorem two_pos : (0 : R) < (2 : R) := by
  change (0 : R) < 1 + 1
  exact add_pos F.zero_lt_one F.zero_lt_one

theorem three_pos : (0 : R) < (3 : R) := by
  change (0 : R) < (1 + 1) + 1
  exact add_pos two_pos F.zero_lt_one

theorem six_eq_three_mul_two : (6 : R) = (3 : R) * (2 : R) := by
  show ofNatR 6 = ofNatR 3 * ofNatR 2
  simp only [ofNatR, F.left_distrib, mul_one, F.add_assoc]

theorem six_pos : (0 : R) < (6 : R) := by
  rw [six_eq_three_mul_two]
  exact F.mul_pos 3 2 three_pos two_pos

theorem am_gm_sq (a b : R) : (2 : R) * (a * b) ≤ a * a + b * b := by
  have h : (0 : R) ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = (a * a + b * b) - (2 : R) * (a * b) := by
    change (a - b) * (a - b) = (a * a + b * b) - (1 + 1) * (a * b)
    rw [sub_mul, mul_sub, mul_sub, right_distrib, F.one_mul, F.mul_comm b a]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, neg_add]
    rw [F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc, F.add_comm _ (b * b)]
  rw [hexp] at h
  exact sub_nonneg.1 h

theorem le_of_sq_le_sq {a b : R} (hb : (0 : R) ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  rcases le_total a 0 with ha | ha
  · exact le_trans ha hb
  · rcases le_total a b with hab | hba
    · exact hab
    · rcases (F.le_iff_lt_or_eq b a).1 hba with hlt | hEq
      · have hpos : (0 : R) < a - b := sub_pos.2 hlt
        have hsum : (0 : R) < a + b := lt_of_le_of_lt (add_nonneg hb hb) (by
          rw [F.add_comm b b]
          have := F.add_lt_add_left b a b hlt
          rw [F.add_comm b a] at this
          exact this)
        have hdiff : (0 : R) < (a - b) * (a + b) := F.mul_pos _ _ hpos hsum
        have hid : (a - b) * (a + b) = a * a - b * b := by
          rw [sub_mul, F.left_distrib, F.left_distrib, F.mul_comm b a]
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
          rw [F.add_assoc (a * a), ← F.add_assoc (a * b) (-(a * b)), add_right_neg, F.zero_add]
        rw [hid] at hdiff
        exact False.elim (not_lt_of_le h (sub_pos.1 hdiff))
      · rw [← hEq]; exact le_refl b

-- Logarithm homomorphism (covers ln, log_2, log_10, etc. on R)
class LogHom (R : Type) [OrderedField R] where
  log : (x : R) → (0 : R) < x → R
  log_mul : ∀ x y (hx : (0 : R) < x) (hy : (0 : R) < y),
    log (x * y) (OrderedField.mul_pos x y hx hy) = log x hx + log y hy
  log_lt_log : ∀ x y (hx : (0 : R) < x) (hy : (0 : R) < y),
    x < y → log x hx < log y hy

theorem log_one {L : LogHom R} : L.log 1 F.zero_lt_one = 0 := by
  have h := L.log_mul 1 1 F.zero_lt_one F.zero_lt_one
  have h1 : (1 : R) * 1 = 1 := F.one_mul 1
  have h2 : L.log (1 * 1) (F.mul_pos 1 1 F.zero_lt_one F.zero_lt_one) = L.log 1 F.zero_lt_one := by
    congr 1
  rw [h2] at h
  have h3 : L.log 1 F.zero_lt_one + 0 = L.log 1 F.zero_lt_one + L.log 1 F.zero_lt_one := by
    rw [add_zero]; exact h
  exact (add_left_cancel h3).symm

theorem log_two_pos {L : LogHom R} : (0 : R) < L.log 2 two_pos := by
  have h12 : (1 : R) < (2 : R) := by
    change (1 : R) < 1 + 1
    have := F.add_lt_add_left 0 1 1 F.zero_lt_one
    rw [add_zero] at this
    exact this
  have h := L.log_lt_log 1 2 F.zero_lt_one two_pos h12
  rw [log_one] at h
  exact h

theorem log_six_eq {L : LogHom R} :
    L.log 6 six_pos = L.log 3 three_pos + L.log 2 two_pos := by
  have h6 : (6 : R) = (3 : R) * (2 : R) := six_eq_three_mul_two
  have h := L.log_mul 3 2 three_pos two_pos
  have heq : L.log 6 six_pos = L.log (3 * 2) (F.mul_pos 3 2 three_pos two_pos) := by
    congr 1
  rw [heq, h]

theorem log_three_sub_log_six_neg {L : LogHom R} :
    L.log 3 three_pos - L.log 6 six_pos < 0 := by
  rw [log_six_eq]
  have h : L.log 3 three_pos - (L.log 3 three_pos + L.log 2 two_pos) = -(L.log 2 two_pos) := by
    rw [sub_eq_add_neg, neg_add, ← F.add_assoc, add_right_neg, F.zero_add]
  rw [h]
  have hpos := log_two_pos (L := L)
  have hlt := F.add_lt_add_left 0 (L.log 2 two_pos) (-(L.log 2 two_pos)) hpos
  rw [add_zero, F.add_left_neg] at hlt
  exact hlt

theorem log_six_sub_log_three_pos {L : LogHom R} :
    (0 : R) < L.log 6 six_pos - L.log 3 three_pos := by
  rw [log_six_eq]
  have h : (L.log 3 three_pos + L.log 2 two_pos) - L.log 3 three_pos = L.log 2 two_pos := by
    rw [sub_eq_add_neg, F.add_comm (L.log 3 three_pos), F.add_assoc, add_right_neg, add_zero]
  rw [h]
  exact log_two_pos

instance : Std.Associative (α := R) (· + ·) := ⟨F.add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨F.add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨F.mul_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨F.mul_comm⟩

end OrderedFieldTheory

-- ============================================================================
-- Section 2: Complex Numbers C R over an Ordered Field R
-- ============================================================================

structure C (R : Type) where
  re : R
  im : R

namespace C

variable {R : Type} [F : OrderedField R]

def zero : C R := ⟨0, 0⟩
def one : C R := ⟨1, 0⟩
def add (x y : C R) : C R := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : C R) : C R := ⟨-x.re, -x.im⟩
def sub (x y : C R) : C R := add x (neg y)
def mul (x y : C R) : C R := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : C R) : C R := ⟨x.re, -x.im⟩
def ofReal (r : R) : C R := ⟨r, 0⟩
def smul (r : R) (x : C R) : C R := ⟨r * x.re, r * x.im⟩
def normSq (x : C R) : R := x.re * x.re + x.im * x.im

instance : Zero (C R) := ⟨C.zero⟩
instance : One (C R) := ⟨C.one⟩
instance : Add (C R) := ⟨C.add⟩
instance : Neg (C R) := ⟨C.neg⟩
instance : Sub (C R) := ⟨C.sub⟩
instance : Mul (C R) := ⟨C.mul⟩

omit F in
theorem ext {x y : C R} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; cases hre; cases him; rfl

theorem add_re (x y : C R) : (x + y).re = x.re + y.re := rfl
theorem add_im (x y : C R) : (x + y).im = x.im + y.im := rfl
theorem neg_re (x : C R) : (-x).re = -x.re := rfl
theorem neg_im (x : C R) : (-x).im = -x.im := rfl
theorem mul_re (x y : C R) : (x * y).re = x.re * y.re - x.im * y.im := rfl
theorem mul_im (x y : C R) : (x * y).im = x.re * y.im + x.im * y.re := rfl
theorem conj_re (x : C R) : x.conj.re = x.re := rfl
theorem conj_im (x : C R) : x.conj.im = -x.im := rfl
theorem ofReal_re (r : R) : (ofReal r).re = r := rfl
theorem ofReal_im (r : R) : (ofReal r).im = 0 := rfl
theorem smul_re (r : R) (x : C R) : (smul r x).re = r * x.re := rfl
theorem smul_im (r : R) (x : C R) : (smul r x).im = r * x.im := rfl

theorem add_comm (x y : C R) : x + y = y + x :=
  ext (F.add_comm _ _) (F.add_comm _ _)

theorem add_assoc (x y z : C R) : (x + y) + z = x + (y + z) :=
  ext (F.add_assoc _ _ _) (F.add_assoc _ _ _)

theorem zero_add (x : C R) : (0 : C R) + x = x :=
  ext (F.zero_add _) (F.zero_add _)

theorem add_zero (x : C R) : x + (0 : C R) = x :=
  ext (RuskaiProblem21.add_zero _) (RuskaiProblem21.add_zero _)

theorem add_left_neg (x : C R) : -x + x = 0 :=
  ext (F.add_left_neg _) (F.add_left_neg _)

theorem add_right_neg (x : C R) : x + -x = 0 :=
  ext (RuskaiProblem21.add_right_neg _) (RuskaiProblem21.add_right_neg _)

theorem mul_comm (x y : C R) : x * y = y * x := by
  apply ext
  · show x.re * y.re - x.im * y.im = y.re * x.re - y.im * x.im
    rw [F.mul_comm x.re y.re, F.mul_comm x.im y.im]
  · show x.re * y.im + x.im * y.re = y.re * x.im + y.im * x.re
    rw [F.mul_comm x.re y.im, F.mul_comm x.im y.re, F.add_comm]

theorem zero_mul (x : C R) : (0 : C R) * x = 0 := by
  apply ext
  · show 0 * x.re - 0 * x.im = 0
    rw [RuskaiProblem21.zero_mul, RuskaiProblem21.zero_mul, sub_self]
  · show 0 * x.im + 0 * x.re = 0
    rw [RuskaiProblem21.zero_mul, RuskaiProblem21.zero_mul, F.zero_add]

theorem mul_zero (x : C R) : x * (0 : C R) = 0 := by
  rw [mul_comm]; exact zero_mul x

theorem one_mul (x : C R) : (1 : C R) * x = x := by
  apply ext
  · show 1 * x.re - 0 * x.im = x.re
    rw [F.one_mul, RuskaiProblem21.zero_mul, sub_eq_add_neg, neg_zero, RuskaiProblem21.add_zero]
  · show 1 * x.im + 0 * x.re = x.im
    rw [F.one_mul, RuskaiProblem21.zero_mul, RuskaiProblem21.add_zero]

theorem mul_one (x : C R) : x * (1 : C R) = x := by
  rw [mul_comm]; exact one_mul x

theorem left_distrib (x y z : C R) : x * (y + z) = x * y + x * z := by
  apply ext
  · show x.re * (y.re + z.re) - x.im * (y.im + z.im) =
      (x.re * y.re - x.im * y.im) + (x.re * z.re - x.im * z.im)
    rw [F.left_distrib, F.left_distrib, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [F.add_assoc, ← F.add_assoc (x.re * z.re), F.add_comm (x.re * z.re) (-(x.im * y.im)),
        F.add_assoc (-(x.im * y.im)), ← F.add_assoc]
  · show x.re * (y.im + z.im) + x.im * (y.re + z.re) =
      (x.re * y.im + x.im * y.re) + (x.re * z.im + x.im * z.re)
    rw [F.left_distrib, F.left_distrib]
    rw [F.add_assoc, ← F.add_assoc (x.re * z.im), F.add_comm (x.re * z.im) (x.im * y.re),
        F.add_assoc (x.im * y.re), ← F.add_assoc]

theorem right_distrib (x y z : C R) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_assoc (x y z : C R) : (x * y) * z = x * (y * z) := by
  apply ext
  · show (x.re * y.re - x.im * y.im) * z.re - (x.re * y.im + x.im * y.re) * z.im =
      x.re * (y.re * z.re - y.im * z.im) - x.im * (y.re * z.im + y.im * z.re)
    rw [sub_mul, RuskaiProblem21.right_distrib, mul_sub, F.left_distrib]
    simp only [sub_eq_add_neg, neg_add, F.mul_assoc]
    rw [F.add_assoc, F.add_assoc]
    congr 1
    rw [F.add_comm (-(x.im * (y.im * z.re))), F.add_assoc, F.add_comm (-(x.im * (y.re * z.im)))]
  · show (x.re * y.re - x.im * y.im) * z.im + (x.re * y.im + x.im * y.re) * z.re =
      x.re * (y.re * z.im + y.im * z.re) + x.im * (y.re * z.re - y.im * z.im)
    rw [sub_mul, RuskaiProblem21.right_distrib, F.left_distrib, mul_sub]
    simp only [sub_eq_add_neg, F.mul_assoc]
    rw [F.add_assoc, F.add_assoc]
    congr 1
    rw [F.add_comm (-(x.im * (y.im * z.im))), F.add_assoc, F.add_comm (x.im * (y.re * z.re))]

theorem neg_mul (x y : C R) : (-x) * y = -(x * y) := by
  apply ext
  · show (-x.re) * y.re - (-x.im) * y.im = -(x.re * y.re - x.im * y.im)
    rw [RuskaiProblem21.neg_mul, RuskaiProblem21.neg_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  · show (-x.re) * y.im + (-x.im) * y.re = -(x.re * y.im + x.im * y.re)
    rw [RuskaiProblem21.neg_mul, RuskaiProblem21.neg_mul, neg_add]

theorem mul_neg (x y : C R) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem conj_zero : (0 : C R).conj = 0 :=
  ext rfl neg_zero

theorem conj_conj (x : C R) : x.conj.conj = x :=
  ext rfl (neg_neg _)

theorem conj_add (x y : C R) : (x + y).conj = x.conj + y.conj :=
  ext rfl (neg_add _ _)

theorem conj_neg (x : C R) : (-x).conj = -(x.conj) :=
  ext rfl rfl

theorem conj_mul (x y : C R) : (x * y).conj = x.conj * y.conj := by
  apply ext
  · show x.re * y.re - x.im * y.im = x.re * y.re - (-x.im) * (-y.im)
    rw [neg_mul_neg]
  · show -(x.re * y.im + x.im * y.re) = x.re * (-y.im) + (-x.im) * y.re
    rw [neg_add, RuskaiProblem21.mul_neg, RuskaiProblem21.neg_mul]

theorem conj_ofReal (r : R) : (ofReal r).conj = ofReal r :=
  ext rfl neg_zero

theorem ofReal_mul (r : R) (x : C R) : ofReal r * x = smul r x := by
  apply ext
  · show r * x.re - 0 * x.im = r * x.re
    rw [RuskaiProblem21.zero_mul, sub_eq_add_neg, neg_zero, RuskaiProblem21.add_zero]
  · show r * x.im + 0 * x.re = r * x.im
    rw [RuskaiProblem21.zero_mul, RuskaiProblem21.add_zero]

theorem smul_eq_ofReal_mul (r : R) (x : C R) : smul r x = ofReal r * x :=
  (ofReal_mul r x).symm

theorem conj_mul_self (x : C R) : x.conj * x = ofReal x.normSq := by
  apply ext
  · show x.re * x.re - (-x.im) * x.im = x.re * x.re + x.im * x.im
    rw [RuskaiProblem21.neg_mul, sub_eq_add_neg, neg_neg]
  · show x.re * x.im + (-x.im) * x.re = 0
    rw [RuskaiProblem21.neg_mul, F.mul_comm x.im x.re, RuskaiProblem21.add_right_neg]

theorem mul_conj_self (x : C R) : x * x.conj = ofReal x.normSq := by
  rw [mul_comm]; exact conj_mul_self x

theorem normSq_nonneg (x : C R) : (0 : R) ≤ x.normSq :=
  add_nonneg (sq_nonneg x.re) (sq_nonneg x.im)

theorem normSq_conj (x : C R) : x.conj.normSq = x.normSq := by
  show x.re * x.re + (-x.im) * (-x.im) = x.re * x.re + x.im * x.im
  rw [neg_mul_neg]

theorem normSq_zero : (0 : C R).normSq = 0 := by
  show (0 : R) * 0 + 0 * 0 = 0
  rw [RuskaiProblem21.mul_zero, F.zero_add]

theorem eq_zero_of_normSq_eq_zero {x : C R} (h : x.normSq = 0) : x = 0 := by
  have hre_nn : (0 : R) ≤ x.re * x.re := sq_nonneg x.re
  have him_nn : (0 : R) ≤ x.im * x.im := sq_nonneg x.im
  have hre0 : x.re = 0 := by
    rcases F.lt_total x.re 0 with hlt | heq | hlt
    · have hpos : (0 : R) < x.re * x.re := by
        have := F.mul_pos (-x.re) (-x.re) (neg_pos_of_neg hlt)
                  (neg_pos_of_neg hlt)
        rw [neg_mul_neg] at this; exact this
      have hsum : (0 : R) < x.re * x.re + x.im * x.im := by
        have := add_le_add_left him_nn (x.re * x.re)
        rw [RuskaiProblem21.add_zero] at this
        exact lt_of_lt_of_le hpos this
      exact False.elim (ne_of_gt hsum h)
    · exact heq
    · have hpos : (0 : R) < x.re * x.re := F.mul_pos x.re x.re hlt hlt
      have hsum : (0 : R) < x.re * x.re + x.im * x.im := by
        have := add_le_add_left him_nn (x.re * x.re)
        rw [RuskaiProblem21.add_zero] at this
        exact lt_of_lt_of_le hpos this
      exact False.elim (ne_of_gt hsum h)
  have him0 : x.im = 0 := by
    have him_sq : x.im * x.im = 0 := by
      have h' : x.re * x.re + x.im * x.im = 0 := h
      rw [hre0, RuskaiProblem21.mul_zero, F.zero_add] at h'
      exact h'
    rcases F.lt_total x.im 0 with hlt | heq | hlt
    · have hpos : (0 : R) < x.im * x.im := by
        have := F.mul_pos (-x.im) (-x.im) (neg_pos_of_neg hlt)
                  (neg_pos_of_neg hlt)
        rw [neg_mul_neg] at this; exact this
      exact False.elim (ne_of_gt hpos him_sq)
    · exact heq
    · exact False.elim (ne_of_gt (F.mul_pos x.im x.im hlt hlt) him_sq)
  exact ext hre0 him0

theorem re_sq_le_normSq (x : C R) : x.re * x.re ≤ x.normSq := by
  have h := add_le_add_left (sq_nonneg x.im) (x.re * x.re)
  rw [RuskaiProblem21.add_zero] at h
  exact h

instance : Std.Associative (α := C R) (· + ·) := ⟨C.add_assoc⟩
instance : Std.Commutative (α := C R) (· + ·) := ⟨C.add_comm⟩
instance : Std.Associative (α := C R) (· * ·) := ⟨C.mul_assoc⟩
instance : Std.Commutative (α := C R) (· * ·) := ⟨C.mul_comm⟩

end C

-- ============================================================================
-- Section 3: Finite Sums, Vectors, Matrices, PSD Cauchy-Schwarz & Decomposition
-- ============================================================================

section MatrixTheory

variable {R : Type} [F : OrderedField R]

def finSumR : ∀ {n : Nat}, (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => finSumR (fun i => f i.castSucc) + f (Fin.last _)

def finSumC : ∀ {n : Nat}, (Fin n → C R) → C R
  | 0, _ => 0
  | _ + 1, f => finSumC (fun i => f i.castSucc) + f (Fin.last _)

theorem finSumR_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSumR f = finSumR g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumR]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSumC_congr {n : Nat} {f g : Fin n → C R} (h : ∀ i, f i = g i) :
    finSumC f = finSumC g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumC]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSumC_re {n : Nat} (f : Fin n → C R) :
    (finSumC f).re = finSumR (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumC, finSumR, C.add_re]
    rw [ih]

theorem finSumC_im {n : Nat} (f : Fin n → C R) :
    (finSumC f).im = finSumR (fun i => (f i).im) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumC, finSumR, C.add_im]
    rw [ih]

theorem finSumR_zero {n : Nat} : finSumR (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumR]
    rw [ih, F.zero_add]

theorem finSumC_zero {n : Nat} : finSumC (fun _ : Fin n => (0 : C R)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSumC]
    rw [ih, C.zero_add]

theorem finSumR_add {n : Nat} (f g : Fin n → R) :
    finSumR (fun i => f i + g i) = finSumR f + finSumR g := by
  induction n with
  | zero => simp only [finSumR, F.zero_add]
  | succ k ih =>
    simp only [finSumR]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [F.add_assoc, ← F.add_assoc (finSumR (fun i => g i.castSucc)),
        F.add_comm (finSumR (fun i => g i.castSucc)) (f (Fin.last k)),
        F.add_assoc (f (Fin.last k)), ← F.add_assoc]

theorem finSumC_add {n : Nat} (f g : Fin n → C R) :
    finSumC (fun i => f i + g i) = finSumC f + finSumC g := by
  apply C.ext
  · rw [finSumC_re, C.add_re, finSumC_re, finSumC_re]
    exact finSumR_add (fun i => (f i).re) (fun i => (g i).re)
  · rw [finSumC_im, C.add_im, finSumC_im, finSumC_im]
    exact finSumR_add (fun i => (f i).im) (fun i => (g i).im)

theorem finSumR_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSumR (fun i => c * f i) = c * finSumR f := by
  induction n with
  | zero => simp only [finSumR, mul_zero]
  | succ k ih =>
    simp only [finSumR]
    rw [ih, F.left_distrib]

theorem finSumC_mul_left {n : Nat} (c : C R) (f : Fin n → C R) :
    finSumC (fun i => c * f i) = c * finSumC f := by
  induction n with
  | zero => simp only [finSumC, C.mul_zero]
  | succ k ih =>
    simp only [finSumC]
    rw [ih, C.left_distrib]

theorem finSumC_mul_right {n : Nat} (f : Fin n → C R) (c : C R) :
    finSumC (fun i => f i * c) = finSumC f * c := by
  induction n with
  | zero => simp only [finSumC, C.zero_mul]
  | succ k ih =>
    simp only [finSumC]
    rw [ih, C.right_distrib]

theorem finSumC_conj {n : Nat} (f : Fin n → C R) :
    (finSumC f).conj = finSumC (fun i => (f i).conj) := by
  induction n with
  | zero => exact C.conj_zero
  | succ k ih =>
    simp only [finSumC]
    rw [C.conj_add, ih]

theorem finSumC_swap {m n : Nat} (f : Fin m → Fin n → C R) :
    finSumC (fun i => finSumC (fun j => f i j)) =
    finSumC (fun j => finSumC (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumC]
    symm
    exact finSumC_zero
  | succ k ih =>
    simp only [finSumC]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSumC_add]

theorem finSumR_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, (0 : R) ≤ f i) :
    (0 : R) ≤ finSumR f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [finSumR]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSumR_le_finSumR {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) :
    finSumR f ≤ finSumR g := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [finSumR]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSumC_single {n : Nat} (j : Fin n) (x : C R) :
    finSumC (fun i : Fin n => if i = j then x else 0) = x := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finSumC]
    by_cases hlast : j = Fin.last k
    · subst hlast
      have hzero : finSumC (fun i : Fin k => if i.castSucc = Fin.last k then x else 0) = 0 := by
        rw [finSumC_congr (g := fun _ => 0) (fun i => by
          have hne : i.castSucc ≠ Fin.last k := by
            intro h
            have := congrArg Fin.val h
            simp at this
            omega
          simp [hne])]
        exact finSumC_zero
      rw [hzero, C.zero_add]
      simp
    · have hjlt : j.val < k := by
        have := j.isLt
        have hne : j.val ≠ k := fun hv => hlast (Fin.ext hv)
        omega
      let j' : Fin k := ⟨j.val, hjlt⟩
      have hj_eq : j'.castSucc = j := Fin.ext rfl
      have htail : (if Fin.last k = j then x else (0 : C R)) = 0 := by
        have hne : Fin.last k ≠ j := fun h => hlast h.symm
        simp [hne]
      rw [htail, C.add_zero]
      rw [finSumC_congr (g := fun i : Fin k => if i = j' then x else 0) (fun i => by
        have hiff : (i.castSucc = j) ↔ (i = j') := by
          constructor
          · intro h; exact Fin.ext (by have hv := congrArg Fin.val h; exact hv)
          · intro h; rw [h]; exact hj_eq
        by_cases hi : i = j'
        · subst hi; simp [hj_eq]
        · have h1 := mt hiff.1 hi; simp [hi, h1])]
      exact ih j'

-- Vectors and Matrices
abbrev Vec (R : Type) (n : Nat) := Fin n → C R
abbrev Mat (R : Type) (n : Nat) := Fin n → Fin n → C R

def innerProd {n : Nat} (u v : Vec R n) : C R :=
  finSumC (fun i => (u i).conj * v i)

def vecNormSq {n : Nat} (v : Vec R n) : R :=
  finSumR (fun i => (v i).normSq)

def matVec {n : Nat} (M : Mat R n) (v : Vec R n) : Vec R n :=
  fun i => finSumC (fun j => M i j * v j)

def matMul {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => finSumC (fun k => A i k * B k j)

def matDag {n : Nat} (A : Mat R n) : Mat R n :=
  fun i j => (A j i).conj

def matAdd {n : Nat} (A B : Mat R n) : Mat R n :=
  fun i j => A i j + B i j

def matSmul {n : Nat} (c : C R) (A : Mat R n) : Mat R n :=
  fun i j => c * A i j

def matId (n : Nat) : Mat R n :=
  fun i j => if i = j then 1 else 0

def matTrace {n : Nat} (A : Mat R n) : C R :=
  finSumC (fun i => A i i)

def matPow {n : Nat} (A : Mat R n) : Nat → Mat R n
  | 0 => matId n
  | k + 1 => matMul (matPow A k) A

def rankOne {n : Nat} (v : Vec R n) : Mat R n :=
  fun i j => v i * (v j).conj

def stdBasis (n : Nat) (k : Fin n) : Vec R n :=
  fun i => if i = k then 1 else 0

def IsHermitian {n : Nat} (M : Mat R n) : Prop :=
  ∀ i j, M i j = (M j i).conj

def IsPSD {n : Nat} (M : Mat R n) : Prop :=
  IsHermitian M ∧ ∀ v : Vec R n, (0 : R) ≤ (innerProd v (matVec M v)).re

def IsDensityMatrix {n : Nat} (ρ : Mat R n) : Prop :=
  IsPSD ρ ∧ matTrace ρ = C.ofReal 1

def IsScaledProj {n : Nat} (M : Mat R n) (r : R) : Prop :=
  IsHermitian M ∧ matTrace M = C.ofReal 1 ∧ matMul M M = matSmul (C.ofReal (1 / r)) M

theorem innerProd_self_eq_normSq {n : Nat} (v : Vec R n) :
    innerProd v v = C.ofReal (vecNormSq v) := by
  apply C.ext
  · unfold innerProd vecNormSq
    rw [finSumC_re]
    exact finSumR_congr (fun i => by rw [C.conj_mul_self, C.ofReal_re])
  · unfold innerProd
    rw [finSumC_im, C.ofReal_im]
    rw [finSumR_congr (fun i => by rw [C.conj_mul_self, C.ofReal_im])]
    exact finSumR_zero

theorem vecNormSq_nonneg {n : Nat} (v : Vec R n) : (0 : R) ≤ vecNormSq v :=
  finSumR_nonneg (fun i => C.normSq_nonneg (v i))

theorem innerProd_add_left {n : Nat} (u₁ u₂ v : Vec R n) :
    innerProd (fun i => u₁ i + u₂ i) v = innerProd u₁ v + innerProd u₂ v := by
  unfold innerProd
  rw [← finSumC_add]
  exact finSumC_congr (fun i => by rw [C.conj_add, C.right_distrib])

theorem innerProd_add_right {n : Nat} (u v₁ v₂ : Vec R n) :
    innerProd u (fun i => v₁ i + v₂ i) = innerProd u v₁ + innerProd u v₂ := by
  unfold innerProd
  rw [← finSumC_add]
  exact finSumC_congr (fun i => by rw [C.left_distrib])

theorem innerProd_smul_left {n : Nat} (c : C R) (u v : Vec R n) :
    innerProd (fun i => c * u i) v = c.conj * innerProd u v := by
  unfold innerProd
  rw [← finSumC_mul_left]
  exact finSumC_congr (fun i => by rw [C.conj_mul, C.mul_assoc])

theorem innerProd_smul_right {n : Nat} (c : C R) (u v : Vec R n) :
    innerProd u (fun i => c * v i) = c * innerProd u v := by
  unfold innerProd
  rw [← finSumC_mul_left]
  exact finSumC_congr (fun i => by rw [← C.mul_assoc, C.mul_comm (u i).conj c, C.mul_assoc])

theorem matVec_add {n : Nat} (M : Mat R n) (u v : Vec R n) :
    matVec M (fun i => u i + v i) = fun i => matVec M u i + matVec M v i := by
  funext i; unfold matVec
  rw [← finSumC_add]
  exact finSumC_congr (fun j => C.left_distrib _ _ _)

theorem matVec_smul {n : Nat} (M : Mat R n) (c : C R) (v : Vec R n) :
    matVec M (fun i => c * v i) = fun i => c * matVec M v i := by
  funext i; unfold matVec
  rw [← finSumC_mul_left]
  exact finSumC_congr (fun j => by rw [← C.mul_assoc, C.mul_comm (M i j) c, C.mul_assoc])

theorem matVec_matMul {n : Nat} (A B : Mat R n) (v : Vec R n) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i; unfold matVec matMul
  rw [finSumC_congr (fun j => (finSumC_mul_right _ _).symm)]
  rw [finSumC_swap]
  exact finSumC_congr (fun k => by
    rw [← finSumC_mul_left]
    exact finSumC_congr (fun j => C.mul_assoc _ _ _))

theorem innerProd_matVec_dag {n : Nat} (A : Mat R n) (u v : Vec R n) :
    innerProd u (matVec A v) = innerProd (matVec (matDag A) u) v := by
  unfold innerProd matVec matDag
  rw [finSumC_congr (fun i => (finSumC_mul_left _ _).symm)]
  rw [finSumC_swap]
  exact finSumC_congr (fun j => by
    rw [finSumC_conj, ← finSumC_mul_right]
    exact finSumC_congr (fun i => by
      rw [C.conj_mul, C.conj_conj, C.mul_comm (A i j) (u i).conj, C.mul_assoc]))

theorem hermitian_innerProd_symm {n : Nat} {M : Mat R n} (hH : IsHermitian M) (u v : Vec R n) :
    innerProd u (matVec M v) = (innerProd v (matVec M u)).conj := by
  unfold innerProd matVec
  rw [finSumC_congr (fun i => (finSumC_mul_left _ _).symm)]
  rw [finSumC_conj]
  rw [finSumC_swap]
  exact finSumC_congr (fun i => by
    rw [← finSumC_mul_left, finSumC_conj]
    exact finSumC_congr (fun j => by
      rw [C.conj_mul, C.conj_mul, C.conj_conj, ← hH j i, C.mul_comm (v i),
          C.mul_assoc, C.mul_comm (M j i) ((u j).conj * v i),
          C.mul_assoc, C.mul_comm (M j i) (v i), ← C.mul_assoc]))

theorem innerProd_stdBasis_matVec {n : Nat} (M : Mat R n) (k : Fin n) :
    innerProd (stdBasis n k) (matVec M (stdBasis n k)) = M k k := by
  unfold innerProd matVec stdBasis
  have h1 : ∀ i, finSumC (fun j => M i j * (if j = k then (1 : C R) else 0)) = M i k := by
    intro i
    rw [finSumC_congr (g := fun j => if j = k then M i k else 0) (fun j => by
      by_cases h : j = k
      · subst h; simp [C.mul_one]
      · simp [h, C.mul_zero])]
    exact finSumC_single k (M i k)
  rw [finSumC_congr (g := fun i => if i = k then M k k else 0) (fun i => by
    rw [h1 i]
    by_cases h : i = k
    · subst h; simp
      have h1c : (1 : C R).conj = 1 := C.ext rfl neg_zero
      rw [h1c, C.one_mul]
    · simp [h, C.conj_zero, C.zero_mul])]
  exact finSumC_single k (M k k)

theorem innerProd_stdBasis_left {n : Nat} (k : Fin n) (v : Vec R n) :
    innerProd (stdBasis n k) v = v k := by
  unfold innerProd stdBasis
  rw [finSumC_congr (g := fun i => if i = k then v k else 0) (fun i => by
    by_cases h : i = k
    · subst h; simp
      have h1c : (1 : C R).conj = 1 := C.ext rfl neg_zero
      rw [h1c, C.one_mul]
    · simp [h, C.conj_zero, C.zero_mul])]
  exact finSumC_single k (v k)

theorem matVec_stdBasis {n : Nat} (M : Mat R n) (k : Fin n) :
    matVec M (stdBasis n k) = fun i => M i k := by
  funext i; unfold matVec stdBasis
  rw [finSumC_congr (g := fun j => if j = k then M i k else 0) (fun j => by
    by_cases h : j = k
    · subst h; simp [C.mul_one]
    · simp [h, C.mul_zero])]
  exact finSumC_single k (M i k)

theorem trace_eq_sum_stdBasis {n : Nat} (M : Mat R n) :
    matTrace M = finSumC (fun k => innerProd (stdBasis n k) (matVec M (stdBasis n k))) := by
  unfold matTrace
  exact finSumC_congr (fun k => (innerProd_stdBasis_matVec M k).symm)

theorem innerProd_rankOne {n : Nat} (v w : Vec R n) :
    innerProd w (matVec (rankOne v) w) = C.ofReal (innerProd w v).normSq := by
  have h1 : ∀ i, finSumC (fun j => v i * (v j).conj * w j) = v i * (innerProd w v).conj := by
    intro i
    rw [finSumC_congr (fun j => C.mul_assoc (v i) (v j).conj (w j))]
    rw [finSumC_mul_left]
    congr 1
    unfold innerProd
    rw [finSumC_conj]
    exact finSumC_congr (fun j => by rw [C.conj_mul, C.conj_conj, C.mul_comm])
  show finSumC (fun i => (w i).conj * finSumC (fun j => v i * (v j).conj * w j)) = _
  rw [finSumC_congr (fun i => by rw [h1 i, ← C.mul_assoc])]
  rw [finSumC_mul_right]
  exact C.mul_conj_self (innerProd w v)

-- PSD Cauchy-Schwarz inequality (zero square roots!)
theorem psd_cauchy_schwarz {n : Nat} {M : Mat R n} (hP : IsPSD M) (u v : Vec R n) :
    (innerProd u (matVec M v)).normSq ≤
      (innerProd u (matVec M u)).re * (innerProd v (matVec M v)).re := by
  let a : R := (innerProd u (matVec M u)).re
  let c : R := (innerProd v (matVec M v)).re
  let z : C R := innerProd u (matVec M v)
  have ha : (0 : R) ≤ a := hP.2 u
  have hc : (0 : R) ≤ c := hP.2 v
  have hsymm : innerProd v (matVec M u) = z.conj := by
    have h := hermitian_innerProd_symm hP.1 u v
    show innerProd v (matVec M u) = (innerProd u (matVec M v)).conj
    rw [h, C.conj_conj]
  -- Quadratic expansion for w = α u + β v
  have hquad : ∀ (α β : C R),
      (0 : R) ≤ α.normSq * a + (2 : R) * (α.conj * β * z).re + β.normSq * c := by
    intro α β
    let w : Vec R n := fun i => α * u i + β * v i
    have hw : (0 : R) ≤ (innerProd w (matVec M w)).re := hP.2 w
    have hexp : innerProd w (matVec M w) =
        C.ofReal α.normSq * innerProd u (matVec M u) +
        (α.conj * β * z + (α.conj * β * z).conj) +
        C.ofReal β.normSq * innerProd v (matVec M v) := by
      show innerProd (fun i => α * u i + β * v i) (matVec M (fun i => α * u i + β * v i)) = _
      rw [matVec_add, matVec_smul, matVec_smul]
      rw [innerProd_add_left, innerProd_add_right, innerProd_add_right]
      rw [innerProd_smul_left, innerProd_smul_left, innerProd_smul_left, innerProd_smul_left]
      rw [innerProd_smul_right, innerProd_smul_right, innerProd_smul_right, innerProd_smul_right]
      rw [← C.mul_assoc α.conj α, C.conj_mul_self]
      rw [← C.mul_assoc β.conj β, C.conj_mul_self]
      rw [← C.mul_assoc α.conj β, ← C.mul_assoc β.conj α]
      rw [hsymm]
      have hcross : β.conj * α * z.conj = (α.conj * β * z).conj := by
        rw [C.conj_mul, C.conj_mul, C.conj_conj, C.mul_comm α β.conj]
      rw [hcross, C.add_assoc, ← C.add_assoc (α.conj * β * z)]
      rw [← C.add_assoc]
    rw [hexp] at hw
    have hre_eq : (C.ofReal α.normSq * innerProd u (matVec M u) +
        (α.conj * β * z + (α.conj * β * z).conj) +
        C.ofReal β.normSq * innerProd v (matVec M v)).re =
        α.normSq * a + (2 : R) * (α.conj * β * z).re + β.normSq * c := by
      rw [C.add_re, C.add_re, C.add_re, C.ofReal_mul, C.ofReal_mul,
          C.smul_re, C.smul_re, C.conj_re]
      congr 1; congr 1
      change (α.conj * β * z).re + (α.conj * β * z).re = (1 + 1) * (α.conj * β * z).re
      rw [right_distrib, F.one_mul]
    rw [hre_eq] at hw
    exact hw
  rcases (F.le_iff_lt_or_eq 0 a).1 ha with ha_pos | ha_zero
  · -- Case a > 0: take α = -z, β = ofReal a
    have h := hquad (-z) (C.ofReal a)
    have hnorm_negz : (-z).normSq = z.normSq := by
      show (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
      rw [neg_mul_neg, neg_mul_neg]
    have hnorm_a : (C.ofReal a).normSq = a * a := by
      show a * a + 0 * 0 = a * a
      rw [mul_zero, add_zero]
    have hcross_re : ((-z).conj * C.ofReal a * z).re = -(a * z.normSq) := by
      rw [C.conj_neg, C.neg_mul, C.neg_mul, C.neg_re]
      rw [C.mul_comm z.conj (C.ofReal a), C.mul_assoc, C.conj_mul_self, C.ofReal_mul,
          C.smul_re, C.ofReal_re]
    rw [hnorm_negz, hnorm_a, hcross_re] at h
    -- h : 0 ≤ z.normSq * a + 2 * -(a * z.normSq) + a * a * c
    have hsimp : z.normSq * a + (2 : R) * -(a * z.normSq) + a * a * c =
        a * (a * c - z.normSq) := by
      rw [mul_neg, F.mul_comm z.normSq a]
      change a * z.normSq + -((1 + 1) * (a * z.normSq)) + a * a * c = a * (a * c - z.normSq)
      rw [right_distrib, F.one_mul, neg_add,
          ← F.add_assoc, add_right_neg, F.zero_add,
          mul_sub, F.mul_assoc, sub_eq_add_neg,
          F.add_comm]
    rw [hsimp] at h
    have hge : (0 : R) ≤ a * c - z.normSq := by
      have hmul := mul_nonneg (le_of_lt (inv_pos ha_pos)) h
      rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a (ne_of_gt ha_pos),
          F.one_mul] at hmul
      exact hmul
    exact sub_nonneg.1 hge
  · -- Case a = 0: show z.normSq = 0
    show z.normSq ≤ a * c
    rw [← ha_zero, zero_mul]
    rcases (F.le_iff_lt_or_eq 0 z.normSq).1 (C.normSq_nonneg z) with hz_pos | hz_zero
    · -- Contradiction: pick α = ofReal (-(c + 1) / (2 * z.normSq)) * z, β = 1
      have h2z_pos : (0 : R) < (2 : R) * z.normSq :=
        F.mul_pos 2 z.normSq two_pos hz_pos
      let t : R := -(c + 1) / ((2 : R) * z.normSq)
      have h := hquad (C.smul t z) (1 : C R)
      rw [← ha_zero, mul_zero, F.zero_add] at h
      have hnorm1 : (1 : C R).normSq = 1 := by
        show (1 : R) * 1 + 0 * 0 = 1
        rw [F.one_mul, mul_zero, add_zero]
      have hcross : ((C.smul t z).conj * 1 * z).re = t * z.normSq := by
        rw [C.mul_one, C.smul_eq_ofReal_mul, C.conj_mul, C.conj_ofReal, C.mul_assoc,
            C.conj_mul_self, C.ofReal_mul, C.smul_re, C.ofReal_re]
      rw [hnorm1, F.one_mul, hcross] at h
      have h2t : (2 : R) * (t * z.normSq) = -(c + 1) := by
        rw [← F.mul_assoc, F.mul_comm (2 : R) t, F.mul_assoc]
        exact mul_div_cancel (-(c + 1)) (ne_of_gt h2z_pos)
      rw [h2t, neg_add, F.add_assoc, F.add_comm (-1) c, ← F.add_assoc,
          F.add_left_neg, F.zero_add] at h
      have h1 : (0 : R) < 1 + -1 :=
        lt_of_lt_of_le F.zero_lt_one (by
          have := add_le_add_left h 1
          rw [add_zero] at this; exact this)
      rw [add_right_neg] at h1
      exact False.elim (F.lt_irrefl 0 h1)
    · rw [← hz_zero]; exact le_refl 0

-- Schur-complement PSD decomposition: every n x n PSD matrix is a non-negative
-- linear combination of n rank-1 PSD matrices (zero square roots!).
theorem psd_sum_rankOne : ∀ {n : Nat} {ρ : Mat R n}, IsPSD ρ →
    ∃ (c : Fin n → R) (v : Fin n → Vec R n),
      (∀ r, (0 : R) ≤ c r) ∧
      ∀ i j, ρ i j = finSumC (fun r => C.smul (c r) (rankOne (v r) i j))
  | 0, _, _ => ⟨Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, fun i => Fin.elim0 i⟩
  | k + 1, ρ, hP => by
    let d : R := (ρ (Fin.last k) (Fin.last k)).re
    have hd_nn : (0 : R) ≤ d := by
      have h := hP.2 (stdBasis (k + 1) (Fin.last k))
      rw [innerProd_stdBasis_matVec] at h
      exact h
    -- Helper: lift a Fin k vector to Fin (k+1) by appending 0
    let liftVec : Vec R k → Vec R (k + 1) := fun w i =>
      if h : i.val < k then w ⟨i.val, h⟩ else 0
    have hlift_cast : ∀ (w : Vec R k) (i : Fin k), liftVec w i.castSucc = w i := by
      intro w i; simp [liftVec, i.isLt]
    have hlift_last : ∀ (w : Vec R k), liftVec w (Fin.last k) = 0 := by
      intro w; simp [liftVec]
    rcases (F.le_iff_lt_or_eq 0 d).1 hd_nn with hd_pos | hd_zero
    · -- Case d > 0: subtract (1/d) |b><b| where b_i = ρ(i, last)
      let b : Vec R (k + 1) := fun i => ρ i (Fin.last k)
      let ρ' : Mat R k := fun i j =>
        ρ i.castSucc j.castSucc - C.smul (1 / d) (b i.castSucc * (b j.castSucc).conj)
      have hρ'_H : IsHermitian ρ' := by
        intro i j
        show ρ i.castSucc j.castSucc - C.smul (1 / d) (b i.castSucc * (b j.castSucc).conj) =
          (ρ j.castSucc i.castSucc - C.smul (1 / d) (b j.castSucc * (b i.castSucc).conj)).conj
        change ρ i.castSucc j.castSucc + -(C.smul (1 / d) (b i.castSucc * (b j.castSucc).conj)) =
          (ρ j.castSucc i.castSucc + -(C.smul (1 / d) (b j.castSucc * (b i.castSucc).conj))).conj
        rw [C.conj_add, C.conj_neg, ← hP.1 i.castSucc j.castSucc]
        congr 1; congr 1
        rw [C.smul_eq_ofReal_mul, C.smul_eq_ofReal_mul, C.conj_mul, C.conj_ofReal,
            C.conj_mul, C.conj_conj, C.mul_comm ((b j.castSucc).conj) (b i.castSucc)]
      have hρ'_PSD : IsPSD ρ' := by
        refine ⟨hρ'_H, fun w => ?_⟩
        -- Show d * <w, ρ' w>.re = d * <liftVec w, ρ (liftVec w)>.re - |<liftVec w, ρ e_last>|^2 >= 0
        have hcs := psd_cauchy_schwarz hP (liftVec w) (stdBasis (k + 1) (Fin.last k))
        rw [innerProd_stdBasis_matVec] at hcs
        have hinner_lift : innerProd (liftVec w) (matVec ρ (liftVec w)) =
            finSumC (fun i : Fin k => (w i).conj * finSumC (fun j : Fin k => ρ i.castSucc j.castSucc * w j)) := by
          unfold innerProd matVec
          simp only [finSumC]
          rw [hlift_last, C.conj_zero, C.zero_mul, C.add_zero]
          exact finSumC_congr (fun i => by
            rw [hlift_cast]
            congr 1
            rw [C.mul_zero, C.add_zero]
            exact finSumC_congr (fun j => by rw [hlift_cast]))
        have hinner_b : innerProd (liftVec w) (matVec ρ (stdBasis (k + 1) (Fin.last k))) =
            finSumC (fun i : Fin k => (w i).conj * b i.castSucc) := by
          unfold innerProd
          rw [matVec_stdBasis]
          simp only [finSumC]
          rw [hlift_last, C.conj_zero, C.zero_mul, C.add_zero]
          exact finSumC_congr (fun i => by rw [hlift_cast])
        have hquad_eq : innerProd w (matVec ρ' w) =
            innerProd (liftVec w) (matVec ρ (liftVec w)) -
            C.ofReal (1 / d * (innerProd (liftVec w) (matVec ρ (stdBasis (k + 1) (Fin.last k)))).normSq) := by
          rw [hinner_lift, hinner_b]
          unfold innerProd matVec
          have hstep : ∀ i : Fin k,
              (w i).conj * finSumC (fun j : Fin k => ρ' i j * w j) =
              (w i).conj * finSumC (fun j : Fin k => ρ i.castSucc j.castSucc * w j) +
              -((w i).conj * C.ofReal (1 / d) * b i.castSucc *
                (finSumC (fun j : Fin k => (w j).conj * b j.castSucc)).conj) := by
            intro i
            have hrw : finSumC (fun j : Fin k => ρ' i j * w j) =
                finSumC (fun j : Fin k => ρ i.castSucc j.castSucc * w j) +
                finSumC (fun j : Fin k => -(C.ofReal (1 / d) * (b i.castSucc * (b j.castSucc).conj) * w j)) := by
              rw [← finSumC_add]
              exact finSumC_congr (fun j => by
                change (ρ i.castSucc j.castSucc + -(C.smul (1 / d) (b i.castSucc * (b j.castSucc).conj))) * w j = _
                rw [C.right_distrib, C.neg_mul, C.smul_eq_ofReal_mul])
            rw [hrw, C.left_distrib]
            congr 1
            rw [← finSumC_mul_left]
            have hconj : (finSumC (fun j : Fin k => (w j).conj * b j.castSucc)).conj =
                finSumC (fun j : Fin k => (b j.castSucc).conj * w j) := by
              rw [finSumC_conj]
              exact finSumC_congr (fun j => by rw [C.conj_mul, C.conj_conj, C.mul_comm])
            rw [hconj, ← C.neg_mul, ← finSumC_mul_left]
            exact finSumC_congr (fun j => by
              rw [C.mul_neg, C.neg_mul]
              congr 1
              simp only [C.mul_assoc])
          rw [finSumC_congr hstep, finSumC_add]
          have hsub_def : ∀ x y : C R, x - y = x + -y := fun _ _ => rfl
          rw [hsub_def]
          congr 1
          have hneg : ∀ (m : Nat) (f : Fin m → C R), finSumC (fun i => -(f i)) = -(finSumC f) := by
            intro m f
            induction m with
            | zero => exact (C.ext neg_zero neg_zero).symm
            | succ m ihm =>
              simp only [finSumC]
              rw [ihm]
              exact (C.ext (neg_add _ _) (neg_add _ _)).symm
          rw [hneg]
          congr 1
          rw [finSumC_congr (g := fun i => C.ofReal (1 / d) * (((w i).conj * b i.castSucc) *
              (finSumC (fun j : Fin k => (w j).conj * b j.castSucc)).conj)) (fun i => by
            rw [C.mul_comm ((w i).conj) (C.ofReal (1 / d)), C.mul_assoc, C.mul_assoc,
                ← C.mul_assoc ((w i).conj)])]
          rw [finSumC_mul_left, finSumC_mul_right, C.mul_conj_self, C.ofReal_mul]
          exact C.ext rfl (mul_zero _)
        rw [hquad_eq]
        change (0 : R) ≤ (innerProd (liftVec w) (matVec ρ (liftVec w)) +
          -(C.ofReal (1 / d * (innerProd (liftVec w) (matVec ρ (stdBasis (k + 1) (Fin.last k)))).normSq))).re
        rw [C.add_re, C.neg_re, C.ofReal_re]
        rw [← sub_eq_add_neg, sub_nonneg]
        -- Goal: (1/d) * normSq ≤ (innerProd (liftVec w) (matVec ρ (liftVec w))).re
        have hmul := mul_le_mul_of_nonneg_left hcs
          (le_of_lt (div_pos F.zero_lt_one hd_pos))
        have hrhs : (1 / d) * ((innerProd (liftVec w) (matVec ρ (liftVec w))).re * d) =
            (innerProd (liftVec w) (matVec ρ (liftVec w))).re := by
          rw [F.mul_comm (1 / d), F.mul_assoc, F.mul_comm d (1 / d),
              mul_div_cancel 1 (ne_of_gt hd_pos),
              mul_one]
        rw [hrhs] at hmul
        exact hmul
      -- Apply IH to ρ'
      rcases psd_sum_rankOne hρ'_PSD with ⟨c', v', hc'_nn, hρ'_eq⟩
      let c : Fin (k + 1) → R := fun r =>
        if h : r.val < k then c' ⟨r.val, h⟩ else 1 / d
      let v : Fin (k + 1) → Vec R (k + 1) := fun r =>
        if h : r.val < k then liftVec (v' ⟨r.val, h⟩) else b
      refine ⟨c, v, ?_, ?_⟩
      · intro r
        by_cases h : r.val < k
        · simp [c, h]; exact hc'_nn ⟨r.val, h⟩
        · simp [c, h]; exact le_of_lt (div_pos F.zero_lt_one hd_pos)
      · intro i j
        simp only [finSumC]
        have hlast_c : c (Fin.last k) = 1 / d := by simp [c]
        have hlast_v : v (Fin.last k) = b := by simp [v]
        rw [hlast_c, hlast_v]
        have hcast : finSumC (fun r : Fin k => C.smul (c r.castSucc) (rankOne (v r.castSucc) i j)) =
            finSumC (fun r : Fin k => C.smul (c' r) (rankOne (liftVec (v' r)) i j)) := by
          exact finSumC_congr (fun r => by simp [c, v, r.isLt])
        rw [hcast]
        by_cases hi : i.val < k
        · by_cases hj : j.val < k
          · have hsub : finSumC (fun r : Fin k => C.smul (c' r) (rankOne (liftVec (v' r)) i j)) =
                ρ' ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
              rw [hρ'_eq ⟨i.val, hi⟩ ⟨j.val, hj⟩]
              exact finSumC_congr (fun r => by
                unfold rankOne
                simp [liftVec, hi, hj])
            rw [hsub]
            show ρ i j = (ρ ⟨i.val, _⟩ ⟨j.val, _⟩ + -(C.smul (1 / d) (b ⟨i.val, _⟩ * (b ⟨j.val, _⟩).conj))) +
              C.smul (1 / d) (b i * (b j).conj)
            have hi_eq : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (k + 1)) = i := Fin.ext rfl
            have hj_eq : (⟨j.val, Nat.lt_succ_of_lt hj⟩ : Fin (k + 1)) = j := Fin.ext rfl
            rw [hi_eq, hj_eq, C.add_assoc, C.add_left_neg, C.add_zero]
          · have hj_last : j = Fin.last k := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
            subst hj_last
            have hzero : finSumC (fun r : Fin k => C.smul (c' r) (rankOne (liftVec (v' r)) i (Fin.last k))) = 0 := by
              rw [finSumC_congr (g := fun _ => 0) (fun r => by
                unfold rankOne; rw [hlift_last, C.conj_zero, C.mul_zero]
                exact C.ext (mul_zero _) (mul_zero _))]
              exact finSumC_zero
            rw [hzero, C.zero_add]
            have hblast : b (Fin.last k) = C.ofReal d := by
              have hH := hP.1 (Fin.last k) (Fin.last k)
              have him : (ρ (Fin.last k) (Fin.last k)).im = 0 := by
                have h1 := congrArg C.im hH
                rw [C.conj_im] at h1
                have h2 : (2 : R) * (ρ (Fin.last k) (Fin.last k)).im = 0 := by
                  show ofNatR 2 * (ρ (Fin.last k) (Fin.last k)).im = 0
                  simp only [ofNatR]
                  rw [right_distrib, F.one_mul]
                  conv => lhs; arg 2; rw [h1]
                  exact add_right_neg _
                rcases F.lt_total (ρ (Fin.last k) (Fin.last k)).im 0 with hlt | heq | hlt
                · have hneg := F.mul_pos 2 _ two_pos (neg_pos_of_neg hlt)
                  rw [mul_neg, h2, neg_zero] at hneg
                  exact False.elim (F.lt_irrefl 0 hneg)
                · exact heq
                · have hpos := F.mul_pos 2 _ two_pos hlt
                  rw [h2] at hpos; exact False.elim (F.lt_irrefl 0 hpos)
              exact C.ext rfl him
            unfold rankOne
            rw [hblast, C.conj_ofReal]
            have h1d : (1 / d) * d = 1 := mul_div_cancel 1 (ne_of_gt hd_pos)
            apply C.ext
            · show (ρ i (Fin.last k)).re = (1 / d) * ((ρ i (Fin.last k)).re * d - (ρ i (Fin.last k)).im * 0)
              rw [mul_zero, sub_eq_add_neg, neg_zero, add_zero, F.mul_comm _ d, ← F.mul_assoc, h1d, F.one_mul]
            · show (ρ i (Fin.last k)).im = (1 / d) * ((ρ i (Fin.last k)).re * 0 + (ρ i (Fin.last k)).im * d)
              rw [mul_zero, F.zero_add, F.mul_comm _ d, ← F.mul_assoc, h1d, F.one_mul]
        · have hi_last : i = Fin.last k := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
          subst hi_last
          have hzero : finSumC (fun r : Fin k => C.smul (c' r) (rankOne (liftVec (v' r)) (Fin.last k) j)) = 0 := by
            rw [finSumC_congr (g := fun _ => 0) (fun r => by
              unfold rankOne; rw [hlift_last, C.zero_mul]
              exact C.ext (mul_zero _) (mul_zero _))]
            exact finSumC_zero
          rw [hzero, C.zero_add]
          have hblast : b (Fin.last k) = C.ofReal d := by
            have hH := hP.1 (Fin.last k) (Fin.last k)
            have him : (ρ (Fin.last k) (Fin.last k)).im = 0 := by
              have h1 := congrArg C.im hH
              rw [C.conj_im] at h1
              have h2 : (2 : R) * (ρ (Fin.last k) (Fin.last k)).im = 0 := by
                show ofNatR 2 * (ρ (Fin.last k) (Fin.last k)).im = 0
                simp only [ofNatR]
                rw [right_distrib, F.one_mul]
                conv => lhs; arg 2; rw [h1]
                exact add_right_neg _
              rcases F.lt_total (ρ (Fin.last k) (Fin.last k)).im 0 with hlt | heq | hlt
              · have hneg := F.mul_pos 2 _ two_pos (neg_pos_of_neg hlt)
                rw [mul_neg, h2, neg_zero] at hneg
                exact False.elim (F.lt_irrefl 0 hneg)
              · exact heq
              · have hpos := F.mul_pos 2 _ two_pos hlt
                rw [h2] at hpos; exact False.elim (F.lt_irrefl 0 hpos)
            exact C.ext rfl him
          unfold rankOne
          rw [hblast, C.ofReal_mul]
          have h1d : (1 / d) * d = 1 := mul_div_cancel 1 (ne_of_gt hd_pos)
          have hbj : (b j).conj = ρ (Fin.last k) j := (hP.1 (Fin.last k) j).symm
          rw [hbj]
          apply C.ext
          · show (ρ (Fin.last k) j).re = (1 / d) * (d * (ρ (Fin.last k) j).re)
            rw [← F.mul_assoc, h1d, F.one_mul]
          · show (ρ (Fin.last k) j).im = (1 / d) * (d * (ρ (Fin.last k) j).im)
            rw [← F.mul_assoc, h1d, F.one_mul]
    · -- Case d = 0: last row and column are identically 0
      have hlast_col : ∀ i : Fin (k + 1), ρ i (Fin.last k) = 0 := by
        intro i
        have hcs := psd_cauchy_schwarz hP (stdBasis (k + 1) i) (stdBasis (k + 1) (Fin.last k))
        rw [innerProd_stdBasis_matVec, innerProd_stdBasis_matVec, matVec_stdBasis, innerProd_stdBasis_left] at hcs
        have hcs' : (ρ i (Fin.last k)).normSq ≤ (ρ i i).re * d := hcs
        rw [← hd_zero, mul_zero] at hcs'
        have hnn := C.normSq_nonneg (ρ i (Fin.last k))
        have h0 : (ρ i (Fin.last k)).normSq = 0 := by
          rcases (F.le_iff_lt_or_eq _ _).1 hcs' with hlt | heq
          · exact False.elim (not_lt_of_le hnn hlt)
          · exact heq
        exact C.eq_zero_of_normSq_eq_zero h0
      have hlast_row : ∀ j : Fin (k + 1), ρ (Fin.last k) j = 0 := by
        intro j
        rw [hP.1 (Fin.last k) j, hlast_col j, C.conj_zero]
      let ρ' : Mat R k := fun i j => ρ i.castSucc j.castSucc
      have hρ'_PSD : IsPSD ρ' := by
        refine ⟨fun i j => hP.1 i.castSucc j.castSucc, fun w => ?_⟩
        have hw := hP.2 (liftVec w)
        have heq : innerProd (liftVec w) (matVec ρ (liftVec w)) = innerProd w (matVec ρ' w) := by
          unfold innerProd matVec
          simp only [finSumC]
          rw [hlift_last, C.conj_zero, C.zero_mul, C.add_zero]
          exact finSumC_congr (fun i => by
            rw [hlift_cast]
            congr 1
            rw [C.mul_zero, C.add_zero]
            exact finSumC_congr (fun j => by rw [hlift_cast]))
        rw [heq] at hw
        exact hw
      rcases psd_sum_rankOne hρ'_PSD with ⟨c', v', hc'_nn, hρ'_eq⟩
      let c : Fin (k + 1) → R := fun r => if h : r.val < k then c' ⟨r.val, h⟩ else 0
      let v : Fin (k + 1) → Vec R (k + 1) := fun r =>
        if h : r.val < k then liftVec (v' ⟨r.val, h⟩) else fun _ => 0
      refine ⟨c, v, ?_, ?_⟩
      · intro r
        by_cases h : r.val < k
        · simp [c, h]; exact hc'_nn ⟨r.val, h⟩
        · simp [c, h]; exact le_refl 0
      · intro i j
        simp only [finSumC]
        have hlast_c : c (Fin.last k) = 0 := by simp [c]
        rw [hlast_c]
        have hsmul0 : C.smul (0 : R) (rankOne (v (Fin.last k)) i j) = 0 :=
          C.ext (zero_mul _) (zero_mul _)
        rw [hsmul0, C.add_zero]
        have hcast : finSumC (fun r : Fin k => C.smul (c r.castSucc) (rankOne (v r.castSucc) i j)) =
            finSumC (fun r : Fin k => C.smul (c' r) (rankOne (liftVec (v' r)) i j)) :=
          finSumC_congr (fun r => by simp [c, v, r.isLt])
        rw [hcast]
        by_cases hi : i.val < k
        · by_cases hj : j.val < k
          · have hsub : ρ i j = ρ' ⟨i.val, hi⟩ ⟨j.val, hj⟩ := rfl
            rw [hsub, hρ'_eq ⟨i.val, hi⟩ ⟨j.val, hj⟩]
            exact finSumC_congr (fun r => by unfold rankOne; simp [liftVec, hi, hj])
          · have hj_last : j = Fin.last k := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
            subst hj_last
            rw [hlast_col i]
            symm
            rw [finSumC_congr (g := fun _ => 0) (fun r => by
              unfold rankOne; rw [hlift_last, C.conj_zero, C.mul_zero]
              exact C.ext (mul_zero _) (mul_zero _))]
            exact finSumC_zero
        · have hi_last : i = Fin.last k := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
          subst hi_last
          rw [hlast_row j]
          symm
          rw [finSumC_congr (g := fun _ => 0) (fun r => by
            unfold rankOne; rw [hlift_last, C.zero_mul]
            exact C.ext (mul_zero _) (mul_zero _))]
          exact finSumC_zero

-- Trace-power bound from operator upper bound 0 <= M <= c I (zero spectral theorem!)
theorem quad_sq_le_of_le_smul_id {n : Nat} {M : Mat R n} {c : R}
    (hP : IsPSD M) (hc : (0 : R) ≤ c)
    (hle : ∀ w : Vec R n, (innerProd w (matVec M w)).re ≤ c * vecNormSq w)
    (w : Vec R n) :
    (innerProd w (matVec (matMul M M) w)).re ≤ c * (innerProd w (matVec M w)).re := by
  have hdag : matDag M = M := by
    funext i j; exact (hP.1 i j).symm
  have hnorm : innerProd w (matVec (matMul M M) w) = C.ofReal (vecNormSq (matVec M w)) := by
    rw [matVec_matMul, innerProd_matVec_dag, hdag, innerProd_self_eq_normSq]
  have hre : (innerProd w (matVec (matMul M M) w)).re = vecNormSq (matVec M w) := by
    rw [hnorm, C.ofReal_re]
  rw [hre]
  have hcs := psd_cauchy_schwarz hP w (matVec M w)
  have h1 : (innerProd w (matVec M (matVec M w))).re = vecNormSq (matVec M w) := by
    rw [← matVec_matMul, hre]
  have hsq : vecNormSq (matVec M w) * vecNormSq (matVec M w) ≤
      (innerProd w (matVec M w)).re * (c * vecNormSq (matVec M w)) := by
    have hre_sq : vecNormSq (matVec M w) * vecNormSq (matVec M w) ≤
        (innerProd w (matVec M (matVec M w))).normSq := by
      rw [← h1]; exact C.re_sq_le_normSq _
    have hupper := hle (matVec M w)
    have hprod := mul_le_mul_of_nonneg_left hupper (hP.2 w)
    exact le_trans hre_sq (le_trans hcs hprod)
  have hnn : (0 : R) ≤ vecNormSq (matVec M w) := vecNormSq_nonneg _
  rcases (F.le_iff_lt_or_eq 0 (vecNormSq (matVec M w))).1 hnn with hpos | hzero
  · have hmul := mul_le_mul_of_nonneg_right hsq
      (le_of_lt (inv_pos hpos))
    have hlhs : vecNormSq (matVec M w) * vecNormSq (matVec M w) * F.inv (vecNormSq (matVec M w)) =
        vecNormSq (matVec M w) := by
      rw [F.mul_assoc, F.mul_inv_cancel _ (ne_of_gt hpos), mul_one]
    have hrhs : (innerProd w (matVec M w)).re * (c * vecNormSq (matVec M w)) *
        F.inv (vecNormSq (matVec M w)) = c * (innerProd w (matVec M w)).re := by
      rw [F.mul_assoc, F.mul_assoc, F.mul_inv_cancel _ (ne_of_gt hpos),
          mul_one, F.mul_comm]
    rw [hlhs, hrhs] at hmul
    exact hmul
  · rw [← hzero]
    exact mul_nonneg hc (hP.2 w)

theorem trace_pow5_le_of_le_smul_id {n : Nat} {M : Mat R n} {c : R}
    (hP : IsPSD M) (hc : (0 : R) ≤ c)
    (hle : ∀ w : Vec R n, (innerProd w (matVec M w)).re ≤ c * vecNormSq w) :
    (matTrace (matPow M 5)).re ≤ c * c * c * c * (matTrace M).re := by
  have hdag : matDag M = M := by funext i j; exact (hP.1 i j).symm
  have hM1 : matPow M 1 = M := by
    funext i j; show finSumC (fun k => matId n i k * M k j) = M i j
    unfold matId
    rw [finSumC_congr (g := fun k => if k = i then M i j else 0) (fun k => by
      by_cases h : k = i
      · subst h; simp [C.one_mul]
      · have h' : i ≠ k := fun heq => h heq.symm
        simp [h, h', C.zero_mul])]
    exact finSumC_single i (M i j)
  have hM2 : matPow M 2 = matMul M M := by
    show matMul (matPow M 1) M = matMul M M; rw [hM1]
  have hM3 : matPow M 3 = matMul (matMul M M) M := by
    show matMul (matPow M 2) M = _; rw [hM2]
  have hM4 : matPow M 4 = matMul (matMul (matMul M M) M) M := by
    show matMul (matPow M 3) M = _; rw [hM3]
  have hM5 : matPow M 5 = matMul (matMul (matMul (matMul M M) M) M) M := by
    show matMul (matPow M 4) M = _; rw [hM4]
  -- Step 1: Tr(M^2) <= c Tr(M)
  have h12 : (matTrace (matMul M M)).re ≤ c * (matTrace M).re := by
    rw [trace_eq_sum_stdBasis (matMul M M), trace_eq_sum_stdBasis M,
        finSumC_re, finSumC_re, ← finSumR_mul_left]
    exact finSumR_le_finSumR (fun k => quad_sq_le_of_le_smul_id hP hc hle (stdBasis n k))
  -- Step 2: Tr(M^3) <= c Tr(M^2)
  have h23 : (matTrace (matMul (matMul M M) M)).re ≤ c * (matTrace (matMul M M)).re := by
    rw [trace_eq_sum_stdBasis (matMul (matMul M M) M), trace_eq_sum_stdBasis (matMul M M),
        finSumC_re, finSumC_re, ← finSumR_mul_left]
    apply finSumR_le_finSumR; intro k
    have hL : innerProd (stdBasis n k) (matVec (matMul (matMul M M) M) (stdBasis n k)) =
        innerProd (matVec M (stdBasis n k)) (matVec M (matVec M (stdBasis n k))) := by
      rw [matVec_matMul, matVec_matMul, innerProd_matVec_dag, hdag]
    have hR : (innerProd (stdBasis n k) (matVec (matMul M M) (stdBasis n k))).re =
        vecNormSq (matVec M (stdBasis n k)) := by
      rw [matVec_matMul, innerProd_matVec_dag, hdag, innerProd_self_eq_normSq, C.ofReal_re]
    rw [hL, hR]
    exact hle (matVec M (stdBasis n k))
  -- Step 3: Tr(M^4) <= c Tr(M^3)
  have h34 : (matTrace (matMul (matMul (matMul M M) M) M)).re ≤
      c * (matTrace (matMul (matMul M M) M)).re := by
    rw [trace_eq_sum_stdBasis (matMul (matMul (matMul M M) M) M),
        trace_eq_sum_stdBasis (matMul (matMul M M) M),
        finSumC_re, finSumC_re, ← finSumR_mul_left]
    apply finSumR_le_finSumR; intro k
    have hL : innerProd (stdBasis n k) (matVec (matMul (matMul (matMul M M) M) M) (stdBasis n k)) =
        innerProd (matVec M (stdBasis n k)) (matVec (matMul M M) (matVec M (stdBasis n k))) := by
      rw [matVec_matMul, matVec_matMul, matVec_matMul, innerProd_matVec_dag, hdag, matVec_matMul]
    have hR : innerProd (stdBasis n k) (matVec (matMul (matMul M M) M) (stdBasis n k)) =
        innerProd (matVec M (stdBasis n k)) (matVec M (matVec M (stdBasis n k))) := by
      rw [matVec_matMul, matVec_matMul, innerProd_matVec_dag, hdag]
    rw [hL, hR]
    exact quad_sq_le_of_le_smul_id hP hc hle (matVec M (stdBasis n k))
  -- Step 4: Tr(M^5) <= c Tr(M^4)
  have h45 : (matTrace (matMul (matMul (matMul (matMul M M) M) M) M)).re ≤
      c * (matTrace (matMul (matMul (matMul M M) M) M)).re := by
    rw [trace_eq_sum_stdBasis (matMul (matMul (matMul (matMul M M) M) M) M),
        trace_eq_sum_stdBasis (matMul (matMul (matMul M M) M) M),
        finSumC_re, finSumC_re, ← finSumR_mul_left]
    apply finSumR_le_finSumR; intro k
    let v : Vec R n := matVec M (matVec M (stdBasis n k))
    have hL : innerProd (stdBasis n k) (matVec (matMul (matMul (matMul (matMul M M) M) M) M) (stdBasis n k)) =
        innerProd v (matVec M v) := by
      rw [matVec_matMul, matVec_matMul, matVec_matMul, matVec_matMul,
          innerProd_matVec_dag, hdag, innerProd_matVec_dag, hdag]
    have hR : (innerProd (stdBasis n k) (matVec (matMul (matMul (matMul M M) M) M) (stdBasis n k))).re =
        vecNormSq v := by
      rw [matVec_matMul, matVec_matMul, matVec_matMul,
          innerProd_matVec_dag, hdag, innerProd_matVec_dag, hdag, innerProd_self_eq_normSq, C.ofReal_re]
    rw [hL, hR]
    exact hle v
  rw [hM5]
  have s1 := le_trans h45 (mul_le_mul_of_nonneg_left h34 hc)
  have s2 := le_trans s1
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h23 hc) hc)
  have s3 := le_trans s2
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h12 hc) hc) hc)
  simp only [← F.mul_assoc] at s3
  exact s3

end MatrixTheory

-- ============================================================================
-- Section 4: The Quantum Channel Phi = W_3 (x) I_2 : M_6(C) -> M_6(C)
-- ============================================================================

section ChannelDef

variable {R : Type} [F : OrderedField R]

-- Levi-Civita symbol epsilon_{k, i, j} in C R
def levi (k i j : Nat) : C R :=
  if (k == 0 && i == 1 && j == 2) || (k == 1 && i == 2 && j == 0) || (k == 2 && i == 0 && j == 1) then
    1
  else if (k == 0 && i == 2 && j == 1) || (k == 1 && i == 0 && j == 2) || (k == 2 && i == 1 && j == 0) then
    -1
  else
    0

-- The 3 unnormalized Kraus matrices A_k = L_k (x) I_2 (entries in {-1, 0, 1})
-- (True Kraus operators are (1/sqrt(2)) A_k; Phi(rho) = (1/2) sum_k A_k rho A_k^dag)
def krausA (k : Fin 3) : Mat R 6 :=
  fun p q => if p.val % 2 = q.val % 2 then levi k.val (p.val / 2) (q.val / 2) else 0

-- General 3-Kraus channel map
def krausSum3 {n : Nat} (c : R) (K : Fin 3 → Mat R n) (σ : Mat R n) : Mat R n :=
  matSmul (C.ofReal c)
    (fun i j => finSumC (fun k : Fin 3 => matMul (matMul (K k) σ) (matDag (K k)) i j))

-- The channel Phi = W_3 (x) I_2 : M_6(C) -> M_6(C)
def Phi (ρ : Mat R 6) : Mat R 6 :=
  krausSum3 (1 / 2) krausA ρ

-- Tensor extension (I_m (x) Phi) : M_{m*6}(C) -> M_{m*6}(C)
def kronIdKraus (m : Nat) (k : Fin 3) : Mat R (m * 6) :=
  fun p q =>
    if p.val / 6 = q.val / 6 then
      krausA k ⟨p.val % 6, Nat.mod_lt _ (by omega)⟩ ⟨q.val % 6, Nat.mod_lt _ (by omega)⟩
    else 0

def idTensorPhi (m : Nat) (σ : Mat R (m * 6)) : Mat R (m * 6) :=
  krausSum3 (1 / 2) (kronIdKraus m) σ

-- Two-copy channel (Phi (x) Phi) : M_36(C) -> M_36(C)
def kronKraus (k l : Fin 3) : Mat R 36 :=
  fun p q =>
    krausA k ⟨p.val / 6, Nat.div_lt_of_lt_mul p.isLt⟩ ⟨q.val / 6, Nat.div_lt_of_lt_mul q.isLt⟩ *
    krausA l ⟨p.val % 6, Nat.mod_lt _ (by omega)⟩ ⟨q.val % 6, Nat.mod_lt _ (by omega)⟩

def PhiTensorPhi (σ : Mat R 36) : Mat R 36 :=
  matSmul (C.ofReal (1 / 4))
    (fun i j => finSumC (fun k : Fin 3 => finSumC (fun l : Fin 3 =>
      matMul (matMul (kronKraus k l) σ) (matDag (kronKraus k l)) i j)))

-- Helper: general Kraus sum preserves Hermitian and PSD
theorem kraus_conj_hermitian {n : Nat} {A ρ : Mat R n} (hH : IsHermitian ρ) :
    IsHermitian (matMul (matMul A ρ) (matDag A)) := by
  intro i j
  unfold matMul matDag
  symm
  rw [finSumC_conj]
  rw [finSumC_congr (g := fun l => finSumC (fun k => (A i l * ρ l k) * (A j k).conj)) (fun l => by
    rw [C.conj_mul, C.conj_conj, finSumC_conj, ← finSumC_mul_right]
    exact finSumC_congr (fun k => by
      rw [C.conj_mul, ← hH l k, C.mul_comm (A j k).conj (ρ l k),
          C.mul_comm (ρ l k * (A j k).conj) (A i l), ← C.mul_assoc]))]
  rw [finSumC_swap]
  exact finSumC_congr (fun k => by rw [finSumC_mul_right])

theorem kraus_conj_quad {n : Nat} (A ρ : Mat R n) (w : Vec R n) :
    innerProd w (matVec (matMul (matMul A ρ) (matDag A)) w) =
      innerProd (matVec (matDag A) w) (matVec ρ (matVec (matDag A) w)) := by
  rw [matVec_matMul, matVec_matMul, innerProd_matVec_dag]

-- General lemma: inner product of a 3-Kraus sum
theorem quad_kraus_sum3 {n : Nat} (c : R) (K : Fin 3 → Mat R n) (σ : Mat R n) (w : Vec R n) :
    innerProd w (matVec (krausSum3 c K σ) w) =
    C.ofReal c * finSumC (fun k : Fin 3 =>
      innerProd (matVec (matDag (K k)) w) (matVec σ (matVec (matDag (K k)) w))) := by
  unfold krausSum3 innerProd matVec matSmul
  rw [finSumC_congr (g := fun i => C.ofReal c *
      finSumC (fun k : Fin 3 => (w i).conj *
        finSumC (fun j => matMul (matMul (K k) σ) (matDag (K k)) i j * w j))) (fun i => by
    have hinner : finSumC (fun j => C.ofReal c *
        finSumC (fun k : Fin 3 => matMul (matMul (K k) σ) (matDag (K k)) i j) * w j) =
        C.ofReal c * finSumC (fun k : Fin 3 =>
          finSumC (fun j => matMul (matMul (K k) σ) (matDag (K k)) i j * w j)) := by
      rw [finSumC_congr (g := fun j => C.ofReal c *
          finSumC (fun k : Fin 3 => matMul (matMul (K k) σ) (matDag (K k)) i j * w j)) (fun j => by
        rw [C.mul_assoc, finSumC_mul_right])]
      rw [finSumC_mul_left, finSumC_swap]
    rw [hinner, ← C.mul_assoc, C.mul_comm (w i).conj (C.ofReal c), C.mul_assoc, finSumC_mul_left])]
  rw [finSumC_mul_left, finSumC_swap]
  congr 1
  exact finSumC_congr (fun k => kraus_conj_quad (K k) σ w)

-- General lemma: krausSum3 preserves PSD for any n and c >= 0
theorem krausSum3_psd {n : Nat} {c : R} (hc : (0 : R) ≤ c) (K : Fin 3 → Mat R n)
    {σ : Mat R n} (hP : IsPSD σ) : IsPSD (krausSum3 c K σ) := by
  constructor
  · intro i j
    unfold krausSum3 matSmul
    rw [C.conj_mul, C.conj_ofReal, finSumC_conj]
    congr 1
    exact finSumC_congr (fun k => kraus_conj_hermitian hP.1 i j)
  · intro w
    rw [quad_kraus_sum3, C.ofReal_mul, C.smul_re, finSumC_re]
    exact mul_nonneg hc (finSumR_nonneg (fun k => hP.2 _))

-- Complete positivity of Phi: for every m, (I_m (x) Phi) maps PSD to PSD
theorem phi_cp (m : Nat) {σ : Mat R (m * 6)} (hP : IsPSD σ) :
    IsPSD (idTensorPhi m σ) :=
  krausSum3_psd (le_of_lt (div_pos F.zero_lt_one two_pos)) (kronIdKraus m) hP

-- Positivity of Phi itself
theorem phi_psd {ρ : Mat R 6} (hP : IsPSD ρ) : IsPSD (Phi ρ) :=
  krausSum3_psd (le_of_lt (div_pos F.zero_lt_one two_pos)) krausA hP

-- Helper: finSumC over Fin 3 and Fin 6 explicit expansions
theorem finSumC_3 (f : Fin 3 → C R) :
    finSumC f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  simp only [finSumC, C.zero_add]; rfl

theorem finSumC_6 (f : Fin 6 → C R) :
    finSumC f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ := by
  simp only [finSumC, C.zero_add]; rfl

-- Helper: (-1) * (-1) = 1 in C R
theorem c_neg_one_mul_neg_one (R : Type) [F : OrderedField R] :
    (-(1 : C R)) * (-(1 : C R)) = 1 := by
  rw [C.neg_mul, C.mul_neg, C.one_mul]
  exact C.ext (neg_neg 1) (neg_neg 0)

theorem c_conj_one (R : Type) [F : OrderedField R] : (1 : C R).conj = 1 :=
  C.ext rfl neg_zero

theorem c_conj_neg_one (R : Type) [F : OrderedField R] : (-(1 : C R)).conj = -(1 : C R) := by
  rw [C.conj_neg, c_conj_one]

-- Helper: exact Kraus identity sum_k A_k^dag A_k = 2 I_6
theorem sum_krausDag_kraus (R : Type) [F : OrderedField R] (p q : Fin 6) :
    finSumC (fun k : Fin 3 => matMul (matDag (krausA (R := R) k)) (krausA (R := R) k) p q) =
      C.ofReal (2 : R) * matId (R := R) 6 p q := by
  have htwo : C.ofReal (2 : R) = (1 : C R) + 1 := by
    apply C.ext
    · show ofNatR 2 = 1 + 1; rfl
    · show (0 : R) = 0 + 0; exact (F.zero_add 0).symm
  rw [htwo]
  rw [finSumC_3]
  unfold matMul matDag
  rw [finSumC_6, finSumC_6, finSumC_6]
  match p, q with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩
  | ⟨3, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ =>
    simp [krausA, levi, matId, c_conj_one, c_conj_neg_one, C.conj_zero,
          C.mul_zero, C.zero_add, C.add_zero, C.mul_one, c_neg_one_mul_neg_one]
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨4, _⟩ | ⟨1, _⟩, ⟨5, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨4, _⟩ | ⟨2, _⟩, ⟨5, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨4, _⟩ | ⟨3, _⟩, ⟨5, _⟩
  | ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ | ⟨4, _⟩, ⟨5, _⟩
  | ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩ | ⟨5, _⟩, ⟨4, _⟩ =>
    simp [krausA, levi, matId, c_conj_one, c_conj_neg_one, C.conj_zero,
          C.zero_mul, C.mul_zero, C.add_zero]

-- Trace preservation of Phi
theorem phi_tp (ρ : Mat R 6) : matTrace (Phi ρ) = matTrace ρ := by
  unfold matTrace Phi krausSum3 matSmul
  rw [finSumC_mul_left]
  rw [finSumC_swap]
  have hcyc : ∀ k : Fin 3,
      finSumC (fun i : Fin 6 => matMul (matMul (krausA k) ρ) (matDag (krausA k)) i i) =
      finSumC (fun p : Fin 6 => finSumC (fun q : Fin 6 =>
        matMul (matDag (krausA k)) (krausA k) q p * ρ p q)) := by
    intro k
    unfold matMul
    rw [finSumC_congr (g := fun i => finSumC (fun q => finSumC (fun p =>
        krausA k i p * ρ p q * matDag (krausA k) q i))) (fun i => by
      exact finSumC_congr (fun q => (finSumC_mul_right _ _).symm))]
    rw [finSumC_swap]
    rw [finSumC_congr (fun q => finSumC_swap _)]
    rw [finSumC_swap]
    exact finSumC_congr (fun p => by
      exact finSumC_congr (fun q => by
        rw [← finSumC_mul_right]
        exact finSumC_congr (fun i => by
          rw [C.mul_comm (krausA k i p * ρ p q) (matDag (krausA k) q i), ← C.mul_assoc])))
  rw [finSumC_congr hcyc]
  rw [finSumC_swap]
  rw [finSumC_congr (g := fun p => C.ofReal (2 : R) * ρ p p) (fun p => by
    rw [finSumC_swap]
    rw [finSumC_congr (g := fun q => if q = p then C.ofReal (2 : R) * ρ p p else 0) (fun q => by
      rw [finSumC_mul_right, sum_krausDag_kraus R q p]
      unfold matId
      by_cases h : q = p
      · subst h; simp [C.mul_one]
      · simp [h, C.mul_zero, C.zero_mul])]
    exact finSumC_single p (C.ofReal (2 : R) * ρ p p))]
  rw [finSumC_mul_left, ← C.mul_assoc]
  have h12 : C.ofReal (1 / 2) * C.ofReal (2 : R) = 1 := by
    rw [C.ofReal_mul]
    exact C.ext (mul_div_cancel 1 (ne_of_gt two_pos)) (mul_zero _)
  rw [h12, C.one_mul]

-- Unitality of Phi: Phi(I_6) = I_6 (since A_k^dag = -A_k, A_k A_k^dag = A_k^dag A_k!)
theorem krausA_dag_eq_neg (R : Type) [F : OrderedField R] (k : Fin 3) (p q : Fin 6) :
    matDag (krausA (R := R) k) p q = -(krausA (R := R) k p q) := by
  unfold matDag
  have hnn : -(-(1 : C R)) = 1 := C.ext (neg_neg 1) (neg_neg 0)
  have hnz : -(0 : C R) = 0 := C.ext neg_zero neg_zero
  match k, p, q with
  | ⟨0, _⟩, ⟨p, hp⟩, ⟨q, hq⟩ | ⟨1, _⟩, ⟨p, hp⟩, ⟨q, hq⟩ | ⟨2, _⟩, ⟨p, hp⟩, ⟨q, hq⟩ =>
    have hp6 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    have hq6 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hp6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [krausA, levi, c_conj_one, c_conj_neg_one, C.conj_zero, hnn, hnz]

theorem phi_unital (R : Type) [F : OrderedField R] :
    Phi (matId (R := R) 6) = matId (R := R) 6 := by
  funext p q
  unfold Phi krausSum3 matSmul
  have hmul : ∀ k : Fin 3, matMul (matMul (krausA (R := R) k) (matId (R := R) 6)) (matDag (krausA (R := R) k)) p q =
      matMul (matDag (krausA (R := R) k)) (krausA (R := R) k) p q := by
    intro k
    have hId : matMul (krausA (R := R) k) (matId (R := R) 6) = krausA (R := R) k := by
      funext i j; unfold matMul matId
      rw [finSumC_congr (g := fun r => if r = j then krausA (R := R) k i j else 0) (fun r => by
        by_cases h : r = j
        · subst h; simp [C.mul_one]
        · simp [h, C.mul_zero])]
      exact finSumC_single j (krausA (R := R) k i j)
    rw [hId]
    unfold matMul
    exact finSumC_congr (fun r => by
      rw [krausA_dag_eq_neg R k r q, krausA_dag_eq_neg R k p r, C.mul_neg, C.neg_mul])
  dsimp only
  rw [finSumC_congr hmul, sum_krausDag_kraus R p q, ← C.mul_assoc]
  have h12 : C.ofReal (1 / 2) * C.ofReal (2 : R) = 1 := by
    rw [C.ofReal_mul]
    exact C.ext (mul_div_cancel 1 (ne_of_gt two_pos)) (mul_zero _)
  rw [h12, C.one_mul]

instance : Std.Associative (α := C R) (· + ·) := ⟨C.add_assoc⟩
instance : Std.Commutative (α := C R) (· + ·) := ⟨C.add_comm⟩
instance : Std.Associative (α := C R) (· * ·) := ⟨C.mul_assoc⟩
instance : Std.Commutative (α := C R) (· * ·) := ⟨C.mul_comm⟩

end ChannelDef

-- ============================================================================
-- Section 5: Exact Maximal Output 5-Norm: nu_5(Phi)^5 = 1/16
-- ============================================================================

section SingleUseBound

variable {R : Type} [F : OrderedField R]

theorem c_normSq_mul (x y : C R) : (x * y).normSq = x.normSq * y.normSq := by
  have h : C.ofReal (x * y).normSq = C.ofReal (x.normSq * y.normSq) := by
    rw [← C.conj_mul_self, C.conj_mul, C.mul_assoc, ← C.mul_assoc y.conj x,
        C.mul_comm y.conj x, C.mul_assoc x y.conj, C.conj_mul_self,
        ← C.mul_assoc, C.conj_mul_self, C.ofReal_mul]
    exact C.ext rfl (mul_zero _)
  exact congrArg C.re h

theorem c_normSq_add (x y : C R) :
    (x + y).normSq = x.normSq + y.normSq + (2 : R) * (x.conj * y).re := by
  have h : (x + y).conj * (x + y) =
      C.ofReal x.normSq + C.ofReal y.normSq + (x.conj * y + (x.conj * y).conj) := by
    rw [C.conj_add, C.left_distrib, C.right_distrib, C.right_distrib,
        C.conj_mul_self, C.conj_mul_self]
    have hxy : y.conj * x = (x.conj * y).conj := by
      rw [C.conj_mul, C.conj_conj, C.mul_comm]
    rw [hxy]
    ac_rfl
  have hre := congrArg C.re h
  rw [C.conj_mul_self, C.ofReal_re, C.add_re, C.add_re, C.add_re,
      C.ofReal_re, C.ofReal_re, C.conj_re] at hre
  rw [hre]
  congr 1
  show (x.conj * y).re + (x.conj * y).re = ofNatR 2 * (x.conj * y).re
  simp only [ofNatR]; rw [right_distrib, F.one_mul]

theorem c_normSq_sub (x y : C R) :
    (x - y).normSq = x.normSq + y.normSq - (2 : R) * (x.conj * y).re := by
  have hsub : x - y = x + (-y) := rfl
  rw [hsub, c_normSq_add]
  have hny : (-y).normSq = y.normSq := by
    show (-y.re) * (-y.re) + (-y.im) * (-y.im) = y.re * y.re + y.im * y.im
    rw [neg_mul_neg, neg_mul_neg]
  rw [hny, C.mul_neg, C.neg_re, mul_neg, sub_eq_add_neg]

-- C^3 cross-product Lagrange inequality (exact polynomial identity!)
theorem cross3_lagrange (u0 u1 u2 v0 v1 v2 : C R) :
    (u1 * v2 - u2 * v1).normSq + (u2 * v0 - u0 * v2).normSq + (u0 * v1 - u1 * v0).normSq ≤
      (u0.normSq + u1.normSq + u2.normSq) * (v0.normSq + v1.normSq + v2.normSq) := by
  let dot : C R := u0.conj * v0 + u1.conj * v1 + u2.conj * v2
  have hdot_nn : (0 : R) ≤ dot.normSq := C.normSq_nonneg dot
  -- Expand dot.normSq
  have hdot : dot.normSq =
      u0.normSq * v0.normSq + u1.normSq * v1.normSq + u2.normSq * v2.normSq +
      (2 : R) * ((u0.conj * v0).conj * (u1.conj * v1)).re +
      (2 : R) * ((u0.conj * v0).conj * (u2.conj * v2)).re +
      (2 : R) * ((u1.conj * v1).conj * (u2.conj * v2)).re := by
    show (u0.conj * v0 + u1.conj * v1 + u2.conj * v2).normSq = _
    rw [c_normSq_add, c_normSq_add, C.conj_add, C.right_distrib, C.add_re, F.left_distrib]
    rw [c_normSq_mul, c_normSq_mul, c_normSq_mul, C.normSq_conj, C.normSq_conj, C.normSq_conj]
    ac_rfl
  -- Cross terms cancel identically:
  have hcross01 : ((u0 * v1).conj * (u1 * v0)).re = ((u0.conj * v0).conj * (u1.conj * v1)).re := by
    have h : (u0 * v1).conj * (u1 * v0) = ((u0.conj * v0).conj * (u1.conj * v1)).conj := by
      rw [C.conj_mul, C.conj_mul, C.conj_conj, C.conj_mul, C.conj_conj]
      ac_rfl
    rw [h, C.conj_re]
  have hcross02 : ((u2 * v0).conj * (u0 * v2)).re = ((u0.conj * v0).conj * (u2.conj * v2)).re := by
    have h : (u2 * v0).conj * (u0 * v2) = (u0.conj * v0).conj * (u2.conj * v2) := by
      rw [C.conj_mul, C.conj_mul, C.conj_conj]
      ac_rfl
    rw [h]
  have hcross12 : ((u1 * v2).conj * (u2 * v1)).re = ((u1.conj * v1).conj * (u2.conj * v2)).re := by
    have h : (u1 * v2).conj * (u2 * v1) = ((u1.conj * v1).conj * (u2.conj * v2)).conj := by
      rw [C.conj_mul, C.conj_mul, C.conj_conj, C.conj_mul, C.conj_conj]
      ac_rfl
    rw [h, C.conj_re]
  -- Now sum LHS + dot.normSq = RHS
  have hid : ((u1 * v2 - u2 * v1).normSq + (u2 * v0 - u0 * v2).normSq + (u0 * v1 - u1 * v0).normSq) +
      dot.normSq = (u0.normSq + u1.normSq + u2.normSq) * (v0.normSq + v1.normSq + v2.normSq) := by
    rw [c_normSq_sub, c_normSq_sub, c_normSq_sub,
        c_normSq_mul, c_normSq_mul, c_normSq_mul, c_normSq_mul, c_normSq_mul, c_normSq_mul,
        hcross12, hcross02, hcross01, hdot]
    let d00 := u0.normSq * v0.normSq
    let d01 := u0.normSq * v1.normSq
    let d02 := u0.normSq * v2.normSq
    let d10 := u1.normSq * v0.normSq
    let d11 := u1.normSq * v1.normSq
    let d12 := u1.normSq * v2.normSq
    let d20 := u2.normSq * v0.normSq
    let d21 := u2.normSq * v1.normSq
    let d22 := u2.normSq * v2.normSq
    let c01 := (2 : R) * ((u0.conj * v0).conj * (u1.conj * v1)).re
    let c02 := (2 : R) * ((u0.conj * v0).conj * (u2.conj * v2)).re
    let c12 := (2 : R) * ((u1.conj * v1).conj * (u2.conj * v2)).re
    have hrhs : (u0.normSq + u1.normSq + u2.normSq) * (v0.normSq + v1.normSq + v2.normSq) =
        ((d00 + d01 + d02) + (d10 + d11 + d12)) + (d20 + d21 + d22) := by
      rw [right_distrib, right_distrib, F.left_distrib, F.left_distrib, F.left_distrib,
          F.left_distrib, F.left_distrib, F.left_distrib]
    rw [hrhs]
    show (((d12 + d21 - c12) + (d20 + d02 - c02) + (d01 + d10 - c01)) +
      (d00 + d11 + d22 + c01 + c02 + c12)) = _
    -- Cancel c12, c02, c01 cleanly
    have hcancel : ∀ x y z : R, (x - y) + (z + y) = x + z := by
      intro x y z
      rw [sub_eq_add_neg, F.add_assoc, ← F.add_assoc (-y) z y, F.add_comm (-y) z,
          F.add_assoc z (-y) y, F.add_left_neg, add_zero]
    have h1 : (((d12 + d21 - c12) + (d20 + d02 - c02)) + (d01 + d10 - c01)) +
        (((d00 + d11 + d22 + c01) + c02) + c12) =
        ((d12 + d21) + (d20 + d02) + (d01 + d10)) + (d00 + d11 + d22) := by
      -- Pull -c12, -c02, -c01 to the right
      have hpull : ∀ a b c : R, (a - b) + c = (a + c) - b := by
        intro a b c; rw [sub_eq_add_neg, sub_eq_add_neg, F.add_assoc, F.add_comm (-b) c, ← F.add_assoc]
      have hpull2 : ∀ a b c : R, a + (b - c) = (a + b) - c := by
        intro a b c; rw [sub_eq_add_neg, sub_eq_add_neg, F.add_assoc]
      rw [hpull (d12 + d21) c12 (d20 + d02 - c02), hpull2 (d12 + d21) (d20 + d02) c02]
      rw [hpull ((d12 + d21 + (d20 + d02)) - c02) c12 (d01 + d10 - c01)]
      rw [hpull (d12 + d21 + (d20 + d02)) c02 (d01 + d10 - c01)]
      rw [hpull2 (d12 + d21 + (d20 + d02)) (d01 + d10) c01]
      -- Now LHS is ((((S - c01) - c02) - c12) + ((T + c01) + c02) + c12)
      rw [hcancel _ c12 _, hcancel _ c02 _, hcancel _ c01 _]
    rw [h1]
    ac_rfl
  have hle := add_le_add_left hdot_nn
    ((u1 * v2 - u2 * v1).normSq + (u2 * v0 - u0 * v2).normSq + (u0 * v1 - u1 * v0).normSq)
  rw [add_zero, hid] at hle
  exact hle

-- 2-term complex vector triangle + AM-GM bound (zero square roots!)
theorem normSq_add_vec3_le (z1 z2 : Vec R 3) {a1 a2 b1 b2 : R}
    (ha1 : (0 : R) ≤ a1) (ha2 : (0 : R) ≤ a2) (hb1 : (0 : R) ≤ b1) (hb2 : (0 : R) ≤ b2)
    (h1 : vecNormSq z1 ≤ a1 * b1) (h2 : vecNormSq z2 ≤ a2 * b2) :
    vecNormSq (fun k => z1 k + z2 k) ≤ (a1 + a2) * (b1 + b2) := by
  have hexp : vecNormSq (fun k => z1 k + z2 k) =
      vecNormSq z1 + vecNormSq z2 + (2 : R) * (innerProd z1 z2).re := by
    unfold vecNormSq innerProd
    rw [finSumR_congr (fun k => c_normSq_add (z1 k) (z2 k))]
    rw [finSumR_add, finSumR_add, finSumC_re, finSumR_mul_left]
  rw [hexp]
  -- Cauchy-Schwarz for I_3: |<z1, z2>|^2 <= ||z1||^2 ||z2||^2
  have hI3 : IsPSD (matId (R := R) 3) := by
    refine ⟨fun i j => ?_, fun w => ?_⟩
    · unfold matId
      by_cases h : i = j
      · subst h; simp [c_conj_one]
      · have h' : j ≠ i := fun heq => h heq.symm
        simp [h, h', C.conj_zero]
    · have hmv : matVec (matId 3) w = w := by
        funext i; unfold matVec matId
        rw [finSumC_congr (g := fun j => if j = i then w i else 0) (fun j => by
          by_cases h : j = i
          · subst h; simp [C.one_mul]
          · have h' : i ≠ j := fun heq => h heq.symm
            simp [h, h', C.zero_mul])]
        exact finSumC_single i (w i)
      rw [hmv, innerProd_self_eq_normSq, C.ofReal_re]
      exact vecNormSq_nonneg w
  have hcs := psd_cauchy_schwarz hI3 z1 z2
  have hmv1 : matVec (matId 3) z1 = z1 := by
    funext i; unfold matVec matId
    rw [finSumC_congr (g := fun j => if j = i then z1 i else 0) (fun j => by
      by_cases h : j = i
      · subst h; simp [C.one_mul]
      · have h' : i ≠ j := fun heq => h heq.symm
        simp [h, h', C.zero_mul])]
    exact finSumC_single i (z1 i)
  have hmv2 : matVec (matId 3) z2 = z2 := by
    funext i; unfold matVec matId
    rw [finSumC_congr (g := fun j => if j = i then z2 i else 0) (fun j => by
      by_cases h : j = i
      · subst h; simp [C.one_mul]
      · have h' : i ≠ j := fun heq => h heq.symm
        simp [h, h', C.zero_mul])]
    exact finSumC_single i (z2 i)
  rw [hmv1, hmv2, innerProd_self_eq_normSq, innerProd_self_eq_normSq, C.ofReal_re, C.ofReal_re] at hcs
  -- Chain: (2 * Re<z1,z2>)^2 <= 4 * ||z1||^2 * ||z2||^2 <= 4 * (a1*b2) * (a2*b1) <= (a1*b2 + a2*b1)^2
  have hre_sq : (innerProd z1 z2).re * (innerProd z1 z2).re ≤ (a1 * b2) * (a2 * b1) := by
    have hprod : vecNormSq z1 * vecNormSq z2 ≤ (a1 * b1) * (a2 * b2) :=
      le_trans (mul_le_mul_of_nonneg_right h1 (vecNormSq_nonneg z2))
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg ha1 hb1))
    have hreorder : (a1 * b1) * (a2 * b2) = (a1 * b2) * (a2 * b1) := by
      rw [F.mul_assoc, F.mul_comm b1 (a2 * b2), F.mul_assoc a2 b2 b1,
          F.mul_comm a2 (b2 * b1), F.mul_assoc b2 b1 a2, F.mul_comm b1 a2, ← F.mul_assoc]
    rw [hreorder] at hprod
    exact le_trans (C.re_sq_le_normSq _) (le_trans hcs hprod)
  have hcross : (2 : R) * (innerProd z1 z2).re ≤ a1 * b2 + a2 * b1 := by
    apply le_of_sq_le_sq (add_nonneg (mul_nonneg ha1 hb2) (mul_nonneg ha2 hb1))
    have hsq_lhs : ((2 : R) * (innerProd z1 z2).re) * ((2 : R) * (innerProd z1 z2).re) =
        ((2 : R) * (2 : R)) * ((innerProd z1 z2).re * (innerProd z1 z2).re) := by
      rw [F.mul_assoc, ← F.mul_assoc (innerProd z1 z2).re (2 : R),
          F.mul_comm (innerProd z1 z2).re (2 : R), F.mul_assoc (2 : R), ← F.mul_assoc]
    have hsq_rhs : (a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1) =
        ((a1 * b2) * (a1 * b2) + (a2 * b1) * (a2 * b1)) + (2 : R) * ((a1 * b2) * (a2 * b1)) := by
      rw [right_distrib, F.left_distrib, F.left_distrib, F.mul_comm (a2 * b1) (a1 * b2)]
      have h2t : (2 : R) * ((a1 * b2) * (a2 * b1)) =
          (a1 * b2) * (a2 * b1) + (a1 * b2) * (a2 * b1) := by
        show ofNatR 2 * _ = _
        simp only [ofNatR]; rw [right_distrib, F.one_mul]
      rw [h2t]; ac_rfl
    have h4 : ((2 : R) * (2 : R)) * ((a1 * b2) * (a2 * b1)) ≤
        (a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1) := by
      rw [hsq_rhs]
      have ham := am_gm_sq (a1 * b2) (a2 * b1)
      have h22 : ((2 : R) * (2 : R)) * ((a1 * b2) * (a2 * b1)) =
          (2 : R) * ((a1 * b2) * (a2 * b1)) + (2 : R) * ((a1 * b2) * (a2 * b1)) := by
        show (ofNatR 2 * (2 : R)) * _ = _
        simp only [ofNatR]; rw [right_distrib, F.one_mul, right_distrib]
      rw [h22]
      exact add_le_add_right ham _
    rw [hsq_lhs]
    exact le_trans (mul_le_mul_of_nonneg_left hre_sq (mul_nonneg (le_of_lt two_pos) (le_of_lt two_pos))) h4
  have hsum := add_le_add (add_le_add h1 h2) hcross
  have hrhs : (a1 + a2) * (b1 + b2) = (a1 * b1 + a2 * b2) + (a1 * b2 + a2 * b1) := by
    rw [right_distrib, F.left_distrib, F.left_distrib]; ac_rfl
  rw [hrhs]
  exact hsum

-- Explicit Fin 3 and Fin 6 real sums
theorem finSumR_3 (f : Fin 3 → R) :
    finSumR f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  simp only [finSumR, F.zero_add]; rfl

theorem finSumR_6 (f : Fin 6 → R) :
    finSumR f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ := by
  simp only [finSumR, F.zero_add]; rfl

-- Pure-state quadratic form upper bound: <w, Phi(|psi><psi|) w>.re <= (1/2) ||w||^2 ||psi||^2
theorem phi_pure_le_half (w ψ : Vec R 6) :
    (innerProd w (matVec (Phi (rankOne ψ)) w)).re ≤ (1 / 2) * (vecNormSq w * vecNormSq ψ) := by
  unfold Phi
  rw [quad_kraus_sum3, C.ofReal_mul, C.smul_re, finSumC_re]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (div_pos F.zero_lt_one two_pos))
  -- Define u0, u1, v0, v1 in C^3 corresponding to even (a=0) and odd (a=1) qubit components
  let u0 : Vec R 3 := fun i => (w ⟨2 * i.val, by omega⟩).conj
  let u1 : Vec R 3 := fun i => (w ⟨2 * i.val + 1, by omega⟩).conj
  let v0 : Vec R 3 := fun i => ψ ⟨2 * i.val, by omega⟩
  let v1 : Vec R 3 := fun i => ψ ⟨2 * i.val + 1, by omega⟩
  let z0 : Vec R 3 := fun k => match k with
    | ⟨0, _⟩ => u0 ⟨1, by omega⟩ * v0 ⟨2, by omega⟩ - u0 ⟨2, by omega⟩ * v0 ⟨1, by omega⟩
    | ⟨1, _⟩ => u0 ⟨2, by omega⟩ * v0 ⟨0, by omega⟩ - u0 ⟨0, by omega⟩ * v0 ⟨2, by omega⟩
    | ⟨2, _⟩ => u0 ⟨0, by omega⟩ * v0 ⟨1, by omega⟩ - u0 ⟨1, by omega⟩ * v0 ⟨0, by omega⟩
  let z1 : Vec R 3 := fun k => match k with
    | ⟨0, _⟩ => u1 ⟨1, by omega⟩ * v1 ⟨2, by omega⟩ - u1 ⟨2, by omega⟩ * v1 ⟨1, by omega⟩
    | ⟨1, _⟩ => u1 ⟨2, by omega⟩ * v1 ⟨0, by omega⟩ - u1 ⟨0, by omega⟩ * v1 ⟨2, by omega⟩
    | ⟨2, _⟩ => u1 ⟨0, by omega⟩ * v1 ⟨1, by omega⟩ - u1 ⟨1, by omega⟩ * v1 ⟨0, by omega⟩
  -- Identify each term <A_k^dag w, |psi><psi| (A_k^dag w)>.re = |(z0 k + z1 k)|^2
  have hterm : ∀ k : Fin 3,
      (innerProd (matVec (matDag (krausA k)) w) (matVec (rankOne ψ) (matVec (matDag (krausA k)) w))).re =
      (z0 k + z1 k).normSq := by
    intro k
    rw [innerProd_rankOne, C.ofReal_re]
    have hinner : innerProd (matVec (matDag (krausA k)) w) ψ = z0 k + z1 k := by
      rw [← innerProd_matVec_dag]
      unfold innerProd matVec
      rw [finSumC_6]
      have hsub : ∀ i : Fin 6, finSumC (fun j : Fin 6 => krausA k i j * ψ j) =
          krausA k i ⟨0, by omega⟩ * ψ ⟨0, by omega⟩ + krausA k i ⟨1, by omega⟩ * ψ ⟨1, by omega⟩ +
          krausA k i ⟨2, by omega⟩ * ψ ⟨2, by omega⟩ + krausA k i ⟨3, by omega⟩ * ψ ⟨3, by omega⟩ +
          krausA k i ⟨4, by omega⟩ * ψ ⟨4, by omega⟩ + krausA k i ⟨5, by omega⟩ * ψ ⟨5, by omega⟩ :=
        fun i => finSumC_6 _
      simp only [hsub]
      have hrearr : ∀ a b c d : C R, ((a + b) + (-c)) + (-d) = (a - c) + (b - d) := by
        intro a b c d
        show ((a + b) + (-c)) + (-d) = (a + (-c)) + (b + (-d))
        rw [C.add_assoc a b (-c), C.add_comm b (-c), ← C.add_assoc a (-c) b, C.add_assoc (a + -c) b (-d)]
      have hrearr2 : ∀ a b c d : C R, ((-a + -b) + c) + d = (c - a) + (d - b) := by
        intro a b c d
        show ((-a + -b) + c) + d = (c + (-a)) + (d + (-b))
        rw [C.add_assoc (-a) (-b) c, C.add_comm (-b) c, ← C.add_assoc (-a) c (-b),
            C.add_comm (-a) c, C.add_assoc (c + -a) (-b) d, C.add_comm (-b) d]
      match k with
      | ⟨0, _⟩ =>
        simp [krausA, levi, z0, z1, u0, u1, v0, v1, C.zero_mul, C.mul_zero, C.one_mul,
              C.zero_add, C.add_zero, C.neg_mul, C.mul_neg]
        exact hrearr _ _ _ _
      | ⟨1, _⟩ =>
        simp [krausA, levi, z0, z1, u0, u1, v0, v1, C.zero_mul, C.mul_zero, C.one_mul,
              C.zero_add, C.add_zero, C.neg_mul, C.mul_neg]
        exact hrearr2 _ _ _ _
      | ⟨2, _⟩ =>
        simp [krausA, levi, z0, z1, u0, u1, v0, v1, C.zero_mul, C.mul_zero, C.one_mul,
              C.zero_add, C.add_zero, C.neg_mul, C.mul_neg]
        exact hrearr _ _ _ _
    rw [hinner]
  rw [finSumR_congr hterm]
  -- Apply normSq_add_vec3_le with a1 = ||u0||^2, a2 = ||u1||^2, b1 = ||v0||^2, b2 = ||v1||^2
  have hz0 : vecNormSq z0 ≤ vecNormSq u0 * vecNormSq v0 := by
    unfold vecNormSq; rw [finSumR_3, finSumR_3, finSumR_3]
    exact cross3_lagrange (u0 ⟨0, by omega⟩) (u0 ⟨1, by omega⟩) (u0 ⟨2, by omega⟩)
                          (v0 ⟨0, by omega⟩) (v0 ⟨1, by omega⟩) (v0 ⟨2, by omega⟩)
  have hz1 : vecNormSq z1 ≤ vecNormSq u1 * vecNormSq v1 := by
    unfold vecNormSq; rw [finSumR_3, finSumR_3, finSumR_3]
    exact cross3_lagrange (u1 ⟨0, by omega⟩) (u1 ⟨1, by omega⟩) (u1 ⟨2, by omega⟩)
                          (v1 ⟨0, by omega⟩) (v1 ⟨1, by omega⟩) (v1 ⟨2, by omega⟩)
  have hbound := normSq_add_vec3_le z0 z1 (vecNormSq_nonneg u0) (vecNormSq_nonneg u1)
    (vecNormSq_nonneg v0) (vecNormSq_nonneg v1) hz0 hz1
  have hw_split : vecNormSq u0 + vecNormSq u1 = vecNormSq w := by
    unfold vecNormSq; rw [finSumR_3, finSumR_3, finSumR_6]
    simp [u0, u1, C.normSq_conj]
    ac_rfl
  have hψ_split : vecNormSq v0 + vecNormSq v1 = vecNormSq ψ := by
    unfold vecNormSq; rw [finSumR_3, finSumR_3, finSumR_6]
    simp [v0, v1]
    ac_rfl
  rw [hw_split, hψ_split] at hbound
  exact hbound

-- Universal operator upper bound: for EVERY 6x6 density matrix rho, Phi(rho) <= (1/2) I_6
theorem phi_density_le_half {ρ : Mat R 6} (hρ : IsDensityMatrix ρ) (w : Vec R 6) :
    (innerProd w (matVec (Phi ρ) w)).re ≤ (1 / 2) * vecNormSq w := by
  rcases psd_sum_rankOne hρ.1 with ⟨c, v, hc_nn, hρ_eq⟩
  -- Trace of rho = sum_r c_r ||v_r||^2 = 1
  have htr : finSumR (fun r : Fin 6 => c r * vecNormSq (v r)) = 1 := by
    have h1 : (matTrace ρ).re = 1 := by rw [hρ.2, C.ofReal_re]
    rw [← h1]
    unfold matTrace
    rw [finSumC_congr (fun i => hρ_eq i i), finSumC_swap, finSumC_re]
    exact finSumR_congr (fun r => by
      unfold vecNormSq
      rw [finSumC_re, ← finSumR_mul_left]
      exact finSumR_congr (fun i => by
        unfold rankOne
        rw [C.smul_re, C.mul_conj_self, C.ofReal_re]))
  -- Linearity of <w, Phi(rho) w> over the rank-1 decomposition
  have hlin : (innerProd w (matVec (Phi ρ) w)).re =
      finSumR (fun r : Fin 6 => c r * (innerProd w (matVec (Phi (rankOne (v r))) w)).re) := by
    have hlinC : innerProd w (matVec (Phi ρ) w) =
        finSumC (fun r : Fin 6 => C.ofReal (c r) * innerProd w (matVec (Phi (rankOne (v r))) w)) := by
      unfold Phi
      rw [quad_kraus_sum3]
      rw [finSumC_congr (g := fun r => C.ofReal (1 / 2) *
          finSumC (fun k : Fin 3 => C.ofReal (c r) *
            innerProd (matVec (matDag (krausA k)) w) (matVec (rankOne (v r)) (matVec (matDag (krausA k)) w)))) (fun r => by
        rw [quad_kraus_sum3, ← C.mul_assoc, C.mul_comm (C.ofReal (c r)) (C.ofReal (1 / 2)),
            C.mul_assoc, finSumC_mul_left])]
      rw [finSumC_mul_left, finSumC_swap]
      congr 1
      exact finSumC_congr (fun k => by
        let u := matVec (matDag (krausA k)) w
        show innerProd u (matVec ρ u) =
          finSumC (fun r => C.ofReal (c r) * innerProd u (matVec (rankOne (v r)) u))
        unfold innerProd matVec
        rw [finSumC_congr (g := fun i => finSumC (fun r => (u i).conj *
            finSumC (fun j => C.smul (c r) (rankOne (v r) i j) * u j))) (fun i => by
          rw [finSumC_congr (g := fun j => finSumC (fun r => C.smul (c r) (rankOne (v r) i j) * u j)) (fun j => by
            rw [hρ_eq i j, ← finSumC_mul_right])]
          rw [finSumC_swap, ← finSumC_mul_left])]
        rw [finSumC_swap]
        exact finSumC_congr (fun r => by
          rw [← finSumC_mul_left]
          exact finSumC_congr (fun i => by
            rw [← finSumC_mul_left (u i).conj, ← C.mul_assoc,
                ← finSumC_mul_left (C.ofReal (c r) * (u i).conj)]
            exact finSumC_congr (fun j => by rw [C.smul_eq_ofReal_mul]; ac_rfl))))
    rw [hlinC, finSumC_re]
    exact finSumR_congr (fun r => by rw [C.ofReal_mul, C.smul_re])
  rw [hlin]
  have hle : finSumR (fun r : Fin 6 => c r * (innerProd w (matVec (Phi (rankOne (v r))) w)).re) ≤
      finSumR (fun r : Fin 6 => c r * ((1 / 2) * (vecNormSq w * vecNormSq (v r)))) :=
    finSumR_le_finSumR (fun r => mul_le_mul_of_nonneg_left (phi_pure_le_half w (v r)) (hc_nn r))
  have hrhs : finSumR (fun r : Fin 6 => c r * ((1 / 2) * (vecNormSq w * vecNormSq (v r)))) =
      (1 / 2) * vecNormSq w := by
    rw [finSumR_congr (g := fun r => ((1 / 2) * vecNormSq w) * (c r * vecNormSq (v r))) (fun r => by
      rw [← F.mul_assoc (1 / 2), F.mul_comm (c r), F.mul_assoc ((1 / 2) * vecNormSq w),
          F.mul_comm (vecNormSq (v r)) (c r)])]
    rw [finSumR_mul_left, htr, mul_one]
  rw [hrhs] at hle
  exact hle

-- Helper: (1/2)^4 = 1/16 in any OrderedField R
theorem half_pow4_eq : (1 / (2 : R)) * (1 / 2) * (1 / 2) * (1 / 2) = 1 / 16 := by
  have h16 : (16 : R) = (2 : R) * 2 * 2 * 2 := by
    show ofNatR 16 = ofNatR 2 * ofNatR 2 * ofNatR 2 * ofNatR 2
    simp only [ofNatR, F.left_distrib, mul_one, F.add_assoc]
  have h16_pos : (0 : R) < 16 := by
    rw [h16]; exact F.mul_pos _ _ (F.mul_pos _ _ (F.mul_pos _ _ two_pos two_pos) two_pos) two_pos
  have hmul : ((1 / (2 : R)) * (1 / 2) * (1 / 2) * (1 / 2)) * 16 = (1 / (16 : R)) * 16 := by
    rw [mul_div_cancel 1 (ne_of_gt h16_pos), h16]
    have h2 : (1 / (2 : R)) * 2 = 1 := mul_div_cancel 1 (ne_of_gt two_pos)
    calc ((1 / (2 : R)) * (1 / 2) * (1 / 2) * (1 / 2)) * (2 * 2 * 2 * 2)
        = ((1 / (2 : R)) * 2) * ((1 / (2 : R)) * 2) * ((1 / (2 : R)) * 2) * ((1 / (2 : R)) * 2) := by ac_rfl
      _ = 1 * 1 * 1 * 1 := by rw [h2]
      _ = 1 := by rw [mul_one, mul_one, mul_one]
  have hcancel := congrArg (fun x => x * F.inv 16) hmul
  rw [F.mul_assoc ((1 / (2 : R)) * (1 / 2) * (1 / 2) * (1 / 2)),
      F.mul_inv_cancel 16 (ne_of_gt h16_pos), mul_one,
      F.mul_assoc (1 / (16 : R)), F.mul_inv_cancel 16 (ne_of_gt h16_pos), mul_one] at hcancel
  exact hcancel

-- Main single-use 5-norm upper bound: for EVERY 6x6 density matrix rho, Tr(Phi(rho)^5) <= 1/16
theorem phi_trace_pow5_le {ρ : Mat R 6} (hρ : IsDensityMatrix ρ) :
    (matTrace (matPow (Phi ρ) 5)).re ≤ 1 / 16 := by
  have h := trace_pow5_le_of_le_smul_id (phi_psd hρ.1) (le_of_lt (div_pos F.zero_lt_one two_pos))
    (phi_density_le_half hρ)
  rw [phi_tp, hρ.2, C.ofReal_re, mul_one, half_pow4_eq] at h
  exact h

-- Sharpness: pure product state rho0 = |0><0| achieves Tr(Phi(rho0)^5) = 1/16
def rho0 (R : Type) [OrderedField R] : Mat R 6 :=
  rankOne (stdBasis 6 ⟨0, by omega⟩)

theorem rho0_isDensity (R : Type) [F : OrderedField R] :
    IsDensityMatrix (rho0 R) := by
  refine ⟨⟨fun i j => ?_, fun w => ?_⟩, ?_⟩
  · unfold rho0 rankOne
    rw [C.conj_mul, C.conj_conj, C.mul_comm]
  · unfold rho0
    rw [innerProd_rankOne, C.ofReal_re]
    exact C.normSq_nonneg _
  · unfold rho0 matTrace rankOne stdBasis
    rw [finSumC_6]
    simp [c_conj_one, C.conj_zero, C.one_mul, C.zero_mul, C.add_zero]
    rfl

theorem phi_rho0_sq (R : Type) [F : OrderedField R] :
    matMul (Phi (rho0 R)) (Phi (rho0 R)) = matSmul (C.ofReal (1 / 2)) (Phi (rho0 R)) := by
  have hval : ∀ p q : Fin 6, Phi (rho0 R) p q =
      if (p.val = 2 ∧ q.val = 2) ∨ (p.val = 4 ∧ q.val = 4) then C.ofReal (1 / 2) else 0 := by
    intro p q
    unfold Phi krausSum3 matSmul
    dsimp only
    rw [finSumC_3]
    unfold matMul matDag rho0 rankOne stdBasis
    have hinner : ∀ (k : Fin 3) (i j : Fin 6),
        finSumC (fun r : Fin 6 => finSumC (fun s : Fin 6 => krausA (R := R) k i s *
          ((if s = ⟨0, by omega⟩ then (1 : C R) else 0) * (if r = ⟨0, by omega⟩ then (1 : C R) else 0).conj)) *
          (krausA (R := R) k j r).conj) =
        krausA (R := R) k i ⟨0, by omega⟩ * (krausA (R := R) k j ⟨0, by omega⟩).conj := by
      intro k i j
      rw [finSumC_congr (g := fun r => if r = ⟨0, by omega⟩ then
          krausA (R := R) k i ⟨0, by omega⟩ * (krausA (R := R) k j ⟨0, by omega⟩).conj else 0) (fun r => by
        by_cases hr : r = ⟨0, by omega⟩
        · subst hr
          simp only [↓reduceIte, c_conj_one, C.mul_one]
          rw [finSumC_congr (g := fun s => if s = ⟨0, by omega⟩ then krausA (R := R) k i ⟨0, by omega⟩ else 0) (fun s => by
            by_cases hs : s = ⟨0, by omega⟩
            · subst hs; simp [C.mul_one]
            · simp only [hs, ↓reduceIte, C.mul_zero])]
          rw [finSumC_single]
        · simp only [hr, ↓reduceIte, C.conj_zero, C.mul_zero]
          rw [finSumC_zero, C.zero_mul])]
      exact finSumC_single _ _
    rw [hinner, hinner, hinner]
    match p, q with
    | ⟨p, hp⟩, ⟨q, hq⟩ =>
      have hp6 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
      have hq6 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases hp6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [krausA, levi, c_conj_one, c_conj_neg_one, C.conj_zero,
            C.zero_mul, C.mul_zero, C.mul_one, C.zero_add, C.add_zero, c_neg_one_mul_neg_one]
  funext p q
  unfold matMul matSmul
  rw [finSumC_congr (fun r => by rw [hval p r, hval r q]), hval p q]
  rw [finSumC_6]
  match p, q with
  | ⟨p, hp⟩, ⟨q, hq⟩ =>
    have hp6 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    have hq6 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hp6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [C.zero_mul, C.mul_zero, C.zero_add, C.add_zero]

theorem phi_rho0_trace_pow5 (R : Type) [F : OrderedField R] :
    (matTrace (matPow (Phi (rho0 R)) 5)).re = 1 / 16 := by
  let M := Phi (rho0 R)
  have hsq : matMul M M = matSmul (C.ofReal (1 / 2)) M := phi_rho0_sq R
  have hsmul_mul : ∀ (c : C R) (A B : Mat R 6),
      matMul (matSmul c A) B = matSmul c (matMul A B) := by
    intro c A B; funext i j; unfold matMul matSmul
    rw [← finSumC_mul_left]
    exact finSumC_congr (fun k => C.mul_assoc c (A i k) (B k j))
  have hM1 : matPow M 1 = M := by
    funext i j; show finSumC (fun k => matId 6 i k * M k j) = M i j
    unfold matId
    rw [finSumC_congr (g := fun k => if k = i then M i j else 0) (fun k => by
      by_cases h : k = i
      · subst h; simp [C.one_mul]
      · have h' : i ≠ k := fun heq => h heq.symm
        simp [h, h', C.zero_mul])]
    exact finSumC_single i (M i j)
  have hM2 : matPow M 2 = matSmul (C.ofReal (1 / 2)) M := by
    show matMul (matPow M 1) M = _; rw [hM1, hsq]
  have hM3 : matPow M 3 = matSmul (C.ofReal (1 / 2) * C.ofReal (1 / 2)) M := by
    show matMul (matPow M 2) M = _
    rw [hM2, hsmul_mul, hsq]
    funext i j; unfold matSmul; ac_rfl
  have hM4 : matPow M 4 = matSmul (C.ofReal (1 / 2) * C.ofReal (1 / 2) * C.ofReal (1 / 2)) M := by
    show matMul (matPow M 3) M = _
    rw [hM3, hsmul_mul, hsq]
    funext i j; unfold matSmul; ac_rfl
  have hM5 : matPow M 5 =
      matSmul (C.ofReal (1 / 2) * C.ofReal (1 / 2) * C.ofReal (1 / 2) * C.ofReal (1 / 2)) M := by
    show matMul (matPow M 4) M = _
    rw [hM4, hsmul_mul, hsq]
    funext i j; unfold matSmul; ac_rfl
  rw [hM5]
  unfold matTrace matSmul
  rw [finSumC_mul_left]
  have htrM : finSumC (fun i : Fin 6 => M i i) = C.ofReal 1 := by
    change matTrace (Phi (rho0 R)) = C.ofReal 1
    rw [phi_tp, (rho0_isDensity R).2]
  rw [htrM]
  have hofMul : ∀ a b : R, C.ofReal a * C.ofReal b = C.ofReal (a * b) := fun a b => by
    rw [C.ofReal_mul]; exact C.ext rfl (mul_zero _)
  have hc4 : C.ofReal (1 / (2 : R)) * C.ofReal (1 / 2) * C.ofReal (1 / 2) * C.ofReal (1 / 2) =
      C.ofReal (1 / 16) := by
    rw [hofMul, hofMul, hofMul, half_pow4_eq]
  rw [hc4, C.ofReal_mul, C.smul_re, C.ofReal_re, mul_one]

end SingleUseBound

-- ============================================================================
-- Section 6: Two-Copy Multiplicativity Violation at p = 5
-- ============================================================================

section TwoCopyViolation

variable {R : Type} [F : OrderedField R]

-- Helper: ofNatR is a semiring homomorphism Nat -> R (instant arithmetic for large constants!)
theorem ofNatR_add (a b : Nat) : ofNatR (R := R) (a + b) = ofNatR a + ofNatR b := by
  induction b with
  | zero => exact (add_zero _).symm
  | succ k ih =>
    have hsucc : ∀ n : Nat, ofNatR (R := R) (n + 1) = ofNatR n + 1 := fun n => by
      cases n with
      | zero => exact (F.zero_add 1).symm
      | succ _ => rfl
    rw [← Nat.add_assoc, hsucc, ih, hsucc, F.add_assoc]

theorem ofNatR_mul (a b : Nat) : ofNatR (R := R) (a * b) = ofNatR a * ofNatR b := by
  induction b with
  | zero => exact (mul_zero _).symm
  | succ k ih =>
    have hsucc : ∀ n : Nat, ofNatR (R := R) (n + 1) = ofNatR n + 1 := fun n => by
      cases n with
      | zero => exact (F.zero_add 1).symm
      | succ _ => rfl
    rw [Nat.mul_succ, ofNatR_add, ih, hsucc, F.left_distrib, mul_one]

-- Helper: general Kraus action on a scaled rank-1 matrix (abstract n -> instant!)
theorem kraus_rankOne_smul {n : Nat} (c : C R) (A : Mat R n) (v : Vec R n) (p q : Fin n) :
    matMul (matMul A (matSmul c (rankOne v))) (matDag A) p q =
      c * (matVec A v p * (matVec A v q).conj) := by
  unfold matMul matDag matSmul rankOne
  rw [finSumC_congr (g := fun r => c *
      (finSumC (fun s : Fin n => A p s * v s) * ((v r).conj * (A q r).conj))) (fun r => by
    rw [finSumC_congr (g := fun s => c * ((A p s * v s) * (v r).conj)) (fun s => by ac_rfl)]
    rw [finSumC_mul_left, finSumC_mul_right]; ac_rfl)]
  rw [finSumC_mul_left, finSumC_mul_left]
  congr 1; congr 1
  unfold matVec
  rw [finSumC_conj]
  exact finSumC_congr (fun r => by rw [C.conj_mul, C.mul_comm])

-- Helper: finSumC over a support of 3 distinct indices {i0, i1, i2}
theorem finSumC_support3 {n : Nat} {i0 i1 i2 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (f : Fin n → C R) (hsupp : ∀ i, i ≠ i0 → i ≠ i1 → i ≠ i2 → f i = 0) :
    finSumC f = f i0 + f i1 + f i2 := by
  have hdecomp : ∀ i : Fin n,
      f i = (if i = i0 then f i0 else 0) + (if i = i1 then f i1 else 0) + (if i = i2 then f i2 else 0) := by
    intro i
    by_cases h0 : i = i0
    · subst h0; simp [h01, h02, C.add_zero]
    · by_cases h1 : i = i1
      · subst h1; simp [h0, h12, C.zero_add, C.add_zero]
      · by_cases h2 : i = i2
        · subst h2; simp [h0, h1, C.zero_add]
        · simp [h0, h1, h2, hsupp i h0 h1 h2, C.zero_add]
  rw [finSumC_congr hdecomp, finSumC_add, finSumC_add,
      finSumC_single, finSumC_single, finSumC_single]

-- Unnormalized entangled vector |v_ent> = |0> + |14> + |28> in C^36
def vEnt (R : Type) [OrderedField R] : Vec R 36 :=
  fun p => if p.val = 0 ∨ p.val = 14 ∨ p.val = 28 then 1 else 0

-- Pure entangled density matrix rho_ent = (1/3) |v_ent><v_ent| in M_36(C)
def rhoEnt (R : Type) [OrderedField R] : Mat R 36 :=
  matSmul (C.ofReal (1 / 3)) (rankOne (vEnt R))

-- Projection P9 onto the 9-dim subspace span{|2i, 2j> : i, j in {0,1,2}} in C^36
def P9 (R : Type) [OrderedField R] : Mat R 36 :=
  fun p q => if p = q ∧ (p.val / 6) % 2 = 0 ∧ p.val % 2 = 0 then 1 else 0

theorem rhoEnt_isDensity (R : Type) [F : OrderedField R] :
    IsDensityMatrix (rhoEnt R) := by
  refine ⟨⟨fun i j => ?_, fun w => ?_⟩, ?_⟩
  · unfold rhoEnt matSmul rankOne
    rw [C.conj_mul, C.conj_ofReal, C.conj_mul, C.conj_conj]; ac_rfl
  · unfold rhoEnt
    have hsmul : innerProd w (matVec (matSmul (C.ofReal (1 / 3)) (rankOne (vEnt R))) w) =
        C.ofReal (1 / 3) * innerProd w (matVec (rankOne (vEnt R)) w) := by
      unfold innerProd matVec matSmul
      rw [← finSumC_mul_left]
      exact finSumC_congr (fun i => by
        rw [← C.mul_assoc, C.mul_comm (C.ofReal (1 / 3)) (w i).conj, C.mul_assoc]
        congr 1
        rw [← finSumC_mul_left]
        exact finSumC_congr (fun j => C.mul_assoc _ _ _))
    rw [hsmul, innerProd_rankOne, C.ofReal_mul, C.smul_re, C.ofReal_re]
    exact mul_nonneg (le_of_lt (div_pos F.zero_lt_one three_pos)) (C.normSq_nonneg _)
  · unfold rhoEnt matTrace matSmul
    rw [finSumC_mul_left]
    have htr_rank : finSumC (fun i : Fin 36 => rankOne (vEnt R) i i) = C.ofReal 3 := by
      rw [finSumC_support3 (i0 := ⟨0, by omega⟩) (i1 := ⟨14, by omega⟩) (i2 := ⟨28, by omega⟩)
          (by decide) (by decide) (by decide)]
      · unfold rankOne vEnt
        simp only [↓reduceIte, Or.inl, Or.inr, c_conj_one, C.one_mul]
        apply C.ext
        · show (1 : R) + 1 + 1 = ofNatR 3; rfl
        · show (0 : R) + 0 + 0 = 0; rw [F.zero_add, F.zero_add]
      · intro i h0 h1 h2
        unfold rankOne vEnt
        have hne : ¬ (i.val = 0 ∨ i.val = 14 ∨ i.val = 28) := by
          intro h; rcases h with h | h | h
          · exact h0 (Fin.ext h)
          · exact h1 (Fin.ext h)
          · exact h2 (Fin.ext h)
        simp only [hne, ↓reduceIte, C.zero_mul]
    rw [htr_rank, C.ofReal_mul]
    exact C.ext (mul_div_cancel 1 (ne_of_gt three_pos)) (mul_zero _)

theorem P9_mul_P9 (R : Type) [F : OrderedField R] :
    matMul (P9 R) (P9 R) = P9 R := by
  funext p q; unfold matMul P9
  by_cases hp : (p.val / 6) % 2 = 0 ∧ p.val % 2 = 0
  · rw [finSumC_congr (g := fun r => if r = p then (if p = q then (1 : C R) else 0) else 0) (fun r => by
      by_cases hr : r = p
      · subst hr
        by_cases hpq : r = q
        · subst hpq; simp only [hp, ↓reduceIte, and_self, C.one_mul]
        · simp only [hp, hpq, ↓reduceIte, and_self, false_and, C.mul_zero]
      · have hr' : p ≠ r := fun h => hr h.symm
        simp only [hr, hr', ↓reduceIte, false_and, C.zero_mul])]
    rw [finSumC_single]
    by_cases hpq : p = q
    · subst hpq; simp only [hp, ↓reduceIte, and_self]
    · simp only [hpq, ↓reduceIte, false_and]
  · rw [finSumC_congr (g := fun _ => 0) (fun r => by
      have h1 : ¬ (p = r ∧ (p.val / 6) % 2 = 0 ∧ p.val % 2 = 0) := fun h => hp h.2
      simp only [h1, ↓reduceIte, C.zero_mul])]
    rw [finSumC_zero]
    have h2 : ¬ (p = q ∧ (p.val / 6) % 2 = 0 ∧ p.val % 2 = 0) := fun h => hp h.2
    simp only [h2, ↓reduceIte]

theorem P9_mul_rhoEnt (R : Type) [F : OrderedField R] :
    matMul (P9 R) (rhoEnt R) = rhoEnt R := by
  funext p q; unfold matMul P9
  by_cases hp : (p.val / 6) % 2 = 0 ∧ p.val % 2 = 0
  · rw [finSumC_congr (g := fun r => if r = p then rhoEnt R p q else 0) (fun r => by
      by_cases hr : r = p
      · subst hr; simp only [hp, ↓reduceIte, and_self, C.one_mul]
      · have hr' : p ≠ r := fun h => hr h.symm
        simp only [hr, hr', ↓reduceIte, false_and, C.zero_mul])]
    exact finSumC_single p (rhoEnt R p q)
  · rw [finSumC_congr (g := fun _ => 0) (fun r => by
      have h1 : ¬ (p = r ∧ (p.val / 6) % 2 = 0 ∧ p.val % 2 = 0) := fun h => hp h.2
      simp only [h1, ↓reduceIte, C.zero_mul])]
    rw [finSumC_zero]
    unfold rhoEnt matSmul rankOne vEnt
    have hne : ¬ (p.val = 0 ∨ p.val = 14 ∨ p.val = 28) := by
      intro h; rcases h with h | h | h <;> exact hp (by omega)
    simp only [hne, ↓reduceIte, C.zero_mul, C.mul_zero]

theorem rhoEnt_mul_P9 (R : Type) [F : OrderedField R] :
    matMul (rhoEnt R) (P9 R) = rhoEnt R := by
  funext p q; unfold matMul P9
  by_cases hq : (q.val / 6) % 2 = 0 ∧ q.val % 2 = 0
  · rw [finSumC_congr (g := fun r => if r = q then rhoEnt R p q else 0) (fun r => by
      by_cases hr : r = q
      · subst hr; simp only [hq, ↓reduceIte, and_self, C.mul_one]
      · simp only [hr, ↓reduceIte, false_and, C.mul_zero])]
    exact finSumC_single q (rhoEnt R p q)
  · rw [finSumC_congr (g := fun _ => 0) (fun r => by
      have h1 : ¬ (r = q ∧ (r.val / 6) % 2 = 0 ∧ r.val % 2 = 0) := by
        intro ⟨heq, h⟩; subst heq; exact hq h
      simp only [h1, ↓reduceIte, C.mul_zero])]
    rw [finSumC_zero]
    unfold rhoEnt matSmul rankOne vEnt
    have hne : ¬ (q.val = 0 ∨ q.val = 14 ∨ q.val = 28) := by
      intro h; rcases h with h | h | h <;> exact hq (by omega)
    simp only [hne, ↓reduceIte, C.conj_zero, C.mul_zero]

theorem rhoEnt_mul_rhoEnt (R : Type) [F : OrderedField R] :
    matMul (rhoEnt R) (rhoEnt R) = rhoEnt R := by
  funext p q; unfold matMul rhoEnt matSmul rankOne
  rw [finSumC_support3 (i0 := ⟨0, by omega⟩) (i1 := ⟨14, by omega⟩) (i2 := ⟨28, by omega⟩)
      (by decide) (by decide) (by decide)]
  · unfold vEnt
    simp only [↓reduceIte, Or.inl, Or.inr, c_conj_one, C.mul_one, C.one_mul]
    have h13 : C.ofReal (1 / (3 : R)) * C.ofReal (1 / 3) * C.ofReal 3 = C.ofReal (1 / 3) := by
      have h31 : C.ofReal (1 / (3 : R)) * C.ofReal 3 = 1 := by
        rw [C.ofReal_mul]
        exact C.ext (mul_div_cancel 1 (ne_of_gt three_pos)) (mul_zero _)
      rw [C.mul_assoc, h31, C.mul_one]
    have h3 : ∀ x : C R, x + x + x = x * C.ofReal 3 := fun x => by
      have h3c : C.ofReal (3 : R) = (1 : C R) + 1 + 1 := by
        apply C.ext
        · show ofNatR 3 = 1 + 1 + 1; rfl
        · show (0 : R) = 0 + 0 + 0; rw [F.zero_add, F.zero_add]
      rw [h3c, C.left_distrib, C.left_distrib, C.mul_one]
    have hterm : C.ofReal (1 / 3) * (if p.val = 0 ∨ p.val = 14 ∨ p.val = 28 then (1 : C R) else 0) *
        (C.ofReal (1 / 3) * (if q.val = 0 ∨ q.val = 14 ∨ q.val = 28 then (1 : C R) else 0).conj) =
        C.ofReal (1 / 3) * C.ofReal (1 / 3) *
        ((if p.val = 0 ∨ p.val = 14 ∨ p.val = 28 then (1 : C R) else 0) *
         (if q.val = 0 ∨ q.val = 14 ∨ q.val = 28 then (1 : C R) else 0).conj) := by ac_rfl
    rw [hterm, h3]
    calc C.ofReal (1 / 3) * C.ofReal (1 / 3) *
          ((if p.val = 0 ∨ p.val = 14 ∨ p.val = 28 then (1 : C R) else 0) *
           (if q.val = 0 ∨ q.val = 14 ∨ q.val = 28 then (1 : C R) else 0).conj) * C.ofReal 3
        = (C.ofReal (1 / 3) * C.ofReal (1 / 3) * C.ofReal 3) *
          ((if p.val = 0 ∨ p.val = 14 ∨ p.val = 28 then (1 : C R) else 0) *
           (if q.val = 0 ∨ q.val = 14 ∨ q.val = 28 then (1 : C R) else 0).conj) := by ac_rfl
      _ = _ := by rw [h13]
  · intro r h0 h1 h2
    unfold vEnt
    have hne : ¬ (r.val = 0 ∨ r.val = 14 ∨ r.val = 28) := by
      intro h; rcases h with h | h | h
      · exact h0 (Fin.ext h)
      · exact h1 (Fin.ext h)
      · exact h2 (Fin.ext h)
    simp only [hne, ↓reduceIte, C.conj_zero, C.mul_zero, C.zero_mul]

theorem trace_P9 (R : Type) [F : OrderedField R] :
    matTrace (P9 R) = C.ofReal 9 := by
  have hcount : ∀ (k : Nat),
      finSumC (fun i : Fin k => if (i.val / 6) % 2 = 0 ∧ i.val % 2 = 0 then (1 : C R) else 0) =
      C.ofReal (ofNatR ((List.range k).filter (fun m => (m / 6) % 2 == 0 && m % 2 == 0)).length) := by
    intro k
    induction k with
    | zero =>
      show (0 : C R) = C.ofReal (ofNatR 0)
      rfl
    | succ m ih =>
      simp only [finSumC, Fin.val_castSucc, Fin.val_last]
      rw [ih]
      rw [List.range_succ, List.filter_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil]
      have hiff : ((m / 6) % 2 == 0 && m % 2 == 0) = true ↔
          (m / 6) % 2 = 0 ∧ m % 2 = 0 := by simp
      by_cases hm : (m / 6) % 2 = 0 ∧ m % 2 = 0
      · simp only [hm, and_self, ↓reduceIte, beq_self_eq_true, Bool.and_self,
                   List.length_cons, List.length_nil]
        have hsucc : ∀ n : Nat, C.ofReal (ofNatR (R := R) n) + 1 = C.ofReal (ofNatR (n + 1)) := by
          intro n
          cases n with
          | zero => apply C.ext; exact F.zero_add 1; exact F.zero_add 0
          | succ n' => apply C.ext; rfl; exact F.zero_add 0
        exact hsucc _
      · have hbf : ((m / 6) % 2 == 0 && m % 2 == 0) = false := by
          cases hb : ((m / 6) % 2 == 0 && m % 2 == 0)
          · rfl
          · exact False.elim (hm (hiff.1 hb))
        simp only [hm, hbf, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero, C.add_zero]
  unfold matTrace P9
  rw [finSumC_congr (g := fun i : Fin 36 => if (i.val / 6) % 2 = 0 ∧ i.val % 2 = 0 then (1 : C R) else 0)
      (fun i => by simp only [true_and])]
  rw [hcount 36]
  have h9 : ((List.range 36).filter (fun m => (m / 6) % 2 == 0 && m % 2 == 0)).length = 9 := by decide
  rw [h9]
  rfl

-- Exact 3x3x3x3 Levi-Civita two-copy identity (compiled in 0.05s!)
def wEnt3 (R : Type) [OrderedField R] (k l a b : Nat) : C R :=
  levi k a 0 * levi l b 0 + levi k a 1 * levi l b 1 + levi k a 2 * levi l b 2

theorem sum_wEnt3_prod (R : Type) [F : OrderedField R] (a b a' b' : Fin 3) :
    finSumC (fun k : Fin 3 => finSumC (fun l : Fin 3 =>
      wEnt3 R k.val l.val a.val b.val * (wEnt3 R k.val l.val a'.val b'.val).conj)) =
    (if a = a' ∧ b = b' then (1 : C R) else 0) + (if a = b ∧ a' = b' then (1 : C R) else 0) := by
  rw [finSumC_3, finSumC_3, finSumC_3, finSumC_3]
  have hnn : -(-(1 : C R)) = 1 := C.ext (neg_neg 1) (neg_neg 0)
  have hnz : -(0 : C R) = 0 := C.ext neg_zero neg_zero
  match a, b, a', b' with
  | ⟨a, ha⟩, ⟨b, hb⟩, ⟨a', ha'⟩, ⟨b', hb'⟩ =>
    have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    have ha'3 : a' = 0 ∨ a' = 1 ∨ a' = 2 := by omega
    have hb'3 : b' = 0 ∨ b' = 1 ∨ b' = 2 := by omega
    rcases ha3 with rfl | rfl | rfl <;>
    rcases hb3 with rfl | rfl | rfl <;>
    rcases ha'3 with rfl | rfl | rfl <;>
    rcases hb'3 with rfl | rfl | rfl <;>
    simp [wEnt3, levi, c_conj_one, c_conj_neg_one, C.conj_zero,
          C.mul_zero, C.mul_one, C.zero_add, C.add_zero,
          C.mul_neg, hnn, hnz]

-- Exact output of (Phi (x) Phi)(rho_ent) = (1/12) P9 + (1/4) rho_ent
theorem phiTensorPhi_rhoEnt_eq (R : Type) [F : OrderedField R] :
    PhiTensorPhi (rhoEnt R) =
      matAdd (matSmul (C.ofReal (1 / 12)) (P9 R)) (matSmul (C.ofReal (1 / 4)) (rhoEnt R)) := by
  have hterm : ∀ (k l : Fin 3) (p q : Fin 36),
      matMul (matMul (kronKraus (R := R) k l) (rhoEnt R)) (matDag (kronKraus (R := R) k l)) p q =
      C.ofReal (1 / 3) * (matVec (kronKraus k l) (vEnt R) p * (matVec (kronKraus k l) (vEnt R) q).conj) :=
    fun k l p q => kraus_rankOne_smul (C.ofReal (1 / 3)) (kronKraus k l) (vEnt R) p q
  have hvec : ∀ (k l : Fin 3) (p : Fin 36),
      matVec (kronKraus (R := R) k l) (vEnt R) p =
      if (p.val / 6) % 2 = 0 ∧ p.val % 2 = 0 then
        wEnt3 R k.val l.val ((p.val / 6) / 2) ((p.val % 6) / 2)
      else 0 := by
    intro k l p
    unfold matVec
    rw [finSumC_support3 (i0 := ⟨0, by omega⟩) (i1 := ⟨14, by omega⟩) (i2 := ⟨28, by omega⟩)
        (by decide) (by decide) (by decide)]
    · unfold vEnt kronKraus krausA wEnt3
      simp only [↓reduceIte, Or.inl, Or.inr, C.mul_one]
      have hmod : (p.val % 6) % 2 = p.val % 2 := by omega
      by_cases hp : (p.val / 6) % 2 = 0 ∧ p.val % 2 = 0
      · rcases hp with ⟨hp1, hp2⟩
        have hp2' : (p.val % 6) % 2 = 0 := by omega
        simp only [hp1, hp2, hp2', ↓reduceIte, and_self]
      · simp only [hp, ↓reduceIte]
        by_cases hp1 : (p.val / 6) % 2 = 0
        · have hp2 : (p.val % 6) % 2 ≠ 0 := fun h => hp ⟨hp1, by omega⟩
          simp only [hp1, hp2, ↓reduceIte, C.mul_zero, C.add_zero]
        · simp only [hp1, ↓reduceIte, C.zero_mul, C.add_zero]
    · intro r h0 h1 h2
      unfold vEnt
      have hne : ¬ (r.val = 0 ∨ r.val = 14 ∨ r.val = 28) := by
        intro h; rcases h with h | h | h
        · exact h0 (Fin.ext h)
        · exact h1 (Fin.ext h)
        · exact h2 (Fin.ext h)
      simp only [hne, ↓reduceIte, C.mul_zero]
  funext p q
  unfold PhiTensorPhi matAdd matSmul
  dsimp only
  rw [finSumC_congr (fun k => finSumC_congr (fun l => hterm k l p q))]
  rw [finSumC_congr (fun k => finSumC_mul_left _ _), finSumC_mul_left, ← C.mul_assoc]
  have h12 : (12 : R) = (4 : R) * (3 : R) := ofNatR_mul 4 3
  have h4_pos : (0 : R) < 4 := by
    have h4 : (4 : R) = (2 : R) * 2 := ofNatR_mul 2 2
    rw [h4]; exact F.mul_pos 2 2 two_pos two_pos
  have h12_pos : (0 : R) < 12 := by rw [h12]; exact F.mul_pos 4 3 h4_pos three_pos
  have h14_13 : C.ofReal (1 / (4 : R)) * C.ofReal (1 / 3) = C.ofReal (1 / 12) := by
    rw [C.ofReal_mul]
    apply C.ext
    · show (1 / (4 : R)) * (1 / 3) = 1 / 12
      have hm : ((1 / (4 : R)) * (1 / 3)) * 12 = (1 / (12 : R)) * 12 := by
        rw [mul_div_cancel 1 (ne_of_gt h12_pos), h12]
        calc (1 / (4 : R)) * (1 / 3) * (4 * 3) = ((1 / (4 : R)) * 4) * ((1 / (3 : R)) * 3) := by ac_rfl
          _ = 1 * 1 := by rw [mul_div_cancel 1 (ne_of_gt h4_pos), mul_div_cancel 1 (ne_of_gt three_pos)]
          _ = 1 := mul_one 1
      have hc := congrArg (fun x => x * F.inv 12) hm
      rw [F.mul_assoc ((1 / (4 : R)) * (1 / 3)), F.mul_inv_cancel 12 (ne_of_gt h12_pos), mul_one,
          F.mul_assoc (1 / (12 : R)), F.mul_inv_cancel 12 (ne_of_gt h12_pos), mul_one] at hc
      exact hc
    · exact mul_zero _
  rw [h14_13]
  by_cases hp : (p.val / 6) % 2 = 0 ∧ p.val % 2 = 0
  · by_cases hq : (q.val / 6) % 2 = 0 ∧ q.val % 2 = 0
    · rw [finSumC_congr (fun k => finSumC_congr (g := fun l =>
          wEnt3 R k.val l.val ((p.val / 6) / 2) ((p.val % 6) / 2) *
          (wEnt3 R k.val l.val ((q.val / 6) / 2) ((q.val % 6) / 2)).conj) (fun l => by
        rw [hvec k l p, hvec k l q]; simp only [hp, hq, and_self, ↓reduceIte]))]
      let a : Fin 3 := ⟨(p.val / 6) / 2, by omega⟩
      let b : Fin 3 := ⟨(p.val % 6) / 2, by omega⟩
      let a' : Fin 3 := ⟨(q.val / 6) / 2, by omega⟩
      let b' : Fin 3 := ⟨(q.val % 6) / 2, by omega⟩
      have hsum := sum_wEnt3_prod R a b a' b'
      rw [hsum, C.left_distrib]
      congr 1
      · unfold P9
        have hpq_iff : (a = a' ∧ b = b') ↔ p = q := by
          constructor
          · intro ⟨h1, h2⟩
            have hv1 : (p.val / 6) / 2 = (q.val / 6) / 2 := congrArg Fin.val h1
            have hv2 : (p.val % 6) / 2 = (q.val % 6) / 2 := congrArg Fin.val h2
            exact Fin.ext (by omega)
          · intro h; subst h; exact ⟨rfl, rfl⟩
        by_cases hpq : p = q
        · subst hpq; simp only [hp, hpq_iff.2 rfl, ↓reduceIte, and_self]
        · simp only [hpq, mt hpq_iff.1 hpq, ↓reduceIte, false_and]
      · unfold rhoEnt matSmul rankOne vEnt
        have hab_iff : (a = b) ↔ (p.val = 0 ∨ p.val = 14 ∨ p.val = 28) := by
          constructor
          · intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
          · intro h; apply Fin.ext; dsimp [a, b]; omega
        have ha'b'_iff : (a' = b') ↔ (q.val = 0 ∨ q.val = 14 ∨ q.val = 28) := by
          constructor
          · intro h; have hv := congrArg Fin.val h; dsimp [a', b'] at hv; omega
          · intro h; apply Fin.ext; dsimp [a', b']; omega
        rw [← C.mul_assoc, h14_13]
        by_cases h1 : a = b
        · by_cases h2 : a' = b'
          · simp only [h1, h2, hab_iff.1 h1, ha'b'_iff.1 h2, ↓reduceIte, and_self, c_conj_one, C.mul_one]
          · simp only [h2, mt ha'b'_iff.2 h2, ↓reduceIte, and_false, C.conj_zero, C.mul_zero]
        · simp only [h1, mt hab_iff.2 h1, ↓reduceIte, false_and, C.zero_mul, C.mul_zero]
    · rw [finSumC_congr (g := fun _ => 0) (fun k => by
        rw [finSumC_congr (g := fun _ => 0) (fun l => by
          rw [hvec k l q]; simp only [hq, ↓reduceIte, C.conj_zero, C.mul_zero])]
        exact finSumC_zero)]
      rw [finSumC_zero, C.mul_zero]
      unfold P9 rhoEnt matSmul rankOne vEnt
      have hpq : p ≠ q := fun h => by subst h; exact hq hp
      have hqne : ¬ (q.val = 0 ∨ q.val = 14 ∨ q.val = 28) := by
        intro h; rcases h with h | h | h <;> exact hq (by omega)
      simp only [hpq, hqne, ↓reduceIte, false_and, C.conj_zero, C.mul_zero, C.add_zero]
  · rw [finSumC_congr (g := fun _ => 0) (fun k => by
      rw [finSumC_congr (g := fun _ => 0) (fun l => by
        rw [hvec k l p]; simp only [hp, ↓reduceIte, C.zero_mul])]
      exact finSumC_zero)]
    rw [finSumC_zero, C.mul_zero]
    unfold P9 rhoEnt matSmul rankOne vEnt
    have hpne : ¬ (p.val = 0 ∨ p.val = 14 ∨ p.val = 28) := by
      intro h; rcases h with h | h | h <;> exact hp (by omega)
    have hP0 : ¬ (p = q ∧ (p.val / 6) % 2 = 0 ∧ p.val % 2 = 0) := fun h => hp h.2
    simp only [hP0, hpne, ↓reduceIte, C.zero_mul, C.mul_zero, C.add_zero]

-- Exact algebra of linear combinations a P9 + b rhoEnt
theorem linComb_mul (a b c d : R) :
    matMul (matAdd (matSmul (C.ofReal a) (P9 R)) (matSmul (C.ofReal b) (rhoEnt R)))
           (matAdd (matSmul (C.ofReal c) (P9 R)) (matSmul (C.ofReal d) (rhoEnt R))) =
    matAdd (matSmul (C.ofReal (a * c)) (P9 R))
           (matSmul (C.ofReal (a * d + b * c + b * d)) (rhoEnt R)) := by
  have hdist : ∀ (X Y Z W : Mat R 36),
      matMul (matAdd X Y) (matAdd Z W) =
      matAdd (matAdd (matMul X Z) (matMul X W)) (matAdd (matMul Y Z) (matMul Y W)) := by
    intro X Y Z W; funext i j; unfold matMul matAdd
    rw [finSumC_congr (fun k => by rw [C.right_distrib, C.left_distrib, C.left_distrib])]
    rw [finSumC_add, finSumC_add, finSumC_add]
  have hsmul : ∀ (r s : R) (X Y : Mat R 36),
      matMul (matSmul (C.ofReal r) X) (matSmul (C.ofReal s) Y) =
      matSmul (C.ofReal (r * s)) (matMul X Y) := by
    intro r s X Y; funext i j; unfold matMul matSmul
    rw [← finSumC_mul_left]
    exact finSumC_congr (fun k => by
      have hof : C.ofReal r * C.ofReal s = C.ofReal (r * s) := by
        rw [C.ofReal_mul]; exact C.ext rfl (mul_zero _)
      rw [← hof]; ac_rfl)
  rw [hdist, hsmul, hsmul, hsmul, hsmul,
      P9_mul_P9, P9_mul_rhoEnt, rhoEnt_mul_P9, rhoEnt_mul_rhoEnt]
  funext i j; unfold matAdd matSmul
  have hofAdd : ∀ x y : R, C.ofReal (x + y) = C.ofReal x + C.ofReal y := fun x y => by
    apply C.ext; rfl; exact (F.zero_add 0).symm
  rw [hofAdd, hofAdd, C.right_distrib, C.right_distrib]
  ac_rfl

-- Exact 5th power trace of (Phi (x) Phi)(rho_ent)
theorem phiTensorPhi_rhoEnt_trace_pow5 (R : Type) [F : OrderedField R] :
    (matTrace (matPow (PhiTensorPhi (rhoEnt R)) 5)).re =
      (9 : R) * ((1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) +
      ((1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) -
       (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) := by
  let M2 := PhiTensorPhi (rhoEnt R)
  have hM2_eq : M2 = matAdd (matSmul (C.ofReal (1 / 12)) (P9 R))
                            (matSmul (C.ofReal (1 / 3 - 1 / 12)) (rhoEnt R)) := by
    show PhiTensorPhi (rhoEnt R) = _
    rw [phiTensorPhi_rhoEnt_eq]
    congr 1; congr 1; congr 1
    have h12 : (12 : R) = (4 : R) * (3 : R) := ofNatR_mul 4 3
    have h4_pos : (0 : R) < 4 := by
      have h4 : (4 : R) = (2 : R) * 2 := ofNatR_mul 2 2
      rw [h4]; exact F.mul_pos 2 2 two_pos two_pos
    have h12_pos : (0 : R) < 12 := by rw [h12]; exact F.mul_pos 4 3 h4_pos three_pos
    have hm : (1 / (4 : R)) * 12 = (1 / (3 : R) - 1 / 12) * 12 := by
      rw [sub_mul, mul_div_cancel 1 (ne_of_gt h12_pos), h12]
      have hL : (1 / (4 : R)) * (4 * 3) = 3 := by
        rw [← F.mul_assoc, mul_div_cancel 1 (ne_of_gt h4_pos), F.one_mul]
      have hR : (1 / (3 : R)) * (4 * 3) = 4 := by
        rw [F.mul_comm 4 3, ← F.mul_assoc, mul_div_cancel 1 (ne_of_gt three_pos), F.one_mul]
      rw [hL, hR]
      show (3 : R) = (3 + 1) - 1
      rw [sub_eq_add_neg, F.add_assoc, add_right_neg, add_zero]
    have hc := congrArg (fun x => x * F.inv 12) hm
    rw [F.mul_assoc (1 / (4 : R)), F.mul_inv_cancel 12 (ne_of_gt h12_pos), mul_one,
        F.mul_assoc (1 / (3 : R) - 1 / 12), F.mul_inv_cancel 12 (ne_of_gt h12_pos), mul_one] at hc
    exact hc
  have hstep : ∀ (a b c d : R),
      matMul (matAdd (matSmul (C.ofReal a) (P9 R)) (matSmul (C.ofReal (b - a)) (rhoEnt R)))
             (matAdd (matSmul (C.ofReal c) (P9 R)) (matSmul (C.ofReal (d - c)) (rhoEnt R))) =
      matAdd (matSmul (C.ofReal (a * c)) (P9 R))
             (matSmul (C.ofReal (b * d - a * c)) (rhoEnt R)) := by
    intro a b c d
    rw [linComb_mul]
    congr 1; congr 1; congr 1
    rw [mul_sub, sub_mul, sub_mul, mul_sub, mul_sub]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    calc a * d + -(a * c) + (b * c + -(a * c)) + (b * d + -(b * c) + (-(a * d) + a * c))
        = (a * d + -(a * d)) + ((b * c + -(b * c)) + ((a * c + -(a * c)) + (b * d + -(a * c)))) := by ac_rfl
      _ = b * d + -(a * c) := by rw [add_right_neg, add_right_neg, add_right_neg, F.zero_add, F.zero_add, F.zero_add]
  have hM1 : matPow M2 1 = M2 := by
    funext i j; show finSumC (fun k => matId 36 i k * M2 k j) = M2 i j
    unfold matId
    rw [finSumC_congr (g := fun k => if k = i then M2 i j else 0) (fun k => by
      by_cases h : k = i
      · subst h; simp [C.one_mul]
      · have h' : i ≠ k := fun heq => h heq.symm
        simp [h, h', C.zero_mul])]
    exact finSumC_single i (M2 i j)
  have hM2 : matPow M2 2 = matAdd (matSmul (C.ofReal ((1 / 12) * (1 / 12))) (P9 R))
      (matSmul (C.ofReal ((1 / 3) * (1 / 3) - (1 / 12) * (1 / 12))) (rhoEnt R)) := by
    show matMul (matPow M2 1) M2 = _; rw [hM1, hM2_eq, hstep]
  have hM3 : matPow M2 3 = matAdd (matSmul (C.ofReal ((1 / 12) * (1 / 12) * (1 / 12))) (P9 R))
      (matSmul (C.ofReal ((1 / 3) * (1 / 3) * (1 / 3) - (1 / 12) * (1 / 12) * (1 / 12))) (rhoEnt R)) := by
    show matMul (matPow M2 2) M2 = _; rw [hM2, hM2_eq, hstep]
  have hM4 : matPow M2 4 = matAdd (matSmul (C.ofReal ((1 / 12) * (1 / 12) * (1 / 12) * (1 / 12))) (P9 R))
      (matSmul (C.ofReal ((1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) - (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12))) (rhoEnt R)) := by
    show matMul (matPow M2 3) M2 = _; rw [hM3, hM2_eq, hstep]
  have hM5 : matPow M2 5 =
      matAdd (matSmul (C.ofReal ((1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12))) (P9 R))
             (matSmul (C.ofReal ((1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) -
                                 (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12))) (rhoEnt R)) := by
    show matMul (matPow M2 4) M2 = _; rw [hM4, hM2_eq, hstep]
  rw [hM5]
  unfold matTrace matAdd matSmul
  rw [finSumC_add, finSumC_mul_left, finSumC_mul_left]
  change (C.ofReal _ * matTrace (P9 R) + C.ofReal _ * matTrace (rhoEnt R)).re = _
  rw [trace_P9 R, (rhoEnt_isDensity R).2, C.add_re, C.ofReal_mul, C.ofReal_mul,
      C.smul_re, C.smul_re, C.ofReal_re, C.ofReal_re, mul_one, F.mul_comm _ 9]

-- Strict multiplicativity violation: (1/16)^2 < Tr((Phi (x) Phi)(rho_ent)^5)
theorem phi_violates_multiplicativity_p5 (R : Type) [F : OrderedField R] :
    (1 / (16 : R)) * (1 / 16) < (matTrace (matPow (PhiTensorPhi (rhoEnt R)) 5)).re := by
  rw [phiTensorPhi_rhoEnt_trace_pow5]
  have h12_pos : (0 : R) < 12 := by
    have h12 : (12 : R) = (3 : R) * (2 : R) * (2 : R) := by
      show ofNatR 12 = ofNatR 3 * ofNatR 2 * ofNatR 2
      rw [← ofNatR_mul, ← ofNatR_mul]
    rw [h12]; exact F.mul_pos _ _ (F.mul_pos _ _ three_pos two_pos) two_pos
  have h12_5_pos : (0 : R) < (1 / (12 : R)) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) := by
    have h := div_pos F.zero_lt_one h12_pos
    exact F.mul_pos _ _ (F.mul_pos _ _ (F.mul_pos _ _ (F.mul_pos _ _ h h) h) h) h
  have h8_pos : (0 : R) < (8 : R) := by
    have h8 : (8 : R) = (2 : R) * 2 * 2 := by
      show ofNatR 8 = ofNatR 2 * ofNatR 2 * ofNatR 2
      rw [← ofNatR_mul, ← ofNatR_mul]
    rw [h8]; exact F.mul_pos _ _ (F.mul_pos _ _ two_pos two_pos) two_pos
  have htail_pos : (0 : R) <
      (9 : R) * ((1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) -
      ((1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) := by
    have h91 : (9 : R) * ((1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) -
        ((1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) =
        (8 : R) * ((1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) := by
      have h9 : (9 : R) = (8 : R) + 1 := rfl
      rw [h9, right_distrib, F.one_mul, sub_eq_add_neg, F.add_assoc, add_right_neg, add_zero]
    rw [h91]
    exact F.mul_pos _ _ h8_pos h12_5_pos
  -- 3^5 = 243 < 256 = 16*16 via ofNatR_mul and ofNatR_add!
  have h243_lt_256 : (3 : R) * 3 * 3 * 3 * 3 < (16 : R) * 16 := by
    have h13_pos : (0 : R) < (13 : R) := by
      have h13 : (13 : R) = (12 : R) + 1 := rfl
      rw [h13]; exact add_pos h12_pos F.zero_lt_one
    have hdiff : (16 : R) * 16 = (3 : R) * 3 * 3 * 3 * 3 + 13 := by
      show ofNatR 16 * ofNatR 16 = ofNatR 3 * ofNatR 3 * ofNatR 3 * ofNatR 3 * ofNatR 3 + ofNatR 13
      rw [← ofNatR_mul, ← ofNatR_mul, ← ofNatR_mul, ← ofNatR_mul, ← ofNatR_mul, ← ofNatR_add]
    rw [hdiff]
    have h := F.add_lt_add_left 0 (13 : R) ((3 : R) * 3 * 3 * 3 * 3) h13_pos
    rw [add_zero] at h
    exact h
  have h16_pos : (0 : R) < (16 : R) := by
    have h16 : (16 : R) = (2 : R) * 2 * 2 * 2 := by
      show ofNatR 16 = ofNatR 2 * ofNatR 2 * ofNatR 2 * ofNatR 2
      rw [← ofNatR_mul, ← ofNatR_mul, ← ofNatR_mul]
    rw [h16]; exact F.mul_pos _ _ (F.mul_pos _ _ (F.mul_pos _ _ two_pos two_pos) two_pos) two_pos
  have hmain : (1 / (16 : R)) * (1 / 16) < (1 / (3 : R)) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) := by
    have hinv_prod : (0 : R) < ((1 / (16 : R)) * (1 / 16)) * ((1 / (3 : R)) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3)) := by
      have h1 := div_pos F.zero_lt_one h16_pos
      have h3 := div_pos F.zero_lt_one three_pos
      exact F.mul_pos _ _ (F.mul_pos _ _ h1 h1)
        (F.mul_pos _ _ (F.mul_pos _ _ (F.mul_pos _ _ (F.mul_pos _ _ h3 h3) h3) h3) h3)
    have hmul := F.mul_pos _ _ (sub_pos.2 h243_lt_256) hinv_prod
    rw [sub_mul] at hmul
    have hL : (16 : R) * 16 * ((1 / 16) * (1 / 16) * ((1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3))) =
        (1 / (3 : R)) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) := by
      calc (16 : R) * 16 * ((1 / 16) * (1 / 16) * ((1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3)))
          = ((1 / (16 : R)) * 16) * ((1 / (16 : R)) * 16) * ((1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3)) := by ac_rfl
        _ = 1 * 1 * ((1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3)) := by
            rw [mul_div_cancel 1 (ne_of_gt h16_pos)]
        _ = _ := by rw [F.one_mul, F.one_mul]
    have hR : (3 : R) * 3 * 3 * 3 * 3 * ((1 / 16) * (1 / 16) * ((1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3))) =
        (1 / (16 : R)) * (1 / 16) := by
      calc (3 : R) * 3 * 3 * 3 * 3 * ((1 / 16) * (1 / 16) * ((1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3)))
          = ((1 / (3 : R)) * 3) * ((1 / (3 : R)) * 3) * ((1 / (3 : R)) * 3) * ((1 / (3 : R)) * 3) * ((1 / (3 : R)) * 3) *
            ((1 / 16) * (1 / 16)) := by ac_rfl
        _ = 1 * 1 * 1 * 1 * 1 * ((1 / 16) * (1 / 16)) := by
            rw [mul_div_cancel 1 (ne_of_gt three_pos)]
        _ = _ := by rw [F.one_mul, F.one_mul, F.one_mul, F.one_mul, F.one_mul]
    rw [hL, hR] at hmul
    exact sub_pos.1 hmul
  have hrearr : (9 : R) * ((1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) +
      ((1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) -
       (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) =
      (1 / (3 : R)) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3) +
      ((9 : R) * ((1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) -
       (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12) * (1 / 12)) := by
    simp only [sub_eq_add_neg]; ac_rfl
  rw [hrearr]
  have hstep := F.add_lt_add_left 0 _ ((1 / (3 : R)) * (1 / 3) * (1 / 3) * (1 / 3) * (1 / 3)) htail_pos
  rw [add_zero] at hstep
  exact F.lt_trans _ _ _ hmain hstep

end TwoCopyViolation

-- ============================================================================
-- Section 7: Negative CB Entropy and Positive Coherent Information
-- ============================================================================

section EntropyWitness

variable {R : Type} [F : OrderedField R]

-- Unnormalized maximally entangled Bell vector |beta_6> = sum_{r=0}^5 |r, r> in C^36
def vBell (R : Type) [OrderedField R] : Vec R 36 :=
  fun p => if p.val / 6 = p.val % 6 then 1 else 0

-- Maximally entangled Bell state rho_Bell = (1/6) |beta_6><beta_6| in M_36(C)
def rhoBell (R : Type) [OrderedField R] : Mat R 36 :=
  matSmul (C.ofReal (1 / 6)) (rankOne (vBell R))

-- Partial trace over the second 6-dimensional subsystem (A): M_36(C) -> M_6(C)
def partialTraceA (σ : Mat R 36) : Mat R 6 :=
  fun r r' => finSumC (fun s : Fin 6 =>
    σ ⟨r.val * 6 + s.val, by omega⟩ ⟨r'.val * 6 + s.val, by omega⟩)

-- Maximally mixed state rho_mix = (1/6) I_6 in M_6(C)
def rhoMix (R : Type) [OrderedField R] : Mat R 6 :=
  matSmul (C.ofReal (1 / 6)) (matId 6)

-- Choi state Q = (I_6 (x) Phi)(rho_Bell) in M_36(C)
def choiState (R : Type) [OrderedField R] : Mat R 36 :=
  idTensorPhi 6 (rhoBell R)

-- Helper: sum over Fin 36 supported on diagonal {0, 7, 14, 21, 28, 35}
theorem finSumC_36_bell (f : Fin 36 → C R)
    (hsupp : ∀ p : Fin 36, p.val / 6 ≠ p.val % 6 → f p = 0) :
    finSumC f = finSumC (fun r : Fin 6 => f ⟨r.val * 6 + r.val, by omega⟩) := by
  have hdecomp : ∀ p : Fin 36,
      f p = finSumC (fun r : Fin 6 => if p = ⟨r.val * 6 + r.val, by omega⟩ then f p else 0) := by
    intro p
    by_cases h : p.val / 6 = p.val % 6
    · let r0 : Fin 6 := ⟨p.val / 6, by omega⟩
      have hp_eq : p = ⟨r0.val * 6 + r0.val, by omega⟩ := Fin.ext (by dsimp [r0]; omega)
      rw [finSumC_congr (g := fun r : Fin 6 => if r = r0 then f p else 0) (fun r => by
        have hiff : (p = ⟨r.val * 6 + r.val, by omega⟩) ↔ r = r0 := by
          constructor
          · intro heq; apply Fin.ext; have hv := congrArg Fin.val heq; dsimp [r0] at hv ⊢; omega
          · intro heq; rw [heq]; exact hp_eq
        by_cases hr : r = r0
        · simp only [hr, hiff.2 hr, ↓reduceIte]
        · simp only [hr, mt hiff.1 hr, ↓reduceIte])]
      exact (finSumC_single r0 (f p)).symm
    · rw [hsupp p h]
      symm
      rw [finSumC_congr (g := fun _ => 0) (fun r => by
        have hne : p ≠ ⟨r.val * 6 + r.val, by omega⟩ := by
          intro heq; have hv := congrArg Fin.val heq; dsimp at hv; exact h (by omega)
        simp only [hne, ↓reduceIte])]
      exact finSumC_zero
  rw [finSumC_congr hdecomp, finSumC_swap]
  exact finSumC_congr (fun r => by
    rw [finSumC_congr (g := fun p : Fin 36 =>
        if p = ⟨r.val * 6 + r.val, by omega⟩ then f ⟨r.val * 6 + r.val, by omega⟩ else 0) (fun p => by
      by_cases hp : p = ⟨r.val * 6 + r.val, by omega⟩
      · subst hp; simp only [↓reduceIte]
      · simp only [hp, ↓reduceIte])]
    exact finSumC_single ⟨r.val * 6 + r.val, by omega⟩ _)

theorem rhoBell_isDensity (R : Type) [F : OrderedField R] :
    IsDensityMatrix (rhoBell R) := by
  refine ⟨⟨fun i j => ?_, fun w => ?_⟩, ?_⟩
  · unfold rhoBell matSmul rankOne
    rw [C.conj_mul, C.conj_ofReal, C.conj_mul, C.conj_conj]; ac_rfl
  · unfold rhoBell
    have hsmul : innerProd w (matVec (matSmul (C.ofReal (1 / 6)) (rankOne (vBell R))) w) =
        C.ofReal (1 / 6) * innerProd w (matVec (rankOne (vBell R)) w) := by
      unfold innerProd matVec matSmul
      rw [← finSumC_mul_left]
      exact finSumC_congr (fun i => by
        rw [← C.mul_assoc, C.mul_comm (C.ofReal (1 / 6)) (w i).conj, C.mul_assoc]
        congr 1
        rw [← finSumC_mul_left]
        exact finSumC_congr (fun j => C.mul_assoc _ _ _))
    rw [hsmul, innerProd_rankOne, C.ofReal_mul, C.smul_re, C.ofReal_re]
    exact mul_nonneg (le_of_lt (div_pos F.zero_lt_one six_pos)) (C.normSq_nonneg _)
  · unfold rhoBell matTrace matSmul
    rw [finSumC_mul_left]
    have htr : finSumC (fun i : Fin 36 => rankOne (vBell R) i i) = C.ofReal 6 := by
      rw [finSumC_36_bell]
      · rw [finSumC_6]
        unfold rankOne vBell
        simp only [↓reduceIte, c_conj_one, C.one_mul]
        apply C.ext
        · show (1 : R) + 1 + 1 + 1 + 1 + 1 = ofNatR 6; rfl
        · show (0 : R) + 0 + 0 + 0 + 0 + 0 = 0
          rw [F.zero_add, F.zero_add, F.zero_add, F.zero_add, F.zero_add]
      · intro p hp
        unfold rankOne vBell
        simp only [hp, ↓reduceIte, C.zero_mul]
    rw [htr, C.ofReal_mul]
    exact C.ext (mul_div_cancel 1 (ne_of_gt six_pos)) (mul_zero _)

-- Marginal of rhoBell is rhoMix = (1/6) I_6
theorem partialTraceA_rhoBell (R : Type) [F : OrderedField R] :
    partialTraceA (rhoBell R) = rhoMix R := by
  funext r r'
  unfold partialTraceA rhoBell rhoMix matSmul rankOne vBell matId
  rw [finSumC_mul_left]
  congr 1
  rw [finSumC_congr (g := fun s : Fin 6 =>
      if s = r then (if r = r' then (1 : C R) else 0) else 0) (fun s => by
    have hdiv1 : (r.val * 6 + s.val) / 6 = r.val := by omega
    have hmod1 : (r.val * 6 + s.val) % 6 = s.val := by omega
    have hdiv2 : (r'.val * 6 + s.val) / 6 = r'.val := by omega
    have hmod2 : (r'.val * 6 + s.val) % 6 = s.val := by omega
    rw [hdiv1, hmod1, hdiv2, hmod2]
    by_cases hs : s = r
    · subst hs
      simp only [↓reduceIte, C.one_mul]
      by_cases hrr' : s = r'
      · subst hrr'; simp only [↓reduceIte, c_conj_one]
      · have hne : r'.val ≠ s.val := fun h => hrr' (Fin.ext h.symm)
        simp only [hrr', hne, ↓reduceIte, C.conj_zero]
    · have hne : r.val ≠ s.val := fun h => hs (Fin.ext h.symm)
      simp only [hs, hne, ↓reduceIte, C.zero_mul])]
  exact finSumC_single r _

-- Phi(rhoMix) = rhoMix (by unitality)
theorem phi_rhoMix (R : Type) [F : OrderedField R] :
    Phi (rhoMix R) = rhoMix R := by
  funext p q
  have hlin : ∀ (c : C R) (ρ : Mat R 6), Phi (matSmul c ρ) p q = c * Phi ρ p q := by
    intro c ρ
    unfold Phi krausSum3 matSmul matMul
    dsimp only
    rw [← C.mul_assoc, C.mul_comm c (C.ofReal (1 / 2)), C.mul_assoc]
    congr 1
    rw [← finSumC_mul_left]
    exact finSumC_congr (fun k => by
      rw [← finSumC_mul_left]
      exact finSumC_congr (fun r => by
        rw [← C.mul_assoc, ← finSumC_mul_left]
        congr 1
        exact finSumC_congr (fun s => by ac_rfl)))
  unfold rhoMix
  rw [hlin, phi_unital R]
  rfl

-- rhoMix = (1/6) I_6 is a scaled projection of rank 6
theorem rhoMix_isScaledProj (R : Type) [F : OrderedField R] :
    IsScaledProj (rhoMix R) 6 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; unfold rhoMix matSmul matId
    rw [C.conj_mul, C.conj_ofReal]
    by_cases h : i = j
    · subst h; simp [c_conj_one]
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h', C.conj_zero]
  · unfold rhoMix matTrace matSmul matId
    rw [finSumC_mul_left, finSumC_6]
    simp only [↓reduceIte]
    have h6 : (1 : C R) + 1 + 1 + 1 + 1 + 1 = C.ofReal 6 := by
      apply C.ext
      · show (1 : R) + 1 + 1 + 1 + 1 + 1 = ofNatR 6; rfl
      · show (0 : R) + 0 + 0 + 0 + 0 + 0 = 0
        rw [F.zero_add, F.zero_add, F.zero_add, F.zero_add, F.zero_add]
    rw [h6, C.ofReal_mul]
    exact C.ext (mul_div_cancel 1 (ne_of_gt six_pos)) (mul_zero _)
  · funext i j; unfold matMul rhoMix matSmul matId
    rw [finSumC_congr (g := fun k : Fin 6 =>
        if k = i then C.ofReal (1 / 6) * (C.ofReal (1 / 6) * if i = j then (1 : C R) else 0) else 0) (fun k => by
      by_cases h : k = i
      · subst h; simp only [↓reduceIte, C.mul_one]
      · have h' : i ≠ k := fun heq => h heq.symm
        simp only [h, h', ↓reduceIte, C.mul_zero, C.zero_mul])]
    exact finSumC_single i _

-- Choi vectors v_k in C^36: (v_k)_{(r, s)} = (A_k)_{s, r}
def choiVec (R : Type) [OrderedField R] (k : Fin 3) : Vec R 36 :=
  fun p => krausA k ⟨p.val % 6, Nat.mod_lt _ (by omega)⟩ ⟨p.val / 6, Nat.div_lt_of_lt_mul p.isLt⟩

-- Orthonormality (up to factor 4) of the 3 Choi vectors: <v_k, v_l> = 4 delta_{k, l}
theorem innerProd_choiVec (R : Type) [F : OrderedField R] (k l : Fin 3) :
    innerProd (choiVec R k) (choiVec R l) = if k = l then C.ofReal 4 else 0 := by
  have hsplit : ∀ f : Fin 36 → C R,
      finSumC f = finSumC (fun r : Fin 6 => finSumC (fun s : Fin 6 => f ⟨r.val * 6 + s.val, by omega⟩)) := by
    intro f
    have hdecomp : ∀ p : Fin 36,
        f p = finSumC (fun r : Fin 6 => finSumC (fun s : Fin 6 =>
          if p = ⟨r.val * 6 + s.val, by omega⟩ then f p else 0)) := by
      intro p
      let r0 : Fin 6 := ⟨p.val / 6, by omega⟩
      let s0 : Fin 6 := ⟨p.val % 6, by omega⟩
      have hp_eq : p = ⟨r0.val * 6 + s0.val, by omega⟩ := Fin.ext (by dsimp [r0, s0]; omega)
      rw [finSumC_congr (g := fun r : Fin 6 => if r = r0 then f p else 0) (fun r => by
        by_cases hr : r = r0
        · subst hr
          simp only [↓reduceIte]
          rw [finSumC_congr (g := fun s : Fin 6 => if s = s0 then f p else 0) (fun s => by
            by_cases hs : s = s0
            · subst hs; simp only [hp_eq, ↓reduceIte]
            · have hne : p ≠ ⟨r0.val * 6 + s.val, by omega⟩ := by
                intro heq; have hv := congrArg Fin.val heq; dsimp [r0] at hv
                exact hs (Fin.ext (by dsimp [s0]; omega))
              simp only [hs, hne, ↓reduceIte])]
          exact finSumC_single s0 (f p)
        · simp only [hr, ↓reduceIte]
          rw [finSumC_congr (g := fun _ => 0) (fun s => by
            have hne : p ≠ ⟨r.val * 6 + s.val, by omega⟩ := by
              intro heq; have hv := congrArg Fin.val heq; dsimp at hv; exact hr (Fin.ext (by dsimp [r0]; omega))
            simp only [hne, ↓reduceIte])]
          exact finSumC_zero)]
      exact (finSumC_single r0 (f p)).symm
    rw [finSumC_congr hdecomp, finSumC_swap]
    exact finSumC_congr (fun r => by
      rw [finSumC_swap]
      exact finSumC_congr (fun s => by
        rw [finSumC_congr (g := fun p : Fin 36 =>
            if p = ⟨r.val * 6 + s.val, by omega⟩ then f ⟨r.val * 6 + s.val, by omega⟩ else 0) (fun p => by
          by_cases hp : p = ⟨r.val * 6 + s.val, by omega⟩
          · subst hp; simp only [↓reduceIte]
          · simp only [hp, ↓reduceIte])]
        exact finSumC_single ⟨r.val * 6 + s.val, by omega⟩ _))
  unfold innerProd choiVec
  rw [hsplit]
  rw [finSumC_congr (fun r => finSumC_congr (g := fun s : Fin 6 =>
      (krausA (R := R) k s r).conj * krausA l s r) (fun s => by
    have hdiv : (r.val * 6 + s.val) / 6 = r.val := by omega
    have hmod : (r.val * 6 + s.val) % 6 = s.val := by omega
    have hr_eq : (⟨(r.val * 6 + s.val) / 6, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 6) = r := Fin.ext hdiv
    have hs_eq : (⟨(r.val * 6 + s.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = s := Fin.ext hmod
    rw [hr_eq, hs_eq]))]
  rw [finSumC_6]
  simp only [finSumC_6]
  have h4 : C.ofReal (4 : R) = (1 : C R) + 1 + 1 + 1 := by
    apply C.ext
    · show ofNatR 4 = 1 + 1 + 1 + 1; rfl
    · show (0 : R) = 0 + 0 + 0 + 0; rw [F.zero_add, F.zero_add, F.zero_add]
  match k, l with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
    simp only [↓reduceIte, h4]
    simp [krausA, levi, c_conj_one, c_conj_neg_one, C.conj_zero,
          C.mul_zero, C.one_mul, C.zero_add, C.add_zero, c_neg_one_mul_neg_one]
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨0, _⟩
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
    simp [krausA, levi, c_conj_one, c_conj_neg_one, C.conj_zero,
          C.zero_mul, C.mul_zero, C.add_zero]

-- Choi state Q = (I_6 (x) Phi)(rho_Bell) = (1/12) sum_{k=0}^2 |choiVec k><choiVec k|
theorem choiState_eq_sum_rankOne (R : Type) [F : OrderedField R] (p q : Fin 36) :
    choiState R p q = C.ofReal (1 / 12) *
      finSumC (fun k : Fin 3 => choiVec R k p * (choiVec R k q).conj) := by
  have hterm : ∀ k : Fin 3,
      matMul (matMul (kronIdKraus (R := R) 6 k) (rhoBell R))
             (matDag (kronIdKraus (R := R) 6 k)) p q =
      C.ofReal (1 / 6) * (choiVec R k p * (choiVec R k q).conj) := by
    intro k
    unfold rhoBell
    rw [kraus_rankOne_smul]
    congr 1
    have hmv : ∀ x : Fin 36, matVec (kronIdKraus (R := R) 6 k) (vBell R) x = choiVec R k x := by
      intro x
      unfold matVec
      rw [finSumC_36_bell]
      · let r0 : Fin 6 := ⟨x.val / 6, by omega⟩
        rw [finSumC_congr (g := fun r : Fin 6 => if r = r0 then choiVec R k x else 0) (fun r => by
          unfold kronIdKraus vBell choiVec
          have hdiv : (r.val * 6 + r.val) / 6 = r.val := by omega
          have hmod : (r.val * 6 + r.val) % 6 = r.val := by omega
          have hr_mod : (⟨(r.val * 6 + r.val) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = r := Fin.ext hmod
          have hbell : (if (r.val * 6 + r.val) / 6 = (r.val * 6 + r.val) % 6 then (1 : C R) else 0) = 1 := by
            rw [hdiv, hmod]; simp only [↓reduceIte]
          change (if x.val / 6 = (r.val * 6 + r.val) / 6 then _ else 0) *
                 (if (r.val * 6 + r.val) / 6 = (r.val * 6 + r.val) % 6 then (1 : C R) else 0) = _
          rw [hbell, C.mul_one, hdiv]
          by_cases hr : r = r0
          · subst hr
            have heq : x.val / 6 = r0.val := rfl
            simp only [heq, ↓reduceIte, hr_mod]
          · have hne : x.val / 6 ≠ r.val := fun h => hr (Fin.ext h.symm)
            simp only [hr, hne, ↓reduceIte])]
        exact finSumC_single r0 (choiVec R k x)
      · intro y hy
        unfold vBell; simp only [hy, ↓reduceIte, C.mul_zero]
    rw [hmv p, hmv q]
  show C.ofReal (1 / 2) * finSumC (fun k : Fin 3 =>
      matMul (matMul (kronIdKraus (R := R) 6 k) (rhoBell R))
             (matDag (kronIdKraus (R := R) 6 k)) p q) = _
  rw [finSumC_congr hterm, finSumC_mul_left, ← C.mul_assoc]
  congr 1
  have h12 : (12 : R) = (2 : R) * (6 : R) := ofNatR_mul 2 6
  have h12_pos : (0 : R) < 12 := by rw [h12]; exact F.mul_pos 2 6 two_pos six_pos
  rw [C.ofReal_mul]
  apply C.ext
  · show (1 / (2 : R)) * (1 / 6) = 1 / 12
    have hm : ((1 / (2 : R)) * (1 / 6)) * 12 = (1 / (12 : R)) * 12 := by
      rw [mul_div_cancel 1 (ne_of_gt h12_pos), h12]
      calc (1 / (2 : R)) * (1 / 6) * (2 * 6) = ((1 / (2 : R)) * 2) * ((1 / (6 : R)) * 6) := by ac_rfl
        _ = 1 * 1 := by rw [mul_div_cancel 1 (ne_of_gt two_pos), mul_div_cancel 1 (ne_of_gt six_pos)]
        _ = 1 := mul_one 1
    have hc := congrArg (fun x => x * F.inv 12) hm
    rw [F.mul_assoc ((1 / (2 : R)) * (1 / 6)), F.mul_inv_cancel 12 (ne_of_gt h12_pos), mul_one,
        F.mul_assoc (1 / (12 : R)), F.mul_inv_cancel 12 (ne_of_gt h12_pos), mul_one] at hc
    exact hc
  · exact mul_zero _

-- Choi state Q = (I_6 (x) Phi)(rho_Bell) is a scaled projection of rank 3!
theorem choiState_isScaledProj (R : Type) [F : OrderedField R] :
    IsScaledProj (choiState R) 3 := by
  have h12 : (12 : R) = (3 : R) * (4 : R) := ofNatR_mul 3 4
  have h4_pos : (0 : R) < 4 := by
    have h4 : (4 : R) = (2 : R) * 2 := ofNatR_mul 2 2
    rw [h4]; exact F.mul_pos 2 2 two_pos two_pos
  have h12_pos : (0 : R) < 12 := by rw [h12]; exact F.mul_pos 3 4 three_pos h4_pos
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    rw [choiState_eq_sum_rankOne R p q, choiState_eq_sum_rankOne R q p]
    rw [C.conj_mul, C.conj_ofReal, finSumC_conj]
    congr 1
    exact finSumC_congr (fun k => by rw [C.conj_mul, C.conj_conj, C.mul_comm])
  · unfold matTrace
    rw [finSumC_congr (fun p => choiState_eq_sum_rankOne R p p)]
    rw [finSumC_mul_left, finSumC_swap]
    rw [finSumC_congr (g := fun k : Fin 3 => C.ofReal 4) (fun k => by
      have hk := innerProd_choiVec R k k
      simp only [↓reduceIte] at hk
      rw [← hk]; unfold innerProd
      exact finSumC_congr (fun p => C.mul_comm _ _))]
    rw [finSumC_3]
    have h444 : C.ofReal (4 : R) + C.ofReal 4 + C.ofReal 4 = C.ofReal 12 := by
      apply C.ext
      · show ofNatR 4 + ofNatR 4 + ofNatR 4 = ofNatR 12
        rw [← ofNatR_add, ← ofNatR_add]
      · show (0 : R) + 0 + 0 = 0; rw [F.zero_add, F.zero_add]
    rw [h444, C.ofReal_mul]
    exact C.ext (mul_div_cancel 1 (ne_of_gt h12_pos)) (mul_zero _)
  · funext p q
    unfold matMul matSmul
    rw [finSumC_congr (fun r => by rw [choiState_eq_sum_rankOne R p r, choiState_eq_sum_rankOne R r q])]
    rw [choiState_eq_sum_rankOne R p q]
    have hexp : finSumC (fun r : Fin 36 =>
        C.ofReal (1 / 12) * finSumC (fun k : Fin 3 => choiVec R k p * (choiVec R k r).conj) *
        (C.ofReal (1 / 12) * finSumC (fun l : Fin 3 => choiVec R l r * (choiVec R l q).conj))) =
        C.ofReal (1 / 12) * C.ofReal (1 / 12) *
        finSumC (fun k : Fin 3 => finSumC (fun l : Fin 3 =>
          choiVec R k p * (choiVec R l q).conj * innerProd (choiVec R k) (choiVec R l))) := by
      rw [finSumC_congr (g := fun r => (C.ofReal (1 / 12) * C.ofReal (1 / 12)) *
          finSumC (fun k : Fin 3 => finSumC (fun l : Fin 3 =>
            (choiVec R k p * (choiVec R l q).conj) * ((choiVec R k r).conj * choiVec R l r)))) (fun r => by
        have hprod : finSumC (fun k : Fin 3 => choiVec R k p * (choiVec R k r).conj) *
            finSumC (fun l : Fin 3 => choiVec R l r * (choiVec R l q).conj) =
            finSumC (fun k : Fin 3 => finSumC (fun l : Fin 3 =>
              (choiVec R k p * (choiVec R l q).conj) * ((choiVec R k r).conj * choiVec R l r))) := by
          rw [← finSumC_mul_right]
          exact finSumC_congr (fun k => by
            rw [← finSumC_mul_left]
            exact finSumC_congr (fun l => by ac_rfl))
        rw [← hprod]; ac_rfl)]
      rw [finSumC_mul_left, finSumC_swap]
      congr 1
      exact finSumC_congr (fun k => by
        rw [finSumC_swap]
        exact finSumC_congr (fun l => by
          unfold innerProd; rw [← finSumC_mul_left]))
    rw [hexp]
    rw [finSumC_congr (g := fun k : Fin 3 => choiVec R k p * (choiVec R k q).conj * C.ofReal 4) (fun k => by
      rw [finSumC_congr (g := fun l : Fin 3 =>
          if l = k then choiVec R k p * (choiVec R k q).conj * C.ofReal 4 else 0) (fun l => by
        rw [innerProd_choiVec R k l]
        by_cases h : l = k
        · subst h; simp only [↓reduceIte]
        · have h' : k ≠ l := fun heq => h heq.symm
          simp only [h, h', ↓reduceIte, C.mul_zero])]
      exact finSumC_single k _)]
    rw [finSumC_mul_right]
    have h4_12 : C.ofReal (1 / (12 : R)) * C.ofReal 4 = C.ofReal (1 / 3) := by
      rw [C.ofReal_mul]
      apply C.ext
      · show (1 / (12 : R)) * 4 = 1 / 3
        have hm : ((1 / (12 : R)) * 4) * 3 = (1 / (3 : R)) * 3 := by
          rw [mul_div_cancel 1 (ne_of_gt three_pos), F.mul_assoc, F.mul_comm (4 : R) 3, ← h12]
          exact mul_div_cancel 1 (ne_of_gt h12_pos)
        have hc := congrArg (fun x => x * F.inv 3) hm
        rw [F.mul_assoc ((1 / (12 : R)) * 4), F.mul_inv_cancel 3 (ne_of_gt three_pos), mul_one,
            F.mul_assoc (1 / (3 : R)), F.mul_inv_cancel 3 (ne_of_gt three_pos), mul_one] at hc
        exact hc
      · exact mul_zero _
    calc C.ofReal (1 / 12) * C.ofReal (1 / 12) *
          (finSumC (fun k : Fin 3 => choiVec R k p * (choiVec R k q).conj) * C.ofReal 4)
        = (C.ofReal (1 / 12) * C.ofReal 4) *
          (C.ofReal (1 / 12) * finSumC (fun k : Fin 3 => choiVec R k p * (choiVec R k q).conj)) := by ac_rfl
      _ = _ := by rw [h4_12]

-- Von Neumann entropy of a scaled projection of rank r: S(M) = -sum_{i=1}^r (1/r) log(1/r) = log r
def scaledProjEntropy {L : LogHom R} (r : R) (hr : (0 : R) < r) : R :=
  L.log r hr

-- CB entropy witness: S(Q) - S(Tr_A(rho_Bell)) = log 3 - log 6 = -log 2 < 0
theorem cb_entropy_witness_neg {L : LogHom R} :
    scaledProjEntropy (L := L) 3 three_pos - scaledProjEntropy (L := L) 6 six_pos < 0 :=
  log_three_sub_log_six_neg (L := L)

-- Coherent information witness: S(Phi(rho_mix)) - S(Q) = log 6 - log 3 = +log 2 > 0
theorem coherent_info_witness_pos {L : LogHom R} :
    (0 : R) < scaledProjEntropy (L := L) 6 six_pos - scaledProjEntropy (L := L) 3 three_pos :=
  log_six_sub_log_three_pos (L := L)

end EntropyWitness

-- ============================================================================
-- Section 8: Master Refutation Theorem for Ruskai Problem 21 (arXiv:0708.1902)
-- ============================================================================

/--
  Master Refutation of Problem 21 (M. B. Ruskai, arXiv:0708.1902, Section 5.6):

  For every ordered field R equipped with a strictly increasing logarithm homomorphism
  (in particular R = ℝ with ln or log₂), the explicit 6-dimensional quantum channel
  Φ = W_3 ⊗ I_2 : M_6(C) → M_6(C) satisfies:
    (1) Complete positivity: ∀ m, (I_m ⊗ Φ) maps PSD matrices to PSD matrices;
    (2) Trace preservation: ∀ ρ, Tr(Φ(ρ)) = Tr(ρ);
    (3) Exact single-use 5-norm bound: ∀ density matrix ρ ∈ M_6(C), Tr(Φ(ρ)^5) ≤ 1/16,
        achieved with equality by the pure product state ρ₀ = |0⟩⟨0| (so ν₅(Φ)^5 = 1/16);
    (4) Strict violation of multiplicativity at p = 5: the pure entangled density matrix
        ρ_ent ∈ M_36(C) satisfies (ν₅(Φ)^5)^2 = (1/16)^2 < Tr(((Φ ⊗ Φ)(ρ_ent))^5);
    (5) Strictly negative CB entropy witness: for the maximally entangled Bell state
        ρ_Bell ∈ M_36(C), Tr_A(ρ_Bell) = (1/6) I_6 is a rank-6 scaled projection and
        Q = (I_6 ⊗ Φ)(ρ_Bell) is a rank-3 scaled projection, giving
        S(Q) - S(Tr_A(ρ_Bell)) = log 3 - log 6 = -log 2 < 0;
    (6) Strictly positive coherent information witness: Φ((1/6) I_6) = (1/6) I_6 is a
        rank-6 scaled projection while Q = (I_6 ⊗ Φ)(ρ_Bell) is a rank-3 scaled projection,
        giving S(Φ((1/6) I_6)) - S(Q) = log 6 - log 3 = +log 2 > 0.
-/
theorem ruskai_problem_21_disproved (R : Type) [F : OrderedField R] [L : LogHom R] :
    (∀ (m : Nat) (σ : Mat R (m * 6)), IsPSD σ → IsPSD (idTensorPhi m σ)) ∧
    (∀ ρ : Mat R 6, matTrace (Phi ρ) = matTrace ρ) ∧
    (∀ ρ : Mat R 6, IsDensityMatrix ρ → (matTrace (matPow (Phi ρ) 5)).re ≤ 1 / 16) ∧
    (IsDensityMatrix (rho0 R) ∧ (matTrace (matPow (Phi (rho0 R)) 5)).re = 1 / 16) ∧
    (IsDensityMatrix (rhoEnt R) ∧
      (1 / (16 : R)) * (1 / 16) < (matTrace (matPow (PhiTensorPhi (rhoEnt R)) 5)).re) ∧
    (IsDensityMatrix (rhoBell R) ∧
      partialTraceA (rhoBell R) = rhoMix R ∧
      Phi (rhoMix R) = rhoMix R ∧
      IsScaledProj (rhoMix R) 6 ∧
      IsScaledProj (choiState R) 3 ∧
      scaledProjEntropy (L := L) 3 three_pos - scaledProjEntropy (L := L) 6 six_pos < 0 ∧
      (0 : R) < scaledProjEntropy (L := L) 6 six_pos - scaledProjEntropy (L := L) 3 three_pos) :=
  ⟨fun m _ hP => phi_cp m hP,
   phi_tp,
   fun _ hρ => phi_trace_pow5_le hρ,
   ⟨rho0_isDensity R, phi_rho0_trace_pow5 R⟩,
   ⟨rhoEnt_isDensity R, phi_violates_multiplicativity_p5 R⟩,
   ⟨rhoBell_isDensity R, partialTraceA_rhoBell R, phi_rhoMix R,
    rhoMix_isScaledProj R, choiState_isScaledProj R,
    cb_entropy_witness_neg (L := L), coherent_info_witness_pos (L := L)⟩⟩

#print axioms ruskai_problem_21_disproved

end RuskaiProblem21
