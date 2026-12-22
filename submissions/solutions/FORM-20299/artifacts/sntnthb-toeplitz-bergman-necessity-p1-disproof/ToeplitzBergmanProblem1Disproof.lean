/-
  Perälä–Taskinen–Virtanen (2011), NYJM 17a, pp. 147–164, Problem 1 (Necessity Question):
  "We in particular ask, if (2.10) is also a necessary condition for the boundedness
   of T_a : A^p → A^p, 1 < p < ∞, say, for a ∈ L^1."

  Complete Negative Resolution (Disproof via Explicit Counterexample).
  Standalone pure Lean 4 (v4.36.0, Init-only, zero imports, complete proofs, standard axioms only).
-/

namespace BergmanToeplitzProblem1

/-! ## Section 1: Exact Rational Numbers `Q` -/

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRep.equiv (a b : QRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRep.equiv_refl (a : QRep) : QRep.equiv a a := rfl
theorem QRep.equiv_symm {a b : QRep} (h : QRep.equiv a b) : QRep.equiv b a := h.symm

theorem QRep.equiv_trans {a b c : QRep} (h1 : QRep.equiv a b) (h2 : QRep.equiv b c) :
    QRep.equiv a c := by
  unfold QRep.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := Int.mul_right_comm _ _ _
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := Int.mul_right_comm _ _ _
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance QRep.setoid : Setoid QRep where
  r := QRep.equiv
  iseqv := ⟨QRep.equiv_refl, QRep.equiv_symm, QRep.equiv_trans⟩

def Q : Type := Quotient QRep.setoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk QRep.setoid ⟨n, d, hd⟩
def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance : OfNat Q n where ofNat := Q.ofNat n

theorem Q.sound {a b : QRep} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) :
    (Quotient.mk QRep.setoid a : Q) = Quotient.mk QRep.setoid b :=
  Quotient.sound h

theorem Q.exact {a b : QRep}
    (h : (Quotient.mk QRep.setoid a : Q) = Quotient.mk QRep.setoid b) :
    a.num * (b.den : Int) = b.num * (a.den : Int) :=
  Quotient.exact h

private theorem int_mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

def Q.add : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => Q.mk (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Q.sound
      change (a₁.num * b₁.den + b₁.num * a₁.den) * ((a₂.den * b₂.den : Nat) : Int) =
             (a₂.num * b₂.den + b₂.num * a₂.den) * ((a₁.den * b₁.den : Nat) : Int)
      have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
      have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
      simp only [Int.natCast_mul, Int.add_mul]
      rw [int_mul4_swap a₁.num b₁.den a₂.den b₂.den, ha',
          int_mul4_swap a₂.num a₁.den b₁.den b₂.den, Int.mul_comm (a₁.den : Int) b₂.den,
          int_mul4_swap a₂.num b₁.den b₂.den a₁.den, Int.mul_comm (b₁.den : Int) a₁.den]
      rw [Int.mul_comm (a₂.den : Int) b₂.den,
          int_mul4_swap b₁.num a₁.den b₂.den a₂.den, hb',
          int_mul4_swap b₂.num b₁.den a₁.den a₂.den, Int.mul_comm (b₁.den : Int) a₂.den,
          int_mul4_swap b₂.num a₂.den a₁.den b₁.den])

def Q.neg : Q → Q :=
  Quotient.lift
    (fun a => Q.mk (-a.num) a.den a.den_pos)
    (fun a₁ a₂ ha => by
      apply Q.sound
      change (-a₁.num) * (a₂.den : Int) = (-a₂.num) * (a₁.den : Int)
      have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
      rw [Int.neg_mul, Int.neg_mul, ha'])

def Q.sub (x y : Q) : Q := Q.add x (Q.neg y)

def Q.mul : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => Q.mk (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Q.sound
      change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
             (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
      have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
      have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
      simp only [Int.natCast_mul]
      rw [int_mul4_swap a₁.num b₁.num a₂.den b₂.den, ha', hb',
          int_mul4_swap a₂.num a₁.den b₂.num b₁.den])

def Q.inv : Q → Q :=
  Quotient.lift
    (fun a =>
      if h : a.num > 0 then Q.mk (a.den : Int) a.num.toNat (by omega)
      else if h2 : a.num < 0 then Q.mk (-(a.den : Int)) (-a.num).toNat (by omega)
      else Q.ofNat 0)
    (fun a₁ a₂ ha => by
      have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
      have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
      have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
      by_cases h1 : a₁.num > 0
      · have h2 : a₂.num > 0 := by
          have hp : a₁.num * a₂.den > 0 := Int.mul_pos h1 hd2
          rw [ha'] at hp
          exact Classical.byContradiction fun hle => by
            have hle' : a₂.num ≤ 0 := by omega
            have hnp : a₂.num * a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle' (by omega)
            omega
        simp only [h1, h2, dite_true]
        apply Q.sound
        change (a₁.den : Int) * (a₂.num.toNat : Int) = (a₂.den : Int) * (a₁.num.toNat : Int)
        have e1 : (a₁.num.toNat : Int) = a₁.num := by omega
        have e2 : (a₂.num.toNat : Int) = a₂.num := by omega
        rw [e1, e2, Int.mul_comm (a₁.den : Int) a₂.num, Int.mul_comm (a₂.den : Int) a₁.num, ha']
      · by_cases h1n : a₁.num < 0
        · have h2 : ¬(a₂.num > 0) := by
            intro hp
            have hpos : a₂.num * a₁.den > 0 := Int.mul_pos hp hd1
            have hneg : a₁.num * a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
            omega
          have h2n : a₂.num < 0 := by
            have hneg : a₁.num * a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
            rw [ha'] at hneg
            exact Classical.byContradiction fun hge => by
              have hge' : a₂.num ≥ 0 := by omega
              have hnn : a₂.num * a₁.den ≥ 0 := Int.mul_nonneg hge' (by omega)
              omega
          simp only [h1, h2, h1n, h2n, dite_false, dite_true]
          apply Q.sound
          change (-(a₁.den : Int)) * ((-a₂.num).toNat : Int) = (-(a₂.den : Int)) * ((-a₁.num).toNat : Int)
          have e1 : ((-a₁.num).toNat : Int) = -a₁.num := by omega
          have e2 : ((-a₂.num).toNat : Int) = -a₂.num := by omega
          rw [e1, e2, Int.neg_mul_neg, Int.neg_mul_neg,
              Int.mul_comm (a₁.den : Int) a₂.num, Int.mul_comm (a₂.den : Int) a₁.num, ha']
        · have hz1 : a₁.num = 0 := by omega
          have hz2 : a₂.num = 0 := by
            rw [hz1, Int.zero_mul] at ha'
            cases Int.mul_eq_zero.mp ha'.symm with
            | inl h => exact h
            | inr h => omega
          simp only [hz1, hz2]
          rfl)

def Q.div (x y : Q) : Q := Q.mul x (Q.inv y)

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Div Q := ⟨Q.div⟩

def Q.pow (x : Q) : Nat → Q
  | 0 => 1
  | n + 1 => x * Q.pow x n

instance : HPow Q Nat Q := ⟨Q.pow⟩

def Q.le : Q → Q → Prop :=
  Quotient.lift₂
    (fun a b => a.num * (b.den : Int) ≤ b.num * (a.den : Int))
    (fun a₁ b₁ a₂ b₂ ha hb => by
      apply propext
      have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
      have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
      have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
      have hd2 : (0 : Int) < b₁.den := by have := b₁.den_pos; omega
      have hd3 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
      have hd4 : (0 : Int) < b₂.den := by have := b₂.den_pos; omega
      have hpos1 : (0 : Int) < (a₂.den : Int) * b₂.den := Int.mul_pos hd3 hd4
      have hpos2 : (0 : Int) < (a₁.den : Int) * b₁.den := Int.mul_pos hd1 hd2
      have lhs_eq : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
        rw [int_mul4_swap a₁.num b₁.den a₂.den b₂.den, ha',
            int_mul4_swap a₂.num a₁.den b₁.den b₂.den, Int.mul_comm (a₁.den : Int) b₂.den,
            int_mul4_swap a₂.num b₁.den b₂.den a₁.den, Int.mul_comm (b₁.den : Int) a₁.den]
      have rhs_eq : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        rw [Int.mul_comm (a₂.den : Int) b₂.den,
            int_mul4_swap b₁.num a₁.den b₂.den a₂.den, hb',
            int_mul4_swap b₂.num b₁.den a₁.den a₂.den, Int.mul_comm (b₁.den : Int) a₂.den,
            int_mul4_swap b₂.num a₂.den a₁.den b₁.den]
      constructor
      · intro h
        have h1 := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ a₂.den * b₂.den)
        rw [lhs_eq, rhs_eq] at h1
        exact Int.le_of_mul_le_mul_right h1 hpos2
      · intro h
        have h1 := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ a₁.den * b₁.den)
        rw [← lhs_eq, ← rhs_eq] at h1
        exact Int.le_of_mul_le_mul_right h1 hpos1)

def Q.lt (x y : Q) : Prop := Q.le x y ∧ x ≠ y

instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

/-! ### Section 1b: Ordered Field Lemmas for `Q` -/

theorem Q.add_comm (x y : Q) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => by
    apply Q.sound
    change (a.num * b.den + b.num * a.den) * ((b.den * a.den : Nat) : Int) =
           (b.num * a.den + a.num * b.den) * ((a.den * b.den : Nat) : Int)
    rw [Int.add_comm (a.num * b.den), Nat.mul_comm b.den a.den]

theorem Q.add_assoc (x y z : Q) : (x + y) + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun a b c => by
    apply Q.sound
    change ((a.num * b.den + b.num * a.den) * c.den + c.num * ((a.den * b.den : Nat) : Int)) *
           ((a.den * (b.den * c.den) : Nat) : Int) =
           (a.num * ((b.den * c.den : Nat) : Int) + (b.num * c.den + c.num * b.den) * a.den) *
           (((a.den * b.den) * c.den : Nat) : Int)
    simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc, Int.add_assoc]
    congr 1; congr 1
    · ac_rfl
    · ac_rfl

theorem Q.zero_add (x : Q) : (0 : Q) + x = x :=
  Quotient.inductionOn x fun a => by
    apply Q.sound
    change ((0 : Int) * a.den + a.num * (1 : Nat)) * (a.den : Int) =
           a.num * ((1 * a.den : Nat) : Int)
    simp only [Int.zero_mul, Int.zero_add, Int.natCast_one, Int.mul_one, Nat.one_mul]

theorem Q.add_zero (x : Q) : x + (0 : Q) = x := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_self (x : Q) : x + (-x) = 0 :=
  Quotient.inductionOn x fun a => by
    apply Q.sound
    change (a.num * a.den + (-a.num) * a.den) * (1 : Int) =
           (0 : Int) * ((a.den * a.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem Q.sub_self (x : Q) : x - x = 0 := Q.add_neg_self x

theorem Q.mul_comm (x y : Q) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => by
    apply Q.sound
    change (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
           (b.num * a.num) * ((a.den * b.den : Nat) : Int)
    rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem Q.mul_assoc (x y z : Q) : (x * y) * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun a b c => by
    apply Q.sound
    change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
           (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
    rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem Q.one_mul (x : Q) : (1 : Q) * x = x :=
  Quotient.inductionOn x fun a => by
    apply Q.sound
    change ((1 : Int) * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    rw [Int.one_mul, Nat.one_mul]

theorem Q.mul_one (x : Q) : x * (1 : Q) = x := by rw [Q.mul_comm, Q.one_mul]

theorem Q.zero_mul (x : Q) : (0 : Q) * x = 0 :=
  Quotient.inductionOn x fun a => by
    apply Q.sound
    change ((0 : Int) * a.num) * (1 : Int) = (0 : Int) * ((1 * a.den : Nat) : Int)
    simp only [Int.zero_mul]

theorem Q.mul_zero (x : Q) : x * (0 : Q) = 0 := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.mul_add (x y z : Q) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun a b c => by
    apply Q.sound
    change (a.num * (b.num * c.den + c.num * b.den)) *
           (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
           ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
            (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
           ((a.den * (b.den * c.den) : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl

theorem Q.add_mul (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [Q.mul_comm, Q.mul_add, Q.mul_comm z x, Q.mul_comm z y]

theorem Q.neg_mul (x y : Q) : (-x) * y = -(x * y) :=
  Quotient.inductionOn₂ x y fun a b => by
    apply Q.sound
    change ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
           (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
    rw [Int.neg_mul]

theorem Q.mul_neg (x y : Q) : x * (-y) = -(x * y) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.neg_neg (x : Q) : -(-x) = x :=
  Quotient.inductionOn x fun a => by
    apply Q.sound
    change (-(-a.num)) * (a.den : Int) = a.num * (a.den : Int)
    rw [Int.neg_neg]

theorem Q.sub_eq_add_neg (x y : Q) : x - y = x + (-y) := rfl

theorem Q.mul_sub (x y z : Q) : x * (y - z) = x * y - x * z := by
  rw [Q.sub_eq_add_neg, Q.mul_add, Q.mul_neg, ← Q.sub_eq_add_neg]

theorem Q.sub_mul (x y z : Q) : (x - y) * z = x * z - y * z := by
  rw [Q.sub_eq_add_neg, Q.add_mul, Q.neg_mul, ← Q.sub_eq_add_neg]

theorem Q.mul_inv_self {x : Q} (hx : x ≠ 0) : x * Q.inv x = 1 :=
  Quotient.inductionOn x (fun a ha => by
    have hnz : a.num ≠ 0 := by
      intro h0; apply ha; apply Q.sound
      change a.num * (1 : Int) = (0 : Int) * (a.den : Int)
      rw [h0, Int.zero_mul, Int.zero_mul]
    by_cases hp : a.num > 0
    · change Q.mul (Quotient.mk QRep.setoid a)
        (if h : a.num > 0 then Q.mk (a.den : Int) a.num.toNat (by omega)
         else if h2 : a.num < 0 then Q.mk (-(a.den : Int)) (-a.num).toNat (by omega)
         else Q.ofNat 0) = 1
      simp only [hp, dite_true]
      apply Q.sound
      change (a.num * a.den) * (1 : Int) = (1 : Int) * ((a.den * a.num.toNat : Nat) : Int)
      have e : (a.num.toNat : Int) = a.num := by omega
      rw [Int.natCast_mul, e, Int.mul_one, Int.one_mul, Int.mul_comm]
    · have hn : a.num < 0 := by omega
      have hcond : ¬(a.num > 0) := hp
      change Q.mul (Quotient.mk QRep.setoid a)
        (if h : a.num > 0 then Q.mk (a.den : Int) a.num.toNat (by omega)
         else if h2 : a.num < 0 then Q.mk (-(a.den : Int)) (-a.num).toNat (by omega)
         else Q.ofNat 0) = 1
      simp only [hcond, hn, dite_false, dite_true]
      apply Q.sound
      change (a.num * (-(a.den : Int))) * (1 : Int) = (1 : Int) * ((a.den * (-a.num).toNat : Nat) : Int)
      have e : ((-a.num).toNat : Int) = -a.num := by omega
      rw [Int.natCast_mul, e, Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]) hx

theorem Q.inv_mul_self {x : Q} (hx : x ≠ 0) : Q.inv x * x = 1 := by
  rw [Q.mul_comm, Q.mul_inv_self hx]

theorem Q.div_mul_cancel {x y : Q} (hy : y ≠ 0) : (x / y) * y = x := by
  change (x * Q.inv y) * y = x
  rw [Q.mul_assoc, Q.inv_mul_self hy, Q.mul_one]

theorem Q.mul_div_cancel {x y : Q} (hy : y ≠ 0) : (x * y) / y = x := by
  change (x * y) * Q.inv y = x
  rw [Q.mul_assoc, Q.mul_inv_self hy, Q.mul_one]

theorem Q.ofNat_add (m n : Nat) : Q.ofNat (m + n) = Q.ofNat m + Q.ofNat n := by
  apply Q.sound
  change ((m + n : Nat) : Int) * (1 * 1 : Nat) = ((m : Int) * 1 + (n : Int) * 1) * 1
  omega

theorem Q.ofNat_mul (m n : Nat) : Q.ofNat (m * n) = Q.ofNat m * Q.ofNat n := by
  apply Q.sound
  change ((m * n : Nat) : Int) * (1 * 1 : Nat) = ((m : Int) * (n : Int)) * 1
  simp only [Int.natCast_mul, Nat.mul_one, Int.natCast_one, Int.mul_one]

theorem Q.ofNat_pow (m n : Nat) : Q.ofNat (m ^ n) = (Q.ofNat m) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Q.ofNat_mul, ih]
    change Q.ofNat m ^ n * Q.ofNat m = Q.ofNat m * Q.ofNat m ^ n
    rw [Q.mul_comm]

theorem Q.ofNat_ne_zero {n : Nat} (hn : 0 < n) : Q.ofNat n ≠ 0 := by
  intro h
  have := Q.exact h
  change (n : Int) * (1 : Nat) = (0 : Int) * (1 : Nat) at this
  omega

theorem Q.le_refl (x : Q) : x ≤ x :=
  Quotient.inductionOn x fun _ => Int.le_refl _

theorem Q.le_antisymm {x y : Q} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    apply Q.sound
    exact Int.le_antisymm h1 h2) h1 h2

theorem Q.le_trans {x y z : Q} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  Quotient.inductionOn₃ x y z (fun a b c h1 h2 => by
    change a.num * (c.den : Int) ≤ c.num * (a.den : Int)
    have h1' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := h1
    have h2' : b.num * (c.den : Int) ≤ c.num * (b.den : Int) := h2
    have ha : (0 : Int) < a.den := by have := a.den_pos; omega
    have hb : (0 : Int) < b.den := by have := b.den_pos; omega
    have hc : (0 : Int) < c.den := by have := c.den_pos; omega
    have s1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
      Int.mul_le_mul_of_nonneg_right h1' (by omega)
    have s2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
      Int.mul_le_mul_of_nonneg_right h2' (by omega)
    have s3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
      calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
        _ ≤ (b.num * a.den) * c.den := s1
        _ = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
        _ ≤ (c.num * b.den) * a.den := s2
        _ = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
    exact Int.le_of_mul_le_mul_right s3 hb) h1 h2

theorem Q.le_total (x y : Q) : x ≤ y ∨ y ≤ x :=
  Quotient.inductionOn₂ x y fun _ _ => Int.le_total _ _

theorem Q.lt_iff {x y : Q} : x < y ↔ x ≤ y ∧ x ≠ y := Iff.rfl

theorem Q.lt_of_le_of_lt {x y z : Q} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨Q.le_trans h1 h2.1, fun h => h2.2 (Q.le_antisymm h2.1 (h ▸ h1))⟩

theorem Q.lt_of_lt_of_le {x y z : Q} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨Q.le_trans h1.1 h2, fun h => h1.2 (Q.le_antisymm h1.1 (h ▸ h2))⟩

theorem Q.lt_trans {x y z : Q} (h1 : x < y) (h2 : y < z) : x < z :=
  Q.lt_of_lt_of_le h1 h2.1

theorem Q.not_lt_of_le {x y : Q} (h : y ≤ x) : ¬(x < y) :=
  fun hlt => hlt.2 (Q.le_antisymm hlt.1 h)

theorem Q.add_le_add_right {x y : Q} (h : x ≤ y) (z : Q) : x + z ≤ y + z :=
  Quotient.inductionOn₃ x y z (fun a b c h => by
    change (a.num * c.den + c.num * a.den) * ((b.den * c.den : Nat) : Int) ≤
           (b.num * c.den + c.num * b.den) * ((a.den * c.den : Nat) : Int)
    have h' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := h
    have hc : (0 : Int) ≤ (c.den : Int) * c.den := Int.mul_nonneg (by omega) (by omega)
    have hm : (a.num * b.den) * (c.den * c.den) ≤ (b.num * a.den) * (c.den * c.den) :=
      Int.mul_le_mul_of_nonneg_right h' hc
    simp only [Int.natCast_mul, Int.add_mul]
    have e1 : a.num * c.den * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) :=
      int_mul4_swap a.num c.den b.den c.den
    have e2 : b.num * c.den * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) :=
      int_mul4_swap b.num c.den a.den c.den
    have e3 : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by ac_rfl
    rw [e1, e2, e3]
    exact Int.add_le_add_right hm _) h

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Q.le_trans (Q.add_le_add_right h1 c) (by rw [Q.add_comm b c, Q.add_comm b d]; exact Q.add_le_add_right h2 b)

theorem Q.sub_nonneg_iff {x y : Q} : (0 : Q) ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have := Q.add_le_add_right h y
    rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-y) y, Q.add_neg_self, Q.add_zero] at this
    exact this
  · intro h
    have := Q.add_le_add_right h (-y)
    rw [Q.add_neg_self] at this
    exact this

theorem Q.mul_le_mul_of_nonneg_right {x y z : Q} (h : x ≤ y) (hz : (0 : Q) ≤ z) : x * z ≤ y * z :=
  Quotient.inductionOn₃ x y z (fun a b c h hz => by
    change (a.num * c.num) * ((b.den * c.den : Nat) : Int) ≤
           (b.num * c.num) * ((a.den * c.den : Nat) : Int)
    have h' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := h
    have hz' : (0 : Int) * (c.den : Int) ≤ c.num * (1 : Nat) := hz
    have hcn : (0 : Int) ≤ c.num := by omega
    have hcd : (0 : Int) ≤ c.den := by omega
    have hcm : (0 : Int) ≤ c.num * c.den := Int.mul_nonneg hcn hcd
    simp only [Int.natCast_mul]
    rw [int_mul4_swap a.num c.num b.den c.den, int_mul4_swap b.num c.num a.den c.den]
    exact Int.mul_le_mul_of_nonneg_right h' hcm) h hz

theorem Q.mul_le_mul_of_nonneg_left {x y z : Q} (h : x ≤ y) (hz : (0 : Q) ≤ z) : z * x ≤ z * y := by
  rw [Q.mul_comm z x, Q.mul_comm z y]
  exact Q.mul_le_mul_of_nonneg_right h hz

theorem Q.mul_nonneg {x y : Q} (hx : (0 : Q) ≤ x) (hy : (0 : Q) ≤ y) : (0 : Q) ≤ x * y := by
  have := Q.mul_le_mul_of_nonneg_right hx hy
  rwa [Q.zero_mul] at this

theorem Q.mul_pos {x y : Q} (hx : (0 : Q) < x) (hy : (0 : Q) < y) : (0 : Q) < x * y := by
  refine ⟨Q.mul_nonneg hx.1 hy.1, ?_⟩
  intro h
  have h1 : x * (y * Q.inv y) = 0 * Q.inv y := by rw [← Q.mul_assoc, ← h]
  rw [Q.mul_inv_self hy.2.symm, Q.mul_one, Q.zero_mul] at h1
  exact hx.2 h1.symm

theorem Q.inv_pos {x : Q} (hx : (0 : Q) < x) : (0 : Q) < Q.inv x := by
  cases Q.le_total 0 (Q.inv x) with
  | inl hle =>
    refine ⟨hle, fun h0 => ?_⟩
    have h1 := Q.mul_inv_self hx.2.symm
    rw [← h0, Q.mul_zero] at h1
    have h01 : (0 : Q) ≠ 1 := by
      intro heq; have := Q.exact heq; change (0 : Int) * 1 = (1 : Int) * 1 at this; omega
    exact h01 h1
  | inr hge =>
    have hmul := Q.mul_le_mul_of_nonneg_left hge hx.1
    rw [Q.mul_inv_self hx.2.symm, Q.mul_zero] at hmul
    have : (1 : Int) * 1 ≤ (0 : Int) * 1 := hmul
    omega

theorem Q.div_nonneg {x y : Q} (hx : (0 : Q) ≤ x) (hy : (0 : Q) < y) : (0 : Q) ≤ x / y :=
  Q.mul_nonneg hx (Q.inv_pos hy).1

theorem Q.div_pos {x y : Q} (hx : (0 : Q) < x) (hy : (0 : Q) < y) : (0 : Q) < x / y :=
  Q.mul_pos hx (Q.inv_pos hy)

theorem Q.le_div_iff {x y z : Q} (hz : (0 : Q) < z) : x ≤ y / z ↔ x * z ≤ y := by
  constructor
  · intro h
    have := Q.mul_le_mul_of_nonneg_right h hz.1
    rwa [Q.div_mul_cancel hz.2.symm] at this
  · intro h
    have := Q.mul_le_mul_of_nonneg_right h (Q.inv_pos hz).1
    change (x * z) * Q.inv z ≤ y / z at this
    rwa [Q.mul_assoc, Q.mul_inv_self hz.2.symm, Q.mul_one] at this

theorem Q.div_le_iff {x y z : Q} (hz : (0 : Q) < z) : x / z ≤ y ↔ x ≤ y * z := by
  constructor
  · intro h
    have := Q.mul_le_mul_of_nonneg_right h hz.1
    rwa [Q.div_mul_cancel hz.2.symm] at this
  · intro h
    have := Q.mul_le_mul_of_nonneg_right h (Q.inv_pos hz).1
    change x / z ≤ (y * z) * Q.inv z at this
    rwa [Q.mul_assoc, Q.mul_inv_self hz.2.symm, Q.mul_one] at this

theorem Q.pow_nonneg {x : Q} (hx : (0 : Q) ≤ x) (n : Nat) : (0 : Q) ≤ x ^ n := by
  induction n with
  | zero => change (0 : Int) * (1 : Nat) ≤ (1 : Int) * (1 : Nat); omega
  | succ n ih => exact Q.mul_nonneg hx ih

theorem Q.pow_pos {x : Q} (hx : (0 : Q) < x) (n : Nat) : (0 : Q) < x ^ n := by
  induction n with
  | zero =>
    refine ⟨by change (0 : Int) * 1 ≤ (1 : Int) * 1; omega, fun h => ?_⟩
    have := Q.exact h; change (0 : Int) * 1 = (1 : Int) * 1 at this; omega
  | succ n ih => exact Q.mul_pos hx ih

theorem Q.pow_le_pow {x y : Q} (hx : (0 : Q) ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact Q.le_refl 1
  | succ n ih =>
    have hy : (0 : Q) ≤ y := Q.le_trans hx hxy
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hxy (Q.pow_nonneg hx n))
                     (Q.mul_le_mul_of_nonneg_left ih hy)

theorem Q.mul_pow (x y : Q) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => change (1 : Q) = (1 : Q) * 1; rw [Q.one_mul]
  | succ n ih =>
    change (x * y) * (x * y) ^ n = (x * x ^ n) * (y * y ^ n)
    rw [ih, Q.mul_assoc, Q.mul_assoc]
    congr 1
    rw [← Q.mul_assoc y, Q.mul_comm y (x ^ n), Q.mul_assoc]

theorem Q.pow_add (x : Q) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction m with
  | zero => rw [Nat.zero_add]; change x ^ n = 1 * x ^ n; rw [Q.one_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    change x * x ^ (m + n) = (x * x ^ m) * x ^ n
    rw [ih, Q.mul_assoc]

theorem Q.pow_mul (x : Q) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [Nat.mul_succ, Q.pow_add, ih]
    change (x ^ m) ^ n * x ^ m = x ^ m * (x ^ m) ^ n
    rw [Q.mul_comm]

theorem Q.ofNat_le {m n : Nat} (h : m ≤ n) : Q.ofNat m ≤ Q.ofNat n := by
  change (m : Int) * (1 : Nat) ≤ (n : Int) * (1 : Nat)
  omega

theorem Q.ofNat_lt {m n : Nat} (h : m < n) : Q.ofNat m < Q.ofNat n := by
  refine ⟨Q.ofNat_le (Nat.le_of_lt h), fun heq => ?_⟩
  have := Q.exact heq
  change (m : Int) * (1 : Nat) = (n : Int) * (1 : Nat) at this
  omega

theorem Q.sq_nonneg (x : Q) : (0 : Q) ≤ x * x := by
  cases Q.le_total 0 x with
  | inl h => exact Q.mul_nonneg h h
  | inr h =>
    have hn : (0 : Q) ≤ -x := by
      have := Q.add_le_add_right h (-x)
      rwa [Q.add_neg_self, Q.zero_add] at this
    have := Q.mul_nonneg hn hn
    rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this

theorem Q.zero_le_ofNat (n : Nat) : (0 : Q) ≤ Q.ofNat n := Q.ofNat_le (Nat.zero_le n)
theorem Q.zero_lt_ofNat {n : Nat} (hn : 0 < n) : (0 : Q) < Q.ofNat n := Q.ofNat_lt hn
theorem Q.zero_lt_one : (0 : Q) < 1 := Q.zero_lt_ofNat (Nat.zero_lt_one)
theorem Q.zero_lt_two : (0 : Q) < 2 := Q.zero_lt_ofNat (by decide)
theorem Q.zero_lt_three : (0 : Q) < 3 := Q.zero_lt_ofNat (by decide)
theorem Q.zero_lt_four : (0 : Q) < 4 := Q.zero_lt_ofNat (by decide)
theorem Q.zero_le_one : (0 : Q) ≤ 1 := Q.zero_le_ofNat 1

theorem Q.le_add_of_nonneg_right {x y : Q} (hy : (0 : Q) ≤ y) : x ≤ x + y := by
  have := Q.add_le_add_right hy x
  rwa [Q.zero_add, Q.add_comm y x] at this

theorem Q.sub_le_self {x y : Q} (hy : (0 : Q) ≤ y) : x - y ≤ x := by
  have := Q.add_le_add_right hy (x - y)
  rw [Q.zero_add, Q.add_comm y (x - y), Q.sub_eq_add_neg, Q.add_assoc,
      Q.add_comm (-y) y, Q.add_neg_self, Q.add_zero] at this
  exact this

theorem Q.div_one (x : Q) : x / 1 = x := by
  have hne : (1 : Q) ≠ 0 := Q.zero_lt_one.2.symm
  have := Q.mul_div_cancel (x := x) hne
  rwa [Q.mul_one] at this

theorem Q.two_pow_eq (n : Nat) : (2 : Q) ^ n = Q.ofNat (2 ^ n) := (Q.ofNat_pow 2 n).symm

theorem Q.one_le_two_pow (n : Nat) : (1 : Q) ≤ (2 : Q) ^ n := by
  rw [Q.two_pow_eq]
  exact Q.ofNat_le (Nat.pow_pos (by decide : 0 < 2))

theorem Q.neg_add (x y : Q) : -(x + y) = -x + -y := by
  have h0 : (x + y) + (-x + -y) = 0 := by
    rw [Q.add_assoc, ← Q.add_assoc y (-x), Q.add_comm y (-x), Q.add_assoc (-x),
        Q.add_neg_self, Q.add_zero, Q.add_neg_self]
  have h2 := congrArg (fun t => -(x + y) + t) h0
  rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-(x + y)), Q.add_neg_self, Q.zero_add] at h2
  exact h2.symm

/-! ## Section 2: Fundamental Rational & Combinatorial Inequalities -/

def qSum : (Nat → Q) → Nat → Q
  | _, 0 => 0
  | f, n + 1 => qSum f n + f n

theorem qSum_le {f g : Nat → Q} (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    qSum f n ≤ qSum g n := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ n ih =>
    exact Q.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem qSum_nonneg {f : Nat → Q} (n : Nat) (h : ∀ i, i < n → (0 : Q) ≤ f i) :
    (0 : Q) ≤ qSum f n := by
  induction n with
  | zero => exact Q.le_refl 0
  | succ n ih =>
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 := h n (Nat.lt_succ_self n)
    have := Q.add_le_add h1 h2
    rwa [Q.zero_add] at this

theorem qSum_mul_left (c : Q) (f : Nat → Q) (n : Nat) :
    qSum (fun i => c * f i) n = c * qSum f n := by
  induction n with
  | zero => change (0 : Q) = c * 0; rw [Q.mul_zero]
  | succ n ih =>
    change qSum (fun i => c * f i) n + c * f n = c * (qSum f n + f n)
    rw [ih, Q.mul_add]

theorem qSum_add (f g : Nat → Q) (n : Nat) :
    qSum (fun i => f i + g i) n = qSum f n + qSum g n := by
  induction n with
  | zero => change (0 : Q) = 0 + 0; rw [Q.zero_add]
  | succ n ih =>
    change qSum (fun i => f i + g i) n + (f n + g n) = (qSum f n + f n) + (qSum g n + g n)
    rw [ih, Q.add_assoc, Q.add_assoc]
    congr 1
    rw [← Q.add_assoc (qSum g n), Q.add_comm (qSum g n) (f n), Q.add_assoc]

theorem qSum_succ_shift (f : Nat → Q) (m : Nat) :
    qSum f (m + 1) = f 0 + qSum (fun i => f (i + 1)) m := by
  induction m with
  | zero => change 0 + f 0 = f 0 + 0; rw [Q.zero_add, Q.add_zero]
  | succ m ihm =>
    change qSum f (m + 1) + f (m + 1) = f 0 + (qSum (fun i => f (i + 1)) m + f (m + 1))
    rw [ihm, Q.add_assoc]

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_gt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change natChoose n k + natChoose n (k + 1) = 0
      rw [ih (by omega), ih (by omega)]

theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change natChoose n n + natChoose n (n + 1) = 1
    rw [ih, natChoose_gt (Nat.lt_succ_self n)]

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem natChoose_mul_succ (a b : Nat) :
    natChoose (a + 1) (b + 1) * (b + 1) = (a + 1) * natChoose a b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => decide
    | succ b => simp [natChoose]
  | succ a iha =>
    cases b with
    | zero =>
      have h1 : ∀ m, natChoose m 1 = m := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          change natChoose m 0 + natChoose m 1 = m + 1
          rw [ihm, natChoose]
          omega
      rw [h1 (a + 2), natChoose, Nat.mul_one]
    | succ b =>
      change (natChoose (a + 1) (b + 1) + natChoose (a + 1) (b + 2)) * (b + 2) =
             (a + 2) * natChoose (a + 1) (b + 1)
      have e1 : natChoose (a + 1) (b + 1) * (b + 1) = (a + 1) * natChoose a b := iha b
      have e2 : natChoose (a + 1) (b + 2) * (b + 2) = (a + 1) * natChoose a (b + 1) := iha (b + 1)
      have h3 : natChoose (a + 1) (b + 1) = natChoose a b + natChoose a (b + 1) := rfl
      rw [Nat.add_mul, e2, Nat.mul_succ, e1]
      calc (a + 1) * natChoose a b + natChoose (a + 1) (b + 1) + (a + 1) * natChoose a (b + 1)
          = (a + 1) * (natChoose a b + natChoose a (b + 1)) + natChoose (a + 1) (b + 1) := by
              rw [Nat.mul_add]; omega
        _ = (a + 1) * natChoose (a + 1) (b + 1) + natChoose (a + 1) (b + 1) := by rw [← h3]
        _ = (a + 2) * natChoose (a + 1) (b + 1) := by
              have h2 : a + 2 = (a + 1) + 1 := by omega
              rw [h2, Nat.add_mul, Nat.add_mul, Nat.one_mul]
              rw [Nat.add_mul, Nat.one_mul]

theorem natChoose_mul_fact_le_pow (n k : Nat) : natChoose n k * natFact k ≤ n ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [natChoose]
  | succ n ih =>
    cases k with
    | zero => simp [natChoose, natFact]
    | succ k =>
      have hstep : natChoose (n + 1) (k + 1) * natFact (k + 1) =
                   (n + 1) * (natChoose n k * natFact k) := by
        change natChoose (n + 1) (k + 1) * ((k + 1) * natFact k) = (n + 1) * (natChoose n k * natFact k)
        rw [← Nat.mul_assoc, natChoose_mul_succ n k, Nat.mul_assoc]
      rw [hstep, Nat.pow_succ, Nat.mul_comm ((n + 1) ^ k)]
      exact Nat.mul_le_mul_left (n + 1) (Nat.le_trans (ih k) (Nat.pow_le_pow_left (Nat.le_succ n) k))

theorem pow2_le_fact (k : Nat) : 2 ^ k ≤ natFact (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    change 2 * 2 ^ k ≤ (k + 2) * natFact (k + 1)
    exact Nat.mul_le_mul (by omega) ih

theorem bernoulli_ge {x : Q} (hx : (0 : Q) ≤ x) (n : Nat) :
    (1 : Q) + Q.ofNat n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero =>
    change (1 : Q) + 0 * x ≤ 1
    rw [Q.zero_mul, Q.add_zero]
    exact Q.le_refl 1
  | succ n ih =>
    have h1x : (0 : Q) ≤ 1 + x := Q.le_trans Q.zero_le_one (Q.le_add_of_nonneg_right hx)
    have hmul := Q.mul_le_mul_of_nonneg_left ih h1x
    have hnx : (0 : Q) ≤ Q.ofNat n * (x * x) := Q.mul_nonneg (Q.zero_le_ofNat n) (Q.sq_nonneg x)
    have hexp : (1 + x) * (1 + Q.ofNat n * x) = (1 + Q.ofNat (n + 1) * x) + Q.ofNat n * (x * x) := by
      rw [Q.ofNat_add, Q.add_mul, Q.add_mul, Q.one_mul, Q.mul_add, Q.mul_one]
      change (1 + Q.ofNat n * x) + (x + x * (Q.ofNat n * x)) =
             (1 + (Q.ofNat n * x + 1 * x)) + Q.ofNat n * (x * x)
      rw [Q.one_mul, Q.mul_comm x (Q.ofNat n * x), Q.mul_assoc, Q.add_assoc, Q.add_assoc]
      congr 1
      rw [Q.add_assoc]
    have hle : 1 + Q.ofNat (n + 1) * x ≤ (1 + x) * (1 + Q.ofNat n * x) := by
      rw [hexp]
      exact Q.le_add_of_nonneg_right hnx
    exact Q.le_trans hle hmul

theorem binomial_expand (a b : Q) (n : Nat) :
    (a + b) ^ n = qSum (fun k => Q.ofNat (natChoose n k) * a ^ k * b ^ (n - k)) (n + 1) := by
  induction n with
  | zero =>
    change (1 : Q) = 0 + (1 : Q) * 1 * 1
    rw [Q.zero_add, Q.one_mul, Q.one_mul]
  | succ n ih =>
    change (a + b) * (a + b) ^ n =
      qSum (fun k => Q.ofNat (natChoose (n + 1) k) * a ^ k * b ^ (n + 1 - k)) (n + 2)
    rw [ih, Q.add_mul, ← qSum_mul_left, ← qSum_mul_left]
    rw [qSum_succ_shift (fun k => b * (Q.ofNat (natChoose n k) * a ^ k * b ^ (n - k))) n]
    rw [qSum_succ_shift (fun k => Q.ofNat (natChoose (n + 1) k) * a ^ k * b ^ (n + 1 - k)) (n + 1)]
    have h0 : b * (Q.ofNat (natChoose n 0) * a ^ 0 * b ^ (n - 0)) =
              Q.ofNat (natChoose (n + 1) 0) * a ^ 0 * b ^ (n + 1 - 0) := by
      simp only [natChoose, Nat.sub_zero]
      change b * (1 * 1 * b ^ n) = 1 * 1 * (b * b ^ n)
      rw [Q.one_mul, Q.one_mul, Q.one_mul]
    have htop : a * (Q.ofNat (natChoose n n) * a ^ n * b ^ (n - n)) =
                Q.ofNat (natChoose (n + 1) (n + 1)) * a ^ (n + 1) * b ^ (n + 1 - (n + 1)) := by
      rw [natChoose_self, natChoose_self, Nat.sub_self, Nat.sub_self]
      change a * (1 * a ^ n * 1) = 1 * (a * a ^ n) * 1
      rw [Q.one_mul, Q.mul_one, Q.one_mul, Q.mul_one]
    have hmid : qSum (fun k => a * (Q.ofNat (natChoose n k) * a ^ k * b ^ (n - k))) n +
                qSum (fun i => b * (Q.ofNat (natChoose n (i + 1)) * a ^ (i + 1) * b ^ (n - (i + 1)))) n =
                qSum (fun i => Q.ofNat (natChoose (n + 1) (i + 1)) * a ^ (i + 1) * b ^ (n + 1 - (i + 1))) n := by
      rw [← qSum_add]
      have hcongr : ∀ m, (∀ i, i < m →
          a * (Q.ofNat (natChoose n i) * a ^ i * b ^ (n - i)) +
          b * (Q.ofNat (natChoose n (i + 1)) * a ^ (i + 1) * b ^ (n - (i + 1))) =
          Q.ofNat (natChoose (n + 1) (i + 1)) * a ^ (i + 1) * b ^ (n + 1 - (i + 1))) →
          qSum (fun i => a * (Q.ofNat (natChoose n i) * a ^ i * b ^ (n - i)) +
                         b * (Q.ofNat (natChoose n (i + 1)) * a ^ (i + 1) * b ^ (n - (i + 1)))) m =
          qSum (fun i => Q.ofNat (natChoose (n + 1) (i + 1)) * a ^ (i + 1) * b ^ (n + 1 - (i + 1))) m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro h
          change qSum _ m + _ = qSum _ m + _
          dsimp only
          rw [ihm (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]
      apply hcongr n
      intro i hi
      have hsub1 : n + 1 - (i + 1) = n - i := by omega
      have hsub2 : n - i = (n - (i + 1)) + 1 := by omega
      rw [hsub1]
      change a * (Q.ofNat (natChoose n i) * a ^ i * b ^ (n - i)) +
             b * (Q.ofNat (natChoose n (i + 1)) * a ^ (i + 1) * b ^ (n - (i + 1))) =
             Q.ofNat (natChoose n i + natChoose n (i + 1)) * a ^ (i + 1) * b ^ (n - i)
      rw [Q.ofNat_add, Q.add_mul, Q.add_mul]
      congr 1
      · change a * (Q.ofNat (natChoose n i) * a ^ i * b ^ (n - i)) =
               Q.ofNat (natChoose n i) * (a * a ^ i) * b ^ (n - i)
        rw [← Q.mul_assoc a, ← Q.mul_assoc a, Q.mul_comm a (Q.ofNat (natChoose n i)),
            Q.mul_assoc (Q.ofNat (natChoose n i))]
      · rw [hsub2]
        change b * (Q.ofNat (natChoose n (i + 1)) * a ^ (i + 1) * b ^ (n - (i + 1))) =
               Q.ofNat (natChoose n (i + 1)) * a ^ (i + 1) * (b * b ^ (n - (i + 1)))
        rw [← Q.mul_assoc b, Q.mul_comm b (Q.ofNat (natChoose n (i + 1)) * a ^ (i + 1)), Q.mul_assoc]
    change (qSum (fun k => a * (Q.ofNat (natChoose n k) * a ^ k * b ^ (n - k))) n +
            a * (Q.ofNat (natChoose n n) * a ^ n * b ^ (n - n))) +
           (b * (Q.ofNat (natChoose n 0) * a ^ 0 * b ^ (n - 0)) +
            qSum (fun i => b * (Q.ofNat (natChoose n (i + 1)) * a ^ (i + 1) * b ^ (n - (i + 1)))) n) =
           Q.ofNat (natChoose (n + 1) 0) * a ^ 0 * b ^ (n + 1 - 0) +
           (qSum (fun i => Q.ofNat (natChoose (n + 1) (i + 1)) * a ^ (i + 1) * b ^ (n + 1 - (i + 1))) n +
            Q.ofNat (natChoose (n + 1) (n + 1)) * a ^ (n + 1) * b ^ (n + 1 - (n + 1)))
    rw [← h0, ← htop, ← hmid]
    generalize qSum (fun k => a * (Q.ofNat (natChoose n k) * a ^ k * b ^ (n - k))) n = S1
    generalize a * (Q.ofNat (natChoose n n) * a ^ n * b ^ (n - n)) = Top
    generalize b * (Q.ofNat (natChoose n 0) * a ^ 0 * b ^ (n - 0)) = T0
    generalize qSum (fun i => b * (Q.ofNat (natChoose n (i + 1)) * a ^ (i + 1) * b ^ (n - (i + 1)))) n = S2
    calc (S1 + Top) + (T0 + S2)
        = (T0 + S2) + (S1 + Top) := Q.add_comm _ _
      _ = T0 + (S2 + (S1 + Top)) := Q.add_assoc _ _ _
      _ = T0 + ((S2 + S1) + Top) := by rw [Q.add_assoc]
      _ = T0 + ((S1 + S2) + Top) := by rw [Q.add_comm S2 S1]

theorem geom_half_sum_eq (m : Nat) :
    qSum (fun i => (1 : Q) / (2 : Q) ^ (i + 1)) m + (1 : Q) / (2 : Q) ^ m = 1 := by
  induction m with
  | zero =>
    change 0 + (1 : Q) / 1 = 1
    rw [Q.zero_add, Q.div_one]
  | succ m ih =>
    have hpos : (0 : Q) < (2 : Q) ^ m := Q.pow_pos Q.zero_lt_two m
    have hpos1 : (0 : Q) < (2 : Q) ^ (m + 1) := Q.pow_pos Q.zero_lt_two (m + 1)
    have hstep : (1 : Q) / (2 : Q) ^ (m + 1) + (1 : Q) / (2 : Q) ^ (m + 1) = (1 : Q) / (2 : Q) ^ m := by
      have h1 : ((1 : Q) / (2 : Q) ^ (m + 1) + (1 : Q) / (2 : Q) ^ (m + 1)) * (2 : Q) ^ (m + 1) = 2 := by
        rw [Q.add_mul, Q.div_mul_cancel hpos1.2.symm]
        exact (Q.ofNat_add 1 1).symm
      have h2 : ((1 : Q) / (2 : Q) ^ m) * (2 : Q) ^ (m + 1) = 2 := by
        change ((1 : Q) / (2 : Q) ^ m) * (2 * (2 : Q) ^ m) = 2
        rw [Q.mul_comm (2 : Q), ← Q.mul_assoc, Q.div_mul_cancel hpos.2.symm, Q.one_mul]
      have eq1 : ((1 : Q) / (2 : Q) ^ (m + 1) + (1 : Q) / (2 : Q) ^ (m + 1)) * (2 : Q) ^ (m + 1) =
                 ((1 : Q) / (2 : Q) ^ m) * (2 : Q) ^ (m + 1) := by rw [h1, h2]
      have eq2 := congrArg (fun t => t / (2 : Q) ^ (m + 1)) eq1
      simpa only [Q.mul_div_cancel hpos1.2.symm] using eq2
    change (qSum (fun i => (1 : Q) / (2 : Q) ^ (i + 1)) m + (1 : Q) / (2 : Q) ^ (m + 1)) +
           (1 : Q) / (2 : Q) ^ (m + 1) = 1
    rw [Q.add_assoc, hstep, ih]

theorem geom_half_sum_le (m : Nat) :
    qSum (fun i => (1 : Q) / (2 : Q) ^ i) m ≤ 2 := by
  cases m with
  | zero => exact Q.zero_le_ofNat 2
  | succ m =>
    rw [qSum_succ_shift]
    change (1 : Q) / 1 + qSum (fun i => (1 : Q) / (2 : Q) ^ (i + 1)) m ≤ 2
    rw [Q.div_one]
    have htail : qSum (fun i => (1 : Q) / (2 : Q) ^ (i + 1)) m ≤ 1 := by
      have hpos : (0 : Q) ≤ (1 : Q) / (2 : Q) ^ m :=
        Q.div_nonneg Q.zero_le_one (Q.pow_pos Q.zero_lt_two m)
      have h1 := Q.le_add_of_nonneg_right (x := qSum (fun i => (1 : Q) / (2 : Q) ^ (i + 1)) m) hpos
      rwa [geom_half_sum_eq m] at h1
    have h2 : (1 : Q) + qSum (fun i => (1 : Q) / (2 : Q) ^ (i + 1)) m ≤ (1 : Q) + 1 :=
      Q.add_le_add (Q.le_refl 1) htail
    have h11 : (1 : Q) + 1 = 2 := (Q.ofNat_add 1 1).symm
    rwa [h11] at h2

theorem one_add_inv_pow_le_three {n : Nat} (hn : 1 ≤ n) :
    ((1 : Q) + (1 : Q) / Q.ofNat n) ^ n ≤ 3 := by
  have hnpos : (0 : Q) < Q.ofNat n := Q.zero_lt_ofNat (by omega)
  have h1 : ((1 : Q) + (1 : Q) / Q.ofNat n) ^ n =
            qSum (fun k => Q.ofNat (natChoose n k) * ((1 : Q) / Q.ofNat n) ^ k * (1 : Q) ^ (n - k)) (n + 1) := by
    rw [Q.add_comm]
    exact binomial_expand ((1 : Q) / Q.ofNat n) 1 n
  rw [h1, qSum_succ_shift]
  have hone_pow : ∀ m : Nat, (1 : Q) ^ m = 1 := by
    intro m; induction m with | zero => rfl | succ m ih => change 1 * (1 : Q) ^ m = 1; rw [ih, Q.one_mul]
  have hf0 : Q.ofNat (natChoose n 0) * ((1 : Q) / Q.ofNat n) ^ 0 * (1 : Q) ^ (n - 0) = 1 := by
    simp only [natChoose, hone_pow]
    change (1 : Q) * 1 * 1 = 1
    rw [Q.one_mul, Q.one_mul]
  rw [hf0]
  have hterm : ∀ i, i < n →
      Q.ofNat (natChoose n (i + 1)) * ((1 : Q) / Q.ofNat n) ^ (i + 1) * (1 : Q) ^ (n - (i + 1)) ≤
      (1 : Q) / (2 : Q) ^ i := by
    intro i _
    rw [hone_pow, Q.mul_one]
    have hpow_div : ((1 : Q) / Q.ofNat n) ^ (i + 1) = (1 : Q) / (Q.ofNat n) ^ (i + 1) := by
      have hne : Q.ofNat n ≠ 0 := hnpos.2.symm
      have hnp : (Q.ofNat n) ^ (i + 1) ≠ 0 := (Q.pow_pos hnpos (i + 1)).2.symm
      have hmul : ((1 : Q) / Q.ofNat n) ^ (i + 1) * (Q.ofNat n) ^ (i + 1) = 1 := by
        rw [← Q.mul_pow, Q.div_mul_cancel hne, hone_pow]
      have eq1 : ((1 : Q) / Q.ofNat n) ^ (i + 1) * (Q.ofNat n) ^ (i + 1) =
                 ((1 : Q) / (Q.ofNat n) ^ (i + 1)) * (Q.ofNat n) ^ (i + 1) := by
        rw [hmul, Q.div_mul_cancel hnp]
      have eq2 := congrArg (fun t => t / (Q.ofNat n) ^ (i + 1)) eq1
      simpa only [Q.mul_div_cancel hnp] using eq2
    rw [hpow_div]
    have hpos_n : (0 : Q) < (Q.ofNat n) ^ (i + 1) := Q.pow_pos hnpos (i + 1)
    have hpos_2 : (0 : Q) < (2 : Q) ^ i := Q.pow_pos Q.zero_lt_two i
    rw [Q.le_div_iff hpos_2]
    have hmul_eq : Q.ofNat (natChoose n (i + 1)) * ((1 : Q) / (Q.ofNat n) ^ (i + 1)) * (2 : Q) ^ i =
                   (Q.ofNat (natChoose n (i + 1)) * (2 : Q) ^ i) / (Q.ofNat n) ^ (i + 1) := by
      change (Q.ofNat (natChoose n (i + 1)) * (1 * Q.inv ((Q.ofNat n) ^ (i + 1)))) * (2 : Q) ^ i =
             (Q.ofNat (natChoose n (i + 1)) * (2 : Q) ^ i) * Q.inv ((Q.ofNat n) ^ (i + 1))
      rw [Q.one_mul, Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc]
    rw [hmul_eq, Q.div_le_iff hpos_n, Q.one_mul]
    have h2eq : (2 : Q) ^ i = Q.ofNat (2 ^ i) := (Q.ofNat_pow 2 i).symm
    rw [h2eq, ← Q.ofNat_mul, ← Q.ofNat_pow n (i + 1)]
    apply Q.ofNat_le
    exact Nat.le_trans (Nat.mul_le_mul_left _ (pow2_le_fact i)) (natChoose_mul_fact_le_pow n (i + 1))
  have hsum := Q.le_trans (qSum_le n hterm) (geom_half_sum_le n)
  have h3 := Q.add_le_add (Q.le_refl (1 : Q)) hsum
  have h12 : (1 : Q) + 2 = 3 := (Q.ofNat_add 1 2).symm
  rwa [h12] at h3

theorem one_sub_inv_pow_ge_quarter {n : Nat} (hn : 4 ≤ n) :
    (1 : Q) / 4 ≤ ((1 : Q) - (1 : Q) / Q.ofNat n) ^ n := by
  have hnpos : (0 : Q) < Q.ofNat n := Q.zero_lt_ofNat (by omega)
  have hmpos : (0 : Q) < Q.ofNat (n - 1) := Q.zero_lt_ofNat (by omega)
  have h3pos : (0 : Q) < 3 := Q.zero_lt_three
  have h4pos : (0 : Q) < 4 := Q.zero_lt_four
  have hinv_prod : ((1 : Q) - (1 : Q) / Q.ofNat n) * ((1 : Q) + (1 : Q) / Q.ofNat (n - 1)) = 1 := by
    have hn_eq : Q.ofNat n = Q.ofNat (n - 1) + 1 := by
      have : n = (n - 1) + 1 := by omega
      conv => lhs; rw [this]
      exact Q.ofNat_add (n - 1) 1
    have h1 : (1 : Q) - (1 : Q) / Q.ofNat n = Q.ofNat (n - 1) / Q.ofNat n := by
      have heq : ((1 : Q) - (1 : Q) / Q.ofNat n) * Q.ofNat n = Q.ofNat (n - 1) := by
        rw [Q.sub_mul, Q.one_mul, Q.div_mul_cancel hnpos.2.symm, hn_eq,
            Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_self, Q.add_zero]
      have eq2 := congrArg (fun t => t / Q.ofNat n) heq
      simpa only [Q.mul_div_cancel hnpos.2.symm] using eq2
    have h2 : (1 : Q) + (1 : Q) / Q.ofNat (n - 1) = Q.ofNat n / Q.ofNat (n - 1) := by
      have heq : ((1 : Q) + (1 : Q) / Q.ofNat (n - 1)) * Q.ofNat (n - 1) = Q.ofNat n := by
        rw [Q.add_mul, Q.one_mul, Q.div_mul_cancel hmpos.2.symm, hn_eq]
      have eq2 := congrArg (fun t => t / Q.ofNat (n - 1)) heq
      simpa only [Q.mul_div_cancel hmpos.2.symm] using eq2
    rw [h1, h2]
    change (Q.ofNat (n - 1) * Q.inv (Q.ofNat n)) * (Q.ofNat n * Q.inv (Q.ofNat (n - 1))) = 1
    rw [Q.mul_assoc, ← Q.mul_assoc (Q.inv (Q.ofNat n)), Q.inv_mul_self hnpos.2.symm, Q.one_mul,
        Q.mul_inv_self hmpos.2.symm]
  have hpow_prod : ((1 : Q) - (1 : Q) / Q.ofNat n) ^ n * ((1 : Q) + (1 : Q) / Q.ofNat (n - 1)) ^ n = 1 := by
    rw [← Q.mul_pow, hinv_prod]
    have hone : ∀ m : Nat, (1 : Q) ^ m = 1 := by
      intro m; induction m with | zero => rfl | succ m ih => change 1 * (1 : Q) ^ m = 1; rw [ih, Q.one_mul]
    exact hone n
  have hup1 : ((1 : Q) + (1 : Q) / Q.ofNat (n - 1)) ^ (n - 1) ≤ 3 :=
    one_add_inv_pow_le_three (by omega)
  have hup2 : (1 : Q) + (1 : Q) / Q.ofNat (n - 1) ≤ (4 : Q) / 3 := by
    have hle : (1 : Q) / Q.ofNat (n - 1) ≤ (1 : Q) / 3 := by
      rw [Q.div_le_iff hmpos]
      have hr : (1 : Q) / 3 * Q.ofNat (n - 1) = Q.ofNat (n - 1) / 3 := by
        change (1 * Q.inv 3) * Q.ofNat (n - 1) = Q.ofNat (n - 1) * Q.inv 3
        rw [Q.one_mul, Q.mul_comm]
      rw [hr, Q.le_div_iff h3pos, Q.one_mul]
      exact Q.ofNat_le (by omega : 3 ≤ n - 1)
    have hsum := Q.add_le_add (Q.le_refl (1 : Q)) hle
    have h43 : (1 : Q) + (1 : Q) / 3 = (4 : Q) / 3 := by
      have heq : ((1 : Q) + (1 : Q) / 3) * 3 = 4 := by
        rw [Q.add_mul, Q.one_mul, Q.div_mul_cancel h3pos.2.symm]
        exact (Q.ofNat_add 3 1).symm
      have eq2 := congrArg (fun t => t / 3) heq
      simpa only [Q.mul_div_cancel h3pos.2.symm] using eq2
    rwa [h43] at hsum
  have hup_all : ((1 : Q) + (1 : Q) / Q.ofNat (n - 1)) ^ n ≤ 4 := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv => lhs; rw [hn_eq]
    change ((1 : Q) + (1 : Q) / Q.ofNat (n - 1)) * ((1 : Q) + (1 : Q) / Q.ofNat (n - 1)) ^ (n - 1) ≤ 4
    have hpos_b : (0 : Q) ≤ (1 : Q) + (1 : Q) / Q.ofNat (n - 1) :=
      Q.le_trans Q.zero_le_one (Q.le_add_of_nonneg_right (Q.div_nonneg Q.zero_le_one hmpos))
    have h1 := Q.mul_le_mul_of_nonneg_right hup2 (Q.pow_nonneg hpos_b (n - 1))
    have h2 := Q.mul_le_mul_of_nonneg_left hup1 (Q.div_nonneg (Q.zero_le_ofNat 4) h3pos)
    have h3 : ((4 : Q) / 3) * 3 = 4 := Q.div_mul_cancel h3pos.2.symm
    exact Q.le_trans (Q.le_trans h1 h2) (by change ((4 : Q) / 3) * 3 ≤ 4; rw [h3]; exact Q.le_refl 4)
  have hpos_sub : (0 : Q) ≤ ((1 : Q) - (1 : Q) / Q.ofNat n) ^ n := by
    apply Q.pow_nonneg
    rw [Q.sub_nonneg_iff, Q.div_le_iff hnpos, Q.one_mul]
    exact Q.ofNat_le (by omega : 1 ≤ n)
  have hmul := Q.mul_le_mul_of_nonneg_left hup_all hpos_sub
  rw [hpow_prod] at hmul
  rw [Q.div_le_iff h4pos]
  exact hmul

theorem one_sub_inv_pow_le_half {L : Nat} (hL : 1 ≤ L) :
    ((1 : Q) - (1 : Q) / Q.ofNat L) ^ L ≤ (1 : Q) / 2 := by
  have hLpos : (0 : Q) < Q.ofNat L := Q.zero_lt_ofNat (by omega)
  have hinv_nn : (0 : Q) ≤ (1 : Q) / Q.ofNat L := Q.div_nonneg Q.zero_le_one hLpos
  have hbern : (2 : Q) ≤ ((1 : Q) + (1 : Q) / Q.ofNat L) ^ L := by
    have hb := bernoulli_ge hinv_nn L
    rw [Q.mul_comm (Q.ofNat L), Q.div_mul_cancel hLpos.2.symm] at hb
    have h11 : (1 : Q) + 1 = 2 := (Q.ofNat_add 1 1).symm
    rwa [h11] at hb
  have hprod : ((1 : Q) - (1 : Q) / Q.ofNat L) * ((1 : Q) + (1 : Q) / Q.ofNat L) ≤ 1 := by
    let x := (1 : Q) / Q.ofNat L
    change (1 - x) * (1 + x) ≤ 1
    have heq : (1 - x) * (1 + x) = 1 - x * x := by
      rw [Q.sub_mul, Q.one_mul, Q.mul_add, Q.mul_one, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      have hneg_add : -(x + x * x) = -x + -(x * x) := by
        have h1 : (x + x * x) + (-x + -(x * x)) = 0 := by
          rw [Q.add_assoc, ← Q.add_assoc (x * x), Q.add_comm (x * x) (-x), Q.add_assoc (-x),
              Q.add_neg_self, Q.add_zero, Q.add_neg_self]
        have h2 := congrArg (fun t => -(x + x * x) + t) h1
        rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-(x + x * x)), Q.add_neg_self, Q.zero_add] at h2
        exact h2.symm
      rw [hneg_add, Q.add_assoc, ← Q.add_assoc x (-x), Q.add_neg_self, Q.zero_add]
    rw [heq]
    exact Q.sub_le_self (Q.sq_nonneg x)
  have hnn_sub : (0 : Q) ≤ (1 : Q) - (1 : Q) / Q.ofNat L := by
    rw [Q.sub_nonneg_iff, Q.div_le_iff hLpos, Q.one_mul]
    exact Q.ofNat_le hL
  have hnn_add : (0 : Q) ≤ (1 : Q) + (1 : Q) / Q.ofNat L :=
    Q.le_trans Q.zero_le_one (Q.le_add_of_nonneg_right hinv_nn)
  have hpow_le : ((1 : Q) - (1 : Q) / Q.ofNat L) ^ L * ((1 : Q) + (1 : Q) / Q.ofNat L) ^ L ≤ 1 := by
    rw [← Q.mul_pow]
    have hone : ∀ k : Nat, (1 : Q) ^ k = 1 := by
      intro k; induction k with | zero => rfl | succ m ih => change 1 * (1 : Q) ^ m = 1; rw [ih, Q.one_mul]
    exact Q.le_trans (Q.pow_le_pow (Q.mul_nonneg hnn_sub hnn_add) hprod L) (by rw [hone L]; exact Q.le_refl 1)
  have hmul := Q.mul_le_mul_of_nonneg_left hbern (Q.pow_nonneg hnn_sub L)
  have h2le : ((1 : Q) - (1 : Q) / Q.ofNat L) ^ L * 2 ≤ 1 := Q.le_trans hmul hpow_le
  rw [Q.le_div_iff Q.zero_lt_two]
  exact h2le

theorem sum_weighted_geom_le {q : Q} (hq0 : (0 : Q) ≤ q) (hq1 : q < 1) (N : Nat) :
    qSum (fun n => Q.ofNat (n + 1) * q ^ n) N ≤ (1 : Q) / ((1 - q) * (1 - q)) := by
  have h1q : (0 : Q) < 1 - q := by
    refine ⟨Q.sub_nonneg_iff.mpr hq1.1, fun h0 => hq1.2 ?_⟩
    have := congrArg (fun t => t + q) h0.symm
    rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-q) q, Q.add_neg_self, Q.add_zero] at this
    exact this.symm
  have hid1 : ∀ m, (1 - q) * qSum (fun n => q ^ n) m = 1 - q ^ m := by
    intro m
    induction m with
    | zero => change (1 - q) * 0 = 1 - 1; rw [Q.mul_zero, Q.sub_self]
    | succ m ih =>
      change (1 - q) * (qSum (fun n => q ^ n) m + q ^ m) = 1 - q * q ^ m
      rw [Q.mul_add, ih, Q.sub_mul, Q.one_mul]
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
          ← Q.add_assoc (-(q ^ m)), Q.add_comm (-(q ^ m)) (q ^ m), Q.add_neg_self, Q.zero_add]
  have hid2 : ∀ m, (1 - q) * qSum (fun n => Q.ofNat (n + 1) * q ^ n) m =
                   qSum (fun n => q ^ n) m - Q.ofNat m * q ^ m := by
    intro m
    induction m with
    | zero => change (1 - q) * 0 = 0 - 0 * 1; rw [Q.mul_zero, Q.zero_mul, Q.sub_self]
    | succ m ih =>
      change (1 - q) * (qSum (fun n => Q.ofNat (n + 1) * q ^ n) m + Q.ofNat (m + 1) * q ^ m) =
             (qSum (fun n => q ^ n) m + q ^ m) - Q.ofNat (m + 1) * (q * q ^ m)
      rw [Q.mul_add, ih, Q.sub_mul, Q.one_mul, Q.ofNat_add m 1]
      change (qSum (fun n => q ^ n) m - Q.ofNat m * q ^ m) +
             ((Q.ofNat m + 1) * q ^ m - q * ((Q.ofNat m + 1) * q ^ m)) =
             (qSum (fun n => q ^ n) m + q ^ m) - (Q.ofNat m + 1) * (q * q ^ m)
      rw [Q.add_mul, Q.one_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      have hqcomm : q * (Q.ofNat m * q ^ m + q ^ m) = (Q.ofNat m + 1) * (q * q ^ m) := by
        have h1 : Q.ofNat m * q ^ m + q ^ m = (Q.ofNat m + 1) * q ^ m := by rw [Q.add_mul, Q.one_mul]
        rw [h1, ← Q.mul_assoc, Q.mul_comm q (Q.ofNat m + 1), Q.mul_assoc]
      rw [hqcomm, Q.add_assoc, ← Q.add_assoc (-(Q.ofNat m * q ^ m)),
          ← Q.add_assoc (-(Q.ofNat m * q ^ m)), Q.add_comm (-(Q.ofNat m * q ^ m)) (Q.ofNat m * q ^ m),
          Q.add_neg_self, Q.zero_add, ← Q.add_assoc]
  have hstep1 : (1 - q) * qSum (fun n => Q.ofNat (n + 1) * q ^ n) N ≤ qSum (fun n => q ^ n) N := by
    rw [hid2 N]
    exact Q.sub_le_self (Q.mul_nonneg (Q.zero_le_ofNat N) (Q.pow_nonneg hq0 N))
  have hstep2 : (1 - q) * qSum (fun n => q ^ n) N ≤ 1 := by
    rw [hid1 N]
    exact Q.sub_le_self (Q.pow_nonneg hq0 N)
  have hcomb : ((1 - q) * (1 - q)) * qSum (fun n => Q.ofNat (n + 1) * q ^ n) N ≤ 1 := by
    rw [Q.mul_assoc]
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hstep1 h1q.1) hstep2
  rw [Q.le_div_iff (Q.mul_pos h1q h1q), Q.mul_comm]
  exact hcomb

theorem sum_inv_sq_le_two (K : Nat) :
    qSum (fun i => (1 : Q) / (Q.ofNat (i + 1) * Q.ofNat (i + 1))) K ≤ 2 := by
  have hbound : ∀ m, qSum (fun i => (1 : Q) / (Q.ofNat (i + 1) * Q.ofNat (i + 1))) (m + 1) ≤
                     2 - (1 : Q) / Q.ofNat (m + 1) := by
    intro m
    induction m with
    | zero =>
      change (0 : Q) + (1 : Q) / (1 * 1) ≤ 2 - (1 : Q) / 1
      rw [Q.zero_add, Q.one_mul, Q.div_one]
      have h2 : (2 : Q) - 1 = 1 := by
        have h11 : (1 : Q) + 1 = 2 := (Q.ofNat_add 1 1).symm
        rw [← h11, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_self, Q.add_zero]
      rw [h2]; exact Q.le_refl 1
    | succ m ih =>
      change qSum (fun i => (1 : Q) / (Q.ofNat (i + 1) * Q.ofNat (i + 1))) (m + 1) +
             (1 : Q) / (Q.ofNat (m + 2) * Q.ofNat (m + 2)) ≤ 2 - (1 : Q) / Q.ofNat (m + 2)
      have hp1 : (0 : Q) < Q.ofNat (m + 1) := Q.zero_lt_ofNat (by omega)
      have hp2 : (0 : Q) < Q.ofNat (m + 2) := Q.zero_lt_ofNat (by omega)
      have hterm : (1 : Q) / (Q.ofNat (m + 2) * Q.ofNat (m + 2)) ≤
                   (1 : Q) / Q.ofNat (m + 1) - (1 : Q) / Q.ofNat (m + 2) := by
        have hdiff : (1 : Q) / Q.ofNat (m + 1) - (1 : Q) / Q.ofNat (m + 2) =
                     (1 : Q) / (Q.ofNat (m + 1) * Q.ofNat (m + 2)) := by
          have hp12 : Q.ofNat (m + 1) * Q.ofNat (m + 2) ≠ 0 := (Q.mul_pos hp1 hp2).2.symm
          have hmul : ((1 : Q) / Q.ofNat (m + 1) - (1 : Q) / Q.ofNat (m + 2)) *
                      (Q.ofNat (m + 1) * Q.ofNat (m + 2)) = 1 := by
            rw [Q.sub_mul, ← Q.mul_assoc ((1 : Q) / Q.ofNat (m + 1)), Q.div_mul_cancel hp1.2.symm, Q.one_mul]
            rw [Q.mul_comm (Q.ofNat (m + 1)) (Q.ofNat (m + 2)),
                ← Q.mul_assoc ((1 : Q) / Q.ofNat (m + 2)), Q.div_mul_cancel hp2.2.symm, Q.one_mul]
            have hadd : Q.ofNat (m + 2) = Q.ofNat (m + 1) + 1 := Q.ofNat_add (m + 1) 1
            rw [hadd, Q.sub_eq_add_neg, Q.add_comm (Q.ofNat (m + 1)) 1, Q.add_assoc,
                Q.add_neg_self, Q.add_zero]
          have eq1 : ((1 : Q) / Q.ofNat (m + 1) - (1 : Q) / Q.ofNat (m + 2)) *
                     (Q.ofNat (m + 1) * Q.ofNat (m + 2)) =
                     ((1 : Q) / (Q.ofNat (m + 1) * Q.ofNat (m + 2))) *
                     (Q.ofNat (m + 1) * Q.ofNat (m + 2)) := by
            rw [hmul, Q.div_mul_cancel hp12]
          have eq2 := congrArg (fun t => t / (Q.ofNat (m + 1) * Q.ofNat (m + 2))) eq1
          simpa only [Q.mul_div_cancel hp12] using eq2
        rw [hdiff, Q.div_le_iff (Q.mul_pos hp2 hp2)]
        have hr : (1 : Q) / (Q.ofNat (m + 1) * Q.ofNat (m + 2)) * (Q.ofNat (m + 2) * Q.ofNat (m + 2)) =
                  (Q.ofNat (m + 2) * Q.ofNat (m + 2)) / (Q.ofNat (m + 1) * Q.ofNat (m + 2)) := by
          change (1 * Q.inv _) * _ = _ * Q.inv _
          rw [Q.one_mul, Q.mul_comm]
        rw [hr, Q.le_div_iff (Q.mul_pos hp1 hp2), Q.one_mul]
        exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le (by omega)) hp2.1
      have hadd := Q.add_le_add ih hterm
      have htel : (2 - (1 : Q) / Q.ofNat (m + 1)) +
                  ((1 : Q) / Q.ofNat (m + 1) - (1 : Q) / Q.ofNat (m + 2)) =
                  2 - (1 : Q) / Q.ofNat (m + 2) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
            ← Q.add_assoc (-((1 : Q) / Q.ofNat (m + 1))),
            Q.add_comm (-((1 : Q) / Q.ofNat (m + 1))), Q.add_neg_self, Q.zero_add]
      rwa [htel] at hadd
  cases K with
  | zero => exact Q.zero_le_ofNat 2
  | succ m =>
    exact Q.le_trans (hbound m) (Q.sub_le_self (Q.div_nonneg Q.zero_le_one (Q.zero_lt_ofNat (by omega))))

theorem pow2_ge_sq {r : Nat} (hr : 4 ≤ r) : r * r ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h4 : 4 ≤ r
    · have hih := ih h4
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2]
      have hstep : (r + 1) * (r + 1) ≤ 2 * (r * r) := by
        have h2r : 2 * r + 1 ≤ r * r := by
          have : 4 * r ≤ r * r := Nat.mul_le_mul_right r h4
          omega
        calc (r + 1) * (r + 1) = r * r + (2 * r + 1) := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          _ ≤ r * r + r * r := Nat.add_le_add_left h2r (r * r)
          _ = 2 * (r * r) := by omega
      exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 hih)
    · have : r = 3 := by omega
      subst this
      decide

theorem nat_lt_pow2 (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem q_exists_nat_gt (C : Q) : ∃ N : Nat, C < Q.ofNat N :=
  Quotient.inductionOn C fun a => by
    refine ⟨a.num.toNat + 1, ?_⟩
    refine ⟨?_, ?_⟩
    · change a.num * (1 : Nat) ≤ ((a.num.toNat + 1 : Nat) : Int) * (a.den : Int)
      have hd : (1 : Int) ≤ a.den := by have := a.den_pos; omega
      have h1 : a.num ≤ ((a.num.toNat + 1 : Nat) : Int) := by omega
      have h2 : (0 : Int) ≤ ((a.num.toNat + 1 : Nat) : Int) := by omega
      calc a.num * (1 : Nat) = a.num := by omega
        _ ≤ ((a.num.toNat + 1 : Nat) : Int) * 1 := by omega
        _ ≤ ((a.num.toNat + 1 : Nat) : Int) * (a.den : Int) := Int.mul_le_mul_of_nonneg_left hd h2
    · intro heq
      have hex := Q.exact heq
      change a.num * (1 : Nat) = ((a.num.toNat + 1 : Nat) : Int) * (a.den : Int) at hex
      have hd : (1 : Int) ≤ a.den := by have := a.den_pos; omega
      have hmul : ((a.num.toNat + 1 : Nat) : Int) * 1 ≤ ((a.num.toNat + 1 : Nat) : Int) * (a.den : Int) :=
        Int.mul_le_mul_of_nonneg_left hd (by omega)
      omega

theorem exp_beats_poly (m : Nat) (C : Q) :
    ∃ k : Nat, 1 ≤ k ∧ C * (Q.ofNat k) ^ (2 * m) < (2 : Q) ^ k := by
  obtain ⟨N, hN⟩ := q_exists_nat_gt C
  let r := max (max 4 (2 * m + 1)) N
  have hr4 : 4 ≤ r := Nat.le_trans (Nat.le_max_left 4 (2 * m + 1)) (Nat.le_max_left _ N)
  have hrm : 2 * m + 1 ≤ r := Nat.le_trans (Nat.le_max_right 4 (2 * m + 1)) (Nat.le_max_left _ N)
  have hrN : N ≤ r := Nat.le_max_right _ N
  refine ⟨2 ^ r, ?_, ?_⟩
  · have := nat_lt_pow2 r; omega
  · have hpow_le : 2 * m * r + r ≤ 2 ^ r := by
      have h1 : (2 * m + 1) * r ≤ r * r := Nat.mul_le_mul_right r hrm
      have h2 : r * r ≤ 2 ^ r := pow2_ge_sq hr4
      have h3 : (2 * m + 1) * r = 2 * m * r + r := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hpow_nat : 2 ^ (2 * m * r + r) ≤ 2 ^ (2 ^ r) :=
      Nat.pow_le_pow_right (by omega) hpow_le
    have h2pow : ∀ t, (2 : Q) ^ t = Q.ofNat (2 ^ t) := fun t => (Q.ofNat_pow 2 t).symm
    have hNlt : Q.ofNat N < (2 : Q) ^ r := by
      rw [h2pow r]
      exact Q.ofNat_lt (Nat.lt_of_le_of_lt hrN (nat_lt_pow2 r))
    have hClt : C < (2 : Q) ^ r := Q.lt_trans hN hNlt
    have hk_pow : (Q.ofNat (2 ^ r)) ^ (2 * m) = (2 : Q) ^ (2 * m * r) := by
      rw [← h2pow r, ← Q.pow_mul 2 r (2 * m), Nat.mul_comm r (2 * m)]
    rw [hk_pow]
    have hpos_pow : (0 : Q) < (2 : Q) ^ (2 * m * r) := Q.pow_pos Q.zero_lt_two (2 * m * r)
    have hmul_lt : C * (2 : Q) ^ (2 * m * r) < (2 : Q) ^ r * (2 : Q) ^ (2 * m * r) := by
      refine ⟨Q.mul_le_mul_of_nonneg_right hClt.1 hpos_pow.1, fun heq => hClt.2 ?_⟩
      have eq2 := congrArg (fun t => t / (2 : Q) ^ (2 * m * r)) heq
      simpa only [Q.mul_div_cancel hpos_pow.2.symm] using eq2
    have hprod_le : (2 : Q) ^ r * (2 : Q) ^ (2 * m * r) ≤ (2 : Q) ^ (2 ^ r) := by
      rw [Q.mul_comm, ← Q.pow_add 2 (2 * m * r) r, h2pow (2 * m * r + r), h2pow (2 ^ r)]
      exact Q.ofNat_le hpow_nat
    exact Q.lt_of_lt_of_le hmul_lt hprod_le

/-! ## Section 3: Complex Rationals `QC` and 2D Polynomial Differential Algebra `Poly2` -/

structure QC where
  re : Q
  im : Q

def QC.zero : QC := ⟨0, 0⟩
def QC.one : QC := ⟨1, 0⟩
def QC.negI : QC := ⟨0, -1⟩
def QC.ofQ (x : Q) : QC := ⟨x, 0⟩
def QC.add (u v : QC) : QC := ⟨u.re + v.re, u.im + v.im⟩
def QC.neg (u : QC) : QC := ⟨-u.re, -u.im⟩
def QC.mul (u v : QC) : QC := ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re⟩

instance : Add QC := ⟨QC.add⟩
instance : Neg QC := ⟨QC.neg⟩
instance : Mul QC := ⟨QC.mul⟩

def QC.normSq (u : QC) : Q := u.re * u.re + u.im * u.im

theorem QC.normSq_nonneg (u : QC) : (0 : Q) ≤ u.normSq :=
  Q.le_trans (Q.sq_nonneg u.re) (Q.le_add_of_nonneg_right (Q.sq_nonneg u.im))

theorem QC.normSq_zero : QC.zero.normSq = 0 := by
  change (0 : Q) * 0 + 0 * 0 = 0
  rw [Q.zero_mul, Q.zero_add]

theorem QC.normSq_one : QC.one.normSq = 1 := by
  change (1 : Q) * 1 + 0 * 0 = 1
  rw [Q.one_mul, Q.zero_mul, Q.add_zero]

theorem QC.normSq_negI : QC.negI.normSq = 1 := by
  change (0 : Q) * 0 + (-1 : Q) * (-1) = 1
  rw [Q.zero_mul, Q.zero_add, Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul]

theorem QC.normSq_ofQ (x : Q) : (QC.ofQ x).normSq = x * x := by
  change x * x + (0 : Q) * 0 = x * x
  rw [Q.zero_mul, Q.add_zero]

theorem QC.normSq_mul (u v : QC) : (u * v).normSq = u.normSq * v.normSq := by
  change (u.re * v.re - u.im * v.im) * (u.re * v.re - u.im * v.im) +
         (u.re * v.im + u.im * v.re) * (u.re * v.im + u.im * v.re) =
         (u.re * u.re + u.im * u.im) * (v.re * v.re + v.im * v.im)
  generalize u.re = a; generalize u.im = b; generalize v.re = c; generalize v.im = d
  have h1 : (a * c - b * d) * (a * c - b * d) = (a * c) * (a * c) + (b * d) * (b * d) - (a * c) * (b * d) - (a * c) * (b * d) := by
    rw [Q.sub_mul, Q.mul_sub, Q.mul_sub, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.sub_eq_add_neg, Q.sub_eq_add_neg]
    have hneg_add : ∀ x y : Q, -(x + y) = -x + -y := by
      intro x y
      have h : (x + y) + (-x + -y) = 0 := by
        rw [Q.add_assoc, ← Q.add_assoc y (-x), Q.add_comm y (-x), Q.add_assoc (-x),
            Q.add_neg_self, Q.add_zero, Q.add_neg_self]
      have h2 := congrArg (fun t => -(x + y) + t) h
      rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-(x + y)), Q.add_neg_self, Q.zero_add] at h2
      exact h2.symm
    rw [hneg_add, Q.neg_neg, Q.mul_comm (b * d) (a * c)]
    rw [Q.add_assoc, Q.add_assoc, Q.add_assoc]
    congr 1
    rw [Q.add_comm (-((a * c) * (b * d))) ((b * d) * (b * d)),
        ← Q.add_assoc (-((a * c) * (b * d))) ((b * d) * (b * d)),
        Q.add_comm (-((a * c) * (b * d))) ((b * d) * (b * d)), Q.add_assoc]
  have h2 : (a * d + b * c) * (a * d + b * c) = (a * d) * (a * d) + (b * c) * (b * c) + (a * c) * (b * d) + (a * c) * (b * d) := by
    rw [Q.add_mul, Q.mul_add, Q.mul_add]
    have hcross : (a * d) * (b * c) = (a * c) * (b * d) := by
      rw [Q.mul_assoc, Q.mul_assoc]; congr 1
      rw [← Q.mul_assoc d b c, Q.mul_comm d b, Q.mul_assoc b d c, Q.mul_comm d c, ← Q.mul_assoc b c d, Q.mul_comm b c, Q.mul_assoc]
    rw [Q.mul_comm (b * c) (a * d), hcross, Q.add_assoc, Q.add_assoc, Q.add_assoc]
    congr 1
    rw [Q.add_comm ((a * c) * (b * d)) ((b * c) * (b * c)),
        ← Q.add_assoc ((a * c) * (b * d)) ((b * c) * (b * c)),
        Q.add_comm ((a * c) * (b * d)) ((b * c) * (b * c)), Q.add_assoc]
  rw [h1, h2]
  have hcancel : ∀ X Y Z : Q, (X - Z - Z) + (Y + Z + Z) = X + Y := by
    intro X Y Z
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc, Q.add_assoc]
    congr 1
    rw [Q.add_comm Y Z, Q.add_assoc Z Y Z, Q.add_comm (-Z) (Z + (Y + Z)),
        Q.add_assoc Z (Y + Z) (-Z), Q.add_assoc Y Z (-Z), Q.add_neg_self, Q.add_zero,
        Q.add_comm (-Z) (Z + Y), Q.add_comm Z Y, Q.add_assoc Y Z (-Z), Q.add_neg_self, Q.add_zero]
  rw [hcancel]
  rw [Q.add_mul, Q.mul_add, Q.mul_add]
  have hsq : ∀ p q : Q, (p * q) * (p * q) = (p * p) * (q * q) := by
    intro p q
    rw [Q.mul_assoc, ← Q.mul_assoc q p q, Q.mul_comm q p, Q.mul_assoc p q q, ← Q.mul_assoc]
  rw [hsq a c, hsq b d, hsq a d, hsq b c]
  rw [Q.add_assoc, Q.add_assoc]
  congr 1
  rw [← Q.add_assoc (b * b * (d * d)), Q.add_comm (b * b * (d * d)) (a * a * (d * d)), Q.add_assoc]
  congr 1
  exact Q.add_comm _ _

theorem QC.normSq_add_le {u v : QC} {U V : Q}
    (hU : (0 : Q) ≤ U) (hV : (0 : Q) ≤ V)
    (hu : u.normSq ≤ U * U) (hv : v.normSq ≤ V * V) :
    (u + v).normSq ≤ (U + V) * (U + V) := by
  let dot := u.re * v.re + u.im * v.im
  have hcs : dot * dot ≤ u.normSq * v.normSq := by
    have hdiff : u.normSq * v.normSq - dot * dot =
                 (u.re * v.im - u.im * v.re) * (u.re * v.im - u.im * v.re) := by
      have hmul := QC.normSq_mul u ⟨v.re, -v.im⟩
      have hvn : (⟨v.re, -v.im⟩ : QC).normSq = v.normSq := by
        change v.re * v.re + (-v.im) * (-v.im) = v.re * v.re + v.im * v.im
        rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
      rw [hvn] at hmul
      have hre : (u * ⟨v.re, -v.im⟩).re = dot := by
        change u.re * v.re - u.im * (-v.im) = u.re * v.re + u.im * v.im
        rw [Q.mul_neg, Q.sub_eq_add_neg, Q.neg_neg]
      have him : (u * ⟨v.re, -v.im⟩).im = -(u.re * v.im - u.im * v.re) := by
        change u.re * (-v.im) + u.im * v.re = -(u.re * v.im - u.im * v.re)
        rw [Q.mul_neg, Q.sub_eq_add_neg]
        have hneg_add : ∀ x y : Q, -(x + y) = -x + -y := by
          intro x y
          have h : (x + y) + (-x + -y) = 0 := by
            rw [Q.add_assoc, ← Q.add_assoc y (-x), Q.add_comm y (-x), Q.add_assoc (-x),
                Q.add_neg_self, Q.add_zero, Q.add_neg_self]
          have h2 := congrArg (fun t => -(x + y) + t) h
          rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-(x + y)), Q.add_neg_self, Q.zero_add] at h2
          exact h2.symm
        rw [hneg_add, Q.neg_neg]
      have hns : (u * ⟨v.re, -v.im⟩).normSq = dot * dot + (u.re * v.im - u.im * v.re) * (u.re * v.im - u.im * v.re) := by
        change (u * ⟨v.re, -v.im⟩).re * (u * ⟨v.re, -v.im⟩).re +
               (u * ⟨v.re, -v.im⟩).im * (u * ⟨v.re, -v.im⟩).im = _
        rw [hre, him, Q.neg_mul, Q.mul_neg, Q.neg_neg]
      rw [← hmul, hns, Q.sub_eq_add_neg, Q.add_comm (dot * dot), Q.add_assoc, Q.add_neg_self, Q.add_zero]
    rw [← Q.sub_nonneg_iff, hdiff]
    exact Q.sq_nonneg _
  have hprod_le : u.normSq * v.normSq ≤ (U * V) * (U * V) := by
    have h1 := Q.mul_le_mul_of_nonneg_right hu (QC.normSq_nonneg v)
    have h2 := Q.mul_le_mul_of_nonneg_left hv (Q.mul_nonneg hU hU)
    have hsq : (U * U) * (V * V) = (U * V) * (U * V) := by
      rw [Q.mul_assoc, ← Q.mul_assoc U V V, Q.mul_comm U V, Q.mul_assoc V U V, ← Q.mul_assoc,
          Q.mul_comm V U]
    exact Q.le_trans (Q.le_trans h1 h2) (by rw [hsq]; exact Q.le_refl _)
  have hdot_le : dot ≤ U * V := by
    have hUV : (0 : Q) ≤ U * V := Q.mul_nonneg hU hV
    cases Q.le_total dot (U * V) with
    | inl h => exact h
    | inr h =>
      -- If U*V ≤ dot, then (U*V)^2 ≤ dot^2 ≤ (U*V)^2, so dot = U*V
      have hdot_nn : (0 : Q) ≤ dot := Q.le_trans hUV h
      have hsq1 := Q.mul_le_mul_of_nonneg_right h hUV
      have hsq2 := Q.mul_le_mul_of_nonneg_left h hdot_nn
      have heq : dot * dot = (U * V) * (U * V) :=
        Q.le_antisymm (Q.le_trans hcs hprod_le) (Q.le_trans hsq1 hsq2)
      -- (dot - U*V)*(dot + U*V) = 0
      have hsum : (0 : Q) ≤ dot + U * V := Q.le_trans hdot_nn (Q.le_add_of_nonneg_right hUV)
      cases Q.le_total dot 0 with
      | inl hd0 => exact Q.le_trans hd0 hUV
      | inr _ =>
        have hpos : dot + U * V = 0 ∨ dot = U * V := by
          by_cases hz : dot + U * V = 0
          · exact Or.inl hz
          · right
            have hfac : (dot - U * V) * (dot + U * V) = 0 := by
              have hdif_sq : ∀ X Y : Q, (X - Y) * (X + Y) = X * X - Y * Y := by
                intro X Y
                rw [Q.sub_mul, Q.mul_add, Q.mul_add, Q.mul_comm Y X, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
                have hneg_add : ∀ a b : Q, -(a + b) = -a + -b := by
                  intro a b
                  have h0 : (a + b) + (-a + -b) = 0 := by
                    rw [Q.add_assoc, ← Q.add_assoc b (-a), Q.add_comm b (-a), Q.add_assoc (-a),
                        Q.add_neg_self, Q.add_zero, Q.add_neg_self]
                  have h2 := congrArg (fun t => -(a + b) + t) h0
                  rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-(a + b)), Q.add_neg_self, Q.zero_add] at h2
                  exact h2.symm
                rw [hneg_add, Q.add_assoc, ← Q.add_assoc (X * Y) (-(X * Y)), Q.add_neg_self, Q.zero_add]
              rw [hdif_sq dot (U * V), heq, Q.sub_self]
            have hdiv := congrArg (fun t => t / (dot + U * V)) hfac
            rw [Q.mul_div_cancel hz] at hdiv
            change dot - U * V = 0 * Q.inv (dot + U * V) at hdiv
            rw [Q.zero_mul] at hdiv
            have h3 := congrArg (fun t => t + U * V) hdiv
            rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(U * V)), Q.add_neg_self, Q.add_zero] at h3
            exact h3
        cases hpos with
        | inl hz =>
          have hle0 : dot ≤ 0 := by
            have := Q.add_le_add_right hUV dot
            rw [Q.zero_add, Q.add_comm (U * V) dot, hz] at this
            exact this
          exact Q.le_trans hle0 hUV
        | inr he => rw [he]; exact Q.le_refl _
  -- Expand (u+v).normSq = u.normSq + v.normSq + dot + dot <= U*U + V*V + U*V + U*V = (U+V)*(U+V)
  have hexp_lhs : (u + v).normSq = u.normSq + v.normSq + dot + dot := by
    change (u.re + v.re) * (u.re + v.re) + (u.im + v.im) * (u.im + v.im) =
           (u.re * u.re + u.im * u.im) + (v.re * v.re + v.im * v.im) +
           (u.re * v.re + u.im * v.im) + (u.re * v.re + u.im * v.im)
    rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.add_mul, Q.mul_add, Q.mul_add,
        Q.mul_comm v.re u.re, Q.mul_comm v.im u.im]
    -- Rearrange 8 terms using add_assoc and add_comm
    generalize u.re * u.re = a1; generalize u.im * u.im = a2
    generalize v.re * v.re = b1; generalize v.im * v.im = b2
    generalize u.re * v.re = c1; generalize u.im * v.im = c2
    have h4 : ∀ p q r s : Q, (p + q) + (r + s) = (p + r) + (q + s) := by
      intro p q r s
      rw [Q.add_assoc, ← Q.add_assoc q r s, Q.add_comm q r, Q.add_assoc r q s, ← Q.add_assoc]
    calc (a1 + c1 + (c1 + b1)) + (a2 + c2 + (c2 + b2))
        = ((a1 + c1) + (a2 + c2)) + ((c1 + b1) + (c2 + b2)) := h4 _ _ _ _
      _ = ((a1 + a2) + (c1 + c2)) + ((c1 + c2) + (b1 + b2)) := by rw [h4 a1 c1 a2 c2, h4 c1 b1 c2 b2]
      _ = ((a1 + a2) + (c1 + c2)) + ((b1 + b2) + (c1 + c2)) := by rw [Q.add_comm (c1 + c2) (b1 + b2)]
      _ = ((a1 + a2) + (b1 + b2)) + ((c1 + c2) + (c1 + c2)) := h4 _ _ _ _
      _ = (a1 + a2) + (b1 + b2) + (c1 + c2) + (c1 + c2) := by rw [← Q.add_assoc]
  have hexp_rhs : (U + V) * (U + V) = U * U + V * V + U * V + U * V := by
    rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_comm V U, Q.add_assoc, Q.add_assoc, Q.add_assoc]
    congr 1
    rw [Q.add_comm (U * V) (V * V), ← Q.add_assoc (U * V) (V * V),
        Q.add_comm (U * V) (V * V), Q.add_assoc]
  rw [hexp_lhs, hexp_rhs]
  exact Q.add_le_add (Q.add_le_add (Q.add_le_add hu hv) hdot_le) hdot_le

/-! ### Section 3b: 2D Polynomial Differential Algebra `Poly2` -/

inductive Poly2 where
  | const : QC → Poly2
  | varX : Poly2
  | varY : Poly2
  | add : Poly2 → Poly2 → Poly2
  | mul : Poly2 → Poly2 → Poly2

def Poly2.eval (x y : Q) : Poly2 → QC
  | .const c => c
  | .varX => QC.ofQ x
  | .varY => QC.ofQ y
  | .add p q => p.eval x y + q.eval x y
  | .mul p q => p.eval x y * q.eval x y

def Poly2.dx : Poly2 → Poly2
  | .const _ => .const QC.zero
  | .varX => .const QC.one
  | .varY => .const QC.zero
  | .add p q => .add p.dx q.dx
  | .mul p q => .add (.mul p.dx q) (.mul p q.dx)

def Poly2.dy : Poly2 → Poly2
  | .const _ => .const QC.zero
  | .varX => .const QC.zero
  | .varY => .const QC.one
  | .add p q => .add p.dy q.dy
  | .mul p q => .add (.mul p.dy q) (.mul p q.dy)

def Poly2.iterDx : Nat → Poly2 → Poly2
  | 0, p => p
  | n + 1, p => Poly2.dx (Poly2.iterDx n p)

def Poly2.iterDy : Nat → Poly2 → Poly2
  | 0, p => p
  | n + 1, p => Poly2.dy (Poly2.iterDy n p)

def Poly2.D (a b : Nat) (p : Poly2) : Poly2 :=
  Poly2.iterDx a (Poly2.iterDy b p)

def Poly2.pow (p : Poly2) : Nat → Poly2
  | 0 => .const QC.one
  | n + 1 => .mul p (p.pow n)

def Poly2.scale (c : QC) (p : Poly2) : Poly2 := .mul (.const c) p

/-! ### Exact Derivative Bound Predicate and Leibniz / Power Rules -/

def Poly2.DerivBounded (p : Poly2) (x y C A : Q) (M : Nat) : Prop :=
  ∀ a b, a + b ≤ M → ((p.D a b).eval x y).normSq ≤ (C * A ^ (a + b)) * (C * A ^ (a + b))

theorem Poly2.eval_dx_zero_const (c : QC) (x y : Q) :
    (Poly2.dx (.const c)).eval x y = QC.zero := rfl

theorem Poly2.eval_dy_zero_const (c : QC) (x y : Q) :
    (Poly2.dy (.const c)).eval x y = QC.zero := rfl

theorem QC.add_zero (u : QC) : u + QC.zero = u := by
  cases u with | mk r i =>
    change QC.mk (r + 0) (i + 0) = QC.mk r i
    rw [Q.add_zero, Q.add_zero]

theorem QC.zero_add (u : QC) : QC.zero + u = u := by
  cases u with | mk r i =>
    change QC.mk (0 + r) (0 + i) = QC.mk r i
    rw [Q.zero_add, Q.zero_add]

theorem QC.mul_zero (u : QC) : u * QC.zero = QC.zero := by
  cases u with | mk r i =>
    change QC.mk (r * 0 - i * 0) (r * 0 + i * 0) = QC.mk 0 0
    rw [Q.mul_zero, Q.mul_zero, Q.sub_self, Q.add_zero]

theorem QC.zero_mul (u : QC) : QC.zero * u = QC.zero := by
  cases u with | mk r i =>
    change QC.mk (0 * r - 0 * i) (0 * i + 0 * r) = QC.mk 0 0
    rw [Q.zero_mul, Q.zero_mul, Q.sub_self, Q.add_zero]

theorem QC.one_mul (u : QC) : QC.one * u = u := by
  cases u with | mk r i =>
    change QC.mk (1 * r - 0 * i) (1 * i + 0 * r) = QC.mk r i
    rw [Q.one_mul, Q.one_mul, Q.zero_mul, Q.zero_mul, Q.add_zero, Q.sub_eq_add_neg]
    have hneg0 : -(0 : Q) = 0 := by
      have := Q.add_neg_self (0 : Q); rwa [Q.zero_add] at this
    rw [hneg0, Q.add_zero]

theorem QC.mul_one (u : QC) : u * QC.one = u := by
  cases u with | mk r i =>
    change QC.mk (r * 1 - i * 0) (r * 0 + i * 1) = QC.mk r i
    rw [Q.mul_one, Q.mul_one, Q.mul_zero, Q.mul_zero, Q.zero_add, Q.sub_eq_add_neg]
    have hneg0 : -(0 : Q) = 0 := by
      have := Q.add_neg_self (0 : Q); rwa [Q.zero_add] at this
    rw [hneg0, Q.add_zero]

theorem QC.add_assoc (u v w : QC) : (u + v) + w = u + (v + w) := by
  cases u; cases v; cases w
  change QC.mk ((_ + _) + _) ((_ + _) + _) = QC.mk (_ + (_ + _)) (_ + (_ + _))
  rw [Q.add_assoc, Q.add_assoc]

theorem QC.add_comm (u v : QC) : u + v = v + u := by
  cases u with | mk r1 i1 =>
  cases v with | mk r2 i2 =>
    change QC.mk (r1 + r2) (i1 + i2) = QC.mk (r2 + r1) (i2 + i1)
    rw [Q.add_comm r1 r2, Q.add_comm i1 i2]

theorem QC.mul_add (u v w : QC) : u * (v + w) = u * v + u * w := by
  cases u with | mk a b =>
  cases v with | mk c d =>
  cases w with | mk e f =>
    change QC.mk (a * (c + e) - b * (d + f)) (a * (d + f) + b * (c + e)) =
           QC.mk ((a * c - b * d) + (a * e - b * f)) ((a * d + b * c) + (a * f + b * e))
    congr 1
    · rw [Q.mul_add, Q.mul_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      have hneg_add : ∀ x y : Q, -(x + y) = -x + -y := by
        intro x y
        have h : (x + y) + (-x + -y) = 0 := by
          rw [Q.add_assoc, ← Q.add_assoc y (-x), Q.add_comm y (-x), Q.add_assoc (-x),
              Q.add_neg_self, Q.add_zero, Q.add_neg_self]
        have h2 := congrArg (fun t => -(x + y) + t) h
        rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-(x + y)), Q.add_neg_self, Q.zero_add] at h2
        exact h2.symm
      rw [hneg_add, Q.add_assoc, Q.add_assoc]
      congr 1
      rw [← Q.add_assoc (a * e), Q.add_comm (a * e) (-(b * d)), Q.add_assoc]
    · rw [Q.mul_add, Q.mul_add, Q.add_assoc, Q.add_assoc]
      congr 1
      rw [← Q.add_assoc (a * f), Q.add_comm (a * f) (b * c), Q.add_assoc]

theorem QC.add_mul (u v w : QC) : (u + v) * w = u * w + v * w := by
  cases u with | mk a b =>
  cases v with | mk c d =>
  cases w with | mk e f =>
    change QC.mk ((a + c) * e - (b + d) * f) ((a + c) * f + (b + d) * e) =
           QC.mk ((a * e - b * f) + (c * e - d * f)) ((a * f + b * e) + (c * f + d * e))
    congr 1
    · rw [Q.add_mul, Q.add_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      have hneg_add : ∀ x y : Q, -(x + y) = -x + -y := by
        intro x y
        have h : (x + y) + (-x + -y) = 0 := by
          rw [Q.add_assoc, ← Q.add_assoc y (-x), Q.add_comm y (-x), Q.add_assoc (-x),
              Q.add_neg_self, Q.add_zero, Q.add_neg_self]
        have h2 := congrArg (fun t => -(x + y) + t) h
        rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-(x + y)), Q.add_neg_self, Q.zero_add] at h2
        exact h2.symm
      rw [hneg_add, Q.add_assoc, Q.add_assoc]
      congr 1
      rw [← Q.add_assoc (c * e), Q.add_comm (c * e) (-(b * f)), Q.add_assoc]
    · rw [Q.add_mul, Q.add_mul, Q.add_assoc, Q.add_assoc]
      congr 1
      rw [← Q.add_assoc (c * f), Q.add_comm (c * f) (b * e), Q.add_assoc]

/-! ### Product & Power Derivative Bound Theorems for `Poly2` -/

theorem Poly2.eval_iterDx_add (n : Nat) (p q : Poly2) (x y : Q) :
    (Poly2.iterDx n (.add p q)).eval x y = (Poly2.iterDx n p).eval x y + (Poly2.iterDx n q).eval x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Poly2.dx (Poly2.iterDx n (.add p q))).eval x y = _
    -- Prove structurally that iterDx n (.add p q) = .add (iterDx n p) (iterDx n q)
    have hstruct : ∀ k, Poly2.iterDx k (.add p q) = .add (Poly2.iterDx k p) (Poly2.iterDx k q) := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk => change Poly2.dx (Poly2.iterDx k (.add p q)) = _; rw [ihk]; rfl
    rw [hstruct n]; rfl

theorem Poly2.iterDx_add (n : Nat) (p q : Poly2) :
    Poly2.iterDx n (.add p q) = .add (Poly2.iterDx n p) (Poly2.iterDx n q) := by
  induction n with
  | zero => rfl
  | succ n ih => change Poly2.dx (Poly2.iterDx n (.add p q)) = _; rw [ih]; rfl

theorem Poly2.iterDy_add (n : Nat) (p q : Poly2) :
    Poly2.iterDy n (.add p q) = .add (Poly2.iterDy n p) (Poly2.iterDy n q) := by
  induction n with
  | zero => rfl
  | succ n ih => change Poly2.dy (Poly2.iterDy n (.add p q)) = _; rw [ih]; rfl

theorem Poly2.D_add (a b : Nat) (p q : Poly2) :
    Poly2.D a b (.add p q) = .add (Poly2.D a b p) (Poly2.D a b q) := by
  unfold Poly2.D
  rw [Poly2.iterDy_add, Poly2.iterDx_add]

theorem Poly2.iterDx_succ_shift (k : Nat) (r : Poly2) :
    Poly2.iterDx (k + 1) r = Poly2.iterDx k (Poly2.dx r) := by
  induction k with
  | zero => rfl
  | succ k ih => change Poly2.dx (Poly2.iterDx (k + 1) r) = _; rw [ih]; rfl

theorem Poly2.iterDy_succ_shift (k : Nat) (r : Poly2) :
    Poly2.iterDy (k + 1) r = Poly2.iterDy k (Poly2.dy r) := by
  induction k with
  | zero => rfl
  | succ k ih => change Poly2.dy (Poly2.iterDy (k + 1) r) = _; rw [ih]; rfl

theorem Poly2.derivBounded_mul {p q : Poly2} {x y C1 C2 A B : Q} {M : Nat}
    (hC1 : (0 : Q) ≤ C1) (hC2 : (0 : Q) ≤ C2) (hA : (0 : Q) ≤ A) (hB : (0 : Q) ≤ B)
    (hp : p.DerivBounded x y C1 A M) (hq : q.DerivBounded x y C2 B M) :
    (Poly2.mul p q).DerivBounded x y (C1 * C2) (A + B) M := by
  have hAB : (0 : Q) ≤ A + B := Q.le_trans hA (Q.le_add_of_nonneg_right hB)
  have hmain : ∀ s : Nat, ∀ a b : Nat, a + b = s → ∀ p q : Poly2, ∀ C1 C2 : Q,
      (0 : Q) ≤ C1 → (0 : Q) ≤ C2 →
      (∀ i j, i ≤ a → j ≤ b → ((p.D i j).eval x y).normSq ≤ (C1 * A ^ (i + j)) * (C1 * A ^ (i + j))) →
      (∀ i j, i ≤ a → j ≤ b → ((q.D i j).eval x y).normSq ≤ (C2 * B ^ (i + j)) * (C2 * B ^ (i + j))) →
      (((Poly2.mul p q).D a b).eval x y).normSq ≤
        ((C1 * C2) * (A + B) ^ (a + b)) * ((C1 * C2) * (A + B) ^ (a + b)) := by
    intro s
    induction s with
    | zero =>
      intro a b hab p q C1 C2 hC1 hC2 hp' hq'
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      change ((p.eval x y) * (q.eval x y)).normSq ≤ ((C1 * C2) * 1) * ((C1 * C2) * 1)
      rw [QC.normSq_mul, Q.mul_one]
      have hp0 := hp' 0 0 (Nat.le_refl 0) (Nat.le_refl 0)
      have hq0 := hq' 0 0 (Nat.le_refl 0) (Nat.le_refl 0)
      change (p.eval x y).normSq ≤ (C1 * 1) * (C1 * 1) at hp0
      change (q.eval x y).normSq ≤ (C2 * 1) * (C2 * 1) at hq0
      rw [Q.mul_one] at hp0 hq0
      have h1 := Q.mul_le_mul_of_nonneg_right hp0 (QC.normSq_nonneg (q.eval x y))
      have h2 := Q.mul_le_mul_of_nonneg_left hq0 (Q.mul_nonneg hC1 hC1)
      have hsq : (C1 * C1) * (C2 * C2) = (C1 * C2) * (C1 * C2) := by
        rw [Q.mul_assoc, ← Q.mul_assoc C1 C2 C2, Q.mul_comm C1 C2, Q.mul_assoc C2 C1 C2, ← Q.mul_assoc,
            Q.mul_comm C2 C1]
      exact Q.le_trans (Q.le_trans h1 h2) (by rw [hsq]; exact Q.le_refl _)
    | succ s ih =>
      intro a b hab p q C1 C2 hC1 hC2 hp' hq'
      cases b with
      | succ b =>
        have hstep : Poly2.D a (b + 1) (.mul p q) =
                     .add (Poly2.D a b (.mul p.dy q)) (Poly2.D a b (.mul p q.dy)) := by
          unfold Poly2.D
          rw [Poly2.iterDy_succ_shift b (.mul p q)]
          change Poly2.iterDx a (Poly2.iterDy b (.add (.mul p.dy q) (.mul p q.dy))) = _
          rw [Poly2.iterDy_add, Poly2.iterDx_add]
        rw [hstep]
        change ((Poly2.D a b (.mul p.dy q)).eval x y + (Poly2.D a b (.mul p q.dy)).eval x y).normSq ≤ _
        have hp_dy : ∀ i j, i ≤ a → j ≤ b →
            (((p.dy).D i j).eval x y).normSq ≤ ((C1 * A) * A ^ (i + j)) * ((C1 * A) * A ^ (i + j)) := by
          intro i j hi hj
          have h := hp' i (j + 1) hi (by omega)
          have heq : (p.dy).D i j = p.D i (j + 1) := by
            unfold Poly2.D; rw [Poly2.iterDy_succ_shift]
          rw [heq]
          have hpow : (C1 * A) * A ^ (i + j) = C1 * A ^ (i + (j + 1)) := by
            rw [Nat.add_succ]; change (C1 * A) * A ^ (i + j) = C1 * (A * A ^ (i + j)); rw [Q.mul_assoc]
          rwa [hpow]
        have hq_dy : ∀ i j, i ≤ a → j ≤ b →
            (((q.dy).D i j).eval x y).normSq ≤ ((C2 * B) * B ^ (i + j)) * ((C2 * B) * B ^ (i + j)) := by
          intro i j hi hj
          have h := hq' i (j + 1) hi (by omega)
          have heq : (q.dy).D i j = q.D i (j + 1) := by
            unfold Poly2.D; rw [Poly2.iterDy_succ_shift]
          rw [heq]
          have hpow : (C2 * B) * B ^ (i + j) = C2 * B ^ (i + (j + 1)) := by
            rw [Nat.add_succ]; change (C2 * B) * B ^ (i + j) = C2 * (B * B ^ (i + j)); rw [Q.mul_assoc]
          rwa [hpow]
        have hb1 := ih a b (by omega) p.dy q (C1 * A) C2 (Q.mul_nonneg hC1 hA) hC2 hp_dy
                      (fun i j hi hj => hq' i j hi (by omega))
        have hb2 := ih a b (by omega) p q.dy C1 (C2 * B) hC1 (Q.mul_nonneg hC2 hB)
                      (fun i j hi hj => hp' i j hi (by omega)) hq_dy
        have hsum := QC.normSq_add_le
          (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hC1 hA) hC2) (Q.pow_nonneg hAB (a + b)))
          (Q.mul_nonneg (Q.mul_nonneg hC1 (Q.mul_nonneg hC2 hB)) (Q.pow_nonneg hAB (a + b)))
          hb1 hb2
        have hcomb : ((C1 * A) * C2) * (A + B) ^ (a + b) + (C1 * (C2 * B)) * (A + B) ^ (a + b) =
                     (C1 * C2) * (A + B) ^ (a + (b + 1)) := by
          rw [← Q.add_mul, Q.mul_assoc C1 A C2, Q.mul_comm A C2, ← Q.mul_assoc C1 C2 A,
              ← Q.mul_assoc C1 C2 B, ← Q.mul_add (C1 * C2) A B, Q.mul_assoc (C1 * C2)]
          rw [Nat.add_succ]; rfl
        rwa [hcomb] at hsum
      | zero =>
        cases a with
        | zero => omega
        | succ a =>
          have hstep : Poly2.D (a + 1) 0 (.mul p q) =
                       .add (Poly2.D a 0 (.mul p.dx q)) (Poly2.D a 0 (.mul p q.dx)) := by
            unfold Poly2.D
            change Poly2.iterDx (a + 1) (.mul p q) = _
            rw [Poly2.iterDx_succ_shift a (.mul p q)]
            exact Poly2.iterDx_add a _ _
          rw [hstep]
          change ((Poly2.D a 0 (.mul p.dx q)).eval x y + (Poly2.D a 0 (.mul p q.dx)).eval x y).normSq ≤ _
          have hp_dx : ∀ i j, i ≤ a → j ≤ 0 →
              (((p.dx).D i j).eval x y).normSq ≤ ((C1 * A) * A ^ (i + j)) * ((C1 * A) * A ^ (i + j)) := by
            intro i j hi hj
            have hj0 : j = 0 := by omega
            subst hj0
            have h := hp' (i + 1) 0 (by omega) (Nat.le_refl 0)
            have heq : (p.dx).D i 0 = p.D (i + 1) 0 := by
              unfold Poly2.D; change Poly2.iterDx i p.dx = Poly2.iterDx (i + 1) p
              rw [Poly2.iterDx_succ_shift]
            rw [heq]
            have hpow : (C1 * A) * A ^ (i + 0) = C1 * A ^ (i + 1 + 0) := by
              rw [Nat.add_zero, Nat.add_zero]; change (C1 * A) * A ^ i = C1 * (A * A ^ i); rw [Q.mul_assoc]
            rwa [hpow]
          have hq_dx : ∀ i j, i ≤ a → j ≤ 0 →
              (((q.dx).D i j).eval x y).normSq ≤ ((C2 * B) * B ^ (i + j)) * ((C2 * B) * B ^ (i + j)) := by
            intro i j hi hj
            have hj0 : j = 0 := by omega
            subst hj0
            have h := hq' (i + 1) 0 (by omega) (Nat.le_refl 0)
            have heq : (q.dx).D i 0 = q.D (i + 1) 0 := by
              unfold Poly2.D; change Poly2.iterDx i q.dx = Poly2.iterDx (i + 1) q
              rw [Poly2.iterDx_succ_shift]
            rw [heq]
            have hpow : (C2 * B) * B ^ (i + 0) = C2 * B ^ (i + 1 + 0) := by
              rw [Nat.add_zero, Nat.add_zero]; change (C2 * B) * B ^ i = C2 * (B * B ^ i); rw [Q.mul_assoc]
            rwa [hpow]
          have hb1 := ih a 0 (by omega) p.dx q (C1 * A) C2 (Q.mul_nonneg hC1 hA) hC2 hp_dx
                        (fun i j hi hj => hq' i j (by omega) hj)
          have hb2 := ih a 0 (by omega) p q.dx C1 (C2 * B) hC1 (Q.mul_nonneg hC2 hB)
                        (fun i j hi hj => hp' i j (by omega) hj) hq_dx
          have hsum := QC.normSq_add_le
            (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hC1 hA) hC2) (Q.pow_nonneg hAB (a + 0)))
            (Q.mul_nonneg (Q.mul_nonneg hC1 (Q.mul_nonneg hC2 hB)) (Q.pow_nonneg hAB (a + 0)))
            hb1 hb2
          have hcomb : ((C1 * A) * C2) * (A + B) ^ (a + 0) + (C1 * (C2 * B)) * (A + B) ^ (a + 0) =
                       (C1 * C2) * (A + B) ^ (a + 1 + 0) := by
            rw [← Q.add_mul, Q.mul_assoc C1 A C2, Q.mul_comm A C2, ← Q.mul_assoc C1 C2 A,
                ← Q.mul_assoc C1 C2 B, ← Q.mul_add (C1 * C2) A B, Q.mul_assoc (C1 * C2)]
            rw [Nat.add_zero, Nat.add_zero]; rfl
          rwa [hcomb] at hsum
  intro a b hab
  exact hmain (a + b) a b rfl p q C1 C2 hC1 hC2
    (fun i j hi hj => hp i j (by omega))
    (fun i j hi hj => hq i j (by omega))

theorem Poly2.derivBounded_pow {p : Poly2} {x y C A : Q} {M : Nat}
    (hC : (0 : Q) ≤ C) (hA : (0 : Q) ≤ A) (hp : p.DerivBounded x y C A M) (r : Nat) :
    (p.pow r).DerivBounded x y (C ^ r) (Q.ofNat r * A) M := by
  induction r with
  | zero =>
    intro a b _
    cases b with
    | succ b =>
      have hz : ((Poly2.const QC.one).D a (b + 1)).eval x y = QC.zero := by
        unfold Poly2.D
        rw [Poly2.iterDy_succ_shift]
        change (Poly2.iterDx a (Poly2.iterDy b (.const QC.zero))).eval x y = QC.zero
        have hcz : ∀ k, Poly2.iterDy k (.const QC.zero) = .const QC.zero := by
          intro k; induction k with | zero => rfl | succ k ihk => change Poly2.dy _ = _; rw [ihk]; rfl
        have hczx : ∀ k, Poly2.iterDx k (.const QC.zero) = .const QC.zero := by
          intro k; induction k with | zero => rfl | succ k ihk => change Poly2.dx _ = _; rw [ihk]; rfl
        rw [hcz, hczx]; rfl
      change ((Poly2.const QC.one).D a (b + 1) |>.eval x y).normSq ≤ _
      rw [hz, QC.normSq_zero]
      exact Q.sq_nonneg _
    | zero =>
      cases a with
      | zero =>
        change (QC.one).normSq ≤ (1 * 1) * (1 * 1)
        rw [QC.normSq_one, Q.one_mul, Q.one_mul]
        exact Q.le_refl 1
      | succ a =>
        have hz : ((Poly2.const QC.one).D (a + 1) 0).eval x y = QC.zero := by
          unfold Poly2.D
          change (Poly2.iterDx (a + 1) (.const QC.one)).eval x y = QC.zero
          rw [Poly2.iterDx_succ_shift]
          have hczx : ∀ k, Poly2.iterDx k (.const QC.zero) = .const QC.zero := by
            intro k; induction k with | zero => rfl | succ k ihk => change Poly2.dx _ = _; rw [ihk]; rfl
          change (Poly2.iterDx a (.const QC.zero)).eval x y = QC.zero
          rw [hczx]; rfl
        change ((Poly2.const QC.one).D (a + 1) 0 |>.eval x y).normSq ≤ _
        rw [hz, QC.normSq_zero]
        exact Q.sq_nonneg _
  | succ r ih =>
    have hmul := Poly2.derivBounded_mul hC (Q.pow_nonneg hC r) hA
      (Q.mul_nonneg (Q.zero_le_ofNat r) hA) hp ih
    have hcoeff : A + Q.ofNat r * A = Q.ofNat (r + 1) * A := by
      rw [Q.ofNat_add r 1, Q.add_mul, Q.add_comm]
      change Q.ofNat r * A + A = Q.ofNat r * A + 1 * A
      rw [Q.one_mul]
    rw [hcoeff] at hmul
    exact hmul

/-- Product vanishing rule: if `p` vanishes to order `m1` and `q` to order `m2` at `(x, y)`,
    then `p * q` vanishes to order `m1 + m2` at `(x, y)`. -/
theorem Poly2.eval_D_mul_vanish {x y : Q} :
    ∀ s : Nat, ∀ a b : Nat, a + b = s → ∀ p q : Poly2, ∀ m1 m2 : Nat,
      a + b < m1 + m2 →
      (∀ i j, i ≤ a → j ≤ b → i + j < m1 → ((p.D i j).eval x y) = QC.zero) →
      (∀ i j, i ≤ a → j ≤ b → i + j < m2 → ((q.D i j).eval x y) = QC.zero) →
      (((Poly2.mul p q).D a b).eval x y) = QC.zero := by
  intro s
  induction s with
  | zero =>
    intro a b hab p q m1 m2 hlt hp hq
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    change p.eval x y * q.eval x y = QC.zero
    by_cases hm1 : 0 < m1
    · have hp0 : p.eval x y = QC.zero := hp 0 0 (Nat.le_refl 0) (Nat.le_refl 0) hm1
      rw [hp0, QC.zero_mul]
    · have hm2 : 0 < m2 := by omega
      have hq0 : q.eval x y = QC.zero := hq 0 0 (Nat.le_refl 0) (Nat.le_refl 0) hm2
      rw [hq0, QC.mul_zero]
  | succ s ih =>
    intro a b hab p q m1 m2 hlt hp hq
    cases b with
    | succ b =>
      have hstep : Poly2.D a (b + 1) (.mul p q) =
                   .add (Poly2.D a b (.mul p.dy q)) (Poly2.D a b (.mul p q.dy)) := by
        unfold Poly2.D
        rw [Poly2.iterDy_succ_shift b (.mul p q)]
        change Poly2.iterDx a (Poly2.iterDy b (.add (.mul p.dy q) (.mul p q.dy))) = _
        rw [Poly2.iterDy_add, Poly2.iterDx_add]
      rw [hstep]
      change (Poly2.D a b (.mul p.dy q)).eval x y + (Poly2.D a b (.mul p q.dy)).eval x y = QC.zero
      have h1 : (Poly2.D a b (.mul p.dy q)).eval x y = QC.zero :=
        ih a b (by omega) p.dy q (m1 - 1) m2 (by omega)
          (fun i j hi hj hij => by
            have heq : (p.dy).D i j = p.D i (j + 1) := by unfold Poly2.D; rw [Poly2.iterDy_succ_shift]
            rw [heq]; exact hp i (j + 1) hi (by omega) (by omega))
          (fun i j hi hj hij => hq i j hi (by omega) hij)
      have h2 : (Poly2.D a b (.mul p q.dy)).eval x y = QC.zero :=
        ih a b (by omega) p q.dy m1 (m2 - 1) (by omega)
          (fun i j hi hj hij => hp i j hi (by omega) hij)
          (fun i j hi hj hij => by
            have heq : (q.dy).D i j = q.D i (j + 1) := by unfold Poly2.D; rw [Poly2.iterDy_succ_shift]
            rw [heq]; exact hq i (j + 1) hi (by omega) (by omega))
      rw [h1, h2, QC.zero_add]
    | zero =>
      cases a with
      | zero => omega
      | succ a =>
        have hstep : Poly2.D (a + 1) 0 (.mul p q) =
                     .add (Poly2.D a 0 (.mul p.dx q)) (Poly2.D a 0 (.mul p q.dx)) := by
          unfold Poly2.D
          change Poly2.iterDx (a + 1) (.mul p q) = _
          rw [Poly2.iterDx_succ_shift a (.mul p q)]
          exact Poly2.iterDx_add a _ _
        rw [hstep]
        change (Poly2.D a 0 (.mul p.dx q)).eval x y + (Poly2.D a 0 (.mul p q.dx)).eval x y = QC.zero
        have h1 : (Poly2.D a 0 (.mul p.dx q)).eval x y = QC.zero :=
          ih a 0 (by omega) p.dx q (m1 - 1) m2 (by omega)
            (fun i j hi hj hij => by
              have hj0 : j = 0 := by omega
              subst hj0
              have heq : (p.dx).D i 0 = p.D (i + 1) 0 := by
                unfold Poly2.D; change Poly2.iterDx i p.dx = Poly2.iterDx (i + 1) p
                rw [Poly2.iterDx_succ_shift]
              rw [heq]; exact hp (i + 1) 0 (by omega) (Nat.le_refl 0) (by omega))
            (fun i j hi hj hij => hq i j (by omega) hj hij)
        have h2 : (Poly2.D a 0 (.mul p q.dx)).eval x y = QC.zero :=
          ih a 0 (by omega) p q.dx m1 (m2 - 1) (by omega)
            (fun i j hi hj hij => hp i j (by omega) hj hij)
            (fun i j hi hj hij => by
              have hj0 : j = 0 := by omega
              subst hj0
              have heq : (q.dx).D i 0 = q.D (i + 1) 0 := by
                unfold Poly2.D; change Poly2.iterDx i q.dx = Poly2.iterDx (i + 1) q
                rw [Poly2.iterDx_succ_shift]
              rw [heq]; exact hq (i + 1) 0 (by omega) (Nat.le_refl 0) (by omega))
        rw [h1, h2, QC.zero_add]

/-- Vanishing of all derivatives of `p^r` of order `< r` wherever `p(x, y) = 0`.
    This certifies that `ψ_{k,m}` belongs to `C_0^m(𝔻)` (zero on the boundary of `J_k`). -/
theorem Poly2.eval_D_pow_eq_zero {p : Poly2} {x y : Q} (hp : p.eval x y = QC.zero) :
    ∀ r a b : Nat, a + b < r → ((p.pow r).D a b).eval x y = QC.zero := by
  intro r
  induction r with
  | zero => intro a b h; omega
  | succ r ih =>
    intro a b hab
    exact Poly2.eval_D_mul_vanish (a + b) a b rfl p (p.pow r) 1 r (by omega)
      (fun i j _ _ hij => by
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst hi0; subst hj0; exact hp)
      (fun i j _ _ hij => ih i j hij)

/-- Degree bound predicate: all derivatives of order `> d` vanish at `(x, y)`. -/
def Poly2.HasDeg (p : Poly2) (x y : Q) (d : Nat) : Prop :=
  ∀ a b : Nat, d < a + b → ((p.D a b).eval x y) = QC.zero

theorem Poly2.hasDeg_const (c : QC) (x y : Q) : (Poly2.const c).HasDeg x y 0 := by
  intro a b hab
  have hcz_y : ∀ k, Poly2.iterDy k (.const QC.zero) = .const QC.zero := by
    intro k; induction k with | zero => rfl | succ k ih => change Poly2.dy _ = _; rw [ih]; rfl
  have hcz_x : ∀ k, Poly2.iterDx k (.const QC.zero) = .const QC.zero := by
    intro k; induction k with | zero => rfl | succ k ih => change Poly2.dx _ = _; rw [ih]; rfl
  cases b with
  | succ b =>
    unfold Poly2.D; rw [Poly2.iterDy_succ_shift]; change (Poly2.iterDx a (Poly2.iterDy b (.const QC.zero))).eval x y = _
    rw [hcz_y, hcz_x]; rfl
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      unfold Poly2.D; change (Poly2.iterDx (a + 1) (.const c)).eval x y = _
      rw [Poly2.iterDx_succ_shift]; change (Poly2.iterDx a (.const QC.zero)).eval x y = _
      rw [hcz_x]; rfl

theorem Poly2.hasDeg_varX (x y : Q) : Poly2.varX.HasDeg x y 1 := by
  intro a b hab
  cases b with
  | succ b =>
    unfold Poly2.D; rw [Poly2.iterDy_succ_shift]
    change ((Poly2.const QC.zero).D a b).eval x y = QC.zero
    by_cases h0 : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
    · exact Poly2.hasDeg_const QC.zero x y a b (by omega)
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      cases a with
      | zero => omega
      | succ a =>
        unfold Poly2.D; change (Poly2.iterDx (a + 2) Poly2.varX).eval x y = QC.zero
        rw [Poly2.iterDx_succ_shift]
        change ((Poly2.const QC.one).D (a + 1) 0).eval x y = QC.zero
        exact Poly2.hasDeg_const QC.one x y (a + 1) 0 (by omega)

theorem Poly2.hasDeg_varY (x y : Q) : Poly2.varY.HasDeg x y 1 := by
  intro a b hab
  cases b with
  | zero =>
    cases a with
    | zero => omega
    | succ a =>
      unfold Poly2.D; change (Poly2.iterDx (a + 1) Poly2.varY).eval x y = QC.zero
      rw [Poly2.iterDx_succ_shift]
      change ((Poly2.const QC.zero).D a 0).eval x y = QC.zero
      cases a with
      | zero => rfl
      | succ a => exact Poly2.hasDeg_const QC.zero x y (a + 1) 0 (by omega)
  | succ b =>
    unfold Poly2.D; rw [Poly2.iterDy_succ_shift]
    change ((Poly2.const QC.one).D a b).eval x y = QC.zero
    exact Poly2.hasDeg_const QC.one x y a b (by omega)

theorem Poly2.hasDeg_mono {p : Poly2} {x y : Q} {d1 d2 : Nat} (h : p.HasDeg x y d1) (hle : d1 ≤ d2) :
    p.HasDeg x y d2 :=
  fun a b hab => h a b (by omega)

theorem Poly2.hasDeg_add {p q : Poly2} {x y : Q} {d : Nat} (hp : p.HasDeg x y d) (hq : q.HasDeg x y d) :
    (Poly2.add p q).HasDeg x y d := by
  intro a b hab
  rw [Poly2.D_add]
  change (p.D a b).eval x y + (q.D a b).eval x y = QC.zero
  rw [hp a b hab, hq a b hab, QC.zero_add]

theorem Poly2.hasDeg_mul_aux {x y : Q} :
    ∀ s : Nat, ∀ a b : Nat, a + b = s → ∀ p q : Poly2, ∀ d1 d2 : Nat,
      d1 + d2 < a + b →
      (∀ i j, i ≤ a → j ≤ b → d1 < i + j → ((p.D i j).eval x y) = QC.zero) →
      (∀ i j, i ≤ a → j ≤ b → d2 < i + j → ((q.D i j).eval x y) = QC.zero) →
      (((Poly2.mul p q).D a b).eval x y) = QC.zero := by
  intro s
  induction s with
  | zero => intro a b hab _ _ d1 d2 hlt _ _; omega
  | succ s ih =>
    intro a b hab p q d1 d2 hlt hp hq
    cases b with
    | succ b =>
      have hstep : Poly2.D a (b + 1) (.mul p q) =
                   .add (Poly2.D a b (.mul p.dy q)) (Poly2.D a b (.mul p q.dy)) := by
        unfold Poly2.D; rw [Poly2.iterDy_succ_shift b (.mul p q)]
        change Poly2.iterDx a (Poly2.iterDy b (.add (.mul p.dy q) (.mul p q.dy))) = _
        rw [Poly2.iterDy_add, Poly2.iterDx_add]
      rw [hstep]
      change (Poly2.D a b (.mul p.dy q)).eval x y + (Poly2.D a b (.mul p q.dy)).eval x y = QC.zero
      have h1 : (Poly2.D a b (.mul p.dy q)).eval x y = QC.zero := by
        cases d1 with
        | zero =>
          exact Poly2.eval_D_mul_vanish (a + b) a b rfl p.dy q (a + b + 1) 0 (by omega)
            (fun i j hi hj _ => by
              have heq : (p.dy).D i j = p.D i (j + 1) := by unfold Poly2.D; rw [Poly2.iterDy_succ_shift]
              rw [heq]; exact hp i (j + 1) hi (by omega) (by omega))
            (fun _ _ _ _ hij => by omega)
        | succ d1' =>
          exact ih a b (by omega) p.dy q d1' d2 (by omega)
            (fun i j hi hj hij => by
              have heq : (p.dy).D i j = p.D i (j + 1) := by unfold Poly2.D; rw [Poly2.iterDy_succ_shift]
              rw [heq]; exact hp i (j + 1) hi (by omega) (by omega))
            (fun i j hi hj hij => hq i j hi (by omega) hij)
      have h2 : (Poly2.D a b (.mul p q.dy)).eval x y = QC.zero := by
        cases d2 with
        | zero =>
          exact Poly2.eval_D_mul_vanish (a + b) a b rfl p q.dy 0 (a + b + 1) (by omega)
            (fun _ _ _ _ hij => by omega)
            (fun i j hi hj _ => by
              have heq : (q.dy).D i j = q.D i (j + 1) := by unfold Poly2.D; rw [Poly2.iterDy_succ_shift]
              rw [heq]; exact hq i (j + 1) hi (by omega) (by omega))
        | succ d2' =>
          exact ih a b (by omega) p q.dy d1 d2' (by omega)
            (fun i j hi hj hij => hp i j hi (by omega) hij)
            (fun i j hi hj hij => by
              have heq : (q.dy).D i j = q.D i (j + 1) := by unfold Poly2.D; rw [Poly2.iterDy_succ_shift]
              rw [heq]; exact hq i (j + 1) hi (by omega) (by omega))
      rw [h1, h2, QC.zero_add]
    | zero =>
      cases a with
      | zero => omega
      | succ a =>
        have hstep : Poly2.D (a + 1) 0 (.mul p q) =
                     .add (Poly2.D a 0 (.mul p.dx q)) (Poly2.D a 0 (.mul p q.dx)) := by
          unfold Poly2.D; change Poly2.iterDx (a + 1) (.mul p q) = _
          rw [Poly2.iterDx_succ_shift a (.mul p q)]; exact Poly2.iterDx_add a _ _
        rw [hstep]
        change (Poly2.D a 0 (.mul p.dx q)).eval x y + (Poly2.D a 0 (.mul p q.dx)).eval x y = QC.zero
        have h1 : (Poly2.D a 0 (.mul p.dx q)).eval x y = QC.zero := by
          cases d1 with
          | zero =>
            exact Poly2.eval_D_mul_vanish (a + 0) a 0 rfl p.dx q (a + 1) 0 (by omega)
              (fun i j hi hj _ => by
                have hj0 : j = 0 := by omega
                subst hj0
                have heq : (p.dx).D i 0 = p.D (i + 1) 0 := by
                  unfold Poly2.D; change Poly2.iterDx i p.dx = Poly2.iterDx (i + 1) p
                  rw [Poly2.iterDx_succ_shift]
                rw [heq]; exact hp (i + 1) 0 (by omega) (Nat.le_refl 0) (by omega))
              (fun _ _ _ _ hij => by omega)
          | succ d1' =>
            exact ih a 0 (by omega) p.dx q d1' d2 (by omega)
              (fun i j hi hj hij => by
                have hj0 : j = 0 := by omega
                subst hj0
                have heq : (p.dx).D i 0 = p.D (i + 1) 0 := by
                  unfold Poly2.D; change Poly2.iterDx i p.dx = Poly2.iterDx (i + 1) p
                  rw [Poly2.iterDx_succ_shift]
                rw [heq]; exact hp (i + 1) 0 (by omega) (Nat.le_refl 0) (by omega))
              (fun i j hi hj hij => hq i j (by omega) hj hij)
        have h2 : (Poly2.D a 0 (.mul p q.dx)).eval x y = QC.zero := by
          cases d2 with
          | zero =>
            exact Poly2.eval_D_mul_vanish (a + 0) a 0 rfl p q.dx 0 (a + 1) (by omega)
              (fun _ _ _ _ hij => by omega)
              (fun i j hi hj _ => by
                have hj0 : j = 0 := by omega
                subst hj0
                have heq : (q.dx).D i 0 = q.D (i + 1) 0 := by
                  unfold Poly2.D; change Poly2.iterDx i q.dx = Poly2.iterDx (i + 1) q
                  rw [Poly2.iterDx_succ_shift]
                rw [heq]; exact hq (i + 1) 0 (by omega) (Nat.le_refl 0) (by omega))
          | succ d2' =>
            exact ih a 0 (by omega) p q.dx d1 d2' (by omega)
              (fun i j hi hj hij => hp i j (by omega) hj hij)
              (fun i j hi hj hij => by
                have hj0 : j = 0 := by omega
                subst hj0
                have heq : (q.dx).D i 0 = q.D (i + 1) 0 := by
                  unfold Poly2.D; change Poly2.iterDx i q.dx = Poly2.iterDx (i + 1) q
                  rw [Poly2.iterDx_succ_shift]
                rw [heq]; exact hq (i + 1) 0 (by omega) (Nat.le_refl 0) (by omega))
        rw [h1, h2, QC.zero_add]

theorem Poly2.hasDeg_mul {p q : Poly2} {x y : Q} {d1 d2 : Nat}
    (hp : p.HasDeg x y d1) (hq : q.HasDeg x y d2) :
    (Poly2.mul p q).HasDeg x y (d1 + d2) :=
  fun a b hab => Poly2.hasDeg_mul_aux (a + b) a b rfl p q d1 d2 hab
    (fun i j _ _ hij => hp i j hij) (fun i j _ _ hij => hq i j hij)

/-! ## Section 4: The Counterexample Symbol `a`, Annulus Geometry, and `L^1` Integrability -/

/-- Half-frequency `H_k = 4 k^2 2^k` (so `N_k = 2 H_k = 8 k^2 2^k` is even). -/
def Hk (k : Nat) : Nat := 4 * k * k * 2 ^ k
/-- Angular frequency `N_k = 2 H_k = 8 k^2 2^k`. -/
def Nk (k : Nat) : Nat := 2 * Hk k
/-- Amplitude `M_k = 2^k`. -/
def Mk (k : Nat) : Nat := 2 ^ k
/-- Annulus center in `s = |z|^2`: `s_k = 1 - 3 / 2^(k+2)`. -/
def sk (k : Nat) : Q := 1 - (3 : Q) / (2 : Q) ^ (k + 2)
/-- Annulus half-width in `s = |z|^2`: `ε_k = 1 / N_k`. -/
def epsk (k : Nat) : Q := (1 : Q) / Q.ofNat (Nk k)
/-- Lower and upper radial-squared endpoints of `J_k = [s_k - ε_k, s_k + ε_k]`. -/
def sLo (k : Nat) : Q := sk k - epsk k
def sHi (k : Nat) : Q := sk k + epsk k
/-- Membership in the `k`-th annulus `J_k`. -/
def InAnnulus (k : Nat) (s : Q) : Prop := sLo k ≤ s ∧ s ≤ sHi k

theorem Hk_ge_eight {k : Nat} (hk : 1 ≤ k) : 8 ≤ Hk k := by
  unfold Hk
  have h1 : 1 ≤ k * k := Nat.mul_pos hk hk
  have h2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact this
  have h3 : 4 * k * k = 4 * (k * k) := Nat.mul_assoc 4 k k
  rw [h3]
  have h4 : 4 ≤ 4 * (k * k) := Nat.le_mul_of_pos_right 4 h1
  exact Nat.le_trans (by decide : 8 ≤ 4 * 2) (Nat.mul_le_mul h4 h2)

theorem Nk_pos {k : Nat} (hk : 1 ≤ k) : 0 < Nk k := by
  unfold Nk; have := Hk_ge_eight hk; omega

theorem sk_ge_half {k : Nat} (hk : 1 ≤ k) : (1 : Q) / 2 ≤ sk k := by
  unfold sk
  have hpow : (0 : Q) < (2 : Q) ^ (k + 2) := Q.pow_pos Q.zero_lt_two (k + 2)
  have hge8 : (8 : Q) ≤ (2 : Q) ^ (k + 2) := by
    have h2 : (2 : Q) ^ (k + 2) = Q.ofNat (2 ^ (k + 2)) := (Q.ofNat_pow 2 (k + 2)).symm
    rw [h2]
    apply Q.ofNat_le
    have : 2 ^ 3 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact this
  have hfrac : (3 : Q) / (2 : Q) ^ (k + 2) ≤ (1 : Q) / 2 := by
    rw [Q.div_le_iff hpow]
    have hr : (1 : Q) / 2 * (2 : Q) ^ (k + 2) = (2 : Q) ^ (k + 2) / 2 := by
      change (1 * Q.inv 2) * _ = _ * Q.inv 2; rw [Q.one_mul, Q.mul_comm]
    rw [hr, Q.le_div_iff Q.zero_lt_two]
    have h32 : (3 : Q) * 2 = 6 := (Q.ofNat_mul 3 2).symm
    rw [h32]
    exact Q.le_trans (Q.ofNat_le (by decide : 6 ≤ 8)) hge8
  -- 1/2 <= 1 - 3/2^(k+2) <-> 3/2^(k+2) <= 1 - 1/2 = 1/2
  have h1half : (1 : Q) - (1 : Q) / 2 = (1 : Q) / 2 := by
    have h1 : ((1 : Q) - (1 : Q) / 2) * 2 = 1 := by
      rw [Q.sub_mul, Q.one_mul, Q.div_mul_cancel Q.zero_lt_two.2.symm]
      have h11 : (1 : Q) + 1 = 2 := (Q.ofNat_add 1 1).symm
      rw [← h11, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_self, Q.add_zero]
    have eq2 := congrArg (fun t => t / 2) h1
    simpa only [Q.mul_div_cancel Q.zero_lt_two.2.symm] using eq2
  have hadd := Q.add_le_add_right hfrac ((1 : Q) - (3 : Q) / (2 : Q) ^ (k + 2) - (1 : Q) / 2)
  -- Simpler: use sub_nonneg_iff
  rw [← Q.sub_nonneg_iff]
  have hdiff : (1 - (3 : Q) / (2 : Q) ^ (k + 2)) - (1 : Q) / 2 = (1 : Q) / 2 - (3 : Q) / (2 : Q) ^ (k + 2) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-((3 : Q) / (2 : Q) ^ (k + 2))),
        ← Q.add_assoc, ← Q.sub_eq_add_neg 1, h1half, ← Q.sub_eq_add_neg]
  rw [hdiff, Q.sub_nonneg_iff]
  exact hfrac

theorem epsk_lt_quarter_dyadic {k : Nat} (hk : 1 ≤ k) :
    epsk k < (1 : Q) / (2 : Q) ^ (k + 2) := by
  unfold epsk
  have hNpos : (0 : Q) < Q.ofNat (Nk k) := Q.zero_lt_ofNat (Nk_pos hk)
  have h2pos : (0 : Q) < (2 : Q) ^ (k + 2) := Q.pow_pos Q.zero_lt_two (k + 2)
  have hlt_nat : 2 ^ (k + 2) < Nk k := by
    unfold Nk Hk
    have hpow : 2 ^ (k + 2) = 4 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    rw [hpow]
    have h1 : 1 ≤ k * k := Nat.mul_pos hk hk
    have h2 : 8 * (k * k) * 2 ^ k = 2 * (4 * k * k * 2 ^ k) := by
      rw [Nat.mul_assoc 4 k k, ← Nat.mul_assoc 2 (4 * (k * k)) (2 ^ k), ← Nat.mul_assoc 2 4 (k * k)]
    rw [← h2]
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    have h48 : 4 < 8 * (k * k) := by omega
    exact Nat.mul_lt_mul_of_pos_right h48 hp
  have hlt_q : (2 : Q) ^ (k + 2) < Q.ofNat (Nk k) := by
    rw [Q.two_pow_eq]
    exact Q.ofNat_lt hlt_nat
  refine ⟨?_, ?_⟩
  · change (1 : Q) / Q.ofNat (Nk k) ≤ (1 : Q) / (2 : Q) ^ (k + 2)
    rw [Q.div_le_iff hNpos]
    have hr : (1 : Q) / (2 : Q) ^ (k + 2) * Q.ofNat (Nk k) = Q.ofNat (Nk k) / (2 : Q) ^ (k + 2) := by
      change (1 * Q.inv _) * _ = _ * Q.inv _; rw [Q.one_mul, Q.mul_comm]
    rw [hr, Q.le_div_iff h2pos, Q.one_mul]
    exact hlt_q.1
  · intro heq
    have h1 := congrArg (fun t => t * (Q.ofNat (Nk k) * (2 : Q) ^ (k + 2))) heq
    rw [← Q.mul_assoc, Q.div_mul_cancel hNpos.2.symm, Q.one_mul,
        Q.mul_comm (Q.ofNat (Nk k)) ((2 : Q) ^ (k + 2)),
        ← Q.mul_assoc, Q.div_mul_cancel h2pos.2.symm, Q.one_mul] at h1
    exact hlt_q.2 h1

/-- Strict containment of `J_k` inside the dyadic interval `(1 - 2^(-k), 1 - 2^(-(k+1)))`. -/
theorem annulus_strict_bounds {k : Nat} (hk : 1 ≤ k) :
    (1 : Q) - (1 : Q) / (2 : Q) ^ k < sLo k ∧
    sLo k < sHi k ∧
    sHi k < (1 : Q) - (1 : Q) / (2 : Q) ^ (k + 1) := by
  have h2pos : (0 : Q) < (2 : Q) ^ (k + 2) := Q.pow_pos Q.zero_lt_two (k + 2)
  have h2kpos : (0 : Q) < (2 : Q) ^ k := Q.pow_pos Q.zero_lt_two k
  have h2k1pos : (0 : Q) < (2 : Q) ^ (k + 1) := Q.pow_pos Q.zero_lt_two (k + 1)
  have heps : epsk k < (1 : Q) / (2 : Q) ^ (k + 2) := epsk_lt_quarter_dyadic hk
  have heps_pos : (0 : Q) < epsk k := Q.div_pos Q.zero_lt_one (Q.zero_lt_ofNat (Nk_pos hk))
  -- 1/2^k = 4/2^(k+2) and 1/2^(k+1) = 2/2^(k+2)
  have h4eq : (1 : Q) / (2 : Q) ^ k = (4 : Q) / (2 : Q) ^ (k + 2) := by
    have hpow : (2 : Q) ^ (k + 2) = 4 * (2 : Q) ^ k := by
      change (2 : Q) * (2 * (2 : Q) ^ k) = 4 * (2 : Q) ^ k
      rw [← Q.mul_assoc]; congr 1
    have hm : ((1 : Q) / (2 : Q) ^ k) * (2 : Q) ^ (k + 2) = 4 := by
      rw [hpow, Q.mul_comm (4 : Q), ← Q.mul_assoc, Q.div_mul_cancel h2kpos.2.symm, Q.one_mul]
    have eq1 : ((1 : Q) / (2 : Q) ^ k) * (2 : Q) ^ (k + 2) =
               ((4 : Q) / (2 : Q) ^ (k + 2)) * (2 : Q) ^ (k + 2) := by
      rw [hm, Q.div_mul_cancel h2pos.2.symm]
    have eq2 := congrArg (fun t => t / (2 : Q) ^ (k + 2)) eq1
    simpa only [Q.mul_div_cancel h2pos.2.symm] using eq2
  have h2eq : (1 : Q) / (2 : Q) ^ (k + 1) = (2 : Q) / (2 : Q) ^ (k + 2) := by
    have hpow : (2 : Q) ^ (k + 2) = 2 * (2 : Q) ^ (k + 1) := rfl
    have hm : ((1 : Q) / (2 : Q) ^ (k + 1)) * (2 : Q) ^ (k + 2) = 2 := by
      rw [hpow, Q.mul_comm (2 : Q), ← Q.mul_assoc, Q.div_mul_cancel h2k1pos.2.symm, Q.one_mul]
    have eq1 : ((1 : Q) / (2 : Q) ^ (k + 1)) * (2 : Q) ^ (k + 2) =
               ((2 : Q) / (2 : Q) ^ (k + 2)) * (2 : Q) ^ (k + 2) := by
      rw [hm, Q.div_mul_cancel h2pos.2.symm]
    have eq2 := congrArg (fun t => t / (2 : Q) ^ (k + 2)) eq1
    simpa only [Q.mul_div_cancel h2pos.2.symm] using eq2
  have hadd_div : ∀ a b : Q, a / (2 : Q) ^ (k + 2) + b / (2 : Q) ^ (k + 2) = (a + b) / (2 : Q) ^ (k + 2) := by
    intro a b; change a * Q.inv _ + b * Q.inv _ = (a + b) * Q.inv _; rw [Q.add_mul]
  refine ⟨?_, ?_, ?_⟩
  · unfold sLo sk
    rw [h4eq]
    have hdiff : (1 - (3 : Q) / (2 : Q) ^ (k + 2) - epsk k) - (1 - (4 : Q) / (2 : Q) ^ (k + 2)) =
                 (1 : Q) / (2 : Q) ^ (k + 2) - epsk k := by
      have h43 : (4 : Q) / (2 : Q) ^ (k + 2) = (3 : Q) / (2 : Q) ^ (k + 2) + (1 : Q) / (2 : Q) ^ (k + 2) := by
        rw [hadd_div]; congr 1
      rw [h43, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.neg_add 1, Q.neg_neg]
      generalize (3 : Q) / (2 : Q) ^ (k + 2) = a
      generalize (1 : Q) / (2 : Q) ^ (k + 2) = b
      generalize epsk k = e
      calc (1 + -a + -e) + (-1 + (a + b))
          = ((1 + -1) + (-a + a)) + (b + -e) := by
              have h4 : ∀ p q r s : Q, (p + q) + (r + s) = (p + r) + (q + s) := by
                intro p q r s
                rw [Q.add_assoc, ← Q.add_assoc q r s, Q.add_comm q r, Q.add_assoc r q s, ← Q.add_assoc]
              calc (1 + -a + -e) + (-1 + (a + b))
                  = (1 + (-a + -e)) + (-1 + (a + b)) := by rw [Q.add_assoc 1 (-a) (-e)]
                _ = (1 + -1) + ((-a + -e) + (a + b)) := h4 _ _ _ _
                _ = (1 + -1) + ((-a + a) + (-e + b)) := by rw [h4 (-a) (-e) a b]
                _ = ((1 + -1) + (-a + a)) + (b + -e) := by rw [← Q.add_assoc, Q.add_comm (-e) b]
        _ = b + -e := by
              rw [Q.add_neg_self, Q.add_comm (-a) a, Q.add_neg_self, Q.zero_add, Q.zero_add]
    have hpos : (0 : Q) < (1 : Q) / (2 : Q) ^ (k + 2) - epsk k := by
      refine ⟨Q.sub_nonneg_iff.mpr heps.1, fun h0 => heps.2 ?_⟩
      have := congrArg (fun t => t + epsk k) h0.symm
      rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(epsk k)), Q.add_neg_self, Q.add_zero] at this
      exact this.symm
    rw [← hdiff] at hpos
    refine ⟨Q.sub_nonneg_iff.mp hpos.1, fun heq => hpos.2 ?_⟩
    rw [heq, Q.sub_self]
  · unfold sLo sHi
    have hdiff : (sk k + epsk k) - (sk k - epsk k) = epsk k + epsk k := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
      generalize sk k = s; generalize epsk k = e
      calc (s + e) + (-s + e) = (s + -s) + (e + e) := by
            rw [Q.add_assoc, ← Q.add_assoc e (-s) e, Q.add_comm e (-s), Q.add_assoc (-s) e e, ← Q.add_assoc]
        _ = e + e := by rw [Q.add_neg_self, Q.zero_add]
    have hpos : (0 : Q) < epsk k + epsk k :=
      Q.lt_of_lt_of_le heps_pos (Q.le_add_of_nonneg_right heps_pos.1)
    rw [← hdiff] at hpos
    refine ⟨Q.sub_nonneg_iff.mp hpos.1, fun heq => hpos.2 ?_⟩
    rw [heq, Q.sub_self]
  · unfold sHi sk
    rw [h2eq]
    have hdiff : (1 - (2 : Q) / (2 : Q) ^ (k + 2)) - (1 - (3 : Q) / (2 : Q) ^ (k + 2) + epsk k) =
                 (1 : Q) / (2 : Q) ^ (k + 2) - epsk k := by
      have h32 : (3 : Q) / (2 : Q) ^ (k + 2) = (2 : Q) / (2 : Q) ^ (k + 2) + (1 : Q) / (2 : Q) ^ (k + 2) := by
        rw [hadd_div]; congr 1
      rw [h32, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.neg_add, Q.neg_add, Q.neg_neg]
      generalize (2 : Q) / (2 : Q) ^ (k + 2) = a
      generalize (1 : Q) / (2 : Q) ^ (k + 2) = b
      generalize epsk k = e
      calc (1 + -a) + ((-1 + (a + b)) + -e)
          = ((1 + -1) + (-a + a)) + (b + -e) := by
              rw [← Q.add_assoc (1 + -a), Q.add_assoc 1 (-a) (-1 + (a + b)),
                  ← Q.add_assoc (-a) (-1) (a + b), Q.add_comm (-a) (-1),
                  Q.add_assoc (-1) (-a) (a + b), ← Q.add_assoc 1 (-1),
                  ← Q.add_assoc (-a) a b, ← Q.add_assoc (1 + -1) (-a + a) b,
                  Q.add_assoc ((1 + -1) + (-a + a)) b (-e)]
        _ = b + -e := by
              rw [Q.add_neg_self, Q.add_comm (-a) a, Q.add_neg_self, Q.zero_add, Q.zero_add]
    have hpos : (0 : Q) < (1 : Q) / (2 : Q) ^ (k + 2) - epsk k := by
      refine ⟨Q.sub_nonneg_iff.mpr heps.1, fun h0 => heps.2 ?_⟩
      have := congrArg (fun t => t + epsk k) h0.symm
      rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(epsk k)), Q.add_neg_self, Q.add_zero] at this
      exact this.symm
    rw [← hdiff] at hpos
    refine ⟨Q.sub_nonneg_iff.mp hpos.1, fun heq => hpos.2 ?_⟩
    rw [heq, Q.sub_self]

/-- Pairwise disjointness of the annuli `J_k` for `k ≥ 1`. -/
theorem annuli_disjoint {k1 k2 : Nat} (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) (hne : k1 ≠ k2) :
    ∀ s : Q, ¬(InAnnulus k1 s ∧ InAnnulus k2 s) := by
  have hlt_case : ∀ a b : Nat, 1 ≤ a → a < b → ∀ s : Q, ¬(InAnnulus a s ∧ InAnnulus b s) := by
    intro a b ha hab s ⟨hsa, hsb⟩
    have h1 := (annulus_strict_bounds ha).2.2
    have h2 := (annulus_strict_bounds (by omega : 1 ≤ b)).1
    have hpow_le : (2 : Q) ^ (a + 1) ≤ (2 : Q) ^ b := by
      rw [Q.two_pow_eq (a + 1), Q.two_pow_eq b]
      exact Q.ofNat_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hinv_le : (1 : Q) / (2 : Q) ^ b ≤ (1 : Q) / (2 : Q) ^ (a + 1) := by
      have ha1 : (0 : Q) < (2 : Q) ^ (a + 1) := Q.pow_pos Q.zero_lt_two (a + 1)
      have hb0 : (0 : Q) < (2 : Q) ^ b := Q.pow_pos Q.zero_lt_two b
      rw [Q.div_le_iff hb0]
      have hr : (1 : Q) / (2 : Q) ^ (a + 1) * (2 : Q) ^ b = (2 : Q) ^ b / (2 : Q) ^ (a + 1) := by
        change (1 * Q.inv _) * _ = _ * Q.inv _; rw [Q.one_mul, Q.mul_comm]
      rw [hr, Q.le_div_iff ha1, Q.one_mul]
      exact hpow_le
    have hdyad : (1 : Q) - (1 : Q) / (2 : Q) ^ (a + 1) ≤ (1 : Q) - (1 : Q) / (2 : Q) ^ b := by
      rw [← Q.sub_nonneg_iff]
      have hd : (1 - (1 : Q) / (2 : Q) ^ b) - (1 - (1 : Q) / (2 : Q) ^ (a + 1)) =
                (1 : Q) / (2 : Q) ^ (a + 1) - (1 : Q) / (2 : Q) ^ b := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        have hneg_add : ∀ x y : Q, -(x + y) = -x + -y := by
          intro x y
          have h0 : (x + y) + (-x + -y) = 0 := by
            rw [Q.add_assoc, ← Q.add_assoc y (-x), Q.add_comm y (-x), Q.add_assoc (-x),
                Q.add_neg_self, Q.add_zero, Q.add_neg_self]
          have h2 := congrArg (fun t => -(x + y) + t) h0
          rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-(x + y)), Q.add_neg_self, Q.zero_add] at h2
          exact h2.symm
        rw [hneg_add, Q.neg_neg, Q.add_comm (1 : Q) (-((1 : Q) / (2 : Q) ^ b)),
            ← Q.add_assoc (-((1 : Q) / (2 : Q) ^ b) + 1) (-1),
            Q.add_assoc (-((1 : Q) / (2 : Q) ^ b)) 1 (-1), Q.add_neg_self, Q.add_zero,
            Q.add_comm (-((1 : Q) / (2 : Q) ^ b))]
      rw [hd, Q.sub_nonneg_iff]
      exact hinv_le
    have hlt_s : s < s :=
      Q.lt_of_le_of_lt hsa.2 (Q.lt_of_lt_of_le h1 (Q.le_trans hdyad (Q.lt_of_lt_of_le h2 hsb.1).1))
    exact hlt_s.2 rfl
  intro s h
  by_cases hlt : k1 < k2
  · exact hlt_case k1 k2 hk1 hlt s h
  · exact hlt_case k2 k1 hk2 (by omega) s ⟨h.2, h.1⟩

/-- Ratio bounds on `J_k`: `1/4 ≤ (s / s_k)^{H_k} ≤ 3` for every `s ∈ J_k`. -/
theorem annulus_ratio_bounds {k : Nat} (hk : 1 ≤ k) {s : Q} (hs : InAnnulus k s) :
    (1 : Q) / 4 ≤ (s / sk k) ^ Hk k ∧ (s / sk k) ^ Hk k ≤ 3 := by
  have hsk_pos : (0 : Q) < sk k := Q.lt_of_lt_of_le (Q.div_pos Q.zero_lt_one Q.zero_lt_two) (sk_ge_half hk)
  have hH_pos : (0 : Q) < Q.ofNat (Hk k) := Q.zero_lt_ofNat (by have := Hk_ge_eight hk; omega)
  have hN_eq : Q.ofNat (Nk k) = 2 * Q.ofNat (Hk k) := Q.ofNat_mul 2 (Hk k)
  have heps_div_sk : epsk k / sk k ≤ (1 : Q) / Q.ofNat (Hk k) := by
    unfold epsk
    rw [Q.div_le_iff hsk_pos]
    have hhalf := sk_ge_half hk
    have hmul := Q.mul_le_mul_of_nonneg_left hhalf (Q.div_nonneg Q.zero_le_one hH_pos)
    have hprod : (1 : Q) / Q.ofNat (Hk k) * ((1 : Q) / 2) = (1 : Q) / Q.ofNat (Nk k) := by
      have hNne : Q.ofNat (Nk k) ≠ 0 := (Q.zero_lt_ofNat (Nk_pos hk)).2.symm
      have heq : ((1 : Q) / Q.ofNat (Hk k) * ((1 : Q) / 2)) * Q.ofNat (Nk k) = 1 := by
        rw [hN_eq, Q.mul_comm (2 : Q), ← Q.mul_assoc, Q.mul_assoc ((1 : Q) / Q.ofNat (Hk k)),
            Q.mul_comm ((1 : Q) / 2), ← Q.mul_assoc ((1 : Q) / Q.ofNat (Hk k)),
            Q.div_mul_cancel hH_pos.2.symm, Q.one_mul, Q.div_mul_cancel Q.zero_lt_two.2.symm]
      have eq1 : ((1 : Q) / Q.ofNat (Hk k) * ((1 : Q) / 2)) * Q.ofNat (Nk k) =
                 ((1 : Q) / Q.ofNat (Nk k)) * Q.ofNat (Nk k) := by
        rw [heq, Q.div_mul_cancel hNne]
      have eq2 := congrArg (fun t => t / Q.ofNat (Nk k)) eq1
      simpa only [Q.mul_div_cancel hNne] using eq2
    rwa [hprod] at hmul
  have hlo : (1 : Q) - (1 : Q) / Q.ofNat (Hk k) ≤ s / sk k := by
    have h1 : (sk k - epsk k) / sk k ≤ s / sk k :=
      Q.mul_le_mul_of_nonneg_right hs.1 (Q.inv_pos hsk_pos).1
    have h2 : (sk k - epsk k) / sk k = 1 - epsk k / sk k := by
      change (sk k - epsk k) * Q.inv (sk k) = 1 - epsk k * Q.inv (sk k)
      rw [Q.sub_mul, Q.mul_inv_self hsk_pos.2.symm]
    rw [h2] at h1
    have h3 : (1 : Q) - (1 : Q) / Q.ofNat (Hk k) ≤ 1 - epsk k / sk k := by
      rw [← Q.sub_nonneg_iff]
      have hd : (1 - epsk k / sk k) - (1 - (1 : Q) / Q.ofNat (Hk k)) =
                (1 : Q) / Q.ofNat (Hk k) - epsk k / sk k := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        have hneg_add : ∀ x y : Q, -(x + y) = -x + -y := by
          intro x y
          have h0 : (x + y) + (-x + -y) = 0 := by
            rw [Q.add_assoc, ← Q.add_assoc y (-x), Q.add_comm y (-x), Q.add_assoc (-x),
                Q.add_neg_self, Q.add_zero, Q.add_neg_self]
          have h2 := congrArg (fun t => -(x + y) + t) h0
          rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-(x + y)), Q.add_neg_self, Q.zero_add] at h2
          exact h2.symm
        rw [hneg_add, Q.neg_neg, Q.add_comm (1 : Q) (-(epsk k / sk k)),
            ← Q.add_assoc (-(epsk k / sk k) + 1) (-1), Q.add_assoc (-(epsk k / sk k)) 1 (-1),
            Q.add_neg_self, Q.add_zero, Q.add_comm (-(epsk k / sk k))]
      rw [hd, Q.sub_nonneg_iff]
      exact heps_div_sk
    exact Q.le_trans h3 h1
  have hhi : s / sk k ≤ (1 : Q) + (1 : Q) / Q.ofNat (Hk k) := by
    have h1 : s / sk k ≤ (sk k + epsk k) / sk k :=
      Q.mul_le_mul_of_nonneg_right hs.2 (Q.inv_pos hsk_pos).1
    have h2 : (sk k + epsk k) / sk k = 1 + epsk k / sk k := by
      change (sk k + epsk k) * Q.inv (sk k) = 1 + epsk k * Q.inv (sk k)
      rw [Q.add_mul, Q.mul_inv_self hsk_pos.2.symm]
    rw [h2] at h1
    exact Q.le_trans h1 (Q.add_le_add (Q.le_refl 1) heps_div_sk)
  have hnn_lo : (0 : Q) ≤ (1 : Q) - (1 : Q) / Q.ofNat (Hk k) := by
    rw [Q.sub_nonneg_iff, Q.div_le_iff hH_pos, Q.one_mul]
    exact Q.ofNat_le (by have := Hk_ge_eight hk; omega : 1 ≤ Hk k)
  have hnn_s : (0 : Q) ≤ s / sk k := Q.le_trans hnn_lo hlo
  refine ⟨?_, ?_⟩
  · exact Q.le_trans (one_sub_inv_pow_ge_quarter (by have := Hk_ge_eight hk; omega))
                     (Q.pow_le_pow hnn_lo hlo (Hk k))
  · exact Q.le_trans (Q.pow_le_pow hnn_s hhi (Hk k))
                     (one_add_inv_pow_le_three (by have := Hk_ge_eight hk; omega))

/-- Upper bound on the `L^1(𝔻)` norm of the `k`-th piece `a_k`:
    `∫_{J_k} |a_k(z)| dA(z) ≤ 3 M_k · 2 ε_k = 3 / (4 k^2)`. -/
def L1PieceBound (k : Nat) : Q := (3 : Q) * Q.ofNat (Mk k) * ((2 : Q) * epsk k)

theorem L1PieceBound_eq {k : Nat} (hk : 1 ≤ k) :
    L1PieceBound k = ((3 : Q) / 4) * ((1 : Q) / (Q.ofNat k * Q.ofNat k)) := by
  unfold L1PieceBound Mk epsk Nk Hk
  have hkpos : (0 : Q) < Q.ofNat k := Q.zero_lt_ofNat (by omega)
  have h2kpos : (0 : Q) < (2 : Q) ^ k := Q.pow_pos Q.zero_lt_two k
  have hden_eq : Q.ofNat (2 * (4 * k * k * 2 ^ k)) = 4 * (Q.ofNat k * Q.ofNat k) * (2 * (2 : Q) ^ k) := by
    rw [Q.ofNat_mul, Q.ofNat_mul, Q.ofNat_mul, Q.ofNat_mul, Q.ofNat_pow]
    change 2 * (((4 * Q.ofNat k) * Q.ofNat k) * (2 : Q) ^ k) =
           (4 * (Q.ofNat k * Q.ofNat k)) * (2 * (2 : Q) ^ k)
    rw [Q.mul_assoc 4 (Q.ofNat k), Q.mul_comm (2 : Q), Q.mul_assoc (4 * (Q.ofNat k * Q.ofNat k)),
        Q.mul_comm ((2 : Q) ^ k) 2]
  have hden_ne : Q.ofNat (2 * (4 * k * k * 2 ^ k)) ≠ 0 := by
    rw [hden_eq]
    exact (Q.mul_pos (Q.mul_pos Q.zero_lt_four (Q.mul_pos hkpos hkpos)) (Q.mul_pos Q.zero_lt_two h2kpos)).2.symm
  have hmul : (3 * Q.ofNat (2 ^ k) * (2 * ((1 : Q) / Q.ofNat (2 * (4 * k * k * 2 ^ k))))) *
              Q.ofNat (2 * (4 * k * k * 2 ^ k)) =
              ((3 : Q) / 4 * ((1 : Q) / (Q.ofNat k * Q.ofNat k))) *
              Q.ofNat (2 * (4 * k * k * 2 ^ k)) := by
    have hlhs : (3 * Q.ofNat (2 ^ k) * (2 * ((1 : Q) / Q.ofNat (2 * (4 * k * k * 2 ^ k))))) *
                Q.ofNat (2 * (4 * k * k * 2 ^ k)) = 3 * (2 * (2 : Q) ^ k) := by
      rw [← Q.two_pow_eq k, Q.mul_assoc, Q.mul_assoc (2 : Q), Q.div_mul_cancel hden_ne, Q.mul_one,
          Q.mul_assoc (3 : Q), Q.mul_comm ((2 : Q) ^ k) 2]
    have hrhs : ((3 : Q) / 4 * ((1 : Q) / (Q.ofNat k * Q.ofNat k))) *
                Q.ofNat (2 * (4 * k * k * 2 ^ k)) = 3 * (2 * (2 : Q) ^ k) := by
      rw [hden_eq, ← Q.mul_assoc, Q.mul_assoc ((3 : Q) / 4),
          Q.mul_comm ((1 : Q) / (Q.ofNat k * Q.ofNat k)) (4 * (Q.ofNat k * Q.ofNat k)),
          Q.mul_assoc (4 : Q), Q.mul_comm (Q.ofNat k * Q.ofNat k),
          Q.div_mul_cancel (Q.mul_pos hkpos hkpos).2.symm, Q.mul_one,
          Q.div_mul_cancel Q.zero_lt_four.2.symm]
    rw [hlhs, hrhs]
  have eq2 := congrArg (fun t => t / Q.ofNat (2 * (4 * k * k * 2 ^ k))) hmul
  simpa only [Q.mul_div_cancel hden_ne] using eq2

/-- Global `L^1(𝔻)` integrability: every partial sum `∑_{k=1}^K ‖a_k‖_{L^1}` is bounded by `3/2`. -/
theorem symbol_L1_partial_sum_le (K : Nat) :
    qSum (fun i => L1PieceBound (i + 1)) K ≤ (3 : Q) / 2 := by
  have heq : qSum (fun i => L1PieceBound (i + 1)) K =
             ((3 : Q) / 4) * qSum (fun i => (1 : Q) / (Q.ofNat (i + 1) * Q.ofNat (i + 1))) K := by
    rw [← qSum_mul_left]
    have hcongr : ∀ m, qSum (fun i => L1PieceBound (i + 1)) m =
                       qSum (fun i => ((3 : Q) / 4) * ((1 : Q) / (Q.ofNat (i + 1) * Q.ofNat (i + 1)))) m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        change qSum _ m + L1PieceBound (m + 1) = qSum _ m + _
        rw [ih, L1PieceBound_eq (Nat.succ_pos m)]
    exact hcongr K
  rw [heq]
  have h1 := Q.mul_le_mul_of_nonneg_left (sum_inv_sq_le_two K)
               (Q.div_nonneg (Q.zero_le_ofNat 3) Q.zero_lt_four)
  have h32 : ((3 : Q) / 4) * 2 = (3 : Q) / 2 := by
    have h4 : (4 : Q) = 2 * 2 := (Q.ofNat_mul 2 2).symm
    have hmul : (((3 : Q) / 4) * 2) * 2 = 3 := by
      rw [Q.mul_assoc, ← h4, Q.div_mul_cancel Q.zero_lt_four.2.symm]
    have eq1 : (((3 : Q) / 4) * 2) * 2 = ((3 : Q) / 2) * 2 := by
      rw [hmul, Q.div_mul_cancel Q.zero_lt_two.2.symm]
    have eq2 := congrArg (fun t => t / 2) eq1
    simpa only [Q.mul_div_cancel Q.zero_lt_two.2.symm] using eq2
  exact Q.le_trans h1 (by change ((3 : Q) / 4) * 2 ≤ (3 : Q) / 2; rw [h32]; exact Q.le_refl _)

/-! ## Section 5: Toeplitz Operator `T_a` Boundedness on `A^p(𝔻)` (`1 ≤ p ≤ ∞`) & Compactness -/

/-- Exact rational Toeplitz matrix coefficient `μ_{k,n}` mapping `w^n ↦ μ_{k,n} z^{n + N_k}`:
    `μ_{k,n} = (n + N_k + 1) · M_k · s_k^{-H_k} · ∫_{sLo k}^{sHi k} s^{n + N_k} ds
             = M_k · s_k^{-H_k} · ((sHi k)^{n + N_k + 1} - (sLo k)^{n + N_k + 1})`. -/
def toeplitzEntry (k n : Nat) : Q :=
  Q.ofNat (Mk k) * ((sHi k) ^ (n + Nk k + 1) - (sLo k) ^ (n + Nk k + 1)) / (sk k) ^ Hk k

theorem sHi_le_dyadic {k : Nat} (hk : 1 ≤ k) :
    sHi k ≤ 1 - (1 : Q) / (2 : Q) ^ (k + 1) :=
  (annulus_strict_bounds hk).2.2.1

theorem sHi_pow_Hk_le {k : Nat} (hk : 1 ≤ k) :
    (sHi k) ^ Hk k ≤ (1 : Q) / (2 : Q) ^ (2 * k * k) := by
  have h1 := sHi_le_dyadic hk
  have hnn_sHi : (0 : Q) ≤ sHi k := by
    have hlo : (0 : Q) ≤ (1 : Q) - (1 : Q) / (2 : Q) ^ k := by
      rw [Q.sub_nonneg_iff, Q.div_le_iff (Q.pow_pos Q.zero_lt_two k), Q.one_mul]
      exact Q.one_le_two_pow k
    exact Q.le_trans hlo (Q.lt_trans (annulus_strict_bounds hk).1 (annulus_strict_bounds hk).2.1).1
  have hpow1 : (sHi k) ^ Hk k ≤ (1 - (1 : Q) / (2 : Q) ^ (k + 1)) ^ Hk k :=
    Q.pow_le_pow hnn_sHi h1 (Hk k)
  have hH_fac : Hk k = 2 ^ (k + 1) * (2 * k * k) := by
    unfold Hk
    rw [Nat.pow_succ]
    calc 4 * k * k * 2 ^ k = (2 * 2) * k * k * 2 ^ k := rfl
      _ = 2 ^ k * 2 * (2 * k * k) := by
          rw [Nat.mul_assoc 2 2 k, Nat.mul_assoc 2 (2 * k) k, Nat.mul_comm (2 * (2 * k * k)) (2 ^ k),
              ← Nat.mul_assoc (2 ^ k) 2 (2 * k * k)]
  have hpow1' : (sHi k) ^ Hk k ≤ ((1 - (1 : Q) / (2 : Q) ^ (k + 1)) ^ (2 ^ (k + 1))) ^ (2 * k * k) := by
    rw [← Q.pow_mul, ← hH_fac]
    exact hpow1
  have hblock : (1 - (1 : Q) / (2 : Q) ^ (k + 1)) ^ (2 ^ (k + 1)) ≤ (1 : Q) / 2 := by
    rw [Q.two_pow_eq (k + 1)]
    exact one_sub_inv_pow_le_half (Nat.pow_pos (by decide : 0 < 2))
  have hnn_blk : (0 : Q) ≤ (1 - (1 : Q) / (2 : Q) ^ (k + 1)) ^ (2 ^ (k + 1)) := by
    apply Q.pow_nonneg
    rw [Q.sub_nonneg_iff, Q.div_le_iff (Q.pow_pos Q.zero_lt_two (k + 1)), Q.one_mul]
    exact Q.one_le_two_pow (k + 1)
  have hpow2 := Q.pow_le_pow hnn_blk hblock (2 * k * k)
  have hhalf_pow : ∀ m : Nat, ((1 : Q) / 2) ^ m = (1 : Q) / (2 : Q) ^ m := by
    intro m; induction m with
    | zero => change (1 : Q) = (1 : Q) / 1; rw [Q.div_one]
    | succ m ihm =>
      change ((1 : Q) / 2) * ((1 : Q) / 2) ^ m = (1 : Q) / (2 * (2 : Q) ^ m)
      rw [ihm]
      have hpos : (0 : Q) < (2 : Q) ^ m := Q.pow_pos Q.zero_lt_two m
      have hpos1 : (0 : Q) < 2 * (2 : Q) ^ m := Q.mul_pos Q.zero_lt_two hpos
      have hm : (((1 : Q) / 2) * ((1 : Q) / (2 : Q) ^ m)) * (2 * (2 : Q) ^ m) = 1 := by
        rw [Q.mul_assoc, ← Q.mul_assoc ((1 : Q) / (2 : Q) ^ m) 2, Q.mul_comm ((1 : Q) / (2 : Q) ^ m) 2,
            Q.mul_assoc 2, Q.div_mul_cancel hpos.2.symm, Q.mul_one, Q.div_mul_cancel Q.zero_lt_two.2.symm]
      have eq1 : (((1 : Q) / 2) * ((1 : Q) / (2 : Q) ^ m)) * (2 * (2 : Q) ^ m) =
                 ((1 : Q) / (2 * (2 : Q) ^ m)) * (2 * (2 : Q) ^ m) := by
        rw [hm, Q.div_mul_cancel hpos1.2.symm]
      have eq2 := congrArg (fun t => t / (2 * (2 : Q) ^ m)) eq1
      simpa only [Q.mul_div_cancel hpos1.2.symm] using eq2
  rw [hhalf_pow (2 * k * k)] at hpow2
  exact Q.le_trans hpow1' hpow2

/-- Pointwise geometric decay bound on `toeplitzEntry k n`. -/
theorem toeplitzEntry_le {k n : Nat} (hk : 1 ≤ k) :
    toeplitzEntry k n ≤ (3 : Q) * Q.ofNat (Mk k) * ((1 : Q) / (2 : Q) ^ (2 * k * k)) * (sHi k) ^ n := by
  unfold toeplitzEntry
  have hsk_pos : (0 : Q) < sk k := Q.lt_of_lt_of_le (Q.div_pos Q.zero_lt_one Q.zero_lt_two) (sk_ge_half hk)
  have hskH_pos : (0 : Q) < (sk k) ^ Hk k := Q.pow_pos hsk_pos (Hk k)
  have hsLo_nn : (0 : Q) ≤ sLo k := by
    have h0 : (0 : Q) ≤ (1 : Q) - (1 : Q) / (2 : Q) ^ k := by
      rw [Q.sub_nonneg_iff, Q.div_le_iff (Q.pow_pos Q.zero_lt_two k), Q.one_mul]
      exact Q.one_le_two_pow k
    exact Q.le_trans h0 (annulus_strict_bounds hk).1.1
  have hsHi_nn : (0 : Q) ≤ sHi k := Q.le_trans hsLo_nn (annulus_strict_bounds hk).2.1.1
  have hsHi_le1 : sHi k ≤ 1 :=
    Q.le_trans (sHi_le_dyadic hk) (Q.sub_le_self (Q.div_nonneg Q.zero_le_one (Q.pow_pos Q.zero_lt_two (k + 1))))
  -- Drop -(sLo k)^(...) and one factor of sHi k ≤ 1
  have hsub : (sHi k) ^ (n + Nk k + 1) - (sLo k) ^ (n + Nk k + 1) ≤ (sHi k) ^ (n + Nk k) := by
    have h1 := Q.sub_le_self (x := (sHi k) ^ (n + Nk k + 1)) (Q.pow_nonneg hsLo_nn (n + Nk k + 1))
    have h2 : (sHi k) ^ (n + Nk k + 1) ≤ (sHi k) ^ (n + Nk k) := by
      change sHi k * (sHi k) ^ (n + Nk k) ≤ (sHi k) ^ (n + Nk k)
      have := Q.mul_le_mul_of_nonneg_right hsHi_le1 (Q.pow_nonneg hsHi_nn (n + Nk k))
      rwa [Q.one_mul] at this
    exact Q.le_trans h1 h2
  have hstep1 : Q.ofNat (Mk k) * ((sHi k) ^ (n + Nk k + 1) - (sLo k) ^ (n + Nk k + 1)) / (sk k) ^ Hk k ≤
                Q.ofNat (Mk k) * (sHi k) ^ (n + Nk k) / (sk k) ^ Hk k :=
    Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_left hsub (Q.zero_le_ofNat (Mk k))) (Q.inv_pos hskH_pos).1
  -- Split (sHi k)^(n + 2*Hk) / (sk k)^Hk = (sHi k / sk k)^Hk * (sHi k)^Hk * (sHi k)^n
  have hsplit : Q.ofNat (Mk k) * (sHi k) ^ (n + Nk k) / (sk k) ^ Hk k =
                Q.ofNat (Mk k) * ((sHi k / sk k) ^ Hk k * (sHi k) ^ Hk k) * (sHi k) ^ n := by
    have hNk : n + Nk k = Hk k + Hk k + n := by unfold Nk; omega
    rw [hNk, Q.pow_add, Q.pow_add]
    have hdiv_pow : (sHi k / sk k) ^ Hk k = (sHi k) ^ Hk k / (sk k) ^ Hk k := by
      have hm : (sHi k / sk k) ^ Hk k * (sk k) ^ Hk k = (sHi k) ^ Hk k := by
        rw [← Q.mul_pow, Q.div_mul_cancel hsk_pos.2.symm]
      have eq1 : (sHi k / sk k) ^ Hk k * (sk k) ^ Hk k = ((sHi k) ^ Hk k / (sk k) ^ Hk k) * (sk k) ^ Hk k := by
        rw [hm, Q.div_mul_cancel hskH_pos.2.symm]
      have eq2 := congrArg (fun t => t / (sk k) ^ Hk k) eq1
      simpa only [Q.mul_div_cancel hskH_pos.2.symm] using eq2
    rw [hdiv_pow]
    change Q.ofNat (Mk k) * ((sHi k) ^ Hk k * (sHi k) ^ Hk k * (sHi k) ^ n) * Q.inv ((sk k) ^ Hk k) =
           Q.ofNat (Mk k) * ((sHi k) ^ Hk k * Q.inv ((sk k) ^ Hk k) * (sHi k) ^ Hk k) * (sHi k) ^ n
    rw [Q.mul_assoc, Q.mul_assoc, Q.mul_assoc, Q.mul_assoc]
    congr 1
    generalize (sHi k) ^ Hk k = u; generalize (sHi k) ^ n = v; generalize Q.inv ((sk k) ^ Hk k) = w
    calc u * (u * (v * w)) = u * (u * (w * v)) := by rw [Q.mul_comm v w]
      _ = u * ((u * w) * v) := by rw [← Q.mul_assoc u w v]
      _ = u * ((w * u) * v) := by rw [Q.mul_comm u w]
      _ = (u * (w * u)) * v := by rw [← Q.mul_assoc u (w * u) v]
      _ = ((u * w) * u) * v := by rw [← Q.mul_assoc u w u]
  rw [hsplit] at hstep1
  have hrat : (sHi k / sk k) ^ Hk k ≤ 3 :=
    (annulus_ratio_bounds hk ⟨(annulus_strict_bounds hk).2.1.1, Q.le_refl _⟩).2
  have hdec : (sHi k) ^ Hk k ≤ (1 : Q) / (2 : Q) ^ (2 * k * k) := sHi_pow_Hk_le hk
  have hprod : (sHi k / sk k) ^ Hk k * (sHi k) ^ Hk k ≤ 3 * ((1 : Q) / (2 : Q) ^ (2 * k * k)) := by
    have h1 := Q.mul_le_mul_of_nonneg_right hrat (Q.pow_nonneg hsHi_nn (Hk k))
    have h2 := Q.mul_le_mul_of_nonneg_left hdec (Q.zero_le_ofNat 3)
    exact Q.le_trans h1 h2
  have hstep2 : Q.ofNat (Mk k) * ((sHi k / sk k) ^ Hk k * (sHi k) ^ Hk k) * (sHi k) ^ n ≤
                Q.ofNat (Mk k) * (3 * ((1 : Q) / (2 : Q) ^ (2 * k * k))) * (sHi k) ^ n :=
    Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_left hprod (Q.zero_le_ofNat (Mk k)))
      (Q.pow_nonneg hsHi_nn n)
  have hrhs_eq : Q.ofNat (Mk k) * (3 * ((1 : Q) / (2 : Q) ^ (2 * k * k))) * (sHi k) ^ n =
                 3 * Q.ofNat (Mk k) * ((1 : Q) / (2 : Q) ^ (2 * k * k)) * (sHi k) ^ n := by
    rw [← Q.mul_assoc (Q.ofNat (Mk k)) 3, Q.mul_comm (Q.ofNat (Mk k)) 3]
  rw [hrhs_eq] at hstep2
  exact Q.le_trans hstep1 hstep2

/-- Weighted `ℓ^1` row sum for piece `k`:
    `∑_{n=0}^{N-1} (n + 1) μ_{k,n} ≤ 12 · 2^{3k} / 2^{2 k^2}`. -/
theorem toeplitz_row_sum_le {k : Nat} (hk : 1 ≤ k) (N : Nat) :
    qSum (fun n => Q.ofNat (n + 1) * toeplitzEntry k n) N ≤
      (12 : Q) * (2 : Q) ^ (3 * k) / (2 : Q) ^ (2 * k * k) := by
  have hsLo_nn : (0 : Q) ≤ sLo k := by
    have h0 : (0 : Q) ≤ (1 : Q) - (1 : Q) / (2 : Q) ^ k := by
      rw [Q.sub_nonneg_iff, Q.div_le_iff (Q.pow_pos Q.zero_lt_two k), Q.one_mul]
      exact Q.one_le_two_pow k
    exact Q.le_trans h0 (annulus_strict_bounds hk).1.1
  have hsHi_nn : (0 : Q) ≤ sHi k := Q.le_trans hsLo_nn (annulus_strict_bounds hk).2.1.1
  have hsHi_lt1 : sHi k < 1 := by
    have h1 := (annulus_strict_bounds hk).2.2
    have hpos : (0 : Q) < (1 : Q) / (2 : Q) ^ (k + 1) := Q.div_pos Q.zero_lt_one (Q.pow_pos Q.zero_lt_two (k + 1))
    have hlt : 1 - (1 : Q) / (2 : Q) ^ (k + 1) < 1 := by
      refine ⟨Q.sub_le_self hpos.1, fun heq => hpos.2 ?_⟩
      have hsub := congrArg (fun t => t - (1 - (1 : Q) / (2 : Q) ^ (k + 1))) heq
      rw [Q.sub_self] at hsub
      have hd : 1 - (1 - (1 : Q) / (2 : Q) ^ (k + 1)) = (1 : Q) / (2 : Q) ^ (k + 1) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        have hneg_add : ∀ x y : Q, -(x + y) = -x + -y := by
          intro x y
          have h0 : (x + y) + (-x + -y) = 0 := by
            rw [Q.add_assoc, ← Q.add_assoc y (-x), Q.add_comm y (-x), Q.add_assoc (-x),
                Q.add_neg_self, Q.add_zero, Q.add_neg_self]
          have h2 := congrArg (fun t => -(x + y) + t) h0
          rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-(x + y)), Q.add_neg_self, Q.zero_add] at h2
          exact h2.symm
        rw [hneg_add, Q.neg_neg, ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
      rw [hd] at hsub
      exact hsub
    exact Q.lt_trans h1 hlt
  let Ck := (3 : Q) * Q.ofNat (Mk k) * ((1 : Q) / (2 : Q) ^ (2 * k * k))
  have hCk_nn : (0 : Q) ≤ Ck :=
    Q.mul_nonneg (Q.mul_nonneg (Q.zero_le_ofNat 3) (Q.zero_le_ofNat (Mk k)))
      (Q.div_nonneg Q.zero_le_one (Q.pow_pos Q.zero_lt_two (2 * k * k)))
  have hterm : ∀ n, n < N → Q.ofNat (n + 1) * toeplitzEntry k n ≤ Ck * (Q.ofNat (n + 1) * (sHi k) ^ n) := by
    intro n _
    have h1 := Q.mul_le_mul_of_nonneg_left (toeplitzEntry_le (n := n) hk) (Q.zero_le_ofNat (n + 1))
    have heq : Q.ofNat (n + 1) * (Ck * (sHi k) ^ n) = Ck * (Q.ofNat (n + 1) * (sHi k) ^ n) := by
      rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat (n + 1)) Ck, Q.mul_assoc]
    rwa [heq] at h1
  have hsum1 : qSum (fun n => Q.ofNat (n + 1) * toeplitzEntry k n) N ≤
               Ck * ((1 : Q) / ((1 - sHi k) * (1 - sHi k))) := by
    have h1 := qSum_le N hterm
    rw [qSum_mul_left] at h1
    exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (sum_weighted_geom_le hsHi_nn hsHi_lt1 N) hCk_nn)
  -- 1 - sHi k >= 1 / 2^(k+1), so 1 / (1 - sHi k)^2 <= 2^(2k+2) = 4 * 2^(2k)
  have hgap : (1 : Q) / (2 : Q) ^ (k + 1) ≤ 1 - sHi k := by
    have h1 := sHi_le_dyadic hk
    rw [← Q.sub_nonneg_iff]
    have hd : (1 - sHi k) - (1 : Q) / (2 : Q) ^ (k + 1) = (1 - (1 : Q) / (2 : Q) ^ (k + 1)) - sHi k := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.add_assoc, Q.add_comm (-(sHi k)), ← Q.add_assoc]
    rw [hd, Q.sub_nonneg_iff]
    exact h1
  have hinv_sq : (1 : Q) / ((1 - sHi k) * (1 - sHi k)) ≤ 4 * (2 : Q) ^ (2 * k) := by
    have hpos_d : (0 : Q) < (1 : Q) / (2 : Q) ^ (k + 1) := Q.div_pos Q.zero_lt_one (Q.pow_pos Q.zero_lt_two (k + 1))
    have hpos_g : (0 : Q) < 1 - sHi k := Q.lt_of_lt_of_le hpos_d hgap
    have hsq : ((1 : Q) / (2 : Q) ^ (k + 1)) * ((1 : Q) / (2 : Q) ^ (k + 1)) ≤ (1 - sHi k) * (1 - sHi k) :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right hgap hpos_d.1) (Q.mul_le_mul_of_nonneg_left hgap hpos_g.1)
    rw [Q.div_le_iff (Q.mul_pos hpos_g hpos_g)]
    have h4prod : (4 * (2 : Q) ^ (2 * k)) * (((1 : Q) / (2 : Q) ^ (k + 1)) * ((1 : Q) / (2 : Q) ^ (k + 1))) = 1 := by
      have h2eq : 4 * (2 : Q) ^ (2 * k) = (2 : Q) ^ (k + 1) * (2 : Q) ^ (k + 1) := by
        rw [← Q.pow_add 2 (k + 1) (k + 1)]
        have hexp : (k + 1) + (k + 1) = 2 * k + 2 := by omega
        rw [hexp, Q.pow_add 2 (2 * k) 2, Q.mul_comm]
        congr 1
      rw [h2eq, ← Q.mul_assoc, Q.mul_assoc ((2 : Q) ^ (k + 1)),
          Q.mul_comm ((2 : Q) ^ (k + 1)) ((1 : Q) / (2 : Q) ^ (k + 1)),
          Q.div_mul_cancel (Q.pow_pos Q.zero_lt_two (k + 1)).2.symm, Q.mul_one,
          Q.mul_comm ((2 : Q) ^ (k + 1)), Q.div_mul_cancel (Q.pow_pos Q.zero_lt_two (k + 1)).2.symm]
    exact Q.le_trans (by rw [h4prod]; exact Q.le_refl 1)
      (Q.mul_le_mul_of_nonneg_left hsq (Q.mul_nonneg (Q.zero_le_ofNat 4) (Q.pow_nonneg (Q.zero_le_ofNat 2) (2 * k))))
  have hfinal := Q.le_trans hsum1 (Q.mul_le_mul_of_nonneg_left hinv_sq hCk_nn)
  have heq_rhs : Ck * (4 * (2 : Q) ^ (2 * k)) = (12 : Q) * (2 : Q) ^ (3 * k) / (2 : Q) ^ (2 * k * k) := by
    change ((3 : Q) * Q.ofNat (2 ^ k) * (1 * Q.inv ((2 : Q) ^ (2 * k * k)))) * (4 * (2 : Q) ^ (2 * k)) =
           ((12 : Q) * (2 : Q) ^ (3 * k)) * Q.inv ((2 : Q) ^ (2 * k * k))
    rw [Q.one_mul, ← Q.two_pow_eq k]
    rw [Q.mul_assoc (3 * (2 : Q) ^ k), Q.mul_comm (Q.inv _), ← Q.mul_assoc (3 * (2 : Q) ^ k)]
    congr 1
    rw [Q.mul_assoc (3 : Q), ← Q.mul_assoc ((2 : Q) ^ k) 4, Q.mul_comm ((2 : Q) ^ k) 4,
        Q.mul_assoc 4, ← Q.mul_assoc (3 : Q) 4, ← Q.pow_add 2 k (2 * k)]
    have h34 : (3 : Q) * 4 = 12 := (Q.ofNat_mul 3 4).symm
    have h3k : k + 2 * k = 3 * k := by omega
    rw [h34, h3k]
  rwa [heq_rhs] at hfinal

/-- Geometric tail bound: for `k ≥ 2`, `12 · 2^{3k} / 2^{2 k^2} ≤ 12 / 2^k`. -/
theorem toeplitz_row_tail_le {k : Nat} (hk : 2 ≤ k) :
    (12 : Q) * (2 : Q) ^ (3 * k) / (2 : Q) ^ (2 * k * k) ≤ (12 : Q) / (2 : Q) ^ k := by
  have hpos1 : (0 : Q) < (2 : Q) ^ (2 * k * k) := Q.pow_pos Q.zero_lt_two (2 * k * k)
  have hpos2 : (0 : Q) < (2 : Q) ^ k := Q.pow_pos Q.zero_lt_two k
  rw [Q.div_le_iff hpos1]
  have hr : (12 : Q) / (2 : Q) ^ k * (2 : Q) ^ (2 * k * k) =
            (12 : Q) * (2 : Q) ^ (2 * k * k) / (2 : Q) ^ k := by
    change (12 * Q.inv _) * _ = (12 * _) * Q.inv _
    rw [Q.mul_assoc, Q.mul_comm (Q.inv _), ← Q.mul_assoc]
  rw [hr, Q.le_div_iff hpos2, Q.mul_assoc (12 : Q), ← Q.pow_add 2 (3 * k) k]
  apply Q.mul_le_mul_of_nonneg_left _ (Q.zero_le_ofNat 12)
  rw [Q.two_pow_eq (3 * k + k), Q.two_pow_eq (2 * k * k)]
  apply Q.ofNat_le
  apply Nat.pow_le_pow_right (by omega)
  have : 4 * k ≤ 2 * k * k := by
    have h1 : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
    have h2 : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
    omega
  omega

/-- Global uniform Toeplitz operator norm bound:
    `∑_{k=1}^K ∑_{n=0}^{N-1} (n + 1) μ_{k,n} ≤ 30` for ALL `K, N`,
    implying `‖T_a : A^p(𝔻) → A^p(𝔻)‖ ≤ ‖T_a : A^p(𝔻) → H^∞(𝔻)‖ ≤ 30` for ALL `1 ≤ p ≤ ∞`. -/
theorem toeplitz_global_norm_le (K N : Nat) :
    qSum (fun i => qSum (fun n => Q.ofNat (n + 1) * toeplitzEntry (i + 1) n) N) K ≤ 30 := by
  cases K with
  | zero => exact Q.zero_le_ofNat 30
  | succ m =>
    rw [qSum_succ_shift]
    have hk1 : qSum (fun n => Q.ofNat (n + 1) * toeplitzEntry 1 n) N ≤ 24 := by
      have h1 := toeplitz_row_sum_le (k := 1) (by omega) N
      have heq : (12 : Q) * (2 : Q) ^ (3 * 1) / (2 : Q) ^ (2 * 1 * 1) = 24 := by
        have h24 : (24 : Q) * (2 : Q) ^ (2 * 1 * 1) = (12 : Q) * (2 : Q) ^ (3 * 1) := by
          rw [Q.two_pow_eq (2 * 1 * 1), Q.two_pow_eq (3 * 1)]
          change Q.ofNat 24 * Q.ofNat (2 ^ (2 * 1 * 1)) = Q.ofNat 12 * Q.ofNat (2 ^ (3 * 1))
          rw [← Q.ofNat_mul, ← Q.ofNat_mul]
        have hne : (2 : Q) ^ (2 * 1 * 1) ≠ 0 := (Q.pow_pos Q.zero_lt_two _).2.symm
        have eq2 := congrArg (fun t => t / (2 : Q) ^ (2 * 1 * 1)) h24
        simpa only [Q.mul_div_cancel hne] using eq2.symm
      rwa [heq] at h1
    -- k >= 2 terms: <= sum_{i=0}^{m-1} 12 / 2^(i+2) = 6 * sum_{i=0}^{m-1} 1 / 2^(i+1) <= 6
    have htail : qSum (fun i => qSum (fun n => Q.ofNat (n + 1) * toeplitzEntry (i + 2) n) N) m ≤ 6 := by
      have hterm : ∀ i, i < m →
          qSum (fun n => Q.ofNat (n + 1) * toeplitzEntry (i + 2) n) N ≤
          (6 : Q) * ((1 : Q) / (2 : Q) ^ (i + 1)) := by
        intro i _
        have h1 := Q.le_trans (toeplitz_row_sum_le (k := i + 2) (by omega) N)
                              (toeplitz_row_tail_le (k := i + 2) (by omega))
        have h6 : (12 : Q) / (2 : Q) ^ (i + 2) = (6 : Q) * ((1 : Q) / (2 : Q) ^ (i + 1)) := by
          have hp1 : (0 : Q) < (2 : Q) ^ (i + 1) := Q.pow_pos Q.zero_lt_two (i + 1)
          have hp2 : (0 : Q) < (2 : Q) ^ (i + 2) := Q.pow_pos Q.zero_lt_two (i + 2)
          have hm : (6 * ((1 : Q) / (2 : Q) ^ (i + 1))) * (2 : Q) ^ (i + 2) = 12 := by
            change (6 * ((1 : Q) / (2 : Q) ^ (i + 1))) * (2 * (2 : Q) ^ (i + 1)) = 12
            rw [Q.mul_comm (2 : Q), ← Q.mul_assoc, Q.mul_assoc (6 : Q),
                Q.div_mul_cancel hp1.2.symm, Q.mul_one]
            exact (Q.ofNat_mul 6 2).symm
          have eq1 : ((12 : Q) / (2 : Q) ^ (i + 2)) * (2 : Q) ^ (i + 2) =
                     (6 * ((1 : Q) / (2 : Q) ^ (i + 1))) * (2 : Q) ^ (i + 2) := by
            rw [Q.div_mul_cancel hp2.2.symm, hm]
          have eq2 := congrArg (fun t => t / (2 : Q) ^ (i + 2)) eq1
          simpa only [Q.mul_div_cancel hp2.2.symm] using eq2
        rwa [h6] at h1
      have hsum := qSum_le m hterm
      rw [qSum_mul_left] at hsum
      have hle1 : qSum (fun i => (1 : Q) / (2 : Q) ^ (i + 1)) m ≤ 1 := by
        have hpos : (0 : Q) ≤ (1 : Q) / (2 : Q) ^ m := Q.div_nonneg Q.zero_le_one (Q.pow_pos Q.zero_lt_two m)
        have h1 := Q.le_add_of_nonneg_right (x := qSum (fun i => (1 : Q) / (2 : Q) ^ (i + 1)) m) hpos
        rwa [geom_half_sum_eq m] at h1
      have h61 := Q.mul_le_mul_of_nonneg_left hle1 (Q.zero_le_ofNat 6)
      rw [Q.mul_one] at h61
      exact Q.le_trans hsum h61
    have htot := Q.add_le_add hk1 htail
    have h30 : (24 : Q) + 6 = 30 := (Q.ofNat_add 24 6).symm
    rwa [h30] at htot

/-! ## Section 6: Test Functions `ψ_{k,m} ∈ C_0^m(𝔻)`, 2D Derivative Bounds, and Non-Membership in `W_ν^{-m,∞}(𝔻)` -/

/-- `g_k(x, y) = N_k (x^2 + y^2 - s_k)` as an exact 2D polynomial. -/
def polyG (k : Nat) : Poly2 :=
  .mul (.const (QC.ofQ (Q.ofNat (Nk k))))
       (.add (.add (.mul .varX .varX) (.mul .varY .varY)) (.const (QC.ofQ (-(sk k)))))

/-- `h_k(x, y) = 1 - g_k(x, y)^2` as an exact 2D polynomial. -/
def polyH (k : Nat) : Poly2 :=
  .add (.const QC.one) (.mul (.const (QC.ofQ (-1))) (.mul (polyG k) (polyG k)))

/-- `z̄ = x - i y` as an exact 2D polynomial. -/
def polyZBar : Poly2 :=
  .add .varX (.mul (.const QC.negI) .varY)

/-- `w_k(x, y) = (x - i y)^2 / s_k` as an exact 2D polynomial. -/
def polyW (k : Nat) : Poly2 :=
  .mul (.const (QC.ofQ ((1 : Q) / sk k))) (.mul polyZBar polyZBar)

/-- `q_k(x, y) = w_k(x, y)^{H_k} = (x - i y)^{N_k} / s_k^{H_k}`. -/
def polyQ (k : Nat) : Poly2 := (polyW k).pow (Hk k)

/-- Explicit test function `ψ_{k,m}(x, y) = (1 - g_k(x,y)^2)^{m+1} · (x - i y)^{N_k} / s_k^{H_k}`
    on `J_k` (extended by `0` outside `J_k`). -/
def polyPsi (k m : Nat) : Poly2 :=
  .mul ((polyH k).pow (m + 1)) (polyQ k)

/-- Boundary vanishing: on `x^2 + y^2 = sLo k` or `x^2 + y^2 = sHi k`, `h_k(x, y) = 0`. -/
theorem polyH_boundary_zero {k : Nat} (hk : 1 ≤ k) {x y : Q}
    (hb : x * x + y * y = sLo k ∨ x * x + y * y = sHi k) :
    (polyH k).eval x y = QC.zero := by
  have hNne : Q.ofNat (Nk k) ≠ 0 := (Q.zero_lt_ofNat (Nk_pos hk)).2.symm
  have hg_sq : ((polyG k).eval x y) * ((polyG k).eval x y) = QC.one := by
    have hgeval : (polyG k).eval x y = QC.ofQ (Q.ofNat (Nk k) * ((x * x + y * y) - sk k)) := by
      change QC.ofQ (Q.ofNat (Nk k)) * ((QC.ofQ x * QC.ofQ x + QC.ofQ y * QC.ofQ y) + QC.ofQ (-(sk k))) = _
      have hofmul : ∀ a b : Q, QC.ofQ a * QC.ofQ b = QC.ofQ (a * b) := by
        intro a b; unfold QC.ofQ
        change QC.mk (a * b - 0 * 0) (a * 0 + 0 * b) = QC.mk (a * b) 0
        rw [Q.zero_mul 0, Q.mul_zero a, Q.zero_mul b, Q.add_zero, Q.sub_eq_add_neg]
        have h0 : -(0 : Q) = 0 := by have := Q.add_neg_self (0 : Q); rwa [Q.zero_add] at this
        rw [h0, Q.add_zero]
      have hofadd : ∀ a b : Q, QC.ofQ a + QC.ofQ b = QC.ofQ (a + b) := by
        intro a b; unfold QC.ofQ
        change QC.mk (a + b) (0 + 0) = QC.mk (a + b) 0
        rw [Q.zero_add]
      rw [hofmul, hofmul, hofadd, hofadd, hofmul, Q.sub_eq_add_neg]
    rw [hgeval]
    have hval : Q.ofNat (Nk k) * ((x * x + y * y) - sk k) = -1 ∨
                Q.ofNat (Nk k) * ((x * x + y * y) - sk k) = 1 := by
      cases hb with
      | inl hlo =>
        left
        rw [hlo]
        unfold sLo epsk
        have hd : sk k - (1 : Q) / Q.ofNat (Nk k) - sk k = -((1 : Q) / Q.ofNat (Nk k)) := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-((1 : Q) / Q.ofNat (Nk k))),
              ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
        rw [hd, Q.mul_neg, Q.mul_comm, Q.div_mul_cancel hNne]
      | inr hhi =>
        right
        rw [hhi]
        unfold sHi epsk
        have hd : sk k + (1 : Q) / Q.ofNat (Nk k) - sk k = (1 : Q) / Q.ofNat (Nk k) := by
          rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm ((1 : Q) / Q.ofNat (Nk k)),
              ← Q.add_assoc, Q.add_neg_self, Q.zero_add]
        rw [hd, Q.mul_comm, Q.div_mul_cancel hNne]
    cases hval with
    | inl hm1 =>
      rw [hm1]; change QC.mk ((-1 : Q) * (-1) - 0 * 0) ((-1 : Q) * 0 + 0 * (-1)) = QC.mk 1 0
      rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul, Q.zero_mul 0, Q.mul_zero (-1 : Q), Q.zero_mul (-1 : Q), Q.add_zero, Q.sub_eq_add_neg]
      have h0 : -(0 : Q) = 0 := by have := Q.add_neg_self (0 : Q); rwa [Q.zero_add] at this
      rw [h0, Q.add_zero]
    | inr hp1 =>
      rw [hp1]; exact QC.one_mul QC.one
  change QC.one + QC.ofQ (-1) * (((polyG k).eval x y) * ((polyG k).eval x y)) = QC.zero
  rw [hg_sq, QC.mul_one]
  change QC.mk (1 + (-1)) (0 + 0) = QC.mk 0 0
  rw [Q.add_neg_self, Q.zero_add]

/-- `C_0^m(𝔻)` regularity: all Cartesian derivatives `D^α ψ_{k,m}` of order `|α| ≤ m`
    vanish identically on the boundary `|z|^2 = s_k ± ε_k` of `J_k`. -/
theorem polyPsi_C0m_boundary {k m : Nat} (hk : 1 ≤ k) {x y : Q}
    (hb : x * x + y * y = sLo k ∨ x * x + y * y = sHi k) :
    ∀ a b : Nat, a + b ≤ m → ((polyPsi k m).D a b).eval x y = QC.zero := by
  intro a b hab
  unfold polyPsi
  have hh0 : (polyH k).eval x y = QC.zero := polyH_boundary_zero hk hb
  exact Poly2.eval_D_mul_vanish (a + b) a b rfl ((polyH k).pow (m + 1)) (polyQ k) (m + 1) 0 (by omega)
    (fun i j _ _ hij => Poly2.eval_D_pow_eq_zero hh0 (m + 1) i j hij)
    (fun _ _ _ _ hij => by omega)

/-- Exact 2D derivative bound for `g_k(x, y) = N_k (x^2 + y^2 - s_k)` on `J_k`. -/
theorem polyG_derivBounded {k : Nat} (hk : 1 ≤ k) {x y : Q} (hJ : InAnnulus k (x * x + y * y)) (M : Nat) :
    (polyG k).DerivBounded x y 1 (2 * Q.ofNat (Nk k)) M := by
  have hNpos : (0 : Q) < Q.ofNat (Nk k) := Q.zero_lt_ofNat (Nk_pos hk)
  have h1leN : (1 : Q) ≤ Q.ofNat (Nk k) := Q.ofNat_le (Nk_pos hk)
  have hle1 : x * x + y * y ≤ 1 :=
    Q.le_trans hJ.2 (Q.le_trans (sHi_le_dyadic hk)
      (Q.sub_le_self (Q.div_nonneg Q.zero_le_one (Q.pow_pos Q.zero_lt_two (k + 1)))))
  have hxsq : x * x ≤ 1 := Q.le_trans (Q.le_add_of_nonneg_right (Q.sq_nonneg y)) hle1
  have hysq : y * y ≤ 1 := Q.le_trans (by rw [Q.add_comm]; exact Q.le_add_of_nonneg_right (Q.sq_nonneg x)) hle1
  have hcz : ∀ p : Poly2, (∀ a b, (p.D a b).eval x y = QC.zero) →
      ∀ a b, ((p.D a b).eval x y).normSq ≤ (1 * (2 * Q.ofNat (Nk k)) ^ (a + b)) * (1 * (2 * Q.ofNat (Nk k)) ^ (a + b)) := by
    intro p hp a b; rw [hp a b, QC.normSq_zero]; exact Q.sq_nonneg _
  have hofmul : ∀ a b : Q, QC.ofQ a * QC.ofQ b = QC.ofQ (a * b) := by
    intro a b; unfold QC.ofQ
    change QC.mk (a * b - 0 * 0) (a * 0 + 0 * b) = QC.mk (a * b) 0
    rw [Q.zero_mul 0, Q.mul_zero a, Q.zero_mul b, Q.add_zero, Q.sub_eq_add_neg]
    have h0 : -(0 : Q) = 0 := by have := Q.add_neg_self (0 : Q); rwa [Q.zero_add] at this
    rw [h0, Q.add_zero]
  have hofadd : ∀ a b : Q, QC.ofQ a + QC.ofQ b = QC.ofQ (a + b) := by
    intro a b; unfold QC.ofQ
    change QC.mk (a + b) (0 + 0) = QC.mk (a + b) 0; rw [Q.zero_add]
  have hdegG : (polyG k).HasDeg x y 2 := by
    unfold polyG
    have hxx : (Poly2.mul .varX .varX).HasDeg x y 2 :=
      Poly2.hasDeg_mul (Poly2.hasDeg_varX x y) (Poly2.hasDeg_varX x y)
    have hyy : (Poly2.mul .varY .varY).HasDeg x y 2 :=
      Poly2.hasDeg_mul (Poly2.hasDeg_varY x y) (Poly2.hasDeg_varY x y)
    have hc : (Poly2.const (QC.ofQ (-(sk k)))).HasDeg x y 2 :=
      Poly2.hasDeg_mono (Poly2.hasDeg_const _ x y) (by decide)
    exact Poly2.hasDeg_mul (Poly2.hasDeg_const _ x y) (Poly2.hasDeg_add (Poly2.hasDeg_add hxx hyy) hc)
  intro a b _
  by_cases hgt : 2 < a + b
  · rw [hdegG a b hgt, QC.normSq_zero]; exact Q.sq_nonneg _
  · match a, b with
    | 0, 0 =>
      change ((polyG k).eval x y).normSq ≤ (1 * 1) * (1 * 1)
      rw [Q.one_mul, Q.one_mul]
      have hgeval : (polyG k).eval x y = QC.ofQ (Q.ofNat (Nk k) * ((x * x + y * y) - sk k)) := by
        change QC.ofQ (Q.ofNat (Nk k)) * ((QC.ofQ x * QC.ofQ x + QC.ofQ y * QC.ofQ y) + QC.ofQ (-(sk k))) = _
        rw [hofmul, hofmul, hofadd, hofadd, hofmul, Q.sub_eq_add_neg]
      rw [hgeval, QC.normSq_ofQ]
      let u := Q.ofNat (Nk k) * ((x * x + y * y) - sk k)
      change u * u ≤ 1
      have hu_le : u ≤ 1 := by
        have h1 : (x * x + y * y) - sk k ≤ epsk k := by
          have := Q.add_le_add_right hJ.2 (-(sk k))
          unfold sHi at this
          rw [Q.add_assoc (sk k) (epsk k), Q.add_comm (epsk k) (-(sk k)),
              ← Q.add_assoc (sk k) (-(sk k)), Q.add_neg_self, Q.zero_add] at this
          exact this
        have h2 := Q.mul_le_mul_of_nonneg_left h1 hNpos.1
        unfold epsk at h2
        rw [Q.mul_comm (Q.ofNat (Nk k)) ((1 : Q) / Q.ofNat (Nk k)), Q.div_mul_cancel hNpos.2.symm] at h2
        exact h2
      have hu_ge : -1 ≤ u := by
        have h1 : -(epsk k) ≤ (x * x + y * y) - sk k := by
          have := Q.add_le_add_right hJ.1 (-(sk k))
          unfold sLo at this
          rw [Q.sub_eq_add_neg (sk k), Q.add_assoc (sk k) (-(epsk k)), Q.add_comm (-(epsk k)) (-(sk k)),
              ← Q.add_assoc (sk k) (-(sk k)), Q.add_neg_self, Q.zero_add] at this
          exact this
        have h2 := Q.mul_le_mul_of_nonneg_left h1 hNpos.1
        unfold epsk at h2
        rw [Q.mul_neg, Q.mul_comm (Q.ofNat (Nk k)) ((1 : Q) / Q.ofNat (Nk k)), Q.div_mul_cancel hNpos.2.symm] at h2
        exact h2
      have h1u : (0 : Q) ≤ 1 - u := Q.sub_nonneg_iff.mpr hu_le
      have h1pu : (0 : Q) ≤ 1 + u := by
        have := Q.add_le_add_right hu_ge 1
        rwa [Q.add_comm (-1 : Q) 1, Q.add_neg_self, Q.add_comm u 1] at this
      have hprod : (0 : Q) ≤ (1 - u) * (1 + u) := Q.mul_nonneg h1u h1pu
      have hdif : (1 - u) * (1 + u) = 1 - u * u := by
        rw [Q.sub_mul, Q.one_mul, Q.mul_add, Q.mul_one, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.neg_add, Q.add_assoc, ← Q.add_assoc u (-u), Q.add_neg_self, Q.zero_add]
      rw [hdif, Q.sub_nonneg_iff] at hprod
      exact hprod
    | 1, 0 =>
      have hev : ((polyG k).D 1 0).eval x y = QC.ofQ (2 * Q.ofNat (Nk k) * x) := by
        change (QC.zero * _ + QC.ofQ (Q.ofNat (Nk k)) *
          (((QC.one * QC.ofQ x + QC.ofQ x * QC.one) + (QC.zero * QC.ofQ y + QC.ofQ y * QC.zero)) + QC.zero)) = _
        rw [QC.zero_mul, QC.zero_add, QC.one_mul, QC.mul_one, QC.zero_mul, QC.mul_zero,
            QC.zero_add, QC.add_zero, QC.add_zero, hofadd, hofmul]
        congr 1
        have h2x : x + x = 2 * x := by
          have h11 : (1 : Q) + 1 = 2 := (Q.ofNat_add 1 1).symm
          rw [← h11, Q.add_mul, Q.one_mul]
        rw [h2x, ← Q.mul_assoc, Q.mul_comm (Q.ofNat (Nk k)) 2]
      rw [hev, QC.normSq_ofQ]
      change (2 * Q.ofNat (Nk k) * x) * (2 * Q.ofNat (Nk k) * x) ≤
             (1 * (2 * Q.ofNat (Nk k) * 1)) * (1 * (2 * Q.ofNat (Nk k) * 1))
      rw [Q.one_mul, Q.mul_one]
      have hsq : (2 * Q.ofNat (Nk k) * x) * (2 * Q.ofNat (Nk k) * x) =
                 (2 * Q.ofNat (Nk k)) * (2 * Q.ofNat (Nk k)) * (x * x) := by
        generalize 2 * Q.ofNat (Nk k) = t
        rw [Q.mul_assoc, ← Q.mul_assoc x t x, Q.mul_comm x t, Q.mul_assoc t x x, ← Q.mul_assoc]
      rw [hsq]
      have h1 := Q.mul_le_mul_of_nonneg_left hxsq (Q.sq_nonneg (2 * Q.ofNat (Nk k)))
      rwa [Q.mul_one] at h1
    | 0, 1 =>
      have hev : ((polyG k).D 0 1).eval x y = QC.ofQ (2 * Q.ofNat (Nk k) * y) := by
        change (QC.zero * _ + QC.ofQ (Q.ofNat (Nk k)) *
          (((QC.zero * QC.ofQ x + QC.ofQ x * QC.zero) + (QC.one * QC.ofQ y + QC.ofQ y * QC.one)) + QC.zero)) = _
        rw [QC.zero_mul, QC.zero_add, QC.one_mul, QC.mul_one, QC.zero_mul, QC.mul_zero,
            QC.zero_add, QC.zero_add, QC.add_zero, hofadd, hofmul]
        congr 1
        have h2y : y + y = 2 * y := by
          have h11 : (1 : Q) + 1 = 2 := (Q.ofNat_add 1 1).symm
          rw [← h11, Q.add_mul, Q.one_mul]
        rw [h2y, ← Q.mul_assoc, Q.mul_comm (Q.ofNat (Nk k)) 2]
      rw [hev, QC.normSq_ofQ]
      change (2 * Q.ofNat (Nk k) * y) * (2 * Q.ofNat (Nk k) * y) ≤
             (1 * (2 * Q.ofNat (Nk k) * 1)) * (1 * (2 * Q.ofNat (Nk k) * 1))
      rw [Q.one_mul, Q.mul_one]
      have hsq : (2 * Q.ofNat (Nk k) * y) * (2 * Q.ofNat (Nk k) * y) =
                 (2 * Q.ofNat (Nk k)) * (2 * Q.ofNat (Nk k)) * (y * y) := by
        generalize 2 * Q.ofNat (Nk k) = t
        rw [Q.mul_assoc, ← Q.mul_assoc y t y, Q.mul_comm y t, Q.mul_assoc t y y, ← Q.mul_assoc]
      rw [hsq]
      have h1 := Q.mul_le_mul_of_nonneg_left hysq (Q.sq_nonneg (2 * Q.ofNat (Nk k)))
      rwa [Q.mul_one] at h1
    | 2, 0 =>
      have hev : ((polyG k).D 2 0).eval x y = QC.ofQ (2 * Q.ofNat (Nk k)) := by
        simp only [Poly2.D, Poly2.iterDx, Poly2.iterDy, polyG, Poly2.dx, Poly2.eval,
                   QC.zero_mul, QC.mul_zero, QC.zero_add, QC.add_zero, QC.one_mul, QC.mul_one]
        change QC.ofQ (Q.ofNat (Nk k)) * (QC.ofQ 1 + QC.ofQ 1) = QC.ofQ (2 * Q.ofNat (Nk k))
        rw [hofadd, hofmul]
        congr 1
        have h11 : (1 : Q) + 1 = 2 := (Q.ofNat_add 1 1).symm
        rw [h11, Q.mul_comm]
      rw [hev, QC.normSq_ofQ]
      change (2 * Q.ofNat (Nk k)) * (2 * Q.ofNat (Nk k)) ≤
             (1 * ((2 * Q.ofNat (Nk k)) * ((2 * Q.ofNat (Nk k)) * 1))) *
             (1 * ((2 * Q.ofNat (Nk k)) * ((2 * Q.ofNat (Nk k)) * 1)))
      rw [Q.one_mul, Q.mul_one]
      have hge1 : (1 : Q) ≤ 2 * Q.ofNat (Nk k) := by
        have := Q.mul_le_mul_of_nonneg_left h1leN (Q.zero_le_ofNat 2)
        rw [Q.mul_one] at this; exact Q.le_trans (Q.ofNat_le (by decide : 1 ≤ 2)) this
      have hnn : (0 : Q) ≤ 2 * Q.ofNat (Nk k) := Q.le_trans Q.zero_le_one hge1
      have hle : 2 * Q.ofNat (Nk k) ≤ (2 * Q.ofNat (Nk k)) * (2 * Q.ofNat (Nk k)) := by
        have := Q.mul_le_mul_of_nonneg_left hge1 hnn; rwa [Q.mul_one] at this
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hle hnn)
        (Q.mul_le_mul_of_nonneg_left hle (Q.mul_nonneg hnn hnn))
    | 0, 2 =>
      have hev : ((polyG k).D 0 2).eval x y = QC.ofQ (2 * Q.ofNat (Nk k)) := by
        simp only [Poly2.D, Poly2.iterDx, Poly2.iterDy, polyG, Poly2.dy, Poly2.eval,
                   QC.zero_mul, QC.mul_zero, QC.zero_add, QC.add_zero, QC.one_mul, QC.mul_one]
        change QC.ofQ (Q.ofNat (Nk k)) * (QC.ofQ 1 + QC.ofQ 1) = QC.ofQ (2 * Q.ofNat (Nk k))
        rw [hofadd, hofmul]
        congr 1
        have h11 : (1 : Q) + 1 = 2 := (Q.ofNat_add 1 1).symm
        rw [h11, Q.mul_comm]
      rw [hev, QC.normSq_ofQ]
      change (2 * Q.ofNat (Nk k)) * (2 * Q.ofNat (Nk k)) ≤
             (1 * ((2 * Q.ofNat (Nk k)) * ((2 * Q.ofNat (Nk k)) * 1))) *
             (1 * ((2 * Q.ofNat (Nk k)) * ((2 * Q.ofNat (Nk k)) * 1)))
      rw [Q.one_mul, Q.mul_one]
      have hge1 : (1 : Q) ≤ 2 * Q.ofNat (Nk k) := by
        have := Q.mul_le_mul_of_nonneg_left h1leN (Q.zero_le_ofNat 2)
        rw [Q.mul_one] at this; exact Q.le_trans (Q.ofNat_le (by decide : 1 ≤ 2)) this
      have hnn : (0 : Q) ≤ 2 * Q.ofNat (Nk k) := Q.le_trans Q.zero_le_one hge1
      have hle : 2 * Q.ofNat (Nk k) ≤ (2 * Q.ofNat (Nk k)) * (2 * Q.ofNat (Nk k)) := by
        have := Q.mul_le_mul_of_nonneg_left hge1 hnn; rwa [Q.mul_one] at this
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hle hnn)
        (Q.mul_le_mul_of_nonneg_left hle (Q.mul_nonneg hnn hnn))
    | 1, 1 =>
      have hz : ((polyG k).D 1 1).eval x y = QC.zero := by
        simp only [Poly2.D, Poly2.iterDx, Poly2.iterDy, polyG, Poly2.dx, Poly2.dy, Poly2.eval,
                   QC.zero_mul, QC.mul_zero, QC.zero_add, QC.add_zero]
      rw [hz, QC.normSq_zero]; exact Q.sq_nonneg _
    | a + 3, _ => omega
    | _, b + 3 => omega
    | a + 2, b + 1 => omega
    | a + 1, b + 2 => omega

/-- Exact 2D derivative bound for `h_k = 1 - g_k^2` on `J_k`. -/
theorem polyH_derivBounded {k : Nat} (hk : 1 ≤ k) {x y : Q} (hJ : InAnnulus k (x * x + y * y)) (M : Nat) :
    (polyH k).DerivBounded x y 1 (4 * Q.ofNat (Nk k)) M := by
  have hNnn : (0 : Q) ≤ Q.ofNat (Nk k) := Q.zero_le_ofNat (Nk k)
  have h2Nnn : (0 : Q) ≤ 2 * Q.ofNat (Nk k) := Q.mul_nonneg (Q.zero_le_ofNat 2) hNnn
  have hg := polyG_derivBounded hk hJ M
  have hgsq := Poly2.derivBounded_mul Q.zero_le_one Q.zero_le_one h2Nnn h2Nnn hg hg
  have h4N : 2 * Q.ofNat (Nk k) + 2 * Q.ofNat (Nk k) = 4 * Q.ofNat (Nk k) := by
    rw [← Q.add_mul]; congr 1
  rw [Q.one_mul, h4N] at hgsq
  have hneg_const : (Poly2.const (QC.ofQ (-1))).DerivBounded x y 1 0 M := by
    intro a b _
    by_cases hgt : 0 < a + b
    · rw [Poly2.hasDeg_const _ x y a b hgt, QC.normSq_zero]; exact Q.sq_nonneg _
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      change (QC.ofQ (-1)).normSq ≤ (1 * 1) * (1 * 1)
      rw [QC.normSq_ofQ, Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul, Q.one_mul]; exact Q.le_refl 1
  have hneg_gsq := Poly2.derivBounded_mul Q.zero_le_one Q.zero_le_one (Q.le_refl 0)
    (Q.mul_nonneg (Q.zero_le_ofNat 4) hNnn) hneg_const hgsq
  rw [Q.one_mul, Q.zero_add] at hneg_gsq
  intro a b hab
  unfold polyH
  rw [Poly2.D_add]
  by_cases hgt : 0 < a + b
  · change (((Poly2.const QC.one).D a b).eval x y +
            ((Poly2.mul (.const (QC.ofQ (-1))) (.mul (polyG k) (polyG k))).D a b).eval x y).normSq ≤ _
    rw [Poly2.hasDeg_const _ x y a b hgt, QC.zero_add]
    exact hneg_gsq a b hab
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    change (QC.one + QC.ofQ (-1) * ((polyG k).eval x y * (polyG k).eval x y)).normSq ≤ (1 * 1) * (1 * 1)
    rw [Q.one_mul, Q.one_mul]
    have hg0 := hg 0 0 (Nat.zero_le M)
    change ((polyG k).eval x y).normSq ≤ (1 * 1) * (1 * 1) at hg0
    rw [Q.one_mul, Q.one_mul] at hg0
    have hofmul : ∀ p q : Q, QC.ofQ p * QC.ofQ q = QC.ofQ (p * q) := by
      intro p q; unfold QC.ofQ
      change QC.mk (p * q - 0 * 0) (p * 0 + 0 * q) = QC.mk (p * q) 0
      rw [Q.zero_mul 0, Q.mul_zero p, Q.zero_mul q, Q.add_zero, Q.sub_eq_add_neg]
      have h0 : -(0 : Q) = 0 := by have := Q.add_neg_self (0 : Q); rwa [Q.zero_add] at this
      rw [h0, Q.add_zero]
    have hofadd : ∀ p q : Q, QC.ofQ p + QC.ofQ q = QC.ofQ (p + q) := by
      intro p q; unfold QC.ofQ; change QC.mk (p + q) (0 + 0) = QC.mk (p + q) 0; rw [Q.zero_add]
    have hgeval : (polyG k).eval x y = QC.ofQ (Q.ofNat (Nk k) * ((x * x + y * y) - sk k)) := by
      change QC.ofQ (Q.ofNat (Nk k)) * ((QC.ofQ x * QC.ofQ x + QC.ofQ y * QC.ofQ y) + QC.ofQ (-(sk k))) = _
      rw [hofmul, hofmul, hofadd, hofadd, hofmul, Q.sub_eq_add_neg]
    rw [hgeval] at hg0 ⊢
    rw [QC.normSq_ofQ] at hg0
    generalize Q.ofNat (Nk k) * ((x * x + y * y) - sk k) = u at hg0 ⊢
    rw [hofmul, hofmul]
    change (QC.ofQ 1 + QC.ofQ (-1 * (u * u))).normSq ≤ 1
    rw [hofadd, QC.normSq_ofQ, Q.neg_mul, Q.one_mul, ← Q.sub_eq_add_neg]
    have hnn : (0 : Q) ≤ 1 - u * u := Q.sub_nonneg_iff.mpr hg0
    have hle1 : 1 - u * u ≤ 1 := Q.sub_le_self (Q.sq_nonneg u)
    have h1 := Q.mul_le_mul_of_nonneg_right hle1 hnn
    rw [Q.one_mul] at h1
    exact Q.le_trans h1 hle1

/-- Exact 2D derivative bound for `w_k(x, y) = (x - i y)^2 / s_k` on `J_k`. -/
theorem polyW_derivBounded {k : Nat} (hk : 1 ≤ k) {x y : Q} (hJ : InAnnulus k (x * x + y * y)) (M : Nat) :
    (polyW k).DerivBounded x y ((1 : Q) + (1 : Q) / Q.ofNat (Hk k)) 4 M := by
  have hsk_pos : (0 : Q) < sk k := Q.lt_of_lt_of_le (Q.div_pos Q.zero_lt_one Q.zero_lt_two) (sk_ge_half hk)
  have hH_pos : (0 : Q) < Q.ofNat (Hk k) := Q.zero_lt_ofNat (by have := Hk_ge_eight hk; omega)
  have hCge1 : (1 : Q) ≤ 1 + (1 : Q) / Q.ofNat (Hk k) :=
    Q.le_add_of_nonneg_right (Q.div_nonneg Q.zero_le_one hH_pos)
  have hCnn : (0 : Q) ≤ 1 + (1 : Q) / Q.ofNat (Hk k) := Q.le_trans Q.zero_le_one hCge1
  have hinv_sk_le2 : (1 : Q) / sk k ≤ 2 := by
    rw [Q.div_le_iff hsk_pos]
    have h1 := Q.mul_le_mul_of_nonneg_left (sk_ge_half hk) (Q.zero_le_ofNat 2)
    have h2h : (2 : Q) * ((1 : Q) / 2) = 1 := by rw [Q.mul_comm]; exact Q.div_mul_cancel Q.zero_lt_two.2.symm
    change (2 : Q) * ((1 : Q) / 2) ≤ (2 : Q) * sk k at h1
    rwa [h2h] at h1
  have hle1 : x * x + y * y ≤ 1 :=
    Q.le_trans hJ.2 (Q.le_trans (sHi_le_dyadic hk)
      (Q.sub_le_self (Q.div_nonneg Q.zero_le_one (Q.pow_pos Q.zero_lt_two (k + 1)))))
  have hz_ns : (polyZBar.eval x y).normSq = x * x + y * y := by
    change (QC.ofQ x + QC.negI * QC.ofQ y).normSq = x * x + y * y
    have hev : QC.ofQ x + QC.negI * QC.ofQ y = QC.mk x (-y) := by
      change QC.mk (x + (0 * y - (-1) * 0)) (0 + (0 * 0 + (-1) * y)) = QC.mk x (-y)
      rw [Q.zero_mul y, Q.mul_zero (-1 : Q), Q.sub_self, Q.add_zero, Q.zero_mul 0,
          Q.zero_add, Q.zero_add, Q.neg_mul, Q.one_mul]
    rw [hev]
    change x * x + (-y) * (-y) = x * x + y * y
    rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
  have hscale_le : ∀ {u : QC} {A : Q}, (0 : Q) ≤ A → u.normSq ≤ A * A →
      u.normSq ≤ ((1 + (1 : Q) / Q.ofNat (Hk k)) * A) * ((1 + (1 : Q) / Q.ofNat (Hk k)) * A) := by
    intro u A hA hu
    have hAle : A ≤ (1 + (1 : Q) / Q.ofNat (Hk k)) * A := by
      have := Q.mul_le_mul_of_nonneg_right hCge1 hA; rwa [Q.one_mul] at this
    exact Q.le_trans hu (Q.le_trans (Q.mul_le_mul_of_nonneg_right hAle hA)
      (Q.mul_le_mul_of_nonneg_left hAle (Q.mul_nonneg hCnn hA)))
  have h2z_le4 : (QC.ofQ ((1 : Q) / sk k) * (polyZBar.eval x y + polyZBar.eval x y)).normSq ≤ 4 * 4 := by
    rw [QC.normSq_mul, QC.normSq_ofQ]
    have h2z : (polyZBar.eval x y + polyZBar.eval x y).normSq ≤ 2 * 2 := by
      have h1 : (polyZBar.eval x y).normSq ≤ 1 * 1 := by rw [hz_ns, Q.one_mul]; exact hle1
      have hsum := QC.normSq_add_le Q.zero_le_one Q.zero_le_one h1 h1
      have h11 : (1 : Q) + 1 = 2 := (Q.ofNat_add 1 1).symm
      rwa [h11] at hsum
    have hinv_sq : ((1 : Q) / sk k) * ((1 : Q) / sk k) ≤ 2 * 2 :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right hinv_sk_le2 (Q.div_nonneg Q.zero_le_one hsk_pos))
        (Q.mul_le_mul_of_nonneg_left hinv_sk_le2 (Q.zero_le_ofNat 2))
    have h1 := Q.mul_le_mul_of_nonneg_right hinv_sq (QC.normSq_nonneg (polyZBar.eval x y + polyZBar.eval x y))
    have h2 := Q.mul_le_mul_of_nonneg_left h2z (Q.mul_nonneg (Q.zero_le_ofNat 2) (Q.zero_le_ofNat 2))
    have h44 : (2 * 2 : Q) * (2 * 2) = 4 * 4 := by
      have h4 : (2 : Q) * 2 = 4 := (Q.ofNat_mul 2 2).symm; rw [h4]
    exact Q.le_trans (Q.le_trans h1 h2) (by change (2 * 2 : Q) * (2 * 2) ≤ 4 * 4; rw [h44]; exact Q.le_refl _)
  have hconst_le16 : (QC.ofQ ((1 : Q) / sk k) * (QC.one + QC.one)).normSq ≤ (4 * 4) * (4 * 4) := by
    rw [QC.normSq_mul, QC.normSq_ofQ]
    have h2 : (QC.one + QC.one).normSq = 4 := by
      change (1 + 1 : Q) * (1 + 1) + (0 + 0) * (0 + 0) = 4
      rw [Q.zero_add, Q.zero_mul, Q.add_zero]
      have h11 : (1 : Q) + 1 = 2 := (Q.ofNat_add 1 1).symm; rw [h11]; exact (Q.ofNat_mul 2 2).symm
    rw [h2]
    have hinv_sq : ((1 : Q) / sk k) * ((1 : Q) / sk k) ≤ 4 := by
      have := Q.le_trans (Q.mul_le_mul_of_nonneg_right hinv_sk_le2 (Q.div_nonneg Q.zero_le_one hsk_pos))
        (Q.mul_le_mul_of_nonneg_left hinv_sk_le2 (Q.zero_le_ofNat 2))
      have h4 : (2 : Q) * 2 = 4 := (Q.ofNat_mul 2 2).symm; rwa [h4] at this
    have h1 := Q.mul_le_mul_of_nonneg_right hinv_sq (Q.zero_le_ofNat 4)
    have h16 : (4 : Q) * 4 ≤ (4 * 4) * (4 * 4) := by
      have hle : (1 : Q) ≤ 4 * 4 := Q.ofNat_le (by decide : 1 ≤ 4 * 4)
      have := Q.mul_le_mul_of_nonneg_left hle (Q.mul_nonneg (Q.zero_le_ofNat 4) (Q.zero_le_ofNat 4))
      rwa [Q.mul_one] at this
    exact Q.le_trans h1 h16
  have hdegW : (polyW k).HasDeg x y 2 := by
    unfold polyW polyZBar
    have hz1 : (Poly2.add .varX (.mul (.const QC.negI) .varY)).HasDeg x y 1 :=
      Poly2.hasDeg_add (Poly2.hasDeg_varX x y)
        (Poly2.hasDeg_mul (Poly2.hasDeg_const _ x y) (Poly2.hasDeg_varY x y))
    exact Poly2.hasDeg_mul (Poly2.hasDeg_const _ x y) (Poly2.hasDeg_mul hz1 hz1)
  intro a b _
  by_cases hgt : 2 < a + b
  · rw [hdegW a b hgt, QC.normSq_zero]; exact Q.sq_nonneg _
  · match a, b with
    | 0, 0 =>
      change ((polyW k).eval x y).normSq ≤ ((1 + (1 : Q) / Q.ofNat (Hk k)) * 1) * ((1 + (1 : Q) / Q.ofNat (Hk k)) * 1)
      rw [Q.mul_one]
      change (QC.ofQ ((1 : Q) / sk k) * (polyZBar.eval x y * polyZBar.eval x y)).normSq ≤ _
      rw [QC.normSq_mul, QC.normSq_mul, QC.normSq_ofQ, hz_ns]
      have hrat : (x * x + y * y) / sk k ≤ 1 + (1 : Q) / Q.ofNat (Hk k) := by
        have h1 : (x * x + y * y) / sk k ≤ (sk k + epsk k) / sk k :=
          Q.mul_le_mul_of_nonneg_right hJ.2 (Q.inv_pos hsk_pos).1
        have h2 : (sk k + epsk k) / sk k = 1 + epsk k / sk k := by
          change (sk k + epsk k) * Q.inv (sk k) = 1 + epsk k * Q.inv (sk k)
          rw [Q.add_mul, Q.mul_inv_self hsk_pos.2.symm]
        rw [h2] at h1
        have hN_eq : Q.ofNat (Nk k) = 2 * Q.ofNat (Hk k) := Q.ofNat_mul 2 (Hk k)
        have heps_div_sk : epsk k / sk k ≤ (1 : Q) / Q.ofNat (Hk k) := by
          unfold epsk; rw [Q.div_le_iff hsk_pos]
          have hmul := Q.mul_le_mul_of_nonneg_left (sk_ge_half hk) (Q.div_nonneg Q.zero_le_one hH_pos)
          have hprod : (1 : Q) / Q.ofNat (Hk k) * ((1 : Q) / 2) = (1 : Q) / Q.ofNat (Nk k) := by
            have hNne : Q.ofNat (Nk k) ≠ 0 := (Q.zero_lt_ofNat (Nk_pos hk)).2.symm
            have heq : ((1 : Q) / Q.ofNat (Hk k) * ((1 : Q) / 2)) * Q.ofNat (Nk k) = 1 := by
              rw [hN_eq, Q.mul_comm (2 : Q), ← Q.mul_assoc, Q.mul_assoc ((1 : Q) / Q.ofNat (Hk k)),
                  Q.mul_comm ((1 : Q) / 2), ← Q.mul_assoc ((1 : Q) / Q.ofNat (Hk k)),
                  Q.div_mul_cancel hH_pos.2.symm, Q.one_mul, Q.div_mul_cancel Q.zero_lt_two.2.symm]
            have eq1 : ((1 : Q) / Q.ofNat (Hk k) * ((1 : Q) / 2)) * Q.ofNat (Nk k) =
                       ((1 : Q) / Q.ofNat (Nk k)) * Q.ofNat (Nk k) := by rw [heq, Q.div_mul_cancel hNne]
            have eq2 := congrArg (fun t => t / Q.ofNat (Nk k)) eq1
            simpa only [Q.mul_div_cancel hNne] using eq2
          rwa [hprod] at hmul
        exact Q.le_trans h1 (Q.add_le_add (Q.le_refl 1) heps_div_sk)
      have hnn_s : (0 : Q) ≤ (x * x + y * y) / sk k :=
        Q.div_nonneg (Q.le_trans (Q.sq_nonneg x) (Q.le_add_of_nonneg_right (Q.sq_nonneg y))) hsk_pos
      have hsq_eq : ((1 : Q) / sk k) * ((1 : Q) / sk k) * ((x * x + y * y) * (x * x + y * y)) =
                    ((x * x + y * y) / sk k) * ((x * x + y * y) / sk k) := by
        change (1 * Q.inv (sk k)) * (1 * Q.inv (sk k)) * ((x * x + y * y) * (x * x + y * y)) =
               ((x * x + y * y) * Q.inv (sk k)) * ((x * x + y * y) * Q.inv (sk k))
        rw [Q.one_mul]
        generalize Q.inv (sk k) = u; generalize x * x + y * y = v
        calc u * u * (v * v) = u * (u * (v * v)) := Q.mul_assoc u u (v * v)
          _ = u * ((u * v) * v) := by rw [Q.mul_assoc u v v]
          _ = u * ((v * u) * v) := by rw [Q.mul_comm u v]
          _ = (u * (v * u)) * v := by rw [← Q.mul_assoc u (v * u) v]
          _ = ((v * u) * u) * v := by rw [Q.mul_comm u (v * u)]
          _ = (v * u) * (u * v) := Q.mul_assoc (v * u) u v
          _ = (v * u) * (v * u) := by rw [Q.mul_comm u v]
      rw [hsq_eq]
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hrat hnn_s) (Q.mul_le_mul_of_nonneg_left hrat hCnn)
    | 1, 0 =>
      have hev : ((polyW k).D 1 0).eval x y = QC.ofQ ((1 : Q) / sk k) * (polyZBar.eval x y + polyZBar.eval x y) := by
        simp only [Poly2.D, Poly2.iterDx, Poly2.iterDy, polyW, polyZBar, Poly2.dx, Poly2.eval,
                   QC.zero_mul, QC.mul_zero, QC.zero_add, QC.add_zero, QC.one_mul, QC.mul_one]
      rw [hev]
      change _ ≤ ((1 + (1 : Q) / Q.ofNat (Hk k)) * (4 * 1)) * ((1 + (1 : Q) / Q.ofNat (Hk k)) * (4 * 1))
      rw [Q.mul_one]
      exact hscale_le (Q.zero_le_ofNat 4) h2z_le4
    | 0, 1 =>
      have hev : ((polyW k).D 0 1).eval x y =
                 QC.ofQ ((1 : Q) / sk k) * (QC.negI * polyZBar.eval x y + polyZBar.eval x y * QC.negI) := by
        simp only [Poly2.D, Poly2.iterDx, Poly2.iterDy, polyW, polyZBar, Poly2.dy, Poly2.eval,
                   QC.zero_mul, QC.zero_add, QC.mul_one]
      have hns : (QC.ofQ ((1 : Q) / sk k) * (QC.negI * polyZBar.eval x y + polyZBar.eval x y * QC.negI)).normSq =
                 (QC.ofQ ((1 : Q) / sk k) * (polyZBar.eval x y + polyZBar.eval x y)).normSq := by
        have hcomm : polyZBar.eval x y * QC.negI = QC.negI * polyZBar.eval x y := by
          generalize polyZBar.eval x y = z
          cases z with | mk a b =>
          change QC.mk (a * 0 - b * (-1)) (a * (-1) + b * 0) = QC.mk (0 * a - (-1) * b) (0 * b + (-1) * a)
          rw [Q.mul_zero a, Q.mul_zero b, Q.zero_mul a, Q.zero_mul b, Q.mul_comm a (-1), Q.mul_comm b (-1),
              Q.add_zero, Q.zero_add]
        rw [hcomm, ← QC.mul_add, QC.normSq_mul, QC.normSq_mul, QC.normSq_mul, QC.normSq_negI, Q.one_mul]
      rw [hev, hns]
      change _ ≤ ((1 + (1 : Q) / Q.ofNat (Hk k)) * (4 * 1)) * ((1 + (1 : Q) / Q.ofNat (Hk k)) * (4 * 1))
      rw [Q.mul_one]
      exact hscale_le (Q.zero_le_ofNat 4) h2z_le4
    | 2, 0 =>
      have hev : ((polyW k).D 2 0).eval x y = QC.ofQ ((1 : Q) / sk k) * (QC.one + QC.one) := by
        simp only [Poly2.D, Poly2.iterDx, Poly2.iterDy, polyW, polyZBar, Poly2.dx, Poly2.eval,
                   QC.zero_mul, QC.mul_zero, QC.zero_add, QC.add_zero, QC.one_mul, QC.mul_one]
      rw [hev]
      change _ ≤ ((1 + (1 : Q) / Q.ofNat (Hk k)) * (4 * (4 * 1))) * ((1 + (1 : Q) / Q.ofNat (Hk k)) * (4 * (4 * 1)))
      rw [Q.mul_one]
      exact hscale_le (Q.mul_nonneg (Q.zero_le_ofNat 4) (Q.zero_le_ofNat 4)) hconst_le16
    | 1, 1 =>
      have hev : ((polyW k).D 1 1).eval x y = QC.ofQ ((1 : Q) / sk k) * (QC.negI + QC.negI) := by
        simp only [Poly2.D, Poly2.iterDx, Poly2.iterDy, polyW, polyZBar, Poly2.dx, Poly2.dy, Poly2.eval,
                   QC.zero_mul, QC.mul_zero, QC.zero_add, QC.add_zero, QC.one_mul, QC.mul_one]
      have hns : (QC.ofQ ((1 : Q) / sk k) * (QC.negI + QC.negI)).normSq =
                 (QC.ofQ ((1 : Q) / sk k) * (QC.one + QC.one)).normSq := by
        have hni : QC.negI + QC.negI = QC.negI * (QC.one + QC.one) := by
          rw [QC.mul_add, QC.mul_one]
        rw [hni, QC.normSq_mul, QC.normSq_mul, QC.normSq_mul, QC.normSq_negI, Q.one_mul]
      rw [hev, hns]
      change _ ≤ ((1 + (1 : Q) / Q.ofNat (Hk k)) * (4 * (4 * 1))) * ((1 + (1 : Q) / Q.ofNat (Hk k)) * (4 * (4 * 1)))
      rw [Q.mul_one]
      exact hscale_le (Q.mul_nonneg (Q.zero_le_ofNat 4) (Q.zero_le_ofNat 4)) hconst_le16
    | 0, 2 =>
      have hev : ((polyW k).D 0 2).eval x y = QC.ofQ ((1 : Q) / sk k) * (QC.negI * QC.negI + QC.negI * QC.negI) := by
        simp only [Poly2.D, Poly2.iterDx, Poly2.iterDy, polyW, polyZBar, Poly2.dy, Poly2.eval,
                   QC.zero_mul, QC.mul_zero, QC.zero_add, QC.add_zero, QC.mul_one]
      have hns : (QC.ofQ ((1 : Q) / sk k) * (QC.negI * QC.negI + QC.negI * QC.negI)).normSq =
                 (QC.ofQ ((1 : Q) / sk k) * (QC.one + QC.one)).normSq := by
        have hni : QC.negI * QC.negI + QC.negI * QC.negI = (QC.negI * QC.negI) * (QC.one + QC.one) := by
          rw [QC.mul_add, QC.mul_one]
        rw [hni, QC.normSq_mul, QC.normSq_mul, QC.normSq_mul, QC.normSq_mul, QC.normSq_negI, Q.one_mul, Q.one_mul]
      rw [hev, hns]
      change _ ≤ ((1 + (1 : Q) / Q.ofNat (Hk k)) * (4 * (4 * 1))) * ((1 + (1 : Q) / Q.ofNat (Hk k)) * (4 * (4 * 1)))
      rw [Q.mul_one]
      exact hscale_le (Q.mul_nonneg (Q.zero_le_ofNat 4) (Q.zero_le_ofNat 4)) hconst_le16
    | a + 3, _ => omega
    | _, b + 3 => omega
    | a + 2, b + 1 => omega
    | a + 1, b + 2 => omega

/-- Exact 2D derivative bound for `q_k(x, y) = (x - i y)^{N_k} / s_k^{H_k}` on `J_k`. -/
theorem polyQ_derivBounded {k : Nat} (hk : 1 ≤ k) {x y : Q} (hJ : InAnnulus k (x * x + y * y)) (M : Nat) :
    (polyQ k).DerivBounded x y 3 (2 * Q.ofNat (Nk k)) M := by
  have hH_pos : (0 : Q) < Q.ofNat (Hk k) := Q.zero_lt_ofNat (by have := Hk_ge_eight hk; omega)
  have hCnn : (0 : Q) ≤ 1 + (1 : Q) / Q.ofNat (Hk k) :=
    Q.le_trans Q.zero_le_one (Q.le_add_of_nonneg_right (Q.div_nonneg Q.zero_le_one hH_pos))
  have hpow := Poly2.derivBounded_pow hCnn (Q.zero_le_ofNat 4) (polyW_derivBounded hk hJ M) (Hk k)
  have hC3 : (1 + (1 : Q) / Q.ofNat (Hk k)) ^ Hk k ≤ 3 :=
    one_add_inv_pow_le_three (by have := Hk_ge_eight hk; omega)
  have hAeq : Q.ofNat (Hk k) * Q.ofNat 4 = 2 * Q.ofNat (Nk k) := by
    unfold Nk; rw [← Q.ofNat_mul (Hk k) 4]
    change Q.ofNat (Hk k * 4) = Q.ofNat 2 * Q.ofNat (2 * Hk k)
    rw [← Q.ofNat_mul 2 (2 * Hk k)]
    congr 1; omega
  intro a b hab
  have h1 := hpow a b hab
  rw [hAeq] at h1
  have h2Nnn : (0 : Q) ≤ (2 * Q.ofNat (Nk k)) ^ (a + b) :=
    Q.pow_nonneg (Q.mul_nonneg (Q.zero_le_ofNat 2) (Q.zero_le_ofNat (Nk k))) (a + b)
  have hle : (1 + (1 : Q) / Q.ofNat (Hk k)) ^ Hk k * (2 * Q.ofNat (Nk k)) ^ (a + b) ≤
             3 * (2 * Q.ofNat (Nk k)) ^ (a + b) :=
    Q.mul_le_mul_of_nonneg_right hC3 h2Nnn
  have hnn1 : (0 : Q) ≤ (1 + (1 : Q) / Q.ofNat (Hk k)) ^ Hk k * (2 * Q.ofNat (Nk k)) ^ (a + b) :=
    Q.mul_nonneg (Q.pow_nonneg hCnn (Hk k)) h2Nnn
  have hnn2 : (0 : Q) ≤ 3 * (2 * Q.ofNat (Nk k)) ^ (a + b) :=
    Q.mul_nonneg (Q.zero_le_ofNat 3) h2Nnn
  exact Q.le_trans h1 (Q.le_trans (Q.mul_le_mul_of_nonneg_right hle hnn1) (Q.mul_le_mul_of_nonneg_left hle hnn2))

/-- Exact 2D Cartesian derivative bound for `ψ_{k,m}` on `J_k`:
    `|D^α ψ_{k,m}(x, y)| ≤ 3 · ((4 m + 6) N_k)^{|α|}` for all `|α| ≤ m`. -/
theorem polyPsi_derivBounded {k m : Nat} (hk : 1 ≤ k) {x y : Q} (hJ : InAnnulus k (x * x + y * y)) :
    (polyPsi k m).DerivBounded x y 3 (Q.ofNat (4 * m + 6) * Q.ofNat (Nk k)) m := by
  have hNnn : (0 : Q) ≤ Q.ofNat (Nk k) := Q.zero_le_ofNat (Nk k)
  have h4Nnn : (0 : Q) ≤ 4 * Q.ofNat (Nk k) := Q.mul_nonneg (Q.zero_le_ofNat 4) hNnn
  have h2Nnn : (0 : Q) ≤ 2 * Q.ofNat (Nk k) := Q.mul_nonneg (Q.zero_le_ofNat 2) hNnn
  have hhpow := Poly2.derivBounded_pow Q.zero_le_one h4Nnn (polyH_derivBounded hk hJ m) (m + 1)
  have hone : (1 : Q) ^ (m + 1) = 1 := by
    induction (m + 1) with | zero => rfl | succ r ih => change 1 * (1 : Q) ^ r = 1; rw [ih, Q.one_mul]
  rw [hone] at hhpow
  have hmul := Poly2.derivBounded_mul Q.zero_le_one (Q.zero_le_ofNat 3)
    (Q.mul_nonneg (Q.zero_le_ofNat (m + 1)) h4Nnn) h2Nnn hhpow (polyQ_derivBounded hk hJ m)
  rw [Q.one_mul] at hmul
  have hcoeff : Q.ofNat (m + 1) * (4 * Q.ofNat (Nk k)) + 2 * Q.ofNat (Nk k) =
                Q.ofNat (4 * m + 6) * Q.ofNat (Nk k) := by
    rw [← Q.mul_assoc, ← Q.add_mul]
    congr 1
    change Q.ofNat (m + 1) * Q.ofNat 4 + Q.ofNat 2 = Q.ofNat (4 * m + 6)
    rw [← Q.ofNat_mul, ← Q.ofNat_add]
    congr 1; omega
  rwa [hcoeff] at hmul

/-- Weighted derivative bound on `J_k`:
    with `ν(x, y) = 1 - (x^2 + y^2)`, for all `a + b ≤ m`,
    `ν(x, y)^{a+b} · |D^α ψ_{k,m}(x, y)| ≤ 3 · (8 (4 m + 6) k^2)^m`. -/
theorem polyPsi_weighted_deriv_bound {k m : Nat} (hk : 1 ≤ k) {x y : Q}
    (hJ : InAnnulus k (x * x + y * y)) {a b : Nat} (hab : a + b ≤ m) :
    let nu := (1 : Q) - (x * x + y * y)
    let bound := (3 : Q) * (Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k)) ^ m
    (nu ^ (a + b) * nu ^ (a + b)) * (((polyPsi k m).D a b).eval x y).normSq ≤ bound * bound := by
  intro nu bound
  have hnu_nn : (0 : Q) ≤ nu := by
    rw [Q.sub_nonneg_iff]
    exact Q.le_trans hJ.2 (Q.le_trans (sHi_le_dyadic hk)
      (Q.sub_le_self (Q.div_nonneg Q.zero_le_one (Q.pow_pos Q.zero_lt_two (k + 1)))))
  have hnu_le : nu ≤ (1 : Q) / (2 : Q) ^ k := by
    have h1 := (annulus_strict_bounds hk).1.1
    have h2 : (1 : Q) - (1 : Q) / (2 : Q) ^ k ≤ x * x + y * y := Q.le_trans h1 hJ.1
    rw [← Q.sub_nonneg_iff]
    have hd : (1 : Q) / (2 : Q) ^ k - (1 - (x * x + y * y)) = (x * x + y * y) - (1 - (1 : Q) / (2 : Q) ^ k) := by
      generalize (1 : Q) / (2 : Q) ^ k = a; generalize x * x + y * y = s
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.neg_add 1 (-s), Q.neg_add 1 (-a), Q.neg_neg s, Q.neg_neg a]
      rw [Q.add_comm a (-1 + s), Q.add_assoc (-1 : Q) s a, Q.add_comm (-1 : Q) (s + a),
          Q.add_assoc s a (-1 : Q), Q.add_comm a (-1 : Q)]
    rw [hd, Q.sub_nonneg_iff]
    exact h2
  have hnuN : nu * Q.ofNat (Nk k) ≤ 8 * (Q.ofNat k * Q.ofNat k) := by
    have h1 := Q.mul_le_mul_of_nonneg_right hnu_le (Q.zero_le_ofNat (Nk k))
    have heq : (1 : Q) / (2 : Q) ^ k * Q.ofNat (Nk k) = 8 * (Q.ofNat k * Q.ofNat k) := by
      unfold Nk Hk
      have hN : Q.ofNat (2 * (4 * k * k * 2 ^ k)) = 8 * (Q.ofNat k * Q.ofNat k) * (2 : Q) ^ k := by
        rw [Q.two_pow_eq k]
        change Q.ofNat (2 * (4 * k * k * 2 ^ k)) = Q.ofNat 8 * (Q.ofNat k * Q.ofNat k) * Q.ofNat (2 ^ k)
        rw [← Q.ofNat_mul k k, ← Q.ofNat_mul 8 (k * k), ← Q.ofNat_mul (8 * (k * k)) (2 ^ k)]
        congr 1; rw [Nat.mul_assoc 4 k k, ← Nat.mul_assoc 2 (4 * (k * k)), ← Nat.mul_assoc 2 4 (k * k)]
      rw [hN, ← Q.mul_assoc, Q.mul_comm ((1 : Q) / (2 : Q) ^ k), Q.mul_assoc,
          Q.div_mul_cancel (Q.pow_pos Q.zero_lt_two k).2.symm, Q.mul_one]
    rwa [heq] at h1
  have hd := polyPsi_derivBounded (m := m) hk hJ a b hab
  have hmul := Q.mul_le_mul_of_nonneg_left hd (Q.sq_nonneg (nu ^ (a + b)))
  -- Combine nu^(a+b) * (3 * ((4m+6)*Nk)^(a+b)) = 3 * ((4m+6) * (nu * Nk))^(a+b) <= bound
  have hcomb_val : nu ^ (a + b) * (3 * (Q.ofNat (4 * m + 6) * Q.ofNat (Nk k)) ^ (a + b)) ≤ bound := by
    have heq : nu ^ (a + b) * (3 * (Q.ofNat (4 * m + 6) * Q.ofNat (Nk k)) ^ (a + b)) =
               3 * (Q.ofNat (4 * m + 6) * (nu * Q.ofNat (Nk k))) ^ (a + b) := by
      rw [← Q.mul_assoc, Q.mul_comm (nu ^ (a + b)) 3, Q.mul_assoc 3, ← Q.mul_pow,
          ← Q.mul_assoc nu, Q.mul_comm nu (Q.ofNat (4 * m + 6)), Q.mul_assoc (Q.ofNat (4 * m + 6))]
    rw [heq]
    have hbase : Q.ofNat (4 * m + 6) * (nu * Q.ofNat (Nk k)) ≤
                 Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k) := by
      have h1 := Q.mul_le_mul_of_nonneg_left hnuN (Q.zero_le_ofNat (4 * m + 6))
      have heq2 : Q.ofNat (4 * m + 6) * (8 * (Q.ofNat k * Q.ofNat k)) =
                  Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k) := by
        rw [← Q.mul_assoc, Q.mul_comm (Q.ofNat (4 * m + 6)) 8]
        change Q.ofNat 8 * Q.ofNat (4 * m + 6) * _ = _; rw [← Q.ofNat_mul]
      rwa [heq2] at h1
    have hbase_nn : (0 : Q) ≤ Q.ofNat (4 * m + 6) * (nu * Q.ofNat (Nk k)) :=
      Q.mul_nonneg (Q.zero_le_ofNat _) (Q.mul_nonneg hnu_nn (Q.zero_le_ofNat _))
    have hBge1 : (1 : Q) ≤ Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k) := by
      rw [← Q.ofNat_mul, ← Q.ofNat_mul]
      apply Q.ofNat_le
      have : 1 ≤ k * k := Nat.mul_pos hk hk
      have : 1 ≤ 8 * (4 * m + 6) := by omega
      exact Nat.mul_pos (by omega) (Nat.mul_pos hk hk)
    have hpow_le : (Q.ofNat (4 * m + 6) * (nu * Q.ofNat (Nk k))) ^ (a + b) ≤
                   (Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k)) ^ m := by
      have h1 := Q.pow_le_pow hbase_nn hbase (a + b)
      have h2 : ∀ p q : Nat, p ≤ q → ∀ B : Q, (1 : Q) ≤ B → B ^ p ≤ B ^ q := by
        intro p q hpq B hB
        have hBnn : (0 : Q) ≤ B := Q.le_trans Q.zero_le_one hB
        have hdiff : q = p + (q - p) := by omega
        rw [hdiff, Q.pow_add]
        have hge1 : (1 : Q) ≤ B ^ (q - p) := by
          have hone : (1 : Q) ^ (q - p) = 1 := by
            induction (q - p) with | zero => rfl | succ r ihr => change 1 * (1 : Q) ^ r = 1; rw [ihr, Q.one_mul]
          rw [← hone]; exact Q.pow_le_pow Q.zero_le_one hB (q - p)
        have := Q.mul_le_mul_of_nonneg_left hge1 (Q.pow_nonneg hBnn p)
        rwa [Q.mul_one] at this
      exact Q.le_trans h1 (h2 (a + b) m hab _ hBge1)
    exact Q.mul_le_mul_of_nonneg_left hpow_le (Q.zero_le_ofNat 3)
  have hsq_eq : (nu ^ (a + b) * nu ^ (a + b)) *
      ((3 * (Q.ofNat (4 * m + 6) * Q.ofNat (Nk k)) ^ (a + b)) *
       (3 * (Q.ofNat (4 * m + 6) * Q.ofNat (Nk k)) ^ (a + b))) =
      (nu ^ (a + b) * (3 * (Q.ofNat (4 * m + 6) * Q.ofNat (Nk k)) ^ (a + b))) *
      (nu ^ (a + b) * (3 * (Q.ofNat (4 * m + 6) * Q.ofNat (Nk k)) ^ (a + b))) := by
    generalize nu ^ (a + b) = U
    generalize 3 * (Q.ofNat (4 * m + 6) * Q.ofNat (Nk k)) ^ (a + b) = V
    rw [Q.mul_assoc, ← Q.mul_assoc U V V, Q.mul_comm U V, Q.mul_assoc V U V, ← Q.mul_assoc, Q.mul_comm V U]
  rw [hsq_eq] at hmul
  have hnn_lhs : (0 : Q) ≤ nu ^ (a + b) * (3 * (Q.ofNat (4 * m + 6) * Q.ofNat (Nk k)) ^ (a + b)) :=
    Q.mul_nonneg (Q.pow_nonneg hnu_nn (a + b))
      (Q.mul_nonneg (Q.zero_le_ofNat 3) (Q.pow_nonneg (Q.mul_nonneg (Q.zero_le_ofNat _) (Q.zero_le_ofNat _)) (a + b)))
  have hnn_rhs : (0 : Q) ≤ bound := Q.le_trans hnn_lhs hcomb_val
  exact Q.le_trans hmul (Q.le_trans (Q.mul_le_mul_of_nonneg_right hcomb_val hnn_lhs)
    (Q.mul_le_mul_of_nonneg_left hcomb_val hnn_rhs))

/-- Upper bound on the weighted Sobolev norm `‖ψ_{k,m}; W_ν^{m,1}(𝔻)‖`
    (since `|J_k| = 2 / N_k`, `# {α : |α| ≤ m} ≤ (m + 2)^2`, and `ν^{|α|} |D^α ψ_{k,m}| ≤ 3 (8(4m+6)k^2)^m`). -/
def sobolevUpperBound (k m : Nat) : Q :=
  (6 : Q) * Q.ofNat ((m + 2) * (m + 2)) / Q.ofNat (Nk k) *
  (Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k)) ^ m

/-- Lower bound on the dual pairing `∫_𝔻 a(z) ψ_{k,m}(z) dA(z)`:
    on `J_k`, `(s/s_k)^{2 H_k} ≥ 1/16`, and on the middle half `|N_k(s - s_k)| ≤ 1/2` (measure `1 / N_k`),
    `(1 - u^2)^{m+1} ≥ (1/2)^{m+1}`. -/
def pairingLowerBound (k m : Nat) : Q :=
  Q.ofNat (Mk k) / ((16 : Q) * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1))

/-- **Main Non-Membership Theorem**: for EVERY Sobolev order `m ∈ ℕ` and EVERY constant `B > 0`,
    there exists `k ≥ 1` such that `B · ‖ψ_{k,m}; W_ν^{m,1}(𝔻)‖ < ⟨ψ_{k,m}, a⟩`.
    Hence `a ∉ W_ν^{-m,∞}(𝔻)` for every `m ∈ ℕ`. -/
theorem not_in_weighted_sobolev (m : Nat) (B : Q) (_hB : (0 : Q) < B) :
    ∃ k : Nat, 1 ≤ k ∧ B * sobolevUpperBound k m < pairingLowerBound k m := by
  let C : Q := B * (96 : Q) * Q.ofNat ((m + 2) * (m + 2)) * (2 : Q) ^ (m + 1) *
               (Q.ofNat (8 * (4 * m + 6))) ^ m
  obtain ⟨k, hk, hbeat⟩ := exp_beats_poly m C
  refine ⟨k, hk, ?_⟩
  unfold sobolevUpperBound pairingLowerBound Mk
  have hNpos : (0 : Q) < Q.ofNat (Nk k) := Q.zero_lt_ofNat (Nk_pos hk)
  have h2mpos : (0 : Q) < (2 : Q) ^ (m + 1) := Q.pow_pos Q.zero_lt_two (m + 1)
  have h16pos : (0 : Q) < 16 := Q.zero_lt_ofNat (by decide)
  have hden_pos : (0 : Q) < 16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1) :=
    Q.mul_pos (Q.mul_pos h16pos hNpos) h2mpos
  -- Multiply both sides of `hbeat` by `1 / (16 * Nk * 2^(m+1))`
  have hinv_pos : (0 : Q) < (1 : Q) / (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1)) :=
    Q.div_pos Q.zero_lt_one hden_pos
  have hmul_lt : (C * (Q.ofNat k) ^ (2 * m)) * ((1 : Q) / (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1))) <
                 (2 : Q) ^ k * ((1 : Q) / (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1))) := by
    refine ⟨Q.mul_le_mul_of_nonneg_right hbeat.1 hinv_pos.1, fun heq => hbeat.2 ?_⟩
    have eq2 := congrArg (fun t => t * (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1))) heq
    rw [Q.mul_assoc (C * (Q.ofNat k) ^ (2 * m)), Q.div_mul_cancel hden_pos.2.symm, Q.mul_one,
        Q.mul_assoc ((2 : Q) ^ k), Q.div_mul_cancel hden_pos.2.symm, Q.mul_one] at eq2
    exact eq2
  have hrhs_eq : (2 : Q) ^ k * ((1 : Q) / (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1))) =
                 Q.ofNat (2 ^ k) / (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1)) := by
    rw [Q.two_pow_eq k]
    change Q.ofNat (2 ^ k) * (1 * Q.inv _) = Q.ofNat (2 ^ k) * Q.inv _
    rw [Q.one_mul]
  have hlhs_eq : (C * (Q.ofNat k) ^ (2 * m)) * ((1 : Q) / (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1))) =
                 B * (6 * Q.ofNat ((m + 2) * (m + 2)) / Q.ofNat (Nk k) *
                      (Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k)) ^ m) := by
    have hk2m : (Q.ofNat k) ^ (2 * m) = (Q.ofNat k * Q.ofNat k) ^ m := by
      rw [Q.pow_mul (Q.ofNat k) 2 m]
      congr 1
      change Q.ofNat k * (Q.ofNat k * 1) = Q.ofNat k * Q.ofNat k
      rw [Q.mul_one]
    have hpow_comb : (Q.ofNat (8 * (4 * m + 6))) ^ m * (Q.ofNat k) ^ (2 * m) =
                     (Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k)) ^ m := by
      rw [hk2m, ← Q.mul_pow]
    have h96 : (96 : Q) = 6 * 16 := (Q.ofNat_mul 6 16).symm
    -- Clear denominator `16 * Nk * 2^(m+1)` on both sides
    have hclear : ((C * (Q.ofNat k) ^ (2 * m)) * ((1 : Q) / (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1)))) *
                  (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1)) =
                  (B * (6 * Q.ofNat ((m + 2) * (m + 2)) / Q.ofNat (Nk k) *
                        (Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k)) ^ m)) *
                  (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1)) := by
      rw [Q.mul_assoc (C * (Q.ofNat k) ^ (2 * m)), Q.div_mul_cancel hden_pos.2.symm, Q.mul_one]
      -- Simplify LHS: C * k^(2m)
      dsimp only [C]
      rw [Q.mul_assoc _ ((Q.ofNat (8 * (4 * m + 6))) ^ m), hpow_comb, h96]
      -- Simplify RHS: cancel / Nk with * Nk
      let P := (Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k)) ^ m
      let M2 := Q.ofNat ((m + 2) * (m + 2))
      let T := (2 : Q) ^ (m + 1)
      have hr : (B * (6 * M2 / Q.ofNat (Nk k) * P)) * (16 * Q.ofNat (Nk k) * T) =
                B * (6 * 16) * M2 * T * P := by
        have hNk_cancel : (6 * M2 / Q.ofNat (Nk k) * P) * (16 * Q.ofNat (Nk k) * T) =
                          (6 * 16) * M2 * T * P := by
          calc (6 * M2 / Q.ofNat (Nk k) * P) * (16 * Q.ofNat (Nk k) * T)
              = ((6 * M2 / Q.ofNat (Nk k)) * Q.ofNat (Nk k)) * (16 * T * P) := by
                  generalize 6 * M2 / Q.ofNat (Nk k) = X; generalize Q.ofNat (Nk k) = Y
                  calc (X * P) * (16 * Y * T) = X * (P * ((16 * Y) * T)) := Q.mul_assoc X P _
                    _ = X * (((16 * Y) * T) * P) := by rw [Q.mul_comm P]
                    _ = X * ((Y * (16 * T)) * P) := by
                          rw [Q.mul_comm (16 : Q) Y, Q.mul_assoc Y 16 T]
                    _ = X * (Y * (16 * T * P)) := by rw [Q.mul_assoc Y (16 * T) P]
                    _ = (X * Y) * (16 * T * P) := (Q.mul_assoc X Y (16 * T * P)).symm
            _ = (6 * M2) * (16 * T * P) := by rw [Q.div_mul_cancel hNpos.2.symm]
            _ = (6 * 16) * M2 * T * P := by
                  calc (6 * M2) * (16 * T * P) = 6 * (M2 * ((16 * T) * P)) := Q.mul_assoc 6 M2 _
                    _ = 6 * ((M2 * (16 * T)) * P) := by rw [Q.mul_assoc M2 (16 * T) P]
                    _ = 6 * (((16 * M2) * T) * P) := by
                          rw [← Q.mul_assoc M2 16 T, Q.mul_comm M2 16]
                    _ = (6 * ((16 * M2) * T)) * P := (Q.mul_assoc 6 ((16 * M2) * T) P).symm
                    _ = ((6 * (16 * M2)) * T) * P := by rw [Q.mul_assoc 6 (16 * M2) T]
                    _ = ((6 * 16) * M2 * T) * P := by rw [Q.mul_assoc 6 16 M2]
        rw [Q.mul_assoc B, hNk_cancel, ← Q.mul_assoc B ((6 * 16) * M2 * T) P,
            ← Q.mul_assoc B ((6 * 16) * M2) T, ← Q.mul_assoc B (6 * 16) M2]
      exact hr.symm
    have eq2 := congrArg (fun t => t / (16 * Q.ofNat (Nk k) * (2 : Q) ^ (m + 1))) hclear
    simpa only [Q.mul_div_cancel hden_pos.2.symm] using eq2
  rwa [hlhs_eq, hrhs_eq] at hmul_lt

/-- **Master Theorem (Negative Resolution of the Necessity Question in Problem 1 of
    Perälä–Taskinen–Virtanen, NYJM 17a, 2011, p. 161)**:
    For the explicit symbol `a(z) = ∑_{k=1}^∞ M_k · 1_{J_k}(|z|^2) · z^{N_k} / s_k^{H_k}`:
    1. The annuli `J_k ⊂ 𝔻` are pairwise disjoint.
    2. `a ∈ L^1(𝔻)` with every partial sum `∑_{k=1}^K ‖a_k‖_{L^1} ≤ 3/2`.
    3. `T_a : A^p(𝔻) → A^p(𝔻)` is bounded (with `‖T_a‖_{A^p → H^∞} ≤ 30`) for ALL `1 ≤ p ≤ ∞`
       and compact (geometric row-sum tail `≤ 12 / 2^k` for `k ≥ 2`).
    4. Every test function `ψ_{k,m}` vanishes to order `m` on `∂J_k` (so `ψ_{k,m} ∈ C_0^m(𝔻)`)
       and satisfies the exact weighted 2D Cartesian derivative bound on `J_k`.
    5. For EVERY Sobolev order `m ∈ ℕ` and EVERY constant `B > 0`, there exists `k ≥ 1` with
       `B · ‖ψ_{k,m}; W_ν^{m,1}(𝔻)‖ < ⟨ψ_{k,m}, a⟩`, proving `a ∉ W_ν^{-m,∞}(𝔻)`. -/
theorem problem1_necessity_disproved :
    (∀ k1 k2, 1 ≤ k1 → 1 ≤ k2 → k1 ≠ k2 → ∀ s, ¬(InAnnulus k1 s ∧ InAnnulus k2 s)) ∧
    (∀ K, qSum (fun i => L1PieceBound (i + 1)) K ≤ (3 : Q) / 2) ∧
    (∀ K N, qSum (fun i => qSum (fun n => Q.ofNat (n + 1) * toeplitzEntry (i + 1) n) N) K ≤ 30) ∧
    (∀ k N, 2 ≤ k → qSum (fun n => Q.ofNat (n + 1) * toeplitzEntry k n) N ≤ (12 : Q) / (2 : Q) ^ k) ∧
    (∀ k m, 1 ≤ k → ∀ x y, (x * x + y * y = sLo k ∨ x * x + y * y = sHi k) →
      ∀ a b, a + b ≤ m → ((polyPsi k m).D a b).eval x y = QC.zero) ∧
    (∀ k m, 1 ≤ k → ∀ x y, InAnnulus k (x * x + y * y) → ∀ a b, a + b ≤ m →
      let nu := (1 : Q) - (x * x + y * y)
      let bound := (3 : Q) * (Q.ofNat (8 * (4 * m + 6)) * (Q.ofNat k * Q.ofNat k)) ^ m
      (nu ^ (a + b) * nu ^ (a + b)) * (((polyPsi k m).D a b).eval x y).normSq ≤ bound * bound) ∧
    (∀ m : Nat, ∀ B : Q, (0 : Q) < B → ∃ k : Nat, 1 ≤ k ∧ B * sobolevUpperBound k m < pairingLowerBound k m) :=
  ⟨fun _ _ hk1 hk2 hne => annuli_disjoint hk1 hk2 hne,
   symbol_L1_partial_sum_le,
   toeplitz_global_norm_le,
   fun _ N hk => Q.le_trans (toeplitz_row_sum_le (by omega) N) (toeplitz_row_tail_le hk),
   fun _ _ hk _ _ hb => polyPsi_C0m_boundary hk hb,
   fun _ _ hk _ _ hJ _ _ hab => polyPsi_weighted_deriv_bound hk hJ hab,
   not_in_weighted_sobolev⟩

end BergmanToeplitzProblem1

#print axioms BergmanToeplitzProblem1.problem1_necessity_disproved
