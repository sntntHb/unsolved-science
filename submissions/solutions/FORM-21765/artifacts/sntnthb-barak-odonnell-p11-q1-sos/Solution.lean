/-
  FORM-21765 — Boaz Barak, "Sum of Squares Upper Bounds, Lower Bounds, and Open Questions" (2014)
  Chapter 9, Problem 11 (Question 1, suggested by Ryan O'Donnell):
  Constant-degree (degree 4, independent of Delta and n) Sum-of-Squares proof that on the
  cyclic distance-Delta graph G = C_{2m}^Delta, an arc of size m = n/2 minimizes edge expansion
  among all balanced subsets of size n/2.

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace SoSCycleIsoperimetry

/-! ## Section 1: Exact Rational Field `Q` -/

private theorem int_ofNat_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) :=
  Int.natCast_mul a b

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using h3

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEquiv (a b : QRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qEquiv_refl (a : QRep) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QRep} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QRep} (hab : qEquiv a b) (hbc : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have hbpos : (b.den : Int) ≠ 0 := by
    have := b.den_pos
    omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hbpos h1

instance qSetoid : Setoid QRep where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

def Q : Type := Quotient qSetoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  Quotient.mk qSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : Q := mk n 1 (by omega)

def ofNat (n : Nat) : Q := ofInt (n : Int)

def zero : Q := ofNat 0
def one : Q := ofNat 1

instance : Zero Q := ⟨zero⟩
instance : One Q := ⟨one⟩
instance : OfNat Q n := ⟨ofNat n⟩

private def addRep (a b : QRep) : QRep :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def negRep (a : QRep) : QRep :=
  ⟨-a.num, a.den, a.den_pos⟩

private def mulRep (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private theorem addRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (addRep a₁ b₁) (addRep a₂ b₂) := by
  unfold qEquiv addRep at *
  simp only [int_ofNat_mul, Int.add_mul]
  have hL : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) + b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) + (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by
    have t1 : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
    have t2 : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
    rw [t1, t2]
  have hR : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) + b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den)
      = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) + (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by
    have t1 : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
    have t2 : b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
    rw [t1, t2]
  rw [hL, hR, ha, hb]

private theorem negRep_wd {a₁ a₂ : QRep} (ha : qEquiv a₁ a₂) :
    qEquiv (negRep a₁) (negRep a₂) := by
  unfold qEquiv negRep at *
  simp only [Int.neg_mul, ha]

private theorem mulRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (mulRep a₁ b₁) (mulRep a₂ b₂) := by
  unfold qEquiv mulRep at *
  simp only [int_ofNat_mul]
  calc a₁.num * b₁.num * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (b₁.num * ↑b₂.den) := by ac_rfl
    _ = (a₂.num * ↑a₁.den) * (b₂.num * ↑b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (↑a₁.den * ↑b₁.den) := by ac_rfl

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (addRep a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addRep_wd ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (negRep a))
    (fun _ _ ha => Quotient.sound (negRep_wd ha))

def sub (x y : Q) : Q := add x (neg y)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (mulRep a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulRep_wd ha hb))

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩

def leRep (a b : QRep) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem leRep_wd {a₁ a₂ b₁ b₂ : QRep} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    leRep a₁ b₁ = leRep a₂ b₂ := by
  apply propext
  unfold leRep qEquiv at *
  have ha1 : (0 : Int) < (a₁.den : Int) := by have := a₁.den_pos; omega
  have ha2 : (0 : Int) < (a₂.den : Int) := by have := a₂.den_pos; omega
  have hb1 : (0 : Int) < (b₁.den : Int) := by have := b₁.den_pos; omega
  have hb2 : (0 : Int) < (b₂.den : Int) := by have := b₂.den_pos; omega
  have hpos1 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) := Int.mul_pos ha2 hb2
  have hpos2 : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) := Int.mul_pos ha1 hb1
  constructor
  · intro h
    have hmul : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) ≤ b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
    have hL : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
      calc a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den)
          = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
        _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
        _ = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
    have hR : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
      calc b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
          = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
        _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
        _ = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
    rw [hL, hR] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos2
  · intro h
    have hmul : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) ≤ b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
    have hL : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) = a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) := by
      calc a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den)
          = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
        _ = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by rw [← ha]
        _ = a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) := by ac_rfl
    have hR : b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) = b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) := by
      calc b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den)
          = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
        _ = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by rw [← hb]
        _ = b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) := by ac_rfl
    rw [hL, hR] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos1

def le : Q → Q → Prop :=
  Quotient.lift₂ leRep (fun _ _ _ _ ha hb => leRep_wd ha hb)

instance : LE Q := ⟨le⟩

theorem add_comm (x y : Q) : x + y = y + x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      show qEquiv (addRep a b) (addRep b a)
      unfold qEquiv addRep
      simp only [int_ofNat_mul]
      rw [Int.add_comm, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem add_assoc (x y z : Q) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        apply Quotient.sound
        show qEquiv (addRep (addRep a b) c) (addRep a (addRep b c))
        unfold qEquiv addRep
        simp only [int_ofNat_mul, Int.add_mul]
        have t1 : a.num * ↑b.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den))
            = a.num * (↑b.den * ↑c.den) * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
        have t2 : b.num * ↑a.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den))
            = b.num * ↑c.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
        have t3 : c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den))
            = c.num * ↑b.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
        rw [t1, t2, t3, Int.add_assoc]

theorem zero_add (x : Q) : (0 : Q) + x = x := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    show qEquiv (addRep ⟨0, 1, by omega⟩ a) a
    unfold qEquiv addRep
    simp

theorem add_zero (x : Q) : x + (0 : Q) = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : Q) : x + (-x) = 0 := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    show qEquiv (addRep a (negRep a)) ⟨0, 1, by omega⟩
    unfold qEquiv addRep negRep
    simp only [Int.neg_mul, Int.add_right_neg, Int.zero_mul]

theorem neg_add_cancel (x : Q) : (-x) + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem mul_comm (x y : Q) : x * y = y * x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      show qEquiv (mulRep a b) (mulRep b a)
      unfold qEquiv mulRep
      simp only [int_ofNat_mul]
      ac_rfl

theorem mul_assoc (x y z : Q) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        apply Quotient.sound
        show qEquiv (mulRep (mulRep a b) c) (mulRep a (mulRep b c))
        unfold qEquiv mulRep
        simp only [int_ofNat_mul]
        ac_rfl

theorem one_mul (x : Q) : (1 : Q) * x = x := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    show qEquiv (mulRep ⟨1, 1, by omega⟩ a) a
    unfold qEquiv mulRep
    simp

theorem mul_one (x : Q) : x * (1 : Q) = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : Q) : (0 : Q) * x = 0 := by
  induction x using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    show qEquiv (mulRep ⟨0, 1, by omega⟩ a) ⟨0, 1, by omega⟩
    unfold qEquiv mulRep
    simp

theorem mul_zero (x : Q) : x * (0 : Q) = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : Q) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        apply Quotient.sound
        show qEquiv (mulRep a (addRep b c)) (addRep (mulRep a b) (mulRep a c))
        unfold qEquiv mulRep addRep
        simp only [int_ofNat_mul, Int.mul_add, Int.add_mul]
        have t1 : a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den))
            = a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
        have t2 : a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den))
            = a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
        rw [t1, t2]

theorem right_distrib (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem sub_eq_add_neg (x y : Q) : x - y = x + (-y) := rfl

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  have h : (-x) * y + x * y = 0 := by rw [← right_distrib, neg_add_cancel, zero_mul]
  calc (-x) * y = (-x) * y + (x * y + -(x * y)) := by rw [add_neg_cancel, add_zero]
    _ = ((-x) * y + x * y) + -(x * y) := by rw [add_assoc]
    _ = -(x * y) := by rw [h, zero_add]

theorem mul_neg (x y : Q) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (x : Q) : -(-x) = x := by
  have h : -(-x) + (-x) = 0 := neg_add_cancel (-x)
  calc -(-x) = -(-x) + ((-x) + x) := by rw [neg_add_cancel, add_zero]
    _ = (-(-x) + (-x)) + x := by rw [add_assoc]
    _ = x := by rw [h, zero_add]

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := by
  apply Quotient.sound
  show qEquiv ⟨↑(a + b), 1, by omega⟩ (addRep ⟨↑a, 1, by omega⟩ ⟨↑b, 1, by omega⟩)
  unfold qEquiv addRep
  simp

theorem ofNat_mul (a b : Nat) : ofNat (a * b) = ofNat a * ofNat b := by
  apply Quotient.sound
  show qEquiv ⟨↑(a * b), 1, by omega⟩ (mulRep ⟨↑a, 1, by omega⟩ ⟨↑b, 1, by omega⟩)
  unfold qEquiv mulRep
  simp

def invNat (d : Nat) (hd : 0 < d) : Q := mk 1 d hd

theorem ofNat_mul_invNat (d : Nat) (hd : 0 < d) : ofNat d * invNat d hd = 1 := by
  apply Quotient.sound
  show qEquiv (mulRep ⟨↑d, 1, by omega⟩ ⟨1, d, hd⟩) ⟨1, 1, by omega⟩
  unfold qEquiv mulRep
  simp

theorem invNat_mul_ofNat (d : Nat) (hd : 0 < d) : invNat d hd * ofNat d = 1 := by
  rw [mul_comm, ofNat_mul_invNat]

theorem le_refl (x : Q) : x ≤ x := by
  induction x using Quotient.ind with
  | _ a => exact Int.le_refl _

theorem le_trans {x y z : Q} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        show leRep a c
        have ha : (0 : Int) < ↑a.den := by have := a.den_pos; omega
        have hb : (0 : Int) < ↑b.den := by have := b.den_pos; omega
        have hc : (0 : Int) < ↑c.den := by have := c.den_pos; omega
        have hm1 : a.num * ↑b.den * ↑c.den ≤ b.num * ↑a.den * ↑c.den :=
          Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
        have hm2 : b.num * ↑c.den * ↑a.den ≤ c.num * ↑b.den * ↑a.den :=
          Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
        have hmid : b.num * ↑a.den * ↑c.den = b.num * ↑c.den * ↑a.den := by ac_rfl
        have hcomb : a.num * ↑b.den * ↑c.den ≤ c.num * ↑b.den * ↑a.den :=
          Int.le_trans hm1 (hmid ▸ hm2)
        have hL : a.num * ↑b.den * ↑c.den = a.num * ↑c.den * ↑b.den := by ac_rfl
        have hR : c.num * ↑b.den * ↑a.den = c.num * ↑a.den * ↑b.den := by ac_rfl
        rw [hL, hR] at hcomb
        exact Int.le_of_mul_le_mul_right hcomb hb

theorem add_le_add {x₁ x₂ y₁ y₂ : Q} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : x₁ + y₁ ≤ x₂ + y₂ := by
  induction x₁ using Quotient.ind with
  | _ a₁ =>
    induction x₂ using Quotient.ind with
    | _ a₂ =>
      induction y₁ using Quotient.ind with
      | _ b₁ =>
        induction y₂ using Quotient.ind with
        | _ b₂ =>
          show leRep (addRep a₁ b₁) (addRep a₂ b₂)
          unfold leRep addRep at *
          simp only [int_ofNat_mul, Int.add_mul]
          have hb1 : (0 : Int) ≤ ↑b₁.den := by omega
          have hb2 : (0 : Int) ≤ ↑b₂.den := by omega
          have ha1 : (0 : Int) ≤ ↑a₁.den := by omega
          have ha2 : (0 : Int) ≤ ↑a₂.den := by omega
          have h1 : a₁.num * ↑a₂.den * (↑b₁.den * ↑b₂.den) ≤ a₂.num * ↑a₁.den * (↑b₁.den * ↑b₂.den) :=
            Int.mul_le_mul_of_nonneg_right hx (Int.mul_nonneg hb1 hb2)
          have h2 : b₁.num * ↑b₂.den * (↑a₁.den * ↑a₂.den) ≤ b₂.num * ↑b₁.den * (↑a₁.den * ↑a₂.den) :=
            Int.mul_le_mul_of_nonneg_right hy (Int.mul_nonneg ha1 ha2)
          have t1L : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₁.num * ↑a₂.den * (↑b₁.den * ↑b₂.den) := by ac_rfl
          have t1R : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) = a₂.num * ↑a₁.den * (↑b₁.den * ↑b₂.den) := by ac_rfl
          have t2L : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₁.num * ↑b₂.den * (↑a₁.den * ↑a₂.den) := by ac_rfl
          have t2R : b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) = b₂.num * ↑b₁.den * (↑a₁.den * ↑a₂.den) := by ac_rfl
          rw [t1L, t1R, t2L, t2R]
          exact Int.add_le_add h1 h2

theorem nonneg_add {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have h := add_le_add hx hy
  rw [zero_add] at h
  exact h

theorem nonneg_mul {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      show leRep ⟨0, 1, by omega⟩ (mulRep a b)
      unfold leRep mulRep at *
      have ha : 0 ≤ a.num := by
        change (0 : Int) * ↑a.den ≤ a.num * (1 : Int) at hx
        omega
      have hb : 0 ≤ b.num := by
        change (0 : Int) * ↑b.den ≤ b.num * (1 : Int) at hy
        omega
      have hmul : 0 ≤ a.num * b.num := Int.mul_nonneg ha hb
      change (0 : Int) * ↑(a.den * b.den) ≤ a.num * b.num * (1 : Int)
      omega

theorem nonneg_sq (x : Q) : 0 ≤ x * x := by
  induction x using Quotient.ind with
  | _ a =>
    show leRep ⟨0, 1, by omega⟩ (mulRep a a)
    unfold leRep mulRep
    have hsq := int_mul_self_nonneg a.num
    change (0 : Int) * ↑(a.den * a.den) ≤ a.num * a.num * (1 : Int)
    omega

theorem ofNat_nonneg (n : Nat) : (0 : Q) ≤ ofNat n := by
  show leRep ⟨0, 1, by omega⟩ ⟨↑n, 1, by omega⟩
  unfold leRep
  change (0 : Int) * (1 : Int) ≤ (n : Int) * (1 : Int)
  omega

theorem invNat_nonneg (d : Nat) (hd : 0 < d) : (0 : Q) ≤ invNat d hd := by
  show leRep ⟨0, 1, by omega⟩ ⟨1, d, hd⟩
  unfold leRep
  change (0 : Int) * ↑d ≤ (1 : Int) * (1 : Int)
  omega

theorem le_of_sub_nonneg {x y : Q} (h : 0 ≤ y - x) : x ≤ y := by
  have h1 := add_le_add (le_refl x) h
  rw [add_zero, sub_eq_add_neg, add_comm y (-x), ← add_assoc, add_neg_cancel, zero_add] at h1
  exact h1

end Q

/-! ## Section 2: Commutative `Q`-Algebras and Formal Multivariate Polynomials `MPoly n` -/

class QAlg (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  smul : Q → R → R
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_neg_cancel : ∀ a : R, add a (neg a) = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  smul_zero : ∀ c : Q, smul c zero = zero
  zero_smul : ∀ a : R, smul 0 a = zero
  one_smul : ∀ a : R, smul 1 a = a
  smul_add : ∀ c : Q, ∀ a b : R, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c₁ c₂ : Q, ∀ a : R, smul (c₁ + c₂) a = add (smul c₁ a) (smul c₂ a)
  mul_smul : ∀ c₁ c₂ : Q, ∀ a : R, smul (c₁ * c₂) a = smul c₁ (smul c₂ a)
  smul_mul_assoc : ∀ c : Q, ∀ a b : R, smul c (mul a b) = mul (smul c a) b

namespace QAlg

variable {R : Type} [QAlg R]

def sub (a b : R) : R := add a (neg b)

theorem add_zero (a : R) : add a zero = a := by rw [add_comm, zero_add]
theorem neg_add_cancel (a : R) : add (neg a) a = zero := by rw [add_comm, add_neg_cancel]
theorem mul_one (a : R) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = mul a zero := by
    rw [← left_distrib, zero_add]
  calc mul a zero = add (mul a zero) zero := (add_zero _).symm
    _ = add (mul a zero) (add (mul a zero) (neg (mul a zero))) := by rw [add_neg_cancel]
    _ = add (add (mul a zero) (mul a zero)) (neg (mul a zero)) := (add_assoc _ _ _).symm
    _ = add (mul a zero) (neg (mul a zero)) := by rw [h]
    _ = zero := add_neg_cancel _

theorem zero_mul (a : R) : mul zero a = zero := by rw [mul_comm, mul_zero]

theorem neg_unique {a b : R} (h : add a b = zero) : b = neg a := by
  calc b = add zero b := (zero_add b).symm
    _ = add (add (neg a) a) b := by rw [neg_add_cancel]
    _ = add (neg a) (add a b) := add_assoc _ _ _
    _ = add (neg a) zero := by rw [h]
    _ = neg a := add_zero _

theorem neg_zero : neg (zero : R) = zero :=
  (neg_unique (zero_add zero)).symm

theorem neg_neg (a : R) : neg (neg a) = a :=
  (neg_unique (neg_add_cancel a)).symm

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply (neg_unique ?_).symm
  calc add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := add_assoc _ _ _
    _ = add a (add (add b (neg b)) (neg a)) := by
        rw [add_comm (neg a) (neg b), ← add_assoc b (neg b) (neg a)]
    _ = add a (add zero (neg a)) := by rw [add_neg_cancel]
    _ = add a (neg a) := by rw [zero_add]
    _ = zero := add_neg_cancel _

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) :=
  neg_unique (by rw [← left_distrib, add_neg_cancel, mul_zero])

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_smul (c : Q) (a : R) : smul (-c) a = neg (smul c a) :=
  neg_unique (by rw [← add_smul, Q.add_neg_cancel, zero_smul])

theorem smul_neg (c : Q) (a : R) : smul c (neg a) = neg (smul c a) :=
  neg_unique (by rw [← smul_add, add_neg_cancel, smul_zero])

theorem mul_smul_comm (c : Q) (a b : R) : smul c (mul a b) = mul a (smul c b) := by
  rw [mul_comm a b, smul_mul_assoc, mul_comm]

theorem sub_self (a : R) : sub a a = zero := add_neg_cancel a

theorem smul_sub (c : Q) (a b : R) : smul c (sub a b) = sub (smul c a) (smul c b) := by
  unfold sub
  rw [smul_add, smul_neg]

def sumRange : Nat → (Nat → R) → R
  | 0, _ => zero
  | n + 1, f => add (sumRange n f) (f n)

theorem sumRange_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => (zero : R)) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih, zero_add]

theorem sumRange_add (n : Nat) (f g : Nat → R) :
    sumRange n (fun i => add (f i) (g i)) = add (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => simp only [sumRange, zero_add]
  | succ n ih =>
    simp only [sumRange, ih]
    calc add (add (sumRange n f) (sumRange n g)) (add (f n) (g n))
        = add (sumRange n f) (add (sumRange n g) (add (f n) (g n))) := add_assoc _ _ _
      _ = add (sumRange n f) (add (f n) (add (sumRange n g) (g n))) := by
          rw [← add_assoc (sumRange n g), add_comm (sumRange n g) (f n), add_assoc]
      _ = add (add (sumRange n f) (f n)) (add (sumRange n g) (g n)) := (add_assoc _ _ _).symm

theorem sumRange_smul (n : Nat) (c : Q) (f : Nat → R) :
    sumRange n (fun i => smul c (f i)) = smul c (sumRange n f) := by
  induction n with
  | zero => simp only [sumRange, smul_zero]
  | succ n ih => simp only [sumRange, ih, smul_add]

theorem sumRange_mul_left (n : Nat) (a : R) (f : Nat → R) :
    sumRange n (fun i => mul a (f i)) = mul a (sumRange n f) := by
  induction n with
  | zero => simp only [sumRange, mul_zero]
  | succ n ih => simp only [sumRange, ih, left_distrib]

theorem sumRange_mul_right (n : Nat) (f : Nat → R) (a : R) :
    sumRange n (fun i => mul (f i) a) = mul (sumRange n f) a := by
  induction n with
  | zero => simp only [sumRange, zero_mul]
  | succ n ih => simp only [sumRange, ih, right_distrib]

theorem sumRange_succ_shift (n : Nat) (f : Nat → R) :
    sumRange (n + 1) f = add (f 0) (sumRange n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp only [sumRange, zero_add, add_zero]
  | succ n ih =>
    change add (sumRange (n + 1) f) (f (n + 1)) = add (f 0) (add (sumRange n (fun i => f (i + 1))) (f (n + 1)))
    rw [ih, add_assoc]

theorem sumRange_rev (n : Nat) (f : Nat → R) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ_shift]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    have h1 : sumRange n (fun i => f (n - (i + 1))) = sumRange n (fun i => f (n - 1 - i)) := by
      apply sumRange_congr
      intro i hi
      congr 1
      omega
    rw [h1, ih f, add_comm]
    rfl

theorem sumRange_triangle_swap (k : Nat) (F : Nat → Nat → R) :
    sumRange (k + 1) (fun j => sumRange (j + 1) (fun i => F i (j - i)))
    = sumRange (k + 1) (fun i => sumRange (k + 1 - i) (fun t => F i t)) := by
  induction k with
  | zero =>
    simp only [sumRange, zero_add, Nat.sub_zero]
  | succ k ih =>
    have hLHS : sumRange (k + 2) (fun j => sumRange (j + 1) (fun i => F i (j - i)))
        = add (sumRange (k + 1) (fun j => sumRange (j + 1) (fun i => F i (j - i))))
              (sumRange (k + 2) (fun i => F i (k + 1 - i))) := rfl
    rw [hLHS, ih]
    have hSplit : sumRange (k + 2) (fun i => F i (k + 1 - i))
        = add (sumRange (k + 1) (fun i => F i (k + 1 - i))) (F (k + 1) 0) := by
      change add (sumRange (k + 1) (fun i => F i (k + 1 - i))) (F (k + 1) (k + 1 - (k + 1))) = _
      rw [Nat.sub_self]
    rw [hSplit, ← add_assoc, ← sumRange_add]
    have hInner : sumRange (k + 1) (fun i => add (sumRange (k + 1 - i) (fun t => F i t)) (F i (k + 1 - i)))
        = sumRange (k + 1) (fun i => sumRange (k + 2 - i) (fun t => F i t)) := by
      apply sumRange_congr
      intro i hi
      have heq : k + 2 - i = (k + 1 - i) + 1 := by omega
      rw [heq]
      rfl
    rw [hInner]
    have hLast : F (k + 1) 0 = sumRange (k + 2 - (k + 1)) (fun t => F (k + 1) t) := by
      have heq : k + 2 - (k + 1) = 1 := by omega
      rw [heq]
      simp only [sumRange, zero_add]
    rw [hLast]
    rfl

theorem sumRange_split (a b : Nat) (f : Nat → R) :
    sumRange (a + b) f = add (sumRange a f) (sumRange b (fun i => f (a + i))) := by
  induction b with
  | zero => simp only [Nat.add_zero, sumRange, add_zero]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h]
    simp only [sumRange, ih, add_assoc]

theorem sumRange_split_eq {n a b : Nat} (h : n = a + b) (f : Nat → R) :
    sumRange n f = add (sumRange a f) (sumRange b (fun i => f (a + i))) := by
  subst h
  exact sumRange_split a b f

theorem sumRange_const (n : Nat) (a : R) :
    sumRange n (fun _ => a) = smul (Q.ofNat n) a := by
  induction n with
  | zero => simp only [sumRange]; exact (zero_smul a).symm
  | succ n ih =>
    simp only [sumRange, ih]
    rw [Q.ofNat_add, add_smul]
    congr 1
    exact (one_smul a).symm

end QAlg

instance : QAlg Q where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  smul := (· * ·)
  add_comm := Q.add_comm
  add_assoc := Q.add_assoc
  zero_add := Q.zero_add
  add_neg_cancel := Q.add_neg_cancel
  mul_comm := Q.mul_comm
  mul_assoc := Q.mul_assoc
  one_mul := Q.one_mul
  left_distrib := Q.left_distrib
  smul_zero := Q.mul_zero
  zero_smul := Q.zero_mul
  one_smul := Q.one_mul
  smul_add := Q.left_distrib
  add_smul := Q.right_distrib
  mul_smul := Q.mul_assoc
  smul_mul_assoc := fun c a b => (Q.mul_assoc c a b).symm

/-- Univariate formal power series / polynomials over `R`, indexed by degree. -/
def UPoly (R : Type) : Type := Nat → R

namespace UPoly

variable {R : Type} [QAlg R]

def zero : UPoly R := fun _ => QAlg.zero
def one : UPoly R := fun k => if k = 0 then QAlg.one else QAlg.zero
def add (p q : UPoly R) : UPoly R := fun k => QAlg.add (p k) (q k)
def neg (p : UPoly R) : UPoly R := fun k => QAlg.neg (p k)
def smul (c : Q) (p : UPoly R) : UPoly R := fun k => QAlg.smul c (p k)
def mul (p q : UPoly R) : UPoly R :=
  fun k => QAlg.sumRange (k + 1) (fun i => QAlg.mul (p i) (q (k - i)))

theorem mul_comm (p q : UPoly R) : mul p q = mul q p := by
  funext k
  unfold mul
  rw [← QAlg.sumRange_rev (k + 1) (fun i => QAlg.mul (p i) (q (k - i)))]
  apply QAlg.sumRange_congr
  intro i hi
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, QAlg.mul_comm]

theorem mul_assoc (p q r : UPoly R) : mul (mul p q) r = mul p (mul q r) := by
  funext k
  unfold mul
  have hL : QAlg.sumRange (k + 1) (fun j => QAlg.mul (QAlg.sumRange (j + 1) (fun i => QAlg.mul (p i) (q (j - i)))) (r (k - j)))
      = QAlg.sumRange (k + 1) (fun j => QAlg.sumRange (j + 1) (fun i => QAlg.mul (QAlg.mul (p i) (q (j - i))) (r (k - j)))) := by
    apply QAlg.sumRange_congr
    intro j _
    exact (QAlg.sumRange_mul_right (j + 1) _ _).symm
  rw [hL]
  have hSwap := QAlg.sumRange_triangle_swap k (fun i t => QAlg.mul (p i) (QAlg.mul (q t) (r (k - i - t))))
  have hMatchL : QAlg.sumRange (k + 1) (fun j => QAlg.sumRange (j + 1) (fun i => QAlg.mul (QAlg.mul (p i) (q (j - i))) (r (k - j))))
      = QAlg.sumRange (k + 1) (fun j => QAlg.sumRange (j + 1) (fun i => QAlg.mul (p i) (QAlg.mul (q (j - i)) (r (k - i - (j - i)))))) := by
    apply QAlg.sumRange_congr
    intro j hj
    apply QAlg.sumRange_congr
    intro i hi
    have heq : k - i - (j - i) = k - j := by omega
    rw [heq, QAlg.mul_assoc]
  rw [hMatchL, hSwap]
  apply QAlg.sumRange_congr
  intro i hi
  have h1 : k + 1 - i = (k - i) + 1 := by omega
  rw [h1, QAlg.sumRange_mul_left]

theorem one_mul (p : UPoly R) : mul one p = p := by
  funext k
  unfold mul one
  rw [QAlg.sumRange_succ_shift]
  simp only [ite_true, QAlg.one_mul, Nat.sub_zero]
  have hz : QAlg.sumRange k (fun i => QAlg.mul (if i + 1 = 0 then (QAlg.one : R) else QAlg.zero) (p (k - (i + 1)))) = QAlg.zero :=
    Eq.trans
      (QAlg.sumRange_congr fun i _ => by simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, QAlg.zero_mul])
      (QAlg.sumRange_zero_fn k)
  rw [hz, QAlg.add_zero]

theorem left_distrib (p q r : UPoly R) : mul p (add q r) = add (mul p q) (mul p r) := by
  funext k
  unfold mul add
  rw [← QAlg.sumRange_add]
  apply QAlg.sumRange_congr
  intro i _
  exact QAlg.left_distrib _ _ _

theorem smul_mul_assoc (c : Q) (p q : UPoly R) : smul c (mul p q) = mul (smul c p) q := by
  funext k
  unfold smul mul
  rw [← QAlg.sumRange_smul]
  apply QAlg.sumRange_congr
  intro i _
  exact QAlg.smul_mul_assoc _ _ _

instance : QAlg (UPoly R) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  smul := smul
  add_comm := fun p q => by funext k; exact QAlg.add_comm (p k) (q k)
  add_assoc := fun p q r => by funext k; exact QAlg.add_assoc (p k) (q k) (r k)
  zero_add := fun p => by funext k; exact QAlg.zero_add (p k)
  add_neg_cancel := fun p => by funext k; exact QAlg.add_neg_cancel (p k)
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  left_distrib := left_distrib
  smul_zero := fun c => by funext k; exact QAlg.smul_zero c
  zero_smul := fun p => by funext k; exact QAlg.zero_smul (p k)
  one_smul := fun p => by funext k; exact QAlg.one_smul (p k)
  smul_add := fun c p q => by funext k; exact QAlg.smul_add c (p k) (q k)
  add_smul := fun c₁ c₂ p => by funext k; exact QAlg.add_smul c₁ c₂ (p k)
  mul_smul := fun c₁ c₂ p => by funext k; exact QAlg.mul_smul c₁ c₂ (p k)
  smul_mul_assoc := smul_mul_assoc

end UPoly

/-- Formal multivariate polynomial ring `Q[x_0, ..., x_{n-1}]` via iterated univariate polynomials. -/
def MPoly : Nat → Type
  | 0 => Q
  | n + 1 => UPoly (MPoly n)

instance instQAlgMPoly : (n : Nat) → QAlg (MPoly n)
  | 0 => inferInstanceAs (QAlg Q)
  | n + 1 => @UPoly.instQAlg (MPoly n) (instQAlgMPoly n)

namespace MPoly

def const : {n : Nat} → Q → MPoly n
  | 0, c => c
  | _ + 1, c => fun k => if k = 0 then const c else QAlg.zero

def var : {n : Nat} → Fin n → MPoly n
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => fun k => if k = 1 then QAlg.one else QAlg.zero
  | n + 1, ⟨j + 1, hj⟩ => fun k => if k = 0 then var (n := n) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ else QAlg.zero

/-- `HasDegLe d p` asserts that every nonzero monomial in `p` has total degree at most `d`. -/
def HasDegLe : {n : Nat} → Nat → MPoly n → Prop
  | 0, _, _ => True
  | _ + 1, d, p => ∀ k, (d < k → p k = QAlg.zero) ∧ (k ≤ d → HasDegLe (d - k) (p k))

theorem hasDegLe_zero {n : Nat} (d : Nat) : HasDegLe (n := n) d QAlg.zero := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    intro k
    exact ⟨fun _ => rfl, fun _ => ih (d - k)⟩

theorem hasDegLe_const {n : Nat} (d : Nat) (c : Q) : HasDegLe (n := n) d (const c) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    intro k
    constructor
    · intro hk
      have hne : k ≠ 0 := by omega
      simp [const, hne]
    · intro _
      by_cases h0 : k = 0
      · subst h0; simp [const]; exact ih d
      · simp [const, h0]; exact hasDegLe_zero (d - k)

theorem hasDegLe_one {n : Nat} (d : Nat) : HasDegLe (n := n) d QAlg.one := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    intro k
    constructor
    · intro hk
      have hne : k ≠ 0 := by omega
      show (if k = 0 then (QAlg.one : MPoly n) else QAlg.zero) = QAlg.zero
      simp [hne]
    · intro _
      show HasDegLe (d - k) (if k = 0 then (QAlg.one : MPoly n) else QAlg.zero)
      by_cases h0 : k = 0
      · subst h0; simp; exact ih d
      · simp [h0]; exact hasDegLe_zero (d - k)

theorem hasDegLe_var {n : Nat} (i : Fin n) : HasDegLe (n := n) 1 (var i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i with
    | mk v hv =>
      cases v with
      | zero =>
        intro k
        constructor
        · intro hk
          have hne : k ≠ 1 := by omega
          simp [var, hne]
        · intro _
          by_cases h1 : k = 1
          · subst h1; simp [var]; exact hasDegLe_one 0
          · simp [var, h1]; exact hasDegLe_zero (1 - k)
      | succ j =>
        intro k
        constructor
        · intro hk
          have hne : k ≠ 0 := by omega
          simp [var, hne]
        · intro _
          by_cases h0 : k = 0
          · subst h0; simp [var]; exact ih ⟨j, Nat.lt_of_succ_lt_succ hv⟩
          · simp [var, h0]; exact hasDegLe_zero (1 - k)

theorem hasDegLe_mono {n : Nat} {d₁ d₂ : Nat} (h : d₁ ≤ d₂) {p : MPoly n}
    (hp : HasDegLe d₁ p) : HasDegLe d₂ p := by
  induction n generalizing d₁ d₂ with
  | zero => trivial
  | succ n ih =>
    intro k
    have ⟨hgt, hle⟩ := hp k
    constructor
    · intro hk
      exact hgt (by omega)
    · intro hk
      by_cases hk1 : k ≤ d₁
      · exact ih (by omega) (hle hk1)
      · rw [hgt (by omega)]
        exact hasDegLe_zero (d₂ - k)

theorem hasDegLe_add {n : Nat} {d : Nat} {p q : MPoly n}
    (hp : HasDegLe d p) (hq : HasDegLe d q) : HasDegLe d (QAlg.add p q) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    intro k
    have ⟨hp1, hp2⟩ := hp k
    have ⟨hq1, hq2⟩ := hq k
    constructor
    · intro hk
      show QAlg.add (p k) (q k) = QAlg.zero
      rw [hp1 hk, hq1 hk, QAlg.zero_add]
    · intro hk
      exact ih (hp2 hk) (hq2 hk)

theorem hasDegLe_neg {n : Nat} {d : Nat} {p : MPoly n}
    (hp : HasDegLe d p) : HasDegLe d (QAlg.neg p) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    intro k
    have ⟨hp1, hp2⟩ := hp k
    constructor
    · intro hk
      show QAlg.neg (p k) = QAlg.zero
      rw [hp1 hk, QAlg.neg_zero]
    · intro hk
      exact ih (hp2 hk)

theorem hasDegLe_sub {n : Nat} {d : Nat} {p q : MPoly n}
    (hp : HasDegLe d p) (hq : HasDegLe d q) : HasDegLe d (QAlg.sub p q) :=
  hasDegLe_add hp (hasDegLe_neg hq)

theorem hasDegLe_smul {n : Nat} {d : Nat} (c : Q) {p : MPoly n}
    (hp : HasDegLe d p) : HasDegLe d (QAlg.smul c p) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    intro k
    have ⟨hp1, hp2⟩ := hp k
    constructor
    · intro hk
      show QAlg.smul c (p k) = QAlg.zero
      rw [hp1 hk, QAlg.smul_zero]
    · intro hk
      exact ih (hp2 hk)

theorem hasDegLe_sumRange {n : Nat} {d : Nat} (m : Nat) (f : Nat → MPoly n)
    (hf : ∀ i, i < m → HasDegLe d (f i)) : HasDegLe d (QAlg.sumRange m f) := by
  induction m with
  | zero => exact hasDegLe_zero d
  | succ m ih =>
    exact hasDegLe_add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf m (Nat.lt_succ_self m))

theorem hasDegLe_mul {n : Nat} {d₁ d₂ : Nat} {p q : MPoly n}
    (hp : HasDegLe d₁ p) (hq : HasDegLe d₂ q) : HasDegLe (d₁ + d₂) (QAlg.mul p q) := by
  induction n generalizing d₁ d₂ with
  | zero => trivial
  | succ n ih =>
    intro k
    constructor
    · intro hk
      show QAlg.sumRange (k + 1) (fun i => QAlg.mul (p i) (q (k - i))) = QAlg.zero
      refine Eq.trans ?_ (QAlg.sumRange_zero_fn (k + 1))
      apply QAlg.sumRange_congr
      intro i hi
      by_cases hi1 : d₁ < i
      · rw [(hp i).1 hi1, QAlg.zero_mul]
      · have hi2 : d₂ < k - i := by omega
        rw [(hq (k - i)).1 hi2, QAlg.mul_zero]
    · intro hk
      show HasDegLe (d₁ + d₂ - k) (QAlg.sumRange (k + 1) (fun i => QAlg.mul (p i) (q (k - i))))
      apply hasDegLe_sumRange
      intro i hi
      by_cases hi1 : i ≤ d₁
      · by_cases hi2 : k - i ≤ d₂
        · have hmul := ih ((hp i).2 hi1) ((hq (k - i)).2 hi2)
          have hdeg : (d₁ - i) + (d₂ - (k - i)) = d₁ + d₂ - k := by omega
          rw [hdeg] at hmul
          exact hmul
        · rw [(hq (k - i)).1 (by omega), QAlg.mul_zero]
          exact hasDegLe_zero _
      · rw [(hp i).1 (by omega), QAlg.zero_mul]
        exact hasDegLe_zero _

/-- Power `x^k` in `Q`. -/
def qPow (x : Q) : Nat → Q
  | 0 => 1
  | k + 1 => x * qPow x k

theorem qPow_add (x : Q) (a b : Nat) : qPow x (a + b) = qPow x a * qPow x b := by
  induction a with
  | zero => simp [qPow, Q.one_mul]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h, qPow, qPow, ih, Q.mul_assoc]

/-- Exact evaluation of a polynomial of degree `≤ d` at `x : Fin n → Q`. -/
def evalDeg : {n : Nat} → Nat → (Fin n → Q) → MPoly n → Q
  | 0, _, _, c => c
  | _ + 1, d, x, p =>
    QAlg.sumRange (d + 1) (fun k => qPow (x ⟨0, Nat.zero_lt_succ _⟩) k * evalDeg (d - k) (fun j => x j.succ) (p k))

theorem evalDeg_zero {n : Nat} (d : Nat) (x : Fin n → Q) :
    evalDeg d x (QAlg.zero : MPoly n) = 0 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    unfold evalDeg
    refine Eq.trans ?_ (QAlg.sumRange_zero_fn (d + 1))
    apply QAlg.sumRange_congr
    intro k _
    change qPow (x ⟨0, Nat.zero_lt_succ _⟩) k * evalDeg (d - k) (fun j => x j.succ) (QAlg.zero : MPoly n) = 0
    rw [ih (d - k), Q.mul_zero]

theorem evalDeg_const {n : Nat} (d : Nat) (x : Fin n → Q) (c : Q) :
    evalDeg d x (const c) = c := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    unfold evalDeg
    rw [QAlg.sumRange_succ_shift]
    have h0 : qPow (x ⟨0, Nat.zero_lt_succ _⟩) 0 * evalDeg (d - 0) (fun j => x j.succ) (const (n := n + 1) c 0) = c := by
      rw [show qPow (x ⟨0, Nat.zero_lt_succ _⟩) 0 = 1 from rfl, Q.one_mul, Nat.sub_zero]
      exact ih d (fun j => x j.succ)
    have hz : QAlg.sumRange d (fun i => qPow (x ⟨0, Nat.zero_lt_succ _⟩) (i + 1) *
        evalDeg (d - (i + 1)) (fun j => x j.succ) (const (n := n + 1) c (i + 1))) = 0 := by
      refine Eq.trans ?_ (QAlg.sumRange_zero_fn d)
      apply QAlg.sumRange_congr
      intro i _
      have hc : const (n := n + 1) c (i + 1) = QAlg.zero := by simp [const]
      rw [hc, evalDeg_zero, Q.mul_zero]
      rfl
    rw [h0, hz]
    exact Q.add_zero c

theorem evalDeg_one {n : Nat} (d : Nat) (x : Fin n → Q) :
    evalDeg d x (QAlg.one : MPoly n) = 1 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    unfold evalDeg
    rw [QAlg.sumRange_succ_shift]
    have h0 : qPow (x ⟨0, Nat.zero_lt_succ _⟩) 0 * evalDeg (d - 0) (fun j => x j.succ) ((QAlg.one : MPoly (n + 1)) 0) = 1 := by
      rw [show qPow (x ⟨0, Nat.zero_lt_succ _⟩) 0 = 1 from rfl, Q.one_mul, Nat.sub_zero]
      exact ih d (fun j => x j.succ)
    have hz : QAlg.sumRange d (fun i => qPow (x ⟨0, Nat.zero_lt_succ _⟩) (i + 1) *
        evalDeg (d - (i + 1)) (fun j => x j.succ) ((QAlg.one : MPoly (n + 1)) (i + 1))) = 0 := by
      refine Eq.trans ?_ (QAlg.sumRange_zero_fn d)
      apply QAlg.sumRange_congr
      intro i _
      have hi : (QAlg.one : MPoly (n + 1)) (i + 1) = QAlg.zero := by
        show (if i + 1 = 0 then (QAlg.one : MPoly n) else QAlg.zero) = QAlg.zero
        simp
      rw [hi, evalDeg_zero, Q.mul_zero]
      rfl
    rw [h0, hz]
    exact Q.add_zero 1

theorem evalDeg_var {n : Nat} {d : Nat} (hd : 1 ≤ d) (x : Fin n → Q) (i : Fin n) :
    evalDeg d x (var i) = x i := by
  induction n generalizing d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i with
    | mk v hv =>
      cases v with
      | zero =>
        unfold evalDeg
        rw [QAlg.sumRange_succ_shift]
        have h0 : qPow (x ⟨0, Nat.zero_lt_succ _⟩) 0 * evalDeg (d - 0) (fun j => x j.succ) (var (n := n + 1) ⟨0, hv⟩ 0) = 0 := by
          have hv0 : var (n := n + 1) ⟨0, hv⟩ 0 = QAlg.zero := by simp [var]
          rw [hv0, evalDeg_zero, Q.mul_zero]
        rw [h0]
        change (0 : Q) + _ = _
        rw [Q.zero_add]
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [QAlg.sumRange_succ_shift]
        have h1 : qPow (x ⟨0, Nat.zero_lt_succ _⟩) (0 + 1) * evalDeg (d' + 1 - (0 + 1)) (fun j => x j.succ) (var (n := n + 1) ⟨0, hv⟩ (0 + 1))
            = x ⟨0, hv⟩ := by
          have hv1 : var (n := n + 1) ⟨0, hv⟩ 1 = QAlg.one := by simp [var]
          rw [hv1, evalDeg_one, qPow, qPow, Q.mul_one, Q.mul_one]
        have hz : QAlg.sumRange d' (fun j => qPow (x ⟨0, Nat.zero_lt_succ _⟩) (j + 1 + 1) *
            evalDeg (d' + 1 - (j + 1 + 1)) (fun r => x r.succ) (var (n := n + 1) ⟨0, hv⟩ (j + 1 + 1))) = 0 := by
          refine Eq.trans ?_ (QAlg.sumRange_zero_fn d')
          apply QAlg.sumRange_congr
          intro j _
          have hne : j + 1 + 1 ≠ 1 := by omega
          have hval : var (n := n + 1) ⟨0, hv⟩ (j + 1 + 1) = QAlg.zero := by simp [var]
          rw [hval, evalDeg_zero, Q.mul_zero]
          rfl
        rw [h1, hz]
        exact Q.add_zero _
      | succ j =>
        unfold evalDeg
        rw [QAlg.sumRange_succ_shift]
        have h0 : qPow (x ⟨0, Nat.zero_lt_succ _⟩) 0 * evalDeg (d - 0) (fun r => x r.succ) (var (n := n + 1) ⟨j + 1, hv⟩ 0)
            = x ⟨j + 1, hv⟩ := by
          have hv0 : var (n := n + 1) ⟨j + 1, hv⟩ 0 = var (n := n) ⟨j, Nat.lt_of_succ_lt_succ hv⟩ := by simp [var]
          rw [hv0, show qPow (x ⟨0, Nat.zero_lt_succ _⟩) 0 = 1 from rfl, Q.one_mul, Nat.sub_zero, ih hd]
          rfl
        have hz : QAlg.sumRange d (fun k => qPow (x ⟨0, Nat.zero_lt_succ _⟩) (k + 1) *
            evalDeg (d - (k + 1)) (fun r => x r.succ) (var (n := n + 1) ⟨j + 1, hv⟩ (k + 1))) = 0 := by
          refine Eq.trans ?_ (QAlg.sumRange_zero_fn d)
          apply QAlg.sumRange_congr
          intro k _
          have hval : var (n := n + 1) ⟨j + 1, hv⟩ (k + 1) = QAlg.zero := by simp [var]
          rw [hval, evalDeg_zero, Q.mul_zero]
          rfl
        rw [h0, hz]
        exact Q.add_zero _

theorem evalDeg_add {n : Nat} (d : Nat) (x : Fin n → Q) (p q : MPoly n) :
    evalDeg d x (QAlg.add p q) = evalDeg d x p + evalDeg d x q := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    unfold evalDeg
    change _ = QAlg.add (QAlg.sumRange (d + 1) _) (QAlg.sumRange (d + 1) _)
    rw [← QAlg.sumRange_add]
    apply QAlg.sumRange_congr
    intro k _
    show qPow (x ⟨0, Nat.zero_lt_succ _⟩) k * evalDeg (d - k) (fun j => x j.succ) (QAlg.add (p k) (q k)) = _
    rw [ih (d - k), Q.left_distrib]
    rfl

theorem evalDeg_neg {n : Nat} (d : Nat) (x : Fin n → Q) (p : MPoly n) :
    evalDeg d x (QAlg.neg p) = -(evalDeg d x p) := by
  have h : evalDeg d x p + evalDeg d x (QAlg.neg p) = 0 := by
    rw [← evalDeg_add, QAlg.add_neg_cancel, evalDeg_zero]
  calc evalDeg d x (QAlg.neg p)
      = 0 + evalDeg d x (QAlg.neg p) := (Q.zero_add _).symm
    _ = (-(evalDeg d x p) + evalDeg d x p) + evalDeg d x (QAlg.neg p) := by rw [Q.neg_add_cancel]
    _ = -(evalDeg d x p) + (evalDeg d x p + evalDeg d x (QAlg.neg p)) := Q.add_assoc _ _ _
    _ = -(evalDeg d x p) + 0 := by rw [h]
    _ = -(evalDeg d x p) := Q.add_zero _

theorem evalDeg_sub {n : Nat} (d : Nat) (x : Fin n → Q) (p q : MPoly n) :
    evalDeg d x (QAlg.sub p q) = evalDeg d x p - evalDeg d x q := by
  unfold QAlg.sub
  rw [evalDeg_add, evalDeg_neg, Q.sub_eq_add_neg]

theorem evalDeg_smul {n : Nat} (d : Nat) (x : Fin n → Q) (c : Q) (p : MPoly n) :
    evalDeg d x (QAlg.smul c p) = c * evalDeg d x p := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    unfold evalDeg
    change QAlg.sumRange (d + 1) (fun k => qPow (x ⟨0, Nat.zero_lt_succ _⟩) k *
        evalDeg (d - k) (fun j => x j.succ) (QAlg.smul c (p k))) =
      QAlg.mul c (QAlg.sumRange (d + 1) (fun k => qPow (x ⟨0, Nat.zero_lt_succ _⟩) k *
        evalDeg (d - k) (fun j => x j.succ) (p k)))
    rw [← QAlg.sumRange_mul_left]
    apply QAlg.sumRange_congr
    intro k _
    rw [ih (d - k)]
    show qPow (x ⟨0, Nat.zero_lt_succ _⟩) k * (c * evalDeg (d - k) (fun j => x j.succ) (p k))
       = c * (qPow (x ⟨0, Nat.zero_lt_succ _⟩) k * evalDeg (d - k) (fun j => x j.succ) (p k))
    rw [← Q.mul_assoc, Q.mul_comm (qPow _ k) c, Q.mul_assoc]

theorem evalDeg_mono {n : Nat} {d₁ d₂ : Nat} (h : d₁ ≤ d₂) (x : Fin n → Q) {p : MPoly n}
    (hp : HasDegLe d₁ p) : evalDeg d₂ x p = evalDeg d₁ x p := by
  induction n generalizing d₁ d₂ with
  | zero => rfl
  | succ n ih =>
    unfold evalDeg
    have hsplit : d₂ + 1 = (d₁ + 1) + (d₂ - d₁) := by omega
    rw [hsplit, QAlg.sumRange_split]
    have h1 : QAlg.sumRange (d₁ + 1) (fun k => qPow (x ⟨0, Nat.zero_lt_succ _⟩) k *
        evalDeg (d₂ - k) (fun j => x j.succ) (p k))
        = QAlg.sumRange (d₁ + 1) (fun k => qPow (x ⟨0, Nat.zero_lt_succ _⟩) k *
        evalDeg (d₁ - k) (fun j => x j.succ) (p k)) := by
      apply QAlg.sumRange_congr
      intro k hk
      congr 1
      exact ih (by omega) (fun j => x j.succ) ((hp k).2 (by omega))
    have h2 : QAlg.sumRange (d₂ - d₁) (fun i => qPow (x ⟨0, Nat.zero_lt_succ _⟩) (d₁ + 1 + i) *
        evalDeg (d₂ - (d₁ + 1 + i)) (fun j => x j.succ) (p (d₁ + 1 + i))) = 0 := by
      refine Eq.trans ?_ (QAlg.sumRange_zero_fn (d₂ - d₁))
      apply QAlg.sumRange_congr
      intro i _
      rw [(hp (d₁ + 1 + i)).1 (by omega), evalDeg_zero, Q.mul_zero]
      rfl
    rw [h1, h2]
    exact Q.add_zero _

theorem evalDeg_mul {n : Nat} {d₁ d₂ : Nat} (x : Fin n → Q) {p q : MPoly n}
    (hp : HasDegLe d₁ p) (hq : HasDegLe d₂ q) :
    evalDeg (d₁ + d₂) x (QAlg.mul p q) = evalDeg d₁ x p * evalDeg d₂ x q := by
  induction n generalizing d₁ d₂ with
  | zero => rfl
  | succ n ih =>
    unfold evalDeg
    let x0 := x ⟨0, Nat.zero_lt_succ _⟩
    let xs : Fin n → Q := fun j => x j.succ
    have hLHS : QAlg.sumRange (d₁ + d₂ + 1) (fun k =>
        qPow x0 k * evalDeg (d₁ + d₂ - k) xs (QAlg.sumRange (k + 1) (fun i => QAlg.mul (p i) (q (k - i)))))
      = QAlg.sumRange (d₁ + d₂ + 1) (fun k =>
        QAlg.sumRange (k + 1) (fun i =>
          qPow x0 i * evalDeg (d₁ - i) xs (p i) * (qPow x0 (k - i) * evalDeg (d₂ - (k - i)) xs (q (k - i))))) := by
      apply QAlg.sumRange_congr
      intro k hk
      have hevalSum : ∀ m (f : Nat → MPoly n), evalDeg (d₁ + d₂ - k) xs (QAlg.sumRange m f)
          = QAlg.sumRange m (fun i => evalDeg (d₁ + d₂ - k) xs (f i)) := by
        intro m f
        induction m with
        | zero => exact evalDeg_zero _ _
        | succ m ihm =>
          change evalDeg (d₁ + d₂ - k) xs (QAlg.add (QAlg.sumRange m f) (f m)) = _
          rw [evalDeg_add, ihm]
          rfl
      rw [hevalSum]
      change QAlg.mul (qPow x0 k) (QAlg.sumRange (k + 1) _) = _
      rw [← QAlg.sumRange_mul_left]
      apply QAlg.sumRange_congr
      intro i hi
      by_cases hi1 : i ≤ d₁
      · by_cases hi2 : k - i ≤ d₂
        · have hdeg : (d₁ - i) + (d₂ - (k - i)) = d₁ + d₂ - k := by omega
          rw [← hdeg, ih xs ((hp i).2 hi1) ((hq (k - i)).2 hi2)]
          have hpow : qPow x0 k = qPow x0 i * qPow x0 (k - i) := by
            have hk_eq : k = i + (k - i) := by omega
            conv => lhs; rw [hk_eq]
            exact qPow_add x0 i (k - i)
          show qPow x0 k * (evalDeg (d₁ - i) xs (p i) * evalDeg (d₂ - (k - i)) xs (q (k - i))) = _
          rw [hpow]
          calc qPow x0 i * qPow x0 (k - i) * (evalDeg (d₁ - i) xs (p i) * evalDeg (d₂ - (k - i)) xs (q (k - i)))
              = qPow x0 i * (qPow x0 (k - i) * evalDeg (d₁ - i) xs (p i)) * evalDeg (d₂ - (k - i)) xs (q (k - i)) := by
                simp only [Q.mul_assoc]
            _ = qPow x0 i * (evalDeg (d₁ - i) xs (p i) * qPow x0 (k - i)) * evalDeg (d₂ - (k - i)) xs (q (k - i)) := by
                rw [Q.mul_comm (qPow x0 (k - i)) (evalDeg (d₁ - i) xs (p i))]
            _ = qPow x0 i * evalDeg (d₁ - i) xs (p i) * (qPow x0 (k - i) * evalDeg (d₂ - (k - i)) xs (q (k - i))) := by
                simp only [Q.mul_assoc]
        · rw [(hq (k - i)).1 (by omega), QAlg.mul_zero, evalDeg_zero, evalDeg_zero]
          change qPow x0 k * 0 = qPow x0 i * evalDeg (d₁ - i) xs (p i) * (qPow x0 (k - i) * 0)
          simp only [Q.mul_zero]
      · rw [(hp i).1 (by omega), QAlg.zero_mul, evalDeg_zero, evalDeg_zero]
        change qPow x0 k * 0 = qPow x0 i * 0 * (qPow x0 (k - i) * evalDeg (d₂ - (k - i)) xs (q (k - i)))
        simp only [Q.mul_zero, Q.zero_mul]
    change QAlg.sumRange (d₁ + d₂ + 1) (fun k =>
        qPow x0 k * evalDeg (d₁ + d₂ - k) xs (QAlg.sumRange (k + 1) (fun i => QAlg.mul (p i) (q (k - i))))) = _
    rw [hLHS]
    rw [QAlg.sumRange_triangle_swap (d₁ + d₂)
      (fun i t => qPow x0 i * evalDeg (d₁ - i) xs (p i) * (qPow x0 t * evalDeg (d₂ - t) xs (q t)))]
    have hsplit1 : d₁ + d₂ + 1 = (d₁ + 1) + d₂ := by omega
    rw [hsplit1, QAlg.sumRange_split]
    have hTail : QAlg.sumRange d₂ (fun r => QAlg.sumRange (d₁ + 1 + d₂ - (d₁ + 1 + r))
        (fun t => qPow x0 (d₁ + 1 + r) * evalDeg (d₁ - (d₁ + 1 + r)) xs (p (d₁ + 1 + r)) *
          (qPow x0 t * evalDeg (d₂ - t) xs (q t)))) = 0 := by
      refine Eq.trans ?_ (QAlg.sumRange_zero_fn d₂)
      apply QAlg.sumRange_congr
      intro r _
      refine Eq.trans ?_ (QAlg.sumRange_zero_fn (d₁ + 1 + d₂ - (d₁ + 1 + r)))
      apply QAlg.sumRange_congr
      intro t _
      rw [(hp (d₁ + 1 + r)).1 (by omega), evalDeg_zero, Q.mul_zero, Q.zero_mul]
      rfl
    rw [hTail]
    change QAlg.sumRange (d₁ + 1) _ + 0 = _
    rw [Q.add_zero]
    have hInner : QAlg.sumRange (d₁ + 1) (fun i => QAlg.sumRange (d₁ + 1 + d₂ - i)
        (fun t => qPow x0 i * evalDeg (d₁ - i) xs (p i) * (qPow x0 t * evalDeg (d₂ - t) xs (q t))))
      = QAlg.sumRange (d₁ + 1) (fun i =>
        qPow x0 i * evalDeg (d₁ - i) xs (p i) *
          QAlg.sumRange (d₂ + 1) (fun t => qPow x0 t * evalDeg (d₂ - t) xs (q t))) := by
      apply QAlg.sumRange_congr
      intro i hi
      have hs : d₁ + 1 + d₂ - i = (d₂ + 1) + (d₁ - i) := by omega
      rw [hs, QAlg.sumRange_split]
      have hTail2 : QAlg.sumRange (d₁ - i) (fun r =>
          qPow x0 i * evalDeg (d₁ - i) xs (p i) *
            (qPow x0 (d₂ + 1 + r) * evalDeg (d₂ - (d₂ + 1 + r)) xs (q (d₂ + 1 + r)))) = 0 := by
        refine Eq.trans ?_ (QAlg.sumRange_zero_fn (d₁ - i))
        apply QAlg.sumRange_congr
        intro r _
        rw [(hq (d₂ + 1 + r)).1 (by omega), evalDeg_zero, Q.mul_zero, Q.mul_zero]
        rfl
      rw [hTail2]
      change QAlg.sumRange (d₂ + 1) _ + 0 = _
      rw [Q.add_zero]
      exact QAlg.sumRange_mul_left (d₂ + 1) _ _
    rw [hInner]
    exact QAlg.sumRange_mul_right (d₁ + 1) _ _

end MPoly

/-! ## Section 3: Degree-`d` Sum-of-Squares Proofs (`HasSoSProof`) -/

def sumSquares {n : Nat} : List (Q × MPoly n) → MPoly n
  | [] => QAlg.zero
  | (c, q) :: rest => QAlg.add (QAlg.smul c (QAlg.mul q q)) (sumSquares rest)

def sumIdeal {n : Nat} : List (MPoly n × MPoly n) → MPoly n
  | [] => QAlg.zero
  | (h, g) :: rest => QAlg.add (QAlg.mul h g) (sumIdeal rest)

theorem sumSquares_append {n : Nat} (s₁ s₂ : List (Q × MPoly n)) :
    sumSquares (s₁ ++ s₂) = QAlg.add (sumSquares s₁) (sumSquares s₂) := by
  induction s₁ with
  | nil => simp [sumSquares, QAlg.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨c, q⟩
    simp only [List.cons_append, sumSquares, ih, QAlg.add_assoc]

theorem sumIdeal_append {n : Nat} (i₁ i₂ : List (MPoly n × MPoly n)) :
    sumIdeal (i₁ ++ i₂) = QAlg.add (sumIdeal i₁) (sumIdeal i₂) := by
  induction i₁ with
  | nil => simp [sumIdeal, QAlg.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨h, g⟩
    simp only [List.cons_append, sumIdeal, ih, QAlg.add_assoc]

theorem sumSquares_scale {n : Nat} (α : Q) (s : List (Q × MPoly n)) :
    sumSquares (s.map fun (c, q) => (α * c, q)) = QAlg.smul α (sumSquares s) := by
  induction s with
  | nil => simp [sumSquares, QAlg.smul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨c, q⟩
    simp only [List.map_cons, sumSquares, ih, QAlg.smul_add, QAlg.mul_smul]

theorem sumIdeal_scale {n : Nat} (α : Q) (it : List (MPoly n × MPoly n)) :
    sumIdeal (it.map fun (h, g) => (QAlg.smul α h, g)) = QAlg.smul α (sumIdeal it) := by
  induction it with
  | nil => simp [sumIdeal, QAlg.smul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨h, g⟩
    simp only [List.map_cons, sumIdeal, ih, QAlg.smul_add, QAlg.smul_mul_assoc]

/--
  An explicit degree-`d` Sum-of-Squares proof of `target ≥ 0` modulo polynomial equality
  constraints `axioms`, matching the standard Positivstellensatz / Lasserre / Barak-Steurer
  definition:
    `target = ∑ c_l * q_l^2 + ∑ h_j * g_j`
  in the formal polynomial ring `Q[x_0, ..., x_{n-1}]`, with `c_l ≥ 0`, `deg(q_l) ≤ d/2`,
  `g_j ∈ axioms`, and `deg(h_j * g_j) ≤ d`.
-/
structure SoSProof (n d : Nat) (axioms : List (MPoly n)) (target : MPoly n) where
  squares : List (Q × MPoly n)
  squares_valid : ∀ p ∈ squares, (0 : Q) ≤ p.1 ∧ MPoly.HasDegLe (d / 2) p.2
  idealTerms : List (MPoly n × MPoly n)
  idealTerms_valid : ∀ p ∈ idealTerms,
    p.2 ∈ axioms ∧ ∃ dh dg, dh + dg ≤ d ∧ MPoly.HasDegLe dh p.1 ∧ MPoly.HasDegLe dg p.2
  identity : target = QAlg.add (sumSquares squares) (sumIdeal idealTerms)

def HasSoSProof (n d : Nat) (axioms : List (MPoly n)) (target : MPoly n) : Prop :=
  Nonempty (SoSProof n d axioms target)

theorem sos_zero {n d : Nat} {axioms : List (MPoly n)} :
    HasSoSProof n d axioms QAlg.zero :=
  ⟨{ squares := []
     squares_valid := by intro p hp; cases hp
     idealTerms := []
     idealTerms_valid := by intro p hp; cases hp
     identity := by simp [sumSquares, sumIdeal, QAlg.zero_add] }⟩

theorem sos_add {n d : Nat} {axioms : List (MPoly n)} {p₁ p₂ : MPoly n}
    (h₁ : HasSoSProof n d axioms p₁) (h₂ : HasSoSProof n d axioms p₂) :
    HasSoSProof n d axioms (QAlg.add p₁ p₂) := by
  rcases h₁ with ⟨P₁⟩
  rcases h₂ with ⟨P₂⟩
  refine ⟨{
    squares := P₁.squares ++ P₂.squares
    squares_valid := by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact P₁.squares_valid p h
      · exact P₂.squares_valid p h
    idealTerms := P₁.idealTerms ++ P₂.idealTerms
    idealTerms_valid := by
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact P₁.idealTerms_valid p h
      · exact P₂.idealTerms_valid p h
    identity := by
      calc QAlg.add p₁ p₂
          = QAlg.add (QAlg.add (sumSquares P₁.squares) (sumIdeal P₁.idealTerms))
                     (QAlg.add (sumSquares P₂.squares) (sumIdeal P₂.idealTerms)) := by
            rw [← P₁.identity, ← P₂.identity]
        _ = QAlg.add (sumSquares P₁.squares)
              (QAlg.add (sumIdeal P₁.idealTerms) (QAlg.add (sumSquares P₂.squares) (sumIdeal P₂.idealTerms))) :=
            QAlg.add_assoc _ _ _
        _ = QAlg.add (sumSquares P₁.squares)
              (QAlg.add (sumSquares P₂.squares) (QAlg.add (sumIdeal P₁.idealTerms) (sumIdeal P₂.idealTerms))) := by
            rw [← QAlg.add_assoc (sumIdeal P₁.idealTerms), QAlg.add_comm (sumIdeal P₁.idealTerms), QAlg.add_assoc]
        _ = QAlg.add (QAlg.add (sumSquares P₁.squares) (sumSquares P₂.squares))
              (QAlg.add (sumIdeal P₁.idealTerms) (sumIdeal P₂.idealTerms)) :=
            (QAlg.add_assoc _ _ _).symm
        _ = QAlg.add (sumSquares (P₁.squares ++ P₂.squares)) (sumIdeal (P₁.idealTerms ++ P₂.idealTerms)) := by
            rw [sumSquares_append, sumIdeal_append]
  }⟩

theorem sos_smul {n d : Nat} {axioms : List (MPoly n)} {α : Q} (hα : (0 : Q) ≤ α) {p : MPoly n}
    (hp : HasSoSProof n d axioms p) : HasSoSProof n d axioms (QAlg.smul α p) := by
  rcases hp with ⟨P⟩
  refine ⟨{
    squares := P.squares.map fun (c, q) => (α * c, q)
    squares_valid := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨⟨c, q⟩, hmem, rfl⟩
      have ⟨hc, hdeg⟩ := P.squares_valid (c, q) hmem
      exact ⟨Q.nonneg_mul hα hc, hdeg⟩
    idealTerms := P.idealTerms.map fun (h, g) => (QAlg.smul α h, g)
    idealTerms_valid := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨⟨h, g⟩, hmem, rfl⟩
      have ⟨hg, dh, dg, hle, hdh, hdg⟩ := P.idealTerms_valid (h, g) hmem
      exact ⟨hg, dh, dg, hle, MPoly.hasDegLe_smul α hdh, hdg⟩
    identity := by
      calc QAlg.smul α p
          = QAlg.smul α (QAlg.add (sumSquares P.squares) (sumIdeal P.idealTerms)) := by
            exact congrArg (QAlg.smul α) P.identity
        _ = QAlg.add (QAlg.smul α (sumSquares P.squares)) (QAlg.smul α (sumIdeal P.idealTerms)) :=
            QAlg.smul_add _ _ _
        _ = QAlg.add (sumSquares (P.squares.map fun (c, q) => (α * c, q)))
                     (sumIdeal (P.idealTerms.map fun (h, g) => (QAlg.smul α h, g))) := by
            rw [sumSquares_scale, sumIdeal_scale]
  }⟩

theorem sos_sumRange {n d : Nat} {axioms : List (MPoly n)} (m : Nat) (f : Nat → MPoly n)
    (hf : ∀ i, i < m → HasSoSProof n d axioms (f i)) :
    HasSoSProof n d axioms (QAlg.sumRange m f) := by
  induction m with
  | zero => exact sos_zero
  | succ m ih =>
    exact sos_add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf m (Nat.lt_succ_self m))

theorem sos_congr {n d : Nat} {axioms : List (MPoly n)} {p q : MPoly n}
    (heq : p = q) (hp : HasSoSProof n d axioms p) : HasSoSProof n d axioms q :=
  heq ▸ hp

/-- Soundness of degree-`d` SoS proofs: if `x` satisfies every axiom in `axioms`,
    then `evalDeg d x target ≥ 0`. -/
theorem sos_sound {n d : Nat} {axioms : List (MPoly n)} {target : MPoly n}
    (hproof : HasSoSProof n d axioms target)
    (x : Fin n → Q)
    (hx : ∀ g ∈ axioms, MPoly.evalDeg d x g = 0) :
    (0 : Q) ≤ MPoly.evalDeg d x target := by
  rcases hproof with ⟨P⟩
  rw [P.identity, MPoly.evalDeg_add]
  have hSq : (0 : Q) ≤ MPoly.evalDeg d x (sumSquares P.squares) := by
    have hgen : ∀ s : List (Q × MPoly n), (∀ p ∈ s, (0 : Q) ≤ p.1 ∧ MPoly.HasDegLe (d / 2) p.2) →
        (0 : Q) ≤ MPoly.evalDeg d x (sumSquares s) := by
      intro s hs
      induction s with
      | nil =>
        simp only [sumSquares, MPoly.evalDeg_zero]
        exact Q.le_refl 0
      | cons hd tl ih =>
        rcases hd with ⟨c, q⟩
        have ⟨hc, hq⟩ := hs (c, q) (List.mem_cons_self ..)
        have htl := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
        simp only [sumSquares, MPoly.evalDeg_add, MPoly.evalDeg_smul]
        have hmul_deg : MPoly.HasDegLe (d / 2 + d / 2) (QAlg.mul q q) := MPoly.hasDegLe_mul hq hq
        have hle : d / 2 + d / 2 ≤ d := by omega
        rw [MPoly.evalDeg_mono hle x hmul_deg, MPoly.evalDeg_mul x hq hq]
        exact Q.nonneg_add (Q.nonneg_mul hc (Q.nonneg_sq _)) htl
    exact hgen P.squares P.squares_valid
  have hId : MPoly.evalDeg d x (sumIdeal P.idealTerms) = 0 := by
    have hgen : ∀ it : List (MPoly n × MPoly n),
        (∀ p ∈ it, p.2 ∈ axioms ∧ ∃ dh dg, dh + dg ≤ d ∧ MPoly.HasDegLe dh p.1 ∧ MPoly.HasDegLe dg p.2) →
        MPoly.evalDeg d x (sumIdeal it) = 0 := by
      intro it hit
      induction it with
      | nil => exact MPoly.evalDeg_zero d x
      | cons hd tl ih =>
        rcases hd with ⟨h, g⟩
        have ⟨hg_mem, dh, dg, hle, hdh, hdg⟩ := hit (h, g) (List.mem_cons_self ..)
        have htl := ih (fun p hp => hit p (List.mem_cons_of_mem _ hp))
        simp only [sumIdeal, MPoly.evalDeg_add, htl, Q.add_zero]
        have hmul_deg := MPoly.hasDegLe_mul hdh hdg
        rw [MPoly.evalDeg_mono hle x hmul_deg, MPoly.evalDeg_mul x hdh hdg]
        have hdg_le : dg ≤ d := by omega
        have hg0 : MPoly.evalDeg dg x g = 0 := by
          rw [← MPoly.evalDeg_mono hdg_le x hdg]
          exact hx g hg_mem
        rw [hg0, Q.mul_zero]
    exact hgen P.idealTerms P.idealTerms_valid
  rw [hId, Q.add_zero]
  exact hSq

instance {R : Type} [QAlg R] : Std.Associative (QAlg.add (R := R)) := ⟨QAlg.add_assoc⟩
instance {R : Type} [QAlg R] : Std.Commutative (QAlg.add (R := R)) := ⟨QAlg.add_comm⟩
instance {R : Type} [QAlg R] : Std.Associative (QAlg.mul (R := R)) := ⟨QAlg.mul_assoc⟩
instance {R : Type} [QAlg R] : Std.Commutative (QAlg.mul (R := R)) := ⟨QAlg.mul_comm⟩

/-! ## Section 4: The Cyclic Distance-`Delta` Graph `C_{2m}^Delta` and Cut Polynomials -/

def boolAxiom (n : Nat) (i : Fin n) : MPoly n :=
  QAlg.sub (QAlg.mul (MPoly.var i) (MPoly.var i)) QAlg.one

def sumVar (n : Nat) : MPoly n :=
  QAlg.sumRange n (fun i => if h : i < n then MPoly.var ⟨i, h⟩ else QAlg.zero)

def balancedBoolAxioms (n : Nat) : List (MPoly n) :=
  (List.finRange n).map (boolAxiom n) ++ [sumVar n]

theorem boolAxiom_mem (n : Nat) (i : Fin n) : boolAxiom n i ∈ balancedBoolAxioms n := by
  unfold balancedBoolAxioms
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

theorem sumVar_mem (n : Nat) : sumVar n ∈ balancedBoolAxioms n := by
  unfold balancedBoolAxioms
  apply List.mem_append_right
  exact List.mem_cons_self ..

theorem hasDegLe_boolAxiom (n : Nat) (i : Fin n) : MPoly.HasDegLe 2 (boolAxiom n i) :=
  MPoly.hasDegLe_sub (MPoly.hasDegLe_mul (MPoly.hasDegLe_var i) (MPoly.hasDegLe_var i)) (MPoly.hasDegLe_one 2)

theorem hasDegLe_sumVar (n : Nat) : MPoly.HasDegLe 1 (sumVar n) := by
  apply MPoly.hasDegLe_sumRange
  intro i hi
  simp only [hi, dite_true]
  exact MPoly.hasDegLe_var ⟨i, hi⟩

def shiftIdx (n : Nat) (hn : 0 < n) (i r : Nat) : Fin n :=
  ⟨(i + r) % n, Nat.mod_lt _ hn⟩

def cutEdge (n : Nat) (u v : Fin n) : MPoly n :=
  QAlg.smul (Q.invNat 2 (by omega)) (QAlg.sub QAlg.one (QAlg.mul (MPoly.var u) (MPoly.var v)))

def cutStep (n : Nat) (hn : 0 < n) (r : Nat) : MPoly n :=
  QAlg.sumRange n (fun i => cutEdge n (shiftIdx n hn i 0) (shiftIdx n hn i r))

def cutPoly (m Delta : Nat) (hm : 0 < m) : MPoly (2 * m) :=
  QAlg.sumRange Delta (fun j => cutStep (2 * m) (by omega) (j + 1))

def expansionPoly (m Delta : Nat) (hm : 0 < m) (hDelta : 0 < Delta) : MPoly (2 * m) :=
  QAlg.smul (Q.invNat (2 * m * Delta) (Nat.mul_pos (by omega) hDelta)) (cutPoly m Delta hm)

theorem hasDegLe_cutEdge (n : Nat) (u v : Fin n) : MPoly.HasDegLe 2 (cutEdge n u v) :=
  MPoly.hasDegLe_smul _ (MPoly.hasDegLe_sub (MPoly.hasDegLe_one 2)
    (MPoly.hasDegLe_mul (MPoly.hasDegLe_var u) (MPoly.hasDegLe_var v)))

theorem hasDegLe_cutStep (n : Nat) (hn : 0 < n) (r : Nat) : MPoly.HasDegLe 2 (cutStep n hn r) :=
  MPoly.hasDegLe_sumRange n _ (fun _ _ => hasDegLe_cutEdge n _ _)

theorem hasDegLe_cutPoly (m Delta : Nat) (hm : 0 < m) : MPoly.HasDegLe 2 (cutPoly m Delta hm) :=
  MPoly.hasDegLe_sumRange Delta _ (fun _ _ => hasDegLe_cutStep (2 * m) (by omega) _)

/-! ## Section 5: Degree-4 Sum-of-Squares Subadditivity of `cutStep` -/

theorem sumRange_cyclic_shift {R : Type} [QAlg R] (n : Nat) (hn : 0 < n) (a : Nat) (f : Nat → R) :
    QAlg.sumRange n (fun i => f ((i + a) % n)) = QAlg.sumRange n (fun i => f (i % n)) := by
  let k := a % n
  have hk : k < n := Nat.mod_lt a hn
  have h1 : QAlg.sumRange n (fun i => f ((i + a) % n))
      = QAlg.sumRange n (fun i => f ((i + k) % n)) := by
    apply QAlg.sumRange_congr
    intro i _
    congr 1
    rw [Nat.add_mod i a n, Nat.add_mod i k n]
    simp only [k, Nat.mod_mod]
  rw [h1]
  have hsplit1 : n = (n - k) + k := by omega
  have hsplit2 : n = k + (n - k) := by omega
  have hL : QAlg.sumRange n (fun i => f ((i + k) % n))
      = QAlg.add (QAlg.sumRange (n - k) (fun i => f ((i + k) % n)))
                 (QAlg.sumRange k (fun i => f ((n - k + i + k) % n))) := by
    rw [← QAlg.sumRange_split (n - k) k (fun i => f ((i + k) % n)), ← hsplit1]
  have hR : QAlg.sumRange n (fun i => f (i % n))
      = QAlg.add (QAlg.sumRange k (fun i => f (i % n)))
                 (QAlg.sumRange (n - k) (fun i => f ((k + i) % n))) := by
    rw [← QAlg.sumRange_split k (n - k) (fun i => f (i % n)), ← hsplit2]
  rw [hL, hR, QAlg.add_comm]
  congr 1
  · apply QAlg.sumRange_congr
    intro i hi
    congr 1
    have heq : n - k + i + k = n + i := by omega
    rw [heq, Nat.add_mod_left]
  · apply QAlg.sumRange_congr
    intro i hi
    congr 1
    rw [Nat.add_comm]

theorem triple_alg_identity {R : Type} [QAlg R] (U V W : R) :
    let half := Q.invNat 2 (by omega)
    let eighth := Q.invNat 8 (by omega)
    let quarter := Q.invNat 4 (by omega)
    let A := QAlg.sub (QAlg.mul U U) QAlg.one
    let B := QAlg.sub (QAlg.mul V V) QAlg.one
    let C := QAlg.sub (QAlg.mul W W) QAlg.one
    let q := QAlg.mul (QAlg.sub U V) (QAlg.sub V W)
    let vwSq := QAlg.mul (QAlg.sub V W) (QAlg.sub V W)
    let hU := QAlg.smul (-eighth) vwSq
    let hV := QAlg.smul (-eighth) (QAlg.add vwSq (QAlg.add (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul U V))) (QAlg.smul (Q.ofNat 4) (QAlg.mul U W))))
    let hW := QAlg.smul (-quarter) (QAlg.sub QAlg.one (QAlg.mul U V))
    QAlg.sub (QAlg.add (QAlg.smul half (QAlg.sub QAlg.one (QAlg.mul U V))) (QAlg.smul half (QAlg.sub QAlg.one (QAlg.mul V W)))) (QAlg.smul half (QAlg.sub QAlg.one (QAlg.mul U W)))
    = QAlg.add (QAlg.smul eighth (QAlg.mul q q)) (QAlg.add (QAlg.mul hU A) (QAlg.add (QAlg.mul hV B) (QAlg.mul hW C))) := by
  intro half eighth quarter A B C q vwSq hU hV hW
  have hCore :
      QAlg.add (QAlg.mul q q)
        (QAlg.add (QAlg.neg (QAlg.mul vwSq A))
          (QAlg.add (QAlg.neg (QAlg.mul (QAlg.add vwSq (QAlg.add (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul U V))) (QAlg.smul (Q.ofNat 4) (QAlg.mul U W)))) B))
               (QAlg.neg (QAlg.mul (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul U V))) C))))
      = QAlg.sub (QAlg.add (QAlg.smul (Q.ofNat 4) (QAlg.sub QAlg.one (QAlg.mul U V))) (QAlg.smul (Q.ofNat 4) (QAlg.sub QAlg.one (QAlg.mul V W))))
            (QAlg.smul (Q.ofNat 4) (QAlg.sub QAlg.one (QAlg.mul U W))) := by
    have hSq : ∀ X Y : R, QAlg.mul (QAlg.sub X Y) (QAlg.sub X Y)
        = QAlg.add (QAlg.add (QAlg.mul X X) (QAlg.neg (QAlg.smul (Q.ofNat 2) (QAlg.mul X Y)))) (QAlg.mul Y Y) := by
      intro X Y
      show QAlg.mul (QAlg.add X (QAlg.neg Y)) (QAlg.add X (QAlg.neg Y)) = _
      rw [QAlg.left_distrib, QAlg.right_distrib, QAlg.right_distrib]
      rw [QAlg.mul_neg, QAlg.neg_mul, QAlg.mul_neg, QAlg.neg_mul, QAlg.neg_neg, QAlg.mul_comm Y X]
      have h2 : QAlg.add (QAlg.neg (QAlg.mul X Y)) (QAlg.neg (QAlg.mul X Y)) = QAlg.neg (QAlg.smul (Q.ofNat 2) (QAlg.mul X Y)) := by
        rw [← QAlg.neg_add, show Q.ofNat 2 = 1 + 1 from Q.ofNat_add 1 1, QAlg.add_smul, QAlg.one_smul]
      calc QAlg.add (QAlg.add (QAlg.mul X X) (QAlg.neg (QAlg.mul X Y))) (QAlg.add (QAlg.neg (QAlg.mul X Y)) (QAlg.mul Y Y))
          = QAlg.add (QAlg.add (QAlg.mul X X) (QAlg.add (QAlg.neg (QAlg.mul X Y)) (QAlg.neg (QAlg.mul X Y)))) (QAlg.mul Y Y) := by ac_rfl
        _ = QAlg.add (QAlg.add (QAlg.mul X X) (QAlg.neg (QAlg.smul (Q.ofNat 2) (QAlg.mul X Y)))) (QAlg.mul Y Y) := by rw [h2]
    let uvSq := QAlg.mul (QAlg.sub U V) (QAlg.sub U V)
    have hq2 : QAlg.mul q q = QAlg.mul uvSq vwSq := by
      show QAlg.mul (QAlg.mul (QAlg.sub U V) (QAlg.sub V W)) (QAlg.mul (QAlg.sub U V) (QAlg.sub V W))
         = QAlg.mul (QAlg.mul (QAlg.sub U V) (QAlg.sub U V)) (QAlg.mul (QAlg.sub V W) (QAlg.sub V W))
      ac_rfl
    have hPairCancel : ∀ X Y : R,
        QAlg.add (QAlg.mul (QAlg.sub X Y) (QAlg.sub X Y))
                 (QAlg.add (QAlg.neg (QAlg.sub (QAlg.mul X X) QAlg.one)) (QAlg.neg (QAlg.sub (QAlg.mul Y Y) QAlg.one)))
        = QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul X Y)) := by
      intro X Y
      rw [hSq X Y]
      have hX : QAlg.neg (QAlg.sub (QAlg.mul X X) QAlg.one) = QAlg.add (QAlg.neg (QAlg.mul X X)) QAlg.one := by
        show QAlg.neg (QAlg.add (QAlg.mul X X) (QAlg.neg QAlg.one)) = _; rw [QAlg.neg_add, QAlg.neg_neg]
      have hY : QAlg.neg (QAlg.sub (QAlg.mul Y Y) QAlg.one) = QAlg.add (QAlg.neg (QAlg.mul Y Y)) QAlg.one := by
        show QAlg.neg (QAlg.add (QAlg.mul Y Y) (QAlg.neg QAlg.one)) = _; rw [QAlg.neg_add, QAlg.neg_neg]
      rw [hX, hY]
      have h21 : QAlg.add (QAlg.one : R) QAlg.one = QAlg.smul (Q.ofNat 2) QAlg.one := by
        rw [show Q.ofNat 2 = 1 + 1 from Q.ofNat_add 1 1, QAlg.add_smul, QAlg.one_smul]
      have hR : QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul X Y))
          = QAlg.add (QAlg.smul (Q.ofNat 2) QAlg.one) (QAlg.neg (QAlg.smul (Q.ofNat 2) (QAlg.mul X Y))) := by
        rw [QAlg.smul_sub]; rfl
      rw [hR, ← h21]
      calc QAlg.add (QAlg.add (QAlg.add (QAlg.mul X X) (QAlg.neg (QAlg.smul (Q.ofNat 2) (QAlg.mul X Y)))) (QAlg.mul Y Y))
                    (QAlg.add (QAlg.add (QAlg.neg (QAlg.mul X X)) QAlg.one) (QAlg.add (QAlg.neg (QAlg.mul Y Y)) QAlg.one))
          = QAlg.add (QAlg.add (QAlg.mul X X) (QAlg.neg (QAlg.mul X X)))
                     (QAlg.add (QAlg.add (QAlg.mul Y Y) (QAlg.neg (QAlg.mul Y Y)))
                               (QAlg.add (QAlg.add QAlg.one QAlg.one) (QAlg.neg (QAlg.smul (Q.ofNat 2) (QAlg.mul X Y))))) := by ac_rfl
        _ = QAlg.add (QAlg.add QAlg.one QAlg.one) (QAlg.neg (QAlg.smul (Q.ofNat 2) (QAlg.mul X Y))) := by
            rw [QAlg.add_neg_cancel, QAlg.add_neg_cancel, QAlg.zero_add, QAlg.zero_add]
    have huv : QAlg.add uvSq (QAlg.add (QAlg.neg A) (QAlg.neg B)) = QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul U V)) := hPairCancel U V
    have hvw : QAlg.add vwSq (QAlg.add (QAlg.neg B) (QAlg.neg C)) = QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul V W)) := hPairCancel V W
    let P := QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul U V))
    have hStepA : QAlg.add (QAlg.mul q q) (QAlg.add (QAlg.neg (QAlg.mul vwSq A)) (QAlg.neg (QAlg.mul vwSq B))) = QAlg.mul P vwSq := by
      rw [hq2, QAlg.mul_comm vwSq A, QAlg.mul_comm vwSq B, ← QAlg.neg_mul, ← QAlg.neg_mul]
      rw [← QAlg.right_distrib, ← QAlg.right_distrib, huv]
    have hStepB : QAlg.add (QAlg.mul P vwSq) (QAlg.add (QAlg.neg (QAlg.mul P B)) (QAlg.neg (QAlg.mul P C)))
        = QAlg.mul P (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul V W))) := by
      rw [← QAlg.mul_neg, ← QAlg.mul_neg, ← QAlg.left_distrib, ← QAlg.left_distrib, hvw]
    have hStepC : QAlg.add (QAlg.mul P (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul V W))))
                           (QAlg.neg (QAlg.mul (QAlg.smul (Q.ofNat 4) (QAlg.mul U W)) B))
        = QAlg.sub (QAlg.add (QAlg.smul (Q.ofNat 4) (QAlg.sub QAlg.one (QAlg.mul U V))) (QAlg.smul (Q.ofNat 4) (QAlg.sub QAlg.one (QAlg.mul V W))))
                   (QAlg.smul (Q.ofNat 4) (QAlg.sub QAlg.one (QAlg.mul U W))) := by
      have h4 : Q.ofNat 2 * Q.ofNat 2 = Q.ofNat 4 := (Q.ofNat_mul 2 2).symm
      have hP2 : QAlg.mul P (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul V W)))
          = QAlg.smul (Q.ofNat 4) (QAlg.mul (QAlg.sub QAlg.one (QAlg.mul U V)) (QAlg.sub QAlg.one (QAlg.mul V W))) := by
        show QAlg.mul (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul U V))) (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul V W))) = _
        rw [← QAlg.smul_mul_assoc, ← QAlg.mul_smul_comm, ← QAlg.mul_smul, h4]
      rw [hP2, ← QAlg.smul_mul_assoc, ← QAlg.smul_neg, ← QAlg.smul_add]
      rw [← QAlg.smul_add, ← QAlg.smul_sub]
      congr 1
      show QAlg.add (QAlg.mul (QAlg.add QAlg.one (QAlg.neg (QAlg.mul U V))) (QAlg.add QAlg.one (QAlg.neg (QAlg.mul V W))))
                    (QAlg.neg (QAlg.mul (QAlg.mul U W) (QAlg.add (QAlg.mul V V) (QAlg.neg QAlg.one))))
          = QAlg.add (QAlg.add (QAlg.add QAlg.one (QAlg.neg (QAlg.mul U V))) (QAlg.add QAlg.one (QAlg.neg (QAlg.mul V W))))
                     (QAlg.neg (QAlg.add QAlg.one (QAlg.neg (QAlg.mul U W))))
      rw [QAlg.left_distrib, QAlg.right_distrib, QAlg.right_distrib]
      rw [QAlg.one_mul, QAlg.mul_one, QAlg.mul_neg, QAlg.neg_mul, QAlg.one_mul, QAlg.mul_neg, QAlg.neg_neg]
      rw [QAlg.left_distrib (QAlg.mul U W), QAlg.mul_neg, QAlg.mul_one, QAlg.neg_add, QAlg.neg_neg]
      rw [QAlg.neg_add, QAlg.neg_neg]
      have hUVVW : QAlg.mul (QAlg.mul U V) (QAlg.mul V W) = QAlg.mul (QAlg.mul U W) (QAlg.mul V V) := by ac_rfl
      rw [hUVVW]
      calc QAlg.add (QAlg.add (QAlg.add QAlg.one (QAlg.neg (QAlg.mul U V))) (QAlg.add (QAlg.neg (QAlg.mul V W)) (QAlg.mul (QAlg.mul U W) (QAlg.mul V V))))
                    (QAlg.add (QAlg.neg (QAlg.mul (QAlg.mul U W) (QAlg.mul V V))) (QAlg.mul U W))
          = QAlg.add (QAlg.add (QAlg.mul (QAlg.mul U W) (QAlg.mul V V)) (QAlg.neg (QAlg.mul (QAlg.mul U W) (QAlg.mul V V))))
                     (QAlg.add (QAlg.add (QAlg.add QAlg.one (QAlg.neg (QAlg.mul U V))) (QAlg.neg (QAlg.mul V W))) (QAlg.mul U W)) := by ac_rfl
        _ = QAlg.add (QAlg.add (QAlg.add QAlg.one (QAlg.neg (QAlg.mul U V))) (QAlg.neg (QAlg.mul V W))) (QAlg.mul U W) := by
            rw [QAlg.add_neg_cancel, QAlg.zero_add]
        _ = QAlg.add (QAlg.add QAlg.one (QAlg.neg QAlg.one))
                     (QAlg.add (QAlg.add (QAlg.add QAlg.one (QAlg.neg (QAlg.mul U V))) (QAlg.neg (QAlg.mul V W))) (QAlg.mul U W)) := by
            rw [QAlg.add_neg_cancel, QAlg.zero_add]
        _ = QAlg.add (QAlg.add (QAlg.add QAlg.one (QAlg.neg (QAlg.mul U V))) (QAlg.add QAlg.one (QAlg.neg (QAlg.mul V W))))
                     (QAlg.add (QAlg.neg QAlg.one) (QAlg.mul U W)) := by ac_rfl
    rw [QAlg.right_distrib vwSq _ B, QAlg.right_distrib P _ B, QAlg.neg_add, QAlg.neg_add]
    calc QAlg.add (QAlg.mul q q)
           (QAlg.add (QAlg.neg (QAlg.mul vwSq A))
             (QAlg.add (QAlg.add (QAlg.neg (QAlg.mul vwSq B)) (QAlg.add (QAlg.neg (QAlg.mul P B)) (QAlg.neg (QAlg.mul (QAlg.smul (Q.ofNat 4) (QAlg.mul U W)) B))))
                  (QAlg.neg (QAlg.mul P C))))
        = QAlg.add (QAlg.add (QAlg.add (QAlg.mul q q) (QAlg.add (QAlg.neg (QAlg.mul vwSq A)) (QAlg.neg (QAlg.mul vwSq B))))
                   (QAlg.add (QAlg.neg (QAlg.mul P B)) (QAlg.neg (QAlg.mul P C))))
              (QAlg.neg (QAlg.mul (QAlg.smul (Q.ofNat 4) (QAlg.mul U W)) B)) := by ac_rfl
      _ = QAlg.add (QAlg.mul P (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul V W)))) (QAlg.neg (QAlg.mul (QAlg.smul (Q.ofNat 4) (QAlg.mul U W)) B)) := by
          rw [hStepA, hStepB]
      _ = _ := hStepC
  have hScaled := (congrArg (QAlg.smul eighth) hCore).symm
  have he4 : eighth * Q.ofNat 4 = half := by
    apply Quotient.sound
    show qEquiv ⟨1 * 4, 8 * 1, by omega⟩ ⟨1, 2, by omega⟩
    unfold qEquiv; decide
  have he2 : eighth * Q.ofNat 2 = quarter := by
    apply Quotient.sound
    show qEquiv ⟨1 * 2, 8 * 1, by omega⟩ ⟨1, 4, by omega⟩
    unfold qEquiv; decide
  have hLHS : QAlg.smul eighth (QAlg.sub (QAlg.add (QAlg.smul (Q.ofNat 4) (QAlg.sub QAlg.one (QAlg.mul U V))) (QAlg.smul (Q.ofNat 4) (QAlg.sub QAlg.one (QAlg.mul V W))))
                                         (QAlg.smul (Q.ofNat 4) (QAlg.sub QAlg.one (QAlg.mul U W))))
      = QAlg.sub (QAlg.add (QAlg.smul half (QAlg.sub QAlg.one (QAlg.mul U V))) (QAlg.smul half (QAlg.sub QAlg.one (QAlg.mul V W)))) (QAlg.smul half (QAlg.sub QAlg.one (QAlg.mul U W))) := by
    rw [QAlg.smul_sub, QAlg.smul_add, ← QAlg.mul_smul, ← QAlg.mul_smul, ← QAlg.mul_smul, he4]
  have hRHS : QAlg.smul eighth (QAlg.add (QAlg.mul q q)
        (QAlg.add (QAlg.neg (QAlg.mul vwSq A))
          (QAlg.add (QAlg.neg (QAlg.mul (QAlg.add vwSq (QAlg.add (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul U V))) (QAlg.smul (Q.ofNat 4) (QAlg.mul U W)))) B))
               (QAlg.neg (QAlg.mul (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul U V))) C)))))
      = QAlg.add (QAlg.smul eighth (QAlg.mul q q)) (QAlg.add (QAlg.mul hU A) (QAlg.add (QAlg.mul hV B) (QAlg.mul hW C))) := by
    rw [QAlg.smul_add, QAlg.smul_add, QAlg.smul_add]
    rw [QAlg.smul_neg, QAlg.smul_neg, QAlg.smul_neg]
    rw [← QAlg.neg_smul, ← QAlg.neg_smul, ← QAlg.neg_smul]
    congr 1
    congr 1
    · exact QAlg.smul_mul_assoc (-eighth) vwSq A
    · congr 1
      · exact QAlg.smul_mul_assoc (-eighth) _ B
      · rw [QAlg.smul_mul_assoc (-eighth) _ C, ← QAlg.mul_smul, Q.neg_mul, he2]
  rw [← hLHS, hScaled, hRHS]

theorem triple_sos (n : Nat) (u v w : Fin n) :
    HasSoSProof n 4 (balancedBoolAxioms n)
      (QAlg.sub (QAlg.add (cutEdge n u v) (cutEdge n v w)) (cutEdge n u w)) := by
  let U := MPoly.var u
  let V := MPoly.var v
  let W := MPoly.var w
  let eighth := Q.invNat 8 (by omega)
  let quarter := Q.invNat 4 (by omega)
  let q := QAlg.mul (QAlg.sub U V) (QAlg.sub V W)
  let vwSq := QAlg.mul (QAlg.sub V W) (QAlg.sub V W)
  let hU := QAlg.smul (-eighth) vwSq
  let hV := QAlg.smul (-eighth) (QAlg.add vwSq (QAlg.add (QAlg.smul (Q.ofNat 2) (QAlg.sub QAlg.one (QAlg.mul U V))) (QAlg.smul (Q.ofNat 4) (QAlg.mul U W))))
  let hW := QAlg.smul (-quarter) (QAlg.sub QAlg.one (QAlg.mul U V))
  have hdeg_q : MPoly.HasDegLe 2 q :=
    MPoly.hasDegLe_mul (MPoly.hasDegLe_sub (MPoly.hasDegLe_var u) (MPoly.hasDegLe_var v))
                       (MPoly.hasDegLe_sub (MPoly.hasDegLe_var v) (MPoly.hasDegLe_var w))
  have hdeg_vwSq : MPoly.HasDegLe 2 vwSq :=
    MPoly.hasDegLe_mul (MPoly.hasDegLe_sub (MPoly.hasDegLe_var v) (MPoly.hasDegLe_var w))
                       (MPoly.hasDegLe_sub (MPoly.hasDegLe_var v) (MPoly.hasDegLe_var w))
  have hdeg_hU : MPoly.HasDegLe 2 hU := MPoly.hasDegLe_smul _ hdeg_vwSq
  have hdeg_hV : MPoly.HasDegLe 2 hV :=
    MPoly.hasDegLe_smul _ (MPoly.hasDegLe_add hdeg_vwSq
      (MPoly.hasDegLe_add
        (MPoly.hasDegLe_smul _ (MPoly.hasDegLe_sub (MPoly.hasDegLe_one 2) (MPoly.hasDegLe_mul (MPoly.hasDegLe_var u) (MPoly.hasDegLe_var v))))
        (MPoly.hasDegLe_smul _ (MPoly.hasDegLe_mul (MPoly.hasDegLe_var u) (MPoly.hasDegLe_var w)))))
  have hdeg_hW : MPoly.HasDegLe 2 hW :=
    MPoly.hasDegLe_smul _ (MPoly.hasDegLe_sub (MPoly.hasDegLe_one 2) (MPoly.hasDegLe_mul (MPoly.hasDegLe_var u) (MPoly.hasDegLe_var v)))
  refine ⟨{
    squares := [(eighth, q)]
    squares_valid := by
      intro p hp
      cases hp with
      | head => exact ⟨Q.invNat_nonneg 8 (by omega), hdeg_q⟩
      | tail _ h => cases h
    idealTerms := [(hU, boolAxiom n u), (hV, boolAxiom n v), (hW, boolAxiom n w)]
    idealTerms_valid := by
      intro p hp
      cases hp with
      | head => exact ⟨boolAxiom_mem n u, 2, 2, by omega, hdeg_hU, hasDegLe_boolAxiom n u⟩
      | tail _ hp =>
        cases hp with
        | head => exact ⟨boolAxiom_mem n v, 2, 2, by omega, hdeg_hV, hasDegLe_boolAxiom n v⟩
        | tail _ hp =>
          cases hp with
          | head => exact ⟨boolAxiom_mem n w, 2, 2, by omega, hdeg_hW, hasDegLe_boolAxiom n w⟩
          | tail _ h => cases h
    identity := by
      simp only [sumSquares, sumIdeal, QAlg.add_zero]
      exact triple_alg_identity U V W
  }⟩

theorem cutStep_subadd_sos (n : Nat) (hn : 0 < n) (a b : Nat) :
    HasSoSProof n 4 (balancedBoolAxioms n)
      (QAlg.sub (QAlg.add (cutStep n hn a) (cutStep n hn b)) (cutStep n hn (a + b))) := by
  have hSum : HasSoSProof n 4 (balancedBoolAxioms n)
      (QAlg.sumRange n (fun i =>
        QAlg.sub (QAlg.add (cutEdge n (shiftIdx n hn i 0) (shiftIdx n hn i a))
                           (cutEdge n (shiftIdx n hn i a) (shiftIdx n hn i (a + b))))
                 (cutEdge n (shiftIdx n hn i 0) (shiftIdx n hn i (a + b))))) :=
    sos_sumRange n _ (fun i _ => triple_sos n (shiftIdx n hn i 0) (shiftIdx n hn i a) (shiftIdx n hn i (a + b)))
  apply sos_congr _ hSum
  -- Rearrange sum of (e1 + e2 - e3) = sum e1 + sum e2 - sum e3, and shift sum e2 by a
  have hSplit : ∀ (m : Nat) (f g h : Nat → MPoly n),
      QAlg.sumRange m (fun i => QAlg.sub (QAlg.add (f i) (g i)) (h i))
      = QAlg.sub (QAlg.add (QAlg.sumRange m f) (QAlg.sumRange m g)) (QAlg.sumRange m h) := by
    intro m f g h
    induction m with
    | zero =>
      simp only [QAlg.sumRange, QAlg.zero_add, QAlg.sub, QAlg.neg_zero]
    | succ k ih =>
      simp only [QAlg.sumRange]
      rw [ih]
      show QAlg.add (QAlg.add (QAlg.add (QAlg.sumRange k f) (QAlg.sumRange k g)) (QAlg.neg (QAlg.sumRange k h)))
                    (QAlg.add (QAlg.add (f k) (g k)) (QAlg.neg (h k)))
          = QAlg.add (QAlg.add (QAlg.add (QAlg.sumRange k f) (f k)) (QAlg.add (QAlg.sumRange k g) (g k)))
                     (QAlg.neg (QAlg.add (QAlg.sumRange k h) (h k)))
      rw [QAlg.neg_add]
      ac_rfl
  rw [hSplit n]
  have hShift : QAlg.sumRange n (fun i => cutEdge n (shiftIdx n hn i a) (shiftIdx n hn i (a + b)))
      = cutStep n hn b := by
    unfold cutStep
    have h1 : QAlg.sumRange n (fun i => cutEdge n (shiftIdx n hn i a) (shiftIdx n hn i (a + b)))
        = QAlg.sumRange n (fun i => cutEdge n (shiftIdx n hn ((i + a) % n) 0) (shiftIdx n hn ((i + a) % n) b)) := by
      apply QAlg.sumRange_congr
      intro i _
      congr 1
      · apply Fin.ext; simp [shiftIdx]
      · apply Fin.ext
        show (i + (a + b)) % n = ((i + a) % n + b) % n
        rw [Nat.add_mod ((i + a) % n) b n, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [h1, sumRange_cyclic_shift n hn a (fun j => cutEdge n (shiftIdx n hn j 0) (shiftIdx n hn j b))]
    apply QAlg.sumRange_congr
    intro i _
    congr 1
    · apply Fin.ext; simp [shiftIdx]
    · apply Fin.ext
      show (i % n + b) % n = (i + b) % n
      rw [Nat.add_mod (i % n) b n, Nat.mod_mod, ← Nat.add_mod]
  rw [hShift]
  rfl

/-! ## Section 6: Universal Degree-4 SoS Subadditivity Bound -/

/-- Rational coefficient `2r / (Delta * (Delta + 1))`. -/
def univCoeff (Delta r : Nat) (hDelta : 1 ≤ Delta) : Q :=
  Q.ofNat (2 * r) * Q.invNat (Delta * (Delta + 1)) (Nat.mul_pos (by omega) (by omega))

theorem q_ofNat_div_cancel (k a d : Nat) (hk : 0 < k) (hd : 0 < d) :
    Q.invNat k hk * (Q.ofNat (k * a) * Q.invNat d hd) = Q.ofNat a * Q.invNat d hd := by
  rw [Q.ofNat_mul, ← Q.mul_assoc, ← Q.mul_assoc, Q.invNat_mul_ofNat k hk, Q.one_mul]

private def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => natSum k f + f k

theorem sumRange_smul_nat {R : Type} [QAlg R] (k : Nat) (f : Nat → Nat) (c : Q) (a : R) :
    QAlg.sumRange k (fun i => QAlg.smul (Q.ofNat (f i) * c) a)
    = QAlg.smul (Q.ofNat (natSum k f) * c) a := by
  induction k with
  | zero =>
    simp only [QAlg.sumRange, natSum]
    change QAlg.zero = QAlg.smul ((0 : Q) * c) a
    rw [Q.zero_mul, QAlg.zero_smul]
  | succ k ih =>
    simp only [QAlg.sumRange, natSum, ih]
    rw [← QAlg.add_smul, ← Q.right_distrib, ← Q.ofNat_add]

private theorem natSum_linear_desc (k base : Nat) (h : k ≤ base) :
    natSum k (fun j => 2 * (base - (j + 1))) = k * (2 * base - k - 1) := by
  induction k with
  | zero => simp [natSum]
  | succ k ih =>
    simp only [natSum, ih (by omega)]
    have h1 : 2 * base - k - 1 = (2 * base - (k + 1) - 1) + 1 := by omega
    have h2 : 2 * (base - (k + 1)) = 2 * base - 2 * k - 2 := by omega
    have h3 : (k + 1) * (2 * base - (k + 1) - 1) = k * (2 * base - (k + 1) - 1) + (2 * base - (k + 1) - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have h4 : k * (2 * base - k - 1) = k * (2 * base - (k + 1) - 1) + k := by
      rw [h1, Nat.mul_add, Nat.mul_one]
    omega

private theorem natSum_id (k : Nat) :
    natSum k (fun j => 2 * (j + 1)) = k * (k + 1) := by
  induction k with
  | zero => simp [natSum]
  | succ k ih =>
    simp only [natSum, ih]
    have h1 : (k + 1) * (k + 1 + 1) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
    rw [h1, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]

theorem sumRange_sub_cancel_mid {R : Type} [QAlg R] (k : Nat) (f g h : Nat → R) :
    QAlg.sumRange k (fun j => QAlg.add (QAlg.sub (QAlg.add (f j) (g j)) (h j)) (QAlg.sub (QAlg.zero : R) (g j)))
    = QAlg.sumRange k (fun j => QAlg.sub (f j) (h j)) := by
  apply QAlg.sumRange_congr
  intro j _
  show QAlg.add (QAlg.add (QAlg.add (f j) (g j)) (QAlg.neg (h j))) (QAlg.add QAlg.zero (QAlg.neg (g j)))
     = QAlg.add (f j) (QAlg.neg (h j))
  rw [QAlg.zero_add]
  calc QAlg.add (QAlg.add (QAlg.add (f j) (g j)) (QAlg.neg (h j))) (QAlg.neg (g j))
      = QAlg.add (QAlg.add (g j) (QAlg.neg (g j))) (QAlg.add (f j) (QAlg.neg (h j))) := by ac_rfl
    _ = QAlg.add (f j) (QAlg.neg (h j)) := by rw [QAlg.add_neg_cancel, QAlg.zero_add]

/--
  **Universal Subadditivity Lemma (Degree-4 SoS):**
  For every even `n = 2m`, every `Delta ≥ 1`, and every `r ≥ Delta`,
  there is a degree-4 Sum-of-Squares proof of
    `(2r / (Delta * (Delta + 1))) * cutPoly m Delta - cutStep (2m) r ≥ 0`.
-/
theorem universal_cutStep_sos (m Delta : Nat) (hm : 0 < m) (hDelta : 1 ≤ Delta) :
    ∀ r, Delta ≤ r →
      HasSoSProof (2 * m) 4 (balancedBoolAxioms (2 * m))
        (QAlg.sub (QAlg.smul (univCoeff Delta r hDelta) (cutPoly m Delta hm))
                  (cutStep (2 * m) (by omega) r)) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    let n := 2 * m
    have hn : 0 < n := by omega
    let S := cutPoly m Delta hm
    let D := Delta * (Delta + 1)
    have hD : 0 < D := Nat.mul_pos (by omega) (by omega)
    let invD := Q.invNat D hD
    by_cases hEq : r = Delta
    · -- Base case: r = Delta
      subst r
      have hSum : HasSoSProof n 4 (balancedBoolAxioms n)
          (QAlg.sumRange (Delta - 1) (fun j =>
            QAlg.sub (QAlg.add (cutStep n hn (j + 1)) (cutStep n hn (Delta - 1 - j)))
                     (cutStep n hn Delta))) := by
        apply sos_sumRange
        intro j hj
        have hadd : (j + 1) + (Delta - 1 - j) = Delta := by omega
        have hsub := cutStep_subadd_sos n hn (j + 1) (Delta - 1 - j)
        rw [hadd] at hsub
        exact hsub
      have hScaled := sos_smul (Q.invNat_nonneg (Delta + 1) (by omega)) hSum
      apply sos_congr _ hScaled
      -- Show (1/(Delta+1)) * sum_{j=0}^{Delta-2} (c_{j+1} + c_{Delta-1-j} - c_Delta) = (2/(Delta+1)) S - c_Delta
      have hSplit : ∀ (k : Nat) (f g h : Nat → MPoly n),
          QAlg.sumRange k (fun i => QAlg.sub (QAlg.add (f i) (g i)) (h i))
          = QAlg.sub (QAlg.add (QAlg.sumRange k f) (QAlg.sumRange k g)) (QAlg.sumRange k h) := by
        intro k f g h
        induction k with
        | zero => simp only [QAlg.sumRange, QAlg.zero_add, QAlg.sub, QAlg.neg_zero]
        | succ k ihk =>
          simp only [QAlg.sumRange, ihk]
          show QAlg.add (QAlg.add (QAlg.add (QAlg.sumRange k f) (QAlg.sumRange k g)) (QAlg.neg (QAlg.sumRange k h)))
                        (QAlg.add (QAlg.add (f k) (g k)) (QAlg.neg (h k)))
              = QAlg.add (QAlg.add (QAlg.add (QAlg.sumRange k f) (f k)) (QAlg.add (QAlg.sumRange k g) (g k)))
                         (QAlg.neg (QAlg.add (QAlg.sumRange k h) (h k)))
          rw [QAlg.neg_add]; ac_rfl
      rw [hSplit]
      have hRev : QAlg.sumRange (Delta - 1) (fun j => cutStep n hn (Delta - 1 - j))
          = QAlg.sumRange (Delta - 1) (fun j => cutStep n hn (j + 1)) := by
        have hr1 := QAlg.sumRange_rev (Delta - 1) (fun j => cutStep n hn (j + 1))
        rw [← hr1]
        apply QAlg.sumRange_congr
        intro j hj
        congr 1
        omega
      rw [hRev, QAlg.sumRange_const]
      let S' := QAlg.sumRange (Delta - 1) (fun j => cutStep n hn (j + 1))
      have hS_eq : S = QAlg.add S' (cutStep n hn Delta) := by
        show QAlg.sumRange Delta (fun j => cutStep n hn (j + 1)) = _
        have hd_eq : Delta = (Delta - 1) + 1 := by omega
        conv => lhs; rw [hd_eq]
        simp only [QAlg.sumRange]
        congr 2
        omega
      have hTwo : QAlg.add S' S' = QAlg.smul (Q.ofNat 2) S' := by
        rw [show Q.ofNat 2 = 1 + 1 from Q.ofNat_add 1 1, QAlg.add_smul, QAlg.one_smul]
      have hInner : QAlg.sub (QAlg.add S' S') (QAlg.smul (Q.ofNat (Delta - 1)) (cutStep n hn Delta))
          = QAlg.sub (QAlg.smul (Q.ofNat 2) S) (QAlg.smul (Q.ofNat (Delta + 1)) (cutStep n hn Delta)) := by
        rw [hTwo, hS_eq, QAlg.smul_add]
        have hD1 : Q.ofNat (Delta + 1) = Q.ofNat 2 + Q.ofNat (Delta - 1) := by
          have : Delta + 1 = 2 + (Delta - 1) := by omega
          rw [this, Q.ofNat_add]
        rw [hD1, QAlg.add_smul]
        show QAlg.add (QAlg.smul (Q.ofNat 2) S') (QAlg.neg (QAlg.smul (Q.ofNat (Delta - 1)) (cutStep n hn Delta)))
           = QAlg.add (QAlg.add (QAlg.smul (Q.ofNat 2) S') (QAlg.smul (Q.ofNat 2) (cutStep n hn Delta)))
                      (QAlg.neg (QAlg.add (QAlg.smul (Q.ofNat 2) (cutStep n hn Delta)) (QAlg.smul (Q.ofNat (Delta - 1)) (cutStep n hn Delta))))
        rw [QAlg.neg_add]
        calc QAlg.add (QAlg.smul (Q.ofNat 2) S') (QAlg.neg (QAlg.smul (Q.ofNat (Delta - 1)) (cutStep n hn Delta)))
            = QAlg.add (QAlg.add (QAlg.smul (Q.ofNat 2) (cutStep n hn Delta)) (QAlg.neg (QAlg.smul (Q.ofNat 2) (cutStep n hn Delta))))
                       (QAlg.add (QAlg.smul (Q.ofNat 2) S') (QAlg.neg (QAlg.smul (Q.ofNat (Delta - 1)) (cutStep n hn Delta)))) := by
              rw [QAlg.add_neg_cancel, QAlg.zero_add]
          _ = _ := by ac_rfl
      rw [hInner, QAlg.smul_sub, ← QAlg.mul_smul, ← QAlg.mul_smul]
      rw [Q.invNat_mul_ofNat (Delta + 1) (by omega), QAlg.one_smul]
      congr 2
      unfold univCoeff
      have h2D : Q.ofNat (2 * Delta) * Q.invNat (Delta * (Delta + 1)) (Nat.mul_pos (by omega) (by omega))
          = Q.invNat (Delta + 1) (by omega) * Q.ofNat 2 := by
        apply Quotient.sound
        show qEquiv ⟨↑(2 * Delta) * 1, 1 * (Delta * (Delta + 1)), by omega⟩ ⟨1 * 2, (Delta + 1) * 1, by omega⟩
        unfold qEquiv
        simp only [int_ofNat_mul, Int.mul_one, Int.one_mul]
        change (2 : Int) * ↑Delta * (↑(Delta + 1) * (1 : Int)) = 2 * ((1 : Int) * (↑Delta * ↑(Delta + 1)))
        simp only [Int.mul_one, Int.one_mul]
        ac_rfl
      exact h2D.symm
    · by_cases hMid : r < 2 * Delta
      · -- Middle case: Delta < r < 2 * Delta
        let s := r - Delta
        have hs1 : 1 ≤ s := by omega
        have hs2 : s < Delta := by omega
        -- Sum A: for j = 0 .. s-2 (s-1 terms), combine subadd(j+1, r-(j+1)) with IH(r-(j+1))
        have hSumA : HasSoSProof n 4 (balancedBoolAxioms n)
            (QAlg.sumRange (s - 1) (fun j =>
              QAlg.sub (QAlg.add (cutStep n hn (j + 1))
                                 (QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S))
                       (cutStep n hn r))) := by
          apply sos_sumRange
          intro j hj
          have hadd : (j + 1) + (r - (j + 1)) = r := by omega
          have hsub := cutStep_subadd_sos n hn (j + 1) (r - (j + 1))
          rw [hadd] at hsub
          have hih := ih (r - (j + 1)) (by omega) (by omega)
          have hcomb := sos_add hsub hih
          apply sos_congr _ hcomb
          show QAlg.add (QAlg.add (QAlg.add (cutStep n hn (j + 1)) (cutStep n hn (r - (j + 1)))) (QAlg.neg (cutStep n hn r)))
                        (QAlg.add (QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S) (QAlg.neg (cutStep n hn (r - (j + 1)))))
             = QAlg.add (QAlg.add (cutStep n hn (j + 1)) (QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S)) (QAlg.neg (cutStep n hn r))
          calc QAlg.add (QAlg.add (QAlg.add (cutStep n hn (j + 1)) (cutStep n hn (r - (j + 1)))) (QAlg.neg (cutStep n hn r)))
                        (QAlg.add (QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S) (QAlg.neg (cutStep n hn (r - (j + 1)))))
              = QAlg.add (QAlg.add (cutStep n hn (r - (j + 1))) (QAlg.neg (cutStep n hn (r - (j + 1)))))
                         (QAlg.add (QAlg.add (cutStep n hn (j + 1)) (QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S)) (QAlg.neg (cutStep n hn r))) := by ac_rfl
            _ = _ := by rw [QAlg.add_neg_cancel, QAlg.zero_add]
        -- Sum B: for j = 0 .. Delta - s (Delta - s + 1 terms), subadd(s + j, Delta - j)
        have hSumB : HasSoSProof n 4 (balancedBoolAxioms n)
            (QAlg.sumRange (Delta - s + 1) (fun j =>
              QAlg.sub (QAlg.add (cutStep n hn (s + j)) (cutStep n hn (Delta - j)))
                       (cutStep n hn r))) := by
          apply sos_sumRange
          intro j hj
          have hadd : (s + j) + (Delta - j) = r := by omega
          have hsub := cutStep_subadd_sos n hn (s + j) (Delta - j)
          rw [hadd] at hsub
          exact hsub
        have hComb := sos_add (sos_smul (Q.ofNat_nonneg 2) hSumA) hSumB
        have hScaled := sos_smul (Q.invNat_nonneg (r - 1) (by omega)) hComb
        apply sos_congr _ hScaled
        -- Helper to split sum of (f + g - h)
        have hSplit : ∀ (k : Nat) (f g h : Nat → MPoly n),
            QAlg.sumRange k (fun i => QAlg.sub (QAlg.add (f i) (g i)) (h i))
            = QAlg.sub (QAlg.add (QAlg.sumRange k f) (QAlg.sumRange k g)) (QAlg.sumRange k h) := by
          intro k f g h
          induction k with
          | zero => simp only [QAlg.sumRange, QAlg.zero_add, QAlg.sub, QAlg.neg_zero]
          | succ k ihk =>
            simp only [QAlg.sumRange, ihk]
            show QAlg.add (QAlg.add (QAlg.add (QAlg.sumRange k f) (QAlg.sumRange k g)) (QAlg.neg (QAlg.sumRange k h)))
                          (QAlg.add (QAlg.add (f k) (g k)) (QAlg.neg (h k)))
                = QAlg.add (QAlg.add (QAlg.add (QAlg.sumRange k f) (f k)) (QAlg.add (QAlg.sumRange k g) (g k)))
                           (QAlg.neg (QAlg.add (QAlg.sumRange k h) (h k)))
            rw [QAlg.neg_add]; ac_rfl
        rw [hSplit (s - 1), hSplit (Delta - s + 1)]
        -- Simplify Sum B
        have hRevB : QAlg.sumRange (Delta - s + 1) (fun j => cutStep n hn (Delta - j))
            = QAlg.sumRange (Delta - s + 1) (fun j => cutStep n hn (s + j)) := by
          have hr1 := QAlg.sumRange_rev (Delta - s + 1) (fun j => cutStep n hn (s + j))
          rw [← hr1]
          apply QAlg.sumRange_congr
          intro j hj
          congr 1
          omega
        rw [hRevB, QAlg.sumRange_const, QAlg.sumRange_const]
        -- Simplify Sum A's S-coefficient sum
        have hCoeffSum : QAlg.sumRange (s - 1) (fun j => QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S)
            = QAlg.smul (Q.ofNat ((s - 1) * (2 * r - s)) * invD) S := by
          have h1 := sumRange_smul_nat (s - 1) (fun j => 2 * (r - (j + 1))) invD S
          have h2 := natSum_linear_desc (s - 1) r (by omega)
          have h3 : 2 * r - (s - 1) - 1 = 2 * r - s := by omega
          rw [h2, h3] at h1
          exact h1
        rw [hCoeffSum]
        -- Combine S_low = sum_{j<s-1} c_{j+1} and S_high = sum_{j<Delta-s+1} c_{s+j}
        let Slow := QAlg.sumRange (s - 1) (fun j => cutStep n hn (j + 1))
        let Shigh := QAlg.sumRange (Delta - s + 1) (fun j => cutStep n hn (s + j))
        have hSsplit : QAlg.add Slow Shigh = S := by
          have hDsplit : Delta = (s - 1) + (Delta - s + 1) := by omega
          show QAlg.add (QAlg.sumRange (s - 1) (fun j => cutStep n hn (j + 1)))
                        (QAlg.sumRange (Delta - s + 1) (fun j => cutStep n hn (s + j)))
             = QAlg.sumRange Delta (fun j => cutStep n hn (j + 1))
          conv => rhs; rw [hDsplit, QAlg.sumRange_split]
          congr 1
          apply QAlg.sumRange_congr
          intro j _
          congr 1
          omega
        have hTwoB : QAlg.add Shigh Shigh = QAlg.smul (Q.ofNat 2) Shigh := by
          rw [show Q.ofNat 2 = 1 + 1 from Q.ofNat_add 1 1, QAlg.add_smul, QAlg.one_smul]
        -- Combine LHS before dividing by (r - 1)
        have hCombine :
            QAlg.add
              (QAlg.smul (Q.ofNat 2)
                (QAlg.sub (QAlg.add Slow (QAlg.smul (Q.ofNat ((s - 1) * (2 * r - s)) * invD) S))
                          (QAlg.smul (Q.ofNat (s - 1)) (cutStep n hn r))))
              (QAlg.sub (QAlg.add Shigh Shigh)
                        (QAlg.smul (Q.ofNat (Delta - s + 1)) (cutStep n hn r)))
            = QAlg.sub (QAlg.smul (Q.ofNat ((r - 1) * (2 * r)) * invD) S)
                       (QAlg.smul (Q.ofNat (r - 1)) (cutStep n hn r)) := by
          rw [hTwoB, QAlg.smul_sub, QAlg.smul_add, ← QAlg.mul_smul, ← QAlg.mul_smul]
          have hGrp :
              QAlg.add
                (QAlg.sub (QAlg.add (QAlg.smul (Q.ofNat 2) Slow)
                                    (QAlg.smul (Q.ofNat 2 * (Q.ofNat ((s - 1) * (2 * r - s)) * invD)) S))
                          (QAlg.smul (Q.ofNat 2 * Q.ofNat (s - 1)) (cutStep n hn r)))
                (QAlg.sub (QAlg.smul (Q.ofNat 2) Shigh)
                          (QAlg.smul (Q.ofNat (Delta - s + 1)) (cutStep n hn r)))
              = QAlg.sub
                  (QAlg.add (QAlg.smul (Q.ofNat 2) (QAlg.add Slow Shigh))
                            (QAlg.smul (Q.ofNat 2 * (Q.ofNat ((s - 1) * (2 * r - s)) * invD)) S))
                  (QAlg.smul (Q.ofNat 2 * Q.ofNat (s - 1) + Q.ofNat (Delta - s + 1)) (cutStep n hn r)) := by
            rw [QAlg.smul_add, QAlg.add_smul]
            show QAlg.add (QAlg.add (QAlg.add (QAlg.smul (Q.ofNat 2) Slow) _) (QAlg.neg _))
                          (QAlg.add (QAlg.smul (Q.ofNat 2) Shigh) (QAlg.neg _))
               = QAlg.add (QAlg.add (QAlg.add (QAlg.smul (Q.ofNat 2) Slow) (QAlg.smul (Q.ofNat 2) Shigh)) _)
                          (QAlg.neg (QAlg.add _ _))
            rw [QAlg.neg_add]; ac_rfl
          rw [hGrp, hSsplit, ← QAlg.add_smul]
          congr 1
          · congr 1
            have h2eq : Q.ofNat 2 = Q.ofNat (2 * D) * invD := by
              rw [Q.ofNat_mul, Q.mul_assoc, Q.ofNat_mul_invNat D hD, Q.mul_one]
            conv => lhs; arg 1; rw [h2eq]
            rw [← Q.mul_assoc, ← Q.ofNat_mul, ← Q.right_distrib, ← Q.ofNat_add]
            congr 2
            have hId : 2 * (Delta * (Delta + 1)) + 2 * ((s - 1) * (2 * r - s)) = (r - 1) * (2 * r) := by
              have hr_eq : r = Delta + s := by omega
              have h2rs : 2 * r - s = 2 * Delta + s := by omega
              rw [h2rs, hr_eq]
              have hA : (s - 1) * (2 * Delta + s) + (2 * Delta + s) = s * (2 * Delta + s) := by
                have : s = (s - 1) + 1 := by omega
                conv => rhs; arg 1; rw [this]
                rw [Nat.add_mul, Nat.one_mul]
              have hB : (Delta + s - 1) * (2 * (Delta + s)) + 2 * (Delta + s) = (Delta + s) * (2 * (Delta + s)) := by
                have : Delta + s = (Delta + s - 1) + 1 := by omega
                conv => rhs; arg 1; rw [this]
                rw [Nat.add_mul, Nat.one_mul]
              have hC : 2 * (Delta * (Delta + 1)) + 2 * (s * (2 * Delta + s)) = (Delta + s) * (2 * (Delta + s)) + 2 * Delta := by
                have t1 : Delta * (Delta + 1) = Delta * Delta + Delta := by rw [Nat.mul_add, Nat.mul_one]
                have t2 : s * (2 * Delta + s) = s * (2 * Delta) + s * s := Nat.mul_add s (2 * Delta) s
                have t3 : (Delta + s) * (2 * (Delta + s)) = 2 * (Delta * Delta + 2 * (Delta * s) + s * s) := by
                  have e1 : (Delta + s) * (Delta + s) = Delta * Delta + 2 * (Delta * s) + s * s := by
                    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm s Delta]
                    omega
                  calc (Delta + s) * (2 * (Delta + s))
                      = 2 * ((Delta + s) * (Delta + s)) := by rw [← Nat.mul_assoc, Nat.mul_comm (Delta + s) 2, Nat.mul_assoc]
                    _ = 2 * (Delta * Delta + 2 * (Delta * s) + s * s) := by rw [e1]
                have t4 : s * (2 * Delta) = 2 * (Delta * s) := by
                  rw [Nat.mul_comm s (2 * Delta), Nat.mul_assoc]
                rw [t1, t2, t3, t4]
                omega
              omega
            exact hId
          · congr 1
            rw [← Q.ofNat_mul, ← Q.ofNat_add]
            congr 1
            omega
        rw [hCombine, QAlg.smul_sub, ← QAlg.mul_smul, ← QAlg.mul_smul]
        rw [Q.invNat_mul_ofNat (r - 1) (by omega), QAlg.one_smul]
        rw [q_ofNat_div_cancel (r - 1) (2 * r) D (by omega) hD]
        rfl
      · -- Large case: r ≥ 2 * Delta
        have hSum : HasSoSProof n 4 (balancedBoolAxioms n)
            (QAlg.sumRange Delta (fun j =>
              QAlg.sub (QAlg.add (cutStep n hn (j + 1))
                                 (QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S))
                       (cutStep n hn r))) := by
          apply sos_sumRange
          intro j hj
          have hadd : (j + 1) + (r - (j + 1)) = r := by omega
          have hsub := cutStep_subadd_sos n hn (j + 1) (r - (j + 1))
          rw [hadd] at hsub
          have hih := ih (r - (j + 1)) (by omega) (by omega)
          have hcomb := sos_add hsub hih
          apply sos_congr _ hcomb
          show QAlg.add (QAlg.add (QAlg.add (cutStep n hn (j + 1)) (cutStep n hn (r - (j + 1)))) (QAlg.neg (cutStep n hn r)))
                        (QAlg.add (QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S) (QAlg.neg (cutStep n hn (r - (j + 1)))))
             = QAlg.add (QAlg.add (cutStep n hn (j + 1)) (QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S)) (QAlg.neg (cutStep n hn r))
          calc QAlg.add (QAlg.add (QAlg.add (cutStep n hn (j + 1)) (cutStep n hn (r - (j + 1)))) (QAlg.neg (cutStep n hn r)))
                        (QAlg.add (QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S) (QAlg.neg (cutStep n hn (r - (j + 1)))))
              = QAlg.add (QAlg.add (cutStep n hn (r - (j + 1))) (QAlg.neg (cutStep n hn (r - (j + 1)))))
                         (QAlg.add (QAlg.add (cutStep n hn (j + 1)) (QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S)) (QAlg.neg (cutStep n hn r))) := by ac_rfl
            _ = _ := by rw [QAlg.add_neg_cancel, QAlg.zero_add]
        have hScaled := sos_smul (Q.invNat_nonneg Delta (by omega)) hSum
        apply sos_congr _ hScaled
        have hSplit : ∀ (k : Nat) (f g h : Nat → MPoly n),
            QAlg.sumRange k (fun i => QAlg.sub (QAlg.add (f i) (g i)) (h i))
            = QAlg.sub (QAlg.add (QAlg.sumRange k f) (QAlg.sumRange k g)) (QAlg.sumRange k h) := by
          intro k f g h
          induction k with
          | zero => simp only [QAlg.sumRange, QAlg.zero_add, QAlg.sub, QAlg.neg_zero]
          | succ k ihk =>
            simp only [QAlg.sumRange, ihk]
            show QAlg.add (QAlg.add (QAlg.add (QAlg.sumRange k f) (QAlg.sumRange k g)) (QAlg.neg (QAlg.sumRange k h)))
                          (QAlg.add (QAlg.add (f k) (g k)) (QAlg.neg (h k)))
                = QAlg.add (QAlg.add (QAlg.add (QAlg.sumRange k f) (f k)) (QAlg.add (QAlg.sumRange k g) (g k)))
                           (QAlg.neg (QAlg.add (QAlg.sumRange k h) (h k)))
            rw [QAlg.neg_add]; ac_rfl
        rw [hSplit Delta, QAlg.sumRange_const]
        have hCoeffSum : QAlg.sumRange Delta (fun j => QAlg.smul (univCoeff Delta (r - (j + 1)) hDelta) S)
            = QAlg.smul (Q.ofNat (Delta * (2 * r - Delta - 1)) * invD) S := by
          have h1 := sumRange_smul_nat Delta (fun j => 2 * (r - (j + 1))) invD S
          rw [natSum_linear_desc Delta r (by omega)] at h1
          exact h1
        rw [hCoeffSum]
        have hSadd : QAlg.add S (QAlg.smul (Q.ofNat (Delta * (2 * r - Delta - 1)) * invD) S)
            = QAlg.smul (Q.ofNat (Delta * (2 * r)) * invD) S := by
          have h1S : S = QAlg.smul (Q.ofNat D * invD) S := by
            rw [Q.ofNat_mul_invNat D hD, QAlg.one_smul]
          conv => lhs; arg 1; rw [h1S]
          rw [← QAlg.add_smul, ← Q.right_distrib, ← Q.ofNat_add]
          congr 2
          have hId : Delta * (Delta + 1) + Delta * (2 * r - Delta - 1) = Delta * (2 * r) := by
            rw [← Nat.mul_add]
            congr 1
            omega
          exact congrArg Q.ofNat hId
        change QAlg.smul (Q.invNat Delta _) (QAlg.sub (QAlg.add S _) _) = _
        rw [hSadd, QAlg.smul_sub, ← QAlg.mul_smul, ← QAlg.mul_smul]
        rw [Q.invNat_mul_ofNat Delta (by omega), QAlg.one_smul]
        rw [q_ofNat_div_cancel Delta (2 * r) D (by omega) hD]
        rfl

/-! ## Section 7: Normalization, Main Degree-4 SoS Theorems, and Arc Optimality -/

theorem cutStep_symm (n : Nat) (hn : 0 < n) (r : Nat) (hr : r ≤ n) :
    cutStep n hn (n - r) = cutStep n hn r := by
  unfold cutStep
  have h1 : QAlg.sumRange n (fun i => cutEdge n (shiftIdx n hn i 0) (shiftIdx n hn i (n - r)))
      = QAlg.sumRange n (fun i => cutEdge n (shiftIdx n hn ((i + r) % n) 0) (shiftIdx n hn ((i + r) % n) (n - r))) := by
    rw [sumRange_cyclic_shift n hn r (fun j => cutEdge n (shiftIdx n hn j 0) (shiftIdx n hn j (n - r)))]
    apply QAlg.sumRange_congr
    intro i _
    congr 1
    · apply Fin.ext; simp [shiftIdx]
    · apply Fin.ext
      show (i + (n - r)) % n = (i % n + (n - r)) % n
      rw [Nat.add_mod (i % n), Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  apply QAlg.sumRange_congr
  intro i _
  have hEdgeComm : ∀ u v : Fin n, cutEdge n u v = cutEdge n v u := by
    intro u v; unfold cutEdge; rw [QAlg.mul_comm]
  rw [hEdgeComm]
  congr 1
  · apply Fin.ext
    show ((i + r) % n + (n - r)) % n = (i + 0) % n
    rw [Nat.add_mod ((i + r) % n), Nat.mod_mod, ← Nat.add_mod]
    have heq : i + r + (n - r) = i + n := by omega
    rw [heq, Nat.add_mod_right, Nat.add_zero]
  · apply Fin.ext
    simp [shiftIdx]

theorem cutStep_zero_eq (n : Nat) (hn : 0 < n) :
    cutStep n hn 0 = QAlg.smul (-(Q.invNat 2 (by omega)))
      (QAlg.sumRange n (fun i => if h : i < n then boolAxiom n ⟨i, h⟩ else QAlg.zero)) := by
  unfold cutStep
  rw [← QAlg.sumRange_smul]
  apply QAlg.sumRange_congr
  intro i hi
  simp only [hi, dite_true]
  have hidx : shiftIdx n hn i 0 = ⟨i, hi⟩ := by
    apply Fin.ext; simp [shiftIdx, Nat.mod_eq_of_lt hi]
  rw [hidx]
  unfold cutEdge boolAxiom
  rw [QAlg.neg_smul, ← QAlg.smul_neg]
  congr 1
  show QAlg.add QAlg.one (QAlg.neg (QAlg.mul (MPoly.var ⟨i, hi⟩) (MPoly.var ⟨i, hi⟩)))
     = QAlg.neg (QAlg.add (QAlg.mul (MPoly.var ⟨i, hi⟩) (MPoly.var ⟨i, hi⟩)) (QAlg.neg QAlg.one))
  rw [QAlg.neg_add, QAlg.neg_neg, QAlg.add_comm]

theorem sumRange_swap {R : Type} [QAlg R] (a b : Nat) (F : Nat → Nat → R) :
    QAlg.sumRange a (fun i => QAlg.sumRange b (fun j => F i j))
    = QAlg.sumRange b (fun j => QAlg.sumRange a (fun i => F i j)) := by
  induction a with
  | zero =>
    simp only [QAlg.sumRange]
    exact (QAlg.sumRange_zero_fn b).symm
  | succ a ih =>
    simp only [QAlg.sumRange, ih, ← QAlg.sumRange_add]

theorem sum_all_cutStep (n : Nat) (hn : 0 < n) :
    QAlg.sumRange n (fun r => cutStep n hn r)
    = QAlg.sub (QAlg.smul (Q.ofNat (n * n) * Q.invNat 2 (by omega)) QAlg.one)
               (QAlg.smul (Q.invNat 2 (by omega)) (QAlg.mul (sumVar n) (sumVar n))) := by
  unfold cutStep
  rw [sumRange_swap]
  have hInner : ∀ (i : Nat) (hi : i < n),
      QAlg.sumRange n (fun r => cutEdge n (shiftIdx n hn i 0) (shiftIdx n hn i r))
      = QAlg.smul (Q.invNat 2 (by omega))
          (QAlg.sub (QAlg.smul (Q.ofNat n) QAlg.one) (QAlg.mul (MPoly.var ⟨i, hi⟩) (sumVar n))) := by
    intro i hi
    have hidx0 : shiftIdx n hn i 0 = ⟨i, hi⟩ := by apply Fin.ext; simp [shiftIdx, Nat.mod_eq_of_lt hi]
    have h1 : QAlg.sumRange n (fun r => cutEdge n (shiftIdx n hn i 0) (shiftIdx n hn i r))
        = QAlg.sumRange n (fun r => cutEdge n ⟨i, hi⟩ (shiftIdx n hn r 0)) := by
      have hc := sumRange_cyclic_shift n hn i (fun j => cutEdge n ⟨i, hi⟩ (shiftIdx n hn j 0))
      have hL : QAlg.sumRange n (fun r => cutEdge n (shiftIdx n hn i 0) (shiftIdx n hn i r))
          = QAlg.sumRange n (fun r => cutEdge n ⟨i, hi⟩ (shiftIdx n hn ((r + i) % n) 0)) := by
        apply QAlg.sumRange_congr
        intro r _
        rw [hidx0]
        congr 1
        apply Fin.ext
        simp only [shiftIdx, Nat.add_zero, Nat.mod_mod, Nat.add_comm]
      rw [hL, hc]
      apply QAlg.sumRange_congr
      intro r _
      congr 1
      apply Fin.ext; simp [shiftIdx]
    rw [h1]
    unfold cutEdge
    rw [QAlg.sumRange_smul]
    congr 1
    have hSub : ∀ k (f g : Nat → MPoly n),
        QAlg.sumRange k (fun r => QAlg.sub (f r) (g r))
        = QAlg.sub (QAlg.sumRange k f) (QAlg.sumRange k g) := by
      intro k f g
      induction k with
      | zero => simp only [QAlg.sumRange, QAlg.sub, QAlg.neg_zero, QAlg.zero_add]
      | succ k ihk =>
        simp only [QAlg.sumRange, ihk]
        show QAlg.add (QAlg.add (QAlg.sumRange k f) (QAlg.neg (QAlg.sumRange k g))) (QAlg.add (f k) (QAlg.neg (g k)))
           = QAlg.add (QAlg.add (QAlg.sumRange k f) (f k)) (QAlg.neg (QAlg.add (QAlg.sumRange k g) (g k)))
        rw [QAlg.neg_add]; ac_rfl
    rw [hSub, QAlg.sumRange_const, QAlg.sumRange_mul_left]
    congr 2
    unfold sumVar
    apply QAlg.sumRange_congr
    intro r hr
    simp only [hr, dite_true]
    congr 1
    apply Fin.ext; simp [shiftIdx, Nat.mod_eq_of_lt hr]
  have h2 : QAlg.sumRange n (fun i => QAlg.sumRange n (fun r => cutEdge n (shiftIdx n hn i 0) (shiftIdx n hn i r)))
      = QAlg.sumRange n (fun i => QAlg.smul (Q.invNat 2 (by omega))
          (QAlg.sub (QAlg.smul (Q.ofNat n) QAlg.one)
                    (QAlg.mul (if h : i < n then MPoly.var ⟨i, h⟩ else QAlg.zero) (sumVar n)))) := by
    apply QAlg.sumRange_congr
    intro i hi
    simp only [hi, dite_true]
    exact hInner i hi
  rw [h2, QAlg.sumRange_smul]
  have hSub : ∀ k (f g : Nat → MPoly n),
      QAlg.sumRange k (fun r => QAlg.sub (f r) (g r))
      = QAlg.sub (QAlg.sumRange k f) (QAlg.sumRange k g) := by
    intro k f g
    induction k with
    | zero => simp only [QAlg.sumRange, QAlg.sub, QAlg.neg_zero, QAlg.zero_add]
    | succ k ihk =>
      simp only [QAlg.sumRange, ihk]
      show QAlg.add (QAlg.add (QAlg.sumRange k f) (QAlg.neg (QAlg.sumRange k g))) (QAlg.add (f k) (QAlg.neg (g k)))
         = QAlg.add (QAlg.add (QAlg.sumRange k f) (f k)) (QAlg.neg (QAlg.add (QAlg.sumRange k g) (g k)))
      rw [QAlg.neg_add]; ac_rfl
  rw [hSub, QAlg.sumRange_const, QAlg.sumRange_mul_right, QAlg.smul_sub]
  congr 1
  rw [← QAlg.mul_smul, ← QAlg.mul_smul]
  congr 1
  calc Q.invNat 2 (by omega) * Q.ofNat n * Q.ofNat n
      = Q.invNat 2 (by omega) * (Q.ofNat n * Q.ofNat n) := Q.mul_assoc _ _ _
    _ = (Q.ofNat n * Q.ofNat n) * Q.invNat 2 (by omega) := Q.mul_comm _ _
    _ = Q.ofNat (n * n) * Q.invNat 2 (by omega) := by rw [Q.ofNat_mul]

theorem smul_one_eq_const {n : Nat} (c : Q) : QAlg.smul c (QAlg.one : MPoly n) = MPoly.const c := by
  induction n with
  | zero => exact Q.mul_one c
  | succ n ih =>
    funext k
    show QAlg.smul c (if k = 0 then (QAlg.one : MPoly n) else QAlg.zero)
       = (if k = 0 then MPoly.const c else QAlg.zero)
    by_cases hk : k = 0
    · subst hk; simp [ih]
    · simp [hk, QAlg.smul_zero]

theorem balanced_norm_sos (m : Nat) (hm : 0 < m) :
    let n := 2 * m
    let hn : 0 < n := by omega
    HasSoSProof n 4 (balancedBoolAxioms n)
      (QAlg.sub
        (QAlg.add (QAlg.smul (Q.ofNat 2) (QAlg.sumRange (m - 1) (fun j => cutStep n hn (j + 1))))
                  (cutStep n hn m))
        (MPoly.const (Q.ofNat (2 * m * m)))) := by
  intro n hn
  -- Pure ideal proof: LHS = (-1/2) * sumVar * sumVar + (1/2) * sum_i (x_i^2 - 1)
  have hBoolSum : HasSoSProof n 4 (balancedBoolAxioms n)
      (QAlg.sumRange n (fun i =>
        QAlg.smul (Q.invNat 2 (by omega)) (if h : i < n then boolAxiom n ⟨i, h⟩ else QAlg.zero))) := by
    apply sos_sumRange
    intro i hi
    simp only [hi, dite_true]
    refine ⟨{
      squares := []
      squares_valid := by intro p hp; cases hp
      idealTerms := [(MPoly.const (Q.invNat 2 (by omega)), boolAxiom n ⟨i, hi⟩)]
      idealTerms_valid := by
        intro p hp
        cases hp with
        | head => exact ⟨boolAxiom_mem n ⟨i, hi⟩, 0, 2, by omega, MPoly.hasDegLe_const 0 _, hasDegLe_boolAxiom n ⟨i, hi⟩⟩
        | tail _ h => cases h
      identity := by
        simp only [sumSquares, sumIdeal, QAlg.zero_add, QAlg.add_zero]
        rw [← smul_one_eq_const, ← QAlg.smul_mul_assoc, QAlg.one_mul]
    }⟩
  have hBalSq : HasSoSProof n 4 (balancedBoolAxioms n)
      (QAlg.smul (-(Q.invNat 2 (by omega))) (QAlg.mul (sumVar n) (sumVar n))) := by
    refine ⟨{
      squares := []
      squares_valid := by intro p hp; cases hp
      idealTerms := [(QAlg.smul (-(Q.invNat 2 (by omega))) (sumVar n), sumVar n)]
      idealTerms_valid := by
        intro p hp
        cases hp with
        | head => exact ⟨sumVar_mem n, 1, 1, by omega, MPoly.hasDegLe_smul _ (hasDegLe_sumVar n), hasDegLe_sumVar n⟩
        | tail _ h => cases h
      identity := by
        simp only [sumSquares, sumIdeal, QAlg.zero_add, QAlg.add_zero]
        exact QAlg.smul_mul_assoc _ _ _
    }⟩
  have hComb := sos_add hBalSq hBoolSum
  apply sos_congr _ hComb
  -- Prove the exact polynomial identity:
  -- 2 * sum_{r=1}^{m-1} c_r + c_m - 2*m^2 = (-1/2) (sumVar)^2 + (1/2) sum (x_i^2 - 1)
  have hAll := sum_all_cutStep n hn
  -- Split sumRange (2*m) into r=0, r=1..m-1, r=m, r=m+1..2m-1
  have hSplitAll : QAlg.sumRange n (fun r => cutStep n hn r)
      = QAlg.add (cutStep n hn 0)
          (QAlg.add (QAlg.smul (Q.ofNat 2) (QAlg.sumRange (m - 1) (fun j => cutStep n hn (j + 1))))
                    (cutStep n hn m)) := by
    have hn_eq : n = 1 + ((m - 1) + (1 + (m - 1))) := by omega
    rw [QAlg.sumRange_split_eq hn_eq, QAlg.sumRange_split (m - 1), QAlg.sumRange_split 1]
    simp only [QAlg.sumRange, QAlg.zero_add, Nat.add_zero]
    have hMid : cutStep n hn (1 + (m - 1)) = cutStep n hn m := by congr 1; omega
    have hHigh : QAlg.sumRange (m - 1) (fun i => cutStep n hn (1 + (m - 1 + (1 + i))))
        = QAlg.sumRange (m - 1) (fun j => cutStep n hn (j + 1)) := by
      have hr := QAlg.sumRange_rev (m - 1) (fun j => cutStep n hn (j + 1))
      rw [← hr]
      apply QAlg.sumRange_congr
      intro i hi
      have h1 : 1 + (m - 1 + (1 + i)) = n - (m - 1 - 1 - i + 1) := by omega
      rw [h1]
      exact cutStep_symm n hn (m - 1 - 1 - i + 1) (by omega)
    rw [hMid, hHigh]
    have h2 : QAlg.add (QAlg.sumRange (m - 1) (fun j => cutStep n hn (j + 1)))
                       (QAlg.sumRange (m - 1) (fun j => cutStep n hn (j + 1)))
        = QAlg.smul (Q.ofNat 2) (QAlg.sumRange (m - 1) (fun j => cutStep n hn (j + 1))) := by
      rw [show Q.ofNat 2 = 1 + 1 from Q.ofNat_add 1 1, QAlg.add_smul, QAlg.one_smul]
    have hFirst : QAlg.sumRange (m - 1) (fun i => cutStep n hn (1 + i))
        = QAlg.sumRange (m - 1) (fun j => cutStep n hn (j + 1)) := by
      apply QAlg.sumRange_congr; intro i _; congr 1; omega
    rw [hFirst, ← h2]
    ac_rfl
  rw [hSplitAll] at hAll
  have hConst : Q.ofNat (n * n) * Q.invNat 2 (by omega) = Q.ofNat (2 * m * m) := by
    have hnn : n * n = (2 * m * m) * 2 := by
      change (2 * m) * (2 * m) = (2 * m * m) * 2
      rw [← Nat.mul_assoc (2 * m) 2 m, Nat.mul_comm (2 * m) 2, Nat.mul_assoc 2 (2 * m) m, Nat.mul_comm 2 (2 * m * m)]
    rw [hnn, Q.ofNat_mul, Q.mul_assoc, Q.ofNat_mul_invNat 2 (by omega), Q.mul_one]
  rw [hConst, smul_one_eq_const] at hAll
  -- From c_0 + X = const(2m^2) - (1/2) (sumVar)^2, we get X - const(2m^2) = -(1/2)(sumVar)^2 - c_0
  let X := QAlg.add (QAlg.smul (Q.ofNat 2) (QAlg.sumRange (m - 1) (fun j => cutStep n hn (j + 1)))) (cutStep n hn m)
  have hX : QAlg.sub X (MPoly.const (Q.ofNat (2 * m * m)))
      = QAlg.add (QAlg.neg (QAlg.smul (Q.invNat 2 (by omega)) (QAlg.mul (sumVar n) (sumVar n))))
                 (QAlg.neg (cutStep n hn 0)) := by
    calc QAlg.sub X (MPoly.const (Q.ofNat (2 * m * m)))
        = QAlg.add (QAlg.add (QAlg.add (cutStep n hn 0) X) (QAlg.neg (cutStep n hn 0)))
                   (QAlg.neg (MPoly.const (Q.ofNat (2 * m * m)))) := by
          show QAlg.add X (QAlg.neg (MPoly.const (Q.ofNat (2 * m * m)))) = _
          calc QAlg.add X (QAlg.neg (MPoly.const (Q.ofNat (2 * m * m))))
              = QAlg.add (QAlg.add (cutStep n hn 0) (QAlg.neg (cutStep n hn 0)))
                         (QAlg.add X (QAlg.neg (MPoly.const (Q.ofNat (2 * m * m))))) := by
                rw [QAlg.add_neg_cancel, QAlg.zero_add]
            _ = _ := by ac_rfl
      _ = QAlg.add (QAlg.add (QAlg.sub (MPoly.const (Q.ofNat (2 * m * m)))
                                       (QAlg.smul (Q.invNat 2 (by omega)) (QAlg.mul (sumVar n) (sumVar n))))
                             (QAlg.neg (cutStep n hn 0)))
                   (QAlg.neg (MPoly.const (Q.ofNat (2 * m * m)))) := by rw [hAll]
      _ = QAlg.add (QAlg.add (MPoly.const (Q.ofNat (2 * m * m))) (QAlg.neg (MPoly.const (Q.ofNat (2 * m * m)))))
                   (QAlg.add (QAlg.neg (QAlg.smul (Q.invNat 2 (by omega)) (QAlg.mul (sumVar n) (sumVar n))))
                             (QAlg.neg (cutStep n hn 0))) := by
          show QAlg.add (QAlg.add (QAlg.add _ _) _) _ = _; ac_rfl
      _ = _ := by rw [QAlg.add_neg_cancel, QAlg.zero_add]
  rw [hX, cutStep_zero_eq n hn, QAlg.neg_smul, QAlg.neg_smul, QAlg.neg_neg, QAlg.sumRange_smul]

/--
  **Main Theorem (Barak 2014, Chapter 9, Problem 11, Question 1 — Ryan O'Donnell):**
  For EVERY even `n = 2m` and EVERY `1 ≤ Delta < m`, there is a **degree-4** Sum-of-Squares
  proof (degree strictly constant, independent of both `Delta` and `n`) that the balanced
  cut size on the cyclic distance-`Delta` graph `C_{2m}^Delta` is at least `Delta * (Delta + 1)`,
  the exact cut size of an arc of size `m = n/2`.
-/
theorem problem11_part1_degree4_sos (m Delta : Nat) (hDelta : 1 ≤ Delta) (hDm : Delta < m) :
    HasSoSProof (2 * m) 4 (balancedBoolAxioms (2 * m))
      (QAlg.sub (cutPoly m Delta (by omega)) (MPoly.const (Q.ofNat (Delta * (Delta + 1))))) := by
  have hm : 0 < m := by omega
  let n := 2 * m
  have hn : 0 < n := by omega
  let S := cutPoly m Delta hm
  let D := Delta * (Delta + 1)
  have hD : 0 < D := Nat.mul_pos (by omega) (by omega)
  let invD := Q.invNat D hD
  -- 1. Sum of universal bounds for r = Delta + 1 .. m - 1 (multiplied by 2)
  have hMidSum : HasSoSProof n 4 (balancedBoolAxioms n)
      (QAlg.smul (Q.ofNat 2) (QAlg.sumRange (m - 1 - Delta) (fun j =>
        QAlg.sub (QAlg.smul (univCoeff Delta (Delta + 1 + j) hDelta) S)
                 (cutStep n hn (Delta + 1 + j))))) := by
    apply sos_smul (Q.ofNat_nonneg 2)
    apply sos_sumRange
    intro j hj
    exact universal_cutStep_sos m Delta hm hDelta (Delta + 1 + j) (by omega)
  -- 2. Universal bound for r = m
  have hTop : HasSoSProof n 4 (balancedBoolAxioms n)
      (QAlg.sub (QAlg.smul (univCoeff Delta m hDelta) S) (cutStep n hn m)) :=
    universal_cutStep_sos m Delta hm hDelta m (by omega)
  -- 3. Balanced normalization ideal proof
  have hNorm := balanced_norm_sos m hm
  -- Combine all three and scale by D / (2 * m * m) ≥ 0
  have h2mm : 0 < 2 * m * m := Nat.mul_pos (by omega) hm
  let α := Q.ofNat D * Q.invNat (2 * m * m) h2mm
  have hα : (0 : Q) ≤ α := Q.nonneg_mul (Q.ofNat_nonneg D) (Q.invNat_nonneg (2 * m * m) h2mm)
  have hTotal := sos_smul hα (sos_add (sos_add hMidSum hTop) hNorm)
  apply sos_congr _ hTotal
  have hSubSplit : ∀ k (f g : Nat → MPoly n),
      QAlg.sumRange k (fun j => QAlg.sub (f j) (g j))
      = QAlg.sub (QAlg.sumRange k f) (QAlg.sumRange k g) := by
    intro k f g
    induction k with
    | zero => simp only [QAlg.sumRange, QAlg.sub, QAlg.neg_zero, QAlg.zero_add]
    | succ k ihk =>
      simp only [QAlg.sumRange, ihk]
      show QAlg.add (QAlg.add (QAlg.sumRange k f) (QAlg.neg (QAlg.sumRange k g))) (QAlg.add (f k) (QAlg.neg (g k)))
         = QAlg.add (QAlg.add (QAlg.sumRange k f) (f k)) (QAlg.neg (QAlg.add (QAlg.sumRange k g) (g k)))
      rw [QAlg.neg_add]; ac_rfl
  rw [hSubSplit]
  have hCutSplit : QAlg.sumRange (m - 1) (fun j => cutStep n hn (j + 1))
      = QAlg.add S (QAlg.sumRange (m - 1 - Delta) (fun j => cutStep n hn (Delta + 1 + j))) := by
    have hm_eq : m - 1 = Delta + (m - 1 - Delta) := by omega
    rw [QAlg.sumRange_split_eq hm_eq]
    congr 1
    apply QAlg.sumRange_congr
    intro j _
    congr 1
    omega
  have hMidCoeff : QAlg.sumRange (m - 1 - Delta) (fun j => QAlg.smul (univCoeff Delta (Delta + 1 + j) hDelta) S)
      = QAlg.smul (Q.ofNat ((m - 1) * m - D) * invD) S := by
    have h1 := sumRange_smul_nat (m - 1 - Delta) (fun j => 2 * (Delta + 1 + j)) invD S
    unfold univCoeff
    change QAlg.sumRange (m - 1 - Delta) (fun j => QAlg.smul (Q.ofNat (2 * (Delta + 1 + j)) * invD) S) = _
    rw [h1]
    congr 2
    have hNat : natSum (m - 1 - Delta) (fun j => 2 * (Delta + 1 + j)) + D = (m - 1) * m := by
      have hAll := natSum_id (m - 1)
      have hm_eq : m - 1 = Delta + (m - 1 - Delta) := by omega
      have hSplitNat : ∀ a b (f : Nat → Nat), natSum (a + b) f = natSum a f + natSum b (fun j => f (a + j)) := by
        intro a b f
        induction b with
        | zero => simp [natSum]
        | succ b ihb =>
          have : a + (b + 1) = (a + b) + 1 := by omega
          rw [this, natSum, natSum, ihb]
          omega
      have hEq : natSum (m - 1) (fun j => 2 * (j + 1))
          = natSum Delta (fun j => 2 * (j + 1)) + natSum (m - 1 - Delta) (fun j => 2 * (Delta + 1 + j)) := by
        conv => lhs; rw [hm_eq, hSplitNat]
        congr 1
        have hcongr : ∀ k (f g : Nat → Nat), (∀ i, i < k → f i = g i) → natSum k f = natSum k g := by
          intro k f g hfg
          induction k with
          | zero => rfl
          | succ k ihk => simp only [natSum, ihk (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg k (Nat.lt_succ_self k)]
        apply hcongr
        intro j _
        omega
      rw [hAll, natSum_id Delta] at hEq
      have hmm : (m - 1) * (m - 1 + 1) = (m - 1) * m := by congr 1; omega
      omega
    exact congrArg Q.ofNat (by omega)
  rw [hMidCoeff, hCutSplit]
  let tail := QAlg.sumRange (m - 1 - Delta) (fun j => cutStep n hn (Delta + 1 + j))
  have hCancel :
      QAlg.add
        (QAlg.add (QAlg.smul (Q.ofNat 2) (QAlg.sub (QAlg.smul (Q.ofNat ((m - 1) * m - D) * invD) S) tail))
                  (QAlg.sub (QAlg.smul (univCoeff Delta m hDelta) S) (cutStep n hn m)))
        (QAlg.sub (QAlg.add (QAlg.smul (Q.ofNat 2) (QAlg.add S tail)) (cutStep n hn m))
                  (MPoly.const (Q.ofNat (2 * m * m))))
      = QAlg.sub
          (QAlg.smul (Q.ofNat (2 * m * m) * invD) S)
          (MPoly.const (Q.ofNat (2 * m * m))) := by
    rw [QAlg.smul_sub, QAlg.smul_add, ← QAlg.mul_smul]
    have hGrp :
        QAlg.add
          (QAlg.add (QAlg.sub (QAlg.smul (Q.ofNat 2 * (Q.ofNat ((m - 1) * m - D) * invD)) S)
                              (QAlg.smul (Q.ofNat 2) tail))
                    (QAlg.sub (QAlg.smul (univCoeff Delta m hDelta) S) (cutStep n hn m)))
          (QAlg.sub (QAlg.add (QAlg.add (QAlg.smul (Q.ofNat 2) S) (QAlg.smul (Q.ofNat 2) tail)) (cutStep n hn m))
                    (MPoly.const (Q.ofNat (2 * m * m))))
        = QAlg.sub
            (QAlg.add (QAlg.smul (Q.ofNat 2) S)
                      (QAlg.add (QAlg.smul (Q.ofNat 2 * (Q.ofNat ((m - 1) * m - D) * invD)) S)
                                (QAlg.smul (univCoeff Delta m hDelta) S)))
            (MPoly.const (Q.ofNat (2 * m * m))) := by
      show QAlg.add (QAlg.add (QAlg.add _ (QAlg.neg (QAlg.smul (Q.ofNat 2) tail)))
                              (QAlg.add _ (QAlg.neg (cutStep n hn m))))
                    (QAlg.add (QAlg.add (QAlg.add _ (QAlg.smul (Q.ofNat 2) tail)) (cutStep n hn m)) (QAlg.neg _))
         = QAlg.add _ (QAlg.neg _)
      calc QAlg.add (QAlg.add (QAlg.add (QAlg.smul (Q.ofNat 2 * (Q.ofNat ((m - 1) * m - D) * invD)) S) (QAlg.neg (QAlg.smul (Q.ofNat 2) tail)))
                              (QAlg.add (QAlg.smul (univCoeff Delta m hDelta) S) (QAlg.neg (cutStep n hn m))))
                    (QAlg.add (QAlg.add (QAlg.add (QAlg.smul (Q.ofNat 2) S) (QAlg.smul (Q.ofNat 2) tail)) (cutStep n hn m))
                              (QAlg.neg (MPoly.const (Q.ofNat (2 * m * m)))))
          = QAlg.add (QAlg.add (QAlg.smul (Q.ofNat 2) tail) (QAlg.neg (QAlg.smul (Q.ofNat 2) tail)))
                     (QAlg.add (QAlg.add (cutStep n hn m) (QAlg.neg (cutStep n hn m)))
                               (QAlg.add (QAlg.add (QAlg.smul (Q.ofNat 2) S)
                                                   (QAlg.add (QAlg.smul (Q.ofNat 2 * (Q.ofNat ((m - 1) * m - D) * invD)) S)
                                                             (QAlg.smul (univCoeff Delta m hDelta) S)))
                                         (QAlg.neg (MPoly.const (Q.ofNat (2 * m * m)))))) := by ac_rfl
        _ = _ := by rw [QAlg.add_neg_cancel, QAlg.add_neg_cancel, QAlg.zero_add, QAlg.zero_add]
    rw [hGrp]
    congr 1
    rw [← QAlg.add_smul, ← QAlg.add_smul]
    congr 1
    have h2eq : Q.ofNat 2 = Q.ofNat (2 * D) * invD := by
      rw [Q.ofNat_mul, Q.mul_assoc, Q.ofNat_mul_invNat D hD, Q.mul_one]
    conv => lhs; arg 1; rw [h2eq]
    rw [← Q.mul_assoc, ← Q.ofNat_mul]
    unfold univCoeff
    rw [← Q.right_distrib, ← Q.right_distrib, ← Q.ofNat_add, ← Q.ofNat_add]
    congr 2
    have hDle : D ≤ (m - 1) * m := by
      have h1 : Delta ≤ m - 1 := by omega
      have h2 : Delta + 1 ≤ m := by omega
      exact Nat.mul_le_mul h1 h2
    have h1 : 2 * D + 2 * ((m - 1) * m - D) = 2 * ((m - 1) * m) := by omega
    have h2 : (m - 1) * m + m = m * m := by
      have : m = (m - 1) + 1 := by omega
      conv => rhs; arg 1; rw [this]
      rw [Nat.add_mul, Nat.one_mul]
    have h3 : 2 * ((m - 1) * m) + 2 * m = 2 * (m * m) := by
      rw [← Nat.mul_add, h2]
    have h4 : 2 * (m * m) = 2 * m * m := (Nat.mul_assoc 2 m m).symm
    omega
  rw [hCancel, QAlg.smul_sub, ← QAlg.mul_smul]
  have hαS : α * (Q.ofNat (2 * m * m) * invD) = 1 := by
    calc (Q.ofNat D * Q.invNat (2 * m * m) h2mm) * (Q.ofNat (2 * m * m) * invD)
        = Q.ofNat D * (Q.invNat (2 * m * m) h2mm * Q.ofNat (2 * m * m)) * invD := by
          rw [Q.mul_assoc, ← Q.mul_assoc (Q.invNat (2 * m * m) h2mm), ← Q.mul_assoc]
      _ = Q.ofNat D * 1 * invD := by rw [Q.invNat_mul_ofNat (2 * m * m) h2mm]
      _ = Q.ofNat D * invD := by rw [Q.mul_one]
      _ = 1 := Q.ofNat_mul_invNat D hD
  have hαC : QAlg.smul α (MPoly.const (Q.ofNat (2 * m * m)) : MPoly n) = MPoly.const (Q.ofNat D) := by
    rw [← smul_one_eq_const, ← smul_one_eq_const, ← QAlg.mul_smul]
    congr 1
    show (Q.ofNat D * Q.invNat (2 * m * m) h2mm) * Q.ofNat (2 * m * m) = Q.ofNat D
    rw [Q.mul_assoc, Q.invNat_mul_ofNat (2 * m * m) h2mm, Q.mul_one]
  rw [hαS, QAlg.one_smul, hαC]

/--
  **Normalized Edge Expansion Corollary (Degree-4 SoS):**
  Dividing by `2 * m * Delta` yields a degree-4 SoS proof that the edge expansion
  `Phi(S) = E(S, S^c) / (2 * Delta * (n / 2))` is at least `(Delta + 1) / (2m)`,
  matching the expansion of an arc of size `m = n / 2`.
-/
theorem problem11_part1_expansion_degree4_sos (m Delta : Nat) (hDelta : 1 ≤ Delta) (hDm : Delta < m) :
    HasSoSProof (2 * m) 4 (balancedBoolAxioms (2 * m))
      (QAlg.sub (expansionPoly m Delta (by omega) (by omega))
                (MPoly.const (Q.ofNat (Delta + 1) * Q.invNat (2 * m) (by omega)))) := by
  have hBase := problem11_part1_degree4_sos m Delta hDelta hDm
  let invDen := Q.invNat (2 * m * Delta) (Nat.mul_pos (by omega) (by omega))
  have hScaled := sos_smul (Q.invNat_nonneg (2 * m * Delta) (Nat.mul_pos (by omega) (by omega))) hBase
  apply sos_congr _ hScaled
  rw [QAlg.smul_sub]
  congr 1
  rw [← smul_one_eq_const, ← smul_one_eq_const, ← QAlg.mul_smul]
  congr 1
  have h2m_pos : 0 < 2 * m * Delta := Nat.mul_pos (by omega) (by omega)
  apply Quotient.sound
  show qEquiv ⟨1 * ↑(Delta * (Delta + 1)), (2 * m * Delta) * 1, Nat.mul_pos h2m_pos (by omega)⟩
              ⟨↑(Delta + 1) * 1, 1 * (2 * m), by omega⟩
  unfold qEquiv
  simp only [int_ofNat_mul, Int.mul_one, Int.one_mul]
  ac_rfl

/-- Soundness corollary: every balanced Boolean assignment `x ∈ {-1, +1}^{2m}` with `∑ x_i = 0`
    has cut size at least `Delta * (Delta + 1)`. -/
theorem balanced_cut_ge_arc (m Delta : Nat) (hDelta : 1 ≤ Delta) (hDm : Delta < m)
    (x : Fin (2 * m) → Q)
    (hbool : ∀ i : Fin (2 * m), x i * x i = 1)
    (hbal : QAlg.sumRange (2 * m) (fun i => if h : i < 2 * m then x ⟨i, h⟩ else 0) = 0) :
    Q.ofNat (Delta * (Delta + 1)) ≤ MPoly.evalDeg 4 x (cutPoly m Delta (by omega)) := by
  have hSoS := problem11_part1_degree4_sos m Delta hDelta hDm
  have hAx : ∀ g ∈ balancedBoolAxioms (2 * m), MPoly.evalDeg 4 x g = 0 := by
    intro g hg
    unfold balancedBoolAxioms at hg
    rcases List.mem_append.mp hg with hL | hR
    · rcases List.mem_map.mp hL with ⟨i, _, rfl⟩
      unfold boolAxiom
      rw [MPoly.evalDeg_sub, MPoly.evalDeg_one]
      have h24 : (1 + 1 : Nat) ≤ 4 := by omega
      have hmulDeg := MPoly.hasDegLe_mul (MPoly.hasDegLe_var i) (MPoly.hasDegLe_var i)
      rw [MPoly.evalDeg_mono h24 x hmulDeg, MPoly.evalDeg_mul x (MPoly.hasDegLe_var i) (MPoly.hasDegLe_var i)]
      rw [MPoly.evalDeg_var (by omega) x i, hbool i, Q.sub_eq_add_neg, Q.add_neg_cancel]
    · cases hR with
      | head =>
        unfold sumVar
        have hEvalSum : ∀ k (f : Nat → MPoly (2 * m)),
            MPoly.evalDeg 4 x (QAlg.sumRange k f) = QAlg.sumRange k (fun i => MPoly.evalDeg 4 x (f i)) := by
          intro k f
          induction k with
          | zero => exact MPoly.evalDeg_zero 4 x
          | succ k ihk =>
            change MPoly.evalDeg 4 x (QAlg.add (QAlg.sumRange k f) (f k)) = _
            rw [MPoly.evalDeg_add, ihk]; rfl
        rw [hEvalSum]
        rw [← hbal]
        apply QAlg.sumRange_congr
        intro i hi
        simp only [hi, dite_true]
        exact MPoly.evalDeg_var (by omega) x ⟨i, hi⟩
      | tail _ h => cases h
  have hNonneg := sos_sound hSoS x hAx
  rw [MPoly.evalDeg_sub, MPoly.evalDeg_const] at hNonneg
  exact Q.le_of_sub_nonneg hNonneg

/-- The arc indicator `x_i = +1` for `i < m` and `x_i = -1` for `m ≤ i < 2m`. -/
def arcAssign (m : Nat) : Fin (2 * m) → Q :=
  fun i => if i.val < m then 1 else -1

/-- Tightness: the arc `S = {0, ..., m-1}` satisfies all balanced-Boolean axioms and achieves
    the exact cut size `Delta * (Delta + 1)`. -/
theorem arc_achieves_lower_bound (m Delta : Nat) (hDelta : 1 ≤ Delta) (hDm : Delta < m) :
    (∀ i : Fin (2 * m), arcAssign m i * arcAssign m i = 1) ∧
    (QAlg.sumRange (2 * m) (fun i => if h : i < 2 * m then arcAssign m ⟨i, h⟩ else 0) = 0) ∧
    (MPoly.evalDeg 4 (arcAssign m) (cutPoly m Delta (by omega)) = Q.ofNat (Delta * (Delta + 1))) := by
  have hBool : ∀ i : Fin (2 * m), arcAssign m i * arcAssign m i = 1 := by
    intro i
    unfold arcAssign
    by_cases hi : i.val < m
    · simp [hi, Q.one_mul]
    · simp [hi, Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul]
  have hBal : QAlg.sumRange (2 * m) (fun i => if h : i < 2 * m then arcAssign m ⟨i, h⟩ else 0) = 0 := by
    have h2m : 2 * m = m + m := by omega
    rw [QAlg.sumRange_split_eq h2m]
    have hL : QAlg.sumRange m (fun i => if h : i < 2 * m then arcAssign m ⟨i, h⟩ else 0)
        = Q.ofNat m := by
      have h1 : QAlg.sumRange m (fun i => if h : i < 2 * m then arcAssign m ⟨i, h⟩ else 0)
          = QAlg.sumRange m (fun _ => (1 : Q)) := by
        apply QAlg.sumRange_congr
        intro i hi
        have hi2 : i < 2 * m := by omega
        simp only [hi2, dite_true, arcAssign, hi, ite_true]
      rw [h1, QAlg.sumRange_const]
      exact Q.mul_one (Q.ofNat m)
    have hR : QAlg.sumRange m (fun i => if h : m + i < 2 * m then arcAssign m ⟨m + i, h⟩ else 0)
        = -(Q.ofNat m) := by
      have h1 : QAlg.sumRange m (fun i => if h : m + i < 2 * m then arcAssign m ⟨m + i, h⟩ else 0)
          = QAlg.sumRange m (fun _ => (-1 : Q)) := by
        apply QAlg.sumRange_congr
        intro i hi
        have hi2 : m + i < 2 * m := by omega
        have hnot : ¬ (m + i < m) := by omega
        simp only [hi2, dite_true, arcAssign, hnot, ite_false]
      rw [h1, QAlg.sumRange_const]
      show Q.ofNat m * (-1) = -(Q.ofNat m)
      rw [Q.mul_neg, Q.mul_one]
    rw [hL, hR]
    exact Q.add_neg_cancel (Q.ofNat m)
  refine ⟨hBool, hBal, ?_⟩
  have hEvalSum : ∀ k (f : Nat → MPoly (2 * m)),
      MPoly.evalDeg 4 (arcAssign m) (QAlg.sumRange k f)
      = QAlg.sumRange k (fun i => MPoly.evalDeg 4 (arcAssign m) (f i)) := by
    intro k f
    induction k with
    | zero => exact MPoly.evalDeg_zero 4 _
    | succ k ihk =>
      change MPoly.evalDeg 4 (arcAssign m) (QAlg.add (QAlg.sumRange k f) (f k)) = _
      rw [MPoly.evalDeg_add, ihk]; rfl
  have hStep : ∀ d, 1 ≤ d → d < m →
      MPoly.evalDeg 4 (arcAssign m) (cutStep (2 * m) (by omega) d) = Q.ofNat (2 * d) := by
    intro d hd1 hdm
    unfold cutStep
    rw [hEvalSum]
    have hEdgeEval : ∀ u v : Fin (2 * m),
        MPoly.evalDeg 4 (arcAssign m) (cutEdge (2 * m) u v)
        = Q.invNat 2 (by omega) * (1 - arcAssign m u * arcAssign m v) := by
      intro u v
      unfold cutEdge
      rw [MPoly.evalDeg_smul, MPoly.evalDeg_sub, MPoly.evalDeg_one]
      have h24 : (1 + 1 : Nat) ≤ 4 := by omega
      have hmulDeg := MPoly.hasDegLe_mul (MPoly.hasDegLe_var u) (MPoly.hasDegLe_var v)
      rw [MPoly.evalDeg_mono h24 _ hmulDeg, MPoly.evalDeg_mul _ (MPoly.hasDegLe_var u) (MPoly.hasDegLe_var v)]
      rw [MPoly.evalDeg_var (by omega), MPoly.evalDeg_var (by omega)]
    have hSplit : 2 * m = ((m - d) + d) + ((m - d) + d) := by omega
    rw [QAlg.sumRange_split_eq hSplit, QAlg.sumRange_split, QAlg.sumRange_split]
    have hZero1 : QAlg.sumRange (m - d) (fun i => MPoly.evalDeg 4 (arcAssign m) (cutEdge (2 * m) (shiftIdx (2 * m) (by omega) i 0) (shiftIdx (2 * m) (by omega) i d))) = 0 := by
      refine Eq.trans ?_ (QAlg.sumRange_zero_fn (m - d))
      apply QAlg.sumRange_congr
      intro i hi
      rw [hEdgeEval]
      have h1 : (shiftIdx (2 * m) (by omega) i 0).val < m := by
        simp only [shiftIdx, Nat.add_zero]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : (shiftIdx (2 * m) (by omega) i d).val < m := by
        simp only [shiftIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [arcAssign, h1, h2, ite_true, Q.one_mul, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.mul_zero]
      rfl
    have hOne1 : QAlg.sumRange d (fun i => MPoly.evalDeg 4 (arcAssign m) (cutEdge (2 * m) (shiftIdx (2 * m) (by omega) (m - d + i) 0) (shiftIdx (2 * m) (by omega) (m - d + i) d))) = Q.ofNat d := by
      have h1 : QAlg.sumRange d (fun i => MPoly.evalDeg 4 (arcAssign m) (cutEdge (2 * m) (shiftIdx (2 * m) (by omega) (m - d + i) 0) (shiftIdx (2 * m) (by omega) (m - d + i) d)))
          = QAlg.sumRange d (fun _ => (1 : Q)) := by
        apply QAlg.sumRange_congr
        intro i hi
        rw [hEdgeEval]
        have hu : (shiftIdx (2 * m) (by omega) (m - d + i) 0).val < m := by simp [shiftIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hv : ¬ (shiftIdx (2 * m) (by omega) (m - d + i) d).val < m := by simp [shiftIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [arcAssign, hu, hv, ite_true, ite_false, Q.one_mul, Q.sub_eq_add_neg, Q.neg_neg]
        show Q.invNat 2 (by omega) * (Q.ofNat 1 + Q.ofNat 1) = 1
        rw [← Q.ofNat_add 1 1]
        exact Q.invNat_mul_ofNat 2 (by omega)
      rw [h1, QAlg.sumRange_const]
      exact Q.mul_one (Q.ofNat d)
    have hZero2 : QAlg.sumRange (m - d) (fun i => MPoly.evalDeg 4 (arcAssign m) (cutEdge (2 * m) (shiftIdx (2 * m) (by omega) (m - d + d + i) 0) (shiftIdx (2 * m) (by omega) (m - d + d + i) d))) = 0 := by
      refine Eq.trans ?_ (QAlg.sumRange_zero_fn (m - d))
      apply QAlg.sumRange_congr
      intro i hi
      rw [hEdgeEval]
      have hu : ¬ (shiftIdx (2 * m) (by omega) (m - d + d + i) 0).val < m := by simp [shiftIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hv : ¬ (shiftIdx (2 * m) (by omega) (m - d + d + i) d).val < m := by simp [shiftIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [arcAssign, hu, hv, ite_false, Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.mul_zero]
      rfl
    have hOne2 : QAlg.sumRange d (fun i => MPoly.evalDeg 4 (arcAssign m) (cutEdge (2 * m) (shiftIdx (2 * m) (by omega) (m - d + d + (m - d + i)) 0) (shiftIdx (2 * m) (by omega) (m - d + d + (m - d + i)) d))) = Q.ofNat d := by
      have h1 : QAlg.sumRange d (fun i => MPoly.evalDeg 4 (arcAssign m) (cutEdge (2 * m) (shiftIdx (2 * m) (by omega) (m - d + d + (m - d + i)) 0) (shiftIdx (2 * m) (by omega) (m - d + d + (m - d + i)) d)))
          = QAlg.sumRange d (fun _ => (1 : Q)) := by
        apply QAlg.sumRange_congr
        intro i hi
        rw [hEdgeEval]
        have hu : ¬ (shiftIdx (2 * m) (by omega) (m - d + d + (m - d + i)) 0).val < m := by
          simp [shiftIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hv : (shiftIdx (2 * m) (by omega) (m - d + d + (m - d + i)) d).val < m := by
          simp only [shiftIdx]
          have hmod : (m - d + d + (m - d + i) + d) % (2 * m) = i := by
            have heq : m - d + d + (m - d + i) + d = 2 * m + i := by omega
            rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
        simp only [arcAssign, hu, hv, ite_true, ite_false, Q.mul_one, Q.sub_eq_add_neg, Q.neg_neg]
        show Q.invNat 2 (by omega) * (Q.ofNat 1 + Q.ofNat 1) = 1
        rw [← Q.ofNat_add 1 1]
        exact Q.invNat_mul_ofNat 2 (by omega)
      rw [h1, QAlg.sumRange_const]
      exact Q.mul_one (Q.ofNat d)
    rw [hZero1, hOne1, hZero2, hOne2]
    change (0 + Q.ofNat d) + (0 + Q.ofNat d) = Q.ofNat (2 * d)
    rw [Q.zero_add, ← Q.ofNat_add]
    congr 1; omega
  unfold cutPoly
  rw [hEvalSum]
  have hSumEq : QAlg.sumRange Delta (fun j => MPoly.evalDeg 4 (arcAssign m) (cutStep (2 * m) (by omega) (j + 1)))
      = QAlg.sumRange Delta (fun j => Q.ofNat (2 * (j + 1))) := by
    apply QAlg.sumRange_congr
    intro j hj
    exact hStep (j + 1) (by omega) (by omega)
  rw [hSumEq]
  have hNatSum : QAlg.sumRange Delta (fun j => Q.ofNat (2 * (j + 1)))
      = Q.ofNat (natSum Delta (fun j => 2 * (j + 1))) := by
    have h1 := sumRange_smul_nat Delta (fun j => 2 * (j + 1)) (1 : Q) (1 : Q)
    have hL : QAlg.sumRange Delta (fun j => QAlg.smul (Q.ofNat (2 * (j + 1)) * 1) (1 : Q))
        = QAlg.sumRange Delta (fun j => Q.ofNat (2 * (j + 1))) := by
      apply QAlg.sumRange_congr; intro j _; show Q.ofNat (2 * (j + 1)) * 1 * 1 = _; rw [Q.mul_one, Q.mul_one]
    rw [hL] at h1
    rw [h1]
    show Q.ofNat (natSum Delta (fun j => 2 * (j + 1))) * 1 * 1 = _
    rw [Q.mul_one, Q.mul_one]
  rw [hNatSum, natSum_id]

end SoSCycleIsoperimetry

#print axioms SoSCycleIsoperimetry.problem11_part1_degree4_sos
#print axioms SoSCycleIsoperimetry.problem11_part1_expansion_degree4_sos
#print axioms SoSCycleIsoperimetry.balanced_cut_ge_arc
#print axioms SoSCycleIsoperimetry.arc_achieves_lower_bound
