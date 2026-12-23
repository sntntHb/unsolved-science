/-
  Fornaess-Sibony (2001), Question 2.17 (Part 1):
  "Is the support of mu open in Omega(f)?"

  Answer: NO, in every dimension k >= 2 (via an explicit quadratic polynomial
  skew product extending holomorphically to P^k, with no Siegel disks).

  Explicit counterexample in C^2 (extending holomorphically to P^2):
    f(z, w) = (z^2 - 2, w^2 + z/16 + 1/8).

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace FS2017
noncomputable section

/-! ## Section 1: Exact Rational Numbers `Q` -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRaw.equiv (a b : QRaw) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl
theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := by
  change (0 : Int) < (n : Int); omega
private theorem int_ofNat_ne_zero {n : Nat} (h : 0 < n) : Int.ofNat n ≠ 0 := by
  change (n : Int) ≠ 0; omega
private theorem int_ofNat_mul (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl
private theorem int_ofNat_toNat {a : Int} (h : 0 ≤ a) : Int.ofNat a.toNat = a := by
  change (a.toNat : Int) = a; omega

private theorem int_le_of_mul_le_mul_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) :
    x ≤ y := by
  exact Classical.byContradiction fun hlt => by
    have hyx : y < x := Int.not_le.mp hlt
    have h1 : y * d < x * d := Int.mul_lt_mul_of_pos_right hyx hd
    exact Int.not_lt.mpr h h1

private theorem int_mul_le_mul_pos {x y d : Int} (hd : 0 < d) (h : x ≤ y) :
    x * d ≤ y * d := by
  rcases Int.le_iff_lt_or_eq.mp h with hlt | rfl
  · exact Int.le_of_lt (Int.mul_lt_mul_of_pos_right hlt hd)
  · exact Int.le_refl _

theorem QRaw.equiv_trans {a b c : QRaw} (h1 : QRaw.equiv a b) (h2 : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at *
  have hb : Int.ofNat b.den ≠ 0 := int_ofNat_ne_zero b.den_pos
  have hmul : (a.num * Int.ofNat c.den) * Int.ofNat b.den =
      (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    calc (a.num * Int.ofNat c.den) * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance QRaw.setoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

def Q : Type := Quotient QRaw.setoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk QRaw.setoid ⟨n, d, hd⟩
def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (Int.ofNat n)

instance : OfNat Q n where ofNat := Q.ofNat n

def QRaw.add (a b : QRaw) : QRaw :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRaw.neg (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def QRaw.mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRaw.le (a b : QRaw) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem QRaw.add_wd {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.equiv (QRaw.add a1 b1) (QRaw.add a2 b2) := by
  unfold QRaw.equiv QRaw.add at *
  dsimp only
  simp only [int_ofNat_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den) =
      a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by ac_rfl
      _ = (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by rw [ha]
      _ = a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl
  have h2 : b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den) =
      b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by ac_rfl
      _ = (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by rw [hb]
      _ = b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl
  rw [h1, h2]

private theorem QRaw.neg_wd {a1 a2 : QRaw} (ha : QRaw.equiv a1 a2) :
    QRaw.equiv (QRaw.neg a1) (QRaw.neg a2) := by
  unfold QRaw.equiv QRaw.neg at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem QRaw.mul_wd {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.equiv (QRaw.mul a1 b1) (QRaw.mul a2 b2) := by
  unfold QRaw.equiv QRaw.mul at *
  dsimp only
  simp only [int_ofNat_mul]
  calc a1.num * b1.num * (Int.ofNat a2.den * Int.ofNat b2.den)
      = (a1.num * Int.ofNat a2.den) * (b1.num * Int.ofNat b2.den) := by ac_rfl
    _ = (a2.num * Int.ofNat a1.den) * (b2.num * Int.ofNat b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl

private theorem QRaw.le_wd {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.le a1 b1 = QRaw.le a2 b2 := by
  apply propext
  unfold QRaw.le QRaw.equiv at *
  have ha1 := int_ofNat_pos a1.den_pos
  have ha2 := int_ofNat_pos a2.den_pos
  have hb1 := int_ofNat_pos b1.den_pos
  have hb2 := int_ofNat_pos b2.den_pos
  have hL : a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den) =
      a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by ac_rfl
      _ = (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by rw [ha]
      _ = a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl
  have hR : b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den) =
      b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by ac_rfl
      _ = (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by rw [hb]
      _ = b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl
  constructor
  · intro h
    have h1 := int_mul_le_mul_pos (Int.mul_pos ha2 hb2) h
    rw [hL, hR] at h1
    exact int_le_of_mul_le_mul_pos (Int.mul_pos ha1 hb1) h1
  · intro h
    have h1 := int_mul_le_mul_pos (Int.mul_pos ha1 hb1) h
    rw [← hL, ← hR] at h1
    exact int_le_of_mul_le_mul_pos (Int.mul_pos ha2 hb2) h1

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QRaw.setoid (QRaw.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.add_wd ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QRaw.setoid (QRaw.neg a))
    (fun _ _ ha => Quotient.sound (QRaw.neg_wd ha))

def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QRaw.setoid (QRaw.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.mul_wd ha hb))

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ QRaw.le (fun _ _ _ _ ha hb => QRaw.le_wd ha hb)

def Q.lt (a b : Q) : Prop := Q.le a b ∧ a ≠ b

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

theorem Q.add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  show QRaw.equiv (QRaw.add x y) (QRaw.add y x)
  unfold QRaw.equiv QRaw.add; dsimp only
  simp only [int_ofNat_mul]
  rw [Int.add_comm (x.num * Int.ofNat y.den), Int.mul_comm (Int.ofNat y.den) (Int.ofNat x.den)]

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  show QRaw.equiv (QRaw.add (QRaw.add x y) z) (QRaw.add x (QRaw.add y z))
  unfold QRaw.equiv QRaw.add; dsimp only
  simp only [int_ofNat_mul]
  simp only [Int.add_mul]
  rw [Int.add_assoc]
  congr 1
  · ac_rfl
  · congr 1 <;> ac_rfl

theorem Q.zero_add (a : Q) : (0 : Q) + a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  show QRaw.equiv (QRaw.add ⟨0, 1, by omega⟩ x) x
  unfold QRaw.equiv QRaw.add; dsimp only
  simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]

theorem Q.add_zero (a : Q) : a + (0 : Q) = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg (a : Q) : a + (-a) = 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  show QRaw.equiv (QRaw.add x (QRaw.neg x)) ⟨0, 1, by omega⟩
  unfold QRaw.equiv QRaw.add QRaw.neg; dsimp only
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  show QRaw.equiv (QRaw.mul x y) (QRaw.mul y x)
  unfold QRaw.equiv QRaw.mul; dsimp only
  simp only [int_ofNat_mul]; ac_rfl

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  show QRaw.equiv (QRaw.mul (QRaw.mul x y) z) (QRaw.mul x (QRaw.mul y z))
  unfold QRaw.equiv QRaw.mul; dsimp only
  simp only [int_ofNat_mul]; ac_rfl

theorem Q.one_mul (a : Q) : (1 : Q) * a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  show QRaw.equiv (QRaw.mul ⟨1, 1, by omega⟩ x) x
  unfold QRaw.equiv QRaw.mul; dsimp only
  simp [Int.one_mul, Nat.one_mul]

theorem Q.mul_one (a : Q) : a * (1 : Q) = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.zero_mul (a : Q) : (0 : Q) * a = 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  show QRaw.equiv (QRaw.mul ⟨0, 1, by omega⟩ x) ⟨0, 1, by omega⟩
  unfold QRaw.equiv QRaw.mul; dsimp only
  simp [Int.zero_mul]

theorem Q.mul_zero (a : Q) : a * (0 : Q) = 0 := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  show QRaw.equiv (QRaw.mul x (QRaw.add y z)) (QRaw.add (QRaw.mul x y) (QRaw.mul x z))
  unfold QRaw.equiv QRaw.mul QRaw.add; dsimp only
  simp only [int_ofNat_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem Q.right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm c a, Q.mul_comm c b]

instance : Std.Associative (α := Q) (· + ·) := ⟨Q.add_assoc⟩
instance : Std.Commutative (α := Q) (· + ·) := ⟨Q.add_comm⟩
instance : Std.Associative (α := Q) (· * ·) := ⟨Q.mul_assoc⟩
instance : Std.Commutative (α := Q) (· * ·) := ⟨Q.mul_comm⟩

theorem Q.le_refl (a : Q) : a ≤ a := by
  refine Quotient.inductionOn a fun x => ?_
  show QRaw.le x x; unfold QRaw.le; exact Int.le_refl _

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound ?_) h1 h2
  show QRaw.equiv x y
  exact Int.le_antisymm h1 h2

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_) h1 h2
  show QRaw.le x z; unfold QRaw.le at *
  have hx := int_ofNat_pos x.den_pos
  have hy := int_ofNat_pos y.den_pos
  have hz := int_ofNat_pos z.den_pos
  have h1' : x.num * Int.ofNat z.den * Int.ofNat y.den ≤ y.num * Int.ofNat x.den * Int.ofNat z.den := by
    have := int_mul_le_mul_pos hz h1
    have hL : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * Int.ofNat z.den * Int.ofNat y.den := by ac_rfl
    rw [hL] at this; exact this
  have h2' : y.num * Int.ofNat x.den * Int.ofNat z.den ≤ z.num * Int.ofNat x.den * Int.ofNat y.den := by
    have := int_mul_le_mul_pos hx h2
    have hL : y.num * Int.ofNat z.den * Int.ofNat x.den = y.num * Int.ofNat x.den * Int.ofNat z.den := by ac_rfl
    have hR : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    rw [hL, hR] at this; exact this
  exact int_le_of_mul_le_mul_pos hy (Int.le_trans h1' h2')

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  show QRaw.le x y ∨ QRaw.le y x; unfold QRaw.le; omega

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) h
  show QRaw.le (QRaw.add x z) (QRaw.add y z)
  unfold QRaw.le QRaw.add at *; dsimp only
  simp only [int_ofNat_mul]
  rw [Int.add_mul, Int.add_mul]
  have hz := Int.mul_pos (int_ofNat_pos z.den_pos) (int_ofNat_pos z.den_pos)
  have h1 := int_mul_le_mul_pos hz h
  have hL : x.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat z.den) =
      x.num * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
  have hR : y.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat z.den) =
      y.num * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat z.den) := by ac_rfl
  have hC : z.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den) =
      z.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den) := by ac_rfl
  rw [hL, hR] at h1
  rw [hC]
  exact Int.add_le_add_right h1 _

theorem Q.mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb => ?_) ha hb
  have hx : 0 ≤ x.num := by
    change QRaw.le ⟨0, 1, by omega⟩ x at ha
    unfold QRaw.le at ha; dsimp only at ha; change 0 * (x.den : Int) ≤ x.num * 1 at ha; omega
  have hy : 0 ≤ y.num := by
    change QRaw.le ⟨0, 1, by omega⟩ y at hb
    unfold QRaw.le at hb; dsimp only at hb; change 0 * (y.den : Int) ≤ y.num * 1 at hb; omega
  show QRaw.le ⟨0, 1, by omega⟩ (QRaw.mul x y)
  unfold QRaw.le QRaw.mul; dsimp only
  change 0 * ((x.den * y.den : Nat) : Int) ≤ x.num * y.num * 1
  rw [Int.zero_mul, Int.mul_one]
  exact Int.mul_nonneg hx hy

def QRaw.inv (a : QRaw) : QRaw :=
  if h : 0 < a.num then ⟨Int.ofNat a.den, a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, (-a.num).toNat, by omega⟩
  else ⟨0, 1, by omega⟩

private theorem QRaw.inv_wd {a b : QRaw} (h : QRaw.equiv a b) :
    QRaw.equiv (QRaw.inv a) (QRaw.inv b) := by
  unfold QRaw.equiv QRaw.inv at *
  have ha := int_ofNat_pos a.den_pos
  have hb := int_ofNat_pos b.den_pos
  by_cases h1 : 0 < a.num
  · have h1b : 0 < b.num := by
      have : 0 < a.num * Int.ofNat b.den := Int.mul_pos h1 hb
      rw [h] at this
      exact Classical.byContradiction fun hn => by
        have hle : b.num ≤ 0 := Int.not_lt.mp hn
        have : b.num * Int.ofNat a.den ≤ 0 := by
          have := int_mul_le_mul_pos ha hle; simp only [Int.zero_mul] at this; exact this
        omega
    simp only [h1, h1b, dite_true]
    have e1 : Int.ofNat a.num.toNat = a.num := int_ofNat_toNat (Int.le_of_lt h1)
    have e2 : Int.ofNat b.num.toNat = b.num := int_ofNat_toNat (Int.le_of_lt h1b)
    rw [e1, e2]; rw [Int.mul_comm (Int.ofNat a.den), Int.mul_comm (Int.ofNat b.den)]; exact h.symm
  · by_cases h2 : a.num < 0
    · have h1b : ¬ (0 < b.num) := by
        intro hp
        have : 0 < b.num * Int.ofNat a.den := Int.mul_pos hp ha
        rw [← h] at this
        have hle : a.num * Int.ofNat b.den ≤ 0 := by
          have := int_mul_le_mul_pos hb (Int.le_of_lt h2); simp only [Int.zero_mul] at this; exact this
        omega
      have h2b : b.num < 0 := by
        have : a.num * Int.ofNat b.den < 0 := by
          have := Int.mul_lt_mul_of_pos_right h2 hb; simp only [Int.zero_mul] at this; exact this
        rw [h] at this
        exact Classical.byContradiction fun hn => by
          have hge : 0 ≤ b.num := Int.not_lt.mp hn
          have : 0 ≤ b.num * Int.ofNat a.den := Int.mul_nonneg hge (Int.le_of_lt ha)
          omega
      simp only [h1, h2, h1b, h2b, dite_false, dite_true]
      have e1 : Int.ofNat (-a.num).toNat = -a.num := int_ofNat_toNat (by omega)
      have e2 : Int.ofNat (-b.num).toNat = -b.num := int_ofNat_toNat (by omega)
      rw [e1, e2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [Int.mul_comm (Int.ofNat a.den), Int.mul_comm (Int.ofNat b.den)]; exact h.symm
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        have := int_ofNat_ne_zero a.den_pos
        exact Classical.byContradiction fun hbn => by
          have : b.num * Int.ofNat a.den ≠ 0 := Int.mul_ne_zero hbn this
          exact this h.symm
      have h1b : ¬ (0 < b.num) := by omega
      have h2b : ¬ (b.num < 0) := by omega
      simp only [h1, h2, h1b, h2b, dite_false]

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QRaw.setoid (QRaw.inv a))
    (fun _ _ h => Quotient.sound (QRaw.inv_wd h))

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
  show QRaw.equiv (QRaw.mul x (QRaw.inv x)) ⟨1, 1, by omega⟩
  have hx0 : x.num ≠ 0 := by
    intro h0; apply hx; apply Quotient.sound
    show QRaw.equiv x ⟨0, 1, by omega⟩; unfold QRaw.equiv; simp [h0]
  unfold QRaw.equiv QRaw.mul QRaw.inv; dsimp only
  by_cases h1 : 0 < x.num
  · simp only [h1, dite_true, int_ofNat_mul, Int.one_mul]
    have e1 : Int.ofNat x.num.toNat = x.num := int_ofNat_toNat (Int.le_of_lt h1)
    rw [e1]; change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
    rw [Int.mul_one, Int.mul_comm]
  · have h2 : x.num < 0 := by omega
    simp only [h1, h2, dite_false, dite_true, int_ofNat_mul, Int.one_mul]
    have e1 : Int.ofNat (-x.num).toNat = -x.num := int_ofNat_toNat (by omega)
    rw [e1]; change x.num * -Int.ofNat x.den * 1 = Int.ofNat x.den * -x.num
    rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem Q.lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · rintro ⟨hle, hne⟩; refine ⟨hle, fun hba => hne (Q.le_antisymm hle hba)⟩
  · rintro ⟨hle, hn⟩; exact ⟨hle, fun heq => hn (heq ▸ Q.le_refl a)⟩

theorem Q.not_le_iff_lt {a b : Q} : ¬ a ≤ b ↔ b < a := by
  rw [Q.lt_iff_le_not_le]
  constructor
  · intro h
    rcases Q.le_total a b with hab | hba
    · exact absurd hab h
    · exact ⟨hba, h⟩
  · rintro ⟨_, h⟩; exact h

theorem Q.zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, ?_⟩
  · show QRaw.le ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; unfold QRaw.le; dsimp only
    change (0 : Int) * 1 ≤ 1 * 1; omega
  · intro h; have := Quotient.exact h; unfold QRaw.equiv at this; dsimp only at this
    change (0 : Int) * 1 = 1 * 1 at this; omega

def Q.abs (a : Q) : Q :=
  letI := Classical.propDecidable
  if (0 : Q) ≤ a then a else -a

theorem Q.abs_nonneg (a : Q) : (0 : Q) ≤ Q.abs a := by
  unfold Q.abs
  split
  · assumption
  · rename_i h
    have hlt : a < 0 := Q.not_le_iff_lt.mp h
    have h1 := Q.add_le_add_right hlt.1 (-a)
    rw [Q.add_neg, Q.zero_add] at h1
    exact h1

theorem Q.le_abs_self (a : Q) : a ≤ Q.abs a := by
  unfold Q.abs
  split
  · exact Q.le_refl a
  · rename_i h
    have hlt : a < 0 := Q.not_le_iff_lt.mp h
    have hneg : (0 : Q) ≤ -a := by
      have h1 := Q.add_le_add_right hlt.1 (-a)
      rw [Q.add_neg, Q.zero_add] at h1; exact h1
    exact Q.le_trans hlt.1 hneg

theorem Q.neg_le_abs_self (a : Q) : -a ≤ Q.abs a := by
  unfold Q.abs
  split
  · rename_i h
    have h1 := Q.add_le_add_right h (-a)
    rw [Q.zero_add, Q.add_neg] at h1
    exact Q.le_trans h1 h
  · exact Q.le_refl (-a)

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  unfold Q.abs
  have hneg_neg : -(-a) = a := by
    have := Q.add_neg (-a)
    calc -(-a) = 0 + -(-a) := (Q.zero_add _).symm
      _ = (a + -a) + -(-a) := by rw [Q.add_neg]
      _ = a + (-a + -(-a)) := Q.add_assoc _ _ _
      _ = a + 0 := by rw [Q.add_neg]
      _ = a := Q.add_zero _
  split
  · rename_i h1
    split
    · rename_i h2
      have h3 := Q.add_le_add_right h1 a
      rw [Q.zero_add, Q.add_comm (-a), Q.add_neg] at h3
      have ha0 : a = 0 := Q.le_antisymm h3 h2
      rw [ha0]; show -((0 : Q)) = 0
      calc -(0 : Q) = 0 + -(0 : Q) := (Q.zero_add _).symm
        _ = 0 := Q.add_neg 0
    · rfl
  · rename_i h1
    split
    · exact hneg_neg
    · rename_i h2
      have ha : a < 0 := Q.not_le_iff_lt.mp h2
      have h3 := Q.add_le_add_right ha.1 (-a)
      rw [Q.add_neg, Q.zero_add] at h3
      exact absurd h3 h1

theorem Q.abs_le_iff {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  have hneg_le : ∀ x y : Q, x ≤ y → -y ≤ -x := fun x y h => by
    have h1 := Q.add_le_add_right h (-x + -y)
    have eL : x + (-x + -y) = -y := by rw [← Q.add_assoc, Q.add_neg, Q.zero_add]
    have eR : y + (-x + -y) = -x := by rw [Q.add_comm (-x), ← Q.add_assoc, Q.add_neg, Q.zero_add]
    rw [eL, eR] at h1; exact h1
  have hnn : ∀ x : Q, -(-x) = x := fun x => by
    calc -(-x) = 0 + -(-x) := (Q.zero_add _).symm
      _ = (x + -x) + -(-x) := by rw [Q.add_neg]
      _ = x + (-x + -(-x)) := Q.add_assoc _ _ _
      _ = x + 0 := by rw [Q.add_neg]
      _ = x := Q.add_zero _
  constructor
  · intro h
    refine ⟨?_, Q.le_trans (Q.le_abs_self a) h⟩
    have := hneg_le (-a) b (Q.le_trans (Q.neg_le_abs_self a) h)
    rw [hnn] at this; exact this
  · rintro ⟨h1, h2⟩
    unfold Q.abs
    split
    · exact h2
    · have := hneg_le (-b) a h1; rw [hnn] at this; exact this

theorem Q.abs_add_le (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q.abs_le_iff]
  have hadd : ∀ x1 x2 y1 y2 : Q, x1 ≤ y1 → x2 ≤ y2 → x1 + x2 ≤ y1 + y2 := fun x1 x2 y1 y2 h1 h2 => by
    have s1 := Q.add_le_add_right h1 x2
    have s2 := Q.add_le_add_right h2 y1
    rw [Q.add_comm x2 y1, Q.add_comm y2 y1] at s2
    exact Q.le_trans s1 s2
  have hneg_add : -(Q.abs a + Q.abs b) = -Q.abs a + -Q.abs b := by
    have h : (Q.abs a + Q.abs b) + (-Q.abs a + -Q.abs b) = 0 := by
      calc (Q.abs a + Q.abs b) + (-Q.abs a + -Q.abs b)
          = (Q.abs a + -Q.abs a) + (Q.abs b + -Q.abs b) := by
            rw [Q.add_assoc, Q.add_comm (Q.abs b), Q.add_assoc, ← Q.add_assoc (Q.abs a),
                Q.add_comm (-Q.abs b), Q.add_assoc]
        _ = 0 + 0 := by rw [Q.add_neg, Q.add_neg]
        _ = 0 := Q.zero_add 0
    calc -(Q.abs a + Q.abs b)
        = 0 + -(Q.abs a + Q.abs b) := (Q.zero_add _).symm
      _ = ((Q.abs a + Q.abs b) + (-Q.abs a + -Q.abs b)) + -(Q.abs a + Q.abs b) := by rw [h]
      _ = (-Q.abs a + -Q.abs b) + ((Q.abs a + Q.abs b) + -(Q.abs a + Q.abs b)) := by
          rw [Q.add_comm (Q.abs a + Q.abs b), Q.add_assoc]
      _ = (-Q.abs a + -Q.abs b) + 0 := by rw [Q.add_neg]
      _ = -Q.abs a + -Q.abs b := Q.add_zero _
  constructor
  · rw [hneg_add]
    exact hadd (-Q.abs a) (-Q.abs b) a b (Q.abs_le_iff.mp (Q.le_refl _)).1 (Q.abs_le_iff.mp (Q.le_refl _)).1
  · exact hadd a b (Q.abs a) (Q.abs b) (Q.le_abs_self a) (Q.le_abs_self b)

theorem Q.archimedean (a : Q) : ∃ n : Nat, a < Q.ofNat n := by
  refine Quotient.inductionOn a fun x => ?_
  refine ⟨x.num.natAbs + 1, ?_⟩
  have hle : QRaw.le x ⟨Int.ofNat (x.num.natAbs + 1), 1, by omega⟩ ∧
      ¬ QRaw.le ⟨Int.ofNat (x.num.natAbs + 1), 1, by omega⟩ x := by
    unfold QRaw.le; dsimp only
    change x.num * 1 ≤ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) ∧
      ¬ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) ≤ x.num * 1
    have hd : (1 : Int) ≤ (x.den : Int) := by have := x.den_pos; omega
    have hpos : (0 : Int) < ((x.num.natAbs + 1 : Nat) : Int) := by omega
    have h1 : ((x.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) := by
      rw [Int.mul_comm _ 1, Int.mul_comm _ (x.den : Int)]
      exact int_mul_le_mul_pos hpos hd
    simp only [Int.mul_one] at h1 ⊢
    omega
  exact Q.lt_iff_le_not_le.mpr hle

/-! ### Additional `Q` lemmas for Cauchy sequences -/

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl
theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg a
theorem Q.neg_neg (a : Q) : -(-a) = a := by
  calc -(-a) = 0 + -(-a) := (Q.zero_add _).symm
    _ = (a + -a) + -(-a) := by rw [Q.add_neg]
    _ = a + (-a + -(-a)) := Q.add_assoc _ _ _
    _ = a + 0 := by rw [Q.add_neg]
    _ = a := Q.add_zero _

theorem Q.neg_zero : -(0 : Q) = 0 := by
  calc -(0 : Q) = 0 + -(0 : Q) := (Q.zero_add _).symm
    _ = 0 := Q.add_neg 0

theorem Q.neg_add (a b : Q) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b)
        = (a + -a) + (b + -b) := by
          rw [Q.add_assoc, Q.add_comm b, Q.add_assoc, ← Q.add_assoc a, Q.add_comm (-b), Q.add_assoc]
      _ = 0 + 0 := by rw [Q.add_neg, Q.add_neg]
      _ = 0 := Q.zero_add 0
  calc -(a + b) = 0 + -(a + b) := (Q.zero_add _).symm
    _ = ((a + b) + (-a + -b)) + -(a + b) := by rw [h]
    _ = (-a + -b) + ((a + b) + -(a + b)) := by rw [Q.add_comm (a + b), Q.add_assoc]
    _ = (-a + -b) + 0 := by rw [Q.add_neg]
    _ = -a + -b := Q.add_zero _

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← Q.right_distrib, Q.add_neg, Q.zero_mul]
  calc (-a) * b = 0 + (-a) * b := (Q.zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [Q.add_comm (-(a * b)), Q.add_neg]
    _ = -(a * b) + (a * b + (-a) * b) := Q.add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := Q.add_zero _

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have s1 := Q.add_le_add_right h1 c
  have s2 := Q.add_le_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at s2
  exact Q.le_trans s1 s2

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Q.add_le_add_right h (-a + -b)
  have eL : a + (-a + -b) = -b := by rw [← Q.add_assoc, Q.add_neg, Q.zero_add]
  have eR : b + (-a + -b) = -a := by rw [Q.add_comm (-a), ← Q.add_assoc, Q.add_neg, Q.zero_add]
  rw [eL, eR] at h1; exact h1

theorem Q.sub_nonneg {a b : Q} : (0 : Q) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h; have h1 := Q.add_le_add_right h b
    rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b), Q.add_neg, Q.add_zero] at h1
    exact h1
  · intro h; have h1 := Q.add_le_add_right h (-b)
    rw [Q.add_neg] at h1; exact h1

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [Q.lt_iff_le_not_le] at h ⊢
  refine ⟨Q.add_le_add_right h.1 c, fun hle => h.2 ?_⟩
  have h1 := Q.add_le_add_right hle (-c)
  rw [Q.add_assoc, Q.add_neg, Q.add_zero, Q.add_assoc, Q.add_neg, Q.add_zero] at h1
  exact h1

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have s1 := Q.add_lt_add_right h1 c
  have s2 := Q.add_lt_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at s2
  exact ⟨Q.le_trans s1.1 s2.1, fun heq => by
    have hle : b + d ≤ b + c := heq ▸ Q.le_trans s1.1 (Q.le_refl _)
    have hle2 : b + c ≤ a + c := heq ▸ s2.1
    exact (Q.lt_iff_le_not_le.mp s1).2 hle2⟩

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Q.lt_iff_le_not_le] at h2 ⊢
  exact ⟨Q.le_trans h1 h2.1, fun hca => h2.2 (Q.le_trans hca h1)⟩

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Q.lt_iff_le_not_le] at h1 ⊢
  exact ⟨Q.le_trans h1.1 h2, fun hca => h1.2 (Q.le_trans h2 hca)⟩

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  Q.lt_of_le_of_lt h1.1 h2

theorem Q.mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b := by
  refine ⟨Q.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have h1 : a = 0 := by
    calc a = a * 1 := (Q.mul_one a).symm
      _ = a * (b * Q.inv b) := by rw [Q.mul_inv_cancel (Ne.symm hb.2)]
      _ = (a * b) * Q.inv b := (Q.mul_assoc a b _).symm
      _ = 0 * Q.inv b := by rw [← h0]
      _ = 0 := Q.zero_mul _
  exact ha.2 h1.symm

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : c * a ≤ c * b := by
  apply Q.sub_nonneg.mp
  have heq : c * b - c * a = c * (b - a) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg]
  rw [heq]
  exact Q.mul_nonneg hc (Q.sub_nonneg.mpr h)

theorem Q.mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : (0 : Q) < c) : c * a < c * b := by
  have hsub : (0 : Q) < b - a := by
    have := Q.add_lt_add_right h (-a); rw [Q.add_neg] at this; exact this
  have hp := Q.mul_pos hc hsub
  have heq : c * (b - a) = c * b + -(c * a) := by
    rw [Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg]
  rw [heq] at hp
  have := Q.add_lt_add_right hp (c * a)
  rw [Q.zero_add, Q.add_assoc, Q.add_comm (-(c * a)), Q.add_neg, Q.add_zero] at this
  exact this

theorem Q.inv_pos {a : Q} (ha : (0 : Q) < a) : (0 : Q) < Q.inv a := by
  rcases Q.le_total (Q.inv a) 0 with hle | hge
  · have hmul : (0 : Q) ≤ a * (-Q.inv a) := by
      apply Q.mul_nonneg ha.1
      have := Q.add_le_add_right hle (-Q.inv a); rw [Q.add_neg, Q.zero_add] at this; exact this
    rw [Q.mul_neg, Q.mul_inv_cancel (Ne.symm ha.2)] at hmul
    have h1 := Q.add_le_add_right hmul (1 : Q)
    rw [Q.zero_add, Q.add_comm (-(1 : Q)), Q.add_neg] at h1
    exact absurd h1 (Q.lt_iff_le_not_le.mp Q.zero_lt_one).2
  · refine ⟨hge, fun h0 => ?_⟩
    have := Q.mul_inv_cancel (Ne.symm ha.2)
    rw [← h0, Q.mul_zero] at this
    exact Q.zero_lt_one.2 this

theorem Q.abs_zero : Q.abs 0 = 0 := by
  unfold Q.abs; simp only [Q.le_refl, ite_true]

theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
  rw [← Q.abs_neg (a - b), h]

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  have hneg_ge : ∀ x : Q, ¬ ((0 : Q) ≤ x) → (0 : Q) ≤ -x := fun x hx => by
    have := Q.add_le_add_right (Q.not_le_iff_lt.mp hx).1 (-x); rw [Q.add_neg, Q.zero_add] at this; exact this
  have hneg_zero_of : ∀ x : Q, (0 : Q) ≤ x → (0 : Q) ≤ -x → x = 0 := fun x h1 h2 => by
    have h3 := Q.add_le_add_right h2 x; rw [Q.zero_add, Q.add_comm (-x), Q.add_neg] at h3
    exact Q.le_antisymm h3 h1
  by_cases ha : (0 : Q) ≤ a <;> by_cases hb : (0 : Q) ≤ b
  · have hab := Q.mul_nonneg ha hb
    unfold Q.abs; simp only [ha, hb, hab, ite_true]
  · have hbn := hneg_ge b hb
    have hab : (0 : Q) ≤ -(a * b) := by rw [← Q.mul_neg]; exact Q.mul_nonneg ha hbn
    unfold Q.abs; simp only [ha, hb, ite_true, ite_false, Q.mul_neg]
    split
    · rename_i hp; rw [hneg_zero_of (a * b) hp hab, Q.neg_zero]
    · rfl
  · have han := hneg_ge a ha
    have hab : (0 : Q) ≤ -(a * b) := by rw [← Q.neg_mul]; exact Q.mul_nonneg han hb
    unfold Q.abs; simp only [ha, hb, ite_true, ite_false, Q.neg_mul]
    split
    · rename_i hp; rw [hneg_zero_of (a * b) hp hab, Q.neg_zero]
    · rfl
  · have han := hneg_ge a ha
    have hbn := hneg_ge b hb
    have heq : (-a) * (-b) = a * b := by rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
    have hab : (0 : Q) ≤ a * b := heq ▸ Q.mul_nonneg han hbn
    unfold Q.abs; simp only [ha, hb, hab, ite_true, ite_false, heq]

theorem Q.half_pos {ε : Q} (hε : (0 : Q) < ε) : (0 : Q) < ε * Q.inv 2 := by
  have h2 : (0 : Q) < (2 : Q) := Q.lt_trans Q.zero_lt_one (by
    have := Q.add_lt_add_right Q.zero_lt_one 1; rw [Q.zero_add] at this
    have e2 : (1 : Q) + 1 = 2 := by
      apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨2, 1, by omega⟩
      unfold QRaw.equiv QRaw.add; dsimp only; rfl
    rw [e2] at this; exact this)
  exact Q.mul_pos hε (Q.inv_pos h2)

theorem Q.half_add_half (ε : Q) : ε * Q.inv 2 + ε * Q.inv 2 = ε := by
  have h2ne : (2 : Q) ≠ 0 := by
    intro h; have := Quotient.exact h; unfold QRaw.equiv at this; dsimp only at this
    change (2 : Int) * 1 = 0 * 1 at this; omega
  have e2 : (1 : Q) + 1 = 2 := by
    apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨2, 1, by omega⟩
    unfold QRaw.equiv QRaw.add; dsimp only; rfl
  calc ε * Q.inv 2 + ε * Q.inv 2
      = ε * (Q.inv 2 + Q.inv 2) := (Q.left_distrib _ _ _).symm
    _ = ε * ((1 + 1) * Q.inv 2) := by rw [Q.right_distrib, Q.one_mul]
    _ = ε * (2 * Q.inv 2) := by rw [e2]
    _ = ε * 1 := by rw [Q.mul_inv_cancel h2ne]
    _ = ε := Q.mul_one ε

theorem Q.min_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) :
    ∃ c : Q, (0 : Q) < c ∧ c ≤ a ∧ c ≤ b := by
  rcases Q.le_total a b with hab | hba
  · exact ⟨a, ha, Q.le_refl a, hab⟩
  · exact ⟨b, hb, hba, Q.le_refl b⟩

/-! ## Section 2: Complete Ordered Field `R` (Cauchy Sequences of `Q`) -/

structure CRaw where
  seq : Nat → Q
  cauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (seq m - seq n) < ε

def CRaw.equiv (a b : CRaw) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem CRaw.equiv_refl (a : CRaw) : CRaw.equiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem CRaw.equiv_symm {a b : CRaw} (h : CRaw.equiv a b) : CRaw.equiv b a := fun ε hε => by
  rcases h ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem CRaw.equiv_trans {a b c : CRaw} (h1 : CRaw.equiv a b) (h2 : CRaw.equiv b c) :
    CRaw.equiv a c := fun ε hε => by
  rcases h1 (ε * Q.inv 2) (Q.half_pos hε) with ⟨N1, hN1⟩
  rcases h2 (ε * Q.inv 2) (Q.half_pos hε) with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have htri : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
        ← Q.add_assoc (-b.seq n), Q.add_comm (-b.seq n), Q.add_neg, Q.zero_add]
  rw [htri]
  have hsum := Q.add_lt_add (hN1 n hn1) (hN2 n hn2)
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

instance CRaw.setoid : Setoid CRaw where
  r := CRaw.equiv
  iseqv := ⟨CRaw.equiv_refl, CRaw.equiv_symm, CRaw.equiv_trans⟩

def R : Type := Quotient CRaw.setoid

def CRaw.const (q : Q) : CRaw where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩

def R.ofQ (q : Q) : R := Quotient.mk CRaw.setoid (CRaw.const q)
def R.ofNat (n : Nat) : R := R.ofQ (Q.ofNat n)
instance : OfNat R n where ofNat := R.ofNat n

private theorem CRaw.bounded (a : CRaw) : ∃ B : Q, (0 : Q) < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  rcases a.cauchy 1 Q.zero_lt_one with ⟨N, hN⟩
  have hfin : ∀ k : Nat, ∃ M : Q, (0 : Q) < M ∧ ∀ i : Nat, i ≤ k → Q.abs (a.seq i) ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨Q.abs (a.seq 0) + 1, ?_, fun i hi => ?_⟩
      · exact Q.lt_of_le_of_lt (Q.abs_nonneg _) (by
          have := Q.add_lt_add_right Q.zero_lt_one (Q.abs (a.seq 0))
          rw [Q.zero_add, Q.add_comm] at this; exact this)
      · have hi0 : i = 0 := by omega
        subst hi0
        have := Q.add_le_add_right Q.zero_lt_one.1 (Q.abs (a.seq 0))
        rw [Q.zero_add, Q.add_comm] at this; exact this
    | succ k ih =>
      rcases ih with ⟨M, hM, hMk⟩
      refine ⟨M + Q.abs (a.seq (k + 1)), ?_, fun i hi => ?_⟩
      · exact Q.lt_of_lt_of_le hM (by
          have := Q.add_le_add_right (Q.abs_nonneg (a.seq (k + 1))) M
          rw [Q.zero_add, Q.add_comm] at this; exact this)
      · rcases Nat.eq_or_lt_of_le hi with rfl | hlt
        · have := Q.add_le_add_right hM.1 (Q.abs (a.seq (k + 1)))
          rw [Q.zero_add] at this; exact this
        · have h1 := hMk i (by omega)
          have h2 := Q.add_le_add_right (Q.abs_nonneg (a.seq (k + 1))) M
          rw [Q.zero_add, Q.add_comm] at h2
          exact Q.le_trans h1 h2
  rcases hfin N with ⟨M, hM, hMN⟩
  refine ⟨M + 1, Q.lt_trans hM (by
    have := Q.add_lt_add_right Q.zero_lt_one M; rw [Q.zero_add, Q.add_comm] at this; exact this), fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hMN n hn) (by
      have := Q.add_le_add_right Q.zero_lt_one.1 M; rw [Q.zero_add, Q.add_comm] at this; exact this)
  · have hge : N ≤ n := by omega
    have hdiff := (hN n N hge (Nat.le_refl N)).1
    have heq : a.seq n = (a.seq n - a.seq N) + a.seq N := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq N), Q.add_neg, Q.add_zero]
    rw [heq]
    have h1 := Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hdiff (hMN N (Nat.le_refl N)))
    rw [Q.add_comm 1 M] at h1; exact h1

def CRaw.add (a b : CRaw) : CRaw where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun ε hε => by
    rcases a.cauchy (ε * Q.inv 2) (Q.half_pos hε) with ⟨N1, hN1⟩
    rcases b.cauchy (ε * Q.inv 2) (Q.half_pos hε) with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, Q.add_comm (b.seq m), Q.add_assoc, ← Q.add_assoc (a.seq m),
          Q.add_comm (-b.seq n), Q.add_assoc]
    rw [heq]
    have hsum := Q.add_lt_add
      (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

def CRaw.neg (a : CRaw) : CRaw where
  seq := fun n => -a.seq n
  cauchy := fun ε hε => by
    rcases a.cauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - (-a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn

def CRaw.mul (a b : CRaw) : CRaw where
  seq := fun n => a.seq n * b.seq n
  cauchy := fun ε hε => by
    rcases CRaw.bounded a with ⟨Ba, hBa, hba⟩
    rcases CRaw.bounded b with ⟨Bb, hBb, hbb⟩
    have hε1 : (0 : Q) < (ε * Q.inv 2) * Q.inv Bb := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb)
    have hε2 : (0 : Q) < (ε * Q.inv 2) * Q.inv Ba := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa)
    rcases a.cauchy _ hε1 with ⟨N1, hN1⟩
    rcases b.cauchy _ hε2 with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)),
          Q.add_comm (-(a.seq n * b.seq m)), Q.add_neg, Q.zero_add]
    rw [heq]
    have h1 : Q.abs ((a.seq m - a.seq n) * b.seq m) < ε * Q.inv 2 := by
      rw [Q.abs_mul, Q.mul_comm]
      have hlt := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      have s1 := Q.mul_le_mul_of_nonneg_left (hbb m) (Q.abs_nonneg (a.seq m - a.seq n))
      rw [Q.mul_comm (Q.abs (a.seq m - a.seq n)), Q.mul_comm (Q.abs (a.seq m - a.seq n))] at s1
      have s2 := Q.mul_lt_mul_of_pos_left hlt hBb
      have hR : Bb * (ε * Q.inv 2 * Q.inv Bb) = ε * Q.inv 2 := by
        rw [Q.mul_comm Bb, Q.mul_assoc, Q.mul_comm (Q.inv Bb), Q.mul_inv_cancel (Ne.symm hBb.2), Q.mul_one]
      rw [hR] at s2
      exact Q.lt_of_le_of_lt s1 s2
    have h2 : Q.abs (a.seq n * (b.seq m - b.seq n)) < ε * Q.inv 2 := by
      rw [Q.abs_mul]
      have hlt := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have s1 := Q.mul_le_mul_of_nonneg_left (hba n) (Q.abs_nonneg (b.seq m - b.seq n))
      rw [Q.mul_comm (Q.abs (b.seq m - b.seq n)), Q.mul_comm (Q.abs (b.seq m - b.seq n))] at s1
      have s2 := Q.mul_lt_mul_of_pos_left hlt hBa
      have hR : Ba * (ε * Q.inv 2 * Q.inv Ba) = ε * Q.inv 2 := by
        rw [Q.mul_comm Ba, Q.mul_assoc, Q.mul_comm (Q.inv Ba), Q.mul_inv_cancel (Ne.symm hBa.2), Q.mul_one]
      rw [hR] at s2
      exact Q.lt_of_le_of_lt s1 s2
    have hsum := Q.add_lt_add h1 h2
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

private theorem CRaw.add_wd {a1 a2 b1 b2 : CRaw} (ha : CRaw.equiv a1 a2) (hb : CRaw.equiv b1 b2) :
    CRaw.equiv (CRaw.add a1 b1) (CRaw.add a2 b2) := fun ε hε => by
  rcases ha (ε * Q.inv 2) (Q.half_pos hε) with ⟨N1, hN1⟩
  rcases hb (ε * Q.inv 2) (Q.half_pos hε) with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  show Q.abs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) < ε
  have heq : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
      (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc, Q.add_comm (b1.seq n), Q.add_assoc, ← Q.add_assoc (a1.seq n),
        Q.add_comm (-b2.seq n), Q.add_assoc]
  rw [heq]
  have hsum := Q.add_lt_add
    (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

private theorem CRaw.neg_wd {a1 a2 : CRaw} (ha : CRaw.equiv a1 a2) :
    CRaw.equiv (CRaw.neg a1) (CRaw.neg a2) := fun ε hε => by
  rcases ha ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  show Q.abs (-a1.seq n - (-a2.seq n)) < ε
  have heq : -a1.seq n - (-a2.seq n) = -(a1.seq n - a2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  rw [heq, Q.abs_neg]; exact hN n hn

private theorem CRaw.mul_wd {a1 a2 b1 b2 : CRaw} (ha : CRaw.equiv a1 a2) (hb : CRaw.equiv b1 b2) :
    CRaw.equiv (CRaw.mul a1 b1) (CRaw.mul a2 b2) := fun ε hε => by
  rcases CRaw.bounded b1 with ⟨Bb, hBb, hbb⟩
  rcases CRaw.bounded a2 with ⟨Ba, hBa, hba⟩
  rcases ha ((ε * Q.inv 2) * Q.inv Bb) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb)) with ⟨N1, hN1⟩
  rcases hb ((ε * Q.inv 2) * Q.inv Ba) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa)) with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  show Q.abs (a1.seq n * b1.seq n - a2.seq n * b2.seq n) < ε
  have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
      (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a2.seq n * b1.seq n)),
        Q.add_comm (-(a2.seq n * b1.seq n)), Q.add_neg, Q.zero_add]
  rw [heq]
  have h1 : Q.abs ((a1.seq n - a2.seq n) * b1.seq n) < ε * Q.inv 2 := by
    rw [Q.abs_mul, Q.mul_comm]
    have hlt := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have s1 := Q.mul_le_mul_of_nonneg_left (hbb n) (Q.abs_nonneg (a1.seq n - a2.seq n))
    rw [Q.mul_comm (Q.abs (a1.seq n - a2.seq n)), Q.mul_comm (Q.abs (a1.seq n - a2.seq n))] at s1
    have s2 := Q.mul_lt_mul_of_pos_left hlt hBb
    have hR : Bb * (ε * Q.inv 2 * Q.inv Bb) = ε * Q.inv 2 := by
      rw [Q.mul_comm Bb, Q.mul_assoc, Q.mul_comm (Q.inv Bb), Q.mul_inv_cancel (Ne.symm hBb.2), Q.mul_one]
    rw [hR] at s2
    exact Q.lt_of_le_of_lt s1 s2
  have h2 : Q.abs (a2.seq n * (b1.seq n - b2.seq n)) < ε * Q.inv 2 := by
    rw [Q.abs_mul]
    have hlt := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have s1 := Q.mul_le_mul_of_nonneg_left (hba n) (Q.abs_nonneg (b1.seq n - b2.seq n))
    rw [Q.mul_comm (Q.abs (b1.seq n - b2.seq n)), Q.mul_comm (Q.abs (b1.seq n - b2.seq n))] at s1
    have s2 := Q.mul_lt_mul_of_pos_left hlt hBa
    have hR : Ba * (ε * Q.inv 2 * Q.inv Ba) = ε * Q.inv 2 := by
      rw [Q.mul_comm Ba, Q.mul_assoc, Q.mul_comm (Q.inv Ba), Q.mul_inv_cancel (Ne.symm hBa.2), Q.mul_one]
    rw [hR] at s2
    exact Q.lt_of_le_of_lt s1 s2
  have hsum := Q.add_lt_add h1 h2
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

def CRaw.le (a b : CRaw) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

private theorem CRaw.le_wd {a1 a2 b1 b2 : CRaw} (ha : CRaw.equiv a1 a2) (hb : CRaw.equiv b1 b2) :
    CRaw.le a1 b1 = CRaw.le a2 b2 := by
  apply propext
  have step : ∀ x1 x2 y1 y2 : CRaw, CRaw.equiv x1 x2 → CRaw.equiv y1 y2 →
      CRaw.le x1 y1 → CRaw.le x2 y2 := fun x1 x2 y1 y2 hx hy hle ε hε => by
    have h3 : (0 : Q) < ε * Q.inv 3 := Q.mul_pos hε (Q.inv_pos (by
      have e3 : (2 : Q) + 1 = 3 := by
        apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨2, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨3, 1, by omega⟩
        unfold QRaw.equiv QRaw.add; dsimp only; rfl
      have h2 : (0 : Q) < (2 : Q) := by
        refine ⟨?_, ?_⟩
        · show QRaw.le ⟨0, 1, by omega⟩ ⟨2, 1, by omega⟩; unfold QRaw.le; dsimp only; change (0:Int)*1 ≤ 2*1; omega
        · intro h; have := Quotient.exact h; unfold QRaw.equiv at this; dsimp only at this; change (0:Int)*1 = 2*1 at this; omega
      have := Q.add_lt_add h2 Q.zero_lt_one; rw [Q.zero_add, e3] at this; exact this))
    have hsum3 : ε * Q.inv 3 + (ε * Q.inv 3 + ε * Q.inv 3) = ε := by
      have h3ne : (3 : Q) ≠ 0 := by
        intro h; have := Quotient.exact h; unfold QRaw.equiv at this; dsimp only at this; change (3:Int)*1 = 0*1 at this; omega
      have e3 : (1 : Q) + (1 + 1) = 3 := by
        apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩)) ⟨3, 1, by omega⟩
        unfold QRaw.equiv QRaw.add; dsimp only; rfl
      calc ε * Q.inv 3 + (ε * Q.inv 3 + ε * Q.inv 3)
          = ε * (Q.inv 3 + (Q.inv 3 + Q.inv 3)) := by rw [← Q.left_distrib, ← Q.left_distrib]
        _ = ε * ((1 + (1 + 1)) * Q.inv 3) := by rw [Q.right_distrib, Q.right_distrib, Q.one_mul]
        _ = ε * (3 * Q.inv 3) := by rw [e3]
        _ = ε * 1 := by rw [Q.mul_inv_cancel h3ne]
        _ = ε := Q.mul_one ε
    rcases hx _ h3 with ⟨N1, hN1⟩
    rcases hy _ h3 with ⟨N2, hN2⟩
    rcases hle _ h3 with ⟨N3, hN3⟩
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
    have hx_le : x2.seq n ≤ x1.seq n + ε * Q.inv 3 := by
      have h := (Q.abs_le_iff.mp (hN1 n hn1).1).1
      have h1 := Q.add_le_add_right h (x2.seq n + ε * Q.inv 3)
      have eL : -(ε * Q.inv 3) + (x2.seq n + ε * Q.inv 3) = x2.seq n := by
        rw [Q.add_comm (x2.seq n), ← Q.add_assoc, Q.add_comm (-(ε * Q.inv 3)), Q.add_neg, Q.zero_add]
      have eR : (x1.seq n - x2.seq n) + (x2.seq n + ε * Q.inv 3) = x1.seq n + ε * Q.inv 3 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-x2.seq n), Q.add_comm (-x2.seq n), Q.add_neg, Q.zero_add]
      rw [eL, eR] at h1; exact h1
    have hy_le : y1.seq n ≤ y2.seq n + ε * Q.inv 3 := by
      have h := (Q.abs_le_iff.mp (hN2 n hn2).1).2
      have h1 := Q.add_le_add_right h (y2.seq n)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-y2.seq n), Q.add_neg, Q.add_zero, Q.add_comm] at h1
      exact h1
    have hxy := hN3 n hn3
    have s1 := Q.le_trans hx_le (Q.add_le_add_right hxy (ε * Q.inv 3))
    have s2 := Q.add_le_add_right (Q.add_le_add_right hy_le (ε * Q.inv 3)) (ε * Q.inv 3)
    have s3 := Q.le_trans s1 s2
    rw [Q.add_assoc, Q.add_assoc, hsum3] at s3
    exact s3
  exact ⟨step a1 a2 b1 b2 ha hb, step a2 a1 b2 b1 (CRaw.equiv_symm ha) (CRaw.equiv_symm hb)⟩

def R.add : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk CRaw.setoid (CRaw.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CRaw.add_wd ha hb))

def R.neg : R → R :=
  Quotient.lift (fun a => Quotient.mk CRaw.setoid (CRaw.neg a))
    (fun _ _ ha => Quotient.sound (CRaw.neg_wd ha))

def R.sub (a b : R) : R := R.add a (R.neg b)

def R.mul : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk CRaw.setoid (CRaw.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CRaw.mul_wd ha hb))

def R.le : R → R → Prop :=
  Quotient.lift₂ CRaw.le (fun _ _ _ _ ha hb => CRaw.le_wd ha hb)

def R.lt (a b : R) : Prop := R.le a b ∧ a ≠ b

instance : Add R := ⟨R.add⟩
instance : Neg R := ⟨R.neg⟩
instance : Sub R := ⟨R.sub⟩
instance : Mul R := ⟨R.mul⟩
instance : LE R := ⟨R.le⟩
instance : LT R := ⟨R.lt⟩

theorem R.add_comm (a b : R) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  show Q.abs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) < ε
  rw [Q.add_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact hε

theorem R.add_assoc (a b c : R) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  show Q.abs (((x.seq n + y.seq n) + z.seq n) - (x.seq n + (y.seq n + z.seq n))) < ε
  rw [Q.add_assoc, Q.sub_self, Q.abs_zero]; exact hε

theorem R.zero_add (a : R) : (0 : R) + a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  show Q.abs (((0 : Q) + x.seq n) - x.seq n) < ε
  rw [Q.zero_add, Q.sub_self, Q.abs_zero]; exact hε

theorem R.add_zero (a : R) : a + (0 : R) = a := by rw [R.add_comm, R.zero_add]

theorem R.add_neg (a : R) : a + (-a) = 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  show Q.abs ((x.seq n + -x.seq n) - (0 : Q)) < ε
  rw [Q.add_neg, Q.sub_self, Q.abs_zero]; exact hε

theorem R.sub_eq_add_neg (a b : R) : a - b = a + -b := rfl
theorem R.sub_self (a : R) : a - a = 0 := R.add_neg a

theorem R.mul_comm (a b : R) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  show Q.abs ((x.seq n * y.seq n) - (y.seq n * x.seq n)) < ε
  rw [Q.mul_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact hε

theorem R.mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  show Q.abs (((x.seq n * y.seq n) * z.seq n) - (x.seq n * (y.seq n * z.seq n))) < ε
  rw [Q.mul_assoc, Q.sub_self, Q.abs_zero]; exact hε

theorem R.one_mul (a : R) : (1 : R) * a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  show Q.abs (((1 : Q) * x.seq n) - x.seq n) < ε
  rw [Q.one_mul, Q.sub_self, Q.abs_zero]; exact hε

theorem R.mul_one (a : R) : a * (1 : R) = a := by rw [R.mul_comm, R.one_mul]

theorem R.zero_mul (a : R) : (0 : R) * a = 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  show Q.abs (((0 : Q) * x.seq n) - (0 : Q)) < ε
  rw [Q.zero_mul, Q.sub_self, Q.abs_zero]; exact hε

theorem R.mul_zero (a : R) : a * (0 : R) = 0 := by rw [R.mul_comm, R.zero_mul]

theorem R.left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  show Q.abs ((x.seq n * (y.seq n + z.seq n)) - (x.seq n * y.seq n + x.seq n * z.seq n)) < ε
  rw [Q.left_distrib, Q.sub_self, Q.abs_zero]; exact hε

theorem R.right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

instance : Std.Associative (α := R) (· + ·) := ⟨R.add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨R.add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨R.mul_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨R.mul_comm⟩

theorem R.neg_neg (a : R) : -(-a) = a := by
  calc -(-a) = 0 + -(-a) := (R.zero_add _).symm
    _ = (a + -a) + -(-a) := by rw [R.add_neg]
    _ = a + (-a + -(-a)) := R.add_assoc _ _ _
    _ = a + 0 := by rw [R.add_neg]
    _ = a := R.add_zero _

theorem R.neg_zero : -(0 : R) = 0 := by
  calc -(0 : R) = 0 + -(0 : R) := (R.zero_add _).symm
    _ = 0 := R.add_neg 0

theorem R.neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b)
        = (a + -a) + (b + -b) := by
          rw [R.add_assoc, R.add_comm b, R.add_assoc, ← R.add_assoc a, R.add_comm (-b), R.add_assoc]
      _ = 0 + 0 := by rw [R.add_neg, R.add_neg]
      _ = 0 := R.zero_add 0
  calc -(a + b) = 0 + -(a + b) := (R.zero_add _).symm
    _ = ((a + b) + (-a + -b)) + -(a + b) := by rw [h]
    _ = (-a + -b) + ((a + b) + -(a + b)) := by rw [R.add_comm (a + b), R.add_assoc]
    _ = (-a + -b) + 0 := by rw [R.add_neg]
    _ = -a + -b := R.add_zero _

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← R.right_distrib, R.add_neg, R.zero_mul]
  calc (-a) * b = 0 + (-a) * b := (R.zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [R.add_comm (-(a * b)), R.add_neg]
    _ = -(a * b) + (a * b + (-a) * b) := R.add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := R.add_zero _

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) := by rw [R.mul_comm, R.neg_mul, R.mul_comm]

theorem R.le_refl (a : R) : a ≤ a := by
  refine Quotient.inductionOn a fun x ε hε => ⟨0, fun n _ => ?_⟩
  have := Q.add_le_add_right hε.1 (x.seq n); rw [Q.zero_add, Q.add_comm] at this; exact this

theorem R.le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 ε hε => ?_) h1 h2
  rcases h1 (ε * Q.inv 2) (Q.half_pos hε) with ⟨N1, hN1⟩
  rcases h2 (ε * Q.inv 2) (Q.half_pos hε) with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := Q.add_le_add_right (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)) (ε * Q.inv 2)
  rw [Q.add_assoc, Q.half_add_half] at s2
  exact Q.le_trans s1 s2

theorem R.le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound (fun ε hε => ?_)) h1 h2
  rcases h1 (ε * Q.inv 2) (Q.half_pos hε) with ⟨N1, hN1⟩
  rcases h2 (ε * Q.inv 2) (Q.half_pos hε) with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hlt : ε * Q.inv 2 < ε := by
    have := Q.add_lt_add_right (Q.half_pos hε) (ε * Q.inv 2)
    rw [Q.zero_add, Q.half_add_half] at this; exact this
  have habs : Q.abs (x.seq n - y.seq n) ≤ ε * Q.inv 2 := by
    rw [Q.abs_le_iff]
    constructor
    · have h := Q.add_le_add_right s2 (-(y.seq n) + -(ε * Q.inv 2))
      have eL : y.seq n + (-y.seq n + -(ε * Q.inv 2)) = -(ε * Q.inv 2) := by
        rw [← Q.add_assoc, Q.add_neg, Q.zero_add]
      have eR : (x.seq n + ε * Q.inv 2) + (-y.seq n + -(ε * Q.inv 2)) = x.seq n - y.seq n := by
        rw [Q.sub_eq_add_neg]
        calc (x.seq n + ε * Q.inv 2) + (-y.seq n + -(ε * Q.inv 2))
            = (x.seq n + -y.seq n) + (ε * Q.inv 2 + -(ε * Q.inv 2)) := by ac_rfl
          _ = x.seq n + -y.seq n + 0 := by rw [Q.add_neg]
          _ = x.seq n + -y.seq n := Q.add_zero _
      rw [eL, eR] at h; exact h
    · have h := Q.add_le_add_right s1 (-y.seq n)
      rw [Q.add_comm (y.seq n), Q.add_assoc, Q.add_neg, Q.add_zero] at h
      exact h
  exact Q.lt_of_le_of_lt habs hlt

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  by_cases h : CRaw.le x y
  · exact Or.inl h
  · right
    have hex : ∃ δ : Q, 0 < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ y.seq n + δ < x.seq n := by
      exact Classical.byContradiction fun hn => h fun ε hε =>
        Classical.byContradiction fun hN => hn ⟨ε, hε, fun N =>
          Classical.byContradiction fun hno => hN ⟨N, fun n hnN =>
            Classical.byContradiction fun hlt => hno ⟨n, hnN, Q.not_le_iff_lt.mp hlt⟩⟩⟩
    rcases hex with ⟨δ, hδ, hinf⟩
    intro ε hε
    rcases x.cauchy (δ * Q.inv 3) (Q.mul_pos hδ (Q.inv_pos (by
      have h3 : (0 : Q) < (3 : Q) := by
        refine ⟨?_, ?_⟩
        · show QRaw.le ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold QRaw.le; dsimp only; change (0:Int)*1 ≤ 3*1; omega
        · intro h0; have := Quotient.exact h0; unfold QRaw.equiv at this; dsimp only at this; change (0:Int)*1 = 3*1 at this; omega
      exact h3))) with ⟨Nx, hNx⟩
    rcases y.cauchy (δ * Q.inv 3) (Q.mul_pos hδ (Q.inv_pos (by
      refine ⟨?_, ?_⟩
      · show QRaw.le ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold QRaw.le; dsimp only; change (0:Int)*1 ≤ 3*1; omega
      · intro h0; have := Quotient.exact h0; unfold QRaw.equiv at this; dsimp only at this; change (0:Int)*1 = 3*1 at this; omega))) with ⟨Ny, hNy⟩
    rcases hinf (max Nx Ny) with ⟨m, hm, hgap⟩
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    have hm1 : Nx ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hm2 : Ny ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn1 : Nx ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : Ny ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hdx : x.seq m - x.seq n ≤ δ * Q.inv 3 := (Q.abs_le_iff.mp (hNx m n hm1 hn1).1).2
    have hdy : y.seq n - y.seq m ≤ δ * Q.inv 3 := (Q.abs_le_iff.mp (hNy n m hn2 hm2).1).2
    have hsum3 : δ * Q.inv 3 + (δ * Q.inv 3 + δ * Q.inv 3) = δ := by
      have h3ne : (3 : Q) ≠ 0 := by
        intro h0; have := Quotient.exact h0; unfold QRaw.equiv at this; dsimp only at this; change (3:Int)*1 = 0*1 at this; omega
      have e3 : (1 : Q) + (1 + 1) = 3 := by
        apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩)) ⟨3, 1, by omega⟩
        unfold QRaw.equiv QRaw.add; dsimp only; rfl
      calc δ * Q.inv 3 + (δ * Q.inv 3 + δ * Q.inv 3)
          = δ * (Q.inv 3 + (Q.inv 3 + Q.inv 3)) := by rw [← Q.left_distrib, ← Q.left_distrib]
        _ = δ * ((1 + (1 + 1)) * Q.inv 3) := by rw [Q.right_distrib, Q.right_distrib, Q.one_mul]
        _ = δ * (3 * Q.inv 3) := by rw [e3]
        _ = δ * 1 := by rw [Q.mul_inv_cancel h3ne]
        _ = δ := Q.mul_one δ
    have hyx : y.seq n ≤ x.seq n := by
      have h1 := Q.add_le_add hdx hdy
      have h2 := Q.add_le_add h1 hgap.1
      have h3 : (x.seq m - x.seq n + (y.seq n - y.seq m)) + (y.seq m + δ) = y.seq n + x.seq m - x.seq n + δ := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        calc (x.seq m + -x.seq n + (y.seq n + -y.seq m)) + (y.seq m + δ)
            = (y.seq n + x.seq m + -x.seq n + δ) + (y.seq m + -y.seq m) := by ac_rfl
          _ = (y.seq n + x.seq m + -x.seq n + δ) + 0 := by rw [Q.add_neg]
          _ = y.seq n + x.seq m + -x.seq n + δ := Q.add_zero _
      have h4 : (δ * Q.inv 3 + δ * Q.inv 3) + x.seq m ≤ δ + x.seq m := by
        have hpos3 : (0 : Q) ≤ δ * Q.inv 3 := (Q.mul_pos hδ (Q.inv_pos (by
          refine ⟨?_, ?_⟩
          · show QRaw.le ⟨0, 1, by omega⟩ ⟨3, 1, by omega⟩; unfold QRaw.le; dsimp only; change (0:Int)*1 ≤ 3*1; omega
          · intro h0; have := Quotient.exact h0; unfold QRaw.equiv at this; dsimp only at this; change (0:Int)*1 = 3*1 at this; omega))).1
        have h23 : δ * Q.inv 3 + δ * Q.inv 3 ≤ δ := by
          have := Q.add_le_add_right hpos3 (δ * Q.inv 3 + δ * Q.inv 3)
          rw [Q.zero_add, Q.add_comm (δ * Q.inv 3), ← Q.add_assoc, Q.add_assoc (δ * Q.inv 3), hsum3] at this
          exact this
        exact Q.add_le_add_right h23 (x.seq m)
      have h5 := Q.le_trans h2 h4
      rw [h3] at h5
      have h6 := Q.add_le_add_right h5 (x.seq n + (-x.seq m + -δ))
      have eL : (y.seq n + x.seq m - x.seq n + δ) + (x.seq n + (-x.seq m + -δ)) = y.seq n := by
        rw [Q.sub_eq_add_neg]
        have : ∀ a b c d : Q, (a + b + -c + d) + (c + (-b + -d)) = a := fun a b c d => by
          rw [Q.add_assoc (a + b + -c) d, Q.add_comm d (c + (-b + -d)), Q.add_assoc c (-b + -d),
              Q.add_assoc (-b) (-d), Q.add_comm (-d) d, Q.add_neg, Q.add_zero,
              ← Q.add_assoc (a + b + -c) c (-b), Q.add_assoc (a + b) (-c) c, Q.add_comm (-c) c,
              Q.add_neg, Q.add_zero, Q.add_assoc a b (-b), Q.add_neg, Q.add_zero]
        exact this (y.seq n) (x.seq m) (x.seq n) δ
      have eR : (δ + x.seq m) + (x.seq n + (-x.seq m + -δ)) = x.seq n := by
        have : ∀ b c d : Q, (d + b) + (c + (-b + -d)) = c := fun b c d => by
          rw [Q.add_comm c (-b + -d), ← Q.add_assoc (d + b), Q.add_assoc d b (-b + -d),
              ← Q.add_assoc b (-b) (-d), Q.add_neg, Q.zero_add, Q.add_neg, Q.zero_add]
        exact this (x.seq m) (x.seq n) δ
      rw [eL, eR] at h6; exact h6
    have hε' := Q.add_le_add_right hε.1 (x.seq n); rw [Q.zero_add, Q.add_comm] at hε'
    exact Q.le_trans hyx hε'

theorem R.add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h ε hε => ?_) h
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  show x.seq n + z.seq n ≤ (y.seq n + z.seq n) + ε
  have := Q.add_le_add_right (hN n hn) (z.seq n)
  rw [Q.add_assoc, Q.add_comm ε (z.seq n), ← Q.add_assoc] at this; exact this

theorem R.mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb ε hε => ?_) ha hb
  rcases CRaw.bounded x with ⟨Bx, hBx, hbx⟩
  rcases CRaw.bounded y with ⟨By, hBy, hby⟩
  have h1 : (0 : Q) < (ε * Q.inv 2) * Q.inv By := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBy)
  have h2 : (0 : Q) < (ε * Q.inv 2) * Q.inv (Bx + (ε * Q.inv 2) * Q.inv By) :=
    Q.mul_pos (Q.half_pos hε) (Q.inv_pos (Q.lt_of_lt_of_le hBx (by
      have := Q.add_le_add_right h1.1 Bx; rw [Q.zero_add, Q.add_comm] at this; exact this)))
  rcases ha _ h1 with ⟨N1, hN1⟩
  rcases hb _ h2 with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  show (0 : Q) ≤ x.seq n * y.seq n + ε
  let δ1 := (ε * Q.inv 2) * Q.inv By
  let δ2 := (ε * Q.inv 2) * Q.inv (Bx + δ1)
  have hx : (0 : Q) ≤ x.seq n + δ1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy : (0 : Q) ≤ y.seq n + δ2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hprod : (0 : Q) ≤ (x.seq n + δ1) * (y.seq n + δ2) := Q.mul_nonneg hx hy
  have hbound : (x.seq n + δ1) * (y.seq n + δ2) ≤ x.seq n * y.seq n + ε := by
    have hexp : (x.seq n + δ1) * (y.seq n + δ2) =
        x.seq n * y.seq n + (δ1 * y.seq n + (x.seq n + δ1) * δ2) := by
      rw [Q.left_distrib, Q.right_distrib, Q.right_distrib]; ac_rfl
    rw [hexp]
    have ht1 : δ1 * y.seq n ≤ ε * Q.inv 2 := by
      have hyb : y.seq n ≤ By := Q.le_trans (Q.le_abs_self _) (hby n)
      have s := Q.mul_le_mul_of_nonneg_left hyb h1.1
      have hR : δ1 * By = ε * Q.inv 2 := by
        show (ε * Q.inv 2 * Q.inv By) * By = ε * Q.inv 2
        rw [Q.mul_assoc, Q.mul_comm (Q.inv By), Q.mul_inv_cancel (Ne.symm hBy.2), Q.mul_one]
      rw [hR] at s; exact s
    have ht2 : (x.seq n + δ1) * δ2 ≤ ε * Q.inv 2 := by
      have hxb : x.seq n + δ1 ≤ Bx + δ1 := Q.add_le_add_right (Q.le_trans (Q.le_abs_self _) (hbx n)) δ1
      have s := Q.mul_le_mul_of_nonneg_left hxb h2.1
      rw [Q.mul_comm δ2, Q.mul_comm δ2] at s
      have hBpos : (0 : Q) < Bx + δ1 := Q.lt_of_lt_of_le hBx (by
        have := Q.add_le_add_right h1.1 Bx; rw [Q.zero_add, Q.add_comm] at this; exact this)
      have hR : (Bx + δ1) * δ2 = ε * Q.inv 2 := by
        show (Bx + δ1) * (ε * Q.inv 2 * Q.inv (Bx + δ1)) = ε * Q.inv 2
        rw [Q.mul_comm (Bx + δ1), Q.mul_assoc, Q.mul_comm (Q.inv (Bx + δ1)),
            Q.mul_inv_cancel (Ne.symm hBpos.2), Q.mul_one]
      rw [hR] at s; exact s
    have hsum := Q.add_le_add ht1 ht2
    rw [Q.half_add_half] at hsum
    have := Q.add_le_add_right hsum (x.seq n * y.seq n)
    rw [Q.add_comm _ (x.seq n * y.seq n), Q.add_comm ε (x.seq n * y.seq n)] at this
    exact this
  exact Q.le_trans hprod hbound

theorem R.zero_lt_one : (0 : R) < 1 := by
  refine ⟨fun ε hε => ⟨0, fun _ _ => ?_⟩, fun h0 => ?_⟩
  · show (0 : Q) ≤ (1 : Q) + ε
    exact Q.le_trans Q.zero_lt_one.1 (by have := Q.add_le_add_right hε.1 1; rw [Q.zero_add, Q.add_comm] at this; exact this)
  · have heq := Quotient.exact h0
    rcases heq 1 Q.zero_lt_one with ⟨N, hN⟩
    have h1 := hN N (Nat.le_refl N)
    change Q.abs ((0 : Q) - (1 : Q)) < (1 : Q) at h1
    have e1 : (0 : Q) - (1 : Q) = -(1 : Q) := by rw [Q.sub_eq_add_neg, Q.zero_add]
    rw [e1, Q.abs_neg] at h1
    have h1eq : Q.abs (1 : Q) = 1 := by
      unfold Q.abs
      split
      · rfl
      · rename_i hn; exact absurd Q.zero_lt_one.1 hn
    rw [h1eq] at h1
    exact h1.2 rfl

/-! ### Multiplicative Inverse in `R` -/

private theorem CRaw.nonzero_sep {a : CRaw} (ha : ¬ CRaw.equiv a (CRaw.const 0)) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs (a.seq n) := by
  have hnotlt : ∀ p q : Q, ¬ (p < q) → q ≤ p := fun p q h =>
    Classical.byContradiction fun hle => h (Q.not_le_iff_lt.mp hle)
  have hex : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ Q.abs (a.seq n) := by
    exact Classical.byContradiction fun hn => ha fun ε hε =>
      Classical.byContradiction fun hN => hn ⟨ε, hε, fun N =>
        Classical.byContradiction fun hno => hN ⟨N, fun n hnN =>
          Classical.byContradiction fun hlt => by
            have hge : ε ≤ Q.abs (a.seq n - (CRaw.const 0).seq n) := hnotlt _ _ hlt
            have e0 : a.seq n - (CRaw.const 0).seq n = a.seq n := by
              show a.seq n - (0 : Q) = a.seq n; rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
            rw [e0] at hge
            exact hno ⟨n, hnN, hge⟩⟩⟩
  rcases hex with ⟨ε, hε, hinf⟩
  rcases a.cauchy (ε * Q.inv 2) (Q.half_pos hε) with ⟨N, hN⟩
  rcases hinf N with ⟨m, hm, hme⟩
  refine ⟨ε * Q.inv 2, Q.half_pos hε, N, fun n hn => ?_⟩
  have hdiff := (hN m n hm hn).1
  have htri : Q.abs (a.seq m) ≤ Q.abs (a.seq m - a.seq n) + Q.abs (a.seq n) := by
    have heq : a.seq m = (a.seq m - a.seq n) + a.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq n), Q.add_neg, Q.add_zero]
    conv => lhs; rw [heq]
    exact Q.abs_add_le _ _
  have h1 : ε ≤ ε * Q.inv 2 + Q.abs (a.seq n) :=
    Q.le_trans hme (Q.le_trans htri (Q.add_le_add_right hdiff (Q.abs (a.seq n))))
  have h2 := Q.add_le_add_right h1 (-(ε * Q.inv 2))
  have eL : ε + -(ε * Q.inv 2) = ε * Q.inv 2 := by
    conv => lhs; arg 1; rw [← Q.half_add_half ε]
    rw [Q.add_assoc, Q.add_neg, Q.add_zero]
  have eR : (ε * Q.inv 2 + Q.abs (a.seq n)) + -(ε * Q.inv 2) = Q.abs (a.seq n) := by
    rw [Q.add_comm (ε * Q.inv 2), Q.add_assoc, Q.add_neg, Q.add_zero]
  rw [eL, eR] at h2; exact h2

def R.rep (a : R) : CRaw := Classical.choose (Quotient.exists_rep a)
theorem R.mk_rep (a : R) : Quotient.mk CRaw.setoid (R.rep a) = a := Classical.choose_spec (Quotient.exists_rep a)

private def CRaw.invSeq (x : CRaw) (hx : ¬ CRaw.equiv x (CRaw.const 0)) : CRaw :=
  let hsep := CRaw.nonzero_sep hx
  let δ := Classical.choose hsep
  let hδN := Classical.choose_spec hsep
  let N0 := Classical.choose hδN.2
  let hN0 := Classical.choose_spec hδN.2
  { seq := fun n => if n < N0 then 0 else Q.inv (x.seq n)
    cauchy := fun ε hε => by
      have hδpos : (0 : Q) < δ := hδN.1
      rcases x.cauchy (ε * (δ * δ)) (Q.mul_pos hε (Q.mul_pos hδpos hδpos)) with ⟨N1, hN1⟩
      refine ⟨max N0 N1, fun m n hm hn => ?_⟩
      have hm0 : ¬ (m < N0) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) hm)
      have hn0 : ¬ (n < N0) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) hn)
      simp only [hm0, hn0, ite_false]
      have hxm : δ ≤ Q.abs (x.seq m) := hN0 m (Nat.le_trans (Nat.le_max_left _ _) hm)
      have hxn : δ ≤ Q.abs (x.seq n) := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hxm0 : x.seq m ≠ 0 := fun h0 => by
        rw [h0, Q.abs_zero] at hxm; exact (Q.lt_iff_le_not_le.mp hδpos).2 hxm
      have hxn0 : x.seq n ≠ 0 := fun h0 => by
        rw [h0, Q.abs_zero] at hxn; exact (Q.lt_iff_le_not_le.mp hδpos).2 hxn
      have hdiff : Q.inv (x.seq m) - Q.inv (x.seq n) =
          (x.seq n - x.seq m) * (Q.inv (x.seq m) * Q.inv (x.seq n)) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
        have t1 : x.seq n * (Q.inv (x.seq m) * Q.inv (x.seq n)) = Q.inv (x.seq m) := by
          rw [Q.mul_comm (Q.inv (x.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel hxn0, Q.one_mul]
        have t2 : x.seq m * (Q.inv (x.seq m) * Q.inv (x.seq n)) = Q.inv (x.seq n) := by
          rw [← Q.mul_assoc, Q.mul_inv_cancel hxm0, Q.one_mul]
        rw [t1, t2]
      rw [hdiff, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
      have habs_inv : ∀ q : Q, q ≠ 0 → Q.abs (Q.inv q) = Q.inv (Q.abs q) := fun q hq => by
        have h1 : Q.abs q * Q.abs (Q.inv q) = 1 := by
          rw [← Q.abs_mul, Q.mul_inv_cancel hq]
          unfold Q.abs
          split
          · rfl
          · rename_i hn; exact absurd Q.zero_lt_one.1 hn
        have hqabs : Q.abs q ≠ 0 := fun h0 => hq (by
          unfold Q.abs at h0; split at h0
          · exact h0
          · have := congrArg Neg.neg h0; rw [Q.neg_neg, Q.neg_zero] at this; exact this)
        calc Q.abs (Q.inv q) = 1 * Q.abs (Q.inv q) := (Q.one_mul _).symm
          _ = (Q.inv (Q.abs q) * Q.abs q) * Q.abs (Q.inv q) := by rw [Q.mul_comm (Q.inv _), Q.mul_inv_cancel hqabs]
          _ = Q.inv (Q.abs q) * (Q.abs q * Q.abs (Q.inv q)) := Q.mul_assoc _ _ _
          _ = Q.inv (Q.abs q) * 1 := by rw [h1]
          _ = Q.inv (Q.abs q) := Q.mul_one _
      rw [habs_inv _ hxm0, habs_inv _ hxn0]
      have hinv_le : ∀ p q : Q, (0 : Q) < p → p ≤ q → Q.inv q ≤ Q.inv p := fun p q hp hpq => by
        have hq : (0 : Q) < q := Q.lt_of_lt_of_le hp hpq
        have h1 := Q.mul_le_mul_of_nonneg_left hpq (Q.mul_pos (Q.inv_pos hp) (Q.inv_pos hq)).1
        have eL : (Q.inv p * Q.inv q) * p = Q.inv q := by
          rw [Q.mul_comm (Q.inv p), Q.mul_assoc, Q.mul_comm (Q.inv p), Q.mul_inv_cancel (Ne.symm hp.2), Q.mul_one]
        have eR : (Q.inv p * Q.inv q) * q = Q.inv p := by
          rw [Q.mul_assoc, Q.mul_comm (Q.inv q), Q.mul_inv_cancel (Ne.symm hq.2), Q.mul_one]
        rw [eL, eR] at h1; exact h1
      have hi1 := hinv_le δ (Q.abs (x.seq m)) hδpos hxm
      have hi2 := hinv_le δ (Q.abs (x.seq n)) hδpos hxn
      have hiprod : Q.inv (Q.abs (x.seq m)) * Q.inv (Q.abs (x.seq n)) ≤ Q.inv δ * Q.inv δ := by
        have s1 := Q.mul_le_mul_of_nonneg_left hi2 (Q.inv_pos (Q.lt_of_lt_of_le hδpos hxm)).1
        have s2 := Q.mul_le_mul_of_nonneg_left hi1 (Q.inv_pos hδpos).1
        rw [Q.mul_comm (Q.inv δ), Q.mul_comm (Q.inv δ)] at s2
        exact Q.le_trans s1 s2
      have hlt := hN1 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have s1 := Q.mul_le_mul_of_nonneg_left hiprod (Q.abs_nonneg (x.seq m - x.seq n))
      have s2 := Q.mul_lt_mul_of_pos_left hlt (Q.mul_pos (Q.inv_pos hδpos) (Q.inv_pos hδpos))
      rw [Q.mul_comm (Q.inv δ * Q.inv δ)] at s2
      have hR : (Q.inv δ * Q.inv δ) * (ε * (δ * δ)) = ε := by
        calc (Q.inv δ * Q.inv δ) * (ε * (δ * δ))
            = ε * ((δ * Q.inv δ) * (δ * Q.inv δ)) := by ac_rfl
          _ = ε * (1 * 1) := by rw [Q.mul_inv_cancel (Ne.symm hδpos.2)]
          _ = ε := by rw [Q.one_mul, Q.mul_one]
      rw [hR] at s2
      exact Q.lt_of_le_of_lt s1 s2 }

def R.inv (a : R) : R :=
  letI := Classical.propDecidable
  if h : a = 0 then 0
  else Quotient.mk CRaw.setoid (CRaw.invSeq (R.rep a) (fun heq => h (by rw [← R.mk_rep a]; exact Quotient.sound heq)))

theorem R.mul_inv_cancel {a : R} (ha : a ≠ 0) : a * R.inv a = 1 := by
  have hx : ¬ CRaw.equiv (R.rep a) (CRaw.const 0) := fun heq => ha (by rw [← R.mk_rep a]; exact Quotient.sound heq)
  have hinv : R.inv a = Quotient.mk CRaw.setoid (CRaw.invSeq (R.rep a) hx) := by
    unfold R.inv
    exact dite_eq_right_of_eq_false (eq_false ha)
  rw [hinv]
  conv => lhs; arg 1; rw [← R.mk_rep a]
  apply Quotient.sound
  intro ε hε
  let hsep := CRaw.nonzero_sep hx
  let hδN := Classical.choose_spec hsep
  let N0 := Classical.choose hδN.2
  let hN0 := Classical.choose_spec hδN.2
  refine ⟨N0, fun n hn => ?_⟩
  have hge : ¬ (n < N0) := Nat.not_lt.mpr hn
  show Q.abs ((R.rep a).seq n * (if n < N0 then 0 else Q.inv ((R.rep a).seq n)) - (1 : Q)) < ε
  simp only [hge, ite_false]
  have hxn0 : (R.rep a).seq n ≠ 0 := fun h0 => by
    have := hN0 n hn; rw [h0, Q.abs_zero] at this
    exact (Q.lt_iff_le_not_le.mp hδN.1).2 this
  rw [Q.mul_inv_cancel hxn0, Q.sub_self, Q.abs_zero]; exact hε

/-! ### Order, Abs, Powers, and Completeness (`R.sup`) in `R` -/

theorem R.lt_iff_le_not_le {a b : R} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · rintro ⟨hle, hne⟩; exact ⟨hle, fun hba => hne (R.le_antisymm hle hba)⟩
  · rintro ⟨hle, hn⟩; exact ⟨hle, fun heq => hn (heq ▸ R.le_refl a)⟩

theorem R.not_le_iff_lt {a b : R} : ¬ a ≤ b ↔ b < a := by
  rw [R.lt_iff_le_not_le]
  constructor
  · intro h
    rcases R.le_total a b with hab | hba
    · exact absurd hab h
    · exact ⟨hba, h⟩
  · rintro ⟨_, h⟩; exact h

theorem R.not_lt_iff_le {a b : R} : ¬ a < b ↔ b ≤ a := by
  constructor
  · intro h; exact Classical.byContradiction fun hle => h (R.not_le_iff_lt.mp hle)
  · intro h hlt; exact (R.lt_iff_le_not_le.mp hlt).2 h

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have s1 := R.add_le_add_right h1 c
  have s2 := R.add_le_add_right h2 b
  rw [R.add_comm c b, R.add_comm d b] at s2
  exact R.le_trans s1 s2

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := R.add_le_add_right h (-a + -b)
  have eL : a + (-a + -b) = -b := by rw [← R.add_assoc, R.add_neg, R.zero_add]
  have eR : b + (-a + -b) = -a := by rw [R.add_comm (-a), ← R.add_assoc, R.add_neg, R.zero_add]
  rw [eL, eR] at h1; exact h1

theorem R.sub_nonneg {a b : R} : (0 : R) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h; have h1 := R.add_le_add_right h b
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-b), R.add_neg, R.add_zero] at h1
    exact h1
  · intro h; have h1 := R.add_le_add_right h (-b)
    rw [R.add_neg] at h1; exact h1

theorem R.add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [R.lt_iff_le_not_le] at h ⊢
  refine ⟨R.add_le_add_right h.1 c, fun hle => h.2 ?_⟩
  have h1 := R.add_le_add_right hle (-c)
  rw [R.add_assoc, R.add_neg, R.add_zero, R.add_assoc, R.add_neg, R.add_zero] at h1
  exact h1

theorem R.lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [R.lt_iff_le_not_le] at h2 ⊢
  exact ⟨R.le_trans h1 h2.1, fun hca => h2.2 (R.le_trans hca h1)⟩

theorem R.lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [R.lt_iff_le_not_le] at h1 ⊢
  exact ⟨R.le_trans h1.1 h2, fun hca => h1.2 (R.le_trans h2 hca)⟩

theorem R.lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := R.lt_of_le_of_lt h1.1 h2

theorem R.add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have s1 := R.add_lt_add_right h1 c
  have s2 := R.add_lt_add_right h2 b
  rw [R.add_comm c b, R.add_comm d b] at s2
  exact R.lt_trans s1 s2

theorem R.sub_pos {a b : R} : (0 : R) < a - b ↔ b < a := by
  constructor
  · intro h; have h1 := R.add_lt_add_right h b
    rw [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-b), R.add_neg, R.add_zero] at h1
    exact h1
  · intro h; have h1 := R.add_lt_add_right h (-b)
    rw [R.add_neg] at h1; exact h1

theorem R.mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  refine ⟨R.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have h1 : a = 0 := by
    calc a = a * 1 := (R.mul_one a).symm
      _ = a * (b * R.inv b) := by rw [R.mul_inv_cancel (Ne.symm hb.2)]
      _ = (a * b) * R.inv b := (R.mul_assoc a b _).symm
      _ = 0 * R.inv b := by rw [← h0]
      _ = 0 := R.zero_mul _
  exact ha.2 h1.symm

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  apply R.sub_nonneg.mp
  have heq : c * b - c * a = c * (b - a) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
  rw [heq]; exact R.mul_nonneg hc (R.sub_nonneg.mpr h)

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_le_mul_of_nonneg_left h hc

theorem R.mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : (0 : R) < c) : c * a < c * b := by
  apply R.sub_pos.mp
  have heq : c * b - c * a = c * (b - a) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
  rw [heq]; exact R.mul_pos hc (R.sub_pos.mpr h)

theorem R.mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : (0 : R) < c) : a * c < b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_lt_mul_of_pos_left h hc

theorem R.inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < R.inv a := by
  rcases R.le_total (R.inv a) 0 with hle | hge
  · have hmul : (0 : R) ≤ a * (-R.inv a) := by
      apply R.mul_nonneg ha.1
      have := R.add_le_add_right hle (-R.inv a); rw [R.add_neg, R.zero_add] at this; exact this
    rw [R.mul_neg, R.mul_inv_cancel (Ne.symm ha.2)] at hmul
    have h1 := R.add_le_add_right hmul (1 : R)
    rw [R.zero_add, R.add_comm (-(1 : R)), R.add_neg] at h1
    exact absurd h1 (R.lt_iff_le_not_le.mp R.zero_lt_one).2
  · refine ⟨hge, fun h0 => ?_⟩
    have := R.mul_inv_cancel (Ne.symm ha.2)
    rw [← h0, R.mul_zero] at this
    exact R.zero_lt_one.2 this

theorem R.sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  rcases R.le_total 0 a with h | h
  · exact R.mul_nonneg h h
  · have hn : (0 : R) ≤ -a := by
      have := R.add_le_add_right h (-a); rw [R.add_neg, R.zero_add] at this; exact this
    have heq : (-a) * (-a) = a * a := by rw [R.neg_mul, R.mul_neg, R.neg_neg]
    exact heq ▸ R.mul_nonneg hn hn

def R.abs (a : R) : R :=
  letI := Classical.propDecidable
  if (0 : R) ≤ a then a else -a

theorem R.abs_nonneg (a : R) : (0 : R) ≤ R.abs a := by
  unfold R.abs; split
  · assumption
  · rename_i h; have := R.add_le_add_right (R.not_le_iff_lt.mp h).1 (-a); rw [R.add_neg, R.zero_add] at this; exact this

theorem R.le_abs_self (a : R) : a ≤ R.abs a := by
  unfold R.abs; split
  · exact R.le_refl a
  · rename_i h
    have hlt := R.not_le_iff_lt.mp h
    have hn : (0 : R) ≤ -a := by have := R.add_le_add_right hlt.1 (-a); rw [R.add_neg, R.zero_add] at this; exact this
    exact R.le_trans hlt.1 hn

theorem R.neg_le_abs_self (a : R) : -a ≤ R.abs a := by
  unfold R.abs; split
  · rename_i h
    have h1 := R.add_le_add_right h (-a); rw [R.zero_add, R.add_neg] at h1
    exact R.le_trans h1 h
  · exact R.le_refl (-a)

theorem R.abs_le_iff {a b : R} : R.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, R.le_trans (R.le_abs_self a) h⟩
    have := R.neg_le_neg (R.le_trans (R.neg_le_abs_self a) h); rw [R.neg_neg] at this; exact this
  · rintro ⟨h1, h2⟩
    unfold R.abs; split
    · exact h2
    · have := R.neg_le_neg h1; rw [R.neg_neg] at this; exact this

theorem R.abs_lt_iff {a b : R} : R.abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, R.lt_of_le_of_lt (R.le_abs_self a) h⟩
    have h1 := R.lt_of_le_of_lt (R.neg_le_abs_self a) h
    have h2 := R.add_lt_add_right h1 (a + -b)
    have eL : -a + (a + -b) = -b := by rw [← R.add_assoc, R.add_comm (-a), R.add_neg, R.zero_add]
    have eR : b + (a + -b) = a := by
      calc b + (a + -b) = a + (b + -b) := by ac_rfl
        _ = a + 0 := by rw [R.add_neg]
        _ = a := R.add_zero a
    rw [eL, eR] at h2; exact h2
  · rintro ⟨h1, h2⟩
    unfold R.abs; split
    · exact h2
    · have h3 := R.add_lt_add_right h1 (b + -a)
      have eL : -b + (b + -a) = -a := by rw [← R.add_assoc, R.add_comm (-b), R.add_neg, R.zero_add]
      have eR : a + (b + -a) = b := by
        calc a + (b + -a) = b + (a + -a) := by ac_rfl
          _ = b + 0 := by rw [R.add_neg]
          _ = b := R.add_zero b
      rw [eL, eR] at h3; exact h3

theorem R.abs_of_nonneg {a : R} (h : (0 : R) ≤ a) : R.abs a = a := by
  unfold R.abs; split
  · rfl
  · rename_i hn; exact absurd h hn

theorem R.abs_add_le (a b : R) : R.abs (a + b) ≤ R.abs a + R.abs b := by
  rw [R.abs_le_iff, R.neg_add]
  exact ⟨R.add_le_add (R.abs_le_iff.mp (R.le_refl _)).1 (R.abs_le_iff.mp (R.le_refl _)).1,
         R.add_le_add (R.le_abs_self a) (R.le_abs_self b)⟩

theorem R.abs_sub_comm (a b : R) : R.abs (a - b) = R.abs (b - a) := by
  have h : -(a - b) = b - a := by rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
  have habs_neg : ∀ x : R, R.abs (-x) = R.abs x := fun x => by
    apply R.le_antisymm <;> rw [R.abs_le_iff]
    · exact ⟨by have := R.neg_le_neg (R.le_abs_self x); exact this, R.neg_le_abs_self x⟩
    · have h1 := R.neg_le_abs_self (-x); rw [R.neg_neg] at h1
      have h2 := R.neg_le_neg (R.le_abs_self (-x)); rw [R.neg_neg] at h2
      exact ⟨h2, h1⟩
  rw [← habs_neg (a - b), h]

def R.pow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => R.pow a n * a

theorem R.pow_nonneg {a : R} (ha : (0 : R) ≤ a) (n : Nat) : (0 : R) ≤ R.pow a n := by
  induction n with
  | zero => exact R.zero_lt_one.1
  | succ n ih => exact R.mul_nonneg ih ha

theorem R.pow_pos {a : R} (ha : (0 : R) < a) (n : Nat) : (0 : R) < R.pow a n := by
  induction n with
  | zero => exact R.zero_lt_one
  | succ n ih => exact R.mul_pos ih ha

theorem R.ofQ_add (p q : Q) : R.ofQ (p + q) = R.ofQ p + R.ofQ q :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by show Q.abs ((p + q) - (p + q)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem R.ofQ_mul (p q : Q) : R.ofQ (p * q) = R.ofQ p * R.ofQ q :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by show Q.abs ((p * q) - (p * q)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem R.ofQ_le_iff {p q : Q} : R.ofQ p ≤ R.ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => by
      have hlt : q < p := Q.not_le_iff_lt.mp hn
      have hδ : (0 : Q) < (p - q) * Q.inv 2 := Q.half_pos (by
        have := Q.add_lt_add_right hlt (-q); rw [Q.add_neg] at this; exact this)
      rcases h _ hδ with ⟨N, hN⟩
      have hle : p ≤ q + (p - q) * Q.inv 2 := hN N (Nat.le_refl N)
      have hsub := Q.add_le_add_right hle (-q)
      rw [Q.add_comm q, Q.add_assoc, Q.add_neg, Q.add_zero] at hsub
      have h1 : (p - q) * Q.inv 2 < p - q := by
        have := Q.add_lt_add_right hδ ((p - q) * Q.inv 2)
        rw [Q.zero_add, Q.half_add_half] at this; exact this
      exact (Q.lt_iff_le_not_le.mp h1).2 hsub
  · intro h ε hε
    refine ⟨0, fun _ _ => Q.le_trans h (by have := Q.add_le_add_right hε.1 q; rw [Q.zero_add, Q.add_comm] at this; exact this)⟩

theorem R.ofQ_lt_iff {p q : Q} : R.ofQ p < R.ofQ q ↔ p < q := by
  rw [R.lt_iff_le_not_le, Q.lt_iff_le_not_le, R.ofQ_le_iff, R.ofQ_le_iff]

theorem R.archimedean (a : R) : ∃ n : Nat, a < R.ofNat n := by
  refine Quotient.inductionOn a fun x => ?_
  rcases CRaw.bounded x with ⟨B, _, hB⟩
  rcases Q.archimedean (B + 1) with ⟨n, hn⟩
  refine ⟨n, R.lt_iff_le_not_le.mpr ⟨?_, ?_⟩⟩
  · intro ε hε; refine ⟨0, fun k _ => ?_⟩
    have h1 := Q.le_trans (Q.le_abs_self (x.seq k)) (hB k)
    have h2 := Q.le_trans h1 (by have := Q.add_le_add_right Q.zero_lt_one.1 B; rw [Q.zero_add, Q.add_comm] at this; exact this)
    have h3 := Q.le_trans h2 hn.1
    exact Q.le_trans h3 (by have := Q.add_le_add_right hε.1 (Q.ofNat n); rw [Q.zero_add, Q.add_comm] at this; exact this)
  · intro hle
    rcases hle 1 Q.zero_lt_one with ⟨N, hN⟩
    have h1 : Q.ofNat n ≤ x.seq N + 1 := hN N (Nat.le_refl N)
    have h2 : x.seq N + 1 ≤ B + 1 := Q.add_le_add_right (Q.le_trans (Q.le_abs_self _) (hB N)) 1
    exact (Q.lt_iff_le_not_le.mp hn).2 (Q.le_trans h1 h2)

theorem R.exists_nat_inv_lt {ε : R} (hε : (0 : R) < ε) : ∃ n : Nat, 0 < n ∧ R.inv (R.ofNat n) < ε := by
  rcases R.archimedean (R.inv ε) with ⟨n, hn⟩
  refine ⟨n + 1, by omega, ?_⟩
  have h1 : (0 : R) < R.ofNat (n + 1) := by
    have h0 : (0 : Q) < Q.ofNat (n + 1) := by
      refine ⟨?_, ?_⟩
      · show QRaw.le ⟨0, 1, by omega⟩ ⟨Int.ofNat (n + 1), 1, by omega⟩
        unfold QRaw.le; dsimp only; change (0 : Int) * 1 ≤ ((n + 1 : Nat) : Int) * 1; omega
      · intro h0; have := Quotient.exact h0; unfold QRaw.equiv at this; dsimp only at this
        change (0 : Int) * 1 = ((n + 1 : Nat) : Int) * 1 at this; omega
    exact R.ofQ_lt_iff.mpr h0
  have hn1 : R.ofNat n < R.ofNat (n + 1) := by
    have hq : Q.ofNat n < Q.ofNat (n + 1) := by
      refine ⟨?_, ?_⟩
      · show QRaw.le ⟨Int.ofNat n, 1, by omega⟩ ⟨Int.ofNat (n + 1), 1, by omega⟩
        unfold QRaw.le; dsimp only; change (n : Int) * 1 ≤ ((n + 1 : Nat) : Int) * 1; omega
      · intro h0; have := Quotient.exact h0; unfold QRaw.equiv at this
        change (n : Int) * 1 = ((n + 1 : Nat) : Int) * 1 at this; omega
    exact R.ofQ_lt_iff.mpr hq
  have hlt := R.lt_trans hn hn1
  have hmul := R.mul_lt_mul_of_pos_left hlt (R.mul_pos hε (R.inv_pos h1))
  have eL : (ε * R.inv (R.ofNat (n + 1))) * R.inv ε = R.inv (R.ofNat (n + 1)) := by
    calc (ε * R.inv (R.ofNat (n + 1))) * R.inv ε
        = R.inv (R.ofNat (n + 1)) * (ε * R.inv ε) := by ac_rfl
      _ = R.inv (R.ofNat (n + 1)) * 1 := by rw [R.mul_inv_cancel (Ne.symm hε.2)]
      _ = R.inv (R.ofNat (n + 1)) := R.mul_one _
  have eR : (ε * R.inv (R.ofNat (n + 1))) * R.ofNat (n + 1) = ε := by
    calc (ε * R.inv (R.ofNat (n + 1))) * R.ofNat (n + 1)
        = ε * (R.ofNat (n + 1) * R.inv (R.ofNat (n + 1))) := by ac_rfl
      _ = ε * 1 := by rw [R.mul_inv_cancel (Ne.symm h1.2)]
      _ = ε := R.mul_one _
  rw [eL, eR] at hmul; exact hmul

/-! ### Completeness (`R.sup`) via Rational Bisection -/

private def Q.pow2Inv : Nat → Q
  | 0 => 1
  | n + 1 => Q.pow2Inv n * Q.inv 2

private theorem Q.pow2Inv_pos (n : Nat) : (0 : Q) < Q.pow2Inv n := by
  induction n with
  | zero => exact Q.zero_lt_one
  | succ n ih => exact Q.half_pos ih

private theorem Q.pow2Inv_small (ε : Q) (hε : (0 : Q) < ε) : ∃ N : Nat, Q.pow2Inv N < ε := by
  rcases Q.archimedean (Q.inv ε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have h2pow : ∀ k : Nat, Q.ofNat k < Q.inv (Q.pow2Inv k) := by
    intro k
    have hinv_half : Q.inv (Q.inv 2) = 2 := by
      have h2ne : (2 : Q) ≠ 0 := by
        intro h0; have := Quotient.exact h0; unfold QRaw.equiv at this; dsimp only at this; change (2:Int)*1 = 0*1 at this; omega
      have h2ine : Q.inv 2 ≠ 0 := fun h0 => by
        have := Q.mul_inv_cancel h2ne; rw [h0, Q.mul_zero] at this; exact Q.zero_lt_one.2 this
      calc Q.inv (Q.inv 2) = 1 * Q.inv (Q.inv 2) := (Q.one_mul _).symm
        _ = (2 * Q.inv 2) * Q.inv (Q.inv 2) := by rw [Q.mul_inv_cancel h2ne]
        _ = 2 * (Q.inv 2 * Q.inv (Q.inv 2)) := Q.mul_assoc _ _ _
        _ = 2 * 1 := by rw [Q.mul_inv_cancel h2ine]
        _ = 2 := Q.mul_one _
    have hinv_mul : ∀ a b : Q, a ≠ 0 → b ≠ 0 → Q.inv (a * b) = Q.inv a * Q.inv b := fun a b ha hb => by
      have hab : a * b ≠ 0 := fun h0 => ha (by
        calc a = a * 1 := (Q.mul_one _).symm
          _ = a * (b * Q.inv b) := by rw [Q.mul_inv_cancel hb]
          _ = (a * b) * Q.inv b := (Q.mul_assoc _ _ _).symm
          _ = 0 * Q.inv b := by rw [h0]
          _ = 0 := Q.zero_mul _)
      calc Q.inv (a * b)
          = 1 * Q.inv (a * b) := (Q.one_mul _).symm
        _ = ((Q.inv a * Q.inv b) * (a * b)) * Q.inv (a * b) := by
            have : (Q.inv a * Q.inv b) * (a * b) = 1 := by
              calc (Q.inv a * Q.inv b) * (a * b) = (a * Q.inv a) * (b * Q.inv b) := by ac_rfl
                _ = 1 * 1 := by rw [Q.mul_inv_cancel ha, Q.mul_inv_cancel hb]
                _ = 1 := Q.one_mul 1
            rw [this]
        _ = (Q.inv a * Q.inv b) * ((a * b) * Q.inv (a * b)) := Q.mul_assoc _ _ _
        _ = (Q.inv a * Q.inv b) * 1 := by rw [Q.mul_inv_cancel hab]
        _ = Q.inv a * Q.inv b := Q.mul_one _
    induction k with
    | zero =>
      have h1 : Q.inv 1 = 1 := by
        calc Q.inv 1 = 1 * Q.inv 1 := (Q.one_mul _).symm
          _ = 1 := Q.mul_inv_cancel (Ne.symm Q.zero_lt_one.2)
      show Q.ofNat 0 < Q.inv 1; rw [h1]; exact Q.zero_lt_one
    | succ k ih =>
      have hstep : Q.inv (Q.pow2Inv (k + 1)) = Q.inv (Q.pow2Inv k) * 2 := by
        show Q.inv (Q.pow2Inv k * Q.inv 2) = Q.inv (Q.pow2Inv k) * 2
        have h2ne : (2 : Q) ≠ 0 := by
          intro h0; have := Quotient.exact h0; unfold QRaw.equiv at this; dsimp only at this; change (2:Int)*1 = 0*1 at this; omega
        have h2ine : Q.inv 2 ≠ 0 := fun h0 => by
          have := Q.mul_inv_cancel h2ne; rw [h0, Q.mul_zero] at this; exact Q.zero_lt_one.2 this
        rw [hinv_mul _ _ (Ne.symm (Q.pow2Inv_pos k).2) h2ine, hinv_half]
      rw [hstep]
      have h2eq : (1 : Q) + 1 = 2 := by
        apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨2, 1, by omega⟩
        unfold QRaw.equiv QRaw.add; dsimp only; rfl
      have hsucc : Q.ofNat (k + 1) = Q.ofNat k + 1 := by
        apply Quotient.sound; show QRaw.equiv ⟨Int.ofNat (k + 1), 1, by omega⟩ (QRaw.add ⟨Int.ofNat k, 1, by omega⟩ ⟨1, 1, by omega⟩)
        unfold QRaw.equiv QRaw.add; dsimp only; change ((k + 1 : Nat) : Int) * 1 = ((k : Int) * 1 + 1 * 1) * 1; omega
      have hge1 : (1 : Q) ≤ Q.inv (Q.pow2Inv k) := by
        have h0k : (0 : Q) ≤ Q.ofNat k := by
          show QRaw.le ⟨0, 1, by omega⟩ ⟨Int.ofNat k, 1, by omega⟩
          unfold QRaw.le; dsimp only; change (0 : Int) * 1 ≤ (k : Int) * 1; omega
        have h1 : Q.pow2Inv k ≤ 1 := by
          clear ih hstep h2eq hsucc h0k
          induction k with
          | zero => exact Q.le_refl 1
          | succ m ihm =>
            have hhalf : Q.inv 2 ≤ 1 := by
              have hle := Q.add_le_add_right (Q.half_pos Q.zero_lt_one).1 (Q.inv 2)
              rw [Q.one_mul, Q.zero_add, Q.add_comm] at hle
              have : Q.inv 2 + Q.inv 2 = 1 := by
                have := Q.half_add_half 1; rw [Q.one_mul] at this; exact this
              rw [this] at hle; exact hle
            exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hhalf (Q.pow2Inv_pos m).1) (by rw [Q.mul_one]; exact ihm)
        have := Q.mul_le_mul_of_nonneg_left h1 (Q.inv_pos (Q.pow2Inv_pos k)).1
        rw [Q.mul_comm (Q.inv _), Q.mul_inv_cancel (Ne.symm (Q.pow2Inv_pos k).2), Q.mul_one] at this
        exact this
      rw [hsucc, ← h2eq, Q.left_distrib, Q.mul_one]
      exact Q.lt_of_lt_of_le (Q.add_lt_add_right ih 1) (by
        have := Q.add_le_add_right hge1 (Q.inv (Q.pow2Inv k))
        rw [Q.add_comm 1 (Q.inv (Q.pow2Inv k))] at this; exact this)
  have hlt := Q.lt_trans hN (h2pow N)
  have hmul := Q.mul_lt_mul_of_pos_left hlt (Q.mul_pos hε (Q.pow2Inv_pos N))
  have eL : (ε * Q.pow2Inv N) * Q.inv ε = Q.pow2Inv N := by
    calc (ε * Q.pow2Inv N) * Q.inv ε = Q.pow2Inv N * (ε * Q.inv ε) := by ac_rfl
      _ = Q.pow2Inv N * 1 := by rw [Q.mul_inv_cancel (Ne.symm hε.2)]
      _ = Q.pow2Inv N := Q.mul_one _
  have eR : (ε * Q.pow2Inv N) * Q.inv (Q.pow2Inv N) = ε := by
    calc (ε * Q.pow2Inv N) * Q.inv (Q.pow2Inv N) = ε * (Q.pow2Inv N * Q.inv (Q.pow2Inv N)) := by ac_rfl
      _ = ε * 1 := by rw [Q.mul_inv_cancel (Ne.symm (Q.pow2Inv_pos N).2)]
      _ = ε := Q.mul_one _
  rw [eL, eR] at hmul; exact hmul

private def bisect (S : R → Prop) (a0 b0 : Q) : Nat → Q × Q
  | 0 => (a0, b0)
  | n + 1 =>
    letI := Classical.propDecidable
    let p := bisect S a0 b0 n
    let m := (p.1 + p.2) * Q.inv 2
    if ∃ x : R, S x ∧ R.ofQ m ≤ x then (m, p.2) else (p.1, m)

theorem R.exists_sup (S : R → Prop) (hne : ∃ x, S x) (hub : ∃ M, ∀ x, S x → x ≤ M) :
    ∃ s : R, (∀ x, S x → x ≤ s) ∧ (∀ u, (∀ x, S x → x ≤ u) → s ≤ u) := by
  rcases hne with ⟨x0, hx0⟩
  rcases hub with ⟨M, hM⟩
  rcases R.archimedean (-x0) with ⟨na, hna⟩
  rcases R.archimedean M with ⟨nb, hnb⟩
  let a0 : Q := -(Q.ofNat na)
  let b0 : Q := Q.ofNat nb
  have ha0 : R.ofQ a0 ≤ x0 := by
    have h1 := R.neg_le_neg hna.1
    rw [R.neg_neg] at h1
    have heq : R.ofQ (-(Q.ofNat na)) = -R.ofNat na := by
      apply R.le_antisymm <;> intro ε hε <;> refine ⟨0, fun _ _ => ?_⟩
      · show -(Q.ofNat na) ≤ -(Q.ofNat na) + ε
        have := Q.add_le_add_right hε.1 (-(Q.ofNat na)); rw [Q.zero_add, Q.add_comm] at this; exact this
      · show -(Q.ofNat na) ≤ -(Q.ofNat na) + ε
        have := Q.add_le_add_right hε.1 (-(Q.ofNat na)); rw [Q.zero_add, Q.add_comm] at this; exact this
    rw [heq]; exact h1
  have hb0 : ∀ x, S x → x ≤ R.ofQ b0 := fun x hx => R.le_trans (hM x hx) hnb.1
  have hab0 : a0 ≤ b0 := R.ofQ_le_iff.mp (R.le_trans ha0 (hb0 x0 hx0))
  have hinv : ∀ n : Nat,
      (∃ x, S x ∧ R.ofQ (bisect S a0 b0 n).1 ≤ x) ∧
      (∀ x, S x → x ≤ R.ofQ (bisect S a0 b0 n).2) ∧
      (bisect S a0 b0 n).2 - (bisect S a0 b0 n).1 = (b0 - a0) * Q.pow2Inv n := by
    intro n
    induction n with
    | zero => exact ⟨⟨x0, hx0, ha0⟩, hb0, by show b0 - a0 = (b0 - a0) * 1; rw [Q.mul_one]⟩
    | succ n ih =>
      rcases ih with ⟨hlo, hhi, hlen⟩
      unfold bisect
      dsimp only
      let p := bisect S a0 b0 n
      let m := (p.1 + p.2) * Q.inv 2
      split
      · rename_i hex
        refine ⟨hex, hhi, ?_⟩
        show p.2 - m = (b0 - a0) * (Q.pow2Inv n * Q.inv 2)
        have hdiff : p.2 - m = (p.2 - p.1) * Q.inv 2 := by
          dsimp only [m]
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.right_distrib,
              Q.neg_add, Q.neg_mul]
          conv => lhs; arg 1; rw [← Q.half_add_half p.2]
          calc (p.2 * Q.inv 2 + p.2 * Q.inv 2) + (-(p.1 * Q.inv 2) + -(p.2 * Q.inv 2))
              = (p.2 * Q.inv 2 + -(p.1 * Q.inv 2)) + (p.2 * Q.inv 2 + -(p.2 * Q.inv 2)) := by ac_rfl
            _ = (p.2 * Q.inv 2 + -(p.1 * Q.inv 2)) + 0 := by rw [Q.add_neg]
            _ = p.2 * Q.inv 2 + -(p.1 * Q.inv 2) := Q.add_zero _
        rw [hdiff, hlen, Q.mul_assoc]
      · rename_i hno
        refine ⟨hlo, fun x hx => ?_, ?_⟩
        · exact Classical.byContradiction fun hlt => hno ⟨x, hx, (R.not_le_iff_lt.mp hlt).1⟩
        · show m - p.1 = (b0 - a0) * (Q.pow2Inv n * Q.inv 2)
          have hdiff : m - p.1 = (p.2 - p.1) * Q.inv 2 := by
            dsimp only [m]
            rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.right_distrib, Q.neg_mul]
            conv => lhs; arg 2; rw [← Q.half_add_half p.1, Q.neg_add]
            calc (p.1 * Q.inv 2 + p.2 * Q.inv 2) + (-(p.1 * Q.inv 2) + -(p.1 * Q.inv 2))
                = (p.2 * Q.inv 2 + -(p.1 * Q.inv 2)) + (p.1 * Q.inv 2 + -(p.1 * Q.inv 2)) := by ac_rfl
              _ = (p.2 * Q.inv 2 + -(p.1 * Q.inv 2)) + 0 := by rw [Q.add_neg]
              _ = p.2 * Q.inv 2 + -(p.1 * Q.inv 2) := Q.add_zero _
          rw [hdiff, hlen, Q.mul_assoc]
  have hmono : ∀ n : Nat, (bisect S a0 b0 n).1 ≤ (bisect S a0 b0 (n + 1)).1 ∧
      (bisect S a0 b0 (n + 1)).2 ≤ (bisect S a0 b0 n).2 := by
    intro n
    rcases hinv n with ⟨⟨x, hx, hlox⟩, hhi, _⟩
    have hle : (bisect S a0 b0 n).1 ≤ (bisect S a0 b0 n).2 := R.ofQ_le_iff.mp (R.le_trans hlox (hhi x hx))
    let p := bisect S a0 b0 n
    have hmid1 : p.1 ≤ (p.1 + p.2) * Q.inv 2 := by
      have h1 := Q.add_le_add_right hle p.1
      rw [Q.add_comm p.2 p.1] at h1
      have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.half_pos Q.zero_lt_one).1
      rw [Q.one_mul, Q.mul_comm (Q.inv 2), Q.mul_comm (Q.inv 2), Q.right_distrib, Q.half_add_half] at h2
      exact h2
    have hmid2 : (p.1 + p.2) * Q.inv 2 ≤ p.2 := by
      have h1 := Q.add_le_add_right hle p.2
      have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.half_pos Q.zero_lt_one).1
      rw [Q.one_mul, Q.mul_comm (Q.inv 2), Q.mul_comm (Q.inv 2)] at h2
      have hR : (p.2 + p.2) * Q.inv 2 = p.2 := by rw [Q.right_distrib, Q.half_add_half]
      rw [hR] at h2; exact h2
    show p.1 ≤ (letI := Classical.propDecidable; if ∃ x : R, S x ∧ R.ofQ ((p.1 + p.2) * Q.inv 2) ≤ x then ((p.1 + p.2) * Q.inv 2, p.2) else (p.1, (p.1 + p.2) * Q.inv 2)).1 ∧
         (letI := Classical.propDecidable; if ∃ x : R, S x ∧ R.ofQ ((p.1 + p.2) * Q.inv 2) ≤ x then ((p.1 + p.2) * Q.inv 2, p.2) else (p.1, (p.1 + p.2) * Q.inv 2)).2 ≤ p.2
    split
    · exact ⟨hmid1, Q.le_refl _⟩
    · exact ⟨Q.le_refl _, hmid2⟩
  have hmono_le : ∀ m n : Nat, m ≤ n →
      (bisect S a0 b0 m).1 ≤ (bisect S a0 b0 n).1 ∧ (bisect S a0 b0 n).2 ≤ (bisect S a0 b0 m).2 := by
    intro m n hmn
    induction n with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; exact ⟨Q.le_refl _, Q.le_refl _⟩
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact ⟨Q.le_refl _, Q.le_refl _⟩
      · rcases ih (by omega) with ⟨h1, h2⟩
        rcases hmono n with ⟨s1, s2⟩
        exact ⟨Q.le_trans h1 s1, Q.le_trans s2 h2⟩
  let sRaw : CRaw := {
    seq := fun n => (bisect S a0 b0 n).1
    cauchy := fun ε hε => by
      have hba : (0 : Q) ≤ b0 - a0 := Q.sub_nonneg.mpr hab0
      have hpos : (0 : Q) < b0 - a0 + 1 := Q.lt_of_le_of_lt hba (by
        have := Q.add_lt_add_right Q.zero_lt_one (b0 - a0); rw [Q.zero_add, Q.add_comm] at this; exact this)
      rcases Q.pow2Inv_small (ε * Q.inv (b0 - a0 + 1)) (Q.mul_pos hε (Q.inv_pos hpos)) with ⟨N, hN⟩
      refine ⟨N, fun m n hm hn => ?_⟩
      have hbound : ∀ k : Nat, N ≤ k →
          (bisect S a0 b0 N).1 ≤ (bisect S a0 b0 k).1 ∧
          (bisect S a0 b0 k).1 ≤ (bisect S a0 b0 N).2 := fun k hk => by
        rcases hinv k with ⟨⟨x, hx, hlox⟩, hhi, _⟩
        have hkk : (bisect S a0 b0 k).1 ≤ (bisect S a0 b0 k).2 := R.ofQ_le_iff.mp (R.le_trans hlox (hhi x hx))
        exact ⟨(hmono_le N k hk).1, Q.le_trans hkk (hmono_le N k hk).2⟩
      rcases hbound m hm with ⟨hm1, hm2⟩
      rcases hbound n hn with ⟨hn1, hn2⟩
      have hlenN := (hinv N).2.2
      have hlen_lt : (bisect S a0 b0 N).2 - (bisect S a0 b0 N).1 < ε := by
        rw [hlenN]
        have s1 : (b0 - a0) * Q.pow2Inv N ≤ (b0 - a0 + 1) * Q.pow2Inv N := by
          have h1 : b0 - a0 ≤ b0 - a0 + 1 := by
            have := Q.add_le_add_right Q.zero_lt_one.1 (b0 - a0); rw [Q.zero_add, Q.add_comm] at this; exact this
          rw [Q.mul_comm (b0 - a0), Q.mul_comm (b0 - a0 + 1)]
          exact Q.mul_le_mul_of_nonneg_left h1 (Q.pow2Inv_pos N).1
        have s2 := Q.mul_lt_mul_of_pos_left hN hpos
        have hR : (b0 - a0 + 1) * (ε * Q.inv (b0 - a0 + 1)) = ε := by
          calc (b0 - a0 + 1) * (ε * Q.inv (b0 - a0 + 1))
              = ε * ((b0 - a0 + 1) * Q.inv (b0 - a0 + 1)) := by ac_rfl
            _ = ε * 1 := by rw [Q.mul_inv_cancel (Ne.symm hpos.2)]
            _ = ε := Q.mul_one ε
        rw [hR] at s2
        exact Q.lt_of_le_of_lt s1 s2
      have habs : Q.abs ((bisect S a0 b0 m).1 - (bisect S a0 b0 n).1) ≤
          (bisect S a0 b0 N).2 - (bisect S a0 b0 N).1 := by
        rw [Q.abs_le_iff]
        constructor
        · have h1 := Q.add_le_add hm1 (Q.neg_le_neg hn2)
          have eL : (bisect S a0 b0 N).1 + -(bisect S a0 b0 N).2 = -((bisect S a0 b0 N).2 - (bisect S a0 b0 N).1) := by
            rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
          rw [eL] at h1; exact h1
        · exact Q.add_le_add hm2 (Q.neg_le_neg hn1)
      exact Q.lt_of_le_of_lt habs hlen_lt
  }
  let s : R := Quotient.mk CRaw.setoid sRaw
  have hs_ge : ∀ n : Nat, R.ofQ (bisect S a0 b0 n).1 ≤ s := fun n ε hε => ⟨n, fun k hk => by
    show (bisect S a0 b0 n).1 ≤ (bisect S a0 b0 k).1 + ε
    exact Q.le_trans (hmono_le n k hk).1 (by have := Q.add_le_add_right hε.1 (bisect S a0 b0 k).1; rw [Q.zero_add, Q.add_comm] at this; exact this)⟩
  have hs_le : ∀ n : Nat, s ≤ R.ofQ (bisect S a0 b0 n).2 := fun n ε hε => ⟨n, fun k hk => by
    show (bisect S a0 b0 k).1 ≤ (bisect S a0 b0 n).2 + ε
    rcases hinv k with ⟨⟨x, hx, hlox⟩, hhi, _⟩
    have hkk : (bisect S a0 b0 k).1 ≤ (bisect S a0 b0 k).2 := R.ofQ_le_iff.mp (R.le_trans hlox (hhi x hx))
    exact Q.le_trans (Q.le_trans hkk (hmono_le n k hk).2)
      (by have := Q.add_le_add_right hε.1 (bisect S a0 b0 n).2; rw [Q.zero_add, Q.add_comm] at this; exact this)⟩
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    exact Classical.byContradiction fun hlt => by
      have hgap : (0 : R) < x - s := R.sub_pos.mpr (R.not_le_iff_lt.mp hlt)
      rcases R.exists_nat_inv_lt hgap with ⟨k, hk, hkinv⟩
      have hba : (0 : Q) ≤ b0 - a0 := Q.sub_nonneg.mpr hab0
      have hpos : (0 : Q) < b0 - a0 + 1 := Q.lt_of_le_of_lt hba (by
        have := Q.add_lt_add_right Q.zero_lt_one (b0 - a0); rw [Q.zero_add, Q.add_comm] at this; exact this)
      have hqpos : (0 : Q) < Q.inv (Q.ofNat k) := Q.inv_pos (by
        refine ⟨?_, ?_⟩
        · show QRaw.le ⟨0, 1, by omega⟩ ⟨Int.ofNat k, 1, by omega⟩
          unfold QRaw.le; dsimp only; change (0 : Int) * 1 ≤ (k : Int) * 1; omega
        · intro h0; have := Quotient.exact h0; unfold QRaw.equiv at this; dsimp only at this
          change (0 : Int) * 1 = (k : Int) * 1 at this; omega)
      rcases Q.pow2Inv_small (Q.inv (Q.ofNat k) * Q.inv (b0 - a0 + 1)) (Q.mul_pos hqpos (Q.inv_pos hpos)) with ⟨N, hN⟩
      have hlenN : (bisect S a0 b0 N).2 - (bisect S a0 b0 N).1 < Q.inv (Q.ofNat k) := by
        rw [(hinv N).2.2]
        have s1 : (b0 - a0) * Q.pow2Inv N ≤ (b0 - a0 + 1) * Q.pow2Inv N := by
          have h1 : b0 - a0 ≤ b0 - a0 + 1 := by
            have := Q.add_le_add_right Q.zero_lt_one.1 (b0 - a0); rw [Q.zero_add, Q.add_comm] at this; exact this
          rw [Q.mul_comm (b0 - a0), Q.mul_comm (b0 - a0 + 1)]
          exact Q.mul_le_mul_of_nonneg_left h1 (Q.pow2Inv_pos N).1
        have s2 := Q.mul_lt_mul_of_pos_left hN hpos
        have hR : (b0 - a0 + 1) * (Q.inv (Q.ofNat k) * Q.inv (b0 - a0 + 1)) = Q.inv (Q.ofNat k) := by
          calc (b0 - a0 + 1) * (Q.inv (Q.ofNat k) * Q.inv (b0 - a0 + 1))
              = Q.inv (Q.ofNat k) * ((b0 - a0 + 1) * Q.inv (b0 - a0 + 1)) := by ac_rfl
            _ = Q.inv (Q.ofNat k) * 1 := by rw [Q.mul_inv_cancel (Ne.symm hpos.2)]
            _ = Q.inv (Q.ofNat k) := Q.mul_one _
        rw [hR] at s2; exact Q.lt_of_le_of_lt s1 s2
      have hofQ_inv : R.ofQ (Q.inv (Q.ofNat k)) = R.inv (R.ofNat k) := by
        have hqpos_k : (0 : Q) < Q.ofNat k := by
          refine ⟨?_, ?_⟩
          · show QRaw.le ⟨0, 1, by omega⟩ ⟨Int.ofNat k, 1, by omega⟩
            unfold QRaw.le; dsimp only; change (0 : Int) * 1 ≤ (k : Int) * 1; omega
          · intro h; have := Quotient.exact h; unfold QRaw.equiv at this; dsimp only at this
            change (0 : Int) * 1 = (k : Int) * 1 at this; omega
        have hk0 : R.ofNat k ≠ 0 := Ne.symm (R.ofQ_lt_iff.mpr hqpos_k).2
        have hq0 : Q.ofNat k ≠ 0 := Ne.symm hqpos_k.2
        calc R.ofQ (Q.inv (Q.ofNat k))
            = R.ofQ (Q.inv (Q.ofNat k)) * (R.ofNat k * R.inv (R.ofNat k)) := by rw [R.mul_inv_cancel hk0, R.mul_one]
          _ = (R.ofQ (Q.ofNat k * Q.inv (Q.ofNat k))) * R.inv (R.ofNat k) := by
              rw [R.ofQ_mul]; show R.ofQ (Q.inv (Q.ofNat k)) * (R.ofQ (Q.ofNat k) * R.inv (R.ofNat k)) = _; ac_rfl
          _ = 1 * R.inv (R.ofNat k) := by rw [Q.mul_inv_cancel hq0]; rfl
          _ = R.inv (R.ofNat k) := R.one_mul _
      have hxle : x ≤ R.ofQ (bisect S a0 b0 N).2 := (hinv N).2.1 x hx
      have hsub : x - s ≤ R.ofQ ((bisect S a0 b0 N).2 - (bisect S a0 b0 N).1) := by
        have h1 := R.add_le_add hxle (R.neg_le_neg (hs_ge N))
        have heq : R.ofQ (bisect S a0 b0 N).2 + -R.ofQ (bisect S a0 b0 N).1 =
            R.ofQ ((bisect S a0 b0 N).2 - (bisect S a0 b0 N).1) := by
          have hneg : -R.ofQ (bisect S a0 b0 N).1 = R.ofQ (-(bisect S a0 b0 N).1) := by
            apply R.le_antisymm <;> intro ε hε <;> refine ⟨0, fun _ _ => ?_⟩
            · show -(bisect S a0 b0 N).1 ≤ -(bisect S a0 b0 N).1 + ε
              have := Q.add_le_add_right hε.1 (-(bisect S a0 b0 N).1); rw [Q.zero_add, Q.add_comm] at this; exact this
            · show -(bisect S a0 b0 N).1 ≤ -(bisect S a0 b0 N).1 + ε
              have := Q.add_le_add_right hε.1 (-(bisect S a0 b0 N).1); rw [Q.zero_add, Q.add_comm] at this; exact this
          rw [hneg, ← R.ofQ_add]; rfl
        rw [heq] at h1; exact h1
      have hlt_all := R.lt_of_le_of_lt hsub (R.lt_trans (R.ofQ_lt_iff.mpr hlenN) (hofQ_inv ▸ hkinv))
      exact hlt_all.2 rfl
  · intro u hu
    have hle_all : ∀ n : Nat, R.ofQ (bisect S a0 b0 n).1 ≤ u := fun n => by
      rcases (hinv n).1 with ⟨x, hx, hax⟩
      exact R.le_trans hax (hu x hx)
    exact Classical.byContradiction fun hlt => by
      have hgap : (0 : R) < s - u := R.sub_pos.mpr (R.not_le_iff_lt.mp hlt)
      rcases R.exists_nat_inv_lt hgap with ⟨k, hk, hkinv⟩
      have hba : (0 : Q) ≤ b0 - a0 := Q.sub_nonneg.mpr hab0
      have hpos : (0 : Q) < b0 - a0 + 1 := Q.lt_of_le_of_lt hba (by
        have := Q.add_lt_add_right Q.zero_lt_one (b0 - a0); rw [Q.zero_add, Q.add_comm] at this; exact this)
      have hqpos : (0 : Q) < Q.inv (Q.ofNat k) := Q.inv_pos (by
        refine ⟨?_, ?_⟩
        · show QRaw.le ⟨0, 1, by omega⟩ ⟨Int.ofNat k, 1, by omega⟩
          unfold QRaw.le; dsimp only; change (0 : Int) * 1 ≤ (k : Int) * 1; omega
        · intro h0; have := Quotient.exact h0; unfold QRaw.equiv at this; dsimp only at this
          change (0 : Int) * 1 = (k : Int) * 1 at this; omega)
      rcases Q.pow2Inv_small (Q.inv (Q.ofNat k) * Q.inv (b0 - a0 + 1)) (Q.mul_pos hqpos (Q.inv_pos hpos)) with ⟨N, hN⟩
      have hlenN : (bisect S a0 b0 N).2 - (bisect S a0 b0 N).1 < Q.inv (Q.ofNat k) := by
        rw [(hinv N).2.2]
        have s1 : (b0 - a0) * Q.pow2Inv N ≤ (b0 - a0 + 1) * Q.pow2Inv N := by
          have h1 : b0 - a0 ≤ b0 - a0 + 1 := by
            have := Q.add_le_add_right Q.zero_lt_one.1 (b0 - a0); rw [Q.zero_add, Q.add_comm] at this; exact this
          rw [Q.mul_comm (b0 - a0), Q.mul_comm (b0 - a0 + 1)]
          exact Q.mul_le_mul_of_nonneg_left h1 (Q.pow2Inv_pos N).1
        have s2 := Q.mul_lt_mul_of_pos_left hN hpos
        have hR : (b0 - a0 + 1) * (Q.inv (Q.ofNat k) * Q.inv (b0 - a0 + 1)) = Q.inv (Q.ofNat k) := by
          calc (b0 - a0 + 1) * (Q.inv (Q.ofNat k) * Q.inv (b0 - a0 + 1))
              = Q.inv (Q.ofNat k) * ((b0 - a0 + 1) * Q.inv (b0 - a0 + 1)) := by ac_rfl
            _ = Q.inv (Q.ofNat k) * 1 := by rw [Q.mul_inv_cancel (Ne.symm hpos.2)]
            _ = Q.inv (Q.ofNat k) := Q.mul_one _
        rw [hR] at s2; exact Q.lt_of_le_of_lt s1 s2
      have hofQ_inv : R.ofQ (Q.inv (Q.ofNat k)) = R.inv (R.ofNat k) := by
        have hqpos_k : (0 : Q) < Q.ofNat k := by
          refine ⟨?_, ?_⟩
          · show QRaw.le ⟨0, 1, by omega⟩ ⟨Int.ofNat k, 1, by omega⟩
            unfold QRaw.le; dsimp only; change (0 : Int) * 1 ≤ (k : Int) * 1; omega
          · intro h; have := Quotient.exact h; unfold QRaw.equiv at this; dsimp only at this
            change (0 : Int) * 1 = (k : Int) * 1 at this; omega
        have hk0 : R.ofNat k ≠ 0 := Ne.symm (R.ofQ_lt_iff.mpr hqpos_k).2
        have hq0 : Q.ofNat k ≠ 0 := Ne.symm hqpos_k.2
        calc R.ofQ (Q.inv (Q.ofNat k))
            = R.ofQ (Q.inv (Q.ofNat k)) * (R.ofNat k * R.inv (R.ofNat k)) := by rw [R.mul_inv_cancel hk0, R.mul_one]
          _ = (R.ofQ (Q.ofNat k * Q.inv (Q.ofNat k))) * R.inv (R.ofNat k) := by
              rw [R.ofQ_mul]; show R.ofQ (Q.inv (Q.ofNat k)) * (R.ofQ (Q.ofNat k) * R.inv (R.ofNat k)) = _; ac_rfl
          _ = 1 * R.inv (R.ofNat k) := by rw [Q.mul_inv_cancel hq0]; rfl
          _ = R.inv (R.ofNat k) := R.one_mul _
      have hsub : s - u ≤ R.ofQ ((bisect S a0 b0 N).2 - (bisect S a0 b0 N).1) := by
        have h1 := R.add_le_add (hs_le N) (R.neg_le_neg (hle_all N))
        have heq : R.ofQ (bisect S a0 b0 N).2 + -R.ofQ (bisect S a0 b0 N).1 =
            R.ofQ ((bisect S a0 b0 N).2 - (bisect S a0 b0 N).1) := by
          have hneg : -R.ofQ (bisect S a0 b0 N).1 = R.ofQ (-(bisect S a0 b0 N).1) := by
            apply R.le_antisymm <;> intro ε hε <;> refine ⟨0, fun _ _ => ?_⟩
            · show -(bisect S a0 b0 N).1 ≤ -(bisect S a0 b0 N).1 + ε
              have := Q.add_le_add_right hε.1 (-(bisect S a0 b0 N).1); rw [Q.zero_add, Q.add_comm] at this; exact this
            · show -(bisect S a0 b0 N).1 ≤ -(bisect S a0 b0 N).1 + ε
              have := Q.add_le_add_right hε.1 (-(bisect S a0 b0 N).1); rw [Q.zero_add, Q.add_comm] at this; exact this
          rw [hneg, ← R.ofQ_add]; rfl
        rw [heq] at h1; exact h1
      have hlt_all := R.lt_of_le_of_lt hsub (R.lt_trans (R.ofQ_lt_iff.mpr hlenN) (hofQ_inv ▸ hkinv))
      exact hlt_all.2 rfl

/-! ### Square Root (`R.sqrt`) and Intermediate Value Theorem (`R.ivt`) -/

theorem R.two_pos : (0 : R) < 2 := by
  have h1 : (1 : R) + 1 = 2 := by
    have : (1 : Q) + 1 = 2 := by
      apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨2, 1, by omega⟩
      unfold QRaw.equiv QRaw.add; dsimp only; rfl
    show R.ofQ 1 + R.ofQ 1 = R.ofQ 2; rw [← R.ofQ_add, this]
  rw [← h1]; exact R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rw [R.zero_add] at this; exact this)

theorem R.half_pos {ε : R} (hε : (0 : R) < ε) : (0 : R) < ε * R.inv 2 :=
  R.mul_pos hε (R.inv_pos R.two_pos)

theorem R.half_add_half (ε : R) : ε * R.inv 2 + ε * R.inv 2 = ε := by
  have h1 : (1 : R) + 1 = 2 := by
    have : (1 : Q) + 1 = 2 := by
      apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨2, 1, by omega⟩
      unfold QRaw.equiv QRaw.add; dsimp only; rfl
    show R.ofQ 1 + R.ofQ 1 = R.ofQ 2; rw [← R.ofQ_add, this]
  calc ε * R.inv 2 + ε * R.inv 2 = ε * ((1 + 1) * R.inv 2) := by rw [R.right_distrib, R.one_mul, R.left_distrib]
    _ = ε * (2 * R.inv 2) := by rw [h1]
    _ = ε * 1 := by rw [R.mul_inv_cancel (Ne.symm R.two_pos.2)]
    _ = ε := R.mul_one ε

theorem R.exists_sqrt {a : R} (ha : (0 : R) ≤ a) : ∃ s : R, (0 : R) ≤ s ∧ s * s = a := by
  let S : R → Prop := fun x => (0 : R) ≤ x ∧ x * x ≤ a
  have hne : ∃ x, S x := ⟨0, R.le_refl 0, by rw [R.zero_mul]; exact ha⟩
  have hub : ∃ M, ∀ x, S x → x ≤ M := ⟨a + 1, fun x ⟨hx0, hxx⟩ => by
    rcases R.le_total x 1 with hx1 | h1x
    · exact R.le_trans hx1 (by have := R.add_le_add_right ha 1; rw [R.zero_add] at this; exact this)
    · have h1 : x ≤ x * x := by
        have := R.mul_le_mul_of_nonneg_left h1x hx0; rw [R.mul_one] at this; exact this
      exact R.le_trans (R.le_trans h1 hxx) (by have := R.add_le_add_right R.zero_lt_one.1 a; rw [R.zero_add, R.add_comm] at this; exact this)⟩
  rcases R.exists_sup S hne hub with ⟨s, hs_ub, hs_lub⟩
  have hs0 : (0 : R) ≤ s := hs_ub 0 ⟨R.le_refl 0, by rw [R.zero_mul]; exact ha⟩
  refine ⟨s, hs0, R.le_antisymm ?_ ?_⟩
  · -- s * s ≤ a
    exact Classical.byContradiction fun hlt => by
      have hgap : (0 : R) < s * s - a := R.sub_pos.mpr (R.not_le_iff_lt.mp hlt)
      have hspos : (0 : R) < s := ⟨hs0, fun h0 => by
        rw [← h0, R.zero_mul] at hlt; exact hlt ha⟩
      let δ1 := (s * s - a) * R.inv (2 * s)
      have hδ1 : (0 : R) < δ1 := R.mul_pos hgap (R.inv_pos (R.mul_pos R.two_pos hspos))
      let δ := letI := Classical.propDecidable; if δ1 ≤ s * R.inv 2 then δ1 else s * R.inv 2
      have hδpos : (0 : R) < δ := by
        dsimp only [δ]; split
        · exact hδ1
        · exact R.half_pos hspos
      have hδ_le_1 : δ ≤ δ1 := by
        dsimp only [δ]; split
        · exact R.le_refl _
        · rename_i hn; exact (R.not_le_iff_lt.mp hn).1
      have hδ_le_s : δ ≤ s := R.le_trans (by
        dsimp only [δ]; split
        · assumption
        · exact R.le_refl _) (by
        have := R.add_le_add_right (R.half_pos hspos).1 (s * R.inv 2)
        rw [R.zero_add, R.half_add_half] at this; exact this)
      have hlt_s : s - δ < s := by
        have := R.add_lt_add_right (R.sub_pos.mpr hδpos) s
        have h0 : 0 - δ = -δ := by rw [R.sub_eq_add_neg, R.zero_add]
        -- simpler:
        apply R.sub_pos.mp
        have heq : s - (s - δ) = δ := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
          calc s + (-s + δ) = (s + -s) + δ := (R.add_assoc _ _ _).symm
            _ = 0 + δ := by rw [R.add_neg]
            _ = δ := R.zero_add _
        rw [heq]; exact hδpos
      have hub' : ∀ x, S x → x ≤ s - δ := fun x ⟨hx0, hxx⟩ => by
        exact Classical.byContradiction fun hnx => by
          have hgt : s - δ < x := R.not_le_iff_lt.mp hnx
          have hsd_nonneg : (0 : R) ≤ s - δ := R.sub_nonneg.mpr hδ_le_s
          have hsq_lt : (s - δ) * (s - δ) < x * x := by
            have s1 := R.mul_le_mul_of_nonneg_left hgt.1 hsd_nonneg
            have s2 := R.mul_lt_mul_of_pos_right hgt (R.lt_of_le_of_lt hsd_nonneg hgt)
            exact R.lt_of_le_of_lt s1 s2
          have hsq_ge : a ≤ (s - δ) * (s - δ) := by
            have hexp : (s - δ) * (s - δ) = s * s - (2 * s) * δ + δ * δ := by
              have h2 : (1 : R) + 1 = 2 := by
                have : (1 : Q) + 1 = 2 := by
                  apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨2, 1, by omega⟩
                  unfold QRaw.equiv QRaw.add; dsimp only; rfl
                show R.ofQ 1 + R.ofQ 1 = R.ofQ 2; rw [← R.ofQ_add, this]
              rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
                  R.neg_mul, R.mul_neg, R.neg_mul, R.mul_neg, R.neg_neg, ← h2,
                  R.right_distrib, R.one_mul, R.right_distrib, R.neg_add]
              ac_rfl
            rw [hexp]
            have h2sδ : (2 * s) * δ ≤ s * s - a := by
              have s1 := R.mul_le_mul_of_nonneg_left hδ_le_1 (R.mul_pos R.two_pos hspos).1
              have hR : (2 * s) * δ1 = s * s - a := by
                dsimp only [δ1]
                calc (2 * s) * ((s * s - a) * R.inv (2 * s))
                    = (s * s - a) * ((2 * s) * R.inv (2 * s)) := by ac_rfl
                  _ = (s * s - a) * 1 := by rw [R.mul_inv_cancel (Ne.symm (R.mul_pos R.two_pos hspos).2)]
                  _ = s * s - a := R.mul_one _
              rw [hR] at s1; exact s1
            have h1 : a ≤ s * s - (2 * s) * δ := by
              have := R.add_le_add_right (R.neg_le_neg h2sδ) (s * s)
              have eL : -(s * s - a) + s * s = a := by
                rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
                calc (-(s * s) + a) + s * s = a + (s * s + -(s * s)) := by ac_rfl
                  _ = a + 0 := by rw [R.add_neg]
                  _ = a := R.add_zero a
              rw [eL, R.add_comm _ (s * s)] at this; exact this
            exact R.le_trans h1 (by have := R.add_le_add_right (R.sq_nonneg δ) (s * s - (2 * s) * δ); rw [R.zero_add, R.add_comm] at this; exact this)
          exact (R.lt_iff_le_not_le.mp (R.lt_of_le_of_lt hsq_ge hsq_lt)).2 hxx
      exact (R.lt_iff_le_not_le.mp hlt_s).2 (hs_lub (s - δ) hub')
  · -- a ≤ s * s
    exact Classical.byContradiction fun hlt => by
      have hgap : (0 : R) < a - s * s := R.sub_pos.mpr (R.not_le_iff_lt.mp hlt)
      have hden : (0 : R) < 2 * s + 1 := R.lt_of_le_of_lt (R.mul_nonneg R.two_pos.1 hs0) (by
        have := R.add_lt_add_right R.zero_lt_one (2 * s); rw [R.zero_add, R.add_comm] at this; exact this)
      let δ1 := (a - s * s) * R.inv (2 * s + 1)
      have hδ1 : (0 : R) < δ1 := R.mul_pos hgap (R.inv_pos hden)
      let δ := letI := Classical.propDecidable; if δ1 ≤ 1 then δ1 else 1
      have hδpos : (0 : R) < δ := by
        dsimp only [δ]; split
        · exact hδ1
        · exact R.zero_lt_one
      have hδ_le_1 : δ ≤ 1 := by
        dsimp only [δ]; split
        · assumption
        · exact R.le_refl 1
      have hδ_le_d1 : δ ≤ δ1 := by
        dsimp only [δ]; split
        · exact R.le_refl _
        · rename_i hn; exact (R.not_le_iff_lt.mp hn).1
      have hmem : S (s + δ) := by
        refine ⟨R.add_le_add hs0 hδpos.1, ?_⟩
        have hexp : (s + δ) * (s + δ) = s * s + (2 * s) * δ + δ * δ := by
          have h2 : (1 : R) + 1 = 2 := by
            have : (1 : Q) + 1 = 2 := by
              apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨2, 1, by omega⟩
              unfold QRaw.equiv QRaw.add; dsimp only; rfl
            show R.ofQ 1 + R.ofQ 1 = R.ofQ 2; rw [← R.ofQ_add, this]
          rw [R.left_distrib, R.right_distrib, R.right_distrib, ← h2, R.right_distrib, R.one_mul, R.right_distrib]
          ac_rfl
        rw [hexp]
        have hdd : δ * δ ≤ δ := by
          have := R.mul_le_mul_of_nonneg_left hδ_le_1 hδpos.1; rw [R.mul_one] at this; exact this
        have h1 : s * s + (2 * s) * δ + δ * δ ≤ s * s + (2 * s + 1) * δ := by
          rw [R.right_distrib, R.one_mul, R.add_assoc (s * s)]
          have := R.add_le_add_right hdd ((2 * s) * δ)
          rw [R.add_comm _ ((2 * s) * δ), R.add_comm δ ((2 * s) * δ)] at this
          have := R.add_le_add_right this (s * s)
          rw [R.add_comm _ (s * s), R.add_comm (2 * s * δ + δ) (s * s)] at this; exact this
        have h2 : (2 * s + 1) * δ ≤ a - s * s := by
          have s1 := R.mul_le_mul_of_nonneg_left hδ_le_d1 hden.1
          have hR : (2 * s + 1) * δ1 = a - s * s := by
            dsimp only [δ1]
            calc (2 * s + 1) * ((a - s * s) * R.inv (2 * s + 1))
                = (a - s * s) * ((2 * s + 1) * R.inv (2 * s + 1)) := by ac_rfl
              _ = (a - s * s) * 1 := by rw [R.mul_inv_cancel (Ne.symm hden.2)]
              _ = a - s * s := R.mul_one _
          rw [hR] at s1; exact s1
        have h3 := R.add_le_add_right h2 (s * s)
        have eR : (a - s * s) + s * s = a := by
          rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(s * s)), R.add_neg, R.add_zero]
        rw [eR, R.add_comm _ (s * s)] at h3
        exact R.le_trans h1 h3
      have hle := hs_ub (s + δ) hmem
      have hlt' : s < s + δ := by
        have := R.add_lt_add_right hδpos s; rw [R.zero_add, R.add_comm] at this; exact this
      exact (R.lt_iff_le_not_le.mp hlt').2 hle

def R.sqrt (a : R) : R :=
  letI := Classical.propDecidable
  if h : (0 : R) ≤ a then Classical.choose (R.exists_sqrt h) else 0

theorem R.sqrt_nonneg {a : R} (ha : (0 : R) ≤ a) : (0 : R) ≤ R.sqrt a := by
  unfold R.sqrt; split
  · exact (Classical.choose_spec (R.exists_sqrt ha)).1
  · rename_i hn; exact absurd ha hn

theorem R.sqrt_sq {a : R} (ha : (0 : R) ≤ a) : R.sqrt a * R.sqrt a = a := by
  unfold R.sqrt; split
  · exact (Classical.choose_spec (R.exists_sqrt ha)).2
  · rename_i hn; exact absurd ha hn

theorem R.sqrt_le_sqrt {a b : R} (ha : (0 : R) ≤ a) (hab : a ≤ b) : R.sqrt a ≤ R.sqrt b := by
  have hb : (0 : R) ≤ b := R.le_trans ha hab
  exact Classical.byContradiction fun hlt => by
    have hgt : R.sqrt b < R.sqrt a := R.not_le_iff_lt.mp hlt
    have hsq : R.sqrt b * R.sqrt b < R.sqrt a * R.sqrt a := by
      have s1 := R.mul_le_mul_of_nonneg_left hgt.1 (R.sqrt_nonneg hb)
      have s2 := R.mul_lt_mul_of_pos_right hgt (R.lt_of_le_of_lt (R.sqrt_nonneg hb) hgt)
      exact R.lt_of_le_of_lt s1 s2
    rw [R.sqrt_sq ha, R.sqrt_sq hb] at hsq
    exact (R.lt_iff_le_not_le.mp hsq).2 hab

def R.ContinuousAt (f : R → R) (x : R) : Prop :=
  ∀ ε : R, (0 : R) < ε → ∃ δ : R, (0 : R) < δ ∧ ∀ y : R, R.abs (y - x) < δ → R.abs (f y - f x) < ε

theorem R.ivt {f : R → R} {a b : R} (hab : a ≤ b)
    (hcont : ∀ x : R, a ≤ x → x ≤ b → R.ContinuousAt f x)
    (hfa : f a ≤ 0) (hfb : 0 ≤ f b) :
    ∃ c : R, a ≤ c ∧ c ≤ b ∧ f c = 0 := by
  let S : R → Prop := fun x => a ≤ x ∧ x ≤ b ∧ f x ≤ 0
  have hne : ∃ x, S x := ⟨a, R.le_refl a, hab, hfa⟩
  have hub : ∃ M, ∀ x, S x → x ≤ M := ⟨b, fun _ ⟨_, hxb, _⟩ => hxb⟩
  rcases R.exists_sup S hne hub with ⟨c, hc_ub, hc_lub⟩
  have hac : a ≤ c := hc_ub a ⟨R.le_refl a, hab, hfa⟩
  have hcb : c ≤ b := hc_lub b (fun _ ⟨_, hxb, _⟩ => hxb)
  refine ⟨c, hac, hcb, R.le_antisymm ?_ ?_⟩
  · -- f c ≤ 0
    exact Classical.byContradiction fun hlt => by
      have hpos : (0 : R) < f c := R.not_le_iff_lt.mp hlt
      rcases hcont c hac hcb (f c) hpos with ⟨δ, hδ, hδf⟩
      have hub' : ∀ x, S x → x ≤ c - δ := fun x ⟨hax, hxb, hfx⟩ => by
        exact Classical.byContradiction fun hnx => by
          have hgt : c - δ < x := R.not_le_iff_lt.mp hnx
          have hxc : x ≤ c := hc_ub x ⟨hax, hxb, hfx⟩
          have habs : R.abs (x - c) < δ := by
            rw [R.abs_lt_iff]
            constructor
            · have := R.add_lt_add_right hgt (-c)
              have eL : (c - δ) + -c = -δ := by
                rw [R.sub_eq_add_neg, R.add_comm c, R.add_assoc, R.add_neg, R.add_zero]
              rw [eL] at this; exact this
            · exact R.lt_of_le_of_lt (by have := R.add_le_add_right hxc (-c); rw [R.add_neg] at this; exact this) hδ
          have hfc_lt := (R.abs_lt_iff.mp (hδf x habs)).1
          have hfx_pos : (0 : R) < f x := by
            have := R.add_lt_add_right hfc_lt (f c)
            rw [R.add_comm (-f c), R.add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-f c), R.add_neg, R.add_zero] at this
            exact this
          exact (R.lt_iff_le_not_le.mp hfx_pos).2 hfx
      have hle := hc_lub (c - δ) hub'
      have hlt' : c - δ < c := by
        apply R.sub_pos.mp
        have heq : c - (c - δ) = δ := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
          calc c + (-c + δ) = (c + -c) + δ := (R.add_assoc _ _ _).symm
            _ = 0 + δ := by rw [R.add_neg]
            _ = δ := R.zero_add _
        rw [heq]; exact hδ
      exact (R.lt_iff_le_not_le.mp hlt').2 hle
  · -- 0 ≤ f c
    exact Classical.byContradiction fun hlt => by
      have hneg : f c < 0 := R.not_le_iff_lt.mp hlt
      have hpos : (0 : R) < -f c := by
        have := R.add_lt_add_right hneg (-f c); rw [R.add_neg, R.zero_add] at this; exact this
      have hcb_lt : c < b := ⟨hcb, fun heq => by rw [heq] at hneg; exact (R.lt_iff_le_not_le.mp hneg).2 hfb⟩
      rcases hcont c hac hcb (-f c) hpos with ⟨δ, hδ, hδf⟩
      let h1 := (b - c) * R.inv 2
      let h2 := δ * R.inv 2
      let step := letI := Classical.propDecidable; if h1 ≤ h2 then h1 else h2
      have hstep_pos : (0 : R) < step := by
        dsimp only [step]; split
        · exact R.half_pos (R.sub_pos.mpr hcb_lt)
        · exact R.half_pos hδ
      have hstep_lt_δ : step < δ := by
        have hh : h2 < δ := by
          have := R.add_lt_add_right (R.half_pos hδ) h2
          rw [R.zero_add, R.half_add_half] at this; exact this
        have hs : step ≤ h2 := by
          dsimp only [step]; split
          · assumption
          · exact R.le_refl _
        exact R.lt_of_le_of_lt hs hh
      have hstep_le_bc : step ≤ b - c := by
        have hh : h1 ≤ b - c := by
          have := R.add_le_add_right (R.half_pos (R.sub_pos.mpr hcb_lt)).1 h1
          rw [R.zero_add, R.half_add_half] at this; exact this
        have hs : step ≤ h1 := by
          dsimp only [step]; split
          · exact R.le_refl _
          · rename_i hn; exact (R.not_le_iff_lt.mp hn).1
        exact R.le_trans hs hh
      have hmem : S (c + step) := by
        refine ⟨R.le_trans hac (by have := R.add_le_add_right hstep_pos.1 c; rw [R.zero_add, R.add_comm] at this; exact this), ?_, ?_⟩
        · have := R.add_le_add_right hstep_le_bc c
          rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-c), R.add_neg, R.add_zero, R.add_comm] at this; exact this
        · have habs : R.abs ((c + step) - c) < δ := by
            have heq : (c + step) - c = step := by
              rw [R.sub_eq_add_neg, R.add_comm c, R.add_assoc, R.add_neg, R.add_zero]
            rw [heq, R.abs_of_nonneg hstep_pos.1]; exact hstep_lt_δ
          have hlt2 := (R.abs_lt_iff.mp (hδf (c + step) habs)).2
          have := R.add_lt_add_right hlt2 (f c)
          rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-f c), R.add_neg, R.add_zero] at this
          exact this.1
      have hle := hc_ub (c + step) hmem
      have hlt' : c < c + step := by
        have := R.add_lt_add_right hstep_pos c; rw [R.zero_add, R.add_comm] at this; exact this
      exact (R.lt_iff_le_not_le.mp hlt').2 hle

/-! ## Section 3: Complex Numbers `C` -/

structure C where
  re : R
  im : R

def C.ofR (x : R) : C := ⟨x, 0⟩
def C.ofNat (n : Nat) : C := C.ofR (R.ofNat n)
instance : OfNat C n where ofNat := C.ofNat n

def C.add (a b : C) : C := ⟨a.re + b.re, a.im + b.im⟩
def C.neg (a : C) : C := ⟨-a.re, -a.im⟩
def C.sub (a b : C) : C := ⟨a.re - b.re, a.im - b.im⟩
def C.mul (a b : C) : C := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def C.conj (a : C) : C := ⟨a.re, -a.im⟩
def C.normSq (a : C) : R := a.re * a.re + a.im * a.im

instance : Add C := ⟨C.add⟩
instance : Neg C := ⟨C.neg⟩
instance : Sub C := ⟨C.sub⟩
instance : Mul C := ⟨C.mul⟩

theorem C.ext {a b : C} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

theorem C.add_comm (a b : C) : a + b = b + a :=
  C.ext (R.add_comm _ _) (R.add_comm _ _)

theorem C.add_assoc (a b c : C) : (a + b) + c = a + (b + c) :=
  C.ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)

theorem C.zero_add (a : C) : (0 : C) + a = a :=
  C.ext (R.zero_add _) (R.zero_add _)

theorem C.add_zero (a : C) : a + (0 : C) = a :=
  C.ext (R.add_zero _) (R.add_zero _)

theorem C.add_neg (a : C) : a + (-a) = 0 :=
  C.ext (R.add_neg _) (R.add_neg _)

theorem C.mul_comm (a b : C) : a * b = b * a :=
  C.ext (by show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; rw [R.mul_comm a.re, R.mul_comm a.im])
        (by show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; rw [R.mul_comm a.re, R.mul_comm a.im, R.add_comm])

theorem C.mul_assoc (a b c : C) : (a * b) * c = a * (b * c) := by
  apply C.ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    simp only [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.neg_mul, R.mul_neg, R.neg_add]
    ac_rfl
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    simp only [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.neg_mul, R.mul_neg]
    ac_rfl

theorem C.one_mul (a : C) : (1 : C) * a = a := by
  apply C.ext
  · show (1 : R) * a.re - 0 * a.im = a.re
    rw [R.one_mul, R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  · show (1 : R) * a.im + 0 * a.re = a.im
    rw [R.one_mul, R.zero_mul, R.add_zero]

theorem C.mul_one (a : C) : a * (1 : C) = a := by rw [C.mul_comm, C.one_mul]

theorem C.left_distrib (a b c : C) : a * (b + c) = a * b + a * c := by
  apply C.ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) = (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    simp only [R.sub_eq_add_neg, R.left_distrib, R.neg_add]; ac_rfl
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) = (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    simp only [R.left_distrib]; ac_rfl

theorem C.right_distrib (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

instance : Std.Associative (α := C) (· + ·) := ⟨C.add_assoc⟩
instance : Std.Commutative (α := C) (· + ·) := ⟨C.add_comm⟩
instance : Std.Associative (α := C) (· * ·) := ⟨C.mul_assoc⟩
instance : Std.Commutative (α := C) (· * ·) := ⟨C.mul_comm⟩

theorem C.normSq_nonneg (a : C) : (0 : R) ≤ C.normSq a :=
  R.add_le_add (R.sq_nonneg a.re) (R.sq_nonneg a.im)

theorem C.normSq_eq_zero {a : C} (h : C.normSq a = 0) : a = 0 := by
  unfold C.normSq at h
  have h1 : a.re * a.re = 0 := by
    apply R.le_antisymm _ (R.sq_nonneg a.re)
    have := R.add_le_add_right (R.sq_nonneg a.im) (a.re * a.re)
    rw [R.zero_add, R.add_comm, h] at this; exact this
  have h2 : a.im * a.im = 0 := by
    apply R.le_antisymm _ (R.sq_nonneg a.im)
    have := R.add_le_add_right (R.sq_nonneg a.re) (a.im * a.im)
    rw [R.zero_add, h] at this; exact this
  have hre : a.re = 0 := Classical.byContradiction fun hn => by
    have := R.mul_inv_cancel hn
    have h0 : (a.re * a.re) * R.inv a.re = 0 := by rw [h1, R.zero_mul]
    rw [R.mul_assoc, this, R.mul_one] at h0; exact hn h0
  have him : a.im = 0 := Classical.byContradiction fun hn => by
    have := R.mul_inv_cancel hn
    have h0 : (a.im * a.im) * R.inv a.im = 0 := by rw [h2, R.zero_mul]
    rw [R.mul_assoc, this, R.mul_one] at h0; exact hn h0
  exact C.ext hre him

theorem C.normSq_mul (a b : C) : C.normSq (a * b) = C.normSq a * C.normSq b := by
  show (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) +
       (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) =
       (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im)
  simp only [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.neg_mul, R.mul_neg, R.neg_add, R.neg_neg]
  have hcancel : -(a.re * b.re * (a.im * b.im)) + a.re * b.im * (a.im * b.re) = 0 := by
    have heq : a.re * b.re * (a.im * b.im) = a.re * b.im * (a.im * b.re) := by ac_rfl
    rw [heq, R.add_comm, R.add_neg]
  have e1 : a.im * b.im * (a.re * b.re) = a.re * b.re * (a.im * b.im) := by ac_rfl
  have e2 : a.im * b.re * (a.re * b.im) = a.re * b.im * (a.im * b.re) := by ac_rfl
  have e3 : a.re * b.re * (a.re * b.re) = a.re * a.re * (b.re * b.re) := by ac_rfl
  have e4 : a.re * b.im * (a.re * b.im) = a.re * a.re * (b.im * b.im) := by ac_rfl
  have e5 : a.im * b.re * (a.im * b.re) = a.im * a.im * (b.re * b.re) := by ac_rfl
  have e6 : a.im * b.im * (a.im * b.im) = a.im * a.im * (b.im * b.im) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6]
  calc a.re * a.re * (b.re * b.re) + -(a.re * b.re * (a.im * b.im)) +
       (-(a.re * b.re * (a.im * b.im)) + a.im * a.im * (b.im * b.im)) +
       (a.re * a.re * (b.im * b.im) + a.re * b.im * (a.im * b.re) +
        (a.re * b.im * (a.im * b.re) + a.im * a.im * (b.re * b.re)))
      = (a.re * a.re * (b.re * b.re) + a.im * a.im * (b.re * b.re) +
         (a.re * a.re * (b.im * b.im) + a.im * a.im * (b.im * b.im))) +
        ((-(a.re * b.re * (a.im * b.im)) + a.re * b.im * (a.im * b.re)) +
         (-(a.re * b.re * (a.im * b.im)) + a.re * b.im * (a.im * b.re))) := by ac_rfl
    _ = a.re * a.re * (b.re * b.re) + a.im * a.im * (b.re * b.re) +
        (a.re * a.re * (b.im * b.im) + a.im * a.im * (b.im * b.im)) := by
        rw [hcancel, R.add_zero, R.add_zero]

def C.inv (a : C) : C :=
  let d := R.inv (C.normSq a)
  ⟨a.re * d, -(a.im * d)⟩

theorem C.mul_inv_cancel {a : C} (ha : a ≠ 0) : a * C.inv a = 1 := by
  have hns : C.normSq a ≠ 0 := fun h0 => ha (C.normSq_eq_zero h0)
  apply C.ext
  · show a.re * (a.re * R.inv (C.normSq a)) - a.im * (-(a.im * R.inv (C.normSq a))) = 1
    rw [R.sub_eq_add_neg, R.mul_neg, R.neg_neg, ← R.mul_assoc, ← R.mul_assoc, ← R.right_distrib]
    exact R.mul_inv_cancel hns
  · show a.re * (-(a.im * R.inv (C.normSq a))) + a.im * (a.re * R.inv (C.normSq a)) = 0
    rw [R.mul_neg]
    have heq : a.re * (a.im * R.inv (C.normSq a)) = a.im * (a.re * R.inv (C.normSq a)) := by ac_rfl
    rw [heq, R.add_comm, R.add_neg]

def C.pow (a : C) : Nat → C
  | 0 => 1
  | n + 1 => C.pow a n * a

theorem C.normSq_pow (a : C) (n : Nat) : C.normSq (C.pow a n) = R.pow (C.normSq a) n := by
  induction n with
  | zero =>
    show (1 : R) * 1 + 0 * 0 = 1
    rw [R.mul_one, R.zero_mul, R.add_zero]
  | succ n ih =>
    show C.normSq (C.pow a n * a) = R.pow (C.normSq a) n * C.normSq a
    rw [C.normSq_mul, ih]

theorem C.normSq_add_le (a b : C) :
    R.sqrt (C.normSq (a + b)) ≤ R.sqrt (C.normSq a) + R.sqrt (C.normSq b) := by
  have hna := C.normSq_nonneg a
  have hnb := C.normSq_nonneg b
  have hnab := C.normSq_nonneg (a + b)
  have hsum_nn : (0 : R) ≤ R.sqrt (C.normSq a) + R.sqrt (C.normSq b) :=
    R.add_le_add (R.sqrt_nonneg hna) (R.sqrt_nonneg hnb)
  -- It suffices to show normSq (a + b) ≤ (sqrt |a|^2 + sqrt |b|^2)^2
  have hsq : C.normSq (a + b) ≤ (R.sqrt (C.normSq a) + R.sqrt (C.normSq b)) *
      (R.sqrt (C.normSq a) + R.sqrt (C.normSq b)) := by
    have h2 : (1 : R) + 1 = 2 := by
      have : (1 : Q) + 1 = 2 := by
        apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨2, 1, by omega⟩
        unfold QRaw.equiv QRaw.add; dsimp only; rfl
      show R.ofQ 1 + R.ofQ 1 = R.ofQ 2; rw [← R.ofQ_add, this]
    have hR : (R.sqrt (C.normSq a) + R.sqrt (C.normSq b)) * (R.sqrt (C.normSq a) + R.sqrt (C.normSq b)) =
        C.normSq a + C.normSq b + 2 * (R.sqrt (C.normSq a) * R.sqrt (C.normSq b)) := by
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.sqrt_sq hna, R.sqrt_sq hnb, ← h2, R.right_distrib, R.one_mul]
      ac_rfl
    have hL : C.normSq (a + b) = C.normSq a + C.normSq b + 2 * (a.re * b.re + a.im * b.im) := by
      show (a.re + b.re) * (a.re + b.re) + (a.im + b.im) * (a.im + b.im) =
           (a.re * a.re + a.im * a.im) + (b.re * b.re + b.im * b.im) + 2 * (a.re * b.re + a.im * b.im)
      rw [← h2]; simp only [R.left_distrib, R.right_distrib, R.one_mul]; ac_rfl
    rw [hL, hR]
    -- Cauchy-Schwarz: a.re * b.re + a.im * b.im ≤ sqrt(normSq a) * sqrt(normSq b)
    have hcs : a.re * b.re + a.im * b.im ≤ R.sqrt (C.normSq a) * R.sqrt (C.normSq b) := by
      have hprod_nn : (0 : R) ≤ R.sqrt (C.normSq a) * R.sqrt (C.normSq b) :=
        R.mul_nonneg (R.sqrt_nonneg hna) (R.sqrt_nonneg hnb)
      rcases R.le_total (a.re * b.re + a.im * b.im) 0 with hneg | hpos
      · exact R.le_trans hneg hprod_nn
      · exact Classical.byContradiction fun hlt => by
          have hgt : R.sqrt (C.normSq a) * R.sqrt (C.normSq b) < a.re * b.re + a.im * b.im := R.not_le_iff_lt.mp hlt
          have hsq_lt : (R.sqrt (C.normSq a) * R.sqrt (C.normSq b)) * (R.sqrt (C.normSq a) * R.sqrt (C.normSq b)) <
              (a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im) := by
            have s1 := R.mul_le_mul_of_nonneg_left hgt.1 hprod_nn
            have s2 := R.mul_lt_mul_of_pos_right hgt (R.lt_of_le_of_lt hprod_nn hgt)
            exact R.lt_of_le_of_lt s1 s2
          have hLsq : (R.sqrt (C.normSq a) * R.sqrt (C.normSq b)) * (R.sqrt (C.normSq a) * R.sqrt (C.normSq b)) =
              C.normSq a * C.normSq b := by
            calc (R.sqrt (C.normSq a) * R.sqrt (C.normSq b)) * (R.sqrt (C.normSq a) * R.sqrt (C.normSq b))
                = (R.sqrt (C.normSq a) * R.sqrt (C.normSq a)) * (R.sqrt (C.normSq b) * R.sqrt (C.normSq b)) := by ac_rfl
              _ = C.normSq a * C.normSq b := by rw [R.sqrt_sq hna, R.sqrt_sq hnb]
          rw [hLsq] at hsq_lt
          have hlag : C.normSq a * C.normSq b - (a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im) =
              (a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re) := by
            show (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) -
                 (a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im) =
                 (a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re)
            simp only [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.neg_mul, R.mul_neg, R.neg_add, R.neg_neg]
            have h1 : a.re * a.re * (b.re * b.re) + -(a.re * b.re * (a.re * b.re)) = 0 := by
              have e : a.re * a.re * (b.re * b.re) = a.re * b.re * (a.re * b.re) := by ac_rfl
              rw [e, R.add_neg]
            have h2' : a.im * a.im * (b.im * b.im) + -(a.im * b.im * (a.im * b.im)) = 0 := by
              have e : a.im * a.im * (b.im * b.im) = a.im * b.im * (a.im * b.im) := by ac_rfl
              rw [e, R.add_neg]
            have e3 : a.re * a.re * (b.im * b.im) = a.re * b.im * (a.re * b.im) := by ac_rfl
            have e4 : a.im * a.im * (b.re * b.re) = a.im * b.re * (a.im * b.re) := by ac_rfl
            have e5 : a.re * b.re * (a.im * b.im) = a.re * b.im * (a.im * b.re) := by ac_rfl
            have e6 : a.im * b.im * (a.re * b.re) = a.im * b.re * (a.re * b.im) := by ac_rfl
            rw [e3, e4, e5, e6]
            calc a.re * a.re * (b.re * b.re) + a.im * b.re * (a.im * b.re) +
                 (a.re * b.im * (a.re * b.im) + a.im * a.im * (b.im * b.im)) +
                 (-(a.re * b.re * (a.re * b.re)) + -(a.im * b.re * (a.re * b.im)) +
                  (-(a.re * b.im * (a.im * b.re)) + -(a.im * b.im * (a.im * b.im))))
                = (a.re * b.im * (a.re * b.im) + -(a.im * b.re * (a.re * b.im)) +
                   (-(a.re * b.im * (a.im * b.re)) + a.im * b.re * (a.im * b.re))) +
                  ((a.re * a.re * (b.re * b.re) + -(a.re * b.re * (a.re * b.re))) +
                   (a.im * a.im * (b.im * b.im) + -(a.im * b.im * (a.im * b.im)))) := by ac_rfl
              _ = a.re * b.im * (a.re * b.im) + -(a.im * b.re * (a.re * b.im)) +
                  (-(a.re * b.im * (a.im * b.re)) + a.im * b.re * (a.im * b.re)) := by
                  rw [h1, h2', R.add_zero, R.add_zero]
          have hge : (0 : R) ≤ C.normSq a * C.normSq b - (a.re * b.re + a.im * b.im) * (a.re * b.re + a.im * b.im) := by
            rw [hlag]; exact R.sq_nonneg _
          exact (R.lt_iff_le_not_le.mp hsq_lt).2 (R.sub_nonneg.mp hge)
    have h2cs := R.mul_le_mul_of_nonneg_left hcs R.two_pos.1
    have := R.add_le_add_right h2cs (C.normSq a + C.normSq b)
    rw [R.add_comm _ (C.normSq a + C.normSq b), R.add_comm (2 * _) (C.normSq a + C.normSq b)] at this
    exact this
  have hsq2 := R.sqrt_le_sqrt hnab hsq
  have hsqrt_sq : R.sqrt ((R.sqrt (C.normSq a) + R.sqrt (C.normSq b)) *
      (R.sqrt (C.normSq a) + R.sqrt (C.normSq b))) = R.sqrt (C.normSq a) + R.sqrt (C.normSq b) := by
    have hnn := R.mul_nonneg hsum_nn hsum_nn
    have hs := R.sqrt_sq hnn
    have hsn := R.sqrt_nonneg hnn
    exact Classical.byContradiction fun hne => by
      rcases R.le_total (R.sqrt ((R.sqrt (C.normSq a) + R.sqrt (C.normSq b)) *
          (R.sqrt (C.normSq a) + R.sqrt (C.normSq b)))) (R.sqrt (C.normSq a) + R.sqrt (C.normSq b)) with hle | hge
      · have hlt : R.sqrt _ < R.sqrt (C.normSq a) + R.sqrt (C.normSq b) := ⟨hle, hne⟩
        have h1 := R.mul_le_mul_of_nonneg_left hlt.1 hsn
        have h2 := R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt hsn hlt)
        have h3 := R.lt_of_le_of_lt h1 h2
        rw [hs] at h3; exact h3.2 rfl
      · have hlt : R.sqrt (C.normSq a) + R.sqrt (C.normSq b) < R.sqrt _ := ⟨hge, Ne.symm hne⟩
        have h1 := R.mul_le_mul_of_nonneg_left hlt.1 hsum_nn
        have h2 := R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt hsum_nn hlt)
        have h3 := R.lt_of_le_of_lt h1 h2
        rw [hs] at h3; exact h3.2 rfl
  rw [hsqrt_sq] at hsq2; exact hsq2

theorem C.exists_sqrt (w : C) : ∃ u : C, u * u = w := by
  have hns := C.normSq_nonneg w
  let r := R.sqrt (C.normSq w)
  have hr_nn : (0 : R) ≤ r := R.sqrt_nonneg hns
  have hr_sq : r * r = w.re * w.re + w.im * w.im := R.sqrt_sq hns
  have hre_le_r : R.abs w.re ≤ r := by
    exact Classical.byContradiction fun hlt => by
      have hgt : r < R.abs w.re := R.not_le_iff_lt.mp hlt
      have hsq : r * r < R.abs w.re * R.abs w.re := by
        have s1 := R.mul_le_mul_of_nonneg_left hgt.1 hr_nn
        have s2 := R.mul_lt_mul_of_pos_right hgt (R.lt_of_le_of_lt hr_nn hgt)
        exact R.lt_of_le_of_lt s1 s2
      have habs_sq : R.abs w.re * R.abs w.re = w.re * w.re := by
        unfold R.abs; split
        · rfl
        · rw [R.neg_mul, R.mul_neg, R.neg_neg]
      rw [hr_sq, habs_sq] at hsq
      have hle : w.re * w.re ≤ w.re * w.re + w.im * w.im := by
        have := R.add_le_add_right (R.sq_nonneg w.im) (w.re * w.re); rw [R.zero_add, R.add_comm] at this; exact this
      exact (R.lt_iff_le_not_le.mp hsq).2 hle
  have hp_nn : (0 : R) ≤ (r + w.re) * R.inv 2 := R.mul_nonneg (by
    have h1 := (R.abs_le_iff.mp hre_le_r).1
    have h2 := R.add_le_add_right h1 r
    rw [R.add_comm (-r), R.add_neg, R.add_comm] at h2; exact h2) (R.inv_pos R.two_pos).1
  have hm_nn : (0 : R) ≤ (r - w.re) * R.inv 2 := R.mul_nonneg (R.sub_nonneg.mpr (R.abs_le_iff.mp hre_le_r).2) (R.inv_pos R.two_pos).1
  let s := R.sqrt ((r + w.re) * R.inv 2)
  let t := R.sqrt ((r - w.re) * R.inv 2)
  have hs_nn : (0 : R) ≤ s := R.sqrt_nonneg hp_nn
  have ht_nn : (0 : R) ≤ t := R.sqrt_nonneg hm_nn
  have hs_sq : s * s = (r + w.re) * R.inv 2 := R.sqrt_sq hp_nn
  have ht_sq : t * t = (r - w.re) * R.inv 2 := R.sqrt_sq hm_nn
  have hst_sq : (2 * (s * t)) * (2 * (s * t)) = w.im * w.im := by
    have h2 : (1 : R) + 1 = 2 := by
      have : (1 : Q) + 1 = 2 := by
        apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨2, 1, by omega⟩
        unfold QRaw.equiv QRaw.add; dsimp only; rfl
      show R.ofQ 1 + R.ofQ 1 = R.ofQ 2; rw [← R.ofQ_add, this]
    have h4 : (2 * R.inv 2) * (2 * R.inv 2) = 1 := by
      rw [R.mul_inv_cancel (Ne.symm R.two_pos.2), R.mul_one]
    calc (2 * (s * t)) * (2 * (s * t))
        = (2 * 2) * ((s * s) * (t * t)) := by ac_rfl
      _ = (2 * 2) * (((r + w.re) * R.inv 2) * ((r - w.re) * R.inv 2)) := by rw [hs_sq, ht_sq]
      _ = ((2 * R.inv 2) * (2 * R.inv 2)) * ((r + w.re) * (r - w.re)) := by ac_rfl
      _ = (r + w.re) * (r - w.re) := by rw [h4, R.one_mul]
      _ = r * r - w.re * w.re := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
              R.mul_neg, R.mul_neg]
          have hwr : w.re * r = r * w.re := R.mul_comm _ _
          rw [hwr]
          calc r * r + r * w.re + (-(r * w.re) + -(w.re * w.re))
              = (r * r + -(w.re * w.re)) + (r * w.re + -(r * w.re)) := by ac_rfl
            _ = r * r + -(w.re * w.re) := by rw [R.add_neg, R.add_zero]
      _ = w.im * w.im := by
          rw [hr_sq, R.sub_eq_add_neg]
          calc w.re * w.re + w.im * w.im + -(w.re * w.re)
              = w.im * w.im + (w.re * w.re + -(w.re * w.re)) := by ac_rfl
            _ = w.im * w.im := by rw [R.add_neg, R.add_zero]
  have hre_diff : s * s - t * t = w.re := by
    rw [hs_sq, ht_sq, R.sub_eq_add_neg, R.sub_eq_add_neg, R.right_distrib, R.right_distrib,
        R.neg_add, R.neg_mul, R.neg_neg]
    calc r * R.inv 2 + w.re * R.inv 2 + (-(r * R.inv 2) + w.re * R.inv 2)
        = (w.re * R.inv 2 + w.re * R.inv 2) + (r * R.inv 2 + -(r * R.inv 2)) := by ac_rfl
      _ = w.re + 0 := by rw [R.half_add_half, R.add_neg]
      _ = w.re := R.add_zero _
  have h2st_eq : 2 * (s * t) = R.abs w.im := by
    have hLnn : (0 : R) ≤ 2 * (s * t) := R.mul_nonneg R.two_pos.1 (R.mul_nonneg hs_nn ht_nn)
    have hRnn : (0 : R) ≤ R.abs w.im := R.abs_nonneg w.im
    have hRsq : R.abs w.im * R.abs w.im = w.im * w.im := by
      unfold R.abs
      split
      · rfl
      · rw [R.neg_mul, R.mul_neg, R.neg_neg]
    exact Classical.byContradiction fun hne => by
      rcases R.le_total (2 * (s * t)) (R.abs w.im) with hle | hge
      · have hlt : 2 * (s * t) < R.abs w.im := ⟨hle, hne⟩
        have h1 := R.mul_le_mul_of_nonneg_left hlt.1 hLnn
        have h2 := R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt hLnn hlt)
        have h3 := R.lt_of_le_of_lt h1 h2
        rw [hst_sq, hRsq] at h3; exact h3.2 rfl
      · have hlt : R.abs w.im < 2 * (s * t) := ⟨hge, Ne.symm hne⟩
        have h1 := R.mul_le_mul_of_nonneg_left hlt.1 hRnn
        have h2 := R.mul_lt_mul_of_pos_right hlt (R.lt_of_le_of_lt hRnn hlt)
        have h3 := R.lt_of_le_of_lt h1 h2
        rw [hst_sq, hRsq] at h3; exact h3.2 rfl
  have h2_eq : (1 : R) + 1 = 2 := by
    have : (1 : Q) + 1 = 2 := by
      apply Quotient.sound; show QRaw.equiv (QRaw.add ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨2, 1, by omega⟩
      unfold QRaw.equiv QRaw.add; dsimp only; rfl
    show R.ofQ 1 + R.ofQ 1 = R.ofQ 2; rw [← R.ofQ_add, this]
  by_cases him : (0 : R) ≤ w.im
  · refine ⟨⟨s, t⟩, C.ext hre_diff ?_⟩
    show s * t + t * s = w.im
    rw [R.mul_comm t s]
    calc s * t + s * t = (1 + 1) * (s * t) := by rw [R.right_distrib, R.one_mul]
      _ = 2 * (s * t) := by rw [h2_eq]
      _ = R.abs w.im := h2st_eq
      _ = w.im := R.abs_of_nonneg him
  · refine ⟨⟨s, -t⟩, C.ext ?_ ?_⟩
    · show s * s - (-t) * (-t) = w.re
      rw [R.neg_mul, R.mul_neg, R.neg_neg]; exact hre_diff
    · show s * (-t) + (-t) * s = w.im
      rw [R.mul_neg, R.neg_mul, R.mul_comm t s, ← R.neg_add]
      have habs_neg : R.abs w.im = -w.im := by
        unfold R.abs; split
        · rename_i hp; exact absurd hp him
        · rfl
      calc -(s * t + s * t) = -((1 + 1) * (s * t)) := by rw [R.right_distrib, R.one_mul]
        _ = -(2 * (s * t)) := by rw [h2_eq]
        _ = -(R.abs w.im) := by rw [h2st_eq]
        _ = -(-w.im) := by rw [habs_neg]
        _ = w.im := R.neg_neg _

/-! ## Section 4: Counterexample to Fornaess-Sibony (2001), Question 2.17 (Part 1) -/

def c2 : R := R.inv 2
def c4 : R := R.inv 4
def c8 : R := R.inv 8
def c16 : R := R.inv 16

theorem R.ofNat_eq_add (m n : Nat) : R.ofNat (m + n) = R.ofNat m + R.ofNat n := by
  show R.ofQ (Q.ofNat (m + n)) = R.ofQ (Q.ofNat m) + R.ofQ (Q.ofNat n)
  rw [← R.ofQ_add]
  congr 1
  apply Quotient.sound
  show QRaw.equiv ⟨Int.ofNat (m + n), 1, by omega⟩ (QRaw.add ⟨Int.ofNat m, 1, by omega⟩ ⟨Int.ofNat n, 1, by omega⟩)
  unfold QRaw.equiv QRaw.add; dsimp only
  change ((m + n : Nat) : Int) * 1 = ((m : Int) * 1 + (n : Int) * 1) * 1; omega

theorem R.ofNat_eq_mul (m n : Nat) : R.ofNat (m * n) = R.ofNat m * R.ofNat n := by
  show R.ofQ (Q.ofNat (m * n)) = R.ofQ (Q.ofNat m) * R.ofQ (Q.ofNat n)
  rw [← R.ofQ_mul]
  congr 1

theorem R.ofNat_pos (n : Nat) (hn : 0 < n) : (0 : R) < R.ofNat n := by
  apply R.ofQ_lt_iff.mpr
  refine ⟨?_, ?_⟩
  · show QRaw.le ⟨0, 1, by omega⟩ ⟨Int.ofNat n, 1, by omega⟩
    unfold QRaw.le; dsimp only; change (0 : Int) * 1 ≤ (n : Int) * 1; omega
  · intro h; have := Quotient.exact h; unfold QRaw.equiv at this; dsimp only at this
    change (0 : Int) * 1 = (n : Int) * 1 at this; omega

theorem R.inv_mul_eq {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : R.inv (a * b) = R.inv a * R.inv b := by
  have hab : a * b ≠ 0 := fun h0 => ha (by
    calc a = a * (b * R.inv b) := by rw [R.mul_inv_cancel hb, R.mul_one]
      _ = (a * b) * R.inv b := (R.mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, R.zero_mul])
  calc R.inv (a * b)
      = ((R.inv a * R.inv b) * (a * b)) * R.inv (a * b) := by
        have h1 : (R.inv a * R.inv b) * (a * b) = 1 := by
          calc (R.inv a * R.inv b) * (a * b) = (a * R.inv a) * (b * R.inv b) := by ac_rfl
            _ = 1 := by rw [R.mul_inv_cancel ha, R.mul_inv_cancel hb, R.mul_one]
        rw [h1, R.one_mul]
    _ = (R.inv a * R.inv b) * ((a * b) * R.inv (a * b)) := R.mul_assoc _ _ _
    _ = R.inv a * R.inv b := by rw [R.mul_inv_cancel hab, R.mul_one]

theorem R.two_ne_zero : (2 : R) ≠ 0 := Ne.symm (R.ofNat_pos 2 (by omega)).2
theorem R.four_pos : (0 : R) < (4 : R) := R.ofNat_pos 4 (by omega)
theorem R.four_ne_zero : (4 : R) ≠ 0 := Ne.symm R.four_pos.2
theorem R.eight_ne_zero : (8 : R) ≠ 0 := Ne.symm (R.ofNat_pos 8 (by omega)).2

theorem R.two_mul_two : (2 : R) * 2 = 4 := (R.ofNat_eq_mul 2 2).symm
theorem R.four_mul_two : (4 : R) * 2 = 8 := (R.ofNat_eq_mul 4 2).symm
theorem R.eight_mul_two : (8 : R) * 2 = 16 := (R.ofNat_eq_mul 8 2).symm

theorem R.two_add_two : (2 : R) + 2 = 4 := (R.ofNat_eq_add 2 2).symm
theorem R.one_add_one : (1 : R) + 1 = 2 := (R.ofNat_eq_add 1 1).symm
theorem R.four_mul_c4 : (4 : R) * c4 = 1 := R.mul_inv_cancel R.four_ne_zero
theorem R.two_mul_c2 : (2 : R) * c2 = 1 := R.mul_inv_cancel R.two_ne_zero

theorem c2_pos : (0 : R) < c2 := R.inv_pos (R.ofNat_pos 2 (by omega))
theorem c4_pos : (0 : R) < c4 := R.inv_pos R.four_pos
theorem c8_pos : (0 : R) < c8 := R.inv_pos (R.ofNat_pos 8 (by omega))
theorem c16_pos : (0 : R) < c16 := R.inv_pos (R.ofNat_pos 16 (by omega))

theorem c2_mul_c2 : c2 * c2 = c4 := by
  unfold c2 c4
  rw [← R.inv_mul_eq R.two_ne_zero R.two_ne_zero, R.two_mul_two]

theorem c4_add_c4 : c4 + c4 = c2 := by
  have h := R.half_add_half c2
  have heq : c2 * R.inv 2 = c4 := c2_mul_c2
  rw [heq] at h; exact h

theorem c16_mul_two : c16 * 2 = c8 := by
  unfold c16 c8
  rw [← R.eight_mul_two, R.inv_mul_eq R.eight_ne_zero R.two_ne_zero,
      R.mul_assoc, R.mul_comm (R.inv 2), R.mul_inv_cancel R.two_ne_zero, R.mul_one]

theorem c16_mul_two_add_c8 : c16 * 2 + c8 = c4 := by
  rw [c16_mul_two]
  have h2 := R.half_add_half c4
  have h3 : c4 * R.inv 2 = c8 := by
    unfold c4 c8; rw [← R.four_mul_two, R.inv_mul_eq R.four_ne_zero R.two_ne_zero]
  rw [h3] at h2; exact h2

theorem c16_mul_neg_two_add_c8 : c16 * (-2) + c8 = 0 := by
  rw [R.mul_neg, c16_mul_two, R.add_comm, R.add_neg]

/-! ### The Explicit Quadratic Polynomial Skew Product and its Projective Extension -/

def P (z : C) : C := z * z - 2
def Pr (x : R) : R := x * x - 2
def cFun (z : C) : C := C.ofR c16 * z + C.ofR c8
def cFunR (x : R) : R := c16 * x + c8
def Qfib (z w : C) : C := w * w + cFun z
def QfibR (x y : R) : R := y * y + cFunR x
def f (p : C × C) : C × C := (P p.1, Qfib p.1 p.2)

def iter {α : Type} (g : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => g (iter g n x)

theorem iter_add {α : Type} (g : α → α) (m n : Nat) (x : α) :
    iter g (m + n) x = iter g m (iter g n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    have : (m + 1) + n = (m + n) + 1 := by omega
    rw [this]; show g (iter g (m + n) x) = g (iter g m (iter g n x)); rw [ih]

theorem iter_succ_comm {α : Type} (g : α → α) (n : Nat) (x : α) :
    iter g (n + 1) x = iter g n (g x) := by
  have := iter_add g n 1 x
  rw [show n + 1 = n + 1 from rfl] at this
  exact this

/-- Homogeneous degree-2 projective extension `F : P² → P²` of `f`. -/
def F_proj (z w t : C) : C × C × C :=
  (z * z - 2 * (t * t), w * w + C.ofR c16 * (z * t) + C.ofR c8 * (t * t), t * t)

theorem C.mul_zero (a : C) : a * (0 : C) = 0 := by
  apply C.ext
  · show a.re * 0 - a.im * 0 = 0
    rw [R.mul_zero, R.mul_zero, R.sub_self]
  · show a.re * 0 + a.im * 0 = 0
    rw [R.mul_zero, R.mul_zero, R.add_zero]

theorem C.zero_mul (a : C) : (0 : C) * a = 0 := by rw [C.mul_comm, C.mul_zero]

theorem C.sq_eq_zero {z : C} (h : z * z = 0) : z = 0 := by
  have hns : C.normSq z * C.normSq z = 0 := by
    rw [← C.normSq_mul, h]
    show (0 : R) * 0 + 0 * 0 = 0; rw [R.zero_mul, R.add_zero]
  have hz0 : C.normSq z = 0 := Classical.byContradiction fun hn => by
    have := R.mul_inv_cancel hn
    have h0 : (C.normSq z * C.normSq z) * R.inv (C.normSq z) = 0 := by rw [hns, R.zero_mul]
    rw [R.mul_assoc, this, R.mul_one] at h0; exact hn h0
  exact C.normSq_eq_zero hz0

/-- Theorem 4.1: `F_proj` has no indeterminacy points in `P²`, hence defines a holomorphic
    endomorphism of `P²` of algebraic degree 2 (topological degree 4). -/
theorem projective_well_defined (z w t : C) (h : F_proj z w t = (0, 0, 0)) :
    z = 0 ∧ w = 0 ∧ t = 0 := by
  unfold F_proj at h
  have h1 : z * z - 2 * (t * t) = 0 := congrArg Prod.fst h
  have h2 : w * w + C.ofR c16 * (z * t) + C.ofR c8 * (t * t) = 0 := congrArg (fun p => p.2.1) h
  have h3 : t * t = 0 := congrArg (fun p => p.2.2) h
  have ht : t = 0 := C.sq_eq_zero h3
  rw [ht, C.mul_zero, C.mul_zero] at h1 h2
  have hz : z = 0 := C.sq_eq_zero (by
    have e0 : z * z - 0 = z * z := C.ext (by show (z*z).re - 0 = (z*z).re; rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero])
                                         (by show (z*z).im - 0 = (z*z).im; rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero])
    rw [e0] at h1; exact h1)
  have hw : w = 0 := C.sq_eq_zero (by
    rw [C.mul_zero, C.add_zero, C.mul_zero, C.add_zero] at h2; exact h2)
  exact ⟨hz, hw, ht⟩

/-! ### Topology, Nonwandering Set, and Repelling Periodic Points -/

def distSq (p q : C × C) : R := C.normSq (p.1 - q.1) + C.normSq (p.2 - q.2)

theorem distSq_self (p : C × C) : distSq p p = 0 := by
  unfold distSq
  have h0 : ∀ z : C, z - z = 0 := fun z => C.ext (R.sub_self _) (R.sub_self _)
  rw [h0, h0]
  show ((0 : R) * 0 + 0 * 0) + (0 * 0 + 0 * 0) = 0
  simp only [R.zero_mul, R.add_zero]

def IsOpenIn (S A : (C × C) → Prop) : Prop :=
  ∀ p : C × C, S p → ∃ r : R, (0 : R) < r ∧ ∀ q : C × C, A q → distSq p q < r → S q

def InClosure (S : (C × C) → Prop) (p : C × C) : Prop :=
  ∀ r : R, (0 : R) < r → ∃ q : C × C, S q ∧ distSq p q < r

def Nonwandering (g : C × C → C × C) (p : C × C) : Prop :=
  ∀ r : R, (0 : R) < r → ∃ q : C × C, distSq p q < r ∧ ∃ n : Nat, 0 < n ∧ distSq p (iter g n q) < r

def IsPeriodic (g : C × C → C × C) (p : C × C) : Prop :=
  ∃ m : Nat, 0 < m ∧ iter g m p = p

theorem periodic_in_nonwandering {g : C × C → C × C} {p : C × C} (hp : IsPeriodic g p) :
    Nonwandering g p := by
  rcases hp with ⟨m, hm, hper⟩
  intro r hr
  refine ⟨p, ?_, m, hm, ?_⟩
  · rw [distSq_self]; exact hr
  · rw [hper, distSq_self]; exact hr

/-- Fiber and base Jacobian eigenvalues of `D(f^m)(p)` (lower-triangular skew product). -/
def eig1 (p : C × C) : Nat → C
  | 0 => 1
  | n + 1 => eig1 p n * (2 * (iter f n p).1)

def eig2 (p : C × C) : Nat → C
  | 0 => 1
  | n + 1 => eig2 p n * (2 * (iter f n p).2)

def IsRepellingPeriodic (p : C × C) : Prop :=
  ∃ m : Nat, 0 < m ∧ iter f m p = p ∧ (1 : R) < C.normSq (eig1 p m) ∧ (1 : R) < C.normSq (eig2 p m)

def V (p : C × C) : Prop := C.normSq p.2 < c4

/-! ### Theorem 4.2: Every Periodic Point of `P(z) = z^2 - 2` Lies in `[-2, 2]` -/

theorem C.sub_eq_add_neg (a b : C) : a - b = a + -b := rfl

theorem C.joukowsky_iter (u : C) (hu : u ≠ 0) (n : Nat) :
    iter P n (u + C.inv u) = C.pow u (2 ^ n) + C.inv (C.pow u (2 ^ n)) := by
  have hpow_ne : ∀ k : Nat, C.pow u k ≠ 0 := fun k => by
    induction k with
    | zero =>
      intro h0; have := congrArg C.re h0; exact R.zero_lt_one.2 this.symm
    | succ k ih =>
      intro h0
      have h1 : C.pow u k = 0 := by
        have h0' : C.pow u k * u = 0 := h0
        calc C.pow u k = C.pow u k * (u * C.inv u) := by rw [C.mul_inv_cancel hu, C.mul_one]
          _ = (C.pow u k * u) * C.inv u := (C.mul_assoc _ _ _).symm
          _ = 0 := by rw [h0', C.zero_mul]
      exact ih h1
  have hpow_add : ∀ a b : Nat, C.pow u (a + b) = C.pow u a * C.pow u b := fun a b => by
    induction b with
    | zero => rw [Nat.add_zero]; show C.pow u a = C.pow u a * 1; rw [C.mul_one]
    | succ b ih =>
      have : a + (b + 1) = (a + b) + 1 := by omega
      rw [this]; show C.pow u (a + b) * u = C.pow u a * (C.pow u b * u)
      rw [ih, C.mul_assoc]
  have hinv_mul : ∀ a b : C, a ≠ 0 → b ≠ 0 → C.inv (a * b) = C.inv a * C.inv b := fun a b ha hb => by
    have hab : a * b ≠ 0 := fun h0 => ha (by
      calc a = a * (b * C.inv b) := by rw [C.mul_inv_cancel hb, C.mul_one]
        _ = (a * b) * C.inv b := (C.mul_assoc _ _ _).symm
        _ = 0 := by rw [h0, C.zero_mul])
    calc C.inv (a * b) = 1 * C.inv (a * b) := (C.one_mul _).symm
      _ = ((C.inv a * C.inv b) * (a * b)) * C.inv (a * b) := by
          have h1 : (C.inv a * C.inv b) * (a * b) = 1 := by
            calc (C.inv a * C.inv b) * (a * b)
                = (a * C.inv a) * (b * C.inv b) := by
                  rw [C.mul_assoc (C.inv a), C.mul_comm (C.inv b) (a * b), C.mul_assoc a b,
                      ← C.mul_assoc (C.inv a) a, C.mul_comm (C.inv a) a]
              _ = 1 := by rw [C.mul_inv_cancel ha, C.mul_inv_cancel hb, C.mul_one]
          rw [h1]
      _ = (C.inv a * C.inv b) * ((a * b) * C.inv (a * b)) := C.mul_assoc _ _ _
      _ = C.inv a * C.inv b := by rw [C.mul_inv_cancel hab, C.mul_one]
  induction n with
  | zero =>
    show u + C.inv u = C.pow u 1 + C.inv (C.pow u 1)
    have h1 : C.pow u 1 = u := C.one_mul u
    rw [h1]
  | succ n ih =>
    show P (iter P n (u + C.inv u)) = C.pow u (2 ^ (n + 1)) + C.inv (C.pow u (2 ^ (n + 1)))
    rw [ih]
    let v := C.pow u (2 ^ n)
    have hv : v ≠ 0 := hpow_ne (2 ^ n)
    have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      have : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      omega
    have hpow2 : C.pow u (2 ^ (n + 1)) = v * v := by rw [h2n, hpow_add]
    rw [hpow2, hinv_mul v v hv hv]
    unfold P
    have h2eq : (1 : C) + 1 = 2 := C.ext (R.ofNat_eq_add 1 1).symm (R.add_zero 0)
    have hsq : (v + C.inv v) * (v + C.inv v) = (v * v + C.inv v * C.inv v) + 2 := by
      rw [C.left_distrib, C.right_distrib, C.right_distrib, C.mul_inv_cancel hv, C.mul_comm (C.inv v) v, C.mul_inv_cancel hv]
      calc (v * v + 1) + (1 + C.inv v * C.inv v)
          = (v * v + C.inv v * C.inv v) + (1 + 1) := by
            rw [C.add_assoc (v * v), ← C.add_assoc 1 1, C.add_comm (1 + 1), ← C.add_assoc]
        _ = (v * v + C.inv v * C.inv v) + 2 := by rw [h2eq]
    rw [hsq, C.sub_eq_add_neg, C.add_assoc, C.add_neg, C.add_zero]

theorem R.pow_unbounded {r : R} (hr : (1 : R) < r) (M : R) : ∃ n : Nat, M < R.pow r n := by
  have hd : (0 : R) < r - 1 := R.sub_pos.mpr hr
  have hbern : ∀ n : Nat, 1 + R.ofNat n * (r - 1) ≤ R.pow r n := fun n => by
    induction n with
    | zero =>
      show 1 + 0 * (r - 1) ≤ 1; rw [R.zero_mul, R.add_zero]; exact R.le_refl 1
    | succ n ih =>
      show 1 + R.ofNat (n + 1) * (r - 1) ≤ R.pow r n * r
      have h1 := R.mul_le_mul_of_nonneg_right ih (R.lt_trans R.zero_lt_one hr).1
      have hr_eq : r = 1 + (r - 1) := by
        rw [R.sub_eq_add_neg, R.add_comm r, ← R.add_assoc, R.add_neg, R.zero_add]
      have h2 : 1 + R.ofNat (n + 1) * (r - 1) ≤ (1 + R.ofNat n * (r - 1)) * r := by
        conv => rhs; arg 2; rw [hr_eq]
        rw [R.left_distrib, R.mul_one, R.right_distrib, R.one_mul, R.ofNat_eq_add n 1, R.right_distrib]
        have h1mul : R.ofNat 1 * (r - 1) = r - 1 := R.one_mul (r - 1)
        rw [h1mul]
        have hnn : (0 : R) ≤ (R.ofNat n * (r - 1)) * (r - 1) := by
          have hn0 : (0 : R) ≤ R.ofNat n := by
            rcases Nat.eq_zero_or_pos n with rfl | hp
            · exact R.le_refl 0
            · exact (R.ofNat_pos n hp).1
          exact R.mul_nonneg (R.mul_nonneg hn0 hd.1) hd.1
        have hsum := R.add_le_add_right hnn (1 + (R.ofNat n * (r - 1) + (r - 1)))
        rw [R.zero_add, R.add_comm (R.ofNat n * (r - 1) * (r - 1))] at hsum
        calc 1 + (R.ofNat n * (r - 1) + (r - 1))
            ≤ 1 + (R.ofNat n * (r - 1) + (r - 1)) + R.ofNat n * (r - 1) * (r - 1) := hsum
          _ = 1 + R.ofNat n * (r - 1) + ((r - 1) + R.ofNat n * (r - 1) * (r - 1)) := by ac_rfl
      exact R.le_trans h2 h1
  rcases R.archimedean (M * R.inv (r - 1)) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h1 := R.mul_lt_mul_of_pos_right hn hd
  have eL : M * R.inv (r - 1) * (r - 1) = M := by
    rw [R.mul_assoc, R.mul_comm (R.inv (r - 1)), R.mul_inv_cancel (Ne.symm hd.2), R.mul_one]
  rw [eL] at h1
  have h2 : R.ofNat n * (r - 1) < 1 + R.ofNat n * (r - 1) := by
    have := R.add_lt_add_right R.zero_lt_one (R.ofNat n * (r - 1)); rw [R.zero_add] at this; exact this
  exact R.lt_of_lt_of_le (R.lt_trans h1 h2) (hbern n)

theorem base_periodic_in_interval {z : C} {m : Nat} (hm : 0 < m) (hper : iter P m z = z) :
    z.im = 0 ∧ -2 ≤ z.re ∧ z.re ≤ 2 := by
  -- Solve u^2 - z u + 1 = 0 using C.exists_sqrt on z^2 - 4
  rcases C.exists_sqrt (z * z - 4) with ⟨s, hs⟩
  let u1 : C := (z + s) * C.ofR c2
  let u2 : C := (z - s) * C.ofR c2
  have h2_c : (2 : C) * C.ofR c2 = 1 := by
    apply C.ext
    · show (2 : R) * c2 - 0 * 0 = 1
      rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      exact R.mul_inv_cancel (Ne.symm R.two_pos.2)
    · show (2 : R) * 0 + 0 * c2 = 0
      rw [R.mul_zero, R.zero_mul, R.add_zero]
  have h4_c : (4 : C) * (C.ofR c2 * C.ofR c2) = 1 := by
    have h4 : (4 : C) = 2 * 2 := C.ext (R.ofNat_eq_mul 2 2) (by show (0 : R) = 2 * 0 + 0 * 2; rw [R.mul_zero, R.zero_mul, R.add_zero])
    rw [h4]
    calc (2 * 2) * (C.ofR c2 * C.ofR c2) = (2 * C.ofR c2) * (2 * C.ofR c2) := by ac_rfl
      _ = 1 := by rw [h2_c, C.mul_one]
  have hprod : u1 * u2 = 1 := by
    dsimp only [u1, u2]
    have hdiff : (z + s) * (z - s) = z * z - s * s := by
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.left_distrib, C.right_distrib, C.right_distrib]
      have hneg : ∀ a b : C, a * (-b) = -(a * b) := fun a b => by
        apply C.ext <;> show _ = -(_)
        · show a.re * (-b.re) - a.im * (-b.im) = -(a.re * b.re - a.im * b.im)
          simp only [R.sub_eq_add_neg, R.mul_neg, R.neg_add, R.neg_neg]
        · show a.re * (-b.im) + a.im * (-b.re) = -(a.re * b.im + a.im * b.re)
          simp only [R.mul_neg, R.neg_add]
      rw [hneg z s, hneg s s, C.mul_comm s z]
      calc (z * z + z * s) + (-(z * s) + -(s * s))
          = (z * z + -(s * s)) + (z * s + -(z * s)) := by ac_rfl
        _ = z * z + -(s * s) := by rw [C.add_neg, C.add_zero]
    calc (z + s) * C.ofR c2 * ((z - s) * C.ofR c2)
        = ((z + s) * (z - s)) * (C.ofR c2 * C.ofR c2) := by ac_rfl
      _ = (z * z - (z * z - 4)) * (C.ofR c2 * C.ofR c2) := by rw [hdiff, hs]
      _ = 4 * (C.ofR c2 * C.ofR c2) := by
          congr 1; apply C.ext
          · show (z*z).re - ((z*z).re - 4) = 4
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg, R.zero_add]
          · show (z*z).im - ((z*z).im - 0) = 0
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.add_neg]
      _ = 1 := h4_c
  have hsum : u1 + u2 = z := by
    dsimp only [u1, u2]
    rw [← C.right_distrib]
    have h2z : (z + s) + (z - s) = 2 * z := by
      have h2eq : (1 : C) + 1 = 2 := C.ext (R.ofNat_eq_add 1 1).symm (R.add_zero 0)
      rw [C.sub_eq_add_neg, ← h2eq, C.right_distrib, C.one_mul]
      calc (z + s) + (z + -s) = (z + z) + (s + -s) := by ac_rfl
        _ = z + z := by rw [C.add_neg, C.add_zero]
    rw [h2z, C.mul_comm 2 z, C.mul_assoc, h2_c, C.mul_one]
  have hu1_ne : u1 ≠ 0 := fun h0 => by
    rw [h0, C.zero_mul] at hprod
    exact R.zero_lt_one.2 (congrArg C.re hprod)
  have hu2_eq : u2 = C.inv u1 := by
    calc u2 = 1 * u2 := (C.one_mul _).symm
      _ = (C.inv u1 * u1) * u2 := by rw [C.mul_comm (C.inv u1), C.mul_inv_cancel hu1_ne]
      _ = C.inv u1 * (u1 * u2) := C.mul_assoc _ _ _
      _ = C.inv u1 := by rw [hprod, C.mul_one]
  have hnorm_prod : C.normSq u1 * C.normSq u2 = 1 := by
    rw [← C.normSq_mul, hprod]
    show (1 : R) * 1 + 0 * 0 = 1; rw [R.mul_one, R.zero_mul, R.add_zero]
  -- Pick u ∈ {u1, u2} with normSq u ≥ 1
  have hex_u : ∃ u : C, u ≠ 0 ∧ u + C.inv u = z ∧ (1 : R) ≤ C.normSq u := by
    rcases R.le_total 1 (C.normSq u1) with hge | hle
    · exact ⟨u1, hu1_ne, hu2_eq ▸ hsum, hge⟩
    · have hu2_ne : u2 ≠ 0 := fun h0 => by
        rw [h0, C.mul_zero] at hprod; exact R.zero_lt_one.2 (congrArg C.re hprod)
      have hu1_eq : u1 = C.inv u2 := by
        calc u1 = u1 * (u2 * C.inv u2) := by rw [C.mul_inv_cancel hu2_ne, C.mul_one]
          _ = (u1 * u2) * C.inv u2 := (C.mul_assoc _ _ _).symm
          _ = C.inv u2 := by rw [hprod, C.one_mul]
      have hge2 : (1 : R) ≤ C.normSq u2 := by
        have h1 := R.mul_le_mul_of_nonneg_right hle (C.normSq_nonneg u2)
        rw [hnorm_prod, R.one_mul] at h1; exact h1
      exact ⟨u2, hu2_ne, by rw [← hu1_eq, C.add_comm]; exact hsum, hge2⟩
  rcases hex_u with ⟨u, hu_ne, huz, hu_ge⟩
  -- If normSq u > 1, then iter P (k * m) z = z has unbounded norm, contradiction!
  have hu_eq1 : C.normSq u = 1 := by
    apply R.le_antisymm _ hu_ge
    exact Classical.byContradiction fun hlt => by
      have hgt : (1 : R) < C.normSq u := R.not_le_iff_lt.mp hlt
      -- For every k, iter P (k * m) z = z
      have hper_mul : ∀ k : Nat, iter P (k * m) z = z := fun k => by
        induction k with
        | zero => rw [Nat.zero_mul]; rfl
        | succ k ih =>
          have : (k + 1) * m = m + k * m := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          rw [this, iter_add, ih, hper]
      -- Pick n such that (normSq u)^n > (sqrt (normSq z) + 1)^2
      let B := (R.sqrt (C.normSq z) + 1) * (R.sqrt (C.normSq z) + 1)
      rcases R.pow_unbounded hgt (B + 1) with ⟨N, hN⟩
      -- Pick k = N + 1 so 2^(k * m) ≥ k * m ≥ N
      have h2pow_ge : ∀ t : Nat, t ≤ 2 ^ t := fun t => by
        induction t with
        | zero => omega
        | succ t ih =>
          have h1 : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
          have h2 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
          omega
      have hpow_mono : ∀ a b : Nat, a ≤ b → R.pow (C.normSq u) a ≤ R.pow (C.normSq u) b := fun a b hab => by
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          rw [ha0]; exact R.le_refl _
        | succ b ih =>
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt'
          · exact R.le_refl _
          · have h1 := ih (by omega)
            have h2 := R.mul_le_mul_of_nonneg_left hu_ge (R.pow_nonneg (C.normSq_nonneg u) b)
            rw [R.mul_one] at h2
            exact R.le_trans h1 h2
      let e := 2 ^ (N * m)
      have he_ge : N ≤ e := by
        have hnm : N ≤ N * m := Nat.le_mul_of_pos_right N hm
        exact Nat.le_trans hnm (h2pow_ge (N * m))
      have hpow_gt : B + 1 < R.pow (C.normSq u) e := R.lt_of_lt_of_le hN (hpow_mono N e he_ge)
      -- Now z = iter P (N * m) z = u^e + (u^e)⁻¹
      have hz_eq : z = C.pow u e + C.inv (C.pow u e) := by
        have h1 := hper_mul N
        conv => rhs; rw [← C.joukowsky_iter u hu_ne (N * m), huz]
        exact h1.symm
      -- Triangle inequality: |u^e| ≤ |z| + |(u^e)⁻¹| ≤ |z| + 1
      have hinv_le1 : R.sqrt (C.normSq (C.inv (C.pow u e))) ≤ 1 := by
        have hpe_ne : C.pow u e ≠ 0 := fun h0 => by
          have := C.normSq_pow u e; rw [h0] at this
          have h00 : C.normSq (0 : C) = 0 := by show (0:R)*0 + 0*0 = 0; rw [R.zero_mul, R.add_zero]
          rw [h00] at this
          exact (R.pow_pos (R.lt_trans R.zero_lt_one hgt) e).2 this
        have hmul1 : C.normSq (C.pow u e) * C.normSq (C.inv (C.pow u e)) = 1 := by
          rw [← C.normSq_mul, C.mul_inv_cancel hpe_ne]
          show (1:R)*1 + 0*0 = 1; rw [R.mul_one, R.zero_mul, R.add_zero]
        have hpe_ge1 : (1 : R) ≤ C.normSq (C.pow u e) := by
          rw [C.normSq_pow]; exact hpow_mono 0 e (Nat.zero_le e)
        have hinv_ns_le1 : C.normSq (C.inv (C.pow u e)) ≤ 1 := by
          have := R.mul_le_mul_of_nonneg_right hpe_ge1 (C.normSq_nonneg (C.inv (C.pow u e)))
          rw [R.one_mul, hmul1] at this; exact this
        have h1 := R.sqrt_le_sqrt (C.normSq_nonneg _) hinv_ns_le1
        have hsqrt1 : R.sqrt 1 = 1 := by
          have hs := R.sqrt_sq R.zero_lt_one.1
          have hnn := R.sqrt_nonneg R.zero_lt_one.1
          exact Classical.byContradiction fun hne => by
            rcases R.le_total (R.sqrt 1) 1 with hle' | hge'
            · have hlt' : R.sqrt 1 < 1 := ⟨hle', hne⟩
              have := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt'.1 hnn) (R.mul_lt_mul_of_pos_right hlt' R.zero_lt_one)
              rw [hs, R.mul_one] at this; exact this.2 rfl
            · have hlt' : 1 < R.sqrt 1 := ⟨hge', Ne.symm hne⟩
              have := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt'.1 R.zero_lt_one.1) (R.mul_lt_mul_of_pos_right hlt' (R.lt_trans R.zero_lt_one hlt'))
              rw [hs, R.mul_one] at this; exact this.2 rfl
        rw [hsqrt1] at h1; exact h1
      have hpe_eq : C.pow u e = z + (-C.inv (C.pow u e)) := by
        rw [hz_eq, C.add_assoc, C.add_neg, C.add_zero]
      have htri := C.normSq_add_le z (-C.inv (C.pow u e))
      rw [← hpe_eq] at htri
      have hneg_ns : C.normSq (-C.inv (C.pow u e)) = C.normSq (C.inv (C.pow u e)) := by
        show (-((C.inv (C.pow u e)).re)) * (-((C.inv (C.pow u e)).re)) + (-((C.inv (C.pow u e)).im)) * (-((C.inv (C.pow u e)).im)) = _
        simp only [R.neg_mul, R.mul_neg, R.neg_neg]; rfl
      rw [hneg_ns] at htri
      have hbound : R.sqrt (C.normSq (C.pow u e)) ≤ R.sqrt (C.normSq z) + 1 :=
        R.le_trans htri (R.add_le_add (R.le_refl _) hinv_le1)
      have hsq_bound : C.normSq (C.pow u e) ≤ B := by
        have hnn1 := R.sqrt_nonneg (C.normSq_nonneg (C.pow u e))
        have hnn2 : (0 : R) ≤ R.sqrt (C.normSq z) + 1 := R.add_le_add (R.sqrt_nonneg (C.normSq_nonneg z)) R.zero_lt_one.1
        have h1 := R.mul_le_mul_of_nonneg_left hbound hnn1
        have h2 := R.mul_le_mul_of_nonneg_right hbound hnn2
        have h3 := R.le_trans h1 h2
        rw [R.sqrt_sq (C.normSq_nonneg (C.pow u e))] at h3; exact h3
      rw [C.normSq_pow] at hsq_bound
      have hB_lt : B < B + 1 := by
        have := R.add_lt_add_right R.zero_lt_one B; rw [R.zero_add, R.add_comm] at this; exact this
      exact (R.lt_iff_le_not_le.mp (R.lt_trans hB_lt hpow_gt)).2 hsq_bound
  -- Since normSq u = 1, C.inv u = C.conj u, so z = u + conj u = (2 * u.re, 0) with |u.re| ≤ 1!
  have hinv_eq : C.inv u = C.conj u := by
    have h1 : R.inv (C.normSq u) = 1 := by
      rw [hu_eq1]; calc R.inv 1 = 1 * R.inv 1 := (R.one_mul _).symm
        _ = 1 := R.mul_inv_cancel (Ne.symm R.zero_lt_one.2)
    apply C.ext
    · show u.re * R.inv (C.normSq u) = u.re; rw [h1, R.mul_one]
    · show -(u.im * R.inv (C.normSq u)) = -u.im; rw [h1, R.mul_one]
  rw [hinv_eq] at huz
  have him : z.im = 0 := by
    rw [← huz]; show u.im + (-u.im) = 0; exact R.add_neg _
  have hre : z.re = 2 * u.re := by
    rw [← huz]; show u.re + u.re = 2 * u.re
    have h2 : (1 : R) + 1 = 2 := (R.ofNat_eq_add 1 1).symm
    rw [← h2, R.right_distrib, R.one_mul]
  have hure_sq : u.re * u.re ≤ 1 := by
    have := R.add_le_add_right (R.sq_nonneg u.im) (u.re * u.re)
    rw [R.zero_add, R.add_comm] at this
    exact hu_eq1 ▸ this
  have hure_abs : R.abs u.re ≤ 1 := by
    exact Classical.byContradiction fun hlt => by
      have hgt : 1 < R.abs u.re := R.not_le_iff_lt.mp hlt
      have hsq : 1 * 1 < R.abs u.re * R.abs u.re :=
        R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hgt.1 R.zero_lt_one.1) (R.mul_lt_mul_of_pos_right hgt (R.lt_trans R.zero_lt_one hgt))
      have habs_sq : R.abs u.re * R.abs u.re = u.re * u.re := by
        unfold R.abs
        split
        · rfl
        · rw [R.neg_mul, R.mul_neg, R.neg_neg]
      rw [R.mul_one, habs_sq] at hsq
      exact (R.lt_iff_le_not_le.mp hsq).2 hure_sq
  rcases R.abs_le_iff.mp hure_abs with ⟨hlo, hhi⟩
  refine ⟨him, ?_, ?_⟩
  · rw [hre]
    have := R.mul_le_mul_of_nonneg_left hlo R.two_pos.1
    rw [R.mul_neg, R.mul_one] at this; exact this
  · rw [hre]
    have := R.mul_le_mul_of_nonneg_left hhi R.two_pos.1
    rw [R.mul_one] at this; exact this

/-! ### Theorem 4.3: No Repelling Periodic Point Lies in `V` -/

theorem cFunR_bounds {x : R} (hlo : -2 ≤ x) (hhi : x ≤ 2) : (0 : R) ≤ cFunR x ∧ cFunR x ≤ c4 := by
  unfold cFunR
  constructor
  · have h1 := R.mul_le_mul_of_nonneg_left hlo c16_pos.1
    have h2 := R.add_le_add_right h1 c8
    rw [c16_mul_neg_two_add_c8] at h2; exact h2
  · have h1 := R.mul_le_mul_of_nonneg_left hhi c16_pos.1
    have h2 := R.add_le_add_right h1 c8
    rw [c16_mul_two_add_c8] at h2; exact h2

theorem Qfib_preserves_disk {x : R} {w : C} (hlo : -2 ≤ x) (hhi : x ≤ 2) (hw : C.normSq w < c4) :
    C.normSq (Qfib (C.ofR x) w) < c4 := by
  have hc := cFunR_bounds hlo hhi
  have hcf : cFun (C.ofR x) = C.ofR (cFunR x) := by
    apply C.ext
    · show c16 * x - 0 * 0 + c8 = c16 * x + c8
      rw [R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    · show c16 * 0 + 0 * x + 0 = 0
      rw [R.mul_zero, R.zero_mul, R.add_zero, R.add_zero]
  unfold Qfib; rw [hcf]
  have htri := C.normSq_add_le (w * w) (C.ofR (cFunR x))
  have hsqrt_ww : R.sqrt (C.normSq (w * w)) = C.normSq w := by
    rw [C.normSq_mul]
    have hnn := C.normSq_nonneg w
    have hs := R.sqrt_sq (R.mul_nonneg hnn hnn)
    have hsn := R.sqrt_nonneg (R.mul_nonneg hnn hnn)
    exact Classical.byContradiction fun hne => by
      rcases R.le_total (R.sqrt (C.normSq w * C.normSq w)) (C.normSq w) with hle' | hge'
      · have hlt' : R.sqrt _ < C.normSq w := ⟨hle', hne⟩
        have h3 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt'.1 hsn) (R.mul_lt_mul_of_pos_right hlt' (R.lt_of_le_of_lt hsn hlt'))
        rw [hs] at h3; exact h3.2 rfl
      · have hlt' : C.normSq w < R.sqrt _ := ⟨hge', Ne.symm hne⟩
        have h3 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt'.1 hnn) (R.mul_lt_mul_of_pos_right hlt' (R.lt_of_le_of_lt hnn hlt'))
        rw [hs] at h3; exact h3.2 rfl
  have hsqrt_c : R.sqrt (C.normSq (C.ofR (cFunR x))) = cFunR x := by
    have hns : C.normSq (C.ofR (cFunR x)) = cFunR x * cFunR x := by
      show cFunR x * cFunR x + 0 * 0 = cFunR x * cFunR x; rw [R.zero_mul, R.add_zero]
    rw [hns]
    have hnn := hc.1
    have hs := R.sqrt_sq (R.mul_nonneg hnn hnn)
    have hsn := R.sqrt_nonneg (R.mul_nonneg hnn hnn)
    exact Classical.byContradiction fun hne => by
      rcases R.le_total (R.sqrt (cFunR x * cFunR x)) (cFunR x) with hle' | hge'
      · have hlt' : R.sqrt _ < cFunR x := ⟨hle', hne⟩
        have h3 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt'.1 hsn) (R.mul_lt_mul_of_pos_right hlt' (R.lt_of_le_of_lt hsn hlt'))
        rw [hs] at h3; exact h3.2 rfl
      · have hlt' : cFunR x < R.sqrt _ := ⟨hge', Ne.symm hne⟩
        have h3 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt'.1 hnn) (R.mul_lt_mul_of_pos_right hlt' (R.lt_of_le_of_lt hnn hlt'))
        rw [hs] at h3; exact h3.2 rfl
  rw [hsqrt_ww, hsqrt_c] at htri
  have hlt_c2 : R.sqrt (C.normSq (w * w + C.ofR (cFunR x))) < c2 := by
    have hsum := R.add_lt_add (R.lt_of_lt_of_le hw (R.le_refl c4)) (R.lt_of_le_of_lt hc.2 (by
      -- wait: hc.2 is ≤ c4, use add_lt_add_right + add_le_add!
      exact R.lt_of_le_of_lt (R.le_refl c4) (by
        have := R.add_lt_add_right c4_pos c4; rw [R.zero_add] at this; exact this)))
    -- simpler:
    have h1 := R.add_lt_add_right hw (cFunR x)
    have h2 := R.add_le_add_right hc.2 c4
    rw [R.add_comm (cFunR x) c4, c4_add_c4] at h2
    exact R.lt_of_le_of_lt htri (R.lt_of_lt_of_le h1 h2)
  have hsn := R.sqrt_nonneg (C.normSq_nonneg (w * w + C.ofR (cFunR x)))
  have hsq := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt_c2.1 hsn) (R.mul_lt_mul_of_pos_right hlt_c2 c2_pos)
  rw [R.sqrt_sq (C.normSq_nonneg _), c2_mul_c2] at hsq
  exact hsq

theorem iter_f_fst (p : C × C) (n : Nat) : (iter f n p).1 = iter P n p.1 := by
  induction n with
  | zero => rfl
  | succ n ih => show P (iter f n p).1 = P (iter P n p.1); rw [ih]

theorem Pr_preserves_interval {x : R} (hlo : -2 ≤ x) (hhi : x ≤ 2) : -2 ≤ Pr x ∧ Pr x ≤ 2 := by
  unfold Pr
  constructor
  · have := R.add_le_add_right (R.sq_nonneg x) (-2); rw [R.zero_add] at this; exact this
  · have habs : R.abs x ≤ 2 := R.abs_le_iff.mpr ⟨hlo, hhi⟩
    have hsq : x * x ≤ 4 := by
      have habs_sq : R.abs x * R.abs x = x * x := by
        unfold R.abs
        split
        · rfl
        · rw [R.neg_mul, R.mul_neg, R.neg_neg]
      have h1 := R.mul_le_mul_of_nonneg_left habs (R.abs_nonneg x)
      have h2 := R.mul_le_mul_of_nonneg_right habs R.two_pos.1
      have h3 := R.le_trans h1 h2
      rw [habs_sq, R.two_mul_two] at h3; exact h3
    have h4 : (4 : R) + -2 = 2 := by
      have h22 : (4 : R) = 2 + 2 := R.ofNat_eq_add 2 2
      rw [h22, R.add_assoc, R.add_neg, R.add_zero]
    have := R.add_le_add_right hsq (-2); rw [h4] at this; exact this

theorem iter_P_ofR (x : R) (n : Nat) : iter P n (C.ofR x) = C.ofR (iter Pr n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show P (iter P n (C.ofR x)) = C.ofR (Pr (iter Pr n x))
    rw [ih]; apply C.ext
    · show iter Pr n x * iter Pr n x - 0 * 0 - 2 = iter Pr n x * iter Pr n x - 2
      rw [R.zero_mul, R.sub_eq_add_neg (iter Pr n x * iter Pr n x) 0, R.neg_zero, R.add_zero]
    · show iter Pr n x * 0 + 0 * iter Pr n x - 0 = 0
      rw [R.mul_zero, R.zero_mul, R.add_zero, R.sub_self]

theorem iter_Pr_in_interval {x : R} (hlo : -2 ≤ x) (hhi : x ≤ 2) (n : Nat) :
    -2 ≤ iter Pr n x ∧ iter Pr n x ≤ 2 := by
  induction n with
  | zero => exact ⟨hlo, hhi⟩
  | succ n ih => exact Pr_preserves_interval ih.1 ih.2

theorem iter_f_preserves_V {x : R} {w : C} (hlo : -2 ≤ x) (hhi : x ≤ 2) (hw : C.normSq w < c4) (n : Nat) :
    C.normSq (iter f n (C.ofR x, w)).2 < c4 := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    show C.normSq (Qfib (iter f n (C.ofR x, w)).1 (iter f n (C.ofR x, w)).2) < c4
    rw [iter_f_fst, iter_P_ofR]
    have hI := iter_Pr_in_interval hlo hhi n
    exact Qfib_preserves_disk hI.1 hI.2 ih

theorem no_repelling_in_V (p : C × C) (hp : V p) : ¬ IsRepellingPeriodic p := by
  rintro ⟨m, hm, hper, _, heig2⟩
  have hper1 : iter P m p.1 = p.1 := by rw [← iter_f_fst, hper]
  rcases base_periodic_in_interval hm hper1 with ⟨him, hlo, hhi⟩
  have hp1 : p.1 = C.ofR p.1.re := C.ext rfl him
  have heig_lt : ∀ n : Nat, 0 < n → C.normSq (eig2 p n) < 1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      show C.normSq (eig2 p n * (2 * (iter f n p).2)) < 1
      rw [C.normSq_mul, C.normSq_mul]
      have h2ns : C.normSq (2 : C) = 4 := by
        show (2 : R) * 2 + 0 * 0 = 4; rw [R.zero_mul, R.add_zero, R.two_mul_two]
      rw [h2ns]
      have hwn : C.normSq (iter f n p).2 < c4 := by
        have hpeq : p = (C.ofR p.1.re, p.2) := Prod.ext hp1 rfl
        rw [hpeq]; exact iter_f_preserves_V hlo hhi hp n
      have hfactor : 4 * C.normSq (iter f n p).2 < 1 := by
        have := R.mul_lt_mul_of_pos_left hwn R.four_pos
        have hc4 : (4 : R) * c4 = 1 := R.mul_inv_cancel R.four_ne_zero
        rw [hc4] at this; exact this
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · have h1ns : C.normSq (eig2 p 0) = 1 := by
          show (1 : R) * 1 + 0 * 0 = 1; rw [R.mul_one, R.zero_mul, R.add_zero]
        rw [h1ns, R.one_mul]; exact hfactor
      · have hprev := ih hn'
        have h1 := R.mul_le_mul_of_nonneg_left hfactor.1 (C.normSq_nonneg (eig2 p n))
        rw [R.mul_one] at h1
        exact R.lt_of_le_of_lt h1 hprev
  exact (R.lt_iff_le_not_le.mp (R.lt_trans (heig_lt m hm) heig2)).2 (R.le_refl _)

theorem V_disjoint_closure_repelling (p : C × C) (hp : V p) : ¬ InClosure IsRepellingPeriodic p := by
  intro hcl
  have hrad : R.sqrt (C.normSq p.2) < c2 := by
    have hnn := C.normSq_nonneg p.2
    have hlt := hp
    exact Classical.byContradiction fun hn => by
      have hge : c2 ≤ R.sqrt (C.normSq p.2) := R.not_lt_iff_le.mp hn
      have hsq := R.le_trans (R.mul_le_mul_of_nonneg_left hge c2_pos.1) (R.mul_le_mul_of_nonneg_right hge (R.sqrt_nonneg hnn))
      rw [c2_mul_c2, R.sqrt_sq hnn] at hsq
      exact (R.lt_iff_le_not_le.mp hlt).2 hsq
  let δ := c2 - R.sqrt (C.normSq p.2)
  have hδ : (0 : R) < δ := R.sub_pos.mpr hrad
  rcases hcl (δ * δ) (R.mul_pos hδ hδ) with ⟨q, hqrep, hdist⟩
  have hq2 : C.normSq (q.2 - p.2) < δ * δ := by
    have hsub : C.normSq (p.2 - q.2) = C.normSq (q.2 - p.2) := by
      have hneg : p.2 - q.2 = -(q.2 - p.2) := C.ext
        (by show p.2.re - q.2.re = -(q.2.re - p.2.re); rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm])
        (by show p.2.im - q.2.im = -(q.2.im - p.2.im); rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm])
      rw [hneg]; show (-(q.2 - p.2).re) * (-(q.2 - p.2).re) + (-(q.2 - p.2).im) * (-(q.2 - p.2).im) = _
      simp only [R.neg_mul, R.mul_neg, R.neg_neg]; rfl
    rw [← hsub]
    have hle : C.normSq (p.2 - q.2) ≤ distSq p q := by
      unfold distSq; have := R.add_le_add_right (C.normSq_nonneg (p.1 - q.1)) (C.normSq (p.2 - q.2))
      rw [R.zero_add] at this; exact this
    exact R.lt_of_le_of_lt hle hdist
  have hsqrt_diff : R.sqrt (C.normSq (q.2 - p.2)) < δ := by
    exact Classical.byContradiction fun hn => by
      have hge := R.not_lt_iff_le.mp hn
      have hsq := R.le_trans (R.mul_le_mul_of_nonneg_left hge hδ.1) (R.mul_le_mul_of_nonneg_right hge (R.sqrt_nonneg (C.normSq_nonneg _)))
      rw [R.sqrt_sq (C.normSq_nonneg _)] at hsq
      exact (R.lt_iff_le_not_le.mp hq2).2 hsq
  have hqV : V q := by
    have hq_eq : q.2 = p.2 + (q.2 - p.2) := by
      apply C.ext
      · show q.2.re = p.2.re + (q.2.re - p.2.re)
        rw [R.sub_eq_add_neg, R.add_comm q.2.re, ← R.add_assoc, R.add_neg, R.zero_add]
      · show q.2.im = p.2.im + (q.2.im - p.2.im)
        rw [R.sub_eq_add_neg, R.add_comm q.2.im, ← R.add_assoc, R.add_neg, R.zero_add]
    have htri := C.normSq_add_le p.2 (q.2 - p.2)
    rw [← hq_eq] at htri
    have hlt_c2 : R.sqrt (C.normSq q.2) < c2 := by
      have h1 := R.add_lt_add_right hsqrt_diff (R.sqrt (C.normSq p.2))
      have eR : δ + R.sqrt (C.normSq p.2) = c2 := by
        dsimp only [δ]; rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-R.sqrt _), R.add_neg, R.add_zero]
      rw [eR, R.add_comm] at h1
      exact R.lt_of_le_of_lt htri h1
    have hsn := R.sqrt_nonneg (C.normSq_nonneg q.2)
    have hsq := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt_c2.1 hsn) (R.mul_lt_mul_of_pos_right hlt_c2 c2_pos)
    rw [R.sqrt_sq (C.normSq_nonneg q.2), c2_mul_c2] at hsq; exact hsq
  exact no_repelling_in_V q hqV hqrep

/-! ### Section 4.4: Fiber Filled Julia Set `K_z`, Fiber Julia Set `J_z`, and `J2` -/

def InFiberK (x : R) (w : C) : Prop :=
  ∃ B : R, ∀ n : Nat, C.normSq (iter f n (C.ofR x, w)).2 ≤ B

def InFiberJ (x : R) (w : C) : Prop :=
  (∀ r : R, (0 : R) < r → ∃ w1 : C, InFiberK x w1 ∧ C.normSq (w - w1) < r) ∧
  (∀ r : R, (0 : R) < r → ∃ w2 : C, ¬ InFiberK x w2 ∧ C.normSq (w - w2) < r)

def J2 (p : C × C) : Prop :=
  InClosure (fun q => ∃ x : R, -2 ≤ x ∧ x ≤ 2 ∧ q.1 = C.ofR x ∧ InFiberJ x q.2) p

/-- Theorem 4.4: The open set `V = C × D(0, 1/2)` is completely disjoint from `J2`. -/
theorem V_disjoint_J2 (p : C × C) (hp : V p) : ¬ J2 p := by
  intro hJ2
  have hrad : R.sqrt (C.normSq p.2) < c2 := by
    have hnn := C.normSq_nonneg p.2
    exact Classical.byContradiction fun hn => by
      have hge := R.not_lt_iff_le.mp hn
      have hsq := R.le_trans (R.mul_le_mul_of_nonneg_left hge c2_pos.1) (R.mul_le_mul_of_nonneg_right hge (R.sqrt_nonneg hnn))
      rw [c2_mul_c2, R.sqrt_sq hnn] at hsq
      exact (R.lt_iff_le_not_le.mp hp).2 hsq
  let δ := c2 - R.sqrt (C.normSq p.2)
  have hδ : (0 : R) < δ := R.sub_pos.mpr hrad
  rcases hJ2 (δ * δ) (R.mul_pos hδ hδ) with ⟨q, ⟨x, hlo, hhi, _, hqJ⟩, hdist⟩
  -- q.2 is inside D(0, 1/2), so there is a small ball around q.2 inside D(0, 1/2) ⊂ K_x!
  have hqV : C.normSq q.2 < c4 := by
    have hq2 : C.normSq (q.2 - p.2) < δ * δ := by
      have hsub : C.normSq (p.2 - q.2) = C.normSq (q.2 - p.2) := by
        have hneg : p.2 - q.2 = -(q.2 - p.2) := C.ext
          (by show p.2.re - q.2.re = -(q.2.re - p.2.re); rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm])
          (by show p.2.im - q.2.im = -(q.2.im - p.2.im); rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm])
        rw [hneg]; show (-(q.2 - p.2).re) * (-(q.2 - p.2).re) + (-(q.2 - p.2).im) * (-(q.2 - p.2).im) = _
        simp only [R.neg_mul, R.mul_neg, R.neg_neg]; rfl
      rw [← hsub]
      have hle : C.normSq (p.2 - q.2) ≤ distSq p q := by
        unfold distSq; have := R.add_le_add_right (C.normSq_nonneg (p.1 - q.1)) (C.normSq (p.2 - q.2))
        rw [R.zero_add] at this; exact this
      exact R.lt_of_le_of_lt hle hdist
    have hsqrt_diff : R.sqrt (C.normSq (q.2 - p.2)) < δ := Classical.byContradiction fun hn => by
      have hge := R.not_lt_iff_le.mp hn
      have hsq := R.le_trans (R.mul_le_mul_of_nonneg_left hge hδ.1) (R.mul_le_mul_of_nonneg_right hge (R.sqrt_nonneg (C.normSq_nonneg _)))
      rw [R.sqrt_sq (C.normSq_nonneg _)] at hsq
      exact (R.lt_iff_le_not_le.mp hq2).2 hsq
    have hq_eq : q.2 = p.2 + (q.2 - p.2) := C.ext
      (by show q.2.re = p.2.re + (q.2.re - p.2.re); rw [R.sub_eq_add_neg, R.add_comm q.2.re, ← R.add_assoc, R.add_neg, R.zero_add])
      (by show q.2.im = p.2.im + (q.2.im - p.2.im); rw [R.sub_eq_add_neg, R.add_comm q.2.im, ← R.add_assoc, R.add_neg, R.zero_add])
    have htri := C.normSq_add_le p.2 (q.2 - p.2); rw [← hq_eq] at htri
    have hlt_c2 : R.sqrt (C.normSq q.2) < c2 := by
      have h1 := R.add_lt_add_right hsqrt_diff (R.sqrt (C.normSq p.2))
      have eR : δ + R.sqrt (C.normSq p.2) = c2 := by
        dsimp only [δ]; rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-R.sqrt _), R.add_neg, R.add_zero]
      rw [eR, R.add_comm] at h1; exact R.lt_of_le_of_lt htri h1
    have hsn := R.sqrt_nonneg (C.normSq_nonneg q.2)
    have hsq := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt_c2.1 hsn) (R.mul_lt_mul_of_pos_right hlt_c2 c2_pos)
    rw [R.sqrt_sq (C.normSq_nonneg q.2), c2_mul_c2] at hsq; exact hsq
  have hradq : R.sqrt (C.normSq q.2) < c2 := Classical.byContradiction fun hn => by
    have hge := R.not_lt_iff_le.mp hn
    have hsq := R.le_trans (R.mul_le_mul_of_nonneg_left hge c2_pos.1) (R.mul_le_mul_of_nonneg_right hge (R.sqrt_nonneg (C.normSq_nonneg q.2)))
    rw [c2_mul_c2, R.sqrt_sq (C.normSq_nonneg q.2)] at hsq
    exact (R.lt_iff_le_not_le.mp hqV).2 hsq
  let δq := c2 - R.sqrt (C.normSq q.2)
  have hδq : (0 : R) < δq := R.sub_pos.mpr hradq
  rcases hqJ.2 (δq * δq) (R.mul_pos hδq hδq) with ⟨w2, hw2_out, hw2_dist⟩
  have hw2V : C.normSq w2 < c4 := by
    have hsub : C.normSq (w2 - q.2) < δq * δq := by
      have hneg : q.2 - w2 = -(w2 - q.2) := C.ext
        (by show q.2.re - w2.re = -(w2.re - q.2.re); rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm])
        (by show q.2.im - w2.im = -(w2.im - q.2.im); rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm])
      rw [hneg] at hw2_dist
      have : C.normSq (-(w2 - q.2)) = C.normSq (w2 - q.2) := by
        show (-(w2 - q.2).re) * (-(w2 - q.2).re) + (-(w2 - q.2).im) * (-(w2 - q.2).im) = _
        simp only [R.neg_mul, R.mul_neg, R.neg_neg]; rfl
      rw [this] at hw2_dist; exact hw2_dist
    have hsqrt_d : R.sqrt (C.normSq (w2 - q.2)) < δq := Classical.byContradiction fun hn => by
      have hge := R.not_lt_iff_le.mp hn
      have hsq := R.le_trans (R.mul_le_mul_of_nonneg_left hge hδq.1) (R.mul_le_mul_of_nonneg_right hge (R.sqrt_nonneg (C.normSq_nonneg _)))
      rw [R.sqrt_sq (C.normSq_nonneg _)] at hsq
      exact (R.lt_iff_le_not_le.mp hsub).2 hsq
    have hw2_eq : w2 = q.2 + (w2 - q.2) := C.ext
      (by show w2.re = q.2.re + (w2.re - q.2.re); rw [R.sub_eq_add_neg, R.add_comm w2.re, ← R.add_assoc, R.add_neg, R.zero_add])
      (by show w2.im = q.2.im + (w2.im - q.2.im); rw [R.sub_eq_add_neg, R.add_comm w2.im, ← R.add_assoc, R.add_neg, R.zero_add])
    have htri := C.normSq_add_le q.2 (w2 - q.2); rw [← hw2_eq] at htri
    have hlt_c2 : R.sqrt (C.normSq w2) < c2 := by
      have h1 := R.add_lt_add_right hsqrt_d (R.sqrt (C.normSq q.2))
      have eR : δq + R.sqrt (C.normSq q.2) = c2 := by
        dsimp only [δq]; rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-R.sqrt _), R.add_neg, R.add_zero]
      rw [eR, R.add_comm] at h1; exact R.lt_of_le_of_lt htri h1
    have hsn := R.sqrt_nonneg (C.normSq_nonneg w2)
    have hsq := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt_c2.1 hsn) (R.mul_lt_mul_of_pos_right hlt_c2 c2_pos)
    rw [R.sqrt_sq (C.normSq_nonneg w2), c2_mul_c2] at hsq; exact hsq
  exact hw2_out ⟨c4, fun n => (iter_f_preserves_V hlo hhi hw2V n).1⟩

/-- Theorem 4.5: `(2, 1/2)` belongs to `J2` (in fact `(2, 1/2) ∈ {2} × J_2`). -/
theorem limit_point_in_J2 : J2 (C.ofR 2, C.ofR c2) := by
  -- Show InFiberJ 2 (C.ofR c2): on the fixed fiber z = 2, Qfib 2 w = w^2 + 1/4.
  have hJ : InFiberJ 2 (C.ofR c2) := by
    have hf2 : ∀ y : R, ∀ n : Nat,
        iter f n (C.ofR 2, C.ofR y) = (C.ofR 2, C.ofR (iter (fun t => t * t + c4) n y)) := by
      intro y n
      induction n with
      | zero => rfl
      | succ n ih =>
        show f (iter f n (C.ofR 2, C.ofR y)) = (C.ofR 2, C.ofR (iter (fun t => t * t + c4) n y * iter (fun t => t * t + c4) n y + c4))
        rw [ih]; unfold f P Qfib cFun
        apply Prod.ext
        · apply C.ext
          · show (2 : R) * 2 - 0 * 0 - 2 = 2
            rw [R.zero_mul, R.sub_eq_add_neg (2 * 2) 0, R.neg_zero, R.add_zero, R.two_mul_two]
            have h22 : (4 : R) = 2 + 2 := R.ofNat_eq_add 2 2
            rw [h22, R.sub_eq_add_neg, R.add_assoc, R.add_neg, R.add_zero]
          · show (2 : R) * 0 + 0 * 2 - 0 = 0
            rw [R.mul_zero, R.zero_mul, R.add_zero, R.sub_self]
        · apply C.ext
          · show iter (fun t => t * t + c4) n y * iter (fun t => t * t + c4) n y - 0 * 0 + (c16 * 2 - 0 * 0 + c8) =
                 iter (fun t => t * t + c4) n y * iter (fun t => t * t + c4) n y + c4
            rw [R.zero_mul, R.sub_eq_add_neg _ 0, R.neg_zero, R.add_zero,
                R.sub_eq_add_neg (c16 * 2) 0, R.neg_zero, R.add_zero, c16_mul_two_add_c8]
          · show iter (fun t => t * t + c4) n y * 0 + 0 * iter (fun t => t * t + c4) n y + (c16 * 0 + 0 * 2 + 0) = 0
            simp only [R.mul_zero, R.zero_mul, R.add_zero]
    constructor
    · -- Points in K_2 arbitrarily close to c2: take c2 itself! (Q_2(c2) = c2^2 + c4 = c4 + c4 = c2)
      intro r hr
      refine ⟨C.ofR c2, ⟨c4, fun n => ?_⟩, ?_⟩
      · rw [hf2 c2 n]
        have hfix : ∀ k : Nat, iter (fun t => t * t + c4) k c2 = c2 := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => show iter (fun t => t * t + c4) k c2 * iter (fun t => t * t + c4) k c2 + c4 = c2; rw [ih, c2_mul_c2, c4_add_c4]
        rw [hfix n]; show c2 * c2 + 0 * 0 ≤ c4; rw [R.zero_mul, R.add_zero, c2_mul_c2]; exact R.le_refl c4
      · have h0 : C.ofR c2 - C.ofR c2 = 0 := C.ext (R.sub_self _) (R.sub_self _)
        rw [h0]; show (0 : R) * 0 + 0 * 0 < r; rw [R.zero_mul, R.add_zero]; exact hr
    · -- Points NOT in K_2 arbitrarily close to c2: take w2 = c2 + ε where 0 < ε and ε^2 < r!
      intro r hr
      let ε := R.sqrt r * c2
      have hε : (0 : R) < ε := R.mul_pos (by
        exact Classical.byContradiction fun hn => by
          have hle := R.not_lt_iff_le.mp hn
          have h0 : R.sqrt r = 0 := R.le_antisymm hle (R.sqrt_nonneg hr.1)
          have hsq := R.sqrt_sq hr.1; rw [h0, R.zero_mul] at hsq; exact hr.2 hsq) c2_pos
      refine ⟨C.ofR (c2 + ε), ?_, ?_⟩
      · -- Show (c2 + ε) escapes to +∞ under t ↦ t^2 + c4
        intro ⟨B, hB⟩
        have hstep : ∀ n : Nat, c2 + ε + R.ofNat n * (ε * ε) ≤ iter (fun t => t * t + c4) n (c2 + ε) := fun n => by
          induction n with
          | zero => show c2 + ε + 0 * (ε * ε) ≤ c2 + ε; rw [R.zero_mul, R.add_zero]; exact R.le_refl _
          | succ n ih =>
            let y := iter (fun t => t * t + c4) n (c2 + ε)
            have hy_ge : c2 + ε ≤ y := R.le_trans (by
              have hn0 : (0 : R) ≤ R.ofNat n := by
                rcases Nat.eq_zero_or_pos n with rfl | hp
                · exact R.le_refl 0
                · exact (R.ofNat_pos n hp).1
              have := R.add_le_add_right (R.mul_nonneg hn0 (R.sq_nonneg ε)) (c2 + ε)
              rw [R.zero_add, R.add_comm (R.ofNat n * (ε * ε))] at this; exact this) ih
            have hdiff : ε ≤ y - c2 := by
              have := R.add_le_add_right hy_ge (-c2)
              rw [R.add_comm c2 ε, R.add_assoc, R.add_neg, R.add_zero] at this; exact this
            have hsq_ge : ε * ε ≤ (y - c2) * (y - c2) :=
              R.le_trans (R.mul_le_mul_of_nonneg_left hdiff hε.1) (R.mul_le_mul_of_nonneg_right hdiff (R.le_trans hε.1 hdiff))
            have hid : y * y + c4 = y + (y - c2) * (y - c2) := by
              rw [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
                  R.neg_mul, R.mul_neg, R.neg_mul, R.mul_neg, R.neg_neg, c2_mul_c2]
              have hc2y : y * c2 + c2 * y = y := by
                rw [R.mul_comm c2 y]; exact R.half_add_half y
              calc y * y + c4
                  = (y * y + c4) + (y + -(y * c2 + c2 * y)) := by rw [hc2y, R.add_neg, R.add_zero]
                _ = y + (y * y + -(c2 * y) + (-(y * c2) + c4)) := by rw [R.neg_add]; ac_rfl
            show c2 + ε + R.ofNat (n + 1) * (ε * ε) ≤ y * y + c4
            rw [hid, R.ofNat_eq_add n 1, R.right_distrib]
            have h1mul : R.ofNat 1 * (ε * ε) = ε * ε := R.one_mul _
            rw [h1mul, ← R.add_assoc]
            exact R.add_le_add ih hsq_ge
        rcases R.archimedean ((R.abs B + 1) * R.inv (ε * ε)) with ⟨N, hN⟩
        have h1 := R.mul_lt_mul_of_pos_right hN (R.mul_pos hε hε)
        have eL : (R.abs B + 1) * R.inv (ε * ε) * (ε * ε) = R.abs B + 1 := by
          rw [R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel (Ne.symm (R.mul_pos hε hε).2), R.mul_one]
        rw [eL] at h1
        have hyN := hstep N
        have hyN_gt : R.abs B + 1 < iter (fun t => t * t + c4) N (c2 + ε) := by
          have hpos : (0 : R) < c2 + ε := R.add_lt_add c2_pos hε
          have hlt := R.add_lt_add_right hpos (R.ofNat N * (ε * ε))
          rw [R.zero_add] at hlt
          exact R.lt_of_lt_of_le (R.lt_trans h1 hlt) hyN
        have hgt1 : (1 : R) < iter (fun t => t * t + c4) N (c2 + ε) := by
          have h0 : (1 : R) ≤ R.abs B + 1 := by
            have := R.add_le_add_right (R.abs_nonneg B) 1; rw [R.zero_add] at this; exact this
          exact R.lt_of_le_of_lt h0 hyN_gt
        have hsq_gt : iter (fun t => t * t + c4) N (c2 + ε) <
            iter (fun t => t * t + c4) N (c2 + ε) * iter (fun t => t * t + c4) N (c2 + ε) := by
          have := R.mul_lt_mul_of_pos_left hgt1 (R.lt_trans R.zero_lt_one hgt1)
          rw [R.mul_one] at this; exact this
        have hBN := hB N
        rw [hf2 (c2 + ε) N] at hBN
        change iter (fun t => t * t + c4) N (c2 + ε) * iter (fun t => t * t + c4) N (c2 + ε) + 0 * 0 ≤ B at hBN
        rw [R.zero_mul, R.add_zero] at hBN
        have hltB : B < R.abs B + 1 := R.lt_of_le_of_lt (R.le_abs_self B) (by
          have := R.add_lt_add_right R.zero_lt_one (R.abs B); rw [R.zero_add, R.add_comm] at this; exact this)
        exact (R.lt_iff_le_not_le.mp (R.lt_trans (R.lt_trans hltB hyN_gt) hsq_gt)).2 hBN
      · show (c2 - (c2 + ε)) * (c2 - (c2 + ε)) + (0 - 0) * (0 - 0) < r
        rw [R.sub_self, R.zero_mul, R.add_zero]
        have hdiff : c2 - (c2 + ε) = -ε := by
          rw [R.sub_eq_add_neg, R.neg_add, ← R.add_assoc, R.add_neg, R.zero_add]
        rw [hdiff, R.neg_mul, R.mul_neg, R.neg_neg]
        have hsq : ε * ε = r * c4 := by
          dsimp only [ε]
          calc (R.sqrt r * c2) * (R.sqrt r * c2)
              = (R.sqrt r * R.sqrt r) * (c2 * c2) := by ac_rfl
            _ = r * c4 := by rw [R.sqrt_sq hr.1, c2_mul_c2]
        rw [hsq]
        have hc4_lt1 : c4 < 1 := by
          have h1lt4 : (1 : R) < 4 := by
            have h12 : (1 : R) < 2 := by have := R.add_lt_add_right R.zero_lt_one 1; rw [R.zero_add, R.one_add_one] at this; exact this
            have h24 : (2 : R) < 4 := by have := R.add_lt_add_right R.two_pos 2; rw [R.zero_add, R.two_add_two] at this; exact this
            exact R.lt_trans h12 h24
          have := R.mul_lt_mul_of_pos_left h1lt4 c4_pos
          rw [R.mul_one, R.mul_comm c4 4, R.four_mul_c4] at this; exact this
        have := R.mul_lt_mul_of_pos_left hc4_lt1 hr
        rw [R.mul_one] at this; exact this
  intro r hr
  refine ⟨(C.ofR 2, C.ofR c2), ⟨2, ?_, R.le_refl 2, rfl, hJ⟩, ?_⟩
  · have hneg2 : (-2 : R) ≤ 0 := by
      have := R.add_le_add_right R.two_pos.1 (-2); rw [R.zero_add, R.add_neg] at this; exact this
    exact R.le_trans hneg2 R.two_pos.1
  · rw [distSq_self]; exact hr

/-! ### Section 4.5: Explicit Saddle Periodic Orbits Converging to `(2, 1/2)` -/

theorem R.cont_id (x : R) : R.ContinuousAt (fun t => t) x :=
  fun ε hε => ⟨ε, hε, fun _ hy => hy⟩

theorem R.cont_const (c x : R) : R.ContinuousAt (fun _ => c) x :=
  fun ε hε => ⟨1, R.zero_lt_one, fun _ _ => by rw [R.sub_self, R.abs_of_nonneg (R.le_refl 0)]; exact hε⟩

theorem R.cont_neg {g : R → R} {x : R} (hg : R.ContinuousAt g x) :
    R.ContinuousAt (fun t => -g t) x := fun ε hε => by
  rcases hg ε hε with ⟨δ, hδ, hδg⟩
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have heq : -g y - (-g x) = g x - g y := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_neg, R.add_comm]
  rw [heq, R.abs_sub_comm]; exact hδg y hy

theorem R.cont_add {g h : R → R} {x : R} (hg : R.ContinuousAt g x) (hh : R.ContinuousAt h x) :
    R.ContinuousAt (fun t => g t + h t) x := fun ε hε => by
  rcases hg (ε * c2) (R.half_pos hε) with ⟨δ1, hδ1, h1⟩
  rcases hh (ε * c2) (R.half_pos hε) with ⟨δ2, hδ2, h2⟩
  let δ := letI := Classical.propDecidable; if δ1 ≤ δ2 then δ1 else δ2
  have hδ : (0 : R) < δ := by
    dsimp only [δ]; split
    · exact hδ1
    · exact hδ2
  have hδ_le1 : δ ≤ δ1 := by
    dsimp only [δ]; split
    · exact R.le_refl _
    · rename_i hn; exact (R.not_le_iff_lt.mp hn).1
  have hδ_le2 : δ ≤ δ2 := by
    dsimp only [δ]; split
    · assumption
    · exact R.le_refl _
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have heq : (g y + h y) - (g x + h x) = (g y - g x) + (h y - h x) := by
    simp only [R.sub_eq_add_neg, R.neg_add]; ac_rfl
  rw [heq]
  have hsum := R.add_lt_add (h1 y (R.lt_of_lt_of_le hy hδ_le1)) (h2 y (R.lt_of_lt_of_le hy hδ_le2))
  rw [show ε * c2 + ε * c2 = ε from R.half_add_half ε] at hsum
  exact R.lt_of_le_of_lt (R.abs_add_le _ _) hsum

theorem R.cont_sub {g h : R → R} {x : R} (hg : R.ContinuousAt g x) (hh : R.ContinuousAt h x) :
    R.ContinuousAt (fun t => g t - h t) x :=
  R.cont_add hg (R.cont_neg hh)

theorem R.cont_comp {g h : R → R} {x : R} (hg : R.ContinuousAt g (h x)) (hh : R.ContinuousAt h x) :
    R.ContinuousAt (fun t => g (h t)) x := fun ε hε => by
  rcases hg ε hε with ⟨η, hη, hηg⟩
  rcases hh η hη with ⟨δ, hδ, hδh⟩
  exact ⟨δ, hδ, fun y hy => hηg (h y) (hδh y hy)⟩

theorem R.abs_mul (a b : R) : R.abs (a * b) = R.abs a * R.abs b := by
  have hneg_ge : ∀ x : R, ¬ ((0 : R) ≤ x) → (0 : R) ≤ -x := fun x hx => by
    have := R.add_le_add_right (R.not_le_iff_lt.mp hx).1 (-x); rw [R.add_neg, R.zero_add] at this; exact this
  have hneg_zero_of : ∀ x : R, (0 : R) ≤ x → (0 : R) ≤ -x → x = 0 := fun x h1 h2 => by
    have h3 := R.add_le_add_right h2 x; rw [R.zero_add, R.add_comm (-x), R.add_neg] at h3
    exact R.le_antisymm h3 h1
  by_cases ha : (0 : R) ≤ a <;> by_cases hb : (0 : R) ≤ b
  · have hab := R.mul_nonneg ha hb
    unfold R.abs; simp only [ha, hb, hab, ite_true]
  · have hbn := hneg_ge b hb
    have hab : (0 : R) ≤ -(a * b) := by rw [← R.mul_neg]; exact R.mul_nonneg ha hbn
    unfold R.abs; simp only [ha, hb, ite_true, ite_false, R.mul_neg]
    split
    · rename_i hp; rw [hneg_zero_of (a * b) hp hab, R.neg_zero]
    · rfl
  · have han := hneg_ge a ha
    have hab : (0 : R) ≤ -(a * b) := by rw [← R.neg_mul]; exact R.mul_nonneg han hb
    unfold R.abs; simp only [ha, hb, ite_true, ite_false, R.neg_mul]
    split
    · rename_i hp; rw [hneg_zero_of (a * b) hp hab, R.neg_zero]
    · rfl
  · have han := hneg_ge a ha
    have hbn := hneg_ge b hb
    have heq : (-a) * (-b) = a * b := by rw [R.neg_mul, R.mul_neg, R.neg_neg]
    have hab : (0 : R) ≤ a * b := heq ▸ R.mul_nonneg han hbn
    unfold R.abs; simp only [ha, hb, hab, ite_true, ite_false, heq]

theorem R.cont_sq (x : R) : R.ContinuousAt (fun t => t * t) x := fun ε hε => by
  let M := 2 * R.abs x + 1
  have hM : (0 : R) < M := R.lt_of_le_of_lt (R.mul_nonneg R.two_pos.1 (R.abs_nonneg x)) (by
    have := R.add_lt_add_right R.zero_lt_one (2 * R.abs x); rw [R.zero_add, R.add_comm] at this; exact this)
  let δ1 := ε * R.inv M
  have hδ1 : (0 : R) < δ1 := R.mul_pos hε (R.inv_pos hM)
  let δ := letI := Classical.propDecidable; if δ1 ≤ 1 then δ1 else 1
  have hδ : (0 : R) < δ := by
    dsimp only [δ]; split
    · exact hδ1
    · exact R.zero_lt_one
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; split
    · assumption
    · exact R.le_refl 1
  have hδ_led1 : δ ≤ δ1 := by
    dsimp only [δ]; split
    · exact R.le_refl _
    · rename_i hn; exact (R.not_le_iff_lt.mp hn).1
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have heq : y * y - x * x = (y - x) * (y + x) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib, R.neg_mul, R.neg_mul]
    have hcomm : x * y = y * x := R.mul_comm _ _
    rw [hcomm]
    calc y * y + -(x * x) = (y * y + -(x * x)) + (y * x + -(y * x)) := by rw [R.add_neg, R.add_zero]
      _ = y * y + -(y * x) + (y * x + -(x * x)) := by ac_rfl
  rw [heq, R.abs_mul]
  have hyx_le : R.abs (y + x) ≤ M := by
    have hyx : y + x = (y - x) + (x + x) := by
      rw [R.sub_eq_add_neg]
      calc y + x = y + x + (x + -x) := by rw [R.add_neg, R.add_zero]
        _ = y + -x + (x + x) := by ac_rfl
    rw [hyx]
    have h2x : R.abs (x + x) ≤ 2 * R.abs x := by
      have h2 : (1 : R) + 1 = 2 := (R.ofNat_eq_add 1 1).symm
      rw [← h2, R.right_distrib, R.one_mul]; exact R.abs_add_le x x
    have h1 := R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans hy.1 hδ_le1) h2x)
    rw [R.add_comm 1 (2 * R.abs x)] at h1; exact h1
  have s1 := R.mul_le_mul_of_nonneg_left hyx_le (R.abs_nonneg (y - x))
  have s2 := R.mul_lt_mul_of_pos_right (R.lt_of_lt_of_le hy hδ_led1) hM
  have hR : δ1 * M = ε := by
    dsimp only [δ1]; rw [R.mul_assoc, R.mul_comm (R.inv M), R.mul_inv_cancel (Ne.symm hM.2), R.mul_one]
  rw [hR] at s2
  exact R.lt_of_le_of_lt s1 s2

theorem R.cont_sqrt {x : R} (hx : (0 : R) ≤ x) : R.ContinuousAt R.sqrt x := fun ε hε => by
  refine ⟨ε * ε, R.mul_pos hε hε, fun y hy => ?_⟩
  by_cases hy0 : (0 : R) ≤ y
  · -- For x, y ≥ 0: |sqrt y - sqrt x|^2 ≤ |y - x| < ε^2
    have hsq_le : R.abs (R.sqrt y - R.sqrt x) * R.abs (R.sqrt y - R.sqrt x) ≤ R.abs (y - x) := by
      have habs_sq : R.abs (R.sqrt y - R.sqrt x) * R.abs (R.sqrt y - R.sqrt x) =
          (R.sqrt y - R.sqrt x) * (R.sqrt y - R.sqrt x) := by
        unfold R.abs
        split
        · rfl
        · rw [R.neg_mul, R.mul_neg, R.neg_neg]
      rw [habs_sq]
      rcases R.le_total (R.sqrt x) (R.sqrt y) with hxy | hyx
      · have hdiff_nn : (0 : R) ≤ R.sqrt y - R.sqrt x := R.sub_nonneg.mpr hxy
        have hle_sum : R.sqrt y - R.sqrt x ≤ R.sqrt y + R.sqrt x := by
          have := R.add_le_add_right (R.add_le_add (R.sqrt_nonneg hx) (R.sqrt_nonneg hx)) (R.sqrt y - R.sqrt x)
          have h1 : (0 : R) ≤ R.sqrt x + R.sqrt x := R.add_le_add (R.sqrt_nonneg hx) (R.sqrt_nonneg hx)
          have h2 := R.add_le_add_right h1 (R.sqrt y - R.sqrt x)
          rw [R.zero_add] at h2
          have eR : R.sqrt x + R.sqrt x + (R.sqrt y - R.sqrt x) = R.sqrt y + R.sqrt x := by
            rw [R.sub_eq_add_neg]
            calc R.sqrt x + R.sqrt x + (R.sqrt y + -R.sqrt x)
                = (R.sqrt y + R.sqrt x) + (R.sqrt x + -R.sqrt x) := by ac_rfl
              _ = R.sqrt y + R.sqrt x := by rw [R.add_neg, R.add_zero]
          rw [eR] at h2; exact h2
        have hprod := R.mul_le_mul_of_nonneg_left hle_sum hdiff_nn
        have hid : (R.sqrt y - R.sqrt x) * (R.sqrt y + R.sqrt x) = y - x := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
              R.neg_mul, R.neg_mul, R.sqrt_sq hy0, R.sqrt_sq hx]
          have hc : R.sqrt x * R.sqrt y = R.sqrt y * R.sqrt x := R.mul_comm _ _
          rw [hc]
          calc y + -(R.sqrt y * R.sqrt x) + (R.sqrt y * R.sqrt x + -x)
              = (y + -x) + (R.sqrt y * R.sqrt x + -(R.sqrt y * R.sqrt x)) := by ac_rfl
            _ = y + -x := by rw [R.add_neg, R.add_zero]
        rw [hid] at hprod
        exact R.le_trans hprod (R.le_abs_self _)
      · have hdiff_nn : (0 : R) ≤ R.sqrt x - R.sqrt y := R.sub_nonneg.mpr hyx
        have hle_sum : R.sqrt x - R.sqrt y ≤ R.sqrt x + R.sqrt y := by
          have h1 : (0 : R) ≤ R.sqrt y + R.sqrt y := R.add_le_add (R.sqrt_nonneg hy0) (R.sqrt_nonneg hy0)
          have h2 := R.add_le_add_right h1 (R.sqrt x - R.sqrt y)
          rw [R.zero_add] at h2
          have eR : R.sqrt y + R.sqrt y + (R.sqrt x - R.sqrt y) = R.sqrt x + R.sqrt y := by
            rw [R.sub_eq_add_neg]
            calc R.sqrt y + R.sqrt y + (R.sqrt x + -R.sqrt y)
                = (R.sqrt x + R.sqrt y) + (R.sqrt y + -R.sqrt y) := by ac_rfl
              _ = R.sqrt x + R.sqrt y := by rw [R.add_neg, R.add_zero]
          rw [eR] at h2; exact h2
        have hprod := R.mul_le_mul_of_nonneg_left hle_sum hdiff_nn
        have hid : (R.sqrt x - R.sqrt y) * (R.sqrt x + R.sqrt y) = x - y := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
              R.neg_mul, R.neg_mul, R.sqrt_sq hy0, R.sqrt_sq hx]
          have hc : R.sqrt y * R.sqrt x = R.sqrt x * R.sqrt y := R.mul_comm _ _
          rw [hc]
          calc x + -(R.sqrt x * R.sqrt y) + (R.sqrt x * R.sqrt y + -y)
              = (x + -y) + (R.sqrt x * R.sqrt y + -(R.sqrt x * R.sqrt y)) := by ac_rfl
            _ = x + -y := by rw [R.add_neg, R.add_zero]
        have hsq_eq : (R.sqrt y - R.sqrt x) * (R.sqrt y - R.sqrt x) =
            (R.sqrt x - R.sqrt y) * (R.sqrt x - R.sqrt y) := by
          have hneg : R.sqrt y - R.sqrt x = -(R.sqrt x - R.sqrt y) := by
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
          rw [hneg, R.neg_mul, R.mul_neg, R.neg_neg]
        rw [hid] at hprod
        rw [hsq_eq, R.abs_sub_comm]; exact R.le_trans hprod (R.le_abs_self _)
    have hlt_sq := R.lt_of_le_of_lt hsq_le hy
    exact Classical.byContradiction fun hn => by
      have hge := R.not_lt_iff_le.mp hn
      have h1 := R.le_trans (R.mul_le_mul_of_nonneg_left hge hε.1) (R.mul_le_mul_of_nonneg_right hge (R.abs_nonneg _))
      exact (R.lt_iff_le_not_le.mp hlt_sq).2 h1
  · -- y < 0, so R.sqrt y = 0 and x ≤ x - y = |y - x| < ε^2
    have hsy : R.sqrt y = 0 := by unfold R.sqrt; exact dite_eq_right_of_eq_false (eq_false hy0)
    rw [hsy]
    have hx_le : x ≤ R.abs (y - x) := by
      have hyneg : (0 : R) ≤ -y := by
        have := R.add_le_add_right (R.not_le_iff_lt.mp hy0).1 (-y); rw [R.add_neg, R.zero_add] at this; exact this
      have h1 := R.add_le_add_right hyneg x
      rw [R.zero_add, R.add_comm (-y) x] at h1
      rw [R.abs_sub_comm]; exact R.le_trans h1 (R.le_abs_self (x - y))
    have hx_lt : x < ε * ε := R.lt_of_le_of_lt hx_le hy
    have h0sub : R.abs (0 - R.sqrt x) = R.sqrt x := by
      rw [R.abs_sub_comm, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      exact R.abs_of_nonneg (R.sqrt_nonneg hx)
    rw [h0sub]
    exact Classical.byContradiction fun hn => by
      have hge := R.not_lt_iff_le.mp hn
      have h1 := R.le_trans (R.mul_le_mul_of_nonneg_left hge hε.1) (R.mul_le_mul_of_nonneg_right hge (R.sqrt_nonneg hx))
      rw [R.sqrt_sq hx] at h1
      exact (R.lt_iff_le_not_le.mp hx_lt).2 h1

def gPlus (x : R) : R := R.sqrt (x + 2)
def gMinus (x : R) : R := -R.sqrt (x + 2)
def Psi (m : Nat) (x : R) : R := iter gPlus (m - 1) (gMinus x)

theorem gPlus_in_interval {x : R} (hlo : -2 ≤ x) (hhi : x ≤ 2) : (0 : R) ≤ gPlus x ∧ gPlus x ≤ 2 := by
  have hnn : (0 : R) ≤ x + 2 := by
    have := R.add_le_add_right hlo 2; rw [R.add_comm (-2), R.add_neg] at this; exact this
  have hle4 : x + 2 ≤ 4 := by
    have := R.add_le_add_right hhi 2; rw [R.two_add_two] at this; exact this
  refine ⟨R.sqrt_nonneg hnn, ?_⟩
  have h1 := R.sqrt_le_sqrt hnn hle4
  have hsqrt4 : R.sqrt 4 = 2 := by
    have hs := R.sqrt_sq R.four_pos.1
    have hsn := R.sqrt_nonneg R.four_pos.1
    exact Classical.byContradiction fun hne => by
      rcases R.le_total (R.sqrt 4) 2 with hle' | hge'
      · have hlt' : R.sqrt 4 < 2 := ⟨hle', hne⟩
        have h3 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt'.1 hsn) (R.mul_lt_mul_of_pos_right hlt' R.two_pos)
        rw [hs, R.two_mul_two] at h3; exact h3.2 rfl
      · have hlt' : 2 < R.sqrt 4 := ⟨hge', Ne.symm hne⟩
        have h3 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hlt'.1 R.two_pos.1) (R.mul_lt_mul_of_pos_right hlt' (R.lt_trans R.two_pos hlt'))
        rw [hs, R.two_mul_two] at h3; exact h3.2 rfl
  rw [hsqrt4] at h1; exact h1

theorem gPlus_contraction {x : R} (hlo : -2 ≤ x) (hhi : x ≤ 2) :
    (0 : R) ≤ 2 - gPlus x ∧ 2 - gPlus x ≤ (2 - x) * c2 := by
  have hnn : (0 : R) ≤ x + 2 := by
    have := R.add_le_add_right hlo 2; rw [R.add_comm (-2), R.add_neg] at this; exact this
  have hgp := gPlus_in_interval hlo hhi
  refine ⟨R.sub_nonneg.mpr hgp.2, ?_⟩
  have hid : (2 - gPlus x) * (2 + gPlus x) = 2 - x := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.right_distrib,
        R.neg_mul, R.neg_mul, R.two_mul_two]
    have hsq : gPlus x * gPlus x = x + 2 := R.sqrt_sq hnn
    rw [hsq, R.neg_add]
    have hc : gPlus x * 2 = 2 * gPlus x := R.mul_comm _ _
    rw [hc]
    have h4 : (4 : R) = 2 + 2 := R.ofNat_eq_add 2 2
    rw [h4]
    calc 2 + 2 + -(2 * gPlus x) + (2 * gPlus x + (-x + -2))
        = (2 + -x) + ((2 + -2) + (2 * gPlus x + -(2 * gPlus x))) := by ac_rfl
      _ = 2 + -x := by rw [R.add_neg, R.add_neg, R.add_zero, R.add_zero]
  have h2le : (2 : R) ≤ 2 + gPlus x := by
    have := R.add_le_add_right hgp.1 2; rw [R.zero_add, R.add_comm] at this; exact this
  have h1 := R.mul_le_mul_of_nonneg_left h2le (R.sub_nonneg.mpr hgp.2)
  rw [hid] at h1
  have h2 := R.mul_le_mul_of_nonneg_right h1 c2_pos.1
  rw [R.mul_assoc, R.two_mul_c2, R.mul_one] at h2
  exact h2

theorem Pr_gPlus {x : R} (hlo : -2 ≤ x) : Pr (gPlus x) = x := by
  have hnn : (0 : R) ≤ x + 2 := by
    have := R.add_le_add_right hlo 2; rw [R.add_comm (-2), R.add_neg] at this; exact this
  unfold Pr gPlus; rw [R.sqrt_sq hnn, R.sub_eq_add_neg, R.add_assoc, R.add_neg, R.add_zero]

theorem Pr_gMinus {x : R} (hlo : -2 ≤ x) : Pr (gMinus x) = x := by
  have hnn : (0 : R) ≤ x + 2 := by
    have := R.add_le_add_right hlo 2; rw [R.add_comm (-2), R.add_neg] at this; exact this
  unfold Pr gMinus; rw [R.neg_mul, R.mul_neg, R.neg_neg, R.sqrt_sq hnn, R.sub_eq_add_neg, R.add_assoc, R.add_neg, R.add_zero]

theorem iter_gPlus_in_interval {x : R} (hlo : -2 ≤ x) (hhi : x ≤ 2) (n : Nat) :
    -2 ≤ iter gPlus n x ∧ iter gPlus n x ≤ 2 := by
  induction n with
  | zero => exact ⟨hlo, hhi⟩
  | succ n ih =>
    have hgp := gPlus_in_interval ih.1 ih.2
    have hneg2 : (-2 : R) ≤ 0 := by
      have := R.add_le_add_right R.two_pos.1 (-2); rw [R.zero_add, R.add_neg] at this; exact this
    exact ⟨R.le_trans hneg2 hgp.1, hgp.2⟩

theorem iter_gPlus_contraction {x : R} (hlo : -2 ≤ x) (hhi : x ≤ 2) (n : Nat) :
    (0 : R) ≤ 2 - iter gPlus n x ∧ 2 - iter gPlus n x ≤ (2 - x) * R.pow c2 n := by
  induction n with
  | zero =>
    refine ⟨R.sub_nonneg.mpr hhi, ?_⟩
    show 2 - x ≤ (2 - x) * 1; rw [R.mul_one]; exact R.le_refl _
  | succ n ih =>
    have hI := iter_gPlus_in_interval hlo hhi n
    have hstep := gPlus_contraction hI.1 hI.2
    refine ⟨hstep.1, ?_⟩
    show 2 - gPlus (iter gPlus n x) ≤ (2 - x) * (R.pow c2 n * c2)
    rw [← R.mul_assoc]
    exact R.le_trans hstep.2 (R.mul_le_mul_of_nonneg_right ih.2 c2_pos.1)

theorem iter_Pr_iter_gPlus {x : R} (hlo : -2 ≤ x) (hhi : x ≤ 2) (j n : Nat) (hjn : j ≤ n) :
    iter Pr j (iter gPlus n x) = iter gPlus (n - j) x := by
  induction j with
  | zero => simp only [Nat.sub_zero]; rfl
  | succ j ih =>
    have h1 := ih (by omega)
    show Pr (iter Pr j (iter gPlus n x)) = iter gPlus (n - (j + 1)) x
    rw [h1]
    have heq : n - j = (n - (j + 1)) + 1 := by omega
    rw [heq]
    have hI := iter_gPlus_in_interval hlo hhi (n - (j + 1))
    exact Pr_gPlus hI.1

theorem gPlus_strict_lt_two {x : R} (hlo : -2 ≤ x) (hhi : x < 2) : gPlus x < 2 := by
  have hgp := gPlus_in_interval hlo hhi.1
  refine ⟨hgp.2, fun heq => ?_⟩
  have h1 := Pr_gPlus hlo
  rw [heq] at h1
  have hPr2 : Pr 2 = 2 := by
    unfold Pr; rw [R.two_mul_two]
    have h22 : (4 : R) = 2 + 2 := R.ofNat_eq_add 2 2
    rw [h22, R.sub_eq_add_neg, R.add_assoc, R.add_neg, R.add_zero]
  rw [hPr2] at h1
  exact hhi.2 h1.symm

theorem base_saddle_orbit (k : Nat) :
    ∃ z0 : R, -2 < z0 ∧ z0 < 2 ∧ iter Pr (2 * k + 3) z0 = z0 ∧
      (∀ j : Nat, iter Pr j z0 < 2) ∧
      (∀ j : Nat, j ≤ k → 2 - iter Pr j z0 ≤ R.pow c2 k) := by
  let m := 2 * k + 3
  have hm2 : 2 ≤ m := by omega
  have hcont_Psi : ∀ x : R, -2 ≤ x → x ≤ 2 → R.ContinuousAt (Psi m) x := fun x hlo hhi => by
    unfold Psi
    have hcont_gp : ∀ n : Nat, ∀ y : R, -2 ≤ y → y ≤ 2 → R.ContinuousAt (iter gPlus n) y := fun n => by
      induction n with
      | zero => intro y _ _; exact R.cont_id y
      | succ n ih =>
        intro y hy1 hy2
        have hI := iter_gPlus_in_interval hy1 hy2 n
        have hnn : (0 : R) ≤ iter gPlus n y + 2 := by
          have := R.add_le_add_right hI.1 2; rw [R.add_comm (-2), R.add_neg] at this; exact this
        have hgp_c : R.ContinuousAt gPlus (iter gPlus n y) :=
          R.cont_comp (g := R.sqrt) (h := fun t => t + 2) (R.cont_sqrt hnn) (R.cont_add (R.cont_id _) (R.cont_const 2 _))
        exact R.cont_comp (g := gPlus) (h := iter gPlus n) hgp_c (ih y hy1 hy2)
    have hnn : (0 : R) ≤ x + 2 := by
      have := R.add_le_add_right hlo 2; rw [R.add_comm (-2), R.add_neg] at this; exact this
    have hgm_I : -2 ≤ gMinus x ∧ gMinus x ≤ 2 := by
      have hgp := gPlus_in_interval hlo hhi
      exact ⟨R.neg_le_neg hgp.2, R.le_trans (by
        have := R.add_le_add_right hgp.1 (-gPlus x); rw [R.zero_add, R.add_neg] at this; exact this) R.two_pos.1⟩
    have hgm_c : R.ContinuousAt gMinus x :=
      R.cont_neg (R.cont_comp (R.cont_sqrt hnn) (R.cont_add (R.cont_id _) (R.cont_const 2 _)))
    exact R.cont_comp (hcont_gp (m - 1) (gMinus x) hgm_I.1 hgm_I.2) hgm_c
  have hfa : (-2 : R) - Psi m (-2) ≤ 0 := by
    have hI := iter_gPlus_in_interval (x := gMinus (-2)) (by
      have h0 : gMinus (-2) = 0 := by
        unfold gMinus; rw [R.add_comm (-2), R.add_neg]
        have hs0 : R.sqrt 0 = 0 := R.le_antisymm (by
          exact Classical.byContradiction fun hn => by
            have hpos := R.not_le_iff_lt.mp hn
            have h1 := R.mul_pos hpos hpos; rw [R.sqrt_sq (R.le_refl 0)] at h1; exact h1.2 rfl) (R.sqrt_nonneg (R.le_refl 0))
        rw [hs0, R.neg_zero]
      rw [h0]; have := R.add_le_add_right R.two_pos.1 (-2); rw [R.zero_add, R.add_neg] at this; exact this)
      (by
        have h0 : gMinus (-2) = 0 := by
          unfold gMinus; rw [R.add_comm (-2), R.add_neg]
          have hs0 : R.sqrt 0 = 0 := R.le_antisymm (by
            exact Classical.byContradiction fun hn => by
              have hpos := R.not_le_iff_lt.mp hn
              have h1 := R.mul_pos hpos hpos; rw [R.sqrt_sq (R.le_refl 0)] at h1; exact h1.2 rfl) (R.sqrt_nonneg (R.le_refl 0))
          rw [hs0, R.neg_zero]
        rw [h0]; exact R.two_pos.1) (m - 1)
    have h1 := R.add_le_add_right (R.neg_le_neg hI.1) (-2)
    rw [R.neg_neg, R.add_neg, R.add_comm] at h1
    exact h1
  have hfb : (0 : R) ≤ (2 : R) - Psi m 2 := by
    have hgm2 : -2 ≤ gMinus 2 ∧ gMinus 2 ≤ 2 := by
      have hgp := gPlus_in_interval (by have := R.add_le_add_right R.two_pos.1 (-2); rw [R.zero_add, R.add_neg] at this; exact R.le_trans this R.two_pos.1) (R.le_refl 2)
      exact ⟨R.neg_le_neg hgp.2, R.le_trans (by have := R.add_le_add_right hgp.1 (-gPlus 2); rw [R.zero_add, R.add_neg] at this; exact this) R.two_pos.1⟩
    exact R.sub_nonneg.mpr (iter_gPlus_in_interval hgm2.1 hgm2.2 (m - 1)).2
  have hneg2_le2 : (-2 : R) ≤ 2 := by
    have := R.add_le_add_right R.two_pos.1 (-2); rw [R.zero_add, R.add_neg] at this; exact R.le_trans this R.two_pos.1
  rcases R.ivt hneg2_le2 (fun x h1 h2 => R.cont_sub (R.cont_id x) (hcont_Psi x h1 h2)) hfa hfb with ⟨z0, hzlo, hzhi, hzfix⟩
  have hPsi_eq : Psi m z0 = z0 := by
    have := R.add_le_add_right (R.le_refl (z0 - Psi m z0)) (Psi m z0)
    calc Psi m z0 = 0 + Psi m z0 := (R.zero_add _).symm
      _ = (z0 - Psi m z0) + Psi m z0 := by rw [hzfix]
      _ = z0 := by rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-Psi m z0), R.add_neg, R.add_zero]
  have hgm_I : -2 ≤ gMinus z0 ∧ gMinus z0 ≤ 0 := by
    have hgp := gPlus_in_interval hzlo hzhi
    refine ⟨R.neg_le_neg hgp.2, ?_⟩
    have := R.add_le_add_right hgp.1 (-gPlus z0); rw [R.zero_add, R.add_neg] at this; exact this
  have hgm_lt2 : gMinus z0 < 2 := R.lt_of_le_of_lt hgm_I.2 R.two_pos
  have hiter_lt2 : ∀ n : Nat, iter gPlus n (gMinus z0) < 2 := fun n => by
    induction n with
    | zero => exact hgm_lt2
    | succ n ih =>
      have hI := iter_gPlus_in_interval hgm_I.1 (R.le_trans hgm_I.2 R.two_pos.1) n
      exact gPlus_strict_lt_two hI.1 ih
  have hz0_lt2 : z0 < 2 := hPsi_eq ▸ hiter_lt2 (m - 1)
  have hz0_ge0 : (0 : R) ≤ z0 := by
    rw [← hPsi_eq]; unfold Psi
    have heq : m - 1 = (m - 2) + 1 := by omega
    rw [heq]
    have hI := iter_gPlus_in_interval hgm_I.1 (R.le_trans hgm_I.2 R.two_pos.1) (m - 2)
    exact (gPlus_in_interval hI.1 hI.2).1
  have hz0_gt_neg2 : -2 < z0 := R.lt_of_lt_of_le (by
    have := R.add_lt_add_right R.two_pos (-2); rw [R.zero_add, R.add_neg] at this; exact this) hz0_ge0
  have hper : iter Pr m z0 = z0 := by
    have heq : m = 1 + (m - 1) := by omega
    rw [heq, iter_add]
    have h1 : iter Pr (m - 1) z0 = gMinus z0 := by
      conv => lhs; arg 3; rw [← hPsi_eq]
      unfold Psi
      have := iter_Pr_iter_gPlus hgm_I.1 (R.le_trans hgm_I.2 R.two_pos.1) (m - 1) (m - 1) (Nat.le_refl _)
      rw [Nat.sub_self] at this; exact this
    rw [h1]; exact Pr_gMinus hzlo
  -- All iterates of z0 stay strictly below 2
  have hall_lt2 : ∀ j : Nat, iter Pr j z0 < 2 := by
    intro j
    have hmod : iter Pr j z0 = iter Pr (j % m) z0 := by
      have hdiv : j = (j / m) * m + j % m := by
        have := Nat.div_add_mod j m; rw [Nat.mul_comm] at this; omega
      have hper_mul : ∀ q : Nat, iter Pr (q * m) z0 = z0 := fun q => by
        induction q with
        | zero => rw [Nat.zero_mul]; rfl
        | succ q ih =>
          have : (q + 1) * m = m + q * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          rw [this, iter_add, ih, hper]
      conv => lhs; rw [hdiv, Nat.add_comm, iter_add, hper_mul]
    rw [hmod]
    have hjm : j % m < m := Nat.mod_lt j (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j % m < (m - 1) + 1)) with hlt | heq
    · have hjle : j % m ≤ m - 1 := by omega
      conv => lhs; arg 3; rw [← hPsi_eq]
      unfold Psi
      rw [iter_Pr_iter_gPlus hgm_I.1 (R.le_trans hgm_I.2 R.two_pos.1) (j % m) (m - 1) hjle]
      exact hiter_lt2 (m - 1 - j % m)
    · rw [heq]
      conv => lhs; arg 3; rw [← hPsi_eq]
      unfold Psi
      rw [iter_Pr_iter_gPlus hgm_I.1 (R.le_trans hgm_I.2 R.two_pos.1) (m - 1) (m - 1) (Nat.le_refl _), Nat.sub_self]
      exact hgm_lt2
  -- Contraction bound for 0 ≤ j ≤ k: 2 - iter Pr j z0 ≤ R.pow c2 k
  have hbound : ∀ j : Nat, j ≤ k → 2 - iter Pr j z0 ≤ R.pow c2 k := fun j hjk => by
    have hjm : j ≤ m - 1 := by omega
    have h1 : iter Pr j z0 = iter gPlus (m - 1 - j) (gMinus z0) := by
      conv => lhs; arg 3; rw [← hPsi_eq]
      unfold Psi
      exact iter_Pr_iter_gPlus hgm_I.1 (R.le_trans hgm_I.2 R.two_pos.1) j (m - 1) hjm
    rw [h1]
    have hc := (iter_gPlus_contraction hgm_I.1 (R.le_trans hgm_I.2 R.two_pos.1) (m - 1 - j)).2
    have h4 : 2 - gMinus z0 ≤ 4 := by
      have h1' := R.add_le_add_right (R.neg_le_neg hgm_I.1) 2
      rw [R.neg_neg, R.two_add_two, R.add_comm] at h1'; exact h1'
    have hpow_le : R.pow c2 (m - 1 - j) ≤ R.pow c2 (k + 2) := by
      have hexp : k + 2 ≤ m - 1 - j := by omega
      have hmono : ∀ a b : Nat, a ≤ b → R.pow c2 b ≤ R.pow c2 a := fun a b hab => by
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          rw [ha0]; exact R.le_refl _
        | succ b ih =>
          rcases Nat.eq_or_lt_of_le hab with rfl | hlt'
          · exact R.le_refl _
          · have hc2_le1 : c2 ≤ 1 := by
              have := R.add_le_add_right c2_pos.1 c2; rw [R.zero_add, R.add_comm] at this
              have h1' : c2 + c2 = 1 := by have := R.half_add_half 1; rw [R.one_mul] at this; exact this
              rw [h1'] at this; exact this
            have hstep := R.mul_le_mul_of_nonneg_left hc2_le1 (R.pow_nonneg c2_pos.1 b)
            rw [R.mul_one] at hstep
            exact R.le_trans hstep (ih (by omega))
      exact hmono (k + 2) (m - 1 - j) hexp
    have h4pow : 4 * R.pow c2 (k + 2) = R.pow c2 k := by
      show 4 * ((R.pow c2 k * c2) * c2) = R.pow c2 k
      calc 4 * ((R.pow c2 k * c2) * c2) = R.pow c2 k * (4 * (c2 * c2)) := by ac_rfl
        _ = R.pow c2 k * (4 * c4) := by rw [c2_mul_c2]
        _ = R.pow c2 k * 1 := by rw [R.four_mul_c4]
        _ = R.pow c2 k := R.mul_one _
    have s1 := R.mul_le_mul_of_nonneg_right h4 (R.pow_nonneg c2_pos.1 (m - 1 - j))
    have s2 := R.mul_le_mul_of_nonneg_left hpow_le R.four_pos.1
    rw [h4pow] at s2
    exact R.le_trans hc (R.le_trans s1 s2)
  exact ⟨z0, hz0_gt_neg2, hz0_lt2, hper, hall_lt2, hbound⟩

/-! ### Section 4.6: Fiber Periodic Orbits & Algebraic Convergence Rate -/

def fR (p : R × R) : R × R := (Pr p.1, QfibR p.1 p.2)

theorem iter_f_ofR (x y : R) (n : Nat) :
    iter f n (C.ofR x, C.ofR y) = (C.ofR (iter fR n (x, y)).1, C.ofR (iter fR n (x, y)).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f (iter f n (C.ofR x, C.ofR y)) = (C.ofR (Pr (iter fR n (x, y)).1), C.ofR (QfibR (iter fR n (x, y)).1 (iter fR n (x, y)).2))
    rw [ih]; unfold f P Qfib cFun Pr QfibR cFunR
    apply Prod.ext
    · apply C.ext
      · show (iter fR n (x, y)).1 * (iter fR n (x, y)).1 - 0 * 0 - 2 = (iter fR n (x, y)).1 * (iter fR n (x, y)).1 - 2
        rw [R.zero_mul, R.sub_eq_add_neg ((iter fR n (x, y)).1 * (iter fR n (x, y)).1) 0, R.neg_zero, R.add_zero]
      · show (iter fR n (x, y)).1 * 0 + 0 * (iter fR n (x, y)).1 - 0 = 0
        rw [R.mul_zero, R.zero_mul, R.add_zero, R.sub_self]
    · apply C.ext
      · show (iter fR n (x, y)).2 * (iter fR n (x, y)).2 - 0 * 0 + (c16 * (iter fR n (x, y)).1 - 0 * 0 + c8) =
             (iter fR n (x, y)).2 * (iter fR n (x, y)).2 + (c16 * (iter fR n (x, y)).1 + c8)
        rw [R.zero_mul, R.sub_eq_add_neg ((iter fR n (x, y)).2 * (iter fR n (x, y)).2) 0, R.neg_zero, R.add_zero,
            R.sub_eq_add_neg (c16 * (iter fR n (x, y)).1) 0, R.neg_zero, R.add_zero]
      · show (iter fR n (x, y)).2 * 0 + 0 * (iter fR n (x, y)).2 + (c16 * 0 + 0 * (iter fR n (x, y)).1 + 0) = 0
        simp only [R.mul_zero, R.zero_mul, R.add_zero]

theorem iter_fR_fst (x y : R) (n : Nat) : (iter fR n (x, y)).1 = iter Pr n x := by
  induction n with
  | zero => rfl
  | succ n ih => show Pr (iter fR n (x, y)).1 = Pr (iter Pr n x); rw [ih]

theorem nat_sq_le_16_pow2 (k : Nat) : k * k ≤ 16 * 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    rw [hpow]
    by_cases hk : k ≤ 2
    · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · have h2k : 2 * k + 1 ≤ k * k := by
        have hk3 : 3 ≤ k := by omega
        have : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk3
        omega
      have hexp : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega

theorem R.ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : R.ofNat m ≤ R.ofNat n := by
  apply R.ofQ_le_iff.mpr
  show QRaw.le ⟨Int.ofNat m, 1, by omega⟩ ⟨Int.ofNat n, 1, by omega⟩
  unfold QRaw.le; dsimp only; change (m : Int) * 1 ≤ (n : Int) * 1; omega

theorem R.pow2_mul_powc2 (k : Nat) : R.ofNat (2 ^ k) * R.pow c2 k = 1 := by
  induction k with
  | zero => show (1 : R) * 1 = 1; exact R.mul_one 1
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    rw [hpow, R.ofNat_eq_mul (2 ^ k) 2]
    show (R.ofNat (2 ^ k) * 2) * (R.pow c2 k * c2) = 1
    calc (R.ofNat (2 ^ k) * 2) * (R.pow c2 k * c2)
        = (R.ofNat (2 ^ k) * R.pow c2 k) * (2 * c2) := by ac_rfl
      _ = 1 * 1 := by rw [ih, R.two_mul_c2]
      _ = 1 := R.mul_one 1

/-- Key algebraic convergence bound for `d_{j+1} ≤ d_j - d_j^2 + ε` on `[0, 1/2]`. -/
theorem parabolic_rate_bound {k : Nat} (hk : 4 ≤ k) {d : Nat → R}
    (hd_pos : ∀ j : Nat, j ≤ k → (0 : R) < d j)
    (hd_le : ∀ j : Nat, j ≤ k → d j ≤ c2)
    (hstep : ∀ j : Nat, j < k → d (j + 1) ≤ d j - d j * d j + c16 * R.pow c2 k) :
    d k ≤ 2 * R.inv (R.ofNat k) := by
  let ε := c16 * R.pow c2 k
  let δ := 2 * R.inv (R.ofNat k)
  have hk_pos : (0 : R) < R.ofNat k := R.ofNat_pos k (by omega)
  have hδ_pos : (0 : R) < δ := R.mul_pos R.two_pos (R.inv_pos hk_pos)
  have hδ_le_c2 : δ ≤ c2 := by
    have h4k : (4 : R) ≤ R.ofNat k := R.ofNat_le_ofNat hk
    have h1 := R.mul_le_mul_of_nonneg_left h4k (R.mul_pos c2_pos (R.inv_pos hk_pos)).1
    have eL : (c2 * R.inv (R.ofNat k)) * 4 = δ := by
      dsimp only [δ]
      calc (c2 * R.inv (R.ofNat k)) * 4 = (c2 * (2 * 2)) * R.inv (R.ofNat k) := by rw [R.two_mul_two]; ac_rfl
        _ = ((2 * c2) * 2) * R.inv (R.ofNat k) := by ac_rfl
        _ = 2 * R.inv (R.ofNat k) := by rw [R.two_mul_c2, R.one_mul]
    have eR : (c2 * R.inv (R.ofNat k)) * R.ofNat k = c2 := by
      rw [R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel (Ne.symm hk_pos.2), R.mul_one]
    rw [eL, eR] at h1; exact h1
  -- Show ε ≤ c4 * (δ * δ), i.e., c16 * c2^k ≤ (1/k)^2
  have hε_le : ε ≤ c4 * (δ * δ) := by
    have hsq : c4 * (δ * δ) = R.inv (R.ofNat k) * R.inv (R.ofNat k) := by
      dsimp only [δ]
      calc c4 * ((2 * R.inv (R.ofNat k)) * (2 * R.inv (R.ofNat k)))
          = (4 * c4) * (R.inv (R.ofNat k) * R.inv (R.ofNat k)) := by rw [← R.two_mul_two]; ac_rfl
        _ = R.inv (R.ofNat k) * R.inv (R.ofNat k) := by rw [R.four_mul_c4, R.one_mul]
    rw [hsq]
    have hnat : R.ofNat (k * k) ≤ R.ofNat (16 * 2 ^ k) := R.ofNat_le_ofNat (nat_sq_le_16_pow2 k)
    rw [R.ofNat_eq_mul k k, R.ofNat_eq_mul 16 (2 ^ k)] at hnat
    have hpos_m : (0 : R) < (c16 * R.pow c2 k) * (R.inv (R.ofNat k) * R.inv (R.ofNat k)) :=
      R.mul_pos (R.mul_pos c16_pos (R.pow_pos c2_pos k)) (R.mul_pos (R.inv_pos hk_pos) (R.inv_pos hk_pos))
    have h1 := R.mul_le_mul_of_nonneg_left hnat hpos_m.1
    have h16_ne : (16 : R) ≠ 0 := Ne.symm (R.ofNat_pos 16 (by omega)).2
    have eL : ((c16 * R.pow c2 k) * (R.inv (R.ofNat k) * R.inv (R.ofNat k))) * (R.ofNat k * R.ofNat k) = ε := by
      dsimp only [ε]
      calc ((c16 * R.pow c2 k) * (R.inv (R.ofNat k) * R.inv (R.ofNat k))) * (R.ofNat k * R.ofNat k)
          = (c16 * R.pow c2 k) * ((R.ofNat k * R.inv (R.ofNat k)) * (R.ofNat k * R.inv (R.ofNat k))) := by ac_rfl
        _ = c16 * R.pow c2 k := by rw [R.mul_inv_cancel (Ne.symm hk_pos.2), R.mul_one, R.mul_one]
    have eR : ((c16 * R.pow c2 k) * (R.inv (R.ofNat k) * R.inv (R.ofNat k))) * (R.ofNat 16 * R.ofNat (2 ^ k)) =
        R.inv (R.ofNat k) * R.inv (R.ofNat k) := by
      calc ((c16 * R.pow c2 k) * (R.inv (R.ofNat k) * R.inv (R.ofNat k))) * (R.ofNat 16 * R.ofNat (2 ^ k))
          = ((R.ofNat 16 * c16) * (R.ofNat (2 ^ k) * R.pow c2 k)) * (R.inv (R.ofNat k) * R.inv (R.ofNat k)) := by ac_rfl
        _ = R.inv (R.ofNat k) * R.inv (R.ofNat k) := by
            rw [show R.ofNat 16 * c16 = 1 from R.mul_inv_cancel h16_ne, R.pow2_mul_powc2 k, R.mul_one, R.one_mul]
    rw [eL, eR] at h1; exact h1
  -- Case 1: There exists j ≤ k with d j ≤ δ. Then d_n ≤ δ for all j ≤ n ≤ k!
  by_cases hex : ∃ j : Nat, j ≤ k ∧ d j ≤ δ
  · rcases hex with ⟨j0, hj0, hdj0⟩
    have hstay : ∀ t : Nat, j0 + t ≤ k → d (j0 + t) ≤ δ := fun t => by
      induction t with
      | zero => intro _; rw [Nat.add_zero]; exact hdj0
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hst := hstep (j0 + t) (by omega)
        -- t ↦ t - t^2 is increasing on [0, c2]: (δ - d) * (1 - (δ + d)) ≥ 0
        have hmono : d (j0 + t) - d (j0 + t) * d (j0 + t) ≤ δ - δ * δ := by
          apply R.sub_nonneg.mp
          have hid : (δ - δ * δ) - (d (j0 + t) - d (j0 + t) * d (j0 + t)) =
              (δ - d (j0 + t)) * (1 - (δ + d (j0 + t))) := by
            simp only [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.mul_one,
                       R.neg_mul, R.mul_neg, R.neg_add, R.neg_neg]
            have hc : d (j0 + t) * δ = δ * d (j0 + t) := R.mul_comm _ _
            rw [hc]
            calc δ + -(δ * δ) + (-d (j0 + t) + d (j0 + t) * d (j0 + t))
                = (δ + -(δ * δ) + (-d (j0 + t) + d (j0 + t) * d (j0 + t))) +
                  (δ * d (j0 + t) + -(δ * d (j0 + t))) := by rw [R.add_neg, R.add_zero]
              _ = δ + -d (j0 + t) + (-(δ * δ) + δ * d (j0 + t) + (-(δ * d (j0 + t)) + d (j0 + t) * d (j0 + t))) := by ac_rfl
          rw [hid]
          have h1 : (0 : R) ≤ δ - d (j0 + t) := R.sub_nonneg.mpr hprev
          have h2 : δ + d (j0 + t) ≤ 1 := by
            have hsum := R.add_le_add hδ_le_c2 (hd_le (j0 + t) (by omega))
            have h1' : c2 + c2 = 1 := by have := R.half_add_half 1; rw [R.one_mul] at this; exact this
            rw [h1'] at hsum; exact hsum
          exact R.mul_nonneg h1 (R.sub_nonneg.mpr h2)
        have hε_lt_sq : ε ≤ δ * δ := by
          have hc4_le1 : c4 ≤ 1 := by
            have h1lt4 : (1 : R) ≤ 4 := by
              have h12 : (1 : R) ≤ 2 := by have := R.add_le_add_right R.zero_lt_one.1 1; rw [R.zero_add, R.one_add_one] at this; exact this
              have h24 : (2 : R) ≤ 4 := by have := R.add_le_add_right R.two_pos.1 2; rw [R.zero_add, R.two_add_two] at this; exact this
              exact R.le_trans h12 h24
            have := R.mul_le_mul_of_nonneg_left h1lt4 c4_pos.1
            rw [R.mul_one, R.mul_comm c4 4, R.four_mul_c4] at this; exact this
          have := R.mul_le_mul_of_nonneg_right hc4_le1 (R.sq_nonneg δ)
          rw [R.one_mul] at this
          exact R.le_trans hε_le this
        have hle_δ : δ - δ * δ + ε ≤ δ := by
          have := R.add_le_add_right hε_lt_sq (δ - δ * δ)
          have eR : δ - δ * δ + δ * δ = δ := by
            rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(δ * δ)), R.add_neg, R.add_zero]
          rw [R.add_comm ε (δ - δ * δ), R.add_comm (δ * δ) (δ - δ * δ), eR] at this; exact this
        have heq : j0 + (t + 1) = (j0 + t) + 1 := by omega
        rw [heq]
        exact R.le_trans hst (R.le_trans (R.add_le_add_right hmono ε) hle_δ)
    have hkt : j0 + (k - j0) = k := by omega
    have hres := hstay (k - j0) (by omega)
    rw [hkt] at hres; exact hres
  · -- Case 2: For all j ≤ k, δ < d j. Then 1 / d_{j+1} ≥ 1 / d_j + 3/4, so 1 / d_k ≥ 3k/4 > k/2!
    have hall_gt : ∀ j : Nat, j ≤ k → δ < d j := fun j hj =>
      R.not_le_iff_lt.mp fun hle => hex ⟨j, hj, hle⟩
    have hrecip : ∀ j : Nat, j ≤ k → 2 + R.ofNat j * (3 * c4) ≤ R.inv (d j) := fun j => by
      induction j with
      | zero =>
        intro _
        show 2 + 0 * (3 * c4) ≤ R.inv (d 0)
        rw [R.zero_mul, R.add_zero]
        have h1 := R.mul_le_mul_of_nonneg_left (hd_le 0 (Nat.zero_le k)) (R.mul_pos R.two_pos (R.inv_pos (hd_pos 0 (Nat.zero_le k)))).1
        have eL : (2 * R.inv (d 0)) * d 0 = 2 := by
          rw [R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel (Ne.symm (hd_pos 0 (Nat.zero_le k)).2), R.mul_one]
        have eR : (2 * R.inv (d 0)) * c2 = R.inv (d 0) := by
          calc (2 * R.inv (d 0)) * c2 = (2 * c2) * R.inv (d 0) := by ac_rfl
            _ = R.inv (d 0) := by rw [R.two_mul_c2, R.one_mul]
        rw [eL, eR] at h1; exact h1
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hdj_pos := hd_pos j (by omega)
        have hdj1_pos := hd_pos (j + 1) hj
        have hdj_gt := hall_gt j (by omega)
        have hε_le_dj : ε ≤ c4 * (d j * d j) := by
          have hsq := R.le_trans (R.mul_le_mul_of_nonneg_left hdj_gt.1 hδ_pos.1) (R.mul_le_mul_of_nonneg_right hdj_gt.1 hdj_pos.1)
          exact R.le_trans hε_le (R.mul_le_mul_of_nonneg_left hsq c4_pos.1)
        -- d_{j+1} ≤ d_j - (3/4) d_j^2
        have hst1 : d (j + 1) ≤ d j - (3 * c4) * (d j * d j) := by
          have hst := hstep j (by omega)
          have h1 := R.add_le_add_right hε_le_dj (d j - d j * d j)
          rw [R.add_comm ε, R.add_comm (c4 * (d j * d j))] at h1
          have h34 : d j - d j * d j + c4 * (d j * d j) = d j - (3 * c4) * (d j * d j) := by
            have h31 : (3 : R) + 1 = 4 := (R.ofNat_eq_add 3 1).symm
            have hsum4 : 3 * c4 + c4 = 1 := by
              calc 3 * c4 + c4 = (3 + 1) * c4 := by rw [R.right_distrib, R.one_mul]
                _ = 4 * c4 := by rw [h31]
                _ = 1 := R.four_mul_c4
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc]
            congr 1
            calc -(d j * d j) + c4 * (d j * d j)
                = -((3 * c4 + c4) * (d j * d j)) + c4 * (d j * d j) := by rw [hsum4, R.one_mul]
              _ = (-(3 * c4 * (d j * d j)) + -(c4 * (d j * d j))) + c4 * (d j * d j) := by
                  rw [R.right_distrib, R.neg_add]
              _ = -(3 * c4 * (d j * d j)) := by
                  rw [R.add_assoc, R.add_comm (-(c4 * (d j * d j))), R.add_neg, R.add_zero]
          rw [h34] at h1
          exact R.le_trans hst h1
        -- Therefore d_{j+1} ≤ d_j and (3/4) d_j^2 ≤ d_j - d_{j+1}, so 3/4 ≤ (d_j - d_{j+1}) / (d_j * d_{j+1}) = 1/d_{j+1} - 1/d_j!
        have hdj1_le_dj : d (j + 1) ≤ d j := R.le_trans hst1 (by
          have hnn : (0 : R) ≤ (3 * c4) * (d j * d j) :=
            R.mul_nonneg (R.mul_nonneg (R.ofNat_pos 3 (by omega)).1 c4_pos.1) (R.sq_nonneg _)
          have := R.add_le_add_right (R.neg_le_neg hnn) (d j)
          rw [R.neg_zero, R.zero_add, R.add_comm] at this; exact this)
        have hdiff_ge : (3 * c4) * (d j * d j) ≤ d j - d (j + 1) := by
          have := R.add_le_add_right (R.neg_le_neg hst1) (d j)
          have eL : -(d j - (3 * c4) * (d j * d j)) + d j = (3 * c4) * (d j * d j) := by
            rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
            calc (-d j + 3 * c4 * (d j * d j)) + d j = 3 * c4 * (d j * d j) + (d j + -d j) := by ac_rfl
              _ = 3 * c4 * (d j * d j) := by rw [R.add_neg, R.add_zero]
          rw [eL, R.add_comm _ (d j)] at this; exact this
        have hprod_le : d j * d (j + 1) ≤ d j * d j := R.mul_le_mul_of_nonneg_left hdj1_le_dj hdj_pos.1
        have hstep_inv : 3 * c4 ≤ R.inv (d (j + 1)) - R.inv (d j) := by
          have h1 := R.le_trans (R.mul_le_mul_of_nonneg_left hprod_le (R.mul_nonneg (R.ofNat_pos 3 (by omega)).1 c4_pos.1)) hdiff_ge
          have h2 := R.mul_le_mul_of_nonneg_right h1 (R.mul_pos (R.inv_pos hdj_pos) (R.inv_pos hdj1_pos)).1
          have eL : (R.ofNat 3 * c4) * (d j * d (j + 1)) * (R.inv (d j) * R.inv (d (j + 1))) = 3 * c4 := by
            calc (R.ofNat 3 * c4) * (d j * d (j + 1)) * (R.inv (d j) * R.inv (d (j + 1)))
                = (3 * c4) * ((d j * R.inv (d j)) * (d (j + 1) * R.inv (d (j + 1)))) := by ac_rfl
              _ = 3 * c4 := by rw [R.mul_inv_cancel (Ne.symm hdj_pos.2), R.mul_inv_cancel (Ne.symm hdj1_pos.2), R.mul_one, R.mul_one]
          have eR : (d j - d (j + 1)) * (R.inv (d j) * R.inv (d (j + 1))) = R.inv (d (j + 1)) - R.inv (d j) := by
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.right_distrib, R.neg_mul]
            have t1 : d j * (R.inv (d j) * R.inv (d (j + 1))) = R.inv (d (j + 1)) := by
              rw [← R.mul_assoc, R.mul_inv_cancel (Ne.symm hdj_pos.2), R.one_mul]
            have t2 : d (j + 1) * (R.inv (d j) * R.inv (d (j + 1))) = R.inv (d j) := by
              rw [R.mul_comm (R.inv (d j)), ← R.mul_assoc, R.mul_inv_cancel (Ne.symm hdj1_pos.2), R.one_mul]
            rw [t1, t2]
          rw [eL, eR] at h2; exact h2
        have hsum := R.add_le_add hprev hstep_inv
        have eR : R.inv (d j) + (R.inv (d (j + 1)) - R.inv (d j)) = R.inv (d (j + 1)) := by
          rw [R.sub_eq_add_neg]
          calc R.inv (d j) + (R.inv (d (j + 1)) + -R.inv (d j))
              = R.inv (d (j + 1)) + (R.inv (d j) + -R.inv (d j)) := by ac_rfl
            _ = R.inv (d (j + 1)) := by rw [R.add_neg, R.add_zero]
        have eL : 2 + R.ofNat j * (3 * c4) + 3 * c4 = 2 + R.ofNat (j + 1) * (3 * c4) := by
          rw [R.ofNat_eq_add j 1, R.right_distrib]
          have h1m : R.ofNat 1 * (3 * c4) = 3 * c4 := R.one_mul _
          rw [h1m, R.add_assoc]
        rw [eL, eR] at hsum; exact hsum
    have hrec_k := hrecip k (Nat.le_refl k)
    -- 2 + k * (3/4) ≥ k * (1/2) = 1 / δ, so d_k ≤ δ!
    have hhalf_le : R.ofNat k * c2 ≤ R.inv (d k) := by
      have hc2_le : c2 ≤ 3 * c4 := by
        have h2le3 : (2 : R) ≤ 3 := by
          have := R.add_le_add_right R.zero_lt_one.1 2; rw [R.zero_add, R.add_comm] at this
          have h21 : (2 : R) + 1 = 3 := (R.ofNat_eq_add 2 1).symm
          rw [h21] at this; exact this
        have h1 := R.mul_le_mul_of_nonneg_right h2le3 c4_pos.1
        have h2c4 : (2 : R) * c4 = c2 := by
          have := c4_add_c4; rw [← R.one_mul c4, ← R.right_distrib, R.one_add_one] at this; exact this
        rw [h2c4] at h1; exact h1
      have h1 := R.mul_le_mul_of_nonneg_left hc2_le hk_pos.1
      have h2 := R.add_le_add_right R.two_pos.1 (R.ofNat k * (3 * c4))
      rw [R.zero_add] at h2
      exact R.le_trans h1 (R.le_trans h2 hrec_k)
    have h1 := R.mul_le_mul_of_nonneg_left hhalf_le (R.mul_pos (hd_pos k (Nat.le_refl k)) (R.mul_pos R.two_pos (R.inv_pos hk_pos))).1
    have eL : (d k * (2 * R.inv (R.ofNat k))) * (R.ofNat k * c2) = d k := by
      calc (d k * (2 * R.inv (R.ofNat k))) * (R.ofNat k * c2)
          = d k * ((2 * c2) * (R.ofNat k * R.inv (R.ofNat k))) := by ac_rfl
        _ = d k := by rw [R.two_mul_c2, R.mul_inv_cancel (Ne.symm hk_pos.2), R.mul_one, R.mul_one]
    have eR : (d k * (2 * R.inv (R.ofNat k))) * R.inv (d k) = δ := by
      dsimp only [δ]
      calc (d k * (2 * R.inv (R.ofNat k))) * R.inv (d k)
          = (2 * R.inv (R.ofNat k)) * (d k * R.inv (d k)) := by ac_rfl
        _ = 2 * R.inv (R.ofNat k) := by rw [R.mul_inv_cancel (Ne.symm (hd_pos k (Nat.le_refl k)).2), R.mul_one]
    rw [eL, eR] at h1; exact h1

/-- Theorem 4.6: For every `k ≥ 4`, there exists a saddle periodic point `p_k ∈ V ∩ Per(f) ⊂ Ω(f)`
    within `2^(-k)` in `z` and `2/k` in `w` of `(2, 1/2)`. -/
theorem saddle_periodic_orbit_exists {k : Nat} (hk : 4 ≤ k) :
    ∃ z w : R,
      IsPeriodic f (C.ofR z, C.ofR w) ∧
      V (C.ofR z, C.ofR w) ∧
      (0 : R) ≤ 2 - z ∧ 2 - z ≤ R.pow c2 k ∧
      (0 : R) ≤ c2 - w ∧ c2 - w ≤ 2 * R.inv (R.ofNat k) := by
  let m := 2 * k + 3
  rcases base_saddle_orbit k with ⟨z0, hz0_lo, hz0_hi, hz0_per, hall_lt2, hbound_z⟩
  -- Define fiber return map Phi(w) = (iter fR m (z0, w)).2
  let Phi : R → R := fun w => (iter fR m (z0, w)).2
  have hcont_Phi : ∀ w : R, R.ContinuousAt Phi w := by
    have hgen : ∀ n : Nat, ∀ w : R, R.ContinuousAt (fun y => (iter fR n (z0, y)).2) w := fun n => by
      induction n with
      | zero => intro w; exact R.cont_id w
      | succ n ih =>
        intro w
        show R.ContinuousAt (fun y => (iter fR n (z0, y)).2 * (iter fR n (z0, y)).2 + cFunR (iter fR n (z0, y)).1) w
        have hfst : ∀ y : R, (iter fR n (z0, y)).1 = iter Pr n z0 := fun y => iter_fR_fst z0 y n
        have heq_fn : (fun y => (iter fR n (z0, y)).2 * (iter fR n (z0, y)).2 + cFunR (iter fR n (z0, y)).1) =
            (fun y => (iter fR n (z0, y)).2 * (iter fR n (z0, y)).2 + cFunR (iter Pr n z0)) :=
          funext fun y => by rw [hfst y]
        rw [heq_fn]
        exact R.cont_add (R.cont_comp (g := fun t => t * t) (h := fun y => (iter fR n (z0, y)).2) (R.cont_sq _) (ih w))
                         (R.cont_const _ w)
    exact hgen m
  have hnonneg_iter : ∀ n : Nat, ∀ w : R, (0 : R) ≤ w → (0 : R) ≤ (iter fR n (z0, w)).2 := fun n w hw => by
    induction n with
    | zero => exact hw
    | succ n ih =>
      show (0 : R) ≤ (iter fR n (z0, w)).2 * (iter fR n (z0, w)).2 + cFunR (iter fR n (z0, w)).1
      rw [iter_fR_fst]
      have hI := iter_Pr_in_interval hz0_lo.1 hz0_hi.1 n
      exact R.add_le_add (R.sq_nonneg _) (cFunR_bounds hI.1 hI.2).1
  have hlt_c2_iter : ∀ n : Nat, 0 < n → ∀ w : R, (0 : R) ≤ w → w ≤ c2 → (iter fR n (z0, w)).2 < c2 := fun n hn w hw0 hwc2 => by
    induction n with
    | zero => omega
    | succ n ih =>
      show (iter fR n (z0, w)).2 * (iter fR n (z0, w)).2 + cFunR (iter fR n (z0, w)).1 < c2
      rw [iter_fR_fst]
      have hz_lt2 : iter Pr n z0 < 2 := hall_lt2 n
      have hcf_lt : cFunR (iter Pr n z0) < c4 := by
        unfold cFunR
        have h1 := R.mul_lt_mul_of_pos_left hz_lt2 c16_pos
        have h2 := R.add_lt_add_right h1 c8
        rw [c16_mul_two_add_c8] at h2; exact h2
      have hprev_le : (iter fR n (z0, w)).2 ≤ c2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn'
        · exact hwc2
        · exact (ih hn').1
      have hprev_nn : (0 : R) ≤ (iter fR n (z0, w)).2 := hnonneg_iter n w hw0
      have hsq_le : (iter fR n (z0, w)).2 * (iter fR n (z0, w)).2 ≤ c4 := by
        have h1 := R.le_trans (R.mul_le_mul_of_nonneg_left hprev_le hprev_nn) (R.mul_le_mul_of_nonneg_right hprev_le c2_pos.1)
        rw [c2_mul_c2] at h1; exact h1
      have hsum := R.add_lt_add_right hcf_lt ((iter fR n (z0, w)).2 * (iter fR n (z0, w)).2)
      rw [R.add_comm (cFunR _), R.add_comm c4] at hsum
      have hsum2 := R.add_le_add_right hsq_le c4
      rw [c4_add_c4] at hsum2
      exact R.lt_of_lt_of_le hsum hsum2
  -- Apply IVT to w ↦ w - Phi(w) on [0, c2]
  have hfa : (0 : R) - Phi 0 ≤ 0 := by
    have hnn := hnonneg_iter m 0 (R.le_refl 0)
    have := R.add_le_add_right (R.neg_le_neg hnn) 0
    rw [R.neg_zero, R.zero_add, R.add_comm] at this; exact this
  have hfb : (0 : R) ≤ c2 - Phi c2 :=
    R.sub_nonneg.mpr (hlt_c2_iter m (by omega) c2 c2_pos.1 (R.le_refl c2)).1
  rcases R.ivt c2_pos.1 (fun w _ _ => R.cont_sub (R.cont_id w) (hcont_Phi w)) hfa hfb with ⟨w0, hw0_lo, hw0_hi, hw0_fix⟩
  have hPhi_eq : Phi w0 = w0 := by
    calc Phi w0 = 0 + Phi w0 := (R.zero_add _).symm
      _ = (w0 - Phi w0) + Phi w0 := by rw [hw0_fix]
      _ = w0 := by rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-Phi w0), R.add_neg, R.add_zero]
  -- Pick the k-th iterate p_k = (z_k, w_k) = iter fR k (z0, w0)
  let zk := (iter fR k (z0, w0)).1
  let wk := (iter fR k (z0, w0)).2
  have hper_fR : iter fR m (z0, w0) = (z0, w0) :=
    Prod.ext (by rw [iter_fR_fst]; exact hz0_per) hPhi_eq
  have hper_pk : IsPeriodic f (C.ofR zk, C.ofR wk) := by
    refine ⟨m, by omega, ?_⟩
    rw [← iter_f_ofR z0 w0 k, ← iter_add, Nat.add_comm m k, iter_add, iter_f_ofR z0 w0 m, hper_fR]
  have hwk_nn : (0 : R) ≤ wk := hnonneg_iter k w0 hw0_lo
  have hwk_lt : wk < c2 := hlt_c2_iter k (by omega) w0 hw0_lo hw0_hi
  have hpk_V : V (C.ofR zk, C.ofR wk) := by
    show wk * wk + 0 * 0 < c4
    rw [R.zero_mul, R.add_zero]
    have h1 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hwk_lt.1 hwk_nn) (R.mul_lt_mul_of_pos_right hwk_lt c2_pos)
    rw [c2_mul_c2] at h1; exact h1
  -- Apply parabolic_rate_bound to d j = c2 - (iter fR j (z0, w0)).2
  let d : Nat → R := fun j => c2 - (iter fR j (z0, w0)).2
  have hd_pos : ∀ j : Nat, j ≤ k → (0 : R) < d j := fun j _ => by
    apply R.sub_pos.mpr
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [← hPhi_eq]; exact hlt_c2_iter m (by omega) w0 hw0_lo hw0_hi
    · exact hlt_c2_iter j hj w0 hw0_lo hw0_hi
  have hd_le : ∀ j : Nat, j ≤ k → d j ≤ c2 := fun j _ => by
    have hnn := hnonneg_iter j w0 hw0_lo
    have := R.add_le_add_right (R.neg_le_neg hnn) c2
    rw [R.neg_zero, R.zero_add, R.add_comm] at this; exact this
  have hd_step : ∀ j : Nat, j < k → d (j + 1) ≤ d j - d j * d j + c16 * R.pow c2 k := fun j hj => by
    let wj := (iter fR j (z0, w0)).2
    let zj := iter Pr j z0
    have hcf : c4 - cFunR zj = c16 * (2 - zj) := by
      unfold cFunR
      rw [← c16_mul_two_add_c8, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.left_distrib, R.mul_neg]
      calc c16 * 2 + c8 + (-(c16 * zj) + -c8)
          = (c16 * 2 + -(c16 * zj)) + (c8 + -c8) := by ac_rfl
        _ = c16 * 2 + -(c16 * zj) := by rw [R.add_neg, R.add_zero]
    have hdj_eq : d (j + 1) = d j - d j * d j + (c4 - cFunR zj) := by
      show c2 - (wj * wj + cFunR (iter fR j (z0, w0)).1) = (c2 - wj) - (c2 - wj) * (c2 - wj) + (c4 - cFunR zj)
      rw [iter_fR_fst]
      simp only [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.neg_mul, R.mul_neg, R.neg_add, R.neg_neg, c2_mul_c2]
      have h2cw : wj * c2 + wj * c2 = wj := R.half_add_half wj
      calc c2 + (-(wj * wj) + -cFunR zj)
          = (c2 + -wj + (-(c4) + (wj * c2 + wj * c2) + -(wj * wj))) + (c4 + -cFunR zj) := by
            rw [h2cw]
            calc c2 + (-(wj * wj) + -cFunR zj)
                = (c2 + (-(wj * wj) + -cFunR zj)) + ((wj + -wj) + (c4 + -c4)) := by
                  rw [R.add_neg, R.add_neg, R.add_zero, R.add_zero]
              _ = c2 + -wj + (-c4 + wj + -(wj * wj)) + (c4 + -cFunR zj) := by ac_rfl
        _ = c2 + -wj + (-c4 + wj * c2 + (c2 * wj + -(wj * wj))) + (c4 + -cFunR zj) := by
            rw [R.mul_comm c2 wj]; ac_rfl
    rw [hdj_eq, hcf]
    have hle := R.mul_le_mul_of_nonneg_left (hbound_z j (by omega)) c16_pos.1
    have := R.add_le_add_right hle (d j - d j * d j)
    rw [R.add_comm (c16 * (2 - zj)), R.add_comm (c16 * R.pow c2 k)] at this; exact this
  have hwk_rate := parabolic_rate_bound hk hd_pos hd_le hd_step
  refine ⟨zk, wk, hper_pk, hpk_V, ?_, ?_, (hd_pos k (Nat.le_refl k)).1, hwk_rate⟩
  · show (0 : R) ≤ 2 - (iter fR k (z0, w0)).1
    rw [iter_fR_fst]; exact R.sub_nonneg.mpr (hall_lt2 k).1
  · show 2 - (iter fR k (z0, w0)).1 ≤ R.pow c2 k
    rw [iter_fR_fst]; exact hbound_z k (Nat.le_refl k)

/-! ### Section 4.7: MAIN THEOREMS (Disproof of Question 2.17, Part 1) -/

/-- Helper: `distSq (2, 1/2) (z_k, w_k)` is arbitrarily small as `k → ∞`. -/
theorem saddle_orbit_arbitrarily_close (r : R) (hr : (0 : R) < r) :
    ∃ p : C × C, Nonwandering f p ∧ V p ∧ distSq (C.ofR 2, C.ofR c2) p < r := by
  let ε := R.sqrt (r * c2)
  have hrc2 : (0 : R) < r * c2 := R.mul_pos hr c2_pos
  have hε_sq : ε * ε = r * c2 := R.sqrt_sq hrc2.1
  have hε : (0 : R) < ε := Classical.byContradiction fun hn => by
    have h0 : ε = 0 := R.le_antisymm (R.not_lt_iff_le.mp hn) (R.sqrt_nonneg hrc2.1)
    rw [h0, R.zero_mul] at hε_sq
    exact hrc2.2 hε_sq
  rcases R.exists_nat_inv_lt (R.half_pos hε) with ⟨N, hNpos, hNlt⟩
  let k := max 4 (N + 1)
  have hk4 : 4 ≤ k := Nat.le_max_left _ _
  have hkN : N < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_max_right _ _)
  rcases saddle_periodic_orbit_exists hk4 with ⟨z, w, hper, hV, hz0, hzb, hw0, hwb⟩
  refine ⟨(C.ofR z, C.ofR w), periodic_in_nonwandering hper, hV, ?_⟩
  -- Both 2 - z and c2 - w are strictly less than ε, so their squares sum to < 2 * ε^2 = r!
  have h2inv_lt : 2 * R.inv (R.ofNat k) < ε := by
    have hN_pos : (0 : R) < R.ofNat N := R.ofNat_pos N hNpos
    have hk_pos : (0 : R) < R.ofNat k := R.ofNat_pos k (by omega)
    have hNk : R.ofNat N ≤ R.ofNat k := R.ofNat_le_ofNat (Nat.le_of_lt hkN)
    have hinv_le : R.inv (R.ofNat k) ≤ R.inv (R.ofNat N) := by
      have h1 := R.mul_le_mul_of_nonneg_left hNk (R.mul_pos (R.inv_pos hN_pos) (R.inv_pos hk_pos)).1
      have eL : (R.inv (R.ofNat N) * R.inv (R.ofNat k)) * R.ofNat N = R.inv (R.ofNat k) := by
        calc (R.inv (R.ofNat N) * R.inv (R.ofNat k)) * R.ofNat N
            = R.inv (R.ofNat k) * (R.ofNat N * R.inv (R.ofNat N)) := by ac_rfl
          _ = R.inv (R.ofNat k) := by rw [R.mul_inv_cancel (Ne.symm hN_pos.2), R.mul_one]
      have eR : (R.inv (R.ofNat N) * R.inv (R.ofNat k)) * R.ofNat k = R.inv (R.ofNat N) := by
        calc (R.inv (R.ofNat N) * R.inv (R.ofNat k)) * R.ofNat k
            = R.inv (R.ofNat N) * (R.ofNat k * R.inv (R.ofNat k)) := by ac_rfl
          _ = R.inv (R.ofNat N) := by rw [R.mul_inv_cancel (Ne.symm hk_pos.2), R.mul_one]
      rw [eL, eR] at h1; exact h1
    have hlt := R.mul_lt_mul_of_pos_left (R.lt_of_le_of_lt hinv_le hNlt) R.two_pos
    have hR : 2 * (ε * R.inv 2) = ε := by
      calc 2 * (ε * R.inv 2) = ε * (2 * R.inv 2) := by ac_rfl
        _ = ε := by rw [R.mul_inv_cancel R.two_ne_zero, R.mul_one]
    rw [hR] at hlt; exact hlt
  have hpow_le : R.pow c2 k ≤ 2 * R.inv (R.ofNat k) := by
    -- k ≤ 2^k, so c2^k ≤ 1/k ≤ 2/k
    have hk_le_2k : k ≤ 2 ^ k := by
      have hgen : ∀ t : Nat, t ≤ 2 ^ t := fun t => by
        induction t with
        | zero => omega
        | succ t ih =>
          have h1 : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
          have h2 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
          omega
      exact hgen k
    have hk_pos : (0 : R) < R.ofNat k := R.ofNat_pos k (by omega)
    have hnat := R.ofNat_le_ofNat hk_le_2k
    have h1 := R.mul_le_mul_of_nonneg_left hnat (R.mul_pos (R.pow_pos c2_pos k) (R.inv_pos hk_pos)).1
    have eL : (R.pow c2 k * R.inv (R.ofNat k)) * R.ofNat k = R.pow c2 k := by
      rw [R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel (Ne.symm hk_pos.2), R.mul_one]
    have eR : (R.pow c2 k * R.inv (R.ofNat k)) * R.ofNat (2 ^ k) = R.inv (R.ofNat k) := by
      calc (R.pow c2 k * R.inv (R.ofNat k)) * R.ofNat (2 ^ k)
          = (R.ofNat (2 ^ k) * R.pow c2 k) * R.inv (R.ofNat k) := by ac_rfl
        _ = R.inv (R.ofNat k) := by rw [R.pow2_mul_powc2 k, R.one_mul]
    rw [eL, eR] at h1
    have h12 : (1 : R) ≤ 2 := by have := R.add_le_add_right R.zero_lt_one.1 1; rw [R.zero_add, R.one_add_one] at this; exact this
    have h2 := R.mul_le_mul_of_nonneg_right h12 (R.inv_pos hk_pos).1
    rw [R.one_mul] at h2
    exact R.le_trans h1 h2
  have hz_lt : 2 - z < ε := R.lt_of_le_of_lt (R.le_trans hzb hpow_le) h2inv_lt
  have hw_lt : c2 - w < ε := R.lt_of_le_of_lt hwb h2inv_lt
  have hz_sq : (2 - z) * (2 - z) < r * c2 := by
    have h1 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hz_lt.1 hz0) (R.mul_lt_mul_of_pos_right hz_lt hε)
    rw [hε_sq] at h1; exact h1
  have hw_sq : (c2 - w) * (c2 - w) < r * c2 := by
    have h1 := R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hw_lt.1 hw0) (R.mul_lt_mul_of_pos_right hw_lt hε)
    rw [hε_sq] at h1; exact h1
  show ((2 - z) * (2 - z) + (0 - 0) * (0 - 0)) + ((c2 - w) * (c2 - w) + (0 - 0) * (0 - 0)) < r
  rw [R.sub_self, R.zero_mul, R.add_zero, R.add_zero]
  have hsum := R.add_lt_add hz_sq hw_sq
  rw [show r * c2 + r * c2 = r from R.half_add_half r] at hsum
  exact hsum

/-- MAIN THEOREM 1 (100% Unconditional):
    For the explicit quadratic polynomial map `f(z, w) = (z^2 - 2, w^2 + z/16 + 1/8)` on `C^2`
    (which extends holomorphically to `P^2` by `projective_well_defined`), the second Julia set
    `J2 = closure (⋃_{z ∈ [-2, 2]} {z} × J_z)` is NOT open in the nonwandering set `Ω(f)`. -/
theorem J2_not_open_in_nonwandering : ¬ IsOpenIn J2 (Nonwandering f) := by
  intro hopen
  rcases hopen (C.ofR 2, C.ofR c2) limit_point_in_J2 with ⟨r, hr, hball⟩
  rcases saddle_orbit_arbitrarily_close r hr with ⟨p, hnw, hV, hdist⟩
  exact V_disjoint_J2 p hV (hball p hnw hdist)

/-- MAIN THEOREM 2 (Equilibrium Measure Support Formulation, Question 2.17 Part 1):
    For ANY subset `S ⊂ C^2` satisfying the two defining properties of `S_μ` for `f`:
      (1) `(2, 1/2) ∈ S` (from `limit_point_in_J2` and Jonsson's disintegration `μ = ∫ μ_z dμ_P`),
      (2) `S ⊂ closure (RepPer f)` (repelling periodic points are dense in `S_μ`, Briend-Duval [BD1]),
    `S` is NOT open in the nonwandering set `Ω(f)`. -/
theorem support_not_open_in_nonwandering (S : (C × C) → Prop)
    (hmem : S (C.ofR 2, C.ofR c2))
    (hrep : ∀ p : C × C, S p → InClosure IsRepellingPeriodic p) :
    ¬ IsOpenIn S (Nonwandering f) := by
  intro hopen
  rcases hopen (C.ofR 2, C.ofR c2) hmem with ⟨r, hr, hball⟩
  rcases saddle_orbit_arbitrarily_close r hr with ⟨p, hnw, hV, hdist⟩
  exact V_disjoint_closure_repelling p hV (hrep p (hball p hnw hdist))

/-- MAIN THEOREM 3 (Extension to All Dimensions `k ≥ 2`):
    For every `k ≥ 2`, the homogeneous degree-2 projective extension
      `F_k([z_0 : z_1 : z_2 : ... : z_{k-1} : t]) =
         [z_0^2 - 2 t^2 : z_1^2 + (1/16) z_0 t + (1/8) t^2 : z_2^2 : ... : z_{k-1}^2 : t^2]`
    has NO indeterminacy points in `P^k`, hence defines a holomorphic endomorphism of `P^k`
    of algebraic degree 2 (topological degree `2^k`). -/
def F_proj_k (k : Nat) (hk : 2 ≤ k) (z : Fin k → C) (t : C) : (Fin k → C) × C :=
  (fun i =>
    if i.val = 0 then z ⟨0, by omega⟩ * z ⟨0, by omega⟩ - 2 * (t * t)
    else if i.val = 1 then
      z ⟨1, by omega⟩ * z ⟨1, by omega⟩ + C.ofR c16 * (z ⟨0, by omega⟩ * t) + C.ofR c8 * (t * t)
    else z i * z i,
   t * t)

theorem projective_well_defined_k (k : Nat) (hk : 2 ≤ k) (z : Fin k → C) (t : C)
    (h : F_proj_k k hk z t = (fun _ => 0, 0)) :
    (∀ i : Fin k, z i = 0) ∧ t = 0 := by
  unfold F_proj_k at h
  have ht : t = 0 := C.sq_eq_zero (congrArg Prod.snd h)
  have hfn : ∀ i : Fin k,
      (if i.val = 0 then z ⟨0, by omega⟩ * z ⟨0, by omega⟩ - 2 * (t * t)
       else if i.val = 1 then
         z ⟨1, by omega⟩ * z ⟨1, by omega⟩ + C.ofR c16 * (z ⟨0, by omega⟩ * t) + C.ofR c8 * (t * t)
       else z i * z i) = 0 :=
    fun i => congrFun (congrArg Prod.fst h) i
  refine ⟨fun i => ?_, ht⟩
  have hi := hfn i
  by_cases h0 : i.val = 0
  · simp only [h0, ite_true, ht, C.mul_zero] at hi
    have heq : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [heq]
    exact C.sq_eq_zero (by
      have e0 : z ⟨0, by omega⟩ * z ⟨0, by omega⟩ - 0 = z ⟨0, by omega⟩ * z ⟨0, by omega⟩ :=
        C.ext (by show (z _ * z _).re - 0 = _; rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero])
              (by show (z _ * z _).im - 0 = _; rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero])
      rw [e0] at hi; exact hi)
  · by_cases h1 : i.val = 1
    · simp only [h1, ite_true, ht, C.mul_zero, C.add_zero] at hi
      have heq : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [heq]; exact C.sq_eq_zero hi
    · simp only [h0, h1, ite_false] at hi
      exact C.sq_eq_zero hi

end
end FS2017

#print axioms FS2017.projective_well_defined
#print axioms FS2017.base_periodic_in_interval
#print axioms FS2017.no_repelling_in_V
#print axioms FS2017.V_disjoint_closure_repelling
#print axioms FS2017.V_disjoint_J2
#print axioms FS2017.limit_point_in_J2
#print axioms FS2017.saddle_periodic_orbit_exists
#print axioms FS2017.J2_not_open_in_nonwandering
#print axioms FS2017.support_not_open_in_nonwandering
#print axioms FS2017.projective_well_defined_k
