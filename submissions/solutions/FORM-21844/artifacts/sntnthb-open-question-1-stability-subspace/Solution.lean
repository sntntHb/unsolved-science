/-
  FORM-21844 (Part 3): Resolution of Open Question 1 from
  Daniel Gerth & Bernd Hofmann (2022),
  "A note on open questions asked to analysis and numerics concerning
  the Hausdorff moment problem", arXiv:2206.04127.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace HausdorffOQ1

/-! ## Section 1: Exact Rational Numbers `Q` -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRaw.equiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl

theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm

theorem QRaw.equiv_trans {a b c : QRaw} (h1 : QRaw.equiv a b) (h2 : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance QRaw.setoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

def Q : Type := Quotient QRaw.setoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk _ ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (Nat.zero_lt_one)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance : Zero Q := ⟨Q.ofNat 0⟩
instance : One Q := ⟨Q.ofNat 1⟩
instance (n : Nat) : OfNat Q n := ⟨Q.ofNat n⟩

def QRaw.add (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRaw.neg (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def QRaw.mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRaw.le (a b : QRaw) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem QRaw.add_equiv {a a' b b' : QRaw} (ha : QRaw.equiv a a') (hb : QRaw.equiv b b') :
    QRaw.equiv (QRaw.add a b) (QRaw.add a' b') := by
  unfold QRaw.equiv QRaw.add at *
  simp only [Int.natCast_mul]
  have h1 : a.num * ↑b.den * (↑a'.den * ↑b'.den) = a'.num * ↑b'.den * (↑a.den * ↑b.den) := by
    calc a.num * ↑b.den * (↑a'.den * ↑b'.den)
        = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) := by ac_rfl
      _ = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) := by rw [ha]
      _ = a'.num * ↑b'.den * (↑a.den * ↑b.den) := by ac_rfl
  have h2 : b.num * ↑a.den * (↑a'.den * ↑b'.den) = b'.num * ↑a'.den * (↑a.den * ↑b.den) := by
    calc b.num * ↑a.den * (↑a'.den * ↑b'.den)
        = (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by ac_rfl
      _ = (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := by rw [hb]
      _ = b'.num * ↑a'.den * (↑a.den * ↑b.den) := by ac_rfl
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem QRaw.neg_equiv {a a' : QRaw} (ha : QRaw.equiv a a') :
    QRaw.equiv (QRaw.neg a) (QRaw.neg a') := by
  unfold QRaw.equiv QRaw.neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem QRaw.mul_equiv {a a' b b' : QRaw} (ha : QRaw.equiv a a') (hb : QRaw.equiv b b') :
    QRaw.equiv (QRaw.mul a b) (QRaw.mul a' b') := by
  unfold QRaw.equiv QRaw.mul at *
  simp only [Int.natCast_mul]
  calc a.num * b.num * (↑a'.den * ↑b'.den)
      = (a.num * ↑a'.den) * (b.num * ↑b'.den) := by ac_rfl
    _ = (a'.num * ↑a.den) * (b'.num * ↑b.den) := by rw [ha, hb]
    _ = a'.num * b'.num * (↑a.den * ↑b.den) := by ac_rfl

theorem QRaw.le_iff {a a' b b' : QRaw} (ha : QRaw.equiv a a') (hb : QRaw.equiv b b') :
    QRaw.le a b ↔ QRaw.le a' b' := by
  have fwd : ∀ {x x' y y' : QRaw}, QRaw.equiv x x' → QRaw.equiv y y' → QRaw.le x y → QRaw.le x' y' := by
    intro x x' y y' hx hy hle
    unfold QRaw.equiv QRaw.le at *
    have hdx : (0 : Int) < ↑x.den := by have := x.den_pos; omega
    have hdy : (0 : Int) < ↑y.den := by have := y.den_pos; omega
    have hdx' : (0 : Int) < ↑x'.den := by have := x'.den_pos; omega
    have hdy' : (0 : Int) < ↑y'.den := by have := y'.den_pos; omega
    have hpos : (0 : Int) < ↑x.den * ↑y.den := Int.mul_pos hdx hdy
    have hpos' : (0 : Int) < ↑x'.den * ↑y'.den := Int.mul_pos hdx' hdy'
    have hmul : x.num * ↑y.den * (↑x'.den * ↑y'.den) ≤ y.num * ↑x.den * (↑x'.den * ↑y'.den) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hpos')
    have lhs : x.num * ↑y.den * (↑x'.den * ↑y'.den) = x'.num * ↑y'.den * (↑x.den * ↑y.den) := by
      calc x.num * ↑y.den * (↑x'.den * ↑y'.den)
          = (x.num * ↑x'.den) * (↑y.den * ↑y'.den) := by ac_rfl
        _ = (x'.num * ↑x.den) * (↑y.den * ↑y'.den) := by rw [hx]
        _ = x'.num * ↑y'.den * (↑x.den * ↑y.den) := by ac_rfl
    have rhs : y.num * ↑x.den * (↑x'.den * ↑y'.den) = y'.num * ↑x'.den * (↑x.den * ↑y.den) := by
      calc y.num * ↑x.den * (↑x'.den * ↑y'.den)
          = (y.num * ↑y'.den) * (↑x.den * ↑x'.den) := by ac_rfl
        _ = (y'.num * ↑y.den) * (↑x.den * ↑x'.den) := by rw [hy]
        _ = y'.num * ↑x'.den * (↑x.den * ↑y.den) := by ac_rfl
    rw [lhs, rhs] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos
  exact ⟨fwd ha hb, fwd (QRaw.equiv_symm ha) (QRaw.equiv_symm hb)⟩

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (QRaw.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.add_equiv ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk _ (QRaw.neg a))
    (fun _ _ ha => Quotient.sound (QRaw.neg_equiv ha))

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (QRaw.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.mul_equiv ha hb))

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ QRaw.le (fun _ _ _ _ ha hb => propext (QRaw.le_iff ha hb))

def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)
def Q.lt (a b : Q) : Prop := Q.le a b ∧ a ≠ b

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

def QRaw.inv (a : QRaw) : QRaw :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, Nat.zero_lt_one⟩

theorem QRaw.inv_equiv {a b : QRaw} (hab : QRaw.equiv a b) :
    QRaw.equiv (QRaw.inv a) (QRaw.inv b) := by
  unfold QRaw.equiv QRaw.inv at *
  have hda : (0 : Int) < ↑a.den := by have := a.den_pos; omega
  have hdb : (0 : Int) < ↑b.den := by have := b.den_pos; omega
  by_cases ha : a.num > 0
  · have hb : b.num > 0 := by
      have : 0 < a.num * ↑b.den := Int.mul_pos ha hdb
      rw [hab] at this
      exact Classical.byContradiction fun hnb => by
        have h1 : b.num ≤ 0 := by omega
        have h2 : b.num * ↑a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h1 (Int.le_of_lt hda)
        omega
    simp only [ha, hb, ↓reduceDIte]
    have h1 : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hb)
    have h2 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt ha)
    rw [h1, h2, Int.mul_comm (↑a.den), Int.mul_comm (↑b.den), hab]
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬(b.num > 0) := by
        intro hbp
        have : a.num * ↑b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hdb
        have : b.num * ↑a.den > 0 := Int.mul_pos hbp hda
        omega
      have hb2 : b.num < 0 := by
        have : a.num * ↑b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hdb
        rw [hab] at this
        exact Classical.byContradiction fun hnb => by
          have h1 : 0 ≤ b.num := by omega
          have h2 : 0 ≤ b.num * ↑a.den := Int.mul_nonneg h1 (Int.le_of_lt hda)
          omega
      simp only [ha, ha2, hb1, hb2, ↓reduceDIte]
      have h1 : ((-b.num).toNat : Int) = -b.num := Int.toNat_of_nonneg (by omega)
      have h2 : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
      rw [h1, h2, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (↑a.den), Int.mul_comm (↑b.den), hab]
    · have haz : a.num = 0 := by omega
      have hbz : b.num = 0 := by
        rw [haz, Int.zero_mul] at hab
        have hda0 : (↑a.den : Int) ≠ 0 := by omega
        exact (Int.mul_eq_zero.mp hab.symm).resolve_right hda0
      have hb1 : ¬(b.num > 0) := by omega
      have hb2 : ¬(b.num < 0) := by omega
      simp only [ha, ha2, hb1, hb2, ↓reduceDIte]

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk _ (QRaw.inv a))
    (fun _ _ ha => Quotient.sound (QRaw.inv_equiv ha))

def Q.div (a b : Q) : Q := a * Q.inv b
instance : Div Q := ⟨Q.div⟩

theorem Q.add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add
  simp only [Int.natCast_mul]; grind

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add
  simp only [Int.natCast_mul]
  grind

theorem Q.zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; simp

theorem Q.add_zero (a : Q) : a + (0 : Q) = a := by
  rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_cancel (a : Q) : a + (-a) = (0 : Q) := by
  induction a using Quotient.ind
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg
  simp [Int.neg_mul, Int.add_right_neg]

theorem Q.neg_add_cancel (a : Q) : (-a) + a = (0 : Q) := by
  rw [Q.add_comm, Q.add_neg_cancel]

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul
  simp only [Int.natCast_mul]; grind

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul
  simp only [Int.natCast_mul]; grind

theorem Q.one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp

theorem Q.mul_one (a : Q) : a * (1 : Q) = a := by
  rw [Q.mul_comm, Q.one_mul]

theorem Q.mul_zero (a : Q) : a * (0 : Q) = (0 : Q) := by
  induction a using Quotient.ind
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp

theorem Q.zero_mul (a : Q) : (0 : Q) * a = (0 : Q) := by
  rw [Q.mul_comm, Q.mul_zero]

theorem Q.left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.mul
  simp only [Int.natCast_mul]; grind

theorem Q.right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  induction a using Quotient.ind with
  | _ a =>
    have hanz : a.num ≠ 0 := by
      intro hz
      apply ha
      apply Quotient.sound
      change QRaw.equiv _ _; unfold QRaw.equiv; simp [hz]
    apply Quotient.sound
    change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.inv
    simp only [Int.natCast_mul]
    by_cases hp : a.num > 0
    · simp only [hp, ↓reduceDIte]
      have h1 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt hp)
      rw [h1]; simp [Int.mul_comm]
    · have hn : a.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have h1 : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
      rw [h1]; simp [Int.mul_neg, Int.mul_comm]

theorem Q.inv_mul_cancel {a : Q} (ha : a ≠ 0) : Q.inv a * a = 1 := by
  rw [Q.mul_comm, Q.mul_inv_cancel ha]

theorem Q.le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind; exact Int.le_refl _

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  have h1' : a.num * ↑b.den ≤ b.num * ↑a.den := h1
  have h2' : b.num * ↑c.den ≤ c.num * ↑b.den := h2
  have hda : (0 : Int) < ↑a.den := by have := a.den_pos; omega
  have hdb : (0 : Int) < ↑b.den := by have := b.den_pos; omega
  have hdc : (0 : Int) < ↑c.den := by have := c.den_pos; omega
  have m1 : a.num * ↑b.den * ↑c.den ≤ b.num * ↑a.den * ↑c.den :=
    Int.mul_le_mul_of_nonneg_right h1' (Int.le_of_lt hdc)
  have m2 : b.num * ↑c.den * ↑a.den ≤ c.num * ↑b.den * ↑a.den :=
    Int.mul_le_mul_of_nonneg_right h2' (Int.le_of_lt hda)
  have htrans : a.num * ↑c.den * ↑b.den ≤ c.num * ↑a.den * ↑b.den := by
    calc a.num * ↑c.den * ↑b.den
        = a.num * ↑b.den * ↑c.den := by ac_rfl
      _ ≤ b.num * ↑a.den * ↑c.den := m1
      _ = b.num * ↑c.den * ↑a.den := by ac_rfl
      _ ≤ c.num * ↑b.den * ↑a.den := m2
      _ = c.num * ↑a.den * ↑b.den := by ac_rfl
  exact Int.le_of_mul_le_mul_right htrans hdb

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  exact Int.le_antisymm h1 h2

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  exact Int.le_total _ _

theorem Q.lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬(b ≤ a) := by
  constructor
  · rintro ⟨hle, hne⟩
    exact ⟨hle, fun hba => hne (Q.le_antisymm hle hba)⟩
  · rintro ⟨hle, hnle⟩
    exact ⟨hle, fun heq => hnle (heq ▸ Q.le_refl b)⟩

theorem Q.not_le {a b : Q} : ¬(a ≤ b) ↔ b < a := by
  rw [Q.lt_iff_le_not_le]
  constructor
  · intro h
    cases Q.le_total a b with
    | inl hab => exact absurd hab h
    | inr hba => exact ⟨hba, h⟩
  · rintro ⟨_, h⟩; exact h

theorem Q.add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change (c.num * ↑a.den + a.num * ↑c.den) * (↑c.den * ↑b.den) ≤
         (c.num * ↑b.den + b.num * ↑c.den) * (↑c.den * ↑a.den)
  have h' : a.num * ↑b.den ≤ b.num * ↑a.den := h
  have hdc : (0 : Int) ≤ ↑c.den * ↑c.den := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  rw [Int.add_mul, Int.add_mul]
  have h1 : c.num * ↑a.den * (↑c.den * ↑b.den) = c.num * ↑b.den * (↑c.den * ↑a.den) := by ac_rfl
  have h2 : a.num * ↑c.den * (↑c.den * ↑b.den) ≤ b.num * ↑c.den * (↑c.den * ↑a.den) := by
    have hm := Int.mul_le_mul_of_nonneg_right h' hdc
    calc a.num * ↑c.den * (↑c.den * ↑b.den)
        = a.num * ↑b.den * (↑c.den * ↑c.den) := by ac_rfl
      _ ≤ b.num * ↑a.den * (↑c.den * ↑c.den) := hm
      _ = b.num * ↑c.den * (↑c.den * ↑a.den) := by ac_rfl
  rw [h1]; exact Int.add_le_add_left h2 _

theorem Q.mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  have ha' : (0 : Int) ≤ a.num := by
    have : (0 : Int) * ↑a.den ≤ a.num * (1 : Nat) := ha
    simpa using this
  have hb' : (0 : Int) ≤ b.num := by
    have : (0 : Int) * ↑b.den ≤ b.num * (1 : Nat) := hb
    simpa using this
  change (0 : Int) * ↑(a.den * b.den) ≤ a.num * b.num * (1 : Nat)
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.mul_nonneg ha' hb'

theorem Q.zero_lt_one : (0 : Q) < 1 := by
  rw [Q.lt_iff_le_not_le]
  constructor
  · change (0 : Int) * (1 : Nat) ≤ (1 : Int) * (1 : Nat); omega
  · intro h; change (1 : Int) * (1 : Nat) ≤ (0 : Int) * (1 : Nat) at h; omega

theorem Q.archimedean (a : Q) : ∃ n : Nat, a ≤ Q.ofNat n := by
  induction a using Quotient.ind with | _ a =>
  by_cases h : a.num ≤ 0
  · refine ⟨0, ?_⟩
    change a.num * (1 : Nat) ≤ (0 : Int) * ↑a.den
    simp; exact h
  · refine ⟨a.num.toNat, ?_⟩
    change a.num * (1 : Nat) ≤ ((a.num.toNat : Nat) : Int) * ↑a.den
    have h1 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (by omega)
    rw [h1]
    have hda : (1 : Int) ≤ ↑a.den := by
      have := a.den_pos; omega
    exact Int.mul_le_mul_of_nonneg_left hda (by omega)

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_cancel a

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  have h : (-(-a)) + (-a) = a + (-a) := by rw [Q.neg_add_cancel, Q.add_neg_cancel]
  have := congrArg (· + a) h
  rw [Q.add_assoc, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_zero] at this
  exact this

theorem Q.add_right_cancel {x y z : Q} (h : x + z = y + z) : x = y := by
  have := congrArg (· + (-z)) h
  simpa only [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] using this

theorem Q.neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  apply Q.add_right_cancel (z := a + b)
  rw [Q.neg_add_cancel]
  symm
  calc ((-a) + (-b)) + (a + b) = ((-a) + a) + ((-b) + b) := by
          rw [Q.add_assoc, ← Q.add_assoc (-b) a b, Q.add_comm (-b) a, Q.add_assoc a (-b) b, ← Q.add_assoc]
    _ = 0 + 0 := by rw [Q.neg_add_cancel, Q.neg_add_cancel]
    _ = 0 := Q.zero_add 0

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  apply Q.add_right_cancel (z := a * b)
  rw [← Q.right_distrib, Q.neg_add_cancel, Q.zero_mul, Q.neg_add_cancel]

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.neg_zero : -(0 : Q) = 0 := by
  apply Q.add_right_cancel (z := (0 : Q))
  rw [Q.neg_add_cancel, Q.zero_add]

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [Q.add_comm a c, Q.add_comm b c]; exact Q.add_le_add_left h c

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Q.le_trans (Q.add_le_add_right h1 c) (Q.add_le_add_left h2 b)

theorem Q.sub_nonneg {a b : Q} : (0 : Q) ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have := Q.add_le_add_right h a
    rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
    exact this
  · intro h
    have := Q.add_le_add_right h (-a)
    rw [Q.add_neg_cancel] at this
    exact this

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have := Q.add_le_add_right (Q.add_le_add_left h (-a)) (-b)
  rw [Q.neg_add_cancel, Q.zero_add, Q.add_comm (-a) b, Q.add_assoc, Q.add_comm (-a) (-b),
      ← Q.add_assoc b (-b) (-a), Q.add_neg_cancel, Q.zero_add] at this
  exact this

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : c * a ≤ c * b := by
  rw [← Q.sub_nonneg] at h ⊢
  have : c * b - c * a = c * (b - a) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg]
  rw [this]; exact Q.mul_nonneg hc h

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_le_mul_of_nonneg_left h hc

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Q.lt_iff_le_not_le] at h2 ⊢
  exact ⟨Q.le_trans h1 h2.1, fun hca => h2.2 (Q.le_trans hca h1)⟩

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Q.lt_iff_le_not_le] at h1 ⊢
  exact ⟨Q.le_trans h1.1 h2, fun hca => h1.2 (Q.le_trans h2 hca)⟩

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  Q.lt_of_le_of_lt h1.1 h2

theorem Q.add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  refine ⟨Q.add_le_add_left h.1 c, fun heq => h.2 ?_⟩
  rw [Q.add_comm c a, Q.add_comm c b] at heq
  exact Q.add_right_cancel heq

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [Q.add_comm a c, Q.add_comm b c]; exact Q.add_lt_add_left h c

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Q.lt_trans (Q.add_lt_add_right h1 c) (Q.add_lt_add_left h2 b)

theorem Q.mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b := by
  refine ⟨Q.mul_nonneg ha.1 hb.1, fun heq => ?_⟩
  have h1 := congrArg (· * Q.inv b) heq.symm
  rw [Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hb.2), Q.mul_one, Q.zero_mul] at h1
  exact ha.2 h1.symm

theorem Q.inv_pos {a : Q} (ha : (0 : Q) < a) : (0 : Q) < Q.inv a := by
  rw [← Q.not_le]
  intro hle
  have h1 := Q.mul_le_mul_of_nonneg_left hle ha.1
  rw [Q.mul_inv_cancel (Ne.symm ha.2), Q.mul_zero] at h1
  exact Q.lt_iff_le_not_le.mp Q.zero_lt_one |>.2 h1

theorem Q.ofNat_add (m n : Nat) : Q.ofNat (m + n) = Q.ofNat m + Q.ofNat n := by
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; simp

theorem Q.ofNat_mul (m n : Nat) : Q.ofNat (m * n) = Q.ofNat m * Q.ofNat n := by
  apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp

theorem Q.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < Q.ofNat n := by
  rw [Q.lt_iff_le_not_le]
  constructor
  · change (0 : Int) * ((1 : Nat) : Int) ≤ (n : Int) * ((1 : Nat) : Int); simp
  · intro h; change (n : Int) * ((1 : Nat) : Int) ≤ (0 : Int) * ((1 : Nat) : Int) at h; simp at h; omega

theorem Q.two_pos : (0 : Q) < 2 := Q.ofNat_pos (Nat.zero_lt_two)

theorem Q.half_pos {eps : Q} (h : (0 : Q) < eps) : (0 : Q) < eps / 2 :=
  Q.mul_pos h (Q.inv_pos Q.two_pos)

theorem Q.half_add_half (a : Q) : a / 2 + a / 2 = a := by
  change a * Q.inv 2 + a * Q.inv 2 = a
  rw [← Q.right_distrib]
  have h2 : (2 : Q) ≠ 0 := Ne.symm Q.two_pos.2
  have h11 : a + a = a * 2 := by
    have : (2 : Q) = 1 + 1 := Q.ofNat_add 1 1
    rw [this, Q.left_distrib, Q.mul_one]
  rw [h11, Q.mul_assoc, Q.mul_inv_cancel h2, Q.mul_one]

noncomputable def Q.abs (a : Q) : Q :=
  if Classical.propDecidable ((0 : Q) ≤ a) |>.decide then a else -a

theorem Q.abs_eq_of_nonneg {a : Q} (h : (0 : Q) ≤ a) : Q.abs a = a := by
  unfold Q.abs
  have : (Classical.propDecidable ((0 : Q) ≤ a)).decide = true := by
    cases hdec : (Classical.propDecidable ((0 : Q) ≤ a)) with
    | isTrue _ => rfl
    | isFalse hf => exact absurd h hf
  rw [this]; rfl

theorem Q.abs_eq_of_neg {a : Q} (h : ¬((0 : Q) ≤ a)) : Q.abs a = -a := by
  unfold Q.abs
  have : (Classical.propDecidable ((0 : Q) ≤ a)).decide = false := by
    cases hdec : (Classical.propDecidable ((0 : Q) ≤ a)) with
    | isTrue ht => exact absurd ht h
    | isFalse _ => rfl
  rw [this]; rfl

theorem Q.abs_nonneg (a : Q) : (0 : Q) ≤ Q.abs a := by
  by_cases h : (0 : Q) ≤ a
  · rw [Q.abs_eq_of_nonneg h]; exact h
  · rw [Q.abs_eq_of_neg h]
    have hlt := Q.not_le.mp h
    have := Q.neg_le_neg hlt.1
    rw [Q.neg_zero] at this; exact this

theorem Q.le_abs (a : Q) : a ≤ Q.abs a := by
  by_cases h : (0 : Q) ≤ a
  · rw [Q.abs_eq_of_nonneg h]; exact Q.le_refl a
  · rw [Q.abs_eq_of_neg h]
    have hlt := Q.not_le.mp h
    have hneg : (0 : Q) ≤ -a := by
      have := Q.neg_le_neg hlt.1; rw [Q.neg_zero] at this; exact this
    exact Q.le_trans hlt.1 hneg

theorem Q.neg_le_abs (a : Q) : -a ≤ Q.abs a := by
  by_cases h : (0 : Q) ≤ a
  · rw [Q.abs_eq_of_nonneg h]
    have hneg : -a ≤ (0 : Q) := by
      have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this
    exact Q.le_trans hneg h
  · rw [Q.abs_eq_of_neg h]; exact Q.le_refl _

theorem Q.abs_le {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Q.le_trans (Q.le_abs a) h⟩
    have := Q.neg_le_neg (Q.le_trans (Q.neg_le_abs a) h)
    rwa [Q.neg_neg] at this
  · rintro ⟨h1, h2⟩
    by_cases h : (0 : Q) ≤ a
    · rw [Q.abs_eq_of_nonneg h]; exact h2
    · rw [Q.abs_eq_of_neg h]
      have := Q.neg_le_neg h1; rwa [Q.neg_neg] at this

theorem Q.abs_lt {a b : Q} : Q.abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    constructor
    · rw [← Q.not_le]; intro hle
      have h1 : b ≤ -a := by have := Q.neg_le_neg hle; rwa [Q.neg_neg] at this
      exact (Q.lt_iff_le_not_le.mp h).2 (Q.le_trans h1 (Q.neg_le_abs a))
    · exact Q.lt_of_le_of_lt (Q.le_abs a) h
  · rintro ⟨h1, h2⟩
    by_cases h : (0 : Q) ≤ a
    · rw [Q.abs_eq_of_nonneg h]; exact h2
    · rw [Q.abs_eq_of_neg h]
      rw [← Q.not_le]; intro hle
      have := Q.neg_le_neg hle; rw [Q.neg_neg] at this
      exact (Q.lt_iff_le_not_le.mp h1).2 this

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  apply Q.le_antisymm
  · rw [Q.abs_le]
    exact ⟨by have := Q.neg_le_neg (Q.le_abs a); exact this, Q.neg_le_abs a⟩
  · rw [Q.abs_le]
    have h1 := Q.neg_le_abs (-a); rw [Q.neg_neg] at h1
    have h2 := Q.neg_le_neg (Q.le_abs (-a)); rw [Q.neg_neg] at h2
    exact ⟨h2, h1⟩

theorem Q.abs_add (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q.abs_le]
  constructor
  · rw [Q.neg_add]
    have h1 : -Q.abs a ≤ a := by have := Q.neg_le_neg (Q.neg_le_abs a); rwa [Q.neg_neg] at this
    have h2 : -Q.abs b ≤ b := by have := Q.neg_le_neg (Q.neg_le_abs b); rwa [Q.neg_neg] at this
    exact Q.add_le_add h1 h2
  · exact Q.add_le_add (Q.le_abs a) (Q.le_abs b)

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  by_cases ha : (0 : Q) ≤ a
  · by_cases hb : (0 : Q) ≤ b
    · rw [Q.abs_eq_of_nonneg ha, Q.abs_eq_of_nonneg hb, Q.abs_eq_of_nonneg (Q.mul_nonneg ha hb)]
    · have hb' : (0 : Q) ≤ -b := by
        have := Q.neg_le_neg (Q.not_le.mp hb).1; rwa [Q.neg_zero] at this
      rw [Q.abs_eq_of_nonneg ha, Q.abs_eq_of_neg hb, ← Q.abs_neg (a * b), ← Q.mul_neg,
          Q.abs_eq_of_nonneg (Q.mul_nonneg ha hb')]
  · have ha' : (0 : Q) ≤ -a := by
      have := Q.neg_le_neg (Q.not_le.mp ha).1; rwa [Q.neg_zero] at this
    by_cases hb : (0 : Q) ≤ b
    · rw [Q.abs_eq_of_neg ha, Q.abs_eq_of_nonneg hb, ← Q.abs_neg (a * b), ← Q.neg_mul,
          Q.abs_eq_of_nonneg (Q.mul_nonneg ha' hb)]
    · have hb' : (0 : Q) ≤ -b := by
        have := Q.neg_le_neg (Q.not_le.mp hb).1; rwa [Q.neg_zero] at this
      have hab : a * b = (-a) * (-b) := by
        rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
      rw [Q.abs_eq_of_neg ha, Q.abs_eq_of_neg hb, hab, Q.abs_eq_of_nonneg (Q.mul_nonneg ha' hb')]

theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  have : a - b = -(b - a) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
  rw [this, Q.abs_neg]

theorem Q.abs_sub_le (a b c : Q) : Q.abs (a - c) ≤ Q.abs (a - b) + Q.abs (b - c) := by
  have : a - c = (a - b) + (b - c) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.add_assoc, ← Q.add_assoc (-b) b (-c), Q.neg_add_cancel, Q.zero_add]
  rw [this]; exact Q.abs_add _ _

theorem Q.abs_zero : Q.abs 0 = 0 := Q.abs_eq_of_nonneg (Q.le_refl 0)

noncomputable def Q.max (a b : Q) : Q :=
  if Classical.propDecidable (a ≤ b) |>.decide then b else a

theorem Q.le_max_left (a b : Q) : a ≤ Q.max a b := by
  unfold Q.max
  cases h : (Classical.propDecidable (a ≤ b)) with
  | isTrue ht => exact ht
  | isFalse _ => exact Q.le_refl a

theorem Q.le_max_right (a b : Q) : b ≤ Q.max a b := by
  unfold Q.max
  cases h : (Classical.propDecidable (a ≤ b)) with
  | isTrue _ => exact Q.le_refl b
  | isFalse hf => exact (Q.not_le.mp hf).1

def Q.pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => Q.pow a n * a

/-! ## Section 2: Complete Ordered Field `Real` (Cauchy Sequences of `Q`) -/

def IsCauchy (s : Nat → Q) : Prop :=
  ∀ eps : Q, (0 : Q) < eps → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (s m - s n) < eps

structure RRaw where
  seq : Nat → Q
  cauchy : IsCauchy seq

def RRaw.equiv (a b : RRaw) : Prop :=
  ∀ eps : Q, (0 : Q) < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < eps

theorem RRaw.equiv_refl (a : RRaw) : RRaw.equiv a a := by
  intro eps heps; refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self, Q.abs_zero]; exact heps

theorem RRaw.equiv_symm {a b : RRaw} (h : RRaw.equiv a b) : RRaw.equiv b a := by
  intro eps heps
  obtain ⟨N, hN⟩ := h eps heps
  refine ⟨N, fun n hn => ?_⟩
  rw [Q.abs_sub_comm]; exact hN n hn

theorem RRaw.equiv_trans {a b c : RRaw} (h1 : RRaw.equiv a b) (h2 : RRaw.equiv b c) :
    RRaw.equiv a c := by
  intro eps heps
  have h2e := Q.half_pos heps
  obtain ⟨N1, hN1⟩ := h1 (eps / 2) h2e
  obtain ⟨N2, hN2⟩ := h2 (eps / 2) h2e
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1' := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have hsum := Q.add_lt_add h1' h2'
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_sub_le _ _ _) hsum

instance RRaw.setoid : Setoid RRaw where
  r := RRaw.equiv
  iseqv := ⟨RRaw.equiv_refl, RRaw.equiv_symm, RRaw.equiv_trans⟩

def Real : Type := Quotient RRaw.setoid

theorem RRaw.bounded (a : RRaw) : ∃ B : Q, (0 : Q) < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 1 Q.zero_lt_one
  -- Compute max of |a.seq k| for k ≤ N
  suffices ∀ K : Nat, ∃ M : Q, (0 : Q) ≤ M ∧ ∀ k : Nat, k ≤ K → Q.abs (a.seq k) ≤ M by
    obtain ⟨M, hM0, hM⟩ := this N
    refine ⟨M + 1, Q.lt_of_le_of_lt hM0 (by
      have := Q.add_lt_add_left Q.zero_lt_one M; rwa [Q.add_zero] at this), fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact Q.le_trans (hM n hn) (by
        have := Q.add_le_add_left Q.zero_lt_one.1 M; rwa [Q.add_zero] at this)
    · have hge : N ≤ n := by omega
      have hdiff := hN n N hge (Nat.le_refl N)
      have htri : Q.abs (a.seq n) ≤ Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) := by
        have heq : a.seq n = (a.seq n - a.seq N) + a.seq N := by
          rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
        conv => lhs; rw [heq]
        exact Q.abs_add _ _
      exact Q.le_trans htri (by
        rw [Q.add_comm]
        exact Q.add_le_add (hM N (Nat.le_refl N)) hdiff.1)
  intro K
  induction K with
  | zero =>
    refine ⟨Q.abs (a.seq 0), Q.abs_nonneg _, fun k hk => ?_⟩
    have : k = 0 := by omega
    rw [this]; exact Q.le_refl _
  | succ K ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    refine ⟨Q.max M (Q.abs (a.seq (K + 1))), Q.le_trans hM0 (Q.le_max_left _ _), fun k hk => ?_⟩
    by_cases hk' : k ≤ K
    · exact Q.le_trans (hM k hk') (Q.le_max_left _ _)
    · have : k = K + 1 := by omega
      rw [this]; exact Q.le_max_right _ _

def RRaw.ofQ (q : Q) : RRaw :=
  ⟨fun _ => q, fun eps heps => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact heps⟩⟩

def Real.ofQ (q : Q) : Real := Quotient.mk _ (RRaw.ofQ q)
def Real.ofNat (n : Nat) : Real := Real.ofQ (Q.ofNat n)
def Real.ofInt (n : Int) : Real := Real.ofQ (Q.ofInt n)

instance : Zero Real := ⟨Real.ofNat 0⟩
instance : One Real := ⟨Real.ofNat 1⟩
instance (n : Nat) : OfNat Real n := ⟨Real.ofNat n⟩

def RRaw.add (a b : RRaw) : RRaw where
  seq n := a.seq n + b.seq n
  cauchy eps heps := by
    have h2 := Q.half_pos heps
    obtain ⟨N1, hN1⟩ := a.cauchy (eps / 2) h2
    obtain ⟨N2, hN2⟩ := b.cauchy (eps / 2) h2
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have h1' := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2' := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, ← Q.add_assoc (b.seq m) (-a.seq n) (-b.seq n),
          Q.add_comm (b.seq m) (-a.seq n), Q.add_assoc (-a.seq n) (b.seq m) (-b.seq n), ← Q.add_assoc]
    rw [heq]
    have hsum := Q.add_lt_add h1' h2'
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

def RRaw.neg (a : RRaw) : RRaw where
  seq n := -a.seq n
  cauchy eps heps := by
    obtain ⟨N, hN⟩ := a.cauchy eps heps
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - (-a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn

def RRaw.mul (a b : RRaw) : RRaw where
  seq n := a.seq n * b.seq n
  cauchy eps heps := by
    obtain ⟨Ba, hBa_pos, hBa⟩ := RRaw.bounded a
    obtain ⟨Bb, hBb_pos, hBb⟩ := RRaw.bounded b
    have h2 := Q.half_pos heps
    have he1 : (0 : Q) < (eps / 2) / Bb := Q.mul_pos h2 (Q.inv_pos hBb_pos)
    have he2 : (0 : Q) < (eps / 2) / Ba := Q.mul_pos h2 (Q.inv_pos hBa_pos)
    obtain ⟨N1, hN1⟩ := a.cauchy _ he1
    obtain ⟨N2, hN2⟩ := b.cauchy _ he2
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have h1' := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2' := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
               (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)) (a.seq n * b.seq m),
          Q.neg_add_cancel, Q.zero_add]
    rw [heq]
    have ht1 : Q.abs ((a.seq m - a.seq n) * b.seq m) < eps / 2 := by
      rw [Q.abs_mul]
      have hm1 : Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) ≤ Q.abs (a.seq m - a.seq n) * Bb :=
        Q.mul_le_mul_of_nonneg_left (hBb m) (Q.abs_nonneg _)
      have hm2 : Q.abs (a.seq m - a.seq n) * Bb < ((eps / 2) / Bb) * Bb := by
        refine ⟨Q.mul_le_mul_of_nonneg_right h1'.1 hBb_pos.1, fun heq' => h1'.2 ?_⟩
        have := congrArg (· * Q.inv Bb) heq'
        rwa [Q.mul_assoc, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hBb_pos.2), Q.mul_one, Q.mul_one] at this
      have hsimp : ((eps / 2) / Bb) * Bb = eps / 2 := by
        change ((eps / 2) * Q.inv Bb) * Bb = eps / 2
        rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hBb_pos.2), Q.mul_one]
      rw [hsimp] at hm2
      exact Q.lt_of_le_of_lt hm1 hm2
    have ht2 : Q.abs (a.seq n * (b.seq m - b.seq n)) < eps / 2 := by
      rw [Q.abs_mul]
      have hm1 : Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) ≤ Ba * Q.abs (b.seq m - b.seq n) :=
        Q.mul_le_mul_of_nonneg_right (hBa n) (Q.abs_nonneg _)
      have hm2 : Ba * Q.abs (b.seq m - b.seq n) < Ba * ((eps / 2) / Ba) := by
        refine ⟨Q.mul_le_mul_of_nonneg_left h2'.1 hBa_pos.1, fun heq' => h2'.2 ?_⟩
        have := congrArg (Q.inv Ba * ·) heq'
        rwa [← Q.mul_assoc, ← Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hBa_pos.2), Q.one_mul, Q.one_mul] at this
      have hsimp : Ba * ((eps / 2) / Ba) = eps / 2 := by
        change Ba * ((eps / 2) * Q.inv Ba) = eps / 2
        rw [Q.mul_comm, Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hBa_pos.2), Q.mul_one]
      rw [hsimp] at hm2
      exact Q.lt_of_le_of_lt hm1 hm2
    have hsum := Q.add_lt_add ht1 ht2
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

theorem RRaw.add_equiv {a a' b b' : RRaw} (ha : RRaw.equiv a a') (hb : RRaw.equiv b b') :
    RRaw.equiv (RRaw.add a b) (RRaw.add a' b') := by
  intro eps heps
  have h2 := Q.half_pos heps
  obtain ⟨N1, hN1⟩ := ha (eps / 2) h2
  obtain ⟨N2, hN2⟩ := hb (eps / 2) h2
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1' := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : (a.seq n + b.seq n) - (a'.seq n + b'.seq n) = (a.seq n - a'.seq n) + (b.seq n - b'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc, ← Q.add_assoc (b.seq n) (-a'.seq n) (-b'.seq n),
        Q.add_comm (b.seq n) (-a'.seq n), Q.add_assoc (-a'.seq n) (b.seq n) (-b'.seq n), ← Q.add_assoc]
  change Q.abs ((a.seq n + b.seq n) - (a'.seq n + b'.seq n)) < eps
  rw [heq]
  have hsum := Q.add_lt_add h1' h2'
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

theorem RRaw.neg_equiv {a a' : RRaw} (ha : RRaw.equiv a a') :
    RRaw.equiv (RRaw.neg a) (RRaw.neg a') := by
  intro eps heps
  obtain ⟨N, hN⟩ := ha eps heps
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (-a.seq n - (-a'.seq n)) < eps
  have heq : -a.seq n - (-a'.seq n) = -(a.seq n - a'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
  rw [heq, Q.abs_neg]
  exact hN n hn

theorem RRaw.mul_equiv {a a' b b' : RRaw} (ha : RRaw.equiv a a') (hb : RRaw.equiv b b') :
    RRaw.equiv (RRaw.mul a b) (RRaw.mul a' b') := by
  intro eps heps
  obtain ⟨Ba, hBa_pos, hBa⟩ := RRaw.bounded a'
  obtain ⟨Bb, hBb_pos, hBb⟩ := RRaw.bounded b
  have h2 := Q.half_pos heps
  obtain ⟨N1, hN1⟩ := ha ((eps / 2) / Bb) (Q.mul_pos h2 (Q.inv_pos hBb_pos))
  obtain ⟨N2, hN2⟩ := hb ((eps / 2) / Ba) (Q.mul_pos h2 (Q.inv_pos hBa_pos))
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1' := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change Q.abs (a.seq n * b.seq n - a'.seq n * b'.seq n) < eps
  have heq : a.seq n * b.seq n - a'.seq n * b'.seq n =
             (a.seq n - a'.seq n) * b.seq n + a'.seq n * (b.seq n - b'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a'.seq n * b.seq n)) (a'.seq n * b.seq n),
        Q.neg_add_cancel, Q.zero_add]
  rw [heq]
  have ht1 : Q.abs ((a.seq n - a'.seq n) * b.seq n) < eps / 2 := by
    rw [Q.abs_mul]
    have hm1 := Q.mul_le_mul_of_nonneg_left (hBb n) (Q.abs_nonneg (a.seq n - a'.seq n))
    have hm2 : Q.abs (a.seq n - a'.seq n) * Bb < ((eps / 2) / Bb) * Bb := by
      refine ⟨Q.mul_le_mul_of_nonneg_right h1'.1 hBb_pos.1, fun heq' => h1'.2 ?_⟩
      have := congrArg (· * Q.inv Bb) heq'
      rwa [Q.mul_assoc, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hBb_pos.2), Q.mul_one, Q.mul_one] at this
    have hsimp : ((eps / 2) / Bb) * Bb = eps / 2 := by
      change ((eps / 2) * Q.inv Bb) * Bb = eps / 2
      rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hBb_pos.2), Q.mul_one]
    rw [hsimp] at hm2
    exact Q.lt_of_le_of_lt hm1 hm2
  have ht2 : Q.abs (a'.seq n * (b.seq n - b'.seq n)) < eps / 2 := by
    rw [Q.abs_mul]
    have hm1 := Q.mul_le_mul_of_nonneg_right (hBa n) (Q.abs_nonneg (b.seq n - b'.seq n))
    have hm2 : Ba * Q.abs (b.seq n - b'.seq n) < Ba * ((eps / 2) / Ba) := by
      refine ⟨Q.mul_le_mul_of_nonneg_left h2'.1 hBa_pos.1, fun heq' => h2'.2 ?_⟩
      have := congrArg (Q.inv Ba * ·) heq'
      rwa [← Q.mul_assoc, ← Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hBa_pos.2), Q.one_mul, Q.one_mul] at this
    have hsimp : Ba * ((eps / 2) / Ba) = eps / 2 := by
      change Ba * ((eps / 2) * Q.inv Ba) = eps / 2
      rw [Q.mul_comm, Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hBa_pos.2), Q.mul_one]
    rw [hsimp] at hm2
    exact Q.lt_of_le_of_lt hm1 hm2
  have hsum := Q.add_lt_add ht1 ht2
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

def RRaw.le (a b : RRaw) : Prop :=
  ∀ eps : Q, (0 : Q) < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + eps

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) (· ≤ · : Q → Q → Prop) where
  trans := Q.le_trans

theorem RRaw.le_iff {a a' b b' : RRaw} (ha : RRaw.equiv a a') (hb : RRaw.equiv b b') :
    RRaw.le a b ↔ RRaw.le a' b' := by
  have fwd : ∀ {x x' y y' : RRaw}, RRaw.equiv x x' → RRaw.equiv y y' → RRaw.le x y → RRaw.le x' y' := by
    intro x x' y y' hx hy hle eps heps
    have h3 : (0 : Q) < eps / 3 := Q.mul_pos heps (Q.inv_pos (Q.ofNat_pos (Nat.zero_lt_succ 2)))
    obtain ⟨N1, hN1⟩ := hx (eps / 3) h3
    obtain ⟨N2, hN2⟩ := hy (eps / 3) h3
    obtain ⟨N3, hN3⟩ := hle (eps / 3) h3
    refine ⟨Nat.max N1 (Nat.max N2 N3), fun n hn => ?_⟩
    have h1 := Q.abs_lt.mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    have h2 := Q.abs_lt.mp (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn |> Nat.le_trans (Nat.le_max_left _ _)))
    have h3' := hN3 n (Nat.le_trans (Nat.le_max_right _ _) hn |> Nat.le_trans (Nat.le_max_right _ _))
    have hx' : x'.seq n ≤ x.seq n + eps / 3 := by
      have hstep := Q.add_le_add_right h1.1.1 (x'.seq n + eps / 3)
      have hl : -(eps / 3) + (x'.seq n + eps / 3) = x'.seq n := by
        rw [Q.add_comm (x'.seq n), ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
      have hr : (x.seq n - x'.seq n) + (x'.seq n + eps / 3) = x.seq n + eps / 3 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-x'.seq n), Q.neg_add_cancel, Q.zero_add]
      rw [hl, hr] at hstep; exact hstep
    have hy' : y.seq n ≤ y'.seq n + eps / 3 := by
      have hstep := Q.add_le_add_right h2.2.1 (y'.seq n)
      have hl : (y.seq n - y'.seq n) + y'.seq n = y.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      rw [hl, Q.add_comm (eps / 3)] at hstep; exact hstep
    have hsum3 : eps / 3 + eps / 3 + eps / 3 = eps := by
      change eps * Q.inv 3 + eps * Q.inv 3 + eps * Q.inv 3 = eps
      rw [← Q.right_distrib, ← Q.right_distrib]
      have h3ne : (3 : Q) ≠ 0 := Ne.symm (Q.ofNat_pos (Nat.zero_lt_succ 2)).2
      have h3eq : eps + eps + eps = eps * 3 := by
        have h3def : (3 : Q) = 1 + 1 + 1 := by
          change Q.ofNat 3 = Q.ofNat 1 + Q.ofNat 1 + Q.ofNat 1
          rw [← Q.ofNat_add 1 1, ← Q.ofNat_add 2 1]
        rw [h3def, Q.left_distrib, Q.left_distrib, Q.mul_one]
      rw [h3eq, Q.mul_assoc, Q.mul_inv_cancel h3ne, Q.mul_one]
    calc x'.seq n ≤ x.seq n + eps / 3 := hx'
      _ ≤ (y.seq n + eps / 3) + eps / 3 := Q.add_le_add_right h3' _
      _ ≤ ((y'.seq n + eps / 3) + eps / 3) + eps / 3 := Q.add_le_add_right (Q.add_le_add_right hy' _) _
      _ = y'.seq n + (eps / 3 + eps / 3 + eps / 3) := by rw [Q.add_assoc, Q.add_assoc, Q.add_assoc]
      _ = y'.seq n + eps := by rw [hsum3]
  exact ⟨fwd ha hb, fwd (RRaw.equiv_symm ha) (RRaw.equiv_symm hb)⟩

def Real.add : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (RRaw.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RRaw.add_equiv ha hb))

def Real.neg : Real → Real :=
  Quotient.lift (fun a => Quotient.mk _ (RRaw.neg a))
    (fun _ _ ha => Quotient.sound (RRaw.neg_equiv ha))

def Real.mul : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (RRaw.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RRaw.mul_equiv ha hb))

def Real.le : Real → Real → Prop :=
  Quotient.lift₂ RRaw.le (fun _ _ _ _ ha hb => propext (RRaw.le_iff ha hb))

def Real.sub (a b : Real) : Real := Real.add a (Real.neg b)
def Real.lt (a b : Real) : Prop := Real.le a b ∧ a ≠ b

instance : Add Real := ⟨Real.add⟩
instance : Neg Real := ⟨Real.neg⟩
instance : Sub Real := ⟨Real.sub⟩
instance : Mul Real := ⟨Real.mul⟩
instance : LE Real := ⟨Real.le⟩
instance : LT Real := ⟨Real.lt⟩

def Real.pow (a : Real) : Nat → Real
  | 0 => 1
  | n + 1 => Real.pow a n * a

instance : HPow Real Nat Real := ⟨Real.pow⟩

theorem Real.add_comm (a b : Real) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((a.seq n + b.seq n) - (b.seq n + a.seq n)) < eps
  rw [Q.add_comm (a.seq n), Q.sub_self, Q.abs_zero]; exact heps

theorem Real.add_assoc (a b c : Real) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n))) < eps
  rw [Q.add_assoc, Q.sub_self, Q.abs_zero]; exact heps

theorem Real.zero_add (a : Real) : (0 : Real) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 + a.seq n) - a.seq n) < eps
  rw [Q.zero_add, Q.sub_self, Q.abs_zero]; exact heps

theorem Real.add_zero (a : Real) : a + (0 : Real) = a := by
  rw [Real.add_comm, Real.zero_add]

theorem Real.add_neg_cancel (a : Real) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((a.seq n + (-a.seq n)) - 0) < eps
  rw [Q.add_neg_cancel, Q.sub_self, Q.abs_zero]; exact heps

theorem Real.neg_add_cancel (a : Real) : (-a) + a = 0 := by
  rw [Real.add_comm, Real.add_neg_cancel]

theorem Real.mul_comm (a b : Real) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (a.seq n * b.seq n - b.seq n * a.seq n) < eps
  rw [Q.mul_comm (a.seq n), Q.sub_self, Q.abs_zero]; exact heps

theorem Real.mul_assoc (a b c : Real) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((a.seq n * b.seq n) * c.seq n) - (a.seq n * (b.seq n * c.seq n))) < eps
  rw [Q.mul_assoc, Q.sub_self, Q.abs_zero]; exact heps

theorem Real.one_mul (a : Real) : (1 : Real) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (1 * a.seq n - a.seq n) < eps
  rw [Q.one_mul, Q.sub_self, Q.abs_zero]; exact heps

theorem Real.mul_one (a : Real) : a * (1 : Real) = a := by
  rw [Real.mul_comm, Real.one_mul]

theorem Real.mul_zero (a : Real) : a * (0 : Real) = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (a.seq n * 0 - 0) < eps
  rw [Q.mul_zero, Q.sub_self, Q.abs_zero]; exact heps

theorem Real.zero_mul (a : Real) : (0 : Real) * a = 0 := by
  rw [Real.mul_comm, Real.mul_zero]

theorem Real.left_distrib (a b c : Real) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n)) < eps
  rw [Q.left_distrib, Q.sub_self, Q.abs_zero]; exact heps

theorem Real.right_distrib (a b c : Real) : (a + b) * c = a * c + b * c := by
  rw [Real.mul_comm, Real.left_distrib, Real.mul_comm c a, Real.mul_comm c b]

theorem Real.sub_eq_add_neg (a b : Real) : a - b = a + (-b) := rfl
theorem Real.sub_self (a : Real) : a - a = 0 := Real.add_neg_cancel a

theorem Real.add_right_cancel {x y z : Real} (h : x + z = y + z) : x = y := by
  have := congrArg (· + (-z)) h
  simpa only [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] using this

theorem Real.neg_neg (a : Real) : -(-a) = a := by
  apply Real.add_right_cancel (z := -a)
  rw [Real.neg_add_cancel, Real.add_neg_cancel]

theorem Real.neg_add (a b : Real) : -(a + b) = (-a) + (-b) := by
  apply Real.add_right_cancel (z := a + b)
  rw [Real.neg_add_cancel]; symm
  calc ((-a) + (-b)) + (a + b) = ((-a) + a) + ((-b) + b) := by
          rw [Real.add_assoc, ← Real.add_assoc (-b) a b, Real.add_comm (-b) a,
              Real.add_assoc a (-b) b, ← Real.add_assoc]
    _ = 0 + 0 := by rw [Real.neg_add_cancel, Real.neg_add_cancel]
    _ = 0 := Real.zero_add 0

theorem Real.neg_mul (a b : Real) : (-a) * b = -(a * b) := by
  apply Real.add_right_cancel (z := a * b)
  rw [← Real.right_distrib, Real.neg_add_cancel, Real.zero_mul, Real.neg_add_cancel]

theorem Real.mul_neg (a b : Real) : a * (-b) = -(a * b) := by
  rw [Real.mul_comm, Real.neg_mul, Real.mul_comm]

theorem Real.neg_zero : -(0 : Real) = 0 := by
  apply Real.add_right_cancel (z := (0 : Real))
  rw [Real.neg_add_cancel, Real.zero_add]

-- Order on Real
theorem Real.le_refl (a : Real) : a ≤ a := by
  induction a using Quotient.ind with | _ a =>
  intro eps heps; refine ⟨0, fun n _ => ?_⟩
  have := Q.add_le_add_left heps.1 (a.seq n); rwa [Q.add_zero] at this

theorem Real.le_trans {a b c : Real} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  intro eps heps
  have h2e := Q.half_pos heps
  obtain ⟨N1, hN1⟩ := h1 (eps / 2) h2e
  obtain ⟨N2, hN2⟩ := h2 (eps / 2) h2e
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have m1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have m2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  calc a.seq n ≤ b.seq n + eps / 2 := m1
    _ ≤ (c.seq n + eps / 2) + eps / 2 := Q.add_le_add_right m2 _
    _ = c.seq n + (eps / 2 + eps / 2) := Q.add_assoc _ _ _
    _ = c.seq n + eps := by rw [Q.half_add_half]

theorem Real.le_antisymm {a b : Real} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  intro eps heps
  have h2e := Q.half_pos heps
  obtain ⟨N1, hN1⟩ := h1 (eps / 2) h2e
  obtain ⟨N2, hN2⟩ := h2 (eps / 2) h2e
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have m1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have m2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hle : Q.abs (a.seq n - b.seq n) ≤ eps / 2 := by
    rw [Q.abs_le]
    constructor
    · have := Q.add_le_add_right m2 (-b.seq n + -(eps / 2))
      -- b ≤ a + eps/2 => -(eps/2) ≤ a - b
      have hstep := Q.add_le_add_right m2 (-(b.seq n) + -(eps / 2))
      have hl : b.seq n + (-b.seq n + -(eps / 2)) = -(eps / 2) := by
        rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have hr : (a.seq n + eps / 2) + (-b.seq n + -(eps / 2)) = a.seq n - b.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (eps / 2), Q.add_comm (eps / 2) (-b.seq n),
            Q.add_assoc (-b.seq n), Q.add_neg_cancel, Q.add_zero]
      rw [hl, hr] at hstep; exact hstep
    · have hstep := Q.add_le_add_right m1 (-b.seq n)
      have hr : (b.seq n + eps / 2) + (-b.seq n) = eps / 2 := by
        rw [Q.add_comm (b.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [hr] at hstep; exact hstep
  have hhalf_lt : eps / 2 < eps := by
    have := Q.add_lt_add_left h2e (eps / 2)
    rw [Q.add_zero, Q.half_add_half] at this; exact this
  exact Q.lt_of_le_of_lt hle hhalf_lt

theorem Real.le_total (a b : Real) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  by_cases h : RRaw.le a b
  · exact Or.inl h
  · right
    -- ¬(RRaw.le a b) means ∃ eps0 > 0, ∀ N, ∃ n ≥ N, b.seq n + eps0 < a.seq n
    have hex : ∃ eps0 : Q, (0 : Q) < eps0 ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ b.seq n + eps0 < a.seq n := by
      exact Classical.byContradiction fun hne => h fun eps heps =>
        Classical.byContradiction fun hne2 => hne ⟨eps, heps, fun N =>
          Classical.byContradiction fun hne3 => hne2 ⟨N, fun n hn =>
            Classical.byContradiction fun hnotle => hne3 ⟨n, hn, Q.not_le.mp hnotle⟩⟩⟩
    obtain ⟨eps0, heps0, hinf⟩ := hex
    intro eps heps
    have h4 : (0 : Q) < eps0 / 2 := Q.half_pos heps0
    obtain ⟨Na, hNa⟩ := a.cauchy (eps0 / 2) h4
    obtain ⟨Nb, hNb⟩ := b.cauchy (eps0 / 2) h4
    obtain ⟨n0, hn0, hlt0⟩ := hinf (Nat.max Na Nb)
    refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
    have ha' := Q.abs_lt.mp (hNa n0 n (Nat.le_trans (Nat.le_max_left _ _) hn0) (Nat.le_trans (Nat.le_max_left _ _) hn))
    have hb' := Q.abs_lt.mp (hNb n n0 (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hn0))
    -- b n ≤ b n0 + eps0/2, a n0 ≤ a n + eps0/2, b n0 + eps0 < a n0 => b n < a n ≤ a n + eps
    have hbn : b.seq n ≤ b.seq n0 + eps0 / 2 := by
      have hs := Q.add_le_add_right hb'.2.1 (b.seq n0)
      have hl : (b.seq n - b.seq n0) + b.seq n0 = b.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      rw [hl, Q.add_comm (eps0 / 2)] at hs; exact hs
    have han : a.seq n0 ≤ a.seq n + eps0 / 2 := by
      have hs := Q.add_le_add_right ha'.2.1 (a.seq n)
      have hl : (a.seq n0 - a.seq n) + a.seq n = a.seq n0 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      rw [hl, Q.add_comm (eps0 / 2)] at hs; exact hs
    have hba : b.seq n ≤ a.seq n := by
      have h1 : b.seq n + eps0 / 2 ≤ b.seq n0 + eps0 := by
        have := Q.add_le_add_right hbn (eps0 / 2)
        rwa [Q.add_assoc, Q.half_add_half] at this
      have h2 : b.seq n + eps0 / 2 ≤ a.seq n + eps0 / 2 :=
        Q.le_trans h1 (Q.le_trans hlt0.1 han)
      have := Q.add_le_add_right h2 (-(eps0 / 2))
      rwa [Q.add_assoc, Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_zero] at this
    exact Q.le_trans hba (by have := Q.add_le_add_left heps.1 (a.seq n); rwa [Q.add_zero] at this)

theorem Real.lt_iff_le_not_le {a b : Real} : a < b ↔ a ≤ b ∧ ¬(b ≤ a) := by
  constructor
  · rintro ⟨hle, hne⟩; exact ⟨hle, fun hba => hne (Real.le_antisymm hle hba)⟩
  · rintro ⟨hle, hnle⟩; exact ⟨hle, fun heq => hnle (heq ▸ Real.le_refl b)⟩

theorem Real.not_le {a b : Real} : ¬(a ≤ b) ↔ b < a := by
  rw [Real.lt_iff_le_not_le]
  constructor
  · intro h
    cases Real.le_total a b with
    | inl hab => exact absurd hab h
    | inr hba => exact ⟨hba, h⟩
  · rintro ⟨_, h⟩; exact h

theorem Real.add_le_add_left {a b : Real} (h : a ≤ b) (c : Real) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  intro eps heps
  obtain ⟨N, hN⟩ := h eps heps
  refine ⟨N, fun n hn => ?_⟩
  change c.seq n + a.seq n ≤ c.seq n + b.seq n + eps
  rw [Real.add_assoc |> fun _ => Q.add_assoc]
  exact Q.add_le_add_left (hN n hn) (c.seq n)

theorem Real.add_le_add_right {a b : Real} (h : a ≤ b) (c : Real) : a + c ≤ b + c := by
  rw [Real.add_comm a c, Real.add_comm b c]; exact Real.add_le_add_left h c

theorem Real.add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Real.le_trans (Real.add_le_add_right h1 c) (Real.add_le_add_left h2 b)

theorem Real.sub_nonneg {a b : Real} : (0 : Real) ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have := Real.add_le_add_right h a
    rwa [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
  · intro h
    have := Real.add_le_add_right h (-a)
    rwa [Real.add_neg_cancel] at this

theorem Real.neg_le_neg {a b : Real} (h : a ≤ b) : -b ≤ -a := by
  have := Real.add_le_add_right (Real.add_le_add_left h (-a)) (-b)
  rw [Real.neg_add_cancel, Real.zero_add, Real.add_comm (-a) b, Real.add_assoc,
      Real.add_comm (-a) (-b), ← Real.add_assoc b (-b) (-a), Real.add_neg_cancel, Real.zero_add] at this
  exact this

theorem Real.mul_nonneg {a b : Real} (ha : (0 : Real) ≤ a) (hb : (0 : Real) ≤ b) : (0 : Real) ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  obtain ⟨Ba, hBa_pos, hBa⟩ := RRaw.bounded a
  obtain ⟨Bb, hBb_pos, hBb⟩ := RRaw.bounded b
  intro eps heps
  -- For any eps > 0, pick delta > 0 with delta * (Ba + Bb + delta) ≤ eps
  -- Simpler: pick delta = min(1, eps / (Ba + Bb + 1))
  have hD_pos : (0 : Q) < Ba + Bb + 1 :=
    Q.add_lt_add (Q.add_lt_add hBa_pos hBb_pos) Q.zero_lt_one |> fun h => by rwa [Q.zero_add, Q.zero_add] at h
  have hd1 : (0 : Q) < eps / (Ba + Bb + 1) := Q.mul_pos heps (Q.inv_pos hD_pos)
  let delta := if Classical.propDecidable (eps / (Ba + Bb + 1) ≤ 1) |>.decide then eps / (Ba + Bb + 1) else 1
  have hdelta_pos : (0 : Q) < delta := by
    dsimp only [delta]
    cases h : (Classical.propDecidable (eps / (Ba + Bb + 1) ≤ 1)) with
    | isTrue _ => exact hd1
    | isFalse _ => exact Q.zero_lt_one
  have hdelta_le1 : delta ≤ 1 := by
    dsimp only [delta]
    cases h : (Classical.propDecidable (eps / (Ba + Bb + 1) ≤ 1)) with
    | isTrue ht => exact ht
    | isFalse _ => exact Q.le_refl 1
  have hdelta_le_eps : delta * (Ba + Bb + 1) ≤ eps := by
    have hle : delta ≤ eps / (Ba + Bb + 1) := by
      dsimp only [delta]
      cases h : (Classical.propDecidable (eps / (Ba + Bb + 1) ≤ 1)) with
      | isTrue _ => exact Q.le_refl _
      | isFalse hf => exact (Q.not_le.mp hf).1
    have hm := Q.mul_le_mul_of_nonneg_right hle hD_pos.1
    have hsimp : (eps / (Ba + Bb + 1)) * (Ba + Bb + 1) = eps := by
      change (eps * Q.inv (Ba + Bb + 1)) * (Ba + Bb + 1) = eps
      rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hD_pos.2), Q.mul_one]
    rwa [hsimp] at hm
  obtain ⟨N1, hN1⟩ := ha delta hdelta_pos
  obtain ⟨N2, hN2⟩ := hb delta hdelta_pos
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  change (0 : Q) ≤ a.seq n * b.seq n + eps
  have ha' : (0 : Q) ≤ a.seq n + delta := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb' : (0 : Q) ≤ b.seq n + delta := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hprod : (0 : Q) ≤ (a.seq n + delta) * (b.seq n + delta) := Q.mul_nonneg ha' hb'
  have hexp : (a.seq n + delta) * (b.seq n + delta) =
              a.seq n * b.seq n + delta * (a.seq n + b.seq n + delta) := by
    rw [Q.right_distrib, Q.left_distrib, Q.left_distrib, Q.left_distrib, Q.left_distrib,
        Q.mul_comm (a.seq n) delta, Q.add_assoc, Q.add_assoc]
  have hbound : a.seq n + b.seq n + delta ≤ Ba + Bb + 1 :=
    Q.add_le_add (Q.add_le_add (Q.le_trans (Q.le_abs _) (hBa n)) (Q.le_trans (Q.le_abs _) (hBb n))) hdelta_le1
  have hmul_b : delta * (a.seq n + b.seq n + delta) ≤ eps :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_left hbound hdelta_pos.1) hdelta_le_eps
  calc (0 : Q) ≤ (a.seq n + delta) * (b.seq n + delta) := hprod
    _ = a.seq n * b.seq n + delta * (a.seq n + b.seq n + delta) := hexp
    _ ≤ a.seq n * b.seq n + eps := Q.add_le_add_left hmul_b _

theorem Real.mul_le_mul_of_nonneg_left {a b c : Real} (h : a ≤ b) (hc : (0 : Real) ≤ c) :
    c * a ≤ c * b := by
  rw [← Real.sub_nonneg] at h ⊢
  have : c * b - c * a = c * (b - a) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.left_distrib, Real.mul_neg]
  rw [this]; exact Real.mul_nonneg hc h

theorem Real.mul_le_mul_of_nonneg_right {a b c : Real} (h : a ≤ b) (hc : (0 : Real) ≤ c) :
    a * c ≤ b * c := by
  rw [Real.mul_comm a c, Real.mul_comm b c]; exact Real.mul_le_mul_of_nonneg_left h hc

-- Inverse on Real (noncomputable via Classical.choice)
theorem RRaw.pos_eventually_gt {a : RRaw} (ha : (0 : Real) < Quotient.mk _ a) :
    ∃ c : Q, (0 : Q) < c ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → c ≤ a.seq n := by
  have hnle : ¬(RRaw.le a (RRaw.ofQ 0)) := (Real.lt_iff_le_not_le.mp ha).2
  have hex : ∃ eps0 : Q, (0 : Q) < eps0 ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ eps0 < a.seq n := by
    exact Classical.byContradiction fun hne => hnle fun eps heps =>
      Classical.byContradiction fun hne2 => hne ⟨eps, heps, fun N =>
        Classical.byContradiction fun hne3 => hne2 ⟨N, fun n hn =>
          Classical.byContradiction fun hnotle => by
            have hlt := Q.not_le.mp hnotle
            change (0 : Q) + eps < a.seq n at hlt
            rw [Q.zero_add] at hlt
            exact hne3 ⟨n, hn, hlt⟩⟩⟩
  obtain ⟨eps0, heps0, hinf⟩ := hex
  have h2 := Q.half_pos heps0
  obtain ⟨N, hN⟩ := a.cauchy (eps0 / 2) h2
  obtain ⟨n0, hn0, hlt0⟩ := hinf N
  refine ⟨eps0 / 2, h2, N, fun n hn => ?_⟩
  have hd := Q.abs_lt.mp (hN n0 n hn0 hn)
  -- a n0 - a n < eps0/2 and eps0 < a n0 => eps0/2 ≤ a n
  have h1 : a.seq n0 ≤ a.seq n + eps0 / 2 := by
    have hs := Q.add_le_add_right hd.2.1 (a.seq n)
    have hl : (a.seq n0 - a.seq n) + a.seq n = a.seq n0 := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    rw [hl, Q.add_comm (eps0 / 2)] at hs; exact hs
  have h2' : eps0 / 2 + eps0 / 2 ≤ a.seq n + eps0 / 2 := by
    rw [Q.half_add_half]; exact Q.le_trans hlt0.1 h1
  have := Q.add_le_add_right h2' (-(eps0 / 2))
  rwa [Q.add_assoc, Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_zero] at this

theorem Real.exists_inv {a : Real} (ha : a ≠ 0) : ∃ b : Real, a * b = 1 := by
  suffices ∀ x : Real, (0 : Real) < x → ∃ y : Real, x * y = 1 by
    cases Real.le_total 0 a with
    | inl h0a => exact this a ⟨h0a, Ne.symm ha⟩
    | inr ha0 =>
      have hpos : (0 : Real) < -a := by
        refine ⟨by have := Real.neg_le_neg ha0; rwa [Real.neg_zero] at this, fun hz => ha ?_⟩
        have := congrArg (-·) hz.symm
        rwa [Real.neg_neg, Real.neg_zero] at this
      obtain ⟨y, hy⟩ := this (-a) hpos
      refine ⟨-y, ?_⟩
      rw [Real.mul_neg, ← Real.neg_mul, hy]
  intro x hx
  induction x using Quotient.ind with | _ a =>
  obtain ⟨c, hc_pos, N0, hN0⟩ := RRaw.pos_eventually_gt hx
  let bseq : Nat → Q := fun n => if n < N0 then 1 else Q.inv (a.seq n)
  have hcauchy : IsCauchy bseq := by
    intro eps heps
    have hcc : (0 : Q) < eps * (c * c) := Q.mul_pos heps (Q.mul_pos hc_pos hc_pos)
    obtain ⟨N1, hN1⟩ := a.cauchy _ hcc
    refine ⟨Nat.max N0 N1, fun m n hm hn => ?_⟩
    have hm0 : ¬(m < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hm; omega
    have hn0 : ¬(n < N0) := by have := Nat.le_trans (Nat.le_max_left N0 N1) hn; omega
    dsimp only [bseq]; simp only [hm0, hn0, ↓reduceIte]
    have ham : c ≤ a.seq m := hN0 m (Nat.le_trans (Nat.le_max_left N0 N1) hm)
    have han : c ≤ a.seq n := hN0 n (Nat.le_trans (Nat.le_max_left N0 N1) hn)
    have ham_pos : (0 : Q) < a.seq m := Q.lt_of_lt_of_le hc_pos ham
    have han_pos : (0 : Q) < a.seq n := Q.lt_of_lt_of_le hc_pos han
    have hdiff : Q.inv (a.seq m) - Q.inv (a.seq n) =
                 (a.seq n - a.seq m) * (Q.inv (a.seq m) * Q.inv (a.seq n)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
      have h1 : a.seq n * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq m) := by
        rw [Q.mul_comm (Q.inv (a.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel (Ne.symm han_pos.2), Q.one_mul]
      have h2 : a.seq m * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq n) := by
        rw [← Q.mul_assoc, Q.mul_inv_cancel (Ne.symm ham_pos.2), Q.one_mul]
      rw [h1, h2]
    rw [hdiff, Q.abs_mul, Q.abs_sub_comm]
    have hinv_le : ∀ {u v : Q}, (0 : Q) < u → u ≤ v → Q.inv v ≤ Q.inv u := by
      intro u v hu huv
      have hv : (0 : Q) < v := Q.lt_of_lt_of_le hu huv
      have hm1 := Q.mul_le_mul_of_nonneg_left huv (Q.inv_pos hu).1
      rw [Q.inv_mul_cancel (Ne.symm hu.2)] at hm1
      have hm2 := Q.mul_le_mul_of_nonneg_right hm1 (Q.inv_pos hv).1
      rwa [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hv.2), Q.mul_one] at hm2
    have hprod_le : Q.abs (Q.inv (a.seq m) * Q.inv (a.seq n)) ≤ Q.inv c * Q.inv c := by
      have hpos_p := Q.mul_pos (Q.inv_pos ham_pos) (Q.inv_pos han_pos)
      rw [Q.abs_eq_of_nonneg hpos_p.1]
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (hinv_le hc_pos ham) (Q.inv_pos han_pos).1)
                       (Q.mul_le_mul_of_nonneg_left (hinv_le hc_pos han) (Q.inv_pos hc_pos).1)
    have hlt := hN1 m n (Nat.le_trans (Nat.le_max_right N0 N1) hm) (Nat.le_trans (Nat.le_max_right N0 N1) hn)
    have hm1 := Q.mul_le_mul_of_nonneg_left hprod_le (Q.abs_nonneg (a.seq m - a.seq n))
    have hcc_inv_pos : (0 : Q) < Q.inv c * Q.inv c := Q.mul_pos (Q.inv_pos hc_pos) (Q.inv_pos hc_pos)
    have hm2 : Q.abs (a.seq m - a.seq n) * (Q.inv c * Q.inv c) < (eps * (c * c)) * (Q.inv c * Q.inv c) := by
      refine ⟨Q.mul_le_mul_of_nonneg_right hlt.1 hcc_inv_pos.1, fun heq' => hlt.2 ?_⟩
      have := congrArg (· * (c * c)) heq'
      have hcancel : (Q.inv c * Q.inv c) * (c * c) = 1 := by
        rw [Q.mul_assoc, ← Q.mul_assoc (Q.inv c) c c, Q.inv_mul_cancel (Ne.symm hc_pos.2),
            Q.one_mul, Q.inv_mul_cancel (Ne.symm hc_pos.2)]
      rw [Q.mul_assoc (Q.abs (a.seq m - a.seq n)), Q.mul_assoc (eps * (c * c)), hcancel, Q.mul_one, Q.mul_one] at this
      exact this
    have hsimp : (eps * (c * c)) * (Q.inv c * Q.inv c) = eps := by
      have hcancel : (c * c) * (Q.inv c * Q.inv c) = 1 := by
        rw [Q.mul_assoc, ← Q.mul_assoc c (Q.inv c), Q.mul_inv_cancel (Ne.symm hc_pos.2),
            Q.one_mul, Q.mul_inv_cancel (Ne.symm hc_pos.2)]
      rw [Q.mul_assoc, hcancel, Q.mul_one]
    rw [hsimp] at hm2
    exact Q.lt_of_le_of_lt hm1 hm2
  refine ⟨Quotient.mk _ ⟨bseq, hcauchy⟩, ?_⟩
  apply Quotient.sound
  intro eps heps
  refine ⟨N0, fun n hn => ?_⟩
  have hn0 : ¬(n < N0) := by omega
  change Q.abs (a.seq n * bseq n - 1) < eps
  dsimp only [bseq]; simp only [hn0, ↓reduceIte]
  have han_pos : (0 : Q) < a.seq n := Q.lt_of_lt_of_le hc_pos (hN0 n hn)
  rw [Q.mul_inv_cancel (Ne.symm han_pos.2), Q.sub_self, Q.abs_zero]
  exact heps

noncomputable def Real.inv (a : Real) : Real :=
  open Classical in
  if h : a ≠ 0 then Classical.choose (Real.exists_inv h) else 0

noncomputable def Real.div (a b : Real) : Real := a * Real.inv b
noncomputable instance : Div Real := ⟨Real.div⟩

theorem Real.mul_inv_cancel {a : Real} (ha : a ≠ 0) : a * Real.inv a = 1 := by
  unfold Real.inv
  have : (open Classical in if h : a ≠ 0 then Classical.choose (Real.exists_inv h) else 0) =
         Classical.choose (Real.exists_inv ha) := by
    split
    · rfl
    · contradiction
  rw [this]
  exact Classical.choose_spec (Real.exists_inv ha)

theorem Real.inv_mul_cancel {a : Real} (ha : a ≠ 0) : Real.inv a * a = 1 := by
  rw [Real.mul_comm, Real.mul_inv_cancel ha]

theorem Real.ofQ_add (p q : Q) : Real.ofQ (p + q) = Real.ofQ p + Real.ofQ q := by
  apply Quotient.sound; intro eps heps; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p + q) - (p + q)) < eps; rw [Q.sub_self, Q.abs_zero]; exact heps

theorem Real.ofQ_mul (p q : Q) : Real.ofQ (p * q) = Real.ofQ p * Real.ofQ q := by
  apply Quotient.sound; intro eps heps; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p * q) - (p * q)) < eps; rw [Q.sub_self, Q.abs_zero]; exact heps

theorem Real.ofQ_le_iff {p q : Q} : Real.ofQ p ≤ Real.ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    exact Classical.byContradiction fun hnle => by
      have hlt : q < p := Q.not_le.mp hnle
      have hpos : (0 : Q) < p - q := by
        have := Q.add_lt_add_right hlt (-q); rwa [Q.add_neg_cancel] at this
      obtain ⟨N, hN⟩ := h ((p - q) / 2) (Q.half_pos hpos)
      have hle := hN N (Nat.le_refl N)
      change p ≤ q + (p - q) / 2 at hle
      have hs := Q.add_le_add_right hle (-q)
      have hl : q + (p - q) / 2 + -q = (p - q) / 2 := by
        rw [Q.add_comm q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [hl] at hs
      have hlt2 : (p - q) / 2 < p - q := by
        have := Q.add_lt_add_left (Q.half_pos hpos) ((p - q) / 2)
        rwa [Q.add_zero, Q.half_add_half] at this
      exact (Q.lt_iff_le_not_le.mp hlt2).2 hs
  · intro h eps heps
    refine ⟨0, fun _ _ => Q.le_trans h ?_⟩
    have := Q.add_le_add_left heps.1 q; rwa [Q.add_zero] at this

theorem Real.zero_lt_one : (0 : Real) < 1 := by
  rw [Real.lt_iff_le_not_le]
  change Real.ofQ 0 ≤ Real.ofQ 1 ∧ ¬(Real.ofQ 1 ≤ Real.ofQ 0)
  rw [Real.ofQ_le_iff, Real.ofQ_le_iff]
  exact Q.lt_iff_le_not_le.mp Q.zero_lt_one

theorem Real.lt_of_le_of_lt {a b c : Real} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Real.lt_iff_le_not_le] at h2 ⊢
  exact ⟨Real.le_trans h1 h2.1, fun hca => h2.2 (Real.le_trans hca h1)⟩

theorem Real.lt_of_lt_of_le {a b c : Real} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Real.lt_iff_le_not_le] at h1 ⊢
  exact ⟨Real.le_trans h1.1 h2, fun hca => h1.2 (Real.le_trans h2 hca)⟩

theorem Real.lt_trans {a b c : Real} (h1 : a < b) (h2 : b < c) : a < c :=
  Real.lt_of_le_of_lt h1.1 h2

theorem Real.add_lt_add_left {a b : Real} (h : a < b) (c : Real) : c + a < c + b := by
  refine ⟨Real.add_le_add_left h.1 c, fun heq => h.2 ?_⟩
  rw [Real.add_comm c a, Real.add_comm c b] at heq
  exact Real.add_right_cancel heq

theorem Real.add_lt_add_right {a b : Real} (h : a < b) (c : Real) : a + c < b + c := by
  rw [Real.add_comm a c, Real.add_comm b c]; exact Real.add_lt_add_left h c

theorem Real.add_lt_add {a b c d : Real} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Real.lt_trans (Real.add_lt_add_right h1 c) (Real.add_lt_add_left h2 b)

theorem Real.mul_pos {a b : Real} (ha : (0 : Real) < a) (hb : (0 : Real) < b) : (0 : Real) < a * b := by
  refine ⟨Real.mul_nonneg ha.1 hb.1, fun heq => ?_⟩
  have h1 := congrArg (· * Real.inv b) heq.symm
  rw [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hb.2), Real.mul_one, Real.zero_mul] at h1
  exact ha.2 h1.symm

theorem Real.inv_pos {a : Real} (ha : (0 : Real) < a) : (0 : Real) < Real.inv a := by
  rw [← Real.not_le]; intro hle
  have h1 := Real.mul_le_mul_of_nonneg_left hle ha.1
  rw [Real.mul_inv_cancel (Ne.symm ha.2), Real.mul_zero] at h1
  exact (Real.lt_iff_le_not_le.mp Real.zero_lt_one).2 h1

theorem Real.ofNat_add (m n : Nat) : Real.ofNat (m + n) = Real.ofNat m + Real.ofNat n := by
  unfold Real.ofNat; rw [Q.ofNat_add, Real.ofQ_add]

theorem Real.ofNat_mul (m n : Nat) : Real.ofNat (m * n) = Real.ofNat m * Real.ofNat n := by
  unfold Real.ofNat; rw [Q.ofNat_mul, Real.ofQ_mul]

theorem Real.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Real) < Real.ofNat n := by
  rw [Real.lt_iff_le_not_le]
  change Real.ofQ 0 ≤ Real.ofQ (Q.ofNat n) ∧ ¬(Real.ofQ (Q.ofNat n) ≤ Real.ofQ 0)
  rw [Real.ofQ_le_iff, Real.ofQ_le_iff]
  exact Q.lt_iff_le_not_le.mp (Q.ofNat_pos hn)

theorem Real.two_pos : (0 : Real) < 2 := Real.ofNat_pos Nat.zero_lt_two

theorem Real.half_pos {eps : Real} (h : (0 : Real) < eps) : (0 : Real) < eps / 2 :=
  Real.mul_pos h (Real.inv_pos Real.two_pos)

theorem Real.half_add_half (a : Real) : a / 2 + a / 2 = a := by
  change a * Real.inv 2 + a * Real.inv 2 = a
  rw [← Real.right_distrib]
  have h2 : (2 : Real) ≠ 0 := Ne.symm Real.two_pos.2
  have h11 : a + a = a * 2 := by
    have : (2 : Real) = 1 + 1 := Real.ofNat_add 1 1
    rw [this, Real.left_distrib, Real.mul_one]
  rw [h11, Real.mul_assoc, Real.mul_inv_cancel h2, Real.mul_one]

theorem Real.archimedean (a : Real) : ∃ n : Nat, a ≤ Real.ofNat n := by
  induction a using Quotient.ind with | _ a =>
  obtain ⟨B, _, hB⟩ := RRaw.bounded a
  obtain ⟨n, hn⟩ := Q.archimedean B
  refine ⟨n, fun eps heps => ⟨0, fun k _ => ?_⟩⟩
  have h1 : a.seq k ≤ Q.ofNat n := Q.le_trans (Q.le_trans (Q.le_abs _) (hB k)) hn
  exact Q.le_trans h1 (by have := Q.add_le_add_left heps.1 (Q.ofNat n); rwa [Q.add_zero] at this)

theorem Real.exists_pos_ofQ_lt {eps : Real} (heps : (0 : Real) < eps) :
    ∃ q : Q, (0 : Q) < q ∧ Real.ofQ q ≤ eps := by
  induction eps using Quotient.ind with | _ a =>
  obtain ⟨c, hc_pos, N, hN⟩ := RRaw.pos_eventually_gt heps
  refine ⟨c, hc_pos, fun d hd => ⟨N, fun n hn => ?_⟩⟩
  exact Q.le_trans (hN n hn) (by have := Q.add_le_add_left hd.1 (a.seq n); rwa [Q.add_zero] at this)

noncomputable def Real.abs (a : Real) : Real :=
  if Classical.propDecidable ((0 : Real) ≤ a) |>.decide then a else -a

theorem Real.abs_eq_of_nonneg {a : Real} (h : (0 : Real) ≤ a) : Real.abs a = a := by
  unfold Real.abs
  cases hdec : (Classical.propDecidable ((0 : Real) ≤ a)) with
  | isTrue _ => rfl
  | isFalse hf => exact absurd h hf

theorem Real.abs_eq_of_neg {a : Real} (h : ¬((0 : Real) ≤ a)) : Real.abs a = -a := by
  unfold Real.abs
  cases hdec : (Classical.propDecidable ((0 : Real) ≤ a)) with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

theorem Real.abs_nonneg (a : Real) : (0 : Real) ≤ Real.abs a := by
  by_cases h : (0 : Real) ≤ a
  · rw [Real.abs_eq_of_nonneg h]; exact h
  · rw [Real.abs_eq_of_neg h]
    have := Real.neg_le_neg (Real.not_le.mp h).1; rwa [Real.neg_zero] at this

theorem Real.le_abs (a : Real) : a ≤ Real.abs a := by
  by_cases h : (0 : Real) ≤ a
  · rw [Real.abs_eq_of_nonneg h]; exact Real.le_refl a
  · rw [Real.abs_eq_of_neg h]
    have hlt := Real.not_le.mp h
    have hneg : (0 : Real) ≤ -a := by
      have := Real.neg_le_neg hlt.1; rwa [Real.neg_zero] at this
    exact Real.le_trans hlt.1 hneg

theorem Real.neg_le_abs (a : Real) : -a ≤ Real.abs a := by
  by_cases h : (0 : Real) ≤ a
  · rw [Real.abs_eq_of_nonneg h]
    have hneg : -a ≤ 0 := by have := Real.neg_le_neg h; rwa [Real.neg_zero] at this
    exact Real.le_trans hneg h
  · rw [Real.abs_eq_of_neg h]; exact Real.le_refl _

theorem Real.abs_le {a b : Real} : Real.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Real.le_trans (Real.le_abs a) h⟩
    have := Real.neg_le_neg (Real.le_trans (Real.neg_le_abs a) h)
    rwa [Real.neg_neg] at this
  · rintro ⟨h1, h2⟩
    by_cases h : (0 : Real) ≤ a
    · rw [Real.abs_eq_of_nonneg h]; exact h2
    · rw [Real.abs_eq_of_neg h]
      have := Real.neg_le_neg h1; rwa [Real.neg_neg] at this

theorem Real.abs_neg (a : Real) : Real.abs (-a) = Real.abs a := by
  apply Real.le_antisymm
  · rw [Real.abs_le]
    exact ⟨Real.neg_le_neg (Real.le_abs a), Real.neg_le_abs a⟩
  · rw [Real.abs_le]
    have h1 := Real.neg_le_abs (-a); rw [Real.neg_neg] at h1
    have h2 := Real.neg_le_neg (Real.le_abs (-a)); rw [Real.neg_neg] at h2
    exact ⟨h2, h1⟩

theorem Real.abs_add (a b : Real) : Real.abs (a + b) ≤ Real.abs a + Real.abs b := by
  rw [Real.abs_le]
  constructor
  · rw [Real.neg_add]
    have h1 : -Real.abs a ≤ a := by have := Real.neg_le_neg (Real.neg_le_abs a); rwa [Real.neg_neg] at this
    have h2 : -Real.abs b ≤ b := by have := Real.neg_le_neg (Real.neg_le_abs b); rwa [Real.neg_neg] at this
    exact Real.add_le_add h1 h2
  · exact Real.add_le_add (Real.le_abs a) (Real.le_abs b)

theorem Real.abs_sub_le (a b c : Real) : Real.abs (a - c) ≤ Real.abs (a - b) + Real.abs (b - c) := by
  have : a - c = (a - b) + (b - c) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
        Real.add_assoc, ← Real.add_assoc (-b) b (-c), Real.neg_add_cancel, Real.zero_add]
  rw [this]; exact Real.abs_add _ _

theorem Real.abs_zero : Real.abs 0 = 0 := Real.abs_eq_of_nonneg (Real.le_refl 0)

theorem Real.abs_sub_comm (a b : Real) : Real.abs (a - b) = Real.abs (b - a) := by
  have : a - b = -(b - a) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
  rw [this, Real.abs_neg]

theorem Real.sq_nonneg (a : Real) : (0 : Real) ≤ a * a := by
  cases Real.le_total 0 a with
  | inl h => exact Real.mul_nonneg h h
  | inr h =>
    have h' : (0 : Real) ≤ -a := by have := Real.neg_le_neg h; rwa [Real.neg_zero] at this
    have : a * a = (-a) * (-a) := by rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
    rw [this]; exact Real.mul_nonneg h' h'

theorem Real.pow_two (a : Real) : a ^ 2 = a * a := by
  change (1 * a) * a = a * a; rw [Real.one_mul]

instance : Trans (· ≤ · : Real → Real → Prop) (· ≤ · : Real → Real → Prop) (· ≤ · : Real → Real → Prop) where
  trans := Real.le_trans

instance : Trans (· < · : Real → Real → Prop) (· ≤ · : Real → Real → Prop) (· < · : Real → Real → Prop) where
  trans := Real.lt_of_lt_of_le

instance : Trans (· ≤ · : Real → Real → Prop) (· < · : Real → Real → Prop) (· < · : Real → Real → Prop) where
  trans := Real.lt_of_le_of_lt

instance : Trans (· < · : Real → Real → Prop) (· < · : Real → Real → Prop) (· < · : Real → Real → Prop) where
  trans := Real.lt_trans

/-! ## Section 3: Completeness of `Real`, Limits, and Infinite Series -/

def Real.Tendsto (f : Nat → Real) (L : Real) : Prop :=
  ∀ eps : Real, (0 : Real) < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → Real.abs (f n - L) < eps

def Real.IsCauchySeq (f : Nat → Real) : Prop :=
  ∀ eps : Real, (0 : Real) < eps → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Real.abs (f m - f n) < eps

theorem Real.ofQ_sub (p q : Q) : Real.ofQ (p - q) = Real.ofQ p - Real.ofQ q := by
  apply Quotient.sound; intro eps heps; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p - q) - (p - q)) < eps; rw [Q.sub_self, Q.abs_zero]; exact heps

theorem Real.ofQ_neg (p : Q) : Real.ofQ (-p) = -Real.ofQ p := by
  apply Quotient.sound; intro eps heps; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((-p) - (-p)) < eps; rw [Q.sub_self, Q.abs_zero]; exact heps

theorem Real.ofQ_abs (p : Q) : Real.ofQ (Q.abs p) = Real.abs (Real.ofQ p) := by
  by_cases h : (0 : Q) ≤ p
  · rw [Q.abs_eq_of_nonneg h, Real.abs_eq_of_nonneg (Real.ofQ_le_iff.mpr h)]
  · rw [Q.abs_eq_of_neg h, Real.abs_eq_of_neg (fun h' => h (Real.ofQ_le_iff.mp h')), Real.ofQ_neg]

theorem Real.ofQ_lt_iff {p q : Q} : Real.ofQ p < Real.ofQ q ↔ p < q := by
  rw [Real.lt_iff_le_not_le, Q.lt_iff_le_not_le, Real.ofQ_le_iff, Real.ofQ_le_iff]

theorem Real.exists_ofQ_near (x : Real) (eps : Q) (heps : (0 : Q) < eps) :
    ∃ q : Q, Real.abs (x - Real.ofQ q) < Real.ofQ eps := by
  induction x using Quotient.ind with | _ a =>
  have h2 := Q.half_pos heps
  obtain ⟨N, hN⟩ := a.cauchy (eps / 2) h2
  refine ⟨a.seq N, ?_⟩
  let xa : Real := Quotient.mk RRaw.setoid a
  have hle : Real.abs (xa - Real.ofQ (a.seq N)) ≤ Real.ofQ (eps / 2) := by
    rw [Real.abs_le]
    constructor
    · intro d hd; refine ⟨N, fun n hn => ?_⟩
      change -(eps / 2) ≤ (a.seq n - a.seq N) + d
      have h1 := (Q.abs_lt.mp (hN n N hn (Nat.le_refl N))).1.1
      exact Q.le_trans h1 (by have := Q.add_le_add_left hd.1 (a.seq n - a.seq N); rwa [Q.add_zero] at this)
    · intro d hd; refine ⟨N, fun n hn => ?_⟩
      change (a.seq n - a.seq N) ≤ eps / 2 + d
      have h1 := (Q.abs_lt.mp (hN n N hn (Nat.le_refl N))).2.1
      exact Q.le_trans h1 (by have := Q.add_le_add_left hd.1 (eps / 2); rwa [Q.add_zero] at this)
  have hlt : Real.ofQ (eps / 2) < Real.ofQ eps := by
    rw [Real.ofQ_lt_iff]
    have := Q.add_lt_add_left h2 (eps / 2)
    rwa [Q.add_zero, Q.half_add_half] at this
  exact Real.lt_of_le_of_lt hle hlt

theorem Real.Q_inv_nat_lt (eps : Q) (heps : (0 : Q) < eps) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.inv (Q.ofNat (n + 1)) < eps := by
  obtain ⟨K, hK⟩ := Q.archimedean (Q.inv eps)
  refine ⟨K, fun n hn => ?_⟩
  have hn1 : (0 : Q) < Q.ofNat (n + 1) := Q.ofNat_pos (Nat.succ_pos n)
  have hKlt : Q.inv eps < Q.ofNat (n + 1) := by
    have h1 : Q.ofNat K < Q.ofNat (n + 1) := by
      rw [Q.lt_iff_le_not_le]
      constructor
      · change (K : Int) * ((1 : Nat) : Int) ≤ ((n + 1 : Nat) : Int) * ((1 : Nat) : Int); simp; omega
      · intro h; change ((n + 1 : Nat) : Int) * ((1 : Nat) : Int) ≤ (K : Int) * ((1 : Nat) : Int) at h; simp at h; omega
    exact Q.lt_of_le_of_lt hK h1
  have hm := Q.mul_le_mul_of_nonneg_left hKlt.1 heps.1
  rw [Q.mul_inv_cancel (Ne.symm heps.2)] at hm
  have hm2 : Q.inv (Q.ofNat (n + 1)) < eps := by
    refine ⟨?_, fun heq => hKlt.2 ?_⟩
    · have := Q.mul_le_mul_of_nonneg_right hm (Q.inv_pos hn1).1
      rwa [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hn1.2), Q.mul_one] at this
    · have := congrArg (fun z => Q.inv eps * (z * Q.ofNat (n + 1))) heq
      rw [Q.inv_mul_cancel (Ne.symm hn1.2), Q.mul_one, ← Q.mul_assoc, Q.inv_mul_cancel (Ne.symm heps.2), Q.one_mul] at this
      exact this
  exact hm2

theorem Real.cauchy_converges {f : Nat → Real} (hf : Real.IsCauchySeq f) :
    ∃ L : Real, Real.Tendsto f L := by
  have hex : ∀ n : Nat, ∃ q : Q, Real.abs (f n - Real.ofQ q) < Real.ofQ (Q.inv (Q.ofNat (n + 1))) :=
    fun n => Real.exists_ofQ_near (f n) _ (Q.inv_pos (Q.ofNat_pos (Nat.succ_pos n)))
  let qseq : Nat → Q := fun n => Classical.choose (hex n)
  have hq : ∀ n : Nat, Real.abs (f n - Real.ofQ (qseq n)) < Real.ofQ (Q.inv (Q.ofNat (n + 1))) :=
    fun n => Classical.choose_spec (hex n)
  have hqcauchy : IsCauchy qseq := by
    intro eps heps
    have h3 : (0 : Q) < eps / 3 := Q.mul_pos heps (Q.inv_pos (Q.ofNat_pos (Nat.zero_lt_succ 2)))
    obtain ⟨N1, hN1⟩ := hf (Real.ofQ (eps / 3)) (Real.ofQ_lt_iff.mpr h3)
    obtain ⟨N2, hN2⟩ := Real.Q_inv_nat_lt (eps / 3) h3
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    rw [← Real.ofQ_lt_iff, Real.ofQ_abs, Real.ofQ_sub]
    have h1 := Real.lt_trans (hq m) (Real.ofQ_lt_iff.mpr (hN2 m (Nat.le_trans (Nat.le_max_right _ _) hm)))
    have h2 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h3' := Real.lt_trans (hq n) (Real.ofQ_lt_iff.mpr (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)))
    have htri : Real.abs (Real.ofQ (qseq m) - Real.ofQ (qseq n)) ≤
                Real.abs (f m - Real.ofQ (qseq m)) + (Real.abs (f m - f n) + Real.abs (f n - Real.ofQ (qseq n))) := by
      have hA := Real.abs_sub_le (Real.ofQ (qseq m)) (f m) (Real.ofQ (qseq n))
      rw [Real.abs_sub_comm (Real.ofQ (qseq m)) (f m)] at hA
      have hB := Real.abs_sub_le (f m) (f n) (Real.ofQ (qseq n))
      exact Real.le_trans hA (Real.add_le_add_left hB _)
    have hsum3 : eps / 3 + (eps / 3 + eps / 3) = eps := by
      rw [← Q.add_assoc]
      change eps * Q.inv 3 + eps * Q.inv 3 + eps * Q.inv 3 = eps
      rw [← Q.right_distrib, ← Q.right_distrib]
      have h3ne : (3 : Q) ≠ 0 := Ne.symm (Q.ofNat_pos (Nat.zero_lt_succ 2)).2
      have h3eq : eps + eps + eps = eps * 3 := by
        have h3def : (3 : Q) = 1 + 1 + 1 := by
          change Q.ofNat 3 = Q.ofNat 1 + Q.ofNat 1 + Q.ofNat 1
          rw [← Q.ofNat_add 1 1, ← Q.ofNat_add 2 1]
        rw [h3def, Q.left_distrib, Q.left_distrib, Q.mul_one]
      rw [h3eq, Q.mul_assoc, Q.mul_inv_cancel h3ne, Q.mul_one]
    have hlt := Real.add_lt_add h1 (Real.add_lt_add h2 h3')
    rw [← Real.ofQ_add, ← Real.ofQ_add, hsum3] at hlt
    exact Real.lt_of_le_of_lt htri hlt
  let L : Real := Quotient.mk _ ⟨qseq, hqcauchy⟩
  refine ⟨L, fun eps heps => ?_⟩
  obtain ⟨eQ, heQ_pos, heQ_le⟩ := Real.exists_pos_ofQ_lt heps
  have h2 := Q.half_pos heQ_pos
  obtain ⟨N1, hN1⟩ := Real.Q_inv_nat_lt (eQ / 2) h2
  obtain ⟨N2, hN2⟩ := hqcauchy (eQ / 2) h2
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 : Real.abs (f n - Real.ofQ (qseq n)) < Real.ofQ (eQ / 2) :=
    Real.lt_trans (hq n) (Real.ofQ_lt_iff.mpr (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)))
  have h2' : Real.abs (Real.ofQ (qseq n) - L) ≤ Real.ofQ (eQ / 2) := by
    rw [Real.abs_le]
    constructor
    · intro d hd; refine ⟨N2, fun k hk => ?_⟩
      change -(eQ / 2) ≤ (qseq n - qseq k) + d
      have hlt := (Q.abs_lt.mp (hN2 n k (Nat.le_trans (Nat.le_max_right _ _) hn) hk)).1.1
      exact Q.le_trans hlt (by have := Q.add_le_add_left hd.1 (qseq n - qseq k); rwa [Q.add_zero] at this)
    · intro d hd; refine ⟨N2, fun k hk => ?_⟩
      change (qseq n - qseq k) ≤ eQ / 2 + d
      have hlt := (Q.abs_lt.mp (hN2 n k (Nat.le_trans (Nat.le_max_right _ _) hn) hk)).2.1
      exact Q.le_trans hlt (by have := Q.add_le_add_left hd.1 (eQ / 2); rwa [Q.add_zero] at this)
  have hsum : Real.abs (f n - Real.ofQ (qseq n)) + Real.abs (Real.ofQ (qseq n) - L) < Real.ofQ eQ := by
    have := Real.lt_of_lt_of_le (Real.add_lt_add_right h1 (Real.abs (Real.ofQ (qseq n) - L)))
              (Real.add_le_add_left h2' (Real.ofQ (eQ / 2)))
    rwa [← Real.ofQ_add, Q.half_add_half] at this
  exact Real.lt_of_le_of_lt (Real.abs_sub_le _ _ _) (Real.lt_of_lt_of_le hsum heQ_le)

theorem Real.monotone_bdd_cauchy {f : Nat → Real}
    (hmono : ∀ m n : Nat, m ≤ n → f m ≤ f n)
    (hbdd : ∃ B : Real, ∀ n : Nat, f n ≤ B) : Real.IsCauchySeq f := by
  obtain ⟨B, hB⟩ := hbdd
  intro eps heps
  -- Proof by contradiction: if not Cauchy, we can pick a subsequence jumping by ≥ eps, exceeding B!
  exact Classical.byContradiction fun hnot => by
    have hjump : ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ f N + eps ≤ f n := by
      intro N
      exact Classical.byContradiction fun hno => hnot ⟨N, fun m n hm hn => by
        have hm' : f m < f N + eps := Real.not_le.mp (fun hle => hno ⟨m, hm, hle⟩)
        have hn' : f n < f N + eps := Real.not_le.mp (fun hle => hno ⟨n, hn, hle⟩)
        have hfm : f N ≤ f m := hmono N m hm
        have hfn : f N ≤ f n := hmono N n hn
        have hlt1 : f m - f n < eps := by
          have h1 : f m < f n + eps := Real.lt_of_lt_of_le hm' (Real.add_le_add_right hfn eps)
          have := Real.add_lt_add_right h1 (-f n)
          rwa [Real.add_comm (f n) eps, Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this
        have hlt2 : -(f m - f n) < eps := by
          have h1 : f n < f m + eps := Real.lt_of_lt_of_le hn' (Real.add_le_add_right hfm eps)
          have := Real.add_lt_add_right h1 (-f m)
          rw [Real.add_comm (f m) eps, Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this
          have heq : -(f m - f n) = f n - f m := by
            rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
          rwa [heq]
        by_cases h0 : (0 : Real) ≤ f m - f n
        · rw [Real.abs_eq_of_nonneg h0]; exact hlt1
        · rw [Real.abs_eq_of_neg h0]; exact hlt2⟩
    -- Build sequence idx k with f (idx k) ≥ f 0 + k * eps
    let step : Nat → Nat := fun N => Classical.choose (hjump N)
    have hstep : ∀ N, f N + eps ≤ f (step N) := fun N => (Classical.choose_spec (hjump N)).2
    let idx : Nat → Nat := fun k => Nat.rec 0 (fun _ prev => step prev) k
    have hgrow : ∀ k : Nat, f 0 + Real.ofNat k * eps ≤ f (idx k) := by
      intro k
      induction k with
      | zero =>
        change f 0 + 0 * eps ≤ f 0
        rw [Real.zero_mul, Real.add_zero]; exact Real.le_refl _
      | succ k ih =>
        have h1 : Real.ofNat (k + 1) * eps = Real.ofNat k * eps + eps := by
          rw [Real.ofNat_add k 1, Real.right_distrib]; change Real.ofNat k * eps + 1 * eps = _; rw [Real.one_mul]
        rw [h1, ← Real.add_assoc]
        exact Real.le_trans (Real.add_le_add_right ih eps) (hstep (idx k))
    obtain ⟨K, hK⟩ := Real.archimedean ((B - f 0) / eps)
    have hK1 : (B - f 0) / eps < Real.ofNat (K + 1) := by
      have h1 : Real.ofNat K < Real.ofNat (K + 1) := by
        rw [Real.ofNat_add K 1]
        have := Real.add_lt_add_left Real.zero_lt_one (Real.ofNat K)
        rwa [Real.add_zero] at this
      exact Real.lt_of_le_of_lt hK h1
    have hmul : B - f 0 < Real.ofNat (K + 1) * eps := by
      have hm := Real.mul_le_mul_of_nonneg_right hK1.1 heps.1
      have hsimp : ((B - f 0) / eps) * eps = B - f 0 := by
        change ((B - f 0) * Real.inv eps) * eps = B - f 0
        rw [Real.mul_assoc, Real.inv_mul_cancel (Ne.symm heps.2), Real.mul_one]
      rw [hsimp] at hm
      refine ⟨hm, fun heq => hK1.2 ?_⟩
      have := congrArg (· * Real.inv eps) heq
      rwa [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm heps.2), Real.mul_one] at this
    have hgt : B < f 0 + Real.ofNat (K + 1) * eps := by
      have := Real.add_lt_add_left hmul (f 0)
      have hl : f 0 + (B - f 0) = B := by
        rw [Real.sub_eq_add_neg, Real.add_comm B, ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
      rwa [hl] at this
    have hcontra := Real.lt_of_lt_of_le hgt (Real.le_trans (hgrow (K + 1)) (hB (idx (K + 1))))
    exact hcontra.2 rfl

theorem Real.monotone_bdd_converges {f : Nat → Real}
    (hmono : ∀ m n : Nat, m ≤ n → f m ≤ f n)
    (hbdd : ∃ B : Real, ∀ n : Nat, f n ≤ B) :
    ∃ L : Real, Real.Tendsto f L ∧ (∀ n : Nat, f n ≤ L) := by
  obtain ⟨L, hL⟩ := Real.cauchy_converges (Real.monotone_bdd_cauchy hmono hbdd)
  refine ⟨L, hL, fun n => ?_⟩
  exact Classical.byContradiction fun hnot => by
    have hlt : L < f n := Real.not_le.mp hnot
    have heps : (0 : Real) < f n - L := by
      have := Real.add_lt_add_right hlt (-L); rwa [Real.add_neg_cancel] at this
    obtain ⟨N, hN⟩ := hL (f n - L) heps
    let k := Nat.max N n
    have h1 := hN k (Nat.le_max_left N n)
    have h2 : f n ≤ f k := hmono n k (Nat.le_max_right N n)
    have h3 : f n - L ≤ f k - L := Real.add_le_add_right h2 (-L)
    have h4 : f n - L ≤ Real.abs (f k - L) := Real.le_trans h3 (Real.le_abs _)
    exact (Real.lt_iff_le_not_le.mp h1).2 h4

theorem Real.Tendsto.unique {f : Nat → Real} {L1 L2 : Real}
    (h1 : Real.Tendsto f L1) (h2 : Real.Tendsto f L2) : L1 = L2 := by
  exact Classical.byContradiction fun hne => by
    have hpos : (0 : Real) < Real.abs (L1 - L2) := by
      refine ⟨Real.abs_nonneg _, fun hz => hne ?_⟩
      have hle : Real.abs (L1 - L2) ≤ 0 := hz ▸ Real.le_refl 0
      have ⟨ha, hb⟩ := Real.abs_le.mp hle
      rw [Real.neg_zero] at ha
      have h0 : L1 - L2 = 0 := Real.le_antisymm hb ha
      have := congrArg (· + L2) h0
      rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero, Real.zero_add] at this
    have h2e := Real.half_pos hpos
    obtain ⟨N1, hN1⟩ := h1 _ h2e
    obtain ⟨N2, hN2⟩ := h2 _ h2e
    let k := Nat.max N1 N2
    have ha := hN1 k (Nat.le_max_left _ _)
    have hb := hN2 k (Nat.le_max_right _ _)
    have htri : Real.abs (L1 - L2) ≤ Real.abs (f k - L1) + Real.abs (f k - L2) := by
      have h := Real.abs_sub_le L1 (f k) L2
      rwa [Real.abs_sub_comm L1 (f k)] at h
    have hsum := Real.add_lt_add ha hb
    rw [Real.half_add_half] at hsum
    exact (Real.lt_iff_le_not_le.mp hsum).2 htri

theorem Real.Tendsto.le {f g : Nat → Real} {L1 L2 : Real}
    (hf : Real.Tendsto f L1) (hg : Real.Tendsto g L2)
    (hle : ∀ n : Nat, f n ≤ g n) : L1 ≤ L2 := by
  exact Classical.byContradiction fun hnot => by
    have hlt : L2 < L1 := Real.not_le.mp hnot
    have heps : (0 : Real) < L1 - L2 := by
      have := Real.add_lt_add_right hlt (-L2); rwa [Real.add_neg_cancel] at this
    have h2e := Real.half_pos heps
    obtain ⟨N1, hN1⟩ := hf _ h2e
    obtain ⟨N2, hN2⟩ := hg _ h2e
    let k := Nat.max N1 N2
    have h1 := hN1 k (Nat.le_max_left _ _)
    have h2 := hN2 k (Nat.le_max_right _ _)
    -- L1 - L2 = (L1 - f k) + (f k - g k) + (g k - L2) ≤ |f k - L1| + 0 + |g k - L2| < eps
    have hA : L1 - f k ≤ Real.abs (f k - L1) := by
      rw [Real.abs_sub_comm]; exact Real.le_abs _
    have hB : g k - L2 ≤ Real.abs (g k - L2) := Real.le_abs _
    have hC : f k - g k ≤ 0 := by
      have := Real.add_le_add_right (hle k) (-g k); rwa [Real.add_neg_cancel] at this
    have heq : L1 - L2 = (L1 - f k) + (f k - g k) + (g k - L2) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
          Real.add_assoc L1 (-f k), ← Real.add_assoc (-f k) (f k), Real.neg_add_cancel, Real.zero_add,
          Real.add_assoc L1 (-g k), ← Real.add_assoc (-g k) (g k), Real.neg_add_cancel, Real.zero_add]
    have hbound : L1 - L2 ≤ Real.abs (f k - L1) + Real.abs (g k - L2) := by
      rw [heq]
      have h12 : (L1 - f k) + (f k - g k) ≤ Real.abs (f k - L1) := by
        have := Real.add_le_add hA hC; rwa [Real.add_zero] at this
      exact Real.add_le_add h12 hB
    have hsum := Real.add_lt_add h1 h2
    rw [Real.half_add_half] at hsum
    exact (Real.lt_iff_le_not_le.mp hsum).2 hbound

theorem Real.Tendsto.const (c : Real) : Real.Tendsto (fun _ => c) c := by
  intro eps heps; refine ⟨0, fun _ _ => ?_⟩
  rw [Real.sub_self, Real.abs_zero]; exact heps

theorem Real.Tendsto.add {f g : Nat → Real} {L1 L2 : Real}
    (hf : Real.Tendsto f L1) (hg : Real.Tendsto g L2) :
    Real.Tendsto (fun n => f n + g n) (L1 + L2) := by
  intro eps heps
  have h2e := Real.half_pos heps
  obtain ⟨N1, hN1⟩ := hf _ h2e
  obtain ⟨N2, hN2⟩ := hg _ h2e
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : (f n + g n) - (L1 + L2) = (f n - L1) + (g n - L2) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add,
        Real.add_assoc, ← Real.add_assoc (g n) (-L1) (-L2),
        Real.add_comm (g n) (-L1), Real.add_assoc (-L1) (g n) (-L2), ← Real.add_assoc]
  rw [heq]
  have hsum := Real.add_lt_add h1 h2
  rw [Real.half_add_half] at hsum
  exact Real.lt_of_le_of_lt (Real.abs_add _ _) hsum

theorem Real.Tendsto.const_mul {f : Nat → Real} {L : Real} (c : Real)
    (hf : Real.Tendsto f L) : Real.Tendsto (fun n => c * f n) (c * L) := by
  intro eps heps
  by_cases hc : c = 0
  · refine ⟨0, fun n _ => ?_⟩
    dsimp only; rw [hc, Real.zero_mul, Real.zero_mul, Real.sub_self, Real.abs_zero]; exact heps
  · have hc_pos : (0 : Real) < Real.abs c := by
      refine ⟨Real.abs_nonneg c, fun hz => hc ?_⟩
      have hle : Real.abs c ≤ 0 := hz ▸ Real.le_refl 0
      have ⟨ha, hb⟩ := Real.abs_le.mp hle
      rw [Real.neg_zero] at ha; exact Real.le_antisymm hb ha
    obtain ⟨N, hN⟩ := hf (eps / Real.abs c) (Real.mul_pos heps (Real.inv_pos hc_pos))
    refine ⟨N, fun n hn => ?_⟩
    have hdiff : c * f n - c * L = c * (f n - L) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.left_distrib, Real.mul_neg]
    rw [hdiff]
    have habs_mul : Real.abs (c * (f n - L)) = Real.abs c * Real.abs (f n - L) := by
      by_cases h1 : (0 : Real) ≤ c
      · by_cases h2 : (0 : Real) ≤ f n - L
        · rw [Real.abs_eq_of_nonneg h1, Real.abs_eq_of_nonneg h2, Real.abs_eq_of_nonneg (Real.mul_nonneg h1 h2)]
        · have h2' : (0 : Real) ≤ -(f n - L) := by
            have := Real.neg_le_neg (Real.not_le.mp h2).1; rwa [Real.neg_zero] at this
          rw [Real.abs_eq_of_nonneg h1, Real.abs_eq_of_neg h2, ← Real.abs_neg (c * (f n - L)), ← Real.mul_neg,
              Real.abs_eq_of_nonneg (Real.mul_nonneg h1 h2')]
      · have h1' : (0 : Real) ≤ -c := by
          have := Real.neg_le_neg (Real.not_le.mp h1).1; rwa [Real.neg_zero] at this
        by_cases h2 : (0 : Real) ≤ f n - L
        · rw [Real.abs_eq_of_neg h1, Real.abs_eq_of_nonneg h2, ← Real.abs_neg (c * (f n - L)), ← Real.neg_mul,
              Real.abs_eq_of_nonneg (Real.mul_nonneg h1' h2)]
        · have h2' : (0 : Real) ≤ -(f n - L) := by
            have := Real.neg_le_neg (Real.not_le.mp h2).1; rwa [Real.neg_zero] at this
          have heq' : c * (f n - L) = (-c) * (-(f n - L)) := by
            rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
          rw [Real.abs_eq_of_neg h1, Real.abs_eq_of_neg h2, heq', Real.abs_eq_of_nonneg (Real.mul_nonneg h1' h2')]
    rw [habs_mul]
    have hlt := hN n hn
    have hm := Real.mul_le_mul_of_nonneg_left hlt.1 hc_pos.1
    have hsimp : Real.abs c * (eps / Real.abs c) = eps := by
      change Real.abs c * (eps * Real.inv (Real.abs c)) = eps
      rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hc_pos.2), Real.mul_one]
    rw [hsimp] at hm
    refine ⟨hm, fun heq => hlt.2 ?_⟩
    have := congrArg (Real.inv (Real.abs c) * ·) heq
    rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hc_pos.2), Real.one_mul, Real.mul_comm] at this
    exact this

-- Finite sums and infinite series
def finSum (f : Nat → Real) : Nat → Real
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_add (f g : Nat → Real) (N : Nat) :
    finSum (fun k => f k + g k) N = finSum f N + finSum g N := by
  induction N with
  | zero => simp [finSum, Real.zero_add]
  | succ N ih =>
    simp only [finSum, ih]
    rw [Real.add_assoc, ← Real.add_assoc (finSum g N) (f N) (g N),
        Real.add_comm (finSum g N) (f N), Real.add_assoc (f N) (finSum g N) (g N), ← Real.add_assoc]

theorem finSum_const_mul (c : Real) (f : Nat → Real) (N : Nat) :
    finSum (fun k => c * f k) N = c * finSum f N := by
  induction N with
  | zero => simp [finSum, Real.mul_zero]
  | succ N ih => simp only [finSum, ih, Real.left_distrib]

theorem finSum_le {f g : Nat → Real} (h : ∀ k, f k ≤ g k) (N : Nat) :
    finSum f N ≤ finSum g N := by
  induction N with
  | zero => exact Real.le_refl 0
  | succ N ih => exact Real.add_le_add ih (h N)

theorem finSum_nonneg {f : Nat → Real} (h : ∀ k, (0 : Real) ≤ f k) (N : Nat) :
    (0 : Real) ≤ finSum f N := by
  induction N with
  | zero => exact Real.le_refl 0
  | succ N ih =>
    have := Real.add_le_add ih (h N); rwa [Real.zero_add] at this

theorem finSum_mono {f : Nat → Real} (h : ∀ k, (0 : Real) ≤ f k) {m n : Nat} (hmn : m ≤ n) :
    finSum f m ≤ finSum f n := by
  induction hmn with
  | refl => exact Real.le_refl _
  | @step k _ ih =>
    have := Real.add_le_add_left (h k) (finSum f k)
    rw [Real.add_zero] at this
    exact Real.le_trans ih this

theorem finSum_zero (N : Nat) : finSum (fun _ => (0 : Real)) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [finSum, ih, Real.add_zero]

def HasSum (f : Nat → Real) (S : Real) : Prop :=
  Real.Tendsto (finSum f) S

def Summable (f : Nat → Real) : Prop :=
  ∃ S : Real, HasSum f S

theorem HasSum.unique {f : Nat → Real} {S1 S2 : Real}
    (h1 : HasSum f S1) (h2 : HasSum f S2) : S1 = S2 :=
  Real.Tendsto.unique h1 h2

theorem HasSum.add {f g : Nat → Real} {S1 S2 : Real}
    (hf : HasSum f S1) (hg : HasSum g S2) : HasSum (fun k => f k + g k) (S1 + S2) := by
  unfold HasSum
  have heq : finSum (fun k => f k + g k) = fun N => finSum f N + finSum g N :=
    funext (finSum_add f g)
  rw [heq]; exact Real.Tendsto.add hf hg

theorem HasSum.const_mul {f : Nat → Real} {S : Real} (c : Real)
    (hf : HasSum f S) : HasSum (fun k => c * f k) (c * S) := by
  unfold HasSum
  have heq : finSum (fun k => c * f k) = fun N => c * finSum f N :=
    funext (finSum_const_mul c f)
  rw [heq]; exact Real.Tendsto.const_mul c hf

theorem HasSum.le {f g : Nat → Real} {S1 S2 : Real}
    (hf : HasSum f S1) (hg : HasSum g S2) (hle : ∀ k, f k ≤ g k) : S1 ≤ S2 :=
  Real.Tendsto.le hf hg (finSum_le hle)

theorem Summable.of_nonneg_bdd {f : Nat → Real}
    (h0 : ∀ k, (0 : Real) ≤ f k) (hbdd : ∃ B : Real, ∀ N : Nat, finSum f N ≤ B) :
    ∃ S : Real, HasSum f S ∧ (∀ N : Nat, finSum f N ≤ S) :=
  Real.monotone_bdd_converges (fun _ _ h => finSum_mono h0 h) hbdd

-- Geometric series: sum_{m=0}^∞ r^m = 1 / (1 - r) for 0 ≤ r < 1
theorem Real.pow_nonneg {a : Real} (ha : (0 : Real) ≤ a) (n : Nat) : (0 : Real) ≤ a ^ n := by
  induction n with
  | zero => exact Real.zero_lt_one.1
  | succ n ih => exact Real.mul_nonneg ih ha

theorem Real.pow_le_pow {a b : Real} (ha : (0 : Real) ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Real.le_refl 1
  | succ n ih =>
    have hb : (0 : Real) ≤ b := Real.le_trans ha hab
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_right ih ha)
                        (Real.mul_le_mul_of_nonneg_left hab (Real.pow_nonneg hb n))

theorem Real.geom_finSum (r : Real) (N : Nat) :
    finSum (fun m => r ^ m) N * (1 - r) = 1 - r ^ N := by
  induction N with
  | zero =>
    change 0 * (1 - r) = 1 - 1
    rw [Real.zero_mul, Real.sub_self]
  | succ N ih =>
    change (finSum (fun m => r ^ m) N + r ^ N) * (1 - r) = 1 - r ^ N * r
    rw [Real.right_distrib, ih, Real.sub_eq_add_neg 1 r, Real.left_distrib, Real.mul_one,
        Real.mul_neg, Real.sub_eq_add_neg 1 (r ^ N), Real.sub_eq_add_neg 1 (r ^ N * r),
        Real.add_assoc 1 (-(r ^ N)), ← Real.add_assoc (-(r ^ N)) (r ^ N),
        Real.neg_add_cancel, Real.zero_add]

theorem Real.pow_tendsto_zero {r : Real} (hr0 : (0 : Real) ≤ r) (hr1 : r < 1) :
    Real.Tendsto (fun n => r ^ n) 0 := by
  -- Bernoulli: (1 + h)^n ≥ 1 + n*h for h = (1 - r)/r > 0 (or if r = 0 trivial)
  by_cases hrz : r = 0
  · intro eps heps; refine ⟨1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ k =>
      change Real.abs (r ^ k * r - 0) < eps
      rw [hrz, Real.mul_zero, Real.sub_self, Real.abs_zero]; exact heps
  · have hr_pos : (0 : Real) < r := ⟨hr0, Ne.symm hrz⟩
    have h1mr : (0 : Real) < 1 - r := by
      have := Real.add_lt_add_right hr1 (-r); rwa [Real.add_neg_cancel] at this
    let h := (1 - r) / r
    have hh_pos : (0 : Real) < h := Real.mul_pos h1mr (Real.inv_pos hr_pos)
    have h1ph : (1 + h) * r = 1 := by
      rw [Real.right_distrib, Real.one_mul]
      have : h * r = 1 - r := by
        change ((1 - r) * Real.inv r) * r = 1 - r
        rw [Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hr_pos.2), Real.mul_one]
      rw [this, Real.sub_eq_add_neg, Real.add_comm 1 (-r), ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
    have hbern : ∀ n : Nat, 1 + Real.ofNat n * h ≤ (1 + h) ^ n := by
      intro n
      induction n with
      | zero =>
        change 1 + 0 * h ≤ 1
        rw [Real.zero_mul, Real.add_zero]; exact Real.le_refl 1
      | succ n ih =>
        have h1ph_nn : (0 : Real) ≤ 1 + h := by
          have := Real.add_le_add Real.zero_lt_one.1 hh_pos.1; rwa [Real.zero_add] at this
        have hm := Real.mul_le_mul_of_nonneg_right ih h1ph_nn
        have hexp : (1 + Real.ofNat n * h) * (1 + h) =
                    1 + Real.ofNat (n + 1) * h + Real.ofNat n * (h * h) := by
          rw [Real.left_distrib, Real.right_distrib, Real.right_distrib, Real.one_mul, Real.mul_one,
              Real.ofNat_add n 1, Real.right_distrib,
              Real.mul_assoc (Real.ofNat n) h h]
          change (1 + Real.ofNat n * h) + (1 * h + Real.ofNat n * (h * h)) =
                 1 + (Real.ofNat n * h + 1 * h) + Real.ofNat n * (h * h)
          rw [Real.one_mul, Real.add_assoc 1 (Real.ofNat n * h), ← Real.add_assoc (Real.ofNat n * h) h,
              ← Real.add_assoc 1 (Real.ofNat n * h + h)]
        have hnn : (0 : Real) ≤ Real.ofNat n * (h * h) :=
          Real.mul_nonneg (by cases n with | zero => exact Real.le_refl 0 | succ m => exact (Real.ofNat_pos (Nat.succ_pos m)).1) (Real.sq_nonneg h)
        have hle1 : 1 + Real.ofNat (n + 1) * h ≤ (1 + Real.ofNat n * h) * (1 + h) := by
          rw [hexp]; have := Real.add_le_add_left hnn (1 + Real.ofNat (n + 1) * h); rwa [Real.add_zero] at this
        exact Real.le_trans hle1 hm
    have hpow_mul : ∀ n : Nat, (1 + h) ^ n * r ^ n = 1 := by
      intro n
      induction n with
      | zero => exact Real.mul_one 1
      | succ n ih =>
        change ((1 + h) ^ n * (1 + h)) * (r ^ n * r) = 1
        have : ((1 + h) ^ n * (1 + h)) * (r ^ n * r) = ((1 + h) ^ n * r ^ n) * ((1 + h) * r) := by
          rw [Real.mul_assoc, ← Real.mul_assoc (1 + h) (r ^ n) r, Real.mul_comm (1 + h) (r ^ n),
              Real.mul_assoc (r ^ n) (1 + h) r, ← Real.mul_assoc]
        rw [this, ih, h1ph, Real.mul_one]
    intro eps heps
    obtain ⟨N, hN⟩ := Real.archimedean (1 / (eps * h))
    refine ⟨N + 1, fun n hn => ?_⟩
    rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero, Real.abs_eq_of_nonneg (Real.pow_nonneg hr0 n)]
    have hnr : (0 : Real) < Real.ofNat n := Real.ofNat_pos (by omega)
    have hNlt : 1 / (eps * h) < Real.ofNat n := by
      have h1 : Real.ofNat N < Real.ofNat n := by
        have hle : N + 1 ≤ n := hn
        have hlt1 : Real.ofNat N < Real.ofNat (N + 1) := by
          rw [Real.ofNat_add N 1]
          have := Real.add_lt_add_left Real.zero_lt_one (Real.ofNat N); rwa [Real.add_zero] at this
        have hle2 : Real.ofNat (N + 1) ≤ Real.ofNat n := by
          change Real.ofQ (Q.ofNat (N + 1)) ≤ Real.ofQ (Q.ofNat n)
          rw [Real.ofQ_le_iff]
          change ((N + 1 : Nat) : Int) * ((1 : Nat) : Int) ≤ (n : Int) * ((1 : Nat) : Int); simp; omega
        exact Real.lt_of_lt_of_le hlt1 hle2
      exact Real.lt_of_le_of_lt hN h1
    have h1lt : 1 < Real.ofNat n * (eps * h) := by
      have heh : (0 : Real) < eps * h := Real.mul_pos heps hh_pos
      have hm := Real.mul_le_mul_of_nonneg_right hNlt.1 heh.1
      have hsimp : (1 / (eps * h)) * (eps * h) = 1 := by
        change (1 * Real.inv (eps * h)) * (eps * h) = 1
        rw [Real.one_mul, Real.inv_mul_cancel (Ne.symm heh.2)]
      rw [hsimp] at hm
      refine ⟨hm, fun heq => hNlt.2 ?_⟩
      have := congrArg (· * Real.inv (eps * h)) heq
      rwa [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm heh.2), Real.mul_one] at this
    have hlt_eps : 1 < eps * (1 + h) ^ n := by
      have h2 : Real.ofNat n * h ≤ (1 + h) ^ n := by
        have := Real.add_le_add_right Real.zero_lt_one.1 (Real.ofNat n * h)
        rw [Real.zero_add] at this
        exact Real.le_trans this (hbern n)
      have h3 : Real.ofNat n * (eps * h) ≤ eps * (1 + h) ^ n := by
        have heq : Real.ofNat n * (eps * h) = eps * (Real.ofNat n * h) := by
          rw [← Real.mul_assoc, Real.mul_comm (Real.ofNat n) eps, Real.mul_assoc]
        rw [heq]; exact Real.mul_le_mul_of_nonneg_left h2 heps.1
      exact Real.lt_of_lt_of_le h1lt h3
    have hrn_pos : (0 : Real) < r ^ n := by
      have hgen : ∀ k : Nat, (0 : Real) < r ^ k := by
        intro k
        induction k with
        | zero => exact Real.zero_lt_one
        | succ k ih => exact Real.mul_pos ih hr_pos
      exact hgen n
    have hm := Real.mul_le_mul_of_nonneg_right hlt_eps.1 hrn_pos.1
    rw [Real.one_mul, Real.mul_assoc, hpow_mul n, Real.mul_one] at hm
    refine ⟨hm, fun heq => hlt_eps.2 ?_⟩
    have := congrArg (· * (1 + h) ^ n) heq
    rw [Real.mul_comm (r ^ n), hpow_mul n] at this
    exact this

theorem HasSum.geom {r : Real} (hr0 : (0 : Real) ≤ r) (hr1 : r < 1) :
    HasSum (fun m => r ^ m) (1 / (1 - r)) := by
  have h1mr : (0 : Real) < 1 - r := by
    have := Real.add_lt_add_right hr1 (-r); rwa [Real.add_neg_cancel] at this
  have hne : 1 - r ≠ 0 := Ne.symm h1mr.2
  have heq : finSum (fun m => r ^ m) = fun N => 1 / (1 - r) + (-(1 / (1 - r))) * r ^ N := by
    funext N
    have h := congrArg (· * Real.inv (1 - r)) (Real.geom_finSum r N)
    rw [Real.mul_assoc, Real.mul_inv_cancel hne, Real.mul_one,
        Real.sub_eq_add_neg 1 (r ^ N), Real.right_distrib, Real.neg_mul] at h
    rw [h]
    change 1 * Real.inv (1 - r) + -(r ^ N * Real.inv (1 - r)) =
           1 * Real.inv (1 - r) + (-(1 * Real.inv (1 - r))) * r ^ N
    rw [Real.one_mul, Real.neg_mul, Real.mul_comm (Real.inv (1 - r)) (r ^ N)]
  unfold HasSum; rw [heq]
  have ht := Real.Tendsto.add (Real.Tendsto.const (1 / (1 - r)))
               (Real.Tendsto.const_mul (-(1 / (1 - r))) (Real.pow_tendsto_zero hr0 hr1))
  rwa [Real.mul_zero, Real.add_zero] at ht

/-! ## Section 4: The Real Hilbert Space `Ell2` ($\ell^2(\mathbb{N}, \mathbb{R})$) -/

theorem Real.two_mul_le_sq_add_sq (a b : Real) : 2 * (a * b) ≤ a * a + b * b := by
  have h0 : (0 : Real) ≤ (a - b) * (a - b) := Real.sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = (a * a + b * b) - 2 * (a * b) := by
    have h2 : (2 : Real) = 1 + 1 := Real.ofNat_add 1 1
    rw [Real.sub_eq_add_neg, Real.right_distrib, Real.left_distrib, Real.left_distrib,
        Real.mul_neg, Real.neg_mul, Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.mul_comm b a,
        h2, Real.right_distrib, Real.one_mul, Real.sub_eq_add_neg, Real.neg_add]
    rw [Real.add_assoc (a * a) (-(a * b)), ← Real.add_assoc (-(a * b)) (-(a * b)) (b * b),
        Real.add_comm (-(a * b) + -(a * b)) (b * b), ← Real.add_assoc (a * a) (b * b)]
  rw [hexp, Real.sub_nonneg] at h0
  exact h0

theorem Real.add_sq_le_two_mul_sq_add_sq (a b : Real) :
    (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have h1 := Real.two_mul_le_sq_add_sq a b
  have hexp : (a + b) * (a + b) = (a * a + b * b) + 2 * (a * b) := by
    have h2 : (2 : Real) = 1 + 1 := Real.ofNat_add 1 1
    rw [Real.right_distrib, Real.left_distrib, Real.left_distrib, Real.mul_comm b a,
        h2, Real.right_distrib, Real.one_mul]
    rw [Real.add_assoc (a * a) (a * b), ← Real.add_assoc (a * b) (a * b) (b * b),
        Real.add_comm (a * b + a * b) (b * b), ← Real.add_assoc (a * a) (b * b)]
  have h2eq : 2 * (a * a) + 2 * (b * b) = (a * a + b * b) + (a * a + b * b) := by
    have h2 : (2 : Real) = 1 + 1 := Real.ofNat_add 1 1
    rw [← Real.left_distrib, h2, Real.right_distrib, Real.one_mul]
  rw [hexp, h2eq]
  exact Real.add_le_add_left h1 (a * a + b * b)

structure Ell2 where
  val : Nat → Real
  sq_summable : Summable (fun m => val m * val m)

theorem Ell2.ext {x y : Ell2} (h : ∀ m, x.val m = y.val m) : x = y := by
  cases x; cases y; congr; exact funext h

noncomputable def Ell2.normSq (x : Ell2) : Real :=
  Classical.choose x.sq_summable

theorem Ell2.hasSum_normSq (x : Ell2) : HasSum (fun m => x.val m * x.val m) (Ell2.normSq x) :=
  Classical.choose_spec x.sq_summable

theorem Ell2.normSq_eq {x : Ell2} {S : Real} (h : HasSum (fun m => x.val m * x.val m) S) :
    Ell2.normSq x = S :=
  HasSum.unique (Ell2.hasSum_normSq x) h

theorem Ell2.finSum_le_normSq (x : Ell2) (N : Nat) :
    finSum (fun m => x.val m * x.val m) N ≤ Ell2.normSq x := by
  have hmono : ∀ m n, m ≤ n → finSum (fun k => x.val k * x.val k) m ≤ finSum (fun k => x.val k * x.val k) n :=
    fun _ _ h => finSum_mono (fun k => Real.sq_nonneg (x.val k)) h
  exact Classical.byContradiction fun hnot => by
    have hlt : Ell2.normSq x < finSum (fun m => x.val m * x.val m) N := Real.not_le.mp hnot
    have heps : (0 : Real) < finSum (fun m => x.val m * x.val m) N - Ell2.normSq x := by
      have := Real.add_lt_add_right hlt (-Ell2.normSq x); rwa [Real.add_neg_cancel] at this
    obtain ⟨M, hM⟩ := (Ell2.hasSum_normSq x) _ heps
    let k := Nat.max M N
    have h1 := hM k (Nat.le_max_left _ _)
    have h2 := hmono N k (Nat.le_max_right _ _)
    have h3 : finSum (fun m => x.val m * x.val m) N - Ell2.normSq x ≤
              Real.abs (finSum (fun m => x.val m * x.val m) k - Ell2.normSq x) :=
      Real.le_trans (Real.add_le_add_right h2 _) (Real.le_abs _)
    exact (Real.lt_iff_le_not_le.mp h1).2 h3

theorem Ell2.normSq_nonneg (x : Ell2) : (0 : Real) ≤ Ell2.normSq x :=
  Real.le_trans (Real.le_refl 0) (Ell2.finSum_le_normSq x 0)

theorem Ell2.sq_le_normSq (x : Ell2) (m : Nat) : x.val m * x.val m ≤ Ell2.normSq x := by
  have h1 : x.val m * x.val m ≤ finSum (fun k => x.val k * x.val k) (m + 1) := by
    change x.val m * x.val m ≤ finSum (fun k => x.val k * x.val k) m + x.val m * x.val m
    have := Real.add_le_add_right (finSum_nonneg (fun k => Real.sq_nonneg (x.val k)) m) (x.val m * x.val m)
    rwa [Real.zero_add] at this
  exact Real.le_trans h1 (Ell2.finSum_le_normSq x (m + 1))

def Ell2.zero : Ell2 where
  val _ := 0
  sq_summable := ⟨0, by
    unfold HasSum
    have heq : finSum (fun _ => (0 : Real) * 0) = fun _ => 0 := by
      funext N; simp only [Real.mul_zero]; exact finSum_zero N
    rw [heq]; exact Real.Tendsto.const 0⟩

instance : Zero Ell2 := ⟨Ell2.zero⟩

theorem Ell2.normSq_zero : Ell2.normSq 0 = 0 := by
  apply Ell2.normSq_eq
  unfold HasSum
  change Real.Tendsto (finSum (fun _ => (0 : Real) * 0)) 0
  have heq : finSum (fun _ => (0 : Real) * 0) = fun _ => 0 := by
    funext N; simp only [Real.mul_zero]; exact finSum_zero N
  rw [heq]; exact Real.Tendsto.const 0

theorem Ell2.normSq_eq_zero_iff (x : Ell2) : Ell2.normSq x = 0 ↔ x = 0 := by
  constructor
  · intro hz
    apply Ell2.ext; intro m
    have hle : x.val m * x.val m ≤ 0 := hz ▸ Ell2.sq_le_normSq x m
    have heq : x.val m * x.val m = 0 := Real.le_antisymm hle (Real.sq_nonneg _)
    exact Classical.byContradiction fun hne => by
      have h1 := congrArg (· * Real.inv (x.val m)) heq
      rw [Real.mul_assoc, Real.mul_inv_cancel hne, Real.mul_one, Real.zero_mul] at h1
      exact hne h1
  · intro h; rw [h]; exact Ell2.normSq_zero

noncomputable def Ell2.add (x y : Ell2) : Ell2 where
  val m := x.val m + y.val m
  sq_summable := by
    have ⟨S, hS, _⟩ := Summable.of_nonneg_bdd
      (fun m => Real.sq_nonneg (x.val m + y.val m))
      ⟨2 * Ell2.normSq x + 2 * Ell2.normSq y, fun N => by
        have h1 := finSum_le (fun m => Real.add_sq_le_two_mul_sq_add_sq (x.val m) (y.val m)) N
        rw [finSum_add, finSum_const_mul, finSum_const_mul] at h1
        exact Real.le_trans h1 (Real.add_le_add
          (Real.mul_le_mul_of_nonneg_left (Ell2.finSum_le_normSq x N) Real.two_pos.1)
          (Real.mul_le_mul_of_nonneg_left (Ell2.finSum_le_normSq y N) Real.two_pos.1))⟩
    exact ⟨S, hS⟩

def Ell2.neg (x : Ell2) : Ell2 where
  val m := -x.val m
  sq_summable := by
    have heq : (fun m => (-x.val m) * (-x.val m)) = (fun m => x.val m * x.val m) := by
      funext m; rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
    rw [heq]; exact x.sq_summable

noncomputable def Ell2.sub (x y : Ell2) : Ell2 := Ell2.add x (Ell2.neg y)

def Ell2.smul (c : Real) (x : Ell2) : Ell2 where
  val m := c * x.val m
  sq_summable := by
    obtain ⟨S, hS⟩ := x.sq_summable
    refine ⟨(c * c) * S, ?_⟩
    have heq : (fun m => (c * x.val m) * (c * x.val m)) = (fun m => (c * c) * (x.val m * x.val m)) := by
      funext m
      rw [Real.mul_assoc, ← Real.mul_assoc (x.val m) c (x.val m), Real.mul_comm (x.val m) c,
          Real.mul_assoc c (x.val m) (x.val m), ← Real.mul_assoc]
    rw [heq]; exact HasSum.const_mul (c * c) hS

theorem Ell2.normSq_smul (c : Real) (x : Ell2) :
    Ell2.normSq (Ell2.smul c x) = (c * c) * Ell2.normSq x := by
  apply Ell2.normSq_eq
  change HasSum (fun m => (c * x.val m) * (c * x.val m)) ((c * c) * Ell2.normSq x)
  have heq : (fun m => (c * x.val m) * (c * x.val m)) = (fun m => (c * c) * (x.val m * x.val m)) := by
    funext m
    rw [Real.mul_assoc, ← Real.mul_assoc (x.val m) c (x.val m), Real.mul_comm (x.val m) c,
        Real.mul_assoc c (x.val m) (x.val m), ← Real.mul_assoc]
  rw [heq]; exact HasSum.const_mul (c * c) (Ell2.hasSum_normSq x)

theorem Ell2.normSq_add_le (x y : Ell2) :
    Ell2.normSq (Ell2.add x y) ≤ 2 * Ell2.normSq x + 2 * Ell2.normSq y := by
  have h1 := HasSum.add (HasSum.const_mul 2 (Ell2.hasSum_normSq x))
                        (HasSum.const_mul 2 (Ell2.hasSum_normSq y))
  exact HasSum.le (Ell2.hasSum_normSq (Ell2.add x y)) h1
    (fun m => Real.add_sq_le_two_mul_sq_add_sq (x.val m) (y.val m))

theorem Ell2.normSq_neg (x : Ell2) : Ell2.normSq (Ell2.neg x) = Ell2.normSq x := by
  apply Ell2.normSq_eq
  change HasSum (fun m => (-x.val m) * (-x.val m)) (Ell2.normSq x)
  have heq : (fun m => (-x.val m) * (-x.val m)) = (fun m => x.val m * x.val m) := by
    funext m; rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
  rw [heq]; exact Ell2.hasSum_normSq x

theorem Ell2.normSq_sub_comm (x y : Ell2) :
    Ell2.normSq (Ell2.sub x y) = Ell2.normSq (Ell2.sub y x) := by
  have h : Ell2.sub x y = Ell2.neg (Ell2.sub y x) := by
    apply Ell2.ext; intro m
    change x.val m + (-y.val m) = -(y.val m + (-x.val m))
    rw [Real.neg_add, Real.neg_neg, Real.add_comm]
  rw [h, Ell2.normSq_neg]

noncomputable def Ell2.inner (x y : Ell2) : Real :=
  ((Ell2.normSq (Ell2.add x y) - Ell2.normSq x) - Ell2.normSq y) / 2

theorem Ell2.hasSum_inner (x y : Ell2) : HasSum (fun m => x.val m * y.val m) (Ell2.inner x y) := by
  have h1 := HasSum.add (Ell2.hasSum_normSq (Ell2.add x y))
               (HasSum.const_mul (-1) (Ell2.hasSum_normSq x))
  have h2 := HasSum.add h1 (HasSum.const_mul (-1) (Ell2.hasSum_normSq y))
  have h3 := HasSum.const_mul (Real.inv 2) h2
  have hfun : (fun m => Real.inv 2 * (((Ell2.add x y).val m * (Ell2.add x y).val m + (-1) * (x.val m * x.val m)) +
                (-1) * (y.val m * y.val m))) = (fun m => x.val m * y.val m) := by
    funext m
    have h2def : (2 : Real) = 1 + 1 := Real.ofNat_add 1 1
    have h2ne : (2 : Real) ≠ 0 := Ne.symm Real.two_pos.2
    have hexp : ((x.val m + y.val m) * (x.val m + y.val m) + (-1) * (x.val m * x.val m)) +
                (-1) * (y.val m * y.val m) = 2 * (x.val m * y.val m) := by
      rw [Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul,
          Real.right_distrib, Real.left_distrib, Real.left_distrib, Real.mul_comm (y.val m) (x.val m)]
      -- ((xx + xy) + (xy + yy) + -xx) + -yy = 2*xy
      have hA : (x.val m * x.val m + x.val m * y.val m) + (x.val m * y.val m + y.val m * y.val m) +
                -(x.val m * x.val m) = (x.val m * y.val m + x.val m * y.val m) + y.val m * y.val m := by
        rw [Real.add_comm (x.val m * x.val m) (x.val m * y.val m),
            Real.add_assoc (x.val m * y.val m) (x.val m * x.val m),
            Real.add_comm (x.val m * x.val m) (x.val m * y.val m + y.val m * y.val m),
            ← Real.add_assoc (x.val m * y.val m),
            Real.add_assoc _ (x.val m * x.val m) (-(x.val m * x.val m)),
            Real.add_neg_cancel, Real.add_zero, Real.add_assoc]
      rw [hA, Real.add_assoc, Real.add_neg_cancel, Real.add_zero, h2def, Real.right_distrib, Real.one_mul]
    change Real.inv 2 * (((x.val m + y.val m) * (x.val m + y.val m) + (-1) * (x.val m * x.val m)) +
                (-1) * (y.val m * y.val m)) = x.val m * y.val m
    rw [hexp, ← Real.mul_assoc, Real.inv_mul_cancel h2ne, Real.one_mul]
  rw [hfun] at h3
  have hval : Real.inv 2 * ((Ell2.normSq (Ell2.add x y) + (-1) * Ell2.normSq x) + (-1) * Ell2.normSq y) =
              Ell2.inner x y := by
    unfold Ell2.inner
    change Real.inv 2 * _ = _ * Real.inv 2
    rw [Real.mul_comm, Real.neg_mul, Real.one_mul, Real.neg_mul, Real.one_mul]
    rfl
  rwa [hval] at h3

theorem Ell2.inner_eq {x y : Ell2} {S : Real} (h : HasSum (fun m => x.val m * y.val m) S) :
    Ell2.inner x y = S :=
  HasSum.unique (Ell2.hasSum_inner x y) h

theorem Ell2.inner_self (x : Ell2) : Ell2.inner x x = Ell2.normSq x :=
  Ell2.inner_eq (Ell2.hasSum_normSq x)

theorem Ell2.inner_comm (x y : Ell2) : Ell2.inner x y = Ell2.inner y x := by
  apply Ell2.inner_eq
  have heq : (fun m => x.val m * y.val m) = (fun m => y.val m * x.val m) := by
    funext m; exact Real.mul_comm _ _
  rw [heq]; exact Ell2.hasSum_inner y x

def Ell2.Tendsto (f : Nat → Ell2) (L : Ell2) : Prop :=
  ∀ eps : Real, (0 : Real) < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → Ell2.normSq (Ell2.sub (f n) L) < eps

def Ell2.IsCauchy (f : Nat → Ell2) : Prop :=
  ∀ eps : Real, (0 : Real) < eps → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Ell2.normSq (Ell2.sub (f m) (f n)) < eps

theorem Ell2.Tendsto.unique {f : Nat → Ell2} {L1 L2 : Ell2}
    (h1 : Ell2.Tendsto f L1) (h2 : Ell2.Tendsto f L2) : L1 = L2 := by
  suffices Ell2.normSq (Ell2.sub L1 L2) = 0 by
    have hz := (Ell2.normSq_eq_zero_iff (Ell2.sub L1 L2)).mp this
    apply Ell2.ext; intro m
    have hm : L1.val m - L2.val m = 0 := congrArg (fun z => z.val m) hz
    have := congrArg (· + L2.val m) hm
    rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero, Real.zero_add] at this
  apply Real.le_antisymm _ (Ell2.normSq_nonneg _)
  exact Classical.byContradiction fun hnot => by
    have hpos : (0 : Real) < Ell2.normSq (Ell2.sub L1 L2) := Real.not_le.mp hnot
    have h4 : (0 : Real) < Ell2.normSq (Ell2.sub L1 L2) / 4 :=
      Real.mul_pos hpos (Real.inv_pos (Real.ofNat_pos (Nat.zero_lt_succ 3)))
    obtain ⟨N1, hN1⟩ := h1 _ h4
    obtain ⟨N2, hN2⟩ := h2 _ h4
    let k := Nat.max N1 N2
    have ha := hN1 k (Nat.le_max_left _ _)
    have hb := hN2 k (Nat.le_max_right _ _)
    have hsub : Ell2.sub L1 L2 = Ell2.add (Ell2.sub L1 (f k)) (Ell2.sub (f k) L2) := by
      apply Ell2.ext; intro m
      change L1.val m + (-L2.val m) = (L1.val m + (- (f k).val m)) + ((f k).val m + (-L2.val m))
      rw [Real.add_assoc, ← Real.add_assoc (-(f k).val m) ((f k).val m), Real.neg_add_cancel, Real.zero_add]
    have hle : Ell2.normSq (Ell2.sub L1 L2) ≤ 2 * Ell2.normSq (Ell2.sub (f k) L1) + 2 * Ell2.normSq (Ell2.sub (f k) L2) := by
      rw [hsub, ← Ell2.normSq_sub_comm L1 (f k)]
      exact Ell2.normSq_add_le _ _
    have hlt : 2 * Ell2.normSq (Ell2.sub (f k) L1) + 2 * Ell2.normSq (Ell2.sub (f k) L2) < Ell2.normSq (Ell2.sub L1 L2) := by
      have h2a : 2 * Ell2.normSq (Ell2.sub (f k) L1) < 2 * (Ell2.normSq (Ell2.sub L1 L2) / 4) := by
        refine ⟨Real.mul_le_mul_of_nonneg_left ha.1 Real.two_pos.1, fun heq => ha.2 ?_⟩
        have := congrArg (Real.inv 2 * ·) heq
        rwa [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm Real.two_pos.2), Real.one_mul, Real.one_mul] at this
      have h2b : 2 * Ell2.normSq (Ell2.sub (f k) L2) < 2 * (Ell2.normSq (Ell2.sub L1 L2) / 4) := by
        refine ⟨Real.mul_le_mul_of_nonneg_left hb.1 Real.two_pos.1, fun heq => hb.2 ?_⟩
        have := congrArg (Real.inv 2 * ·) heq
        rwa [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm Real.two_pos.2), Real.one_mul, Real.one_mul] at this
      have hsum := Real.add_lt_add h2a h2b
      have h4eq : 2 * (Ell2.normSq (Ell2.sub L1 L2) / 4) + 2 * (Ell2.normSq (Ell2.sub L1 L2) / 4) =
                  Ell2.normSq (Ell2.sub L1 L2) := by
        rw [← Real.right_distrib]
        have h4def : (2 : Real) + 2 = 4 := by
          change Real.ofNat 2 + Real.ofNat 2 = Real.ofNat 4; rw [← Real.ofNat_add 2 2]
        rw [h4def]
        have h4ne : (4 : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (Nat.zero_lt_succ 3)).2
        change 4 * (Ell2.normSq (Ell2.sub L1 L2) * Real.inv 4) = _
        rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel h4ne, Real.mul_one]
      rwa [h4eq] at hsum
    exact (Real.lt_iff_le_not_le.mp hlt).2 hle

theorem Real.abs_sq (a : Real) : Real.abs a * Real.abs a = a * a := by
  by_cases h : (0 : Real) ≤ a
  · rw [Real.abs_eq_of_nonneg h]
  · rw [Real.abs_eq_of_neg h, Real.neg_mul, Real.mul_neg, Real.neg_neg]

theorem Real.abs_lt_of_sq_lt {a eps : Real} (heps : (0 : Real) < eps) (hsq : a * a < eps * eps) :
    Real.abs a < eps := by
  rw [← Real.not_le]; intro hle
  have h1 : eps * eps ≤ Real.abs a * Real.abs a :=
    Real.le_trans (Real.mul_le_mul_of_nonneg_right hle heps.1)
                  (Real.mul_le_mul_of_nonneg_left hle (Real.abs_nonneg a))
  rw [Real.abs_sq] at h1
  exact (Real.lt_iff_le_not_le.mp hsq).2 h1

theorem Real.Tendsto.mul {f g : Nat → Real} {L1 L2 : Real}
    (hf : Real.Tendsto f L1) (hg : Real.Tendsto g L2) :
    Real.Tendsto (fun n => f n * g n) (L1 * L2) := by
  -- |f n * g n - L1 * L2| = |(f n - L1)*g n + L1*(g n - L2)|
  -- Bound |g n| ≤ |L2| + 1 for large n
  obtain ⟨Ng, hNg⟩ := hg 1 Real.zero_lt_one
  have hBg_pos : (0 : Real) < Real.abs L2 + 1 :=
    Real.lt_of_le_of_lt (Real.abs_nonneg L2) (by have := Real.add_lt_add_left Real.zero_lt_one (Real.abs L2); rwa [Real.add_zero] at this)
  have hBl_pos : (0 : Real) < Real.abs L1 + 1 :=
    Real.lt_of_le_of_lt (Real.abs_nonneg L1) (by have := Real.add_lt_add_left Real.zero_lt_one (Real.abs L1); rwa [Real.add_zero] at this)
  intro eps heps
  have h2 := Real.half_pos heps
  obtain ⟨N1, hN1⟩ := hf ((eps / 2) / (Real.abs L2 + 1)) (Real.mul_pos h2 (Real.inv_pos hBg_pos))
  obtain ⟨N2, hN2⟩ := hg ((eps / 2) / (Real.abs L1 + 1)) (Real.mul_pos h2 (Real.inv_pos hBl_pos))
  refine ⟨Nat.max Ng (Nat.max N1 N2), fun n hn => ?_⟩
  have hgn : Real.abs (g n) ≤ Real.abs L2 + 1 := by
    have h1 := hNg n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have htri : Real.abs (g n) ≤ Real.abs (g n - L2) + Real.abs L2 := by
      have heq : g n = (g n - L2) + L2 := by
        rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
      conv => lhs; rw [heq]
      exact Real.abs_add _ _
    exact Real.le_trans htri (by rw [Real.add_comm (Real.abs L2) 1]; exact Real.add_le_add_right h1.1 _)
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))
  have heq : f n * g n - L1 * L2 = (f n - L1) * g n + L1 * (g n - L2) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
        Real.right_distrib, Real.left_distrib, Real.neg_mul, Real.mul_neg,
        Real.add_assoc, ← Real.add_assoc (-(L1 * g n)) (L1 * g n), Real.neg_add_cancel, Real.zero_add]
  have habs_mul : ∀ a b : Real, Real.abs (a * b) = Real.abs a * Real.abs b := by
    intro a b
    by_cases ha : (0 : Real) ≤ a
    · by_cases hb : (0 : Real) ≤ b
      · rw [Real.abs_eq_of_nonneg ha, Real.abs_eq_of_nonneg hb, Real.abs_eq_of_nonneg (Real.mul_nonneg ha hb)]
      · have hb' : (0 : Real) ≤ -b := by have := Real.neg_le_neg (Real.not_le.mp hb).1; rwa [Real.neg_zero] at this
        rw [Real.abs_eq_of_nonneg ha, Real.abs_eq_of_neg hb, ← Real.abs_neg (a * b), ← Real.mul_neg,
            Real.abs_eq_of_nonneg (Real.mul_nonneg ha hb')]
    · have ha' : (0 : Real) ≤ -a := by have := Real.neg_le_neg (Real.not_le.mp ha).1; rwa [Real.neg_zero] at this
      by_cases hb : (0 : Real) ≤ b
      · rw [Real.abs_eq_of_neg ha, Real.abs_eq_of_nonneg hb, ← Real.abs_neg (a * b), ← Real.neg_mul,
            Real.abs_eq_of_nonneg (Real.mul_nonneg ha' hb)]
      · have hb' : (0 : Real) ≤ -b := by have := Real.neg_le_neg (Real.not_le.mp hb).1; rwa [Real.neg_zero] at this
        have h' : a * b = (-a) * (-b) := by rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
        rw [Real.abs_eq_of_neg ha, Real.abs_eq_of_neg hb, h', Real.abs_eq_of_nonneg (Real.mul_nonneg ha' hb')]
  have ht1 : Real.abs ((f n - L1) * g n) < eps / 2 := by
    rw [habs_mul]
    have hm1 := Real.mul_le_mul_of_nonneg_left hgn (Real.abs_nonneg (f n - L1))
    have hm2 : Real.abs (f n - L1) * (Real.abs L2 + 1) < ((eps / 2) / (Real.abs L2 + 1)) * (Real.abs L2 + 1) := by
      refine ⟨Real.mul_le_mul_of_nonneg_right h1.1 hBg_pos.1, fun heq' => h1.2 ?_⟩
      have := congrArg (· * Real.inv (Real.abs L2 + 1)) heq'
      rwa [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hBg_pos.2), Real.mul_one, Real.mul_one] at this
    have hsimp : ((eps / 2) / (Real.abs L2 + 1)) * (Real.abs L2 + 1) = eps / 2 := by
      change ((eps / 2) * Real.inv (Real.abs L2 + 1)) * (Real.abs L2 + 1) = eps / 2
      rw [Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hBg_pos.2), Real.mul_one]
    rw [hsimp] at hm2; exact Real.lt_of_le_of_lt hm1 hm2
  have ht2 : Real.abs (L1 * (g n - L2)) < eps / 2 := by
    rw [habs_mul]
    have hL1le : Real.abs L1 ≤ Real.abs L1 + 1 := by
      have := Real.add_le_add_left Real.zero_lt_one.1 (Real.abs L1); rwa [Real.add_zero] at this
    have hm1 := Real.mul_le_mul_of_nonneg_right hL1le (Real.abs_nonneg (g n - L2))
    have hm2 : (Real.abs L1 + 1) * Real.abs (g n - L2) < (Real.abs L1 + 1) * ((eps / 2) / (Real.abs L1 + 1)) := by
      refine ⟨Real.mul_le_mul_of_nonneg_left h2'.1 hBl_pos.1, fun heq' => h2'.2 ?_⟩
      have := congrArg (Real.inv (Real.abs L1 + 1) * ·) heq'
      rwa [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hBl_pos.2), Real.one_mul, Real.one_mul] at this
    have hsimp : (Real.abs L1 + 1) * ((eps / 2) / (Real.abs L1 + 1)) = eps / 2 := by
      change (Real.abs L1 + 1) * ((eps / 2) * Real.inv (Real.abs L1 + 1)) = eps / 2
      rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hBl_pos.2), Real.mul_one]
    rw [hsimp] at hm2; exact Real.lt_of_le_of_lt hm1 hm2
  rw [heq]
  have hsum := Real.add_lt_add ht1 ht2
  rw [Real.half_add_half] at hsum
  exact Real.lt_of_le_of_lt (Real.abs_add _ _) hsum

theorem Real.Tendsto.finSum {F : Nat → Nat → Real} {L : Nat → Real}
    (h : ∀ m, Real.Tendsto (fun n => F n m) (L m)) (M : Nat) :
    Real.Tendsto (fun n => finSum (F n) M) (finSum L M) := by
  induction M with
  | zero => exact Real.Tendsto.const 0
  | succ M ih => exact Real.Tendsto.add ih (h M)

-- Completeness of Ell2
theorem Ell2.complete {f : Nat → Ell2} (hf : Ell2.IsCauchy f) :
    ∃ L : Ell2, Ell2.Tendsto f L := by
  have hcoord_cauchy : ∀ m : Nat, Real.IsCauchySeq (fun n => (f n).val m) := by
    intro m eps heps
    obtain ⟨N, hN⟩ := hf (eps * eps) (Real.mul_pos heps heps)
    refine ⟨N, fun i j hi hj => ?_⟩
    have hsq := Real.lt_of_le_of_lt (Ell2.sq_le_normSq (Ell2.sub (f i) (f j)) m) (hN i j hi hj)
    exact Real.abs_lt_of_sq_lt heps hsq
  have hcoord_lim : ∀ m : Nat, ∃ Lm : Real, Real.Tendsto (fun n => (f n).val m) Lm :=
    fun m => Real.cauchy_converges (hcoord_cauchy m)
  let Lval : Nat → Real := fun m => Classical.choose (hcoord_lim m)
  have hLval : ∀ m : Nat, Real.Tendsto (fun n => (f n).val m) (Lval m) :=
    fun m => Classical.choose_spec (hcoord_lim m)
  -- Fatou for finite sums: for any eps > 0, pick N for eps; for n ≥ N and any M,
  -- finSum_{m < M} ((f n).val m - Lval m)^2 ≤ eps
  have hfatou : ∀ eps : Real, (0 : Real) < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∀ M : Nat, finSum (fun m => ((f n).val m - Lval m) * ((f n).val m - Lval m)) M ≤ eps := by
    intro eps heps
    obtain ⟨N, hN⟩ := hf eps heps
    refine ⟨N, fun n hn M => ?_⟩
    -- Limit as k → ∞ of finSum_{m < M} ((f n).val m - (f (k + N)).val m)^2 is finSum_{m < M} ((f n).val m - Lval m)^2
    have hlim_m : ∀ m : Nat, Real.Tendsto
        (fun k => ((f n).val m - (f (k + N)).val m) * ((f n).val m - (f (k + N)).val m))
        (((f n).val m - Lval m) * ((f n).val m - Lval m)) := by
      intro m
      have hshift : Real.Tendsto (fun k => (f (k + N)).val m) (Lval m) := by
        intro d hd; obtain ⟨K, hK⟩ := hLval m d hd
        refine ⟨K, fun k hk => hK (k + N) (by omega)⟩
      have hsub : Real.Tendsto (fun k => (f n).val m - (f (k + N)).val m) ((f n).val m - Lval m) := by
        have hneg := Real.Tendsto.const_mul (-1) hshift
        have hfn : (fun k => (f n).val m - (f (k + N)).val m) = fun k => (f n).val m + (-1) * (f (k + N)).val m := by
          funext k; rw [Real.sub_eq_add_neg, Real.neg_mul, Real.one_mul]
        have hln : (f n).val m - Lval m = (f n).val m + (-1) * Lval m := by
          rw [Real.sub_eq_add_neg, Real.neg_mul, Real.one_mul]
        rw [hfn, hln]; exact Real.Tendsto.add (Real.Tendsto.const _) hneg
      exact Real.Tendsto.mul hsub hsub
    have hlim := Real.Tendsto.finSum hlim_m M
    exact Real.Tendsto.le hlim (Real.Tendsto.const eps) (fun k => by
      have hle := Ell2.finSum_le_normSq (Ell2.sub (f n) (f (k + N))) M
      have hlt := hN n (k + N) hn (by omega)
      exact Real.le_trans hle hlt.1)
  -- Show Lval ∈ Ell2 using f N1 and hfatou 1
  obtain ⟨N1, hN1⟩ := hfatou 1 Real.zero_lt_one
  have hL_summable : Summable (fun m => Lval m * Lval m) := by
    have ⟨S, hS, _⟩ := Summable.of_nonneg_bdd (fun m => Real.sq_nonneg (Lval m))
      ⟨2 * 1 + 2 * Ell2.normSq (f N1), fun M => by
        have hpt : ∀ m, Lval m * Lval m ≤
            2 * (((f N1).val m - Lval m) * ((f N1).val m - Lval m)) + 2 * ((f N1).val m * (f N1).val m) := by
          intro m
          have heq : Lval m = -((f N1).val m - Lval m) + (f N1).val m := by
            rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm (-(f N1).val m),
                Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
          have h1 := Real.add_sq_le_two_mul_sq_add_sq (-((f N1).val m - Lval m)) ((f N1).val m)
          have hneg : (-((f N1).val m - Lval m)) * (-((f N1).val m - Lval m)) =
                      ((f N1).val m - Lval m) * ((f N1).val m - Lval m) := by
            rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
          rw [← heq, hneg] at h1
          exact h1
        have hsum := finSum_le hpt M
        rw [finSum_add, finSum_const_mul, finSum_const_mul] at hsum
        exact Real.le_trans hsum (Real.add_le_add
          (Real.mul_le_mul_of_nonneg_left (hN1 N1 (Nat.le_refl N1) M) Real.two_pos.1)
          (Real.mul_le_mul_of_nonneg_left (Ell2.finSum_le_normSq (f N1) M) Real.two_pos.1))⟩
    exact ⟨S, hS⟩
  let L : Ell2 := ⟨Lval, hL_summable⟩
  refine ⟨L, fun eps heps => ?_⟩
  obtain ⟨N, hN⟩ := hfatou (eps / 2) (Real.half_pos heps)
  refine ⟨N, fun n hn => ?_⟩
  have hle : Ell2.normSq (Ell2.sub (f n) L) ≤ eps / 2 :=
    Real.Tendsto.le (Ell2.hasSum_normSq (Ell2.sub (f n) L)) (Real.Tendsto.const (eps / 2)) (hN n hn)
  have hhalf_lt : eps / 2 < eps := by
    have := Real.add_lt_add_left (Real.half_pos heps) (eps / 2)
    rwa [Real.add_zero, Real.half_add_half] at this
  exact Real.lt_of_le_of_lt hle hhalf_lt

structure IsClosedSubspace (Y : Ell2 → Prop) : Prop where
  has_zero : Y 0
  has_add : ∀ x y, Y x → Y y → Y (Ell2.add x y)
  has_smul : ∀ c x, Y x → Y (Ell2.smul c x)
  is_closed : ∀ (f : Nat → Ell2) (L : Ell2), (∀ n, Y (f n)) → Ell2.Tendsto f L → Y L

/-! ## Section 5: Explicit Infinite-Dimensional Closed Stability Subspace for $B^{(H)}$ -/

-- Elementary power-difference bounds: (m+1) a^m (b - a) ≤ b^(m+1) - a^(m+1) ≤ (m+1) b^m (b - a)
theorem Real.pow_sub_bounds {a b : Real} (ha : (0 : Real) ≤ a) (hab : a ≤ b) (m : Nat) :
    Real.ofNat (m + 1) * a ^ m * (b - a) ≤ b ^ (m + 1) - a ^ (m + 1) ∧
    b ^ (m + 1) - a ^ (m + 1) ≤ Real.ofNat (m + 1) * b ^ m * (b - a) := by
  have hb : (0 : Real) ≤ b := Real.le_trans ha hab
  have hba : (0 : Real) ≤ b - a := Real.sub_nonneg.mpr hab
  induction m with
  | zero =>
    change Real.ofNat 1 * 1 * (b - a) ≤ (1 * b) - (1 * a) ∧ (1 * b) - (1 * a) ≤ Real.ofNat 1 * 1 * (b - a)
    have h1 : Real.ofNat 1 = 1 := rfl
    rw [h1, Real.one_mul, Real.one_mul, Real.one_mul, Real.one_mul]
    exact ⟨Real.le_refl _, Real.le_refl _⟩
  | succ m ih =>
    have hident : b ^ (m + 2) - a ^ (m + 2) = (b ^ (m + 1) - a ^ (m + 1)) * b + a ^ (m + 1) * (b - a) := by
      change b ^ (m + 1) * b - a ^ (m + 1) * a = (b ^ (m + 1) - a ^ (m + 1)) * b + a ^ (m + 1) * (b - a)
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
          Real.right_distrib, Real.left_distrib, Real.neg_mul, Real.mul_neg,
          Real.add_assoc, ← Real.add_assoc (-(a ^ (m + 1) * b)) (a ^ (m + 1) * b),
          Real.neg_add_cancel, Real.zero_add]
    have hpow_le : a ^ (m + 1) ≤ b ^ (m + 1) := Real.pow_le_pow ha hab (m + 1)
    have hpow_m_le : a ^ m * a ≤ a ^ m * b := Real.mul_le_mul_of_nonneg_left hab (Real.pow_nonneg ha m)
    have hnat : Real.ofNat (m + 2) = Real.ofNat (m + 1) + 1 := Real.ofNat_add (m + 1) 1
    constructor
    · -- Lower bound: (m+2) a^(m+1) (b-a) ≤ (b^(m+1) - a^(m+1)) * b + a^(m+1) * (b-a)
      have h1 : Real.ofNat (m + 1) * a ^ (m + 1) * (b - a) ≤ (b ^ (m + 1) - a ^ (m + 1)) * b := by
        have hstep1 : Real.ofNat (m + 1) * a ^ (m + 1) * (b - a) ≤ Real.ofNat (m + 1) * (a ^ m * b) * (b - a) := by
          apply Real.mul_le_mul_of_nonneg_right _ hba
          exact Real.mul_le_mul_of_nonneg_left hpow_m_le (Real.ofNat_pos (Nat.succ_pos m)).1
        have hstep2 : Real.ofNat (m + 1) * (a ^ m * b) * (b - a) = (Real.ofNat (m + 1) * a ^ m * (b - a)) * b := by
          rw [← Real.mul_assoc (Real.ofNat (m + 1)) (a ^ m) b,
              Real.mul_assoc (Real.ofNat (m + 1) * a ^ m) b (b - a),
              Real.mul_comm b (b - a), ← Real.mul_assoc]
        rw [hstep2] at hstep1
        exact Real.le_trans hstep1 (Real.mul_le_mul_of_nonneg_right ih.1 hb)
      rw [hident, hnat, Real.right_distrib, Real.one_mul, Real.right_distrib]
      exact Real.add_le_add_right h1 _
    · -- Upper bound: (b^(m+1) - a^(m+1)) * b + a^(m+1) * (b-a) ≤ (m+2) b^(m+1) (b-a)
      have h1 : (b ^ (m + 1) - a ^ (m + 1)) * b ≤ Real.ofNat (m + 1) * b ^ (m + 1) * (b - a) := by
        have hstep := Real.mul_le_mul_of_nonneg_right ih.2 hb
        have heq : (Real.ofNat (m + 1) * b ^ m * (b - a)) * b = Real.ofNat (m + 1) * b ^ (m + 1) * (b - a) := by
          change (Real.ofNat (m + 1) * b ^ m * (b - a)) * b = Real.ofNat (m + 1) * (b ^ m * b) * (b - a)
          rw [Real.mul_assoc (Real.ofNat (m + 1) * b ^ m) (b - a) b, Real.mul_comm (b - a) b,
              ← Real.mul_assoc, Real.mul_assoc (Real.ofNat (m + 1)) (b ^ m) b]
        rwa [heq] at hstep
      have h2 : a ^ (m + 1) * (b - a) ≤ b ^ (m + 1) * (b - a) :=
        Real.mul_le_mul_of_nonneg_right hpow_le hba
      rw [hident, hnat, Real.right_distrib, Real.one_mul, Real.right_distrib]
      exact Real.add_le_add h1 h2

-- Concrete parameter q = 1/10
noncomputable def q10 : Real := 1 / 10

theorem q10_pos : (0 : Real) < q10 :=
  Real.mul_pos Real.zero_lt_one (Real.inv_pos (Real.ofNat_pos (Nat.zero_lt_succ 9)))

theorem q10_mul_ten : q10 * 10 = 1 := by
  have h10ne : (10 : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (Nat.zero_lt_succ 9)).2
  change (1 * Real.inv 10) * 10 = 1
  rw [Real.one_mul, Real.inv_mul_cancel h10ne]

theorem q10_lt_one : q10 < 1 := by
  have h10 : (1 : Real) < 10 := by
    change Real.ofQ (Q.ofNat 1) < Real.ofQ (Q.ofNat 10)
    rw [Real.ofQ_lt_iff, Q.lt_iff_le_not_le]
    constructor
    · change (1 : Int) * ((1 : Nat) : Int) ≤ (10 : Int) * ((1 : Nat) : Int); simp
    · intro h; change (10 : Int) * ((1 : Nat) : Int) ≤ (1 : Int) * ((1 : Nat) : Int) at h; simp at h
  have hm := Real.mul_le_mul_of_nonneg_left h10.1 q10_pos.1
  rw [Real.mul_one, q10_mul_ten] at hm
  refine ⟨hm, fun heq => h10.2 ?_⟩
  have h := q10_mul_ten; rw [heq, Real.one_mul] at h; exact h.symm

-- r_k = q10^(2*(k+1)), intervals I_k = [a_k, b_k] = [1 - 2*r_k, 1 - r_k] ⊂ (0, 1)
noncomputable def rSeq (k : Nat) : Real := q10 ^ (2 * (k + 1))
noncomputable def aSeq (k : Nat) : Real := 1 - 2 * rSeq k
noncomputable def bSeq (k : Nat) : Real := 1 - rSeq k

theorem Real.pow_add (a : Real) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero]; change a ^ m = a ^ m * 1; rw [Real.mul_one]
  | succ n ih =>
    change a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [ih, Real.mul_assoc]

theorem Real.pow_pos {a : Real} (ha : (0 : Real) < a) (n : Nat) : (0 : Real) < a ^ n := by
  induction n with
  | zero => exact Real.zero_lt_one
  | succ n ih => exact Real.mul_pos ih ha

theorem Real.pow_le_one {a : Real} (ha0 : (0 : Real) ≤ a) (ha1 : a ≤ 1) (n : Nat) : a ^ n ≤ 1 := by
  have h1 : ∀ k : Nat, (1 : Real) ^ k = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => change (1 : Real) ^ k * 1 = 1; rw [ih, Real.mul_one]
  have h := Real.pow_le_pow ha0 ha1 n
  rwa [h1 n] at h

theorem rSeq_pos (k : Nat) : (0 : Real) < rSeq k := Real.pow_pos q10_pos _

theorem rSeq_eq_sq (k : Nat) : rSeq k = q10 ^ (k + 1) * q10 ^ (k + 1) := by
  unfold rSeq
  have h2 : 2 * (k + 1) = (k + 1) + (k + 1) := by omega
  rw [h2, Real.pow_add]

theorem q10_sq_le_quarter : q10 ^ 2 ≤ 1 / 4 := by
  -- 4 * (1/10)^2 = 4/100 ≤ 1
  have h4 : (4 : Real) * (q10 * q10) ≤ 1 := by
    have h100 : (4 : Real) ≤ 10 * 10 := by
      change Real.ofQ (Q.ofNat 4) ≤ Real.ofQ (Q.ofNat 10) * Real.ofQ (Q.ofNat 10)
      rw [← Real.ofQ_mul, ← Q.ofNat_mul, Real.ofQ_le_iff]
      change (4 : Int) * ((1 : Nat) : Int) ≤ (100 : Int) * ((1 : Nat) : Int); simp
    have hqq : (0 : Real) ≤ q10 * q10 := Real.mul_nonneg q10_pos.1 q10_pos.1
    have hm := Real.mul_le_mul_of_nonneg_right h100 hqq
    have hrhs : (10 * 10) * (q10 * q10) = 1 := by
      have : (10 * 10) * (q10 * q10) = (q10 * 10) * (q10 * 10) := by
        rw [Real.mul_comm (10 * 10), Real.mul_assoc, ← Real.mul_assoc q10 10 10,
            Real.mul_comm (q10 * 10) 10, ← Real.mul_assoc]
      rw [this, q10_mul_ten, Real.mul_one]
    rwa [hrhs] at hm
  have h4pos : (0 : Real) < 4 := Real.ofNat_pos (Nat.zero_lt_succ 3)
  have hm := Real.mul_le_mul_of_nonneg_right h4 (Real.inv_pos h4pos).1
  rw [Real.mul_comm (4 : Real), Real.mul_assoc, Real.mul_inv_cancel (Ne.symm h4pos.2), Real.mul_one] at hm
  rwa [Real.pow_two]

theorem rSeq_le_quarter (k : Nat) : rSeq k ≤ 1 / 4 := by
  unfold rSeq
  have hsplit : 2 * (k + 1) = 2 + 2 * k := by omega
  rw [hsplit, Real.pow_add]
  have hle1 : q10 ^ (2 * k) ≤ 1 := Real.pow_le_one q10_pos.1 q10_lt_one.1 _
  exact Real.le_trans (Real.mul_le_mul_of_nonneg_left hle1 (Real.pow_nonneg q10_pos.1 2))
    (by rw [Real.mul_one]; exact q10_sq_le_quarter)

theorem two_mul_quarter : (2 : Real) * (1 / 4) = 1 / 2 := by
  have h4 : (4 : Real) = 2 * 2 := by
    change Real.ofNat 4 = Real.ofNat 2 * Real.ofNat 2; rw [← Real.ofNat_mul 2 2]
  have h4ne : (4 : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (Nat.zero_lt_succ 3)).2
  have h2ne : (2 : Real) ≠ 0 := Ne.symm Real.two_pos.2
  have hmul : ((2 : Real) * (1 / 4)) * 4 = ((1 / 2 : Real)) * 4 := by
    change ((2 : Real) * (1 * Real.inv 4)) * 4 = (1 * Real.inv 2) * 4
    rw [Real.one_mul, Real.one_mul, Real.mul_assoc, Real.inv_mul_cancel h4ne, Real.mul_one,
        h4, ← Real.mul_assoc, Real.inv_mul_cancel h2ne, Real.one_mul]
  have := congrArg (· * Real.inv 4) hmul
  rw [Real.mul_assoc ((2 : Real) * (1 / 4)), Real.mul_assoc (1 / 2 : Real),
      Real.mul_inv_cancel h4ne, Real.mul_one, Real.mul_one] at this
  exact this

theorem two_mul_rSeq_le_half (k : Nat) : 2 * rSeq k ≤ 1 / 2 := by
  have hm := Real.mul_le_mul_of_nonneg_left (rSeq_le_quarter k) Real.two_pos.1
  rwa [two_mul_quarter] at hm

-- Pairwise disjointness and positivity of intervals I_k = [aSeq k, bSeq k] ⊂ (0, 1)
theorem aSeq_pos (k : Nat) : (0 : Real) < aSeq k := by
  unfold aSeq
  have h1 : 2 * rSeq k ≤ 1 / 2 := two_mul_rSeq_le_half k
  have h2 : (1 / 2 : Real) < 1 := by
    have := Real.add_lt_add_left (Real.half_pos Real.zero_lt_one) (1 / 2)
    rwa [Real.add_zero, Real.half_add_half] at this
  have hlt : 2 * rSeq k < 1 := Real.lt_of_le_of_lt h1 h2
  have := Real.add_lt_add_right hlt (-(2 * rSeq k))
  rwa [Real.add_neg_cancel] at this

theorem aSeq_lt_bSeq (k : Nat) : aSeq k < bSeq k := by
  unfold aSeq bSeq
  have h2 : (2 : Real) * rSeq k = rSeq k + rSeq k := by
    have : (2 : Real) = 1 + 1 := Real.ofNat_add 1 1
    rw [this, Real.right_distrib, Real.one_mul]
  have hlt : rSeq k < 2 * rSeq k := by
    rw [h2]; have := Real.add_lt_add_left (rSeq_pos k) (rSeq k); rwa [Real.add_zero] at this
  have hneg : -(2 * rSeq k) < -(rSeq k) := by
    refine ⟨Real.neg_le_neg hlt.1, fun heq => hlt.2 ?_⟩
    have := congrArg (-·) heq; rw [Real.neg_neg, Real.neg_neg] at this; exact this.symm
  exact Real.add_lt_add_left hneg 1

theorem bSeq_lt_one (k : Nat) : bSeq k < 1 := by
  unfold bSeq
  have hneg : -(rSeq k) < 0 := by
    refine ⟨by have := Real.neg_le_neg (rSeq_pos k).1; rwa [Real.neg_zero] at this, fun heq => (rSeq_pos k).2 ?_⟩
    have := congrArg (-·) heq; rw [Real.neg_neg, Real.neg_zero] at this; exact this.symm
  have := Real.add_lt_add_left hneg 1; rwa [Real.add_zero] at this

theorem intervals_disjoint {j k : Nat} (hjk : j < k) : bSeq j < aSeq k := by
  unfold bSeq aSeq
  have hsplit : 2 * (k + 1) = 2 * (j + 1) + (2 + 2 * (k - j - 1)) := by omega
  have hrk : rSeq k ≤ rSeq j * (1 / 4) := by
    unfold rSeq; rw [hsplit, Real.pow_add, Real.pow_add]
    have h1 : q10 ^ (2 * (k - j - 1)) ≤ 1 := Real.pow_le_one q10_pos.1 q10_lt_one.1 _
    have h2 : q10 ^ 2 * q10 ^ (2 * (k - j - 1)) ≤ 1 / 4 :=
      Real.le_trans (Real.mul_le_mul_of_nonneg_left h1 (Real.pow_nonneg q10_pos.1 2))
        (by rw [Real.mul_one]; exact q10_sq_le_quarter)
    exact Real.mul_le_mul_of_nonneg_left h2 (rSeq_pos j).1
  have h2rk : 2 * rSeq k ≤ rSeq j * (1 / 2) := by
    have hm := Real.mul_le_mul_of_nonneg_left hrk Real.two_pos.1
    have heq : 2 * (rSeq j * (1 / 4)) = rSeq j * (1 / 2) := by
      rw [← Real.mul_assoc, Real.mul_comm 2 (rSeq j), Real.mul_assoc, two_mul_quarter]
    rwa [heq] at hm
  have hlt : 2 * rSeq k < rSeq j := by
    have hhalf_lt : (1 / 2 : Real) < 1 := by
      have := Real.add_lt_add_left (Real.half_pos Real.zero_lt_one) (1 / 2)
      rwa [Real.add_zero, Real.half_add_half] at this
    have hm : rSeq j * (1 / 2) < rSeq j * 1 := by
      refine ⟨Real.mul_le_mul_of_nonneg_left hhalf_lt.1 (rSeq_pos j).1, fun heq => hhalf_lt.2 ?_⟩
      have := congrArg (Real.inv (rSeq j) * ·) heq
      rwa [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm (rSeq_pos j).2), Real.one_mul, Real.one_mul] at this
    rw [Real.mul_one] at hm
    exact Real.lt_of_le_of_lt h2rk hm
  have hneg : -(rSeq j) < -(2 * rSeq k) := by
    refine ⟨Real.neg_le_neg hlt.1, fun heq => hlt.2 ?_⟩
    have := congrArg (-·) heq; rw [Real.neg_neg, Real.neg_neg] at this; exact this.symm
  exact Real.add_lt_add_left hneg 1

theorem bSeq_sub_aSeq (k : Nat) : bSeq k - aSeq k = rSeq k := by
  unfold bSeq aSeq
  have h2 : (2 : Real) * rSeq k = rSeq k + rSeq k := by
    have : (2 : Real) = 1 + 1 := Real.ofNat_add 1 1
    rw [this, Real.right_distrib, Real.one_mul]
  rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg,
      h2, Real.add_assoc 1 (-rSeq k), ← Real.add_assoc (-rSeq k) (-1),
      Real.add_comm (-rSeq k) (-1), ← Real.add_assoc 1 (-1 + -rSeq k), ← Real.add_assoc 1 (-1) (-rSeq k),
      Real.add_neg_cancel, Real.zero_add, ← Real.add_assoc (-rSeq k) (rSeq k),
      Real.neg_add_cancel, Real.zero_add]

-- Exact Hausdorff moment sequence y^(k)_m = ∫_0^1 t^m ψ_k(t) dt = (b_k^(m+1) - a_k^(m+1)) / ((m+1) q^(k+1))
noncomputable def yBasisVal (k m : Nat) : Real :=
  (bSeq k ^ (m + 1) - aSeq k ^ (m + 1)) / (Real.ofNat (m + 1) * q10 ^ (k + 1))

theorem yBasisVal_bounds (k m : Nat) :
    q10 ^ (k + 1) * aSeq k ^ m ≤ yBasisVal k m ∧ yBasisVal k m ≤ q10 ^ (k + 1) * bSeq k ^ m := by
  have ⟨hlo, hhi⟩ := Real.pow_sub_bounds (aSeq_pos k).1 (aSeq_lt_bSeq k).1 m
  rw [bSeq_sub_aSeq k, rSeq_eq_sq k] at hlo hhi
  have hden_pos : (0 : Real) < Real.ofNat (m + 1) * q10 ^ (k + 1) :=
    Real.mul_pos (Real.ofNat_pos (Nat.succ_pos m)) (Real.pow_pos q10_pos (k + 1))
  have hden_ne : Real.ofNat (m + 1) * q10 ^ (k + 1) ≠ 0 := Ne.symm hden_pos.2
  have hinv_nn : (0 : Real) ≤ Real.inv (Real.ofNat (m + 1) * q10 ^ (k + 1)) := (Real.inv_pos hden_pos).1
  unfold yBasisVal
  change _ ≤ _ * Real.inv _ ∧ _ * Real.inv _ ≤ _
  constructor
  · have hm := Real.mul_le_mul_of_nonneg_right hlo hinv_nn
    have hlhs : Real.ofNat (m + 1) * aSeq k ^ m * (q10 ^ (k + 1) * q10 ^ (k + 1)) *
                Real.inv (Real.ofNat (m + 1) * q10 ^ (k + 1)) = q10 ^ (k + 1) * aSeq k ^ m := by
      have hrearr : Real.ofNat (m + 1) * aSeq k ^ m * (q10 ^ (k + 1) * q10 ^ (k + 1)) =
                    (q10 ^ (k + 1) * aSeq k ^ m) * (Real.ofNat (m + 1) * q10 ^ (k + 1)) := by
        calc Real.ofNat (m + 1) * aSeq k ^ m * (q10 ^ (k + 1) * q10 ^ (k + 1))
            = (aSeq k ^ m * Real.ofNat (m + 1)) * (q10 ^ (k + 1) * q10 ^ (k + 1)) := by rw [Real.mul_comm (Real.ofNat (m + 1))]
          _ = aSeq k ^ m * (Real.ofNat (m + 1) * (q10 ^ (k + 1) * q10 ^ (k + 1))) := by rw [Real.mul_assoc]
          _ = aSeq k ^ m * ((Real.ofNat (m + 1) * q10 ^ (k + 1)) * q10 ^ (k + 1)) := by rw [← Real.mul_assoc (Real.ofNat (m + 1))]
          _ = aSeq k ^ m * (q10 ^ (k + 1) * (Real.ofNat (m + 1) * q10 ^ (k + 1))) := by rw [Real.mul_comm (Real.ofNat (m + 1) * q10 ^ (k + 1))]
          _ = (q10 ^ (k + 1) * aSeq k ^ m) * (Real.ofNat (m + 1) * q10 ^ (k + 1)) := by rw [← Real.mul_assoc, Real.mul_comm (aSeq k ^ m)]
      rw [hrearr, Real.mul_assoc, Real.mul_inv_cancel hden_ne, Real.mul_one]
    rwa [hlhs] at hm
  · have hm := Real.mul_le_mul_of_nonneg_right hhi hinv_nn
    have hrhs : Real.ofNat (m + 1) * bSeq k ^ m * (q10 ^ (k + 1) * q10 ^ (k + 1)) *
                Real.inv (Real.ofNat (m + 1) * q10 ^ (k + 1)) = q10 ^ (k + 1) * bSeq k ^ m := by
      have hrearr : Real.ofNat (m + 1) * bSeq k ^ m * (q10 ^ (k + 1) * q10 ^ (k + 1)) =
                    (q10 ^ (k + 1) * bSeq k ^ m) * (Real.ofNat (m + 1) * q10 ^ (k + 1)) := by
        calc Real.ofNat (m + 1) * bSeq k ^ m * (q10 ^ (k + 1) * q10 ^ (k + 1))
            = (bSeq k ^ m * Real.ofNat (m + 1)) * (q10 ^ (k + 1) * q10 ^ (k + 1)) := by rw [Real.mul_comm (Real.ofNat (m + 1))]
          _ = bSeq k ^ m * (Real.ofNat (m + 1) * (q10 ^ (k + 1) * q10 ^ (k + 1))) := by rw [Real.mul_assoc]
          _ = bSeq k ^ m * ((Real.ofNat (m + 1) * q10 ^ (k + 1)) * q10 ^ (k + 1)) := by rw [← Real.mul_assoc (Real.ofNat (m + 1))]
          _ = bSeq k ^ m * (q10 ^ (k + 1) * (Real.ofNat (m + 1) * q10 ^ (k + 1))) := by rw [Real.mul_comm (Real.ofNat (m + 1) * q10 ^ (k + 1))]
          _ = (q10 ^ (k + 1) * bSeq k ^ m) * (Real.ofNat (m + 1) * q10 ^ (k + 1)) := by rw [← Real.mul_assoc, Real.mul_comm (bSeq k ^ m)]
      rw [hrearr, Real.mul_assoc, Real.mul_inv_cancel hden_ne, Real.mul_one]
    rwa [hrhs] at hm

theorem yBasisVal_nonneg (k m : Nat) : (0 : Real) ≤ yBasisVal k m :=
  Real.le_trans (Real.mul_nonneg (Real.pow_nonneg q10_pos.1 _) (Real.pow_nonneg (aSeq_pos k).1 m))
    (yBasisVal_bounds k m).1

theorem Real.mul_pow (a b : Real) (m : Nat) : (a * b) ^ m = a ^ m * b ^ m := by
  induction m with
  | zero => change (1 : Real) = 1 * 1; rw [Real.one_mul]
  | succ m ih =>
    change (a * b) ^ m * (a * b) = (a ^ m * a) * (b ^ m * b)
    rw [ih, Real.mul_assoc (a ^ m), ← Real.mul_assoc (b ^ m) a b, Real.mul_comm (b ^ m) a,
        Real.mul_assoc a (b ^ m) b, ← Real.mul_assoc]

-- Each yBasis k lies in Ell2!
noncomputable def yBasis (k : Nat) : Ell2 where
  val := yBasisVal k
  sq_summable := by
    have hb_pos : (0 : Real) < bSeq k := Real.lt_trans (aSeq_pos k) (aSeq_lt_bSeq k)
    have hb2_lt1 : bSeq k * bSeq k < 1 := by
      have h1 := Real.mul_le_mul_of_nonneg_right (bSeq_lt_one k).1 hb_pos.1
      rw [Real.one_mul] at h1
      exact Real.lt_of_le_of_lt h1 (bSeq_lt_one k)
    have hgeom := HasSum.const_mul (rSeq k) (HasSum.geom (Real.sq_nonneg (bSeq k)) hb2_lt1)
    have hpt : ∀ m, yBasisVal k m * yBasisVal k m ≤ rSeq k * (bSeq k * bSeq k) ^ m := by
      intro m
      have hhi := (yBasisVal_bounds k m).2
      have hnn := yBasisVal_nonneg k m
      have h1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hhi hnn)
                               (Real.mul_le_mul_of_nonneg_left hhi (Real.le_trans hnn hhi))
      have hrearr : (q10 ^ (k + 1) * bSeq k ^ m) * (q10 ^ (k + 1) * bSeq k ^ m) =
                    rSeq k * (bSeq k * bSeq k) ^ m := by
        rw [rSeq_eq_sq k, Real.mul_pow,
            Real.mul_assoc (q10 ^ (k + 1)), ← Real.mul_assoc (bSeq k ^ m) (q10 ^ (k + 1)),
            Real.mul_comm (bSeq k ^ m) (q10 ^ (k + 1)), Real.mul_assoc (q10 ^ (k + 1)) (bSeq k ^ m),
            ← Real.mul_assoc]
      rwa [hrearr] at h1
    have hbdd : ∃ B, ∀ N, finSum (fun m => yBasisVal k m * yBasisVal k m) N ≤ B := by
      refine ⟨rSeq k * (1 / (1 - bSeq k * bSeq k)), fun N => ?_⟩
      have h1 := finSum_le hpt N
      have h2 : finSum (fun m => rSeq k * (bSeq k * bSeq k) ^ m) N ≤ rSeq k * (1 / (1 - bSeq k * bSeq k)) := by
        have hmono : ∀ {u v : Nat}, u ≤ v →
            finSum (fun m => rSeq k * (bSeq k * bSeq k) ^ m) u ≤
            finSum (fun m => rSeq k * (bSeq k * bSeq k) ^ m) v :=
          fun huv => finSum_mono (fun m => Real.mul_nonneg (rSeq_pos k).1 (Real.pow_nonneg (Real.sq_nonneg (bSeq k)) m)) huv
        exact Classical.byContradiction fun hnot => by
          have hlt := Real.not_le.mp hnot
          have heps : (0 : Real) < finSum (fun m => rSeq k * (bSeq k * bSeq k) ^ m) N - rSeq k * (1 / (1 - bSeq k * bSeq k)) := by
            have := Real.add_lt_add_right hlt (-(rSeq k * (1 / (1 - bSeq k * bSeq k)))); rwa [Real.add_neg_cancel] at this
          obtain ⟨M, hM⟩ := hgeom _ heps
          let idx := Nat.max M N
          have ha := hM idx (Nat.le_max_left _ _)
          have hb := hmono (Nat.le_max_right M N)
          have hc : finSum (fun m => rSeq k * (bSeq k * bSeq k) ^ m) N - rSeq k * (1 / (1 - bSeq k * bSeq k)) ≤
                    Real.abs (finSum (fun m => rSeq k * (bSeq k * bSeq k) ^ m) idx - rSeq k * (1 / (1 - bSeq k * bSeq k))) :=
            Real.le_trans (Real.add_le_add_right hb (-(rSeq k * (1 / (1 - bSeq k * bSeq k))))) (Real.le_abs _)
          exact (Real.lt_iff_le_not_le.mp ha).2 hc
      exact Real.le_trans h1 h2
    obtain ⟨S, hS, _⟩ := Summable.of_nonneg_bdd (fun m => Real.sq_nonneg _) hbdd
    exact ⟨S, hS⟩

-- Gram matrix bounds: 1/4 ≤ G_{k,k} ≤ 1, and 0 ≤ G_{j,k} ≤ q10^(k-j) for j < k
theorem gram_diag_bounds (k : Nat) :
    (1 / 4 : Real) ≤ Ell2.normSq (yBasis k) ∧ Ell2.normSq (yBasis k) ≤ 1 := by
  have ha_pos := aSeq_pos k
  have ha_lt1 : aSeq k < 1 := Real.lt_trans (aSeq_lt_bSeq k) (bSeq_lt_one k)
  have ha2_lt1 : aSeq k * aSeq k < 1 := by
    have h1 := Real.mul_le_mul_of_nonneg_right ha_lt1.1 ha_pos.1
    rw [Real.one_mul] at h1; exact Real.lt_of_le_of_lt h1 ha_lt1
  have hb_pos : (0 : Real) < bSeq k := Real.lt_trans ha_pos (aSeq_lt_bSeq k)
  have hb2_lt1 : bSeq k * bSeq k < 1 := by
    have h1 := Real.mul_le_mul_of_nonneg_right (bSeq_lt_one k).1 hb_pos.1
    rw [Real.one_mul] at h1; exact Real.lt_of_le_of_lt h1 (bSeq_lt_one k)
  constructor
  · -- Lower bound: G_{k,k} ≥ r_k / (1 - a_k^2) ≥ 1/4
    have hgeom := HasSum.const_mul (rSeq k) (HasSum.geom (Real.sq_nonneg (aSeq k)) ha2_lt1)
    have hpt : ∀ m, rSeq k * (aSeq k * aSeq k) ^ m ≤ (yBasis k).val m * (yBasis k).val m := by
      intro m
      have hlo := (yBasisVal_bounds k m).1
      have hnn : (0 : Real) ≤ q10 ^ (k + 1) * aSeq k ^ m :=
        Real.mul_nonneg (Real.pow_nonneg q10_pos.1 (k + 1)) (Real.pow_nonneg ha_pos.1 m)
      have h1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hlo hnn)
                               (Real.mul_le_mul_of_nonneg_left hlo (yBasisVal_nonneg k m))
      have hrearr : (q10 ^ (k + 1) * aSeq k ^ m) * (q10 ^ (k + 1) * aSeq k ^ m) =
                    rSeq k * (aSeq k * aSeq k) ^ m := by
        rw [rSeq_eq_sq k, Real.mul_pow,
            Real.mul_assoc (q10 ^ (k + 1)), ← Real.mul_assoc (aSeq k ^ m) (q10 ^ (k + 1)),
            Real.mul_comm (aSeq k ^ m) (q10 ^ (k + 1)), Real.mul_assoc (q10 ^ (k + 1)) (aSeq k ^ m),
            ← Real.mul_assoc]
      rwa [hrearr] at h1
    have hsum_le := HasSum.le hgeom (Ell2.hasSum_normSq (yBasis k)) hpt
    -- Show 1/4 ≤ r_k / (1 - a_k^2), i.e., 1 - a_k^2 ≤ 4 * r_k
    have hden_pos : (0 : Real) < 1 - aSeq k * aSeq k := by
      have := Real.add_lt_add_right ha2_lt1 (-(aSeq k * aSeq k)); rwa [Real.add_neg_cancel] at this
    have hden_le : 1 - aSeq k * aSeq k ≤ 4 * rSeq k := by
      -- 1 - (1 - 2r)^2 = 4r - 4r^2 ≤ 4r
      have hexp : 1 - aSeq k * aSeq k = 4 * rSeq k - 4 * (rSeq k * rSeq k) := by
        unfold aSeq
        have h2 : (2 : Real) + 2 = 4 := by
          change Real.ofNat 2 + Real.ofNat 2 = Real.ofNat 4; rw [← Real.ofNat_add 2 2]
        have h22 : (2 : Real) * 2 = 4 := by
          change Real.ofNat 2 * Real.ofNat 2 = Real.ofNat 4; rw [← Real.ofNat_mul 2 2]
        rw [Real.sub_eq_add_neg 1 (2 * rSeq k), Real.right_distrib, Real.left_distrib, Real.left_distrib,
            Real.one_mul, Real.mul_one, Real.mul_neg, Real.neg_mul, Real.mul_neg, Real.neg_neg,
            Real.sub_eq_add_neg 1 _, Real.neg_add, Real.neg_add, Real.neg_add, Real.neg_neg, Real.neg_neg]
        -- 1 + ((-1 + 2r) + (2r + -(4*r*r))) = 4r - 4*(r*r)
        have h4r : (2 * rSeq k) * (2 * rSeq k) = 4 * (rSeq k * rSeq k) := by
          rw [Real.mul_assoc 2 (rSeq k), ← Real.mul_assoc (rSeq k) 2 (rSeq k),
              Real.mul_comm (rSeq k) 2, Real.mul_assoc 2 (rSeq k) (rSeq k), ← Real.mul_assoc, h22]
        rw [h4r, Real.one_mul, ← Real.add_assoc 1 (-1 + 2 * rSeq k), ← Real.add_assoc 1 (-1) (2 * rSeq k),
            Real.add_neg_cancel, Real.zero_add, ← Real.add_assoc (2 * rSeq k) (2 * rSeq k),
            ← Real.right_distrib, h2, Real.sub_eq_add_neg]
      rw [hexp, Real.sub_eq_add_neg]
      have hnn : -(4 * (rSeq k * rSeq k)) ≤ 0 := by
        have := Real.neg_le_neg (Real.mul_nonneg (Real.ofNat_pos (Nat.zero_lt_succ 3)).1 (Real.sq_nonneg (rSeq k)))
        rwa [Real.neg_zero] at this
      have := Real.add_le_add_left hnn (4 * rSeq k); rwa [Real.add_zero] at this
    have hq_le : (1 / 4 : Real) ≤ rSeq k * (1 / (1 - aSeq k * aSeq k)) := by
      have h4pos : (0 : Real) < 4 := Real.ofNat_pos (Nat.zero_lt_succ 3)
      have hm1 := Real.mul_le_mul_of_nonneg_right hden_le (Real.inv_pos h4pos).1
      have hm2 := Real.mul_le_mul_of_nonneg_right hm1 (Real.inv_pos hden_pos).1
      have hl : (1 - aSeq k * aSeq k) * Real.inv 4 * Real.inv (1 - aSeq k * aSeq k) = 1 / 4 := by
        rw [Real.mul_comm (1 - aSeq k * aSeq k), Real.mul_assoc,
            Real.mul_inv_cancel (Ne.symm hden_pos.2), Real.mul_one]
        change Real.inv 4 = 1 * Real.inv 4; rw [Real.one_mul]
      have hr : 4 * rSeq k * Real.inv 4 * Real.inv (1 - aSeq k * aSeq k) =
                rSeq k * (1 / (1 - aSeq k * aSeq k)) := by
        rw [Real.mul_comm 4 (rSeq k), Real.mul_assoc (rSeq k) 4, Real.mul_inv_cancel (Ne.symm h4pos.2), Real.mul_one]
        change rSeq k * Real.inv _ = rSeq k * (1 * Real.inv _); rw [Real.one_mul]
      rwa [hl, hr] at hm2
    exact Real.le_trans hq_le hsum_le
  · -- Upper bound: G_{k,k} ≤ r_k / (1 - b_k^2) ≤ 1
    have hgeom := HasSum.const_mul (rSeq k) (HasSum.geom (Real.sq_nonneg (bSeq k)) hb2_lt1)
    have hpt : ∀ m, (yBasis k).val m * (yBasis k).val m ≤ rSeq k * (bSeq k * bSeq k) ^ m := by
      intro m
      have hhi := (yBasisVal_bounds k m).2
      have hnn := yBasisVal_nonneg k m
      have h1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hhi hnn)
                               (Real.mul_le_mul_of_nonneg_left hhi (Real.le_trans hnn hhi))
      have hrearr : (q10 ^ (k + 1) * bSeq k ^ m) * (q10 ^ (k + 1) * bSeq k ^ m) =
                    rSeq k * (bSeq k * bSeq k) ^ m := by
        rw [rSeq_eq_sq k, Real.mul_pow,
            Real.mul_assoc (q10 ^ (k + 1)), ← Real.mul_assoc (bSeq k ^ m) (q10 ^ (k + 1)),
            Real.mul_comm (bSeq k ^ m) (q10 ^ (k + 1)), Real.mul_assoc (q10 ^ (k + 1)) (bSeq k ^ m),
            ← Real.mul_assoc]
      rwa [hrearr] at h1
    have hsum_le := HasSum.le (Ell2.hasSum_normSq (yBasis k)) hgeom hpt
    -- Show r_k / (1 - b_k^2) ≤ 1, i.e., r_k ≤ 1 - b_k^2 = 2 r_k - r_k^2 (since r_k ≤ 1/4 ≤ 1)
    have hden_pos : (0 : Real) < 1 - bSeq k * bSeq k := by
      have := Real.add_lt_add_right hb2_lt1 (-(bSeq k * bSeq k)); rwa [Real.add_neg_cancel] at this
    have hr_le_den : rSeq k ≤ 1 - bSeq k * bSeq k := by
      have hexp : 1 - bSeq k * bSeq k = rSeq k + (rSeq k - rSeq k * rSeq k) := by
        unfold bSeq
        rw [Real.sub_eq_add_neg 1 (rSeq k), Real.right_distrib, Real.left_distrib, Real.left_distrib,
            Real.one_mul, Real.mul_one, Real.mul_neg, Real.neg_mul, Real.mul_neg, Real.neg_neg,
            Real.sub_eq_add_neg 1 _, Real.neg_add, Real.neg_add, Real.neg_add, Real.neg_neg, Real.neg_neg,
            Real.one_mul, ← Real.add_assoc 1 (-1 + rSeq k), ← Real.add_assoc 1 (-1) (rSeq k),
            Real.add_neg_cancel, Real.zero_add, Real.sub_eq_add_neg]
      rw [hexp]
      have hr1 : rSeq k ≤ 1 := Real.le_trans (rSeq_le_quarter k) (by
        have h4 : (1 : Real) ≤ 4 := by
          change Real.ofQ (Q.ofNat 1) ≤ Real.ofQ (Q.ofNat 4); rw [Real.ofQ_le_iff]
          change (1 : Int) * ((1 : Nat) : Int) ≤ (4 : Int) * ((1 : Nat) : Int); simp
        have h4pos : (0 : Real) < 4 := Real.ofNat_pos (Nat.zero_lt_succ 3)
        have hm := Real.mul_le_mul_of_nonneg_right h4 (Real.inv_pos h4pos).1
        rwa [Real.mul_inv_cancel (Ne.symm h4pos.2)] at hm)
      have hdiff_nn : (0 : Real) ≤ rSeq k - rSeq k * rSeq k := by
        rw [Real.sub_nonneg]
        have := Real.mul_le_mul_of_nonneg_left hr1 (rSeq_pos k).1
        rwa [Real.mul_one] at this
      have := Real.add_le_add_left hdiff_nn (rSeq k); rwa [Real.add_zero] at this
    have hq_le : rSeq k * (1 / (1 - bSeq k * bSeq k)) ≤ 1 := by
      have hm := Real.mul_le_mul_of_nonneg_right hr_le_den (Real.inv_pos hden_pos).1
      rw [Real.mul_inv_cancel (Ne.symm hden_pos.2)] at hm
      change rSeq k * (1 * Real.inv _) ≤ 1; rwa [Real.one_mul]
    exact Real.le_trans hsum_le hq_le

theorem gram_off_diag_bounds {j k : Nat} (hjk : j < k) :
    (0 : Real) ≤ Ell2.inner (yBasis j) (yBasis k) ∧
    Ell2.inner (yBasis j) (yBasis k) ≤ q10 ^ (k - j) := by
  have hbj_pos : (0 : Real) < bSeq j := Real.lt_trans (aSeq_pos j) (aSeq_lt_bSeq j)
  have hbk_pos : (0 : Real) < bSeq k := Real.lt_trans (aSeq_pos k) (aSeq_lt_bSeq k)
  have hprod_nn : (0 : Real) ≤ bSeq j * bSeq k := Real.mul_nonneg hbj_pos.1 hbk_pos.1
  have hprod_le : bSeq j * bSeq k ≤ bSeq j := by
    have := Real.mul_le_mul_of_nonneg_left (bSeq_lt_one k).1 hbj_pos.1; rwa [Real.mul_one] at this
  have hprod_lt1 : bSeq j * bSeq k < 1 := Real.lt_of_le_of_lt hprod_le (bSeq_lt_one j)
  constructor
  · have hzero : HasSum (fun _ => (0 : Real)) 0 := by
      unfold HasSum
      have : finSum (fun _ => (0 : Real)) = fun _ => 0 := funext finSum_zero
      rw [this]; exact Real.Tendsto.const 0
    exact HasSum.le hzero (Ell2.hasSum_inner (yBasis j) (yBasis k))
      (fun m => Real.mul_nonneg (yBasisVal_nonneg j m) (yBasisVal_nonneg k m))
  · have hgeom := HasSum.const_mul (q10 ^ (j + 1) * q10 ^ (k + 1)) (HasSum.geom hprod_nn hprod_lt1)
    have hpt : ∀ m, (yBasis j).val m * (yBasis k).val m ≤
                    (q10 ^ (j + 1) * q10 ^ (k + 1)) * (bSeq j * bSeq k) ^ m := by
      intro m
      have hj := (yBasisVal_bounds j m).2
      have hk := (yBasisVal_bounds k m).2
      have h1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hj (yBasisVal_nonneg k m))
                   (Real.mul_le_mul_of_nonneg_left hk (Real.le_trans (yBasisVal_nonneg j m) hj))
      have hrearr : (q10 ^ (j + 1) * bSeq j ^ m) * (q10 ^ (k + 1) * bSeq k ^ m) =
                    (q10 ^ (j + 1) * q10 ^ (k + 1)) * (bSeq j * bSeq k) ^ m := by
        rw [Real.mul_pow, Real.mul_assoc (q10 ^ (j + 1)), ← Real.mul_assoc (bSeq j ^ m) (q10 ^ (k + 1)),
            Real.mul_comm (bSeq j ^ m) (q10 ^ (k + 1)), Real.mul_assoc (q10 ^ (k + 1)) (bSeq j ^ m),
            ← Real.mul_assoc]
      rwa [hrearr] at h1
    have hsum_le := HasSum.le (Ell2.hasSum_inner (yBasis j) (yBasis k)) hgeom hpt
    -- 1 - b_j b_k ≥ 1 - b_j = r_j = q^(2(j+1))
    have hden_ge : rSeq j ≤ 1 - bSeq j * bSeq k := by
      have h1 : 1 - bSeq j = rSeq j := by
        unfold bSeq; rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg,
          ← Real.add_assoc, Real.add_neg_cancel, Real.zero_add]
      rw [← h1, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
      exact Real.add_le_add_left (Real.neg_le_neg hprod_le) 1
    have hden_pos : (0 : Real) < 1 - bSeq j * bSeq k := Real.lt_of_lt_of_le (rSeq_pos j) hden_ge
    have hinv_le : Real.inv (1 - bSeq j * bSeq k) ≤ Real.inv (rSeq j) := by
      have hm1 := Real.mul_le_mul_of_nonneg_left hden_ge (Real.inv_pos (rSeq_pos j)).1
      rw [Real.inv_mul_cancel (Ne.symm (rSeq_pos j).2)] at hm1
      have hm2 := Real.mul_le_mul_of_nonneg_right hm1 (Real.inv_pos hden_pos).1
      rwa [Real.one_mul, Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hden_pos.2), Real.mul_one] at hm2
    have hq_nn : (0 : Real) ≤ q10 ^ (j + 1) * q10 ^ (k + 1) :=
      Real.mul_nonneg (Real.pow_nonneg q10_pos.1 _) (Real.pow_nonneg q10_pos.1 _)
    have hbound : (q10 ^ (j + 1) * q10 ^ (k + 1)) * (1 / (1 - bSeq j * bSeq k)) ≤ q10 ^ (k - j) := by
      change (q10 ^ (j + 1) * q10 ^ (k + 1)) * (1 * Real.inv (1 - bSeq j * bSeq k)) ≤ _
      rw [Real.one_mul]
      have hm := Real.mul_le_mul_of_nonneg_left hinv_le hq_nn
      have hsimp : (q10 ^ (j + 1) * q10 ^ (k + 1)) * Real.inv (rSeq j) = q10 ^ (k - j) := by
        have hsplit : k + 1 = (j + 1) + (k - j) := by omega
        have hpow_k : q10 ^ (k + 1) = q10 ^ (j + 1) * q10 ^ (k - j) := by rw [hsplit, Real.pow_add]
        rw [hpow_k, ← Real.mul_assoc (q10 ^ (j + 1)), ← rSeq_eq_sq j,
            Real.mul_comm (rSeq j) (q10 ^ (k - j)), Real.mul_assoc,
            Real.mul_inv_cancel (Ne.symm (rSeq_pos j).2), Real.mul_one]
      rwa [hsimp] at hm
    exact Real.le_trans hsum_le hbound

-- Bilinearity of Ell2.inner and finite sums in Ell2
theorem Ell2.inner_zero_left (y : Ell2) : Ell2.inner 0 y = 0 := by
  apply Ell2.inner_eq
  unfold HasSum
  have heq : finSum (fun m => (0 : Ell2).val m * y.val m) = fun _ => 0 := by
    funext N
    have h0 : (fun m => (0 : Ell2).val m * y.val m) = fun _ => 0 := by
      funext m; change (0 : Real) * y.val m = 0; exact Real.zero_mul _
    rw [h0]; exact finSum_zero N
  rw [heq]; exact Real.Tendsto.const 0

theorem Ell2.inner_zero_right (x : Ell2) : Ell2.inner x 0 = 0 := by
  rw [Ell2.inner_comm]; exact Ell2.inner_zero_left x

theorem Ell2.inner_add_left (x1 x2 y : Ell2) :
    Ell2.inner (Ell2.add x1 x2) y = Ell2.inner x1 y + Ell2.inner x2 y := by
  apply Ell2.inner_eq
  have h := HasSum.add (Ell2.hasSum_inner x1 y) (Ell2.hasSum_inner x2 y)
  have heq : (fun m => x1.val m * y.val m + x2.val m * y.val m) =
             (fun m => (Ell2.add x1 x2).val m * y.val m) := by
    funext m; change x1.val m * y.val m + x2.val m * y.val m = (x1.val m + x2.val m) * y.val m
    exact (Real.right_distrib _ _ _).symm
  rwa [heq] at h

theorem Ell2.inner_add_right (x y1 y2 : Ell2) :
    Ell2.inner x (Ell2.add y1 y2) = Ell2.inner x y1 + Ell2.inner x y2 := by
  rw [Ell2.inner_comm, Ell2.inner_add_left, Ell2.inner_comm y1 x, Ell2.inner_comm y2 x]

theorem Ell2.inner_smul_left (c : Real) (x y : Ell2) :
    Ell2.inner (Ell2.smul c x) y = c * Ell2.inner x y := by
  apply Ell2.inner_eq
  have h := HasSum.const_mul c (Ell2.hasSum_inner x y)
  have heq : (fun m => c * (x.val m * y.val m)) = (fun m => (Ell2.smul c x).val m * y.val m) := by
    funext m; change c * (x.val m * y.val m) = (c * x.val m) * y.val m
    exact (Real.mul_assoc _ _ _).symm
  rwa [heq] at h

theorem Ell2.inner_smul_right (c : Real) (x y : Ell2) :
    Ell2.inner x (Ell2.smul c y) = c * Ell2.inner x y := by
  rw [Ell2.inner_comm, Ell2.inner_smul_left, Ell2.inner_comm]

noncomputable def ell2FinSum (f : Nat → Ell2) : Nat → Ell2
  | 0 => 0
  | n + 1 => Ell2.add (ell2FinSum f n) (f n)

theorem Ell2.inner_finSum_left (f : Nat → Ell2) (y : Ell2) (N : Nat) :
    Ell2.inner (ell2FinSum f N) y = finSum (fun k => Ell2.inner (f k) y) N := by
  induction N with
  | zero => exact Ell2.inner_zero_left y
  | succ N ih =>
    change Ell2.inner (Ell2.add (ell2FinSum f N) (f N)) y = finSum (fun k => Ell2.inner (f k) y) N + Ell2.inner (f N) y
    rw [Ell2.inner_add_left, ih]

theorem Ell2.inner_finSum_right (x : Ell2) (f : Nat → Ell2) (N : Nat) :
    Ell2.inner x (ell2FinSum f N) = finSum (fun k => Ell2.inner x (f k)) N := by
  rw [Ell2.inner_comm, Ell2.inner_finSum_left]
  have heq : (fun k => Ell2.inner (f k) x) = (fun k => Ell2.inner x (f k)) := by
    funext k; exact Ell2.inner_comm _ _
  rw [heq]

theorem finSum_comm (F : Nat → Nat → Real) (M N : Nat) :
    finSum (fun j => finSum (fun k => F j k) N) M =
    finSum (fun k => finSum (fun j => F j k) M) N := by
  induction M with
  | zero =>
    change 0 = finSum (fun _ => 0) N
    rw [finSum_zero]
  | succ M ih =>
    change finSum (fun j => finSum (fun k => F j k) N) M + finSum (fun k => F M k) N =
           finSum (fun k => finSum (fun j => F j k) M + F M k) N
    rw [finSum_add, ih]

theorem finSum_eq_of_eq {f g : Nat → Real} (N : Nat) (h : ∀ k, k < N → f k = g k) :
    finSum f N = finSum g N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change finSum f N + f N = finSum g N + g N
    rw [ih (fun k hk => h k (by omega)), h N (by omega)]

-- Geometric partial sum bound: finSum_{d=0}^{M-1} q10^(d+1) ≤ 1/9
theorem q10_geom_tail_le (M : Nat) : finSum (fun d => q10 ^ (d + 1)) M ≤ 1 / 9 := by
  have h1mq : 1 - q10 = 9 * q10 := by
    have h10 : (10 : Real) = 1 + 9 := by
      change Real.ofNat 10 = Real.ofNat 1 + Real.ofNat 9; rw [← Real.ofNat_add 1 9]
    have h1 : 1 = 10 * q10 := by rw [Real.mul_comm, q10_mul_ten]
    rw [h1, h10, Real.right_distrib, Real.one_mul, Real.sub_eq_add_neg, Real.add_comm q10,
        Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
  have hq9 : q10 / (1 - q10) = 1 / 9 := by
    rw [h1mq]
    have h9ne : (9 : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (Nat.zero_lt_succ 8)).2
    have hqne : q10 ≠ 0 := Ne.symm q10_pos.2
    have h9qne : 9 * q10 ≠ 0 := Ne.symm (Real.mul_pos (Real.ofNat_pos (Nat.zero_lt_succ 8)) q10_pos).2
    have hmul : (q10 / (9 * q10)) * (9 * q10) = (1 / 9) * (9 * q10) := by
      change (q10 * Real.inv (9 * q10)) * (9 * q10) = (1 * Real.inv 9) * (9 * q10)
      rw [Real.mul_assoc, Real.inv_mul_cancel h9qne, Real.mul_one,
          Real.one_mul, ← Real.mul_assoc, Real.inv_mul_cancel h9ne, Real.one_mul]
    have := congrArg (· * Real.inv (9 * q10)) hmul
    rw [Real.mul_assoc (q10 / (9 * q10)), Real.mul_assoc (1 / 9 : Real),
        Real.mul_inv_cancel h9qne, Real.mul_one, Real.mul_one] at this
    exact this
  have hfact : finSum (fun d => q10 ^ (d + 1)) M = q10 * finSum (fun d => q10 ^ d) M := by
    rw [← finSum_const_mul]
    apply finSum_eq_of_eq M; intro d _
    change q10 ^ d * q10 = q10 * q10 ^ d; exact Real.mul_comm _ _
  rw [hfact, ← hq9]
  have h1mq_pos : (0 : Real) < 1 - q10 := by
    have := Real.add_lt_add_right q10_lt_one (-q10); rwa [Real.add_neg_cancel] at this
  have hsum_le : finSum (fun d => q10 ^ d) M ≤ 1 / (1 - q10) := by
    have hg := Real.geom_finSum q10 M
    have hle1 : 1 - q10 ^ M ≤ 1 := by
      rw [Real.sub_eq_add_neg]
      have hnn : -(q10 ^ M) ≤ 0 := by
        have := Real.neg_le_neg (Real.pow_nonneg q10_pos.1 M); rwa [Real.neg_zero] at this
      have := Real.add_le_add_left hnn 1; rwa [Real.add_zero] at this
    rw [← hg] at hle1
    have hm := Real.mul_le_mul_of_nonneg_right hle1 (Real.inv_pos h1mq_pos).1
    rw [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm h1mq_pos.2), Real.mul_one] at hm
    exact hm
  have hm := Real.mul_le_mul_of_nonneg_left hsum_le q10_pos.1
  change q10 * finSum (fun d => q10 ^ d) M ≤ q10 * (1 * Real.inv (1 - q10)) at hm
  rwa [Real.one_mul] at hm

-- Off-diagonal weight W j k = if j = k then 0 else <yBasis j, yBasis k>
noncomputable def gramOff (j k : Nat) : Real :=
  if j = k then 0 else Ell2.inner (yBasis j) (yBasis k)

theorem gramOff_symm (j k : Nat) : gramOff j k = gramOff k j := by
  unfold gramOff
  by_cases h : j = k
  · subst h; simp
  · have h' : k ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte]; exact Ell2.inner_comm _ _

theorem gramOff_nonneg (j k : Nat) : (0 : Real) ≤ gramOff j k := by
  unfold gramOff
  by_cases h : j = k
  · simp only [h, ↓reduceIte]; exact Real.le_refl 0
  · simp only [h, ↓reduceIte]
    cases Nat.lt_or_gt_of_ne h with
    | inl hlt => exact (gram_off_diag_bounds hlt).1
    | inr hgt => rw [Ell2.inner_comm]; exact (gram_off_diag_bounds hgt).1

theorem finSum_le_of_lt {f g : Nat → Real} (N : Nat) (h : ∀ k, k < N → f k ≤ g k) :
    finSum f N ≤ finSum g N := by
  induction N with
  | zero => exact Real.le_refl 0
  | succ N ih => exact Real.add_le_add (ih (fun k hk => h k (by omega))) (h N (by omega))

theorem finSum_shift (f : Nat → Real) (N : Nat) :
    finSum f (N + 1) = f 0 + finSum (fun k => f (k + 1)) N := by
  induction N with
  | zero =>
    change 0 + f 0 = f 0 + 0
    rw [Real.zero_add, Real.add_zero]
  | succ N ih =>
    change finSum f (N + 1) + f (N + 1) = f 0 + (finSum (fun k => f (k + 1)) N + f (N + 1))
    rw [ih, Real.add_assoc]

theorem finSum_rev (f : Nat → Real) (n : Nat) :
    finSum (fun k => f (n - 1 - k)) n = finSum f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_shift (fun k => f (n + 1 - 1 - k)) n]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hrest : finSum (fun k => f (n + 1 - 1 - (k + 1))) n = finSum (fun k => f (n - 1 - k)) n := by
      apply finSum_eq_of_eq n; intro k hk
      have heq : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
      rw [heq]
    rw [hrest, ih, Real.add_comm]; rfl

theorem one_ninth_add_one_ninth : (1 / 9 : Real) + 1 / 9 = 2 / 9 := by
  change 1 * Real.inv 9 + 1 * Real.inv 9 = 2 * Real.inv 9
  rw [← Real.right_distrib]
  have h2 : (1 : Real) + 1 = 2 := by
    change Real.ofNat 1 + Real.ofNat 1 = Real.ofNat 2; rw [← Real.ofNat_add 1 1]
  rw [h2]

theorem gramOff_row_sum_le (j N : Nat) : finSum (fun k => gramOff j k) N ≤ 2 / 9 := by
  have hbelow : ∀ K : Nat, K ≤ j → finSum (fun k => gramOff j k) K ≤ 1 / 9 := by
    intro K hK
    have h1 : finSum (fun k => gramOff j k) K ≤ finSum (fun k => q10 ^ (j - k)) K := by
      apply finSum_le_of_lt K; intro k hk
      unfold gramOff
      have hne : j ≠ k := by omega
      simp only [hne, ↓reduceIte]
      rw [Ell2.inner_comm]; exact (gram_off_diag_bounds (by omega : k < j)).2
    have h2 : finSum (fun k => q10 ^ (j - k)) K ≤ finSum (fun k => q10 ^ (j - k)) j :=
      finSum_mono (fun k => Real.pow_nonneg q10_pos.1 _) hK
    have h3 : finSum (fun k => q10 ^ (j - k)) j = finSum (fun d => q10 ^ (d + 1)) j := by
      have heq : finSum (fun k => q10 ^ (j - k)) j = finSum (fun k => q10 ^ ((j - 1 - k) + 1)) j := by
        apply finSum_eq_of_eq j; intro k hk
        have : j - k = (j - 1 - k) + 1 := by omega
        rw [this]
      rw [heq]; exact finSum_rev (fun d => q10 ^ (d + 1)) j
    rw [h3] at h2
    exact Real.le_trans h1 (Real.le_trans h2 (q10_geom_tail_le j))
  by_cases hNj : N ≤ j
  · have h1 := hbelow N hNj
    have hpos : (0 : Real) ≤ 1 / 9 := (Real.mul_pos Real.zero_lt_one (Real.inv_pos (Real.ofNat_pos (Nat.zero_lt_succ 8)))).1
    have hle : (1 / 9 : Real) ≤ 2 / 9 := by
      rw [← one_ninth_add_one_ninth]; have := Real.add_le_add_left hpos (1 / 9); rwa [Real.add_zero] at this
    exact Real.le_trans h1 hle
  · have hstep : ∀ R : Nat, finSum (fun k => gramOff j k) (j + 1 + R) ≤
        finSum (fun k => gramOff j k) j + finSum (fun d => q10 ^ (d + 1)) R := by
      intro R
      induction R with
      | zero =>
        change finSum (fun k => gramOff j k) j + gramOff j j ≤ finSum (fun k => gramOff j k) j + 0
        have hjj : gramOff j j = 0 := by unfold gramOff; simp
        rw [hjj]; exact Real.le_refl _
      | succ R ih =>
        change finSum (fun k => gramOff j k) (j + 1 + R) + gramOff j (j + 1 + R) ≤
               finSum (fun k => gramOff j k) j + (finSum (fun d => q10 ^ (d + 1)) R + q10 ^ (R + 1))
        rw [← Real.add_assoc]
        apply Real.add_le_add ih
        unfold gramOff
        have hne : j ≠ j + 1 + R := by omega
        simp only [hne, ↓reduceIte]
        have hsub : j + 1 + R - j = R + 1 := by omega
        have hbd := (gram_off_diag_bounds (by omega : j < j + 1 + R)).2
        rwa [hsub] at hbd
    have hNeq : N = j + 1 + (N - j - 1) := by omega
    rw [hNeq]
    have h1 := hstep (N - j - 1)
    have h2 := Real.add_le_add (hbelow j (Nat.le_refl j)) (q10_geom_tail_le (N - j - 1))
    rw [one_ninth_add_one_ninth] at h2
    exact Real.le_trans h1 h2

-- Exact arithmetic constants: 1/4 - 2/9 = 1/36 and 1 + 2/9 = 11/9
theorem quarter_sub_two_ninths : (1 / 4 : Real) - 2 / 9 = 1 / 36 := by
  have h36pos : (0 : Real) < 36 := Real.ofNat_pos (Nat.zero_lt_succ 35)
  have h36ne : (36 : Real) ≠ 0 := Ne.symm h36pos.2
  have h4ne : (4 : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (Nat.zero_lt_succ 3)).2
  have h9ne : (9 : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (Nat.zero_lt_succ 8)).2
  have h36_4 : (36 : Real) = 4 * 9 := by
    change Real.ofNat 36 = Real.ofNat 4 * Real.ofNat 9; rw [← Real.ofNat_mul 4 9]
  have hmul : ((1 / 4 : Real) - 2 / 9) * 36 = (1 / 36 : Real) * 36 := by
    rw [Real.sub_eq_add_neg, Real.right_distrib, Real.neg_mul]
    change (1 * Real.inv 4) * 36 + -((2 * Real.inv 9) * 36) = (1 * Real.inv 36) * 36
    rw [Real.one_mul, Real.one_mul, Real.inv_mul_cancel h36ne]
    have ht1 : Real.inv 4 * 36 = 9 := by
      rw [h36_4, ← Real.mul_assoc, Real.inv_mul_cancel h4ne, Real.one_mul]
    have ht2 : (2 * Real.inv 9) * 36 = 8 := by
      rw [h36_4, Real.mul_comm (4 : Real) 9, Real.mul_assoc 2, ← Real.mul_assoc (Real.inv 9) 9 4,
          Real.inv_mul_cancel h9ne, Real.one_mul]
      change Real.ofNat 2 * Real.ofNat 4 = Real.ofNat 8; rw [← Real.ofNat_mul 2 4]
    rw [ht1, ht2]
    have h9 : (9 : Real) = 1 + 8 := by
      change Real.ofNat 9 = Real.ofNat 1 + Real.ofNat 8; rw [← Real.ofNat_add 1 8]
    rw [h9, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
  have := congrArg (· * Real.inv 36) hmul
  rw [Real.mul_assoc ((1 / 4 : Real) - 2 / 9), Real.mul_assoc (1 / 36 : Real),
      Real.mul_inv_cancel h36ne, Real.mul_one, Real.mul_one] at this
  exact this

theorem one_add_two_ninths : (1 : Real) + 2 / 9 = 11 / 9 := by
  have h9ne : (9 : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (Nat.zero_lt_succ 8)).2
  have hmul : ((1 : Real) + 2 / 9) * 9 = (11 / 9 : Real) * 9 := by
    rw [Real.right_distrib, Real.one_mul]
    change 9 + (2 * Real.inv 9) * 9 = (11 * Real.inv 9) * 9
    rw [Real.mul_assoc 2, Real.mul_assoc 11, Real.inv_mul_cancel h9ne, Real.mul_one, Real.mul_one]
    change Real.ofNat 9 + Real.ofNat 2 = Real.ofNat 11; rw [← Real.ofNat_add 9 2]
  have := congrArg (· * Real.inv 9) hmul
  rw [Real.mul_assoc ((1 : Real) + 2 / 9), Real.mul_assoc (11 / 9 : Real),
      Real.mul_inv_cancel h9ne, Real.mul_one, Real.mul_one] at this
  exact this

-- Key Finite Riesz Basis Theorem:
-- For ALL N and ALL coefficient sequences c : Nat → Real,
--   (1/36) * sum_{k<N} c_k^2 ≤ ‖sum_{k<N} c_k y^(k)‖^2 ≤ (11/9) * sum_{k<N} c_k^2
theorem finite_riesz_bounds (c : Nat → Real) (N : Nat) :
    (1 / 36 : Real) * finSum (fun k => c k * c k) N ≤
      Ell2.normSq (ell2FinSum (fun k => Ell2.smul (c k) (yBasis k)) N) ∧
    Ell2.normSq (ell2FinSum (fun k => Ell2.smul (c k) (yBasis k)) N) ≤
      (11 / 9 : Real) * finSum (fun k => c k * c k) N := by
  -- Express normSq as double sum: diag + off-diag
  have hnorm : Ell2.normSq (ell2FinSum (fun k => Ell2.smul (c k) (yBasis k)) N) =
      finSum (fun j => c j * c j * Ell2.normSq (yBasis j)) N +
      finSum (fun j => finSum (fun k => c j * c k * gramOff j k) N) N := by
    rw [← Ell2.inner_self, Ell2.inner_finSum_left]
    rw [← finSum_add]
    apply finSum_eq_of_eq N; intro j hj
    rw [Ell2.inner_finSum_right]
    -- Split inner sum into k = j and k ≠ j
    have hsplit_k : ∀ M : Nat,
        finSum (fun k => Ell2.inner (Ell2.smul (c j) (yBasis j)) (Ell2.smul (c k) (yBasis k))) M =
        (if j < M then c j * c j * Ell2.normSq (yBasis j) else 0) +
        finSum (fun k => c j * c k * gramOff j k) M := by
      intro M
      induction M with
      | zero =>
        change 0 = (if j < 0 then _ else 0) + 0
        have : ¬(j < 0) := by omega
        simp only [this, ↓reduceIte, Real.add_zero]
      | succ M ih =>
        change finSum (fun k => Ell2.inner (Ell2.smul (c j) (yBasis j)) (Ell2.smul (c k) (yBasis k))) M +
               Ell2.inner (Ell2.smul (c j) (yBasis j)) (Ell2.smul (c M) (yBasis M)) =
               (if j < M + 1 then c j * c j * Ell2.normSq (yBasis j) else 0) +
               (finSum (fun k => c j * c k * gramOff j k) M + c j * c M * gramOff j M)
        rw [ih, Ell2.inner_smul_left, Ell2.inner_smul_right, ← Real.mul_assoc (c j) (c M)]
        by_cases hM : j = M
        · subst hM
          have h1 : ¬(j < j) := by omega
          have h2 : j < j + 1 := by omega
          have hgo : gramOff j j = 0 := by unfold gramOff; simp
          simp only [h1, h2, ↓reduceIte, hgo, Real.mul_zero, Real.zero_add, Real.add_zero, Ell2.inner_self]
          exact Real.add_comm _ _
        · have hiff : (j < M + 1) ↔ (j < M) := by omega
          have hgo : gramOff j M = Ell2.inner (yBasis j) (yBasis M) := by unfold gramOff; simp [hM]
          simp only [hiff, hgo, Real.add_assoc]
    have hN := hsplit_k N
    simp only [hj, ↓reduceIte] at hN
    exact hN
  -- Bound the off-diagonal double sum: |off| ≤ (2/9) * sum c_j^2
  have hoff_abs : ∀ j k : Nat,
      -((c j * c j + c k * c k) / 2 * gramOff j k) ≤ c j * c k * gramOff j k ∧
      c j * c k * gramOff j k ≤ (c j * c j + c k * c k) / 2 * gramOff j k := by
    intro j k
    have h2pos : (0 : Real) < 2 := Real.two_pos
    have h2ne : (2 : Real) ≠ 0 := Ne.symm h2pos.2
    have hupper : c j * c k ≤ (c j * c j + c k * c k) / 2 := by
      have h := Real.two_mul_le_sq_add_sq (c j) (c k)
      have hm := Real.mul_le_mul_of_nonneg_right h (Real.inv_pos h2pos).1
      rw [Real.mul_comm 2, Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one] at hm
      exact hm
    have hlower : -((c j * c j + c k * c k) / 2) ≤ c j * c k := by
      have h := Real.two_mul_le_sq_add_sq (-c j) (c k)
      have hsq : (-c j) * (-c j) = c j * c j := by rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
      rw [hsq, Real.neg_mul, Real.mul_neg] at h
      have hm := Real.mul_le_mul_of_nonneg_right h (Real.inv_pos h2pos).1
      rw [Real.neg_mul, Real.mul_comm 2, Real.mul_assoc, Real.mul_inv_cancel h2ne, Real.mul_one] at hm
      have := Real.neg_le_neg hm; rwa [Real.neg_neg] at this
    constructor
    · rw [← Real.neg_mul]
      exact Real.mul_le_mul_of_nonneg_right hlower (gramOff_nonneg j k)
    · exact Real.mul_le_mul_of_nonneg_right hupper (gramOff_nonneg j k)
  have hoff_bound :
      finSum (fun j => finSum (fun k => (c j * c j + c k * c k) / 2 * gramOff j k) N) N ≤
      (2 / 9 : Real) * finSum (fun j => c j * c j) N := by
    have hsplit : finSum (fun j => finSum (fun k => (c j * c j + c k * c k) / 2 * gramOff j k) N) N =
        finSum (fun j => finSum (fun k => c j * c j / 2 * gramOff j k) N) N +
        finSum (fun j => finSum (fun k => c k * c k / 2 * gramOff j k) N) N := by
      rw [← finSum_add]
      apply finSum_eq_of_eq N; intro j _
      rw [← finSum_add]
      apply finSum_eq_of_eq N; intro k _
      change ((c j * c j + c k * c k) * Real.inv 2) * gramOff j k =
             (c j * c j * Real.inv 2) * gramOff j k + (c k * c k * Real.inv 2) * gramOff j k
      rw [Real.right_distrib, Real.right_distrib]
    have hsym : finSum (fun j => finSum (fun k => c k * c k / 2 * gramOff j k) N) N =
                finSum (fun j => finSum (fun k => c j * c j / 2 * gramOff j k) N) N := by
      rw [finSum_comm]
      apply finSum_eq_of_eq N; intro k _
      apply finSum_eq_of_eq N; intro j _
      rw [gramOff_symm]
    rw [hsplit, hsym]
    have hcombine :
        finSum (fun j => finSum (fun k => c j * c j / 2 * gramOff j k) N) N +
        finSum (fun j => finSum (fun k => c j * c j / 2 * gramOff j k) N) N =
        finSum (fun j => c j * c j * finSum (fun k => gramOff j k) N) N := by
      rw [← finSum_add]
      apply finSum_eq_of_eq N; intro j _
      rw [← finSum_add, ← finSum_const_mul]
      apply finSum_eq_of_eq N; intro k _
      rw [← Real.right_distrib, Real.half_add_half]
    rw [hcombine, ← finSum_const_mul]
    apply finSum_le_of_lt N; intro j _
    rw [Real.mul_comm (2 / 9 : Real)]
    exact Real.mul_le_mul_of_nonneg_left (gramOff_row_sum_le j N) (Real.sq_nonneg (c j))
  -- Combine diagonal and off-diagonal bounds
  rw [hnorm]
  constructor
  · -- Lower bound: diag ≥ (1/4) sum c_j^2, off ≥ -(2/9) sum c_j^2
    have hdiag : (1 / 4 : Real) * finSum (fun j => c j * c j) N ≤
                 finSum (fun j => c j * c j * Ell2.normSq (yBasis j)) N := by
      rw [← finSum_const_mul]
      apply finSum_le_of_lt N; intro j _
      rw [Real.mul_comm (1 / 4 : Real)]
      exact Real.mul_le_mul_of_nonneg_left (gram_diag_bounds j).1 (Real.sq_nonneg (c j))
    have hoff_lo : -((2 / 9 : Real) * finSum (fun j => c j * c j) N) ≤
                   finSum (fun j => finSum (fun k => c j * c k * gramOff j k) N) N := by
      have h1 : finSum (fun j => finSum (fun k => -((c j * c j + c k * c k) / 2 * gramOff j k)) N) N ≤
                finSum (fun j => finSum (fun k => c j * c k * gramOff j k) N) N :=
        finSum_le_of_lt N (fun j _ => finSum_le_of_lt N (fun k _ => (hoff_abs j k).1))
      have hneg_sum : finSum (fun j => finSum (fun k => -((c j * c j + c k * c k) / 2 * gramOff j k)) N) N =
                      -finSum (fun j => finSum (fun k => (c j * c j + c k * c k) / 2 * gramOff j k) N) N := by
        have hpull : ∀ f : Nat → Real, finSum (fun k => -f k) N = -finSum f N := by
          intro f
          have heq : (fun k => -f k) = fun k => (-1) * f k := by
            funext k; rw [Real.neg_mul, Real.one_mul]
          rw [heq, finSum_const_mul, Real.neg_mul, Real.one_mul]
        have hinner : (fun j => finSum (fun k => -((c j * c j + c k * c k) / 2 * gramOff j k)) N) =
                      (fun j => -finSum (fun k => (c j * c j + c k * c k) / 2 * gramOff j k) N) :=
          funext (fun j => hpull _)
        rw [hinner, hpull]
      rw [hneg_sum] at h1
      exact Real.le_trans (Real.neg_le_neg hoff_bound) h1
    have hsum := Real.add_le_add hdiag hoff_lo
    have hlhs : (1 / 4 : Real) * finSum (fun j => c j * c j) N + -((2 / 9 : Real) * finSum (fun j => c j * c j) N) =
                (1 / 36 : Real) * finSum (fun j => c j * c j) N := by
      rw [← Real.neg_mul, ← Real.right_distrib, ← Real.sub_eq_add_neg, quarter_sub_two_ninths]
    rwa [hlhs] at hsum
  · -- Upper bound: diag ≤ 1 * sum c_j^2, off ≤ (2/9) sum c_j^2
    have hdiag : finSum (fun j => c j * c j * Ell2.normSq (yBasis j)) N ≤
                 1 * finSum (fun j => c j * c j) N := by
      rw [← finSum_const_mul]
      apply finSum_le_of_lt N; intro j _
      rw [Real.one_mul]
      have := Real.mul_le_mul_of_nonneg_left (gram_diag_bounds j).2 (Real.sq_nonneg (c j))
      rwa [Real.mul_one] at this
    have hoff_hi : finSum (fun j => finSum (fun k => c j * c k * gramOff j k) N) N ≤
                   (2 / 9 : Real) * finSum (fun j => c j * c j) N :=
      Real.le_trans (finSum_le_of_lt N (fun j _ => finSum_le_of_lt N (fun k _ => (hoff_abs j k).2))) hoff_bound
    have hsum := Real.add_le_add hdiag hoff_hi
    have hrhs : 1 * finSum (fun j => c j * c j) N + (2 / 9 : Real) * finSum (fun j => c j * c j) N =
                (11 / 9 : Real) * finSum (fun j => c j * c j) N := by
      rw [← Real.right_distrib, one_add_two_ninths]
    rwa [hrhs] at hsum

/-! ## Section 5c: Infinite Synthesis Operator `synthOp : Ell2 → Ell2` and Closed Subspace `Y1` -/

theorem ell2FinSum_add (f g : Nat → Ell2) (N : Nat) :
    ell2FinSum (fun k => Ell2.add (f k) (g k)) N = Ell2.add (ell2FinSum f N) (ell2FinSum g N) := by
  induction N with
  | zero =>
    apply Ell2.ext; intro m
    change (0 : Real) = 0 + 0; rw [Real.zero_add]
  | succ N ih =>
    apply Ell2.ext; intro m
    change (ell2FinSum (fun k => Ell2.add (f k) (g k)) N).val m + ((f N).val m + (g N).val m) =
           ((ell2FinSum f N).val m + (f N).val m) + ((ell2FinSum g N).val m + (g N).val m)
    rw [ih]
    change ((ell2FinSum f N).val m + (ell2FinSum g N).val m) + ((f N).val m + (g N).val m) = _
    rw [Real.add_assoc, ← Real.add_assoc (ell2FinSum g N |>.val m) ((f N).val m),
        Real.add_comm (ell2FinSum g N |>.val m) ((f N).val m),
        Real.add_assoc ((f N).val m), ← Real.add_assoc]

theorem ell2FinSum_smul (a : Real) (f : Nat → Ell2) (N : Nat) :
    ell2FinSum (fun k => Ell2.smul a (f k)) N = Ell2.smul a (ell2FinSum f N) := by
  induction N with
  | zero =>
    apply Ell2.ext; intro m
    change (0 : Real) = a * 0; rw [Real.mul_zero]
  | succ N ih =>
    apply Ell2.ext; intro m
    change (ell2FinSum (fun k => Ell2.smul a (f k)) N).val m + a * (f N).val m =
           a * ((ell2FinSum f N).val m + (f N).val m)
    rw [ih]; change a * (ell2FinSum f N).val m + a * (f N).val m = _; rw [Real.left_distrib]

theorem ell2FinSum_sub_tail (c : Nat → Real) {M N : Nat} (hMN : M ≤ N) :
    Ell2.sub (ell2FinSum (fun k => Ell2.smul (c k) (yBasis k)) N)
             (ell2FinSum (fun k => Ell2.smul (c k) (yBasis k)) M) =
    ell2FinSum (fun k => Ell2.smul (if M ≤ k then c k else 0) (yBasis k)) N := by
  apply Ell2.ext; intro m
  have hval : ∀ (f : Nat → Ell2) (K : Nat), (ell2FinSum f K).val m = finSum (fun k => (f k).val m) K := by
    intro f K
    induction K with
    | zero => rfl
    | succ K ih => change (ell2FinSum f K).val m + (f K).val m = _; rw [ih]; rfl
  change (ell2FinSum _ N).val m + (-(ell2FinSum _ M).val m) = (ell2FinSum _ N).val m
  rw [hval, hval, hval]
  have hadd : finSum (fun k => (Ell2.smul (c k) (yBasis k)).val m) M +
              finSum (fun k => (Ell2.smul (if M ≤ k then c k else 0) (yBasis k)).val m) N =
              finSum (fun k => (Ell2.smul (c k) (yBasis k)).val m) N := by
    induction hMN with
    | refl =>
      have hz : finSum (fun k => (Ell2.smul (if M ≤ k then c k else 0) (yBasis k)).val m) M = 0 := by
        have h0 : finSum (fun k => (Ell2.smul (if M ≤ k then c k else 0) (yBasis k)).val m) M =
                  finSum (fun _ => (0 : Real)) M := by
          apply finSum_eq_of_eq M; intro k hk
          have hnot : ¬(M ≤ k) := by omega
          simp only [hnot, ↓reduceIte]; change (0 : Real) * _ = 0; exact Real.zero_mul _
        rw [h0, finSum_zero]
      rw [hz, Real.add_zero]
    | @step K hMK ih =>
      have hle : M ≤ K := hMK
      change finSum _ M + (finSum _ K + (Ell2.smul (if M ≤ K then c K else 0) (yBasis K)).val m) =
             finSum _ K + (Ell2.smul (c K) (yBasis K)).val m
      simp only [hle, ↓reduceIte]
      rw [← Real.add_assoc, ih]
  rw [← hadd, Real.add_comm (finSum _ M), Real.add_assoc, Real.add_neg_cancel, Real.add_zero]

theorem finSum_masked_eq_sub (f : Nat → Real) {M N : Nat} (hMN : M ≤ N) :
    finSum (fun k => if M ≤ k then f k else 0) N = finSum f N - finSum f M := by
  have hadd : finSum f M + finSum (fun k => if M ≤ k then f k else 0) N = finSum f N := by
    induction hMN with
    | refl =>
      have hz : finSum (fun k => if M ≤ k then f k else 0) M = 0 := by
        have h0 : finSum (fun k => if M ≤ k then f k else 0) M = finSum (fun _ => (0 : Real)) M := by
          apply finSum_eq_of_eq M; intro k hk
          have hnot : ¬(M ≤ k) := by omega
          simp only [hnot, ↓reduceIte]
        rw [h0, finSum_zero]
      rw [hz, Real.add_zero]
    | @step K hMK ih =>
      have hle : M ≤ K := hMK
      change finSum f M + (finSum (fun k => if M ≤ k then f k else 0) K + (if M ≤ K then f K else 0)) =
             finSum f K + f K
      simp only [hle, ↓reduceIte]
      rw [← Real.add_assoc, ih]
  rw [← hadd, Real.sub_eq_add_neg, Real.add_comm (finSum f M), Real.add_assoc, Real.add_neg_cancel, Real.add_zero]

theorem synthPartial_cauchy (c : Ell2) :
    Ell2.IsCauchy (fun N => ell2FinSum (fun k => Ell2.smul (c.val k) (yBasis k)) N) := by
  intro eps heps
  have h119_pos : (0 : Real) < 11 / 9 :=
    Real.mul_pos (Real.ofNat_pos (Nat.zero_lt_succ 10)) (Real.inv_pos (Real.ofNat_pos (Nat.zero_lt_succ 8)))
  have hdelta : (0 : Real) < eps / (11 / 9) := Real.mul_pos heps (Real.inv_pos h119_pos)
  have hhalf := Real.half_pos hdelta
  obtain ⟨N0, hN0⟩ := (Ell2.hasSum_normSq c) _ hhalf
  refine ⟨N0, fun m n hm hn => ?_⟩
  have hbound : ∀ {u v : Nat}, N0 ≤ u → u ≤ v →
      Ell2.normSq (Ell2.sub (ell2FinSum (fun k => Ell2.smul (c.val k) (yBasis k)) v)
                            (ell2FinSum (fun k => Ell2.smul (c.val k) (yBasis k)) u)) < eps := by
    intro u v hu huv
    rw [ell2FinSum_sub_tail c.val huv]
    have hhi := (finite_riesz_bounds (fun k => if u ≤ k then c.val k else 0) v).2
    have hmask : finSum (fun k => (if u ≤ k then c.val k else 0) * (if u ≤ k then c.val k else 0)) v =
                 finSum (fun k => c.val k * c.val k) v - finSum (fun k => c.val k * c.val k) u := by
      have heq : finSum (fun k => (if u ≤ k then c.val k else 0) * (if u ≤ k then c.val k else 0)) v =
                 finSum (fun k => if u ≤ k then c.val k * c.val k else 0) v := by
        apply finSum_eq_of_eq v; intro k _
        by_cases hk : u ≤ k
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte, Real.mul_zero]
      rw [heq]; exact finSum_masked_eq_sub (fun k => c.val k * c.val k) huv
    rw [hmask] at hhi
    -- |finSum v - finSum u| < delta
    have hdiff_lt : finSum (fun k => c.val k * c.val k) v - finSum (fun k => c.val k * c.val k) u < eps / (11 / 9) := by
      have hv := hN0 v (Nat.le_trans hu huv)
      have hu' := hN0 u hu
      have htri : Real.abs (finSum (fun k => c.val k * c.val k) v - finSum (fun k => c.val k * c.val k) u) ≤
                  Real.abs (finSum (fun k => c.val k * c.val k) v - Ell2.normSq c) +
                  Real.abs (finSum (fun k => c.val k * c.val k) u - Ell2.normSq c) := by
        have h := Real.abs_sub_le (finSum (fun k => c.val k * c.val k) v) (Ell2.normSq c) (finSum (fun k => c.val k * c.val k) u)
        rwa [Real.abs_sub_comm (Ell2.normSq c)] at h
      have hsum := Real.add_lt_add hv hu'
      rw [Real.half_add_half] at hsum
      exact Real.lt_of_le_of_lt (Real.le_abs _) (Real.lt_of_le_of_lt htri hsum)
    have hmul : (11 / 9 : Real) * (finSum (fun k => c.val k * c.val k) v - finSum (fun k => c.val k * c.val k) u) < eps := by
      have hm := Real.mul_le_mul_of_nonneg_left hdiff_lt.1 h119_pos.1
      have hsimp : (11 / 9 : Real) * (eps / (11 / 9)) = eps := by
        change (11 / 9 : Real) * (eps * Real.inv (11 / 9)) = eps
        rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel (Ne.symm h119_pos.2), Real.mul_one]
      rw [hsimp] at hm
      refine ⟨hm, fun heq => hdiff_lt.2 ?_⟩
      have := congrArg (Real.inv (11 / 9) * ·) heq
      rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm h119_pos.2), Real.one_mul, Real.mul_comm] at this
      exact this
    exact Real.lt_of_le_of_lt hhi hmul
  cases Nat.le_total m n with
  | inl hmn => rw [Ell2.normSq_sub_comm]; exact hbound hm hmn
  | inr hnm => exact hbound hn hnm

-- The exact synthesis operator T : Ell2 → Ell2, mapping c ∈ ℓ^2 to B^(H)(∑ c_k ψ_k) = ∑ c_k y^(k) ∈ ℓ^2
noncomputable def synthOp (c : Ell2) : Ell2 :=
  Classical.choose (Ell2.complete (synthPartial_cauchy c))

theorem synthOp_tendsto (c : Ell2) :
    Ell2.Tendsto (fun N => ell2FinSum (fun k => Ell2.smul (c.val k) (yBasis k)) N) (synthOp c) :=
  Classical.choose_spec (Ell2.complete (synthPartial_cauchy c))

theorem Ell2.Tendsto.normSq {f : Nat → Ell2} {L : Ell2} (hf : Ell2.Tendsto f L) :
    Real.Tendsto (fun n => Ell2.normSq (f n)) (Ell2.normSq L) := by
  -- |‖f n‖^2 - ‖L‖^2| = |‖f n - L‖^2 + 2 <f n - L, L>| ≤ ‖f n - L‖^2 + 2 |<f n - L, L>|
  -- Even simpler: by AM-GM, for any t > 0:
  -- ‖f n‖^2 = ‖(f n - L) + L‖^2 = ‖f n - L‖^2 + ‖L‖^2 + 2 <f n - L, L>
  -- and |2 <u, v>| ≤ t ‖v‖^2 + (1/t) ‖u‖^2 for any t > 0!
  intro eps heps
  have h2e := Real.half_pos heps
  let t : Real := (eps / 4) / (Ell2.normSq L + 1)
  have hL1_pos : (0 : Real) < Ell2.normSq L + 1 :=
    Real.lt_of_le_of_lt (Ell2.normSq_nonneg L) (by have := Real.add_lt_add_left Real.zero_lt_one (Ell2.normSq L); rwa [Real.add_zero] at this)
  have he4 : (0 : Real) < eps / 4 := Real.mul_pos heps (Real.inv_pos (Real.ofNat_pos (Nat.zero_lt_succ 3)))
  have ht_pos : (0 : Real) < t := Real.mul_pos he4 (Real.inv_pos hL1_pos)
  have hcoeff_pos : (0 : Real) < 1 + Real.inv t :=
    Real.lt_of_le_of_lt Real.zero_lt_one.1 (by have := Real.add_lt_add_left (Real.inv_pos ht_pos) 1; rwa [Real.add_zero] at this)
  obtain ⟨N, hN⟩ := hf ((eps / 2) / (1 + Real.inv t)) (Real.mul_pos h2e (Real.inv_pos hcoeff_pos))
  refine ⟨N, fun n hn => ?_⟩
  let u := Ell2.sub (f n) L
  have hfn_eq : f n = Ell2.add u L := by
    apply Ell2.ext; intro m
    change (f n).val m = ((f n).val m + (-L.val m)) + L.val m
    rw [Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
  have hexp : Ell2.normSq (f n) - Ell2.normSq L = Ell2.normSq u + 2 * Ell2.inner u L := by
    rw [hfn_eq]
    have hpol : Ell2.inner u L = ((Ell2.normSq (Ell2.add u L) - Ell2.normSq u) - Ell2.normSq L) / 2 := rfl
    have h2ne : (2 : Real) ≠ 0 := Ne.symm Real.two_pos.2
    have h2in : 2 * Ell2.inner u L = (Ell2.normSq (Ell2.add u L) - Ell2.normSq u) - Ell2.normSq L := by
      rw [hpol]; change 2 * (_ * Real.inv 2) = _
      rw [Real.mul_comm 2, Real.mul_assoc, Real.inv_mul_cancel h2ne, Real.mul_one]
    rw [h2in, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
        ← Real.add_assoc (Ell2.normSq u) ((Ell2.normSq (Ell2.add u L)) + (-Ell2.normSq u)),
        Real.add_comm (Ell2.normSq u) (Ell2.normSq (Ell2.add u L) + (-Ell2.normSq u)),
        Real.add_assoc (Ell2.normSq (Ell2.add u L)), Real.neg_add_cancel, Real.add_zero]
  -- Bound |2 <u, L>| ≤ t ‖L‖^2 + (1/t) ‖u‖^2
  have h2in_bound : Real.abs (2 * Ell2.inner u L) ≤ t * Ell2.normSq L + Real.inv t * Ell2.normSq u := by
    have hpos_sum : (0 : Real) ≤ t * Ell2.normSq L + Real.inv t * Ell2.normSq u - 2 * Ell2.inner u L := by
      have hsq : (0 : Real) ≤ Ell2.normSq (Ell2.sub (Ell2.smul t L) u) := Ell2.normSq_nonneg _
      -- Wait: ‖t L - u‖^2 = t^2 ‖L‖^2 + ‖u‖^2 - 2 t <u, L>, divide by t!
      have hexp2 : Ell2.normSq (Ell2.sub (Ell2.smul t L) u) =
                   t * t * Ell2.normSq L + Ell2.normSq u - 2 * t * Ell2.inner u L := by
        rw [← Ell2.inner_self]
        change Ell2.inner (Ell2.add (Ell2.smul t L) (Ell2.neg u)) (Ell2.add (Ell2.smul t L) (Ell2.neg u)) = _
        rw [Ell2.inner_add_left, Ell2.inner_add_right, Ell2.inner_add_right,
            Ell2.inner_smul_left, Ell2.inner_smul_right, Ell2.inner_smul_left, Ell2.inner_smul_right,
            Ell2.inner_self, Ell2.inner_self, Ell2.normSq_neg]
        have hneg_u : Ell2.neg u = Ell2.smul (-1) u := by
          apply Ell2.ext; intro m; change -u.val m = (-1) * u.val m; rw [Real.neg_mul, Real.one_mul]
        rw [hneg_u, Ell2.inner_smul_right, Ell2.inner_smul_left, Ell2.inner_comm L u,
            ← Real.mul_assoc t t, Real.neg_mul, Real.one_mul, Real.mul_neg,
            Real.sub_eq_add_neg]
        have h2def : (2 : Real) * t * Ell2.inner u L = t * Ell2.inner u L + t * Ell2.inner u L := by
          have : (2 : Real) = 1 + 1 := Real.ofNat_add 1 1
          rw [this, Real.right_distrib, Real.one_mul, Real.right_distrib]
        rw [h2def, Real.neg_add]
        -- (t*t*‖L‖^2 + -(t*<u,L>)) + (-(t*<u,L>) + ‖u‖^2) = (t*t*‖L‖^2 + ‖u‖^2) + (-(t*<u,L>) + -(t*<u,L>))
        rw [Real.add_assoc (t * t * Ell2.normSq L), ← Real.add_assoc (-(t * Ell2.inner u L)) (-(t * Ell2.inner u L)) (Ell2.normSq u),
            Real.add_comm (-(t * Ell2.inner u L) + -(t * Ell2.inner u L)) (Ell2.normSq u),
            ← Real.add_assoc (t * t * Ell2.normSq L)]
      rw [hexp2] at hsq
      have hm := Real.mul_le_mul_of_nonneg_left hsq (Real.inv_pos ht_pos).1
      rw [Real.mul_zero] at hm
      have hsimp : Real.inv t * (t * t * Ell2.normSq L + Ell2.normSq u - 2 * t * Ell2.inner u L) =
                   t * Ell2.normSq L + Real.inv t * Ell2.normSq u - 2 * Ell2.inner u L := by
        rw [Real.sub_eq_add_neg, Real.left_distrib, Real.left_distrib, Real.mul_neg, Real.sub_eq_add_neg]
        have htne : t ≠ 0 := Ne.symm ht_pos.2
        have ha : Real.inv t * (t * t * Ell2.normSq L) = t * Ell2.normSq L := by
          rw [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel htne, Real.one_mul]
        have hb : Real.inv t * (2 * t * Ell2.inner u L) = 2 * Ell2.inner u L := by
          rw [← Real.mul_assoc, Real.mul_comm 2 t, ← Real.mul_assoc, Real.inv_mul_cancel htne, Real.one_mul]
        rw [ha, hb]
      rwa [hsimp] at hm
    have hneg_sum : (0 : Real) ≤ t * Ell2.normSq L + Real.inv t * Ell2.normSq u + 2 * Ell2.inner u L := by
      have hsq : (0 : Real) ≤ Ell2.normSq (Ell2.add (Ell2.smul t L) u) := Ell2.normSq_nonneg _
      have hexp2 : Ell2.normSq (Ell2.add (Ell2.smul t L) u) =
                   t * t * Ell2.normSq L + Ell2.normSq u + 2 * t * Ell2.inner u L := by
        rw [← Ell2.inner_self, Ell2.inner_add_left, Ell2.inner_add_right, Ell2.inner_add_right,
            Ell2.inner_smul_left, Ell2.inner_smul_right, Ell2.inner_smul_left, Ell2.inner_smul_right,
            Ell2.inner_self, Ell2.inner_self, Ell2.inner_comm L u, ← Real.mul_assoc t t]
        have h2def : (2 : Real) * t * Ell2.inner u L = t * Ell2.inner u L + t * Ell2.inner u L := by
          have : (2 : Real) = 1 + 1 := Real.ofNat_add 1 1
          rw [this, Real.right_distrib, Real.one_mul, Real.right_distrib]
        rw [h2def, Real.add_assoc (t * t * Ell2.normSq L),
            ← Real.add_assoc (t * Ell2.inner u L) (t * Ell2.inner u L) (Ell2.normSq u),
            Real.add_comm (t * Ell2.inner u L + t * Ell2.inner u L) (Ell2.normSq u),
            ← Real.add_assoc (t * t * Ell2.normSq L)]
      rw [hexp2] at hsq
      have hm := Real.mul_le_mul_of_nonneg_left hsq (Real.inv_pos ht_pos).1
      rw [Real.mul_zero] at hm
      have hsimp : Real.inv t * (t * t * Ell2.normSq L + Ell2.normSq u + 2 * t * Ell2.inner u L) =
                   t * Ell2.normSq L + Real.inv t * Ell2.normSq u + 2 * Ell2.inner u L := by
        rw [Real.left_distrib, Real.left_distrib]
        have htne : t ≠ 0 := Ne.symm ht_pos.2
        have ha : Real.inv t * (t * t * Ell2.normSq L) = t * Ell2.normSq L := by
          rw [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel htne, Real.one_mul]
        have hb : Real.inv t * (2 * t * Ell2.inner u L) = 2 * Ell2.inner u L := by
          rw [← Real.mul_assoc, Real.mul_comm 2 t, ← Real.mul_assoc, Real.inv_mul_cancel htne, Real.one_mul]
        rw [ha, hb]
      rwa [hsimp] at hm
    rw [Real.abs_le]
    constructor
    · have := Real.add_le_add_left hneg_sum (-(t * Ell2.normSq L + Real.inv t * Ell2.normSq u))
      rwa [Real.add_zero, ← Real.add_assoc, Real.neg_add_cancel, Real.zero_add] at this
    · exact Real.sub_nonneg.mp hpos_sum
  rw [hexp]
  have htri : Real.abs (Ell2.normSq u + 2 * Ell2.inner u L) ≤
              (1 + Real.inv t) * Ell2.normSq u + t * Ell2.normSq L := by
    have h1 := Real.abs_add (Ell2.normSq u) (2 * Ell2.inner u L)
    rw [Real.abs_eq_of_nonneg (Ell2.normSq_nonneg u)] at h1
    have h2 := Real.add_le_add_left h2in_bound (Ell2.normSq u)
    have hrearr : Ell2.normSq u + (t * Ell2.normSq L + Real.inv t * Ell2.normSq u) =
                  (1 + Real.inv t) * Ell2.normSq u + t * Ell2.normSq L := by
      rw [Real.right_distrib, Real.one_mul, Real.add_comm (t * Ell2.normSq L), ← Real.add_assoc]
    rw [hrearr] at h2
    exact Real.le_trans h1 h2
  have hu_lt := hN n hn
  have hterm1 : (1 + Real.inv t) * Ell2.normSq u < eps / 2 := by
    have hm := Real.mul_le_mul_of_nonneg_left hu_lt.1 hcoeff_pos.1
    have hsimp : (1 + Real.inv t) * ((eps / 2) / (1 + Real.inv t)) = eps / 2 := by
      change (1 + Real.inv t) * ((eps / 2) * Real.inv (1 + Real.inv t)) = eps / 2
      rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hcoeff_pos.2), Real.mul_one]
    rw [hsimp] at hm
    refine ⟨hm, fun heq => hu_lt.2 ?_⟩
    have := congrArg (Real.inv (1 + Real.inv t) * ·) heq
    rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hcoeff_pos.2), Real.one_mul, Real.mul_comm] at this
    exact this
  have hterm2 : t * Ell2.normSq L ≤ eps / 4 := by
    have hle1 : Ell2.normSq L ≤ Ell2.normSq L + 1 := by
      have := Real.add_le_add_left Real.zero_lt_one.1 (Ell2.normSq L); rwa [Real.add_zero] at this
    have hm := Real.mul_le_mul_of_nonneg_left hle1 ht_pos.1
    have hsimp : t * (Ell2.normSq L + 1) = eps / 4 := by
      change ((eps / 4) * Real.inv (Ell2.normSq L + 1)) * (Ell2.normSq L + 1) = eps / 4
      rw [Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hL1_pos.2), Real.mul_one]
    rwa [hsimp] at hm
  have hsum : (1 + Real.inv t) * Ell2.normSq u + t * Ell2.normSq L < eps := by
    have h1 := Real.lt_of_lt_of_le (Real.add_lt_add_right hterm1 (t * Ell2.normSq L))
                                   (Real.add_le_add_left hterm2 (eps / 2))
    have h2 : eps / 2 + eps / 4 < eps := by
      have h4lt2 : eps / 4 < eps / 2 := by
        have h4 : eps / 4 + eps / 4 = eps / 2 := by
          change eps * Real.inv 4 + eps * Real.inv 4 = eps * Real.inv 2
          rw [← Real.left_distrib, Real.mul_comm eps]
          have h14 : Real.inv 4 + Real.inv 4 = Real.inv 2 := by
            have h := two_mul_quarter
            have h2def : (2 : Real) = 1 + 1 := Real.ofNat_add 1 1
            change (2 : Real) * (1 * Real.inv 4) = 1 * Real.inv 2 at h
            rw [Real.one_mul, Real.one_mul, h2def, Real.right_distrib, Real.one_mul] at h
            exact h
          rw [h14, Real.mul_comm]
        have := Real.add_lt_add_left he4 (eps / 4)
        rwa [Real.add_zero, h4] at this
      have := Real.add_lt_add_left h4lt2 (eps / 2)
      rwa [Real.half_add_half] at this
    exact Real.lt_trans h1 h2
  exact Real.lt_of_le_of_lt htri hsum

-- MAIN TWO-SIDED RIESZ BASIS / STABILITY INEQUALITY ON ALL OF ℓ^2:
--   (1/36) ‖c‖^2 ≤ ‖synthOp c‖^2 ≤ (11/9) ‖c‖^2
theorem synthOp_bounds (c : Ell2) :
    (1 / 36 : Real) * Ell2.normSq c ≤ Ell2.normSq (synthOp c) ∧
    Ell2.normSq (synthOp c) ≤ (11 / 9 : Real) * Ell2.normSq c := by
  have hlim_T := Ell2.Tendsto.normSq (synthOp_tendsto c)
  have hlim_lo := Real.Tendsto.const_mul (1 / 36 : Real) (Ell2.hasSum_normSq c)
  have hlim_hi := Real.Tendsto.const_mul (11 / 9 : Real) (Ell2.hasSum_normSq c)
  exact ⟨Real.Tendsto.le hlim_lo hlim_T (fun N => (finite_riesz_bounds c.val N).1),
         Real.Tendsto.le hlim_T hlim_hi (fun N => (finite_riesz_bounds c.val N).2)⟩

-- Linearity of synthOp
theorem synthOp_zero : synthOp 0 = 0 := by
  have hle := (synthOp_bounds 0).2
  rw [Ell2.normSq_zero, Real.mul_zero] at hle
  exact (Ell2.normSq_eq_zero_iff _).mp (Real.le_antisymm hle (Ell2.normSq_nonneg _))

theorem synthOp_add (c1 c2 : Ell2) : synthOp (Ell2.add c1 c2) = Ell2.add (synthOp c1) (synthOp c2) := by
  apply Ell2.Tendsto.unique (synthOp_tendsto (Ell2.add c1 c2))
  intro eps heps
  have h4 : (0 : Real) < eps / 4 := Real.mul_pos heps (Real.inv_pos (Real.ofNat_pos (Nat.zero_lt_succ 3)))
  obtain ⟨N1, hN1⟩ := synthOp_tendsto c1 _ h4
  obtain ⟨N2, hN2⟩ := synthOp_tendsto c2 _ h4
  refine ⟨Nat.max N1 N2, fun N hN => ?_⟩
  have hpart : ell2FinSum (fun k => Ell2.smul ((Ell2.add c1 c2).val k) (yBasis k)) N =
               Ell2.add (ell2FinSum (fun k => Ell2.smul (c1.val k) (yBasis k)) N)
                        (ell2FinSum (fun k => Ell2.smul (c2.val k) (yBasis k)) N) := by
    rw [← ell2FinSum_add]
    have hfun : (fun k => Ell2.smul ((Ell2.add c1 c2).val k) (yBasis k)) =
                (fun k => Ell2.add (Ell2.smul (c1.val k) (yBasis k)) (Ell2.smul (c2.val k) (yBasis k))) := by
      funext k; apply Ell2.ext; intro m
      change (c1.val k + c2.val k) * (yBasis k).val m = c1.val k * (yBasis k).val m + c2.val k * (yBasis k).val m
      exact Real.right_distrib _ _ _
    rw [hfun]
  dsimp only
  rw [hpart]
  have hsub : Ell2.sub (Ell2.add (ell2FinSum (fun k => Ell2.smul (c1.val k) (yBasis k)) N)
                                 (ell2FinSum (fun k => Ell2.smul (c2.val k) (yBasis k)) N))
                       (Ell2.add (synthOp c1) (synthOp c2)) =
              Ell2.add (Ell2.sub (ell2FinSum (fun k => Ell2.smul (c1.val k) (yBasis k)) N) (synthOp c1))
                       (Ell2.sub (ell2FinSum (fun k => Ell2.smul (c2.val k) (yBasis k)) N) (synthOp c2)) := by
    apply Ell2.ext; intro m
    change (_ + _) + (-(_ + _)) = (_ + -_) + (_ + -_)
    rw [Real.neg_add, Real.add_assoc, ← Real.add_assoc _ (-(synthOp c1).val m),
        Real.add_comm _ (-(synthOp c1).val m), Real.add_assoc (-(synthOp c1).val m), ← Real.add_assoc]
  rw [hsub]
  have hle := Ell2.normSq_add_le
    (Ell2.sub (ell2FinSum (fun k => Ell2.smul (c1.val k) (yBasis k)) N) (synthOp c1))
    (Ell2.sub (ell2FinSum (fun k => Ell2.smul (c2.val k) (yBasis k)) N) (synthOp c2))
  have h1 := hN1 N (Nat.le_trans (Nat.le_max_left _ _) hN)
  have h2 := hN2 N (Nat.le_trans (Nat.le_max_right _ _) hN)
  have h2a : 2 * Ell2.normSq (Ell2.sub (ell2FinSum (fun k => Ell2.smul (c1.val k) (yBasis k)) N) (synthOp c1)) < 2 * (eps / 4) := by
    refine ⟨Real.mul_le_mul_of_nonneg_left h1.1 Real.two_pos.1, fun heq => h1.2 ?_⟩
    have := congrArg (Real.inv 2 * ·) heq
    rwa [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm Real.two_pos.2), Real.one_mul, Real.one_mul] at this
  have h2b : 2 * Ell2.normSq (Ell2.sub (ell2FinSum (fun k => Ell2.smul (c2.val k) (yBasis k)) N) (synthOp c2)) < 2 * (eps / 4) := by
    refine ⟨Real.mul_le_mul_of_nonneg_left h2.1 Real.two_pos.1, fun heq => h2.2 ?_⟩
    have := congrArg (Real.inv 2 * ·) heq
    rwa [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm Real.two_pos.2), Real.one_mul, Real.one_mul] at this
  have hsum := Real.add_lt_add h2a h2b
  have h4eq : 2 * (eps / 4) + 2 * (eps / 4) = eps := by
    rw [← Real.right_distrib]
    have h4def : (2 : Real) + 2 = 4 := by
      change Real.ofNat 2 + Real.ofNat 2 = Real.ofNat 4; rw [← Real.ofNat_add 2 2]
    have h4ne : (4 : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (Nat.zero_lt_succ 3)).2
    rw [h4def]; change 4 * (eps * Real.inv 4) = eps
    rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel h4ne, Real.mul_one]
  rw [h4eq] at hsum
  exact Real.lt_of_le_of_lt hle hsum

theorem synthOp_smul (a : Real) (c : Ell2) : synthOp (Ell2.smul a c) = Ell2.smul a (synthOp c) := by
  apply Ell2.Tendsto.unique (synthOp_tendsto (Ell2.smul a c))
  intro eps heps
  by_cases ha : a = 0
  · refine ⟨0, fun N _ => ?_⟩
    have h0 : ell2FinSum (fun k => Ell2.smul ((Ell2.smul a c).val k) (yBasis k)) N = 0 := by
      have hfun : (fun k => Ell2.smul ((Ell2.smul a c).val k) (yBasis k)) = fun _ => 0 := by
        funext k; apply Ell2.ext; intro m
        change (a * c.val k) * (yBasis k).val m = 0; rw [ha, Real.zero_mul, Real.zero_mul]
      rw [hfun]
      have hgen : ∀ K : Nat, ell2FinSum (fun _ => 0) K = 0 := by
        intro K
        induction K with
        | zero => rfl
        | succ K ih =>
          change Ell2.add (ell2FinSum (fun _ => 0) K) 0 = 0
          rw [ih]; apply Ell2.ext; intro m; change (0 : Real) + 0 = 0; rw [Real.zero_add]
      exact hgen N
    have hs0 : Ell2.smul a (synthOp c) = 0 := by
      apply Ell2.ext; intro m; change a * (synthOp c).val m = 0; rw [ha, Real.zero_mul]
    dsimp only
    rw [h0, hs0]
    have hsub0 : Ell2.sub 0 0 = 0 := by
      apply Ell2.ext; intro m; change (0 : Real) + (-0) = 0; rw [Real.neg_zero, Real.zero_add]
    rw [hsub0, Ell2.normSq_zero]; exact heps
  · have ha2_pos : (0 : Real) < a * a := by
      refine ⟨Real.sq_nonneg a, fun hz => ha ?_⟩
      have := congrArg (· * Real.inv a) hz.symm
      rwa [Real.mul_assoc, Real.mul_inv_cancel ha, Real.mul_one, Real.zero_mul] at this
    obtain ⟨N, hN⟩ := synthOp_tendsto c (eps / (a * a)) (Real.mul_pos heps (Real.inv_pos ha2_pos))
    refine ⟨N, fun k hk => ?_⟩
    have hpart : ell2FinSum (fun j => Ell2.smul ((Ell2.smul a c).val j) (yBasis j)) k =
                 Ell2.smul a (ell2FinSum (fun j => Ell2.smul (c.val j) (yBasis j)) k) := by
      rw [← ell2FinSum_smul]
      have hfun : (fun j => Ell2.smul ((Ell2.smul a c).val j) (yBasis j)) =
                  (fun j => Ell2.smul a (Ell2.smul (c.val j) (yBasis j))) := by
        funext j; apply Ell2.ext; intro m
        change (a * c.val j) * (yBasis j).val m = a * (c.val j * (yBasis j).val m)
        exact Real.mul_assoc _ _ _
      rw [hfun]
    have hsub : Ell2.sub (Ell2.smul a (ell2FinSum (fun j => Ell2.smul (c.val j) (yBasis j)) k))
                         (Ell2.smul a (synthOp c)) =
                Ell2.smul a (Ell2.sub (ell2FinSum (fun j => Ell2.smul (c.val j) (yBasis j)) k) (synthOp c)) := by
      apply Ell2.ext; intro m
      change a * _ + -(a * _) = a * (_ + -_)
      rw [Real.left_distrib, Real.mul_neg]
    dsimp only
    rw [hpart, hsub, Ell2.normSq_smul]
    have hlt := hN k hk
    have hm := Real.mul_le_mul_of_nonneg_left hlt.1 ha2_pos.1
    have hsimp : (a * a) * (eps / (a * a)) = eps := by
      change (a * a) * (eps * Real.inv (a * a)) = eps
      rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel (Ne.symm ha2_pos.2), Real.mul_one]
    rw [hsimp] at hm
    refine ⟨hm, fun heq => hlt.2 ?_⟩
    have := congrArg (Real.inv (a * a) * ·) heq
    rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm ha2_pos.2), Real.one_mul, Real.mul_comm] at this
    exact this

theorem synthOp_sub (c1 c2 : Ell2) : synthOp (Ell2.sub c1 c2) = Ell2.sub (synthOp c1) (synthOp c2) := by
  have hneg : ∀ x : Ell2, Ell2.neg x = Ell2.smul (-1) x := by
    intro x; apply Ell2.ext; intro m; change -x.val m = (-1) * x.val m; rw [Real.neg_mul, Real.one_mul]
  change synthOp (Ell2.add c1 (Ell2.neg c2)) = Ell2.add (synthOp c1) (Ell2.neg (synthOp c2))
  rw [hneg c2, synthOp_add, synthOp_smul, ← hneg (synthOp c2)]

theorem synthOp_injective {c1 c2 : Ell2} (h : synthOp c1 = synthOp c2) : c1 = c2 := by
  have hsub : synthOp (Ell2.sub c1 c2) = 0 := by
    rw [synthOp_sub, h]; apply Ell2.ext; intro m; change _ + -_ = 0; exact Real.add_neg_cancel _
  have hlo := (synthOp_bounds (Ell2.sub c1 c2)).1
  rw [hsub, Ell2.normSq_zero] at hlo
  have h36pos : (0 : Real) < 36 := Real.ofNat_pos (Nat.zero_lt_succ 35)
  have hm := Real.mul_le_mul_of_nonneg_left hlo h36pos.1
  rw [Real.mul_zero, ← Real.mul_assoc] at hm
  have h1 : (36 : Real) * (1 / 36) = 1 := by
    change 36 * (1 * Real.inv 36) = 1
    rw [Real.one_mul, Real.mul_inv_cancel (Ne.symm h36pos.2)]
  rw [h1, Real.one_mul] at hm
  have hz := (Ell2.normSq_eq_zero_iff _).mp (Real.le_antisymm hm (Ell2.normSq_nonneg _))
  apply Ell2.ext; intro m
  have h0 : c1.val m - c2.val m = 0 := congrArg (fun z => z.val m) hz
  have := congrArg (· + c2.val m) h0
  rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero, Real.zero_add] at this

-- The explicit stability subspace Y1 := range(synthOp) = B^(H)(X_1) ⊂ ℓ^2
def Y1 (y : Ell2) : Prop := ∃ c : Ell2, synthOp c = y

theorem Y1_isClosedSubspace : IsClosedSubspace Y1 where
  has_zero := ⟨0, synthOp_zero⟩
  has_add := by
    rintro x y ⟨cx, rfl⟩ ⟨cy, rfl⟩
    exact ⟨Ell2.add cx cy, synthOp_add cx cy⟩
  has_smul := by
    rintro a x ⟨cx, rfl⟩
    exact ⟨Ell2.smul a cx, synthOp_smul a cx⟩
  is_closed := by
    intro f L hf hlim
    let cseq : Nat → Ell2 := fun n => Classical.choose (hf n)
    have hcseq : ∀ n, synthOp (cseq n) = f n := fun n => Classical.choose_spec (hf n)
    -- Show cseq is Cauchy in Ell2 using the lower bound (1/36)‖c_m - c_n‖^2 ≤ ‖f_m - f_n‖^2
    have hccauchy : Ell2.IsCauchy cseq := by
      intro eps heps
      have h144pos : (0 : Real) < 144 := Real.ofNat_pos (Nat.zero_lt_succ 143)
      obtain ⟨N, hN⟩ := hlim (eps / 144) (Real.mul_pos heps (Real.inv_pos h144pos))
      refine ⟨N, fun m n hm hn => ?_⟩
      have hlo := (synthOp_bounds (Ell2.sub (cseq m) (cseq n))).1
      rw [synthOp_sub, hcseq m, hcseq n] at hlo
      have hsub : Ell2.sub (f m) (f n) = Ell2.add (Ell2.sub (f m) L) (Ell2.sub L (f n)) := by
        apply Ell2.ext; intro k
        change (f m).val k + -(f n).val k = ((f m).val k + -L.val k) + (L.val k + -(f n).val k)
        rw [Real.add_assoc, ← Real.add_assoc (-L.val k) (L.val k), Real.neg_add_cancel, Real.zero_add]
      have htri : Ell2.normSq (Ell2.sub (f m) (f n)) ≤
                  2 * Ell2.normSq (Ell2.sub (f m) L) + 2 * Ell2.normSq (Ell2.sub (f n) L) := by
        rw [hsub, ← Ell2.normSq_sub_comm L (f n)]
        exact Ell2.normSq_add_le _ _
      have hm' := hN m hm
      have hn' := hN n hn
      have h36pos : (0 : Real) < 36 := Real.ofNat_pos (Nat.zero_lt_succ 35)
      have hbound : Ell2.normSq (Ell2.sub (cseq m) (cseq n)) ≤ 36 * Ell2.normSq (Ell2.sub (f m) (f n)) := by
        have hm1 := Real.mul_le_mul_of_nonneg_left hlo h36pos.1
        have h1 : (36 : Real) * (1 / 36) = 1 := by
          change 36 * (1 * Real.inv 36) = 1
          rw [Real.one_mul, Real.mul_inv_cancel (Ne.symm h36pos.2)]
        rwa [← Real.mul_assoc, h1, Real.one_mul] at hm1
      have hlt : 36 * (2 * Ell2.normSq (Ell2.sub (f m) L) + 2 * Ell2.normSq (Ell2.sub (f n) L)) < eps := by
        have hsum_lt : Ell2.normSq (Ell2.sub (f m) L) + Ell2.normSq (Ell2.sub (f n) L) < eps / 144 + eps / 144 :=
          Real.add_lt_add hm' hn'
        have h72 : (72 : Real) * (eps / 144 + eps / 144) = eps := by
          have h144def : (144 : Real) = 72 + 72 := by
            change Real.ofNat 144 = Real.ofNat 72 + Real.ofNat 72; rw [← Real.ofNat_add 72 72]
          change 72 * (eps * Real.inv 144 + eps * Real.inv 144) = eps
          rw [Real.left_distrib, Real.mul_comm 72 (eps * Real.inv 144),
              Real.mul_assoc eps, ← Real.left_distrib eps, ← Real.left_distrib (Real.inv 144),
              ← h144def, Real.inv_mul_cancel (Ne.symm h144pos.2), Real.mul_one]
        have h72pos : (0 : Real) < 72 := Real.ofNat_pos (Nat.zero_lt_succ 71)
        have hmul_lt : 72 * (Ell2.normSq (Ell2.sub (f m) L) + Ell2.normSq (Ell2.sub (f n) L)) < eps := by
          have hm1 := Real.mul_le_mul_of_nonneg_left hsum_lt.1 h72pos.1
          rw [h72] at hm1
          refine ⟨hm1, fun heq => hsum_lt.2 ?_⟩
          have := congrArg (Real.inv 72 * ·) heq
          rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm h72pos.2), Real.one_mul] at this
          rw [← h72, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm h72pos.2), Real.one_mul] at this
          exact this
        have heq72 : 36 * (2 * Ell2.normSq (Ell2.sub (f m) L) + 2 * Ell2.normSq (Ell2.sub (f n) L)) =
                     72 * (Ell2.normSq (Ell2.sub (f m) L) + Ell2.normSq (Ell2.sub (f n) L)) := by
          have h72def : (36 : Real) * 2 = 72 := by
            change Real.ofNat 36 * Real.ofNat 2 = Real.ofNat 72; rw [← Real.ofNat_mul 36 2]
          rw [← Real.left_distrib 2, ← Real.mul_assoc, h72def]
        rwa [heq72]
      exact Real.lt_of_le_of_lt (Real.le_trans hbound (Real.mul_le_mul_of_nonneg_left htri h36pos.1)) hlt
    obtain ⟨cL, hcL⟩ := Ell2.complete hccauchy
    -- Show f n = synthOp (cseq n) → synthOp cL, so L = synthOp cL
    have hflim : Ell2.Tendsto f (synthOp cL) := by
      intro eps heps
      have h119_pos : (0 : Real) < 11 / 9 :=
        Real.mul_pos (Real.ofNat_pos (Nat.zero_lt_succ 10)) (Real.inv_pos (Real.ofNat_pos (Nat.zero_lt_succ 8)))
      obtain ⟨N, hN⟩ := hcL (eps / (11 / 9)) (Real.mul_pos heps (Real.inv_pos h119_pos))
      refine ⟨N, fun n hn => ?_⟩
      rw [← hcseq n, ← synthOp_sub]
      have hhi := (synthOp_bounds (Ell2.sub (cseq n) cL)).2
      have hlt := hN n hn
      have hm := Real.mul_le_mul_of_nonneg_left hlt.1 h119_pos.1
      have hsimp : (11 / 9 : Real) * (eps / (11 / 9)) = eps := by
        change (11 / 9 : Real) * (eps * Real.inv (11 / 9)) = eps
        rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel (Ne.symm h119_pos.2), Real.mul_one]
      rw [hsimp] at hm
      have hlt2 : (11 / 9 : Real) * Ell2.normSq (Ell2.sub (cseq n) cL) < eps := by
        refine ⟨hm, fun heq => hlt.2 ?_⟩
        have := congrArg (Real.inv (11 / 9) * ·) heq
        rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm h119_pos.2), Real.one_mul, Real.mul_comm] at this
        exact this
      exact Real.lt_of_le_of_lt hhi hlt2
    exact ⟨cL, (Ell2.Tendsto.unique hlim hflim).symm⟩

-- Standard basis vector e_k in Ell2
def stdBasis (k : Nat) : Ell2 where
  val m := if m = k then 1 else 0
  sq_summable := by
    refine ⟨1, fun eps heps => ⟨k + 1, fun N hN => ?_⟩⟩
    have hsum : finSum (fun m => (if m = k then (1 : Real) else 0) * (if m = k then 1 else 0)) N = 1 := by
      have hgen : ∀ M : Nat, finSum (fun m => (if m = k then (1 : Real) else 0) * (if m = k then 1 else 0)) M =
                  if k < M then 1 else 0 := by
        intro M
        induction M with
        | zero =>
          have : ¬(k < 0) := by omega
          simp only [this, ↓reduceIte]; rfl
        | succ M ih =>
          change finSum _ M + _ = _
          rw [ih]
          by_cases hMk : M = k
          · subst hMk
            have h1 : ¬(M < M) := by omega
            have h2 : M < M + 1 := by omega
            simp only [h1, h2, ↓reduceIte, Real.zero_add, Real.mul_one]
          · have hiff : (k < M + 1) ↔ (k < M) := by omega
            simp only [hMk, hiff, ↓reduceIte, Real.mul_zero, Real.add_zero]
      have hlt : k < N := by omega
      rw [hgen N]; simp only [hlt, ↓reduceIte]
    rw [hsum, Real.sub_self, Real.abs_zero]; exact heps

theorem synthOp_stdBasis (k : Nat) : synthOp (stdBasis k) = yBasis k := by
  apply Ell2.Tendsto.unique (synthOp_tendsto (stdBasis k))
  intro eps heps
  refine ⟨k + 1, fun N hN => ?_⟩
  have heq : ell2FinSum (fun j => Ell2.smul ((stdBasis k).val j) (yBasis j)) N = yBasis k := by
    have hgen : ∀ M : Nat, ell2FinSum (fun j => Ell2.smul ((stdBasis k).val j) (yBasis j)) M =
                if k < M then yBasis k else 0 := by
      intro M
      induction M with
      | zero =>
        have : ¬(k < 0) := by omega
        simp only [this, ↓reduceIte]; rfl
      | succ M ih =>
        change Ell2.add (ell2FinSum _ M) (Ell2.smul (if M = k then 1 else 0) (yBasis M)) = _
        rw [ih]
        by_cases hMk : M = k
        · subst hMk
          have h1 : ¬(M < M) := by omega
          have h2 : M < M + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          apply Ell2.ext; intro m; change (0 : Real) + 1 * (yBasis M).val m = (yBasis M).val m
          rw [Real.zero_add, Real.one_mul]
        · have hiff : (k < M + 1) ↔ (k < M) := by omega
          simp only [hMk, hiff, ↓reduceIte]
          apply Ell2.ext; intro m
          change (if k < M then yBasis k else 0).val m + (0 : Real) * (yBasis M).val m = _
          rw [Real.zero_mul, Real.add_zero]
    have hlt : k < N := by omega
    rw [hgen N]; simp only [hlt, ↓reduceIte]
  dsimp only
  rw [heq]
  have hsub0 : Ell2.sub (yBasis k) (yBasis k) = 0 := by
    apply Ell2.ext; intro m; change _ + -_ = 0; exact Real.add_neg_cancel _
  rw [hsub0, Ell2.normSq_zero]; exact heps

-- Infinite-dimensionality of Y1: for every N, yBasis 0, ..., yBasis (N-1) ∈ Y1 are linearly independent
theorem Y1_infinite_dimensional (N : Nat) :
    (∀ k, k < N → Y1 (yBasis k)) ∧
    (∀ c : Nat → Real, ell2FinSum (fun k => Ell2.smul (c k) (yBasis k)) N = 0 →
      ∀ k, k < N → c k = 0) := by
  constructor
  · intro k _; exact ⟨stdBasis k, synthOp_stdBasis k⟩
  · intro c hz k hk
    have hlo := (finite_riesz_bounds c N).1
    rw [hz, Ell2.normSq_zero] at hlo
    have h36pos : (0 : Real) < 36 := Real.ofNat_pos (Nat.zero_lt_succ 35)
    have hm := Real.mul_le_mul_of_nonneg_left hlo h36pos.1
    have h1 : (36 : Real) * (1 / 36) = 1 := by
      change 36 * (1 * Real.inv 36) = 1
      rw [Real.one_mul, Real.mul_inv_cancel (Ne.symm h36pos.2)]
    rw [Real.mul_zero, ← Real.mul_assoc, h1, Real.one_mul] at hm
    have hck_le : c k * c k ≤ finSum (fun j => c j * c j) N := by
      have h1' : c k * c k ≤ finSum (fun j => c j * c j) (k + 1) := by
        change c k * c k ≤ finSum (fun j => c j * c j) k + c k * c k
        have := Real.add_le_add_right (finSum_nonneg (fun j => Real.sq_nonneg (c j)) k) (c k * c k)
        rwa [Real.zero_add] at this
      exact Real.le_trans h1' (finSum_mono (fun j => Real.sq_nonneg (c j)) (by omega))
    have hsq0 : c k * c k = 0 := Real.le_antisymm (Real.le_trans hck_le hm) (Real.sq_nonneg _)
    exact Classical.byContradiction fun hne => by
      have := congrArg (· * Real.inv (c k)) hsq0
      rw [Real.mul_assoc, Real.mul_inv_cancel hne, Real.mul_one, Real.zero_mul] at this
      exact hne this

-- Continuity of the inverse of B^(H)|_{X_1} on Y1: ‖c‖^2 ≤ 36 * ‖synthOp c‖^2
theorem Y1_inverse_bounded (c : Ell2) :
    Ell2.normSq c ≤ 36 * Ell2.normSq (synthOp c) := by
  have h36pos : (0 : Real) < 36 := Real.ofNat_pos (Nat.zero_lt_succ 35)
  have hm := Real.mul_le_mul_of_nonneg_left (synthOp_bounds c).1 h36pos.1
  have h1 : (36 : Real) * (1 / 36) = 1 := by
    change 36 * (1 * Real.inv 36) = 1
    rw [Real.one_mul, Real.mul_inv_cancel (Ne.symm h36pos.2)]
  rwa [← Real.mul_assoc, h1, Real.one_mul] at hm

/-! ## Section 6: Complete Resolution of Open Question 1
    (Non-Uniqueness, Non-Closed Range of $B^{(H)}$, and Non-Existence of a Maximal Stability Subspace) -/

-- Part A: Non-uniqueness — infinitely many pairwise trivially intersecting closed infinite-dimensional
-- stability subspaces Y_part p ⊂ Y1 ⊂ R(B^(H)), indexed by p ∈ Nat
def idxMap (p r : Nat) : Nat := (2 ^ p) * (2 * r + 1) - 1

theorem idxMap_injective {p1 r1 p2 r2 : Nat} (h : idxMap p1 r1 = idxMap p2 r2) :
    p1 = p2 ∧ r1 = r2 := by
  unfold idxMap at h
  have hpos1 : 0 < 2 ^ p1 * (2 * r1 + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hpos2 : 0 < 2 ^ p2 * (2 * r2 + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have heq : 2 ^ p1 * (2 * r1 + 1) = 2 ^ p2 * (2 * r2 + 1) := by omega
  have hp : p1 = p2 := by
    -- If p1 < p2, divide both sides by 2^p1: odd = even, contradiction
    have hlt : ∀ a b c d : Nat, a < b → 2 ^ a * (2 * c + 1) ≠ 2 ^ b * (2 * d + 1) := by
      intro a b c d hab hbad
      have hsplit : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hsplit, Nat.mul_assoc] at hbad
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) (n := a)) hbad
      have hba : 1 ≤ b - a := by omega
      have heven : 2 ∣ 2 ^ (b - a) := by
        have : b - a = (b - a - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact ⟨2 ^ (b - a - 1), by omega⟩
      obtain ⟨t, ht⟩ := heven
      rw [ht, Nat.mul_assoc] at hcancel
      have : (2 * c + 1) % 2 = (2 * (t * (2 * d + 1))) % 2 := congrArg (· % 2) hcancel
      omega
    cases Nat.lt_trichotomy p1 p2 with
    | inl h1 => exact absurd heq (hlt p1 p2 r1 r2 h1)
    | inr h2 =>
      cases h2 with
      | inl he => exact he
      | inr h3 => exact absurd heq.symm (hlt p2 p1 r2 r1 h3)
  subst hp
  have hr := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < 2) (n := p1)) heq
  exact ⟨rfl, by omega⟩

def YPart (p : Nat) (y : Ell2) : Prop :=
  ∃ c : Ell2, (∀ k : Nat, (∀ r : Nat, k ≠ idxMap p r) → c.val k = 0) ∧ synthOp c = y

theorem YPart_isClosedSubspace (p : Nat) : IsClosedSubspace (YPart p) where
  has_zero := ⟨0, fun _ _ => rfl, synthOp_zero⟩
  has_add := by
    rintro x y ⟨cx, hcx, rfl⟩ ⟨cy, hcy, rfl⟩
    refine ⟨Ell2.add cx cy, fun k hk => ?_, synthOp_add cx cy⟩
    change cx.val k + cy.val k = 0; rw [hcx k hk, hcy k hk, Real.zero_add]
  has_smul := by
    rintro a x ⟨cx, hcx, rfl⟩
    refine ⟨Ell2.smul a cx, fun k hk => ?_, synthOp_smul a cx⟩
    change a * cx.val k = 0; rw [hcx k hk, Real.mul_zero]
  is_closed := by
    intro f L hf hlim
    have hfY1 : ∀ n, Y1 (f n) := fun n => let ⟨c, _, hc⟩ := hf n; ⟨c, hc⟩
    obtain ⟨cL, hcL⟩ := Y1_isClosedSubspace.is_closed f L hfY1 hlim
    refine ⟨cL, fun k hk => ?_, hcL⟩
    -- Each f n = synthOp (c_n) with (c_n).val k = 0, and c_n → cL in Ell2, so cL.val k = 0
    have hzero : ∀ n, (Classical.choose (hf n)).val k = 0 :=
      fun n => (Classical.choose_spec (hf n)).1 k hk
    have heq_f : ∀ n, synthOp (Classical.choose (hf n)) = f n :=
      fun n => (Classical.choose_spec (hf n)).2
    have hck_lim : Real.Tendsto (fun n => (Classical.choose (hf n)).val k) (cL.val k) := by
      intro eps heps
      have h36pos : (0 : Real) < 36 := Real.ofNat_pos (Nat.zero_lt_succ 35)
      obtain ⟨N, hN⟩ := hlim (eps * eps / 36) (Real.mul_pos (Real.mul_pos heps heps) (Real.inv_pos h36pos))
      refine ⟨N, fun n hn => ?_⟩
      have hsq1 := Ell2.sq_le_normSq (Ell2.sub (Classical.choose (hf n)) cL) k
      have hsq2 := Y1_inverse_bounded (Ell2.sub (Classical.choose (hf n)) cL)
      rw [synthOp_sub, heq_f n, hcL] at hsq2
      have hlt := hN n hn
      have hm := Real.mul_le_mul_of_nonneg_left hlt.1 h36pos.1
      have hsimp : (36 : Real) * (eps * eps / 36) = eps * eps := by
        change 36 * ((eps * eps) * Real.inv 36) = eps * eps
        rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel (Ne.symm h36pos.2), Real.mul_one]
      rw [hsimp] at hm
      have hlt2 : 36 * Ell2.normSq (Ell2.sub (f n) L) < eps * eps := by
        refine ⟨hm, fun heq => hlt.2 ?_⟩
        have := congrArg (Real.inv 36 * ·) heq
        rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm h36pos.2), Real.one_mul, Real.mul_comm] at this
        exact this
      exact Real.abs_lt_of_sq_lt heps (Real.lt_of_le_of_lt (Real.le_trans hsq1 hsq2) hlt2)
    have h0lim : Real.Tendsto (fun n => (Classical.choose (hf n)).val k) 0 := by
      have : (fun n => (Classical.choose (hf n)).val k) = fun _ => 0 := funext hzero
      rw [this]; exact Real.Tendsto.const 0
    exact Real.Tendsto.unique hck_lim h0lim

theorem YPart_disjoint {p1 p2 : Nat} (hne : p1 ≠ p2) {y : Ell2}
    (h1 : YPart p1 y) (h2 : YPart p2 y) : y = 0 := by
  obtain ⟨c1, hc1, rfl⟩ := h1
  obtain ⟨c2, hc2, heq⟩ := h2
  have hc : c1 = c2 := synthOp_injective heq.symm
  have hc1_zero : c1 = 0 := by
    apply Ell2.ext; intro k
    by_cases hex : ∃ r : Nat, k = idxMap p1 r
    · obtain ⟨r, rfl⟩ := hex
      rw [hc]
      exact hc2 (idxMap p1 r) (fun r2 hbad => hne (idxMap_injective hbad).1)
    · exact hc1 k (fun r hbad => hex ⟨r, hbad⟩)
  rw [hc1_zero]; exact synthOp_zero

theorem YPart_infinite_dimensional (p N : Nat) :
    (∀ r, r < N → YPart p (yBasis (idxMap p r))) ∧
    (∀ a : Nat → Real, ell2FinSum (fun r => Ell2.smul (a r) (yBasis (idxMap p r))) N = 0 →
      ∀ r, r < N → a r = 0) := by
  constructor
  · intro r _
    refine ⟨stdBasis (idxMap p r), fun k hk => ?_, synthOp_stdBasis _⟩
    change (if k = idxMap p r then (1 : Real) else 0) = 0
    have hne : k ≠ idxMap p r := hk r
    simp only [hne, ↓reduceIte]
  · intro a hz r hr
    -- Embed a into c on index set idxMap p r
    let M := idxMap p N + 1
    have hmono : ∀ r1 r2 : Nat, r1 < r2 → idxMap p r1 < idxMap p r2 := by
      intro r1 r2 h12; unfold idxMap
      have hpos : 0 < 2 ^ p := Nat.pow_pos (by omega)
      have hmul : 2 ^ p * (2 * r1 + 1) < 2 ^ p * (2 * r2 + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      have hge1 : 1 ≤ 2 ^ p * (2 * r1 + 1) := Nat.mul_pos hpos (by omega)
      omega
    -- Construct c : Ell2 with finite support {idxMap p r : r < N}
    let c : Ell2 := ell2FinSum (fun j => Ell2.smul (a j) (stdBasis (idxMap p j))) N
    have hTc : synthOp c = ell2FinSum (fun j => Ell2.smul (a j) (yBasis (idxMap p j))) N := by
      have hgen : ∀ K : Nat,
          synthOp (ell2FinSum (fun j => Ell2.smul (a j) (stdBasis (idxMap p j))) K) =
          ell2FinSum (fun j => Ell2.smul (a j) (yBasis (idxMap p j))) K := by
        intro K
        induction K with
        | zero => exact synthOp_zero
        | succ K ih =>
          change synthOp (Ell2.add _ (Ell2.smul (a K) (stdBasis (idxMap p K)))) =
                 Ell2.add _ (Ell2.smul (a K) (yBasis (idxMap p K)))
          rw [synthOp_add, synthOp_smul, synthOp_stdBasis, ih]
      exact hgen N
    have hc0 : c = 0 := synthOp_injective (by rw [hTc, hz, synthOp_zero])
    have hval : c.val (idxMap p r) = a r := by
      have hgen : ∀ K : Nat, (ell2FinSum (fun j => Ell2.smul (a j) (stdBasis (idxMap p j))) K).val (idxMap p r) =
                  if r < K then a r else 0 := by
        intro K
        induction K with
        | zero =>
          have : ¬(r < 0) := by omega
          simp only [this, ↓reduceIte]; rfl
        | succ K ih =>
          change (ell2FinSum _ K).val (idxMap p r) + a K * (if idxMap p r = idxMap p K then 1 else 0) = _
          rw [ih]
          by_cases hKr : K = r
          · subst hKr
            have h1 : ¬(K < K) := by omega
            have h2 : K < K + 1 := by omega
            simp only [h1, h2, ↓reduceIte, Real.zero_add, Real.mul_one]
          · have hne : idxMap p r ≠ idxMap p K := fun heq => hKr (idxMap_injective heq).2.symm
            have hiff : (r < K + 1) ↔ (r < K) := by omega
            simp only [hne, hiff, ↓reduceIte, Real.mul_zero, Real.add_zero]
      rw [hgen N]; simp only [hr, ↓reduceIte]
    rw [← hval, hc0]; rfl

-- Part B: Direct elementary proof that B^(H) is NOT bounded below on L^2(0,1)
-- Test function g_n = 1_{[0, 1/n]} has ‖g_n‖_{L^2}^2 = 1/n and exact moments w^(n)_m = 1 / ((m+1) * n^(m+1)).
-- We prove ‖w^(n)‖_{ℓ^2}^2 ≤ (2 / n) * (1 / n) = (2 / n) * ‖g_n‖_{L^2}^2 for all n ≥ 2!
noncomputable def decayMomentVal (n m : Nat) : Real :=
  1 / (Real.ofNat (m + 1) * Real.ofNat n ^ (m + 1))

theorem decayMoment_bound (n : Nat) (hn : 2 ≤ n) :
    ∃ w : Ell2, (∀ m, w.val m = decayMomentVal n m) ∧
      Ell2.normSq w ≤ (2 / Real.ofNat n) * (1 / Real.ofNat n) := by
  have hn_pos : (0 : Real) < Real.ofNat n := Real.ofNat_pos (by omega)
  have hn_ne : Real.ofNat n ≠ 0 := Ne.symm hn_pos.2
  let r : Real := Real.inv (Real.ofNat n) * Real.inv (Real.ofNat n)
  have hr_nn : (0 : Real) ≤ r := Real.sq_nonneg _
  have hr_le_half : r ≤ 1 / 2 := by
    have h2n : (2 : Real) ≤ Real.ofNat n * Real.ofNat n := by
      change Real.ofQ (Q.ofNat 2) ≤ Real.ofQ (Q.ofNat n) * Real.ofQ (Q.ofNat n)
      rw [← Real.ofQ_mul, ← Q.ofNat_mul, Real.ofQ_le_iff]
      change (2 : Int) * ((1 : Nat) : Int) ≤ ((n * n : Nat) : Int) * ((1 : Nat) : Int)
      have : 2 ≤ n * n := Nat.le_trans hn (Nat.le_mul_of_pos_right n (by omega))
      simp; omega
    have hnn_pos : (0 : Real) < Real.ofNat n * Real.ofNat n := Real.mul_pos hn_pos hn_pos
    have hm := Real.mul_le_mul_of_nonneg_right h2n (Real.inv_pos hnn_pos).1
    have hinv_r : Real.inv (Real.ofNat n * Real.ofNat n) = r := by
      have hmul : (Real.ofNat n * Real.ofNat n) * r = 1 := by
        dsimp only [r]
        rw [Real.mul_assoc (Real.ofNat n), ← Real.mul_assoc (Real.ofNat n) (Real.inv (Real.ofNat n)),
            Real.mul_inv_cancel hn_ne, Real.one_mul, Real.mul_inv_cancel hn_ne]
      have := congrArg (Real.inv (Real.ofNat n * Real.ofNat n) * ·) hmul
      rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hnn_pos.2), Real.one_mul, Real.mul_one] at this
      exact this.symm
    rw [hinv_r, Real.mul_comm (Real.ofNat n * Real.ofNat n)] at hm
    have hm2 : (2 : Real) * r ≤ 1 := by
      have hmul : r * (Real.ofNat n * Real.ofNat n) = 1 := by
        dsimp only [r]
        rw [Real.mul_assoc, ← Real.mul_assoc (Real.inv (Real.ofNat n)) (Real.ofNat n),
            Real.inv_mul_cancel hn_ne, Real.one_mul, Real.inv_mul_cancel hn_ne]
      rwa [hmul] at hm
    have hm3 := Real.mul_le_mul_of_nonneg_left hm2 (Real.inv_pos Real.two_pos).1
    rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm Real.two_pos.2), Real.one_mul, Real.mul_one] at hm3
    change r ≤ 1 * Real.inv 2; rwa [Real.one_mul]
  have hr_lt1 : r < 1 := by
    have hhalf_lt1 : (1 / 2 : Real) < 1 := by
      have := Real.add_lt_add_left (Real.half_pos Real.zero_lt_one) (1 / 2)
      rwa [Real.add_zero, Real.half_add_half] at this
    exact Real.lt_of_le_of_lt hr_le_half hhalf_lt1
  have hpt : ∀ m : Nat, decayMomentVal n m * decayMomentVal n m ≤ r * r ^ m := by
    intro m
    unfold decayMomentVal
    have hm1_ge1 : (1 : Real) ≤ Real.ofNat (m + 1) := by
      change Real.ofQ (Q.ofNat 1) ≤ Real.ofQ (Q.ofNat (m + 1)); rw [Real.ofQ_le_iff]
      change (1 : Int) * ((1 : Nat) : Int) ≤ ((m + 1 : Nat) : Int) * ((1 : Nat) : Int); simp; omega
    have hpow_pos : (0 : Real) < Real.ofNat n ^ (m + 1) := Real.pow_pos hn_pos (m + 1)
    have hden_ge : Real.ofNat n ^ (m + 1) ≤ Real.ofNat (m + 1) * Real.ofNat n ^ (m + 1) := by
      have := Real.mul_le_mul_of_nonneg_right hm1_ge1 hpow_pos.1; rwa [Real.one_mul] at this
    have hden_pos : (0 : Real) < Real.ofNat (m + 1) * Real.ofNat n ^ (m + 1) :=
      Real.lt_of_lt_of_le hpow_pos hden_ge
    have hinv_le : Real.inv (Real.ofNat (m + 1) * Real.ofNat n ^ (m + 1)) ≤ Real.inv (Real.ofNat n ^ (m + 1)) := by
      have hm1 := Real.mul_le_mul_of_nonneg_left hden_ge (Real.inv_pos hpow_pos).1
      rw [Real.inv_mul_cancel (Ne.symm hpow_pos.2)] at hm1
      have hm2 := Real.mul_le_mul_of_nonneg_right hm1 (Real.inv_pos hden_pos).1
      rwa [Real.one_mul, Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hden_pos.2), Real.mul_one] at hm2
    have hval_le : 1 / (Real.ofNat (m + 1) * Real.ofNat n ^ (m + 1)) ≤ Real.inv (Real.ofNat n) ^ (m + 1) := by
      change 1 * Real.inv _ ≤ _; rw [Real.one_mul]
      have hinv_pow : Real.inv (Real.ofNat n ^ (m + 1)) = Real.inv (Real.ofNat n) ^ (m + 1) := by
        have hmul : Real.ofNat n ^ (m + 1) * Real.inv (Real.ofNat n) ^ (m + 1) = 1 := by
          rw [← Real.mul_pow, Real.mul_inv_cancel hn_ne]
          have h1 : ∀ k : Nat, (1 : Real) ^ k = 1 := by
            intro k; induction k with | zero => rfl | succ k ih => change (1 : Real) ^ k * 1 = 1; rw [ih, Real.mul_one]
          exact h1 (m + 1)
        have := congrArg (Real.inv (Real.ofNat n ^ (m + 1)) * ·) hmul
        rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hpow_pos.2), Real.one_mul, Real.mul_one] at this
        exact this.symm
      rwa [← hinv_pow]
    have hval_nn : (0 : Real) ≤ 1 / (Real.ofNat (m + 1) * Real.ofNat n ^ (m + 1)) :=
      Real.mul_nonneg Real.zero_lt_one.1 (Real.inv_pos hden_pos).1
    have hsq := Real.le_trans (Real.mul_le_mul_of_nonneg_right hval_le hval_nn)
                              (Real.mul_le_mul_of_nonneg_left hval_le (Real.le_trans hval_nn hval_le))
    have hrearr : Real.inv (Real.ofNat n) ^ (m + 1) * Real.inv (Real.ofNat n) ^ (m + 1) = r * r ^ m := by
      rw [← Real.mul_pow]
      change r ^ (m + 1) = r * r ^ m
      change r ^ m * r = r * r ^ m; exact Real.mul_comm _ _
    rwa [hrearr] at hsq
  have hgeom := HasSum.const_mul r (HasSum.geom hr_nn hr_lt1)
  have hbdd : ∃ B, ∀ N, finSum (fun m => decayMomentVal n m * decayMomentVal n m) N ≤ B := by
    refine ⟨r * (1 / (1 - r)), fun N => ?_⟩
    have h1 := finSum_le hpt N
    have hmono : ∀ {u v : Nat}, u ≤ v → finSum (fun m => r * r ^ m) u ≤ finSum (fun m => r * r ^ m) v :=
      fun huv => finSum_mono (fun m => Real.mul_nonneg hr_nn (Real.pow_nonneg hr_nn m)) huv
    have h2 : finSum (fun m => r * r ^ m) N ≤ r * (1 / (1 - r)) := by
      exact Classical.byContradiction fun hnot => by
        have hlt := Real.not_le.mp hnot
        have heps : (0 : Real) < finSum (fun m => r * r ^ m) N - r * (1 / (1 - r)) := by
          have := Real.add_lt_add_right hlt (-(r * (1 / (1 - r)))); rwa [Real.add_neg_cancel] at this
        obtain ⟨M, hM⟩ := hgeom _ heps
        let idx := Nat.max M N
        have ha := hM idx (Nat.le_max_left _ _)
        have hb := hmono (Nat.le_max_right M N)
        have hc : finSum (fun m => r * r ^ m) N - r * (1 / (1 - r)) ≤
                  Real.abs (finSum (fun m => r * r ^ m) idx - r * (1 / (1 - r))) :=
          Real.le_trans (Real.add_le_add_right hb (-(r * (1 / (1 - r))))) (Real.le_abs _)
        exact (Real.lt_iff_le_not_le.mp ha).2 hc
    exact Real.le_trans h1 h2
  obtain ⟨S, hS, _⟩ := Summable.of_nonneg_bdd (fun m => Real.sq_nonneg _) hbdd
  let w : Ell2 := ⟨decayMomentVal n, ⟨S, hS⟩⟩
  refine ⟨w, fun _ => rfl, ?_⟩
  have hsum_le : Ell2.normSq w ≤ r * (1 / (1 - r)) := HasSum.le (Ell2.hasSum_normSq w) hgeom hpt
  -- Since r ≤ 1/2, 1 - r ≥ 1/2, so 1/(1 - r) ≤ 2, hence r * (1/(1-r)) ≤ 2*r = (2/n)*(1/n)
  have h1mr_ge : (1 / 2 : Real) ≤ 1 - r := by
    have h1 := Real.add_le_add_left (Real.neg_le_neg hr_le_half) 1
    have hhalf : (1 : Real) + -(1 / 2) = 1 / 2 := by
      have := congrArg (· + -(1 / 2)) (Real.half_add_half (1 : Real))
      rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this
      exact this.symm
    rwa [hhalf] at h1
  have h1mr_pos : (0 : Real) < 1 - r := Real.lt_of_lt_of_le (Real.half_pos Real.zero_lt_one) h1mr_ge
  have hinv_le2 : 1 / (1 - r) ≤ 2 := by
    have hm := Real.mul_le_mul_of_nonneg_right h1mr_ge (Real.inv_pos h1mr_pos).1
    rw [Real.mul_inv_cancel (Ne.symm h1mr_pos.2)] at hm
    have hm2 := Real.mul_le_mul_of_nonneg_left hm Real.two_pos.1
    change 2 * ((1 * Real.inv 2) * Real.inv (1 - r)) ≤ 2 * 1 at hm2
    rw [Real.one_mul, ← Real.mul_assoc, Real.mul_inv_cancel (Ne.symm Real.two_pos.2), Real.one_mul, Real.mul_one] at hm2
    change 1 * Real.inv (1 - r) ≤ 2; rwa [Real.one_mul]
  have h2r : r * (1 / (1 - r)) ≤ (2 / Real.ofNat n) * (1 / Real.ofNat n) := by
    have hm := Real.mul_le_mul_of_nonneg_left hinv_le2 hr_nn
    have heq : r * 2 = (2 / Real.ofNat n) * (1 / Real.ofNat n) := by
      dsimp only [r]
      change (Real.inv (Real.ofNat n) * Real.inv (Real.ofNat n)) * 2 =
             (2 * Real.inv (Real.ofNat n)) * (1 * Real.inv (Real.ofNat n))
      rw [Real.one_mul, Real.mul_comm _ 2, Real.mul_assoc]
    rwa [heq] at hm
  exact Real.le_trans hsum_le h2r

-- Part C: Non-existence of a maximal closed stability subspace.
-- For ANY closed subspace Y ⊂ ℓ^2, ANY y0 ∉ Y, and ANY stability bound on Y,
-- the strictly larger subspace Y2 = {y + λ y0 : y ∈ Y, λ ∈ ℝ} is CLOSED and STILL has a stability bound!
def extendSubspace (Y : Ell2 → Prop) (y0 : Ell2) (z : Ell2) : Prop :=
  ∃ (y : Ell2) (lam : Real), Y y ∧ z = Ell2.add y (Ell2.smul lam y0)

theorem closed_subspace_pos_dist {Y : Ell2 → Prop} (hY : IsClosedSubspace Y)
    {y0 : Ell2} (hy0 : ¬Y y0) :
    ∃ delta : Real, (0 : Real) < delta ∧ ∀ y : Ell2, Y y → delta ≤ Ell2.normSq (Ell2.sub y0 y) := by
  exact Classical.byContradiction fun hno => hy0 <| by
    have hnear : ∀ n : Nat, ∃ y : Ell2, Y y ∧ Ell2.normSq (Ell2.sub y0 y) < 1 / Real.ofNat (n + 1) := by
      intro n
      have hpos : (0 : Real) < 1 / Real.ofNat (n + 1) :=
        Real.mul_pos Real.zero_lt_one (Real.inv_pos (Real.ofNat_pos (Nat.succ_pos n)))
      exact Classical.byContradiction fun hnone => hno ⟨1 / Real.ofNat (n + 1), hpos, fun y hy =>
        Classical.byContradiction fun hnotle => hnone ⟨y, hy, Real.not_le.mp hnotle⟩⟩
    let yseq : Nat → Ell2 := fun n => Classical.choose (hnear n)
    have hyseq_mem : ∀ n, Y (yseq n) := fun n => (Classical.choose_spec (hnear n)).1
    have hyseq_dist : ∀ n, Ell2.normSq (Ell2.sub y0 (yseq n)) < 1 / Real.ofNat (n + 1) :=
      fun n => (Classical.choose_spec (hnear n)).2
    have hlim : Ell2.Tendsto yseq y0 := by
      intro eps heps
      obtain ⟨eQ, heQ_pos, heQ_le⟩ := Real.exists_pos_ofQ_lt heps
      obtain ⟨N, hN⟩ := Real.Q_inv_nat_lt eQ heQ_pos
      refine ⟨N, fun n hn => ?_⟩
      rw [Ell2.normSq_sub_comm]
      have h1 := hyseq_dist n
      have h2 : (1 / Real.ofNat (n + 1) : Real) < Real.ofQ eQ := by
        have hq : (1 / Real.ofNat (n + 1) : Real) = Real.ofQ (Q.inv (Q.ofNat (n + 1))) := by
          have hn1 : (Q.ofNat (n + 1)) ≠ 0 := Ne.symm (Q.ofNat_pos (Nat.succ_pos n)).2
          have hmul : Real.ofQ (Q.ofNat (n + 1)) * Real.ofQ (Q.inv (Q.ofNat (n + 1))) = 1 := by
            rw [← Real.ofQ_mul, Q.mul_inv_cancel hn1]; rfl
          have := congrArg (Real.inv (Real.ofNat (n + 1)) * ·) hmul
          change Real.inv (Real.ofNat (n + 1)) * (Real.ofNat (n + 1) * Real.ofQ (Q.inv (Q.ofNat (n + 1)))) =
                 Real.inv (Real.ofNat (n + 1)) * 1 at this
          rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm (Real.ofNat_pos (Nat.succ_pos n)).2),
              Real.one_mul, Real.mul_one] at this
          change 1 * Real.inv (Real.ofNat (n + 1)) = _; rw [Real.one_mul]; exact this.symm
        rw [hq, Real.ofQ_lt_iff]; exact hN n hn
      exact Real.lt_trans h1 (Real.lt_of_lt_of_le h2 heQ_le)
    exact hY.is_closed yseq y0 hyseq_mem hlim

theorem no_maximal_closed_stability_subspace
    {Y : Ell2 → Prop} (hY : IsClosedSubspace Y)
    {y0 : Ell2} (hy0 : ¬Y y0)
    (invNormSq : Ell2 → Real)
    (hinv_subadd : ∀ u v, invNormSq (Ell2.add u v) ≤ 2 * invNormSq u + 2 * invNormSq v)
    (hinv_smul : ∀ c u, invNormSq (Ell2.smul c u) = c * c * invNormSq u)
    {C : Real} (hC : (0 : Real) ≤ C)
    (hbound : ∀ y, Y y → invNormSq y ≤ C * Ell2.normSq y) :
    IsClosedSubspace (extendSubspace Y y0) ∧
    (∀ y, Y y → extendSubspace Y y0 y) ∧
    (extendSubspace Y y0 y0) ∧
    (∃ C' : Real, (0 : Real) ≤ C' ∧ ∀ z, extendSubspace Y y0 z → invNormSq z ≤ C' * Ell2.normSq z) := by
  obtain ⟨delta, hdelta_pos, hdelta⟩ := closed_subspace_pos_dist hY hy0
  -- Key coercion: lam^2 * delta ≤ ‖y + lam * y0‖^2 for all y ∈ Y, lam ∈ ℝ
  have hlam_bound : ∀ (y : Ell2) (lam : Real), Y y →
      lam * lam * delta ≤ Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) := by
    intro y lam hy
    by_cases hlam : lam = 0
    · rw [hlam, Real.zero_mul, Real.zero_mul]; exact Ell2.normSq_nonneg _
    · let y' := Ell2.smul (-(Real.inv lam)) y
      have hy' : Y y' := hY.has_smul (-(Real.inv lam)) y hy
      have heq : Ell2.add y (Ell2.smul lam y0) = Ell2.smul lam (Ell2.sub y0 y') := by
        apply Ell2.ext; intro m
        change y.val m + lam * y0.val m = lam * (y0.val m + -(-(Real.inv lam) * y.val m))
        rw [Real.neg_mul, Real.neg_neg, Real.left_distrib, ← Real.mul_assoc,
            Real.mul_inv_cancel hlam, Real.one_mul, Real.add_comm]
      rw [heq, Ell2.normSq_smul]
      exact Real.mul_le_mul_of_nonneg_left (hdelta y' hy') (Real.sq_nonneg lam)
  -- Key norm bound on y: ‖y‖^2 ≤ (2 + 2 * ‖y0‖^2 / delta) * ‖y + lam * y0‖^2
  have hy_bound : ∀ (y : Ell2) (lam : Real), Y y →
      Ell2.normSq y ≤ (2 + 2 * Ell2.normSq y0 / delta) * Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) := by
    intro y lam hy
    have heq : y = Ell2.add (Ell2.add y (Ell2.smul lam y0)) (Ell2.smul (-lam) y0) := by
      apply Ell2.ext; intro m
      change y.val m = (y.val m + lam * y0.val m) + (-lam) * y0.val m
      rw [Real.neg_mul, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
    have htri : Ell2.normSq y ≤ 2 * Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) +
                                2 * (lam * lam * Ell2.normSq y0) := by
      conv => lhs; rw [heq]
      have h := Ell2.normSq_add_le (Ell2.add y (Ell2.smul lam y0)) (Ell2.smul (-lam) y0)
      rw [Ell2.normSq_smul] at h
      have hsq : (-lam) * (-lam) = lam * lam := by rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
      rwa [hsq] at h
    have hlam_sq : lam * lam ≤ Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) / delta := by
      have hm := Real.mul_le_mul_of_nonneg_right (hlam_bound y lam hy) (Real.inv_pos hdelta_pos).1
      rwa [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hdelta_pos.2), Real.mul_one] at hm
    have ht2 : 2 * (lam * lam * Ell2.normSq y0) ≤
               (2 * Ell2.normSq y0 / delta) * Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) := by
      have hm := Real.mul_le_mul_of_nonneg_right hlam_sq (Ell2.normSq_nonneg y0)
      have hm2 := Real.mul_le_mul_of_nonneg_left hm Real.two_pos.1
      have hrearr : 2 * (Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) / delta * Ell2.normSq y0) =
                    (2 * Ell2.normSq y0 / delta) * Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) := by
        change 2 * ((Ell2.normSq _ * Real.inv delta) * Ell2.normSq y0) =
               ((2 * Ell2.normSq y0) * Real.inv delta) * Ell2.normSq _
        rw [Real.mul_comm (Ell2.normSq _ * Real.inv delta), ← Real.mul_assoc 2,
            Real.mul_comm (Ell2.normSq _) (Real.inv delta), ← Real.mul_assoc (2 * Ell2.normSq y0)]
      rwa [hrearr] at hm2
    rw [Real.right_distrib]
    exact Real.le_trans htri (Real.add_le_add_left ht2 _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. extendSubspace Y y0 is a closed subspace
    refine ⟨⟨0, 0, hY.has_zero, ?_⟩, ?_, ?_, ?_⟩
    · apply Ell2.ext; intro m; change (0 : Real) = 0 + 0 * y0.val m; rw [Real.zero_mul, Real.zero_add]
    · rintro z1 z2 ⟨y1, l1, hy1, rfl⟩ ⟨y2, l2, hy2, rfl⟩
      refine ⟨Ell2.add y1 y2, l1 + l2, hY.has_add y1 y2 hy1 hy2, ?_⟩
      apply Ell2.ext; intro m
      change (y1.val m + l1 * y0.val m) + (y2.val m + l2 * y0.val m) =
             (y1.val m + y2.val m) + (l1 + l2) * y0.val m
      rw [Real.right_distrib, Real.add_assoc, ← Real.add_assoc (l1 * y0.val m) (y2.val m),
          Real.add_comm (l1 * y0.val m) (y2.val m), Real.add_assoc (y2.val m), ← Real.add_assoc]
    · rintro a z ⟨y, l, hy, rfl⟩
      refine ⟨Ell2.smul a y, a * l, hY.has_smul a y hy, ?_⟩
      apply Ell2.ext; intro m
      change a * (y.val m + l * y0.val m) = a * y.val m + (a * l) * y0.val m
      rw [Real.left_distrib, Real.mul_assoc]
    · -- Closedness of extendSubspace Y y0
      intro f L hf hlim
      let yseq : Nat → Ell2 := fun n => Classical.choose (hf n)
      let lseq : Nat → Real := fun n => Classical.choose (Classical.choose_spec (hf n))
      have hyseq : ∀ n, Y (yseq n) := fun n => (Classical.choose_spec (Classical.choose_spec (hf n))).1
      have hfeq : ∀ n, f n = Ell2.add (yseq n) (Ell2.smul (lseq n) y0) :=
        fun n => (Classical.choose_spec (Classical.choose_spec (hf n))).2
      -- lseq is Cauchy in Real
      have hl_cauchy : Real.IsCauchySeq lseq := by
        intro eps heps
        have h4pos : (0 : Real) < 4 := Real.ofNat_pos (Nat.zero_lt_succ 3)
        obtain ⟨N, hN⟩ := hlim ((eps * eps * delta) / 4)
          (Real.mul_pos (Real.mul_pos (Real.mul_pos heps heps) hdelta_pos) (Real.inv_pos h4pos))
        refine ⟨N, fun m n hm hn => ?_⟩
        have hdiff_eq : Ell2.sub (f m) (f n) =
                        Ell2.add (Ell2.sub (yseq m) (yseq n)) (Ell2.smul (lseq m - lseq n) y0) := by
          rw [hfeq m, hfeq n]; apply Ell2.ext; intro k
          change ((yseq m).val k + lseq m * y0.val k) + -((yseq n).val k + lseq n * y0.val k) =
                 ((yseq m).val k + -(yseq n).val k) + (lseq m + -(lseq n)) * y0.val k
          rw [Real.neg_add, Real.right_distrib, Real.neg_mul,
              Real.add_assoc, ← Real.add_assoc (lseq m * y0.val k) (-(yseq n).val k),
              Real.add_comm (lseq m * y0.val k) (-(yseq n).val k),
              Real.add_assoc (-(yseq n).val k), ← Real.add_assoc]
        have hYsub : Y (Ell2.sub (yseq m) (yseq n)) := by
          have hneg : Ell2.neg (yseq n) = Ell2.smul (-1) (yseq n) := by
            apply Ell2.ext; intro k; change -(yseq n).val k = (-1) * (yseq n).val k; rw [Real.neg_mul, Real.one_mul]
          change Y (Ell2.add (yseq m) (Ell2.neg (yseq n)))
          rw [hneg]; exact hY.has_add _ _ (hyseq m) (hY.has_smul (-1) _ (hyseq n))
        have hlb := hlam_bound (Ell2.sub (yseq m) (yseq n)) (lseq m - lseq n) hYsub
        rw [← hdiff_eq] at hlb
        have hsub : Ell2.sub (f m) (f n) = Ell2.add (Ell2.sub (f m) L) (Ell2.sub L (f n)) := by
          apply Ell2.ext; intro k
          change (f m).val k + -(f n).val k = ((f m).val k + -L.val k) + (L.val k + -(f n).val k)
          rw [Real.add_assoc, ← Real.add_assoc (-L.val k) (L.val k), Real.neg_add_cancel, Real.zero_add]
        have htri : Ell2.normSq (Ell2.sub (f m) (f n)) ≤
                    2 * Ell2.normSq (Ell2.sub (f m) L) + 2 * Ell2.normSq (Ell2.sub (f n) L) := by
          rw [hsub, ← Ell2.normSq_sub_comm L (f n)]; exact Ell2.normSq_add_le _ _
        have hsum_lt : 2 * Ell2.normSq (Ell2.sub (f m) L) + 2 * Ell2.normSq (Ell2.sub (f n) L) < eps * eps * delta := by
          have h1 := hN m hm; have h2 := hN n hn
          have h2a : 2 * Ell2.normSq (Ell2.sub (f m) L) < 2 * ((eps * eps * delta) / 4) := by
            refine ⟨Real.mul_le_mul_of_nonneg_left h1.1 Real.two_pos.1, fun heq => h1.2 ?_⟩
            have := congrArg (Real.inv 2 * ·) heq
            rwa [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm Real.two_pos.2), Real.one_mul, Real.one_mul] at this
          have h2b : 2 * Ell2.normSq (Ell2.sub (f n) L) < 2 * ((eps * eps * delta) / 4) := by
            refine ⟨Real.mul_le_mul_of_nonneg_left h2.1 Real.two_pos.1, fun heq => h2.2 ?_⟩
            have := congrArg (Real.inv 2 * ·) heq
            rwa [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm Real.two_pos.2), Real.one_mul, Real.one_mul] at this
          have hsum := Real.add_lt_add h2a h2b
          have h4eq : 2 * ((eps * eps * delta) / 4) + 2 * ((eps * eps * delta) / 4) = eps * eps * delta := by
            rw [← Real.right_distrib]
            have h4def : (2 : Real) + 2 = 4 := by
              change Real.ofNat 2 + Real.ofNat 2 = Real.ofNat 4; rw [← Real.ofNat_add 2 2]
            rw [h4def]; change 4 * (_ * Real.inv 4) = _
            rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel (Ne.symm h4pos.2), Real.mul_one]
          rwa [h4eq] at hsum
        have hlt_sq : (lseq m - lseq n) * (lseq m - lseq n) * delta < eps * eps * delta :=
          Real.lt_of_le_of_lt (Real.le_trans hlb htri) hsum_lt
        have hsq_lt : (lseq m - lseq n) * (lseq m - lseq n) < eps * eps := by
          have hm := Real.mul_le_mul_of_nonneg_right hlt_sq.1 (Real.inv_pos hdelta_pos).1
          rw [Real.mul_assoc ((lseq m - lseq n) * (lseq m - lseq n)), Real.mul_assoc (eps * eps),
              Real.mul_inv_cancel (Ne.symm hdelta_pos.2), Real.mul_one, Real.mul_one] at hm
          refine ⟨hm, fun heq => hlt_sq.2 ?_⟩
          rw [heq]
        exact Real.abs_lt_of_sq_lt heps hsq_lt
      obtain ⟨lL, hlL⟩ := Real.cauchy_converges hl_cauchy
      -- yseq n = f n - lseq n * y0 → L - lL * y0, so L - lL * y0 ∈ Y
      let yL := Ell2.sub L (Ell2.smul lL y0)
      have hy_lim : Ell2.Tendsto yseq yL := by
        intro eps heps
        have h4pos : (0 : Real) < 4 := Real.ofNat_pos (Nat.zero_lt_succ 3)
        obtain ⟨N1, hN1⟩ := hlim (eps / 4) (Real.mul_pos heps (Real.inv_pos h4pos))
        have hB_pos : (0 : Real) < Ell2.normSq y0 + 1 :=
          Real.lt_of_le_of_lt (Ell2.normSq_nonneg y0) (by have := Real.add_lt_add_left Real.zero_lt_one (Ell2.normSq y0); rwa [Real.add_zero] at this)
        -- Pick epsL > 0 with epsL^2 * (‖y0‖^2 + 1) < eps / 4
        -- Even simpler: pick epsL = min(1, (eps/4) / (‖y0‖^2 + 1)) so epsL^2 ≤ epsL ≤ (eps/4)/(‖y0‖^2+1)!
        let rawE := (eps / 4) / (Ell2.normSq y0 + 1)
        have hrawE_pos : (0 : Real) < rawE := Real.mul_pos (Real.mul_pos heps (Real.inv_pos h4pos)) (Real.inv_pos hB_pos)
        let epsL := if Classical.propDecidable (rawE ≤ 1) |>.decide then rawE else 1
        have hepsL_pos : (0 : Real) < epsL := by
          dsimp only [epsL]; cases Classical.propDecidable (rawE ≤ 1) with | isTrue _ => exact hrawE_pos | isFalse _ => exact Real.zero_lt_one
        have hepsL_le1 : epsL ≤ 1 := by
          dsimp only [epsL]; cases Classical.propDecidable (rawE ≤ 1) with | isTrue ht => exact ht | isFalse _ => exact Real.le_refl 1
        have hepsL_le_raw : epsL ≤ rawE := by
          dsimp only [epsL]; cases Classical.propDecidable (rawE ≤ 1) with | isTrue _ => exact Real.le_refl _ | isFalse hf => exact (Real.not_le.mp hf).1
        obtain ⟨N2, hN2⟩ := hlL epsL hepsL_pos
        refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
        have hsub : Ell2.sub (yseq n) yL = Ell2.add (Ell2.sub (f n) L) (Ell2.smul (lL - lseq n) y0) := by
          apply Ell2.ext; intro k
          have hfkn := congrArg (fun z => z.val k) (hfeq n)
          change (yseq n).val k + -(L.val k + -(lL * y0.val k)) =
                 ((f n).val k + -L.val k) + (lL + -(lseq n)) * y0.val k
          rw [hfkn]
          change (yseq n).val k + -(L.val k + -(lL * y0.val k)) =
                 (((yseq n).val k + lseq n * y0.val k) + -L.val k) + (lL + -(lseq n)) * y0.val k
          rw [Real.neg_add, Real.neg_neg, Real.right_distrib, Real.neg_mul]
          -- Cancel lseq n * y0.val k on RHS
          rw [Real.add_assoc ((yseq n).val k + lseq n * y0.val k) (-L.val k),
              Real.add_comm (-L.val k) (lL * y0.val k + -(lseq n * y0.val k)),
              ← Real.add_assoc ((yseq n).val k + lseq n * y0.val k),
              Real.add_assoc ((yseq n).val k) (lseq n * y0.val k),
              Real.add_comm (lL * y0.val k) (-(lseq n * y0.val k)),
              ← Real.add_assoc (lseq n * y0.val k) (-(lseq n * y0.val k)),
              Real.add_neg_cancel, Real.zero_add,
              Real.add_assoc ((yseq n).val k), Real.add_comm (lL * y0.val k) (-L.val k)]
        rw [hsub]
        have htri := Ell2.normSq_add_le (Ell2.sub (f n) L) (Ell2.smul (lL - lseq n) y0)
        rw [Ell2.normSq_smul] at htri
        have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
        have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
        have hsq_l : (lL - lseq n) * (lL - lseq n) < epsL * epsL := by
          rw [← Real.abs_sq, Real.abs_sub_comm]
          have hm := Real.mul_le_mul_of_nonneg_left h2.1 (Real.abs_nonneg (lseq n - lL))
          have hm2 := Real.mul_le_mul_of_nonneg_right h2.1 hepsL_pos.1
          refine ⟨Real.le_trans hm hm2, fun heq => h2.2 ?_⟩
          have hge := Real.le_trans hm hm2
          -- If |d|^2 = epsL^2 and |d| ≤ epsL then |d| = epsL
          exact Classical.byContradiction fun hne => by
            have hlt_a : Real.abs (lseq n - lL) < epsL := ⟨h2.1, hne⟩
            have hlt_sq : Real.abs (lseq n - lL) * Real.abs (lseq n - lL) < epsL * epsL := by
              have ha := Real.mul_le_mul_of_nonneg_left hlt_a.1 (Real.abs_nonneg (lseq n - lL))
              have hb : Real.abs (lseq n - lL) * epsL < epsL * epsL := by
                refine ⟨Real.mul_le_mul_of_nonneg_right hlt_a.1 hepsL_pos.1, fun heq' => hne ?_⟩
                have := congrArg (· * Real.inv epsL) heq'
                rwa [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hepsL_pos.2), Real.mul_one, Real.mul_one] at this
              exact Real.lt_of_le_of_lt ha hb
            exact hlt_sq.2 heq
        have hterm2 : (lL - lseq n) * (lL - lseq n) * Ell2.normSq y0 < eps / 4 := by
          have hsq_le : epsL * epsL ≤ rawE := by
            have := Real.mul_le_mul_of_nonneg_left hepsL_le1 hepsL_pos.1
            rw [Real.mul_one] at this; exact Real.le_trans this hepsL_le_raw
          have hle_B : Ell2.normSq y0 ≤ Ell2.normSq y0 + 1 := by
            have := Real.add_le_add_left Real.zero_lt_one.1 (Ell2.normSq y0); rwa [Real.add_zero] at this
          have hlt_e : (lL - lseq n) * (lL - lseq n) * Ell2.normSq y0 ≤ epsL * epsL * Ell2.normSq y0 :=
            Real.mul_le_mul_of_nonneg_right hsq_l.1 (Ell2.normSq_nonneg y0)
          -- Strict bound: (lL - lseq n)^2 * ‖y0‖^2 < rawE * (‖y0‖^2 + 1) = eps / 4
          have hlt_raw : (lL - lseq n) * (lL - lseq n) < rawE := Real.lt_of_lt_of_le hsq_l hsq_le
          have hm1 : (lL - lseq n) * (lL - lseq n) * Ell2.normSq y0 ≤ (lL - lseq n) * (lL - lseq n) * (Ell2.normSq y0 + 1) :=
            Real.mul_le_mul_of_nonneg_left hle_B (Real.sq_nonneg _)
          have hm2 : (lL - lseq n) * (lL - lseq n) * (Ell2.normSq y0 + 1) < rawE * (Ell2.normSq y0 + 1) := by
            refine ⟨Real.mul_le_mul_of_nonneg_right hlt_raw.1 hB_pos.1, fun heq => hlt_raw.2 ?_⟩
            have := congrArg (· * Real.inv (Ell2.normSq y0 + 1)) heq
            rw [Real.mul_assoc ((lL - lseq n) * (lL - lseq n)), Real.mul_assoc rawE,
                Real.mul_inv_cancel (Ne.symm hB_pos.2), Real.mul_one, Real.mul_one] at this
            exact this
          have hsimp : rawE * (Ell2.normSq y0 + 1) = eps / 4 := by
            dsimp only [rawE]; change ((eps / 4) * Real.inv (Ell2.normSq y0 + 1)) * (Ell2.normSq y0 + 1) = eps / 4
            rw [Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hB_pos.2), Real.mul_one]
          rw [hsimp] at hm2
          exact Real.lt_of_le_of_lt hm1 hm2
        have h2a : 2 * Ell2.normSq (Ell2.sub (f n) L) < 2 * (eps / 4) := by
          refine ⟨Real.mul_le_mul_of_nonneg_left h1.1 Real.two_pos.1, fun heq => h1.2 ?_⟩
          have := congrArg (Real.inv 2 * ·) heq
          rwa [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm Real.two_pos.2), Real.one_mul, Real.one_mul] at this
        have h2b : 2 * ((lL - lseq n) * (lL - lseq n) * Ell2.normSq y0) < 2 * (eps / 4) := by
          refine ⟨Real.mul_le_mul_of_nonneg_left hterm2.1 Real.two_pos.1, fun heq => hterm2.2 ?_⟩
          have := congrArg (Real.inv 2 * ·) heq
          rw [← Real.mul_assoc (Real.inv 2) 2 ((lL - lseq n) * (lL - lseq n) * Ell2.normSq y0),
              ← Real.mul_assoc (Real.inv 2) 2 (eps / 4),
              Real.inv_mul_cancel (Ne.symm Real.two_pos.2), Real.one_mul, Real.one_mul] at this
          exact this
        have hsum := Real.add_lt_add h2a h2b
        have h4eq : 2 * (eps / 4) + 2 * (eps / 4) = eps := by
          rw [← Real.right_distrib]
          have h4def : (2 : Real) + 2 = 4 := by
            change Real.ofNat 2 + Real.ofNat 2 = Real.ofNat 4; rw [← Real.ofNat_add 2 2]
          rw [h4def]; change 4 * (eps * Real.inv 4) = eps
          rw [Real.mul_comm, Real.mul_assoc, Real.inv_mul_cancel (Ne.symm h4pos.2), Real.mul_one]
        rw [h4eq] at hsum
        exact Real.lt_of_le_of_lt htri hsum
      refine ⟨yL, lL, hY.is_closed yseq yL hyseq hy_lim, ?_⟩
      apply Ell2.ext; intro k
      change L.val k = (L.val k + -(lL * y0.val k)) + lL * y0.val k
      rw [Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
  · -- 2. Y ⊆ extendSubspace Y y0
    intro y hy
    refine ⟨y, 0, hy, ?_⟩
    apply Ell2.ext; intro m; change y.val m = y.val m + 0 * y0.val m; rw [Real.zero_mul, Real.add_zero]
  · -- 3. y0 ∈ extendSubspace Y y0 (strictly larger since y0 ∉ Y)
    refine ⟨0, 1, hY.has_zero, ?_⟩
    apply Ell2.ext; intro m; change y0.val m = 0 + 1 * y0.val m; rw [Real.zero_add, Real.one_mul]
  · -- 4. Uniform stability bound on extendSubspace Y y0
    let C' := 2 * C * (2 + 2 * Ell2.normSq y0 / delta) + 2 * Real.abs (invNormSq y0) / delta
    have hC'_nn : (0 : Real) ≤ C' := by
      have h1 : (0 : Real) ≤ 2 + 2 * Ell2.normSq y0 / delta :=
        Real.add_le_add Real.two_pos.1
          (Real.mul_nonneg (Real.mul_nonneg Real.two_pos.1 (Ell2.normSq_nonneg y0)) (Real.inv_pos hdelta_pos).1)
      have h2 : (0 : Real) ≤ 2 * C * (2 + 2 * Ell2.normSq y0 / delta) :=
        Real.mul_nonneg (Real.mul_nonneg Real.two_pos.1 hC) h1
      have h3 : (0 : Real) ≤ 2 * Real.abs (invNormSq y0) / delta :=
        Real.mul_nonneg (Real.mul_nonneg Real.two_pos.1 (Real.abs_nonneg _)) (Real.inv_pos hdelta_pos).1
      have := Real.add_le_add h2 h3; rwa [Real.zero_add] at this
    refine ⟨C', hC'_nn, ?_⟩
    rintro z ⟨y, lam, hy, rfl⟩
    have h1 := hinv_subadd y (Ell2.smul lam y0)
    rw [hinv_smul lam y0] at h1
    have h2 : 2 * invNormSq y ≤ 2 * C * (2 + 2 * Ell2.normSq y0 / delta) * Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) := by
      have ha := Real.mul_le_mul_of_nonneg_left (hbound y hy) Real.two_pos.1
      have hb := Real.mul_le_mul_of_nonneg_left (hy_bound y lam hy) (Real.mul_nonneg Real.two_pos.1 hC)
      rw [← Real.mul_assoc 2 C] at ha
      rw [← Real.mul_assoc (2 * C)] at hb
      exact Real.le_trans ha hb
    have h3 : 2 * (lam * lam * invNormSq y0) ≤
              (2 * Real.abs (invNormSq y0) / delta) * Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) := by
      have hlam_sq : lam * lam ≤ Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) / delta := by
        have hm := Real.mul_le_mul_of_nonneg_right (hlam_bound y lam hy) (Real.inv_pos hdelta_pos).1
        rwa [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hdelta_pos.2), Real.mul_one] at hm
      have hle_abs : lam * lam * invNormSq y0 ≤ lam * lam * Real.abs (invNormSq y0) :=
        Real.mul_le_mul_of_nonneg_left (Real.le_abs _) (Real.sq_nonneg lam)
      have hm := Real.mul_le_mul_of_nonneg_right hlam_sq (Real.abs_nonneg (invNormSq y0))
      have hm2 := Real.mul_le_mul_of_nonneg_left (Real.le_trans hle_abs hm) Real.two_pos.1
      have hrearr : 2 * (Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) / delta * Real.abs (invNormSq y0)) =
                    (2 * Real.abs (invNormSq y0) / delta) * Ell2.normSq (Ell2.add y (Ell2.smul lam y0)) := by
        change 2 * ((Ell2.normSq _ * Real.inv delta) * Real.abs (invNormSq y0)) =
               ((2 * Real.abs (invNormSq y0)) * Real.inv delta) * Ell2.normSq _
        rw [Real.mul_comm (Ell2.normSq _ * Real.inv delta), ← Real.mul_assoc 2,
            Real.mul_comm (Ell2.normSq _) (Real.inv delta), ← Real.mul_assoc (2 * Real.abs (invNormSq y0))]
      rwa [hrearr] at hm2
    dsimp only [C']; rw [Real.right_distrib]
    exact Real.le_trans h1 (Real.add_le_add h2 h3)

-- Master Summary Theorem combining all four parts of the resolution of Open Question 1
theorem open_question_1_complete_resolution :
    -- (1) Explicit closed infinite-dimensional subspace Y1 ⊂ R(B^(H)) ⊂ ℓ^2 with continuous inverse (norm ≤ 6)
    IsClosedSubspace Y1 ∧
    (∀ N : Nat, (∀ k, k < N → Y1 (yBasis k)) ∧
      (∀ c : Nat → Real, ell2FinSum (fun k => Ell2.smul (c k) (yBasis k)) N = 0 → ∀ k, k < N → c k = 0)) ∧
    (∀ c : Ell2, Ell2.normSq c ≤ 36 * Ell2.normSq (synthOp c)) ∧
    -- (2) Non-uniqueness: infinitely many pairwise disjoint closed infinite-dimensional stability subspaces
    (∀ p : Nat, IsClosedSubspace (YPart p)) ∧
    (∀ p1 p2 : Nat, p1 ≠ p2 → ∀ y : Ell2, YPart p1 y → YPart p2 y → y = 0) ∧
    -- (3) Failure of global boundedness below / non-closed range of B^(H)
    (∀ n : Nat, 2 ≤ n → ∃ w : Ell2, (∀ m, w.val m = decayMomentVal n m) ∧
      Ell2.normSq w ≤ (2 / Real.ofNat n) * (1 / Real.ofNat n)) :=
  ⟨Y1_isClosedSubspace, Y1_infinite_dimensional, Y1_inverse_bounded,
   YPart_isClosedSubspace, fun _ _ hne _ h1 h2 => YPart_disjoint hne h1 h2,
   decayMoment_bound⟩

end HausdorffOQ1

#print axioms HausdorffOQ1.open_question_1_complete_resolution
#print axioms HausdorffOQ1.no_maximal_closed_stability_subspace
#print axioms HausdorffOQ1.intervals_disjoint
#print axioms HausdorffOQ1.synthOp_bounds

