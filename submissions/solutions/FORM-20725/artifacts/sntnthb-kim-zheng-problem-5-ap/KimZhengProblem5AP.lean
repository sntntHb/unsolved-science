/-!
# Resolution of Problem 5 from Kim and Zheng (Mathematics 2020, 8(7), 1117)

We give a complete, self-contained, `Init`-only Lean 4 formalization of the affirmative
resolution of Problem 5 (Section 3, p. 13) of:
  J. M. Kim and B. Zheng, "History, Developments and Open Problems on Approximation
  Properties", Mathematics 2020, 8(7), 1117.

Statement (Problem 5):
  Let 1 < p < ∞ and let X be a Banach space. If X* has the (∑ c₀)_p-AP,
  then X has the p-AP.
-/

namespace KimZhengProblem5

attribute [local instance] Classical.propDecidable

/-! ## Section 1: Rational Numbers Q -/

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRep.equiv (a b : QRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRep.equiv_refl (a : QRep) : QRep.equiv a a := rfl
theorem QRep.equiv_symm {a b : QRep} (h : QRep.equiv a b) : QRep.equiv b a := h.symm

theorem QRep.equiv_trans {a b c : QRep} (hab : QRep.equiv a b) (hbc : QRep.equiv b c) :
    QRep.equiv a c := by
  unfold QRep.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb h1

def QSetoid : Setoid QRep where
  r := QRep.equiv
  iseqv := ⟨QRep.equiv_refl, QRep.equiv_symm, QRep.equiv_trans⟩

def Q : Type := Quotient QSetoid

def Q.mk (num : Int) (den : Nat) (h : 0 < den) : Q :=
  Quotient.mk QSetoid ⟨num, den, h⟩

def Q.ofInt (z : Int) : Q := Q.mk z 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)
def Q.invNat (n : Nat) (h : 0 < n) : Q := Q.mk 1 n h

instance : Zero Q := ⟨Q.ofInt 0⟩
instance : One Q := ⟨Q.ofInt 1⟩
instance : OfNat Q n := ⟨Q.ofNat n⟩

def QRep.add (a b : QRep) : QRep :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRep.neg (a : QRep) : QRep :=
  ⟨-a.num, a.den, a.den_pos⟩

def QRep.mul (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRep.inv (a : QRep) : QRep :=
  if _h : a.num = 0 then ⟨0, 1, by omega⟩
  else if a.num > 0 then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨-(a.den : Int), a.num.natAbs, by omega⟩

def QRep.abs (a : QRep) : QRep :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def QRep.le (a b : QRep) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def QRep.lt (a b : QRep) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem int_le_of_mul_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y :=
  Classical.byContradiction fun hlt => by
    have h1 : y < x := by omega
    have h2 : y * d < x * d := Int.mul_lt_mul_of_pos_right h1 hd
    omega

private theorem int_lt_of_mul_pos {x y d : Int} (hd : 0 < d) (h : x * d < y * d) : x < y :=
  Classical.byContradiction fun hle => by
    have h1 : y ≤ x := by omega
    have h2 : y * d ≤ x * d := Int.mul_le_mul_of_nonneg_right h1 (by omega)
    omega

theorem QRep.add_equiv {a₁ a₂ b₁ b₂ : QRep} (ha : QRep.equiv a₁ a₂) (hb : QRep.equiv b₁ b₂) :
    QRep.equiv (QRep.add a₁ b₁) (QRep.add a₂ b₂) := by
  unfold QRep.equiv QRep.add at *
  simp only [Int.natCast_mul]
  grind

theorem QRep.neg_equiv {a₁ a₂ : QRep} (ha : QRep.equiv a₁ a₂) :
    QRep.equiv (QRep.neg a₁) (QRep.neg a₂) := by
  unfold QRep.equiv QRep.neg at *; grind

theorem QRep.mul_equiv {a₁ a₂ b₁ b₂ : QRep} (ha : QRep.equiv a₁ a₂) (hb : QRep.equiv b₁ b₂) :
    QRep.equiv (QRep.mul a₁ b₁) (QRep.mul a₂ b₂) := by
  unfold QRep.equiv QRep.mul at *
  simp only [Int.natCast_mul]
  grind

theorem QRep.inv_equiv {a₁ a₂ : QRep} (ha : QRep.equiv a₁ a₂) :
    QRep.equiv (QRep.inv a₁) (QRep.inv a₂) := by
  unfold QRep.equiv QRep.inv at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  split
  · next h1 =>
    have h2 : a₂.num = 0 := by
      have hm : a₂.num * (a₁.den : Int) = 0 * (a₁.den : Int) := by rw [← ha, h1]; simp
      exact Int.eq_of_mul_eq_mul_right (by omega) hm
    simp [h2]
  · next h1 =>
    have h2 : a₂.num ≠ 0 := by
      intro h2
      have hm : a₁.num * (a₂.den : Int) = 0 * (a₂.den : Int) := by rw [ha, h2]; simp
      exact h1 (Int.eq_of_mul_eq_mul_right (by omega) hm)
    simp only [h2, ↓reduceDIte]
    split
    · next hp1 =>
      have hp2 : a₂.num > 0 := by
        have hm : (0 : Int) * (a₁.den : Int) < a₂.num * (a₁.den : Int) := by
          rw [Int.zero_mul, ← ha]; exact Int.mul_pos hp1 hd2
        exact int_lt_of_mul_pos hd1 hm
      simp only [hp2, ↓reduceIte]
      have hn1 : (a₁.num.natAbs : Int) = a₁.num := by omega
      have hn2 : (a₂.num.natAbs : Int) = a₂.num := by omega
      rw [hn1, hn2]; grind
    · next hn1p =>
      have hn2p : ¬ (a₂.num > 0) := by
        intro hp2
        have hm : (0 : Int) * (a₂.den : Int) < a₁.num * (a₂.den : Int) := by
          rw [Int.zero_mul, ha]; exact Int.mul_pos hp2 hd1
        have := int_lt_of_mul_pos hd2 hm
        omega
      simp only [hn2p, ↓reduceIte]
      have hn1 : (a₁.num.natAbs : Int) = -a₁.num := by omega
      have hn2 : (a₂.num.natAbs : Int) = -a₂.num := by omega
      rw [hn1, hn2]; grind

theorem QRep.abs_equiv {a₁ a₂ : QRep} (ha : QRep.equiv a₁ a₂) :
    QRep.equiv (QRep.abs a₁) (QRep.abs a₂) := by
  unfold QRep.equiv QRep.abs at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  by_cases h1 : 0 ≤ a₁.num
  · have h2 : 0 ≤ a₂.num := int_le_of_mul_pos hd1 (by
      rw [Int.zero_mul, ← ha]; exact Int.mul_nonneg h1 (by omega : (0 : Int) ≤ a₂.den))
    have e1 : (a₁.num.natAbs : Int) = a₁.num := by omega
    have e2 : (a₂.num.natAbs : Int) = a₂.num := by omega
    rw [e1, e2]; exact ha
  · have h2 : a₂.num < 0 := int_lt_of_mul_pos hd1 (by
      rw [Int.zero_mul, ← ha]
      have := Int.mul_lt_mul_of_pos_right (by omega : a₁.num < 0) hd2
      rw [Int.zero_mul] at this; exact this)
    have e1 : (a₁.num.natAbs : Int) = -a₁.num := by omega
    have e2 : (a₂.num.natAbs : Int) = -a₂.num := by omega
    rw [e1, e2]; grind

theorem QRep.le_equiv {a₁ a₂ b₁ b₂ : QRep} (ha : QRep.equiv a₁ a₂) (hb : QRep.equiv b₁ b₂) :
    QRep.le a₁ b₁ ↔ QRep.le a₂ b₂ := by
  unfold QRep.equiv QRep.le at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  have he1 : (0 : Int) < b₁.den := by have := b₁.den_pos; omega
  have he2 : (0 : Int) < b₂.den := by have := b₂.den_pos; omega
  constructor
  · intro h
    apply int_le_of_mul_pos (Int.mul_pos hd1 he1)
    have h' := Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (by omega : (0:Int) ≤ a₂.den) (by omega : (0:Int) ≤ b₂.den))
    have e1 : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) = a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) := by grind
    have e2 : b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) = b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) := by grind
    rw [e1, e2]; exact h'
  · intro h
    apply int_le_of_mul_pos (Int.mul_pos hd2 he2)
    have h' := Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (by omega : (0:Int) ≤ a₁.den) (by omega : (0:Int) ≤ b₁.den))
    have e1 : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by grind
    have e2 : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by grind
    rw [e1, e2]; exact h'

theorem QRep.lt_equiv {a₁ a₂ b₁ b₂ : QRep} (ha : QRep.equiv a₁ a₂) (hb : QRep.equiv b₁ b₂) :
    QRep.lt a₁ b₁ ↔ QRep.lt a₂ b₂ := by
  unfold QRep.equiv QRep.lt at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  have he1 : (0 : Int) < b₁.den := by have := b₁.den_pos; omega
  have he2 : (0 : Int) < b₂.den := by have := b₂.den_pos; omega
  constructor
  · intro h
    apply int_lt_of_mul_pos (Int.mul_pos hd1 he1)
    have h' := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hd2 he2)
    have e1 : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) = a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) := by grind
    have e2 : b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) = b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) := by grind
    rw [e1, e2]; exact h'
  · intro h
    apply int_lt_of_mul_pos (Int.mul_pos hd2 he2)
    have h' := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hd1 he1)
    have e1 : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by grind
    have e2 : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by grind
    rw [e1, e2]; exact h'

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (QRep.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRep.add_equiv ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (QRep.neg a))
    (fun _ _ ha => Quotient.sound (QRep.neg_equiv ha))

def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (QRep.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRep.mul_equiv ha hb))

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (QRep.inv a))
    (fun _ _ ha => Quotient.sound (QRep.inv_equiv ha))

def Q.div (a b : Q) : Q := Q.mul a (Q.inv b)

def Q.abs : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (QRep.abs a))
    (fun _ _ ha => Quotient.sound (QRep.abs_equiv ha))

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ QRep.le (fun _ _ _ _ ha hb => propext (QRep.le_equiv ha hb))

def Q.lt : Q → Q → Prop :=
  Quotient.lift₂ QRep.lt (fun _ _ _ _ ha hb => propext (QRep.lt_equiv ha hb))

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Div Q := ⟨Q.div⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

theorem Q.add_comm (a b : Q) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun a b => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.add; simp only [Int.natCast_mul]; grind)

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.add; simp only [Int.natCast_mul]; grind)

theorem Q.zero_add (a : Q) : 0 + a = a :=
  Quotient.inductionOn a fun a => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.add; simp only [Int.natCast_mul]; grind)

theorem Q.add_zero (a : Q) : a + 0 = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg (a : Q) : a + (-a) = 0 :=
  Quotient.inductionOn a fun a => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.add QRep.neg; simp only [Int.natCast_mul]; grind)

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl
theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg a

theorem Q.mul_comm (a b : Q) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun a b => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.mul; simp only [Int.natCast_mul]; grind)

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.mul; simp only [Int.natCast_mul]; grind)

theorem Q.one_mul (a : Q) : 1 * a = a :=
  Quotient.inductionOn a fun a => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.mul; simp only [Int.natCast_mul]; grind)

theorem Q.mul_one (a : Q) : a * 1 = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.mul_zero (a : Q) : a * 0 = 0 :=
  Quotient.inductionOn a fun a => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.mul; simp only [Int.natCast_mul]; grind)

theorem Q.zero_mul (a : Q) : 0 * a = 0 := by rw [Q.mul_comm, Q.mul_zero]

theorem Q.left_distrib (a b c : Q) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.add QRep.mul; simp only [Int.natCast_mul]; grind)

theorem Q.right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm, Q.mul_comm c b]

theorem Q.mul_inv {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  induction a using Quotient.inductionOn with
  | _ a =>
    have hnum : a.num ≠ 0 := by
      intro h0
      apply ha
      exact Quotient.sound (show QRep.equiv _ _ by unfold QRep.equiv; simp [h0])
    apply Quotient.sound
    show QRep.equiv _ _
    unfold QRep.equiv QRep.mul QRep.inv
    simp only [hnum, ↓reduceDIte]
    split
    · next hp =>
      simp only [Int.natCast_mul]
      have : (a.num.natAbs : Int) = a.num := by omega
      rw [this]; grind
    · next hn =>
      simp only [Int.natCast_mul]
      have : (a.num.natAbs : Int) = -a.num := by omega
      rw [this]; grind

theorem Q.le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a fun a => show QRep.le a a by unfold QRep.le; omega

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Quotient.inductionOn₃ a b c (fun a b c h1 h2 => show QRep.le a c by
    change QRep.le a b at h1; change QRep.le b c at h2
    unfold QRep.le at *
    have hb : (0 : Int) < b.den := by have := b.den_pos; omega
    apply int_le_of_mul_pos hb
    have ha : (0 : Int) ≤ a.den := by omega
    have hc : (0 : Int) ≤ c.den := by omega
    have m1 := Int.mul_le_mul_of_nonneg_right h1 hc
    have m2 := Int.mul_le_mul_of_nonneg_right h2 ha
    have e1 : a.num * ↑c.den * ↑b.den = a.num * ↑b.den * ↑c.den := by grind
    have e2 : b.num * ↑a.den * ↑c.den = b.num * ↑c.den * ↑a.den := by grind
    have e3 : c.num * ↑a.den * ↑b.den = c.num * ↑b.den * ↑a.den := by grind
    omega) h1 h2

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun a b h1 h2 => Quotient.sound (show QRep.equiv a b by
    change QRep.le a b at h1; change QRep.le b a at h2
    unfold QRep.equiv QRep.le at *; omega)) h1 h2

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun a b => show QRep.le a b ∨ QRep.le b a by unfold QRep.le; omega

theorem Q.lt_iff_le_not_le (a b : Q) : a < b ↔ a ≤ b ∧ ¬(b ≤ a) :=
  Quotient.inductionOn₂ a b fun a b => show QRep.lt a b ↔ QRep.le a b ∧ ¬QRep.le b a by
    unfold QRep.lt QRep.le; omega

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Q.lt_iff_le_not_le] at *
  exact ⟨Q.le_trans h1.1 h2, fun hca => h1.2 (Q.le_trans h2 hca)⟩

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Q.lt_iff_le_not_le] at *
  exact ⟨Q.le_trans h1 h2.1, fun hca => h2.2 (Q.le_trans hca h1)⟩

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  Q.lt_of_lt_of_le h1 (Q.lt_iff_le_not_le b c |>.mp h2).1

theorem Q.add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b :=
  Quotient.inductionOn₃ a b c (fun a b c h => show QRep.le (QRep.add c a) (QRep.add c b) by
    change QRep.le a b at h
    unfold QRep.le QRep.add at *
    simp only [Int.natCast_mul]
    have hc : (0 : Int) ≤ c.den * c.den := Int.mul_nonneg (by omega) (by omega)
    have m := Int.mul_le_mul_of_nonneg_right h hc
    have e1 : (c.num * ↑a.den + a.num * ↑c.den) * (↑c.den * ↑b.den) =
        c.num * ↑a.den * ↑c.den * ↑b.den + a.num * ↑b.den * (↑c.den * ↑c.den) := by grind
    have e2 : (c.num * ↑b.den + b.num * ↑c.den) * (↑c.den * ↑a.den) =
        c.num * ↑a.den * ↑c.den * ↑b.den + b.num * ↑a.den * (↑c.den * ↑c.den) := by grind
    omega) h

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have t1 : a + c ≤ a + d := Q.add_le_add_left h2 a
  have t2 : a + d ≤ b + d := by
    rw [Q.add_comm a d, Q.add_comm b d]; exact Q.add_le_add_left h1 d
  exact Q.le_trans t1 t2

theorem Q.add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [Q.lt_iff_le_not_le] at *
  refine ⟨Q.add_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have := Q.add_le_add_left hle (-c)
  rw [← Q.add_assoc, ← Q.add_assoc, Q.add_comm (-c) c, Q.add_neg, Q.zero_add, Q.zero_add] at this
  exact this

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have t1 : a + c < a + d := Q.add_lt_add_left h2 a
  have t2 : a + d < b + d := by
    rw [Q.add_comm a d, Q.add_comm b d]; exact Q.add_lt_add_left h1 d
  exact Q.lt_trans t1 t2

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a :=
  Quotient.inductionOn₂ a b (fun a b h => show QRep.le (QRep.neg b) (QRep.neg a) by
    change QRep.le a b at h; unfold QRep.le QRep.neg at *; dsimp only; grind) h

theorem Q.mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Quotient.inductionOn₂ a b (fun a b ha hb => show QRep.le ⟨0, 1, by omega⟩ (QRep.mul a b) by
    change QRep.le ⟨0, 1, by omega⟩ a at ha; change QRep.le ⟨0, 1, by omega⟩ b at hb
    unfold QRep.le QRep.mul at *; dsimp only at *
    have h1 : 0 ≤ a.num := by omega
    have h2 : 0 ≤ b.num := by omega
    simpa using Int.mul_nonneg h1 h2) ha hb

theorem Q.mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Quotient.inductionOn₂ a b (fun a b ha hb => show QRep.lt ⟨0, 1, by omega⟩ (QRep.mul a b) by
    change QRep.lt ⟨0, 1, by omega⟩ a at ha; change QRep.lt ⟨0, 1, by omega⟩ b at hb
    unfold QRep.lt QRep.mul at *; dsimp only at *
    have h1 : 0 < a.num := by omega
    have h2 : 0 < b.num := by omega
    simpa using Int.mul_pos h1 h2) ha hb

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by
    have t := Q.add_le_add_left h (-a)
    rw [Q.add_comm (-a) a, Q.add_neg, Q.add_comm (-a) b] at t
    exact t
  have hmul : 0 ≤ c * (b - a) := Q.mul_nonneg hc hba
  have hsub : c * (b - a) = c * b - c * a := by
    change c * (b + -a) = c * b + -(c * a)
    rw [Q.left_distrib]
    congr 1
    have h0 : c * a + c * (-a) = 0 := by rw [← Q.left_distrib, Q.add_neg, Q.mul_zero]
    have h1 : -(c * a) + (c * a + c * (-a)) = -(c * a) + 0 := by rw [h0]
    rw [← Q.add_assoc, Q.add_comm (-(c * a)), Q.add_neg, Q.zero_add, Q.add_zero] at h1
    exact h1
  rw [hsub] at hmul
  have := Q.add_le_add_left hmul (c * a)
  rw [Q.add_zero] at this
  have heq : c * a + (c * b - c * a) = c * b := by
    change c * a + (c * b + -(c * a)) = c * b
    rw [Q.add_comm (c * b), ← Q.add_assoc, Q.add_neg, Q.zero_add]
  rw [heq] at this
  exact this

theorem Q.abs_nonneg (a : Q) : 0 ≤ Q.abs a :=
  Quotient.inductionOn a fun a => show QRep.le ⟨0, 1, by omega⟩ (QRep.abs a) by
    unfold QRep.le QRep.abs; dsimp only; omega

theorem Q.abs_eq_self {a : Q} (h : 0 ≤ a) : Q.abs a = a :=
  Quotient.inductionOn a (fun a h => Quotient.sound (show QRep.equiv (QRep.abs a) a by
    change QRep.le ⟨0, 1, by omega⟩ a at h
    unfold QRep.le at h; dsimp only at h; unfold QRep.equiv QRep.abs; dsimp only
    have : (a.num.natAbs : Int) = a.num := by omega
    rw [this])) h

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a :=
  Quotient.inductionOn a fun a => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.abs QRep.neg; simp)

theorem Q.le_abs (a : Q) : a ≤ Q.abs a :=
  Quotient.inductionOn a fun a => show QRep.le a (QRep.abs a) by
    unfold QRep.le QRep.abs; dsimp only
    have h : a.num ≤ (a.num.natAbs : Int) := by omega
    exact Int.mul_le_mul_of_nonneg_right h (by omega)

theorem Q.neg_le_abs (a : Q) : -a ≤ Q.abs a := by
  rw [← Q.abs_neg]; exact Q.le_abs (-a)

theorem Q.neg_neg (a : Q) : -(-a) = a :=
  Quotient.inductionOn a fun x => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.neg; grind)

theorem Q.neg_zero : -(0 : Q) = 0 :=
  Quotient.sound (show QRep.equiv _ _ by unfold QRep.equiv QRep.neg; simp)

theorem Q.neg_add (a b : Q) : -(a + b) = -a + -b :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.add QRep.neg; simp only [Int.natCast_mul]; grind)

theorem Q.abs_le {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Q.le_trans (Q.le_abs a) h⟩
    have t := Q.neg_le_neg (Q.le_trans (Q.neg_le_abs a) h)
    rw [Q.neg_neg] at t; exact t
  · intro ⟨h1, h2⟩
    rcases Q.le_total 0 a with ha | ha
    · rw [Q.abs_eq_self ha]; exact h2
    · have hna : 0 ≤ -a := by
        have t := Q.neg_le_neg ha; rw [Q.neg_zero] at t; exact t
      rw [← Q.abs_neg, Q.abs_eq_self hna]
      have t := Q.neg_le_neg h1; rw [Q.neg_neg] at t; exact t

theorem Q.abs_add (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q.abs_le]
  constructor
  · have h1 := Q.neg_le_neg (Q.neg_le_abs a)
    have h2 := Q.neg_le_neg (Q.neg_le_abs b)
    rw [Q.neg_neg] at h1 h2
    rw [Q.neg_add]; exact Q.add_le_add h1 h2
  · exact Q.add_le_add (Q.le_abs a) (Q.le_abs b)

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b :=
  Quotient.inductionOn₂ a b fun a b => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.abs QRep.mul; simp only [Int.natAbs_mul, Int.natCast_mul])

theorem Q.invNat_pos (n : Nat) (h : 0 < n) : (0 : Q) < Q.invNat n h := by
  show QRep.lt ⟨0, 1, by omega⟩ ⟨1, n, h⟩
  unfold QRep.lt; dsimp only; omega

theorem Q.invNat_le {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) :
    Q.invNat n hn ≤ Q.invNat m hm := by
  show QRep.le ⟨1, n, hn⟩ ⟨1, m, hm⟩
  unfold QRep.le; dsimp only; omega

theorem Q.invNat_add_half (k : Nat) :
    Q.invNat (2 * k + 2) (by omega) + Q.invNat (2 * k + 2) (by omega) =
    Q.invNat (k + 1) (by omega) := by
  apply Quotient.sound
  show QRep.equiv _ _
  unfold QRep.equiv QRep.add; dsimp only; simp only [Int.natCast_mul]; grind

theorem Q.exists_invNat_lt {q : Q} (hq : 0 < q) :
    ∃ k : Nat, Q.invNat (k + 1) (by omega) < q := by
  induction q using Quotient.inductionOn with
  | _ a =>
    change QRep.lt ⟨0, 1, by omega⟩ a at hq
    unfold QRep.lt at hq; dsimp only at hq
    have ha : 0 < a.num := by omega
    refine ⟨a.den, ?_⟩
    show QRep.lt ⟨1, a.den + 1, by omega⟩ a
    unfold QRep.lt; dsimp only
    have h1 : (1 : Int) ≤ a.num := by omega
    have h3 : (1 : Int) * ((a.den + 1 : Nat) : Int) ≤ a.num * ((a.den + 1 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (by omega)
    omega

theorem Q.exists_nat_gt (q : Q) : ∃ N : Nat, q < Q.ofNat N := by
  induction q using Quotient.inductionOn with
  | _ a =>
    refine ⟨a.num.natAbs + 1, ?_⟩
    show QRep.lt a ⟨((a.num.natAbs + 1 : Nat) : Int), 1, by omega⟩
    unfold QRep.lt; dsimp only
    have hd : (1 : Int) ≤ a.den := by have := a.den_pos; omega
    have h2 : ((a.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((a.num.natAbs + 1 : Nat) : Int) * a.den :=
      Int.mul_le_mul_of_nonneg_left hd (by omega)
    omega

theorem Q.le_of_forall_add_invNat {a b : Q}
    (h : ∀ k : Nat, a ≤ b + Q.invNat (k + 1) (by omega)) : a ≤ b :=
  Classical.byContradiction fun hna => by
    have hba : b < a := by
      rcases Q.le_total a b with hab | hba
      · exact False.elim (hna hab)
      · rw [Q.lt_iff_le_not_le]; exact ⟨hba, hna⟩
    have hpos : 0 < a - b := by
      have t := Q.add_lt_add_left hba (-b)
      rw [Q.add_comm (-b) b, Q.add_neg, Q.add_comm (-b) a] at t
      exact t
    rcases Q.exists_invNat_lt hpos with ⟨k, hk⟩
    have hle := h k
    have hlt : b + Q.invNat (k + 1) (by omega) < a := by
      have t := Q.add_lt_add_left hk b
      have heq : b + (a - b) = a := by
        change b + (a + -b) = a
        rw [Q.add_comm a (-b), ← Q.add_assoc, Q.add_neg, Q.zero_add]
      rw [heq] at t; exact t
    exact (Q.lt_iff_le_not_le _ _ |>.mp hlt).2 hle

/-! ## Section 2: Real Numbers R (Complete Ordered Field) -/

theorem Q.sub_add_cancel (a b : Q) : (a - b) + b = a := by
  change (a + -b) + b = a
  rw [Q.add_assoc, Q.add_comm (-b) b, Q.add_neg, Q.add_zero]

theorem Q.add_sub_cancel (a b : Q) : (a + b) - b = a := by
  change (a + b) + -b = a
  rw [Q.add_assoc, Q.add_neg, Q.add_zero]

theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  rw [← Q.abs_neg]
  congr 1
  change -(a + -b) = b + -a
  rw [Q.neg_add, Q.neg_neg, Q.add_comm]

theorem Q.abs_sub_triangle (a b c : Q) : Q.abs (a - c) ≤ Q.abs (a - b) + Q.abs (b - c) := by
  have heq : a - c = (a - b) + (b - c) := by
    change a + -c = (a + -b) + (b + -c)
    rw [Q.add_assoc, ← Q.add_assoc (-b) b (-c), Q.add_comm (-b) b, Q.add_neg, Q.zero_add]
  rw [heq]; exact Q.abs_add _ _

theorem Q.invNat_mul_le (n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    Q.invNat (n * m) (Nat.mul_pos hn hm) = Q.invNat n hn * Q.invNat m hm := by
  apply Quotient.sound
  show QRep.equiv _ _
  unfold QRep.equiv QRep.mul; dsimp only; simp only [Int.natCast_mul]; grind

theorem Q.ofNat_mul_invNat (n : Nat) (hn : 0 < n) : Q.ofNat n * Q.invNat n hn = 1 := by
  apply Quotient.sound
  show QRep.equiv _ _
  unfold QRep.equiv QRep.mul; dsimp only; simp only [Int.natCast_mul]; grind

theorem Q.ofNat_pos (n : Nat) (hn : 0 < n) : (0 : Q) < Q.ofNat n := by
  show QRep.lt ⟨0, 1, by omega⟩ ⟨(n : Int), 1, by omega⟩
  unfold QRep.lt; dsimp only; omega

theorem Q.ofNat_nonneg (n : Nat) : (0 : Q) ≤ Q.ofNat n := by
  show QRep.le ⟨0, 1, by omega⟩ ⟨(n : Int), 1, by omega⟩
  unfold QRep.le; dsimp only; omega

theorem Q.ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : Q.ofNat m ≤ Q.ofNat n := by
  show QRep.le ⟨(m : Int), 1, by omega⟩ ⟨(n : Int), 1, by omega⟩
  unfold QRep.le; dsimp only; omega

theorem Q.sub_mul (a b c : Q) : (a - b) * c = a * c - b * c :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.add QRep.neg QRep.mul; simp only [Int.natCast_mul]; grind)

theorem Q.mul_sub (a b c : Q) : a * (b - c) = a * b - a * c :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.add QRep.neg QRep.mul; simp only [Int.natCast_mul]; grind)

theorem Q.mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have hd : 0 < b - a := by
    have t := Q.add_lt_add_left h (-a)
    rw [Q.add_comm (-a) a, Q.add_neg, Q.add_comm (-a) b] at t; exact t
  have hp := Q.mul_pos hd hc
  rw [Q.sub_mul] at hp
  have t := Q.add_lt_add_left hp (a * c)
  rw [Q.add_zero, Q.add_comm (a * c) _, Q.sub_add_cancel] at t; exact t

theorem Q.invNat_three_sum (k : Nat) :
    Q.invNat (3 * k + 3) (by omega) + Q.invNat (3 * k + 3) (by omega) +
    Q.invNat (3 * k + 3) (by omega) = Q.invNat (k + 1) (by omega) := by
  apply Quotient.sound
  show QRep.equiv _ _
  unfold QRep.equiv QRep.add; dsimp only; simp only [Int.natCast_mul]; grind

structure RCauchy where
  seq : Nat → Q
  cauchy : ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
    Q.abs (seq m - seq n) < Q.invNat (k + 1) (by omega)

def RCauchy.equiv (a b : RCauchy) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    Q.abs (a.seq n - b.seq n) < Q.invNat (k + 1) (by omega)

theorem RCauchy.equiv_refl (a : RCauchy) : RCauchy.equiv a a := fun k =>
  ⟨0, fun n _ => by
    rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
    exact Q.invNat_pos (k + 1) (by omega)⟩

theorem RCauchy.equiv_symm {a b : RCauchy} (h : RCauchy.equiv a b) : RCauchy.equiv b a := fun k => by
  rcases h k with ⟨N, hN⟩
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem RCauchy.equiv_trans {a b c : RCauchy} (hab : RCauchy.equiv a b) (hbc : RCauchy.equiv b c) :
    RCauchy.equiv a c := fun k => by
  rcases hab (2 * k + 1) with ⟨N1, hN1⟩
  rcases hbc (2 * k + 1) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri := Q.abs_sub_triangle (a.seq n) (b.seq n) (c.seq n)
  have hsum := Q.add_lt_add h1 h2
  have hhalf : Q.invNat (2 * k + 1 + 1) (by omega) + Q.invNat (2 * k + 1 + 1) (by omega) =
      Q.invNat (k + 1) (by omega) := Q.invNat_add_half k
  rw [hhalf] at hsum
  exact Q.lt_of_le_of_lt htri hsum

def RSetoid : Setoid RCauchy where
  r := RCauchy.equiv
  iseqv := ⟨RCauchy.equiv_refl, RCauchy.equiv_symm, RCauchy.equiv_trans⟩

def R : Type := Quotient RSetoid

def RCauchy.const (q : Q) : RCauchy where
  seq := fun _ => q
  cauchy := fun k => ⟨0, fun _ _ _ _ => by
    rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
    exact Q.invNat_pos (k + 1) (by omega)⟩

def R.ofQ (q : Q) : R := Quotient.mk RSetoid (RCauchy.const q)
def R.ofNat (n : Nat) : R := R.ofQ (Q.ofNat n)
def R.ofInt (z : Int) : R := R.ofQ (Q.ofInt z)

instance : Zero R := ⟨R.ofQ 0⟩
instance : One R := ⟨R.ofQ 1⟩
instance : OfNat R n := ⟨R.ofNat n⟩

theorem RCauchy.bounded (a : RCauchy) : ∃ B : Nat, 0 < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ Q.ofNat B := by
  rcases a.cauchy 0 with ⟨N, hN⟩
  have hfin : ∀ m : Nat, ∃ M : Nat, ∀ i : Nat, i ≤ m → Q.abs (a.seq i) ≤ Q.ofNat M := by
    intro m
    induction m with
    | zero =>
      rcases Q.exists_nat_gt (Q.abs (a.seq 0)) with ⟨M, hM⟩
      exact ⟨M, fun i hi => by
        have : i = 0 := by omega
        subst this; exact (Q.lt_iff_le_not_le _ _ |>.mp hM).1⟩
    | succ m ih =>
      rcases ih with ⟨M1, hM1⟩
      rcases Q.exists_nat_gt (Q.abs (a.seq (m + 1))) with ⟨M2, hM2⟩
      refine ⟨Nat.max M1 M2, fun i hi => ?_⟩
      by_cases him : i ≤ m
      · exact Q.le_trans (hM1 i him) (Q.ofNat_le_ofNat (Nat.le_max_left M1 M2))
      · have : i = m + 1 := by omega
        subst this
        exact Q.le_trans (Q.lt_iff_le_not_le _ _ |>.mp hM2).1 (Q.ofNat_le_ofNat (Nat.le_max_right M1 M2))
  rcases hfin N with ⟨M, hM⟩
  refine ⟨M + 2, by omega, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hM n hn) (Q.ofNat_le_ofNat (by omega))
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    have h1 : Q.abs (a.seq n) ≤ Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) := by
      have ht := Q.abs_add (a.seq n - a.seq N) (a.seq N)
      rw [Q.sub_add_cancel] at ht; exact ht
    have h2 : Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) ≤ Q.ofNat 1 + Q.ofNat M := by
      have hinv1 : Q.invNat 1 (by omega) = Q.ofNat 1 := Quotient.sound (show QRep.equiv _ _ by
        unfold QRep.equiv; dsimp only; omega)
      rw [hinv1] at hdiff
      exact Q.add_le_add (Q.lt_iff_le_not_le _ _ |>.mp hdiff).1 (hM N (Nat.le_refl N))
    exact Q.le_trans (Q.le_trans h1 h2) (by
      show QRep.le (QRep.add ⟨1, 1, by omega⟩ ⟨(M : Int), 1, by omega⟩) ⟨((M + 2 : Nat) : Int), 1, by omega⟩
      unfold QRep.le QRep.add; dsimp only; omega)

def RCauchy.add (a b : RCauchy) : RCauchy where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun k => by
    rcases a.cauchy (2 * k + 1) with ⟨N1, hN1⟩
    rcases b.cauchy (2 * k + 1) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      change (a.seq m + b.seq m) + -(a.seq n + b.seq n) = (a.seq m + -a.seq n) + (b.seq m + -b.seq n)
      rw [Q.neg_add, Q.add_assoc, ← Q.add_assoc (b.seq m) (-a.seq n), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n) (b.seq m), ← Q.add_assoc]
    rw [heq]
    have hsum := Q.add_lt_add h1 h2
    rw [Q.invNat_add_half k] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

def RCauchy.neg (a : RCauchy) : RCauchy where
  seq := fun n => -a.seq n
  cauchy := fun k => by
    rcases a.cauchy k with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - (-a.seq n) = -(a.seq m - a.seq n) := by
      change -a.seq m + -(-a.seq n) = -(a.seq m + -a.seq n)
      rw [Q.neg_add]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn

def RCauchy.mul (a b : RCauchy) : RCauchy where
  seq := fun n => a.seq n * b.seq n
  cauchy := fun k => by
    rcases a.bounded with ⟨Ba, hBa_pos, hBa⟩
    rcases b.bounded with ⟨Bb, hBb_pos, hBb⟩
    let B := Nat.max Ba Bb
    have hB_pos : 0 < B := Nat.lt_of_lt_of_le hBa_pos (Nat.le_max_left _ _)
    rcases a.cauchy (2 * B * (k + 1) - 1) with ⟨N1, hN1⟩
    rcases b.cauchy (2 * B * (k + 1) - 1) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_mul, Q.mul_sub]
      change a.seq m * b.seq m + -(a.seq n * b.seq n) =
        (a.seq m * b.seq m + -(a.seq n * b.seq m)) + (a.seq n * b.seq m + -(a.seq n * b.seq n))
      rw [Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)), Q.add_comm (-(a.seq n * b.seq m)),
          Q.add_neg, Q.zero_add]
    rw [heq]
    have hidx : 2 * B * (k + 1) - 1 + 1 = 2 * B * (k + 1) := by
      have : 1 ≤ 2 * B * (k + 1) := by
        have := Nat.mul_pos (by omega : 0 < 2 * B) (by omega : 0 < k + 1); omega
      omega
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hBm : Q.abs (b.seq m) ≤ Q.ofNat B := Q.le_trans (hBb m) (Q.ofNat_le_ofNat (Nat.le_max_right _ _))
    have hAn : Q.abs (a.seq n) ≤ Q.ofNat B := Q.le_trans (hBa n) (Q.ofNat_le_ofNat (Nat.le_max_left _ _))
    have hBinv : Q.invNat (2 * B * (k + 1) - 1 + 1) (by omega) * Q.ofNat B =
        Q.invNat (2 * k + 2) (by omega) := by
      apply Quotient.sound; show QRep.equiv _ _
      unfold QRep.equiv QRep.mul; dsimp only; simp only [Int.natCast_mul]
      rw [hidx]; simp only [Int.natCast_mul, Int.natCast_add]; grind
    have hterm1 : Q.abs ((a.seq m - a.seq n) * b.seq m) < Q.invNat (2 * k + 2) (by omega) := by
      rw [Q.abs_mul, ← hBinv]
      exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hBm (Q.abs_nonneg _))
        (Q.mul_lt_mul_of_pos_right h1 (Q.ofNat_pos B hB_pos))
    have hterm2 : Q.abs (a.seq n * (b.seq m - b.seq n)) < Q.invNat (2 * k + 2) (by omega) := by
      rw [Q.abs_mul, Q.mul_comm, ← hBinv]
      exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hAn (Q.abs_nonneg _))
        (Q.mul_lt_mul_of_pos_right h2 (Q.ofNat_pos B hB_pos))
    have hsum := Q.add_lt_add hterm1 hterm2
    rw [Q.invNat_add_half k] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

theorem RCauchy.add_equiv {a₁ a₂ b₁ b₂ : RCauchy}
    (ha : RCauchy.equiv a₁ a₂) (hb : RCauchy.equiv b₁ b₂) :
    RCauchy.equiv (RCauchy.add a₁ b₁) (RCauchy.add a₂ b₂) := fun k => by
  rcases ha (2 * k + 1) with ⟨N1, hN1⟩
  rcases hb (2 * k + 1) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) =
      (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) := by
    change (a₁.seq n + b₁.seq n) + -(a₂.seq n + b₂.seq n) = (a₁.seq n + -a₂.seq n) + (b₁.seq n + -b₂.seq n)
    rw [Q.neg_add, Q.add_assoc, ← Q.add_assoc (b₁.seq n) (-a₂.seq n), Q.add_comm (b₁.seq n) (-a₂.seq n),
        Q.add_assoc (-a₂.seq n) (b₁.seq n), ← Q.add_assoc]
  show Q.abs ((a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n)) < Q.invNat (k + 1) (by omega)
  rw [heq]
  have hsum := Q.add_lt_add h1 h2
  rw [Q.invNat_add_half k] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

theorem RCauchy.neg_equiv {a₁ a₂ : RCauchy} (ha : RCauchy.equiv a₁ a₂) :
    RCauchy.equiv (RCauchy.neg a₁) (RCauchy.neg a₂) := fun k => by
  rcases ha k with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  show Q.abs (-a₁.seq n - (-a₂.seq n)) < Q.invNat (k + 1) (by omega)
  have heq : -a₁.seq n - (-a₂.seq n) = -(a₁.seq n - a₂.seq n) := by
    change -a₁.seq n + -(-a₂.seq n) = -(a₁.seq n + -a₂.seq n); rw [Q.neg_add]
  rw [heq, Q.abs_neg]; exact hN n hn

theorem RCauchy.mul_equiv {a₁ a₂ b₁ b₂ : RCauchy}
    (ha : RCauchy.equiv a₁ a₂) (hb : RCauchy.equiv b₁ b₂) :
    RCauchy.equiv (RCauchy.mul a₁ b₁) (RCauchy.mul a₂ b₂) := fun k => by
  rcases a₂.bounded with ⟨Ba, hBa_pos, hBa⟩
  rcases b₁.bounded with ⟨Bb, hBb_pos, hBb⟩
  let B := Nat.max Ba Bb
  have hB_pos : 0 < B := Nat.lt_of_lt_of_le hBa_pos (Nat.le_max_left _ _)
  rcases ha (2 * B * (k + 1) - 1) with ⟨N1, hN1⟩
  rcases hb (2 * B * (k + 1) - 1) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  show Q.abs (a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n) < Q.invNat (k + 1) (by omega)
  have heq : a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n =
      (a₁.seq n - a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n - b₂.seq n) := by
    rw [Q.sub_mul, Q.mul_sub]
    change a₁.seq n * b₁.seq n + -(a₂.seq n * b₂.seq n) =
      (a₁.seq n * b₁.seq n + -(a₂.seq n * b₁.seq n)) + (a₂.seq n * b₁.seq n + -(a₂.seq n * b₂.seq n))
    rw [Q.add_assoc, ← Q.add_assoc (-(a₂.seq n * b₁.seq n)), Q.add_comm (-(a₂.seq n * b₁.seq n)),
        Q.add_neg, Q.zero_add]
  rw [heq]
  have hidx : 2 * B * (k + 1) - 1 + 1 = 2 * B * (k + 1) := by
    have := Nat.mul_pos (by omega : 0 < 2 * B) (by omega : 0 < k + 1); omega
  have hBinv : Q.invNat (2 * B * (k + 1) - 1 + 1) (by omega) * Q.ofNat B =
      Q.invNat (2 * k + 2) (by omega) := by
    apply Quotient.sound; show QRep.equiv _ _
    unfold QRep.equiv QRep.mul; dsimp only; simp only [Int.natCast_mul]
    rw [hidx]; simp only [Int.natCast_mul, Int.natCast_add]; grind
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hBm : Q.abs (b₁.seq n) ≤ Q.ofNat B := Q.le_trans (hBb n) (Q.ofNat_le_ofNat (Nat.le_max_right _ _))
  have hAn : Q.abs (a₂.seq n) ≤ Q.ofNat B := Q.le_trans (hBa n) (Q.ofNat_le_ofNat (Nat.le_max_left _ _))
  have hterm1 : Q.abs ((a₁.seq n - a₂.seq n) * b₁.seq n) < Q.invNat (2 * k + 2) (by omega) := by
    rw [Q.abs_mul, ← hBinv]
    exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hBm (Q.abs_nonneg _))
      (Q.mul_lt_mul_of_pos_right h1 (Q.ofNat_pos B hB_pos))
  have hterm2 : Q.abs (a₂.seq n * (b₁.seq n - b₂.seq n)) < Q.invNat (2 * k + 2) (by omega) := by
    rw [Q.abs_mul, Q.mul_comm, ← hBinv]
    exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hAn (Q.abs_nonneg _))
      (Q.mul_lt_mul_of_pos_right h2 (Q.ofNat_pos B hB_pos))
  have hsum := Q.add_lt_add hterm1 hterm2
  rw [Q.invNat_add_half k] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

def R.add : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk RSetoid (RCauchy.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.add_equiv ha hb))

def R.neg : R → R :=
  Quotient.lift (fun a => Quotient.mk RSetoid (RCauchy.neg a))
    (fun _ _ ha => Quotient.sound (RCauchy.neg_equiv ha))

def R.sub (a b : R) : R := R.add a (R.neg b)

def R.mul : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk RSetoid (RCauchy.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RCauchy.mul_equiv ha hb))

instance : Add R := ⟨R.add⟩
instance : Neg R := ⟨R.neg⟩
instance : Sub R := ⟨R.sub⟩
instance : Mul R := ⟨R.mul⟩

def RCauchy.le (a b : RCauchy) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    a.seq n ≤ b.seq n + Q.invNat (k + 1) (by omega)

theorem RCauchy.le_equiv {a₁ a₂ b₁ b₂ : RCauchy}
    (ha : RCauchy.equiv a₁ a₂) (hb : RCauchy.equiv b₁ b₂) :
    RCauchy.le a₁ b₁ ↔ RCauchy.le a₂ b₂ := by
  have fwd : ∀ x₁ x₂ y₁ y₂ : RCauchy, RCauchy.equiv x₁ x₂ → RCauchy.equiv y₁ y₂ →
      RCauchy.le x₁ y₁ → RCauchy.le x₂ y₂ := fun x₁ x₂ y₁ y₂ hx hy hle k => by
    rcases hx (3 * k + 2) with ⟨N1, hN1⟩
    rcases hy (3 * k + 2) with ⟨N2, hN2⟩
    rcases hle (3 * k + 2) with ⟨N3, hN3⟩
    refine ⟨Nat.max N1 (Nat.max N2 N3), fun n hn => ?_⟩
    have h1 := (Q.abs_le.mp (Q.lt_iff_le_not_le _ _ |>.mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))).1).1
    have h2 := (Q.abs_le.mp (Q.lt_iff_le_not_le _ _ |>.mp (hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn))).1).2
    have h3 := hN3 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
    have s1 : x₂.seq n ≤ x₁.seq n + Q.invNat (3 * k + 3) (by omega) := by
      have t := Q.add_le_add_left (Q.neg_le_neg h1) (x₁.seq n)
      rw [Q.neg_neg] at t
      have eq1 : x₁.seq n + -(x₁.seq n - x₂.seq n) = x₂.seq n := by
        change x₁.seq n + -(x₁.seq n + -x₂.seq n) = x₂.seq n
        rw [Q.neg_add, Q.neg_neg, ← Q.add_assoc, Q.add_neg, Q.zero_add]
      rw [eq1] at t; exact t
    have s2 : y₁.seq n ≤ y₂.seq n + Q.invNat (3 * k + 3) (by omega) := by
      have t := Q.add_le_add_left h2 (y₂.seq n)
      rw [Q.add_comm (y₂.seq n) (y₁.seq n - y₂.seq n), Q.sub_add_cancel] at t; exact t
    have c1 := Q.le_trans s1 (Q.add_le_add h3 (Q.le_refl _))
    have c2 := Q.le_trans c1 (Q.add_le_add (Q.add_le_add s2 (Q.le_refl _)) (Q.le_refl _))
    have heq : ((y₂.seq n + Q.invNat (3 * k + 3) (by omega)) + Q.invNat (3 * k + 3) (by omega)) +
        Q.invNat (3 * k + 3) (by omega) = y₂.seq n + Q.invNat (k + 1) (by omega) := by
      rw [Q.add_assoc (y₂.seq n), Q.add_assoc (y₂.seq n), Q.invNat_three_sum k]
    rw [heq] at c2; exact c2
  exact ⟨fwd a₁ a₂ b₁ b₂ ha hb, fwd a₂ a₁ b₂ b₁ (RCauchy.equiv_symm ha) (RCauchy.equiv_symm hb)⟩

def R.le : R → R → Prop :=
  Quotient.lift₂ RCauchy.le (fun _ _ _ _ ha hb => propext (RCauchy.le_equiv ha hb))

def R.lt (a b : R) : Prop := R.le a b ∧ a ≠ b

instance : LE R := ⟨R.le⟩
instance : LT R := ⟨R.lt⟩

-- Basic R ring and order laws
theorem R.add_comm (a b : R) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun a b => Quotient.sound (show RCauchy.equiv _ _ from fun k =>
    ⟨0, fun n _ => by
      show Q.abs ((a.seq n + b.seq n) - (b.seq n + a.seq n)) < Q.invNat (k + 1) (by omega)
      rw [Q.add_comm (a.seq n), Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
      exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.add_assoc (a b c : R) : (a + b) + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (show RCauchy.equiv _ _ from fun k =>
    ⟨0, fun n _ => by
      show Q.abs (((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n))) < Q.invNat (k + 1) (by omega)
      rw [Q.add_assoc, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
      exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.zero_add (a : R) : 0 + a = a :=
  Quotient.inductionOn a fun a => Quotient.sound (show RCauchy.equiv _ _ from fun k =>
    ⟨0, fun n _ => by
      show Q.abs ((0 + a.seq n) - a.seq n) < Q.invNat (k + 1) (by omega)
      rw [Q.zero_add, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
      exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.add_zero (a : R) : a + 0 = a := by rw [R.add_comm, R.zero_add]

theorem R.add_neg (a : R) : a + (-a) = 0 :=
  Quotient.inductionOn a fun a => Quotient.sound (show RCauchy.equiv _ _ from fun k =>
    ⟨0, fun n _ => by
      show Q.abs ((a.seq n + -a.seq n) - 0) < Q.invNat (k + 1) (by omega)
      rw [Q.add_neg, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
      exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.neg_add_cancel (a : R) : -a + a = 0 := by rw [R.add_comm, R.add_neg]
theorem R.sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem R.sub_self (a : R) : a - a = 0 := R.add_neg a
theorem R.sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
theorem R.add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [R.sub_eq_add_neg, R.add_assoc, R.add_neg, R.add_zero]

theorem R.neg_neg (a : R) : -(-a) = a := by
  have h : -(-a) + (-a) = a + (-a) := by rw [R.neg_add_cancel, R.add_neg]
  have h2 := congrArg (fun z => z + a) h
  rw [R.add_assoc, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_zero] at h2
  exact h2

theorem R.neg_zero : -(0 : R) = 0 := by
  have h := R.add_neg (0 : R); rw [R.zero_add] at h; exact h

theorem R.neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [R.add_assoc, ← R.add_assoc b (-a), R.add_comm b (-a), R.add_assoc (-a) b,
        R.add_neg, R.add_zero, R.add_neg]
  have h2 := congrArg (fun z => -(a + b) + z) h
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add, R.add_zero] at h2
  exact h2.symm

theorem R.mul_comm (a b : R) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun a b => Quotient.sound (show RCauchy.equiv _ _ from fun k =>
    ⟨0, fun n _ => by
      show Q.abs (a.seq n * b.seq n - b.seq n * a.seq n) < Q.invNat (k + 1) (by omega)
      rw [Q.mul_comm (a.seq n), Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
      exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.mul_assoc (a b c : R) : (a * b) * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (show RCauchy.equiv _ _ from fun k =>
    ⟨0, fun n _ => by
      show Q.abs ((a.seq n * b.seq n) * c.seq n - a.seq n * (b.seq n * c.seq n)) < Q.invNat (k + 1) (by omega)
      rw [Q.mul_assoc, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
      exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.one_mul (a : R) : 1 * a = a :=
  Quotient.inductionOn a fun a => Quotient.sound (show RCauchy.equiv _ _ from fun k =>
    ⟨0, fun n _ => by
      show Q.abs (1 * a.seq n - a.seq n) < Q.invNat (k + 1) (by omega)
      rw [Q.one_mul, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
      exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.mul_one (a : R) : a * 1 = a := by rw [R.mul_comm, R.one_mul]

theorem R.mul_zero (a : R) : a * 0 = 0 :=
  Quotient.inductionOn a fun a => Quotient.sound (show RCauchy.equiv _ _ from fun k =>
    ⟨0, fun n _ => by
      show Q.abs (a.seq n * 0 - 0) < Q.invNat (k + 1) (by omega)
      rw [Q.mul_zero, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
      exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.zero_mul (a : R) : 0 * a = 0 := by rw [R.mul_comm, R.mul_zero]

theorem R.left_distrib (a b c : R) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (show RCauchy.equiv _ _ from fun k =>
    ⟨0, fun n _ => by
      show Q.abs (a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n)) < Q.invNat (k + 1) (by omega)
      rw [Q.left_distrib, Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
      exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm, R.mul_comm c b]

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← R.left_distrib, R.add_neg, R.mul_zero]
  have h2 := congrArg (fun z => -(a * b) + z) h
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add, R.add_zero] at h2; exact h2

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

theorem R.mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg, ← R.sub_eq_add_neg]

theorem R.sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul, ← R.sub_eq_add_neg]

-- Order laws for R
theorem R.le_refl (a : R) : a ≤ a :=
  Quotient.inductionOn a fun a => show RCauchy.le a a from fun k =>
    ⟨0, fun n _ => by
      have hpos := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (k + 1) (by omega))).1
      have t := Q.add_le_add_left hpos (a.seq n)
      rw [Q.add_zero] at t; exact t⟩

theorem R.le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Quotient.inductionOn₃ a b c (fun a b c h1 h2 => show RCauchy.le a c from fun k => by
    change RCauchy.le a b at h1; change RCauchy.le b c at h2
    rcases h1 (2 * k + 1) with ⟨N1, hN1⟩
    rcases h2 (2 * k + 1) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have t := Q.le_trans s1 (Q.add_le_add s2 (Q.le_refl _))
    rw [Q.add_assoc, Q.invNat_add_half k] at t; exact t) h1 h2

theorem R.le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun a b h1 h2 => Quotient.sound (show RCauchy.equiv a b from fun k => by
    change RCauchy.le a b at h1; change RCauchy.le b a at h2
    rcases h1 (k + 1) with ⟨N1, hN1⟩
    rcases h2 (k + 1) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hlt_inv : Q.invNat (k + 2) (by omega) < Q.invNat (k + 1) (by omega) := by
      show QRep.lt ⟨1, k + 2, by omega⟩ ⟨1, k + 1, by omega⟩
      unfold QRep.lt; dsimp only; omega
    have habs : Q.abs (a.seq n - b.seq n) ≤ Q.invNat (k + 2) (by omega) := by
      rw [Q.abs_le]; constructor
      · have t := Q.add_le_add_left s2 (-b.seq n)
        rw [Q.add_comm (-b.seq n) (b.seq n), Q.add_neg, Q.add_comm (-b.seq n)] at t
        have t2 := Q.add_le_add_left t (-Q.invNat (k + 2) (by omega))
        rw [Q.add_zero] at t2
        have eq1 : -Q.invNat (k + 2) (by omega) + ((a.seq n + Q.invNat (k + 2) (by omega)) + -b.seq n) =
            a.seq n - b.seq n := by
          change _ + ((a.seq n + _) + -b.seq n) = a.seq n + -b.seq n
          rw [← Q.add_assoc, Q.add_comm (-Q.invNat _ _), Q.add_assoc (a.seq n), Q.add_neg, Q.add_zero]
        rw [eq1] at t2; exact t2
      · have t := Q.add_le_add_left s1 (-b.seq n)
        rw [Q.add_comm (-b.seq n) (a.seq n)] at t
        have eq2 : -b.seq n + (b.seq n + Q.invNat (k + 2) (by omega)) = Q.invNat (k + 2) (by omega) := by
          rw [← Q.add_assoc, Q.add_comm (-b.seq n), Q.add_neg, Q.zero_add]
        rw [eq2] at t; exact t
    exact Q.lt_of_le_of_lt habs hlt_inv)) h1 h2

theorem RCauchy.not_le_iff {a b : RCauchy} :
    ¬RCauchy.le a b ↔ ∃ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      b.seq n + Q.invNat (k + 1) (by omega) ≤ a.seq n := by
  constructor
  · intro hnot
    have hex : ∃ k : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
        b.seq n + Q.invNat (k + 1) (by omega) < a.seq n :=
      Classical.byContradiction fun hall => hnot fun k =>
        Classical.byContradiction fun hno => hall ⟨k, fun N =>
          Classical.byContradiction fun hne => hno ⟨N, fun n hn =>
            Classical.byContradiction fun hlt => hne ⟨n, hn, by
              rcases Q.le_total (a.seq n) (b.seq n + Q.invNat (k + 1) (by omega)) with h | h
              · exact False.elim (hlt h)
              · rw [Q.lt_iff_le_not_le]; exact ⟨h, hlt⟩⟩⟩⟩
    rcases hex with ⟨k, hk⟩
    rcases a.cauchy (3 * k + 2) with ⟨Na, hNa⟩
    rcases b.cauchy (3 * k + 2) with ⟨Nb, hNb⟩
    rcases hk (Nat.max Na Nb) with ⟨m, hm, hbm⟩
    refine ⟨3 * k + 2, Nat.max Na Nb, fun n hn => ?_⟩
    have ha := (Q.abs_le.mp (Q.lt_iff_le_not_le _ _ |>.mp (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))).1).2
    have hb := (Q.abs_le.mp (Q.lt_iff_le_not_le _ _ |>.mp (hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))).1).1
    have s1 : b.seq n ≤ b.seq m + Q.invNat (3 * k + 3) (by omega) := by
      have t := Q.add_le_add_left (Q.neg_le_neg hb) (b.seq m)
      rw [Q.neg_neg] at t
      have eq1 : b.seq m + -(b.seq m - b.seq n) = b.seq n := by
        change b.seq m + -(b.seq m + -b.seq n) = b.seq n
        rw [Q.neg_add, Q.neg_neg, ← Q.add_assoc, Q.add_neg, Q.zero_add]
      rw [eq1] at t; exact t
    have s2 : a.seq m ≤ a.seq n + Q.invNat (3 * k + 3) (by omega) := by
      have t := Q.add_le_add_left ha (a.seq n)
      rw [Q.add_comm (a.seq n) (a.seq m - a.seq n), Q.sub_add_cancel] at t; exact t
    have hbm_le := (Q.lt_iff_le_not_le _ _ |>.mp hbm).1
    have h1 : b.seq n + Q.invNat (3 * k + 3) (by omega) + Q.invNat (3 * k + 3) (by omega) ≤
        b.seq m + Q.invNat (k + 1) (by omega) := by
      have t := Q.add_le_add (Q.add_le_add s1 (Q.le_refl (Q.invNat (3 * k + 3) (by omega))))
        (Q.le_refl (Q.invNat (3 * k + 3) (by omega)))
      rw [Q.add_assoc (b.seq m), Q.add_assoc (b.seq m), Q.invNat_three_sum k] at t; exact t
    have h2 : b.seq n + Q.invNat (3 * k + 3) (by omega) + Q.invNat (3 * k + 3) (by omega) ≤
        a.seq n + Q.invNat (3 * k + 3) (by omega) :=
      Q.le_trans (Q.le_trans h1 hbm_le) s2
    have t := Q.add_le_add_left h2 (-Q.invNat (3 * k + 3) (by omega))
    rw [Q.add_comm (-Q.invNat (3 * k + 3) (by omega)) (b.seq n + _ + _),
        Q.add_comm (-Q.invNat (3 * k + 3) (by omega)) (a.seq n + _)] at t
    change (b.seq n + Q.invNat (3 * k + 3) (by omega) + Q.invNat (3 * k + 3) (by omega)) - Q.invNat (3 * k + 3) (by omega) ≤
      (a.seq n + Q.invNat (3 * k + 3) (by omega)) - Q.invNat (3 * k + 3) (by omega) at t
    rw [Q.add_sub_cancel, Q.add_sub_cancel] at t
    exact t
  · rintro ⟨k, N, hN⟩ hle
    rcases hle (2 * k + 1) with ⟨M, hM⟩
    let n := Nat.max N M
    have s1 := hN n (Nat.le_max_left _ _)
    have s2 := hM n (Nat.le_max_right _ _)
    have h3 := Q.le_trans s1 s2
    have h4 := Q.add_le_add_left h3 (-b.seq n)
    rw [← Q.add_assoc, Q.add_comm (-b.seq n) (b.seq n), Q.add_neg, Q.zero_add,
        ← Q.add_assoc, Q.add_comm (-b.seq n) (b.seq n), Q.add_neg, Q.zero_add] at h4
    have hlt : Q.invNat (2 * k + 2) (by omega) < Q.invNat (k + 1) (by omega) := by
      show QRep.lt ⟨1, 2 * k + 2, by omega⟩ ⟨1, k + 1, by omega⟩
      unfold QRep.lt; dsimp only; omega
    exact (Q.lt_iff_le_not_le _ _ |>.mp hlt).2 h4

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun a b => by
    by_cases h : RCauchy.le a b
    · exact Or.inl h
    · right
      rcases RCauchy.not_le_iff.mp h with ⟨k, N, hN⟩
      intro j
      refine ⟨N, fun n hn => ?_⟩
      have hpos := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (k + 1) (by omega))).1
      have hpos2 := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (j + 1) (by omega))).1
      have t1 : b.seq n ≤ b.seq n + Q.invNat (k + 1) (by omega) := by
        have := Q.add_le_add_left hpos (b.seq n); rw [Q.add_zero] at this; exact this
      have t2 : a.seq n ≤ a.seq n + Q.invNat (j + 1) (by omega) := by
        have := Q.add_le_add_left hpos2 (a.seq n); rw [Q.add_zero] at this; exact this
      exact Q.le_trans (Q.le_trans t1 (hN n hn)) t2

theorem R.lt_iff_le_not_le {a b : R} : a < b ↔ a ≤ b ∧ ¬(b ≤ a) := by
  constructor
  · intro ⟨hab, hne⟩
    exact ⟨hab, fun hba => hne (R.le_antisymm hab hba)⟩
  · intro ⟨hab, hnba⟩
    exact ⟨hab, fun heq => hnba (heq ▸ R.le_refl b)⟩

theorem R.not_le {a b : R} : ¬(a ≤ b) ↔ b < a := by
  rw [R.lt_iff_le_not_le]
  constructor
  · intro h; rcases R.le_total a b with h1 | h2; exact False.elim (h h1); exact ⟨h2, h⟩
  · exact fun h => h.2

theorem R.lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [R.lt_iff_le_not_le] at *
  exact ⟨R.le_trans h1.1 h2, fun hca => h1.2 (R.le_trans h2 hca)⟩

theorem R.lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [R.lt_iff_le_not_le] at *
  exact ⟨R.le_trans h1 h2.1, fun hca => h2.2 (R.le_trans hca h1)⟩

theorem R.lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  R.lt_of_lt_of_le h1 h2.1

theorem R.add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b :=
  Quotient.inductionOn₃ a b c (fun a b c h => show RCauchy.le (RCauchy.add c a) (RCauchy.add c b) from
    fun k => by
      change RCauchy.le a b at h
      rcases h k with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      show c.seq n + a.seq n ≤ (c.seq n + b.seq n) + Q.invNat (k + 1) (by omega)
      rw [Q.add_assoc]
      exact Q.add_le_add_left (hN n hn) (c.seq n)) h

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have t1 : a + c ≤ a + d := R.add_le_add_left h2 a
  have t2 : a + d ≤ b + d := by rw [R.add_comm a d, R.add_comm b d]; exact R.add_le_add_left h1 d
  exact R.le_trans t1 t2

theorem R.add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [R.lt_iff_le_not_le] at *
  refine ⟨R.add_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have t := R.add_le_add_left hle (-c)
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at t; exact t

theorem R.add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have t1 : a + c < a + d := R.add_lt_add_left h2 a
  have t2 : a + d < b + d := by rw [R.add_comm a d, R.add_comm b d]; exact R.add_lt_add_left h1 d
  exact R.lt_trans t1 t2

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have t := R.add_le_add_left h (-a + -b)
  have e1 : (-a + -b) + a = -b := by
    rw [R.add_comm (-a) (-b), R.add_assoc, R.neg_add_cancel, R.add_zero]
  have e2 : (-a + -b) + b = -a := by rw [R.add_assoc, R.neg_add_cancel, R.add_zero]
  rw [e1, e2] at t; exact t

theorem R.mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Quotient.inductionOn₂ a b (fun a b ha hb => show RCauchy.le (RCauchy.const 0) (RCauchy.mul a b) from
    fun k => by
      change RCauchy.le (RCauchy.const 0) a at ha
      change RCauchy.le (RCauchy.const 0) b at hb
      rcases a.bounded with ⟨Ba, hBa_pos, hBa⟩
      rcases b.bounded with ⟨Bb, hBb_pos, hBb⟩
      let B := Nat.max Ba Bb
      have hB_pos : 0 < B := Nat.lt_of_lt_of_le hBa_pos (Nat.le_max_left _ _)
      rcases ha (2 * B * (k + 1) - 1) with ⟨Na, hNa⟩
      rcases hb (2 * B * (k + 1) - 1) with ⟨Nb, hNb⟩
      refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
      show (0 : Q) ≤ a.seq n * b.seq n + Q.invNat (k + 1) (by omega)
      have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h2 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
      dsimp only [RCauchy.const] at h1 h2
      have hidx : 2 * B * (k + 1) - 1 + 1 = 2 * B * (k + 1) := by
        have := Nat.mul_pos (by omega : 0 < 2 * B) (by omega : 0 < k + 1); omega
      have hBinv : Q.invNat (2 * B * (k + 1) - 1 + 1) (by omega) * Q.ofNat B =
          Q.invNat (2 * k + 2) (by omega) := by
        apply Quotient.sound; show QRep.equiv _ _
        unfold QRep.equiv QRep.mul; dsimp only; simp only [Int.natCast_mul]
        rw [hidx]; simp only [Int.natCast_mul, Int.natCast_add]; grind
      have hAn : Q.abs (a.seq n) ≤ Q.ofNat B := Q.le_trans (hBa n) (Q.ofNat_le_ofNat (Nat.le_max_left _ _))
      have hBn : Q.abs (b.seq n) ≤ Q.ofNat B := Q.le_trans (hBb n) (Q.ofNat_le_ofNat (Nat.le_max_right _ _))
      rcases Q.le_total 0 (a.seq n) with han | han
      · rcases Q.le_total 0 (b.seq n) with hbn | hbn
        · exact Q.le_trans (Q.mul_nonneg han hbn) (by
            have hp := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (k + 1) (by omega))).1
            have t := Q.add_le_add_left hp (a.seq n * b.seq n); rw [Q.add_zero] at t; exact t)
        · have hb_neg : 0 ≤ -b.seq n := by have t := Q.neg_le_neg hbn; rw [Q.neg_zero] at t; exact t
          have hb_bound : -b.seq n ≤ Q.invNat (2 * B * (k + 1) - 1 + 1) (by omega) := by
            have t := Q.add_le_add_left h2 (-b.seq n)
            rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-b.seq n), Q.add_neg, Q.zero_add] at t; exact t
          have han_le : a.seq n ≤ Q.ofNat B := Q.le_trans (Q.le_abs _) hAn
          have hprod : a.seq n * (-b.seq n) ≤ Q.invNat (k + 1) (by omega) := by
            have s1 := Q.mul_le_mul_of_nonneg_left hb_bound han
            have s2 : a.seq n * Q.invNat (2 * B * (k + 1) - 1 + 1) (by omega) ≤
                Q.ofNat B * Q.invNat (2 * B * (k + 1) - 1 + 1) (by omega) := by
              rw [Q.mul_comm (a.seq n), Q.mul_comm (Q.ofNat B)]
              exact Q.mul_le_mul_of_nonneg_left han_le (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos _ (by omega))).1
            rw [Q.mul_comm (Q.ofNat B), hBinv] at s2
            exact Q.le_trans (Q.le_trans s1 s2) (Q.invNat_le (by omega) (by omega) (by omega))
          have hneg : -(a.seq n * b.seq n) = a.seq n * (-b.seq n) := by
            have h0 : a.seq n * b.seq n + a.seq n * (-b.seq n) = 0 := by
              rw [← Q.left_distrib, Q.add_neg, Q.mul_zero]
            have t := congrArg (fun z => -(a.seq n * b.seq n) + z) h0
            rw [← Q.add_assoc, Q.add_comm (-(a.seq n * b.seq n)), Q.add_neg, Q.zero_add, Q.add_zero] at t
            exact t.symm
          rw [← hneg] at hprod
          have t := Q.add_le_add_left hprod (a.seq n * b.seq n)
          rw [Q.add_neg] at t; exact t
      · rcases Q.le_total 0 (b.seq n) with hbn | hbn
        · have ha_neg : 0 ≤ -a.seq n := by have t := Q.neg_le_neg han; rw [Q.neg_zero] at t; exact t
          have ha_bound : -a.seq n ≤ Q.invNat (2 * B * (k + 1) - 1 + 1) (by omega) := by
            have t := Q.add_le_add_left h1 (-a.seq n)
            rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-a.seq n), Q.add_neg, Q.zero_add] at t; exact t
          have hbn_le : b.seq n ≤ Q.ofNat B := Q.le_trans (Q.le_abs _) hBn
          have hprod : (-a.seq n) * b.seq n ≤ Q.invNat (k + 1) (by omega) := by
            have s1 : (-a.seq n) * b.seq n ≤ Q.invNat (2 * B * (k + 1) - 1 + 1) (by omega) * b.seq n := by
              rw [Q.mul_comm (-a.seq n), Q.mul_comm (Q.invNat _ _)]
              exact Q.mul_le_mul_of_nonneg_left ha_bound hbn
            have s2 := Q.mul_le_mul_of_nonneg_left hbn_le (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (2 * B * (k + 1) - 1 + 1) (by omega))).1
            rw [hBinv] at s2
            exact Q.le_trans (Q.le_trans s1 s2) (Q.invNat_le (by omega) (by omega) (by omega))
          have hneg : -(a.seq n * b.seq n) = (-a.seq n) * b.seq n := by
            have h0 : a.seq n * b.seq n + (-a.seq n) * b.seq n = 0 := by
              rw [← Q.right_distrib, Q.add_neg, Q.zero_mul]
            have t := congrArg (fun z => -(a.seq n * b.seq n) + z) h0
            rw [← Q.add_assoc, Q.add_comm (-(a.seq n * b.seq n)), Q.add_neg, Q.zero_add, Q.add_zero] at t
            exact t.symm
          rw [← hneg] at hprod
          have t := Q.add_le_add_left hprod (a.seq n * b.seq n)
          rw [Q.add_neg] at t; exact t
        · have ha_neg : 0 ≤ -a.seq n := by have t := Q.neg_le_neg han; rw [Q.neg_zero] at t; exact t
          have hb_neg : 0 ≤ -b.seq n := by have t := Q.neg_le_neg hbn; rw [Q.neg_zero] at t; exact t
          have hprod_pos : 0 ≤ (-a.seq n) * (-b.seq n) := Q.mul_nonneg ha_neg hb_neg
          have heq : (-a.seq n) * (-b.seq n) = a.seq n * b.seq n := by
            have h1 : a.seq n * b.seq n + (-a.seq n) * b.seq n = 0 := by rw [← Q.right_distrib, Q.add_neg, Q.zero_mul]
            have h2 : (-a.seq n) * b.seq n + (-a.seq n) * (-b.seq n) = 0 := by rw [← Q.left_distrib, Q.add_neg, Q.mul_zero]
            have t := congrArg (fun z => z + (-a.seq n) * (-b.seq n)) h1
            rw [Q.add_assoc, h2, Q.add_zero, Q.zero_add] at t; exact t.symm
          rw [heq] at hprod_pos
          exact Q.le_trans hprod_pos (by
            have hp := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (k + 1) (by omega))).1
            have t := Q.add_le_add_left hp (a.seq n * b.seq n); rw [Q.add_zero] at t; exact t)) ha hb

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by
    have t := R.add_le_add_left h (-a)
    rw [R.neg_add_cancel, R.add_comm (-a) b] at t; exact t
  have hm := R.mul_nonneg hc hba
  rw [R.mul_sub] at hm
  have t := R.add_le_add_left hm (c * a)
  rw [R.add_zero, R.add_comm (c * a), R.sub_add_cancel] at t; exact t

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_le_mul_of_nonneg_left h hc

-- Inversion in R (for nonzero elements)
private theorem RCauchy.exists_inv_of_ne_zero {a : RCauchy} (h : ¬RCauchy.equiv a (RCauchy.const 0)) :
    ∃ b : RCauchy, RCauchy.equiv (RCauchy.mul a b) (RCauchy.const 1) := by
  have hnot0 : ∃ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      Q.invNat (k + 1) (by omega) ≤ Q.abs (a.seq n) := by
    have hex : ∃ k : Nat, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
        Q.invNat (k + 1) (by omega) ≤ Q.abs (a.seq n) :=
      Classical.byContradiction fun hall => h fun k =>
        Classical.byContradiction fun hno => hall ⟨k, fun N =>
          Classical.byContradiction fun hne => hno ⟨N, fun n hn =>
            Classical.byContradiction fun hlt => hne ⟨n, hn, by
              have hsub : a.seq n - (RCauchy.const 0).seq n = a.seq n := by
                change a.seq n + -(0 : Q) = a.seq n; rw [Q.neg_zero, Q.add_zero]
              rw [hsub] at hlt
              rcases Q.le_total (Q.invNat (k + 1) (by omega)) (Q.abs (a.seq n)) with hle | hle
              · exact hle
              · exact False.elim (hlt (by rw [Q.lt_iff_le_not_le]; exact ⟨hle, fun hge => hne ⟨n, hn, hge⟩⟩))⟩⟩⟩
    rcases hex with ⟨k, hk⟩
    rcases a.cauchy (2 * k + 1) with ⟨N0, hN0⟩
    rcases hk N0 with ⟨m, hm, hmk⟩
    refine ⟨2 * k + 1, N0, fun n hn => ?_⟩
    have hdiff := hN0 m n hm hn
    have htri : Q.abs (a.seq m) ≤ Q.abs (a.seq m - a.seq n) + Q.abs (a.seq n) := by
      have ht := Q.abs_add (a.seq m - a.seq n) (a.seq n)
      rw [Q.sub_add_cancel] at ht; exact ht
    have h1 := Q.le_trans hmk htri
    have h2 : Q.abs (a.seq m - a.seq n) + Q.abs (a.seq n) ≤
        Q.invNat (2 * k + 2) (by omega) + Q.abs (a.seq n) :=
      Q.add_le_add (Q.lt_iff_le_not_le _ _ |>.mp hdiff).1 (Q.le_refl _)
    have h3 := Q.le_trans h1 h2
    rw [← Q.invNat_add_half k] at h3
    have t := Q.add_le_add_left h3 (-Q.invNat (2 * k + 2) (by omega))
    rw [← Q.add_assoc, Q.add_comm (-Q.invNat _ _), Q.add_neg, Q.zero_add,
        ← Q.add_assoc, Q.add_comm (-Q.invNat _ _), Q.add_neg, Q.zero_add] at t
    exact t
  rcases hnot0 with ⟨K, N0, hN0⟩
  let seqB : Nat → Q := fun n => if n < N0 then 0 else Q.inv (a.seq n)
  have hne : ∀ n, N0 ≤ n → a.seq n ≠ 0 := fun n hn h0 => by
    have hge := hN0 n hn
    rw [h0, Q.abs_eq_self (Q.le_refl 0)] at hge
    exact (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (K + 1) (by omega))).2 hge
  have hinv_le : ∀ n, N0 ≤ n → Q.abs (Q.inv (a.seq n)) ≤ Q.ofNat (K + 1) := fun n hn => by
    have hmul : Q.abs (a.seq n) * Q.abs (Q.inv (a.seq n)) = 1 := by
      rw [← Q.abs_mul, Q.mul_inv (hne n hn), Q.abs_eq_self (by show QRep.le ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; unfold QRep.le; dsimp only; omega)]
    have h1 : Q.invNat (K + 1) (by omega) * Q.abs (Q.inv (a.seq n)) ≤ 1 := by
      rw [← hmul, Q.mul_comm (Q.invNat _ _), Q.mul_comm (Q.abs (a.seq n))]
      exact Q.mul_le_mul_of_nonneg_left (hN0 n hn) (Q.abs_nonneg _)
    have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.ofNat_nonneg (K + 1))
    rw [← Q.mul_assoc, Q.ofNat_mul_invNat (K + 1) (by omega), Q.one_mul, Q.mul_one] at h2
    exact h2
  have hcauchy : ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      Q.abs (seqB m - seqB n) < Q.invNat (k + 1) (by omega) := fun k => by
    let M := (K + 1) * (K + 1)
    have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
    rcases a.cauchy (M * (k + 1) - 1) with ⟨N1, hN1⟩
    refine ⟨Nat.max N0 N1, fun m n hm hn => ?_⟩
    have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hnm : ¬(m < N0) := by omega
    have hnn : ¬(n < N0) := by omega
    dsimp only [seqB]; simp only [hnm, hnn, ↓reduceIte]
    have hdiff : Q.inv (a.seq m) - Q.inv (a.seq n) =
        (a.seq n - a.seq m) * (Q.inv (a.seq m) * Q.inv (a.seq n)) := by
      rw [Q.sub_mul]
      have t1 : a.seq n * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq m) := by
        rw [Q.mul_comm (Q.inv (a.seq m)), ← Q.mul_assoc, Q.mul_inv (hne n hn0), Q.one_mul]
      have t2 : a.seq m * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq n) := by
        rw [← Q.mul_assoc, Q.mul_inv (hne m hm0), Q.one_mul]
      rw [t1, t2]
    rw [hdiff, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
    have hb1 := hinv_le m hm0
    have hb2 := hinv_le n hn0
    have hprod_le : Q.abs (Q.inv (a.seq m)) * Q.abs (Q.inv (a.seq n)) ≤ Q.ofNat M := by
      have s1 := Q.mul_le_mul_of_nonneg_left hb2 (Q.abs_nonneg (Q.inv (a.seq m)))
      have s2 : Q.abs (Q.inv (a.seq m)) * Q.ofNat (K + 1) ≤ Q.ofNat (K + 1) * Q.ofNat (K + 1) := by
        rw [Q.mul_comm (Q.abs (Q.inv (a.seq m))) (Q.ofNat (K + 1))]
        exact Q.mul_le_mul_of_nonneg_left hb1 (Q.ofNat_nonneg (K + 1))
      have hM_eq : Q.ofNat (K + 1) * Q.ofNat (K + 1) = Q.ofNat M := by
        apply Quotient.sound; show QRep.equiv _ _
        unfold QRep.equiv QRep.mul; dsimp only; simp only [Int.natCast_mul]; grind
      rw [hM_eq] at s2; exact Q.le_trans s1 s2
    have hidx : M * (k + 1) - 1 + 1 = M * (k + 1) := by
      have := Nat.mul_pos hM_pos (by omega : 0 < k + 1); omega
    have hMinv : Q.invNat (M * (k + 1) - 1 + 1) (by omega) * Q.ofNat M = Q.invNat (k + 1) (by omega) := by
      apply Quotient.sound; show QRep.equiv _ _
      unfold QRep.equiv QRep.mul; dsimp only; simp only [Int.natCast_mul]
      rw [hidx]; simp only [Int.natCast_mul, Int.natCast_add]; grind
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    rw [← hMinv]
    exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hprod_le (Q.abs_nonneg _))
      (Q.mul_lt_mul_of_pos_right h1 (Q.ofNat_pos M hM_pos))
  refine ⟨⟨seqB, hcauchy⟩, fun k => ⟨N0, fun n hn => ?_⟩⟩
  show Q.abs (a.seq n * seqB n - 1) < Q.invNat (k + 1) (by omega)
  have hnn : ¬(n < N0) := by omega
  dsimp only [seqB]; simp only [hnn, ↓reduceIte]
  rw [Q.mul_inv (hne n hn), Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]
  exact Q.invNat_pos (k + 1) (by omega)

private theorem R.exists_inv_of_ne_zero {a : R} (ha : a ≠ 0) : ∃ b : R, a * b = 1 :=
  Quotient.inductionOn a (fun _ hr =>
    let ⟨b, hb⟩ := RCauchy.exists_inv_of_ne_zero (fun heq => hr (Quotient.sound heq))
    ⟨Quotient.mk RSetoid b, Quotient.sound hb⟩) ha

noncomputable def R.inv (a : R) : R :=
  if h : a = 0 then 0
  else Classical.choose (R.exists_inv_of_ne_zero h)

noncomputable def R.div (a b : R) : R := a * R.inv b
noncomputable instance : Div R := ⟨R.div⟩

theorem R.mul_inv {a : R} (ha : a ≠ 0) : a * R.inv a = 1 := by
  unfold R.inv; simp only [ha, ↓reduceDIte]
  exact Classical.choose_spec (R.exists_inv_of_ne_zero ha)

theorem R.inv_mul {a : R} (ha : a ≠ 0) : R.inv a * a = 1 := by
  rw [R.mul_comm]; exact R.mul_inv ha

theorem R.zero_lt_one : (0 : R) < 1 := by
  refine ⟨fun k => ⟨0, fun _ _ => ?_⟩, fun h01 => ?_⟩
  · show (0 : Q) ≤ 1 + Q.invNat (k + 1) (by omega)
    have h1 : (0 : Q) ≤ 1 := by show QRep.le ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; unfold QRep.le; dsimp only; omega
    have h2 := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (k + 1) (by omega))).1
    have t := Q.add_le_add h1 h2; rw [Q.zero_add] at t; exact t
  · have heq : RCauchy.equiv (RCauchy.const 0) (RCauchy.const 1) := Quotient.exact h01
    rcases heq 1 with ⟨N, hN⟩
    have h := hN N (Nat.le_refl N)
    dsimp only [RCauchy.const] at h
    have h1 : Q.abs ((0 : Q) - 1) = 1 := by
      have : (0 : Q) - 1 = -1 := by change (0 : Q) + -1 = -1; rw [Q.zero_add]
      rw [this, Q.abs_neg, Q.abs_eq_self (by show QRep.le ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩; unfold QRep.le; dsimp only; omega)]
    rw [h1] at h
    have hlt : ¬((1 : Q) < Q.invNat 2 (by omega)) := by
      show ¬QRep.lt ⟨1, 1, by omega⟩ ⟨1, 2, by omega⟩
      unfold QRep.lt; dsimp only; omega
    exact hlt h

theorem R.mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨R.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  have hb0 : b ≠ 0 := fun h => hb.2 h.symm
  have h1 : (1 : R) = 0 := by
    calc (1 : R) = (a * R.inv a) * (b * R.inv b) := by rw [R.mul_inv ha0, R.mul_inv hb0, R.mul_one]
      _ = (a * b) * (R.inv a * R.inv b) := by
          rw [R.mul_assoc, ← R.mul_assoc (R.inv a) b, R.mul_comm (R.inv a) b, R.mul_assoc b (R.inv a), ← R.mul_assoc]
      _ = 0 * (R.inv a * R.inv b) := by rw [← h0]
      _ = 0 := R.zero_mul _
  exact R.zero_lt_one.2 h1.symm

theorem R.inv_pos {a : R} (ha : 0 < a) : 0 < R.inv a := by
  rcases R.le_total 0 (R.inv a) with h | h
  · refine ⟨h, fun h0 => ?_⟩
    have := R.mul_inv (fun h' => ha.2 h'.symm)
    rw [← h0, R.mul_zero] at this
    exact R.zero_lt_one.2 this
  · exfalso
    have hneg : 0 ≤ -R.inv a := by have t := R.neg_le_neg h; rw [R.neg_zero] at t; exact t
    have hprod := R.mul_nonneg ha.1 hneg
    rw [R.mul_neg, R.mul_inv (fun h' => ha.2 h'.symm)] at hprod
    have h1 := R.add_le_add_left hprod 1
    rw [R.add_zero, R.add_neg] at h1
    exact (R.lt_iff_le_not_le.mp R.zero_lt_one).2 h1

theorem R.mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hd : 0 < b - a := by
    have t := R.add_lt_add_left h (-a)
    rw [R.neg_add_cancel, R.add_comm (-a) b] at t; exact t
  have hp := R.mul_pos hc hd
  rw [R.mul_sub] at hp
  have t := R.add_lt_add_left hp (c * a)
  rw [R.add_zero, R.add_comm (c * a), R.sub_add_cancel] at t; exact t

theorem R.mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_lt_mul_of_pos_left h hc

theorem R.div_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * R.inv b) * b = a; rw [R.mul_assoc, R.inv_mul hb, R.mul_one]

theorem R.mul_div_cancel {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * R.inv b = a; rw [R.mul_assoc, R.mul_inv hb, R.mul_one]

theorem R.le_of_mul_le_mul_left {a b c : R} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := R.mul_le_mul_of_nonneg_left h (R.inv_pos hc).1
  rw [← R.mul_assoc, ← R.mul_assoc, R.inv_mul (fun h0 => hc.2 h0.symm), R.one_mul, R.one_mul] at h1
  exact h1

-- abs and max on R
noncomputable def R.abs (a : R) : R :=
  if a ≥ 0 then a else -a

noncomputable def R.max (a b : R) : R :=
  if a ≤ b then b else a

theorem R.abs_nonneg (a : R) : 0 ≤ R.abs a := by
  unfold R.abs; split
  · assumption
  · next h =>
    have hlt : a < 0 := R.not_le.mp h
    have t := R.neg_le_neg hlt.1; rw [R.neg_zero] at t; exact t

theorem R.abs_eq_self {a : R} (h : 0 ≤ a) : R.abs a = a := by
  unfold R.abs; simp only [h, ↓reduceIte]

theorem R.abs_eq_neg {a : R} (h : a ≤ 0) : R.abs a = -a := by
  unfold R.abs; split
  · next hge =>
    have h0 : a = 0 := R.le_antisymm h hge
    rw [h0, R.neg_zero]
  · rfl

theorem R.abs_neg (a : R) : R.abs (-a) = R.abs a := by
  rcases R.le_total 0 a with h | h
  · have hna : -a ≤ 0 := by have t := R.neg_le_neg h; rw [R.neg_zero] at t; exact t
    rw [R.abs_eq_self h, R.abs_eq_neg hna, R.neg_neg]
  · have hna : 0 ≤ -a := by have t := R.neg_le_neg h; rw [R.neg_zero] at t; exact t
    rw [R.abs_eq_neg h, R.abs_eq_self hna]

theorem R.le_abs (a : R) : a ≤ R.abs a := by
  rcases R.le_total 0 a with h | h
  · rw [R.abs_eq_self h]; exact R.le_refl a
  · rw [R.abs_eq_neg h]; exact R.le_trans h (by have t := R.neg_le_neg h; rw [R.neg_zero] at t; exact t)

theorem R.neg_le_abs (a : R) : -a ≤ R.abs a := by
  rw [← R.abs_neg]; exact R.le_abs (-a)

theorem R.abs_le {a b : R} : R.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, R.le_trans (R.le_abs a) h⟩
    have t := R.neg_le_neg (R.le_trans (R.neg_le_abs a) h); rw [R.neg_neg] at t; exact t
  · intro ⟨h1, h2⟩
    rcases R.le_total 0 a with ha | ha
    · rw [R.abs_eq_self ha]; exact h2
    · rw [R.abs_eq_neg ha]; have t := R.neg_le_neg h1; rw [R.neg_neg] at t; exact t

theorem R.abs_add (a b : R) : R.abs (a + b) ≤ R.abs a + R.abs b := by
  rw [R.abs_le]
  constructor
  · have h1 := R.neg_le_neg (R.neg_le_abs a); rw [R.neg_neg] at h1
    have h2 := R.neg_le_neg (R.neg_le_abs b); rw [R.neg_neg] at h2
    rw [R.neg_add]; exact R.add_le_add h1 h2
  · exact R.add_le_add (R.le_abs a) (R.le_abs b)

theorem R.abs_mul (a b : R) : R.abs (a * b) = R.abs a * R.abs b := by
  rcases R.le_total 0 a with ha | ha <;> rcases R.le_total 0 b with hb | hb
  · rw [R.abs_eq_self ha, R.abs_eq_self hb, R.abs_eq_self (R.mul_nonneg ha hb)]
  · have hnb : 0 ≤ -b := by have t := R.neg_le_neg hb; rw [R.neg_zero] at t; exact t
    have hab : a * b ≤ 0 := by
      have t := R.neg_le_neg (R.mul_nonneg ha hnb); rw [R.mul_neg, R.neg_neg, R.neg_zero] at t; exact t
    rw [R.abs_eq_self ha, R.abs_eq_neg hb, R.abs_eq_neg hab, R.mul_neg]
  · have hna : 0 ≤ -a := by have t := R.neg_le_neg ha; rw [R.neg_zero] at t; exact t
    have hab : a * b ≤ 0 := by
      have t := R.neg_le_neg (R.mul_nonneg hna hb); rw [R.neg_mul, R.neg_neg, R.neg_zero] at t; exact t
    rw [R.abs_eq_neg ha, R.abs_eq_self hb, R.abs_eq_neg hab, R.neg_mul]
  · have hna : 0 ≤ -a := by have t := R.neg_le_neg ha; rw [R.neg_zero] at t; exact t
    have hnb : 0 ≤ -b := by have t := R.neg_le_neg hb; rw [R.neg_zero] at t; exact t
    have heq : (-a) * (-b) = a * b := by rw [R.neg_mul, R.mul_neg, R.neg_neg]
    have hab : 0 ≤ a * b := by rw [← heq]; exact R.mul_nonneg hna hnb
    rw [R.abs_eq_neg ha, R.abs_eq_neg hb, R.abs_eq_self hab, heq]

theorem R.abs_zero : R.abs 0 = 0 := R.abs_eq_self (R.le_refl 0)
theorem R.abs_sub_comm (a b : R) : R.abs (a - b) = R.abs (b - a) := by
  rw [← R.abs_neg]; congr 1
  rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]

theorem R.abs_sub_triangle (a b c : R) : R.abs (a - c) ≤ R.abs (a - b) + R.abs (b - c) := by
  have heq : a - c = (a - b) + (b - c) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
        ← R.add_assoc (-b) b, R.neg_add_cancel, R.zero_add]
  rw [heq]; exact R.abs_add _ _

theorem R.abs_eq_zero {a : R} : R.abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := R.le_abs a; rw [h] at h1
    have h2 := R.neg_le_abs a; rw [h] at h2
    have h3 := R.neg_le_neg h2; rw [R.neg_neg, R.neg_zero] at h3
    exact R.le_antisymm h1 h3
  · intro h; rw [h, R.abs_zero]

theorem R.ofQ_add (p q : Q) : R.ofQ (p + q) = R.ofQ p + R.ofQ q :=
  Quotient.sound (show RCauchy.equiv _ _ from fun k => ⟨0, fun _ _ => by
    show Q.abs ((p + q) - (p + q)) < Q.invNat (k + 1) (by omega)
    rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.ofQ_mul (p q : Q) : R.ofQ (p * q) = R.ofQ p * R.ofQ q :=
  Quotient.sound (show RCauchy.equiv _ _ from fun k => ⟨0, fun _ _ => by
    show Q.abs ((p * q) - (p * q)) < Q.invNat (k + 1) (by omega)
    rw [Q.sub_self, Q.abs_eq_self (Q.le_refl 0)]; exact Q.invNat_pos (k + 1) (by omega)⟩)

theorem R.ofQ_le {p q : Q} : R.ofQ p ≤ R.ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    exact Q.le_of_forall_add_invNat fun k => by
      rcases h k with ⟨N, hN⟩; exact hN N (Nat.le_refl N)
  · intro h k
    refine ⟨0, fun _ _ => ?_⟩
    have hp := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (k + 1) (by omega))).1
    have t := Q.add_le_add_left hp q; rw [Q.add_zero] at t
    exact Q.le_trans h t

theorem R.ofQ_lt {p q : Q} : R.ofQ p < R.ofQ q ↔ p < q := by
  rw [R.lt_iff_le_not_le, Q.lt_iff_le_not_le, R.ofQ_le, R.ofQ_le]

theorem R.ofQ_sub (p q : Q) : R.ofQ (p - q) = R.ofQ p - R.ofQ q := by
  have h := R.ofQ_add (p - q) q
  rw [Q.sub_add_cancel] at h
  have t := congrArg (fun z => z - R.ofQ q) h
  rw [R.add_sub_cancel] at t; exact t.symm

theorem R.ofQ_abs (p : Q) : R.ofQ (Q.abs p) = R.abs (R.ofQ p) := by
  rcases Q.le_total 0 p with h | h
  · rw [Q.abs_eq_self h, R.abs_eq_self (R.ofQ_le.mpr h)]
  · have hnp : 0 ≤ -p := by have t := Q.neg_le_neg h; rw [Q.neg_zero] at t; exact t
    rw [← Q.abs_neg, Q.abs_eq_self hnp, R.abs_eq_neg (R.ofQ_le.mpr h)]
    have h0 : R.ofQ (-p) + R.ofQ p = 0 := by rw [← R.ofQ_add, Q.add_comm, Q.add_neg]; rfl
    have t := congrArg (fun z => z + -(R.ofQ p)) h0
    rw [R.add_assoc, R.add_neg, R.add_zero, R.zero_add] at t; exact t

-- Archimedean property and density of Q in R
theorem R.exists_nat_gt (x : R) : ∃ N : Nat, x < R.ofNat N := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a.bounded with ⟨B, _, hB⟩
    refine ⟨B + 1, ?_⟩
    let xa : R := Quotient.mk RSetoid a
    change xa < R.ofNat (B + 1)
    rw [R.lt_iff_le_not_le]
    constructor
    · intro k
      refine ⟨0, fun n _ => ?_⟩
      have h1 := Q.le_trans (Q.le_abs (a.seq n)) (hB n)
      have h2 := Q.ofNat_le_ofNat (by omega : B ≤ B + 1)
      have h3 : Q.ofNat (B + 1) ≤ Q.ofNat (B + 1) + Q.invNat (k + 1) (by omega) := by
        have hp := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (k + 1) (by omega))).1
        have t := Q.add_le_add_left hp (Q.ofNat (B + 1)); rw [Q.add_zero] at t; exact t
      exact Q.le_trans (Q.le_trans h1 h2) h3
    · intro hge
      rcases hge 1 with ⟨N, hN⟩
      have s1 := hN N (Nat.le_refl N)
      have s2 := Q.le_trans (Q.le_abs (a.seq N)) (hB N)
      have s3 := Q.le_trans s1 (Q.add_le_add s2 (Q.le_refl _))
      have hlt : Q.ofNat B + Q.invNat 2 (by omega) < Q.ofNat (B + 1) := by
        show QRep.lt (QRep.add ⟨(B : Int), 1, by omega⟩ ⟨1, 2, by omega⟩) ⟨((B + 1 : Nat) : Int), 1, by omega⟩
        unfold QRep.lt QRep.add; dsimp only; omega
      exact (Q.lt_iff_le_not_le _ _ |>.mp hlt).2 s3

theorem R.exists_ofQ_approx (x : R) (k : Nat) :
    ∃ q : Q, R.abs (x - R.ofQ q) < R.ofQ (Q.invNat (k + 1) (by omega)) := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases a.cauchy (2 * k + 1) with ⟨N, hN⟩
    refine ⟨a.seq N, ?_⟩
    let xa : R := Quotient.mk RSetoid a
    change R.abs (xa - R.ofQ (a.seq N)) < R.ofQ (Q.invNat (k + 1) (by omega))
    have hle : R.abs (xa - R.ofQ (a.seq N)) ≤
        R.ofQ (Q.invNat (2 * k + 2) (by omega)) := by
      rw [R.abs_le]
      constructor
      · intro j
        refine ⟨N, fun n hn => ?_⟩
        have hd := (Q.abs_le.mp (Q.lt_iff_le_not_le _ _ |>.mp (hN n N hn (Nat.le_refl N))).1).1
        show -Q.invNat (2 * k + 2) (by omega) ≤ (a.seq n - a.seq N) + Q.invNat (j + 1) (by omega)
        have hp := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (j + 1) (by omega))).1
        have t := Q.add_le_add_left hp (a.seq n - a.seq N); rw [Q.add_zero] at t
        exact Q.le_trans hd t
      · intro j
        refine ⟨N, fun n hn => ?_⟩
        have hd := (Q.abs_le.mp (Q.lt_iff_le_not_le _ _ |>.mp (hN n N hn (Nat.le_refl N))).1).2
        show a.seq n - a.seq N ≤ Q.invNat (2 * k + 2) (by omega) + Q.invNat (j + 1) (by omega)
        have hp := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (j + 1) (by omega))).1
        have t := Q.add_le_add_left hp (Q.invNat (2 * k + 2) (by omega)); rw [Q.add_zero] at t
        exact Q.le_trans hd t
    have hlt : R.ofQ (Q.invNat (2 * k + 2) (by omega)) < R.ofQ (Q.invNat (k + 1) (by omega)) := by
      rw [R.ofQ_lt]
      show QRep.lt ⟨1, 2 * k + 2, by omega⟩ ⟨1, k + 1, by omega⟩
      unfold QRep.lt; dsimp only; omega
    exact R.lt_of_le_of_lt hle hlt

theorem R.exists_invNat_lt {ε : R} (hε : 0 < ε) :
    ∃ k : Nat, R.ofQ (Q.invNat (k + 1) (by omega)) < ε := by
  rcases R.exists_nat_gt (R.inv ε) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  have h1 : R.ofQ (Q.invNat (N + 1) (by omega)) * R.ofNat (N + 1) = 1 := by
    rw [R.ofNat, ← R.ofQ_mul, Q.mul_comm, Q.ofNat_mul_invNat (N + 1) (by omega)]; rfl
  have hN1 : R.inv ε < R.ofNat (N + 1) := by
    have hlt : R.ofNat N < R.ofNat (N + 1) := by
      rw [R.ofNat, R.ofNat, R.ofQ_lt]
      show QRep.lt ⟨(N : Int), 1, by omega⟩ ⟨((N + 1 : Nat) : Int), 1, by omega⟩
      unfold QRep.lt; dsimp only; omega
    exact R.lt_trans hN hlt
  have hpos : 0 < R.ofQ (Q.invNat (N + 1) (by omega)) := by
    change R.ofQ 0 < _; rw [R.ofQ_lt]; exact Q.invNat_pos (N + 1) (by omega)
  have hm := R.mul_lt_mul_of_pos_left hN1 hpos
  rw [h1] at hm
  have hm2 := R.mul_lt_mul_of_pos_right hm hε
  rw [R.mul_assoc, R.inv_mul (fun h0 => hε.2 h0.symm), R.mul_one, R.one_mul] at hm2
  exact hm2

theorem R.le_of_forall_pos_le_add {a b : R} (h : ∀ ε : R, 0 < ε → a ≤ b + ε) : a ≤ b :=
  Classical.byContradiction fun hna => by
    have hba : b < a := R.not_le.mp hna
    have hd : 0 < a - b := by
      have t := R.add_lt_add_left hba (-b)
      rw [R.neg_add_cancel, R.add_comm (-b) a] at t; exact t
    have h2pos : (0 : R) < 2 := by
      change R.ofQ 0 < R.ofQ (Q.ofNat 2); rw [R.ofQ_lt]; exact Q.ofNat_pos 2 (by omega)
    have hhalf : 0 < (a - b) / 2 := R.mul_pos hd (R.inv_pos h2pos)
    have hle := h ((a - b) / 2) hhalf
    have hsum : (a - b) / 2 + (a - b) / 2 = a - b := by
      change (a - b) * R.inv 2 + (a - b) * R.inv 2 = a - b
      rw [← R.left_distrib]
      have h2eq : (R.inv 2 + R.inv 2) = 1 := by
        have h1 : (2 : R) = 1 + 1 := by
          change R.ofQ (Q.ofNat 2) = R.ofQ 1 + R.ofQ 1
          rw [← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (show QRep.equiv _ _ by unfold QRep.equiv QRep.add; dsimp only; omega))
        have h3 : (1 + 1) * R.inv 2 = 1 := by rw [← h1]; exact R.mul_inv (fun h0 => h2pos.2 h0.symm)
        rw [R.right_distrib, R.one_mul] at h3; exact h3
      rw [h2eq, R.mul_one]
    have hlt : b + (a - b) / 2 < a := by
      have t := R.add_lt_add_left hhalf (b + (a - b) / 2)
      rw [R.add_zero, R.add_assoc, hsum, R.add_comm b (a - b), R.sub_add_cancel] at t; exact t
    exact (R.lt_iff_le_not_le.mp hlt).2 hle

-- Completeness: every Cauchy sequence in R converges
def IsCauchyR (x : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → R.abs (x m - x n) < ε

def TendstoR (x : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs (x n - L) < ε

theorem R.cauchy_converges {x : Nat → R} (hx : IsCauchyR x) : ∃ L : R, TendstoR x L := by
  let q : Nat → Q := fun n => Classical.choose (R.exists_ofQ_approx (x n) n)
  have hq : ∀ n : Nat, R.abs (x n - R.ofQ (q n)) < R.ofQ (Q.invNat (n + 1) (by omega)) :=
    fun n => Classical.choose_spec (R.exists_ofQ_approx (x n) n)
  have hqc : ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      Q.abs (q m - q n) < Q.invNat (k + 1) (by omega) := fun k => by
    have h3pos : (0 : R) < R.ofQ (Q.invNat (3 * k + 3) (by omega)) := by
      change R.ofQ 0 < _; rw [R.ofQ_lt]; exact Q.invNat_pos _ (by omega)
    rcases hx _ h3pos with ⟨N1, hN1⟩
    refine ⟨Nat.max N1 (3 * k + 3), fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : 3 * k + 3 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : 3 * k + 3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    rw [← R.ofQ_lt, R.ofQ_abs, R.ofQ_sub]
    have t1 := R.abs_sub_triangle (R.ofQ (q m)) (x m) (R.ofQ (q n))
    have t2 := R.abs_sub_triangle (x m) (x n) (R.ofQ (q n))
    have htri := R.le_trans t1 (R.add_le_add (R.le_refl _) t2)
    have s1 : R.abs (R.ofQ (q m) - x m) < R.ofQ (Q.invNat (3 * k + 3) (by omega)) := by
      rw [R.abs_sub_comm]
      exact R.lt_of_lt_of_le (hq m) (R.ofQ_le.mpr (Q.invNat_le (by omega) (by omega) (by omega)))
    have s2 := hN1 m n hm1 hn1
    have s3 : R.abs (x n - R.ofQ (q n)) < R.ofQ (Q.invNat (3 * k + 3) (by omega)) :=
      R.lt_of_lt_of_le (hq n) (R.ofQ_le.mpr (Q.invNat_le (by omega) (by omega) (by omega)))
    have hsum := R.add_lt_add s1 (R.add_lt_add s2 s3)
    rw [← R.ofQ_add, ← R.ofQ_add, ← Q.add_assoc, Q.invNat_three_sum k] at hsum
    exact R.lt_of_le_of_lt htri hsum
  let L : R := Quotient.mk RSetoid ⟨q, hqc⟩
  refine ⟨L, fun ε hε => ?_⟩
  rcases R.exists_invNat_lt hε with ⟨k, hk⟩
  rcases hqc (2 * k + 1) with ⟨N1, hN1⟩
  refine ⟨Nat.max N1 (2 * k + 2), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : 2 * k + 2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have h1 : R.abs (x n - R.ofQ (q n)) < R.ofQ (Q.invNat (2 * k + 2) (by omega)) :=
    R.lt_of_lt_of_le (hq n) (R.ofQ_le.mpr (Q.invNat_le (by omega) (by omega) (by omega)))
  have h2 : R.abs (R.ofQ (q n) - L) ≤ R.ofQ (Q.invNat (2 * k + 2) (by omega)) := by
    rw [R.abs_le]
    constructor
    · intro j
      refine ⟨N1, fun m hm => ?_⟩
      have hd := (Q.abs_le.mp (Q.lt_iff_le_not_le _ _ |>.mp (hN1 n m hn1 hm)).1).1
      show -Q.invNat (2 * k + 2) (by omega) ≤ (q n - q m) + Q.invNat (j + 1) (by omega)
      have hp := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (j + 1) (by omega))).1
      have t := Q.add_le_add_left hp (q n - q m); rw [Q.add_zero] at t
      exact Q.le_trans hd t
    · intro j
      refine ⟨N1, fun m hm => ?_⟩
      have hd := (Q.abs_le.mp (Q.lt_iff_le_not_le _ _ |>.mp (hN1 n m hn1 hm)).1).2
      show q n - q m ≤ Q.invNat (2 * k + 2) (by omega) + Q.invNat (j + 1) (by omega)
      have hp := (Q.lt_iff_le_not_le _ _ |>.mp (Q.invNat_pos (j + 1) (by omega))).1
      have t := Q.add_le_add_left hp (Q.invNat (2 * k + 2) (by omega)); rw [Q.add_zero] at t
      exact Q.le_trans hd t
  have hsum : R.abs (x n - R.ofQ (q n)) + R.abs (R.ofQ (q n) - L) < R.ofQ (Q.invNat (k + 1) (by omega)) := by
    have t := R.lt_of_lt_of_le (R.add_lt_add_left h1 (R.abs (R.ofQ (q n) - L)))
      (R.add_le_add h2 (R.le_refl _))
    rw [R.add_comm (R.abs (R.ofQ (q n) - L)), ← R.ofQ_add, Q.invNat_add_half k] at t; exact t
  exact R.lt_trans (R.lt_of_le_of_lt (R.abs_sub_triangle (x n) (R.ofQ (q n)) L) hsum) hk

-- Least Upper Bound property (Completeness of R via bisection)
def IsUpperBound (P : R → Prop) (M : R) : Prop :=
  ∀ x : R, P x → x ≤ M

def IsLub (P : R → Prop) (s : R) : Prop :=
  IsUpperBound P s ∧ ∀ M : R, IsUpperBound P M → s ≤ M

theorem R.exists_sup {P : R → Prop} (hne : ∃ x : R, P x) (hbdd : ∃ M : R, IsUpperBound P M) :
    ∃ s : R, IsLub P s := by
  rcases hne with ⟨x0, hx0⟩
  rcases hbdd with ⟨M0, hM0⟩
  let step : R × R → R × R := fun ab =>
    if IsUpperBound P ((ab.1 + ab.2) / 2) then (ab.1, (ab.1 + ab.2) / 2)
    else ((ab.1 + ab.2) / 2, ab.2)
  let seq : Nat → R × R := Nat.rec (x0 - 1, M0) (fun _ prev => step prev)
  have h2pos : (0 : R) < 2 := by
    change R.ofQ 0 < R.ofQ (Q.ofNat 2); rw [R.ofQ_lt]; exact Q.ofNat_pos 2 (by omega)
  have h2ne : (2 : R) ≠ 0 := fun h => h2pos.2 h.symm
  have h2_eq : (2 : R) = 1 + 1 := by
    change R.ofQ (Q.ofNat 2) = R.ofQ 1 + R.ofQ 1
    rw [← R.ofQ_add]
    exact congrArg R.ofQ (Quotient.sound (show QRep.equiv _ _ by unfold QRep.equiv QRep.add; dsimp only; omega))
  have hhalf_eq : ∀ u v : R, (u + v) / 2 + (u + v) / 2 = u + v := fun u v => by
    change (u + v) * R.inv 2 + (u + v) * R.inv 2 = u + v
    rw [← R.left_distrib]
    have h3 : R.inv 2 + R.inv 2 = 1 := by
      have t := R.mul_inv h2ne; rw [h2_eq, R.right_distrib, R.one_mul] at t; exact t
    rw [h3, R.mul_one]
  have hseq_succ : ∀ n : Nat, seq (n + 1) = step (seq n) := fun _ => rfl
  have h2_mul : ∀ x : R, 2 * x = x + x := fun x => by
    rw [h2_eq, R.right_distrib, R.one_mul]
  have h2_div : ∀ x : R, 2 * (x / 2) = x := fun x => by
    rw [R.mul_comm 2, R.div_mul_cancel h2ne]
  have hinv : ∀ n : Nat,
      (¬IsUpperBound P (seq n).1) ∧ IsUpperBound P (seq n).2 ∧ (seq n).1 ≤ (seq n).2 := by
    intro n
    induction n with
    | zero =>
      dsimp only [seq]
      refine ⟨fun hub => ?_, hM0, ?_⟩
      · have hle := hub x0 hx0
        have hlt : x0 - 1 < x0 := by
          have t := R.add_lt_add_left R.zero_lt_one (x0 - 1)
          rw [R.add_zero, R.sub_add_cancel] at t; exact t
        exact (R.lt_iff_le_not_le.mp hlt).2 hle
      · have hlt : x0 - 1 ≤ x0 := by
          have t := R.add_le_add_left R.zero_lt_one.1 (x0 - 1)
          rw [R.add_zero, R.sub_add_cancel] at t; exact t
        exact R.le_trans hlt (hM0 x0 hx0)
    | succ n ih =>
      rcases ih with ⟨hno, hub, hle⟩
      rw [hseq_succ n]
      dsimp only [step]
      split
      · next hm =>
        refine ⟨hno, hm, ?_⟩
        apply R.le_of_mul_le_mul_left h2pos
        rw [h2_mul, h2_div]; exact R.add_le_add_left hle (seq n).1
      · next hm =>
        dsimp only
        refine ⟨hm, hub, ?_⟩
        apply R.le_of_mul_le_mul_left h2pos
        rw [h2_div, h2_mul]; exact R.add_le_add hle (R.le_refl _)
  have hmono_l : ∀ n : Nat, (seq n).1 ≤ (seq (n + 1)).1 := fun n => by
    have hle := (hinv n).2.2
    rw [hseq_succ n]; dsimp only [step]
    split
    · exact R.le_refl _
    · apply R.le_of_mul_le_mul_left h2pos
      rw [h2_mul, h2_div]; exact R.add_le_add_left hle _
  have hmono_r : ∀ n : Nat, (seq (n + 1)).2 ≤ (seq n).2 := fun n => by
    have hle := (hinv n).2.2
    rw [hseq_succ n]; dsimp only [step]
    split
    · dsimp only; apply R.le_of_mul_le_mul_left h2pos
      rw [h2_div, h2_mul]; exact R.add_le_add hle (R.le_refl _)
    · exact R.le_refl _
  have hmono_l_le : ∀ m n : Nat, m ≤ n → (seq m).1 ≤ (seq n).1 := fun m n hmn => by
    induction hmn with
    | refl => exact R.le_refl _
    | step _ ih => exact R.le_trans ih (hmono_l _)
  have hmono_r_le : ∀ m n : Nat, m ≤ n → (seq n).2 ≤ (seq m).2 := fun m n hmn => by
    induction hmn with
    | refl => exact R.le_refl _
    | step _ ih => exact R.le_trans (hmono_r _) ih
  let D : R := M0 - (x0 - 1)
  have hgap : ∀ n : Nat, R.ofNat (Nat.pow 2 n) * ((seq n).2 - (seq n).1) = D := fun n => by
    induction n with
    | zero =>
      dsimp only [seq, Nat.pow]; exact R.one_mul D
    | succ n ih =>
      have hpow : R.ofNat (Nat.pow 2 (n + 1)) = R.ofNat (Nat.pow 2 n) * 2 := by
        change R.ofQ (Q.ofNat (Nat.pow 2 n * 2)) = R.ofQ (Q.ofNat (Nat.pow 2 n)) * R.ofQ (Q.ofNat 2)
        rw [← R.ofQ_mul]
        exact congrArg R.ofQ (Quotient.sound (show QRep.equiv _ _ by
          unfold QRep.equiv QRep.mul; dsimp only; simp only [Int.natCast_mul]; grind))
      have hstep_gap : 2 * ((seq (n + 1)).2 - (seq (n + 1)).1) = (seq n).2 - (seq n).1 := by
        rw [hseq_succ n]; dsimp only [step]
        split
        · rw [R.mul_sub, h2_div, h2_mul, R.sub_eq_add_neg, R.neg_add,
              R.add_comm ((seq n).1) ((seq n).2), R.add_assoc,
              ← R.add_assoc (seq n).1, R.add_neg, R.zero_add, ← R.sub_eq_add_neg]
        · dsimp only; rw [R.mul_sub, h2_div, h2_mul, R.sub_eq_add_neg, R.neg_add,
              R.add_assoc, ← R.add_assoc (seq n).2 (-((seq n).1)),
              R.add_comm (seq n).2 (-((seq n).1)), R.add_assoc (-((seq n).1)), R.add_neg, R.add_zero]
          rfl
      rw [hpow, R.mul_assoc, hstep_gap, ih]
  have hpow_ge : ∀ n : Nat, n < Nat.pow 2 n := fun n => by
    induction n with
    | zero => simp [Nat.pow]
    | succ n ih =>
      have : Nat.pow 2 (n + 1) = Nat.pow 2 n * 2 := rfl
      omega
  have hcauchy_r : IsCauchyR (fun n => (seq n).2) := fun ε hε => by
    rcases R.exists_nat_gt (D / ε) with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    have hdiff_le : R.abs ((seq m).2 - (seq n).2) ≤ (seq N).2 - (seq N).1 := by
      have hm1 : (seq N).1 ≤ (seq m).2 := R.le_trans (hmono_l_le N m hm) (hinv m).2.2
      have hm2 : (seq m).2 ≤ (seq N).2 := hmono_r_le N m hm
      have hn1 : (seq N).1 ≤ (seq n).2 := R.le_trans (hmono_l_le N n hn) (hinv n).2.2
      have hn2 : (seq n).2 ≤ (seq N).2 := hmono_r_le N n hn
      rw [R.abs_le]; constructor
      · have t := R.add_le_add hm1 (R.neg_le_neg hn2)
        have e : -((seq N).2 - (seq N).1) = (seq N).1 + -(seq N).2 := by
          rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
        rw [e]; exact t
      · exact R.add_le_add hm2 (R.neg_le_neg hn1)
    have hN_lt : (seq N).2 - (seq N).1 < ε := by
      have h2N : (0 : R) < R.ofNat (Nat.pow 2 N) := by
        change R.ofQ 0 < R.ofQ (Q.ofNat (Nat.pow 2 N)); rw [R.ofQ_lt]
        exact Q.ofNat_pos _ (by have := hpow_ge N; omega)
      have hNlt2N : R.ofNat N < R.ofNat (Nat.pow 2 N) := by
        change R.ofQ (Q.ofNat N) < R.ofQ (Q.ofNat (Nat.pow 2 N)); rw [R.ofQ_lt]
        show QRep.lt ⟨(N : Int), 1, by omega⟩ ⟨((Nat.pow 2 N : Nat) : Int), 1, by omega⟩
        unfold QRep.lt; dsimp only; have := hpow_ge N; omega
      have hDlt : D / ε < R.ofNat (Nat.pow 2 N) := R.lt_trans hN hNlt2N
      have hm1 := R.mul_lt_mul_of_pos_right hDlt hε
      rw [R.div_mul_cancel (fun h0 => hε.2 h0.symm), ← hgap N] at hm1
      exact Classical.byContradiction fun hge => by
        have hle : ε ≤ (seq N).2 - (seq N).1 := by
          rcases R.le_total ε ((seq N).2 - (seq N).1) with h | h
          · exact h
          · exact False.elim (hge ⟨h, fun heq => by rw [heq] at hm1; exact hm1.2 rfl⟩)
        have hm2 := R.mul_le_mul_of_nonneg_left hle h2N.1
        exact (R.lt_iff_le_not_le.mp hm1).2 hm2
    exact R.lt_of_le_of_lt hdiff_le hN_lt
  rcases R.cauchy_converges hcauchy_r with ⟨s, hs⟩
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    apply R.le_of_forall_pos_le_add; intro ε hε
    rcases hs ε hε with ⟨N, hN⟩
    have h1 : x ≤ (seq N).2 := (hinv N).2.1 x hx
    have h2 := (R.abs_le.mp (hN N (Nat.le_refl N)).1).2
    have h3 : (seq N).2 ≤ s + ε := by
      have t := R.add_le_add_left h2 s
      rw [R.add_comm s ((seq N).2 - s), R.sub_add_cancel] at t; exact t
    exact R.le_trans h1 h3
  · intro M hM
    apply R.le_of_forall_pos_le_add; intro ε hε
    have hhalf : 0 < ε / 2 := R.mul_pos hε (R.inv_pos h2pos)
    rcases hs (ε / 2) hhalf with ⟨N1, hN1⟩
    rcases R.exists_nat_gt (D / (ε / 2)) with ⟨N2, hN2⟩
    let N := Nat.max N1 N2
    have h1 : (seq N).1 ≤ M := by
      have hex : ∃ y : R, P y ∧ (seq N).1 < y := Classical.byContradiction fun hall =>
        (hinv N).1 fun y hy => Classical.byContradiction fun hlt => hall ⟨y, hy, R.not_le.mp hlt⟩
      rcases hex with ⟨y, hy, hylt⟩
      exact R.le_trans hylt.1 (hM y hy)
    have h2 : (seq N).2 - (seq N).1 ≤ ε / 2 := by
      have h2N : (0 : R) < R.ofNat (Nat.pow 2 N) := by
        change R.ofQ 0 < R.ofQ (Q.ofNat (Nat.pow 2 N)); rw [R.ofQ_lt]
        exact Q.ofNat_pos _ (by have := hpow_ge N; omega)
      have hN2le : R.ofNat N2 ≤ R.ofNat (Nat.pow 2 N) := by
        change R.ofQ (Q.ofNat N2) ≤ R.ofQ (Q.ofNat (Nat.pow 2 N)); rw [R.ofQ_le]
        exact Q.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_of_lt (hpow_ge N)))
      have hDlt := R.lt_of_lt_of_le hN2 hN2le
      have hm := R.mul_lt_mul_of_pos_right hDlt hhalf
      rw [R.div_mul_cancel (fun h0 => hhalf.2 h0.symm), ← hgap N] at hm
      exact R.le_of_mul_le_mul_left h2N hm.1
    have h3 : s ≤ (seq N).2 + ε / 2 := by
      have hd := (R.abs_le.mp (hN1 N (Nat.le_max_left _ _)).1).1
      have t := R.add_le_add_left (R.neg_le_neg hd) ((seq N).2)
      rw [R.neg_neg] at t
      have eq1 : (seq N).2 + -((seq N).2 - s) = s := by
        rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg, R.zero_add]
      rw [eq1] at t; exact t
    have h4 : (seq N).2 ≤ M + ε / 2 := by
      have t := R.add_le_add h1 h2
      rw [R.add_comm (seq N).1 ((seq N).2 - (seq N).1), R.sub_add_cancel] at t; exact t
    have hsum2 : ε / 2 + ε / 2 = ε := by
      have t := hhalf_eq ε 0; rw [R.add_zero] at t; exact t
    have h6 := R.le_trans h3 (R.add_le_add h4 (R.le_refl (ε / 2)))
    rw [R.add_assoc, hsum2] at h6; exact h6

/-! ## Section 3: Suprema, Series, Real Powers, Young, Holder, and Minkowski -/

noncomputable def R.sup (P : R → Prop) : R :=
  if h : (∃ x : R, P x) ∧ (∃ M : R, IsUpperBound P M) then
    Classical.choose (R.exists_sup h.1 h.2)
  else 0

theorem R.sup_isLub {P : R → Prop} (hne : ∃ x : R, P x) (hbdd : ∃ M : R, IsUpperBound P M) :
    IsLub P (R.sup P) := by
  unfold R.sup
  have h : (∃ x : R, P x) ∧ (∃ M : R, IsUpperBound P M) := ⟨hne, hbdd⟩
  simp only [h]
  exact Classical.choose_spec (R.exists_sup hne hbdd)

theorem R.le_sup {P : R → Prop} {x : R} (hx : P x) (hbdd : ∃ M : R, IsUpperBound P M) :
    x ≤ R.sup P :=
  (R.sup_isLub ⟨x, hx⟩ hbdd).1 x hx

theorem R.sup_le {P : R → Prop} {M : R} (hne : ∃ x : R, P x) (hM : IsUpperBound P M) :
    R.sup P ≤ M :=
  (R.sup_isLub hne ⟨M, hM⟩).2 M hM

theorem R.div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  R.mul_pos ha (R.inv_pos hb)

theorem R.div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  R.mul_nonneg ha (R.inv_pos hb).1

theorem R.div_le_div_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  R.mul_le_mul_of_nonneg_right h (R.inv_pos hc).1

theorem R.div_self {a : R} (ha : a ≠ 0) : a / a = 1 := R.mul_inv ha

theorem R.ofNat_add (m n : Nat) : R.ofNat (m + n) = R.ofNat m + R.ofNat n := by
  change R.ofQ (Q.ofNat (m + n)) = R.ofQ (Q.ofNat m) + R.ofQ (Q.ofNat n)
  rw [← R.ofQ_add]
  exact congrArg R.ofQ (Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.add; dsimp only; omega))

theorem R.ofNat_mul (m n : Nat) : R.ofNat (m * n) = R.ofNat m * R.ofNat n := by
  change R.ofQ (Q.ofNat (m * n)) = R.ofQ (Q.ofNat m) * R.ofQ (Q.ofNat n)
  rw [← R.ofQ_mul]
  exact congrArg R.ofQ (Quotient.sound (show QRep.equiv _ _ by
    unfold QRep.equiv QRep.mul; dsimp only; simp only [Int.natCast_mul]; grind))

theorem R.ofNat_nonneg (n : Nat) : (0 : R) ≤ R.ofNat n := by
  change R.ofQ 0 ≤ R.ofQ (Q.ofNat n); rw [R.ofQ_le]; exact Q.ofNat_nonneg n

theorem R.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < R.ofNat n := by
  change R.ofQ 0 < R.ofQ (Q.ofNat n); rw [R.ofQ_lt]; exact Q.ofNat_pos n hn

theorem R.ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : R.ofNat m ≤ R.ofNat n := by
  change R.ofQ (Q.ofNat m) ≤ R.ofQ (Q.ofNat n); rw [R.ofQ_le]; exact Q.ofNat_le_ofNat h

theorem R.sub_nonneg {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have t := R.add_le_add_left h b
    rw [R.add_zero, R.add_comm b (a - b), R.sub_add_cancel] at t; exact t
  · intro h
    have t := R.add_le_add_left h (-b)
    rw [R.neg_add_cancel, R.add_comm (-b) a] at t; exact t

theorem R.sub_pos {a b : R} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have t := R.add_lt_add_left h b
    rw [R.add_zero, R.add_comm b (a - b), R.sub_add_cancel] at t; exact t
  · intro h
    have t := R.add_lt_add_left h (-b)
    rw [R.neg_add_cancel, R.add_comm (-b) a] at t; exact t

theorem R.le_of_mul_le_mul_right {a b c : R} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rw [R.mul_comm a c, R.mul_comm b c] at h; exact R.le_of_mul_le_mul_left hc h

theorem R.lt_of_mul_lt_mul_left {a b c : R} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  have h1 := R.mul_lt_mul_of_pos_left h (R.inv_pos hc)
  rw [← R.mul_assoc, ← R.mul_assoc, R.inv_mul (fun h0 => hc.2 h0.symm), R.one_mul, R.one_mul] at h1
  exact h1

theorem R.inv_le_inv {a b : R} (ha : 0 < a) (h : a ≤ b) : R.inv b ≤ R.inv a := by
  have hb : 0 < b := R.lt_of_lt_of_le ha h
  apply R.le_of_mul_le_mul_left hb
  rw [R.mul_inv (fun h0 => hb.2 h0.symm)]
  have h1 := R.mul_le_mul_of_nonneg_right h (R.inv_pos ha).1
  rw [R.mul_inv (fun h0 => ha.2 h0.symm)] at h1
  exact h1

theorem R.inv_mul_inv {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : R.inv (a * b) = R.inv a * R.inv b := by
  have hab : a * b ≠ 0 := fun h0 => by
    have h1 := congrArg (fun z => R.inv a * z) h0
    rw [← R.mul_assoc, R.inv_mul ha, R.one_mul, R.mul_zero] at h1; exact hb h1
  have h1 : (a * b) * R.inv (a * b) = (a * b) * (R.inv a * R.inv b) := by
    rw [R.mul_inv hab, R.mul_assoc a b, ← R.mul_assoc b (R.inv a), R.mul_comm b (R.inv a),
        R.mul_assoc (R.inv a) b, R.mul_inv hb, R.mul_one, R.mul_inv ha]
  have h2 := congrArg (fun z => R.inv (a * b) * z) h1
  rw [← R.mul_assoc (R.inv (a * b)) (a * b), ← R.mul_assoc (R.inv (a * b)) (a * b),
      R.inv_mul hab, R.one_mul, R.one_mul] at h2
  exact h2

theorem R.inv_inv {a : R} (ha : a ≠ 0) : R.inv (R.inv a) = a := by
  have hia : R.inv a ≠ 0 := fun h0 => by
    have h1 := R.mul_inv ha; rw [h0, R.mul_zero] at h1; exact R.zero_lt_one.2 h1
  have h1 : R.inv a * R.inv (R.inv a) = R.inv a * a := by rw [R.mul_inv hia, R.inv_mul ha]
  have h2 := congrArg (fun z => a * z) h1
  rw [← R.mul_assoc, ← R.mul_assoc, R.mul_inv ha, R.one_mul, R.one_mul] at h2
  exact h2

-- Finite sums and infinite series in R
def finSum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_add (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, R.add_zero]
  | succ n ih =>
    simp only [finSum, ih]
    rw [R.add_assoc, ← R.add_assoc (finSum n g) (f n), R.add_comm (finSum n g) (f n),
        R.add_assoc (f n) (finSum n g), ← R.add_assoc]

theorem finSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum, R.mul_zero]
  | succ n ih => simp only [finSum, ih, R.left_distrib]

theorem finSum_le {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih =>
    exact R.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem finSum_nonneg {n : Nat} {f : Nat → R} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h n (by omega)
    have t := R.add_le_add h1 h2; rw [R.add_zero] at t; exact t

theorem finSum_mono {f : Nat → R} (hf : ∀ i, 0 ≤ f i) {m n : Nat} (hmn : m ≤ n) :
    finSum m f ≤ finSum n f := by
  induction hmn with
  | refl => exact R.le_refl _
  | @step k _ ih =>
    have t := R.add_le_add_left (hf k) (finSum k f)
    rw [R.add_zero] at t; exact R.le_trans ih t

theorem finSum_abs_le (n : Nat) (f : Nat → R) :
    R.abs (finSum n f) ≤ finSum n (fun i => R.abs (f i)) := by
  induction n with
  | zero => simp [finSum, R.abs_zero]; exact R.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact R.le_trans (R.abs_add _ _) (R.add_le_add ih (R.le_refl _))

def HasSumR (f : Nat → R) (s : R) : Prop :=
  TendstoR (fun n => finSum n f) s

def SummableR (f : Nat → R) : Prop :=
  ∃ s : R, HasSumR f s

noncomputable def tsumR (f : Nat → R) : R :=
  if h : SummableR f then Classical.choose h else 0

theorem HasSumR.unique {f : Nat → R} {s₁ s₂ : R} (h1 : HasSumR f s₁) (h2 : HasSumR f s₂) :
    s₁ = s₂ := by
  have hle : ∀ a b : R, HasSumR f a → HasSumR f b → a ≤ b := fun a b ha hb => by
    apply R.le_of_forall_pos_le_add; intro ε hε
    have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
    have hhalf : 0 < ε / 2 := R.div_pos hε h2pos
    rcases ha (ε / 2) hhalf with ⟨N1, hN1⟩
    rcases hb (ε / 2) hhalf with ⟨N2, hN2⟩
    let N := Nat.max N1 N2
    have d1 := hN1 N (Nat.le_max_left _ _)
    have d2 := hN2 N (Nat.le_max_right _ _)
    have htri := R.abs_sub_triangle a (finSum N f) b
    rw [R.abs_sub_comm a (finSum N f)] at htri
    have hsum := R.add_lt_add d1 d2
    have h2half : ε / 2 + ε / 2 = ε := by
      change ε * R.inv 2 + ε * R.inv 2 = ε
      rw [← R.left_distrib]
      have h2eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
      have h3 : R.inv 2 + R.inv 2 = 1 := by
        have t := R.mul_inv (fun h0 => h2pos.2 h0.symm); rw [h2eq, R.right_distrib, R.one_mul] at t; exact t
      rw [h3, R.mul_one]
    rw [h2half] at hsum
    have hab : R.abs (a - b) ≤ ε := (R.lt_of_le_of_lt htri hsum).1
    have hle' := (R.abs_le.mp hab).2
    have t := R.add_le_add_left hle' b
    rw [R.add_comm b (a - b), R.sub_add_cancel] at t; exact t
  exact R.le_antisymm (hle s₁ s₂ h1 h2) (hle s₂ s₁ h2 h1)

theorem HasSumR.tsum_eq {f : Nat → R} {s : R} (h : HasSumR f s) : tsumR f = s := by
  unfold tsumR
  have hs : SummableR f := ⟨s, h⟩
  simp only [hs, ↓reduceDIte]
  exact HasSumR.unique (Classical.choose_spec hs) h

theorem SummableR.hasSum {f : Nat → R} (h : SummableR f) : HasSumR f (tsumR f) := by
  rcases h with ⟨s, hs⟩
  rw [hs.tsum_eq]; exact hs

theorem summableR_of_nonneg_bounded {f : Nat → R} (hf : ∀ n, 0 ≤ f n)
    {M : R} (hM : ∀ n, finSum n f ≤ M) :
    HasSumR f (R.sup (fun x => ∃ n : Nat, x = finSum n f)) := by
  let P : R → Prop := fun x => ∃ n : Nat, x = finSum n f
  have hne : ∃ x : R, P x := ⟨0, 0, rfl⟩
  have hbdd : ∃ B : R, IsUpperBound P B := ⟨M, fun x ⟨n, hn⟩ => hn ▸ hM n⟩
  have hlub := R.sup_isLub hne hbdd
  intro ε hε
  have hnot : ¬IsUpperBound P (R.sup P - ε) := fun hub => by
    have hle := hlub.2 (R.sup P - ε) hub
    have hlt : R.sup P - ε < R.sup P := by
      have t := R.add_lt_add_left hε (R.sup P - ε)
      rw [R.add_zero, R.sub_add_cancel] at t; exact t
    exact (R.lt_iff_le_not_le.mp hlt).2 hle
  have hex : ∃ n : Nat, R.sup P - ε < finSum n f := Classical.byContradiction fun hall =>
    hnot fun x ⟨n, hn⟩ => hn ▸ Classical.byContradiction fun hlt => hall ⟨n, R.not_le.mp hlt⟩
  rcases hex with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h1 : finSum n f ≤ R.sup P := hlub.1 (finSum n f) ⟨n, rfl⟩
  have h2 : R.sup P - ε < finSum n f := R.lt_of_lt_of_le hN (finSum_mono hf hn)
  have hneg : finSum n f - R.sup P ≤ 0 := by
    have t := R.add_le_add_left h1 (-R.sup P)
    rw [R.neg_add_cancel, R.add_comm (-R.sup P)] at t; exact t
  rw [R.abs_eq_neg hneg]
  have heq : -(finSum n f - R.sup P) = R.sup P - finSum n f := by
    rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
  rw [heq]
  have t := R.add_lt_add_left h2 (ε - finSum n f)
  have e1 : (ε - finSum n f) + (R.sup P - ε) = R.sup P - finSum n f := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm ε (-finSum n f), R.add_assoc,
        ← R.add_assoc ε (R.sup P), R.add_comm ε (R.sup P), R.add_assoc (R.sup P),
        R.add_neg, R.add_zero, R.add_comm]; rfl
  have e2 : (ε - finSum n f) + finSum n f = ε := R.sub_add_cancel _ _
  rw [e1, e2] at t; exact t

theorem finSum_le_tsumR {f : Nat → R} (hf : ∀ n, 0 ≤ f n) (hs : SummableR f) (n : Nat) :
    finSum n f ≤ tsumR f := by
  have hsum := hs.hasSum
  apply R.le_of_forall_pos_le_add; intro ε hε
  rcases hsum ε hε with ⟨N, hN⟩
  let m := Nat.max n N
  have h1 : finSum n f ≤ finSum m f := finSum_mono hf (Nat.le_max_left _ _)
  have h2 := (R.abs_le.mp (hN m (Nat.le_max_right _ _)).1).2
  have h3 : finSum m f ≤ tsumR f + ε := by
    have t := R.add_le_add_left h2 (tsumR f)
    rw [R.add_comm (tsumR f), R.sub_add_cancel] at t; exact t
  exact R.le_trans h1 h3

theorem tsumR_le_of_finSum_le {f : Nat → R} {M : R} (hs : SummableR f) (hM : ∀ n, finSum n f ≤ M) :
    tsumR f ≤ M := by
  have hsum := hs.hasSum
  apply R.le_of_forall_pos_le_add; intro ε hε
  rcases hsum ε hε with ⟨N, hN⟩
  have h1 := (R.abs_le.mp (hN N (Nat.le_refl N)).1).1
  have h2 : tsumR f ≤ finSum N f + ε := by
    have t := R.add_le_add_left (R.neg_le_neg h1) (finSum N f)
    rw [R.neg_neg] at t
    have eq1 : finSum N f + -(finSum N f - tsumR f) = tsumR f := by
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg, R.zero_add]
    rw [eq1] at t; exact t
  exact R.le_trans h2 (R.add_le_add (hM N) (R.le_refl ε))

theorem HasSumR.add {f g : Nat → R} {sf sg : R} (hf : HasSumR f sf) (hg : HasSumR g sg) :
    HasSumR (fun i => f i + g i) (sf + sg) := fun ε hε => by
  have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
  have hhalf : 0 < ε / 2 := R.div_pos hε h2pos
  rcases hf (ε / 2) hhalf with ⟨N1, hN1⟩
  rcases hg (ε / 2) hhalf with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  dsimp only
  rw [finSum_add]
  have heq : (finSum n f + finSum n g) - (sf + sg) = (finSum n f - sf) + (finSum n g - sg) := by
    rw [R.sub_eq_add_neg, R.neg_add, R.add_assoc, ← R.add_assoc (finSum n g) (-sf),
        R.add_comm (finSum n g) (-sf), R.add_assoc (-sf) (finSum n g), ← R.add_assoc,
        ← R.sub_eq_add_neg, ← R.sub_eq_add_neg]
  rw [heq]
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := R.add_lt_add h1 h2
  have h2half : ε / 2 + ε / 2 = ε := by
    change ε * R.inv 2 + ε * R.inv 2 = ε; rw [← R.left_distrib]
    have h2eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
    have h3 : R.inv 2 + R.inv 2 = 1 := by
      have t := R.mul_inv (fun h0 => h2pos.2 h0.symm); rw [h2eq, R.right_distrib, R.one_mul] at t; exact t
    rw [h3, R.mul_one]
  rw [h2half] at hsum
  exact R.lt_of_le_of_lt (R.abs_add _ _) hsum

theorem HasSumR.mul_left {f : Nat → R} {sf : R} (c : R) (hf : HasSumR f sf) :
    HasSumR (fun i => c * f i) (c * sf) := fun ε hε => by
  by_cases hc : c = 0
  · refine ⟨0, fun n _ => ?_⟩
    dsimp only
    rw [hc, finSum_mul_left, R.zero_mul, R.zero_mul, R.sub_self, R.abs_zero]; exact hε
  · have hcpos : 0 < R.abs c := ⟨R.abs_nonneg c, fun h0 => hc (R.abs_eq_zero.mp h0.symm)⟩
    rcases hf (ε / R.abs c) (R.div_pos hε hcpos) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [finSum_mul_left, ← R.mul_sub, R.abs_mul]
    have hm := R.mul_lt_mul_of_pos_left (hN n hn) hcpos
    rw [R.mul_comm (R.abs c) (ε / R.abs c), R.div_mul_cancel (fun h0 => hcpos.2 h0.symm)] at hm
    exact hm

-- Natural number powers and n-th roots
def powNat (x : R) : Nat → R
  | 0 => 1
  | n + 1 => powNat x n * x

theorem powNat_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ powNat x n := by
  induction n with
  | zero => exact R.zero_lt_one.1
  | succ n ih => exact R.mul_nonneg ih hx

theorem powNat_pos {x : R} (hx : 0 < x) (n : Nat) : 0 < powNat x n := by
  induction n with
  | zero => exact R.zero_lt_one
  | succ n ih => exact R.mul_pos ih hx

theorem powNat_zero {n : Nat} (hn : 0 < n) : powNat 0 n = 0 := by
  cases n with
  | zero => omega
  | succ n => exact R.mul_zero _

theorem powNat_one (n : Nat) : powNat 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powNat, ih, R.mul_one]

theorem powNat_mul (x y : R) (n : Nat) : powNat (x * y) n = powNat x n * powNat y n := by
  induction n with
  | zero => simp [powNat, R.mul_one]
  | succ n ih =>
    simp only [powNat, ih]
    rw [R.mul_assoc, ← R.mul_assoc (powNat y n) x y, R.mul_comm (powNat y n) x,
        R.mul_assoc x (powNat y n) y, ← R.mul_assoc]

theorem powNat_add (x : R) (m n : Nat) : powNat x (m + n) = powNat x m * powNat x n := by
  induction n with
  | zero => simp [powNat, R.mul_one]
  | succ n ih =>
    have : m + (n + 1) = (m + n) + 1 := by omega
    rw [this, powNat, ih, powNat, R.mul_assoc]

theorem powNat_mul_exp (x : R) (m n : Nat) : powNat (powNat x m) n = powNat x (m * n) := by
  induction n with
  | zero => simp [powNat]
  | succ n ih =>
    have hmn : m * (n + 1) = m * n + m := Nat.mul_succ m n
    rw [hmn, powNat_add (x := x), ← ih]; rfl

theorem powNat_mono {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : powNat x n ≤ powNat y n := by
  induction n with
  | zero => exact R.le_refl 1
  | succ n ih =>
    have hy : 0 ≤ y := R.le_trans hx hxy
    exact R.le_trans (R.mul_le_mul_of_nonneg_right ih hx)
      (R.mul_le_mul_of_nonneg_left hxy (powNat_nonneg hy n))

theorem powNat_strict_mono {x y : R} (hx : 0 ≤ x) (hxy : x < y) {n : Nat} (hn : 0 < n) :
    powNat x n < powNat y n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp only [powNat, R.one_mul]; exact hxy
    | succ k ih =>
      have hy : 0 < y := R.lt_of_le_of_lt hx hxy
      have h1 : powNat x (k + 1) * x ≤ powNat x (k + 1) * y :=
        R.mul_le_mul_of_nonneg_left hxy.1 (powNat_nonneg hx (k + 1))
      have h2 : powNat x (k + 1) * y < powNat y (k + 1) * y :=
        R.mul_lt_mul_of_pos_right (ih (by omega)) hy
      exact R.lt_of_le_of_lt h1 h2

-- Bernoulli's inequality: for t ≥ 0, (1 + t)^n ≥ 1 + n * t
theorem bernoulli_ge {t : R} (ht : 0 ≤ t) (n : Nat) :
    1 + R.ofNat n * t ≤ powNat (1 + t) n := by
  induction n with
  | zero =>
    have h0 : R.ofNat 0 = 0 := rfl
    rw [h0, R.zero_mul, R.add_zero]; exact R.le_refl 1
  | succ n ih =>
    have h1t : 0 ≤ 1 + t := by
      have t1 := R.add_le_add R.zero_lt_one.1 ht; rw [R.add_zero] at t1; exact t1
    have hmul := R.mul_le_mul_of_nonneg_right ih h1t
    have h1eq : R.ofNat 1 = 1 := rfl
    have hexp : (1 + R.ofNat n * t) * (1 + t) =
        (1 + R.ofNat (n + 1) * t) + R.ofNat n * (t * t) := by
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.one_mul, R.mul_one, R.one_mul,
          R.ofNat_add n 1, h1eq, R.right_distrib, R.one_mul, R.mul_assoc (R.ofNat n) t t,
          R.add_assoc 1 (R.ofNat n * t) (t + R.ofNat n * (t * t)),
          ← R.add_assoc (R.ofNat n * t) t (R.ofNat n * (t * t)),
          ← R.add_assoc 1 (R.ofNat n * t + t) (R.ofNat n * (t * t))]
    rw [hexp] at hmul
    have hsq : 0 ≤ R.ofNat n * (t * t) := R.mul_nonneg (R.ofNat_nonneg n) (R.mul_nonneg ht ht)
    have hle : 1 + R.ofNat (n + 1) * t ≤ (1 + R.ofNat (n + 1) * t) + R.ofNat n * (t * t) := by
      have t1 := R.add_le_add_left hsq (1 + R.ofNat (n + 1) * t); rw [R.add_zero] at t1; exact t1
    exact R.le_trans hle hmul

-- Upper bound for (1 + δ)^n when 0 ≤ δ ≤ 1: (1 + δ)^n ≤ 1 + (3^n) * δ
theorem powNat_one_add_le {δ : R} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : Nat) :
    powNat (1 + δ) n ≤ 1 + R.ofNat (Nat.pow 3 n) * δ := by
  induction n with
  | zero =>
    simp only [powNat, Nat.pow]
    have h1eq : R.ofNat 1 = 1 := rfl
    rw [h1eq, R.one_mul]
    have t := R.add_le_add_left h0 1; rw [R.add_zero] at t; exact t
  | succ n ih =>
    have h1d : 0 ≤ 1 + δ := by have t := R.add_le_add R.zero_lt_one.1 h0; rw [R.add_zero] at t; exact t
    have h1d2 : 1 + δ ≤ 2 := by
      have t := R.add_le_add (R.le_refl (1 : R)) h1
      have h2eq : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
      rw [h2eq] at t; exact t
    have hm := R.mul_le_mul_of_nonneg_right ih h1d
    have hexp : (1 + R.ofNat (Nat.pow 3 n) * δ) * (1 + δ) =
        1 + (R.ofNat (Nat.pow 3 n) * (1 + δ) + 1) * δ := by
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.one_mul, R.mul_one, R.one_mul,
          R.right_distrib, R.one_mul, R.left_distrib (R.ofNat (Nat.pow 3 n)), R.mul_one,
          R.right_distrib, R.mul_assoc (R.ofNat (Nat.pow 3 n)) δ δ,
          R.add_assoc 1 (R.ofNat (Nat.pow 3 n) * δ),
          R.add_comm δ (R.ofNat (Nat.pow 3 n) * (δ * δ)),
          ← R.add_assoc (R.ofNat (Nat.pow 3 n) * δ)]
    rw [hexp] at hm
    have hcoeff : R.ofNat (Nat.pow 3 n) * (1 + δ) + 1 ≤ R.ofNat (Nat.pow 3 (n + 1)) := by
      have s1 := R.mul_le_mul_of_nonneg_left h1d2 (R.ofNat_nonneg (Nat.pow 3 n))
      have s2 := R.add_le_add s1 (R.le_refl (1 : R))
      have h3n_pos : 1 ≤ Nat.pow 3 n := Nat.pow_pos (by omega : 0 < 3)
      have s3 : R.ofNat (Nat.pow 3 n) * 2 + 1 ≤ R.ofNat (Nat.pow 3 (n + 1)) := by
        have h2eq : R.ofNat (Nat.pow 3 n) * 2 + 1 = R.ofNat (Nat.pow 3 n * 2 + 1) := by
          rw [R.ofNat_add, R.ofNat_mul]; rfl
        rw [h2eq]
        apply R.ofNat_le_ofNat
        have h3n_succ : Nat.pow 3 (n + 1) = Nat.pow 3 n * 3 := rfl
        rw [h3n_succ]; omega
      exact R.le_trans s2 s3
    exact R.le_trans hm (R.add_le_add_left (R.mul_le_mul_of_nonneg_right hcoeff h0) 1)

-- n-th root via supremum (for n > 0 and x ≥ 0)
noncomputable def nthRoot (n : Nat) (x : R) : R :=
  if 0 < n ∧ 0 ≤ x then R.sup (fun y : R => 0 ≤ y ∧ powNat y n ≤ x) else 0

private theorem nthRoot_bdd {n : Nat} (hn : 0 < n) {x : R} (hx : 0 ≤ x) :
    IsUpperBound (fun y : R => 0 ≤ y ∧ powNat y n ≤ x) (x + 1) := by
  intro y ⟨hy0, hyn⟩
  rcases R.le_total y 1 with hy1 | hy1
  · have t := R.add_le_add hx hy1; rw [R.zero_add] at t; exact t
  · have hge : y ≤ powNat y n := by
      cases n with
      | zero => omega
      | succ k =>
        clear hn hyn
        induction k with
        | zero => simp only [powNat, R.one_mul]; exact R.le_refl y
        | succ k ih =>
          have h1 : powNat y (k + 1) * 1 ≤ powNat y (k + 1) * y :=
            R.mul_le_mul_of_nonneg_left hy1 (powNat_nonneg hy0 (k + 1))
          rw [R.mul_one] at h1; exact R.le_trans ih h1
    have t := R.add_le_add_left R.zero_lt_one.1 x; rw [R.add_zero] at t
    exact R.le_trans (R.le_trans hge hyn) t

theorem nthRoot_nonneg (n : Nat) (x : R) : 0 ≤ nthRoot n x := by
  unfold nthRoot
  split
  · next h =>
    exact R.le_sup ⟨R.le_refl 0, by rw [powNat_zero h.1]; exact h.2⟩ ⟨x + 1, nthRoot_bdd h.1 h.2⟩
  · exact R.le_refl 0

theorem powNat_nthRoot {n : Nat} (hn : 0 < n) {x : R} (hx : 0 ≤ x) :
    powNat (nthRoot n x) n = x := by
  let P : R → Prop := fun y => 0 ≤ y ∧ powNat y n ≤ x
  have hne : ∃ y : R, P y := ⟨0, R.le_refl 0, by rw [powNat_zero hn]; exact hx⟩
  have hbdd : ∃ M : R, IsUpperBound P M := ⟨x + 1, nthRoot_bdd hn hx⟩
  have hlub : IsLub P (nthRoot n x) := by
    unfold nthRoot; simp only [hn, hx, and_self, ↓reduceIte]; exact R.sup_isLub hne hbdd
  have hr0 : 0 ≤ nthRoot n x := hlub.1 0 ⟨R.le_refl 0, by rw [powNat_zero hn]; exact hx⟩
  by_cases hx0 : x = 0
  · subst hx0
    have hr_le : nthRoot n 0 ≤ 0 := hlub.2 0 fun y ⟨hy0, hyn⟩ =>
      Classical.byContradiction fun hpos => by
        have hlt : 0 < y := R.not_le.mp hpos
        exact (R.lt_iff_le_not_le.mp (powNat_pos hlt n)).2 hyn
    have hr_eq : nthRoot n 0 = 0 := R.le_antisymm hr_le hr0
    rw [hr_eq, powNat_zero hn]
  · have hxpos : 0 < x := ⟨hx, fun h => hx0 h.symm⟩
    have hrpos : 0 < nthRoot n x := by
      -- pick small δ > 0 with δ ≤ 1 and δ ≤ x, then δ^n ≤ δ ≤ x
      let δ : R := if x ≤ 1 then x else 1
      have hδpos : 0 < δ := by
        dsimp only [δ]; split; exact hxpos; exact R.zero_lt_one
      have hδ1 : δ ≤ 1 := by
        dsimp only [δ]; split; assumption; exact R.le_refl 1
      have hδx : δ ≤ x := by
        dsimp only [δ]; split; exact R.le_refl x; next h => exact (R.not_le.mp h).1
      have hδn : powNat δ n ≤ δ := by
        cases n with
        | zero => omega
        | succ k =>
          clear hn hne hbdd hlub hr0 hx0 hxpos hδx
          induction k with
          | zero => simp only [powNat, R.one_mul]; exact R.le_refl δ
          | succ k ih =>
            have h1 := R.mul_le_mul_of_nonneg_left hδ1 (powNat_nonneg hδpos.1 (k + 1))
            rw [R.mul_one] at h1; exact R.le_trans h1 ih
      exact R.lt_of_lt_of_le hδpos (hlub.1 δ ⟨hδpos.1, R.le_trans hδn hδx⟩)
    apply R.le_antisymm
    · -- show (nthRoot n x)^n ≤ x by contradiction
      exact Classical.byContradiction fun hgt => by
        have hlt : x < powNat (nthRoot n x) n := R.not_le.mp hgt
        -- choose ε ∈ (0, 1) so that ((nthRoot n x) / (1 + ε))^n > x, i.e., (1 + ε)^n < r^n / x
        let r := nthRoot n x
        have hratio : 1 < powNat r n / x := by
          apply R.lt_of_mul_lt_mul_left hxpos
          rw [R.mul_one, R.mul_comm x (powNat r n / x), R.div_mul_cancel hx0]; exact hlt
        have hgap : 0 < powNat r n / x - 1 := R.sub_pos.mpr hratio
        have h3n_pos : (0 : R) < R.ofNat (Nat.pow 3 n) := R.ofNat_pos (Nat.pow_pos (by omega : 0 < 3))
        have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
        have h1le2 : (1 : R) ≤ 2 := R.ofNat_le_ofNat (m := 1) (n := 2) (by omega)
        let δ := if (powNat r n / x - 1) / (2 * R.ofNat (Nat.pow 3 n)) ≤ 1 then
                   (powNat r n / x - 1) / (2 * R.ofNat (Nat.pow 3 n))
                 else 1 / 2
        have hδpos : 0 < δ := by
          dsimp only [δ]; split
          · exact R.div_pos hgap (R.mul_pos h2pos h3n_pos)
          · exact R.div_pos R.zero_lt_one h2pos
        have hδ1 : δ ≤ 1 := by
          dsimp only [δ]; split
          · assumption
          · apply R.le_of_mul_le_mul_right h2pos
            rw [R.div_mul_cancel (fun h0 => h2pos.2 h0.symm), R.one_mul]; exact h1le2
        have h3n_δ : R.ofNat (Nat.pow 3 n) * δ < powNat r n / x - 1 := by
          dsimp only [δ]; split
          · next hle =>
            have hne3 : R.ofNat (Nat.pow 3 n) ≠ 0 := fun h0 => h3n_pos.2 h0.symm
            have hne2 : (2 : R) ≠ 0 := fun h0 => h2pos.2 h0.symm
            have heq : R.ofNat (Nat.pow 3 n) * ((powNat r n / x - 1) / (2 * R.ofNat (Nat.pow 3 n))) =
                (powNat r n / x - 1) / 2 := by
              change R.ofNat (Nat.pow 3 n) * ((powNat r n / x - 1) * R.inv (2 * R.ofNat (Nat.pow 3 n))) =
                (powNat r n / x - 1) * R.inv 2
              rw [R.inv_mul_inv hne2 hne3, R.mul_comm (R.inv 2) (R.inv (R.ofNat (Nat.pow 3 n))),
                  ← R.mul_assoc (powNat r n / x - 1), R.mul_comm (powNat r n / x - 1) (R.inv (R.ofNat (Nat.pow 3 n))),
                  ← R.mul_assoc (R.ofNat (Nat.pow 3 n)), ← R.mul_assoc (R.ofNat (Nat.pow 3 n)),
                  R.mul_inv hne3, R.one_mul]
            rw [heq]
            apply R.lt_of_mul_lt_mul_left h2pos
            rw [R.mul_comm 2 ((powNat r n / x - 1) / 2), R.div_mul_cancel hne2]
            have h2_eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
            rw [h2_eq, R.right_distrib, R.one_mul]
            have t := R.add_lt_add_left hgap (powNat r n / x - 1); rw [R.add_zero] at t; exact t
          · next hgt' =>
            have hlt1 : 1 < (powNat r n / x - 1) / (2 * R.ofNat (Nat.pow 3 n)) := R.not_le.mp hgt'
            have hm := R.mul_lt_mul_of_pos_right hlt1 (R.mul_pos h2pos h3n_pos)
            rw [R.one_mul, R.div_mul_cancel (fun h0 => (R.mul_pos h2pos h3n_pos).2 h0.symm)] at hm
            have hle' : R.ofNat (Nat.pow 3 n) * (1 / 2) ≤ 2 * R.ofNat (Nat.pow 3 n) := by
              rw [R.mul_comm 2 (R.ofNat (Nat.pow 3 n))]
              apply R.mul_le_mul_of_nonneg_left _ h3n_pos.1
              have h12 : (1 : R) / 2 ≤ 1 := by
                apply R.le_of_mul_le_mul_right h2pos
                rw [R.div_mul_cancel (fun h0 => h2pos.2 h0.symm), R.one_mul]; exact h1le2
              exact R.le_trans h12 h1le2
            exact R.lt_of_le_of_lt hle' hm
        have h1d_n : powNat (1 + δ) n < powNat r n / x := by
          have h1 := powNat_one_add_le hδpos.1 hδ1 n
          have h2 := R.add_lt_add_left h3n_δ 1
          rw [R.add_comm 1 (powNat r n / x - 1), R.sub_add_cancel] at h2
          exact R.lt_of_le_of_lt h1 h2
        -- Now r / (1 + δ) is an upper bound of P, contradicting lub!
        have h1d_pos : 0 < 1 + δ := by
          have t := R.add_lt_add_left hδpos 1; rw [R.add_zero] at t
          exact R.lt_trans R.zero_lt_one t
        have h1d_ne : 1 + δ ≠ 0 := fun h0 => h1d_pos.2 h0.symm
        have hub_small : IsUpperBound P (r / (1 + δ)) := fun y ⟨hy0, hyn⟩ =>
          Classical.byContradiction fun hgt' => by
            have hygt : r / (1 + δ) < y := R.not_le.mp hgt'
            have hpow_gt := powNat_strict_mono (R.div_nonneg hr0 h1d_pos) hygt hn
            have hdiv_pow : powNat (r / (1 + δ)) n * powNat (1 + δ) n = powNat r n := by
              rw [← powNat_mul, R.div_mul_cancel h1d_ne]
            have h1 := R.mul_lt_mul_of_pos_left h1d_n hxpos
            rw [R.mul_comm x (powNat r n / x), R.div_mul_cancel hx0] at h1
            have h2 := R.mul_le_mul_of_nonneg_right (R.le_trans hpow_gt.1 hyn) (powNat_nonneg h1d_pos.1 n)
            rw [hdiv_pow] at h2
            exact (R.lt_iff_le_not_le.mp h1).2 h2
        have hr_le := hlub.2 (r / (1 + δ)) hub_small
        have hr_lt : r / (1 + δ) < r := by
          apply R.lt_of_mul_lt_mul_left h1d_pos
          rw [R.mul_comm (1 + δ) (r / (1 + δ)), R.div_mul_cancel h1d_ne, R.mul_comm (1 + δ) r]
          have h1lt : 1 < 1 + δ := by
            have t := R.add_lt_add_left hδpos 1; rw [R.add_zero] at t; exact t
          have t := R.mul_lt_mul_of_pos_left h1lt hrpos; rw [R.mul_one] at t; exact t
        exact (R.lt_iff_le_not_le.mp hr_lt).2 hr_le
    · -- show x ≤ (nthRoot n x)^n by contradiction
      exact Classical.byContradiction fun hlt' => by
        have hlt : powNat (nthRoot n x) n < x := R.not_le.mp hlt'
        let r := nthRoot n x
        have hrn_pos : 0 < powNat r n := powNat_pos hrpos n
        have hrn_ne : powNat r n ≠ 0 := fun h0 => hrn_pos.2 h0.symm
        have hratio : 1 < x / powNat r n := by
          apply R.lt_of_mul_lt_mul_left hrn_pos
          rw [R.mul_one, R.mul_comm (powNat r n) (x / powNat r n), R.div_mul_cancel hrn_ne]; exact hlt
        have hgap : 0 < x / powNat r n - 1 := R.sub_pos.mpr hratio
        have h3n_pos : (0 : R) < R.ofNat (Nat.pow 3 n) := R.ofNat_pos (Nat.pow_pos (by omega : 0 < 3))
        have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
        have h1le2 : (1 : R) ≤ 2 := R.ofNat_le_ofNat (m := 1) (n := 2) (by omega)
        let δ := if (x / powNat r n - 1) / (2 * R.ofNat (Nat.pow 3 n)) ≤ 1 then
                   (x / powNat r n - 1) / (2 * R.ofNat (Nat.pow 3 n))
                 else 1 / 2
        have hδpos : 0 < δ := by
          dsimp only [δ]; split
          · exact R.div_pos hgap (R.mul_pos h2pos h3n_pos)
          · exact R.div_pos R.zero_lt_one h2pos
        have hδ1 : δ ≤ 1 := by
          dsimp only [δ]; split
          · assumption
          · apply R.le_of_mul_le_mul_right h2pos
            rw [R.div_mul_cancel (fun h0 => h2pos.2 h0.symm), R.one_mul]; exact h1le2
        have h3n_δ : R.ofNat (Nat.pow 3 n) * δ ≤ x / powNat r n - 1 := by
          dsimp only [δ]; split
          · next hle =>
            have hne3 : R.ofNat (Nat.pow 3 n) ≠ 0 := fun h0 => h3n_pos.2 h0.symm
            have hne2 : (2 : R) ≠ 0 := fun h0 => h2pos.2 h0.symm
            have heq : R.ofNat (Nat.pow 3 n) * ((x / powNat r n - 1) / (2 * R.ofNat (Nat.pow 3 n))) =
                (x / powNat r n - 1) / 2 := by
              change R.ofNat (Nat.pow 3 n) * ((x / powNat r n - 1) * R.inv (2 * R.ofNat (Nat.pow 3 n))) =
                (x / powNat r n - 1) * R.inv 2
              rw [R.inv_mul_inv hne2 hne3, R.mul_comm (R.inv 2) (R.inv (R.ofNat (Nat.pow 3 n))),
                  ← R.mul_assoc (x / powNat r n - 1), R.mul_comm (x / powNat r n - 1) (R.inv (R.ofNat (Nat.pow 3 n))),
                  ← R.mul_assoc (R.ofNat (Nat.pow 3 n)), ← R.mul_assoc (R.ofNat (Nat.pow 3 n)),
                  R.mul_inv hne3, R.one_mul]
            rw [heq]
            apply R.le_of_mul_le_mul_left h2pos
            rw [R.mul_comm 2 ((x / powNat r n - 1) / 2), R.div_mul_cancel hne2]
            have h2_eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
            rw [h2_eq, R.right_distrib, R.one_mul]
            have t := R.add_le_add_left hgap.1 (x / powNat r n - 1); rw [R.add_zero] at t; exact t
          · next hgt' =>
            have hlt1 : 1 < (x / powNat r n - 1) / (2 * R.ofNat (Nat.pow 3 n)) := R.not_le.mp hgt'
            have hm := R.mul_lt_mul_of_pos_right hlt1 (R.mul_pos h2pos h3n_pos)
            rw [R.one_mul, R.div_mul_cancel (fun h0 => (R.mul_pos h2pos h3n_pos).2 h0.symm)] at hm
            have hle' : R.ofNat (Nat.pow 3 n) * (1 / 2) ≤ 2 * R.ofNat (Nat.pow 3 n) := by
              rw [R.mul_comm 2 (R.ofNat (Nat.pow 3 n))]
              apply R.mul_le_mul_of_nonneg_left _ h3n_pos.1
              have h12 : (1 : R) / 2 ≤ 1 := by
                apply R.le_of_mul_le_mul_right h2pos
                rw [R.div_mul_cancel (fun h0 => h2pos.2 h0.symm), R.one_mul]; exact h1le2
              exact R.le_trans h12 h1le2
            exact R.le_trans hle' hm.1
        have h1d_n : powNat (1 + δ) n ≤ x / powNat r n := by
          have h1 := powNat_one_add_le hδpos.1 hδ1 n
          have h2 := R.add_le_add_left h3n_δ 1
          rw [R.add_comm 1 (x / powNat r n - 1), R.sub_add_cancel] at h2
          exact R.le_trans h1 h2
        have hmem : P (r * (1 + δ)) := by
          refine ⟨R.mul_nonneg hr0 (by have t := R.add_le_add R.zero_lt_one.1 hδpos.1; rw [R.add_zero] at t; exact t), ?_⟩
          rw [powNat_mul]
          have hm := R.mul_le_mul_of_nonneg_left h1d_n hrn_pos.1
          rw [R.mul_comm (powNat r n) (x / powNat r n), R.div_mul_cancel hrn_ne] at hm
          exact hm
        have hle := hlub.1 (r * (1 + δ)) hmem
        have hlt_r : r < r * (1 + δ) := by
          have h1lt : 1 < 1 + δ := by
            have t := R.add_lt_add_left hδpos 1; rw [R.add_zero] at t; exact t
          have t := R.mul_lt_mul_of_pos_left h1lt hrpos; rw [R.mul_one] at t; exact t
        exact (R.lt_iff_le_not_le.mp hlt_r).2 hle

noncomputable def R.sqrt (x : R) : R := nthRoot 2 x

theorem R.sqrt_nonneg (x : R) : 0 ≤ R.sqrt x := nthRoot_nonneg 2 x

theorem R.sqrt_mul_sqrt {x : R} (hx : 0 ≤ x) : R.sqrt x * R.sqrt x = x := by
  have h := powNat_nthRoot (n := 2) (by omega) hx
  simp only [powNat, R.one_mul] at h
  exact h

theorem nthRoot_unique {n : Nat} (hn : 0 < n) {x y : R} (hy : 0 ≤ y) (h : powNat y n = x) :
    nthRoot n x = y := by
  have hx : 0 ≤ x := h ▸ powNat_nonneg hy n
  have hr : powNat (nthRoot n x) n = powNat y n := by rw [powNat_nthRoot hn hx, h]
  rcases R.le_total (nthRoot n x) y with hle | hge
  · exact Classical.byContradiction fun hne =>
      (powNat_strict_mono (nthRoot_nonneg n x) ⟨hle, hne⟩ hn).2 hr
  · exact Classical.byContradiction fun hne =>
      (powNat_strict_mono hy ⟨hge, fun e => hne e.symm⟩ hn).2 hr.symm

theorem nthRoot_mul {n : Nat} (hn : 0 < n) {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    nthRoot n (x * y) = nthRoot n x * nthRoot n y := by
  apply nthRoot_unique hn (R.mul_nonneg (nthRoot_nonneg n x) (nthRoot_nonneg n y))
  rw [powNat_mul, powNat_nthRoot hn hx, powNat_nthRoot hn hy]

theorem nthRoot_powNat {n : Nat} (hn : 0 < n) {x : R} (hx : 0 ≤ x) :
    nthRoot n (powNat x n) = x :=
  nthRoot_unique hn hx rfl

theorem nthRoot_mono {n : Nat} (hn : 0 < n) {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) :
    nthRoot n x ≤ nthRoot n y :=
  Classical.byContradiction fun hgt => by
    have hlt := powNat_strict_mono (nthRoot_nonneg n y) (R.not_le.mp hgt) hn
    rw [powNat_nthRoot hn (R.le_trans hx hxy), powNat_nthRoot hn hx] at hlt
    exact (R.lt_iff_le_not_le.mp hlt).2 hxy

theorem nthRoot_one {n : Nat} (hn : 0 < n) : nthRoot n 1 = 1 :=
  nthRoot_unique hn R.zero_lt_one.1 (powNat_one n)

theorem nthRoot_zero {n : Nat} (hn : 0 < n) : nthRoot n 0 = 0 :=
  nthRoot_unique hn (R.le_refl 0) (powNat_zero hn)

theorem nthRoot_mul_exp {m n : Nat} (hm : 0 < m) (hn : 0 < n) {x : R} (hx : 0 ≤ x) :
    nthRoot m (nthRoot n x) = nthRoot (m * n) x := by
  apply (nthRoot_unique (Nat.mul_pos hm hn) (nthRoot_nonneg m (nthRoot n x)) ?_).symm
  rw [← powNat_mul_exp, powNat_nthRoot hm (nthRoot_nonneg n x), powNat_nthRoot hn hx]

-- Rational powers for nonnegative rational exponents a / b (b > 0)
noncomputable def qpow (x : R) (a b : Nat) : R :=
  powNat (nthRoot b x) a

theorem qpow_nonneg (x : R) (a b : Nat) : 0 ≤ qpow x a b :=
  powNat_nonneg (nthRoot_nonneg b x) a

theorem qpow_eq_of_eq {x : R} (hx : 0 ≤ x) {a₁ b₁ a₂ b₂ : Nat} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (heq : a₁ * b₂ = a₂ * b₁) : qpow x a₁ b₁ = qpow x a₂ b₂ := by
  have h1 : powNat (qpow x a₁ b₁) (b₁ * b₂) = powNat (qpow x a₂ b₂) (b₁ * b₂) := by
    unfold qpow
    rw [powNat_mul_exp, powNat_mul_exp]
    have e1 : a₁ * (b₁ * b₂) = b₁ * (a₁ * b₂) := by grind
    have e2 : a₂ * (b₁ * b₂) = b₂ * (a₂ * b₁) := by grind
    rw [e1, e2, ← powNat_mul_exp (nthRoot b₁ x) b₁, ← powNat_mul_exp (nthRoot b₂ x) b₂,
        powNat_nthRoot hb₁ hx, powNat_nthRoot hb₂ hx, heq]
  have hb : 0 < b₁ * b₂ := Nat.mul_pos hb₁ hb₂
  have u1 := nthRoot_unique hb (qpow_nonneg x a₁ b₁) rfl
  have u2 := nthRoot_unique hb (qpow_nonneg x a₂ b₂) h1.symm
  rw [← u1, u2]

theorem qpow_mul_base {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) {a b : Nat} (hb : 0 < b) :
    qpow (x * y) a b = qpow x a b * qpow y a b := by
  unfold qpow; rw [nthRoot_mul hb hx hy, powNat_mul]

theorem qpow_add_exp {x : R} (hx : 0 ≤ x) {a₁ b₁ a₂ b₂ : Nat} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    qpow x (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) = qpow x a₁ b₁ * qpow x a₂ b₂ := by
  have h1 : qpow x a₁ b₁ = qpow x (a₁ * b₂) (b₁ * b₂) :=
    qpow_eq_of_eq hx hb₁ (Nat.mul_pos hb₁ hb₂) (by grind)
  have h2 : qpow x a₂ b₂ = qpow x (a₂ * b₁) (b₁ * b₂) :=
    qpow_eq_of_eq hx hb₂ (Nat.mul_pos hb₁ hb₂) (by grind)
  rw [h1, h2]; unfold qpow; exact powNat_add _ _ _

theorem qpow_mul_exp {x : R} (hx : 0 ≤ x) {a₁ b₁ a₂ b₂ : Nat} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    qpow (qpow x a₁ b₁) a₂ b₂ = qpow x (a₁ * a₂) (b₁ * b₂) := by
  have h1 : powNat (qpow (qpow x a₁ b₁) a₂ b₂) (b₁ * b₂) = powNat (qpow x (a₁ * a₂) (b₁ * b₂)) (b₁ * b₂) := by
    unfold qpow
    rw [powNat_mul_exp, powNat_mul_exp]
    have e1 : a₂ * (b₁ * b₂) = b₂ * (a₂ * b₁) := by grind
    have e2 : a₁ * a₂ * (b₁ * b₂) = b₁ * b₂ * (a₁ * a₂) := by grind
    rw [e1, e2, ← powNat_mul_exp (nthRoot b₂ _) b₂, powNat_nthRoot hb₂ (powNat_nonneg (nthRoot_nonneg b₁ x) a₁),
        powNat_mul_exp]
    have e3 : a₁ * (a₂ * b₁) = b₁ * (a₁ * a₂) := by grind
    rw [e3, ← powNat_mul_exp (nthRoot b₁ x) b₁, powNat_nthRoot hb₁ hx,
        ← powNat_mul_exp (nthRoot (b₁ * b₂) x) (b₁ * b₂), powNat_nthRoot (Nat.mul_pos hb₁ hb₂) hx]
  have hb := Nat.mul_pos hb₁ hb₂
  rw [← nthRoot_unique hb (qpow_nonneg _ a₂ b₂) rfl, nthRoot_unique hb (qpow_nonneg x (a₁ * a₂) (b₁ * b₂)) h1.symm]

theorem qpow_mono_exp {x : R} (hx : 1 ≤ x) {a₁ b₁ a₂ b₂ : Nat} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hle : a₁ * b₂ ≤ a₂ * b₁) : qpow x a₁ b₁ ≤ qpow x a₂ b₂ := by
  have hx0 : 0 ≤ x := R.le_trans R.zero_lt_one.1 hx
  rw [qpow_eq_of_eq hx0 hb₁ (Nat.mul_pos hb₁ hb₂) (by grind : a₁ * (b₁ * b₂) = a₁ * b₂ * b₁)]
  rw [qpow_eq_of_eq hx0 hb₂ (Nat.mul_pos hb₁ hb₂) (by grind : a₂ * (b₁ * b₂) = a₂ * b₁ * b₂)]
  unfold qpow
  have hr1 : 1 ≤ nthRoot (b₁ * b₂) x := by
    rw [← nthRoot_one (Nat.mul_pos hb₁ hb₂)]
    exact nthRoot_mono (Nat.mul_pos hb₁ hb₂) R.zero_lt_one.1 hx
  have hdiff : ∃ d : Nat, a₂ * b₁ = a₁ * b₂ + d := ⟨a₂ * b₁ - a₁ * b₂, by omega⟩
  rcases hdiff with ⟨d, hd⟩
  rw [hd, powNat_add]
  have hd1 : 1 ≤ powNat (nthRoot (b₁ * b₂) x) d := by
    rw [← powNat_one d]; exact powNat_mono R.zero_lt_one.1 hr1 d
  have hm := R.mul_le_mul_of_nonneg_left hd1 (powNat_nonneg (nthRoot_nonneg (b₁ * b₂) x) (a₁ * b₂))
  rw [R.mul_one] at hm; exact hm

theorem qpow_mono_base {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) {a b : Nat} (hb : 0 < b) :
    qpow x a b ≤ qpow y a b :=
  powNat_mono (nthRoot_nonneg b x) (nthRoot_mono hb hx hxy) a

theorem qpow_one_base (a : Nat) {b : Nat} (hb : 0 < b) : qpow 1 a b = 1 := by
  unfold qpow; rw [nthRoot_one hb, powNat_one]

theorem qpow_inv_base {x : R} (hx : 0 < x) {a b : Nat} (hb : 0 < b) :
    qpow (R.inv x) a b = R.inv (qpow x a b) := by
  have hmul : qpow x a b * qpow (R.inv x) a b = 1 := by
    rw [← qpow_mul_base hx.1 (R.inv_pos hx).1 hb, R.mul_inv (fun h0 => hx.2 h0.symm), qpow_one_base a hb]
  have hne : qpow x a b ≠ 0 := fun h0 => by rw [h0, R.zero_mul] at hmul; exact R.zero_lt_one.2 hmul
  have h1 := congrArg (fun z => R.inv (qpow x a b) * z) hmul
  rw [← R.mul_assoc, R.inv_mul hne, R.one_mul, R.mul_one] at h1; exact h1

-- Real power rpow x p (for x ≥ 0, p > 0)
noncomputable def rpowGeOne (x p : R) : R :=
  R.sup (fun y : R => ∃ a b : Nat, 0 < b ∧ R.ofNat a ≤ p * R.ofNat b ∧ y = qpow x a b)

noncomputable def rpow (x p : R) : R :=
  if x ≤ 0 then 0
  else if 1 ≤ x then rpowGeOne x p
  else R.inv (rpowGeOne (R.inv x) p)

-- Key continuity lemma for nthRoot: for x ≥ 1 and ε > 0, ∃ N > 0, nthRoot N x < 1 + ε
theorem exists_nthRoot_lt_one_add {x ε : R} (hx : 1 ≤ x) (hε : 0 < ε) :
    ∃ N : Nat, 0 < N ∧ nthRoot N x < 1 + ε := by
  rcases R.exists_nat_gt ((x - 1) / ε) with ⟨N, hN⟩
  refine ⟨N + 1, by omega, ?_⟩
  have hN1 : (x - 1) / ε < R.ofNat (N + 1) := by
    have hlt : R.ofNat N < R.ofNat (N + 1) := by
      change R.ofQ (Q.ofNat N) < R.ofQ (Q.ofNat (N + 1)); rw [R.ofQ_lt]
      show QRep.lt ⟨(N : Int), 1, by omega⟩ ⟨((N + 1 : Nat) : Int), 1, by omega⟩
      unfold QRep.lt; dsimp only; omega
    exact R.lt_trans hN hlt
  have hm := R.mul_lt_mul_of_pos_right hN1 hε
  rw [R.div_mul_cancel (fun h0 => hε.2 h0.symm)] at hm
  have h1 := R.add_lt_add_left hm 1
  rw [R.add_comm 1 (x - 1), R.sub_add_cancel] at h1
  have hbern := bernoulli_ge hε.1 (N + 1)
  have hxlt : x < powNat (1 + ε) (N + 1) := R.lt_of_lt_of_le h1 hbern
  have h1ε : 0 ≤ 1 + ε := by have t := R.add_le_add R.zero_lt_one.1 hε.1; rw [R.add_zero] at t; exact t
  have hx0 : 0 ≤ x := R.le_trans R.zero_lt_one.1 hx
  exact Classical.byContradiction fun hge => by
    have hle' : 1 + ε ≤ nthRoot (N + 1) x := by
      rcases R.le_total (1 + ε) (nthRoot (N + 1) x) with a | b
      · exact a
      · exact False.elim (hge ⟨b, fun heq => by
          rw [← heq, powNat_nthRoot (by omega) hx0] at hxlt; exact hxlt.2 rfl⟩)
    have hp := powNat_mono h1ε hle' (N + 1)
    rw [powNat_nthRoot (by omega) hx0] at hp
    exact (R.lt_iff_le_not_le.mp hxlt).2 hp

-- Density of rationals in (0, ∞): for any p ≥ 0 and any b > 0, ∃ a : Nat, a / b ≤ p < (a + 1) / b
theorem exists_nat_floor_mul {p : R} (hp : 0 ≤ p) {b : Nat} (_hb : 0 < b) :
    ∃ a : Nat, R.ofNat a ≤ p * R.ofNat b ∧ p * R.ofNat b < R.ofNat (a + 1) := by
  rcases R.exists_nat_gt (p * R.ofNat b) with ⟨M, hM⟩
  have h0 : R.ofNat 0 ≤ p * R.ofNat b := R.mul_nonneg hp (R.ofNat_nonneg b)
  induction M with
  | zero => exact False.elim ((R.lt_iff_le_not_le.mp hM).2 h0)
  | succ M ih =>
    rcases R.le_total (R.ofNat M) (p * R.ofNat b) with hle | hge
    · exact ⟨M, hle, hM⟩
    · by_cases heq : p * R.ofNat b = R.ofNat M
      · exact ⟨M, heq ▸ R.le_refl _, hM⟩
      · exact ih ⟨hge, heq⟩

private theorem rpowGeOne_bdd {x p : R} (hx : 1 ≤ x) (_hp : 0 ≤ p) :
    ∃ M : R, IsUpperBound (fun y : R => ∃ a b : Nat, 0 < b ∧ R.ofNat a ≤ p * R.ofNat b ∧ y = qpow x a b) M := by
  rcases R.exists_nat_gt p with ⟨N, hN⟩
  refine ⟨powNat x N, fun y ⟨a, b, hb, hab, hy⟩ => ?_⟩
  rw [hy]
  have hle : R.ofNat a ≤ R.ofNat (N * b) := by
    rw [R.ofNat_mul]
    exact R.le_trans hab (R.mul_le_mul_of_nonneg_right hN.1 (R.ofNat_nonneg b))
  have hnat : a ≤ N * b := by
    change R.ofQ (Q.ofNat a) ≤ R.ofQ (Q.ofNat (N * b)) at hle
    rw [R.ofQ_le] at hle
    change QRep.le ⟨(a : Int), 1, by omega⟩ ⟨((N * b : Nat) : Int), 1, by omega⟩ at hle
    unfold QRep.le at hle; dsimp only at hle; omega
  have h1 := qpow_mono_exp hx hb (by omega : 0 < 1) (by omega : a * 1 ≤ N * b)
  have h2 : qpow x N 1 = powNat x N := by
    unfold qpow
    rw [nthRoot_unique (by omega : 0 < 1) (R.le_trans R.zero_lt_one.1 hx) (by simp [powNat, R.one_mul])]
  rw [h2] at h1; exact h1

theorem rpowGeOne_qpow_le {x p : R} (hx : 1 ≤ x) (hp : 0 ≤ p) {a b : Nat} (hb : 0 < b)
    (hab : R.ofNat a ≤ p * R.ofNat b) : qpow x a b ≤ rpowGeOne x p :=
  R.le_sup ⟨a, b, hb, hab, rfl⟩ (rpowGeOne_bdd hx hp)

theorem rpowGeOne_le_qpow {x p : R} (hx : 1 ≤ x) (hp : 0 ≤ p) {a b : Nat} (hb : 0 < b)
    (hab : p * R.ofNat b ≤ R.ofNat a) : rpowGeOne x p ≤ qpow x a b := by
  apply R.sup_le ⟨1, 0, 1, by omega, by
    have h0 : R.ofNat 0 = 0 := rfl; rw [h0]; exact R.mul_nonneg hp (R.ofNat_nonneg 1), rfl⟩
  intro y ⟨a', b', hb', ha'b', hy⟩
  rw [hy]
  have h1 : R.ofNat (a' * b) ≤ R.ofNat (a * b') := by
    rw [R.ofNat_mul, R.ofNat_mul]
    have s1 := R.mul_le_mul_of_nonneg_right ha'b' (R.ofNat_nonneg b)
    have s2 := R.mul_le_mul_of_nonneg_right hab (R.ofNat_nonneg b')
    rw [R.mul_assoc p (R.ofNat b') (R.ofNat b), R.mul_comm (R.ofNat b') (R.ofNat b),
        ← R.mul_assoc p (R.ofNat b) (R.ofNat b')] at s1
    exact R.le_trans s1 s2
  have hnat : a' * b ≤ a * b' := by
    change R.ofQ (Q.ofNat (a' * b)) ≤ R.ofQ (Q.ofNat (a * b')) at h1
    rw [R.ofQ_le] at h1
    change QRep.le ⟨((a' * b : Nat) : Int), 1, by omega⟩ ⟨((a * b' : Nat) : Int), 1, by omega⟩ at h1
    unfold QRep.le at h1; dsimp only at h1; omega
  exact qpow_mono_exp hx hb' hb hnat

theorem rpowGeOne_ge_one {x p : R} (hx : 1 ≤ x) (hp : 0 ≤ p) : 1 ≤ rpowGeOne x p := by
  have h := rpowGeOne_qpow_le hx hp (a := 0) (b := 1) (by omega)
    (by have h0 : R.ofNat 0 = 0 := rfl; rw [h0]; exact R.mul_nonneg hp (R.ofNat_nonneg 1))
  exact h

theorem rpowGeOne_one_base {p : R} (hp : 0 ≤ p) : rpowGeOne 1 p = 1 := by
  apply R.le_antisymm
  · apply R.sup_le ⟨1, 0, 1, by omega, by
      have h0 : R.ofNat 0 = 0 := rfl; rw [h0]; exact R.mul_nonneg hp (R.ofNat_nonneg 1), rfl⟩
    intro y ⟨a, b, hb, _, hy⟩
    rw [hy, qpow_one_base a hb]; exact R.le_refl 1
  · exact rpowGeOne_ge_one (R.le_refl 1) hp

theorem rpowGeOne_one_exp {x : R} (hx : 1 ≤ x) : rpowGeOne x 1 = x := by
  have hq : qpow x 1 1 = x := by
    unfold qpow
    rw [nthRoot_unique (by omega : 0 < 1) (R.le_trans R.zero_lt_one.1 hx) (by simp [powNat, R.one_mul])]
    simp [powNat, R.one_mul]
  apply R.le_antisymm
  · have h := rpowGeOne_le_qpow hx R.zero_lt_one.1 (a := 1) (b := 1) (by omega)
      (by rw [R.one_mul]; exact R.le_refl _)
    rw [hq] at h; exact h
  · have h := rpowGeOne_qpow_le hx R.zero_lt_one.1 (a := 1) (b := 1) (by omega)
      (by rw [R.one_mul]; exact R.le_refl _)
    rw [hq] at h; exact h

theorem rpowGeOne_mono_base {x y p : R} (hx : 1 ≤ x) (hxy : x ≤ y) (hp : 0 ≤ p) :
    rpowGeOne x p ≤ rpowGeOne y p := by
  have hy : 1 ≤ y := R.le_trans hx hxy
  apply R.sup_le ⟨1, 0, 1, by omega, by
    have h0 : R.ofNat 0 = 0 := rfl; rw [h0]; exact R.mul_nonneg hp (R.ofNat_nonneg 1), rfl⟩
  intro z ⟨a, b, hb, hab, hz⟩
  rw [hz]
  exact R.le_trans (qpow_mono_base (R.le_trans R.zero_lt_one.1 hx) hxy hb)
    (rpowGeOne_qpow_le hy hp hb hab)

theorem rpowGeOne_mul_base {x y p : R} (hx : 1 ≤ x) (hy : 1 ≤ y) (hp : 0 ≤ p) :
    rpowGeOne (x * y) p = rpowGeOne x p * rpowGeOne y p := by
  have hxy : 1 ≤ x * y := by
    have t := R.mul_le_mul_of_nonneg_left hy R.zero_lt_one.1; rw [R.one_mul] at t
    exact R.le_trans t (R.mul_le_mul_of_nonneg_right hx (R.le_trans R.zero_lt_one.1 hy))
  have hx0 : 0 ≤ x := R.le_trans R.zero_lt_one.1 hx
  have hy0 : 0 ≤ y := R.le_trans R.zero_lt_one.1 hy
  have hxy0 : 0 ≤ x * y := R.mul_nonneg hx0 hy0
  apply R.le_antisymm
  · apply R.sup_le ⟨1, 0, 1, by omega, by
      have h0 : R.ofNat 0 = 0 := rfl; rw [h0]; exact R.mul_nonneg hp (R.ofNat_nonneg 1), rfl⟩
    intro z ⟨a, b, hb, hab, hz⟩
    rw [hz, qpow_mul_base hx0 hy0 hb]
    have s1 := rpowGeOne_qpow_le hx hp hb hab
    have s2 := rpowGeOne_qpow_le hy hp hb hab
    exact R.le_trans (R.mul_le_mul_of_nonneg_right s1 (qpow_nonneg y a b))
      (R.mul_le_mul_of_nonneg_left s2 (R.le_trans R.zero_lt_one.1 (rpowGeOne_ge_one hx hp)))
  · -- For any ε > 0, pick N large so nthRoot N (x * y) < 1 + δ, squeeze rpowGeOne x p * rpowGeOne y p
    apply R.le_of_forall_pos_le_add; intro ε hε
    have hrxy_pos : 0 < rpowGeOne (x * y) p := R.lt_of_lt_of_le R.zero_lt_one (rpowGeOne_ge_one hxy hp)
    let δ := ε / rpowGeOne (x * y) p
    have hδ : 0 < δ := R.div_pos hε hrxy_pos
    rcases exists_nthRoot_lt_one_add hxy hδ with ⟨b, hb, hbrt⟩
    rcases exists_nat_floor_mul hp hb with ⟨a, ha_le, ha_gt⟩
    have h1 := rpowGeOne_le_qpow hx hp hb ha_gt.1
    have h2 := rpowGeOne_le_qpow hy hp hb ha_gt.1
    have hprod : rpowGeOne x p * rpowGeOne y p ≤ qpow (x * y) (a + 1) b := by
      rw [qpow_mul_base hx0 hy0 hb]
      exact R.le_trans (R.mul_le_mul_of_nonneg_right h1 (R.le_trans R.zero_lt_one.1 (rpowGeOne_ge_one hy hp)))
        (R.mul_le_mul_of_nonneg_left h2 (qpow_nonneg x (a + 1) b))
    have hq_split : qpow (x * y) (a + 1) b = qpow (x * y) a b * nthRoot b (x * y) := rfl
    rw [hq_split] at hprod
    have hq_le : qpow (x * y) a b ≤ rpowGeOne (x * y) p := rpowGeOne_qpow_le hxy hp hb ha_le
    have h3 : qpow (x * y) a b * nthRoot b (x * y) ≤ rpowGeOne (x * y) p * (1 + δ) :=
      R.le_trans (R.mul_le_mul_of_nonneg_right hq_le (nthRoot_nonneg b (x * y)))
        (R.mul_le_mul_of_nonneg_left hbrt.1 hrxy_pos.1)
    have h4 : rpowGeOne (x * y) p * (1 + δ) = rpowGeOne (x * y) p + ε := by
      rw [R.left_distrib, R.mul_one]
      congr 1; dsimp only [δ]
      rw [R.mul_comm, R.div_mul_cancel (fun h0 => hrxy_pos.2 h0.symm)]
    rw [h4] at h3
    exact R.le_trans hprod h3

theorem rpowGeOne_add_exp {x p q : R} (hx : 1 ≤ x) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    rpowGeOne x (p + q) = rpowGeOne x p * rpowGeOne x q := by
  have hx0 : 0 ≤ x := R.le_trans R.zero_lt_one.1 hx
  have hpq : 0 ≤ p + q := by have t := R.add_le_add hp hq; rw [R.add_zero] at t; exact t
  apply R.le_antisymm
  · apply R.le_of_forall_pos_le_add; intro ε hε
    have hprod_pos : 0 < rpowGeOne x p * rpowGeOne x q :=
      R.mul_pos (R.lt_of_lt_of_le R.zero_lt_one (rpowGeOne_ge_one hx hp))
        (R.lt_of_lt_of_le R.zero_lt_one (rpowGeOne_ge_one hx hq))
    let δ := ε / (rpowGeOne x p * rpowGeOne x q)
    have hδ : 0 < δ := R.div_pos hε hprod_pos
    rcases exists_nthRoot_lt_one_add (R.le_trans hx (by
      have t := R.mul_le_mul_of_nonneg_left hx hx0; rw [R.mul_one] at t; exact t)) hδ with ⟨b, hb, hbrt⟩
    rcases exists_nat_floor_mul hp hb with ⟨a1, ha1_le, ha1_gt⟩
    rcases exists_nat_floor_mul hq hb with ⟨a2, ha2_le, ha2_gt⟩
    have hsum_gt : (p + q) * R.ofNat b ≤ R.ofNat (a1 + a2 + 2) := by
      rw [R.right_distrib]
      have h := R.add_le_add ha1_gt.1 ha2_gt.1
      have heq : R.ofNat (a1 + 1) + R.ofNat (a2 + 1) = R.ofNat (a1 + a2 + 2) := by
        rw [← R.ofNat_add]; congr 1; omega
      rw [heq] at h; exact h
    have hle := rpowGeOne_le_qpow hx hpq hb hsum_gt
    have hsplit : qpow x (a1 + a2 + 2) b = (qpow x a1 b * qpow x a2 b) * nthRoot b (x * x) := by
      unfold qpow
      rw [powNat_add, powNat_add, nthRoot_mul hb hx0 hx0]
      simp only [powNat, R.one_mul]
    rw [hsplit] at hle
    have h1 := rpowGeOne_qpow_le hx hp hb ha1_le
    have h2 := rpowGeOne_qpow_le hx hq hb ha2_le
    have h12 : qpow x a1 b * qpow x a2 b ≤ rpowGeOne x p * rpowGeOne x q :=
      R.le_trans (R.mul_le_mul_of_nonneg_right h1 (qpow_nonneg x a2 b))
        (R.mul_le_mul_of_nonneg_left h2 (R.le_trans R.zero_lt_one.1 (rpowGeOne_ge_one hx hp)))
    have h3 : (qpow x a1 b * qpow x a2 b) * nthRoot b (x * x) ≤ (rpowGeOne x p * rpowGeOne x q) * (1 + δ) :=
      R.le_trans (R.mul_le_mul_of_nonneg_right h12 (nthRoot_nonneg b (x * x)))
        (R.mul_le_mul_of_nonneg_left hbrt.1 hprod_pos.1)
    have h4 : (rpowGeOne x p * rpowGeOne x q) * (1 + δ) = rpowGeOne x p * rpowGeOne x q + ε := by
      rw [R.left_distrib, R.mul_one]; congr 1; dsimp only [δ]
      rw [R.mul_comm, R.div_mul_cancel (fun h0 => hprod_pos.2 h0.symm)]
    rw [h4] at h3
    exact R.le_trans hle h3
  · apply R.le_of_forall_pos_le_add; intro ε hε
    have hr_pos : 0 < rpowGeOne x (p + q) := R.lt_of_lt_of_le R.zero_lt_one (rpowGeOne_ge_one hx hpq)
    let δ := ε / rpowGeOne x (p + q)
    have hδ : 0 < δ := R.div_pos hε hr_pos
    rcases exists_nthRoot_lt_one_add (R.le_trans hx (by
      have t := R.mul_le_mul_of_nonneg_left hx hx0; rw [R.mul_one] at t; exact t)) hδ with ⟨b, hb, hbrt⟩
    rcases exists_nat_floor_mul hp hb with ⟨a1, ha1_le, ha1_gt⟩
    rcases exists_nat_floor_mul hq hb with ⟨a2, ha2_le, ha2_gt⟩
    have h1 := rpowGeOne_le_qpow hx hp hb ha1_gt.1
    have h2 := rpowGeOne_le_qpow hx hq hb ha2_gt.1
    have hprod : rpowGeOne x p * rpowGeOne x q ≤ qpow x (a1 + 1) b * qpow x (a2 + 1) b :=
      R.le_trans (R.mul_le_mul_of_nonneg_right h1 (R.le_trans R.zero_lt_one.1 (rpowGeOne_ge_one hx hq)))
        (R.mul_le_mul_of_nonneg_left h2 (qpow_nonneg x (a1 + 1) b))
    have hsplit : qpow x (a1 + 1) b * qpow x (a2 + 1) b = qpow x (a1 + a2) b * nthRoot b (x * x) := by
      unfold qpow
      rw [← powNat_add, nthRoot_mul hb hx0 hx0]
      have heq : (a1 + 1) + (a2 + 1) = (a1 + a2) + 2 := by omega
      rw [heq, powNat_add]; simp only [powNat, R.one_mul]
    rw [hsplit] at hprod
    have hsum_le : R.ofNat (a1 + a2) ≤ (p + q) * R.ofNat b := by
      rw [R.ofNat_add, R.right_distrib]; exact R.add_le_add ha1_le ha2_le
    have hq_le := rpowGeOne_qpow_le hx hpq hb hsum_le
    have h3 : qpow x (a1 + a2) b * nthRoot b (x * x) ≤ rpowGeOne x (p + q) * (1 + δ) :=
      R.le_trans (R.mul_le_mul_of_nonneg_right hq_le (nthRoot_nonneg b (x * x)))
        (R.mul_le_mul_of_nonneg_left hbrt.1 hr_pos.1)
    have h4 : rpowGeOne x (p + q) * (1 + δ) = rpowGeOne x (p + q) + ε := by
      rw [R.left_distrib, R.mul_one]; congr 1; dsimp only [δ]
      rw [R.mul_comm, R.div_mul_cancel (fun h0 => hr_pos.2 h0.symm)]
    rw [h4] at h3
    exact R.le_trans hprod h3

theorem rpowGeOne_mul_exp {x p q : R} (hx : 1 ≤ x) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    rpowGeOne (rpowGeOne x p) q = rpowGeOne x (p * q) := by
  have hx0 : 0 ≤ x := R.le_trans R.zero_lt_one.1 hx
  have hxp : 1 ≤ rpowGeOne x p := rpowGeOne_ge_one hx hp
  have hpq : 0 ≤ p * q := R.mul_nonneg hp hq
  -- Note: for any rational a/b ≤ q, qpow (rpowGeOne x p) a b = rpowGeOne x (p * a / b) ≤ rpowGeOne x (p * q)
  have hpow_nat : ∀ r : R, 0 ≤ r → ∀ n : Nat, powNat (rpowGeOne x r) n = rpowGeOne x (r * R.ofNat n) := fun r hr n => by
    induction n with
    | zero =>
      simp only [powNat]
      have h0 : R.ofNat 0 = 0 := rfl
      rw [h0, R.mul_zero]
      apply R.le_antisymm
      · exact rpowGeOne_ge_one hx (R.le_refl 0)
      · exact rpowGeOne_le_qpow hx (R.le_refl 0) (a := 0) (b := 1) (by omega)
          (by rw [R.zero_mul]; exact R.le_refl 0)
    | succ n ih =>
      simp only [powNat, ih]
      rw [R.ofNat_add n 1, R.left_distrib, rpowGeOne_add_exp hx (R.mul_nonneg hr (R.ofNat_nonneg n)) (by
        have h1 : R.ofNat 1 = 1 := rfl; rw [h1, R.mul_one]; exact hr)]
      have h1 : R.ofNat 1 = 1 := rfl; rw [h1, R.mul_one]
  have hnth_root : ∀ b : Nat, 0 < b → nthRoot b (rpowGeOne x p) = rpowGeOne x (p / R.ofNat b) := fun b hb => by
    have hbpos : (0 : R) < R.ofNat b := R.ofNat_pos hb
    have hpb : 0 ≤ p / R.ofNat b := R.div_nonneg hp hbpos
    apply nthRoot_unique hb (R.le_trans R.zero_lt_one.1 (rpowGeOne_ge_one hx hpb))
    rw [hpow_nat (p / R.ofNat b) hpb b, R.div_mul_cancel (fun h0 => hbpos.2 h0.symm)]
  have hqpow_eq : ∀ a b : Nat, 0 < b →
      qpow (rpowGeOne x p) a b = rpowGeOne x ((p / R.ofNat b) * R.ofNat a) := fun a b hb => by
    have hbpos : (0 : R) < R.ofNat b := R.ofNat_pos hb
    unfold qpow; rw [hnth_root b hb, hpow_nat (p / R.ofNat b) (R.div_nonneg hp hbpos) a]
  have hmono_exp : ∀ r s : R, 0 ≤ r → r ≤ s → rpowGeOne x r ≤ rpowGeOne x s := fun r s hr hrs => by
    have hdiff : 0 ≤ s - r := R.sub_nonneg.mpr hrs
    have hs : s = r + (s - r) := by rw [R.add_comm, R.sub_add_cancel]
    rw [hs, rpowGeOne_add_exp hx hr hdiff]
    have h1 := R.mul_le_mul_of_nonneg_left (rpowGeOne_ge_one hx hdiff) (R.le_trans R.zero_lt_one.1 (rpowGeOne_ge_one hx hr))
    rw [R.mul_one] at h1; exact h1
  apply R.le_antisymm
  · apply R.sup_le ⟨1, 0, 1, by omega, by
      have h0 : R.ofNat 0 = 0 := rfl; rw [h0]; exact R.mul_nonneg hq (R.ofNat_nonneg 1), rfl⟩
    intro y ⟨a, b, hb, hab, hy⟩
    rw [hy, hqpow_eq a b hb]
    have hbpos : (0 : R) < R.ofNat b := R.ofNat_pos hb
    apply hmono_exp _ _ (R.mul_nonneg (R.div_nonneg hp hbpos) (R.ofNat_nonneg a))
    apply R.le_of_mul_le_mul_right hbpos
    have hlhs : (p / R.ofNat b) * R.ofNat a * R.ofNat b = p * R.ofNat a := by
      rw [R.mul_assoc, R.mul_comm (R.ofNat a) (R.ofNat b), ← R.mul_assoc,
          R.div_mul_cancel (fun h0 => hbpos.2 h0.symm)]
    rw [hlhs, R.mul_assoc p q (R.ofNat b)]
    exact R.mul_le_mul_of_nonneg_left hab hp
  · apply R.le_of_forall_pos_le_add; intro ε hε
    have hr_pos : 0 < rpowGeOne (rpowGeOne x p) q :=
      R.lt_of_lt_of_le R.zero_lt_one (rpowGeOne_ge_one hxp hq)
    let δ := ε / rpowGeOne (rpowGeOne x p) q
    have hδ : 0 < δ := R.div_pos hε hr_pos
    rcases exists_nthRoot_lt_one_add hxp hδ with ⟨b, hb, hbrt⟩
    rcases exists_nat_floor_mul hq hb with ⟨a, ha_le, ha_gt⟩
    have hbpos : (0 : R) < R.ofNat b := R.ofNat_pos hb
    have h1 : p * q ≤ (p / R.ofNat b) * R.ofNat (a + 1) := by
      apply R.le_of_mul_le_mul_right hbpos
      have hrhs : (p / R.ofNat b) * R.ofNat (a + 1) * R.ofNat b = p * R.ofNat (a + 1) := by
        rw [R.mul_assoc, R.mul_comm (R.ofNat (a + 1)) (R.ofNat b), ← R.mul_assoc,
            R.div_mul_cancel (fun h0 => hbpos.2 h0.symm)]
      rw [hrhs, R.mul_assoc p q (R.ofNat b)]
      exact R.mul_le_mul_of_nonneg_left ha_gt.1 hp
    have h2 : rpowGeOne x (p * q) ≤ qpow (rpowGeOne x p) (a + 1) b := by
      rw [hqpow_eq (a + 1) b hb]; exact hmono_exp _ _ hpq h1
    have hq_split : qpow (rpowGeOne x p) (a + 1) b = qpow (rpowGeOne x p) a b * nthRoot b (rpowGeOne x p) := rfl
    rw [hq_split] at h2
    have hq_le := rpowGeOne_qpow_le hxp hq hb ha_le
    have h3 : qpow (rpowGeOne x p) a b * nthRoot b (rpowGeOne x p) ≤ rpowGeOne (rpowGeOne x p) q * (1 + δ) :=
      R.le_trans (R.mul_le_mul_of_nonneg_right hq_le (nthRoot_nonneg b (rpowGeOne x p)))
        (R.mul_le_mul_of_nonneg_left hbrt.1 hr_pos.1)
    have h4 : rpowGeOne (rpowGeOne x p) q * (1 + δ) = rpowGeOne (rpowGeOne x p) q + ε := by
      rw [R.left_distrib, R.mul_one]; congr 1; dsimp only [δ]
      rw [R.mul_comm, R.div_mul_cancel (fun h0 => hr_pos.2 h0.symm)]
    rw [h4] at h3
    exact R.le_trans h2 h3

-- Full rpow laws for all x, y ≥ 0 and p, q > 0
theorem rpow_zero {p : R} : rpow 0 p = 0 := by
  unfold rpow; simp only [R.le_refl, ↓reduceIte]

theorem rpow_nonneg {x p : R} (hp : 0 ≤ p) : 0 ≤ rpow x p := by
  unfold rpow
  split
  · exact R.le_refl 0
  · next hxpos =>
    have hx : 0 < x := R.not_le.mp hxpos
    split
    · next hx1 => exact R.le_trans R.zero_lt_one.1 (rpowGeOne_ge_one hx1 hp)
    · next hxlt =>
      have hix : 1 ≤ R.inv x := by
        have h1 := R.inv_le_inv hx (R.not_le.mp hxlt).1
        have hinv1 : R.inv (1 : R) = 1 := by
          have t := R.mul_inv (fun h0 => R.zero_lt_one.2 h0.symm); rw [R.one_mul] at t; exact t
        rw [hinv1] at h1; exact h1
      exact (R.inv_pos (R.lt_of_lt_of_le R.zero_lt_one (rpowGeOne_ge_one hix hp))).1

theorem rpow_pos {x p : R} (hx : 0 < x) (hp : 0 ≤ p) : 0 < rpow x p := by
  unfold rpow
  have hnot : ¬(x ≤ 0) := (R.lt_iff_le_not_le.mp hx).2
  simp only [hnot, ↓reduceIte]
  split
  · next hx1 => exact R.lt_of_lt_of_le R.zero_lt_one (rpowGeOne_ge_one hx1 hp)
  · next hxlt =>
    have hix : 1 ≤ R.inv x := by
      have h1 := R.inv_le_inv hx (R.not_le.mp hxlt).1
      have hinv1 : R.inv (1 : R) = 1 := by
        have t := R.mul_inv (fun h0 => R.zero_lt_one.2 h0.symm); rw [R.one_mul] at t; exact t
      rw [hinv1] at h1; exact h1
    exact R.inv_pos (R.lt_of_lt_of_le R.zero_lt_one (rpowGeOne_ge_one hix hp))

theorem rpow_one_base {p : R} (hp : 0 ≤ p) : rpow 1 p = 1 := by
  unfold rpow
  have hnot : ¬((1 : R) ≤ 0) := (R.lt_iff_le_not_le.mp R.zero_lt_one).2
  simp only [hnot, R.le_refl, ↓reduceIte]
  exact rpowGeOne_one_base hp

theorem rpow_one_exp {x : R} (hx : 0 ≤ x) : rpow x 1 = x := by
  unfold rpow
  split
  · next hx0 => exact (R.le_antisymm hx0 hx).symm
  · next hnot =>
    have hxpos : 0 < x := R.not_le.mp hnot
    split
    · next hx1 => exact rpowGeOne_one_exp hx1
    · next hxlt =>
      have hix : 1 ≤ R.inv x := by
        have h1 := R.inv_le_inv hxpos (R.not_le.mp hxlt).1
        have hinv1 : R.inv (1 : R) = 1 := by
          have t := R.mul_inv (fun h0 => R.zero_lt_one.2 h0.symm); rw [R.one_mul] at t; exact t
        rw [hinv1] at h1; exact h1
      rw [rpowGeOne_one_exp hix, R.inv_inv (fun h0 => hxpos.2 h0.symm)]

theorem rpow_inv_base {x p : R} (hx : 0 < x) (hp : 0 ≤ p) :
    rpow (R.inv x) p = R.inv (rpow x p) := by
  have hinv1 : R.inv (1 : R) = 1 := by
    have t := R.mul_inv (fun h0 => R.zero_lt_one.2 h0.symm); rw [R.one_mul] at t; exact t
  have hix_pos : 0 < R.inv x := R.inv_pos hx
  have hnotx : ¬(x ≤ 0) := (R.lt_iff_le_not_le.mp hx).2
  have hnotix : ¬(R.inv x ≤ 0) := (R.lt_iff_le_not_le.mp hix_pos).2
  rcases R.le_total 1 x with hx1 | hx1
  · by_cases heq : x = 1
    · subst heq; rw [hinv1, rpow_one_base hp, hinv1]
    · have hgt : 1 < x := ⟨hx1, fun h => heq h.symm⟩
      have hix_lt : R.inv x < 1 := by
        apply R.lt_of_mul_lt_mul_left hx
        rw [R.mul_inv (fun h0 => hx.2 h0.symm), R.mul_one]; exact hgt
      have hnot_ix1 : ¬(1 ≤ R.inv x) := (R.lt_iff_le_not_le.mp hix_lt).2
      unfold rpow
      simp only [hnotx, hnotix, hx1, hnot_ix1, ↓reduceIte, R.inv_inv (fun h0 => hx.2 h0.symm)]
  · have hix1 : 1 ≤ R.inv x := by
      have h1 := R.inv_le_inv hx hx1; rw [hinv1] at h1; exact h1
    by_cases heq : x = 1
    · subst heq; rw [hinv1, rpow_one_base hp, hinv1]
    · have hnot_x1 : ¬(1 ≤ x) := fun h => heq (R.le_antisymm hx1 h)
      unfold rpow
      simp only [hnotx, hnotix, hix1, hnot_x1, ↓reduceIte]
      have hne : rpowGeOne (R.inv x) p ≠ 0 :=
        fun h0 => (R.lt_of_lt_of_le R.zero_lt_one (rpowGeOne_ge_one hix1 hp)).2 h0.symm
      rw [R.inv_inv hne]

theorem rpow_mul_base {x y p : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) :
    rpow (x * y) p = rpow x p * rpow y p := by
  by_cases hx0 : x = 0
  · subst hx0; rw [R.zero_mul, rpow_zero, R.zero_mul]
  · by_cases hy0 : y = 0
    · subst hy0; rw [R.mul_zero, rpow_zero, R.mul_zero]
    · have hxpos : 0 < x := ⟨hx, fun h => hx0 h.symm⟩
      have hypos : 0 < y := ⟨hy, fun h => hy0 h.symm⟩
      -- Reduce to the case 1 ≤ x and 1 ≤ y using rpow_inv_base!
      have hge1 : ∀ u v : R, 1 ≤ u → 1 ≤ v → rpow (u * v) p = rpow u p * rpow v p := fun u v hu hv => by
        have huv : 1 ≤ u * v := by
          have t := R.mul_le_mul_of_nonneg_left hv R.zero_lt_one.1; rw [R.one_mul] at t
          exact R.le_trans t (R.mul_le_mul_of_nonneg_right hu (R.le_trans R.zero_lt_one.1 hv))
        have hnu : ¬(u ≤ 0) := (R.lt_iff_le_not_le.mp (R.lt_of_lt_of_le R.zero_lt_one hu)).2
        have hnv : ¬(v ≤ 0) := (R.lt_iff_le_not_le.mp (R.lt_of_lt_of_le R.zero_lt_one hv)).2
        have hnuv : ¬(u * v ≤ 0) := (R.lt_iff_le_not_le.mp (R.lt_of_lt_of_le R.zero_lt_one huv)).2
        unfold rpow; simp only [hnu, hnv, hnuv, hu, hv, huv, ↓reduceIte]
        exact rpowGeOne_mul_base hu hv hp.1
      have hinv1 : R.inv (1 : R) = 1 := by
        have t := R.mul_inv (fun h0 => R.zero_lt_one.2 h0.symm); rw [R.one_mul] at t; exact t
      -- General case: pick a = max(1, 1/x), b = max(1, 1/y) so a ≥ 1, b ≥ 1, a*x ≥ 1, b*y ≥ 1!
      let a : R := if 1 ≤ x then 1 else R.inv x
      let b : R := if 1 ≤ y then 1 else R.inv y
      have ha1 : 1 ≤ a := by
        dsimp only [a]; split; exact R.le_refl 1; next h =>
          have t := R.inv_le_inv hxpos (R.not_le.mp h).1; rw [hinv1] at t; exact t
      have hb1 : 1 ≤ b := by
        dsimp only [b]; split; exact R.le_refl 1; next h =>
          have t := R.inv_le_inv hypos (R.not_le.mp h).1; rw [hinv1] at t; exact t
      have hax1 : 1 ≤ a * x := by
        dsimp only [a]; split
        · next h => rw [R.one_mul]; exact h
        · rw [R.inv_mul hx0]; exact R.le_refl 1
      have hby1 : 1 ≤ b * y := by
        dsimp only [b]; split
        · next h => rw [R.one_mul]; exact h
        · rw [R.inv_mul hy0]; exact R.le_refl 1
      have h1 := hge1 (a * x) (b * y) hax1 hby1
      have hax_eq : (a * x) * (b * y) = (a * b) * (x * y) := by
        rw [R.mul_assoc, ← R.mul_assoc x b, R.mul_comm x b, R.mul_assoc b x, ← R.mul_assoc]
      have hab1 : 1 ≤ a * b := by
        have t := R.mul_le_mul_of_nonneg_left hb1 R.zero_lt_one.1; rw [R.one_mul] at t
        exact R.le_trans t (R.mul_le_mul_of_nonneg_right ha1 (R.le_trans R.zero_lt_one.1 hb1))
      -- Also rpow (a * x) p = rpow a p * rpow x p (and similarly for b*y, and (a*b)*(x*y)):
      have hmul_ge : ∀ c z : R, 1 ≤ c → 0 < z → 1 ≤ c * z → rpow (c * z) p = rpow c p * rpow z p :=
        fun c z hc hz hcz => by
          rcases R.le_total 1 z with hz1 | hz1
          · exact hge1 c z hc hz1
          · have hiz1 : 1 ≤ R.inv z := by have t := R.inv_le_inv hz hz1; rw [hinv1] at t; exact t
            have hc_eq : c = (c * z) * R.inv z := by rw [R.mul_assoc, R.mul_inv (fun h0 => hz.2 h0.symm), R.mul_one]
            have hstep := hge1 (c * z) (R.inv z) hcz hiz1
            rw [← hc_eq, rpow_inv_base hz hp.1] at hstep
            have hz_ne : rpow z p ≠ 0 := fun h0 => (rpow_pos hz hp.1).2 h0.symm
            have t := congrArg (fun w => w * rpow z p) hstep
            rw [R.mul_assoc, R.inv_mul hz_ne, R.mul_one] at t; exact t.symm
      have hprod_ge : 1 ≤ (a * b) * (x * y) := by
        rw [← hax_eq]
        have t := R.mul_le_mul_of_nonneg_left hby1 R.zero_lt_one.1; rw [R.one_mul] at t
        exact R.le_trans t (R.mul_le_mul_of_nonneg_right hax1 (R.le_trans R.zero_lt_one.1 hby1))
      rw [hax_eq, hmul_ge (a * b) (x * y) hab1 (R.mul_pos hxpos hypos) hprod_ge,
          hge1 a b ha1 hb1, hmul_ge a x ha1 hxpos hax1, hmul_ge b y hb1 hypos hby1] at h1
      have hrearr : (rpow a p * rpow x p) * (rpow b p * rpow y p) =
          (rpow a p * rpow b p) * (rpow x p * rpow y p) := by
        rw [R.mul_assoc, ← R.mul_assoc (rpow x p) (rpow b p), R.mul_comm (rpow x p) (rpow b p),
            R.mul_assoc (rpow b p) (rpow x p), ← R.mul_assoc]
      rw [hrearr] at h1
      have hab_ne : rpow a p * rpow b p ≠ 0 :=
        fun h0 => (R.mul_pos (rpow_pos (R.lt_of_lt_of_le R.zero_lt_one ha1) hp.1)
                             (rpow_pos (R.lt_of_lt_of_le R.zero_lt_one hb1) hp.1)).2 h0.symm
      have t := congrArg (fun w => R.inv (rpow a p * rpow b p) * w) h1
      rw [← R.mul_assoc (R.inv (rpow a p * rpow b p)) (rpow a p * rpow b p),
          ← R.mul_assoc (R.inv (rpow a p * rpow b p)) (rpow a p * rpow b p),
          R.inv_mul hab_ne, R.one_mul, R.one_mul] at t
      exact t

theorem rpow_add_exp {x p q : R} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) :
    rpow x (p + q) = rpow x p * rpow x q := by
  have hpq : 0 < p + q := by have t := R.add_lt_add hp hq; rw [R.add_zero] at t; exact t
  rcases R.le_total 1 x with hx1 | hx1
  · have hnx : ¬(x ≤ 0) := (R.lt_iff_le_not_le.mp hx).2
    unfold rpow; simp only [hnx, hx1, ↓reduceIte]
    exact rpowGeOne_add_exp hx1 hp.1 hq.1
  · have hinv1 : R.inv (1 : R) = 1 := by
      have t := R.mul_inv (fun h0 => R.zero_lt_one.2 h0.symm); rw [R.one_mul] at t; exact t
    have hix1 : 1 ≤ R.inv x := by have t := R.inv_le_inv hx hx1; rw [hinv1] at t; exact t
    have hnx : ¬(R.inv x ≤ 0) := (R.lt_iff_le_not_le.mp (R.inv_pos hx)).2
    have h1 : rpow (R.inv x) (p + q) = rpow (R.inv x) p * rpow (R.inv x) q := by
      unfold rpow; simp only [hnx, hix1, ↓reduceIte]
      exact rpowGeOne_add_exp hix1 hp.1 hq.1
    rw [rpow_inv_base hx hpq.1, rpow_inv_base hx hp.1, rpow_inv_base hx hq.1,
        ← R.inv_mul_inv (fun h0 => (rpow_pos hx hp.1).2 h0.symm) (fun h0 => (rpow_pos hx hq.1).2 h0.symm)] at h1
    have t := congrArg R.inv h1
    rw [R.inv_inv (fun h0 => (rpow_pos hx hpq.1).2 h0.symm),
        R.inv_inv (fun h0 => (R.mul_pos (rpow_pos hx hp.1) (rpow_pos hx hq.1)).2 h0.symm)] at t
    exact t

theorem rpow_mul_exp {x p q : R} (hx : 0 ≤ x) (hp : 0 < p) (hq : 0 < q) :
    rpow (rpow x p) q = rpow x (p * q) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [rpow_zero, rpow_zero, rpow_zero]
  · have hxpos : 0 < x := ⟨hx, fun h => hx0 h.symm⟩
    have hpq : 0 < p * q := R.mul_pos hp hq
    rcases R.le_total 1 x with hx1 | hx1
    · have hnx : ¬(x ≤ 0) := (R.lt_iff_le_not_le.mp hxpos).2
      have hxp1 : 1 ≤ rpowGeOne x p := rpowGeOne_ge_one hx1 hp.1
      have hnxp : ¬(rpowGeOne x p ≤ 0) := (R.lt_iff_le_not_le.mp (R.lt_of_lt_of_le R.zero_lt_one hxp1)).2
      unfold rpow; simp only [hnx, hx1, hnxp, hxp1, ↓reduceIte]
      exact rpowGeOne_mul_exp hx1 hp.1 hq.1
    · have hinv1 : R.inv (1 : R) = 1 := by
        have t := R.mul_inv (fun h0 => R.zero_lt_one.2 h0.symm); rw [R.one_mul] at t; exact t
      have hix1 : 1 ≤ R.inv x := by have t := R.inv_le_inv hxpos hx1; rw [hinv1] at t; exact t
      have hnx : ¬(R.inv x ≤ 0) := (R.lt_iff_le_not_le.mp (R.inv_pos hxpos)).2
      have hixp1 : 1 ≤ rpowGeOne (R.inv x) p := rpowGeOne_ge_one hix1 hp.1
      have hnixp : ¬(rpowGeOne (R.inv x) p ≤ 0) := (R.lt_iff_le_not_le.mp (R.lt_of_lt_of_le R.zero_lt_one hixp1)).2
      have h1 : rpow (rpow (R.inv x) p) q = rpow (R.inv x) (p * q) := by
        unfold rpow; simp only [hnx, hix1, hnixp, hixp1, ↓reduceIte]
        exact rpowGeOne_mul_exp hix1 hp.1 hq.1
      rw [rpow_inv_base hxpos hp.1, rpow_inv_base (rpow_pos hxpos hp.1) hq.1, rpow_inv_base hxpos hpq.1] at h1
      have t := congrArg R.inv h1
      rw [R.inv_inv (fun h0 => (rpow_pos (rpow_pos hxpos hp.1) hq.1).2 h0.symm),
          R.inv_inv (fun h0 => (rpow_pos hxpos hpq.1).2 h0.symm)] at t
      exact t

theorem rpow_mono_base {x y p : R} (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 < p) :
    rpow x p ≤ rpow y p := by
  by_cases hx0 : x = 0
  · subst hx0; rw [rpow_zero]; exact rpow_nonneg hp.1
  · have hxpos : 0 < x := ⟨hx, fun h => hx0 h.symm⟩
    have hypos : 0 < y := R.lt_of_lt_of_le hxpos hxy
    have hdiv : 1 ≤ y / x := by
      apply R.le_of_mul_le_mul_right hxpos
      rw [R.one_mul, R.div_mul_cancel hx0]; exact hxy
    have hy_eq : y = x * (y / x) := by rw [R.mul_comm, R.div_mul_cancel hx0]
    rw [hy_eq, rpow_mul_base hx (R.le_trans R.zero_lt_one.1 hdiv) hp]
    have hge1 : 1 ≤ rpow (y / x) p := by
      have hnot : ¬(y / x ≤ 0) := (R.lt_iff_le_not_le.mp (R.lt_of_lt_of_le R.zero_lt_one hdiv)).2
      unfold rpow; simp only [hnot, hdiv, ↓reduceIte]; exact rpowGeOne_ge_one hdiv hp.1
    have t := R.mul_le_mul_of_nonneg_left hge1 (rpow_nonneg (x := x) hp.1)
    rw [R.mul_one] at t; exact t

theorem rpow_eq_qpow {x : R} (hx : 0 ≤ x) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    rpow x (R.ofNat a / R.ofNat b) = qpow x a b := by
  have hbpos : (0 : R) < R.ofNat b := R.ofNat_pos hb
  have hapos : (0 : R) < R.ofNat a := R.ofNat_pos ha
  have hqpos : 0 < R.ofNat a / R.ofNat b := R.div_pos hapos hbpos
  by_cases hx0 : x = 0
  · subst hx0; rw [rpow_zero]; unfold qpow; rw [nthRoot_zero hb, powNat_zero ha]
  · have hxpos : 0 < x := ⟨hx, fun h => hx0 h.symm⟩
    have hinv1 : R.inv (1 : R) = 1 := by
      have t := R.mul_inv (fun h0 => R.zero_lt_one.2 h0.symm); rw [R.one_mul] at t; exact t
    have hge1 : ∀ u : R, 1 ≤ u → rpow u (R.ofNat a / R.ofNat b) = qpow u a b := fun u hu => by
      have hnu : ¬(u ≤ 0) := (R.lt_iff_le_not_le.mp (R.lt_of_lt_of_le R.zero_lt_one hu)).2
      unfold rpow; simp only [hnu, hu, ↓reduceIte]
      have heq : (R.ofNat a / R.ofNat b) * R.ofNat b = R.ofNat a :=
        R.div_mul_cancel (fun h0 => hbpos.2 h0.symm)
      apply R.le_antisymm
      · exact rpowGeOne_le_qpow hu hqpos.1 hb (by rw [heq]; exact R.le_refl _)
      · exact rpowGeOne_qpow_le hu hqpos.1 hb (by rw [heq]; exact R.le_refl _)
    rcases R.le_total 1 x with hx1 | hx1
    · exact hge1 x hx1
    · have hix1 : 1 ≤ R.inv x := by have t := R.inv_le_inv hxpos hx1; rw [hinv1] at t; exact t
      have h1 := hge1 (R.inv x) hix1
      rw [rpow_inv_base hxpos hqpos.1, qpow_inv_base hxpos hb] at h1
      have hqne : qpow x a b ≠ 0 := by
        unfold qpow
        have hrpos : 0 < nthRoot b x := ⟨nthRoot_nonneg b x, fun hr => by
          have h := powNat_nthRoot hb hx; rw [← hr, powNat_zero hb] at h; exact hx0 h.symm⟩
        exact fun h0 => (powNat_pos hrpos a).2 h0.symm
      have t := congrArg R.inv h1
      rw [R.inv_inv (fun h0 => (rpow_pos hxpos hqpos.1).2 h0.symm), R.inv_inv hqne] at t
      exact t

-- Elementary inequality for Young: for r ≥ 0 and a, b : Nat, (a + b) * r^a ≤ a * r^(a+b) + b
private theorem powNat_sub_ge_one {r : R} (hr : 1 ≤ r) (k : Nat) :
    R.ofNat k * (r - 1) ≤ powNat r k - 1 ∧ powNat r k - 1 ≤ R.ofNat k * powNat r k * (r - 1) := by
  have hr0 : 0 ≤ r := R.le_trans R.zero_lt_one.1 hr
  have hr1 : 0 ≤ r - 1 := R.sub_nonneg.mpr hr
  induction k with
  | zero =>
    have h0 : R.ofNat 0 = 0 := rfl
    simp only [powNat, h0, R.zero_mul, R.sub_self]
    exact ⟨R.le_refl 0, R.le_refl 0⟩
  | succ k ih =>
    have hrk1 : 1 ≤ powNat r k := by rw [← powNat_one k]; exact powNat_mono R.zero_lt_one.1 hr k
    have hstep : powNat r (k + 1) - 1 = (powNat r k - 1) + powNat r k * (r - 1) := by
      simp only [powNat, R.mul_sub, R.mul_one]
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm (powNat r k + -1),
          R.add_assoc, ← R.add_assoc (-powNat r k) (powNat r k), R.neg_add_cancel, R.zero_add]
    rw [hstep, R.ofNat_add k 1, R.right_distrib]
    have h1eq : R.ofNat 1 = 1 := rfl
    rw [h1eq, R.one_mul]
    constructor
    · have h1 := R.mul_le_mul_of_nonneg_right hrk1 hr1; rw [R.one_mul] at h1
      exact R.add_le_add ih.1 h1
    · have hle_rk : powNat r k ≤ powNat r (k + 1) := by
        have t := R.mul_le_mul_of_nonneg_left hr (powNat_nonneg hr0 k); rw [R.mul_one] at t; exact t
      have h1 : R.ofNat k * powNat r k * (r - 1) ≤ R.ofNat k * powNat r (k + 1) * (r - 1) :=
        R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left hle_rk (R.ofNat_nonneg k)) hr1
      have h2 : powNat r k * (r - 1) ≤ powNat r (k + 1) * (r - 1) :=
        R.mul_le_mul_of_nonneg_right hle_rk hr1
      have hsum := R.add_le_add (R.le_trans ih.2 h1) h2
      have hdist : R.ofNat k * powNat r (k + 1) * (r - 1) + powNat r (k + 1) * (r - 1) =
          (R.ofNat k + 1) * powNat r (k + 1) * (r - 1) := by
        rw [← R.right_distrib, R.right_distrib (R.ofNat k) 1 (powNat r (k + 1)), R.one_mul]
      rw [hdist] at hsum
      have hrearr : (R.ofNat k * (r - 1) + (r - 1)) = (R.ofNat k + 1) * (r - 1) := by
        rw [R.right_distrib, R.one_mul]
      have hrearr2 : (R.ofNat k + 1) * powNat r (k + 1) * (r - 1) =
          (R.ofNat k * (r - 1) + (r - 1)) * powNat r (k + 1) := by
        rw [hrearr, R.mul_assoc, R.mul_comm (powNat r (k + 1)) (r - 1), ← R.mul_assoc]
      -- match exact goal shape:
      have hgoal : (R.ofNat k * (r - 1) + (r - 1)) * powNat r (k + 1) =
          (R.ofNat k + 1) * powNat r (k + 1) * (r - 1) := hrearr2.symm
      -- Wait: the goal after rw [R.ofNat_add, R.right_distrib] has `(R.ofNat k + 1) * powNat r (k + 1) * (r - 1)`
      -- or `(R.ofNat k * powNat r (k+1) + powNat r (k+1)) * (r - 1)`? Let's just rw directly:
      have hgoal' : (R.ofNat k * powNat r (k + 1) + 1 * powNat r (k + 1)) * (r - 1) =
          (R.ofNat k + 1) * powNat r (k + 1) * (r - 1) := by rw [← R.right_distrib]
      rw [R.right_distrib, R.one_mul] at hsum
      rw [R.right_distrib, R.one_mul]; exact hsum

private theorem powNat_sub_le_one {r : R} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : Nat) :
    R.ofNat k * powNat r k * (1 - r) ≤ 1 - powNat r k ∧ 1 - powNat r k ≤ R.ofNat k * (1 - r) := by
  have h1r : 0 ≤ 1 - r := R.sub_nonneg.mpr hr1
  induction k with
  | zero =>
    have h0 : R.ofNat 0 = 0 := rfl
    simp only [powNat, h0, R.zero_mul, R.sub_self]
    exact ⟨R.le_refl 0, R.le_refl 0⟩
  | succ k ih =>
    have hrk1 : powNat r k ≤ 1 := by rw [← powNat_one k]; exact powNat_mono hr0 hr1 k
    have hstep : 1 - powNat r (k + 1) = (1 - powNat r k) + powNat r k * (1 - r) := by
      simp only [powNat, R.mul_sub, R.mul_one]
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
          ← R.add_assoc (-powNat r k) (powNat r k), R.neg_add_cancel, R.zero_add]
    rw [hstep, R.ofNat_add k 1]
    have h1eq : R.ofNat 1 = 1 := rfl
    rw [h1eq]
    constructor
    · have hle_rk : powNat r (k + 1) ≤ powNat r k := by
        have t := R.mul_le_mul_of_nonneg_left hr1 (powNat_nonneg hr0 k); rw [R.mul_one] at t; exact t
      have h1 : R.ofNat k * powNat r (k + 1) * (1 - r) ≤ R.ofNat k * powNat r k * (1 - r) :=
        R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left hle_rk (R.ofNat_nonneg k)) h1r
      have h2 : powNat r (k + 1) * (1 - r) ≤ powNat r k * (1 - r) :=
        R.mul_le_mul_of_nonneg_right hle_rk h1r
      have hsum := R.add_le_add (R.le_trans h1 ih.1) h2
      rw [R.right_distrib (R.ofNat k) 1 (powNat r (k + 1)), R.one_mul, R.right_distrib]
      exact hsum
    · have h1 := R.mul_le_mul_of_nonneg_right hrk1 h1r; rw [R.one_mul] at h1
      rw [R.right_distrib, R.one_mul]
      exact R.add_le_add ih.2 h1

private theorem young_nat_aux {r : R} (hr : 0 ≤ r) (a b : Nat) :
    R.ofNat (a + b) * powNat r a ≤ R.ofNat a * powNat r (a + b) + R.ofNat b := by
  have hdiff : (R.ofNat a * powNat r (a + b) + R.ofNat b) - R.ofNat (a + b) * powNat r a =
      R.ofNat a * powNat r a * (powNat r b - 1) - R.ofNat b * (powNat r a - 1) := by
    rw [powNat_add, R.ofNat_add, R.right_distrib, R.mul_sub, R.mul_one, R.mul_sub, R.mul_one,
        ← R.mul_assoc (R.ofNat a) (powNat r a) (powNat r b)]
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.neg_add, R.neg_add, R.neg_neg]
    rw [R.add_comm (-(R.ofNat b * powNat r a)) (R.ofNat b),
        R.add_assoc (R.ofNat a * powNat r a * powNat r b) (-(R.ofNat a * powNat r a)),
        ← R.add_assoc (-(R.ofNat a * powNat r a)) (R.ofNat b),
        R.add_comm (-(R.ofNat a * powNat r a)) (R.ofNat b),
        R.add_assoc (R.ofNat b), ← R.add_assoc (R.ofNat a * powNat r a * powNat r b)]
  rw [← R.sub_nonneg, hdiff, R.sub_nonneg]
  rcases R.le_total 1 r with h1 | h1
  · have ha := (powNat_sub_ge_one h1 a).2
    have hb := (powNat_sub_ge_one h1 b).1
    have s1 := R.mul_le_mul_of_nonneg_left ha (R.ofNat_nonneg b)
    have s2 := R.mul_le_mul_of_nonneg_left hb (R.mul_nonneg (R.ofNat_nonneg a) (powNat_nonneg hr a))
    have heq : R.ofNat b * (R.ofNat a * powNat r a * (r - 1)) =
        R.ofNat a * powNat r a * (R.ofNat b * (r - 1)) := by
      rw [← R.mul_assoc (R.ofNat b), R.mul_comm (R.ofNat b) (R.ofNat a * powNat r a), R.mul_assoc]
    rw [heq] at s1; exact R.le_trans s1 s2
  · have ha := (powNat_sub_le_one hr h1 a).1
    have hb := (powNat_sub_le_one hr h1 b).2
    have s1 := R.mul_le_mul_of_nonneg_left ha (R.ofNat_nonneg b)
    have s2 := R.mul_le_mul_of_nonneg_left hb (R.mul_nonneg (R.ofNat_nonneg a) (powNat_nonneg hr a))
    have heq : R.ofNat b * (R.ofNat a * powNat r a * (1 - r)) =
        R.ofNat a * powNat r a * (R.ofNat b * (1 - r)) := by
      rw [← R.mul_assoc (R.ofNat b), R.mul_comm (R.ofNat b) (R.ofNat a * powNat r a), R.mul_assoc]
    rw [heq] at s1
    have hcomb := R.le_trans s2 s1
    have hneg := R.neg_le_neg hcomb
    have hneg_sub : ∀ c x : R, -(c * (1 - x)) = c * (x - 1) := fun c x => by
      rw [← R.mul_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
    rw [hneg_sub, hneg_sub] at hneg; exact hneg

-- Rational weighted AM-GM: for u, v ≥ 0 and a, b > 0, u^(a/(a+b)) * v^(b/(a+b)) ≤ (a/(a+b))*u + (b/(a+b))*v
theorem young_rational {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    rpow u (R.ofNat a / R.ofNat (a + b)) * rpow v (R.ofNat b / R.ofNat (a + b)) ≤
      (R.ofNat a / R.ofNat (a + b)) * u + (R.ofNat b / R.ofNat (a + b)) * v := by
  have hab_pos : (0 : R) < R.ofNat (a + b) := R.ofNat_pos (by omega)
  have hab_ne : R.ofNat (a + b) ≠ 0 := fun h0 => hab_pos.2 h0.symm
  by_cases hv0 : v = 0
  · subst hv0
    rw [rpow_zero, R.mul_zero, R.mul_zero, R.add_zero]
    exact R.mul_nonneg (R.div_nonneg (R.ofNat_nonneg a) hab_pos) hu
  · have hvpos : 0 < v := ⟨hv, fun h => hv0 h.symm⟩
    let r : R := nthRoot (a + b) (u / v)
    have hr0 : 0 ≤ r := nthRoot_nonneg (a + b) (u / v)
    have haux := young_nat_aux hr0 a b
    have hrab : powNat r (a + b) = u / v := powNat_nthRoot (by omega) (R.div_nonneg hu hvpos)
    rw [hrab] at haux
    have hmul := R.mul_le_mul_of_nonneg_right haux (R.div_nonneg hv hab_pos)
    have hr_pow : powNat r a * v =
        rpow u (R.ofNat a / R.ofNat (a + b)) * rpow v (R.ofNat b / R.ofNat (a + b)) := by
      rw [rpow_eq_qpow hu ha (by omega), rpow_eq_qpow hv hb (by omega)]
      have h1 : qpow (u / v) a (a + b) * qpow v (a + b) (a + b) = qpow u a (a + b) * qpow v b (a + b) := by
        have hqab : qpow v (a + b) (a + b) = qpow v a (a + b) * qpow v b (a + b) := by
          unfold qpow; exact powNat_add _ _ _
        rw [hqab, ← R.mul_assoc, ← qpow_mul_base (R.div_nonneg hu hvpos) hv (by omega), R.div_mul_cancel hv0]
      have hqv : qpow v (a + b) (a + b) = v := powNat_nthRoot (by omega) hv
      rw [hqv] at h1; exact h1
    have hlhs : R.ofNat (a + b) * powNat r a * (v / R.ofNat (a + b)) = powNat r a * v := by
      change R.ofNat (a + b) * powNat r a * (v * R.inv (R.ofNat (a + b))) = powNat r a * v
      rw [R.mul_assoc (R.ofNat (a + b)), R.mul_comm (R.ofNat (a + b)), R.mul_assoc (powNat r a),
          R.mul_assoc v, R.inv_mul hab_ne, R.mul_one]
    have hrhs : (R.ofNat a * (u / v) + R.ofNat b) * (v / R.ofNat (a + b)) =
        (R.ofNat a / R.ofNat (a + b)) * u + (R.ofNat b / R.ofNat (a + b)) * v := by
      rw [R.right_distrib]
      congr 1
      · change R.ofNat a * (u * R.inv v) * (v * R.inv (R.ofNat (a + b))) =
          R.ofNat a * R.inv (R.ofNat (a + b)) * u
        rw [R.mul_assoc (R.ofNat a) (u * R.inv v), ← R.mul_assoc (u * R.inv v) v,
            R.mul_assoc u (R.inv v) v, R.inv_mul hv0, R.mul_one,
            R.mul_comm u (R.inv (R.ofNat (a + b))), ← R.mul_assoc]
      · change R.ofNat b * (v * R.inv (R.ofNat (a + b))) = R.ofNat b * R.inv (R.ofNat (a + b)) * v
        rw [R.mul_comm v (R.inv (R.ofNat (a + b))), ← R.mul_assoc]
    rw [hlhs, hr_pow, hrhs] at hmul; exact hmul

-- Conjugate exponent q = p / (p - 1) for p > 1
noncomputable def conjExp (p : R) : R := p / (p - 1)

theorem conjExp_gt_one {p : R} (hp : 1 < p) : 1 < conjExp p := by
  have hp1 : 0 < p - 1 := R.sub_pos.mpr hp
  unfold conjExp
  apply R.lt_of_mul_lt_mul_left hp1
  rw [R.mul_one, R.mul_comm (p - 1) (p / (p - 1)), R.div_mul_cancel (fun h0 => hp1.2 h0.symm)]
  have t := R.add_lt_add_left R.zero_lt_one (p - 1)
  rw [R.add_zero, R.sub_add_cancel] at t; exact t

theorem inv_add_inv_conjExp {p : R} (hp : 1 < p) : R.inv p + R.inv (conjExp p) = 1 := by
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  have hpne : p ≠ 0 := fun h0 => hp0.2 h0.symm
  have hp1 : 0 < p - 1 := R.sub_pos.mpr hp
  have hp1ne : p - 1 ≠ 0 := fun h0 => hp1.2 h0.symm
  have hinv_q : R.inv (conjExp p) = (p - 1) * R.inv p := by
    unfold conjExp
    change R.inv (p * R.inv (p - 1)) = (p - 1) * R.inv p
    rw [R.inv_mul_inv hpne (fun h0 => (R.inv_pos hp1).2 h0.symm), R.inv_inv hp1ne, R.mul_comm]
  rw [hinv_q]
  have heq : R.inv p + (p - 1) * R.inv p = (1 + (p - 1)) * R.inv p := by
    rw [R.right_distrib, R.one_mul]
  rw [heq, R.add_comm 1 (p - 1), R.sub_add_cancel, R.mul_inv hpne]

theorem conjExp_mul_sub_one {p : R} (hp : 1 < p) : p * (conjExp p - 1) = conjExp p := by
  have hp1 : 0 < p - 1 := R.sub_pos.mpr hp
  have hp1ne : p - 1 ≠ 0 := fun h0 => hp1.2 h0.symm
  unfold conjExp
  have hsub : p / (p - 1) - 1 = 1 / (p - 1) := by
    apply R.le_antisymm <;> (
      apply R.le_of_mul_le_mul_right hp1
      rw [R.sub_mul, R.one_mul, R.div_mul_cancel hp1ne, R.div_mul_cancel hp1ne]
      have : p - (p - 1) = 1 := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg, R.zero_add]
      rw [this]; exact R.le_refl 1)
  rw [hsub]; change p * (1 * R.inv (p - 1)) = p * R.inv (p - 1); rw [R.one_mul]

-- Young's inequality: for p > 1 and a, b ≥ 0, a * b ≤ a^p / p + b^q / q
theorem young_ineq {p : R} (hp : 1 < p) {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ rpow a p / p + rpow b (conjExp p) / conjExp p := by
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  have hq1 : 1 < conjExp p := conjExp_gt_one hp
  have hq0 : 0 < conjExp p := R.lt_trans R.zero_lt_one hq1
  by_cases ha0 : a = 0
  · subst ha0; rw [R.zero_mul, rpow_zero]
    have h0 : (0 : R) / p = 0 := R.zero_mul _
    rw [h0, R.zero_add]; exact R.div_nonneg (rpow_nonneg hq0.1) hq0
  · by_cases hb0 : b = 0
    · subst hb0; rw [R.mul_zero, rpow_zero]
      have h0 : (0 : R) / conjExp p = 0 := R.zero_mul _
      rw [h0, R.add_zero]; exact R.div_nonneg (rpow_nonneg hp0.1) hp0
    · have hapos : 0 < a := ⟨ha, fun h => ha0 h.symm⟩
      have hbpos : 0 < b := ⟨hb, fun h => hb0 h.symm⟩
      let u : R := rpow a p
      let v : R := rpow b (conjExp p)
      have hu : 0 < u := rpow_pos hapos hp0.1
      have hv : 0 < v := rpow_pos hbpos hq0.1
      have ha_eq : a = rpow u (R.inv p) := by
        dsimp only [u]; rw [rpow_mul_exp ha hp0 (R.inv_pos hp0), R.mul_inv (fun h0 => hp0.2 h0.symm), rpow_one_exp ha]
      have hb_eq : b = rpow v (R.inv (conjExp p)) := by
        dsimp only [v]; rw [rpow_mul_exp hb hq0 (R.inv_pos hq0), R.mul_inv (fun h0 => hq0.2 h0.symm), rpow_one_exp hb]
      have hgoal_eq : rpow a p / p + rpow b (conjExp p) / conjExp p = u / p + v / conjExp p := rfl
      rw [hgoal_eq, ha_eq, hb_eq]
      -- Show rpow u (1/p) * rpow v (1/q) ≤ u/p + v/q + ε for every ε > 0!
      apply R.le_of_forall_pos_le_add; intro ε hε
      let M : R := R.max u 1 + R.max v 1 + 2
      have h1le_Mu : 1 ≤ R.max u 1 := by unfold R.max; split; exact R.le_refl 1; next h => exact (R.not_le.mp h).1
      have h1le_Mv : 1 ≤ R.max v 1 := by unfold R.max; split; exact R.le_refl 1; next h => exact (R.not_le.mp h).1
      have hule_Mu : u ≤ R.max u 1 := by unfold R.max; split; assumption; exact R.le_refl u
      have hvle_Mv : v ≤ R.max v 1 := by unfold R.max; split; assumption; exact R.le_refl v
      -- Let C ≥ max(u, 1/u, v, 1/v, 1) so for any δ > 0, rpow u (t + δ) / rpow u t ≤ C^δ
      let Cu : R := if 1 ≤ u then u else R.inv u
      let Cv : R := if 1 ≤ v then v else R.inv v
      have hinv1 : R.inv (1 : R) = 1 := by
        have t := R.mul_inv (fun h0 => R.zero_lt_one.2 h0.symm); rw [R.one_mul] at t; exact t
      have hCu1 : 1 ≤ Cu := by
        dsimp only [Cu]; split; assumption; next h =>
          have t := R.inv_le_inv hu (R.not_le.mp h).1; rw [hinv1] at t; exact t
      have hCv1 : 1 ≤ Cv := by
        dsimp only [Cv]; split; assumption; next h =>
          have t := R.inv_le_inv hv (R.not_le.mp h).1; rw [hinv1] at t; exact t
      have hCuCv1 : 1 ≤ Cu * Cv := by
        have t := R.mul_le_mul_of_nonneg_left hCv1 R.zero_lt_one.1; rw [R.one_mul] at t
        exact R.le_trans t (R.mul_le_mul_of_nonneg_right hCu1 (R.le_trans R.zero_lt_one.1 hCv1))
      -- Bound on u^(1/p) * v^(1/q) for scaling δ
      have hprod_pos : 0 < rpow u (R.inv p) * rpow v (R.inv (conjExp p)) :=
        R.mul_pos (rpow_pos hu (R.inv_pos hp0).1) (rpow_pos hv (R.inv_pos hq0).1)
      have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
      have hhalf : 0 < ε / 2 := R.div_pos hε h2pos
      -- Pick N large enough that:
      -- (1) (u + v) / N < ε / 2
      -- (2) nthRoot N (Cu * Cv) < 1 + (ε / 2) / (u^(1/p) * v^(1/q))
      -- (3) 1 / N < min(1/p, 1/q)
      rcases R.exists_nat_gt ((u + v) / (ε / 2)) with ⟨N1, hN1⟩
      rcases exists_nthRoot_lt_one_add hCuCv1 (R.div_pos hhalf hprod_pos) with ⟨N2, hN2_pos, hN2⟩
      rcases R.exists_nat_gt p with ⟨Np, hNp⟩
      rcases R.exists_nat_gt (conjExp p) with ⟨Nq, hNq⟩
      let N : Nat := Nat.max (Nat.max N1 N2) (Nat.max Np Nq) + 2
      have hN_pos : 0 < N := by omega
      have hN_Rpos : (0 : R) < R.ofNat N := R.ofNat_pos hN_pos
      have hN_ne : R.ofNat N ≠ 0 := fun h0 => hN_Rpos.2 h0.symm
      rcases exists_nat_floor_mul (R.inv_pos hp0).1 hN_pos with ⟨m, hm_le, hm_gt⟩
      -- Check 0 < m and m < N (so b = N - m > 0):
      have hm_pos : 0 < m :=
        Classical.byContradiction fun hm0 => by
          have hm_eq : m = 0 := by omega
          rw [hm_eq] at hm_gt
          have h1eq : R.ofNat 1 = 1 := rfl
          rw [h1eq] at hm_gt
          have hNp_le : R.ofNat Np < R.ofNat N := by
            change R.ofQ (Q.ofNat Np) < R.ofQ (Q.ofNat N); rw [R.ofQ_lt]
            show QRep.lt ⟨(Np : Int), 1, by omega⟩ ⟨(N : Int), 1, by omega⟩
            unfold QRep.lt; dsimp only
            have : Np ≤ Nat.max Np Nq := Nat.le_max_left _ _
            have : Nat.max Np Nq ≤ Nat.max (Nat.max N1 N2) (Nat.max Np Nq) := Nat.le_max_right _ _
            omega
          have hp_lt_N : p < R.ofNat N := R.lt_trans hNp hNp_le
          have hmul := R.mul_lt_mul_of_pos_left hp_lt_N (R.inv_pos hp0)
          rw [R.inv_mul (fun h0 => hp0.2 h0.symm)] at hmul
          exact (R.lt_iff_le_not_le.mp (R.lt_trans hmul hm_gt)).2 (R.le_refl 1)
      have hm_lt_N : m < N := by
        have hNq_le : R.ofNat Nq < R.ofNat N := by
          change R.ofQ (Q.ofNat Nq) < R.ofQ (Q.ofNat N); rw [R.ofQ_lt]
          show QRep.lt ⟨(Nq : Int), 1, by omega⟩ ⟨(N : Int), 1, by omega⟩
          unfold QRep.lt; dsimp only
          have : Nq ≤ Nat.max Np Nq := Nat.le_max_right _ _
          have : Nat.max Np Nq ≤ Nat.max (Nat.max N1 N2) (Nat.max Np Nq) := Nat.le_max_right _ _
          omega
        have hq_lt_N : conjExp p < R.ofNat N := R.lt_trans hNq hNq_le
        have h1lt : 1 < R.inv (conjExp p) * R.ofNat N := by
          have t := R.mul_lt_mul_of_pos_left hq_lt_N (R.inv_pos hq0)
          rw [R.inv_mul (fun h0 => hq0.2 h0.symm)] at t; exact t
        have hsum_N : R.inv p * R.ofNat N + R.inv (conjExp p) * R.ofNat N = R.ofNat N := by
          rw [← R.right_distrib, inv_add_inv_conjExp hp, R.one_mul]
        have hmlt : R.ofNat m < R.ofNat N := by
          have t := R.add_lt_add_left h1lt (R.inv p * R.ofNat N)
          rw [hsum_N] at t
          have t2 := R.lt_of_le_of_lt (R.add_le_add hm_le (R.le_refl (1 : R))) t
          have t3 : R.ofNat m < R.ofNat m + 1 := by
            have s := R.add_lt_add_left R.zero_lt_one (R.ofNat m); rw [R.add_zero] at s; exact s
          exact R.lt_trans t3 t2
        change R.ofQ (Q.ofNat m) < R.ofQ (Q.ofNat N) at hmlt
        rw [R.ofQ_lt] at hmlt
        change QRep.lt ⟨(m : Int), 1, by omega⟩ ⟨(N : Int), 1, by omega⟩ at hmlt
        unfold QRep.lt at hmlt; dsimp only at hmlt; omega
      let k : Nat := N - m
      have hk_pos : 0 < k := by omega
      have hmk : m + k = N := by omega
      -- Apply young_rational to (u, v, m, k)!
      have hyr := young_rational hu.1 hv.1 hm_pos hk_pos
      rw [hmk] at hyr
      -- Now relate rpow u (1/p) to rpow u (m/N) and rpow v (1/q) to rpow v (k/N):
      -- Since m/N ≤ 1/p < (m+1)/N, let δ = 1/p - m/N ∈ [0, 1/N).
      -- Then 1/q = 1 - 1/p = k/N - δ, so k/N = 1/q + δ!
      -- Thus:
      --   u^(1/p) = u^(m/N) * u^δ ≤ u^(m/N) * Cu^(1/N)
      --   v^(1/q) = v^(k/N) * (1/v)^δ ≤ v^(k/N) * Cv^(1/N)
      -- Wait: if δ = 0, u^(1/p) = u^(m/N) and v^(1/q) = v^(k/N) directly!
      have hdiff_nonneg : 0 ≤ R.inv p - R.ofNat m / R.ofNat N := by
        rw [R.sub_nonneg]
        apply R.le_of_mul_le_mul_right hN_Rpos
        rw [R.div_mul_cancel hN_ne]; exact hm_le
      have hdiff_lt : R.inv p - R.ofNat m / R.ofNat N < 1 / R.ofNat N := by
        apply R.lt_of_mul_lt_mul_left hN_Rpos
        rw [R.mul_comm (R.ofNat N), R.sub_mul, R.div_mul_cancel hN_ne,
            R.mul_comm (R.ofNat N) (1 / R.ofNat N), R.div_mul_cancel hN_ne]
        have hlt := R.add_lt_add_left hm_gt (-R.ofNat m)
        rw [R.add_comm (-R.ofNat m) (R.inv p * R.ofNat N), R.ofNat_add m 1,
            ← R.add_assoc, R.neg_add_cancel, R.zero_add] at hlt
        exact hlt
      have hk_eq : R.ofNat k / R.ofNat N = R.inv (conjExp p) + (R.inv p - R.ofNat m / R.ofNat N) := by
        apply R.le_antisymm <;> (
          apply R.le_of_mul_le_mul_right hN_Rpos
          rw [R.div_mul_cancel hN_ne, R.right_distrib, R.sub_mul, R.div_mul_cancel hN_ne]
          have hsum_N : R.inv (conjExp p) * R.ofNat N + R.inv p * R.ofNat N = R.ofNat N := by
            rw [← R.right_distrib, R.add_comm, inv_add_inv_conjExp hp, R.one_mul]
          rw [R.sub_eq_add_neg, ← R.add_assoc, hsum_N, ← hmk, R.ofNat_add m k,
              R.add_comm (R.ofNat m) (R.ofNat k), R.add_assoc, R.add_neg, R.add_zero]
          exact R.le_refl _)
      have hbound_prod : rpow u (R.inv p) * rpow v (R.inv (conjExp p)) ≤
          (rpow u (R.ofNat m / R.ofNat N) * rpow v (R.ofNat k / R.ofNat N)) * nthRoot N (Cu * Cv) := by
        by_cases hd0 : R.inv p - R.ofNat m / R.ofNat N = 0
        · have heqm : R.inv p = R.ofNat m / R.ofNat N := by
            have t := congrArg (fun z => z + R.ofNat m / R.ofNat N) hd0
            rw [R.sub_add_cancel, R.zero_add] at t; exact t
          have heqk : R.ofNat k / R.ofNat N = R.inv (conjExp p) := by rw [hk_eq, hd0, R.add_zero]
          rw [heqm, ← heqk]
          have hrt1 : 1 ≤ nthRoot N (Cu * Cv) := by
            rw [← nthRoot_one hN_pos]; exact nthRoot_mono hN_pos R.zero_lt_one.1 hCuCv1
          have t := R.mul_le_mul_of_nonneg_left hrt1 (R.mul_nonneg (rpow_nonneg (x := u) (R.div_nonneg (R.ofNat_nonneg m) hN_Rpos)) (rpow_nonneg (x := v) (R.div_nonneg (R.ofNat_nonneg k) hN_Rpos)))
          rw [R.mul_one] at t; exact t
        · have hdpos : 0 < R.inv p - R.ofNat m / R.ofNat N := ⟨hdiff_nonneg, fun h => hd0 h.symm⟩
          let d := R.inv p - R.ofNat m / R.ofNat N
          have hmpos : 0 < R.ofNat m / R.ofNat N := R.div_pos (R.ofNat_pos hm_pos) hN_Rpos
          have hu_split : rpow u (R.inv p) = rpow u (R.ofNat m / R.ofNat N) * rpow u d := by
            have heq : R.inv p = R.ofNat m / R.ofNat N + d := by
              dsimp only [d]; rw [R.add_comm, R.sub_add_cancel]
            rw [heq, rpow_add_exp hu hmpos hdpos]
          have hv_split : rpow v (R.ofNat k / R.ofNat N) = rpow v (R.inv (conjExp p)) * rpow v d := by
            rw [hk_eq, rpow_add_exp hv (R.inv_pos hq0) hdpos]
          have hv_back : rpow v (R.inv (conjExp p)) = rpow v (R.ofNat k / R.ofNat N) * rpow (R.inv v) d := by
            rw [hv_split, rpow_inv_base hv hdpos.1, R.mul_assoc,
                R.mul_inv (fun h0 => (rpow_pos hv hdpos.1).2 h0.symm), R.mul_one]
          have hu_le_Cu : rpow u d ≤ rpow Cu d := by
            apply rpow_mono_base hu.1 _ hdpos
            dsimp only [Cu]; split; exact R.le_refl u; next h =>
              have hu1 : u ≤ 1 := (R.not_le.mp h).1
              have hiu : 1 ≤ R.inv u := by have t := R.inv_le_inv hu hu1; rw [hinv1] at t; exact t
              exact R.le_trans hu1 hiu
          have hv_le_Cv : rpow (R.inv v) d ≤ rpow Cv d := by
            apply rpow_mono_base (R.inv_pos hv).1 _ hdpos
            dsimp only [Cv]; split
            · next hv1 =>
              have hiv : R.inv v ≤ 1 := by
                have t := R.inv_le_inv R.zero_lt_one hv1; rw [hinv1] at t; exact t
              exact R.le_trans hiv hv1
            · exact R.le_refl (R.inv v)
          have hCuCv_d : rpow Cu d * rpow Cv d ≤ nthRoot N (Cu * Cv) := by
            rw [← rpow_mul_base (R.le_trans R.zero_lt_one.1 hCu1) (R.le_trans R.zero_lt_one.1 hCv1) hdpos]
            have hrt_eq : nthRoot N (Cu * Cv) = qpow (Cu * Cv) 1 N := by
              unfold qpow; simp [powNat, R.one_mul]
            rw [hrt_eq]
            have hnot : ¬(Cu * Cv ≤ 0) := (R.lt_iff_le_not_le.mp (R.lt_of_lt_of_le R.zero_lt_one hCuCv1)).2
            unfold rpow; simp only [hnot, hCuCv1, ↓reduceIte]
            apply rpowGeOne_le_qpow hCuCv1 hdpos.1 hN_pos
            have h1 := R.mul_le_mul_of_nonneg_right hdiff_lt.1 hN_Rpos.1
            rw [R.div_mul_cancel hN_ne] at h1; exact h1
          rw [hu_split, hv_back]
          have hrearr : (rpow u (R.ofNat m / R.ofNat N) * rpow u d) *
              (rpow v (R.ofNat k / R.ofNat N) * rpow (R.inv v) d) =
              (rpow u (R.ofNat m / R.ofNat N) * rpow v (R.ofNat k / R.ofNat N)) * (rpow u d * rpow (R.inv v) d) := by
            rw [R.mul_assoc, ← R.mul_assoc (rpow u d), R.mul_comm (rpow u d),
                R.mul_assoc (rpow v (R.ofNat k / R.ofNat N)), ← R.mul_assoc]
          rw [hrearr]
          have hprod_le : rpow u d * rpow (R.inv v) d ≤ nthRoot N (Cu * Cv) :=
            R.le_trans (R.le_trans (R.mul_le_mul_of_nonneg_right hu_le_Cu (rpow_nonneg hdpos.1))
              (R.mul_le_mul_of_nonneg_left hv_le_Cv (rpow_nonneg hdpos.1))) hCuCv_d
          exact R.mul_le_mul_of_nonneg_left hprod_le
            (R.mul_nonneg (rpow_nonneg hmpos.1) (rpow_nonneg (R.div_nonneg (R.ofNat_nonneg k) hN_Rpos)))
      -- Also bound the linear combination (m/N)*u + (k/N)*v ≤ u/p + v/q + ε/2:
      have hlin : (R.ofNat m / R.ofNat N) * u + (R.ofNat k / R.ofNat N) * v ≤
          u / p + v / conjExp p + ε / 2 := by
        have hm_le_p : R.ofNat m / R.ofNat N ≤ R.inv p := by
          apply R.le_of_mul_le_mul_right hN_Rpos; rw [R.div_mul_cancel hN_ne]; exact hm_le
        have hk_le_q : R.ofNat k / R.ofNat N ≤ R.inv (conjExp p) + 1 / R.ofNat N := by
          rw [hk_eq]; exact R.add_le_add_left hdiff_lt.1 _
        have h1 : (R.ofNat m / R.ofNat N) * u ≤ u / p := by
          change _ ≤ u * R.inv p; rw [R.mul_comm u (R.inv p)]
          exact R.mul_le_mul_of_nonneg_right hm_le_p hu.1
        have h2 : (R.ofNat k / R.ofNat N) * v ≤ v / conjExp p + v / R.ofNat N := by
          have t := R.mul_le_mul_of_nonneg_right hk_le_q hv.1
          rw [R.right_distrib, R.mul_comm (R.inv (conjExp p)) v] at t
          have heq : (1 / R.ofNat N) * v = v / R.ofNat N := by
            change (1 * R.inv (R.ofNat N)) * v = v * R.inv (R.ofNat N); rw [R.one_mul, R.mul_comm]
          rw [heq] at t; exact t
        have h3 : v / R.ofNat N ≤ ε / 2 := by
          have hv_le : v ≤ u + v := by
            have t := R.add_le_add_left hu.1 v; rw [R.add_zero, R.add_comm] at t; exact t
          have hN1_lt : R.ofNat N1 < R.ofNat N := by
            change R.ofQ (Q.ofNat N1) < R.ofQ (Q.ofNat N); rw [R.ofQ_lt]
            show QRep.lt ⟨(N1 : Int), 1, by omega⟩ ⟨(N : Int), 1, by omega⟩
            unfold QRep.lt; dsimp only
            have : N1 ≤ Nat.max N1 N2 := Nat.le_max_left _ _
            have : Nat.max N1 N2 ≤ Nat.max (Nat.max N1 N2) (Nat.max Np Nq) := Nat.le_max_left _ _
            omega
          have hlt := R.lt_trans hN1 hN1_lt
          have hm := R.mul_lt_mul_of_pos_right hlt hhalf
          rw [R.div_mul_cancel (fun h0 => hhalf.2 h0.symm)] at hm
          apply R.le_of_mul_le_mul_right hN_Rpos
          rw [R.div_mul_cancel hN_ne, R.mul_comm (ε / 2)]
          exact R.le_trans hv_le hm.1
        have hsum := R.add_le_add h1 h2
        rw [← R.add_assoc (u / p) (v / conjExp p) (v / R.ofNat N)] at hsum
        exact R.le_trans hsum (R.add_le_add_left h3 (u / p + v / conjExp p))
      -- Finally, combine hbound_prod, hyr, hlin, and nthRoot N (Cu*Cv) ≤ nthRoot N2 (Cu*Cv) < 1 + (ε/2)/prod!
      -- Wait: even simpler, divide hbound_prod by nthRoot N (Cu*Cv) ≥ 1!
      have hrt_le : nthRoot N (Cu * Cv) ≤ 1 + (ε / 2) / (rpow u (R.inv p) * rpow v (R.inv (conjExp p))) := by
        have hN2_le_N : N2 ≤ N := by
          have : N2 ≤ Nat.max N1 N2 := Nat.le_max_right _ _
          have : Nat.max N1 N2 ≤ Nat.max (Nat.max N1 N2) (Nat.max Np Nq) := Nat.le_max_left _ _
          omega
        have hmono_rt : nthRoot N (Cu * Cv) ≤ nthRoot N2 (Cu * Cv) := by
          have h1 := qpow_mono_exp hCuCv1 hN_pos hN2_pos (by omega : 1 * N2 ≤ 1 * N)
          unfold qpow at h1; simp only [powNat, R.one_mul] at h1; exact h1
        exact R.le_trans hmono_rt hN2.1
      have h1 : rpow u (R.ofNat m / R.ofNat N) * rpow v (R.ofNat k / R.ofNat N) ≤
          u / p + v / conjExp p + ε / 2 := R.le_trans hyr hlin
      -- Wait: to avoid multiplying (u/p + v/q + ε/2) by (1 + δ), bound prod ≤ (prod_rat) * (1 + δ) = prod_rat + prod_rat * δ
      -- Wait: instead of bounding prod_rat * δ, notice prod / (1 + δ) ≤ prod_rat!
      -- Even simpler: let P := rpow u (1/p) * rpow v (1/q), Q := prod_rat.
      -- We have P ≤ Q * nthRoot N (Cu * Cv). If Q ≤ P then Q * (nthRoot N - 1) ≤ P * (nthRoot N - 1) ≤ ε/2,
      -- so P ≤ Q + ε/2 ≤ u/p + v/q + ε!
      -- And if P ≤ Q, then P ≤ Q ≤ u/p + v/q + ε/2 ≤ u/p + v/q + ε directly!!
      have h2half : ε / 2 + ε / 2 = ε := by
        change ε * R.inv 2 + ε * R.inv 2 = ε; rw [← R.left_distrib]
        have h2eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
        have h3 : R.inv 2 + R.inv 2 = 1 := by
          have t := R.mul_inv (fun h0 => h2pos.2 h0.symm); rw [h2eq, R.right_distrib, R.one_mul] at t; exact t
        rw [h3, R.mul_one]
      rcases R.le_total (rpow u (R.inv p) * rpow v (R.inv (conjExp p)))
                        (rpow u (R.ofNat m / R.ofNat N) * rpow v (R.ofNat k / R.ofNat N)) with hPQ | hQP
      · have hle_e : ε / 2 ≤ ε := by
          have t := R.add_le_add_left hhalf.1 (ε / 2); rw [R.add_zero, h2half] at t; exact t
        exact R.le_trans hPQ (R.le_trans h1 (R.add_le_add_left hle_e _))
      · have hstep1 := R.le_trans hbound_prod
          (R.mul_le_mul_of_nonneg_left hrt_le
            (R.mul_nonneg (rpow_nonneg (R.div_nonneg (R.ofNat_nonneg m) hN_Rpos))
                          (rpow_nonneg (R.div_nonneg (R.ofNat_nonneg k) hN_Rpos))))
        rw [R.left_distrib, R.mul_one] at hstep1
        have hstep2 : (rpow u (R.ofNat m / R.ofNat N) * rpow v (R.ofNat k / R.ofNat N)) *
            ((ε / 2) / (rpow u (R.inv p) * rpow v (R.inv (conjExp p)))) ≤ ε / 2 := by
          have t := R.mul_le_mul_of_nonneg_right hQP (R.div_nonneg hhalf.1 hprod_pos)
          rw [R.mul_comm (rpow u (R.inv p) * rpow v (R.inv (conjExp p))),
              R.div_mul_cancel (fun h0 => hprod_pos.2 h0.symm)] at t; exact t
        have hstep3 := R.le_trans hstep1 (R.add_le_add h1 hstep2)
        rw [R.add_assoc, h2half] at hstep3; exact hstep3

theorem finSum_single_le {n : Nat} {f : Nat → R} (hf : ∀ i, i < n → 0 ≤ f i)
    {i : Nat} (hi : i < n) : f i ≤ finSum n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hik : i < k
    · have h1 := ih (fun j hj => hf j (by omega)) hik
      have t := R.add_le_add_left (hf k (by omega)) (finSum k f)
      rw [R.add_zero] at t; exact R.le_trans h1 t
    · have : i = k := by omega
      subst this
      have h0 := finSum_nonneg (n := i) (f := f) (fun j hj => hf j (by omega))
      have t := R.add_le_add h0 (R.le_refl (f i)); rw [R.zero_add] at t; exact t

-- Holder's inequality for finite sums
theorem holder_finSum {p : R} (hp : 1 < p) (n : Nat) (a b : Nat → R)
    (ha : ∀ i, i < n → 0 ≤ a i) (hb : ∀ i, i < n → 0 ≤ b i) :
    finSum n (fun i => a i * b i) ≤
      rpow (finSum n (fun i => rpow (a i) p)) (R.inv p) *
      rpow (finSum n (fun i => rpow (b i) (conjExp p))) (R.inv (conjExp p)) := by
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  have hq0 : 0 < conjExp p := R.lt_trans R.zero_lt_one (conjExp_gt_one hp)
  let SA := finSum n (fun i => rpow (a i) p)
  let SB := finSum n (fun i => rpow (b i) (conjExp p))
  have hSA_nn : 0 ≤ SA := finSum_nonneg fun i _ => rpow_nonneg hp0.1
  have hSB_nn : 0 ≤ SB := finSum_nonneg fun i _ => rpow_nonneg hq0.1
  by_cases hSA0 : SA = 0
  · have ha_all0 : ∀ i, i < n → a i = 0 := fun i hi => by
      have hle : rpow (a i) p ≤ SA :=
        finSum_single_le (f := fun j => rpow (a j) p) (fun _ _ => rpow_nonneg hp0.1) hi
      rw [hSA0] at hle
      exact Classical.byContradiction fun hne =>
        (R.lt_iff_le_not_le.mp (rpow_pos ⟨ha i hi, fun h => hne h.symm⟩ hp0.1)).2 hle
    have hsum0 : finSum n (fun i => a i * b i) = 0 := by
      clear hSA0 hSA_nn hSB_nn SA SB
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [finSum, ha_all0 k (by omega), R.zero_mul, R.add_zero]
        exact ih (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega)) (fun j hj => ha_all0 j (by omega))
    rw [hsum0]; exact R.mul_nonneg (rpow_nonneg (R.inv_pos hp0).1) (rpow_nonneg (R.inv_pos hq0).1)
  · by_cases hSB0 : SB = 0
    · have hb_all0 : ∀ i, i < n → b i = 0 := fun i hi => by
        have hle : rpow (b i) (conjExp p) ≤ SB :=
          finSum_single_le (f := fun j => rpow (b j) (conjExp p)) (fun _ _ => rpow_nonneg hq0.1) hi
        rw [hSB0] at hle
        exact Classical.byContradiction fun hne =>
          (R.lt_iff_le_not_le.mp (rpow_pos ⟨hb i hi, fun h => hne h.symm⟩ hq0.1)).2 hle
      have hsum0 : finSum n (fun i => a i * b i) = 0 := by
        clear hSA0 hSB0 hSA_nn hSB_nn SA SB
        induction n with
        | zero => rfl
        | succ k ih =>
          simp only [finSum, hb_all0 k (by omega), R.mul_zero, R.add_zero]
          exact ih (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega)) (fun j hj => hb_all0 j (by omega))
      rw [hsum0]; exact R.mul_nonneg (rpow_nonneg (R.inv_pos hp0).1) (rpow_nonneg (R.inv_pos hq0).1)
    · have hSA_pos : 0 < SA := ⟨hSA_nn, fun h => hSA0 h.symm⟩
      have hSB_pos : 0 < SB := ⟨hSB_nn, fun h => hSB0 h.symm⟩
      let A := rpow SA (R.inv p)
      let B := rpow SB (R.inv (conjExp p))
      have hA_pos : 0 < A := rpow_pos hSA_pos (R.inv_pos hp0).1
      have hB_pos : 0 < B := rpow_pos hSB_pos (R.inv_pos hq0).1
      have hA_ne : A ≠ 0 := fun h0 => hA_pos.2 h0.symm
      have hB_ne : B ≠ 0 := fun h0 => hB_pos.2 h0.symm
      have hAp : rpow A p = SA := by
        dsimp only [A]; rw [rpow_mul_exp hSA_nn (R.inv_pos hp0) hp0, R.inv_mul (fun h0 => hp0.2 h0.symm), rpow_one_exp hSA_nn]
      have hBq : rpow B (conjExp p) = SB := by
        dsimp only [B]; rw [rpow_mul_exp hSB_nn (R.inv_pos hq0) hq0, R.inv_mul (fun h0 => hq0.2 h0.symm), rpow_one_exp hSB_nn]
      have hterm : ∀ i, i < n → (a i / A) * (b i / B) ≤
          (rpow (a i) p / SA) / p + (rpow (b i) (conjExp p) / SB) / conjExp p := fun i hi => by
        have hy := young_ineq hp (R.div_nonneg (ha i hi) hA_pos) (R.div_nonneg (hb i hi) hB_pos)
        have h1 : rpow (a i / A) p = rpow (a i) p / SA := by
          change rpow (a i * R.inv A) p = rpow (a i) p * R.inv SA
          rw [rpow_mul_base (ha i hi) (R.inv_pos hA_pos).1 hp0, rpow_inv_base hA_pos hp0.1, hAp]
        have h2 : rpow (b i / B) (conjExp p) = rpow (b i) (conjExp p) / SB := by
          change rpow (b i * R.inv B) (conjExp p) = rpow (b i) (conjExp p) * R.inv SB
          rw [rpow_mul_base (hb i hi) (R.inv_pos hB_pos).1 hq0, rpow_inv_base hB_pos hq0.1, hBq]
        rw [h1, h2] at hy; exact hy
      have hsum_le := finSum_le hterm
      rw [finSum_add] at hsum_le
      have hlhs : finSum n (fun i => (a i / A) * (b i / B)) =
          R.inv (A * B) * finSum n (fun i => a i * b i) := by
        rw [← finSum_mul_left]
        congr 1; funext i
        change (a i * R.inv A) * (b i * R.inv B) = R.inv (A * B) * (a i * b i)
        rw [R.inv_mul_inv hA_ne hB_ne, R.mul_assoc (a i), ← R.mul_assoc (R.inv A) (b i),
            R.mul_comm (R.inv A) (b i), R.mul_assoc (b i) (R.inv A), ← R.mul_assoc (a i),
            R.mul_comm (a i * b i)]
      have hrhs1 : finSum n (fun i => (rpow (a i) p / SA) / p) = R.inv p := by
        have h1 : (fun i => (rpow (a i) p / SA) / p) = (fun i => (R.inv SA * R.inv p) * rpow (a i) p) := by
          funext i; change (rpow (a i) p * R.inv SA) * R.inv p = (R.inv SA * R.inv p) * rpow (a i) p
          rw [R.mul_assoc, R.mul_comm (rpow (a i) p)]
        rw [h1, finSum_mul_left]
        change (R.inv SA * R.inv p) * SA = R.inv p
        rw [R.mul_comm (R.inv SA) (R.inv p), R.mul_assoc, R.inv_mul hSA0, R.mul_one]
      have hrhs2 : finSum n (fun i => (rpow (b i) (conjExp p) / SB) / conjExp p) = R.inv (conjExp p) := by
        have h1 : (fun i => (rpow (b i) (conjExp p) / SB) / conjExp p) =
            (fun i => (R.inv SB * R.inv (conjExp p)) * rpow (b i) (conjExp p)) := by
          funext i; change (rpow (b i) (conjExp p) * R.inv SB) * R.inv (conjExp p) =
            (R.inv SB * R.inv (conjExp p)) * rpow (b i) (conjExp p)
          rw [R.mul_assoc, R.mul_comm (rpow (b i) (conjExp p))]
        rw [h1, finSum_mul_left]
        change (R.inv SB * R.inv (conjExp p)) * SB = R.inv (conjExp p)
        rw [R.mul_comm (R.inv SB) (R.inv (conjExp p)), R.mul_assoc, R.inv_mul hSB0, R.mul_one]
      rw [hlhs, hrhs1, hrhs2, inv_add_inv_conjExp hp] at hsum_le
      have hAB_pos : 0 < A * B := R.mul_pos hA_pos hB_pos
      have hm := R.mul_le_mul_of_nonneg_left hsum_le hAB_pos.1
      rw [← R.mul_assoc, R.mul_inv (fun h0 => hAB_pos.2 h0.symm), R.one_mul, R.mul_one] at hm
      exact hm

-- Minkowski's inequality for finite sums
theorem minkowski_finSum {p : R} (hp : 1 < p) (n : Nat) (a b : Nat → R)
    (ha : ∀ i, i < n → 0 ≤ a i) (hb : ∀ i, i < n → 0 ≤ b i) :
    rpow (finSum n (fun i => rpow (a i + b i) p)) (R.inv p) ≤
      rpow (finSum n (fun i => rpow (a i) p)) (R.inv p) +
      rpow (finSum n (fun i => rpow (b i) p)) (R.inv p) := by
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  have hp1 : 0 < p - 1 := R.sub_pos.mpr hp
  have hq0 : 0 < conjExp p := R.lt_trans R.zero_lt_one (conjExp_gt_one hp)
  let S := finSum n (fun i => rpow (a i + b i) p)
  have hS_nn : 0 ≤ S := finSum_nonneg fun i _ => rpow_nonneg hp0.1
  by_cases hS0 : S = 0
  · change rpow S (R.inv p) ≤ _
    rw [hS0, rpow_zero]
    have t := R.add_le_add
      (rpow_nonneg (x := finSum n (fun i => rpow (a i) p)) (R.inv_pos hp0).1)
      (rpow_nonneg (x := finSum n (fun i => rpow (b i) p)) (R.inv_pos hp0).1)
    rw [R.add_zero] at t; exact t
  · have hS_pos : 0 < S := ⟨hS_nn, fun h => hS0 h.symm⟩
    have hsplit : S = finSum n (fun i => a i * rpow (a i + b i) (p - 1)) +
                      finSum n (fun i => b i * rpow (a i + b i) (p - 1)) := by
      rw [← finSum_add]
      dsimp only [S]
      have hfun : ∀ k, k ≤ n → finSum k (fun i => rpow (a i + b i) p) =
          finSum k (fun i => a i * rpow (a i + b i) (p - 1) + b i * rpow (a i + b i) (p - 1)) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [finSum, ih (by omega)]
          congr 1
          rw [← R.right_distrib]
          have hab_nn : 0 ≤ a k + b k := by
            have t := R.add_le_add (ha k (by omega)) (hb k (by omega)); rw [R.add_zero] at t; exact t
          by_cases hab0 : a k + b k = 0
          · rw [hab0, rpow_zero, R.zero_mul]
          · have hab_pos : 0 < a k + b k := ⟨hab_nn, fun h => hab0 h.symm⟩
            have hp_eq : p = 1 + (p - 1) := by rw [R.add_comm, R.sub_add_cancel]
            calc rpow (a k + b k) p
                = rpow (a k + b k) (1 + (p - 1)) := congrArg (rpow (a k + b k)) hp_eq
              _ = rpow (a k + b k) 1 * rpow (a k + b k) (p - 1) := rpow_add_exp hab_pos R.zero_lt_one hp1
              _ = (a k + b k) * rpow (a k + b k) (p - 1) := by rw [rpow_one_exp hab_nn]
      exact hfun n (Nat.le_refl n)
    have hpow_q : ∀ i, i < n → rpow (rpow (a i + b i) (p - 1)) (conjExp p) = rpow (a i + b i) p := fun i hi => by
      have hab_nn : 0 ≤ a i + b i := by
        have t := R.add_le_add (ha i hi) (hb i hi); rw [R.add_zero] at t; exact t
      rw [rpow_mul_exp hab_nn hp1 hq0]
      congr 1
      unfold conjExp
      rw [R.mul_comm (p - 1) (p / (p - 1)), R.div_mul_cancel (fun h0 => hp1.2 h0.symm)]
    have hsum_q : finSum n (fun i => rpow (rpow (a i + b i) (p - 1)) (conjExp p)) = S := by
      have hfun : ∀ k, k ≤ n →
          finSum k (fun i => rpow (rpow (a i + b i) (p - 1)) (conjExp p)) =
          finSum k (fun i => rpow (a i + b i) p) := fun k hk => by
        induction k with
        | zero => rfl
        | succ k ih => simp only [finSum, ih (by omega), hpow_q k (by omega)]
      exact hfun n (Nat.le_refl n)
    have hh1 := holder_finSum hp n a (fun i => rpow (a i + b i) (p - 1)) ha (fun _ _ => rpow_nonneg hp1.1)
    have hh2 := holder_finSum hp n b (fun i => rpow (a i + b i) (p - 1)) hb (fun _ _ => rpow_nonneg hp1.1)
    rw [hsum_q] at hh1 hh2
    have hcomb : S ≤ (rpow (finSum n (fun i => rpow (a i) p)) (R.inv p) +
                      rpow (finSum n (fun i => rpow (b i) p)) (R.inv p)) * rpow S (R.inv (conjExp p)) := by
      have t := R.add_le_add hh1 hh2
      rw [← hsplit, ← R.right_distrib] at t; exact t
    have hS_split : S = rpow S (R.inv p) * rpow S (R.inv (conjExp p)) := by
      rw [← rpow_add_exp hS_pos (R.inv_pos hp0) (R.inv_pos hq0), inv_add_inv_conjExp hp, rpow_one_exp hS_nn]
    have hcomb' : rpow S (R.inv p) * rpow S (R.inv (conjExp p)) ≤
        (rpow (finSum n (fun i => rpow (a i) p)) (R.inv p) +
         rpow (finSum n (fun i => rpow (b i) p)) (R.inv p)) * rpow S (R.inv (conjExp p)) := by
      rw [← hS_split]; exact hcomb
    exact R.le_of_mul_le_mul_right (rpow_pos hS_pos (R.inv_pos hq0).1) hcomb'

/-! ## Section 4: Bourbaki-Witt, Normed/Banach Spaces, and Hahn-Banach -/

-- Bourbaki-Witt Fixed Point Theorem for posets with least upper bounds of chains
theorem bourbaki_witt {α : Type u} (le : α → α → Prop)
    (hle_refl : ∀ x, le x x)
    (hle_trans : ∀ {x y z}, le x y → le y z → le x z)
    (hle_antisymm : ∀ {x y}, le x y → le y x → x = y)
    (lub : (α → Prop) → α)
    (hlub_ub : ∀ C : α → Prop, (∀ x y, C x → C y → le x y ∨ le y x) → ∀ x, C x → le x (lub C))
    (hlub_min : ∀ C : α → Prop, (∀ x y, C x → C y → le x y ∨ le y x) →
      ∀ u, (∀ x, C x → le x u) → le (lub C) u)
    (f : α → α) (hf : ∀ x, le x (f x)) :
    ∃ x : α, f x = x := by
  let IsChain : (α → Prop) → Prop := fun C => ∀ x y, C x → C y → le x y ∨ le y x
  let Closed : (α → Prop) → Prop := fun A =>
    (∀ x, A x → A (f x)) ∧ (∀ C, IsChain C → (∀ x, C x → A x) → A (lub C))
  let W : α → Prop := fun x => ∀ A, Closed A → A x
  have hW_closed : Closed W :=
    ⟨fun x hx A hA => hA.1 x (hx A hA),
     fun C hC hCW A hA => hA.2 C hC (fun x hx => hCW x hx A hA)⟩
  let N : α → Prop := fun x => W x ∧ ∀ y, W y → le y x → y ≠ x → le (f y) x
  have hAx_closed : ∀ x, N x → ∀ y, W y → le y x ∨ le (f x) y := fun x hx => by
    let Ax : α → Prop := fun y => W y ∧ (le y x ∨ le (f x) y)
    have hAx : Closed Ax := by
      refine ⟨fun y hy => ⟨hW_closed.1 y hy.1, ?_⟩, fun C hC hCA => ⟨hW_closed.2 C hC (fun y hy => (hCA y hy).1), ?_⟩⟩
      · rcases hy.2 with hyx | hfxy
        · by_cases heq : y = x
          · exact Or.inr (heq ▸ hle_refl (f x))
          · exact Or.inl (hx.2 y hy.1 hyx heq)
        · exact Or.inr (hle_trans hfxy (hf y))
      · by_cases hall : ∀ y, C y → le y x
        · exact Or.inl (hlub_min C hC x hall)
        · have hex : ∃ y, C y ∧ ¬le y x := Classical.byContradiction fun hno =>
            hall fun y hy => Classical.byContradiction fun hny => hno ⟨y, hy, hny⟩
          rcases hex with ⟨y, hyC, hnyx⟩
          rcases (hCA y hyC).2 with hyx | hfxy
          · exact False.elim (hnyx hyx)
          · exact Or.inr (hle_trans hfxy (hlub_ub C hC y hyC))
    exact fun y hy => (hy Ax hAx).2
  have hN_closed : Closed N := by
    refine ⟨fun x hx => ⟨hW_closed.1 x hx.1, fun y hyW hyfx hne => ?_⟩,
            fun C hC hCN => ⟨hW_closed.2 C hC (fun x hx => (hCN x hx).1), fun y hyW hylub hne => ?_⟩⟩
    · rcases hAx_closed x hx y hyW with hyx | hfxy
      · by_cases heq : y = x
        · exact heq ▸ hle_refl (f x)
        · exact hle_trans (hx.2 y hyW hyx heq) (hf x)
      · exact False.elim (hne (hle_antisymm hyfx hfxy))
    · have hex : ∃ x, C x ∧ ¬le x y := Classical.byContradiction fun hno =>
        hne (hle_antisymm hylub (hlub_min C hC y fun x hx =>
          Classical.byContradiction fun hnx => hno ⟨x, hx, hnx⟩))
      rcases hex with ⟨x, hxC, hnxy⟩
      rcases hAx_closed x (hCN x hxC) y hyW with hyx | hfxy
      · have hnyx : y ≠ x := fun heq => hnxy (heq ▸ hle_refl x)
        exact hle_trans ((hCN x hxC).2 y hyW hyx hnyx) (hlub_ub C hC x hxC)
      · exact False.elim (hnxy (hle_trans (hf x) hfxy))
  have hW_sub_N : ∀ x, W x → N x := fun x hx => hx N hN_closed
  have hW_chain : IsChain W := fun x y hx hy => by
    rcases hAx_closed x (hW_sub_N x hx) y hy with hyx | hfxy
    · exact Or.inr hyx
    · exact Or.inl (hle_trans (hf x) hfxy)
  let m := lub W
  have hmW : W m := hW_closed.2 W hW_chain (fun _ h => h)
  have hfmW : W (f m) := hW_closed.1 m hmW
  have hfm_le : le (f m) m := hlub_ub W hW_chain (f m) hfmW
  exact ⟨m, hle_antisymm hfm_le (hf m)⟩

-- Real Normed Space and Banach Space structures
structure NormedSpace where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  norm : carrier → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x, smul 1 x = x
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_eq_zero : ∀ x, norm x = 0 → x = zero
  norm_smul : ∀ c x, norm (smul c x) = R.abs c * norm x
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y

def NormedSpace.sub (X : NormedSpace) (x y : X.carrier) : X.carrier := X.add x (X.neg y)

theorem NormedSpace.add_zero (X : NormedSpace) (x : X.carrier) : X.add x X.zero = x := by
  rw [X.add_comm, X.zero_add]

theorem NormedSpace.neg_add (X : NormedSpace) (x : X.carrier) : X.add (X.neg x) x = X.zero := by
  rw [X.add_comm, X.add_neg]

theorem NormedSpace.zero_smul (X : NormedSpace) (x : X.carrier) : X.smul 0 x = X.zero := by
  have h : X.add (X.smul 0 x) (X.smul 0 x) = X.smul 0 x := by
    rw [← X.add_smul, R.add_zero]
  have h2 := congrArg (fun z => X.add z (X.neg (X.smul 0 x))) h
  rw [X.add_assoc, X.add_neg, X.add_zero] at h2; exact h2

theorem NormedSpace.smul_zero (X : NormedSpace) (c : R) : X.smul c X.zero = X.zero := by
  have h : X.add (X.smul c X.zero) (X.smul c X.zero) = X.smul c X.zero := by
    rw [← X.smul_add, X.add_zero]
  have h2 := congrArg (fun z => X.add z (X.neg (X.smul c X.zero))) h
  rw [X.add_assoc, X.add_neg, X.add_zero] at h2; exact h2

theorem NormedSpace.neg_smul (X : NormedSpace) (c : R) (x : X.carrier) :
    X.smul (-c) x = X.neg (X.smul c x) := by
  have h : X.add (X.smul c x) (X.smul (-c) x) = X.zero := by
    rw [← X.add_smul, R.add_neg, X.zero_smul]
  have h2 := congrArg (fun z => X.add (X.neg (X.smul c x)) z) h
  rw [← X.add_assoc, X.neg_add, X.zero_add, X.add_zero] at h2; exact h2

theorem NormedSpace.neg_one_smul (X : NormedSpace) (x : X.carrier) :
    X.smul (-1) x = X.neg x := by
  rw [X.neg_smul, X.one_smul]

theorem NormedSpace.norm_zero (X : NormedSpace) : X.norm X.zero = 0 := by
  have h := X.norm_smul 0 X.zero
  rw [X.smul_zero, R.abs_zero, R.zero_mul] at h; exact h

theorem NormedSpace.norm_neg (X : NormedSpace) (x : X.carrier) : X.norm (X.neg x) = X.norm x := by
  rw [← X.neg_one_smul, X.norm_smul, R.abs_neg, R.abs_eq_self R.zero_lt_one.1, R.one_mul]

theorem NormedSpace.norm_sub_comm (X : NormedSpace) (x y : X.carrier) :
    X.norm (X.sub x y) = X.norm (X.sub y x) := by
  rw [← X.norm_neg]
  congr 1
  unfold NormedSpace.sub
  have h : X.add (X.add x (X.neg y)) (X.add y (X.neg x)) = X.zero := by
    rw [X.add_assoc, ← X.add_assoc (X.neg y) y, X.neg_add, X.zero_add, X.add_neg]
  have h2 := congrArg (fun z => X.add (X.neg (X.add x (X.neg y))) z) h
  rw [← X.add_assoc, X.neg_add, X.zero_add, X.add_zero] at h2; exact h2.symm

theorem NormedSpace.norm_sub_triangle (X : NormedSpace) (x y z : X.carrier) :
    X.norm (X.sub x z) ≤ X.norm (X.sub x y) + X.norm (X.sub y z) := by
  have heq : X.sub x z = X.add (X.sub x y) (X.sub y z) := by
    unfold NormedSpace.sub
    rw [X.add_assoc, ← X.add_assoc (X.neg y) y, X.neg_add, X.zero_add]
  rw [heq]; exact X.norm_add_le _ _

def NormedSpace.vsum (X : NormedSpace) : Nat → (Nat → X.carrier) → X.carrier
  | 0, _ => X.zero
  | n + 1, f => X.add (X.vsum n f) (f n)

theorem NormedSpace.norm_vsum_le (X : NormedSpace) (n : Nat) (f : Nat → X.carrier) :
    X.norm (X.vsum n f) ≤ finSum n (fun i => X.norm (f i)) := by
  induction n with
  | zero => simp only [NormedSpace.vsum, finSum, X.norm_zero]; exact R.le_refl 0
  | succ n ih =>
    simp only [NormedSpace.vsum, finSum]
    exact R.le_trans (X.norm_add_le _ _) (R.add_le_add ih (R.le_refl _))

def NormedSpace.IsCauchy (X : NormedSpace) (seq : Nat → X.carrier) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → X.norm (X.sub (seq m) (seq n)) < ε

def NormedSpace.Tendsto (X : NormedSpace) (seq : Nat → X.carrier) (L : X.carrier) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → X.norm (X.sub (seq n) L) < ε

def NormedSpace.HasSum (X : NormedSpace) (f : Nat → X.carrier) (s : X.carrier) : Prop :=
  X.Tendsto (fun n => X.vsum n f) s

structure BanachSpace extends NormedSpace where
  complete : ∀ seq : Nat → carrier, toNormedSpace.IsCauchy seq → ∃ L : carrier, toNormedSpace.Tendsto seq L

-- Bounded linear functionals X* (directly valued in R)
structure DualFun (X : NormedSpace) where
  toFun : X.carrier → R
  map_add : ∀ x y, toFun (X.add x y) = toFun x + toFun y
  map_smul : ∀ c x, toFun (X.smul c x) = c * toFun x
  bounded : ∃ C : R, 0 ≤ C ∧ ∀ x, R.abs (toFun x) ≤ C * X.norm x

theorem DualFun.map_zero {X : NormedSpace} (f : DualFun X) : f.toFun X.zero = 0 := by
  rw [← X.zero_smul X.zero, f.map_smul, R.zero_mul]

theorem DualFun.map_neg {X : NormedSpace} (f : DualFun X) (x : X.carrier) :
    f.toFun (X.neg x) = -(f.toFun x) := by
  rw [← X.neg_one_smul, f.map_smul, R.neg_mul, R.one_mul]

theorem DualFun.map_sub {X : NormedSpace} (f : DualFun X) (x y : X.carrier) :
    f.toFun (X.sub x y) = f.toFun x - f.toFun y := by
  unfold NormedSpace.sub; rw [f.map_add, f.map_neg]; rfl

theorem DualFun.map_vsum {X : NormedSpace} (f : DualFun X) (n : Nat) (g : Nat → X.carrier) :
    f.toFun (X.vsum n g) = finSum n (fun i => f.toFun (g i)) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih => simp only [NormedSpace.vsum, finSum, f.map_add, ih]

theorem DualFun.ext {X : NormedSpace} {f g : DualFun X} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [DualFun.mk.injEq]; funext x; exact h x

noncomputable def DualFun.opNorm {X : NormedSpace} (f : DualFun X) : R :=
  R.sup (fun r : R => ∃ x : X.carrier, X.norm x ≤ 1 ∧ r = R.abs (f.toFun x))

theorem DualFun.opNorm_nonneg {X : NormedSpace} (f : DualFun X) : 0 ≤ f.opNorm := by
  rcases f.bounded with ⟨C, hC0, hC⟩
  have hbdd : ∃ M : R, IsUpperBound (fun r : R => ∃ x : X.carrier, X.norm x ≤ 1 ∧ r = R.abs (f.toFun x)) M :=
    ⟨C, fun r ⟨x, hx1, hr⟩ => hr ▸ R.le_trans (hC x) (by
      have t := R.mul_le_mul_of_nonneg_left hx1 hC0; rw [R.mul_one] at t; exact t)⟩
  exact R.le_sup ⟨X.zero, by rw [X.norm_zero]; exact R.zero_lt_one.1, by rw [f.map_zero, R.abs_zero]⟩ hbdd

theorem DualFun.opNorm_le {X : NormedSpace} (f : DualFun X) {C : R} (hC0 : 0 ≤ C)
    (hC : ∀ x, R.abs (f.toFun x) ≤ C * X.norm x) : f.opNorm ≤ C := by
  apply R.sup_le ⟨0, X.zero, by rw [X.norm_zero]; exact R.zero_lt_one.1, by rw [f.map_zero, R.abs_zero]⟩
  intro r ⟨x, hx1, hr⟩
  rw [hr]
  exact R.le_trans (hC x) (by have t := R.mul_le_mul_of_nonneg_left hx1 hC0; rw [R.mul_one] at t; exact t)

theorem DualFun.abs_apply_le {X : NormedSpace} (f : DualFun X) (x : X.carrier) :
    R.abs (f.toFun x) ≤ f.opNorm * X.norm x := by
  rcases f.bounded with ⟨C, hC0, hC⟩
  have hbdd : ∃ M : R, IsUpperBound (fun r : R => ∃ y : X.carrier, X.norm y ≤ 1 ∧ r = R.abs (f.toFun y)) M :=
    ⟨C, fun r ⟨y, hy1, hr⟩ => hr ▸ R.le_trans (hC y) (by
      have t := R.mul_le_mul_of_nonneg_left hy1 hC0; rw [R.mul_one] at t; exact t)⟩
  by_cases hx0 : X.norm x = 0
  · have hxz : x = X.zero := X.norm_eq_zero x hx0
    rw [hxz, f.map_zero, R.abs_zero, X.norm_zero, R.mul_zero]; exact R.le_refl 0
  · have hxpos : 0 < X.norm x := ⟨X.norm_nonneg x, fun h => hx0 h.symm⟩
    let u := X.smul (R.inv (X.norm x)) x
    have hu1 : X.norm u ≤ 1 := by
      dsimp only [u]
      rw [X.norm_smul, R.abs_eq_self (R.inv_pos hxpos).1, R.inv_mul hx0]; exact R.le_refl 1
    have hle : R.abs (f.toFun u) ≤ f.opNorm := R.le_sup ⟨u, hu1, rfl⟩ hbdd
    dsimp only [u] at hle
    rw [f.map_smul, R.abs_mul, R.abs_eq_self (R.inv_pos hxpos).1] at hle
    have hm := R.mul_le_mul_of_nonneg_right hle hxpos.1
    rw [R.mul_comm (R.inv (X.norm x)) (R.abs (f.toFun x)), R.mul_assoc, R.inv_mul hx0, R.mul_one] at hm
    exact hm

def DualFun.zero (X : NormedSpace) : DualFun X :=
  ⟨fun _ => 0, fun _ _ => (R.add_zero 0).symm, fun _ _ => (R.mul_zero _).symm,
   ⟨0, R.le_refl 0, fun _ => by rw [R.abs_zero, R.zero_mul]; exact R.le_refl 0⟩⟩

noncomputable def DualFun.add {X : NormedSpace} (f g : DualFun X) : DualFun X :=
  ⟨fun x => f.toFun x + g.toFun x,
   fun x y => by
     rw [f.map_add, g.map_add]
     rw [R.add_assoc, ← R.add_assoc (f.toFun y) (g.toFun x), R.add_comm (f.toFun y) (g.toFun x),
         R.add_assoc (g.toFun x) (f.toFun y), ← R.add_assoc],
   fun c x => by rw [f.map_smul, g.map_smul]; exact (R.left_distrib c _ _).symm,
   ⟨f.opNorm + g.opNorm, by
     have t := R.add_le_add f.opNorm_nonneg g.opNorm_nonneg; rw [R.add_zero] at t; exact t,
    fun x => by
     rw [R.right_distrib]
     exact R.le_trans (R.abs_add _ _) (R.add_le_add (f.abs_apply_le x) (g.abs_apply_le x))⟩⟩

noncomputable def DualFun.neg {X : NormedSpace} (f : DualFun X) : DualFun X :=
  ⟨fun x => -(f.toFun x),
   fun x y => by rw [f.map_add]; exact R.neg_add _ _,
   fun c x => by rw [f.map_smul]; exact (R.mul_neg c _).symm,
   ⟨f.opNorm, f.opNorm_nonneg, fun x => by rw [R.abs_neg]; exact f.abs_apply_le x⟩⟩

noncomputable def DualFun.smul {X : NormedSpace} (c : R) (f : DualFun X) : DualFun X :=
  ⟨fun x => c * f.toFun x,
   fun x y => by rw [f.map_add]; exact R.left_distrib c _ _,
   fun a x => by rw [f.map_smul, ← R.mul_assoc, R.mul_comm c a, R.mul_assoc],
   ⟨R.abs c * f.opNorm, R.mul_nonneg (R.abs_nonneg c) f.opNorm_nonneg,
    fun x => by rw [R.abs_mul, R.mul_assoc]; exact R.mul_le_mul_of_nonneg_left (f.abs_apply_le x) (R.abs_nonneg c)⟩⟩

noncomputable def DualNormed (X : NormedSpace) : NormedSpace where
  carrier := DualFun X
  zero := DualFun.zero X
  add := DualFun.add
  neg := DualFun.neg
  smul := DualFun.smul
  norm := DualFun.opNorm
  add_comm := fun f g => DualFun.ext fun x => R.add_comm _ _
  add_assoc := fun f g h => DualFun.ext fun x => R.add_assoc _ _ _
  zero_add := fun f => DualFun.ext fun x => R.zero_add _
  add_neg := fun f => DualFun.ext fun x => R.add_neg _
  smul_add := fun c f g => DualFun.ext fun x => R.left_distrib _ _ _
  add_smul := fun a b f => DualFun.ext fun x => R.right_distrib _ _ _
  mul_smul := fun a b f => DualFun.ext fun x => R.mul_assoc _ _ _
  one_smul := fun f => DualFun.ext fun x => R.one_mul _
  norm_nonneg := DualFun.opNorm_nonneg
  norm_eq_zero := fun f hf => DualFun.ext fun x => by
    have h := f.abs_apply_le x
    rw [hf, R.zero_mul] at h
    exact R.abs_eq_zero.mp (R.le_antisymm h (R.abs_nonneg _))
  norm_smul := fun c f => by
    apply R.le_antisymm
    · apply DualFun.opNorm_le _ (R.mul_nonneg (R.abs_nonneg c) f.opNorm_nonneg)
      intro x; change R.abs (c * f.toFun x) ≤ (R.abs c * f.opNorm) * X.norm x
      rw [R.abs_mul, R.mul_assoc]
      exact R.mul_le_mul_of_nonneg_left (f.abs_apply_le x) (R.abs_nonneg c)
    · by_cases hc : c = 0
      · subst hc; rw [R.abs_zero, R.zero_mul]; exact DualFun.opNorm_nonneg _
      · have hcpos : 0 < R.abs c := ⟨R.abs_nonneg c, fun h0 => hc (R.abs_eq_zero.mp h0.symm)⟩
        have hle : f.opNorm ≤ (DualFun.smul c f).opNorm / R.abs c := by
          apply DualFun.opNorm_le f (R.div_nonneg (DualFun.opNorm_nonneg _) hcpos)
          intro x
          have h := (DualFun.smul c f).abs_apply_le x
          change R.abs (c * f.toFun x) ≤ (DualFun.smul c f).opNorm * X.norm x at h
          rw [R.abs_mul] at h
          apply R.le_of_mul_le_mul_left hcpos
          have hrhs : R.abs c * ((DualFun.smul c f).opNorm / R.abs c * X.norm x) =
              (DualFun.smul c f).opNorm * X.norm x := by
            rw [← R.mul_assoc, R.mul_comm (R.abs c), R.div_mul_cancel (fun h0 => hcpos.2 h0.symm)]
          rw [hrhs]; exact h
        have hm := R.mul_le_mul_of_nonneg_left hle hcpos.1
        rw [R.mul_comm (R.abs c) (_ / R.abs c), R.div_mul_cancel (fun h0 => hcpos.2 h0.symm)] at hm
        exact hm
  norm_add_le := fun f g => by
    apply DualFun.opNorm_le _ (by have t := R.add_le_add f.opNorm_nonneg g.opNorm_nonneg; rw [R.add_zero] at t; exact t)
    intro x; change R.abs (f.toFun x + g.toFun x) ≤ (f.opNorm + g.opNorm) * X.norm x
    rw [R.right_distrib]
    exact R.le_trans (R.abs_add _ _) (R.add_le_add (f.abs_apply_le x) (g.abs_apply_le x))

-- Completeness of X* (dual of any normed space is a Banach space!)
private theorem DualNormed.complete (X : NormedSpace) (seq : Nat → DualFun X)
    (hseq : (DualNormed X).IsCauchy seq) : ∃ L : DualFun X, (DualNormed X).Tendsto seq L := by
  have hpt : ∀ x : X.carrier, IsCauchyR (fun n => (seq n).toFun x) := fun x ε hε => by
    by_cases hx0 : X.norm x = 0
    · refine ⟨0, fun m n _ _ => ?_⟩
      dsimp only
      have hxz := X.norm_eq_zero x hx0
      rw [hxz, (seq m).map_zero, (seq n).map_zero, R.sub_self, R.abs_zero]; exact hε
    · have hxpos : 0 < X.norm x := ⟨X.norm_nonneg x, fun h => hx0 h.symm⟩
      rcases hseq (ε / X.norm x) (R.div_pos hε hxpos) with ⟨N, hN⟩
      refine ⟨N, fun m n hm hn => ?_⟩
      have h1 := DualFun.abs_apply_le (DualFun.add (seq m) (DualFun.neg (seq n))) x
      change R.abs ((seq m).toFun x + -((seq n).toFun x)) ≤
        (DualNormed X).norm ((DualNormed X).sub (seq m) (seq n)) * X.norm x at h1
      have h2 := R.mul_lt_mul_of_pos_right (hN m n hm hn) hxpos
      rw [R.div_mul_cancel hx0] at h2
      exact R.lt_of_le_of_lt h1 h2
  let limFun : X.carrier → R := fun x => Classical.choose (R.cauchy_converges (hpt x))
  have hlim : ∀ x : X.carrier, TendstoR (fun n => (seq n).toFun x) (limFun x) :=
    fun x => Classical.choose_spec (R.cauchy_converges (hpt x))
  have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
  have h2half : ∀ ε : R, ε / 2 + ε / 2 = ε := fun ε => by
    change ε * R.inv 2 + ε * R.inv 2 = ε; rw [← R.left_distrib]
    have h2eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
    have h3 : R.inv 2 + R.inv 2 = 1 := by
      have t := R.mul_inv (fun h0 => h2pos.2 h0.symm); rw [h2eq, R.right_distrib, R.one_mul] at t; exact t
    rw [h3, R.mul_one]
  have huniq : ∀ (g : Nat → R) (u v : R), TendstoR g u → TendstoR g v → u = v := fun g u v hu hv => by
    have hle : ∀ a b : R, TendstoR g a → TendstoR g b → a ≤ b := fun a b ha hb => by
      apply R.le_of_forall_pos_le_add; intro ε hε
      rcases ha (ε / 2) (R.div_pos hε h2pos) with ⟨N1, hN1⟩
      rcases hb (ε / 2) (R.div_pos hε h2pos) with ⟨N2, hN2⟩
      let N := Nat.max N1 N2
      have htri := R.abs_sub_triangle a (g N) b
      rw [R.abs_sub_comm a (g N)] at htri
      have hsum : R.abs (g N - a) + R.abs (g N - b) < ε := by
        rw [← h2half ε]; exact R.add_lt_add (hN1 N (Nat.le_max_left _ _)) (hN2 N (Nat.le_max_right _ _))
      have hab := R.lt_of_le_of_lt htri hsum
      have t := R.add_le_add_left (R.abs_le.mp hab.1).2 b
      rw [R.add_comm b, R.sub_add_cancel] at t; exact t
    exact R.le_antisymm (hle u v hu hv) (hle v u hv hu)
  have hbdd_seq : ∃ C : R, 0 ≤ C ∧ ∀ n : Nat, (seq n).opNorm ≤ C := by
    rcases hseq 1 R.zero_lt_one with ⟨N, hN⟩
    have hfin : ∀ k : Nat, ∃ M : R, 0 ≤ M ∧ ∀ i, i ≤ k → (seq i).opNorm ≤ M := fun k => by
      induction k with
      | zero => exact ⟨(seq 0).opNorm, (seq 0).opNorm_nonneg, fun i hi => by
          have hi0 : i = 0 := by omega
          rw [hi0]; exact R.le_refl _⟩
      | succ k ih =>
        rcases ih with ⟨M, hM0, hM⟩
        refine ⟨R.max M (seq (k + 1)).opNorm, ?_, fun i hi => ?_⟩
        · unfold R.max; split; exact (seq (k + 1)).opNorm_nonneg; exact hM0
        · by_cases hik : i ≤ k
          · exact R.le_trans (hM i hik) (by unfold R.max; split; assumption; exact R.le_refl M)
          · have hik1 : i = k + 1 := by omega
            rw [hik1]; unfold R.max; split; exact R.le_refl _; next h => exact (R.not_le.mp h).1
    rcases hfin N with ⟨M, hM0, hM⟩
    refine ⟨M + 1, by have t := R.add_le_add hM0 R.zero_lt_one.1; rw [R.add_zero] at t; exact t, fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact R.le_trans (hM n hn) (by have t := R.add_le_add_left R.zero_lt_one.1 M; rw [R.add_zero] at t; exact t)
    · have hge : N ≤ n := by omega
      have htri := (DualNormed X).norm_add_le ((DualNormed X).sub (seq n) (seq N)) (seq N)
      have heq : (DualNormed X).add ((DualNormed X).sub (seq n) (seq N)) (seq N) = seq n :=
        DualFun.ext fun x => R.sub_add_cancel _ _
      rw [heq] at htri
      exact R.le_trans htri (by rw [R.add_comm M 1]; exact R.add_le_add (hN n N hge (Nat.le_refl N)).1 (hM N (Nat.le_refl N)))
  rcases hbdd_seq with ⟨C, hC0, hC⟩
  have hlin_add : ∀ x y, limFun (X.add x y) = limFun x + limFun y := fun x y => by
    apply huniq (fun n => (seq n).toFun x + (seq n).toFun y)
    · have heq : (fun n => (seq n).toFun x + (seq n).toFun y) = (fun n => (seq n).toFun (X.add x y)) :=
        funext fun n => ((seq n).map_add x y).symm
      rw [heq]; exact hlim (X.add x y)
    · intro ε hε
      rcases hlim x (ε / 2) (R.div_pos hε h2pos) with ⟨N1, hN1⟩
      rcases hlim y (ε / 2) (R.div_pos hε h2pos) with ⟨N2, hN2⟩
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      have heq : ((seq n).toFun x + (seq n).toFun y) - (limFun x + limFun y) =
          ((seq n).toFun x - limFun x) + ((seq n).toFun y - limFun y) := by
        rw [R.sub_eq_add_neg, R.neg_add, R.add_assoc, ← R.add_assoc ((seq n).toFun y) (-limFun x),
            R.add_comm ((seq n).toFun y) (-limFun x), R.add_assoc (-limFun x), ← R.add_assoc,
            ← R.sub_eq_add_neg, ← R.sub_eq_add_neg]
      rw [heq]
      have hsum : R.abs ((seq n).toFun x - limFun x) + R.abs ((seq n).toFun y - limFun y) < ε := by
        rw [← h2half ε]
        exact R.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
          (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
      exact R.lt_of_le_of_lt (R.abs_add _ _) hsum
  have hlin_smul : ∀ c x, limFun (X.smul c x) = c * limFun x := fun c x => by
    apply huniq (fun n => c * (seq n).toFun x)
    · have heq : (fun n => c * (seq n).toFun x) = (fun n => (seq n).toFun (X.smul c x)) :=
        funext fun n => ((seq n).map_smul c x).symm
      rw [heq]; exact hlim (X.smul c x)
    · intro ε hε
      by_cases hc : c = 0
      · refine ⟨0, fun n _ => ?_⟩
        dsimp only
        rw [hc, R.zero_mul, R.zero_mul, R.sub_self, R.abs_zero]; exact hε
      · have hcpos : 0 < R.abs c := ⟨R.abs_nonneg c, fun h0 => hc (R.abs_eq_zero.mp h0.symm)⟩
        rcases hlim x (ε / R.abs c) (R.div_pos hε hcpos) with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        rw [← R.mul_sub, R.abs_mul]
        have hm := R.mul_lt_mul_of_pos_left (hN n hn) hcpos
        rw [R.mul_comm (R.abs c) (ε / R.abs c), R.div_mul_cancel (fun h0 => hcpos.2 h0.symm)] at hm
        exact hm
  have hbdd_lim : ∀ x, R.abs (limFun x) ≤ C * X.norm x := fun x => by
    apply R.le_of_forall_pos_le_add; intro ε hε
    rcases hlim x ε hε with ⟨N, hN⟩
    have h1 := R.abs_sub_triangle (limFun x) ((seq N).toFun x) 0
    have hsub0 : ∀ a : R, a - 0 = a := fun a => by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    rw [R.abs_sub_comm (limFun x) ((seq N).toFun x), hsub0, hsub0] at h1
    have h2 := R.le_trans ((seq N).abs_apply_le x) (R.mul_le_mul_of_nonneg_right (hC N) (X.norm_nonneg x))
    rw [R.add_comm (C * X.norm x) ε]
    exact R.le_trans h1 (R.add_le_add (hN N (Nat.le_refl N)).1 h2)
  let L : DualFun X := ⟨limFun, hlin_add, hlin_smul, ⟨C, hC0, hbdd_lim⟩⟩
  refine ⟨L, fun ε hε => ?_⟩
  rcases hseq (ε / 2) (R.div_pos hε h2pos) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hop_le : (DualNormed X).norm ((DualNormed X).sub (seq n) L) ≤ ε / 2 := by
    apply DualFun.opNorm_le _ (R.div_nonneg hε.1 h2pos)
    intro x
    apply R.le_of_forall_pos_le_add; intro δ hδ
    rcases hlim x δ hδ with ⟨M, hM⟩
    let m := Nat.max N M
    change R.abs ((seq n).toFun x + -limFun x) ≤ ε / 2 * X.norm x + δ
    have htri := R.abs_sub_triangle ((seq n).toFun x) ((seq m).toFun x) (limFun x)
    have h1 := DualFun.abs_apply_le (DualFun.add (seq n) (DualFun.neg (seq m))) x
    change R.abs ((seq n).toFun x + -((seq m).toFun x)) ≤
      (DualNormed X).norm ((DualNormed X).sub (seq n) (seq m)) * X.norm x at h1
    have h2 := R.mul_le_mul_of_nonneg_right (hN n m hn (Nat.le_max_left _ _)).1 (X.norm_nonneg x)
    exact R.le_trans htri (R.add_le_add (R.le_trans h1 h2) (hM m (Nat.le_max_right _ _)).1)
  have hlt : ε / 2 < ε := by
    have t := R.add_lt_add_left (R.div_pos hε h2pos) (ε / 2)
    rw [R.add_zero, h2half ε] at t; exact t
  exact R.lt_of_le_of_lt hop_le hlt

noncomputable def DualBanach (X : NormedSpace) : BanachSpace where
  toNormedSpace := DualNormed X
  complete := DualNormed.complete X

-- Finite-rank bounded linear operators F(X, X)
structure FiniteRankOp (X : NormedSpace) where
  rank : Nat
  funcs : Nat → DualFun X
  vecs : Nat → X.carrier

def FiniteRankOp.apply {X : NormedSpace} (T : FiniteRankOp X) (x : X.carrier) : X.carrier :=
  X.vsum T.rank (fun i => X.smul ((T.funcs i).toFun x) (T.vecs i))

-- Real Hahn-Banach Separation Theorem via Bourbaki-Witt
private structure SubspaceExt (V : NormedSpace) where
  dom : V.carrier → Prop
  hzero : dom V.zero
  hadd : ∀ x y, dom x → dom y → dom (V.add x y)
  hsmul : ∀ c x, dom x → dom (V.smul c x)
  fn : V.carrier → R
  hfn_add : ∀ x y, dom x → dom y → fn (V.add x y) = fn x + fn y
  hfn_smul : ∀ c x, dom x → fn (V.smul c x) = c * fn x
  hfn_bound : ∀ x, dom x → R.abs (fn x) ≤ V.norm x
  hfn_out : ∀ x, ¬dom x → fn x = 0

private def SubspaceExt.le {V : NormedSpace} (e₁ e₂ : SubspaceExt V) : Prop :=
  (∀ x, e₁.dom x → e₂.dom x) ∧ (∀ x, e₁.dom x → e₁.fn x = e₂.fn x)

private theorem SubspaceExt.ext {V : NormedSpace} {e₁ e₂ : SubspaceExt V}
    (h1 : SubspaceExt.le e₁ e₂) (h2 : SubspaceExt.le e₂ e₁) : e₁ = e₂ := by
  have hdom : e₁.dom = e₂.dom := funext fun x => propext ⟨h1.1 x, h2.1 x⟩
  have hfn : e₁.fn = e₂.fn := funext fun x => by
    by_cases hx : e₁.dom x
    · exact h1.2 x hx
    · have hx2 : ¬e₂.dom x := fun h => hx (h2.1 x h)
      rw [e₁.hfn_out x hx, e₂.hfn_out x hx2]
  cases e₁; cases e₂; simp only [SubspaceExt.mk.injEq]; exact ⟨hdom, hfn⟩

private theorem SubspaceExt.extendOne {V : NormedSpace} (e : SubspaceExt V)
    (z : V.carrier) (hz : ¬e.dom z) :
    ∃ e' : SubspaceExt V, SubspaceExt.le e e' ∧ e'.dom z := by
  -- Choose c = sup { e.fn y - V.norm (y - z) | y ∈ e.dom }
  let P : R → Prop := fun r => ∃ y : V.carrier, e.dom y ∧ r = e.fn y - V.norm (V.sub y z)
  have hne : ∃ r : R, P r := ⟨e.fn V.zero - V.norm (V.sub V.zero z), V.zero, e.hzero, rfl⟩
  have hpair : ∀ x y : V.carrier, e.dom x → e.dom y →
      e.fn y - V.norm (V.sub y z) ≤ V.norm (V.add x z) - e.fn x := fun x y hx hy => by
    have hxy : e.fn x + e.fn y ≤ V.norm (V.add x y) := by
      rw [← e.hfn_add x y hx hy]; exact R.le_trans (R.le_abs _) (e.hfn_bound _ (e.hadd x y hx hy))
    have htri : V.norm (V.add x y) ≤ V.norm (V.add x z) + V.norm (V.sub y z) := by
      have heq : V.add x y = V.add (V.add x z) (V.sub y z) := by
        unfold NormedSpace.sub
        rw [← V.add_assoc (V.add x z) y (V.neg z), V.add_assoc x z y, V.add_comm z y,
            ← V.add_assoc x y z, V.add_assoc (V.add x y) z (V.neg z), V.add_neg, V.add_zero]
      rw [heq]; exact V.norm_add_le _ _
    have hle := R.le_trans hxy htri
    have t := R.add_le_add_left hle (-e.fn x + -V.norm (V.sub y z))
    have e1 : (-e.fn x + -V.norm (V.sub y z)) + (e.fn x + e.fn y) = e.fn y - V.norm (V.sub y z) := by
      rw [R.add_comm (-e.fn x), R.add_assoc (-V.norm (V.sub y z)), ← R.add_assoc (-e.fn x) (e.fn x),
          R.neg_add_cancel, R.zero_add, R.add_comm]; rfl
    have e2 : (-e.fn x + -V.norm (V.sub y z)) + (V.norm (V.add x z) + V.norm (V.sub y z)) =
        V.norm (V.add x z) - e.fn x := by
      rw [R.add_assoc (-e.fn x), ← R.add_assoc (-V.norm (V.sub y z)), R.add_comm (-V.norm (V.sub y z)),
          R.add_assoc (V.norm (V.add x z)), R.neg_add_cancel, R.add_zero, R.add_comm]; rfl
    rw [e1, e2] at t; exact t
  have hbdd : ∃ M : R, IsUpperBound P M :=
    ⟨V.norm (V.add V.zero z) - e.fn V.zero, fun r ⟨y, hy, hr⟩ => hr ▸ hpair V.zero y e.hzero hy⟩
  let c : R := R.sup P
  have hc_ge : ∀ y, e.dom y → e.fn y - V.norm (V.sub y z) ≤ c :=
    fun y hy => R.le_sup ⟨y, hy, rfl⟩ hbdd
  have hc_le : ∀ x, e.dom x → c ≤ V.norm (V.add x z) - e.fn x :=
    fun x hx => R.sup_le hne (fun r ⟨y, hy, hr⟩ => hr ▸ hpair x y hx hy)
  -- Uniqueness of representation x + t • z
  have huniq : ∀ x₁ x₂ : V.carrier, ∀ t₁ t₂ : R, e.dom x₁ → e.dom x₂ →
      V.add x₁ (V.smul t₁ z) = V.add x₂ (V.smul t₂ z) → x₁ = x₂ ∧ t₁ = t₂ := fun x₁ x₂ t₁ t₂ hx₁ hx₂ heq => by
    have ht : t₁ = t₂ := Classical.byContradiction fun hne => by
      have hdiff_ne : t₁ - t₂ ≠ 0 := fun h0 => hne (by
        have t := congrArg (fun w => w + t₂) h0; rw [R.sub_add_cancel, R.zero_add] at t; exact t)
      have hz_eq : V.smul (t₁ - t₂) z = V.sub x₂ x₁ := by
        have h1 : V.add (V.smul t₁ z) (V.neg (V.smul t₂ z)) = V.add x₂ (V.neg x₁) := by
          have t := congrArg (fun w => V.add (V.neg x₁) (V.add w (V.neg (V.smul t₂ z)))) heq
          rw [V.add_assoc x₁, ← V.add_assoc (V.neg x₁) x₁, V.neg_add, V.zero_add,
              V.add_assoc x₂ (V.smul t₂ z), V.add_neg, V.add_zero, V.add_comm (V.neg x₁) x₂] at t
          exact t
        rw [R.sub_eq_add_neg, V.add_smul, V.neg_smul]; exact h1
      have hdom_diff : e.dom (V.sub x₂ x₁) := by
        unfold NormedSpace.sub; rw [← V.neg_one_smul]; exact e.hadd x₂ _ hx₂ (e.hsmul (-1) x₁ hx₁)
      have hdom_z : e.dom z := by
        have h1 := e.hsmul (R.inv (t₁ - t₂)) (V.sub x₂ x₁) hdom_diff
        rw [← hz_eq, ← V.mul_smul, R.inv_mul hdiff_ne, V.one_smul] at h1; exact h1
      exact hz hdom_z
    refine ⟨?_, ht⟩
    rw [ht] at heq
    have t := congrArg (fun w => V.add w (V.neg (V.smul t₂ z))) heq
    rw [V.add_assoc, V.add_neg, V.add_zero, V.add_assoc, V.add_neg, V.add_zero] at t; exact t
  let dom' : V.carrier → Prop := fun w => ∃ x : V.carrier, e.dom x ∧ ∃ t : R, w = V.add x (V.smul t z)
  let fn' : V.carrier → R := fun w =>
    if h : dom' w then
      let x := Classical.choose h
      let t := Classical.choose (Classical.choose_spec h).2
      e.fn x + t * c
    else 0
  have hfn'_eq : ∀ x : V.carrier, e.dom x → ∀ t : R, fn' (V.add x (V.smul t z)) = e.fn x + t * c :=
    fun x hx t => by
      have hw : dom' (V.add x (V.smul t z)) := ⟨x, hx, t, rfl⟩
      dsimp only [fn']; simp only [hw, ↓reduceDIte]
      have hx' := (Classical.choose_spec hw).1
      have heq := Classical.choose_spec (Classical.choose_spec hw).2
      have hpair_eq := huniq x (Classical.choose hw) t (Classical.choose (Classical.choose_spec hw).2) hx hx' heq
      rw [← hpair_eq.2]; congr 1; exact congrArg e.fn hpair_eq.1.symm
  -- Verify norm bound |e.fn x + t * c| ≤ V.norm (x + t • z)
  have hbound' : ∀ x : V.carrier, e.dom x → ∀ t : R, R.abs (e.fn x + t * c) ≤ V.norm (V.add x (V.smul t z)) :=
    fun x hx t => by
      by_cases ht0 : t = 0
      · subst ht0; rw [R.zero_mul, R.add_zero, V.zero_smul, V.add_zero]; exact e.hfn_bound x hx
      · rcases R.le_total 0 t with ht_pos | ht_neg
        · have ht : 0 < t := ⟨ht_pos, fun h => ht0 h.symm⟩
          have hti : 0 < R.inv t := R.inv_pos ht
          let y := V.smul (R.inv t) x
          have hy : e.dom y := e.hsmul (R.inv t) x hx
          have hnorm_y : V.norm (V.add y z) = R.inv t * V.norm (V.add x (V.smul t z)) := by
            have heq : V.add y z = V.smul (R.inv t) (V.add x (V.smul t z)) := by
              rw [V.smul_add, ← V.mul_smul, R.inv_mul ht0, V.one_smul]
            rw [heq, V.norm_smul, R.abs_eq_self hti.1]
          have hfn_y : e.fn y = R.inv t * e.fn x := e.hfn_smul (R.inv t) x hx
          rw [R.abs_le]; constructor
          · -- -V.norm (x + t z) ≤ e.fn x + t c  <=>  e.fn (-y) - V.norm (-y - z) ≤ c
            have hny : e.dom (V.neg y) := by rw [← V.neg_one_smul]; exact e.hsmul (-1) y hy
            have h1 := hc_ge (V.neg y) hny
            have hsub_eq : V.norm (V.sub (V.neg y) z) = V.norm (V.add y z) := by
              rw [← V.norm_neg]; congr 1
              unfold NormedSpace.sub
              have hneg_neg : ∀ w : V.carrier, V.neg (V.neg w) = w := fun w => by
                rw [← V.neg_one_smul (V.neg w), ← V.neg_one_smul w, ← V.mul_smul,
                    R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul, V.one_smul]
              rw [← V.neg_one_smul (V.add (V.neg y) (V.neg z)), V.smul_add,
                  V.neg_one_smul, V.neg_one_smul, hneg_neg y, hneg_neg z]
            have hfn_ny : e.fn (V.neg y) = -(e.fn y) := by
              rw [← V.neg_one_smul, e.hfn_smul (-1) y hy, R.neg_mul, R.one_mul]
            rw [hsub_eq, hfn_ny, hnorm_y, hfn_y] at h1
            have hm := R.mul_le_mul_of_nonneg_left h1 ht.1
            rw [R.mul_sub, R.mul_neg, ← R.mul_assoc, ← R.mul_assoc, R.mul_inv ht0, R.one_mul, R.one_mul] at hm
            have t2 := R.add_le_add_left hm (e.fn x)
            have e1 : e.fn x + (-e.fn x - V.norm (V.add x (V.smul t z))) = -V.norm (V.add x (V.smul t z)) := by
              rw [R.sub_eq_add_neg, ← R.add_assoc, R.add_neg, R.zero_add]
            rw [e1] at t2; exact t2
          · -- e.fn x + t c ≤ V.norm (x + t z)  <=>  c ≤ V.norm (y + z) - e.fn y
            have h1 := hc_le y hy
            rw [hnorm_y, hfn_y] at h1
            have hm := R.mul_le_mul_of_nonneg_left h1 ht.1
            rw [R.mul_sub, ← R.mul_assoc, ← R.mul_assoc, R.mul_inv ht0, R.one_mul, R.one_mul] at hm
            have t2 := R.add_le_add_left hm (e.fn x)
            rw [R.add_comm (e.fn x) (V.norm (V.add x (V.smul t z)) - e.fn x), R.sub_add_cancel] at t2
            exact t2
        · -- t < 0: reduce to -t > 0 by negating x and t
          have hnt : 0 < -t := by
            have t1 := R.neg_le_neg ht_neg; rw [R.neg_zero] at t1
            exact ⟨t1, fun h => ht0 (by
              have t2 := congrArg (fun w : R => -w) h
              rw [R.neg_neg, R.neg_zero] at t2; exact t2.symm)⟩
          have hnt_ne : -t ≠ 0 := fun h0 => hnt.2 h0.symm
          have hnx : e.dom (V.neg x) := by rw [← V.neg_one_smul]; exact e.hsmul (-1) x hx
          have hnti : 0 < R.inv (-t) := R.inv_pos hnt
          let y := V.smul (R.inv (-t)) (V.neg x)
          have hy : e.dom y := e.hsmul (R.inv (-t)) (V.neg x) hnx
          have hneg_w : V.neg (V.add x (V.smul t z)) = V.add (V.neg x) (V.smul (-t) z) := by
            rw [← V.neg_one_smul (V.add x (V.smul t z)), V.smul_add, V.neg_one_smul, ← V.mul_smul, R.neg_mul, R.one_mul]
          have hnorm_y : V.norm (V.add y z) = R.inv (-t) * V.norm (V.add x (V.smul t z)) := by
            have heq : V.add y z = V.smul (R.inv (-t)) (V.add (V.neg x) (V.smul (-t) z)) := by
              rw [V.smul_add, ← V.mul_smul, R.inv_mul hnt_ne, V.one_smul]
            rw [heq, V.norm_smul, R.abs_eq_self hnti.1, ← hneg_w, V.norm_neg]
          have hfn_y : e.fn y = R.inv (-t) * -(e.fn x) := by
            rw [e.hfn_smul (R.inv (-t)) (V.neg x) hnx, ← V.neg_one_smul x, e.hfn_smul (-1) x hx, R.neg_mul, R.one_mul]
          have heq_abs : R.abs (e.fn x + t * c) = R.abs (-(e.fn x) + (-t) * c) := by
            rw [← R.abs_neg]; congr 1; rw [R.neg_add, R.neg_mul]
          rw [heq_abs, R.abs_le]; constructor
          · have hny : e.dom (V.neg y) := by rw [← V.neg_one_smul]; exact e.hsmul (-1) y hy
            have h1 := hc_ge (V.neg y) hny
            have hsub_eq : V.norm (V.sub (V.neg y) z) = V.norm (V.add y z) := by
              rw [← V.norm_neg]; congr 1
              unfold NormedSpace.sub
              have hneg_neg : ∀ w : V.carrier, V.neg (V.neg w) = w := fun w => by
                rw [← V.neg_one_smul (V.neg w), ← V.neg_one_smul w, ← V.mul_smul,
                    R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul, V.one_smul]
              rw [← V.neg_one_smul (V.add (V.neg y) (V.neg z)), V.smul_add,
                  V.neg_one_smul, V.neg_one_smul, hneg_neg y, hneg_neg z]
            have hfn_ny : e.fn (V.neg y) = -(e.fn y) := by
              rw [← V.neg_one_smul, e.hfn_smul (-1) y hy, R.neg_mul, R.one_mul]
            rw [hsub_eq, hfn_ny, hnorm_y, hfn_y] at h1
            have hm := R.mul_le_mul_of_nonneg_left h1 hnt.1
            rw [R.mul_sub, R.mul_neg, ← R.mul_assoc, ← R.mul_assoc, R.mul_inv hnt_ne, R.one_mul, R.one_mul] at hm
            have t2 := R.add_le_add_left hm (-e.fn x)
            have e1 : -e.fn x + (-(-e.fn x) - V.norm (V.add x (V.smul t z))) = -V.norm (V.add x (V.smul t z)) := by
              rw [R.sub_eq_add_neg, ← R.add_assoc, R.add_neg, R.zero_add]
            rw [e1] at t2; exact t2
          · have h1 := hc_le y hy
            rw [hnorm_y, hfn_y] at h1
            have hm := R.mul_le_mul_of_nonneg_left h1 hnt.1
            rw [R.mul_sub, ← R.mul_assoc, ← R.mul_assoc, R.mul_inv hnt_ne, R.one_mul, R.one_mul] at hm
            have t2 := R.add_le_add_left hm (-e.fn x)
            rw [R.add_comm (-e.fn x) (V.norm (V.add x (V.smul t z)) - -e.fn x), R.sub_add_cancel] at t2
            exact t2
  refine ⟨{
    dom := dom'
    hzero := ⟨V.zero, e.hzero, 0, by rw [V.zero_smul, V.add_zero]⟩
    hadd := fun w₁ w₂ ⟨x₁, hx₁, t₁, hw₁⟩ ⟨x₂, hx₂, t₂, hw₂⟩ =>
      ⟨V.add x₁ x₂, e.hadd x₁ x₂ hx₁ hx₂, t₁ + t₂, by
        rw [hw₁, hw₂, V.add_smul, V.add_assoc x₁ (V.smul t₁ z),
            ← V.add_assoc (V.smul t₁ z) x₂, V.add_comm (V.smul t₁ z) x₂,
            V.add_assoc x₂ (V.smul t₁ z), ← V.add_assoc x₁ x₂]⟩
    hsmul := fun a w ⟨x, hx, t, hw⟩ =>
      ⟨V.smul a x, e.hsmul a x hx, a * t, by rw [hw, V.smul_add, V.mul_smul]⟩
    fn := fn'
    hfn_add := fun w₁ w₂ ⟨x₁, hx₁, t₁, hw₁⟩ ⟨x₂, hx₂, t₂, hw₂⟩ => by
      have heq : V.add w₁ w₂ = V.add (V.add x₁ x₂) (V.smul (t₁ + t₂) z) := by
        rw [hw₁, hw₂, V.add_smul, V.add_assoc x₁ (V.smul t₁ z),
            ← V.add_assoc (V.smul t₁ z) x₂, V.add_comm (V.smul t₁ z) x₂,
            V.add_assoc x₂ (V.smul t₁ z), ← V.add_assoc x₁ x₂]
      rw [heq, hw₁, hw₂, hfn'_eq _ (e.hadd x₁ x₂ hx₁ hx₂), hfn'_eq x₁ hx₁ t₁, hfn'_eq x₂ hx₂ t₂,
          e.hfn_add x₁ x₂ hx₁ hx₂, R.right_distrib]
      rw [R.add_assoc (e.fn x₁), ← R.add_assoc (e.fn x₂) (t₁ * c), R.add_comm (e.fn x₂) (t₁ * c),
          R.add_assoc (t₁ * c) (e.fn x₂), ← R.add_assoc (e.fn x₁)]
    hfn_smul := fun a w ⟨x, hx, t, hw⟩ => by
      have heq : V.smul a w = V.add (V.smul a x) (V.smul (a * t) z) := by
        rw [hw, V.smul_add, V.mul_smul]
      rw [heq, hw, hfn'_eq _ (e.hsmul a x hx), hfn'_eq x hx t, e.hfn_smul a x hx,
          R.left_distrib, R.mul_assoc]
    hfn_bound := fun w ⟨x, hx, t, hw⟩ => by rw [hw, hfn'_eq x hx t]; exact hbound' x hx t
    hfn_out := fun w hnw => by dsimp only [fn']; simp only [hnw, ↓reduceDIte]
  }, ⟨⟨fun x hx => ⟨x, hx, 0, by rw [V.zero_smul, V.add_zero]⟩, fun x hx => by
      have heq : x = V.add x (V.smul 0 z) := by rw [V.zero_smul, V.add_zero]
      have h1 := hfn'_eq x hx 0
      rw [← heq, R.zero_mul, R.add_zero] at h1; exact h1.symm⟩,
    ⟨V.zero, e.hzero, 1, by rw [V.one_smul, V.zero_add]⟩⟩⟩

theorem hahn_banach_sep (V : NormedSpace) (M : V.carrier → Prop)
    (hM_zero : M V.zero)
    (hM_add : ∀ x y, M x → M y → M (V.add x y))
    (hM_smul : ∀ c x, M x → M (V.smul c x))
    (v₀ : V.carrier) (d : R) (hd : 0 < d)
    (hdist : ∀ m, M m → d ≤ V.norm (V.sub v₀ m)) :
    ∃ Λ : DualFun V, Λ.opNorm ≤ 1 ∧ (∀ m, M m → Λ.toFun m = 0) ∧ d ≤ Λ.toFun v₀ := by
  -- Step 1: Initial extension e₀ on M + R • v₀
  have huniq₀ : ∀ m₁ m₂ : V.carrier, ∀ t₁ t₂ : R, M m₁ → M m₂ →
      V.add m₁ (V.smul t₁ v₀) = V.add m₂ (V.smul t₂ v₀) → m₁ = m₂ ∧ t₁ = t₂ := fun m₁ m₂ t₁ t₂ hm₁ hm₂ heq => by
    have ht : t₁ = t₂ := Classical.byContradiction fun hne => by
      have hdiff_ne : t₁ - t₂ ≠ 0 := fun h0 => hne (by
        have t := congrArg (fun w => w + t₂) h0; rw [R.sub_add_cancel, R.zero_add] at t; exact t)
      have hv_eq : V.smul (t₁ - t₂) v₀ = V.sub m₂ m₁ := by
        have h1 : V.add (V.smul t₁ v₀) (V.neg (V.smul t₂ v₀)) = V.add m₂ (V.neg m₁) := by
          have t := congrArg (fun w => V.add (V.neg m₁) (V.add w (V.neg (V.smul t₂ v₀)))) heq
          rw [V.add_assoc m₁, ← V.add_assoc (V.neg m₁) m₁, V.neg_add, V.zero_add,
              V.add_assoc m₂ (V.smul t₂ v₀), V.add_neg, V.add_zero, V.add_comm (V.neg m₁) m₂] at t
          exact t
        rw [R.sub_eq_add_neg, V.add_smul, V.neg_smul]; exact h1
      have hM_diff : M (V.sub m₂ m₁) := by
        unfold NormedSpace.sub; rw [← V.neg_one_smul]; exact hM_add m₂ _ hm₂ (hM_smul (-1) m₁ hm₁)
      have hM_v0 : M v₀ := by
        have h1 := hM_smul (R.inv (t₁ - t₂)) (V.sub m₂ m₁) hM_diff
        rw [← hv_eq, ← V.mul_smul, R.inv_mul hdiff_ne, V.one_smul] at h1; exact h1
      have hle := hdist v₀ hM_v0
      unfold NormedSpace.sub at hle
      rw [V.add_neg, V.norm_zero] at hle
      exact (R.lt_iff_le_not_le.mp hd).2 hle
    refine ⟨?_, ht⟩
    rw [ht] at heq
    have t := congrArg (fun w => V.add w (V.neg (V.smul t₂ v₀))) heq
    rw [V.add_assoc, V.add_neg, V.add_zero, V.add_assoc, V.add_neg, V.add_zero] at t; exact t
  let dom₀ : V.carrier → Prop := fun w => ∃ m : V.carrier, M m ∧ ∃ t : R, w = V.add m (V.smul t v₀)
  let fn₀ : V.carrier → R := fun w =>
    if h : dom₀ w then Classical.choose (Classical.choose_spec h).2 * d else 0
  have hfn₀_eq : ∀ m : V.carrier, M m → ∀ t : R, fn₀ (V.add m (V.smul t v₀)) = t * d := fun m hm t => by
    have hw : dom₀ (V.add m (V.smul t v₀)) := ⟨m, hm, t, rfl⟩
    dsimp only [fn₀]; simp only [hw, ↓reduceDIte]
    have hm' := (Classical.choose_spec hw).1
    have heq := Classical.choose_spec (Classical.choose_spec hw).2
    have hpair_eq := huniq₀ m (Classical.choose hw) t (Classical.choose (Classical.choose_spec hw).2) hm hm' heq
    rw [← hpair_eq.2]
  let e₀ : SubspaceExt V := {
    dom := dom₀
    hzero := ⟨V.zero, hM_zero, 0, by rw [V.zero_smul, V.add_zero]⟩
    hadd := fun w₁ w₂ ⟨m₁, hm₁, t₁, hw₁⟩ ⟨m₂, hm₂, t₂, hw₂⟩ =>
      ⟨V.add m₁ m₂, hM_add m₁ m₂ hm₁ hm₂, t₁ + t₂, by
        rw [hw₁, hw₂, V.add_smul, V.add_assoc m₁ (V.smul t₁ v₀),
            ← V.add_assoc (V.smul t₁ v₀) m₂, V.add_comm (V.smul t₁ v₀) m₂,
            V.add_assoc m₂ (V.smul t₁ v₀), ← V.add_assoc m₁ m₂]⟩
    hsmul := fun a w ⟨m, hm, t, hw⟩ =>
      ⟨V.smul a m, hM_smul a m hm, a * t, by rw [hw, V.smul_add, V.mul_smul]⟩
    fn := fn₀
    hfn_add := fun w₁ w₂ ⟨m₁, hm₁, t₁, hw₁⟩ ⟨m₂, hm₂, t₂, hw₂⟩ => by
      have heq : V.add w₁ w₂ = V.add (V.add m₁ m₂) (V.smul (t₁ + t₂) v₀) := by
        rw [hw₁, hw₂, V.add_smul, V.add_assoc m₁ (V.smul t₁ v₀),
            ← V.add_assoc (V.smul t₁ v₀) m₂, V.add_comm (V.smul t₁ v₀) m₂,
            V.add_assoc m₂ (V.smul t₁ v₀), ← V.add_assoc m₁ m₂]
      rw [heq, hw₁, hw₂, hfn₀_eq _ (hM_add m₁ m₂ hm₁ hm₂), hfn₀_eq m₁ hm₁ t₁, hfn₀_eq m₂ hm₂ t₂, R.right_distrib]
    hfn_smul := fun a w ⟨m, hm, t, hw⟩ => by
      have heq : V.smul a w = V.add (V.smul a m) (V.smul (a * t) v₀) := by
        rw [hw, V.smul_add, V.mul_smul]
      rw [heq, hw, hfn₀_eq _ (hM_smul a m hm), hfn₀_eq m hm t, R.mul_assoc]
    hfn_bound := fun w ⟨m, hm, t, hw⟩ => by
      rw [hw, hfn₀_eq m hm t]
      by_cases ht0 : t = 0
      · subst ht0; rw [R.zero_mul, R.abs_zero]; exact V.norm_nonneg _
      · rw [R.abs_mul, R.abs_eq_self hd.1]
        have hm' : M (V.smul (-(R.inv t)) m) := hM_smul (-(R.inv t)) m hm
        have h1 := hdist _ hm'
        have h2 := R.mul_le_mul_of_nonneg_left h1 (R.abs_nonneg t)
        rw [← V.norm_smul] at h2
        have heq : V.smul t (V.sub v₀ (V.smul (-(R.inv t)) m)) = V.add m (V.smul t v₀) := by
          unfold NormedSpace.sub
          have hcoef : t * ((-1) * -(R.inv t)) = 1 := by
            rw [R.neg_mul, R.one_mul, R.neg_neg, R.mul_inv ht0]
          rw [V.smul_add, ← V.neg_one_smul (V.smul (-(R.inv t)) m), ← V.mul_smul, ← V.mul_smul,
              R.mul_assoc, hcoef, V.one_smul, V.add_comm]
        rw [heq] at h2; exact h2
    hfn_out := fun w hnw => by dsimp only [fn₀]; simp only [hnw, ↓reduceDIte]
  }
  -- Step 2: Apply Bourbaki-Witt to extensions above e₀
  let Ext := { e : SubspaceExt V // SubspaceExt.le e₀ e }
  let leE : Ext → Ext → Prop := fun a b => SubspaceExt.le a.1 b.1
  let lubE : (Ext → Prop) → Ext := fun C =>
    if hC : (∃ e : Ext, C e) ∧ (∀ x y, C x → C y → leE x y ∨ leE y x) then
      let domU : V.carrier → Prop := fun w => ∃ e : Ext, C e ∧ e.1.dom w
      let fnU : V.carrier → R := fun w =>
        if hw : domU w then (Classical.choose hw).1.fn w else 0
      have hfnU_eq : ∀ e : Ext, C e → ∀ w, e.1.dom w → fnU w = e.1.fn w := fun e he w hw => by
        have hwu : domU w := ⟨e, he, hw⟩
        dsimp only [fnU]; simp only [hwu, ↓reduceDIte]
        have he' := Classical.choose_spec hwu
        rcases hC.2 (Classical.choose hwu) e he'.1 he with hle | hle
        · exact hle.2 w he'.2
        · exact (hle.2 w hw).symm
      let eU : SubspaceExt V := {
        dom := domU
        hzero := let ⟨e, he⟩ := hC.1; ⟨e, he, e.1.hzero⟩
        hadd := fun x y ⟨e₁, he₁, hx⟩ ⟨e₂, he₂, hy⟩ => by
          rcases hC.2 e₁ e₂ he₁ he₂ with hle | hle
          · exact ⟨e₂, he₂, e₂.1.hadd x y (hle.1 x hx) hy⟩
          · exact ⟨e₁, he₁, e₁.1.hadd x y hx (hle.1 y hy)⟩
        hsmul := fun c x ⟨e, he, hx⟩ => ⟨e, he, e.1.hsmul c x hx⟩
        fn := fnU
        hfn_add := fun x y ⟨e₁, he₁, hx⟩ ⟨e₂, he₂, hy⟩ => by
          rcases hC.2 e₁ e₂ he₁ he₂ with hle | hle
          · rw [hfnU_eq e₂ he₂ _ (e₂.1.hadd x y (hle.1 x hx) hy),
                hfnU_eq e₂ he₂ x (hle.1 x hx), hfnU_eq e₂ he₂ y hy]
            exact e₂.1.hfn_add x y (hle.1 x hx) hy
          · rw [hfnU_eq e₁ he₁ _ (e₁.1.hadd x y hx (hle.1 y hy)),
                hfnU_eq e₁ he₁ x hx, hfnU_eq e₁ he₁ y (hle.1 y hy)]
            exact e₁.1.hfn_add x y hx (hle.1 y hy)
        hfn_smul := fun c x ⟨e, he, hx⟩ => by
          rw [hfnU_eq e he _ (e.1.hsmul c x hx), hfnU_eq e he x hx]
          exact e.1.hfn_smul c x hx
        hfn_bound := fun x ⟨e, he, hx⟩ => by rw [hfnU_eq e he x hx]; exact e.1.hfn_bound x hx
        hfn_out := fun x hnx => by dsimp only [fnU]; simp only [hnx, ↓reduceDIte]
      }
      ⟨eU, let ⟨e, he⟩ := hC.1; ⟨fun w hw => ⟨e, he, e.2.1 w hw⟩, fun w hw => by
        change e₀.fn w = fnU w
        rw [hfnU_eq e he w (e.2.1 w hw)]; exact e.2.2 w hw⟩⟩
    else ⟨e₀, fun _ h => h, fun _ _ => rfl⟩
  let stepE : Ext → Ext := fun e =>
    if h : ∃ z : V.carrier, ¬e.1.dom z then
      let z := Classical.choose h
      let hz := Classical.choose_spec h
      let hex := e.1.extendOne z hz
      let e' := Classical.choose hex
      have hle : SubspaceExt.le e.1 e' := (Classical.choose_spec hex).1
      ⟨e', ⟨fun x hx => hle.1 x (e.2.1 x hx), fun x hx => by rw [e.2.2 x hx, hle.2 x (e.2.1 x hx)]⟩⟩
    else e
  have hleE_refl : ∀ e : Ext, leE e e := fun _ => ⟨fun _ h => h, fun _ _ => rfl⟩
  have hleE_trans : ∀ {a b c : Ext}, leE a b → leE b c → leE a c := fun hab hbc =>
    ⟨fun x hx => hbc.1 x (hab.1 x hx), fun x hx => by rw [hab.2 x hx, hbc.2 x (hab.1 x hx)]⟩
  have hleE_antisymm : ∀ {a b : Ext}, leE a b → leE b a → a = b := fun {a b} hab hba =>
    Subtype.ext (SubspaceExt.ext hab hba)
  have hlub_ub : ∀ C : Ext → Prop, (∀ x y, C x → C y → leE x y ∨ leE y x) → ∀ x, C x → leE x (lubE C) :=
    fun C hC x hx => by
      have hcond : (∃ e : Ext, C e) ∧ (∀ a b, C a → C b → leE a b ∨ leE b a) := ⟨⟨x, hx⟩, hC⟩
      dsimp only [leE, lubE]; split
      · refine ⟨fun w hw => ⟨x, hx, hw⟩, fun w hw => ?_⟩
        have hwu : ∃ e : Ext, C e ∧ e.1.dom w := ⟨x, hx, hw⟩
        show x.1.fn w = if h : ∃ e : Ext, C e ∧ e.1.dom w then (Classical.choose h).1.fn w else 0
        split
        · next hwu' =>
          have hx' := Classical.choose_spec hwu'
          rcases hC x (Classical.choose hwu') hx hx'.1 with hle | hle
          · exact hle.2 w hw
          · exact (hle.2 w hx'.2).symm
        · next hnw => exact False.elim (hnw hwu)
      · next hn => exact False.elim (hn hcond)
  have hlub_min : ∀ C : Ext → Prop, (∀ x y, C x → C y → leE x y ∨ leE y x) →
      ∀ u, (∀ x, C x → leE x u) → leE (lubE C) u := fun C hC u hu => by
    dsimp only [leE, lubE]; split
    · refine ⟨fun w ⟨e, he, hw⟩ => (hu e he).1 w hw, fun w ⟨e, he, hw⟩ => ?_⟩
      show (if h : ∃ e' : Ext, C e' ∧ e'.1.dom w then (Classical.choose h).1.fn w else 0) = u.1.fn w
      split
      · next hwu' =>
        have he' := Classical.choose_spec hwu'
        exact (hu (Classical.choose hwu') he'.1).2 w he'.2
      · next hnw => exact False.elim (hnw ⟨e, he, hw⟩)
    · exact u.2
  have hstep_le : ∀ e : Ext, leE e (stepE e) := fun e => by
    dsimp only [stepE]
    split
    · next h => exact (Classical.choose_spec (e.1.extendOne (Classical.choose h) (Classical.choose_spec h))).1
    · exact hleE_refl e
  rcases bourbaki_witt leE hleE_refl hleE_trans hleE_antisymm lubE hlub_ub hlub_min stepE hstep_le with ⟨eMax, heMax⟩
  have hfull : ∀ z : V.carrier, eMax.1.dom z := fun z => Classical.byContradiction fun hnz => by
    have hex : ∃ w : V.carrier, ¬eMax.1.dom w := ⟨z, hnz⟩
    have hstep_eq : stepE eMax = eMax := heMax
    have hdom_z : (stepE eMax).1.dom (Classical.choose hex) := by
      dsimp only [stepE]; simp only [hex, ↓reduceDIte]
      exact (Classical.choose_spec (eMax.1.extendOne (Classical.choose hex) (Classical.choose_spec hex))).2
    rw [hstep_eq] at hdom_z
    exact Classical.choose_spec hex hdom_z
  let Λ : DualFun V := {
    toFun := eMax.1.fn
    map_add := fun x y => eMax.1.hfn_add x y (hfull x) (hfull y)
    map_smul := fun c x => eMax.1.hfn_smul c x (hfull x)
    bounded := ⟨1, R.zero_lt_one.1, fun x => by rw [R.one_mul]; exact eMax.1.hfn_bound x (hfull x)⟩
  }
  refine ⟨Λ, ?_, ?_, ?_⟩
  · apply DualFun.opNorm_le Λ R.zero_lt_one.1
    intro x; rw [R.one_mul]; exact eMax.1.hfn_bound x (hfull x)
  · intro m hm
    have hdom_m : e₀.dom m := ⟨m, hm, 0, by rw [V.zero_smul, V.add_zero]⟩
    change eMax.1.fn m = 0
    rw [← eMax.2.2 m hdom_m]
    have heq : m = V.add m (V.smul 0 v₀) := by rw [V.zero_smul, V.add_zero]
    have h1 := hfn₀_eq m hm 0
    rw [← heq, R.zero_mul] at h1; exact h1
  · have hdom_v : e₀.dom v₀ := ⟨V.zero, hM_zero, 1, by rw [V.one_smul, V.zero_add]⟩
    change d ≤ eMax.1.fn v₀
    rw [← eMax.2.2 v₀ hdom_v]
    change d ≤ fn₀ v₀
    have heq : v₀ = V.add V.zero (V.smul 1 v₀) := by rw [V.one_smul, V.zero_add]
    have h1 := hfn₀_eq V.zero hM_zero 1
    rw [← heq, R.one_mul] at h1; rw [h1]; exact R.le_refl d

/-! ## Section 5: The Banach Space (∑ c₀)_p, E-AP, c₀-AP, and Subsequence Embedding -/

-- Cantor pairing bijection Nat × Nat ↔ Nat
def pair (p : Nat × Nat) : Nat :=
  (p.1 + p.2) * (p.1 + p.2 + 1) / 2 + p.2

def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let (m, k) := unpair n
    if m = 0 then (k + 1, 0) else (m - 1, k + 1)

theorem pair_unpair (n : Nat) : pair (unpair n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold unpair
    generalize h : unpair n = mk
    rcases mk with ⟨m, k⟩
    rw [h] at ih
    dsimp only
    split
    · next hm =>
      subst hm
      unfold pair at ih ⊢; dsimp only at ih ⊢
      have h0 : 0 + k = k := Nat.zero_add k
      have h1 : k + 1 + 0 = k + 1 := Nat.add_zero (k + 1)
      rw [h0] at ih; rw [h1]
      have htri : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by grind
        rw [h2]; omega
      omega
    · next hm =>
      unfold pair at ih ⊢; dsimp only at ih ⊢
      have heq : m - 1 + (k + 1) = m + k := by omega
      rw [heq]; omega

theorem unpair_pair_aux (n : Nat) : ∀ m k : Nat, pair (m, k) = n → unpair n = (m, k) := by
  induction n with
  | zero =>
    intro m k h
    unfold pair at h; dsimp only at h
    have hk : k = 0 := by omega
    subst hk
    have hm : m = 0 := by
      cases m with
      | zero => rfl
      | succ m' =>
        have h0 : m' + 1 + 0 = m' + 1 := Nat.add_zero _
        rw [h0] at h
        have hmul : 2 ≤ (m' + 1) * (m' + 1 + 1) := by
          have := Nat.mul_le_mul (by omega : 1 ≤ m' + 1) (by omega : 2 ≤ m' + 1 + 1); omega
        omega
    subst hm; rfl
  | succ n ih =>
    intro m k h
    unfold unpair
    cases k with
    | zero =>
      cases m with
      | zero => unfold pair at h; dsimp only at h; omega
      | succ m' =>
        have hprev : pair (0, m') = n := by
          unfold pair at h ⊢; dsimp only at h ⊢
          have h0 : m' + 1 + 0 = m' + 1 := Nat.add_zero _
          have h1 : 0 + m' = m' := Nat.zero_add _
          rw [h0] at h; rw [h1]
          have h2 : (m' + 1) * (m' + 2) = m' * (m' + 1) + 2 * (m' + 1) := by grind
          rw [h2] at h; omega
        rw [ih 0 m' hprev]; simp
    | succ k' =>
      have hprev : pair (m + 1, k') = n := by
        unfold pair at h ⊢; dsimp only at h ⊢
        have heq : m + 1 + k' = m + (k' + 1) := by omega
        rw [heq]; omega
      rw [ih (m + 1) k' hprev]; simp

theorem unpair_pair (m k : Nat) : unpair (pair (m, k)) = (m, k) :=
  unpair_pair_aux (pair (m, k)) m k rfl

theorem pair_zero_strict_mono {k₁ k₂ : Nat} (h : k₁ < k₂) : pair (0, k₁) < pair (0, k₂) := by
  unfold pair; dsimp only
  have h1 : 0 + k₁ = k₁ := Nat.zero_add k₁
  have h2 : 0 + k₂ = k₂ := Nat.zero_add k₂
  rw [h1, h2]
  have hle : k₁ * (k₁ + 1) ≤ k₂ * (k₂ + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

-- c₀-norm on sequences tending to 0
noncomputable def c0Norm (a : Nat → R) : R :=
  R.sup (fun r : R => ∃ k : Nat, r = R.abs (a k))

theorem c0_bdd {a : Nat → R} (ha : TendstoR a 0) :
    ∃ M : R, IsUpperBound (fun r : R => ∃ k : Nat, r = R.abs (a k)) M := by
  rcases ha 1 R.zero_lt_one with ⟨N, hN⟩
  have hfin : ∀ m : Nat, ∃ B : R, 1 ≤ B ∧ ∀ k, k ≤ m → R.abs (a k) ≤ B := fun m => by
    induction m with
    | zero =>
      refine ⟨R.max 1 (R.abs (a 0)), ?_, fun k hk => ?_⟩
      · unfold R.max; split; assumption; exact R.le_refl 1
      · have hk0 : k = 0 := by omega
        rw [hk0]; unfold R.max; split; exact R.le_refl _; next h => exact (R.not_le.mp h).1
    | succ m ih =>
      rcases ih with ⟨B, hB1, hB⟩
      refine ⟨R.max B (R.abs (a (m + 1))), ?_, fun k hk => ?_⟩
      · unfold R.max; split
        · next h => exact R.le_trans hB1 h
        · exact hB1
      · by_cases hkm : k ≤ m
        · exact R.le_trans (hB k hkm) (by unfold R.max; split; assumption; exact R.le_refl B)
        · have hkm1 : k = m + 1 := by omega
          rw [hkm1]; unfold R.max; split; exact R.le_refl _; next h => exact (R.not_le.mp h).1
  rcases hfin N with ⟨B, hB1, hB⟩
  refine ⟨B, fun r ⟨k, hk⟩ => ?_⟩
  rw [hk]
  by_cases hkN : k ≤ N
  · exact hB k hkN
  · have h1 := (hN k (by omega)).1
    have hsub0 : a k - 0 = a k := by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    rw [hsub0] at h1
    exact R.le_trans h1 hB1

theorem c0Norm_nonneg {a : Nat → R} (ha : TendstoR a 0) : 0 ≤ c0Norm a :=
  R.le_trans (R.abs_nonneg (a 0)) (R.le_sup ⟨0, rfl⟩ (c0_bdd ha))

theorem abs_le_c0Norm {a : Nat → R} (ha : TendstoR a 0) (k : Nat) : R.abs (a k) ≤ c0Norm a :=
  R.le_sup ⟨k, rfl⟩ (c0_bdd ha)

theorem c0Norm_le {a : Nat → R} {M : R} (hM : ∀ k, R.abs (a k) ≤ M) : c0Norm a ≤ M :=
  R.sup_le ⟨R.abs (a 0), 0, rfl⟩ (fun _ ⟨k, hk⟩ => hk ▸ hM k)

theorem c0Norm_zero : c0Norm (fun _ => 0) = 0 :=
  R.le_antisymm (c0Norm_le fun _ => by rw [R.abs_zero]; exact R.le_refl 0)
    (c0Norm_nonneg fun ε hε => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε⟩)

theorem c0Norm_add_le {a b : Nat → R} (ha : TendstoR a 0) (hb : TendstoR b 0) :
    c0Norm (fun k => a k + b k) ≤ c0Norm a + c0Norm b :=
  c0Norm_le fun k => R.le_trans (R.abs_add (a k) (b k))
    (R.add_le_add (abs_le_c0Norm ha k) (abs_le_c0Norm hb k))

theorem c0Norm_smul (c : R) {a : Nat → R} (ha : TendstoR a 0) :
    c0Norm (fun k => c * a k) = R.abs c * c0Norm a := by
  apply R.le_antisymm
  · exact c0Norm_le fun k => by
      rw [R.abs_mul]; exact R.mul_le_mul_of_nonneg_left (abs_le_c0Norm ha k) (R.abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; rw [R.abs_zero, R.zero_mul]
      exact c0Norm_nonneg (fun ε hε => ⟨0, fun _ _ => by rw [R.zero_mul, R.sub_self, R.abs_zero]; exact hε⟩)
    · have hcpos : 0 < R.abs c := ⟨R.abs_nonneg c, fun h0 => hc (R.abs_eq_zero.mp h0.symm)⟩
      have hca : TendstoR (fun k => c * a k) 0 := fun ε hε => by
        rcases ha (ε / R.abs c) (R.div_pos hε hcpos) with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        have hsub0 : ∀ x : R, x - 0 = x := fun x => by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
        dsimp only; rw [hsub0, R.abs_mul]
        have h1 := hN k hk; rw [hsub0] at h1
        have hm := R.mul_lt_mul_of_pos_left h1 hcpos
        rw [R.mul_comm (R.abs c) (ε / R.abs c), R.div_mul_cancel (fun h0 => hcpos.2 h0.symm)] at hm
        exact hm
      have hle : c0Norm a ≤ c0Norm (fun k => c * a k) / R.abs c := by
        apply c0Norm_le; intro k
        apply R.le_of_mul_le_mul_left hcpos
        rw [R.mul_comm (R.abs c) (_ / R.abs c), R.div_mul_cancel (fun h0 => hcpos.2 h0.symm), ← R.abs_mul]
        exact abs_le_c0Norm hca k
      have hm := R.mul_le_mul_of_nonneg_left hle hcpos.1
      rw [R.mul_comm (R.abs c) (_ / R.abs c), R.div_mul_cancel (fun h0 => hcpos.2 h0.symm)] at hm
      exact hm

-- Elements of E = (∑ c₀)_p
structure SumC0PElem (p : R) where
  entry : Nat → Nat → R
  row_c0 : ∀ m, TendstoR (entry m) 0
  summable : SummableR (fun m => rpow (c0Norm (entry m)) p)

theorem SumC0PElem.ext {p : R} {u v : SumC0PElem p} (h : ∀ m k, u.entry m k = v.entry m k) : u = v := by
  cases u; cases v; simp only [SumC0PElem.mk.injEq]; funext m k; exact h m k

noncomputable def SumC0PElem.norm {p : R} (u : SumC0PElem p) : R :=
  rpow (tsumR (fun m => rpow (c0Norm (u.entry m)) p)) (R.inv p)

private theorem tendstoR_zero_add {a b : Nat → R} (ha : TendstoR a 0) (hb : TendstoR b 0) :
    TendstoR (fun k => a k + b k) 0 := fun ε hε => by
  have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
  have hhalf : 0 < ε / 2 := R.div_pos hε h2pos
  rcases ha (ε / 2) hhalf with ⟨N1, hN1⟩
  rcases hb (ε / 2) hhalf with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun k hk => ?_⟩
  have hsub0 : ∀ x : R, x - 0 = x := fun x => by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  dsimp only; rw [hsub0]
  have h1 := hN1 k (Nat.le_trans (Nat.le_max_left _ _) hk); rw [hsub0] at h1
  have h2 := hN2 k (Nat.le_trans (Nat.le_max_right _ _) hk); rw [hsub0] at h2
  have h2half : ε / 2 + ε / 2 = ε := by
    change ε * R.inv 2 + ε * R.inv 2 = ε; rw [← R.left_distrib]
    have h2eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
    have h3 : R.inv 2 + R.inv 2 = 1 := by
      have t := R.mul_inv (fun h0 => h2pos.2 h0.symm); rw [h2eq, R.right_distrib, R.one_mul] at t; exact t
    rw [h3, R.mul_one]
  exact R.lt_of_le_of_lt (R.abs_add _ _) (by rw [← h2half]; exact R.add_lt_add h1 h2)

private theorem tendstoR_zero_smul (c : R) {a : Nat → R} (ha : TendstoR a 0) :
    TendstoR (fun k => c * a k) 0 := fun ε hε => by
  by_cases hc : c = 0
  · refine ⟨0, fun k _ => ?_⟩
    dsimp only; rw [hc, R.zero_mul, R.sub_self, R.abs_zero]; exact hε
  · have hcpos : 0 < R.abs c := ⟨R.abs_nonneg c, fun h0 => hc (R.abs_eq_zero.mp h0.symm)⟩
    rcases ha (ε / R.abs c) (R.div_pos hε hcpos) with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have hsub0 : ∀ x : R, x - 0 = x := fun x => by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    dsimp only; rw [hsub0, R.abs_mul]
    have h1 := hN k hk; rw [hsub0] at h1
    have hm := R.mul_lt_mul_of_pos_left h1 hcpos
    rw [R.mul_comm (R.abs c) (ε / R.abs c), R.div_mul_cancel (fun h0 => hcpos.2 h0.symm)] at hm
    exact hm

-- Normed space E = (∑ c₀)_p for p > 1
noncomputable def SumC0PNormed (p : R) (hp : 1 < p) : NormedSpace :=
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  {
    carrier := SumC0PElem p
    zero := {
      entry := fun _ _ => 0
      row_c0 := fun _ ε hε => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε⟩
      summable := ⟨0, fun ε hε => ⟨0, fun n _ => by
        have hsum0 : finSum n (fun _ => rpow (c0Norm (fun _ => 0)) p) = 0 := by
          have h0 : rpow (c0Norm (fun _ => 0)) p = 0 := by rw [c0Norm_zero, rpow_zero]
          clear ‹0 ≤ n›
          induction n with
          | zero => rfl
          | succ k ih =>
            change finSum k (fun _ => rpow (c0Norm (fun _ => 0)) p) + rpow (c0Norm (fun _ => 0)) p = 0
            rw [ih, h0, R.add_zero]
        dsimp only; rw [hsum0, R.sub_self, R.abs_zero]; exact hε⟩⟩
    }
    add := fun u v => {
      entry := fun m k => u.entry m k + v.entry m k
      row_c0 := fun m => tendstoR_zero_add (u.row_c0 m) (v.row_c0 m)
      summable := by
        have hM : ∀ N, finSum N (fun m => rpow (c0Norm (fun k => u.entry m k + v.entry m k)) p) ≤
            rpow (u.norm + v.norm) p := fun N => by
          have h1 : finSum N (fun m => rpow (c0Norm (fun k => u.entry m k + v.entry m k)) p) ≤
              finSum N (fun m => rpow (c0Norm (u.entry m) + c0Norm (v.entry m)) p) :=
            finSum_le fun m _ => rpow_mono_base (c0Norm_nonneg (tendstoR_zero_add (u.row_c0 m) (v.row_c0 m)))
              (c0Norm_add_le (u.row_c0 m) (v.row_c0 m)) hp0
          have hmink := minkowski_finSum hp N (fun m => c0Norm (u.entry m)) (fun m => c0Norm (v.entry m))
            (fun m _ => c0Norm_nonneg (u.row_c0 m)) (fun m _ => c0Norm_nonneg (v.row_c0 m))
          have h2 : rpow (finSum N (fun m => rpow (c0Norm (u.entry m)) p)) (R.inv p) ≤ u.norm :=
            rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
              (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable N) (R.inv_pos hp0)
          have h3 : rpow (finSum N (fun m => rpow (c0Norm (v.entry m)) p)) (R.inv p) ≤ v.norm :=
            rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
              (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) v.summable N) (R.inv_pos hp0)
          have h4 := R.le_trans hmink (R.add_le_add h2 h3)
          have h5 := rpow_mono_base (rpow_nonneg (R.inv_pos hp0).1) h4 hp0
          rw [rpow_mul_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1) (R.inv_pos hp0) hp0,
              R.inv_mul (fun h0 => hp0.2 h0.symm),
              rpow_one_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)] at h5
          exact R.le_trans h1 h5
        exact ⟨_, summableR_of_nonneg_bounded (fun _ => rpow_nonneg hp0.1) hM⟩
    }
    neg := fun u => {
      entry := fun m k => -(u.entry m k)
      row_c0 := fun m => by
        have h : (fun k => -(u.entry m k)) = (fun k => (-1) * u.entry m k) :=
          funext fun k => by rw [R.neg_mul, R.one_mul]
        rw [h]; exact tendstoR_zero_smul (-1) (u.row_c0 m)
      summable := by
        have heq : (fun m => rpow (c0Norm (fun k => -(u.entry m k))) p) =
            (fun m => rpow (c0Norm (u.entry m)) p) := funext fun m => by
          congr 1; unfold c0Norm; congr 1; funext r
          exact propext ⟨fun ⟨k, hk⟩ => ⟨k, by rw [hk, R.abs_neg]⟩, fun ⟨k, hk⟩ => ⟨k, by rw [hk, R.abs_neg]⟩⟩
        rw [heq]; exact u.summable
    }
    smul := fun c u => {
      entry := fun m k => c * u.entry m k
      row_c0 := fun m => tendstoR_zero_smul c (u.row_c0 m)
      summable := by
        have heq : (fun m => rpow (c0Norm (fun k => c * u.entry m k)) p) =
            (fun m => rpow (R.abs c) p * rpow (c0Norm (u.entry m)) p) := funext fun m => by
          rw [c0Norm_smul c (u.row_c0 m), rpow_mul_base (R.abs_nonneg c) (c0Norm_nonneg (u.row_c0 m)) hp0]
        rw [heq]
        exact ⟨rpow (R.abs c) p * tsumR (fun m => rpow (c0Norm (u.entry m)) p),
               u.summable.hasSum.mul_left (rpow (R.abs c) p)⟩
    }
    norm := SumC0PElem.norm
    add_comm := fun u v => SumC0PElem.ext fun m k => R.add_comm _ _
    add_assoc := fun u v w => SumC0PElem.ext fun m k => R.add_assoc _ _ _
    zero_add := fun u => SumC0PElem.ext fun m k => R.zero_add _
    add_neg := fun u => SumC0PElem.ext fun m k => R.add_neg _
    smul_add := fun c u v => SumC0PElem.ext fun m k => R.left_distrib _ _ _
    add_smul := fun a b u => SumC0PElem.ext fun m k => R.right_distrib _ _ _
    mul_smul := fun a b u => SumC0PElem.ext fun m k => R.mul_assoc _ _ _
    one_smul := fun u => SumC0PElem.ext fun m k => R.one_mul _
    norm_nonneg := fun u => rpow_nonneg (R.inv_pos hp0).1
    norm_eq_zero := fun u hu => SumC0PElem.ext fun m k => by
      have htsum0 : tsumR (fun j => rpow (c0Norm (u.entry j)) p) = 0 := by
        have hnn : 0 ≤ tsumR (fun j => rpow (c0Norm (u.entry j)) p) :=
          R.le_trans (R.le_refl 0) (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable 0)
        have h1 : rpow (SumC0PElem.norm u) p = tsumR (fun j => rpow (c0Norm (u.entry j)) p) := by
          unfold SumC0PElem.norm
          rw [rpow_mul_exp hnn (R.inv_pos hp0) hp0, R.inv_mul (fun h0 => hp0.2 h0.symm), rpow_one_exp hnn]
        rw [← h1, hu, rpow_zero]
      have hterm0 : rpow (c0Norm (u.entry m)) p = 0 := by
        have hle := R.le_trans
          (finSum_single_le (n := m + 1) (f := fun j => rpow (c0Norm (u.entry j)) p)
            (fun _ _ => rpow_nonneg hp0.1) (i := m) (by omega))
          (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable (m + 1))
        rw [htsum0] at hle
        exact R.le_antisymm hle (rpow_nonneg hp0.1)
      have hc0_0 : c0Norm (u.entry m) = 0 := Classical.byContradiction fun hne => by
        have hpos : 0 < c0Norm (u.entry m) := ⟨c0Norm_nonneg (u.row_c0 m), fun h => hne h.symm⟩
        exact (rpow_pos hpos hp0.1).2 hterm0.symm
      have habs := abs_le_c0Norm (u.row_c0 m) k
      rw [hc0_0] at habs
      exact R.abs_eq_zero.mp (R.le_antisymm habs (R.abs_nonneg _))
    norm_smul := fun c u => by
      unfold SumC0PElem.norm
      have heq : (fun m => rpow (c0Norm (fun k => c * u.entry m k)) p) =
          (fun m => rpow (R.abs c) p * rpow (c0Norm (u.entry m)) p) := funext fun m => by
        rw [c0Norm_smul c (u.row_c0 m), rpow_mul_base (R.abs_nonneg c) (c0Norm_nonneg (u.row_c0 m)) hp0]
      change rpow (tsumR (fun m => rpow (c0Norm (fun k => c * u.entry m k)) p)) (R.inv p) = _
      rw [heq, (u.summable.hasSum.mul_left (rpow (R.abs c) p)).tsum_eq]
      have hnn : 0 ≤ tsumR (fun m => rpow (c0Norm (u.entry m)) p) :=
        R.le_trans (R.le_refl 0) (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable 0)
      rw [rpow_mul_base (rpow_nonneg hp0.1) hnn (R.inv_pos hp0),
          rpow_mul_exp (R.abs_nonneg c) hp0 (R.inv_pos hp0),
          R.mul_inv (fun h0 => hp0.2 h0.symm), rpow_one_exp (R.abs_nonneg c)]
    norm_add_le := fun u v => by
      unfold SumC0PElem.norm
      have htsum_le : tsumR (fun m => rpow (c0Norm (fun k => u.entry m k + v.entry m k)) p) ≤
          rpow (u.norm + v.norm) p := by
        apply tsumR_le_of_finSum_le
        · have hM : ∀ N, finSum N (fun m => rpow (c0Norm (fun k => u.entry m k + v.entry m k)) p) ≤
              rpow (u.norm + v.norm) p := fun N => by
            have h1 : finSum N (fun m => rpow (c0Norm (fun k => u.entry m k + v.entry m k)) p) ≤
                finSum N (fun m => rpow (c0Norm (u.entry m) + c0Norm (v.entry m)) p) :=
              finSum_le fun m _ => rpow_mono_base (c0Norm_nonneg (tendstoR_zero_add (u.row_c0 m) (v.row_c0 m)))
                (c0Norm_add_le (u.row_c0 m) (v.row_c0 m)) hp0
            have hmink := minkowski_finSum hp N (fun m => c0Norm (u.entry m)) (fun m => c0Norm (v.entry m))
              (fun m _ => c0Norm_nonneg (u.row_c0 m)) (fun m _ => c0Norm_nonneg (v.row_c0 m))
            have h2 : rpow (finSum N (fun m => rpow (c0Norm (u.entry m)) p)) (R.inv p) ≤ u.norm :=
              rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
                (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable N) (R.inv_pos hp0)
            have h3 : rpow (finSum N (fun m => rpow (c0Norm (v.entry m)) p)) (R.inv p) ≤ v.norm :=
              rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
                (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) v.summable N) (R.inv_pos hp0)
            have h4 := R.le_trans hmink (R.add_le_add h2 h3)
            have h5 := rpow_mono_base (rpow_nonneg (R.inv_pos hp0).1) h4 hp0
            rw [rpow_mul_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1) (R.inv_pos hp0) hp0,
                R.inv_mul (fun h0 => hp0.2 h0.symm),
                rpow_one_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)] at h5
            exact R.le_trans h1 h5
          exact ⟨_, summableR_of_nonneg_bounded (fun _ => rpow_nonneg hp0.1) hM⟩
        · intro N
          have h1 : finSum N (fun m => rpow (c0Norm (fun k => u.entry m k + v.entry m k)) p) ≤
              finSum N (fun m => rpow (c0Norm (u.entry m) + c0Norm (v.entry m)) p) :=
            finSum_le fun m _ => rpow_mono_base (c0Norm_nonneg (tendstoR_zero_add (u.row_c0 m) (v.row_c0 m)))
              (c0Norm_add_le (u.row_c0 m) (v.row_c0 m)) hp0
          have hmink := minkowski_finSum hp N (fun m => c0Norm (u.entry m)) (fun m => c0Norm (v.entry m))
            (fun m _ => c0Norm_nonneg (u.row_c0 m)) (fun m _ => c0Norm_nonneg (v.row_c0 m))
          have h2 : rpow (finSum N (fun m => rpow (c0Norm (u.entry m)) p)) (R.inv p) ≤ u.norm :=
            rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
              (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable N) (R.inv_pos hp0)
          have h3 : rpow (finSum N (fun m => rpow (c0Norm (v.entry m)) p)) (R.inv p) ≤ v.norm :=
            rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
              (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) v.summable N) (R.inv_pos hp0)
          have h4 := R.le_trans hmink (R.add_le_add h2 h3)
          have h5 := rpow_mono_base (rpow_nonneg (R.inv_pos hp0).1) h4 hp0
          rw [rpow_mul_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1) (R.inv_pos hp0) hp0,
              R.inv_mul (fun h0 => hp0.2 h0.symm),
              rpow_one_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)] at h5
          exact R.le_trans h1 h5
      have hnn_sum : 0 ≤ u.norm + v.norm := by
        have t := R.add_le_add
          (rpow_nonneg (x := tsumR (fun m => rpow (c0Norm (u.entry m)) p)) (R.inv_pos hp0).1)
          (rpow_nonneg (x := tsumR (fun m => rpow (c0Norm (v.entry m)) p)) (R.inv_pos hp0).1)
        rw [R.add_zero] at t; exact t
      have hnn_lhs : 0 ≤ tsumR (fun m => rpow (c0Norm (fun k => u.entry m k + v.entry m k)) p) := by
        have hs : SummableR (fun m => rpow (c0Norm (fun k => u.entry m k + v.entry m k)) p) := by
          have hM : ∀ N, finSum N (fun m => rpow (c0Norm (fun k => u.entry m k + v.entry m k)) p) ≤
              rpow (u.norm + v.norm) p := fun N => by
            have h1 : finSum N (fun m => rpow (c0Norm (fun k => u.entry m k + v.entry m k)) p) ≤
                finSum N (fun m => rpow (c0Norm (u.entry m) + c0Norm (v.entry m)) p) :=
              finSum_le fun m _ => rpow_mono_base (c0Norm_nonneg (tendstoR_zero_add (u.row_c0 m) (v.row_c0 m)))
                (c0Norm_add_le (u.row_c0 m) (v.row_c0 m)) hp0
            have hmink := minkowski_finSum hp N (fun m => c0Norm (u.entry m)) (fun m => c0Norm (v.entry m))
              (fun m _ => c0Norm_nonneg (u.row_c0 m)) (fun m _ => c0Norm_nonneg (v.row_c0 m))
            have h2 : rpow (finSum N (fun m => rpow (c0Norm (u.entry m)) p)) (R.inv p) ≤ u.norm :=
              rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
                (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable N) (R.inv_pos hp0)
            have h3 : rpow (finSum N (fun m => rpow (c0Norm (v.entry m)) p)) (R.inv p) ≤ v.norm :=
              rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
                (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) v.summable N) (R.inv_pos hp0)
            have h4 := R.le_trans hmink (R.add_le_add h2 h3)
            have h5 := rpow_mono_base (rpow_nonneg (R.inv_pos hp0).1) h4 hp0
            rw [rpow_mul_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1) (R.inv_pos hp0) hp0,
                R.inv_mul (fun h0 => hp0.2 h0.symm),
                rpow_one_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)] at h5
            exact R.le_trans h1 h5
          exact ⟨_, summableR_of_nonneg_bounded (fun _ => rpow_nonneg hp0.1) hM⟩
        exact R.le_trans (R.le_refl 0) (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) hs 0)
      have hfin := rpow_mono_base hnn_lhs htsum_le (R.inv_pos hp0)
      rw [rpow_mul_exp hnn_sum hp0 (R.inv_pos hp0), R.mul_inv (fun h0 => hp0.2 h0.symm), rpow_one_exp hnn_sum] at hfin
      exact hfin
  }

-- Canonical normalized 1-unconditional basis (e_n) of E = (∑ c₀)_p
noncomputable def sumC0PBasis (p : R) (hp : 1 < p) (n : Nat) : (SumC0PNormed p hp).carrier :=
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  let (m₀, k₀) := unpair n
  {
    entry := fun m k => if m = m₀ ∧ k = k₀ then 1 else 0
    row_c0 := fun m ε hε => ⟨k₀ + 1, fun k hk => by
      have hne : ¬(m = m₀ ∧ k = k₀) := by omega
      simp only [hne, ↓reduceIte, R.sub_self, R.abs_zero]; exact hε⟩
    summable := by
      refine ⟨1, fun ε hε => ⟨m₀ + 1, fun N hN => ?_⟩⟩
      have hsum : finSum N (fun m => rpow (c0Norm (fun k => if m = m₀ ∧ k = k₀ then 1 else 0)) p) = 1 := by
        have hterm : ∀ m, rpow (c0Norm (fun k => if m = m₀ ∧ k = k₀ then 1 else 0)) p =
            if m = m₀ then 1 else 0 := fun m => by
          by_cases hm : m = m₀
          · simp only [hm, true_and, ↓reduceIte]
            have hc1 : c0Norm (fun k => if k = k₀ then (1 : R) else 0) = 1 := by
              apply R.le_antisymm
              · apply c0Norm_le; intro k; split
                · rw [R.abs_eq_self R.zero_lt_one.1]; exact R.le_refl 1
                · rw [R.abs_zero]; exact R.zero_lt_one.1
              · have h1 := abs_le_c0Norm (a := fun k => if k = k₀ then (1 : R) else 0)
                  (fun ε hε => ⟨k₀ + 1, fun k hk => by
                    have hne : k ≠ k₀ := by omega
                    simp only [hne, ↓reduceIte, R.sub_self, R.abs_zero]; exact hε⟩) k₀
                simp only [↓reduceIte, R.abs_eq_self R.zero_lt_one.1] at h1; exact h1
            rw [hc1, rpow_one_base hp0.1]
          · simp only [hm, false_and, ↓reduceIte, c0Norm_zero, rpow_zero]
        have hfun : ∀ j, finSum j (fun m => rpow (c0Norm (fun k => if m = m₀ ∧ k = k₀ then 1 else 0)) p) =
            if m₀ < j then 1 else 0 := fun j => by
          induction j with
          | zero => simp [finSum]
          | succ j ih =>
            simp only [finSum, ih, hterm j]
            by_cases h1 : m₀ < j
            · have h2 : j ≠ m₀ := by omega
              have h3 : m₀ < j + 1 := by omega
              simp only [h1, h2, h3, ↓reduceIte, R.add_zero]
            · by_cases h2 : j = m₀
              · subst h2
                have h3 : j < j + 1 := by omega
                simp only [h1, h3, ↓reduceIte, R.zero_add]
              · have h3 : ¬(m₀ < j + 1) := by omega
                simp only [h1, h2, h3, ↓reduceIte, R.add_zero]
        rw [hfun N]; simp only [show m₀ < N by omega, ↓reduceIte]
      dsimp only; rw [hsum, R.sub_self, R.abs_zero]; exact hε
  }

-- Definition 11 of Kim & Zheng (2020): E-compactness and E-AP for E = (∑ c₀)_p
def IsSumC0PCompact (Y : NormedSpace) (p : R) (hp : 1 < p) (K : Y.carrier → Prop) : Prop :=
  ∃ (x : Nat → Y.carrier) (v : (SumC0PNormed p hp).carrier),
    (SumC0PNormed p hp).HasSum (fun n => (SumC0PNormed p hp).smul (Y.norm (x n)) (sumC0PBasis p hp n)) v ∧
    ∀ z, K z → ∃ eStar : DualFun (SumC0PNormed p hp),
      eStar.opNorm ≤ 1 ∧ Y.HasSum (fun n => Y.smul (eStar.toFun (sumC0PBasis p hp n)) (x n)) z

def HasSumC0P_AP (Y : NormedSpace) (p : R) (hp : 1 < p) : Prop :=
  ∀ K : Y.carrier → Prop, IsSumC0PCompact Y p hp K →
    ∀ ε : R, 0 < ε → ∃ S : FiniteRankOp Y, ∀ z, K z → Y.norm (Y.sub z (S.apply z)) ≤ ε

-- c₀-compactness (for null sequences) and c₀-AP
def IsC0NullSet (Y : NormedSpace) (w : Nat → Y.carrier) : Prop :=
  TendstoR (fun k => Y.norm (w k)) 0

-- Step 1 (Subsequence Embedding): If Y has the (∑ c₀)_p-AP, then every null sequence {w_k} in Y
-- can be uniformly approximated by a finite-rank operator on Y.
theorem sumC0P_AP_approx_null_seq (Y : NormedSpace) (p : R) (hp : 1 < p)
    (hY : HasSumC0P_AP Y p hp) (w : Nat → Y.carrier) (hw : IsC0NullSet Y w)
    (ε : R) (hε : 0 < ε) :
    ∃ S : FiniteRankOp Y, ∀ k : Nat, Y.norm (Y.sub (w k) (S.apply (w k))) ≤ ε := by
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  let K : Y.carrier → Prop := fun z => ∃ k : Nat, z = w k
  have hK : IsSumC0PCompact Y p hp K := by
    let x : Nat → Y.carrier := fun n => match unpair n with | (0, k) => w k | _ => Y.zero
    -- Limit element v in E = (∑ c₀)_p: row 0 is (‖w k‖), all other rows are 0
    let v : SumC0PElem p := {
      entry := fun m k => if m = 0 then Y.norm (w k) else 0
      row_c0 := fun m => by
        by_cases hm : m = 0
        · simp only [hm, ↓reduceIte]; exact hw
        · simp only [hm, ↓reduceIte]; exact fun δ hδ => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hδ⟩
      summable := ⟨rpow (c0Norm (fun k => Y.norm (w k))) p, fun δ hδ => ⟨1, fun N hN => by
        have hfun : ∀ j, 1 ≤ j →
            finSum j (fun m => rpow (c0Norm (fun k => if m = 0 then Y.norm (w k) else 0)) p) =
            rpow (c0Norm (fun k => Y.norm (w k))) p := fun j hj => by
          induction j with
          | zero => omega
          | succ j ih =>
            cases j with
            | zero => simp only [finSum, ↓reduceIte, R.zero_add]
            | succ j' =>
              have hprev := ih (by omega)
              change finSum (j' + 1) (fun m => rpow (c0Norm (fun k => if m = 0 then Y.norm (w k) else 0)) p) +
                rpow (c0Norm (fun k => if j' + 1 = 0 then Y.norm (w k) else 0)) p = _
              rw [hprev]
              have hne : j' + 1 ≠ 0 := by omega
              simp only [hne, ↓reduceIte, c0Norm_zero, rpow_zero, R.add_zero]
        dsimp only; rw [hfun N hN, R.sub_self, R.abs_zero]; exact hδ⟩⟩
    }
    refine ⟨x, v, ?_, ?_⟩
    · -- Prove ∑ ‖x n‖ e_n → v in E = (∑ c₀)_p
      intro δ hδ
      have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
      have hhalf : 0 < δ / 2 := R.div_pos hδ h2pos
      rcases hw (δ / 2) hhalf with ⟨K₀, hK₀⟩
      refine ⟨pair (0, K₀) + 1, fun N hN => ?_⟩
      -- Compute the entry (m, k) of the N-th partial sum of ‖x n‖ e_n
      have hentry : ∀ (n : Nat) (m k : Nat),
          ((SumC0PNormed p hp).vsum n (fun i => (SumC0PNormed p hp).smul (Y.norm (x i)) (sumC0PBasis p hp i))).entry m k =
          if m = 0 ∧ pair (0, k) < n then Y.norm (w k) else 0 := fun n => by
        induction n with
        | zero =>
          intro m k; simp [NormedSpace.vsum, SumC0PNormed]
        | succ n ih =>
          intro m k
          change ((SumC0PNormed p hp).vsum n _).entry m k +
            Y.norm (x n) * (sumC0PBasis p hp n).entry m k = _
          rw [ih m k]
          dsimp only [x, sumC0PBasis]
          cases hu : unpair n with
          | mk mn kn =>
            dsimp only
            cases mn with
            | zero =>
              have hpn : pair (0, kn) = n := by rw [← hu, pair_unpair]
              by_cases hm : m = 0
              · subst hm
                by_cases hk : k = kn
                · subst hk
                  have hlt1 : ¬(pair (0, k) < n) := by omega
                  have hlt2 : pair (0, k) < n + 1 := by omega
                  simp only [hlt1, hlt2, true_and, and_self, ↓reduceIte, R.mul_one, R.zero_add]
                · have hne : pair (0, k) ≠ n := fun heq => hk (by
                    have h1 := unpair_pair 0 k; rw [heq, hu] at h1; injection h1 with _ h2; exact h2.symm)
                  have hiff : pair (0, k) < n + 1 ↔ pair (0, k) < n := by omega
                  simp only [hk, and_false, ↓reduceIte, R.mul_zero, R.add_zero, hiff]
              · simp only [hm, false_and, ↓reduceIte, R.mul_zero, R.add_zero]
            | succ mn' =>
              have hne : ∀ k, pair (0, k) ≠ n := fun k heq => by
                have h1 := unpair_pair 0 k; rw [heq, hu] at h1; injection h1 with h0; omega
              have hiff : pair (0, k) < n + 1 ↔ pair (0, k) < n := by have := hne k; omega
              have hxz : (match (mn' + 1, kn) with | (0, k) => w k | _ => Y.zero) = Y.zero := rfl
              rw [hxz, Y.norm_zero, R.zero_mul, R.add_zero]
              simp only [hiff]
      let diff : SumC0PElem p := (SumC0PNormed p hp).sub ((SumC0PNormed p hp).vsum N
        (fun i => (SumC0PNormed p hp).smul (Y.norm (x i)) (sumC0PBasis p hp i))) v
      have hdiff_row : ∀ m k, diff.entry m k =
          if m = 0 ∧ ¬(pair (0, k) < N) then -(Y.norm (w k)) else 0 := fun m k => by
        change ((SumC0PNormed p hp).vsum N _).entry m k + -(v.entry m k) = _
        rw [hentry N m k]
        dsimp only [v]
        by_cases hm : m = 0
        · subst hm
          by_cases hlt : pair (0, k) < N
          · simp only [hlt, true_and, not_true_eq_false, and_false, ↓reduceIte, R.add_neg]
          · simp only [hlt, true_and, not_false_eq_true, and_self, ↓reduceIte, R.zero_add]
        · simp only [hm, false_and, ↓reduceIte, R.neg_zero, R.add_zero]
      have hrow0_bound : c0Norm (diff.entry 0) ≤ δ / 2 := by
        apply c0Norm_le; intro k
        rw [hdiff_row 0 k]
        by_cases hlt : pair (0, k) < N
        · simp only [hlt, not_true_eq_false, and_false, ↓reduceIte, R.abs_zero]; exact hhalf.1
        · simp only [hlt, not_false_eq_true, and_self, ↓reduceIte, R.abs_neg]
          have hk_ge : K₀ ≤ k := Classical.byContradiction fun hlt' => by
            have h1 := pair_zero_strict_mono (by omega : k < K₀); omega
          have h1 := (hK₀ k hk_ge).1
          have hsub0 : Y.norm (w k) - 0 = Y.norm (w k) := by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
          dsimp only at h1; rw [hsub0] at h1; exact h1
      have htsum_eq : tsumR (fun m => rpow (c0Norm (diff.entry m)) p) = rpow (c0Norm (diff.entry 0)) p := by
        apply HasSumR.tsum_eq
        intro η hη
        refine ⟨1, fun J hJ => ?_⟩
        have hfun : ∀ j, 1 ≤ j →
            finSum j (fun m => rpow (c0Norm (diff.entry m)) p) = rpow (c0Norm (diff.entry 0)) p := fun j hj => by
          induction j with
          | zero => omega
          | succ j ih =>
            cases j with
            | zero => simp only [finSum, R.zero_add]
            | succ j' =>
              have hprev := ih (by omega)
              change finSum (j' + 1) (fun m => rpow (c0Norm (diff.entry m)) p) +
                rpow (c0Norm (diff.entry (j' + 1))) p = _
              rw [hprev]
              have hzero : diff.entry (j' + 1) = fun _ => 0 := funext fun k => by
                rw [hdiff_row (j' + 1) k]; simp
              rw [hzero, c0Norm_zero, rpow_zero, R.add_zero]
        dsimp only; rw [hfun J hJ, R.sub_self, R.abs_zero]; exact hη
      have hnorm_eq : diff.norm = c0Norm (diff.entry 0) := by
        unfold SumC0PElem.norm
        rw [htsum_eq, rpow_mul_exp (c0Norm_nonneg (diff.row_c0 0)) hp0 (R.inv_pos hp0),
            R.mul_inv (fun h0 => hp0.2 h0.symm), rpow_one_exp (c0Norm_nonneg (diff.row_c0 0))]
      have hlt : δ / 2 < δ := by
        have h2half : δ / 2 + δ / 2 = δ := by
          change δ * R.inv 2 + δ * R.inv 2 = δ; rw [← R.left_distrib]
          have h2eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
          have h3 : R.inv 2 + R.inv 2 = 1 := by
            have t := R.mul_inv (fun h0 => h2pos.2 h0.symm); rw [h2eq, R.right_distrib, R.one_mul] at t; exact t
          rw [h3, R.mul_one]
        have t := R.add_lt_add_left hhalf (δ / 2); rw [R.add_zero, h2half] at t; exact t
      change diff.norm < δ
      rw [hnorm_eq]; exact R.lt_of_le_of_lt hrow0_bound hlt
    · -- Prove K ⊆ E-co(x_n): for z = w k₀, take eStar(u) = u.entry 0 k₀!
      intro z ⟨k₀, hz⟩
      rw [hz]
      let eStar : DualFun (SumC0PNormed p hp) := {
        toFun := fun u => u.entry 0 k₀
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl
        bounded := ⟨1, R.zero_lt_one.1, fun u => by
          rw [R.one_mul]
          have h1 : R.abs (u.entry 0 k₀) ≤ c0Norm (u.entry 0) := abs_le_c0Norm (u.row_c0 0) k₀
          have h2 : rpow (c0Norm (u.entry 0)) p ≤ tsumR (fun m => rpow (c0Norm (u.entry m)) p) :=
            R.le_trans (finSum_single_le (n := 1) (f := fun m => rpow (c0Norm (u.entry m)) p)
              (fun _ _ => rpow_nonneg hp0.1) (by omega))
              (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable 1)
          have h3 := rpow_mono_base (rpow_nonneg hp0.1) h2 (R.inv_pos hp0)
          rw [rpow_mul_exp (c0Norm_nonneg (u.row_c0 0)) hp0 (R.inv_pos hp0),
              R.mul_inv (fun h0 => hp0.2 h0.symm), rpow_one_exp (c0Norm_nonneg (u.row_c0 0))] at h3
          exact R.le_trans h1 h3⟩
      }
      refine ⟨eStar, ?_, ?_⟩
      · apply DualFun.opNorm_le eStar R.zero_lt_one.1
        intro u; rw [R.one_mul]
        have h1 : R.abs (u.entry 0 k₀) ≤ c0Norm (u.entry 0) := abs_le_c0Norm (u.row_c0 0) k₀
        have h2 : rpow (c0Norm (u.entry 0)) p ≤ tsumR (fun m => rpow (c0Norm (u.entry m)) p) :=
          R.le_trans (finSum_single_le (n := 1) (f := fun m => rpow (c0Norm (u.entry m)) p)
            (fun _ _ => rpow_nonneg hp0.1) (by omega))
            (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable 1)
        have h3 := rpow_mono_base (rpow_nonneg hp0.1) h2 (R.inv_pos hp0)
        rw [rpow_mul_exp (c0Norm_nonneg (u.row_c0 0)) hp0 (R.inv_pos hp0),
            R.mul_inv (fun h0 => hp0.2 h0.symm), rpow_one_exp (c0Norm_nonneg (u.row_c0 0))] at h3
        exact R.le_trans h1 h3
      · -- Show ∑ eStar(e_n) x_n = w k₀
        intro δ hδ
        refine ⟨pair (0, k₀) + 1, fun N hN => ?_⟩
        have hsum : Y.vsum N (fun n => Y.smul (eStar.toFun (sumC0PBasis p hp n)) (x n)) = w k₀ := by
          have hterm : ∀ n, Y.smul (eStar.toFun (sumC0PBasis p hp n)) (x n) =
              if n = pair (0, k₀) then w k₀ else Y.zero := fun n => by
            dsimp only [eStar, sumC0PBasis, x]
            cases hu : unpair n with
            | mk mn kn =>
              dsimp only
              by_cases hmk : mn = 0 ∧ kn = k₀
              · rcases hmk with ⟨hmn, hkn⟩
                have hne : n = pair (0, k₀) := by rw [← hmn, ← hkn, ← hu, pair_unpair]
                rw [hmn, hkn]
                simp only [hne, and_self, ↓reduceIte, Y.one_smul]
              · have hne : n ≠ pair (0, k₀) := fun heq => by
                  rw [heq, unpair_pair] at hu; injection hu with h1 h2; exact hmk ⟨h1.symm, h2.symm⟩
                have hne' : ¬(0 = mn ∧ k₀ = kn) := fun ⟨h1, h2⟩ => hmk ⟨h1.symm, h2.symm⟩
                simp only [hne, hne', ↓reduceIte, Y.zero_smul]
          have hfun : ∀ j, Y.vsum j (fun n => Y.smul (eStar.toFun (sumC0PBasis p hp n)) (x n)) =
              if pair (0, k₀) < j then w k₀ else Y.zero := fun j => by
            induction j with
            | zero => simp [NormedSpace.vsum]
            | succ j ih =>
              simp only [NormedSpace.vsum, ih, hterm j]
              by_cases h1 : pair (0, k₀) < j
              · have h2 : j ≠ pair (0, k₀) := by omega
                have h3 : pair (0, k₀) < j + 1 := by omega
                simp only [h1, h2, h3, ↓reduceIte, Y.add_zero]
              · by_cases h2 : j = pair (0, k₀)
                · subst h2
                  have h3 : pair (0, k₀) < pair (0, k₀) + 1 := by omega
                  simp only [h1, h3, ↓reduceIte, Y.zero_add]
                · have h3 : ¬(pair (0, k₀) < j + 1) := by omega
                  simp only [h1, h2, h3, ↓reduceIte, Y.add_zero]
          rw [hfun N]; simp only [show pair (0, k₀) < N by omega, ↓reduceIte]
        dsimp only; rw [hsum]; unfold NormedSpace.sub; rw [Y.add_neg, Y.norm_zero]; exact hδ
  rcases hY K hK ε hε with ⟨S, hS⟩
  exact ⟨S, fun k => hS (w k) ⟨k, rfl⟩⟩

/-! ## Section 6: p-Compact Sets, p-AP, ℓ_p(X), and Resolution of Problem 5 -/

-- Definition 10 of Kim & Zheng (2020): p-compact sets and the p-AP
def IsPCompact (X : NormedSpace) (p : R) (_hp : 1 < p) (K : X.carrier → Prop) : Prop :=
  ∃ x : Nat → X.carrier,
    SummableR (fun n => rpow (X.norm (x n)) p) ∧
    ∀ z, K z → ∃ α : Nat → R,
      (∀ N, finSum N (fun n => rpow (R.abs (α n)) (conjExp p)) ≤ 1) ∧
      X.HasSum (fun n => X.smul (α n) (x n)) z

def HasP_AP (X : NormedSpace) (p : R) (hp : 1 < p) : Prop :=
  ∀ K : X.carrier → Prop, IsPCompact X p hp K →
    ∀ ε : R, 0 < ε → ∃ T : FiniteRankOp X, ∀ z, K z → X.norm (X.sub (T.apply z) z) ≤ ε

-- Helper properties of FiniteRankOp
theorem FiniteRankOp.apply_add {X : NormedSpace} (T : FiniteRankOp X) (x y : X.carrier) :
    T.apply (X.add x y) = X.add (T.apply x) (T.apply y) := by
  unfold FiniteRankOp.apply
  generalize T.rank = r
  induction r with
  | zero => exact (X.add_zero X.zero).symm
  | succ k ih =>
    simp only [NormedSpace.vsum, ih, (T.funcs k).map_add, X.add_smul]
    rw [X.add_assoc, ← X.add_assoc (X.vsum k (fun i => X.smul ((T.funcs i).toFun y) (T.vecs i))),
        X.add_comm (X.vsum k (fun i => X.smul ((T.funcs i).toFun y) (T.vecs i))),
        X.add_assoc (X.smul ((T.funcs k).toFun x) (T.vecs k)), ← X.add_assoc]

theorem FiniteRankOp.apply_smul {X : NormedSpace} (T : FiniteRankOp X) (c : R) (x : X.carrier) :
    T.apply (X.smul c x) = X.smul c (T.apply x) := by
  unfold FiniteRankOp.apply
  generalize T.rank = r
  induction r with
  | zero => exact (X.smul_zero c).symm
  | succ k ih =>
    simp only [NormedSpace.vsum, ih, (T.funcs k).map_smul, X.smul_add, X.mul_smul]

theorem FiniteRankOp.apply_zero {X : NormedSpace} (T : FiniteRankOp X) :
    T.apply X.zero = X.zero := by
  have h := T.apply_smul 0 X.zero
  rw [X.zero_smul, X.zero_smul] at h; exact h

theorem FiniteRankOp.apply_neg {X : NormedSpace} (T : FiniteRankOp X) (x : X.carrier) :
    T.apply (X.neg x) = X.neg (T.apply x) := by
  rw [← X.neg_one_smul, T.apply_smul, X.neg_one_smul]

theorem FiniteRankOp.apply_sub {X : NormedSpace} (T : FiniteRankOp X) (x y : X.carrier) :
    T.apply (X.sub x y) = X.sub (T.apply x) (T.apply y) := by
  unfold NormedSpace.sub; rw [T.apply_add, T.apply_neg]

theorem FiniteRankOp.apply_vsum {X : NormedSpace} (T : FiniteRankOp X) (n : Nat) (f : Nat → X.carrier) :
    T.apply (X.vsum n f) = X.vsum n (fun i => T.apply (f i)) := by
  induction n with
  | zero => exact T.apply_zero
  | succ k ih => simp only [NormedSpace.vsum, T.apply_add, ih]

theorem FiniteRankOp.bounded {X : NormedSpace} (T : FiniteRankOp X) :
    ∃ C : R, 0 ≤ C ∧ ∀ x : X.carrier, X.norm (T.apply x) ≤ C * X.norm x := by
  refine ⟨finSum T.rank (fun i => (T.funcs i).opNorm * X.norm (T.vecs i)),
    finSum_nonneg fun i _ => R.mul_nonneg (T.funcs i).opNorm_nonneg (X.norm_nonneg _), fun x => ?_⟩
  unfold FiniteRankOp.apply
  have h1 := X.norm_vsum_le T.rank (fun i => X.smul ((T.funcs i).toFun x) (T.vecs i))
  have h2 : finSum T.rank (fun i => X.norm (X.smul ((T.funcs i).toFun x) (T.vecs i))) ≤
      finSum T.rank (fun i => ((T.funcs i).opNorm * X.norm (T.vecs i)) * X.norm x) := by
    apply finSum_le; intro i _
    rw [X.norm_smul]
    have hf := (T.funcs i).abs_apply_le x
    have hm := R.mul_le_mul_of_nonneg_right hf (X.norm_nonneg (T.vecs i))
    rw [R.mul_assoc, R.mul_comm (X.norm x) (X.norm (T.vecs i)), ← R.mul_assoc] at hm
    exact hm
  have h3 : finSum T.rank (fun i => ((T.funcs i).opNorm * X.norm (T.vecs i)) * X.norm x) =
      finSum T.rank (fun i => (T.funcs i).opNorm * X.norm (T.vecs i)) * X.norm x := by
    rw [R.mul_comm, ← finSum_mul_left]
    congr 1; funext i; exact R.mul_comm _ _
  rw [← h3]; exact R.le_trans h1 h2

def FiniteRankOp.zeroOp (X : NormedSpace) : FiniteRankOp X where
  rank := 0
  funcs := fun _ => DualFun.zero X
  vecs := fun _ => X.zero

def FiniteRankOp.addOp {X : NormedSpace} (T₁ T₂ : FiniteRankOp X) : FiniteRankOp X where
  rank := T₁.rank + T₂.rank
  funcs := fun i => if i < T₁.rank then T₁.funcs i else T₂.funcs (i - T₁.rank)
  vecs := fun i => if i < T₁.rank then T₁.vecs i else T₂.vecs (i - T₁.rank)

theorem FiniteRankOp.addOp_apply {X : NormedSpace} (T₁ T₂ : FiniteRankOp X) (x : X.carrier) :
    (T₁.addOp T₂).apply x = X.add (T₁.apply x) (T₂.apply x) := by
  unfold FiniteRankOp.apply FiniteRankOp.addOp; dsimp only
  have hsplit : ∀ m : Nat,
      X.vsum (T₁.rank + m) (fun i => X.smul ((if i < T₁.rank then T₁.funcs i else T₂.funcs (i - T₁.rank)).toFun x)
        (if i < T₁.rank then T₁.vecs i else T₂.vecs (i - T₁.rank))) =
      X.add (X.vsum T₁.rank (fun i => X.smul ((T₁.funcs i).toFun x) (T₁.vecs i)))
            (X.vsum m (fun i => X.smul ((T₂.funcs i).toFun x) (T₂.vecs i))) := fun m => by
    induction m with
    | zero =>
      simp only [Nat.add_zero, NormedSpace.vsum, X.add_zero]
      have hagree : ∀ k, k ≤ T₁.rank →
          X.vsum k (fun i => X.smul ((if i < T₁.rank then T₁.funcs i else T₂.funcs (i - T₁.rank)).toFun x)
            (if i < T₁.rank then T₁.vecs i else T₂.vecs (i - T₁.rank))) =
          X.vsum k (fun i => X.smul ((T₁.funcs i).toFun x) (T₁.vecs i)) := fun k hk => by
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [NormedSpace.vsum, ih (by omega), show k < T₁.rank by omega, ↓reduceIte]
      exact hagree T₁.rank (Nat.le_refl _)
    | succ m ih =>
      have heq : T₁.rank + (m + 1) = (T₁.rank + m) + 1 := by omega
      rw [heq]; simp only [NormedSpace.vsum, ih, X.add_assoc]
      have hnot : ¬(T₁.rank + m < T₁.rank) := by omega
      have hsub : T₁.rank + m - T₁.rank = m := by omega
      simp only [hnot, hsub, ↓reduceIte]
  exact hsplit T₂.rank

def FiniteRankOp.smulOp {X : NormedSpace} (c : R) (T : FiniteRankOp X) : FiniteRankOp X where
  rank := T.rank
  funcs := T.funcs
  vecs := fun i => X.smul c (T.vecs i)

theorem FiniteRankOp.smulOp_apply {X : NormedSpace} (c : R) (T : FiniteRankOp X) (x : X.carrier) :
    (T.smulOp c).apply x = X.smul c (T.apply x) := by
  unfold FiniteRankOp.apply FiniteRankOp.smulOp; dsimp only
  generalize T.rank = r
  induction r with
  | zero => exact (X.smul_zero c).symm
  | succ k ih =>
    simp only [NormedSpace.vsum, X.smul_add]
    rw [ih, ← X.mul_smul, ← X.mul_smul, R.mul_comm c]

def FiniteRankOp.rankOne {X : NormedSpace} (uStar : DualFun X) (y : X.carrier) : FiniteRankOp X where
  rank := 1
  funcs := fun _ => uStar
  vecs := fun _ => y

theorem FiniteRankOp.rankOne_apply {X : NormedSpace} (uStar : DualFun X) (y x : X.carrier) :
    (FiniteRankOp.rankOne uStar y).apply x = X.smul (uStar.toFun x) y := by
  unfold FiniteRankOp.apply FiniteRankOp.rankOne; simp [NormedSpace.vsum, X.zero_add]

-- The normed space ℓ_p(X)
structure LpElem (X : NormedSpace) (p : R) where
  seq : Nat → X.carrier
  summable : SummableR (fun n => rpow (X.norm (seq n)) p)

theorem LpElem.ext {X : NormedSpace} {p : R} {u v : LpElem X p} (h : ∀ n, u.seq n = v.seq n) : u = v := by
  cases u; cases v; simp only [LpElem.mk.injEq]; funext n; exact h n

noncomputable def LpElem.norm {X : NormedSpace} {p : R} (u : LpElem X p) : R :=
  rpow (tsumR (fun n => rpow (X.norm (u.seq n)) p)) (R.inv p)

noncomputable def LpNormed (X : NormedSpace) (p : R) (hp : 1 < p) : NormedSpace :=
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  {
    carrier := LpElem X p
    zero := {
      seq := fun _ => X.zero
      summable := ⟨0, fun ε hε => ⟨0, fun n _ => by
        have h0 : rpow (X.norm X.zero) p = 0 := by rw [X.norm_zero, rpow_zero]
        have hsum0 : finSum n (fun _ => rpow (X.norm X.zero) p) = 0 := by
          clear ‹0 ≤ n›
          induction n with
          | zero => rfl
          | succ k ih =>
            change finSum k (fun _ => rpow (X.norm X.zero) p) + rpow (X.norm X.zero) p = 0
            rw [ih, h0, R.add_zero]
        dsimp only; rw [hsum0, R.sub_self, R.abs_zero]; exact hε⟩⟩
    }
    add := fun u v => {
      seq := fun n => X.add (u.seq n) (v.seq n)
      summable := by
        have hM : ∀ N, finSum N (fun n => rpow (X.norm (X.add (u.seq n) (v.seq n))) p) ≤
            rpow (u.norm + v.norm) p := fun N => by
          have h1 : finSum N (fun n => rpow (X.norm (X.add (u.seq n) (v.seq n))) p) ≤
              finSum N (fun n => rpow (X.norm (u.seq n) + X.norm (v.seq n)) p) :=
            finSum_le fun n _ => rpow_mono_base (X.norm_nonneg _) (X.norm_add_le _ _) hp0
          have hmink := minkowski_finSum hp N (fun n => X.norm (u.seq n)) (fun n => X.norm (v.seq n))
            (fun n _ => X.norm_nonneg _) (fun n _ => X.norm_nonneg _)
          have h2 : rpow (finSum N (fun n => rpow (X.norm (u.seq n)) p)) (R.inv p) ≤ u.norm :=
            rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
              (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable N) (R.inv_pos hp0)
          have h3 : rpow (finSum N (fun n => rpow (X.norm (v.seq n)) p)) (R.inv p) ≤ v.norm :=
            rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
              (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) v.summable N) (R.inv_pos hp0)
          have h4 := R.le_trans hmink (R.add_le_add h2 h3)
          have h5 := rpow_mono_base (rpow_nonneg (R.inv_pos hp0).1) h4 hp0
          rw [rpow_mul_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1) (R.inv_pos hp0) hp0,
              R.inv_mul (fun h0 => hp0.2 h0.symm),
              rpow_one_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)] at h5
          exact R.le_trans h1 h5
        exact ⟨_, summableR_of_nonneg_bounded (fun _ => rpow_nonneg hp0.1) hM⟩
    }
    neg := fun u => {
      seq := fun n => X.neg (u.seq n)
      summable := by
        have heq : (fun n => rpow (X.norm (X.neg (u.seq n))) p) =
            (fun n => rpow (X.norm (u.seq n)) p) := funext fun n => by rw [X.norm_neg]
        rw [heq]; exact u.summable
    }
    smul := fun c u => {
      seq := fun n => X.smul c (u.seq n)
      summable := by
        have heq : (fun n => rpow (X.norm (X.smul c (u.seq n))) p) =
            (fun n => rpow (R.abs c) p * rpow (X.norm (u.seq n)) p) := funext fun n => by
          rw [X.norm_smul, rpow_mul_base (R.abs_nonneg c) (X.norm_nonneg _) hp0]
        rw [heq]
        exact ⟨rpow (R.abs c) p * tsumR (fun n => rpow (X.norm (u.seq n)) p),
               u.summable.hasSum.mul_left (rpow (R.abs c) p)⟩
    }
    norm := LpElem.norm
    add_comm := fun u v => LpElem.ext fun n => X.add_comm _ _
    add_assoc := fun u v w => LpElem.ext fun n => X.add_assoc _ _ _
    zero_add := fun u => LpElem.ext fun n => X.zero_add _
    add_neg := fun u => LpElem.ext fun n => X.add_neg _
    smul_add := fun c u v => LpElem.ext fun n => X.smul_add _ _ _
    add_smul := fun a b u => LpElem.ext fun n => X.add_smul _ _ _
    mul_smul := fun a b u => LpElem.ext fun n => X.mul_smul _ _ _
    one_smul := fun u => LpElem.ext fun n => X.one_smul _
    norm_nonneg := fun _ => rpow_nonneg (R.inv_pos hp0).1
    norm_eq_zero := fun u hu => LpElem.ext fun n => by
      have htsum0 : tsumR (fun j => rpow (X.norm (u.seq j)) p) = 0 := by
        have hnn : 0 ≤ tsumR (fun j => rpow (X.norm (u.seq j)) p) :=
          R.le_trans (R.le_refl 0) (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable 0)
        have h1 : rpow (LpElem.norm u) p = tsumR (fun j => rpow (X.norm (u.seq j)) p) := by
          unfold LpElem.norm
          rw [rpow_mul_exp hnn (R.inv_pos hp0) hp0, R.inv_mul (fun h0 => hp0.2 h0.symm), rpow_one_exp hnn]
        rw [← h1, hu, rpow_zero]
      have hterm0 : rpow (X.norm (u.seq n)) p = 0 := by
        have hle := R.le_trans
          (finSum_single_le (n := n + 1) (f := fun j => rpow (X.norm (u.seq j)) p)
            (fun _ _ => rpow_nonneg hp0.1) (i := n) (by omega))
          (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable (n + 1))
        rw [htsum0] at hle
        exact R.le_antisymm hle (rpow_nonneg hp0.1)
      have hn0 : X.norm (u.seq n) = 0 := Classical.byContradiction fun hne => by
        have hpos : 0 < X.norm (u.seq n) := ⟨X.norm_nonneg _, fun h => hne h.symm⟩
        exact (rpow_pos hpos hp0.1).2 hterm0.symm
      exact X.norm_eq_zero _ hn0
    norm_smul := fun c u => by
      unfold LpElem.norm
      have heq : (fun n => rpow (X.norm (X.smul c (u.seq n))) p) =
          (fun n => rpow (R.abs c) p * rpow (X.norm (u.seq n)) p) := funext fun n => by
        rw [X.norm_smul, rpow_mul_base (R.abs_nonneg c) (X.norm_nonneg _) hp0]
      change rpow (tsumR (fun n => rpow (X.norm (X.smul c (u.seq n))) p)) (R.inv p) = _
      rw [heq, (u.summable.hasSum.mul_left (rpow (R.abs c) p)).tsum_eq]
      have hnn : 0 ≤ tsumR (fun n => rpow (X.norm (u.seq n)) p) :=
        R.le_trans (R.le_refl 0) (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable 0)
      rw [rpow_mul_base (rpow_nonneg hp0.1) hnn (R.inv_pos hp0),
          rpow_mul_exp (R.abs_nonneg c) hp0 (R.inv_pos hp0),
          R.mul_inv (fun h0 => hp0.2 h0.symm), rpow_one_exp (R.abs_nonneg c)]
    norm_add_le := fun u v => by
      unfold LpElem.norm
      have hM : ∀ N, finSum N (fun n => rpow (X.norm (X.add (u.seq n) (v.seq n))) p) ≤
          rpow (u.norm + v.norm) p := fun N => by
        have h1 : finSum N (fun n => rpow (X.norm (X.add (u.seq n) (v.seq n))) p) ≤
            finSum N (fun n => rpow (X.norm (u.seq n) + X.norm (v.seq n)) p) :=
          finSum_le fun n _ => rpow_mono_base (X.norm_nonneg _) (X.norm_add_le _ _) hp0
        have hmink := minkowski_finSum hp N (fun n => X.norm (u.seq n)) (fun n => X.norm (v.seq n))
          (fun n _ => X.norm_nonneg _) (fun n _ => X.norm_nonneg _)
        have h2 : rpow (finSum N (fun n => rpow (X.norm (u.seq n)) p)) (R.inv p) ≤ u.norm :=
          rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
            (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) u.summable N) (R.inv_pos hp0)
        have h3 : rpow (finSum N (fun n => rpow (X.norm (v.seq n)) p)) (R.inv p) ≤ v.norm :=
          rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
            (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) v.summable N) (R.inv_pos hp0)
        have h4 := R.le_trans hmink (R.add_le_add h2 h3)
        have h5 := rpow_mono_base (rpow_nonneg (R.inv_pos hp0).1) h4 hp0
        rw [rpow_mul_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1) (R.inv_pos hp0) hp0,
            R.inv_mul (fun h0 => hp0.2 h0.symm),
            rpow_one_exp (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)] at h5
        exact R.le_trans h1 h5
      have hs : SummableR (fun n => rpow (X.norm (X.add (u.seq n) (v.seq n))) p) :=
        ⟨_, summableR_of_nonneg_bounded (fun _ => rpow_nonneg hp0.1) hM⟩
      have htsum_le : tsumR (fun n => rpow (X.norm (X.add (u.seq n) (v.seq n))) p) ≤
          rpow (u.norm + v.norm) p := tsumR_le_of_finSum_le hs hM
      have hnn_sum : 0 ≤ u.norm + v.norm := by
        have t := R.add_le_add
          (rpow_nonneg (x := tsumR (fun n => rpow (X.norm (u.seq n)) p)) (R.inv_pos hp0).1)
          (rpow_nonneg (x := tsumR (fun n => rpow (X.norm (v.seq n)) p)) (R.inv_pos hp0).1)
        rw [R.add_zero] at t; exact t
      have hnn_lhs : 0 ≤ tsumR (fun n => rpow (X.norm (X.add (u.seq n) (v.seq n))) p) :=
        R.le_trans (R.le_refl 0) (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) hs 0)
      have hfin := rpow_mono_base hnn_lhs htsum_le (R.inv_pos hp0)
      rw [rpow_mul_exp hnn_sum hp0 (R.inv_pos hp0), R.mul_inv (fun h0 => hp0.2 h0.symm), rpow_one_exp hnn_sum] at hfin
      exact hfin
  }

-- Single-coordinate embedding δ_n(y) ∈ ℓ_p(X)
noncomputable def LpElem.delta {X : NormedSpace} {p : R} (hp : 1 < p) (n : Nat) (y : X.carrier) : LpElem X p :=
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  {
    seq := fun k => if k = n then y else X.zero
    summable := ⟨rpow (X.norm y) p, fun ε hε => ⟨n + 1, fun N hN => by
      have hterm : ∀ k, rpow (X.norm (if k = n then y else X.zero)) p =
          if k = n then rpow (X.norm y) p else 0 := fun k => by
        by_cases hk : k = n
        · simp only [hk, ↓reduceIte]
        · simp only [hk, ↓reduceIte]; rw [X.norm_zero, rpow_zero]
      have hfun : ∀ j, finSum j (fun k => rpow (X.norm (if k = n then y else X.zero)) p) =
          if n < j then rpow (X.norm y) p else 0 := fun j => by
        induction j with
        | zero => simp [finSum]
        | succ j ih =>
          simp only [finSum, ih, hterm j]
          by_cases h1 : n < j
          · have h2 : j ≠ n := by omega
            have h3 : n < j + 1 := by omega
            simp only [h1, h2, h3, ↓reduceIte, R.add_zero]
          · by_cases h2 : j = n
            · subst h2
              have h3 : j < j + 1 := by omega
              simp only [h1, h3, ↓reduceIte, R.zero_add]
            · have h3 : ¬(n < j + 1) := by omega
              simp only [h1, h2, h3, ↓reduceIte, R.add_zero]
      dsimp only; rw [hfun N]; simp only [show n < N by omega, ↓reduceIte, R.sub_self, R.abs_zero]; exact hε⟩⟩
  }

theorem LpElem.delta_norm {X : NormedSpace} {p : R} (hp : 1 < p) (n : Nat) (y : X.carrier) :
    (LpElem.delta hp n y).norm = X.norm y := by
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  unfold LpElem.norm
  have htsum : tsumR (fun k => rpow (X.norm ((LpElem.delta hp n y).seq k)) p) = rpow (X.norm y) p := by
    apply HasSumR.tsum_eq
    intro ε hε; refine ⟨n + 1, fun N hN => ?_⟩
    have hterm : ∀ k, rpow (X.norm ((LpElem.delta hp n y).seq k)) p =
        if k = n then rpow (X.norm y) p else 0 := fun k => by
      dsimp only [LpElem.delta]
      by_cases hk : k = n
      · simp only [hk, ↓reduceIte]
      · simp only [hk, ↓reduceIte]; rw [X.norm_zero, rpow_zero]
    have hfun : ∀ j, finSum j (fun k => rpow (X.norm ((LpElem.delta hp n y).seq k)) p) =
        if n < j then rpow (X.norm y) p else 0 := fun j => by
      induction j with
      | zero => simp [finSum]
      | succ j ih =>
        simp only [finSum, ih, hterm j]
        by_cases h1 : n < j
        · have h2 : j ≠ n := by omega
          have h3 : n < j + 1 := by omega
          simp only [h1, h2, h3, ↓reduceIte, R.add_zero]
        · by_cases h2 : j = n
          · subst h2
            have h3 : j < j + 1 := by omega
            simp only [h1, h3, ↓reduceIte, R.zero_add]
          · have h3 : ¬(n < j + 1) := by omega
            simp only [h1, h2, h3, ↓reduceIte, R.add_zero]
    dsimp only; rw [hfun N]; simp only [show n < N by omega, ↓reduceIte, R.sub_self, R.abs_zero]; exact hε
  rw [htsum, rpow_mul_exp (X.norm_nonneg y) hp0 (R.inv_pos hp0),
      R.mul_inv (fun h0 => hp0.2 h0.symm), rpow_one_exp (X.norm_nonneg y)]

-- Helper: finite sum of delta_n(w_n) converges to w in ℓ_p(X)
private theorem LpElem.trunc_tendsto {X : NormedSpace} {p : R} (hp : 1 < p) (w : LpElem X p) :
    (LpNormed X p hp).Tendsto
      (fun N => (LpNormed X p hp).vsum N (fun n => LpElem.delta hp n (w.seq n))) w := by
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  intro ε hε
  have hεp : 0 < rpow ε p := rpow_pos hε hp0.1
  rcases w.summable.hasSum (rpow ε p) hεp with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  have hseq_trunc : ∀ (m k : Nat),
      ((LpNormed X p hp).vsum m (fun n => LpElem.delta hp n (w.seq n))).seq k =
      if k < m then w.seq k else X.zero := fun m => by
    induction m with
    | zero => intro k; simp [NormedSpace.vsum, LpNormed]
    | succ m ih =>
      intro k
      change X.add (((LpNormed X p hp).vsum m (fun n => LpElem.delta hp n (w.seq n))).seq k)
        (if k = m then w.seq m else X.zero) = _
      rw [ih k]
      by_cases h1 : k < m
      · have h2 : k ≠ m := by omega
        have h3 : k < m + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, X.add_zero]
      · by_cases h2 : k = m
        · subst h2
          have h3 : k < k + 1 := by omega
          simp only [h1, h3, ↓reduceIte, X.zero_add]
        · have h3 : ¬(k < m + 1) := by omega
          simp only [h1, h2, h3, ↓reduceIte, X.add_zero]
  let diff : LpElem X p := (LpNormed X p hp).sub
    ((LpNormed X p hp).vsum N (fun n => LpElem.delta hp n (w.seq n))) w
  have hdiff_seq : ∀ k : Nat, X.norm (diff.seq k) = if k < N then 0 else X.norm (w.seq k) := fun k => by
    change X.norm (X.add (((LpNormed X p hp).vsum N _).seq k) (X.neg (w.seq k))) = _
    rw [hseq_trunc N k]
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte, X.add_neg, X.norm_zero]
    · simp only [hk, ↓reduceIte, X.zero_add, X.norm_neg]
  have htsum_diff : tsumR (fun k => rpow (X.norm (diff.seq k)) p) =
      tsumR (fun k => rpow (X.norm (w.seq k)) p) - finSum N (fun k => rpow (X.norm (w.seq k)) p) := by
    apply HasSumR.tsum_eq
    intro δ hδ
    rcases w.summable.hasSum δ hδ with ⟨M, hM⟩
    refine ⟨Nat.max M N, fun K hK => ?_⟩
    have hsplit : ∀ j, N ≤ j →
        finSum j (fun k => rpow (X.norm (diff.seq k)) p) + finSum N (fun k => rpow (X.norm (w.seq k)) p) =
        finSum j (fun k => rpow (X.norm (w.seq k)) p) := fun j hj => by
      induction j with
      | zero =>
        have hN0 : N = 0 := by omega
        subst hN0; simp [finSum, R.add_zero]
      | succ j ih =>
        by_cases hNj : N ≤ j
        · simp only [finSum]
          rw [R.add_comm (finSum j (fun k => rpow (X.norm (diff.seq k)) p)) (rpow (X.norm (diff.seq j)) p),
              R.add_assoc, R.add_comm (rpow (X.norm (diff.seq j)) p),
              ih hNj]
          have hnot : ¬(j < N) := by omega
          rw [hdiff_seq j]; simp only [hnot, ↓reduceIte]
        · have hjeq : j + 1 = N := by omega
          rw [hjeq]
          have hzero : ∀ m, m ≤ N → finSum m (fun k => rpow (X.norm (diff.seq k)) p) = 0 := fun m hm => by
            induction m with
            | zero => rfl
            | succ m ih' =>
              simp only [finSum, ih' (by omega), hdiff_seq m, show m < N by omega, ↓reduceIte, rpow_zero, R.add_zero]
          rw [hzero N (Nat.le_refl N), R.zero_add]
    have hK_N : N ≤ K := Nat.le_trans (Nat.le_max_right _ _) hK
    have hK_M : M ≤ K := Nat.le_trans (Nat.le_max_left _ _) hK
    have heq : finSum K (fun k => rpow (X.norm (diff.seq k)) p) -
        (tsumR (fun k => rpow (X.norm (w.seq k)) p) - finSum N (fun k => rpow (X.norm (w.seq k)) p)) =
        finSum K (fun k => rpow (X.norm (w.seq k)) p) - tsumR (fun k => rpow (X.norm (w.seq k)) p) := by
      rw [← hsplit K hK_N, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
          R.add_assoc (finSum K (fun k => rpow (X.norm (diff.seq k)) p)),
          R.add_comm (-(tsumR (fun k => rpow (X.norm (w.seq k)) p))) (finSum N (fun k => rpow (X.norm (w.seq k)) p))]
    dsimp only; rw [heq]; exact hM K hK_M
  have hlt_p : tsumR (fun k => rpow (X.norm (diff.seq k)) p) < rpow ε p := by
    rw [htsum_diff]
    have h1 := hN₀ N hN
    dsimp only at h1
    have hle := finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) w.summable N
    have hneg : finSum N (fun k => rpow (X.norm (w.seq k)) p) - tsumR (fun k => rpow (X.norm (w.seq k)) p) ≤ 0 := by
      have t := R.add_le_add_left hle (-(tsumR (fun k => rpow (X.norm (w.seq k)) p)))
      rw [R.neg_add_cancel, R.add_comm (-(tsumR _))] at t; exact t
    rw [R.abs_eq_neg hneg] at h1
    have heq : -(finSum N (fun k => rpow (X.norm (w.seq k)) p) - tsumR (fun k => rpow (X.norm (w.seq k)) p)) =
        tsumR (fun k => rpow (X.norm (w.seq k)) p) - finSum N (fun k => rpow (X.norm (w.seq k)) p) := by
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]; rfl
    rw [heq] at h1; exact h1
  change diff.norm < ε
  unfold LpElem.norm
  exact Classical.byContradiction fun hge => by
    have hle : ε ≤ rpow (tsumR (fun k => rpow (X.norm (diff.seq k)) p)) (R.inv p) := by
      rcases R.le_total ε (rpow (tsumR (fun k => rpow (X.norm (diff.seq k)) p)) (R.inv p)) with h | h
      · exact h
      · exact False.elim (hge ⟨h, fun heq => by
          have hnn : 0 ≤ tsumR (fun k => rpow (X.norm (diff.seq k)) p) :=
            R.le_trans (R.le_refl 0) (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) diff.summable 0)
          have h2 := congrArg (fun z => rpow z p) heq
          rw [rpow_mul_exp hnn (R.inv_pos hp0) hp0, R.inv_mul (fun h0 => hp0.2 h0.symm), rpow_one_exp hnn] at h2
          exact hlt_p.2 h2⟩)
    have hnn : 0 ≤ tsumR (fun k => rpow (X.norm (diff.seq k)) p) :=
      R.le_trans (R.le_refl 0) (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) diff.summable 0)
    have hpow := rpow_mono_base hε.1 hle hp0
    rw [rpow_mul_exp hnn (R.inv_pos hp0) hp0, R.inv_mul (fun h0 => hp0.2 h0.symm), rpow_one_exp hnn] at hpow
    exact (R.lt_iff_le_not_le.mp hlt_p).2 hpow

-- Dual representation of Λ ∈ (ℓ_p(X))* with ‖Λ‖ ≤ 1
private theorem lp_dual_rep {X : NormedSpace} {p : R} (hp : 1 < p)
    (Λ : DualFun (LpNormed X p hp)) (hΛ : Λ.opNorm ≤ 1) :
    ∃ xStar : Nat → DualFun X,
      (∀ n y, (xStar n).toFun y = Λ.toFun (LpElem.delta hp n y)) ∧
      (∀ N, finSum N (fun n => rpow (xStar n).opNorm (conjExp p)) ≤ 1) ∧
      (∀ w : LpElem X p, HasSumR (fun n => (xStar n).toFun (w.seq n)) (Λ.toFun w)) := by
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  have hq1 : 1 < conjExp p := conjExp_gt_one hp
  have hq0 : 0 < conjExp p := R.lt_trans R.zero_lt_one hq1
  have hq_sub : 0 < conjExp p - 1 := R.sub_pos.mpr hq1
  let xStar : Nat → DualFun X := fun n => {
    toFun := fun y => Λ.toFun (LpElem.delta hp n y)
    map_add := fun y₁ y₂ => by
      have heq : LpElem.delta hp n (X.add y₁ y₂) =
          (LpNormed X p hp).add (LpElem.delta hp n y₁) (LpElem.delta hp n y₂) :=
        LpElem.ext fun k => by
          dsimp only [LpElem.delta, LpNormed]
          by_cases hk : k = n <;> simp [hk, X.add_zero]
      rw [heq]; exact Λ.map_add _ _
    map_smul := fun c y => by
      have heq : LpElem.delta hp n (X.smul c y) =
          (LpNormed X p hp).smul c (LpElem.delta hp n y) :=
        LpElem.ext fun k => by
          dsimp only [LpElem.delta, LpNormed]
          by_cases hk : k = n <;> simp [hk, X.smul_zero]
      rw [heq]; exact Λ.map_smul c _
    bounded := ⟨1, R.zero_lt_one.1, fun y => by
      have h1 := Λ.abs_apply_le (LpElem.delta hp n y)
      change R.abs (Λ.toFun (LpElem.delta hp n y)) ≤ Λ.opNorm * (LpElem.delta hp n y).norm at h1
      rw [LpElem.delta_norm hp n y] at h1
      exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right hΛ (X.norm_nonneg y))⟩
  }
  refine ⟨xStar, fun _ _ => rfl, ?_, ?_⟩
  · -- Prove ∀ N, finSum N (‖xStar n‖^q) ≤ 1
    intro N
    -- Show finSum N (‖xStar n‖^q) ≤ 1 + ε for every ε > 0? Even cleaner: for every η ∈ (0, 1),
    -- η * (finSum N)^(1/q) ≤ 1, hence finSum N ≤ 1!
    let S := finSum N (fun n => rpow (xStar n).opNorm (conjExp p))
    have hS_nn : 0 ≤ S := finSum_nonneg fun _ _ => rpow_nonneg hq0.1
    by_cases hS0 : S = 0
    · change S ≤ 1; rw [hS0]; exact R.zero_lt_one.1
    · have hS_pos : 0 < S := ⟨hS_nn, fun h => hS0 h.symm⟩
      -- For every δ ∈ (0, 1), show (1 - δ) * S ≤ S^(1/p)!
      have hscaled : ∀ η : R, 0 < η → η < 1 → η * S ≤ rpow S (R.inv p) := fun η hη0 hη1 => by
        -- For each n < N, pick y_n with ‖y_n‖ ≤ 1 and (xStar n)(y_n) ≥ η * ‖xStar n‖!
        have hex_y : ∀ n : Nat, ∃ y : X.carrier, X.norm y ≤ 1 ∧ η * (xStar n).opNorm ≤ (xStar n).toFun y := fun n => by
          by_cases hn0 : (xStar n).opNorm = 0
          · refine ⟨X.zero, by rw [X.norm_zero]; exact R.zero_lt_one.1, ?_⟩
            rw [hn0, R.mul_zero, (xStar n).map_zero]; exact R.le_refl 0
          · have hnpos : 0 < (xStar n).opNorm := ⟨(xStar n).opNorm_nonneg, fun h => hn0 h.symm⟩
            have hlt : η * (xStar n).opNorm < (xStar n).opNorm := by
              have t := R.mul_lt_mul_of_pos_right hη1 hnpos; rw [R.one_mul] at t; exact t
            have hnot_ub : ¬IsUpperBound (fun r : R => ∃ y : X.carrier, X.norm y ≤ 1 ∧ r = R.abs ((xStar n).toFun y))
                (η * (xStar n).opNorm) := fun hub => by
              have hle := R.sup_le ⟨0, X.zero, by rw [X.norm_zero]; exact R.zero_lt_one.1,
                by rw [(xStar n).map_zero, R.abs_zero]⟩ hub
              exact (R.lt_iff_le_not_le.mp hlt).2 hle
            have hex : ∃ y : X.carrier, X.norm y ≤ 1 ∧ η * (xStar n).opNorm < R.abs ((xStar n).toFun y) :=
              Classical.byContradiction fun hno => hnot_ub fun r ⟨y, hy1, hr⟩ =>
                hr ▸ Classical.byContradiction fun hgt => hno ⟨y, hy1, R.not_le.mp hgt⟩
            rcases hex with ⟨y, hy1, hylt⟩
            rcases R.le_total 0 ((xStar n).toFun y) with hypos | hyneg
            · rw [R.abs_eq_self hypos] at hylt; exact ⟨y, hy1, hylt.1⟩
            · rw [R.abs_eq_neg hyneg] at hylt
              exact ⟨X.neg y, by rw [X.norm_neg]; exact hy1, by rw [(xStar n).map_neg]; exact hylt.1⟩
        let y : Nat → X.carrier := fun n => Classical.choose (hex_y n)
        have hy1 : ∀ n, X.norm (y n) ≤ 1 := fun n => (Classical.choose_spec (hex_y n)).1
        have hy_ge : ∀ n, η * (xStar n).opNorm ≤ (xStar n).toFun (y n) := fun n => (Classical.choose_spec (hex_y n)).2
        -- Build z = ∑_{n < N} delta_n (‖xStar n‖^(q - 1) • y_n)
        let z : LpElem X p := (LpNormed X p hp).vsum N
          (fun n => LpElem.delta hp n (X.smul (rpow (xStar n).opNorm (conjExp p - 1)) (y n)))
        have hΛz : Λ.toFun z = finSum N (fun n => rpow (xStar n).opNorm (conjExp p - 1) * (xStar n).toFun (y n)) := by
          dsimp only [z]
          have hv := DualFun.map_vsum Λ N (fun n => LpElem.delta hp n (X.smul (rpow (xStar n).opNorm (conjExp p - 1)) (y n)))
          rw [hv]
          congr 1; funext n
          change (xStar n).toFun (X.smul (rpow (xStar n).opNorm (conjExp p - 1)) (y n)) = _
          exact (xStar n).map_smul _ _
        have hlower : η * S ≤ Λ.toFun z := by
          rw [hΛz]; dsimp only [S]; rw [← finSum_mul_left]
          apply finSum_le; intro n _
          have hpow : rpow (xStar n).opNorm (conjExp p) =
              rpow (xStar n).opNorm (conjExp p - 1) * (xStar n).opNorm := by
            by_cases h0 : (xStar n).opNorm = 0
            · rw [h0, rpow_zero, R.mul_zero]
            · have hpos : 0 < (xStar n).opNorm := ⟨(xStar n).opNorm_nonneg, fun h => h0 h.symm⟩
              have hq_eq : conjExp p = (conjExp p - 1) + 1 := (R.sub_add_cancel (conjExp p) 1).symm
              calc rpow (xStar n).opNorm (conjExp p)
                  = rpow (xStar n).opNorm ((conjExp p - 1) + 1) := congrArg (rpow _) hq_eq
                _ = rpow (xStar n).opNorm (conjExp p - 1) * rpow (xStar n).opNorm 1 :=
                    rpow_add_exp hpos hq_sub R.zero_lt_one
                _ = rpow (xStar n).opNorm (conjExp p - 1) * (xStar n).opNorm := by
                    rw [rpow_one_exp (xStar n).opNorm_nonneg]
          rw [hpow, ← R.mul_assoc, R.mul_comm η (rpow (xStar n).opNorm (conjExp p - 1)), R.mul_assoc]
          exact R.mul_le_mul_of_nonneg_left (hy_ge n) (rpow_nonneg hq_sub.1)
        -- Upper bound: Λ.toFun z ≤ z.norm ≤ S^(1/p)
        have hseq_z : ∀ (m k : Nat),
            ((LpNormed X p hp).vsum m (fun n => LpElem.delta hp n
              (X.smul (rpow (xStar n).opNorm (conjExp p - 1)) (y n)))).seq k =
            if k < m then X.smul (rpow (xStar k).opNorm (conjExp p - 1)) (y k) else X.zero := fun m => by
          induction m with
          | zero => intro k; simp [NormedSpace.vsum, LpNormed]
          | succ m ih =>
            intro k
            change X.add (((LpNormed X p hp).vsum m _).seq k)
              (if k = m then X.smul (rpow (xStar m).opNorm (conjExp p - 1)) (y m) else X.zero) = _
            rw [ih k]
            by_cases h1 : k < m
            · have h2 : k ≠ m := by omega
              have h3 : k < m + 1 := by omega
              simp only [h1, h2, h3, ↓reduceIte, X.add_zero]
            · by_cases h2 : k = m
              · subst h2
                have h3 : k < k + 1 := by omega
                simp only [h1, h3, ↓reduceIte, X.zero_add]
              · have h3 : ¬(k < m + 1) := by omega
                simp only [h1, h2, h3, ↓reduceIte, X.add_zero]
        have hz_tsum : tsumR (fun k => rpow (X.norm (z.seq k)) p) ≤ S := by
          apply tsumR_le_of_finSum_le z.summable
          intro K
          have hbound : ∀ m, finSum m (fun k => rpow (X.norm (z.seq k)) p) ≤ S := fun m => by
            -- Terms for k ≥ N are 0, terms for k < N are ≤ ‖xStar k‖^q
            have hterm : ∀ k, rpow (X.norm (z.seq k)) p ≤
                if k < N then rpow (xStar k).opNorm (conjExp p) else 0 := fun k => by
              dsimp only [z]; rw [hseq_z N k]
              by_cases hk : k < N
              · simp only [hk, ↓reduceIte, X.norm_smul, R.abs_eq_self (rpow_nonneg hq_sub.1)]
                have h1 : rpow (xStar k).opNorm (conjExp p - 1) * X.norm (y k) ≤
                    rpow (xStar k).opNorm (conjExp p - 1) := by
                  have t := R.mul_le_mul_of_nonneg_left (hy1 k) (rpow_nonneg (x := (xStar k).opNorm) hq_sub.1)
                  rw [R.mul_one] at t; exact t
                have h2 := rpow_mono_base (R.mul_nonneg (rpow_nonneg hq_sub.1) (X.norm_nonneg _)) h1 hp0
                rw [rpow_mul_exp (xStar k).opNorm_nonneg hq_sub hp0, R.mul_comm (conjExp p - 1) p,
                    conjExp_mul_sub_one hp] at h2
                exact h2
              · simp only [hk, ↓reduceIte]; rw [X.norm_zero, rpow_zero]; exact R.le_refl 0
            have hle1 := finSum_le (n := m) (fun k _ => hterm k)
            have hle2 : finSum m (fun k => if k < N then rpow (xStar k).opNorm (conjExp p) else 0) ≤ S := by
              by_cases hmN : m ≤ N
              · have heq : finSum m (fun k => if k < N then rpow (xStar k).opNorm (conjExp p) else 0) =
                    finSum m (fun k => rpow (xStar k).opNorm (conjExp p)) := by
                  clear hle1
                  induction m with
                  | zero => rfl
                  | succ j ih => simp only [finSum, ih (by omega), show j < N by omega, ↓reduceIte]
                rw [heq]; exact finSum_mono (fun _ => rpow_nonneg hq0.1) hmN
              · have heq : ∀ j, N ≤ j →
                    finSum j (fun k => if k < N then rpow (xStar k).opNorm (conjExp p) else 0) = S := fun j hj => by
                  induction j with
                  | zero =>
                    have hN0 : N = 0 := by omega
                    dsimp only [S]; rw [hN0]; rfl
                  | succ j ih =>
                    by_cases hNj : N ≤ j
                    · simp only [finSum, ih hNj, show ¬(j < N) by omega, ↓reduceIte, R.add_zero]
                    · have hjeq : j + 1 = N := by omega
                      rw [hjeq]
                      have hagree : ∀ t, t ≤ N →
                          finSum t (fun k => if k < N then rpow (xStar k).opNorm (conjExp p) else 0) =
                          finSum t (fun k => rpow (xStar k).opNorm (conjExp p)) := fun t ht => by
                        induction t with
                        | zero => rfl
                        | succ t ih' => simp only [finSum, ih' (by omega), show t < N by omega, ↓reduceIte]
                      exact hagree N (Nat.le_refl N)
                rw [heq m (by omega)]; exact R.le_refl S
            exact R.le_trans hle1 hle2
          exact hbound K
        have hz_norm : z.norm ≤ rpow S (R.inv p) := by
          unfold LpElem.norm
          have hnn : 0 ≤ tsumR (fun k => rpow (X.norm (z.seq k)) p) :=
            R.le_trans (R.le_refl 0) (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) z.summable 0)
          exact rpow_mono_base hnn hz_tsum (R.inv_pos hp0)
        have hupper : Λ.toFun z ≤ z.norm := by
          have h1 := R.le_trans (R.le_abs (Λ.toFun z)) (Λ.abs_apply_le z)
          change Λ.toFun z ≤ Λ.opNorm * z.norm at h1
          have h2 := R.mul_le_mul_of_nonneg_right hΛ ((LpNormed X p hp).norm_nonneg z)
          rw [R.one_mul] at h2; exact R.le_trans h1 h2
        exact R.le_trans hlower (R.le_trans hupper hz_norm)
      -- Since η * S ≤ S^(1/p) for all η ∈ (0, 1), S ≤ S^(1/p)!
      have hS_le : S ≤ rpow S (R.inv p) := by
        apply R.le_of_forall_pos_le_add; intro ε hε
        let δ := if ε / (2 * S) < 1 then ε / (2 * S) else 1 / 2
        have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
        have hδ0 : 0 < δ := by
          dsimp only [δ]; split; exact R.div_pos hε (R.mul_pos h2pos hS_pos); exact R.div_pos R.zero_lt_one h2pos
        have hδ1 : δ < 1 := by
          dsimp only [δ]; split; assumption
          apply R.lt_of_mul_lt_mul_left h2pos
          rw [R.mul_comm 2 (1 / 2), R.div_mul_cancel (fun h0 => h2pos.2 h0.symm), R.mul_one]
          change R.ofQ (Q.ofNat 1) < R.ofQ (Q.ofNat 2); rw [R.ofQ_lt]
          show QRep.lt ⟨1, 1, by omega⟩ ⟨2, 1, by omega⟩; unfold QRep.lt; dsimp only; omega
        have hη0 : 0 < 1 - δ := R.sub_pos.mpr hδ1
        have hη1 : 1 - δ < 1 := by
          have t := R.add_lt_add_left hδ0 (1 - δ); rw [R.add_zero, R.sub_add_cancel] at t; exact t
        have h1 := hscaled (1 - δ) hη0 hη1
        rw [R.sub_mul, R.one_mul] at h1
        have hδS : δ * S ≤ ε := by
          dsimp only [δ]; split
          · have hne2 : (2 : R) ≠ 0 := fun h0 => h2pos.2 h0.symm
            have hneS : S ≠ 0 := hS0
            have heq : (ε / (2 * S)) * S = ε / 2 := by
              change (ε * R.inv (2 * S)) * S = ε * R.inv 2
              rw [R.inv_mul_inv hne2 hneS, ← R.mul_assoc ε (R.inv 2) (R.inv S), R.mul_assoc (ε * R.inv 2),
                  R.inv_mul hneS, R.mul_one]
            rw [heq]
            have h2half : ε / 2 + ε / 2 = ε := by
              change ε * R.inv 2 + ε * R.inv 2 = ε; rw [← R.left_distrib]
              have h2eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
              have h3 : R.inv 2 + R.inv 2 = 1 := by
                have t := R.mul_inv hne2; rw [h2eq, R.right_distrib, R.one_mul] at t; exact t
              rw [h3, R.mul_one]
            have t := R.add_le_add_left (R.div_pos hε h2pos).1 (ε / 2); rw [R.add_zero, h2half] at t; exact t
          · next hge =>
            have hle1 : 1 ≤ ε / (2 * S) := by
              rcases R.le_total 1 (ε / (2 * S)) with h | h
              · exact h
              · by_cases heq : ε / (2 * S) = 1
                · rw [heq]; exact R.le_refl 1
                · exact False.elim (hge ⟨h, heq⟩)
            have hm := R.mul_le_mul_of_nonneg_right hle1 (R.mul_pos h2pos hS_pos).1
            rw [R.one_mul, R.div_mul_cancel (fun h0 => (R.mul_pos h2pos hS_pos).2 h0.symm)] at hm
            have hhalf_le : (1 / 2) * S ≤ 2 * S := by
              apply R.mul_le_mul_of_nonneg_right _ hS_nn
              have h12 : (1 : R) / 2 ≤ 1 := by
                apply R.le_of_mul_le_mul_right h2pos
                rw [R.div_mul_cancel (fun h0 => h2pos.2 h0.symm), R.one_mul]
                exact R.ofNat_le_ofNat (m := 1) (n := 2) (by omega)
              exact R.le_trans h12 (R.ofNat_le_ofNat (m := 1) (n := 2) (by omega))
            exact R.le_trans hhalf_le hm
        have t := R.add_le_add h1 hδS
        rw [R.sub_add_cancel] at t; exact t
      -- Now S ≤ S^(1/p) with S > 0 and p > 1 implies S ≤ 1!
      have hS_split : S = rpow S (R.inv p) * rpow S (R.inv (conjExp p)) := by
        rw [← rpow_add_exp hS_pos (R.inv_pos hp0) (R.inv_pos hq0), inv_add_inv_conjExp hp, rpow_one_exp hS_nn]
      have hSq_le : rpow S (R.inv (conjExp p)) ≤ 1 := by
        apply R.le_of_mul_le_mul_left (rpow_pos hS_pos (R.inv_pos hp0).1)
        rw [← hS_split, R.mul_one]; exact hS_le
      have hpow := rpow_mono_base (rpow_nonneg (R.inv_pos hq0).1) hSq_le hq0
      rw [rpow_mul_exp hS_nn (R.inv_pos hq0) hq0, R.inv_mul (fun h0 => hq0.2 h0.symm),
          rpow_one_exp hS_nn, rpow_one_base hq0.1] at hpow
      exact hpow
  · -- Prove HasSumR (fun n => (xStar n).toFun (w.seq n)) (Λ.toFun w)
    intro w ε hε
    rcases LpElem.trunc_tendsto hp w ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have heq : finSum n (fun k => (xStar k).toFun (w.seq k)) =
        Λ.toFun ((LpNormed X p hp).vsum n (fun k => (LpElem.delta hp k (w.seq k) : (LpNormed X p hp).carrier))) := by
      exact (DualFun.map_vsum Λ n (fun k => (LpElem.delta hp k (w.seq k) : (LpNormed X p hp).carrier))).symm
    have hsub_eq := DualFun.map_sub Λ ((LpNormed X p hp).vsum n (fun k => (LpElem.delta hp k (w.seq k) : (LpNormed X p hp).carrier))) w
    dsimp only; rw [heq, ← hsub_eq]
    have h1 := Λ.abs_apply_le ((LpNormed X p hp).sub ((LpNormed X p hp).vsum n (fun k => LpElem.delta hp k (w.seq k))) w)
    have h2 := R.mul_le_mul_of_nonneg_right hΛ ((LpNormed X p hp).norm_nonneg ((LpNormed X p hp).sub ((LpNormed X p hp).vsum n (fun k => LpElem.delta hp k (w.seq k))) w))
    rw [R.one_mul] at h2
    exact R.lt_of_le_of_lt (R.le_trans h1 h2) (hN n hn)

/-! ### Main Theorem: Affirmative Resolution of Problem 5 (Kim & Zheng, Mathematics 2020, Section 3, p. 13) -/

theorem problem5_kim_zheng_2020
    (X : BanachSpace) (p : R) (hp : 1 < p)
    (hXstar : HasSumC0P_AP (DualBanach X.toNormedSpace).toNormedSpace p hp) :
    HasP_AP X.toNormedSpace p hp := by
  have hp0 : 0 < p := R.lt_trans R.zero_lt_one hp
  have hq1 : 1 < conjExp p := conjExp_gt_one hp
  have hq0 : 0 < conjExp p := R.lt_trans R.zero_lt_one hq1
  intro K hK ε hε
  rcases hK with ⟨x, hx_sum, hK_mem⟩
  -- Proof by contradiction: assume no finite-rank operator approximates id_X within ε on K
  exact Classical.byContradiction fun hno => by
    let V := LpNormed X.toNormedSpace p hp
    let v₀ : LpElem X.toNormedSpace p := ⟨x, hx_sum⟩
    let M : V.carrier → Prop := fun w => ∃ T : FiniteRankOp X.toNormedSpace, ∀ n, w.seq n = T.apply (x n)
    have hM_zero : M V.zero := ⟨FiniteRankOp.zeroOp X.toNormedSpace, fun _ => rfl⟩
    have hM_add : ∀ w₁ w₂, M w₁ → M w₂ → M (V.add w₁ w₂) := fun w₁ w₂ ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ =>
      ⟨T₁.addOp T₂, fun n => by
        change X.toNormedSpace.add (w₁.seq n) (w₂.seq n) = (T₁.addOp T₂).apply (x n)
        rw [hT₁ n, hT₂ n, FiniteRankOp.addOp_apply]⟩
    have hM_smul : ∀ c w, M w → M (V.smul c w) := fun c w ⟨T, hT⟩ =>
      ⟨T.smulOp c, fun n => by
        change X.toNormedSpace.smul c (w.seq n) = (T.smulOp c).apply (x n)
        rw [hT n, FiniteRankOp.smulOp_apply]⟩
    -- Distance bound: for every m ∈ M, ε ≤ ‖v₀ - m‖_V
    have hdist : ∀ m, M m → ε ≤ V.norm (V.sub v₀ m) := fun m ⟨T, hT⟩ => by
      have hex_z : ∃ z, K z ∧ ε < X.toNormedSpace.norm (X.toNormedSpace.sub (T.apply z) z) :=
        Classical.byContradiction fun hall => hno ⟨T, fun z hz =>
          Classical.byContradiction fun hgt => hall ⟨z, hz, R.not_le.mp hgt⟩⟩
      rcases hex_z with ⟨z, hzK, hz_gt⟩
      rcases hK_mem z hzK with ⟨α, hα_ball, hα_sum⟩
      -- Show ‖T z - z‖ ≤ ‖v₀ - m‖_V
      have hle_V : X.toNormedSpace.norm (X.toNormedSpace.sub (T.apply z) z) ≤ V.norm (V.sub v₀ m) := by
        apply R.le_of_forall_pos_le_add; intro δ hδ
        rcases T.bounded with ⟨CT, hCT0, hCT⟩
        have hC1_pos : 0 < CT + 1 := by
          have t := R.add_lt_add_left R.zero_lt_one CT; rw [R.add_zero] at t
          exact R.lt_of_le_of_lt hCT0 t
        rcases hα_sum (δ / (CT + 1)) (R.div_pos hδ hC1_pos) with ⟨N, hN⟩
        let sN := X.toNormedSpace.vsum N (fun n => X.toNormedSpace.smul (α n) (x n))
        have h1 : X.toNormedSpace.norm (X.toNormedSpace.sub (T.apply z) z) ≤
            X.toNormedSpace.norm (X.toNormedSpace.sub (T.apply sN) sN) +
            (X.toNormedSpace.norm (X.toNormedSpace.sub (T.apply z) (T.apply sN)) +
             X.toNormedSpace.norm (X.toNormedSpace.sub sN z)) := by
          have s1 := X.toNormedSpace.norm_sub_triangle (T.apply z) (T.apply sN) z
          have s2 := X.toNormedSpace.norm_sub_triangle (T.apply sN) sN z
          have s3 := R.le_trans s1 (R.add_le_add (R.le_refl _) s2)
          rw [← R.add_assoc, R.add_comm (X.toNormedSpace.norm (X.toNormedSpace.sub (T.apply z) (T.apply sN))),
              R.add_assoc] at s3
          exact s3
        have htail : X.toNormedSpace.norm (X.toNormedSpace.sub (T.apply z) (T.apply sN)) +
            X.toNormedSpace.norm (X.toNormedSpace.sub sN z) ≤ δ := by
          have hTdiff : X.toNormedSpace.norm (X.toNormedSpace.sub (T.apply z) (T.apply sN)) ≤
              CT * X.toNormedSpace.norm (X.toNormedSpace.sub sN z) := by
            rw [← T.apply_sub, ← X.toNormedSpace.norm_sub_comm z sN]
            exact hCT _
          have hsum := R.add_le_add hTdiff (R.le_refl (X.toNormedSpace.norm (X.toNormedSpace.sub sN z)))
          have hfac : CT * X.toNormedSpace.norm (X.toNormedSpace.sub sN z) +
              X.toNormedSpace.norm (X.toNormedSpace.sub sN z) =
              (CT + 1) * X.toNormedSpace.norm (X.toNormedSpace.sub sN z) := by
            rw [R.right_distrib, R.one_mul]
          rw [hfac] at hsum
          have hlt := R.mul_lt_mul_of_pos_left (hN N (Nat.le_refl N)) hC1_pos
          have hrhs : (CT + 1) * (δ / (CT + 1)) = δ := by
            rw [R.mul_comm, R.div_mul_cancel (fun h0 => hC1_pos.2 h0.symm)]
          rw [hrhs] at hlt
          exact R.le_trans hsum hlt.1
        -- Bound ‖T sN - sN‖ = ‖∑_{n<N} α_n (T x_n - x_n)‖ ≤ ‖v₀ - m‖_V by Holder!
        have hmain : X.toNormedSpace.norm (X.toNormedSpace.sub (T.apply sN) sN) ≤ V.norm (V.sub v₀ m) := by
          have heq : X.toNormedSpace.sub (T.apply sN) sN =
              X.toNormedSpace.vsum N (fun n => X.toNormedSpace.smul (α n) (X.toNormedSpace.sub (T.apply (x n)) (x n))) := by
            dsimp only [sN]
            rw [T.apply_vsum]
            clear h1 htail hN
            induction N with
            | zero =>
              simp only [NormedSpace.vsum]; unfold NormedSpace.sub
              rw [← X.toNormedSpace.neg_one_smul, X.toNormedSpace.smul_zero, X.toNormedSpace.add_zero]
            | succ k ih =>
              simp only [NormedSpace.vsum]
              unfold NormedSpace.sub at ih ⊢
              rw [← X.toNormedSpace.neg_one_smul (X.toNormedSpace.add _ _), X.toNormedSpace.smul_add,
                  X.toNormedSpace.neg_one_smul, X.toNormedSpace.neg_one_smul,
                  T.apply_smul, ← X.toNormedSpace.neg_one_smul (X.toNormedSpace.smul (α k) (x k)),
                  ← X.toNormedSpace.mul_smul, R.mul_comm (-1) (α k), X.toNormedSpace.mul_smul,
                  X.toNormedSpace.neg_one_smul,
                  X.toNormedSpace.add_assoc, ← X.toNormedSpace.add_assoc (X.toNormedSpace.smul (α k) (T.apply (x k))),
                  X.toNormedSpace.add_comm (X.toNormedSpace.smul (α k) (T.apply (x k))),
                  X.toNormedSpace.add_assoc (X.toNormedSpace.neg (X.toNormedSpace.vsum k _)),
                  ← X.toNormedSpace.add_assoc (X.toNormedSpace.vsum k _), ih, X.toNormedSpace.smul_add]
          rw [heq]
          have htri := X.toNormedSpace.norm_vsum_le N
            (fun n => X.toNormedSpace.smul (α n) (X.toNormedSpace.sub (T.apply (x n)) (x n)))
          have hnorm_eq : (fun n => X.toNormedSpace.norm (X.toNormedSpace.smul (α n) (X.toNormedSpace.sub (T.apply (x n)) (x n)))) =
              (fun n => X.toNormedSpace.norm ((V.sub v₀ m).seq n) * R.abs (α n)) := funext fun n => by
            rw [X.toNormedSpace.norm_smul, R.mul_comm (R.abs (α n)), X.toNormedSpace.norm_sub_comm]
            congr 2; change X.toNormedSpace.sub (x n) (T.apply (x n)) = X.toNormedSpace.add (x n) (X.toNormedSpace.neg (m.seq n))
            rw [hT n]; rfl
          rw [hnorm_eq] at htri
          have hhold := holder_finSum hp N (fun n => X.toNormedSpace.norm ((V.sub v₀ m).seq n))
            (fun n => R.abs (α n)) (fun _ _ => X.toNormedSpace.norm_nonneg _) (fun _ _ => R.abs_nonneg _)
          have hA : rpow (finSum N (fun n => rpow (X.toNormedSpace.norm ((V.sub v₀ m).seq n)) p)) (R.inv p) ≤
              V.norm (V.sub v₀ m) :=
            rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
              (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) (V.sub v₀ m).summable N) (R.inv_pos hp0)
          have hB : rpow (finSum N (fun n => rpow (R.abs (α n)) (conjExp p))) (R.inv (conjExp p)) ≤ 1 := by
            have t := rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hq0.1) (hα_ball N) (R.inv_pos hq0)
            rw [rpow_one_base (R.inv_pos hq0).1] at t; exact t
          have hAB : rpow (finSum N (fun n => rpow (X.toNormedSpace.norm ((V.sub v₀ m).seq n)) p)) (R.inv p) *
              rpow (finSum N (fun n => rpow (R.abs (α n)) (conjExp p))) (R.inv (conjExp p)) ≤
              V.norm (V.sub v₀ m) := by
            have s1 := R.mul_le_mul_of_nonneg_right hA (rpow_nonneg (x := finSum N (fun n => rpow (R.abs (α n)) (conjExp p))) (R.inv_pos hq0).1)
            have s2 := R.mul_le_mul_of_nonneg_left hB (V.norm_nonneg (V.sub v₀ m))
            rw [R.mul_one] at s2; exact R.le_trans s1 s2
          exact R.le_trans (R.le_trans htri hhold) hAB
        exact R.le_trans h1 (R.add_le_add hmain htail)
      exact R.le_trans hz_gt.1 hle_V
    -- Apply Hahn-Banach separation on ℓ_p(X)!
    rcases hahn_banach_sep V M hM_zero hM_add hM_smul v₀ ε hε hdist with ⟨Λ, hΛ_norm, hΛ_M, hΛ_v0⟩
    rcases lp_dual_rep hp Λ hΛ_norm with ⟨xStar, _hxStar_def, hxStar_lq, hΛ_sum⟩
    -- Step 2a: ∑ ‖xStar n‖ ‖x n‖ < ∞ (by Holder's inequality)
    let c : Nat → R := fun n => (xStar n).opNorm * X.toNormedSpace.norm (x n)
    have hc_nn : ∀ n, 0 ≤ c n := fun n => R.mul_nonneg (xStar n).opNorm_nonneg (X.toNormedSpace.norm_nonneg _)
    have hc_sum : SummableR c := by
      have hM : ∀ N, finSum N c ≤ v₀.norm := fun N => by
        have hhold := holder_finSum hp N (fun n => X.toNormedSpace.norm (x n)) (fun n => (xStar n).opNorm)
          (fun _ _ => X.toNormedSpace.norm_nonneg _) (fun _ _ => (xStar _).opNorm_nonneg)
        have hcomm : finSum N c = finSum N (fun n => X.toNormedSpace.norm (x n) * (xStar n).opNorm) := by
          congr 1; funext n; exact R.mul_comm _ _
        rw [hcomm]
        have hA : rpow (finSum N (fun n => rpow (X.toNormedSpace.norm (x n)) p)) (R.inv p) ≤ v₀.norm :=
          rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hp0.1)
            (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) hx_sum N) (R.inv_pos hp0)
        have hB : rpow (finSum N (fun n => rpow (xStar n).opNorm (conjExp p))) (R.inv (conjExp p)) ≤ 1 := by
          have t := rpow_mono_base (finSum_nonneg fun _ _ => rpow_nonneg hq0.1) (hxStar_lq N) (R.inv_pos hq0)
          rw [rpow_one_base (R.inv_pos hq0).1] at t; exact t
        have s1 := R.mul_le_mul_of_nonneg_right hA (rpow_nonneg (x := finSum N (fun n => rpow (xStar n).opNorm (conjExp p))) (R.inv_pos hq0).1)
        have s2 := R.mul_le_mul_of_nonneg_left hB ((LpNormed X.toNormedSpace p hp).norm_nonneg v₀)
        rw [R.mul_one] at s2
        exact R.le_trans hhold (R.le_trans s1 s2)
      exact ⟨_, summableR_of_nonneg_bounded hc_nn hM⟩
    -- Step 2b: For every uStar ∈ X*, ∑ uStar(x n) • xStar n = 0 in X*!
    have hdual_zero : ∀ uStar : DualFun X.toNormedSpace,
        (DualNormed X.toNormedSpace).HasSum
          (fun n => (DualNormed X.toNormedSpace).smul (uStar.toFun (x n)) (xStar n))
          (DualNormed X.toNormedSpace).zero := fun uStar => by
      -- First show the partial sums are Cauchy in DualBanach X
      have hcauchy : (DualNormed X.toNormedSpace).IsCauchy
          (fun N => (DualNormed X.toNormedSpace).vsum N
            (fun n => (DualNormed X.toNormedSpace).smul (uStar.toFun (x n)) (xStar n))) := fun δ hδ => by
        let C := uStar.opNorm + 1
        have hC_pos : 0 < C := by
          have t := R.add_lt_add_left R.zero_lt_one uStar.opNorm; rw [R.add_zero] at t
          exact R.lt_of_le_of_lt uStar.opNorm_nonneg t
        rcases hc_sum.hasSum (δ / (2 * C)) (R.div_pos hδ (R.mul_pos (R.ofNat_pos (n := 2) (by omega)) hC_pos)) with ⟨N₀, hN₀⟩
        refine ⟨N₀, fun m n hm hn => ?_⟩
        -- Bound ‖vsum m - vsum n‖ ≤ C * |finSum m c - finSum n c| < δ
        have hdiff_le : ∀ a b : Nat, a ≤ b →
            (DualNormed X.toNormedSpace).norm
              ((DualNormed X.toNormedSpace).sub
                ((DualNormed X.toNormedSpace).vsum b (fun i => (DualNormed X.toNormedSpace).smul (uStar.toFun (x i)) (xStar i)))
                ((DualNormed X.toNormedSpace).vsum a (fun i => (DualNormed X.toNormedSpace).smul (uStar.toFun (x i)) (xStar i)))) ≤
            C * (finSum b c - finSum a c) := fun a b hab => by
          induction hab with
          | refl =>
            unfold NormedSpace.sub
            rw [(DualNormed X.toNormedSpace).add_neg, (DualNormed X.toNormedSpace).norm_zero, R.sub_self, R.mul_zero]
            exact R.le_refl 0
          | @step k hak ih =>
            have htri := (DualNormed X.toNormedSpace).norm_sub_triangle
              ((DualNormed X.toNormedSpace).vsum (k + 1) (fun i => (DualNormed X.toNormedSpace).smul (uStar.toFun (x i)) (xStar i)))
              ((DualNormed X.toNormedSpace).vsum k (fun i => (DualNormed X.toNormedSpace).smul (uStar.toFun (x i)) (xStar i)))
              ((DualNormed X.toNormedSpace).vsum a (fun i => (DualNormed X.toNormedSpace).smul (uStar.toFun (x i)) (xStar i)))
            have hstep_sub : (DualNormed X.toNormedSpace).sub
                ((DualNormed X.toNormedSpace).vsum (k + 1) (fun i => (DualNormed X.toNormedSpace).smul (uStar.toFun (x i)) (xStar i)))
                ((DualNormed X.toNormedSpace).vsum k (fun i => (DualNormed X.toNormedSpace).smul (uStar.toFun (x i)) (xStar i))) =
                (DualNormed X.toNormedSpace).smul (uStar.toFun (x k)) (xStar k) := by
              unfold NormedSpace.sub; dsimp only [NormedSpace.vsum]
              rw [(DualNormed X.toNormedSpace).add_comm ((DualNormed X.toNormedSpace).vsum k _),
                  (DualNormed X.toNormedSpace).add_assoc, (DualNormed X.toNormedSpace).add_neg,
                  (DualNormed X.toNormedSpace).add_zero]
            rw [hstep_sub] at htri
            have hns := (DualNormed X.toNormedSpace).norm_smul (uStar.toFun (x k)) (xStar k)
            rw [hns] at htri
            have hterm : R.abs (uStar.toFun (x k)) * (xStar k).opNorm ≤ C * c k := by
              have h1 := R.mul_le_mul_of_nonneg_right (uStar.abs_apply_le (x k)) (xStar k).opNorm_nonneg
              have h2 : (uStar.opNorm * X.toNormedSpace.norm (x k)) * (xStar k).opNorm = uStar.opNorm * c k := by
                dsimp only [c]; rw [R.mul_assoc, R.mul_comm (X.toNormedSpace.norm (x k)) (xStar k).opNorm]
              rw [h2] at h1
              have hleC : uStar.opNorm ≤ C := by
                have t := R.add_le_add_left R.zero_lt_one.1 uStar.opNorm; rw [R.add_zero] at t; exact t
              exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right hleC (hc_nn k))
            have hsum := R.le_trans htri (R.add_le_add hterm ih)
            have hfac : C * c k + C * (finSum k c - finSum a c) = C * (finSum (k + 1) c - finSum a c) := by
              rw [← R.left_distrib]; congr 1; simp only [finSum]
              rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm (c k), R.add_assoc,
                  R.add_comm (-finSum a c) (c k), ← R.add_assoc]
            rw [hfac] at hsum; exact hsum
        have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
        have h2half : ∀ t : R, t / 2 + t / 2 = t := fun t => by
          change t * R.inv 2 + t * R.inv 2 = t; rw [← R.left_distrib]
          have h2eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
          have h3 : R.inv 2 + R.inv 2 = 1 := by
            have s := R.mul_inv (fun h0 => h2pos.2 h0.symm); rw [h2eq, R.right_distrib, R.one_mul] at s; exact s
          rw [h3, R.mul_one]
        have hdiff_c : R.abs (finSum m c - finSum n c) < δ / C := by
          have htri := R.abs_sub_triangle (finSum m c) (tsumR c) (finSum n c)
          rw [R.abs_sub_comm (tsumR c) (finSum n c)] at htri
          have hsum := R.add_lt_add (hN₀ m hm) (hN₀ n hn)
          have hdiv_eq : δ / (2 * C) = (δ / C) / 2 := by
            change δ * R.inv (2 * C) = (δ * R.inv C) * R.inv 2
            rw [R.inv_mul_inv (fun h0 => h2pos.2 h0.symm) (fun h0 => hC_pos.2 h0.symm),
                R.mul_comm (R.inv 2) (R.inv C), ← R.mul_assoc]
          rw [hdiv_eq, h2half (δ / C)] at hsum
          exact R.lt_of_le_of_lt htri hsum
        have hCdiff : C * R.abs (finSum m c - finSum n c) < δ := by
          have hm1 := R.mul_lt_mul_of_pos_left hdiff_c hC_pos
          rw [R.mul_comm C (δ / C), R.div_mul_cancel (fun h0 => hC_pos.2 h0.symm)] at hm1
          exact hm1
        by_cases hmn : m ≤ n
        · rw [(DualNormed X.toNormedSpace).norm_sub_comm]
          have h1 := hdiff_le m n hmn
          have hnn : 0 ≤ finSum n c - finSum m c := R.sub_nonneg.mpr (finSum_mono hc_nn hmn)
          rw [← R.abs_eq_self hnn, R.abs_sub_comm] at h1
          exact R.lt_of_le_of_lt h1 hCdiff
        · have hnm : n ≤ m := by omega
          have h1 := hdiff_le n m hnm
          have hnn : 0 ≤ finSum m c - finSum n c := R.sub_nonneg.mpr (finSum_mono hc_nn hnm)
          rw [← R.abs_eq_self hnn] at h1
          exact R.lt_of_le_of_lt h1 hCdiff
      -- By completeness of DualBanach X, the series converges to some gStar ∈ X*
      rcases (DualBanach X.toNormedSpace).complete _ hcauchy with ⟨gStar, hgStar⟩
      -- Show gStar = 0 by testing on every y ∈ X via rank-1 operator T = uStar ⊗ y!
      have hg0 : gStar = (DualNormed X.toNormedSpace).zero := DualFun.ext fun y => by
        -- On the one hand, ∑ uStar(x n) * (xStar n)(y) = gStar(y)
        have h1 : HasSumR (fun n => uStar.toFun (x n) * (xStar n).toFun y) (gStar.toFun y) := fun δ hδ => by
          by_cases hy0 : X.toNormedSpace.norm y = 0
          · refine ⟨0, fun N _ => ?_⟩
            have hyz := X.toNormedSpace.norm_eq_zero y hy0
            rw [hyz, gStar.map_zero]
            have hsum0 : finSum N (fun n => uStar.toFun (x n) * (xStar n).toFun X.toNormedSpace.zero) = 0 := by
              clear ‹0 ≤ N›
              induction N with
              | zero => rfl
              | succ k ih =>
                simp only [finSum, ih, (xStar k).map_zero, R.mul_zero, R.add_zero]
            dsimp only; rw [hsum0, R.sub_self, R.abs_zero]; exact hδ
          · have hypos : 0 < X.toNormedSpace.norm y := ⟨X.toNormedSpace.norm_nonneg y, fun h => hy0 h.symm⟩
            rcases hgStar (δ / X.toNormedSpace.norm y) (R.div_pos hδ hypos) with ⟨N, hN⟩
            refine ⟨N, fun n hn => ?_⟩
            have heval : finSum n (fun k => uStar.toFun (x k) * (xStar k).toFun y) =
                ((DualNormed X.toNormedSpace).vsum n
                  (fun k => (DualNormed X.toNormedSpace).smul (uStar.toFun (x k)) (xStar k))).toFun y := by
              clear hN hn
              induction n with
              | zero => rfl
              | succ k ih => simp only [finSum, NormedSpace.vsum, ih]; rfl
            dsimp only; rw [heval]
            have hdiff := DualFun.abs_apply_le
              ((DualNormed X.toNormedSpace).sub
                ((DualNormed X.toNormedSpace).vsum n (fun k => (DualNormed X.toNormedSpace).smul (uStar.toFun (x k)) (xStar k)))
                gStar) y
            have hm := R.mul_lt_mul_of_pos_right (hN n hn) hypos
            rw [R.div_mul_cancel hy0] at hm
            exact R.lt_of_le_of_lt hdiff hm
        -- On the other hand, w_T := (uStar(x n) • y)_n ∈ M, so Λ(w_T) = 0, and by hΛ_sum, ∑ uStar(x n) * (xStar n)(y) = 0!
        let T := FiniteRankOp.rankOne uStar y
        have hwT_sum : SummableR (fun n => rpow (X.toNormedSpace.norm (T.apply (x n))) p) := by
          rcases T.bounded with ⟨CT, hCT0, hCT⟩
          have hM : ∀ N, finSum N (fun n => rpow (X.toNormedSpace.norm (T.apply (x n))) p) ≤
              rpow CT p * tsumR (fun n => rpow (X.toNormedSpace.norm (x n)) p) := fun N => by
            have h1 : finSum N (fun n => rpow (X.toNormedSpace.norm (T.apply (x n))) p) ≤
                finSum N (fun n => rpow CT p * rpow (X.toNormedSpace.norm (x n)) p) :=
              finSum_le fun n _ => by
                rw [← rpow_mul_base hCT0 (X.toNormedSpace.norm_nonneg _) hp0]
                exact rpow_mono_base (X.toNormedSpace.norm_nonneg _) (hCT (x n)) hp0
            rw [finSum_mul_left] at h1
            exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left
              (finSum_le_tsumR (fun _ => rpow_nonneg hp0.1) hx_sum N) (rpow_nonneg hp0.1))
          exact ⟨_, summableR_of_nonneg_bounded (fun _ => rpow_nonneg hp0.1) hM⟩
        let wT : LpElem X.toNormedSpace p := ⟨fun n => T.apply (x n), hwT_sum⟩
        have hwT_M : M wT := ⟨T, fun _ => rfl⟩
        have hΛ0 : Λ.toFun wT = 0 := hΛ_M wT hwT_M
        have h2 := hΛ_sum wT
        rw [hΛ0] at h2
        have hfun_eq : (fun n => (xStar n).toFun (wT.seq n)) = (fun n => uStar.toFun (x n) * (xStar n).toFun y) :=
          funext fun n => by
            dsimp only [wT, T]
            rw [FiniteRankOp.rankOne_apply, (xStar n).map_smul]
        rw [hfun_eq] at h2
        exact HasSumR.unique h1 h2
      rw [← hg0]; exact hgStar
    -- Step 2c: Rescale xStar into a c₀-null sequence wStar in X* using telescoping √R_n!
    let R0 : R := tsumR c
    have hR0_pos : 0 < R0 := by
      have hR0_nn : 0 ≤ R0 := R.le_trans (R.le_refl 0) (finSum_le_tsumR hc_nn hc_sum 0)
      refine ⟨hR0_nn, fun h0 => ?_⟩
      -- If tsumR c = 0, then c n = 0 for all n, so (xStar n)(x n) = 0 for all n, so Λ(v₀) = 0, contradicting ε ≤ Λ(v₀)!
      have hterm0 : ∀ n, (xStar n).toFun (x n) = 0 := fun n => by
        have hcn : c n ≤ 0 := by
          rw [h0]
          exact R.le_trans (finSum_single_le (n := n + 1) (f := c) (fun _ _ => hc_nn _) (i := n) (by omega))
            (finSum_le_tsumR hc_nn hc_sum (n + 1))
        have hcn0 : c n = 0 := R.le_antisymm hcn (hc_nn n)
        have habs := (xStar n).abs_apply_le (x n)
        change R.abs ((xStar n).toFun (x n)) ≤ c n at habs
        rw [hcn0] at habs
        exact R.abs_eq_zero.mp (R.le_antisymm habs (R.abs_nonneg _))
      have hsum0 : HasSumR (fun n => (xStar n).toFun (x n)) 0 := fun δ hδ => ⟨0, fun N _ => by
        have hz : finSum N (fun n => (xStar n).toFun (x n)) = 0 := by
          clear ‹0 ≤ N›
          induction N with | zero => rfl | succ k ih => simp only [finSum, ih, hterm0 k, R.add_zero]
        dsimp only; rw [hz, R.sub_self, R.abs_zero]; exact hδ⟩
      have hΛ_eq0 : Λ.toFun v₀ = 0 := HasSumR.unique (hΛ_sum v₀) hsum0
      rw [hΛ_eq0] at hΛ_v0
      exact (R.lt_iff_le_not_le.mp hε).2 hΛ_v0
    let Rtail : Nat → R := fun n => R0 - finSum n c
    have hRtail_nn : ∀ n, 0 ≤ Rtail n := fun n => R.sub_nonneg.mpr (finSum_le_tsumR hc_nn hc_sum n)
    have hRtail_diff : ∀ n, Rtail n - Rtail (n + 1) = c n := fun n => by
      dsimp only [Rtail, finSum]
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_add, R.neg_add,
          R.neg_neg, R.neg_neg]
      rw [R.add_comm (-R0), ← R.add_assoc (R0 + -finSum n c), R.add_assoc R0,
          ← R.add_assoc (-finSum n c) (finSum n c), R.neg_add_cancel, R.zero_add,
          R.add_comm R0 (c n), R.add_assoc, R.add_neg, R.add_zero]
    let r : Nat → R := fun n => R.sqrt (Rtail n) + R.sqrt (Rtail (n + 1))
    have hr_nn : ∀ n, 0 ≤ r n := fun n => by
      have t := R.add_le_add (R.sqrt_nonneg (Rtail n)) (R.sqrt_nonneg (Rtail (n + 1)))
      rw [R.add_zero] at t; exact t
    let wStar : Nat → DualFun X.toNormedSpace := fun n =>
      if c n = 0 then (DualNormed X.toNormedSpace).zero
      else (DualNormed X.toNormedSpace).smul (r n / (xStar n).opNorm) (xStar n)
    -- Show wStar is a c₀-null sequence in X*!
    have hwStar_null : IsC0NullSet (DualNormed X.toNormedSpace) wStar := fun δ hδ => by
      have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
      have hδ2 : 0 < (δ / 2) * (δ / 2) := R.mul_pos (R.div_pos hδ h2pos) (R.div_pos hδ h2pos)
      rcases hc_sum.hasSum ((δ / 2) * (δ / 2)) hδ2 with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hsub0 : ∀ a : R, a - 0 = a := fun a => by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      dsimp only; rw [hsub0, R.abs_eq_self ((DualNormed X.toNormedSpace).norm_nonneg (wStar n))]
      have hwnorm : (DualNormed X.toNormedSpace).norm (wStar n) ≤ r n := by
        dsimp only [wStar]
        by_cases hcn : c n = 0
        · simp only [hcn, ↓reduceIte]
          rw [(DualNormed X.toNormedSpace).norm_zero]; exact hr_nn n
        · simp only [hcn, ↓reduceIte]
          have hxn0 : (xStar n).opNorm ≠ 0 := fun h0 => hcn (by dsimp only [c]; rw [h0, R.zero_mul])
          have hxn_pos : 0 < (xStar n).opNorm := ⟨(xStar n).opNorm_nonneg, fun h => hxn0 h.symm⟩
          have hns := (DualNormed X.toNormedSpace).norm_smul (r n / (xStar n).opNorm) (xStar n)
          rw [hns, R.abs_eq_self (R.div_nonneg (hr_nn n) hxn_pos)]
          change (r n / (xStar n).opNorm) * (xStar n).opNorm ≤ r n
          rw [R.div_mul_cancel hxn0]
          exact R.le_refl (r n)
      have hRt_lt : Rtail n < (δ / 2) * (δ / 2) := by
        have h1 := hN n hn; dsimp only at h1
        have hle := finSum_le_tsumR hc_nn hc_sum n
        have hneg : finSum n c - R0 ≤ 0 := by
          have t := R.add_le_add_left hle (-R0); rw [R.neg_add_cancel, R.add_comm (-R0)] at t; exact t
        rw [R.abs_eq_neg hneg] at h1
        have heq : -(finSum n c - R0) = Rtail n := by
          dsimp only [Rtail]; rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]; rfl
        rw [heq] at h1; exact h1
      have hRt1_le : Rtail (n + 1) ≤ Rtail n := by
        rw [← R.sub_nonneg, hRtail_diff n]; exact hc_nn n
      have hsq_lt : R.sqrt (Rtail n) < δ / 2 := Classical.byContradiction fun hge => by
        have hle : δ / 2 ≤ R.sqrt (Rtail n) := by
          rcases R.le_total (δ / 2) (R.sqrt (Rtail n)) with h | h; exact h
          exact False.elim (hge ⟨h, fun heq => by
            have := congrArg (fun z => z * z) heq
            rw [R.sqrt_mul_sqrt (hRtail_nn n)] at this; exact hRt_lt.2 this⟩)
        have hsq := R.le_trans (R.mul_le_mul_of_nonneg_right hle (R.div_pos hδ h2pos).1)
          (R.mul_le_mul_of_nonneg_left hle (R.sqrt_nonneg _))
        rw [R.sqrt_mul_sqrt (hRtail_nn n)] at hsq
        exact (R.lt_iff_le_not_le.mp hRt_lt).2 hsq
      have hsq1_lt : R.sqrt (Rtail (n + 1)) < δ / 2 :=
        R.lt_of_le_of_lt (nthRoot_mono (n := 2) (by omega) (hRtail_nn (n + 1)) hRt1_le) hsq_lt
      have h2half : δ / 2 + δ / 2 = δ := by
        change δ * R.inv 2 + δ * R.inv 2 = δ; rw [← R.left_distrib]
        have h2eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
        have h3 : R.inv 2 + R.inv 2 = 1 := by
          have s := R.mul_inv (fun h0 => h2pos.2 h0.symm); rw [h2eq, R.right_distrib, R.one_mul] at s; exact s
        rw [h3, R.mul_one]
      have hr_lt : r n < δ := by
        dsimp only [r]; rw [← h2half]; exact R.add_lt_add hsq_lt hsq1_lt
      exact R.lt_of_le_of_lt hwnorm hr_lt
    -- Apply Step 1 (sumC0P_AP_approx_null_seq) to wStar with tolerance δ := ε / (2 * √R0)!
    have hsqrtR0_pos : 0 < R.sqrt R0 := ⟨R.sqrt_nonneg R0, fun h0 => by
      have hsq := R.sqrt_mul_sqrt hR0_pos.1; rw [← h0, R.zero_mul] at hsq; exact hR0_pos.2 hsq⟩
    have h2pos : (0 : R) < 2 := R.ofNat_pos (n := 2) (by omega)
    let δ := ε / (2 * R.sqrt R0)
    have hδ_pos : 0 < δ := R.div_pos hε (R.mul_pos h2pos hsqrtR0_pos)
    rcases sumC0P_AP_approx_null_seq (DualNormed X.toNormedSpace) p hp hXstar wStar hwStar_null δ hδ_pos with ⟨S, hS⟩
    -- Step 2d: Show ∑ (S (xStar n))(x n) = 0!
    have hS_sum0 : HasSumR (fun n => (S.apply (xStar n)).toFun (x n)) 0 := by
      -- For each i < S.rank, ∑ (S.funcs i)(xStar n) * (S.vecs i)(x n) = (S.funcs i)(∑ (S.vecs i)(x n) • xStar n) = 0!
      have hterm_zero : ∀ i : Nat,
          HasSumR (fun n => (S.funcs i).toFun (xStar n) * (S.vecs i).toFun (x n)) 0 := fun i => by
        intro η hη
        rcases (S.funcs i).bounded with ⟨Cφ, hCφ0, hCφ⟩
        have hC1 : 0 < Cφ + 1 := by
          have t := R.add_lt_add_left R.zero_lt_one Cφ; rw [R.add_zero] at t
          exact R.lt_of_le_of_lt hCφ0 t
        rcases hdual_zero (S.vecs i) (η / (Cφ + 1)) (R.div_pos hη hC1) with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        have heq : finSum n (fun k => (S.funcs i).toFun (xStar k) * (S.vecs i).toFun (x k)) =
            (S.funcs i).toFun ((DualNormed X.toNormedSpace).vsum n
              (fun k => (DualNormed X.toNormedSpace).smul ((S.vecs i).toFun (x k)) (xStar k))) := by
          rw [DualFun.map_vsum (S.funcs i)]
          congr 1; funext k
          have hms := DualFun.map_smul (S.funcs i) ((S.vecs i).toFun (x k)) (xStar k)
          rw [hms, R.mul_comm]
        have hsub0 : ∀ a : R, a - 0 = a := fun a => by rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
        dsimp only; rw [heq, hsub0]
        have h1 := hCφ ((DualNormed X.toNormedSpace).vsum n
          (fun k => (DualNormed X.toNormedSpace).smul ((S.vecs i).toFun (x k)) (xStar k)))
        have hle_C1 : Cφ ≤ Cφ + 1 := by
          have t := R.add_le_add_left R.zero_lt_one.1 Cφ; rw [R.add_zero] at t; exact t
        have h2 := R.le_trans h1 (R.mul_le_mul_of_nonneg_right hle_C1 ((DualNormed X.toNormedSpace).norm_nonneg _))
        have hsubz : (DualNormed X.toNormedSpace).sub
            ((DualNormed X.toNormedSpace).vsum n (fun k => (DualNormed X.toNormedSpace).smul ((S.vecs i).toFun (x k)) (xStar k)))
            (DualNormed X.toNormedSpace).zero =
            (DualNormed X.toNormedSpace).vsum n (fun k => (DualNormed X.toNormedSpace).smul ((S.vecs i).toFun (x k)) (xStar k)) := by
          unfold NormedSpace.sub
          rw [← (DualNormed X.toNormedSpace).neg_one_smul, (DualNormed X.toNormedSpace).smul_zero,
              (DualNormed X.toNormedSpace).add_zero]
        have h3 := hN n hn; rw [hsubz] at h3
        have hm := R.mul_lt_mul_of_pos_left h3 hC1
        have hrhs : (Cφ + 1) * (η / (Cφ + 1)) = η := by
          rw [R.mul_comm, R.div_mul_cancel (fun h0 => hC1.2 h0.symm)]
        rw [hrhs] at hm
        exact R.lt_of_le_of_lt h2 hm
      -- Sum over i < S.rank!
      have hfun_eq : (fun n => (S.apply (xStar n)).toFun (x n)) =
          (fun n => finSum S.rank (fun i => (S.funcs i).toFun (xStar n) * (S.vecs i).toFun (x n))) := funext fun n => by
        unfold FiniteRankOp.apply
        generalize S.rank = k
        induction k with
        | zero => rfl
        | succ k ih =>
          change ((DualNormed X.toNormedSpace).vsum k _).toFun (x n) +
            (S.funcs k).toFun (xStar n) * (S.vecs k).toFun (x n) = _
          rw [ih]; rfl
      rw [hfun_eq]
      generalize S.rank = k
      induction k with
      | zero => exact fun η hη => ⟨0, fun N _ => by
          have hz : finSum N (fun n => finSum 0 (fun i => (S.funcs i).toFun (xStar n) * (S.vecs i).toFun (x n))) = 0 := by
            clear ‹0 ≤ N›
            induction N with
            | zero => rfl
            | succ j ih =>
              change finSum j (fun n => finSum 0 (fun i => (S.funcs i).toFun (xStar n) * (S.vecs i).toFun (x n))) + 0 = 0
              rw [ih, R.add_zero]
          dsimp only; rw [hz, R.sub_self, R.abs_zero]; exact hη⟩
      | succ k ih =>
        have hadd := ih.add (hterm_zero k)
        rw [R.add_zero] at hadd; exact hadd
    -- Step 2e: Final telescoping bound: ε ≤ Λ(v₀) = ∑ (xStar n - S(xStar n))(x n) ≤ δ * √R0 = ε / 2!
    have hdiff_sum : HasSumR (fun n => ((DualNormed X.toNormedSpace).sub (xStar n) (S.apply (xStar n))).toFun (x n)) (Λ.toFun v₀) := by
      have hneg := hS_sum0.mul_left (-1)
      rw [R.mul_zero] at hneg
      have hcomb := (hΛ_sum v₀).add hneg
      rw [R.add_zero] at hcomb
      have heq : (fun n => (xStar n).toFun (v₀.seq n) + (-1) * (S.apply (xStar n)).toFun (x n)) =
          (fun n => ((DualNormed X.toNormedSpace).sub (xStar n) (S.apply (xStar n))).toFun (x n)) := funext fun n => by
        dsimp only [v₀]; rw [R.neg_mul, R.one_mul]; rfl
      rw [heq] at hcomb; exact hcomb
    -- Bound every partial sum by δ * √R0 = ε / 2
    have hfin_bound : ∀ N : Nat,
        finSum N (fun n => ((DualNormed X.toNormedSpace).sub (xStar n) (S.apply (xStar n))).toFun (x n)) ≤ ε / 2 := fun N => by
      have hterm : ∀ n, ((DualNormed X.toNormedSpace).sub (xStar n) (S.apply (xStar n))).toFun (x n) ≤
          δ * (R.sqrt (Rtail n) - R.sqrt (Rtail (n + 1))) := fun n => by
        by_cases hcn0 : c n = 0
        · -- If c n = 0, either ‖x n‖ = 0 or ‖xStar n‖ = 0; in both cases LHS = 0 ≤ RHS!
          have hlhs0 : ((DualNormed X.toNormedSpace).sub (xStar n) (S.apply (xStar n))).toFun (x n) = 0 := by
            by_cases hxn : X.toNormedSpace.norm (x n) = 0
            · rw [X.toNormedSpace.norm_eq_zero (x n) hxn]; exact DualFun.map_zero _
            · have hxs0 : (xStar n).opNorm = 0 := Classical.byContradiction fun hne => by
                have hp1 : 0 < (xStar n).opNorm := ⟨(xStar n).opNorm_nonneg, fun h => hne h.symm⟩
                have hp2 : 0 < X.toNormedSpace.norm (x n) := ⟨X.toNormedSpace.norm_nonneg _, fun h => hxn h.symm⟩
                exact (R.mul_pos hp1 hp2).2 hcn0.symm
              have hxs_z : xStar n = (DualNormed X.toNormedSpace).zero :=
                (DualNormed X.toNormedSpace).norm_eq_zero _ hxs0
              rw [hxs_z, S.apply_zero]
              unfold NormedSpace.sub
              rw [← (DualNormed X.toNormedSpace).neg_one_smul, (DualNormed X.toNormedSpace).smul_zero,
                  (DualNormed X.toNormedSpace).add_zero]; rfl
          rw [hlhs0]
          have hRt1_le : Rtail (n + 1) ≤ Rtail n := by rw [← R.sub_nonneg, hRtail_diff n]; exact hc_nn n
          exact R.mul_nonneg hδ_pos.1 (R.sub_nonneg.mpr (nthRoot_mono (n := 2) (by omega) (hRtail_nn (n + 1)) hRt1_le))
        · -- c n > 0, so ‖xStar n‖ > 0 and r n > 0
          have hcpos : 0 < c n := ⟨hc_nn n, fun h => hcn0 h.symm⟩
          have hxs_ne : (xStar n).opNorm ≠ 0 := fun h0 => hcn0 (by dsimp only [c]; rw [h0, R.zero_mul])
          have hxs_pos : 0 < (xStar n).opNorm := ⟨(xStar n).opNorm_nonneg, fun h => hxs_ne h.symm⟩
          have hr_pos : 0 < r n := by
            have hRt_pos : 0 < Rtail n := by
              have h1 : c n ≤ Rtail n := by
                have t := R.add_le_add_left (hRtail_nn (n + 1)) (Rtail n - Rtail (n + 1))
                rw [R.add_zero, R.sub_add_cancel, hRtail_diff n] at t; exact t
              exact R.lt_of_lt_of_le hcpos h1
            have hsq_pos : 0 < R.sqrt (Rtail n) := ⟨R.sqrt_nonneg _, fun h0 => by
              have hsq := R.sqrt_mul_sqrt (hRtail_nn n); rw [← h0, R.zero_mul] at hsq; exact hRt_pos.2 hsq⟩
            dsimp only [r]
            have t := R.add_le_add_left (R.sqrt_nonneg (Rtail (n + 1))) (R.sqrt (Rtail n))
            rw [R.add_zero] at t; exact R.lt_of_lt_of_le hsq_pos t
          have hr_ne : r n ≠ 0 := fun h0 => hr_pos.2 h0.symm
          -- Since wStar n = (r n / ‖xStar n‖) • xStar n, we have xStar n = (‖xStar n‖ / r n) • wStar n!
          have hxStar_eq : xStar n = (DualNormed X.toNormedSpace).smul ((xStar n).opNorm / r n) (wStar n) := by
            have hw_eq : wStar n = (DualNormed X.toNormedSpace).smul (r n / (xStar n).opNorm) (xStar n) := by
              dsimp only [wStar]; simp only [hcn0, ↓reduceIte]; rfl
            have hms := (DualNormed X.toNormedSpace).mul_smul ((xStar n).opNorm / r n) (r n / (xStar n).opNorm) (xStar n)
            rw [hw_eq, ← hms]
            have hcoef : ((xStar n).opNorm / r n) * (r n / (xStar n).opNorm) = 1 := by
              change ((xStar n).opNorm * R.inv (r n)) * (r n * R.inv (xStar n).opNorm) = 1
              rw [R.mul_assoc (xStar n).opNorm, ← R.mul_assoc (R.inv (r n)) (r n), R.inv_mul hr_ne,
                  R.one_mul, R.mul_inv hxs_ne]
            rw [hcoef]
            exact ((DualNormed X.toNormedSpace).one_smul (xStar n)).symm
          have hnorm_sub : (DualNormed X.toNormedSpace).norm ((DualNormed X.toNormedSpace).sub (xStar n) (S.apply (xStar n))) ≤
              ((xStar n).opNorm / r n) * δ := by
            have hsub_eq : (DualNormed X.toNormedSpace).sub (xStar n) (S.apply (xStar n)) =
                (DualNormed X.toNormedSpace).smul ((xStar n).opNorm / r n)
                  ((DualNormed X.toNormedSpace).sub (wStar n) (S.apply (wStar n))) := by
              have hSsm := S.apply_smul ((xStar n).opNorm / r n) (wStar n)
              have hsa := (DualNormed X.toNormedSpace).smul_add ((xStar n).opNorm / r n) (wStar n) ((DualNormed X.toNormedSpace).neg (S.apply (wStar n)))
              have hneg1 := (DualNormed X.toNormedSpace).neg_one_smul (S.apply (wStar n))
              have hneg2 := (DualNormed X.toNormedSpace).neg_one_smul ((DualNormed X.toNormedSpace).smul ((xStar n).opNorm / r n) (S.apply (wStar n)))
              have hmul1 := (DualNormed X.toNormedSpace).mul_smul ((xStar n).opNorm / r n) (-1) (S.apply (wStar n))
              have hmul2 := (DualNormed X.toNormedSpace).mul_smul (-1) ((xStar n).opNorm / r n) (S.apply (wStar n))
              calc (DualNormed X.toNormedSpace).sub (xStar n) (S.apply (xStar n))
                  = (DualNormed X.toNormedSpace).sub
                      ((DualNormed X.toNormedSpace).smul ((xStar n).opNorm / r n) (wStar n))
                      (S.apply ((DualNormed X.toNormedSpace).smul ((xStar n).opNorm / r n) (wStar n))) := by
                        rw [← hxStar_eq]
                _ = (DualNormed X.toNormedSpace).sub
                      ((DualNormed X.toNormedSpace).smul ((xStar n).opNorm / r n) (wStar n))
                      ((DualNormed X.toNormedSpace).smul ((xStar n).opNorm / r n) (S.apply (wStar n))) := by
                        rw [hSsm]
                _ = (DualNormed X.toNormedSpace).smul ((xStar n).opNorm / r n)
                      ((DualNormed X.toNormedSpace).sub (wStar n) (S.apply (wStar n))) := by
                        unfold NormedSpace.sub
                        rw [hsa, ← hneg1, ← hneg2, ← hmul1, ← hmul2, R.mul_comm (-1)]
            rw [hsub_eq, (DualNormed X.toNormedSpace).norm_smul,
                R.abs_eq_self (R.div_nonneg hxs_pos.1 hr_pos)]
            exact R.mul_le_mul_of_nonneg_left (hS n) (R.div_nonneg hxs_pos.1 hr_pos)
          have h1 := R.le_trans (R.le_abs _) (((DualNormed X.toNormedSpace).sub (xStar n) (S.apply (xStar n))).abs_apply_le (x n))
          have h2 := R.le_trans h1 (R.mul_le_mul_of_nonneg_right hnorm_sub (X.toNormedSpace.norm_nonneg (x n)))
          have htele : ((xStar n).opNorm / r n * δ) * X.toNormedSpace.norm (x n) =
              δ * (R.sqrt (Rtail n) - R.sqrt (Rtail (n + 1))) := by
            have hsq_diff : (R.sqrt (Rtail n) - R.sqrt (Rtail (n + 1))) * r n = c n := by
              dsimp only [r]
              rw [R.sub_mul, R.left_distrib, R.left_distrib, R.sqrt_mul_sqrt (hRtail_nn n),
                  R.sqrt_mul_sqrt (hRtail_nn (n + 1)), R.mul_comm (R.sqrt (Rtail (n + 1))) (R.sqrt (Rtail n))]
              rw [R.sub_eq_add_neg, R.neg_add, R.add_assoc (Rtail n),
                  ← R.add_assoc (R.sqrt (Rtail n) * R.sqrt (Rtail (n + 1))),
                  R.add_neg, R.zero_add, ← R.sub_eq_add_neg, hRtail_diff n]
            have hdiv_tele : c n / r n = R.sqrt (Rtail n) - R.sqrt (Rtail (n + 1)) := by
              rw [← hsq_diff, R.mul_div_cancel hr_ne]
            rw [← hdiv_tele]
            dsimp only [c]
            change ((xStar n).opNorm * R.inv (r n) * δ) * X.toNormedSpace.norm (x n) =
              δ * (((xStar n).opNorm * X.toNormedSpace.norm (x n)) * R.inv (r n))
            rw [R.mul_assoc ((xStar n).opNorm * R.inv (r n)) δ, R.mul_comm δ (X.toNormedSpace.norm (x n)),
                ← R.mul_assoc ((xStar n).opNorm * R.inv (r n)), R.mul_comm _ δ]
            congr 1
            rw [R.mul_assoc (xStar n).opNorm, R.mul_comm (R.inv (r n)), ← R.mul_assoc]
          rw [htele] at h2; exact h2
      have hsum_le := finSum_le (n := N) (fun n _ => hterm n)
      rw [finSum_mul_left] at hsum_le
      have htele_sum : finSum N (fun n => R.sqrt (Rtail n) - R.sqrt (Rtail (n + 1))) =
          R.sqrt R0 - R.sqrt (Rtail N) := by
        clear hsum_le
        induction N with
        | zero =>
          simp only [finSum]
          have hRtail0 : Rtail 0 = R0 := by
            dsimp only [Rtail, finSum]; rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
          rw [hRtail0, R.sub_self]
        | succ k ih =>
          simp only [finSum, ih]
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
              ← R.add_assoc (-R.sqrt (Rtail k)), R.neg_add_cancel, R.zero_add]
      rw [htele_sum] at hsum_le
      have hle_R0 : R.sqrt R0 - R.sqrt (Rtail N) ≤ R.sqrt R0 := by
        have t := R.add_le_add_left (R.neg_le_neg (R.sqrt_nonneg (Rtail N))) (R.sqrt R0)
        rw [R.neg_zero, R.add_zero] at t; exact t
      have hbound2 : δ * (R.sqrt R0 - R.sqrt (Rtail N)) ≤ ε / 2 := by
        have h1 := R.mul_le_mul_of_nonneg_left hle_R0 hδ_pos.1
        have heq : δ * R.sqrt R0 = ε / 2 := by
          dsimp only [δ]
          change (ε * R.inv (2 * R.sqrt R0)) * R.sqrt R0 = ε * R.inv 2
          rw [R.inv_mul_inv (fun h0 => h2pos.2 h0.symm) (fun h0 => hsqrtR0_pos.2 h0.symm),
              ← R.mul_assoc ε (R.inv 2) (R.inv (R.sqrt R0)), R.mul_assoc (ε * R.inv 2),
              R.inv_mul (fun h0 => hsqrtR0_pos.2 h0.symm), R.mul_one]
        rw [heq] at h1; exact h1
      exact R.le_trans hsum_le hbound2
    have hΛ_le_half : Λ.toFun v₀ ≤ ε / 2 := by
      have hs : SummableR (fun n => ((DualNormed X.toNormedSpace).sub (xStar n) (S.apply (xStar n))).toFun (x n)) :=
        ⟨Λ.toFun v₀, hdiff_sum⟩
      rw [← hdiff_sum.tsum_eq]
      exact tsumR_le_of_finSum_le hs hfin_bound
    have hε_le_half : ε ≤ ε / 2 := R.le_trans hΛ_v0 hΛ_le_half
    have hlt_half : ε / 2 < ε := by
      have h2half : ε / 2 + ε / 2 = ε := by
        change ε * R.inv 2 + ε * R.inv 2 = ε; rw [← R.left_distrib]
        have h2eq : (2 : R) = 1 + 1 := R.ofNat_add 1 1
        have h3 : R.inv 2 + R.inv 2 = 1 := by
          have s := R.mul_inv (fun h0 => h2pos.2 h0.symm); rw [h2eq, R.right_distrib, R.one_mul] at s; exact s
        rw [h3, R.mul_one]
      have t := R.add_lt_add_left (R.div_pos hε h2pos) (ε / 2); rw [R.add_zero, h2half] at t; exact t
    exact (R.lt_iff_le_not_le.mp hlt_half).2 hε_le_half

end KimZhengProblem5

#print axioms KimZhengProblem5.problem5_kim_zheng_2020
