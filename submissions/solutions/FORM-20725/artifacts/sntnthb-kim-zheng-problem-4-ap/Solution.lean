/-
  Complete Formal Resolution of Problem 4 of Kim & Zheng (2020),
  "History, Developments and Open Problems on Approximation Properties",
  Mathematics 2020, 8(7), 1117 (DOI: 10.3390/math8071117).

  Problem 4: Let 1 < p < ∞ and X be a Banach space.
  If X* has the (∑ ℓ₁)_p-AP, does X have the p-AP?
  Answer: YES.

  Self-contained pure Lean 4 (Init-only, zero external imports).
-/

namespace KimZhengProblem4

/-! ============================================================================
    SECTION 1A: RATIONAL NUMBERS Q
    ============================================================================ -/

/-- Raw rational pair (num, den) representing num / (den + 1). -/
structure QRaw where
  num : Int
  den : Nat

def QRaw.equiv (a b : QRaw) : Prop :=
  a.num * ((b.den + 1 : Nat) : Int) = b.num * ((a.den + 1 : Nat) : Int)

theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl
theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm

theorem QRaw.equiv_trans {a b c : QRaw} (hab : QRaw.equiv a b) (hbc : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at *
  have hden : ((b.den + 1 : Nat) : Int) ≠ 0 := by omega
  have h1 : a.num * ((c.den + 1 : Nat) : Int) * ((b.den + 1 : Nat) : Int) =
            c.num * ((a.den + 1 : Nat) : Int) * ((b.den + 1 : Nat) : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hden h1

instance QRaw.setoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

/-- Rational numbers as quotient of QRaw. -/
def Q : Type := Quotient QRaw.setoid

def Q.mk (num : Int) (den : Nat) : Q := Quotient.mk QRaw.setoid ⟨num, den⟩
def Q.ofInt (n : Int) : Q := Q.mk n 0
def Q.ofNat (n : Nat) : Q := Q.mk (n : Int) 0
def Q.invNatSucc (n : Nat) : Q := Q.mk 1 n

def QRaw.add (a b : QRaw) : QRaw :=
  ⟨a.num * ((b.den + 1 : Nat) : Int) + b.num * ((a.den + 1 : Nat) : Int),
   (a.den + 1) * (b.den + 1) - 1⟩

def QRaw.neg (a : QRaw) : QRaw := ⟨-a.num, a.den⟩

def QRaw.mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, (a.den + 1) * (b.den + 1) - 1⟩

def QRaw.inv (a : QRaw) : QRaw :=
  if a.num > 0 then ⟨((a.den + 1 : Nat) : Int), a.num.toNat - 1⟩
  else if a.num < 0 then ⟨-((a.den + 1 : Nat) : Int), (-a.num).toNat - 1⟩
  else ⟨0, 0⟩

def QRaw.le (a b : QRaw) : Prop :=
  a.num * ((b.den + 1 : Nat) : Int) ≤ b.num * ((a.den + 1 : Nat) : Int)

theorem nat_mul_succ_sub_one (a b : Nat) : ((a + 1) * (b + 1) - 1) + 1 = (a + 1) * (b + 1) := by
  have h : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  omega

theorem int_cast_mul_succ_sub_one (a b : Nat) :
    ((((a + 1) * (b + 1) - 1) + 1 : Nat) : Int) = ((a + 1 : Nat) : Int) * ((b + 1 : Nat) : Int) := by
  rw [nat_mul_succ_sub_one]
  exact Int.natCast_mul (a + 1) (b + 1)

theorem QRaw.add_respects {a a' b b' : QRaw}
    (ha : QRaw.equiv a a') (hb : QRaw.equiv b b') :
    QRaw.equiv (QRaw.add a b) (QRaw.add a' b') := by
  unfold QRaw.equiv QRaw.add at *
  rw [int_cast_mul_succ_sub_one, int_cast_mul_succ_sub_one]
  grind

theorem QRaw.neg_respects {a a' : QRaw} (ha : QRaw.equiv a a') :
    QRaw.equiv (QRaw.neg a) (QRaw.neg a') := by
  unfold QRaw.equiv QRaw.neg at *
  grind

theorem QRaw.mul_respects {a a' b b' : QRaw}
    (ha : QRaw.equiv a a') (hb : QRaw.equiv b b') :
    QRaw.equiv (QRaw.mul a b) (QRaw.mul a' b') := by
  unfold QRaw.equiv QRaw.mul at *
  rw [int_cast_mul_succ_sub_one, int_cast_mul_succ_sub_one]
  grind

theorem QRaw.inv_respects {a a' : QRaw} (ha : QRaw.equiv a a') :
    QRaw.equiv (QRaw.inv a) (QRaw.inv a') := by
  unfold QRaw.equiv QRaw.inv at *
  have hda : (0 : Int) < ((a.den + 1 : Nat) : Int) := by omega
  have hda' : (0 : Int) < ((a'.den + 1 : Nat) : Int) := by omega
  by_cases hp : a.num > 0
  · have hp' : a'.num > 0 := Classical.byContradiction fun hle => by
      have h1 : a.num * ((a'.den + 1 : Nat) : Int) > 0 := Int.mul_pos hp hda'
      rw [ha] at h1
      have hle' : a'.num ≤ 0 := by omega
      have h2 : a'.num * ((a.den + 1 : Nat) : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hle' (Int.le_of_lt hda)
      omega
    simp only [hp, hp', ↓reduceIte]
    have h1 : ((a.num.toNat - 1 + 1 : Nat) : Int) = a.num := by omega
    have h2 : ((a'.num.toNat - 1 + 1 : Nat) : Int) = a'.num := by omega
    rw [h1, h2]; grind
  · by_cases hn : a.num < 0
    · have hp' : ¬(a'.num > 0) := fun h => by
        have h1 : a'.num * ((a.den + 1 : Nat) : Int) > 0 := Int.mul_pos h hda
        have h2 : a.num * ((a'.den + 1 : Nat) : Int) < 0 := Int.mul_neg_of_neg_of_pos hn hda'
        omega
      have hn' : a'.num < 0 := Classical.byContradiction fun hge => by
        have h2 : a.num * ((a'.den + 1 : Nat) : Int) < 0 := Int.mul_neg_of_neg_of_pos hn hda'
        rw [ha] at h2
        have hge' : 0 ≤ a'.num := by omega
        have h1 : 0 ≤ a'.num * ((a.den + 1 : Nat) : Int) :=
          Int.mul_nonneg hge' (Int.le_of_lt hda)
        omega
      simp only [hp, hp', hn, hn', ↓reduceIte]
      have h1 : (((-a.num).toNat - 1 + 1 : Nat) : Int) = -a.num := by omega
      have h2 : (((-a'.num).toNat - 1 + 1 : Nat) : Int) = -a'.num := by omega
      rw [h1, h2]; grind
    · have hz : a.num = 0 := by omega
      have hz' : a'.num = 0 := by
        rw [hz, Int.zero_mul] at ha
        have h0 : a'.num * ((a.den + 1 : Nat) : Int) = 0 * ((a.den + 1 : Nat) : Int) := by
          rw [Int.zero_mul]; exact ha.symm
        exact Int.eq_of_mul_eq_mul_right (by omega) h0
      simp [hz, hz']

theorem QRaw.le_respects {a a' b b' : QRaw}
    (ha : QRaw.equiv a a') (hb : QRaw.equiv b b') :
    QRaw.le a b = QRaw.le a' b' := by
  apply propext
  unfold QRaw.equiv QRaw.le at *
  have hda : (0 : Int) < ((a.den + 1 : Nat) : Int) := by omega
  have hda' : (0 : Int) < ((a'.den + 1 : Nat) : Int) := by omega
  have hdb : (0 : Int) < ((b.den + 1 : Nat) : Int) := by omega
  have hdb' : (0 : Int) < ((b'.den + 1 : Nat) : Int) := by omega
  have hpos1 : (0 : Int) < ((a'.den + 1 : Nat) : Int) * ((b'.den + 1 : Nat) : Int) :=
    Int.mul_pos hda' hdb'
  have hpos2 : (0 : Int) < ((a.den + 1 : Nat) : Int) * ((b.den + 1 : Nat) : Int) :=
    Int.mul_pos hda hdb
  have hL : a.num * ((b.den + 1 : Nat) : Int) * (((a'.den + 1 : Nat) : Int) * ((b'.den + 1 : Nat) : Int)) =
            a'.num * ((b'.den + 1 : Nat) : Int) * (((a.den + 1 : Nat) : Int) * ((b.den + 1 : Nat) : Int)) := by grind
  have hR : b.num * ((a.den + 1 : Nat) : Int) * (((a'.den + 1 : Nat) : Int) * ((b'.den + 1 : Nat) : Int)) =
            b'.num * ((a'.den + 1 : Nat) : Int) * (((a.den + 1 : Nat) : Int) * ((b.den + 1 : Nat) : Int)) := by grind
  constructor
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
    rw [hL, hR] at h1
    exact Int.le_of_mul_le_mul_right h1 hpos2
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
    rw [← hL, ← hR] at h1
    exact Int.le_of_mul_le_mul_right h1 hpos1

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QRaw.setoid (QRaw.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.add_respects ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QRaw.setoid (QRaw.neg a))
    (fun _ _ ha => Quotient.sound (QRaw.neg_respects ha))

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QRaw.setoid (QRaw.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.mul_respects ha hb))

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QRaw.setoid (QRaw.inv a))
    (fun _ _ ha => Quotient.sound (QRaw.inv_respects ha))

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ QRaw.le (fun _ _ _ _ ha hb => QRaw.le_respects ha hb)

def Q.lt (a b : Q) : Prop := Q.le a b ∧ a ≠ b

instance : Zero Q := ⟨Q.ofInt 0⟩
instance : One Q := ⟨Q.ofInt 1⟩
instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨fun a b => Q.add a (Q.neg b)⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Div Q := ⟨fun a b => Q.mul a (Q.inv b)⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩
instance : OfNat Q n := ⟨Q.ofNat n⟩

theorem Q.add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
  change QRaw.equiv (QRaw.add a b) (QRaw.add b a)
  unfold QRaw.equiv QRaw.add; simp only [int_cast_mul_succ_sub_one]; grind

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
  change QRaw.equiv (QRaw.add (QRaw.add a b) c) (QRaw.add a (QRaw.add b c))
  unfold QRaw.equiv QRaw.add; simp only [int_cast_mul_succ_sub_one]; grind

theorem Q.zero_add (a : Q) : (0 : Q) + a = a := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change QRaw.equiv (QRaw.add ⟨0, 0⟩ a) a
  unfold QRaw.equiv QRaw.add; simp only [int_cast_mul_succ_sub_one]; grind

theorem Q.add_zero (a : Q) : a + (0 : Q) = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_cancel (a : Q) : a + (-a) = (0 : Q) := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change QRaw.equiv (QRaw.add a (QRaw.neg a)) ⟨0, 0⟩
  unfold QRaw.equiv QRaw.add QRaw.neg; simp only [int_cast_mul_succ_sub_one]; grind

theorem Q.neg_add_cancel (a : Q) : (-a) + a = (0 : Q) := by rw [Q.add_comm, Q.add_neg_cancel]

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
  change QRaw.equiv (QRaw.mul a b) (QRaw.mul b a)
  unfold QRaw.equiv QRaw.mul; simp only [int_cast_mul_succ_sub_one]; grind

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
  change QRaw.equiv (QRaw.mul (QRaw.mul a b) c) (QRaw.mul a (QRaw.mul b c))
  unfold QRaw.equiv QRaw.mul; simp only [int_cast_mul_succ_sub_one]; grind

theorem Q.one_mul (a : Q) : (1 : Q) * a = a := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change QRaw.equiv (QRaw.mul ⟨1, 0⟩ a) a
  unfold QRaw.equiv QRaw.mul; simp only [int_cast_mul_succ_sub_one]; grind

theorem Q.mul_one (a : Q) : a * (1 : Q) = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
  change QRaw.equiv (QRaw.mul a (QRaw.add b c)) (QRaw.add (QRaw.mul a b) (QRaw.mul a c))
  unfold QRaw.equiv QRaw.add QRaw.mul; simp only [int_cast_mul_succ_sub_one]; grind

theorem Q.right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm, Q.mul_comm c]

theorem Q.mul_zero (a : Q) : a * (0 : Q) = (0 : Q) := by
  refine Quotient.inductionOn a fun a => Quotient.sound ?_
  change QRaw.equiv (QRaw.mul a ⟨0, 0⟩) ⟨0, 0⟩
  unfold QRaw.equiv QRaw.mul; simp only [int_cast_mul_succ_sub_one]; grind

theorem Q.zero_mul (a : Q) : (0 : Q) * a = (0 : Q) := by rw [Q.mul_comm, Q.mul_zero]

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * Q.inv a = (1 : Q) := by
  refine Quotient.inductionOn a (fun a ha => ?_) ha
  have hne : a.num ≠ 0 := fun hz => ha (Quotient.sound (by
    change QRaw.equiv a ⟨0, 0⟩; unfold QRaw.equiv; simp [hz]))
  apply Quotient.sound
  change QRaw.equiv (QRaw.mul a (QRaw.inv a)) ⟨1, 0⟩
  unfold QRaw.equiv QRaw.mul QRaw.inv
  by_cases hp : a.num > 0
  · simp only [hp, ↓reduceIte, int_cast_mul_succ_sub_one]
    have h1 : ((a.num.toNat - 1 + 1 : Nat) : Int) = a.num := by omega
    rw [h1]; grind
  · have hn : a.num < 0 := by omega
    simp only [hp, hn, ↓reduceIte, int_cast_mul_succ_sub_one]
    have h1 : (((-a.num).toNat - 1 + 1 : Nat) : Int) = -a.num := by omega
    rw [h1]; grind

theorem Q.le_refl (a : Q) : a ≤ a := by
  refine Quotient.inductionOn a fun a => Int.le_refl _

theorem Q.le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun a b c hab hbc => ?_) hab hbc
  change QRaw.le a b at hab; change QRaw.le b c at hbc; change QRaw.le a c
  unfold QRaw.le at *
  have hdb : (0 : Int) < ((b.den + 1 : Nat) : Int) := by omega
  have hda : (0 : Int) < ((a.den + 1 : Nat) : Int) := by omega
  have hdc : (0 : Int) < ((c.den + 1 : Nat) : Int) := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt hdc)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt hda)
  have h3 : a.num * ((c.den + 1 : Nat) : Int) * ((b.den + 1 : Nat) : Int) ≤
            c.num * ((a.den + 1 : Nat) : Int) * ((b.den + 1 : Nat) : Int) := by grind
  exact Int.le_of_mul_le_mul_right h3 hdb

theorem Q.le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun a b hab hba => Quotient.sound ?_) hab hba
  change QRaw.le a b at hab; change QRaw.le b a at hba; change QRaw.equiv a b
  unfold QRaw.equiv QRaw.le at *; omega

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun a b => ?_
  change QRaw.le a b ∨ QRaw.le b a; unfold QRaw.le; omega

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun a b c h => ?_) h
  change QRaw.le a b at h; change QRaw.le (QRaw.add a c) (QRaw.add b c)
  unfold QRaw.le QRaw.add at *
  simp only [int_cast_mul_succ_sub_one]
  have hdc : (0 : Int) < ((c.den + 1 : Nat) : Int) := by omega
  have hcc : (0 : Int) < ((c.den + 1 : Nat) : Int) * ((c.den + 1 : Nat) : Int) :=
    Int.mul_pos hdc hdc
  have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hcc)
  grind

theorem Q.mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
  change QRaw.le ⟨0, 0⟩ a at ha; change QRaw.le ⟨0, 0⟩ b at hb
  change QRaw.le ⟨0, 0⟩ (QRaw.mul a b)
  unfold QRaw.le QRaw.mul at *
  simp only [int_cast_mul_succ_sub_one] at *
  have ha' : 0 ≤ a.num := by omega
  have hb' : 0 ≤ b.num := by omega
  have h1 : 0 ≤ a.num * b.num := Int.mul_nonneg ha' hb'
  omega

theorem Q.zero_lt_one : (0 : Q) < (1 : Q) := by
  constructor
  · change QRaw.le ⟨0, 0⟩ ⟨1, 0⟩; simp [QRaw.le]
  · intro h
    have h' : QRaw.equiv ⟨0, 0⟩ ⟨1, 0⟩ := Quotient.exact h
    simp [QRaw.equiv] at h'

theorem Q.invNatSucc_pos (n : Nat) : (0 : Q) < Q.invNatSucc n := by
  constructor
  · change QRaw.le ⟨0, 0⟩ ⟨1, n⟩; simp [QRaw.le]
  · intro h
    have h' : QRaw.equiv ⟨0, 0⟩ ⟨1, n⟩ := Quotient.exact h
    simp [QRaw.equiv] at h'

theorem Q.le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1

theorem Q.lt_iff_not_le {a b : Q} : a < b ↔ ¬(b ≤ a) := by
  constructor
  · intro ⟨hab, hne⟩ hba; exact hne (Q.le_antisymm hab hba)
  · intro h
    cases Q.le_total a b with
    | inl hab => exact ⟨hab, fun heq => h (heq ▸ Q.le_refl a)⟩
    | inr hba => exact absurd hba h

theorem Q.lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c := by
  have h1 := Q.le_of_lt hbc
  rw [Q.lt_iff_not_le] at hab hbc ⊢
  intro hca
  exact hab (Q.le_trans h1 hca)

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Q.add_le_add_right h (-a + -b)
  have hL : a + (-a + -b) = -b := by
    rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  have hR : b + (-a + -b) = -a := by
    rw [Q.add_comm (-a) (-b), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  rw [hL, hR] at h1; exact h1

theorem Q.sub_nonneg {a b : Q} : (0 : Q) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := Q.add_le_add_right h b
    have hL : (0 : Q) + b = b := Q.zero_add b
    have hR : (a - b) + b = a := by
      change (a + (-b)) + b = a
      rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := Q.add_le_add_right h (-b)
    rw [Q.add_neg_cancel] at h1; exact h1

theorem Q.archimedean (q : Q) : ∃ n : Nat, q ≤ Q.ofNat n := by
  refine Quotient.inductionOn q fun a => ?_
  refine ⟨a.num.toNat, ?_⟩
  change QRaw.le a ⟨(a.num.toNat : Int), 0⟩
  simp only [QRaw.le]
  have h1 : a.num ≤ (a.num.toNat : Int) := by omega
  have h2 : (1 : Int) ≤ ((a.den + 1 : Nat) : Int) := by omega
  have h3 : (0 : Int) ≤ (a.num.toNat : Int) := by omega
  have h4 : (a.num.toNat : Int) * 1 ≤ (a.num.toNat : Int) * ((a.den + 1 : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_left h2 h3
  omega

-- Additional Q helpers (abs, ordering, arithmetic)
theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl
theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_cancel a
theorem Q.neg_neg (a : Q) : -(-a) = a := by
  have h : -(-a) = -(-a) + ((-a) + a) := by rw [Q.neg_add_cancel, Q.add_zero]
  rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at h
  exact h
theorem Q.neg_zero : -(0 : Q) = (0 : Q) := by
  have h := Q.add_neg_cancel (0 : Q); rw [Q.zero_add] at h; exact h
theorem Q.neg_add (a b : Q) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [Q.add_assoc, ← Q.add_assoc b, Q.add_comm b (-a), Q.add_assoc (-a), ← Q.add_assoc]
      _ = 0 + 0 := by rw [Q.add_neg_cancel, Q.add_neg_cancel]
      _ = 0 := Q.zero_add 0
  have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 := congrArg (-(a + b) + ·) h
  rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.add_zero] at h2
  exact h2.symm
theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← Q.right_distrib, Q.add_neg_cancel, Q.zero_mul]
  have h2 := congrArg (-(a * b) + ·) h
  rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.add_zero] at h2
  exact h2
theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]
theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h3 := Q.add_le_add_right h1 c
  have h4 := Q.add_le_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at h4
  exact Q.le_trans h3 h4
theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  refine ⟨Q.add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have h1 := congrArg (· + -c) heq
  rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h1
  exact h1
theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h3 := Q.add_lt_add_right h1 c
  have h4 := Q.add_lt_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at h4
  exact Q.lt_trans h3 h4
theorem Q.add_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a + b := by
  have h := Q.add_lt_add ha hb; rw [Q.zero_add] at h; exact h
theorem Q.mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b := by
  refine ⟨Q.mul_nonneg ha.1 hb.1, fun h => ?_⟩
  have h1 : a * b * Q.inv b = 0 * Q.inv b := congrArg (· * Q.inv b) h.symm
  rw [Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hb.2), Q.mul_one, Q.zero_mul] at h1
  exact ha.2 h1.symm
theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : c * a ≤ c * b := by
  rw [← Q.sub_nonneg] at h ⊢
  have heq : c * b - c * a = c * (b - a) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg]
  rw [heq]; exact Q.mul_nonneg hc h
theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_le_mul_of_nonneg_left h hc
theorem Q.mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : (0 : Q) < c) : c * a < c * b := by
  refine ⟨Q.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 ?_⟩
  have h1 := congrArg (Q.inv c * ·) heq
  rw [← Q.mul_assoc, ← Q.mul_assoc, Q.mul_comm (Q.inv c) c,
      Q.mul_inv_cancel (Ne.symm hc.2), Q.one_mul, Q.one_mul] at h1
  exact h1
theorem Q.inv_pos {a : Q} (ha : (0 : Q) < a) : (0 : Q) < Q.inv a := by
  rw [Q.lt_iff_not_le]
  intro hle
  have h1 : (0 : Q) ≤ -Q.inv a := by
    have := Q.neg_le_neg hle; rw [Q.neg_zero] at this; exact this
  have h2 := Q.mul_nonneg ha.1 h1
  rw [Q.mul_neg, Q.mul_inv_cancel (Ne.symm ha.2)] at h2
  have h3 := Q.neg_le_neg h2
  rw [Q.neg_neg, Q.neg_zero] at h3
  exact Q.lt_iff_not_le.mp Q.zero_lt_one h3
theorem Q.two_pos : (0 : Q) < (2 : Q) := by
  have h : (2 : Q) = (1 : Q) + (1 : Q) := by
    apply Quotient.sound; change QRaw.equiv ⟨2, 0⟩ (QRaw.add ⟨1, 0⟩ ⟨1, 0⟩)
    simp [QRaw.equiv, QRaw.add]
  rw [h]; exact Q.add_pos Q.zero_lt_one Q.zero_lt_one
theorem Q.half_pos {ε : Q} (hε : (0 : Q) < ε) : (0 : Q) < ε / (2 : Q) :=
  Q.mul_pos hε (Q.inv_pos Q.two_pos)
theorem Q.half_add_half (a : Q) : a / (2 : Q) + a / (2 : Q) = a := by
  change a * Q.inv (2 : Q) + a * Q.inv (2 : Q) = a
  rw [← Q.left_distrib]
  have h2 : Q.inv (2 : Q) + Q.inv (2 : Q) = (2 : Q) * Q.inv (2 : Q) := by
    have : (2 : Q) = (1 : Q) + (1 : Q) := by
      apply Quotient.sound; change QRaw.equiv ⟨2, 0⟩ (QRaw.add ⟨1, 0⟩ ⟨1, 0⟩)
      simp [QRaw.equiv, QRaw.add]
    rw [this, Q.right_distrib, Q.one_mul]
  rw [h2, Q.mul_inv_cancel (Ne.symm Q.two_pos.2), Q.mul_one]

def QRaw.abs (a : QRaw) : QRaw := ⟨(a.num.natAbs : Int), a.den⟩

theorem QRaw.abs_respects {a a' : QRaw} (ha : QRaw.equiv a a') :
    QRaw.equiv (QRaw.abs a) (QRaw.abs a') := by
  unfold QRaw.equiv QRaw.abs at *
  have h1 : (a.num * ((a'.den + 1 : Nat) : Int)).natAbs =
            (a'.num * ((a.den + 1 : Nat) : Int)).natAbs := congrArg Int.natAbs ha
  rw [Int.natAbs_mul, Int.natAbs_mul] at h1
  have h2 : (((a'.den + 1 : Nat) : Int)).natAbs = a'.den + 1 := by omega
  have h3 : (((a.den + 1 : Nat) : Int)).natAbs = a.den + 1 := by omega
  rw [h2, h3] at h1
  have h4 := congrArg (fun n : Nat => (n : Int)) h1
  simp only [Int.natCast_mul] at h4
  exact h4

def Q.abs : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QRaw.setoid (QRaw.abs a))
    (fun _ _ ha => Quotient.sound (QRaw.abs_respects ha))

theorem Q.abs_nonneg (a : Q) : (0 : Q) ≤ Q.abs a := by
  refine Quotient.inductionOn a fun a => ?_
  change QRaw.le ⟨0, 0⟩ (QRaw.abs a); simp [QRaw.le, QRaw.abs]

theorem Q.abs_of_nonneg {a : Q} (h : (0 : Q) ≤ a) : Q.abs a = a := by
  refine Quotient.inductionOn a (fun a h => Quotient.sound ?_) h
  change QRaw.le ⟨0, 0⟩ a at h; change QRaw.equiv (QRaw.abs a) a
  unfold QRaw.le QRaw.equiv QRaw.abs at *; simp at h ⊢
  have ha : 0 ≤ a.num := by omega
  have : (a.num.natAbs : Int) = a.num := by omega
  rw [this]

theorem Q.abs_of_nonpos {a : Q} (h : a ≤ (0 : Q)) : Q.abs a = -a := by
  refine Quotient.inductionOn a (fun a h => Quotient.sound ?_) h
  change QRaw.le a ⟨0, 0⟩ at h; change QRaw.equiv (QRaw.abs a) (QRaw.neg a)
  unfold QRaw.le QRaw.equiv QRaw.abs QRaw.neg at *; simp at h ⊢
  have ha : a.num ≤ 0 := by omega
  have : (a.num.natAbs : Int) = -a.num := by omega
  rw [this]

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  cases Q.le_total (0 : Q) a with
  | inl h =>
    have h' : -a ≤ (0 : Q) := by have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this
    rw [Q.abs_of_nonneg h, Q.abs_of_nonpos h', Q.neg_neg]
  | inr h =>
    have h' : (0 : Q) ≤ -a := by have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this
    rw [Q.abs_of_nonpos h, Q.abs_of_nonneg h']

theorem Q.abs_le {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  cases Q.le_total (0 : Q) a with
  | inl h =>
    rw [Q.abs_of_nonneg h]
    constructor
    · intro hab
      refine ⟨?_, hab⟩
      have hb : (0 : Q) ≤ b := Q.le_trans h hab
      have hnb : -b ≤ (0 : Q) := by have := Q.neg_le_neg hb; rw [Q.neg_zero] at this; exact this
      exact Q.le_trans hnb h
    · exact fun ⟨_, hab⟩ => hab
  | inr h =>
    rw [Q.abs_of_nonpos h]
    constructor
    · intro hnab
      refine ⟨?_, ?_⟩
      · have := Q.neg_le_neg hnab; rw [Q.neg_neg] at this; exact this
      · have hb : (0 : Q) ≤ b := Q.le_trans (by
          have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this) hnab
        exact Q.le_trans h hb
    · intro ⟨hnba, _⟩
      have := Q.neg_le_neg hnba; rw [Q.neg_neg] at this; exact this

theorem Q.abs_lt {a b : Q} : Q.abs a < b ↔ -b < a ∧ a < b := by
  cases Q.le_total (0 : Q) a with
  | inl h =>
    rw [Q.abs_of_nonneg h]
    constructor
    · intro hab
      refine ⟨?_, hab⟩
      have hb : (0 : Q) < b := by
        rw [Q.lt_iff_not_le] at hab ⊢
        intro hb0; exact hab (Q.le_trans hb0 h)
      have hnb : -b < (0 : Q) := by
        rw [Q.lt_iff_not_le] at hb ⊢
        intro h0nb; exact hb (by have := Q.neg_le_neg h0nb; rw [Q.neg_neg, Q.neg_zero] at this; exact this)
      rw [Q.lt_iff_not_le] at hnb ⊢
      intro hanb; exact hnb (Q.le_trans h hanb)
    · exact fun ⟨_, hab⟩ => hab
  | inr h =>
    rw [Q.abs_of_nonpos h]
    constructor
    · intro hnab
      refine ⟨?_, ?_⟩
      · rw [Q.lt_iff_not_le] at hnab ⊢
        intro hanb; exact hnab (by have := Q.neg_le_neg hanb; rw [Q.neg_neg] at this; exact this)
      · have hna0 : (0 : Q) ≤ -a := by have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this
        rw [Q.lt_iff_not_le] at hnab ⊢
        intro hba; exact hnab (Q.le_trans hba (Q.le_trans h hna0))
    · intro ⟨hnba, _⟩
      rw [Q.lt_iff_not_le] at hnba ⊢
      intro hbna; exact hnba (by have := Q.neg_le_neg hbna; rw [Q.neg_neg] at this; exact this)

theorem Q.abs_add_le (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q.abs_le]
  have ha := Q.abs_le.mp (Q.le_refl (Q.abs a))
  have hb := Q.abs_le.mp (Q.le_refl (Q.abs b))
  refine ⟨?_, Q.add_le_add ha.2 hb.2⟩
  rw [Q.neg_add]; exact Q.add_le_add ha.1 hb.1

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
  change QRaw.equiv (QRaw.abs (QRaw.mul a b)) (QRaw.mul (QRaw.abs a) (QRaw.abs b))
  unfold QRaw.equiv QRaw.abs QRaw.mul
  simp only [int_cast_mul_succ_sub_one, Int.natAbs_mul, Int.natCast_mul]

theorem Q.abs_zero : Q.abs (0 : Q) = (0 : Q) := Q.abs_of_nonneg (Q.le_refl 0)
theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  have h : a - b = -(b - a) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
  rw [h, Q.abs_neg]

/-! ============================================================================
    SECTION 1B: REAL NUMBERS R (CAUCHY COMPLETION OF Q)
    ============================================================================ -/

def IsCauchyQ (f : Nat → Q) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → Q.abs (f m - f n) < ε

structure RRaw where
  seq : Nat → Q
  cauchy : IsCauchyQ seq

def RRaw.equiv (a b : RRaw) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ n, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem RRaw.equiv_refl (a : RRaw) : RRaw.equiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem RRaw.equiv_symm {a b : RRaw} (h : RRaw.equiv a b) : RRaw.equiv b a := fun ε hε =>
  let ⟨N, hN⟩ := h ε hε
  ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem RRaw.equiv_trans {a b c : RRaw} (hab : RRaw.equiv a b) (hbc : RRaw.equiv b c) :
    RRaw.equiv a c := fun ε hε => by
  let ⟨N1, hN1⟩ := hab (ε / 2) (Q.half_pos hε)
  let ⟨N2, hN2⟩ := hbc (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsplit : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.add_assoc, ← Q.add_assoc (-b.seq n), Q.neg_add_cancel, Q.zero_add]
  rw [hsplit]
  have htri := Q.abs_add_le (a.seq n - b.seq n) (b.seq n - c.seq n)
  have hsum := Q.add_lt_add h1 h2
  rw [Q.half_add_half] at hsum
  exact Q.lt_iff_not_le.mpr (fun hge => Q.lt_iff_not_le.mp hsum (Q.le_trans hge htri))

instance RRaw.setoid : Setoid RRaw where
  r := RRaw.equiv
  iseqv := ⟨RRaw.equiv_refl, RRaw.equiv_symm, RRaw.equiv_trans⟩

/-- Real numbers as quotient of Cauchy sequences of rationals. -/
def Real : Type := Quotient RRaw.setoid

theorem RRaw.bounded (a : RRaw) : ∃ B : Q, (0 : Q) < B ∧ ∀ n, Q.abs (a.seq n) ≤ B := by
  let ⟨N, hN⟩ := a.cauchy 1 Q.zero_lt_one
  suffices ∀ k : Nat, ∃ B : Q, (0 : Q) < B ∧ ∀ n < k, Q.abs (a.seq n) ≤ B by
    let ⟨B0, hB0pos, hB0⟩ := this N
    let B := B0 + Q.abs (a.seq N) + (1 : Q)
    have hBpos : (0 : Q) < B := by
      have h1 : (0 : Q) < B0 + Q.abs (a.seq N) := by
        rw [Q.lt_iff_not_le] at hB0pos ⊢
        intro hle
        have h2 := Q.add_le_add (Q.le_refl B0) (Q.abs_nonneg (a.seq N))
        rw [Q.add_zero] at h2
        exact hB0pos (Q.le_trans h2 hle)
      exact Q.add_pos h1 Q.zero_lt_one
    refine ⟨B, hBpos, fun n => ?_⟩
    by_cases hn : n < N
    · have h1 := hB0 n hn
      have h2 : B0 ≤ B := by
        have hnn : (0 : Q) ≤ Q.abs (a.seq N) + (1 : Q) :=
          Q.le_trans (Q.abs_nonneg _) (by
            have := Q.add_le_add_right Q.zero_lt_one.1 (Q.abs (a.seq N))
            rw [Q.zero_add, Q.add_comm] at this; exact this)
        have := Q.add_le_add_right hnn B0
        rw [Q.zero_add, Q.add_comm, ← Q.add_assoc] at this; exact this
      exact Q.le_trans h1 h2
    · have hge : N ≤ n := by omega
      have hd := hN n N hge (Nat.le_refl N)
      have hsplit : a.seq n = (a.seq n - a.seq N) + a.seq N := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      rw [hsplit]
      have htri := Q.abs_add_le (a.seq n - a.seq N) (a.seq N)
      have h1 : Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) ≤ (1 : Q) + Q.abs (a.seq N) :=
        Q.add_le_add_right hd.1 _
      have h2 : (1 : Q) + Q.abs (a.seq N) ≤ B := by
        have h3 := Q.add_le_add hB0pos.1 (Q.le_refl (Q.abs (a.seq N) + (1 : Q)))
        rw [Q.zero_add, ← Q.add_assoc] at h3
        rw [Q.add_comm (1 : Q)]; exact h3
      exact Q.le_trans htri (Q.le_trans h1 h2)
  intro k
  induction k with
  | zero => exact ⟨1, Q.zero_lt_one, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ k ih =>
    let ⟨B, hBpos, hB⟩ := ih
    refine ⟨B + Q.abs (a.seq k), ?_, fun n hn => ?_⟩
    · have hnn := Q.abs_nonneg (a.seq k)
      rw [Q.lt_iff_not_le] at hBpos ⊢
      intro hle
      have h1 := Q.add_le_add (Q.le_refl B) hnn
      rw [Q.add_zero] at h1
      exact hBpos (Q.le_trans h1 hle)
    · by_cases hlt : n < k
      · have h1 := hB n hlt
        have h2 := Q.add_le_add (Q.le_refl B) (Q.abs_nonneg (a.seq k))
        rw [Q.add_zero] at h2
        exact Q.le_trans h1 h2
      · have heq : n = k := by omega
        rw [heq]
        have h2 := Q.add_le_add hBpos.1 (Q.le_refl (Q.abs (a.seq k)))
        rw [Q.zero_add] at h2; exact h2

-- Additional Q helpers for Real construction
theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Q.lt_iff_not_le] at h2 ⊢; intro hca; exact h2 (Q.le_trans hca h1)
theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Q.lt_iff_not_le] at h1 ⊢; intro hca; exact h1 (Q.le_trans h2 hca)
theorem Q.div_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a / b :=
  Q.mul_pos ha (Q.inv_pos hb)
theorem Q.mul_div_cancel {a b : Q} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * Q.inv b) * b = a
  rw [Q.mul_assoc, Q.mul_comm (Q.inv b) b, Q.mul_inv_cancel hb, Q.mul_one]
theorem Q.div_mul_cancel {a b : Q} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Q.mul_comm]; exact Q.mul_div_cancel hb

def RRaw.ofQ (q : Q) : RRaw :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩⟩

def RRaw.add (a b : RRaw) : RRaw :=
  ⟨fun n => a.seq n + b.seq n, fun ε hε => by
    let ⟨N1, hN1⟩ := a.cauchy (ε / 2) (Q.half_pos hε)
    let ⟨N2, hN2⟩ := b.cauchy (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsp : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
               (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [hsp]
    have hsum := Q.add_lt_add h1 h2; rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum⟩

def RRaw.neg (a : RRaw) : RRaw :=
  ⟨fun n => -a.seq n, fun ε hε => by
    let ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have h : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [h, Q.abs_neg]; exact hN m n hm hn⟩

def RRaw.mul (a b : RRaw) : RRaw :=
  ⟨fun n => a.seq n * b.seq n, fun ε hε => by
    let ⟨Ba, hBaPos, hBa⟩ := a.bounded
    let ⟨Bb, hBbPos, hBb⟩ := b.bounded
    let ⟨N1, hN1⟩ := a.cauchy ((ε / 2) / Bb) (Q.div_pos (Q.half_pos hε) hBbPos)
    let ⟨N2, hN2⟩ := b.cauchy ((ε / 2) / Ba) (Q.div_pos (Q.half_pos hε) hBaPos)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsp : a.seq m * b.seq m - a.seq n * b.seq n =
               (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)), Q.neg_add_cancel, Q.zero_add]
    rw [hsp]
    have ht1 : Q.abs ((a.seq m - a.seq n) * b.seq m) < ε / 2 := by
      rw [Q.abs_mul]
      have ha1 := Q.mul_le_mul_of_nonneg_left (hBb m) (Q.abs_nonneg (a.seq m - a.seq n))
      have ha2 : Q.abs (a.seq m - a.seq n) * Bb < ((ε / 2) / Bb) * Bb := by
        rw [Q.mul_comm _ Bb, Q.mul_comm _ Bb]
        exact Q.mul_lt_mul_of_pos_left h1 hBbPos
      rw [Q.mul_div_cancel (Ne.symm hBbPos.2)] at ha2
      exact Q.lt_of_le_of_lt ha1 ha2
    have ht2 : Q.abs (a.seq n * (b.seq m - b.seq n)) < ε / 2 := by
      rw [Q.abs_mul]
      have hb1 := Q.mul_le_mul_of_nonneg_right (hBa n) (Q.abs_nonneg (b.seq m - b.seq n))
      have hb2 : Ba * Q.abs (b.seq m - b.seq n) < Ba * ((ε / 2) / Ba) :=
        Q.mul_lt_mul_of_pos_left h2 hBaPos
      rw [Q.div_mul_cancel (Ne.symm hBaPos.2)] at hb2
      exact Q.lt_of_le_of_lt hb1 hb2
    have hsum := Q.add_lt_add ht1 ht2; rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum⟩

theorem RRaw.add_respects {a a' b b' : RRaw} (ha : RRaw.equiv a a') (hb : RRaw.equiv b b') :
    RRaw.equiv (RRaw.add a b) (RRaw.add a' b') := fun ε hε => by
  let ⟨N1, hN1⟩ := ha (ε / 2) (Q.half_pos hε)
  let ⟨N2, hN2⟩ := hb (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : (a.seq n + b.seq n) - (a'.seq n + b'.seq n) =
             (a.seq n - a'.seq n) + (b.seq n - b'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc, ← Q.add_assoc (b.seq n), Q.add_comm (b.seq n) (-a'.seq n),
        Q.add_assoc (-a'.seq n), ← Q.add_assoc]
  rw [show (RRaw.add a b).seq n - (RRaw.add a' b').seq n =
           (a.seq n + b.seq n) - (a'.seq n + b'.seq n) from rfl, hsp]
  have hsum := Q.add_lt_add h1 h2; rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

theorem RRaw.neg_respects {a a' : RRaw} (ha : RRaw.equiv a a') :
    RRaw.equiv (RRaw.neg a) (RRaw.neg a') := fun ε hε => by
  let ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h : -a.seq n - -a'.seq n = -(a.seq n - a'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  change Q.abs (-a.seq n - -a'.seq n) < ε
  rw [h, Q.abs_neg]; exact hN n hn

theorem RRaw.mul_respects {a a' b b' : RRaw} (ha : RRaw.equiv a a') (hb : RRaw.equiv b b') :
    RRaw.equiv (RRaw.mul a b) (RRaw.mul a' b') := fun ε hε => by
  let ⟨Ba', hBa'Pos, hBa'⟩ := a'.bounded
  let ⟨Bb, hBbPos, hBb⟩ := b.bounded
  let ⟨N1, hN1⟩ := ha ((ε / 2) / Bb) (Q.div_pos (Q.half_pos hε) hBbPos)
  let ⟨N2, hN2⟩ := hb ((ε / 2) / Ba') (Q.div_pos (Q.half_pos hε) hBa'Pos)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : a.seq n * b.seq n - a'.seq n * b'.seq n =
             (a.seq n - a'.seq n) * b.seq n + a'.seq n * (b.seq n - b'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a'.seq n * b.seq n)), Q.neg_add_cancel, Q.zero_add]
  change Q.abs (a.seq n * b.seq n - a'.seq n * b'.seq n) < ε
  rw [hsp]
  have ht1 : Q.abs ((a.seq n - a'.seq n) * b.seq n) < ε / 2 := by
    rw [Q.abs_mul]
    have ha1 := Q.mul_le_mul_of_nonneg_left (hBb n) (Q.abs_nonneg (a.seq n - a'.seq n))
    have ha2 : Q.abs (a.seq n - a'.seq n) * Bb < ((ε / 2) / Bb) * Bb := by
      rw [Q.mul_comm _ Bb, Q.mul_comm _ Bb]; exact Q.mul_lt_mul_of_pos_left h1 hBbPos
    rw [Q.mul_div_cancel (Ne.symm hBbPos.2)] at ha2
    exact Q.lt_of_le_of_lt ha1 ha2
  have ht2 : Q.abs (a'.seq n * (b.seq n - b'.seq n)) < ε / 2 := by
    rw [Q.abs_mul]
    have hb1 := Q.mul_le_mul_of_nonneg_right (hBa' n) (Q.abs_nonneg (b.seq n - b'.seq n))
    have hb2 : Ba' * Q.abs (b.seq n - b'.seq n) < Ba' * ((ε / 2) / Ba') :=
      Q.mul_lt_mul_of_pos_left h2 hBa'Pos
    rw [Q.div_mul_cancel (Ne.symm hBa'Pos.2)] at hb2
    exact Q.lt_of_le_of_lt hb1 hb2
  have hsum := Q.add_lt_add ht1 ht2; rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

def RRaw.le (a b : RRaw) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ n, N ≤ n → a.seq n ≤ b.seq n + ε

theorem RRaw.le_respects {a a' b b' : RRaw} (ha : RRaw.equiv a a') (hb : RRaw.equiv b b') :
    RRaw.le a b = RRaw.le a' b' := by
  apply propext
  suffices ∀ {x x' y y' : RRaw}, RRaw.equiv x x' → RRaw.equiv y y' → RRaw.le x y → RRaw.le x' y' from
    ⟨this ha hb, this (RRaw.equiv_symm ha) (RRaw.equiv_symm hb)⟩
  intro x x' y y' hx hy hxy ε hε
  have hε2 := Q.half_pos hε
  have hε4 := Q.half_pos hε2
  let ⟨N1, hN1⟩ := hx (ε / 2 / 2) hε4
  let ⟨N2, hN2⟩ := hy (ε / 2 / 2) hε4
  let ⟨N3, hN3⟩ := hxy (ε / 2) hε2
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have hn1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hn2 := hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
  have hn3 := hN3 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
  have hx' : x'.seq n ≤ x.seq n + ε / 2 / 2 := by
    have h1 := (Q.abs_lt.mp hn1).1
    have h2 := Q.add_le_add_right h1.1 (x'.seq n + ε / 2 / 2)
    have hL : -(ε / 2 / 2) + (x'.seq n + ε / 2 / 2) = x'.seq n := by
      rw [Q.add_comm (x'.seq n), ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
    have hR : (x.seq n - x'.seq n) + (x'.seq n + ε / 2 / 2) = x.seq n + ε / 2 / 2 := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-x'.seq n), Q.neg_add_cancel, Q.zero_add]
    rw [hL, hR] at h2; exact h2
  have hy' : y.seq n ≤ y'.seq n + ε / 2 / 2 := by
    have h1 := (Q.abs_lt.mp hn2).2
    have h2 := Q.add_le_add_right h1.1 (y'.seq n)
    have hL : (y.seq n - y'.seq n) + y'.seq n = y.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    rw [hL, Q.add_comm (ε / 2 / 2)] at h2; exact h2
  have hcomb : x'.seq n ≤ (y'.seq n + ε / 2 / 2) + (ε / 2 + ε / 2 / 2) := by
    have h1 := Q.le_trans hx' (Q.add_le_add_right hn3 (ε / 2 / 2))
    have h2 := Q.add_le_add_right hy' (ε / 2 + ε / 2 / 2)
    rw [Q.add_assoc] at h1
    exact Q.le_trans h1 h2
  have heq : (y'.seq n + ε / 2 / 2) + (ε / 2 + ε / 2 / 2) = y'.seq n + ε := by
    rw [Q.add_assoc, ← Q.add_assoc (ε / 2 / 2), Q.add_comm (ε / 2 / 2) (ε / 2),
        Q.add_assoc (ε / 2), Q.half_add_half, Q.half_add_half]
  rw [heq] at hcomb; exact hcomb

def Real.ofQ (q : Q) : Real := Quotient.mk RRaw.setoid (RRaw.ofQ q)
def Real.ofNat (n : Nat) : Real := Real.ofQ (Q.ofNat n)
def Real.ofInt (n : Int) : Real := Real.ofQ (Q.ofInt n)

def Real.add : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk RRaw.setoid (RRaw.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RRaw.add_respects ha hb))

def Real.neg : Real → Real :=
  Quotient.lift (fun a => Quotient.mk RRaw.setoid (RRaw.neg a))
    (fun _ _ ha => Quotient.sound (RRaw.neg_respects ha))

def Real.mul : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk RRaw.setoid (RRaw.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RRaw.mul_respects ha hb))

def Real.le : Real → Real → Prop :=
  Quotient.lift₂ RRaw.le (fun _ _ _ _ ha hb => RRaw.le_respects ha hb)

def Real.lt (a b : Real) : Prop := Real.le a b ∧ a ≠ b

instance : Zero Real := ⟨Real.ofNat 0⟩
instance : One Real := ⟨Real.ofNat 1⟩
instance : Add Real := ⟨Real.add⟩
instance : Neg Real := ⟨Real.neg⟩
instance : Sub Real := ⟨fun a b => Real.add a (Real.neg b)⟩
instance : Mul Real := ⟨Real.mul⟩
instance : LE Real := ⟨Real.le⟩
instance : LT Real := ⟨Real.lt⟩
instance : OfNat Real n := ⟨Real.ofNat n⟩
instance : NatCast Real := ⟨Real.ofNat⟩
instance : IntCast Real := ⟨Real.ofInt⟩

def Real.npow : Real → Nat → Real
  | _, 0 => 1
  | x, n + 1 => Real.npow x n * x

instance : HPow Real Nat Real := ⟨Real.npow⟩
instance : SMul Nat Real := ⟨fun n x => (n : Real) * x⟩
instance : SMul Int Real := ⟨fun i x => (i : Real) * x⟩

theorem Real.add_comm (a b : Real) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs ((a.seq n + b.seq n) - (b.seq n + a.seq n)) < ε
  rw [Q.add_comm (a.seq n), Q.sub_self, Q.abs_zero]; exact hε

theorem Real.add_assoc (a b c : Real) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs (((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n))) < ε
  rw [Q.add_assoc, Q.sub_self, Q.abs_zero]; exact hε

theorem Real.add_zero (a : Real) : a + 0 = a := by
  refine Quotient.inductionOn a fun a => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs ((a.seq n + (0 : Q)) - a.seq n) < ε
  rw [Q.add_zero, Q.sub_self, Q.abs_zero]; exact hε

theorem Real.zero_add (a : Real) : 0 + a = a := by rw [Real.add_comm, Real.add_zero]

theorem Real.neg_add_cancel (a : Real) : -a + a = 0 := by
  refine Quotient.inductionOn a fun a => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs ((-a.seq n + a.seq n) - (0 : Q)) < ε
  rw [Q.neg_add_cancel, Q.sub_self, Q.abs_zero]; exact hε

theorem Real.add_neg_cancel (a : Real) : a + -a = 0 := by rw [Real.add_comm, Real.neg_add_cancel]

theorem Real.mul_comm (a b : Real) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun a b => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs ((a.seq n * b.seq n) - (b.seq n * a.seq n)) < ε
  rw [Q.mul_comm (a.seq n), Q.sub_self, Q.abs_zero]; exact hε

theorem Real.mul_assoc (a b c : Real) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs (((a.seq n * b.seq n) * c.seq n) - (a.seq n * (b.seq n * c.seq n))) < ε
  rw [Q.mul_assoc, Q.sub_self, Q.abs_zero]; exact hε

theorem Real.mul_one (a : Real) : a * 1 = a := by
  refine Quotient.inductionOn a fun a => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs ((a.seq n * (1 : Q)) - a.seq n) < ε
  rw [Q.mul_one, Q.sub_self, Q.abs_zero]; exact hε

theorem Real.one_mul (a : Real) : 1 * a = a := by rw [Real.mul_comm, Real.mul_one]

theorem Real.left_distrib (a b c : Real) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs (a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n)) < ε
  rw [Q.left_distrib, Q.sub_self, Q.abs_zero]; exact hε

theorem Real.zero_mul (a : Real) : 0 * a = 0 := by
  refine Quotient.inductionOn a fun a => Quotient.sound (fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs ((0 : Q) * a.seq n - (0 : Q)) < ε
  rw [Q.zero_mul, Q.sub_self, Q.abs_zero]; exact hε

theorem Real.ofQ_add (p q : Q) : Real.ofQ (p + q) = Real.ofQ p + Real.ofQ q :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by
    change Q.abs ((p + q) - (p + q)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem Real.ofQ_neg (p : Q) : Real.ofQ (-p) = -Real.ofQ p :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by
    change Q.abs ((-p) - (-p)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem Real.ofQ_mul (p q : Q) : Real.ofQ (p * q) = Real.ofQ p * Real.ofQ q :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by
    change Q.abs ((p * q) - (p * q)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩)

theorem Real.ofNat_succ (n : Nat) : Real.ofNat (n + 1) = Real.ofNat n + 1 := by
  change Real.ofQ (Q.ofNat (n + 1)) = Real.ofQ (Q.ofNat n) + Real.ofQ (Q.ofNat 1)
  rw [← Real.ofQ_add]
  congr 1
  apply Quotient.sound
  change QRaw.equiv ⟨((n + 1 : Nat) : Int), 0⟩ (QRaw.add ⟨(n : Int), 0⟩ ⟨1, 0⟩)
  simp [QRaw.equiv, QRaw.add]

theorem Real.ofInt_neg (i : Int) : Real.ofInt (-i) = -Real.ofInt i := by
  unfold Real.ofInt
  rw [← Real.ofQ_neg]
  congr 1

instance : Lean.Grind.CommRing Real where
  add_zero := Real.add_zero
  add_comm := Real.add_comm
  add_assoc := Real.add_assoc
  mul_assoc := Real.mul_assoc
  mul_one := Real.mul_one
  one_mul := Real.one_mul
  left_distrib := Real.left_distrib
  right_distrib := fun a b c => by
    rw [Real.mul_comm, Real.left_distrib, Real.mul_comm c, Real.mul_comm c]
  zero_mul := Real.zero_mul
  mul_zero := fun a => by rw [Real.mul_comm, Real.zero_mul]
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := Real.ofNat_succ
  neg_add_cancel := Real.neg_add_cancel
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    change Real.ofInt (-i) * a = -(Real.ofInt i * a)
    rw [Real.ofInt_neg]
    have h : (-Real.ofInt i) * a + Real.ofInt i * a = 0 := by
      rw [Real.mul_comm (-Real.ofInt i), Real.mul_comm (Real.ofInt i),
          ← Real.left_distrib, Real.neg_add_cancel, Real.mul_comm, Real.zero_mul]
    have h2 := congrArg (· + -(Real.ofInt i * a)) h
    rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero, Real.zero_add] at h2
    exact h2
  intCast_neg := Real.ofInt_neg
  mul_comm := Real.mul_comm

-- Order properties of Real
theorem Real.le_refl (a : Real) : a ≤ a := by
  refine Quotient.inductionOn a fun a ε hε => ⟨0, fun n _ => ?_⟩
  have h := Q.add_le_add_right hε.1 (a.seq n)
  rw [Q.zero_add, Q.add_comm] at h; exact h

theorem Real.le_trans {a b c : Real} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun a b c hab hbc => ?_) hab hbc
  intro ε hε
  let ⟨N1, hN1⟩ := hab (ε / 2) (Q.half_pos hε)
  let ⟨N2, hN2⟩ := hbc (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := Q.add_le_add_right h2 (ε / 2)
  rw [Q.add_assoc, Q.half_add_half] at h3
  exact Q.le_trans h1 h3

theorem Real.le_antisymm {a b : Real} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun a b hab hba => Quotient.sound ?_) hab hba
  intro ε hε
  let ⟨N1, hN1⟩ := hab (ε / 2) (Q.half_pos hε)
  let ⟨N2, hN2⟩ := hba (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hle : Q.abs (a.seq n - b.seq n) ≤ ε / 2 := by
    rw [Q.abs_le]
    constructor
    · have h3 := Q.add_le_add_right h2 (-b.seq n + -(ε / 2))
      have hL : b.seq n + (-b.seq n + -(ε / 2)) = -(ε / 2) := by
        rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have hR : (a.seq n + ε / 2) + (-b.seq n + -(ε / 2)) = a.seq n - b.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (ε / 2), Q.add_comm (ε / 2) (-b.seq n),
            Q.add_assoc (-b.seq n), Q.add_neg_cancel, Q.add_zero]
      rw [hL, hR] at h3; exact h3
    · have h3 := Q.add_le_add_right h1 (-b.seq n)
      have hR : (b.seq n + ε / 2) + -b.seq n = ε / 2 := by
        rw [Q.add_comm (b.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [hR] at h3; exact h3
  have hlt : ε / 2 < ε := by
    have h := Q.add_lt_add_right (Q.half_pos hε) (ε / 2)
    rw [Q.zero_add, Q.half_add_half] at h; exact h
  exact Q.lt_of_le_of_lt hle hlt

theorem RRaw.not_le_iff {a b : RRaw} :
    ¬RRaw.le a b ↔ ∃ δ : Q, (0 : Q) < δ ∧ ∃ N : Nat, ∀ n, N ≤ n → b.seq n + δ ≤ a.seq n := by
  constructor
  · intro hnot
    -- If ¬RRaw.le a b, then ∃ ε > 0, ∀ N, ∃ n ≥ N, b.seq n + ε < a.seq n
    have h1 : ∃ ε : Q, (0 : Q) < ε ∧ ∀ N : Nat, ∃ n, N ≤ n ∧ b.seq n + ε < a.seq n :=
      Classical.byContradiction fun h => hnot fun ε hε =>
        Classical.byContradiction fun h2 => h ⟨ε, hε, fun N =>
          Classical.byContradiction fun h3 => h2 ⟨N, fun n hn =>
            Classical.byContradiction fun h4 => h3 ⟨n, hn, Q.lt_iff_not_le.mpr h4⟩⟩⟩
    let ⟨ε, hε, hfreq⟩ := h1
    have hε3 : (0 : Q) < ε / 2 / 2 := Q.half_pos (Q.half_pos hε)
    let ⟨Na, hNa⟩ := a.cauchy (ε / 2 / 2) hε3
    let ⟨Nb, hNb⟩ := b.cauchy (ε / 2 / 2) hε3
    let ⟨m, hm, hbm⟩ := hfreq (max Na Nb)
    refine ⟨ε / 2, Q.half_pos hε, max Na Nb, fun n hn => ?_⟩
    have ha := hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hNb n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)
    have ha' : a.seq m - ε / 2 / 2 ≤ a.seq n := by
      have h := (Q.abs_lt.mp ha).2
      have h2 := Q.add_le_add_right h.1 (a.seq n + -(ε / 2 / 2))
      have hL : (a.seq m - a.seq n) + (a.seq n + -(ε / 2 / 2)) = a.seq m - ε / 2 / 2 := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-a.seq n),
            Q.neg_add_cancel, Q.zero_add]
      have hR : ε / 2 / 2 + (a.seq n + -(ε / 2 / 2)) = a.seq n := by
        rw [Q.add_comm (a.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rw [hL, hR] at h2; exact h2
    have hb' : b.seq n ≤ b.seq m + ε / 2 / 2 := by
      have h := (Q.abs_lt.mp hb).2
      have h2 := Q.add_le_add_right h.1 (b.seq m)
      have hL : (b.seq n - b.seq m) + b.seq m = b.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      rw [hL, Q.add_comm (ε / 2 / 2)] at h2; exact h2
    have hstep1 : b.seq n + ε / 2 ≤ (b.seq m + ε / 2 / 2) + ε / 2 :=
      Q.add_le_add_right hb' (ε / 2)
    have hstep2 : (b.seq m + ε / 2 / 2) + ε / 2 ≤ a.seq m - ε / 2 / 2 := by
      have h3 := Q.add_le_add_right hbm.1 (-(ε / 2 / 2))
      have hL : (b.seq m + ε) + -(ε / 2 / 2) = (b.seq m + ε / 2 / 2) + ε / 2 := by
        calc (b.seq m + ε) + -(ε / 2 / 2)
            = (b.seq m + (ε / 2 / 2 + ε / 2 / 2 + ε / 2)) + -(ε / 2 / 2) := by
                rw [Q.half_add_half, Q.half_add_half]
          _ = b.seq m + ((ε / 2 / 2 + ε / 2 / 2) + (ε / 2 + -(ε / 2 / 2))) := by
                rw [Q.add_assoc, Q.add_assoc]
          _ = b.seq m + (ε / 2 / 2 + (ε / 2 / 2 + (-(ε / 2 / 2) + ε / 2))) := by
                rw [Q.add_comm (ε / 2) (-(ε / 2 / 2)), Q.add_assoc]
          _ = b.seq m + (ε / 2 / 2 + ε / 2) := by
                rw [← Q.add_assoc (ε / 2 / 2) (-(ε / 2 / 2)), Q.add_neg_cancel, Q.zero_add]
          _ = (b.seq m + ε / 2 / 2) + ε / 2 := (Q.add_assoc _ _ _).symm
      rw [hL] at h3; exact h3
    exact Q.le_trans hstep1 (Q.le_trans hstep2 ha')
  · intro ⟨δ, hδ, N, hN⟩ hle
    let ⟨M, hM⟩ := hle (δ / 2) (Q.half_pos hδ)
    let k := max N M
    have h1 := hN k (Nat.le_max_left _ _)
    have h2 := hM k (Nat.le_max_right _ _)
    have h3 := Q.le_trans h1 h2
    have h4 := Q.add_le_add_right h3 (-b.seq k)
    have hL : (b.seq k + δ) + -b.seq k = δ := by
      rw [Q.add_comm (b.seq k), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    have hR : (b.seq k + δ / 2) + -b.seq k = δ / 2 := by
      rw [Q.add_comm (b.seq k), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hL, hR] at h4
    have hlt : δ / 2 < δ := by
      have h := Q.add_lt_add_right (Q.half_pos hδ) (δ / 2)
      rw [Q.zero_add, Q.half_add_half] at h; exact h
    exact Q.lt_iff_not_le.mp hlt h4

theorem Real.le_total (a b : Real) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun a b => ?_
  by_cases h : RRaw.le a b
  · exact Or.inl h
  · right
    let ⟨δ, hδ, N, hN⟩ := RRaw.not_le_iff.mp h
    intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 : b.seq n ≤ b.seq n + δ := by
      have := Q.add_le_add_right hδ.1 (b.seq n); rw [Q.zero_add, Q.add_comm] at this; exact this
    have h3 : a.seq n ≤ a.seq n + ε := by
      have := Q.add_le_add_right hε.1 (a.seq n); rw [Q.zero_add, Q.add_comm] at this; exact this
    exact Q.le_trans h2 (Q.le_trans h1 h3)

theorem Real.lt_iff_not_le {a b : Real} : a < b ↔ ¬(b ≤ a) := by
  constructor
  · intro ⟨hab, hne⟩ hba; exact hne (Real.le_antisymm hab hba)
  · intro h
    cases Real.le_total a b with
    | inl hab => exact ⟨hab, fun heq => h (heq ▸ Real.le_refl a)⟩
    | inr hba => exact absurd hba h

theorem Real.add_le_add_right {a b : Real} (h : a ≤ b) (c : Real) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun a b c h => ?_) h
  intro ε hε
  let ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := Q.add_le_add_right (hN n hn) (c.seq n)
  change a.seq n + c.seq n ≤ (b.seq n + c.seq n) + ε
  have heq : (b.seq n + ε) + c.seq n = (b.seq n + c.seq n) + ε := by
    rw [Q.add_assoc, Q.add_comm ε (c.seq n), ← Q.add_assoc]
  rw [heq] at h1; exact h1

theorem Real.add_le_left_iff {a b : Real} (c : Real) : a ≤ b ↔ a + c ≤ b + c := by
  constructor
  · exact fun h => Real.add_le_add_right h c
  · intro h
    have h1 := Real.add_le_add_right h (-c)
    have hL : a + c + -c = a := by grind
    have hR : b + c + -c = b := by grind
    rw [hL, hR] at h1; exact h1

theorem Real.zero_lt_one : (0 : Real) < (1 : Real) := by
  rw [Real.lt_iff_not_le]
  intro hle
  let ⟨N, hN⟩ := hle (1 / 2) (Q.half_pos Q.zero_lt_one)
  have h1 := hN N (Nat.le_refl N)
  change (1 : Q) ≤ (0 : Q) + (1 : Q) / (2 : Q) at h1
  rw [Q.zero_add] at h1
  have hlt : (1 : Q) / (2 : Q) < (1 : Q) := by
    have h := Q.add_lt_add_right (Q.half_pos Q.zero_lt_one) ((1 : Q) / (2 : Q))
    rw [Q.zero_add, Q.half_add_half] at h; exact h
  exact Q.lt_iff_not_le.mp hlt h1

theorem Real.mul_pos {a b : Real} (ha : (0 : Real) < a) (hb : (0 : Real) < b) : (0 : Real) < a * b := by
  rw [Real.lt_iff_not_le] at ha hb ⊢
  refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_) ha hb
  let ⟨δ1, hδ1, N1, hN1⟩ := RRaw.not_le_iff.mp ha
  let ⟨δ2, hδ2, N2, hN2⟩ := RRaw.not_le_iff.mp hb
  change ¬RRaw.le (RRaw.mul a b) (RRaw.ofQ 0)
  rw [RRaw.not_le_iff]
  refine ⟨δ1 * δ2, Q.mul_pos hδ1 hδ2, max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change (0 : Q) + δ1 ≤ a.seq n at h1
  change (0 : Q) + δ2 ≤ b.seq n at h2
  rw [Q.zero_add] at h1 h2
  change (0 : Q) + δ1 * δ2 ≤ a.seq n * b.seq n
  rw [Q.zero_add]
  have ha0 : (0 : Q) ≤ a.seq n := Q.le_trans hδ1.1 h1
  exact Q.le_trans (Q.mul_le_mul_of_nonneg_right h1 hδ2.1) (Q.mul_le_mul_of_nonneg_left h2 ha0)

theorem Real.mul_lt_mul_of_pos_left {a b c : Real} (h : a < b) (hc : (0 : Real) < c) : c * a < c * b := by
  have hba : (0 : Real) < b - a := by
    rw [Real.lt_iff_not_le] at h ⊢
    intro hle; apply h
    have h1 := Real.add_le_add_right hle a
    have hL : b - a + a = b := by grind
    have hR : 0 + a = a := by grind
    rw [hL, hR] at h1; exact h1
  have hmul := Real.mul_pos hc hba
  rw [Real.lt_iff_not_le] at hmul ⊢
  intro hle; apply hmul
  have h1 := Real.add_le_add_right hle (-(c * a))
  have hL : c * b + -(c * a) = c * (b - a) := by grind
  have hR : c * a + -(c * a) = 0 := by grind
  rw [hL, hR] at h1; exact h1

theorem Real.mul_lt_mul_of_pos_right {a b c : Real} (h : a < b) (hc : (0 : Real) < c) : a * c < b * c := by
  rw [Real.mul_comm a c, Real.mul_comm b c]
  exact Real.mul_lt_mul_of_pos_left h hc

instance : Std.IsLinearOrder Real where
  le_refl := Real.le_refl
  le_trans := fun _ _ _ => Real.le_trans
  le_antisymm := fun _ _ => Real.le_antisymm
  le_total := Real.le_total

instance : Std.LawfulOrderLT Real where
  lt_iff := fun a b => by
    constructor
    · intro ⟨hab, hne⟩; exact ⟨hab, fun hba => hne (Real.le_antisymm hab hba)⟩
    · intro ⟨hab, hn⟩; exact ⟨hab, fun heq => hn (heq ▸ Real.le_refl a)⟩

instance : Lean.Grind.OrderedRing Real where
  add_le_left_iff := Real.add_le_left_iff
  zero_lt_one := Real.zero_lt_one
  mul_lt_mul_of_pos_left := Real.mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right := Real.mul_lt_mul_of_pos_right

-- Multiplicative inverse on Real
theorem RRaw.inv_exists {a : RRaw} (ha : ¬RRaw.equiv a (RRaw.ofQ 0)) :
    ∃ b : RRaw, RRaw.equiv (RRaw.mul a b) (RRaw.ofQ 1) := by
  have hbound : ∃ δ : Q, (0 : Q) < δ ∧ ∃ N : Nat, ∀ n, N ≤ n → δ ≤ Q.abs (a.seq n) := by
    have hnot : ∃ ε : Q, (0 : Q) < ε ∧ ∀ N : Nat, ∃ n, N ≤ n ∧ ε ≤ Q.abs (a.seq n) :=
      Classical.byContradiction fun h => ha fun ε hε =>
        Classical.byContradiction fun h2 => h ⟨ε, hε, fun N =>
          Classical.byContradiction fun h3 => h2 ⟨N, fun n hn =>
            Classical.byContradiction fun h4 => h3 ⟨n, hn, by
              change ¬Q.abs (a.seq n - (0 : Q)) < ε at h4
              have hsub : a.seq n - (0 : Q) = a.seq n := by
                rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
              rw [hsub] at h4
              exact Q.le_total ε (Q.abs (a.seq n)) |>.resolve_right (fun hle =>
                h4 ⟨hle, fun heq => h3 ⟨n, hn, heq ▸ Q.le_refl _⟩⟩)⟩⟩⟩
    let ⟨ε, hε, hfreq⟩ := hnot
    let ⟨Nc, hNc⟩ := a.cauchy (ε / 2) (Q.half_pos hε)
    let ⟨m, hm, hbm⟩ := hfreq Nc
    refine ⟨ε / 2, Q.half_pos hε, Nc, fun n hn => ?_⟩
    have hd := hNc m n hm hn
    have hsp : a.seq m = (a.seq m - a.seq n) + a.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    have htri : Q.abs (a.seq m) ≤ Q.abs (a.seq m - a.seq n) + Q.abs (a.seq n) := by
      conv => lhs; rw [hsp]
      exact Q.abs_add_le _ _
    have h1 := Q.le_trans hbm (Q.le_trans htri (Q.add_le_add_right hd.1 (Q.abs (a.seq n))))
    have h2 := Q.add_le_add_right h1 (-(ε / 2))
    have hL : ε + -(ε / 2) = ε / 2 := by
      calc ε + -(ε / 2) = (ε / 2 + ε / 2) + -(ε / 2) := by rw [Q.half_add_half]
        _ = ε / 2 + (ε / 2 + -(ε / 2)) := Q.add_assoc _ _ _
        _ = ε / 2 := by rw [Q.add_neg_cancel, Q.add_zero]
    have hR : (ε / 2 + Q.abs (a.seq n)) + -(ε / 2) = Q.abs (a.seq n) := by
      rw [Q.add_comm (ε / 2), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hL, hR] at h2; exact h2
  let ⟨δ, hδ, N0, hN0⟩ := hbound
  let seq : Nat → Q := fun n => if N0 ≤ n then Q.inv (a.seq n) else 0
  have hcauchy : IsCauchyQ seq := fun ε hε => by
    let ⟨Nc, hNc⟩ := a.cauchy (ε * (δ * δ)) (Q.mul_pos hε (Q.mul_pos hδ hδ))
    refine ⟨max N0 Nc, fun m n hm hn => ?_⟩
    have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hmc : Nc ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hnc : Nc ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have ham : a.seq m ≠ 0 := fun hz => by
      have h1 := hN0 m hm0; rw [hz, Q.abs_zero] at h1
      exact Q.lt_iff_not_le.mp hδ h1
    have han : a.seq n ≠ 0 := fun hz => by
      have h1 := hN0 n hn0; rw [hz, Q.abs_zero] at h1
      exact Q.lt_iff_not_le.mp hδ h1
    simp only [seq, hm0, hn0, ↓reduceIte]
    have hdiff : Q.inv (a.seq m) - Q.inv (a.seq n) =
                 (a.seq n - a.seq m) * (Q.inv (a.seq m) * Q.inv (a.seq n)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
      have ht1 : a.seq n * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq m) := by
        rw [Q.mul_comm (Q.inv (a.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel han, Q.one_mul]
      have ht2 : a.seq m * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq n) := by
        rw [← Q.mul_assoc, Q.mul_inv_cancel ham, Q.one_mul]
      rw [ht1, ht2]
    rw [hdiff, Q.abs_mul, Q.abs_mul]
    have habsm : δ ≤ Q.abs (a.seq m) := hN0 m hm0
    have habsn : δ ≤ Q.abs (a.seq n) := hN0 n hn0
    have hinv_le : ∀ {x : Q}, δ ≤ Q.abs x → Q.abs (Q.inv x) ≤ Q.inv δ := by
      intro x hx
      have hxpos : (0 : Q) < Q.abs x := Q.lt_of_lt_of_le hδ hx
      have hxne : x ≠ 0 := fun hz => by rw [hz, Q.abs_zero] at hxpos; exact hxpos.2 rfl
      have h1 : Q.abs (Q.inv x) * Q.abs x = (1 : Q) := by
        rw [← Q.abs_mul, Q.mul_comm, Q.mul_inv_cancel hxne, Q.abs_of_nonneg Q.zero_lt_one.1]
      have h2 := Q.mul_le_mul_of_nonneg_left hx (Q.abs_nonneg (Q.inv x))
      rw [h1] at h2
      have h3 := Q.mul_le_mul_of_nonneg_right h2 (Q.inv_pos hδ).1
      rw [Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hδ.2), Q.mul_one, Q.one_mul] at h3
      exact h3
    have him := hinv_le habsm
    have hin := hinv_le habsn
    have hprod : Q.abs (Q.inv (a.seq m)) * Q.abs (Q.inv (a.seq n)) ≤ Q.inv δ * Q.inv δ :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right him (Q.abs_nonneg _))
                 (Q.mul_le_mul_of_nonneg_left hin (Q.inv_pos hδ).1)
    have hnm := hNc n m hnc hmc
    have h1 := Q.mul_le_mul_of_nonneg_left hprod (Q.abs_nonneg (a.seq n - a.seq m))
    have h2 : Q.abs (a.seq n - a.seq m) * (Q.inv δ * Q.inv δ) < (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) := by
      rw [Q.mul_comm _ (Q.inv δ * Q.inv δ), Q.mul_comm _ (Q.inv δ * Q.inv δ)]
      exact Q.mul_lt_mul_of_pos_left hnm (Q.mul_pos (Q.inv_pos hδ) (Q.inv_pos hδ))
    have hcancel : (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) = ε := by
      calc (ε * (δ * δ)) * (Q.inv δ * Q.inv δ)
          = ε * ((δ * δ) * (Q.inv δ * Q.inv δ)) := Q.mul_assoc _ _ _
        _ = ε * (δ * (δ * Q.inv δ) * Q.inv δ) := by
              congr 1; rw [Q.mul_assoc δ δ, ← Q.mul_assoc δ (Q.inv δ), ← Q.mul_assoc]
        _ = ε * (δ * 1 * Q.inv δ) := by rw [Q.mul_inv_cancel (Ne.symm hδ.2)]
        _ = ε * (δ * Q.inv δ) := by rw [Q.mul_one]
        _ = ε := by rw [Q.mul_inv_cancel (Ne.symm hδ.2), Q.mul_one]
    rw [hcancel] at h2
    exact Q.lt_of_le_of_lt h1 h2
  refine ⟨⟨seq, hcauchy⟩, fun ε hε => ⟨N0, fun n hn => ?_⟩⟩
  have han : a.seq n ≠ 0 := fun hz => by
    have h1 := hN0 n hn; rw [hz, Q.abs_zero] at h1
    exact Q.lt_iff_not_le.mp hδ h1
  change Q.abs (a.seq n * (if N0 ≤ n then Q.inv (a.seq n) else 0) - 1) < ε
  simp only [hn, ↓reduceIte]
  rw [Q.mul_inv_cancel han, Q.sub_self, Q.abs_zero]; exact hε

noncomputable def Real.inv (x : Real) : Real :=
  @dite _ (x = 0) (Classical.propDecidable _) (fun _ => 0) fun h =>
    Classical.choose (show ∃ y : Real, x * y = 1 from
      Quotient.inductionOn x (fun a ha =>
        let ⟨b, hb⟩ := RRaw.inv_exists (fun h0 => ha (Quotient.sound h0))
        ⟨Quotient.mk RRaw.setoid b, Quotient.sound hb⟩) h)

noncomputable instance : Div Real := ⟨fun a b => a * Real.inv b⟩

theorem Real.mul_inv_cancel {a : Real} (ha : a ≠ 0) : a * Real.inv a = 1 := by
  unfold Real.inv
  simp only [ha, ↓reduceDIte]
  exact Classical.choose_spec (show ∃ y : Real, a * y = 1 from
    Quotient.inductionOn a (fun r hr =>
      let ⟨b, hb⟩ := RRaw.inv_exists (fun h0 => hr (Quotient.sound h0))
      ⟨Quotient.mk RRaw.setoid b, Quotient.sound hb⟩) ha)

theorem Real.inv_mul_cancel {a : Real} (ha : a ≠ 0) : Real.inv a * a = 1 := by
  rw [Real.mul_comm]; exact Real.mul_inv_cancel ha

theorem Real.div_mul_cancel {a b : Real} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * Real.inv b) * b = a
  rw [Real.mul_assoc, Real.inv_mul_cancel hb, Real.mul_one]

theorem Real.mul_div_cancel {a b : Real} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Real.mul_comm]; exact Real.div_mul_cancel hb

theorem Real.inv_pos {a : Real} (ha : (0 : Real) < a) : (0 : Real) < Real.inv a := by
  have hne : a ≠ 0 := Ne.symm ha.2
  have h1 := Real.mul_inv_cancel hne
  exact Classical.byContradiction fun hnot => by
    have hle : Real.inv a ≤ 0 := by grind
    have h2 : a * Real.inv a ≤ 0 := by
      have : a * Real.inv a ≤ a * 0 := by
        cases Real.le_total (Real.inv a) 0 with
        | inl h =>
          by_cases heq : Real.inv a = 0
          · rw [heq]; exact Real.le_refl _
          · exact (Real.mul_lt_mul_of_pos_left ⟨h, heq⟩ ha).1
        | inr h =>
          have heq : Real.inv a = 0 := Real.le_antisymm hle h
          rw [heq]; exact Real.le_refl _
      grind
    grind

theorem Real.div_pos {a b : Real} (ha : (0 : Real) < a) (hb : (0 : Real) < b) : (0 : Real) < a / b :=
  Real.mul_pos ha (Real.inv_pos hb)

theorem Real.mul_nonneg {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · rw [ha0, Real.zero_mul]; exact Real.le_refl 0
  · by_cases hb0 : b = 0
    · rw [hb0]; grind
    · exact (Real.mul_pos ⟨ha, Ne.symm ha0⟩ ⟨hb, Ne.symm hb0⟩).1

theorem Real.mul_le_mul_of_nonneg_left {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := Real.mul_nonneg hc (by grind)
  grind

theorem Real.mul_le_mul_of_nonneg_right {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Real.mul_comm a c, Real.mul_comm b c]
  exact Real.mul_le_mul_of_nonneg_left h hc

theorem Real.div_le_div_of_nonneg_right {a b c : Real} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  Real.mul_le_mul_of_nonneg_right h (Real.inv_pos hc).1

theorem Real.div_le_iff {a b c : Real} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := Real.mul_le_mul_of_nonneg_right h hb.1
    rw [Real.div_mul_cancel (Ne.symm hb.2)] at h1; exact h1
  · intro h
    have h1 := Real.mul_le_mul_of_nonneg_right h (Real.inv_pos hb).1
    have hR : c * b * Real.inv b = c := by
      rw [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hb.2), Real.mul_one]
    rw [hR] at h1; exact h1

theorem Real.le_div_iff {a b c : Real} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := Real.mul_le_mul_of_nonneg_right h hc.1
    rw [Real.div_mul_cancel (Ne.symm hc.2)] at h1; exact h1
  · intro h
    have h1 := Real.mul_le_mul_of_nonneg_right h (Real.inv_pos hc).1
    have hL : a * c * Real.inv c = a := by
      rw [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hc.2), Real.mul_one]
    rw [hL] at h1; exact h1

noncomputable def Real.abs (x : Real) : Real :=
  @ite _ (0 ≤ x) (Classical.propDecidable _) x (-x)

noncomputable def Real.max (x y : Real) : Real :=
  @ite _ (x ≤ y) (Classical.propDecidable _) y x

theorem Real.abs_nonneg (x : Real) : 0 ≤ Real.abs x := by
  unfold Real.abs; split <;> grind

theorem Real.abs_of_nonneg {x : Real} (h : 0 ≤ x) : Real.abs x = x := by
  unfold Real.abs; simp [h]

theorem Real.abs_of_nonpos {x : Real} (h : x ≤ 0) : Real.abs x = -x := by
  unfold Real.abs; split <;> grind

theorem Real.abs_neg (x : Real) : Real.abs (-x) = Real.abs x := by
  unfold Real.abs; split <;> split <;> grind

theorem Real.abs_zero : Real.abs 0 = 0 := Real.abs_of_nonneg (Real.le_refl 0)

theorem Real.abs_le {x y : Real} : Real.abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  unfold Real.abs; split <;> grind

theorem Real.abs_lt {x y : Real} : Real.abs x < y ↔ -y < x ∧ x < y := by
  unfold Real.abs; split <;> grind

theorem Real.le_abs_self (x : Real) : x ≤ Real.abs x := by
  unfold Real.abs; split <;> grind

theorem Real.abs_add_le (x y : Real) : Real.abs (x + y) ≤ Real.abs x + Real.abs y := by
  unfold Real.abs; split <;> split <;> split <;> grind

theorem Real.abs_mul (x y : Real) : Real.abs (x * y) = Real.abs x * Real.abs y := by
  unfold Real.abs
  split
  · split
    · split
      · rfl
      · have : x * y ≤ 0 := by
          have := Real.mul_nonneg ‹0 ≤ x› (show 0 ≤ -y by grind); grind
        grind
    · split
      · have : x * y ≤ 0 := by
          have := Real.mul_nonneg (show 0 ≤ -x by grind) ‹0 ≤ y›; grind
        grind
      · grind
  · split
    · split
      · have := Real.mul_nonneg ‹0 ≤ x› ‹0 ≤ y›; grind
      · grind
    · split
      · grind
      · have := Real.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); grind

theorem Real.abs_eq_zero {x : Real} : Real.abs x = 0 ↔ x = 0 := by
  unfold Real.abs; split <;> grind

theorem Real.ofQ_le_iff {p q : Q} : Real.ofQ p ≤ Real.ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    exact Classical.byContradiction fun hnot => by
      have hlt : q < p := Q.lt_iff_not_le.mpr hnot
      have hpos : (0 : Q) < p - q := by
        rw [Q.lt_iff_not_le]; intro hle
        have h1 := Q.add_le_add_right hle q
        rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at h1
        exact hnot h1
      let ⟨N, hN⟩ := h ((p - q) / 2) (Q.half_pos hpos)
      have h1 := hN N (Nat.le_refl N)
      change p ≤ q + (p - q) / 2 at h1
      have h2 := Q.add_le_add_right h1 (-q)
      have hR : (q + (p - q) / 2) + -q = (p - q) / 2 := by
        rw [Q.add_comm q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [hR] at h2
      have hlt2 : (p - q) / 2 < p - q := by
        have := Q.add_lt_add_right (Q.half_pos hpos) ((p - q) / 2)
        rw [Q.zero_add, Q.half_add_half] at this; exact this
      exact Q.lt_iff_not_le.mp hlt2 h2
  · intro h ε hε
    refine ⟨0, fun _ _ => ?_⟩
    change p ≤ q + ε
    have h1 := Q.add_le_add_right hε.1 q; rw [Q.zero_add, Q.add_comm] at h1
    exact Q.le_trans h h1

theorem Real.archimedean (x : Real) : ∃ n : Nat, x ≤ (n : Real) := by
  refine Quotient.inductionOn x fun a => ?_
  let ⟨B, _, hB⟩ := a.bounded
  let ⟨n, hn⟩ := Q.archimedean B
  refine ⟨n, fun ε hε => ⟨0, fun k _ => ?_⟩⟩
  have h1 : a.seq k ≤ Q.abs (a.seq k) := (Q.abs_le.mp (Q.le_refl (Q.abs (a.seq k)))).2
  have h2 := Q.le_trans h1 (Q.le_trans (hB k) hn)
  have h3 := Q.add_le_add_right hε.1 (Q.ofNat n); rw [Q.zero_add, Q.add_comm] at h3
  exact Q.le_trans h2 h3

theorem Real.exists_nat_gt (x : Real) : ∃ n : Nat, x < (n : Real) := by
  let ⟨n, hn⟩ := Real.archimedean x
  refine ⟨n + 1, ?_⟩
  have h : ((n + 1 : Nat) : Real) = (n : Real) + 1 := Real.ofNat_succ n
  grind

theorem Real.natCast_succ (n : Nat) : ((n + 1 : Nat) : Real) = (n : Real) + 1 :=
  Real.ofNat_succ n

theorem Real.ofNat_nonneg (n : Nat) : (0 : Real) ≤ (n : Real) := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ k ih => rw [Real.natCast_succ]; grind

theorem Real.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Real) < (n : Real) := by
  cases n with
  | zero => omega
  | succ k => have := Real.ofNat_nonneg k; rw [Real.natCast_succ]; grind

theorem Real.ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : (m : Real) ≤ (n : Real) := by
  induction h with
  | refl => exact Real.le_refl _
  | step _ ih => rw [Real.natCast_succ]; grind

theorem Real.exists_inv_nat_lt {ε : Real} (hε : 0 < ε) : ∃ n : Nat, (1 : Real) / ((n + 1 : Nat) : Real) < ε := by
  let ⟨n, hn⟩ := Real.exists_nat_gt (1 / ε)
  refine ⟨n, ?_⟩
  have hn1 : (0 : Real) < ((n + 1 : Nat) : Real) := Real.ofNat_pos (Nat.succ_pos n)
  have hlt : 1 / ε < ((n + 1 : Nat) : Real) := by rw [Real.natCast_succ]; grind
  have h1 : 1 < ((n + 1 : Nat) : Real) * ε := by
    have h2 := Real.mul_lt_mul_of_pos_right hlt hε
    rw [Real.div_mul_cancel (Ne.symm hε.2)] at h2; exact h2
  have h3 := Real.mul_lt_mul_of_pos_left h1 (Real.inv_pos hn1)
  have hR : Real.inv ((n + 1 : Nat) : Real) * (((n + 1 : Nat) : Real) * ε) = ε := by
    rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hn1.2), Real.one_mul]
  have hL : Real.inv ((n + 1 : Nat) : Real) * 1 = 1 / ((n + 1 : Nat) : Real) := by
    change Real.inv _ * 1 = 1 * Real.inv _; grind
  rw [hL, hR] at h3; exact h3

theorem Real.ofQ_lt_iff {p q : Q} : Real.ofQ p < Real.ofQ q ↔ p < q := by
  rw [Real.lt_iff_not_le, Q.lt_iff_not_le, Real.ofQ_le_iff]

-- Dedekind completeness: every nonempty bounded-above subset of Real has a supremum!
def IsUpperBound (S : Real → Prop) (M : Real) : Prop := ∀ x, S x → x ≤ M

noncomputable def bisectStep (S : Real → Prop) (p : Q × Q) : Q × Q :=
  let mid := (p.1 + p.2) / (2 : Q)
  @ite _ (IsUpperBound S (Real.ofQ mid)) (Classical.propDecidable _) (p.1, mid) (mid, p.2)

noncomputable def bisectIter (S : Real → Prop) (a0 b0 : Q) : Nat → Q × Q
  | 0 => (a0, b0)
  | n + 1 => bisectStep S (bisectIter S a0 b0 n)

def pow2Q : Nat → Q
  | 0 => 1
  | n + 1 => pow2Q n * 2

theorem Real.exists_sSup (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ M, IsUpperBound S M) :
    ∃ s : Real, IsUpperBound S s ∧ ∀ u, IsUpperBound S u → s ≤ u := by
  let ⟨x0, hx0⟩ := hne
  let ⟨M0, hM0⟩ := hbdd
  let ⟨na, hna⟩ := Real.archimedean (-x0)
  let ⟨nb, hnb⟩ := Real.archimedean M0
  let a0 : Q := -(Q.ofNat (na + 1))
  let b0 : Q := Q.ofNat nb
  have ha0 : ¬IsUpperBound S (Real.ofQ a0) := by
    intro hub
    have h1 := hub x0 hx0
    have h2 : Real.ofQ a0 = -(((na + 1 : Nat) : Real)) := Real.ofQ_neg _
    rw [h2, Real.natCast_succ] at h1
    grind
  have hb0 : IsUpperBound S (Real.ofQ b0) := fun x hx =>
    Real.le_trans (hM0 x hx) hnb
  have hab0 : a0 ≤ b0 := by
    rw [← Real.ofQ_le_iff]
    exact Classical.byContradiction fun hnot => by
      have hba : Real.ofQ b0 ≤ Real.ofQ a0 := by grind
      exact ha0 (fun x hx => Real.le_trans (hb0 x hx) hba)
  have hinv : ∀ n, ¬IsUpperBound S (Real.ofQ (bisectIter S a0 b0 n).1) ∧
                   IsUpperBound S (Real.ofQ (bisectIter S a0 b0 n).2) ∧
                   (bisectIter S a0 b0 n).1 ≤ (bisectIter S a0 b0 n).2 := by
    intro n
    induction n with
    | zero => exact ⟨ha0, hb0, hab0⟩
    | succ k ih =>
      let ⟨ha, hb, hab⟩ := ih
      simp only [bisectIter, bisectStep]
      split
      · rename_i hmid
        refine ⟨ha, hmid, ?_⟩
        dsimp only
        have h1 := Q.add_le_add_right hab (bisectIter S a0 b0 k).1
        have h2 : ((bisectIter S a0 b0 k).1 + (bisectIter S a0 b0 k).1) / (2 : Q) ≤
                  ((bisectIter S a0 b0 k).2 + (bisectIter S a0 b0 k).1) / (2 : Q) :=
          Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos Q.two_pos).1
        have hL : ((bisectIter S a0 b0 k).1 + (bisectIter S a0 b0 k).1) / (2 : Q) = (bisectIter S a0 b0 k).1 := by
          change ((bisectIter S a0 b0 k).1 + (bisectIter S a0 b0 k).1) * Q.inv (2 : Q) = (bisectIter S a0 b0 k).1
          rw [Q.right_distrib]; exact Q.half_add_half _
        have hR : ((bisectIter S a0 b0 k).2 + (bisectIter S a0 b0 k).1) / (2 : Q) =
                  ((bisectIter S a0 b0 k).1 + (bisectIter S a0 b0 k).2) / (2 : Q) := by
          rw [Q.add_comm]
        rw [hL, hR] at h2; exact h2
      · rename_i hmid
        refine ⟨hmid, hb, ?_⟩
        dsimp only
        have h1 := Q.add_le_add_right hab (bisectIter S a0 b0 k).2
        have h2 : ((bisectIter S a0 b0 k).1 + (bisectIter S a0 b0 k).2) / (2 : Q) ≤
                  ((bisectIter S a0 b0 k).2 + (bisectIter S a0 b0 k).2) / (2 : Q) :=
          Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos Q.two_pos).1
        have hR : ((bisectIter S a0 b0 k).2 + (bisectIter S a0 b0 k).2) / (2 : Q) = (bisectIter S a0 b0 k).2 := by
          change ((bisectIter S a0 b0 k).2 + (bisectIter S a0 b0 k).2) * Q.inv (2 : Q) = (bisectIter S a0 b0 k).2
          rw [Q.right_distrib]; exact Q.half_add_half _
        rw [hR] at h2; exact h2
  have hmono : ∀ n, (bisectIter S a0 b0 n).1 ≤ (bisectIter S a0 b0 (n + 1)).1 ∧
                    (bisectIter S a0 b0 (n + 1)).2 ≤ (bisectIter S a0 b0 n).2 := by
    intro n
    have hab := (hinv n).2.2
    simp only [bisectIter, bisectStep]
    split
    · refine ⟨Q.le_refl _, ?_⟩
      dsimp only
      have h1 := Q.add_le_add_right hab (bisectIter S a0 b0 n).2
      have h2 : ((bisectIter S a0 b0 n).1 + (bisectIter S a0 b0 n).2) / (2 : Q) ≤
                ((bisectIter S a0 b0 n).2 + (bisectIter S a0 b0 n).2) / (2 : Q) :=
        Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos Q.two_pos).1
      have hR : ((bisectIter S a0 b0 n).2 + (bisectIter S a0 b0 n).2) / (2 : Q) = (bisectIter S a0 b0 n).2 := by
        change ((bisectIter S a0 b0 n).2 + (bisectIter S a0 b0 n).2) * Q.inv (2 : Q) = (bisectIter S a0 b0 n).2
        rw [Q.right_distrib]; exact Q.half_add_half _
      rw [hR] at h2; exact h2
    · refine ⟨?_, Q.le_refl _⟩
      dsimp only
      have h1 := Q.add_le_add_right hab (bisectIter S a0 b0 n).1
      have h2 : ((bisectIter S a0 b0 n).1 + (bisectIter S a0 b0 n).1) / (2 : Q) ≤
                ((bisectIter S a0 b0 n).2 + (bisectIter S a0 b0 n).1) / (2 : Q) :=
        Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos Q.two_pos).1
      have hL : ((bisectIter S a0 b0 n).1 + (bisectIter S a0 b0 n).1) / (2 : Q) = (bisectIter S a0 b0 n).1 := by
        change ((bisectIter S a0 b0 n).1 + (bisectIter S a0 b0 n).1) * Q.inv (2 : Q) = (bisectIter S a0 b0 n).1
        rw [Q.right_distrib]; exact Q.half_add_half _
      rw [hL, Q.add_comm (bisectIter S a0 b0 n).2] at h2; exact h2
  have hmono_le : ∀ {m n}, m ≤ n → (bisectIter S a0 b0 m).1 ≤ (bisectIter S a0 b0 n).1 ∧
                                   (bisectIter S a0 b0 n).2 ≤ (bisectIter S a0 b0 m).2 := by
    intro m n h
    induction h with
    | refl => exact ⟨Q.le_refl _, Q.le_refl _⟩
    | step _ ih =>
      exact ⟨Q.le_trans ih.1 (hmono _).1, Q.le_trans (hmono _).2 ih.2⟩
  have hpow2_pos : ∀ n, (0 : Q) < pow2Q n := by
    intro n; induction n with
    | zero => exact Q.zero_lt_one
    | succ k ih => exact Q.mul_pos ih Q.two_pos
  have hlen : ∀ n, ((bisectIter S a0 b0 n).2 - (bisectIter S a0 b0 n).1) * pow2Q n = b0 - a0 := by
    intro n
    induction n with
    | zero => exact Q.mul_one _
    | succ k ih =>
      have hstep : ((bisectIter S a0 b0 (k + 1)).2 - (bisectIter S a0 b0 (k + 1)).1) * 2 =
                   (bisectIter S a0 b0 k).2 - (bisectIter S a0 b0 k).1 := by
        simp only [bisectIter, bisectStep]
        have htwo : (2 : Q) = 1 + 1 := by
          apply Quotient.sound; change QRaw.equiv ⟨2, 0⟩ (QRaw.add ⟨1, 0⟩ ⟨1, 0⟩)
          simp [QRaw.equiv, QRaw.add]
        split
        · dsimp only
          rw [Q.sub_eq_add_neg, Q.right_distrib, Q.mul_div_cancel (Ne.symm Q.two_pos.2),
              Q.neg_mul]
          have h2 : (bisectIter S a0 b0 k).1 * 2 = (bisectIter S a0 b0 k).1 + (bisectIter S a0 b0 k).1 := by
            rw [htwo, Q.left_distrib, Q.mul_one]
          rw [h2, Q.neg_add, Q.add_comm (bisectIter S a0 b0 k).1 (bisectIter S a0 b0 k).2,
              Q.add_assoc, ← Q.add_assoc (bisectIter S a0 b0 k).1, Q.add_neg_cancel, Q.zero_add]; rfl
        · dsimp only
          rw [Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul,
              Q.mul_div_cancel (Ne.symm Q.two_pos.2)]
          have h2 : (bisectIter S a0 b0 k).2 * 2 = (bisectIter S a0 b0 k).2 + (bisectIter S a0 b0 k).2 := by
            rw [htwo, Q.left_distrib, Q.mul_one]
          rw [h2, Q.neg_add, Q.add_comm (-(bisectIter S a0 b0 k).1) (-(bisectIter S a0 b0 k).2),
              Q.add_assoc, ← Q.add_assoc (bisectIter S a0 b0 k).2 (-(bisectIter S a0 b0 k).2),
              Q.add_neg_cancel, Q.zero_add]; rfl
      change ((bisectIter S a0 b0 (k + 1)).2 - (bisectIter S a0 b0 (k + 1)).1) * (pow2Q k * 2) = b0 - a0
      rw [Q.mul_comm (pow2Q k) 2, ← Q.mul_assoc, hstep, ih]
  have hpow2_ge : ∀ n, Q.ofNat (n + 1) ≤ pow2Q n := by
    intro n
    induction n with
    | zero => exact Q.le_refl 1
    | succ k ih =>
      have h1 := Q.mul_le_mul_of_nonneg_right ih Q.two_pos.1
      have h2 : Q.ofNat (k + 1 + 1) ≤ Q.ofNat (k + 1) * 2 := by
        change QRaw.le ⟨((k + 1 + 1 : Nat) : Int), 0⟩ (QRaw.mul ⟨((k + 1 : Nat) : Int), 0⟩ ⟨2, 0⟩)
        simp [QRaw.le, QRaw.mul]; omega
      exact Q.le_trans h2 h1
  have hcauchy : IsCauchyQ (fun n => (bisectIter S a0 b0 n).1) := fun ε hε => by
    let ⟨N, hN⟩ := Q.archimedean ((b0 - a0) / ε)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hlenN : (bisectIter S a0 b0 N).2 - (bisectIter S a0 b0 N).1 < ε := by
      have h1 : (bisectIter S a0 b0 N).2 - (bisectIter S a0 b0 N).1 = (b0 - a0) / pow2Q N := by
        have := congrArg (· * Q.inv (pow2Q N)) (hlen N)
        rw [Q.mul_assoc, Q.mul_inv_cancel (Ne.symm (hpow2_pos N).2), Q.mul_one] at this
        exact this
      rw [h1]
      have hlt : Q.ofNat N < pow2Q N := by
        have hlt1 : Q.ofNat N < Q.ofNat (N + 1) := by
          constructor
          · change QRaw.le ⟨(N : Int), 0⟩ ⟨((N + 1 : Nat) : Int), 0⟩; simp [QRaw.le]; omega
          · intro heq; have h' : QRaw.equiv _ _ := Quotient.exact heq; simp [QRaw.equiv] at h'; omega
        exact Q.lt_of_lt_of_le hlt1 (hpow2_ge N)
      have h2 : (b0 - a0) / ε < pow2Q N := Q.lt_of_le_of_lt hN hlt
      have h3 := Q.mul_lt_mul_of_pos_left h2 hε
      rw [Q.div_mul_cancel (Ne.symm hε.2)] at h3
      have h4 := Q.mul_lt_mul_of_pos_left h3 (Q.inv_pos (hpow2_pos N))
      have hL : Q.inv (pow2Q N) * (b0 - a0) = (b0 - a0) / pow2Q N := Q.mul_comm _ _
      have hR : Q.inv (pow2Q N) * (ε * pow2Q N) = ε := by
        rw [Q.mul_comm ε, ← Q.mul_assoc, Q.mul_comm (Q.inv _),
            Q.mul_inv_cancel (Ne.symm (hpow2_pos N).2), Q.one_mul]
      rw [hL, hR] at h4; exact h4
    have hm1 := (hmono_le hm).1
    have hn1 := (hmono_le hn).1
    have hm2 := Q.le_trans (hinv m).2.2 (hmono_le hm).2
    have hn2 := Q.le_trans (hinv n).2.2 (hmono_le hn).2
    have habs : Q.abs ((bisectIter S a0 b0 m).1 - (bisectIter S a0 b0 n).1) ≤
                (bisectIter S a0 b0 N).2 - (bisectIter S a0 b0 N).1 := by
      rw [Q.abs_le]
      constructor
      · have h1 := Q.add_le_add hm1 (Q.neg_le_neg hn2)
        have hL : (bisectIter S a0 b0 N).1 + -(bisectIter S a0 b0 N).2 =
                  -((bisectIter S a0 b0 N).2 - (bisectIter S a0 b0 N).1) := by
          rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
        rw [hL] at h1; exact h1
      · exact Q.add_le_add hm2 (Q.neg_le_neg hn1)
    exact Q.lt_of_le_of_lt habs hlenN
  let sRaw : RRaw := ⟨fun n => (bisectIter S a0 b0 n).1, hcauchy⟩
  let s : Real := Quotient.mk RRaw.setoid sRaw
  have hb_close : ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ n, N ≤ n →
      (bisectIter S a0 b0 n).2 - (bisectIter S a0 b0 n).1 < ε := fun ε hε => by
    let ⟨M, hM⟩ := Q.archimedean ((b0 - a0) / ε)
    refine ⟨M, fun n hn => ?_⟩
    have h1 : (bisectIter S a0 b0 n).2 - (bisectIter S a0 b0 n).1 = (b0 - a0) / pow2Q n := by
      have := congrArg (· * Q.inv (pow2Q n)) (hlen n)
      rw [Q.mul_assoc, Q.mul_inv_cancel (Ne.symm (hpow2_pos n).2), Q.mul_one] at this; exact this
    rw [h1]
    have hlt1 : Q.ofNat M < pow2Q n := by
      have hMn : Q.ofNat M < Q.ofNat (n + 1) := by
        constructor
        · change QRaw.le ⟨(M : Int), 0⟩ ⟨((n + 1 : Nat) : Int), 0⟩; simp [QRaw.le]; omega
        · intro heq; have h' : QRaw.equiv _ _ := Quotient.exact heq; simp [QRaw.equiv] at h'; omega
      exact Q.lt_of_lt_of_le hMn (hpow2_ge n)
    have h2 := Q.lt_of_le_of_lt hM hlt1
    have h3 := Q.mul_lt_mul_of_pos_left h2 hε
    rw [Q.div_mul_cancel (Ne.symm hε.2)] at h3
    have h4 := Q.mul_lt_mul_of_pos_left h3 (Q.inv_pos (hpow2_pos n))
    have hL : Q.inv (pow2Q n) * (b0 - a0) = (b0 - a0) / pow2Q n := Q.mul_comm _ _
    have hR : Q.inv (pow2Q n) * (ε * pow2Q n) = ε := by
      rw [Q.mul_comm ε, ← Q.mul_assoc, Q.mul_comm (Q.inv _),
          Q.mul_inv_cancel (Ne.symm (hpow2_pos n).2), Q.one_mul]
    rw [hL, hR] at h4; exact h4
  have hinvR_lem : ∀ m : Nat, Real.ofQ (Q.invNatSucc m) = (1 : Real) / ((m + 1 : Nat) : Real) := by
    intro m
    have hne : ((m + 1 : Nat) : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (Nat.succ_pos m)).2
    have hmul : Real.ofQ (Q.invNatSucc m) * ((m + 1 : Nat) : Real) = 1 := by
      change Real.ofQ (Q.invNatSucc m) * Real.ofQ (Q.ofNat (m + 1)) = Real.ofQ 1
      rw [← Real.ofQ_mul]; congr 1
      apply Quotient.sound
      change QRaw.equiv (QRaw.mul ⟨1, m⟩ ⟨((m + 1 : Nat) : Int), 0⟩) ⟨1, 0⟩
      unfold QRaw.equiv QRaw.mul; simp
    have h2 := congrArg (· * Real.inv ((m + 1 : Nat) : Real)) hmul
    rw [Real.mul_assoc, Real.mul_inv_cancel hne, Real.mul_one] at h2
    exact h2
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    have hxle : ∀ n, x ≤ Real.ofQ (bisectIter S a0 b0 n).2 := fun n => (hinv n).2.1 x hx
    exact Classical.byContradiction fun hnot => by
      have hsx : s < x := by grind
      have hdiff : 0 < x - s := by grind
      have hs_ge_a : ∀ n, Real.ofQ (bisectIter S a0 b0 n).1 ≤ s := fun n ε hε =>
        ⟨n, fun k hk => by
          have h1 := (hmono_le hk).1
          have h2 := Q.add_le_add_right hε.1 (bisectIter S a0 b0 k).1; rw [Q.zero_add, Q.add_comm] at h2
          exact Q.le_trans h1 h2⟩
      let ⟨m, hm⟩ := Real.exists_inv_nat_lt hdiff
      let ⟨N, hN⟩ := hb_close (Q.invNatSucc m) (Q.invNatSucc_pos m)
      have h1 := hN N (Nat.le_refl N)
      have hdiff2 : Real.ofQ (bisectIter S a0 b0 N).2 - Real.ofQ (bisectIter S a0 b0 N).1 < x - s := by
        have hltR : Real.ofQ ((bisectIter S a0 b0 N).2 - (bisectIter S a0 b0 N).1) < Real.ofQ (Q.invNatSucc m) :=
          Real.ofQ_lt_iff.mpr h1
        rw [hinvR_lem m] at hltR
        have hsubR : Real.ofQ ((bisectIter S a0 b0 N).2 - (bisectIter S a0 b0 N).1) =
                     Real.ofQ (bisectIter S a0 b0 N).2 - Real.ofQ (bisectIter S a0 b0 N).1 := by
          rw [Q.sub_eq_add_neg, Real.ofQ_add, Real.ofQ_neg]; rfl
        rw [hsubR] at hltR
        exact Real.lt_iff_not_le.mpr (fun hge => Real.lt_iff_not_le.mp hm (Real.le_trans hge hltR.1))
      have haN := hs_ge_a N
      have hbN := hxle N
      grind
  · intro u hu
    have hau : ∀ n, Real.ofQ (bisectIter S a0 b0 n).1 ≤ u := fun n =>
      Classical.byContradiction fun hnot =>
        (hinv n).1 fun x hx => Real.le_trans (hu x hx) (by grind)
    exact Classical.byContradiction fun hnot => by
      have hus : u < s := by grind
      have hdiff : 0 < s - u := by grind
      let ⟨m, hm⟩ := Real.exists_inv_nat_lt hdiff
      let ⟨N, hN⟩ := hcauchy (Q.invNatSucc m) (Q.invNatSucc_pos m)
      have hs_le : s ≤ Real.ofQ (bisectIter S a0 b0 N).1 + Real.ofQ (Q.invNatSucc m) := by
        intro ε hε
        refine ⟨N, fun k hk => ?_⟩
        have h1 := (Q.abs_lt.mp (hN k N hk (Nat.le_refl N))).2
        have h2 := Q.add_le_add_right h1.1 ((bisectIter S a0 b0 N).1)
        have hL : ((bisectIter S a0 b0 k).1 - (bisectIter S a0 b0 N).1) + (bisectIter S a0 b0 N).1 =
                  (bisectIter S a0 b0 k).1 := by
          rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
        rw [hL, Q.add_comm (Q.invNatSucc m)] at h2
        have h3 := Q.add_le_add_right hε.1 ((bisectIter S a0 b0 N).1 + Q.invNatSucc m)
        rw [Q.zero_add, Q.add_comm ε] at h3
        change (bisectIter S a0 b0 k).1 ≤ ((bisectIter S a0 b0 N).1 + Q.invNatSucc m) + ε
        exact Q.le_trans h2 h3
      rw [hinvR_lem m] at hs_le
      have haN := hau N
      grind

noncomputable def Real.sSup (S : Real → Prop) : Real :=
  @dite _ ((∃ x, S x) ∧ (∃ M, IsUpperBound S M)) (Classical.propDecidable _)
    (fun h => Classical.choose (Real.exists_sSup S h.1 h.2)) (fun _ => 0)

theorem Real.le_sSup {S : Real → Prop} (hbdd : ∃ M, IsUpperBound S M) {x : Real} (hx : S x) :
    x ≤ Real.sSup S := by
  unfold Real.sSup
  have h : (∃ y, S y) ∧ (∃ M, IsUpperBound S M) := ⟨⟨x, hx⟩, hbdd⟩
  simp only [h]
  exact (Classical.choose_spec (Real.exists_sSup S h.1 h.2)).1 x hx

theorem Real.sSup_le {S : Real → Prop} (hne : ∃ x, S x) {M : Real} (hM : IsUpperBound S M) :
    Real.sSup S ≤ M := by
  unfold Real.sSup
  have h : (∃ y, S y) ∧ (∃ B, IsUpperBound S B) := ⟨hne, ⟨M, hM⟩⟩
  simp only [h]
  exact (Classical.choose_spec (Real.exists_sSup S h.1 h.2)).2 M hM

/-! ============================================================================
    SECTION 1C: LIMITS, SERIES, MONOTONE CONVERGENCE, FUBINI, REARRANGEMENT
    ============================================================================ -/

def TendsTo (u : Nat → Real) (L : Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → Real.abs (u n - L) ≤ ε

def IsCauchyR (u : Nat → Real) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → Real.abs (u m - u n) ≤ ε

theorem TendsTo.unique {u : Nat → Real} {L1 L2 : Real} (h1 : TendsTo u L1) (h2 : TendsTo u L2) :
    L1 = L2 := by
  exact Classical.byContradiction fun hne => by
    have hd : 0 < Real.abs (L1 - L2) := by
      have hnn := Real.abs_nonneg (L1 - L2)
      refine ⟨hnn, fun hz => hne ?_⟩
      have h0 := Real.abs_eq_zero.mp hz.symm
      grind
    have hε : 0 < Real.abs (L1 - L2) / 3 := Real.div_pos hd (by grind)
    let ⟨N1, hN1⟩ := h1 _ hε
    let ⟨N2, hN2⟩ := h2 _ hε
    let N := Nat.max N1 N2
    have ha := hN1 N (Nat.le_max_left _ _)
    have hb := hN2 N (Nat.le_max_right _ _)
    have htri : Real.abs (L1 - L2) ≤ Real.abs (u N - L1) + Real.abs (u N - L2) := by
      have heq : L1 - L2 = -(u N - L1) + (u N - L2) := by grind
      rw [heq]; have := Real.abs_add_le (-(u N - L1)) (u N - L2); rw [Real.abs_neg] at this; exact this
    have h3 : (3 : Real) * (Real.abs (L1 - L2) / 3) = Real.abs (L1 - L2) :=
      Real.mul_div_cancel (by grind)
    grind

theorem TendsTo.of_monotone_bounded {u : Nat → Real}
    (hmono : ∀ n, u n ≤ u (n + 1)) (hbdd : ∃ M, ∀ n, u n ≤ M) :
    TendsTo u (Real.sSup (fun x => ∃ n, u n = x)) := by
  have hmono_le : ∀ {m n}, m ≤ n → u m ≤ u n := by
    intro m n h; induction h with
    | refl => exact Real.le_refl _
    | step _ ih => exact Real.le_trans ih (hmono _)
  let S := fun x => ∃ n, u n = x
  have hbddS : ∃ M, IsUpperBound S M :=
    let ⟨M, hM⟩ := hbdd; ⟨M, fun x ⟨n, hn⟩ => hn ▸ hM n⟩
  have hneS : ∃ x, S x := ⟨u 0, 0, rfl⟩
  let L := Real.sSup S
  intro ε hε
  have hnot : ¬IsUpperBound S (L - ε) := fun hub => by
    have := Real.sSup_le hneS hub; grind
  have hex : ∃ N, L - ε < u N := Classical.byContradiction fun h => hnot fun x ⟨n, hn⟩ =>
    Classical.byContradiction fun hlt => h ⟨n, by rw [hn]; grind⟩
  let ⟨N, hN⟩ := hex
  refine ⟨N, fun n hn => ?_⟩
  have hle : u n ≤ L := Real.le_sSup hbddS ⟨n, rfl⟩
  have hge : L - ε ≤ u n := Real.le_trans hN.1 (hmono_le hn)
  rw [Real.abs_le]; grind

theorem IsCauchyR.converges {u : Nat → Real} (hu : IsCauchyR u) : ∃ L, TendsTo u L := by
  -- Boundedness of Cauchy sequence
  have hbdd : ∃ B, ∀ n, Real.abs (u n) ≤ B := by
    let ⟨N, hN⟩ := hu 1 Real.zero_lt_one
    suffices ∀ k : Nat, ∃ B, 0 ≤ B ∧ ∀ n < k, Real.abs (u n) ≤ B by
      let ⟨B0, hB0nn, hB0⟩ := this N
      refine ⟨B0 + Real.abs (u N) + 1, fun n => ?_⟩
      by_cases hn : n < N
      · have h1 := hB0 n hn; have h2 := Real.abs_nonneg (u N); grind
      · have hd := hN n N (by omega) (Nat.le_refl N)
        have htri : Real.abs (u n) ≤ Real.abs (u n - u N) + Real.abs (u N) := by
          have : u n = (u n - u N) + u N := by grind
          conv => lhs; rw [this]
          exact Real.abs_add_le _ _
        grind
    intro k
    induction k with
    | zero => exact ⟨0, Real.le_refl 0, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ k ih =>
      let ⟨B, hBnn, hB⟩ := ih
      refine ⟨B + Real.abs (u k), by have := Real.abs_nonneg (u k); grind, fun n hn => ?_⟩
      by_cases hlt : n < k
      · have h1 := hB n hlt; have h2 := Real.abs_nonneg (u k); grind
      · have heq : n = k := by omega
        rw [heq]; grind
  let ⟨B, hB⟩ := hbdd
  -- Use liminf: L = sSup { y | ∃ N, ∀ n ≥ N, y ≤ u n }
  let S := fun y : Real => ∃ N : Nat, ∀ n, N ≤ n → y ≤ u n
  have hne : ∃ y, S y := ⟨-B, 0, fun n _ => (Real.abs_le.mp (hB n)).1⟩
  have hbddS : ∃ M, IsUpperBound S M := ⟨B, fun y ⟨N, hN⟩ =>
    Real.le_trans (hN N (Nat.le_refl N)) (Real.abs_le.mp (hB N)).2⟩
  let L := Real.sSup S
  refine ⟨L, fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := Real.div_pos hε (by grind)
  let ⟨N, hN⟩ := hu (ε / 2) hε2
  refine ⟨N, fun n hn => ?_⟩
  -- u n - ε/2 ∈ S so u n - ε/2 ≤ L
  have h1 : u n - ε / 2 ≤ L := Real.le_sSup hbddS ⟨N, fun k hk => by
    have hd := (Real.abs_le.mp (hN k n hk hn)).1; grind⟩
  -- L ≤ u n + ε/2 since u n + ε/2 is an upper bound of S
  have h2 : L ≤ u n + ε / 2 := Real.sSup_le hne fun y ⟨M, hM⟩ => by
    let k := Nat.max N M
    have hyk := hM k (Nat.le_max_right _ _)
    have hkn := (Real.abs_le.mp (hN k n (Nat.le_max_left _ _) hn)).2
    grind
  have hhalf : ε / 2 + ε / 2 = ε := by
    have : (2 : Real) * (ε / 2) = ε := Real.mul_div_cancel (by grind)
    grind
  rw [Real.abs_le]; grind

theorem TendsTo.add {u v : Nat → Real} {L1 L2 : Real}
    (hu : TendsTo u L1) (hv : TendsTo v L2) : TendsTo (fun n => u n + v n) (L1 + L2) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := Real.div_pos hε (by grind)
  let ⟨N1, hN1⟩ := hu _ hε2
  let ⟨N2, hN2⟩ := hv _ hε2
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : (u n + v n) - (L1 + L2) = (u n - L1) + (v n - L2) := by grind
  rw [hsp]
  have htri := Real.abs_add_le (u n - L1) (v n - L2)
  have hhalf : ε / 2 + ε / 2 = ε := by
    have : (2 : Real) * (ε / 2) = ε := Real.mul_div_cancel (by grind); grind
  grind

theorem TendsTo.smul {u : Nat → Real} {L : Real} (c : Real) (hu : TendsTo u L) :
    TendsTo (fun n => c * u n) (c * L) := by
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hc]; simp only [Real.zero_mul]; have : (0 : Real) - 0 = 0 := by grind
    rw [this, Real.abs_zero]; exact hε.1
  · have hcpos : 0 < Real.abs c := ⟨Real.abs_nonneg c, fun h => hc (Real.abs_eq_zero.mp h.symm)⟩
    let ⟨N, hN⟩ := hu (ε / Real.abs c) (Real.div_pos hε hcpos)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have hsp : c * u n - c * L = c * (u n - L) := by grind
    rw [hsp, Real.abs_mul]
    have h2 := Real.mul_le_mul_of_nonneg_left h1 hcpos.1
    rw [Real.mul_div_cancel (Ne.symm hcpos.2)] at h2; exact h2

theorem TendsTo.le_of_le {u v : Nat → Real} {L1 L2 : Real}
    (hu : TendsTo u L1) (hv : TendsTo v L2) (h : ∀ n, u n ≤ v n) : L1 ≤ L2 := by
  exact Classical.byContradiction fun hnot => by
    have hd : 0 < L1 - L2 := by grind
    have hε : 0 < (L1 - L2) / 3 := Real.div_pos hd (by grind)
    let ⟨N1, hN1⟩ := hu _ hε
    let ⟨N2, hN2⟩ := hv _ hε
    let N := Nat.max N1 N2
    have ha := (Real.abs_le.mp (hN1 N (Nat.le_max_left _ _))).1
    have hb := (Real.abs_le.mp (hN2 N (Nat.le_max_right _ _))).2
    have hN := h N
    have h3 : (3 : Real) * ((L1 - L2) / 3) = L1 - L2 := Real.mul_div_cancel (by grind)
    grind

theorem TendsTo.const (c : Real) : TendsTo (fun _ => c) c := fun ε hε =>
  ⟨0, fun _ _ => by dsimp only; have h0 : c - c = 0 := by grind
                    rw [h0, Real.abs_zero]; exact hε.1⟩

-- Finite sums and infinite series
def finSum : Nat → (Nat → Real) → Real
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_add (n : Nat) (f g : Nat → Real) :
    finSum n (fun k => f k + g k) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, Real.add_zero]
  | succ k ih => simp only [finSum, ih]; grind

theorem finSum_smul (n : Nat) (c : Real) (f : Nat → Real) :
    finSum n (fun k => c * f k) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]; grind
  | succ k ih => simp only [finSum, ih]; grind

theorem finSum_nonneg (n : Nat) {f : Nat → Real} (hf : ∀ k < n, 0 ≤ f k) : 0 ≤ finSum n f := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have h2 := hf k (Nat.lt_succ_self k)
    grind

theorem finSum_le_finSum (n : Nat) {f g : Nat → Real} (h : ∀ k < n, f k ≤ g k) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h k (Nat.lt_succ_self k)
    grind

theorem abs_finSum_le (n : Nat) (f : Nat → Real) :
    Real.abs (finSum n f) ≤ finSum n (fun k => Real.abs (f k)) := by
  induction n with
  | zero => simp [finSum, Real.abs_zero]
  | succ k ih =>
    simp only [finSum]
    have htri := Real.abs_add_le (finSum k f) (f k)
    grind

theorem finSum_mono {f : Nat → Real} (hf : ∀ k, 0 ≤ f k) {m n : Nat} (h : m ≤ n) :
    finSum m f ≤ finSum n f := by
  induction h with
  | refl => exact Real.le_refl _
  | @step k _ ih => simp only [finSum]; have := hf k; grind

theorem finSum_congr {n : Nat} {f g : Nat → Real} (h : ∀ k < n, f k = g k) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : Real)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, Real.add_zero]

theorem finSum_single {n m : Nat} (hm : m < n) (v : Real) :
    finSum n (fun k => if k = m then v else 0) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [finSum]
    by_cases hkm : k = m
    · rw [hkm]
      have h0 : finSum m (fun j => if j = m then v else 0) = 0 :=
        Eq.trans (finSum_congr (fun j hj => by
          have hne : j ≠ m := by omega
          simp [hne])) (finSum_zero m)
      rw [h0]; simp [Real.zero_add]
    · have hlt : m < k := by omega
      simp [hkm, ih hlt, Real.add_zero]

theorem finSum_swap (m n : Nat) (f : Nat → Nat → Real) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ k ih =>
    simp only [finSum, ih]
    rw [← finSum_add]

def HasSum (f : Nat → Real) (s : Real) : Prop :=
  TendsTo (fun n => finSum n f) s

def Summable (f : Nat → Real) : Prop := ∃ s, HasSum f s

noncomputable def tsum (f : Nat → Real) : Real :=
  @dite _ (Summable f) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

theorem HasSum.tsum_eq {f : Nat → Real} {s : Real} (h : HasSum f s) : tsum f = s := by
  unfold tsum
  have hs : Summable f := ⟨s, h⟩
  simp only [hs]
  exact TendsTo.unique (Classical.choose_spec hs) h

theorem Summable.hasSum {f : Nat → Real} (h : Summable f) : HasSum f (tsum f) := by
  unfold tsum; simp only [h]; exact Classical.choose_spec h

theorem Summable.of_nonneg_bounded {f : Nat → Real}
    (hf : ∀ n, 0 ≤ f n) (hbdd : ∃ M, ∀ n, finSum n f ≤ M) : Summable f :=
  ⟨Real.sSup (fun x => ∃ n, finSum n f = x),
   TendsTo.of_monotone_bounded (fun n => by simp only [finSum]; have := hf n; grind) hbdd⟩

theorem finSum_le_tsum {f : Nat → Real} (hf : ∀ n, 0 ≤ f n) (hs : Summable f) (n : Nat) :
    finSum n f ≤ tsum f := by
  have hhas := hs.hasSum
  have hshift : TendsTo (fun k => finSum (k + n) f) (tsum f) := fun ε hε =>
    let ⟨N, hN⟩ := hhas ε hε
    ⟨N, fun k hk => hN (k + n) (by omega)⟩
  exact TendsTo.le_of_le (TendsTo.const (finSum n f)) hshift
    (fun k => finSum_mono hf (by omega))

theorem tsum_le_of_finSum_le {f : Nat → Real} (hs : Summable f) {M : Real}
    (hM : ∀ n, finSum n f ≤ M) : tsum f ≤ M :=
  TendsTo.le_of_le hs.hasSum (TendsTo.const M) hM

theorem tsum_nonneg {f : Nat → Real} (hf : ∀ n, 0 ≤ f n) (hs : Summable f) : 0 ≤ tsum f :=
  Real.le_trans (Real.le_refl 0) (finSum_le_tsum hf hs 0)

theorem finSum_sub_finSum {f : Nat → Real} {m n : Nat} (h : m ≤ n) :
    Real.abs (finSum n f - finSum m f) ≤ finSum n (fun k => Real.abs (f k)) - finSum m (fun k => Real.abs (f k)) := by
  induction h with
  | refl =>
    have h1 : finSum m f - finSum m f = 0 := by grind
    have h2 : finSum m (fun k => Real.abs (f k)) - finSum m (fun k => Real.abs (f k)) = 0 := by grind
    rw [h1, h2, Real.abs_zero]; exact Real.le_refl 0
  | @step k hk ih =>
    simp only [finSum]
    have hsp : finSum k f + f k - finSum m f = (finSum k f - finSum m f) + f k := by grind
    rw [hsp]
    have htri := Real.abs_add_le (finSum k f - finSum m f) (f k)
    grind

theorem Summable.of_abs_le {f g : Nat → Real} (h : ∀ n, Real.abs (f n) ≤ g n) (hg : Summable g) :
    Summable f := by
  have hcauchy : IsCauchyR (fun n => finSum n f) := fun ε hε => by
    have hε2 : 0 < ε / 2 := Real.div_pos hε (by grind)
    let ⟨N, hN⟩ := hg.hasSum _ hε2
    refine ⟨N, fun m n hm hn => ?_⟩
    have hgm : Real.abs (finSum m g - tsum g) ≤ ε / 2 := hN m hm
    have hgn : Real.abs (finSum n g - tsum g) ≤ ε / 2 := hN n hn
    have hgdiff : Real.abs (finSum m g - finSum n g) ≤ ε := by
      have hsp : finSum m g - finSum n g = (finSum m g - tsum g) + -(finSum n g - tsum g) := by grind
      rw [hsp]
      have htri := Real.abs_add_le (finSum m g - tsum g) (-(finSum n g - tsum g))
      rw [Real.abs_neg] at htri
      have hhalf : ε / 2 + ε / 2 = ε := by
        have : (2 : Real) * (ε / 2) = ε := Real.mul_div_cancel (by grind); grind
      grind
    have hle_diff : ∀ {a b : Nat}, a ≤ b →
        Real.abs (finSum b f - finSum a f) ≤ finSum b g - finSum a g := by
      intro a b hab
      have h1 := finSum_sub_finSum (f := f) hab
      have h2 : finSum b (fun k => Real.abs (f k)) - finSum a (fun k => Real.abs (f k)) ≤
                finSum b g - finSum a g := by
        clear h1
        induction hab with
        | refl => grind
        | @step k hka ih =>
          simp only [finSum]
          have hk := h k
          grind
      exact Real.le_trans h1 h2
    by_cases hmn : m ≤ n
    · have h1 := hle_diff hmn
      have h2 : Real.abs (finSum m f - finSum n f) = Real.abs (finSum n f - finSum m f) := by
        have : finSum m f - finSum n f = -(finSum n f - finSum m f) := by grind
        rw [this, Real.abs_neg]
      rw [h2]
      have h3 : finSum n g - finSum m g ≤ Real.abs (finSum m g - finSum n g) := by
        have : finSum n g - finSum m g = -(finSum m g - finSum n g) := by grind
        rw [this, ← Real.abs_neg]; exact Real.le_abs_self _
      exact Real.le_trans h1 (Real.le_trans h3 hgdiff)
    · have hnm : n ≤ m := by omega
      have h1 := hle_diff hnm
      have h3 : finSum m g - finSum n g ≤ Real.abs (finSum m g - finSum n g) := Real.le_abs_self _
      exact Real.le_trans h1 (Real.le_trans h3 hgdiff)
  exact hcauchy.converges

theorem Summable.of_nonneg_le {f g : Nat → Real}
    (hf : ∀ n, 0 ≤ f n) (h : ∀ n, f n ≤ g n) (hg : Summable g) : Summable f :=
  Summable.of_abs_le (fun n => by rw [Real.abs_of_nonneg (hf n)]; exact h n) hg

theorem HasSum.add {f g : Nat → Real} {s1 s2 : Real} (hf : HasSum f s1) (hg : HasSum g s2) :
    HasSum (fun n => f n + g n) (s1 + s2) := by
  have h := TendsTo.add hf hg
  intro ε hε
  let ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  dsimp only; rw [finSum_add]; exact hN n hn

theorem HasSum.smul {f : Nat → Real} {s : Real} (c : Real) (hf : HasSum f s) :
    HasSum (fun n => c * f n) (c * s) := by
  have h := TendsTo.smul c hf
  intro ε hε
  let ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  dsimp only; rw [finSum_smul]; exact hN n hn

theorem Summable.add {f g : Nat → Real} (hf : Summable f) (hg : Summable g) :
    Summable (fun n => f n + g n) := ⟨tsum f + tsum g, hf.hasSum.add hg.hasSum⟩

theorem Summable.smul {f : Nat → Real} (c : Real) (hf : Summable f) :
    Summable (fun n => c * f n) := ⟨c * tsum f, hf.hasSum.smul c⟩

theorem tsum_add {f g : Nat → Real} (hf : Summable f) (hg : Summable g) :
    tsum (fun n => f n + g n) = tsum f + tsum g := (hf.hasSum.add hg.hasSum).tsum_eq

theorem tsum_smul {f : Nat → Real} (c : Real) (hf : Summable f) :
    tsum (fun n => c * f n) = c * tsum f := (hf.hasSum.smul c).tsum_eq

theorem tsum_le_tsum {f g : Nat → Real} (h : ∀ n, f n ≤ g n) (hf : Summable f) (hg : Summable g) :
    tsum f ≤ tsum g :=
  TendsTo.le_of_le hf.hasSum hg.hasSum (fun n => finSum_le_finSum n (fun k _ => h k))

theorem abs_tsum_le {f : Nat → Real} (hf : Summable (fun n => Real.abs (f n))) :
    Real.abs (tsum f) ≤ tsum (fun n => Real.abs (f n)) := by
  have hsf : Summable f := Summable.of_abs_le (fun n => Real.le_refl _) hf
  rw [Real.abs_le]
  constructor
  · have h1 := tsum_le_tsum (f := fun n => -Real.abs (f n)) (g := f)
      (fun n => (Real.abs_le.mp (Real.le_refl (Real.abs (f n)))).1)
      (by exact ⟨(-1) * tsum (fun n => Real.abs (f n)), fun ε hε =>
            let ⟨N, hN⟩ := (hf.hasSum.smul (-1)) ε hε
            ⟨N, fun n hn => by
              dsimp only
              have hcongr : finSum n (fun k => -Real.abs (f k)) = finSum n (fun k => (-1) * Real.abs (f k)) :=
                finSum_congr (fun k _ => by grind)
              rw [hcongr]; exact hN n hn⟩⟩) hsf
    have hneg : tsum (fun n => -Real.abs (f n)) = -tsum (fun n => Real.abs (f n)) := by
      have hhas : HasSum (fun n => -Real.abs (f n)) (-tsum (fun n => Real.abs (f n))) := by
        intro ε hε
        let ⟨N, hN⟩ := (hf.hasSum.smul (-1)) ε hε
        refine ⟨N, fun n hn => ?_⟩
        dsimp only
        have hcongr : finSum n (fun k => -Real.abs (f k)) = finSum n (fun k => (-1) * Real.abs (f k)) :=
          finSum_congr (fun k _ => by grind)
        have hmul : (-1 : Real) * tsum (fun n => Real.abs (f n)) = -tsum (fun n => Real.abs (f n)) := by grind
        rw [hcongr, ← hmul]; exact hN n hn
      exact hhas.tsum_eq
    rw [hneg] at h1; exact h1
  · exact tsum_le_tsum (fun n => Real.le_abs_self (f n)) hsf hf

theorem HasSum.of_finite_support {f : Nat → Real} (N : Nat) (h : ∀ n, N ≤ n → f n = 0) :
    HasSum f (finSum N f) := fun ε hε => by
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  have heq : finSum n f = finSum N f := by
    induction hn with
    | refl => rfl
    | @step k hk ih => simp only [finSum, h k hk, Real.add_zero, ih]
  rw [heq]; have : finSum N f - finSum N f = 0 := by grind
  rw [this, Real.abs_zero]; exact hε.1

/-! ============================================================================
    SECTION 2: EXP, LOG, RPOW, YOUNG, HOLDER, AND MINKOWSKI INEQUALITIES
    ============================================================================ -/

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem Real.pow_nonneg {x : Real} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact Real.zero_lt_one.1
  | succ k ih => exact Real.mul_nonneg ih hx

theorem Real.pow_pos {x : Real} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact Real.zero_lt_one
  | succ k ih => exact Real.mul_pos ih hx

theorem Real.abs_pow (x : Real) (n : Nat) : Real.abs (x ^ n) = Real.abs x ^ n := by
  induction n with
  | zero => exact Real.abs_of_nonneg Real.zero_lt_one.1
  | succ k ih =>
    change Real.abs (x ^ k * x) = Real.abs x ^ k * Real.abs x
    rw [Real.abs_mul, ih]

theorem Real.pow_add (x : Real) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => change x ^ m = x ^ m * 1; grind
  | succ k ih =>
    change x ^ (m + k) * x = x ^ m * (x ^ k * x)
    rw [ih]; grind

theorem Real.pow_le_pow_left {x y : Real} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact Real.le_refl 1
  | succ k ih =>
    change x ^ k * x ≤ y ^ k * y
    have hy : 0 ≤ y := Real.le_trans hx hxy
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_right ih hx)
                        (Real.mul_le_mul_of_nonneg_left hxy (Real.pow_nonneg hy k))

theorem Real.natCast_mul (m n : Nat) : ((m * n : Nat) : Real) = (m : Real) * (n : Real) := by
  induction n with
  | zero => simp; change (0 : Real) = (m : Real) * 0; grind
  | succ k ih =>
    rw [Nat.mul_succ, Real.natCast_succ]
    have hadd : ∀ a b : Nat, ((a + b : Nat) : Real) = (a : Real) + (b : Real) := by
      intro a b; induction b with
      | zero => simp; grind
      | succ j ihj => rw [Nat.add_succ, Real.natCast_succ, Real.natCast_succ, ihj]; grind
    rw [hadd, ih]; grind

theorem Real.natCast_add (m n : Nat) : ((m + n : Nat) : Real) = (m : Real) + (n : Real) := by
  induction n with
  | zero => simp; grind
  | succ k ih => rw [Nat.add_succ, Real.natCast_succ, Real.natCast_succ, ih]; grind

-- Geometric series sum of (1/2)^n is bounded by 2
theorem finSum_half_pow_le (n : Nat) : finSum n (fun k => ((1 : Real) / 2) ^ k) ≤ 2 := by
  suffices ∀ m, finSum m (fun k => ((1 : Real) / 2) ^ k) + ((1 : Real) / 2) ^ m * 2 = 2 by
    have h1 := this n
    have hnn : 0 ≤ ((1 : Real) / 2) ^ n * 2 :=
      Real.mul_nonneg (Real.pow_nonneg (Real.div_pos Real.zero_lt_one (by grind)).1 n) (by grind)
    grind
  intro m
  induction m with
  | zero => simp [finSum]; change (0 : Real) + 1 * 2 = 2; grind
  | succ k ih =>
    simp only [finSum]
    have hhalf : ((1 : Real) / 2) ^ (k + 1) * 2 = ((1 : Real) / 2) ^ k := by
      change (((1 : Real) / 2) ^ k * ((1 : Real) / 2)) * 2 = ((1 : Real) / 2) ^ k
      rw [Real.mul_assoc, Real.div_mul_cancel (by grind), Real.mul_one]
    have h2 : ((1 : Real) / 2) ^ k + ((1 : Real) / 2) ^ k = ((1 : Real) / 2) ^ k * 2 := by grind
    grind

theorem summable_half_pow : Summable (fun k => ((1 : Real) / 2) ^ k) :=
  Summable.of_nonneg_bounded
    (fun k => Real.pow_nonneg (Real.div_pos Real.zero_lt_one (by grind)).1 k)
    ⟨2, finSum_half_pow_le⟩

noncomputable def expTerm (x : Real) (n : Nat) : Real :=
  x ^ n / ((natFact n : Nat) : Real)

theorem expTerm_abs_summable (x : Real) : Summable (fun n => Real.abs (expTerm x n)) := by
  let ⟨M, hM⟩ := Real.archimedean (2 * Real.abs x)
  have hstep : ∀ n, M ≤ n → Real.abs (expTerm x (n + 1)) ≤ ((1 : Real) / 2) * Real.abs (expTerm x n) := by
    intro n hn
    unfold expTerm
    have hfn : (0 : Real) < ((natFact n : Nat) : Real) := Real.ofNat_pos (natFact_pos n)
    have hfn1 : ((natFact (n + 1) : Nat) : Real) = ((n + 1 : Nat) : Real) * ((natFact n : Nat) : Real) := by
      simp only [natFact]; exact Real.natCast_mul (n + 1) (natFact n)
    have hn1_pos : (0 : Real) < ((n + 1 : Nat) : Real) := Real.ofNat_pos (Nat.succ_pos n)
    have hfn1_pos : (0 : Real) < ((natFact (n + 1) : Nat) : Real) := Real.ofNat_pos (natFact_pos (n + 1))
    have h1 : Real.abs (x ^ (n + 1) / ((natFact (n + 1) : Nat) : Real)) =
              Real.abs x / ((n + 1 : Nat) : Real) * Real.abs (x ^ n / ((natFact n : Nat) : Real)) := by
      change Real.abs ((x ^ n * x) * Real.inv ((natFact (n + 1) : Nat) : Real)) =
             (Real.abs x * Real.inv ((n + 1 : Nat) : Real)) * Real.abs (x ^ n * Real.inv ((natFact n : Nat) : Real))
      rw [Real.abs_mul, Real.abs_mul, Real.abs_mul,
          Real.abs_of_nonneg (Real.inv_pos hfn1_pos).1,
          Real.abs_of_nonneg (Real.inv_pos hfn).1]
      have hinv : Real.inv ((natFact (n + 1) : Nat) : Real) =
                  Real.inv ((n + 1 : Nat) : Real) * Real.inv ((natFact n : Nat) : Real) := by
        have hmul : ((natFact (n + 1) : Nat) : Real) *
                    (Real.inv ((n + 1 : Nat) : Real) * Real.inv ((natFact n : Nat) : Real)) = 1 := by
          rw [hfn1]
          calc (((n + 1 : Nat) : Real) * ((natFact n : Nat) : Real)) *
                (Real.inv ((n + 1 : Nat) : Real) * Real.inv ((natFact n : Nat) : Real))
              = (((n + 1 : Nat) : Real) * Real.inv ((n + 1 : Nat) : Real)) *
                (((natFact n : Nat) : Real) * Real.inv ((natFact n : Nat) : Real)) := by grind
            _ = 1 * 1 := by rw [Real.mul_inv_cancel (Ne.symm hn1_pos.2),
                                 Real.mul_inv_cancel (Ne.symm hfn.2)]
            _ = 1 := Real.mul_one 1
        have h2 := congrArg (Real.inv ((natFact (n + 1) : Nat) : Real) * ·) hmul
        rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hfn1_pos.2), Real.one_mul, Real.mul_one] at h2
        exact h2.symm
      rw [hinv]; grind
    rw [h1]
    have hle : Real.abs x / ((n + 1 : Nat) : Real) ≤ (1 : Real) / 2 := by
      rw [Real.div_le_iff hn1_pos]
      have hMle : (M : Real) ≤ ((n + 1 : Nat) : Real) := Real.ofNat_le_ofNat (by omega)
      have h2 : Real.abs x ≤ ((n + 1 : Nat) : Real) / 2 := by
        rw [Real.le_div_iff (by grind)]; grind
      have hR : ((1 : Real) / 2) * ((n + 1 : Nat) : Real) = ((n + 1 : Nat) : Real) / 2 := by
        change (1 * Real.inv 2) * _ = _ * Real.inv 2; grind
      rw [hR]; exact h2
    exact Real.mul_le_mul_of_nonneg_right hle (Real.abs_nonneg _)
  have htail : ∀ k, Real.abs (expTerm x (M + k)) ≤ Real.abs (expTerm x M) * ((1 : Real) / 2) ^ k := by
    intro k
    induction k with
    | zero => simp; change Real.abs (expTerm x M) ≤ Real.abs (expTerm x M) * 1; grind
    | succ j ih =>
      have h1 := hstep (M + j) (by omega)
      have hhalf_pos : (0 : Real) < (1 : Real) / 2 := Real.div_pos Real.zero_lt_one (by grind)
      have h2 := Real.mul_le_mul_of_nonneg_left ih hhalf_pos.1
      have hR : ((1 : Real) / 2) * (Real.abs (expTerm x M) * ((1 : Real) / 2) ^ j) =
                Real.abs (expTerm x M) * ((1 : Real) / 2) ^ (j + 1) := by
        change ((1 : Real) / 2) * (Real.abs (expTerm x M) * ((1 : Real) / 2) ^ j) =
               Real.abs (expTerm x M) * (((1 : Real) / 2) ^ j * ((1 : Real) / 2))
        grind
      rw [hR] at h2
      exact Real.le_trans h1 h2
  -- Bound all partial sums
  refine Summable.of_nonneg_bounded (fun n => Real.abs_nonneg _)
    ⟨finSum M (fun n => Real.abs (expTerm x n)) + Real.abs (expTerm x M) * 2, fun n => ?_⟩
  by_cases hn : n ≤ M
  · have h1 := finSum_mono (fun k => Real.abs_nonneg (expTerm x k)) hn
    have h2 : 0 ≤ Real.abs (expTerm x M) * 2 := Real.mul_nonneg (Real.abs_nonneg _) (by grind)
    grind
  · have hge : M ≤ n := by omega
    have hsplit : ∀ k, finSum (M + k) (fun i => Real.abs (expTerm x i)) ≤
        finSum M (fun i => Real.abs (expTerm x i)) +
        Real.abs (expTerm x M) * finSum k (fun j => ((1 : Real) / 2) ^ j) := by
      intro k
      induction k with
      | zero => simp [finSum]; grind
      | succ j ih =>
        rw [Nat.add_succ]; simp only [finSum]
        have hj := htail j
        grind
    have heq : M + (n - M) = n := by omega
    rw [← heq]
    have h1 := hsplit (n - M)
    have h2 := Real.mul_le_mul_of_nonneg_left (finSum_half_pow_le (n - M)) (Real.abs_nonneg (expTerm x M))
    grind

theorem expTerm_summable (x : Real) : Summable (expTerm x) :=
  Summable.of_abs_le (fun _ => Real.le_refl _) (expTerm_abs_summable x)

noncomputable def Real.exp (x : Real) : Real := tsum (expTerm x)

theorem Real.exp_zero : Real.exp 0 = 1 := by
  unfold Real.exp
  have hhas : HasSum (expTerm 0) 1 := by
    have h1 : finSum 1 (expTerm 0) = 1 := by
      simp only [finSum, expTerm, natFact]
      have h0 : ((1 : Nat) : Real) = 1 := rfl
      change (0 : Real) + 1 / 1 = 1
      have : (1 : Real) / 1 = 1 := by
        have := Real.div_mul_cancel (a := (1 : Real)) (b := (1 : Real)) (Ne.symm Real.zero_lt_one.2)
        grind
      grind
    rw [← h1]
    exact HasSum.of_finite_support 1 fun n hn => by
      cases n with
      | zero => omega
      | succ k =>
        unfold expTerm
        change ((0 : Real) ^ k * 0) * Real.inv _ = 0
        grind
  exact hhas.tsum_eq

-- Binomial coefficient for Cauchy product of exp
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_eq_zero_of_lt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      have h1 : natChoose m j = 0 := ih (by omega)
      have h2 : natChoose m (j + 1) = 0 := ih (by omega)
      simp only [natChoose, h1, h2]

theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [natChoose, ih, natChoose_eq_zero_of_lt (Nat.lt_succ_self m)]

theorem natChoose_fact (n k : Nat) (hk : k ≤ n) :
    natChoose n k * (natFact k * natFact (n - k)) = natFact n := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    cases k with
    | zero => simp [natChoose, natFact]
    | succ j =>
      by_cases hjm : j = m
      · subst hjm
        have hsub : j + 1 - (j + 1) = 0 := by omega
        rw [hsub]
        simp [natChoose, natChoose_eq_zero_of_lt (Nat.lt_succ_self j), natChoose_self, natFact]
      · have hle1 : j ≤ m := by omega
        have hle2 : j + 1 ≤ m := by omega
        have ih1 := ih j hle1
        have ih2 := ih (j + 1) hle2
        have hsub1 : m + 1 - (j + 1) = m - j := by omega
        have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
        rw [hsub1]
        simp only [natChoose, Nat.add_mul]
        have ht1 : natChoose m j * (natFact (j + 1) * natFact (m - j)) = (j + 1) * natFact m := by
          calc natChoose m j * (natFact (j + 1) * natFact (m - j))
              = (j + 1) * (natChoose m j * (natFact j * natFact (m - j))) := by
                  simp only [natFact]; grind
            _ = (j + 1) * natFact m := by rw [ih1]
        have ht2 : natChoose m (j + 1) * (natFact (j + 1) * natFact (m - j)) = (m - j) * natFact m := by
          have hfmj : natFact (m - j) = (m - j) * natFact (m - (j + 1)) := by
            conv => lhs; rw [hsub2]
            simp only [natFact]
            rw [← hsub2]
          calc natChoose m (j + 1) * (natFact (j + 1) * natFact (m - j))
              = natChoose m (j + 1) * (natFact (j + 1) * ((m - j) * natFact (m - (j + 1)))) := by rw [hfmj]
            _ = (m - j) * (natChoose m (j + 1) * (natFact (j + 1) * natFact (m - (j + 1)))) := by
                  rw [Nat.mul_left_comm (natFact (j + 1)), Nat.mul_left_comm (natChoose m (j + 1))]
            _ = (m - j) * natFact m := by rw [ih2]
        rw [ht1, ht2, ← Nat.add_mul]
        have hsum : (j + 1) + (m - j) = m + 1 := by omega
        rw [hsum]; rfl

theorem expTerm_add (x y : Real) (n : Nat) :
    expTerm (x + y) n = finSum (n + 1) (fun k => expTerm x k * expTerm y (n - k)) := by
  induction n with
  | zero =>
    simp only [finSum, expTerm, natFact]
    have h1 : (1 : Real) / ((1 : Nat) : Real) = 1 := by
      change (1 : Real) * Real.inv 1 = 1
      rw [Real.mul_inv_cancel (Ne.symm Real.zero_lt_one.2)]
    change 1 / ((1 : Nat) : Real) = 0 + (1 / ((1 : Nat) : Real)) * (1 / ((1 : Nat) : Real))
    rw [h1]; grind
  | succ m ih =>
    -- Prove directly via binomial expansion multiplied by (m+1)!
    have hmul : ((natFact (m + 1) : Nat) : Real) * expTerm (x + y) (m + 1) =
                ((natFact (m + 1) : Nat) : Real) *
                finSum (m + 2) (fun k => expTerm x k * expTerm y (m + 1 - k)) := by
      have hfn : ((natFact (m + 1) : Nat) : Real) ≠ 0 :=
        Ne.symm (Real.ofNat_pos (natFact_pos (m + 1))).2
      have hL : ((natFact (m + 1) : Nat) : Real) * expTerm (x + y) (m + 1) = (x + y) ^ (m + 1) := by
        unfold expTerm; exact Real.mul_div_cancel hfn
      rw [hL, ← finSum_smul]
      -- Simplify each term in RHS to natChoose (m+1) k * x^k * y^(m+1-k)
      have hterm : ∀ k < m + 2, ((natFact (m + 1) : Nat) : Real) * (expTerm x k * expTerm y (m + 1 - k)) =
          ((natChoose (m + 1) k : Nat) : Real) * (x ^ k * y ^ (m + 1 - k)) := by
        intro k hk
        have hcf := natChoose_fact (m + 1) k (by omega)
        have hfk : ((natFact k : Nat) : Real) ≠ 0 := Ne.symm (Real.ofNat_pos (natFact_pos k)).2
        have hfnk : ((natFact (m + 1 - k) : Nat) : Real) ≠ 0 :=
          Ne.symm (Real.ofNat_pos (natFact_pos (m + 1 - k))).2
        have hcfR : ((natChoose (m + 1) k : Nat) : Real) *
            (((natFact k : Nat) : Real) * ((natFact (m + 1 - k) : Nat) : Real)) =
            ((natFact (m + 1) : Nat) : Real) := by
          rw [← Real.natCast_mul, ← Real.natCast_mul, hcf]
        rw [← hcfR]
        unfold expTerm
        change (((natChoose (m + 1) k : Nat) : Real) *
                (((natFact k : Nat) : Real) * ((natFact (m + 1 - k) : Nat) : Real))) *
               ((x ^ k * Real.inv ((natFact k : Nat) : Real)) *
                (y ^ (m + 1 - k) * Real.inv ((natFact (m + 1 - k) : Nat) : Real))) = _
        have h1 : ((natFact k : Nat) : Real) * Real.inv ((natFact k : Nat) : Real) = 1 :=
          Real.mul_inv_cancel hfk
        have h2 : ((natFact (m + 1 - k) : Nat) : Real) * Real.inv ((natFact (m + 1 - k) : Nat) : Real) = 1 :=
          Real.mul_inv_cancel hfnk
        calc _ = ((natChoose (m + 1) k : Nat) : Real) *
                 ((((natFact k : Nat) : Real) * Real.inv ((natFact k : Nat) : Real)) *
                  (((natFact (m + 1 - k) : Nat) : Real) * Real.inv ((natFact (m + 1 - k) : Nat) : Real))) *
                 (x ^ k * y ^ (m + 1 - k)) := by grind
          _ = _ := by rw [h1, h2]; grind
      rw [finSum_congr hterm]
      -- Now just standard binomial theorem!
      clear ih hterm
      suffices ∀ r : Nat, (x + y) ^ r =
          finSum (r + 1) (fun k => ((natChoose r k : Nat) : Real) * (x ^ k * y ^ (r - k))) from
        this (m + 1)
      intro r
      induction r with
      | zero => simp [finSum, natChoose]; change (1 : Real) = 0 + 1 * (1 * 1); grind
      | succ s ihs =>
        change (x + y) ^ s * (x + y) = _
        rw [ihs, Real.left_distrib]
        -- Shift first sum by 1, combine with second sum using Pascal's rule
        have hL1 : finSum (s + 1) (fun k => x * (((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s - k)))) =
            finSum (s + 2) (fun k => match k with
              | 0 => 0
              | j + 1 => ((natChoose s j : Nat) : Real) * (x ^ (j + 1) * y ^ (s - j))) := by
          clear ihs
          suffices ∀ t : Nat, finSum t (fun k => x * (((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s - k)))) =
              finSum (t + 1) (fun k => match k with
                | 0 => 0
                | j + 1 => ((natChoose s j : Nat) : Real) * (x ^ (j + 1) * y ^ (s - j))) from this (s + 1)
          intro t
          induction t with
          | zero => simp [finSum, Real.add_zero]
          | succ u ihu =>
            simp only [finSum, ihu]
            change _ + x * (((natChoose s u : Nat) : Real) * (x ^ u * y ^ (s - u))) =
                   _ + ((natChoose s u : Nat) : Real) * (x ^ u * x * y ^ (s - u))
            grind
        have hR1 : finSum (s + 1) (fun k => y * (((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s - k)))) =
            finSum (s + 2) (fun k => ((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s + 1 - k))) := by
          have h0 : natChoose s (s + 1) = 0 := natChoose_eq_zero_of_lt (Nat.lt_succ_self s)
          change finSum (s + 1) (fun k => y * (((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s - k)))) =
                 finSum (s + 1) (fun k => ((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s + 1 - k))) +
                 ((natChoose s (s + 1) : Nat) : Real) * (x ^ (s + 1) * y ^ (s + 1 - (s + 1)))
          rw [h0]
          have hzero : ((0 : Nat) : Real) * (x ^ (s + 1) * y ^ (s + 1 - (s + 1))) = 0 := by grind
          rw [hzero, Real.add_zero]
          refine finSum_congr fun k hk => ?_
          have hsub : s + 1 - k = (s - k) + 1 := by omega
          rw [hsub]
          change y * (((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s - k))) =
                 ((natChoose s k : Nat) : Real) * (x ^ k * (y ^ (s - k) * y))
          grind
        have hcomm : finSum (s + 1) (fun k => ((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s - k))) * x =
                     x * finSum (s + 1) (fun k => ((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s - k))) :=
          Real.mul_comm _ _
        have hcomm2 : finSum (s + 1) (fun k => ((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s - k))) * y =
                      y * finSum (s + 1) (fun k => ((natChoose s k : Nat) : Real) * (x ^ k * y ^ (s - k))) :=
          Real.mul_comm _ _
        rw [hcomm, hcomm2, ← finSum_smul, ← finSum_smul, hL1, hR1, ← finSum_add]
        refine finSum_congr fun k hk => ?_
        cases k with
        | zero => simp [natChoose]; grind
        | succ j =>
          simp only [natChoose, Real.natCast_add]
          have hsub : s + 1 - (j + 1) = s - j := by omega
          rw [hsub]; grind
    have hfn : ((natFact (m + 1) : Nat) : Real) ≠ 0 :=
      Ne.symm (Real.ofNat_pos (natFact_pos (m + 1))).2
    have h2 := congrArg (Real.inv ((natFact (m + 1) : Nat) : Real) * ·) hmul
    rw [← Real.mul_assoc, ← Real.mul_assoc, Real.inv_mul_cancel hfn, Real.one_mul, Real.one_mul] at h2
    exact h2

theorem finSum_cauchy_diag (a b : Nat → Real) (M : Nat) :
    finSum M (fun m => finSum (m + 1) (fun k => a k * b (m - k))) =
    finSum M (fun i => finSum M (fun j => if i + j < M then a i * b j else 0)) := by
  induction M with
  | zero => simp [finSum]
  | succ r ihr =>
    change finSum r (fun m => finSum (m + 1) (fun k => a k * b (m - k))) +
           finSum (r + 1) (fun k => a k * b (r - k)) =
           finSum r (fun i => finSum (r + 1) (fun j => if i + j < r + 1 then a i * b j else 0)) +
           finSum (r + 1) (fun j => if r + j < r + 1 then a r * b j else 0)
    rw [ihr]
    have hlast : finSum (r + 1) (fun j => if r + j < r + 1 then a r * b j else 0) = a r * b 0 := by
      have heq : finSum (r + 1) (fun j => if r + j < r + 1 then a r * b j else 0) =
          finSum (r + 1) (fun j => if j = 0 then a r * b 0 else 0) :=
        finSum_congr fun j _ => by
          by_cases hj : j = 0
          · subst hj; simp
          · have hnot : ¬(r + j < r + 1) := by omega
            simp [hj, hnot]
      rw [heq]; exact finSum_single (Nat.succ_pos r) _
    rw [hlast]
    have hinner : finSum r (fun i => finSum (r + 1) (fun j => if i + j < r + 1 then a i * b j else 0)) =
        finSum r (fun i => finSum r (fun j => if i + j < r then a i * b j else 0)) +
        finSum r (fun i => a i * b (r - i)) := by
      rw [← finSum_add]
      refine finSum_congr fun i hi => ?_
      change finSum r (fun j => if i + j < r + 1 then a i * b j else 0) +
             (if i + r < r + 1 then a i * b r else 0) = _
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.zero_add, Nat.lt_succ_self, ↓reduceIte, Nat.sub_zero]
        congr 1
        refine finSum_congr fun j hj => by
          have hlt : j < r + 1 := Nat.lt_succ_of_lt hj
          simp [hj, hlt]
      · have hnotr' : ¬(i + r < r + 1) := by omega
        simp only [hnotr', ↓reduceIte, Real.add_zero]
        have hsplit : finSum r (fun j => if i + j < r + 1 then a i * b j else 0) =
            finSum r (fun j => (if i + j < r then a i * b j else 0) +
                               (if j = r - i then a i * b (r - i) else 0)) := by
          refine finSum_congr fun j hj => ?_
          by_cases h1 : i + j < r
          · have h2 : i + j < r + 1 := by omega
            have h3 : j ≠ r - i := by omega
            simp [h1, h2, h3, Real.add_zero]
          · by_cases h2 : i + j = r
            · have h3 : i + j < r + 1 := by omega
              have h4 : j = r - i := by omega
              rw [ite_eq_left_iff.mpr (fun h => absurd h3 h),
                  ite_eq_right_iff.mpr (fun h => absurd h h1),
                  ite_eq_left_iff.mpr (fun h => absurd h4 h), h4, Real.zero_add]
            · have h3 : ¬(i + j < r + 1) := by omega
              have h4 : j ≠ r - i := by omega
              simp [h1, h3, h4, Real.add_zero]
        rw [hsplit, finSum_add, finSum_single (by omega)]
    rw [hinner]
    change _ + (finSum r (fun k => a k * b (r - k)) + a r * b (r - r)) = _
    have hsub0 : r - r = 0 := Nat.sub_self r
    rw [hsub0]; grind

theorem finSum_prod_pad (a b : Nat → Real) (n : Nat) :
    finSum n a * finSum n b =
    finSum (2 * n) (fun i => finSum (2 * n) (fun j => if i < n ∧ j < n then a i * b j else 0)) := by
  have hpad : ∀ M (f : Nat → Real), M ≤ 2 * n →
      finSum M f = finSum (2 * n) (fun k => if k < M then f k else 0) := by
    intro M f hM
    have h1 : ∀ t, M ≤ t → finSum M f = finSum t (fun k => if k < M then f k else 0) := by
      intro t ht
      induction ht with
      | refl => exact finSum_congr (fun k hk => by simp [hk])
      | @step r hMr ih =>
        simp only [finSum]
        have hnot : ¬(r < M) := Nat.not_lt.mpr hMr
        simp [hnot, Real.add_zero, ih]
    exact h1 (2 * n) hM
  calc finSum n a * finSum n b
      = finSum n (fun i => a i * finSum n b) := by
          rw [Real.mul_comm, ← finSum_smul]; exact finSum_congr (fun i _ => Real.mul_comm _ _)
    _ = finSum n (fun i => finSum n (fun j => a i * b j)) :=
          finSum_congr (fun i _ => (finSum_smul n (a i) b).symm)
    _ = finSum (2 * n) (fun i => if i < n then finSum n (fun j => a i * b j) else 0) :=
          hpad n _ (by omega)
    _ = finSum (2 * n) (fun i => finSum (2 * n) (fun j => if i < n ∧ j < n then a i * b j else 0)) := by
          refine finSum_congr fun i _ => ?_
          by_cases hi : i < n
          · simp only [hi, true_and, ↓reduceIte]
            exact hpad n (fun j => a i * b j) (by omega)
          · simp only [hi, false_and, ↓reduceIte]
            exact (finSum_zero (2 * n)).symm

theorem finSum_cauchy_diff_le (a b : Nat → Real) (n : Nat) :
    Real.abs (finSum (2 * n) (fun m => finSum (m + 1) (fun k => a k * b (m - k))) - finSum n a * finSum n b) ≤
    (finSum (2 * n) (fun i => Real.abs (a i)) - finSum n (fun i => Real.abs (a i))) *
      finSum (2 * n) (fun j => Real.abs (b j)) +
    finSum (2 * n) (fun i => Real.abs (a i)) *
      (finSum (2 * n) (fun j => Real.abs (b j)) - finSum n (fun j => Real.abs (b j))) := by
  rw [finSum_cauchy_diag, finSum_prod_pad]
  have hsub_sum : ∀ M (f g : Nat → Real), finSum M f - finSum M g = finSum M (fun k => f k - g k) := by
    intro M f g; induction M with
    | zero => simp [finSum]; grind
    | succ k ih => simp only [finSum, ih]; grind
  rw [hsub_sum]
  have hinner_sub : ∀ i < 2 * n,
      finSum (2 * n) (fun j => if i + j < 2 * n then a i * b j else 0) -
      finSum (2 * n) (fun j => if i < n ∧ j < n then a i * b j else 0) =
      finSum (2 * n) (fun j => if i + j < 2 * n ∧ ¬(i < n ∧ j < n) then a i * b j else 0) := by
    intro i _
    rw [hsub_sum]
    refine finSum_congr fun j _ => ?_
    by_cases h1 : i < n ∧ j < n
    · have h2 : i + j < 2 * n := by omega
      simp [h1, h2]; grind
    · by_cases h2 : i + j < 2 * n
      · simp [h1, h2]; grind
      · simp [h1, h2]; grind
  rw [finSum_congr hinner_sub]
  have habs1 := abs_finSum_le (2 * n) (fun i => finSum (2 * n) (fun j =>
    if i + j < 2 * n ∧ ¬(i < n ∧ j < n) then a i * b j else 0))
  have habs2 : finSum (2 * n) (fun i => Real.abs (finSum (2 * n) (fun j =>
        if i + j < 2 * n ∧ ¬(i < n ∧ j < n) then a i * b j else 0))) ≤
      finSum (2 * n) (fun i => finSum (2 * n) (fun j =>
        (if n ≤ i then Real.abs (a i) * Real.abs (b j) else 0) +
        (if n ≤ j then Real.abs (a i) * Real.abs (b j) else 0))) := by
    refine finSum_le_finSum (2 * n) fun i _ => ?_
    refine Real.le_trans (abs_finSum_le (2 * n) _) (finSum_le_finSum (2 * n) fun j _ => ?_)
    have hnn : 0 ≤ Real.abs (a i) * Real.abs (b j) := Real.mul_nonneg (Real.abs_nonneg _) (Real.abs_nonneg _)
    by_cases hcond : i + j < 2 * n ∧ ¬(i < n ∧ j < n)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h), Real.abs_mul]
      by_cases hi : n ≤ i
      · by_cases hj : n ≤ j
        · simp [hi, hj]; grind
        · simp [hi, hj, Real.add_zero]
      · have hj : n ≤ j := by omega
        simp [hi, hj, Real.zero_add]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond), Real.abs_zero]
      by_cases hi : n ≤ i <;> by_cases hj : n ≤ j <;> simp [hi, hj] <;> grind
  have htail_sum : ∀ (f : Nat → Real),
      finSum (2 * n) (fun k => if n ≤ k then f k else 0) = finSum (2 * n) f - finSum n f := by
    intro f
    have h1 : ∀ t, n ≤ t → finSum t (fun k => if n ≤ k then f k else 0) = finSum t f - finSum n f := by
      intro t ht
      induction ht with
      | refl =>
        have h0 : finSum n (fun k => if n ≤ k then f k else 0) = 0 :=
          Eq.trans (finSum_congr fun k hk => by
            have hnot : ¬(n ≤ k) := by omega
            simp [hnot]) (finSum_zero n)
        rw [h0]; grind
      | @step r hnr ih =>
        simp only [finSum]
        have hnr' : n ≤ r := hnr
        rw [ite_eq_left_iff.mpr (fun h => absurd hnr' h), ih]; grind
    exact h1 (2 * n) (by omega)
  have hsplit2 : finSum (2 * n) (fun i => finSum (2 * n) (fun j =>
        (if n ≤ i then Real.abs (a i) * Real.abs (b j) else 0) +
        (if n ≤ j then Real.abs (a i) * Real.abs (b j) else 0))) =
      (finSum (2 * n) (fun i => Real.abs (a i)) - finSum n (fun i => Real.abs (a i))) *
        finSum (2 * n) (fun j => Real.abs (b j)) +
      finSum (2 * n) (fun i => Real.abs (a i)) *
        (finSum (2 * n) (fun j => Real.abs (b j)) - finSum n (fun j => Real.abs (b j))) := by
    have hadd1 : finSum (2 * n) (fun i => finSum (2 * n) (fun j =>
        (if n ≤ i then Real.abs (a i) * Real.abs (b j) else 0) +
        (if n ≤ j then Real.abs (a i) * Real.abs (b j) else 0))) =
      finSum (2 * n) (fun i => finSum (2 * n) (fun j =>
        if n ≤ i then Real.abs (a i) * Real.abs (b j) else 0)) +
      finSum (2 * n) (fun i => finSum (2 * n) (fun j =>
        if n ≤ j then Real.abs (a i) * Real.abs (b j) else 0)) := by
      rw [← finSum_add]
      exact finSum_congr (fun i _ => finSum_add (2 * n) _ _)
    rw [hadd1]
    congr 1
    · calc finSum (2 * n) (fun i => finSum (2 * n) (fun j =>
            if n ≤ i then Real.abs (a i) * Real.abs (b j) else 0))
          = finSum (2 * n) (fun i => (if n ≤ i then Real.abs (a i) else 0) *
              finSum (2 * n) (fun j => Real.abs (b j))) := by
            refine finSum_congr fun i _ => ?_
            by_cases hi : n ≤ i
            · simp only [hi, ↓reduceIte]; exact finSum_smul (2 * n) _ _
            · simp only [hi, ↓reduceIte, Real.zero_mul]; exact finSum_zero (2 * n)
        _ = finSum (2 * n) (fun i => if n ≤ i then Real.abs (a i) else 0) *
              finSum (2 * n) (fun j => Real.abs (b j)) := by
            rw [Real.mul_comm, ← finSum_smul]; exact finSum_congr (fun i _ => Real.mul_comm _ _)
        _ = _ := by rw [htail_sum]
    · calc finSum (2 * n) (fun i => finSum (2 * n) (fun j =>
            if n ≤ j then Real.abs (a i) * Real.abs (b j) else 0))
          = finSum (2 * n) (fun i => Real.abs (a i) *
              finSum (2 * n) (fun j => if n ≤ j then Real.abs (b j) else 0)) := by
            refine finSum_congr fun i _ => ?_
            rw [← finSum_smul]
            refine finSum_congr fun j _ => ?_
            by_cases hj : n ≤ j <;> simp [hj]; grind
        _ = finSum (2 * n) (fun i => Real.abs (a i)) *
              finSum (2 * n) (fun j => if n ≤ j then Real.abs (b j) else 0) := by
            rw [Real.mul_comm, ← finSum_smul]; exact finSum_congr (fun i _ => Real.mul_comm _ _)
        _ = _ := by rw [htail_sum]
  exact Real.le_trans habs1 (Real.le_trans habs2 (hsplit2 ▸ Real.le_refl _))

theorem Real.exp_add (x y : Real) : Real.exp (x + y) = Real.exp x * Real.exp y := by
  have hprod : TendsTo (fun n => finSum n (expTerm x) * finSum n (expTerm y)) (Real.exp x * Real.exp y) := by
    intro ε hε
    have hx := (expTerm_summable x).hasSum
    have hy := (expTerm_summable y).hasSum
    have hM : ∃ M : Real, 0 < M ∧ (∀ n, Real.abs (finSum n (expTerm x)) ≤ M) ∧ Real.abs (Real.exp y) ≤ M := by
      refine ⟨tsum (fun k => Real.abs (expTerm x k)) + Real.abs (Real.exp y) + 1, ?_, ?_, ?_⟩
      · have h1 := tsum_nonneg (fun k => Real.abs_nonneg (expTerm x k)) (expTerm_abs_summable x)
        have h2 := Real.abs_nonneg (Real.exp y)
        grind
      · intro n
        have h1 := abs_finSum_le n (expTerm x)
        have h2 := finSum_le_tsum (fun k => Real.abs_nonneg (expTerm x k)) (expTerm_abs_summable x) n
        have h3 := Real.abs_nonneg (Real.exp y)
        grind
      · have h1 := tsum_nonneg (fun k => Real.abs_nonneg (expTerm x k)) (expTerm_abs_summable x)
        grind
    let ⟨M, hMpos, hMx, hMy⟩ := hM
    have hδ : 0 < ε / (2 * M) := Real.div_pos hε (by grind)
    let ⟨N1, hN1⟩ := hx _ hδ
    let ⟨N2, hN2⟩ := hy _ hδ
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    dsimp only
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsp : finSum n (expTerm x) * finSum n (expTerm y) - Real.exp x * Real.exp y =
               finSum n (expTerm x) * (finSum n (expTerm y) - Real.exp y) +
               (finSum n (expTerm x) - Real.exp x) * Real.exp y := by grind
    rw [hsp]
    have htri := Real.abs_add_le
      (finSum n (expTerm x) * (finSum n (expTerm y) - Real.exp y))
      ((finSum n (expTerm x) - Real.exp x) * Real.exp y)
    rw [Real.abs_mul, Real.abs_mul] at htri
    have ht1 : Real.abs (finSum n (expTerm x)) * Real.abs (finSum n (expTerm y) - Real.exp y) ≤ M * (ε / (2 * M)) :=
      Real.le_trans (Real.mul_le_mul_of_nonneg_right (hMx n) (Real.abs_nonneg _))
                    (Real.mul_le_mul_of_nonneg_left h2 hMpos.1)
    have ht2 : Real.abs (finSum n (expTerm x) - Real.exp x) * Real.abs (Real.exp y) ≤ (ε / (2 * M)) * M :=
      Real.le_trans (Real.mul_le_mul_of_nonneg_left hMy (Real.abs_nonneg _))
                    (Real.mul_le_mul_of_nonneg_right h1 hMpos.1)
    have hsum : M * (ε / (2 * M)) + (ε / (2 * M)) * M = ε := by
      have : (2 * M) * (ε / (2 * M)) = ε := Real.mul_div_cancel (by grind)
      grind
    grind
  have hdiff : TendsTo (fun n => finSum (2 * n) (expTerm (x + y)) - finSum n (expTerm x) * finSum n (expTerm y)) 0 := by
    intro ε hε
    have hxabs := expTerm_abs_summable x
    have hyabs := expTerm_abs_summable y
    have hMx := tsum_nonneg (fun k => Real.abs_nonneg (expTerm x k)) hxabs
    have hMy := tsum_nonneg (fun k => Real.abs_nonneg (expTerm y k)) hyabs
    let B := tsum (fun k => Real.abs (expTerm x k)) + tsum (fun k => Real.abs (expTerm y k)) + 1
    have hBpos : 0 < B := by grind
    have hδ : 0 < ε / (2 * B) := Real.div_pos hε (by grind)
    let ⟨N1, hN1⟩ := hxabs.hasSum _ hδ
    let ⟨N2, hN2⟩ := hyabs.hasSum _ hδ
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    dsimp only
    have hsub0 : ∀ r : Real, r - 0 = r := fun r => by grind
    rw [hsub0]
    have htri_diff : Real.abs (finSum (2 * n) (expTerm (x + y)) - finSum n (expTerm x) * finSum n (expTerm y)) ≤
        (finSum (2 * n) (fun i => Real.abs (expTerm x i)) - finSum n (fun i => Real.abs (expTerm x i))) *
          finSum (2 * n) (fun j => Real.abs (expTerm y j)) +
        finSum (2 * n) (fun i => Real.abs (expTerm x i)) *
          (finSum (2 * n) (fun j => Real.abs (expTerm y j)) - finSum n (fun j => Real.abs (expTerm y j))) := by
      rw [finSum_congr (fun m _ => expTerm_add x y m)]
      exact finSum_cauchy_diff_le (expTerm x) (expTerm y) n
    have hx1 : finSum (2 * n) (fun i => Real.abs (expTerm x i)) - finSum n (fun i => Real.abs (expTerm x i)) ≤ ε / (2 * B) := by
      have h1 := finSum_le_tsum (fun i => Real.abs_nonneg (expTerm x i)) hxabs (2 * n)
      have h2 := (Real.abs_le.mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))).1
      grind
    have hy1 : finSum (2 * n) (fun j => Real.abs (expTerm y j)) - finSum n (fun j => Real.abs (expTerm y j)) ≤ ε / (2 * B) := by
      have h1 := finSum_le_tsum (fun j => Real.abs_nonneg (expTerm y j)) hyabs (2 * n)
      have h2 := (Real.abs_le.mp (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))).1
      grind
    have hxB : finSum (2 * n) (fun i => Real.abs (expTerm x i)) ≤ B := by
      have h1 := finSum_le_tsum (fun i => Real.abs_nonneg (expTerm x i)) hxabs (2 * n); grind
    have hyB : finSum (2 * n) (fun j => Real.abs (expTerm y j)) ≤ B := by
      have h1 := finSum_le_tsum (fun j => Real.abs_nonneg (expTerm y j)) hyabs (2 * n); grind
    have hnnx : 0 ≤ finSum (2 * n) (fun i => Real.abs (expTerm x i)) :=
      finSum_nonneg (2 * n) (fun i _ => Real.abs_nonneg _)
    have hnny : 0 ≤ finSum (2 * n) (fun j => Real.abs (expTerm y j)) :=
      finSum_nonneg (2 * n) (fun j _ => Real.abs_nonneg _)
    have ht1 : (finSum (2 * n) (fun i => Real.abs (expTerm x i)) - finSum n (fun i => Real.abs (expTerm x i))) *
        finSum (2 * n) (fun j => Real.abs (expTerm y j)) ≤ (ε / (2 * B)) * B :=
      Real.le_trans (Real.mul_le_mul_of_nonneg_right hx1 hnny)
                    (Real.mul_le_mul_of_nonneg_left hyB hδ.1)
    have ht2 : finSum (2 * n) (fun i => Real.abs (expTerm x i)) *
        (finSum (2 * n) (fun j => Real.abs (expTerm y j)) - finSum n (fun j => Real.abs (expTerm y j))) ≤ B * (ε / (2 * B)) :=
      Real.le_trans (Real.mul_le_mul_of_nonneg_left hy1 hnnx)
                    (Real.mul_le_mul_of_nonneg_right hxB hδ.1)
    have hsum : (ε / (2 * B)) * B + B * (ε / (2 * B)) = ε := by
      have : (2 * B) * (ε / (2 * B)) = ε := Real.mul_div_cancel (by grind); grind
    grind
  have hsubseq : TendsTo (fun n => finSum (2 * n) (expTerm (x + y))) (Real.exp (x + y)) := fun ε hε =>
    let ⟨N, hN⟩ := (expTerm_summable (x + y)).hasSum ε hε
    ⟨N, fun n hn => hN (2 * n) (by omega)⟩
  have hsum_tends : TendsTo (fun n => finSum (2 * n) (expTerm (x + y))) (Real.exp x * Real.exp y) := by
    have h := TendsTo.add hdiff hprod
    intro ε hε
    let ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    dsimp only at h1 ⊢
    have hL : finSum (2 * n) (expTerm (x + y)) - finSum n (expTerm x) * finSum n (expTerm y) +
              finSum n (expTerm x) * finSum n (expTerm y) = finSum (2 * n) (expTerm (x + y)) := by grind
    have hR : 0 + Real.exp x * Real.exp y = Real.exp x * Real.exp y := by grind
    rw [hL, hR] at h1; exact h1
  exact TendsTo.unique hsubseq hsum_tends

theorem Real.exp_ge_one_add_of_nonneg {x : Real} (hx : 0 ≤ x) : 1 + x ≤ Real.exp x := by
  unfold Real.exp
  have hnn : ∀ n, 0 ≤ expTerm x n := fun n =>
    Real.mul_nonneg (Real.pow_nonneg hx n) (Real.inv_pos (Real.ofNat_pos (natFact_pos n))).1
  have h2 := finSum_le_tsum hnn (expTerm_summable x) 2
  have hval : finSum 2 (expTerm x) = 1 + x := by
    simp only [finSum, expTerm, natFact]
    have h1 : (1 : Real) / ((1 : Nat) : Real) = 1 := by
      change (1 : Real) * Real.inv 1 = 1; rw [Real.mul_inv_cancel (Ne.symm Real.zero_lt_one.2)]
    have hx1 : x ^ 1 / ((1 : Nat) : Real) = x := by
      change (1 * x) * Real.inv 1 = x
      rw [Real.one_mul, Real.mul_comm, ← Real.mul_one (Real.inv 1), Real.mul_comm (Real.inv 1) 1,
          Real.mul_inv_cancel (Ne.symm Real.zero_lt_one.2), Real.one_mul]
    have h0 : x ^ 0 / ((1 : Nat) : Real) = 1 := h1
    change (0 : Real) + x ^ 0 / ((1 : Nat) : Real) + x ^ 1 / ((1 * 1 : Nat) : Real) = 1 + x
    rw [h0, Nat.mul_one, hx1, Real.zero_add]
  rw [hval] at h2; exact h2

theorem Real.exp_pos (x : Real) : 0 < Real.exp x := by
  by_cases hx : 0 ≤ x
  · have h := Real.exp_ge_one_add_of_nonneg hx; grind
  · have hnx : 0 ≤ -x := by grind
    have hpos : 0 < Real.exp (-x) := by have := Real.exp_ge_one_add_of_nonneg hnx; grind
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      have h0 : x + -x = 0 := by grind
      rw [h0, Real.exp_zero]
    exact Classical.byContradiction fun hnot => by
      have hle : Real.exp x ≤ 0 := by grind
      have h0 : Real.exp x * Real.exp (-x) ≤ 0 := by
        have := Real.mul_le_mul_of_nonneg_right hle hpos.1
        rw [Real.zero_mul] at this; exact this
      grind

theorem Real.exp_neg (x : Real) : Real.exp (-x) = Real.inv (Real.exp x) := by
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    have h0 : x + -x = 0 := by grind
    rw [h0, Real.exp_zero]
  have hne : Real.exp x ≠ 0 := Ne.symm (Real.exp_pos x).2
  have h2 := congrArg (Real.inv (Real.exp x) * ·) hmul
  rw [← Real.mul_assoc, Real.inv_mul_cancel hne, Real.one_mul, Real.mul_one] at h2
  exact h2

theorem Real.exp_ge_one_add (x : Real) : 1 + x ≤ Real.exp x := by
  by_cases hx : 0 ≤ x
  · exact Real.exp_ge_one_add_of_nonneg hx
  · let t := -x
    have ht : 0 ≤ t := by grind
    -- Prove (1 - t) * finSum (n + 1) (expTerm t) + t^(n+1) / n! ≤ 1 for all n
    have hind : ∀ n, (1 - t) * finSum (n + 1) (expTerm t) + t ^ (n + 1) / ((natFact n : Nat) : Real) ≤ 1 := by
      intro n
      induction n with
      | zero =>
        simp only [finSum, expTerm, natFact]
        have h1 : (1 : Real) / ((1 : Nat) : Real) = 1 := by
          change (1 : Real) * Real.inv 1 = 1; rw [Real.mul_inv_cancel (Ne.symm Real.zero_lt_one.2)]
        have ht1 : t ^ 1 / ((1 : Nat) : Real) = t := by
          change (1 * t) * Real.inv 1 = t
          have : Real.inv 1 = 1 := by
            have := Real.mul_inv_cancel (Ne.symm Real.zero_lt_one.2); grind
          rw [this]; grind
        change (1 - t) * (0 + 1 / ((1 : Nat) : Real)) + t ^ 1 / ((1 : Nat) : Real) ≤ 1
        rw [h1, ht1]; grind
      | succ k ih =>
        have hfk : (0 : Real) < ((natFact k : Nat) : Real) := Real.ofNat_pos (natFact_pos k)
        have hfk1 : (0 : Real) < ((natFact (k + 1) : Nat) : Real) := Real.ofNat_pos (natFact_pos (k + 1))
        have hfact_le : ((natFact k : Nat) : Real) ≤ ((natFact (k + 1) : Nat) : Real) := by
          apply Real.ofNat_le_ofNat
          change natFact k ≤ (k + 1) * natFact k
          exact Nat.le_mul_of_pos_left (natFact k) (Nat.succ_pos k)
        have hinv_le : Real.inv ((natFact (k + 1) : Nat) : Real) ≤ Real.inv ((natFact k : Nat) : Real) := by
          have h1 := Real.mul_le_mul_of_nonneg_right hfact_le (Real.inv_pos hfk).1
          rw [Real.mul_inv_cancel (Ne.symm hfk.2)] at h1
          have h2 := Real.mul_le_mul_of_nonneg_left h1 (Real.inv_pos hfk1).1
          rw [Real.mul_one, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hfk1.2), Real.one_mul] at h2
          exact h2
        have hterm_le : t ^ (k + 1) / ((natFact (k + 1) : Nat) : Real) ≤
                        t ^ (k + 1) / ((natFact k : Nat) : Real) :=
          Real.mul_le_mul_of_nonneg_left hinv_le (Real.pow_nonneg ht (k + 1))
        have hstep : (1 - t) * finSum (k + 2) (expTerm t) + t ^ (k + 2) / ((natFact (k + 1) : Nat) : Real) =
                     (1 - t) * finSum (k + 1) (expTerm t) + t ^ (k + 1) / ((natFact (k + 1) : Nat) : Real) := by
          change (1 - t) * (finSum (k + 1) (expTerm t) + t ^ (k + 1) / ((natFact (k + 1) : Nat) : Real)) +
                 (t ^ (k + 1) * t) / ((natFact (k + 1) : Nat) : Real) = _
          change (1 - t) * (finSum (k + 1) (expTerm t) + t ^ (k + 1) * Real.inv ((natFact (k + 1) : Nat) : Real)) +
                 (t ^ (k + 1) * t) * Real.inv ((natFact (k + 1) : Nat) : Real) =
                 (1 - t) * finSum (k + 1) (expTerm t) + t ^ (k + 1) * Real.inv ((natFact (k + 1) : Nat) : Real)
          grind
        rw [hstep]; grind
    have hprod_le : ∀ n, (1 - t) * finSum (n + 1) (expTerm t) ≤ 1 := fun n => by
      have h1 := hind n
      have hnn : 0 ≤ t ^ (n + 1) / ((natFact n : Nat) : Real) :=
        Real.mul_nonneg (Real.pow_nonneg ht (n + 1)) (Real.inv_pos (Real.ofNat_pos (natFact_pos n))).1
      grind
    have hlim : (1 - t) * Real.exp t ≤ 1 := by
      have htends : TendsTo (fun n => (1 - t) * finSum (n + 1) (expTerm t)) ((1 - t) * Real.exp t) := by
        have hshift : TendsTo (fun n => finSum (n + 1) (expTerm t)) (Real.exp t) := fun ε hε =>
          let ⟨N, hN⟩ := (expTerm_summable t).hasSum ε hε
          ⟨N, fun n hn => hN (n + 1) (by omega)⟩
        exact TendsTo.smul (1 - t) hshift
      exact TendsTo.le_of_le htends (TendsTo.const 1) hprod_le
    have hmul := Real.mul_le_mul_of_nonneg_right hlim (Real.exp_pos x).1
    have hL : (1 - t) * Real.exp t * Real.exp x = 1 + x := by
      rw [Real.mul_assoc, ← Real.exp_add]
      have h0 : t + x = 0 := by grind
      rw [h0, Real.exp_zero]; grind
    rw [hL, Real.one_mul] at hmul; exact hmul

theorem Real.exp_strictMono {x y : Real} (h : x < y) : Real.exp x < Real.exp y := by
  have h1 : 1 < Real.exp (y - x) := by have := Real.exp_ge_one_add (y - x); grind
  have h2 := Real.mul_lt_mul_of_pos_left h1 (Real.exp_pos x)
  rw [Real.mul_one, ← Real.exp_add] at h2
  have heq : x + (y - x) = y := by grind
  rw [heq] at h2; exact h2

theorem Real.exp_mono {x y : Real} (h : x ≤ y) : Real.exp x ≤ Real.exp y := by
  by_cases heq : x = y
  · rw [heq]; exact Real.le_refl _
  · exact (Real.exp_strictMono ⟨h, heq⟩).1

theorem Real.exp_inj {x y : Real} (h : Real.exp x = Real.exp y) : x = y := by
  cases Real.le_total x y with
  | inl hxy =>
    by_cases heq : x = y
    · exact heq
    · exact absurd h (Real.exp_strictMono ⟨hxy, heq⟩).2
  | inr hyx =>
    by_cases heq : y = x
    · exact heq.symm
    · exact absurd h.symm (Real.exp_strictMono ⟨hyx, heq⟩).2

theorem Real.exp_surj (y : Real) (hy : 0 < y) : ∃ x : Real, Real.exp x = y := by
  let S := fun x : Real => Real.exp x ≤ y
  have hne : ∃ x, S x := by
    refine ⟨-(1 / y), ?_⟩
    change Real.exp (-(1 / y)) ≤ y
    rw [Real.exp_neg]
    have h1 : 1 + 1 / y ≤ Real.exp (1 / y) := Real.exp_ge_one_add (1 / y)
    have h2 : 1 / y < Real.exp (1 / y) := by grind
    have h3 : 1 < y * Real.exp (1 / y) := by
      have := Real.mul_lt_mul_of_pos_left h2 hy
      rw [Real.mul_div_cancel (Ne.symm hy.2)] at this; exact this
    have h4 := Real.mul_le_mul_of_nonneg_right h3.1 (Real.inv_pos (Real.exp_pos (1 / y))).1
    rw [Real.one_mul, Real.mul_assoc, Real.mul_inv_cancel (Ne.symm (Real.exp_pos (1 / y)).2), Real.mul_one] at h4
    exact h4
  have hbdd : ∃ M, IsUpperBound S M := ⟨y - 1, fun x hx => by
    have := Real.exp_ge_one_add x; grind⟩
  let s := Real.sSup S
  refine ⟨s, ?_⟩
  cases Real.le_total (Real.exp s) y with
  | inl hle =>
    by_cases heq : Real.exp s = y
    · exact heq
    · exfalso
      have hlt : Real.exp s < y := ⟨hle, heq⟩
      let δ := (y - Real.exp s) / (2 * y)
      have hδpos : 0 < δ := Real.div_pos (by grind) (by grind)
      have hδlt1 : δ < 1 := by
        have h1 : y - Real.exp s < 2 * y := by have := Real.exp_pos s; grind
        have h2 := Real.mul_lt_mul_of_pos_right h1 (Real.inv_pos (show (0 : Real) < 2 * y by grind))
        rw [Real.mul_inv_cancel (by grind)] at h2; exact h2
      have h1md : 0 < 1 - δ := by grind
      have hexp_d : Real.exp (s + δ) ≤ y := by
        rw [Real.exp_add]
        have hneg : 1 - δ ≤ Real.exp (-δ) := by
          have := Real.exp_ge_one_add (-δ); grind
        have hinv : Real.exp δ ≤ Real.inv (1 - δ) := by
          have h1 := Real.mul_le_mul_of_nonneg_left hneg (Real.exp_pos δ).1
          rw [← Real.exp_add] at h1
          have h0 : δ + -δ = 0 := by grind
          rw [h0, Real.exp_zero] at h1
          have h2 := Real.mul_le_mul_of_nonneg_right h1 (Real.inv_pos h1md).1
          rw [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm h1md.2), Real.mul_one, Real.one_mul] at h2
          exact h2
        have hmul := Real.mul_le_mul_of_nonneg_left hinv (Real.exp_pos s).1
        have hbound : Real.exp s * Real.inv (1 - δ) ≤ y := by
          change Real.exp s / (1 - δ) ≤ y
          rw [Real.div_le_iff h1md]
          have h2y : (2 * y) * δ = y - Real.exp s := Real.mul_div_cancel (by grind)
          have h2y' : y * (1 - δ) = (y + Real.exp s) / 2 := by
            have : (2 : Real) * (y * (1 - δ)) = y + Real.exp s := by grind
            have h3 := congrArg (· * Real.inv 2) this
            have hL : (2 : Real) * (y * (1 - δ)) * Real.inv 2 = y * (1 - δ) := by
              rw [Real.mul_comm (2 : Real), Real.mul_assoc, Real.mul_inv_cancel (by grind), Real.mul_one]
            rw [hL] at h3; exact h3
          rw [h2y', Real.le_div_iff (by grind)]; grind
        exact Real.le_trans hmul hbound
      have hsge : s + δ ≤ s := Real.le_sSup hbdd hexp_d
      grind
  | inr hge =>
    by_cases heq : y = Real.exp s
    · exact heq.symm
    · exfalso
      have hlt : y < Real.exp s := ⟨hge, heq⟩
      let δ := (Real.exp s - y) / (2 * Real.exp s)
      have hδpos : 0 < δ := Real.div_pos (by grind) (by have := Real.exp_pos s; grind)
      have hub : IsUpperBound S (s - δ) := fun x hx => by
        exact Classical.byContradiction fun hnot => by
          have hgt : s - δ < x := by grind
          have hexp_gt : Real.exp (s - δ) < Real.exp x := Real.exp_strictMono hgt
          have hneg : 1 - δ ≤ Real.exp (-δ) := by have := Real.exp_ge_one_add (-δ); grind
          have hprod : y < Real.exp (s - δ) := by
            have hsub : s - δ = s + -δ := by grind
            rw [hsub, Real.exp_add]
            have h1 := Real.mul_le_mul_of_nonneg_left hneg (Real.exp_pos s).1
            have h2es : (2 * Real.exp s) * δ = Real.exp s - y :=
              Real.mul_div_cancel (by have := Real.exp_pos s; grind)
            have h2 : y < Real.exp s * (1 - δ) := by grind
            grind
          grind
      have hsle : s ≤ s - δ := Real.sSup_le hne hub
      grind

noncomputable def Real.log (y : Real) : Real :=
  @dite _ (0 < y) (Classical.propDecidable _) (fun h => Classical.choose (Real.exp_surj y h)) (fun _ => 0)

theorem Real.exp_log {y : Real} (hy : 0 < y) : Real.exp (Real.log y) = y := by
  unfold Real.log; simp only [hy]; exact Classical.choose_spec (Real.exp_surj y hy)

theorem Real.log_exp (x : Real) : Real.log (Real.exp x) = x :=
  Real.exp_inj (Real.exp_log (Real.exp_pos x))

theorem Real.log_one : Real.log 1 = 0 := by
  rw [← Real.exp_zero, Real.log_exp]

theorem Real.log_mul {x y : Real} (hx : 0 < x) (hy : 0 < y) :
    Real.log (x * y) = Real.log x + Real.log y :=
  Real.exp_inj (by rw [Real.exp_log (Real.mul_pos hx hy), Real.exp_add, Real.exp_log hx, Real.exp_log hy])

theorem Real.log_inv {x : Real} (hx : 0 < x) : Real.log (Real.inv x) = -Real.log x :=
  Real.exp_inj (by rw [Real.exp_log (Real.inv_pos hx), Real.exp_neg, Real.exp_log hx])

theorem Real.log_mono {x y : Real} (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y := by
  have hy : 0 < y := by grind
  exact Classical.byContradiction fun hnot => by
    have hlt : Real.log y < Real.log x := by grind
    have h := Real.exp_strictMono hlt
    rw [Real.exp_log hy, Real.exp_log hx] at h; grind

-- Real power rpow x p = x^p for x >= 0, p > 0 (and 0 for x <= 0)
noncomputable def Real.rpow (x p : Real) : Real :=
  @ite _ (0 < x) (Classical.propDecidable _) (Real.exp (p * Real.log x)) 0

theorem Real.rpow_pos {x : Real} (hx : 0 < x) (p : Real) : 0 < Real.rpow x p := by
  unfold Real.rpow; simp only [hx, ↓reduceIte]; exact Real.exp_pos _

theorem Real.rpow_nonneg (x p : Real) : 0 ≤ Real.rpow x p := by
  unfold Real.rpow; split
  · exact (Real.exp_pos _).1
  · exact Real.le_refl 0

theorem Real.rpow_zero_left (p : Real) : Real.rpow 0 p = 0 := by
  unfold Real.rpow
  have hnot : ¬((0 : Real) < 0) := by grind
  simp [hnot]

theorem Real.rpow_one_left (p : Real) : Real.rpow 1 p = 1 := by
  unfold Real.rpow; simp only [Real.zero_lt_one, ↓reduceIte, Real.log_one]
  have : p * 0 = 0 := by grind
  rw [this, Real.exp_zero]

theorem Real.rpow_one_right {x : Real} (hx : 0 ≤ x) : Real.rpow x 1 = x := by
  by_cases h0 : x = 0
  · rw [h0, Real.rpow_zero_left]
  · have hpos : 0 < x := ⟨hx, Ne.symm h0⟩
    unfold Real.rpow; simp only [hpos, ↓reduceIte, Real.one_mul, Real.exp_log hpos]

theorem Real.rpow_mul {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : Real) :
    Real.rpow (x * y) p = Real.rpow x p * Real.rpow y p := by
  by_cases hx0 : x = 0
  · rw [hx0, Real.zero_mul, Real.rpow_zero_left, Real.zero_mul]
  · by_cases hy0 : y = 0
    · rw [hy0]; have : x * 0 = 0 := by grind
      rw [this, Real.rpow_zero_left]; grind
    · have hxp : 0 < x := ⟨hx, Ne.symm hx0⟩
      have hyp : 0 < y := ⟨hy, Ne.symm hy0⟩
      have hxyp : 0 < x * y := Real.mul_pos hxp hyp
      unfold Real.rpow
      simp only [hxp, hyp, hxyp, ↓reduceIte, Real.log_mul hxp hyp, Real.left_distrib, Real.exp_add]

theorem Real.rpow_rpow {x : Real} (hx : 0 ≤ x) (p q : Real) :
    Real.rpow (Real.rpow x p) q = Real.rpow x (p * q) := by
  by_cases hx0 : x = 0
  · rw [hx0, Real.rpow_zero_left, Real.rpow_zero_left, Real.rpow_zero_left]
  · have hxp : 0 < x := ⟨hx, Ne.symm hx0⟩
    have hrp : 0 < Real.rpow x p := Real.rpow_pos hxp p
    unfold Real.rpow
    simp only [hxp, ↓reduceIte, Real.exp_pos, Real.log_exp]
    congr 1; grind

theorem Real.rpow_add {x : Real} (hx : 0 < x) (p q : Real) :
    Real.rpow x (p + q) = Real.rpow x p * Real.rpow x q := by
  unfold Real.rpow; simp only [hx, ↓reduceIte]
  rw [← Real.exp_add]; congr 1; grind

theorem Real.rpow_mono {x y p : Real} (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 ≤ p) :
    Real.rpow x p ≤ Real.rpow y p := by
  by_cases hx0 : x = 0
  · rw [hx0, Real.rpow_zero_left]; exact Real.rpow_nonneg y p
  · have hxp : 0 < x := ⟨hx, Ne.symm hx0⟩
    have hyp : 0 < y := by grind
    unfold Real.rpow; simp only [hxp, hyp, ↓reduceIte]
    exact Real.exp_mono (Real.mul_le_mul_of_nonneg_left (Real.log_mono hxp hxy) hp)

-- Young's inequality!
theorem Real.young_ineq {a b p q : Real} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 < p) (hpq : 1 / p + 1 / q = 1) :
    a * b ≤ Real.rpow a p / p + Real.rpow b q / q := by
  have hp0 : 0 < p := by grind
  have hq0 : 0 < q := by
    have h1p : 1 / p < 1 := by
      have h1 := Real.mul_lt_mul_of_pos_right hp (Real.inv_pos hp0)
      rw [Real.mul_inv_cancel (Ne.symm hp0.2)] at h1
      exact h1
    have h1q : 0 < 1 / q := by grind
    exact Classical.byContradiction fun hnot => by
      have hqle : q ≤ 0 := by grind
      by_cases hqeq : q = 0
      · rw [hqeq] at h1q
        have hinv0 : Real.inv 0 = 0 := by unfold Real.inv; simp
        change 0 < 1 * Real.inv 0 at h1q; rw [hinv0] at h1q; grind
      · have hqneg : 0 < -q := by grind
        have hinvneg : Real.inv q < 0 := by
          have h1 : (-q) * (-Real.inv q) = 1 := by
            have := Real.mul_inv_cancel hqeq; grind
          have h2 : 0 < -Real.inv q := Classical.byContradiction fun hn => by
            have hle : -Real.inv q ≤ 0 := by grind
            have := Real.mul_le_mul_of_nonneg_left hle hqneg.1
            grind
          grind
        change 0 < 1 * Real.inv q at h1q; grind
  by_cases ha0 : a = 0
  · rw [ha0, Real.zero_mul, Real.rpow_zero_left]
    have h0 : (0 : Real) / p = 0 := by change 0 * Real.inv p = 0; grind
    rw [h0, Real.zero_add]
    exact Real.mul_nonneg (Real.rpow_nonneg b q) (Real.inv_pos hq0).1
  · by_cases hb0 : b = 0
    · rw [hb0]; have : a * 0 = 0 := by grind
      rw [this, Real.rpow_zero_left]
      have h0 : (0 : Real) / q = 0 := by change 0 * Real.inv q = 0; grind
      rw [h0, Real.add_zero]
      exact Real.mul_nonneg (Real.rpow_nonneg a p) (Real.inv_pos hp0).1
    · have hap : 0 < a := ⟨ha, Ne.symm ha0⟩
      have hbp : 0 < b := ⟨hb, Ne.symm hb0⟩
      -- Convexity of exp: exp(θ u + (1 - θ) v) ≤ θ exp(u) + (1 - θ) exp(v)
      -- Applied to θ = 1/p, 1 - θ = 1/q, u = p log a, v = q log b
      let m := Real.log a + Real.log b
      have hu : 1 + (p * Real.log a - m) ≤ Real.exp (p * Real.log a - m) := Real.exp_ge_one_add _
      have hv : 1 + (q * Real.log b - m) ≤ Real.exp (q * Real.log b - m) := Real.exp_ge_one_add _
      have h1 := Real.mul_le_mul_of_nonneg_left hu (Real.inv_pos hp0).1
      have h2 := Real.mul_le_mul_of_nonneg_left hv (Real.inv_pos hq0).1
      have hL : Real.inv p * (1 + (p * Real.log a - m)) + Real.inv q * (1 + (q * Real.log b - m)) = 1 := by
        have hp1 : Real.inv p * p = 1 := Real.inv_mul_cancel (Ne.symm hp0.2)
        have hq1 : Real.inv q * q = 1 := Real.inv_mul_cancel (Ne.symm hq0.2)
        have hsum : Real.inv p + Real.inv q = 1 := by
          change 1 * Real.inv p + 1 * Real.inv q = 1 at hpq; grind
        calc Real.inv p * (1 + (p * Real.log a - m)) + Real.inv q * (1 + (q * Real.log b - m))
            = (Real.inv p + Real.inv q) + (Real.inv p * p) * Real.log a + (Real.inv q * q) * Real.log b -
              (Real.inv p + Real.inv q) * m := by grind
          _ = 1 + 1 * Real.log a + 1 * Real.log b - 1 * m := by rw [hsum, hp1, hq1]
          _ = 1 := by grind
      have h3 : 1 ≤ Real.inv p * Real.exp (p * Real.log a - m) + Real.inv q * Real.exp (q * Real.log b - m) := by
        rw [← hL]; grind
      have h4 := Real.mul_le_mul_of_nonneg_left h3 (Real.exp_pos m).1
      rw [Real.mul_one, Real.left_distrib] at h4
      have hEm : Real.exp m = a * b := by
        show Real.exp (Real.log a + Real.log b) = a * b
        rw [Real.exp_add, Real.exp_log hap, Real.exp_log hbp]
      have hR1 : Real.exp m * (Real.inv p * Real.exp (p * Real.log a - m)) = Real.rpow a p / p := by
        calc Real.exp m * (Real.inv p * Real.exp (p * Real.log a - m))
            = (Real.exp m * Real.exp (p * Real.log a - m)) * Real.inv p := by grind
          _ = Real.exp (m + (p * Real.log a - m)) * Real.inv p := by rw [← Real.exp_add]
          _ = Real.exp (p * Real.log a) * Real.inv p := by congr 2; grind
          _ = Real.rpow a p / p := by unfold Real.rpow; simp [hap]; rfl
      have hR2 : Real.exp m * (Real.inv q * Real.exp (q * Real.log b - m)) = Real.rpow b q / q := by
        calc Real.exp m * (Real.inv q * Real.exp (q * Real.log b - m))
            = (Real.exp m * Real.exp (q * Real.log b - m)) * Real.inv q := by grind
          _ = Real.exp (m + (q * Real.log b - m)) * Real.inv q := by rw [← Real.exp_add]
          _ = Real.exp (q * Real.log b) * Real.inv q := by congr 2; grind
          _ = Real.rpow b q / q := by unfold Real.rpow; simp [hbp]; rfl
      rw [hR1, hR2, hEm] at h4; exact h4

-- Conjugate exponent q = p / (p - 1)
noncomputable def conjExp (p : Real) : Real := p / (p - 1)

theorem conjExp_gt_one {p : Real} (hp : 1 < p) : 1 < conjExp p := by
  unfold conjExp
  have hp1 : 0 < p - 1 := by grind
  have h1 : p - 1 < p := by grind
  have h2 := Real.mul_lt_mul_of_pos_right h1 (Real.inv_pos hp1)
  rw [Real.mul_inv_cancel (Ne.symm hp1.2)] at h2; exact h2

theorem conjExp_inv_add {p : Real} (hp : 1 < p) : 1 / p + 1 / conjExp p = 1 := by
  unfold conjExp
  have hp0 : p ≠ 0 := by grind
  have hp1 : p - 1 ≠ 0 := by grind
  have hq0 : p / (p - 1) ≠ 0 := Ne.symm (Real.div_pos (by grind) (by grind)).2
  have hinvq : 1 / (p / (p - 1)) = (p - 1) / p := by
    have hmul : (p / (p - 1)) * ((p - 1) / p) = 1 := by
      change (p * Real.inv (p - 1)) * ((p - 1) * Real.inv p) = 1
      calc (p * Real.inv (p - 1)) * ((p - 1) * Real.inv p)
          = (p * Real.inv p) * ((p - 1) * Real.inv (p - 1)) := by grind
        _ = 1 * 1 := by rw [Real.mul_inv_cancel hp0, Real.mul_inv_cancel hp1]
        _ = 1 := Real.mul_one 1
    have h2 := congrArg (Real.inv (p / (p - 1)) * ·) hmul
    rw [← Real.mul_assoc, Real.inv_mul_cancel hq0, Real.one_mul, Real.mul_one] at h2
    change 1 * Real.inv (p / (p - 1)) = (p - 1) / p
    rw [Real.one_mul]; exact h2.symm
  rw [hinvq]
  change 1 * Real.inv p + (p - 1) * Real.inv p = 1
  have h1 : 1 * Real.inv p + (p - 1) * Real.inv p = p * Real.inv p := by grind
  rw [h1, Real.mul_inv_cancel hp0]

-- Hölder's inequality for finite sums!
theorem holder_finSum (n : Nat) (a b : Nat → Real) {p : Real} (hp : 1 < p) :
    finSum n (fun k => Real.abs (a k * b k)) ≤
    Real.rpow (finSum n (fun k => Real.rpow (Real.abs (a k)) p)) (1 / p) *
    Real.rpow (finSum n (fun k => Real.rpow (Real.abs (b k)) (conjExp p))) (1 / conjExp p) := by
  let q := conjExp p
  have hq : 1 < q := conjExp_gt_one hp
  have hpq : 1 / p + 1 / q = 1 := conjExp_inv_add hp
  have hp0 : 0 < p := by grind
  have hq0 : 0 < q := by grind
  let Sa := finSum n (fun k => Real.rpow (Real.abs (a k)) p)
  let Sb := finSum n (fun k => Real.rpow (Real.abs (b k)) q)
  have hSa_nn : 0 ≤ Sa := finSum_nonneg n (fun k _ => Real.rpow_nonneg _ _)
  have hSb_nn : 0 ≤ Sb := finSum_nonneg n (fun k _ => Real.rpow_nonneg _ _)
  by_cases hSa0 : Sa = 0
  · -- Then every a k = 0 for k < n
    have hzero : finSum n (fun k => Real.abs (a k * b k)) = 0 := by
      refine Eq.trans (finSum_congr fun k hk => ?_) (finSum_zero n)
      have hak : Real.rpow (Real.abs (a k)) p = 0 := by
        have hle : Real.rpow (Real.abs (a k)) p ≤ Sa := by
          have hsingle : finSum n (fun j => if j = k then Real.rpow (Real.abs (a k)) p else 0) ≤ Sa :=
            finSum_le_finSum n fun j _ => by
              by_cases hjk : j = k
              · subst hjk; simp [Real.le_refl]
              · simp [hjk, Real.rpow_nonneg]
          rw [finSum_single hk] at hsingle; exact hsingle
        have hnn := Real.rpow_nonneg (Real.abs (a k)) p
        grind
      have ha0 : a k = 0 := Classical.byContradiction fun hne => by
        have hpos : 0 < Real.abs (a k) := ⟨Real.abs_nonneg _, fun hz => hne (Real.abs_eq_zero.mp hz.symm)⟩
        have hrpos := Real.rpow_pos hpos p
        grind
      rw [ha0, Real.zero_mul, Real.abs_zero]
    rw [hzero]; exact Real.mul_nonneg (Real.rpow_nonneg _ _) (Real.rpow_nonneg _ _)
  · by_cases hSb0 : Sb = 0
    · have hzero : finSum n (fun k => Real.abs (a k * b k)) = 0 := by
        refine Eq.trans (finSum_congr fun k hk => ?_) (finSum_zero n)
        have hbk : Real.rpow (Real.abs (b k)) q = 0 := by
          have hle : Real.rpow (Real.abs (b k)) q ≤ Sb := by
            have hsingle : finSum n (fun j => if j = k then Real.rpow (Real.abs (b k)) q else 0) ≤ Sb :=
              finSum_le_finSum n fun j _ => by
                by_cases hjk : j = k
                · subst hjk; simp [Real.le_refl]
                · simp [hjk, Real.rpow_nonneg]
            rw [finSum_single hk] at hsingle; exact hsingle
          have hnn := Real.rpow_nonneg (Real.abs (b k)) q
          grind
        have hb0 : b k = 0 := Classical.byContradiction fun hne => by
          have hpos : 0 < Real.abs (b k) := ⟨Real.abs_nonneg _, fun hz => hne (Real.abs_eq_zero.mp hz.symm)⟩
          have hrpos := Real.rpow_pos hpos q
          grind
        rw [hb0]
        have hz : a k * 0 = 0 := by grind
        rw [hz, Real.abs_zero]
      rw [hzero]; exact Real.mul_nonneg (Real.rpow_nonneg _ _) (Real.rpow_nonneg _ _)
    · have hSap : 0 < Sa := ⟨hSa_nn, Ne.symm hSa0⟩
      have hSbp : 0 < Sb := ⟨hSb_nn, Ne.symm hSb0⟩
      let A := Real.rpow Sa (1 / p)
      let B := Real.rpow Sb (1 / q)
      have hAp : 0 < A := Real.rpow_pos hSap (1 / p)
      have hBp : 0 < B := Real.rpow_pos hSbp (1 / q)
      have hAp_pow : Real.rpow A p = Sa := by
        show Real.rpow (Real.rpow Sa (1 / p)) p = Sa
        rw [Real.rpow_rpow hSa_nn, Real.div_mul_cancel (Ne.symm hp0.2), Real.rpow_one_right hSa_nn]
      have hBp_pow : Real.rpow B q = Sb := by
        show Real.rpow (Real.rpow Sb (1 / q)) q = Sb
        rw [Real.rpow_rpow hSb_nn, Real.div_mul_cancel (Ne.symm hq0.2), Real.rpow_one_right hSb_nn]
      have hsum_le : finSum n (fun k => (Real.abs (a k) / A) * (Real.abs (b k) / B)) ≤ 1 := by
        have hstep := finSum_le_finSum n fun k _ =>
          Real.young_ineq
            (show 0 ≤ Real.abs (a k) / A from Real.mul_nonneg (Real.abs_nonneg (a k)) (Real.inv_pos hAp).1)
            (show 0 ≤ Real.abs (b k) / B from Real.mul_nonneg (Real.abs_nonneg (b k)) (Real.inv_pos hBp).1) hp hpq
        rw [finSum_add] at hstep
        have hAinv : ∀ x, 0 ≤ x → Real.rpow (x / A) p = Real.rpow x p / Sa := by
          intro x hx
          change Real.rpow (x * Real.inv A) p = Real.rpow x p * Real.inv Sa
          rw [Real.rpow_mul hx (Real.inv_pos hAp).1]
          congr 1
          have h1 : Real.rpow A p * Real.rpow (Real.inv A) p = 1 := by
            rw [← Real.rpow_mul hAp.1 (Real.inv_pos hAp).1, Real.mul_inv_cancel (Ne.symm hAp.2),
                Real.rpow_one_left]
          rw [hAp_pow] at h1
          have h2 := congrArg (Real.inv Sa * ·) h1
          rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hSap.2), Real.one_mul, Real.mul_one] at h2
          exact h2
        have hBinv : ∀ x, 0 ≤ x → Real.rpow (x / B) q = Real.rpow x q / Sb := by
          intro x hx
          change Real.rpow (x * Real.inv B) q = Real.rpow x q * Real.inv Sb
          rw [Real.rpow_mul hx (Real.inv_pos hBp).1]
          congr 1
          have h1 : Real.rpow B q * Real.rpow (Real.inv B) q = 1 := by
            rw [← Real.rpow_mul hBp.1 (Real.inv_pos hBp).1, Real.mul_inv_cancel (Ne.symm hBp.2),
                Real.rpow_one_left]
          rw [hBp_pow] at h1
          have h2 := congrArg (Real.inv Sb * ·) h1
          rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hSbp.2), Real.one_mul, Real.mul_one] at h2
          exact h2
        have ht1 : finSum n (fun k => Real.rpow (Real.abs (a k) / A) p / p) = 1 / p := by
          have heq : finSum n (fun k => Real.rpow (Real.abs (a k) / A) p / p) =
              finSum n (fun k => (Real.inv Sa * Real.inv p) * Real.rpow (Real.abs (a k)) p) :=
            finSum_congr fun k _ => by
              rw [hAinv _ (Real.abs_nonneg _)]
              change (Real.rpow (Real.abs (a k)) p * Real.inv Sa) * Real.inv p = _; grind
          rw [heq, finSum_smul]
          change (Real.inv Sa * Real.inv p) * Sa = 1 * Real.inv p
          calc (Real.inv Sa * Real.inv p) * Sa
              = (Real.inv Sa * Sa) * Real.inv p := by grind
            _ = 1 * Real.inv p := by rw [Real.inv_mul_cancel (Ne.symm hSap.2)]
        have ht2 : finSum n (fun k => Real.rpow (Real.abs (b k) / B) q / q) = 1 / q := by
          have heq : finSum n (fun k => Real.rpow (Real.abs (b k) / B) q / q) =
              finSum n (fun k => (Real.inv Sb * Real.inv q) * Real.rpow (Real.abs (b k)) q) :=
            finSum_congr fun k _ => by
              rw [hBinv _ (Real.abs_nonneg _)]
              change (Real.rpow (Real.abs (b k)) q * Real.inv Sb) * Real.inv q = _; grind
          rw [heq, finSum_smul]
          change (Real.inv Sb * Real.inv q) * Sb = 1 * Real.inv q
          calc (Real.inv Sb * Real.inv q) * Sb
              = (Real.inv Sb * Sb) * Real.inv q := by grind
            _ = 1 * Real.inv q := by rw [Real.inv_mul_cancel (Ne.symm hSbp.2)]
        rw [ht1, ht2, hpq] at hstep; exact hstep
      have hmul := Real.mul_le_mul_of_nonneg_left hsum_le (Real.mul_pos hAp hBp).1
      rw [Real.mul_one, ← finSum_smul] at hmul
      have hcongr : finSum n (fun k => (A * B) * ((Real.abs (a k) / A) * (Real.abs (b k) / B))) =
                    finSum n (fun k => Real.abs (a k * b k)) :=
        finSum_congr fun k _ => by
          rw [Real.abs_mul]
          change (A * B) * ((Real.abs (a k) * Real.inv A) * (Real.abs (b k) * Real.inv B)) = _
          calc (A * B) * ((Real.abs (a k) * Real.inv A) * (Real.abs (b k) * Real.inv B))
              = (A * Real.inv A) * (B * Real.inv B) * (Real.abs (a k) * Real.abs (b k)) := by grind
            _ = 1 * 1 * (Real.abs (a k) * Real.abs (b k)) := by
                  rw [Real.mul_inv_cancel (Ne.symm hAp.2), Real.mul_inv_cancel (Ne.symm hBp.2)]
            _ = Real.abs (a k) * Real.abs (b k) := by grind
      rw [hcongr] at hmul; exact hmul

-- Hölder's inequality for infinite series!
theorem holder_tsum {a b : Nat → Real} {p : Real} (hp : 1 < p)
    (ha : Summable (fun k => Real.rpow (Real.abs (a k)) p))
    (hb : Summable (fun k => Real.rpow (Real.abs (b k)) (conjExp p))) :
    Summable (fun k => Real.abs (a k * b k)) ∧
    tsum (fun k => Real.abs (a k * b k)) ≤
      Real.rpow (tsum (fun k => Real.rpow (Real.abs (a k)) p)) (1 / p) *
      Real.rpow (tsum (fun k => Real.rpow (Real.abs (b k)) (conjExp p))) (1 / conjExp p) := by
  have hp0 : 0 < p := by grind
  have hq0 : 0 < conjExp p := by have := conjExp_gt_one hp; grind
  have h1p_nn : 0 ≤ 1 / p := (Real.div_pos Real.zero_lt_one hp0).1
  have h1q_nn : 0 ≤ 1 / conjExp p := (Real.div_pos Real.zero_lt_one hq0).1
  have hbound : ∀ n, finSum n (fun k => Real.abs (a k * b k)) ≤
      Real.rpow (tsum (fun k => Real.rpow (Real.abs (a k)) p)) (1 / p) *
      Real.rpow (tsum (fun k => Real.rpow (Real.abs (b k)) (conjExp p))) (1 / conjExp p) := by
    intro n
    have h1 := holder_finSum n a b hp
    have hfa := finSum_le_tsum (fun k => Real.rpow_nonneg _ _) ha n
    have hfb := finSum_le_tsum (fun k => Real.rpow_nonneg _ _) hb n
    have hna : 0 ≤ finSum n (fun k => Real.rpow (Real.abs (a k)) p) :=
      finSum_nonneg n (fun k _ => Real.rpow_nonneg _ _)
    have hnb : 0 ≤ finSum n (fun k => Real.rpow (Real.abs (b k)) (conjExp p)) :=
      finSum_nonneg n (fun k _ => Real.rpow_nonneg _ _)
    have hra := Real.rpow_mono hna hfa h1p_nn
    have hrb := Real.rpow_mono hnb hfb h1q_nn
    exact Real.le_trans h1 (Real.le_trans
      (Real.mul_le_mul_of_nonneg_right hra (Real.rpow_nonneg _ _))
      (Real.mul_le_mul_of_nonneg_left hrb (Real.rpow_nonneg _ _)))
  have hsum : Summable (fun k => Real.abs (a k * b k)) :=
    Summable.of_nonneg_bounded (fun k => Real.abs_nonneg _) ⟨_, hbound⟩
  exact ⟨hsum, tsum_le_of_finSum_le hsum hbound⟩

-- Minkowski's inequality for finite sums!
theorem minkowski_finSum (n : Nat) (a b : Nat → Real) {p : Real} (hp : 1 < p) :
    Real.rpow (finSum n (fun k => Real.rpow (Real.abs (a k + b k)) p)) (1 / p) ≤
    Real.rpow (finSum n (fun k => Real.rpow (Real.abs (a k)) p)) (1 / p) +
    Real.rpow (finSum n (fun k => Real.rpow (Real.abs (b k)) p)) (1 / p) := by
  let q := conjExp p
  have hp0 : 0 < p := by grind
  have hq0 : 0 < q := by have := conjExp_gt_one hp; grind
  have hpq : 1 / p + 1 / q = 1 := conjExp_inv_add hp
  let S := finSum n (fun k => Real.rpow (Real.abs (a k + b k)) p)
  have hS_nn : 0 ≤ S := finSum_nonneg n (fun k _ => Real.rpow_nonneg _ _)
  by_cases hS0 : S = 0
  · change Real.rpow S (1 / p) ≤ _
    rw [hS0, Real.rpow_zero_left]
    have h1 := Real.rpow_nonneg (finSum n (fun k => Real.rpow (Real.abs (a k)) p)) (1 / p)
    have h2 := Real.rpow_nonneg (finSum n (fun k => Real.rpow (Real.abs (b k)) p)) (1 / p)
    grind
  · have hSp : 0 < S := ⟨hS_nn, Ne.symm hS0⟩
    -- Write |a k + b k|^p ≤ (|a k| + |b k|) * |a k + b k|^(p - 1)
    have hsplit : S ≤ finSum n (fun k => Real.abs (a k * Real.rpow (Real.abs (a k + b k)) (p - 1))) +
                      finSum n (fun k => Real.abs (b k * Real.rpow (Real.abs (a k + b k)) (p - 1))) := by
      rw [← finSum_add]
      refine finSum_le_finSum n fun k _ => ?_
      rw [Real.abs_mul, Real.abs_mul, Real.abs_of_nonneg (Real.rpow_nonneg _ _)]
      have htri := Real.abs_add_le (a k) (b k)
      by_cases hab0 : a k + b k = 0
      · rw [hab0, Real.abs_zero, Real.rpow_zero_left]
        have h1 := Real.mul_nonneg (Real.abs_nonneg (a k)) (Real.rpow_nonneg (0 : Real) (p - 1))
        have h2 := Real.mul_nonneg (Real.abs_nonneg (b k)) (Real.rpow_nonneg (0 : Real) (p - 1))
        grind
      · have habp : 0 < Real.abs (a k + b k) :=
          ⟨Real.abs_nonneg _, fun hz => hab0 (Real.abs_eq_zero.mp hz.symm)⟩
        have heq : Real.rpow (Real.abs (a k + b k)) p =
                   Real.abs (a k + b k) * Real.rpow (Real.abs (a k + b k)) (p - 1) := by
          have hp1 : p = 1 + (p - 1) := by grind
          conv => lhs; rw [hp1]
          rw [Real.rpow_add habp, Real.rpow_one_right habp.1]
        rw [heq]
        have hmul := Real.mul_le_mul_of_nonneg_right htri (Real.rpow_nonneg (Real.abs (a k + b k)) (p - 1))
        grind
    have h1 := holder_finSum n a (fun k => Real.rpow (Real.abs (a k + b k)) (p - 1)) hp
    have h2 := holder_finSum n b (fun k => Real.rpow (Real.abs (a k + b k)) (p - 1)) hp
    have hpow_eq : finSum n (fun k => Real.rpow (Real.abs (Real.rpow (Real.abs (a k + b k)) (p - 1))) q) = S := by
      refine finSum_congr fun k _ => ?_
      rw [Real.abs_of_nonneg (Real.rpow_nonneg _ _), Real.rpow_rpow (Real.abs_nonneg _)]
      congr 1
      show (p - 1) * (p / (p - 1)) = p
      exact Real.mul_div_cancel (by grind)
    rw [hpow_eq] at h1 h2
    have hcomb : S ≤ (Real.rpow (finSum n (fun k => Real.rpow (Real.abs (a k)) p)) (1 / p) +
                      Real.rpow (finSum n (fun k => Real.rpow (Real.abs (b k)) p)) (1 / p)) *
                     Real.rpow S (1 / q) := by grind
    have hSq_pos : 0 < Real.rpow S (1 / q) := Real.rpow_pos hSp (1 / q)
    have hdiv := Real.mul_le_mul_of_nonneg_right hcomb (Real.inv_pos hSq_pos).1
    rw [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hSq_pos.2), Real.mul_one] at hdiv
    have hL : S * Real.inv (Real.rpow S (1 / q)) = Real.rpow S (1 / p) := by
      have hmul : Real.rpow S (1 / p) * Real.rpow S (1 / q) = S := by
        rw [← Real.rpow_add hSp, hpq, Real.rpow_one_right hSp.1]
      have h3 := congrArg (· * Real.inv (Real.rpow S (1 / q))) hmul
      rw [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hSq_pos.2), Real.mul_one] at h3
      exact h3.symm
    rw [hL] at hdiv; exact hdiv

-- Minkowski's inequality for infinite series!
theorem minkowski_tsum {a b : Nat → Real} {p : Real} (hp : 1 < p)
    (ha : Summable (fun k => Real.rpow (Real.abs (a k)) p))
    (hb : Summable (fun k => Real.rpow (Real.abs (b k)) p)) :
    Summable (fun k => Real.rpow (Real.abs (a k + b k)) p) ∧
    Real.rpow (tsum (fun k => Real.rpow (Real.abs (a k + b k)) p)) (1 / p) ≤
      Real.rpow (tsum (fun k => Real.rpow (Real.abs (a k)) p)) (1 / p) +
      Real.rpow (tsum (fun k => Real.rpow (Real.abs (b k)) p)) (1 / p) := by
  have hp0 : 0 < p := by grind
  let M := Real.rpow (tsum (fun k => Real.rpow (Real.abs (a k)) p)) (1 / p) +
           Real.rpow (tsum (fun k => Real.rpow (Real.abs (b k)) p)) (1 / p)
  have hM_nn : 0 ≤ M := by
    have := Real.rpow_nonneg (tsum (fun k => Real.rpow (Real.abs (a k)) p)) (1 / p)
    have := Real.rpow_nonneg (tsum (fun k => Real.rpow (Real.abs (b k)) p)) (1 / p)
    grind
  have h1p_nn : 0 ≤ 1 / p := (Real.div_pos Real.zero_lt_one hp0).1
  have hfin_le : ∀ n, Real.rpow (finSum n (fun k => Real.rpow (Real.abs (a k + b k)) p)) (1 / p) ≤ M := by
    intro n
    have h1 := minkowski_finSum n a b hp
    have hfa := Real.rpow_mono (finSum_nonneg n (fun k _ => Real.rpow_nonneg _ _))
      (finSum_le_tsum (fun k => Real.rpow_nonneg _ _) ha n) h1p_nn
    have hfb := Real.rpow_mono (finSum_nonneg n (fun k _ => Real.rpow_nonneg _ _))
      (finSum_le_tsum (fun k => Real.rpow_nonneg _ _) hb n) h1p_nn
    grind
  have hfin_pow : ∀ n, finSum n (fun k => Real.rpow (Real.abs (a k + b k)) p) ≤ Real.rpow M p := by
    intro n
    have h1 := Real.rpow_mono (Real.rpow_nonneg _ _) (hfin_le n) hp0.1
    rw [Real.rpow_rpow (finSum_nonneg n (fun k _ => Real.rpow_nonneg _ _)),
        Real.div_mul_cancel (Ne.symm hp0.2),
        Real.rpow_one_right (finSum_nonneg n (fun k _ => Real.rpow_nonneg _ _))] at h1
    exact h1
  have hsum : Summable (fun k => Real.rpow (Real.abs (a k + b k)) p) :=
    Summable.of_nonneg_bounded (fun k => Real.rpow_nonneg _ _) ⟨Real.rpow M p, hfin_pow⟩
  refine ⟨hsum, ?_⟩
  have htsum_le : tsum (fun k => Real.rpow (Real.abs (a k + b k)) p) ≤ Real.rpow M p :=
    tsum_le_of_finSum_le hsum hfin_pow
  have hnn : 0 ≤ tsum (fun k => Real.rpow (Real.abs (a k + b k)) p) :=
    tsum_nonneg (fun k => Real.rpow_nonneg _ _) hsum
  have h2 := Real.rpow_mono hnn htsum_le h1p_nn
  rw [Real.rpow_rpow hM_nn, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hM_nn] at h2
  exact h2

/-! ============================================================================
    SECTION 3: ZORN'S LEMMA AND REAL HAHN-BANACH THEOREM
    ============================================================================ -/

section Zorn

variable {α : Type u} (le : α → α → Prop)

def IsChain (C : α → Prop) : Prop :=
  ∀ x y, C x → C y → le x y ∨ le y x

def IsWellOrdered (A : α → Prop) : Prop :=
  ∀ B : α → Prop, (∀ x, B x → A x) → (∃ x, B x) →
    ∃ m, B m ∧ ∀ x, B x → le m x

theorem zorn_lemma
    (hle_refl : ∀ x, le x x)
    (hle_trans : ∀ x y z, le x y → le y z → le x z)
    (hle_antisymm : ∀ x y, le x y → le y x → x = y)
    (hchain : ∀ C : α → Prop, IsChain le C → ∃ u, ∀ x, C x → le x u) :
    ∃ m : α, ∀ x, le m x → x = m := by
  exact Classical.byContradiction fun hno => by
    have hsucc_ex : ∀ x : α, ∃ y : α, le x y ∧ y ≠ x := fun x =>
      Classical.byContradiction fun h => hno ⟨x, fun y hxy =>
        Classical.byContradiction fun hne => h ⟨y, hxy, hne⟩⟩
    let succ : α → α := fun x => Classical.choose (hsucc_ex x)
    have hsucc : ∀ x, le x (succ x) ∧ succ x ≠ x := fun x => Classical.choose_spec (hsucc_ex x)
    let strictUb (C : α → Prop) : α :=
      @dite _ (IsChain le C) (Classical.propDecidable _)
        (fun h => succ (Classical.choose (hchain C h)))
        (fun _ => Classical.choose (hchain (fun _ => False) (fun _ _ h => False.elim h)))
    have hstrictUb : ∀ {C : α → Prop}, IsChain le C →
        ∀ x, C x → le x (strictUb C) ∧ x ≠ strictUb C := by
      intro C hC x hx
      unfold strictUb
      rw [dif_pos hC]
      let u := Classical.choose (hchain C hC)
      have hu : ∀ y, C y → le y u := Classical.choose_spec (hchain C hC)
      have hxu : le x u := hu x hx
      have hus : le u (succ u) ∧ succ u ≠ u := hsucc u
      refine ⟨hle_trans x u (succ u) hxu hus.1, fun heq => hus.2 ?_⟩
      exact hle_antisymm (succ u) u (heq ▸ hxu) hus.1
    let lt (x y : α) : Prop := le x y ∧ x ≠ y
    let IsGood (A : α → Prop) : Prop :=
      IsWellOrdered le A ∧ ∀ x, A x → x = strictUb (fun y => A y ∧ lt y x)
    -- Every well-ordered set is a chain
    have hwo_chain : ∀ {A : α → Prop}, IsWellOrdered le A → IsChain le A := by
      intro A hwo x y hx hy
      let ⟨m, hm, hmin⟩ := hwo (fun z => z = x ∨ z = y)
        (fun z hz => hz.elim (fun h => h ▸ hx) (fun h => h ▸ hy)) ⟨x, Or.inl rfl⟩
      cases hm with
      | inl hmx => exact Or.inl (hmx ▸ hmin y (Or.inr rfl))
      | inr hmy => exact Or.inr (hmy ▸ hmin x (Or.inl rfl))
    -- Comparability of good sets: one is an initial segment of the other
    have hcomp : ∀ {A B : α → Prop}, IsGood A → IsGood B →
        (∀ x, A x → B x ∧ ∀ y, B y → lt y x → A y) ∨
        (∀ x, B x → A x ∧ ∀ y, A y → lt y x → B y) := by
      intro A B ⟨hwoA, hgA⟩ ⟨hwoB, hgB⟩
      let I (x : α) : Prop := A x ∧ B x ∧ ∀ y, (A y ∧ lt y x) ↔ (B y ∧ lt y x)
      have hIA : ∀ x, I x → A x := fun _ h => h.1
      have hIB : ∀ x, I x → B x := fun _ h => h.2.1
      -- I is downward closed in A and B
      have hIdownA : ∀ x y, I x → A y → lt y x → I y := by
        intro x y ⟨_, _, hxy⟩ hAy hyx
        have hBy : B y := (hxy y).mp ⟨hAy, hyx⟩ |>.1
        refine ⟨hAy, hBy, fun z => ?_⟩
        constructor
        · intro ⟨hAz, hzy⟩
          have hzx : lt z x := ⟨hle_trans z y x hzy.1 hyx.1, fun heq => by
            subst heq; exact hzy.2 (hle_antisymm z y hzy.1 hyx.1)⟩
          exact ⟨((hxy z).mp ⟨hAz, hzx⟩).1, hzy⟩
        · intro ⟨hBz, hzy⟩
          have hzx : lt z x := ⟨hle_trans z y x hzy.1 hyx.1, fun heq => by
            subst heq; exact hzy.2 (hle_antisymm z y hzy.1 hyx.1)⟩
          exact ⟨((hxy z).mpr ⟨hBz, hzx⟩).1, hzy⟩
      have hIdownB : ∀ x y, I x → B y → lt y x → I y := by
        intro x y hx hBy hyx
        have hAy : A y := ((hx.2.2 y).mpr ⟨hBy, hyx⟩).1
        exact hIdownA x y hx hAy hyx
      by_cases hAsub : ∀ x, A x → I x
      · exact Or.inl fun x hx => ⟨(hAsub x hx).2.1, fun y hBy hyx => ((hAsub x hx).2.2 y).mpr ⟨hBy, hyx⟩ |>.1⟩
      · by_cases hBsub : ∀ x, B x → I x
        · exact Or.inr fun x hx => ⟨(hBsub x hx).1, fun y hAy hyx => ((hBsub x hx).2.2 y).mp ⟨hAy, hyx⟩ |>.1⟩
        · exfalso
          have hexA : ∃ x, A x ∧ ¬I x := Classical.byContradiction fun h => hAsub fun x hx =>
            Classical.byContradiction fun hni => h ⟨x, hx, hni⟩
          have hexB : ∃ x, B x ∧ ¬I x := Classical.byContradiction fun h => hBsub fun x hx =>
            Classical.byContradiction fun hni => h ⟨x, hx, hni⟩
          let ⟨a, ⟨haA, haNI⟩, haMin⟩ := hwoA (fun x => A x ∧ ¬I x) (fun _ h => h.1) hexA
          let ⟨b, ⟨hbB, hbNI⟩, hbMin⟩ := hwoB (fun x => B x ∧ ¬I x) (fun _ h => h.1) hexB
          have hpredA : (fun y => A y ∧ lt y a) = I := by
            funext y; apply propext; constructor
            · intro ⟨hAy, hya⟩
              exact Classical.byContradiction fun hni =>
                hya.2 (hle_antisymm y a hya.1 (haMin y ⟨hAy, hni⟩))
            · intro hIy
              refine ⟨hIy.1, ?_⟩
              cases hwo_chain hwoA y a hIy.1 haA with
              | inl hle => exact ⟨hle, fun heq => haNI (heq ▸ hIy)⟩
              | inr hle =>
                have hne : a ≠ y := fun heq => haNI (heq ▸ hIy)
                exact absurd (hIdownA y a hIy haA ⟨hle, hne⟩) haNI
          have hpredB : (fun y => B y ∧ lt y b) = I := by
            funext y; apply propext; constructor
            · intro ⟨hBy, hyb⟩
              exact Classical.byContradiction fun hni =>
                hyb.2 (hle_antisymm y b hyb.1 (hbMin y ⟨hBy, hni⟩))
            · intro hIy
              refine ⟨hIy.2.1, ?_⟩
              cases hwo_chain hwoB y b hIy.2.1 hbB with
              | inl hle => exact ⟨hle, fun heq => hbNI (heq ▸ hIy)⟩
              | inr hle =>
                have hne : b ≠ y := fun heq => hbNI (heq ▸ hIy)
                exact absurd (hIdownB y b hIy hbB ⟨hle, hne⟩) hbNI
          have hab : a = b := by
            rw [hgA a haA, hgB b hbB, hpredA, hpredB]
          subst hab
          have haI : I a := ⟨haA, hbB, fun y => by
            have h1 : (A y ∧ lt y a) = I y := congrFun hpredA y
            have h2 : (B y ∧ lt y a) = I y := congrFun hpredB y
            rw [h1, h2]⟩
          exact haNI haI
    -- Union U of all good sets is good!
    let U (x : α) : Prop := ∃ A, IsGood A ∧ A x
    have hU_down : ∀ {A : α → Prop}, IsGood A → ∀ x, A x → ∀ y, U y → lt y x → A y := by
      intro A hA x hx y ⟨B, hB, hyB⟩ hyx
      cases hcomp hA hB with
      | inl hAB =>
        have hxB := (hAB x hx).1
        exact (hAB x hx).2 y hyB hyx
      | inr hBA => exact (hBA y hyB).1
    have hU_wo : IsWellOrdered le U := by
      intro B hBU ⟨x0, hx0⟩
      let ⟨A, hA, hx0A⟩ := hBU x0 hx0
      let ⟨m, ⟨hmB, hmA⟩, hmin⟩ := hA.1 (fun z => B z ∧ A z) (fun _ h => h.2) ⟨x0, hx0, hx0A⟩
      refine ⟨m, hmB, fun y hyB => ?_⟩
      let ⟨A', hA', hyA'⟩ := hBU y hyB
      cases hcomp hA hA' with
      | inl hAA' =>
        have hmA' := (hAA' m hmA).1
        cases hwo_chain hA'.1 m y hmA' hyA' with
        | inl hle => exact hle
        | inr hle =>
          by_cases heq : y = m
          · rw [heq]; exact hle_refl m
          · have hyA := (hAA' m hmA).2 y hyA' ⟨hle, heq⟩
            exact hmin y ⟨hyB, hyA⟩
      | inr hA'A => exact hmin y ⟨hyB, (hA'A y hyA').1⟩
    have hU_good : IsGood U := by
      refine ⟨hU_wo, fun x ⟨A, hA, hxA⟩ => ?_⟩
      have hpred : (fun y => U y ∧ lt y x) = (fun y => A y ∧ lt y x) := by
        funext y; apply propext; constructor
        · intro ⟨hyU, hyx⟩; exact ⟨hU_down hA x hxA y hyU hyx, hyx⟩
        · intro ⟨hyA, hyx⟩; exact ⟨⟨A, hA, hyA⟩, hyx⟩
      rw [hpred]; exact hA.2 x hxA
    -- Now u = strictUb U gives a contradiction!
    have hU_chain : IsChain le U := hwo_chain hU_wo
    let u := strictUb U
    have hu_gt : ∀ x, U x → lt x u := fun x hx => hstrictUb hU_chain x hx
    have hu_not : ¬U u := fun hu => (hu_gt u hu).2 rfl
    let U' (x : α) : Prop := U x ∨ x = u
    have hU'_good : IsGood U' := by
      refine ⟨?_, ?_⟩
      · intro B hBU' ⟨x0, hx0⟩
        by_cases hex : ∃ y, B y ∧ U y
        · let ⟨m, ⟨hmB, hmU⟩, hmin⟩ := hU_wo (fun y => B y ∧ U y) (fun _ h => h.2) hex
          refine ⟨m, hmB, fun y hyB => ?_⟩
          cases hBU' y hyB with
          | inl hyU => exact hmin y ⟨hyB, hyU⟩
          | inr hyu => rw [hyu]; exact (hu_gt m hmU).1
        · refine ⟨u, ?_, fun y hyB => ?_⟩
          · cases hBU' x0 hx0 with
            | inl hx0U => exact absurd ⟨x0, hx0, hx0U⟩ hex
            | inr hx0u => exact hx0u ▸ hx0
          · cases hBU' y hyB with
            | inl hyU => exact absurd ⟨y, hyB, hyU⟩ hex
            | inr hyu => rw [hyu]; exact hle_refl u
      · intro x hx
        cases hx with
        | inl hxU =>
          have hpred : (fun y => U' y ∧ lt y x) = (fun y => U y ∧ lt y x) := by
            funext y; apply propext; constructor
            · intro ⟨hyU', hyx⟩
              cases hyU' with
              | inl hyU => exact ⟨hyU, hyx⟩
              | inr hyu =>
                subst hyu
                have hxu := hu_gt x hxU
                exact absurd (hle_antisymm x u hxu.1 hyx.1) hxu.2
            · intro ⟨hyU, hyx⟩; exact ⟨Or.inl hyU, hyx⟩
          rw [hpred]; exact hU_good.2 x hxU
        | inr hxu =>
          subst hxu
          have hpred : (fun y => U' y ∧ lt y u) = U := by
            funext y; apply propext; constructor
            · intro ⟨hyU', hyu⟩
              cases hyU' with
              | inl hyU => exact hyU
              | inr h => exact absurd h hyu.2
            · intro hyU; exact ⟨Or.inl hyU, hu_gt y hyU⟩
          rw [hpred]
    exact hu_not ⟨U', hU'_good, Or.inr rfl⟩

end Zorn

/-- Real vector space structure. -/
class RealVecSpace (V : Type u) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : Real → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x, smul 1 x = x

theorem RealVecSpace.add_zero {V : Type u} [RealVecSpace V] (x : V) :
    RealVecSpace.add x RealVecSpace.zero = x := by
  rw [RealVecSpace.add_comm, RealVecSpace.zero_add]

theorem RealVecSpace.add_neg_cancel {V : Type u} [RealVecSpace V] (x : V) :
    RealVecSpace.add x (RealVecSpace.neg x) = RealVecSpace.zero := by
  rw [RealVecSpace.add_comm, RealVecSpace.neg_add_cancel]

theorem RealVecSpace.zero_smul {V : Type u} [RealVecSpace V] (x : V) :
    RealVecSpace.smul 0 x = RealVecSpace.zero := by
  have h : RealVecSpace.add (RealVecSpace.smul 0 x) (RealVecSpace.smul 0 x) = RealVecSpace.smul 0 x := by
    rw [← RealVecSpace.add_smul, Real.add_zero]
  have h2 := congrArg (RealVecSpace.add (RealVecSpace.neg (RealVecSpace.smul 0 x))) h
  rw [← RealVecSpace.add_assoc, RealVecSpace.neg_add_cancel, RealVecSpace.zero_add] at h2
  exact h2

theorem RealVecSpace.smul_zero {V : Type u} [RealVecSpace V] (c : Real) :
    RealVecSpace.smul c (RealVecSpace.zero : V) = RealVecSpace.zero := by
  have h : RealVecSpace.add (RealVecSpace.smul c (RealVecSpace.zero : V))
                            (RealVecSpace.smul c (RealVecSpace.zero : V)) =
           RealVecSpace.smul c (RealVecSpace.zero : V) := by
    rw [← RealVecSpace.smul_add, RealVecSpace.zero_add]
  have h2 := congrArg (RealVecSpace.add (RealVecSpace.neg (RealVecSpace.smul c (RealVecSpace.zero : V)))) h
  rw [← RealVecSpace.add_assoc, RealVecSpace.neg_add_cancel, RealVecSpace.zero_add] at h2
  exact h2

theorem RealVecSpace.neg_one_smul {V : Type u} [RealVecSpace V] (x : V) :
    RealVecSpace.smul (-1) x = RealVecSpace.neg x := by
  have h : RealVecSpace.add (RealVecSpace.smul (-1) x) x = RealVecSpace.zero := by
    conv => lhs; rhs; rw [← RealVecSpace.one_smul x]
    rw [← RealVecSpace.add_smul, Real.neg_add_cancel, RealVecSpace.zero_smul]
  have h2 := congrArg (fun z => RealVecSpace.add z (RealVecSpace.neg x)) h
  rw [RealVecSpace.add_assoc, RealVecSpace.add_neg_cancel, RealVecSpace.add_zero, RealVecSpace.zero_add] at h2
  exact h2

theorem RealVecSpace.neg_smul {V : Type u} [RealVecSpace V] (c : Real) (x : V) :
    RealVecSpace.smul (-c) x = RealVecSpace.neg (RealVecSpace.smul c x) := by
  have h : (-c) = (-1) * c := by grind
  rw [h, RealVecSpace.mul_smul, RealVecSpace.neg_one_smul]

/-- Subspace of a real vector space. -/
structure Subspace (V : Type u) [RealVecSpace V] where
  mem : V → Prop
  zero_mem : mem RealVecSpace.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (RealVecSpace.add x y)
  smul_mem : ∀ c {x}, mem x → mem (RealVecSpace.smul c x)

/-- Seminorm on a real vector space. -/
structure Seminorm (V : Type u) [RealVecSpace V] where
  toFun : V → Real
  nonneg : ∀ x, 0 ≤ toFun x
  add_le : ∀ x y, toFun (RealVecSpace.add x y) ≤ toFun x + toFun y
  smul_eq : ∀ c x, toFun (RealVecSpace.smul c x) = Real.abs c * toFun x

/-- Partial extension for Hahn-Banach proof. -/
structure HBExt (V : Type u) [RealVecSpace V] (q : Seminorm V) where
  sub : Subspace V
  fn : V → Real
  map_add : ∀ {x y}, sub.mem x → sub.mem y → fn (RealVecSpace.add x y) = fn x + fn y
  map_smul : ∀ c {x}, sub.mem x → fn (RealVecSpace.smul c x) = c * fn x
  dom : ∀ {x}, sub.mem x → fn x ≤ q.toFun x

def HBExt.le {V : Type u} [RealVecSpace V] {q : Seminorm V} (e1 e2 : HBExt V q) : Prop :=
  (∀ x, e1.sub.mem x → e2.sub.mem x) ∧ (∀ x, e1.sub.mem x → e1.fn x = e2.fn x)

/-- One-step extension of a dominated linear functional to span(W, v). -/
theorem hahn_banach_step {V : Type u} [RealVecSpace V] {q : Seminorm V}
    (e : HBExt V q) (v : V) (hv : ¬e.sub.mem v) :
    ∃ e' : HBExt V q, HBExt.le e e' ∧ e'.sub.mem v := by
  -- For all w1, w2 ∈ W: f(w1) + f(w2) = f(w1 + w2) ≤ q(w1 + w2) = q((w1 - v) + (w2 + v)) ≤ q(w1 - v) + q(w2 + v)
  -- So f(w1) - q(w1 - v) ≤ q(w2 + v) - f(w2)
  have hineq : ∀ w1 w2, e.sub.mem w1 → e.sub.mem w2 →
      e.fn w1 - q.toFun (RealVecSpace.add w1 (RealVecSpace.neg v)) ≤
      q.toFun (RealVecSpace.add w2 v) - e.fn w2 := by
    intro w1 w2 hw1 hw2
    have h1 := e.dom (e.sub.add_mem hw1 hw2)
    rw [e.map_add hw1 hw2] at h1
    have hsp : RealVecSpace.add w1 w2 =
        RealVecSpace.add (RealVecSpace.add w1 (RealVecSpace.neg v)) (RealVecSpace.add w2 v) := by
      calc RealVecSpace.add w1 w2
          = RealVecSpace.add w1 (RealVecSpace.add RealVecSpace.zero w2) := by rw [RealVecSpace.zero_add]
        _ = RealVecSpace.add w1 (RealVecSpace.add (RealVecSpace.add (RealVecSpace.neg v) v) w2) := by
              rw [RealVecSpace.neg_add_cancel]
        _ = RealVecSpace.add (RealVecSpace.add w1 (RealVecSpace.neg v)) (RealVecSpace.add v w2) := by
              rw [RealVecSpace.add_assoc, RealVecSpace.add_assoc]
        _ = RealVecSpace.add (RealVecSpace.add w1 (RealVecSpace.neg v)) (RealVecSpace.add w2 v) := by
              rw [RealVecSpace.add_comm v w2]
    rw [hsp] at h1
    have htri := q.add_le (RealVecSpace.add w1 (RealVecSpace.neg v)) (RealVecSpace.add w2 v)
    grind
  let S (r : Real) : Prop := ∃ w, e.sub.mem w ∧ r = e.fn w - q.toFun (RealVecSpace.add w (RealVecSpace.neg v))
  have hneS : ∃ r, S r := ⟨e.fn RealVecSpace.zero - q.toFun (RealVecSpace.add RealVecSpace.zero (RealVecSpace.neg v)),
    RealVecSpace.zero, e.sub.zero_mem, rfl⟩
  have hbddS : ∃ M, IsUpperBound S M :=
    ⟨q.toFun (RealVecSpace.add RealVecSpace.zero v) - e.fn RealVecSpace.zero,
     fun r ⟨w, hw, hr⟩ => hr ▸ hineq w RealVecSpace.zero hw e.sub.zero_mem⟩
  let α := Real.sSup S
  have hα_ge : ∀ w, e.sub.mem w → e.fn w - q.toFun (RealVecSpace.add w (RealVecSpace.neg v)) ≤ α :=
    fun w hw => Real.le_sSup hbddS ⟨w, hw, rfl⟩
  have hα_le : ∀ w, e.sub.mem w → α ≤ q.toFun (RealVecSpace.add w v) - e.fn w :=
    fun w hw => Real.sSup_le hneS fun r ⟨w1, hw1, hr⟩ => hr ▸ hineq w1 w hw1 hw
  -- Uniqueness of representation w + c • v
  have huniq : ∀ w1 w2 c1 c2, e.sub.mem w1 → e.sub.mem w2 →
      RealVecSpace.add w1 (RealVecSpace.smul c1 v) = RealVecSpace.add w2 (RealVecSpace.smul c2 v) →
      w1 = w2 ∧ c1 = c2 := by
    intro w1 w2 c1 c2 hw1 hw2 heq
    have hdiff : RealVecSpace.smul (c1 - c2) v = RealVecSpace.add w2 (RealVecSpace.neg w1) := by
      have h1 := congrArg (fun z => RealVecSpace.add (RealVecSpace.neg w1) (RealVecSpace.add z (RealVecSpace.neg (RealVecSpace.smul c2 v)))) heq
      have hL : RealVecSpace.add (RealVecSpace.neg w1)
                  (RealVecSpace.add (RealVecSpace.add w1 (RealVecSpace.smul c1 v)) (RealVecSpace.neg (RealVecSpace.smul c2 v))) =
                RealVecSpace.smul (c1 - c2) v := by
        rw [RealVecSpace.add_assoc w1, ← RealVecSpace.add_assoc (RealVecSpace.neg w1) w1,
            RealVecSpace.neg_add_cancel, RealVecSpace.zero_add, ← RealVecSpace.neg_smul,
            ← RealVecSpace.add_smul]; rfl
      have hR : RealVecSpace.add (RealVecSpace.neg w1)
                  (RealVecSpace.add (RealVecSpace.add w2 (RealVecSpace.smul c2 v)) (RealVecSpace.neg (RealVecSpace.smul c2 v))) =
                RealVecSpace.add w2 (RealVecSpace.neg w1) := by
        rw [RealVecSpace.add_assoc w2, RealVecSpace.add_neg_cancel, RealVecSpace.add_zero, RealVecSpace.add_comm]
      rw [hL, hR] at h1; exact h1
    have hc : c1 = c2 := Classical.byContradiction fun hne => by
      have hne0 : c1 - c2 ≠ 0 := by grind
      have hv_mem : e.sub.mem v := by
        have hv_eq : v = RealVecSpace.smul (Real.inv (c1 - c2)) (RealVecSpace.add w2 (RealVecSpace.neg w1)) := by
          rw [← hdiff, ← RealVecSpace.mul_smul, Real.inv_mul_cancel hne0, RealVecSpace.one_smul]
        rw [hv_eq]
        exact e.sub.smul_mem _ (e.sub.add_mem hw2 (by rw [← RealVecSpace.neg_one_smul]; exact e.sub.smul_mem _ hw1))
      exact hv hv_mem
    subst hc
    have hw : w1 = w2 := by
      have h1 := congrArg (fun z => RealVecSpace.add z (RealVecSpace.neg (RealVecSpace.smul c1 v))) heq
      rw [RealVecSpace.add_assoc, RealVecSpace.add_neg_cancel, RealVecSpace.add_zero,
          RealVecSpace.add_assoc, RealVecSpace.add_neg_cancel, RealVecSpace.add_zero] at h1
      exact h1
    exact ⟨hw, rfl⟩
  let W' : Subspace V := {
    mem := fun x => ∃ w c, e.sub.mem w ∧ x = RealVecSpace.add w (RealVecSpace.smul c v)
    zero_mem := ⟨RealVecSpace.zero, 0, e.sub.zero_mem, by
      rw [RealVecSpace.zero_smul, RealVecSpace.zero_add]⟩
    add_mem := fun ⟨w1, c1, hw1, hx1⟩ ⟨w2, c2, hw2, hx2⟩ =>
      ⟨RealVecSpace.add w1 w2, c1 + c2, e.sub.add_mem hw1 hw2, by
        rw [hx1, hx2, RealVecSpace.add_smul]
        rw [RealVecSpace.add_assoc, ← RealVecSpace.add_assoc (RealVecSpace.smul c1 v),
            RealVecSpace.add_comm (RealVecSpace.smul c1 v) w2, RealVecSpace.add_assoc w2,
            ← RealVecSpace.add_assoc]⟩
    smul_mem := fun a _ ⟨w, c, hw, hx⟩ =>
      ⟨RealVecSpace.smul a w, a * c, e.sub.smul_mem a hw, by
        rw [hx, RealVecSpace.smul_add, RealVecSpace.mul_smul]⟩
  }
  let fn' (x : V) : Real :=
    @dite _ (W'.mem x) (Classical.propDecidable _)
      (fun h => e.fn (Classical.choose h) + Classical.choose (Classical.choose_spec h) * α)
      (fun _ => 0)
  have hfn'_eq : ∀ w c, e.sub.mem w → fn' (RealVecSpace.add w (RealVecSpace.smul c v)) = e.fn w + c * α := by
    intro w c hw
    have hmem : W'.mem (RealVecSpace.add w (RealVecSpace.smul c v)) := ⟨w, c, hw, rfl⟩
    unfold fn'; rw [dif_pos hmem]
    let w' := Classical.choose hmem
    let c' := Classical.choose (Classical.choose_spec hmem)
    have hspec := Classical.choose_spec (Classical.choose_spec hmem)
    have ⟨heqw, heqc⟩ := huniq w' w c' c hspec.1 hw hspec.2.symm
    change e.fn w' + c' * α = e.fn w + c * α
    rw [heqw, heqc]
  refine ⟨{
    sub := W'
    fn := fn'
    map_add := fun ⟨w1, c1, hw1, hx1⟩ ⟨w2, c2, hw2, hx2⟩ => by
      rw [hx1, hx2, hfn'_eq w1 c1 hw1, hfn'_eq w2 c2 hw2]
      have hcomb : RealVecSpace.add (RealVecSpace.add w1 (RealVecSpace.smul c1 v))
                                    (RealVecSpace.add w2 (RealVecSpace.smul c2 v)) =
                   RealVecSpace.add (RealVecSpace.add w1 w2) (RealVecSpace.smul (c1 + c2) v) := by
        rw [RealVecSpace.add_smul, RealVecSpace.add_assoc, ← RealVecSpace.add_assoc (RealVecSpace.smul c1 v),
            RealVecSpace.add_comm (RealVecSpace.smul c1 v) w2, RealVecSpace.add_assoc w2,
            ← RealVecSpace.add_assoc]
      rw [hcomb, hfn'_eq _ _ (e.sub.add_mem hw1 hw2), e.map_add hw1 hw2]; grind
    map_smul := fun a _ ⟨w, c, hw, hx⟩ => by
      rw [hx, RealVecSpace.smul_add, ← RealVecSpace.mul_smul,
          hfn'_eq _ _ (e.sub.smul_mem a hw), hfn'_eq w c hw, e.map_smul a hw]; grind
    dom := fun ⟨w, c, hw, hx⟩ => by
      rw [hx, hfn'_eq w c hw]
      by_cases hc0 : c = 0
      · subst hc0; rw [RealVecSpace.zero_smul, RealVecSpace.add_zero]
        have := e.dom hw; grind
      · by_cases hcpos : 0 < c
        · have h1 := hα_le (RealVecSpace.smul (Real.inv c) w) (e.sub.smul_mem _ hw)
          rw [e.map_smul (Real.inv c) hw] at h1
          have h2 := Real.mul_le_mul_of_nonneg_left h1 hcpos.1
          have hq : c * q.toFun (RealVecSpace.add (RealVecSpace.smul (Real.inv c) w) v) =
                    q.toFun (RealVecSpace.add w (RealVecSpace.smul c v)) := by
            calc c * q.toFun (RealVecSpace.add (RealVecSpace.smul (Real.inv c) w) v)
                = Real.abs c * q.toFun (RealVecSpace.add (RealVecSpace.smul (Real.inv c) w) v) := by
                    rw [Real.abs_of_nonneg hcpos.1]
              _ = q.toFun (RealVecSpace.smul c (RealVecSpace.add (RealVecSpace.smul (Real.inv c) w) v)) :=
                    (q.smul_eq c _).symm
              _ = q.toFun (RealVecSpace.add w (RealVecSpace.smul c v)) := by
                    rw [RealVecSpace.smul_add, ← RealVecSpace.mul_smul, Real.mul_inv_cancel hc0, RealVecSpace.one_smul]
          have hL : c * (Real.inv c * e.fn w) = e.fn w := by
            rw [← Real.mul_assoc, Real.mul_inv_cancel hc0, Real.one_mul]
          grind
        · have hcneg : 0 < -c := by grind
          have h1 := hα_ge (RealVecSpace.smul (Real.inv (-c)) w) (e.sub.smul_mem _ hw)
          rw [e.map_smul (Real.inv (-c)) hw] at h1
          have h2 := Real.mul_le_mul_of_nonneg_left h1 hcneg.1
          have hq : (-c) * q.toFun (RealVecSpace.add (RealVecSpace.smul (Real.inv (-c)) w) (RealVecSpace.neg v)) =
                    q.toFun (RealVecSpace.add w (RealVecSpace.smul c v)) := by
            calc (-c) * q.toFun (RealVecSpace.add (RealVecSpace.smul (Real.inv (-c)) w) (RealVecSpace.neg v))
                = Real.abs (-c) * q.toFun (RealVecSpace.add (RealVecSpace.smul (Real.inv (-c)) w) (RealVecSpace.neg v)) := by
                    rw [Real.abs_of_nonneg hcneg.1]
              _ = q.toFun (RealVecSpace.smul (-c) (RealVecSpace.add (RealVecSpace.smul (Real.inv (-c)) w) (RealVecSpace.neg v))) :=
                    (q.smul_eq (-c) _).symm
              _ = q.toFun (RealVecSpace.add w (RealVecSpace.smul c v)) := by
                    rw [RealVecSpace.smul_add, ← RealVecSpace.mul_smul,
                        Real.mul_inv_cancel (Ne.symm hcneg.2), RealVecSpace.one_smul]
                    congr 1
                    rw [← RealVecSpace.neg_one_smul v, ← RealVecSpace.mul_smul]
                    congr 1; grind
          have hL : (-c) * (Real.inv (-c) * e.fn w) = e.fn w := by
            rw [← Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hcneg.2), Real.one_mul]
          grind
  }, ?_, ⟨RealVecSpace.zero, 1, e.sub.zero_mem, by rw [RealVecSpace.one_smul, RealVecSpace.zero_add]⟩⟩
  refine ⟨fun w hw => ⟨w, 0, hw, by rw [RealVecSpace.zero_smul, RealVecSpace.add_zero]⟩, fun w hw => ?_⟩
  have h1 := hfn'_eq w 0 hw
  rw [RealVecSpace.zero_smul, RealVecSpace.add_zero] at h1
  grind

/-- Real Hahn-Banach Theorem! -/
theorem hahn_banach {V : Type u} [RealVecSpace V] (q : Seminorm V)
    (W : Subspace V) (f0 : V → Real)
    (hf0_add : ∀ {x y}, W.mem x → W.mem y → f0 (RealVecSpace.add x y) = f0 x + f0 y)
    (hf0_smul : ∀ c {x}, W.mem x → f0 (RealVecSpace.smul c x) = c * f0 x)
    (hf0_dom : ∀ {x}, W.mem x → f0 x ≤ q.toFun x) :
    ∃ f : V → Real,
      (∀ x y, f (RealVecSpace.add x y) = f x + f y) ∧
      (∀ c x, f (RealVecSpace.smul c x) = c * f x) ∧
      (∀ x, W.mem x → f x = f0 x) ∧
      (∀ x, Real.abs (f x) ≤ q.toFun x) := by
  let e0 : HBExt V q := ⟨W, f0, hf0_add, hf0_smul, hf0_dom⟩
  let P := { e : HBExt V q // HBExt.le e0 e }
  let ple (a b : P) : Prop := HBExt.le a.1 b.1
  -- Quotient/canonicalize fn outside sub so antisymmetry holds!
  let canon (e : HBExt V q) : HBExt V q := {
    sub := e.sub
    fn := fun x => @ite _ (e.sub.mem x) (Classical.propDecidable _) (e.fn x) 0
    map_add := fun {x y} hx hy => by simp only [hx, hy, e.sub.add_mem hx hy, ↓reduceIte]; exact e.map_add hx hy
    map_smul := fun c {x} hx => by simp only [hx, e.sub.smul_mem c hx, ↓reduceIte]; exact e.map_smul c hx
    dom := fun {x} hx => by simp only [hx, ↓reduceIte]; exact e.dom hx
  }
  let PC := { e : HBExt V q // HBExt.le e0 e ∧ ∀ x, ¬e.sub.mem x → e.fn x = 0 }
  let pcle (a b : PC) : Prop := HBExt.le a.1 b.1
  have hrefl : ∀ a : PC, pcle a a := fun _ => ⟨fun _ h => h, fun _ _ => rfl⟩
  have htrans : ∀ a b c : PC, pcle a b → pcle b c → pcle a c := fun _ _ _ hab hbc =>
    ⟨fun x hx => hbc.1 x (hab.1 x hx), fun x hx => (hab.2 x hx).trans (hbc.2 x (hab.1 x hx))⟩
  have hantisymm : ∀ a b : PC, pcle a b → pcle b a → a = b := by
    intro ⟨a, ha0, haZ⟩ ⟨b, hb0, hbZ⟩ hab hba
    have hsub : a.sub = b.sub := by
      cases a; cases b; simp only [HBExt.sub] at *
      rename_i sa fa _ _ _ sb fb _ _ _
      cases sa; cases sb; congr; funext x; exact propext ⟨hab.1 x, hba.1 x⟩
    have hfn : a.fn = b.fn := by
      funext x
      by_cases hx : a.sub.mem x
      · exact hab.2 x hx
      · have hxb : ¬b.sub.mem x := fun h => hx (hba.1 x h)
        rw [haZ x hx, hbZ x hxb]
    cases a; cases b; simp only at hsub hfn; subst hsub; subst hfn; rfl
  have hchain : ∀ C : PC → Prop, IsChain pcle C → ∃ u : PC, ∀ a, C a → pcle a u := by
    intro C hC
    by_cases hne : ∃ a, C a
    · let memU (x : V) : Prop := ∃ a : PC, C a ∧ a.1.sub.mem x
      let subU : Subspace V := {
        mem := memU
        zero_mem := let ⟨a, ha⟩ := hne; ⟨a, ha, a.1.sub.zero_mem⟩
        add_mem := fun ⟨a, haC, hxa⟩ ⟨b, hbC, hyb⟩ =>
          match hC a b haC hbC with
          | Or.inl hab => ⟨b, hbC, b.1.sub.add_mem (hab.1 _ hxa) hyb⟩
          | Or.inr hba => ⟨a, haC, a.1.sub.add_mem hxa (hba.1 _ hyb)⟩
        smul_mem := fun c _ ⟨a, haC, hxa⟩ => ⟨a, haC, a.1.sub.smul_mem c hxa⟩
      }
      let fnU (x : V) : Real :=
        @dite _ (memU x) (Classical.propDecidable _)
          (fun h => (Classical.choose h).1.fn x) (fun _ => 0)
      have hfnU_eq : ∀ (a : PC), C a → ∀ x, a.1.sub.mem x → fnU x = a.1.fn x := by
        intro a haC x hxa
        have hmem : memU x := ⟨a, haC, hxa⟩
        unfold fnU; rw [dif_pos hmem]
        let b := Classical.choose hmem
        have hb := Classical.choose_spec hmem
        cases hC a b haC hb.1 with
        | inl hab => exact (hab.2 x hxa).symm
        | inr hba => exact hba.2 x hb.2
      let eU : HBExt V q := {
        sub := subU
        fn := fnU
        map_add := fun ⟨a, haC, hxa⟩ ⟨b, hbC, hyb⟩ => by
          cases hC a b haC hbC with
          | inl hab =>
            have hxb := hab.1 _ hxa
            rw [hfnU_eq b hbC _ (b.1.sub.add_mem hxb hyb),
                hfnU_eq b hbC _ hxb, hfnU_eq b hbC _ hyb]
            exact b.1.map_add hxb hyb
          | inr hba =>
            have hya := hba.1 _ hyb
            rw [hfnU_eq a haC _ (a.1.sub.add_mem hxa hya),
                hfnU_eq a haC _ hxa, hfnU_eq a haC _ hya]
            exact a.1.map_add hxa hya
        map_smul := fun c _ ⟨a, haC, hxa⟩ => by
          rw [hfnU_eq a haC _ (a.1.sub.smul_mem c hxa), hfnU_eq a haC _ hxa]
          exact a.1.map_smul c hxa
        dom := fun ⟨a, haC, hxa⟩ => by
          rw [hfnU_eq a haC _ hxa]; exact a.1.dom hxa
      }
      have he0U : HBExt.le e0 eU :=
        let ⟨a, haC⟩ := hne
        ⟨fun x hx => ⟨a, haC, a.2.1.1 x hx⟩,
         fun x hx => (a.2.1.2 x hx).trans (hfnU_eq a haC x (a.2.1.1 x hx)).symm⟩
      have hZU : ∀ x, ¬eU.sub.mem x → eU.fn x = 0 := fun x hx => by
        change fnU x = 0; unfold fnU; rw [dif_neg hx]
      exact ⟨⟨eU, he0U, hZU⟩, fun a haC => ⟨fun x hx => ⟨a, haC, hx⟩, fun x hx => (hfnU_eq a haC x hx).symm⟩⟩
    · refine ⟨⟨canon e0, ⟨fun _ h => h, fun x hx => by simp [canon, hx]⟩,
                fun x hx => by
                  change (@ite _ (e0.sub.mem x) (Classical.propDecidable _) (e0.fn x) 0) = 0
                  split
                  · exact absurd ‹_› hx
                  · rfl⟩,
              fun a haC => absurd ⟨a, haC⟩ hne⟩
  let ⟨m, hm⟩ := zorn_lemma pcle hrefl htrans hantisymm hchain
  have hfull : ∀ x : V, m.1.sub.mem x := fun x => Classical.byContradiction fun hnot => by
    let ⟨e', he', hxm⟩ := hahn_banach_step m.1 x hnot
    let e'c := canon e'
    have hme'c : HBExt.le m.1 e'c := ⟨he'.1, fun y hy => by
      have hy' := he'.1 y hy; simp only [e'c, canon, hy', ↓reduceIte]; exact he'.2 y hy⟩
    have he0e'c : HBExt.le e0 e'c := ⟨fun y hy => hme'c.1 y (m.2.1.1 y hy),
      fun y hy => (m.2.1.2 y hy).trans (hme'c.2 y (m.2.1.1 y hy))⟩
    let p' : PC := ⟨e'c, he0e'c, fun y hy => by
      change (@ite _ (e'.sub.mem y) (Classical.propDecidable _) (e'.fn y) 0) = 0
      split
      · exact absurd ‹_› hy
      · rfl⟩
    have heq : p' = m := hm p' hme'c
    have hxm' : m.1.sub.mem x := heq ▸ hxm
    exact hnot hxm'
  refine ⟨m.1.fn, fun x y => m.1.map_add (hfull x) (hfull y),
    fun c x => m.1.map_smul c (hfull x),
    fun x hx => (m.2.1.2 x hx).symm,
    fun x => ?_⟩
  rw [Real.abs_le]
  refine ⟨?_, m.1.dom (hfull x)⟩
  have h1 := m.1.dom (hfull (RealVecSpace.neg x))
  rw [← RealVecSpace.neg_one_smul x, m.1.map_smul (-1) (hfull x), q.smul_eq,
      Real.abs_neg, Real.abs_of_nonneg Real.zero_lt_one.1] at h1
  grind

/-! ============================================================================
    SECTION 4: BANACH SPACES, BOUNDED LINEAR OPERATORS, DUALS, SERIES, FINITE-RANK
    ============================================================================ -/

/-- A real Banach space (complete real normed vector space). -/
structure BanachSpace where
  carrier : Type u
  vec : RealVecSpace carrier
  norm : carrier → Real
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_eq_zero : ∀ x, norm x = 0 ↔ x = vec.zero
  norm_smul : ∀ c x, norm (vec.smul c x) = Real.abs c * norm x
  norm_add_le : ∀ x y, norm (vec.add x y) ≤ norm x + norm y
  complete : ∀ u : Nat → carrier,
    (∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → norm (vec.add (u m) (vec.neg (u n))) ≤ ε) →
    ∃ x : carrier, ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → norm (vec.add (u n) (vec.neg x)) ≤ ε

attribute [instance] BanachSpace.vec

def BanachSpace.sub (X : BanachSpace) (x y : X.carrier) : X.carrier :=
  X.vec.add x (X.vec.neg y)

theorem BanachSpace.norm_zero (X : BanachSpace) : X.norm X.vec.zero = 0 :=
  (X.norm_eq_zero X.vec.zero).mpr rfl

theorem BanachSpace.norm_neg (X : BanachSpace) (x : X.carrier) : X.norm (X.vec.neg x) = X.norm x := by
  rw [← RealVecSpace.neg_one_smul, X.norm_smul, Real.abs_neg, Real.abs_of_nonneg Real.zero_lt_one.1, Real.one_mul]

theorem BanachSpace.norm_sub_comm (X : BanachSpace) (x y : X.carrier) :
    X.norm (X.sub x y) = X.norm (X.sub y x) := by
  have h : X.sub x y = X.vec.neg (X.sub y x) := by
    unfold BanachSpace.sub
    symm
    rw [← RealVecSpace.neg_one_smul (X.vec.add y (X.vec.neg x)), RealVecSpace.smul_add,
        RealVecSpace.neg_one_smul, ← RealVecSpace.neg_one_smul x, ← RealVecSpace.mul_smul]
    have h1 : (-1 : Real) * (-1) = 1 := by grind
    rw [h1, RealVecSpace.one_smul, RealVecSpace.add_comm]
  rw [h, X.norm_neg]

theorem BanachSpace.norm_sub_le (X : BanachSpace) (x y z : X.carrier) :
    X.norm (X.sub x z) ≤ X.norm (X.sub x y) + X.norm (X.sub y z) := by
  have h : X.sub x z = X.vec.add (X.sub x y) (X.sub y z) := by
    unfold BanachSpace.sub
    calc X.vec.add x (X.vec.neg z)
        = X.vec.add x (X.vec.add X.vec.zero (X.vec.neg z)) := by rw [RealVecSpace.zero_add]
      _ = X.vec.add x (X.vec.add (X.vec.add (X.vec.neg y) y) (X.vec.neg z)) := by
            rw [RealVecSpace.neg_add_cancel]
      _ = X.vec.add (X.vec.add x (X.vec.neg y)) (X.vec.add y (X.vec.neg z)) := by
            rw [RealVecSpace.add_assoc, RealVecSpace.add_assoc]
  rw [h]; exact X.norm_add_le _ _

/-- Real numbers as a Banach space. -/
noncomputable def RealBanach : BanachSpace where
  carrier := Real
  vec := {
    zero := 0
    add := (· + ·)
    neg := (- ·)
    smul := (· * ·)
    add_assoc := Real.add_assoc
    add_comm := Real.add_comm
    zero_add := Real.zero_add
    neg_add_cancel := Real.neg_add_cancel
    smul_add := Real.left_distrib
    add_smul := fun a b x => by grind
    mul_smul := Real.mul_assoc
    one_smul := Real.one_mul
  }
  norm := Real.abs
  norm_nonneg := Real.abs_nonneg
  norm_eq_zero := fun _ => Real.abs_eq_zero
  norm_smul := Real.abs_mul
  norm_add_le := Real.abs_add_le
  complete := fun u hu => IsCauchyR.converges hu

/-- Bounded linear operator between Banach spaces. -/
structure BoundedLinearMap (X Y : BanachSpace) where
  toFun : X.carrier → Y.carrier
  map_add : ∀ x y, toFun (X.vec.add x y) = Y.vec.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (X.vec.smul c x) = Y.vec.smul c (toFun x)
  bdd : ∃ C : Real, 0 ≤ C ∧ ∀ x, Y.norm (toFun x) ≤ C * X.norm x

theorem BoundedLinearMap.ext {X Y : BanachSpace} {T S : BoundedLinearMap X Y}
    (h : ∀ x, T.toFun x = S.toFun x) : T = S := by
  cases T; cases S; simp only at h; congr; funext x; exact h x

theorem BoundedLinearMap.map_zero {X Y : BanachSpace} (T : BoundedLinearMap X Y) :
    T.toFun X.vec.zero = Y.vec.zero := by
  have h := T.map_smul 0 X.vec.zero
  rw [RealVecSpace.zero_smul, RealVecSpace.zero_smul] at h; exact h

theorem BoundedLinearMap.map_neg {X Y : BanachSpace} (T : BoundedLinearMap X Y) (x : X.carrier) :
    T.toFun (X.vec.neg x) = Y.vec.neg (T.toFun x) := by
  rw [← RealVecSpace.neg_one_smul, T.map_smul, RealVecSpace.neg_one_smul]

theorem BoundedLinearMap.map_sub {X Y : BanachSpace} (T : BoundedLinearMap X Y) (x y : X.carrier) :
    T.toFun (X.sub x y) = Y.sub (T.toFun x) (T.toFun y) := by
  unfold BanachSpace.sub; rw [T.map_add, T.map_neg]

noncomputable def BoundedLinearMap.opNorm {X Y : BanachSpace} (T : BoundedLinearMap X Y) : Real :=
  Real.sSup (fun r => ∃ x : X.carrier, X.norm x ≤ 1 ∧ r = Y.norm (T.toFun x))

theorem BoundedLinearMap.opNorm_nonneg {X Y : BanachSpace} (T : BoundedLinearMap X Y) :
    0 ≤ T.opNorm := by
  let ⟨C, hCnn, hC⟩ := T.bdd
  have hbdd : ∃ M, IsUpperBound (fun r => ∃ x : X.carrier, X.norm x ≤ 1 ∧ r = Y.norm (T.toFun x)) M :=
    ⟨C, fun r ⟨x, hx, hr⟩ => by
      rw [hr]; exact Real.le_trans (hC x) (by have := Real.mul_le_mul_of_nonneg_left hx hCnn; grind)⟩
  have h0 : (0 : Real) ≤ Y.norm (T.toFun X.vec.zero) := Y.norm_nonneg _
  exact Real.le_trans h0 (Real.le_sSup hbdd ⟨X.vec.zero, by rw [X.norm_zero]; exact Real.zero_lt_one.1, rfl⟩)

theorem BoundedLinearMap.opNorm_le {X Y : BanachSpace} (T : BoundedLinearMap X Y) {C : Real}
    (hCnn : 0 ≤ C) (hC : ∀ x, Y.norm (T.toFun x) ≤ C * X.norm x) : T.opNorm ≤ C := by
  refine Real.sSup_le ⟨0, X.vec.zero, by rw [X.norm_zero]; exact Real.zero_lt_one.1, by rw [T.map_zero, Y.norm_zero]⟩ ?_
  intro r ⟨x, hx, hr⟩
  rw [hr]
  exact Real.le_trans (hC x) (by have := Real.mul_le_mul_of_nonneg_left hx hCnn; grind)

theorem BoundedLinearMap.norm_apply_le {X Y : BanachSpace} (T : BoundedLinearMap X Y) (x : X.carrier) :
    Y.norm (T.toFun x) ≤ T.opNorm * X.norm x := by
  let ⟨C, hCnn, hC⟩ := T.bdd
  have hbdd : ∃ M, IsUpperBound (fun r => ∃ y : X.carrier, X.norm y ≤ 1 ∧ r = Y.norm (T.toFun y)) M :=
    ⟨C, fun r ⟨y, hy, hr⟩ => by
      rw [hr]; exact Real.le_trans (hC y) (by have := Real.mul_le_mul_of_nonneg_left hy hCnn; grind)⟩
  by_cases hx0 : X.norm x = 0
  · have hxeq : x = X.vec.zero := (X.norm_eq_zero x).mp hx0
    rw [hxeq, T.map_zero, Y.norm_zero, X.norm_zero]; grind
  · have hxp : 0 < X.norm x := ⟨X.norm_nonneg x, Ne.symm hx0⟩
    let u := X.vec.smul (Real.inv (X.norm x)) x
    have hu_norm : X.norm u ≤ 1 := by
      rw [X.norm_smul, Real.abs_of_nonneg (Real.inv_pos hxp).1, Real.inv_mul_cancel hx0]
      exact Real.le_refl 1
    have hle : Y.norm (T.toFun u) ≤ T.opNorm := Real.le_sSup hbdd ⟨u, hu_norm, rfl⟩
    rw [T.map_smul, Y.norm_smul, Real.abs_of_nonneg (Real.inv_pos hxp).1] at hle
    have hmul := Real.mul_le_mul_of_nonneg_right hle hxp.1
    have hL : Real.inv (X.norm x) * Y.norm (T.toFun x) * X.norm x = Y.norm (T.toFun x) := by
      calc Real.inv (X.norm x) * Y.norm (T.toFun x) * X.norm x
          = (Real.inv (X.norm x) * X.norm x) * Y.norm (T.toFun x) := by grind
        _ = 1 * Y.norm (T.toFun x) := by rw [Real.inv_mul_cancel hx0]
        _ = Y.norm (T.toFun x) := Real.one_mul _
    rw [hL] at hmul; exact hmul

def BoundedLinearMap.id (X : BanachSpace) : BoundedLinearMap X X where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  bdd := ⟨1, Real.zero_lt_one.1, fun x => by rw [Real.one_mul]; exact Real.le_refl _⟩

def BoundedLinearMap.zero (X Y : BanachSpace) : BoundedLinearMap X Y where
  toFun := fun _ => Y.vec.zero
  map_add := fun _ _ => (RealVecSpace.zero_add _).symm
  map_smul := fun c _ => (RealVecSpace.smul_zero c).symm
  bdd := ⟨0, Real.le_refl 0, fun x => by rw [Y.norm_zero, Real.zero_mul]; exact Real.le_refl 0⟩

def BoundedLinearMap.add {X Y : BanachSpace} (T S : BoundedLinearMap X Y) : BoundedLinearMap X Y where
  toFun := fun x => Y.vec.add (T.toFun x) (S.toFun x)
  map_add := fun x y => by
    rw [T.map_add, S.map_add, RealVecSpace.add_assoc, ← RealVecSpace.add_assoc (T.toFun y),
        RealVecSpace.add_comm (T.toFun y) (S.toFun x), RealVecSpace.add_assoc (S.toFun x),
        ← RealVecSpace.add_assoc]
  map_smul := fun c x => by rw [T.map_smul, S.map_smul, RealVecSpace.smul_add]
  bdd := ⟨T.opNorm + S.opNorm, by have := T.opNorm_nonneg; have := S.opNorm_nonneg; grind, fun x => by
    have h1 := Y.norm_add_le (T.toFun x) (S.toFun x)
    have h2 := T.norm_apply_le x
    have h3 := S.norm_apply_le x
    grind⟩

def BoundedLinearMap.neg {X Y : BanachSpace} (T : BoundedLinearMap X Y) : BoundedLinearMap X Y where
  toFun := fun x => Y.vec.neg (T.toFun x)
  map_add := fun x y => by
    rw [T.map_add, ← RealVecSpace.neg_one_smul, RealVecSpace.smul_add,
        RealVecSpace.neg_one_smul, RealVecSpace.neg_one_smul]
  map_smul := fun c x => by
    rw [T.map_smul, ← RealVecSpace.neg_one_smul, ← RealVecSpace.mul_smul,
        Real.mul_comm (-1) c, RealVecSpace.mul_smul, RealVecSpace.neg_one_smul]
  bdd := ⟨T.opNorm, T.opNorm_nonneg, fun x => by rw [Y.norm_neg]; exact T.norm_apply_le x⟩

def BoundedLinearMap.smul {X Y : BanachSpace} (c : Real) (T : BoundedLinearMap X Y) : BoundedLinearMap X Y where
  toFun := fun x => Y.vec.smul c (T.toFun x)
  map_add := fun x y => by rw [T.map_add, RealVecSpace.smul_add]
  map_smul := fun a x => by rw [T.map_smul, ← RealVecSpace.mul_smul, Real.mul_comm c a, RealVecSpace.mul_smul]
  bdd := ⟨Real.abs c * T.opNorm, Real.mul_nonneg (Real.abs_nonneg c) T.opNorm_nonneg, fun x => by
    rw [Y.norm_smul, Real.mul_assoc]
    exact Real.mul_le_mul_of_nonneg_left (T.norm_apply_le x) (Real.abs_nonneg c)⟩

def BoundedLinearMap.comp {X Y Z : BanachSpace} (T : BoundedLinearMap Y Z) (S : BoundedLinearMap X Y) :
    BoundedLinearMap X Z where
  toFun := fun x => T.toFun (S.toFun x)
  map_add := fun x y => by rw [S.map_add, T.map_add]
  map_smul := fun c x => by rw [S.map_smul, T.map_smul]
  bdd := ⟨T.opNorm * S.opNorm, Real.mul_nonneg T.opNorm_nonneg S.opNorm_nonneg, fun x => by
    have h1 := T.norm_apply_le (S.toFun x)
    have h2 := Real.mul_le_mul_of_nonneg_left (S.norm_apply_le x) T.opNorm_nonneg
    rw [← Real.mul_assoc] at h2; exact Real.le_trans h1 h2⟩

/-- Operator space L(X, Y) is a Banach space! -/
noncomputable def OperatorBanach (X Y : BanachSpace) : BanachSpace where
  carrier := BoundedLinearMap X Y
  vec := {
    zero := BoundedLinearMap.zero X Y
    add := BoundedLinearMap.add
    neg := BoundedLinearMap.neg
    smul := BoundedLinearMap.smul
    add_assoc := fun a b c => BoundedLinearMap.ext fun x => RealVecSpace.add_assoc _ _ _
    add_comm := fun a b => BoundedLinearMap.ext fun x => RealVecSpace.add_comm _ _
    zero_add := fun a => BoundedLinearMap.ext fun x => RealVecSpace.zero_add _
    neg_add_cancel := fun a => BoundedLinearMap.ext fun x => RealVecSpace.neg_add_cancel _
    smul_add := fun c a b => BoundedLinearMap.ext fun x => RealVecSpace.smul_add _ _ _
    add_smul := fun a b T => BoundedLinearMap.ext fun x => RealVecSpace.add_smul _ _ _
    mul_smul := fun a b T => BoundedLinearMap.ext fun x => RealVecSpace.mul_smul _ _ _
    one_smul := fun T => BoundedLinearMap.ext fun x => RealVecSpace.one_smul _
  }
  norm := BoundedLinearMap.opNorm
  norm_nonneg := BoundedLinearMap.opNorm_nonneg
  norm_eq_zero := fun T => by
    constructor
    · intro h0
      refine BoundedLinearMap.ext fun x => (Y.norm_eq_zero _).mp ?_
      have h1 := T.norm_apply_le x; rw [h0, Real.zero_mul] at h1
      have h2 := Y.norm_nonneg (T.toFun x); grind
    · intro h0; rw [h0]
      have hle : (BoundedLinearMap.zero X Y).opNorm ≤ 0 :=
        BoundedLinearMap.opNorm_le _ (Real.le_refl 0) (fun x => by
          change Y.norm Y.vec.zero ≤ 0 * X.norm x; rw [Y.norm_zero, Real.zero_mul]; exact Real.le_refl 0)
      have hge := (BoundedLinearMap.zero X Y).opNorm_nonneg; grind
  norm_smul := fun c T => by
    have hle : (BoundedLinearMap.smul c T).opNorm ≤ Real.abs c * T.opNorm :=
      BoundedLinearMap.opNorm_le _ (Real.mul_nonneg (Real.abs_nonneg c) T.opNorm_nonneg) fun x => by
        change Y.norm (Y.vec.smul c (T.toFun x)) ≤ Real.abs c * T.opNorm * X.norm x
        rw [Y.norm_smul, Real.mul_assoc]
        exact Real.mul_le_mul_of_nonneg_left (T.norm_apply_le x) (Real.abs_nonneg c)
    have hge : Real.abs c * T.opNorm ≤ (BoundedLinearMap.smul c T).opNorm := by
      by_cases hc : c = 0
      · rw [hc, Real.abs_zero, Real.zero_mul]; exact (BoundedLinearMap.smul 0 T).opNorm_nonneg
      · have hcp : 0 < Real.abs c := ⟨Real.abs_nonneg c, fun h => hc (Real.abs_eq_zero.mp h.symm)⟩
        have h1 : T.opNorm ≤ Real.inv (Real.abs c) * (BoundedLinearMap.smul c T).opNorm :=
          BoundedLinearMap.opNorm_le T (Real.mul_nonneg (Real.inv_pos hcp).1 (BoundedLinearMap.smul c T).opNorm_nonneg) fun x => by
            have h2 := (BoundedLinearMap.smul c T).norm_apply_le x
            change Y.norm (Y.vec.smul c (T.toFun x)) ≤ _ at h2
            rw [Y.norm_smul] at h2
            have h3 := Real.mul_le_mul_of_nonneg_left h2 (Real.inv_pos hcp).1
            rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hcp.2), Real.one_mul, ← Real.mul_assoc] at h3
            exact h3
        have h2 := Real.mul_le_mul_of_nonneg_left h1 hcp.1
        rw [← Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hcp.2), Real.one_mul] at h2
        exact h2
    exact Real.le_antisymm hle hge
  norm_add_le := fun T S =>
    BoundedLinearMap.opNorm_le (BoundedLinearMap.add T S)
      (by have := T.opNorm_nonneg; have := S.opNorm_nonneg; grind) fun x => by
        change Y.norm (Y.vec.add (T.toFun x) (S.toFun x)) ≤ (T.opNorm + S.opNorm) * X.norm x
        have h1 := Y.norm_add_le (T.toFun x) (S.toFun x)
        have h2 := T.norm_apply_le x
        have h3 := S.norm_apply_le x
        grind
  complete := fun u hu => by
    -- Pointwise Cauchy in Y
    have hpt : ∀ x : X.carrier, ∃ y : Y.carrier, ∀ ε : Real, 0 < ε →
        ∃ N : Nat, ∀ n, N ≤ n → Y.norm (Y.sub ((u n).toFun x) y) ≤ ε := fun x => by
      refine Y.complete (fun n => (u n).toFun x) fun ε hε => ?_
      by_cases hx0 : X.norm x = 0
      · refine ⟨0, fun m n _ _ => ?_⟩
        have hxeq : x = X.vec.zero := (X.norm_eq_zero x).mp hx0
        rw [hxeq, (u m).map_zero, (u n).map_zero]
        have hz : Y.vec.add Y.vec.zero (Y.vec.neg Y.vec.zero) = Y.vec.zero := by
          rw [RealVecSpace.zero_add, ← RealVecSpace.neg_one_smul, RealVecSpace.smul_zero]
        rw [hz, Y.norm_zero]; exact hε.1
      · have hxp : 0 < X.norm x := ⟨X.norm_nonneg x, Ne.symm hx0⟩
        let ⟨N, hN⟩ := hu (ε / X.norm x) (Real.div_pos hε hxp)
        refine ⟨N, fun m n hm hn => ?_⟩
        have h1 := (BoundedLinearMap.add (u m) (BoundedLinearMap.neg (u n))).norm_apply_le x
        have h2 := hN m n hm hn
        have h3 := Real.mul_le_mul_of_nonneg_right h2 hxp.1
        rw [Real.div_mul_cancel hx0] at h3
        exact Real.le_trans h1 h3
    let f : X.carrier → Y.carrier := fun x => Classical.choose (hpt x)
    have hf : ∀ x ε, 0 < ε → ∃ N, ∀ n, N ≤ n → Y.norm (Y.sub ((u n).toFun x) (f x)) ≤ ε :=
      fun x => Classical.choose_spec (hpt x)
    -- Boundedness of (u n).opNorm
    have hubdd : ∃ B : Real, 0 ≤ B ∧ ∀ n, (u n).opNorm ≤ B := by
      let ⟨N, hN⟩ := hu 1 Real.zero_lt_one
      suffices ∀ k : Nat, ∃ B : Real, 0 ≤ B ∧ ∀ n < k, (u n).opNorm ≤ B by
        let ⟨B0, hB0nn, hB0⟩ := this N
        refine ⟨B0 + (u N).opNorm + 1, by have := (u N).opNorm_nonneg; grind, fun n => ?_⟩
        by_cases hn : n < N
        · have := hB0 n hn; have := (u N).opNorm_nonneg; grind
        · have h1 := hN n N (by omega) (Nat.le_refl N)
          have htri : (u n).opNorm ≤ (BoundedLinearMap.add (u n) (BoundedLinearMap.neg (u N))).opNorm + (u N).opNorm := by
            have heq : u n = BoundedLinearMap.add (BoundedLinearMap.add (u n) (BoundedLinearMap.neg (u N))) (u N) :=
              BoundedLinearMap.ext fun x => by
                change (u n).toFun x = Y.vec.add (Y.vec.add ((u n).toFun x) (Y.vec.neg ((u N).toFun x))) ((u N).toFun x)
                rw [RealVecSpace.add_assoc, RealVecSpace.neg_add_cancel, RealVecSpace.add_zero]
            conv => lhs; rw [heq]
            exact BoundedLinearMap.opNorm_le _ (by have := (BoundedLinearMap.add (u n) (BoundedLinearMap.neg (u N))).opNorm_nonneg; have := (u N).opNorm_nonneg; grind) fun x => by
              change Y.norm (Y.vec.add ((BoundedLinearMap.add (u n) (BoundedLinearMap.neg (u N))).toFun x) ((u N).toFun x)) ≤ _
              have ha := Y.norm_add_le ((BoundedLinearMap.add (u n) (BoundedLinearMap.neg (u N))).toFun x) ((u N).toFun x)
              have hb := (BoundedLinearMap.add (u n) (BoundedLinearMap.neg (u N))).norm_apply_le x
              have hc := (u N).norm_apply_le x
              grind
          grind
      intro k
      induction k with
      | zero => exact ⟨0, Real.le_refl 0, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
      | succ k ih =>
        let ⟨B, hBnn, hB⟩ := ih
        refine ⟨B + (u k).opNorm, by have := (u k).opNorm_nonneg; grind, fun n hn => ?_⟩
        by_cases hlt : n < k
        · have := hB n hlt; have := (u k).opNorm_nonneg; grind
        · have heq : n = k := by omega
          rw [heq]; grind
    let ⟨B, hBnn, hB⟩ := hubdd
    -- f is linear and bounded
    have hf_add : ∀ x y, f (X.vec.add x y) = Y.vec.add (f x) (f y) := fun x y => by
      have h0 : Y.norm (Y.sub (f (X.vec.add x y)) (Y.vec.add (f x) (f y))) = 0 := by
        exact Classical.byContradiction fun hne => by
          have hpos : 0 < Y.norm (Y.sub (f (X.vec.add x y)) (Y.vec.add (f x) (f y))) :=
            ⟨Y.norm_nonneg _, Ne.symm hne⟩
          have hε : 0 < Y.norm (Y.sub (f (X.vec.add x y)) (Y.vec.add (f x) (f y))) / 4 :=
            Real.div_pos hpos (by grind)
          let ⟨N1, hN1⟩ := hf (X.vec.add x y) _ hε
          let ⟨N2, hN2⟩ := hf x _ hε
          let ⟨N3, hN3⟩ := hf y _ hε
          let N := Nat.max N1 (Nat.max N2 N3)
          have h1 := hN1 N (Nat.le_max_left _ _)
          have h2 := hN2 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          have h3 := hN3 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          have htri1 := Y.norm_sub_le (f (X.vec.add x y)) ((u N).toFun (X.vec.add x y)) (Y.vec.add (f x) (f y))
          have hcomm := Y.norm_sub_comm (f (X.vec.add x y)) ((u N).toFun (X.vec.add x y))
          rw [hcomm] at htri1
          have hsub_add : Y.sub ((u N).toFun (X.vec.add x y)) (Y.vec.add (f x) (f y)) =
              Y.vec.add (Y.sub ((u N).toFun x) (f x)) (Y.sub ((u N).toFun y) (f y)) := by
            unfold BanachSpace.sub
            rw [(u N).map_add, ← RealVecSpace.neg_one_smul (Y.vec.add (f x) (f y)),
                RealVecSpace.smul_add, RealVecSpace.neg_one_smul, RealVecSpace.neg_one_smul,
                RealVecSpace.add_assoc, ← RealVecSpace.add_assoc ((u N).toFun y),
                RealVecSpace.add_comm ((u N).toFun y) (Y.vec.neg (f x)),
                RealVecSpace.add_assoc (Y.vec.neg (f x)), ← RealVecSpace.add_assoc]
          rw [hsub_add] at htri1
          have htri2 := Y.norm_add_le (Y.sub ((u N).toFun x) (f x)) (Y.sub ((u N).toFun y) (f y))
          have h23 : Y.norm (Y.vec.add (Y.sub ((u N).toFun x) (f x)) (Y.sub ((u N).toFun y) (f y))) ≤
              Y.norm (Y.sub (f (X.vec.add x y)) (Y.vec.add (f x) (f y))) / 4 +
              Y.norm (Y.sub (f (X.vec.add x y)) (Y.vec.add (f x) (f y))) / 4 :=
            Real.le_trans htri2 (by grind)
          have hcomb : Y.norm (Y.sub (f (X.vec.add x y)) (Y.vec.add (f x) (f y))) ≤
              3 * (Y.norm (Y.sub (f (X.vec.add x y)) (Y.vec.add (f x) (f y))) / 4) := by
            have hle1 : Y.norm (Y.sub ((u N).toFun (X.vec.add x y)) (f (X.vec.add x y))) +
                        Y.norm (Y.vec.add (Y.sub ((u N).toFun x) (f x)) (Y.sub ((u N).toFun y) (f y))) ≤
                        3 * (Y.norm (Y.sub (f (X.vec.add x y)) (Y.vec.add (f x) (f y))) / 4) := by grind
            exact Real.le_trans htri1 hle1
          have h4 : (4 : Real) * (Y.norm (Y.sub (f (X.vec.add x y)) (Y.vec.add (f x) (f y))) / 4) =
                    Y.norm (Y.sub (f (X.vec.add x y)) (Y.vec.add (f x) (f y))) := Real.mul_div_cancel (by grind)
          grind
      have hz := (Y.norm_eq_zero _).mp h0
      have h1 := congrArg (fun z => Y.vec.add z (Y.vec.add (f x) (f y))) hz
      unfold BanachSpace.sub at h1
      rw [RealVecSpace.add_assoc, RealVecSpace.neg_add_cancel, RealVecSpace.add_zero, RealVecSpace.zero_add] at h1
      exact h1
    have hf_smul : ∀ c x, f (X.vec.smul c x) = Y.vec.smul c (f x) := fun c x => by
      have h0 : Y.norm (Y.sub (f (X.vec.smul c x)) (Y.vec.smul c (f x))) = 0 := by
        exact Classical.byContradiction fun hne => by
          have hpos : 0 < Y.norm (Y.sub (f (X.vec.smul c x)) (Y.vec.smul c (f x))) :=
            ⟨Y.norm_nonneg _, Ne.symm hne⟩
          have hε : 0 < Y.norm (Y.sub (f (X.vec.smul c x)) (Y.vec.smul c (f x))) / (3 * (Real.abs c + 1)) :=
            Real.div_pos hpos (by have := Real.abs_nonneg c; grind)
          let ⟨N1, hN1⟩ := hf (X.vec.smul c x) _ hε
          let ⟨N2, hN2⟩ := hf x _ hε
          let N := Nat.max N1 N2
          have h1 := hN1 N (Nat.le_max_left _ _)
          have h2 := hN2 N (Nat.le_max_right _ _)
          have htri := Y.norm_sub_le (f (X.vec.smul c x)) ((u N).toFun (X.vec.smul c x)) (Y.vec.smul c (f x))
          have hcomm := Y.norm_sub_comm (f (X.vec.smul c x)) ((u N).toFun (X.vec.smul c x))
          rw [hcomm] at htri
          have hsub_smul : Y.sub ((u N).toFun (X.vec.smul c x)) (Y.vec.smul c (f x)) =
              Y.vec.smul c (Y.sub ((u N).toFun x) (f x)) := by
            unfold BanachSpace.sub
            rw [(u N).map_smul, RealVecSpace.smul_add, ← RealVecSpace.neg_one_smul (f x),
                ← RealVecSpace.mul_smul, Real.mul_comm c (-1), RealVecSpace.mul_smul, RealVecSpace.neg_one_smul]
          rw [hsub_smul, Y.norm_smul] at htri
          have hmul := Real.mul_le_mul_of_nonneg_left h2 (Real.abs_nonneg c)
          have hcomb : Y.norm (Y.sub (f (X.vec.smul c x)) (Y.vec.smul c (f x))) ≤
              (Real.abs c + 1) * (Y.norm (Y.sub (f (X.vec.smul c x)) (Y.vec.smul c (f x))) / (3 * (Real.abs c + 1))) := by
            have hle1 : Y.norm (Y.sub ((u N).toFun (X.vec.smul c x)) (f (X.vec.smul c x))) +
                        Real.abs c * Y.norm (Y.sub ((u N).toFun x) (f x)) ≤
                        (Real.abs c + 1) * (Y.norm (Y.sub (f (X.vec.smul c x)) (Y.vec.smul c (f x))) / (3 * (Real.abs c + 1))) := by
              grind
            exact Real.le_trans htri hle1
          have hden : (3 * (Real.abs c + 1)) *
              (Y.norm (Y.sub (f (X.vec.smul c x)) (Y.vec.smul c (f x))) / (3 * (Real.abs c + 1))) =
              Y.norm (Y.sub (f (X.vec.smul c x)) (Y.vec.smul c (f x))) :=
            Real.mul_div_cancel (by have := Real.abs_nonneg c; grind)
          grind
      have hz := (Y.norm_eq_zero _).mp h0
      have h1 := congrArg (fun z => Y.vec.add z (Y.vec.smul c (f x))) hz
      unfold BanachSpace.sub at h1
      rw [RealVecSpace.add_assoc, RealVecSpace.neg_add_cancel, RealVecSpace.add_zero, RealVecSpace.zero_add] at h1
      exact h1
    have hf_bdd : ∀ x, Y.norm (f x) ≤ B * X.norm x := fun x => by
      exact Classical.byContradiction fun hnot => by
        have hδ : 0 < Y.norm (f x) - B * X.norm x := by grind
        let ⟨N, hN⟩ := hf x ((Y.norm (f x) - B * X.norm x) / 2) (Real.div_pos hδ (by grind))
        have h1 := hN N (Nat.le_refl N)
        have h2 : Y.norm ((u N).toFun x) ≤ B * X.norm x :=
          Real.le_trans ((u N).norm_apply_le x) (Real.mul_le_mul_of_nonneg_right (hB N) (X.norm_nonneg x))
        have htri : Y.norm (f x) ≤ Y.norm (Y.sub ((u N).toFun x) (f x)) + Y.norm ((u N).toFun x) := by
          have heq : f x = Y.vec.add (Y.vec.neg (Y.sub ((u N).toFun x) (f x))) ((u N).toFun x) := by
            unfold BanachSpace.sub
            rw [← RealVecSpace.neg_one_smul, RealVecSpace.smul_add, RealVecSpace.neg_one_smul,
                ← RealVecSpace.neg_one_smul (f x), ← RealVecSpace.mul_smul]
            have h11 : (-1 : Real) * (-1) = 1 := by grind
            rw [h11, RealVecSpace.one_smul, RealVecSpace.add_comm, ← RealVecSpace.add_assoc,
                RealVecSpace.add_neg_cancel, RealVecSpace.zero_add]
          conv => lhs; rw [heq]
          have h := Y.norm_add_le (Y.vec.neg (Y.sub ((u N).toFun x) (f x))) ((u N).toFun x)
          rw [Y.norm_neg] at h; exact h
        have h2d : (2 : Real) * ((Y.norm (f x) - B * X.norm x) / 2) = Y.norm (f x) - B * X.norm x :=
          Real.mul_div_cancel (by grind)
        grind
    let L : BoundedLinearMap X Y := ⟨f, hf_add, hf_smul, ⟨B, hBnn, hf_bdd⟩⟩
    refine ⟨L, fun ε hε => ?_⟩
    let ⟨N, hN⟩ := hu (ε / 2) (Real.div_pos hε (by grind))
    refine ⟨N, fun n hn => ?_⟩
    refine BoundedLinearMap.opNorm_le _ hε.1 fun x => ?_
    change Y.norm (Y.sub ((u n).toFun x) (f x)) ≤ ε * X.norm x
    exact Classical.byContradiction fun hnot => by
      have hδ : 0 < Y.norm (Y.sub ((u n).toFun x) (f x)) - ε * X.norm x := by grind
      let ⟨M, hM⟩ := hf x ((Y.norm (Y.sub ((u n).toFun x) (f x)) - ε * X.norm x) / 2)
        (Real.div_pos hδ (by grind))
      let k := Nat.max N M
      have h1 := hM k (Nat.le_max_right _ _)
      have h2 : Y.norm (Y.sub ((u n).toFun x) ((u k).toFun x)) ≤
                (BoundedLinearMap.add (u n) (BoundedLinearMap.neg (u k))).opNorm * X.norm x :=
        (BoundedLinearMap.add (u n) (BoundedLinearMap.neg (u k))).norm_apply_le x
      have h3 := Real.mul_le_mul_of_nonneg_right (hN n k hn (Nat.le_max_left _ _)) (X.norm_nonneg x)
      have htri := Y.norm_sub_le ((u n).toFun x) ((u k).toFun x) (f x)
      have h2d : (2 : Real) * ((Y.norm (Y.sub ((u n).toFun x) (f x)) - ε * X.norm x) / 2) =
                 Y.norm (Y.sub ((u n).toFun x) (f x)) - ε * X.norm x := Real.mul_div_cancel (by grind)
      have heps : (ε / 2) * X.norm x ≤ ε * X.norm x :=
        Real.mul_le_mul_of_nonneg_right (by have : (2 : Real) * (ε / 2) = ε := Real.mul_div_cancel (by grind); grind)
          (X.norm_nonneg x)
      grind

/-- Dual Banach space X* = L(X, R). -/
noncomputable def DualBanach (X : BanachSpace) : BanachSpace :=
  OperatorBanach X RealBanach

/-- Evaluate a continuous linear functional as a Real. -/
def evalF {X : BanachSpace} (φ : BoundedLinearMap X RealBanach) (x : X.carrier) : Real :=
  φ.toFun x

/-- Hahn-Banach norming functional: for every x ∈ X, ∃ x* ∈ X* with ‖x*‖ ≤ 1 and x*(x) = ‖x‖. -/
theorem exists_norming_functional (X : BanachSpace) (x : X.carrier) :
    ∃ φ : BoundedLinearMap X RealBanach, φ.opNorm ≤ 1 ∧ evalF φ x = X.norm x := by
  let q : Seminorm X.carrier := ⟨X.norm, X.norm_nonneg, X.norm_add_le, X.norm_smul⟩
  by_cases hx0 : x = X.vec.zero
  · refine ⟨BoundedLinearMap.zero X RealBanach, ?_, ?_⟩
    · change (BoundedLinearMap.zero X RealBanach).opNorm ≤ 1
      exact BoundedLinearMap.opNorm_le _ Real.zero_lt_one.1 (fun y => by
        change Real.abs 0 ≤ 1 * X.norm y; rw [Real.abs_zero, Real.one_mul]; exact X.norm_nonneg y)
    · rw [hx0, X.norm_zero]; rfl
  · let W : Subspace X.carrier := {
      mem := fun y => ∃ c : Real, y = X.vec.smul c x
      zero_mem := ⟨0, (RealVecSpace.zero_smul x).symm⟩
      add_mem := fun ⟨c1, h1⟩ ⟨c2, h2⟩ => ⟨c1 + c2, by rw [h1, h2, RealVecSpace.add_smul]⟩
      smul_mem := fun a _ ⟨c, h⟩ => ⟨a * c, by rw [h, RealVecSpace.mul_smul]⟩
    }
    have huniq : ∀ c1 c2 : Real, X.vec.smul c1 x = X.vec.smul c2 x → c1 = c2 := fun c1 c2 heq => by
      have hsub : X.vec.smul (c1 - c2) x = X.vec.zero := by
        have h1 := congrArg (fun z => X.vec.add z (X.vec.neg (X.vec.smul c2 x))) heq
        rw [RealVecSpace.add_neg_cancel, ← RealVecSpace.neg_smul, ← RealVecSpace.add_smul] at h1
        exact h1
      have hnorm : Real.abs (c1 - c2) * X.norm x = 0 := by
        rw [← X.norm_smul, hsub, X.norm_zero]
      have hxnorm : X.norm x ≠ 0 := fun h => hx0 ((X.norm_eq_zero x).mp h)
      have hc0 : Real.abs (c1 - c2) = 0 := by
        have h2 := congrArg (· * Real.inv (X.norm x)) hnorm
        rw [Real.mul_assoc, Real.mul_inv_cancel hxnorm, Real.mul_one, Real.zero_mul] at h2
        exact h2
      have hdiff0 := Real.abs_eq_zero.mp hc0
      grind
    let f0 (y : X.carrier) : Real :=
      @dite _ (W.mem y) (Classical.propDecidable _) (fun h => Classical.choose h * X.norm x) (fun _ => 0)
    have hf0_eq : ∀ c : Real, f0 (X.vec.smul c x) = c * X.norm x := fun c => by
      have hmem : W.mem (X.vec.smul c x) := ⟨c, rfl⟩
      unfold f0; split
      · rename_i hm
        congr 1; exact (huniq c (Classical.choose hm) (Classical.choose_spec hm)).symm
      · exact absurd hmem ‹_›
    let ⟨f, hf_add, hf_smul, hf_ext, hf_dom⟩ := hahn_banach q W f0
      (fun ⟨c1, h1⟩ ⟨c2, h2⟩ => by rw [h1, h2, ← RealVecSpace.add_smul, hf0_eq, hf0_eq, hf0_eq]; grind)
      (fun a _ ⟨c, h⟩ => by rw [h, ← RealVecSpace.mul_smul, hf0_eq, hf0_eq]; grind)
      (fun ⟨c, h⟩ => by
        rw [h, hf0_eq]; change c * X.norm x ≤ X.norm (X.vec.smul c x)
        rw [X.norm_smul]
        exact Real.mul_le_mul_of_nonneg_right (Real.le_abs_self c) (X.norm_nonneg x))
    let φ : BoundedLinearMap X RealBanach := ⟨f, hf_add, hf_smul, ⟨1, Real.zero_lt_one.1, fun y => by
      change Real.abs (f y) ≤ 1 * X.norm y; rw [Real.one_mul]; exact hf_dom y⟩⟩
    refine ⟨φ, ?_, ?_⟩
    · exact BoundedLinearMap.opNorm_le φ Real.zero_lt_one.1 (fun y => by
        change Real.abs (f y) ≤ 1 * X.norm y; rw [Real.one_mul]; exact hf_dom y)
    · change f x = X.norm x
      have hx1 : x = X.vec.smul 1 x := (RealVecSpace.one_smul x).symm
      conv => lhs; rw [hx1]
      rw [hf_ext _ ⟨1, rfl⟩, hf0_eq, Real.one_mul]

/-- Finite sum in a Banach space. -/
def finSumV (X : BanachSpace) : Nat → (Nat → X.carrier) → X.carrier
  | 0, _ => X.vec.zero
  | n + 1, f => X.vec.add (finSumV X n f) (f n)

theorem norm_finSumV_le (X : BanachSpace) (n : Nat) (f : Nat → X.carrier) :
    X.norm (finSumV X n f) ≤ finSum n (fun k => X.norm (f k)) := by
  induction n with
  | zero => simp [finSumV, finSum, X.norm_zero]
  | succ k ih =>
    simp only [finSumV, finSum]
    have h := X.norm_add_le (finSumV X k f) (f k)
    grind

theorem finSumV_map_blm {X Y : BanachSpace} (T : BoundedLinearMap X Y) (n : Nat) (f : Nat → X.carrier) :
    T.toFun (finSumV X n f) = finSumV Y n (fun k => T.toFun (f k)) := by
  induction n with
  | zero => exact T.map_zero
  | succ k ih => simp only [finSumV, T.map_add, ih]

theorem finSumV_congr (X : BanachSpace) {n : Nat} {f g : Nat → X.carrier} (h : ∀ k < n, f k = g k) :
    finSumV X n f = finSumV X n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumV, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem finSumV_zero (X : BanachSpace) (n : Nat) : finSumV X n (fun _ => X.vec.zero) = X.vec.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumV, ih, RealVecSpace.add_zero]

theorem finSumV_add (X : BanachSpace) (n : Nat) (f g : Nat → X.carrier) :
    finSumV X n (fun k => X.vec.add (f k) (g k)) = X.vec.add (finSumV X n f) (finSumV X n g) := by
  induction n with
  | zero => simp [finSumV, RealVecSpace.zero_add]
  | succ k ih =>
    simp only [finSumV, ih]
    rw [RealVecSpace.add_assoc, ← RealVecSpace.add_assoc (finSumV X k g),
        RealVecSpace.add_comm (finSumV X k g) (f k), RealVecSpace.add_assoc (f k),
        ← RealVecSpace.add_assoc]

theorem finSumV_smul (X : BanachSpace) (n : Nat) (c : Real) (f : Nat → X.carrier) :
    finSumV X n (fun k => X.vec.smul c (f k)) = X.vec.smul c (finSumV X n f) := by
  induction n with
  | zero => simp [finSumV, RealVecSpace.smul_zero]
  | succ k ih => simp only [finSumV, ih, RealVecSpace.smul_add]

theorem finSumV_real_eq (n : Nat) (f : Nat → Real) : finSumV RealBanach n f = finSum n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumV, finSum, ih]; rfl

/-- Norm-convergent series in a Banach space. -/
def HasSumV (X : BanachSpace) (f : Nat → X.carrier) (s : X.carrier) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → X.norm (X.sub (finSumV X n f) s) ≤ ε

theorem HasSumV.unique {X : BanachSpace} {f : Nat → X.carrier} {s1 s2 : X.carrier}
    (h1 : HasSumV X f s1) (h2 : HasSumV X f s2) : s1 = s2 := by
  have h0 : X.norm (X.sub s1 s2) = 0 := Classical.byContradiction fun hne => by
    have hpos : 0 < X.norm (X.sub s1 s2) := ⟨X.norm_nonneg _, Ne.symm hne⟩
    have hε : 0 < X.norm (X.sub s1 s2) / 3 := Real.div_pos hpos (by grind)
    let ⟨N1, hN1⟩ := h1 _ hε
    let ⟨N2, hN2⟩ := h2 _ hε
    let N := Nat.max N1 N2
    have ha := hN1 N (Nat.le_max_left _ _)
    have hb := hN2 N (Nat.le_max_right _ _)
    have htri := X.norm_sub_le s1 (finSumV X N f) s2
    have hcomm := X.norm_sub_comm s1 (finSumV X N f)
    rw [hcomm] at htri
    have hsum : X.norm (X.sub (finSumV X N f) s1) + X.norm (X.sub (finSumV X N f) s2) ≤
                X.norm (X.sub s1 s2) / 3 + X.norm (X.sub s1 s2) / 3 := by
      have ha' : X.norm (X.sub (finSumV X N f) s1) ≤ X.norm (X.sub s1 s2) / 3 := ha
      have hb' : X.norm (X.sub (finSumV X N f) s2) ≤ X.norm (X.sub s1 s2) / 3 := hb
      grind
    have hle := Real.le_trans htri hsum
    have h3 : (3 : Real) * (X.norm (X.sub s1 s2) / 3) = X.norm (X.sub s1 s2) := Real.mul_div_cancel (by grind)
    grind
  have hz := (X.norm_eq_zero _).mp h0
  have h := congrArg (fun z => X.vec.add z s2) hz
  unfold BanachSpace.sub at h
  rw [RealVecSpace.add_assoc, RealVecSpace.neg_add_cancel, RealVecSpace.add_zero, RealVecSpace.zero_add] at h
  exact h

theorem HasSumV.map_blm {X Y : BanachSpace} (T : BoundedLinearMap X Y)
    {f : Nat → X.carrier} {s : X.carrier} (hf : HasSumV X f s) :
    HasSumV Y (fun k => T.toFun (f k)) (T.toFun s) := fun ε hε => by
  have hC : 0 < T.opNorm + 1 := by have := T.opNorm_nonneg; grind
  let ⟨N, hN⟩ := hf (ε / (T.opNorm + 1)) (Real.div_pos hε hC)
  refine ⟨N, fun n hn => ?_⟩
  rw [← finSumV_map_blm T n f, ← T.map_sub]
  have h1 := T.norm_apply_le (X.sub (finSumV X n f) s)
  have h2 := hN n hn
  have h3 := Real.mul_le_mul_of_nonneg_left h2 T.opNorm_nonneg
  have h4 : T.opNorm * (ε / (T.opNorm + 1)) ≤ (T.opNorm + 1) * (ε / (T.opNorm + 1)) :=
    Real.mul_le_mul_of_nonneg_right (by grind) (Real.div_pos hε hC).1
  rw [Real.mul_div_cancel (Ne.symm hC.2)] at h4
  exact Real.le_trans h1 (Real.le_trans h3 h4)

theorem finSumV_sub_norm_le (X : BanachSpace) (f : Nat → X.carrier) {m n : Nat} (h : m ≤ n) :
    X.norm (X.sub (finSumV X n f) (finSumV X m f)) ≤
    finSum n (fun k => X.norm (f k)) - finSum m (fun k => X.norm (f k)) := by
  induction h with
  | refl =>
    have h0 : X.sub (finSumV X m f) (finSumV X m f) = X.vec.zero := RealVecSpace.add_neg_cancel _
    rw [h0, X.norm_zero]; grind
  | @step k hk ih =>
    simp only [finSumV, finSum]
    have hsp : X.sub (X.vec.add (finSumV X k f) (f k)) (finSumV X m f) =
               X.vec.add (X.sub (finSumV X k f) (finSumV X m f)) (f k) := by
      unfold BanachSpace.sub
      rw [RealVecSpace.add_assoc, RealVecSpace.add_comm (f k), ← RealVecSpace.add_assoc]
    rw [hsp]
    have htri := X.norm_add_le (X.sub (finSumV X k f) (finSumV X m f)) (f k)
    grind

theorem hasSumV_of_abs_summable (X : BanachSpace) {f : Nat → X.carrier}
    (hf : Summable (fun n => X.norm (f n))) :
    ∃ s : X.carrier, HasSumV X f s ∧ X.norm s ≤ tsum (fun n => X.norm (f n)) := by
  have hcauchy : ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n →
      X.norm (X.sub (finSumV X m f) (finSumV X n f)) ≤ ε := fun ε hε => by
    have hε2 : 0 < ε / 2 := Real.div_pos hε (by grind)
    let ⟨N, hN⟩ := hf.hasSum _ hε2
    refine ⟨N, fun m n hm hn => ?_⟩
    have hgm := hN m hm
    have hgn := hN n hn
    have hdiff : Real.abs (finSum m (fun k => X.norm (f k)) - finSum n (fun k => X.norm (f k))) ≤ ε := by
      have hsp : finSum m (fun k => X.norm (f k)) - finSum n (fun k => X.norm (f k)) =
                 (finSum m (fun k => X.norm (f k)) - tsum (fun k => X.norm (f k))) +
                 -(finSum n (fun k => X.norm (f k)) - tsum (fun k => X.norm (f k))) := by grind
      rw [hsp]
      have htri := Real.abs_add_le (finSum m (fun k => X.norm (f k)) - tsum (fun k => X.norm (f k)))
                                   (-(finSum n (fun k => X.norm (f k)) - tsum (fun k => X.norm (f k))))
      rw [Real.abs_neg] at htri
      have h2 : (2 : Real) * (ε / 2) = ε := Real.mul_div_cancel (by grind)
      grind
    by_cases hmn : m ≤ n
    · rw [X.norm_sub_comm]
      have h1 := finSumV_sub_norm_le X f hmn
      have h2 : finSum n (fun k => X.norm (f k)) - finSum m (fun k => X.norm (f k)) ≤ ε := by
        have := (Real.abs_le.mp hdiff).1; grind
      exact Real.le_trans h1 h2
    · have h1 := finSumV_sub_norm_le X f (show n ≤ m by omega)
      have h2 : finSum m (fun k => X.norm (f k)) - finSum n (fun k => X.norm (f k)) ≤ ε :=
        Real.le_trans (Real.le_abs_self _) hdiff
      exact Real.le_trans h1 h2
  let ⟨s, hs⟩ := X.complete (fun n => finSumV X n f) hcauchy
  refine ⟨s, hs, ?_⟩
  exact Classical.byContradiction fun hnot => by
    have hδ : 0 < X.norm s - tsum (fun k => X.norm (f k)) := by grind
    let ⟨N, hN⟩ := hs ((X.norm s - tsum (fun k => X.norm (f k))) / 2) (Real.div_pos hδ (by grind))
    have h1 : X.norm (X.sub (finSumV X N f) s) ≤ (X.norm s - tsum (fun k => X.norm (f k))) / 2 :=
      hN N (Nat.le_refl N)
    have h2 : X.norm (finSumV X N f) ≤ tsum (fun k => X.norm (f k)) :=
      Real.le_trans (norm_finSumV_le X N f) (finSum_le_tsum (fun k => X.norm_nonneg (f k)) hf N)
    have htri : X.norm s ≤ X.norm (X.sub (finSumV X N f) s) + X.norm (finSumV X N f) := by
      have heq : s = X.vec.add (X.vec.neg (X.sub (finSumV X N f) s)) (finSumV X N f) := by
        unfold BanachSpace.sub
        rw [← RealVecSpace.neg_one_smul, RealVecSpace.smul_add, RealVecSpace.neg_one_smul,
            ← RealVecSpace.neg_one_smul s, ← RealVecSpace.mul_smul]
        have h11 : (-1 : Real) * (-1) = 1 := by grind
        rw [h11, RealVecSpace.one_smul, RealVecSpace.add_comm, ← RealVecSpace.add_assoc,
            RealVecSpace.add_neg_cancel, RealVecSpace.zero_add]
      conv => lhs; rw [heq]
      have h := X.norm_add_le (X.vec.neg (X.sub (finSumV X N f) s)) (finSumV X N f)
      rw [X.norm_neg] at h; exact h
    have h2d : (2 : Real) * ((X.norm s - tsum (fun k => X.norm (f k))) / 2) =
               X.norm s - tsum (fun k => X.norm (f k)) := Real.mul_div_cancel (by grind)
    grind

/-- Finite-rank operators F(X, X). -/
def IsFiniteRank (X : BanachSpace) (T : BoundedLinearMap X X) : Prop :=
  ∃ (n : Nat) (φ : Nat → BoundedLinearMap X RealBanach) (v : Nat → X.carrier),
    ∀ x : X.carrier, T.toFun x = finSumV X n (fun i => X.vec.smul (evalF (φ i) x) (v i))

def rankOne (X : BanachSpace) (φ : BoundedLinearMap X RealBanach) (v : X.carrier) : BoundedLinearMap X X where
  toFun := fun x => X.vec.smul (evalF φ x) v
  map_add := fun x y => by unfold evalF; rw [φ.map_add]; exact RealVecSpace.add_smul _ _ _
  map_smul := fun c x => by unfold evalF; rw [φ.map_smul]; exact RealVecSpace.mul_smul _ _ _
  bdd := ⟨φ.opNorm * X.norm v, Real.mul_nonneg φ.opNorm_nonneg (X.norm_nonneg v), fun x => by
    rw [X.norm_smul]
    have h1 : Real.abs (evalF φ x) ≤ φ.opNorm * X.norm x := φ.norm_apply_le x
    have h2 := Real.mul_le_mul_of_nonneg_right h1 (X.norm_nonneg v)
    grind⟩

theorem isFiniteRank_rankOne (X : BanachSpace) (φ : BoundedLinearMap X RealBanach) (v : X.carrier) :
    IsFiniteRank X (rankOne X φ v) :=
  ⟨1, fun _ => φ, fun _ => v, fun x => by
    simp only [finSumV, RealVecSpace.zero_add, rankOne]⟩

theorem isFiniteRank_zero (X : BanachSpace) : IsFiniteRank X (BoundedLinearMap.zero X X) :=
  ⟨0, fun _ => BoundedLinearMap.zero X RealBanach, fun _ => X.vec.zero, fun _ => rfl⟩

theorem isFiniteRank_smul (X : BanachSpace) (c : Real) {T : BoundedLinearMap X X}
    (hT : IsFiniteRank X T) : IsFiniteRank X (BoundedLinearMap.smul c T) :=
  let ⟨n, φ, v, hEq⟩ := hT
  ⟨n, φ, fun i => X.vec.smul c (v i), fun x => by
    change X.vec.smul c (T.toFun x) = _
    rw [hEq x, ← finSumV_smul]
    exact finSumV_congr X fun i _ => by
      dsimp only
      rw [← RealVecSpace.mul_smul, Real.mul_comm c, RealVecSpace.mul_smul]⟩

theorem isFiniteRank_add (X : BanachSpace) {T S : BoundedLinearMap X X}
    (hT : IsFiniteRank X T) (hS : IsFiniteRank X S) : IsFiniteRank X (BoundedLinearMap.add T S) :=
  let ⟨n1, φ1, v1, hEq1⟩ := hT
  let ⟨n2, φ2, v2, hEq2⟩ := hS
  ⟨n1 + n2, fun i => if i < n1 then φ1 i else φ2 (i - n1),
   fun i => if i < n1 then v1 i else v2 (i - n1), fun x => by
    change X.vec.add (T.toFun x) (S.toFun x) = _
    rw [hEq1 x, hEq2 x]
    have hsplit : ∀ k : Nat,
        X.vec.add (finSumV X n1 (fun i => X.vec.smul (evalF (φ1 i) x) (v1 i)))
                  (finSumV X k (fun i => X.vec.smul (evalF (φ2 i) x) (v2 i))) =
        finSumV X (n1 + k) (fun i => X.vec.smul (evalF (if i < n1 then φ1 i else φ2 (i - n1)) x)
                                                (if i < n1 then v1 i else v2 (i - n1))) := by
      intro k
      induction k with
      | zero =>
        simp only [finSumV, RealVecSpace.add_zero, Nat.add_zero]
        exact finSumV_congr X fun i hi => by simp [hi]
      | succ j ih =>
        rw [Nat.add_succ]
        simp only [finSumV, ← RealVecSpace.add_assoc, ih]
        congr 1
        have hnot : ¬(n1 + j < n1) := by omega
        have hsub : n1 + j - n1 = j := by omega
        simp [hnot, hsub]
    exact hsplit n2⟩

/-! ============================================================================
    SECTION 5: (∑ ℓ₁)_p SPACE, E-AP, p-AP, AND THEOREM 1 (EMBEDDING LEMMA)
    ============================================================================ -/

theorem finSum_const (n : Nat) (c : Real) : finSum n (fun _ => c) = (n : Real) * c := by
  induction n with
  | zero => simp [finSum]; grind
  | succ k ih => simp only [finSum, ih, Real.natCast_succ]; grind

theorem Real.mul_zero (a : Real) : a * 0 = 0 := by rw [Real.mul_comm, Real.zero_mul]

/-- Cantor pairing bijection Nat × Nat → Nat. -/
def cantorPair (k j : Nat) : Nat := (k + j) * (k + j + 1) / 2 + j

theorem nat_mul_succ_even (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have hmod : n * (n + 1) % 2 = 0 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by grind
      rw [h]; omega
  omega

theorem cantorPair_zero_strictMono (k : Nat) : cantorPair k 0 < cantorPair (k + 1) 0 := by
  unfold cantorPair
  have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by grind
  have h2 : (k + 1 + 0) * (k + 1 + 0 + 1) = (k + 0) * (k + 0 + 1) + 2 * (k + 1) := by grind
  omega

theorem cantorPair_zero_ge (k : Nat) : k ≤ cantorPair k 0 := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    have h := cantorPair_zero_strictMono m
    omega

theorem cantorPair_inj {k1 j1 k2 j2 : Nat} (h : cantorPair k1 j1 = cantorPair k2 j2) :
    k1 = k2 ∧ j1 = j2 := by
  unfold cantorPair at h
  let s1 := k1 + j1
  let s2 := k2 + j2
  have hs : s1 = s2 := by
    by_cases hlt : s1 < s2
    · exfalso
      have hle : s1 + 1 ≤ s2 := hlt
      have h1 : (s1 + 1) * (s1 + 2) ≤ s2 * (s2 + 1) :=
        Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
      have he1 := nat_mul_succ_even s1
      have he2 := nat_mul_succ_even s2
      have h5 : s1 * (s1 + 1) + 2 * j1 < (s1 + 1) * (s1 + 2) := by
        have : (s1 + 1) * (s1 + 2) = s1 * (s1 + 1) + 2 * s1 + 2 := by grind
        omega
      have heq : s1 * (s1 + 1) / 2 + j1 = s2 * (s2 + 1) / 2 + j2 := h
      omega
    · by_cases hgt : s2 < s1
      · exfalso
        have hle : s2 + 1 ≤ s1 := hgt
        have h1 : (s2 + 1) * (s2 + 2) ≤ s1 * (s1 + 1) :=
          Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
        have he1 := nat_mul_succ_even s1
        have he2 := nat_mul_succ_even s2
        have h5 : s2 * (s2 + 1) + 2 * j2 < (s2 + 1) * (s2 + 2) := by
          have : (s2 + 1) * (s2 + 2) = s2 * (s2 + 1) + 2 * s2 + 2 := by grind
          omega
        have heq : s1 * (s1 + 1) / 2 + j1 = s2 * (s2 + 1) / 2 + j2 := h
        omega
      · omega
  have hj : j1 = j2 := by
    have : s1 * (s1 + 1) / 2 + j1 = s2 * (s2 + 1) / 2 + j2 := h
    rw [hs] at this; omega
  exact ⟨by omega, hj⟩

/-- Inverse of cantorPair (via Classical.choose on surjectivity). -/
theorem cantorPair_surj (m : Nat) : ∃ k j : Nat, cantorPair k j = m := by
  induction m with
  | zero => exact ⟨0, 0, rfl⟩
  | succ r ih =>
    let ⟨k, j, hkj⟩ := ih
    by_cases hk : k = 0
    · refine ⟨j + 1, 0, ?_⟩
      unfold cantorPair at hkj ⊢
      subst hk
      have htri : (j + 1) * (j + 2) = j * (j + 1) + 2 * (j + 1) := by grind
      have he1 := nat_mul_succ_even j
      have he2 := nat_mul_succ_even (j + 1)
      have hkj' : j * (j + 1) / 2 + j = r := by simpa using hkj
      have hgoal : (j + 1) * (j + 2) / 2 = r + 1 := by omega
      simpa using hgoal
    · refine ⟨k - 1, j + 1, ?_⟩
      unfold cantorPair at hkj ⊢
      have hsum : k - 1 + (j + 1) = k + j := by omega
      rw [hsum]; omega

noncomputable def cantorUnpair (m : Nat) : Nat × Nat :=
  let h := cantorPair_surj m
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

theorem cantorPair_unpair (m : Nat) : cantorPair (cantorUnpair m).1 (cantorUnpair m).2 = m :=
  Classical.choose_spec (Classical.choose_spec (cantorPair_surj m))

theorem cantorUnpair_pair (k j : Nat) : cantorUnpair (cantorPair k j) = (k, j) := by
  have h := cantorPair_inj (cantorPair_unpair (cantorPair k j))
  exact Prod.ext h.1 h.2

/-- Sparse series along a strictly increasing index sequence g converges to the same sum! -/
theorem hasSumV_sparse {X : BanachSpace} {g : Nat → Nat} (hg : ∀ k, g k < g (k + 1))
    {y : Nat → X.carrier} {s : X.carrier} (hy : HasSumV X y s) :
    HasSumV X (fun m => @dite _ (∃ k, g k = m) (Classical.propDecidable _)
      (fun h => y (Classical.choose h)) (fun _ => X.vec.zero)) s := by
  have hg_mono : ∀ {a b}, a < b → g a < g b := by
    intro a b hab
    induction hab with
    | refl => exact hg a
    | @step c _ ih => exact Nat.lt_trans ih (hg c)
  have hg_inj : ∀ {a b}, g a = g b → a = b := fun {a b} heq => by
    by_cases hlt : a < b
    · exact absurd heq (Nat.ne_of_lt (hg_mono hlt))
    · by_cases hgt : b < a
      · exact absurd heq.symm (Nat.ne_of_lt (hg_mono hgt))
      · omega
  have hg_ge : ∀ k, k ≤ g k := fun k => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ih => have := hg m; omega
  let z (m : Nat) : X.carrier :=
    @dite _ (∃ k, g k = m) (Classical.propDecidable _)
      (fun h => y (Classical.choose h)) (fun _ => X.vec.zero)
  have hz_at : ∀ k, z (g k) = y k := fun k => by
    have hmem : ∃ j, g j = g k := ⟨k, rfl⟩
    unfold z; split
    · rename_i hm; congr 1; exact hg_inj (Classical.choose_spec hm)
    · exact absurd hmem ‹_›
  have hz_zero : ∀ m, (∀ k, g k ≠ m) → z m = X.vec.zero := fun m hne => by
    unfold z; split
    · rename_i hm; exact absurd (Classical.choose_spec hm) (hne _)
    · rfl
  -- For every n, finSumV X n z = finSumV X (count n) y where count n = # { k | g k < n }
  have hpartial : ∀ n, ∃ c : Nat, (∀ k, k < c ↔ g k < n) ∧ finSumV X n z = finSumV X c y := by
    intro n
    induction n with
    | zero => exact ⟨0, fun k => by omega, rfl⟩
    | succ m ih =>
      let ⟨c, hc, hsum⟩ := ih
      by_cases heq : g c = m
      · refine ⟨c + 1, fun k => ?_, ?_⟩
        · constructor
          · intro hk
            by_cases hkc : k = c
            · rw [hkc, heq]; exact Nat.lt_succ_self m
            · exact Nat.lt_succ_of_lt ((hc k).mp (by omega))
          · intro hgk
            by_cases hlt : g k < m
            · exact Nat.lt_succ_of_lt ((hc k).mpr hlt)
            · have hgk_eq : g k = m := by omega
              have hkc : k = c := hg_inj (hgk_eq.trans heq.symm)
              omega
        · simp only [finSumV, hsum]
          rw [← heq, hz_at]
      · refine ⟨c, fun k => ?_, ?_⟩
        · constructor
          · intro hk; exact Nat.lt_succ_of_lt ((hc k).mp hk)
          · intro hgk
            by_cases hlt : g k < m
            · exact (hc k).mpr hlt
            · exfalso
              have hgk_eq : g k = m := by omega
              by_cases hkc : k < c
              · have := (hc k).mp hkc; omega
              · by_cases hkeq : k = c
                · exact heq (hkeq ▸ hgk_eq)
                · have hgt : g c < g k := hg_mono (by omega)
                  have hnot : ¬(g c < m) := fun h => Nat.lt_irrefl c ((hc c).mpr h)
                  omega
        · simp only [finSumV, hsum]
          have hzm : z m = X.vec.zero := hz_zero m fun k hkm => by
            by_cases hkc : k < c
            · have := (hc k).mp hkc; omega
            · by_cases hkeq : k = c
              · exact heq (hkeq ▸ hkm)
              · have hgt : g c < g k := hg_mono (by omega)
                have hnot : ¬(g c < m) := fun h => Nat.lt_irrefl c ((hc c).mpr h)
                omega
          rw [hzm, RealVecSpace.add_zero]
  intro ε hε
  let ⟨N, hN⟩ := hy ε hε
  refine ⟨g N + 1, fun n hn => ?_⟩
  let ⟨c, hc, hsum⟩ := hpartial n
  rw [hsum]
  have hNc : N ≤ c := by
    by_cases hlt : c < N
    · exfalso
      have hgN : g N < n := by omega
      have := (hc N).mpr hgN; omega
    · omega
  exact hN c hNc

/-- Elements of (∑ ℓ₁)_p for 1 < p < ∞: double sequences a : Nat → Nat → Real with
    ∑_k (∑_j |a(k, j)|)^p < ∞. -/
structure SumL1LpElem (p : Real) where
  val : Nat → Nat → Real
  row_summable : ∀ k, Summable (fun j => Real.abs (val k j))
  outer_summable : Summable (fun k => Real.rpow (tsum (fun j => Real.abs (val k j))) p)

theorem SumL1LpElem.ext {p : Real} {a b : SumL1LpElem p} (h : ∀ k j, a.val k j = b.val k j) : a = b := by
  cases a; cases b; simp only at h; congr; funext k j; exact h k j

noncomputable def SumL1LpElem.norm {p : Real} (a : SumL1LpElem p) : Real :=
  Real.rpow (tsum (fun k => Real.rpow (tsum (fun j => Real.abs (a.val k j))) p)) (1 / p)

noncomputable def SumL1LpElem.zero (p : Real) : SumL1LpElem p where
  val := fun _ _ => 0
  row_summable := fun _ => ⟨0, fun ε hε => ⟨0, fun n _ => by
    dsimp only; rw [finSum_congr (fun _ _ => Real.abs_zero), finSum_zero]
    have h0 : (0 : Real) - 0 = 0 := by grind
    rw [h0, Real.abs_zero]; exact hε.1⟩⟩
  outer_summable := ⟨0, fun ε hε => ⟨0, fun n _ => by
    dsimp only
    have hrow : tsum (fun _ => Real.abs (0 : Real)) = 0 :=
      (show HasSum (fun _ => Real.abs (0 : Real)) 0 from fun δ hδ => ⟨0, fun m _ => by
        dsimp only; rw [finSum_congr (fun _ _ => Real.abs_zero), finSum_zero]
        have h0 : (0 : Real) - 0 = 0 := by grind
        rw [h0, Real.abs_zero]; exact hδ.1⟩).tsum_eq
    rw [finSum_congr (fun _ _ => by rw [hrow, Real.rpow_zero_left]), finSum_zero]
    have h0 : (0 : Real) - 0 = 0 := by grind
    rw [h0, Real.abs_zero]; exact hε.1⟩⟩

noncomputable def SumL1LpElem.add {p : Real} (hp : 1 < p) (a b : SumL1LpElem p) : SumL1LpElem p where
  val := fun k j => a.val k j + b.val k j
  row_summable := fun k =>
    Summable.of_nonneg_le (fun j => Real.abs_nonneg _) (fun j => Real.abs_add_le _ _)
      ((a.row_summable k).add (b.row_summable k))
  outer_summable := by
    have hrow_le : ∀ k, tsum (fun j => Real.abs (a.val k j + b.val k j)) ≤
        tsum (fun j => Real.abs (a.val k j)) + tsum (fun j => Real.abs (b.val k j)) := fun k => by
      rw [← tsum_add (a.row_summable k) (b.row_summable k)]
      exact tsum_le_tsum (fun j => Real.abs_add_le _ _)
        (Summable.of_nonneg_le (fun j => Real.abs_nonneg _) (fun j => Real.abs_add_le _ _)
          ((a.row_summable k).add (b.row_summable k)))
        ((a.row_summable k).add (b.row_summable k))
    have hmink := (minkowski_tsum hp
      (a := fun k => tsum (fun j => Real.abs (a.val k j)))
      (b := fun k => tsum (fun j => Real.abs (b.val k j)))
      (by
        have heq : (fun k => Real.rpow (Real.abs (tsum (fun j => Real.abs (a.val k j)))) p) =
                   (fun k => Real.rpow (tsum (fun j => Real.abs (a.val k j))) p) := by
          funext k; rw [Real.abs_of_nonneg (tsum_nonneg (fun j => Real.abs_nonneg _) (a.row_summable k))]
        rw [heq]; exact a.outer_summable)
      (by
        have heq : (fun k => Real.rpow (Real.abs (tsum (fun j => Real.abs (b.val k j)))) p) =
                   (fun k => Real.rpow (tsum (fun j => Real.abs (b.val k j))) p) := by
          funext k; rw [Real.abs_of_nonneg (tsum_nonneg (fun j => Real.abs_nonneg _) (b.row_summable k))]
        rw [heq]; exact b.outer_summable)).1
    refine Summable.of_nonneg_le (fun k => Real.rpow_nonneg _ _) (fun k => ?_) hmink
    have hnn := tsum_nonneg (fun j => Real.abs_nonneg (a.val k j + b.val k j))
      (Summable.of_nonneg_le (fun j => Real.abs_nonneg _) (fun j => Real.abs_add_le _ _)
        ((a.row_summable k).add (b.row_summable k)))
    have hnn2 : 0 ≤ tsum (fun j => Real.abs (a.val k j)) + tsum (fun j => Real.abs (b.val k j)) := by
      have := tsum_nonneg (fun j => Real.abs_nonneg _) (a.row_summable k)
      have := tsum_nonneg (fun j => Real.abs_nonneg _) (b.row_summable k)
      grind
    rw [Real.abs_of_nonneg hnn2]
    exact Real.rpow_mono hnn (hrow_le k) (by grind)

noncomputable def SumL1LpElem.neg {p : Real} (a : SumL1LpElem p) : SumL1LpElem p where
  val := fun k j => -a.val k j
  row_summable := fun k => by
    have heq : (fun j => Real.abs (-a.val k j)) = (fun j => Real.abs (a.val k j)) := by
      funext j; exact Real.abs_neg _
    rw [heq]; exact a.row_summable k
  outer_summable := by
    have heq : (fun k => Real.rpow (tsum (fun j => Real.abs (-a.val k j))) p) =
               (fun k => Real.rpow (tsum (fun j => Real.abs (a.val k j))) p) := by
      funext k; congr 1; congr 1; funext j; exact Real.abs_neg _
    rw [heq]; exact a.outer_summable

noncomputable def SumL1LpElem.smul {p : Real} (c : Real) (a : SumL1LpElem p) : SumL1LpElem p where
  val := fun k j => c * a.val k j
  row_summable := fun k => by
    have heq : (fun j => Real.abs (c * a.val k j)) = (fun j => Real.abs c * Real.abs (a.val k j)) := by
      funext j; exact Real.abs_mul _ _
    rw [heq]; exact (a.row_summable k).smul (Real.abs c)
  outer_summable := by
    have heq : (fun k => Real.rpow (tsum (fun j => Real.abs (c * a.val k j))) p) =
               (fun k => Real.rpow (Real.abs c) p * Real.rpow (tsum (fun j => Real.abs (a.val k j))) p) := by
      funext k
      have h1 : (fun j => Real.abs (c * a.val k j)) = (fun j => Real.abs c * Real.abs (a.val k j)) := by
        funext j; exact Real.abs_mul _ _
      rw [h1, tsum_smul (Real.abs c) (a.row_summable k),
          Real.rpow_mul (Real.abs_nonneg c) (tsum_nonneg (fun j => Real.abs_nonneg _) (a.row_summable k))]
    rw [heq]; exact a.outer_summable.smul (Real.rpow (Real.abs c) p)

-- Coordinate bound: |a.val k j| ≤ a.norm
theorem SumL1LpElem.abs_val_le_norm {p : Real} (hp : 1 < p) (a : SumL1LpElem p) (k j : Nat) :
    Real.abs (a.val k j) ≤ a.norm := by
  have hp0 : 0 < p := by grind
  have h1p_nn : 0 ≤ 1 / p := (Real.div_pos Real.zero_lt_one hp0).1
  have hj : Real.abs (a.val k j) ≤ tsum (fun i => Real.abs (a.val k i)) := by
    have h1 := finSum_le_tsum (fun i => Real.abs_nonneg (a.val k i)) (a.row_summable k) (j + 1)
    have h2 : Real.abs (a.val k j) ≤ finSum (j + 1) (fun i => Real.abs (a.val k i)) := by
      simp only [finSum]; have := finSum_nonneg j (fun i _ => Real.abs_nonneg (a.val k i)); grind
    exact Real.le_trans h2 h1
  have hk : Real.rpow (tsum (fun i => Real.abs (a.val k i))) p ≤
            tsum (fun r => Real.rpow (tsum (fun i => Real.abs (a.val r i))) p) := by
    have h1 := finSum_le_tsum (fun r => Real.rpow_nonneg _ _) a.outer_summable (k + 1)
    have h2 : Real.rpow (tsum (fun i => Real.abs (a.val k i))) p ≤
              finSum (k + 1) (fun r => Real.rpow (tsum (fun i => Real.abs (a.val r i))) p) := by
      simp only [finSum]
      have hnn := finSum_nonneg k (f := fun r => Real.rpow (tsum (fun i => Real.abs (a.val r i))) p)
        (fun r _ => Real.rpow_nonneg _ _)
      grind
    exact Real.le_trans h2 h1
  have hpow := Real.rpow_mono (Real.rpow_nonneg _ _) hk h1p_nn
  have hrow_nn := tsum_nonneg (fun i => Real.abs_nonneg (a.val k i)) (a.row_summable k)
  rw [Real.rpow_rpow hrow_nn, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hrow_nn] at hpow
  exact Real.le_trans hj hpow

/-- The Banach space (∑ ℓ₁)_p for 1 < p < ∞. -/
noncomputable def SumL1Lp (p : Real) (hp : 1 < p) : BanachSpace where
  carrier := SumL1LpElem p
  vec := {
    zero := SumL1LpElem.zero p
    add := SumL1LpElem.add hp
    neg := SumL1LpElem.neg
    smul := SumL1LpElem.smul
    add_assoc := fun a b c => SumL1LpElem.ext fun k j => Real.add_assoc _ _ _
    add_comm := fun a b => SumL1LpElem.ext fun k j => Real.add_comm _ _
    zero_add := fun a => SumL1LpElem.ext fun k j => Real.zero_add _
    neg_add_cancel := fun a => SumL1LpElem.ext fun k j => Real.neg_add_cancel _
    smul_add := fun c a b => SumL1LpElem.ext fun k j => Real.left_distrib _ _ _
    add_smul := fun a b x => SumL1LpElem.ext fun k j => by change (a + b) * x.val k j = a * x.val k j + b * x.val k j; grind
    mul_smul := fun a b x => SumL1LpElem.ext fun k j => Real.mul_assoc _ _ _
    one_smul := fun x => SumL1LpElem.ext fun k j => Real.one_mul _
  }
  norm := SumL1LpElem.norm
  norm_nonneg := fun a => Real.rpow_nonneg _ _
  norm_eq_zero := fun a => by
    constructor
    · intro h0
      refine SumL1LpElem.ext fun k j => ?_
      have h1 := a.abs_val_le_norm hp k j; rw [h0] at h1
      have h2 := Real.abs_nonneg (a.val k j)
      exact Real.abs_eq_zero.mp (Real.le_antisymm h1 h2)
    · intro h0; rw [h0]
      change Real.rpow (tsum (fun k => Real.rpow (tsum (fun j => Real.abs (0 : Real))) p)) (1 / p) = 0
      have hz : tsum (fun k => Real.rpow (tsum (fun j => Real.abs (0 : Real))) p) = 0 :=
        (show HasSum (fun k => Real.rpow (tsum (fun j => Real.abs (0 : Real))) p) 0 from fun ε hε =>
          ⟨0, fun n _ => by
            dsimp only
            have hrow : tsum (fun j => Real.abs (0 : Real)) = 0 :=
              (show HasSum (fun _ => Real.abs (0 : Real)) 0 from fun δ hδ => ⟨0, fun m _ => by
                dsimp only; rw [finSum_congr (fun _ _ => Real.abs_zero), finSum_zero]
                have hz0 : (0 : Real) - 0 = 0 := by grind
                rw [hz0, Real.abs_zero]; exact hδ.1⟩).tsum_eq
            rw [finSum_congr (fun _ _ => by rw [hrow, Real.rpow_zero_left]), finSum_zero]
            have hz0 : (0 : Real) - 0 = 0 := by grind
            rw [hz0, Real.abs_zero]; exact hε.1⟩).tsum_eq
      rw [hz, Real.rpow_zero_left]
  norm_smul := fun c a => by
    have hp0 : 0 < p := by grind
    unfold SumL1LpElem.norm SumL1LpElem.smul
    have heq : (fun k => Real.rpow (tsum (fun j => Real.abs (c * a.val k j))) p) =
               (fun k => Real.rpow (Real.abs c) p * Real.rpow (tsum (fun j => Real.abs (a.val k j))) p) := by
      funext k
      have h1 : (fun j => Real.abs (c * a.val k j)) = (fun j => Real.abs c * Real.abs (a.val k j)) := by
        funext j; exact Real.abs_mul _ _
      rw [h1, tsum_smul (Real.abs c) (a.row_summable k),
          Real.rpow_mul (Real.abs_nonneg c) (tsum_nonneg (fun j => Real.abs_nonneg _) (a.row_summable k))]
    change Real.rpow (tsum (fun k => Real.rpow (tsum (fun j => Real.abs (c * a.val k j))) p)) (1 / p) =
           Real.abs c * Real.rpow (tsum (fun k => Real.rpow (tsum (fun j => Real.abs (a.val k j))) p)) (1 / p)
    rw [heq, tsum_smul (Real.rpow (Real.abs c) p) a.outer_summable,
        Real.rpow_mul (Real.rpow_nonneg _ _) (tsum_nonneg (fun k => Real.rpow_nonneg _ _) a.outer_summable),
        Real.rpow_rpow (Real.abs_nonneg c), Real.mul_div_cancel (Ne.symm hp0.2),
        Real.rpow_one_right (Real.abs_nonneg c)]
  norm_add_le := fun a b => by
    have hp0 : 0 < p := by grind
    have h1p_nn : 0 ≤ 1 / p := (Real.div_pos Real.zero_lt_one hp0).1
    have hmink := minkowski_tsum hp
      (a := fun k => tsum (fun j => Real.abs (a.val k j)))
      (b := fun k => tsum (fun j => Real.abs (b.val k j)))
      (by
        have heq : (fun k => Real.rpow (Real.abs (tsum (fun j => Real.abs (a.val k j)))) p) =
                   (fun k => Real.rpow (tsum (fun j => Real.abs (a.val k j))) p) := by
          funext k; rw [Real.abs_of_nonneg (tsum_nonneg (fun j => Real.abs_nonneg _) (a.row_summable k))]
        rw [heq]; exact a.outer_summable)
      (by
        have heq : (fun k => Real.rpow (Real.abs (tsum (fun j => Real.abs (b.val k j)))) p) =
                   (fun k => Real.rpow (tsum (fun j => Real.abs (b.val k j))) p) := by
          funext k; rw [Real.abs_of_nonneg (tsum_nonneg (fun j => Real.abs_nonneg _) (b.row_summable k))]
        rw [heq]; exact b.outer_summable)
    have hle : tsum (fun k => Real.rpow (tsum (fun j => Real.abs ((SumL1LpElem.add hp a b).val k j))) p) ≤
        tsum (fun k => Real.rpow (Real.abs (tsum (fun j => Real.abs (a.val k j)) + tsum (fun j => Real.abs (b.val k j)))) p) := by
      refine tsum_le_tsum (fun k => ?_) (SumL1LpElem.add hp a b).outer_summable hmink.1
      have hrow_le : tsum (fun j => Real.abs (a.val k j + b.val k j)) ≤
          tsum (fun j => Real.abs (a.val k j)) + tsum (fun j => Real.abs (b.val k j)) := by
        rw [← tsum_add (a.row_summable k) (b.row_summable k)]
        exact tsum_le_tsum (fun j => Real.abs_add_le _ _) ((SumL1LpElem.add hp a b).row_summable k)
          ((a.row_summable k).add (b.row_summable k))
      have hnn := tsum_nonneg (fun j => Real.abs_nonneg _) ((SumL1LpElem.add hp a b).row_summable k)
      have hnn2 : 0 ≤ tsum (fun j => Real.abs (a.val k j)) + tsum (fun j => Real.abs (b.val k j)) := by
        have := tsum_nonneg (fun j => Real.abs_nonneg _) (a.row_summable k)
        have := tsum_nonneg (fun j => Real.abs_nonneg _) (b.row_summable k)
        grind
      rw [Real.abs_of_nonneg hnn2]
      exact Real.rpow_mono hnn hrow_le hp0.1
    have hpow := Real.rpow_mono (tsum_nonneg (fun k => Real.rpow_nonneg _ _) (SumL1LpElem.add hp a b).outer_summable)
      hle h1p_nn
    have hfin := Real.le_trans hpow hmink.2
    have ha_eq : (fun k => Real.rpow (Real.abs (tsum (fun j => Real.abs (a.val k j)))) p) =
                 (fun k => Real.rpow (tsum (fun j => Real.abs (a.val k j))) p) := by
      funext k; rw [Real.abs_of_nonneg (tsum_nonneg (fun j => Real.abs_nonneg _) (a.row_summable k))]
    have hb_eq : (fun k => Real.rpow (Real.abs (tsum (fun j => Real.abs (b.val k j)))) p) =
                 (fun k => Real.rpow (tsum (fun j => Real.abs (b.val k j))) p) := by
      funext k; rw [Real.abs_of_nonneg (tsum_nonneg (fun j => Real.abs_nonneg _) (b.row_summable k))]
    rw [ha_eq, hb_eq] at hfin; exact hfin
  complete := fun u hu => by
    have hp0 : 0 < p := by grind
    have h1p_nn : 0 ≤ 1 / p := (Real.div_pos Real.zero_lt_one hp0).1
    -- Pointwise Cauchy
    have hpt : ∀ k j, ∃ L, TendsTo (fun n => (u n).val k j) L := fun k j =>
      IsCauchyR.converges fun ε hε =>
        let ⟨N, hN⟩ := hu ε hε
        ⟨N, fun m n hm hn => Real.le_trans ((SumL1LpElem.add hp (u m) (SumL1LpElem.neg (u n))).abs_val_le_norm hp k j)
          (hN m n hm hn)⟩
    let limVal (k j : Nat) : Real := Classical.choose (hpt k j)
    have hlimVal : ∀ k j, TendsTo (fun n => (u n).val k j) (limVal k j) :=
      fun k j => Classical.choose_spec (hpt k j)
    -- Finite block bound: for any K, J and n >= N, (∑_{k<K} (∑_{j<J} |(u n)(k,j) - limVal(k,j)|)^p)^(1/p) <= ε
    have htail_fin : ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → ∀ K J : Nat,
        finSum K (fun k => Real.rpow (finSum J (fun j => Real.abs ((u n).val k j - limVal k j))) p) ≤ Real.rpow ε p := by
      intro ε hε
      let ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun n hn K J => ?_⟩
      -- For every m >= N, finSum K (fun k => rpow (finSum J (fun j => |(u n)(k,j) - (u m)(k,j)|)) p) <= rpow ε p
      have hm_le : ∀ m, N ≤ m →
          finSum K (fun k => Real.rpow (finSum J (fun j => Real.abs ((u n).val k j - (u m).val k j))) p) ≤ Real.rpow ε p := by
        intro m hm
        have hd : (SumL1LpElem.add hp (u n) (SumL1LpElem.neg (u m))).norm ≤ ε := hN n m hn hm
        have h1 : finSum K (fun k => Real.rpow (finSum J (fun j => Real.abs ((u n).val k j - (u m).val k j))) p) ≤
            tsum (fun k => Real.rpow (tsum (fun j => Real.abs ((SumL1LpElem.add hp (u n) (SumL1LpElem.neg (u m))).val k j))) p) := by
          refine Real.le_trans (finSum_le_finSum K fun k _ => ?_)
            (finSum_le_tsum (fun k => Real.rpow_nonneg _ _) (SumL1LpElem.add hp (u n) (SumL1LpElem.neg (u m))).outer_summable K)
          refine Real.rpow_mono (finSum_nonneg J (fun j _ => Real.abs_nonneg _)) ?_ hp0.1
          exact finSum_le_tsum (fun j => Real.abs_nonneg _) ((SumL1LpElem.add hp (u n) (SumL1LpElem.neg (u m))).row_summable k) J
        have h2 := Real.rpow_mono (Real.rpow_nonneg _ _) hd hp0.1
        have hnn_sum : 0 ≤ tsum (fun k => Real.rpow (tsum (fun j => Real.abs ((SumL1LpElem.add hp (u n) (SumL1LpElem.neg (u m))).val k j))) p) :=
          tsum_nonneg (fun k => Real.rpow_nonneg _ _) (SumL1LpElem.add hp (u n) (SumL1LpElem.neg (u m))).outer_summable
        change Real.rpow (Real.rpow (tsum (fun k => Real.rpow (tsum (fun j => Real.abs ((SumL1LpElem.add hp (u n) (SumL1LpElem.neg (u m))).val k j))) p)) (1 / p)) p ≤ Real.rpow ε p at h2
        rw [Real.rpow_rpow hnn_sum, Real.div_mul_cancel (Ne.symm hp0.2), Real.rpow_one_right hnn_sum] at h2
        exact Real.le_trans h1 h2
      -- Pass to limit as m -> ∞ using continuity of finite sums and rpow!
      -- Even simpler: for any δ > 0, pick m >= N so |(u m)(k,j) - limVal(k,j)| <= δ for all k < K, j < J
      -- Then finSum J |u n - lim| <= finSum J |u n - u m| + J * δ, so by Minkowski (finSum K ...)^(1/p) <= ε + K^(1/p) * J * δ!
      have hpow_le : Real.rpow (finSum K (fun k => Real.rpow (finSum J (fun j => Real.abs ((u n).val k j - limVal k j))) p)) (1 / p) ≤ ε := by
        exact Classical.byContradiction fun hnot => by
          let L0 := Real.rpow (finSum K (fun k => Real.rpow (finSum J (fun j => Real.abs ((u n).val k j - limVal k j))) p)) (1 / p)
          have hgap : 0 < L0 - ε := by grind
          let C := Real.rpow ((K : Real) + 1) (1 / p) * ((J : Real) + 1)
          have hCpos : 0 < C := Real.mul_pos (Real.rpow_pos (by have := Real.ofNat_nonneg K; grind) _)
            (by have := Real.ofNat_nonneg J; grind)
          let δ := (L0 - ε) / (2 * C)
          have hδpos : 0 < δ := Real.div_pos hgap (by grind)
          -- Find M >= N such that ∀ m ≥ M, ∀ k < K, ∀ j < J, |(u m)(k,j) - limVal(k,j)| ≤ δ
          have hexm : ∀ r : Nat, ∃ M, N ≤ M ∧ ∀ m, M ≤ m → ∀ k < r, ∀ j < J,
              Real.abs ((u m).val k j - limVal k j) ≤ δ := by
            intro r
            induction r with
            | zero => exact ⟨N, Nat.le_refl N, fun _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩
            | succ r' ihr =>
              let ⟨M1, hM1N, hM1⟩ := ihr
              have hexj : ∀ s : Nat, ∃ M, M1 ≤ M ∧ ∀ m, M ≤ m → ∀ j < s,
                  Real.abs ((u m).val r' j - limVal r' j) ≤ δ := by
                intro s
                induction s with
                | zero => exact ⟨M1, Nat.le_refl M1, fun _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩
                | succ s' ihs =>
                  let ⟨M2, hM2, hM2p⟩ := ihs
                  let ⟨M3, hM3⟩ := hlimVal r' s' δ hδpos
                  refine ⟨Nat.max M2 M3, Nat.le_trans hM2 (Nat.le_max_left _ _), fun m hm j hj => ?_⟩
                  by_cases hlt : j < s'
                  · exact hM2p m (Nat.le_trans (Nat.le_max_left _ _) hm) j hlt
                  · have heq : j = s' := by omega
                    rw [heq]; exact hM3 m (Nat.le_trans (Nat.le_max_right _ _) hm)
              let ⟨M, hMM1, hM⟩ := hexj J
              refine ⟨M, Nat.le_trans hM1N hMM1, fun m hm k hk j hj => ?_⟩
              by_cases hlt : k < r'
              · exact hM1 m (Nat.le_trans hMM1 hm) k hlt j hj
              · have heq : k = r' := by omega
                rw [heq]; exact hM m hm j hj
          let ⟨M, hMN, hM⟩ := hexm K
          -- Apply Minkowski to a k = finSum J |u n - u M| and b k = J * δ
          have hrow_tri : ∀ k < K,
              finSum J (fun j => Real.abs ((u n).val k j - limVal k j)) ≤
              finSum J (fun j => Real.abs ((u n).val k j - (u M).val k j)) + ((J : Real) * δ) := by
            intro k hk
            have h1 : finSum J (fun j => Real.abs ((u n).val k j - limVal k j)) ≤
                      finSum J (fun j => Real.abs ((u n).val k j - (u M).val k j) + δ) := by
              refine finSum_le_finSum J fun j hj => ?_
              have hsp : (u n).val k j - limVal k j =
                         ((u n).val k j - (u M).val k j) + ((u M).val k j - limVal k j) := by grind
              rw [hsp]
              have htri := Real.abs_add_le ((u n).val k j - (u M).val k j) ((u M).val k j - limVal k j)
              have hd := hM M (Nat.le_refl M) k hk j hj
              grind
            rw [finSum_add, finSum_const] at h1; exact h1
          have hmink := minkowski_finSum K
            (fun k => finSum J (fun j => Real.abs ((u n).val k j - (u M).val k j)))
            (fun _ => (J : Real) * δ) hp
          have hL0_le : L0 ≤ Real.rpow (finSum K (fun k => Real.rpow
              (Real.abs (finSum J (fun j => Real.abs ((u n).val k j - (u M).val k j)) + (J : Real) * δ)) p)) (1 / p) := by
            refine Real.rpow_mono (finSum_nonneg K (fun k _ => Real.rpow_nonneg _ _))
              (finSum_le_finSum K fun k hk => ?_) h1p_nn
            have hnn1 := finSum_nonneg J (fun j _ => Real.abs_nonneg ((u n).val k j - limVal k j))
            have hnn2 : 0 ≤ finSum J (fun j => Real.abs ((u n).val k j - (u M).val k j)) + (J : Real) * δ := by
              have := finSum_nonneg J (fun j _ => Real.abs_nonneg ((u n).val k j - (u M).val k j))
              have := Real.mul_nonneg (Real.ofNat_nonneg J) hδpos.1; grind
            rw [Real.abs_of_nonneg hnn2]
            exact Real.rpow_mono hnn1 (hrow_tri k hk) hp0.1
          have ht1 : Real.rpow (finSum K (fun k => Real.rpow (Real.abs (finSum J (fun j => Real.abs ((u n).val k j - (u M).val k j)))) p)) (1 / p) ≤ ε := by
            have heq : finSum K (fun k => Real.rpow (Real.abs (finSum J (fun j => Real.abs ((u n).val k j - (u M).val k j)))) p) =
                       finSum K (fun k => Real.rpow (finSum J (fun j => Real.abs ((u n).val k j - (u M).val k j))) p) :=
              finSum_congr fun k _ => by rw [Real.abs_of_nonneg (finSum_nonneg J (fun j _ => Real.abs_nonneg _))]
            rw [heq]
            have h2 := Real.rpow_mono (finSum_nonneg K (fun k _ => Real.rpow_nonneg _ _)) (hm_le M hMN) h1p_nn
            rw [Real.rpow_rpow hε.1, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hε.1] at h2
            exact h2
          have ht2 : Real.rpow (finSum K (fun _ => Real.rpow (Real.abs ((J : Real) * δ)) p)) (1 / p) ≤ (L0 - ε) / 2 := by
            have hnnJ : 0 ≤ (J : Real) * δ := Real.mul_nonneg (Real.ofNat_nonneg J) hδpos.1
            have hconst : finSum K (fun _ => Real.rpow (Real.abs ((J : Real) * δ)) p) =
                          (K : Real) * Real.rpow ((J : Real) * δ) p := by
              rw [finSum_congr (fun _ _ => by rw [Real.abs_of_nonneg hnnJ]), finSum_const]
            rw [hconst, Real.rpow_mul (Real.ofNat_nonneg K) (Real.rpow_nonneg _ _),
                Real.rpow_rpow hnnJ, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hnnJ]
            have hKle : Real.rpow (K : Real) (1 / p) ≤ Real.rpow ((K : Real) + 1) (1 / p) :=
              Real.rpow_mono (Real.ofNat_nonneg K) (by grind) h1p_nn
            have hJle : (J : Real) * δ ≤ ((J : Real) + 1) * δ :=
              Real.mul_le_mul_of_nonneg_right (by grind) hδpos.1
            have hprod : Real.rpow (K : Real) (1 / p) * ((J : Real) * δ) ≤ C * δ := by
              have ha := Real.mul_le_mul_of_nonneg_right hKle hnnJ
              have hb := Real.mul_le_mul_of_nonneg_left hJle (Real.rpow_nonneg ((K : Real) + 1) (1 / p))
              have hCeq : Real.rpow ((K : Real) + 1) (1 / p) * (((J : Real) + 1) * δ) = C * δ := by
                show Real.rpow ((K : Real) + 1) (1 / p) * (((J : Real) + 1) * δ) =
                     (Real.rpow ((K : Real) + 1) (1 / p) * ((J : Real) + 1)) * δ; grind
              rw [hCeq] at hb; exact Real.le_trans ha hb
            have hCδ : C * δ = (L0 - ε) / 2 := by
              show C * ((L0 - ε) / (2 * C)) = (L0 - ε) / 2
              have h1 : (2 * C) * ((L0 - ε) / (2 * C)) = L0 - ε := Real.mul_div_cancel (by grind)
              have h2 : (2 : Real) * ((L0 - ε) / 2) = L0 - ε := Real.mul_div_cancel (by grind)
              grind
            grind
          have h2d : (2 : Real) * ((L0 - ε) / 2) = L0 - ε := Real.mul_div_cancel (by grind)
          grind
      have h2 := Real.rpow_mono (Real.rpow_nonneg _ _) hpow_le hp0.1
      rw [Real.rpow_rpow (finSum_nonneg K (fun k _ => Real.rpow_nonneg _ _)),
          Real.div_mul_cancel (Ne.symm hp0.2),
          Real.rpow_one_right (finSum_nonneg K (fun k _ => Real.rpow_nonneg _ _))] at h2
      exact h2
    -- Helper: if ∀ J, finSum K (fun k => (finSum J (f k))^p) ≤ M^p, then finSum K (fun k => (tsum (f k))^p) ≤ M^p
    have hpass_J : ∀ (f : Nat → Nat → Real) (hf_nn : ∀ k j, 0 ≤ f k j) (hf_sum : ∀ k, Summable (f k))
        (K : Nat) (M : Real) (hM : 0 ≤ M)
        (hb : ∀ J, finSum K (fun k => Real.rpow (finSum J (f k)) p) ≤ Real.rpow M p),
        finSum K (fun k => Real.rpow (tsum (f k)) p) ≤ Real.rpow M p := by
      intro f hf_nn hf_sum K M hM hb
      have hpow_le : Real.rpow (finSum K (fun k => Real.rpow (tsum (f k)) p)) (1 / p) ≤ M := by
        exact Classical.byContradiction fun hnot => by
          let L0 := Real.rpow (finSum K (fun k => Real.rpow (tsum (f k)) p)) (1 / p)
          have hgap : 0 < L0 - M := by grind
          let C := Real.rpow ((K : Real) + 1) (1 / p)
          have hCpos : 0 < C := Real.rpow_pos (by have := Real.ofNat_nonneg K; grind) _
          let δ := (L0 - M) / (2 * C)
          have hδpos : 0 < δ := Real.div_pos hgap (by grind)
          have hexJ : ∀ r : Nat, ∃ J, ∀ k < r, tsum (f k) - finSum J (f k) ≤ δ := by
            intro r
            induction r with
            | zero => exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
            | succ r' ihr =>
              let ⟨J1, hJ1⟩ := ihr
              let ⟨J2, hJ2⟩ := (hf_sum r').hasSum δ hδpos
              refine ⟨Nat.max J1 J2, fun k hk => ?_⟩
              by_cases hlt : k < r'
              · have h1 := hJ1 k hlt
                have h2 := finSum_mono (hf_nn k) (Nat.le_max_left J1 J2)
                grind
              · have heq : k = r' := by omega
                rw [heq]
                have h1 := (Real.abs_le.mp (hJ2 (Nat.max J1 J2) (Nat.le_max_right J1 J2))).1
                grind
          let ⟨J, hJ⟩ := hexJ K
          have hmink := minkowski_finSum K (fun k => finSum J (f k)) (fun _ => δ) hp
          have hL0_le : L0 ≤ Real.rpow (finSum K (fun k => Real.rpow (Real.abs (finSum J (f k) + δ)) p)) (1 / p) := by
            refine Real.rpow_mono (finSum_nonneg K (fun k _ => Real.rpow_nonneg _ _))
              (finSum_le_finSum K fun k hk => ?_) h1p_nn
            have hnn1 := tsum_nonneg (hf_nn k) (hf_sum k)
            have hnn2 : 0 ≤ finSum J (f k) + δ := by
              have := finSum_nonneg J (fun j _ => hf_nn k j); grind
            rw [Real.abs_of_nonneg hnn2]
            exact Real.rpow_mono hnn1 (by have := hJ k hk; grind) hp0.1
          have ht1 : Real.rpow (finSum K (fun k => Real.rpow (Real.abs (finSum J (f k))) p)) (1 / p) ≤ M := by
            have heq : finSum K (fun k => Real.rpow (Real.abs (finSum J (f k))) p) =
                       finSum K (fun k => Real.rpow (finSum J (f k)) p) :=
              finSum_congr fun k _ => by rw [Real.abs_of_nonneg (finSum_nonneg J (fun j _ => hf_nn k j))]
            rw [heq]
            have h2 := Real.rpow_mono (finSum_nonneg K (fun k _ => Real.rpow_nonneg _ _)) (hb J) h1p_nn
            rw [Real.rpow_rpow hM, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hM] at h2
            exact h2
          have ht2 : Real.rpow (finSum K (fun _ => Real.rpow (Real.abs δ) p)) (1 / p) ≤ (L0 - M) / 2 := by
            have hconst : finSum K (fun _ => Real.rpow (Real.abs δ) p) = (K : Real) * Real.rpow δ p := by
              rw [finSum_congr (fun _ _ => by rw [Real.abs_of_nonneg hδpos.1]), finSum_const]
            rw [hconst, Real.rpow_mul (Real.ofNat_nonneg K) (Real.rpow_nonneg _ _),
                Real.rpow_rpow hδpos.1, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hδpos.1]
            have hKle : Real.rpow (K : Real) (1 / p) ≤ C :=
              Real.rpow_mono (Real.ofNat_nonneg K) (by grind) h1p_nn
            have hprod := Real.mul_le_mul_of_nonneg_right hKle hδpos.1
            have hCδ : C * δ = (L0 - M) / 2 := by
              show C * ((L0 - M) / (2 * C)) = (L0 - M) / 2
              have h1 : (2 * C) * ((L0 - M) / (2 * C)) = L0 - M := Real.mul_div_cancel (by grind)
              have h2 : (2 : Real) * ((L0 - M) / 2) = L0 - M := Real.mul_div_cancel (by grind)
              grind
            grind
          have h2d : (2 : Real) * ((L0 - M) / 2) = L0 - M := Real.mul_div_cancel (by grind)
          grind
      have h2 := Real.rpow_mono (Real.rpow_nonneg _ _) hpow_le hp0.1
      rw [Real.rpow_rpow (finSum_nonneg K (fun k _ => Real.rpow_nonneg _ _)),
          Real.div_mul_cancel (Ne.symm hp0.2),
          Real.rpow_one_right (finSum_nonneg K (fun k _ => Real.rpow_nonneg _ _))] at h2
      exact h2
    -- From htail_fin for ε = 1, construct diff = u N0 - limVal ∈ SumL1LpElem p, then lim = u N0 - diff!
    let ⟨N0, hN0⟩ := htail_fin 1 Real.zero_lt_one
    have hdiff_row : ∀ k, Summable (fun j => Real.abs ((u N0).val k j - limVal k j)) := fun k => by
      refine Summable.of_nonneg_bounded (fun j => Real.abs_nonneg _) ⟨1, fun J => ?_⟩
      have h1 := hN0 N0 (Nat.le_refl N0) (k + 1) J
      rw [Real.rpow_one_left] at h1
      have h2 : Real.rpow (finSum J (fun j => Real.abs ((u N0).val k j - limVal k j))) p ≤ 1 := by
        have hstep : Real.rpow (finSum J (fun j => Real.abs ((u N0).val k j - limVal k j))) p ≤
                     finSum (k + 1) (fun r => Real.rpow (finSum J (fun j => Real.abs ((u N0).val r j - limVal r j))) p) := by
          simp only [finSum]
          have hnn := finSum_nonneg k (f := fun r => Real.rpow (finSum J (fun j => Real.abs ((u N0).val r j - limVal r j))) p)
            (fun r _ => Real.rpow_nonneg _ _)
          grind
        exact Real.le_trans hstep h1
      have h3 := Real.rpow_mono (Real.rpow_nonneg _ _) h2 h1p_nn
      rw [Real.rpow_rpow (finSum_nonneg J (fun j _ => Real.abs_nonneg _)),
          Real.mul_div_cancel (Ne.symm hp0.2),
          Real.rpow_one_right (finSum_nonneg J (fun j _ => Real.abs_nonneg _)),
          Real.rpow_one_left] at h3
      exact h3
    have hdiff_outer : Summable (fun k => Real.rpow (tsum (fun j => Real.abs ((u N0).val k j - limVal k j))) p) := by
      refine Summable.of_nonneg_bounded (fun k => Real.rpow_nonneg _ _) ⟨Real.rpow 1 p, fun K => ?_⟩
      exact hpass_J (fun k j => Real.abs ((u N0).val k j - limVal k j))
        (fun _ _ => Real.abs_nonneg _) hdiff_row K 1 Real.zero_lt_one.1 (hN0 N0 (Nat.le_refl N0) K)
    let diffElem : SumL1LpElem p := ⟨fun k j => (u N0).val k j - limVal k j, hdiff_row, hdiff_outer⟩
    let limElem : SumL1LpElem p := SumL1LpElem.add hp (u N0) (SumL1LpElem.neg diffElem)
    have hlim_val : ∀ k j, limElem.val k j = limVal k j := fun k j => by
      change (u N0).val k j + -((u N0).val k j - limVal k j) = limVal k j; grind
    refine ⟨limElem, fun ε hε => ?_⟩
    let ⟨N, hN⟩ := htail_fin ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hsub_val : ∀ k j, (SumL1LpElem.add hp (u n) (SumL1LpElem.neg limElem)).val k j = (u n).val k j - limVal k j :=
      fun k j => by change (u n).val k j + -(limElem.val k j) = (u n).val k j - limVal k j; rw [hlim_val]; rfl
    have hfinK : ∀ K, finSum K (fun k => Real.rpow (tsum (fun j => Real.abs ((SumL1LpElem.add hp (u n) (SumL1LpElem.neg limElem)).val k j))) p) ≤ Real.rpow ε p := fun K => by
      have heq : (fun k => Real.rpow (tsum (fun j => Real.abs ((SumL1LpElem.add hp (u n) (SumL1LpElem.neg limElem)).val k j))) p) =
                 (fun k => Real.rpow (tsum (fun j => Real.abs ((u n).val k j - limVal k j))) p) := by
        funext k; congr 1; congr 1; funext j; rw [hsub_val]
      rw [heq]
      exact hpass_J (fun k j => Real.abs ((u n).val k j - limVal k j))
        (fun _ _ => Real.abs_nonneg _)
        (fun k => by
          have heqk : (fun j => Real.abs ((u n).val k j - limVal k j)) =
                      (fun j => Real.abs ((SumL1LpElem.add hp (u n) (SumL1LpElem.neg limElem)).val k j)) := by
            funext j; rw [hsub_val]
          rw [heqk]; exact (SumL1LpElem.add hp (u n) (SumL1LpElem.neg limElem)).row_summable k)
        K ε hε.1 (hN n hn K)
    have htsum_le := tsum_le_of_finSum_le (SumL1LpElem.add hp (u n) (SumL1LpElem.neg limElem)).outer_summable hfinK
    have hnn_out := tsum_nonneg (fun k => Real.rpow_nonneg _ _) (SumL1LpElem.add hp (u n) (SumL1LpElem.neg limElem)).outer_summable
    have hfinal := Real.rpow_mono hnn_out htsum_le h1p_nn
    rw [Real.rpow_rpow hε.1, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hε.1] at hfinal
    exact hfinal

/-- Canonical normalized 1-unconditional basis vector e_m of (∑ ℓ₁)_p via Cantor pairing. -/
noncomputable def sumL1LpBasis (p : Real) (_hp : 1 < p) (m : Nat) : SumL1LpElem p where
  val := fun k j => if k = (cantorUnpair m).1 ∧ j = (cantorUnpair m).2 then 1 else 0
  row_summable := fun k =>
    ⟨finSum ((cantorUnpair m).2 + 1) (fun j => Real.abs (if k = (cantorUnpair m).1 ∧ j = (cantorUnpair m).2 then 1 else 0)),
     HasSum.of_finite_support ((cantorUnpair m).2 + 1) fun j hj => by
       have hne : j ≠ (cantorUnpair m).2 := by omega
       simp [hne, Real.abs_zero]⟩
  outer_summable :=
    ⟨finSum ((cantorUnpair m).1 + 1) (fun k => Real.rpow (tsum (fun j => Real.abs (if k = (cantorUnpair m).1 ∧ j = (cantorUnpair m).2 then 1 else 0))) p),
     HasSum.of_finite_support ((cantorUnpair m).1 + 1) fun k hk => by
       have hne : k ≠ (cantorUnpair m).1 := by omega
       have hrow0 : tsum (fun j => Real.abs (if k = (cantorUnpair m).1 ∧ j = (cantorUnpair m).2 then 1 else 0)) = 0 :=
         (show HasSum (fun j => Real.abs (if k = (cantorUnpair m).1 ∧ j = (cantorUnpair m).2 then 1 else 0)) 0 from fun ε hε => ⟨0, fun n _ => by
           dsimp only
           rw [finSum_congr (g := fun _ => 0) (fun _ _ => by simp [hne, Real.abs_zero]), finSum_zero]
           have h0 : (0 : Real) - 0 = 0 := by grind
           rw [h0, Real.abs_zero]; exact hε.1⟩).tsum_eq
       rw [hrow0, Real.rpow_zero_left]⟩

/-! ============================================================================
    EXACT DEFINITIONS OF p-COMPACT, p-AP, E-COMPACT, E-AP (KIM & ZHENG 2020)
    ============================================================================ -/

/-- A sequence (x_n) in X belongs to ℓ_p(X). -/
def IsLpSeq (X : BanachSpace) (p : Real) (x : Nat → X.carrier) : Prop :=
  Summable (fun n => Real.rpow (X.norm (x n)) p)

/-- Membership in p-co(x_n) = { ∑ α_n x_n : (α_n) ∈ B_{ℓ_{p*}} }. -/
def InPCo (X : BanachSpace) (p : Real) (x : Nat → X.carrier) (y : X.carrier) : Prop :=
  ∃ α : Nat → Real,
    Summable (fun n => Real.rpow (Real.abs (α n)) (conjExp p)) ∧
    tsum (fun n => Real.rpow (Real.abs (α n)) (conjExp p)) ≤ 1 ∧
    HasSumV X (fun n => X.vec.smul (α n) (x n)) y

/-- A subset K ⊂ X is p-compact (Kim & Zheng 2020, Section 3). -/
def IsPCompact (X : BanachSpace) (p : Real) (K : X.carrier → Prop) : Prop :=
  ∃ x : Nat → X.carrier, IsLpSeq X p x ∧ ∀ y, K y → InPCo X p x y

/-- A Banach space X has the p-AP (Kim & Zheng 2020, Definition 10). -/
def HasPAP (p : Real) (X : BanachSpace) : Prop :=
  ∀ K : X.carrier → Prop, IsPCompact X p K →
    ∀ ε : Real, 0 < ε →
      ∃ T : BoundedLinearMap X X, IsFiniteRank X T ∧
        ∀ y, K y → X.norm (X.sub y (T.toFun y)) ≤ ε

/-- A subset K ⊂ X is E-compact relative to a Banach space E with normalized 1-unconditional basis (e_m)
    (Kim & Zheng 2020, Section 3). -/
def IsECompact (E : BanachSpace) (e : Nat → E.carrier) (X : BanachSpace) (K : X.carrier → Prop) : Prop :=
  ∃ z : Nat → X.carrier,
    (∃ a : E.carrier, HasSumV E (fun m => E.vec.smul (X.norm (z m)) (e m)) a) ∧
    ∀ y, K y →
      ∃ φ : BoundedLinearMap E RealBanach, φ.opNorm ≤ 1 ∧
        HasSumV X (fun m => X.vec.smul (evalF φ (e m)) (z m)) y

/-- A Banach space X has the E-AP (Kim & Zheng 2020, Definition 11). -/
def HasEAP (E : BanachSpace) (e : Nat → E.carrier) (X : BanachSpace) : Prop :=
  ∀ K : X.carrier → Prop, IsECompact E e X K →
    ∀ ε : Real, 0 < ε →
      ∃ T : BoundedLinearMap X X, IsFiniteRank X T ∧
        ∀ y, K y → X.norm (X.sub y (T.toFun y)) ≤ ε

/-- A Banach space X has the (∑ ℓ₁)_p-AP. -/
def HasSumL1LpAP (p : Real) (hp : 1 < p) (X : BanachSpace) : Prop :=
  HasEAP (SumL1Lp p hp) (sumL1LpBasis p hp) X

/-- THEOREM 1 (Embedding Lemma): Every p-compact subset of Y is (∑ ℓ₁)_p-compact.
    Consequently, if Y has the (∑ ℓ₁)_p-AP, then Y has the p-AP. -/
theorem pCompact_is_sumL1LpCompact (p : Real) (hp : 1 < p) (Y : BanachSpace)
    (K : Y.carrier → Prop) (hK : IsPCompact Y p K) :
    IsECompact (SumL1Lp p hp) (sumL1LpBasis p hp) Y K := by
  let ⟨x, hxLp, hxK⟩ := hK
  have hp0 : 0 < p := by grind
  have h1p_nn : 0 ≤ 1 / p := (Real.div_pos Real.zero_lt_one hp0).1
  let E := SumL1Lp p hp
  let e := sumL1LpBasis p hp
  -- Embed (x_k) into the first coordinate (k, 0) of each ℓ₁ block!
  let z (m : Nat) : Y.carrier :=
    @dite _ (∃ k, cantorPair k 0 = m) (Classical.propDecidable _)
      (fun h => x (Classical.choose h)) (fun _ => Y.vec.zero)
  have hz_at : ∀ k, z (cantorPair k 0) = x k := fun k => by
    have hmem : ∃ r, cantorPair r 0 = cantorPair k 0 := ⟨k, rfl⟩
    unfold z; split
    · rename_i hm; congr 1; exact (cantorPair_inj (Classical.choose_spec hm)).1
    · exact absurd hmem ‹_›
  have hz_zero : ∀ m, (∀ k, cantorPair k 0 ≠ m) → z m = Y.vec.zero := fun m hne => by
    unfold z; split
    · rename_i hm; exact absurd (Classical.choose_spec hm) (hne _)
    · rfl
  refine ⟨z, ?_, ?_⟩
  · -- Part 1: ∑_m ‖z_m‖ e_m converges in E = (∑ ℓ₁)_p to a(k, 0) = ‖x_k‖, a(k, j+1) = 0
    have hrow_a : ∀ k, Summable (fun j => Real.abs (if j = 0 then Y.norm (x k) else 0)) := fun k =>
      ⟨Y.norm (x k), by
        have h1 : finSum 1 (fun j => Real.abs (if j = 0 then Y.norm (x k) else 0)) = Y.norm (x k) := by
          change (0 : Real) + Real.abs (if (0 : Nat) = 0 then Y.norm (x k) else 0) = Y.norm (x k)
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Real.abs_of_nonneg (Y.norm_nonneg (x k)), Real.zero_add]
        have hhas := HasSum.of_finite_support 1 (f := fun j => Real.abs (if j = 0 then Y.norm (x k) else 0))
          fun j hj => by
            have hne : j ≠ 0 := by omega
            simp [hne, Real.abs_zero]
        rw [h1] at hhas; exact hhas⟩
    have hrow_a_val : ∀ k, tsum (fun j => Real.abs (if j = 0 then Y.norm (x k) else 0)) = Y.norm (x k) := fun k => by
      have h1 : finSum 1 (fun j => Real.abs (if j = 0 then Y.norm (x k) else 0)) = Y.norm (x k) := by
        change (0 : Real) + Real.abs (if (0 : Nat) = 0 then Y.norm (x k) else 0) = Y.norm (x k)
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Real.abs_of_nonneg (Y.norm_nonneg (x k)), Real.zero_add]
      exact (HasSum.of_finite_support 1 (f := fun j => Real.abs (if j = 0 then Y.norm (x k) else 0))
        (fun j hj => by
          have hne : j ≠ 0 := by omega
          simp [hne, Real.abs_zero])).tsum_eq.trans h1
    have houter_a : Summable (fun k => Real.rpow (tsum (fun j => Real.abs (if j = 0 then Y.norm (x k) else 0))) p) := by
      have heq : (fun k => Real.rpow (tsum (fun j => Real.abs (if j = 0 then Y.norm (x k) else 0))) p) =
                 (fun k => Real.rpow (Y.norm (x k)) p) := by funext k; rw [hrow_a_val k]
      rw [heq]; exact hxLp
    let a : SumL1LpElem p := ⟨fun k j => if j = 0 then Y.norm (x k) else 0, hrow_a, houter_a⟩
    refine ⟨a, ?_⟩
    -- Show HasSumV E (fun k => ‖x k‖ • e (cantorPair k 0)) a, then apply hasSumV_sparse!
    have hsum_k : HasSumV E (fun k => E.vec.smul (Y.norm (x k)) (e (cantorPair k 0))) a := by
      intro ε hε
      let ⟨N, hN⟩ := hxLp.hasSum (Real.rpow ε p) (Real.rpow_pos hε p)
      refine ⟨N, fun n hn => ?_⟩
      -- Compute coordinates of finSumV E n (...) - a
      have hcoord : ∀ k j, (finSumV E n (fun r => E.vec.smul (Y.norm (x r)) (e (cantorPair r 0)))).val k j =
          if k < n ∧ j = 0 then Y.norm (x k) else 0 := by
        intro k j
        clear hn
        induction n with
        | zero => rfl
        | succ m ihm =>
          change (finSumV E m (fun r => E.vec.smul (Y.norm (x r)) (e (cantorPair r 0)))).val k j +
                 Y.norm (x m) * (e (cantorPair m 0)).val k j = _
          rw [ihm]
          have heval : (e (cantorPair m 0)).val k j = if k = m ∧ j = 0 then 1 else 0 := by
            show (if k = (cantorUnpair (cantorPair m 0)).1 ∧ j = (cantorUnpair (cantorPair m 0)).2 then 1 else 0) = _
            rw [cantorUnpair_pair]
          rw [heval]
          by_cases hj : j = 0
          · subst hj
            by_cases hkm : k < m
            · have hne : k ≠ m := by omega
              have hlt : k < m + 1 := by omega
              simp [hkm, hne, hlt, Real.mul_zero, Real.add_zero]
            · by_cases hkeq : k = m
              · subst hkeq; simp [Real.mul_one, Real.zero_add]
              · have hnot : ¬(k < m + 1) := by omega
                simp [hkm, hkeq, hnot, Real.mul_zero, Real.add_zero]
          · simp [hj, Real.mul_zero, Real.add_zero]
      have hdiff_coord : ∀ k j, (E.sub (finSumV E n (fun r => E.vec.smul (Y.norm (x r)) (e (cantorPair r 0)))) a).val k j =
          if n ≤ k ∧ j = 0 then -(Y.norm (x k)) else 0 := fun k j => by
        change (finSumV E n (fun r => E.vec.smul (Y.norm (x r)) (e (cantorPair r 0)))).val k j + -(a.val k j) = _
        rw [hcoord k j]
        change (if k < n ∧ j = 0 then Y.norm (x k) else 0) + -(if j = 0 then Y.norm (x k) else 0) = _
        by_cases hj : j = 0
        · subst hj
          by_cases hk : k < n
          · have hnot : ¬(n ≤ k) := by omega
            simp [hk, hnot]; grind
          · have hge : n ≤ k := by omega
            simp [hk, hge]; grind
        · simp [hj]; grind
      have hrow_diff : ∀ k, tsum (fun j => Real.abs ((E.sub (finSumV E n (fun r => E.vec.smul (Y.norm (x r)) (e (cantorPair r 0)))) a).val k j)) =
          if n ≤ k then Y.norm (x k) else 0 := fun k => by
        have h1 : ∀ j, Real.abs ((E.sub (finSumV E n (fun r => E.vec.smul (Y.norm (x r)) (e (cantorPair r 0)))) a).val k j) =
            if j = 0 then (if n ≤ k then Y.norm (x k) else 0) else 0 := fun j => by
          rw [hdiff_coord k j]
          by_cases hj : j = 0
          · subst hj; by_cases hk : n ≤ k
            · simp [hk, Real.abs_neg, Real.abs_of_nonneg (Y.norm_nonneg (x k))]
            · simp [hk, Real.abs_zero]
          · simp [hj, Real.abs_zero]
        have heq : (fun j => Real.abs ((E.sub (finSumV E n (fun r => E.vec.smul (Y.norm (x r)) (e (cantorPair r 0)))) a).val k j)) =
                   (fun j => if j = 0 then (if n ≤ k then Y.norm (x k) else 0) else 0) := funext h1
        rw [heq]
        have hfs : finSum 1 (fun j => if j = 0 then (if n ≤ k then Y.norm (x k) else 0) else 0) =
                   if n ≤ k then Y.norm (x k) else 0 := by simp [finSum, Real.zero_add]
        exact (HasSum.of_finite_support 1 (fun j hj => by
          have hne : j ≠ 0 := by omega
          simp [hne])).tsum_eq.trans hfs
      -- Outer sum is tail of ∑ ‖x_k‖^p from n onward = tsum - finSum n ≤ ε^p!
      have houter_eq : tsum (fun k => Real.rpow (tsum (fun j => Real.abs ((E.sub (finSumV E n (fun r => E.vec.smul (Y.norm (x r)) (e (cantorPair r 0)))) a).val k j))) p) =
          tsum (fun k => Real.rpow (Y.norm (x k)) p) - finSum n (fun k => Real.rpow (Y.norm (x k)) p) := by
        have heq : (fun k => Real.rpow (tsum (fun j => Real.abs ((E.sub (finSumV E n (fun r => E.vec.smul (Y.norm (x r)) (e (cantorPair r 0)))) a).val k j))) p) =
                   (fun k => if n ≤ k then Real.rpow (Y.norm (x k)) p else 0) := by
          funext k; rw [hrow_diff k]
          by_cases hk : n ≤ k
          · simp [hk]
          · simp [hk, Real.rpow_zero_left]
        rw [heq]
        refine HasSum.tsum_eq fun δ hδ => ?_
        let ⟨M, hM⟩ := hxLp.hasSum δ hδ
        refine ⟨Nat.max M n, fun m hm => ?_⟩
        dsimp only
        have htail : finSum m (fun k => if n ≤ k then Real.rpow (Y.norm (x k)) p else 0) =
                     finSum m (fun k => Real.rpow (Y.norm (x k)) p) - finSum n (fun k => Real.rpow (Y.norm (x k)) p) := by
          have hnm : n ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
          clear hm
          induction hnm with
          | refl =>
            have h0 := Eq.trans (finSum_congr (f := fun k => if n ≤ k then Real.rpow (Y.norm (x k)) p else 0)
              (g := fun _ => 0) (fun k hk => by
                have hnot : ¬(n ≤ k) := by omega
                rw [ite_eq_right_iff]; exact fun h => absurd h hnot)) (finSum_zero n)
            rw [h0]; grind
          | @step r hnr ihr =>
            change finSum r (fun k => if n ≤ k then Real.rpow (Y.norm (x k)) p else 0) +
                   (if n ≤ r then Real.rpow (Y.norm (x r)) p else 0) =
                   finSum r (fun k => Real.rpow (Y.norm (x k)) p) + Real.rpow (Y.norm (x r)) p -
                   finSum n (fun k => Real.rpow (Y.norm (x k)) p)
            have hnr' : n ≤ r := hnr
            rw [ite_eq_left_iff.mpr (fun h => absurd hnr' h), ihr]; grind
        rw [htail]
        have hsp : finSum m (fun k => Real.rpow (Y.norm (x k)) p) - finSum n (fun k => Real.rpow (Y.norm (x k)) p) -
                   (tsum (fun k => Real.rpow (Y.norm (x k)) p) - finSum n (fun k => Real.rpow (Y.norm (x k)) p)) =
                   finSum m (fun k => Real.rpow (Y.norm (x k)) p) - tsum (fun k => Real.rpow (Y.norm (x k)) p) := by grind
        rw [hsp]; exact hM m (Nat.le_trans (Nat.le_max_left _ _) hm)
      change Real.rpow (tsum (fun k => Real.rpow (tsum (fun j => Real.abs ((E.sub (finSumV E n (fun r => E.vec.smul (Y.norm (x r)) (e (cantorPair r 0)))) a).val k j))) p)) (1 / p) ≤ ε
      rw [houter_eq]
      have hdiff_le : tsum (fun k => Real.rpow (Y.norm (x k)) p) - finSum n (fun k => Real.rpow (Y.norm (x k)) p) ≤ Real.rpow ε p := by
        have h1 := (Real.abs_le.mp (hN n hn)).1; grind
      have hnn : 0 ≤ tsum (fun k => Real.rpow (Y.norm (x k)) p) - finSum n (fun k => Real.rpow (Y.norm (x k)) p) := by
        have := finSum_le_tsum (fun k => Real.rpow_nonneg _ _) hxLp n; grind
      have hfin := Real.rpow_mono hnn hdiff_le h1p_nn
      rw [Real.rpow_rpow hε.1, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hε.1] at hfin
      exact hfin
    have hsp := hasSumV_sparse cantorPair_zero_strictMono hsum_k
    have hfun_eq : (fun m => E.vec.smul (Y.norm (z m)) (e m)) =
        (fun m => @dite _ (∃ k, cantorPair k 0 = m) (Classical.propDecidable _)
          (fun h => E.vec.smul (Y.norm (x (Classical.choose h))) (e (cantorPair (Classical.choose h) 0)))
          (fun _ => E.vec.zero)) := by
      funext m
      by_cases hex : ∃ k, cantorPair k 0 = m
      · let ⟨k, hk⟩ := hex
        have hmem : ∃ r, cantorPair r 0 = m := ⟨k, hk⟩
        split
        · rename_i hm
          have hck : Classical.choose hm = k := (cantorPair_inj ((Classical.choose_spec hm).trans hk.symm)).1
          rw [hck, hk]
          exact congrArg (fun v => E.vec.smul (Y.norm v) (e m)) (hk ▸ hz_at k)
        · exact absurd hmem ‹_›
      · split
        · exact absurd ‹_› hex
        · rw [hz_zero m (fun k hkm => hex ⟨k, hkm⟩), Y.norm_zero]
          exact RealVecSpace.zero_smul (V := E.carrier) (e m)
    rw [hfun_eq]; exact hsp
  · -- Part 2: Every y ∈ K lies in E-co(z_m)!
    intro y hy
    let ⟨α, hαSum, hαNorm, hαHasSum⟩ := hxK y hy
    -- Define φ ∈ E* by φ(u) = ∑_k α_k * u(k, 0)
    have hφ_summable : ∀ u : SumL1LpElem p, Summable (fun k => Real.abs (u.val k 0 * α k)) := fun u => by
      have hu_lp : Summable (fun k => Real.rpow (Real.abs (u.val k 0)) p) := by
        refine Summable.of_nonneg_le (fun k => Real.rpow_nonneg _ _) (fun k => ?_) u.outer_summable
        have h1 : Real.abs (u.val k 0) ≤ tsum (fun j => Real.abs (u.val k j)) := by
          have hle := finSum_le_tsum (fun j => Real.abs_nonneg (u.val k j)) (u.row_summable k) 1
          simp only [finSum, Real.zero_add] at hle; exact hle
        exact Real.rpow_mono (Real.abs_nonneg _) h1 hp0.1
      exact (holder_tsum hp hu_lp hαSum).1
    have hφ_bound : ∀ u : SumL1LpElem p, Real.abs (tsum (fun k => α k * u.val k 0)) ≤ u.norm := fun u => by
      have hcomm : (fun k => α k * u.val k 0) = (fun k => u.val k 0 * α k) := by funext k; exact Real.mul_comm _ _
      rw [hcomm]
      have hu_lp : Summable (fun k => Real.rpow (Real.abs (u.val k 0)) p) := by
        refine Summable.of_nonneg_le (fun k => Real.rpow_nonneg _ _) (fun k => ?_) u.outer_summable
        have h1 : Real.abs (u.val k 0) ≤ tsum (fun j => Real.abs (u.val k j)) := by
          have hle := finSum_le_tsum (fun j => Real.abs_nonneg (u.val k j)) (u.row_summable k) 1
          simp only [finSum, Real.zero_add] at hle; exact hle
        exact Real.rpow_mono (Real.abs_nonneg _) h1 hp0.1
      have hhold := holder_tsum hp hu_lp hαSum
      have h1 := Real.le_trans (abs_tsum_le hhold.1) hhold.2
      have hα1 : Real.rpow (tsum (fun k => Real.rpow (Real.abs (α k)) (conjExp p))) (1 / conjExp p) ≤ 1 := by
        have hq0 : 0 < conjExp p := by have := conjExp_gt_one hp; grind
        have h2 := Real.rpow_mono (tsum_nonneg (fun k => Real.rpow_nonneg _ _) hαSum) hαNorm (Real.div_pos Real.zero_lt_one hq0).1
        rw [Real.rpow_one_left] at h2; exact h2
      have hu1 : Real.rpow (tsum (fun k => Real.rpow (Real.abs (u.val k 0)) p)) (1 / p) ≤ u.norm := by
        refine Real.rpow_mono (tsum_nonneg (fun k => Real.rpow_nonneg _ _) hu_lp)
          (tsum_le_tsum (fun k => ?_) hu_lp u.outer_summable) h1p_nn
        have hle := finSum_le_tsum (fun j => Real.abs_nonneg (u.val k j)) (u.row_summable k) 1
        simp only [finSum, Real.zero_add] at hle
        exact Real.rpow_mono (Real.abs_nonneg _) hle hp0.1
      have h2 := Real.mul_le_mul_of_nonneg_right hu1 (Real.rpow_nonneg (tsum (fun k => Real.rpow (Real.abs (α k)) (conjExp p))) (1 / conjExp p))
      have h3 := Real.mul_le_mul_of_nonneg_left hα1 (Real.rpow_nonneg (tsum (fun k => Real.rpow (tsum (fun j => Real.abs (u.val k j))) p)) (1 / p))
      rw [Real.mul_one] at h3
      exact Real.le_trans h1 (Real.le_trans h2 h3)
    let φ : BoundedLinearMap E RealBanach := {
      toFun := fun u => tsum (fun k => α k * u.val k 0)
      map_add := fun u v => by
        change tsum (fun k => α k * (u.val k 0 + v.val k 0)) =
               tsum (fun k => α k * u.val k 0) + tsum (fun k => α k * v.val k 0)
        have hsu : Summable (fun k => α k * u.val k 0) :=
          Summable.of_abs_le (fun k => by rw [Real.mul_comm]; exact Real.le_refl _) (hφ_summable u)
        have hsv : Summable (fun k => α k * v.val k 0) :=
          Summable.of_abs_le (fun k => by rw [Real.mul_comm]; exact Real.le_refl _) (hφ_summable v)
        have heq : (fun k => α k * (u.val k 0 + v.val k 0)) = (fun k => α k * u.val k 0 + α k * v.val k 0) := by
          funext k; exact Real.left_distrib _ _ _
        rw [heq, tsum_add hsu hsv]
      map_smul := fun c u => by
        change tsum (fun k => α k * (c * u.val k 0)) = c * tsum (fun k => α k * u.val k 0)
        have hsu : Summable (fun k => α k * u.val k 0) :=
          Summable.of_abs_le (fun k => by rw [Real.mul_comm]; exact Real.le_refl _) (hφ_summable u)
        have heq : (fun k => α k * (c * u.val k 0)) = (fun k => c * (α k * u.val k 0)) := by
          funext k; grind
        rw [heq, tsum_smul c hsu]
      bdd := ⟨1, Real.zero_lt_one.1, fun u => by
        change Real.abs (tsum (fun k => α k * u.val k 0)) ≤ 1 * u.norm
        rw [Real.one_mul]; exact hφ_bound u⟩
    }
    refine ⟨φ, BoundedLinearMap.opNorm_le φ Real.zero_lt_one.1 (fun u => by
      change Real.abs (tsum (fun k => α k * u.val k 0)) ≤ 1 * u.norm
      rw [Real.one_mul]; exact hφ_bound u), ?_⟩
    -- Check φ(e (cantorPair k 0)) = α k, and apply hasSumV_sparse!
    have hφ_e : ∀ k, evalF φ (e (cantorPair k 0)) = α k := fun k => by
      change tsum (fun r => α r * (e (cantorPair k 0)).val r 0) = α k
      have hterm : ∀ r, α r * (e (cantorPair k 0)).val r 0 = if r = k then α k else 0 := fun r => by
        have hev : (e (cantorPair k 0)).val r 0 = if r = k then 1 else 0 := by
          show (if r = (cantorUnpair (cantorPair k 0)).1 ∧ (0 : Nat) = (cantorUnpair (cantorPair k 0)).2 then 1 else 0) = _
          rw [cantorUnpair_pair]; simp
        rw [hev]
        by_cases hrk : r = k
        · subst hrk; simp [Real.mul_one]
        · simp [hrk, Real.mul_zero]
      rw [show (fun r => α r * (e (cantorPair k 0)).val r 0) = (fun r => if r = k then α k else 0) from funext hterm]
      have hfs : finSum (k + 1) (fun r => if r = k then α k else 0) = α k := finSum_single (Nat.lt_succ_self k) (α k)
      exact (HasSum.of_finite_support (k + 1) (fun r hr => by
        have hne : r ≠ k := by omega
        simp [hne])).tsum_eq.trans hfs
    have hsp := hasSumV_sparse cantorPair_zero_strictMono hαHasSum
    have hfun_eq : (fun m => Y.vec.smul (evalF φ (e m)) (z m)) =
        (fun m => @dite _ (∃ k, cantorPair k 0 = m) (Classical.propDecidable _)
          (fun h => Y.vec.smul (α (Classical.choose h)) (x (Classical.choose h)))
          (fun _ => Y.vec.zero)) := by
      funext m
      by_cases hex : ∃ k, cantorPair k 0 = m
      · let ⟨k, hk⟩ := hex
        have hmem : ∃ r, cantorPair r 0 = m := ⟨k, hk⟩
        split
        · rename_i hm
          have hck : Classical.choose hm = k := (cantorPair_inj ((Classical.choose_spec hm).trans hk.symm)).1
          rw [hck, ← hk, hφ_e k, hz_at k]
        · exact absurd hmem ‹_›
      · split
        · exact absurd ‹_› hex
        · rw [hz_zero m (fun k hkm => hex ⟨k, hkm⟩), RealVecSpace.smul_zero]
    rw [hfun_eq]; exact hsp

theorem sumL1LpAP_implies_pAP (p : Real) (hp : 1 < p) (Y : BanachSpace)
    (hY : HasSumL1LpAP p hp Y) : HasPAP p Y :=
  fun K hK ε hε => hY K (pCompact_is_sumL1LpCompact p hp Y K hK) ε hε

/-! ============================================================================
    SECTION 6: CHOI-KIM DUALITY THEOREM (X* HAS p-AP => X HAS p-AP)
    VIA ELEMENTARY DISJOINT-BLOCK + FINITE (1/2)-NET REPRESENTATION
    ============================================================================ -/

/-- Element of ℓ_p^u(X): sequences in X whose weak ℓ_p tails vanish uniformly on B_{X*}. -/
structure LpWeakNull (X : BanachSpace) (p : Real) where
  seq : Nat → X.carrier
  bdd : ∃ C : Real, 0 ≤ C ∧ ∀ φ : BoundedLinearMap X RealBanach, φ.opNorm ≤ 1 →
    Summable (fun n => Real.rpow (Real.abs (evalF φ (seq n))) p) ∧
    tsum (fun n => Real.rpow (Real.abs (evalF φ (seq n))) p) ≤ Real.rpow C p
  tail_zero : ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ φ : BoundedLinearMap X RealBanach, φ.opNorm ≤ 1 →
    tsum (fun n => if N ≤ n then Real.rpow (Real.abs (evalF φ (seq n))) p else 0) ≤ Real.rpow ε p

theorem LpWeakNull.ext {X : BanachSpace} {p : Real} {y1 y2 : LpWeakNull X p}
    (h : ∀ n, y1.seq n = y2.seq n) : y1 = y2 := by
  cases y1; cases y2; simp only at h; congr; funext n; exact h n

noncomputable def weakLpNorm {X : BanachSpace} {p : Real} (y : LpWeakNull X p) : Real :=
  Real.sSup (fun r => ∃ φ : BoundedLinearMap X RealBanach, φ.opNorm ≤ 1 ∧
    r = Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (y.seq n))) p)) (1 / p))

theorem weakLpNorm_nonneg {X : BanachSpace} {p : Real} (hp : 1 < p) (y : LpWeakNull X p) : 0 ≤ weakLpNorm y := by
  have hp0 : 0 < p := by grind
  let ⟨C, hCnn, hC⟩ := y.bdd
  have hbdd : ∃ M, IsUpperBound (fun r => ∃ φ : BoundedLinearMap X RealBanach, φ.opNorm ≤ 1 ∧
      r = Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (y.seq n))) p)) (1 / p)) M :=
    ⟨C, fun r ⟨φ, hφ, hr⟩ => by
      rw [hr]
      have h1 := Real.rpow_mono (tsum_nonneg (fun n => Real.rpow_nonneg _ _) (hC φ hφ).1)
        (hC φ hφ).2 (Real.div_pos Real.zero_lt_one hp0).1
      rw [Real.rpow_rpow hCnn, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hCnn] at h1
      exact h1⟩
  have h0norm : (BoundedLinearMap.zero X RealBanach).opNorm ≤ 1 :=
    BoundedLinearMap.opNorm_le _ Real.zero_lt_one.1 fun x => by
      change Real.abs 0 ≤ 1 * X.norm x; rw [Real.abs_zero, Real.one_mul]; exact X.norm_nonneg x
  exact Real.le_trans (Real.rpow_nonneg _ _)
    (Real.le_sSup hbdd ⟨BoundedLinearMap.zero X RealBanach, h0norm, rfl⟩)

theorem weakLpNorm_le {X : BanachSpace} {p : Real} (hp : 1 < p) (y : LpWeakNull X p) {M : Real}
    (hM : ∀ φ : BoundedLinearMap X RealBanach, φ.opNorm ≤ 1 →
      Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (y.seq n))) p)) (1 / p) ≤ M) :
    weakLpNorm y ≤ M := by
  have h0norm : (BoundedLinearMap.zero X RealBanach).opNorm ≤ 1 :=
    BoundedLinearMap.opNorm_le _ Real.zero_lt_one.1 fun x => by
      change Real.abs 0 ≤ 1 * X.norm x; rw [Real.abs_zero, Real.one_mul]; exact X.norm_nonneg x
  exact Real.sSup_le ⟨_, BoundedLinearMap.zero X RealBanach, h0norm, rfl⟩ fun r ⟨φ, hφ, hr⟩ => hr ▸ hM φ hφ

theorem le_weakLpNorm {X : BanachSpace} {p : Real} (hp : 1 < p) (y : LpWeakNull X p)
    (φ : BoundedLinearMap X RealBanach) (hφ : φ.opNorm ≤ 1) :
    Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (y.seq n))) p)) (1 / p) ≤ weakLpNorm y := by
  have hp0 : 0 < p := by grind
  let ⟨C, hCnn, hC⟩ := y.bdd
  have hbdd : ∃ M, IsUpperBound (fun r => ∃ ψ : BoundedLinearMap X RealBanach, ψ.opNorm ≤ 1 ∧
      r = Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF ψ (y.seq n))) p)) (1 / p)) M :=
    ⟨C, fun r ⟨ψ, hψ, hr⟩ => by
      rw [hr]
      have h1 := Real.rpow_mono (tsum_nonneg (fun n => Real.rpow_nonneg _ _) (hC ψ hψ).1)
        (hC ψ hψ).2 (Real.div_pos Real.zero_lt_one hp0).1
      rw [Real.rpow_rpow hCnn, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hCnn] at h1
      exact h1⟩
  exact Real.le_sSup hbdd ⟨φ, hφ, rfl⟩

-- Helper: tail summability
theorem summable_tail {f : Nat → Real} (hf : ∀ n, 0 ≤ f n) (hs : Summable f) (N : Nat) :
    Summable (fun n => if N ≤ n then f n else 0) :=
  Summable.of_nonneg_le (fun n => by by_cases h : N ≤ n <;> simp [h, hf n])
    (fun n => by by_cases h : N ≤ n <;> simp [h, hf n]) hs

noncomputable def LpWeakNull.zero (X : BanachSpace) (p : Real) : LpWeakNull X p where
  seq := fun _ => X.vec.zero
  bdd := ⟨0, Real.le_refl 0, fun φ _ => by
    have h0 : Real.rpow (Real.abs (evalF φ X.vec.zero)) p = 0 := by
      change Real.rpow (Real.abs (φ.toFun X.vec.zero)) p = 0
      rw [φ.map_zero]; change Real.rpow (Real.abs 0) p = 0
      rw [Real.abs_zero, Real.rpow_zero_left]
    have hhas : HasSum (fun _ => Real.rpow (Real.abs (evalF φ X.vec.zero)) p) 0 := fun ε hε =>
      ⟨0, fun n _ => by
        dsimp only; rw [finSum_congr (g := fun _ => 0) (fun _ _ => h0), finSum_zero]
        have hz : (0 : Real) - 0 = 0 := by grind
        rw [hz, Real.abs_zero]; exact hε.1⟩
    exact ⟨⟨0, hhas⟩, by rw [hhas.tsum_eq, Real.rpow_zero_left]; exact Real.le_refl 0⟩⟩
  tail_zero := fun ε hε => ⟨0, fun φ _ => by
    have h0 : ∀ n, (if 0 ≤ n then Real.rpow (Real.abs (evalF φ X.vec.zero)) p else 0) = 0 := fun n => by
      change (if 0 ≤ n then Real.rpow (Real.abs (φ.toFun X.vec.zero)) p else 0) = 0
      rw [φ.map_zero]; change (if 0 ≤ n then Real.rpow (Real.abs 0) p else 0) = 0
      rw [Real.abs_zero, Real.rpow_zero_left]; simp
    have hhas : HasSum (fun n => if 0 ≤ n then Real.rpow (Real.abs (evalF φ X.vec.zero)) p else 0) 0 := fun δ hδ =>
      ⟨0, fun n _ => by
        dsimp only; rw [finSum_congr (g := fun _ => 0) (fun k _ => h0 k), finSum_zero]
        have hz : (0 : Real) - 0 = 0 := by grind
        rw [hz, Real.abs_zero]; exact hδ.1⟩
    rw [hhas.tsum_eq]; exact Real.rpow_nonneg _ _⟩

noncomputable def LpWeakNull.add {X : BanachSpace} {p : Real} (hp : 1 < p)
    (y1 y2 : LpWeakNull X p) : LpWeakNull X p where
  seq := fun n => X.vec.add (y1.seq n) (y2.seq n)
  bdd := by
    have hp0 : 0 < p := by grind
    let ⟨C1, hC1nn, hC1⟩ := y1.bdd
    let ⟨C2, hC2nn, hC2⟩ := y2.bdd
    refine ⟨C1 + C2, by grind, fun φ hφ => ?_⟩
    have h1 := hC1 φ hφ
    have h2 := hC2 φ hφ
    have hmink := minkowski_tsum hp h1.1 h2.1
    have heq : (fun n => Real.rpow (Real.abs (evalF φ (X.vec.add (y1.seq n) (y2.seq n)))) p) =
               (fun n => Real.rpow (Real.abs (evalF φ (y1.seq n) + evalF φ (y2.seq n))) p) := by
      funext n; unfold evalF; rw [φ.map_add]; rfl
    rw [heq]
    refine ⟨hmink.1, ?_⟩
    have hr1 : Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (y1.seq n))) p)) (1 / p) ≤ C1 := by
      have ha := Real.rpow_mono (tsum_nonneg (fun n => Real.rpow_nonneg _ _) h1.1) h1.2 (Real.div_pos Real.zero_lt_one hp0).1
      rw [Real.rpow_rpow hC1nn, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hC1nn] at ha; exact ha
    have hr2 : Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (y2.seq n))) p)) (1 / p) ≤ C2 := by
      have ha := Real.rpow_mono (tsum_nonneg (fun n => Real.rpow_nonneg _ _) h2.1) h2.2 (Real.div_pos Real.zero_lt_one hp0).1
      rw [Real.rpow_rpow hC2nn, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hC2nn] at ha; exact ha
    have hle : Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (y1.seq n) + evalF φ (y2.seq n))) p)) (1 / p) ≤ C1 + C2 :=
      Real.le_trans hmink.2 (by grind)
    have hpow := Real.rpow_mono (Real.rpow_nonneg _ _) hle hp0.1
    rw [Real.rpow_rpow (tsum_nonneg (fun n => Real.rpow_nonneg _ _) hmink.1),
        Real.div_mul_cancel (Ne.symm hp0.2),
        Real.rpow_one_right (tsum_nonneg (fun n => Real.rpow_nonneg _ _) hmink.1)] at hpow
    exact hpow
  tail_zero := fun ε hε => by
    have hp0 : 0 < p := by grind
    have hε2 : 0 < ε / 2 := Real.div_pos hε (by grind)
    let ⟨N1, hN1⟩ := y1.tail_zero (ε / 2) hε2
    let ⟨N2, hN2⟩ := y2.tail_zero (ε / 2) hε2
    refine ⟨Nat.max N1 N2, fun φ hφ => ?_⟩
    let N := Nat.max N1 N2
    have ha : Summable (fun n => Real.rpow (Real.abs (if N ≤ n then evalF φ (y1.seq n) else 0)) p) := by
      have h1 := (y1.bdd.choose_spec.2 φ hφ).1
      have heq : (fun n => Real.rpow (Real.abs (if N ≤ n then evalF φ (y1.seq n) else 0)) p) =
                 (fun n => if N ≤ n then Real.rpow (Real.abs (evalF φ (y1.seq n))) p else 0) := by
        funext n; by_cases h : N ≤ n <;> simp [h, Real.abs_zero, Real.rpow_zero_left]
      rw [heq]; exact summable_tail (fun n => Real.rpow_nonneg _ _) h1 N
    have hb : Summable (fun n => Real.rpow (Real.abs (if N ≤ n then evalF φ (y2.seq n) else 0)) p) := by
      have h2 := (y2.bdd.choose_spec.2 φ hφ).1
      have heq : (fun n => Real.rpow (Real.abs (if N ≤ n then evalF φ (y2.seq n) else 0)) p) =
                 (fun n => if N ≤ n then Real.rpow (Real.abs (evalF φ (y2.seq n))) p else 0) := by
        funext n; by_cases h : N ≤ n <;> simp [h, Real.abs_zero, Real.rpow_zero_left]
      rw [heq]; exact summable_tail (fun n => Real.rpow_nonneg _ _) h2 N
    have hmink := minkowski_tsum hp ha hb
    have h1le : tsum (fun n => Real.rpow (Real.abs (if N ≤ n then evalF φ (y1.seq n) else 0)) p) ≤ Real.rpow (ε / 2) p := by
      have heq : (fun n => Real.rpow (Real.abs (if N ≤ n then evalF φ (y1.seq n) else 0)) p) =
                 (fun n => if N ≤ n then Real.rpow (Real.abs (evalF φ (y1.seq n))) p else 0) := by
        funext n; by_cases h : N ≤ n <;> simp [h, Real.abs_zero, Real.rpow_zero_left]
      rw [heq]
      have hleN := tsum_le_tsum (fun n => by
        by_cases h : N ≤ n
        · have h1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) h
          simp [h, h1]
        · by_cases h1 : N1 ≤ n <;> simp [h, h1, Real.rpow_nonneg])
        (summable_tail (fun n => Real.rpow_nonneg _ _) (y1.bdd.choose_spec.2 φ hφ).1 N)
        (summable_tail (fun n => Real.rpow_nonneg _ _) (y1.bdd.choose_spec.2 φ hφ).1 N1)
      exact Real.le_trans hleN (hN1 φ hφ)
    have h2le : tsum (fun n => Real.rpow (Real.abs (if N ≤ n then evalF φ (y2.seq n) else 0)) p) ≤ Real.rpow (ε / 2) p := by
      have heq : (fun n => Real.rpow (Real.abs (if N ≤ n then evalF φ (y2.seq n) else 0)) p) =
                 (fun n => if N ≤ n then Real.rpow (Real.abs (evalF φ (y2.seq n))) p else 0) := by
        funext n; by_cases h : N ≤ n <;> simp [h, Real.abs_zero, Real.rpow_zero_left]
      rw [heq]
      have hleN := tsum_le_tsum (fun n => by
        by_cases h : N ≤ n
        · have h2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) h
          simp [h, h2]
        · by_cases h2 : N2 ≤ n <;> simp [h, h2, Real.rpow_nonneg])
        (summable_tail (fun n => Real.rpow_nonneg _ _) (y2.bdd.choose_spec.2 φ hφ).1 N)
        (summable_tail (fun n => Real.rpow_nonneg _ _) (y2.bdd.choose_spec.2 φ hφ).1 N2)
      exact Real.le_trans hleN (hN2 φ hφ)
    have hr1 := Real.rpow_mono (tsum_nonneg (fun n => Real.rpow_nonneg _ _) ha) h1le (Real.div_pos Real.zero_lt_one hp0).1
    have hr2 := Real.rpow_mono (tsum_nonneg (fun n => Real.rpow_nonneg _ _) hb) h2le (Real.div_pos Real.zero_lt_one hp0).1
    rw [Real.rpow_rpow hε2.1, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hε2.1] at hr1 hr2
    have hhalf : ε / 2 + ε / 2 = ε := by have : (2 : Real) * (ε / 2) = ε := Real.mul_div_cancel (by grind); grind
    have hsum_rpow : Real.rpow (tsum (fun n => Real.rpow (Real.abs ((if N ≤ n then evalF φ (y1.seq n) else 0) +
        (if N ≤ n then evalF φ (y2.seq n) else 0))) p)) (1 / p) ≤ ε :=
      Real.le_trans hmink.2 (by grind)
    have hpow := Real.rpow_mono (Real.rpow_nonneg _ _) hsum_rpow hp0.1
    rw [Real.rpow_rpow (tsum_nonneg (fun n => Real.rpow_nonneg _ _) hmink.1),
        Real.div_mul_cancel (Ne.symm hp0.2),
        Real.rpow_one_right (tsum_nonneg (fun n => Real.rpow_nonneg _ _) hmink.1)] at hpow
    have hcongr : (fun n => if N ≤ n then Real.rpow (Real.abs (evalF φ (X.vec.add (y1.seq n) (y2.seq n)))) p else 0) =
                  (fun n => Real.rpow (Real.abs ((if N ≤ n then evalF φ (y1.seq n) else 0) +
                                                 (if N ≤ n then evalF φ (y2.seq n) else 0))) p) := by
      funext n
      by_cases h : N ≤ n
      · simp only [h, ↓reduceIte]; unfold evalF; rw [φ.map_add]; rfl
      · simp only [h, ↓reduceIte, Real.add_zero, Real.abs_zero, Real.rpow_zero_left]
    rw [hcongr]; exact hpow

noncomputable def LpWeakNull.smul {X : BanachSpace} {p : Real} (hp : 1 < p)
    (c : Real) (y : LpWeakNull X p) : LpWeakNull X p where
  seq := fun n => X.vec.smul c (y.seq n)
  bdd := by
    let ⟨C, hCnn, hC⟩ := y.bdd
    refine ⟨Real.abs c * C, Real.mul_nonneg (Real.abs_nonneg c) hCnn, fun φ hφ => ?_⟩
    have h1 := hC φ hφ
    have heq : (fun n => Real.rpow (Real.abs (evalF φ (X.vec.smul c (y.seq n)))) p) =
               (fun n => Real.rpow (Real.abs c) p * Real.rpow (Real.abs (evalF φ (y.seq n))) p) := by
      funext n; unfold evalF; rw [φ.map_smul]
      change Real.rpow (Real.abs (c * evalF φ (y.seq n))) p = _
      rw [Real.abs_mul, Real.rpow_mul (Real.abs_nonneg c) (Real.abs_nonneg _)]; rfl
    rw [heq]
    refine ⟨h1.1.smul _, ?_⟩
    rw [tsum_smul _ h1.1, Real.rpow_mul (Real.abs_nonneg c) hCnn]
    exact Real.mul_le_mul_of_nonneg_left h1.2 (Real.rpow_nonneg _ _)
  tail_zero := fun ε hε => by
    have hcp : 0 < Real.abs c + 1 := by have := Real.abs_nonneg c; grind
    let ⟨N, hN⟩ := y.tail_zero (ε / (Real.abs c + 1)) (Real.div_pos hε hcp)
    refine ⟨N, fun φ hφ => ?_⟩
    have heq : (fun n => if N ≤ n then Real.rpow (Real.abs (evalF φ (X.vec.smul c (y.seq n)))) p else 0) =
               (fun n => Real.rpow (Real.abs c) p * (if N ≤ n then Real.rpow (Real.abs (evalF φ (y.seq n))) p else 0)) := by
      funext n
      by_cases h : N ≤ n
      · simp only [h, ↓reduceIte]; unfold evalF; rw [φ.map_smul]
        change Real.rpow (Real.abs (c * evalF φ (y.seq n))) p = _
        rw [Real.abs_mul, Real.rpow_mul (Real.abs_nonneg c) (Real.abs_nonneg _)]; rfl
      · simp only [h, ↓reduceIte, Real.mul_zero]
    rw [heq, tsum_smul _ (summable_tail (fun n => Real.rpow_nonneg _ _) (y.bdd.choose_spec.2 φ hφ).1 N)]
    have h1 := Real.mul_le_mul_of_nonneg_left (hN φ hφ) (Real.rpow_nonneg (Real.abs c) p)
    rw [← Real.rpow_mul (Real.abs_nonneg c) (Real.div_pos hε hcp).1] at h1
    have hle : Real.abs c * (ε / (Real.abs c + 1)) ≤ ε := by
      have ha := Real.mul_le_mul_of_nonneg_right (show Real.abs c ≤ Real.abs c + 1 by grind) (Real.div_pos hε hcp).1
      rw [Real.mul_div_cancel (Ne.symm hcp.2)] at ha; exact ha
    exact Real.le_trans h1 (Real.rpow_mono (Real.mul_nonneg (Real.abs_nonneg c) (Real.div_pos hε hcp).1) hle (by grind))

noncomputable def LpWeakNull.vecSpace (X : BanachSpace) (p : Real) (hp : 1 < p) :
    RealVecSpace (LpWeakNull X p) where
  zero := LpWeakNull.zero X p
  add := LpWeakNull.add hp
  neg := LpWeakNull.smul hp (-1)
  smul := LpWeakNull.smul hp
  add_assoc := fun a b c => LpWeakNull.ext fun n => RealVecSpace.add_assoc _ _ _
  add_comm := fun a b => LpWeakNull.ext fun n => RealVecSpace.add_comm _ _
  zero_add := fun a => LpWeakNull.ext fun n => RealVecSpace.zero_add _
  neg_add_cancel := fun a => LpWeakNull.ext fun n => by
    change X.vec.add (X.vec.smul (-1) (a.seq n)) (a.seq n) = X.vec.zero
    rw [RealVecSpace.neg_one_smul, RealVecSpace.neg_add_cancel]
  smul_add := fun c a b => LpWeakNull.ext fun n => RealVecSpace.smul_add _ _ _
  add_smul := fun a b x => LpWeakNull.ext fun n => RealVecSpace.add_smul _ _ _
  mul_smul := fun a b x => LpWeakNull.ext fun n => RealVecSpace.mul_smul _ _ _
  one_smul := fun x => LpWeakNull.ext fun n => RealVecSpace.one_smul _

theorem weakLpNorm_smul {X : BanachSpace} {p : Real} (hp : 1 < p) (c : Real) (y : LpWeakNull X p) :
    weakLpNorm (LpWeakNull.smul hp c y) = Real.abs c * weakLpNorm y := by
  have hp0 : 0 < p := by grind
  have hterm : ∀ φ : BoundedLinearMap X RealBanach, φ.opNorm ≤ 1 →
      Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (X.vec.smul c (y.seq n)))) p)) (1 / p) =
      Real.abs c * Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (y.seq n))) p)) (1 / p) := fun φ hφ => by
    have heq : (fun n => Real.rpow (Real.abs (evalF φ (X.vec.smul c (y.seq n)))) p) =
               (fun n => Real.rpow (Real.abs c) p * Real.rpow (Real.abs (evalF φ (y.seq n))) p) := by
      funext n; unfold evalF; rw [φ.map_smul]
      change Real.rpow (Real.abs (c * evalF φ (y.seq n))) p = _
      rw [Real.abs_mul, Real.rpow_mul (Real.abs_nonneg c) (Real.abs_nonneg _)]; rfl
    rw [heq, tsum_smul _ (y.bdd.choose_spec.2 φ hφ).1,
        Real.rpow_mul (Real.rpow_nonneg _ _) (tsum_nonneg (fun n => Real.rpow_nonneg _ _) (y.bdd.choose_spec.2 φ hφ).1),
        Real.rpow_rpow (Real.abs_nonneg c), Real.mul_div_cancel (Ne.symm hp0.2),
        Real.rpow_one_right (Real.abs_nonneg c)]
  have hle : weakLpNorm (LpWeakNull.smul hp c y) ≤ Real.abs c * weakLpNorm y :=
    weakLpNorm_le hp _ fun φ hφ => by
      change Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (X.vec.smul c (y.seq n)))) p)) (1 / p) ≤ _
      rw [hterm φ hφ]; exact Real.mul_le_mul_of_nonneg_left (le_weakLpNorm hp y φ hφ) (Real.abs_nonneg c)
  have hge : Real.abs c * weakLpNorm y ≤ weakLpNorm (LpWeakNull.smul hp c y) := by
    by_cases hc : c = 0
    · rw [hc, Real.abs_zero, Real.zero_mul]; exact weakLpNorm_nonneg hp _
    · have hcp : 0 < Real.abs c := ⟨Real.abs_nonneg c, fun h => hc (Real.abs_eq_zero.mp h.symm)⟩
      have h1 : weakLpNorm y ≤ Real.inv (Real.abs c) * weakLpNorm (LpWeakNull.smul hp c y) :=
        weakLpNorm_le hp y fun φ hφ => by
          have h2 : Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (X.vec.smul c (y.seq n)))) p)) (1 / p) ≤
                    weakLpNorm (LpWeakNull.smul hp c y) := le_weakLpNorm hp (LpWeakNull.smul hp c y) φ hφ
          rw [hterm φ hφ] at h2
          have h3 := Real.mul_le_mul_of_nonneg_left h2 (Real.inv_pos hcp).1
          rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hcp.2), Real.one_mul] at h3
          exact h3
      have h2 := Real.mul_le_mul_of_nonneg_left h1 hcp.1
      rw [← Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hcp.2), Real.one_mul] at h2
      exact h2
  exact Real.le_antisymm hle hge

noncomputable def weakLpSeminorm (X : BanachSpace) (p : Real) (hp : 1 < p) :
    @Seminorm (LpWeakNull X p) (LpWeakNull.vecSpace X p hp) :=
  letI := LpWeakNull.vecSpace X p hp
  { toFun := weakLpNorm
    nonneg := weakLpNorm_nonneg hp
    add_le := fun y1 y2 => by
      refine weakLpNorm_le hp (LpWeakNull.add hp y1 y2) fun φ hφ => ?_
      have h1 := (y1.bdd.choose_spec.2 φ hφ).1
      have h2 := (y2.bdd.choose_spec.2 φ hφ).1
      have hmink := (minkowski_tsum hp h1 h2).2
      have heq : (fun n => Real.rpow (Real.abs (evalF φ (X.vec.add (y1.seq n) (y2.seq n)))) p) =
                 (fun n => Real.rpow (Real.abs (evalF φ (y1.seq n) + evalF φ (y2.seq n))) p) := by
        funext n; unfold evalF; rw [φ.map_add]; rfl
      change Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ (X.vec.add (y1.seq n) (y2.seq n)))) p)) (1 / p) ≤ _
      rw [heq]
      have ha := le_weakLpNorm hp y1 φ hφ
      have hb := le_weakLpNorm hp y2 φ hφ
      exact Real.le_trans hmink (by grind)
    smul_eq := weakLpNorm_smul hp }

/-- Embed any ℓ_p(X) sequence into LpWeakNull X p. -/
noncomputable def LpWeakNull.ofLpSeq {X : BanachSpace} {p : Real} (hp : 1 < p)
    (x : Nat → X.carrier) (hx : IsLpSeq X p x) : LpWeakNull X p where
  seq := x
  bdd := by
    have hp0 : 0 < p := by grind
    refine ⟨Real.rpow (tsum (fun n => Real.rpow (X.norm (x n)) p)) (1 / p), Real.rpow_nonneg _ _, fun φ hφ => ?_⟩
    have hle : ∀ n, Real.rpow (Real.abs (evalF φ (x n))) p ≤ Real.rpow (X.norm (x n)) p := fun n => by
      have h1 : Real.abs (evalF φ (x n)) ≤ X.norm (x n) := by
        have ha : Real.abs (evalF φ (x n)) ≤ φ.opNorm * X.norm (x n) := φ.norm_apply_le (x n)
        have hb := Real.mul_le_mul_of_nonneg_right hφ (X.norm_nonneg (x n))
        rw [Real.one_mul] at hb; exact Real.le_trans ha hb
      exact Real.rpow_mono (Real.abs_nonneg _) h1 hp0.1
    have hsum := Summable.of_nonneg_le (fun n => Real.rpow_nonneg _ _) hle hx
    refine ⟨hsum, ?_⟩
    rw [Real.rpow_rpow (tsum_nonneg (fun n => Real.rpow_nonneg _ _) hx),
        Real.div_mul_cancel (Ne.symm hp0.2),
        Real.rpow_one_right (tsum_nonneg (fun n => Real.rpow_nonneg _ _) hx)]
    exact tsum_le_tsum hle hsum hx
  tail_zero := fun ε hε => by
    have hp0 : 0 < p := by grind
    let ⟨N, hN⟩ := hx.hasSum (Real.rpow ε p) (Real.rpow_pos hε p)
    refine ⟨N, fun φ hφ => ?_⟩
    have hle : ∀ n, (if N ≤ n then Real.rpow (Real.abs (evalF φ (x n))) p else 0) ≤
                    (if N ≤ n then Real.rpow (X.norm (x n)) p else 0) := fun n => by
      by_cases h : N ≤ n
      · simp only [h, ↓reduceIte]
        have h1 : Real.abs (evalF φ (x n)) ≤ X.norm (x n) := by
          have ha : Real.abs (evalF φ (x n)) ≤ φ.opNorm * X.norm (x n) := φ.norm_apply_le (x n)
          have hb := Real.mul_le_mul_of_nonneg_right hφ (X.norm_nonneg (x n))
          rw [Real.one_mul] at hb; exact Real.le_trans ha hb
        exact Real.rpow_mono (Real.abs_nonneg _) h1 hp0.1
      · simp [h]
    have hsum1 := summable_tail (fun n => Real.rpow_nonneg _ _)
      (Summable.of_nonneg_le (fun n => Real.rpow_nonneg _ _) (fun n => by
        have h1 : Real.abs (evalF φ (x n)) ≤ X.norm (x n) := by
          have ha : Real.abs (evalF φ (x n)) ≤ φ.opNorm * X.norm (x n) := φ.norm_apply_le (x n)
          have hb := Real.mul_le_mul_of_nonneg_right hφ (X.norm_nonneg (x n))
          rw [Real.one_mul] at hb; exact Real.le_trans ha hb
        exact Real.rpow_mono (Real.abs_nonneg _) h1 hp0.1) hx) N
    have hsum2 := summable_tail (fun n => Real.rpow_nonneg _ _) hx N
    have htail_eq : tsum (fun n => if N ≤ n then Real.rpow (X.norm (x n)) p else 0) =
                    tsum (fun n => Real.rpow (X.norm (x n)) p) - finSum N (fun n => Real.rpow (X.norm (x n)) p) := by
      refine HasSum.tsum_eq fun δ hδ => ?_
      let ⟨M, hM⟩ := hx.hasSum δ hδ
      refine ⟨Nat.max M N, fun m hm => ?_⟩
      dsimp only
      have hNm : N ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      have hsub : finSum m (fun n => if N ≤ n then Real.rpow (X.norm (x n)) p else 0) =
                  finSum m (fun n => Real.rpow (X.norm (x n)) p) - finSum N (fun n => Real.rpow (X.norm (x n)) p) := by
        clear hm
        induction hNm with
        | refl =>
          have h0 := Eq.trans (finSum_congr (f := fun n => if N ≤ n then Real.rpow (X.norm (x n)) p else 0)
            (g := fun _ => 0) (fun k hk => by
              have hnot : ¬(N ≤ k) := by omega
              rw [ite_eq_right_iff]; exact fun h => absurd h hnot)) (finSum_zero N)
          rw [h0]; grind
        | @step r hNr ihr =>
          change finSum r (fun n => if N ≤ n then Real.rpow (X.norm (x n)) p else 0) +
                 (if N ≤ r then Real.rpow (X.norm (x r)) p else 0) = _
          have hNr' : N ≤ r := hNr
          rw [ite_eq_left_iff.mpr (fun h => absurd hNr' h), ihr]; simp only [finSum]; grind
      rw [hsub]
      have hsp : finSum m (fun n => Real.rpow (X.norm (x n)) p) - finSum N (fun n => Real.rpow (X.norm (x n)) p) -
                 (tsum (fun n => Real.rpow (X.norm (x n)) p) - finSum N (fun n => Real.rpow (X.norm (x n)) p)) =
                 finSum m (fun n => Real.rpow (X.norm (x n)) p) - tsum (fun n => Real.rpow (X.norm (x n)) p) := by grind
      rw [hsp]; exact hM m (Nat.le_trans (Nat.le_max_left _ _) hm)
    have hdiff : tsum (fun n => Real.rpow (X.norm (x n)) p) - finSum N (fun n => Real.rpow (X.norm (x n)) p) ≤ Real.rpow ε p := by
      have := (Real.abs_le.mp (hN N (Nat.le_refl N))).1; grind
    exact Real.le_trans (tsum_le_tsum hle hsum1 hsum2) (htail_eq ▸ hdiff)

/-- Block restriction of a sequence to [a, b). -/
noncomputable def LpWeakNull.block {X : BanachSpace} {p : Real} (hp : 1 < p)
    (a b : Nat) (y : LpWeakNull X p) : LpWeakNull X p where
  seq := fun n => if a ≤ n ∧ n < b then y.seq n else X.vec.zero
  bdd := by
    let ⟨C, hCnn, hC⟩ := y.bdd
    refine ⟨C, hCnn, fun φ hφ => ?_⟩
    have h1 := hC φ hφ
    have hle : ∀ n, Real.rpow (Real.abs (evalF φ (if a ≤ n ∧ n < b then y.seq n else X.vec.zero))) p ≤
                    Real.rpow (Real.abs (evalF φ (y.seq n))) p := fun n => by
      by_cases h : a ≤ n ∧ n < b
      · simp [h]
      · simp only [h, ↓reduceIte]; unfold evalF; rw [φ.map_zero]
        change Real.rpow (Real.abs 0) p ≤ _; rw [Real.abs_zero, Real.rpow_zero_left]; exact Real.rpow_nonneg _ _
    have hsum := Summable.of_nonneg_le (fun n => Real.rpow_nonneg _ _) hle h1.1
    exact ⟨hsum, Real.le_trans (tsum_le_tsum hle hsum h1.1) h1.2⟩
  tail_zero := fun ε hε => ⟨b, fun φ _ => by
    have h0 : ∀ n, (if b ≤ n then Real.rpow (Real.abs (evalF φ (if a ≤ n ∧ n < b then y.seq n else X.vec.zero))) p else 0) = 0 := fun n => by
      by_cases h : b ≤ n
      · have hnot : ¬(a ≤ n ∧ n < b) := by omega
        simp only [h, hnot, ↓reduceIte]; unfold evalF; rw [φ.map_zero]
        change Real.rpow (Real.abs 0) p = 0; rw [Real.abs_zero, Real.rpow_zero_left]
      · simp [h]
    have hhas : HasSum (fun n => if b ≤ n then Real.rpow (Real.abs (evalF φ (if a ≤ n ∧ n < b then y.seq n else X.vec.zero))) p else 0) 0 :=
      fun δ hδ => ⟨0, fun n _ => by
        dsimp only; rw [finSum_congr (g := fun _ => 0) (fun k _ => h0 k), finSum_zero]
        have hz : (0 : Real) - 0 = 0 := by grind
        rw [hz, Real.abs_zero]; exact hδ.1⟩
    rw [hhas.tsum_eq]; exact Real.rpow_nonneg _ _⟩

/-- Key inequality: for y ∈ ℓ_p^u(X) and z = ∑ α_n y_n with ‖α‖_{p*} ≤ 1, ‖z‖ ≤ weakLpNorm y! -/
theorem norm_le_weakLpNorm_of_inPCo {X : BanachSpace} {p : Real} (hp : 1 < p)
    (y : LpWeakNull X p) (α : Nat → Real)
    (hαSum : Summable (fun n => Real.rpow (Real.abs (α n)) (conjExp p)))
    (hαNorm : tsum (fun n => Real.rpow (Real.abs (α n)) (conjExp p)) ≤ 1)
    {z : X.carrier} (hz : HasSumV X (fun n => X.vec.smul (α n) (y.seq n)) z) :
    X.norm z ≤ weakLpNorm y := by
  let ⟨φ, hφNorm, hφz⟩ := exists_norming_functional X z
  have hφSum : HasSum (fun n => α n * evalF φ (y.seq n)) (X.norm z) := by
    have hmap := hz.map_blm φ
    have hφz' : φ.toFun z = X.norm z := hφz
    rw [hφz'] at hmap
    intro ε hε
    let ⟨N, hN⟩ := hmap ε hε
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    have h1 : Real.abs (finSum n (fun k => evalF φ (X.vec.smul (α k) (y.seq k))) - X.norm z) ≤ ε := by
      have h2 : RealBanach.norm (RealBanach.sub (finSumV RealBanach n (fun k => evalF φ (X.vec.smul (α k) (y.seq k)))) (X.norm z)) ≤ ε := hN n hn
      rw [finSumV_real_eq (f := fun k => evalF φ (X.vec.smul (α k) (y.seq k)))] at h2
      exact h2
    have hfeq : finSum n (fun k => evalF φ (X.vec.smul (α k) (y.seq k))) =
                finSum n (fun k => α k * evalF φ (y.seq k)) :=
      finSum_congr fun k _ => by
        unfold evalF; rw [φ.map_smul]; rfl
    rw [hfeq] at h1; exact h1
  have hyφ := (y.bdd.choose_spec.2 φ hφNorm).1
  have hhold := holder_tsum hp hyφ hαSum
  have hcomm : (fun n => α n * evalF φ (y.seq n)) = (fun n => evalF φ (y.seq n) * α n) := by
    funext n; exact Real.mul_comm _ _
  have htsum : X.norm z = tsum (fun n => evalF φ (y.seq n) * α n) := by
    rw [← hcomm]; exact hφSum.tsum_eq.symm
  have habs : X.norm z ≤ tsum (fun n => Real.abs (evalF φ (y.seq n) * α n)) := by
    have h1 := abs_tsum_le hhold.1
    rw [← htsum, Real.abs_of_nonneg (X.norm_nonneg z)] at h1; exact h1
  have h1 := Real.le_trans habs hhold.2
  have hq0 : 0 < conjExp p := by have := conjExp_gt_one hp; grind
  have hα1 : Real.rpow (tsum (fun n => Real.rpow (Real.abs (α n)) (conjExp p))) (1 / conjExp p) ≤ 1 := by
    have h := Real.rpow_mono (tsum_nonneg (fun n => Real.rpow_nonneg _ _) hαSum) hαNorm
      (Real.div_pos Real.zero_lt_one hq0).1
    rw [Real.rpow_one_left] at h; exact h
  have hy1 := le_weakLpNorm hp y φ hφNorm
  have h2 := Real.mul_le_mul_of_nonneg_right hy1
    (Real.rpow_nonneg (tsum (fun k => Real.rpow (Real.abs (α k)) (conjExp p))) (1 / conjExp p))
  have h3 := Real.mul_le_mul_of_nonneg_left hα1 (weakLpNorm_nonneg hp y)
  rw [Real.mul_one] at h3
  exact Real.le_trans h1 (Real.le_trans h2 h3)

/-- Applying a bounded linear operator T to an ℓ_p(X) sequence stays in ℓ_p(X). -/
theorem IsLpSeq.map_blm {X Y : BanachSpace} {p : Real} (hp : 1 < p) (T : BoundedLinearMap X Y)
    {x : Nat → X.carrier} (hx : IsLpSeq X p x) : IsLpSeq Y p (fun n => T.toFun (x n)) := by
  have hp0 : 0 < p := by grind
  refine Summable.of_nonneg_le (fun n => Real.rpow_nonneg _ _) (fun n => ?_) (hx.smul (Real.rpow T.opNorm p))
  rw [← Real.rpow_mul T.opNorm_nonneg (X.norm_nonneg (x n))]
  exact Real.rpow_mono (Y.norm_nonneg _) (T.norm_apply_le (x n)) hp0.1

/-- SUB-LEMMA 6.2 (Separation Lemma):
    If X fails the p-AP, there exist (x_n) ∈ ℓ_p(X), ε > 0, and a linear functional F on ℓ_p^u(X)
    dominated by weakLpNorm such that F((T x_n)) = 0 for all finite-rank T and F((x_n)) = ε. -/
theorem separation_of_not_pAP {X : BanachSpace} {p : Real} (hp : 1 < p) (hnot : ¬HasPAP p X) :
    ∃ (x : Nat → X.carrier) (hx : IsLpSeq X p x) (ε : Real) (_ : 0 < ε) (F : LpWeakNull X p → Real),
      (∀ y1 y2, F (LpWeakNull.add hp y1 y2) = F y1 + F y2) ∧
      (∀ c y, F (LpWeakNull.smul hp c y) = c * F y) ∧
      (∀ y, Real.abs (F y) ≤ weakLpNorm y) ∧
      (∀ T : BoundedLinearMap X X, IsFiniteRank X T →
        F (LpWeakNull.ofLpSeq hp (fun n => T.toFun (x n)) (hx.map_blm hp T)) = 0) ∧
      F (LpWeakNull.ofLpSeq hp x hx) = ε := by
  -- Extract K, x, ε from ¬HasPAP p X
  have hex : ∃ (K : X.carrier → Prop), IsPCompact X p K ∧ ∃ ε : Real, 0 < ε ∧
      ∀ T : BoundedLinearMap X X, IsFiniteRank X T → ∃ y, K y ∧ ε < X.norm (X.sub y (T.toFun y)) :=
    Classical.byContradiction fun h => hnot fun K hK ε hε =>
      Classical.byContradiction fun h2 => h ⟨K, hK, ε, hε, fun T hT =>
        Classical.byContradiction fun h3 => h2 ⟨T, hT, fun y hy =>
          Classical.byContradiction fun hgt => h3 ⟨y, hy, by grind⟩⟩⟩
  let ⟨K, ⟨x, hx, hxK⟩, ε, hε, hsep⟩ := hex
  let q := weakLpSeminorm X p hp
  let xSeq := LpWeakNull.ofLpSeq hp x hx
  let applyOp (T : BoundedLinearMap X X) : LpWeakNull X p :=
    LpWeakNull.ofLpSeq hp (fun n => T.toFun (x n)) (hx.map_blm hp T)
  -- Subspace W = { (T x_n) + c • (x_n) | T finite-rank, c : Real }
  let W : @Subspace (LpWeakNull X p) (LpWeakNull.vecSpace X p hp) :=
    @Subspace.mk (LpWeakNull X p) (LpWeakNull.vecSpace X p hp)
      (fun w => ∃ (T : BoundedLinearMap X X) (c : Real), IsFiniteRank X T ∧
        w = LpWeakNull.add hp (applyOp T) (LpWeakNull.smul hp c xSeq))
      ⟨BoundedLinearMap.zero X X, 0, isFiniteRank_zero X,
        LpWeakNull.ext fun n => by
          change X.vec.zero = X.vec.add X.vec.zero (X.vec.smul 0 (x n))
          rw [RealVecSpace.zero_smul, RealVecSpace.zero_add]⟩
      (fun ⟨T1, c1, hT1, hw1⟩ ⟨T2, c2, hT2, hw2⟩ =>
        ⟨BoundedLinearMap.add T1 T2, c1 + c2, isFiniteRank_add X hT1 hT2,
         LpWeakNull.ext fun n => by
           rw [hw1, hw2]
           change X.vec.add (X.vec.add (T1.toFun (x n)) (X.vec.smul c1 (x n)))
                            (X.vec.add (T2.toFun (x n)) (X.vec.smul c2 (x n))) =
                  X.vec.add (X.vec.add (T1.toFun (x n)) (T2.toFun (x n))) (X.vec.smul (c1 + c2) (x n))
           rw [RealVecSpace.add_smul, RealVecSpace.add_assoc, ← RealVecSpace.add_assoc (X.vec.smul c1 (x n)),
               RealVecSpace.add_comm (X.vec.smul c1 (x n)) (T2.toFun (x n)),
               RealVecSpace.add_assoc (T2.toFun (x n)), ← RealVecSpace.add_assoc]⟩)
      (fun a _ ⟨T, c, hT, hw⟩ =>
        ⟨BoundedLinearMap.smul a T, a * c, isFiniteRank_smul X a hT,
         LpWeakNull.ext fun n => by
           rw [hw]
           change X.vec.smul a (X.vec.add (T.toFun (x n)) (X.vec.smul c (x n))) =
                  X.vec.add (X.vec.smul a (T.toFun (x n))) (X.vec.smul (a * c) (x n))
           rw [RealVecSpace.smul_add, RealVecSpace.mul_smul]⟩)
  -- Key lower bound: |c| * ε ≤ weakLpNorm ((T x_n) + c • (x_n)) for any finite-rank T!
  have hdom_raw : ∀ (T : BoundedLinearMap X X) (c : Real), IsFiniteRank X T →
      Real.abs c * ε ≤ weakLpNorm (LpWeakNull.add hp (applyOp T) (LpWeakNull.smul hp c xSeq)) := by
    intro T c hT
    by_cases hc0 : c = 0
    · rw [hc0, Real.abs_zero, Real.zero_mul]; exact weakLpNorm_nonneg hp _
    · have hcp : 0 < Real.abs c := ⟨Real.abs_nonneg c, fun h => hc0 (Real.abs_eq_zero.mp h.symm)⟩
      let S := BoundedLinearMap.smul (-(Real.inv c)) T
      have hS : IsFiniteRank X S := isFiniteRank_smul X _ hT
      let ⟨y, hyK, hygt⟩ := hsep S hS
      let ⟨α, hαSum, hαNorm, hαHasSum⟩ := hxK y hyK
      -- Apply (id - S) to y = ∑ α_n x_n: y - S y = ∑ α_n (x_n - S x_n)
      have hsub_hasSum : HasSumV X (fun n => X.vec.smul (α n) (X.sub (x n) (S.toFun (x n)))) (X.sub y (S.toFun y)) := by
        have h1 := hαHasSum.map_blm (BoundedLinearMap.add (BoundedLinearMap.id X) (BoundedLinearMap.neg S))
        have hfun : (fun k => (BoundedLinearMap.add (BoundedLinearMap.id X) (BoundedLinearMap.neg S)).toFun (X.vec.smul (α k) (x k))) =
                    (fun k => X.vec.smul (α k) (X.sub (x k) (S.toFun (x k)))) := by
          funext k
          rw [(BoundedLinearMap.add (BoundedLinearMap.id X) (BoundedLinearMap.neg S)).map_smul]; rfl
        rw [hfun] at h1; exact h1
      -- Notice c • (x_n - S x_n) = T x_n + c • x_n!
      have hseq_eq : LpWeakNull.smul hp c (LpWeakNull.ofLpSeq hp (fun n => X.sub (x n) (S.toFun (x n)))
          (hx.map_blm hp (BoundedLinearMap.add (BoundedLinearMap.id X) (BoundedLinearMap.neg S)))) =
          LpWeakNull.add hp (applyOp T) (LpWeakNull.smul hp c xSeq) :=
        LpWeakNull.ext fun n => by
          change X.vec.smul c (X.vec.add (x n) (X.vec.neg (X.vec.smul (-(Real.inv c)) (T.toFun (x n))))) =
                 X.vec.add (T.toFun (x n)) (X.vec.smul c (x n))
          rw [RealVecSpace.smul_add, ← RealVecSpace.neg_one_smul (X.vec.smul (-(Real.inv c)) (T.toFun (x n))),
              ← RealVecSpace.mul_smul, ← RealVecSpace.mul_smul]
          have hcoeff : c * (-1) * -(Real.inv c) = 1 := by
            have := Real.mul_inv_cancel hc0; grind
          rw [hcoeff, RealVecSpace.one_smul, RealVecSpace.add_comm]
      have hnorm_le := norm_le_weakLpNorm_of_inPCo hp
        (LpWeakNull.ofLpSeq hp (fun n => X.sub (x n) (S.toFun (x n)))
          (hx.map_blm hp (BoundedLinearMap.add (BoundedLinearMap.id X) (BoundedLinearMap.neg S))))
        α hαSum hαNorm hsub_hasSum
      have hsmul := weakLpNorm_smul hp c (LpWeakNull.ofLpSeq hp (fun n => X.sub (x n) (S.toFun (x n)))
          (hx.map_blm hp (BoundedLinearMap.add (BoundedLinearMap.id X) (BoundedLinearMap.neg S))))
      rw [hseq_eq] at hsmul
      rw [hsmul]
      exact Real.mul_le_mul_of_nonneg_left (Real.le_trans hygt.1 hnorm_le) (Real.abs_nonneg c)
  -- Uniqueness of c in W
  have hc_uniq : ∀ (T1 T2 : BoundedLinearMap X X) (c1 c2 : Real),
      IsFiniteRank X T1 → IsFiniteRank X T2 →
      LpWeakNull.add hp (applyOp T1) (LpWeakNull.smul hp c1 xSeq) =
      LpWeakNull.add hp (applyOp T2) (LpWeakNull.smul hp c2 xSeq) → c1 = c2 := by
    intro T1 T2 c1 c2 hT1 hT2 heq
    have h0 : LpWeakNull.add hp (applyOp (BoundedLinearMap.add T1 (BoundedLinearMap.neg T2)))
                                (LpWeakNull.smul hp (c1 - c2) xSeq) = LpWeakNull.zero X p := by
      refine LpWeakNull.ext fun n => ?_
      have hn : X.vec.add (T1.toFun (x n)) (X.vec.smul c1 (x n)) =
                X.vec.add (T2.toFun (x n)) (X.vec.smul c2 (x n)) := congrArg (fun u => u.seq n) heq
      have h1 := congrArg (fun z => X.vec.add z (X.vec.add (X.vec.neg (T2.toFun (x n))) (X.vec.neg (X.vec.smul c2 (x n))))) hn
      have hL : X.vec.add (X.vec.add (T1.toFun (x n)) (X.vec.smul c1 (x n)))
                          (X.vec.add (X.vec.neg (T2.toFun (x n))) (X.vec.neg (X.vec.smul c2 (x n)))) =
                X.vec.add (X.vec.add (T1.toFun (x n)) (X.vec.neg (T2.toFun (x n)))) (X.vec.smul (c1 - c2) (x n)) := by
        rw [RealVecSpace.add_assoc, ← RealVecSpace.add_assoc (X.vec.smul c1 (x n)),
            RealVecSpace.add_comm (X.vec.smul c1 (x n)) (X.vec.neg (T2.toFun (x n))),
            RealVecSpace.add_assoc (X.vec.neg (T2.toFun (x n))), ← RealVecSpace.add_assoc,
            ← RealVecSpace.neg_smul, ← RealVecSpace.add_smul]; rfl
      have hR : X.vec.add (X.vec.add (T2.toFun (x n)) (X.vec.smul c2 (x n)))
                          (X.vec.add (X.vec.neg (T2.toFun (x n))) (X.vec.neg (X.vec.smul c2 (x n)))) =
                X.vec.zero := by
        rw [RealVecSpace.add_assoc, ← RealVecSpace.add_assoc (X.vec.smul c2 (x n)),
            RealVecSpace.add_comm (X.vec.smul c2 (x n)) (X.vec.neg (T2.toFun (x n))),
            RealVecSpace.add_assoc (X.vec.neg (T2.toFun (x n))), RealVecSpace.add_neg_cancel,
            RealVecSpace.add_zero, RealVecSpace.add_neg_cancel]
      rw [hL, hR] at h1; exact h1
    have hTdiff : IsFiniteRank X (BoundedLinearMap.add T1 (BoundedLinearMap.neg T2)) := by
      have hneg : BoundedLinearMap.neg T2 = BoundedLinearMap.smul (-1) T2 :=
        BoundedLinearMap.ext fun y => (RealVecSpace.neg_one_smul _).symm
      rw [hneg]; exact isFiniteRank_add X hT1 (isFiniteRank_smul X (-1) hT2)
    have hdom := hdom_raw _ (c1 - c2) hTdiff
    rw [h0] at hdom
    have hnorm0 : weakLpNorm (LpWeakNull.zero X p) = 0 := by
      have hle : weakLpNorm (LpWeakNull.zero X p) ≤ 0 := weakLpNorm_le hp _ fun φ _ => by
        change Real.rpow (tsum (fun n => Real.rpow (Real.abs (evalF φ X.vec.zero)) p)) (1 / p) ≤ 0
        have hhas : HasSum (fun n => Real.rpow (Real.abs (evalF φ X.vec.zero)) p) 0 := fun δ hδ =>
          ⟨0, fun n _ => by
            dsimp only
            rw [finSum_congr (g := fun _ => 0) (fun k _ => by
              unfold evalF; rw [φ.map_zero]; change Real.rpow (Real.abs 0) p = 0
              rw [Real.abs_zero, Real.rpow_zero_left]), finSum_zero]
            have hz : (0 : Real) - 0 = 0 := by grind
            rw [hz, Real.abs_zero]; exact hδ.1⟩
        rw [hhas.tsum_eq, Real.rpow_zero_left]; exact Real.le_refl 0
      have hge := weakLpNorm_nonneg hp (LpWeakNull.zero X p)
      exact Real.le_antisymm hle hge
    rw [hnorm0] at hdom
    have hnn := Real.mul_nonneg (Real.abs_nonneg (c1 - c2)) hε.1
    have hz : Real.abs (c1 - c2) * ε = 0 := Real.le_antisymm hdom hnn
    have ha0 : Real.abs (c1 - c2) = 0 := by
      have := congrArg (· * Real.inv ε) hz
      rw [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hε.2), Real.mul_one, Real.zero_mul] at this
      exact this
    have hd0 := Real.abs_eq_zero.mp ha0
    grind
  let f0 (w : LpWeakNull X p) : Real :=
    @dite _ (@Subspace.mem _ (LpWeakNull.vecSpace X p hp) W w) (Classical.propDecidable _)
      (fun h => Classical.choose (Classical.choose_spec h) * ε) (fun _ => 0)
  have hf0_eq : ∀ (T : BoundedLinearMap X X) (c : Real), IsFiniteRank X T →
      f0 (LpWeakNull.add hp (applyOp T) (LpWeakNull.smul hp c xSeq)) = c * ε := by
    intro T c hT
    have hmem : @Subspace.mem _ (LpWeakNull.vecSpace X p hp) W (LpWeakNull.add hp (applyOp T) (LpWeakNull.smul hp c xSeq)) := ⟨T, c, hT, rfl⟩
    unfold f0; split
    · rename_i hm
      let T' := Classical.choose hm
      let c' := Classical.choose (Classical.choose_spec hm)
      have hspec := Classical.choose_spec (Classical.choose_spec hm)
      have heq := hc_uniq T' T c' c hspec.1 hT hspec.2.symm
      change c' * ε = c * ε; rw [heq]
    · exact absurd hmem ‹_›
  have hhb := @hahn_banach (LpWeakNull X p) (LpWeakNull.vecSpace X p hp) q W f0
    (fun {w1 w2} hw1 hw2 => by
      rcases hw1 with ⟨T1, c1, hT1, heq1⟩
      rcases hw2 with ⟨T2, c2, hT2, heq2⟩
      rw [heq1, heq2, hf0_eq T1 c1 hT1, hf0_eq T2 c2 hT2]
      have hcomb : LpWeakNull.add hp (LpWeakNull.add hp (applyOp T1) (LpWeakNull.smul hp c1 xSeq))
                                     (LpWeakNull.add hp (applyOp T2) (LpWeakNull.smul hp c2 xSeq)) =
                   LpWeakNull.add hp (applyOp (BoundedLinearMap.add T1 T2)) (LpWeakNull.smul hp (c1 + c2) xSeq) :=
        LpWeakNull.ext fun n => by
          change X.vec.add (X.vec.add (T1.toFun (x n)) (X.vec.smul c1 (x n)))
                           (X.vec.add (T2.toFun (x n)) (X.vec.smul c2 (x n))) =
                 X.vec.add (X.vec.add (T1.toFun (x n)) (T2.toFun (x n))) (X.vec.smul (c1 + c2) (x n))
          rw [RealVecSpace.add_smul, RealVecSpace.add_assoc, ← RealVecSpace.add_assoc (X.vec.smul c1 (x n)),
              RealVecSpace.add_comm (X.vec.smul c1 (x n)) (T2.toFun (x n)),
              RealVecSpace.add_assoc (T2.toFun (x n)), ← RealVecSpace.add_assoc]
      change f0 (LpWeakNull.add hp _ _) = _
      rw [hcomb, hf0_eq _ _ (isFiniteRank_add X hT1 hT2)]; grind)
    (fun a {w} hw => by
      rcases hw with ⟨T, c, hT, heq⟩
      rw [heq, hf0_eq T c hT]
      have hcomb : LpWeakNull.smul hp a (LpWeakNull.add hp (applyOp T) (LpWeakNull.smul hp c xSeq)) =
                   LpWeakNull.add hp (applyOp (BoundedLinearMap.smul a T)) (LpWeakNull.smul hp (a * c) xSeq) :=
        LpWeakNull.ext fun n => by
          change X.vec.smul a (X.vec.add (T.toFun (x n)) (X.vec.smul c (x n))) =
                 X.vec.add (X.vec.smul a (T.toFun (x n))) (X.vec.smul (a * c) (x n))
          rw [RealVecSpace.smul_add, RealVecSpace.mul_smul]
      change f0 (LpWeakNull.smul hp a _) = _
      rw [hcomb, hf0_eq _ _ (isFiniteRank_smul X a hT)]; grind)
    (fun {w} hw => by
      rcases hw with ⟨T, c, hT, heq⟩
      rw [heq, hf0_eq T c hT]
      change c * ε ≤ weakLpNorm (LpWeakNull.add hp (applyOp T) (LpWeakNull.smul hp c xSeq))
      exact Real.le_trans (Real.mul_le_mul_of_nonneg_right (Real.le_abs_self c) hε.1) (hdom_raw T c hT))
  rcases hhb with ⟨F, hF_add, hF_smul, hF_ext, hF_dom⟩
  refine ⟨x, hx, ε, hε, F, hF_add, hF_smul, hF_dom, ?_, ?_⟩
  · intro T hT
    have hmem : applyOp T = LpWeakNull.add hp (applyOp T) (LpWeakNull.smul hp 0 xSeq) :=
      LpWeakNull.ext fun n => by
        change T.toFun (x n) = X.vec.add (T.toFun (x n)) (X.vec.smul 0 (x n))
        rw [RealVecSpace.zero_smul, RealVecSpace.add_zero]
    change F (applyOp T) = 0
    rw [hmem, hF_ext _ ⟨T, 0, hT, rfl⟩, hf0_eq T 0 hT, Real.zero_mul]
  · have hmem : xSeq = LpWeakNull.add hp (applyOp (BoundedLinearMap.zero X X)) (LpWeakNull.smul hp 1 xSeq) :=
      LpWeakNull.ext fun n => by
        change x n = X.vec.add X.vec.zero (X.vec.smul 1 (x n))
        rw [RealVecSpace.one_smul, RealVecSpace.zero_add]
    change F xSeq = ε
    rw [hmem, hF_ext _ ⟨BoundedLinearMap.zero X X, 1, isFiniteRank_zero X, rfl⟩,
        hf0_eq _ 1 (isFiniteRank_zero X), Real.one_mul]

/-- SUB-LEMMA 6.3 (Block Cauchy Lemma — our 7-line disjoint-block proof!):
    For any linear F : ℓ_p^u(X) → R with |F y| ≤ weakLpNorm y,
    ∀ δ > 0, ∃ N0, ∀ a b, N0 ≤ a → a ≤ b → ∀ y, |F (block a b y)| ≤ δ * weakLpNorm (block a b y). -/
theorem block_cauchy_lemma {X : BanachSpace} {p : Real} (hp : 1 < p)
    (F : LpWeakNull X p → Real)
    (hF_add : ∀ y1 y2, F (LpWeakNull.add hp y1 y2) = F y1 + F y2)
    (hF_smul : ∀ c y, F (LpWeakNull.smul hp c y) = c * F y)
    (hF_dom : ∀ y, Real.abs (F y) ≤ weakLpNorm y) :
    ∀ δ : Real, 0 < δ → ∃ N0 : Nat, ∀ a b : Nat, N0 ≤ a → a ≤ b →
      ∀ y : LpWeakNull X p, Real.abs (F (LpWeakNull.block hp a b y)) ≤ δ * weakLpNorm (LpWeakNull.block hp a b y) := by
  intro δ hδ
  have hp0 : 0 < p := by grind
  have h1p_nn : 0 ≤ 1 / p := (Real.div_pos Real.zero_lt_one hp0).1
  exact Classical.byContradiction fun hnot => by
    -- Negation: ∀ N0, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ ∃ u, supported on [a, b), weakLpNorm u ≤ 1, δ < F u
    have hstep : ∀ N0 : Nat, ∃ a b : Nat, N0 ≤ a ∧ a ≤ b ∧
        ∃ u : LpWeakNull X p, (∀ n, ¬(a ≤ n ∧ n < b) → u.seq n = X.vec.zero) ∧
          weakLpNorm u ≤ 1 ∧ δ < F u := fun N0 => by
      have hex : ∃ a b : Nat, N0 ≤ a ∧ a ≤ b ∧ ∃ y : LpWeakNull X p,
          δ * weakLpNorm (LpWeakNull.block hp a b y) < Real.abs (F (LpWeakNull.block hp a b y)) :=
        Classical.byContradiction fun h => hnot ⟨N0, fun a b ha hab y =>
          Classical.byContradiction fun hgt => h ⟨a, b, ha, hab, y, by grind⟩⟩
      let ⟨a, b, ha, hab, y, hgt⟩ := hex
      let yb := LpWeakNull.block hp a b y
      have hpos : 0 < weakLpNorm yb := by
        have hnn := weakLpNorm_nonneg hp yb
        refine ⟨hnn, fun hz => ?_⟩
        have hle := hF_dom yb; rw [← hz] at hle hgt; grind
      let sgn : Real := @ite _ (0 ≤ F yb) (Classical.propDecidable _) 1 (-1)
      let u := LpWeakNull.smul hp (sgn * Real.inv (weakLpNorm yb)) yb
      refine ⟨a, b, ha, hab, u, fun n hnot_ab => ?_, ?_, ?_⟩
      · change X.vec.smul _ (if a ≤ n ∧ n < b then y.seq n else X.vec.zero) = X.vec.zero
        simp only [hnot_ab, ↓reduceIte, RealVecSpace.smul_zero]
      · have hsmul := weakLpNorm_smul hp (sgn * Real.inv (weakLpNorm yb)) yb
        rw [hsmul, Real.abs_mul, Real.abs_of_nonneg (Real.inv_pos hpos).1]
        have hsgn : Real.abs sgn = 1 := by
          unfold sgn; split
          · exact Real.abs_of_nonneg Real.zero_lt_one.1
          · rw [Real.abs_neg]; exact Real.abs_of_nonneg Real.zero_lt_one.1
        rw [hsgn, Real.one_mul, Real.inv_mul_cancel (Ne.symm hpos.2)]; exact Real.le_refl 1
      · rw [hF_smul]
        have hF_abs : sgn * F yb = Real.abs (F yb) := by
          unfold sgn; split
          · rename_i hnn; rw [Real.one_mul, Real.abs_of_nonneg hnn]
          · rename_i hneg; rw [Real.abs_of_nonpos (by grind)]; grind
        calc δ = (δ * weakLpNorm yb) * Real.inv (weakLpNorm yb) := by
                rw [Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hpos.2), Real.mul_one]
          _ < Real.abs (F yb) * Real.inv (weakLpNorm yb) :=
                Real.mul_lt_mul_of_pos_right hgt (Real.inv_pos hpos)
          _ = (sgn * Real.inv (weakLpNorm yb)) * F yb := by rw [← hF_abs]; grind
    -- Build disjoint blocks recursively using Nat.rec!
    let nextBlk (N0 : Nat) : Nat × Nat × LpWeakNull X p :=
      let h := hstep N0
      let a := Classical.choose h
      let b := Classical.choose (Classical.choose_spec h)
      let u := Classical.choose (Classical.choose_spec (Classical.choose_spec h)).2.2
      (a, b, u)
    have hnextBlk : ∀ N0, N0 ≤ (nextBlk N0).1 ∧ (nextBlk N0).1 ≤ (nextBlk N0).2.1 ∧
        (∀ n, ¬((nextBlk N0).1 ≤ n ∧ n < (nextBlk N0).2.1) → (nextBlk N0).2.2.seq n = X.vec.zero) ∧
        weakLpNorm (nextBlk N0).2.2 ≤ 1 ∧ δ < F (nextBlk N0).2.2 := fun N0 => by
      let h := hstep N0
      let h1 := Classical.choose_spec h
      let h2 := Classical.choose_spec h1
      let h3 := Classical.choose_spec h2.2.2
      exact ⟨h2.1, h2.2.1, h3.1, h3.2.1, h3.2.2⟩
    let blk : Nat → Nat × Nat × LpWeakNull X p :=
      Nat.rec (nextBlk 0) (fun _ prev => nextBlk prev.2.1)
    have hblk_prop : ∀ k, (blk k).1 ≤ (blk k).2.1 ∧
        (∀ n, ¬((blk k).1 ≤ n ∧ n < (blk k).2.1) → (blk k).2.2.seq n = X.vec.zero) ∧
        weakLpNorm (blk k).2.2 ≤ 1 ∧ δ < F (blk k).2.2 := fun k => by
      cases k with
      | zero => exact ⟨(hnextBlk 0).2.1, (hnextBlk 0).2.2⟩
      | succ j => exact ⟨(hnextBlk (blk j).2.1).2.1, (hnextBlk (blk j).2.1).2.2⟩
    have hblk_disj : ∀ {i j}, i < j → (blk i).2.1 ≤ (blk j).1 := by
      intro i j hij
      induction hij with
      | refl => exact (hnextBlk (blk i).2.1).1
      | @step m hm ih =>
        exact Nat.le_trans ih (Nat.le_trans (hblk_prop m).1 (hnextBlk (blk m).2.1).1)
    -- Sum U K = ∑_{k < K} (blk k).2.2
    let U : Nat → LpWeakNull X p :=
      Nat.rec (LpWeakNull.zero X p) (fun k acc => LpWeakNull.add hp acc (blk k).2.2)
    have hU_F : ∀ K : Nat, (K : Real) * δ ≤ F (U K) := fun K => by
      induction K with
      | zero =>
        change (0 : Real) * δ ≤ F (LpWeakNull.zero X p)
        have hF0 : F (LpWeakNull.zero X p) = 0 := by
          have h := hF_smul 0 (LpWeakNull.zero X p)
          have h0 : LpWeakNull.smul hp 0 (LpWeakNull.zero X p) = LpWeakNull.zero X p :=
            LpWeakNull.ext fun _ => RealVecSpace.smul_zero 0
          rw [h0, Real.zero_mul] at h; exact h
        rw [hF0, Real.zero_mul]; exact Real.le_refl 0
      | succ k ih =>
        change ((k + 1 : Nat) : Real) * δ ≤ F (LpWeakNull.add hp (U k) (blk k).2.2)
        rw [hF_add, Real.natCast_succ]
        have hk := (hblk_prop k).2.2.2
        grind
    have hU_norm : ∀ K : Nat, weakLpNorm (U K) ≤ Real.rpow (K : Real) (1 / p) := fun K => by
      refine weakLpNorm_le hp (U K) fun φ hφ => ?_
      -- Because the blocks are disjoint, for every n:
      -- |φ((U K).seq n)|^p = ∑_{k < K} |φ((blk k).2.2.seq n)|^p!
      have hpt : ∀ n, Real.rpow (Real.abs (evalF φ ((U K).seq n))) p =
          finSum K (fun k => Real.rpow (Real.abs (evalF φ ((blk k).2.2.seq n))) p) := fun n => by
        -- Prove by induction on K using disjointness: if n is in block k, then (U k).seq n = 0!
        have hU_zero_above : ∀ m, (blk m).1 ≤ n → (U m).seq n = X.vec.zero := by
          intro m hm
          induction m with
          | zero => rfl
          | succ r ihr =>
            change X.vec.add ((U r).seq n) ((blk r).2.2.seq n) = X.vec.zero
            have hr1 : (blk r).2.1 ≤ (blk (r + 1)).1 := hblk_disj (Nat.lt_succ_self r)
            have hr0 : (blk r).1 ≤ n := Nat.le_trans (hblk_prop r).1 (Nat.le_trans hr1 hm)
            have hnot : ¬((blk r).1 ≤ n ∧ n < (blk r).2.1) := by omega
            rw [ihr hr0, (hblk_prop r).2.1 n hnot, RealVecSpace.zero_add]
        induction K with
        | zero =>
          simp only [finSum]
          change Real.rpow (Real.abs (evalF φ X.vec.zero)) p = 0
          unfold evalF; rw [φ.map_zero]; change Real.rpow (Real.abs 0) p = 0
          rw [Real.abs_zero, Real.rpow_zero_left]
        | succ k ihk =>
          simp only [finSum]
          change Real.rpow (Real.abs (evalF φ (X.vec.add ((U k).seq n) ((blk k).2.2.seq n)))) p = _
          by_cases hin : (blk k).1 ≤ n ∧ n < (blk k).2.1
          · rw [hU_zero_above k hin.1, RealVecSpace.zero_add]
            have hzero_prev : finSum k (fun j => Real.rpow (Real.abs (evalF φ ((blk j).2.2.seq n))) p) = 0 :=
              Eq.trans (finSum_congr (g := fun _ => 0) fun j hj => by
                have hdis := hblk_disj hj
                have hnot : ¬((blk j).1 ≤ n ∧ n < (blk j).2.1) := by omega
                rw [(hblk_prop j).2.1 n hnot]; unfold evalF; rw [φ.map_zero]
                change Real.rpow (Real.abs 0) p = 0; rw [Real.abs_zero, Real.rpow_zero_left]) (finSum_zero k)
            rw [hzero_prev, Real.zero_add]
          · rw [(hblk_prop k).2.1 n hin, RealVecSpace.add_zero, ihk]
            have h0 : Real.rpow (Real.abs (evalF φ X.vec.zero)) p = 0 := by
              unfold evalF; rw [φ.map_zero]; change Real.rpow (Real.abs 0) p = 0
              rw [Real.abs_zero, Real.rpow_zero_left]
            rw [h0, Real.add_zero]
      have htsum_le : tsum (fun n => Real.rpow (Real.abs (evalF φ ((U K).seq n))) p) ≤ (K : Real) := by
        refine tsum_le_of_finSum_le ((U K).bdd.choose_spec.2 φ hφ).1 fun M => ?_
        rw [finSum_congr (fun n _ => hpt n), finSum_swap]
        have hle1 : finSum K (fun k => finSum M (fun n => Real.rpow (Real.abs (evalF φ ((blk k).2.2.seq n))) p)) ≤
                    finSum K (fun _ => (1 : Real)) := by
          refine finSum_le_finSum K fun k _ => ?_
          have h1 := finSum_le_tsum (fun n => Real.rpow_nonneg _ _) ((blk k).2.2.bdd.choose_spec.2 φ hφ).1 M
          have h2 := Real.le_trans (le_weakLpNorm hp (blk k).2.2 φ hφ) (hblk_prop k).2.2.1
          have h3 := Real.rpow_mono (Real.rpow_nonneg _ _) h2 hp0.1
          rw [Real.rpow_rpow (tsum_nonneg (fun n => Real.rpow_nonneg _ _) ((blk k).2.2.bdd.choose_spec.2 φ hφ).1),
              Real.div_mul_cancel (Ne.symm hp0.2),
              Real.rpow_one_right (tsum_nonneg (fun n => Real.rpow_nonneg _ _) ((blk k).2.2.bdd.choose_spec.2 φ hφ).1),
              Real.rpow_one_left] at h3
          exact Real.le_trans h1 h3
        rw [finSum_const, Real.mul_one] at hle1; exact hle1
      exact Real.rpow_mono (tsum_nonneg (fun n => Real.rpow_nonneg _ _) ((U K).bdd.choose_spec.2 φ hφ).1) htsum_le h1p_nn
    -- Contradiction: pick K > (1 / δ)^q where q = conjExp p!
    let q := conjExp p
    have hq0 : 0 < q := by have := conjExp_gt_one hp; grind
    let ⟨K, hK⟩ := Real.exists_nat_gt (Real.rpow (1 / δ) q)
    have hKpos : 0 < (K : Real) := by
      have := Real.rpow_pos (Real.div_pos Real.zero_lt_one hδ) q; grind
    have hF_le : (K : Real) * δ ≤ Real.rpow (K : Real) (1 / p) :=
      Real.le_trans (hU_F K) (Real.le_trans (Real.le_abs_self _) (Real.le_trans (hF_dom (U K)) (hU_norm K)))
    have hK_pow : Real.rpow (K : Real) (1 / q) * Real.rpow (K : Real) (1 / p) = (K : Real) := by
      rw [← Real.rpow_add hKpos, Real.add_comm (1 / q), conjExp_inv_add hp, Real.rpow_one_right hKpos.1]
    have hK_q : 1 / δ < Real.rpow (K : Real) (1 / q) := by
      have h1 := Real.rpow_mono (Real.rpow_nonneg (1 / δ) q) hK.1 (Real.div_pos Real.zero_lt_one hq0).1
      rw [Real.rpow_rpow (Real.div_pos Real.zero_lt_one hδ).1, Real.mul_div_cancel (Ne.symm hq0.2),
          Real.rpow_one_right (Real.div_pos Real.zero_lt_one hδ).1] at h1
      -- Strict inequality since rpow is strictly increasing on positive reals
      refine ⟨h1, fun heq => hK.2 ?_⟩
      have h2 := congrArg (fun r => Real.rpow r q) heq
      rw [Real.rpow_rpow hKpos.1, Real.div_mul_cancel (Ne.symm hq0.2), Real.rpow_one_right hKpos.1] at h2
      exact h2
    have hmul : 1 < Real.rpow (K : Real) (1 / q) * δ := by
      have h1 := Real.mul_lt_mul_of_pos_right hK_q hδ
      rw [Real.div_mul_cancel (Ne.symm hδ.2)] at h1; exact h1
    have hmul2 := Real.mul_lt_mul_of_pos_right hmul (Real.rpow_pos hKpos (1 / p))
    rw [Real.one_mul, Real.mul_assoc, Real.mul_comm δ, ← Real.mul_assoc, hK_pow] at hmul2
    grind

-- ============================================================================
-- SECTION 6B.1: EXPLICIT 1/2-NET ON FINITE-DIMENSIONAL ℓ_q^m UNIT BALL
-- ============================================================================

private theorem natCast_nonneg_r (n : Nat) : (0 : Real) ≤ (n : Real) := by
  induction n with
  | zero => exact Real.le_refl 0
  | succ k ih => rw [Real.natCast_succ]; grind

private theorem natCast_pos_r {n : Nat} (hn : 0 < n) : (0 : Real) < (n : Real) := by
  cases n with
  | zero => omega
  | succ k => rw [Real.natCast_succ]; have := natCast_nonneg_r k; grind

private theorem abs_of_neg_r {x : Real} (hx : x < 0) : Real.abs x = -x := by
  have h1 : 0 ≤ -x := by grind
  rw [← Real.abs_neg, Real.abs_of_nonneg h1]

private theorem single_le_finSum (m : Nat) (f : Nat → Real) (hf : ∀ i, 0 ≤ f i)
    {i : Nat} (hi : i < m) : f i ≤ finSum m f := by
  induction m with
  | zero => omega
  | succ k ih =>
    unfold finSum
    by_cases hik : i = k
    · subst hik
      have hnn := finSum_nonneg i (fun j _ => hf j)
      grind
    · have h1 := ih (by omega)
      have h2 := hf k
      grind

private theorem finSum_sub_r (m : Nat) (f g : Nat → Real) :
    finSum m (fun i => f i - g i) = finSum m f - finSum m g := by
  induction m with
  | zero => unfold finSum; grind
  | succ k ih => unfold finSum; rw [ih]; grind

private theorem finSum_mul_left_r (m : Nat) (c : Real) (f : Nat → Real) :
    c * finSum m f = finSum m (fun i => c * f i) := by
  induction m with
  | zero => unfold finSum; rw [Real.mul_zero]
  | succ k ih => unfold finSum; rw [← ih]; grind

private theorem rpow_inv_r {x : Real} (hx : 0 < x) (a : Real) :
    Real.rpow (Real.inv x) a = Real.inv (Real.rpow x a) := by
  have hpos := Real.rpow_pos hx a
  have hmul : Real.rpow x a * Real.rpow (Real.inv x) a = 1 := by
    rw [← Real.rpow_mul hx.1 (Real.inv_pos hx).1, Real.mul_inv_cancel (Ne.symm hx.2), Real.rpow_one_left]
  have h1 := congrArg (Real.inv (Real.rpow x a) * ·) hmul
  rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hpos.2), Real.one_mul, Real.mul_one] at h1
  exact h1

/-- Bounded integer floor: largest k ≤ N with (k : Real) ≤ r. -/
noncomputable def floorUpTo : Nat → Real → Nat
  | 0, _ => 0
  | n + 1, r =>
    @ite _ (((n + 1 : Nat) : Real) ≤ r) (Classical.propDecidable _)
      (n + 1) (floorUpTo n r)

theorem floorUpTo_le (N : Nat) (r : Real) : floorUpTo N r ≤ N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    unfold floorUpTo; split
    · exact Nat.le_refl _
    · exact Nat.le_trans ih (Nat.le_succ n)

theorem floorUpTo_spec (N : Nat) (r : Real) (hr0 : 0 ≤ r) (hrN : r ≤ (N : Real)) :
    ((floorUpTo N r : Nat) : Real) ≤ r ∧ r < ((floorUpTo N r : Nat) : Real) + 1 := by
  induction N with
  | zero =>
    unfold floorUpTo
    have h0 : ((0 : Nat) : Real) = 0 := rfl
    rw [h0] at hrN ⊢
    refine ⟨hr0, ?_⟩; grind
  | succ n ih =>
    unfold floorUpTo; split
    · rename_i hle
      refine ⟨hle, ?_⟩
      have h1 : ((n + 1 : Nat) : Real) + 1 = ((n + 1 : Nat) : Real) + 1 := rfl
      grind
    · rename_i hnot
      have hlt : r < ((n + 1 : Nat) : Real) := by grind
      by_cases hle_n : r ≤ (n : Real)
      · exact ih hle_n
      · have hgt : (n : Real) < r := by grind
        have heq : floorUpTo n r = n := by
          cases n with
          | zero => rfl
          | succ k =>
            unfold floorUpTo; split
            · rfl
            · rename_i hnot2; exact absurd hgt.1 hnot2
        rw [heq]
        refine ⟨hgt.1, ?_⟩
        have hcast : ((n + 1 : Nat) : Real) = (n : Real) + 1 := Real.natCast_succ n
        rw [← hcast]; exact hlt

/-- Encode m digits d(0), ..., d(m-1) ∈ {0, ..., B-1} in base B. -/
def encodeDigits (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, d => encodeDigits B m d + d m * B ^ m

theorem encodeDigits_lt (B : Nat) (hB : 0 < B) (m : Nat) (d : Nat → Nat)
    (hd : ∀ i, i < m → d i < B) :
    encodeDigits B m d < B ^ m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    unfold encodeDigits
    have h1 := ih (fun i hi => hd i (Nat.lt_succ_of_lt hi))
    have h2 := hd m (Nat.lt_succ_self m)
    have h3 : (d m + 1) * B ^ m ≤ B * B ^ m := Nat.mul_le_mul_right (B ^ m) h2
    have hpow : B ^ (m + 1) = B ^ m * B := Nat.pow_succ B m
    have hmul : B * B ^ m = B ^ m * B := Nat.mul_comm B (B ^ m)
    have hadd : (d m + 1) * B ^ m = d m * B ^ m + B ^ m := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem encodeDigits_div_mod (B : Nat) (hB : 0 < B) (m : Nat) (d : Nat → Nat)
    (hd : ∀ i, i < m → d i < B) (i : Nat) (hi : i < m) :
    (encodeDigits B m d / B ^ i) % B = d i := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold encodeDigits
    by_cases him : i = m
    · subst him
      have h1 := encodeDigits_lt B hB i d (fun j hj => hd j (Nat.lt_succ_of_lt hj))
      have hpos : 0 < B ^ i := Nat.pow_pos hB
      have hdiv : (encodeDigits B i d + d i * B ^ i) / B ^ i = d i := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h1, Nat.zero_add]
      rw [hdiv, Nat.mod_eq_of_lt (hd i (Nat.lt_succ_self i))]
    · have hilt : i < m := by omega
      have hpow : B ^ m = B ^ i * B ^ (m - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hilt)]
      have hsub : m - i = (m - i - 1) + 1 := by omega
      have hpow2 : B ^ (m - i) = B ^ (m - i - 1) * B := by
        conv => lhs; rw [hsub]
        exact Nat.pow_succ B (m - i - 1)
      have hpos : 0 < B ^ i := Nat.pow_pos hB
      have hdiv : (encodeDigits B m d + d m * B ^ m) / B ^ i =
                  encodeDigits B m d / B ^ i + d m * B ^ (m - i - 1) * B := by
        have hrew : d m * B ^ m = (d m * B ^ (m - i - 1) * B) * B ^ i := by
          calc d m * B ^ m = d m * (B ^ i * (B ^ (m - i - 1) * B)) := by rw [hpow, hpow2]
            _ = d m * ((B ^ (m - i - 1) * B) * B ^ i) := by rw [Nat.mul_comm (B ^ i)]
            _ = (d m * (B ^ (m - i - 1) * B)) * B ^ i := by rw [← Nat.mul_assoc]
            _ = (d m * B ^ (m - i - 1) * B) * B ^ i := by rw [← Nat.mul_assoc (d m)]
        rw [hrew, Nat.add_mul_div_right _ _ hpos]
      rw [hdiv, Nat.add_mul_mod_self_right]
      exact ih (fun j hj => hd j (Nat.lt_succ_of_lt hj)) hilt

/-- Raw grid coordinate in [-1, 1] with step 1/(2m). -/
noncomputable def rawGridCoord (m ℓ i : Nat) : Real :=
  let d := (ℓ / (4 * m + 1) ^ i) % (4 * m + 1)
  (((d : Real) - (2 * (m : Real))) / (2 * (m : Real)))

/-- Grid vector truncated to the unit ball of ℓ_q^m (where q = conjExp p). -/
noncomputable def gridVec (p : Real) (m ℓ : Nat) : Nat → Real :=
  @ite _ (finSum m (fun i => Real.rpow (Real.abs (rawGridCoord m ℓ i)) (conjExp p)) ≤ 1)
    (Classical.propDecidable _)
    (fun i => if i < m then rawGridCoord m ℓ i else 0)
    (fun _ => 0)

theorem gridVec_norm_le_one (p : Real) (hp : 1 < p) (m ℓ : Nat) :
    finSum m (fun i => Real.rpow (Real.abs (gridVec p m ℓ i)) (conjExp p)) ≤ 1 := by
  have hq0 : 0 < conjExp p := by have := conjExp_gt_one hp; grind
  unfold gridVec; split
  · rename_i hle
    have heq : finSum m (fun i => Real.rpow (Real.abs (if i < m then rawGridCoord m ℓ i else 0)) (conjExp p)) =
               finSum m (fun i => Real.rpow (Real.abs (rawGridCoord m ℓ i)) (conjExp p)) :=
      finSum_congr fun i hi => by rw [if_pos hi]
    rw [heq]; exact hle
  · have h0 : finSum m (fun _ => Real.rpow (Real.abs (0 : Real)) (conjExp p)) = 0 := by
      rw [finSum_congr (g := fun _ => 0) (fun _ _ => by rw [Real.abs_zero, Real.rpow_zero_left]), finSum_zero]
    rw [h0]; exact Real.zero_lt_one.1

theorem exists_grid_approx (p : Real) (hp : 1 < p) (m : Nat) (hm : 0 < m)
    (z : Nat → Real) (hz : finSum m (fun i => Real.rpow (Real.abs (z i)) (conjExp p)) ≤ 1) :
    ∃ ℓ, ℓ < (4 * m + 1) ^ m ∧ finSum m (fun i => Real.abs (z i - gridVec p m ℓ i)) ≤ 1 / 2 := by
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq0 : 0 < conjExp p := by grind
  have hmpos : 0 < (m : Real) := natCast_pos_r hm
  have h2mpos : 0 < 2 * (m : Real) := by grind
  -- Each |z i| ≤ 1
  have hz_le1 : ∀ i, i < m → Real.abs (z i) ≤ 1 := fun i hi => by
    have h1 : Real.rpow (Real.abs (z i)) (conjExp p) ≤
              finSum m (fun j => Real.rpow (Real.abs (z j)) (conjExp p)) :=
      single_le_finSum m (fun j => Real.rpow (Real.abs (z j)) (conjExp p)) (fun j => Real.rpow_nonneg _ _) hi
    have h2 : Real.rpow (Real.abs (z i)) (conjExp p) ≤ 1 := Real.le_trans h1 hz
    have h3 := Real.rpow_mono (Real.rpow_nonneg _ _) h2 (Real.div_pos Real.zero_lt_one hq0).1
    rw [Real.rpow_rpow (Real.abs_nonneg _), Real.mul_div_cancel (Ne.symm hq0.2),
        Real.rpow_one_right (Real.abs_nonneg _), Real.rpow_one_left] at h3
    exact h3
  -- Define digits d i ∈ {0, ..., 4m}
  let k (i : Nat) : Nat := floorUpTo (2 * m) (2 * (m : Real) * Real.abs (z i))
  let d (i : Nat) : Nat := @ite _ (0 ≤ z i) (Classical.propDecidable _) (2 * m + k i) (2 * m - k i)
  have hk_le : ∀ i, k i ≤ 2 * m := fun i => floorUpTo_le (2 * m) _
  have hd_lt : ∀ i, i < m → d i < 4 * m + 1 := fun i _ => by
    have hki := hk_le i
    unfold d; split <;> omega
  let ℓ := encodeDigits (4 * m + 1) m d
  have hℓ_lt : ℓ < (4 * m + 1) ^ m := encodeDigits_lt (4 * m + 1) (by omega) m d hd_lt
  -- Coordinatewise properties of w i = rawGridCoord m ℓ i
  have hw_prop : ∀ i, i < m →
      Real.abs (rawGridCoord m ℓ i) ≤ Real.abs (z i) ∧
      Real.abs (z i - rawGridCoord m ℓ i) ≤ 1 / (2 * (m : Real)) := by
    intro i hi
    have hdig : (ℓ / (4 * m + 1) ^ i) % (4 * m + 1) = d i :=
      encodeDigits_div_mod (4 * m + 1) (by omega) m d hd_lt i hi
    have hraw : rawGridCoord m ℓ i = (((d i : Nat) : Real) - 2 * (m : Real)) / (2 * (m : Real)) := by
      unfold rawGridCoord; rw [hdig]
    have h2m_cast : ((2 * m : Nat) : Real) = 2 * (m : Real) := by
      rw [Real.natCast_mul]; rfl
    have hfloor := floorUpTo_spec (2 * m) (2 * (m : Real) * Real.abs (z i))
      (Real.mul_nonneg h2mpos.1 (Real.abs_nonneg _))
      (by rw [h2m_cast]; have := Real.mul_le_mul_of_nonneg_left (hz_le1 i hi) h2mpos.1; rw [Real.mul_one] at this; exact this)
    have hki_le : k i ≤ 2 * m := hk_le i
    have hsub_cast : (((2 * m - k i : Nat) : Real)) = 2 * (m : Real) - ((k i : Nat) : Real) := by
      have hadd : (2 * m - k i) + k i = 2 * m := Nat.sub_add_cancel hki_le
      have hc := congrArg (fun n : Nat => (n : Real)) hadd
      rw [Real.natCast_add, h2m_cast] at hc; grind
    have hadd_cast : (((2 * m + k i : Nat) : Real)) = 2 * (m : Real) + ((k i : Nat) : Real) := by
      rw [Real.natCast_add, h2m_cast]
    have hdiv_mul : (2 * (m : Real)) * (1 / (2 * (m : Real))) = 1 := Real.mul_div_cancel (Ne.symm h2mpos.2)
    by_cases hzp : 0 ≤ z i
    · have hdi : d i = 2 * m + k i := if_pos hzp
      rw [hdi, hadd_cast] at hraw
      have hraw' : rawGridCoord m ℓ i = ((k i : Nat) : Real) / (2 * (m : Real)) := by
        rw [hraw]; congr 1; grind
      have habs_z : Real.abs (z i) = z i := Real.abs_of_nonneg hzp
      have hki_eq : k i = floorUpTo (2 * m) (2 * (m : Real) * z i) := by unfold k; rw [habs_z]
      rw [habs_z, ← hki_eq] at hfloor
      have hknn : 0 ≤ ((k i : Nat) : Real) := natCast_nonneg_r _
      have hwnn : 0 ≤ rawGridCoord m ℓ i := by rw [hraw']; exact Real.mul_nonneg hknn (Real.inv_pos h2mpos).1
      have hw_le_z : rawGridCoord m ℓ i ≤ z i := by
        rw [hraw']
        have h1 : ((k i : Nat) : Real) * Real.inv (2 * (m : Real)) ≤ (2 * (m : Real) * z i) * Real.inv (2 * (m : Real)) :=
          Real.mul_le_mul_of_nonneg_right hfloor.1 (Real.inv_pos h2mpos).1
        have h2 : (2 * (m : Real) * z i) * Real.inv (2 * (m : Real)) = z i := by
          rw [Real.mul_comm (2 * (m : Real)), Real.mul_assoc, Real.mul_inv_cancel (Ne.symm h2mpos.2), Real.mul_one]
        rw [h2] at h1; exact h1
      have hdiff_le : z i - rawGridCoord m ℓ i ≤ 1 / (2 * (m : Real)) := by
        have h1 : 2 * (m : Real) * (z i - rawGridCoord m ℓ i) ≤ 1 := by
          rw [hraw']
          have h2 : 2 * (m : Real) * (((k i : Nat) : Real) / (2 * (m : Real))) = ((k i : Nat) : Real) :=
            Real.mul_div_cancel (Ne.symm h2mpos.2)
          have h3 : 2 * (m : Real) * (z i - ((k i : Nat) : Real) / (2 * (m : Real))) =
                    2 * (m : Real) * z i - ((k i : Nat) : Real) := by
            have hdist : 2 * (m : Real) * (z i - ((k i : Nat) : Real) / (2 * (m : Real))) =
                         2 * (m : Real) * z i - 2 * (m : Real) * (((k i : Nat) : Real) / (2 * (m : Real))) := by grind
            rw [hdist, h2]
          rw [h3]; grind
        have h2 : (2 * (m : Real) * (z i - rawGridCoord m ℓ i)) * Real.inv (2 * (m : Real)) ≤ 1 * Real.inv (2 * (m : Real)) :=
          Real.mul_le_mul_of_nonneg_right h1 (Real.inv_pos h2mpos).1
        have h3 : (2 * (m : Real) * (z i - rawGridCoord m ℓ i)) * Real.inv (2 * (m : Real)) = z i - rawGridCoord m ℓ i := by
          rw [Real.mul_comm (2 * (m : Real)), Real.mul_assoc, Real.mul_inv_cancel (Ne.symm h2mpos.2), Real.mul_one]
        rw [h3] at h2; exact h2
      refine ⟨?_, ?_⟩
      · rw [Real.abs_of_nonneg hwnn, habs_z]; exact hw_le_z
      · rw [Real.abs_of_nonneg (by grind)]; exact hdiff_le
    · have hzn : z i < 0 := by grind
      have hdi : d i = 2 * m - k i := if_neg hzp
      rw [hdi, hsub_cast] at hraw
      have hraw' : rawGridCoord m ℓ i = -(((k i : Nat) : Real) / (2 * (m : Real))) := by
        rw [hraw]
        have hneg : 2 * (m : Real) - ((k i : Nat) : Real) - 2 * (m : Real) = -((k i : Nat) : Real) := by grind
        rw [hneg]
        change (-((k i : Nat) : Real)) * Real.inv (2 * (m : Real)) = -(((k i : Nat) : Real) * Real.inv (2 * (m : Real)))
        grind
      have habs_z : Real.abs (z i) = -z i := abs_of_neg_r hzn
      have hki_eq : k i = floorUpTo (2 * m) (2 * (m : Real) * (-z i)) := by unfold k; rw [habs_z]
      rw [habs_z, ← hki_eq] at hfloor
      have hknn : 0 ≤ ((k i : Nat) : Real) := natCast_nonneg_r _
      have hwnp : 0 ≤ ((k i : Nat) : Real) / (2 * (m : Real)) := Real.mul_nonneg hknn (Real.inv_pos h2mpos).1
      have habs_w : Real.abs (rawGridCoord m ℓ i) = ((k i : Nat) : Real) / (2 * (m : Real)) := by
        rw [hraw', Real.abs_neg, Real.abs_of_nonneg hwnp]
      have hw_le_z : ((k i : Nat) : Real) / (2 * (m : Real)) ≤ -z i := by
        have h1 : ((k i : Nat) : Real) * Real.inv (2 * (m : Real)) ≤ (2 * (m : Real) * (-z i)) * Real.inv (2 * (m : Real)) :=
          Real.mul_le_mul_of_nonneg_right hfloor.1 (Real.inv_pos h2mpos).1
        have h2 : (2 * (m : Real) * (-z i)) * Real.inv (2 * (m : Real)) = -z i := by
          rw [Real.mul_comm (2 * (m : Real)), Real.mul_assoc, Real.mul_inv_cancel (Ne.symm h2mpos.2), Real.mul_one]
        rw [h2] at h1; exact h1
      have hdiff_le : rawGridCoord m ℓ i - z i ≤ 1 / (2 * (m : Real)) := by
        have h1 : 2 * (m : Real) * (rawGridCoord m ℓ i - z i) ≤ 1 := by
          rw [hraw']
          have h2 : 2 * (m : Real) * (((k i : Nat) : Real) / (2 * (m : Real))) = ((k i : Nat) : Real) :=
            Real.mul_div_cancel (Ne.symm h2mpos.2)
          have h3 : 2 * (m : Real) * (-(((k i : Nat) : Real) / (2 * (m : Real))) - z i) =
                    2 * (m : Real) * (-z i) - ((k i : Nat) : Real) := by
            have hdist : 2 * (m : Real) * (-(((k i : Nat) : Real) / (2 * (m : Real))) - z i) =
                         2 * (m : Real) * (-z i) - 2 * (m : Real) * (((k i : Nat) : Real) / (2 * (m : Real))) := by grind
            rw [hdist, h2]
          rw [h3]; grind
        have h2 : (2 * (m : Real) * (rawGridCoord m ℓ i - z i)) * Real.inv (2 * (m : Real)) ≤ 1 * Real.inv (2 * (m : Real)) :=
          Real.mul_le_mul_of_nonneg_right h1 (Real.inv_pos h2mpos).1
        have h3 : (2 * (m : Real) * (rawGridCoord m ℓ i - z i)) * Real.inv (2 * (m : Real)) = rawGridCoord m ℓ i - z i := by
          rw [Real.mul_comm (2 * (m : Real)), Real.mul_assoc, Real.mul_inv_cancel (Ne.symm h2mpos.2), Real.mul_one]
        rw [h3] at h2; exact h2
      refine ⟨?_, ?_⟩
      · rw [habs_w, habs_z]; exact hw_le_z
      · have hneg : z i - rawGridCoord m ℓ i = -(rawGridCoord m ℓ i - z i) := by grind
        rw [hneg, Real.abs_neg, Real.abs_of_nonneg (by rw [hraw']; grind)]
        exact hdiff_le
  -- Therefore rawGridCoord m ℓ is in the ℓ_q^m unit ball
  have hball : finSum m (fun i => Real.rpow (Real.abs (rawGridCoord m ℓ i)) (conjExp p)) ≤ 1 := by
    have hle : finSum m (fun i => Real.rpow (Real.abs (rawGridCoord m ℓ i)) (conjExp p)) ≤
               finSum m (fun i => Real.rpow (Real.abs (z i)) (conjExp p)) :=
      finSum_le_finSum m fun i hi => Real.rpow_mono (Real.abs_nonneg _) (hw_prop i hi).1 hq0.1
    exact Real.le_trans hle hz
  refine ⟨ℓ, hℓ_lt, ?_⟩
  have hsum : finSum m (fun i => Real.abs (z i - gridVec p m ℓ i)) ≤
              finSum m (fun _ => 1 / (2 * (m : Real))) := by
    refine finSum_le_finSum m fun i hi => ?_
    have hgv : gridVec p m ℓ i = rawGridCoord m ℓ i := by
      unfold gridVec; rw [if_pos hball, if_pos hi]
    rw [hgv]; exact (hw_prop i hi).2
  rw [finSum_const] at hsum
  have hhalf : (m : Real) * (1 / (2 * (m : Real))) = 1 / 2 := by
    have h1 : (2 * (m : Real)) * ((m : Real) * (1 / (2 * (m : Real)))) = (m : Real) := by
      rw [Real.mul_comm (2 * (m : Real)), Real.mul_assoc, Real.mul_comm (1 / (2 * (m : Real))),
          Real.mul_div_cancel (Ne.symm h2mpos.2), Real.mul_one]
    have h2 : (2 * (m : Real)) * (1 / 2) = (m : Real) := by
      rw [Real.mul_comm 2 (m : Real), Real.mul_assoc, Real.mul_div_cancel (by grind), Real.mul_one]
    have h3 := congrArg (· * Real.inv (2 * (m : Real))) (Eq.trans h1 h2.symm)
    rw [Real.mul_comm (2 * (m : Real)), Real.mul_assoc, Real.mul_inv_cancel (Ne.symm h2mpos.2), Real.mul_one,
        Real.mul_comm (2 * (m : Real)), Real.mul_assoc, Real.mul_inv_cancel (Ne.symm h2mpos.2), Real.mul_one] at h3
    exact h3
  rw [hhalf] at hsum; exact hsum

-- ============================================================================
-- SECTION 6B.2: FINITE MAX & BLOCK-NORM LOWER BOUND
-- ============================================================================

/-- Maximum of 0 and f(0), ..., f(L-1). -/
noncomputable def finMax : Nat → (Nat → Real) → Real
  | 0, _ => 0
  | n + 1, f =>
    let prev := finMax n f
    @ite _ (prev ≤ f n) (Classical.propDecidable _) (f n) prev

theorem finMax_nonneg (L : Nat) (f : Nat → Real) : 0 ≤ finMax L f := by
  induction L with
  | zero => exact Real.le_refl 0
  | succ n ih =>
    unfold finMax; dsimp only; split
    · rename_i hle; exact Real.le_trans ih hle
    · exact ih

theorem le_finMax (L : Nat) (f : Nat → Real) (i : Nat) (hi : i < L) :
    f i ≤ finMax L f := by
  induction L with
  | zero => omega
  | succ n ih =>
    unfold finMax; dsimp only
    by_cases hin : i = n
    · subst hin; split
      · exact Real.le_refl _
      · rename_i hnot; grind
    · have hlt : i < n := by omega
      have h1 := ih hlt
      split
      · rename_i hle; exact Real.le_trans h1 hle
      · exact h1

theorem finMax_le (L : Nat) (f : Nat → Real) (B : Real) (hB : 0 ≤ B)
    (hf : ∀ i, i < L → f i ≤ B) : finMax L f ≤ B := by
  induction L with
  | zero => exact hB
  | succ n ih =>
    unfold finMax; dsimp only; split
    · exact hf n (Nat.lt_succ_self n)
    · exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))

theorem finMax_smul (L : Nat) (c : Real) (hc : 0 ≤ c) (f : Nat → Real) :
    finMax L (fun i => c * f i) = c * finMax L f := by
  refine Real.le_antisymm ?_ ?_
  · refine finMax_le L _ _ (Real.mul_nonneg hc (finMax_nonneg L f)) fun i hi => ?_
    exact Real.mul_le_mul_of_nonneg_left (le_finMax L f i hi) hc
  · by_cases hc0 : c = 0
    · rw [hc0, Real.zero_mul]; exact finMax_nonneg L _
    · have hcp : 0 < c := ⟨hc, fun h => hc0 h.symm⟩
      have h1 : finMax L f ≤ Real.inv c * finMax L (fun i => c * f i) :=
        finMax_le L f _ (Real.mul_nonneg (Real.inv_pos hcp).1 (finMax_nonneg L _)) fun i hi => by
          have h2 := le_finMax L (fun j => c * f j) i hi
          have h3 := Real.mul_le_mul_of_nonneg_left h2 (Real.inv_pos hcp).1
          rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hcp.2), Real.one_mul] at h3
          exact h3
      have h2 := Real.mul_le_mul_of_nonneg_left h1 hc
      rw [← Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hcp.2), Real.one_mul] at h2
      exact h2

/-- Helper: finSum of shifted block equals tsum of block. -/
theorem tsum_block_eq_finSum {X : BanachSpace} {p : Real} (hp : 1 < p)
    (a b : Nat) (hab : a ≤ b) (y : LpWeakNull X p) (φ : BoundedLinearMap X RealBanach) :
    tsum (fun n => Real.rpow (Real.abs (evalF φ ((LpWeakNull.block hp a b y).seq n))) p) =
    finSum (b - a) (fun i => Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p) := by
  have hp0 : 0 < p := by grind
  have hzero : ∀ n, b ≤ n → Real.rpow (Real.abs (evalF φ ((LpWeakNull.block hp a b y).seq n))) p = 0 := fun n hn => by
    have hnot : ¬(a ≤ n ∧ n < b) := by omega
    change Real.rpow (Real.abs (evalF φ (if a ≤ n ∧ n < b then y.seq n else X.vec.zero))) p = 0
    rw [if_neg hnot]; unfold evalF; rw [φ.map_zero]
    change Real.rpow (Real.abs 0) p = 0; rw [Real.abs_zero, Real.rpow_zero_left]
  have hhas := HasSum.of_finite_support b hzero
  rw [hhas.tsum_eq]
  -- Split finSum b = finSum a + finSum (b - a) shifted
  have hsplit : ∀ k, a + k ≤ b →
      finSum (a + k) (fun n => Real.rpow (Real.abs (evalF φ ((LpWeakNull.block hp a b y).seq n))) p) =
      finSum k (fun i => Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero]
      change finSum a (fun n => Real.rpow (Real.abs (evalF φ ((LpWeakNull.block hp a b y).seq n))) p) = 0
      rw [finSum_congr (g := fun _ => 0) fun n hn => by
        have hnot : ¬(a ≤ n ∧ n < b) := by omega
        change Real.rpow (Real.abs (evalF φ (if a ≤ n ∧ n < b then y.seq n else X.vec.zero))) p = 0
        rw [if_neg hnot]; unfold evalF; rw [φ.map_zero]
        change Real.rpow (Real.abs 0) p = 0; rw [Real.abs_zero, Real.rpow_zero_left], finSum_zero]
    | succ k ih =>
      intro hle
      have hadd : a + (k + 1) = (a + k) + 1 := by omega
      rw [hadd]
      unfold finSum
      rw [ih (by omega)]
      have hin : a ≤ a + k ∧ a + k < b := by omega
      change finSum k (fun i => Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p) +
             Real.rpow (Real.abs (evalF φ (if a ≤ a + k ∧ a + k < b then y.seq (a + k) else X.vec.zero))) p = _
      rw [if_pos hin]
  have hba : a + (b - a) = b := Nat.add_sub_cancel' hab
  have hres := hsplit (b - a) (by omega)
  rw [hba] at hres; exact hres

/-- Linear embedding Θ of a finite block [a, b) into ℓ_∞^L(X). -/
noncomputable def blockGridMap (X : BanachSpace) (p : Real) (a m : Nat)
    (y : LpWeakNull X p) (ℓ : Nat) : X.carrier :=
  finSumV X m (fun i => X.vec.smul (gridVec p m ℓ i) (y.seq (a + i)))

theorem evalF_blockGridMap {X : BanachSpace} (p : Real) (a m : Nat)
    (y : LpWeakNull X p) (ℓ : Nat) (φ : BoundedLinearMap X RealBanach) :
    evalF φ (blockGridMap X p a m y ℓ) =
    finSum m (fun i => gridVec p m ℓ i * evalF φ (y.seq (a + i))) := by
  unfold blockGridMap
  induction m with
  | zero =>
    unfold finSumV finSum evalF; rw [φ.map_zero]; rfl
  | succ m ih =>
    unfold finSumV finSum
    have hadd : evalF φ (X.vec.add (finSumV X m (fun i => X.vec.smul (gridVec p (m + 1) ℓ i) (y.seq (a + i))))
                                   (X.vec.smul (gridVec p (m + 1) ℓ m) (y.seq (a + m)))) =
                evalF φ (finSumV X m (fun i => X.vec.smul (gridVec p (m + 1) ℓ i) (y.seq (a + i)))) +
                gridVec p (m + 1) ℓ m * evalF φ (y.seq (a + m)) := by
      unfold evalF; rw [φ.map_add, φ.map_smul]; rfl
    -- Better: prove general evalF_finSumV!
    have hgen : ∀ (k : Nat) (g : Nat → X.carrier),
        evalF φ (finSumV X k g) = finSum k (fun i => evalF φ (g i)) := by
      intro k g
      induction k with
      | zero => unfold finSumV finSum evalF; rw [φ.map_zero]; rfl
      | succ k ihk =>
        unfold finSumV finSum
        have h1 : evalF φ (X.vec.add (finSumV X k g) (g k)) =
                  evalF φ (finSumV X k g) + evalF φ (g k) := by
          unfold evalF; rw [φ.map_add]; rfl
        rw [h1, ihk]
    rw [hadd, hgen]
    congr 1
    exact finSum_congr fun i _ => by unfold evalF; rw [φ.map_smul]; rfl

/-- Key 1/2-net lower bound: (1/2) * weakLpNorm (block a b y) ≤ max_{ℓ < L} ‖Θ(y)(ℓ)‖. -/
theorem half_weakLpNorm_block_le_max_grid {X : BanachSpace} {p : Real} (hp : 1 < p)
    (a b : Nat) (hab : a < b) (y : LpWeakNull X p) :
    (1 / 2) * weakLpNorm (LpWeakNull.block hp a b y) ≤
    finMax ((4 * (b - a) + 1) ^ (b - a)) (fun ℓ => X.norm (blockGridMap X p a (b - a) y ℓ)) := by
  let m := b - a
  have hm : 0 < m := by omega
  let L := (4 * m + 1) ^ m
  have hp0 : 0 < p := by grind
  have hq : 1 < conjExp p := conjExp_gt_one hp
  have hq0 : 0 < conjExp p := by grind
  have hpm1 : 0 < p - 1 := by grind
  -- Show weakLpNorm (block a b y) ≤ 2 * finMax ...
  suffices h : weakLpNorm (LpWeakNull.block hp a b y) ≤
               2 * finMax L (fun ℓ => X.norm (blockGridMap X p a m y ℓ)) by
    have hhalf_nn : (0 : Real) ≤ 1 / 2 := (Real.div_pos Real.zero_lt_one (by grind)).1
    have h1 := Real.mul_le_mul_of_nonneg_left h hhalf_nn
    have h2 : (1 / 2 : Real) * (2 * finMax L (fun ℓ => X.norm (blockGridMap X p a m y ℓ))) =
              finMax L (fun ℓ => X.norm (blockGridMap X p a m y ℓ)) := by
      rw [← Real.mul_assoc]
      have : (1 / 2 : Real) * 2 = 1 := by rw [Real.mul_comm]; exact Real.mul_div_cancel (by grind)
      rw [this, Real.one_mul]
    rw [h2] at h1; exact h1
  refine weakLpNorm_le hp (LpWeakNull.block hp a b y) fun φ hφ => ?_
  rw [tsum_block_eq_finSum hp a b (Nat.le_of_lt hab) y φ]
  let S := Real.rpow (finSum m (fun i => Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p)) (1 / p)
  change S ≤ 2 * finMax L (fun ℓ => X.norm (blockGridMap X p a m y ℓ))
  have hSnn : 0 ≤ S := Real.rpow_nonneg _ _
  by_cases hS0 : S = 0
  · rw [hS0]; exact Real.mul_nonneg (by grind) (finMax_nonneg L _)
  · have hSpos : 0 < S := ⟨hSnn, fun h => hS0 h.symm⟩
    have hSp : Real.rpow S p = finSum m (fun i => Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p) := by
      unfold S
      have hnn := finSum_nonneg m (fun i _ => Real.rpow_nonneg (Real.abs (evalF φ (y.seq (a + i)))) p)
      rw [Real.rpow_rpow hnn, Real.div_mul_cancel (Ne.symm hp0.2), Real.rpow_one_right hnn]
    have hSp_pos : 0 < Real.rpow S p := Real.rpow_pos hSpos p
    have hSpm1_pos : 0 < Real.rpow S (p - 1) := Real.rpow_pos hSpos (p - 1)
    -- Dualizing vector z i = sgn(φ(y_{a+i})) * |φ(y_{a+i})|^{p-1} / S^{p-1}
    let sgn (r : Real) : Real := @ite _ (0 ≤ r) (Classical.propDecidable _) 1 (-1)
    have hsgn_abs : ∀ r, Real.abs (sgn r) = 1 := fun r => by
      unfold sgn; split
      · exact Real.abs_of_nonneg Real.zero_lt_one.1
      · rw [Real.abs_neg]; exact Real.abs_of_nonneg Real.zero_lt_one.1
    have hsgn_mul : ∀ r, sgn r * r = Real.abs r := fun r => by
      unfold sgn; split
      · rename_i hnn; rw [Real.one_mul, Real.abs_of_nonneg hnn]
      · rename_i hneg
        have hrn : r < 0 := by grind
        rw [abs_of_neg_r hrn]; grind
    let z (i : Nat) : Real :=
      sgn (evalF φ (y.seq (a + i))) * (Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) (p - 1) / Real.rpow S (p - 1))
    -- (p - 1) * q = p
    have hpq : (p - 1) * conjExp p = p := by
      unfold conjExp
      have hpm1_ne : p - 1 ≠ 0 := Ne.symm hpm1.2
      exact Real.mul_div_cancel hpm1_ne
    -- ∑_{i < m} |z i|^q = 1
    have hz_norm : finSum m (fun i => Real.rpow (Real.abs (z i)) (conjExp p)) ≤ 1 := by
      have hterm : ∀ i, i < m →
          Real.rpow (Real.abs (z i)) (conjExp p) =
          Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p / Real.rpow S p := fun i _ => by
        unfold z
        rw [Real.abs_mul, hsgn_abs, Real.one_mul]
        have hnn : 0 ≤ Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) (p - 1) / Real.rpow S (p - 1) :=
          Real.mul_nonneg (Real.rpow_nonneg _ _) (Real.inv_pos hSpm1_pos).1
        rw [Real.abs_of_nonneg hnn]
        change Real.rpow (Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) (p - 1) * Real.inv (Real.rpow S (p - 1))) (conjExp p) = _
        rw [Real.rpow_mul (Real.rpow_nonneg _ _) (Real.inv_pos hSpm1_pos).1,
            Real.rpow_rpow (Real.abs_nonneg _), hpq,
            rpow_inv_r hSpm1_pos, Real.rpow_rpow hSpos.1, hpq]
        rfl
      rw [finSum_congr hterm]
      have hpull : finSum m (fun i => Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p / Real.rpow S p) =
                   Real.inv (Real.rpow S p) * finSum m (fun i => Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p) := by
        rw [finSum_mul_left_r]
        exact finSum_congr fun i _ => by change _ * Real.inv _ = Real.inv _ * _; exact Real.mul_comm _ _
      rw [hpull, ← hSp, Real.inv_mul_cancel (Ne.symm hSp_pos.2)]
      exact Real.le_refl 1
    -- ∑_{i < m} z i * φ(y_{a+i}) = S
    have hz_dual : finSum m (fun i => z i * evalF φ (y.seq (a + i))) = S := by
      have hterm : ∀ i, i < m →
          z i * evalF φ (y.seq (a + i)) =
          Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p / Real.rpow S (p - 1) := fun i _ => by
        unfold z
        have h1 : sgn (evalF φ (y.seq (a + i))) * (Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) (p - 1) / Real.rpow S (p - 1)) *
                  evalF φ (y.seq (a + i)) =
                  (Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) (p - 1) * (sgn (evalF φ (y.seq (a + i))) * evalF φ (y.seq (a + i)))) /
                  Real.rpow S (p - 1) := by
          change _ * (_ * Real.inv _) * _ = _ * _ * Real.inv _; grind
        rw [h1, hsgn_mul]
        by_cases ha0 : Real.abs (evalF φ (y.seq (a + i))) = 0
        · rw [ha0, Real.mul_zero, Real.rpow_zero_left]
        · have hapos : 0 < Real.abs (evalF φ (y.seq (a + i))) := ⟨Real.abs_nonneg _, fun h => ha0 h.symm⟩
          have hpow : Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) (p - 1) * Real.abs (evalF φ (y.seq (a + i))) =
                      Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p := by
            conv => lhs; rhs; rw [← Real.rpow_one_right hapos.1]
            rw [← Real.rpow_add hapos]; congr 1; grind
          rw [hpow]
      rw [finSum_congr hterm]
      have hpull : finSum m (fun i => Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p / Real.rpow S (p - 1)) =
                   Real.inv (Real.rpow S (p - 1)) * finSum m (fun i => Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p) := by
        rw [finSum_mul_left_r]
        exact finSum_congr fun i _ => by change _ * Real.inv _ = Real.inv _ * _; exact Real.mul_comm _ _
      rw [hpull, ← hSp]
      have hsplitS : Real.rpow S p = Real.rpow S (p - 1) * S := by
        conv => rhs; rhs; rw [← Real.rpow_one_right hSpos.1]
        rw [← Real.rpow_add hSpos]; congr 1; grind
      rw [hsplitS, ← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hSpm1_pos.2), Real.one_mul]
    -- Each |φ(y_{a+i})| ≤ S
    have hcoord_le : ∀ i, i < m → Real.abs (evalF φ (y.seq (a + i))) ≤ S := fun i hi => by
      have h1 : Real.rpow (Real.abs (evalF φ (y.seq (a + i)))) p ≤ Real.rpow S p := by
        rw [hSp]; exact single_le_finSum m (fun j => Real.rpow (Real.abs (evalF φ (y.seq (a + j)))) p) (fun j => Real.rpow_nonneg _ _) hi
      have h2 := Real.rpow_mono (Real.rpow_nonneg _ _) h1 (Real.div_pos Real.zero_lt_one hp0).1
      rw [Real.rpow_rpow (Real.abs_nonneg _), Real.mul_div_cancel (Ne.symm hp0.2),
          Real.rpow_one_right (Real.abs_nonneg _),
          Real.rpow_rpow hSpos.1, Real.mul_div_cancel (Ne.symm hp0.2),
          Real.rpow_one_right hSpos.1] at h2
      exact h2
    -- Apply 1/2-net
    let ⟨ℓ, hℓ_lt, happrox⟩ := exists_grid_approx p hp m hm z hz_norm
    -- S - φ(Θ(y)(ℓ)) = ∑ (z i - w i) φ(y_{a+i}) ≤ (1/2) * S
    have hdiff : S - evalF φ (blockGridMap X p a m y ℓ) ≤ (1 / 2) * S := by
      rw [evalF_blockGridMap]
      have hsub : S - finSum m (fun i => gridVec p m ℓ i * evalF φ (y.seq (a + i))) =
                  finSum m (fun i => (z i - gridVec p m ℓ i) * evalF φ (y.seq (a + i))) := by
        rw [← hz_dual]
        have h1 := finSum_sub_r m (fun i => z i * evalF φ (y.seq (a + i)))
                                  (fun i => gridVec p m ℓ i * evalF φ (y.seq (a + i)))
        rw [← h1]; exact finSum_congr fun i _ => by grind
      rw [hsub]
      have hle1 : finSum m (fun i => (z i - gridVec p m ℓ i) * evalF φ (y.seq (a + i))) ≤
                  finSum m (fun i => Real.abs (z i - gridVec p m ℓ i) * S) :=
        finSum_le_finSum m fun i hi => by
          have ha := Real.le_abs_self ((z i - gridVec p m ℓ i) * evalF φ (y.seq (a + i)))
          rw [Real.abs_mul] at ha
          exact Real.le_trans ha (Real.mul_le_mul_of_nonneg_left (hcoord_le i hi) (Real.abs_nonneg _))
      have hpull : finSum m (fun i => Real.abs (z i - gridVec p m ℓ i) * S) =
                   S * finSum m (fun i => Real.abs (z i - gridVec p m ℓ i)) := by
        rw [finSum_mul_left_r]; exact finSum_congr fun i _ => Real.mul_comm _ _
      rw [hpull] at hle1
      have hle2 := Real.mul_le_mul_of_nonneg_left happrox hSnn
      rw [Real.mul_comm S (1 / 2)] at hle2
      exact Real.le_trans hle1 hle2
    -- φ(Θ(y)(ℓ)) ≤ ‖Θ(y)(ℓ)‖ ≤ finMax
    have hφ_le : evalF φ (blockGridMap X p a m y ℓ) ≤
                 finMax L (fun k => X.norm (blockGridMap X p a m y k)) := by
      have h1 : Real.abs (evalF φ (blockGridMap X p a m y ℓ)) ≤
                φ.opNorm * X.norm (blockGridMap X p a m y ℓ) := φ.norm_apply_le _
      have h2 := Real.mul_le_mul_of_nonneg_right hφ (X.norm_nonneg (blockGridMap X p a m y ℓ))
      rw [Real.one_mul] at h2
      have h3 := Real.le_trans (Real.le_abs_self _) (Real.le_trans h1 h2)
      exact Real.le_trans h3 (le_finMax L (fun k => X.norm (blockGridMap X p a m y k)) ℓ hℓ_lt)
    have h2half : (2 : Real) * ((1 / 2) * S) = S := by
      rw [← Real.mul_assoc, Real.mul_div_cancel (by grind), Real.one_mul]
    grind

-- ============================================================================
-- SECTION 6B.3: FINITE-BLOCK REPRESENTATION VIA HAHN-BANACH
-- ============================================================================

/-- Pointwise vector space on Nat → X.carrier. -/
@[instance_reducible]
def SeqVecSpace (X : BanachSpace) : RealVecSpace (Nat → X.carrier) where
  zero := fun _ => X.vec.zero
  add := fun u v k => X.vec.add (u k) (v k)
  neg := fun u k => X.vec.neg (u k)
  smul := fun c u k => X.vec.smul c (u k)
  add_assoc := fun u v w => funext fun k => RealVecSpace.add_assoc (u k) (v k) (w k)
  zero_add := fun u => funext fun k => RealVecSpace.zero_add (u k)
  add_comm := fun u v => funext fun k => RealVecSpace.add_comm (u k) (v k)
  neg_add_cancel := fun u => funext fun k => RealVecSpace.neg_add_cancel (u k)
  one_smul := fun u => funext fun k => RealVecSpace.one_smul (u k)
  mul_smul := fun a b u => funext fun k => RealVecSpace.mul_smul a b (u k)
  smul_add := fun a u v => funext fun k => RealVecSpace.smul_add a (u k) (v k)
  add_smul := fun a b u => funext fun k => RealVecSpace.add_smul a b (u k)

/-- Seminorm q(v) = M * finMax L (fun ℓ => X.norm (v ℓ)) on Nat → X.carrier. -/
noncomputable def finMaxSeminorm (X : BanachSpace) (L : Nat) (M : Real) (hM : 0 ≤ M) :
    @Seminorm (Nat → X.carrier) (SeqVecSpace X) :=
  @Seminorm.mk (Nat → X.carrier) (SeqVecSpace X)
    (fun v => M * finMax L (fun ℓ => X.norm (v ℓ)))
    (fun v => Real.mul_nonneg hM (finMax_nonneg L _))
    (fun u v => by
      have h1 : finMax L (fun ℓ => X.norm (X.vec.add (u ℓ) (v ℓ))) ≤
                finMax L (fun ℓ => X.norm (u ℓ)) + finMax L (fun ℓ => X.norm (v ℓ)) :=
        finMax_le L _ _ (by have := finMax_nonneg L (fun ℓ => X.norm (u ℓ)); have := finMax_nonneg L (fun ℓ => X.norm (v ℓ)); grind) fun ℓ hℓ => by
          have ha := X.norm_add_le (u ℓ) (v ℓ)
          have hb := le_finMax L (fun k => X.norm (u k)) ℓ hℓ
          have hc := le_finMax L (fun k => X.norm (v k)) ℓ hℓ
          grind
      have h2 := Real.mul_le_mul_of_nonneg_left h1 hM
      change M * finMax L (fun ℓ => X.norm (X.vec.add (u ℓ) (v ℓ))) ≤ _
      grind)
    (fun c v => by
      have h1 : (fun ℓ => X.norm (X.vec.smul c (v ℓ))) = (fun ℓ => Real.abs c * X.norm (v ℓ)) :=
        funext fun ℓ => X.norm_smul c (v ℓ)
      change M * finMax L (fun ℓ => X.norm (X.vec.smul c (v ℓ))) = _
      rw [h1, finMax_smul L (Real.abs c) (Real.abs_nonneg c)]
      grind)

/-- Single-coordinate vector in Nat → X.carrier. -/
def seqSingle (X : BanachSpace) (ℓ : Nat) (x : X.carrier) : Nat → X.carrier :=
  fun k => if k = ℓ then x else X.vec.zero

/-- Sum of seqSingle over 0 ≤ ℓ < L. -/
def seqTruncSum (X : BanachSpace) : Nat → (Nat → X.carrier) → (Nat → X.carrier)
  | 0, _ => fun _ => X.vec.zero
  | n + 1, v => fun k => X.vec.add (seqTruncSum X n v k) (seqSingle X n (v n) k)

theorem seqTruncSum_eq (X : BanachSpace) (L : Nat) (v : Nat → X.carrier) (k : Nat) :
    seqTruncSum X L v k = if k < L then v k else X.vec.zero := by
  induction L with
  | zero =>
    unfold seqTruncSum
    have hnot : ¬(k < 0) := by omega
    rw [if_neg hnot]
  | succ n ih =>
    unfold seqTruncSum seqSingle
    rw [ih]
    by_cases hkn : k < n
    · have hne : k ≠ n := by omega
      have hlt : k < n + 1 := by omega
      rw [if_pos hkn, if_neg hne, if_pos hlt, RealVecSpace.add_zero]
    · by_cases hkeq : k = n
      · subst hkeq
        have hlt : k < k + 1 := by omega
        rw [if_neg hkn, if_pos rfl, if_pos hlt, RealVecSpace.zero_add]
      · have hnot : ¬(k < n + 1) := by omega
        rw [if_neg hkn, if_neg hkeq, if_neg hnot, RealVecSpace.add_zero]

/-- SUB-LEMMA 6.4 (Finite-Block Representation):
    Any linear F : ℓ_p^u(X) → R with |F (block a b y)| ≤ M * weakLpNorm (block a b y)
    on a block [a, b) (a < b, m = b - a, L = (4m+1)^m) is represented by functionals
    w*_0, ..., w*_{L-1} ∈ X* with ∑_{ℓ < L} ‖w*_ℓ‖ ≤ 2 * M and
    F (block a b y) = ∑_{ℓ < L} ∑_{i < m} gridVec p m ℓ i * w*_ℓ(y_{a+i}). -/
theorem finite_block_rep {X : BanachSpace} {p : Real} (hp : 1 < p)
    (F : LpWeakNull X p → Real)
    (hF_add : ∀ y1 y2, F (LpWeakNull.add hp y1 y2) = F y1 + F y2)
    (hF_smul : ∀ c y, F (LpWeakNull.smul hp c y) = c * F y)
    (a b : Nat) (hab : a < b) (M : Real) (hM : 0 ≤ M)
    (hbound : ∀ y, Real.abs (F (LpWeakNull.block hp a b y)) ≤ M * weakLpNorm (LpWeakNull.block hp a b y)) :
    ∃ (w : Nat → BoundedLinearMap X RealBanach),
      finSum ((4 * (b - a) + 1) ^ (b - a)) (fun ℓ => (w ℓ).opNorm) ≤ 2 * M ∧
      ∀ y : LpWeakNull X p,
        F (LpWeakNull.block hp a b y) =
        finSum ((4 * (b - a) + 1) ^ (b - a)) (fun ℓ =>
          finSum (b - a) (fun i => gridVec p (b - a) ℓ i * evalF (w ℓ) (y.seq (a + i)))) := by
  let m := b - a
  let L := (4 * m + 1) ^ m
  have h2M : 0 ≤ 2 * M := by grind
  let q := finMaxSeminorm X L (2 * M) h2M
  -- Θ(y) : Nat → X.carrier
  let Θ (y : LpWeakNull X p) : Nat → X.carrier := blockGridMap X p a m y
  have hΘ_add : ∀ y1 y2 ℓ, Θ (LpWeakNull.add hp y1 y2) ℓ = X.vec.add (Θ y1 ℓ) (Θ y2 ℓ) := fun y1 y2 ℓ => by
    unfold Θ blockGridMap
    have haux : ∀ (k : Nat) (g1 g2 : Nat → X.carrier),
        finSumV X k (fun i => X.vec.add (g1 i) (g2 i)) = X.vec.add (finSumV X k g1) (finSumV X k g2) := by
      intro k g1 g2
      induction k with
      | zero => unfold finSumV; rw [RealVecSpace.add_zero]
      | succ k ih =>
        unfold finSumV; rw [ih]
        rw [RealVecSpace.add_assoc, ← RealVecSpace.add_assoc (finSumV X k g2),
            RealVecSpace.add_comm (finSumV X k g2) (g1 k),
            RealVecSpace.add_assoc (g1 k), ← RealVecSpace.add_assoc]
    have hcongr : ∀ (k : Nat) (f1 f2 : Nat → X.carrier), (∀ i, i < k → f1 i = f2 i) →
        finSumV X k f1 = finSumV X k f2 := by
      intro k f1 f2 hf
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold finSumV
        rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k)]
    rw [← haux]
    exact hcongr m _ _ fun i _ => by
      change X.vec.smul (gridVec p m ℓ i) (X.vec.add (y1.seq (a + i)) (y2.seq (a + i))) = _
      exact RealVecSpace.smul_add _ _ _
  have hΘ_smul : ∀ c y ℓ, Θ (LpWeakNull.smul hp c y) ℓ = X.vec.smul c (Θ y ℓ) := fun c y ℓ => by
    unfold Θ blockGridMap
    have haux : ∀ (k : Nat) (g : Nat → X.carrier),
        finSumV X k (fun i => X.vec.smul c (g i)) = X.vec.smul c (finSumV X k g) := by
      intro k g
      induction k with
      | zero => unfold finSumV; exact (RealVecSpace.smul_zero c).symm
      | succ k ih => unfold finSumV; rw [ih, RealVecSpace.smul_add]
    have hcongr : ∀ (k : Nat) (f1 f2 : Nat → X.carrier), (∀ i, i < k → f1 i = f2 i) →
        finSumV X k f1 = finSumV X k f2 := by
      intro k f1 f2 hf
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold finSumV
        rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf k (Nat.lt_succ_self k)]
    rw [← haux]
    exact hcongr m _ _ fun i _ => by
      change X.vec.smul (gridVec p m ℓ i) (X.vec.smul c (y.seq (a + i))) = _
      rw [← RealVecSpace.mul_smul, Real.mul_comm, RealVecSpace.mul_smul]
  have hΘ_zero : ∀ ℓ, Θ (LpWeakNull.zero X p) ℓ = X.vec.zero := fun ℓ => by
    have h := hΘ_smul 0 (LpWeakNull.zero X p) ℓ
    have hz : LpWeakNull.smul hp 0 (LpWeakNull.zero X p) = LpWeakNull.zero X p :=
      LpWeakNull.ext fun n => by change X.vec.smul 0 X.vec.zero = X.vec.zero; exact RealVecSpace.zero_smul _
    rw [hz, RealVecSpace.zero_smul] at h; exact h
  -- Subspace W = image of Θ (up to agreement on ℓ < L)
  let W : @Subspace (Nat → X.carrier) (SeqVecSpace X) :=
    @Subspace.mk (Nat → X.carrier) (SeqVecSpace X)
      (fun v => ∃ y : LpWeakNull X p, ∀ ℓ, ℓ < L → v ℓ = Θ y ℓ)
      ⟨LpWeakNull.zero X p, fun ℓ _ => (hΘ_zero ℓ).symm⟩
      (fun {u v} ⟨y1, hy1⟩ ⟨y2, hy2⟩ =>
        ⟨LpWeakNull.add hp y1 y2, fun ℓ hℓ => by
          change X.vec.add (u ℓ) (v ℓ) = _
          rw [hy1 ℓ hℓ, hy2 ℓ hℓ, hΘ_add]⟩)
      (fun c {v} ⟨y, hy⟩ =>
        ⟨LpWeakNull.smul hp c y, fun ℓ hℓ => by
          change X.vec.smul c (v ℓ) = _
          rw [hy ℓ hℓ, hΘ_smul]⟩)
  -- Key bound: |F (block a b y)| ≤ 2 * M * finMax L (fun ℓ => ‖Θ y ℓ‖)
  have hdom_Θ : ∀ y : LpWeakNull X p,
      Real.abs (F (LpWeakNull.block hp a b y)) ≤ 2 * M * finMax L (fun ℓ => X.norm (Θ y ℓ)) := fun y => by
    have h1 := hbound y
    have h2 := half_weakLpNorm_block_le_max_grid hp a b hab y
    have h3 : weakLpNorm (LpWeakNull.block hp a b y) ≤ 2 * finMax L (fun ℓ => X.norm (Θ y ℓ)) := by
      have hm := Real.mul_le_mul_of_nonneg_left h2 (by grind : (0 : Real) ≤ 2)
      rw [← Real.mul_assoc, Real.mul_div_cancel (by grind), Real.one_mul] at hm; exact hm
    have h4 := Real.mul_le_mul_of_nonneg_left h3 hM
    have h5 : M * (2 * finMax L (fun ℓ => X.norm (Θ y ℓ))) = 2 * M * finMax L (fun ℓ => X.norm (Θ y ℓ)) := by grind
    rw [h5] at h4; exact Real.le_trans h1 h4
  -- Uniqueness of F (block a b y) on W
  have huniq : ∀ y1 y2 : LpWeakNull X p, (∀ ℓ, ℓ < L → Θ y1 ℓ = Θ y2 ℓ) →
      F (LpWeakNull.block hp a b y1) = F (LpWeakNull.block hp a b y2) := by
    intro y1 y2 heq
    let yd := LpWeakNull.add hp y1 (LpWeakNull.smul hp (-1) y2)
    have hdiff_F : F (LpWeakNull.block hp a b yd) =
                   F (LpWeakNull.block hp a b y1) - F (LpWeakNull.block hp a b y2) := by
      have hbl : LpWeakNull.block hp a b yd =
                 LpWeakNull.add hp (LpWeakNull.block hp a b y1) (LpWeakNull.smul hp (-1) (LpWeakNull.block hp a b y2)) :=
        LpWeakNull.ext fun n => by
          change (if a ≤ n ∧ n < b then X.vec.add (y1.seq n) (X.vec.smul (-1) (y2.seq n)) else X.vec.zero) =
                 X.vec.add (if a ≤ n ∧ n < b then y1.seq n else X.vec.zero)
                           (X.vec.smul (-1) (if a ≤ n ∧ n < b then y2.seq n else X.vec.zero))
          split
          · rfl
          · rw [RealVecSpace.smul_zero, RealVecSpace.add_zero]
      rw [hbl, hF_add, hF_smul]; grind
    have hΘ_zero_d : ∀ ℓ, ℓ < L → X.norm (Θ yd ℓ) = 0 := fun ℓ hℓ => by
      rw [hΘ_add, hΘ_smul, ← heq ℓ hℓ, RealVecSpace.neg_one_smul, RealVecSpace.add_neg_cancel, X.norm_zero]
    have hmax0 : finMax L (fun ℓ => X.norm (Θ yd ℓ)) = 0 :=
      Real.le_antisymm (finMax_le L _ 0 (Real.le_refl 0) fun ℓ hℓ => by rw [hΘ_zero_d ℓ hℓ]; exact Real.le_refl 0)
        (finMax_nonneg L _)
    have hd := hdom_Θ yd
    rw [hmax0, Real.mul_zero, hdiff_F] at hd
    have hz : Real.abs (F (LpWeakNull.block hp a b y1) - F (LpWeakNull.block hp a b y2)) = 0 :=
      Real.le_antisymm hd (Real.abs_nonneg _)
    have hsub0 := Real.abs_eq_zero.mp hz
    grind
  -- Linear functional g0 on W
  let g0 (v : Nat → X.carrier) : Real :=
    @dite _ (@Subspace.mem _ (SeqVecSpace X) W v) (Classical.propDecidable _)
      (fun h => F (LpWeakNull.block hp a b (Classical.choose h))) (fun _ => 0)
  have hg0_eq : ∀ y : LpWeakNull X p, ∀ v : Nat → X.carrier, (∀ ℓ, ℓ < L → v ℓ = Θ y ℓ) →
      g0 v = F (LpWeakNull.block hp a b y) := by
    intro y v hv
    have hmem : @Subspace.mem _ (SeqVecSpace X) W v := ⟨y, hv⟩
    unfold g0; split
    · rename_i hm
      exact huniq (Classical.choose hm) y fun ℓ hℓ => Eq.trans (Classical.choose_spec hm ℓ hℓ).symm (hv ℓ hℓ)
    · exact absurd hmem ‹_›
  -- Apply Hahn-Banach to extend g0 to G : (Nat → X.carrier) → Real
  have hhb := @hahn_banach (Nat → X.carrier) (SeqVecSpace X) q W g0
    (fun {v1 v2} hv1 hv2 => by
      rcases hv1 with ⟨y1, hy1⟩
      rcases hv2 with ⟨y2, hy2⟩
      rw [hg0_eq y1 v1 hy1, hg0_eq y2 v2 hy2]
      have hcomb : ∀ ℓ, ℓ < L → X.vec.add (v1 ℓ) (v2 ℓ) = Θ (LpWeakNull.add hp y1 y2) ℓ := fun ℓ hℓ => by
        rw [hy1 ℓ hℓ, hy2 ℓ hℓ, hΘ_add]
      change g0 (fun k => X.vec.add (v1 k) (v2 k)) = _
      rw [hg0_eq (LpWeakNull.add hp y1 y2) _ hcomb]
      have hbl : LpWeakNull.block hp a b (LpWeakNull.add hp y1 y2) =
                 LpWeakNull.add hp (LpWeakNull.block hp a b y1) (LpWeakNull.block hp a b y2) :=
        LpWeakNull.ext fun n => by
          change (if a ≤ n ∧ n < b then X.vec.add (y1.seq n) (y2.seq n) else X.vec.zero) =
                 X.vec.add (if a ≤ n ∧ n < b then y1.seq n else X.vec.zero)
                           (if a ≤ n ∧ n < b then y2.seq n else X.vec.zero)
          split
          · rfl
          · rw [RealVecSpace.add_zero]
      rw [hbl, hF_add])
    (fun c {v} hv => by
      rcases hv with ⟨y, hy⟩
      rw [hg0_eq y v hy]
      have hcomb : ∀ ℓ, ℓ < L → X.vec.smul c (v ℓ) = Θ (LpWeakNull.smul hp c y) ℓ := fun ℓ hℓ => by
        rw [hy ℓ hℓ, hΘ_smul]
      change g0 (fun k => X.vec.smul c (v k)) = _
      rw [hg0_eq (LpWeakNull.smul hp c y) _ hcomb]
      have hbl : LpWeakNull.block hp a b (LpWeakNull.smul hp c y) =
                 LpWeakNull.smul hp c (LpWeakNull.block hp a b y) :=
        LpWeakNull.ext fun n => by
          change (if a ≤ n ∧ n < b then X.vec.smul c (y.seq n) else X.vec.zero) =
                 X.vec.smul c (if a ≤ n ∧ n < b then y.seq n else X.vec.zero)
          split
          · rfl
          · exact (RealVecSpace.smul_zero c).symm
      rw [hbl, hF_smul])
    (fun {v} hv => by
      rcases hv with ⟨y, hy⟩
      rw [hg0_eq y v hy]
      have hmax_eq : finMax L (fun ℓ => X.norm (Θ y ℓ)) = finMax L (fun ℓ => X.norm (v ℓ)) := by
        refine Real.le_antisymm
          (finMax_le L _ _ (finMax_nonneg L _) fun ℓ hℓ => by rw [← hy ℓ hℓ]; exact le_finMax L _ ℓ hℓ)
          (finMax_le L _ _ (finMax_nonneg L _) fun ℓ hℓ => by rw [hy ℓ hℓ]; exact le_finMax L _ ℓ hℓ)
      change F (LpWeakNull.block hp a b y) ≤ 2 * M * finMax L (fun ℓ => X.norm (v ℓ))
      rw [← hmax_eq]
      exact Real.le_trans (Real.le_abs_self _) (hdom_Θ y))
  rcases hhb with ⟨G, hG_add, hG_smul, hG_ext, hG_dom⟩
  have hG_abs : ∀ v : Nat → X.carrier, Real.abs (G v) ≤ 2 * M * finMax L (fun ℓ => X.norm (v ℓ)) := hG_dom
  -- Define coordinate functionals w ℓ ∈ X*
  let w (ℓ : Nat) : BoundedLinearMap X RealBanach := {
    toFun := fun x => G (seqSingle X ℓ x)
    map_add := fun x1 x2 => by
      have heq : seqSingle X ℓ (X.vec.add x1 x2) =
                 (SeqVecSpace X).add (seqSingle X ℓ x1) (seqSingle X ℓ x2) :=
        funext fun k => by
          unfold seqSingle; change (if k = ℓ then X.vec.add x1 x2 else X.vec.zero) =
                                    X.vec.add (if k = ℓ then x1 else X.vec.zero) (if k = ℓ then x2 else X.vec.zero)
          split
          · rfl
          · exact (RealVecSpace.add_zero X.vec.zero).symm
      change G (seqSingle X ℓ (X.vec.add x1 x2)) = G (seqSingle X ℓ x1) + G (seqSingle X ℓ x2)
      rw [heq]; exact hG_add _ _
    map_smul := fun c x => by
      have heq : seqSingle X ℓ (X.vec.smul c x) = (SeqVecSpace X).smul c (seqSingle X ℓ x) :=
        funext fun k => by
          unfold seqSingle; change (if k = ℓ then X.vec.smul c x else X.vec.zero) =
                                    X.vec.smul c (if k = ℓ then x else X.vec.zero)
          split
          · rfl
          · exact (RealVecSpace.smul_zero c).symm
      change G (seqSingle X ℓ (X.vec.smul c x)) = c * G (seqSingle X ℓ x)
      rw [heq]; exact hG_smul c _
    bdd := ⟨2 * M, h2M, fun x => by
      change Real.abs (G (seqSingle X ℓ x)) ≤ 2 * M * X.norm x
      have h1 := hG_abs (seqSingle X ℓ x)
      have h2 : finMax L (fun k => X.norm (seqSingle X ℓ x k)) ≤ X.norm x :=
        finMax_le L _ (X.norm x) (X.norm_nonneg x) fun k _ => by
          unfold seqSingle; split
          · exact Real.le_refl _
          · rw [X.norm_zero]; exact X.norm_nonneg x
      exact Real.le_trans h1 (Real.mul_le_mul_of_nonneg_left h2 h2M)⟩
  }
  -- Helper: G (seqTruncSum X k v) = finSum k (fun ℓ => evalF (w ℓ) (v ℓ))
  have hG_trunc : ∀ (k : Nat) (v : Nat → X.carrier),
      G (seqTruncSum X k v) = finSum k (fun ℓ => evalF (w ℓ) (v ℓ)) := by
    intro k v
    induction k with
    | zero =>
      unfold seqTruncSum finSum
      have hz : G (fun _ => X.vec.zero) = 0 := by
        have h := hG_smul 0 (fun _ => X.vec.zero)
        have h0 : (SeqVecSpace X).smul 0 (fun _ => X.vec.zero) = (fun _ => X.vec.zero) :=
          funext fun _ => RealVecSpace.zero_smul _
        rw [h0, Real.zero_mul] at h; exact h
      exact hz
    | succ k ih =>
      unfold seqTruncSum finSum
      have hadd := hG_add (seqTruncSum X k v) (seqSingle X k (v k))
      change G ((SeqVecSpace X).add (seqTruncSum X k v) (seqSingle X k (v k))) = _
      rw [hadd, ih]; rfl
  -- Helper: G v = G (seqTruncSum X L v) for any v (since v - seqTruncSum X L v = 0 on ℓ < L)
  have hG_eq_trunc : ∀ v : Nat → X.carrier, G v = G (seqTruncSum X L v) := fun v => by
    let vd : Nat → X.carrier := fun k => X.vec.add (v k) (X.vec.smul (-1) (seqTruncSum X L v k))
    have hvd_eq : G vd = G v - G (seqTruncSum X L v) := by
      have h1 : vd = (SeqVecSpace X).add v ((SeqVecSpace X).smul (-1) (seqTruncSum X L v)) := rfl
      rw [h1, hG_add, hG_smul]; grind
    have hvd_zero : ∀ ℓ, ℓ < L → X.norm (vd ℓ) = 0 := fun ℓ hℓ => by
      change X.norm (X.vec.add (v ℓ) (X.vec.smul (-1) (seqTruncSum X L v ℓ))) = 0
      rw [seqTruncSum_eq, if_pos hℓ, RealVecSpace.neg_one_smul, RealVecSpace.add_neg_cancel, X.norm_zero]
    have hmax0 : finMax L (fun ℓ => X.norm (vd ℓ)) = 0 :=
      Real.le_antisymm (finMax_le L _ 0 (Real.le_refl 0) fun ℓ hℓ => by rw [hvd_zero ℓ hℓ]; exact Real.le_refl 0)
        (finMax_nonneg L _)
    have habs := hG_abs vd
    rw [hmax0, Real.mul_zero, hvd_eq] at habs
    have hz := Real.abs_eq_zero.mp (Real.le_antisymm habs (Real.abs_nonneg _))
    grind
  refine ⟨w, ?_, ?_⟩
  · -- Part 1: ∑_{ℓ < L} ‖w ℓ‖ ≤ 2 * M
    -- By contradiction: if ∑ ‖w ℓ‖ > 2 * M, let δ = (∑ ‖w ℓ‖ - 2 * M) / (2 * L) > 0
    exact Classical.byContradiction fun hnot => by
      have hgt : 2 * M < finSum L (fun ℓ => (w ℓ).opNorm) := by grind
      have hLpos_nat : 0 < L := Nat.pow_pos (by omega)
      have hLpos : 0 < (L : Real) := natCast_pos_r hLpos_nat
      let δ := (finSum L (fun ℓ => (w ℓ).opNorm) - 2 * M) / (2 * (L : Real))
      have hδ : 0 < δ := Real.div_pos (by grind) (by grind)
      -- For each ℓ < L, pick x ℓ with ‖x ℓ‖ ≤ 1 and evalF (w ℓ) (x ℓ) ≥ ‖w ℓ‖ - δ
      have hpick : ∀ ℓ, ∃ x : X.carrier, X.norm x ≤ 1 ∧ (w ℓ).opNorm - δ ≤ evalF (w ℓ) x := by
        intro ℓ
        by_cases hn0 : (w ℓ).opNorm ≤ δ
        · refine ⟨X.vec.zero, by rw [X.norm_zero]; exact Real.zero_lt_one.1, ?_⟩
          unfold evalF; rw [(w ℓ).map_zero]; change _ ≤ (0 : Real); grind
        · -- Since opNorm > opNorm - δ, by definition of opNorm_le there is z with ‖w ℓ z‖ > (opNorm - δ) * ‖z‖
          have hex : ∃ z : X.carrier, ((w ℓ).opNorm - δ) * X.norm z < Real.abs (evalF (w ℓ) z) :=
            Classical.byContradiction fun h => by
              have hle : (w ℓ).opNorm ≤ (w ℓ).opNorm - δ :=
                BoundedLinearMap.opNorm_le (w ℓ) (by grind) fun z => by
                  change Real.abs (evalF (w ℓ) z) ≤ ((w ℓ).opNorm - δ) * X.norm z
                  exact Classical.byContradiction fun hgt2 => h ⟨z, by grind⟩
              grind
          rcases hex with ⟨z, hz⟩
          have hz_pos : 0 < X.norm z := by
            by_cases hz0 : X.norm z = 0
            · have hzvec : z = X.vec.zero := (X.norm_eq_zero z).mp hz0
              rw [hzvec, X.norm_zero, Real.mul_zero] at hz
              unfold evalF at hz; rw [(w ℓ).map_zero] at hz
              change 0 < Real.abs 0 at hz; rw [Real.abs_zero] at hz; grind
            · exact ⟨X.norm_nonneg z, fun h => hz0 h.symm⟩
          -- Normalize u = (sgn / ‖z‖) • z so ‖u‖ = 1 and evalF (w ℓ) u = |evalF (w ℓ) z| / ‖z‖
          let s : Real := @ite _ (0 ≤ evalF (w ℓ) z) (Classical.propDecidable _) 1 (-1)
          let x := X.vec.smul (s * Real.inv (X.norm z)) z
          refine ⟨x, ?_, ?_⟩
          · rw [X.norm_smul, Real.abs_mul]
            have hs_abs : Real.abs s = 1 := by
              unfold s; split
              · exact Real.abs_of_nonneg Real.zero_lt_one.1
              · rw [Real.abs_neg]; exact Real.abs_of_nonneg Real.zero_lt_one.1
            rw [hs_abs, Real.one_mul, Real.abs_of_nonneg (Real.inv_pos hz_pos).1,
                Real.inv_mul_cancel (Ne.symm hz_pos.2)]
            exact Real.le_refl 1
          · unfold evalF; rw [(w ℓ).map_smul]
            change (w ℓ).opNorm - δ ≤ (s * Real.inv (X.norm z)) * evalF (w ℓ) z
            have hsmul_abs : s * evalF (w ℓ) z = Real.abs (evalF (w ℓ) z) := by
              unfold s; split
              · rename_i hnn; rw [Real.one_mul, Real.abs_of_nonneg hnn]
              · rename_i hneg; rw [abs_of_neg_r (by grind)]; grind
            have hrew : (s * Real.inv (X.norm z)) * evalF (w ℓ) z =
                        Real.inv (X.norm z) * Real.abs (evalF (w ℓ) z) := by
              rw [← hsmul_abs]; grind
            rw [hrew]
            have h1 := Real.mul_le_mul_of_nonneg_left hz.1 (Real.inv_pos hz_pos).1
            rw [Real.mul_comm (Real.inv (X.norm z)), Real.mul_assoc,
                Real.mul_inv_cancel (Ne.symm hz_pos.2), Real.mul_one] at h1
            exact h1
      let v : Nat → X.carrier := fun ℓ => Classical.choose (hpick ℓ)
      have hv_norm : ∀ ℓ, X.norm (v ℓ) ≤ 1 := fun ℓ => (Classical.choose_spec (hpick ℓ)).1
      have hv_eval : ∀ ℓ, (w ℓ).opNorm - δ ≤ evalF (w ℓ) (v ℓ) := fun ℓ => (Classical.choose_spec (hpick ℓ)).2
      -- ∑ (‖w ℓ‖ - δ) ≤ ∑ w ℓ (v ℓ) = G (seqTruncSum X L v) = G v ≤ 2 * M
      have hsum_le : finSum L (fun ℓ => (w ℓ).opNorm - δ) ≤ G v := by
        rw [hG_eq_trunc v, hG_trunc L v]
        exact finSum_le_finSum L fun ℓ _ => hv_eval ℓ
      have hGv_le : G v ≤ 2 * M := by
        have h1 : G v ≤ 2 * M * finMax L (fun ℓ => X.norm (v ℓ)) :=
          Real.le_trans (Real.le_abs_self (G v)) (hG_abs v)
        have h2 : finMax L (fun ℓ => X.norm (v ℓ)) ≤ 1 :=
          finMax_le L _ 1 Real.zero_lt_one.1 fun ℓ _ => hv_norm ℓ
        have h3 := Real.mul_le_mul_of_nonneg_left h2 h2M
        rw [Real.mul_one] at h3
        exact Real.le_trans h1 h3
      have hsub := finSum_sub_r L (fun ℓ => (w ℓ).opNorm) (fun _ => δ)
      rw [finSum_const] at hsub
      rw [hsub] at hsum_le
      have hLδ : (L : Real) * δ = (finSum L (fun ℓ => (w ℓ).opNorm) - 2 * M) / 2 := by
        unfold δ
        have h1 : (2 * (L : Real)) * ((finSum L (fun ℓ => (w ℓ).opNorm) - 2 * M) / (2 * (L : Real))) =
                  finSum L (fun ℓ => (w ℓ).opNorm) - 2 * M := Real.mul_div_cancel (by grind)
        have h2 : (2 : Real) * ((finSum L (fun ℓ => (w ℓ).opNorm) - 2 * M) / 2) =
                  finSum L (fun ℓ => (w ℓ).opNorm) - 2 * M := Real.mul_div_cancel (by grind)
        grind
      have h2d : (2 : Real) * ((finSum L (fun ℓ => (w ℓ).opNorm) - 2 * M) / 2) =
                 finSum L (fun ℓ => (w ℓ).opNorm) - 2 * M := Real.mul_div_cancel (by grind)
      grind
  · -- Part 2: F (block a b y) = ∑_{ℓ < L} ∑_{i < m} gridVec p m ℓ i * evalF (w ℓ) (y.seq (a + i))
    intro y
    have hmem : @Subspace.mem _ (SeqVecSpace X) W (Θ y) := ⟨y, fun _ _ => rfl⟩
    have h1 : F (LpWeakNull.block hp a b y) = G (Θ y) := by
      rw [← hg0_eq y (Θ y) (fun _ _ => rfl), ← hG_ext (Θ y) hmem]
    rw [h1, hG_eq_trunc (Θ y), hG_trunc L (Θ y)]
    exact finSum_congr fun ℓ _ => evalF_blockGridMap p a m y ℓ (w ℓ)

-- ============================================================================
-- SECTION 6B.4: GLOBAL DECOMPOSITION, RESCALING, AND DUAL p-AP → p-AP
-- ============================================================================

/-- Powers of 1/2: powHalf k = (1/2)^k. -/
noncomputable def powHalf : Nat → Real
  | 0 => 1
  | k + 1 => (1 / 2) * powHalf k

private theorem powHalf_pos (k : Nat) : 0 < powHalf k := by
  induction k with
  | zero => exact Real.zero_lt_one
  | succ k ih =>
    unfold powHalf
    exact Real.mul_pos (Real.div_pos Real.zero_lt_one (by grind)) ih

private theorem finSum_powHalf_eq (K : Nat) : finSum K powHalf = 2 - 2 * powHalf K := by
  induction K with
  | zero => unfold finSum powHalf; grind
  | succ k ih =>
    unfold finSum
    rw [ih]
    have hstep : 2 * powHalf (k + 1) = powHalf k := by
      change 2 * ((1 / 2) * powHalf k) = powHalf k
      rw [← Real.mul_assoc, Real.mul_div_cancel (by grind), Real.one_mul]
    grind

private theorem finSum_powHalf_le (K : Nat) : finSum K powHalf ≤ 2 := by
  rw [finSum_powHalf_eq]
  have hp := powHalf_pos K
  grind

/-- Find the unique block index k ≤ M with B k ≤ n < B (k+1) for strictly increasing B with B 0 = 0. -/
def findBlockUpTo (B : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if B (k + 1) ≤ n then k + 1 else findBlockUpTo B n k

private theorem nat_le_of_strictMono (B : Nat → Nat) (hinc : ∀ k, B k < B (k + 1)) (k : Nat) :
    k ≤ B k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have := hinc k; omega

private theorem strictMono_mono (B : Nat → Nat) (hinc : ∀ k, B k < B (k + 1)) {a b : Nat} (hab : a ≤ b) :
    B a ≤ B b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · have h1 := ih (by omega)
      have h2 := hinc b
      omega

private theorem findBlockUpTo_spec (B : Nat → Nat) (hB0 : B 0 = 0)
    (hinc : ∀ k, B k < B (k + 1)) (n M : Nat) (hM : n < B (M + 1)) :
    B (findBlockUpTo B n M) ≤ n ∧ n < B (findBlockUpTo B n M + 1) := by
  induction M with
  | zero =>
    unfold findBlockUpTo
    rw [hB0]; exact ⟨Nat.zero_le n, hM⟩
  | succ k ih =>
    unfold findBlockUpTo
    split
    · rename_i hle; exact ⟨hle, hM⟩
    · rename_i hnot
      exact ih (by omega)

def blockIdx (B : Nat → Nat) (n : Nat) : Nat :=
  findBlockUpTo B n n

private theorem blockIdx_spec (B : Nat → Nat) (hB0 : B 0 = 0)
    (hinc : ∀ k, B k < B (k + 1)) (n : Nat) :
    B (blockIdx B n) ≤ n ∧ n < B (blockIdx B n + 1) := by
  have hlt : n < B (n + 1) := by have := nat_le_of_strictMono B hinc (n + 1); omega
  exact findBlockUpTo_spec B hB0 hinc n n hlt

private theorem blockIdx_unique (B : Nat → Nat) (hB0 : B 0 = 0)
    (hinc : ∀ k, B k < B (k + 1)) {n k : Nat} (h1 : B k ≤ n) (h2 : n < B (k + 1)) :
    blockIdx B n = k := by
  have hspec := blockIdx_spec B hB0 hinc n
  by_cases hlt : blockIdx B n < k
  · have hm := strictMono_mono B hinc (show blockIdx B n + 1 ≤ k by omega)
    omega
  · by_cases hgt : k < blockIdx B n
    · have hm := strictMono_mono B hinc (show k + 1 ≤ blockIdx B n by omega)
      omega
    · omega

/-- Cumulative offset sum: off L 0 = 0, off L (k + 1) = off L k + L k. -/
def blockOff (L : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => blockOff L k + L k

/-- Finite-support vector series convergence. -/
private theorem hasSumV_of_finite_support (X : BanachSpace) (f : Nat → X.carrier) (N : Nat)
    (hzero : ∀ n, N ≤ n → f n = X.vec.zero) :
    HasSumV X f (finSumV X N f) := by
  have heq : ∀ n, N ≤ n → finSumV X n f = finSumV X N f := by
    intro n hn
    induction n with
    | zero =>
      have hN0 : N = 0 := by omega
      subst hN0; rfl
    | succ k ih =>
      by_cases hk : N ≤ k
      · change X.vec.add (finSumV X k f) (f k) = finSumV X N f
        rw [ih hk, hzero k hk, RealVecSpace.add_zero]
      · have hNk : N = k + 1 := by omega
        subst hNk; rfl
  intro ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [heq n hn]
  have hsub0 : X.sub (finSumV X N f) (finSumV X N f) = X.vec.zero := by
    unfold BanachSpace.sub; exact RealVecSpace.add_neg_cancel _
  rw [hsub0, X.norm_zero]; exact hε.1

/-- Helper: shift-splitting of finSum. -/
private theorem finSum_add_shift (a r : Nat) (f : Nat → Real) :
    finSum (a + r) f = finSum a f + finSum r (fun i => f (a + i)) := by
  induction r with
  | zero => rw [Nat.add_zero]; change finSum a f = finSum a f + 0; rw [Real.add_zero]
  | succ r ih =>
    have hadd : a + (r + 1) = (a + r) + 1 := by omega
    rw [hadd]
    change finSum (a + r) f + f (a + r) = finSum a f + (finSum r (fun i => f (a + i)) + f (a + r))
    rw [ih]; grind

/-- Helper: monotonicity of finSum in length for nonnegative functions. -/
private theorem finSum_mono_len {f : Nat → Real} (hf : ∀ n, 0 ≤ f n) {a b : Nat} (hab : a ≤ b) :
    finSum a f ≤ finSum b f := by
  have heq : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
  rw [heq, finSum_add_shift]
  have hnn := finSum_nonneg (b - a) (fun i _ => hf (a + i))
  grind

/-- Helper: operator norm of scalar multiple. -/
private theorem opNorm_smul_eq {X Y : BanachSpace} (c : Real) (T : BoundedLinearMap X Y) :
    (BoundedLinearMap.smul c T).opNorm = Real.abs c * T.opNorm :=
  (OperatorBanach X Y).norm_smul c T

/-- Helper: x^0 = 1 for x > 0. -/
private theorem rpow_zero_right_r {x : Real} (hx : 0 < x) : Real.rpow x 0 = 1 := by
  unfold Real.rpow
  split
  · rw [Real.zero_mul, Real.exp_zero]
  · exact absurd hx ‹_›

/-- Sum over [0, B K) equals nested sum over blocks k < K and offsets i < B(k+1) - B(k). -/
private theorem finSum_blocks (B : Nat → Nat) (hB0 : B 0 = 0)
    (hinc : ∀ k, B k < B (k + 1)) (f : Nat → Real) (K : Nat) :
    finSum (B K) f = finSum K (fun k => finSum (B (k + 1) - B k) (fun i => f (B k + i))) := by
  induction K with
  | zero => rw [hB0]; rfl
  | succ k ih =>
    have hsplit : B (k + 1) = B k + (B (k + 1) - B k) := by have := hinc k; omega
    have hrhs : finSum (k + 1) (fun k => finSum (B (k + 1) - B k) (fun i => f (B k + i))) =
                finSum k (fun k => finSum (B (k + 1) - B k) (fun i => f (B k + i))) +
                finSum (B (k + 1) - B k) (fun i => f (B k + i)) := rfl
    rw [hrhs, ← ih, ← finSum_add_shift (B k) (B (k + 1) - B k), ← hsplit]

/-- Evaluation functional ev_w : X* → R, ev_w(φ) = φ(w). -/
noncomputable def evalDual (X : BanachSpace) (w : X.carrier) :
    BoundedLinearMap (DualBanach X) RealBanach where
  toFun := fun φ => evalF φ w
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  bdd := ⟨X.norm w, X.norm_nonneg w, fun φ => by
    change Real.abs (evalF φ w) ≤ X.norm w * φ.opNorm
    rw [Real.mul_comm]
    exact φ.norm_apply_le w⟩

/-- Summability of f implies finSum n f → tsum f and |tsum f| ≤ tsum |f|. -/
private theorem hasSum_of_abs_le {f g : Nat → Real} (hg : Summable g)
    (hle : ∀ n, Real.abs (f n) ≤ g n) :
    Summable f ∧ Real.abs (tsum f) ≤ tsum g := by
  have habs_sum : Summable (fun n => Real.abs (f n)) :=
    Summable.of_nonneg_le (fun n => Real.abs_nonneg (f n)) hle hg
  have hf_sum : Summable f := Summable.of_abs_le hle hg
  have h1 : Real.abs (tsum f) ≤ tsum (fun n => Real.abs (f n)) := abs_tsum_le habs_sum
  have h2 : tsum (fun n => Real.abs (f n)) ≤ tsum g := tsum_le_tsum hle habs_sum hg
  exact ⟨hf_sum, Real.le_trans h1 h2⟩

/-- Evaluation of finSumV in DualBanach X at x : X.carrier equals finSum of evaluations. -/
private theorem evalF_finSumV_dual (X : BanachSpace) (L : Nat)
    (f : Nat → BoundedLinearMap X RealBanach) (x : X.carrier) :
    evalF (finSumV (DualBanach X) L f) x = finSum L (fun ℓ => evalF (f ℓ) x) := by
  induction L with
  | zero => rfl
  | succ k ih =>
    have hadd : evalF (finSumV (DualBanach X) (k + 1) f) x =
                evalF (finSumV (DualBanach X) k f) x + evalF (f k) x := rfl
    rw [hadd, ih]; rfl

/-- Evaluation of finSumV in DualBanach X at x : X.carrier (carrier-typed). -/
private theorem evalF_finSumV_dual_carrier (X : BanachSpace) (L : Nat)
    (f : Nat → (DualBanach X).carrier) (x : X.carrier) :
    evalF (evalDual X x) (finSumV (DualBanach X) L f) = finSum L (fun ℓ => evalF (evalDual X x) (f ℓ)) := by
  induction L with
  | zero => rfl
  | succ k ih =>
    have hadd : evalF (evalDual X x) (finSumV (DualBanach X) (k + 1) f) =
                evalF (evalDual X x) (finSumV (DualBanach X) k f) + evalF (evalDual X x) (f k) := rfl
    rw [hadd, ih]; rfl

private theorem neg_one_mul_r (a : Real) : (-1 : Real) * a = -a := by grind

private theorem dual_final_contra {ε C δ A : Real} (hε : 0 < ε) (hC : 0 < C)
    (hA : A ≤ C) (hδ : δ = ε / (2 * C)) (h1 : ε ≤ δ * A) : False := by
  have hδpos : 0 < δ := by rw [hδ]; exact Real.div_pos hε (by grind)
  have h2 := Real.mul_le_mul_of_nonneg_left hA hδpos.1
  have hε_le : ε ≤ δ * C := Real.le_trans h1 h2
  have hδC : δ * C = ε / 2 := by
    rw [hδ]
    have ha : (2 * C) * (ε / (2 * C)) = ε := Real.mul_div_cancel (by grind)
    have hb : (2 : Real) * (ε / 2) = ε := Real.mul_div_cancel (by grind)
    grind
  have h2half : (2 : Real) * (ε / 2) = ε := Real.mul_div_cancel (by grind)
  grind

/-- Tail norm of an ℓ_p(X) sequence goes to 0 in weakLpNorm. -/
private theorem weakLpNorm_tail_tendsTo_zero {X : BanachSpace} {p : Real} (hp : 1 < p)
    (z : Nat → X.carrier) (hz : IsLpSeq X p z) :
    ∀ δ : Real, 0 < δ → ∃ N : Nat, ∀ M : Nat, N ≤ M →
      weakLpNorm (LpWeakNull.add hp (LpWeakNull.ofLpSeq hp z hz)
        (LpWeakNull.smul hp (-1) (LpWeakNull.block hp 0 M (LpWeakNull.ofLpSeq hp z hz)))) ≤ δ := by
  intro δ hδ
  have hp0 : 0 < p := by grind
  have hδp : 0 < Real.rpow δ p := Real.rpow_pos hδ p
  -- Since ∑ ‖z n‖^p converges, ∃ N such that for all M ≥ N, tsum - finSum M ≤ δ^p
  have hhas := Summable.hasSum hz
  let ⟨N, hN⟩ := hhas (Real.rpow δ p) hδp
  refine ⟨N, fun M hM => ?_⟩
  refine weakLpNorm_le hp _ fun φ hφ => ?_
  -- Bound tsum (|φ(tail_M n)|^p) ≤ tsum (‖z n‖^p) - finSum M (‖z n‖^p) ≤ δ^p
  let tailSeq := LpWeakNull.add hp (LpWeakNull.ofLpSeq hp z hz)
    (LpWeakNull.smul hp (-1) (LpWeakNull.block hp 0 M (LpWeakNull.ofLpSeq hp z hz)))
  have htail_zero : ∀ n, n < M → tailSeq.seq n = X.vec.zero := fun n hn => by
    change X.vec.add (z n) (X.vec.smul (-1) (if 0 ≤ n ∧ n < M then z n else X.vec.zero)) = X.vec.zero
    have hin : 0 ≤ n ∧ n < M := ⟨Nat.zero_le n, hn⟩
    split
    · rw [RealVecSpace.neg_one_smul, RealVecSpace.add_neg_cancel]
    · exact absurd hin ‹_›
  have htail_ge : ∀ n, M ≤ n → tailSeq.seq n = z n := fun n hn => by
    change X.vec.add (z n) (X.vec.smul (-1) (if 0 ≤ n ∧ n < M then z n else X.vec.zero)) = z n
    have hnot : ¬(0 ≤ n ∧ n < M) := by omega
    split
    · exact absurd ‹_› hnot
    · rw [RealVecSpace.smul_zero, RealVecSpace.add_zero]
  -- Bound finSum K (|φ(tailSeq n)|^p) ≤ tsum (‖z n‖^p) - finSum M (‖z n‖^p) ≤ δ^p
  have htsum_le : tsum (fun n => Real.rpow (Real.abs (evalF φ (tailSeq.seq n))) p) ≤ Real.rpow δ p := by
    refine tsum_le_of_finSum_le (tailSeq.bdd.choose_spec.2 φ hφ).1 fun K => ?_
    by_cases hKM : K ≤ M
    · have h0 : finSum K (fun n => Real.rpow (Real.abs (evalF φ (tailSeq.seq n))) p) = 0 :=
        Eq.trans (finSum_congr (g := fun _ => 0) fun n hn => by
          rw [htail_zero n (by omega)]; unfold evalF; rw [φ.map_zero]
          change Real.rpow (Real.abs 0) p = 0; rw [Real.abs_zero, Real.rpow_zero_left]) (finSum_zero K)
      rw [h0]; exact hδp.1
    · have hMK : M ≤ K := by omega
      -- finSum K (tail) + finSum M (‖z‖^p) ≤ finSum K (‖z‖^p) ≤ tsum (‖z‖^p)
      have hterm_le : ∀ n, M ≤ n →
          Real.rpow (Real.abs (evalF φ (tailSeq.seq n))) p ≤ Real.rpow (X.norm (z n)) p := fun n hn => by
        rw [htail_ge n hn]
        have h1 : Real.abs (evalF φ (z n)) ≤ φ.opNorm * X.norm (z n) := φ.norm_apply_le (z n)
        have h2 := Real.mul_le_mul_of_nonneg_right hφ (X.norm_nonneg (z n))
        rw [Real.one_mul] at h2
        exact Real.rpow_mono (Real.abs_nonneg _) (Real.le_trans h1 h2) hp0.1
      have hsplit : ∀ r, finSum (M + r) (fun n => Real.rpow (Real.abs (evalF φ (tailSeq.seq n))) p) +
                         finSum M (fun n => Real.rpow (X.norm (z n)) p) ≤
                         finSum (M + r) (fun n => Real.rpow (X.norm (z n)) p) := by
        intro r
        induction r with
        | zero =>
          rw [Nat.add_zero]
          have h0 : finSum M (fun n => Real.rpow (Real.abs (evalF φ (tailSeq.seq n))) p) = 0 :=
            Eq.trans (finSum_congr (g := fun _ => 0) fun n hn => by
              rw [htail_zero n hn]; unfold evalF; rw [φ.map_zero]
              change Real.rpow (Real.abs 0) p = 0; rw [Real.abs_zero, Real.rpow_zero_left]) (finSum_zero M)
          rw [h0, Real.zero_add]; exact Real.le_refl _
        | succ r ih =>
          have hadd : M + (r + 1) = (M + r) + 1 := by omega
          rw [hadd]
          change (finSum (M + r) (fun n => Real.rpow (Real.abs (evalF φ (tailSeq.seq n))) p) +
                  Real.rpow (Real.abs (evalF φ (tailSeq.seq (M + r)))) p) +
                 finSum M (fun n => Real.rpow (X.norm (z n)) p) ≤
                 finSum (M + r) (fun n => Real.rpow (X.norm (z n)) p) + Real.rpow (X.norm (z (M + r))) p
          have ht := hterm_le (M + r) (by omega)
          grind
      have hK_eq : M + (K - M) = K := Nat.add_sub_cancel' hMK
      have h1 := hsplit (K - M)
      rw [hK_eq] at h1
      have h2 := finSum_le_tsum (fun n => Real.rpow_nonneg _ _) hz K
      have h3 : Real.abs (finSum M (fun n => Real.rpow (X.norm (z n)) p) -
                          tsum (fun n => Real.rpow (X.norm (z n)) p)) ≤ Real.rpow δ p := hN M hM
      have h4 := finSum_le_tsum (fun n => Real.rpow_nonneg _ _) hz M
      have h5 : tsum (fun n => Real.rpow (X.norm (z n)) p) -
                finSum M (fun n => Real.rpow (X.norm (z n)) p) ≤ Real.rpow δ p := by
        have hneg : -(finSum M (fun n => Real.rpow (X.norm (z n)) p) -
                      tsum (fun n => Real.rpow (X.norm (z n)) p)) =
                    tsum (fun n => Real.rpow (X.norm (z n)) p) -
                    finSum M (fun n => Real.rpow (X.norm (z n)) p) := by grind
        rw [← hneg]
        exact Real.le_trans (by have := Real.le_abs_self (-(finSum M (fun n => Real.rpow (X.norm (z n)) p) -
          tsum (fun n => Real.rpow (X.norm (z n)) p))); rw [Real.abs_neg] at this; exact this) h3
      grind
  have h1p_nn : 0 ≤ 1 / p := (Real.div_pos Real.zero_lt_one hp0).1
  have hres := Real.rpow_mono (tsum_nonneg (fun n => Real.rpow_nonneg _ _) (tailSeq.bdd.choose_spec.2 φ hφ).1) htsum_le h1p_nn
  rw [Real.rpow_rpow hδ.1, Real.mul_div_cancel (Ne.symm hp0.2), Real.rpow_one_right hδ.1] at hres
  exact hres

set_option maxHeartbeats 800000 in
/-- THEOREM 2 (Choi-Kim 2010, proved completely from scratch):
    For 1 < p < ∞ and any Banach space X, if X* has the p-AP then X has the p-AP. -/
theorem dual_pAP_implies_pAP (p : Real) (hp : 1 < p) (X : BanachSpace)
    (hDual : HasPAP p (DualBanach X)) :
    HasPAP p X := by
  exact Classical.byContradiction fun hnot => by
    have hp0 : 0 < p := by grind
    have hq : 1 < conjExp p := conjExp_gt_one hp
    have hq0 : 0 < conjExp p := by grind
    have h1p_nn : 0 ≤ 1 / p := (Real.div_pos Real.zero_lt_one hp0).1
    have h1q_nn : 0 ≤ 1 / conjExp p := (Real.div_pos Real.zero_lt_one hq0).1
    -- Step 1: Separation functional F on ℓ_p^u(X)
    rcases separation_of_not_pAP hp hnot with
      ⟨x, hx, ε, hε, F, hF_add, hF_smul, hF_dom, hF_fr, hF_x⟩
    -- Step 2: Block partition 0 = B 0 < B 1 < B 2 < ... from Block Cauchy Lemma
    let N_of (k : Nat) : Nat :=
      Classical.choose (block_cauchy_lemma hp F hF_add hF_smul hF_dom (powHalf (k + 1)) (powHalf_pos (k + 1)))
    have hN_spec : ∀ k a b, N_of k ≤ a → a ≤ b → ∀ y : LpWeakNull X p,
        Real.abs (F (LpWeakNull.block hp a b y)) ≤ powHalf (k + 1) * weakLpNorm (LpWeakNull.block hp a b y) :=
      fun k => Classical.choose_spec
        (block_cauchy_lemma hp F hF_add hF_smul hF_dom (powHalf (k + 1)) (powHalf_pos (k + 1)))
    let B : Nat → Nat := Nat.rec 0 (fun k prev => max (prev + 1) (N_of k))
    have hB0 : B 0 = 0 := rfl
    have hB_inc : ∀ k, B k < B (k + 1) := fun k => by
      change B k < max (B k + 1) (N_of k)
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (B k)) (Nat.le_max_left _ _)
    have hB_ge_N : ∀ k, N_of k ≤ B (k + 1) := fun k => Nat.le_max_right _ _
    have hblk_bound : ∀ k y, Real.abs (F (LpWeakNull.block hp (B k) (B (k + 1)) y)) ≤
        powHalf k * weakLpNorm (LpWeakNull.block hp (B k) (B (k + 1)) y) := by
      intro k y
      cases k with
      | zero =>
        unfold powHalf; rw [Real.one_mul]; exact hF_dom _
      | succ k =>
        exact hN_spec k (B (k + 1)) (B (k + 2)) (hB_ge_N k) (Nat.le_of_lt (hB_inc (k + 1))) y
    -- Step 3: Finite-block representation on each block [B k, B (k + 1))
    let m (k : Nat) : Nat := B (k + 1) - B k
    let L (k : Nat) : Nat := (4 * m k + 1) ^ m k
    have hm_pos : ∀ k, 0 < m k := fun k => by have := hB_inc k; unfold m; omega
    have hL_pos : ∀ k, 0 < L k := fun k => Nat.pow_pos (by omega)
    let w_ex (k : Nat) := finite_block_rep hp F hF_add hF_smul (B k) (B (k + 1)) (hB_inc k)
      (powHalf k) (powHalf_pos k).1 (hblk_bound k)
    let w (k : Nat) : Nat → BoundedLinearMap X RealBanach := Classical.choose (w_ex k)
    have hw_norm : ∀ k, finSum (L k) (fun ℓ => (w k ℓ).opNorm) ≤ 2 * powHalf k :=
      fun k => (Classical.choose_spec (w_ex k)).1
    have hw_rep : ∀ k (y : LpWeakNull X p),
        F (LpWeakNull.block hp (B k) (B (k + 1)) y) =
        finSum (L k) (fun ℓ => finSum (m k) (fun i => gridVec p (m k) ℓ i * evalF (w k ℓ) (y.seq (B k + i)))) :=
      fun k => (Classical.choose_spec (w_ex k)).2
    -- Step 4: Global concatenation of (w k ℓ) into uStar ∈ ℓ_p(X*)
    let off := blockOff L
    have hoff0 : off 0 = 0 := rfl
    have hoff_inc : ∀ k, off k < off (k + 1) := fun k => by
      change off k < off k + L k; have := hL_pos k; omega
    let kb (j : Nat) : Nat := blockIdx off j
    let ℓb (j : Nat) : Nat := j - off (kb j)
    let yStar (j : Nat) : BoundedLinearMap X RealBanach := w (kb j) (ℓb j)
    let uStar (j : Nat) : BoundedLinearMap X RealBanach :=
      @ite _ ((yStar j).opNorm = 0) (Classical.propDecidable _)
        (BoundedLinearMap.zero X RealBanach)
        (BoundedLinearMap.smul (Real.rpow (yStar j).opNorm (1 / p - 1)) (yStar j))
    let aCoeff (j : Nat) : Real := Real.rpow (yStar j).opNorm (1 / conjExp p)
    have huStar_norm_p : ∀ j, Real.rpow (uStar j).opNorm p = (yStar j).opNorm := fun j => by
      unfold uStar; split
      · rename_i hz
        have h0 : (BoundedLinearMap.zero X RealBanach).opNorm = 0 := by
          refine Real.le_antisymm (BoundedLinearMap.opNorm_le _ (Real.le_refl 0) fun z => by
            change Real.abs 0 ≤ 0 * X.norm z; rw [Real.abs_zero, Real.zero_mul]; exact Real.le_refl 0)
            (BoundedLinearMap.zero X RealBanach).opNorm_nonneg
        rw [h0, hz, Real.rpow_zero_left]
      · rename_i hne
        have hpos : 0 < (yStar j).opNorm := ⟨(yStar j).opNorm_nonneg, fun h => hne h.symm⟩
        have hsm : (BoundedLinearMap.smul (Real.rpow (yStar j).opNorm (1 / p - 1)) (yStar j)).opNorm =
                   Real.rpow (yStar j).opNorm (1 / p) := by
          have h1 : (BoundedLinearMap.smul (Real.rpow (yStar j).opNorm (1 / p - 1)) (yStar j)).opNorm =
                    Real.abs (Real.rpow (yStar j).opNorm (1 / p - 1)) * (yStar j).opNorm :=
            opNorm_smul_eq _ _
          rw [h1, Real.abs_of_nonneg (Real.rpow_nonneg _ _)]
          conv => lhs; rhs; rw [← Real.rpow_one_right hpos.1]
          rw [← Real.rpow_add hpos]; congr 1; grind
        rw [hsm, Real.rpow_rpow hpos.1, Real.div_mul_cancel (Ne.symm hp0.2), Real.rpow_one_right hpos.1]
    have ha_u_eq : ∀ j, BoundedLinearMap.smul (aCoeff j) (uStar j) = yStar j := fun j => by
      unfold uStar aCoeff; split
      · rename_i hz
        refine BoundedLinearMap.ext fun z => ?_
        have hzy : evalF (yStar j) z = 0 := by
          have h1 : Real.abs (evalF (yStar j) z) ≤ (yStar j).opNorm * X.norm z := (yStar j).norm_apply_le z
          rw [hz, Real.zero_mul] at h1
          exact Real.abs_eq_zero.mp (Real.le_antisymm h1 (Real.abs_nonneg _))
        change Real.rpow (yStar j).opNorm (1 / conjExp p) * 0 = evalF (yStar j) z
        rw [Real.mul_zero, hzy]
      · rename_i hne
        have hpos : 0 < (yStar j).opNorm := ⟨(yStar j).opNorm_nonneg, fun h => hne h.symm⟩
        refine BoundedLinearMap.ext fun z => ?_
        change Real.rpow (yStar j).opNorm (1 / conjExp p) *
               (Real.rpow (yStar j).opNorm (1 / p - 1) * evalF (yStar j) z) = evalF (yStar j) z
        rw [← Real.mul_assoc, ← Real.rpow_add hpos]
        have hexp : 1 / conjExp p + (1 / p - 1) = 0 := by
          have := conjExp_inv_add hp; grind
        rw [hexp, rpow_zero_right_r hpos, Real.one_mul]
    have hyStar_at : ∀ k ℓ, ℓ < L k → yStar (off k + ℓ) = w k ℓ := fun k ℓ hℓ => by
      have hkb : kb (off k + ℓ) = k :=
        blockIdx_unique off hoff0 hoff_inc (by omega) (show off k + ℓ < off k + L k by omega)
      have hℓb : ℓb (off k + ℓ) = ℓ := by unfold ℓb; rw [hkb]; omega
      unfold yStar; rw [hkb, hℓb]
    -- Show uStar ∈ ℓ_p(X*) with ∑ ‖uStar j‖^p ≤ 4
    have huStar_finSum_le : ∀ N, finSum N (fun j => Real.rpow (uStar j).opNorm p) ≤ 4 := fun N => by
      have hN_le : N ≤ off N := nat_le_of_strictMono off hoff_inc N
      have h1 : finSum N (fun j => Real.rpow (uStar j).opNorm p) ≤
                finSum (off N) (fun j => Real.rpow (uStar j).opNorm p) :=
        finSum_mono_len (fun j => Real.rpow_nonneg _ _) hN_le
      have h2 := finSum_blocks off hoff0 hoff_inc (fun j => Real.rpow (uStar j).opNorm p) N
      have h3 : finSum N (fun k => finSum (off (k + 1) - off k) (fun ℓ => Real.rpow (uStar (off k + ℓ)).opNorm p)) ≤
                finSum N (fun k => 2 * powHalf k) := by
        refine finSum_le_finSum N fun k _ => ?_
        have hsub : off (k + 1) - off k = L k := by change off k + L k - off k = L k; omega
        rw [hsub]
        rw [finSum_congr fun ℓ hℓ => by rw [huStar_norm_p, hyStar_at k ℓ hℓ]]
        exact hw_norm k
      have h4 : finSum N (fun k => 2 * powHalf k) ≤ 4 := by
        rw [← finSum_mul_left_r]
        have := finSum_powHalf_le N; grind
      exact Real.le_trans h1 (by rw [h2]; exact Real.le_trans h3 h4)
    have huStar_lp : IsLpSeq (DualBanach X) p uStar :=
      Summable.of_nonneg_bounded (fun j => Real.rpow_nonneg _ _) ⟨4, huStar_finSum_le⟩
    -- Define K* = p-co(uStar) ⊆ X*
    let KStar : (DualBanach X).carrier → Prop := InPCo (DualBanach X) p uStar
    have hKStar : IsPCompact (DualBanach X) p KStar := ⟨uStar, huStar_lp, fun _ h => h⟩
    -- Step 5: Define v_n* ∈ X* and c_n ≥ 0 for each n ∈ Nat
    let kn (n : Nat) : Nat := blockIdx B n
    let in_ (n : Nat) : Nat := n - B (kn n)
    let vStar (n : Nat) : BoundedLinearMap X RealBanach :=
      finSumV (DualBanach X) (L (kn n))
        (fun ℓ => BoundedLinearMap.smul (gridVec p (m (kn n)) ℓ (in_ n)) (w (kn n) ℓ))
    let cPow (n : Nat) : Real :=
      finSum (L (kn n)) (fun ℓ => Real.rpow (Real.abs (gridVec p (m (kn n)) ℓ (in_ n))) (conjExp p) * (w (kn n) ℓ).opNorm)
    let c (n : Nat) : Real := Real.rpow (cPow n) (1 / conjExp p)
    have hcPow_nn : ∀ n, 0 ≤ cPow n := fun n =>
      finSum_nonneg _ fun ℓ _ => Real.mul_nonneg (Real.rpow_nonneg _ _) (w (kn n) ℓ).opNorm_nonneg
    have hc_nn : ∀ n, 0 ≤ c n := fun n => Real.rpow_nonneg _ _
    have hc_rpow_q : ∀ n, Real.rpow (c n) (conjExp p) = cPow n := fun n => by
      unfold c
      rw [Real.rpow_rpow (hcPow_nn n), Real.div_mul_cancel (Ne.symm hq0.2), Real.rpow_one_right (hcPow_nn n)]
    -- ∑_n c_n^q ≤ 4
    have hc_finSum_le : ∀ N, finSum N (fun n => Real.rpow (c n) (conjExp p)) ≤ 4 := fun N => by
      have hN_le : N ≤ B N := nat_le_of_strictMono B hB_inc N
      have h1 : finSum N (fun n => Real.rpow (c n) (conjExp p)) ≤
                finSum (B N) (fun n => Real.rpow (c n) (conjExp p)) :=
        finSum_mono_len (fun n => Real.rpow_nonneg _ _) hN_le
      have h2 := finSum_blocks B hB0 hB_inc (fun n => Real.rpow (c n) (conjExp p)) N
      have h3 : finSum N (fun k => finSum (B (k + 1) - B k) (fun i => Real.rpow (c (B k + i)) (conjExp p))) ≤
                finSum N (fun k => 2 * powHalf k) := by
        refine finSum_le_finSum N fun k _ => ?_
        have hcongr : finSum (m k) (fun i => Real.rpow (c (B k + i)) (conjExp p)) =
                      finSum (m k) (fun i => finSum (L k) (fun ℓ =>
                        Real.rpow (Real.abs (gridVec p (m k) ℓ i)) (conjExp p) * (w k ℓ).opNorm)) :=
          finSum_congr fun i hi => by
            rw [hc_rpow_q]
            have hkn : kn (B k + i) = k :=
              blockIdx_unique B hB0 hB_inc (by omega) (show B k + i < B (k + 1) by unfold m at hi; omega)
            have hin : in_ (B k + i) = i := by unfold in_; rw [hkn]; omega
            unfold cPow; rw [hkn, hin]
        change finSum (m k) (fun i => Real.rpow (c (B k + i)) (conjExp p)) ≤ 2 * powHalf k
        rw [hcongr, finSum_swap]
        have hle1 : finSum (L k) (fun ℓ => finSum (m k) (fun i =>
                      Real.rpow (Real.abs (gridVec p (m k) ℓ i)) (conjExp p) * (w k ℓ).opNorm)) ≤
                    finSum (L k) (fun ℓ => (w k ℓ).opNorm) := by
          refine finSum_le_finSum (L k) fun ℓ _ => ?_
          have hpull : finSum (m k) (fun i => Real.rpow (Real.abs (gridVec p (m k) ℓ i)) (conjExp p) * (w k ℓ).opNorm) =
                       (w k ℓ).opNorm * finSum (m k) (fun i => Real.rpow (Real.abs (gridVec p (m k) ℓ i)) (conjExp p)) := by
            rw [finSum_mul_left_r]; exact finSum_congr fun i _ => Real.mul_comm _ _
          rw [hpull]
          have hball := gridVec_norm_le_one p hp (m k) ℓ
          have hmul := Real.mul_le_mul_of_nonneg_left hball (w k ℓ).opNorm_nonneg
          rw [Real.mul_one] at hmul; exact hmul
        exact Real.le_trans hle1 (hw_norm k)
      have h4 : finSum N (fun k => 2 * powHalf k) ≤ 4 := by
        rw [← finSum_mul_left_r]
        have := finSum_powHalf_le N; grind
      exact Real.le_trans h1 (by rw [h2]; exact Real.le_trans h3 h4)
    have hc_sum : Summable (fun n => Real.rpow (c n) (conjExp p)) :=
      Summable.of_nonneg_bounded (fun n => Real.rpow_nonneg _ _) ⟨4, hc_finSum_le⟩
    have hc_tsum_le : tsum (fun n => Real.rpow (c n) (conjExp p)) ≤ 4 :=
      tsum_le_of_finSum_le hc_sum hc_finSum_le
    -- Step 6: Key membership lemma: if ∀ w* ∈ K*, ‖S w*‖ ≤ δ, then ‖S (vStar n)‖ ≤ c n * δ
    have hS_vStar_le : ∀ (S : BoundedLinearMap (DualBanach X) (DualBanach X)) (δ : Real),
        0 ≤ δ → (∀ wStar, KStar wStar → (S.toFun wStar).opNorm ≤ δ) →
        ∀ n, (S.toFun (vStar n)).opNorm ≤ c n * δ := by
      intro S δ hδ hS n
      let k := kn n
      let i := in_ n
      by_cases hc0 : c n = 0
      · -- If c n = 0, then cPow n = 0, so every term in vStar n is 0, hence vStar n = 0
        have hcp0 : cPow n = 0 := by rw [← hc_rpow_q n, hc0, Real.rpow_zero_left]
        have hv0 : vStar n = BoundedLinearMap.zero X RealBanach := by
          refine BoundedLinearMap.ext fun z => ?_
          change evalF (vStar n) z = 0
          unfold vStar
          rw [evalF_finSumV_dual]
          rw [finSum_congr (g := fun _ => 0) fun ℓ hℓ => by
            have hterm_le : Real.rpow (Real.abs (gridVec p (m k) ℓ i)) (conjExp p) * (w k ℓ).opNorm ≤ cPow n :=
              single_le_finSum (L k) _ (fun j => Real.mul_nonneg (Real.rpow_nonneg _ _) (w k j).opNorm_nonneg) hℓ
            rw [hcp0] at hterm_le
            have hterm0 : Real.rpow (Real.abs (gridVec p (m k) ℓ i)) (conjExp p) * (w k ℓ).opNorm = 0 :=
              Real.le_antisymm hterm_le (Real.mul_nonneg (Real.rpow_nonneg _ _) (w k ℓ).opNorm_nonneg)
            change gridVec p (m k) ℓ i * evalF (w k ℓ) z = 0
            by_cases hgv0 : gridVec p (m k) ℓ i = 0
            · rw [hgv0, Real.zero_mul]
            · have hgv_pos : 0 < Real.rpow (Real.abs (gridVec p (m k) ℓ i)) (conjExp p) :=
                Real.rpow_pos ⟨Real.abs_nonneg _, fun h => hgv0 (Real.abs_eq_zero.mp h.symm)⟩ (conjExp p)
              have hwn0 : (w k ℓ).opNorm = 0 := by
                have h1 := congrArg (Real.inv (Real.rpow (Real.abs (gridVec p (m k) ℓ i)) (conjExp p)) * ·) hterm0
                rw [← Real.mul_assoc, Real.inv_mul_cancel (Ne.symm hgv_pos.2), Real.one_mul, Real.mul_zero] at h1
                exact h1
              have hwe0 : evalF (w k ℓ) z = 0 := by
                have h1 : Real.abs (evalF (w k ℓ) z) ≤ (w k ℓ).opNorm * X.norm z := (w k ℓ).norm_apply_le z
                rw [hwn0, Real.zero_mul] at h1
                exact Real.abs_eq_zero.mp (Real.le_antisymm h1 (Real.abs_nonneg _))
              rw [hwe0, Real.mul_zero], finSum_zero]
        rw [hv0, hc0, Real.zero_mul]
        have hs0 : S.toFun (BoundedLinearMap.zero X RealBanach) = BoundedLinearMap.zero X RealBanach := S.map_zero
        rw [hs0]
        exact BoundedLinearMap.opNorm_le _ (Real.le_refl 0) fun z => by
          change Real.abs 0 ≤ 0 * X.norm z; rw [Real.abs_zero, Real.zero_mul]; exact Real.le_refl 0
      · -- c n > 0: show w_n* = (c n)^{-1} • vStar n ∈ KStar!
        have hcpos : 0 < c n := ⟨hc_nn n, fun h => hc0 h.symm⟩
        let wNorm : BoundedLinearMap X RealBanach := BoundedLinearMap.smul (Real.inv (c n)) (vStar n)
        have hwNorm_mem : KStar wNorm := by
          let α (j : Nat) : Real :=
            if off k ≤ j ∧ j < off (k + 1) then
              gridVec p (m k) (j - off k) i * aCoeff j * Real.inv (c n)
            else 0
          have hα_zero : ∀ j, off (k + 1) ≤ j → α j = 0 := fun j hj => by
            unfold α; exact ite_eq_right (fun h => by omega)
          have hα_sum : Summable (fun j => Real.rpow (Real.abs (α j)) (conjExp p)) :=
            ⟨_, HasSum.of_finite_support (off (k + 1)) fun j hj => by
              rw [hα_zero j hj, Real.abs_zero, Real.rpow_zero_left]⟩
          have hα_norm : tsum (fun j => Real.rpow (Real.abs (α j)) (conjExp p)) ≤ 1 := by
            have hhas := HasSum.of_finite_support (off (k + 1)) (f := fun j => Real.rpow (Real.abs (α j)) (conjExp p))
              fun j hj => by rw [hα_zero j hj, Real.abs_zero, Real.rpow_zero_left]
            rw [hhas.tsum_eq]
            have hoff_eq : off (k + 1) = off k + L k := rfl
            rw [hoff_eq, finSum_add_shift (off k) (L k)]
            have hzero_lo : finSum (off k) (fun j => Real.rpow (Real.abs (α j)) (conjExp p)) = 0 :=
              Eq.trans (finSum_congr (g := fun _ => 0) fun j hj => by
                have hα0 : α j = 0 := by unfold α; exact ite_eq_right (fun h => by omega)
                rw [hα0, Real.abs_zero, Real.rpow_zero_left]) (finSum_zero _)
            rw [hzero_lo, Real.zero_add]
            have hterm : ∀ ℓ, ℓ < L k →
                Real.rpow (Real.abs (α (off k + ℓ))) (conjExp p) =
                Real.inv (cPow n) * (Real.rpow (Real.abs (gridVec p (m k) ℓ i)) (conjExp p) * (w k ℓ).opNorm) := by
              intro ℓ hℓ
              have hα_eq : α (off k + ℓ) = gridVec p (m k) ℓ i * aCoeff (off k + ℓ) * Real.inv (c n) := by
                unfold α
                have hin : off k ≤ off k + ℓ ∧ off k + ℓ < off (k + 1) := by
                  change off k ≤ off k + ℓ ∧ off k + ℓ < off k + L k; omega
                split
                · have hsub : off k + ℓ - off k = ℓ := by omega
                  rw [hsub]
                · exact absurd hin ‹_›
              rw [hα_eq, Real.abs_mul, Real.abs_mul,
                  Real.abs_of_nonneg (Real.rpow_nonneg _ _),
                  Real.abs_of_nonneg (Real.inv_pos hcpos).1]
              rw [Real.rpow_mul (Real.mul_nonneg (Real.abs_nonneg _) (Real.rpow_nonneg _ _)) (Real.inv_pos hcpos).1,
                  Real.rpow_mul (Real.abs_nonneg _) (Real.rpow_nonneg _ _),
                  rpow_inv_r hcpos, hc_rpow_q n]
              have ha_pow : Real.rpow (aCoeff (off k + ℓ)) (conjExp p) = (w k ℓ).opNorm := by
                unfold aCoeff
                rw [hyStar_at k ℓ hℓ, Real.rpow_rpow (w k ℓ).opNorm_nonneg,
                    Real.div_mul_cancel (Ne.symm hq0.2), Real.rpow_one_right (w k ℓ).opNorm_nonneg]
              rw [ha_pow]; grind
            rw [finSum_congr hterm, ← finSum_mul_left_r]
            have hcPow_pos : 0 < cPow n := by
              rw [← hc_rpow_q n]; exact Real.rpow_pos hcpos (conjExp p)
            change Real.inv (cPow n) * cPow n ≤ 1
            rw [Real.inv_mul_cancel (Ne.symm hcPow_pos.2)]
            exact Real.le_refl 1
          -- Show HasSumV (DualBanach X) (fun j => smul (α j) (uStar j)) wNorm
          have hsumV : HasSumV (DualBanach X) (fun j => (DualBanach X).vec.smul (α j) (uStar j)) wNorm := by
            have hzeroV : ∀ j, off (k + 1) ≤ j →
                (DualBanach X).vec.smul (α j) (uStar j) = (DualBanach X).vec.zero := fun j hj => by
              rw [hα_zero j hj]; exact RealVecSpace.zero_smul _
            have hhas := hasSumV_of_finite_support (DualBanach X)
              (fun j => (DualBanach X).vec.smul (α j) (uStar j)) (off (k + 1)) hzeroV
            have hfin_eq : finSumV (DualBanach X) (off (k + 1)) (fun j => (DualBanach X).vec.smul (α j) (uStar j)) = wNorm := by
              refine BoundedLinearMap.ext fun z => ?_
              change evalF (finSumV (DualBanach X) (off (k + 1)) (fun j => BoundedLinearMap.smul (α j) (uStar j))) z =
                     evalF wNorm z
              rw [evalF_finSumV_dual]
              have hoff_eq : off (k + 1) = off k + L k := rfl
              rw [hoff_eq, finSum_add_shift (off k) (L k)]
              have hzero_lo : finSum (off k) (fun j => evalF (BoundedLinearMap.smul (α j) (uStar j)) z) = 0 :=
                Eq.trans (finSum_congr (g := fun _ => 0) fun j hj => by
                  have hα0 : α j = 0 := by unfold α; exact ite_eq_right (fun h => by omega)
                  change α j * evalF (uStar j) z = 0; rw [hα0, Real.zero_mul]) (finSum_zero _)
              rw [hzero_lo, Real.zero_add]
              have hterm : ∀ ℓ, ℓ < L k →
                  evalF (BoundedLinearMap.smul (α (off k + ℓ)) (uStar (off k + ℓ))) z =
                  Real.inv (c n) * evalF (BoundedLinearMap.smul (gridVec p (m k) ℓ i) (w k ℓ)) z := by
                intro ℓ hℓ
                have hα_eq : α (off k + ℓ) = gridVec p (m k) ℓ i * aCoeff (off k + ℓ) * Real.inv (c n) := by
                  unfold α
                  have hin : off k ≤ off k + ℓ ∧ off k + ℓ < off (k + 1) := by
                    change off k ≤ off k + ℓ ∧ off k + ℓ < off k + L k; omega
                  split
                  · have hsub : off k + ℓ - off k = ℓ := by omega
                    rw [hsub]
                  · exact absurd hin ‹_›
                have hau := congrArg (fun φ => evalF φ z) (ha_u_eq (off k + ℓ))
                rw [hyStar_at k ℓ hℓ] at hau
                change α (off k + ℓ) * evalF (uStar (off k + ℓ)) z =
                       Real.inv (c n) * (gridVec p (m k) ℓ i * evalF (w k ℓ) z)
                change aCoeff (off k + ℓ) * evalF (uStar (off k + ℓ)) z = evalF (w k ℓ) z at hau
                rw [hα_eq, ← hau]; grind
              rw [finSum_congr hterm, ← finSum_mul_left_r, ← evalF_finSumV_dual]
              rfl
            rw [hfin_eq] at hhas; exact hhas
          exact ⟨α, hα_sum, hα_norm, hsumV⟩
        -- From KStar wNorm, get ‖S (wNorm)‖ ≤ δ, hence ‖S (vStar n)‖ ≤ c n * δ
        have hSw := hS wNorm hwNorm_mem
        have hv_eq : vStar n = BoundedLinearMap.smul (c n) wNorm := by
          refine BoundedLinearMap.ext fun z => ?_
          change evalF (vStar n) z = c n * (Real.inv (c n) * evalF (vStar n) z)
          rw [← Real.mul_assoc, Real.mul_inv_cancel (Ne.symm hcpos.2), Real.one_mul]
        rw [hv_eq]
        have hmap : S.toFun (BoundedLinearMap.smul (c n) wNorm) = (DualBanach X).vec.smul (c n) (S.toFun wNorm) :=
          S.map_smul (c n) wNorm
        change (DualBanach X).norm (S.toFun (BoundedLinearMap.smul (c n) wNorm)) ≤ c n * δ
        rw [hmap, (DualBanach X).norm_smul, Real.abs_of_nonneg hcpos.1]
        exact Real.mul_le_mul_of_nonneg_left hSw hcpos.1
    -- Bound on ‖vStar n‖ ≤ c n * M_u where M_u = weakLpNorm (ofLpSeq uStar)
    let M_u : Real := weakLpNorm (@LpWeakNull.ofLpSeq (DualBanach X) p hp uStar huStar_lp)
    have hMu_nn : 0 ≤ M_u := weakLpNorm_nonneg hp _
    have hvStar_norm_le : ∀ n, (vStar n).opNorm ≤ c n * M_u := by
      have h := hS_vStar_le (BoundedLinearMap.id (DualBanach X)) M_u hMu_nn fun wStar hw => by
        rcases hw with ⟨α, hαSum, hαNorm, hz⟩
        exact norm_le_weakLpNorm_of_inPCo hp (@LpWeakNull.ofLpSeq (DualBanach X) p hp uStar huStar_lp) α hαSum hαNorm hz
      exact h
    have hc_abs_sum : Summable (fun n => Real.rpow (Real.abs (c n)) (conjExp p)) := by
      have heq : (fun n => Real.rpow (Real.abs (c n)) (conjExp p)) = (fun n => Real.rpow (c n) (conjExp p)) :=
        funext fun n => by rw [Real.abs_of_nonneg (hc_nn n)]
      rw [heq]; exact hc_sum
    have hx_abs_sum : Summable (fun n => Real.rpow (Real.abs (X.norm (x n))) p) := by
      have heq : (fun n => Real.rpow (Real.abs (X.norm (x n))) p) = (fun n => Real.rpow (X.norm (x n)) p) :=
        funext fun n => by rw [Real.abs_of_nonneg (X.norm_nonneg (x n))]
      rw [heq]; exact hx
    have hcx_hold_global := holder_tsum hp hx_abs_sum hc_abs_sum
    -- Step 7: For ANY z ∈ ℓ_p(X), HasSum (fun n => evalF (vStar n) (z n)) (F (ofLpSeq z))
    have hF_eval_lp : ∀ (z : Nat → X.carrier) (hz : IsLpSeq X p z),
        HasSum (fun n => evalF (vStar n) (z n)) (F (LpWeakNull.ofLpSeq hp z hz)) := by
      intro z hz
      -- First prove summability via Hölder on c n and ‖z n‖
      have hz_abs_sum : Summable (fun n => Real.rpow (Real.abs (X.norm (z n))) p) := by
        have heq : (fun n => Real.rpow (Real.abs (X.norm (z n))) p) = (fun n => Real.rpow (X.norm (z n)) p) :=
          funext fun n => by rw [Real.abs_of_nonneg (X.norm_nonneg (z n))]
        rw [heq]; exact hz
      have hcz_hold := holder_tsum hp hz_abs_sum hc_abs_sum
      have hterm_abs : ∀ n, Real.abs (evalF (vStar n) (z n)) ≤ M_u * Real.abs (X.norm (z n) * c n) := fun n => by
        have h1 : Real.abs (evalF (vStar n) (z n)) ≤ (vStar n).opNorm * X.norm (z n) := (vStar n).norm_apply_le (z n)
        have h2 := Real.mul_le_mul_of_nonneg_right (hvStar_norm_le n) (X.norm_nonneg (z n))
        rw [Real.abs_of_nonneg (Real.mul_nonneg (X.norm_nonneg (z n)) (hc_nn n))]
        have h3 : c n * M_u * X.norm (z n) = M_u * (X.norm (z n) * c n) := by grind
        rw [h3] at h2; exact Real.le_trans h1 h2
      have hsum_vz : Summable (fun n => evalF (vStar n) (z n)) :=
        (hasSum_of_abs_le (hcz_hold.1.smul M_u) hterm_abs).1
      -- Second: finSum (B K) (evalF (vStar n) (z n)) = F (block 0 (B K) (ofLpSeq z))
      have hpart_eq : ∀ K, finSum (B K) (fun n => evalF (vStar n) (z n)) =
          F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz)) := by
        intro K
        induction K with
        | zero =>
          rw [hB0]; unfold finSum
          have hbl0 : LpWeakNull.block hp 0 0 (LpWeakNull.ofLpSeq hp z hz) = LpWeakNull.zero X p :=
            LpWeakNull.ext fun n => by
              change (if 0 ≤ n ∧ n < 0 then z n else X.vec.zero) = X.vec.zero
              exact ite_eq_right (fun h => by omega)
          rw [hbl0]
          have hF0 : F (LpWeakNull.zero X p) = 0 := by
            have h := hF_smul 0 (LpWeakNull.zero X p)
            have hz0 : LpWeakNull.smul hp 0 (LpWeakNull.zero X p) = LpWeakNull.zero X p :=
              LpWeakNull.ext fun n => by change X.vec.smul 0 X.vec.zero = X.vec.zero; exact RealVecSpace.zero_smul _
            rw [hz0, Real.zero_mul] at h; exact h
          exact hF0.symm
        | succ k ih =>
          have hsplit_sum : finSum (B (k + 1)) (fun n => evalF (vStar n) (z n)) =
                            finSum (B k) (fun n => evalF (vStar n) (z n)) +
                            finSum (m k) (fun i => evalF (vStar (B k + i)) (z (B k + i))) := by
            have hBk1 : B (k + 1) = B k + m k := by unfold m; have := hB_inc k; omega
            conv => lhs; rw [hBk1]
            exact finSum_add_shift (B k) (m k) _
          have hblk_sum : finSum (m k) (fun i => evalF (vStar (B k + i)) (z (B k + i))) =
                          F (LpWeakNull.block hp (B k) (B (k + 1)) (LpWeakNull.ofLpSeq hp z hz)) := by
            rw [hw_rep k (LpWeakNull.ofLpSeq hp z hz), finSum_swap]
            exact finSum_congr fun i hi => by
              have hkn : kn (B k + i) = k :=
                blockIdx_unique B hB0 hB_inc (by omega) (show B k + i < B (k + 1) by unfold m at hi; omega)
              have hin : in_ (B k + i) = i := by unfold in_; rw [hkn]; omega
              unfold vStar; rw [hkn, hin, evalF_finSumV_dual]
              rfl
          have hblk_add : LpWeakNull.block hp 0 (B (k + 1)) (LpWeakNull.ofLpSeq hp z hz) =
                          LpWeakNull.add hp (LpWeakNull.block hp 0 (B k) (LpWeakNull.ofLpSeq hp z hz))
                                            (LpWeakNull.block hp (B k) (B (k + 1)) (LpWeakNull.ofLpSeq hp z hz)) :=
            LpWeakNull.ext fun n => by
              change (if 0 ≤ n ∧ n < B (k + 1) then z n else X.vec.zero) =
                     X.vec.add (if 0 ≤ n ∧ n < B k then z n else X.vec.zero)
                               (if B k ≤ n ∧ n < B (k + 1) then z n else X.vec.zero)
              have hinc_k := hB_inc k
              by_cases h1 : n < B k
              · have h2 : n < B (k + 1) := by omega
                have h3 : ¬(B k ≤ n) := by omega
                simp [h1, h2, h3, RealVecSpace.add_zero]
              · by_cases h2 : n < B (k + 1)
                · have h3 : B k ≤ n := by omega
                  simp [h1, h2, h3, RealVecSpace.zero_add]
                · simp [h1, h2, RealVecSpace.add_zero]
          rw [hsplit_sum, ih, hblk_sum, ← hF_add, ← hblk_add]
      -- Third: show tsum (evalF (vStar n) (z n)) = F (ofLpSeq z) by uniqueness of limits along B K
      have htsum_eq : tsum (fun n => evalF (vStar n) (z n)) = F (LpWeakNull.ofLpSeq hp z hz) := by
        exact Classical.byContradiction fun hne => by
          have hgap : 0 < Real.abs (tsum (fun n => evalF (vStar n) (z n)) - F (LpWeakNull.ofLpSeq hp z hz)) :=
            ⟨Real.abs_nonneg _, fun h => hne (by have := Real.abs_eq_zero.mp h.symm; grind)⟩
          let η := Real.abs (tsum (fun n => evalF (vStar n) (z n)) - F (LpWeakNull.ofLpSeq hp z hz)) / 3
          have hη : 0 < η := Real.div_pos hgap (by grind)
          let ⟨N1, hN1⟩ := hsum_vz.hasSum η hη
          let ⟨N2, hN2⟩ := weakLpNorm_tail_tendsTo_zero hp z hz η hη
          let K := max N1 N2
          have hBK_ge : K ≤ B K := nat_le_of_strictMono B hB_inc K
          have h1 : Real.abs (finSum (B K) (fun n => evalF (vStar n) (z n)) -
                              tsum (fun n => evalF (vStar n) (z n))) ≤ η :=
            hN1 (B K) (Nat.le_trans (Nat.le_max_left _ _) hBK_ge)
          have h2 : Real.abs (F (LpWeakNull.ofLpSeq hp z hz) -
                              F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz))) ≤ η := by
            have hdiff : F (LpWeakNull.add hp (LpWeakNull.ofLpSeq hp z hz)
                           (LpWeakNull.smul hp (-1) (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz)))) =
                         F (LpWeakNull.ofLpSeq hp z hz) - F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz)) := by
              rw [hF_add, hF_smul]; grind
            rw [← hdiff]
            exact Real.le_trans (hF_dom _) (hN2 (B K) (Nat.le_trans (Nat.le_max_right _ _) hBK_ge))
          rw [hpart_eq K] at h1
          have htri := Real.abs_add_le (tsum (fun n => evalF (vStar n) (z n)) - F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz)))
                                       (F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz)) - F (LpWeakNull.ofLpSeq hp z hz))
          have hsum_id : (tsum (fun n => evalF (vStar n) (z n)) - F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz))) +
                         (F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz)) - F (LpWeakNull.ofLpSeq hp z hz)) =
                         tsum (fun n => evalF (vStar n) (z n)) - F (LpWeakNull.ofLpSeq hp z hz) := by grind
          rw [hsum_id] at htri
          have h1' : Real.abs (tsum (fun n => evalF (vStar n) (z n)) -
                               F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz))) ≤ η := by
            have : -(finSum (B K) (fun n => evalF (vStar n) (z n)) - tsum (fun n => evalF (vStar n) (z n))) =
                   tsum (fun n => evalF (vStar n) (z n)) - finSum (B K) (fun n => evalF (vStar n) (z n)) := by grind
            rw [← Real.abs_neg]; have hneg : -(tsum (fun n => evalF (vStar n) (z n)) -
              F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz))) =
              F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz)) - tsum (fun n => evalF (vStar n) (z n)) := by grind
            rw [hneg]; exact h1
          have h2' : Real.abs (F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz)) -
                               F (LpWeakNull.ofLpSeq hp z hz)) ≤ η := by
            rw [← Real.abs_neg]
            have hneg : -(F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz)) -
              F (LpWeakNull.ofLpSeq hp z hz)) =
              F (LpWeakNull.ofLpSeq hp z hz) - F (LpWeakNull.block hp 0 (B K) (LpWeakNull.ofLpSeq hp z hz)) := by grind
            rw [hneg]; exact h2
          have h3η : (3 : Real) * η = Real.abs (tsum (fun n => evalF (vStar n) (z n)) - F (LpWeakNull.ofLpSeq hp z hz)) :=
            Real.mul_div_cancel (by grind)
          grind
      rw [← htsum_eq]; exact hsum_vz.hasSum
    -- Step 8: Define g(S) = tsum (fun n => evalF (S.toFun (vStar n)) (x n)) and prove:
    --   (a) g(id) = ε
    --   (b) g(S) = 0 for all finite-rank S : L(X*, X*)
    --   (c) |g(S)| ≤ δ * 4^{1/q} * ‖x‖_p whenever ∀ w* ∈ K*, ‖S w*‖ ≤ δ
    let g (S : BoundedLinearMap (DualBanach X) (DualBanach X)) : Real :=
      tsum (fun n => evalF (S.toFun (vStar n)) (x n))
    have hg_id : g (BoundedLinearMap.id (DualBanach X)) = ε := by
      unfold g
      have hhas := hF_eval_lp x hx
      rw [hF_x] at hhas
      exact hhas.tsum_eq
    have hg_fr : ∀ S : BoundedLinearMap (DualBanach X) (DualBanach X),
        IsFiniteRank (DualBanach X) S → g S = 0 := by
      intro S hS
      rcases hS with ⟨R, Φ, u, hS_eq⟩
      let uB (r : Nat) : BoundedLinearMap X RealBanach := u r
      let vStarC (n : Nat) : (DualBanach X).carrier := vStar n
      -- For each r < R, the vector series ∑_n (evalF (uB r) (x n)) • vStarC n converges absolutely in X*
      -- and its sum v0_r ∈ X* satisfies v0_r(w) = F(rankOne (uB r) w (x n)) = 0 for all w ∈ X, so v0_r = 0!
      have hterm_zero : ∀ r, HasSum (fun n => evalF (Φ r) (vStarC n) * evalF (uB r) (x n)) 0 := by
        intro r
        have hnorm_sum : Summable (fun n => (DualBanach X).norm ((DualBanach X).vec.smul (evalF (uB r) (x n)) (vStarC n))) := by
          refine Summable.of_nonneg_le (fun n => (DualBanach X).norm_nonneg _) (fun n => ?_)
            (hcx_hold_global.1.smul ((uB r).opNorm * M_u))
          change (BoundedLinearMap.smul (evalF (uB r) (x n)) (vStar n)).opNorm ≤
                 (uB r).opNorm * M_u * Real.abs (X.norm (x n) * c n)
          rw [opNorm_smul_eq, Real.abs_of_nonneg (Real.mul_nonneg (X.norm_nonneg (x n)) (hc_nn n))]
          have h1 : Real.abs (evalF (uB r) (x n)) ≤ (uB r).opNorm * X.norm (x n) := (uB r).norm_apply_le (x n)
          have h2 := hvStar_norm_le n
          have h3 := Real.mul_le_mul_of_nonneg_right h1 (vStar n).opNorm_nonneg
          have h4 := Real.mul_le_mul_of_nonneg_left h2 (Real.mul_nonneg (uB r).opNorm_nonneg (X.norm_nonneg (x n)))
          have h5 : (uB r).opNorm * X.norm (x n) * (c n * M_u) = (uB r).opNorm * M_u * (X.norm (x n) * c n) := by grind
          rw [h5] at h4; exact Real.le_trans h3 h4
        rcases hasSumV_of_abs_summable (DualBanach X) hnorm_sum with ⟨v0, hv0_sum, _⟩
        -- Show v0 = 0 by testing at every w ∈ X
        have hv0_zero : v0 = (DualBanach X).vec.zero := by
          refine BoundedLinearMap.ext fun w => ?_
          have hev_sum : HasSum (fun n => evalF (vStar n) ((rankOne X (uB r) w).toFun (x n))) (evalF v0 w) := by
            have hmap := hv0_sum.map_blm (evalDual X w)
            intro η hη
            let ⟨N, hN⟩ := hmap η hη
            refine ⟨N, fun n hn => ?_⟩
            dsimp only
            have h2 : RealBanach.norm (RealBanach.sub
              (finSumV RealBanach n (fun k => evalF (evalDual X w) ((DualBanach X).vec.smul (evalF (uB r) (x k)) (vStarC k))))
              (evalF v0 w)) ≤ η := hN n hn
            rw [finSumV_real_eq (f := fun k => evalF (evalDual X w) ((DualBanach X).vec.smul (evalF (uB r) (x k)) (vStarC k)))] at h2
            have hfeq : finSum n (fun k => evalF (evalDual X w) ((DualBanach X).vec.smul (evalF (uB r) (x k)) (vStarC k))) =
                        finSum n (fun k => evalF (vStar k) ((rankOne X (uB r) w).toFun (x k))) :=
              finSum_congr fun k _ => by
                have hsm := (vStar k).map_smul (evalF (uB r) (x k)) w
                change evalF (uB r) (x k) * evalF (vStar k) w = evalF (vStar k) (X.vec.smul (evalF (uB r) (x k)) w)
                exact hsm.symm
            rw [hfeq] at h2; exact h2
          have hF_sum := hF_eval_lp (fun n => (rankOne X (uB r) w).toFun (x n)) (hx.map_blm hp (rankOne X (uB r) w))
          have hF0 : F (LpWeakNull.ofLpSeq hp (fun n => (rankOne X (uB r) w).toFun (x n))
                        (hx.map_blm hp (rankOne X (uB r) w))) = 0 :=
            hF_fr (rankOne X (uB r) w) (isFiniteRank_rankOne X (uB r) w)
          rw [hF0] at hF_sum
          change evalF v0 w = 0
          rw [← hev_sum.tsum_eq, hF_sum.tsum_eq]
        -- Now apply Φ r to hv0_sum!
        have hΦ_sum := hv0_sum.map_blm (Φ r)
        rw [hv0_zero, (Φ r).map_zero] at hΦ_sum
        intro η hη
        let ⟨N, hN⟩ := hΦ_sum η hη
        refine ⟨N, fun n hn => ?_⟩
        dsimp only
        have h2 : RealBanach.norm (RealBanach.sub
          (finSumV RealBanach n (fun k => evalF (Φ r) ((DualBanach X).vec.smul (evalF (uB r) (x k)) (vStarC k))))
          (0 : Real)) ≤ η := hN n hn
        rw [finSumV_real_eq (f := fun k => evalF (Φ r) ((DualBanach X).vec.smul (evalF (uB r) (x k)) (vStarC k)))] at h2
        have hfeq : finSum n (fun k => evalF (Φ r) ((DualBanach X).vec.smul (evalF (uB r) (x k)) (vStarC k))) =
                    finSum n (fun k => evalF (Φ r) (vStarC k) * evalF (uB r) (x k)) :=
          finSum_congr fun k _ => by
            have hsm := (Φ r).map_smul (evalF (uB r) (x k)) (vStarC k)
            change (Φ r).toFun ((DualBanach X).vec.smul (evalF (uB r) (x k)) (vStarC k)) =
                   evalF (Φ r) (vStarC k) * evalF (uB r) (x k)
            rw [hsm]; exact Real.mul_comm _ _
        rw [hfeq] at h2; exact h2
      -- Sum over r < R: HasSum (fun n => evalF (S.toFun (vStarC n)) (x n)) 0
      have hS_sum : HasSum (fun n => evalF (S.toFun (vStarC n)) (x n)) 0 := by
        have hrew : (fun n => evalF (S.toFun (vStarC n)) (x n)) =
                    (fun n => finSum R (fun r => evalF (Φ r) (vStarC n) * evalF (uB r) (x n))) := by
          funext n
          have hSn := congrArg (fun φ : (DualBanach X).carrier => evalF (evalDual X (x n)) φ) (hS_eq (vStarC n))
          change evalF (evalDual X (x n)) (S.toFun (vStarC n)) = _
          rw [hSn, evalF_finSumV_dual_carrier]
          exact finSum_congr fun r _ => rfl
        rw [hrew]
        have hind : ∀ k : Nat, HasSum (fun n => finSum k (fun r => evalF (Φ r) (vStarC n) * evalF (uB r) (x n))) 0 := by
          intro k
          induction k with
          | zero =>
            intro η hη
            refine ⟨0, fun n _ => ?_⟩
            dsimp only
            have hzsum : finSum n (fun m => finSum 0 (fun r => evalF (Φ r) (vStarC m) * evalF (uB r) (x m))) = 0 :=
              Eq.trans (finSum_congr (g := fun _ => 0) fun _ _ => rfl) (finSum_zero n)
            rw [hzsum]
            have hz : (0 : Real) - 0 = 0 := by grind
            rw [hz, Real.abs_zero]; exact hη.1
          | succ k ih =>
            have hadd := ih.add (hterm_zero k)
            rw [Real.add_zero] at hadd
            exact hadd
        exact hind R
      unfold g; exact hS_sum.tsum_eq
    -- Step 9: Apply hDual to KStar with δ = ε / (2 * C) for contradiction!
    let xpNorm := Real.rpow (tsum (fun n => Real.rpow (X.norm (x n)) p)) (1 / p)
    let C : Real := Real.rpow 4 (1 / conjExp p) * xpNorm + 1
    have hCpos : 0 < C := by
      have h1 : 0 ≤ Real.rpow 4 (1 / conjExp p) * xpNorm :=
        Real.mul_nonneg (Real.rpow_nonneg 4 (1 / conjExp p)) (Real.rpow_nonneg _ _)
      change 0 < Real.rpow 4 (1 / conjExp p) * xpNorm + 1
      clear hF_eval_lp hg_fr hg_id hS_vStar_le hcx_hold_global
      grind
    let δ : Real := ε / (2 * C)
    have hδpos : 0 < δ := Real.div_pos hε (by grind)
    rcases hDual KStar hKStar δ hδpos with ⟨S, hS_fr, hS_approx⟩
    let T : BoundedLinearMap (DualBanach X) (DualBanach X) :=
      BoundedLinearMap.add (BoundedLinearMap.id (DualBanach X)) (BoundedLinearMap.neg S)
    have hT_vStar : ∀ n, (T.toFun (vStar n)).opNorm ≤ c n * δ :=
      hS_vStar_le T δ hδpos.1 fun wStar hw => hS_approx wStar hw
    -- Bound |g T| ≤ δ * (C - 1) ≤ ε / 2
    have hcx_hold := hcx_hold_global
    have hT_abs_le : ∀ n, Real.abs (evalF (T.toFun (vStar n)) (x n)) ≤
                          δ * Real.abs (X.norm (x n) * c n) := fun n => by
      have h1 : Real.abs (evalF (T.toFun (vStar n)) (x n)) ≤ (T.toFun (vStar n)).opNorm * X.norm (x n) :=
        (T.toFun (vStar n)).norm_apply_le (x n)
      have h2 := Real.mul_le_mul_of_nonneg_right (hT_vStar n) (X.norm_nonneg (x n))
      rw [Real.abs_of_nonneg (Real.mul_nonneg (X.norm_nonneg (x n)) (hc_nn n))]
      have h3 : c n * δ * X.norm (x n) = δ * (X.norm (x n) * c n) := by grind
      rw [h3] at h2; exact Real.le_trans h1 h2
    have hT_bound : Summable (fun n => evalF (T.toFun (vStar n)) (x n)) ∧
                    Real.abs (g T) ≤ δ * (Real.rpow 4 (1 / conjExp p) * xpNorm) := by
      have hsum_abs := hasSum_of_abs_le (hcx_hold.1.smul δ) hT_abs_le
      refine ⟨hsum_abs.1, ?_⟩
      have hmul_tsum : tsum (fun n => δ * Real.abs (X.norm (x n) * c n)) =
                       δ * tsum (fun n => Real.abs (X.norm (x n) * c n)) :=
        (hcx_hold.1.hasSum.smul δ).tsum_eq
      rw [hmul_tsum] at hsum_abs
      have hq_le : Real.rpow (tsum (fun n => Real.rpow (Real.abs (c n)) (conjExp p))) (1 / conjExp p) ≤
                   Real.rpow 4 (1 / conjExp p) := by
        have habs_c : (fun n => Real.rpow (Real.abs (c n)) (conjExp p)) =
                      (fun n => Real.rpow (c n) (conjExp p)) :=
          funext fun n => by rw [Real.abs_of_nonneg (hc_nn n)]
        rw [habs_c]
        exact Real.rpow_mono (tsum_nonneg (fun n => Real.rpow_nonneg _ _) hc_sum) hc_tsum_le h1q_nn
      have hxp_eq : Real.rpow (tsum (fun n => Real.rpow (Real.abs (X.norm (x n))) p)) (1 / p) = xpNorm := by
        unfold xpNorm
        congr 1; congr 1; funext n; rw [Real.abs_of_nonneg (X.norm_nonneg (x n))]
      have hhold_le : tsum (fun n => Real.abs (X.norm (x n) * c n)) ≤
                      Real.rpow 4 (1 / conjExp p) * xpNorm := by
        have h1 := hcx_hold.2
        rw [hxp_eq] at h1
        have h2 : xpNorm * Real.rpow (tsum (fun n => Real.rpow (Real.abs (c n)) (conjExp p))) (1 / conjExp p) ≤
                  xpNorm * Real.rpow 4 (1 / conjExp p) :=
          Real.mul_le_mul_of_nonneg_left hq_le (Real.rpow_nonneg _ _)
        rw [Real.mul_comm xpNorm (Real.rpow 4 (1 / conjExp p))] at h2
        exact Real.le_trans h1 h2
      exact Real.le_trans hsum_abs.2 (Real.mul_le_mul_of_nonneg_left hhold_le hδpos.1)
    -- Show g T = g id - g S = ε
    have hgT_eq : g T = ε := by
      have hsum_id : HasSum (fun n => evalF (vStar n) (x n)) ε := by
        have h := hF_eval_lp x hx; rw [hF_x] at h; exact h
      have hsum_S : HasSum (fun n => evalF (S.toFun (vStar n)) (x n)) 0 := by
        have h1 : Summable (fun n => evalF (S.toFun (vStar n)) (x n)) := by
          have hT_sub : (fun n => evalF (S.toFun (vStar n)) (x n)) =
                        (fun n => evalF (vStar n) (x n) + (-1) * evalF (T.toFun (vStar n)) (x n)) := by
            funext n
            have hTev : evalF (T.toFun (vStar n)) (x n) = evalF (vStar n) (x n) + (-1) * evalF (S.toFun (vStar n)) (x n) := by
              change evalF (vStar n) (x n) + -(evalF (S.toFun (vStar n)) (x n)) = _
              congr 1; exact (neg_one_mul_r _).symm
            rw [hTev]
            have h1 : evalF (vStar n) (x n) + (-1) * (evalF (vStar n) (x n) + (-1) * evalF (S.toFun (vStar n)) (x n)) =
                      evalF (S.toFun (vStar n)) (x n) := by
              clear hT_bound hT_abs_le hT_vStar hS_approx hS_fr hS_vStar_le hF_eval_lp hg_fr hg_id
              grind
            exact h1.symm
          rw [hT_sub]
          exact ⟨_, hsum_id.add (hT_bound.1.hasSum.smul (-1))⟩
        have h2 := h1.hasSum
        change HasSum (fun n => evalF (S.toFun (vStar n)) (x n)) (g S) at h2
        rw [hg_fr S hS_fr] at h2; exact h2
      have hsum_T : HasSum (fun n => evalF (T.toFun (vStar n)) (x n)) ε := by
        have hsub : (fun n => evalF (T.toFun (vStar n)) (x n)) =
                    (fun n => evalF (vStar n) (x n) + (-1) * evalF (S.toFun (vStar n)) (x n)) := by
          funext n
          change evalF (vStar n) (x n) + -(evalF (S.toFun (vStar n)) (x n)) = _
          congr 1; exact (neg_one_mul_r _).symm
        rw [hsub]
        have h := hsum_id.add (hsum_S.smul (-1))
        rw [Real.mul_zero, Real.add_zero] at h; exact h
      unfold g; exact hsum_T.tsum_eq
    -- Contradiction: ε = |g T| ≤ δ * (C - 1) ≤ δ * C = ε / 2
    have h1 : ε ≤ δ * (Real.rpow 4 (1 / conjExp p) * xpNorm) := by
      have h2 := hT_bound.2
      rw [hgT_eq, Real.abs_of_nonneg hε.1] at h2; exact h2
    have hA : Real.rpow 4 (1 / conjExp p) * xpNorm ≤ C := by
      change Real.rpow 4 (1 / conjExp p) * xpNorm ≤ Real.rpow 4 (1 / conjExp p) * xpNorm + 1
      clear hT_bound hT_abs_le hT_vStar hS_approx hS_fr hS_vStar_le hF_eval_lp hg_fr hg_id hgT_eq h1
      grind
    exact dual_final_contra hε hCpos hA rfl h1

-- ============================================================================
-- SECTION 7: MAIN THEOREM — RESOLUTION OF KIM & ZHENG (2020), PROBLEM 4
-- ============================================================================

/-- MAIN THEOREM (Resolution of Kim & Zheng 2020, Mathematics 8(7), 1117, Problem 4):
    Let 1 < p < ∞ and let X be a Banach space.
    If X* has the (∑ ℓ_1)_p-approximation property, then X has the p-approximation property. -/
theorem kim_zheng_2020_problem_4
    (p : Real) (hp : 1 < p) (X : BanachSpace)
    (hDual : HasSumL1LpAP p hp (DualBanach X)) :
    HasPAP p X :=
  dual_pAP_implies_pAP p hp X (sumL1LpAP_implies_pAP p hp (DualBanach X) hDual)

end KimZhengProblem4

#print axioms KimZhengProblem4.kim_zheng_2020_problem_4
#print axioms KimZhengProblem4.sumL1LpAP_implies_pAP
#print axioms KimZhengProblem4.dual_pAP_implies_pAP
