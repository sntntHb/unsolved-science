/-
  Resolution of Problem 6.5 (Matrix Sign Function: Cubic Compositions vs. General
  Matrix-Multiplication Circuits) from:
    "Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop"
    arXiv:2602.05394 (Feb 2026; updated Aug 21, 2026), Section 6.3.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace MatrixSignComp

/-! ============================================================================
    PART 1: Exact Rational Ordered Field Q
    ============================================================================ -/

structure PreQ where
  num : Int
  den : Nat
  den_pos : 0 < den

theorem PreQ.den_int_pos (a : PreQ) : (0 : Int) < a.den := by
  have h := a.den_pos; omega

def PreQ.equiv (a b : PreQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem PreQ.equiv_refl (a : PreQ) : PreQ.equiv a a := rfl
theorem PreQ.equiv_symm {a b : PreQ} (h : PreQ.equiv a b) : PreQ.equiv b a := h.symm

theorem PreQ.equiv_trans {a b c : PreQ} (h1 : PreQ.equiv a b) (h2 : PreQ.equiv b c) :
    PreQ.equiv a c := by
  unfold PreQ.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance PreQ.setoid : Setoid PreQ where
  r := PreQ.equiv
  iseqv := ⟨PreQ.equiv_refl, PreQ.equiv_symm, PreQ.equiv_trans⟩

def Q : Type := Quotient PreQ.setoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk PreQ.setoid ⟨n, d, hd⟩
def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance : Zero Q := ⟨Q.ofInt 0⟩
instance : One Q := ⟨Q.ofInt 1⟩
instance (n : Nat) : OfNat Q n := ⟨Q.ofNat n⟩

def PreQ.add (a b : PreQ) : PreQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def PreQ.neg (a : PreQ) : PreQ := ⟨-a.num, a.den, a.den_pos⟩

def PreQ.mul (a b : PreQ) : PreQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def PreQ.inv (a : PreQ) : PreQ :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, by omega⟩

theorem PreQ.add_equiv {a1 a2 b1 b2 : PreQ} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    PreQ.add a1 b1 ≈ PreQ.add a2 b2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  change b1.num * b2.den = b2.num * b1.den at hb
  change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den : Nat) =
         (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den : Nat)
  simp only [Int.natCast_mul]
  grind

theorem PreQ.neg_equiv {a b : PreQ} (h : a ≈ b) : PreQ.neg a ≈ PreQ.neg b := by
  change a.num * b.den = b.num * a.den at h
  change (-a.num) * b.den = (-b.num) * a.den
  grind

theorem PreQ.mul_equiv {a1 a2 b1 b2 : PreQ} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    PreQ.mul a1 b1 ≈ PreQ.mul a2 b2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  change b1.num * b2.den = b2.num * b1.den at hb
  change (a1.num * b1.num) * (a2.den * b2.den : Nat) =
         (a2.num * b2.num) * (a1.den * b1.den : Nat)
  simp only [Int.natCast_mul]
  grind

theorem PreQ.inv_equiv {a b : PreQ} (h : a ≈ b) : PreQ.inv a ≈ PreQ.inv b := by
  change a.num * b.den = b.num * a.den at h
  have ha_d := a.den_int_pos
  have hb_d := b.den_int_pos
  unfold PreQ.inv
  by_cases ha1 : a.num > 0
  · have hb1 : b.num > 0 := by
      have hpos : b.num * a.den > 0 := by rw [← h]; exact Int.mul_pos ha1 hb_d
      exact Classical.byContradiction fun hle => by
        have hle' : b.num ≤ 0 := by omega
        have := Int.mul_nonpos_of_nonpos_of_nonneg hle' (by omega : (0 : Int) ≤ a.den)
        omega
    simp only [ha1, hb1, ↓reduceDIte]
    change (a.den : Int) * (b.num.toNat : Int) = (b.den : Int) * (a.num.toNat : Int)
    have ha_eq : (a.num.toNat : Int) = a.num := by omega
    have hb_eq : (b.num.toNat : Int) = b.num := by omega
    grind
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬ b.num > 0 := by
        intro hb1
        have h1 : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_d
        have h2 : b.num * a.den > 0 := Int.mul_pos hb1 ha_d
        omega
      have hb2 : b.num < 0 := by
        have hneg : b.num * a.den < 0 := by rw [← h]; exact Int.mul_neg_of_neg_of_pos ha2 hb_d
        exact Classical.byContradiction fun hge => by
          have hge' : b.num ≥ 0 := by omega
          have := Int.mul_nonneg hge' (by omega : (0 : Int) ≤ a.den)
          omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
      change (-(a.den : Int)) * ((-b.num).toNat : Int) = (-(b.den : Int)) * ((-a.num).toNat : Int)
      have ha_eq : ((-a.num).toNat : Int) = -a.num := by omega
      have hb_eq : ((-b.num).toNat : Int) = -b.num := by omega
      grind
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        rcases Int.mul_eq_zero.mp h.symm with h1 | h2
        · exact h1
        · omega
      have hb1 : ¬ b.num > 0 := by omega
      have hb2 : ¬ b.num < 0 := by omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]
      exact PreQ.equiv_refl _

def Q.add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk _ (PreQ.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (PreQ.add_equiv ha hb))
def Q.neg : Q → Q := Quotient.lift (fun a => Quotient.mk _ (PreQ.neg a))
  (fun _ _ h => Quotient.sound (PreQ.neg_equiv h))
def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)
def Q.mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk _ (PreQ.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (PreQ.mul_equiv ha hb))
def Q.inv : Q → Q := Quotient.lift (fun a => Quotient.mk _ (PreQ.inv a))
  (fun _ _ h => Quotient.sound (PreQ.inv_equiv h))
def Q.div (a b : Q) : Q := Q.mul a (Q.inv b)

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Div Q := ⟨Q.div⟩

def PreQ.le (a b : PreQ) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem PreQ.le_equiv {a1 a2 b1 b2 : PreQ} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    PreQ.le a1 b1 ↔ PreQ.le a2 b2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  change b1.num * b2.den = b2.num * b1.den at hb
  unfold PreQ.le
  have hd1 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos a1.den_int_pos b1.den_int_pos
  have hd2 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos a2.den_int_pos b2.den_int_pos
  constructor <;> intro h
  · have hm : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) ≤
              b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have hL : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by grind
    have hR : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by grind
    rw [hL, hR] at hm
    exact Int.le_of_mul_le_mul_right hm hd1
  · have hm : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) ≤
              b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (by omega)
    have hL : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by grind
    have hR : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) := by grind
    rw [hL, hR] at hm
    exact Int.le_of_mul_le_mul_right hm hd2

def Q.le : Q → Q → Prop := Quotient.lift₂ PreQ.le
  (fun _ _ _ _ ha hb => propext (PreQ.le_equiv ha hb))
def Q.lt (a b : Q) : Prop := Q.le a b ∧ a ≠ b

instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

noncomputable def Q.abs (a : Q) : Q :=
  open Classical in if 0 ≤ a then a else -a

/-! ### Ordered field axioms for Q -/

theorem Q.add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  change (a.num * b.den + b.num * a.den) * (b.den * a.den : Nat) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den : Nat)
  simp only [Int.natCast_mul]; grind

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den : Nat)) *
         (a.den * (b.den * c.den) : Nat) =
         (a.num * (b.den * c.den : Nat) + (b.num * c.den + c.num * b.den) * a.den) *
         ((a.den * b.den) * c.den : Nat)
  simp only [Int.natCast_mul]; grind

theorem Q.zero_add (a : Q) : 0 + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound
  change ((0 : Int) * a.den + a.num * (1 : Nat)) * a.den = a.num * (1 * a.den : Nat)
  simp only [Int.natCast_mul]; grind

theorem Q.add_zero (a : Q) : a + 0 = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_cancel (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound
  change (a.num * a.den + (-a.num) * a.den) * (1 : Nat) = 0 * (a.den * a.den : Nat)
  simp only [Int.natCast_mul]; grind

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound
  change (a.num * b.num) * (b.den * a.den : Nat) = (b.num * a.num) * (a.den * b.den : Nat)
  simp only [Int.natCast_mul]; grind

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound
  change ((a.num * b.num) * c.num) * (a.den * (b.den * c.den) : Nat) =
         (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den : Nat)
  simp only [Int.natCast_mul]; grind

theorem Q.one_mul (a : Q) : 1 * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound
  change ((1 : Int) * a.num) * a.den = a.num * (1 * a.den : Nat)
  simp only [Int.natCast_mul]; grind

theorem Q.mul_one (a : Q) : a * 1 = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den) : Nat) =
         ((a.num * b.num) * (a.den * c.den : Nat) + (a.num * c.num) * (a.den * b.den : Nat)) *
         (a.den * (b.den * c.den) : Nat)
  simp only [Int.natCast_mul]; grind

theorem Q.right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * a.inv = 1 := by
  induction a using Quotient.ind with | _ a =>
  have hnum : a.num ≠ 0 := by
    intro h0; apply ha; apply Quotient.sound
    change a.num * (1 : Nat) = 0 * (a.den : Int); grind
  apply Quotient.sound
  unfold PreQ.inv
  by_cases h1 : a.num > 0
  · simp only [h1, ↓reduceDIte]
    change (a.num * (a.den : Int)) * (1 : Nat) = 1 * (a.den * a.num.toNat : Nat)
    simp only [Int.natCast_mul]
    have : (a.num.toNat : Int) = a.num := by omega
    grind
  · have h2 : a.num < 0 := by omega
    simp only [h1, h2, ↓reduceDIte]
    change (a.num * (-(a.den : Int))) * (1 : Nat) = 1 * (a.den * (-a.num).toNat : Nat)
    simp only [Int.natCast_mul]
    have : ((-a.num).toNat : Int) = -a.num := by omega
    grind

theorem Q.le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ a =>
  change a.num * a.den ≤ a.num * a.den; omega

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change a.num * b.den ≤ b.num * a.den at h1
  change b.num * c.den ≤ c.num * b.den at h2
  change a.num * c.den ≤ c.num * a.den
  have ha := a.den_int_pos; have hb := b.den_int_pos; have hc := c.den_int_pos
  have m1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have h12 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    have e1 : a.num * c.den * b.den = a.num * b.den * c.den := by grind
    have e2 : b.num * a.den * c.den = b.num * c.den * a.den := by grind
    have e3 : c.num * b.den * a.den = c.num * a.den * b.den := by grind
    omega
  exact Int.le_of_mul_le_mul_right h12 hb

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change a.num * b.den ≤ b.num * a.den at h1
  change b.num * a.den ≤ a.num * b.den at h2
  apply Quotient.sound
  change a.num * b.den = b.num * a.den; omega

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change a.num * b.den ≤ b.num * a.den ∨ b.num * a.den ≤ a.num * b.den; omega

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change a.num * b.den ≤ b.num * a.den at h
  change (a.num * c.den + c.num * a.den) * (b.den * c.den : Nat) ≤
         (b.num * c.den + c.num * b.den) * (a.den * c.den : Nat)
  simp only [Int.natCast_mul]
  have hc2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg (by omega) (by omega)
  have hm := Int.mul_le_mul_of_nonneg_right h hc2
  have e1 : (a.num * c.den + c.num * a.den) * (b.den * c.den) -
            (b.num * c.den + c.num * b.den) * (a.den * c.den) =
            (a.num * b.den - b.num * a.den) * (c.den * c.den) := by grind
  have hsub : (a.num * b.den - b.num * a.den) * (c.den * c.den) ≤ 0 := by
    rw [Int.sub_mul]; omega
  omega

theorem Q.mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change (0 : Int) * a.den ≤ a.num * (1 : Nat) at ha
  change (0 : Int) * b.den ≤ b.num * (1 : Nat) at hb
  change (0 : Int) * (a.den * b.den : Nat) ≤ (a.num * b.num) * (1 : Nat)
  have h1 : 0 ≤ a.num := by omega
  have h2 : 0 ≤ b.num := by omega
  have h3 := Int.mul_nonneg h1 h2
  omega

theorem Q.zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, ?_⟩
  · change (0 : Int) * (1 : Nat) ≤ 1 * (1 : Nat); omega
  · intro h
    have heq := Quotient.exact h
    change (0 : Int) * (1 : Nat) = 1 * (1 : Nat) at heq
    omega

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl
theorem Q.neg_add_cancel (a : Q) : (-a) + a = 0 := by rw [Q.add_comm, Q.add_neg_cancel]
theorem Q.mul_zero (a : Q) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← Q.left_distrib, Q.add_zero, Q.add_zero]
  calc a * 0 = a * 0 + (a * 0 + -(a * 0)) := by rw [Q.add_neg_cancel, Q.add_zero]
    _ = (a * 0 + a * 0) + -(a * 0) := by rw [Q.add_assoc]
    _ = (a * 0 + 0) + -(a * 0) := by rw [h]
    _ = 0 := by rw [Q.add_zero, Q.add_neg_cancel]
theorem Q.zero_mul (a : Q) : 0 * a = 0 := by rw [Q.mul_comm, Q.mul_zero]
theorem Q.neg_neg (a : Q) : -(-a) = a := by
  calc -(-a) = -(-a) + ((-a) + a) := by rw [Q.neg_add_cancel, Q.add_zero]
    _ = (-(-a) + (-a)) + a := by rw [Q.add_assoc]
    _ = 0 + a := by rw [Q.neg_add_cancel]
    _ = a := Q.zero_add a
theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← Q.right_distrib, Q.neg_add_cancel, Q.zero_mul]
  calc (-a) * b = (-a) * b + (a * b + -(a * b)) := by rw [Q.add_neg_cancel, Q.add_zero]
    _ = ((-a) * b + a * b) + -(a * b) := by rw [Q.add_assoc]
    _ = 0 + -(a * b) := by rw [h]
    _ = -(a * b) := Q.zero_add _
theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]
theorem Q.neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b))
        = (a + (-a)) + (b + (-b)) := by
          rw [Q.add_assoc, ← Q.add_assoc b (-a), Q.add_comm b (-a), Q.add_assoc (-a) b, ← Q.add_assoc]
      _ = 0 + 0 := by rw [Q.add_neg_cancel, Q.add_neg_cancel]
      _ = 0 := Q.zero_add 0
  calc -(a + b) = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h, Q.add_zero]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (Q.add_assoc _ _ _).symm
    _ = 0 + ((-a) + (-b)) := by rw [Q.neg_add_cancel]
    _ = (-a) + (-b) := Q.zero_add _
theorem Q.neg_zero : -(0 : Q) = 0 := by
  calc -(0 : Q) = -(0 : Q) + 0 := (Q.add_zero _).symm
    _ = 0 := Q.neg_add_cancel 0
theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_cancel a

theorem Q.le_iff_sub_nonneg {a b : Q} : a ≤ b ↔ 0 ≤ b - a := by
  constructor <;> intro h
  · have h1 := Q.add_le_add_right h (-a)
    rwa [Q.add_neg_cancel] at h1
  · have h1 := Q.add_le_add_right h a
    rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at h1
    exact h1

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Q.add_le_add_right h ((-a) + (-b))
  have hL : a + ((-a) + (-b)) = -b := by rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  have hR : b + ((-a) + (-b)) = -a := by
    rw [Q.add_comm (-a) (-b), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  rw [hL, hR] at h1; exact h1

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  apply Q.le_trans (Q.add_le_add_right h1 c)
  rw [Q.add_comm b c, Q.add_comm b d]
  exact Q.add_le_add_right h2 b

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [Q.le_iff_sub_nonneg] at h ⊢
  have heq : c * b - c * a = c * (b - a) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg]
  rw [heq]; exact Q.mul_nonneg hc h

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_le_mul_of_nonneg_left h hc

theorem Q.abs_nonneg (a : Q) : 0 ≤ Q.abs a := by
  unfold Q.abs; split
  · assumption
  · rename_i h
    rcases Q.le_total 0 a with h1 | h2
    · exact absurd h1 h
    · have := Q.neg_le_neg h2; rwa [Q.neg_zero] at this

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  unfold Q.abs
  by_cases h : 0 ≤ a
  · by_cases h' : 0 ≤ -a
    · have ha0 : a = 0 := Q.le_antisymm (by have := Q.neg_le_neg h'; rwa [Q.neg_neg, Q.neg_zero] at this) h
      simp [ha0, Q.neg_zero]
    · simp [h, h', Q.neg_neg]
  · have ha : a ≤ 0 := by rcases Q.le_total 0 a with h1 | h2; exact absurd h1 h; exact h2
    have h' : 0 ≤ -a := by have := Q.neg_le_neg ha; rwa [Q.neg_zero] at this
    simp [h, h']

theorem Q.le_abs_self (a : Q) : a ≤ Q.abs a := by
  unfold Q.abs; split
  · exact Q.le_refl a
  · rename_i h
    have ha : a ≤ 0 := by rcases Q.le_total 0 a with h1 | h2; exact absurd h1 h; exact h2
    have hneg : 0 ≤ -a := by have := Q.neg_le_neg ha; rwa [Q.neg_zero] at this
    exact Q.le_trans ha hneg

theorem Q.neg_le_abs_self (a : Q) : -a ≤ Q.abs a := by
  rw [← Q.abs_neg]; exact Q.le_abs_self (-a)

theorem Q.abs_le {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Q.le_trans (Q.le_abs_self a) h⟩
    have := Q.neg_le_neg (Q.le_trans (Q.neg_le_abs_self a) h)
    rwa [Q.neg_neg] at this
  · rintro ⟨h1, h2⟩
    unfold Q.abs; split
    · exact h2
    · have := Q.neg_le_neg h1; rwa [Q.neg_neg] at this

theorem Q.abs_add_le (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q.abs_le]
  constructor
  · rw [Q.neg_add]
    have h1 : -Q.abs a ≤ a := by have := Q.neg_le_neg (Q.neg_le_abs_self a); rwa [Q.neg_neg] at this
    have h2 : -Q.abs b ≤ b := by have := Q.neg_le_neg (Q.neg_le_abs_self b); rwa [Q.neg_neg] at this
    exact Q.add_le_add h1 h2
  · exact Q.add_le_add (Q.le_abs_self a) (Q.le_abs_self b)

theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  rw [← Q.abs_neg]; congr 1
  rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := Q.mul_nonneg ha hb
    unfold Q.abs; simp [ha, hb, hab]
  · have hb' : b ≤ 0 := by rcases Q.le_total 0 b with h | h; exact absurd h hb; exact h
    have hnb : 0 ≤ -b := by have := Q.neg_le_neg hb'; rwa [Q.neg_zero] at this
    have hnab : 0 ≤ -(a * b) := by rw [← Q.mul_neg]; exact Q.mul_nonneg ha hnb
    have hab' : a * b ≤ 0 := by have := Q.neg_le_neg hnab; rwa [Q.neg_neg, Q.neg_zero] at this
    by_cases h0 : 0 ≤ a * b
    · have hzero : a * b = 0 := Q.le_antisymm hab' h0
      unfold Q.abs; simp [ha, hb, Q.mul_neg, hzero, Q.neg_zero]
    · unfold Q.abs; simp [ha, hb, h0, Q.mul_neg]
  · have ha' : a ≤ 0 := by rcases Q.le_total 0 a with h | h; exact absurd h ha; exact h
    have hna : 0 ≤ -a := by have := Q.neg_le_neg ha'; rwa [Q.neg_zero] at this
    have hnab : 0 ≤ -(a * b) := by rw [← Q.neg_mul]; exact Q.mul_nonneg hna hb
    have hab' : a * b ≤ 0 := by have := Q.neg_le_neg hnab; rwa [Q.neg_neg, Q.neg_zero] at this
    by_cases h0 : 0 ≤ a * b
    · have hzero : a * b = 0 := Q.le_antisymm hab' h0
      unfold Q.abs; simp [ha, hb, Q.neg_mul, hzero, Q.neg_zero]
    · unfold Q.abs; simp [ha, hb, h0, Q.neg_mul]
  · have ha' : a ≤ 0 := by rcases Q.le_total 0 a with h | h; exact absurd h ha; exact h
    have hb' : b ≤ 0 := by rcases Q.le_total 0 b with h | h; exact absurd h hb; exact h
    have hna : 0 ≤ -a := by have := Q.neg_le_neg ha'; rwa [Q.neg_zero] at this
    have hnb : 0 ≤ -b := by have := Q.neg_le_neg hb'; rwa [Q.neg_zero] at this
    have hab : 0 ≤ a * b := by
      have := Q.mul_nonneg hna hnb
      rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this
    unfold Q.abs; simp [ha, hb, hab, Q.neg_mul, Q.mul_neg, Q.neg_neg]

def Q.invN (n : Nat) : Q := Q.mk 1 (n + 1) (by omega)

theorem Q.invN_pos (n : Nat) : (0 : Q) < Q.invN n := by
  refine ⟨?_, ?_⟩
  · change (0 : Int) * ((n + 1 : Nat) : Int) ≤ 1 * (1 : Nat); omega
  · intro h; have heq := Quotient.exact h
    change (0 : Int) * ((n + 1 : Nat) : Int) = 1 * (1 : Nat) at heq; omega

theorem Q.invN_nonneg (n : Nat) : (0 : Q) ≤ Q.invN n := (Q.invN_pos n).1

theorem Q.invN_anti {m n : Nat} (h : m ≤ n) : Q.invN n ≤ Q.invN m := by
  change (1 : Int) * ((m + 1 : Nat) : Int) ≤ 1 * ((n + 1 : Nat) : Int); omega

theorem Q.archimedean (q : Q) : ∃ N : Nat, q ≤ Q.ofNat N := by
  induction q using Quotient.ind with | _ a =>
  by_cases h : a.num ≤ 0
  · refine ⟨0, ?_⟩
    change a.num * (1 : Nat) ≤ (0 : Int) * a.den; omega
  · refine ⟨a.num.toNat, ?_⟩
    change a.num * (1 : Nat) ≤ (a.num.toNat : Int) * a.den
    have hd := a.den_int_pos
    have hnum : (a.num.toNat : Int) = a.num := by omega
    rw [hnum]
    have h1 : (1 : Int) ≤ a.den := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ a.num)
    omega

theorem Q.exists_invN_lt {q : Q} (hq : (0 : Q) < q) : ∃ N : Nat, Q.invN N < q := by
  have hne : q ≠ 0 := hq.2.symm
  obtain ⟨M, hM⟩ := Q.archimedean q.inv
  refine ⟨M + 1, ?_⟩
  have hinv_pos : (0 : Q) < q.inv := by
    rcases Q.le_total 0 q.inv with h1 | h2
    · refine ⟨h1, ?_⟩
      intro h0
      have := Q.mul_inv_cancel hne
      rw [← h0, Q.mul_zero] at this
      exact Q.zero_lt_one.2 this
    · have := Q.mul_le_mul_of_nonneg_left h2 hq.1
      rw [Q.mul_zero, Q.mul_inv_cancel hne] at this
      exact absurd (Q.le_antisymm Q.zero_lt_one.1 this) Q.zero_lt_one.2
  have hlt : Q.ofNat M < Q.ofNat (M + 2) := by
    refine ⟨?_, ?_⟩
    · change (M : Int) * (1 : Nat) ≤ ((M + 2 : Nat) : Int) * (1 : Nat); omega
    · intro h; have heq := Quotient.exact h
      change (M : Int) * (1 : Nat) = ((M + 2 : Nat) : Int) * (1 : Nat) at heq; omega
  have h1 : q.inv < Q.ofNat (M + 2) := by
    refine ⟨Q.le_trans hM hlt.1, ?_⟩
    intro heq; rw [heq] at hM
    exact hlt.2 (Q.le_antisymm hlt.1 hM)
  have hprod : Q.invN (M + 1) * Q.ofNat (M + 2) = 1 := by
    apply Quotient.sound
    change (1 * ((M + 2 : Nat) : Int)) * (1 : Nat) = 1 * ((M + 2) * 1 : Nat); omega
  have h2 : Q.invN (M + 1) * q.inv ≤ Q.invN (M + 1) * Q.ofNat (M + 2) :=
    Q.mul_le_mul_of_nonneg_left h1.1 (Q.invN_nonneg _)
  rw [hprod] at h2
  have h3 := Q.mul_le_mul_of_nonneg_right h2 hq.1
  rw [Q.one_mul, Q.mul_assoc, Q.mul_comm q.inv q, Q.mul_inv_cancel hne, Q.mul_one] at h3
  refine ⟨h3, ?_⟩
  intro heq
  rw [← heq] at h1
  have hinv_eq : (Q.invN (M + 1)).inv = Q.ofNat (M + 2) := by
    apply Quotient.sound
    change (((M + 2 : Nat) : Int)) * (1 : Nat) = ((M + 2 : Nat) : Int) * ((1 : Int).toNat : Int)
    rfl
  rw [hinv_eq] at h1
  exact h1.2 rfl

def Q.pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => Q.pow a n * a

instance : NatCast Q := ⟨Q.ofNat⟩
instance : IntCast Q := ⟨Q.ofInt⟩
instance : SMul Nat Q := ⟨fun n a => Q.ofNat n * a⟩
instance : SMul Int Q := ⟨fun i a => Q.ofInt i * a⟩
instance : HPow Q Nat Q := ⟨Q.pow⟩

theorem Q.ofInt_neg (i : Int) : Q.ofInt (-i) = -Q.ofInt i := by
  apply Quotient.sound; change (-i) * (1 : Nat) = (-i) * (1 : Nat); rfl

theorem Q.ofNat_succ (n : Nat) : Q.ofNat (n + 1) = Q.ofNat n + 1 := by
  apply Quotient.sound
  change ((n + 1 : Nat) : Int) * (1 * 1 : Nat) = ((n : Int) * (1 : Nat) + 1 * (1 : Nat)) * (1 : Nat)
  omega

instance : Lean.Grind.CommRing Q where
  add_zero := Q.add_zero
  add_comm := Q.add_comm
  add_assoc := Q.add_assoc
  mul_assoc := Q.mul_assoc
  mul_one := Q.mul_one
  one_mul := Q.one_mul
  left_distrib := Q.left_distrib
  right_distrib := Q.right_distrib
  zero_mul := Q.zero_mul
  mul_zero := Q.mul_zero
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := Q.ofNat_succ
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := Q.neg_add_cancel
  sub_eq_add_neg := Q.sub_eq_add_neg
  neg_zsmul i a := by
    change Q.ofInt (-i) * a = -(Q.ofInt i * a)
    rw [Q.ofInt_neg, Q.neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg := Q.ofInt_neg
  mul_comm := Q.mul_comm

theorem Q.invN_add_le (k : Nat) : Q.invN (2 * k + 1) + Q.invN (2 * k + 1) ≤ Q.invN k := by
  change ((1 : Int) * ((2 * k + 2 : Nat) : Int) + 1 * ((2 * k + 2 : Nat) : Int)) * ((k + 1 : Nat) : Int) ≤
         1 * (((2 * k + 2) * (2 * k + 2) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem Q.invN_mul_le (M k : Nat) : Q.ofNat M * Q.invN (M * (k + 1)) ≤ Q.invN k := by
  change ((M : Int) * 1) * ((k + 1 : Nat) : Int) ≤ 1 * ((1 * (M * (k + 1) + 1) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem Q.le_of_forall_add_invN {a b : Q} (h : ∀ k : Nat, a ≤ b + Q.invN k) : a ≤ b := by
  exact Classical.byContradiction fun hnot => by
    have hlt : b < a := by
      rcases Q.le_total a b with h1 | h2
      · exact absurd h1 hnot
      · exact ⟨h2, fun heq => hnot (heq ▸ Q.le_refl a)⟩
    have hpos : (0 : Q) < a - b := by
      refine ⟨Q.le_iff_sub_nonneg.mp hlt.1, ?_⟩
      intro heq; apply hlt.2
      have : a - b = 0 := heq.symm
      grind
    obtain ⟨k, hk⟩ := Q.exists_invN_lt hpos
    have hle := h k
    have h1 : a - b ≤ Q.invN k := by
      have := Q.add_le_add_right hle (-b)
      have hL : a + -b = a - b := rfl
      have hR : b + Q.invN k + -b = Q.invN k := by grind
      rw [hL, hR] at this; exact this
    exact hk.2 (Q.le_antisymm hk.1 h1)

/-! ============================================================================
    PART 2: Constructed Real Numbers (Cauchy Sequences over Q) & PolyIVT
    ============================================================================ -/

def IsCauchy (f : Nat → Q) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → Q.abs (f m - f n) ≤ Q.invN k

structure PreReal where
  seq : Nat → Q
  cauchy : IsCauchy seq

def PreReal.equiv (f g : PreReal) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → Q.abs (f.seq n - g.seq n) ≤ Q.invN k

theorem PreReal.equiv_refl (f : PreReal) : PreReal.equiv f f := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  have h0 : f.seq n - f.seq n = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

theorem PreReal.equiv_symm {f g : PreReal} (h : PreReal.equiv f g) : PreReal.equiv g f := by
  intro k; obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem PreReal.equiv_trans {f g h : PreReal} (h1 : PreReal.equiv f g) (h2 : PreReal.equiv g h) :
    PreReal.equiv f h := by
  intro k
  obtain ⟨N1, hN1⟩ := h1 (2 * k + 1)
  obtain ⟨N2, hN2⟩ := h2 (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hsplit : f.seq n - h.seq n = (f.seq n - g.seq n) + (g.seq n - h.seq n) := by grind
  rw [hsplit]
  apply Q.le_trans (Q.abs_add_le _ _)
  apply Q.le_trans (Q.add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                                 (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)))
  exact Q.invN_add_le k

instance PreReal.setoid : Setoid PreReal where
  r := PreReal.equiv
  iseqv := ⟨PreReal.equiv_refl, PreReal.equiv_symm, PreReal.equiv_trans⟩

def Real : Type := Quotient PreReal.setoid

def PreReal.const (q : Q) : PreReal where
  seq _ := q
  cauchy k := ⟨0, fun _ _ _ _ => by
    have : q - q = 0 := by grind
    rw [this]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]⟩

def Real.ofQ (q : Q) : Real := Quotient.mk PreReal.setoid (PreReal.const q)
def Real.ofInt (i : Int) : Real := Real.ofQ (Q.ofInt i)
def Real.ofNat (n : Nat) : Real := Real.ofQ (Q.ofNat n)

instance : Zero Real := ⟨Real.ofQ 0⟩
instance : One Real := ⟨Real.ofQ 1⟩
instance (n : Nat) : OfNat Real n := ⟨Real.ofNat n⟩
instance : NatCast Real := ⟨Real.ofNat⟩
instance : IntCast Real := ⟨Real.ofInt⟩

theorem PreReal.bounded (f : PreReal) : ∃ M : Nat, 1 ≤ M ∧ ∀ n, Q.abs (f.seq n) ≤ Q.ofNat M := by
  obtain ⟨N, hN⟩ := f.cauchy 0
  -- Find max of |f(0)|, ..., |f(N)| + 1
  have hfin : ∀ m : Nat, ∃ B : Nat, ∀ j, j ≤ m → Q.abs (f.seq j) ≤ Q.ofNat B := by
    intro m; induction m with
    | zero =>
      obtain ⟨B, hB⟩ := Q.archimedean (Q.abs (f.seq 0))
      refine ⟨B, fun j hj => ?_⟩
      have h0 : j = 0 := by omega
      rw [h0]; exact hB
    | succ m ih =>
      obtain ⟨B1, hB1⟩ := ih
      obtain ⟨B2, hB2⟩ := Q.archimedean (Q.abs (f.seq (m + 1)))
      refine ⟨max B1 B2, fun j hj => ?_⟩
      by_cases hjm : j ≤ m
      · exact Q.le_trans (hB1 j hjm) (by change (B1 : Int) * (1 : Nat) ≤ (max B1 B2 : Nat) * (1 : Nat); omega)
      · have hjm' : j = m + 1 := by omega
        rw [hjm']
        exact Q.le_trans hB2 (by change (B2 : Int) * (1 : Nat) ≤ (max B1 B2 : Nat) * (1 : Nat); omega)
  obtain ⟨B, hB⟩ := hfin N
  refine ⟨B + 1, by omega, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hB n hn) (by change (B : Int) * (1 : Nat) ≤ ((B + 1 : Nat) : Int) * (1 : Nat); omega)
  · have hge : N ≤ n := by omega
    have h1 := hN n N hge (Nat.le_refl N)
    have hsplit : f.seq n = (f.seq n - f.seq N) + f.seq N := by grind
    rw [hsplit]
    apply Q.le_trans (Q.abs_add_le _ _)
    have hinv0 : Q.invN 0 = 1 := by apply Quotient.sound; change (1 : Int) * (1 : Nat) = 1 * (1 : Nat); rfl
    rw [hinv0] at h1
    have hadd := Q.add_le_add h1 (hB N (Nat.le_refl N))
    rw [Q.ofNat_succ, Q.add_comm (Q.ofNat B) 1]
    exact hadd

def PreReal.add (f g : PreReal) : PreReal where
  seq n := f.seq n + g.seq n
  cauchy k := by
    obtain ⟨N1, hN1⟩ := f.cauchy (2 * k + 1)
    obtain ⟨N2, hN2⟩ := g.cauchy (2 * k + 1)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hsplit : (f.seq m + g.seq m) - (f.seq n + g.seq n) =
                  (f.seq m - f.seq n) + (g.seq m - g.seq n) := by grind
    rw [hsplit]
    apply Q.le_trans (Q.abs_add_le _ _)
    apply Q.le_trans (Q.add_le_add
      (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)))
    exact Q.invN_add_le k

def PreReal.neg (f : PreReal) : PreReal where
  seq n := -f.seq n
  cauchy k := by
    obtain ⟨N, hN⟩ := f.cauchy k
    refine ⟨N, fun m n hm hn => ?_⟩
    have h1 : -f.seq m - -f.seq n = -(f.seq m - f.seq n) := by grind
    rw [h1, Q.abs_neg]; exact hN m n hm hn

def PreReal.mul (f g : PreReal) : PreReal where
  seq n := f.seq n * g.seq n
  cauchy k := by
    obtain ⟨Mf, _, hMf⟩ := f.bounded
    obtain ⟨Mg, _, hMg⟩ := g.bounded
    obtain ⟨N1, hN1⟩ := f.cauchy (Mg * (2 * k + 2))
    obtain ⟨N2, hN2⟩ := g.cauchy (Mf * (2 * k + 2))
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hsplit : f.seq m * g.seq m - f.seq n * g.seq n =
                  f.seq m * (g.seq m - g.seq n) + (f.seq m - f.seq n) * g.seq n := by grind
    rw [hsplit]
    apply Q.le_trans (Q.abs_add_le _ _)
    rw [Q.abs_mul, Q.abs_mul]
    have h1 : Q.abs (f.seq m) * Q.abs (g.seq m - g.seq n) ≤ Q.invN (2 * k + 1) := by
      apply Q.le_trans (Q.mul_le_mul_of_nonneg_right (hMf m) (Q.abs_nonneg _))
      apply Q.le_trans (Q.mul_le_mul_of_nonneg_left
        (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
        (by change (0 : Int) * (1 : Nat) ≤ (Mf : Int) * (1 : Nat); omega))
      exact Q.invN_mul_le Mf (2 * k + 1)
    have h2 : Q.abs (f.seq m - f.seq n) * Q.abs (g.seq n) ≤ Q.invN (2 * k + 1) := by
      rw [Q.mul_comm]
      apply Q.le_trans (Q.mul_le_mul_of_nonneg_right (hMg n) (Q.abs_nonneg _))
      apply Q.le_trans (Q.mul_le_mul_of_nonneg_left
        (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
        (by change (0 : Int) * (1 : Nat) ≤ (Mg : Int) * (1 : Nat); omega))
      exact Q.invN_mul_le Mg (2 * k + 1)
    exact Q.le_trans (Q.add_le_add h1 h2) (Q.invN_add_le k)

theorem PreReal.add_equiv {f1 f2 g1 g2 : PreReal} (hf : f1 ≈ f2) (hg : g1 ≈ g2) :
    PreReal.add f1 g1 ≈ PreReal.add f2 g2 := by
  intro k
  obtain ⟨N1, hN1⟩ := hf (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hg (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change Q.abs ((f1.seq n + g1.seq n) - (f2.seq n + g2.seq n)) ≤ Q.invN k
  have hsplit : (f1.seq n + g1.seq n) - (f2.seq n + g2.seq n) =
                (f1.seq n - f2.seq n) + (g1.seq n - g2.seq n) := by grind
  rw [hsplit]
  apply Q.le_trans (Q.abs_add_le _ _)
  exact Q.le_trans (Q.add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                                 (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))) (Q.invN_add_le k)

theorem PreReal.neg_equiv {f g : PreReal} (h : f ≈ g) : PreReal.neg f ≈ PreReal.neg g := by
  intro k; obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (-f.seq n - -g.seq n) ≤ Q.invN k
  have h1 : -f.seq n - -g.seq n = -(f.seq n - g.seq n) := by grind
  rw [h1, Q.abs_neg]; exact hN n hn

theorem PreReal.mul_equiv {f1 f2 g1 g2 : PreReal} (hf : f1 ≈ f2) (hg : g1 ≈ g2) :
    PreReal.mul f1 g1 ≈ PreReal.mul f2 g2 := by
  intro k
  obtain ⟨Mf, _, hMf⟩ := f1.bounded
  obtain ⟨Mg, _, hMg⟩ := g2.bounded
  obtain ⟨N1, hN1⟩ := hf (Mg * (2 * k + 2))
  obtain ⟨N2, hN2⟩ := hg (Mf * (2 * k + 2))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change Q.abs (f1.seq n * g1.seq n - f2.seq n * g2.seq n) ≤ Q.invN k
  have hsplit : f1.seq n * g1.seq n - f2.seq n * g2.seq n =
                f1.seq n * (g1.seq n - g2.seq n) + (f1.seq n - f2.seq n) * g2.seq n := by grind
  rw [hsplit]
  apply Q.le_trans (Q.abs_add_le _ _)
  rw [Q.abs_mul, Q.abs_mul]
  have h1 : Q.abs (f1.seq n) * Q.abs (g1.seq n - g2.seq n) ≤ Q.invN (2 * k + 1) := by
    apply Q.le_trans (Q.mul_le_mul_of_nonneg_right (hMf n) (Q.abs_nonneg _))
    apply Q.le_trans (Q.mul_le_mul_of_nonneg_left
      (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
      (by change (0 : Int) * (1 : Nat) ≤ (Mf : Int) * (1 : Nat); omega))
    exact Q.invN_mul_le Mf (2 * k + 1)
  have h2 : Q.abs (f1.seq n - f2.seq n) * Q.abs (g2.seq n) ≤ Q.invN (2 * k + 1) := by
    rw [Q.mul_comm]
    apply Q.le_trans (Q.mul_le_mul_of_nonneg_right (hMg n) (Q.abs_nonneg _))
    apply Q.le_trans (Q.mul_le_mul_of_nonneg_left
      (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
      (by change (0 : Int) * (1 : Nat) ≤ (Mg : Int) * (1 : Nat); omega))
    exact Q.invN_mul_le Mg (2 * k + 1)
  exact Q.le_trans (Q.add_le_add h1 h2) (Q.invN_add_le k)

def Real.add : Real → Real → Real := Quotient.lift₂ (fun f g => Quotient.mk _ (PreReal.add f g))
  (fun _ _ _ _ hf hg => Quotient.sound (PreReal.add_equiv hf hg))
def Real.neg : Real → Real := Quotient.lift (fun f => Quotient.mk _ (PreReal.neg f))
  (fun _ _ h => Quotient.sound (PreReal.neg_equiv h))
def Real.sub (a b : Real) : Real := Real.add a (Real.neg b)
def Real.mul : Real → Real → Real := Quotient.lift₂ (fun f g => Quotient.mk _ (PreReal.mul f g))
  (fun _ _ _ _ hf hg => Quotient.sound (PreReal.mul_equiv hf hg))

instance : Add Real := ⟨Real.add⟩
instance : Neg Real := ⟨Real.neg⟩
instance : Sub Real := ⟨Real.sub⟩
instance : Mul Real := ⟨Real.mul⟩

def Real.pow (a : Real) : Nat → Real
  | 0 => 1
  | n + 1 => Real.pow a n * a

instance : HPow Real Nat Real := ⟨Real.pow⟩
instance : SMul Nat Real := ⟨fun n a => Real.ofNat n * a⟩
instance : SMul Int Real := ⟨fun i a => Real.ofInt i * a⟩

theorem Real.ofQ_add (a b : Q) : Real.ofQ (a + b) = Real.ofQ a + Real.ofQ b := by
  apply Quotient.sound; exact PreReal.equiv_refl _
theorem Real.ofQ_neg (a : Q) : Real.ofQ (-a) = -Real.ofQ a := by
  apply Quotient.sound; exact PreReal.equiv_refl _
theorem Real.ofQ_mul (a b : Q) : Real.ofQ (a * b) = Real.ofQ a * Real.ofQ b := by
  apply Quotient.sound; exact PreReal.equiv_refl _

theorem Real.add_comm (a b : Real) : a + b = b + a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((f.seq n + g.seq n) - (g.seq n + f.seq n)) ≤ Q.invN k
  have h0 : (f.seq n + g.seq n) - (g.seq n + f.seq n) = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

theorem Real.add_assoc (a b c : Real) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((f.seq n + g.seq n) + h.seq n) - (f.seq n + (g.seq n + h.seq n))) ≤ Q.invN k
  have h0 : ((f.seq n + g.seq n) + h.seq n) - (f.seq n + (g.seq n + h.seq n)) = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

theorem Real.add_zero (a : Real) : a + 0 = a := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((f.seq n + 0) - f.seq n) ≤ Q.invN k
  have h0 : (f.seq n + 0) - f.seq n = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

theorem Real.neg_add_cancel (a : Real) : (-a) + a = 0 := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((-f.seq n + f.seq n) - 0) ≤ Q.invN k
  have h0 : (-f.seq n + f.seq n) - 0 = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

theorem Real.mul_comm (a b : Real) : a * b = b * a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (f.seq n * g.seq n - g.seq n * f.seq n) ≤ Q.invN k
  have h0 : f.seq n * g.seq n - g.seq n * f.seq n = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

theorem Real.mul_assoc (a b c : Real) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((f.seq n * g.seq n) * h.seq n - f.seq n * (g.seq n * h.seq n)) ≤ Q.invN k
  have h0 : (f.seq n * g.seq n) * h.seq n - f.seq n * (g.seq n * h.seq n) = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

theorem Real.mul_one (a : Real) : a * 1 = a := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (f.seq n * 1 - f.seq n) ≤ Q.invN k
  have h0 : f.seq n * 1 - f.seq n = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

theorem Real.left_distrib (a b c : Real) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (f.seq n * (g.seq n + h.seq n) - (f.seq n * g.seq n + f.seq n * h.seq n)) ≤ Q.invN k
  have h0 : f.seq n * (g.seq n + h.seq n) - (f.seq n * g.seq n + f.seq n * h.seq n) = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

theorem Real.zero_mul (a : Real) : 0 * a = 0 := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (0 * f.seq n - 0) ≤ Q.invN k
  have h0 : (0 : Q) * f.seq n - 0 = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

instance : Lean.Grind.CommRing Real where
  add_zero := Real.add_zero
  add_comm := Real.add_comm
  add_assoc := Real.add_assoc
  mul_assoc := Real.mul_assoc
  mul_one := Real.mul_one
  one_mul a := by rw [Real.mul_comm, Real.mul_one]
  left_distrib := Real.left_distrib
  right_distrib a b c := by rw [Real.mul_comm, Real.left_distrib, Real.mul_comm c, Real.mul_comm c]
  zero_mul := Real.zero_mul
  mul_zero a := by rw [Real.mul_comm, Real.zero_mul]
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change Real.ofQ (Q.ofNat (n + 1)) = Real.ofQ (Q.ofNat n) + Real.ofQ 1
    rw [Q.ofNat_succ, Real.ofQ_add]
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := Real.neg_add_cancel
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    change Real.ofQ (Q.ofInt (-i)) * a = -(Real.ofQ (Q.ofInt i) * a)
    rw [Q.ofInt_neg, Real.ofQ_neg]
    have : (-Real.ofQ (Q.ofInt i)) * a + Real.ofQ (Q.ofInt i) * a = 0 := by
      rw [Real.mul_comm (-Real.ofQ _), Real.mul_comm (Real.ofQ _), ← Real.left_distrib,
          Real.neg_add_cancel, Real.mul_comm, Real.zero_mul]
    calc (-Real.ofQ (Q.ofInt i)) * a
        = (-Real.ofQ (Q.ofInt i)) * a + 0 := (Real.add_zero _).symm
      _ = (-Real.ofQ (Q.ofInt i)) * a + (Real.ofQ (Q.ofInt i) * a + -(Real.ofQ (Q.ofInt i) * a)) := by
          rw [Real.add_comm (Real.ofQ _ * a), Real.neg_add_cancel]
      _ = ((-Real.ofQ (Q.ofInt i)) * a + Real.ofQ (Q.ofInt i) * a) + -(Real.ofQ (Q.ofInt i) * a) :=
          (Real.add_assoc _ _ _).symm
      _ = 0 + -(Real.ofQ (Q.ofInt i) * a) := by rw [this]
      _ = -(Real.ofQ (Q.ofInt i) * a) := by rw [Real.add_comm, Real.add_zero]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg i := by change Real.ofQ (Q.ofInt (-i)) = -Real.ofQ (Q.ofInt i); rw [Q.ofInt_neg, Real.ofQ_neg]
  mul_comm := Real.mul_comm

/-! ### Order, division, and bisection completeness for Real -/

def PreReal.le (f g : PreReal) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n → f.seq n ≤ g.seq n + Q.invN k

theorem PreReal.le_equiv {f1 f2 g1 g2 : PreReal} (hf : f1 ≈ f2) (hg : g1 ≈ g2) :
    PreReal.le f1 g1 ↔ PreReal.le f2 g2 := by
  have dir : ∀ {a1 a2 b1 b2 : PreReal}, a1 ≈ a2 → b1 ≈ b2 → PreReal.le a1 b1 → PreReal.le a2 b2 := by
    intro a1 a2 b1 b2 ha hb hle k
    obtain ⟨N1, hN1⟩ := ha (4 * k + 3)
    obtain ⟨N2, hN2⟩ := hb (4 * k + 3)
    obtain ⟨N3, hN3⟩ := hle (2 * k + 1)
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
    have ha' := (Q.abs_le.mp (hN1 n hn1)).1
    have hb' := (Q.abs_le.mp (hN2 n hn2)).2
    have hle' := hN3 n hn3
    -- a2 n ≤ a1 n + invN (4k+3), b1 n ≤ b2 n + invN (4k+3), a1 n ≤ b1 n + invN (2k+1)
    have hinv : Q.invN (4 * k + 3) + Q.invN (4 * k + 3) ≤ Q.invN (2 * k + 1) := by
      have := Q.invN_add_le (2 * k + 1)
      have heq : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
      rwa [heq] at this
    have h1 : a2.seq n ≤ a1.seq n + Q.invN (4 * k + 3) := by
      have := Q.add_le_add_right ha' (a2.seq n + Q.invN (4 * k + 3))
      have hL : -Q.invN (4 * k + 3) + (a2.seq n + Q.invN (4 * k + 3)) = a2.seq n := by grind
      have hR : a1.seq n - a2.seq n + (a2.seq n + Q.invN (4 * k + 3)) = a1.seq n + Q.invN (4 * k + 3) := by grind
      rwa [hL, hR] at this
    have h2 : b1.seq n ≤ b2.seq n + Q.invN (4 * k + 3) := by
      have := Q.add_le_add_right hb' (b2.seq n)
      have hL : b1.seq n - b2.seq n + b2.seq n = b1.seq n := by grind
      have hR : Q.invN (4 * k + 3) + b2.seq n = b2.seq n + Q.invN (4 * k + 3) := by grind
      rwa [hL, hR] at this
    have h3 : a2.seq n ≤ b2.seq n + (Q.invN (2 * k + 1) + (Q.invN (4 * k + 3) + Q.invN (4 * k + 3))) := by
      have s1 := Q.le_trans h1 (Q.add_le_add_right hle' (Q.invN (4 * k + 3)))
      have s2 := Q.le_trans s1 (Q.add_le_add_right (Q.add_le_add_right h2 (Q.invN (2 * k + 1))) (Q.invN (4 * k + 3)))
      have hR : b2.seq n + Q.invN (4 * k + 3) + Q.invN (2 * k + 1) + Q.invN (4 * k + 3) =
                b2.seq n + (Q.invN (2 * k + 1) + (Q.invN (4 * k + 3) + Q.invN (4 * k + 3))) := by grind
      rwa [hR] at s2
    have h4 : Q.invN (2 * k + 1) + (Q.invN (4 * k + 3) + Q.invN (4 * k + 3)) ≤ Q.invN k :=
      Q.le_trans (Q.add_le_add (Q.le_refl _) hinv) (Q.invN_add_le k)
    exact Q.le_trans h3 (Q.add_le_add (Q.le_refl _) h4)
  exact ⟨dir hf hg, dir (PreReal.equiv_symm hf) (PreReal.equiv_symm hg)⟩

def Real.le : Real → Real → Prop := Quotient.lift₂ PreReal.le
  (fun _ _ _ _ hf hg => propext (PreReal.le_equiv hf hg))
def Real.lt (a b : Real) : Prop := Real.le a b ∧ a ≠ b

instance : LE Real := ⟨Real.le⟩
instance : LT Real := ⟨Real.lt⟩

noncomputable def Real.abs (a : Real) : Real :=
  open Classical in if 0 ≤ a then a else -a

theorem Real.le_refl (a : Real) : a ≤ a := by
  induction a using Quotient.ind with | _ f =>
  intro k; refine ⟨0, fun n _ => ?_⟩
  have h := Q.add_le_add (Q.le_refl (f.seq n)) (Q.invN_nonneg k)
  have hL : f.seq n + 0 = f.seq n := by grind
  rwa [hL] at h

theorem Real.le_trans {a b c : Real} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  intro k
  obtain ⟨N1, hN1⟩ := h1 (2 * k + 1)
  obtain ⟨N2, hN2⟩ := h2 (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have s3 := Q.le_trans s1 (Q.add_le_add_right s2 (Q.invN (2 * k + 1)))
  have hR : h.seq n + Q.invN (2 * k + 1) + Q.invN (2 * k + 1) =
            h.seq n + (Q.invN (2 * k + 1) + Q.invN (2 * k + 1)) := by grind
  rw [hR] at s3
  exact Q.le_trans s3 (Q.add_le_add (Q.le_refl _) (Q.invN_add_le k))

theorem Real.le_antisymm {a b : Real} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply Quotient.sound; intro k
  obtain ⟨N1, hN1⟩ := h1 k
  obtain ⟨N2, hN2⟩ := h2 k
  refine ⟨max N1 N2, fun n hn => ?_⟩
  rw [Q.abs_le]
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  constructor
  · have := Q.add_le_add_right s2 (-g.seq n - Q.invN k)
    have hL : g.seq n + (-g.seq n - Q.invN k) = -Q.invN k := by grind
    have hR : f.seq n + Q.invN k + (-g.seq n - Q.invN k) = f.seq n - g.seq n := by grind
    rwa [hL, hR] at this
  · have := Q.add_le_add_right s1 (-g.seq n)
    have hL : f.seq n + -g.seq n = f.seq n - g.seq n := by grind
    have hR : g.seq n + Q.invN k + -g.seq n = Q.invN k := by grind
    rwa [hL, hR] at this

theorem Real.le_total (a b : Real) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  by_cases h : PreReal.le f g
  · exact Or.inl h
  · right
    -- ¬ PreReal.le f g means ∃ k0, ∀ N, ∃ n ≥ N, g.seq n + invN k0 < f.seq n
    have hex : ∃ k0 : Nat, ∀ N : Nat, ∃ n, N ≤ n ∧ g.seq n + Q.invN k0 ≤ f.seq n := by
      exact Classical.byContradiction fun hno => h fun k =>
        Classical.byContradiction fun hnoN => hno ⟨k, fun N =>
          Classical.byContradiction fun hnon => hnoN ⟨N, fun n hn => by
            rcases Q.le_total (f.seq n) (g.seq n + Q.invN k) with h1 | h2
            · exact h1
            · exact absurd ⟨n, hn, h2⟩ hnon⟩⟩
    obtain ⟨k0, hk0⟩ := hex
    intro k
    obtain ⟨Nf, hNf⟩ := f.cauchy (2 * k0 + 1)
    obtain ⟨Ng, hNg⟩ := g.cauchy (2 * k0 + 1)
    obtain ⟨m, hm, hmgf⟩ := hk0 (max Nf Ng)
    refine ⟨max Nf Ng, fun n hn => ?_⟩
    have hf := (Q.abs_le.mp (hNf n m (Nat.le_trans (Nat.le_max_left _ _) hn)
                                     (Nat.le_trans (Nat.le_max_left _ _) hm))).1
    have hg := (Q.abs_le.mp (hNg n m (Nat.le_trans (Nat.le_max_right _ _) hn)
                                     (Nat.le_trans (Nat.le_max_right _ _) hm))).2
    have hinv := Q.invN_add_le k0
    -- g n ≤ g m + invN (2k0+1), f m ≤ f n + invN (2k0+1), g m + invN k0 ≤ f m
    -- => g n ≤ f n ≤ f n + invN k
    have hgn : g.seq n ≤ f.seq n := by
      have s1 : g.seq n ≤ g.seq m + Q.invN (2 * k0 + 1) := by
        have := Q.add_le_add_right hg (g.seq m)
        have hL : g.seq n - g.seq m + g.seq m = g.seq n := by grind
        have hR : Q.invN (2 * k0 + 1) + g.seq m = g.seq m + Q.invN (2 * k0 + 1) := by grind
        rwa [hL, hR] at this
      have s2 : f.seq m ≤ f.seq n + Q.invN (2 * k0 + 1) := by
        have := Q.add_le_add_right hf (f.seq m + Q.invN (2 * k0 + 1))
        have hL : -Q.invN (2 * k0 + 1) + (f.seq m + Q.invN (2 * k0 + 1)) = f.seq m := by grind
        have hR : f.seq n - f.seq m + (f.seq m + Q.invN (2 * k0 + 1)) = f.seq n + Q.invN (2 * k0 + 1) := by grind
        rwa [hL, hR] at this
      have s3 : g.seq n + Q.invN k0 ≤ f.seq n + (Q.invN (2 * k0 + 1) + Q.invN (2 * k0 + 1)) := by
        have t1 := Q.add_le_add_right s1 (Q.invN k0)
        have t2 : g.seq m + Q.invN (2 * k0 + 1) + Q.invN k0 = (g.seq m + Q.invN k0) + Q.invN (2 * k0 + 1) := by grind
        rw [t2] at t1
        have t3 := Q.le_trans t1 (Q.add_le_add_right hmgf (Q.invN (2 * k0 + 1)))
        have t4 := Q.le_trans t3 (Q.add_le_add_right s2 (Q.invN (2 * k0 + 1)))
        have t5 : f.seq n + Q.invN (2 * k0 + 1) + Q.invN (2 * k0 + 1) =
                  f.seq n + (Q.invN (2 * k0 + 1) + Q.invN (2 * k0 + 1)) := by grind
        rwa [t5] at t4
      have s4 := Q.le_trans s3 (Q.add_le_add (Q.le_refl _) hinv)
      have s5 := Q.add_le_add_right s4 (-Q.invN k0)
      have hL : g.seq n + Q.invN k0 + -Q.invN k0 = g.seq n := by grind
      have hR : f.seq n + Q.invN k0 + -Q.invN k0 = f.seq n := by grind
      rwa [hL, hR] at s5
    have := Q.add_le_add hgn (Q.invN_nonneg k)
    have hL : g.seq n + 0 = g.seq n := by grind
    rwa [hL] at this

theorem Real.add_le_add_right {a b : Real} (h : a ≤ b) (c : Real) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ r =>
  intro k; obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  change f.seq n + r.seq n ≤ g.seq n + r.seq n + Q.invN k
  have s := Q.add_le_add_right (hN n hn) (r.seq n)
  have hR : g.seq n + Q.invN k + r.seq n = g.seq n + r.seq n + Q.invN k := by grind
  rwa [hR] at s

theorem Real.mul_nonneg {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  obtain ⟨Mf, _, hMf⟩ := f.bounded
  obtain ⟨Mg, _, hMg⟩ := g.bounded
  intro k
  obtain ⟨N1, hN1⟩ := ha ((Mg + 1) * (2 * k + 2))
  obtain ⟨N2, hN2⟩ := hb (Mf * (2 * k + 2))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change 0 ≤ f.seq n * g.seq n + Q.invN k
  have s1 : 0 ≤ f.seq n + Q.invN ((Mg + 1) * (2 * k + 2)) :=
    hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 : 0 ≤ g.seq n + Q.invN (Mf * (2 * k + 2)) :=
    hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hprod : 0 ≤ (f.seq n + Q.invN ((Mg + 1) * (2 * k + 2))) *
                   (g.seq n + Q.invN (Mf * (2 * k + 2))) := Q.mul_nonneg s1 s2
  have hfg : (f.seq n + Q.invN ((Mg + 1) * (2 * k + 2))) * (g.seq n + Q.invN (Mf * (2 * k + 2))) =
             f.seq n * g.seq n + (f.seq n * Q.invN (Mf * (2 * k + 2)) +
             Q.invN ((Mg + 1) * (2 * k + 2)) * (g.seq n + Q.invN (Mf * (2 * k + 2)))) := by grind
  rw [hfg] at hprod
  have hf_le : f.seq n ≤ Q.ofNat Mf := Q.le_trans (Q.le_abs_self _) (hMf n)
  have hg_le : g.seq n ≤ Q.ofNat Mg := Q.le_trans (Q.le_abs_self _) (hMg n)
  have hinv_le1 : Q.invN (Mf * (2 * k + 2)) ≤ 1 := by
    have h0 : Q.invN 0 = 1 := by apply Quotient.sound; change (1 : Int) * (1 : Nat) = 1 * (1 : Nat); rfl
    rw [← h0]; exact Q.invN_anti (Nat.zero_le _)
  have hg_plus : g.seq n + Q.invN (Mf * (2 * k + 2)) ≤ Q.ofNat (Mg + 1) := by
    rw [Q.ofNat_succ]; exact Q.add_le_add hg_le hinv_le1
  have h1 : f.seq n * Q.invN (Mf * (2 * k + 2)) ≤ Q.invN (2 * k + 1) :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_right hf_le (Q.invN_nonneg _)) (Q.invN_mul_le Mf (2 * k + 1))
  have h2 : Q.invN ((Mg + 1) * (2 * k + 2)) * (g.seq n + Q.invN (Mf * (2 * k + 2))) ≤ Q.invN (2 * k + 1) := by
    apply Q.le_trans (Q.mul_le_mul_of_nonneg_left hg_plus (Q.invN_nonneg _))
    rw [Q.mul_comm]
    exact Q.invN_mul_le (Mg + 1) (2 * k + 1)
  have h3 := Q.le_trans (Q.add_le_add h1 h2) (Q.invN_add_le k)
  exact Q.le_trans hprod (Q.add_le_add (Q.le_refl _) h3)

theorem Real.ofQ_le {a b : Q} : Real.ofQ a ≤ Real.ofQ b ↔ a ≤ b := by
  constructor
  · intro h; apply Q.le_of_forall_add_invN; intro k
    obtain ⟨N, hN⟩ := h k; exact hN N (Nat.le_refl N)
  · intro h k; refine ⟨0, fun _ _ => ?_⟩
    have := Q.add_le_add h (Q.invN_nonneg k)
    have hL : a + 0 = a := by grind
    rwa [hL] at this

theorem Real.zero_lt_one : (0 : Real) < 1 := by
  refine ⟨Real.ofQ_le.mpr Q.zero_lt_one.1, ?_⟩
  intro h
  have h1 : (1 : Real) ≤ 0 := h ▸ Real.le_refl 0
  exact Q.zero_lt_one.2 (Q.le_antisymm Q.zero_lt_one.1 (Real.ofQ_le.mp h1))

theorem Real.le_iff_sub_nonneg {a b : Real} : a ≤ b ↔ 0 ≤ b - a := by
  constructor <;> intro h
  · have h1 := Real.add_le_add_right h (-a)
    have hL : a + -a = 0 := by grind
    have hR : b + -a = b - a := by grind
    rwa [hL, hR] at h1
  · have h1 := Real.add_le_add_right h a
    have hL : 0 + a = a := by grind
    have hR : b - a + a = b := by grind
    rwa [hL, hR] at h1

theorem Real.neg_le_neg {a b : Real} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Real.add_le_add_right h ((-a) + (-b))
  have hL : a + (-a + -b) = -b := by grind
  have hR : b + (-a + -b) = -a := by grind
  rwa [hL, hR] at h1

theorem Real.add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  apply Real.le_trans (Real.add_le_add_right h1 c)
  rw [Real.add_comm b c, Real.add_comm b d]
  exact Real.add_le_add_right h2 b

theorem Real.mul_le_mul_of_nonneg_left {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [Real.le_iff_sub_nonneg] at h ⊢
  have heq : c * b - c * a = c * (b - a) := by grind
  rw [heq]; exact Real.mul_nonneg hc h

theorem Real.mul_le_mul_of_nonneg_right {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Real.mul_comm a c, Real.mul_comm b c]; exact Real.mul_le_mul_of_nonneg_left h hc

theorem Real.lt_of_le_of_lt {a b c : Real} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨Real.le_trans h1 h2.1, fun heq => h2.2 (Real.le_antisymm h2.1 (heq ▸ h1))⟩

theorem Real.lt_of_lt_of_le {a b c : Real} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨Real.le_trans h1.1 h2, fun heq => h1.2 (Real.le_antisymm h1.1 (heq ▸ h2))⟩

theorem Real.lt_trans {a b c : Real} (h1 : a < b) (h2 : b < c) : a < c :=
  Real.lt_of_lt_of_le h1 h2.1

theorem Real.not_le {a b : Real} : ¬ a ≤ b ↔ b < a := by
  constructor
  · intro h
    rcases Real.le_total a b with h1 | h2
    · exact absurd h1 h
    · exact ⟨h2, fun heq => h (heq ▸ Real.le_refl a)⟩
  · intro h hle; exact h.2 (Real.le_antisymm h.1 hle)

theorem Real.not_lt {a b : Real} : ¬ a < b ↔ b ≤ a := by
  constructor
  · intro h
    rcases Real.le_total b a with h1 | h2
    · exact h1
    · by_cases heq : a = b
      · rw [heq]; exact Real.le_refl b
      · exact absurd ⟨h2, heq⟩ h
  · intro h hlt; exact hlt.2 (Real.le_antisymm hlt.1 h)

theorem Real.abs_nonneg (a : Real) : 0 ≤ Real.abs a := by
  unfold Real.abs; split
  · assumption
  · rename_i h
    have ha := (Real.not_le.mp h).1
    have := Real.neg_le_neg ha
    have h0 : -(0 : Real) = 0 := by grind
    rwa [h0] at this

theorem Real.abs_neg (a : Real) : Real.abs (-a) = Real.abs a := by
  unfold Real.abs
  by_cases h : 0 ≤ a
  · by_cases h' : 0 ≤ -a
    · have ha : a ≤ 0 := by
        have hneg := Real.neg_le_neg h'
        have h1 : -(-a) = a := by grind
        have h2 : -(0 : Real) = 0 := by grind
        rwa [h1, h2] at hneg
      have ha0 : a = 0 := Real.le_antisymm ha h
      have h0 : -(0 : Real) = 0 := by grind
      simp [ha0, h0]
    · have h1 : -(-a) = a := by grind
      simp [h, h', h1]
  · have ha := (Real.not_le.mp h).1
    have h' : 0 ≤ -a := by
      have hneg := Real.neg_le_neg ha
      have h0 : -(0 : Real) = 0 := by grind
      rwa [h0] at hneg
    simp [h, h']

theorem Real.le_abs_self (a : Real) : a ≤ Real.abs a := by
  unfold Real.abs; split
  · exact Real.le_refl a
  · rename_i h
    have ha := (Real.not_le.mp h).1
    have h' : 0 ≤ -a := by
      have hneg := Real.neg_le_neg ha
      have h0 : -(0 : Real) = 0 := by grind
      rwa [h0] at hneg
    exact Real.le_trans ha h'

theorem Real.neg_le_abs_self (a : Real) : -a ≤ Real.abs a := by
  rw [← Real.abs_neg]; exact Real.le_abs_self (-a)

theorem Real.abs_le {a b : Real} : Real.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Real.le_trans (Real.le_abs_self a) h⟩
    have hneg := Real.neg_le_neg (Real.le_trans (Real.neg_le_abs_self a) h)
    have h1 : -(-a) = a := by grind
    rwa [h1] at hneg
  · rintro ⟨h1, h2⟩
    unfold Real.abs; split
    · exact h2
    · have hneg := Real.neg_le_neg h1
      have h3 : -(-b) = b := by grind
      rwa [h3] at hneg

theorem Real.abs_add_le (a b : Real) : Real.abs (a + b) ≤ Real.abs a + Real.abs b := by
  rw [Real.abs_le]
  constructor
  · have h1 : -Real.abs a ≤ a := by
      have hneg := Real.neg_le_neg (Real.neg_le_abs_self a)
      have e : -(-a) = a := by grind
      rwa [e] at hneg
    have h2 : -Real.abs b ≤ b := by
      have hneg := Real.neg_le_neg (Real.neg_le_abs_self b)
      have e : -(-b) = b := by grind
      rwa [e] at hneg
    have hsum := Real.add_le_add h1 h2
    have e : -(Real.abs a + Real.abs b) = -Real.abs a + -Real.abs b := by grind
    rwa [e]
  · exact Real.add_le_add (Real.le_abs_self a) (Real.le_abs_self b)

theorem Real.abs_mul (a b : Real) : Real.abs (a * b) = Real.abs a * Real.abs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab := Real.mul_nonneg ha hb
    unfold Real.abs; simp [ha, hb, hab]
  · have hb' := (Real.not_le.mp hb).1
    have hnb : 0 ≤ -b := by
      have hneg := Real.neg_le_neg hb'
      have e : -(0 : Real) = 0 := by grind
      rwa [e] at hneg
    have hnab : 0 ≤ -(a * b) := by
      have e : -(a * b) = a * (-b) := by grind
      rw [e]; exact Real.mul_nonneg ha hnb
    have hab' : a * b ≤ 0 := by
      have hneg := Real.neg_le_neg hnab
      have e1 : -(-(a * b)) = a * b := by grind
      have e2 : -(0 : Real) = 0 := by grind
      rwa [e1, e2] at hneg
    have e : a * (-b) = -(a * b) := by grind
    by_cases h0 : 0 ≤ a * b
    · have hz : a * b = 0 := Real.le_antisymm hab' h0
      unfold Real.abs; simp [ha, hb, e, hz]; grind
    · unfold Real.abs; simp [ha, hb, h0, e]
  · have ha' := (Real.not_le.mp ha).1
    have hna : 0 ≤ -a := by
      have hneg := Real.neg_le_neg ha'
      have e : -(0 : Real) = 0 := by grind
      rwa [e] at hneg
    have hnab : 0 ≤ -(a * b) := by
      have e : -(a * b) = (-a) * b := by grind
      rw [e]; exact Real.mul_nonneg hna hb
    have hab' : a * b ≤ 0 := by
      have hneg := Real.neg_le_neg hnab
      have e1 : -(-(a * b)) = a * b := by grind
      have e2 : -(0 : Real) = 0 := by grind
      rwa [e1, e2] at hneg
    have e : (-a) * b = -(a * b) := by grind
    by_cases h0 : 0 ≤ a * b
    · have hz : a * b = 0 := Real.le_antisymm hab' h0
      unfold Real.abs; simp [ha, hb, e, hz]; grind
    · unfold Real.abs; simp [ha, hb, h0, e]
  · have ha' := (Real.not_le.mp ha).1
    have hb' := (Real.not_le.mp hb).1
    have hna : 0 ≤ -a := by
      have hneg := Real.neg_le_neg ha'
      have e : -(0 : Real) = 0 := by grind
      rwa [e] at hneg
    have hnb : 0 ≤ -b := by
      have hneg := Real.neg_le_neg hb'
      have e : -(0 : Real) = 0 := by grind
      rwa [e] at hneg
    have hab : 0 ≤ a * b := by
      have e : a * b = (-a) * (-b) := by grind
      rw [e]; exact Real.mul_nonneg hna hnb
    have e : (-a) * (-b) = a * b := by grind
    unfold Real.abs; simp [ha, hb, hab, e]

theorem Real.abs_eq_zero {a : Real} : Real.abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 : Real.abs a ≤ 0 := h ▸ Real.le_refl 0
    have ⟨h2, h3⟩ := Real.abs_le.mp h1
    have h0 : -(0 : Real) = 0 := by grind
    rw [h0] at h2; exact Real.le_antisymm h3 h2
  · intro h; rw [h]; unfold Real.abs; simp [Real.le_refl]

theorem Real.abs_of_nonneg {a : Real} (h : 0 ≤ a) : Real.abs a = a := by
  unfold Real.abs; simp [h]

theorem Real.abs_sub_comm (a b : Real) : Real.abs (a - b) = Real.abs (b - a) := by
  rw [← Real.abs_neg]; congr 1; grind

/-! ### Multiplicative inverse for Real -/

theorem PreReal.not_equiv_zero {f : PreReal} (h : ¬ f ≈ PreReal.const 0) :
    ∃ k N : Nat, ∀ n, N ≤ n → Q.invN k ≤ Q.abs (f.seq n) := by
  have hex : ∃ k0 : Nat, ∀ N : Nat, ∃ n, N ≤ n ∧ Q.invN k0 ≤ Q.abs (f.seq n) := by
    exact Classical.byContradiction fun hno => h fun k =>
      Classical.byContradiction fun hnoN => hno ⟨k, fun N =>
        Classical.byContradiction fun hnon => hnoN ⟨N, fun n hn => by
          change Q.abs (f.seq n - 0) ≤ Q.invN k
          have h0 : f.seq n - 0 = f.seq n := by grind
          rw [h0]
          rcases Q.le_total (Q.abs (f.seq n)) (Q.invN k) with h1 | h2
          · exact h1
          · exact absurd ⟨n, hn, h2⟩ hnon⟩⟩
  obtain ⟨k0, hk0⟩ := hex
  obtain ⟨Nc, hNc⟩ := f.cauchy (2 * k0 + 1)
  obtain ⟨m, hm, hmf⟩ := hk0 Nc
  refine ⟨2 * k0 + 1, Nc, fun n hn => ?_⟩
  have hd := hNc m n hm hn
  have htri : Q.abs (f.seq m) ≤ Q.abs (f.seq m - f.seq n) + Q.abs (f.seq n) := by
    have hs : f.seq m = (f.seq m - f.seq n) + f.seq n := by grind
    conv => lhs; rw [hs]
    exact Q.abs_add_le _ _
  have h1 : Q.invN k0 ≤ Q.invN (2 * k0 + 1) + Q.abs (f.seq n) :=
    Q.le_trans hmf (Q.le_trans htri (Q.add_le_add hd (Q.le_refl _)))
  have h2 : Q.invN (2 * k0 + 1) + Q.invN (2 * k0 + 1) ≤ Q.invN k0 := Q.invN_add_le k0
  have h3 := Q.le_trans h2 h1
  have h4 := Q.add_le_add_right h3 (-Q.invN (2 * k0 + 1))
  have hL : Q.invN (2 * k0 + 1) + Q.invN (2 * k0 + 1) + -Q.invN (2 * k0 + 1) = Q.invN (2 * k0 + 1) := by grind
  have hR : Q.invN (2 * k0 + 1) + Q.abs (f.seq n) + -Q.invN (2 * k0 + 1) = Q.abs (f.seq n) := by grind
  rwa [hL, hR] at h4

theorem Q.inv_pos {a : Q} (ha : (0 : Q) < a) : (0 : Q) < a.inv := by
  have hne : a ≠ 0 := ha.2.symm
  rcases Q.le_total 0 a.inv with h1 | h2
  · refine ⟨h1, fun h0 => ?_⟩
    have := Q.mul_inv_cancel hne; rw [← h0, Q.mul_zero] at this
    exact Q.zero_lt_one.2 this
  · have := Q.mul_le_mul_of_nonneg_left h2 ha.1
    rw [Q.mul_zero, Q.mul_inv_cancel hne] at this
    exact absurd (Q.le_antisymm Q.zero_lt_one.1 this) Q.zero_lt_one.2

theorem Q.inv_le_of_le {a b : Q} (ha : (0 : Q) < a) (hab : a ≤ b) : b.inv ≤ a.inv := by
  have hb : (0 : Q) < b := ⟨Q.le_trans ha.1 hab, fun h => ha.2 (Q.le_antisymm ha.1 (h ▸ hab))⟩
  have h1 := Q.mul_le_mul_of_nonneg_left hab (Q.inv_pos ha).1
  have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos hb).1
  have hL : a.inv * a * b.inv = b.inv := by
    rw [Q.mul_comm a.inv a, Q.mul_inv_cancel ha.2.symm, Q.one_mul]
  have hR : a.inv * b * b.inv = a.inv := by
    rw [Q.mul_assoc, Q.mul_inv_cancel hb.2.symm, Q.mul_one]
  rwa [hL, hR] at h2

theorem Q.abs_inv (a : Q) : Q.abs a.inv = (Q.abs a).inv := by
  by_cases ha : a = 0
  · subst ha
    have h0 : (0 : Q).inv = 0 := by apply Quotient.sound; exact PreQ.equiv_refl _
    unfold Q.abs; simp [Q.le_refl, h0]
  · by_cases hp : 0 ≤ a
    · have hpos : (0 : Q) < a := ⟨hp, fun h => ha h.symm⟩
      have hip : (0 : Q) ≤ a.inv := (Q.inv_pos hpos).1
      unfold Q.abs; simp [hp, hip]
    · have hlt : a < 0 := by
        rcases Q.le_total 0 a with h1 | h2
        · exact absurd h1 hp
        · exact ⟨h2, ha⟩
      have hna : (0 : Q) < -a := by
        refine ⟨by have := Q.neg_le_neg hlt.1; rwa [Q.neg_zero] at this, fun h => ha ?_⟩
        have : -a = 0 := h.symm; grind
      have hinv_neg : (-a).inv = -a.inv := by
        have h1 : (-a) * (-a.inv) = 1 := by
          rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.mul_inv_cancel ha]
        calc (-a).inv = (-a).inv * 1 := (Q.mul_one _).symm
          _ = (-a).inv * ((-a) * (-a.inv)) := by rw [h1]
          _ = ((-a).inv * (-a)) * (-a.inv) := (Q.mul_assoc _ _ _).symm
          _ = 1 * (-a.inv) := by rw [Q.mul_comm (-a).inv, Q.mul_inv_cancel hna.2.symm]
          _ = -a.inv := Q.one_mul _
      have hip := Q.inv_pos hna
      have hle0 : a.inv ≤ 0 := by
        have := Q.neg_le_neg hip.1; rw [hinv_neg, Q.neg_neg, Q.neg_zero] at this; exact this
      have hnot0 : ¬ 0 ≤ a.inv := fun h => hip.2 (by
        have h0 : a.inv = 0 := Q.le_antisymm hle0 h
        rw [hinv_neg, h0, Q.neg_zero])
      unfold Q.abs; simp [hp, hnot0, hinv_neg]

noncomputable def PreReal.inv (f : PreReal) : PreReal :=
  open Classical in
  if h : f ≈ PreReal.const 0 then PreReal.const 0
  else
    let k := Classical.choose (PreReal.not_equiv_zero h)
    let N0 := Classical.choose (Classical.choose_spec (PreReal.not_equiv_zero h))
    have hspec : ∀ n, N0 ≤ n → Q.invN k ≤ Q.abs (f.seq n) :=
      Classical.choose_spec (Classical.choose_spec (PreReal.not_equiv_zero h))
    { seq := fun n => if N0 ≤ n then (f.seq n).inv else 0
      cauchy := fun j => by
        obtain ⟨Nc, hNc⟩ := f.cauchy ((k + 1) * (k + 1) * (j + 1))
        refine ⟨max N0 Nc, fun m n hm hn => ?_⟩
        have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
        have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
        have hmc : Nc ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
        have hnc : Nc ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
        simp only [hm0, hn0, ↓reduceIte]
        have hfm : f.seq m ≠ 0 := fun hz => by
          have := hspec m hm0; rw [hz] at this
          have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
          rw [h0] at this; exact (Q.invN_pos k).2 (Q.le_antisymm (Q.invN_nonneg k) this)
        have hfn : f.seq n ≠ 0 := fun hz => by
          have := hspec n hn0; rw [hz] at this
          have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
          rw [h0] at this; exact (Q.invN_pos k).2 (Q.le_antisymm (Q.invN_nonneg k) this)
        have hdiff : (f.seq m).inv - (f.seq n).inv =
                     (f.seq n - f.seq m) * (f.seq m).inv * (f.seq n).inv := by
          have e1 : (f.seq m).inv * (f.seq m) = 1 := by rw [Q.mul_comm]; exact Q.mul_inv_cancel hfm
          have e2 : (f.seq n).inv * (f.seq n) = 1 := by rw [Q.mul_comm]; exact Q.mul_inv_cancel hfn
          calc (f.seq m).inv - (f.seq n).inv
              = (f.seq m).inv * (f.seq n * (f.seq n).inv) - (f.seq n).inv * (f.seq m * (f.seq m).inv) := by
                rw [Q.mul_inv_cancel hfn, Q.mul_inv_cancel hfm, Q.mul_one, Q.mul_one]
            _ = (f.seq n - f.seq m) * (f.seq m).inv * (f.seq n).inv := by grind
        rw [hdiff, Q.abs_mul, Q.abs_mul, Q.abs_inv, Q.abs_inv]
        have hinvk : (Q.invN k).inv = Q.ofNat (k + 1) := by
          apply Quotient.sound
          change ((k + 1 : Nat) : Int) * (1 : Nat) = ((k + 1 : Nat) : Int) * ((1 : Int).toNat : Int)
          rfl
        have him : (Q.abs (f.seq m)).inv ≤ Q.ofNat (k + 1) := by
          rw [← hinvk]; exact Q.inv_le_of_le (Q.invN_pos k) (hspec m hm0)
        have hin : (Q.abs (f.seq n)).inv ≤ Q.ofNat (k + 1) := by
          rw [← hinvk]; exact Q.inv_le_of_le (Q.invN_pos k) (hspec n hn0)
        have hd := hNc n m hnc hmc
        have hkpos : (0 : Q) ≤ Q.ofNat (k + 1) := by
          change (0 : Int) * (1 : Nat) ≤ ((k + 1 : Nat) : Int) * (1 : Nat); omega
        have h1 := Q.mul_le_mul_of_nonneg_right hd (Q.abs_nonneg (f.seq m).inv)
        rw [Q.abs_inv] at h1
        have h2 := Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left him (Q.invN_nonneg _))
        have h3 := Q.mul_le_mul_of_nonneg_right h2 (Q.abs_nonneg (f.seq n).inv)
        rw [Q.abs_inv] at h3
        have h4 := Q.le_trans h3 (Q.mul_le_mul_of_nonneg_left hin (Q.mul_nonneg (Q.invN_nonneg _) hkpos))
        have hprod : Q.invN ((k + 1) * (k + 1) * (j + 1)) * Q.ofNat (k + 1) * Q.ofNat (k + 1) =
                     Q.ofNat ((k + 1) * (k + 1)) * Q.invN ((k + 1) * (k + 1) * (j + 1)) := by
          have hcast : Q.ofNat (k + 1) * Q.ofNat (k + 1) = Q.ofNat ((k + 1) * (k + 1)) := by
            apply Quotient.sound
            change (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) * (1 : Nat) =
                   (((k + 1) * (k + 1) : Nat) : Int) * (1 * 1 : Nat)
            simp only [Int.natCast_mul]; grind
          rw [Q.mul_assoc, hcast, Q.mul_comm]
        rw [hprod] at h4
        exact Q.le_trans h4 (Q.invN_mul_le ((k + 1) * (k + 1)) j) }

theorem PreReal.mul_inv_equiv_one {f : PreReal} (h : ¬ f ≈ PreReal.const 0) :
    PreReal.mul f (PreReal.inv f) ≈ PreReal.const 1 := by
  unfold PreReal.inv
  simp only [h, ↓reduceDIte]
  intro j
  let k := Classical.choose (PreReal.not_equiv_zero h)
  let N0 := Classical.choose (Classical.choose_spec (PreReal.not_equiv_zero h))
  have hspec : ∀ n, N0 ≤ n → Q.invN k ≤ Q.abs (f.seq n) :=
    Classical.choose_spec (Classical.choose_spec (PreReal.not_equiv_zero h))
  refine ⟨N0, fun n hn => ?_⟩
  change Q.abs (f.seq n * (if N0 ≤ n then (f.seq n).inv else 0) - 1) ≤ Q.invN j
  simp only [hn, ↓reduceIte]
  have hfn : f.seq n ≠ 0 := fun hz => by
    have := hspec n hn; rw [hz] at this
    have h0 : Q.abs (0 : Q) = 0 := by unfold Q.abs; simp [Q.le_refl]
    rw [h0] at this; exact (Q.invN_pos k).2 (Q.le_antisymm (Q.invN_nonneg k) this)
  rw [Q.mul_inv_cancel hfn]
  have h0 : (1 : Q) - 1 = 0 := by grind
  rw [h0]; unfold Q.abs; simp [Q.le_refl, Q.invN_nonneg]

theorem PreReal.inv_equiv {f g : PreReal} (h : f ≈ g) : PreReal.inv f ≈ PreReal.inv g := by
  by_cases hf : f ≈ PreReal.const 0
  · have hg : g ≈ PreReal.const 0 := PreReal.equiv_trans (PreReal.equiv_symm h) hf
    unfold PreReal.inv; simp only [hf, hg, ↓reduceDIte]; exact PreReal.equiv_refl _
  · have hg : ¬ g ≈ PreReal.const 0 := fun hg0 => hf (PreReal.equiv_trans h hg0)
    have h1 : PreReal.mul f (PreReal.inv f) ≈ PreReal.const 1 := PreReal.mul_inv_equiv_one hf
    have h2 : PreReal.mul g (PreReal.inv g) ≈ PreReal.const 1 := PreReal.mul_inv_equiv_one hg
    -- inv f ≈ inv f * (g * inv g) ≈ (f * inv f) * inv g ≈ inv g
    have s1 : (Quotient.mk PreReal.setoid (PreReal.inv f) : Real) =
              (Quotient.mk PreReal.setoid (PreReal.inv g) : Real) := by
      let rf : Real := Quotient.mk PreReal.setoid f
      let rg : Real := Quotient.mk PreReal.setoid g
      let rif : Real := Quotient.mk PreReal.setoid (PreReal.inv f)
      let rig : Real := Quotient.mk PreReal.setoid (PreReal.inv g)
      have hf1 : rf * rif = 1 := Quotient.sound h1
      have hg1 : rg * rig = 1 := Quotient.sound h2
      have hfg : rf = rg := Quotient.sound h
      rw [hfg] at hf1
      calc rif = 1 * rif := by grind
        _ = (rg * rig) * rif := by rw [hg1]
        _ = rig * (rg * rif) := by grind
        _ = rig * 1 := by rw [hf1]
        _ = rig := by grind
    exact Quotient.exact s1

noncomputable def Real.inv : Real → Real := Quotient.lift (fun f => Quotient.mk _ (PreReal.inv f))
  (fun _ _ h => Quotient.sound (PreReal.inv_equiv h))

noncomputable def Real.div (a b : Real) : Real := a * Real.inv b
noncomputable instance : Div Real := ⟨Real.div⟩

theorem Real.mul_inv_cancel {a : Real} (ha : a ≠ 0) : a * Real.inv a = 1 := by
  induction a using Quotient.ind with | _ f =>
  have hf : ¬ f ≈ PreReal.const 0 := fun h => ha (Quotient.sound h)
  exact Quotient.sound (PreReal.mul_inv_equiv_one hf)

theorem Real.inv_pos {a : Real} (ha : (0 : Real) < a) : (0 : Real) < Real.inv a := by
  have hne : a ≠ 0 := ha.2.symm
  rcases Real.le_total 0 (Real.inv a) with h1 | h2
  · refine ⟨h1, fun h0 => ?_⟩
    have := Real.mul_inv_cancel hne; rw [← h0] at this
    have hz : a * 0 = 0 := by grind
    rw [hz] at this; exact Real.zero_lt_one.2 this
  · have := Real.mul_le_mul_of_nonneg_left h2 ha.1
    rw [Real.mul_inv_cancel hne] at this
    have hz : a * 0 = 0 := by grind
    rw [hz] at this
    exact absurd (Real.le_antisymm Real.zero_lt_one.1 this) Real.zero_lt_one.2

theorem Real.mul_pos {a b : Real} (ha : (0 : Real) < a) (hb : (0 : Real) < b) : (0 : Real) < a * b := by
  refine ⟨Real.mul_nonneg ha.1 hb.1, fun h => ?_⟩
  have h1 : a * b = 0 := h.symm
  have h2 : Real.inv a * (a * b) = 0 := by rw [h1]; grind
  have h3 : Real.inv a * (a * b) = b := by
    calc Real.inv a * (a * b) = (a * Real.inv a) * b := by grind
      _ = 1 * b := by rw [Real.mul_inv_cancel ha.2.symm]
      _ = b := by grind
  rw [h3] at h2; exact hb.2 h2.symm

theorem Real.div_mul_cancel {a b : Real} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * Real.inv b) * b = a
  calc (a * Real.inv b) * b = a * (b * Real.inv b) := by grind
    _ = a * 1 := by rw [Real.mul_inv_cancel hb]
    _ = a := by grind

theorem Real.mul_div_cancel {a b : Real} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * Real.inv b = a
  calc (a * b) * Real.inv b = a * (b * Real.inv b) := by grind
    _ = a * 1 := by rw [Real.mul_inv_cancel hb]
    _ = a := by grind

theorem Real.mul_eq_zero {a b : Real} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc b = 1 * b := by grind
      _ = (a * Real.inv a) * b := by rw [Real.mul_inv_cancel ha]
      _ = Real.inv a * (a * b) := by grind
      _ = Real.inv a * 0 := by rw [h]
      _ = 0 := by grind

theorem Real.div_le_div_of_nonneg_right {a b c : Real} (h : a ≤ b) (hc : (0 : Real) < c) :
    a / c ≤ b / c :=
  Real.mul_le_mul_of_nonneg_right h (Real.inv_pos hc).1

theorem Real.le_div_iff {a b c : Real} (hc : (0 : Real) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have := Real.mul_le_mul_of_nonneg_right h hc.1
    rwa [Real.div_mul_cancel hc.2.symm] at this
  · intro h
    have := Real.div_le_div_of_nonneg_right h hc
    rwa [Real.mul_div_cancel hc.2.symm] at this

theorem Real.div_le_iff {a b c : Real} (hc : (0 : Real) < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have := Real.mul_le_mul_of_nonneg_right h hc.1
    rwa [Real.div_mul_cancel hc.2.symm] at this
  · intro h
    have := Real.div_le_div_of_nonneg_right h hc
    rwa [Real.mul_div_cancel hc.2.symm] at this

theorem Real.archimedean (x : Real) : ∃ N : Nat, x ≤ Real.ofNat N := by
  induction x using Quotient.ind with | _ f =>
  obtain ⟨M, _, hM⟩ := f.bounded
  refine ⟨M, fun k => ⟨0, fun n _ => ?_⟩⟩
  have h1 := Q.le_trans (Q.le_abs_self (f.seq n)) (hM n)
  have h2 := Q.add_le_add h1 (Q.invN_nonneg k)
  have hL : f.seq n + 0 = f.seq n := by grind
  rwa [hL] at h2

theorem Real.exists_invN_lt {x : Real} (hx : (0 : Real) < x) :
    ∃ N : Nat, Real.ofQ (Q.invN N) < x := by
  obtain ⟨M, hM⟩ := Real.archimedean (Real.inv x)
  refine ⟨M + 1, ?_⟩
  have hlt : Real.ofNat M < Real.ofNat (M + 2) := by
    refine ⟨Real.ofQ_le.mpr (by change (M : Int) * (1 : Nat) ≤ ((M + 2 : Nat) : Int) * (1 : Nat); omega), ?_⟩
    intro heq
    have hle : Q.ofNat (M + 2) ≤ Q.ofNat M :=
      Real.ofQ_le.mp (show Real.ofNat (M + 2) ≤ Real.ofNat M by rw [← heq]; exact Real.le_refl _)
    change ((M + 2 : Nat) : Int) * (1 : Nat) ≤ (M : Int) * (1 : Nat) at hle; omega
  have h1 : Real.inv x < Real.ofNat (M + 2) := Real.lt_of_le_of_lt hM hlt
  have hprod : Real.ofQ (Q.invN (M + 1)) * Real.ofNat (M + 2) = 1 := by
    change Real.ofQ (Q.invN (M + 1)) * Real.ofQ (Q.ofNat (M + 2)) = Real.ofQ 1
    rw [← Real.ofQ_mul]; congr 1
    apply Quotient.sound
    change (1 * ((M + 2 : Nat) : Int)) * (1 : Nat) = 1 * ((M + 2) * 1 : Nat); omega
  have hinv_pos : (0 : Real) < Real.ofQ (Q.invN (M + 1)) := by
    refine ⟨Real.ofQ_le.mpr (Q.invN_nonneg _), fun h => ?_⟩
    have hle : Q.invN (M + 1) ≤ 0 := Real.ofQ_le.mp (by rw [← h]; exact Real.le_refl _)
    exact (Q.invN_pos (M + 1)).2 (Q.le_antisymm (Q.invN_nonneg _) hle)
  have h2 := Real.mul_le_mul_of_nonneg_left h1.1 hinv_pos.1
  rw [hprod] at h2
  have h3 := Real.mul_le_mul_of_nonneg_right h2 hx.1
  have hL : Real.ofQ (Q.invN (M + 1)) * Real.inv x * x = Real.ofQ (Q.invN (M + 1)) := by
    calc Real.ofQ (Q.invN (M + 1)) * Real.inv x * x
        = Real.ofQ (Q.invN (M + 1)) * (x * Real.inv x) := by grind
      _ = Real.ofQ (Q.invN (M + 1)) * 1 := by rw [Real.mul_inv_cancel hx.2.symm]
      _ = Real.ofQ (Q.invN (M + 1)) := by grind
  have hR : 1 * x = x := by grind
  rw [hL, hR] at h3
  refine ⟨h3, fun heq => ?_⟩
  rw [← heq] at h1
  have h4 : Real.ofQ (Q.invN (M + 1)) * Real.inv (Real.ofQ (Q.invN (M + 1))) = 1 :=
    Real.mul_inv_cancel hinv_pos.2.symm
  have h5 : Real.inv (Real.ofQ (Q.invN (M + 1))) = Real.ofNat (M + 2) := by
    calc Real.inv (Real.ofQ (Q.invN (M + 1)))
        = Real.inv (Real.ofQ (Q.invN (M + 1))) * 1 := by grind
      _ = Real.inv (Real.ofQ (Q.invN (M + 1))) * (Real.ofQ (Q.invN (M + 1)) * Real.ofNat (M + 2)) := by rw [hprod]
      _ = (Real.ofQ (Q.invN (M + 1)) * Real.inv (Real.ofQ (Q.invN (M + 1)))) * Real.ofNat (M + 2) := by grind
      _ = 1 * Real.ofNat (M + 2) := by rw [h4]
      _ = Real.ofNat (M + 2) := by grind
  exact h1.2 h5

theorem Real.exists_Q_close (x : Real) (k : Nat) :
    ∃ q : Q, Real.abs (x - Real.ofQ q) ≤ Real.ofQ (Q.invN k) := by
  induction x using Quotient.ind with | _ f =>
  obtain ⟨N, hN⟩ := f.cauchy k
  refine ⟨f.seq N, ?_⟩
  rw [Real.abs_le]
  constructor
  · intro j; refine ⟨N, fun n hn => ?_⟩
    change -Q.invN k ≤ (f.seq n - f.seq N) + Q.invN j
    have h1 := (Q.abs_le.mp (hN n N hn (Nat.le_refl N))).1
    have h2 := Q.add_le_add h1 (Q.invN_nonneg j)
    have hL : -Q.invN k + 0 = -Q.invN k := by grind
    rwa [hL] at h2
  · intro j; refine ⟨N, fun n hn => ?_⟩
    change f.seq n - f.seq N ≤ Q.invN k + Q.invN j
    have h1 := (Q.abs_le.mp (hN n N hn (Nat.le_refl N))).2
    have h2 := Q.add_le_add h1 (Q.invN_nonneg j)
    have hL : f.seq n - f.seq N + 0 = f.seq n - f.seq N := by grind
    rwa [hL] at h2

theorem Real.pow_two_ge (n : Nat) : ((n + 1 : Nat) : Real) ≤ (2 : Real) ^ n := by
  induction n with
  | zero =>
    have h1 : ((0 + 1 : Nat) : Real) = (1 : Real) := rfl
    have h2 : (2 : Real) ^ 0 = 1 := rfl
    rw [h1, h2]; exact Real.le_refl 1
  | succ n ih =>
    have hstep : (2 : Real) ^ (n + 1) = (2 : Real) ^ n * 2 := rfl
    rw [hstep]
    have h02 : (0 : Real) ≤ 2 := Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ 2 * (1 : Nat); omega)
    have h1 := Real.mul_le_mul_of_nonneg_right ih h02
    have h2 : ((n + 1 + 1 : Nat) : Real) ≤ ((n + 1 : Nat) : Real) * 2 := by
      have hn : (0 : Real) ≤ (n : Real) := Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ (n : Int) * (1 : Nat); omega)
      have e : ((n + 1 : Nat) : Real) * 2 - ((n + 1 + 1 : Nat) : Real) = (n : Real) := by
        have hsucc : ∀ m : Nat, ((m + 1 : Nat) : Real) = (m : Real) + 1 := fun m => by
          change Real.ofQ (Q.ofNat (m + 1)) = Real.ofQ (Q.ofNat m) + Real.ofQ 1
          rw [Q.ofNat_succ, Real.ofQ_add]
        rw [hsucc (n + 1), hsucc n]; grind
      exact Real.le_iff_sub_nonneg.mpr (e ▸ hn)
    exact Real.le_trans h2 h1

/-! ### Bisection completeness for Real -/

noncomputable def bisectStep (P : Real → Prop) (ab : Real × Real) : Real × Real :=
  open Classical in
  let mid := (ab.1 + ab.2) / 2
  if P mid then (mid, ab.2) else (ab.1, mid)

noncomputable def bisectSeq (P : Real → Prop) (a b : Real) : Nat → Real × Real
  | 0 => (a, b)
  | n + 1 => bisectStep P (bisectSeq P a b n)

theorem Real.two_pos : (0 : Real) < 2 :=
  ⟨Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ 2 * (1 : Nat); omega),
   fun h => by
     have hle : (2 : Q) ≤ 0 :=
       Real.ofQ_le.mp (show (2 : Real) ≤ 0 by rw [← h]; exact Real.le_refl _)
     change (2 : Int) * (1 : Nat) ≤ 0 * (1 : Nat) at hle; omega⟩

theorem bisectSeq_props (P : Real → Prop) {a b : Real} (hab : a ≤ b) (hPa : P a) (hPb : ¬ P b) :
    ∀ n, (bisectSeq P a b n).1 ≤ (bisectSeq P a b n).2 ∧
         P (bisectSeq P a b n).1 ∧ ¬ P (bisectSeq P a b n).2 ∧
         ((bisectSeq P a b n).2 - (bisectSeq P a b n).1) * (2 : Real) ^ n = b - a ∧
         a ≤ (bisectSeq P a b n).1 ∧ (bisectSeq P a b n).2 ≤ b := by
  intro n; induction n with
  | zero =>
    refine ⟨hab, hPa, hPb, ?_, Real.le_refl a, Real.le_refl b⟩
    change (b - a) * 1 = b - a; grind
  | succ n ih =>
    rcases ih with ⟨hle, hP1, hP2, hlen, ha1, hb2⟩
    have h2ne : (2 : Real) ≠ 0 := Real.two_pos.2.symm
    have hmid2 : (((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2) * 2 =
                 (bisectSeq P a b n).1 + (bisectSeq P a b n).2 := Real.div_mul_cancel h2ne
    have hxmid : (bisectSeq P a b n).1 ≤ ((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2 := by
      rw [Real.le_div_iff Real.two_pos]
      have hx2 : (bisectSeq P a b n).1 * 2 = (bisectSeq P a b n).1 + (bisectSeq P a b n).1 := by grind
      rw [hx2]; exact Real.add_le_add (Real.le_refl _) hle
    have hmidy : ((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2 ≤ (bisectSeq P a b n).2 := by
      rw [Real.div_le_iff Real.two_pos]
      have hy2 : (bisectSeq P a b n).2 * 2 = (bisectSeq P a b n).2 + (bisectSeq P a b n).2 := by grind
      rw [hy2]; exact Real.add_le_add hle (Real.le_refl _)
    have hpow : (2 : Real) ^ (n + 1) = (2 : Real) ^ n * 2 := rfl
    dsimp only [bisectSeq, bisectStep]
    split
    · rename_i hPm
      refine ⟨hmidy, hPm, hP2, ?_, Real.le_trans ha1 hxmid, hb2⟩
      rw [hpow]
      have e : ((bisectSeq P a b n).2 - ((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2) * ((2 : Real) ^ n * 2) =
               (((bisectSeq P a b n).2 - ((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2) * 2) * (2 : Real) ^ n := by grind
      rw [e]
      have e2 : ((bisectSeq P a b n).2 - ((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2) * 2 =
                (bisectSeq P a b n).2 - (bisectSeq P a b n).1 := by
        have e3 : ((bisectSeq P a b n).2 - ((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2) * 2 =
                  (bisectSeq P a b n).2 * 2 - (((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2) * 2 := by grind
        rw [e3, hmid2]; grind
      rw [e2]; exact hlen
    · rename_i hPm
      refine ⟨hxmid, hP1, hPm, ?_, ha1, Real.le_trans hmidy hb2⟩
      rw [hpow]
      have e : (((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2 - (bisectSeq P a b n).1) * ((2 : Real) ^ n * 2) =
               ((((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2 - (bisectSeq P a b n).1) * 2) * (2 : Real) ^ n := by grind
      rw [e]
      have e2 : (((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2 - (bisectSeq P a b n).1) * 2 =
                (bisectSeq P a b n).2 - (bisectSeq P a b n).1 := by
        have e3 : (((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2 - (bisectSeq P a b n).1) * 2 =
                  (((bisectSeq P a b n).1 + (bisectSeq P a b n).2) / 2) * 2 - (bisectSeq P a b n).1 * 2 := by grind
        rw [e3, hmid2]; grind
      rw [e2]; exact hlen

theorem bisectSeq_mono (P : Real → Prop) {a b : Real} (hab : a ≤ b) (hPa : P a) (hPb : ¬ P b) :
    ∀ m n, m ≤ n → (bisectSeq P a b m).1 ≤ (bisectSeq P a b n).1 ∧
                   (bisectSeq P a b n).2 ≤ (bisectSeq P a b m).2 := by
  intro m n hmn
  induction hmn with
  | refl => exact ⟨Real.le_refl _, Real.le_refl _⟩
  | @step k _ ih =>
    have hstep := bisectSeq_props P hab hPa hPb k
    have hle := hstep.1
    change (bisectSeq P a b m).1 ≤ (bisectStep P (bisectSeq P a b k)).1 ∧
           (bisectStep P (bisectSeq P a b k)).2 ≤ (bisectSeq P a b m).2
    have hxmid : (bisectSeq P a b k).1 ≤ ((bisectSeq P a b k).1 + (bisectSeq P a b k).2) / 2 := by
      rw [Real.le_div_iff Real.two_pos]
      have hx2 : (bisectSeq P a b k).1 * 2 = (bisectSeq P a b k).1 + (bisectSeq P a b k).1 := by grind
      rw [hx2]; exact Real.add_le_add (Real.le_refl _) hle
    have hmidy : ((bisectSeq P a b k).1 + (bisectSeq P a b k).2) / 2 ≤ (bisectSeq P a b k).2 := by
      rw [Real.div_le_iff Real.two_pos]
      have hy2 : (bisectSeq P a b k).2 * 2 = (bisectSeq P a b k).2 + (bisectSeq P a b k).2 := by grind
      rw [hy2]; exact Real.add_le_add hle (Real.le_refl _)
    dsimp only [bisectStep]
    split
    · exact ⟨Real.le_trans ih.1 hxmid, ih.2⟩
    · exact ⟨ih.1, Real.le_trans hmidy ih.2⟩

theorem Real.bisect_limit (P : Real → Prop) {a b : Real} (hab : a ≤ b) (hPa : P a) (hPb : ¬ P b) :
    ∃ c : Real, a ≤ c ∧ c ≤ b ∧
      ∀ eps : Real, (0 : Real) < eps →
        ∃ u v : Real, a ≤ u ∧ u ≤ b ∧ a ≤ v ∧ v ≤ b ∧
          Real.abs (u - c) ≤ eps ∧ Real.abs (v - c) ≤ eps ∧ P u ∧ ¬ P v := by
  -- Pick rational q_n within invN n of a_n = (bisectSeq P a b n).1
  have hq : ∀ n : Nat, ∃ q : Q, Real.abs ((bisectSeq P a b n).1 - Real.ofQ q) ≤ Real.ofQ (Q.invN n) :=
    fun n => Real.exists_Q_close (bisectSeq P a b n).1 n
  let q : Nat → Q := fun n => Classical.choose (hq n)
  have hq_spec : ∀ n, Real.abs ((bisectSeq P a b n).1 - Real.ofQ (q n)) ≤ Real.ofQ (Q.invN n) :=
    fun n => Classical.choose_spec (hq n)
  -- Show q is Cauchy!
  obtain ⟨M, hM⟩ := Real.archimedean (b - a)
  have hlen_bound : ∀ n, (bisectSeq P a b n).2 - (bisectSeq P a b n).1 ≤
                         Real.ofNat M * Real.ofQ (Q.invN n) := by
    intro n
    have hprop := bisectSeq_props P hab hPa hPb n
    have hlen := hprop.2.2.2.1
    have hpow := Real.pow_two_ge n
    have hdiff_nn : (0 : Real) ≤ (bisectSeq P a b n).2 - (bisectSeq P a b n).1 :=
      Real.le_iff_sub_nonneg.mp hprop.1
    have h1 : ((bisectSeq P a b n).2 - (bisectSeq P a b n).1) * ((n + 1 : Nat) : Real) ≤ b - a := by
      rw [← hlen]; exact Real.mul_le_mul_of_nonneg_left hpow hdiff_nn
    have h2 : ((bisectSeq P a b n).2 - (bisectSeq P a b n).1) * ((n + 1 : Nat) : Real) ≤ Real.ofNat M :=
      Real.le_trans h1 hM
    have hinv_nn : (0 : Real) ≤ Real.ofQ (Q.invN n) := Real.ofQ_le.mpr (Q.invN_nonneg n)
    have h3 := Real.mul_le_mul_of_nonneg_right h2 hinv_nn
    have hprod : ((n + 1 : Nat) : Real) * Real.ofQ (Q.invN n) = 1 := by
      change Real.ofQ (Q.ofNat (n + 1)) * Real.ofQ (Q.invN n) = Real.ofQ 1
      rw [← Real.ofQ_mul]; congr 1
      apply Quotient.sound
      change (((n + 1 : Nat) : Int) * 1) * (1 : Nat) = 1 * (1 * (n + 1) : Nat); omega
    have hL : ((bisectSeq P a b n).2 - (bisectSeq P a b n).1) * ((n + 1 : Nat) : Real) * Real.ofQ (Q.invN n) =
              (bisectSeq P a b n).2 - (bisectSeq P a b n).1 := by
      calc ((bisectSeq P a b n).2 - (bisectSeq P a b n).1) * ((n + 1 : Nat) : Real) * Real.ofQ (Q.invN n)
          = ((bisectSeq P a b n).2 - (bisectSeq P a b n).1) * (((n + 1 : Nat) : Real) * Real.ofQ (Q.invN n)) := by grind
        _ = ((bisectSeq P a b n).2 - (bisectSeq P a b n).1) * 1 := by rw [hprod]
        _ = (bisectSeq P a b n).2 - (bisectSeq P a b n).1 := by grind
    rwa [hL] at h3
  have ha_close : ∀ m n, m ≤ n →
      Real.abs ((bisectSeq P a b m).1 - (bisectSeq P a b n).1) ≤ Real.ofNat M * Real.ofQ (Q.invN m) := by
    intro m n hmn
    have hm := bisectSeq_mono P hab hPa hPb m n hmn
    have hp := bisectSeq_props P hab hPa hPb n
    have h1 : (bisectSeq P a b m).1 ≤ (bisectSeq P a b n).1 := hm.1
    have h2 : (bisectSeq P a b n).1 ≤ (bisectSeq P a b m).2 := Real.le_trans hp.1 hm.2
    rw [Real.abs_sub_comm, Real.abs_of_nonneg (Real.le_iff_sub_nonneg.mp h1)]
    exact Real.le_trans (Real.add_le_add h2 (Real.le_refl _)) (hlen_bound m)
  have hq_cauchy : IsCauchy q := by
    intro k
    let N := (M + 2) * (k + 1)
    refine ⟨N, fun m n hm hn => ?_⟩
    -- |q m - q n| ≤ |q m - a m| + |a m - a n| + |a n - q n|
    have hsplit : Real.ofQ (q m) - Real.ofQ (q n) =
                  (Real.ofQ (q m) - (bisectSeq P a b m).1) +
                  (((bisectSeq P a b m).1 - (bisectSeq P a b n).1) +
                  ((bisectSeq P a b n).1 - Real.ofQ (q n))) := by grind
    have htri : Real.abs (Real.ofQ (q m) - Real.ofQ (q n)) ≤
                Real.ofQ (Q.invN m) + (Real.ofNat M * Real.ofQ (Q.invN N) + Real.ofQ (Q.invN n)) := by
      rw [hsplit]
      apply Real.le_trans (Real.abs_add_le _ _)
      apply Real.add_le_add
      · rw [Real.abs_sub_comm]; exact hq_spec m
      · apply Real.le_trans (Real.abs_add_le _ _)
        apply Real.add_le_add _ (hq_spec n)
        rcases Nat.le_total m n with hmn | hnm
        · exact Real.le_trans (ha_close m n hmn)
            (Real.mul_le_mul_of_nonneg_left (Real.ofQ_le.mpr (Q.invN_anti hm))
              (Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ (M : Int) * (1 : Nat); omega)))
        · rw [Real.abs_sub_comm]
          exact Real.le_trans (ha_close n m hnm)
            (Real.mul_le_mul_of_nonneg_left (Real.ofQ_le.mpr (Q.invN_anti hn))
              (Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ (M : Int) * (1 : Nat); omega)))
    have hmN : Real.ofQ (Q.invN m) ≤ Real.ofQ (Q.invN N) := Real.ofQ_le.mpr (Q.invN_anti hm)
    have hnN : Real.ofQ (Q.invN n) ≤ Real.ofQ (Q.invN N) := Real.ofQ_le.mpr (Q.invN_anti hn)
    have hsum : Real.ofQ (Q.invN m) + (Real.ofNat M * Real.ofQ (Q.invN N) + Real.ofQ (Q.invN n)) ≤
                Real.ofQ (Q.ofNat (M + 2) * Q.invN N) := by
      have h1 := Real.add_le_add hmN (Real.add_le_add (Real.le_refl (Real.ofNat M * Real.ofQ (Q.invN N))) hnN)
      have e : Real.ofQ (Q.invN N) + (Real.ofNat M * Real.ofQ (Q.invN N) + Real.ofQ (Q.invN N)) =
               Real.ofQ (Q.ofNat (M + 2) * Q.invN N) := by
        rw [Real.ofQ_mul]
        have hM2 : Real.ofQ (Q.ofNat (M + 2)) = Real.ofNat M + 2 := by
          change Real.ofQ (Q.ofNat (M + 2)) = Real.ofQ (Q.ofNat M) + (Real.ofQ 1 + Real.ofQ 1)
          rw [Q.ofNat_succ, Q.ofNat_succ, Real.ofQ_add, Real.ofQ_add]; grind
        rw [hM2]; grind
      rwa [e] at h1
    have hfin := Real.le_trans htri (Real.le_trans hsum (Real.ofQ_le.mpr (Q.invN_mul_le (M + 2) k)))
    have hqabs : Real.ofQ (Q.abs (q m - q n)) = Real.abs (Real.ofQ (q m) - Real.ofQ (q n)) := by
      have hsub : Real.ofQ (q m - q n) = Real.ofQ (q m) - Real.ofQ (q n) := by
        change Real.ofQ (q m + -q n) = Real.ofQ (q m) + -Real.ofQ (q n)
        rw [Real.ofQ_add, Real.ofQ_neg]
      rw [← hsub]
      unfold Q.abs Real.abs
      by_cases h0 : (0 : Q) ≤ q m - q n
      · have h0' : (0 : Real) ≤ Real.ofQ (q m - q n) := Real.ofQ_le.mpr h0
        simp [h0, h0']
      · have h0' : ¬ (0 : Real) ≤ Real.ofQ (q m - q n) := fun h => h0 (Real.ofQ_le.mp h)
        simp [h0, h0', Real.ofQ_neg]
    rw [← hqabs] at hfin
    exact Real.ofQ_le.mp hfin
  let c : Real := Quotient.mk PreReal.setoid ⟨q, hq_cauchy⟩
  -- For every n, a_n ≤ c ≤ b_n
  have hc_in : ∀ n, (bisectSeq P a b n).1 ≤ c ∧ c ≤ (bisectSeq P a b n).2 := by
    intro n
    have ha_le_c : (bisectSeq P a b n).1 ≤ c := by
      -- For every k, show a_n ≤ c + invN k
      exact Classical.byContradiction fun hnot => by
        have hlt := Real.not_le.mp hnot
        have hpos : (0 : Real) < (bisectSeq P a b n).1 - c :=
          ⟨Real.le_iff_sub_nonneg.mp hlt.1, fun h0 => hlt.2 (by have : (bisectSeq P a b n).1 - c = 0 := h0.symm; grind)⟩
        obtain ⟨k, hk⟩ := Real.exists_invN_lt hpos
        obtain ⟨Nc, hNc⟩ := hq_cauchy (2 * k + 1)
        let m := max n (max Nc (2 * k + 1))
        have hnm : n ≤ m := Nat.le_max_left _ _
        have hNcm : Nc ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hkm : 2 * k + 1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        have h1 : (bisectSeq P a b n).1 ≤ (bisectSeq P a b m).1 := (bisectSeq_mono P hab hPa hPb n m hnm).1
        have h2 : (bisectSeq P a b m).1 - Real.ofQ (q m) ≤ Real.ofQ (Q.invN (2 * k + 1)) :=
          Real.le_trans (Real.le_abs_self _) (Real.le_trans (hq_spec m) (Real.ofQ_le.mpr (Q.invN_anti hkm)))
        have h3 : Real.ofQ (q m) - c ≤ Real.ofQ (Q.invN (2 * k + 1)) := by
          intro j; refine ⟨max m Nc, fun t ht => ?_⟩
          have htm : Nc ≤ t := Nat.le_trans (Nat.le_max_right _ _) ht
          have hd := (Q.abs_le.mp (hNc m t hNcm htm)).2
          change q m - q t ≤ Q.invN (2 * k + 1) + Q.invN j
          have := Q.add_le_add hd (Q.invN_nonneg j)
          have hL : q m - q t + 0 = q m - q t := by grind
          rwa [hL] at this
        have h4 : (bisectSeq P a b n).1 - c ≤ Real.ofQ (Q.invN k) := by
          have hs : (bisectSeq P a b n).1 - c ≤ ((bisectSeq P a b m).1 - Real.ofQ (q m)) + (Real.ofQ (q m) - c) := by
            have e : ((bisectSeq P a b m).1 - Real.ofQ (q m)) + (Real.ofQ (q m) - c) = (bisectSeq P a b m).1 - c := by grind
            rw [e]; exact Real.add_le_add h1 (Real.le_refl _)
          exact Real.le_trans hs (Real.le_trans (Real.add_le_add h2 h3)
            (by rw [← Real.ofQ_add]; exact Real.ofQ_le.mpr (Q.invN_add_le k)))
        exact hk.2 (Real.le_antisymm hk.1 h4)
    have hc_le_b : c ≤ (bisectSeq P a b n).2 := by
      exact Classical.byContradiction fun hnot => by
        have hlt := Real.not_le.mp hnot
        have hpos : (0 : Real) < c - (bisectSeq P a b n).2 :=
          ⟨Real.le_iff_sub_nonneg.mp hlt.1, fun h0 => hlt.2 (by have : c - (bisectSeq P a b n).2 = 0 := h0.symm; grind)⟩
        obtain ⟨k, hk⟩ := Real.exists_invN_lt hpos
        obtain ⟨Nc, hNc⟩ := hq_cauchy (2 * k + 1)
        let m := max n (max Nc (2 * k + 1))
        have hnm : n ≤ m := Nat.le_max_left _ _
        have hNcm : Nc ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have hkm : 2 * k + 1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        have h1 : (bisectSeq P a b m).1 ≤ (bisectSeq P a b n).2 :=
          Real.le_trans (bisectSeq_props P hab hPa hPb m).1 (bisectSeq_mono P hab hPa hPb n m hnm).2
        have h2 : Real.ofQ (q m) - (bisectSeq P a b m).1 ≤ Real.ofQ (Q.invN (2 * k + 1)) := by
          have hqm := hq_spec m
          rw [Real.abs_sub_comm] at hqm
          exact Real.le_trans (Real.le_abs_self _) (Real.le_trans hqm (Real.ofQ_le.mpr (Q.invN_anti hkm)))
        have h3 : c - Real.ofQ (q m) ≤ Real.ofQ (Q.invN (2 * k + 1)) := by
          intro j; refine ⟨max m Nc, fun t ht => ?_⟩
          have htm : Nc ≤ t := Nat.le_trans (Nat.le_max_right _ _) ht
          have hd := (Q.abs_le.mp (hNc t m htm hNcm)).2
          change q t - q m ≤ Q.invN (2 * k + 1) + Q.invN j
          have := Q.add_le_add hd (Q.invN_nonneg j)
          have hL : q t - q m + 0 = q t - q m := by grind
          rwa [hL] at this
        have h4 : c - (bisectSeq P a b n).2 ≤ Real.ofQ (Q.invN k) := by
          have hs : c - (bisectSeq P a b n).2 ≤ (c - Real.ofQ (q m)) + (Real.ofQ (q m) - (bisectSeq P a b m).1) := by
            have e : (c - Real.ofQ (q m)) + (Real.ofQ (q m) - (bisectSeq P a b m).1) = c - (bisectSeq P a b m).1 := by grind
            rw [e]; exact Real.add_le_add (Real.le_refl c) (Real.neg_le_neg h1)
          exact Real.le_trans hs (Real.le_trans (Real.add_le_add h3 h2)
            (by rw [← Real.ofQ_add]; exact Real.ofQ_le.mpr (Q.invN_add_le k)))
        exact hk.2 (Real.le_antisymm hk.1 h4)
    exact ⟨ha_le_c, hc_le_b⟩
  refine ⟨c, (hc_in 0).1, (hc_in 0).2, fun eps heps => ?_⟩
  obtain ⟨k, hk⟩ := Real.exists_invN_lt heps
  let n := M * (k + 1)
  have hp := bisectSeq_props P hab hPa hPb n
  have hcn := hc_in n
  have hgap : (bisectSeq P a b n).2 - (bisectSeq P a b n).1 ≤ eps := by
    apply Real.le_trans (hlen_bound n)
    apply Real.le_trans _ hk.1
    change Real.ofQ (Q.ofNat M) * Real.ofQ (Q.invN (M * (k + 1))) ≤ Real.ofQ (Q.invN k)
    rw [← Real.ofQ_mul]
    exact Real.ofQ_le.mpr (Q.invN_mul_le M k)
  refine ⟨(bisectSeq P a b n).1, (bisectSeq P a b n).2,
          hp.2.2.2.2.1, Real.le_trans hp.1 hp.2.2.2.2.2,
          Real.le_trans hp.2.2.2.2.1 hp.1, hp.2.2.2.2.2, ?_, ?_, hp.2.1, hp.2.2.1⟩
  · rw [Real.abs_sub_comm, Real.abs_of_nonneg (Real.le_iff_sub_nonneg.mp hcn.1)]
    exact Real.le_trans (Real.add_le_add hcn.2 (Real.le_refl _)) hgap
  · rw [Real.abs_of_nonneg (Real.le_iff_sub_nonneg.mp hcn.2)]
    exact Real.le_trans (Real.add_le_add (Real.le_refl _) (Real.neg_le_neg hcn.1)) hgap

/-! ============================================================================
    PART 3: Polynomials, PolyIVT, Roots Bound, PiStar, and PiComp
    ============================================================================ -/

abbrev Poly := List Real

def Poly.eval : Poly → Real → Real
  | [], _ => 0
  | c :: p, x => c + x * Poly.eval p x

def Poly.add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: Poly.add p q

def Poly.smul (c : Real) : Poly → Poly
  | [] => []
  | a :: p => (c * a) :: Poly.smul c p

def Poly.neg (p : Poly) : Poly := Poly.smul (-1) p
def Poly.sub (p q : Poly) : Poly := Poly.add p (Poly.neg q)

def Poly.mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => Poly.add (Poly.smul a q) (0 :: Poly.mul p q)

def Poly.comp : Poly → Poly → Poly
  | [], _ => []
  | [c], _ => [c]
  | c :: p, q => Poly.add [c] (Poly.mul q (Poly.comp p q))

theorem Poly.eval_add (p q : Poly) (x : Real) :
    (Poly.add p q).eval x = p.eval x + q.eval x := by
  induction p generalizing q with
  | nil => simp [Poly.add, Poly.eval]; grind
  | cons a p ih =>
    cases q with
    | nil => simp [Poly.add, Poly.eval]; grind
    | cons b q => simp only [Poly.add, Poly.eval, ih q]; grind

theorem Poly.eval_smul (c : Real) (p : Poly) (x : Real) :
    (Poly.smul c p).eval x = c * p.eval x := by
  induction p with
  | nil => simp [Poly.smul, Poly.eval]; grind
  | cons a p ih => simp only [Poly.smul, Poly.eval, ih]; grind

theorem Poly.eval_neg (p : Poly) (x : Real) :
    (Poly.neg p).eval x = -p.eval x := by
  unfold Poly.neg; rw [Poly.eval_smul]; grind

theorem Poly.eval_sub (p q : Poly) (x : Real) :
    (Poly.sub p q).eval x = p.eval x - q.eval x := by
  unfold Poly.sub; rw [Poly.eval_add, Poly.eval_neg]; grind

theorem Poly.eval_mul (p q : Poly) (x : Real) :
    (Poly.mul p q).eval x = p.eval x * q.eval x := by
  induction p with
  | nil => simp [Poly.mul, Poly.eval]; grind
  | cons a p ih =>
    simp only [Poly.mul, Poly.eval_add, Poly.eval_smul, Poly.eval, ih]; grind

theorem Poly.eval_comp (p q : Poly) (x : Real) :
    (Poly.comp p q).eval x = p.eval (q.eval x) := by
  induction p with
  | nil => simp [Poly.comp, Poly.eval]
  | cons c p ih =>
    cases p with
    | nil => simp [Poly.comp, Poly.eval]; grind
    | cons d p' =>
      simp only [Poly.comp, Poly.eval_add, Poly.eval_mul, Poly.eval, ih]; grind

theorem Poly.length_add_le (p q : Poly) : (Poly.add p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [Poly.add]
  | cons a p ih =>
    cases q with
    | nil => simp [Poly.add]
    | cons b q =>
      simp only [Poly.add, List.length_cons]
      have h := ih q
      omega

theorem Poly.length_smul (c : Real) (p : Poly) : (Poly.smul c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [Poly.smul, ih]

theorem Poly.length_mul_le (p q : Poly) {d1 d2 : Nat}
    (hp : p.length ≤ d1 + 1) (hq : q.length ≤ d2 + 1) :
    (Poly.mul p q).length ≤ d1 + d2 + 1 := by
  induction p generalizing d1 with
  | nil => simp [Poly.mul]
  | cons a p ih =>
    cases d1 with
    | zero =>
      cases p with
      | nil =>
        simp only [Poly.mul, List.length_cons] at hp ⊢
        have h1 := Poly.length_add_le (Poly.smul a q) [0]
        rw [Poly.length_smul] at h1
        simp only [List.length_cons, List.length_nil] at h1
        omega
      | cons _ _ => simp at hp
    | succ d1 =>
      simp only [Poly.mul]
      have hp' : p.length ≤ d1 + 1 := by simp at hp; omega
      have h1 := Poly.length_add_le (Poly.smul a q) (0 :: Poly.mul p q)
      rw [Poly.length_smul] at h1
      have h2 := ih hp'
      simp only [List.length_cons] at h1
      omega

/-! ### Polynomial Continuity, IVT, Square Roots, and Roots Bound -/

theorem Real.half_pos {e : Real} (he : (0 : Real) < e) : (0 : Real) < e / 2 :=
  Real.mul_pos he (Real.inv_pos Real.two_pos)

theorem Real.min_pos {a b : Real} (ha : (0 : Real) < a) (hb : (0 : Real) < b) :
    ∃ m : Real, (0 : Real) < m ∧ m ≤ a ∧ m ≤ b := by
  rcases Real.le_total a b with h | h
  · exact ⟨a, ha, Real.le_refl a, h⟩
  · exact ⟨b, hb, h, Real.le_refl b⟩

theorem Poly.continuous (p : Poly) (c : Real) :
    ∀ eps : Real, (0 : Real) < eps →
      ∃ eta : Real, (0 : Real) < eta ∧
        ∀ x : Real, Real.abs (x - c) ≤ eta → Real.abs (p.eval x - p.eval c) ≤ eps := by
  induction p with
  | nil =>
    intro eps heps
    refine ⟨1, Real.zero_lt_one, fun x _ => ?_⟩
    simp only [Poly.eval]
    have h0 : (0 : Real) - 0 = 0 := by grind
    rw [h0, Real.abs_of_nonneg (Real.le_refl 0)]; exact heps.1
  | cons a q ih =>
    intro eps heps
    let M1 := Real.abs c + 1
    let M2 := Real.abs (Poly.eval q c) + 1
    have hM1 : (0 : Real) < M1 :=
      Real.lt_of_le_of_lt (Real.abs_nonneg c)
        ⟨Real.add_le_add (Real.le_refl _) Real.zero_lt_one.1 |> fun h => by
          have e : Real.abs c + 0 = Real.abs c := by grind
          rwa [e] at h,
         fun h => Real.zero_lt_one.2 (by have : Real.abs c = Real.abs c + 1 := h; grind)⟩
    have hM2 : (0 : Real) < M2 :=
      Real.lt_of_le_of_lt (Real.abs_nonneg (Poly.eval q c))
        ⟨Real.add_le_add (Real.le_refl _) Real.zero_lt_one.1 |> fun h => by
          have e : Real.abs (Poly.eval q c) + 0 = Real.abs (Poly.eval q c) := by grind
          rwa [e] at h,
         fun h => Real.zero_lt_one.2 (by have : Real.abs (Poly.eval q c) = Real.abs (Poly.eval q c) + 1 := h; grind)⟩
    have he2 : (0 : Real) < eps / 2 := Real.half_pos heps
    have hq_eps : (0 : Real) < (eps / 2) / M1 := Real.mul_pos he2 (Real.inv_pos hM1)
    obtain ⟨eta1, heta1, hq_cont⟩ := ih ((eps / 2) / M1) hq_eps
    have heta2_pos : (0 : Real) < (eps / 2) / M2 := Real.mul_pos he2 (Real.inv_pos hM2)
    obtain ⟨m1, hm1, hm1_1, hm1_2⟩ := Real.min_pos Real.zero_lt_one heta1
    obtain ⟨eta, heta, heta_1, heta_2⟩ := Real.min_pos hm1 heta2_pos
    refine ⟨eta, heta, fun x hx => ?_⟩
    simp only [Poly.eval]
    have hsplit : (a + x * Poly.eval q x) - (a + c * Poly.eval q c) =
                  x * (Poly.eval q x - Poly.eval q c) + (x - c) * Poly.eval q c := by grind
    rw [hsplit]
    apply Real.le_trans (Real.abs_add_le _ _)
    rw [Real.abs_mul, Real.abs_mul]
    have hx_le1 : Real.abs (x - c) ≤ 1 := Real.le_trans hx (Real.le_trans heta_1 hm1_1)
    have hax : Real.abs x ≤ M1 := by
      have hs : x = c + (x - c) := by grind
      conv => lhs; rw [hs]
      exact Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add (Real.le_refl _) hx_le1)
    have hq1 : Real.abs (Poly.eval q x - Poly.eval q c) ≤ (eps / 2) / M1 :=
      hq_cont x (Real.le_trans hx (Real.le_trans heta_1 hm1_2))
    have ht1 : Real.abs x * Real.abs (Poly.eval q x - Poly.eval q c) ≤ eps / 2 := by
      apply Real.le_trans (Real.mul_le_mul_of_nonneg_right hax (Real.abs_nonneg _))
      apply Real.le_trans (Real.mul_le_mul_of_nonneg_left hq1 hM1.1)
      have e : M1 * ((eps / 2) / M1) = eps / 2 := by
        rw [Real.mul_comm]; exact Real.div_mul_cancel hM1.2.symm
      rw [e]; exact Real.le_refl _
    have hqc_le : Real.abs (Poly.eval q c) ≤ M2 := by
      have := Real.add_le_add (Real.le_refl (Real.abs (Poly.eval q c))) Real.zero_lt_one.1
      have e : Real.abs (Poly.eval q c) + 0 = Real.abs (Poly.eval q c) := by grind
      rwa [e] at this
    have ht2 : Real.abs (x - c) * Real.abs (Poly.eval q c) ≤ eps / 2 := by
      apply Real.le_trans (Real.mul_le_mul_of_nonneg_right (Real.le_trans hx heta_2) (Real.abs_nonneg _))
      apply Real.le_trans (Real.mul_le_mul_of_nonneg_left hqc_le heta2_pos.1)
      rw [Real.div_mul_cancel hM2.2.symm]; exact Real.le_refl _
    have hsum := Real.add_le_add ht1 ht2
    have h2 : eps / 2 + eps / 2 = eps := by
      have e : eps / 2 + eps / 2 = (eps / 2) * 2 := by grind
      rw [e, Real.div_mul_cancel Real.two_pos.2.symm]
    rwa [h2] at hsum

theorem poly_ivt (p : Poly) {a b : Real} (hab : a ≤ b)
    (ha : p.eval a ≤ 0) (hb : 0 ≤ p.eval b) :
    ∃ c : Real, a ≤ c ∧ c ≤ b ∧ p.eval c = 0 := by
  by_cases hb0 : p.eval b = 0
  · exact ⟨b, hab, Real.le_refl b, hb0⟩
  · have hnb : ¬ (p.eval b ≤ 0) := fun h => hb0 (Real.le_antisymm h hb)
    obtain ⟨c, hac, hcb, hlim⟩ := Real.bisect_limit (fun x => p.eval x ≤ 0) hab ha hnb
    refine ⟨c, hac, hcb, ?_⟩
    exact Classical.byContradiction fun hne => by
      have hpos : (0 : Real) < Real.abs (p.eval c) :=
        ⟨Real.abs_nonneg _, fun h0 => hne (Real.abs_eq_zero.mp h0.symm)⟩
      obtain ⟨eta, heta, hcont⟩ := Poly.continuous p c (Real.abs (p.eval c) / 2) (Real.half_pos hpos)
      obtain ⟨u, v, _, _, _, _, huc, hvc, hPu, hPv⟩ := hlim eta heta
      have hpu_c := hcont u huc
      have hpv_c := hcont v hvc
      by_cases hpc : 0 ≤ p.eval c
      · -- p.eval c > 0, but p.eval u ≤ 0, so |p.eval u - p.eval c| ≥ p.eval c > p.eval c / 2
        have habs : Real.abs (p.eval c) = p.eval c := Real.abs_of_nonneg hpc
        have hge : p.eval c ≤ Real.abs (p.eval u - p.eval c) := by
          rw [Real.abs_sub_comm]
          have hsub : p.eval c ≤ p.eval c - p.eval u := by
            have := Real.add_le_add (Real.le_refl (p.eval c)) (Real.neg_le_neg hPu)
            have e1 : p.eval c + -0 = p.eval c := by grind
            have e2 : p.eval c + -p.eval u = p.eval c - p.eval u := by grind
            rwa [e1, e2] at this
          exact Real.le_trans hsub (Real.le_abs_self _)
        have hle : p.eval c ≤ p.eval c / 2 := by rw [habs] at hpu_c; exact Real.le_trans hge hpu_c
        have h2 := Real.mul_le_mul_of_nonneg_right hle Real.two_pos.1
        rw [Real.div_mul_cancel Real.two_pos.2.symm] at h2
        have hc0 : p.eval c ≤ 0 := by
          have := Real.add_le_add_right h2 (-p.eval c)
          have e1 : p.eval c * 2 + -p.eval c = p.eval c := by grind
          have e2 : p.eval c + -p.eval c = 0 := by grind
          rwa [e1, e2] at this
        exact hne (Real.le_antisymm hc0 hpc)
      · -- p.eval c < 0, but p.eval v > 0, so |p.eval v - p.eval c| ≥ -p.eval c > |p.eval c| / 2
        have hpc' : p.eval c ≤ 0 := (Real.not_le.mp hpc).1
        have hpv_pos : 0 ≤ p.eval v := (Real.not_le.mp hPv).1
        have habs : Real.abs (p.eval c) = -p.eval c := by unfold Real.abs; simp [hpc]
        have hge : -p.eval c ≤ Real.abs (p.eval v - p.eval c) := by
          have hsub : -p.eval c ≤ p.eval v - p.eval c := by
            have := Real.add_le_add hpv_pos (Real.le_refl (-p.eval c))
            have e1 : 0 + -p.eval c = -p.eval c := by grind
            have e2 : p.eval v + -p.eval c = p.eval v - p.eval c := by grind
            rwa [e1, e2] at this
          exact Real.le_trans hsub (Real.le_abs_self _)
        have hle : -p.eval c ≤ (-p.eval c) / 2 := by rw [habs] at hpv_c; exact Real.le_trans hge hpv_c
        have h2 := Real.mul_le_mul_of_nonneg_right hle Real.two_pos.1
        rw [Real.div_mul_cancel Real.two_pos.2.symm] at h2
        have hc0 : -p.eval c ≤ 0 := by
          have := Real.add_le_add_right h2 (p.eval c)
          have e1 : -p.eval c * 2 + p.eval c = -p.eval c := by grind
          have e2 : -p.eval c + p.eval c = 0 := by grind
          rwa [e1, e2] at this
        have hc0' : 0 ≤ p.eval c := by
          have := Real.neg_le_neg hc0
          have e1 : -(0 : Real) = 0 := by grind
          have e2 : -(-p.eval c) = p.eval c := by grind
          rwa [e1, e2] at this
        exact hne (Real.le_antisymm hpc' hc0')

theorem poly_ivt_ge (p : Poly) {a b : Real} (hab : a ≤ b)
    (ha : 0 ≤ p.eval a) (hb : p.eval b ≤ 0) :
    ∃ c : Real, a ≤ c ∧ c ≤ b ∧ p.eval c = 0 := by
  have ha' : (Poly.neg p).eval a ≤ 0 := by
    rw [Poly.eval_neg]
    have hneg := Real.neg_le_neg ha
    have e : -(0 : Real) = 0 := by grind
    rwa [e] at hneg
  have hb' : 0 ≤ (Poly.neg p).eval b := by
    rw [Poly.eval_neg]
    have hneg := Real.neg_le_neg hb
    have e : -(0 : Real) = 0 := by grind
    rwa [e] at hneg
  obtain ⟨c, hac, hcb, hc0⟩ := poly_ivt (Poly.neg p) hab ha' hb'
  rw [Poly.eval_neg] at hc0
  exact ⟨c, hac, hcb, by grind⟩

theorem Real.exists_sqrt {r : Real} (hr : 0 ≤ r) : ∃ s : Real, 0 ≤ s ∧ s * s = r := by
  let p : Poly := [-r, 0, 1]
  have hp : ∀ x, p.eval x = x * x - r := fun x => by simp [p, Poly.eval]; grind
  have h0 : p.eval 0 ≤ 0 := by
    rw [hp]
    have hneg := Real.neg_le_neg hr
    have e1 : (0 : Real) * 0 - r = -r := by grind
    have e2 : -(0 : Real) = 0 := by grind
    rw [e1]; rwa [e2] at hneg
  have hb : 0 ≤ p.eval (r + 1) := by
    rw [hp]
    have e : (r + 1) * (r + 1) - r = r * r + r + 1 := by grind
    rw [e]
    have hrr := Real.mul_nonneg hr hr
    have h1 := Real.add_le_add hrr hr
    have h2 := Real.add_le_add h1 Real.zero_lt_one.1
    have e0 : (0 : Real) + 0 + 0 = 0 := by grind
    rwa [e0] at h2
  have hle : (0 : Real) ≤ r + 1 := by
    have := Real.add_le_add hr Real.zero_lt_one.1
    have e0 : (0 : Real) + 0 = 0 := by grind
    rwa [e0] at this
  obtain ⟨s, hs0, _, hps⟩ := poly_ivt p hle h0 hb
  rw [hp] at hps
  exact ⟨s, hs0, by grind⟩

/-! ### Synthetic Division and Roots Bound -/

def Poly.divLinear (p : Poly) (r : Real) : Poly × Real :=
  match p with
  | [] => ([], 0)
  | [c] => ([], c)
  | c :: q =>
    let (dq, rem) := Poly.divLinear q r
    (rem :: dq, c + r * rem)

theorem Poly.divLinear_spec (p : Poly) (r : Real) :
    (Poly.divLinear p r).2 = p.eval r ∧
    (Poly.divLinear p r).1.length ≤ p.length - 1 ∧
    ∀ x : Real, p.eval x = (x - r) * (Poly.divLinear p r).1.eval x + (Poly.divLinear p r).2 := by
  induction p with
  | nil =>
    refine ⟨rfl, Nat.le_refl 0, fun x => ?_⟩
    simp [Poly.divLinear, Poly.eval]; grind
  | cons c q ih =>
    cases q with
    | nil =>
      refine ⟨by simp [Poly.divLinear, Poly.eval]; grind, by simp [Poly.divLinear], fun x => ?_⟩
      simp [Poly.divLinear, Poly.eval]; grind
    | cons d q' =>
      rcases ih with ⟨hrem, hlen, heval⟩
      simp only [Poly.divLinear]
      refine ⟨?_, ?_, fun x => ?_⟩
      · simp only [Poly.eval, hrem]
      · simp only [List.length_cons] at hlen ⊢; omega
      · have hx := heval x
        change c + x * Poly.eval (d :: q') x =
               (x - r) * ((Poly.divLinear (d :: q') r).2 + x * (Poly.divLinear (d :: q') r).1.eval x) +
               (c + r * (Poly.divLinear (d :: q') r).2)
        rw [hx]; grind

theorem poly_roots_bound :
    ∀ d : Nat, ∀ p : Poly, p.length ≤ d + 1 →
      ∀ xs : Fin (d + 1) → Real,
        (∀ i j : Fin (d + 1), i ≠ j → xs i ≠ xs j) →
        (∀ i : Fin (d + 1), p.eval (xs i) = 0) →
        ∀ x : Real, p.eval x = 0 := by
  intro d; induction d with
  | zero =>
    intro p hp xs _ hzero x
    cases p with
    | nil => rfl
    | cons c q =>
      cases q with
      | nil =>
        have h0 := hzero ⟨0, by omega⟩
        simp only [Poly.eval] at h0 ⊢
        grind
      | cons _ _ => simp at hp
  | succ d ih =>
    intro p hp xs hinj hzero x
    let r := xs ⟨0, by omega⟩
    have hr : p.eval r = 0 := hzero ⟨0, by omega⟩
    obtain ⟨hrem, hlen, heval⟩ := Poly.divLinear_spec p r
    let q := (Poly.divLinear p r).1
    have hq_len : q.length ≤ d + 1 := by change (Poly.divLinear p r).1.length ≤ d + 1; omega
    have hq_zero : ∀ i : Fin (d + 1), q.eval (xs ⟨i.val + 1, by omega⟩) = 0 := by
      intro i
      have h1 := hzero ⟨i.val + 1, by omega⟩
      rw [heval (xs ⟨i.val + 1, by omega⟩), hrem, hr] at h1
      have hne : xs ⟨i.val + 1, by omega⟩ - r ≠ 0 := by
        intro hsub
        apply hinj ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ (fun heq => by
          have hv : i.val + 1 = 0 := congrArg Fin.val heq
          omega)
        grind
      have hmul0 : (xs ⟨i.val + 1, by omega⟩ - r) * q.eval (xs ⟨i.val + 1, by omega⟩) = 0 := by grind
      rcases Real.mul_eq_zero hmul0 with h2 | h2
      · exact absurd h2 hne
      · exact h2
    have hq_all := ih q hq_len (fun i => xs ⟨i.val + 1, by omega⟩)
      (fun i j hij => hinj ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (fun heq => by
        apply hij; exact Fin.ext (by have hv := congrArg Fin.val heq; simp at hv; omega)))
      hq_zero x
    rw [heval x, hrem, hr, hq_all]; grind

/-! ### Exact Definitions of PiStar (m matmuls), PiComp (T odd cubics), and Sign Error -/

inductive LinComb : List Poly → Poly → Prop
  | zero {ps} : LinComb ps []
  | add {ps p q} : LinComb ps p → LinComb ps q → LinComb ps (Poly.add p q)
  | smul {ps p} (c : Real) : LinComb ps p → LinComb ps (Poly.smul c p)
  | mem {ps p} : p ∈ ps → LinComb ps p

inductive SLPStepFrom (r : Poly) : Nat → List Poly → Prop
  | base : SLPStepFrom r 0 [[1], r]
  | mul {m ps p q} : SLPStepFrom r m ps → LinComb ps p → LinComb ps q →
                     SLPStepFrom r (m + 1) (Poly.mul p q :: ps)

/-- `InPiStar m p`: `p` is computable with at most `m` matrix-matrix multiplications
    and an arbitrary number of matrix additions and scalings (exact definition of
    `\Pi_{2^m}^*` in arXiv:2602.05394, Section 6.3). -/
def InPiStar (m : Nat) (p : Poly) : Prop :=
  ∃ ps, SLPStepFrom [0, 1] m ps ∧ LinComb ps p

/-- `InPiComp T p`: `p` is a composition of `T` odd cubic polynomials `a_t x + b_t x^3`
    (exact definition of `\Pi_{2^{2T}}^{\mathrm{comp}}` in arXiv:2602.05394, Section 6.3). -/
inductive InPiComp : Nat → Poly → Prop
  | zero : InPiComp 0 [0, 1]
  | succ {T p} (a b : Real) : InPiComp T p → InPiComp (T + 1) (Poly.comp [0, a, 0, b] p)

theorem LinComb.mono {ps1 ps2 : List Poly} (hsub : ∀ x, x ∈ ps1 → x ∈ ps2)
    {p : Poly} (h : LinComb ps1 p) : LinComb ps2 p := by
  induction h with
  | zero => exact LinComb.zero
  | add _ _ ih1 ih2 => exact LinComb.add ih1 ih2
  | smul c _ ih => exact LinComb.smul c ih
  | mem hm => exact LinComb.mem (hsub _ hm)

theorem LinComb.sub {ps : List Poly} {p q : Poly} (hp : LinComb ps p) (hq : LinComb ps q) :
    LinComb ps (Poly.sub p q) :=
  LinComb.add hp (LinComb.smul (-1) hq)

theorem LinComb.length_le {ps : List Poly} {d : Nat} (hall : ∀ q, q ∈ ps → q.length ≤ d + 1)
    {p : Poly} (hp : LinComb ps p) : p.length ≤ d + 1 := by
  induction hp with
  | zero => simp
  | @add p1 p2 _ _ ih1 ih2 =>
    have h := Poly.length_add_le p1 p2
    omega
  | smul c _ ih => rw [Poly.length_smul]; exact ih
  | mem hm => exact hall _ hm

theorem SLPStepFrom_length_le {r : Poly} {dr : Nat} (hr : r.length ≤ dr + 1) :
    ∀ {m ps}, SLPStepFrom r m ps → ∀ p, p ∈ ps → p.length ≤ dr * 2 ^ m + 1 := by
  intro m ps hstep
  induction hstep with
  | base =>
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp
    · simp only [Nat.pow_zero, Nat.mul_one]; exact hr
  | @mul m ps p q _ hp hq ih =>
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hmem
    · have hp_len := LinComb.length_le ih hp
      have hq_len := LinComb.length_le ih hq
      have hmul := Poly.length_mul_le p q hp_len hq_len
      have hpow : dr * 2 ^ (m + 1) = dr * 2 ^ m + dr * 2 ^ m := by
        rw [Nat.pow_succ]; grind
      omega
    · have h1 := ih u hmem
      have hpow : dr * 2 ^ m ≤ dr * 2 ^ (m + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ (by omega)
      omega

theorem InPiStar_length_le {m : Nat} {p : Poly} (h : InPiStar m p) : p.length ≤ 2 ^ m + 1 := by
  obtain ⟨ps, hstep, hlc⟩ := h
  have hall := SLPStepFrom_length_le (r := [0, 1]) (dr := 1) (by simp) hstep
  have h1 := LinComb.length_le hall hlc
  simpa using h1

theorem InPiStar_mono {m1 m2 : Nat} (hle : m1 ≤ m2) {p : Poly} (h : InPiStar m1 p) :
    InPiStar m2 p := by
  induction hle with
  | refl => exact h
  | @step k _ ih =>
    obtain ⟨ps, hstep, hlc⟩ := ih
    refine ⟨Poly.mul [] [] :: ps, SLPStepFrom.mul hstep LinComb.zero LinComb.zero, ?_⟩
    exact LinComb.mono (fun x hx => List.mem_cons_of_mem _ hx) hlc

theorem LinComb.eval_of_rel {ps1 ps2 : List Poly} (r : Poly)
    (hrel : ∀ u, u ∈ ps1 → ∃ v, LinComb ps2 v ∧ ∀ x, v.eval x = u.eval (r.eval x))
    {q : Poly} (hq : LinComb ps1 q) :
    ∃ v, LinComb ps2 v ∧ ∀ x, v.eval x = q.eval (r.eval x) := by
  induction hq with
  | zero => exact ⟨[], LinComb.zero, fun _ => rfl⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨v1, hv1, he1⟩ := ih1
    obtain ⟨v2, hv2, he2⟩ := ih2
    exact ⟨Poly.add v1 v2, LinComb.add hv1 hv2, fun x => by rw [Poly.eval_add, Poly.eval_add, he1, he2]⟩
  | smul c _ ih =>
    obtain ⟨v, hv, he⟩ := ih
    exact ⟨Poly.smul c v, LinComb.smul c hv, fun x => by rw [Poly.eval_smul, Poly.eval_smul, he]⟩
  | mem hm => exact hrel _ hm

theorem InPiStar_comp_eval {m1 m2 : Nat} {q r : Poly}
    (hq : InPiStar m1 q) (hr : InPiStar m2 r) :
    ∃ p : Poly, InPiStar (m1 + m2) p ∧ ∀ x, p.eval x = q.eval (r.eval x) := by
  obtain ⟨ps2, hstep2, hlc2⟩ := hr
  obtain ⟨ps1, hstep1, hlc1⟩ := hq
  have h1_mem : ∀ {k ps}, SLPStepFrom [0, 1] k ps → [1] ∈ ps := by
    intro k ps hs
    induction hs with
    | base => exact List.mem_cons_self
    | mul _ _ _ ih => exact List.mem_cons_of_mem _ ih
  have hbase : ∀ u, u ∈ ([[1], [0, 1]] : List Poly) →
      ∃ v, LinComb ps2 v ∧ ∀ x, v.eval x = u.eval (r.eval x) := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨[1], LinComb.mem (h1_mem hstep2), fun x => by simp [Poly.eval]; grind⟩
    · exact ⟨r, hlc2, fun x => by simp [Poly.eval]; grind⟩
  have hlift : ∀ {k ps}, SLPStepFrom [0, 1] k ps →
      ∃ ps', SLPStepFrom [0, 1] (k + m2) ps' ∧
        ∀ u, u ∈ ps → ∃ v, LinComb ps' v ∧ ∀ x, v.eval x = u.eval (r.eval x) := by
    intro k ps hs
    induction hs with
    | base =>
      refine ⟨ps2, by simpa using hstep2, hbase⟩
    | @mul k ps a b _ ha hb ih =>
      obtain ⟨ps', hstep', hrel⟩ := ih
      obtain ⟨va, hva, hea⟩ := LinComb.eval_of_rel r hrel ha
      obtain ⟨vb, hvb, heb⟩ := LinComb.eval_of_rel r hrel hb
      have hstep'' : SLPStepFrom [0, 1] ((k + 1) + m2) (Poly.mul va vb :: ps') := by
        have hk : k + 1 + m2 = (k + m2) + 1 := by omega
        rw [hk]
        exact SLPStepFrom.mul hstep' hva hvb
      refine ⟨Poly.mul va vb :: ps', hstep'', fun u hu => ?_⟩
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hmem
      · refine ⟨Poly.mul va vb, LinComb.mem List.mem_cons_self, fun x => ?_⟩
        rw [Poly.eval_mul, Poly.eval_mul, hea, heb]
      · obtain ⟨v, hv, hev⟩ := hrel u hmem
        exact ⟨v, LinComb.mono (fun y hy => List.mem_cons_of_mem _ hy) hv, hev⟩
  obtain ⟨ps', hstep', hrel⟩ := hlift hstep1
  obtain ⟨v, hv, hev⟩ := LinComb.eval_of_rel r hrel hlc1
  exact ⟨v, ⟨ps', hstep', hv⟩, hev⟩

theorem InPiStar_cubic (a b : Real) :
    ∃ p : Poly, InPiStar 2 p ∧ ∀ x, p.eval x = a * x + b * x ^ 3 := by
  let xPoly : Poly := [0, 1]
  let onePoly : Poly := [1]
  have s0 : SLPStepFrom [0, 1] 0 [onePoly, xPoly] := SLPStepFrom.base
  have lc1 : LinComb [onePoly, xPoly] onePoly := LinComb.mem List.mem_cons_self
  have lcx : LinComb [onePoly, xPoly] xPoly := LinComb.mem (List.mem_cons_of_mem _ List.mem_cons_self)
  let x2 := Poly.mul xPoly xPoly
  have s1 : SLPStepFrom [0, 1] 1 (x2 :: [onePoly, xPoly]) := SLPStepFrom.mul s0 lcx lcx
  have lcx' : LinComb (x2 :: [onePoly, xPoly]) xPoly :=
    LinComb.mono (fun y hy => List.mem_cons_of_mem _ hy) lcx
  have lc1' : LinComb (x2 :: [onePoly, xPoly]) onePoly :=
    LinComb.mono (fun y hy => List.mem_cons_of_mem _ hy) lc1
  have lcx2 : LinComb (x2 :: [onePoly, xPoly]) x2 := LinComb.mem List.mem_cons_self
  let q := Poly.add (Poly.smul a onePoly) (Poly.smul b x2)
  have lcq : LinComb (x2 :: [onePoly, xPoly]) q :=
    LinComb.add (LinComb.smul a lc1') (LinComb.smul b lcx2)
  let p := Poly.mul xPoly q
  have s2 : SLPStepFrom [0, 1] 2 (p :: x2 :: [onePoly, xPoly]) := SLPStepFrom.mul s1 lcx' lcq
  refine ⟨p, ⟨_, s2, LinComb.mem List.mem_cons_self⟩, fun x => ?_⟩
  simp only [p, q, x2, onePoly, xPoly, Poly.eval_mul, Poly.eval_add, Poly.eval_smul, Poly.eval]
  grind

/-- Exact domain `I_delta = [-1, -delta] ∪ [delta, 1]` and sign function on `I_delta`. -/
def InI (delta x : Real) : Prop :=
  (-1 ≤ x ∧ x ≤ -delta) ∨ (delta ≤ x ∧ x ≤ 1)

noncomputable def signVal (x : Real) : Real :=
  open Classical in if 0 ≤ x then 1 else -1

def UniformErrLe (delta : Real) (p : Poly) (eps : Real) : Prop :=
  ∀ x : Real, InI delta x → Real.abs (p.eval x - signVal x) ≤ eps

theorem signVal_pos {x : Real} (hx : (0 : Real) < x) : signVal x = 1 := by
  have h0 : (0 : Real) ≤ x := hx.1
  unfold signVal; simp [h0]

theorem signVal_neg {x : Real} (hx : x < 0) : signVal x = -1 := by
  unfold signVal
  have hnot : ¬ (0 : Real) ≤ x := Real.not_le.mpr hx
  simp [hnot]

/-! ============================================================================
    PART 4: Theorem 1 — Universal Upper Bound (T*(m, delta) ≤ m)
    ============================================================================ -/

/-- Chebyshev polynomial T_{2^m}(x), defined recursively by T_1(x) = x and T_{2k}(x) = 2 T_k(x)^2 - 1. -/
def chebPow2 : Nat → Poly
  | 0 => [0, 1]
  | m + 1 => Poly.sub (Poly.smul 2 (Poly.mul (chebPow2 m) (chebPow2 m))) [1]

theorem chebPow2_eval_succ (m : Nat) (x : Real) :
    (chebPow2 (m + 1)).eval x = 2 * ((chebPow2 m).eval x) ^ 2 - 1 := by
  simp only [chebPow2, Poly.eval_sub, Poly.eval_smul, Poly.eval_mul, Poly.eval]
  grind

theorem chebPow2_length (m : Nat) : (chebPow2 m).length ≤ 2 ^ m + 1 := by
  induction m with
  | zero => simp [chebPow2]
  | succ m ih =>
    simp only [chebPow2, Poly.sub, Poly.neg]
    have hmul := Poly.length_mul_le (chebPow2 m) (chebPow2 m) ih ih
    have h1 := Poly.length_add_le (Poly.smul 2 (Poly.mul (chebPow2 m) (chebPow2 m))) (Poly.smul (-1) [1])
    rw [Poly.length_smul, Poly.length_smul] at h1
    simp only [List.length_cons, List.length_nil] at h1
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    omega

theorem Real.pow_add (a : Real) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => change a ^ m = a ^ m * 1; grind
  | succ n ih =>
    change a ^ (m + n + 1) = a ^ m * (a ^ n * a)
    change (a ^ (m + n)) * a = a ^ m * (a ^ n * a)
    rw [ih]; grind

theorem Real.pow_mul_pow (a b : Real) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => change (1 : Real) = 1 * 1; grind
  | succ n ih =>
    change (a * b) ^ n * (a * b) = (a ^ n * a) * (b ^ n * b)
    rw [ih]; grind

theorem Real.pow_nonneg {a : Real} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => exact Real.zero_lt_one.1
  | succ n ih => exact Real.mul_nonneg ih ha

theorem Real.pow_pos {a : Real} (ha : (0 : Real) < a) (n : Nat) : (0 : Real) < a ^ n := by
  induction n with
  | zero => exact Real.zero_lt_one
  | succ n ih => exact Real.mul_pos ih ha

theorem Real.pow_le_pow {a b : Real} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Real.le_refl 1
  | succ n ih =>
    have hb : 0 ≤ b := Real.le_trans ha hab
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_right ih ha)
      (Real.mul_le_mul_of_nonneg_left hab (Real.pow_nonneg hb n))

theorem Real.pow_two_mul (a : Real) (n : Nat) : a ^ (2 * n) = (a ^ n) ^ 2 := by
  have h : 2 * n = n + n := by omega
  rw [h, Real.pow_add]; grind

theorem chebPow2_eval_cosh (m : Nat) {u : Real} (hu : u ≠ 0) :
    (chebPow2 m).eval ((u + Real.inv u) / 2) = (u ^ (2 ^ m) + (Real.inv u) ^ (2 ^ m)) / 2 := by
  induction m with
  | zero =>
    simp only [chebPow2, Poly.eval, Nat.pow_zero]
    have e1 : u ^ 1 = u := by change 1 * u = u; grind
    have e2 : (Real.inv u) ^ 1 = Real.inv u := by change 1 * Real.inv u = Real.inv u; grind
    rw [e1, e2]; grind
  | succ m ih =>
    rw [chebPow2_eval_succ, ih]
    have h2ne : (2 : Real) ≠ 0 := Real.two_pos.2.symm
    have h2 : (2 : Real) * Real.inv 2 = 1 := Real.mul_inv_cancel h2ne
    have hinv_u : u * Real.inv u = 1 := Real.mul_inv_cancel hu
    have hpow_prod : u ^ (2 ^ m) * (Real.inv u) ^ (2 ^ m) = 1 := by
      rw [← Real.pow_mul_pow, hinv_u]
      have h1pow : ∀ k : Nat, (1 : Real) ^ k = 1 := fun k => by
        induction k with | zero => rfl | succ k ihk => change (1 : Real) ^ k * 1 = 1; rw [ihk]; grind
      exact h1pow _
    have hpow_succ : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hpow_succ, Real.pow_add, Real.pow_add]
    change 2 * ((u ^ 2 ^ m + Real.inv u ^ 2 ^ m) * Real.inv 2) ^ 2 - 1 =
           (u ^ 2 ^ m * u ^ 2 ^ m + Real.inv u ^ 2 ^ m * Real.inv u ^ 2 ^ m) * Real.inv 2
    -- Multiply both sides by 2 to avoid fractions
    have hmul2 : (2 * ((u ^ 2 ^ m + Real.inv u ^ 2 ^ m) * Real.inv 2) ^ 2 - 1) * 2 =
                 ((u ^ 2 ^ m * u ^ 2 ^ m + Real.inv u ^ 2 ^ m * Real.inv u ^ 2 ^ m) * Real.inv 2) * 2 := by
      have eL : (2 * ((u ^ 2 ^ m + Real.inv u ^ 2 ^ m) * Real.inv 2) ^ 2 - 1) * 2 =
                ((u ^ 2 ^ m + Real.inv u ^ 2 ^ m) * (2 * Real.inv 2)) ^ 2 - 2 := by grind
      have eR : ((u ^ 2 ^ m * u ^ 2 ^ m + Real.inv u ^ 2 ^ m * Real.inv u ^ 2 ^ m) * Real.inv 2) * 2 =
                (u ^ 2 ^ m * u ^ 2 ^ m + Real.inv u ^ 2 ^ m * Real.inv u ^ 2 ^ m) * (2 * Real.inv 2) := by grind
      rw [eL, eR, h2]
      have e3 : (u ^ 2 ^ m + Real.inv u ^ 2 ^ m) ^ 2 - 2 =
                u ^ 2 ^ m * u ^ 2 ^ m + Real.inv u ^ 2 ^ m * Real.inv u ^ 2 ^ m +
                2 * (u ^ 2 ^ m * Real.inv u ^ 2 ^ m) - 2 := by grind
      have e4 : ((u ^ 2 ^ m + Real.inv u ^ 2 ^ m) * 1) ^ 2 - 2 = (u ^ 2 ^ m + Real.inv u ^ 2 ^ m) ^ 2 - 2 := by grind
      rw [e4, e3, hpow_prod]; grind
    calc 2 * ((u ^ 2 ^ m + Real.inv u ^ 2 ^ m) * Real.inv 2) ^ 2 - 1
        = ((2 * ((u ^ 2 ^ m + Real.inv u ^ 2 ^ m) * Real.inv 2) ^ 2 - 1) * 2) * Real.inv 2 := by
          have : ((2 * ((u ^ 2 ^ m + Real.inv u ^ 2 ^ m) * Real.inv 2) ^ 2 - 1) * 2) * Real.inv 2 =
                 (2 * ((u ^ 2 ^ m + Real.inv u ^ 2 ^ m) * Real.inv 2) ^ 2 - 1) * (2 * Real.inv 2) := by grind
          rw [this, h2]; grind
      _ = (((u ^ 2 ^ m * u ^ 2 ^ m + Real.inv u ^ 2 ^ m * Real.inv u ^ 2 ^ m) * Real.inv 2) * 2) * Real.inv 2 := by
          rw [hmul2]
      _ = (u ^ 2 ^ m * u ^ 2 ^ m + Real.inv u ^ 2 ^ m * Real.inv u ^ 2 ^ m) * Real.inv 2 := by
          have : (((u ^ 2 ^ m * u ^ 2 ^ m + Real.inv u ^ 2 ^ m * Real.inv u ^ 2 ^ m) * Real.inv 2) * 2) * Real.inv 2 =
                 ((u ^ 2 ^ m * u ^ 2 ^ m + Real.inv u ^ 2 ^ m * Real.inv u ^ 2 ^ m) * Real.inv 2) * (2 * Real.inv 2) := by grind
          rw [this, h2]; grind

theorem Real.neg_one_le_zero : (-1 : Real) ≤ 0 := by
  have h := Real.neg_le_neg Real.zero_lt_one.1
  have e : -(0 : Real) = 0 := by grind
  rwa [e] at h

/-- Alternating ±1 points of T_{2^m} on [-1, 1], proved purely via PolyIVT and T_{2k} = 2 T_k^2 - 1. -/
theorem chebPow2_alt (m : Nat) :
    ∃ xs : Fin (2 ^ m + 1) → Real,
      (∀ i j : Fin (2 ^ m + 1), i.val < j.val → xs i < xs j) ∧
      (∀ i : Fin (2 ^ m + 1), -1 ≤ xs i ∧ xs i ≤ 1) ∧
      (∀ i : Fin (2 ^ m + 1), (chebPow2 m).eval (xs i) = if (2 ^ m - i.val) % 2 = 0 then 1 else -1) := by
  induction m with
  | zero =>
    refine ⟨fun i => if i.val = 0 then -1 else 1, ?_, ?_, ?_⟩
    · intro i j hij
      have hi : i.val = 0 := by omega
      have hj : j.val = 1 := by omega
      simp only [hi, hj, ↓reduceIte, Nat.one_ne_zero]
      refine ⟨Real.le_trans Real.neg_one_le_zero Real.zero_lt_one.1, ?_⟩
      intro heq
      have h2 : (2 : Real) = 0 := by grind
      exact Real.two_pos.2 h2.symm
    · intro i
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        exact ⟨Real.le_refl (-1), Real.le_trans Real.neg_one_le_zero Real.zero_lt_one.1⟩
      · simp only [hi, ↓reduceIte]
        exact ⟨Real.le_trans Real.neg_one_le_zero Real.zero_lt_one.1, Real.le_refl 1⟩
    · intro i
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte, chebPow2, Poly.eval]; grind
      · have hi1 : i.val = 1 := by omega
        simp only [hi1, Nat.one_ne_zero, ↓reduceIte, chebPow2, Poly.eval]; grind
  | succ m ih =>
    obtain ⟨xs, hinc, hbd, hval⟩ := ih
    have hy : ∀ j : Fin (2 ^ m), ∃ y : Real,
        xs ⟨j.val, by omega⟩ < y ∧ y < xs ⟨j.val + 1, by omega⟩ ∧ (chebPow2 m).eval y = 0 := by
      intro j
      have hlt := hinc ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ (by simp)
      have hv1 := hval ⟨j.val, by omega⟩
      have hv2 := hval ⟨j.val + 1, by omega⟩
      have hneg1_le0 := Real.neg_one_le_zero
      by_cases hp : (2 ^ m - j.val) % 2 = 0
      · have hp2 : ¬ (2 ^ m - (j.val + 1)) % 2 = 0 := by omega
        simp only [hp, ↓reduceIte] at hv1
        simp only [hp2, ↓reduceIte] at hv2
        obtain ⟨y, hy1, hy2, hy0⟩ := poly_ivt_ge (chebPow2 m) hlt.1 (hv1 ▸ Real.zero_lt_one.1) (hv2 ▸ hneg1_le0)
        refine ⟨y, ⟨hy1, fun heq => Real.zero_lt_one.2 (by rw [← hv1, heq, hy0])⟩,
                   ⟨hy2, fun heq => Real.zero_lt_one.2 (by
                     have h1 : (-1 : Real) = 0 := by rw [← hv2, ← heq, hy0]
                     grind)⟩, hy0⟩
      · have hp2 : (2 ^ m - (j.val + 1)) % 2 = 0 := by omega
        simp only [hp, ↓reduceIte] at hv1
        simp only [hp2, ↓reduceIte] at hv2
        obtain ⟨y, hy1, hy2, hy0⟩ := poly_ivt (chebPow2 m) hlt.1 (hv1 ▸ hneg1_le0) (hv2 ▸ Real.zero_lt_one.1)
        refine ⟨y, ⟨hy1, fun heq => Real.zero_lt_one.2 (by
                     have h1 : (-1 : Real) = 0 := by rw [← hv1, heq, hy0]
                     grind)⟩,
                   ⟨hy2, fun heq => Real.zero_lt_one.2 (by rw [← hv2, ← heq, hy0])⟩, hy0⟩
    let y : Fin (2 ^ m) → Real := fun j => Classical.choose (hy j)
    have hy_spec : ∀ j : Fin (2 ^ m),
        xs ⟨j.val, by omega⟩ < y j ∧ y j < xs ⟨j.val + 1, by omega⟩ ∧ (chebPow2 m).eval (y j) = 0 :=
      fun j => Classical.choose_spec (hy j)
    -- Interleave: index 2*j -> xs j, index 2*j+1 -> y j
    let zs : Fin (2 ^ (m + 1) + 1) → Real := fun i =>
      if h : i.val % 2 = 0 then xs ⟨i.val / 2, by have := Nat.pow_succ 2 m; omega⟩
      else y ⟨i.val / 2, by have := Nat.pow_succ 2 m; omega⟩
    have hstep : ∀ k : Nat, (hk : k < 2 ^ (m + 1)) → zs ⟨k, by omega⟩ < zs ⟨k + 1, by omega⟩ := by
      intro k hk
      by_cases hev : k % 2 = 0
      · have hodd : ¬ (k + 1) % 2 = 0 := by omega
        have hdiv : (k + 1) / 2 = k / 2 := by omega
        simp only [zs, hev, hodd, ↓reduceDIte]
        have hspec := hy_spec ⟨k / 2, by have := Nat.pow_succ 2 m; omega⟩
        have hidx : (⟨(k + 1) / 2, by have := Nat.pow_succ 2 m; omega⟩ : Fin (2 ^ m)) =
                    ⟨k / 2, by have := Nat.pow_succ 2 m; omega⟩ := Fin.ext hdiv
        rw [hidx]; exact hspec.1
      · have hev2 : (k + 1) % 2 = 0 := by omega
        have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
        simp only [zs, hev, hev2, ↓reduceDIte]
        have hspec := hy_spec ⟨k / 2, by have := Nat.pow_succ 2 m; omega⟩
        have hidx : (⟨(k + 1) / 2, by have := Nat.pow_succ 2 m; omega⟩ : Fin (2 ^ m + 1)) =
                    ⟨k / 2 + 1, by have := Nat.pow_succ 2 m; omega⟩ := Fin.ext hdiv
        rw [hidx]; exact hspec.2.1
    have hinc_z : ∀ i j : Fin (2 ^ (m + 1) + 1), i.val < j.val → zs i < zs j := by
      intro i j hij
      -- Induct on j.val - i.val
      have hgen : ∀ d : Nat, ∀ a : Nat, (ha : a + d + 1 < 2 ^ (m + 1) + 1) →
          zs ⟨a, by omega⟩ < zs ⟨a + d + 1, ha⟩ := by
        intro d; induction d with
        | zero => intro a ha; exact hstep a (by omega)
        | succ d ihd =>
          intro a ha
          exact Real.lt_trans (ihd a (by omega)) (hstep (a + d + 1) (by omega))
      have hd : j.val = i.val + (j.val - i.val - 1) + 1 := by omega
      have h1 := hgen (j.val - i.val - 1) i.val (by omega)
      have hi_eq : (⟨i.val, by omega⟩ : Fin (2 ^ (m + 1) + 1)) = i := Fin.ext rfl
      have hj_eq : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin (2 ^ (m + 1) + 1)) = j :=
        Fin.ext (by change i.val + (j.val - i.val - 1) + 1 = j.val; omega)
      rwa [hi_eq, hj_eq] at h1
    refine ⟨zs, hinc_z, ?_, ?_⟩
    · intro i
      by_cases hev : i.val % 2 = 0
      · simp only [zs, hev, ↓reduceDIte]; exact hbd _
      · simp only [zs, hev, ↓reduceDIte]
        have hspec := hy_spec ⟨i.val / 2, by have := Nat.pow_succ 2 m; omega⟩
        exact ⟨Real.le_trans (hbd _).1 hspec.1.1, Real.le_trans hspec.2.1.1 (hbd _).2⟩
    · intro i
      rw [chebPow2_eval_succ]
      have h2m_even : 2 ^ (m + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      by_cases hev : i.val % 2 = 0
      · simp only [zs, hev, ↓reduceDIte]
        have hv := hval ⟨i.val / 2, by have := Nat.pow_succ 2 m; omega⟩
        have hsq : ((chebPow2 m).eval (xs ⟨i.val / 2, by have := Nat.pow_succ 2 m; omega⟩)) ^ 2 = 1 := by
          rw [hv]; split <;> grind
        rw [hsq]
        have hpar : (2 ^ (m + 1) - i.val) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte]; grind
      · simp only [zs, hev, ↓reduceDIte]
        have hv := (hy_spec ⟨i.val / 2, by have := Nat.pow_succ 2 m; omega⟩).2.2
        rw [hv]
        have hpar : ¬ (2 ^ (m + 1) - i.val) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte]; grind

/-- Chebyshev's extremal theorem for T_{2^m}: if deg(h) ≤ 2^m and |h| ≤ M on [-1, 1],
    then for any t0 < -1, |h(t0)| ≤ M * |T_{2^m}(t0)|. -/
theorem chebPow2_extremal (m : Nat) (h : Poly) (hlen : h.length ≤ 2 ^ m + 1)
    {M : Real} (hM : ∀ t : Real, -1 ≤ t → t ≤ 1 → Real.abs (h.eval t) ≤ M)
    {t0 : Real} (ht0 : t0 < -1) :
    Real.abs (h.eval t0) ≤ M * Real.abs ((chebPow2 m).eval t0) := by
  -- First show |T_{2^m}(t0)| > 0 (in fact, for m ≥ 1, T_{2^m}(t0) > 1; for m = 0, T_1(t0) = t0 < -1)
  have hT_ne : (chebPow2 m).eval t0 ≠ 0 := by
    cases m with
    | zero =>
      simp only [chebPow2, Poly.eval]
      intro hz
      have ht0_0 : t0 = 0 := by grind
      have hneg1_lt0 : (-1 : Real) < 0 := ⟨Real.neg_one_le_zero, fun heq => Real.zero_lt_one.2 (by grind)⟩
      exact (Real.lt_trans ht0 hneg1_lt0).2 ht0_0
    | succ m' =>
      have hgt1 : ∀ k : Nat, (1 : Real) < (chebPow2 (k + 1)).eval t0 := by
        intro k; induction k with
        | zero =>
          rw [chebPow2_eval_succ]
          simp only [chebPow2, Poly.eval]
          have h1 : (1 : Real) < -t0 := by
            have h := Real.neg_le_neg ht0.1
            have e : -(-1 : Real) = 1 := by grind
            rw [e] at h
            exact ⟨h, fun heq => ht0.2 (by grind)⟩
          have hsq : (1 : Real) < t0 * t0 := by
            have hdiff : (0 : Real) < (-t0 - 1) * (-t0 + 1) :=
              Real.mul_pos ⟨Real.le_iff_sub_nonneg.mp h1.1, fun hz => h1.2 (by grind)⟩
                (Real.lt_of_lt_of_le Real.zero_lt_one (Real.add_le_add h1.1 (Real.le_refl 1) |> fun s => by
                  have h2 : (1 : Real) ≤ 1 + 1 := by
                    have ha := Real.add_le_add (Real.le_refl (1 : Real)) Real.zero_lt_one.1
                    have e : (1 : Real) + 0 = 1 := by grind
                    rwa [e] at ha
                  exact Real.le_trans h2 s))
            have e : (-t0 - 1) * (-t0 + 1) = t0 * t0 - 1 := by grind
            rw [e] at hdiff
            exact ⟨Real.le_iff_sub_nonneg.mpr hdiff.1, fun heq => hdiff.2 (by grind)⟩
          have e : 2 * (0 + t0 * (1 + t0 * 0)) ^ 2 - 1 - 1 = 2 * (t0 * t0 - 1) := by grind
          have hp : (0 : Real) < 2 * (t0 * t0 - 1) :=
            Real.mul_pos Real.two_pos ⟨Real.le_iff_sub_nonneg.mp hsq.1, fun hz => hsq.2 (by grind)⟩
          rw [← e] at hp
          exact ⟨Real.le_iff_sub_nonneg.mpr hp.1, fun heq => hp.2 (by grind)⟩
        | succ k ihk =>
          rw [chebPow2_eval_succ]
          let v := (chebPow2 (k + 1)).eval t0
          have hv1 : (1 : Real) < v := ihk
          have hdiff : (0 : Real) < (v - 1) * (v + 1) :=
            Real.mul_pos ⟨Real.le_iff_sub_nonneg.mp hv1.1, fun hz => hv1.2 (by grind)⟩
              (Real.lt_of_lt_of_le Real.zero_lt_one (Real.add_le_add hv1.1 (Real.le_refl 1) |> fun s => by
                have h2 : (1 : Real) ≤ 1 + 1 := by
                  have ha := Real.add_le_add (Real.le_refl (1 : Real)) Real.zero_lt_one.1
                  have e : (1 : Real) + 0 = 1 := by grind
                  rwa [e] at ha
                exact Real.le_trans h2 s))
          have e : 2 * v ^ 2 - 1 - 1 = 2 * ((v - 1) * (v + 1)) := by grind
          have hp : (0 : Real) < 2 * ((v - 1) * (v + 1)) := Real.mul_pos Real.two_pos hdiff
          rw [← e] at hp
          exact ⟨Real.le_iff_sub_nonneg.mpr hp.1, fun heq => hp.2 (by grind)⟩
      exact (Real.lt_trans Real.zero_lt_one (hgt1 m')).2.symm
  -- Proof by contradiction
  exact Classical.byContradiction fun hnot => by
    have hgt : M * Real.abs ((chebPow2 m).eval t0) < Real.abs (h.eval t0) := Real.not_le.mp hnot
    have hTabs_pos : (0 : Real) < Real.abs ((chebPow2 m).eval t0) :=
      ⟨Real.abs_nonneg _, fun hz => hT_ne (Real.abs_eq_zero.mp hz.symm)⟩
    let c := h.eval t0 / (chebPow2 m).eval t0
    have hc_abs : M < Real.abs c := by
      have habs_c : Real.abs c * Real.abs ((chebPow2 m).eval t0) = Real.abs (h.eval t0) := by
        rw [← Real.abs_mul]
        congr 1; exact Real.div_mul_cancel hT_ne
      rw [← habs_c] at hgt
      have h1 := Real.mul_le_mul_of_nonneg_right hgt.1 (Real.inv_pos hTabs_pos).1
      have hL : M * Real.abs ((chebPow2 m).eval t0) * Real.inv (Real.abs ((chebPow2 m).eval t0)) = M := by
        change (M * Real.abs ((chebPow2 m).eval t0)) / Real.abs ((chebPow2 m).eval t0) = M
        exact Real.mul_div_cancel hTabs_pos.2.symm
      have hR : Real.abs c * Real.abs ((chebPow2 m).eval t0) * Real.inv (Real.abs ((chebPow2 m).eval t0)) = Real.abs c := by
        change (Real.abs c * Real.abs ((chebPow2 m).eval t0)) / Real.abs ((chebPow2 m).eval t0) = Real.abs c
        exact Real.mul_div_cancel hTabs_pos.2.symm
      rw [hL, hR] at h1
      exact ⟨h1, fun heq => hgt.2 (by rw [heq])⟩
    -- Define f = c * T_{2^m} - h (degree ≤ 2^m, f(t0) = 0, and f alternates sign at the 2^m + 1 points!)
    let f := Poly.sub (Poly.smul c (chebPow2 m)) h
    have hf_eval : ∀ x, f.eval x = c * (chebPow2 m).eval x - h.eval x := fun x => by
      simp [f, Poly.eval_sub, Poly.eval_smul]
    have hf_t0 : f.eval t0 = 0 := by
      rw [hf_eval, Real.div_mul_cancel hT_ne]; grind
    have hf_len : f.length ≤ 2 ^ m + 1 := by
      simp only [f, Poly.sub, Poly.neg]
      have h1 := Poly.length_add_le (Poly.smul c (chebPow2 m)) (Poly.smul (-1) h)
      rw [Poly.length_smul, Poly.length_smul] at h1
      have h2 := chebPow2_length m
      omega
    obtain ⟨xs, hinc, hbd, hval⟩ := chebPow2_alt m
    -- For each j < 2^m, f has a root r_j strictly between xs j and xs (j+1)
    have hroot : ∀ j : Fin (2 ^ m), ∃ r : Real,
        xs ⟨j.val, by omega⟩ < r ∧ r < xs ⟨j.val + 1, by omega⟩ ∧ f.eval r = 0 := by
      intro j
      have hlt := hinc ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ (by simp)
      have hv1 := hval ⟨j.val, by omega⟩
      have hv2 := hval ⟨j.val + 1, by omega⟩
      have hM1 := hM (xs ⟨j.val, by omega⟩) (hbd _).1 (hbd _).2
      have hM2 := hM (xs ⟨j.val + 1, by omega⟩) (hbd _).1 (hbd _).2
      -- Helper: if s ∈ {1, -1} and c*s > M ≥ |h(x)| then f(x) > 0; if c*s < -M then f(x) < 0
      have hpos_of : ∀ x s, (chebPow2 m).eval x = s → M < c * s → Real.abs (h.eval x) ≤ M → (0 : Real) < f.eval x := by
        intro x s hs hcs hMx
        rw [hf_eval, hs]
        have hxle : h.eval x ≤ M := Real.le_trans (Real.le_abs_self _) hMx
        have hlt' := Real.lt_of_le_of_lt hxle hcs
        exact ⟨Real.le_iff_sub_nonneg.mp hlt'.1, fun hz => hlt'.2 (by grind)⟩
      have hneg_of : ∀ x s, (chebPow2 m).eval x = s → c * s < -M → Real.abs (h.eval x) ≤ M → f.eval x < 0 := by
        intro x s hs hcs hMx
        rw [hf_eval, hs]
        have hxge : -M ≤ h.eval x := (Real.abs_le.mp hMx).1
        have hlt' := Real.lt_of_lt_of_le hcs hxge
        have hsub : c * s - h.eval x ≤ 0 := by
          have := Real.add_le_add_right hlt'.1 (-h.eval x)
          have e1 : c * s + -h.eval x = c * s - h.eval x := by grind
          have e2 : h.eval x + -h.eval x = 0 := by grind
          rwa [e1, e2] at this
        exact ⟨hsub, fun hz => hlt'.2 (by grind)⟩
      -- Determine sign of c
      by_cases hc0 : 0 ≤ c
      · have hMc : M < c := by rwa [Real.abs_of_nonneg hc0] at hc_abs
        have hcM : -c < -M := by
          have h := Real.neg_le_neg hMc.1
          exact ⟨h, fun heq => hMc.2 (by grind)⟩
        by_cases hp : (2 ^ m - j.val) % 2 = 0
        · have hp2 : ¬ (2 ^ m - (j.val + 1)) % 2 = 0 := by omega
          simp only [hp, ↓reduceIte] at hv1; simp only [hp2, ↓reduceIte] at hv2
          have hf1 := hpos_of _ 1 hv1 (by have e : c * 1 = c := by grind
                                          rwa [e]) hM1
          have hf2 := hneg_of _ (-1) hv2 (by have e : c * (-1) = -c := by grind
                                             rwa [e]) hM2
          obtain ⟨r, hr1, hr2, hr0⟩ := poly_ivt_ge f hlt.1 hf1.1 hf2.1
          exact ⟨r, ⟨hr1, fun heq => hf1.2 (by rw [heq, hr0])⟩, ⟨hr2, fun heq => hf2.2 (by rw [← heq, hr0])⟩, hr0⟩
        · have hp2 : (2 ^ m - (j.val + 1)) % 2 = 0 := by omega
          simp only [hp, ↓reduceIte] at hv1; simp only [hp2, ↓reduceIte] at hv2
          have hf1 := hneg_of _ (-1) hv1 (by have e : c * (-1) = -c := by grind
                                             rwa [e]) hM1
          have hf2 := hpos_of _ 1 hv2 (by have e : c * 1 = c := by grind
                                          rwa [e]) hM2
          obtain ⟨r, hr1, hr2, hr0⟩ := poly_ivt f hlt.1 hf1.1 hf2.1
          exact ⟨r, ⟨hr1, fun heq => hf1.2 (by rw [heq, hr0])⟩, ⟨hr2, fun heq => hf2.2 (by rw [← heq, hr0])⟩, hr0⟩
      · have hMc : M < -c := by
          have habs : Real.abs c = -c := by unfold Real.abs; simp [hc0]
          rwa [habs] at hc_abs
        have hcM : c < -M := by
          have h := Real.neg_le_neg hMc.1
          have e : -(-c) = c := by grind
          rw [e] at h
          exact ⟨h, fun heq => hMc.2 (by grind)⟩
        by_cases hp : (2 ^ m - j.val) % 2 = 0
        · have hp2 : ¬ (2 ^ m - (j.val + 1)) % 2 = 0 := by omega
          simp only [hp, ↓reduceIte] at hv1; simp only [hp2, ↓reduceIte] at hv2
          have hf1 := hneg_of _ 1 hv1 (by have e : c * 1 = c := by grind
                                          rwa [e]) hM1
          have hf2 := hpos_of _ (-1) hv2 (by have e : c * (-1) = -c := by grind
                                             rwa [e]) hM2
          obtain ⟨r, hr1, hr2, hr0⟩ := poly_ivt f hlt.1 hf1.1 hf2.1
          exact ⟨r, ⟨hr1, fun heq => hf1.2 (by rw [heq, hr0])⟩, ⟨hr2, fun heq => hf2.2 (by rw [← heq, hr0])⟩, hr0⟩
        · have hp2 : (2 ^ m - (j.val + 1)) % 2 = 0 := by omega
          simp only [hp, ↓reduceIte] at hv1; simp only [hp2, ↓reduceIte] at hv2
          have hf1 := hpos_of _ (-1) hv1 (by have e : c * (-1) = -c := by grind
                                             rwa [e]) hM1
          have hf2 := hneg_of _ 1 hv2 (by have e : c * 1 = c := by grind
                                          rwa [e]) hM2
          obtain ⟨r, hr1, hr2, hr0⟩ := poly_ivt_ge f hlt.1 hf1.1 hf2.1
          exact ⟨r, ⟨hr1, fun heq => hf1.2 (by rw [heq, hr0])⟩, ⟨hr2, fun heq => hf2.2 (by rw [← heq, hr0])⟩, hr0⟩
    -- Collect the 2^m + 1 distinct roots: r_0, ..., r_{2^m - 1} in (-1, 1) and t0 < -1
    let roots : Fin (2 ^ m + 1) → Real := fun i =>
      if hi : i.val < 2 ^ m then Classical.choose (hroot ⟨i.val, hi⟩) else t0
    have hroots_zero : ∀ i : Fin (2 ^ m + 1), f.eval (roots i) = 0 := by
      intro i; dsimp only [roots]; split
      · rename_i hi; exact (Classical.choose_spec (hroot ⟨i.val, hi⟩)).2.2
      · exact hf_t0
    have hroots_inj : ∀ i j : Fin (2 ^ m + 1), i ≠ j → roots i ≠ roots j := by
      intro i j hij
      have hlt_root : ∀ a b : Fin (2 ^ m), a.val < b.val →
          Classical.choose (hroot a) < Classical.choose (hroot b) := by
        intro a b hab
        have ha := Classical.choose_spec (hroot a)
        have hb := Classical.choose_spec (hroot b)
        by_cases hsucc : a.val + 1 = b.val
        · have heq : (⟨a.val + 1, by omega⟩ : Fin (2 ^ m + 1)) = ⟨b.val, by omega⟩ := Fin.ext hsucc
          have ha2 : Classical.choose (hroot a) < xs ⟨b.val, by omega⟩ := heq ▸ ha.2.1
          exact Real.lt_trans ha2 hb.1
        · exact Real.lt_trans ha.2.1 (Real.lt_trans (hinc ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩ (by simp; omega)) hb.1)
      have hgt_t0 : ∀ a : Fin (2 ^ m), t0 < Classical.choose (hroot a) := by
        intro a
        have ha := Classical.choose_spec (hroot a)
        exact Real.lt_trans (Real.lt_of_lt_of_le ht0 (hbd ⟨a.val, by omega⟩).1) ha.1
      dsimp only [roots]
      split <;> split
      · rename_i hi hj
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with h1 | h2
        · exact (hlt_root ⟨i.val, hi⟩ ⟨j.val, hj⟩ h1).2
        · exact (hlt_root ⟨j.val, hj⟩ ⟨i.val, hi⟩ h2).2.symm
      · rename_i hi _
        exact (hgt_t0 ⟨i.val, hi⟩).2.symm
      · rename_i _ hj
        exact (hgt_t0 ⟨j.val, hj⟩).2
      · rename_i hi hj
        exact absurd (Fin.ext (by omega : i.val = j.val)) hij
    have h2m_pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
    have hf_zero := poly_roots_bound (2 ^ m) f hf_len roots hroots_inj hroots_zero (xs ⟨0, by omega⟩)
    -- Contradiction: f(xs 0) = 0, but |c * T(xs 0)| = |c| > M ≥ |h(xs 0)|!
    rw [hf_eval] at hf_zero
    have hT0_abs : Real.abs ((chebPow2 m).eval (xs ⟨0, by omega⟩)) = 1 := by
      rw [hval ⟨0, by omega⟩]; split
      · exact Real.abs_of_nonneg Real.zero_lt_one.1
      · rw [Real.abs_neg]; exact Real.abs_of_nonneg Real.zero_lt_one.1
    have hceq : h.eval (xs ⟨0, by omega⟩) = c * (chebPow2 m).eval (xs ⟨0, by omega⟩) := by grind
    have habs_eq : Real.abs (h.eval (xs ⟨0, by omega⟩)) = Real.abs c := by
      rw [hceq, Real.abs_mul, hT0_abs]; grind
    have hM0 := hM (xs ⟨0, by omega⟩) (hbd _).1 (hbd _).2
    rw [habs_eq] at hM0
    exact hc_abs.2 (Real.le_antisymm hc_abs.1 hM0)

/-! ### Odd Symmetrization, Even Extraction, and Degree-2^m Lower Bound on PiStar -/

def Poly.oddPart : Poly → Poly
  | [] => []
  | [_] => []
  | _ :: c1 :: rest => 0 :: c1 :: Poly.oddPart rest

def Poly.evenExtract : Poly → Poly
  | [] => []
  | [c0] => [c0]
  | c0 :: _ :: rest => c0 :: Poly.evenExtract rest

theorem Poly.oddPart_length (p : Poly) : (Poly.oddPart p).length ≤ p.length := by
  match p with
  | [] => simp [Poly.oddPart]
  | [_] => simp [Poly.oddPart]
  | _ :: _ :: rest =>
    simp only [Poly.oddPart, List.length_cons]
    have ih := Poly.oddPart_length rest
    omega

theorem Poly.oddPart_eval (p : Poly) (x : Real) :
    (Poly.oddPart p).eval x * 2 = p.eval x - p.eval (-x) := by
  match p with
  | [] => simp [Poly.oddPart, Poly.eval]; grind
  | [c0] => simp [Poly.oddPart, Poly.eval]; grind
  | c0 :: c1 :: rest =>
    simp only [Poly.oddPart, Poly.eval]
    have ih := Poly.oddPart_eval rest x
    have e : (0 + x * (c1 + x * (Poly.oddPart rest).eval x)) * 2 =
             2 * c1 * x + x * x * ((Poly.oddPart rest).eval x * 2) := by grind
    rw [e, ih]; grind

theorem Poly.evenExtract_length (q : Poly) : (Poly.evenExtract q).length ≤ (q.length + 1) / 2 := by
  match q with
  | [] => simp [Poly.evenExtract]
  | [_] => simp [Poly.evenExtract]
  | _ :: _ :: rest =>
    simp only [Poly.evenExtract, List.length_cons]
    have ih := Poly.evenExtract_length rest
    omega

theorem Poly.evenExtract_eval (q : Poly) (x : Real) :
    (Poly.evenExtract q).eval (x * x) * 2 = q.eval x + q.eval (-x) := by
  match q with
  | [] => simp [Poly.evenExtract, Poly.eval]; grind
  | [c0] => simp [Poly.evenExtract, Poly.eval]; grind
  | c0 :: c1 :: rest =>
    simp only [Poly.evenExtract, Poly.eval]
    have ih := Poly.evenExtract_eval rest x
    have e : (c0 + x * x * (Poly.evenExtract rest).eval (x * x)) * 2 =
             2 * c0 + x * x * ((Poly.evenExtract rest).eval (x * x) * 2) := by grind
    rw [e, ih]; grind

theorem Real.one_add_pos {a : Real} (ha : 0 ≤ a) : (0 : Real) < 1 + a := by
  have h1 : (1 : Real) ≤ 1 + a := by
    have s := Real.add_le_add (Real.le_refl (1 : Real)) ha
    have e : (1 : Real) + 0 = 1 := by grind
    rwa [e] at s
  exact Real.lt_of_lt_of_le Real.zero_lt_one h1

theorem Poly.comp_linear_length (h : Poly) (a b : Real) :
    (Poly.comp h [a, b]).length ≤ h.length := by
  induction h with
  | nil => simp [Poly.comp]
  | cons c q ih =>
    cases q with
    | nil => simp [Poly.comp]
    | cons d q' =>
      simp only [Poly.comp]
      have hlen_ab : ([a, b] : Poly).length ≤ 1 + 1 := by simp
      have hlen_q : (Poly.comp (d :: q') [a, b]).length ≤ (d :: q').length := ih
      have hmul := Poly.length_mul_le [a, b] (Poly.comp (d :: q') [a, b]) hlen_ab
        (by simp only [List.length_cons] at hlen_q ⊢; omega :
            (Poly.comp (d :: q') [a, b]).length ≤ q'.length + 1)
      have hadd := Poly.length_add_le [c] (Poly.mul [a, b] (Poly.comp (d :: q') [a, b]))
      simp only [List.length_cons, List.length_nil] at hadd hmul ⊢
      omega

/-- Sharp degree-2^m lower bound on `\Pi_{2^m}^*`: for EVERY `m : Nat`, EVERY `0 < delta < 1`,
    and EVERY `p ∈ InPiStar m`, `UniformErrLe delta p eps → ((1 - delta) / (1 + delta))^(2^m) ≤ eps`. -/
theorem piStar_lower_bound (m : Nat) {delta : Real} (hd0 : (0 : Real) < delta) (hd1 : delta < 1)
    {p : Poly} (hp : InPiStar m p) {eps : Real} (herr : UniformErrLe delta p eps) :
    ((1 - delta) / (1 + delta)) ^ (2 ^ m) ≤ eps := by
  have hp_len : p.length ≤ 2 ^ m + 1 := InPiStar_length_le hp
  have heps_nn : 0 ≤ eps := by
    have h1 := herr 1 (Or.inr ⟨hd1.1, Real.le_refl 1⟩)
    exact Real.le_trans (Real.abs_nonneg _) h1
  have h1pd_pos : (0 : Real) < 1 + delta :=
    Real.lt_of_lt_of_le Real.zero_lt_one (Real.add_le_add (Real.le_refl 1) hd0.1 |> fun s => by
      have e : (1 : Real) + 0 = 1 := by grind
      rwa [e] at s)
  have h1md_pos : (0 : Real) < 1 - delta :=
    ⟨Real.le_iff_sub_nonneg.mp hd1.1, fun hz => hd1.2 (by grind)⟩
  have hratio_nn : (0 : Real) ≤ (1 - delta) / (1 + delta) :=
    Real.mul_nonneg h1md_pos.1 (Real.inv_pos h1pd_pos).1
  have hratio_le1 : (1 - delta) / (1 + delta) ≤ 1 := by
    rw [Real.div_le_iff h1pd_pos]
    have e : 1 * (1 + delta) - (1 - delta) = 2 * delta := by grind
    exact Real.le_iff_sub_nonneg.mpr (e ▸ Real.mul_nonneg Real.two_pos.1 hd0.1)
  -- If 1 ≤ eps, the bound ((1-delta)/(1+delta))^(2^m) ≤ 1 ≤ eps holds immediately
  by_cases heps1 : 1 ≤ eps
  · have hpow_le1 : ((1 - delta) / (1 + delta)) ^ (2 ^ m) ≤ 1 := by
      have h1 := Real.pow_le_pow hratio_nn hratio_le1 (2 ^ m)
      have h1pow : ∀ k : Nat, (1 : Real) ^ k = 1 := fun k => by
        induction k with | zero => rfl | succ k ihk => change (1 : Real) ^ k * 1 = 1; rw [ihk]; grind
      rwa [h1pow] at h1
    exact Real.le_trans hpow_le1 heps1
  have heps_lt1 : eps < 1 := Real.not_le.mp heps1
  -- Symmetrize p to p_odd
  let p_odd := Poly.oddPart p
  have hpodd_len : p_odd.length ≤ 2 ^ m + 1 := Nat.le_trans (Poly.oddPart_length p) hp_len
  have hpodd_odd : ∀ x, p_odd.eval (-x) = -p_odd.eval x := fun x => by
    have h1 := Poly.oddPart_eval p x
    have h2 := Poly.oddPart_eval p (-x)
    have hneg : -(-x) = x := by grind
    rw [hneg] at h2
    have hsum : (p_odd.eval (-x) + p_odd.eval x) * 2 = 0 := by grind
    rcases Real.mul_eq_zero hsum with h0 | h0
    · grind
    · exact absurd h0 Real.two_pos.2.symm
  have hpodd_err : ∀ x, delta ≤ x → x ≤ 1 → Real.abs (p_odd.eval x - 1) ≤ eps := by
    intro x hdx hx1
    have hpos : (0 : Real) < x := Real.lt_of_lt_of_le hd0 hdx
    have hneg : -x < 0 := by
      have h := Real.neg_le_neg hpos.1
      have e : -(0 : Real) = 0 := by grind
      rw [e] at h
      exact ⟨h, fun heq => hpos.2 (by grind)⟩
    have h1 := herr x (Or.inr ⟨hdx, hx1⟩)
    rw [signVal_pos hpos] at h1
    have h2 := herr (-x) (Or.inl ⟨Real.neg_le_neg hx1, Real.neg_le_neg hdx⟩)
    rw [signVal_neg hneg] at h2
    have hsplit : (p_odd.eval x - 1) * 2 = (p.eval x - 1) - (p.eval (-x) - (-1)) := by
      have ho := Poly.oddPart_eval p x; grind
    have habs2 : Real.abs (p_odd.eval x - 1) * 2 ≤ eps * 2 := by
      have e2 : Real.abs (p_odd.eval x - 1) * 2 = Real.abs ((p_odd.eval x - 1) * 2) := by
        rw [Real.abs_mul, Real.abs_of_nonneg Real.two_pos.1]
      rw [e2, hsplit]
      have hsub : (p.eval x - 1) - (p.eval (-x) - -1) = (p.eval x - 1) + -(p.eval (-x) - -1) := by grind
      rw [hsub]
      apply Real.le_trans (Real.abs_add_le _ _)
      rw [Real.abs_neg]
      have hsum := Real.add_le_add h1 h2
      have e : eps + eps = eps * 2 := by grind
      rwa [e] at hsum
    have := Real.div_le_div_of_nonneg_right habs2 Real.two_pos
    rwa [Real.mul_div_cancel Real.two_pos.2.symm, Real.mul_div_cancel Real.two_pos.2.symm] at this
  -- Form h(y) = evenExtract(p_odd^2)(y) - (1 + eps^2), degree ≤ 2^m
  let sq := Poly.mul p_odd p_odd
  let h := Poly.sub (Poly.evenExtract sq) [1 + eps ^ 2]
  have hsq_len : sq.length ≤ 2 ^ m + 2 ^ m + 1 := Poly.length_mul_le p_odd p_odd hpodd_len hpodd_len
  have hh_len : h.length ≤ 2 ^ m + 1 := by
    simp only [h, Poly.sub, Poly.neg]
    have h1 := Poly.length_add_le (Poly.evenExtract sq) (Poly.smul (-1) [1 + eps ^ 2])
    rw [Poly.length_smul] at h1
    have h2 := Poly.evenExtract_length sq
    simp only [List.length_cons, List.length_nil] at h1
    omega
  have hh_eval_sq : ∀ x, h.eval (x * x) = (p_odd.eval x) ^ 2 - (1 + eps ^ 2) := fun x => by
    simp only [h, Poly.eval_sub, Poly.eval]
    have hev := Poly.evenExtract_eval sq x
    have hsq_x : sq.eval x = (p_odd.eval x) ^ 2 := by simp [sq, Poly.eval_mul]; grind
    have hsq_nx : sq.eval (-x) = (p_odd.eval x) ^ 2 := by
      simp [sq, Poly.eval_mul, hpodd_odd x]; grind
    rw [hsq_x, hsq_nx] at hev
    have heq : (Poly.evenExtract sq).eval (x * x) = (p_odd.eval x) ^ 2 := by
      have hdiff : ((Poly.evenExtract sq).eval (x * x) - (p_odd.eval x) ^ 2) * 2 = 0 := by grind
      rcases Real.mul_eq_zero hdiff with h0 | h0
      · grind
      · exact absurd h0 Real.two_pos.2.symm
    rw [heq]; grind
  have hh_zero : h.eval 0 = -(1 + eps ^ 2) := by
    have h0 := hh_eval_sq 0
    have h00 : (0 : Real) * 0 = 0 := by grind
    have hp0 : p_odd.eval 0 = 0 := by
      have ho := hpodd_odd 0
      have e : -(0 : Real) = 0 := by grind
      rw [e] at ho
      have h2 : p_odd.eval 0 * 2 = 0 := by grind
      rcases Real.mul_eq_zero h2 with h1 | h1
      · exact h1
      · exact absurd h1 Real.two_pos.2.symm
    rw [h00, hp0] at h0; grind
  have hh_bound : ∀ y, delta * delta ≤ y → y ≤ 1 → Real.abs (h.eval y) ≤ 2 * eps := by
    intro y hdy hy1
    have hy0 : 0 ≤ y := Real.le_trans (Real.mul_nonneg hd0.1 hd0.1) hdy
    obtain ⟨x, hx0, hxx⟩ := Real.exists_sqrt hy0
    have hdx : delta ≤ x := by
      exact Classical.byContradiction fun hnot => by
        have hlt := Real.not_le.mp hnot
        have hsq_lt : x * x < delta * delta := by
          have h1 := Real.mul_le_mul_of_nonneg_right hlt.1 hx0
          have h2 := Real.mul_le_mul_of_nonneg_left hlt.1 hd0.1
          have hle := Real.le_trans h1 h2
          refine ⟨hle, fun heq => ?_⟩
          have hprod : (delta - x) * (delta + x) = 0 := by grind
          rcases Real.mul_eq_zero hprod with h3 | h3
          · exact hlt.2 (by grind)
          · have hpos : (0 : Real) < delta + x :=
              Real.lt_of_lt_of_le hd0 (Real.add_le_add (Real.le_refl delta) hx0 |> fun s => by
                have e : delta + 0 = delta := by grind
                rwa [e] at s)
            exact hpos.2 h3.symm
        exact hsq_lt.2 (Real.le_antisymm hsq_lt.1 (hxx ▸ hdy))
    have hx1 : x ≤ 1 := by
      exact Classical.byContradiction fun hnot => by
        have hlt := Real.not_le.mp hnot
        have hsq_gt : 1 < x * x := by
          have hdiff : (0 : Real) < (x - 1) * (x + 1) :=
            Real.mul_pos ⟨Real.le_iff_sub_nonneg.mp hlt.1, fun hz => hlt.2 (by grind)⟩
              (Real.lt_of_lt_of_le Real.zero_lt_one (Real.add_le_add hlt.1 (Real.le_refl 1) |> fun s => by
                have h2 : (1 : Real) ≤ 1 + 1 := by
                  have ha := Real.add_le_add (Real.le_refl (1 : Real)) Real.zero_lt_one.1
                  have e : (1 : Real) + 0 = 1 := by grind
                  rwa [e] at ha
                exact Real.le_trans h2 s))
          have e : (x - 1) * (x + 1) = x * x - 1 := by grind
          rw [e] at hdiff
          exact ⟨Real.le_iff_sub_nonneg.mpr hdiff.1, fun heq => hdiff.2 (by grind)⟩
        exact hsq_gt.2 (Real.le_antisymm hsq_gt.1 (hxx ▸ hy1))
    rw [← hxx, hh_eval_sq x]
    have herr_x := hpodd_err x hdx hx1
    have ⟨hlo, hhi⟩ := Real.abs_le.mp herr_x
    have h1me_nn : 0 ≤ 1 - eps := Real.le_iff_sub_nonneg.mp heps_lt1.1
    have hp_lo : 1 - eps ≤ p_odd.eval x := by
      have := Real.add_le_add_right hlo 1
      have e1 : -eps + 1 = 1 - eps := by grind
      have e2 : p_odd.eval x - 1 + 1 = p_odd.eval x := by grind
      rwa [e1, e2] at this
    have hp_hi : p_odd.eval x ≤ 1 + eps := by
      have := Real.add_le_add_right hhi 1
      have e1 : p_odd.eval x - 1 + 1 = p_odd.eval x := by grind
      have e2 : eps + 1 = 1 + eps := by grind
      rwa [e1, e2] at this
    have hsq_lo : (1 - eps) ^ 2 ≤ (p_odd.eval x) ^ 2 := Real.pow_le_pow h1me_nn hp_lo 2
    have hsq_hi : (p_odd.eval x) ^ 2 ≤ (1 + eps) ^ 2 :=
      Real.pow_le_pow (Real.le_trans h1me_nn hp_lo) hp_hi 2
    rw [Real.abs_le]
    constructor
    · have e : (1 - eps) ^ 2 - (1 + eps ^ 2) = -(2 * eps) := by grind
      rw [← e]
      exact Real.add_le_add hsq_lo (Real.le_refl _)
    · have e : (1 + eps) ^ 2 - (1 + eps ^ 2) = 2 * eps := by grind
      rw [← e]
      exact Real.add_le_add hsq_hi (Real.le_refl _)
  -- Rescale [delta^2, 1] to [-1, 1]: y(t) = ((1 + delta^2) + (1 - delta^2)*t) / 2
  let a0 := (1 + delta * delta) / 2
  let b0 := (1 - delta * delta) / 2
  let r := Poly.comp h [a0, b0]
  have hr_len : r.length ≤ 2 ^ m + 1 := Nat.le_trans (Poly.comp_linear_length h a0 b0) hh_len
  have h1md2_pos : (0 : Real) < 1 - delta * delta := by
    have e : 1 - delta * delta = (1 - delta) * (1 + delta) := by grind
    rw [e]; exact Real.mul_pos h1md_pos h1pd_pos
  have hb0_pos : (0 : Real) < b0 := Real.half_pos h1md2_pos
  have hr_eval : ∀ t, r.eval t = h.eval (a0 + b0 * t) := fun t => by
    simp only [r, Poly.eval_comp, Poly.eval]; grind
  have hr_bound : ∀ t, -1 ≤ t → t ≤ 1 → Real.abs (r.eval t) ≤ 2 * eps := by
    intro t ht1 ht2
    rw [hr_eval]
    apply hh_bound
    · have h1 := Real.add_le_add (Real.le_refl a0) (Real.mul_le_mul_of_nonneg_left ht1 hb0_pos.1)
      have e : a0 + b0 * (-1) = delta * delta := by
        have h2 := Real.mul_inv_cancel Real.two_pos.2.symm
        change (1 + delta * delta) * Real.inv 2 + (1 - delta * delta) * Real.inv 2 * (-1) = delta * delta
        have e1 : (1 + delta * delta) * Real.inv 2 + (1 - delta * delta) * Real.inv 2 * (-1) =
                  delta * delta * (2 * Real.inv 2) := by grind
        rw [e1, h2]; grind
      rwa [e] at h1
    · have h1 := Real.add_le_add (Real.le_refl a0) (Real.mul_le_mul_of_nonneg_left ht2 hb0_pos.1)
      have e : a0 + b0 * 1 = 1 := by
        have h2 := Real.mul_inv_cancel Real.two_pos.2.symm
        change (1 + delta * delta) * Real.inv 2 + (1 - delta * delta) * Real.inv 2 * 1 = 1
        have e1 : (1 + delta * delta) * Real.inv 2 + (1 - delta * delta) * Real.inv 2 * 1 =
                  2 * Real.inv 2 := by grind
        rw [e1, h2]
      rwa [e] at h1
  -- Evaluate at t0 = -(1 + delta^2) / (1 - delta^2) < -1
  let t0 := -(1 + delta * delta) / (1 - delta * delta)
  have ht0_lt : t0 < -1 := by
    have hdiff : (0 : Real) < -1 - t0 := by
      have e : -1 - t0 = (2 * (delta * delta)) / (1 - delta * delta) := by
        change -1 - (-(1 + delta * delta) * Real.inv (1 - delta * delta)) =
               (2 * (delta * delta)) * Real.inv (1 - delta * delta)
        have hinv := Real.mul_inv_cancel h1md2_pos.2.symm
        have e1 : -1 - -(1 + delta * delta) * Real.inv (1 - delta * delta) =
                  -(1 - delta * delta) * Real.inv (1 - delta * delta) + (1 + delta * delta) * Real.inv (1 - delta * delta) := by
          have e2 : -(1 - delta * delta) * Real.inv (1 - delta * delta) = -((1 - delta * delta) * Real.inv (1 - delta * delta)) := by grind
          rw [e2, hinv]; grind
        rw [e1]; grind
      rw [e]
      exact Real.mul_pos (Real.mul_pos Real.two_pos (Real.mul_pos hd0 hd0)) (Real.inv_pos h1md2_pos)
    exact ⟨Real.le_iff_sub_nonneg.mpr hdiff.1, fun heq => hdiff.2 (by grind)⟩
  have hrt0 : r.eval t0 = -(1 + eps ^ 2) := by
    rw [hr_eval]
    have hzero : a0 + b0 * t0 = 0 := by
      change (1 + delta * delta) * Real.inv 2 + ((1 - delta * delta) * Real.inv 2) * (-(1 + delta * delta) * Real.inv (1 - delta * delta)) = 0
      have hinv := Real.mul_inv_cancel h1md2_pos.2.symm
      have e : (1 + delta * delta) * Real.inv 2 + ((1 - delta * delta) * Real.inv 2) * (-(1 + delta * delta) * Real.inv (1 - delta * delta)) =
               (1 + delta * delta) * Real.inv 2 * (1 - (1 - delta * delta) * Real.inv (1 - delta * delta)) := by grind
      rw [e, hinv]; grind
    rw [hzero, hh_zero]
  -- Apply chebPow2_extremal!
  have hcheb := chebPow2_extremal m r hr_len hr_bound ht0_lt
  rw [hrt0, Real.abs_neg] at hcheb
  have h1pe2_nn : 0 ≤ 1 + eps ^ 2 := by
    have := Real.add_le_add Real.zero_lt_one.1 (Real.pow_nonneg heps_nn 2)
    have e : (0 : Real) + 0 = 0 := by grind
    rwa [e] at this
  rw [Real.abs_of_nonneg h1pe2_nn] at hcheb
  -- Compute |T_{2^m}(t0)| = (u^(2^m) + u^(-2^m)) / 2 where u = (1 + delta) / (1 - delta)
  let u := (1 + delta) / (1 - delta)
  have hu_pos : (0 : Real) < u := Real.mul_pos h1pd_pos (Real.inv_pos h1md_pos)
  have hu_inv : Real.inv u = (1 - delta) / (1 + delta) := by
    have hprod : u * ((1 - delta) / (1 + delta)) = 1 := by
      change ((1 + delta) * Real.inv (1 - delta)) * ((1 - delta) * Real.inv (1 + delta)) = 1
      have e : ((1 + delta) * Real.inv (1 - delta)) * ((1 - delta) * Real.inv (1 + delta)) =
               ((1 + delta) * Real.inv (1 + delta)) * ((1 - delta) * Real.inv (1 - delta)) := by grind
      rw [e, Real.mul_inv_cancel h1pd_pos.2.symm, Real.mul_inv_cancel h1md_pos.2.symm]; grind
    calc Real.inv u = Real.inv u * 1 := by grind
      _ = Real.inv u * (u * ((1 - delta) / (1 + delta))) := by rw [hprod]
      _ = (u * Real.inv u) * ((1 - delta) / (1 + delta)) := by grind
      _ = 1 * ((1 - delta) / (1 + delta)) := by rw [Real.mul_inv_cancel hu_pos.2.symm]
      _ = (1 - delta) / (1 + delta) := by grind
  have hnt0_eq : -t0 = (u + Real.inv u) / 2 := by
    rw [hu_inv]
    change -(-(1 + delta * delta) * Real.inv (1 - delta * delta)) =
           ((1 + delta) * Real.inv (1 - delta) + (1 - delta) * Real.inv (1 + delta)) * Real.inv 2
    have hinv1 := Real.mul_inv_cancel h1md_pos.2.symm
    have hinv2 := Real.mul_inv_cancel h1pd_pos.2.symm
    have hinv3 := Real.mul_inv_cancel h1md2_pos.2.symm
    have h2 := Real.mul_inv_cancel Real.two_pos.2.symm
    have hprod_inv : Real.inv (1 - delta) * Real.inv (1 + delta) = Real.inv (1 - delta * delta) := by
      have hp : (1 - delta * delta) * (Real.inv (1 - delta) * Real.inv (1 + delta)) = 1 := by
        have e : (1 - delta * delta) * (Real.inv (1 - delta) * Real.inv (1 + delta)) =
                 ((1 - delta) * Real.inv (1 - delta)) * ((1 + delta) * Real.inv (1 + delta)) := by grind
        rw [e, hinv1, hinv2]; grind
      calc Real.inv (1 - delta) * Real.inv (1 + delta)
          = 1 * (Real.inv (1 - delta) * Real.inv (1 + delta)) := by grind
        _ = ((1 - delta * delta) * Real.inv (1 - delta * delta)) * (Real.inv (1 - delta) * Real.inv (1 + delta)) := by rw [hinv3]
        _ = Real.inv (1 - delta * delta) * ((1 - delta * delta) * (Real.inv (1 - delta) * Real.inv (1 + delta))) := by grind
        _ = Real.inv (1 - delta * delta) * 1 := by rw [hp]
        _ = Real.inv (1 - delta * delta) := by grind
    have hsum : (1 + delta) * Real.inv (1 - delta) + (1 - delta) * Real.inv (1 + delta) =
                2 * (1 + delta * delta) * Real.inv (1 - delta * delta) := by
      calc (1 + delta) * Real.inv (1 - delta) + (1 - delta) * Real.inv (1 + delta)
          = (1 + delta) * Real.inv (1 - delta) * ((1 + delta) * Real.inv (1 + delta)) +
            (1 - delta) * Real.inv (1 + delta) * ((1 - delta) * Real.inv (1 - delta)) := by
            rw [hinv2, hinv1]; grind
        _ = ((1 + delta) ^ 2 + (1 - delta) ^ 2) * (Real.inv (1 - delta) * Real.inv (1 + delta)) := by grind
        _ = 2 * (1 + delta * delta) * Real.inv (1 - delta * delta) := by rw [hprod_inv]; grind
    rw [hsum]
    have e : 2 * (1 + delta * delta) * Real.inv (1 - delta * delta) * Real.inv 2 =
             (1 + delta * delta) * Real.inv (1 - delta * delta) * (2 * Real.inv 2) := by grind
    rw [e, h2]; grind
  -- Note: |T_{2^m}(t0)| = |T_{2^m}(-t0)| (for m=0, T_1(-t) = -T_1(t); for m≥1, T_{2^m}(-t) = T_{2^m}(t))
  have hT_abs_eq : Real.abs ((chebPow2 m).eval t0) = (u ^ (2 ^ m) + (Real.inv u) ^ (2 ^ m)) / 2 := by
    have heven : Real.abs ((chebPow2 m).eval t0) = Real.abs ((chebPow2 m).eval (-t0)) := by
      cases m with
      | zero =>
        simp only [chebPow2, Poly.eval]
        have e1 : 0 + t0 * (1 + t0 * 0) = t0 := by grind
        have e2 : 0 + -t0 * (1 + -t0 * 0) = -t0 := by grind
        rw [e1, e2, Real.abs_neg]
      | succ m' =>
        rw [chebPow2_eval_succ, chebPow2_eval_succ]
        cases m' with
        | zero =>
          simp only [chebPow2, Poly.eval]
          congr 1; grind
        | succ m'' =>
          have hpar : ∀ k : Nat, (chebPow2 (k + 1)).eval (-t0) = (chebPow2 (k + 1)).eval t0 := by
            intro k; induction k with
            | zero =>
              rw [chebPow2_eval_succ, chebPow2_eval_succ]
              simp only [chebPow2, Poly.eval]; grind
            | succ k ihk => rw [chebPow2_eval_succ (k + 1), ihk, ← chebPow2_eval_succ (k + 1)]
          rw [hpar m'']
    rw [heven, hnt0_eq, chebPow2_eval_cosh m hu_pos.2.symm]
    apply Real.abs_of_nonneg
    exact Real.mul_nonneg (Real.add_le_add (Real.pow_nonneg hu_pos.1 _) (Real.pow_nonneg (Real.inv_pos hu_pos).1 _) |> fun s => by
      have e : (0 : Real) + 0 = 0 := by grind
      rwa [e] at s) (Real.inv_pos Real.two_pos).1
  rw [hT_abs_eq] at hcheb
  -- Now 1 + eps^2 ≤ 2 * eps * ((u^(2^m) + (inv u)^(2^m)) / 2) = eps * (u^(2^m) + (inv u)^(2^m))
  -- Hence (eps - (inv u)^(2^m)) * (eps - u^(2^m)) ≤ 0, and since eps < 1 < u^(2^m), eps ≥ (inv u)^(2^m)!
  let v := (Real.inv u) ^ (2 ^ m)
  let w := u ^ (2 ^ m)
  have hvw : v * w = 1 := by
    change (Real.inv u) ^ (2 ^ m) * u ^ (2 ^ m) = 1
    rw [← Real.pow_mul_pow, Real.mul_comm, Real.mul_inv_cancel hu_pos.2.symm]
    have h1pow : ∀ k : Nat, (1 : Real) ^ k = 1 := fun k => by
      induction k with | zero => rfl | succ k ihk => change (1 : Real) ^ k * 1 = 1; rw [ihk]; grind
    exact h1pow _
  have h2cancel : 2 * eps * ((w + v) / 2) = eps * (w + v) := by
    change 2 * eps * ((w + v) * Real.inv 2) = eps * (w + v)
    have e : 2 * eps * ((w + v) * Real.inv 2) = eps * (w + v) * (2 * Real.inv 2) := by grind
    rw [e, Real.mul_inv_cancel Real.two_pos.2.symm]; grind
  rw [h2cancel] at hcheb
  have hprod_le : (eps - v) * (eps - w) ≤ 0 := by
    have e : (eps - v) * (eps - w) = (1 + eps ^ 2) - eps * (w + v) + (v * w - 1) := by grind
    rw [e, hvw]
    have hsub := Real.le_iff_sub_nonneg.mp hcheb
    have hneg := Real.neg_le_neg hsub
    have e1 : -(eps * (w + v) - (1 + eps ^ 2)) = 1 + eps ^ 2 - eps * (w + v) + (1 - 1) := by grind
    have e2 : -(0 : Real) = 0 := by grind
    rwa [e1, e2] at hneg
  have hw_gt1 : (1 : Real) < w := by
    have hu_gt1 : (1 : Real) < u := by
      have hdiff : (0 : Real) < u - 1 := by
        have e : u - 1 = (2 * delta) / (1 - delta) := by
          change (1 + delta) * Real.inv (1 - delta) - 1 = (2 * delta) * Real.inv (1 - delta)
          have hinv := Real.mul_inv_cancel h1md_pos.2.symm
          have e1 : (1 + delta) * Real.inv (1 - delta) - 1 =
                    (1 + delta) * Real.inv (1 - delta) - (1 - delta) * Real.inv (1 - delta) := by
            rw [hinv]
          rw [e1]; grind
        rw [e]; exact Real.mul_pos (Real.mul_pos Real.two_pos hd0) (Real.inv_pos h1md_pos)
      exact ⟨Real.le_iff_sub_nonneg.mpr hdiff.1, fun heq => hdiff.2 (by grind)⟩
    have hpow_gt1 : ∀ k : Nat, 0 < k → (1 : Real) < u ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ihk =>
        cases k with
        | zero =>
          change (1 : Real) < 1 * u
          have e : (1 : Real) * u = u := by grind
          rwa [e]
        | succ k' =>
          have h1 := ihk (by omega)
          change (1 : Real) < u ^ (k' + 1) * u
          exact Real.lt_of_lt_of_le hu_gt1 (Real.mul_le_mul_of_nonneg_right h1.1 hu_pos.1 |> fun s => by
            have e : (1 : Real) * u = u := by grind
            rwa [e] at s)
    exact hpow_gt1 (2 ^ m) (Nat.pow_pos (by omega))
  have hw_gt_eps : (0 : Real) < w - eps := by
    have hlt := Real.lt_trans heps_lt1 hw_gt1
    exact ⟨Real.le_iff_sub_nonneg.mp hlt.1, fun hz => hlt.2 (by grind)⟩
  have hveps : v ≤ eps := by
    exact Classical.byContradiction fun hnot => by
      have hlt := Real.not_le.mp hnot
      have hpos1 : (0 : Real) < v - eps := ⟨Real.le_iff_sub_nonneg.mp hlt.1, fun hz => hlt.2 (by grind)⟩
      have hprod_pos : (0 : Real) < (v - eps) * (w - eps) := Real.mul_pos hpos1 hw_gt_eps
      have e : (v - eps) * (w - eps) = (eps - v) * (eps - w) := by grind
      rw [e] at hprod_pos
      exact hprod_pos.2 (Real.le_antisymm hprod_pos.1 hprod_le)
  change (Real.inv u) ^ (2 ^ m) ≤ eps at hveps
  rwa [hu_inv] at hveps

/-! ### Constructive Rational Cubic Composition Achieving ((1-delta)/(1+delta))^(2^m) -/

noncomputable def cubicStepPoly (l : Real) : Poly :=
  let denom := (1 + l) * (1 + l * l)
  [0, 2 * (1 + l + l * l) / denom, 0, (-2) / denom]

theorem cubicStepPoly_maps {l x : Real} (hl0 : (0 : Real) < l) (hl1 : l < 1)
    (hx1 : l ≤ x) (hx2 : x ≤ 1) :
    (2 * l) / (1 + l * l) ≤ (cubicStepPoly l).eval x ∧ (cubicStepPoly l).eval x ≤ 1 := by
  have h1pl : (0 : Real) < 1 + l := Real.one_add_pos hl0.1
  have h1pl2 : (0 : Real) < 1 + l * l := Real.one_add_pos (Real.mul_nonneg hl0.1 hl0.1)
  have hdenom : (0 : Real) < (1 + l) * (1 + l * l) := Real.mul_pos h1pl h1pl2
  have heval : (cubicStepPoly l).eval x = (2 * ((1 + l + l * l) * x - x * x * x)) / ((1 + l) * (1 + l * l)) := by
    simp only [cubicStepPoly, Poly.eval]
    change 0 + x * (2 * (1 + l + l * l) * Real.inv ((1 + l) * (1 + l * l)) +
           x * (0 + x * (-2 * Real.inv ((1 + l) * (1 + l * l)) + x * 0))) =
           2 * ((1 + l + l * l) * x - x * x * x) * Real.inv ((1 + l) * (1 + l * l))
    grind
  rw [heval]
  have hx0 : (0 : Real) ≤ x := Real.le_trans hl0.1 hx1
  -- Lower bound: (2*l)/(1+l^2) ≤ 2*((1+l+l^2)*x - x^3) / ((1+l)*(1+l^2))
  -- Equivalent to (1+l+l^2)*x - x^3 - l*(1+l) = (1-x)*(x-l)*(x+l+1) ≥ 0!
  have hlow_num : l * (1 + l) ≤ (1 + l + l * l) * x - x * x * x := by
    have hdiff : (1 + l + l * l) * x - x * x * x - l * (1 + l) = (1 - x) * (x - l) * (x + l + 1) := by grind
    rw [Real.le_iff_sub_nonneg, hdiff]
    have h1 : 0 ≤ 1 - x := Real.le_iff_sub_nonneg.mp hx2
    have h2 : 0 ≤ x - l := Real.le_iff_sub_nonneg.mp hx1
    have h3 : 0 ≤ x + l + 1 := by
      have s := Real.add_le_add (Real.add_le_add hx0 hl0.1) Real.zero_lt_one.1
      have e : (0 : Real) + 0 + 0 = 0 := by grind
      rwa [e] at s
    exact Real.mul_nonneg (Real.mul_nonneg h1 h2) h3
  constructor
  · rw [Real.le_div_iff hdenom]
    have eL : 2 * l / (1 + l * l) * ((1 + l) * (1 + l * l)) = 2 * (l * (1 + l)) := by
      change (2 * l * Real.inv (1 + l * l)) * ((1 + l) * (1 + l * l)) = 2 * (l * (1 + l))
      have e1 : 2 * l * Real.inv (1 + l * l) * ((1 + l) * (1 + l * l)) =
                2 * (l * (1 + l)) * ((1 + l * l) * Real.inv (1 + l * l)) := by grind
      rw [e1, Real.mul_inv_cancel h1pl2.2.symm]; grind
    rw [eL]
    exact Real.mul_le_mul_of_nonneg_left hlow_num Real.two_pos.1
  · -- Upper bound: 2*((1+l+l^2)*x - x^3) ≤ (1+l)*(1+l^2)
    -- Proved via the two exact polynomial identities:
    --   (1) 4*a^3 - 27*(a*x - x^3)^2 = (a - 3*x^2)^2 * (4*a - 3*x^2) ≥ 0  (a = 1+l+l^2)
    --   (2) 27*(1+l)^2*(1+l^2)^2 - 16*(1+l+l^2)^3 = (l-1)^2 * (11*l^4 + 28*l^3 + 30*l^2 + 28*l + 11) ≥ 0
    rw [Real.div_le_iff hdenom]
    let a := 1 + l + l * l
    let y := a * x - x * x * x
    let rhs := (1 + l) * (1 + l * l)
    have hy_nn : 0 ≤ y := Real.le_trans (Real.mul_nonneg hl0.1 h1pl.1) hlow_num
    have h4a_ge : 0 ≤ 4 * a - 3 * (x * x) := by
      have hx2_le1 : x * x ≤ 1 := by
        have h1 := Real.mul_le_mul_of_nonneg_right hx2 hx0
        have e : (1 : Real) * x = x := by grind
        rw [e] at h1
        exact Real.le_trans h1 hx2
      have ha_ge1 : 1 ≤ a := by
        have s := Real.add_le_add (Real.le_refl (1 : Real)) (Real.add_le_add hl0.1 (Real.mul_nonneg hl0.1 hl0.1))
        have e1 : (1 : Real) + (0 + 0) = 1 := by grind
        have e2 : (1 : Real) + (l + l * l) = a := by grind
        rwa [e1, e2] at s
      have h04 : (0 : Real) ≤ 4 := Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ 4 * (1 : Nat); omega)
      have h03 : (0 : Real) ≤ 3 := Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ 3 * (1 : Nat); omega)
      have h1 := Real.mul_le_mul_of_nonneg_left ha_ge1 h04
      have h2 := Real.mul_le_mul_of_nonneg_left hx2_le1 h03
      have h34 : (3 : Real) ≤ 4 := Real.ofQ_le.mpr (by change (3 : Int) * (1 : Nat) ≤ 4 * (1 : Nat); omega)
      have h3 : 3 * (x * x) ≤ 4 * a := by
        have e3 : (3 : Real) * 1 = 3 := by grind
        have e4 : (4 : Real) * 1 = 4 := by grind
        rw [e3] at h2; rw [e4] at h1
        exact Real.le_trans h2 (Real.le_trans h34 h1)
      exact Real.le_iff_sub_nonneg.mp h3
    have hid1 : 27 * y ^ 2 ≤ 4 * a ^ 3 := by
      rw [Real.le_iff_sub_nonneg]
      have e : 4 * a ^ 3 - 27 * y ^ 2 = (a - 3 * (x * x)) ^ 2 * (4 * a - 3 * (x * x)) := by
        simp only [y]; grind
      rw [e]
      have hsq_nn : 0 ≤ (a - 3 * (x * x)) ^ 2 := by
        rcases Real.le_total 0 (a - 3 * (x * x)) with h | h
        · exact Real.pow_nonneg h 2
        · have hneg : 0 ≤ -(a - 3 * (x * x)) := by
            have hn := Real.neg_le_neg h
            have e0 : -(0 : Real) = 0 := by grind
            rwa [e0] at hn
          have hsq : (-(a - 3 * (x * x))) ^ 2 = (a - 3 * (x * x)) ^ 2 := by grind
          rw [← hsq]; exact Real.pow_nonneg hneg 2
      exact Real.mul_nonneg hsq_nn h4a_ge
    have hid2 : 16 * a ^ 3 ≤ 27 * rhs ^ 2 := by
      rw [Real.le_iff_sub_nonneg]
      have e : 27 * rhs ^ 2 - 16 * a ^ 3 =
               (l - 1) ^ 2 * (11 * l ^ 4 + 28 * l ^ 3 + 30 * l ^ 2 + 28 * l + 11) := by
        simp only [a, rhs]; grind
      rw [e]
      have hsq : 0 ≤ (l - 1) ^ 2 := by
        have hneg : 0 ≤ 1 - l := Real.le_iff_sub_nonneg.mp hl1.1
        have heq : (l - 1) ^ 2 = (1 - l) ^ 2 := by grind
        rw [heq]; exact Real.pow_nonneg hneg 2
      have hpoly : 0 ≤ 11 * l ^ 4 + 28 * l ^ 3 + 30 * l ^ 2 + 28 * l + 11 := by
        have c11 : (0 : Real) ≤ 11 := Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ 11 * (1 : Nat); omega)
        have c28 : (0 : Real) ≤ 28 := Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ 28 * (1 : Nat); omega)
        have c30 : (0 : Real) ≤ 30 := Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ 30 * (1 : Nat); omega)
        have t4 := Real.mul_nonneg c11 (Real.pow_nonneg hl0.1 4)
        have t3 := Real.mul_nonneg c28 (Real.pow_nonneg hl0.1 3)
        have t2 := Real.mul_nonneg c30 (Real.pow_nonneg hl0.1 2)
        have t1 := Real.mul_nonneg c28 hl0.1
        have s := Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add t4 t3) t2) t1) c11
        have e0 : (0 : Real) + 0 + 0 + 0 + 0 = 0 := by grind
        rwa [e0] at s
      exact Real.mul_nonneg hsq hpoly
    -- Combine: 27 * (2*y)^2 = 4 * (27 * y^2) ≤ 16 * a^3 ≤ 27 * rhs^2 => (2*y)^2 ≤ rhs^2 => 2*y ≤ rhs
    have h4_nn : (0 : Real) ≤ 4 := Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ 4 * (1 : Nat); omega)
    have hsq_27 : 27 * (2 * y) ^ 2 ≤ 27 * rhs ^ 2 := by
      have h1 := Real.mul_le_mul_of_nonneg_left hid1 h4_nn
      have eL : 4 * (27 * y ^ 2) = 27 * (2 * y) ^ 2 := by grind
      have eR : 4 * (4 * a ^ 3) = 16 * a ^ 3 := by grind
      rw [eL, eR] at h1
      exact Real.le_trans h1 hid2
    have h27_pos : (0 : Real) < 27 :=
      ⟨Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ 27 * (1 : Nat); omega),
       fun h => by
         have hle : (27 : Q) ≤ 0 := Real.ofQ_le.mp (show (27 : Real) ≤ 0 by rw [← h]; exact Real.le_refl _)
         change (27 : Int) * (1 : Nat) ≤ 0 * (1 : Nat) at hle; omega⟩
    have hsq_le : (2 * y) ^ 2 ≤ rhs ^ 2 := by
      have h1 := Real.div_le_div_of_nonneg_right hsq_27 h27_pos
      have eL : 27 * (2 * y) ^ 2 / 27 = (2 * y) ^ 2 := by
        rw [Real.mul_comm]; exact Real.mul_div_cancel h27_pos.2.symm
      have eR : 27 * rhs ^ 2 / 27 = rhs ^ 2 := by
        rw [Real.mul_comm]; exact Real.mul_div_cancel h27_pos.2.symm
      rwa [eL, eR] at h1
    have h2y_le : 2 * y ≤ rhs := by
      exact Classical.byContradiction fun hnot => by
        have hlt := Real.not_le.mp hnot
        have hpos_sum : (0 : Real) < 2 * y + rhs := by
          have s := Real.add_le_add (Real.mul_nonneg Real.two_pos.1 hy_nn) (Real.le_refl rhs)
          have e : (0 : Real) + rhs = rhs := by grind
          rw [e] at s
          exact Real.lt_of_lt_of_le hdenom s
        have hdiff : (0 : Real) < (2 * y - rhs) * (2 * y + rhs) :=
          Real.mul_pos ⟨Real.le_iff_sub_nonneg.mp hlt.1, fun hz => hlt.2 (by grind)⟩ hpos_sum
        have e : (2 * y - rhs) * (2 * y + rhs) = (2 * y) ^ 2 - rhs ^ 2 := by grind
        rw [e] at hdiff
        have hle0 : (2 * y) ^ 2 - rhs ^ 2 ≤ 0 := by
          have hsub := Real.le_iff_sub_nonneg.mp hsq_le
          have hneg := Real.neg_le_neg hsub
          have e1 : (-(rhs ^ 2 - (2 * y) ^ 2) : Real) = (2 * y) ^ 2 - rhs ^ 2 := by grind
          have e2 : -(0 : Real) = 0 := by grind
          rwa [e1, e2] at hneg
        exact hdiff.2 (Real.le_antisymm hdiff.1 hle0)
    have eR : 1 * rhs = rhs := by grind
    rw [eR]; exact h2y_le

noncomputable def lSeq (delta : Real) : Nat → Real
  | 0 => delta
  | t + 1 => (2 * lSeq delta t) / (1 + (lSeq delta t) ^ 2)

theorem lSeq_props {delta : Real} (hd0 : (0 : Real) < delta) (hd1 : delta < 1) (t : Nat) :
    (0 : Real) < lSeq delta t ∧ lSeq delta t < 1 ∧
    (1 - lSeq delta t) / (1 + lSeq delta t) = ((1 - delta) / (1 + delta)) ^ (2 ^ t) := by
  induction t with
  | zero =>
    refine ⟨hd0, hd1, ?_⟩
    simp only [lSeq, Nat.pow_zero]
    change (1 - delta) / (1 + delta) = 1 * ((1 - delta) / (1 + delta)); grind
  | succ t ih =>
    rcases ih with ⟨hl0, hl1, hrat⟩
    let l := lSeq delta t
    have h1pl2 : (0 : Real) < 1 + l ^ 2 := Real.one_add_pos (Real.pow_nonneg hl0.1 2)
    have hnext_pos : (0 : Real) < (2 * l) / (1 + l ^ 2) :=
      Real.mul_pos (Real.mul_pos Real.two_pos hl0) (Real.inv_pos h1pl2)
    have h1ml : (0 : Real) < 1 - l := ⟨Real.le_iff_sub_nonneg.mp hl1.1, fun hz => hl1.2 (by grind)⟩
    have h1pl : (0 : Real) < 1 + l := Real.one_add_pos hl0.1
    have hnext_lt1 : (2 * l) / (1 + l ^ 2) < 1 := by
      have hdiff : (0 : Real) < 1 - (2 * l) / (1 + l ^ 2) := by
        have e : 1 - (2 * l) / (1 + l ^ 2) = (1 - l) ^ 2 / (1 + l ^ 2) := by
          change 1 - (2 * l) * Real.inv (1 + l ^ 2) = (1 - l) ^ 2 * Real.inv (1 + l ^ 2)
          have hinv := Real.mul_inv_cancel h1pl2.2.symm
          have e1 : 1 - (2 * l) * Real.inv (1 + l ^ 2) =
                    (1 + l ^ 2) * Real.inv (1 + l ^ 2) - (2 * l) * Real.inv (1 + l ^ 2) := by rw [hinv]
          rw [e1]; grind
        rw [e]; exact Real.mul_pos (Real.pow_pos h1ml 2) (Real.inv_pos h1pl2)
      exact ⟨Real.le_iff_sub_nonneg.mpr hdiff.1, fun heq => hdiff.2 (by grind)⟩
    refine ⟨hnext_pos, hnext_lt1, ?_⟩
    change (1 - (2 * l) / (1 + l ^ 2)) / (1 + (2 * l) / (1 + l ^ 2)) =
           ((1 - delta) / (1 + delta)) ^ (2 ^ (t + 1))
    have hpow : 2 ^ (t + 1) = 2 * (2 ^ t) := by rw [Nat.pow_succ]; omega
    rw [hpow, Real.pow_two_mul, ← hrat]
    have h1ml_eq : 1 - (2 * l) / (1 + l ^ 2) = (1 - l) ^ 2 / (1 + l ^ 2) := by
      change 1 - (2 * l) * Real.inv (1 + l ^ 2) = (1 - l) ^ 2 * Real.inv (1 + l ^ 2)
      have hinv := Real.mul_inv_cancel h1pl2.2.symm
      have e1 : 1 - (2 * l) * Real.inv (1 + l ^ 2) =
                (1 + l ^ 2) * Real.inv (1 + l ^ 2) - (2 * l) * Real.inv (1 + l ^ 2) := by rw [hinv]
      rw [e1]; grind
    have h1pl_eq : 1 + (2 * l) / (1 + l ^ 2) = (1 + l) ^ 2 / (1 + l ^ 2) := by
      change 1 + (2 * l) * Real.inv (1 + l ^ 2) = (1 + l) ^ 2 * Real.inv (1 + l ^ 2)
      have hinv := Real.mul_inv_cancel h1pl2.2.symm
      have e1 : 1 + (2 * l) * Real.inv (1 + l ^ 2) =
                (1 + l ^ 2) * Real.inv (1 + l ^ 2) + (2 * l) * Real.inv (1 + l ^ 2) := by rw [hinv]
      rw [e1]; grind
    rw [h1ml_eq, h1pl_eq]
    have hnum_pos : (0 : Real) < (1 + l) ^ 2 := Real.pow_pos h1pl 2
    have hden_pos : (0 : Real) < (1 + l) ^ 2 / (1 + l ^ 2) := Real.mul_pos hnum_pos (Real.inv_pos h1pl2)
    -- Cross-multiply by ((1+l)^2 / (1+l^2)) * (1+l)^2
    have hmul : ((1 - l) ^ 2 / (1 + l ^ 2) / ((1 + l) ^ 2 / (1 + l ^ 2))) * ((1 + l) ^ 2 / (1 + l ^ 2)) =
                (((1 - l) / (1 + l)) ^ 2) * ((1 + l) ^ 2 / (1 + l ^ 2)) := by
      rw [Real.div_mul_cancel hden_pos.2.symm]
      change (1 - l) ^ 2 * Real.inv (1 + l ^ 2) =
             ((1 - l) * Real.inv (1 + l)) ^ 2 * ((1 + l) ^ 2 * Real.inv (1 + l ^ 2))
      have hinv := Real.mul_inv_cancel h1pl.2.symm
      have e : ((1 - l) * Real.inv (1 + l)) ^ 2 * ((1 + l) ^ 2 * Real.inv (1 + l ^ 2)) =
               (1 - l) ^ 2 * Real.inv (1 + l ^ 2) * ((1 + l) * Real.inv (1 + l)) ^ 2 := by grind
      rw [e, hinv]; grind
    have hfin := congrArg (fun z => z / ((1 + l) ^ 2 / (1 + l ^ 2))) hmul
    rwa [Real.mul_div_cancel hden_pos.2.symm, Real.mul_div_cancel hden_pos.2.symm] at hfin

theorem piComp_iter_maps {delta : Real} (hd0 : (0 : Real) < delta) (hd1 : delta < 1) (t : Nat) :
    ∃ p : Poly, InPiComp t p ∧
      (∀ x, p.eval (-x) = -p.eval x) ∧
      (∀ x, delta ≤ x → x ≤ 1 → lSeq delta t ≤ p.eval x ∧ p.eval x ≤ 1) := by
  induction t with
  | zero =>
    refine ⟨[0, 1], InPiComp.zero, fun x => by simp [Poly.eval]; grind, fun x h1 h2 => ?_⟩
    simp only [lSeq, Poly.eval]
    have e : 0 + x * (1 + x * 0) = x := by grind
    rw [e]; exact ⟨h1, h2⟩
  | succ t ih =>
    obtain ⟨p, hp_comp, hp_odd, hp_maps⟩ := ih
    let l := lSeq delta t
    have ⟨hl0, hl1, _⟩ := lSeq_props hd0 hd1 t
    let denom := (1 + l) * (1 + l * l)
    let a := 2 * (1 + l + l * l) / denom
    let b := (-2) / denom
    refine ⟨Poly.comp [0, a, 0, b] p, InPiComp.succ a b hp_comp, ?_, ?_⟩
    · intro x; rw [Poly.eval_comp, Poly.eval_comp, hp_odd x]
      simp only [Poly.eval]; grind
    · intro x hdx hx1
      rw [Poly.eval_comp]
      have ⟨h1, h2⟩ := hp_maps x hdx hx1
      have hm := cubicStepPoly_maps hl0 hl1 h1 h2
      change lSeq delta (t + 1) ≤ (cubicStepPoly l).eval (p.eval x) ∧ (cubicStepPoly l).eval (p.eval x) ≤ 1
      have hl_eq : lSeq delta (t + 1) = (2 * l) / (1 + l * l) := by
        simp only [lSeq, l]; congr 1; grind
      rwa [hl_eq]

/-- Constructive upper bound for `\Pi_{2^{2m}}^{\mathrm{comp}}`: for ALL `m ≥ 1` and `0 < delta < 1`,
    there exists `p ∈ InPiComp m` with uniform error at most `((1 - delta) / (1 + delta))^(2^m)`. -/
theorem piComp_upper_bound {m : Nat} (hm : 1 ≤ m) {delta : Real} (hd0 : (0 : Real) < delta) (hd1 : delta < 1) :
    ∃ p : Poly, InPiComp m p ∧ UniformErrLe delta p (((1 - delta) / (1 + delta)) ^ (2 ^ m)) := by
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨p, hp_comp, hp_odd, hp_maps⟩ := piComp_iter_maps hd0 hd1 k
    let l := lSeq delta k
    let lnext := lSeq delta (k + 1)
    have ⟨hl0, hl1, _⟩ := lSeq_props hd0 hd1 k
    have ⟨hln0, hln1, hln_rat⟩ := lSeq_props hd0 hd1 (k + 1)
    have h1pln : (0 : Real) < 1 + lnext := Real.one_add_pos hln0.1
    let scale := 2 / (1 + lnext)
    let denom := (1 + l) * (1 + l * l)
    let a := scale * (2 * (1 + l + l * l) / denom)
    let b := scale * ((-2) / denom)
    refine ⟨Poly.comp [0, a, 0, b] p, InPiComp.succ a b hp_comp, ?_⟩
    have hscale_pos : (0 : Real) < scale := Real.mul_pos Real.two_pos (Real.inv_pos h1pln)
    have hq_eval : ∀ x, (Poly.comp [0, a, 0, b] p).eval x = scale * (cubicStepPoly l).eval (p.eval x) := fun x => by
      rw [Poly.eval_comp]
      simp only [cubicStepPoly, Poly.eval, a, b, denom]; grind
    have hq_odd : ∀ x, (Poly.comp [0, a, 0, b] p).eval (-x) = -(Poly.comp [0, a, 0, b] p).eval x := fun x => by
      rw [Poly.eval_comp, Poly.eval_comp, hp_odd x]
      simp only [Poly.eval]; grind
    have hpos_err : ∀ x, delta ≤ x → x ≤ 1 →
        Real.abs ((Poly.comp [0, a, 0, b] p).eval x - 1) ≤ (1 - lnext) / (1 + lnext) := by
      intro x hdx hx1
      rw [hq_eval]
      have ⟨h1, h2⟩ := hp_maps x hdx hx1
      have ⟨hm1, hm2⟩ := cubicStepPoly_maps hl0 hl1 h1 h2
      have hln_eq : lnext = (2 * l) / (1 + l * l) := by
        simp only [lnext, lSeq, l]; congr 1; grind
      rw [← hln_eq] at hm1
      rw [Real.abs_le]
      constructor
      · have hs := Real.mul_le_mul_of_nonneg_left hm1 hscale_pos.1
        have e : scale * lnext - 1 = -((1 - lnext) / (1 + lnext)) := by
          change (2 * Real.inv (1 + lnext)) * lnext - 1 = -((1 - lnext) * Real.inv (1 + lnext))
          have hinv := Real.mul_inv_cancel h1pln.2.symm
          have e1 : 2 * Real.inv (1 + lnext) * lnext - 1 =
                    2 * lnext * Real.inv (1 + lnext) - (1 + lnext) * Real.inv (1 + lnext) := by rw [hinv]; grind
          rw [e1]; grind
        rw [← e]
        exact Real.add_le_add hs (Real.le_refl _)
      · have hs := Real.mul_le_mul_of_nonneg_left hm2 hscale_pos.1
        have e : scale * 1 - 1 = (1 - lnext) / (1 + lnext) := by
          change (2 * Real.inv (1 + lnext)) * 1 - 1 = (1 - lnext) * Real.inv (1 + lnext)
          have hinv := Real.mul_inv_cancel h1pln.2.symm
          have e1 : 2 * Real.inv (1 + lnext) * 1 - 1 =
                    2 * Real.inv (1 + lnext) - (1 + lnext) * Real.inv (1 + lnext) := by rw [hinv]; grind
          rw [e1]; grind
        rw [← e]
        exact Real.add_le_add hs (Real.le_refl _)
    intro x hx
    rw [← hln_rat]
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hnx1 : delta ≤ -x := by
        have hn := Real.neg_le_neg hx2
        have e : -(-delta) = delta := by grind
        rwa [e] at hn
      have hnx2 : -x ≤ 1 := by
        have hn := Real.neg_le_neg hx1
        have e : -(-1 : Real) = 1 := by grind
        rwa [e] at hn
      have hx_neg : x < 0 := by
        have hnd : -delta < 0 := by
          have hn := Real.neg_le_neg hd0.1
          have e : -(0 : Real) = 0 := by grind
          rw [e] at hn
          exact ⟨hn, fun heq => hd0.2 (by grind)⟩
        exact Real.lt_of_le_of_lt hx2 hnd
      rw [signVal_neg hx_neg]
      have hneg_eval : (Poly.comp [0, a, 0, b] p).eval x - (-1) =
                       -((Poly.comp [0, a, 0, b] p).eval (-x) - 1) := by
        rw [hq_odd x]; grind
      rw [hneg_eval, Real.abs_neg]
      exact hpos_err (-x) hnx1 hnx2
    · have hx_pos : (0 : Real) < x := Real.lt_of_lt_of_le hd0 hx1
      rw [signVal_pos hx_pos]
      exact hpos_err x hx1 hx2

/-- **THEOREM 1 (Universal Upper Bound: T*(m, delta) ≤ m)**:
    For EVERY `m ≥ 1` and EVERY `0 < delta < 1`, there exists a composition `p_comp` of `m` odd
    cubics (`InPiComp m p_comp`) whose uniform error on `I_delta` is at most the uniform error of
    EVERY polynomial `p_star` computable with `m` matrix-matrix multiplications (`InPiStar m p_star`).
    Equivalently, `ε_{2m}^{comp}(delta) ≤ ((1 - delta)/(1 + delta))^(2^m) ≤ ε_m^*(delta)`, so
    `T*(m, delta) ≤ m` universally with zero additive overhead. -/
theorem theorem_1_universal_upper_bound {m : Nat} (hm : 1 ≤ m) {delta : Real}
    (hd0 : (0 : Real) < delta) (hd1 : delta < 1) :
    ∃ p_comp : Poly, InPiComp m p_comp ∧
      ∀ p_star : Poly, InPiStar m p_star → ∀ eps : Real,
        UniformErrLe delta p_star eps → UniformErrLe delta p_comp eps := by
  obtain ⟨p_comp, hp_comp, herr_comp⟩ := piComp_upper_bound hm hd0 hd1
  refine ⟨p_comp, hp_comp, fun p_star hp_star eps herr_star => ?_⟩
  have hlb := piStar_lower_bound m hd0 hd1 hp_star herr_star
  intro x hx
  exact Real.le_trans (herr_comp x hx) hlb

/-! ============================================================================
    PART 5: Theorem 2 — Sharp Lower Bound on Cubic Compositions
    ============================================================================ -/

/-- Helper: positive natural number constants as Reals. -/
theorem Real.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Real) < Real.ofNat n := by
  refine ⟨Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ (n : Int) * (1 : Nat); omega), fun h => ?_⟩
  have hle : Q.ofNat n ≤ 0 := Real.ofQ_le.mp (show Real.ofNat n ≤ 0 by rw [← h]; exact Real.le_refl _)
  change (n : Int) * (1 : Nat) ≤ 0 * (1 : Nat) at hle; omega

theorem Real.three_pos : (0 : Real) < 3 := Real.ofNat_pos (by omega : 0 < 3)
theorem Real.eight_pos : (0 : Real) < 8 := Real.ofNat_pos (by omega : 0 < 8)
theorem Real.four_pos : (0 : Real) < 4 := Real.ofNat_pos (by omega : 0 < 4)

/-- One-step lower bound for ANY odd cubic `g(x) = a*x + b*x^3` positive on `[u, v]` (`0 < u ≤ v`):
    there exist `y1, y2 ∈ [u, v]` with `0 < g(y1) ≤ g(y2)` and `1 - g(y1)/g(y2) ≥ (3/8)*(1 - u/v)^2`. -/
theorem cubic_one_step_lower {u v a b : Real} (hu : (0 : Real) < u) (huv : u ≤ v)
    (hgpos : ∀ x : Real, u ≤ x → x ≤ v → (0 : Real) < a * x + b * x ^ 3) :
    ∃ y1 y2 : Real, u ≤ y1 ∧ y1 ≤ v ∧ u ≤ y2 ∧ y2 ≤ v ∧
      (0 : Real) < a * y1 + b * y1 ^ 3 ∧
      a * y1 + b * y1 ^ 3 ≤ a * y2 + b * y2 ^ 3 ∧
      (3 / 8 : Real) * (1 - u / v) ^ 2 ≤
        1 - (a * y1 + b * y1 ^ 3) / (a * y2 + b * y2 ^ 3) := by
  have hv : (0 : Real) < v := Real.lt_of_lt_of_le hu huv
  let l := u / v
  have hl0 : (0 : Real) < l := Real.mul_pos hu (Real.inv_pos hv)
  have hl1 : l ≤ 1 := by
    rw [Real.div_le_iff hv]
    have e : (1 : Real) * v = v := by grind
    rwa [e]
  have h1ml_nn : 0 ≤ 1 - l := Real.le_iff_sub_nonneg.mp hl1
  -- Rescaled cubic h(t) = A*t + B*t^3 = g(v*t), where A = a*v, B = b*v^3
  let A := a * v
  let B := b * v ^ 3
  have hh_eq : ∀ t : Real, A * t + B * t ^ 3 = a * (v * t) + b * (v * t) ^ 3 := fun t => by
    simp only [A, B]; grind
  have hh_pos : ∀ t : Real, l ≤ t → t ≤ 1 → (0 : Real) < A * t + B * t ^ 3 := by
    intro t ht1 ht2
    rw [hh_eq]
    have hvt1 : u ≤ v * t := by
      have h1 := Real.mul_le_mul_of_nonneg_left ht1 hv.1
      have e : v * l = u := by rw [Real.mul_comm]; exact Real.div_mul_cancel hv.2.symm
      rwa [e] at h1
    have hvt2 : v * t ≤ v := by
      have h1 := Real.mul_le_mul_of_nonneg_left ht2 hv.1
      have e : v * 1 = v := by grind
      rwa [e] at h1
    exact hgpos (v * t) hvt1 hvt2
  -- Helper: lift a witness (t1, t2) ∈ [l, 1]^2 to (v*t1, v*t2) ∈ [u, v]^2
  have hlift : ∀ t1 t2 : Real, l ≤ t1 → t1 ≤ 1 → l ≤ t2 → t2 ≤ 1 →
      A * t1 + B * t1 ^ 3 ≤ A * t2 + B * t2 ^ 3 →
      (3 / 8 : Real) * (1 - l) ^ 2 ≤ 1 - (A * t1 + B * t1 ^ 3) / (A * t2 + B * t2 ^ 3) →
      ∃ y1 y2 : Real, u ≤ y1 ∧ y1 ≤ v ∧ u ≤ y2 ∧ y2 ≤ v ∧
        (0 : Real) < a * y1 + b * y1 ^ 3 ∧
        a * y1 + b * y1 ^ 3 ≤ a * y2 + b * y2 ^ 3 ∧
        (3 / 8 : Real) * (1 - u / v) ^ 2 ≤
          1 - (a * y1 + b * y1 ^ 3) / (a * y2 + b * y2 ^ 3) := by
    intro t1 t2 ht1a ht1b ht2a ht2b hle hbd
    have hv_l : v * l = u := by rw [Real.mul_comm]; exact Real.div_mul_cancel hv.2.symm
    have hv1 : v * 1 = v := by grind
    refine ⟨v * t1, v * t2,
      hv_l ▸ Real.mul_le_mul_of_nonneg_left ht1a hv.1,
      by have h := Real.mul_le_mul_of_nonneg_left ht1b hv.1; rwa [hv1] at h,
      hv_l ▸ Real.mul_le_mul_of_nonneg_left ht2a hv.1,
      by have h := Real.mul_le_mul_of_nonneg_left ht2b hv.1; rwa [hv1] at h,
      by rw [← hh_eq]; exact hh_pos t1 ht1a ht1b,
      by rw [← hh_eq, ← hh_eq]; exact hle,
      by rw [← hh_eq, ← hh_eq]; exact hbd⟩
  -- Case 1: 0 ≤ B
  by_cases hB : 0 ≤ B
  · have hhl := hh_pos l (Real.le_refl l) hl1
    have hh1 := hh_pos 1 hl1 (Real.le_refl 1)
    have hAl2 : (0 : Real) < A + B * l ^ 2 := by
      have e : A * l + B * l ^ 3 = l * (A + B * l ^ 2) := by grind
      rw [e] at hhl
      have h1 := Real.mul_pos hhl (Real.inv_pos hl0)
      have e2 : l * (A + B * l ^ 2) * Real.inv l = A + B * l ^ 2 := by
        have : l * (A + B * l ^ 2) * Real.inv l = (A + B * l ^ 2) * (l * Real.inv l) := by grind
        rw [this, Real.mul_inv_cancel hl0.2.symm]; grind
      rwa [e2] at h1
    have hdiff_ge : (1 - l) * (A * l + B * l ^ 3) ≤ l * ((A * 1 + B * 1 ^ 3) - (A * l + B * l ^ 3)) := by
      have e : l * ((A * 1 + B * 1 ^ 3) - (A * l + B * l ^ 3)) - (1 - l) * (A * l + B * l ^ 3) =
               l * (1 - l) * (1 + l) * B := by grind
      rw [Real.le_iff_sub_nonneg, e]
      exact Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg hl0.1 h1ml_nn) (Real.one_add_pos hl0.1).1) hB
    have hle1 : A * l + B * l ^ 3 ≤ A * 1 + B * 1 ^ 3 := by
      have e : (A * 1 + B * 1 ^ 3) - (A * l + B * l ^ 3) = (1 - l) * ((A + B * l ^ 2) + B * (1 + l)) := by grind
      rw [Real.le_iff_sub_nonneg, e]
      exact Real.mul_nonneg h1ml_nn (Real.add_le_add hAl2.1 (Real.mul_nonneg hB (Real.one_add_pos hl0.1).1) |> fun s => by
        have e0 : (0 : Real) + 0 = 0 := by grind
        rwa [e0] at s)
    -- Show h(l)/h(1) ≤ l, so 1 - h(l)/h(1) ≥ 1 - l ≥ (3/8)*(1 - l)^2
    have hrat_le : (A * l + B * l ^ 3) / (A * 1 + B * 1 ^ 3) ≤ l := by
      rw [Real.div_le_iff hh1]
      have e : l * (A * 1 + B * 1 ^ 3) - (A * l + B * l ^ 3) =
               l * ((A * 1 + B * 1 ^ 3) - (A * l + B * l ^ 3)) - (1 - l) * (A * l + B * l ^ 3) := by grind
      rw [Real.le_iff_sub_nonneg, e]
      exact Real.le_iff_sub_nonneg.mp hdiff_ge
    apply hlift l 1 (Real.le_refl l) hl1 hl1 (Real.le_refl 1) hle1
    have h1 : 1 - l ≤ 1 - (A * l + B * l ^ 3) / (A * 1 + B * 1 ^ 3) :=
      Real.add_le_add (Real.le_refl 1) (Real.neg_le_neg hrat_le)
    have h2 : (3 / 8 : Real) * (1 - l) ^ 2 ≤ 1 - l := by
      have h38 : (3 / 8 : Real) ≤ 1 := by
        rw [Real.div_le_iff Real.eight_pos]
        exact Real.ofQ_le.mpr (by change (3 : Int) * (1 : Nat) ≤ (1 * 8 : Int) * (1 : Nat); omega)
      have h1ml_le1 : 1 - l ≤ 1 := by
        have := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hl0.1)
        have e1 : (1 : Real) + -0 = 1 := by grind
        have e2 : (1 : Real) + -l = 1 - l := by grind
        rwa [e1, e2] at this
      have hsq : (1 - l) ^ 2 ≤ 1 - l := by
        have := Real.mul_le_mul_of_nonneg_left h1ml_le1 h1ml_nn
        have e1 : (1 - l) * (1 - l) = (1 - l) ^ 2 := by grind
        have e2 : (1 - l) * 1 = 1 - l := by grind
        rwa [e1, e2] at this
      exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h38 (Real.pow_nonneg h1ml_nn 2))
        (by have e : (1 : Real) * (1 - l) ^ 2 = (1 - l) ^ 2 := by grind
            rw [e]; exact hsq)
    exact Real.le_trans h2 h1
  -- Case 2: B < 0. Let C = -B > 0, r = A / C > 0.
  have hBlt : B < 0 := Real.not_le.mp hB
  let C := -B
  have hC : (0 : Real) < C := by
    have hn := Real.neg_le_neg hBlt.1
    have e : -(0 : Real) = 0 := by grind
    rw [e] at hn
    exact ⟨hn, fun hz => hBlt.2 (by grind)⟩
  let r := A / C
  have hrC : r * C = A := Real.div_mul_cancel hC.2.symm
  have hh_C : ∀ t : Real, A * t + B * t ^ 3 = C * (r * t - t ^ 3) := fun t => by
    have hBC : B = -C := by grind
    rw [hBC, ← hrC]; grind
  have h1_pos : (0 : Real) < r - 1 := by
    have h1 := hh_pos 1 hl1 (Real.le_refl 1)
    rw [hh_C 1] at h1
    have h2 := Real.mul_pos h1 (Real.inv_pos hC)
    have e : C * (r * 1 - 1 ^ 3) * Real.inv C = r - 1 := by
      have e1 : C * (r * 1 - 1 ^ 3) * Real.inv C = (r - 1) * (C * Real.inv C) := by grind
      rw [e1, Real.mul_inv_cancel hC.2.symm]; grind
    rwa [e] at h2
  have hl_pos : (0 : Real) < r - l ^ 2 := by
    have h1 := hh_pos l (Real.le_refl l) hl1
    rw [hh_C l] at h1
    have h2 := Real.mul_pos (Real.mul_pos h1 (Real.inv_pos hC)) (Real.inv_pos hl0)
    have e : C * (r * l - l ^ 3) * Real.inv C * Real.inv l = r - l ^ 2 := by
      have e1 : C * (r * l - l ^ 3) * Real.inv C * Real.inv l =
                (r - l ^ 2) * (C * Real.inv C) * (l * Real.inv l) := by grind
      rw [e1, Real.mul_inv_cancel hC.2.symm, Real.mul_inv_cancel hl0.2.symm]; grind
    rwa [e] at h2
  have hr_gt1 : (1 : Real) < r := ⟨Real.le_iff_sub_nonneg.mpr h1_pos.1, fun hz => h1_pos.2 (by grind)⟩
  have hratio_C : ∀ t1 t2 : Real, t2 ≠ 0 → r * t2 - t2 ^ 3 ≠ 0 →
      (A * t1 + B * t1 ^ 3) / (A * t2 + B * t2 ^ 3) = (r * t1 - t1 ^ 3) / (r * t2 - t2 ^ 3) := by
    intro t1 t2 _ hden
    rw [hh_C t1, hh_C t2]
    have hcd : C * (r * t2 - t2 ^ 3) ≠ 0 := fun hz => by
      rcases Real.mul_eq_zero hz with h1 | h2
      · exact hC.2 h1.symm
      · exact hden h2
    have hmul : (C * (r * t1 - t1 ^ 3) / (C * (r * t2 - t2 ^ 3))) * (C * (r * t2 - t2 ^ 3)) =
                ((r * t1 - t1 ^ 3) / (r * t2 - t2 ^ 3)) * (C * (r * t2 - t2 ^ 3)) := by
      rw [Real.div_mul_cancel hcd]
      have e : (r * t1 - t1 ^ 3) / (r * t2 - t2 ^ 3) * (C * (r * t2 - t2 ^ 3)) =
               C * ((r * t1 - t1 ^ 3) / (r * t2 - t2 ^ 3) * (r * t2 - t2 ^ 3)) := by grind
      rw [e, Real.div_mul_cancel hden]
    have hfin := congrArg (fun z => z / (C * (r * t2 - t2 ^ 3))) hmul
    rwa [Real.mul_div_cancel hcd, Real.mul_div_cancel hcd] at hfin
  -- Subcase 2a: 3 ≤ r (h is increasing on [l, 1], pick t1 = l, t2 = 1)
  by_cases hr3 : 3 ≤ r
  · have hle : A * l + B * l ^ 3 ≤ A * 1 + B * 1 ^ 3 := by
      rw [hh_C l, hh_C 1]
      apply Real.mul_le_mul_of_nonneg_left _ hC.1
      have e : (r * 1 - 1 ^ 3) - (r * l - l ^ 3) = (1 - l) * (r - (1 + l + l ^ 2)) := by grind
      rw [Real.le_iff_sub_nonneg, e]
      have h1ll2 : 1 + l + l ^ 2 ≤ 3 := by
        have hl2 : l ^ 2 ≤ 1 := by
          have := Real.pow_le_pow hl0.1 hl1 2
          have e1 : (1 : Real) ^ 2 = 1 := by grind
          rwa [e1] at this
        have s := Real.add_le_add (Real.add_le_add (Real.le_refl (1 : Real)) hl1) hl2
        have e3 : (1 : Real) + 1 + 1 = 3 := by grind
        rwa [e3] at s
      exact Real.mul_nonneg h1ml_nn (Real.le_iff_sub_nonneg.mp (Real.le_trans h1ll2 hr3))
    apply hlift l 1 (Real.le_refl l) hl1 hl1 (Real.le_refl 1) hle
    have hden1 : r * 1 - 1 ^ 3 ≠ 0 := by
      have e : r * 1 - 1 ^ 3 = r - 1 := by grind
      rw [e]; exact h1_pos.2.symm
    rw [hratio_C l 1 Real.zero_lt_one.2.symm hden1]
    have e1 : r * 1 - 1 ^ 3 = r - 1 := by grind
    rw [e1]
    -- Show 1 - (r*l - l^3)/(r - 1) ≥ (1 - l)^2 ≥ (3/8)*(1 - l)^2
    have hbound1 : (1 - l) ^ 2 ≤ 1 - (r * l - l ^ 3) / (r - 1) := by
      have hdiff : 1 - (r * l - l ^ 3) / (r - 1) = ((r - 1) - (r * l - l ^ 3)) / (r - 1) := by
        change 1 - (r * l - l ^ 3) * Real.inv (r - 1) = ((r - 1) - (r * l - l ^ 3)) * Real.inv (r - 1)
        have hinv := Real.mul_inv_cancel h1_pos.2.symm
        have e2 : 1 - (r * l - l ^ 3) * Real.inv (r - 1) =
                  (r - 1) * Real.inv (r - 1) - (r * l - l ^ 3) * Real.inv (r - 1) := by rw [hinv]
        rw [e2]; grind
      rw [hdiff, Real.le_div_iff h1_pos]
      have e3 : ((r - 1) - (r * l - l ^ 3)) - (1 - l) ^ 2 * (r - 1) = l * (1 - l) * ((r - 3) + (1 - l)) := by grind
      rw [Real.le_iff_sub_nonneg, e3]
      have hr3' : 0 ≤ r - 3 := Real.le_iff_sub_nonneg.mp hr3
      have hsum : 0 ≤ (r - 3) + (1 - l) := by
        have s := Real.add_le_add hr3' h1ml_nn
        have e0 : (0 : Real) + 0 = 0 := by grind
        rwa [e0] at s
      exact Real.mul_nonneg (Real.mul_nonneg hl0.1 h1ml_nn) hsum
    have h38 : (3 / 8 : Real) ≤ 1 := by
      rw [Real.div_le_iff Real.eight_pos]
      exact Real.ofQ_le.mpr (by change (3 : Int) * (1 : Nat) ≤ (1 * 8 : Int) * (1 : Nat); omega)
    have hmul38 : (3 / 8 : Real) * (1 - l) ^ 2 ≤ (1 - l) ^ 2 := by
      have s := Real.mul_le_mul_of_nonneg_right h38 (Real.pow_nonneg h1ml_nn 2)
      have e : (1 : Real) * (1 - l) ^ 2 = (1 - l) ^ 2 := by grind
      rwa [e] at s
    exact Real.le_trans hmul38 hbound1
  -- Subcase 2b: r ≤ 3 * l^2 (h is decreasing on [l, 1], pick t1 = 1, t2 = l)
  by_cases hr3l : r ≤ 3 * l ^ 2
  · have hle : A * 1 + B * 1 ^ 3 ≤ A * l + B * l ^ 3 := by
      rw [hh_C 1, hh_C l]
      apply Real.mul_le_mul_of_nonneg_left _ hC.1
      have e : (r * l - l ^ 3) - (r * 1 - 1 ^ 3) = (1 - l) * ((1 + l + l ^ 2) - r) := by grind
      rw [Real.le_iff_sub_nonneg, e]
      have h3l_le : 3 * l ^ 2 ≤ 1 + l + l ^ 2 := by
        have e2 : (1 + l + l ^ 2) - 3 * l ^ 2 = (1 - l) * (1 + 2 * l) := by grind
        rw [Real.le_iff_sub_nonneg, e2]
        exact Real.mul_nonneg h1ml_nn (Real.one_add_pos (Real.mul_nonneg Real.two_pos.1 hl0.1)).1
      exact Real.mul_nonneg h1ml_nn (Real.le_iff_sub_nonneg.mp (Real.le_trans hr3l h3l_le))
    apply hlift 1 l hl1 (Real.le_refl 1) (Real.le_refl l) hl1 hle
    have hrl_pos : (0 : Real) < r * l - l ^ 3 := by
      have e : r * l - l ^ 3 = l * (r - l ^ 2) := by grind
      rw [e]; exact Real.mul_pos hl0 hl_pos
    rw [hratio_C 1 l hl0.2.symm hrl_pos.2.symm]
    have e1 : r * 1 - 1 ^ 3 = r - 1 := by grind
    rw [e1]
    -- Show 1 - (r - 1)/(r*l - l^3) ≥ (1/2)*(1 - l)^2 ≥ (3/8)*(1 - l)^2
    have hbound1 : (1 / 2 : Real) * (1 - l) ^ 2 ≤ 1 - (r - 1) / (r * l - l ^ 3) := by
      have hdiff : 1 - (r - 1) / (r * l - l ^ 3) = ((r * l - l ^ 3) - (r - 1)) / (r * l - l ^ 3) := by
        change 1 - (r - 1) * Real.inv (r * l - l ^ 3) = ((r * l - l ^ 3) - (r - 1)) * Real.inv (r * l - l ^ 3)
        have hinv := Real.mul_inv_cancel hrl_pos.2.symm
        have e2 : 1 - (r - 1) * Real.inv (r * l - l ^ 3) =
                  (r * l - l ^ 3) * Real.inv (r * l - l ^ 3) - (r - 1) * Real.inv (r * l - l ^ 3) := by rw [hinv]
        rw [e2]; grind
      rw [hdiff, Real.le_div_iff hrl_pos]
      -- Want (1/2)*(1-l)^2*(r*l - l^3) ≤ (r*l - l^3) - (r - 1) = (1 - l)*(1 + l + l^2 - r)
      -- Multiply by 2: (1-l)^2*(r*l - l^3) ≤ 2*(1 - l)*(1 + l + l^2 - r)
      -- Since r ≤ 3*l^2: 2*(1 + l + l^2 - r) - (1-l)*(r*l - l^3)
      --   = (3*l^2 - r)*(2 + l - l^2) + (1 - l)*(2 + 2*l - 4*l^2 + l^3 - 2*l^3?)
      -- Wait: simplify at r = 3*l^2:
      --   LHS = 2*(1 + l - 2*l^2) = 2*(1 - l)*(1 + 2*l)
      --   RHS = (1 - l)*(2*l^3)
      --   LHS - RHS = 2*(1 - l)*(1 + 2*l - l^3) ≥ 0 since l ≤ 1!!
      have h2_ge : (1 - l) ^ 2 * (r * l - l ^ 3) ≤ 2 * ((r * l - l ^ 3) - (r - 1)) := by
        have e2 : 2 * ((r * l - l ^ 3) - (r - 1)) - (1 - l) ^ 2 * (r * l - l ^ 3) =
                  (1 - l) * ((3 * l ^ 2 - r) * (2 + l * (1 - l)) + (1 - l) * (2 + 4 * l - 2 * l ^ 3)) := by grind
        rw [Real.le_iff_sub_nonneg, e2]
        have h3lr : 0 ≤ 3 * l ^ 2 - r := Real.le_iff_sub_nonneg.mp hr3l
        have hfac1 : 0 ≤ 2 + l * (1 - l) := by
          have s := Real.add_le_add Real.two_pos.1 (Real.mul_nonneg hl0.1 h1ml_nn)
          have e0 : (0 : Real) + 0 = 0 := by grind
          rwa [e0] at s
        have hfac2 : 0 ≤ 2 + 4 * l - 2 * l ^ 3 := by
          have hl3 : l ^ 3 ≤ 1 := by
            have h1 := Real.pow_le_pow hl0.1 hl1 3
            have e3 : (1 : Real) ^ 3 = 1 := by grind
            rwa [e3] at h1
          have h2l3 : 2 * l ^ 3 ≤ 2 := by
            have h1 := Real.mul_le_mul_of_nonneg_left hl3 Real.two_pos.1
            have e3 : (2 : Real) * 1 = 2 := by grind
            rwa [e3] at h1
          have s := Real.add_le_add (Real.le_iff_sub_nonneg.mp h2l3) (Real.mul_nonneg Real.four_pos.1 hl0.1)
          have e0 : (0 : Real) + 0 = 0 := by grind
          have e3 : (2 - 2 * l ^ 3) + 4 * l = 2 + 4 * l - 2 * l ^ 3 := by grind
          rwa [e0, e3] at s
        have s := Real.add_le_add (Real.mul_nonneg h3lr hfac1) (Real.mul_nonneg h1ml_nn hfac2)
        have e0 : (0 : Real) + 0 = 0 := by grind
        rw [e0] at s
        exact Real.mul_nonneg h1ml_nn s
      have hdiv := Real.div_le_div_of_nonneg_right h2_ge Real.two_pos
      have eL : (1 - l) ^ 2 * (r * l - l ^ 3) / 2 = (1 / 2 : Real) * (1 - l) ^ 2 * (r * l - l ^ 3) := by
        change ((1 - l) ^ 2 * (r * l - l ^ 3)) * Real.inv 2 = ((1 * Real.inv 2) * (1 - l) ^ 2) * (r * l - l ^ 3)
        grind
      have eR : 2 * ((r * l - l ^ 3) - (r - 1)) / 2 = (r * l - l ^ 3) - (r - 1) := by
        rw [Real.mul_comm]; exact Real.mul_div_cancel Real.two_pos.2.symm
      rwa [eL, eR] at hdiv
    have h38_12 : (3 / 8 : Real) ≤ 1 / 2 := by
      have h34 : (3 : Real) ≤ 4 := Real.ofQ_le.mpr (by change (3 : Int) * (1 : Nat) ≤ 4 * (1 : Nat); omega)
      have hmul := Real.div_le_div_of_nonneg_right h34 Real.eight_pos
      have h48 : (4 / 8 : Real) = 1 / 2 := by
        have h2 : (4 / 8 : Real) * 8 = (1 / 2 : Real) * 8 := by
          rw [Real.div_mul_cancel Real.eight_pos.2.symm]
          change 4 = (1 * Real.inv 2) * 8
          have e : (1 * Real.inv 2) * 8 = 4 * (2 * Real.inv 2) := by grind
          rw [e, Real.mul_inv_cancel Real.two_pos.2.symm]; grind
        have hfin := congrArg (fun z => z / 8) h2
        rwa [Real.mul_div_cancel Real.eight_pos.2.symm, Real.mul_div_cancel Real.eight_pos.2.symm] at hfin
      rwa [h48] at hmul
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h38_12 (Real.pow_nonneg h1ml_nn 2)) hbound1
  -- Subcase 2c: 3 * l^2 < r < 3, so x_* = sqrt(r / 3) ∈ (l, 1)!
  have hr_lt3 : r < 3 := Real.not_le.mp hr3
  have hr_gt3l : 3 * l ^ 2 < r := Real.not_le.mp hr3l
  have hr3_pos : (0 : Real) < r / 3 := Real.mul_pos (Real.lt_trans Real.zero_lt_one hr_gt1) (Real.inv_pos Real.three_pos)
  obtain ⟨xs, hxs0, hxs_sq⟩ := Real.exists_sqrt hr3_pos.1
  have h3xs2 : 3 * xs ^ 2 = r := by
    have e : 3 * xs ^ 2 = (xs * xs) * 3 := by grind
    rw [e, hxs_sq, Real.div_mul_cancel Real.three_pos.2.symm]
  have hxs_pos : (0 : Real) < xs := ⟨hxs0, fun hz => hr3_pos.2 (by rw [← hxs_sq, ← hz]; grind)⟩
  have hxs_ge_l : l ≤ xs := by
    exact Classical.byContradiction fun hnot => by
      have hlt := Real.not_le.mp hnot
      have hsq : xs ^ 2 ≤ l ^ 2 := Real.pow_le_pow hxs0 hlt.1 2
      have h3 := Real.mul_le_mul_of_nonneg_left hsq Real.three_pos.1
      rw [h3xs2] at h3
      exact hr_gt3l.2 (Real.le_antisymm hr_gt3l.1 h3)
  have hxs_le_1 : xs ≤ 1 := by
    exact Classical.byContradiction fun hnot => by
      have hlt := Real.not_le.mp hnot
      have hsq : (1 : Real) ≤ xs ^ 2 := by
        have h1 := Real.pow_le_pow Real.zero_lt_one.1 hlt.1 2
        have e : (1 : Real) ^ 2 = 1 := by grind
        rwa [e] at h1
      have h3 := Real.mul_le_mul_of_nonneg_left hsq Real.three_pos.1
      rw [h3xs2] at h3
      have e : (3 : Real) * 1 = 3 := by grind
      rw [e] at h3
      exact hr_lt3.2 (Real.le_antisymm hr_lt3.1 h3)
  have hxs_val : r * xs - xs ^ 3 = 2 * xs ^ 3 := by rw [← h3xs2]; grind
  have hxs_val_pos : (0 : Real) < 2 * xs ^ 3 := Real.mul_pos Real.two_pos (Real.pow_pos hxs_pos 3)
  let r0 := 1 + l + l ^ 2
  have hr0_pos : (0 : Real) < r0 := by
    have hnn : 0 ≤ l + l ^ 2 := by
      have s := Real.add_le_add hl0.1 (Real.pow_nonneg hl0.1 2)
      have e : (0 : Real) + 0 = 0 := by grind
      rwa [e] at s
    have h1 := Real.one_add_pos hnn
    have e : 1 + (l + l ^ 2) = r0 := by simp only [r0]; grind
    rwa [e] at h1
  have hr0_le3 : r0 ≤ 3 := by
    have hl2 : l ^ 2 ≤ 1 := by
      have h1 := Real.pow_le_pow hl0.1 hl1 2
      have e : (1 : Real) ^ 2 = 1 := by grind
      rwa [e] at h1
    have s := Real.add_le_add (Real.add_le_add (Real.le_refl (1 : Real)) hl1) hl2
    have e : (1 : Real) + 1 + 1 = 3 := by grind
    rwa [e] at s
  have hfrom_psi : ∀ q : Real, 0 ≤ q → 4 * r0 ^ 3 * q ^ 2 ≤ 27 * l ^ 2 * (1 + l) ^ 2 →
      q ≤ 1 ∧ (3 / 8 : Real) * (1 - l) ^ 2 ≤ 1 - q := by
    intro q hq0 hq_sq
    have hpsi_diff : 4 * r0 ^ 3 - 27 * l ^ 2 * (1 + l) ^ 2 = (1 - l) ^ 2 * (2 + l) ^ 2 * (1 + 2 * l) ^ 2 := by
      simp only [r0]; grind
    have h4r0_pos : (0 : Real) < 4 * r0 ^ 3 := Real.mul_pos Real.four_pos (Real.pow_pos hr0_pos 3)
    have h2pl_nn : 0 ≤ 2 + l := by
      have s := Real.add_le_add Real.two_pos.1 hl0.1
      have e : (0 : Real) + 0 = 0 := by grind
      rwa [e] at s
    have hnum_nn : 0 ≤ (1 - l) ^ 2 * (2 + l) ^ 2 * (1 + 2 * l) ^ 2 :=
      Real.mul_nonneg (Real.mul_nonneg (Real.pow_nonneg h1ml_nn 2) (Real.pow_nonneg h2pl_nn 2))
        (Real.pow_nonneg (Real.one_add_pos (Real.mul_nonneg Real.two_pos.1 hl0.1)).1 2)
    have hq2_le1 : q ^ 2 ≤ 1 := by
      have h1 : 4 * r0 ^ 3 * q ^ 2 ≤ 4 * r0 ^ 3 * 1 := by
        have hle : 27 * l ^ 2 * (1 + l) ^ 2 ≤ 4 * r0 ^ 3 := by
          rw [Real.le_iff_sub_nonneg, hpsi_diff]; exact hnum_nn
        have e : 4 * r0 ^ 3 * 1 = 4 * r0 ^ 3 := by grind
        rw [e]; exact Real.le_trans hq_sq hle
      have h2 := Real.div_le_div_of_nonneg_right h1 h4r0_pos
      have eL : 4 * r0 ^ 3 * q ^ 2 / (4 * r0 ^ 3) = q ^ 2 := by
        rw [Real.mul_comm]; exact Real.mul_div_cancel h4r0_pos.2.symm
      have eR : 4 * r0 ^ 3 * 1 / (4 * r0 ^ 3) = 1 := by
        rw [Real.mul_comm]; exact Real.mul_div_cancel h4r0_pos.2.symm
      rwa [eL, eR] at h2
    have hq_le1 : q ≤ 1 := by
      exact Classical.byContradiction fun hnot => by
        have hlt := Real.not_le.mp hnot
        have hqp1_pos : (0 : Real) < q + 1 := by
          have h := Real.one_add_pos hq0
          have e : 1 + q = q + 1 := by grind
          rwa [e] at h
        have hdiff : (0 : Real) < (q - 1) * (q + 1) :=
          Real.mul_pos ⟨Real.le_iff_sub_nonneg.mp hlt.1, fun hz => hlt.2 (by grind)⟩ hqp1_pos
        have e : (q - 1) * (q + 1) = q ^ 2 - 1 := by grind
        rw [e] at hdiff
        have hle0 : q ^ 2 - 1 ≤ 0 := by
          have hsub := Real.le_iff_sub_nonneg.mp hq2_le1
          have hn := Real.neg_le_neg hsub
          have e1 : (-(1 - q ^ 2) : Real) = q ^ 2 - 1 := by grind
          have e2 : -(0 : Real) = 0 := by grind
          rwa [e1, e2] at hn
        exact hdiff.2 (Real.le_antisymm hdiff.1 hle0)
    refine ⟨hq_le1, ?_⟩
    -- From 4*r0^3*(1 - q^2) ≥ (1-l)^2*(2+l)^2*(1+2l)^2 ≥ 3*r0^3*(1-l)^2,
    -- divide by 4*r0^3*(1+q) ≤ 8*r0^3 to get 1 - q ≥ (3/8)*(1 - l)^2!
    have h1mq2 : (1 - l) ^ 2 * (2 + l) ^ 2 * (1 + 2 * l) ^ 2 ≤ 4 * r0 ^ 3 * (1 - q ^ 2) := by
      have e : 4 * r0 ^ 3 * (1 - q ^ 2) - (1 - l) ^ 2 * (2 + l) ^ 2 * (1 + 2 * l) ^ 2 =
               27 * l ^ 2 * (1 + l) ^ 2 - 4 * r0 ^ 3 * q ^ 2 := by rw [← hpsi_diff]; grind
      rw [Real.le_iff_sub_nonneg, e]; exact Real.le_iff_sub_nonneg.mp hq_sq
    have hfac_ge : 3 * r0 ^ 3 ≤ (2 + l) ^ 2 * (1 + 2 * l) ^ 2 := by
      have e : (2 + l) ^ 2 * (1 + 2 * l) ^ 2 - 3 * r0 ^ 3 =
               (1 - l) * (3 * l ^ 5 + 12 * l ^ 4 + 26 * l ^ 3 + 27 * l ^ 2 + 12 * l + 1) := by
        simp only [r0]; grind
      rw [Real.le_iff_sub_nonneg, e]
      have hpoly : 0 ≤ 3 * l ^ 5 + 12 * l ^ 4 + 26 * l ^ 3 + 27 * l ^ 2 + 12 * l + 1 := by
        have c3 : (0 : Real) ≤ 3 := Real.three_pos.1
        have c12 : (0 : Real) ≤ 12 := (Real.ofNat_pos (by omega : 0 < 12)).1
        have c26 : (0 : Real) ≤ 26 := (Real.ofNat_pos (by omega : 0 < 26)).1
        have c27 : (0 : Real) ≤ 27 := (Real.ofNat_pos (by omega : 0 < 27)).1
        have s := Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add
          (Real.mul_nonneg c3 (Real.pow_nonneg hl0.1 5))
          (Real.mul_nonneg c12 (Real.pow_nonneg hl0.1 4)))
          (Real.mul_nonneg c26 (Real.pow_nonneg hl0.1 3)))
          (Real.mul_nonneg c27 (Real.pow_nonneg hl0.1 2)))
          (Real.mul_nonneg c12 hl0.1)) Real.zero_lt_one.1
        have e0 : (0 : Real) + 0 + 0 + 0 + 0 + 0 = 0 := by grind
        rwa [e0] at s
      exact Real.mul_nonneg h1ml_nn hpoly
    have hstep1 : 3 * r0 ^ 3 * (1 - l) ^ 2 ≤ 4 * r0 ^ 3 * (1 - q ^ 2) := by
      have hmul := Real.mul_le_mul_of_nonneg_left hfac_ge (Real.pow_nonneg h1ml_nn 2)
      have eL : (1 - l) ^ 2 * (3 * r0 ^ 3) = 3 * r0 ^ 3 * (1 - l) ^ 2 := by grind
      have eR : (1 - l) ^ 2 * ((2 + l) ^ 2 * (1 + 2 * l) ^ 2) = (1 - l) ^ 2 * (2 + l) ^ 2 * (1 + 2 * l) ^ 2 := by grind
      rw [eL, eR] at hmul
      exact Real.le_trans hmul h1mq2
    -- 1 - q^2 = (1 - q)*(1 + q) ≤ 2*(1 - q)
    have h1pq_le2 : 1 + q ≤ 2 := by
      have s := Real.add_le_add (Real.le_refl (1 : Real)) hq_le1
      have e : (1 : Real) + 1 = 2 := by grind
      rwa [e] at s
    have h1mq2_le : 1 - q ^ 2 ≤ 2 * (1 - q) := by
      have e : 1 - q ^ 2 = (1 + q) * (1 - q) := by grind
      rw [e]; exact Real.mul_le_mul_of_nonneg_right h1pq_le2 (Real.le_iff_sub_nonneg.mp hq_le1)
    have hstep2 : 3 * r0 ^ 3 * (1 - l) ^ 2 ≤ 8 * r0 ^ 3 * (1 - q) := by
      have h2 := Real.mul_le_mul_of_nonneg_left h1mq2_le h4r0_pos.1
      have e : 4 * r0 ^ 3 * (2 * (1 - q)) = 8 * r0 ^ 3 * (1 - q) := by grind
      rw [e] at h2; exact Real.le_trans hstep1 h2
    have h8r0_pos : (0 : Real) < 8 * r0 ^ 3 := Real.mul_pos Real.eight_pos (Real.pow_pos hr0_pos 3)
    have hdiv := Real.div_le_div_of_nonneg_right hstep2 h8r0_pos
    have eR : 8 * r0 ^ 3 * (1 - q) / (8 * r0 ^ 3) = 1 - q := by
      rw [Real.mul_comm]; exact Real.mul_div_cancel h8r0_pos.2.symm
    have eL : 3 * r0 ^ 3 * (1 - l) ^ 2 / (8 * r0 ^ 3) = (3 / 8 : Real) * (1 - l) ^ 2 := by
      have hmul : (3 * r0 ^ 3 * (1 - l) ^ 2 / (8 * r0 ^ 3)) * (8 * r0 ^ 3) =
                  ((3 / 8 : Real) * (1 - l) ^ 2) * (8 * r0 ^ 3) := by
        rw [Real.div_mul_cancel h8r0_pos.2.symm]
        change 3 * r0 ^ 3 * (1 - l) ^ 2 = (3 * Real.inv 8 * (1 - l) ^ 2) * (8 * r0 ^ 3)
        have e : (3 * Real.inv 8 * (1 - l) ^ 2) * (8 * r0 ^ 3) =
                 3 * r0 ^ 3 * (1 - l) ^ 2 * (8 * Real.inv 8) := by grind
        rw [e, Real.mul_inv_cancel Real.eight_pos.2.symm]; grind
      have hfin := congrArg (fun z => z / (8 * r0 ^ 3)) hmul
      rwa [Real.mul_div_cancel h8r0_pos.2.symm, Real.mul_div_cancel h8r0_pos.2.symm] at hfin
    rwa [eL, eR] at hdiv
  -- Split on r ≤ r0 vs r0 ≤ r!
  rcases Real.le_total r r0 with hrr0 | hr0r
  · -- Pick t1 = 1, t2 = xs!
    let q := (r - 1) / (2 * xs ^ 3)
    have hq0 : 0 ≤ q := Real.mul_nonneg h1_pos.1 (Real.inv_pos hxs_val_pos).1
    have hq_sq : 4 * r0 ^ 3 * q ^ 2 ≤ 27 * l ^ 2 * (1 + l) ^ 2 := by
      -- q^2 = (r-1)^2 / (4 * xs^6) = 27*(r-1)^2 / (4*r^3), and r0 - 1 = l*(1+l)
      -- So 4*r0^3*q^2 ≤ 27*(r0-1)^2 ↔ r0^3*(r-1)^2 ≤ r^3*(r0-1)^2!
      have hxs6 : (2 * xs ^ 3) ^ 2 * 27 = 4 * r ^ 3 := by
        have e : (2 * xs ^ 3) ^ 2 * 27 = 4 * (3 * xs ^ 2) ^ 3 := by grind
        rw [e, h3xs2]
      have h4r3_pos : (0 : Real) < 4 * r ^ 3 :=
        Real.mul_pos Real.four_pos (Real.pow_pos (Real.lt_trans Real.zero_lt_one hr_gt1) 3)
      have hq2_eq : 4 * r ^ 3 * q ^ 2 = 27 * (r - 1) ^ 2 := by
        change 4 * r ^ 3 * ((r - 1) * Real.inv (2 * xs ^ 3)) ^ 2 = 27 * (r - 1) ^ 2
        rw [← hxs6]
        have e : (2 * xs ^ 3) ^ 2 * 27 * ((r - 1) * Real.inv (2 * xs ^ 3)) ^ 2 =
                 27 * (r - 1) ^ 2 * ((2 * xs ^ 3) * Real.inv (2 * xs ^ 3)) ^ 2 := by grind
        rw [e, Real.mul_inv_cancel hxs_val_pos.2.symm]; grind
      -- Prove r0^3 * (r - 1)^2 ≤ r^3 * (r0 - 1)^2 for 1 ≤ r ≤ r0 ≤ 3
      have hmon : r0 ^ 3 * (r - 1) ^ 2 ≤ r ^ 3 * (r0 - 1) ^ 2 := by
        let a1 := r - 1
        let u1 := r0 - 1
        have ha1 : 0 ≤ a1 := h1_pos.1
        have hu1a : 0 ≤ u1 - a1 := Real.le_iff_sub_nonneg.mp (Real.add_le_add hrr0 (Real.le_refl (-1)))
        have h2mu : 0 ≤ 2 - u1 := by
          have := Real.le_iff_sub_nonneg.mp hr0_le3
          have e : 3 - r0 = 2 - u1 := by simp only [u1]; grind
          rwa [← e]
        have hident : r ^ 3 * (r0 - 1) ^ 2 - r0 ^ 3 * (r - 1) ^ 2 =
                      (u1 - a1) * ((u1 - a1) + a1 * (u1 - a1) * u1 ^ 2 + a1 * (2 - u1) * (u1 + 1) ^ 2) := by
          simp only [a1, u1]; grind
        rw [Real.le_iff_sub_nonneg, hident]
        have hu1_nn : 0 ≤ u1 := Real.le_trans ha1 (Real.le_iff_sub_nonneg.mpr hu1a)
        have hu1p1_nn : 0 ≤ u1 + 1 := by
          have h := (Real.one_add_pos hu1_nn).1
          have e : 1 + u1 = u1 + 1 := by grind
          rwa [e] at h
        have ht1 := Real.mul_nonneg (Real.mul_nonneg ha1 hu1a) (Real.pow_nonneg hu1_nn 2)
        have ht2 := Real.mul_nonneg (Real.mul_nonneg ha1 h2mu) (Real.pow_nonneg hu1p1_nn 2)
        have hsum := Real.add_le_add (Real.add_le_add hu1a ht1) ht2
        have e0 : (0 : Real) + 0 + 0 = 0 := by grind
        rw [e0] at hsum
        exact Real.mul_nonneg hu1a hsum
      have h27_nn : (0 : Real) ≤ 27 := (Real.ofNat_pos (by omega : 0 < 27)).1
      have hmul := Real.mul_le_mul_of_nonneg_left hmon h27_nn
      have hmul2 : r ^ 3 * (4 * r0 ^ 3 * q ^ 2) ≤ r ^ 3 * (27 * l ^ 2 * (1 + l) ^ 2) := by
        have eL : r ^ 3 * (4 * r0 ^ 3 * q ^ 2) = r0 ^ 3 * (4 * r ^ 3 * q ^ 2) := by grind
        have eR : 27 * (r ^ 3 * (r0 - 1) ^ 2) = r ^ 3 * (27 * l ^ 2 * (1 + l) ^ 2) := by simp only [r0]; grind
        have eM : 27 * (r0 ^ 3 * (r - 1) ^ 2) = r0 ^ 3 * (27 * (r - 1) ^ 2) := by grind
        rw [eL, hq2_eq, ← eM, ← eR]; exact hmul
      have hr3_pos' : (0 : Real) < r ^ 3 := Real.pow_pos (Real.lt_trans Real.zero_lt_one hr_gt1) 3
      have hdiv := Real.div_le_div_of_nonneg_right hmul2 hr3_pos'
      have eL : r ^ 3 * (4 * r0 ^ 3 * q ^ 2) / r ^ 3 = 4 * r0 ^ 3 * q ^ 2 := by
        rw [Real.mul_comm]; exact Real.mul_div_cancel hr3_pos'.2.symm
      have eR : r ^ 3 * (27 * l ^ 2 * (1 + l) ^ 2) / r ^ 3 = 27 * l ^ 2 * (1 + l) ^ 2 := by
        rw [Real.mul_comm]; exact Real.mul_div_cancel hr3_pos'.2.symm
      rwa [eL, eR] at hdiv
    have ⟨hq_le1, hq_bd⟩ := hfrom_psi q hq0 hq_sq
    have hle : A * 1 + B * 1 ^ 3 ≤ A * xs + B * xs ^ 3 := by
      rw [hh_C 1, hh_C xs, hxs_val]
      apply Real.mul_le_mul_of_nonneg_left _ hC.1
      have h1 := Real.mul_le_mul_of_nonneg_right hq_le1 hxs_val_pos.1
      have eL : q * (2 * xs ^ 3) = r - 1 := Real.div_mul_cancel hxs_val_pos.2.symm
      have eR : (1 : Real) * (2 * xs ^ 3) = 2 * xs ^ 3 := by grind
      have e1 : r * 1 - 1 ^ 3 = r - 1 := by grind
      rw [eL, eR] at h1; rwa [e1]
    apply hlift 1 xs hl1 (Real.le_refl 1) hxs_ge_l hxs_le_1 hle
    rw [hratio_C 1 xs hxs_pos.2.symm (by rw [hxs_val]; exact hxs_val_pos.2.symm), hxs_val]
    have e1 : r * 1 - 1 ^ 3 = r - 1 := by grind
    rw [e1]; exact hq_bd
  · -- r0 ≤ r: Pick t1 = l, t2 = xs!
    let q := (r * l - l ^ 3) / (2 * xs ^ 3)
    have hrl_pos : (0 : Real) < r * l - l ^ 3 := by
      have e : r * l - l ^ 3 = l * (r - l ^ 2) := by grind
      rw [e]; exact Real.mul_pos hl0 hl_pos
    have hq0 : 0 ≤ q := Real.mul_nonneg hrl_pos.1 (Real.inv_pos hxs_val_pos).1
    have hq_sq : 4 * r0 ^ 3 * q ^ 2 ≤ 27 * l ^ 2 * (1 + l) ^ 2 := by
      have hxs6 : (2 * xs ^ 3) ^ 2 * 27 = 4 * r ^ 3 := by
        have e : (2 * xs ^ 3) ^ 2 * 27 = 4 * (3 * xs ^ 2) ^ 3 := by grind
        rw [e, h3xs2]
      have hq2_eq : 4 * r ^ 3 * q ^ 2 = 27 * l ^ 2 * (r - l ^ 2) ^ 2 := by
        change 4 * r ^ 3 * ((r * l - l ^ 3) * Real.inv (2 * xs ^ 3)) ^ 2 = 27 * l ^ 2 * (r - l ^ 2) ^ 2
        rw [← hxs6]
        have e : (2 * xs ^ 3) ^ 2 * 27 * ((r * l - l ^ 3) * Real.inv (2 * xs ^ 3)) ^ 2 =
                 27 * l ^ 2 * (r - l ^ 2) ^ 2 * ((2 * xs ^ 3) * Real.inv (2 * xs ^ 3)) ^ 2 := by grind
        rw [e, Real.mul_inv_cancel hxs_val_pos.2.symm]; grind
      -- Prove r0^3 * (r - l^2)^2 ≤ r^3 * (r0 - l^2)^2 for r ≥ r0 ≥ 3*l^2!
      -- Let s = r / l^2, s0 = r0 / l^2 ≥ 3. Actually homogenize directly with a2 = r0 - 3*l^2 ≥ 0, b2 = r - r0 ≥ 0!
      have hmon : r0 ^ 3 * (r - l ^ 2) ^ 2 ≤ r ^ 3 * (r0 - l ^ 2) ^ 2 := by
        let a2 := r0 - 3 * l ^ 2
        let b2 := r - r0
        have ha2 : 0 ≤ a2 := by
          have e : a2 = (1 - l) * (1 + 2 * l) := by simp only [a2, r0]; grind
          rw [e]; exact Real.mul_nonneg h1ml_nn (Real.one_add_pos (Real.mul_nonneg Real.two_pos.1 hl0.1)).1
        have hb2 : 0 ≤ b2 := Real.le_iff_sub_nonneg.mp hr0r
        have hident : r ^ 3 * (r0 - l ^ 2) ^ 2 - r0 ^ 3 * (r - l ^ 2) ^ 2 =
                      b2 * (a2 ^ 4 + 2 * a2 ^ 3 * b2 + 8 * a2 ^ 3 * l ^ 2 +
                            a2 ^ 2 * b2 ^ 2 + 12 * a2 ^ 2 * b2 * l ^ 2 + 21 * a2 ^ 2 * l ^ 4 +
                            4 * a2 * b2 ^ 2 * l ^ 2 + 21 * a2 * b2 * l ^ 4 + 18 * a2 * l ^ 6 +
                            4 * b2 ^ 2 * l ^ 4 + 9 * b2 * l ^ 6) := by
          simp only [a2, b2]; grind
        rw [Real.le_iff_sub_nonneg, hident]
        have hl2 := Real.pow_nonneg hl0.1 2
        have hl4 := Real.pow_nonneg hl0.1 4
        have hl6 := Real.pow_nonneg hl0.1 6
        have c2 := Real.two_pos.1
        have c4 := Real.four_pos.1
        have c8 := Real.eight_pos.1
        have c9 := (Real.ofNat_pos (by omega : 0 < 9)).1
        have c12 := (Real.ofNat_pos (by omega : 0 < 12)).1
        have c18 := (Real.ofNat_pos (by omega : 0 < 18)).1
        have c21 := (Real.ofNat_pos (by omega : 0 < 21)).1
        have t1 := Real.pow_nonneg ha2 4
        have t2 := Real.mul_nonneg (Real.mul_nonneg c2 (Real.pow_nonneg ha2 3)) hb2
        have t3 := Real.mul_nonneg (Real.mul_nonneg c8 (Real.pow_nonneg ha2 3)) hl2
        have t4 := Real.mul_nonneg (Real.pow_nonneg ha2 2) (Real.pow_nonneg hb2 2)
        have t5 := Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg c12 (Real.pow_nonneg ha2 2)) hb2) hl2
        have t6 := Real.mul_nonneg (Real.mul_nonneg c21 (Real.pow_nonneg ha2 2)) hl4
        have t7 := Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg c4 ha2) (Real.pow_nonneg hb2 2)) hl2
        have t8 := Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg c21 ha2) hb2) hl4
        have t9 := Real.mul_nonneg (Real.mul_nonneg c18 ha2) hl6
        have t10 := Real.mul_nonneg (Real.mul_nonneg c4 (Real.pow_nonneg hb2 2)) hl4
        have t11 := Real.mul_nonneg (Real.mul_nonneg c9 hb2) hl6
        have s := Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add
                  (Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add
                  t1 t2) t3) t4) t5) t6) t7) t8) t9) t10) t11
        have e0 : (0 : Real) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = 0 := by grind
        rw [e0] at s
        exact Real.mul_nonneg hb2 s
      have h27l2_nn : (0 : Real) ≤ 27 * l ^ 2 :=
        Real.mul_nonneg (Real.ofNat_pos (by omega : 0 < 27)).1 (Real.pow_nonneg hl0.1 2)
      have hmul := Real.mul_le_mul_of_nonneg_left hmon h27l2_nn
      have hmul2 : r ^ 3 * (4 * r0 ^ 3 * q ^ 2) ≤ r ^ 3 * (27 * l ^ 2 * (1 + l) ^ 2) := by
        have eL : r ^ 3 * (4 * r0 ^ 3 * q ^ 2) = r0 ^ 3 * (4 * r ^ 3 * q ^ 2) := by grind
        have eR : 27 * l ^ 2 * (r ^ 3 * (r0 - l ^ 2) ^ 2) = r ^ 3 * (27 * l ^ 2 * (1 + l) ^ 2) := by simp only [r0]; grind
        have eM : 27 * l ^ 2 * (r0 ^ 3 * (r - l ^ 2) ^ 2) = r0 ^ 3 * (27 * l ^ 2 * (r - l ^ 2) ^ 2) := by grind
        rw [eL, hq2_eq, ← eM, ← eR]; exact hmul
      have hr3_pos' : (0 : Real) < r ^ 3 := Real.pow_pos (Real.lt_trans Real.zero_lt_one hr_gt1) 3
      have hdiv := Real.div_le_div_of_nonneg_right hmul2 hr3_pos'
      have eL : r ^ 3 * (4 * r0 ^ 3 * q ^ 2) / r ^ 3 = 4 * r0 ^ 3 * q ^ 2 := by
        rw [Real.mul_comm]; exact Real.mul_div_cancel hr3_pos'.2.symm
      have eR : r ^ 3 * (27 * l ^ 2 * (1 + l) ^ 2) / r ^ 3 = 27 * l ^ 2 * (1 + l) ^ 2 := by
        rw [Real.mul_comm]; exact Real.mul_div_cancel hr3_pos'.2.symm
      rwa [eL, eR] at hdiv
    have ⟨hq_le1, hq_bd⟩ := hfrom_psi q hq0 hq_sq
    have hle : A * l + B * l ^ 3 ≤ A * xs + B * xs ^ 3 := by
      rw [hh_C l, hh_C xs, hxs_val]
      apply Real.mul_le_mul_of_nonneg_left _ hC.1
      have h1 := Real.mul_le_mul_of_nonneg_right hq_le1 hxs_val_pos.1
      have eL : q * (2 * xs ^ 3) = r * l - l ^ 3 := Real.div_mul_cancel hxs_val_pos.2.symm
      have eR : (1 : Real) * (2 * xs ^ 3) = 2 * xs ^ 3 := by grind
      rwa [eL, eR] at h1
    apply hlift l xs (Real.le_refl l) hl1 hxs_ge_l hxs_le_1 hle
    rw [hratio_C l xs hxs_pos.2.symm (by rw [hxs_val]; exact hxs_val_pos.2.symm), hxs_val]
    exact hq_bd

/-- Every polynomial `p ∈ InPiComp T` either vanishes on `[delta, 1]` or has two points in `[delta, 1]`
    whose absolute values satisfy `(3/8) * (1 - |p(x1)|/|p(x2)|) ≥ ((3/8)*(1 - delta))^(2^T)`. -/
theorem piComp_image_spread (T : Nat) {delta : Real} (hd0 : (0 : Real) < delta) (hd1 : delta < 1)
    {p : Poly} (hp : InPiComp T p) :
    (∃ x : Real, delta ≤ x ∧ x ≤ 1 ∧ p.eval x = 0) ∨
    (∃ x1 x2 : Real, delta ≤ x1 ∧ x1 ≤ 1 ∧ delta ≤ x2 ∧ x2 ≤ 1 ∧
      (0 : Real) < Real.abs (p.eval x1) ∧ Real.abs (p.eval x1) ≤ Real.abs (p.eval x2) ∧
      ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) ≤
        (3 / 8 : Real) * (1 - Real.abs (p.eval x1) / Real.abs (p.eval x2))) := by
  induction hp with
  | zero =>
    right
    refine ⟨delta, 1, Real.le_refl delta, hd1.1, hd1.1, Real.le_refl 1, ?_, ?_, ?_⟩
    · simp only [Poly.eval]
      have e : 0 + delta * (1 + delta * 0) = delta := by grind
      rw [e, Real.abs_of_nonneg hd0.1]; exact hd0
    · simp only [Poly.eval]
      have e1 : 0 + delta * (1 + delta * 0) = delta := by grind
      have e2 : (0 : Real) + 1 * (1 + 1 * 0) = 1 := by grind
      rw [e1, e2, Real.abs_of_nonneg hd0.1, Real.abs_of_nonneg Real.zero_lt_one.1]; exact hd1.1
    · simp only [Poly.eval, Nat.pow_zero]
      have e1 : 0 + delta * (1 + delta * 0) = delta := by grind
      have e2 : (0 : Real) + 1 * (1 + 1 * 0) = 1 := by grind
      rw [e1, e2, Real.abs_of_nonneg hd0.1, Real.abs_of_nonneg Real.zero_lt_one.1]
      have ediv : delta / 1 = delta := by
        change delta * Real.inv 1 = delta
        have h1 : (1 : Real) * Real.inv 1 = 1 := Real.mul_inv_cancel Real.zero_lt_one.2.symm
        have e : delta * Real.inv 1 = delta * (1 * Real.inv 1) := by grind
        rw [e, h1]; grind
      rw [ediv]
      change 1 * ((3 / 8 : Real) * (1 - delta)) ≤ (3 / 8 : Real) * (1 - delta)
      have e : 1 * ((3 / 8 : Real) * (1 - delta)) = (3 / 8 : Real) * (1 - delta) := by grind
      rw [e]; exact Real.le_refl _
  | @succ T q a b _ ih =>
    have hcomp_eval : ∀ x : Real, (Poly.comp [0, a, 0, b] q).eval x =
        a * q.eval x + b * (q.eval x) ^ 3 := fun x => by
      rw [Poly.eval_comp]; simp only [Poly.eval]; grind
    rcases ih with ⟨x0, hx0a, hx0b, hq0⟩ | ⟨x1, x2, hx1a, hx1b, hx2a, hx2b, hpos1, hle12, hspread⟩
    · left; refine ⟨x0, hx0a, hx0b, ?_⟩
      rw [hcomp_eval, hq0]; grind
    · -- Check if q vanishes somewhere on [delta, 1]
      by_cases hq_zero : ∃ x0 : Real, delta ≤ x0 ∧ x0 ≤ 1 ∧ q.eval x0 = 0
      · obtain ⟨x0, hx0a, hx0b, hqx0⟩ := hq_zero
        left; refine ⟨x0, hx0a, hx0b, ?_⟩
        rw [hcomp_eval, hqx0]; grind
      -- Helper: any value y between q(x1) and q(x2) is attained on [delta, 1] by poly_ivt!
      have hattain : ∀ y : Real,
          (q.eval x1 ≤ y ∧ y ≤ q.eval x2) ∨ (q.eval x2 ≤ y ∧ y ≤ q.eval x1) →
          ∃ x : Real, delta ≤ x ∧ x ≤ 1 ∧ q.eval x = y := by
        intro y hy
        let r_poly := Poly.sub q [y]
        have hr_eval : ∀ x, r_poly.eval x = q.eval x - y := fun x => by
          simp only [r_poly, Poly.eval_sub, Poly.eval]; grind
        have hsub_le : ∀ a b : Real, a ≤ b → a - b ≤ 0 := fun a b hab => by
          have hneg := Real.neg_le_neg (Real.le_iff_sub_nonneg.mp hab)
          have e1 : (-(b - a) : Real) = a - b := by grind
          have e2 : -(0 : Real) = 0 := by grind
          rwa [e1, e2] at hneg
        rcases Real.le_total x1 x2 with hx12 | hx21
        · rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
          · obtain ⟨x, hxa, hxb, hrx⟩ := poly_ivt r_poly hx12
              (by rw [hr_eval]; exact hsub_le _ _ hy1)
              (by rw [hr_eval]; exact Real.le_iff_sub_nonneg.mp hy2)
            rw [hr_eval] at hrx
            exact ⟨x, Real.le_trans hx1a hxa, Real.le_trans hxb hx2b, by grind⟩
          · obtain ⟨x, hxa, hxb, hrx⟩ := poly_ivt_ge r_poly hx12
              (by rw [hr_eval]; exact Real.le_iff_sub_nonneg.mp hy2)
              (by rw [hr_eval]; exact hsub_le _ _ hy1)
            rw [hr_eval] at hrx
            exact ⟨x, Real.le_trans hx1a hxa, Real.le_trans hxb hx2b, by grind⟩
        · rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
          · obtain ⟨x, hxa, hxb, hrx⟩ := poly_ivt_ge r_poly hx21
              (by rw [hr_eval]; exact Real.le_iff_sub_nonneg.mp hy2)
              (by rw [hr_eval]; exact hsub_le _ _ hy1)
            rw [hr_eval] at hrx
            exact ⟨x, Real.le_trans hx2a hxa, Real.le_trans hxb hx1b, by grind⟩
          · obtain ⟨x, hxa, hxb, hrx⟩ := poly_ivt r_poly hx21
              (by rw [hr_eval]; exact hsub_le _ _ hy1)
              (by rw [hr_eval]; exact Real.le_iff_sub_nonneg.mp hy2)
            rw [hr_eval] at hrx
            exact ⟨x, Real.le_trans hx2a hxa, Real.le_trans hxb hx1b, by grind⟩
      -- q(x1) and q(x2) must have the same sign (otherwise 0 is between them, contradicting hq_zero)
      let u := Real.abs (q.eval x1)
      let v := Real.abs (q.eval x2)
      -- Either ∀ y ∈ [u, v], a*y + b*y^3 = 0 for some y (then p vanishes on [delta, 1]),
      -- or a*y + b*y^3 has constant nonzero sign on [u, v]!
      have hattain_abs : ∀ y : Real, u ≤ y → y ≤ v →
          ∃ x : Real, delta ≤ x ∧ x ≤ 1 ∧ Real.abs (q.eval x) = y := by
        intro y hy1 hy2
        by_cases hs1 : 0 ≤ q.eval x1
        · have hs2 : 0 ≤ q.eval x2 := by
            exact Classical.byContradiction fun hnot => by
              have hlt := Real.not_le.mp hnot
              obtain ⟨x0, hx0a, hx0b, hqx0⟩ := hattain 0 (Or.inr ⟨hlt.1, hs1⟩)
              exact hq_zero ⟨x0, hx0a, hx0b, hqx0⟩
          have hu_eq : u = q.eval x1 := Real.abs_of_nonneg hs1
          have hv_eq : v = q.eval x2 := Real.abs_of_nonneg hs2
          rw [hu_eq] at hy1; rw [hv_eq] at hy2
          obtain ⟨x, hxa, hxb, hqx⟩ := hattain y (Or.inl ⟨hy1, hy2⟩)
          refine ⟨x, hxa, hxb, ?_⟩
          rw [hqx, Real.abs_of_nonneg (Real.le_trans hs1 hy1)]
        · have hs1' := (Real.not_le.mp hs1).1
          have hs2' : q.eval x2 ≤ 0 := by
            exact Classical.byContradiction fun hnot => by
              have hlt := Real.not_le.mp hnot
              obtain ⟨x0, hx0a, hx0b, hqx0⟩ := hattain 0 (Or.inl ⟨hs1', hlt.1⟩)
              exact hq_zero ⟨x0, hx0a, hx0b, hqx0⟩
          have hu_eq : u = -q.eval x1 := by change Real.abs (q.eval x1) = -q.eval x1; unfold Real.abs; simp [hs1]
          have hv_eq : v = -q.eval x2 := by
            have hnot2 : ¬ (0 : Real) ≤ q.eval x2 := fun h => by
              have hz : q.eval x2 = 0 := Real.le_antisymm hs2' h
              exact hq_zero ⟨x2, hx2a, hx2b, hz⟩
            change Real.abs (q.eval x2) = -q.eval x2; unfold Real.abs; simp [hnot2]
          have hny1 : q.eval x2 ≤ -y := by
            have hn := Real.neg_le_neg hy2; rw [hv_eq] at hn
            have e : -(-q.eval x2) = q.eval x2 := by grind
            rwa [e] at hn
          have hny2 : -y ≤ q.eval x1 := by
            have hn := Real.neg_le_neg hy1; rw [hu_eq] at hn
            have e : -(-q.eval x1) = q.eval x1 := by grind
            rwa [e] at hn
          obtain ⟨x, hxa, hxb, hqx⟩ := hattain (-y) (Or.inr ⟨hny1, hny2⟩)
          refine ⟨x, hxa, hxb, ?_⟩
          rw [hqx, Real.abs_neg, Real.abs_of_nonneg (Real.le_trans hpos1.1 hy1)]
      -- Check if g(y) = a*y + b*y^3 vanishes at some y ∈ [u, v]
      by_cases hg_zero : ∃ y : Real, u ≤ y ∧ y ≤ v ∧ a * y + b * y ^ 3 = 0
      · obtain ⟨y, hy1, hy2, hgy⟩ := hg_zero
        obtain ⟨x0, hx0a, hx0b, hqx0⟩ := hattain_abs y hy1 hy2
        left; refine ⟨x0, hx0a, hx0b, ?_⟩
        rw [hcomp_eval]
        by_cases hsign : 0 ≤ q.eval x0
        · rw [Real.abs_of_nonneg hsign] at hqx0; rw [hqx0, hgy]
        · have hneg : q.eval x0 = -y := by
            have habs : Real.abs (q.eval x0) = -q.eval x0 := by unfold Real.abs; simp [hsign]
            rw [habs] at hqx0; grind
          rw [hneg]
          have e : a * (-y) + b * (-y) ^ 3 = -(a * y + b * y ^ 3) := by grind
          rw [e, hgy]; grind
      · -- g never vanishes on [u, v], so either g > 0 on [u, v] or (-g) > 0 on [u, v]
        right
        have hstep_from : ∀ a' b' : Real,
            (∀ y, u ≤ y → y ≤ v → (0 : Real) < a' * y + b' * y ^ 3) →
            (∀ y, Real.abs (a' * y + b' * y ^ 3) = Real.abs (a * y + b * y ^ 3)) →
            ∃ x1' x2' : Real, delta ≤ x1' ∧ x1' ≤ 1 ∧ delta ≤ x2' ∧ x2' ≤ 1 ∧
              (0 : Real) < Real.abs ((Poly.comp [0, a, 0, b] q).eval x1') ∧
              Real.abs ((Poly.comp [0, a, 0, b] q).eval x1') ≤ Real.abs ((Poly.comp [0, a, 0, b] q).eval x2') ∧
              ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ (T + 1)) ≤
                (3 / 8 : Real) * (1 - Real.abs ((Poly.comp [0, a, 0, b] q).eval x1') /
                                      Real.abs ((Poly.comp [0, a, 0, b] q).eval x2')) := by
          intro a' b' hg' habs_eq
          obtain ⟨y1, y2, hy1a, hy1b, hy2a, hy2b, hg1_pos, hg12, h1step⟩ :=
            cubic_one_step_lower hpos1 hle12 hg'
          obtain ⟨x1', hx1'a, hx1'b, hqx1'⟩ := hattain_abs y1 hy1a hy1b
          obtain ⟨x2', hx2'a, hx2'b, hqx2'⟩ := hattain_abs y2 hy2a hy2b
          have heval_abs : ∀ x y : Real, Real.abs (q.eval x) = y →
              Real.abs ((Poly.comp [0, a, 0, b] q).eval x) = Real.abs (a * y + b * y ^ 3) := by
            intro x y hxy
            rw [hcomp_eval]
            by_cases hsign : 0 ≤ q.eval x
            · rw [Real.abs_of_nonneg hsign] at hxy; rw [hxy]
            · have hneg : q.eval x = -y := by
                have habs : Real.abs (q.eval x) = -q.eval x := by unfold Real.abs; simp [hsign]
                rw [habs] at hxy; grind
              rw [hneg]
              have e : a * (-y) + b * (-y) ^ 3 = -(a * y + b * y ^ 3) := by grind
              rw [e, Real.abs_neg]
          have ha1 : Real.abs ((Poly.comp [0, a, 0, b] q).eval x1') = a' * y1 + b' * y1 ^ 3 := by
            rw [heval_abs x1' y1 hqx1', ← habs_eq y1, Real.abs_of_nonneg hg1_pos.1]
          have ha2 : Real.abs ((Poly.comp [0, a, 0, b] q).eval x2') = a' * y2 + b' * y2 ^ 3 := by
            rw [heval_abs x2' y2 hqx2', ← habs_eq y2, Real.abs_of_nonneg (Real.le_trans hg1_pos.1 hg12)]
          refine ⟨x1', x2', hx1'a, hx1'b, hx2'a, hx2'b, ha1 ▸ hg1_pos, ha1 ▸ ha2 ▸ hg12, ?_⟩
          rw [ha1, ha2]
          have hpow : 2 ^ (T + 1) = 2 * (2 ^ T) := by rw [Nat.pow_succ]; omega
          rw [hpow, Real.pow_two_mul]
          have hbase_nn : 0 ≤ ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) :=
            Real.pow_nonneg (Real.mul_nonneg (Real.mul_nonneg Real.three_pos.1 (Real.inv_pos Real.eight_pos).1)
              (Real.le_iff_sub_nonneg.mp hd1.1)) _
          have hsq := Real.pow_le_pow hbase_nn hspread 2
          have h38_nn : 0 ≤ (3 / 8 : Real) := Real.mul_nonneg Real.three_pos.1 (Real.inv_pos Real.eight_pos).1
          have hstep' := Real.mul_le_mul_of_nonneg_left h1step h38_nn
          have eL : (3 / 8 : Real) * ((3 / 8 : Real) * (1 - u / v) ^ 2) = ((3 / 8 : Real) * (1 - u / v)) ^ 2 := by grind
          rw [eL] at hstep'
          exact Real.le_trans hsq hstep'
        by_cases hgu : (0 : Real) < a * u + b * u ^ 3
        · apply hstep_from a b _ (fun _ => rfl)
          intro y hy1 hy2
          exact Classical.byContradiction fun hnot => by
            have hle := Real.not_lt.mp hnot
            have hpa : 0 ≤ Poly.eval [0, a, 0, b] u := by
              simp only [Poly.eval]
              have e : 0 + u * (a + u * (0 + u * (b + u * 0))) = a * u + b * u ^ 3 := by grind
              rw [e]; exact hgu.1
            have hpb : Poly.eval [0, a, 0, b] y ≤ 0 := by
              simp only [Poly.eval]
              have e : 0 + y * (a + y * (0 + y * (b + y * 0))) = a * y + b * y ^ 3 := by grind
              rw [e]; exact hle
            obtain ⟨z, hz1, hz2, hgz⟩ := poly_ivt_ge [0, a, 0, b] hy1 hpa hpb
            simp only [Poly.eval] at hgz
            have e : 0 + z * (a + z * (0 + z * (b + z * 0))) = a * z + b * z ^ 3 := by grind
            rw [e] at hgz
            exact hg_zero ⟨z, hz1, Real.le_trans hz2 hy2, hgz⟩
        · have hgu_lt : a * u + b * u ^ 3 < 0 := by
            have hle := Real.not_lt.mp hgu
            exact ⟨hle, fun hz => hg_zero ⟨u, Real.le_refl u, hle12, hz⟩⟩
          apply hstep_from (-a) (-b) _ (fun y => by
            have e : (-a) * y + (-b) * y ^ 3 = -(a * y + b * y ^ 3) := by grind
            rw [e, Real.abs_neg])
          intro y hy1 hy2
          have hneg_u : (0 : Real) < (-a) * u + (-b) * u ^ 3 := by
            have hn := Real.neg_le_neg hgu_lt.1
            have e1 : -(a * u + b * u ^ 3) = (-a) * u + (-b) * u ^ 3 := by grind
            have e2 : -(0 : Real) = 0 := by grind
            rw [e1, e2] at hn
            exact ⟨hn, fun hz => hgu_lt.2 (by grind)⟩
          exact Classical.byContradiction fun hnot => by
            have hle := Real.not_lt.mp hnot
            have hpa : 0 ≤ Poly.eval [0, -a, 0, -b] u := by
              simp only [Poly.eval]
              have e : 0 + u * (-a + u * (0 + u * (-b + u * 0))) = (-a) * u + (-b) * u ^ 3 := by grind
              rw [e]; exact hneg_u.1
            have hpb : Poly.eval [0, -a, 0, -b] y ≤ 0 := by
              simp only [Poly.eval]
              have e : 0 + y * (-a + y * (0 + y * (-b + y * 0))) = (-a) * y + (-b) * y ^ 3 := by grind
              rw [e]; exact hle
            obtain ⟨z, hz1, hz2, hgz⟩ := poly_ivt_ge [0, -a, 0, -b] hy1 hpa hpb
            simp only [Poly.eval] at hgz
            have e : 0 + z * (-a + z * (0 + z * (-b + z * 0))) = -(a * z + b * z ^ 3) := by grind
            rw [e] at hgz
            exact hg_zero ⟨z, hz1, Real.le_trans hz2 hy2, by grind⟩

/-- **THEOREM 2 (Sharp Lower Bound on Cubic Compositions)**:
    For EVERY `T : Nat`, EVERY `0 < delta < 1`, EVERY `p ∈ InPiComp T`, and EVERY `eps : Real`,
    `UniformErrLe delta p eps → (4 / 3) * ((3 / 8) * (1 - delta))^(2^T) ≤ eps`. -/
theorem theorem_2_cubic_comp_lower_bound (T : Nat) {delta : Real}
    (hd0 : (0 : Real) < delta) (hd1 : delta < 1)
    {p : Poly} (hp : InPiComp T p) {eps : Real} (herr : UniformErrLe delta p eps) :
    (4 / 3 : Real) * ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) ≤ eps := by
  have h1md_nn : 0 ≤ 1 - delta := Real.le_iff_sub_nonneg.mp hd1.1
  have hbase_nn : 0 ≤ (3 / 8 : Real) * (1 - delta) :=
    Real.mul_nonneg (Real.mul_nonneg Real.three_pos.1 (Real.inv_pos Real.eight_pos).1) h1md_nn
  have h38_nn : 0 ≤ (3 / 8 : Real) := Real.mul_nonneg Real.three_pos.1 (Real.inv_pos Real.eight_pos).1
  have hbase_le : (3 / 8 : Real) * (1 - delta) ≤ 3 / 8 := by
    have h1md_le1 : 1 - delta ≤ 1 := by
      have s := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hd0.1)
      have e1 : (1 : Real) + -0 = 1 := by grind
      have e2 : (1 : Real) + -delta = 1 - delta := by grind
      rwa [e1, e2] at s
    have h1 := Real.mul_le_mul_of_nonneg_left h1md_le1 h38_nn
    have e : (3 / 8 : Real) * 1 = 3 / 8 := by grind
    rwa [e] at h1
  have hbound_le1 : (4 / 3 : Real) * ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) ≤ 1 := by
    have h2T : 1 ≤ 2 ^ T := Nat.pow_pos (by omega)
    have hpow_le : ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) ≤ 3 / 8 := by
      have h38_le1 : (3 / 8 : Real) ≤ 1 := by
        rw [Real.div_le_iff Real.eight_pos]
        exact Real.ofQ_le.mpr (by change (3 : Int) * (1 : Nat) ≤ (1 * 8 : Int) * (1 : Nat); omega)
      have h1 := Real.pow_le_pow hbase_nn hbase_le (2 ^ T)
      have hdec : ∀ k : Nat, 1 ≤ k → (3 / 8 : Real) ^ k ≤ 3 / 8 := by
        intro k hk; induction k with
        | zero => omega
        | succ k ihk =>
          cases k with
          | zero =>
            change 1 * (3 / 8 : Real) ≤ 3 / 8
            have e : 1 * (3 / 8 : Real) = 3 / 8 := by grind
            rw [e]; exact Real.le_refl _
          | succ k' =>
            have hprev := ihk (by omega)
            change (3 / 8 : Real) ^ (k' + 1) * (3 / 8 : Real) ≤ 3 / 8
            have hm := Real.mul_le_mul_of_nonneg_right hprev h38_nn
            have hm2 := Real.mul_le_mul_of_nonneg_left h38_le1 h38_nn
            have e : (3 / 8 : Real) * 1 = 3 / 8 := by grind
            rw [e] at hm2
            exact Real.le_trans hm hm2
      exact Real.le_trans h1 (hdec (2 ^ T) h2T)
    have h43_nn : 0 ≤ (4 / 3 : Real) := Real.mul_nonneg Real.four_pos.1 (Real.inv_pos Real.three_pos).1
    have h1 := Real.mul_le_mul_of_nonneg_left hpow_le h43_nn
    have h43_38 : (4 / 3 : Real) * (3 / 8 : Real) ≤ 1 := by
      have e : (4 / 3 : Real) * (3 / 8 : Real) = 4 / 8 := by
        change (4 * Real.inv 3) * (3 * Real.inv 8) = 4 * Real.inv 8
        have e1 : (4 * Real.inv 3) * (3 * Real.inv 8) = 4 * Real.inv 8 * (3 * Real.inv 3) := by grind
        rw [e1, Real.mul_inv_cancel Real.three_pos.2.symm]; grind
      rw [e, Real.div_le_iff Real.eight_pos]
      exact Real.ofQ_le.mpr (by change (4 : Int) * (1 : Nat) ≤ (1 * 8 : Int) * (1 : Nat); omega)
    exact Real.le_trans h1 h43_38
  by_cases heps1 : 1 ≤ eps
  · exact Real.le_trans hbound_le1 heps1
  have heps_lt1 : eps < 1 := Real.not_le.mp heps1
  rcases piComp_image_spread T hd0 hd1 hp with ⟨x0, hx0a, hx0b, hp0⟩ |
      ⟨x1, x2, hx1a, hx1b, hx2a, hx2b, hpos1, hle12, hspread⟩
  · have h1 := herr x0 (Or.inr ⟨hx0a, hx0b⟩)
    rw [signVal_pos (Real.lt_of_lt_of_le hd0 hx0a), hp0] at h1
    have e : (0 : Real) - 1 = -1 := by grind
    rw [e, Real.abs_neg, Real.abs_of_nonneg Real.zero_lt_one.1] at h1
    exact Real.le_trans hbound_le1 h1
  · have h1 := herr x1 (Or.inr ⟨hx1a, hx1b⟩)
    have h2 := herr x2 (Or.inr ⟨hx2a, hx2b⟩)
    rw [signVal_pos (Real.lt_of_lt_of_le hd0 hx1a)] at h1
    rw [signVal_pos (Real.lt_of_lt_of_le hd0 hx2a)] at h2
    have h1me_pos : (0 : Real) < 1 - eps := ⟨Real.le_iff_sub_nonneg.mp heps_lt1.1, fun hz => heps_lt1.2 (by grind)⟩
    have hp1_lo : 1 - eps ≤ p.eval x1 := by
      have := Real.add_le_add_right (Real.abs_le.mp h1).1 1
      have e1 : -eps + 1 = 1 - eps := by grind
      have e2 : p.eval x1 - 1 + 1 = p.eval x1 := by grind
      rwa [e1, e2] at this
    have hp2_lo : 1 - eps ≤ p.eval x2 := by
      have := Real.add_le_add_right (Real.abs_le.mp h2).1 1
      have e1 : -eps + 1 = 1 - eps := by grind
      have e2 : p.eval x2 - 1 + 1 = p.eval x2 := by grind
      rwa [e1, e2] at this
    have hp2_hi : p.eval x2 ≤ 1 + eps := by
      have := Real.add_le_add_right (Real.abs_le.mp h2).2 1
      have e1 : p.eval x2 - 1 + 1 = p.eval x2 := by grind
      have e2 : eps + 1 = 1 + eps := by grind
      rwa [e1, e2] at this
    have habs1 : Real.abs (p.eval x1) = p.eval x1 := Real.abs_of_nonneg (Real.le_trans h1me_pos.1 hp1_lo)
    have habs2 : Real.abs (p.eval x2) = p.eval x2 := Real.abs_of_nonneg (Real.le_trans h1me_pos.1 hp2_lo)
    rw [habs1] at hpos1 hle12 hspread
    rw [habs2] at hle12 hspread
    have h1pe_pos : (0 : Real) < 1 + eps := Real.one_add_pos (Real.le_trans (Real.abs_nonneg _) h1)
    have hrat_ge : (1 - eps) / (1 + eps) ≤ p.eval x1 / p.eval x2 := by
      rw [Real.le_div_iff (Real.lt_of_lt_of_le hpos1 hle12)]
      have hA := Real.mul_le_mul_of_nonneg_left hp2_hi h1me_pos.1
      have hB := Real.mul_le_mul_of_nonneg_right hp1_lo h1pe_pos.1
      have hAB : (1 - eps) * p.eval x2 ≤ p.eval x1 * (1 + eps) := Real.le_trans hA hB
      have hdiv := Real.div_le_div_of_nonneg_right hAB h1pe_pos
      have eL : (1 - eps) * p.eval x2 / (1 + eps) = (1 - eps) / (1 + eps) * p.eval x2 := by
        change ((1 - eps) * p.eval x2) * Real.inv (1 + eps) = ((1 - eps) * Real.inv (1 + eps)) * p.eval x2
        grind
      have eR : p.eval x1 * (1 + eps) / (1 + eps) = p.eval x1 := Real.mul_div_cancel h1pe_pos.2.symm
      rwa [eL, eR] at hdiv
    -- Wait: let's make hrat_ge super clean:
    have heps_nn : 0 ≤ eps := Real.le_trans (Real.abs_nonneg _) h1
    have hgap_le : 1 - p.eval x1 / p.eval x2 ≤ 2 * eps := by
      have hsub := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hrat_ge)
      have e1 : 1 - (1 - eps) / (1 + eps) = (2 * eps) / (1 + eps) := by
        change 1 - (1 - eps) * Real.inv (1 + eps) = (2 * eps) * Real.inv (1 + eps)
        have hinv := Real.mul_inv_cancel h1pe_pos.2.symm
        have e2 : 1 - (1 - eps) * Real.inv (1 + eps) =
                  (1 + eps) * Real.inv (1 + eps) - (1 - eps) * Real.inv (1 + eps) := by rw [hinv]
        rw [e2]; grind
      have e1' : 1 + -((1 - eps) / (1 + eps)) = 1 - (1 - eps) / (1 + eps) := by grind
      have e2' : 1 + -(p.eval x1 / p.eval x2) = 1 - p.eval x1 / p.eval x2 := by grind
      rw [e1', e2', e1] at hsub
      have h2' : (2 * eps) / (1 + eps) ≤ 2 * eps := by
        rw [Real.div_le_iff h1pe_pos]
        have h1_le : (1 : Real) ≤ 1 + eps := by
          have s := Real.add_le_add (Real.le_refl (1 : Real)) heps_nn
          have e0 : (1 : Real) + 0 = 1 := by grind
          rwa [e0] at s
        have hm := Real.mul_le_mul_of_nonneg_left h1_le (Real.mul_nonneg Real.two_pos.1 heps_nn)
        have e0 : 2 * eps * 1 = 2 * eps := by grind
        rwa [e0] at hm
      exact Real.le_trans hsub h2'
    -- Combine: ((3/8)*(1-delta))^(2^T) ≤ (3/8)*(1 - p(x1)/p(x2)) ≤ (3/8)*(2*eps) = (3/4)*eps
    -- Multiply by 4/3: (4/3)*((3/8)*(1-delta))^(2^T) ≤ eps!
    have h38_nn : 0 ≤ (3 / 8 : Real) := Real.mul_nonneg Real.three_pos.1 (Real.inv_pos Real.eight_pos).1
    have hstep := Real.le_trans hspread (Real.mul_le_mul_of_nonneg_left hgap_le h38_nn)
    have h43_nn : 0 ≤ (4 / 3 : Real) := Real.mul_nonneg Real.four_pos.1 (Real.inv_pos Real.three_pos).1
    have hfin := Real.mul_le_mul_of_nonneg_left hstep h43_nn
    have eR : (4 / 3 : Real) * ((3 / 8 : Real) * (2 * eps)) = eps := by
      change (4 * Real.inv 3) * ((3 * Real.inv 8) * (2 * eps)) = eps
      have e : (4 * Real.inv 3) * ((3 * Real.inv 8) * (2 * eps)) =
               eps * (3 * Real.inv 3) * (8 * Real.inv 8) := by grind
      rw [e, Real.mul_inv_cancel Real.three_pos.2.symm, Real.mul_inv_cancel Real.eight_pos.2.symm]; grind
    rwa [eR] at hfin

/-! ============================================================================
    PART 6: Theorem 3 — Explicit 3-Matmul Quartic-Order Circuit & Upper Bound
    ============================================================================ -/

theorem Real.five_pos : (0 : Real) < 5 := Real.ofNat_pos (by omega : 0 < 5)

theorem InPiComp_to_InPiStar_eval {T : Nat} {p : Poly} (hp : InPiComp T p) :
    ∃ p' : Poly, InPiStar (2 * T) p' ∧ ∀ x, p'.eval x = p.eval x := by
  induction hp with
  | zero =>
    refine ⟨[0, 1], ⟨[[1], [0, 1]], SLPStepFrom.base, LinComb.mem (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
            fun _ => rfl⟩
  | @succ T q a b _ ih =>
    obtain ⟨q', hq'star, hq'eval⟩ := ih
    obtain ⟨cub, hcub_star, hcub_eval⟩ := InPiStar_cubic a b
    obtain ⟨r, hr_star, hr_eval⟩ := InPiStar_comp_eval hcub_star hq'star
    have hmul : 2 + 2 * T = 2 * (T + 1) := by omega
    rw [hmul] at hr_star
    refine ⟨r, hr_star, fun x => ?_⟩
    rw [hr_eval x, hcub_eval, hq'eval x, Poly.eval_comp]
    simp only [Poly.eval]; grind

/-- Explicit 3-matrix-multiplication circuit computing `P8(x) = 2 * P((1 + x) / 2) - 1`,
    where `P(u) = -5*u^8 + 40*u^6 - 64*u^5 + 30*u^4`. -/
theorem InPiStar_P8 :
    ∃ p8 : Poly, InPiStar 3 p8 ∧
      ∀ x : Real, let u := (1 + x) / 2
        p8.eval x = 2 * (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4) - 1 := by
  let oneP : Poly := [1]
  let xP : Poly := [0, 1]
  let ps0 : List Poly := [oneP, xP]
  have s0 : SLPStepFrom [0, 1] 0 ps0 := SLPStepFrom.base
  have lc1_0 : LinComb ps0 oneP := LinComb.mem List.mem_cons_self
  have lcx_0 : LinComb ps0 xP := LinComb.mem (List.mem_cons_of_mem _ List.mem_cons_self)
  let half : Real := Real.inv 2
  let uP : Poly := Poly.add (Poly.smul half oneP) (Poly.smul half xP)
  have lcu_0 : LinComb ps0 uP := LinComb.add (LinComb.smul half lc1_0) (LinComb.smul half lcx_0)
  -- Step 1: y = u * u
  let yP : Poly := Poly.mul uP uP
  let ps1 : List Poly := yP :: ps0
  have s1 : SLPStepFrom [0, 1] 1 ps1 := SLPStepFrom.mul s0 lcu_0 lcu_0
  have lcy_1 : LinComb ps1 yP := LinComb.mem List.mem_cons_self
  have lcu_1 : LinComb ps1 uP := LinComb.mono (fun _ h => List.mem_cons_of_mem _ h) lcu_0
  have lc1_1 : LinComb ps1 oneP := LinComb.mono (fun _ h => List.mem_cons_of_mem _ h) lc1_0
  -- Step 2: w = y * y
  let wP : Poly := Poly.mul yP yP
  let ps2 : List Poly := wP :: ps1
  have s2 : SLPStepFrom [0, 1] 2 ps2 := SLPStepFrom.mul s1 lcy_1 lcy_1
  have lcw_2 : LinComb ps2 wP := LinComb.mem List.mem_cons_self
  have lcy_2 : LinComb ps2 yP := LinComb.mono (fun _ h => List.mem_cons_of_mem _ h) lcy_1
  have lcu_2 : LinComb ps2 uP := LinComb.mono (fun _ h => List.mem_cons_of_mem _ h) lcu_1
  have lc1_2 : LinComb ps2 oneP := LinComb.mono (fun _ h => List.mem_cons_of_mem _ h) lc1_1
  -- Step 3: z = (w - 2*y - (32/5)*u) * (w - 6*y + (96/5)*u)
  let f1P : Poly := Poly.add (Poly.add wP (Poly.smul (-2) yP)) (Poly.smul (-(32 / 5 : Real)) uP)
  let f2P : Poly := Poly.add (Poly.add wP (Poly.smul (-6) yP)) (Poly.smul (96 / 5 : Real) uP)
  have lcf1 : LinComb ps2 f1P :=
    LinComb.add (LinComb.add lcw_2 (LinComb.smul (-2) lcy_2)) (LinComb.smul (-(32 / 5 : Real)) lcu_2)
  have lcf2 : LinComb ps2 f2P :=
    LinComb.add (LinComb.add lcw_2 (LinComb.smul (-6) lcy_2)) (LinComb.smul (96 / 5 : Real) lcu_2)
  let zP : Poly := Poly.mul f1P f2P
  let ps3 : List Poly := zP :: ps2
  have s3 : SLPStepFrom [0, 1] 3 ps3 := SLPStepFrom.mul s2 lcf1 lcf2
  have lcz_3 : LinComb ps3 zP := LinComb.mem List.mem_cons_self
  have lcw_3 : LinComb ps3 wP := LinComb.mono (fun _ h => List.mem_cons_of_mem _ h) lcw_2
  have lcy_3 : LinComb ps3 yP := LinComb.mono (fun _ h => List.mem_cons_of_mem _ h) lcy_2
  have lc1_3 : LinComb ps3 oneP := LinComb.mono (fun _ h => List.mem_cons_of_mem _ h) lc1_2
  -- Output: -10*z + 180*w - (6144/5)*y - 1
  let outP : Poly := Poly.add (Poly.add (Poly.add (Poly.smul (-10) zP) (Poly.smul 180 wP))
                                        (Poly.smul (-(6144 / 5 : Real)) yP))
                              (Poly.smul (-1) oneP)
  have lcout : LinComb ps3 outP :=
    LinComb.add (LinComb.add (LinComb.add (LinComb.smul (-10) lcz_3) (LinComb.smul 180 lcw_3))
                             (LinComb.smul (-(6144 / 5 : Real)) lcy_3))
                (LinComb.smul (-1) lc1_3)
  refine ⟨outP, ⟨ps3, s3, lcout⟩, fun x => ?_⟩
  let u := (1 + x) / 2
  have hu : uP.eval x = u := by
    simp only [uP, oneP, xP, half, u, Poly.eval_add, Poly.eval_smul, Poly.eval]
    change Real.inv 2 * (1 + x * 0) + Real.inv 2 * (0 + x * (1 + x * 0)) = (1 + x) * Real.inv 2
    grind
  have hy : yP.eval x = u ^ 2 := by simp only [yP, Poly.eval_mul, hu]; grind
  have hw : wP.eval x = u ^ 4 := by simp only [wP, Poly.eval_mul, hy]; grind
  have h5 : (5 : Real) * Real.inv 5 = 1 := Real.mul_inv_cancel Real.five_pos.2.symm
  have hz : zP.eval x = u ^ 8 - 8 * u ^ 6 + (64 / 5 : Real) * u ^ 5 + 12 * u ^ 4 - (3072 / 25 : Real) * u ^ 2 := by
    simp only [zP, f1P, f2P, Poly.eval_mul, Poly.eval_add, Poly.eval_smul, hw, hy, hu]
    change (u ^ 4 + -2 * u ^ 2 + -(32 * Real.inv 5) * u) * (u ^ 4 + -6 * u ^ 2 + 96 * Real.inv 5 * u) =
           u ^ 8 - 8 * u ^ 6 + 64 * Real.inv 5 * u ^ 5 + 12 * u ^ 4 - 3072 * Real.inv 25 * u ^ 2
    have h25 : Real.inv 25 = Real.inv 5 * Real.inv 5 := by
      have h25ne : (25 : Real) ≠ 0 := (Real.ofNat_pos (by omega : 0 < 25)).2.symm
      have hp : (25 : Real) * (Real.inv 5 * Real.inv 5) = 1 := by
        have e : (25 : Real) * (Real.inv 5 * Real.inv 5) = (5 * Real.inv 5) * (5 * Real.inv 5) := by grind
        rw [e, h5]; grind
      calc Real.inv 25 = Real.inv 25 * 1 := by grind
        _ = Real.inv 25 * ((25 : Real) * (Real.inv 5 * Real.inv 5)) := by rw [hp]
        _ = ((25 : Real) * Real.inv 25) * (Real.inv 5 * Real.inv 5) := by grind
        _ = 1 * (Real.inv 5 * Real.inv 5) := by rw [Real.mul_inv_cancel h25ne]
        _ = Real.inv 5 * Real.inv 5 := by grind
    rw [h25]; grind
  simp only [outP, oneP, Poly.eval_add, Poly.eval_smul, Poly.eval, hz, hw, hy]
  change -10 * (u ^ 8 - 8 * u ^ 6 + 64 * Real.inv 5 * u ^ 5 + 12 * u ^ 4 - 3072 * Real.inv 25 * u ^ 2) +
         180 * u ^ 4 + -(6144 * Real.inv 5) * u ^ 2 + -1 * (1 + x * 0) =
         2 * (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4) - 1
  have h25 : (10 : Real) * (3072 * Real.inv 25) = 6144 * Real.inv 5 := by
    have h25ne : (25 : Real) ≠ 0 := (Real.ofNat_pos (by omega : 0 < 25)).2.symm
    have hmul : (10 * (3072 * Real.inv 25)) * 25 = (6144 * Real.inv 5) * 25 := by
      have eL : 10 * (3072 * Real.inv 25) * 25 = 30720 * (25 * Real.inv 25) := by grind
      have eR : 6144 * Real.inv 5 * 25 = 30720 * (5 * Real.inv 5) := by grind
      rw [eL, eR, Real.mul_inv_cancel h25ne, h5]
    have hfin := congrArg (fun z => z / 25) hmul
    rwa [Real.mul_div_cancel h25ne, Real.mul_div_cancel h25ne] at hfin
  have h10_64 : (-10 : Real) * (64 * Real.inv 5) = -128 := by
    have e : (-10 : Real) * (64 * Real.inv 5) = -128 * (5 * Real.inv 5) := by grind
    rw [e, h5]; grind
  have e : -10 * (u ^ 8 - 8 * u ^ 6 + 64 * Real.inv 5 * u ^ 5 + 12 * u ^ 4 - 3072 * Real.inv 25 * u ^ 2) +
           180 * u ^ 4 + -(6144 * Real.inv 5) * u ^ 2 + -1 * (1 + x * 0) =
           -10 * u ^ 8 + 80 * u ^ 6 + (-10 * (64 * Real.inv 5)) * u ^ 5 + 60 * u ^ 4 +
           (10 * (3072 * Real.inv 25) - 6144 * Real.inv 5) * u ^ 2 - 1 := by grind
  rw [e, h10_64, h25]; grind

/-- Quartic contraction of `P(u) = -5*u^8 + 40*u^6 - 64*u^5 + 30*u^4` on `[0, 1/8]` and `[7/8, 1]`. -/
theorem P8_quartic_contraction {u : Real} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 8) :
    let P := fun t : Real => -5 * t ^ 8 + 40 * t ^ 6 - 64 * t ^ 5 + 30 * t ^ 4
    0 ≤ P u ∧ P u ≤ 64 * u ^ 4 ∧
    0 ≤ 1 - P (1 - u) ∧ 1 - P (1 - u) ≤ 64 * u ^ 4 := by
  have hu_le1 : u ≤ 1 := by
    have h18 : (1 / 8 : Real) ≤ 1 := by
      rw [Real.div_le_iff Real.eight_pos]
      exact Real.ofQ_le.mpr (by change (1 : Int) * (1 : Nat) ≤ (1 * 8 : Int) * (1 : Nat); omega)
    exact Real.le_trans hu1 h18
  have h8u : 8 * u ≤ 1 := by
    have h1 := Real.mul_le_mul_of_nonneg_left hu1 Real.eight_pos.1
    have e : (8 : Real) * (1 / 8) = 1 := by
      change 8 * (1 * Real.inv 8) = 1
      have e1 : 8 * (1 * Real.inv 8) = 8 * Real.inv 8 := by grind
      rw [e1, Real.mul_inv_cancel Real.eight_pos.2.symm]
    rwa [e] at h1
  have hu2_le : u ^ 2 ≤ 1 / 64 := by
    have h := Real.pow_le_pow hu0 hu1 2
    have e : (1 / 8 : Real) ^ 2 = 1 / 64 := by
      have h64ne : (64 : Real) ≠ 0 := (Real.ofNat_pos (by omega : 0 < 64)).2.symm
      have hp : (64 : Real) * (Real.inv 8 * Real.inv 8) = 1 := by
        have e1 : (64 : Real) * (Real.inv 8 * Real.inv 8) = (8 * Real.inv 8) * (8 * Real.inv 8) := by grind
        rw [e1, Real.mul_inv_cancel Real.eight_pos.2.symm]; grind
      change (1 * Real.inv 8) ^ 2 = 1 * Real.inv 64
      have hinv64 : Real.inv 64 = Real.inv 8 * Real.inv 8 := by
        calc Real.inv 64 = Real.inv 64 * 1 := by grind
          _ = Real.inv 64 * (64 * (Real.inv 8 * Real.inv 8)) := by rw [hp]
          _ = (64 * Real.inv 64) * (Real.inv 8 * Real.inv 8) := by grind
          _ = 1 * (Real.inv 8 * Real.inv 8) := by rw [Real.mul_inv_cancel h64ne]
          _ = Real.inv 8 * Real.inv 8 := by grind
      rw [hinv64]; grind
    rwa [e] at h
  have h64u2 : 64 * u ^ 2 ≤ 1 := by
    have h64pos : (0 : Real) < 64 := Real.ofNat_pos (by omega : 0 < 64)
    have h1 := Real.mul_le_mul_of_nonneg_left hu2_le h64pos.1
    have e : (64 : Real) * (1 / 64) = 1 := by
      change 64 * (1 * Real.inv 64) = 1
      have e1 : 64 * (1 * Real.inv 64) = 64 * Real.inv 64 := by grind
      rw [e1, Real.mul_inv_cancel h64pos.2.symm]
    rwa [e] at h1
  have hu3_le1 : u ^ 3 ≤ 1 := by
    have h := Real.pow_le_pow hu0 hu_le1 3
    have e : (1 : Real) ^ 3 = 1 := by grind
    rwa [e] at h
  have hu4_le1 : u ^ 4 ≤ 1 := by
    have h := Real.pow_le_pow hu0 hu_le1 4
    have e : (1 : Real) ^ 4 = 1 := by grind
    rwa [e] at h
  have hu4_nn : 0 ≤ u ^ 4 := Real.pow_nonneg hu0 4
  have hu2_nn : 0 ≤ u ^ 2 := Real.pow_nonneg hu0 2
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 0 ≤ P(u) = u^4 * (30 - 64*u + 40*u^2 - 5*u^4)
    have e : -5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4 =
             u ^ 4 * (17 + 8 * (1 - 8 * u) + 40 * u ^ 2 + 5 * (1 - u ^ 4)) := by grind
    rw [e]
    have h17 : (0 : Real) ≤ 17 := (Real.ofNat_pos (by omega : 0 < 17)).1
    have h40 : (0 : Real) ≤ 40 := (Real.ofNat_pos (by omega : 0 < 40)).1
    have s := Real.add_le_add (Real.add_le_add (Real.add_le_add h17
      (Real.mul_nonneg Real.eight_pos.1 (Real.le_iff_sub_nonneg.mp h8u)))
      (Real.mul_nonneg h40 hu2_nn))
      (Real.mul_nonneg Real.five_pos.1 (Real.le_iff_sub_nonneg.mp hu4_le1))
    have e0 : (0 : Real) + 0 + 0 + 0 = 0 := by grind
    rw [e0] at s
    exact Real.mul_nonneg hu4_nn s
  · -- P(u) ≤ 64 * u^4: 64*u^4 - P(u) = u^4 * (34 + 64*u + 5*u^4 - 40*u^2) ≥ 0 since 40*u^2 ≤ 64*u^2 ≤ 1 ≤ 34
    have e : 64 * u ^ 4 - (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4) =
             u ^ 4 * (33 + (1 - 64 * u ^ 2) + 24 * u ^ 2 + 64 * u + 5 * u ^ 4) := by grind
    rw [Real.le_iff_sub_nonneg, e]
    have h33 : (0 : Real) ≤ 33 := (Real.ofNat_pos (by omega : 0 < 33)).1
    have h24 : (0 : Real) ≤ 24 := (Real.ofNat_pos (by omega : 0 < 24)).1
    have h64 : (0 : Real) ≤ 64 := (Real.ofNat_pos (by omega : 0 < 64)).1
    have s := Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add h33
      (Real.le_iff_sub_nonneg.mp h64u2))
      (Real.mul_nonneg h24 hu2_nn))
      (Real.mul_nonneg h64 hu0))
      (Real.mul_nonneg Real.five_pos.1 hu4_nn)
    have e0 : (0 : Real) + 0 + 0 + 0 + 0 = 0 := by grind
    rw [e0] at s
    exact Real.mul_nonneg hu4_nn s
  · -- 0 ≤ 1 - P(1 - u) = u^4 * (40 - 104*u + 100*u^2 - 40*u^3 + 5*u^4)
    -- 104*u = 13*(8*u) ≤ 13, 40*u^3 = 5*(8*u)*u^2 ≤ 5, so 40 - 104*u - 40*u^3 ≥ 22!
    -- Even simpler: 40 - 104*u - 40*u^3 = 13*(1 - 8*u) + 27 - 40*u^3? Wait: 40*u^3 ≤ 40*(1/8)*1 = 5!
    -- Actually 40*u^3 = 5*(8*u)*u^2 ≤ 5*1*1 = 5!
    have h40u3 : 40 * u ^ 3 ≤ 5 := by
      have hu2_le1 : u ^ 2 ≤ 1 := by
        have h := Real.pow_le_pow hu0 hu_le1 2
        have e1 : (1 : Real) ^ 2 = 1 := by grind
        rwa [e1] at h
      have h1 : 8 * u * u ^ 2 ≤ 1 * 1 := by
        have hm1 := Real.mul_le_mul_of_nonneg_right h8u hu2_nn
        have hm2 := Real.mul_le_mul_of_nonneg_left hu2_le1 Real.zero_lt_one.1
        exact Real.le_trans hm1 hm2
      have h2 := Real.mul_le_mul_of_nonneg_left h1 Real.five_pos.1
      have eL : 5 * (8 * u * u ^ 2) = 40 * u ^ 3 := by grind
      have eR : (5 : Real) * (1 * 1) = 5 := by grind
      rwa [eL, eR] at h2
    have e : 1 - (-5 * (1 - u) ^ 8 + 40 * (1 - u) ^ 6 - 64 * (1 - u) ^ 5 + 30 * (1 - u) ^ 4) =
             u ^ 4 * (22 + 13 * (1 - 8 * u) + 100 * u ^ 2 + (5 - 40 * u ^ 3) + 5 * u ^ 4) := by grind
    rw [e]
    have h22 : (0 : Real) ≤ 22 := (Real.ofNat_pos (by omega : 0 < 22)).1
    have h13 : (0 : Real) ≤ 13 := (Real.ofNat_pos (by omega : 0 < 13)).1
    have h100 : (0 : Real) ≤ 100 := (Real.ofNat_pos (by omega : 0 < 100)).1
    have s := Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add h22
      (Real.mul_nonneg h13 (Real.le_iff_sub_nonneg.mp h8u)))
      (Real.mul_nonneg h100 hu2_nn))
      (Real.le_iff_sub_nonneg.mp h40u3))
      (Real.mul_nonneg Real.five_pos.1 hu4_nn)
    have e0 : (0 : Real) + 0 + 0 + 0 + 0 = 0 := by grind
    rw [e0] at s
    exact Real.mul_nonneg hu4_nn s
  · -- 1 - P(1 - u) ≤ 64 * u^4:
    -- 64*u^4 - (1 - P(1 - u)) = u^4 * (24 + 104*u - 100*u^2 + 40*u^3 - 5*u^4)
    -- Since 100*u^2 ≤ 128*u^2 = 2*(64*u^2) ≤ 2 and 5*u^4 ≤ 5: 24 - 2 - 5 = 17 ≥ 0!
    have e : 64 * u ^ 4 - (1 - (-5 * (1 - u) ^ 8 + 40 * (1 - u) ^ 6 - 64 * (1 - u) ^ 5 + 30 * (1 - u) ^ 4)) =
             u ^ 4 * (17 + 2 * (1 - 64 * u ^ 2) + 28 * u ^ 2 + 104 * u + 40 * u ^ 3 + 5 * (1 - u ^ 4)) := by grind
    rw [Real.le_iff_sub_nonneg, e]
    have h17 : (0 : Real) ≤ 17 := (Real.ofNat_pos (by omega : 0 < 17)).1
    have h28 : (0 : Real) ≤ 28 := (Real.ofNat_pos (by omega : 0 < 28)).1
    have h104 : (0 : Real) ≤ 104 := (Real.ofNat_pos (by omega : 0 < 104)).1
    have h40 : (0 : Real) ≤ 40 := (Real.ofNat_pos (by omega : 0 < 40)).1
    have s := Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add (Real.add_le_add h17
      (Real.mul_nonneg Real.two_pos.1 (Real.le_iff_sub_nonneg.mp h64u2)))
      (Real.mul_nonneg h28 hu2_nn))
      (Real.mul_nonneg h104 hu0))
      (Real.mul_nonneg h40 (Real.pow_nonneg hu0 3)))
      (Real.mul_nonneg Real.five_pos.1 (Real.le_iff_sub_nonneg.mp hu4_le1))
    have e0 : (0 : Real) + 0 + 0 + 0 + 0 + 0 = 0 := by grind
    rw [e0] at s
    exact Real.mul_nonneg hu4_nn s

/-- Iterating `P8` `k` times uses `3 * k` matrix multiplications and achieves error
    `(1/2) * (1/2)^(4^k)` on `[-1, -3/4] ∪ [3/4, 1]`. -/
theorem P8_iter_bound (k : Nat) :
    ∃ p : Poly, InPiStar (3 * k) p ∧
      (∀ x : Real, 3 / 4 ≤ x → x ≤ 1 →
        1 - (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) ≤ p.eval x ∧ p.eval x ≤ 1) ∧
      (∀ x : Real, -1 ≤ x → x ≤ -(3 / 4 : Real) →
        -1 ≤ p.eval x ∧ p.eval x ≤ -1 + (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k)) := by
  induction k with
  | zero =>
    refine ⟨[0, 1], ⟨[[1], [0, 1]], SLPStepFrom.base, LinComb.mem (List.mem_cons_of_mem _ List.mem_cons_self)⟩, ?_, ?_⟩
    · intro x hx1 hx2
      simp only [Poly.eval, Nat.pow_zero]
      have ex : 0 + x * (1 + x * 0) = x := by grind
      have e1 : 1 - (1 / 2 : Real) * (1 / 2 : Real) ^ 1 = 3 / 4 := by
        change 1 - (1 * Real.inv 2) * (1 * (1 * Real.inv 2)) = 3 * Real.inv 4
        have h4 : (4 : Real) * Real.inv 4 = 1 := Real.mul_inv_cancel Real.four_pos.2.symm
        have h2 : (2 : Real) * Real.inv 2 = 1 := Real.mul_inv_cancel Real.two_pos.2.symm
        have hinv4 : Real.inv 4 = Real.inv 2 * Real.inv 2 := by
          have hp : (4 : Real) * (Real.inv 2 * Real.inv 2) = 1 := by
            have e : (4 : Real) * (Real.inv 2 * Real.inv 2) = (2 * Real.inv 2) * (2 * Real.inv 2) := by grind
            rw [e, h2]; grind
          calc Real.inv 4 = Real.inv 4 * 1 := by grind
            _ = Real.inv 4 * (4 * (Real.inv 2 * Real.inv 2)) := by rw [hp]
            _ = (4 * Real.inv 4) * (Real.inv 2 * Real.inv 2) := by grind
            _ = 1 * (Real.inv 2 * Real.inv 2) := by rw [h4]
            _ = Real.inv 2 * Real.inv 2 := by grind
        rw [hinv4]
        have e2 : 1 - (1 * Real.inv 2) * (1 * (1 * Real.inv 2)) =
                  (2 * Real.inv 2) * (2 * Real.inv 2) - Real.inv 2 * Real.inv 2 := by rw [h2]; grind
        rw [e2]; grind
      rw [ex, e1]; exact ⟨hx1, hx2⟩
    · intro x hx1 hx2
      simp only [Poly.eval, Nat.pow_zero]
      have ex : 0 + x * (1 + x * 0) = x := by grind
      have e1 : -1 + (1 / 2 : Real) * (1 / 2 : Real) ^ 1 = -(3 / 4 : Real) := by
        change -1 + (1 * Real.inv 2) * (1 * (1 * Real.inv 2)) = -(3 * Real.inv 4)
        have h4 : (4 : Real) * Real.inv 4 = 1 := Real.mul_inv_cancel Real.four_pos.2.symm
        have h2 : (2 : Real) * Real.inv 2 = 1 := Real.mul_inv_cancel Real.two_pos.2.symm
        have hinv4 : Real.inv 4 = Real.inv 2 * Real.inv 2 := by
          have hp : (4 : Real) * (Real.inv 2 * Real.inv 2) = 1 := by
            have e : (4 : Real) * (Real.inv 2 * Real.inv 2) = (2 * Real.inv 2) * (2 * Real.inv 2) := by grind
            rw [e, h2]; grind
          calc Real.inv 4 = Real.inv 4 * 1 := by grind
            _ = Real.inv 4 * (4 * (Real.inv 2 * Real.inv 2)) := by rw [hp]
            _ = (4 * Real.inv 4) * (Real.inv 2 * Real.inv 2) := by grind
            _ = 1 * (Real.inv 2 * Real.inv 2) := by rw [h4]
            _ = Real.inv 2 * Real.inv 2 := by grind
        rw [hinv4]
        have e2 : -1 + (1 * Real.inv 2) * (1 * (1 * Real.inv 2)) =
                  -((2 * Real.inv 2) * (2 * Real.inv 2)) + Real.inv 2 * Real.inv 2 := by rw [h2]; grind
        rw [e2]; grind
      rw [ex, e1]; exact ⟨hx1, hx2⟩
  | succ k ih =>
    obtain ⟨q, hq_star, hq_pos, hq_neg⟩ := ih
    obtain ⟨p8, hp8_star, hp8_eval⟩ := InPiStar_P8
    obtain ⟨r, hr_star, hr_eval⟩ := InPiStar_comp_eval hp8_star hq_star
    have hmul : 3 + 3 * k = 3 * (k + 1) := by omega
    rw [hmul] at hr_star
    let vk : Real := (1 / 4 : Real) * (1 / 2 : Real) ^ (4 ^ k)
    have hvk_le : vk ≤ 1 / 8 := by
      have hhalf_nn : 0 ≤ (1 / 2 : Real) := Real.mul_nonneg Real.zero_lt_one.1 (Real.inv_pos Real.two_pos).1
      have hhalf_le : (1 / 2 : Real) ≤ 1 := by
        rw [Real.div_le_iff Real.two_pos]
        exact Real.ofQ_le.mpr (by change (1 : Int) * (1 : Nat) ≤ (1 * 2 : Int) * (1 : Nat); omega)
      have h4k : 1 ≤ 4 ^ k := Nat.pow_pos (by omega)
      have hpow_le : (1 / 2 : Real) ^ (4 ^ k) ≤ 1 / 2 := by
        have hdec : ∀ n : Nat, 1 ≤ n → (1 / 2 : Real) ^ n ≤ 1 / 2 := by
          intro n hn; induction n with
          | zero => omega
          | succ n ihn =>
            cases n with
            | zero =>
              change 1 * (1 / 2 : Real) ≤ 1 / 2
              have e : 1 * (1 / 2 : Real) = 1 / 2 := by grind
              rw [e]; exact Real.le_refl _
            | succ n' =>
              have hp := ihn (by omega)
              change (1 / 2 : Real) ^ (n' + 1) * (1 / 2 : Real) ≤ 1 / 2
              have hm := Real.mul_le_mul_of_nonneg_right hp hhalf_nn
              have hm2 := Real.mul_le_mul_of_nonneg_left hhalf_le hhalf_nn
              have e : (1 / 2 : Real) * 1 = 1 / 2 := by grind
              rw [e] at hm2
              exact Real.le_trans hm hm2
        exact hdec (4 ^ k) h4k
      have h14_nn : 0 ≤ (1 / 4 : Real) := Real.mul_nonneg Real.zero_lt_one.1 (Real.inv_pos Real.four_pos).1
      have h1 := Real.mul_le_mul_of_nonneg_left hpow_le h14_nn
      have e : (1 / 4 : Real) * (1 / 2 : Real) = 1 / 8 := by
        have h8ne : (8 : Real) ≠ 0 := Real.eight_pos.2.symm
        have hmul' : ((1 / 4 : Real) * (1 / 2 : Real)) * 8 = (1 / 8 : Real) * 8 := by
          rw [Real.div_mul_cancel h8ne]
          change (1 * Real.inv 4 * (1 * Real.inv 2)) * 8 = 1
          have e1 : 1 * Real.inv 4 * (1 * Real.inv 2) * 8 = (4 * Real.inv 4) * (2 * Real.inv 2) := by grind
          rw [e1, Real.mul_inv_cancel Real.four_pos.2.symm, Real.mul_inv_cancel Real.two_pos.2.symm]; grind
        have hfin := congrArg (fun z => z / 8) hmul'
        rwa [Real.mul_div_cancel h8ne, Real.mul_div_cancel h8ne] at hfin
      rwa [e] at h1
    have h64vk4 : 64 * vk ^ 4 = (1 / 4 : Real) * (1 / 2 : Real) ^ (4 ^ (k + 1)) := by
      have hpow : 4 ^ (k + 1) = 4 ^ k + 4 ^ k + 4 ^ k + 4 ^ k := by rw [Nat.pow_succ]; omega
      rw [hpow, Real.pow_add, Real.pow_add, Real.pow_add]
      have h4_4 : (64 : Real) * (1 / 4 : Real) ^ 4 = 1 / 4 := by
        have h4 : (4 : Real) * Real.inv 4 = 1 := Real.mul_inv_cancel Real.four_pos.2.symm
        change 64 * (1 * Real.inv 4) ^ 4 = 1 * Real.inv 4
        have e : 64 * (1 * Real.inv 4) ^ 4 = Real.inv 4 * (4 * Real.inv 4) ^ 3 := by grind
        rw [e, h4]; grind
      have e : 64 * vk ^ 4 = (64 * (1 / 4 : Real) ^ 4) * (((1 / 2 : Real) ^ (4 ^ k)) ^ 4) := by
        simp only [vk]; grind
      rw [e, h4_4]; grind
    have h2vk : 2 * vk = (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) := by
      simp only [vk]
      have h2_4 : (2 : Real) * (1 / 4 : Real) = 1 / 2 := by
        have hmul' : (2 * (1 / 4 : Real)) * 4 = (1 / 2 : Real) * 4 := by
          have h4 := Real.mul_inv_cancel Real.four_pos.2.symm
          have h2 := Real.mul_inv_cancel Real.two_pos.2.symm
          change (2 * (1 * Real.inv 4)) * 4 = (1 * Real.inv 2) * 4
          have eL : 2 * (1 * Real.inv 4) * 4 = 2 * (4 * Real.inv 4) := by grind
          have eR : 1 * Real.inv 2 * 4 = 2 * (2 * Real.inv 2) := by grind
          rw [eL, eR, h4, h2]
        have hfin := congrArg (fun z => z / 4) hmul'
        rwa [Real.mul_div_cancel Real.four_pos.2.symm, Real.mul_div_cancel Real.four_pos.2.symm] at hfin
      have e : 2 * ((1 / 4 : Real) * (1 / 2 : Real) ^ (4 ^ k)) = (2 * (1 / 4 : Real)) * (1 / 2 : Real) ^ (4 ^ k) := by grind
      rw [e, h2_4]
    have h2next : 2 * ((1 / 4 : Real) * (1 / 2 : Real) ^ (4 ^ (k + 1))) = (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ (k + 1)) := by
      have h2_4 : (2 : Real) * (1 / 4 : Real) = 1 / 2 := by
        have hmul' : (2 * (1 / 4 : Real)) * 4 = (1 / 2 : Real) * 4 := by
          have h4 := Real.mul_inv_cancel Real.four_pos.2.symm
          have h2 := Real.mul_inv_cancel Real.two_pos.2.symm
          change (2 * (1 * Real.inv 4)) * 4 = (1 * Real.inv 2) * 4
          have eL : 2 * (1 * Real.inv 4) * 4 = 2 * (4 * Real.inv 4) := by grind
          have eR : 1 * Real.inv 2 * 4 = 2 * (2 * Real.inv 2) := by grind
          rw [eL, eR, h4, h2]
        have hfin := congrArg (fun z => z / 4) hmul'
        rwa [Real.mul_div_cancel Real.four_pos.2.symm, Real.mul_div_cancel Real.four_pos.2.symm] at hfin
      have e : 2 * ((1 / 4 : Real) * (1 / 2 : Real) ^ (4 ^ (k + 1))) = (2 * (1 / 4 : Real)) * (1 / 2 : Real) ^ (4 ^ (k + 1)) := by grind
      rw [e, h2_4]
    refine ⟨r, hr_star, ?_, ?_⟩
    · intro x hx1 hx2
      rw [hr_eval x, hp8_eval (q.eval x)]
      have ⟨hq1, hq2⟩ := hq_pos x hx1 hx2
      let u := (1 + q.eval x) / 2
      let v := 1 - u
      have hv0 : 0 ≤ v := by
        have h1 : (1 + q.eval x) / 2 ≤ 1 := by
          rw [Real.div_le_iff Real.two_pos]
          have s := Real.add_le_add (Real.le_refl (1 : Real)) hq2
          have e : (1 : Real) + 1 = 1 * 2 := by grind
          rwa [e] at s
        exact Real.le_iff_sub_nonneg.mp h1
      have hv_le : v ≤ vk := by
        have hv_eq : v = (1 - q.eval x) / 2 := by
          change 1 - (1 + q.eval x) * Real.inv 2 = (1 - q.eval x) * Real.inv 2
          have h2 := Real.mul_inv_cancel Real.two_pos.2.symm
          have e : 1 - (1 + q.eval x) * Real.inv 2 = 2 * Real.inv 2 - (1 + q.eval x) * Real.inv 2 := by rw [h2]
          rw [e]; grind
        rw [hv_eq, Real.div_le_iff Real.two_pos]
        have hdiff : 1 - q.eval x ≤ 2 * vk := by
          rw [h2vk]
          have s := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg hq1)
          have e1 : 1 + -q.eval x = 1 - q.eval x := by grind
          have e2 : 1 + -(1 - (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k)) = (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) := by grind
          rwa [e1, e2] at s
        have e : vk * 2 = 2 * vk := by grind
        rwa [e]
      have ⟨_, _, hP1, hP2⟩ := P8_quartic_contraction hv0 (Real.le_trans hv_le hvk_le)
      have hu_eq : 1 - v = u := by simp only [v]; grind
      rw [hu_eq] at hP1 hP2
      have hv4_le : 64 * v ^ 4 ≤ (1 / 4 : Real) * (1 / 2 : Real) ^ (4 ^ (k + 1)) := by
        rw [← h64vk4]
        exact Real.mul_le_mul_of_nonneg_left (Real.pow_le_pow hv0 hv_le 4) (Real.ofNat_pos (by omega : 0 < 64)).1
      have hP_bd : 1 - (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4) ≤ (1 / 4 : Real) * (1 / 2 : Real) ^ (4 ^ (k + 1)) :=
        Real.le_trans hP2 hv4_le
      constructor
      · have h1 := Real.mul_le_mul_of_nonneg_left hP_bd Real.two_pos.1
        rw [h2next] at h1
        have h2 := Real.add_le_add (Real.le_refl (1 : Real)) (Real.neg_le_neg h1)
        have eL : 1 + -((1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ (k + 1))) = 1 - (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ (k + 1)) := by grind
        have eR : 1 + -(2 * (1 - (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4))) =
                  2 * (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4) - 1 := by grind
        rwa [eL, eR] at h2
      · have h1 := Real.mul_le_mul_of_nonneg_left hP1 Real.two_pos.1
        have e : 2 * (1 - (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4)) =
                 1 - (2 * (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4) - 1) := by grind
        have e0 : (2 : Real) * 0 = 0 := by grind
        rw [e0, e] at h1
        exact Real.le_iff_sub_nonneg.mpr h1
    · intro x hx1 hx2
      rw [hr_eval x, hp8_eval (q.eval x)]
      have ⟨hq1, hq2⟩ := hq_neg x hx1 hx2
      let u := (1 + q.eval x) / 2
      have hu0 : 0 ≤ u := by
        have h1 : 0 ≤ 1 + q.eval x := by
          have s := Real.add_le_add (Real.le_refl (1 : Real)) hq1
          have e : (1 : Real) + -1 = 0 := by grind
          rwa [e] at s
        exact Real.mul_nonneg h1 (Real.inv_pos Real.two_pos).1
      have hu_le : u ≤ vk := by
        rw [Real.div_le_iff Real.two_pos]
        have hsum : 1 + q.eval x ≤ 2 * vk := by
          rw [h2vk]
          have s := Real.add_le_add (Real.le_refl (1 : Real)) hq2
          have e : 1 + (-1 + (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k)) = (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) := by grind
          rwa [e] at s
        have e : vk * 2 = 2 * vk := by grind
        rwa [e]
      have ⟨hP1, hP2, _, _⟩ := P8_quartic_contraction hu0 (Real.le_trans hu_le hvk_le)
      have hu4_le : 64 * u ^ 4 ≤ (1 / 4 : Real) * (1 / 2 : Real) ^ (4 ^ (k + 1)) := by
        rw [← h64vk4]
        exact Real.mul_le_mul_of_nonneg_left (Real.pow_le_pow hu0 hu_le 4) (Real.ofNat_pos (by omega : 0 < 64)).1
      have hP_bd : -5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4 ≤ (1 / 4 : Real) * (1 / 2 : Real) ^ (4 ^ (k + 1)) :=
        Real.le_trans hP2 hu4_le
      constructor
      · have h1 := Real.mul_le_mul_of_nonneg_left hP1 Real.two_pos.1
        have h2 := Real.add_le_add (Real.le_refl (-1 : Real)) h1
        have eL : (-1 : Real) + 2 * 0 = -1 := by grind
        have eR : -1 + 2 * (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4) =
                  2 * (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4) - 1 := by grind
        rwa [eL, eR] at h2
      · have h1 := Real.mul_le_mul_of_nonneg_left hP_bd Real.two_pos.1
        rw [h2next] at h1
        have h2 := Real.add_le_add (Real.le_refl (-1 : Real)) h1
        have eL : -1 + 2 * (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4) =
                  2 * (-5 * u ^ 8 + 40 * u ^ 6 - 64 * u ^ 5 + 30 * u ^ 4) - 1 := by grind
        rwa [eL] at h2

theorem Real.bernoulli {a : Real} (ha : 0 ≤ a) (n : Nat) :
    1 + (n : Real) * a ≤ (1 + a) ^ n := by
  induction n with
  | zero =>
    have eL : 1 + ((0 : Nat) : Real) * a = 1 := by change 1 + (0 : Real) * a = 1; grind
    have eR : (1 + a) ^ 0 = 1 := rfl
    rw [eL, eR]; exact Real.le_refl 1
  | succ n ih =>
    have h1pa : 0 ≤ 1 + a := (Real.one_add_pos ha).1
    have h1 := Real.mul_le_mul_of_nonneg_right ih h1pa
    have hsucc : ((n + 1 : Nat) : Real) = (n : Real) + 1 := by
      change Real.ofQ (Q.ofNat (n + 1)) = Real.ofQ (Q.ofNat n) + Real.ofQ 1
      rw [Q.ofNat_succ, Real.ofQ_add]
    have h2 : 1 + ((n + 1 : Nat) : Real) * a ≤ (1 + (n : Real) * a) * (1 + a) := by
      rw [hsucc]
      have e : (1 + (n : Real) * a) * (1 + a) - (1 + ((n : Real) + 1) * a) = (n : Real) * a ^ 2 := by grind
      rw [Real.le_iff_sub_nonneg, e]
      have hn : (0 : Real) ≤ (n : Real) := Real.ofQ_le.mpr (by change (0 : Int) * (1 : Nat) ≤ (n : Int) * (1 : Nat); omega)
      exact Real.mul_nonneg hn (Real.pow_nonneg ha 2)
    exact Real.le_trans h2 h1

/-- **THEOREM 3 (Quartic-Order 3-Matmul Upper Bound on `\Pi_{2^m}^*`)**:
    For every `0 < delta < 1`, there exists `t1 : Nat` (initial cubic amplification steps) such that
    for EVERY `k : Nat`, there exists a polynomial `p` computable in `2 * t1 + 3 * k` matrix-matrix
    multiplications (`InPiStar (2 * t1 + 3 * k) p`) with uniform error on `I_delta` at most
    `(1 / 2) * (1 / 2)^(4^k)`. -/
theorem theorem_3_piStar_quartic_upper_bound {delta : Real} (hd0 : (0 : Real) < delta) (hd1 : delta < 1) :
    ∃ t1 : Nat, ∀ k : Nat, ∃ p : Poly,
      InPiStar (2 * t1 + 3 * k) p ∧ UniformErrLe delta p ((1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k)) := by
  -- Find t1 such that lSeq delta t1 ≥ 3/4, i.e., ((1-delta)/(1+delta))^(2^t1) ≤ 1/7
  have h1md : (0 : Real) < 1 - delta := ⟨Real.le_iff_sub_nonneg.mp hd1.1, fun hz => hd1.2 (by grind)⟩
  have h1pd : (0 : Real) < 1 + delta := Real.one_add_pos hd0.1
  let a := (2 * delta) / (1 - delta)
  have ha_pos : (0 : Real) < a := Real.mul_pos (Real.mul_pos Real.two_pos hd0) (Real.inv_pos h1md)
  have h1pa : 1 + a = (1 + delta) / (1 - delta) := by
    change 1 + (2 * delta) * Real.inv (1 - delta) = (1 + delta) * Real.inv (1 - delta)
    have hinv := Real.mul_inv_cancel h1md.2.symm
    have e : 1 + 2 * delta * Real.inv (1 - delta) =
             (1 - delta) * Real.inv (1 - delta) + 2 * delta * Real.inv (1 - delta) := by rw [hinv]
    rw [e]; grind
  obtain ⟨N, hN⟩ := Real.archimedean (6 / a)
  -- Pick t1 = N + 1: 2^t1 ≥ N + 2 ≥ 6/a, so (1 + a)^(2^t1) ≥ 1 + 6 = 7!
  let t1 := N + 1
  have hl_ge : (3 / 4 : Real) ≤ lSeq delta t1 := by
    have ⟨hl0, hl1, hrat⟩ := lSeq_props hd0 hd1 t1
    have h1pl : (0 : Real) < 1 + lSeq delta t1 := Real.one_add_pos hl0.1
    have h7_le : (7 : Real) ≤ ((1 + delta) / (1 - delta)) ^ (2 ^ t1) := by
      rw [← h1pa]
      have hbern := Real.bernoulli ha_pos.1 (2 ^ t1)
      have h2t1 : ((N : Real) : Real) ≤ ((2 ^ t1 : Nat) : Real) := by
        have hnat : N ≤ 2 ^ t1 := by
          have h1 : t1 < 2 ^ t1 := Nat.lt_two_pow_self
          omega
        exact Real.ofQ_le.mpr (by change (N : Int) * (1 : Nat) ≤ ((2 ^ t1 : Nat) : Int) * (1 : Nat); omega)
      have h6_le : (6 : Real) ≤ ((2 ^ t1 : Nat) : Real) * a := by
        have h1 := Real.le_trans (Real.div_le_iff ha_pos |>.mp hN) (Real.mul_le_mul_of_nonneg_right h2t1 ha_pos.1)
        exact h1
      have h7 := Real.add_le_add (Real.le_refl (1 : Real)) h6_le
      have e : (1 : Real) + 6 = 7 := by grind
      rw [e] at h7
      exact Real.le_trans h7 hbern
    have hprod : ((1 - delta) / (1 + delta)) ^ (2 ^ t1) * ((1 + delta) / (1 - delta)) ^ (2 ^ t1) = 1 := by
      rw [← Real.pow_mul_pow]
      have h1 : ((1 - delta) / (1 + delta)) * ((1 + delta) / (1 - delta)) = 1 := by
        change ((1 - delta) * Real.inv (1 + delta)) * ((1 + delta) * Real.inv (1 - delta)) = 1
        have e : ((1 - delta) * Real.inv (1 + delta)) * ((1 + delta) * Real.inv (1 - delta)) =
                 ((1 - delta) * Real.inv (1 - delta)) * ((1 + delta) * Real.inv (1 + delta)) := by grind
        rw [e, Real.mul_inv_cancel h1md.2.symm, Real.mul_inv_cancel h1pd.2.symm]; grind
      rw [h1]
      have h1pow : ∀ m : Nat, (1 : Real) ^ m = 1 := fun m => by
        induction m with | zero => rfl | succ m ihm => change (1 : Real) ^ m * 1 = 1; rw [ihm]; grind
      exact h1pow _
    have hrat_le : (1 - lSeq delta t1) / (1 + lSeq delta t1) ≤ 1 / 7 := by
      rw [hrat]
      have h7pos : (0 : Real) < 7 := Real.ofNat_pos (by omega : 0 < 7)
      have hratio_nn : 0 ≤ ((1 - delta) / (1 + delta)) ^ (2 ^ t1) :=
        Real.pow_nonneg (Real.mul_nonneg h1md.1 (Real.inv_pos h1pd).1) _
      have h1 := Real.mul_le_mul_of_nonneg_left h7_le hratio_nn
      rw [hprod] at h1
      rw [Real.le_div_iff h7pos]
      have e : ((1 - delta) / (1 + delta)) ^ (2 ^ t1) * 7 = 7 * ((1 - delta) / (1 + delta)) ^ (2 ^ t1) := by grind
      -- Wait: h1 is `ratio * 7 ≤ 1`! So `ratio ≤ 1 / 7`!
      exact h1
    -- (1 - l) / (1 + l) ≤ 1 / 7 => 7*(1 - l) ≤ 1 + l => 6 ≤ 8*l => 3/4 ≤ l!
    have h7pos : (0 : Real) < 7 := Real.ofNat_pos (by omega : 0 < 7)
    have h1 := Real.mul_le_mul_of_nonneg_right (Real.div_le_iff h1pl |>.mp hrat_le) h7pos.1
    have eR : (1 / 7 : Real) * (1 + lSeq delta t1) * 7 = 1 + lSeq delta t1 := by
      change (1 * Real.inv 7) * (1 + lSeq delta t1) * 7 = 1 + lSeq delta t1
      have e : 1 * Real.inv 7 * (1 + lSeq delta t1) * 7 = (1 + lSeq delta t1) * (7 * Real.inv 7) := by grind
      rw [e, Real.mul_inv_cancel h7pos.2.symm]; grind
    rw [eR] at h1
    have h6_8l : 6 ≤ 8 * lSeq delta t1 := by
      have e : 8 * lSeq delta t1 - 6 = (1 + lSeq delta t1) - (1 - lSeq delta t1) * 7 := by grind
      rw [Real.le_iff_sub_nonneg, e]; exact Real.le_iff_sub_nonneg.mp h1
    have hdiv := Real.div_le_div_of_nonneg_right h6_8l Real.eight_pos
    have eR' : 8 * lSeq delta t1 / 8 = lSeq delta t1 := by
      rw [Real.mul_comm]; exact Real.mul_div_cancel Real.eight_pos.2.symm
    have eL' : (6 / 8 : Real) = 3 / 4 := by
      have hmul : (6 / 8 : Real) * 8 = (3 / 4 : Real) * 8 := by
        rw [Real.div_mul_cancel Real.eight_pos.2.symm]
        change 6 = (3 * Real.inv 4) * 8
        have e : (3 * Real.inv 4) * 8 = 6 * (4 * Real.inv 4) := by grind
        rw [e, Real.mul_inv_cancel Real.four_pos.2.symm]; grind
      have hfin := congrArg (fun z => z / 8) hmul
      rwa [Real.mul_div_cancel Real.eight_pos.2.symm, Real.mul_div_cancel Real.eight_pos.2.symm] at hfin
    rwa [eL', eR'] at hdiv
  refine ⟨t1, fun k => ?_⟩
  obtain ⟨q_comp, hq_comp, hq_odd, hq_maps⟩ := piComp_iter_maps hd0 hd1 t1
  obtain ⟨q_star, hq_star, hq_eval⟩ := InPiComp_to_InPiStar_eval hq_comp
  obtain ⟨p8k, hp8k_star, hp8k_pos, hp8k_neg⟩ := P8_iter_bound k
  obtain ⟨p, hp_star, hp_eval⟩ := InPiStar_comp_eval hp8k_star hq_star
  have hcomm : 3 * k + 2 * t1 = 2 * t1 + 3 * k := by omega
  rw [hcomm] at hp_star
  refine ⟨p, hp_star, fun x hx => ?_⟩
  rw [hp_eval x, hq_eval x]
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have hnx1 : delta ≤ -x := by
      have hn := Real.neg_le_neg hx2; have e : -(-delta) = delta := by grind
      rwa [e] at hn
    have hnx2 : -x ≤ 1 := by
      have hn := Real.neg_le_neg hx1; have e : -(-1 : Real) = 1 := by grind
      rwa [e] at hn
    have ⟨hq1, hq2⟩ := hq_maps (-x) hnx1 hnx2
    have hqx1 : -1 ≤ q_comp.eval x := by
      have hn := Real.neg_le_neg hq2
      rw [hq_odd x] at hn
      have e : -(-q_comp.eval x) = q_comp.eval x := by grind
      rwa [e] at hn
    have hqx2 : q_comp.eval x ≤ -(3 / 4 : Real) := by
      have hn := Real.neg_le_neg (Real.le_trans hl_ge hq1)
      rw [hq_odd x] at hn
      have e : -(-q_comp.eval x) = q_comp.eval x := by grind
      rwa [e] at hn
    have ⟨hr1, hr2⟩ := hp8k_neg (q_comp.eval x) hqx1 hqx2
    have hx_neg : x < 0 := by
      have hnd : -delta < 0 := by
        have hn := Real.neg_le_neg hd0.1; have e : -(0 : Real) = 0 := by grind
        rw [e] at hn; exact ⟨hn, fun heq => hd0.2 (by grind)⟩
      exact Real.lt_of_le_of_lt hx2 hnd
    rw [signVal_neg hx_neg, Real.abs_le]
    have hnn : 0 ≤ (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) :=
      Real.mul_nonneg (Real.mul_nonneg Real.zero_lt_one.1 (Real.inv_pos Real.two_pos).1)
        (Real.pow_nonneg (Real.mul_nonneg Real.zero_lt_one.1 (Real.inv_pos Real.two_pos).1) _)
    constructor
    · have h0 : -((1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k)) ≤ 0 := by
        have hn := Real.neg_le_neg hnn; have e : -(0 : Real) = 0 := by grind
        rwa [e] at hn
      have hge0 : 0 ≤ p8k.eval (q_comp.eval x) - (-1) := by
        have s := Real.add_le_add hr1 (Real.le_refl (1 : Real))
        have e1 : (-1 : Real) + 1 = 0 := by grind
        have e2 : p8k.eval (q_comp.eval x) + 1 = p8k.eval (q_comp.eval x) - (-1) := by grind
        rwa [e1, e2] at s
      exact Real.le_trans h0 hge0
    · have s := Real.add_le_add hr2 (Real.le_refl (1 : Real))
      have e1 : p8k.eval (q_comp.eval x) + 1 = p8k.eval (q_comp.eval x) - (-1) := by grind
      have e2 : -1 + (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) + 1 = (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) := by grind
      rwa [e1, e2] at s
  · have ⟨hq1, hq2⟩ := hq_maps x hx1 hx2
    have ⟨hr1, hr2⟩ := hp8k_pos (q_comp.eval x) (Real.le_trans hl_ge hq1) hq2
    rw [signVal_pos (Real.lt_of_lt_of_le hd0 hx1), Real.abs_le]
    have hnn : 0 ≤ (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) :=
      Real.mul_nonneg (Real.mul_nonneg Real.zero_lt_one.1 (Real.inv_pos Real.two_pos).1)
        (Real.pow_nonneg (Real.mul_nonneg Real.zero_lt_one.1 (Real.inv_pos Real.two_pos).1) _)
    constructor
    · have s := Real.add_le_add hr1 (Real.le_refl (-1 : Real))
      have e1 : 1 - (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) + -1 = -((1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k)) := by grind
      have e2 : p8k.eval (q_comp.eval x) + -1 = p8k.eval (q_comp.eval x) - 1 := by grind
      rwa [e1, e2] at s
    · have hle0 : p8k.eval (q_comp.eval x) - 1 ≤ 0 := by
        have s := Real.add_le_add hr2 (Real.le_refl (-1 : Real))
        have e1 : p8k.eval (q_comp.eval x) + -1 = p8k.eval (q_comp.eval x) - 1 := by grind
        have e2 : (1 : Real) + -1 = 0 := by grind
        rwa [e1, e2] at s
      exact Real.le_trans hle0 hnn

/-! ============================================================================
    PART 7: Theorem 4 — Super-Exponential Separation & Linear Lower Bound
    ============================================================================ -/

theorem Real.half_pow_anti {a b : Nat} (h : a ≤ b) : (1 / 2 : Real) ^ b ≤ (1 / 2 : Real) ^ a := by
  induction h with
  | refl => exact Real.le_refl _
  | @step k _ ih =>
    change (1 / 2 : Real) ^ k * (1 / 2 : Real) ≤ (1 / 2 : Real) ^ a
    have hhalf_le1 : (1 / 2 : Real) ≤ 1 := by
      rw [Real.div_le_iff Real.two_pos]
      exact Real.ofQ_le.mpr (by change (1 : Int) * (1 : Nat) ≤ (1 * 2 : Int) * (1 : Nat); omega)
    have hpow_nn : 0 ≤ (1 / 2 : Real) ^ k :=
      Real.pow_nonneg (Real.mul_nonneg Real.zero_lt_one.1 (Real.inv_pos Real.two_pos).1) k
    have h1 := Real.mul_le_mul_of_nonneg_left hhalf_le1 hpow_nn
    have e : (1 / 2 : Real) ^ k * 1 = (1 / 2 : Real) ^ k := by grind
    rw [e] at h1
    exact Real.le_trans h1 ih

theorem Real.half_pow_lt {a b : Nat} (h : a < b) : (1 / 2 : Real) ^ b < (1 / 2 : Real) ^ a := by
  have h1 : (1 / 2 : Real) ^ b ≤ (1 / 2 : Real) ^ (a + 1) := Real.half_pow_anti (by omega)
  have hpos : (0 : Real) < (1 / 2 : Real) ^ a := Real.pow_pos (Real.half_pos Real.zero_lt_one) a
  have hstrict : (1 / 2 : Real) ^ (a + 1) < (1 / 2 : Real) ^ a := by
    change (1 / 2 : Real) ^ a * (1 / 2 : Real) < (1 / 2 : Real) ^ a
    have hdiff : (0 : Real) < (1 / 2 : Real) ^ a - (1 / 2 : Real) ^ a * (1 / 2 : Real) := by
      have e : (1 / 2 : Real) ^ a - (1 / 2 : Real) ^ a * (1 / 2 : Real) = (1 / 2 : Real) ^ a * (1 / 2 : Real) := by
        change (1 / 2 : Real) ^ a - (1 / 2 : Real) ^ a * (1 * Real.inv 2) = (1 / 2 : Real) ^ a * (1 * Real.inv 2)
        have h2 := Real.mul_inv_cancel Real.two_pos.2.symm
        have e1 : (1 / 2 : Real) ^ a - (1 / 2 : Real) ^ a * (1 * Real.inv 2) =
                  (1 / 2 : Real) ^ a * (2 * Real.inv 2 - Real.inv 2) := by rw [h2]; grind
        rw [e1]; grind
      rw [e]; exact Real.mul_pos hpos (Real.half_pos Real.zero_lt_one)
    exact ⟨Real.le_iff_sub_nonneg.mpr hdiff.1, fun heq => hdiff.2 (by grind)⟩
  exact Real.lt_of_le_of_lt h1 hstrict

theorem Real.half_pow_mul (a b : Nat) : ((1 / 2 : Real) ^ a) ^ b = (1 / 2 : Real) ^ (a * b) := by
  induction b with
  | zero => simp only [Nat.mul_zero]; rfl
  | succ b ih =>
    change ((1 / 2 : Real) ^ a) ^ b * (1 / 2 : Real) ^ a = (1 / 2 : Real) ^ (a * (b + 1))
    rw [ih, ← Real.pow_add, Nat.mul_succ]

theorem Real.exists_half_pow_le {x : Real} (hx : (0 : Real) < x) : ∃ K : Nat, (1 / 2 : Real) ^ K ≤ x := by
  obtain ⟨N, hN⟩ := Real.archimedean (Real.inv x)
  refine ⟨N, ?_⟩
  have h1 : (N : Real) ≤ (2 : Real) ^ N := by
    have h2 := Real.pow_two_ge N
    have hsucc : ((N + 1 : Nat) : Real) = (N : Real) + 1 := by
      change Real.ofQ (Q.ofNat (N + 1)) = Real.ofQ (Q.ofNat N) + Real.ofQ 1
      rw [Q.ofNat_succ, Real.ofQ_add]
    rw [hsucc] at h2
    have hle : (N : Real) ≤ (N : Real) + 1 := by
      have s := Real.add_le_add (Real.le_refl (N : Real)) Real.zero_lt_one.1
      have e : (N : Real) + 0 = (N : Real) := by grind
      rwa [e] at s
    exact Real.le_trans hle h2
  have hinv_le : Real.inv x ≤ (2 : Real) ^ N := Real.le_trans hN h1
  have hprod : (1 / 2 : Real) ^ N * (2 : Real) ^ N = 1 := by
    rw [← Real.pow_mul_pow]
    have h12 : (1 / 2 : Real) * 2 = 1 := Real.div_mul_cancel Real.two_pos.2.symm
    rw [h12]
    have h1pow : ∀ m : Nat, (1 : Real) ^ m = 1 := fun m => by
      induction m with | zero => rfl | succ m ihm => change (1 : Real) ^ m * 1 = 1; rw [ihm]; grind
    exact h1pow _
  have h1' := Real.mul_le_mul_of_nonneg_left hinv_le (Real.pow_nonneg (Real.half_pos Real.zero_lt_one).1 N)
  rw [hprod] at h1'
  have h2' := Real.mul_le_mul_of_nonneg_right h1' hx.1
  have eL : (1 / 2 : Real) ^ N * Real.inv x * x = (1 / 2 : Real) ^ N := by
    calc (1 / 2 : Real) ^ N * Real.inv x * x = (1 / 2 : Real) ^ N * (x * Real.inv x) := by grind
      _ = (1 / 2 : Real) ^ N * 1 := by rw [Real.mul_inv_cancel hx.2.symm]
      _ = (1 / 2 : Real) ^ N := by grind
  have eR : (1 : Real) * x = x := by grind
  rwa [eL, eR] at h2'

/-- **THEOREM 4a (Super-Exponential Separation at Equal Budget `m = 2*T`)**:
    For every `0 < delta < 1` and every factor `R > 0`, there exists `T0 : Nat` such that for ALL
    `T ≥ T0`, there exists `p_star ∈ InPiStar (2 * T)` with error `eps_star` satisfying
    `R * eps_star < eps_comp` for EVERY `p_comp ∈ InPiComp T` and EVERY `eps_comp` with
    `UniformErrLe delta p_comp eps_comp`.
    In particular, `ε_{2T}^*(delta) / ε_{2T}^{comp}(delta) → 0` super-exponentially as `T → ∞`. -/
theorem theorem_4a_superexponential_separation {delta : Real} (hd0 : (0 : Real) < delta) (hd1 : delta < 1)
    {R : Real} (hR : (0 : Real) < R) :
    ∃ T0 : Nat, ∀ T : Nat, T0 ≤ T →
      ∃ p_star : Poly, InPiStar (2 * T) p_star ∧
        ∃ eps_star : Real, UniformErrLe delta p_star eps_star ∧
          ∀ p_comp : Poly, InPiComp T p_comp → ∀ eps_comp : Real,
            UniformErrLe delta p_comp eps_comp → R * eps_star < eps_comp := by
  obtain ⟨t1, ht1⟩ := theorem_3_piStar_quartic_upper_bound hd0 hd1
  have hbase_pos : (0 : Real) < (3 / 8 : Real) * (1 - delta) :=
    Real.mul_pos (Real.mul_pos Real.three_pos (Real.inv_pos Real.eight_pos))
      ⟨Real.le_iff_sub_nonneg.mp hd1.1, fun hz => hd1.2 (by grind)⟩
  obtain ⟨K, hK⟩ := Real.exists_half_pow_le hbase_pos
  obtain ⟨M, hM⟩ := Real.archimedean R
  -- Choose T0 = 4 * t1 + 3 * K + 3 * M + 12 so that for T ≥ T0:
  -- let k = (2*T - 2*t1) / 3; then 2*t1 + 3*k ≤ 2*T, and 2*k ≥ T + K + M + 3,
  -- hence 4^k = 2^(2*k) > K * 2^T + M + 1!
  refine ⟨4 * t1 + 3 * K + 3 * M + 12, fun T hT => ?_⟩
  let k := (2 * T - 2 * t1) / 3
  have hk_budget : 2 * t1 + 3 * k ≤ 2 * T := by omega
  obtain ⟨p_star, hp_star, herr_star⟩ := ht1 k
  have hp_star' : InPiStar (2 * T) p_star := InPiStar_mono hk_budget hp_star
  refine ⟨p_star, hp_star', (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k), herr_star,
          fun p_comp hp_comp eps_comp herr_comp => ?_⟩
  have hlb := theorem_2_cubic_comp_lower_bound T hd0 hd1 hp_comp herr_comp
  -- Show R * (1/2) * (1/2)^(4^k) < (4/3) * ((3/8)*(1-delta))^(2^T) ≤ eps_comp
  have h1 : (1 / 2 : Real) ^ (K * 2 ^ T) ≤ ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) := by
    rw [← Real.half_pow_mul]
    exact Real.pow_le_pow (Real.pow_nonneg (Real.half_pos Real.zero_lt_one).1 K) hK (2 ^ T)
  have h43_ge1 : (1 : Real) ≤ 4 / 3 := by
    rw [Real.le_div_iff Real.three_pos]
    exact Real.ofQ_le.mpr (by change (1 * 3 : Int) * (1 : Nat) ≤ 4 * (1 : Nat); omega)
  have hcomp_ge : (1 / 2 : Real) ^ (K * 2 ^ T) ≤ eps_comp := by
    have hmul := Real.mul_le_mul_of_nonneg_right h43_ge1 (Real.pow_nonneg hbase_pos.1 (2 ^ T))
    have e : (1 : Real) * ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) = ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) := by grind
    rw [e] at hmul
    exact Real.le_trans h1 (Real.le_trans hmul hlb)
  -- Compare exponents: need 4^k > K * 2^T + M (since R ≤ M ≤ 2^M and (1/2) ≤ 1)
  have hexp : K * 2 ^ T + M < 4 ^ k := by
    have h4k_eq : 4 ^ k = 2 ^ (2 * k) := by
      have h4 : (4 : Nat) = 2 ^ 2 := rfl
      rw [h4, ← Nat.pow_mul]
    rw [h4k_eq]
    have h2k_ge : T + K + M + 2 ≤ 2 * k := by omega
    have hpow_mono : 2 ^ (T + K + M + 2) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) h2k_ge
    have hK_le : K + 1 ≤ 2 ^ (K + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have hM_le : M < 2 ^ (M + 1) := Nat.lt_trans (Nat.lt_succ_self M) Nat.lt_two_pow_self
    have h2T : 1 ≤ 2 ^ T := Nat.pow_pos (by omega)
    have hsplit : 2 ^ (T + K + M + 2) = 2 ^ T * 2 ^ (K + 1) * 2 ^ (M + 1) := by
      have e : T + K + M + 2 = T + (K + 1) + (M + 1) := by omega
      rw [e, Nat.pow_add, Nat.pow_add]
    have hstep1 : K * 2 ^ T + M < (K + 1) * 2 ^ T + 2 ^ (M + 1) := by
      have heq : (K + 1) * 2 ^ T = K * 2 ^ T + 2 ^ T := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hstep2 : (K + 1) * 2 ^ T + 2 ^ (M + 1) ≤ 2 ^ T * 2 ^ (K + 1) + 2 ^ T * 2 ^ (M + 1) := by
      have a1 : (K + 1) * 2 ^ T ≤ 2 ^ T * 2 ^ (K + 1) := by
        rw [Nat.mul_comm (2 ^ T)]; exact Nat.mul_le_mul_right _ hK_le
      have a2 : 2 ^ (M + 1) ≤ 2 ^ T * 2 ^ (M + 1) := Nat.le_mul_of_pos_left _ h2T
      omega
    have hstep3 : 2 ^ T * 2 ^ (K + 1) + 2 ^ T * 2 ^ (M + 1) ≤ 2 ^ T * 2 ^ (K + 1) * 2 ^ (M + 1) := by
      have h2K : 2 ≤ 2 ^ (K + 1) := by
        have : 1 ≤ 2 ^ K := Nat.pow_pos (by omega)
        rw [Nat.pow_succ]; omega
      have h2M : 2 ≤ 2 ^ (M + 1) := by
        have : 1 ≤ 2 ^ M := Nat.pow_pos (by omega)
        rw [Nat.pow_succ]; omega
      -- For a, b ≥ 2, a + b ≤ a * b!
      have hab : 2 ^ (K + 1) + 2 ^ (M + 1) ≤ 2 ^ (K + 1) * 2 ^ (M + 1) := by
        have h1' : 2 * 2 ^ (K + 1) ≤ 2 ^ (K + 1) * 2 ^ (M + 1) := by
          rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ h2M
        have h2' : 2 * 2 ^ (M + 1) ≤ 2 ^ (K + 1) * 2 ^ (M + 1) := Nat.mul_le_mul_right _ h2K
        omega
      have hmul' := Nat.mul_le_mul_left (2 ^ T) hab
      rw [Nat.mul_add, ← Nat.mul_assoc] at hmul'
      exact hmul'
    omega
  -- Now R * ((1/2) * (1/2)^(4^k)) ≤ 2^M * (1/2)^(4^k) < 2^M * (1/2)^(K*2^T + M) = (1/2)^(K*2^T) ≤ eps_comp!
  have hR_le : R ≤ (2 : Real) ^ M := by
    have hM2 : Real.ofNat M ≤ (2 : Real) ^ M := by
      have h2 := Real.pow_two_ge M
      have hsucc : ((M + 1 : Nat) : Real) = Real.ofNat M + 1 := by
        change Real.ofQ (Q.ofNat (M + 1)) = Real.ofQ (Q.ofNat M) + Real.ofQ 1
        rw [Q.ofNat_succ, Real.ofQ_add]
      rw [hsucc] at h2
      have hle : Real.ofNat M ≤ Real.ofNat M + 1 := by
        have s := Real.add_le_add (Real.le_refl (Real.ofNat M)) Real.zero_lt_one.1
        have e : Real.ofNat M + 0 = Real.ofNat M := by grind
        rwa [e] at s
      exact Real.le_trans hle h2
    exact Real.le_trans hM hM2
  have hhalf_le1 : (1 / 2 : Real) ≤ 1 := by
    rw [Real.div_le_iff Real.two_pos]
    exact Real.ofQ_le.mpr (by change (1 : Int) * (1 : Nat) ≤ (1 * 2 : Int) * (1 : Nat); omega)
  have hpow4k_pos : (0 : Real) < (1 / 2 : Real) ^ (4 ^ k) := Real.pow_pos (Real.half_pos Real.zero_lt_one) _
  have hstep1 : R * ((1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k)) ≤ (2 : Real) ^ M * (1 / 2 : Real) ^ (4 ^ k) := by
    have hA : (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) ≤ (1 / 2 : Real) ^ (4 ^ k) := by
      have s := Real.mul_le_mul_of_nonneg_right hhalf_le1 hpow4k_pos.1
      have e : (1 : Real) * (1 / 2 : Real) ^ (4 ^ k) = (1 / 2 : Real) ^ (4 ^ k) := by grind
      rwa [e] at s
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_left hA hR.1)
      (Real.mul_le_mul_of_nonneg_right hR_le hpow4k_pos.1)
  have hstep2 : (2 : Real) ^ M * (1 / 2 : Real) ^ (4 ^ k) < (2 : Real) ^ M * (1 / 2 : Real) ^ (K * 2 ^ T + M) := by
    have hlt := Real.half_pow_lt hexp
    have h2M_pos : (0 : Real) < (2 : Real) ^ M := Real.pow_pos Real.two_pos M
    have hdiff : (0 : Real) < (2 : Real) ^ M * ((1 / 2 : Real) ^ (K * 2 ^ T + M) - (1 / 2 : Real) ^ (4 ^ k)) :=
      Real.mul_pos h2M_pos ⟨Real.le_iff_sub_nonneg.mp hlt.1, fun hz => hlt.2 (by grind)⟩
    have e : (2 : Real) ^ M * ((1 / 2 : Real) ^ (K * 2 ^ T + M) - (1 / 2 : Real) ^ (4 ^ k)) =
             (2 : Real) ^ M * (1 / 2 : Real) ^ (K * 2 ^ T + M) - (2 : Real) ^ M * (1 / 2 : Real) ^ (4 ^ k) := by grind
    rw [e] at hdiff
    exact ⟨Real.le_iff_sub_nonneg.mpr hdiff.1, fun heq => hdiff.2 (by grind)⟩
  have hcancel : (2 : Real) ^ M * (1 / 2 : Real) ^ (K * 2 ^ T + M) = (1 / 2 : Real) ^ (K * 2 ^ T) := by
    rw [Real.pow_add]
    have hprod : (2 : Real) ^ M * (1 / 2 : Real) ^ M = 1 := by
      rw [← Real.pow_mul_pow, Real.mul_comm 2, Real.div_mul_cancel Real.two_pos.2.symm]
      have h1pow : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by
        induction n with | zero => rfl | succ n ihn => change (1 : Real) ^ n * 1 = 1; rw [ihn]; grind
      exact h1pow _
    calc (2 : Real) ^ M * ((1 / 2 : Real) ^ (K * 2 ^ T) * (1 / 2 : Real) ^ M)
        = ((2 : Real) ^ M * (1 / 2 : Real) ^ M) * (1 / 2 : Real) ^ (K * 2 ^ T) := by grind
      _ = 1 * (1 / 2 : Real) ^ (K * 2 ^ T) := by rw [hprod]
      _ = (1 / 2 : Real) ^ (K * 2 ^ T) := by grind
  rw [hcancel] at hstep2
  exact Real.lt_of_le_of_lt hstep1 (Real.lt_of_lt_of_le hstep2 hcomp_ge)

/-- **THEOREM 4b (Linear Lower Bound: `T*(m, delta) ≥ (2/3)*m - C(delta)`)**:
    For every `0 < delta < 1`, there exists `C1 : Nat` such that for ALL `m, T : Nat`, if there
    exists a composition `p_comp ∈ InPiComp T` whose error on `I_delta` is at most that of EVERY
    polynomial `p_star ∈ InPiStar m`, then `2 * m ≤ 3 * T + C1` (i.e., `T ≥ (2/3)*m - C1/3`).
    Combined with Theorem 1 (`T = m` always suffices for all `m ≥ 1`), this proves the exact linear
    scaling `(2/3)*m - C(delta) ≤ T*(m, delta) ≤ m`. -/
theorem theorem_4b_linear_lower_bound {delta : Real} (hd0 : (0 : Real) < delta) (hd1 : delta < 1) :
    ∃ C1 : Nat, ∀ m T : Nat,
      (∃ p_comp : Poly, InPiComp T p_comp ∧
        ∀ p_star : Poly, InPiStar m p_star → ∀ eps : Real,
          UniformErrLe delta p_star eps → UniformErrLe delta p_comp eps) →
      2 * m ≤ 3 * T + C1 := by
  obtain ⟨t1, ht1⟩ := theorem_3_piStar_quartic_upper_bound hd0 hd1
  have hbase_pos : (0 : Real) < (3 / 8 : Real) * (1 - delta) :=
    Real.mul_pos (Real.mul_pos Real.three_pos (Real.inv_pos Real.eight_pos))
      ⟨Real.le_iff_sub_nonneg.mp hd1.1, fun hz => hd1.2 (by grind)⟩
  obtain ⟨K, hK⟩ := Real.exists_half_pow_le hbase_pos
  -- Choose C1 = 4 * t1 + 3 * K + 9
  refine ⟨4 * t1 + 3 * K + 9, fun m T hbeat => ?_⟩
  obtain ⟨p_comp, hp_comp, hdom⟩ := hbeat
  -- Proof by contradiction: suppose 3 * T + (4 * t1 + 3 * K + 9) < 2 * m
  exact Classical.byContradiction fun hnot => by
    have hgt : 3 * T + (4 * t1 + 3 * K + 9) < 2 * m := by omega
    let k := (m - 2 * t1) / 3
    have hk_budget : 2 * t1 + 3 * k ≤ m := by omega
    obtain ⟨p_star, hp_star, herr_star⟩ := ht1 k
    have hp_star' : InPiStar m p_star := InPiStar_mono hk_budget hp_star
    have herr_comp := hdom p_star hp_star' ((1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k)) herr_star
    have hlb := theorem_2_cubic_comp_lower_bound T hd0 hd1 hp_comp herr_comp
    -- From hlb: (1/2)^(K * 2^T) ≤ (4/3)*((3/8)*(1-delta))^(2^T) ≤ (1/2) * (1/2)^(4^k) < (1/2)^(4^k)
    have h1 : (1 / 2 : Real) ^ (K * 2 ^ T) ≤ ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) := by
      rw [← Real.half_pow_mul]
      exact Real.pow_le_pow (Real.pow_nonneg (Real.half_pos Real.zero_lt_one).1 K) hK (2 ^ T)
    have h43_ge1 : (1 : Real) ≤ 4 / 3 := by
      rw [Real.le_div_iff Real.three_pos]
      exact Real.ofQ_le.mpr (by change (1 * 3 : Int) * (1 : Nat) ≤ 4 * (1 : Nat); omega)
    have hle_chain : (1 / 2 : Real) ^ (K * 2 ^ T) ≤ (1 / 2 : Real) ^ (4 ^ k) := by
      have hmul := Real.mul_le_mul_of_nonneg_right h43_ge1 (Real.pow_nonneg hbase_pos.1 (2 ^ T))
      have e : (1 : Real) * ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) = ((3 / 8 : Real) * (1 - delta)) ^ (2 ^ T) := by grind
      rw [e] at hmul
      have hhalf_le1 : (1 / 2 : Real) ≤ 1 := by
        rw [Real.div_le_iff Real.two_pos]
        exact Real.ofQ_le.mpr (by change (1 : Int) * (1 : Nat) ≤ (1 * 2 : Int) * (1 : Nat); omega)
      have hstep : (1 / 2 : Real) * (1 / 2 : Real) ^ (4 ^ k) ≤ (1 / 2 : Real) ^ (4 ^ k) := by
        have s := Real.mul_le_mul_of_nonneg_right hhalf_le1 (Real.pow_nonneg (Real.half_pos Real.zero_lt_one).1 (4 ^ k))
        have e2 : (1 : Real) * (1 / 2 : Real) ^ (4 ^ k) = (1 / 2 : Real) ^ (4 ^ k) := by grind
        rwa [e2] at s
      exact Real.le_trans h1 (Real.le_trans hmul (Real.le_trans hlb hstep))
    -- Contradict with K * 2^T < 4^k!
    have hexp : K * 2 ^ T < 4 ^ k := by
      have h4k_eq : 4 ^ k = 2 ^ (2 * k) := by
        have h4 : (4 : Nat) = 2 ^ 2 := rfl
        rw [h4, ← Nat.pow_mul]
      rw [h4k_eq]
      have h2k_ge : T + K + 1 ≤ 2 * k := by omega
      have hpow_mono : 2 ^ (T + K + 1) ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) h2k_ge
      have hK_lt : K < 2 ^ (K + 1) := Nat.lt_trans (Nat.lt_succ_self K) Nat.lt_two_pow_self
      have h2T : 0 < 2 ^ T := Nat.pow_pos (by omega)
      have hmul_lt : K * 2 ^ T < 2 ^ (K + 1) * 2 ^ T := Nat.mul_lt_mul_of_pos_right hK_lt h2T
      have hsplit : 2 ^ (T + K + 1) = 2 ^ (K + 1) * 2 ^ T := by
        have e : T + K + 1 = (K + 1) + T := by omega
        rw [e, Nat.pow_add]
      omega
    have hlt := Real.half_pow_lt hexp
    exact hlt.2 (Real.le_antisymm hlt.1 hle_chain)

end MatrixSignComp

#print axioms MatrixSignComp.theorem_1_universal_upper_bound
#print axioms MatrixSignComp.theorem_2_cubic_comp_lower_bound
#print axioms MatrixSignComp.theorem_3_piStar_quartic_upper_bound
#print axioms MatrixSignComp.theorem_4a_superexponential_separation
#print axioms MatrixSignComp.theorem_4b_linear_lower_bound
