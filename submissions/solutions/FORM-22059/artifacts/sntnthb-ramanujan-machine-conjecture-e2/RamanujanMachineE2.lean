/-
  FORM-22059 Part 1: Proof of an Open Continued Fraction Conjecture for e
  from Raayoni et al., "Generating conjectures on fundamental constants
  with the Ramanujan Machine" (arXiv:1907.00205, Table 3, row 10;
  Nature 590, 2021, Supplementary Information Table 1, row 10).

  Conjecture (marked "new and unproven" in arXiv:1907.00205 and Nature 590 SI):

      3 / (-10 + 4e) = 3 + 4 / (8 + 20 / (15 + 54 / (24 + 112 / ...)))

  with partial denominators a_n = (n + 1)(n + 3) for n >= 0 and
  partial numerators b_n = (n + 3) * n^2 for n >= 1.
  (Erratum note: the Polynomials column of Table 3 / SI Table 1 prints a minus
  sign typo b_n = -(n + 3) * n^2, contradicting the plus signs in the Formula
  column; Raz et al. 2025, arXiv:2502.17533 Table 2 row 5 proved the minus-sign
  variant 3e / (2(e - 1)), leaving this conjecture unresolved.)

  This file is 100% standalone pure Lean 4 (v4.36.0, Init-only, zero imports,
  zero custom axioms, complete proofs).
-/

namespace RamanujanMachineE2

/-! ## Section 1: Basic Natural Number & Factorial Helpers -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold fact
    exact Nat.mul_pos (Nat.succ_pos n) ih

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem two_pow_le_fact (n : Nat) : 2 ^ n ≤ fact (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, fact_succ]
    have h1 : 2 ≤ n + 2 := by omega
    calc 2 ^ n * 2 = 2 * 2 ^ n := Nat.mul_comm _ _
      _ ≤ (n + 2) * fact (n + 1) := Nat.mul_le_mul h1 ih

theorem pow_two_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih (by decide)

theorem fact_ge_succ (n : Nat) : n ≤ fact n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      rw [fact_succ]
      have hp : 1 ≤ fact (m + 1) := fact_pos (m + 1)
      calc m + 2 = (m + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ (m + 2) * fact (m + 1) := Nat.mul_le_mul_left (m + 2) hp

/-! ## Section 2: Exact Rational Arithmetic Q (Unreduced Fractions) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

def qOfInt (z : Int) : Q := ⟨z, 1, Nat.one_pos⟩
def qOfNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.one_pos⟩
def qZero : Q := qOfNat 0
def qOne : Q := qOfNat 1

def qEq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def qSub (a b : Q) : Q := qAdd a (qNeg b)

def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qAbs (a : Q) : Q := ⟨Int.ofNat a.num.natAbs, a.den, a.den_pos⟩

def qInvPos (a : Q) (ha : 0 < a.num) : Q :=
  ⟨(a.den : Int), a.num.toNat, by omega⟩

def qDivPos (a b : Q) (hb : 0 < b.num) : Q :=
  qMul a (qInvPos b hb)

theorem qDen_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem qPos_iff (a : Q) : qLt qZero a ↔ 0 < a.num := by
  unfold qLt qZero qOfNat
  simp

theorem qNonneg_iff (a : Q) : qLe qZero a ↔ 0 ≤ a.num := by
  unfold qLe qZero qOfNat
  simp

theorem qEq_refl (a : Q) : qEq a a := rfl

theorem qEq_symm {a b : Q} (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans {a b c : Q} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb : (b.den : Int) ≠ 0 := Int.ne_of_gt (qDen_int_pos b)
  have h : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h

theorem qLe_refl (a : Q) : qLe a a := Int.le_refl _

theorem qLe_trans {a b c : Q} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  unfold qLe at *
  have ha : (0 : Int) < a.den := qDen_int_pos a
  have hb : (0 : Int) < b.den := qDen_int_pos b
  have hc : (0 : Int) < c.den := qDen_int_pos c
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := h1'
      _ = b.num * (c.den : Int) * (a.den : Int) := hmid
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := h2'
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.le_of_mul_le_mul_right h3 hb

theorem qLt_of_qLe_of_qLt {a b c : Q} (h1 : qLe a b) (h2 : qLt b c) : qLt a c := by
  unfold qLe qLt at *
  have ha : (0 : Int) < a.den := qDen_int_pos a
  have hb : (0 : Int) < b.den := qDen_int_pos b
  have hc : (0 : Int) < c.den := qDen_int_pos c
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := h1'
      _ = b.num * (c.den : Int) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ < c.num * (b.den : Int) * (a.den : Int) := h2'
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem qLt_of_qLt_of_qLe {a b c : Q} (h1 : qLt a b) (h2 : qLe b c) : qLt a c := by
  unfold qLe qLt at *
  have ha : (0 : Int) < a.den := qDen_int_pos a
  have hb : (0 : Int) < b.den := qDen_int_pos b
  have hc : (0 : Int) < c.den := qDen_int_pos c
  have h1' : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = a.num * (b.den : Int) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ < b.num * (a.den : Int) * (c.den : Int) := h1'
      _ = b.num * (c.den : Int) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := h2'
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem qLe_of_qEq {a b : Q} (h : qEq a b) : qLe a b := Int.le_of_eq h
theorem qLe_of_qLt {a b : Q} (h : qLt a b) : qLe a b := Int.le_of_lt h

theorem qLt_trans {a b c : Q} (h1 : qLt a b) (h2 : qLt b c) : qLt a c :=
  qLt_of_qLe_of_qLt (qLe_of_qLt h1) h2

theorem qAdd_comm (a b : Q) : qEq (qAdd a b) (qAdd b a) := by
  unfold qEq qAdd
  simp only [Int.natCast_mul]
  grind

theorem qAdd_congr {a1 a2 b1 b2 : Q} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qAdd a1 b1) (qAdd a2 b2) := by
  unfold qEq qAdd at *
  simp only [Int.natCast_mul]
  grind

theorem qNeg_congr {a b : Q} (h : qEq a b) : qEq (qNeg a) (qNeg b) := by
  unfold qEq qNeg at *
  simp [Int.neg_mul, h]

theorem qSub_congr {a1 a2 b1 b2 : Q} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qSub a1 b1) (qSub a2 b2) :=
  qAdd_congr ha (qNeg_congr hb)

theorem qMul_congr {a1 a2 b1 b2 : Q} (ha : qEq a1 a2) (hb : qEq b1 b2) :
    qEq (qMul a1 b1) (qMul a2 b2) := by
  unfold qEq qMul at *
  simp only [Int.natCast_mul]
  grind

theorem qAbs_nonneg (a : Q) : qLe qZero (qAbs a) := by
  rw [qNonneg_iff]
  exact Int.natCast_nonneg _

theorem qAbs_congr {a b : Q} (h : qEq a b) : qEq (qAbs a) (qAbs b) := by
  unfold qEq qAbs at *
  have h1 : (a.num * (b.den : Int)).natAbs = (b.num * (a.den : Int)).natAbs := by rw [h]
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
  exact congrArg Int.ofNat h1

theorem qAbs_sub_comm (a b : Q) : qEq (qAbs (qSub a b)) (qAbs (qSub b a)) := by
  unfold qEq qAbs qSub qAdd qNeg
  simp only [Int.natCast_mul]
  have hneg : -(a.num * (b.den : Int) + -b.num * (a.den : Int)) =
               b.num * (a.den : Int) + -a.num * (b.den : Int) := by grind
  have habs : (a.num * (b.den : Int) + -b.num * (a.den : Int)).natAbs =
              (b.num * (a.den : Int) + -a.num * (b.den : Int)).natAbs := by
    rw [← hneg, Int.natAbs_neg]
  rw [habs, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem qAbs_eq_self_of_nonneg {a : Q} (h : qLe qZero a) : qEq (qAbs a) a := by
  rw [qNonneg_iff] at h
  unfold qEq qAbs
  have h1 : Int.ofNat a.num.natAbs = a.num := Int.natAbs_of_nonneg h
  rw [h1]

theorem qAbs_neg (a : Q) : qEq (qAbs (qNeg a)) (qAbs a) := by
  unfold qEq qAbs qNeg
  simp

theorem qAbs_mul (a b : Q) : qEq (qAbs (qMul a b)) (qMul (qAbs a) (qAbs b)) := by
  unfold qEq qAbs qMul
  simp [Int.natAbs_mul]

theorem qAbs_add_le (a b : Q) : qLe (qAbs (qAdd a b)) (qAdd (qAbs a) (qAbs b)) := by
  unfold qLe qAbs qAdd
  simp only [Int.natCast_mul]
  have h1 : (a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs ≤
            (a.num * (b.den : Int)).natAbs + (b.num * (a.den : Int)).natAbs :=
    Int.natAbs_add_le _ _
  have h2 : Int.ofNat (a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs ≤
            Int.ofNat a.num.natAbs * (b.den : Int) + Int.ofNat b.num.natAbs * (a.den : Int) := by
    have := Int.ofNat_le.mpr h1
    simp only [Int.natCast_add, Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul] at this
    exact this
  exact Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos (qDen_int_pos a) (qDen_int_pos b)))

theorem qAbs_sub_le (a b c : Q) : qLe (qAbs (qSub a c)) (qAdd (qAbs (qSub a b)) (qAbs (qSub b c))) := by
  have heq : qEq (qSub a c) (qAdd (qSub a b) (qSub b c)) := by
    unfold qEq qSub qAdd qNeg
    simp only [Int.natCast_mul]
    grind
  exact qLe_trans (qLe_of_qEq (qAbs_congr heq)) (qAbs_add_le (qSub a b) (qSub b c))

theorem qAdd_lt_qAdd {a b c d : Q} (h1 : qLt a b) (h2 : qLt c d) :
    qLt (qAdd a c) (qAdd b d) := by
  unfold qLt qAdd at *
  simp only [Int.natCast_mul]
  have ha := qDen_int_pos a; have hb := qDen_int_pos b
  have hc := qDen_int_pos c; have hd := qDen_int_pos d
  have s1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) <
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have := Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos hc hd)
    grind
  have s2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) <
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have := Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos ha hb)
    grind
  rw [Int.add_mul, Int.add_mul]
  exact Int.add_lt_add s1 s2

theorem qHalf_pos {e : Q} (he : qLt qZero e) :
    qLt qZero (qMul e ⟨1, 2, by decide⟩) ∧
    qEq (qAdd (qMul e ⟨1, 2, by decide⟩) (qMul e ⟨1, 2, by decide⟩)) e := by
  rw [qPos_iff] at he
  constructor
  · rw [qPos_iff]; unfold qMul; dsimp; omega
  · unfold qEq qAdd qMul; simp only [Int.natCast_mul]; grind

theorem qDivPos_congr {a1 a2 b1 b2 : Q} (ha : qEq a1 a2) (hb : qEq b1 b2)
    (hb1 : 0 < b1.num) (hb2 : 0 < b2.num) :
    qEq (qDivPos a1 b1 hb1) (qDivPos a2 b2 hb2) := by
  unfold qEq qDivPos qMul qInvPos at *
  simp only [Int.natCast_mul]
  have h1 : (b1.num.toNat : Int) = b1.num := by omega
  have h2 : (b2.num.toNat : Int) = b2.num := by omega
  rw [h1, h2]
  grind

theorem qMul_invPos {a : Q} (ha : 0 < a.num) : qEq (qMul a (qInvPos a ha)) qOne := by
  unfold qEq qMul qInvPos qOne qOfNat
  simp only [Int.natCast_mul]
  have h1 : (a.num.toNat : Int) = a.num := by omega
  rw [h1]
  grind

theorem qAdd_pos {a b : Q} (ha : 0 < a.num) (hb : 0 < b.num) : 0 < (qAdd a b).num := by
  unfold qAdd; dsimp
  have := qDen_int_pos a; have := qDen_int_pos b
  have h1 : 0 < a.num * (b.den : Int) := Int.mul_pos ha (qDen_int_pos b)
  have h2 : 0 < b.num * (a.den : Int) := Int.mul_pos hb (qDen_int_pos a)
  omega

theorem qMul_pos {a b : Q} (ha : 0 < a.num) (hb : 0 < b.num) : 0 < (qMul a b).num := by
  unfold qMul; dsimp
  exact Int.mul_pos ha hb

theorem qDivPos_pos {a b : Q} (ha : 0 < a.num) (hb : 0 < b.num) : 0 < (qDivPos a b hb).num := by
  unfold qDivPos qInvPos
  exact qMul_pos ha (qDen_int_pos b)

theorem qMul_le_qMul_of_nonneg {a b c d : Q}
    (ha : qLe qZero a) (hc : qLe qZero c) (hab : qLe a b) (hcd : qLe c d) :
    qLe (qMul a c) (qMul b d) := by
  rw [qNonneg_iff] at ha hc
  unfold qLe qMul at *
  simp only [Int.natCast_mul]
  have hdb := qDen_int_pos b; have hdd := qDen_int_pos d
  have hda := qDen_int_pos a; have hdc := qDen_int_pos c
  have hb0 : 0 ≤ b.num := by
    have : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (Int.le_of_lt hdb)
    have : 0 ≤ b.num * (a.den : Int) := Int.le_trans this hab
    exact Int.nonneg_of_mul_nonneg_left this hda
  have h1 : (a.num * (b.den : Int)) * (c.num * (d.den : Int)) ≤
            (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by
    have t1 : (a.num * (b.den : Int)) * (c.num * (d.den : Int)) ≤
              (b.num * (a.den : Int)) * (c.num * (d.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc (Int.le_of_lt hdd))
    have t2 : (b.num * (a.den : Int)) * (c.num * (d.den : Int)) ≤
              (b.num * (a.den : Int)) * (d.num * (c.den : Int)) :=
      Int.mul_le_mul_of_nonneg_left hcd (Int.mul_nonneg hb0 (Int.le_of_lt hda))
    exact Int.le_trans t1 t2
  have hl : a.num * c.num * ((b.den : Int) * (d.den : Int)) =
            (a.num * (b.den : Int)) * (c.num * (d.den : Int)) := by grind
  have hr : b.num * d.num * ((a.den : Int) * (c.den : Int)) =
            (b.num * (a.den : Int)) * (d.num * (c.den : Int)) := by grind
  rw [hl, hr]
  exact h1

/-! ## Section 3: Conjecture E2 Continued Fraction and Exact Equivalence Reduction -/

/-- Partial denominators a_n = (n + 1)(n + 3) for n >= 0. -/
def aE2 (n : Nat) : Nat := (n + 1) * (n + 3)

/-- Partial numerators b_n = (n + 3) * n^2 for n >= 1. -/
def bE2 (n : Nat) : Nat := (n + 3) * n * n

theorem aE2_pos (n : Nat) : 0 < aE2 n := by
  unfold aE2; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

theorem bE2_pos (n : Nat) : 0 < bE2 (n + 1) := by
  unfold bE2
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)

/-- Exact nested evaluation of the finite continued fraction from depth k down to 0,
    with tail value x > 0 at depth k. -/
def cfFrom : (k : Nat) → (x : Q) → 0 < x.num → Q
  | 0, x, _ => x
  | k + 1, x, hx =>
    let step := qAdd (qOfNat (aE2 k)) (qDivPos (qOfNat (bE2 (k + 1))) x hx)
    have hstep : 0 < step.num := by
      apply qAdd_pos
      · unfold qOfNat; dsimp; have := aE2_pos k; omega
      · apply qDivPos_pos _ hx
        unfold qOfNat; dsimp; have := bE2_pos k; omega
    cfFrom k step hstep

/-- The n-th finite truncation of Conjecture E2:
    3 + 4 / (8 + 20 / (15 + ... + b_n / a_n)). -/
def evalCF (n : Nat) : Q :=
  cfFrom n (qOfNat (aE2 n)) (by unfold qOfNat; dsimp; have := aE2_pos n; omega)

/-- Convergent numerator sequence shifted by +1:
    pE2 0 = p_{-1} = 1, pE2 1 = p_0 = 3, pE2 (n + 2) = a_{n+1} * pE2 (n+1) + b_{n+1} * pE2 n. -/
def pE2 : Nat → Nat
  | 0 => 1
  | 1 => 3
  | n + 2 => aE2 (n + 1) * pE2 (n + 1) + bE2 (n + 1) * pE2 n

/-- Convergent denominator sequence shifted by +1:
    qE2 0 = q_{-1} = 0, qE2 1 = q_0 = 1, qE2 (n + 2) = a_{n+1} * qE2 (n+1) + b_{n+1} * qE2 n. -/
def qE2 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => aE2 (n + 1) * qE2 (n + 1) + bE2 (n + 1) * qE2 n

theorem qE2_pos (n : Nat) : 0 < qE2 (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold qE2
    exact Nat.add_pos_left (Nat.mul_pos (aE2_pos (n + 1)) ih) _

/-- Möbius numerator and denominator for continued fraction folding. -/
def cfNum (k : Nat) (x : Q) : Q :=
  qAdd (qMul (qOfNat (pE2 k)) x) (qOfNat (bE2 k * pE2 (k - 1)))

def cfDen (k : Nat) (x : Q) : Q :=
  qAdd (qMul (qOfNat (qE2 k)) x) (qOfNat (bE2 k * qE2 (k - 1)))

theorem cfDen_pos (k : Nat) (x : Q) (hx : 0 < x.num) (hk : 1 ≤ k) :
    0 < (cfDen k x).num := by
  cases k with
  | zero => omega
  | succ m =>
    unfold cfDen qAdd qMul qOfNat; dsimp
    have hq : (0 : Int) < (qE2 (m + 1) : Int) := by have := qE2_pos m; omega
    have h1 : 0 < (qE2 (m + 1) : Int) * x.num := Int.mul_pos hq hx
    have h2 : 0 ≤ (bE2 (m + 1) : Int) * (qE2 m : Int) * (1 * (x.den : Int)) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        (by have := qDen_int_pos x; omega)
    have h3 : ((bE2 (m + 1) * qE2 m : Nat) : Int) = (bE2 (m + 1) : Int) * (qE2 m : Int) :=
      Int.natCast_mul _ _
    omega

/-- Möbius invariant for nested continued fraction evaluation. -/
theorem cfFrom_eq (k : Nat) (x : Q) (hx : 0 < x.num) (hk : 1 ≤ k) :
    qEq (cfFrom k x hx) (qDivPos (cfNum k x) (cfDen k x) (cfDen_pos k x hx hk)) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [cfFrom, cfNum, cfDen, Nat.add_sub_cancel, pE2, qE2, aE2, bE2,
                 qEq, qAdd, qDivPos, qMul, qInvPos, qOfNat, Int.natCast_mul]
      have hx' : (x.num.toNat : Int) = x.num := by omega
      simp [hx']
      grind
    | succ m =>
      let step := qAdd (qOfNat (aE2 (m + 1))) (qDivPos (qOfNat (bE2 (m + 2))) x hx)
      have hstep : 0 < step.num := by
        apply qAdd_pos
        · unfold qOfNat; dsimp; have := aE2_pos (m + 1); omega
        · apply qDivPos_pos _ hx
          unfold qOfNat; dsimp; have hb := bE2_pos (m + 1); change 0 < bE2 (m + 2) at hb; omega
      have hrec := ih step hstep (by omega)
      change qEq (cfFrom (m + 1) step hstep)
                 (qDivPos (cfNum (m + 2) x) (cfDen (m + 2) x) (cfDen_pos (m + 2) x hx hk))
      apply qEq_trans hrec
      have hd1 := cfDen_pos (m + 1) step hstep (by omega)
      have hd2 := cfDen_pos (m + 2) x hx hk
      have h1 : ((cfDen (m + 1) step).num.toNat : Int) = (cfDen (m + 1) step).num := by omega
      have h2 : ((cfDen (m + 2) x).num.toNat : Int) = (cfDen (m + 2) x).num := by omega
      have hx' : (x.num.toNat : Int) = x.num := by omega
      unfold qEq qDivPos qMul qInvPos
      simp only [Int.natCast_mul]
      rw [h1, h2]
      unfold cfNum cfDen step qAdd qDivPos qMul qInvPos qOfNat
      simp only [Nat.add_sub_cancel, pE2, qE2, Int.natCast_mul, Int.natCast_add]
      rw [hx']
      grind

/-- Exact identity: the literal nested continued fraction evalCF n equals p_n / q_n. -/
theorem evalCF_eq_pq (n : Nat) :
    qEq (evalCF n) ⟨(pE2 (n + 1) : Int), qE2 (n + 1), qE2_pos n⟩ := by
  cases n with
  | zero =>
    unfold evalCF cfFrom aE2 pE2 qE2 qEq qOfNat
    decide
  | succ m =>
    unfold evalCF
    have hx : 0 < (qOfNat (aE2 (m + 1))).num := by
      unfold qOfNat; dsimp; have := aE2_pos (m + 1); omega
    have h := cfFrom_eq (m + 1) (qOfNat (aE2 (m + 1))) hx (by omega)
    apply qEq_trans h
    have hd := cfDen_pos (m + 1) (qOfNat (aE2 (m + 1))) hx (by omega)
    have hd' : ((cfDen (m + 1) (qOfNat (aE2 (m + 1)))).num.toNat : Int) =
                (cfDen (m + 1) (qOfNat (aE2 (m + 1)))).num := by omega
    unfold qEq qDivPos qMul qInvPos
    simp only [Int.natCast_mul]
    rw [hd']
    unfold cfNum cfDen qAdd qMul qOfNat
    simp only [Nat.add_sub_cancel, pE2, qE2, Int.natCast_mul, Int.natCast_add]
    grind

/-- Reduced linear recurrence u_n, v_n:
    u_{-1} = 1, u_0 = 2, u_n = (n + 2) * u_{n-1} + n * u_{n-2}. -/
def uSeq : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n + 2 => (n + 3) * uSeq (n + 1) + (n + 1) * uSeq n

def vSeq : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => (n + 3) * vSeq (n + 1) + (n + 1) * vSeq n

theorem vSeq_pos (n : Nat) : 0 < vSeq (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold vSeq
    exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) ih) _

/-- Factorial lower bound: n! <= v_n for all n >= 0. -/
theorem fact_le_vSeq (n : Nat) : fact n ≤ vSeq (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fact_succ]
    unfold vSeq
    have h1 : (n + 1) * fact n ≤ (n + 3) * vSeq (n + 1) :=
      Nat.mul_le_mul (by omega) ih
    omega

/-- Exact equivalence scaling for p_n and q_n:
    2 * p_n = (n + 1)! * (n + 3) * u_n,  3 * q_n = (n + 1)! * (n + 3) * v_n. -/
theorem pq_reduction (n : Nat) :
    2 * pE2 (n + 1) = fact (n + 1) * (n + 3) * uSeq (n + 1) ∧
    3 * qE2 (n + 1) = fact (n + 1) * (n + 3) * vSeq (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      have ⟨hp1, hq1⟩ := ih (k + 1) (by omega)
      have ⟨hp0, hq0⟩ := ih k (by omega)
      change 2 * pE2 (k + 2) = fact (k + 2) * (k + 4) * uSeq (k + 2) at hp1
      change 3 * qE2 (k + 2) = fact (k + 2) * (k + 4) * vSeq (k + 2) at hq1
      have hf2 : fact (k + 2) = (k + 2) * fact (k + 1) := fact_succ (k + 1)
      have hf3 : fact (k + 3) = (k + 3) * fact (k + 2) := fact_succ (k + 2)
      rw [hf2] at hp1 hq1
      constructor
      · change 2 * (aE2 (k + 2) * pE2 (k + 2) + bE2 (k + 2) * pE2 (k + 1)) =
               fact (k + 3) * (k + 5) * ((k + 4) * uSeq (k + 2) + (k + 2) * uSeq (k + 1))
        unfold aE2 bE2
        rw [hf3, hf2]
        calc 2 * ((k + 2 + 1) * (k + 2 + 3) * pE2 (k + 2) + (k + 2 + 3) * (k + 2) * (k + 2) * pE2 (k + 1))
            = (k + 3) * (k + 5) * (2 * pE2 (k + 2)) + (k + 5) * (k + 2) * (k + 2) * (2 * pE2 (k + 1)) := by grind
          _ = (k + 3) * (k + 5) * ((k + 2) * fact (k + 1) * (k + 4) * uSeq (k + 2)) +
              (k + 5) * (k + 2) * (k + 2) * (fact (k + 1) * (k + 3) * uSeq (k + 1)) := by rw [hp1, hp0]
          _ = (k + 3) * ((k + 2) * fact (k + 1)) * (k + 5) * ((k + 4) * uSeq (k + 2) + (k + 2) * uSeq (k + 1)) := by grind
      · change 3 * (aE2 (k + 2) * qE2 (k + 2) + bE2 (k + 2) * qE2 (k + 1)) =
               fact (k + 3) * (k + 5) * ((k + 4) * vSeq (k + 2) + (k + 2) * vSeq (k + 1))
        unfold aE2 bE2
        rw [hf3, hf2]
        calc 3 * ((k + 2 + 1) * (k + 2 + 3) * qE2 (k + 2) + (k + 2 + 3) * (k + 2) * (k + 2) * qE2 (k + 1))
            = (k + 3) * (k + 5) * (3 * qE2 (k + 2)) + (k + 5) * (k + 2) * (k + 2) * (3 * qE2 (k + 1)) := by grind
          _ = (k + 3) * (k + 5) * ((k + 2) * fact (k + 1) * (k + 4) * vSeq (k + 2)) +
              (k + 5) * (k + 2) * (k + 2) * (fact (k + 1) * (k + 3) * vSeq (k + 1)) := by rw [hq1, hq0]
          _ = (k + 3) * ((k + 2) * fact (k + 1)) * (k + 5) * ((k + 4) * vSeq (k + 2) + (k + 2) * vSeq (k + 1)) := by grind

/-- Corollary: evalCF n = (3 * u_n) / (2 * v_n) for all n >= 0. -/
theorem evalCF_eq_uv (n : Nat) :
    qEq (evalCF n) ⟨(3 * uSeq (n + 1) : Int), 2 * vSeq (n + 1),
      Nat.mul_pos (by decide) (vSeq_pos n)⟩ := by
  apply qEq_trans (evalCF_eq_pq n)
  have ⟨hp, hq⟩ := pq_reduction n
  unfold qEq
  dsimp
  have hp' : (2 : Int) * (pE2 (n + 1) : Int) =
             (fact (n + 1) : Int) * ((n + 3 : Nat) : Int) * (uSeq (n + 1) : Int) := by
    have := congrArg (fun x : Nat => (x : Int)) hp
    simp only [Int.natCast_mul] at this
    exact this
  have hq' : (3 : Int) * (qE2 (n + 1) : Int) =
             (fact (n + 1) : Int) * ((n + 3 : Nat) : Int) * (vSeq (n + 1) : Int) := by
    have := congrArg (fun x : Nat => (x : Int)) hq
    simp only [Int.natCast_mul] at this
    exact this
  have hmul : (pE2 (n + 1) : Int) * ((2 * vSeq (n + 1) : Nat) : Int) * 3 =
              (3 * uSeq (n + 1) : Int) * (qE2 (n + 1) : Int) * 3 := by
    simp only [Int.natCast_mul]
    grind
  exact Int.eq_of_mul_eq_mul_right (by decide : (3 : Int) ≠ 0) hmul

theorem qAdd_le_qAdd {a b c d : Q} (hab : qLe a b) (hcd : qLe c d) :
    qLe (qAdd a c) (qAdd b d) := by
  unfold qLe qAdd at *
  simp only [Int.natCast_mul]
  have ha := Int.le_of_lt (qDen_int_pos a); have hb := Int.le_of_lt (qDen_int_pos b)
  have hc := Int.le_of_lt (qDen_int_pos c); have hd := Int.le_of_lt (qDen_int_pos d)
  have s1 := Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc hd)
  have s2 := Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg ha hb)
  grind

/-! ## Section 4: Exponential Series, Telescoping Series T(K, m), and Rational Bounds -/

/-- The k-th term 1 / k! of the exponential series. -/
def eTerm (k : Nat) : Q := ⟨1, fact k, fact_pos k⟩

/-- Partial sum E(K) = sum_{k=0}^{K} 1 / k!. -/
def eSum : Nat → Q
  | 0 => eTerm 0
  | K + 1 => qAdd (eSum K) (eTerm (K + 1))

/-- The k-th term 2 / (k! * (k+m+1)(k+m+2)(k+m+3)) of I_m. -/
def tTerm (k m : Nat) : Q :=
  ⟨2, fact k * (k + m + 1) * (k + m + 2) * (k + m + 3),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos k) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)⟩

/-- The telescoping certificate g(k, m) = 6 / (k! * (k+m+1)(k+m+2)(k+m+3)(k+m+4)). -/
def gTerm (k m : Nat) : Q :=
  ⟨6, fact k * (k + m + 1) * (k + m + 2) * (k + m + 3) * (k + m + 4),
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos k) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _))
      (Nat.succ_pos _)⟩

/-- Partial sum T(K, m) = sum_{k=0}^{K} tTerm k m. -/
def tSum : Nat → Nat → Q
  | 0, m => tTerm 0 m
  | K + 1, m => qAdd (tSum K m) (tTerm (K + 1) m)

/-- Exact termwise telescoping identity for all m >= 1 and k >= 0:
    m * t(k, m-1) - (m+2) * t(k, m) - t(k, m+1) = g(k, m) - g(k-1, m) (with g(-1, m) = 0). -/
theorem tTerm_telescope_zero (m : Nat) :
    qEq (qSub (qSub (qMul (qOfNat (m + 1)) (tTerm 0 m))
                    (qMul (qOfNat (m + 3)) (tTerm 0 (m + 1))))
              (tTerm 0 (m + 2)))
        (gTerm 0 (m + 1)) := by
  simp only [qEq, qSub, qAdd, qNeg, qMul, qOfNat, tTerm, gTerm, fact, Int.natCast_mul, Int.natCast_add]
  grind

theorem tTerm_telescope_succ (k m : Nat) :
    qEq (qSub (qSub (qMul (qOfNat (m + 1)) (tTerm (k + 1) m))
                    (qMul (qOfNat (m + 3)) (tTerm (k + 1) (m + 1))))
              (tTerm (k + 1) (m + 2)))
        (qSub (gTerm (k + 1) (m + 1)) (gTerm k (m + 1))) := by
  simp only [qEq, qSub, qAdd, qNeg, qMul, qOfNat, tTerm, gTerm, Int.natCast_mul, Int.natCast_add]
  rw [fact_succ k]
  simp only [Int.natCast_mul, Int.natCast_add]
  grind

theorem qMul_add_distrib (c a b : Q) :
    qEq (qAdd (qMul c a) (qMul c b)) (qMul c (qAdd a b)) := by
  simp only [qEq, qAdd, qMul, Int.natCast_mul]; grind

theorem qMul_add_sub_distrib (c a b d : Q) :
    qEq (qAdd (qMul c (qSub a d)) (qMul c b)) (qMul c (qSub (qAdd a b) d)) := by
  simp only [qEq, qAdd, qSub, qNeg, qMul, Int.natCast_mul]; grind

theorem qLin3_add (c1 c2 a1 b1 a2 b2 a3 b3 : Q) :
    qEq (qSub (qSub (qMul c1 (qAdd a1 b1)) (qMul c2 (qAdd a2 b2))) (qAdd a3 b3))
        (qAdd (qSub (qSub (qMul c1 a1) (qMul c2 a2)) a3)
              (qSub (qSub (qMul c1 b1) (qMul c2 b2)) b3)) := by
  have h1 : qEq (qMul c1 (qAdd a1 b1)) (qAdd (qMul c1 a1) (qMul c1 b1)) :=
    qEq_symm (qMul_add_distrib c1 a1 b1)
  have h2 : qEq (qMul c2 (qAdd a2 b2)) (qAdd (qMul c2 a2) (qMul c2 b2)) :=
    qEq_symm (qMul_add_distrib c2 a2 b2)
  apply qEq_trans (qSub_congr (qSub_congr h1 h2) (qEq_refl _))
  have hsub : ∀ x1 y1 x2 y2 : Q,
      qEq (qSub (qAdd x1 y1) (qAdd x2 y2)) (qAdd (qSub x1 x2) (qSub y1 y2)) := by
    intro x1 y1 x2 y2; simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]; grind
  exact qEq_trans (qSub_congr (hsub _ _ _ _) (qEq_refl _)) (hsub _ _ _ _)

/-- Exact finite-K telescoping sum identity for all K >= 0 and m >= 1:
    (m+1) * T(K, m) - (m+3) * T(K, m+1) - T(K, m+2) = g(K, m+1). -/
theorem tSum_telescope (K m : Nat) :
    qEq (qSub (qSub (qMul (qOfNat (m + 1)) (tSum K m))
                    (qMul (qOfNat (m + 3)) (tSum K (m + 1))))
              (tSum K (m + 2)))
        (gTerm K (m + 1)) := by
  induction K with
  | zero => exact tTerm_telescope_zero m
  | succ K ih =>
    have hstep := tTerm_telescope_succ K m
    have hlin := qLin3_add (qOfNat (m + 1)) (qOfNat (m + 3))
      (tSum K m) (tTerm (K + 1) m)
      (tSum K (m + 1)) (tTerm (K + 1) (m + 1))
      (tSum K (m + 2)) (tTerm (K + 1) (m + 2))
    apply qEq_trans hlin
    apply qEq_trans (qAdd_congr ih hstep)
    simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul]
    grind

/-- Base case m = 0: tTerm k 0 = 2 * eTerm (k + 3). -/
theorem tTerm_zero_eq (k : Nat) :
    qEq (tTerm k 0) (qMul (qOfNat 2) (eTerm (k + 3))) := by
  simp only [qEq, tTerm, qMul, qOfNat, eTerm, Int.natCast_mul, Int.natCast_add]
  rw [fact_succ (k + 2), fact_succ (k + 1), fact_succ k]
  simp only [Int.natCast_mul, Int.natCast_add]
  grind

/-- Base case m = 0 partial sum: T(K, 0) = 2 * E(K + 3) - 5. -/
theorem tSum_zero_eq (K : Nat) :
    qEq (tSum K 0) (qSub (qMul (qOfNat 2) (eSum (K + 3))) (qOfNat 5)) := by
  induction K with
  | zero =>
    unfold tSum tTerm eSum eTerm qEq qSub qAdd qNeg qMul qOfNat fact
    decide
  | succ K ih =>
    unfold tSum
    have he : eSum (K + 1 + 3) = qAdd (eSum (K + 3)) (eTerm (K + 1 + 3)) := rfl
    rw [he]
    have ht := tTerm_zero_eq (K + 1)
    apply qEq_trans (qAdd_congr ih ht)
    simp only [qEq, qAdd, qSub, qNeg, qMul, qOfNat, Int.natCast_mul]
    grind

/-- Base case m = 1: tTerm k 1 = 2 * eTerm (k + 3) - 6 * eTerm (k + 4). -/
theorem tTerm_one_eq (k : Nat) :
    qEq (tTerm k 1) (qSub (qMul (qOfNat 2) (eTerm (k + 3))) (qMul (qOfNat 6) (eTerm (k + 4)))) := by
  simp only [qEq, tTerm, qSub, qAdd, qNeg, qMul, qOfNat, eTerm, Int.natCast_mul, Int.natCast_add]
  rw [fact_succ (k + 3), fact_succ (k + 2), fact_succ (k + 1), fact_succ k]
  simp only [Int.natCast_mul, Int.natCast_add]
  grind

/-- Base case m = 1 partial sum:
    -T(K, 1) = 2 * (2 * E(K + 3) - 5) - 1 + 6 * eTerm (K + 4). -/
theorem tSum_one_eq (K : Nat) :
    qEq (qNeg (tSum K 1))
        (qAdd (qSub (qMul (qOfNat 2) (qSub (qMul (qOfNat 2) (eSum (K + 3))) (qOfNat 5))) (qOfNat 1))
              (qMul (qOfNat 6) (eTerm (K + 4)))) := by
  induction K with
  | zero =>
    unfold tSum tTerm eSum eTerm qEq qSub qAdd qNeg qMul qOfNat fact
    decide
  | succ K ih =>
    unfold tSum
    have he : eSum (K + 1 + 3) = qAdd (eSum (K + 3)) (eTerm (K + 4)) := rfl
    rw [he]
    have ht := tTerm_one_eq (K + 1)
    have hneg : qEq (qNeg (qAdd (tSum K 1) (tTerm (K + 1) 1)))
                    (qAdd (qNeg (tSum K 1)) (qNeg (tTerm (K + 1) 1))) := by
      unfold qEq qNeg qAdd; simp only [Int.natCast_mul]; grind
    apply qEq_trans hneg
    apply qEq_trans (qAdd_congr ih (qNeg_congr ht))
    simp only [qEq, qAdd, qSub, qNeg, qMul, qOfNat, Int.natCast_mul]
    grind

/-- Geometric tail bound on E(K + d) - E(K):
    0 <= E(K + d) - E(K) <= 2 / 2^K - 2 / 2^(K + d). -/
theorem eSum_diff_bounds (K d : Nat) :
    qLe qZero (qSub (eSum (K + d)) (eSum K)) ∧
    qLe (qSub (eSum (K + d)) (eSum K))
        (qSub ⟨2, 2 ^ K, pow_two_pos K⟩ ⟨2, 2 ^ (K + d), pow_two_pos (K + d)⟩) := by
  induction d with
  | zero =>
    constructor
    · unfold qLe qZero qSub qAdd qNeg qOfNat; simp only [Int.natCast_mul]; grind
    · unfold qLe qSub qAdd qNeg; simp only [Int.natCast_mul]; grind
  | succ d ih =>
    have ⟨hlo, hhi⟩ := ih
    have he : eSum (K + (d + 1)) = qAdd (eSum (K + d)) (eTerm (K + d + 1)) := rfl
    rw [he]
    have hterm_pos : qLe qZero (eTerm (K + d + 1)) := by
      unfold qLe qZero qOfNat eTerm; dsimp; omega
    have hterm_le : qLe (eTerm (K + d + 1))
                        (qSub ⟨2, 2 ^ (K + d), pow_two_pos (K + d)⟩
                              ⟨2, 2 ^ (K + (d + 1)), pow_two_pos (K + (d + 1))⟩) := by
      simp only [qLe, eTerm, qSub, qAdd, qNeg, Int.natCast_mul]
      have hpow : ((2 ^ (K + (d + 1)) : Nat) : Int) = ((2 ^ (K + d) : Nat) : Int) * 2 := by
        have h : 2 ^ (K + (d + 1)) = 2 ^ (K + d) * 2 := by
          rw [show K + (d + 1) = (K + d) + 1 by omega, Nat.pow_succ]
        rw [h, Int.natCast_mul]; rfl
      rw [hpow]
      have hf' : ((2 ^ (K + d) : Nat) : Int) ≤ (fact (K + d + 1) : Int) :=
        Int.ofNat_le.mpr (two_pow_le_fact (K + d))
      have h2p : (0 : Int) < ((2 ^ (K + d) : Nat) : Int) := by
        have := pow_two_pos (K + d); omega
      have hmul := Int.mul_le_mul_of_nonneg_left hf' (by omega : (0 : Int) ≤ 2 * ((2 ^ (K + d) : Nat) : Int))
      grind
    have hsplit : qEq (qSub (qAdd (eSum (K + d)) (eTerm (K + d + 1))) (eSum K))
                      (qAdd (qSub (eSum (K + d)) (eSum K)) (eTerm (K + d + 1))) := by
      unfold qEq qSub qAdd qNeg; simp only [Int.natCast_mul]; grind
    constructor
    · apply qLe_trans _ (qLe_of_qEq (qEq_symm hsplit))
      have hz : qEq qZero (qAdd qZero qZero) := by unfold qEq qZero qAdd qOfNat; decide
      exact qLe_trans (qLe_of_qEq hz) (qAdd_le_qAdd hlo hterm_pos)
    · apply qLe_trans (qLe_of_qEq hsplit)
      apply qLe_trans (qAdd_le_qAdd hhi hterm_le)
      apply qLe_of_qEq
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul]; grind

/-- Upper bound: E(K) < 3 for all K >= 0. -/
theorem eSum_lt_three (K : Nat) : qLt (eSum K) (qOfNat 3) := by
  have ⟨_, hhi⟩ := eSum_diff_bounds 0 K
  simp only [Nat.zero_add] at hhi
  have hsub : qLt (qSub ⟨2, 2 ^ 0, pow_two_pos 0⟩ ⟨2, 2 ^ K, pow_two_pos K⟩) (qOfNat 2) := by
    simp only [qLt, qSub, qAdd, qNeg, qOfNat, Int.natCast_mul]
    have := pow_two_pos K; omega
  have h1 := qLt_of_qLe_of_qLt hhi hsub
  simp only [qLt, qSub, qAdd, qNeg, qOfNat, eSum, eTerm, fact, Int.natCast_mul] at h1 ⊢
  omega

/-- Lower bound: 8/3 < E(K) for all K >= 4. -/
theorem eSum_gt_eight_thirds (K : Nat) (hK : 4 ≤ K) :
    qLt ⟨8, 3, by decide⟩ (eSum K) := by
  have h4 : qLt ⟨8, 3, by decide⟩ (eSum 4) := by
    unfold eSum eTerm qLt qAdd fact; decide
  have ⟨hlo, _⟩ := eSum_diff_bounds 4 (K - 4)
  have hKe : 4 + (K - 4) = K := by omega
  rw [hKe] at hlo
  have hle : qLe (eSum 4) (eSum K) := by
    simp only [qLe, qZero, qSub, qAdd, qNeg, qOfNat, Int.natCast_mul, Int.neg_mul] at hlo ⊢
    omega
  exact qLt_of_qLt_of_qLe h4 hle

/-- Termwise bound: tTerm k m <= (2 / (m+1)^3) * eTerm k. -/
theorem tTerm_le_scaled_eTerm (k m : Nat) :
    qLe (tTerm k m)
        (qMul ⟨2, (m + 1) * (m + 1) * (m + 1), Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩
              (eTerm k)) := by
  unfold qLe tTerm qMul eTerm
  dsimp
  have h1 : (m + 1) ≤ (k + m + 1) := by omega
  have h2 : (m + 1) ≤ (k + m + 2) := by omega
  have h3 : (m + 1) ≤ (k + m + 3) := by omega
  have hprod : (m + 1) * (m + 1) * (m + 1) ≤ (k + m + 1) * (k + m + 2) * (k + m + 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hprod' : fact k * ((m + 1) * (m + 1) * (m + 1)) ≤
                fact k * ((k + m + 1) * (k + m + 2) * (k + m + 3)) :=
    Nat.mul_le_mul_left (fact k) hprod
  have hint : ((fact k * ((m + 1) * (m + 1) * (m + 1)) : Nat) : Int) ≤
              ((fact k * ((k + m + 1) * (k + m + 2) * (k + m + 3)) : Nat) : Int) :=
    Int.ofNat_le.mpr hprod'
  simp only [Int.natCast_mul] at hint ⊢
  grind

/-- Partial sum bound: 0 <= T(K, m) <= (2 / (m+1)^3) * E(K) < 6 / (m+1)^3. -/
theorem tSum_bounds (K m : Nat) :
    qLe qZero (tSum K m) ∧
    qLe (tSum K m)
        (qMul ⟨2, (m + 1) * (m + 1) * (m + 1), Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩
              (eSum K)) := by
  let c : Q := ⟨2, (m + 1) * (m + 1) * (m + 1),
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩
  induction K with
  | zero =>
    constructor
    · unfold qLe qZero qOfNat tSum tTerm; dsimp; omega
    · exact tTerm_le_scaled_eTerm 0 m
  | succ K ih =>
    have ⟨hlo, hhi⟩ := ih
    unfold tSum eSum
    constructor
    · have hz : qEq qZero (qAdd qZero qZero) := by unfold qEq qZero qAdd qOfNat; decide
      have ht0 : qLe qZero (tTerm (K + 1) m) := by unfold qLe qZero qOfNat tTerm; dsimp; omega
      exact qLe_trans (qLe_of_qEq hz) (qAdd_le_qAdd hlo ht0)
    · have ht := tTerm_le_scaled_eTerm (K + 1) m
      have hdist : qEq (qAdd (qMul c (eSum K)) (qMul c (eTerm (K + 1))))
                       (qMul c (qAdd (eSum K) (eTerm (K + 1)))) := by
        unfold qEq qAdd qMul; simp only [Int.natCast_mul]; grind
      exact qLe_trans (qAdd_le_qAdd hhi ht) (qLe_of_qEq hdist)

/-- Tail bound on T(K + d, m) - T(K, m):
    0 <= T(K + d, m) - T(K, m) <= (2 / (m+1)^3) * (E(K + d) - E(K)). -/
theorem tSum_diff_bounds (K d m : Nat) :
    qLe qZero (qSub (tSum (K + d) m) (tSum K m)) ∧
    qLe (qSub (tSum (K + d) m) (tSum K m))
        (qMul ⟨2, (m + 1) * (m + 1) * (m + 1), Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩
              (qSub (eSum (K + d)) (eSum K))) := by
  let c : Q := ⟨2, (m + 1) * (m + 1) * (m + 1),
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩
  induction d with
  | zero =>
    constructor
    · unfold qLe qZero qSub qAdd qNeg qOfNat; simp only [Int.natCast_mul]; grind
    · unfold qLe qSub qAdd qNeg qMul; simp only [Int.natCast_mul]; grind
  | succ d ih =>
    have ⟨hlo, hhi⟩ := ih
    have hts : tSum (K + (d + 1)) m = qAdd (tSum (K + d) m) (tTerm (K + d + 1) m) := rfl
    have hes : eSum (K + (d + 1)) = qAdd (eSum (K + d)) (eTerm (K + d + 1)) := rfl
    rw [hts, hes]
    have hsplit_t : qEq (qSub (qAdd (tSum (K + d) m) (tTerm (K + d + 1) m)) (tSum K m))
                        (qAdd (qSub (tSum (K + d) m) (tSum K m)) (tTerm (K + d + 1) m)) := by
      unfold qEq qSub qAdd qNeg; simp only [Int.natCast_mul]; grind
    constructor
    · apply qLe_trans _ (qLe_of_qEq (qEq_symm hsplit_t))
      have hz : qEq qZero (qAdd qZero qZero) := by unfold qEq qZero qAdd qOfNat; decide
      have ht0 : qLe qZero (tTerm (K + d + 1) m) := by unfold qLe qZero qOfNat tTerm; dsimp; omega
      exact qLe_trans (qLe_of_qEq hz) (qAdd_le_qAdd hlo ht0)
    · apply qLe_trans (qLe_of_qEq hsplit_t)
      have ht := tTerm_le_scaled_eTerm (K + d + 1) m
      exact qLe_trans (qAdd_le_qAdd hhi ht)
        (qLe_of_qEq (qMul_add_sub_distrib c (eSum (K + d)) (eTerm (K + d + 1)) (eSum K)))

/-! ## Section 5: Cauchy Reals, Exact Limit of Conjecture E2, and Effective Error Bound -/

/-- Helper: factorial is monotone. -/
theorem fact_mono {a b : Nat} (h : a ≤ b) : fact a ≤ fact b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [fact_succ]
      exact Nat.le_trans (ih hab) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · have ha : a = b + 1 := by omega
      rw [ha]; exact Nat.le_refl _

/-- Helper: z <= |z| in Q. -/
theorem qLe_qAbs (z : Q) : qLe z (qAbs z) := by
  unfold qLe qAbs; dsimp
  exact Int.mul_le_mul_of_nonneg_right (Int.le_natAbs) (Int.le_of_lt (qDen_int_pos z))

/-- Helper: | |a| - |b| | <= |a - b| in Q. -/
theorem qAbs_sub_qAbs_le (a b : Q) :
    qLe (qAbs (qSub (qAbs a) (qAbs b))) (qAbs (qSub a b)) := by
  simp only [qLe, qAbs, qSub, qAdd, qNeg, Int.natCast_mul]
  have ha := Int.le_of_lt (qDen_int_pos a)
  have hb := Int.le_of_lt (qDen_int_pos b)
  have h1 : (Int.ofNat a.num.natAbs * (b.den : Int) + -(Int.ofNat b.num.natAbs) * (a.den : Int)).natAbs ≤
            (a.num * (b.den : Int) + -b.num * (a.den : Int)).natAbs := by
    have htri : ∀ x y : Int, (Int.ofNat x.natAbs - Int.ofNat y.natAbs).natAbs ≤ (x - y).natAbs := by
      intro x y
      have hsub1 : (x - y).natAbs = (x + -y).natAbs := by rw [Int.sub_eq_add_neg]
      have hle1 : x.natAbs ≤ (x - y).natAbs + y.natAbs := by
        have h : x = (x - y) + y := by omega
        calc x.natAbs = ((x - y) + y).natAbs := by rw [← h]
          _ ≤ (x - y).natAbs + y.natAbs := Int.natAbs_add_le _ _
      have hle2 : y.natAbs ≤ (x - y).natAbs + x.natAbs := by
        have h : y = -(x - y) + x := by omega
        calc y.natAbs = (-(x - y) + x).natAbs := by rw [← h]
          _ ≤ (-(x - y)).natAbs + x.natAbs := Int.natAbs_add_le _ _
          _ = (x - y).natAbs + x.natAbs := by rw [Int.natAbs_neg]
      change ((x.natAbs : Int) - (y.natAbs : Int)).natAbs ≤ (x - y).natAbs
      omega
    have hx : Int.ofNat (a.num * (b.den : Int)).natAbs = Int.ofNat a.num.natAbs * (b.den : Int) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; simp [Int.natCast_mul]
    have hy : Int.ofNat (b.num * (a.den : Int)).natAbs = Int.ofNat b.num.natAbs * (a.den : Int) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; simp [Int.natCast_mul]
    have h := htri (a.num * (b.den : Int)) (b.num * (a.den : Int))
    rw [hx, hy] at h
    have heq1 : Int.ofNat a.num.natAbs * (b.den : Int) + -(Int.ofNat b.num.natAbs) * (a.den : Int) =
                Int.ofNat a.num.natAbs * (b.den : Int) - Int.ofNat b.num.natAbs * (a.den : Int) := by grind
    have heq2 : a.num * (b.den : Int) + -b.num * (a.den : Int) =
                a.num * (b.den : Int) - b.num * (a.den : Int) := by grind
    rw [heq1, heq2]; exact h
  exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h1)
    (Int.mul_nonneg ha hb)

/-- Helper: if a ≈ b then |a - b| ≈ 0. -/
theorem qAbs_sub_eq_zero_of_qEq {a b : Q} (h : qEq a b) : qEq (qAbs (qSub a b)) qZero := by
  unfold qEq at h
  simp only [qEq, qAbs, qSub, qAdd, qNeg, qZero, qOfNat, Int.natCast_mul]
  have h0 : a.num * (b.den : Int) + -b.num * (a.den : Int) = 0 := by grind
  rw [h0]; simp

/-- Helper: 2^n > n for all n. -/
theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Helper: for any positive rational eps, there exists N such that 2 / 2^N < eps. -/
theorem exists_two_div_pow_lt (eps : Q) (heps : qLt qZero eps) :
    ∃ N : Nat, qLt ⟨2, 2 ^ N, pow_two_pos N⟩ eps := by
  rw [qPos_iff] at heps
  refine ⟨2 * eps.den + 1, ?_⟩
  unfold qLt; dsimp
  have h1 : 2 * eps.den < 2 ^ (2 * eps.den + 1) := by
    have := nat_lt_two_pow (2 * eps.den + 1); omega
  have h2 : (2 : Int) * (eps.den : Int) < ((2 ^ (2 * eps.den + 1) : Nat) : Int) := by
    have := Int.ofNat_lt.mpr h1
    simp only [Int.natCast_mul] at this
    exact this
  have h3 : ((2 ^ (2 * eps.den + 1) : Nat) : Int) ≤ eps.num * ((2 ^ (2 * eps.den + 1) : Nat) : Int) := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ eps.num) (Int.natCast_nonneg (2 ^ (2 * eps.den + 1)))
    omega
  exact Int.lt_of_lt_of_le h2 h3

/-- Helper: for any positive rational eps, there exists N such that c / fact N < eps. -/
theorem exists_const_div_fact_lt (c : Nat) (eps : Q) (heps : qLt qZero eps) :
    ∃ N : Nat, qLt ⟨(c : Int), fact N, fact_pos N⟩ eps := by
  rw [qPos_iff] at heps
  refine ⟨c * eps.den + 1, ?_⟩
  unfold qLt; dsimp
  have h1 : c * eps.den + 1 ≤ fact (c * eps.den + 1) := fact_ge_succ _
  have h2 : (c : Int) * (eps.den : Int) < (fact (c * eps.den + 1) : Int) := by
    have := Int.ofNat_le.mpr h1
    simp only [Int.natCast_add, Int.natCast_mul] at this
    omega
  have h3 : (fact (c * eps.den + 1) : Int) ≤ eps.num * (fact (c * eps.den + 1) : Int) := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ eps.num) (by omega : (0 : Int) ≤ (fact (c * eps.den + 1) : Int))
    omega
  omega

/-- Cauchy sequences of rationals Q. -/
structure Cauchy where
  seq : Nat → Q
  isCauchy : ∀ eps : Q, qLt qZero eps →
    ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → qLt (qAbs (qSub (seq m) (seq n))) eps

/-- Equivalence of Cauchy sequences. -/
def cEq (a b : Cauchy) : Prop :=
  ∀ eps : Q, qLt qZero eps →
    ∃ N : Nat, ∀ n : Nat, N ≤ n → qLt (qAbs (qSub (a.seq n) (b.seq n))) eps

theorem cEq_refl (a : Cauchy) : cEq a a := by
  intro eps heps
  refine ⟨0, fun n _ => qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_sub_eq_zero_of_qEq (qEq_refl _))) heps⟩

theorem cEq_symm {a b : Cauchy} (h : cEq a b) : cEq b a := by
  intro eps heps
  obtain ⟨N, hN⟩ := h eps heps
  refine ⟨N, fun n hn => qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_sub_comm _ _)) (hN n hn)⟩

theorem cEq_trans {a b c : Cauchy} (h1 : cEq a b) (h2 : cEq b c) : cEq a c := by
  intro eps heps
  have ⟨hhpos, hheq⟩ := qHalf_pos heps
  obtain ⟨N1, hN1⟩ := h1 _ hhpos
  obtain ⟨N2, hN2⟩ := h2 _ hhpos
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have htri := qAbs_sub_le (a.seq n) (b.seq n) (c.seq n)
  have hsum := qAdd_lt_qAdd (hN1 n hn1) (hN2 n hn2)
  exact qLt_of_qLe_of_qLt htri (qLt_of_qLt_of_qLe hsum (qLe_of_qEq hheq))

/-- Real numbers constructed as the quotient of Cauchy sequences of rationals. -/
def Real : Type := Quot cEq

def cConst (q : Q) : Cauchy where
  seq := fun _ => q
  isCauchy := fun _eps heps => ⟨0, fun _ _ _ _ =>
    qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_sub_eq_zero_of_qEq (qEq_refl q))) heps⟩

def cAdd (a b : Cauchy) : Cauchy where
  seq := fun n => qAdd (a.seq n) (b.seq n)
  isCauchy := fun eps heps => by
    have ⟨hhpos, hheq⟩ := qHalf_pos heps
    obtain ⟨N1, hN1⟩ := a.isCauchy _ hhpos
    obtain ⟨N2, hN2⟩ := b.isCauchy _ hhpos
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hsp : qEq (qSub (qAdd (a.seq m) (b.seq m)) (qAdd (a.seq n) (b.seq n)))
                   (qAdd (qSub (a.seq m) (a.seq n)) (qSub (b.seq m) (b.seq n))) := by
      simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]; grind
    have htri := qLe_trans (qLe_of_qEq (qAbs_congr hsp)) (qAbs_add_le _ _)
    exact qLt_of_qLe_of_qLt htri (qLt_of_qLt_of_qLe (qAdd_lt_qAdd (hN1 m n hm1 hn1) (hN2 m n hm2 hn2)) (qLe_of_qEq hheq))

def cNeg (a : Cauchy) : Cauchy where
  seq := fun n => qNeg (a.seq n)
  isCauchy := fun eps heps => by
    obtain ⟨N, hN⟩ := a.isCauchy eps heps
    refine ⟨N, fun m n hm hn => ?_⟩
    have hsp : qEq (qAbs (qSub (qNeg (a.seq m)) (qNeg (a.seq n))))
                   (qAbs (qSub (a.seq m) (a.seq n))) := by
      have h1 : qEq (qSub (qNeg (a.seq m)) (qNeg (a.seq n))) (qNeg (qSub (a.seq m) (a.seq n))) := by
        simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]; grind
      exact qEq_trans (qAbs_congr h1) (qAbs_neg _)
    exact qLt_of_qLe_of_qLt (qLe_of_qEq hsp) (hN m n hm hn)

def cSub (a b : Cauchy) : Cauchy := cAdd a (cNeg b)

def cAbs (a : Cauchy) : Cauchy where
  seq := fun n => qAbs (a.seq n)
  isCauchy := fun eps heps => by
    obtain ⟨N, hN⟩ := a.isCauchy eps heps
    exact ⟨N, fun m n hm hn => qLt_of_qLe_of_qLt (qAbs_sub_qAbs_le _ _) (hN m n hm hn)⟩

/-- Boundedness of any Cauchy sequence. -/
theorem cauchy_bounded (a : Cauchy) :
    ∃ B : Nat, 0 < B ∧ ∀ n : Nat, qLe (qAbs (a.seq n)) (qOfNat B) := by
  obtain ⟨N, hN⟩ := a.isCauchy qOne (by unfold qLt qZero qOne qOfNat; decide)
  have hfin : ∀ M : Nat, ∃ B : Nat, 0 < B ∧ ∀ k : Nat, k ≤ M → qLe (qAbs (a.seq k)) (qOfNat B) := by
    intro M
    induction M with
    | zero =>
      refine ⟨(a.seq 0).num.natAbs + 1, by omega, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      unfold qLe qAbs qOfNat; dsimp
      have h1 : (a.seq 0).num.natAbs ≤ ((a.seq 0).num.natAbs + 1) * (a.seq 0).den :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (a.seq 0).den_pos)
      have h2 := Int.ofNat_le.mpr h1
      simp only [Int.natCast_mul] at h2
      grind
    | succ M ih =>
      obtain ⟨B, hBp, hB⟩ := ih
      refine ⟨B + (a.seq (M + 1)).num.natAbs + 1, by omega, fun k hk => ?_⟩
      by_cases hle : k ≤ M
      · apply qLe_trans (hB k hle)
        unfold qLe qOfNat; dsimp; omega
      · have hke : k = M + 1 := by omega
        subst hke
        unfold qLe qAbs qOfNat; dsimp
        have h1 : (a.seq (M + 1)).num.natAbs ≤ (B + (a.seq (M + 1)).num.natAbs + 1) * (a.seq (M + 1)).den :=
          Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (a.seq (M + 1)).den_pos)
        have h2 := Int.ofNat_le.mpr h1
        simp only [Int.natCast_mul] at h2
        grind
  obtain ⟨B, hBp, hB⟩ := hfin N
  refine ⟨B + 1, by omega, fun n => ?_⟩
  by_cases hn : n ≤ N
  · apply qLe_trans (hB n hn)
    unfold qLe qOfNat; dsimp; omega
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    have htri : qLe (qAbs (a.seq n)) (qAdd (qAbs (qSub (a.seq n) (a.seq N))) (qAbs (a.seq N))) := by
      have heq : qEq (a.seq n) (qAdd (qSub (a.seq n) (a.seq N)) (a.seq N)) := by
        simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul]; grind
      exact qLe_trans (qLe_of_qEq (qAbs_congr heq)) (qAbs_add_le _ _)
    have h1 := qAdd_le_qAdd (qLe_of_qLt hdiff) (hB N (Nat.le_refl N))
    have h2 : qEq (qAdd qOne (qOfNat B)) (qOfNat (B + 1)) := by
      simp only [qEq, qAdd, qOne, qOfNat, Int.natCast_add]; omega
    exact qLe_trans htri (qLe_trans h1 (qLe_of_qEq h2))

def cMul (a b : Cauchy) : Cauchy where
  seq := fun n => qMul (a.seq n) (b.seq n)
  isCauchy := fun eps heps => by
    obtain ⟨Ba, hBap, hBa⟩ := cauchy_bounded a
    obtain ⟨Bb, hBbp, hBb⟩ := cauchy_bounded b
    have ⟨hhpos, hheq⟩ := qHalf_pos heps
    let ea : Q := qMul (qMul eps ⟨1, 2, by decide⟩) ⟨1, Bb, hBbp⟩
    let eb : Q := qMul (qMul eps ⟨1, 2, by decide⟩) ⟨1, Ba, hBap⟩
    have hea : qLt qZero ea := (qPos_iff _).mpr (qMul_pos ((qPos_iff _).mp hhpos) (by dsimp; omega))
    have heb : qLt qZero eb := (qPos_iff _).mpr (qMul_pos ((qPos_iff _).mp hhpos) (by dsimp; omega))
    obtain ⟨N1, hN1⟩ := a.isCauchy ea hea
    obtain ⟨N2, hN2⟩ := b.isCauchy eb heb
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hsp : qEq (qSub (qMul (a.seq m) (b.seq m)) (qMul (a.seq n) (b.seq n)))
                   (qAdd (qMul (qSub (a.seq m) (a.seq n)) (b.seq m))
                         (qMul (a.seq n) (qSub (b.seq m) (b.seq n)))) := by
      simp only [qEq, qSub, qAdd, qNeg, qMul, Int.natCast_mul]; grind
    have htri := qLe_trans (qLe_of_qEq (qAbs_congr hsp)) (qAbs_add_le _ _)
    have ht1 : qLt (qAbs (qMul (qSub (a.seq m) (a.seq n)) (b.seq m))) (qMul eps ⟨1, 2, by decide⟩) := by
      have h1 := qLe_of_qEq (qAbs_mul (qSub (a.seq m) (a.seq n)) (b.seq m))
      have h2 := qMul_le_qMul_of_nonneg (qAbs_nonneg _) (qAbs_nonneg _) (qLe_of_qLt (hN1 m n hm1 hn1)) (hBb m)
      have h3 : qLt (qMul (qAbs (qSub (a.seq m) (a.seq n))) (qOfNat Bb)) (qMul ea (qOfNat Bb)) := by
        have hlt := hN1 m n hm1 hn1
        simp only [qLt, qMul, qOfNat, Int.natCast_mul] at hlt ⊢
        have hBb0 : (0 : Int) < (Bb : Int) := by omega
        have := Int.mul_lt_mul_of_pos_right hlt hBb0
        grind
      have h4 : qEq (qMul ea (qOfNat Bb)) (qMul eps ⟨1, 2, by decide⟩) := by
        simp only [qEq, ea, qMul, qOfNat, Int.natCast_mul]; grind
      exact qLt_of_qLe_of_qLt (qLe_trans h1 (qMul_le_qMul_of_nonneg (qAbs_nonneg _) (qAbs_nonneg _) (qLe_refl _) (hBb m)))
        (qLt_of_qLt_of_qLe h3 (qLe_of_qEq h4))
    have ht2 : qLt (qAbs (qMul (a.seq n) (qSub (b.seq m) (b.seq n)))) (qMul eps ⟨1, 2, by decide⟩) := by
      have h1 := qLe_of_qEq (qAbs_mul (a.seq n) (qSub (b.seq m) (b.seq n)))
      have h3 : qLt (qMul (qOfNat Ba) (qAbs (qSub (b.seq m) (b.seq n)))) (qMul (qOfNat Ba) eb) := by
        have hlt := hN2 m n hm2 hn2
        simp only [qLt, qMul, qOfNat, Int.natCast_mul] at hlt ⊢
        have hBa0 : (0 : Int) < (Ba : Int) := by omega
        have := Int.mul_lt_mul_of_pos_right hlt hBa0
        grind
      have h4 : qEq (qMul (qOfNat Ba) eb) (qMul eps ⟨1, 2, by decide⟩) := by
        simp only [qEq, eb, qMul, qOfNat, Int.natCast_mul]; grind
      exact qLt_of_qLe_of_qLt (qLe_trans h1 (qMul_le_qMul_of_nonneg (qAbs_nonneg _) (qAbs_nonneg _) (hBa n) (qLe_refl _)))
        (qLt_of_qLt_of_qLe h3 (qLe_of_qEq h4))
    exact qLt_of_qLe_of_qLt htri (qLt_of_qLt_of_qLe (qAdd_lt_qAdd ht1 ht2) (qLe_of_qEq hheq))

/-- Congruence of Cauchy operations under cEq. -/
theorem cAdd_congr {a1 a2 b1 b2 : Cauchy} (ha : cEq a1 a2) (hb : cEq b1 b2) :
    cEq (cAdd a1 b1) (cAdd a2 b2) := by
  intro eps heps
  have ⟨hhpos, hheq⟩ := qHalf_pos heps
  obtain ⟨N1, hN1⟩ := ha _ hhpos
  obtain ⟨N2, hN2⟩ := hb _ hhpos
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hsp : qEq (qSub (qAdd (a1.seq n) (b1.seq n)) (qAdd (a2.seq n) (b2.seq n)))
                 (qAdd (qSub (a1.seq n) (a2.seq n)) (qSub (b1.seq n) (b2.seq n))) := by
    simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]; grind
  have htri := qLe_trans (qLe_of_qEq (qAbs_congr hsp)) (qAbs_add_le _ _)
  exact qLt_of_qLe_of_qLt htri (qLt_of_qLt_of_qLe (qAdd_lt_qAdd (hN1 n hn1) (hN2 n hn2)) (qLe_of_qEq hheq))

theorem cNeg_congr {a1 a2 : Cauchy} (ha : cEq a1 a2) : cEq (cNeg a1) (cNeg a2) := by
  intro eps heps
  obtain ⟨N, hN⟩ := ha eps heps
  refine ⟨N, fun n hn => ?_⟩
  have hsp : qEq (qAbs (qSub (qNeg (a1.seq n)) (qNeg (a2.seq n))))
                 (qAbs (qSub (a1.seq n) (a2.seq n))) := by
    have h1 : qEq (qSub (qNeg (a1.seq n)) (qNeg (a2.seq n))) (qNeg (qSub (a1.seq n) (a2.seq n))) := by
      simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]; grind
    exact qEq_trans (qAbs_congr h1) (qAbs_neg _)
  exact qLt_of_qLe_of_qLt (qLe_of_qEq hsp) (hN n hn)

theorem cSub_congr {a1 a2 b1 b2 : Cauchy} (ha : cEq a1 a2) (hb : cEq b1 b2) :
    cEq (cSub a1 b1) (cSub a2 b2) :=
  cAdd_congr ha (cNeg_congr hb)

theorem cAbs_congr {a1 a2 : Cauchy} (ha : cEq a1 a2) : cEq (cAbs a1) (cAbs a2) := by
  intro eps heps
  obtain ⟨N, hN⟩ := ha eps heps
  exact ⟨N, fun n hn => qLt_of_qLe_of_qLt (qAbs_sub_qAbs_le _ _) (hN n hn)⟩

theorem cMul_congr {a1 a2 b1 b2 : Cauchy} (ha : cEq a1 a2) (hb : cEq b1 b2) :
    cEq (cMul a1 b1) (cMul a2 b2) := by
  intro eps heps
  obtain ⟨Ba, hBap, hBa⟩ := cauchy_bounded a2
  obtain ⟨Bb, hBbp, hBb⟩ := cauchy_bounded b1
  have ⟨hhpos, hheq⟩ := qHalf_pos heps
  let ea : Q := qMul (qMul eps ⟨1, 2, by decide⟩) ⟨1, Bb, hBbp⟩
  let eb : Q := qMul (qMul eps ⟨1, 2, by decide⟩) ⟨1, Ba, hBap⟩
  have hea : qLt qZero ea := (qPos_iff _).mpr (qMul_pos ((qPos_iff _).mp hhpos) (by dsimp; omega))
  have heb : qLt qZero eb := (qPos_iff _).mpr (qMul_pos ((qPos_iff _).mp hhpos) (by dsimp; omega))
  obtain ⟨N1, hN1⟩ := ha ea hea
  obtain ⟨N2, hN2⟩ := hb eb heb
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hsp : qEq (qSub (qMul (a1.seq n) (b1.seq n)) (qMul (a2.seq n) (b2.seq n)))
                 (qAdd (qMul (qSub (a1.seq n) (a2.seq n)) (b1.seq n))
                       (qMul (a2.seq n) (qSub (b1.seq n) (b2.seq n)))) := by
    simp only [qEq, qSub, qAdd, qNeg, qMul, Int.natCast_mul]; grind
  have htri := qLe_trans (qLe_of_qEq (qAbs_congr hsp)) (qAbs_add_le _ _)
  have ht1 : qLt (qAbs (qMul (qSub (a1.seq n) (a2.seq n)) (b1.seq n))) (qMul eps ⟨1, 2, by decide⟩) := by
    have h1 := qLe_of_qEq (qAbs_mul (qSub (a1.seq n) (a2.seq n)) (b1.seq n))
    have h3 : qLt (qMul (qAbs (qSub (a1.seq n) (a2.seq n))) (qOfNat Bb)) (qMul ea (qOfNat Bb)) := by
      have hlt := hN1 n hn1
      simp only [qLt, qMul, qOfNat, Int.natCast_mul] at hlt ⊢
      have := Int.mul_lt_mul_of_pos_right hlt (by omega : (0 : Int) < (Bb : Int))
      grind
    have h4 : qEq (qMul ea (qOfNat Bb)) (qMul eps ⟨1, 2, by decide⟩) := by
      simp only [qEq, ea, qMul, qOfNat, Int.natCast_mul]; grind
    exact qLt_of_qLe_of_qLt (qLe_trans h1 (qMul_le_qMul_of_nonneg (qAbs_nonneg _) (qAbs_nonneg _) (qLe_refl _) (hBb n)))
      (qLt_of_qLt_of_qLe h3 (qLe_of_qEq h4))
  have ht2 : qLt (qAbs (qMul (a2.seq n) (qSub (b1.seq n) (b2.seq n)))) (qMul eps ⟨1, 2, by decide⟩) := by
    have h1 := qLe_of_qEq (qAbs_mul (a2.seq n) (qSub (b1.seq n) (b2.seq n)))
    have h3 : qLt (qMul (qOfNat Ba) (qAbs (qSub (b1.seq n) (b2.seq n)))) (qMul (qOfNat Ba) eb) := by
      have hlt := hN2 n hn2
      simp only [qLt, qMul, qOfNat, Int.natCast_mul] at hlt ⊢
      have := Int.mul_lt_mul_of_pos_right hlt (by omega : (0 : Int) < (Ba : Int))
      grind
    have h4 : qEq (qMul (qOfNat Ba) eb) (qMul eps ⟨1, 2, by decide⟩) := by
      simp only [qEq, eb, qMul, qOfNat, Int.natCast_mul]; grind
    exact qLt_of_qLe_of_qLt (qLe_trans h1 (qMul_le_qMul_of_nonneg (qAbs_nonneg _) (qAbs_nonneg _) (hBa n) (qLe_refl _)))
      (qLt_of_qLt_of_qLe h3 (qLe_of_qEq h4))
  exact qLt_of_qLe_of_qLt htri (qLt_of_qLt_of_qLe (qAdd_lt_qAdd ht1 ht2) (qLe_of_qEq hheq))

/-- Order relations on Cauchy sequences. -/
def cLe (a b : Cauchy) : Prop :=
  ∀ eps : Q, qLt qZero eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → qLt (qSub (a.seq n) (b.seq n)) eps

def cLt (a b : Cauchy) : Prop :=
  ∃ delta : Q, qLt qZero delta ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → qLe delta (qSub (b.seq n) (a.seq n))

theorem cLe_congr {a1 a2 b1 b2 : Cauchy} (ha : cEq a1 a2) (hb : cEq b1 b2) :
    cLe a1 b1 ↔ cLe a2 b2 := by
  have himp : ∀ x1 x2 y1 y2 : Cauchy, cEq x1 x2 → cEq y1 y2 → cLe x1 y1 → cLe x2 y2 := by
    intro x1 x2 y1 y2 hx hy hle eps heps
    have ⟨h1pos, h1eq⟩ := qHalf_pos heps
    have ⟨h2pos, h2eq⟩ := qHalf_pos h1pos
    obtain ⟨N1, hN1⟩ := hx _ h2pos
    obtain ⟨N2, hN2⟩ := hy _ h2pos
    obtain ⟨N3, hN3⟩ := hle _ h1pos
    refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hsp : qEq (qSub (x2.seq n) (y2.seq n))
                   (qAdd (qSub (x1.seq n) (y1.seq n))
                         (qAdd (qSub (x2.seq n) (x1.seq n)) (qSub (y1.seq n) (y2.seq n)))) := by
      simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]; grind
    have ht1 : qLt (qSub (x2.seq n) (x1.seq n)) (qMul (qMul eps ⟨1, 2, by decide⟩) ⟨1, 2, by decide⟩) :=
      qLt_of_qLe_of_qLt (qLe_trans (qLe_qAbs _) (qLe_of_qEq (qAbs_sub_comm _ _))) (hN1 n hn1)
    have ht2 : qLt (qSub (y1.seq n) (y2.seq n)) (qMul (qMul eps ⟨1, 2, by decide⟩) ⟨1, 2, by decide⟩) :=
      qLt_of_qLe_of_qLt (qLe_qAbs _) (hN2 n hn2)
    have ht12 := qLt_of_qLt_of_qLe (qAdd_lt_qAdd ht1 ht2) (qLe_of_qEq h2eq)
    have htot := qLt_of_qLt_of_qLe (qAdd_lt_qAdd (hN3 n hn3) ht12) (qLe_of_qEq h1eq)
    exact qLt_of_qLe_of_qLt (qLe_of_qEq hsp) htot
  exact ⟨himp a1 a2 b1 b2 ha hb, himp a2 a1 b2 b1 (cEq_symm ha) (cEq_symm hb)⟩

theorem cLt_congr {a1 a2 b1 b2 : Cauchy} (ha : cEq a1 a2) (hb : cEq b1 b2) :
    cLt a1 b1 ↔ cLt a2 b2 := by
  have himp : ∀ x1 x2 y1 y2 : Cauchy, cEq x1 x2 → cEq y1 y2 → cLt x1 y1 → cLt x2 y2 := by
    intro x1 x2 y1 y2 hx hy ⟨d, hd, N0, hN0⟩
    have ⟨h1pos, h1eq⟩ := qHalf_pos hd
    have ⟨h2pos, h2eq⟩ := qHalf_pos h1pos
    obtain ⟨N1, hN1⟩ := hx _ h2pos
    obtain ⟨N2, hN2⟩ := hy _ h2pos
    refine ⟨qMul d ⟨1, 2, by decide⟩, h1pos, max (max N0 N1) N2, fun n hn => ?_⟩
    have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hsp : qEq (qSub (y1.seq n) (x1.seq n))
                   (qAdd (qSub (y2.seq n) (x2.seq n))
                         (qAdd (qSub (y1.seq n) (y2.seq n)) (qSub (x2.seq n) (x1.seq n)))) := by
      simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]; grind
    have ht1 : qLt (qSub (y1.seq n) (y2.seq n)) (qMul (qMul d ⟨1, 2, by decide⟩) ⟨1, 2, by decide⟩) :=
      qLt_of_qLe_of_qLt (qLe_qAbs _) (hN2 n hn2)
    have ht2 : qLt (qSub (x2.seq n) (x1.seq n)) (qMul (qMul d ⟨1, 2, by decide⟩) ⟨1, 2, by decide⟩) :=
      qLt_of_qLe_of_qLt (qLe_trans (qLe_qAbs _) (qLe_of_qEq (qAbs_sub_comm _ _))) (hN1 n hn1)
    have herr := qLt_of_qLt_of_qLe (qAdd_lt_qAdd ht1 ht2) (qLe_of_qEq h2eq)
    have hge := qLe_trans (hN0 n hn0) (qLe_of_qEq hsp)
    have hfinal : ∀ u v r : Q, qLe (qAdd r r) (qAdd u v) → qLt v r → qLe r u := by
      intro u v r huv hvr
      simp only [qLe, qLt, qAdd, Int.natCast_mul] at huv hvr ⊢
      have hu := qDen_int_pos u; have hv := qDen_int_pos v; have hr := qDen_int_pos r
      have h1 := Int.mul_lt_mul_of_pos_right hvr (Int.mul_pos hu hr)
      have h2 := Int.mul_le_mul_of_nonneg_right huv (Int.le_of_lt hr)
      have h3 : r.num * (u.den : Int) * ((v.den : Int) * (r.den : Int)) ≤
                u.num * (r.den : Int) * ((v.den : Int) * (r.den : Int)) := by grind
      exact Int.le_of_mul_le_mul_right h3 (Int.mul_pos hv hr)
    exact hfinal _ _ _ (qLe_trans (qLe_of_qEq h1eq) hge) herr
  exact ⟨himp a1 a2 b1 b2 ha hb, himp a2 a1 b2 b1 (cEq_symm ha) (cEq_symm hb)⟩

/-- Binary lift on Quot. -/
def quotLift2 {α : Sort u} {r : α → α → Prop} {β : Sort v}
    (f : α → α → β)
    (h2 : ∀ a b1 b2, r b1 b2 → f a b1 = f a b2)
    (h1 : ∀ a1 a2 b, r a1 a2 → f a1 b = f a2 b) :
    Quot r → Quot r → β :=
  Quot.lift (fun a => Quot.lift (f a) (h2 a))
    (fun a1 a2 ha => funext (fun q =>
      Quot.ind (β := fun q => Quot.lift (f a1) (h2 a1) q = Quot.lift (f a2) (h2 a2) q)
        (fun b => h1 a1 a2 b ha) q))

/-- Operations and order lifted to Real := Quot cEq. -/
def rOfQ (q : Q) : Real := Quot.mk cEq (cConst q)
def rOfNat (n : Nat) : Real := rOfQ (qOfNat n)

def rAdd : Real → Real → Real :=
  quotLift2 (fun a b => Quot.mk cEq (cAdd a b))
    (fun _ _ _ hb => Quot.sound (cAdd_congr (cEq_refl _) hb))
    (fun _ _ _ ha => Quot.sound (cAdd_congr ha (cEq_refl _)))

def rNeg : Real → Real :=
  Quot.lift (fun a => Quot.mk cEq (cNeg a))
    (fun _ _ ha => Quot.sound (cNeg_congr ha))

def rSub (x y : Real) : Real := rAdd x (rNeg y)

def rMul : Real → Real → Real :=
  quotLift2 (fun a b => Quot.mk cEq (cMul a b))
    (fun _ _ _ hb => Quot.sound (cMul_congr (cEq_refl _) hb))
    (fun _ _ _ ha => Quot.sound (cMul_congr ha (cEq_refl _)))

def rAbs : Real → Real :=
  Quot.lift (fun a => Quot.mk cEq (cAbs a))
    (fun _ _ ha => Quot.sound (cAbs_congr ha))

def rLe : Real → Real → Prop :=
  quotLift2 cLe
    (fun _ _ _ hb => propext (cLe_congr (cEq_refl _) hb))
    (fun _ _ _ ha => propext (cLe_congr ha (cEq_refl _)))

def rLt : Real → Real → Prop :=
  quotLift2 cLt
    (fun _ _ _ hb => propext (cLt_congr (cEq_refl _) hb))
    (fun _ _ _ ha => propext (cLt_congr ha (cEq_refl _)))

/-- Euler's constant e as the Cauchy limit of E(K) = sum_{k=0}^{K} 1 / k!. -/
def eCauchy : Cauchy where
  seq := eSum
  isCauchy := fun eps heps => by
    obtain ⟨N, hN⟩ := exists_two_div_pow_lt eps heps
    refine ⟨N, fun m n hm hn => ?_⟩
    have hcase : ∀ a b : Nat, N ≤ a → a ≤ b → qLt (qAbs (qSub (eSum b) (eSum a))) eps := by
      intro a b hNa hab
      have ⟨hlo, hhi⟩ := eSum_diff_bounds a (b - a)
      have hba : a + (b - a) = b := by omega
      rw [hba] at hlo hhi
      have habs := qAbs_eq_self_of_nonneg hlo
      have hle2 : qLe (qSub ⟨2, 2 ^ a, pow_two_pos a⟩ ⟨2, 2 ^ b, pow_two_pos b⟩)
                      ⟨2, 2 ^ N, pow_two_pos N⟩ := by
        simp only [qLe, qSub, qAdd, qNeg, Int.natCast_mul]
        have hpN : 2 ^ N ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hNa
        have hpN' : ((2 ^ N : Nat) : Int) ≤ ((2 ^ a : Nat) : Int) := Int.ofNat_le.mpr hpN
        have hpa : (0 : Int) < ((2 ^ a : Nat) : Int) := by have := pow_two_pos a; omega
        have hpb : (0 : Int) < ((2 ^ b : Nat) : Int) := by have := pow_two_pos b; omega
        have hm := Int.mul_le_mul_of_nonneg_left hpN' (by omega : (0 : Int) ≤ 2 * ((2 ^ b : Nat) : Int))
        have hpos : (0 : Int) ≤ 2 * ((2 ^ a : Nat) : Int) * ((2 ^ N : Nat) : Int) :=
          Int.mul_nonneg (by omega) (by have := pow_two_pos N; omega)
        grind
      exact qLt_of_qLe_of_qLt (qLe_trans (qLe_of_qEq habs) (qLe_trans hhi hle2)) hN
    by_cases hmn : m ≤ n
    · exact qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_sub_comm _ _)) (hcase m n hm hmn)
    · exact hcase n m hn (by omega)

/-- Euler's constant e in Real. -/
def eReal : Real := Quot.mk cEq eCauchy

/-- Shifted Cauchy sequence E(K + 4), equivalent to eCauchy. -/
def eShiftCauchy : Cauchy where
  seq := fun K => eSum (K + 4)
  isCauchy := fun eps heps => by
    obtain ⟨N, hN⟩ := eCauchy.isCauchy eps heps
    exact ⟨N, fun m n hm hn => hN (m + 4) (n + 4) (by omega) (by omega)⟩

theorem eShift_eq_e : cEq eShiftCauchy eCauchy := by
  intro eps heps
  obtain ⟨N, hN⟩ := eCauchy.isCauchy eps heps
  exact ⟨N, fun n hn => hN (n + 4) n (by omega) hn⟩

/-- Auxiliary Cauchy sequence for T(K, m) -> I(m). -/
def tCauchy (m : Nat) : Cauchy where
  seq := fun K => tSum K m
  isCauchy := fun eps heps => by
    have ⟨hhpos, _⟩ := qHalf_pos heps
    obtain ⟨N, hN⟩ := eCauchy.isCauchy (qMul eps ⟨1, 2, by decide⟩) hhpos
    refine ⟨N, fun k1 k2 hk1 hk2 => ?_⟩
    let c : Q := ⟨2, (m + 1) * (m + 1) * (m + 1),
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩
    have hc_le : qLe c (qOfNat 2) := by
      unfold qLe c qOfNat; dsimp
      have h1 : 1 ≤ (m + 1) * (m + 1) * (m + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
      have h2 := Int.ofNat_le.mpr h1
      grind
    have hcase : ∀ a b : Nat, N ≤ a → a ≤ b → qLt (qAbs (qSub (tSum b m) (tSum a m))) eps := by
      intro a b hNa hab
      have ⟨hlo, hhi⟩ := tSum_diff_bounds a (b - a) m
      have hba : a + (b - a) = b := by omega
      rw [hba] at hlo hhi
      have habs := qAbs_eq_self_of_nonneg hlo
      have ⟨helo, _⟩ := eSum_diff_bounds a (b - a)
      rw [hba] at helo
      have h1 := qMul_le_qMul_of_nonneg (by unfold qLe c qZero qOfNat; dsimp; omega) helo hc_le (qLe_refl _)
      have h2 := hN b a (by omega) hNa
      have habs_e := qAbs_eq_self_of_nonneg helo
      have h3 : qLt (qSub (eSum b) (eSum a)) (qMul eps ⟨1, 2, by decide⟩) :=
        qLt_of_qLe_of_qLt (qLe_of_qEq (qEq_symm habs_e)) h2
      have h4 : qLt (qMul (qOfNat 2) (qSub (eSum b) (eSum a))) eps := by
        simp only [qLt, qMul, qOfNat, Int.natCast_mul] at h3 ⊢
        grind
      exact qLt_of_qLe_of_qLt (qLe_trans (qLe_of_qEq habs) (qLe_trans hhi h1)) h4
    by_cases h12 : k1 ≤ k2
    · exact qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_sub_comm _ _)) (hcase k1 k2 hk1 h12)
    · exact hcase k2 k1 hk2 (by omega)

/-- The denominator 4 * e - 10 in Real, and its positive Cauchy sequence 4 * E(K + 4) - 10. -/
def denomSeq (K : Nat) : Q := qSub (qMul (qOfNat 4) (eSum (K + 4))) (qOfNat 10)

theorem denomSeq_gt_two_thirds (K : Nat) : qLt ⟨2, 3, by decide⟩ (denomSeq K) := by
  have h := eSum_gt_eight_thirds (K + 4) (by omega)
  simp only [qLt, denomSeq, qSub, qAdd, qNeg, qMul, qOfNat, Int.natCast_mul] at h ⊢
  omega

theorem denomSeq_pos (K : Nat) : 0 < (denomSeq K).num := by
  have h := qLt_trans (by unfold qLt qZero; decide : qLt qZero ⟨2, 3, by decide⟩) (denomSeq_gt_two_thirds K)
  exact (qPos_iff _).mp h

def denomCauchy : Cauchy := cSub (cMul (cConst (qOfNat 4)) eShiftCauchy) (cConst (qOfNat 10))

/-- The target real number 3 / (-10 + 4 * e) as a Cauchy sequence. -/
def targetCauchy : Cauchy where
  seq := fun K => qDivPos (qOfNat 3) (denomSeq K) (denomSeq_pos K)
  isCauchy := fun eps heps => by
    -- |3/d_m - 3/d_n| = 3 * |d_n - d_m| / (d_m * d_n) <= (27/4) * |d_n - d_m| <= 7 * |d_n - d_m|
    -- = 28 * |e_n - e_m|
    let e' : Q := qMul eps ⟨1, 28, by decide⟩
    have he' : qLt qZero e' := by rw [qPos_iff] at heps ⊢; unfold e' qMul; dsimp; omega
    obtain ⟨N, hN⟩ := eShiftCauchy.isCauchy e' he'
    refine ⟨N, fun m n hm hn => ?_⟩
    have hd_m := denomSeq_gt_two_thirds m
    have hd_n := denomSeq_gt_two_thirds n
    have hpm := denomSeq_pos m
    have hpn := denomSeq_pos n
    have hdiff_id : qEq (qSub (qDivPos (qOfNat 3) (denomSeq m) hpm)
                              (qDivPos (qOfNat 3) (denomSeq n) hpn))
                        (qDivPos (qMul (qOfNat 12) (qSub (eSum (n + 4)) (eSum (m + 4))))
                                 (qMul (denomSeq m) (denomSeq n))
                                 (qMul_pos hpm hpn)) := by
      have hm' : ((denomSeq m).num.toNat : Int) = (denomSeq m).num := by omega
      have hn' : ((denomSeq n).num.toNat : Int) = (denomSeq n).num := by omega
      have hmn' : (((denomSeq m).num * (denomSeq n).num).toNat : Int) =
                   (denomSeq m).num * (denomSeq n).num := by
        have := Int.mul_pos hpm hpn; omega
      simp only [qEq, qSub, qAdd, qNeg, qDivPos, qMul, qInvPos, qOfNat, Int.natCast_mul]
      rw [hm', hn', hmn']
      simp only [denomSeq, qSub, qAdd, qNeg, qMul, qOfNat, Int.natCast_mul]
      grind
    have habs_id := qAbs_congr hdiff_id
    -- Now bound |(12 * (e_n - e_m)) / (d_m * d_n)| < 28 * |e_n - e_m| < eps
    have hlt := hN n m hn hm
    have hbd : qLe (qAbs (qDivPos (qMul (qOfNat 12) (qSub (eSum (n + 4)) (eSum (m + 4))))
                                  (qMul (denomSeq m) (denomSeq n))
                                  (qMul_pos hpm hpn)))
                   (qMul (qOfNat 28) (qAbs (qSub (eSum (n + 4)) (eSum (m + 4))))) := by
      have hmn_gt : qLt ⟨4, 9, by decide⟩ (qMul (denomSeq m) (denomSeq n)) := by
        simp only [qLt, qMul, Int.natCast_mul] at hd_m hd_n ⊢
        have := Int.mul_lt_mul_of_pos_right hd_m (by have := qDen_int_pos (denomSeq n); omega : (0 : Int) < 3 * (denomSeq n).num)
        have h1 : (0 : Int) < 2 * ((denomSeq m).den : Int) := by have := qDen_int_pos (denomSeq m); omega
        have h2 : 2 * ((denomSeq m).den : Int) * (2 * ((denomSeq n).den : Int)) <
                  3 * (denomSeq m).num * (3 * (denomSeq n).num) := by
          have s1 := Int.mul_lt_mul_of_pos_right hd_m (by have := qDen_int_pos (denomSeq n); omega : (0 : Int) < 2 * ((denomSeq n).den : Int))
          have s2 := Int.mul_lt_mul_of_pos_left hd_n (by omega : (0 : Int) < 3 * (denomSeq m).num)
          grind
        grind
      have hmn' : (((denomSeq m).num * (denomSeq n).num).toNat : Int) =
                   (denomSeq m).num * (denomSeq n).num := by
        have := Int.mul_pos hpm hpn; omega
      simp only [qLe, qAbs, qDivPos, qMul, qInvPos, qOfNat, Int.natCast_mul, Int.natAbs_mul]
      rw [hmn']
      simp only [qLt, qMul, Int.natCast_mul] at hmn_gt
      have habs_nn : (0 : Int) ≤ Int.ofNat (qSub (eSum (n + 4)) (eSum (m + 4))).num.natAbs := Int.natCast_nonneg _
      have hd1 : (0 : Int) < ((denomSeq m).den : Int) * ((denomSeq n).den : Int) :=
        Int.mul_pos (qDen_int_pos _) (qDen_int_pos _)
      have hd2 : (0 : Int) < ((qSub (eSum (n + 4)) (eSum (m + 4))).den : Int) := qDen_int_pos _
      have hstep : 12 * 9 * (((denomSeq m).den : Int) * ((denomSeq n).den : Int)) ≤
                   28 * 4 * (((denomSeq m).den : Int) * ((denomSeq n).den : Int)) :=
        Int.mul_le_mul_of_nonneg_right (by decide : (108 : Int) ≤ 112) (Int.le_of_lt hd1)
      have hstep2 : 28 * (4 * (((denomSeq m).den : Int) * ((denomSeq n).den : Int))) ≤
                    28 * (9 * ((denomSeq m).num * (denomSeq n).num)) := by
        have hgt' : 4 * (((denomSeq m).den : Int) * ((denomSeq n).den : Int)) ≤
                    9 * ((denomSeq m).num * (denomSeq n).num) := by
          have := Int.le_of_lt hmn_gt
          grind
        exact Int.mul_le_mul_of_nonneg_left hgt' (by decide : (0 : Int) ≤ 28)
      have hstep3 : 12 * (((denomSeq m).den : Int) * ((denomSeq n).den : Int)) ≤
                    28 * ((denomSeq m).num * (denomSeq n).num) := by omega
      have hstep4 := Int.mul_le_mul_of_nonneg_right hstep3
        (Int.mul_nonneg habs_nn (Int.le_of_lt hd2))
      simp only [Int.natAbs_natCast]
      grind
    have hlt2 : qLt (qMul (qOfNat 28) (qAbs (qSub (eSum (n + 4)) (eSum (m + 4))))) eps := by
      dsimp [eShiftCauchy] at hlt
      simp only [qLt, qMul, qOfNat, e', Int.natCast_mul] at hlt ⊢
      have h28 : (0 : Int) < 28 := by decide
      have h := Int.mul_lt_mul_of_pos_right hlt h28
      grind
    exact qLt_of_qLe_of_qLt (qLe_trans (qLe_of_qEq habs_id) hbd) hlt2

/-- The exact target value 3 / (-10 + 4 * e) in Real. -/
def targetE2 : Real := Quot.mk cEq targetCauchy

/-- Uniqueness characterization: (-10 + 4 * e) * targetE2 = 3 in Real. -/
theorem targetE2_mul_denom :
    rMul (rSub (rMul (rOfNat 4) eReal) (rOfNat 10)) targetE2 = rOfNat 3 := by
  have hden : rSub (rMul (rOfNat 4) eReal) (rOfNat 10) = Quot.mk cEq denomCauchy := by
    unfold rSub rAdd rNeg rMul rOfNat rOfQ eReal quotLift2
    dsimp
    apply Quot.sound
    exact cSub_congr (cMul_congr (cEq_refl _) (cEq_symm eShift_eq_e)) (cEq_refl _)
  rw [hden]
  unfold rMul targetE2 rOfNat rOfQ quotLift2
  dsimp
  apply Quot.sound
  intro eps heps
  refine ⟨0, fun K _ => ?_⟩
  have hprod : qEq (qMul (denomSeq K) (qDivPos (qOfNat 3) (denomSeq K) (denomSeq_pos K))) (qOfNat 3) := by
    have hp := denomSeq_pos K
    have hk' : ((denomSeq K).num.toNat : Int) = (denomSeq K).num := by omega
    simp only [qEq, qMul, qDivPos, qInvPos, qOfNat, Int.natCast_mul]
    rw [hk']
    grind
  exact qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_sub_eq_zero_of_qEq hprod)) heps

/-- The linear form L_n(K) = (2 * E(K + 3) - 5) * u_n - v_n (indexed by n >= 0, using uSeq (n+1), vSeq (n+1)). -/
def linForm (idx : Nat) : Cauchy :=
  cSub (cMul (cSub (cMul (cConst (qOfNat 2)) ⟨fun K => eSum (K + 3), fun eps heps => by
              obtain ⟨N, hN⟩ := eCauchy.isCauchy eps heps
              exact ⟨N, fun m n hm hn => hN (m + 3) (n + 3) (by omega) (by omega)⟩⟩)
                   (cConst (qOfNat 5)))
             (cConst (qOfNat (uSeq idx))))
       (cConst (qOfNat (vSeq idx)))

/-- Helper: gTerm K (m + 1) -> 0 as K -> infinity. -/
theorem gTerm_tendsto_zero (m : Nat) :
    ∀ eps : Q, qLt qZero eps → ∃ N : Nat, ∀ K : Nat, N ≤ K → qLt (qAbs (gTerm K (m + 1))) eps := by
  intro eps heps
  obtain ⟨N, hN⟩ := exists_const_div_fact_lt 6 eps heps
  refine ⟨N, fun K hK => ?_⟩
  have hg_pos : qLe qZero (gTerm K (m + 1)) := by unfold qLe qZero qOfNat gTerm; dsimp; omega
  have hg_le : qLe (gTerm K (m + 1)) ⟨6, fact N, fact_pos N⟩ := by
    unfold qLe gTerm; dsimp
    have hfac : fact N ≤ fact K := fact_mono hK
    have hprod : fact N ≤ fact K * (K + (m + 1) + 1) * (K + (m + 1) + 2) * (K + (m + 1) + 3) * (K + (m + 1) + 4) := by
      have h1 : 1 ≤ (K + (m + 1) + 1) * (K + (m + 1) + 2) * (K + (m + 1) + 3) * (K + (m + 1) + 4) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _)
      have h2 := Nat.mul_le_mul hfac h1
      simp only [Nat.mul_one] at h2
      grind
    have hprod' := Int.ofNat_le.mpr hprod
    grind
  exact qLt_of_qLe_of_qLt (qLe_trans (qLe_of_qEq (qAbs_eq_self_of_nonneg hg_pos)) hg_le) hN

/-- Helper: 6 * eTerm (K + 4) -> 0 as K -> infinity. -/
theorem six_eTerm_tendsto_zero :
    ∀ eps : Q, qLt qZero eps → ∃ N : Nat, ∀ K : Nat, N ≤ K → qLt (qAbs (qMul (qOfNat 6) (eTerm (K + 4)))) eps := by
  intro eps heps
  obtain ⟨N, hN⟩ := exists_const_div_fact_lt 6 eps heps
  refine ⟨N, fun K hK => ?_⟩
  have hpos : qLe qZero (qMul (qOfNat 6) (eTerm (K + 4))) := by
    unfold qLe qZero qOfNat qMul eTerm; dsimp; omega
  have hle : qLe (qMul (qOfNat 6) (eTerm (K + 4))) ⟨6, fact N, fact_pos N⟩ := by
    unfold qLe qMul qOfNat eTerm; dsimp
    have h1 : fact N ≤ fact (K + 4) := fact_mono (by omega)
    have := Int.ofNat_le.mpr h1
    omega
  exact qLt_of_qLe_of_qLt (qLe_trans (qLe_of_qEq (qAbs_eq_self_of_nonneg hpos)) hle) hN

/-- Key induction: for all idx >= 0,
    (2 * e - 5) * uSeq idx - vSeq idx = (-1)^idx * I(idx) in Cauchy equivalence. -/
theorem linForm_eq_signed_tCauchy (idx : Nat) :
    cEq (linForm idx) (if idx % 2 = 0 then tCauchy idx else cNeg (tCauchy idx)) := by
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    match idx with
    | 0 =>
      -- idx = 0: uSeq 0 = 1, vSeq 0 = 0 => linForm 0 = 2 * E(K+3) - 5 = T(K, 0)
      intro eps heps
      refine ⟨0, fun K _ => ?_⟩
      have heq : qEq ((linForm 0).seq K) (tSum K 0) := by
        apply qEq_trans _ (qEq_symm (tSum_zero_eq K))
        unfold linForm cSub cAdd cNeg cMul cConst uSeq vSeq
        simp only [qEq, qSub, qAdd, qNeg, qMul, qOfNat, Int.natCast_mul]
        grind
      exact qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_sub_eq_zero_of_qEq heq)) heps
    | 1 =>
      -- idx = 1: uSeq 1 = 2, vSeq 1 = 1 => linForm 1 - (-T(K, 1)) = -6 * eTerm (K + 4) -> 0
      intro eps heps
      obtain ⟨N, hN⟩ := six_eTerm_tendsto_zero eps heps
      refine ⟨N, fun K hK => ?_⟩
      have h1 := tSum_one_eq K
      have hdiff : qEq (qSub ((linForm 1).seq K) (qNeg (tSum K 1)))
                       (qNeg (qMul (qOfNat 6) (eTerm (K + 4)))) := by
        have hlin : qEq ((linForm 1).seq K)
                        (qSub (qMul (qOfNat 2) (qSub (qMul (qOfNat 2) (eSum (K + 3))) (qOfNat 5))) (qOfNat 1)) := by
          unfold linForm cSub cAdd cNeg cMul cConst uSeq vSeq
          simp only [qEq, qSub, qAdd, qNeg, qMul, qOfNat, Int.natCast_mul]
          grind
        apply qEq_trans (qSub_congr hlin h1)
        simp only [qEq, qSub, qAdd, qNeg, Int.natCast_mul]; grind
      have habs := qEq_trans (qAbs_congr hdiff) (qAbs_neg _)
      exact qLt_of_qLe_of_qLt (qLe_of_qEq habs) (hN K hK)
    | m + 2 =>
      -- Recurrence: linForm (m+2) = (m+3) * linForm (m+1) + (m+1) * linForm m
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      -- First prove cEq (linForm (m+2)) (cAdd (cMul (m+3) (linForm (m+1))) (cMul (m+1) (linForm m)))
      have hrec : cEq (linForm (m + 2))
                      (cAdd (cMul (cConst (qOfNat (m + 3))) (linForm (m + 1)))
                            (cMul (cConst (qOfNat (m + 1))) (linForm m))) := by
        intro eps heps
        refine ⟨0, fun K _ => ?_⟩
        have heq : qEq ((linForm (m + 2)).seq K)
                       (qAdd (qMul (qOfNat (m + 3)) ((linForm (m + 1)).seq K))
                             (qMul (qOfNat (m + 1)) ((linForm m).seq K))) := by
          unfold linForm cSub cAdd cNeg cMul cConst
          simp only [uSeq, vSeq, qEq, qAdd, qNeg, qMul, qOfNat, Int.natCast_mul, Int.natCast_add]
          grind
        exact qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_sub_eq_zero_of_qEq heq)) heps
      apply cEq_trans hrec
      apply cEq_trans (cAdd_congr (cMul_congr (cEq_refl _) h1) (cMul_congr (cEq_refl _) h0))
      -- Now split on parity of m
      by_cases hpar : m % 2 = 0
      · have hp1 : (m + 1) % 2 ≠ 0 := by omega
        have hp2 : (m + 2) % 2 = 0 := by omega
        simp only [hpar, hp1, hp2, ↓reduceIte]
        intro eps heps
        obtain ⟨N, hN⟩ := gTerm_tendsto_zero m eps heps
        refine ⟨N, fun K hK => ?_⟩
        have htel := tSum_telescope K m
        have hdiff : qEq (qSub (qAdd (qMul (qOfNat (m + 3)) (qNeg (tSum K (m + 1))))
                                     (qMul (qOfNat (m + 1)) (tSum K m)))
                               (tSum K (m + 2)))
                         (gTerm K (m + 1)) := by
          apply qEq_trans _ htel
          simp only [qEq, qSub, qAdd, qNeg, qMul, qOfNat, Int.natCast_mul]; grind
        exact qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_congr hdiff)) (hN K hK)
      · have hp1 : (m + 1) % 2 = 0 := by omega
        have hp2 : (m + 2) % 2 ≠ 0 := by omega
        simp only [hpar, hp1, hp2, ↓reduceIte]
        intro eps heps
        obtain ⟨N, hN⟩ := gTerm_tendsto_zero m eps heps
        refine ⟨N, fun K hK => ?_⟩
        have htel := tSum_telescope K m
        have hdiff : qEq (qSub (qAdd (qMul (qOfNat (m + 3)) (tSum K (m + 1)))
                                     (qMul (qOfNat (m + 1)) (qNeg (tSum K m))))
                               (qNeg (tSum K (m + 2))))
                         (qNeg (gTerm K (m + 1))) := by
          apply qEq_trans _ (qNeg_congr htel)
          simp only [qEq, qSub, qAdd, qNeg, qMul, qOfNat, Int.natCast_mul]; grind
        have habs := qEq_trans (qAbs_congr hdiff) (qAbs_neg _)
        exact qLt_of_qLe_of_qLt (qLe_of_qEq habs) (hN K hK)

/-- Effective super-exponential error bound for Conjecture E2:
    |evalCF n - 3 / (-10 + 4 * e)| <= 27 / ((n + 1)^3 * n!) for all n >= 0. -/
theorem ramanujan_machine_e2_effective_bound (n : Nat) :
    rLe (rAbs (rSub (rOfQ (evalCF n)) targetE2))
        (rOfQ ⟨27, (n + 1) * (n + 1) * (n + 1) * fact n,
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
            (fact_pos n)⟩) := by
  -- Use the shifted linear form L_{n+1}(K + 1) = (2 * E(K + 4) - 5) * u_n - v_n
  -- Notice: evalCF n - 3 / (4 * E(K + 4) - 10) = 3 * L_{n+1}(K + 1) / (v_n * (4 * E(K + 4) - 10))
  -- and |L_{n+1}(K + 1)| -> I(n + 1) <= 6 / (n + 2)^3 <= 6 / (n + 1)^3,
  -- while v_n >= n! and 4 * E(K + 4) - 10 > 2/3,
  -- giving 3 * (6 / (n+1)^3) / (n! * (2/3)) = 27 / ((n+1)^3 * n!).
  unfold rLe rAbs rSub rAdd rNeg rOfQ targetE2 quotLift2
  dsimp
  intro eps heps
  have hlin := linForm_eq_signed_tCauchy (n + 1)
  have habs_lin : cEq (cAbs (linForm (n + 1))) (tCauchy (n + 1)) := by
    have h1 := cAbs_congr hlin
    apply cEq_trans h1
    by_cases hpar : (n + 1) % 2 = 0
    · simp only [hpar, ↓reduceIte]
      intro e1 he1
      refine ⟨0, fun K _ => ?_⟩
      have heq := qAbs_eq_self_of_nonneg (tSum_bounds K (n + 1)).1
      exact qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_sub_eq_zero_of_qEq heq)) he1
    · simp only [hpar, ↓reduceIte]
      intro e1 he1
      refine ⟨0, fun K _ => ?_⟩
      have heq := qEq_trans (qAbs_neg (tSum K (n + 1))) (qAbs_eq_self_of_nonneg (tSum_bounds K (n + 1)).1)
      exact qLt_of_qLe_of_qLt (qLe_of_qEq (qAbs_sub_eq_zero_of_qEq heq)) he1
  -- Pick delta = eps / 5 so (9/2) * delta < eps
  let delta : Q := qMul eps ⟨1, 5, by decide⟩
  have hdelta : qLt qZero delta := by rw [qPos_iff] at heps ⊢; unfold delta qMul; dsimp; omega
  obtain ⟨N, hN⟩ := habs_lin delta hdelta
  refine ⟨N, fun K hK => ?_⟩
  have hK1 : N ≤ K + 1 := by omega
  -- Exact identity for evalCF n - targetCauchy.seq K:
  have hcf := evalCF_eq_uv n
  have hdp := denomSeq_pos K
  have hvp := vSeq_pos n
  have hdiff_eq : qEq (qSub (evalCF n) (targetCauchy.seq K))
                      (qDivPos (qMul (qOfNat 3) ((linForm (n + 1)).seq (K + 1)))
                               (qMul (qOfNat (vSeq (n + 1))) (denomSeq K))
                               (qMul_pos (by unfold qOfNat; dsimp; omega) hdp)) := by
    apply qEq_trans (qSub_congr hcf (qEq_refl _))
    have hdk' : ((denomSeq K).num.toNat : Int) = (denomSeq K).num := by omega
    have hvd' : (((vSeq (n + 1) : Int) * (denomSeq K).num).toNat : Int) =
                 (vSeq (n + 1) : Int) * (denomSeq K).num := by
      have := Int.mul_pos (by omega : (0 : Int) < (vSeq (n + 1) : Int)) hdp; omega
    unfold targetCauchy linForm cSub cAdd cNeg cMul cConst
    simp only [qEq, qSub, qAdd, qNeg, qDivPos, qMul, qInvPos, qOfNat, Int.natCast_mul]
    rw [hdk', hvd']
    have hK4 : K + 1 + 3 = K + 4 := by omega
    rw [hK4]
    simp only [denomSeq, qSub, qAdd, qNeg, qMul, qOfNat, Int.natCast_mul]
    grind
  have habs_eq := qAbs_congr hdiff_eq
  -- Bound |L_{n+1}(K + 1)| < T(K + 1, n + 1) + delta < 6 / (n + 1)^3 + delta
  have hL_lt : qLt (qAbs ((linForm (n + 1)).seq (K + 1)))
                   (qAdd ⟨6, (n + 1) * (n + 1) * (n + 1),
                           Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩
                         delta) := by
    have hclose := hN (K + 1) hK1
    have hstep1 : qLt (qSub (qAbs ((linForm (n + 1)).seq (K + 1))) (tSum (K + 1) (n + 1))) delta :=
      qLt_of_qLe_of_qLt (qLe_qAbs _) hclose
    have hT_lt : qLt (tSum (K + 1) (n + 1))
                     ⟨6, (n + 1) * (n + 1) * (n + 1),
                       Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩ := by
      have ⟨_, hTle⟩ := tSum_bounds (K + 1) (n + 1)
      have hE3 := eSum_lt_three (K + 1)
      have h1 : qLt (qMul ⟨2, (n + 2) * (n + 2) * (n + 2),
                            Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩
                          (eSum (K + 1)))
                    ⟨6, (n + 2) * (n + 2) * (n + 2),
                      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩ := by
        simp only [qLt, qMul, qOfNat, Int.natCast_mul] at hE3 ⊢
        have hc : (0 : Int) < ((n + 2 : Nat) : Int) * ((n + 2 : Nat) : Int) * ((n + 2 : Nat) : Int) :=
          Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
        have := Int.mul_lt_mul_of_pos_right hE3 (by omega : (0 : Int) < 2 * (((n + 2 : Nat) : Int) * ((n + 2 : Nat) : Int) * ((n + 2 : Nat) : Int)))
        grind
      have h2 : qLe ⟨6, (n + 2) * (n + 2) * (n + 2),
                      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩
                    ⟨6, (n + 1) * (n + 1) * (n + 1),
                      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)⟩ := by
        unfold qLe; dsimp
        have hle : (n + 1) * (n + 1) * (n + 1) ≤ (n + 2) * (n + 2) * (n + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        have := Int.ofNat_le.mpr hle
        grind
      exact qLt_of_qLe_of_qLt hTle (qLt_of_qLt_of_qLe h1 h2)
    have hsum := qAdd_lt_qAdd hT_lt hstep1
    have hre : qEq (qAbs ((linForm (n + 1)).seq (K + 1)))
                   (qAdd (tSum (K + 1) (n + 1)) (qSub (qAbs ((linForm (n + 1)).seq (K + 1))) (tSum (K + 1) (n + 1)))) := by
      simp only [qEq, qAdd, qSub, qNeg, Int.natCast_mul]; grind
    exact qLt_of_qLe_of_qLt (qLe_of_qEq hre) hsum
  -- Now divide by v_n * denomSeq K > (n!) * (2/3) and multiply by 3:
  -- 3 * (6 / (n+1)^3 + delta) / (n! * (2/3)) = 27 / ((n+1)^3 * n!) + (9/2) * delta / n!
  -- <= 27 / ((n+1)^3 * n!) + (9/2) * (eps/5) < 27 / ((n+1)^3 * n!) + eps!
  have hd_gt := denomSeq_gt_two_thirds K
  have hvf := fact_le_vSeq n
  -- Let X = |L_{n+1}(K + 1)|, D = denomSeq K, V = vSeq (n + 1), M = (n+1)^3, F = fact n
  let X : Q := qAbs ((linForm (n + 1)).seq (K + 1))
  let D : Q := denomSeq K
  let M : Nat := (n + 1) * (n + 1) * (n + 1)
  let F : Nat := fact n
  have hMpos : 0 < M := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hFpos : 0 < F := fact_pos n
  have hdpD : 0 < D.num := hdp
  have hstep : qLt (qAbs (qDivPos (qMul (qOfNat 3) ((linForm (n + 1)).seq (K + 1)))
                                  (qMul (qOfNat (vSeq (n + 1))) D)
                                  (qMul_pos (by unfold qOfNat; dsimp; omega) hdpD)))
                   (qAdd ⟨27, M * F, Nat.mul_pos hMpos hFpos⟩ eps) := by
    have hlhs : qEq (qAbs (qDivPos (qMul (qOfNat 3) ((linForm (n + 1)).seq (K + 1)))
                                   (qMul (qOfNat (vSeq (n + 1))) D)
                                   (qMul_pos (by unfold qOfNat; dsimp; omega) hdpD)))
                    (qDivPos (qMul (qOfNat 3) X)
                             (qMul (qOfNat (vSeq (n + 1))) D)
                             (qMul_pos (by unfold qOfNat; dsimp; omega) hdpD)) := by
      have hvd' : (((vSeq (n + 1) : Int) * D.num).toNat : Int) = (vSeq (n + 1) : Int) * D.num := by
        have := Int.mul_pos (by omega : (0 : Int) < (vSeq (n + 1) : Int)) hdpD; omega
      simp only [qEq, qAbs, qDivPos, qMul, qInvPos, qOfNat, X, Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
      rw [hvd']
      grind
    apply qLt_of_qLe_of_qLt (qLe_of_qEq hlhs)
    have hvd_gt : qLt ⟨2 * (F : Int), 3, by decide⟩ (qMul (qOfNat (vSeq (n + 1))) D) := by
      simp only [qLt, qMul, qOfNat, D, Int.natCast_mul] at hd_gt ⊢
      have hF' : (F : Int) ≤ (vSeq (n + 1) : Int) := Int.ofNat_le.mpr hvf
      have h1 := Int.mul_lt_mul_of_pos_left hd_gt (by omega : (0 : Int) < (F : Int))
      have h2 := Int.mul_le_mul_of_nonneg_right hF' (by omega : (0 : Int) ≤ 3 * (denomSeq K).num)
      grind
    have h1 : qLe (qDivPos (qMul (qOfNat 3) X)
                           (qMul (qOfNat (vSeq (n + 1))) D)
                           (qMul_pos (by unfold qOfNat; dsimp; omega) hdpD))
                  (qMul ⟨9, 2 * F, Nat.mul_pos (by decide) hFpos⟩ X) := by
      have hvd' : (((vSeq (n + 1) : Int) * D.num).toNat : Int) = (vSeq (n + 1) : Int) * D.num := by
        have := Int.mul_pos (by omega : (0 : Int) < (vSeq (n + 1) : Int)) hdpD; omega
      simp only [qLe, qDivPos, qMul, qInvPos, qOfNat, Int.natCast_mul]
      rw [hvd']
      simp only [qLt, qMul, qOfNat, Int.natCast_mul] at hvd_gt
      have hXnn : (0 : Int) ≤ X.num := (qNonneg_iff X).mp (qAbs_nonneg _)
      have hXd : (0 : Int) < (X.den : Int) := qDen_int_pos X
      have hmul := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hvd_gt)
        (Int.mul_nonneg (by omega : (0 : Int) ≤ 3) (Int.mul_nonneg hXnn (Int.le_of_lt hXd)))
      grind
    apply qLt_of_qLe_of_qLt h1
    have h2 : qLt (qMul ⟨9, 2 * F, Nat.mul_pos (by decide) hFpos⟩ X)
                  (qMul ⟨9, 2 * F, Nat.mul_pos (by decide) hFpos⟩
                        (qAdd ⟨6, M, hMpos⟩ delta)) := by
      have hL' : qLt X (qAdd ⟨6, M, hMpos⟩ delta) := hL_lt
      simp only [qLt, qMul, Int.natCast_mul] at hL' ⊢
      have hpos : (0 : Int) < 9 * (2 * (F : Int)) := by omega
      have := Int.mul_lt_mul_of_pos_right hL' hpos
      grind
    have h3 : qLe (qMul ⟨9, 2 * F, Nat.mul_pos (by decide) hFpos⟩
                        (qAdd ⟨6, M, hMpos⟩ delta))
                  (qAdd ⟨27, M * F, Nat.mul_pos hMpos hFpos⟩ eps) := by
      simp only [qLe, qMul, qAdd, delta, Int.natCast_mul]
      have he0 : 0 < eps.num := (qPos_iff eps).mp heps
      have hM0 : (0 : Int) < (M : Int) := by omega
      have hF0 : (1 : Int) ≤ (F : Int) := by omega
      have hed : (0 : Int) < (eps.den : Int) := qDen_int_pos eps
      have hkey : 9 * eps.num * (M : Int) * (F : Int) ≤ 10 * eps.num * (M : Int) * ((F : Int) * (F : Int)) := by
        have hF2 : (F : Int) ≤ (F : Int) * (F : Int) := by
          have := Int.mul_le_mul_of_nonneg_left hF0 (by omega : (0 : Int) ≤ (F : Int))
          omega
        have h1' : 9 * (F : Int) ≤ 10 * ((F : Int) * (F : Int)) := by omega
        have h2' := Int.mul_le_mul_of_nonneg_left h1' (Int.mul_nonneg (Int.le_of_lt he0) (Int.le_of_lt hM0))
        grind
      have hfac_nn : (0 : Int) ≤ (M : Int) * (eps.den : Int) :=
        Int.mul_nonneg (Int.le_of_lt hM0) (Int.le_of_lt hed)
      have hkey2 := Int.mul_le_mul_of_nonneg_right hkey hfac_nn
      grind
    exact qLt_of_qLt_of_qLe h2 h3
  have hsub_lt : ∀ a b e : Q, qLt a (qAdd b e) → qLt (qSub a b) e := by
    intro a b e h
    simp only [qLt, qSub, qAdd, qNeg, Int.natCast_mul] at h ⊢
    have ha := qDen_int_pos a; have hb := qDen_int_pos b; have he := qDen_int_pos e
    have h1 := Int.mul_lt_mul_of_pos_right h hb
    have h2 : (a.num * (b.den : Int) + -b.num * (a.den : Int)) * (e.den : Int) * (b.den : Int) <
              e.num * ((a.den : Int) * (b.den : Int)) * (b.den : Int) := by grind
    exact Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hb)
  exact hsub_lt _ _ _ (qLt_of_qLe_of_qLt (qLe_of_qEq habs_eq) hstep)

/-- MAIN THEOREM (Resolution of Ramanujan Machine Conjecture E2,
    arXiv:1907.00205 Table 3 row 10 / Nature 590 (2021) SI Table 1 row 10):

    The polynomial continued fraction
      3 + 4 / (8 + 20 / (15 + 54 / (24 + ... + (n+3)*n^2 / ((n+1)*(n+3)))))
    converges to 3 / (-10 + 4 * e) in Real. -/
theorem ramanujan_machine_e2_limit :
    ∀ eps : Q, qLt qZero eps →
      ∃ N : Nat, ∀ n : Nat, N ≤ n →
        rLt (rAbs (rSub (rOfQ (evalCF n)) targetE2)) (rOfQ eps) := by
  intro eps heps
  obtain ⟨N, hN⟩ := exists_const_div_fact_lt 27 eps heps
  refine ⟨N, fun n hn => ?_⟩
  have hbd := ramanujan_machine_e2_effective_bound n
  have hfac_mono : fact N ≤ fact n := fact_mono hn
  have hlt_q : qLt ⟨27, (n + 1) * (n + 1) * (n + 1) * fact n,
                    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
                      (fact_pos n)⟩ eps := by
    have hle : qLe ⟨27, (n + 1) * (n + 1) * (n + 1) * fact n,
                    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
                      (fact_pos n)⟩
                   ⟨27, fact N, fact_pos N⟩ := by
      unfold qLe; dsimp
      have h1 : 1 ≤ (n + 1) * (n + 1) * (n + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
      have h2 : fact N ≤ (n + 1) * (n + 1) * (n + 1) * fact n := by
        have := Nat.mul_le_mul h1 hfac_mono
        simpa using this
      have h2' := Int.ofNat_le.mpr h2
      grind
    exact qLt_of_qLe_of_qLt hle hN
  let b : Q := ⟨27, (n + 1) * (n + 1) * (n + 1) * fact n,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
      (fact_pos n)⟩
  let d : Q := qSub eps b
  have hd : qLt qZero d := by
    simp only [qLt, qZero, qOfNat, d, b, qSub, qAdd, qNeg, Int.natCast_mul] at hlt_q ⊢
    omega
  have ⟨hd2pos, hd2eq⟩ := qHalf_pos hd
  unfold rLe rAbs rSub rAdd rNeg rOfQ targetE2 quotLift2 at hbd
  dsimp at hbd
  obtain ⟨M, hM⟩ := hbd (qMul d ⟨1, 2, by decide⟩) hd2pos
  unfold rLt rAbs rSub rAdd rNeg rOfQ targetE2 quotLift2
  dsimp
  refine ⟨qMul d ⟨1, 2, by decide⟩, hd2pos, M, fun K hK => ?_⟩
  have h1 := hM K hK
  -- (x K) - b < d / 2 and eps - b = d => d / 2 <= eps - (x K)
  have h2 : qLe (qMul d ⟨1, 2, by decide⟩) (qSub eps ((cAbs (cSub (cConst (evalCF n)) targetCauchy)).seq K)) := by
    have hsp : qEq (qSub eps ((cAbs (cSub (cConst (evalCF n)) targetCauchy)).seq K))
                   (qSub d (qSub ((cAbs (cSub (cConst (evalCF n)) targetCauchy)).seq K) b)) := by
      simp only [qEq, d, qSub, qAdd, qNeg, Int.natCast_mul]; grind
    apply qLe_trans _ (qLe_of_qEq (qEq_symm hsp))
    have hsub_le : ∀ r u : Q, qLt u r → qLe r (qSub (qAdd r r) u) := by
      intro r u hru
      simp only [qLt, qLe, qSub, qAdd, qNeg, Int.natCast_mul] at hru ⊢
      have hr := qDen_int_pos r; have hu := qDen_int_pos u
      have h1' := Int.mul_lt_mul_of_pos_right hru (Int.mul_pos hr hr)
      grind
    exact qLe_trans (hsub_le _ _ h1) (qLe_of_qEq (qSub_congr hd2eq (qEq_refl _)))
  exact h2

end RamanujanMachineE2

#print axioms RamanujanMachineE2.evalCF_eq_pq
#print axioms RamanujanMachineE2.targetE2_mul_denom
#print axioms RamanujanMachineE2.ramanujan_machine_e2_effective_bound
#print axioms RamanujanMachineE2.ramanujan_machine_e2_limit

