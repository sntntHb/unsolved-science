/-
  Affirmative Resolution of Problem 2 of Kim & Zheng (2020),
  "History, Developments and Open Problems on Approximation Properties",
  Mathematics 8(7), 1117 (DOI: 10.3390/math8071117).

  Theorem (Problem 2):
    Let 1 < q < ∞ and let X be a real Banach space.
    If X* has the (∑ ℓ_q)_1-AP, then X has the q-AP.

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace KimZhengProblem2

-- ============================================================================
-- SECTION 1: Rationals Q and Cauchy Reals R
-- ============================================================================

structure RatRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatRep.equiv (a b : RatRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem RatRep.equiv_refl (a : RatRep) : RatRep.equiv a a := rfl

theorem RatRep.equiv_symm {a b : RatRep} (h : RatRep.equiv a b) : RatRep.equiv b a := h.symm

theorem RatRep.equiv_trans {a b c : RatRep} (h1 : RatRep.equiv a b) (h2 : RatRep.equiv b c) :
    RatRep.equiv a c := by
  unfold RatRep.equiv at *
  have hb_pos := b.den_pos
  have hb : (b.den : Int) ≠ 0 := by omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance RatRep.setoid : Setoid RatRep where
  r := RatRep.equiv
  iseqv := ⟨RatRep.equiv_refl, RatRep.equiv_symm, RatRep.equiv_trans⟩

def Q : Type := Quotient RatRep.setoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk RatRep.setoid ⟨n, d, hd⟩
def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)
def Q.zero : Q := Q.ofNat 0
def Q.one : Q := Q.ofNat 1

instance : Zero Q := ⟨Q.zero⟩
instance : One Q := ⟨Q.one⟩

def Q.add : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => Q.mk (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      show (a₁.num * b₁.den + b₁.num * a₁.den) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.den + b₂.num * a₂.den) * ((a₁.den * b₁.den : Nat) : Int)
      have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
      have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
      rw [Int.natCast_mul, Int.natCast_mul]
      grind)

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Q.mk (-a.num) a.den a.den_pos)
    (by
      intro a b h
      apply Quotient.sound
      show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
      have h' : a.num * (b.den : Int) = b.num * (a.den : Int) := h
      grind)

def Q.mul : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => Q.mk (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      apply Quotient.sound
      show (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
      have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
      have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
      rw [Int.natCast_mul, Int.natCast_mul]
      grind)

def Q.inv : Q → Q :=
  Quotient.lift
    (fun a =>
      if h : a.num > 0 then Q.mk a.den a.num.toNat (by omega)
      else if h2 : a.num < 0 then Q.mk (-(a.den : Int)) (-a.num).toNat (by omega)
      else Q.zero)
    (by
      intro a b hab
      have h' : a.num * (b.den : Int) = b.num * (a.den : Int) := hab
      have ha_pos := a.den_pos
      have hb_pos := b.den_pos
      by_cases h1 : a.num > 0
      · have hb1 : b.num > 0 := by
          have hpos : a.num * (b.den : Int) > 0 := Int.mul_pos h1 (by omega)
          have hbpos : b.num * (a.den : Int) > 0 := by omega
          exact Classical.byContradiction fun hnb => by
            have : b.num ≤ 0 := by omega
            have : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg this (by omega)
            omega
        simp only [h1, hb1, ↓reduceDIte]
        apply Quotient.sound
        show (a.den : Int) * (b.num.toNat : Int) = (b.den : Int) * (a.num.toNat : Int)
        have ha_eq : (a.num.toNat : Int) = a.num := by omega
        have hb_eq : (b.num.toNat : Int) = b.num := by omega
        grind
      · by_cases h2 : a.num < 0
        · have hb1 : ¬(b.num > 0) := by
            intro hb1
            have : b.num * (a.den : Int) > 0 := Int.mul_pos hb1 (by omega)
            have : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h2 (by omega)
            omega
          have hb2 : b.num < 0 := by
            have : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h2 (by omega)
            have : b.num * (a.den : Int) < 0 := by omega
            exact Classical.byContradiction fun hnb => by
              have : b.num ≥ 0 := by omega
              have : b.num * (a.den : Int) ≥ 0 := Int.mul_nonneg this (by omega)
              omega
          simp only [h1, h2, hb1, hb2, ↓reduceDIte]
          apply Quotient.sound
          show (-(a.den : Int)) * ((-b.num).toNat : Int) = (-(b.den : Int)) * ((-a.num).toNat : Int)
          have ha_eq : ((-a.num).toNat : Int) = -a.num := by omega
          have hb_eq : ((-b.num).toNat : Int) = -b.num := by omega
          grind
        · have ha0 : a.num = 0 := by omega
          have hb0 : b.num = 0 := by
            have : b.num * (a.den : Int) = 0 := by rw [← h', ha0, Int.zero_mul]
            exact (Int.mul_eq_zero.mp this).resolve_right (by omega)
          have hb1 : ¬(b.num > 0) := by omega
          have hb2 : ¬(b.num < 0) := by omega
          simp only [h1, h2, hb1, hb2, ↓reduceDIte])

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨fun a b => a + (-b)⟩
instance : Mul Q := ⟨Q.mul⟩
instance : Div Q := ⟨fun a b => a * Q.inv b⟩

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ (fun a b => a.num * (b.den : Int) ≤ b.num * (a.den : Int))
    (by
      intro a₁ b₁ a₂ b₂ ha hb
      have ha' : a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) := ha
      have hb' : b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) := hb
      have ha1 := a₁.den_pos; have hb1 := b₁.den_pos
      have ha2 := a₂.den_pos; have hb2 := b₂.den_pos
      apply propext
      have hpos1 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) := Int.mul_pos (by omega) (by omega)
      have hpos2 : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) := Int.mul_pos (by omega) (by omega)
      have heq1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
                  a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
      have heq2 : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
                  b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
      constructor
      · intro h
        have h1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) ≤
                  b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) :=
          Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
        rw [heq1, heq2] at h1
        exact Int.le_of_mul_le_mul_right h1 hpos2
      · intro h
        have h1 : a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) ≤
                  b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) :=
          Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
        rw [← heq1, ← heq2] at h1
        exact Int.le_of_mul_le_mul_right h1 hpos1)

instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

end KimZhengProblem2

namespace KimZhengProblem2

-- Field & order lemmas for Q
theorem Q.add_comm (a b : Q) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun a b => Quotient.sound (by
    show (a.num * b.den + b.num * a.den) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.den + a.num * b.den) * ((a.den * b.den : Nat) : Int)
    rw [Int.natCast_mul, Int.natCast_mul]; grind)

theorem Q.add_assoc (a b c : Q) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (by
    show ((a.num * b.den + b.num * a.den) * c.den + c.num * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) + (b.num * c.den + c.num * b.den) * a.den) *
         (((a.den * b.den) * c.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem Q.zero_add (a : Q) : (0 : Q) + a = a :=
  Quotient.inductionOn a fun a => Quotient.sound (by
    show ((0 : Int) * a.den + a.num * (1 : Nat)) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem Q.add_zero (a : Q) : a + (0 : Q) = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_cancel (a : Q) : a + (-a) = 0 :=
  Quotient.inductionOn a fun a => Quotient.sound (by
    show (a.num * a.den + (-a.num) * a.den) * (1 : Nat) = (0 : Int) * ((a.den * a.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem Q.mul_comm (a b : Q) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun a b => Quotient.sound (by
    show (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
         (b.num * a.num) * ((a.den * b.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem Q.mul_assoc (a b c : Q) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (by
    show (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem Q.one_mul (a : Q) : (1 : Q) * a = a :=
  Quotient.inductionOn a fun a => Quotient.sound (by
    show ((1 : Int) * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem Q.mul_one (a : Q) : a * (1 : Q) = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.mul_add (a b c : Q) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun a b c => Quotient.sound (by
    show (a.num * (b.num * c.den + c.num * b.den)) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem Q.add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.mul_add, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  induction a using Quotient.inductionOn with
  | _ a =>
    have hnum : a.num ≠ 0 := by
      intro h0
      apply ha
      apply Quotient.sound
      show a.num * (1 : Nat) = (0 : Int) * (a.den : Int)
      omega
    have ha_pos := a.den_pos
    show Q.mul (Quotient.mk RatRep.setoid a) (Q.inv (Quotient.mk RatRep.setoid a)) = 1
    by_cases h1 : a.num > 0
    · have hinv : Q.inv (Quotient.mk RatRep.setoid a) = Q.mk a.den a.num.toNat (by omega) := by
        show (if h : a.num > 0 then Q.mk a.den a.num.toNat (by omega)
              else if h2 : a.num < 0 then Q.mk (-(a.den : Int)) (-a.num).toNat (by omega)
              else Q.zero) = _
        simp only [h1, ↓reduceDIte]
      rw [hinv]
      apply Quotient.sound
      show (a.num * (a.den : Int)) * (1 : Nat) = (1 : Int) * ((a.den * a.num.toNat : Nat) : Int)
      simp only [Int.natCast_mul]
      have : (a.num.toNat : Int) = a.num := by omega
      grind
    · have h2 : a.num < 0 := by omega
      have hinv : Q.inv (Quotient.mk RatRep.setoid a) = Q.mk (-(a.den : Int)) (-a.num).toNat (by omega) := by
        show (if h : a.num > 0 then Q.mk a.den a.num.toNat (by omega)
              else if h2 : a.num < 0 then Q.mk (-(a.den : Int)) (-a.num).toNat (by omega)
              else Q.zero) = _
        simp only [h1, h2, ↓reduceDIte]
      rw [hinv]
      apply Quotient.sound
      show (a.num * (-(a.den : Int))) * (1 : Nat) = (1 : Int) * ((a.den * (-a.num).toNat : Nat) : Int)
      simp only [Int.natCast_mul]
      have : ((-a.num).toNat : Int) = -a.num := by omega
      grind

theorem Q.zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  have h' : (0 : Int) * (1 : Nat) = (1 : Int) * (1 : Nat) := Quotient.exact h
  omega

theorem Q.le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a fun a => Int.le_refl _

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun a b h1 h2 => Quotient.sound (Int.le_antisymm h1 h2)) h1 h2

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Quotient.inductionOn₃ a b c (fun a b c h1 h2 => by
    have hb_pos : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
    have ha_pos : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
    have hc_pos : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
    have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc_pos)
    have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha_pos)
    have e1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have e2 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by grind
    have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by grind
    rw [e1] at m1
    have m3 := Int.le_trans m1 m2
    rw [e2, e3] at m3
    exact Int.le_of_mul_le_mul_right m3 hb_pos) h1 h2

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun a b => Int.le_total _ _

theorem Q.lt_iff {a b : Q} : a < b ↔ a ≤ b ∧ a ≠ b := Iff.rfl

theorem Q.not_le {a b : Q} : ¬(a ≤ b) ↔ b < a := by
  constructor
  · intro h
    cases Q.le_total a b with
    | inl h1 => exact absurd h1 h
    | inr h1 => exact ⟨h1, fun heq => h (heq ▸ Q.le_refl a)⟩
  · intro ⟨h1, hne⟩ h2
    exact hne (Q.le_antisymm h1 h2)

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c :=
  Quotient.inductionOn₃ a b c (fun a b c h => by
    show (a.num * c.den + c.num * a.den) * ((b.den * c.den : Nat) : Int) ≤
         (b.num * c.den + c.num * b.den) * ((a.den * c.den : Nat) : Int)
    simp only [Int.natCast_mul]
    have hc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := by have := c.den_pos; exact Int.mul_nonneg (by omega) (by omega)
    have h1 := Int.mul_le_mul_of_nonneg_right h hc
    have e1 : (a.num * c.den + c.num * a.den) * ((b.den : Int) * (c.den : Int)) =
              a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) + c.num * (a.den : Int) * (b.den : Int) * (c.den : Int) := by grind
    have e2 : (b.num * c.den + c.num * b.den) * ((a.den : Int) * (c.den : Int)) =
              b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) + c.num * (a.den : Int) * (b.den : Int) * (c.den : Int) := by grind
    rw [e1, e2]
    exact Int.add_le_add_right h1 _) h

theorem Q.mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Quotient.inductionOn₂ a b (fun a b ha hb => by
    have ha' : (0 : Int) ≤ a.num := by
      have : (0 : Int) * (a.den : Int) ≤ a.num * (1 : Nat) := ha
      omega
    have hb' : (0 : Int) ≤ b.num := by
      have : (0 : Int) * (b.den : Int) ≤ b.num * (1 : Nat) := hb
      omega
    show (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * (1 : Nat)
    have := Int.mul_nonneg ha' hb'
    omega) ha hb

theorem Q.mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨Q.mul_nonneg ha.1 hb.1, ?_⟩
  intro h0
  have ha0 : a ≠ 0 := ha.2.symm
  have hb0 : b ≠ 0 := hb.2.symm
  have h1 : Q.inv a * (a * b) = Q.inv a * 0 := congrArg (Q.mul (Q.inv a)) h0.symm
  rw [← Q.mul_assoc, Q.mul_comm (Q.inv a) a, Q.mul_inv_cancel ha0, Q.one_mul] at h1
  have hz : Q.inv a * 0 = 0 := by
    have := Q.mul_add (Q.inv a) 0 0
    rw [Q.add_zero] at this
    have h2 := congrArg (fun x => x + -(Q.inv a * 0)) this
    rw [Q.add_neg_cancel, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
    exact h2.symm
  rw [hz] at h1
  exact hb0 h1

theorem Q.zero_mul (a : Q) : (0 : Q) * a = 0 := by
  have h := Q.add_mul (0 : Q) 0 a
  rw [Q.add_zero] at h
  have h2 := congrArg (fun x => x + -((0 : Q) * a)) h
  rw [Q.add_neg_cancel, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
  exact h2.symm

theorem Q.mul_zero (a : Q) : a * (0 : Q) = 0 := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← Q.add_mul, Q.add_neg_cancel, Q.zero_mul]
  have h2 := congrArg (fun x => -(a * b) + x) h
  rw [← Q.add_assoc, Q.add_comm (-(a * b)), Q.add_neg_cancel, Q.zero_add, Q.add_zero] at h2
  exact h2

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  have h := Q.add_neg_cancel (-a)
  have h2 := congrArg (fun x => a + x) h
  rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, Q.add_zero] at h2
  exact h2

theorem Q.neg_add (a b : Q) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [Q.add_assoc, ← Q.add_assoc b (-a), Q.add_comm b (-a), Q.add_assoc (-a) b, ← Q.add_assoc]
      _ = 0 + 0 := by rw [Q.add_neg_cancel, Q.add_neg_cancel]
      _ = 0 := Q.add_zero 0
  have h2 := congrArg (fun x => -(a + b) + x) h
  rw [← Q.add_assoc, Q.add_comm (-(a + b)), Q.add_neg_cancel, Q.zero_add, Q.add_zero] at h2
  exact h2.symm

theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_cancel a

theorem Q.sub_nonneg {a b : Q} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := Q.add_le_add_right h a
    rw [Q.zero_add] at h1
    have e : b - a + a = b := by
      show b + -a + a = b
      rw [Q.add_assoc, Q.add_comm (-a) a, Q.add_neg_cancel, Q.add_zero]
    rw [e] at h1
    exact h1
  · intro h
    have h1 := Q.add_le_add_right h (-a)
    rw [Q.add_neg_cancel] at h1
    exact h1

theorem Q.sub_pos {a b : Q} : 0 < b - a ↔ a < b := by
  constructor
  · intro ⟨h1, hne⟩
    refine ⟨Q.sub_nonneg.mp h1, fun heq => hne ?_⟩
    rw [heq, Q.sub_self]
  · intro ⟨h1, hne⟩
    refine ⟨Q.sub_nonneg.mpr h1, fun heq => hne ?_⟩
    have h2 : b - a + a = 0 + a := congrArg (fun x => x + a) heq.symm
    rw [Q.zero_add] at h2
    have e : b - a + a = b := by
      show b + -a + a = b
      rw [Q.add_assoc, Q.add_comm (-a) a, Q.add_neg_cancel, Q.add_zero]
    rw [e] at h2
    exact h2.symm

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply Q.sub_nonneg.mp
  have e : c * b - c * a = c * (b - a) := by
    show c * b + -(c * a) = c * (b + -a)
    rw [Q.mul_add, Q.mul_neg]
  rw [e]
  exact Q.mul_nonneg hc (Q.sub_nonneg.mpr h)

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]
  exact Q.mul_le_mul_of_nonneg_left h hc

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨Q.le_trans h1 h2.1, fun heq => h2.2 (Q.le_antisymm h2.1 (heq ▸ h1))⟩

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨Q.le_trans h1.1 h2, fun heq => h1.2 (Q.le_antisymm h1.1 (heq ▸ h2))⟩

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  Q.lt_of_lt_of_le h1 h2.1

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  refine ⟨Q.add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have h1 := congrArg (fun x => x + -c) heq
  rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h1
  exact h1

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have m1 := Q.add_lt_add_right h1 c
  have m2 := Q.add_lt_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at m2
  exact Q.lt_trans m1 m2

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have m1 := Q.add_le_add_right h1 c
  have m2 := Q.add_le_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at m2
  exact Q.le_trans m1 m2

theorem Q.zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, Q.zero_ne_one⟩
  show (0 : Int) * (1 : Nat) ≤ (1 : Int) * (1 : Nat)
  omega

theorem Q.inv_pos {a : Q} (ha : 0 < a) : 0 < Q.inv a := by
  cases Q.le_total (Q.inv a) 0 with
  | inr h =>
    refine ⟨h, fun heq => ?_⟩
    have h1 := Q.mul_inv_cancel ha.2.symm
    rw [← heq, Q.mul_zero] at h1
    exact Q.zero_ne_one h1
  | inl h =>
    have hmul : a * Q.inv a ≤ a * 0 := Q.mul_le_mul_of_nonneg_left h ha.1
    rw [Q.mul_inv_cancel ha.2.symm, Q.mul_zero] at hmul
    exact absurd (Q.le_antisymm Q.zero_lt_one.1 hmul) Q.zero_ne_one

noncomputable def Q.abs (a : Q) : Q :=
  if Classical.propDecidable (0 ≤ a) |>.decide then a else -a

-- Simpler: use Classical.dec directly with `if`
noncomputable def Q.abs' (a : Q) : Q := by
  classical exact if 0 ≤ a then a else -a

theorem Q.abs'_nonneg (a : Q) : 0 ≤ Q.abs' a := by
  unfold Q.abs'
  split
  · assumption
  · rename_i h
    have hlt := Q.not_le.mp h
    have hsub := Q.sub_nonneg.mpr hlt.1
    have e : (0 : Q) - a = -a := Q.zero_add (-a)
    rw [e] at hsub
    exact hsub

theorem Q.le_abs' (a : Q) : a ≤ Q.abs' a := by
  unfold Q.abs'
  split
  · exact Q.le_refl a
  · rename_i h
    have hlt := Q.not_le.mp h
    have hneg : 0 ≤ -a := by
      have := Q.sub_nonneg.mpr hlt.1
      rwa [show (0 : Q) - a = -a from Q.zero_add (-a)] at this
    exact Q.le_trans hlt.1 hneg

theorem Q.neg_le_abs' (a : Q) : -a ≤ Q.abs' a := by
  unfold Q.abs'
  split
  · rename_i h
    have hneg : -a ≤ 0 := by
      have := Q.add_le_add_right h (-a)
      rwa [Q.zero_add, Q.add_neg_cancel] at this
    exact Q.le_trans hneg h
  · exact Q.le_refl (-a)

theorem Q.abs'_le {a b : Q} : Q.abs' a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Q.le_trans (Q.le_abs' a) h⟩
    have h1 := Q.le_trans (Q.neg_le_abs' a) h
    have h2 := Q.add_le_add_right h1 (a + -b)
    have e1 : -a + (a + -b) = -b := by
      rw [← Q.add_assoc, Q.add_comm (-a) a, Q.add_neg_cancel, Q.zero_add]
    have e2 : b + (a + -b) = a := by
      rw [Q.add_comm a (-b), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    rwa [e1, e2] at h2
  · intro ⟨h1, h2⟩
    unfold Q.abs'
    split
    · exact h2
    · have h3 := Q.add_le_add_right h1 (b + -a)
      have e1 : -b + (b + -a) = -a := by
        rw [← Q.add_assoc, Q.add_comm (-b) b, Q.add_neg_cancel, Q.zero_add]
      have e2 : a + (b + -a) = b := by
        rw [Q.add_comm b (-a), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rwa [e1, e2] at h3

theorem Q.abs'_lt {a b : Q} : Q.abs' a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    have hle := Q.abs'_le.mp h.1
    refine ⟨⟨hle.1, fun heq => h.2 ?_⟩, ⟨hle.2, fun heq => h.2 ?_⟩⟩
    · have hneg : -a = b := by rw [← heq, Q.neg_neg]
      apply Q.le_antisymm h.1
      rw [← hneg]
      exact Q.neg_le_abs' a
    · apply Q.le_antisymm h.1
      rw [← heq]
      exact Q.le_abs' a
  · intro ⟨h1, h2⟩
    refine ⟨Q.abs'_le.mpr ⟨h1.1, h2.1⟩, fun heq => ?_⟩
    unfold Q.abs' at heq
    split at heq
    · exact h2.2 heq
    · have : -b = a := by rw [← heq, Q.neg_neg]
      exact h1.2 this

theorem Q.abs'_neg (a : Q) : Q.abs' (-a) = Q.abs' a := by
  apply Q.le_antisymm
  · exact Q.abs'_le.mpr ⟨by
      have := Q.le_abs' a
      have h1 := Q.add_le_add_right this (-a + -Q.abs' a)
      have e1 : a + (-a + -Q.abs' a) = -Q.abs' a := by
        rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have e2 : Q.abs' a + (-a + -Q.abs' a) = -a := by
        rw [Q.add_comm (-a) (-Q.abs' a), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rwa [e1, e2] at h1, Q.neg_le_abs' a⟩
  · exact Q.abs'_le.mpr ⟨by
      have := Q.neg_le_abs' (-a)
      rw [Q.neg_neg] at this
      have h1 := Q.add_le_add_right (Q.le_abs' (-a)) (a + -Q.abs' (-a))
      have e1 : -a + (a + -Q.abs' (-a)) = -Q.abs' (-a) := by
        rw [← Q.add_assoc, Q.add_comm (-a) a, Q.add_neg_cancel, Q.zero_add]
      have e2 : Q.abs' (-a) + (a + -Q.abs' (-a)) = a := by
        rw [Q.add_comm a (-Q.abs' (-a)), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rwa [e1, e2] at h1, by have := Q.neg_le_abs' (-a); rwa [Q.neg_neg] at this⟩

theorem Q.abs'_add (a b : Q) : Q.abs' (a + b) ≤ Q.abs' a + Q.abs' b := by
  apply Q.abs'_le.mpr
  refine ⟨?_, Q.add_le_add (Q.le_abs' a) (Q.le_abs' b)⟩
  rw [Q.neg_add]
  have ha := (Q.abs'_le.mp (Q.le_refl (Q.abs' a))).1
  have hb := (Q.abs'_le.mp (Q.le_refl (Q.abs' b))).1
  exact Q.add_le_add ha hb

theorem Q.abs'_of_nonneg {a : Q} (h : 0 ≤ a) : Q.abs' a = a := by
  unfold Q.abs'; simp [h]

theorem Q.abs'_of_nonpos {a : Q} (h : a ≤ 0) : Q.abs' a = -a := by
  by_cases h0 : 0 ≤ a
  · have heq := Q.le_antisymm h h0
    rw [heq, Q.abs'_of_nonneg (Q.le_refl 0)]
    have := Q.add_neg_cancel (0 : Q); rwa [Q.zero_add] at this
  · unfold Q.abs'; simp [h0]

theorem Q.abs'_mul (a b : Q) : Q.abs' (a * b) = Q.abs' a * Q.abs' b := by
  by_cases ha : 0 ≤ a
  · rw [Q.abs'_of_nonneg ha]
    by_cases hb : 0 ≤ b
    · rw [Q.abs'_of_nonneg hb, Q.abs'_of_nonneg (Q.mul_nonneg ha hb)]
    · have hb' := (Q.not_le.mp hb).1
      have hnb : 0 ≤ -b := by have := Q.sub_nonneg.mpr hb'; rwa [show (0 : Q) - b = -b from Q.zero_add (-b)] at this
      have hab : a * b ≤ 0 := by
        have := Q.mul_nonneg ha hnb
        rw [Q.mul_neg] at this
        have h1 := Q.add_le_add_right this (a * b)
        rwa [Q.zero_add, Q.add_comm (-(a * b)), Q.add_neg_cancel] at h1
      rw [Q.abs'_of_nonpos hb', Q.abs'_of_nonpos hab, Q.mul_neg]
  · have ha' := (Q.not_le.mp ha).1
    have hna : 0 ≤ -a := by have := Q.sub_nonneg.mpr ha'; rwa [show (0 : Q) - a = -a from Q.zero_add (-a)] at this
    rw [Q.abs'_of_nonpos ha']
    by_cases hb : 0 ≤ b
    · have hab : a * b ≤ 0 := by
        have := Q.mul_nonneg hna hb
        rw [Q.neg_mul] at this
        have h1 := Q.add_le_add_right this (a * b)
        rwa [Q.zero_add, Q.add_comm (-(a * b)), Q.add_neg_cancel] at h1
      rw [Q.abs'_of_nonneg hb, Q.abs'_of_nonpos hab, Q.neg_mul]
    · have hb' := (Q.not_le.mp hb).1
      have hnb : 0 ≤ -b := by have := Q.sub_nonneg.mpr hb'; rwa [show (0 : Q) - b = -b from Q.zero_add (-b)] at this
      have hab : 0 ≤ a * b := by
        have := Q.mul_nonneg hna hnb
        rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this
      rw [Q.abs'_of_nonpos hb', Q.abs'_of_nonneg hab, Q.neg_mul, Q.mul_neg, Q.neg_neg]

theorem Q.half_pos {ε : Q} (hε : 0 < ε) : 0 < ε / (1 + 1) ∧ ε / (1 + 1) + ε / (1 + 1) = ε := by
  have h2 : (0 : Q) < 1 + 1 := Q.lt_trans Q.zero_lt_one (by
    have := Q.add_lt_add_right Q.zero_lt_one 1
    rwa [Q.zero_add] at this)
  refine ⟨Q.mul_pos hε (Q.inv_pos h2), ?_⟩
  show ε * Q.inv (1 + 1) + ε * Q.inv (1 + 1) = ε
  have e : ε * Q.inv (1 + 1) + ε * Q.inv (1 + 1) = ε * ((1 + 1) * Q.inv (1 + 1)) := by
    rw [Q.add_mul, Q.one_mul, Q.mul_add]
  rw [e, Q.mul_inv_cancel h2.2.symm, Q.mul_one]

theorem Q.exists_nat_gt (q : Q) : ∃ n : Nat, q < Q.ofNat n := by
  induction q using Quotient.inductionOn with
  | _ a =>
    refine ⟨a.num.toNat + 1, ?_⟩
    have ha_pos := a.den_pos
    refine ⟨?_, ?_⟩
    · show a.num * (1 : Nat) ≤ ((a.num.toNat + 1 : Nat) : Int) * (a.den : Int)
      have h1 : a.num ≤ (a.num.toNat : Int) := by omega
      have h2 : (a.num.toNat : Int) + 1 ≤ ((a.num.toNat + 1 : Nat) : Int) * (a.den : Int) := by
        have : (1 : Int) ≤ (a.den : Int) := by omega
        have := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ (a.num.toNat : Int) + 1 by omega)
        grind
      omega
    · intro heq
      have h' : a.num * (1 : Nat) = ((a.num.toNat + 1 : Nat) : Int) * (a.den : Int) := Quotient.exact heq
      have : (1 : Int) ≤ (a.den : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ (a.num.toNat : Int) + 1 by omega)
      grind

end KimZhengProblem2

namespace KimZhengProblem2

-- ============================================================================
-- SECTION 1b: Cauchy Reals R and Dedekind Completeness
-- ============================================================================

def IsQCauchy (f : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs' (f m - f n) < ε

structure QCauchy where
  seq : Nat → Q
  cauchy : IsQCauchy seq

def QCauchy.equiv (f g : QCauchy) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs' (f.seq n - g.seq n) < ε

theorem QCauchy.equiv_refl (f : QCauchy) : QCauchy.equiv f f := fun ε hε =>
  ⟨0, fun n _ => by rw [Q.sub_self]; rwa [Q.abs'_of_nonneg (Q.le_refl 0)]⟩

theorem QCauchy.equiv_symm {f g : QCauchy} (h : QCauchy.equiv f g) : QCauchy.equiv g f := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have heq : g.seq n - f.seq n = -(f.seq n - g.seq n) := by
    show g.seq n + -(f.seq n) = -(f.seq n + -(g.seq n))
    rw [Q.neg_add, Q.neg_neg, Q.add_comm]
  rw [heq, Q.abs'_neg]
  exact hN n hn

theorem QCauchy.equiv_trans {f g h : QCauchy} (h1 : QCauchy.equiv f g) (h2 : QCauchy.equiv g h) :
    QCauchy.equiv f h := by
  intro ε hε
  obtain ⟨hε2, hsum⟩ := Q.half_pos hε
  obtain ⟨N1, hN1⟩ := h1 _ hε2
  obtain ⟨N2, hN2⟩ := h2 _ hε2
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have e : f.seq n - h.seq n = (f.seq n - g.seq n) + (g.seq n - h.seq n) := by
    show f.seq n + -(h.seq n) = (f.seq n + -(g.seq n)) + (g.seq n + -(h.seq n))
    rw [Q.add_assoc, ← Q.add_assoc (-(g.seq n)), Q.add_comm (-(g.seq n)), Q.add_neg_cancel, Q.zero_add]
  rw [e]
  have hle := Q.abs'_add (f.seq n - g.seq n) (g.seq n - h.seq n)
  have hlt := Q.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                           (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [hsum] at hlt
  exact Q.lt_of_le_of_lt hle hlt

instance QCauchy.setoid : Setoid QCauchy where
  r := QCauchy.equiv
  iseqv := ⟨QCauchy.equiv_refl, QCauchy.equiv_symm, QCauchy.equiv_trans⟩

def R : Type := Quotient QCauchy.setoid

def QCauchy.const (q : Q) : QCauchy :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩⟩

def R.ofQ (q : Q) : R := Quotient.mk QCauchy.setoid (QCauchy.const q)
def R.ofNat (n : Nat) : R := R.ofQ (Q.ofNat n)
def R.ofInt (n : Int) : R := R.ofQ (Q.ofInt n)

instance : Zero R := ⟨R.ofQ 0⟩
instance : One R := ⟨R.ofQ 1⟩

theorem QCauchy.bounded (f : QCauchy) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs' (f.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := f.cauchy 1 Q.zero_lt_one
  have hfin : ∀ k : Nat, ∃ M : Q, 0 ≤ M ∧ ∀ i < k, Q.abs' (f.seq i) ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨0, Q.le_refl 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      obtain ⟨M, hM0, hM⟩ := ih
      cases Q.le_total M (Q.abs' (f.seq k)) with
      | inl h =>
        refine ⟨Q.abs' (f.seq k), Q.abs'_nonneg _, fun i hi => ?_⟩
        cases Nat.lt_succ_iff_lt_or_eq.mp hi with
        | inl hlt => exact Q.le_trans (hM i hlt) h
        | inr heq => subst heq; exact Q.le_refl _
      | inr h =>
        refine ⟨M, hM0, fun i hi => ?_⟩
        cases Nat.lt_succ_iff_lt_or_eq.mp hi with
        | inl hlt => exact hM i hlt
        | inr heq => subst heq; exact h
  obtain ⟨M, hM0, hM⟩ := hfin N
  let B : Q := M + Q.abs' (f.seq N) + 1
  have hBpos : 0 < B := by
    have h1 : (0 : Q) ≤ M + Q.abs' (f.seq N) := by
      have := Q.add_le_add hM0 (Q.abs'_nonneg (f.seq N))
      rwa [Q.add_zero] at this
    exact Q.lt_of_le_of_lt h1 (by have := Q.add_lt_add_right Q.zero_lt_one (M + Q.abs' (f.seq N)); rwa [Q.zero_add, Q.add_comm 1] at this)
  refine ⟨B, hBpos, fun n => ?_⟩
  by_cases hn : n < N
  · have h1 := hM n hn
    have h2 : (0 : Q) ≤ Q.abs' (f.seq N) + 1 := by
      have := Q.add_le_add (Q.abs'_nonneg (f.seq N)) Q.zero_lt_one.1
      rwa [Q.add_zero] at this
    have h3 := Q.add_le_add h1 h2
    rwa [Q.add_zero, ← Q.add_assoc] at h3
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    have hd := (hN n N hge (Nat.le_refl N)).1
    have e : f.seq n = (f.seq n - f.seq N) + f.seq N := by
      show f.seq n = f.seq n + -(f.seq N) + f.seq N
      rw [Q.add_assoc, Q.add_comm (-(f.seq N)), Q.add_neg_cancel, Q.add_zero]
    have h1 : Q.abs' (f.seq n) ≤ 1 + Q.abs' (f.seq N) := by
      rw [e]
      exact Q.le_trans (Q.abs'_add _ _) (Q.add_le_add_right hd _)
    have h2 : 1 + Q.abs' (f.seq N) ≤ B := by
      have h0 := Q.add_le_add_right hM0 (Q.abs' (f.seq N) + 1)
      rw [Q.zero_add, ← Q.add_assoc] at h0
      rwa [Q.add_comm 1 (Q.abs' (f.seq N))]
    exact Q.le_trans h1 h2

def QCauchy.add (f g : QCauchy) : QCauchy :=
  ⟨fun n => f.seq n + g.seq n, by
    intro ε hε
    obtain ⟨hε2, hsum⟩ := Q.half_pos hε
    obtain ⟨N1, hN1⟩ := f.cauchy _ hε2
    obtain ⟨N2, hN2⟩ := g.cauchy _ hε2
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have e : (f.seq m + g.seq m) - (f.seq n + g.seq n) = (f.seq m - f.seq n) + (g.seq m - g.seq n) := by
      show (f.seq m + g.seq m) + -(f.seq n + g.seq n) = (f.seq m + -(f.seq n)) + (g.seq m + -(g.seq n))
      rw [Q.neg_add, Q.add_assoc, ← Q.add_assoc (g.seq m), Q.add_comm (g.seq m) (-(f.seq n)),
          Q.add_assoc (-(f.seq n)), ← Q.add_assoc]
    rw [e]
    have hlt := Q.add_lt_add (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
                             (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [hsum] at hlt
    exact Q.lt_of_le_of_lt (Q.abs'_add _ _) hlt⟩

def QCauchy.neg (f : QCauchy) : QCauchy :=
  ⟨fun n => -(f.seq n), by
    intro ε hε
    obtain ⟨N, hN⟩ := f.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have e : -(f.seq m) - -(f.seq n) = -(f.seq m - f.seq n) := by
      show -(f.seq m) + -(-(f.seq n)) = -(f.seq m + -(f.seq n))
      rw [Q.neg_add]
    rw [e, Q.abs'_neg]
    exact hN m n hm hn⟩

def QCauchy.mul (f g : QCauchy) : QCauchy :=
  ⟨fun n => f.seq n * g.seq n, by
    intro ε hε
    obtain ⟨Bf, hBfpos, hBf⟩ := f.bounded
    obtain ⟨Bg, hBgpos, hBg⟩ := g.bounded
    obtain ⟨hε2, hsum⟩ := Q.half_pos hε
    have hεf : 0 < (ε / (1 + 1)) / Bg := Q.mul_pos hε2 (Q.inv_pos hBgpos)
    have hεg : 0 < (ε / (1 + 1)) / Bf := Q.mul_pos hε2 (Q.inv_pos hBfpos)
    obtain ⟨N1, hN1⟩ := f.cauchy _ hεf
    obtain ⟨N2, hN2⟩ := g.cauchy _ hεg
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have e : f.seq m * g.seq m - f.seq n * g.seq n =
             (f.seq m - f.seq n) * g.seq m + f.seq n * (g.seq m - g.seq n) := by
      show f.seq m * g.seq m + -(f.seq n * g.seq n) =
           (f.seq m + -(f.seq n)) * g.seq m + f.seq n * (g.seq m + -(g.seq n))
      rw [Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg, Q.add_assoc,
          ← Q.add_assoc (-(f.seq n * g.seq m)), Q.add_comm (-(f.seq n * g.seq m)), Q.add_neg_cancel, Q.zero_add]
    rw [e]
    have h1 : Q.abs' ((f.seq m - f.seq n) * g.seq m) < ε / (1 + 1) := by
      rw [Q.abs'_mul]
      have hd := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hle1 := Q.mul_le_mul_of_nonneg_left (hBg m) (Q.abs'_nonneg (f.seq m - f.seq n))
      have hlt2 : Q.abs' (f.seq m - f.seq n) * Bg < ((ε / (1 + 1)) / Bg) * Bg := by
        have hsub := Q.sub_pos.mpr hd
        have hmp := Q.mul_pos hsub hBgpos
        have e2 : (((ε / (1 + 1)) / Bg) - Q.abs' (f.seq m - f.seq n)) * Bg =
                  ((ε / (1 + 1)) / Bg) * Bg - Q.abs' (f.seq m - f.seq n) * Bg := by
          show ((ε / (1 + 1)) / Bg + -(Q.abs' (f.seq m - f.seq n))) * Bg = _
          rw [Q.add_mul, Q.neg_mul]; rfl
        rw [e2] at hmp
        exact Q.sub_pos.mp hmp
      have hcancel : ((ε / (1 + 1)) / Bg) * Bg = ε / (1 + 1) := by
        show (ε / (1 + 1)) * Q.inv Bg * Bg = ε / (1 + 1)
        rw [Q.mul_assoc, Q.mul_comm (Q.inv Bg) Bg, Q.mul_inv_cancel hBgpos.2.symm, Q.mul_one]
      rw [hcancel] at hlt2
      exact Q.lt_of_le_of_lt hle1 hlt2
    have h2 : Q.abs' (f.seq n * (g.seq m - g.seq n)) < ε / (1 + 1) := by
      rw [Q.abs'_mul]
      have hd := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hle1 := Q.mul_le_mul_of_nonneg_right (hBf n) (Q.abs'_nonneg (g.seq m - g.seq n))
      have hlt2 : Bf * Q.abs' (g.seq m - g.seq n) < Bf * ((ε / (1 + 1)) / Bf) := by
        have hsub := Q.sub_pos.mpr hd
        have hmp := Q.mul_pos hBfpos hsub
        have e2 : Bf * (((ε / (1 + 1)) / Bf) - Q.abs' (g.seq m - g.seq n)) =
                  Bf * ((ε / (1 + 1)) / Bf) - Bf * Q.abs' (g.seq m - g.seq n) := by
          show Bf * ((ε / (1 + 1)) / Bf + -(Q.abs' (g.seq m - g.seq n))) = _
          rw [Q.mul_add, Q.mul_neg]; rfl
        rw [e2] at hmp
        exact Q.sub_pos.mp hmp
      have hcancel : Bf * ((ε / (1 + 1)) / Bf) = ε / (1 + 1) := by
        show Bf * ((ε / (1 + 1)) * Q.inv Bf) = ε / (1 + 1)
        rw [Q.mul_comm (ε / (1 + 1)), ← Q.mul_assoc, Q.mul_inv_cancel hBfpos.2.symm, Q.one_mul]
      rw [hcancel] at hlt2
      exact Q.lt_of_le_of_lt hle1 hlt2
    have hlt := Q.add_lt_add h1 h2
    rw [hsum] at hlt
    exact Q.lt_of_le_of_lt (Q.abs'_add _ _) hlt⟩

def R.add : R → R → R :=
  Quotient.lift₂ (fun f g => Quotient.mk QCauchy.setoid (QCauchy.add f g))
    (by
      intro f₁ g₁ f₂ g₂ hf hg
      apply Quotient.sound
      intro ε hε
      obtain ⟨hε2, hsum⟩ := Q.half_pos hε
      obtain ⟨N1, hN1⟩ := hf _ hε2
      obtain ⟨N2, hN2⟩ := hg _ hε2
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      show Q.abs' ((f₁.seq n + g₁.seq n) - (f₂.seq n + g₂.seq n)) < ε
      have e : (f₁.seq n + g₁.seq n) - (f₂.seq n + g₂.seq n) = (f₁.seq n - f₂.seq n) + (g₁.seq n - g₂.seq n) := by
        show (f₁.seq n + g₁.seq n) + -(f₂.seq n + g₂.seq n) = (f₁.seq n + -(f₂.seq n)) + (g₁.seq n + -(g₂.seq n))
        rw [Q.neg_add, Q.add_assoc, ← Q.add_assoc (g₁.seq n), Q.add_comm (g₁.seq n) (-(f₂.seq n)),
            Q.add_assoc (-(f₂.seq n)), ← Q.add_assoc]
      rw [e]
      have hlt := Q.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                               (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
      rw [hsum] at hlt
      exact Q.lt_of_le_of_lt (Q.abs'_add _ _) hlt)

def R.neg : R → R :=
  Quotient.lift (fun f => Quotient.mk QCauchy.setoid (QCauchy.neg f))
    (by
      intro f₁ f₂ hf
      apply Quotient.sound
      intro ε hε
      obtain ⟨N, hN⟩ := hf ε hε
      refine ⟨N, fun n hn => ?_⟩
      show Q.abs' (-(f₁.seq n) - -(f₂.seq n)) < ε
      have e : -(f₁.seq n) - -(f₂.seq n) = -(f₁.seq n - f₂.seq n) := by
        show -(f₁.seq n) + -(-(f₂.seq n)) = -(f₁.seq n + -(f₂.seq n))
        rw [Q.neg_add]
      rw [e, Q.abs'_neg]
      exact hN n hn)

def R.mul : R → R → R :=
  Quotient.lift₂ (fun f g => Quotient.mk QCauchy.setoid (QCauchy.mul f g))
    (by
      intro f₁ g₁ f₂ g₂ hf hg
      apply Quotient.sound
      intro ε hε
      obtain ⟨Bg1, hBg1pos, hBg1⟩ := g₁.bounded
      obtain ⟨Bf2, hBf2pos, hBf2⟩ := f₂.bounded
      obtain ⟨hε2, hsum⟩ := Q.half_pos hε
      obtain ⟨N1, hN1⟩ := hf _ (Q.mul_pos hε2 (Q.inv_pos hBg1pos))
      obtain ⟨N2, hN2⟩ := hg _ (Q.mul_pos hε2 (Q.inv_pos hBf2pos))
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      show Q.abs' (f₁.seq n * g₁.seq n - f₂.seq n * g₂.seq n) < ε
      have e : f₁.seq n * g₁.seq n - f₂.seq n * g₂.seq n =
               (f₁.seq n - f₂.seq n) * g₁.seq n + f₂.seq n * (g₁.seq n - g₂.seq n) := by
        show f₁.seq n * g₁.seq n + -(f₂.seq n * g₂.seq n) =
             (f₁.seq n + -(f₂.seq n)) * g₁.seq n + f₂.seq n * (g₁.seq n + -(g₂.seq n))
        rw [Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg, Q.add_assoc,
            ← Q.add_assoc (-(f₂.seq n * g₁.seq n)), Q.add_comm (-(f₂.seq n * g₁.seq n)), Q.add_neg_cancel, Q.zero_add]
      rw [e]
      have h1 : Q.abs' ((f₁.seq n - f₂.seq n) * g₁.seq n) < ε / (1 + 1) := by
        rw [Q.abs'_mul]
        have hd := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
        have hle1 := Q.mul_le_mul_of_nonneg_left (hBg1 n) (Q.abs'_nonneg (f₁.seq n - f₂.seq n))
        have hlt2 : Q.abs' (f₁.seq n - f₂.seq n) * Bg1 < ((ε / (1 + 1)) / Bg1) * Bg1 := by
          have hmp := Q.mul_pos (Q.sub_pos.mpr hd) hBg1pos
          have e2 : (((ε / (1 + 1)) / Bg1) - Q.abs' (f₁.seq n - f₂.seq n)) * Bg1 =
                    ((ε / (1 + 1)) / Bg1) * Bg1 - Q.abs' (f₁.seq n - f₂.seq n) * Bg1 := by
            show ((ε / (1 + 1)) / Bg1 + -(Q.abs' (f₁.seq n - f₂.seq n))) * Bg1 = _
            rw [Q.add_mul, Q.neg_mul]; rfl
          have hmp' : 0 < (((ε / (1 + 1)) / Bg1) - Q.abs' (f₁.seq n - f₂.seq n)) * Bg1 := hmp
          rw [e2] at hmp'; exact Q.sub_pos.mp hmp'
        have hcancel : ((ε / (1 + 1)) / Bg1) * Bg1 = ε / (1 + 1) := by
          show (ε / (1 + 1)) * Q.inv Bg1 * Bg1 = ε / (1 + 1)
          rw [Q.mul_assoc, Q.mul_comm (Q.inv Bg1) Bg1, Q.mul_inv_cancel hBg1pos.2.symm, Q.mul_one]
        rw [hcancel] at hlt2; exact Q.lt_of_le_of_lt hle1 hlt2
      have h2 : Q.abs' (f₂.seq n * (g₁.seq n - g₂.seq n)) < ε / (1 + 1) := by
        rw [Q.abs'_mul]
        have hd := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
        have hle1 := Q.mul_le_mul_of_nonneg_right (hBf2 n) (Q.abs'_nonneg (g₁.seq n - g₂.seq n))
        have hlt2 : Bf2 * Q.abs' (g₁.seq n - g₂.seq n) < Bf2 * ((ε / (1 + 1)) / Bf2) := by
          have hmp := Q.mul_pos hBf2pos (Q.sub_pos.mpr hd)
          have e2 : Bf2 * (((ε / (1 + 1)) / Bf2) - Q.abs' (g₁.seq n - g₂.seq n)) =
                    Bf2 * ((ε / (1 + 1)) / Bf2) - Bf2 * Q.abs' (g₁.seq n - g₂.seq n) := by
            show Bf2 * ((ε / (1 + 1)) / Bf2 + -(Q.abs' (g₁.seq n - g₂.seq n))) = _
            rw [Q.mul_add, Q.mul_neg]; rfl
          have hmp' : 0 < Bf2 * (((ε / (1 + 1)) / Bf2) - Q.abs' (g₁.seq n - g₂.seq n)) := hmp
          rw [e2] at hmp'; exact Q.sub_pos.mp hmp'
        have hcancel : Bf2 * ((ε / (1 + 1)) / Bf2) = ε / (1 + 1) := by
          show Bf2 * ((ε / (1 + 1)) * Q.inv Bf2) = ε / (1 + 1)
          rw [Q.mul_comm (ε / (1 + 1)), ← Q.mul_assoc, Q.mul_inv_cancel hBf2pos.2.symm, Q.one_mul]
        rw [hcancel] at hlt2; exact Q.lt_of_le_of_lt hle1 hlt2
      have hlt := Q.add_lt_add h1 h2
      rw [hsum] at hlt
      exact Q.lt_of_le_of_lt (Q.abs'_add _ _) hlt)

instance : Add R := ⟨R.add⟩
instance : Neg R := ⟨R.neg⟩
instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Mul R := ⟨R.mul⟩

def R.le : R → R → Prop :=
  Quotient.lift₂ (fun f g => ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → f.seq n ≤ g.seq n + ε)
    (by
      intro f₁ g₁ f₂ g₂ hf hg
      apply propext
      have aux : ∀ a₁ b₁ a₂ b₂ : QCauchy, QCauchy.equiv a₁ a₂ → QCauchy.equiv b₁ b₂ →
          (∀ ε : Q, 0 < ε → ∃ N, ∀ n, N ≤ n → a₁.seq n ≤ b₁.seq n + ε) →
          (∀ ε : Q, 0 < ε → ∃ N, ∀ n, N ≤ n → a₂.seq n ≤ b₂.seq n + ε) := by
        intro a₁ b₁ a₂ b₂ ha hb hle ε hε
        obtain ⟨hε2, hsum2⟩ := Q.half_pos hε
        obtain ⟨hε4, hsum4⟩ := Q.half_pos hε2
        obtain ⟨N1, hN1⟩ := ha _ hε4
        obtain ⟨N2, hN2⟩ := hb _ hε4
        obtain ⟨N3, hN3⟩ := hle _ hε2
        refine ⟨Nat.max N1 (Nat.max N2 N3), fun n hn => ?_⟩
        have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
        have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
        have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
        have ha' : a₂.seq n ≤ a₁.seq n + ε / (1 + 1) / (1 + 1) := by
          have hd := (Q.abs'_le.mp (hN1 n hn1).1).1
          have h1 := Q.add_le_add_right hd (a₂.seq n + ε / (1 + 1) / (1 + 1))
          have e1 : -(ε / (1 + 1) / (1 + 1)) + (a₂.seq n + ε / (1 + 1) / (1 + 1)) = a₂.seq n := by
            rw [Q.add_comm (a₂.seq n), ← Q.add_assoc, Q.add_comm (-(_)), Q.add_neg_cancel, Q.zero_add]
          have e2 : (a₁.seq n - a₂.seq n) + (a₂.seq n + ε / (1 + 1) / (1 + 1)) = a₁.seq n + ε / (1 + 1) / (1 + 1) := by
            show (a₁.seq n + -(a₂.seq n)) + (a₂.seq n + _) = _
            rw [← Q.add_assoc, Q.add_assoc (a₁.seq n), Q.add_comm (-(a₂.seq n)), Q.add_neg_cancel, Q.add_zero]
          rwa [e1, e2] at h1
        have hb' : b₁.seq n ≤ b₂.seq n + ε / (1 + 1) / (1 + 1) := by
          have hd := (Q.abs'_le.mp (hN2 n hn2).1).2
          have h1 := Q.add_le_add_right hd (b₂.seq n)
          have e1 : (b₁.seq n - b₂.seq n) + b₂.seq n = b₁.seq n := by
            show b₁.seq n + -(b₂.seq n) + b₂.seq n = b₁.seq n
            rw [Q.add_assoc, Q.add_comm (-(b₂.seq n)), Q.add_neg_cancel, Q.add_zero]
          rw [e1, Q.add_comm] at h1
          exact h1
        have h3 := hN3 n hn3
        have h4 := Q.le_trans ha' (Q.add_le_add_right h3 _)
        have h5 := Q.le_trans h4 (Q.add_le_add_right (Q.add_le_add_right hb' _) _)
        have e3 : (b₂.seq n + ε / (1 + 1) / (1 + 1) + ε / (1 + 1)) + ε / (1 + 1) / (1 + 1) = b₂.seq n + ε := by
          rw [Q.add_assoc (b₂.seq n), Q.add_assoc (b₂.seq n),
              Q.add_comm (ε / (1 + 1) / (1 + 1)) (ε / (1 + 1)), Q.add_assoc (ε / (1 + 1)),
              hsum4, Q.add_comm (ε / (1 + 1)), hsum2]
        rwa [e3] at h5
      exact ⟨aux f₁ g₁ f₂ g₂ hf hg, aux f₂ g₂ f₁ g₁ (QCauchy.equiv_symm hf) (QCauchy.equiv_symm hg)⟩)

instance : LE R := ⟨R.le⟩
instance : LT R := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

end KimZhengProblem2

namespace KimZhengProblem2

-- Ring & order axioms for R
theorem R.add_comm (a b : R) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun f g => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs' ((f.seq n + g.seq n) - (g.seq n + f.seq n)) < ε
                      rw [Q.add_comm (f.seq n), Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem R.add_assoc (a b c : R) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun f g h => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs' (((f.seq n + g.seq n) + h.seq n) - (f.seq n + (g.seq n + h.seq n))) < ε
                      rw [Q.add_assoc, Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem R.zero_add (a : R) : (0 : R) + a = a :=
  Quotient.inductionOn a fun f => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs' (((0 : Q) + f.seq n) - f.seq n) < ε
                      rw [Q.zero_add, Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem R.add_zero (a : R) : a + (0 : R) = a := by rw [R.add_comm, R.zero_add]

theorem R.add_neg_cancel (a : R) : a + (-a) = 0 :=
  Quotient.inductionOn a fun f => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs' ((f.seq n + -(f.seq n)) - 0) < ε
                      rw [Q.add_neg_cancel, Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem R.mul_comm (a b : R) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun f g => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs' (f.seq n * g.seq n - g.seq n * f.seq n) < ε
                      rw [Q.mul_comm (f.seq n), Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem R.mul_assoc (a b c : R) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun f g h => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs' (f.seq n * g.seq n * h.seq n - f.seq n * (g.seq n * h.seq n)) < ε
                      rw [Q.mul_assoc, Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem R.one_mul (a : R) : (1 : R) * a = a :=
  Quotient.inductionOn a fun f => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs' ((1 : Q) * f.seq n - f.seq n) < ε
                      rw [Q.one_mul, Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem R.mul_one (a : R) : a * (1 : R) = a := by rw [R.mul_comm, R.one_mul]

theorem R.mul_add (a b c : R) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun f g h => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by show Q.abs' (f.seq n * (g.seq n + h.seq n) - (f.seq n * g.seq n + f.seq n * h.seq n)) < ε
                      rw [Q.mul_add, Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem R.add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem R.zero_mul (a : R) : (0 : R) * a = 0 := by
  have h := R.add_mul (0 : R) 0 a; rw [R.add_zero] at h
  have h2 := congrArg (fun x => x + -((0 : R) * a)) h
  rw [R.add_neg_cancel, R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
  exact h2.symm

theorem R.mul_zero (a : R) : a * (0 : R) = 0 := by rw [R.mul_comm, R.zero_mul]

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← R.add_mul, R.add_neg_cancel, R.zero_mul]
  have h2 := congrArg (fun x => -(a * b) + x) h
  rw [← R.add_assoc, R.add_comm (-(a * b)), R.add_neg_cancel, R.zero_add, R.add_zero] at h2
  exact h2

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) := by rw [R.mul_comm, R.neg_mul, R.mul_comm]

theorem R.neg_neg (a : R) : -(-a) = a := by
  have h := R.add_neg_cancel (-a)
  have h2 := congrArg (fun x => a + x) h
  rw [← R.add_assoc, R.add_neg_cancel, R.zero_add, R.add_zero] at h2
  exact h2

theorem R.neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [R.add_assoc, ← R.add_assoc b (-a), R.add_comm b (-a), R.add_assoc (-a) b, ← R.add_assoc]
      _ = 0 := by rw [R.add_neg_cancel, R.add_neg_cancel, R.add_zero]
  have h2 := congrArg (fun x => -(a + b) + x) h
  rw [← R.add_assoc, R.add_comm (-(a + b)), R.add_neg_cancel, R.zero_add, R.add_zero] at h2
  exact h2.symm

theorem R.sub_self (a : R) : a - a = 0 := R.add_neg_cancel a

theorem R.zero_ne_one : (0 : R) ≠ 1 := by
  intro h
  have h' : QCauchy.equiv (QCauchy.const 0) (QCauchy.const 1) := Quotient.exact h
  obtain ⟨N, hN⟩ := h' 1 Q.zero_lt_one
  have h1 := hN N (Nat.le_refl N)
  have e : (0 : Q) - 1 = -1 := Q.zero_add (-1)
  rw [show (QCauchy.const 0).seq N = 0 from rfl, show (QCauchy.const 1).seq N = 1 from rfl,
      e, Q.abs'_neg, Q.abs'_of_nonneg Q.zero_lt_one.1] at h1
  exact h1.2 rfl

-- Multiplicative inverse on R
theorem QCauchy.away_from_zero {f : QCauchy} (hf : ¬QCauchy.equiv f (QCauchy.const 0)) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs' (f.seq n) := by
  apply Classical.byContradiction
  intro hno
  apply hf
  intro ε hε
  obtain ⟨hε2, hsum⟩ := Q.half_pos hε
  obtain ⟨N0, hN0⟩ := f.cauchy _ hε2
  have hnot : ¬(∃ N : Nat, ∀ n : Nat, N ≤ n → ε / (1 + 1) ≤ Q.abs' (f.seq n)) :=
    fun h => hno ⟨_, hε2, h⟩
  have hle_ex : ∃ m : Nat, N0 ≤ m ∧ Q.abs' (f.seq m) < ε / (1 + 1) := by
    apply Classical.byContradiction
    intro hall
    apply hnot
    refine ⟨N0, fun n hn => ?_⟩
    exact Classical.byContradiction fun hlt => hall ⟨n, hn, Q.not_le.mp hlt⟩
  obtain ⟨m, hm, hfm⟩ := hle_ex
  refine ⟨N0, fun n hn => ?_⟩
  show Q.abs' (f.seq n - 0) < ε
  have e0 : f.seq n - 0 = f.seq n := by
    show f.seq n + -(0 : Q) = f.seq n
    have : -(0 : Q) = 0 := by have := Q.add_neg_cancel (0 : Q); rwa [Q.zero_add] at this
    rw [this, Q.add_zero]
  rw [e0]
  have e : f.seq n = (f.seq n - f.seq m) + f.seq m := by
    show f.seq n = f.seq n + -(f.seq m) + f.seq m
    rw [Q.add_assoc, Q.add_comm (-(f.seq m)), Q.add_neg_cancel, Q.add_zero]
  rw [e]
  have hlt := Q.add_lt_add (hN0 n m hn hm) hfm
  rw [hsum] at hlt
  exact Q.lt_of_le_of_lt (Q.abs'_add _ _) hlt

noncomputable def QCauchy.rep (a : R) : QCauchy := Classical.choose (Quotient.exists_rep a)
theorem QCauchy.rep_eq (a : R) : Quotient.mk QCauchy.setoid (QCauchy.rep a) = a :=
  Classical.choose_spec (Quotient.exists_rep a)

noncomputable def R.inv (a : R) : R := by
  classical
  exact if h : a = 0 then 0 else
    let f := QCauchy.rep a
    have hf : ¬QCauchy.equiv f (QCauchy.const 0) := fun heq => h (by rw [← QCauchy.rep_eq a]; exact Quotient.sound heq)
    let δ := Classical.choose (QCauchy.away_from_zero hf)
    let hδ := Classical.choose_spec (QCauchy.away_from_zero hf)
    let N0 := Classical.choose hδ.2
    let hN0 := Classical.choose_spec hδ.2
    Quotient.mk QCauchy.setoid ⟨fun n => if N0 ≤ n then Q.inv (f.seq n) else 0, by
      intro ε hε
      have hδ2 : 0 < δ * δ := Q.mul_pos hδ.1 hδ.1
      obtain ⟨N1, hN1⟩ := f.cauchy (ε * (δ * δ)) (Q.mul_pos hε hδ2)
      refine ⟨Nat.max N0 N1, fun m n hm hn => ?_⟩
      have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
      have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      simp only [hm0, hn0, ↓reduceIte]
      have hfm_pos : 0 < Q.abs' (f.seq m) := Q.lt_of_lt_of_le hδ.1 (hN0 m hm0)
      have hfn_pos : 0 < Q.abs' (f.seq n) := Q.lt_of_lt_of_le hδ.1 (hN0 n hn0)
      have hfm0 : f.seq m ≠ 0 := fun h0 => by rw [h0, Q.abs'_of_nonneg (Q.le_refl 0)] at hfm_pos; exact hfm_pos.2 rfl
      have hfn0 : f.seq n ≠ 0 := fun h0 => by rw [h0, Q.abs'_of_nonneg (Q.le_refl 0)] at hfn_pos; exact hfn_pos.2 rfl
      have heq : Q.inv (f.seq m) - Q.inv (f.seq n) = (f.seq n - f.seq m) * (Q.inv (f.seq m) * Q.inv (f.seq n)) := by
        show Q.inv (f.seq m) + -(Q.inv (f.seq n)) = (f.seq n + -(f.seq m)) * (Q.inv (f.seq m) * Q.inv (f.seq n))
        rw [Q.add_mul, Q.neg_mul]
        have t1 : f.seq n * (Q.inv (f.seq m) * Q.inv (f.seq n)) = Q.inv (f.seq m) := by
          rw [Q.mul_comm (Q.inv (f.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel hfn0, Q.one_mul]
        have t2 : f.seq m * (Q.inv (f.seq m) * Q.inv (f.seq n)) = Q.inv (f.seq n) := by
          rw [← Q.mul_assoc, Q.mul_inv_cancel hfm0, Q.one_mul]
        rw [t1, t2]
      rw [heq, Q.abs'_mul, Q.abs'_mul]
      have hinv_le : ∀ x : Q, x ≠ 0 → δ ≤ Q.abs' x → Q.abs' (Q.inv x) ≤ Q.inv δ := by
        intro x hx hle
        have h1 : Q.abs' x * Q.abs' (Q.inv x) = 1 := by
          rw [← Q.abs'_mul, Q.mul_inv_cancel hx, Q.abs'_of_nonneg Q.zero_lt_one.1]
        have h2 : δ * Q.abs' (Q.inv x) ≤ 1 := by
          rw [← h1]; exact Q.mul_le_mul_of_nonneg_right hle (Q.abs'_nonneg _)
        have h3 := Q.mul_le_mul_of_nonneg_left h2 (Q.inv_pos hδ.1).1
        rw [← Q.mul_assoc, Q.mul_comm (Q.inv δ) δ, Q.mul_inv_cancel hδ.1.2.symm, Q.one_mul, Q.mul_one] at h3
        exact h3
      have hprod_le : Q.abs' (Q.inv (f.seq m)) * Q.abs' (Q.inv (f.seq n)) ≤ Q.inv δ * Q.inv δ :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right (hinv_le _ hfm0 (hN0 m hm0)) (Q.abs'_nonneg _))
                   (Q.mul_le_mul_of_nonneg_left (hinv_le _ hfn0 (hN0 n hn0)) (Q.inv_pos hδ.1).1)
      have hle1 := Q.mul_le_mul_of_nonneg_left hprod_le (Q.abs'_nonneg (f.seq n - f.seq m))
      have hd := hN1 n m hn1 hm1
      have hinv_pos2 : 0 < Q.inv δ * Q.inv δ := Q.mul_pos (Q.inv_pos hδ.1) (Q.inv_pos hδ.1)
      have hlt2 : Q.abs' (f.seq n - f.seq m) * (Q.inv δ * Q.inv δ) < (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) := by
        have hmp := Q.mul_pos (Q.sub_pos.mpr hd) hinv_pos2
        have e2 : (ε * (δ * δ) - Q.abs' (f.seq n - f.seq m)) * (Q.inv δ * Q.inv δ) =
                  (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) - Q.abs' (f.seq n - f.seq m) * (Q.inv δ * Q.inv δ) := by
          show (ε * (δ * δ) + -(Q.abs' (f.seq n - f.seq m))) * _ = _
          rw [Q.add_mul, Q.neg_mul]; rfl
        rw [e2] at hmp; exact Q.sub_pos.mp hmp
      have hcancel : (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) = ε := by
        have h1 : (δ * δ) * (Q.inv δ * Q.inv δ) = 1 := by
          calc (δ * δ) * (Q.inv δ * Q.inv δ)
              = δ * (δ * (Q.inv δ * Q.inv δ)) := Q.mul_assoc _ _ _
            _ = δ * ((δ * Q.inv δ) * Q.inv δ) := by rw [← Q.mul_assoc δ (Q.inv δ)]
            _ = δ * (1 * Q.inv δ) := by rw [Q.mul_inv_cancel hδ.1.2.symm]
            _ = δ * Q.inv δ := by rw [Q.one_mul]
            _ = 1 := Q.mul_inv_cancel hδ.1.2.symm
        rw [Q.mul_assoc, h1, Q.mul_one]
      rw [hcancel] at hlt2
      exact Q.lt_of_le_of_lt hle1 hlt2⟩

noncomputable instance : Div R := ⟨fun a b => a * R.inv b⟩

theorem R.mul_inv_cancel {a : R} (ha : a ≠ 0) : a * R.inv a = 1 := by
  unfold R.inv
  simp only [ha, ↓reduceDIte]
  let f := QCauchy.rep a
  have hrep : a = Quotient.mk QCauchy.setoid f := (QCauchy.rep_eq a).symm
  refine Eq.trans (congrArg (fun x : R => R.mul x _) hrep) ?_
  apply Quotient.sound
  intro ε hε
  have hf : ¬QCauchy.equiv f (QCauchy.const 0) := fun heq => ha (by rw [← QCauchy.rep_eq a]; exact Quotient.sound heq)
  let δ := Classical.choose (QCauchy.away_from_zero hf)
  let hδ := Classical.choose_spec (QCauchy.away_from_zero hf)
  let N0 := Classical.choose hδ.2
  let hN0 := Classical.choose_spec hδ.2
  refine ⟨N0, fun n hn => ?_⟩
  show Q.abs' (f.seq n * (if N0 ≤ n then Q.inv (f.seq n) else 0) - 1) < ε
  simp only [hn, ↓reduceIte]
  have hfn_pos : 0 < Q.abs' (f.seq n) := Q.lt_of_lt_of_le hδ.1 (hN0 n hn)
  have hfn0 : f.seq n ≠ 0 := fun h0 => by rw [h0, Q.abs'_of_nonneg (Q.le_refl 0)] at hfn_pos; exact hfn_pos.2 rfl
  rw [Q.mul_inv_cancel hfn0, Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]
  exact hε

-- Order axioms on R
theorem R.le_refl (a : R) : a ≤ a :=
  Quotient.inductionOn a fun f ε hε =>
    ⟨0, fun n _ => by have := Q.add_le_add_right hε.1 (f.seq n); rwa [Q.zero_add, Q.add_comm] at this⟩

theorem R.le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Quotient.inductionOn₃ a b c (fun f g h h1 h2 ε hε => by
    obtain ⟨hε2, hsum⟩ := Q.half_pos hε
    obtain ⟨N1, hN1⟩ := h1 _ hε2
    obtain ⟨N2, hN2⟩ := h2 _ hε2
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have t1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have t2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have t3 := Q.le_trans t1 (Q.add_le_add_right t2 _)
    rwa [Q.add_assoc, hsum] at t3) h1 h2

theorem R.le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun f g h1 h2 => Quotient.sound fun ε hε => by
    obtain ⟨hε2, hsum⟩ := Q.half_pos hε
    obtain ⟨N1, hN1⟩ := h1 _ hε2
    obtain ⟨N2, hN2⟩ := h2 _ hε2
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have t1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have t2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hlt2 : ε / (1 + 1) < ε := by
      have := Q.add_lt_add_right hε2 (ε / (1 + 1))
      rwa [Q.zero_add, hsum] at this
    apply Q.abs'_lt.mpr
    constructor
    · have hsub := Q.add_le_add_right t2 (-(g.seq n) + -(ε / (1 + 1)))
      have e1 : g.seq n + (-(g.seq n) + -(ε / (1 + 1))) = -(ε / (1 + 1)) := by
        rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have e2 : (f.seq n + ε / (1 + 1)) + (-(g.seq n) + -(ε / (1 + 1))) = f.seq n - g.seq n := by
        show (f.seq n + ε / (1 + 1)) + (-(g.seq n) + -(ε / (1 + 1))) = f.seq n + -(g.seq n)
        rw [Q.add_assoc (f.seq n), Q.add_comm (-(g.seq n)), ← Q.add_assoc (ε / (1 + 1)),
            Q.add_neg_cancel, Q.zero_add]
      rw [e1, e2] at hsub
      have hneg_lt : -ε < -(ε / (1 + 1)) := by
        have := Q.add_lt_add_right hlt2 (-ε + -(ε / (1 + 1)))
        have e3 : ε / (1 + 1) + (-ε + -(ε / (1 + 1))) = -ε := by
          rw [Q.add_comm (-ε), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
        have e4 : ε + (-ε + -(ε / (1 + 1))) = -(ε / (1 + 1)) := by
          rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
        rwa [e3, e4] at this
      exact Q.lt_of_lt_of_le hneg_lt hsub
    · have hsub := Q.add_le_add_right t1 (-(g.seq n))
      have e1 : g.seq n + ε / (1 + 1) + -(g.seq n) = ε / (1 + 1) := by
        rw [Q.add_comm (g.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [e1] at hsub
      exact Q.lt_of_le_of_lt hsub hlt2) h1 h2

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  induction a, b using Quotient.inductionOn₂ with
  | _ f g =>
    by_cases h : ∀ ε : Q, 0 < ε → ∃ N, ∀ n, N ≤ n → f.seq n ≤ g.seq n + ε
    · exact Or.inl h
    · right
      have hex : ∃ ε₀ : Q, 0 < ε₀ ∧ ∀ N, ∃ n, N ≤ n ∧ g.seq n + ε₀ < f.seq n := by
        apply Classical.byContradiction
        intro hall
        apply h
        intro ε hε
        exact Classical.byContradiction fun hno => hall ⟨ε, hε, fun N =>
          Classical.byContradiction fun hno2 => hno ⟨N, fun n hn =>
            Classical.byContradiction fun hlt => hno2 ⟨n, hn, Q.not_le.mp hlt⟩⟩⟩
      obtain ⟨ε₀, hε₀, hfreq⟩ := hex
      obtain ⟨hε2, hsum⟩ := Q.half_pos hε₀
      obtain ⟨hε4, hsum4⟩ := Q.half_pos hε2
      obtain ⟨Nf, hNf⟩ := f.cauchy _ hε4
      obtain ⟨Ng, hNg⟩ := g.cauchy _ hε4
      obtain ⟨m, hm, hmg⟩ := hfreq (Nat.max Nf Ng)
      intro ε hε
      refine ⟨Nat.max Nf Ng, fun n hn => ?_⟩
      have hm1 : Nf ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
      have hm2 : Ng ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      have hn1 : Nf ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hn2 : Ng ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      have df : f.seq m ≤ f.seq n + ε₀ / (1 + 1) / (1 + 1) := by
        have hd := (Q.abs'_le.mp (hNf m n hm1 hn1).1).2
        have h1 := Q.add_le_add_right hd (f.seq n)
        have e1 : f.seq m - f.seq n + f.seq n = f.seq m := by
          show f.seq m + -(f.seq n) + f.seq n = f.seq m
          rw [Q.add_assoc, Q.add_comm (-(f.seq n)), Q.add_neg_cancel, Q.add_zero]
        rw [e1, Q.add_comm] at h1; exact h1
      have dg : g.seq n ≤ g.seq m + ε₀ / (1 + 1) / (1 + 1) := by
        have hd := (Q.abs'_le.mp (hNg n m hn2 hm2).1).2
        have h1 := Q.add_le_add_right hd (g.seq m)
        have e1 : g.seq n - g.seq m + g.seq m = g.seq n := by
          show g.seq n + -(g.seq m) + g.seq m = g.seq n
          rw [Q.add_assoc, Q.add_comm (-(g.seq m)), Q.add_neg_cancel, Q.add_zero]
        rw [e1, Q.add_comm] at h1; exact h1
      have hgn_le_fn : g.seq n ≤ f.seq n := by
        have hstep : ε₀ / (1 + 1) + ε₀ / (1 + 1) / (1 + 1) ≤ ε₀ := by
          have hq4_le_q2 : ε₀ / (1 + 1) / (1 + 1) ≤ ε₀ / (1 + 1) := by
            have := Q.add_le_add_right hε4.1 (ε₀ / (1 + 1) / (1 + 1))
            rwa [Q.zero_add, hsum4] at this
          have := Q.add_le_add (Q.le_refl (ε₀ / (1 + 1))) hq4_le_q2
          rwa [hsum] at this
        have h1 : g.seq n + ε₀ / (1 + 1) ≤ f.seq n + ε₀ / (1 + 1) / (1 + 1) := by
          have ha := Q.add_le_add_right dg (ε₀ / (1 + 1))
          rw [Q.add_assoc, Q.add_comm (ε₀ / (1 + 1) / (1 + 1))] at ha
          have hb := Q.add_le_add (Q.le_refl (g.seq m)) hstep
          exact Q.le_trans ha (Q.le_trans hb (Q.le_trans hmg.1 df))
        have h3 := Q.add_le_add_right h1 (-(ε₀ / (1 + 1) / (1 + 1)))
        have e1 : g.seq n + ε₀ / (1 + 1) + -(ε₀ / (1 + 1) / (1 + 1)) = g.seq n + ε₀ / (1 + 1) / (1 + 1) := by
          have htmp : ε₀ / (1 + 1) + -(ε₀ / (1 + 1) / (1 + 1)) = ε₀ / (1 + 1) / (1 + 1) := by
            calc ε₀ / (1 + 1) + -(ε₀ / (1 + 1) / (1 + 1))
                = (ε₀ / (1 + 1) / (1 + 1) + ε₀ / (1 + 1) / (1 + 1)) + -(ε₀ / (1 + 1) / (1 + 1)) := by rw [hsum4]
              _ = ε₀ / (1 + 1) / (1 + 1) + (ε₀ / (1 + 1) / (1 + 1) + -(ε₀ / (1 + 1) / (1 + 1))) := Q.add_assoc _ _ _
              _ = ε₀ / (1 + 1) / (1 + 1) := by rw [Q.add_neg_cancel, Q.add_zero]
          rw [Q.add_assoc, htmp]
        have e2 : f.seq n + ε₀ / (1 + 1) / (1 + 1) + -(ε₀ / (1 + 1) / (1 + 1)) = f.seq n := by
          rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        rw [e1, e2] at h3
        have h4 : g.seq n ≤ g.seq n + ε₀ / (1 + 1) / (1 + 1) := by
          have := Q.add_le_add_right hε4.1 (g.seq n); rwa [Q.zero_add, Q.add_comm] at this
        exact Q.le_trans h4 h3
      exact Q.le_trans hgn_le_fn (by have := Q.add_le_add_right hε.1 (f.seq n); rwa [Q.zero_add, Q.add_comm] at this)

theorem R.add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c :=
  Quotient.inductionOn₃ a b c (fun f g k h ε hε => by
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := Q.add_le_add_right (hN n hn) (k.seq n)
    show f.seq n + k.seq n ≤ g.seq n + k.seq n + ε
    rwa [Q.add_assoc (g.seq n), Q.add_comm ε (k.seq n), ← Q.add_assoc] at h1) h

theorem R.mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Quotient.inductionOn₂ a b (fun f g ha hb ε hε => by
    obtain ⟨Bf, hBfpos, hBf⟩ := f.bounded
    obtain ⟨Bg, hBgpos, hBg⟩ := g.bounded
    obtain ⟨hε2, hsum⟩ := Q.half_pos hε
    obtain ⟨N1, hN1⟩ := ha ((ε / (1 + 1)) / Bg) (Q.mul_pos hε2 (Q.inv_pos hBgpos))
    obtain ⟨N2, hN2⟩ := hb ((ε / (1 + 1)) / Bf) (Q.mul_pos hε2 (Q.inv_pos hBfpos))
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    show (0 : Q) ≤ f.seq n * g.seq n + ε
    have t1 : (0 : Q) ≤ f.seq n + (ε / (1 + 1)) / Bg := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have t2 : (0 : Q) ≤ g.seq n + (ε / (1 + 1)) / Bf := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    by_cases hfn : 0 ≤ f.seq n
    · by_cases hgn : 0 ≤ g.seq n
      · exact Q.le_trans (Q.mul_nonneg hfn hgn) (by have := Q.add_le_add_right hε.1 (f.seq n * g.seq n); rwa [Q.zero_add, Q.add_comm] at this)
      · have hgn' := (Q.not_le.mp hgn).1
        have h1 : f.seq n * (g.seq n + (ε / (1 + 1)) / Bf) ≥ 0 := Q.mul_nonneg hfn t2
        rw [Q.mul_add] at h1
        have hle_f : f.seq n ≤ Bf := Q.le_trans (Q.le_abs' _) (hBf n)
        have h2 : f.seq n * ((ε / (1 + 1)) / Bf) ≤ ε / (1 + 1) := by
          have hle2 : f.seq n * ((ε / (1 + 1)) / Bf) ≤ Bf * ((ε / (1 + 1)) / Bf) :=
            Q.mul_le_mul_of_nonneg_right hle_f (Q.mul_pos hε2 (Q.inv_pos hBfpos)).1
          have hc : Bf * ((ε / (1 + 1)) / Bf) = ε / (1 + 1) := by
            show Bf * ((ε / (1 + 1)) * Q.inv Bf) = ε / (1 + 1)
            rw [Q.mul_comm (ε / (1 + 1)), ← Q.mul_assoc, Q.mul_inv_cancel hBfpos.2.symm, Q.one_mul]
          rwa [hc] at hle2
        have h3 := Q.le_trans h1 (Q.add_le_add (Q.le_refl (f.seq n * g.seq n)) h2)
        have h4 : ε / (1 + 1) ≤ ε := by
          have := Q.add_le_add_right hε2.1 (ε / (1 + 1)); rwa [Q.zero_add, hsum] at this
        exact Q.le_trans h3 (Q.add_le_add (Q.le_refl _) h4)
    · have hfn' := (Q.not_le.mp hfn).1
      by_cases hgn : 0 ≤ g.seq n
      · have h1 : (f.seq n + (ε / (1 + 1)) / Bg) * g.seq n ≥ 0 := Q.mul_nonneg t1 hgn
        rw [Q.add_mul] at h1
        have hle_g : g.seq n ≤ Bg := Q.le_trans (Q.le_abs' _) (hBg n)
        have h2 : ((ε / (1 + 1)) / Bg) * g.seq n ≤ ε / (1 + 1) := by
          have hle2 : ((ε / (1 + 1)) / Bg) * g.seq n ≤ ((ε / (1 + 1)) / Bg) * Bg :=
            Q.mul_le_mul_of_nonneg_left hle_g (Q.mul_pos hε2 (Q.inv_pos hBgpos)).1
          have hc : ((ε / (1 + 1)) / Bg) * Bg = ε / (1 + 1) := by
            show (ε / (1 + 1)) * Q.inv Bg * Bg = ε / (1 + 1)
            rw [Q.mul_assoc, Q.mul_comm (Q.inv Bg), Q.mul_inv_cancel hBgpos.2.symm, Q.mul_one]
          rwa [hc] at hle2
        have h3 := Q.le_trans h1 (Q.add_le_add (Q.le_refl (f.seq n * g.seq n)) h2)
        have h4 : ε / (1 + 1) ≤ ε := by
          have := Q.add_le_add_right hε2.1 (ε / (1 + 1)); rwa [Q.zero_add, hsum] at this
        exact Q.le_trans h3 (Q.add_le_add (Q.le_refl _) h4)
      · have hgn' := (Q.not_le.mp hgn).1
        have hnf : 0 ≤ -(f.seq n) := by have := Q.sub_nonneg.mpr hfn'; rwa [show (0 : Q) - f.seq n = -(f.seq n) from Q.zero_add _] at this
        have hng : 0 ≤ -(g.seq n) := by have := Q.sub_nonneg.mpr hgn'; rwa [show (0 : Q) - g.seq n = -(g.seq n) from Q.zero_add _] at this
        have hprod : 0 ≤ f.seq n * g.seq n := by
          have := Q.mul_nonneg hnf hng; rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this
        exact Q.le_trans hprod (by have := Q.add_le_add_right hε.1 (f.seq n * g.seq n); rwa [Q.zero_add, Q.add_comm] at this)) ha hb

end KimZhengProblem2

namespace KimZhengProblem2

-- ============================================================================
-- SECTION 1d: Derived Order Lemmas, Archimedean Property, and Completeness of R
-- ============================================================================

theorem R.not_le {a b : R} : ¬(a ≤ b) ↔ b < a := by
  constructor
  · intro h
    cases R.le_total a b with
    | inl h1 => exact absurd h1 h
    | inr h1 => exact ⟨h1, fun heq => h (heq ▸ R.le_refl a)⟩
  · intro ⟨h1, hne⟩ h2
    exact hne (R.le_antisymm h1 h2)

theorem R.sub_nonneg {a b : R} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := R.add_le_add_right h a
    rw [R.zero_add] at h1
    have e : b - a + a = b := by
      show b + -a + a = b
      rw [R.add_assoc, R.add_comm (-a) a, R.add_neg_cancel, R.add_zero]
    rwa [e] at h1
  · intro h
    have h1 := R.add_le_add_right h (-a)
    rwa [R.add_neg_cancel] at h1

theorem R.sub_pos {a b : R} : 0 < b - a ↔ a < b := by
  constructor
  · intro ⟨h1, hne⟩
    refine ⟨R.sub_nonneg.mp h1, fun heq => hne ?_⟩
    rw [heq, R.sub_self]
  · intro ⟨h1, hne⟩
    refine ⟨R.sub_nonneg.mpr h1, fun heq => hne ?_⟩
    have h2 : b - a + a = 0 + a := congrArg (fun x => x + a) heq.symm
    rw [R.zero_add] at h2
    have e : b - a + a = b := by
      show b + -a + a = b
      rw [R.add_assoc, R.add_comm (-a) a, R.add_neg_cancel, R.add_zero]
    rw [e] at h2
    exact h2.symm

theorem R.lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨R.le_trans h1 h2.1, fun heq => h2.2 (R.le_antisymm h2.1 (heq ▸ h1))⟩

theorem R.lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨R.le_trans h1.1 h2, fun heq => h1.2 (R.le_antisymm h1.1 (heq ▸ h2))⟩

theorem R.lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  R.lt_of_lt_of_le h1 h2.1

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have m1 := R.add_le_add_right h1 c
  have m2 := R.add_le_add_right h2 b
  rw [R.add_comm c b, R.add_comm d b] at m2
  exact R.le_trans m1 m2

theorem R.add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  refine ⟨R.add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have h1 := congrArg (fun x => x + -c) heq
  rw [R.add_assoc, R.add_neg_cancel, R.add_zero, R.add_assoc, R.add_neg_cancel, R.add_zero] at h1
  exact h1

theorem R.add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have m1 := R.add_lt_add_right h1 c
  have m2 := R.add_lt_add_right h2 b
  rw [R.add_comm c b, R.add_comm d b] at m2
  exact R.lt_trans m1 m2

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply R.sub_nonneg.mp
  have e : c * b - c * a = c * (b - a) := by
    show c * b + -(c * a) = c * (b + -a)
    rw [R.mul_add, R.mul_neg]
  rw [e]
  exact R.mul_nonneg hc (R.sub_nonneg.mpr h)

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]
  exact R.mul_le_mul_of_nonneg_left h hc

theorem R.zero_lt_one : (0 : R) < 1 := by
  refine ⟨?_, R.zero_ne_one⟩
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  show (0 : Q) ≤ 1 + ε
  exact Q.le_trans Q.zero_lt_one.1 (by have := Q.add_le_add_right hε.1 1; rwa [Q.zero_add, Q.add_comm] at this)

theorem R.mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨R.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have h1 := congrArg (fun x => R.inv a * x) h0.symm
  rw [← R.mul_assoc, R.mul_comm (R.inv a) a, R.mul_inv_cancel ha.2.symm, R.one_mul, R.mul_zero] at h1
  exact hb.2 h1.symm

theorem R.inv_pos {a : R} (ha : 0 < a) : 0 < R.inv a := by
  cases R.le_total (R.inv a) 0 with
  | inr h =>
    refine ⟨h, fun heq => ?_⟩
    have h1 := R.mul_inv_cancel ha.2.symm
    rw [← heq, R.mul_zero] at h1
    exact R.zero_ne_one h1
  | inl h =>
    have h1 := R.mul_le_mul_of_nonneg_left h ha.1
    rw [R.mul_inv_cancel ha.2.symm, R.mul_zero] at h1
    exact absurd (R.le_antisymm R.zero_lt_one.1 h1) R.zero_ne_one

theorem R.mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply R.sub_pos.mp
  have e : c * b - c * a = c * (b - a) := by
    show c * b + -(c * a) = c * (b + -a)
    rw [R.mul_add, R.mul_neg]
  rw [e]
  exact R.mul_pos hc (R.sub_pos.mpr h)

theorem R.mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]
  exact R.mul_lt_mul_of_pos_left h hc

theorem R.div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  R.mul_pos ha (R.inv_pos hb)

theorem R.div_mul_cancel {a b : R} (hb : b ≠ 0) : a / b * b = a := by
  show a * R.inv b * b = a
  rw [R.mul_assoc, R.mul_comm (R.inv b) b, R.mul_inv_cancel hb, R.mul_one]

theorem R.mul_div_cancel {a b : R} (hb : b ≠ 0) : a * b / b = a := by
  show a * b * R.inv b = a
  rw [R.mul_assoc, R.mul_inv_cancel hb, R.mul_one]

theorem R.le_of_forall_pos_le_add {a b : R} (h : ∀ ε : R, 0 < ε → a ≤ b + ε) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hlt := R.not_le.mp hnot
  have h2 : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  have hε : 0 < (a - b) / (1 + 1) := R.div_pos (R.sub_pos.mpr hlt) h2
  have hle := h _ hε
  have hsum : (a - b) / (1 + 1) + (a - b) / (1 + 1) = a - b := by
    show (a - b) * R.inv (1 + 1) + (a - b) * R.inv (1 + 1) = a - b
    have e : (a - b) * R.inv (1 + 1) + (a - b) * R.inv (1 + 1) = (a - b) * ((1 + 1) * R.inv (1 + 1)) := by
      rw [R.add_mul, R.one_mul, R.mul_add]
    rw [e, R.mul_inv_cancel h2.2.symm, R.mul_one]
  have hlt2 : b + (a - b) / (1 + 1) < a := by
    have h1 := R.add_lt_add_right hε (b + (a - b) / (1 + 1))
    rw [R.zero_add, R.add_comm ((a - b) / (1 + 1)), R.add_assoc, hsum] at h1
    have e : b + (a - b) = a := by
      show b + (a + -b) = a
      rw [R.add_comm a (-b), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [e] at h1
  exact (R.not_le.mpr hlt2) hle

noncomputable def R.abs (a : R) : R := by
  classical exact if 0 ≤ a then a else -a

theorem R.abs_of_nonneg {a : R} (h : 0 ≤ a) : R.abs a = a := by unfold R.abs; simp [h]

theorem R.abs_of_nonpos {a : R} (h : a ≤ 0) : R.abs a = -a := by
  by_cases h0 : 0 ≤ a
  · have heq := R.le_antisymm h h0
    rw [heq, R.abs_of_nonneg (R.le_refl 0)]
    have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
  · unfold R.abs; simp [h0]

theorem R.abs_nonneg (a : R) : 0 ≤ R.abs a := by
  cases R.le_total 0 a with
  | inl h => rw [R.abs_of_nonneg h]; exact h
  | inr h =>
    rw [R.abs_of_nonpos h]
    have := R.sub_nonneg.mpr h; rwa [show (0 : R) - a = -a from R.zero_add (-a)] at this

theorem R.le_abs (a : R) : a ≤ R.abs a := by
  cases R.le_total 0 a with
  | inl h => rw [R.abs_of_nonneg h]; exact R.le_refl a
  | inr h => exact R.le_trans h (R.abs_nonneg a)

theorem R.neg_le_abs (a : R) : -a ≤ R.abs a := by
  cases R.le_total 0 a with
  | inl h =>
    rw [R.abs_of_nonneg h]
    have hn : -a ≤ 0 := by have := R.add_le_add_right h (-a); rwa [R.zero_add, R.add_neg_cancel] at this
    exact R.le_trans hn h
  | inr h => rw [R.abs_of_nonpos h]; exact R.le_refl (-a)

theorem R.abs_le {a b : R} : R.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, R.le_trans (R.le_abs a) h⟩
    have h1 := R.le_trans (R.neg_le_abs a) h
    have h2 := R.add_le_add_right h1 (a + -b)
    have e1 : -a + (a + -b) = -b := by rw [← R.add_assoc, R.add_comm (-a) a, R.add_neg_cancel, R.zero_add]
    have e2 : b + (a + -b) = a := by rw [R.add_comm a (-b), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [e1, e2] at h2
  · intro ⟨h1, h2⟩
    cases R.le_total 0 a with
    | inl ha => rw [R.abs_of_nonneg ha]; exact h2
    | inr ha =>
      rw [R.abs_of_nonpos ha]
      have h3 := R.add_le_add_right h1 (b + -a)
      have e1 : -b + (b + -a) = -a := by rw [← R.add_assoc, R.add_comm (-b) b, R.add_neg_cancel, R.zero_add]
      have e2 : a + (b + -a) = b := by rw [R.add_comm b (-a), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rwa [e1, e2] at h3

theorem R.abs_neg (a : R) : R.abs (-a) = R.abs a := by
  apply R.le_antisymm
  · apply R.abs_le.mpr
    refine ⟨?_, R.neg_le_abs a⟩
    have h1 := R.add_le_add_right (R.le_abs a) (-a + -R.abs a)
    have e1 : a + (-a + -R.abs a) = -R.abs a := by rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have e2 : R.abs a + (-a + -R.abs a) = -a := by rw [R.add_comm (-a), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [e1, e2] at h1
  · apply R.abs_le.mpr
    refine ⟨?_, by have := R.neg_le_abs (-a); rwa [R.neg_neg] at this⟩
    have h1 := R.add_le_add_right (R.le_abs (-a)) (a + -R.abs (-a))
    have e1 : -a + (a + -R.abs (-a)) = -R.abs (-a) := by rw [← R.add_assoc, R.add_comm (-a) a, R.add_neg_cancel, R.zero_add]
    have e2 : R.abs (-a) + (a + -R.abs (-a)) = a := by rw [R.add_comm a, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [e1, e2] at h1

theorem R.abs_add (a b : R) : R.abs (a + b) ≤ R.abs a + R.abs b := by
  apply R.abs_le.mpr
  refine ⟨?_, R.add_le_add (R.le_abs a) (R.le_abs b)⟩
  rw [R.neg_add]
  exact R.add_le_add (R.abs_le.mp (R.le_refl (R.abs a))).1 (R.abs_le.mp (R.le_refl (R.abs b))).1

theorem R.abs_mul (a b : R) : R.abs (a * b) = R.abs a * R.abs b := by
  cases R.le_total 0 a with
  | inl ha =>
    rw [R.abs_of_nonneg ha]
    cases R.le_total 0 b with
    | inl hb => rw [R.abs_of_nonneg hb, R.abs_of_nonneg (R.mul_nonneg ha hb)]
    | inr hb =>
      have hnb : 0 ≤ -b := by have := R.sub_nonneg.mpr hb; rwa [show (0 : R) - b = -b from R.zero_add _] at this
      have hab : a * b ≤ 0 := by
        have := R.mul_nonneg ha hnb; rw [R.mul_neg] at this
        have h1 := R.add_le_add_right this (a * b)
        rwa [R.zero_add, R.add_comm (-(a * b)), R.add_neg_cancel] at h1
      rw [R.abs_of_nonpos hb, R.abs_of_nonpos hab, R.mul_neg]
  | inr ha =>
    have hna : 0 ≤ -a := by have := R.sub_nonneg.mpr ha; rwa [show (0 : R) - a = -a from R.zero_add _] at this
    rw [R.abs_of_nonpos ha]
    cases R.le_total 0 b with
    | inl hb =>
      have hab : a * b ≤ 0 := by
        have := R.mul_nonneg hna hb; rw [R.neg_mul] at this
        have h1 := R.add_le_add_right this (a * b)
        rwa [R.zero_add, R.add_comm (-(a * b)), R.add_neg_cancel] at h1
      rw [R.abs_of_nonneg hb, R.abs_of_nonpos hab, R.neg_mul]
    | inr hb =>
      have hnb : 0 ≤ -b := by have := R.sub_nonneg.mpr hb; rwa [show (0 : R) - b = -b from R.zero_add _] at this
      have hab : 0 ≤ a * b := by have := R.mul_nonneg hna hnb; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
      rw [R.abs_of_nonpos hb, R.abs_of_nonneg hab, R.neg_mul, R.mul_neg, R.neg_neg]

theorem R.abs_zero : R.abs 0 = 0 := R.abs_of_nonneg (R.le_refl 0)

theorem R.abs_eq_zero {a : R} : R.abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hle : -(0 : R) ≤ a ∧ a ≤ 0 := R.abs_le.mp (h ▸ R.le_refl 0)
    have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
    rw [h0] at hle
    exact R.le_antisymm hle.2 hle.1
  · intro h; rw [h, R.abs_zero]

noncomputable def R.max (a b : R) : R := by
  classical exact if a ≤ b then b else a

theorem R.le_max_left (a b : R) : a ≤ R.max a b := by
  unfold R.max; split
  · assumption
  · exact R.le_refl a

theorem R.le_max_right (a b : R) : b ≤ R.max a b := by
  unfold R.max; split
  · exact R.le_refl b
  · rename_i h; exact (R.not_le.mp h).1

theorem R.max_le {a b c : R} (ha : a ≤ c) (hb : b ≤ c) : R.max a b ≤ c := by
  unfold R.max; split
  · exact hb
  · exact ha

-- Embedding Q -> R preserves operations and order
theorem R.ofQ_add (a b : Q) : R.ofQ (a + b) = R.ofQ a + R.ofQ b :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by show Q.abs' ((a + b) - (a + b)) < ε; rw [Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem R.ofQ_mul (a b : Q) : R.ofQ (a * b) = R.ofQ a * R.ofQ b :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by show Q.abs' (a * b - a * b) < ε; rw [Q.sub_self, Q.abs'_of_nonneg (Q.le_refl 0)]; exact hε⟩

theorem R.ofQ_le {a b : Q} : R.ofQ a ≤ R.ofQ b ↔ a ≤ b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnot
    have hlt := Q.not_le.mp hnot
    obtain ⟨hε2, hsum⟩ := Q.half_pos (Q.sub_pos.mpr hlt)
    obtain ⟨N, hN⟩ := h _ hε2
    have h1 : a ≤ b + (a - b) / (1 + 1) := hN N (Nat.le_refl N)
    have hlt2 : b + (a - b) / (1 + 1) < a := by
      have h2 := Q.add_lt_add_right hε2 (b + (a - b) / (1 + 1))
      rw [Q.zero_add, Q.add_comm ((a - b) / (1 + 1)), Q.add_assoc, hsum] at h2
      have e : b + (a - b) = a := by
        show b + (a + -b) = a; rw [Q.add_comm a (-b), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rwa [e] at h2
    exact (Q.not_le.mpr hlt2) h1
  · intro h ε hε
    exact ⟨0, fun _ _ => Q.le_trans h (by have := Q.add_le_add_right hε.1 b; rwa [Q.zero_add, Q.add_comm] at this)⟩

theorem R.ofQ_lt {a b : Q} : R.ofQ a < R.ofQ b ↔ a < b := by
  constructor
  · intro ⟨h1, hne⟩
    exact ⟨R.ofQ_le.mp h1, fun heq => hne (congrArg R.ofQ heq)⟩
  · intro ⟨h1, hne⟩
    exact ⟨R.ofQ_le.mpr h1, fun heq => hne (Q.le_antisymm h1 (R.ofQ_le.mp (heq ▸ R.le_refl _)))⟩

theorem R.exists_q_gt (x : R) : ∃ q : Q, x < R.ofQ q := by
  induction x using Quotient.inductionOn with
  | _ f =>
    obtain ⟨B, _, hB⟩ := f.bounded
    refine ⟨B + 1, ?_, ?_⟩
    · intro ε hε
      refine ⟨0, fun n _ => ?_⟩
      show f.seq n ≤ (B + 1) + ε
      have h1 : f.seq n ≤ B := Q.le_trans (Q.le_abs' _) (hB n)
      have h2 : B ≤ (B + 1) + ε := by
        have h1e : (0 : Q) ≤ 1 + ε := by have := Q.add_le_add Q.zero_lt_one.1 hε.1; rwa [Q.add_zero] at this
        have := Q.add_le_add_right h1e B
        rwa [Q.zero_add, Q.add_comm (1 + ε), ← Q.add_assoc] at this
      exact Q.le_trans h1 h2
    · intro heq
      have h1 : R.ofQ (B + 1) ≤ Quotient.mk QCauchy.setoid f := heq ▸ R.le_refl _
      obtain ⟨h2pos, hsum⟩ := Q.half_pos Q.zero_lt_one
      obtain ⟨N, hN⟩ := h1 _ h2pos
      have hn : B + 1 ≤ f.seq N + 1 / (1 + 1) := hN N (Nat.le_refl N)
      have hfn : f.seq N ≤ B := Q.le_trans (Q.le_abs' _) (hB N)
      have hle := Q.le_trans hn (Q.add_le_add_right hfn _)
      have hlt : B + 1 / (1 + 1) < B + 1 := by
        have h0 := Q.add_lt_add_right h2pos (1 / (1 + 1))
        rw [Q.zero_add, hsum] at h0
        have := Q.add_lt_add_right h0 B
        rwa [Q.add_comm _ B, Q.add_comm 1 B] at this
      exact (Q.not_le.mpr hlt) hle

theorem R.exists_nat_gt (x : R) : ∃ n : Nat, x < R.ofNat n := by
  obtain ⟨q, hq⟩ := R.exists_q_gt x
  obtain ⟨n, hn⟩ := Q.exists_nat_gt q
  exact ⟨n, R.lt_trans hq (R.ofQ_lt.mpr hn)⟩

theorem R.ofNat_succ (n : Nat) : R.ofNat (n + 1) = R.ofNat n + 1 := by
  show R.ofQ (Q.ofNat (n + 1)) = R.ofQ (Q.ofNat n) + R.ofQ 1
  rw [← R.ofQ_add]
  apply congrArg R.ofQ
  apply Quotient.sound
  show ((n + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((n : Int) * (1 : Nat) + (1 : Int) * (1 : Nat)) * (1 : Nat)
  omega

theorem R.ofNat_nonneg (n : Nat) : (0 : R) ≤ R.ofNat n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih =>
    rw [R.ofNat_succ]
    have := R.add_le_add ih R.zero_lt_one.1
    rwa [R.add_zero] at this

theorem R.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < R.ofNat n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [R.ofNat_succ]
    have := R.add_lt_add_right R.zero_lt_one (R.ofNat k)
    rw [R.zero_add, R.add_comm 1] at this
    exact R.lt_of_le_of_lt (R.ofNat_nonneg k) this

-- Powers of 2 in Q for bisection
def Q.twoPow : Nat → Q
  | 0 => 1
  | n + 1 => (1 + 1) * Q.twoPow n

theorem Q.twoPow_pos (n : Nat) : 0 < Q.twoPow n := by
  induction n with
  | zero => exact Q.zero_lt_one
  | succ n ih =>
    have h2 : (0 : Q) < 1 + 1 := Q.lt_trans Q.zero_lt_one (by have := Q.add_lt_add_right Q.zero_lt_one 1; rwa [Q.zero_add] at this)
    exact Q.mul_pos h2 ih

theorem Q.twoPow_ge_nat (n : Nat) : Q.ofNat n < Q.twoPow n := by
  induction n with
  | zero => exact Q.zero_lt_one
  | succ n ih =>
    have h1 : Q.ofNat (n + 1) = Q.ofNat n + 1 := by
      apply Quotient.sound
      show ((n + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((n : Int) * (1 : Nat) + (1 : Int) * (1 : Nat)) * (1 : Nat)
      omega
    rw [h1]
    show Q.ofNat n + 1 < (1 + 1) * Q.twoPow n
    rw [Q.add_mul, Q.one_mul]
    have hge1 : (1 : Q) ≤ Q.twoPow n := by
      have h0 : Q.ofNat 0 ≤ Q.ofNat n := by show (0 : Int) * (1 : Nat) ≤ (n : Int) * (1 : Nat); omega
      cases n with
      | zero => exact Q.le_refl 1
      | succ k =>
        have : (1 : Q) ≤ Q.ofNat (k + 1) := by show (1 : Int) * (1 : Nat) ≤ ((k + 1 : Nat) : Int) * (1 : Nat); omega
        exact Q.le_trans this ih.1
    exact Q.lt_of_lt_of_le (Q.add_lt_add_right ih 1) (by rw [Q.add_comm (Q.twoPow n) 1]; exact Q.add_le_add hge1 (Q.le_refl _))

-- Dedekind completeness via bisection on Q
def IsUpperBound (S : R → Prop) (b : R) : Prop := ∀ x : R, S x → x ≤ b

noncomputable def bisect (S : R → Prop) (lo hi : Q) : Nat → Q × Q
  | 0 => (lo, hi)
  | n + 1 =>
    let p := bisect S lo hi n
    let mid := (p.1 + p.2) / (1 + 1)
    by classical exact if IsUpperBound S (R.ofQ mid) then (p.1, mid) else (mid, p.2)

theorem bisect_inv (S : R → Prop) (lo hi : Q) (hle : lo ≤ hi)
    (hlo : ¬IsUpperBound S (R.ofQ lo)) (hhi : IsUpperBound S (R.ofQ hi)) :
    ∀ n : Nat,
      let p := bisect S lo hi n
      p.1 ≤ p.2 ∧ ¬IsUpperBound S (R.ofQ p.1) ∧ IsUpperBound S (R.ofQ p.2) ∧
      (p.2 - p.1) * Q.twoPow n = hi - lo := by
  intro n
  induction n with
  | zero => exact ⟨hle, hlo, hhi, Q.mul_one _⟩
  | succ n ih =>
    obtain ⟨hle_n, hlo_n, hhi_n, hlen_n⟩ := ih
    let p := bisect S lo hi n
    let mid := (p.1 + p.2) / (1 + 1)
    have h2 : (0 : Q) < 1 + 1 := Q.lt_trans Q.zero_lt_one (by have := Q.add_lt_add_right Q.zero_lt_one 1; rwa [Q.zero_add] at this)
    have hhalf1 : mid - p.1 = (p.2 - p.1) / (1 + 1) := by
      have hmul : (mid - p.1) * (1 + 1) = p.2 - p.1 := by
        show ((p.1 + p.2) * Q.inv (1 + 1) + -p.1) * (1 + 1) = p.2 + -p.1
        rw [Q.add_mul, Q.mul_assoc, Q.mul_comm (Q.inv (1 + 1)), Q.mul_inv_cancel h2.2.symm, Q.mul_one,
            Q.neg_mul, Q.mul_add, Q.mul_one, Q.neg_add, Q.add_assoc,
            Q.add_comm p.2 (-p.1 + -p.1), ← Q.add_assoc p.1 (-p.1 + -p.1),
            ← Q.add_assoc p.1 (-p.1), Q.add_neg_cancel, Q.zero_add, Q.add_comm]
      have h2' := congrArg (fun x => x * Q.inv (1 + 1)) hmul
      rw [Q.mul_assoc, Q.mul_inv_cancel h2.2.symm, Q.mul_one] at h2'
      exact h2'
    have hhalf2 : p.2 - mid = (p.2 - p.1) / (1 + 1) := by
      have hmul : (p.2 - mid) * (1 + 1) = p.2 - p.1 := by
        show (p.2 + -((p.1 + p.2) * Q.inv (1 + 1))) * (1 + 1) = p.2 + -p.1
        rw [Q.add_mul, Q.neg_mul, Q.mul_assoc, Q.mul_comm (Q.inv (1 + 1)), Q.mul_inv_cancel h2.2.symm, Q.mul_one,
            Q.mul_add, Q.mul_one, Q.neg_add, Q.add_assoc,
            Q.add_comm (-p.1) (-p.2), ← Q.add_assoc p.2 (-p.2), Q.add_neg_cancel, Q.zero_add]
      have h2' := congrArg (fun x => x * Q.inv (1 + 1)) hmul
      rw [Q.mul_assoc, Q.mul_inv_cancel h2.2.symm, Q.mul_one] at h2'
      exact h2'
    have hnonneg : 0 ≤ (p.2 - p.1) / (1 + 1) := Q.mul_nonneg (Q.sub_nonneg.mpr hle_n) (Q.inv_pos h2).1
    have hscale : ((p.2 - p.1) / (1 + 1)) * Q.twoPow (n + 1) = hi - lo := by
      show ((p.2 - p.1) * Q.inv (1 + 1)) * ((1 + 1) * Q.twoPow n) = hi - lo
      rw [Q.mul_assoc, ← Q.mul_assoc (Q.inv (1 + 1)) (1 + 1), Q.mul_comm (Q.inv (1 + 1)),
          Q.mul_inv_cancel h2.2.symm, Q.one_mul, hlen_n]
    show (let q := bisect S lo hi (n + 1); q.1 ≤ q.2 ∧ ¬IsUpperBound S (R.ofQ q.1) ∧ IsUpperBound S (R.ofQ q.2) ∧ (q.2 - q.1) * Q.twoPow (n + 1) = hi - lo)
    unfold bisect
    dsimp only
    split
    · rename_i hub
      exact ⟨Q.sub_nonneg.mp (hhalf1 ▸ hnonneg), hlo_n, hub, hhalf1 ▸ hscale⟩
    · rename_i hnub
      exact ⟨Q.sub_nonneg.mp (hhalf2 ▸ hnonneg), hnub, hhi_n, hhalf2 ▸ hscale⟩

theorem bisect_mono (S : R → Prop) (lo hi : Q) (hle : lo ≤ hi)
    (hlo : ¬IsUpperBound S (R.ofQ lo)) (hhi : IsUpperBound S (R.ofQ hi)) :
    ∀ m n : Nat, m ≤ n →
      (bisect S lo hi m).1 ≤ (bisect S lo hi n).1 ∧
      (bisect S lo hi n).2 ≤ (bisect S lo hi m).2 := by
  intro m n hmn
  induction hmn with
  | refl => exact ⟨Q.le_refl _, Q.le_refl _⟩
  | @step k _ ih =>
    obtain ⟨h1, h2⟩ := ih
    have hinv := bisect_inv S lo hi hle hlo hhi k
    have h2pos : (0 : Q) < 1 + 1 := Q.lt_trans Q.zero_lt_one (by have := Q.add_lt_add_right Q.zero_lt_one 1; rwa [Q.zero_add] at this)
    have hmid1 : (bisect S lo hi k).1 ≤ ((bisect S lo hi k).1 + (bisect S lo hi k).2) / (1 + 1) := by
      apply Q.sub_nonneg.mp
      have h0 : 0 ≤ ((bisect S lo hi k).2 - (bisect S lo hi k).1) * Q.inv (1 + 1) :=
        Q.mul_nonneg (Q.sub_nonneg.mpr hinv.1) (Q.inv_pos h2pos).1
      have heq : ((bisect S lo hi k).1 + (bisect S lo hi k).2) / (1 + 1) - (bisect S lo hi k).1 =
                 ((bisect S lo hi k).2 - (bisect S lo hi k).1) * Q.inv (1 + 1) := by
        have hm : (((bisect S lo hi k).1 + (bisect S lo hi k).2) / (1 + 1) - (bisect S lo hi k).1) * (1 + 1) =
                  (bisect S lo hi k).2 - (bisect S lo hi k).1 := by
          show (((bisect S lo hi k).1 + (bisect S lo hi k).2) * Q.inv (1 + 1) + -(bisect S lo hi k).1) * (1 + 1) =
               (bisect S lo hi k).2 + -(bisect S lo hi k).1
          rw [Q.add_mul, Q.mul_assoc, Q.mul_comm (Q.inv (1 + 1)), Q.mul_inv_cancel h2pos.2.symm, Q.mul_one,
              Q.neg_mul, Q.mul_add, Q.mul_one, Q.neg_add, Q.add_assoc,
              Q.add_comm (bisect S lo hi k).2, ← Q.add_assoc (bisect S lo hi k).1,
              ← Q.add_assoc (bisect S lo hi k).1, Q.add_neg_cancel, Q.zero_add, Q.add_comm]
        have h' := congrArg (fun x => x * Q.inv (1 + 1)) hm
        rwa [Q.mul_assoc, Q.mul_inv_cancel h2pos.2.symm, Q.mul_one] at h'
      rwa [heq]
    have hmid2 : ((bisect S lo hi k).1 + (bisect S lo hi k).2) / (1 + 1) ≤ (bisect S lo hi k).2 := by
      apply Q.sub_nonneg.mp
      have h0 : 0 ≤ ((bisect S lo hi k).2 - (bisect S lo hi k).1) * Q.inv (1 + 1) :=
        Q.mul_nonneg (Q.sub_nonneg.mpr hinv.1) (Q.inv_pos h2pos).1
      have heq : (bisect S lo hi k).2 - ((bisect S lo hi k).1 + (bisect S lo hi k).2) / (1 + 1) =
                 ((bisect S lo hi k).2 - (bisect S lo hi k).1) * Q.inv (1 + 1) := by
        have hm : ((bisect S lo hi k).2 - ((bisect S lo hi k).1 + (bisect S lo hi k).2) / (1 + 1)) * (1 + 1) =
                  (bisect S lo hi k).2 - (bisect S lo hi k).1 := by
          show ((bisect S lo hi k).2 + -(((bisect S lo hi k).1 + (bisect S lo hi k).2) * Q.inv (1 + 1))) * (1 + 1) =
               (bisect S lo hi k).2 + -(bisect S lo hi k).1
          rw [Q.add_mul, Q.neg_mul, Q.mul_assoc, Q.mul_comm (Q.inv (1 + 1)), Q.mul_inv_cancel h2pos.2.symm, Q.mul_one,
              Q.mul_add, Q.mul_one, Q.neg_add, Q.add_comm (-(bisect S lo hi k).1),
              Q.add_assoc (bisect S lo hi k).2, ← Q.add_assoc (bisect S lo hi k).2 (-(bisect S lo hi k).2),
              Q.add_neg_cancel, Q.zero_add]
        have h' := congrArg (fun x => x * Q.inv (1 + 1)) hm
        rwa [Q.mul_assoc, Q.mul_inv_cancel h2pos.2.symm, Q.mul_one] at h'
      rwa [heq]
    have hstep : (bisect S lo hi k).1 ≤ (bisect S lo hi (k + 1)).1 ∧ (bisect S lo hi (k + 1)).2 ≤ (bisect S lo hi k).2 := by
      classical
      let p := bisect S lo hi k
      have hdef : bisect S lo hi (k + 1) =
          if IsUpperBound S (R.ofQ ((p.1 + p.2) / (1 + 1))) then (p.1, (p.1 + p.2) / (1 + 1))
          else ((p.1 + p.2) / (1 + 1), p.2) := rfl
      rw [hdef]
      by_cases hub : IsUpperBound S (R.ofQ ((p.1 + p.2) / (1 + 1)))
      · simp only [hub, ↓reduceIte]; exact ⟨Q.le_refl _, hmid2⟩
      · simp only [hub, ↓reduceIte]; exact ⟨hmid1, Q.le_refl _⟩
    exact ⟨Q.le_trans h1 hstep.1, Q.le_trans hstep.2 h2⟩

theorem R.exists_sup (S : R → Prop) (hne : ∃ x, S x) (hbdd : ∃ b, IsUpperBound S b) :
    ∃ s : R, IsUpperBound S s ∧ ∀ b : R, IsUpperBound S b → s ≤ b := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨b₀, hb₀⟩ := hbdd
  obtain ⟨qhi, hqhi⟩ := R.exists_q_gt b₀
  obtain ⟨qlo_neg, hqlo_neg⟩ := R.exists_q_gt (-x₀)
  let lo : Q := -qlo_neg
  let hi : Q := qhi
  have hlo_lt_x0 : R.ofQ lo < x₀ := by
    have h1 := R.add_lt_add_right hqlo_neg (x₀ + R.ofQ lo)
    have hofneg : R.ofQ (-qlo_neg) = -(R.ofQ qlo_neg) := by
      have h0 : R.ofQ qlo_neg + R.ofQ (-qlo_neg) = 0 := by
        rw [← R.ofQ_add, Q.add_neg_cancel]; rfl
      have h2 := congrArg (fun x => -(R.ofQ qlo_neg) + x) h0
      rw [← R.add_assoc, R.add_comm (-(R.ofQ qlo_neg)), R.add_neg_cancel, R.zero_add, R.add_zero] at h2
      exact h2
    have e1 : -x₀ + (x₀ + R.ofQ lo) = R.ofQ lo := by
      rw [← R.add_assoc, R.add_comm (-x₀) x₀, R.add_neg_cancel, R.zero_add]
    have e2 : R.ofQ qlo_neg + (x₀ + R.ofQ lo) = x₀ := by
      show R.ofQ qlo_neg + (x₀ + R.ofQ (-qlo_neg)) = x₀
      rw [hofneg, R.add_comm x₀, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [e1, e2] at h1
  have hlo_not_ub : ¬IsUpperBound S (R.ofQ lo) := fun hub => (R.not_le.mpr hlo_lt_x0) (hub x₀ hx₀)
  have hhi_ub : IsUpperBound S (R.ofQ hi) := fun x hx => R.le_trans (hb₀ x hx) hqhi.1
  have hle : lo ≤ hi := R.ofQ_le.mp (R.le_trans hlo_lt_x0.1 (hhi_ub x₀ hx₀))
  have hlo_cauchy : IsQCauchy (fun n => (bisect S lo hi n).1) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Q.exists_nat_gt ((hi - lo) / ε)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hinvN := bisect_inv S lo hi hle hlo_not_ub hhi_ub N
    have hmono_m := bisect_mono S lo hi hle hlo_not_ub hhi_ub N m hm
    have hmono_n := bisect_mono S lo hi hle hlo_not_ub hhi_ub N n hn
    have hinv_m := bisect_inv S lo hi hle hlo_not_ub hhi_ub m
    have hinv_n := bisect_inv S lo hi hle hlo_not_ub hhi_ub n
    have hbm1 : (bisect S lo hi N).1 ≤ (bisect S lo hi m).1 := hmono_m.1
    have hbm2 : (bisect S lo hi m).1 ≤ (bisect S lo hi N).2 := Q.le_trans hinv_m.1 hmono_m.2
    have hbn1 : (bisect S lo hi N).1 ≤ (bisect S lo hi n).1 := hmono_n.1
    have hbn2 : (bisect S lo hi n).1 ≤ (bisect S lo hi N).2 := Q.le_trans hinv_n.1 hmono_n.2
    have hdiff_le : Q.abs' ((bisect S lo hi m).1 - (bisect S lo hi n).1) ≤ (bisect S lo hi N).2 - (bisect S lo hi N).1 := by
      apply Q.abs'_le.mpr
      constructor
      · have h1 := Q.add_le_add hbm1 (by
          have := Q.add_le_add_right hbn2 (-(bisect S lo hi n).1 + -(bisect S lo hi N).2)
          have e1 : (bisect S lo hi n).1 + (-(bisect S lo hi n).1 + -(bisect S lo hi N).2) = -(bisect S lo hi N).2 := by
            rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
          have e2 : (bisect S lo hi N).2 + (-(bisect S lo hi n).1 + -(bisect S lo hi N).2) = -(bisect S lo hi n).1 := by
            rw [Q.add_comm (-(bisect S lo hi n).1), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
          rwa [e1, e2] at this)
        have e3 : -((bisect S lo hi N).2 - (bisect S lo hi N).1) = (bisect S lo hi N).1 + -(bisect S lo hi N).2 := by
          show -((bisect S lo hi N).2 + -(bisect S lo hi N).1) = _
          rw [Q.neg_add, Q.neg_neg, Q.add_comm]
        rwa [e3]
      · have h1 := Q.add_le_add hbm2 (by
          have := Q.add_le_add_right hbn1 (-(bisect S lo hi N).1 + -(bisect S lo hi n).1)
          have e1 : (bisect S lo hi N).1 + (-(bisect S lo hi N).1 + -(bisect S lo hi n).1) = -(bisect S lo hi n).1 := by
            rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
          have e2 : (bisect S lo hi n).1 + (-(bisect S lo hi N).1 + -(bisect S lo hi n).1) = -(bisect S lo hi N).1 := by
            rw [Q.add_comm (-(bisect S lo hi N).1), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
          rwa [e1, e2] at this)
        exact h1
    have hlen_lt : (bisect S lo hi N).2 - (bisect S lo hi N).1 < ε := by
      have h2N := Q.twoPow_pos N
      have hgt : (hi - lo) / ε < Q.twoPow N := Q.lt_trans hN (Q.twoPow_ge_nat N)
      have hmul : (hi - lo) < Q.twoPow N * ε := by
        have h1 := Q.mul_pos (Q.sub_pos.mpr hgt) hε
        have e : (Q.twoPow N - (hi - lo) / ε) * ε = Q.twoPow N * ε - (hi - lo) := by
          show (Q.twoPow N + -((hi - lo) * Q.inv ε)) * ε = Q.twoPow N * ε + -(hi - lo)
          rw [Q.add_mul, Q.neg_mul, Q.mul_assoc, Q.mul_comm (Q.inv ε) ε, Q.mul_inv_cancel hε.2.symm, Q.mul_one]
        rw [e] at h1; exact Q.sub_pos.mp h1
      rw [← hinvN.2.2.2] at hmul
      have h1 := Q.mul_pos (Q.sub_pos.mpr hmul) (Q.inv_pos h2N)
      have e : (Q.twoPow N * ε - ((bisect S lo hi N).2 - (bisect S lo hi N).1) * Q.twoPow N) * Q.inv (Q.twoPow N) =
               ε - ((bisect S lo hi N).2 - (bisect S lo hi N).1) := by
        show (Q.twoPow N * ε + -(((bisect S lo hi N).2 - (bisect S lo hi N).1) * Q.twoPow N)) * Q.inv (Q.twoPow N) = _
        rw [Q.add_mul, Q.neg_mul, Q.mul_comm (Q.twoPow N) ε, Q.mul_assoc ε, Q.mul_inv_cancel h2N.2.symm, Q.mul_one,
            Q.mul_assoc _ (Q.twoPow N), Q.mul_inv_cancel h2N.2.symm, Q.mul_one]
        rfl
      rw [e] at h1; exact Q.sub_pos.mp h1
    exact Q.lt_of_le_of_lt hdiff_le hlen_lt
  let s : R := Quotient.mk QCauchy.setoid ⟨fun n => (bisect S lo hi n).1, hlo_cauchy⟩
  have hs_le_hi : ∀ n : Nat, s ≤ R.ofQ (bisect S lo hi n).2 := by
    intro n ε hε
    refine ⟨n, fun k hk => ?_⟩
    have h1 := Q.le_trans (bisect_inv S lo hi hle hlo_not_ub hhi_ub k).1 (bisect_mono S lo hi hle hlo_not_ub hhi_ub n k hk).2
    exact Q.le_trans h1 (by have := Q.add_le_add_right hε.1 (bisect S lo hi n).2; rwa [Q.zero_add, Q.add_comm] at this)
  have hlo_le_s : ∀ n : Nat, R.ofQ (bisect S lo hi n).1 ≤ s := by
    intro n ε hε
    refine ⟨n, fun k hk => ?_⟩
    have h1 := (bisect_mono S lo hi hle hlo_not_ub hhi_ub n k hk).1
    exact Q.le_trans h1 (by have := Q.add_le_add_right hε.1 (bisect S lo hi k).1; rwa [Q.zero_add, Q.add_comm] at this)
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    apply R.le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨qε, hqε⟩ := R.exists_q_gt (R.inv ε)
    have hqε_pos : 0 < qε := R.ofQ_lt.mp (R.lt_trans (R.inv_pos hε) hqε)
    obtain ⟨N, hN⟩ := Q.exists_nat_gt ((hi - lo) * qε)
    have hinvN := bisect_inv S lo hi hle hlo_not_ub hhi_ub N
    have hx_le : x ≤ R.ofQ (bisect S lo hi N).2 := hinvN.2.2.1 x hx
    have hlen_lt : (bisect S lo hi N).2 - (bisect S lo hi N).1 < Q.inv qε := by
      have h2N := Q.twoPow_pos N
      have hgt : (hi - lo) * qε < Q.twoPow N := Q.lt_trans hN (Q.twoPow_ge_nat N)
      have h1 := Q.mul_pos (Q.sub_pos.mpr hgt) (Q.inv_pos (Q.mul_pos hqε_pos h2N))
      rw [← hinvN.2.2.2] at h1
      have hmul_inv : Q.inv (qε * Q.twoPow N) = Q.inv qε * Q.inv (Q.twoPow N) := by
        have hp : (qε * Q.twoPow N) * (Q.inv qε * Q.inv (Q.twoPow N)) = 1 := by
          calc (qε * Q.twoPow N) * (Q.inv qε * Q.inv (Q.twoPow N))
              = (qε * Q.inv qε) * (Q.twoPow N * Q.inv (Q.twoPow N)) := by
                rw [Q.mul_assoc, ← Q.mul_assoc (Q.twoPow N), Q.mul_comm (Q.twoPow N) (Q.inv qε), Q.mul_assoc (Q.inv qε), ← Q.mul_assoc]
            _ = 1 * 1 := by rw [Q.mul_inv_cancel hqε_pos.2.symm, Q.mul_inv_cancel h2N.2.symm]
            _ = 1 := Q.one_mul 1
        have h2 := congrArg (fun z => Q.inv (qε * Q.twoPow N) * z) hp
        rw [← Q.mul_assoc, Q.mul_comm (Q.inv (qε * Q.twoPow N)), Q.mul_inv_cancel (Q.mul_pos hqε_pos h2N).2.symm, Q.one_mul, Q.mul_one] at h2
        exact h2.symm
      rw [hmul_inv] at h1
      have e : (Q.twoPow N - ((bisect S lo hi N).2 - (bisect S lo hi N).1) * Q.twoPow N * qε) * (Q.inv qε * Q.inv (Q.twoPow N)) =
               Q.inv qε - ((bisect S lo hi N).2 - (bisect S lo hi N).1) := by
        show (Q.twoPow N + -(((bisect S lo hi N).2 - (bisect S lo hi N).1) * Q.twoPow N * qε)) * (Q.inv qε * Q.inv (Q.twoPow N)) = _
        rw [Q.add_mul, Q.neg_mul]
        have t1 : Q.twoPow N * (Q.inv qε * Q.inv (Q.twoPow N)) = Q.inv qε := by
          rw [Q.mul_comm (Q.inv qε), ← Q.mul_assoc, Q.mul_inv_cancel h2N.2.symm, Q.one_mul]
        have t2 : (((bisect S lo hi N).2 - (bisect S lo hi N).1) * Q.twoPow N * qε) * (Q.inv qε * Q.inv (Q.twoPow N)) =
                  (bisect S lo hi N).2 - (bisect S lo hi N).1 := by
          rw [Q.mul_assoc (((bisect S lo hi N).2 - (bisect S lo hi N).1) * Q.twoPow N), ← Q.mul_assoc qε (Q.inv qε),
              Q.mul_inv_cancel hqε_pos.2.symm, Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel h2N.2.symm, Q.mul_one]
        rw [t1, t2]; rfl
      rw [e] at h1; exact Q.sub_pos.mp h1
    have hqε_inv_lt : R.ofQ (Q.inv qε) < ε := by
      have h1 : R.ofQ (Q.inv qε) * R.ofQ qε = 1 := by
        rw [← R.ofQ_mul, Q.mul_comm, Q.mul_inv_cancel hqε_pos.2.symm]; rfl
      have h2 := R.mul_lt_mul_of_pos_left hqε hε
      rw [R.mul_inv_cancel hε.2.symm] at h2
      have h3 := R.mul_lt_mul_of_pos_left h2 (R.ofQ_lt.mpr (Q.inv_pos hqε_pos))
      rw [R.mul_one, R.mul_comm ε, ← R.mul_assoc, h1, R.one_mul] at h3
      exact h3
    have hhi_le_lo_eps : R.ofQ (bisect S lo hi N).2 ≤ R.ofQ (bisect S lo hi N).1 + ε := by
      have h1 : (bisect S lo hi N).2 ≤ (bisect S lo hi N).1 + Q.inv qε := by
        have h2 := Q.add_le_add_right hlen_lt.1 (bisect S lo hi N).1
        have e : (bisect S lo hi N).2 - (bisect S lo hi N).1 + (bisect S lo hi N).1 = (bisect S lo hi N).2 := by
          show (bisect S lo hi N).2 + -(bisect S lo hi N).1 + (bisect S lo hi N).1 = _
          rw [Q.add_assoc, Q.add_comm (-(bisect S lo hi N).1), Q.add_neg_cancel, Q.add_zero]
        rw [e, Q.add_comm] at h2; exact h2
      have h2 := R.ofQ_le.mpr h1
      rw [R.ofQ_add] at h2
      exact R.le_trans h2 (R.add_le_add (R.le_refl _) hqε_inv_lt.1)
    exact R.le_trans hx_le (R.le_trans hhi_le_lo_eps (R.add_le_add_right (hlo_le_s N) ε))
  · intro b hb
    apply R.le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨qε, hqε⟩ := R.exists_q_gt (R.inv ε)
    have hqε_pos : 0 < qε := R.ofQ_lt.mp (R.lt_trans (R.inv_pos hε) hqε)
    obtain ⟨N, hN⟩ := Q.exists_nat_gt ((hi - lo) * qε)
    have hinvN := bisect_inv S lo hi hle hlo_not_ub hhi_ub N
    have hlo_le_b : R.ofQ (bisect S lo hi N).1 ≤ b := by
      apply Classical.byContradiction
      intro hnot
      have hlt := R.not_le.mp hnot
      exact hinvN.2.1 (fun x hx => R.le_trans (hb x hx) hlt.1)
    have hlen_lt : (bisect S lo hi N).2 - (bisect S lo hi N).1 < Q.inv qε := by
      have h2N := Q.twoPow_pos N
      have hgt : (hi - lo) * qε < Q.twoPow N := Q.lt_trans hN (Q.twoPow_ge_nat N)
      have h1 := Q.mul_pos (Q.sub_pos.mpr hgt) (Q.inv_pos (Q.mul_pos hqε_pos h2N))
      rw [← hinvN.2.2.2] at h1
      have hmul_inv : Q.inv (qε * Q.twoPow N) = Q.inv qε * Q.inv (Q.twoPow N) := by
        have hp : (qε * Q.twoPow N) * (Q.inv qε * Q.inv (Q.twoPow N)) = 1 := by
          calc (qε * Q.twoPow N) * (Q.inv qε * Q.inv (Q.twoPow N))
              = (qε * Q.inv qε) * (Q.twoPow N * Q.inv (Q.twoPow N)) := by
                rw [Q.mul_assoc, ← Q.mul_assoc (Q.twoPow N), Q.mul_comm (Q.twoPow N) (Q.inv qε), Q.mul_assoc (Q.inv qε), ← Q.mul_assoc]
            _ = 1 * 1 := by rw [Q.mul_inv_cancel hqε_pos.2.symm, Q.mul_inv_cancel h2N.2.symm]
            _ = 1 := Q.one_mul 1
        have h2 := congrArg (fun z => Q.inv (qε * Q.twoPow N) * z) hp
        rw [← Q.mul_assoc, Q.mul_comm (Q.inv (qε * Q.twoPow N)), Q.mul_inv_cancel (Q.mul_pos hqε_pos h2N).2.symm, Q.one_mul, Q.mul_one] at h2
        exact h2.symm
      rw [hmul_inv] at h1
      have e : (Q.twoPow N - ((bisect S lo hi N).2 - (bisect S lo hi N).1) * Q.twoPow N * qε) * (Q.inv qε * Q.inv (Q.twoPow N)) =
               Q.inv qε - ((bisect S lo hi N).2 - (bisect S lo hi N).1) := by
        show (Q.twoPow N + -(((bisect S lo hi N).2 - (bisect S lo hi N).1) * Q.twoPow N * qε)) * (Q.inv qε * Q.inv (Q.twoPow N)) = _
        rw [Q.add_mul, Q.neg_mul]
        have t1 : Q.twoPow N * (Q.inv qε * Q.inv (Q.twoPow N)) = Q.inv qε := by
          rw [Q.mul_comm (Q.inv qε), ← Q.mul_assoc, Q.mul_inv_cancel h2N.2.symm, Q.one_mul]
        have t2 : (((bisect S lo hi N).2 - (bisect S lo hi N).1) * Q.twoPow N * qε) * (Q.inv qε * Q.inv (Q.twoPow N)) =
                  (bisect S lo hi N).2 - (bisect S lo hi N).1 := by
          rw [Q.mul_assoc (((bisect S lo hi N).2 - (bisect S lo hi N).1) * Q.twoPow N), ← Q.mul_assoc qε (Q.inv qε),
              Q.mul_inv_cancel hqε_pos.2.symm, Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel h2N.2.symm, Q.mul_one]
        rw [t1, t2]; rfl
      rw [e] at h1; exact Q.sub_pos.mp h1
    have hqε_inv_lt : R.ofQ (Q.inv qε) < ε := by
      have h1 : R.ofQ (Q.inv qε) * R.ofQ qε = 1 := by
        rw [← R.ofQ_mul, Q.mul_comm, Q.mul_inv_cancel hqε_pos.2.symm]; rfl
      have h2 := R.mul_lt_mul_of_pos_left hqε hε
      rw [R.mul_inv_cancel hε.2.symm] at h2
      have h3 := R.mul_lt_mul_of_pos_left h2 (R.ofQ_lt.mpr (Q.inv_pos hqε_pos))
      rw [R.mul_one, R.mul_comm ε, ← R.mul_assoc, h1, R.one_mul] at h3
      exact h3
    have hhi_le_lo_eps : R.ofQ (bisect S lo hi N).2 ≤ R.ofQ (bisect S lo hi N).1 + ε := by
      have h1 : (bisect S lo hi N).2 ≤ (bisect S lo hi N).1 + Q.inv qε := by
        have h2 := Q.add_le_add_right hlen_lt.1 (bisect S lo hi N).1
        have e : (bisect S lo hi N).2 - (bisect S lo hi N).1 + (bisect S lo hi N).1 = (bisect S lo hi N).2 := by
          show (bisect S lo hi N).2 + -(bisect S lo hi N).1 + (bisect S lo hi N).1 = _
          rw [Q.add_assoc, Q.add_comm (-(bisect S lo hi N).1), Q.add_neg_cancel, Q.add_zero]
        rw [e, Q.add_comm] at h2; exact h2
      have h2 := R.ofQ_le.mpr h1
      rw [R.ofQ_add] at h2
      exact R.le_trans h2 (R.add_le_add (R.le_refl _) hqε_inv_lt.1)
    exact R.le_trans (hs_le_hi N) (R.le_trans hhi_le_lo_eps (R.add_le_add_right hlo_le_b ε))

noncomputable def R.sSup (S : R → Prop) : R := by
  classical
  exact if h : (∃ x, S x) ∧ (∃ b, IsUpperBound S b) then
    Classical.choose (R.exists_sup S h.1 h.2)
  else 0

theorem R.le_sSup {S : R → Prop} {x : R} (hx : S x) (hbdd : ∃ b, IsUpperBound S b) :
    x ≤ R.sSup S := by
  unfold R.sSup
  have h : (∃ x, S x) ∧ (∃ b, IsUpperBound S b) := ⟨⟨x, hx⟩, hbdd⟩
  simp only [h, ↓reduceDIte]
  exact (Classical.choose_spec (R.exists_sup S h.1 h.2)).1 x hx

theorem R.sSup_le {S : R → Prop} {b : R} (hne : ∃ x, S x) (hb : IsUpperBound S b) :
    R.sSup S ≤ b := by
  unfold R.sSup
  have h : (∃ x, S x) ∧ (∃ b, IsUpperBound S b) := ⟨hne, ⟨b, hb⟩⟩
  simp only [h, ↓reduceDIte]
  exact (Classical.choose_spec (R.exists_sup S h.1 h.2)).2 b hb

end KimZhengProblem2

namespace KimZhengProblem2

-- ============================================================================
-- SECTION 2: Finite Sums, Series, exp, log, rpow, Young, Holder, Minkowski
-- ============================================================================

def finSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_zero (f : Nat → R) : finSum f 0 = 0 := rfl
theorem finSum_succ (f : Nat → R) (n : Nat) : finSum f (n + 1) = finSum f n + f n := rfl

theorem finSum_add (f g : Nat → R) (n : Nat) :
    finSum (fun i => f i + g i) n = finSum f n + finSum g n := by
  induction n with
  | zero => exact (R.add_zero 0).symm
  | succ n ih =>
    simp only [finSum_succ, ih]
    rw [R.add_assoc, ← R.add_assoc (finSum g n), R.add_comm (finSum g n) (f n),
        R.add_assoc (f n), ← R.add_assoc]

theorem finSum_sub (f g : Nat → R) (n : Nat) :
    finSum (fun i => f i - g i) n = finSum f n - finSum g n := by
  induction n with
  | zero =>
    show (0 : R) = 0 + -(0 : R)
    have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
    rw [h0, R.add_zero]
  | succ n ih =>
    simp only [finSum_succ, ih]
    show (finSum f n + -(finSum g n)) + (f n + -(g n)) = (finSum f n + f n) + -(finSum g n + g n)
    rw [R.neg_add, R.add_assoc, ← R.add_assoc (-(finSum g n)), R.add_comm (-(finSum g n)) (f n),
        R.add_assoc (f n), ← R.add_assoc]

theorem finSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    finSum (fun i => c * f i) n = c * finSum f n := by
  induction n with
  | zero => exact (R.mul_zero c).symm
  | succ n ih => simp only [finSum_succ, ih, R.mul_add]

theorem finSum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    finSum (fun i => f i * c) n = finSum f n * c := by
  induction n with
  | zero => exact (R.zero_mul c).symm
  | succ n ih => simp only [finSum_succ, ih, R.add_mul]

theorem finSum_le {f g : Nat → R} (n : Nat) (h : ∀ i < n, f i ≤ g i) :
    finSum f n ≤ finSum g n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih =>
    simp only [finSum_succ]
    exact R.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem finSum_nonneg {f : Nat → R} (n : Nat) (h : ∀ i < n, 0 ≤ f i) :
    0 ≤ finSum f n := by
  have h0 : ∀ m, finSum (fun _ => (0 : R)) m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => simp only [finSum_succ, ih, R.add_zero]
  rw [← h0 n]
  exact finSum_le n h

theorem finSum_mono {f : Nat → R} (hf : ∀ i, 0 ≤ f i) {m n : Nat} (hmn : m ≤ n) :
    finSum f m ≤ finSum f n := by
  induction hmn with
  | refl => exact R.le_refl _
  | @step k _ ih =>
    rw [finSum_succ]
    exact R.le_trans ih (by have := R.add_le_add_right (hf k) (finSum f k); rwa [R.zero_add, R.add_comm] at this)

theorem finSum_abs_le (f : Nat → R) (n : Nat) :
    R.abs (finSum f n) ≤ finSum (fun i => R.abs (f i)) n := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, R.abs_zero]; exact R.le_refl 0
  | succ n ih =>
    simp only [finSum_succ]
    exact R.le_trans (R.abs_add _ _) (R.add_le_add ih (R.le_refl _))

theorem finSum_const (c : R) (n : Nat) : finSum (fun _ => c) n = R.ofNat n * c := by
  induction n with
  | zero => exact (R.zero_mul c).symm
  | succ n ih => rw [finSum_succ, ih, R.ofNat_succ, R.add_mul, R.one_mul]

theorem finSum_eq_of_eq {f g : Nat → R} (n : Nat) (h : ∀ i < n, f i = g i) :
    finSum f n = finSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ, ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

-- Convergence of real sequences
def RTendsto (a : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs (a n - L) < ε

def RHasSum (f : Nat → R) (S : R) : Prop :=
  RTendsto (finSum f) S

theorem RTendsto_unique {a : Nat → R} {L1 L2 : R} (h1 : RTendsto a L1) (h2 : RTendsto a L2) :
    L1 = L2 := by
  have hle : R.abs (L1 - L2) ≤ 0 := by
    apply R.le_of_forall_pos_le_add
    intro ε hε
    rw [R.zero_add]
    have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
    have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
    obtain ⟨N1, hN1⟩ := h1 _ hε2
    obtain ⟨N2, hN2⟩ := h2 _ hε2
    let n := Nat.max N1 N2
    have e : L1 - L2 = -(a n - L1) + (a n - L2) := by
      show L1 + -L2 = -(a n + -L1) + (a n + -L2)
      rw [R.neg_add, R.neg_neg, R.add_comm (-(a n)) L1, R.add_assoc, ← R.add_assoc (-(a n)),
          R.add_comm (-(a n)) (a n), R.add_neg_cancel, R.zero_add]
    rw [e]
    have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
      show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
      rw [← R.mul_add]
      have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
      rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
    have hlt := R.add_lt_add (hN1 n (Nat.le_max_left _ _)) (hN2 n (Nat.le_max_right _ _))
    rw [hsum] at hlt
    exact R.le_trans (R.abs_add _ _) (by rw [R.abs_neg]; exact hlt.1)
  have h0 : R.abs (L1 - L2) = 0 := R.le_antisymm hle (R.abs_nonneg _)
  have hsub := R.abs_eq_zero.mp h0
  have h3 := congrArg (fun x => x + L2) hsub
  rw [R.zero_add] at h3
  have e : L1 - L2 + L2 = L1 := by
    show L1 + -L2 + L2 = L1; rw [R.add_assoc, R.add_comm (-L2) L2, R.add_neg_cancel, R.add_zero]
  rwa [e] at h3

theorem RTendsto_add {a b : Nat → R} {L1 L2 : R} (h1 : RTendsto a L1) (h2 : RTendsto b L2) :
    RTendsto (fun n => a n + b n) (L1 + L2) := by
  intro ε hε
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
  obtain ⟨N1, hN1⟩ := h1 _ hε2
  obtain ⟨N2, hN2⟩ := h2 _ hε2
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have e : (a n + b n) - (L1 + L2) = (a n - L1) + (b n - L2) := by
    show (a n + b n) + -(L1 + L2) = (a n + -L1) + (b n + -L2)
    rw [R.neg_add, R.add_assoc, ← R.add_assoc (b n), R.add_comm (b n) (-L1), R.add_assoc (-L1), ← R.add_assoc]
  rw [e]
  have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
    show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
    rw [← R.mul_add]
    have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
    rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
  have hlt := R.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                           (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [hsum] at hlt
  exact R.lt_of_le_of_lt (R.abs_add _ _) hlt

theorem RTendsto_sub {a b : Nat → R} {L1 L2 : R} (h1 : RTendsto a L1) (h2 : RTendsto b L2) :
    RTendsto (fun n => a n - b n) (L1 - L2) := by
  have hneg : RTendsto (fun n => -(b n)) (-L2) := by
    intro ε hε
    obtain ⟨N, hN⟩ := h2 ε hε
    refine ⟨N, fun n hn => ?_⟩
    have e : -(b n) - (-L2) = -(b n - L2) := by
      show -(b n) + -(-L2) = -(b n + -L2); rw [R.neg_add]
    rw [e, R.abs_neg]
    exact hN n hn
  exact RTendsto_add h1 hneg

theorem RTendsto_mul_const {a : Nat → R} {L : R} (c : R) (h : RTendsto a L) :
    RTendsto (fun n => c * a n) (c * L) := by
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨0, fun n _ => ?_⟩
    dsimp only
    rw [hc, R.zero_mul, R.zero_mul, R.sub_self, R.abs_zero]; exact hε
  · have hcpos : 0 < R.abs c := ⟨R.abs_nonneg c, fun h0 => hc (R.abs_eq_zero.mp h0.symm)⟩
    obtain ⟨N, hN⟩ := h (ε / R.abs c) (R.div_pos hε hcpos)
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    have e : c * a n - c * L = c * (a n - L) := by
      show c * a n + -(c * L) = c * (a n + -L); rw [R.mul_add, R.mul_neg]
    rw [e, R.abs_mul]
    have hlt := R.mul_lt_mul_of_pos_left (hN n hn) hcpos
    rw [R.mul_comm (R.abs c) (ε / R.abs c), R.div_mul_cancel hcpos.2.symm] at hlt
    exact hlt

theorem RTendsto_le {a b : Nat → R} {L1 L2 : R} (h1 : RTendsto a L1) (h2 : RTendsto b L2)
    (hle : ∀ n, a n ≤ b n) : L1 ≤ L2 := by
  apply R.le_of_forall_pos_le_add
  intro ε hε
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
  obtain ⟨N1, hN1⟩ := h1 _ hε2
  obtain ⟨N2, hN2⟩ := h2 _ hε2
  let n := Nat.max N1 N2
  have d1 := (R.abs_le.mp (hN1 n (Nat.le_max_left _ _)).1).1
  have d2 := (R.abs_le.mp (hN2 n (Nat.le_max_right _ _)).1).2
  have hL1 : L1 ≤ a n + ε / (1 + 1) := by
    have h := R.add_le_add_right d1 (L1 + ε / (1 + 1))
    have e1 : -(ε / (1 + 1)) + (L1 + ε / (1 + 1)) = L1 := by
      rw [R.add_comm L1, ← R.add_assoc, R.add_comm (-(ε / (1 + 1))), R.add_neg_cancel, R.zero_add]
    have e2 : (a n - L1) + (L1 + ε / (1 + 1)) = a n + ε / (1 + 1) := by
      show (a n + -L1) + (L1 + ε / (1 + 1)) = _
      rw [← R.add_assoc, R.add_assoc (a n), R.add_comm (-L1) L1, R.add_neg_cancel, R.add_zero]
    rwa [e1, e2] at h
  have hbn : b n ≤ L2 + ε / (1 + 1) := by
    have h := R.add_le_add_right d2 L2
    have e1 : b n - L2 + L2 = b n := by
      show b n + -L2 + L2 = b n; rw [R.add_assoc, R.add_comm (-L2) L2, R.add_neg_cancel, R.add_zero]
    rwa [e1, R.add_comm] at h
  have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
    show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
    rw [← R.mul_add]
    have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
    rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
  have h3 := R.le_trans hL1 (R.add_le_add_right (R.le_trans (hle n) hbn) _)
  rwa [R.add_assoc, hsum] at h3

theorem R.monotone_converges {a : Nat → R} (hmono : ∀ m n, m ≤ n → a m ≤ a n)
    {B : R} (hbdd : ∀ n, a n ≤ B) :
    RTendsto a (R.sSup (fun x => ∃ n, x = a n)) := by
  let S : R → Prop := fun x => ∃ n, x = a n
  let L := R.sSup S
  have hbddS : ∃ b, IsUpperBound S b := ⟨B, fun x ⟨n, hn⟩ => hn ▸ hbdd n⟩
  have hleL : ∀ n, a n ≤ L := fun n => R.le_sSup ⟨n, rfl⟩ hbddS
  intro ε hε
  have hnot_ub : ¬IsUpperBound S (L - ε) := by
    intro hub
    have hLle := R.sSup_le ⟨a 0, 0, rfl⟩ hub
    have hlt : L - ε < L := by
      have := R.add_lt_add_right hε (L - ε)
      rw [R.zero_add] at this
      have e : ε + (L - ε) = L := by
        show ε + (L + -ε) = L; rw [R.add_comm L (-ε), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rwa [e] at this
    exact (R.not_le.mpr hlt) hLle
  have hex : ∃ N, L - ε < a N := by
    apply Classical.byContradiction
    intro hall
    apply hnot_ub
    intro x ⟨n, hn⟩
    rw [hn]
    exact Classical.byContradiction fun hlt => hall ⟨n, R.not_le.mp hlt⟩
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, fun n hn => ?_⟩
  have h1 : a n ≤ L := hleL n
  have h2 : L - ε < a n := R.lt_of_lt_of_le hN (hmono N n hn)
  have hsub_nonpos : a n - L ≤ 0 := by
    have := R.add_le_add_right h1 (-L); rwa [R.add_neg_cancel] at this
  rw [R.abs_of_nonpos hsub_nonpos]
  have e : -(a n - L) = L - a n := by
    show -(a n + -L) = L + -(a n); rw [R.neg_add, R.neg_neg, R.add_comm]
  rw [e]
  have h3 := R.add_lt_add_right h2 (ε + -(a n))
  have e1 : L - ε + (ε + -(a n)) = L - a n := by
    show (L + -ε) + (ε + -(a n)) = L + -(a n)
    rw [R.add_assoc L, ← R.add_assoc (-ε) ε, R.add_comm (-ε) ε, R.add_neg_cancel, R.zero_add]
  have e2 : a n + (ε + -(a n)) = ε := by
    rw [R.add_comm ε, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rwa [e1, e2] at h3

theorem R.nonneg_summable_converges {f : Nat → R} (hf : ∀ n, 0 ≤ f n) {B : R}
    (hbdd : ∀ N, finSum f N ≤ B) :
    ∃ S : R, RHasSum f S ∧ (∀ N, finSum f N ≤ S) ∧ S ≤ B := by
  let S := R.sSup (fun x => ∃ N, x = finSum f N)
  refine ⟨S, R.monotone_converges (fun m n h => finSum_mono hf h) hbdd, ?_, ?_⟩
  · intro N; exact R.le_sSup ⟨N, rfl⟩ ⟨B, fun x ⟨k, hk⟩ => hk ▸ hbdd k⟩
  · exact R.sSup_le ⟨0, 0, rfl⟩ (fun x ⟨k, hk⟩ => hk ▸ hbdd k)

theorem R.abs_summable_converges {f : Nat → R} {B : R}
    (hbdd : ∀ N, finSum (fun n => R.abs (f n)) N ≤ B) :
    ∃ S : R, RHasSum f S ∧ R.abs S ≤ B := by
  let fp : Nat → R := fun n => R.max (f n) 0
  let fm : Nat → R := fun n => R.max (-(f n)) 0
  have hfp_nonneg : ∀ n, 0 ≤ fp n := fun n => R.le_max_right _ _
  have hfm_nonneg : ∀ n, 0 ≤ fm n := fun n => R.le_max_right _ _
  have hfp_le : ∀ n, fp n ≤ R.abs (f n) := fun n => R.max_le (R.le_abs _) (R.abs_nonneg _)
  have hfm_le : ∀ n, fm n ≤ R.abs (f n) := fun n => R.max_le (R.neg_le_abs _) (R.abs_nonneg _)
  have hdiff : ∀ n, f n = fp n - fm n := by
    intro n
    cases R.le_total 0 (f n) with
    | inl h =>
      have h1 : fp n = f n := by
        unfold fp R.max
        by_cases h0 : f n ≤ 0
        · have heq := R.le_antisymm h0 h; simp [h0, heq]
        · simp [h0]
      have hneg : -(f n) ≤ 0 := by have := R.add_le_add_right h (-(f n)); rwa [R.zero_add, R.add_neg_cancel] at this
      have h2 : fm n = 0 := by unfold fm R.max; simp [hneg]
      rw [h1, h2]
      show f n = f n + -(0 : R)
      have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
      rw [h0, R.add_zero]
    | inr h =>
      have h1 : fp n = 0 := by unfold fp R.max; simp [h]
      have hneg : 0 ≤ -(f n) := by have := R.sub_nonneg.mpr h; rwa [show (0 : R) - f n = -(f n) from R.zero_add _] at this
      have h2 : fm n = -(f n) := by
        unfold fm R.max
        by_cases h0 : -(f n) ≤ 0
        · have heq := R.le_antisymm h0 hneg; simp [h0, heq]
        · simp [h0]
      rw [h1, h2]
      show f n = 0 + -(-(f n))
      rw [R.zero_add, R.neg_neg]
  obtain ⟨Sp, hSp, _, _⟩ := R.nonneg_summable_converges hfp_nonneg
    (fun N => R.le_trans (finSum_le N fun i _ => hfp_le i) (hbdd N))
  obtain ⟨Sm, hSm, _, _⟩ := R.nonneg_summable_converges hfm_nonneg
    (fun N => R.le_trans (finSum_le N fun i _ => hfm_le i) (hbdd N))
  refine ⟨Sp - Sm, ?_, ?_⟩
  · have hsub := RTendsto_sub hSp hSm
    have heq : (fun N => finSum fp N - finSum fm N) = finSum f := by
      funext N
      rw [← finSum_sub]
      exact finSum_eq_of_eq N fun i _ => (hdiff i).symm
    rwa [heq] at hsub
  · have hsum : RHasSum f (Sp - Sm) := by
      have hsub := RTendsto_sub hSp hSm
      have heq : (fun N => finSum fp N - finSum fm N) = finSum f := by
        funext N; rw [← finSum_sub]; exact finSum_eq_of_eq N fun i _ => (hdiff i).symm
      rwa [heq] at hsub
    have hconst : RTendsto (fun _ => B) B := fun ε hε => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε⟩
    have hconst_neg : RTendsto (fun _ => -B) (-B) := fun ε hε => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε⟩
    apply R.abs_le.mpr
    constructor
    · exact RTendsto_le hconst_neg hsum fun N =>
        (R.abs_le.mp (R.le_trans (finSum_abs_le f N) (hbdd N))).1
    · exact RTendsto_le hsum hconst fun N =>
        (R.abs_le.mp (R.le_trans (finSum_abs_le f N) (hbdd N))).2

-- Natural powers and factorial
def natPow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => natPow x n * x

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem natPow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ natPow x n := by
  induction n with
  | zero => exact R.zero_lt_one.1
  | succ n ih => exact R.mul_nonneg ih hx

theorem natPow_abs (x : R) (n : Nat) : R.abs (natPow x n) = natPow (R.abs x) n := by
  induction n with
  | zero => exact R.abs_of_nonneg R.zero_lt_one.1
  | succ n ih => simp only [natPow, R.abs_mul, ih]

theorem natPow_add (x : R) (m n : Nat) : natPow x (m + n) = natPow x m * natPow x n := by
  induction n with
  | zero => simp only [Nat.add_zero, natPow, R.mul_one]
  | succ n ih => rw [Nat.add_succ, natPow, ih, natPow, R.mul_assoc]

theorem natPow_mul (x y : R) (n : Nat) : natPow (x * y) n = natPow x n * natPow y n := by
  induction n with
  | zero => exact (R.mul_one 1).symm
  | succ n ih =>
    simp only [natPow, ih]
    rw [R.mul_assoc, ← R.mul_assoc (natPow y n) x, R.mul_comm (natPow y n) x, R.mul_assoc x, ← R.mul_assoc]

theorem R.ofNat_mul (m n : Nat) : R.ofNat (m * n) = R.ofNat m * R.ofNat n := by
  unfold R.ofNat
  rw [← R.ofQ_mul]
  apply congrArg R.ofQ
  apply Quotient.sound
  show ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * (n : Int)) * (1 : Nat)
  rw [Int.natCast_mul]

theorem R.ofNat_add (m n : Nat) : R.ofNat (m + n) = R.ofNat m + R.ofNat n := by
  induction n with
  | zero => simp only [Nat.add_zero]; exact (R.add_zero _).symm
  | succ n ih => rw [Nat.add_succ, R.ofNat_succ, R.ofNat_succ, ih, R.add_assoc]

-- Exponential function via Taylor series
noncomputable def expTerm (x : R) (k : Nat) : R := natPow x k / R.ofNat (fact k)

theorem expTerm_abs_bounded (x : R) :
    ∃ B : R, ∀ N : Nat, finSum (fun k => R.abs (expTerm x k)) N ≤ B := by
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  obtain ⟨M, hM⟩ := R.exists_nat_gt ((1 + 1) * R.abs x)
  have hstep : ∀ k : Nat, M ≤ k → R.abs (expTerm x (k + 1)) ≤ R.abs (expTerm x k) / (1 + 1) := by
    intro k hk
    have hfk : (0 : R) < R.ofNat (fact k) := R.ofNat_pos (fact_pos k)
    have hk1 : (0 : R) < R.ofNat (k + 1) := R.ofNat_pos (Nat.succ_pos k)
    have hfk1 : R.ofNat (fact (k + 1)) = R.ofNat (k + 1) * R.ofNat (fact k) := by
      simp only [fact, R.ofNat_mul]
    have hratio : R.abs (expTerm x (k + 1)) = R.abs (expTerm x k) * (R.abs x / R.ofNat (k + 1)) := by
      unfold expTerm
      show R.abs (natPow x (k + 1) * R.inv (R.ofNat (fact (k + 1)))) =
           R.abs (natPow x k * R.inv (R.ofNat (fact k))) * (R.abs x * R.inv (R.ofNat (k + 1)))
      rw [natPow, hfk1, R.abs_mul, R.abs_mul, R.abs_mul,
          R.abs_of_nonneg (R.inv_pos (R.mul_pos hk1 hfk)).1,
          R.abs_of_nonneg (R.inv_pos hfk).1]
      have hinv_mul : R.inv (R.ofNat (k + 1) * R.ofNat (fact k)) = R.inv (R.ofNat (k + 1)) * R.inv (R.ofNat (fact k)) := by
        have hp : (R.ofNat (k + 1) * R.ofNat (fact k)) * (R.inv (R.ofNat (k + 1)) * R.inv (R.ofNat (fact k))) = 1 := by
          rw [R.mul_assoc, ← R.mul_assoc (R.ofNat (fact k)), R.mul_comm (R.ofNat (fact k)), R.mul_assoc (R.inv (R.ofNat (k + 1))),
              ← R.mul_assoc, R.mul_inv_cancel hk1.2.symm, R.one_mul, R.mul_inv_cancel hfk.2.symm]
        have h2 := congrArg (fun z => R.inv (R.ofNat (k + 1) * R.ofNat (fact k)) * z) hp
        rw [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel (R.mul_pos hk1 hfk).2.symm, R.one_mul, R.mul_one] at h2
        exact h2.symm
      rw [hinv_mul]
      calc R.abs (natPow x k) * R.abs x * (R.inv (R.ofNat (k + 1)) * R.inv (R.ofNat (fact k)))
          = R.abs (natPow x k) * (R.abs x * (R.inv (R.ofNat (k + 1)) * R.inv (R.ofNat (fact k)))) := R.mul_assoc _ _ _
        _ = R.abs (natPow x k) * (R.inv (R.ofNat (fact k)) * (R.abs x * R.inv (R.ofNat (k + 1)))) := by
            congr 1
            rw [R.mul_comm (R.inv (R.ofNat (k + 1))), ← R.mul_assoc, R.mul_comm (R.abs x), R.mul_assoc]
        _ = R.abs (natPow x k) * R.inv (R.ofNat (fact k)) * (R.abs x * R.inv (R.ofNat (k + 1))) := (R.mul_assoc _ _ _).symm
    rw [hratio]
    have hle_half : R.abs x / R.ofNat (k + 1) ≤ R.inv (1 + 1) := by
      have hMk : R.ofNat M ≤ R.ofNat (k + 1) := by
        have hle' : M ≤ k + 1 := Nat.le_trans hk (Nat.le_succ k)
        have hdiff : k + 1 = M + (k + 1 - M) := by omega
        rw [hdiff, R.ofNat_add]
        have := R.add_le_add_right (R.ofNat_nonneg (k + 1 - M)) (R.ofNat M)
        rwa [R.zero_add, R.add_comm] at this
      have h1 : (1 + 1) * R.abs x ≤ R.ofNat (k + 1) := R.le_trans hM.1 hMk
      have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos hk1).1
      rw [R.mul_inv_cancel hk1.2.symm, R.mul_assoc] at h2
      have h3 := R.mul_le_mul_of_nonneg_left h2 (R.inv_pos h2pos).1
      rw [← R.mul_assoc, R.mul_comm (R.inv (1 + 1)), R.mul_inv_cancel h2pos.2.symm, R.one_mul, R.mul_one] at h3
      exact h3
    exact R.mul_le_mul_of_nonneg_left hle_half (R.abs_nonneg _)
  let aM := R.abs (expTerm x M)
  have hgeom : ∀ j : Nat, R.abs (expTerm x (M + j)) ≤ aM * natPow (R.inv (1 + 1)) j := by
    intro j
    induction j with
    | zero => simp only [Nat.add_zero, natPow, R.mul_one]; exact R.le_refl _
    | succ j ih =>
      rw [Nat.add_succ]
      have h1 := hstep (M + j) (Nat.le_add_right M j)
      have h2 : R.abs (expTerm x (M + j)) / (1 + 1) ≤ (aM * natPow (R.inv (1 + 1)) j) * R.inv (1 + 1) :=
        R.mul_le_mul_of_nonneg_right ih (R.inv_pos h2pos).1
      rw [R.mul_assoc] at h2
      exact R.le_trans h1 h2
  have hgeom_sum : ∀ k : Nat, finSum (fun j => natPow (R.inv (1 + 1)) j) k ≤ 1 + 1 := by
    intro k
    have hid : finSum (fun j => natPow (R.inv (1 + 1)) j) k * (1 - R.inv (1 + 1)) = 1 - natPow (R.inv (1 + 1)) k := by
      induction k with
      | zero => rw [finSum_zero, R.zero_mul, natPow, R.sub_self]
      | succ k ih =>
        rw [finSum_succ, R.add_mul, ih, natPow]
        show (1 + -(natPow (R.inv (1 + 1)) k)) + natPow (R.inv (1 + 1)) k * (1 + -(R.inv (1 + 1))) =
             1 + -(natPow (R.inv (1 + 1)) k * R.inv (1 + 1))
        rw [R.mul_add, R.mul_one, R.mul_neg, R.add_assoc 1, ← R.add_assoc (-(natPow (R.inv (1 + 1)) k)),
            R.add_comm (-(natPow (R.inv (1 + 1)) k)), R.add_neg_cancel, R.zero_add]
    have hhalf : (1 : R) - R.inv (1 + 1) = R.inv (1 + 1) := by
      have h1 : (1 + 1) * R.inv (1 + 1) = 1 := R.mul_inv_cancel h2pos.2.symm
      rw [R.add_mul, R.one_mul] at h1
      have h2 := congrArg (fun z => z + -(R.inv (1 + 1))) h1
      rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
      exact h2.symm
    rw [hhalf] at hid
    have hle1 : finSum (fun j => natPow (R.inv (1 + 1)) j) k * R.inv (1 + 1) ≤ 1 := by
      rw [hid]
      have hnn := natPow_nonneg (R.inv_pos h2pos).1 k
      have h1 := R.add_le_add_right hnn (1 - natPow (R.inv (1 + 1)) k)
      rw [R.zero_add] at h1
      have e : natPow (R.inv (1 + 1)) k + (1 - natPow (R.inv (1 + 1)) k) = 1 := by
        show natPow (R.inv (1 + 1)) k + (1 + -(natPow (R.inv (1 + 1)) k)) = 1
        rw [R.add_comm 1 (-(natPow (R.inv (1 + 1)) k)), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rwa [e] at h1
    have hmul := R.mul_le_mul_of_nonneg_right hle1 h2pos.1
    rw [R.mul_assoc, R.mul_comm (R.inv (1 + 1)), R.mul_inv_cancel h2pos.2.symm, R.mul_one, R.one_mul] at hmul
    exact hmul
  refine ⟨finSum (fun k => R.abs (expTerm x k)) M + aM * (1 + 1), fun N => ?_⟩
  by_cases hNM : N ≤ M
  · have h1 := finSum_mono (fun k => R.abs_nonneg (expTerm x k)) hNM
    have h2 : 0 ≤ aM * (1 + 1) := R.mul_nonneg (R.abs_nonneg _) h2pos.1
    exact R.le_trans h1 (by have := R.add_le_add_right h2 (finSum (fun k => R.abs (expTerm x k)) M); rwa [R.zero_add, R.add_comm] at this)
  · have hMN : M ≤ N := Nat.le_of_not_lt (fun h => hNM (Nat.le_of_lt h))
    have hsplit : ∀ j : Nat, finSum (fun k => R.abs (expTerm x k)) (M + j) =
        finSum (fun k => R.abs (expTerm x k)) M + finSum (fun i => R.abs (expTerm x (M + i))) j := by
      intro j
      induction j with
      | zero => simp only [Nat.add_zero, finSum_zero, R.add_zero]
      | succ j ih => rw [Nat.add_succ, finSum_succ, finSum_succ, ih, R.add_assoc]
    have hN_eq : N = M + (N - M) := by omega
    rw [hN_eq, hsplit (N - M)]
    apply R.add_le_add (R.le_refl _)
    have h1 := finSum_le (N - M) fun i _ => hgeom i
    rw [finSum_mul_left] at h1
    exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left (hgeom_sum (N - M)) (R.abs_nonneg _))

noncomputable def R.exp (x : R) : R :=
  Classical.choose (R.abs_summable_converges (Classical.choose_spec (expTerm_abs_bounded x)))

theorem R.exp_hasSum (x : R) : RHasSum (expTerm x) (R.exp x) :=
  (Classical.choose_spec (R.abs_summable_converges (Classical.choose_spec (expTerm_abs_bounded x)))).1

theorem R.exp_zero : R.exp 0 = 1 := by
  have h1 : RHasSum (expTerm 0) 1 := by
    intro ε hε
    refine ⟨1, fun n hn => ?_⟩
    have hsum : finSum (expTerm 0) n = 1 := by
      cases n with
      | zero => omega
      | succ k =>
        induction k with
        | zero =>
          simp only [finSum_succ, finSum_zero, R.zero_add, expTerm, natPow, fact]
          show (1 : R) * R.inv 1 = 1
          exact R.mul_inv_cancel R.zero_ne_one.symm
        | succ k ih =>
          rw [finSum_succ, ih (Nat.succ_pos _)]
          have h0 : expTerm 0 (k + 1) = 0 := by
            show natPow 0 (k + 1) * R.inv (R.ofNat (fact (k + 1))) = 0
            rw [natPow, R.mul_zero, R.zero_mul]
          rw [h0, R.add_zero]
    rw [hsum, R.sub_self, R.abs_zero]; exact hε
  exact RTendsto_unique (R.exp_hasSum 0) h1

end KimZhengProblem2

namespace KimZhengProblem2

-- ============================================================================
-- SECTION 2b: exp_add, log, rpow, Young, Holder, Minkowski
-- ============================================================================

theorem R.add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

theorem R.mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

theorem R.inv_mul_eq {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : R.inv (a * b) = R.inv a * R.inv b := by
  have hab : a * b ≠ 0 := fun h0 => by
    have h1 := congrArg (fun z => R.inv a * z) h0
    rw [← R.mul_assoc, R.mul_comm (R.inv a) a, R.mul_inv_cancel ha, R.one_mul, R.mul_zero] at h1
    exact hb h1
  have hp : (a * b) * (R.inv a * R.inv b) = 1 := by
    rw [R.mul_assoc, R.mul_left_comm b (R.inv a), ← R.mul_assoc, R.mul_inv_cancel ha, R.one_mul, R.mul_inv_cancel hb]
  have h2 := congrArg (fun z => R.inv (a * b) * z) hp
  rw [← R.mul_assoc, R.mul_comm (R.inv (a * b)), R.mul_inv_cancel hab, R.one_mul, R.mul_one] at h2
  exact h2.symm

theorem expTerm_rec (z : R) (m : Nat) :
    R.ofNat (m + 1) * expTerm z (m + 1) = z * expTerm z m := by
  unfold expTerm
  have hm1 : (0 : R) < R.ofNat (m + 1) := R.ofNat_pos (Nat.succ_pos m)
  have hfm : (0 : R) < R.ofNat (fact m) := R.ofNat_pos (fact_pos m)
  have hfm1 : R.ofNat (fact (m + 1)) = R.ofNat (m + 1) * R.ofNat (fact m) := by simp only [fact, R.ofNat_mul]
  show R.ofNat (m + 1) * (natPow z (m + 1) * R.inv (R.ofNat (fact (m + 1)))) =
       z * (natPow z m * R.inv (R.ofNat (fact m)))
  rw [natPow, hfm1, R.inv_mul_eq hm1.2.symm hfm.2.symm]
  calc R.ofNat (m + 1) * (natPow z m * z * (R.inv (R.ofNat (m + 1)) * R.inv (R.ofNat (fact m))))
      = R.ofNat (m + 1) * (R.inv (R.ofNat (m + 1)) * (z * (natPow z m * R.inv (R.ofNat (fact m))))) := by
        congr 1
        rw [R.mul_comm (natPow z m) z, R.mul_assoc z, R.mul_left_comm (natPow z m) (R.inv (R.ofNat (m + 1))),
            R.mul_left_comm z (R.inv (R.ofNat (m + 1)))]
    _ = (R.ofNat (m + 1) * R.inv (R.ofNat (m + 1))) * (z * (natPow z m * R.inv (R.ofNat (fact m)))) := (R.mul_assoc _ _ _).symm
    _ = z * (natPow z m * R.inv (R.ofNat (fact m))) := by rw [R.mul_inv_cancel hm1.2.symm, R.one_mul]

theorem expTerm_add (x y : R) (k : Nat) :
    expTerm (x + y) k = finSum (fun j => expTerm x j * expTerm y (k - j)) (k + 1) := by
  induction k with
  | zero =>
    simp only [finSum_succ, finSum_zero, R.zero_add, Nat.sub_zero, expTerm, natPow, fact]
    show (1 : R) * R.inv 1 = ((1 : R) * R.inv 1) * ((1 : R) * R.inv 1)
    rw [R.mul_inv_cancel R.zero_ne_one.symm, R.mul_one]
  | succ k ih =>
    have hk1 : (0 : R) < R.ofNat (k + 1) := R.ofNat_pos (Nat.succ_pos k)
    suffices hmul : R.ofNat (k + 1) * expTerm (x + y) (k + 1) =
                    R.ofNat (k + 1) * finSum (fun j => expTerm x j * expTerm y (k + 1 - j)) (k + 2) by
      have h := congrArg (fun z => R.inv (R.ofNat (k + 1)) * z) hmul
      rwa [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel hk1.2.symm, R.one_mul, R.one_mul] at h
    rw [expTerm_rec (x + y) k, ih, R.add_mul, ← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
    -- Split RHS: R.ofNat (k + 1) = R.ofNat j + R.ofNat (k + 1 - j)
    have hrhs : finSum (fun j => R.ofNat (k + 1) * (expTerm x j * expTerm y (k + 1 - j))) (k + 2) =
                finSum (fun j => (R.ofNat j * expTerm x j) * expTerm y (k + 1 - j)) (k + 2) +
                finSum (fun j => expTerm x j * (R.ofNat (k + 1 - j) * expTerm y (k + 1 - j))) (k + 2) := by
      rw [← finSum_add]
      apply finSum_eq_of_eq
      intro j hj
      have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp hj
      have hsum : k + 1 = j + (k + 1 - j) := by omega
      have hof : R.ofNat (k + 1) = R.ofNat j + R.ofNat (k + 1 - j) := by
        have h1 : R.ofNat (j + (k + 1 - j)) = R.ofNat j + R.ofNat (k + 1 - j) := R.ofNat_add j (k + 1 - j)
        rwa [← hsum] at h1
      rw [hof, R.add_mul, R.mul_assoc, R.mul_left_comm (R.ofNat (k + 1 - j))]
    rw [hrhs]
    -- Term 1: j=0 contributes 0; shift j -> j+1 matches x * expTerm x j * expTerm y (k - j)
    have hshift1 : finSum (fun j => (R.ofNat j * expTerm x j) * expTerm y (k + 1 - j)) (k + 2) =
                   finSum (fun j => x * (expTerm x j * expTerm y (k - j))) (k + 1) := by
      have hsplit0 : ∀ f : Nat → R, ∀ m : Nat, finSum f (m + 1) = f 0 + finSum (fun i => f (i + 1)) m := by
        intro f m
        induction m with
        | zero => simp only [finSum_succ, finSum_zero, R.zero_add, R.add_zero]
        | succ m ihm => rw [finSum_succ, ihm, finSum_succ, R.add_assoc]
      rw [hsplit0]
      have hz0 : (R.ofNat 0 * expTerm x 0) * expTerm y (k + 1 - 0) = 0 := by
        show ((0 : R) * expTerm x 0) * _ = 0; rw [R.zero_mul, R.zero_mul]
      rw [hz0, R.zero_add]
      apply finSum_eq_of_eq
      intro j _
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub, expTerm_rec x j, R.mul_assoc]
    -- Term 2: last term j = k+1 contributes 0; remaining j ≤ k matches y * expTerm x j * expTerm y (k - j)
    have hshift2 : finSum (fun j => expTerm x j * (R.ofNat (k + 1 - j) * expTerm y (k + 1 - j))) (k + 2) =
                   finSum (fun j => y * (expTerm x j * expTerm y (k - j))) (k + 1) := by
      rw [finSum_succ]
      have hz_last : expTerm x (k + 1) * (R.ofNat (k + 1 - (k + 1)) * expTerm y (k + 1 - (k + 1))) = 0 := by
        have h0 : k + 1 - (k + 1) = 0 := Nat.sub_self _
        rw [h0]; show _ * ((0 : R) * _) = 0; rw [R.zero_mul, R.mul_zero]
      rw [hz_last, R.add_zero]
      apply finSum_eq_of_eq
      intro j hj
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, expTerm_rec y (k - j), R.mul_left_comm]
    rw [hshift1, hshift2]

-- Cauchy product bound for exp_add
theorem R.exp_add (x y : R) : R.exp (x + y) = R.exp x * R.exp y := by
  have hx_sum := R.exp_hasSum x
  have hy_sum := R.exp_hasSum y
  have hxy_sum := R.exp_hasSum (x + y)
  -- Show finSum (expTerm x) N * finSum (expTerm y) N -> R.exp x * R.exp y
  -- AND |finSum (expTerm x) N * finSum (expTerm y) N - finSum (expTerm (x+y)) N| -> 0!
  obtain ⟨Bx, hBx⟩ := expTerm_abs_bounded x
  obtain ⟨By, hBy⟩ := expTerm_abs_bounded y
  have hBx_nn : 0 ≤ Bx := R.le_trans (R.le_refl 0) (hBx 0)
  have hBy_nn : 0 ≤ By := R.le_trans (R.le_refl 0) (hBy 0)
  -- For any N, finSum (expTerm x) N * finSum (expTerm y) N - finSum (expTerm (x+y)) N
  -- is a sum over pairs (i, j) with i < N, j < N, i + j ≥ N!
  -- All such pairs have max(i, j) ≥ N/2, so the sum of their abs values is ≤
  -- (∑_{i ≥ N/2} |expTerm x i|) * By + Bx * (∑_{j ≥ N/2} |expTerm y j|) -> 0!
  have hdiff_bound : ∀ m : Nat,
      R.abs (finSum (expTerm x) (2 * m) * finSum (expTerm y) (2 * m) - finSum (expTerm (x + y)) (2 * m)) ≤
      (finSum (fun i => R.abs (expTerm x i)) (2 * m) - finSum (fun i => R.abs (expTerm x i)) m) * By +
      Bx * (finSum (fun j => R.abs (expTerm y j)) (2 * m) - finSum (fun j => R.abs (expTerm y j)) m) := by
    intro m
    let N := 2 * m
    -- Rewrite finSum (expTerm (x+y)) N as ∑_{i < N} expTerm x i * finSum (expTerm y) (N - i)
    have htri : finSum (expTerm (x + y)) N =
        finSum (fun i => expTerm x i * finSum (expTerm y) (N - i)) N := by
      -- Prove by induction on N for general n
      suffices hgen : ∀ n : Nat, finSum (expTerm (x + y)) n =
          finSum (fun i => expTerm x i * finSum (expTerm y) (n - i)) n from hgen N
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [finSum_succ, ihn, expTerm_add x y n]
        rw [finSum_succ (fun i => expTerm x i * finSum (expTerm y) (n + 1 - i)) n]
        have hlast : expTerm x n * finSum (expTerm y) (n + 1 - n) = expTerm x n * expTerm y (n - n) := by
          have h1 : n + 1 - n = 1 := by omega
          have h2 : n - n = 0 := Nat.sub_self n
          rw [h1, h2, finSum_succ, finSum_zero, R.zero_add]
        rw [hlast, finSum_succ (fun j => expTerm x j * expTerm y (n - j)) n, ← R.add_assoc]
        congr 1
        rw [← finSum_add]
        apply finSum_eq_of_eq
        intro i hi
        have hsub : n + 1 - i = (n - i) + 1 := by omega
        rw [hsub, finSum_succ, R.mul_add]
    rw [htri, ← finSum_mul_right, ← finSum_sub]
    have hrew : finSum (fun i => expTerm x i * finSum (expTerm y) N - expTerm x i * finSum (expTerm y) (N - i)) N =
                finSum (fun i => expTerm x i * (finSum (expTerm y) N - finSum (expTerm y) (N - i))) N := by
      apply finSum_eq_of_eq
      intro i _
      show expTerm x i * finSum (expTerm y) N + -(expTerm x i * finSum (expTerm y) (N - i)) =
           expTerm x i * (finSum (expTerm y) N + -(finSum (expTerm y) (N - i)))
      rw [R.mul_add, R.mul_neg]
    rw [hrew]
    -- Bound abs of sum by sum of abs, splitting at i < m vs i ≥ m
    have habs_tail : ∀ a b : Nat, a ≤ b →
        R.abs (finSum (expTerm y) b - finSum (expTerm y) a) ≤
        finSum (fun j => R.abs (expTerm y j)) b - finSum (fun j => R.abs (expTerm y j)) a := by
      intro a b hab
      induction hab with
      | refl => rw [R.sub_self, R.sub_self, R.abs_zero]; exact R.le_refl 0
      | @step k hle ih =>
        rw [finSum_succ, finSum_succ]
        have e1 : finSum (expTerm y) k + expTerm y k - finSum (expTerm y) a =
                  (finSum (expTerm y) k - finSum (expTerm y) a) + expTerm y k := by
          show (finSum (expTerm y) k + expTerm y k) + -(finSum (expTerm y) a) =
               (finSum (expTerm y) k + -(finSum (expTerm y) a)) + expTerm y k
          rw [R.add_assoc, R.add_comm (expTerm y k), ← R.add_assoc]
        have e2 : finSum (fun j => R.abs (expTerm y j)) k + R.abs (expTerm y k) - finSum (fun j => R.abs (expTerm y j)) a =
                  (finSum (fun j => R.abs (expTerm y j)) k - finSum (fun j => R.abs (expTerm y j)) a) + R.abs (expTerm y k) := by
          show (_ + _) + -_ = (_ + -_) + _
          rw [R.add_assoc, R.add_comm (R.abs (expTerm y k)), ← R.add_assoc]
        rw [e1, e2]
        exact R.le_trans (R.abs_add _ _) (R.add_le_add ih (R.le_refl _))
    have hsplitN : ∀ f : Nat → R, finSum f (2 * m) = finSum f m + (finSum f (2 * m) - finSum f m) := by
      intro f
      show finSum f (2 * m) = finSum f m + (finSum f (2 * m) + -(finSum f m))
      rw [R.add_comm (finSum f (2 * m)), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have hsplit_sum : ∀ f : Nat → R, finSum f (m + m) = finSum f m + finSum (fun k => f (m + k)) m := by
      intro f
      have hgen : ∀ k : Nat, finSum f (m + k) = finSum f m + finSum (fun j => f (m + j)) k := by
        intro k; induction k with
        | zero => simp only [Nat.add_zero, finSum_zero, R.add_zero]
        | succ k ihk => rw [Nat.add_succ, finSum_succ, finSum_succ, ihk, R.add_assoc]
      exact hgen m
    have h2m : N = m + m := by omega
    have hle1' : R.abs (finSum (fun i => expTerm x i * (finSum (expTerm y) N - finSum (expTerm y) (N - i))) N) ≤
        finSum (fun i => R.abs (expTerm x i * (finSum (expTerm y) N - finSum (expTerm y) (N - i)))) m +
        finSum (fun k => R.abs (expTerm x (m + k) * (finSum (expTerm y) N - finSum (expTerm y) (N - (m + k))))) m := by
      have hs := hsplit_sum (fun i => R.abs (expTerm x i * (finSum (expTerm y) N - finSum (expTerm y) (N - i))))
      rw [← h2m] at hs
      exact R.le_trans (finSum_abs_le _ N) (hs ▸ R.le_refl _)
    -- For i < m: N - i > m, so tail of y from N - i to N is ≤ tail from m to N!
    have hpart1 : finSum (fun i => R.abs (expTerm x i * (finSum (expTerm y) N - finSum (expTerm y) (N - i)))) m ≤
                  Bx * (finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) m) := by
      have hterm : ∀ i < m, R.abs (expTerm x i * (finSum (expTerm y) N - finSum (expTerm y) (N - i))) ≤
          R.abs (expTerm x i) * (finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) m) := by
        intro i hi
        rw [R.abs_mul]
        apply R.mul_le_mul_of_nonneg_left _ (R.abs_nonneg _)
        have h1 := habs_tail (N - i) N (Nat.sub_le N i)
        have h2 : finSum (fun j => R.abs (expTerm y j)) m ≤ finSum (fun j => R.abs (expTerm y j)) (N - i) :=
          finSum_mono (fun j => R.abs_nonneg _) (by omega)
        have h3 : finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) (N - i) ≤
                  finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) m := by
          apply R.sub_nonneg.mp
          have e : (finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) m) -
                   (finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) (N - i)) =
                   finSum (fun j => R.abs (expTerm y j)) (N - i) - finSum (fun j => R.abs (expTerm y j)) m := by
            show (finSum (fun j => R.abs (expTerm y j)) N + -(finSum (fun j => R.abs (expTerm y j)) m)) +
                 -(finSum (fun j => R.abs (expTerm y j)) N + -(finSum (fun j => R.abs (expTerm y j)) (N - i))) =
                 finSum (fun j => R.abs (expTerm y j)) (N - i) + -(finSum (fun j => R.abs (expTerm y j)) m)
            rw [R.neg_add, R.neg_neg, R.add_assoc, R.add_left_comm (-(finSum (fun j => R.abs (expTerm y j)) m)),
                ← R.add_assoc (finSum (fun j => R.abs (expTerm y j)) N), R.add_neg_cancel, R.zero_add, R.add_comm]
          rw [e]; exact R.sub_nonneg.mpr h2
        exact R.le_trans h1 h3
      have h1 := finSum_le m hterm
      rw [finSum_mul_right] at h1
      have htail_nn : 0 ≤ finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) m :=
        R.sub_nonneg.mpr (finSum_mono (fun j => R.abs_nonneg _) (by omega))
      exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right (hBx m) htail_nn)
    -- For i = m + k (k < m): tail of y is ≤ By!
    have hpart2 : finSum (fun k => R.abs (expTerm x (m + k) * (finSum (expTerm y) N - finSum (expTerm y) (N - (m + k))))) m ≤
                  (finSum (fun i => R.abs (expTerm x i)) N - finSum (fun i => R.abs (expTerm x i)) m) * By := by
      have hterm : ∀ k < m, R.abs (expTerm x (m + k) * (finSum (expTerm y) N - finSum (expTerm y) (N - (m + k)))) ≤
          R.abs (expTerm x (m + k)) * By := by
        intro k _
        rw [R.abs_mul]
        apply R.mul_le_mul_of_nonneg_left _ (R.abs_nonneg _)
        have h1 := habs_tail (N - (m + k)) N (Nat.sub_le N (m + k))
        have h2 : finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) (N - (m + k)) ≤
                  finSum (fun j => R.abs (expTerm y j)) N := by
          have hnn : 0 ≤ finSum (fun j => R.abs (expTerm y j)) (N - (m + k)) :=
            finSum_nonneg (N - (m + k)) (fun j _ => R.abs_nonneg _)
          have h3 := R.add_le_add_right hnn (finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) (N - (m + k)))
          rw [R.zero_add] at h3
          have e : finSum (fun j => R.abs (expTerm y j)) (N - (m + k)) +
                   (finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) (N - (m + k))) =
                   finSum (fun j => R.abs (expTerm y j)) N := by
            show _ + (_ + -_) = _
            rw [R.add_comm (finSum (fun j => R.abs (expTerm y j)) N), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
          rwa [e] at h3
        exact R.le_trans h1 (R.le_trans h2 (hBy N))
      have h1 := finSum_le m hterm
      rw [finSum_mul_right] at h1
      have hsum_eq : finSum (fun k => R.abs (expTerm x (m + k))) m =
                     finSum (fun i => R.abs (expTerm x i)) N - finSum (fun i => R.abs (expTerm x i)) m := by
        have hs := hsplit_sum (fun i => R.abs (expTerm x i))
        rw [← h2m] at hs
        have h2 := congrArg (fun z => z + -(finSum (fun i => R.abs (expTerm x i)) m)) hs
        rw [R.add_comm (finSum (fun i => R.abs (expTerm x i)) m), R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
        exact h2.symm
      rw [hsum_eq] at h1
      exact h1
    have hcomb := R.le_trans hle1' (R.add_le_add hpart1 hpart2)
    rwa [R.add_comm] at hcomb
  -- Now prove |R.exp (x+y) - R.exp x * R.exp y| ≤ ε for every ε > 0
  have habs0 : R.abs (R.exp (x + y) - R.exp x * R.exp y) ≤ 0 := by
    apply R.le_of_forall_pos_le_add
    intro ε hε
    rw [R.zero_add]
    have h4pos : (0 : R) < (1 + 1) * (1 + 1) := by
      have h2 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
      exact R.mul_pos h2 h2
    have hε4 : 0 < ε / ((1 + 1) * (1 + 1)) := R.div_pos hε h4pos
    obtain ⟨Sx, hSx, _, _⟩ := R.nonneg_summable_converges (fun i => R.abs_nonneg (expTerm x i)) hBx
    obtain ⟨Sy, hSy, _, _⟩ := R.nonneg_summable_converges (fun j => R.abs_nonneg (expTerm y j)) hBy
    have hBy1 : 0 < By + 1 := R.lt_of_le_of_lt hBy_nn (by have := R.add_lt_add_right R.zero_lt_one By; rwa [R.zero_add, R.add_comm 1] at this)
    have hBx1 : 0 < Bx + 1 := R.lt_of_le_of_lt hBx_nn (by have := R.add_lt_add_right R.zero_lt_one Bx; rwa [R.zero_add, R.add_comm 1] at this)
    have hRx1 : 0 < R.abs (R.exp y) + 1 := R.lt_of_le_of_lt (R.abs_nonneg _) (by have := R.add_lt_add_right R.zero_lt_one (R.abs (R.exp y)); rwa [R.zero_add, R.add_comm 1] at this)
    obtain ⟨N1, hN1⟩ := hxy_sum (ε / ((1 + 1) * (1 + 1))) hε4
    obtain ⟨N2, hN2⟩ := hSx ((ε / ((1 + 1) * (1 + 1))) / (By + 1)) (R.div_pos hε4 hBy1)
    obtain ⟨N3, hN3⟩ := hSy ((ε / ((1 + 1) * (1 + 1))) / (Bx + 1)) (R.div_pos hε4 hBx1)
    have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
    have hε8 : 0 < (ε / ((1 + 1) * (1 + 1))) / (1 + 1) := R.div_pos hε4 h2pos
    obtain ⟨N4, hN4⟩ := hx_sum (((ε / ((1 + 1) * (1 + 1))) / (1 + 1)) / (R.abs (R.exp y) + 1)) (R.div_pos hε8 hRx1)
    obtain ⟨N5, hN5⟩ := hy_sum (((ε / ((1 + 1) * (1 + 1))) / (1 + 1)) / (Bx + 1)) (R.div_pos hε8 hBx1)
    let m := Nat.max N1 (Nat.max N2 (Nat.max N3 (Nat.max N4 N5)))
    let N := 2 * m
    have hmN : m ≤ N := by omega
    have hm1 : N1 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hmN
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hm3 : N3 ≤ m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hm4 : N4 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hmN
    have hm5 : N5 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) hmN
    -- 1. |R.exp (x+y) - finSum (expTerm (x+y)) N| < ε/4
    have d1 : R.abs (R.exp (x + y) - finSum (expTerm (x + y)) N) ≤ ε / ((1 + 1) * (1 + 1)) := by
      have e : R.exp (x + y) - finSum (expTerm (x + y)) N = -(finSum (expTerm (x + y)) N - R.exp (x + y)) := by
        show _ + -_ = -(_ + -_); rw [R.neg_add, R.neg_neg, R.add_comm]
      rw [e, R.abs_neg]; exact (hN1 N hm1).1
    -- 2. |finSum (expTerm (x+y)) N - finSum x N * finSum y N| ≤ ε/4 + ε/4
    have d2 : R.abs (finSum (expTerm (x + y)) N - finSum (expTerm x) N * finSum (expTerm y) N) ≤
              ε / ((1 + 1) * (1 + 1)) + ε / ((1 + 1) * (1 + 1)) := by
      have e : finSum (expTerm (x + y)) N - finSum (expTerm x) N * finSum (expTerm y) N =
               -(finSum (expTerm x) N * finSum (expTerm y) N - finSum (expTerm (x + y)) N) := by
        show _ + -_ = -(_ + -_); rw [R.neg_add, R.neg_neg, R.add_comm]
      rw [e, R.abs_neg]
      have hb := hdiff_bound m
      -- finSum |expTerm x| N - finSum |expTerm x| m ≤ Sx - finSum |expTerm x| m ≤ |finSum |expTerm x| m - Sx|
      have htx : finSum (fun i => R.abs (expTerm x i)) N - finSum (fun i => R.abs (expTerm x i)) m ≤
                 (ε / ((1 + 1) * (1 + 1))) / (By + 1) := by
        have hleSx' : finSum (fun i => R.abs (expTerm x i)) N ≤ Sx := by
          have hconst : RTendsto (fun _ => finSum (fun i => R.abs (expTerm x i)) N) (finSum (fun i => R.abs (expTerm x i)) N) :=
            fun ε' hε' => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε'⟩
          have hshift : RTendsto (fun k => finSum (fun i => R.abs (expTerm x i)) (N + k)) Sx := by
            intro ε' hε'
            obtain ⟨K, hK⟩ := hSx ε' hε'
            exact ⟨K, fun k hk => hK (N + k) (by omega)⟩
          exact RTendsto_le hconst hshift fun k => finSum_mono (fun i => R.abs_nonneg _) (Nat.le_add_right N k)
        have h1 : finSum (fun i => R.abs (expTerm x i)) N - finSum (fun i => R.abs (expTerm x i)) m ≤
                  Sx - finSum (fun i => R.abs (expTerm x i)) m := R.add_le_add_right hleSx' _
        have h2 : Sx - finSum (fun i => R.abs (expTerm x i)) m ≤ R.abs (finSum (fun i => R.abs (expTerm x i)) m - Sx) := by
          have e2 : Sx - finSum (fun i => R.abs (expTerm x i)) m = -(finSum (fun i => R.abs (expTerm x i)) m - Sx) := by
            show _ + -_ = -(_ + -_); rw [R.neg_add, R.neg_neg, R.add_comm]
          rw [e2]; exact R.neg_le_abs _
        exact R.le_trans h1 (R.le_trans h2 (hN2 m hm2).1)
      have hty : finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) m ≤
                 (ε / ((1 + 1) * (1 + 1))) / (Bx + 1) := by
        have hleSy' : finSum (fun j => R.abs (expTerm y j)) N ≤ Sy := by
          have hconst : RTendsto (fun _ => finSum (fun j => R.abs (expTerm y j)) N) (finSum (fun j => R.abs (expTerm y j)) N) :=
            fun ε' hε' => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε'⟩
          have hshift : RTendsto (fun k => finSum (fun j => R.abs (expTerm y j)) (N + k)) Sy := by
            intro ε' hε'; obtain ⟨K, hK⟩ := hSy ε' hε'; exact ⟨K, fun k hk => hK (N + k) (by omega)⟩
          exact RTendsto_le hconst hshift fun k => finSum_mono (fun j => R.abs_nonneg _) (Nat.le_add_right N k)
        have h1 : finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) m ≤
                  Sy - finSum (fun j => R.abs (expTerm y j)) m := R.add_le_add_right hleSy' _
        have h2 : Sy - finSum (fun j => R.abs (expTerm y j)) m ≤ R.abs (finSum (fun j => R.abs (expTerm y j)) m - Sy) := by
          have e2 : Sy - finSum (fun j => R.abs (expTerm y j)) m = -(finSum (fun j => R.abs (expTerm y j)) m - Sy) := by
            show _ + -_ = -(_ + -_); rw [R.neg_add, R.neg_neg, R.add_comm]
          rw [e2]; exact R.neg_le_abs _
        exact R.le_trans h1 (R.le_trans h2 (hN3 m hm3).1)
      have ht1 : (finSum (fun i => R.abs (expTerm x i)) N - finSum (fun i => R.abs (expTerm x i)) m) * By ≤
                 ε / ((1 + 1) * (1 + 1)) := by
        have h1 := R.mul_le_mul_of_nonneg_right htx hBy_nn
        have hBy_le : By ≤ By + 1 := by have := R.add_le_add_right R.zero_lt_one.1 By; rwa [R.zero_add, R.add_comm 1] at this
        have h2 := R.mul_le_mul_of_nonneg_left hBy_le (R.div_pos hε4 hBy1).1
        rw [R.div_mul_cancel hBy1.2.symm] at h2
        exact R.le_trans h1 h2
      have ht2 : Bx * (finSum (fun j => R.abs (expTerm y j)) N - finSum (fun j => R.abs (expTerm y j)) m) ≤
                 ε / ((1 + 1) * (1 + 1)) := by
        have h1 := R.mul_le_mul_of_nonneg_left hty hBx_nn
        have hBx_le : Bx ≤ Bx + 1 := by have := R.add_le_add_right R.zero_lt_one.1 Bx; rwa [R.zero_add, R.add_comm 1] at this
        have h2 := R.mul_le_mul_of_nonneg_right hBx_le (R.div_pos hε4 hBx1).1
        rw [R.mul_comm (Bx + 1), R.div_mul_cancel hBx1.2.symm] at h2
        exact R.le_trans h1 h2
      exact R.le_trans hb (R.add_le_add ht1 ht2)
    -- 3. |finSum x N * finSum y N - R.exp x * R.exp y| ≤ ε/4
    have d3 : R.abs (finSum (expTerm x) N * finSum (expTerm y) N - R.exp x * R.exp y) ≤ ε / ((1 + 1) * (1 + 1)) := by
      have e : finSum (expTerm x) N * finSum (expTerm y) N - R.exp x * R.exp y =
               (finSum (expTerm x) N - R.exp x) * R.exp y + finSum (expTerm x) N * (finSum (expTerm y) N - R.exp y) := by
        show finSum (expTerm x) N * finSum (expTerm y) N + -(R.exp x * R.exp y) =
             (finSum (expTerm x) N + -(R.exp x)) * R.exp y + finSum (expTerm x) N * (finSum (expTerm y) N + -(R.exp y))
        rw [R.add_mul, R.mul_add, R.neg_mul, R.mul_neg, R.add_comm (finSum (expTerm x) N * R.exp y + -(R.exp x * R.exp y)),
            R.add_assoc (finSum (expTerm x) N * finSum (expTerm y) N),
            ← R.add_assoc (-(finSum (expTerm x) N * R.exp y)),
            R.add_comm (-(finSum (expTerm x) N * R.exp y)), R.add_neg_cancel, R.zero_add]
      rw [e]
      have ht1 : R.abs ((finSum (expTerm x) N - R.exp x) * R.exp y) ≤ (ε / ((1 + 1) * (1 + 1))) / (1 + 1) := by
        rw [R.abs_mul]
        have h1 := R.mul_le_mul_of_nonneg_right (hN4 N hm4).1 (R.abs_nonneg (R.exp y))
        have hle : R.abs (R.exp y) ≤ R.abs (R.exp y) + 1 := by
          have := R.add_le_add_right R.zero_lt_one.1 (R.abs (R.exp y)); rwa [R.zero_add, R.add_comm 1] at this
        have h2 := R.mul_le_mul_of_nonneg_left hle (R.div_pos hε8 hRx1).1
        rw [R.div_mul_cancel hRx1.2.symm] at h2
        exact R.le_trans h1 h2
      have ht2 : R.abs (finSum (expTerm x) N * (finSum (expTerm y) N - R.exp y)) ≤ (ε / ((1 + 1) * (1 + 1))) / (1 + 1) := by
        rw [R.abs_mul]
        have hfx : R.abs (finSum (expTerm x) N) ≤ Bx + 1 := by
          have h1 := R.le_trans (finSum_abs_le (expTerm x) N) (hBx N)
          have h2 : Bx ≤ Bx + 1 := by have := R.add_le_add_right R.zero_lt_one.1 Bx; rwa [R.zero_add, R.add_comm 1] at this
          exact R.le_trans h1 h2
        have h1 := R.mul_le_mul_of_nonneg_left (hN5 N hm5).1 (R.abs_nonneg (finSum (expTerm x) N))
        have h2 := R.mul_le_mul_of_nonneg_right hfx (R.div_pos hε8 hBx1).1
        rw [R.mul_comm (Bx + 1), R.div_mul_cancel hBx1.2.symm] at h2
        exact R.le_trans h1 h2
      have hsum8 : (ε / ((1 + 1) * (1 + 1))) / (1 + 1) + (ε / ((1 + 1) * (1 + 1))) / (1 + 1) = ε / ((1 + 1) * (1 + 1)) := by
        show _ * R.inv (1 + 1) + _ * R.inv (1 + 1) = _
        rw [← R.mul_add]
        have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
        rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
      exact R.le_trans (R.abs_add _ _) (by rw [← hsum8]; exact R.add_le_add ht1 ht2)
    -- Combine d1, d2, d3:
    have e3 : R.exp (x + y) - R.exp x * R.exp y =
              (R.exp (x + y) - finSum (expTerm (x + y)) N) +
              ((finSum (expTerm (x + y)) N - finSum (expTerm x) N * finSum (expTerm y) N) +
               (finSum (expTerm x) N * finSum (expTerm y) N - R.exp x * R.exp y)) := by
      show _ + -_ = (_ + -_) + ((_ + -_) + (_ + -_))
      rw [← R.add_assoc (finSum (expTerm (x + y)) N + -_), R.add_assoc (finSum (expTerm (x + y)) N),
          R.add_comm (-(finSum (expTerm x) N * finSum (expTerm y) N)), R.add_neg_cancel, R.add_zero,
          ← R.add_assoc, R.add_assoc (R.exp (x + y)), R.add_comm (-(finSum (expTerm (x + y)) N)),
          R.add_neg_cancel, R.add_zero]
    rw [e3]
    have h4sum : ε / ((1 + 1) * (1 + 1)) + ((ε / ((1 + 1) * (1 + 1)) + ε / ((1 + 1) * (1 + 1))) + ε / ((1 + 1) * (1 + 1))) = ε := by
      let q := ε * R.inv ((1 + 1) * (1 + 1))
      show q + ((q + q) + q) = ε
      have h1 : q + q = (1 + 1) * q := by rw [R.add_mul, R.one_mul]
      have h2 : q + ((q + q) + q) = ((1 + 1) * (1 + 1)) * q := by
        rw [h1, R.add_comm ((1 + 1) * q) q, ← R.add_assoc, h1, ← R.add_mul]
        have h22 : (1 + 1 : R) + (1 + 1) = (1 + 1) * (1 + 1) := by rw [R.mul_add, R.mul_one]
        rw [h22]
      rw [h2]
      show ((1 + 1) * (1 + 1)) * (ε * R.inv ((1 + 1) * (1 + 1))) = ε
      rw [R.mul_comm ε, ← R.mul_assoc, R.mul_inv_cancel h4pos.2.symm, R.one_mul]
    have hle := R.le_trans (R.abs_add _ _) (R.add_le_add d1 (R.le_trans (R.abs_add _ _) (R.add_le_add d2 d3)))
    rwa [h4sum] at hle
  have h0 := R.abs_eq_zero.mp (R.le_antisymm habs0 (R.abs_nonneg _))
  have h1 := congrArg (fun z => z + R.exp x * R.exp y) h0
  rw [R.zero_add] at h1
  have e : R.exp (x + y) - R.exp x * R.exp y + R.exp x * R.exp y = R.exp (x + y) := by
    show _ + -_ + _ = _; rw [R.add_assoc, R.add_comm (-(R.exp x * R.exp y)), R.add_neg_cancel, R.add_zero]
  rwa [e] at h1

theorem R.one_add_le_exp_nonneg {x : R} (hx : 0 ≤ x) : 1 + x ≤ R.exp x := by
  have hconst : RTendsto (fun _ => 1 + x) (1 + x) := fun ε hε => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε⟩
  have hshift : RTendsto (fun k => finSum (expTerm x) (2 + k)) (R.exp x) := by
    intro ε hε; obtain ⟨N, hN⟩ := R.exp_hasSum x ε hε; exact ⟨N, fun k hk => hN (2 + k) (by omega)⟩
  apply RTendsto_le hconst hshift
  intro k
  have h2 : finSum (expTerm x) 2 = 1 + x := by
    simp only [finSum_succ, finSum_zero, R.zero_add, expTerm, natPow, fact]
    show (1 : R) * R.inv 1 + (1 * x) * R.inv 1 = 1 + x
    rw [R.mul_inv_cancel R.zero_ne_one.symm, R.one_mul]
    have hinv1 : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_ne_one.symm; rwa [R.one_mul] at this
    rw [hinv1, R.mul_one]
  rw [← h2]
  apply finSum_mono _ (Nat.le_add_right 2 k)
  intro i
  exact R.mul_nonneg (natPow_nonneg hx i) (R.inv_pos (R.ofNat_pos (fact_pos i))).1

theorem R.exp_pos (x : R) : 0 < R.exp x := by
  cases R.le_total 0 x with
  | inl hx =>
    have h1 := R.one_add_le_exp_nonneg hx
    have h2 : (0 : R) < 1 + x := R.lt_of_lt_of_le R.zero_lt_one (by have := R.add_le_add_right hx 1; rwa [R.zero_add, R.add_comm x] at this)
    exact R.lt_of_lt_of_le h2 h1
  | inr hx =>
    have hnx : 0 ≤ -x := by have := R.sub_nonneg.mpr hx; rwa [show (0 : R) - x = -x from R.zero_add _] at this
    have h1 := R.one_add_le_exp_nonneg hnx
    have h2 : (0 : R) < R.exp (-x) := R.lt_of_lt_of_le (R.lt_of_lt_of_le R.zero_lt_one (by have := R.add_le_add_right hnx 1; rwa [R.zero_add, R.add_comm (-x)] at this)) h1
    have hprod : R.exp x * R.exp (-x) = 1 := by rw [← R.exp_add, R.add_neg_cancel, R.exp_zero]
    have heq : R.exp x = R.inv (R.exp (-x)) := by
      have h := congrArg (fun z => z * R.inv (R.exp (-x))) hprod
      rwa [R.mul_assoc, R.mul_inv_cancel h2.2.symm, R.mul_one, R.one_mul] at h
    rw [heq]
    exact R.inv_pos h2

theorem R.one_add_le_exp (x : R) : 1 + x ≤ R.exp x := by
  cases R.le_total 0 x with
  | inl hx => exact R.one_add_le_exp_nonneg hx
  | inr hx =>
    cases R.le_total (1 + x) 0 with
    | inl hle0 => exact R.le_trans hle0 (R.exp_pos x).1
    | inr hgt0 =>
      have hnx : 0 ≤ -x := by have := R.sub_nonneg.mpr hx; rwa [show (0 : R) - x = -x from R.zero_add _] at this
      have hpair : ∀ m : Nat, 0 ≤ expTerm x (2 * m) + expTerm x (2 * m + 1) := by
        intro m
        have hfac : expTerm x (2 * m + 1) = expTerm x (2 * m) * (x / R.ofNat (2 * m + 1)) := by
          have hr := expTerm_rec x (2 * m)
          have hpos := R.ofNat_pos (Nat.succ_pos (2 * m))
          have h := congrArg (fun z => R.inv (R.ofNat (2 * m + 1)) * z) hr
          rw [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel hpos.2.symm, R.one_mul] at h
          rw [h]
          show R.inv (R.ofNat (2 * m + 1)) * (x * expTerm x (2 * m)) =
               expTerm x (2 * m) * (x * R.inv (R.ofNat (2 * m + 1)))
          rw [R.mul_comm (R.inv (R.ofNat (2 * m + 1))), R.mul_comm x (expTerm x (2 * m)), R.mul_assoc]
        rw [hfac]
        have e : expTerm x (2 * m) + expTerm x (2 * m) * (x / R.ofNat (2 * m + 1)) =
                 expTerm x (2 * m) * (1 + x / R.ofNat (2 * m + 1)) := by
          rw [R.mul_add, R.mul_one]
        rw [e]
        apply R.mul_nonneg
        · unfold expTerm
          have heven : 0 ≤ natPow x (2 * m) := by
            clear hfac e
            induction m with
            | zero => exact R.zero_lt_one.1
            | succ k ihk =>
              have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
              rw [h2k, natPow, natPow, R.mul_assoc]
              have hx2 : 0 ≤ x * x := by
                have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
              exact R.mul_nonneg ihk hx2
          exact R.mul_nonneg heven (R.inv_pos (R.ofNat_pos (fact_pos (2 * m)))).1
        · have hpos := R.ofNat_pos (Nat.succ_pos (2 * m))
          have hge1 : (1 : R) ≤ R.ofNat (2 * m + 1) := by
            rw [R.ofNat_succ]
            have := R.add_le_add_right (R.ofNat_nonneg (2 * m)) 1; rwa [R.zero_add] at this
          have hinv_le : R.inv (R.ofNat (2 * m + 1)) ≤ 1 := by
            have := R.mul_le_mul_of_nonneg_right hge1 (R.inv_pos hpos).1
            rwa [R.one_mul, R.mul_inv_cancel hpos.2.symm] at this
          have hnx_le1 : -x ≤ 1 := by
            have := R.add_le_add_right hgt0 (-x)
            rwa [R.zero_add, R.add_assoc, R.add_neg_cancel, R.add_zero] at this
          have hprod_le : -x * R.inv (R.ofNat (2 * m + 1)) ≤ 1 := by
            have h1 := R.mul_le_mul_of_nonneg_right hnx_le1 (R.inv_pos hpos).1
            rw [R.one_mul] at h1
            exact R.le_trans h1 hinv_le
          have h3 := R.add_le_add_right hprod_le (1 + x / R.ofNat (2 * m + 1))
          have e2 : -x * R.inv (R.ofNat (2 * m + 1)) + (1 + x / R.ofNat (2 * m + 1)) = 1 := by
            show (-x) * R.inv (R.ofNat (2 * m + 1)) + (1 + x * R.inv (R.ofNat (2 * m + 1))) = 1
            rw [R.neg_mul, R.add_comm 1, ← R.add_assoc, R.add_comm (-(x * _)), R.add_neg_cancel, R.zero_add]
          rw [e2] at h3
          have h4 := R.add_le_add_right h3 (-1)
          rwa [R.add_neg_cancel, R.add_comm 1, R.add_assoc, R.add_neg_cancel, R.add_zero] at h4
      have hconst : RTendsto (fun _ => 1 + x) (1 + x) := fun ε hε => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε⟩
      have heven_tendsto : RTendsto (fun k => finSum (expTerm x) (2 * (k + 1))) (R.exp x) := by
        intro ε hε; obtain ⟨N, hN⟩ := R.exp_hasSum x ε hε; exact ⟨N, fun k hk => hN (2 * (k + 1)) (by omega)⟩
      apply RTendsto_le hconst heven_tendsto
      intro k
      induction k with
      | zero =>
        simp only [Nat.zero_add, Nat.mul_one, finSum_succ, finSum_zero, R.zero_add, expTerm, natPow, fact]
        show 1 + x ≤ (1 : R) * R.inv 1 + (1 * x) * R.inv 1
        have hinv1 : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_ne_one.symm; rwa [R.one_mul] at this
        rw [hinv1, R.mul_one, R.one_mul, R.mul_one]
        exact R.le_refl _
      | succ k ih =>
        have hstep : 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 := by omega
        rw [hstep, finSum_succ, finSum_succ, R.add_assoc]
        have h1 := R.add_le_add ih (hpair (k + 1))
        rwa [R.add_zero] at h1

end KimZhengProblem2

namespace KimZhengProblem2

-- ============================================================================
-- SECTION 2c: log, rpow, Young's, Holder's, and Minkowski's Inequalities
-- ============================================================================

theorem R.exp_strictMono {x y : R} (h : x < y) : R.exp x < R.exp y := by
  have hsub : 0 < y - x := R.sub_pos.mpr h
  have h1 : 1 < R.exp (y - x) := by
    have hlt : (1 : R) < 1 + (y - x) := by
      have := R.add_lt_add_right hsub 1; rwa [R.zero_add, R.add_comm (y - x)] at this
    exact R.lt_of_lt_of_le hlt (R.one_add_le_exp (y - x))
  have hmul := R.mul_lt_mul_of_pos_left h1 (R.exp_pos x)
  rw [R.mul_one, ← R.exp_add] at hmul
  have e : x + (y - x) = y := by
    show x + (y + -x) = y; rw [R.add_comm y (-x), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rwa [e] at hmul

theorem R.exp_mono {x y : R} (h : x ≤ y) : R.exp x ≤ R.exp y := by
  by_cases heq : x = y
  · rw [heq]; exact R.le_refl _
  · exact (R.exp_strictMono ⟨h, heq⟩).1

theorem R.exp_inj {x y : R} (h : R.exp x = R.exp y) : x = y := by
  cases R.le_total x y with
  | inl hle =>
    by_cases heq : x = y
    · exact heq
    · exact absurd h (R.exp_strictMono ⟨hle, heq⟩).2
  | inr hle =>
    by_cases heq : y = x
    · exact heq.symm
    · exact absurd h.symm (R.exp_strictMono ⟨hle, heq⟩).2

theorem R.exp_neg (x : R) : R.exp (-x) = R.inv (R.exp x) := by
  have h : R.exp x * R.exp (-x) = 1 := by rw [← R.exp_add, R.add_neg_cancel, R.exp_zero]
  have h2 := congrArg (fun z => R.inv (R.exp x) * z) h
  rw [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel (R.exp_pos x).2.symm, R.one_mul, R.mul_one] at h2
  exact h2

theorem R.exp_surj {y : R} (hy : 0 < y) : ∃ x : R, R.exp x = y := by
  let S : R → Prop := fun t => R.exp t ≤ y
  have hne : ∃ t, S t := by
    refine ⟨-(R.inv y), ?_⟩
    show R.exp (-(R.inv y)) ≤ y
    rw [R.exp_neg]
    have h1 : R.inv y ≤ R.exp (R.inv y) :=
      R.le_trans (by have := R.add_le_add_right R.zero_lt_one.1 (R.inv y); rwa [R.zero_add] at this)
                 (R.one_add_le_exp (R.inv y))
    have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos (R.exp_pos (R.inv y))).1
    rw [R.mul_inv_cancel (R.exp_pos (R.inv y)).2.symm] at h2
    have h3 := R.mul_le_mul_of_nonneg_left h2 hy.1
    rw [← R.mul_assoc, R.mul_inv_cancel hy.2.symm, R.one_mul, R.mul_one] at h3
    exact h3
  have hbdd : ∃ b, IsUpperBound S b := by
    refine ⟨y, fun t ht => ?_⟩
    have h1 : t ≤ 1 + t := by have := R.add_le_add_right R.zero_lt_one.1 t; rwa [R.zero_add] at this
    exact R.le_trans h1 (R.le_trans (R.one_add_le_exp t) ht)
  let x := R.sSup S
  refine ⟨x, ?_⟩
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  have hle : R.exp x ≤ y := by
    apply Classical.byContradiction
    intro hnot
    have hgt : y < R.exp x := R.not_le.mp hnot
    let r := y / R.exp x
    have hr_lt1 : r < 1 := by
      have h1 := R.mul_lt_mul_of_pos_right hgt (R.inv_pos (R.exp_pos x))
      rwa [R.mul_inv_cancel (R.exp_pos x).2.symm] at h1
    let δ := (1 - r) / (1 + 1)
    have hδ_pos : 0 < δ := R.div_pos (R.sub_pos.mpr hr_lt1) h2pos
    have hnot_ub : ¬IsUpperBound S (x - δ) := by
      intro hub
      have hxle := R.sSup_le hne hub
      have hlt : x - δ < x := by
        have := R.add_lt_add_right hδ_pos (x - δ); rw [R.zero_add] at this
        have e : δ + (x - δ) = x := by show δ + (x + -δ) = x; rw [R.add_comm x, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rwa [e] at this
      exact (R.not_le.mpr hlt) hxle
    have hex : ∃ t, S t ∧ x - δ < t := by
      apply Classical.byContradiction
      intro hall
      apply hnot_ub
      intro t ht
      exact Classical.byContradiction fun hlt => hall ⟨t, ht, R.not_le.mp hlt⟩
    obtain ⟨t, ht, hxt⟩ := hex
    have h1 : R.exp (x - δ) < y := R.lt_of_lt_of_le (R.exp_strictMono hxt) ht
    have h2 : R.exp (x - δ) = R.exp x * R.exp (-δ) := R.exp_add x (-δ)
    rw [h2] at h1
    have h3 : r < 1 - δ := by
      have hhalf : δ + δ = 1 - r := by
        show (1 - r) * R.inv (1 + 1) + (1 - r) * R.inv (1 + 1) = 1 - r
        rw [← R.mul_add]
        have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
        rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
      have hlt : r < r + δ := by have := R.add_lt_add_right hδ_pos r; rwa [R.zero_add, R.add_comm δ] at this
      have heq : r + δ = 1 - δ := by
        have h4 := congrArg (fun z => r + z + -δ) hhalf
        have e1 : r + (δ + δ) + -δ = r + δ := by
          rw [R.add_assoc r (δ + δ) (-δ), R.add_assoc δ δ (-δ), R.add_neg_cancel, R.add_zero]
        have e2 : r + (1 - r) + -δ = 1 - δ := by
          show r + (1 + -r) + -δ = 1 + -δ
          rw [R.add_comm 1 (-r), ← R.add_assoc r (-r), R.add_neg_cancel, R.zero_add]
        rwa [e1, e2] at h4
      rwa [← heq]
    have h4 : r < R.exp (-δ) := R.lt_of_lt_of_le h3 (R.one_add_le_exp (-δ))
    have h5 := R.mul_lt_mul_of_pos_left h4 (R.exp_pos x)
    have hr_mul : R.exp x * r = y := by
      show R.exp x * (y * R.inv (R.exp x)) = y
      rw [R.mul_comm y, ← R.mul_assoc, R.mul_inv_cancel (R.exp_pos x).2.symm, R.one_mul]
    rw [hr_mul] at h5
    exact (R.not_le.mpr (R.lt_trans h5 h1)) (R.le_refl y)
  have hge : y ≤ R.exp x := by
    apply Classical.byContradiction
    intro hnot
    have hlt : R.exp x < y := R.not_le.mp hnot
    let r := R.exp x / y
    have hr_lt1 : r < 1 := by
      have h1 := R.mul_lt_mul_of_pos_right hlt (R.inv_pos hy)
      rwa [R.mul_inv_cancel hy.2.symm] at h1
    let δ := (1 - r) / (1 + 1)
    have hδ_pos : 0 < δ := R.div_pos (R.sub_pos.mpr hr_lt1) h2pos
    have h3 : r < 1 - δ := by
      have hhalf : δ + δ = 1 - r := by
        show (1 - r) * R.inv (1 + 1) + (1 - r) * R.inv (1 + 1) = 1 - r
        rw [← R.mul_add]
        have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
        rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
      have hlt' : r < r + δ := by have := R.add_lt_add_right hδ_pos r; rwa [R.zero_add, R.add_comm δ] at this
      have heq : r + δ = 1 - δ := by
        have h4 := congrArg (fun z => r + z + -δ) hhalf
        have e1 : r + (δ + δ) + -δ = r + δ := by
          rw [R.add_assoc r (δ + δ) (-δ), R.add_assoc δ δ (-δ), R.add_neg_cancel, R.add_zero]
        have e2 : r + (1 - r) + -δ = 1 - δ := by
          show r + (1 + -r) + -δ = 1 + -δ
          rw [R.add_comm 1 (-r), ← R.add_assoc r (-r), R.add_neg_cancel, R.zero_add]
        rwa [e1, e2] at h4
      rwa [← heq]
    have h4 : r < R.exp (-δ) := R.lt_of_lt_of_le h3 (R.one_add_le_exp (-δ))
    have hmem : S (x + δ) := by
      show R.exp (x + δ) ≤ y
      have hmul := R.mul_lt_mul_of_pos_left h4 hy
      have hr_mul : y * r = R.exp x := by
        show y * (R.exp x * R.inv y) = R.exp x
        rw [R.mul_comm (R.exp x), ← R.mul_assoc, R.mul_inv_cancel hy.2.symm, R.one_mul]
      rw [hr_mul] at hmul
      have h5 := R.mul_lt_mul_of_pos_right hmul (R.exp_pos δ)
      rw [← R.exp_add, R.mul_assoc, ← R.exp_add, R.add_comm (-δ), R.add_neg_cancel, R.exp_zero, R.mul_one] at h5
      exact h5.1
    have hle_sup : x + δ ≤ x := R.le_sSup hmem hbdd
    have hlt_x : x < x + δ := by have := R.add_lt_add_right hδ_pos x; rwa [R.zero_add, R.add_comm δ] at this
    exact (R.not_le.mpr hlt_x) hle_sup
  exact R.le_antisymm hle hge

noncomputable def R.log (y : R) : R := by
  classical exact if hy : 0 < y then Classical.choose (R.exp_surj hy) else 0

theorem R.exp_log {y : R} (hy : 0 < y) : R.exp (R.log y) = y := by
  unfold R.log; simp only [hy, ↓reduceDIte]; exact Classical.choose_spec (R.exp_surj hy)

theorem R.log_exp (x : R) : R.log (R.exp x) = x :=
  R.exp_inj (R.exp_log (R.exp_pos x))

theorem R.log_mul {a b : R} (ha : 0 < a) (hb : 0 < b) : R.log (a * b) = R.log a + R.log b := by
  apply R.exp_inj
  rw [R.exp_log (R.mul_pos ha hb), R.exp_add, R.exp_log ha, R.exp_log hb]

theorem R.log_one : R.log 1 = 0 := by
  apply R.exp_inj; rw [R.exp_log R.zero_lt_one, R.exp_zero]

noncomputable def R.rpow (x p : R) : R := by
  classical exact if 0 < x then R.exp (p * R.log x) else 0

theorem R.rpow_pos {x : R} (hx : 0 < x) (p : R) : 0 < R.rpow x p := by
  unfold R.rpow; simp only [hx, ↓reduceIte]; exact R.exp_pos _

theorem R.rpow_nonneg (x p : R) : 0 ≤ R.rpow x p := by
  unfold R.rpow; split
  · exact (R.exp_pos _).1
  · exact R.le_refl 0

theorem R.rpow_zero_base (p : R) : R.rpow 0 p = 0 := by
  unfold R.rpow; have h : ¬((0 : R) < 0) := fun h => h.2 rfl; simp only [h, ↓reduceIte]

theorem R.rpow_one_base (p : R) : R.rpow 1 p = 1 := by
  unfold R.rpow; simp only [R.zero_lt_one, ↓reduceIte, R.log_one, R.mul_zero, R.exp_zero]

theorem R.rpow_one_exp {x : R} (hx : 0 ≤ x) : R.rpow x 1 = x := by
  by_cases h0 : x = 0
  · rw [h0, R.rpow_zero_base]
  · have hpos : 0 < x := ⟨hx, fun heq => h0 heq.symm⟩
    unfold R.rpow; simp only [hpos, ↓reduceIte, R.one_mul, R.exp_log hpos]

theorem R.rpow_add {x : R} (hx : 0 < x) (p r : R) :
    R.rpow x (p + r) = R.rpow x p * R.rpow x r := by
  unfold R.rpow; simp only [hx, ↓reduceIte, R.add_mul, R.exp_add]

theorem R.rpow_mul_base {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : R) :
    R.rpow (x * y) p = R.rpow x p * R.rpow y p := by
  by_cases hx0 : x = 0
  · rw [hx0, R.zero_mul, R.rpow_zero_base, R.zero_mul]
  · by_cases hy0 : y = 0
    · rw [hy0, R.mul_zero, R.rpow_zero_base, R.mul_zero]
    · have hxp : 0 < x := ⟨hx, fun h => hx0 h.symm⟩
      have hyp : 0 < y := ⟨hy, fun h => hy0 h.symm⟩
      have hxyp : 0 < x * y := R.mul_pos hxp hyp
      unfold R.rpow
      simp only [hxp, hyp, hxyp, ↓reduceIte, R.log_mul hxp hyp, R.mul_add, R.exp_add]

theorem R.rpow_rpow {x : R} (hx : 0 ≤ x) (p r : R) :
    R.rpow (R.rpow x p) r = R.rpow x (p * r) := by
  by_cases hx0 : x = 0
  · rw [hx0, R.rpow_zero_base, R.rpow_zero_base, R.rpow_zero_base]
  · have hxp : 0 < x := ⟨hx, fun h => hx0 h.symm⟩
    have hrp : 0 < R.rpow x p := R.rpow_pos hxp p
    have h1 : R.rpow x p = R.exp (p * R.log x) := by unfold R.rpow; simp only [hxp, ↓reduceIte]
    have h2 : R.rpow (R.rpow x p) r = R.exp (r * R.log (R.rpow x p)) := by
      classical
      show (if 0 < R.rpow x p then R.exp (r * R.log (R.rpow x p)) else 0) = _
      simp only [hrp, ↓reduceIte]
    have h3 : R.rpow x (p * r) = R.exp ((p * r) * R.log x) := by unfold R.rpow; simp only [hxp, ↓reduceIte]
    rw [h2, h1, h3, R.log_exp, R.mul_comm p r, R.mul_assoc]

theorem R.rpow_mono {x y p : R} (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 < p) :
    R.rpow x p ≤ R.rpow y p := by
  by_cases hx0 : x = 0
  · rw [hx0, R.rpow_zero_base]; exact R.rpow_nonneg y p
  · have hxp : 0 < x := ⟨hx, fun h => hx0 h.symm⟩
    have hyp : 0 < y := R.lt_of_lt_of_le hxp hxy
    unfold R.rpow; simp only [hxp, hyp, ↓reduceIte]
    apply R.exp_mono
    apply R.mul_le_mul_of_nonneg_left _ hp.1
    cases R.le_total (R.log x) (R.log y) with
    | inl h => exact h
    | inr h =>
      have h1 := R.exp_mono h
      rw [R.exp_log hxp, R.exp_log hyp] at h1
      rw [R.le_antisymm hxy h1]; exact R.le_refl _

-- Convexity of exp (2-line proof from 1 + t ≤ exp t!)
theorem R.exp_convex {θ u v : R} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    R.exp (θ * u + (1 - θ) * v) ≤ θ * R.exp u + (1 - θ) * R.exp v := by
  let m := θ * u + (1 - θ) * v
  have h1m : 0 ≤ 1 - θ := R.sub_nonneg.mpr hθ1
  have h1 : θ * (1 + (u - m)) ≤ θ * R.exp (u - m) := R.mul_le_mul_of_nonneg_left (R.one_add_le_exp (u - m)) hθ0
  have h2 : (1 - θ) * (1 + (v - m)) ≤ (1 - θ) * R.exp (v - m) := R.mul_le_mul_of_nonneg_left (R.one_add_le_exp (v - m)) h1m
  have hsum_lhs : θ * (1 + (u - m)) + (1 - θ) * (1 + (v - m)) = 1 := by
    have hθsum : θ + (1 - θ) = 1 := by show θ + (1 + -θ) = 1; rw [R.add_comm 1, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have hcalc : θ * (1 + (u - m)) + (1 - θ) * (1 + (v - m)) =
                 (θ + (1 - θ)) + (θ * u + (1 - θ) * v) + -((θ + (1 - θ)) * m) := by
      show θ * (1 + (u + -m)) + (1 - θ) * (1 + (v + -m)) = _
      rw [R.mul_add, R.mul_add, R.mul_add, R.mul_add, R.mul_one, R.mul_one, R.mul_neg, R.mul_neg,
          R.add_mul, R.neg_add]
      -- Rearrange terms cleanly
      calc (θ + (θ * u + -(θ * m))) + ((1 - θ) + ((1 - θ) * v + -((1 - θ) * m)))
          = θ + ((1 - θ) + ((θ * u + -(θ * m)) + ((1 - θ) * v + -((1 - θ) * m)))) := by
            rw [R.add_assoc θ, R.add_left_comm (θ * u + -(θ * m)) (1 - θ)]
        _ = (θ + (1 - θ)) + ((θ * u + (1 - θ) * v) + (-(θ * m) + -((1 - θ) * m))) := by
            rw [← R.add_assoc θ (1 - θ)]; congr 1
            rw [R.add_assoc (θ * u), R.add_left_comm (-(θ * m)) ((1 - θ) * v), ← R.add_assoc (θ * u)]
        _ = (θ + (1 - θ)) + (θ * u + (1 - θ) * v) + (-(θ * m) + -((1 - θ) * m)) := (R.add_assoc _ _ _).symm
    rw [hcalc, hθsum, R.one_mul, R.add_assoc 1, R.add_neg_cancel, R.add_zero]
  have hsum := R.add_le_add h1 h2
  rw [hsum_lhs] at hsum
  have hmul := R.mul_le_mul_of_nonneg_right hsum (R.exp_pos m).1
  rw [R.one_mul, R.add_mul, R.mul_assoc, R.mul_assoc, ← R.exp_add, ← R.exp_add] at hmul
  have eu : u - m + m = u := by show u + -m + m = u; rw [R.add_assoc, R.add_comm (-m) m, R.add_neg_cancel, R.add_zero]
  have ev : v - m + m = v := by show v + -m + m = v; rw [R.add_assoc, R.add_comm (-m) m, R.add_neg_cancel, R.add_zero]
  rwa [eu, ev] at hmul

-- Conjugate exponent qs = q / (q - 1) for q > 1
noncomputable def conjExp (q : R) : R := q / (q - 1)

theorem conjExp_gt_one {q : R} (hq : 1 < q) : 1 < conjExp q := by
  unfold conjExp
  have hq1 : 0 < q - 1 := R.sub_pos.mpr hq
  have hlt : q - 1 < q := by
    have := R.add_lt_add_right R.zero_lt_one (q - 1); rw [R.zero_add] at this
    have e : 1 + (q - 1) = q := by show 1 + (q + -1) = q; rw [R.add_comm q, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [e] at this
  have h := R.mul_lt_mul_of_pos_right hlt (R.inv_pos hq1)
  rwa [R.mul_inv_cancel hq1.2.symm] at h

theorem inv_add_inv_conjExp {q : R} (hq : 1 < q) : R.inv q + R.inv (conjExp q) = 1 := by
  have hqpos : 0 < q := R.lt_trans R.zero_lt_one hq
  have hq1 : 0 < q - 1 := R.sub_pos.mpr hq
  have hinv_qs : R.inv (conjExp q) = (q - 1) / q := by
    unfold conjExp
    have h : (q / (q - 1)) * ((q - 1) / q) = 1 := by
      show (q * R.inv (q - 1)) * ((q - 1) * R.inv q) = 1
      rw [R.mul_assoc, ← R.mul_assoc (R.inv (q - 1)) (q - 1), R.mul_comm (R.inv (q - 1)),
          R.mul_inv_cancel hq1.2.symm, R.one_mul, R.mul_inv_cancel hqpos.2.symm]
    have h2 := congrArg (fun z => R.inv (q / (q - 1)) * z) h
    rw [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel (R.div_pos hqpos hq1).2.symm, R.one_mul, R.mul_one] at h2
    exact h2.symm
  rw [hinv_qs, ← R.one_mul (R.inv q)]
  show 1 * R.inv q + (q - 1) * R.inv q = 1
  rw [← R.add_mul]
  have e : 1 + (q - 1) = q := by show 1 + (q + -1) = q; rw [R.add_comm q, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rw [e, R.mul_inv_cancel hqpos.2.symm]

-- Young's inequality: a * b ≤ a^q / q + b^qs / qs
theorem R.young {q a b : R} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ R.rpow a q / q + R.rpow b (conjExp q) / conjExp q := by
  have hqpos : 0 < q := R.lt_trans R.zero_lt_one hq
  have hqspos : 0 < conjExp q := R.lt_trans R.zero_lt_one (conjExp_gt_one hq)
  by_cases ha0 : a = 0
  · rw [ha0, R.zero_mul, R.rpow_zero_base]
    show 0 ≤ 0 * R.inv q + R.rpow b (conjExp q) * R.inv (conjExp q)
    rw [R.zero_mul, R.zero_add]
    exact R.mul_nonneg (R.rpow_nonneg b _) (R.inv_pos hqspos).1
  · by_cases hb0 : b = 0
    · rw [hb0, R.mul_zero, R.rpow_zero_base]
      show 0 ≤ R.rpow a q * R.inv q + 0 * R.inv (conjExp q)
      rw [R.zero_mul, R.add_zero]
      exact R.mul_nonneg (R.rpow_nonneg a _) (R.inv_pos hqpos).1
    · have hap : 0 < a := ⟨ha, fun h => ha0 h.symm⟩
      have hbp : 0 < b := ⟨hb, fun h => hb0 h.symm⟩
      have hθ0 : 0 ≤ R.inv q := (R.inv_pos hqpos).1
      have hθ1 : R.inv q ≤ 1 := by
        have h := R.mul_le_mul_of_nonneg_right hq.1 hθ0
        rwa [R.one_mul, R.mul_inv_cancel hqpos.2.symm] at h
      have h1m : 1 - R.inv q = R.inv (conjExp q) := by
        have h := inv_add_inv_conjExp hq
        have h2 := congrArg (fun z => z + -(R.inv q)) h
        rw [R.add_comm (R.inv q), R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
        exact h2.symm
      have hconv := R.exp_convex hθ0 hθ1 (u := q * R.log a) (v := conjExp q * R.log b)
      rw [h1m] at hconv
      have hlhs : R.inv q * (q * R.log a) + R.inv (conjExp q) * (conjExp q * R.log b) = R.log (a * b) := by
        rw [← R.mul_assoc, R.mul_comm (R.inv q) q, R.mul_inv_cancel hqpos.2.symm, R.one_mul,
            ← R.mul_assoc, R.mul_comm (R.inv (conjExp q)), R.mul_inv_cancel hqspos.2.symm, R.one_mul,
            R.log_mul hap hbp]
      rw [hlhs, R.exp_log (R.mul_pos hap hbp)] at hconv
      have ha_eq : R.inv q * R.exp (q * R.log a) = R.rpow a q / q := by
        unfold R.rpow; simp only [hap, ↓reduceIte]; exact R.mul_comm _ _
      have hb_eq : R.inv (conjExp q) * R.exp (conjExp q * R.log b) = R.rpow b (conjExp q) / conjExp q := by
        unfold R.rpow; simp only [hbp, ↓reduceIte]; exact R.mul_comm _ _
      rwa [ha_eq, hb_eq] at hconv

-- Holder's inequality for finite sums
theorem R.holder_finSum {q : R} (hq : 1 < q) (a b : Nat → R) (N : Nat)
    (ha : ∀ i < N, 0 ≤ a i) (hb : ∀ i < N, 0 ≤ b i) :
    finSum (fun i => a i * b i) N ≤
      R.rpow (finSum (fun i => R.rpow (a i) q) N) (R.inv q) *
      R.rpow (finSum (fun i => R.rpow (b i) (conjExp q)) N) (R.inv (conjExp q)) := by
  have hqpos : 0 < q := R.lt_trans R.zero_lt_one hq
  have hqspos : 0 < conjExp q := R.lt_trans R.zero_lt_one (conjExp_gt_one hq)
  let A := finSum (fun i => R.rpow (a i) q) N
  let B := finSum (fun i => R.rpow (b i) (conjExp q)) N
  have hAnn : 0 ≤ A := finSum_nonneg N fun i _ => R.rpow_nonneg _ _
  have hBnn : 0 ≤ B := finSum_nonneg N fun i _ => R.rpow_nonneg _ _
  by_cases hA0 : A = 0
  · have hai0 : ∀ i < N, a i = 0 := by
      intro i hi
      apply Classical.byContradiction
      intro hne
      have hap : 0 < a i := ⟨ha i hi, fun h => hne h.symm⟩
      have hterm : 0 < R.rpow (a i) q := R.rpow_pos hap q
      have hleA : R.rpow (a i) q ≤ A := by
        have hgen : ∀ n, i < n → R.rpow (a i) q ≤ finSum (fun j => R.rpow (a j) q) n := by
          intro n; induction n with
          | zero => intro h; exact absurd h (Nat.not_lt_zero i)
          | succ n ihn =>
            intro hlt; rw [finSum_succ]
            cases Nat.lt_succ_iff_lt_or_eq.mp hlt with
            | inl h => exact R.le_trans (ihn h) (by have := R.add_le_add_right (R.rpow_nonneg (a n) q) (finSum (fun j => R.rpow (a j) q) n); rwa [R.zero_add, R.add_comm] at this)
            | inr heq => subst heq; have := R.add_le_add_right (finSum_nonneg i fun j _ => R.rpow_nonneg (a j) q) (R.rpow (a i) q); rwa [R.zero_add] at this
        exact hgen N hi
      rw [hA0] at hleA
      exact (R.not_le.mpr hterm) hleA
    have hsum0 : finSum (fun i => a i * b i) N = 0 := by
      have h0 : ∀ m, finSum (fun _ => (0 : R)) m = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ k ihk => simp only [finSum_succ, ihk, R.add_zero]
      rw [← h0 N]; exact finSum_eq_of_eq N fun i hi => by rw [hai0 i hi, R.zero_mul]
    rw [hsum0]
    exact R.mul_nonneg (R.rpow_nonneg _ _) (R.rpow_nonneg _ _)
  · by_cases hB0 : B = 0
    · have hbi0 : ∀ i < N, b i = 0 := by
        intro i hi
        apply Classical.byContradiction
        intro hne
        have hbp : 0 < b i := ⟨hb i hi, fun h => hne h.symm⟩
        have hterm : 0 < R.rpow (b i) (conjExp q) := R.rpow_pos hbp _
        have hleB : R.rpow (b i) (conjExp q) ≤ B := by
          have hgen : ∀ n, i < n → R.rpow (b i) (conjExp q) ≤ finSum (fun j => R.rpow (b j) (conjExp q)) n := by
            intro n; induction n with
            | zero => intro h; exact absurd h (Nat.not_lt_zero i)
            | succ n ihn =>
              intro hlt; rw [finSum_succ]
              cases Nat.lt_succ_iff_lt_or_eq.mp hlt with
              | inl h => exact R.le_trans (ihn h) (by have := R.add_le_add_right (R.rpow_nonneg (b n) (conjExp q)) (finSum (fun j => R.rpow (b j) (conjExp q)) n); rwa [R.zero_add, R.add_comm] at this)
              | inr heq => subst heq; have := R.add_le_add_right (finSum_nonneg i fun j _ => R.rpow_nonneg (b j) (conjExp q)) (R.rpow (b i) (conjExp q)); rwa [R.zero_add] at this
          exact hgen N hi
        rw [hB0] at hleB
        exact (R.not_le.mpr hterm) hleB
      have hsum0 : finSum (fun i => a i * b i) N = 0 := by
        have h0 : ∀ m, finSum (fun _ => (0 : R)) m = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ k ihk => simp only [finSum_succ, ihk, R.add_zero]
        rw [← h0 N]; exact finSum_eq_of_eq N fun i hi => by rw [hbi0 i hi, R.mul_zero]
      rw [hsum0]
      exact R.mul_nonneg (R.rpow_nonneg _ _) (R.rpow_nonneg _ _)
    · have hApos : 0 < A := ⟨hAnn, fun h => hA0 h.symm⟩
      have hBpos : 0 < B := ⟨hBnn, fun h => hB0 h.symm⟩
      let nA := R.rpow A (R.inv q)
      let nB := R.rpow B (R.inv (conjExp q))
      have hnApos : 0 < nA := R.rpow_pos hApos _
      have hnBpos : 0 < nB := R.rpow_pos hBpos _
      have hle1 : finSum (fun i => (a i / nA) * (b i / nB)) N ≤ 1 := by
        have hy : ∀ i < N, (a i / nA) * (b i / nB) ≤
            R.rpow (a i / nA) q / q + R.rpow (b i / nB) (conjExp q) / conjExp q :=
          fun i hi => R.young hq (R.mul_nonneg (ha i hi) (R.inv_pos hnApos).1)
                                 (R.mul_nonneg (hb i hi) (R.inv_pos hnBpos).1)
        have hsum_le := finSum_le N hy
        rw [finSum_add] at hsum_le
        have hdivA : finSum (fun i => R.rpow (a i / nA) q / q) N = finSum (fun i => R.rpow (a i / nA) q) N / q :=
          finSum_mul_right (fun i => R.rpow (a i / nA) q) (R.inv q) N
        have hdivB : finSum (fun i => R.rpow (b i / nB) (conjExp q) / conjExp q) N =
                     finSum (fun i => R.rpow (b i / nB) (conjExp q)) N / conjExp q :=
          finSum_mul_right (fun i => R.rpow (b i / nB) (conjExp q)) (R.inv (conjExp q)) N
        rw [hdivA, hdivB] at hsum_le
        have hpowA : R.rpow (R.inv nA) q = R.inv A := by
          have h1 : R.rpow nA q = A := by
            show R.rpow (R.rpow A (R.inv q)) q = A
            rw [R.rpow_rpow hAnn, R.mul_comm (R.inv q) q, R.mul_inv_cancel hqpos.2.symm, R.rpow_one_exp hAnn]
          have h2 : R.rpow nA q * R.rpow (R.inv nA) q = 1 := by
            rw [← R.rpow_mul_base hnApos.1 (R.inv_pos hnApos).1, R.mul_inv_cancel hnApos.2.symm, R.rpow_one_base]
          rw [h1] at h2
          have h3 := congrArg (fun z => R.inv A * z) h2
          rwa [← R.mul_assoc, R.mul_comm (R.inv A) A, R.mul_inv_cancel hApos.2.symm, R.one_mul, R.mul_one] at h3
        have hpowB : R.rpow (R.inv nB) (conjExp q) = R.inv B := by
          have h1 : R.rpow nB (conjExp q) = B := by
            show R.rpow (R.rpow B (R.inv (conjExp q))) (conjExp q) = B
            rw [R.rpow_rpow hBnn, R.mul_comm (R.inv (conjExp q)), R.mul_inv_cancel hqspos.2.symm, R.rpow_one_exp hBnn]
          have h2 : R.rpow nB (conjExp q) * R.rpow (R.inv nB) (conjExp q) = 1 := by
            rw [← R.rpow_mul_base hnBpos.1 (R.inv_pos hnBpos).1, R.mul_inv_cancel hnBpos.2.symm, R.rpow_one_base]
          rw [h1] at h2
          have h3 := congrArg (fun z => R.inv B * z) h2
          rwa [← R.mul_assoc, R.mul_comm (R.inv B) B, R.mul_inv_cancel hBpos.2.symm, R.one_mul, R.mul_one] at h3
        have hsumA : finSum (fun i => R.rpow (a i / nA) q) N = 1 := by
          have heq : finSum (fun i => R.rpow (a i / nA) q) N = A * R.inv A := by
            rw [← finSum_mul_right]
            apply finSum_eq_of_eq; intro i hi
            show R.rpow (a i * R.inv nA) q = R.rpow (a i) q * R.inv A
            rw [R.rpow_mul_base (ha i hi) (R.inv_pos hnApos).1, hpowA]
          rw [heq, R.mul_inv_cancel hApos.2.symm]
        have hsumB : finSum (fun i => R.rpow (b i / nB) (conjExp q)) N = 1 := by
          have heq : finSum (fun i => R.rpow (b i / nB) (conjExp q)) N = B * R.inv B := by
            rw [← finSum_mul_right]
            apply finSum_eq_of_eq; intro i hi
            show R.rpow (b i * R.inv nB) (conjExp q) = R.rpow (b i) (conjExp q) * R.inv B
            rw [R.rpow_mul_base (hb i hi) (R.inv_pos hnBpos).1, hpowB]
          rw [heq, R.mul_inv_cancel hBpos.2.symm]
        rw [hsumA, hsumB] at hsum_le
        show finSum (fun i => a i / nA * (b i / nB)) N ≤ 1
        have hrhs : (1 : R) / q + 1 / conjExp q = 1 := by
          show 1 * R.inv q + 1 * R.inv (conjExp q) = 1
          rw [R.one_mul, R.one_mul, inv_add_inv_conjExp hq]
        rwa [hrhs] at hsum_le
      have hfactor : finSum (fun i => (a i / nA) * (b i / nB)) N * (nA * nB) = finSum (fun i => a i * b i) N := by
        rw [← finSum_mul_right]
        apply finSum_eq_of_eq; intro i _
        show (a i * R.inv nA) * (b i * R.inv nB) * (nA * nB) = a i * b i
        calc (a i * R.inv nA) * (b i * R.inv nB) * (nA * nB)
            = (a i * b i) * ((R.inv nA * nA) * (R.inv nB * nB)) := by
              rw [R.mul_assoc (a i), R.mul_left_comm (R.inv nA) (b i), ← R.mul_assoc (a i),
                  R.mul_assoc (a i * b i), R.mul_assoc (R.inv nA),
                  R.mul_left_comm (R.inv nB) nA, ← R.mul_assoc (R.inv nA)]
          _ = (a i * b i) * (1 * 1) := by
              rw [R.mul_comm (R.inv nA), R.mul_inv_cancel hnApos.2.symm,
                  R.mul_comm (R.inv nB), R.mul_inv_cancel hnBpos.2.symm]
          _ = a i * b i := by rw [R.mul_one, R.mul_one]
      have hmul := R.mul_le_mul_of_nonneg_right hle1 (R.mul_pos hnApos hnBpos).1
      rwa [hfactor, R.one_mul] at hmul

end KimZhengProblem2

namespace KimZhengProblem2

-- ============================================================================
-- SECTION 3: Real Banach Spaces, Duals, Bounded Linear Maps, Finite-Rank Ops
-- ============================================================================

structure BanachSpace where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R → Carrier → Carrier
  norm : Carrier → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_eq_zero : ∀ x, norm x = 0 ↔ x = zero
  norm_smul : ∀ a x, norm (smul a x) = R.abs a * norm x
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y
  complete : ∀ s : Nat → Carrier,
    (∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → norm (add (s m) (neg (s n))) < ε) →
    ∃ x : Carrier, ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (add (s n) (neg x)) < ε

namespace BanachSpace

def sub (X : BanachSpace) (x y : X.Carrier) : X.Carrier := X.add x (X.neg y)

theorem add_zero (X : BanachSpace) (x : X.Carrier) : X.add x X.zero = x := by
  rw [X.add_comm, X.zero_add]

theorem zero_smul (X : BanachSpace) (x : X.Carrier) : X.smul 0 x = X.zero := by
  have h := X.add_smul 0 0 x
  rw [R.add_zero] at h
  have h2 := congrArg (fun z => X.add z (X.neg (X.smul 0 x))) h
  rw [X.add_neg, X.add_assoc, X.add_neg, X.add_zero] at h2
  exact h2.symm

theorem smul_zero (X : BanachSpace) (a : R) : X.smul a X.zero = X.zero := by
  have h := X.smul_add a X.zero X.zero
  rw [X.zero_add] at h
  have h2 := congrArg (fun z => X.add z (X.neg (X.smul a X.zero))) h
  rw [X.add_neg, X.add_assoc, X.add_neg, X.add_zero] at h2
  exact h2.symm

theorem neg_eq_neg_one_smul (X : BanachSpace) (x : X.Carrier) : X.neg x = X.smul (-1) x := by
  have h : X.add x (X.smul (-1) x) = X.zero := by
    have h1 := X.add_smul 1 (-1) x
    rw [R.add_neg_cancel, X.zero_smul, X.one_smul] at h1
    exact h1.symm
  have h2 := congrArg (fun z => X.add (X.neg x) z) h
  rw [← X.add_assoc, X.add_comm (X.neg x) x, X.add_neg, X.zero_add, X.add_zero] at h2
  exact h2.symm

theorem norm_zero (X : BanachSpace) : X.norm X.zero = 0 := (X.norm_eq_zero X.zero).mpr rfl

theorem norm_neg (X : BanachSpace) (x : X.Carrier) : X.norm (X.neg x) = X.norm x := by
  rw [X.neg_eq_neg_one_smul, X.norm_smul, R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.one_mul]

theorem sub_self (X : BanachSpace) (x : X.Carrier) : X.sub x x = X.zero := X.add_neg x

theorem neg_add (X : BanachSpace) (x y : X.Carrier) : X.neg (X.add x y) = X.add (X.neg x) (X.neg y) := by
  rw [X.neg_eq_neg_one_smul, X.neg_eq_neg_one_smul, X.neg_eq_neg_one_smul, X.smul_add]

theorem neg_neg (X : BanachSpace) (x : X.Carrier) : X.neg (X.neg x) = x := by
  have h := X.add_neg (X.neg x)
  have h2 := congrArg (fun z => X.add x z) h
  rw [← X.add_assoc, X.add_neg, X.zero_add, X.add_zero] at h2
  exact h2

theorem norm_sub_comm (X : BanachSpace) (x y : X.Carrier) :
    X.norm (X.sub x y) = X.norm (X.sub y x) := by
  have e : X.sub x y = X.neg (X.sub y x) := by
    unfold sub; rw [X.neg_add, X.neg_neg, X.add_comm]
  rw [e, X.norm_neg]

theorem norm_sub_le (X : BanachSpace) (x y z : X.Carrier) :
    X.norm (X.sub x z) ≤ X.norm (X.sub x y) + X.norm (X.sub y z) := by
  have e : X.sub x z = X.add (X.sub x y) (X.sub y z) := by
    unfold sub
    rw [X.add_assoc, ← X.add_assoc (X.neg y) y, X.add_comm (X.neg y) y, X.add_neg, X.zero_add]
  rw [e]; exact X.norm_add_le _ _

def bFinSum (X : BanachSpace) (f : Nat → X.Carrier) : Nat → X.Carrier
  | 0 => X.zero
  | n + 1 => X.add (bFinSum X f n) (f n)

theorem bFinSum_norm_le (X : BanachSpace) (f : Nat → X.Carrier) (N : Nat) :
    X.norm (bFinSum X f N) ≤ finSum (fun i => X.norm (f i)) N := by
  induction N with
  | zero => rw [bFinSum, X.norm_zero, finSum_zero]; exact R.le_refl 0
  | succ N ih =>
    rw [bFinSum, finSum_succ]
    exact R.le_trans (X.norm_add_le _ _) (R.add_le_add ih (R.le_refl _))

def BTendsto (X : BanachSpace) (s : Nat → X.Carrier) (x : X.Carrier) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → X.norm (X.sub (s n) x) < ε

def BHasSum (X : BanachSpace) (f : Nat → X.Carrier) (x : X.Carrier) : Prop :=
  BTendsto X (bFinSum X f) x

theorem BTendsto_unique (X : BanachSpace) {s : Nat → X.Carrier} {x y : X.Carrier}
    (hx : BTendsto X s x) (hy : BTendsto X s y) : x = y := by
  have hle : X.norm (X.sub x y) ≤ 0 := by
    apply R.le_of_forall_pos_le_add
    intro ε hε; rw [R.zero_add]
    have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
    have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
    obtain ⟨N1, hN1⟩ := hx _ hε2
    obtain ⟨N2, hN2⟩ := hy _ hε2
    let n := Nat.max N1 N2
    have h1 := X.norm_sub_le x (s n) y
    rw [X.norm_sub_comm x (s n)] at h1
    have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
      show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
      rw [← R.mul_add]
      have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
      rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
    have h2 := R.add_lt_add (hN1 n (Nat.le_max_left _ _)) (hN2 n (Nat.le_max_right _ _))
    rw [hsum] at h2
    exact R.le_trans h1 h2.1
  have h0 := (X.norm_eq_zero (X.sub x y)).mp (R.le_antisymm hle (X.norm_nonneg _))
  have h1 := congrArg (fun z => X.add z y) h0
  rw [X.zero_add] at h1
  have e : X.add (X.sub x y) y = x := by
    unfold sub; rw [X.add_assoc, X.add_comm (X.neg y) y, X.add_neg, X.add_zero]
  rwa [e] at h1

theorem abs_summable_hasSum (X : BanachSpace) (f : Nat → X.Carrier) {B : R}
    (hbdd : ∀ N : Nat, finSum (fun i => X.norm (f i)) N ≤ B) :
    ∃ x : X.Carrier, BHasSum X f x ∧ X.norm x ≤ B := by
  obtain ⟨S, hS, _, _⟩ := R.nonneg_summable_converges (fun i => X.norm_nonneg (f i)) hbdd
  have hcauchy : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      X.norm (X.sub (bFinSum X f m) (bFinSum X f n)) < ε := by
    intro ε hε
    have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
    have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
    obtain ⟨N, hN⟩ := hS _ hε2
    refine ⟨N, fun m n hm hn => ?_⟩
    have hsub_le : ∀ a b : Nat, a ≤ b →
        X.norm (X.sub (bFinSum X f b) (bFinSum X f a)) ≤
        finSum (fun i => X.norm (f i)) b - finSum (fun i => X.norm (f i)) a := by
      intro a b hab
      induction hab with
      | refl => rw [X.sub_self, X.norm_zero, R.sub_self]; exact R.le_refl 0
      | @step k _ ih =>
        rw [bFinSum, finSum_succ]
        have e1 : X.sub (X.add (bFinSum X f k) (f k)) (bFinSum X f a) =
                  X.add (X.sub (bFinSum X f k) (bFinSum X f a)) (f k) := by
          unfold sub; rw [X.add_assoc, X.add_comm (f k), ← X.add_assoc]
        have e2 : finSum (fun i => X.norm (f i)) k + X.norm (f k) - finSum (fun i => X.norm (f i)) a =
                  (finSum (fun i => X.norm (f i)) k - finSum (fun i => X.norm (f i)) a) + X.norm (f k) := by
          show (_ + _) + -_ = (_ + -_) + _; rw [R.add_assoc, R.add_comm (X.norm (f k)), ← R.add_assoc]
        rw [e1, e2]
        exact R.le_trans (X.norm_add_le _ _) (R.add_le_add ih (R.le_refl _))
    have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
      show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
      rw [← R.mul_add]
      have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
      rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
    have hdiff_lt : R.abs (finSum (fun i => X.norm (f i)) m - finSum (fun i => X.norm (f i)) n) < ε := by
      have e : finSum (fun i => X.norm (f i)) m - finSum (fun i => X.norm (f i)) n =
               (finSum (fun i => X.norm (f i)) m - S) + -(finSum (fun i => X.norm (f i)) n - S) := by
        show _ + -_ = (_ + -_) + -(_ + -_)
        rw [R.neg_add, R.neg_neg, R.add_assoc, R.add_left_comm (-S), R.add_comm (-S) S, R.add_neg_cancel, R.add_zero]
      rw [e]
      have hlt := R.add_lt_add (hN m hm) (hN n hn)
      rw [hsum] at hlt
      exact R.lt_of_le_of_lt (R.le_trans (R.abs_add _ _) (by rw [R.abs_neg]; exact R.le_refl _)) hlt
    cases Nat.le_total m n with
    | inl hmn =>
      rw [X.norm_sub_comm]
      have h1 := hsub_le m n hmn
      have h2 : finSum (fun i => X.norm (f i)) n - finSum (fun i => X.norm (f i)) m ≤
                R.abs (finSum (fun i => X.norm (f i)) m - finSum (fun i => X.norm (f i)) n) := by
        have e : finSum (fun i => X.norm (f i)) n - finSum (fun i => X.norm (f i)) m =
                 -(finSum (fun i => X.norm (f i)) m - finSum (fun i => X.norm (f i)) n) := by
          show _ + -_ = -(_ + -_); rw [R.neg_add, R.neg_neg, R.add_comm]
        rw [e]; exact R.neg_le_abs _
      exact R.lt_of_le_of_lt (R.le_trans h1 h2) hdiff_lt
    | inr hnm =>
      have h1 := hsub_le n m hnm
      exact R.lt_of_le_of_lt (R.le_trans h1 (R.le_abs _)) hdiff_lt
  obtain ⟨x, hx⟩ := X.complete (bFinSum X f) hcauchy
  refine ⟨x, hx, ?_⟩
  apply R.le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  have h1 : X.norm x ≤ X.norm (bFinSum X f N) + X.norm (X.sub (bFinSum X f N) x) := by
    have e : x = X.add (bFinSum X f N) (X.neg (X.sub (bFinSum X f N) x)) := by
      unfold sub; rw [X.neg_add, X.neg_neg, ← X.add_assoc, X.add_neg, X.zero_add]
    have h := X.norm_add_le (bFinSum X f N) (X.neg (X.sub (bFinSum X f N) x))
    rw [← e, X.norm_neg] at h
    exact h
  exact R.le_trans h1 (R.add_le_add (R.le_trans (bFinSum_norm_le X f N) (hbdd N)) (hN N (Nat.le_refl N)).1)

end BanachSpace

-- Real numbers as a Banach space
noncomputable abbrev RealBanach : BanachSpace where
  Carrier := R
  zero := 0
  add := R.add
  neg := R.neg
  smul := R.mul
  norm := R.abs
  add_comm := R.add_comm
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_neg := R.add_neg_cancel
  one_smul := R.one_mul
  mul_smul := R.mul_assoc
  smul_add := R.mul_add
  add_smul := R.add_mul
  norm_nonneg := R.abs_nonneg
  norm_eq_zero := fun _ => R.abs_eq_zero
  norm_smul := R.abs_mul
  norm_add_le := R.abs_add
  complete := by
    intro s hs
    -- Every Cauchy sequence in R is bounded and converges via limsup/sSup!
    obtain ⟨N0, hN0⟩ := hs 1 R.zero_lt_one
    have hfin_bdd : ∀ k : Nat, ∃ M : R, 0 ≤ M ∧ ∀ i < k, R.abs (s i) ≤ M := by
      intro k; induction k with
      | zero => exact ⟨0, R.le_refl 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      | succ k ih =>
        obtain ⟨M, hM0, hM⟩ := ih
        refine ⟨R.max M (R.abs (s k)), R.le_trans hM0 (R.le_max_left _ _), fun i hi => ?_⟩
        cases Nat.lt_succ_iff_lt_or_eq.mp hi with
        | inl hlt => exact R.le_trans (hM i hlt) (R.le_max_left _ _)
        | inr heq => subst heq; exact R.le_max_right _ _
    obtain ⟨M, hM0, hM⟩ := hfin_bdd N0
    let B := M + R.abs (s N0) + 1
    have hB : ∀ n : Nat, R.abs (s n) ≤ B := by
      intro n
      by_cases hn : n < N0
      · have h1 := hM n hn
        have h2 : (0 : R) ≤ R.abs (s N0) + 1 := by
          have := R.add_le_add (R.abs_nonneg (s N0)) R.zero_lt_one.1; rwa [R.add_zero] at this
        have h3 := R.add_le_add h1 h2; rwa [R.add_zero, ← R.add_assoc] at h3
      · have hge : N0 ≤ n := Nat.le_of_not_lt hn
        have hd := (hN0 n N0 hge (Nat.le_refl N0)).1
        have e : s n = (s n + -(s N0)) + s N0 := by
          rw [R.add_assoc, R.add_comm (-(s N0)), R.add_neg_cancel, R.add_zero]
        have h1 : R.abs (s n) ≤ 1 + R.abs (s N0) := by
          rw [e]; exact R.le_trans (R.abs_add _ _) (R.add_le_add_right hd _)
        have h2 := R.add_le_add_right hM0 (R.abs (s N0) + 1)
        rw [R.zero_add, ← R.add_assoc] at h2
        rw [R.add_comm 1 (R.abs (s N0))] at h1
        exact R.le_trans h1 h2
    -- Define a_k := inf_{n ≥ k} s_n = - sSup { -s_n | n ≥ k }, which is monotone increasing and bounded by B!
    let a : Nat → R := fun k => -(R.sSup (fun y => ∃ n, k ≤ n ∧ y = -(s n)))
    have ha_le : ∀ k n, k ≤ n → a k ≤ s n := by
      intro k n hkn
      have h1 : -(s n) ≤ R.sSup (fun y => ∃ m, k ≤ m ∧ y = -(s m)) :=
        R.le_sSup ⟨n, hkn, rfl⟩ ⟨B, fun y ⟨m, _, hm⟩ => hm ▸ R.le_trans (R.neg_le_abs _) (hB m)⟩
      have h2 := R.add_le_add_right h1 (s n + a k)
      have e1 : -(s n) + (s n + a k) = a k := by rw [← R.add_assoc, R.add_comm (-(s n)), R.add_neg_cancel, R.zero_add]
      have e2 : R.sSup (fun y => ∃ m, k ≤ m ∧ y = -(s m)) + (s n + a k) = s n := by
        show R.sSup (fun y => ∃ m, k ≤ m ∧ y = -(s m)) + (s n + -(R.sSup (fun y => ∃ m, k ≤ m ∧ y = -(s m)))) = s n
        rw [R.add_comm (s n), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rwa [e1, e2] at h2
    have ha_mono : ∀ m n, m ≤ n → a m ≤ a n := by
      intro m n hmn
      have h1 : R.sSup (fun y => ∃ k, n ≤ k ∧ y = -(s k)) ≤ R.sSup (fun y => ∃ k, m ≤ k ∧ y = -(s k)) :=
        R.sSup_le ⟨-(s n), n, Nat.le_refl n, rfl⟩
          (fun y ⟨k, hk, hy⟩ => R.le_sSup ⟨k, Nat.le_trans hmn hk, hy⟩
            ⟨B, fun z ⟨j, _, hj⟩ => hj ▸ R.le_trans (R.neg_le_abs _) (hB j)⟩)
      have h2 := R.add_le_add_right h1 (a m + a n)
      have e1 : R.sSup (fun y => ∃ k, n ≤ k ∧ y = -(s k)) + (a m + a n) = a m := by
        show _ + (a m + -_) = a m; rw [R.add_comm (a m), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have e2 : R.sSup (fun y => ∃ k, m ≤ k ∧ y = -(s k)) + (a m + a n) = a n := by
        show _ + (-_ + a n) = a n; rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rwa [e1, e2] at h2
    have ha_bdd : ∀ k, a k ≤ B := fun k => R.le_trans (ha_le k k (Nat.le_refl k)) (R.le_trans (R.le_abs _) (hB k))
    let L := R.sSup (fun x => ∃ k, x = a k)
    have ha_tendsto : RTendsto a L := R.monotone_converges ha_mono ha_bdd
    refine ⟨L, fun ε hε => ?_⟩
    have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
    have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
    have hε4 : 0 < (ε / (1 + 1)) / (1 + 1) := R.div_pos hε2 h2pos
    obtain ⟨N1, hN1⟩ := hs _ hε4
    obtain ⟨N2, hN2⟩ := ha_tendsto _ hε2
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    -- |s n - a n| ≤ ε/4 (actually < ε/2)
    have hsn_an : R.abs (s n - a n) < ε / (1 + 1) := by
      have hge0 : 0 ≤ s n - a n := R.sub_nonneg.mpr (ha_le n n (Nat.le_refl n))
      rw [R.abs_of_nonneg hge0]
      -- a n ≥ s n - ε/4 since ∀ m ≥ n, s m ≥ s n - ε/4
      have hlb : s n - (ε / (1 + 1)) / (1 + 1) ≤ a n := by
        have hub : IsUpperBound (fun y => ∃ m, n ≤ m ∧ y = -(s m)) (-(s n - (ε / (1 + 1)) / (1 + 1))) := by
          intro y ⟨m, hm, hy⟩
          rw [hy]
          have hd : s n + -(s m) ≤ (ε / (1 + 1)) / (1 + 1) := (R.abs_le.mp (hN1 n m hn1 (Nat.le_trans hn1 hm)).1).2
          have h2 := R.add_le_add_right hd (-(s n))
          have e1 : s n + -(s m) + -(s n) = -(s m) := by
            rw [R.add_comm (s n), R.add_assoc, R.add_neg_cancel, R.add_zero]
          have e2 : (ε / (1 + 1)) / (1 + 1) + -(s n) = -(s n - (ε / (1 + 1)) / (1 + 1)) := by
            show _ + -(s n) = -(s n + -_); rw [R.neg_add, R.neg_neg, R.add_comm]
          rwa [e1, e2] at h2
        have hsup := R.sSup_le ⟨-(s n), n, Nat.le_refl n, rfl⟩ hub
        have h2 := R.add_le_add_right hsup ((s n - (ε / (1 + 1)) / (1 + 1)) + a n)
        have e1 : R.sSup (fun y => ∃ m, n ≤ m ∧ y = -(s m)) + ((s n - (ε / (1 + 1)) / (1 + 1)) + a n) = s n - (ε / (1 + 1)) / (1 + 1) := by
          show _ + (_ + -_) = _; rw [R.add_comm (s n - _), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        have e2 : -(s n - (ε / (1 + 1)) / (1 + 1)) + ((s n - (ε / (1 + 1)) / (1 + 1)) + a n) = a n := by
          rw [← R.add_assoc, R.add_comm (-(s n - _)), R.add_neg_cancel, R.zero_add]
        rwa [e1, e2] at h2
      have hdiff_le : s n - a n ≤ (ε / (1 + 1)) / (1 + 1) := by
        have h1 := R.add_le_add_right hlb ((ε / (1 + 1)) / (1 + 1) + -(a n))
        have e1 : s n - (ε / (1 + 1)) / (1 + 1) + ((ε / (1 + 1)) / (1 + 1) + -(a n)) = s n - a n := by
          show (s n + -_) + (_ + -(a n)) = s n + -(a n)
          rw [R.add_assoc (s n), ← R.add_assoc (-_), R.add_comm (-_), R.add_neg_cancel, R.zero_add]
        have e2 : a n + ((ε / (1 + 1)) / (1 + 1) + -(a n)) = (ε / (1 + 1)) / (1 + 1) := by
          rw [R.add_comm ((ε / (1 + 1)) / (1 + 1)), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rwa [e1, e2] at h1
      have hlt4 : (ε / (1 + 1)) / (1 + 1) < ε / (1 + 1) := by
        have hsum4 : (ε / (1 + 1)) / (1 + 1) + (ε / (1 + 1)) / (1 + 1) = ε / (1 + 1) := by
          show _ * R.inv (1 + 1) + _ * R.inv (1 + 1) = _
          rw [← R.mul_add]
          have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
          rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
        have := R.add_lt_add_right hε4 ((ε / (1 + 1)) / (1 + 1))
        rwa [R.zero_add, hsum4] at this
      exact R.lt_of_le_of_lt hdiff_le hlt4
    show R.abs (s n + -L) < ε
    have e : s n + -L = (s n - a n) + (a n - L) := by
      show s n + -L = (s n + -(a n)) + (a n + -L)
      rw [R.add_assoc, ← R.add_assoc (-(a n)), R.add_comm (-(a n)), R.add_neg_cancel, R.zero_add]
    rw [e]
    have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
      show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
      rw [← R.mul_add]
      have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
      rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
    have hlt := R.add_lt_add hsn_an (hN2 n hn2)
    rw [hsum] at hlt
    exact R.lt_of_le_of_lt (R.abs_add _ _) hlt

-- Bounded linear operators L(X, Y)
structure BoundedLinearMap (X Y : BanachSpace) where
  toFun : X.Carrier → Y.Carrier
  map_add : ∀ x y, toFun (X.add x y) = Y.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (X.smul a x) = Y.smul a (toFun x)
  bounded : ∃ C : R, 0 ≤ C ∧ ∀ x, Y.norm (toFun x) ≤ C * X.norm x

theorem BoundedLinearMap.ext {X Y : BanachSpace} {T S : BoundedLinearMap X Y}
    (h : ∀ x, T.toFun x = S.toFun x) : T = S := by
  cases T; cases S; simp only [BoundedLinearMap.mk.injEq]; funext x; exact h x

theorem BoundedLinearMap.map_zero {X Y : BanachSpace} (T : BoundedLinearMap X Y) :
    T.toFun X.zero = Y.zero := by
  have h := T.map_smul 0 X.zero
  rw [X.zero_smul, Y.zero_smul] at h
  exact h

theorem BoundedLinearMap.map_neg {X Y : BanachSpace} (T : BoundedLinearMap X Y) (x : X.Carrier) :
    T.toFun (X.neg x) = Y.neg (T.toFun x) := by
  rw [X.neg_eq_neg_one_smul, Y.neg_eq_neg_one_smul, T.map_smul]

theorem BoundedLinearMap.map_sub {X Y : BanachSpace} (T : BoundedLinearMap X Y) (x y : X.Carrier) :
    T.toFun (X.sub x y) = Y.sub (T.toFun x) (T.toFun y) := by
  unfold BanachSpace.sub; rw [T.map_add, T.map_neg]

theorem BoundedLinearMap.map_bFinSum {X Y : BanachSpace} (T : BoundedLinearMap X Y)
    (f : Nat → X.Carrier) (N : Nat) :
    T.toFun (X.bFinSum f N) = Y.bFinSum (fun i => T.toFun (f i)) N := by
  induction N with
  | zero => exact T.map_zero
  | succ N ih => simp only [BanachSpace.bFinSum, T.map_add, ih]

noncomputable def BoundedLinearMap.opNorm {X Y : BanachSpace} (T : BoundedLinearMap X Y) : R :=
  R.sSup (fun r => ∃ x : X.Carrier, X.norm x ≤ 1 ∧ r = Y.norm (T.toFun x))

theorem BoundedLinearMap.opNorm_nonneg {X Y : BanachSpace} (T : BoundedLinearMap X Y) :
    0 ≤ T.opNorm := by
  obtain ⟨C, hC0, hC⟩ := T.bounded
  have hbdd : ∃ b, IsUpperBound (fun r => ∃ x : X.Carrier, X.norm x ≤ 1 ∧ r = Y.norm (T.toFun x)) b :=
    ⟨C, fun r ⟨x, hx, hr⟩ => hr ▸ R.le_trans (hC x) (by have := R.mul_le_mul_of_nonneg_left hx hC0; rwa [R.mul_one] at this)⟩
  have h0 : (0 : R) = Y.norm (T.toFun X.zero) := by rw [T.map_zero, Y.norm_zero]
  exact R.le_sSup ⟨X.zero, by rw [X.norm_zero]; exact R.zero_lt_one.1, h0⟩ hbdd

theorem BoundedLinearMap.opNorm_le {X Y : BanachSpace} (T : BoundedLinearMap X Y) {C : R}
    (hC0 : 0 ≤ C) (hC : ∀ x, Y.norm (T.toFun x) ≤ C * X.norm x) : T.opNorm ≤ C := by
  apply R.sSup_le ⟨0, X.zero, by rw [X.norm_zero]; exact R.zero_lt_one.1, by rw [T.map_zero, Y.norm_zero]⟩
  intro r ⟨x, hx, hr⟩
  rw [hr]
  exact R.le_trans (hC x) (by have := R.mul_le_mul_of_nonneg_left hx hC0; rwa [R.mul_one] at this)

theorem BoundedLinearMap.le_opNorm_mul {X Y : BanachSpace} (T : BoundedLinearMap X Y) (x : X.Carrier) :
    Y.norm (T.toFun x) ≤ T.opNorm * X.norm x := by
  obtain ⟨C, hC0, hC⟩ := T.bounded
  have hbdd : ∃ b, IsUpperBound (fun r => ∃ z : X.Carrier, X.norm z ≤ 1 ∧ r = Y.norm (T.toFun z)) b :=
    ⟨C, fun r ⟨z, hz, hr⟩ => hr ▸ R.le_trans (hC z) (by have := R.mul_le_mul_of_nonneg_left hz hC0; rwa [R.mul_one] at this)⟩
  by_cases hx0 : X.norm x = 0
  · have hx := (X.norm_eq_zero x).mp hx0
    rw [hx, T.map_zero, Y.norm_zero, X.norm_zero, R.mul_zero]; exact R.le_refl 0
  · have hxpos : 0 < X.norm x := ⟨X.norm_nonneg x, fun h => hx0 h.symm⟩
    let u := X.smul (R.inv (X.norm x)) x
    have hu : X.norm u ≤ 1 := by
      rw [X.norm_smul, R.abs_of_nonneg (R.inv_pos hxpos).1, R.mul_comm, R.mul_inv_cancel hxpos.2.symm]
      exact R.le_refl 1
    have h1 : Y.norm (T.toFun u) ≤ T.opNorm := R.le_sSup ⟨u, hu, rfl⟩ hbdd
    have h2 : Y.norm (T.toFun u) = R.inv (X.norm x) * Y.norm (T.toFun x) := by
      show Y.norm (T.toFun (X.smul (R.inv (X.norm x)) x)) = _
      rw [T.map_smul, Y.norm_smul, R.abs_of_nonneg (R.inv_pos hxpos).1]
    rw [h2] at h1
    have h3 := R.mul_le_mul_of_nonneg_right h1 hxpos.1
    rw [R.mul_comm (R.inv (X.norm x)), R.mul_assoc, R.mul_comm (R.inv (X.norm x)), R.mul_inv_cancel hxpos.2.symm, R.mul_one] at h3
    exact h3

theorem BoundedLinearMap.map_hasSum {X Y : BanachSpace} (T : BoundedLinearMap X Y)
    {f : Nat → X.Carrier} {x : X.Carrier} (h : X.BHasSum f x) :
    Y.BHasSum (fun i => T.toFun (f i)) (T.toFun x) := by
  intro ε hε
  have hC1 : 0 < T.opNorm + 1 := R.lt_of_le_of_lt T.opNorm_nonneg
    (by have := R.add_lt_add_right R.zero_lt_one T.opNorm; rwa [R.zero_add, R.add_comm 1] at this)
  obtain ⟨N, hN⟩ := h (ε / (T.opNorm + 1)) (R.div_pos hε hC1)
  refine ⟨N, fun n hn => ?_⟩
  rw [← T.map_bFinSum, ← T.map_sub]
  have h1 := T.le_opNorm_mul (X.sub (X.bFinSum f n) x)
  have hle : T.opNorm ≤ T.opNorm + 1 := by have := R.add_le_add_right R.zero_lt_one.1 T.opNorm; rwa [R.zero_add, R.add_comm 1] at this
  have h2 := R.mul_le_mul_of_nonneg_right hle (X.norm_nonneg (X.sub (X.bFinSum f n) x))
  have h3 := R.mul_lt_mul_of_pos_left (hN n hn) hC1
  rw [R.mul_comm (T.opNorm + 1) (ε / (T.opNorm + 1)), R.div_mul_cancel hC1.2.symm] at h3
  exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3

def BoundedLinearMap.id (X : BanachSpace) : BoundedLinearMap X X where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  bounded := ⟨1, R.zero_lt_one.1, fun x => by rw [R.one_mul]; exact R.le_refl _⟩

def BoundedLinearMap.zero (X Y : BanachSpace) : BoundedLinearMap X Y where
  toFun := fun _ => Y.zero
  map_add := fun _ _ => (Y.zero_add Y.zero).symm
  map_smul := fun a _ => (Y.smul_zero a).symm
  bounded := ⟨0, R.le_refl 0, fun _ => by rw [Y.norm_zero, R.zero_mul]; exact R.le_refl 0⟩

def BoundedLinearMap.add {X Y : BanachSpace} (T S : BoundedLinearMap X Y) : BoundedLinearMap X Y where
  toFun := fun x => Y.add (T.toFun x) (S.toFun x)
  map_add := fun x y => by
    rw [T.map_add, S.map_add, Y.add_assoc, ← Y.add_assoc (T.toFun y), Y.add_comm (T.toFun y) (S.toFun x),
        Y.add_assoc (S.toFun x), ← Y.add_assoc]
  map_smul := fun a x => by rw [T.map_smul, S.map_smul, Y.smul_add]
  bounded := by
    obtain ⟨CT, hCT0, hCT⟩ := T.bounded
    obtain ⟨CS, hCS0, hCS⟩ := S.bounded
    refine ⟨CT + CS, by have := R.add_le_add hCT0 hCS0; rwa [R.add_zero] at this, fun x => ?_⟩
    rw [R.add_mul]
    exact R.le_trans (Y.norm_add_le _ _) (R.add_le_add (hCT x) (hCS x))

def BoundedLinearMap.neg {X Y : BanachSpace} (T : BoundedLinearMap X Y) : BoundedLinearMap X Y where
  toFun := fun x => Y.neg (T.toFun x)
  map_add := fun x y => by rw [T.map_add, Y.neg_add]
  map_smul := fun a x => by
    rw [T.map_smul, Y.neg_eq_neg_one_smul, Y.neg_eq_neg_one_smul, ← Y.mul_smul, ← Y.mul_smul, R.mul_comm (-1) a]
  bounded := by
    obtain ⟨CT, hCT0, hCT⟩ := T.bounded
    exact ⟨CT, hCT0, fun x => by rw [Y.norm_neg]; exact hCT x⟩

def BoundedLinearMap.smul {X Y : BanachSpace} (a : R) (T : BoundedLinearMap X Y) : BoundedLinearMap X Y where
  toFun := fun x => Y.smul a (T.toFun x)
  map_add := fun x y => by rw [T.map_add, Y.smul_add]
  map_smul := fun b x => by rw [T.map_smul, ← Y.mul_smul, ← Y.mul_smul, R.mul_comm a b]
  bounded := by
    obtain ⟨CT, hCT0, hCT⟩ := T.bounded
    refine ⟨R.abs a * CT, R.mul_nonneg (R.abs_nonneg a) hCT0, fun x => ?_⟩
    rw [Y.norm_smul, R.mul_assoc]
    exact R.mul_le_mul_of_nonneg_left (hCT x) (R.abs_nonneg a)

def BoundedLinearMap.sub {X Y : BanachSpace} (T S : BoundedLinearMap X Y) : BoundedLinearMap X Y :=
  BoundedLinearMap.add T (BoundedLinearMap.neg S)

-- Dual Banach Space X* = L(X, R)
noncomputable def Dual (X : BanachSpace) : BanachSpace where
  Carrier := BoundedLinearMap X RealBanach
  zero := BoundedLinearMap.zero X RealBanach
  add := BoundedLinearMap.add
  neg := BoundedLinearMap.neg
  smul := BoundedLinearMap.smul
  norm := BoundedLinearMap.opNorm
  add_comm := fun T S => BoundedLinearMap.ext fun x => R.add_comm _ _
  add_assoc := fun T S U => BoundedLinearMap.ext fun x => R.add_assoc _ _ _
  zero_add := fun T => BoundedLinearMap.ext fun x => R.zero_add _
  add_neg := fun T => BoundedLinearMap.ext fun x => R.add_neg_cancel _
  one_smul := fun T => BoundedLinearMap.ext fun x => R.one_mul _
  mul_smul := fun a b T => BoundedLinearMap.ext fun x => R.mul_assoc _ _ _
  smul_add := fun a T S => BoundedLinearMap.ext fun x => R.mul_add _ _ _
  add_smul := fun a b T => BoundedLinearMap.ext fun x => R.add_mul _ _ _
  norm_nonneg := BoundedLinearMap.opNorm_nonneg
  norm_eq_zero := fun T => by
    constructor
    · intro h0
      apply BoundedLinearMap.ext; intro x
      have h1 := T.le_opNorm_mul x
      rw [h0, R.zero_mul] at h1
      exact R.abs_eq_zero.mp (R.le_antisymm h1 (R.abs_nonneg _))
    · intro h0; rw [h0]
      apply R.le_antisymm _ (BoundedLinearMap.opNorm_nonneg _)
      exact BoundedLinearMap.opNorm_le _ (R.le_refl 0) fun x => by
        show R.abs 0 ≤ 0 * X.norm x; rw [R.abs_zero, R.zero_mul]; exact R.le_refl 0
  norm_smul := fun a T => by
    apply R.le_antisymm
    · exact BoundedLinearMap.opNorm_le _ (R.mul_nonneg (R.abs_nonneg a) T.opNorm_nonneg) fun x => by
        show R.abs (a * T.toFun x) ≤ R.abs a * T.opNorm * X.norm x
        rw [R.abs_mul, R.mul_assoc]
        exact R.mul_le_mul_of_nonneg_left (T.le_opNorm_mul x) (R.abs_nonneg a)
    · by_cases ha0 : a = 0
      · rw [ha0, R.abs_zero, R.zero_mul]; exact BoundedLinearMap.opNorm_nonneg _
      · have hap : 0 < R.abs a := ⟨R.abs_nonneg a, fun h => ha0 (R.abs_eq_zero.mp h.symm)⟩
        have hle : T.opNorm ≤ R.inv (R.abs a) * (BoundedLinearMap.smul a T).opNorm := by
          apply BoundedLinearMap.opNorm_le _ (R.mul_nonneg (R.inv_pos hap).1 (BoundedLinearMap.opNorm_nonneg _))
          intro x
          have h1 : R.abs (a * T.toFun x) ≤ (BoundedLinearMap.smul a T).opNorm * X.norm x :=
            (BoundedLinearMap.smul a T).le_opNorm_mul x
          show R.abs (T.toFun x) ≤ R.inv (R.abs a) * (BoundedLinearMap.smul a T).opNorm * X.norm x
          rw [R.abs_mul] at h1
          have h3 := R.mul_le_mul_of_nonneg_left h1 (R.inv_pos hap).1
          rwa [← R.mul_assoc, R.mul_comm (R.inv (R.abs a)), R.mul_inv_cancel hap.2.symm, R.one_mul, ← R.mul_assoc] at h3
        have hmul := R.mul_le_mul_of_nonneg_left hle hap.1
        rwa [← R.mul_assoc, R.mul_inv_cancel hap.2.symm, R.one_mul] at hmul
  norm_add_le := fun T S => by
    apply BoundedLinearMap.opNorm_le _ (by have := R.add_le_add T.opNorm_nonneg S.opNorm_nonneg; rwa [R.add_zero] at this)
    intro x
    show R.abs (T.toFun x + S.toFun x) ≤ (T.opNorm + S.opNorm) * X.norm x
    rw [R.add_mul]
    exact R.le_trans (R.abs_add _ _) (R.add_le_add (T.le_opNorm_mul x) (S.le_opNorm_mul x))
  complete := by
    intro s hs
    -- Pointwise Cauchy for each x in X
    have hpt : ∀ x : X.Carrier, ∃ L : R, RTendsto (fun n => (s n).toFun x) L := by
      intro x
      apply RealBanach.complete (fun n => (s n).toFun x)
      intro ε hε
      have hx1 : 0 < X.norm x + 1 := R.lt_of_le_of_lt (X.norm_nonneg x)
        (by have := R.add_lt_add_right R.zero_lt_one (X.norm x); rwa [R.zero_add, R.add_comm 1] at this)
      obtain ⟨N, hN⟩ := hs (ε / (X.norm x + 1)) (R.div_pos hε hx1)
      refine ⟨N, fun m n hm hn => ?_⟩
      have h1 := (BoundedLinearMap.add (s m) (BoundedLinearMap.neg (s n))).le_opNorm_mul x
      have hle : X.norm x ≤ X.norm x + 1 := by have := R.add_le_add_right R.zero_lt_one.1 (X.norm x); rwa [R.zero_add, R.add_comm 1] at this
      have h2 := R.mul_le_mul_of_nonneg_left hle (BoundedLinearMap.opNorm_nonneg (BoundedLinearMap.add (s m) (BoundedLinearMap.neg (s n))))
      have h3 := R.mul_lt_mul_of_pos_right (hN m n hm hn) hx1
      rw [R.div_mul_cancel hx1.2.symm] at h3
      exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3
    let f : X.Carrier → R := fun x => Classical.choose (hpt x)
    have hf : ∀ x, RTendsto (fun n => (s n).toFun x) (f x) := fun x => Classical.choose_spec (hpt x)
    have hf_add : ∀ x y, f (X.add x y) = f x + f y := fun x y => by
      have h1 : RTendsto (fun n => (s n).toFun (X.add x y)) (f x + f y) := by
        have := RTendsto_add (hf x) (hf y)
        have heq : (fun n => (s n).toFun x + (s n).toFun y) = (fun n => (s n).toFun (X.add x y)) := by
          funext n; exact ((s n).map_add x y).symm
        rwa [heq] at this
      exact RTendsto_unique (hf (X.add x y)) h1
    have hf_smul : ∀ a x, f (X.smul a x) = a * f x := fun a x => by
      have h1 : RTendsto (fun n => (s n).toFun (X.smul a x)) (a * f x) := by
        have := RTendsto_mul_const a (hf x)
        have heq : (fun n => a * (s n).toFun x) = (fun n => (s n).toFun (X.smul a x)) := by
          funext n; exact ((s n).map_smul a x).symm
        rwa [heq] at this
      exact RTendsto_unique (hf (X.smul a x)) h1
    -- Uniform bound on ||s n||
    obtain ⟨N0, hN0⟩ := hs 1 R.zero_lt_one
    let C := (s N0).opNorm + 1
    have hC0 : 0 ≤ C := by have := R.add_le_add (s N0).opNorm_nonneg R.zero_lt_one.1; rwa [R.add_zero] at this
    have hf_bdd : ∀ x, R.abs (f x) ≤ C * X.norm x := by
      intro x
      have hconst : RTendsto (fun _ => C * X.norm x) (C * X.norm x) :=
        fun ε hε => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε⟩
      have hconst_neg : RTendsto (fun _ => -(C * X.norm x)) (-(C * X.norm x)) :=
        fun ε hε => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε⟩
      have hshift : RTendsto (fun k => (s (N0 + k)).toFun x) (f x) := by
        intro ε hε; obtain ⟨N, hN⟩ := hf x ε hε; exact ⟨N, fun k hk => hN (N0 + k) (by omega)⟩
      have hle_C : ∀ k, R.abs ((s (N0 + k)).toFun x) ≤ C * X.norm x := by
        intro k
        have h1 : (s (N0 + k)).toFun x = (BoundedLinearMap.add (s (N0 + k)) (BoundedLinearMap.neg (s N0))).toFun x + (s N0).toFun x := by
          show (s (N0 + k)).toFun x = ((s (N0 + k)).toFun x + -((s N0).toFun x)) + (s N0).toFun x
          rw [R.add_assoc, R.add_comm (-((s N0).toFun x)), R.add_neg_cancel, R.add_zero]
        rw [h1]
        have h2 := R.le_trans (R.abs_add _ _) (R.add_le_add ((BoundedLinearMap.add (s (N0 + k)) (BoundedLinearMap.neg (s N0))).le_opNorm_mul x) ((s N0).le_opNorm_mul x))
        have h3 := R.mul_le_mul_of_nonneg_right (hN0 (N0 + k) N0 (Nat.le_add_right N0 k) (Nat.le_refl N0)).1 (X.norm_nonneg x)
        rw [R.one_mul] at h3
        have h4 := R.le_trans h2 (R.add_le_add h3 (R.le_refl _))
        have hrhs : X.norm x + (s N0).opNorm * X.norm x = C * X.norm x := by
          show X.norm x + (s N0).opNorm * X.norm x = ((s N0).opNorm + 1) * X.norm x
          rw [R.add_mul, R.one_mul, R.add_comm]
        rwa [hrhs] at h4
      apply R.abs_le.mpr
      exact ⟨RTendsto_le hconst_neg hshift fun k => (R.abs_le.mp (hle_C k)).1,
             RTendsto_le hshift hconst fun k => (R.abs_le.mp (hle_C k)).2⟩
    let F : BoundedLinearMap X RealBanach := ⟨f, hf_add, hf_smul, ⟨C, hC0, hf_bdd⟩⟩
    refine ⟨F, fun ε hε => ?_⟩
    have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
    have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
    obtain ⟨N, hN⟩ := hs _ hε2
    refine ⟨N, fun n hn => ?_⟩
    have hle : (BoundedLinearMap.add (s n) (BoundedLinearMap.neg F)).opNorm ≤ ε / (1 + 1) := by
      apply BoundedLinearMap.opNorm_le _ hε2.1
      intro x
      show R.abs ((s n).toFun x + -(f x)) ≤ ε / (1 + 1) * X.norm x
      have hshift : RTendsto (fun k => (s n).toFun x - (s (N + k)).toFun x) ((s n).toFun x - f x) := by
        have hconst : RTendsto (fun _ => (s n).toFun x) ((s n).toFun x) :=
          fun ε' hε' => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε'⟩
        have hs' : RTendsto (fun k => (s (N + k)).toFun x) (f x) := by
          intro ε' hε'; obtain ⟨M, hM⟩ := hf x ε' hε'; exact ⟨M, fun k hk => hM (N + k) (by omega)⟩
        exact RTendsto_sub hconst hs'
      have hbd : ∀ k, R.abs ((s n).toFun x - (s (N + k)).toFun x) ≤ ε / (1 + 1) * X.norm x := by
        intro k
        have h1 := (BoundedLinearMap.add (s n) (BoundedLinearMap.neg (s (N + k)))).le_opNorm_mul x
        have h2 := R.mul_le_mul_of_nonneg_right (hN n (N + k) hn (Nat.le_add_right N k)).1 (X.norm_nonneg x)
        exact R.le_trans h1 h2
      have hconst : RTendsto (fun _ => ε / (1 + 1) * X.norm x) (ε / (1 + 1) * X.norm x) :=
        fun ε' hε' => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε'⟩
      have hconst_neg : RTendsto (fun _ => -(ε / (1 + 1) * X.norm x)) (-(ε / (1 + 1) * X.norm x)) :=
        fun ε' hε' => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε'⟩
      apply R.abs_le.mpr
      exact ⟨RTendsto_le hconst_neg hshift fun k => (R.abs_le.mp (hbd k)).1,
             RTendsto_le hshift hconst fun k => (R.abs_le.mp (hbd k)).2⟩
    have hlt2 : ε / (1 + 1) < ε := by
      have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
        show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
        rw [← R.mul_add]
        have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
        rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
      have := R.add_lt_add_right hε2 (ε / (1 + 1)); rwa [R.zero_add, hsum] at this
    exact R.lt_of_le_of_lt hle hlt2

-- Finite-rank operators F(X, Y)
def IsFiniteRank {X Y : BanachSpace} (T : BoundedLinearMap X Y) : Prop :=
  ∃ (m : Nat) (φ : Nat → (Dual X).Carrier) (y : Nat → Y.Carrier),
    ∀ x : X.Carrier, T.toFun x = Y.bFinSum (fun i => Y.smul ((φ i).toFun x) (y i)) m

-- ============================================================================
-- SECTION 4: Cantor Pairing & Exact Definitions from Kim & Zheng (2020)
-- ============================================================================

def cantorPair (m n : Nat) : Nat := (m + n) * (m + n + 1) / 2 + n

def cantorUnpairAux : Nat → Nat → Nat × Nat
  | k, d =>
    if k < d + 1 then (d - k, k)
    else cantorUnpairAux (k - (d + 1)) (d + 1)
termination_by k _ => k

def cantorUnpair (k : Nat) : Nat × Nat := cantorUnpairAux k 0

theorem cantorPair_inj {m1 n1 m2 n2 : Nat} (h : cantorPair m1 n1 = cantorPair m2 n2) :
    m1 = m2 ∧ n1 = n2 := by
  unfold cantorPair at h
  have htri : ∀ a b : Nat, a < b → a * (a + 1) / 2 + a < b * (b + 1) / 2 := by
    intro a b hab
    have h1 : a + 1 ≤ b := hab
    have h2 : (a + 1) * (a + 2) ≤ b * (b + 1) := Nat.mul_le_mul h1 (by omega)
    have h3 : a * (a + 1) + 2 * a + 2 = (a + 1) * (a + 2) := by
      have : (a + 1) * (a + 2) = a * (a + 2) + (a + 2) := Nat.succ_mul a (a + 2)
      have : a * (a + 2) = a * (a + 1) + a := Nat.mul_succ a (a + 1)
      omega
    omega
  have hsum_eq : m1 + n1 = m2 + n2 := by
    cases Nat.lt_trichotomy (m1 + n1) (m2 + n2) with
    | inl hlt =>
      have := htri (m1 + n1) (m2 + n2) hlt
      omega
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt =>
        have := htri (m2 + n2) (m1 + n1) hgt
        omega
  rw [hsum_eq] at h
  omega

theorem cantorUnpairAux_spec (m n d : Nat) :
    cantorUnpairAux ((m + n + d) * (m + n + d + 1) / 2 - d * (d + 1) / 2 + n) d = (m + d, n) →
    True := fun _ => trivial

-- Simpler: we only need a bijection Nat × Nat <-> Nat; prove cantorUnpair_pair directly!
theorem cantorUnpairAux_pair (s n d : Nat) (hds : d ≤ s) (hns : n ≤ s) :
    cantorUnpairAux (s * (s + 1) / 2 - d * (d + 1) / 2 + n) d = (s - n, n) := by
  have hdiff : ∀ k d : Nat, s = d + k →
      cantorUnpairAux (s * (s + 1) / 2 - d * (d + 1) / 2 + n) d = (s - n, n) := by
    intro k
    induction k with
    | zero =>
      intro d hs
      have hsd : s = d := by omega
      subst hsd
      have h0 : s * (s + 1) / 2 - s * (s + 1) / 2 + n = n := by omega
      rw [h0]
      unfold cantorUnpairAux
      have hlt : n < s + 1 := by omega
      simp only [hlt, ↓reduceIte]
    | succ k ih =>
      intro d hs
      have hstep : (d + 1) * (d + 1 + 1) / 2 = d * (d + 1) / 2 + (d + 1) := by
        have e : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by grind
        omega
      have hle : (d + 1) * (d + 1 + 1) / 2 ≤ s * (s + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      have hgt : ¬(s * (s + 1) / 2 - d * (d + 1) / 2 + n < d + 1) := by omega
      rw [cantorUnpairAux]
      simp only [hgt, ↓reduceIte]
      have heq : s * (s + 1) / 2 - d * (d + 1) / 2 + n - (d + 1) =
                 s * (s + 1) / 2 - (d + 1) * (d + 1 + 1) / 2 + n := by omega
      rw [heq]
      exact ih (d + 1) (by omega)
  exact hdiff (s - d) d (by omega)

theorem cantorUnpair_pair (m n : Nat) : cantorUnpair (cantorPair m n) = (m, n) := by
  unfold cantorUnpair cantorPair
  have h := cantorUnpairAux_pair (m + n) n 0 (Nat.zero_le _) (Nat.le_add_left n m)
  have h0 : (m + n) * (m + n + 1) / 2 - 0 * (0 + 1) / 2 + n = (m + n) * (m + n + 1) / 2 + n := by omega
  rw [h0] at h
  have hm : m + n - n = m := by omega
  rwa [hm] at h

theorem cantorPair_unpair (k : Nat) :
    cantorPair (cantorUnpair k).1 (cantorUnpair k).2 = k := by
  have hgen : ∀ k d : Nat,
      let p := cantorUnpairAux k d
      cantorPair p.1 p.2 = d * (d + 1) / 2 + k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro d
      rw [cantorUnpairAux]
      by_cases hlt : k < d + 1
      · simp only [hlt, ↓reduceIte, cantorPair]
        have e : d - k + k = d := by omega
        rw [e]
      · simp only [hlt, ↓reduceIte]
        have hstep : (d + 1) * (d + 1 + 1) / 2 = d * (d + 1) / 2 + (d + 1) := by
          have e : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by grind
          omega
        have hsub_lt : k - (d + 1) < k := by omega
        have hrec := ih (k - (d + 1)) hsub_lt (d + 1)
        dsimp only at hrec ⊢
        rw [hrec]
        omega
  have h := hgen k 0
  dsimp only at h
  unfold cantorUnpair
  omega

-- Exact definitions of q-AP (Definition 10) and (∑ ℓ_q)_1-AP (Definition 11) from Kim & Zheng (2020)

def InEllQ (q : R) (X : BanachSpace) (x : Nat → X.Carrier) : Prop :=
  ∃ M : R, ∀ N : Nat, finSum (fun n => R.rpow (X.norm (x n)) q) N ≤ M

def InUnitBallEllQ (qs : R) (α : Nat → R) : Prop :=
  ∀ N : Nat, finSum (fun n => R.rpow (R.abs (α n)) qs) N ≤ 1

def QCo (q : R) (X : BanachSpace) (x : Nat → X.Carrier) (v : X.Carrier) : Prop :=
  ∃ α : Nat → R, InUnitBallEllQ (conjExp q) α ∧ X.BHasSum (fun n => X.smul (α n) (x n)) v

def IsQCompact (q : R) (X : BanachSpace) (K : X.Carrier → Prop) : Prop :=
  ∃ x : Nat → X.Carrier, InEllQ q X x ∧ ∀ v, K v → QCo q X x v

def HasQAP (q : R) (X : BanachSpace) : Prop :=
  ∀ K : X.Carrier → Prop, IsQCompact q X K →
    ∀ ε : R, 0 < ε → ∃ S : BoundedLinearMap X X, IsFiniteRank S ∧
      ∀ v, K v → X.norm (X.sub v (S.toFun v)) ≤ ε

-- (∑ ℓ_q)_1-compact sets and (∑ ℓ_q)_1-AP using the canonical 1-unconditional normalized basis
-- (e_{m,n}) enumerated by cantorPair : Nat × Nat ≃ Nat.
noncomputable def ellQBlockNorm (q : R) (X : BanachSpace) (y : Nat → X.Carrier) (m : Nat) : R :=
  R.rpow (R.sSup (fun s => ∃ N, s = finSum (fun n => R.rpow (X.norm (y (cantorPair m n))) q) N)) (R.inv q)

def InSumEllQ1 (q : R) (X : BanachSpace) (y : Nat → X.Carrier) : Prop :=
  (∀ m : Nat, InEllQ q X (fun n => y (cantorPair m n))) ∧
  ∃ M : R, ∀ M0 : Nat, finSum (fun m => ellQBlockNorm q X y m) M0 ≤ M

def InUnitBallSumEllQ1Dual (qs : R) (α : Nat → R) : Prop :=
  ∀ m : Nat, InUnitBallEllQ qs (fun n => α (cantorPair m n))

def SumEllQ1Co (q : R) (X : BanachSpace) (y : Nat → X.Carrier) (v : X.Carrier) : Prop :=
  ∃ α : Nat → R, InUnitBallSumEllQ1Dual (conjExp q) α ∧ X.BHasSum (fun k => X.smul (α k) (y k)) v

def IsSumEllQ1Compact (q : R) (X : BanachSpace) (K : X.Carrier → Prop) : Prop :=
  ∃ y : Nat → X.Carrier, InSumEllQ1 q X y ∧ ∀ v, K v → SumEllQ1Co q X y v

def HasSumEllQ1AP (q : R) (X : BanachSpace) : Prop :=
  ∀ K : X.Carrier → Prop, IsSumEllQ1Compact q X K →
    ∀ ε : R, 0 < ε → ∃ S : BoundedLinearMap X X, IsFiniteRank S ∧
      ∀ v, K v → X.norm (X.sub v (S.toFun v)) ≤ ε

-- ============================================================================
-- SECTION 5: Part I — Subbasis Transfer Theorem ((∑ ℓ_q)_1-AP => q-AP)
-- ============================================================================

theorem hasSumEllQ1AP_implies_hasQAP {q : R} (hq : 1 < q) (Y : BanachSpace)
    (hY : HasSumEllQ1AP q Y) : HasQAP q Y := by
  intro K ⟨z, ⟨Mz, hMz⟩, hK⟩ ε hε
  -- Embed z into the m = 0 block of (∑ ℓ_q)_1
  let y : Nat → Y.Carrier := fun k => if (cantorUnpair k).1 = 0 then z (cantorUnpair k).2 else Y.zero
  have hy_block0 : ∀ n, y (cantorPair 0 n) = z n := fun n => by
    show (if (cantorUnpair (cantorPair 0 n)).1 = 0 then z (cantorUnpair (cantorPair 0 n)).2 else Y.zero) = z n
    rw [cantorUnpair_pair]; rfl
  have hy_block_pos : ∀ m n, 0 < m → y (cantorPair m n) = Y.zero := by
    intro m n hm
    show (if (cantorUnpair (cantorPair m n)).1 = 0 then z (cantorUnpair (cantorPair m n)).2 else Y.zero) = Y.zero
    rw [cantorUnpair_pair]
    dsimp only
    exact if_neg (by omega)
  have hy_in : InSumEllQ1 q Y y := by
    constructor
    · intro m
      cases m with
      | zero =>
        refine ⟨Mz, fun N => ?_⟩
        have heq : finSum (fun n => R.rpow (Y.norm (y (cantorPair 0 n))) q) N =
                   finSum (fun n => R.rpow (Y.norm (z n)) q) N :=
          finSum_eq_of_eq N fun n _ => by rw [hy_block0 n]
        rw [heq]; exact hMz N
      | succ m =>
        refine ⟨0, fun N => ?_⟩
        have h0 : ∀ k, finSum (fun n => R.rpow (Y.norm (y (cantorPair (m + 1) n))) q) k = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            rw [finSum_succ, ihk, hy_block_pos (m + 1) k (Nat.succ_pos m), Y.norm_zero, R.rpow_zero_base, R.add_zero]
        rw [h0 N]; exact R.le_refl 0
    · refine ⟨ellQBlockNorm q Y y 0, fun M0 => ?_⟩
      have hblock_zero : ∀ m, 0 < m → ellQBlockNorm q Y y m = 0 := by
        intro m hm
        unfold ellQBlockNorm
        have hsup0 : R.sSup (fun s => ∃ N, s = finSum (fun n => R.rpow (Y.norm (y (cantorPair m n))) q) N) = 0 := by
          have hall0 : ∀ N, finSum (fun n => R.rpow (Y.norm (y (cantorPair m n))) q) N = 0 := by
            intro N; induction N with
            | zero => rfl
            | succ k ihk =>
              rw [finSum_succ, ihk, hy_block_pos m k hm, Y.norm_zero, R.rpow_zero_base, R.add_zero]
          apply R.le_antisymm
          · exact R.sSup_le ⟨0, 0, rfl⟩ fun s ⟨N, hN⟩ => by rw [hN, hall0 N]; exact R.le_refl 0
          · exact R.le_sSup ⟨0, rfl⟩ ⟨0, fun s ⟨N, hN⟩ => by rw [hN, hall0 N]; exact R.le_refl 0⟩
        rw [hsup0, R.rpow_zero_base]
      cases M0 with
      | zero => rw [finSum_zero]; exact R.rpow_nonneg _ _
      | succ k =>
        have hsum_eq : finSum (fun m => ellQBlockNorm q Y y m) (k + 1) = ellQBlockNorm q Y y 0 := by
          induction k with
          | zero => simp only [finSum_succ, finSum_zero, R.zero_add]
          | succ j ihj => rw [finSum_succ, ihj, hblock_zero (j + 1) (Nat.succ_pos j), R.add_zero]
        rw [hsum_eq]; exact R.le_refl _
  -- Every v ∈ QCo q Y z belongs to SumEllQ1Co q Y y
  have hK_sum : IsSumEllQ1Compact q Y K := by
    refine ⟨y, hy_in, fun v hv => ?_⟩
    obtain ⟨α, hα, hsum_v⟩ := hK v hv
    let β : Nat → R := fun k => if (cantorUnpair k).1 = 0 then α (cantorUnpair k).2 else 0
    have hβ_in : InUnitBallSumEllQ1Dual (conjExp q) β := by
      intro m N
      cases m with
      | zero =>
        have heq : finSum (fun n => R.rpow (R.abs (β (cantorPair 0 n))) (conjExp q)) N =
                   finSum (fun n => R.rpow (R.abs (α n)) (conjExp q)) N :=
          finSum_eq_of_eq N fun n _ => by
            show R.rpow (R.abs (if (cantorUnpair (cantorPair 0 n)).1 = 0 then α (cantorUnpair (cantorPair 0 n)).2 else 0)) _ = _
            rw [cantorUnpair_pair]; rfl
        rw [heq]; exact hα N
      | succ m =>
        have h0 : ∀ k, finSum (fun n => R.rpow (R.abs (β (cantorPair (m + 1) n))) (conjExp q)) k = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            rw [finSum_succ, ihk]
            have hβ0 : β (cantorPair (m + 1) k) = 0 := by
              show (if (cantorUnpair (cantorPair (m + 1) k)).1 = 0 then α (cantorUnpair (cantorPair (m + 1) k)).2 else 0) = 0
              rw [cantorUnpair_pair]
              dsimp only
              exact if_neg (by omega)
            rw [hβ0, R.abs_zero, R.rpow_zero_base, R.add_zero]
        rw [h0 N]; exact R.zero_lt_one.1
    refine ⟨β, hβ_in, ?_⟩
    -- Notice: the sequence k ↦ β k • y k is supported on { cantorPair 0 n | n ∈ Nat },
    -- and cantorPair 0 n = n * (n + 1) / 2 + n is STRICTLY INCREASING in n!
    -- Therefore, bFinSum (β k • y k) K is LITERALLY equal to bFinSum (α n • z n) M(K)
    -- where M(K) = #{ n | cantorPair 0 n < K } -> ∞ as K -> ∞!
    have hstrict : ∀ n, cantorPair 0 n < cantorPair 0 (n + 1) := by
      intro n; unfold cantorPair; simp only [Nat.zero_add]
      have e : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by grind
      omega
    have hge_id : ∀ n, n ≤ cantorPair 0 n := fun n => by unfold cantorPair; omega
    -- Prove by induction on K that bFinSum (β k • y k) K = bFinSum (α n • z n) M for some M with (∀ n < M, cantorPair 0 n < K) ∧ (∀ n ≥ M, K ≤ cantorPair 0 n)
    have hmatch : ∀ K : Nat, ∃ M : Nat,
        Y.bFinSum (fun k => Y.smul (β k) (y k)) K = Y.bFinSum (fun n => Y.smul (α n) (z n)) M ∧
        (∀ n, n < M → cantorPair 0 n < K) ∧ (∀ n, M ≤ n → K ≤ cantorPair 0 n) := by
      intro K
      induction K with
      | zero => exact ⟨0, rfl, fun n hn => absurd hn (Nat.not_lt_zero n), fun n _ => Nat.zero_le _⟩
      | succ K ih =>
        obtain ⟨M, hsumM, hltM, hgeM⟩ := ih
        by_cases hhit : cantorPair 0 M = K
        · refine ⟨M + 1, ?_, ?_, ?_⟩
          · rw [BanachSpace.bFinSum, BanachSpace.bFinSum, hsumM, ← hhit]
            have hβM : β (cantorPair 0 M) = α M := by
              show (if (cantorUnpair (cantorPair 0 M)).1 = 0 then α (cantorUnpair (cantorPair 0 M)).2 else 0) = α M
              rw [cantorUnpair_pair]; rfl
            rw [hβM, hy_block0 M]
          · intro n hn
            cases Nat.lt_succ_iff_lt_or_eq.mp hn with
            | inl h => exact Nat.lt_succ_of_lt (hltM n h)
            | inr heq => subst heq; omega
          · intro n hn
            have hlt1 : cantorPair 0 M < cantorPair 0 n := by
              have hmono : ∀ a b, a < b → cantorPair 0 a < cantorPair 0 b := by
                intro a b hab
                induction hab with
                | refl => exact hstrict a
                | @step b _ ihb => exact Nat.lt_trans ihb (hstrict b)
              exact hmono M n hn
            omega
        · refine ⟨M, ?_, ?_, ?_⟩
          · rw [BanachSpace.bFinSum, hsumM]
            have hnot0 : (cantorUnpair K).1 ≠ 0 := by
              intro h0
              have hpair := cantorPair_unpair K
              rw [h0] at hpair
              have hlt_or_ge := Nat.lt_or_ge (cantorUnpair K).2 M
              cases hlt_or_ge with
              | inl hlt => have := hltM (cantorUnpair K).2 hlt; omega
              | inr hge =>
                cases Nat.eq_or_lt_of_le hge with
                | inl heq => rw [← heq] at hpair; exact hhit hpair
                | inr hgt =>
                  have hmono : ∀ a b, a < b → cantorPair 0 a < cantorPair 0 b := by
                    intro a b hab; induction hab with
                    | refl => exact hstrict a
                    | @step b _ ihb => exact Nat.lt_trans ihb (hstrict b)
                  have := hmono M (cantorUnpair K).2 hgt
                  have := hgeM M (Nat.le_refl M)
                  omega
            have hβK : β K = 0 := by show (if (cantorUnpair K).1 = 0 then _ else 0) = 0; simp only [hnot0, ↓reduceIte]
            rw [hβK, Y.zero_smul, Y.add_zero]
          · intro n hn; exact Nat.lt_succ_of_lt (hltM n hn)
          · intro n hn
            have h1 := hgeM n hn
            cases Nat.eq_or_lt_of_le hn with
            | inl heq => subst heq; omega
            | inr hgt =>
              have hmono : ∀ a b, a < b → cantorPair 0 a < cantorPair 0 b := by
                intro a b hab; induction hab with
                | refl => exact hstrict a
                | @step b _ ihb => exact Nat.lt_trans ihb (hstrict b)
              have := hmono M n hgt
              have := hgeM M (Nat.le_refl M)
              omega
    intro δ hδ
    obtain ⟨N, hN⟩ := hsum_v δ hδ
    refine ⟨cantorPair 0 N + 1, fun K hK => ?_⟩
    obtain ⟨M, hsumM, _, hgeM⟩ := hmatch K
    have hNM : N ≤ M := by
      apply Classical.byContradiction
      intro hlt
      have hMN : M < N := Nat.lt_of_not_le hlt
      have h1 := hgeM M (Nat.le_refl M)
      have hmono : ∀ a b, a < b → cantorPair 0 a < cantorPair 0 b := by
        intro a b hab; induction hab with
        | refl => exact hstrict a
        | @step b _ ihb => exact Nat.lt_trans ihb (hstrict b)
      have h2 := hmono M N hMN
      omega
    rw [hsumM]
    exact hN M hNM
  exact hY K hK_sum ε hε

end KimZhengProblem2

namespace KimZhengProblem2

-- ============================================================================
-- SECTION 6: Zorn's Lemma and Hahn-Banach Theorem for Seminorms
-- ============================================================================

-- Zorn's Lemma from Classical.choice (exact LUB on the poset of chains)
theorem zorn_lemma {α : Type} (le : α → α → Prop)
    (hrefl : ∀ x, le x x)
    (hantisymm : ∀ x y, le x y → le y x → x = y)
    (htrans : ∀ x y z, le x y → le y z → le x z)
    (hchain : ∀ C : α → Prop, (∀ x y, C x → C y → le x y ∨ le y x) →
      ∃ u : α, ∀ x, C x → le x u) :
    ∃ m : α, ∀ x, le m x → x = m := by
  classical
  let IsChain (C : α → Prop) : Prop := ∀ x y, C x → C y → le x y ∨ le y x
  let Sub (A B : α → Prop) : Prop := ∀ x, A x → B x
  let Union (K : (α → Prop) → Prop) : α → Prop := fun x => ∃ C, K C ∧ C x
  -- Step function on chains: add one comparable element outside C if possible
  let CanExtend (C : α → Prop) : Prop := ∃ x : α, ¬C x ∧ ∀ y, C y → le y x ∨ le x y
  let step (C : α → Prop) : α → Prop :=
    if h : CanExtend C then
      let x := Classical.choose h
      fun y => C y ∨ y = x
    else C
  have hsub_step : ∀ C, Sub C (step C) := by
    intro C y hy; unfold step; split
    · exact Or.inl hy
    · exact hy
  have hstep_chain : ∀ C, IsChain C → IsChain (step C) := by
    intro C hC; unfold step; split
    · rename_i h
      have hx := Classical.choose_spec h
      intro a b ha hb
      cases ha with
      | inl haC =>
        cases hb with
        | inl hbC => exact hC a b haC hbC
        | inr hbx => subst hbx; exact hx.2 a haC
      | inr hax =>
        subst hax
        cases hb with
        | inl hbC => exact (hx.2 b hbC).symm
        | inr hbx => subst hbx; exact Or.inl (hrefl _)
    · exact hC
  have hunion_chain : ∀ K : (α → Prop) → Prop,
      (∀ C, K C → IsChain C) → (∀ A B, K A → K B → Sub A B ∨ Sub B A) →
      IsChain (Union K) := by
    intro K hKC hKch x y ⟨A, hAK, hxA⟩ ⟨B, hBK, hyB⟩
    cases hKch A B hAK hBK with
    | inl hAB => exact hKC B hBK x y (hAB x hxA) hyB
    | inr hBA => exact hKC A hAK x y hxA (hBA y hyB)
  -- Towers of chains
  let IsTower (T : (α → Prop) → Prop) : Prop :=
    (∀ C, T C → IsChain C) ∧
    (∀ C, T C → T (step C)) ∧
    (∀ K : (α → Prop) → Prop, (∀ C, K C → T C) → (∀ A B, K A → K B → Sub A B ∨ Sub B A) → T (Union K))
  let M : (α → Prop) → Prop := fun C => ∀ T, IsTower T → T C
  have hM_chain : ∀ C, M C → IsChain C := fun C hC =>
    hC (fun A => IsChain A) ⟨fun _ h => h, hstep_chain, fun K hK hch => hunion_chain K hK hch⟩
  have hM_tower : IsTower M :=
    ⟨hM_chain,
     fun C hC T hT => hT.2.1 C (hC T hT),
     fun K hK hch T hT => hT.2.2 K (fun C hCK => hK C hCK T hT) hch⟩
  let Extreme (A : α → Prop) : Prop := M A ∧ ∀ B, M B → Sub B A → B ≠ A → Sub (step B) A
  have hextreme_comp : ∀ A, Extreme A → ∀ B, M B → Sub B A ∨ Sub (step A) B := by
    intro A ⟨hAM, hAext⟩ B hBM
    let TA : (α → Prop) → Prop := fun C => M C ∧ (Sub C A ∨ Sub (step A) C)
    have hTA : IsTower TA := by
      refine ⟨fun C hC => hM_chain C hC.1, ?_, ?_⟩
      · intro C ⟨hCM, hC⟩
        refine ⟨hM_tower.2.1 C hCM, ?_⟩
        cases hC with
        | inl hCA =>
          by_cases heq : C = A
          · subst heq; exact Or.inr (fun _ h => h)
          · exact Or.inl (hAext C hCM hCA heq)
        | inr hAC => exact Or.inr (fun x hx => hsub_step C x (hAC x hx))
      · intro K hK hch
        refine ⟨hM_tower.2.2 K (fun C hCK => (hK C hCK).1) hch, ?_⟩
        by_cases hex : ∃ C, K C ∧ Sub (step A) C
        · obtain ⟨C, hCK, hAC⟩ := hex
          exact Or.inr (fun x hx => ⟨C, hCK, hAC x hx⟩)
        · left
          intro x ⟨C, hCK, hxC⟩
          cases (hK C hCK).2 with
          | inl hCA => exact hCA x hxC
          | inr hAC => exact absurd ⟨C, hCK, hAC⟩ hex
    exact (hBM TA hTA).2
  have hE_tower : IsTower Extreme := by
    refine ⟨fun C hC => hM_chain C hC.1, ?_, ?_⟩
    · intro A hAE
      refine ⟨hM_tower.2.1 A hAE.1, fun B hBM hBsub hBne => ?_⟩
      cases hextreme_comp A hAE B hBM with
      | inl hBA =>
        by_cases heq : B = A
        · subst heq; exact fun _ h => h
        · exact fun x hx => hsub_step A x (hAE.2 B hBM hBA heq x hx)
      | inr hAB =>
        have heq : B = step A := funext fun x => propext ⟨fun h => hBsub x h, fun h => hAB x h⟩
        exact absurd heq hBne
    · intro K hKE hch
      refine ⟨hM_tower.2.2 K (fun C hCK => (hKE C hCK).1) hch, fun B hBM hBsub hBne => ?_⟩
      have hex : ∃ A, K A ∧ ¬Sub A B := by
        apply Classical.byContradiction
        intro hall
        apply hBne
        apply funext; intro x; apply propext
        refine ⟨fun h => hBsub x h, fun ⟨A, hAK, hxA⟩ => ?_⟩
        have hAB : Sub A B := Classical.byContradiction fun h => hall ⟨A, hAK, h⟩
        exact hAB x hxA
      obtain ⟨A, hAK, hnotAB⟩ := hex
      cases hextreme_comp A (hKE A hAK) B hBM with
      | inl hBA =>
        have hBneA : B ≠ A := fun heq => hnotAB (heq ▸ fun _ h => h)
        exact fun x hx => ⟨A, hAK, (hKE A hAK).2 B hBM hBA hBneA x hx⟩
      | inr hAB =>
        exact absurd (fun x hx => hAB x (hsub_step A x hx)) hnotAB
  have hM_sub_E : ∀ A, M A → Extreme A := fun A hAM => hAM Extreme hE_tower
  have hM_ch : ∀ A B, M A → M B → Sub A B ∨ Sub B A := fun A B hAM hBM =>
    match hextreme_comp A (hM_sub_E A hAM) B hBM with
    | Or.inl hBA => Or.inr hBA
    | Or.inr hAB => Or.inl (fun x hx => hAB x (hsub_step A x hx))
  let U := Union M
  have hUM : M U := hM_tower.2.2 M (fun _ h => h) hM_ch
  have hstepU_sub_U : Sub (step U) U := fun x hx => ⟨step U, hM_tower.2.1 U hUM, hx⟩
  have hno_ext : ¬CanExtend U := by
    intro hext
    have hx_notU : ¬U (Classical.choose hext) := (Classical.choose_spec hext).1
    have hx_in_step : step U (Classical.choose hext) := by
      show (if h : CanExtend U then fun y => U y ∨ y = Classical.choose h else U) (Classical.choose hext)
      simp only [hext, ↓reduceDIte]
      exact Or.inr trivial
    exact hx_notU (hstepU_sub_U _ hx_in_step)
  obtain ⟨m, hm⟩ := hchain U (hM_chain U hUM)
  refine ⟨m, fun x hmx => ?_⟩
  have hxU : U x := by
    apply Classical.byContradiction
    intro hnotU
    apply hno_ext
    refine ⟨x, hnotU, fun y hyU => Or.inl (htrans y m x (hm y hyU) hmx)⟩
  exact hantisymm x m (hm x hxU) hmx

-- Real vector space with a seminorm (for Hahn-Banach)
structure RVec where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R → Carrier → Carrier
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)

namespace RVec

def sub (V : RVec) (x y : V.Carrier) : V.Carrier := V.add x (V.neg y)

theorem add_zero (V : RVec) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

theorem zero_smul (V : RVec) (x : V.Carrier) : V.smul 0 x = V.zero := by
  have h := V.add_smul 0 0 x; rw [R.add_zero] at h
  have h2 := congrArg (fun z => V.add z (V.neg (V.smul 0 x))) h
  rw [V.add_neg, V.add_assoc, V.add_neg, V.add_zero] at h2; exact h2.symm

theorem smul_zero (V : RVec) (a : R) : V.smul a V.zero = V.zero := by
  have h := V.smul_add a V.zero V.zero; rw [V.zero_add] at h
  have h2 := congrArg (fun z => V.add z (V.neg (V.smul a V.zero))) h
  rw [V.add_neg, V.add_assoc, V.add_neg, V.add_zero] at h2; exact h2.symm

theorem neg_eq_neg_one_smul (V : RVec) (x : V.Carrier) : V.neg x = V.smul (-1) x := by
  have h : V.add x (V.smul (-1) x) = V.zero := by
    have h1 := V.add_smul 1 (-1) x; rw [R.add_neg_cancel, V.zero_smul, V.one_smul] at h1; exact h1.symm
  have h2 := congrArg (fun z => V.add (V.neg x) z) h
  rw [← V.add_assoc, V.add_comm (V.neg x) x, V.add_neg, V.zero_add, V.add_zero] at h2; exact h2.symm

theorem neg_add (V : RVec) (x y : V.Carrier) : V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  rw [V.neg_eq_neg_one_smul, V.neg_eq_neg_one_smul, V.neg_eq_neg_one_smul, V.smul_add]

theorem neg_neg (V : RVec) (x : V.Carrier) : V.neg (V.neg x) = x := by
  have h := V.add_neg (V.neg x)
  have h2 := congrArg (fun z => V.add x z) h
  rw [← V.add_assoc, V.add_neg, V.zero_add, V.add_zero] at h2; exact h2

end RVec

structure IsSeminorm (V : RVec) (p : V.Carrier → R) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  add_le : ∀ x y, p (V.add x y) ≤ p x + p y
  smul_eq : ∀ a x, p (V.smul a x) = R.abs a * p x

structure SubspaceLinFun (V : RVec) (p : V.Carrier → R) where
  dom : V.Carrier → Prop
  zero_mem : dom V.zero
  add_mem : ∀ {x y}, dom x → dom y → dom (V.add x y)
  smul_mem : ∀ a {x}, dom x → dom (V.smul a x)
  val : V.Carrier → R
  val_zero : ∀ x, ¬dom x → val x = 0
  map_add : ∀ {x y}, dom x → dom y → val (V.add x y) = val x + val y
  map_smul : ∀ a {x}, dom x → val (V.smul a x) = a * val x
  dom_le : ∀ {x}, dom x → val x ≤ p x

theorem SubspaceLinFun.ext {V : RVec} {p : V.Carrier → R} {f g : SubspaceLinFun V p}
    (hdom : f.dom = g.dom) (hval : f.val = g.val) : f = g := by
  cases f; cases g; simp only [SubspaceLinFun.mk.injEq]; exact ⟨hdom, hval⟩

-- Hahn-Banach Extension Theorem for a seminorm
theorem hahn_banach_extend {V : RVec} {p : V.Carrier → R} (hp : IsSeminorm V p)
    (W : V.Carrier → Prop)
    (hW0 : W V.zero)
    (hWadd : ∀ {x y}, W x → W y → W (V.add x y))
    (hWsmul : ∀ a {x}, W x → W (V.smul a x))
    (f0 : V.Carrier → R)
    (hf0_add : ∀ {x y}, W x → W y → f0 (V.add x y) = f0 x + f0 y)
    (hf0_smul : ∀ a {x}, W x → f0 (V.smul a x) = a * f0 x)
    (hf0_le : ∀ {x}, W x → f0 x ≤ p x) :
    ∃ F : V.Carrier → R,
      (∀ x y, F (V.add x y) = F x + F y) ∧
      (∀ a x, F (V.smul a x) = a * F x) ∧
      (∀ x, W x → F x = f0 x) ∧
      (∀ x, R.abs (F x) ≤ p x) := by
  classical
  -- Poset of extensions of (W, f0)
  let Ext := { e : SubspaceLinFun V p // (∀ x, W x → e.dom x) ∧ (∀ x, W x → e.val x = f0 x) }
  let leExt : Ext → Ext → Prop := fun e1 e2 =>
    (∀ x, e1.val.dom x → e2.val.dom x) ∧ (∀ x, e1.val.dom x → e2.val.val x = e1.val.val x)
  have hbase : Ext := ⟨{
    dom := W, zero_mem := hW0, add_mem := hWadd, smul_mem := hWsmul,
    val := fun x => if W x then f0 x else 0,
    val_zero := fun x hx => by simp only [hx, ↓reduceIte],
    map_add := fun {x y} hx hy => by simp only [hx, hy, hWadd hx hy, ↓reduceIte]; exact hf0_add hx hy,
    map_smul := fun a {x} hx => by simp only [hx, hWsmul a hx, ↓reduceIte]; exact hf0_smul a hx,
    dom_le := fun {x} hx => by simp only [hx, ↓reduceIte]; exact hf0_le hx
  }, fun _ h => h, fun x hx => by simp only [hx, ↓reduceIte]⟩
  have hrefl : ∀ e : Ext, leExt e e := fun _ => ⟨fun _ h => h, fun _ _ => rfl⟩
  have hantisymm : ∀ e1 e2 : Ext, leExt e1 e2 → leExt e2 e1 → e1 = e2 := by
    intro e1 e2 h12 h21
    apply Subtype.eq
    apply SubspaceLinFun.ext
    · funext x; exact propext ⟨h12.1 x, h21.1 x⟩
    · funext x
      by_cases hx : e1.val.dom x
      · exact (h12.2 x hx).symm
      · have hx2 : ¬e2.val.dom x := fun h => hx (h21.1 x h)
        rw [e1.val.val_zero x hx, e2.val.val_zero x hx2]
  have htrans : ∀ e1 e2 e3 : Ext, leExt e1 e2 → leExt e2 e3 → leExt e1 e3 :=
    fun _ _ _ h12 h23 => ⟨fun x hx => h23.1 x (h12.1 x hx), fun x hx => Eq.trans (h23.2 x (h12.1 x hx)) (h12.2 x hx)⟩
  have hchain : ∀ C : Ext → Prop, (∀ e1 e2, C e1 → C e2 → leExt e1 e2 ∨ leExt e2 e1) →
      ∃ u : Ext, ∀ e, C e → leExt e u := by
    intro C hC
    by_cases hne : ∃ e, C e
    · obtain ⟨e0, he0⟩ := hne
      let udom : V.Carrier → Prop := fun x => ∃ e, C e ∧ e.val.dom x
      let uval : V.Carrier → R := fun x =>
        if h : udom x then (Classical.choose h).val.val x else 0
      have huval_eq : ∀ e, C e → ∀ x, e.val.dom x → uval x = e.val.val x := by
        intro e heC x hx
        have hux : udom x := ⟨e, heC, hx⟩
        unfold uval; simp only [hux, ↓reduceDIte]
        let e' := Classical.choose hux
        have he' := Classical.choose_spec hux
        cases hC e' e he'.1 heC with
        | inl h => exact (h.2 x he'.2).symm
        | inr h => exact h.2 x hx
      let hu : Ext := ⟨{
        dom := udom,
        zero_mem := ⟨e0, he0, e0.val.zero_mem⟩,
        add_mem := fun {_ _} ⟨e1, h1C, hx1⟩ ⟨e2, h2C, hy2⟩ =>
          match hC e1 e2 h1C h2C with
          | Or.inl h12 => ⟨e2, h2C, e2.val.add_mem (h12.1 _ hx1) hy2⟩
          | Or.inr h21 => ⟨e1, h1C, e1.val.add_mem hx1 (h21.1 _ hy2)⟩,
        smul_mem := fun a {_} ⟨e1, h1C, hx1⟩ => ⟨e1, h1C, e1.val.smul_mem a hx1⟩,
        val := uval,
        val_zero := fun x hx => by unfold uval; simp only [hx, ↓reduceDIte],
        map_add := fun {_ _} ⟨e1, h1C, hx1⟩ ⟨e2, h2C, hy2⟩ =>
          match hC e1 e2 h1C h2C with
          | Or.inl h12 => by
            have hx2 := h12.1 _ hx1
            rw [huval_eq e2 h2C _ (e2.val.add_mem hx2 hy2), huval_eq e2 h2C _ hx2, huval_eq e2 h2C _ hy2]
            exact e2.val.map_add hx2 hy2
          | Or.inr h21 => by
            have hy1 := h21.1 _ hy2
            rw [huval_eq e1 h1C _ (e1.val.add_mem hx1 hy1), huval_eq e1 h1C _ hx1, huval_eq e1 h1C _ hy1]
            exact e1.val.map_add hx1 hy1,
        map_smul := fun a {_} ⟨e1, h1C, hx1⟩ => by
          rw [huval_eq e1 h1C _ (e1.val.smul_mem a hx1), huval_eq e1 h1C _ hx1]
          exact e1.val.map_smul a hx1,
        dom_le := fun {_} ⟨e1, h1C, hx1⟩ => by rw [huval_eq e1 h1C _ hx1]; exact e1.val.dom_le hx1
      }, fun x hxW => ⟨e0, he0, e0.property.1 x hxW⟩,
         fun x hxW => by show uval x = f0 x; rw [huval_eq e0 he0 x (e0.property.1 x hxW)]; exact e0.property.2 x hxW⟩
      exact ⟨hu, fun e heC => ⟨fun x hx => ⟨e, heC, hx⟩, fun x hx => huval_eq e heC x hx⟩⟩
    · exact ⟨hbase, fun e heC => absurd ⟨e, heC⟩ hne⟩
  obtain ⟨m, hm_max⟩ := zorn_lemma leExt hrefl hantisymm htrans hchain
  -- Show m.val.dom = univ!
  have hfull : ∀ v : V.Carrier, m.val.dom v := by
    intro v
    apply Classical.byContradiction
    intro hv_not
    -- Classic 1-step Hahn-Banach extension to m.val.dom ⊕ R • v
    let S : R → Prop := fun r => ∃ w, m.val.dom w ∧ r = m.val.val w - p (V.sub w v)
    have hSne : ∃ r, S r := ⟨m.val.val V.zero - p (V.sub V.zero v), V.zero, m.val.zero_mem, rfl⟩
    have hSbdd : ∃ b, IsUpperBound S b := by
      refine ⟨p v, fun r ⟨w, hw, hr⟩ => ?_⟩
      rw [hr]
      -- m.val w ≤ p w = p ((w - v) + v) ≤ p (w - v) + p v
      have heq : w = V.add (V.sub w v) v := by
        unfold RVec.sub; rw [V.add_assoc, V.add_comm (V.neg v) v, V.add_neg, V.add_zero]
      have h1 : m.val.val w ≤ p (V.sub w v) + p v := by
        have h2 : m.val.val w ≤ p w := m.val.dom_le hw
        have h3 : p w ≤ p (V.sub w v) + p v := by have h := hp.add_le (V.sub w v) v; rwa [← heq] at h
        exact R.le_trans h2 h3
      have h3 := R.add_le_add_right h1 (-(p (V.sub w v)))
      rwa [R.add_comm (p (V.sub w v)), R.add_assoc, R.add_neg_cancel, R.add_zero] at h3
    let c := R.sSup S
    have hc_ge : ∀ w, m.val.dom w → m.val.val w - p (V.sub w v) ≤ c :=
      fun w hw => R.le_sSup ⟨w, hw, rfl⟩ hSbdd
    have hc_le : ∀ u, m.val.dom u → c ≤ p (V.add u v) - m.val.val u := by
      intro u hu
      apply R.sSup_le hSne
      intro r ⟨w, hw, hr⟩
      rw [hr]
      -- m.val w + m.val u = m.val (w + u) ≤ p (w + u) = p ((w - v) + (u + v)) ≤ p (w - v) + p (u + v)
      have heq : V.add w u = V.add (V.sub w v) (V.add u v) := by
        unfold RVec.sub
        rw [V.add_assoc, V.add_comm u v, ← V.add_assoc (V.neg v) v, V.add_comm (V.neg v) v, V.add_neg, V.zero_add]
      have h1 : m.val.val w + m.val.val u ≤ p (V.sub w v) + p (V.add u v) := by
        rw [← m.val.map_add hw hu]
        have h2 : m.val.val (V.add w u) ≤ p (V.add w u) := m.val.dom_le (m.val.add_mem hw hu)
        have h3 : p (V.add w u) ≤ p (V.sub w v) + p (V.add u v) := by rw [heq]; exact hp.add_le _ _
        exact R.le_trans h2 h3
      have h3 := R.add_le_add_right h1 (-(m.val.val u) + -(p (V.sub w v)))
      have e1 : m.val.val w + m.val.val u + (-(m.val.val u) + -(p (V.sub w v))) = m.val.val w - p (V.sub w v) := by
        show m.val.val w + m.val.val u + (-(m.val.val u) + -(p (V.sub w v))) = m.val.val w + -(p (V.sub w v))
        rw [R.add_assoc (m.val.val w), ← R.add_assoc (m.val.val u), R.add_neg_cancel, R.zero_add]
      have e2 : p (V.sub w v) + p (V.add u v) + (-(m.val.val u) + -(p (V.sub w v))) = p (V.add u v) - m.val.val u := by
        show p (V.sub w v) + p (V.add u v) + (-(m.val.val u) + -(p (V.sub w v))) = p (V.add u v) + -(m.val.val u)
        rw [R.add_comm (p (V.sub w v)), R.add_assoc (p (V.add u v)), R.add_comm (-(m.val.val u)),
            ← R.add_assoc (p (V.sub w v)), R.add_neg_cancel, R.zero_add]
      rwa [e1, e2] at h3
    -- Define extended subspace dom' = { w + t • v | w ∈ m.dom, t ∈ R }
    let dom' : V.Carrier → Prop := fun x => ∃ w, m.val.dom w ∧ ∃ t : R, x = V.add w (V.smul t v)
    have huniq : ∀ w1 w2, m.val.dom w1 → m.val.dom w2 → ∀ t1 t2 : R,
        V.add w1 (V.smul t1 v) = V.add w2 (V.smul t2 v) → w1 = w2 ∧ t1 = t2 := by
      intro w1 w2 hw1 hw2 t1 t2 heq
      have ht : t1 = t2 := by
        apply Classical.byContradiction
        intro hne
        have hsub0 : t1 - t2 ≠ 0 := fun h0 => hne (by
          have h1 := congrArg (fun z => z + t2) h0; rw [R.zero_add] at h1
          have e : t1 - t2 + t2 = t1 := by show t1 + -t2 + t2 = t1; rw [R.add_assoc, R.add_comm (-t2), R.add_neg_cancel, R.add_zero]
          rwa [e] at h1)
        have hv_eq : V.smul (t1 - t2) v = V.sub w2 w1 := by
          have h1 := congrArg (fun z => V.add (V.neg w1) (V.add z (V.neg (V.smul t2 v)))) heq
          have e1 : V.add (V.neg w1) (V.add (V.add w1 (V.smul t1 v)) (V.neg (V.smul t2 v))) = V.smul (t1 - t2) v := by
            rw [V.add_assoc w1, ← V.add_assoc (V.neg w1) w1, V.add_comm (V.neg w1) w1, V.add_neg, V.zero_add,
                V.neg_eq_neg_one_smul, ← V.mul_smul, R.neg_mul, R.one_mul, ← V.add_smul]; rfl
          have e2 : V.add (V.neg w1) (V.add (V.add w2 (V.smul t2 v)) (V.neg (V.smul t2 v))) = V.sub w2 w1 := by
            rw [V.add_assoc w2, V.add_neg, V.add_zero, V.add_comm]; rfl
          rwa [e1, e2] at h1
        have hv_mem : m.val.dom v := by
          have hsub_mem : m.val.dom (V.sub w2 w1) := by
            unfold RVec.sub; rw [V.neg_eq_neg_one_smul]; exact m.val.add_mem hw2 (m.val.smul_mem (-1) hw1)
          have hsm := m.val.smul_mem (R.inv (t1 - t2)) hsub_mem
          rw [← hv_eq, ← V.mul_smul, R.mul_comm (R.inv _), R.mul_inv_cancel hsub0, V.one_smul] at hsm
          exact hsm
        exact hv_not hv_mem
      subst ht
      have h1 := congrArg (fun z => V.add z (V.neg (V.smul t1 v))) heq
      rw [V.add_assoc, V.add_neg, V.add_zero, V.add_assoc, V.add_neg, V.add_zero] at h1
      exact ⟨h1, rfl⟩
    let val' : V.Carrier → R := fun x =>
      if h : dom' x then
        let w := Classical.choose h
        let t := Classical.choose (Classical.choose_spec h).2
        m.val.val w + t * c
      else 0
    have hval'_eq : ∀ w, m.val.dom w → ∀ t : R, val' (V.add w (V.smul t v)) = m.val.val w + t * c := by
      intro w hw t
      have hmem : dom' (V.add w (V.smul t v)) := ⟨w, hw, t, rfl⟩
      unfold val'; simp only [hmem, ↓reduceDIte]
      let w' := Classical.choose hmem
      have hw' := Classical.choose_spec hmem
      let t' := Classical.choose hw'.2
      have ht' := Classical.choose_spec hw'.2
      obtain ⟨heqw, heqt⟩ := huniq w w' hw hw'.1 t t' ht'
      show m.val.val w' + t' * c = m.val.val w + t * c
      rw [← heqw, ← heqt]
    have hdom'_le : ∀ w, m.val.dom w → ∀ t : R, m.val.val w + t * c ≤ p (V.add w (V.smul t v)) := by
      intro w hw t
      by_cases ht0 : t = 0
      · rw [ht0, R.zero_mul, R.add_zero, V.zero_smul, V.add_zero]; exact m.val.dom_le hw
      · cases R.le_total 0 t with
        | inl ht_nn =>
          have ht_pos : 0 < t := ⟨ht_nn, fun h => ht0 h.symm⟩
          have h1 := hc_le (V.smul (R.inv t) w) (m.val.smul_mem (R.inv t) hw)
          rw [m.val.map_smul (R.inv t) hw] at h1
          have h2 := R.mul_le_mul_of_nonneg_left h1 ht_pos.1
          have hlhs : t * (p (V.add (V.smul (R.inv t) w) v) - R.inv t * m.val.val w) =
                      p (V.add w (V.smul t v)) - m.val.val w := by
            show t * (p (V.add (V.smul (R.inv t) w) v) + -(R.inv t * m.val.val w)) = _
            rw [R.mul_add, R.mul_neg, ← R.mul_assoc, R.mul_inv_cancel ht_pos.2.symm, R.one_mul]
            have hp_eq : t * p (V.add (V.smul (R.inv t) w) v) = p (V.add w (V.smul t v)) := by
              have hsm := hp.smul_eq t (V.add (V.smul (R.inv t) w) v)
              rw [R.abs_of_nonneg ht_pos.1, V.smul_add, ← V.mul_smul, R.mul_inv_cancel ht_pos.2.symm, V.one_smul] at hsm
              exact hsm.symm
            rw [hp_eq]; rfl
          rw [hlhs] at h2
          have h3 := R.add_le_add_right h2 (m.val.val w)
          have e : p (V.add w (V.smul t v)) - m.val.val w + m.val.val w = p (V.add w (V.smul t v)) := by
            show _ + -_ + _ = _; rw [R.add_assoc, R.add_comm (-(m.val.val w)), R.add_neg_cancel, R.add_zero]
          rwa [e, R.add_comm] at h3
        | inr ht_np =>
          have hnt_pos : 0 < -t := by
            have hnn : 0 ≤ -t := by have := R.sub_nonneg.mpr ht_np; rwa [show (0 : R) - t = -t from R.zero_add _] at this
            refine ⟨hnn, fun h => ht0 ?_⟩
            have h1 : -(0 : R) = -(-t) := congrArg R.neg h
            have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
            rw [h0, R.neg_neg] at h1
            exact h1.symm
          have h1 := hc_ge (V.smul (R.inv (-t)) w) (m.val.smul_mem (R.inv (-t)) hw)
          rw [m.val.map_smul (R.inv (-t)) hw] at h1
          have h2 := R.mul_le_mul_of_nonneg_left h1 hnt_pos.1
          have hlhs : (-t) * (R.inv (-t) * m.val.val w - p (V.sub (V.smul (R.inv (-t)) w) v)) =
                      m.val.val w - p (V.add w (V.smul t v)) := by
            show (-t) * (R.inv (-t) * m.val.val w + -(p (V.sub (V.smul (R.inv (-t)) w) v))) = _
            rw [R.mul_add, R.mul_neg, ← R.mul_assoc, R.mul_inv_cancel hnt_pos.2.symm, R.one_mul]
            have hp_eq : (-t) * p (V.sub (V.smul (R.inv (-t)) w) v) = p (V.add w (V.smul t v)) := by
              have hsm := hp.smul_eq (-t) (V.sub (V.smul (R.inv (-t)) w) v)
              rw [R.abs_of_nonneg hnt_pos.1] at hsm
              have hvec : V.smul (-t) (V.sub (V.smul (R.inv (-t)) w) v) = V.add w (V.smul t v) := by
                unfold RVec.sub
                rw [V.smul_add, ← V.mul_smul, R.mul_inv_cancel hnt_pos.2.symm, V.one_smul,
                    V.neg_eq_neg_one_smul, ← V.mul_smul, R.mul_neg, R.mul_one, R.neg_neg]
              rw [hvec] at hsm
              exact hsm.symm
            rw [hp_eq]; rfl
          rw [hlhs] at h2
          have h3 := R.add_le_add_right h2 (t * c + p (V.add w (V.smul t v)))
          have e1 : m.val.val w - p (V.add w (V.smul t v)) + (t * c + p (V.add w (V.smul t v))) = m.val.val w + t * c := by
            show (m.val.val w + -(p (V.add w (V.smul t v)))) + (t * c + p (V.add w (V.smul t v))) = _
            rw [R.add_comm (t * c), ← R.add_assoc, R.add_assoc (m.val.val w), R.add_comm (-(p _)), R.add_neg_cancel, R.add_zero]
          have e2 : (-t) * c + (t * c + p (V.add w (V.smul t v))) = p (V.add w (V.smul t v)) := by
            rw [R.neg_mul, ← R.add_assoc, R.add_comm (-(t * c)), R.add_neg_cancel, R.zero_add]
          rwa [e1, e2] at h3
    let m' : Ext := ⟨{
      dom := dom',
      zero_mem := ⟨V.zero, m.val.zero_mem, 0, by rw [V.zero_smul, V.zero_add]⟩,
      add_mem := fun {_ _} ⟨w1, hw1, t1, hx⟩ ⟨w2, hw2, t2, hy⟩ =>
        ⟨V.add w1 w2, m.val.add_mem hw1 hw2, t1 + t2, by
          rw [hx, hy, V.add_smul, V.add_assoc, ← V.add_assoc (V.smul t1 v), V.add_comm (V.smul t1 v) w2,
              V.add_assoc w2, ← V.add_assoc]⟩,
      smul_mem := fun a {_} ⟨w1, hw1, t1, hx⟩ =>
        ⟨V.smul a w1, m.val.smul_mem a hw1, a * t1, by rw [hx, V.smul_add, V.mul_smul]⟩,
      val := val',
      val_zero := fun x hx => by unfold val'; simp only [hx, ↓reduceDIte],
      map_add := fun {_ _} ⟨w1, hw1, t1, hx⟩ ⟨w2, hw2, t2, hy⟩ => by
        rw [hx, hy]
        have heq : V.add (V.add w1 (V.smul t1 v)) (V.add w2 (V.smul t2 v)) =
                   V.add (V.add w1 w2) (V.smul (t1 + t2) v) := by
          rw [V.add_smul, V.add_assoc, ← V.add_assoc (V.smul t1 v), V.add_comm (V.smul t1 v) w2,
              V.add_assoc w2, ← V.add_assoc]
        rw [heq, hval'_eq _ (m.val.add_mem hw1 hw2), hval'_eq w1 hw1, hval'_eq w2 hw2,
            m.val.map_add hw1 hw2, R.add_mul, R.add_assoc, ← R.add_assoc (m.val.val w2),
            R.add_comm (m.val.val w2) (t1 * c), R.add_assoc (t1 * c), ← R.add_assoc],
      map_smul := fun a {_} ⟨w1, hw1, t1, hx⟩ => by
        rw [hx, V.smul_add, ← V.mul_smul, hval'_eq _ (m.val.smul_mem a hw1), hval'_eq w1 hw1,
            m.val.map_smul a hw1, R.mul_add, R.mul_assoc],
      dom_le := fun {_} ⟨w1, hw1, t1, hx⟩ => by rw [hx, hval'_eq w1 hw1 t1]; exact hdom'_le w1 hw1 t1
    }, fun x hxW => ⟨x, m.property.1 x hxW, 0, by rw [V.zero_smul, V.add_zero]⟩,
       fun x hxW => by
         show val' x = f0 x
         have hx0 : x = V.add x (V.smul 0 v) := by rw [V.zero_smul, V.add_zero]
         have h1 := hval'_eq x (m.property.1 x hxW) 0
         rw [← hx0, R.zero_mul, R.add_zero] at h1
         rw [h1, m.property.2 x hxW]⟩
    have hle_mm' : leExt m m' := ⟨
      fun x hx => ⟨x, hx, 0, by rw [V.zero_smul, V.add_zero]⟩,
      fun x hx => by
        have hx0 : x = V.add x (V.smul 0 v) := by rw [V.zero_smul, V.add_zero]
        have h1 := hval'_eq x hx 0
        rwa [← hx0, R.zero_mul, R.add_zero] at h1⟩
    have heq := hm_max m' hle_mm'
    have hv_in : m'.val.dom v := ⟨V.zero, m.val.zero_mem, 1, by rw [V.one_smul, V.zero_add]⟩
    rw [heq] at hv_in
    exact hv_not hv_in
  refine ⟨m.val.val, fun x y => m.val.map_add (hfull x) (hfull y),
          fun a x => m.val.map_smul a (hfull x), m.property.2, fun x => ?_⟩
  apply R.abs_le.mpr
  refine ⟨?_, m.val.dom_le (hfull x)⟩
  have h1 := m.val.dom_le (hfull (V.neg x))
  rw [V.neg_eq_neg_one_smul, m.val.map_smul (-1) (hfull x), hp.smul_eq (-1) x,
      R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.one_mul, R.neg_mul, R.one_mul] at h1
  have h2 := R.add_le_add_right h1 (m.val.val x + -(p x))
  have e1 : -(m.val.val x) + (m.val.val x + -(p x)) = -(p x) := by
    rw [← R.add_assoc, R.add_comm (-(m.val.val x)), R.add_neg_cancel, R.zero_add]
  have e2 : p x + (m.val.val x + -(p x)) = m.val.val x := by
    rw [R.add_comm (m.val.val x), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rwa [e1, e2] at h2

-- Hahn-Banach Separation from a subspace
theorem hahn_banach_separate {V : RVec} {p : V.Carrier → R} (hp : IsSeminorm V p)
    (W : V.Carrier → Prop)
    (hW0 : W V.zero)
    (hWadd : ∀ {x y}, W x → W y → W (V.add x y))
    (hWsmul : ∀ a {x}, W x → W (V.smul a x))
    (v0 : V.Carrier) {ε0 : R} (hε0 : 0 < ε0)
    (hdist : ∀ w, W w → ε0 ≤ p (V.sub v0 w)) :
    ∃ F : V.Carrier → R,
      (∀ x y, F (V.add x y) = F x + F y) ∧
      (∀ a x, F (V.smul a x) = a * F x) ∧
      (∀ w, W w → F w = 0) ∧
      ε0 ≤ F v0 ∧
      (∀ x, R.abs (F x) ≤ p x) := by
  classical
  have hv0_not : ¬W v0 := fun hw => by
    have h1 := hdist v0 hw
    have h0 : p (V.sub v0 v0) = 0 := by
      have hs : V.sub v0 v0 = V.smul 0 v0 := by unfold RVec.sub; rw [V.add_neg, V.zero_smul]
      rw [hs, hp.smul_eq 0 v0, R.abs_zero, R.zero_mul]
    rw [h0] at h1
    exact (R.not_le.mpr hε0) h1
  let W' : V.Carrier → Prop := fun x => ∃ w, W w ∧ ∃ t : R, x = V.add w (V.smul t v0)
  have huniq : ∀ w1 w2, W w1 → W w2 → ∀ t1 t2 : R,
      V.add w1 (V.smul t1 v0) = V.add w2 (V.smul t2 v0) → w1 = w2 ∧ t1 = t2 := by
    intro w1 w2 hw1 hw2 t1 t2 heq
    have ht : t1 = t2 := by
      apply Classical.byContradiction
      intro hne
      have hsub0 : t1 - t2 ≠ 0 := fun h0 => hne (by
        have h1 := congrArg (fun z => z + t2) h0; rw [R.zero_add] at h1
        have e : t1 - t2 + t2 = t1 := by show t1 + -t2 + t2 = t1; rw [R.add_assoc, R.add_comm (-t2), R.add_neg_cancel, R.add_zero]
        rwa [e] at h1)
      have hv_eq : V.smul (t1 - t2) v0 = V.sub w2 w1 := by
        have h1 := congrArg (fun z => V.add (V.neg w1) (V.add z (V.neg (V.smul t2 v0)))) heq
        have e1 : V.add (V.neg w1) (V.add (V.add w1 (V.smul t1 v0)) (V.neg (V.smul t2 v0))) = V.smul (t1 - t2) v0 := by
          rw [V.add_assoc w1, ← V.add_assoc (V.neg w1) w1, V.add_comm (V.neg w1) w1, V.add_neg, V.zero_add,
              V.neg_eq_neg_one_smul, ← V.mul_smul, R.neg_mul, R.one_mul, ← V.add_smul]; rfl
        have e2 : V.add (V.neg w1) (V.add (V.add w2 (V.smul t2 v0)) (V.neg (V.smul t2 v0))) = V.sub w2 w1 := by
          rw [V.add_assoc w2, V.add_neg, V.add_zero, V.add_comm]; rfl
        rwa [e1, e2] at h1
      have hsub_mem : W (V.sub w2 w1) := by
        unfold RVec.sub; rw [V.neg_eq_neg_one_smul]; exact hWadd hw2 (hWsmul (-1) hw1)
      have hsm := hWsmul (R.inv (t1 - t2)) hsub_mem
      rw [← hv_eq, ← V.mul_smul, R.mul_comm (R.inv _), R.mul_inv_cancel hsub0, V.one_smul] at hsm
      exact hv0_not hsm
    subst ht
    have h1 := congrArg (fun z => V.add z (V.neg (V.smul t1 v0))) heq
    rw [V.add_assoc, V.add_neg, V.add_zero, V.add_assoc, V.add_neg, V.add_zero] at h1
    exact ⟨h1, rfl⟩
  let f0 : V.Carrier → R := fun x =>
    if h : W' x then Classical.choose (Classical.choose_spec h).2 * ε0 else 0
  have hf0_eq : ∀ w, W w → ∀ t : R, f0 (V.add w (V.smul t v0)) = t * ε0 := by
    intro w hw t
    have hmem : W' (V.add w (V.smul t v0)) := ⟨w, hw, t, rfl⟩
    unfold f0; simp only [hmem, ↓reduceDIte]
    let w' := Classical.choose hmem
    have hw' := Classical.choose_spec hmem
    let t' := Classical.choose hw'.2
    have ht' := Classical.choose_spec hw'.2
    obtain ⟨_, heqt⟩ := huniq w w' hw hw'.1 t t' ht'
    show t' * ε0 = t * ε0
    rw [← heqt]
  obtain ⟨F, hFadd, hFsmul, hFext, hFle⟩ := hahn_banach_extend hp W'
    ⟨V.zero, hW0, 0, by rw [V.zero_smul, V.zero_add]⟩
    (fun {_ _} ⟨w1, hw1, t1, hx⟩ ⟨w2, hw2, t2, hy⟩ => ⟨V.add w1 w2, hWadd hw1 hw2, t1 + t2, by
      rw [hx, hy, V.add_smul, V.add_assoc, ← V.add_assoc (V.smul t1 v0), V.add_comm (V.smul t1 v0) w2,
          V.add_assoc w2, ← V.add_assoc]⟩)
    (fun a {_} ⟨w1, hw1, t1, hx⟩ => ⟨V.smul a w1, hWsmul a hw1, a * t1, by rw [hx, V.smul_add, V.mul_smul]⟩)
    f0
    (fun {_ _} ⟨w1, hw1, t1, hx⟩ ⟨w2, hw2, t2, hy⟩ => by
      rw [hx, hy]
      have heq : V.add (V.add w1 (V.smul t1 v0)) (V.add w2 (V.smul t2 v0)) =
                 V.add (V.add w1 w2) (V.smul (t1 + t2) v0) := by
        rw [V.add_smul, V.add_assoc, ← V.add_assoc (V.smul t1 v0), V.add_comm (V.smul t1 v0) w2,
            V.add_assoc w2, ← V.add_assoc]
      rw [heq, hf0_eq _ (hWadd hw1 hw2), hf0_eq w1 hw1, hf0_eq w2 hw2, R.add_mul])
    (fun a {_} ⟨w1, hw1, t1, hx⟩ => by
      rw [hx, V.smul_add, ← V.mul_smul, hf0_eq _ (hWsmul a hw1), hf0_eq w1 hw1, R.mul_assoc])
    (fun {_} ⟨w, hw, t, hx⟩ => by
      rw [hx, hf0_eq w hw t]
      by_cases ht0 : t = 0
      · rw [ht0, R.zero_mul]; exact hp.nonneg _
      · have htabs : 0 < R.abs t := ⟨R.abs_nonneg t, fun h => ht0 (R.abs_eq_zero.mp h.symm)⟩
        have h1 : t * ε0 ≤ R.abs t * ε0 := R.mul_le_mul_of_nonneg_right (R.le_abs t) hε0.1
        have h2 : ε0 ≤ p (V.sub v0 (V.smul (-(R.inv t)) w)) := hdist _ (hWsmul (-(R.inv t)) hw)
        have h3 := R.mul_le_mul_of_nonneg_left h2 htabs.1
        have hp_eq : R.abs t * p (V.sub v0 (V.smul (-(R.inv t)) w)) = p (V.add w (V.smul t v0)) := by
          rw [← hp.smul_eq t]
          unfold RVec.sub
          rw [V.smul_add, V.neg_eq_neg_one_smul, ← V.mul_smul, ← V.mul_smul]
          have hcoef : t * -1 * -(R.inv t) = 1 := by
            rw [R.mul_neg t 1, R.mul_one, R.neg_mul, R.mul_neg, R.neg_neg, R.mul_inv_cancel ht0]
          rw [hcoef, V.one_smul, V.add_comm]
        rw [hp_eq] at h3
        exact R.le_trans h1 h3)
  refine ⟨F, hFadd, hFsmul, ?_, ?_, hFle⟩
  · intro w hw
    have hw' : W' w := ⟨w, hw, 0, by rw [V.zero_smul, V.add_zero]⟩
    rw [hFext w hw']
    have h0 : w = V.add w (V.smul 0 v0) := by rw [V.zero_smul, V.add_zero]
    have h1 := hf0_eq w hw 0
    rwa [← h0, R.zero_mul] at h1
  · have hv' : W' v0 := ⟨V.zero, hW0, 1, by rw [V.one_smul, V.zero_add]⟩
    rw [hFext v0 hv']
    have h0 : v0 = V.add V.zero (V.smul 1 v0) := by rw [V.one_smul, V.zero_add]
    have h1 := hf0_eq V.zero hW0 1
    rw [← h0, R.one_mul] at h1
    rw [h1]; exact R.le_refl ε0

end KimZhengProblem2


namespace KimZhengProblem2

-- ============================================================================
-- SECTION 7a: EllQVec, epsNorm, Tail Decay, and Claim A (Block-Cauchy)
-- ============================================================================

-- Useful inequality: (a + b)^q ≤ 2^q * (a^q + b^q) for a, b ≥ 0, q > 1
theorem R.rpow_add_le_two_rpow {q a b : R} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    R.rpow (a + b) q ≤ R.rpow (1 + 1) q * (R.rpow a q + R.rpow b q) := by
  have hqpos : 0 < q := R.lt_trans R.zero_lt_one hq
  let m := R.max a b
  have hm_nn : 0 ≤ m := R.le_trans ha (R.le_max_left a b)
  have hsum_le : a + b ≤ (1 + 1) * m := by
    rw [R.add_mul, R.one_mul]
    exact R.add_le_add (R.le_max_left a b) (R.le_max_right a b)
  have h1 : R.rpow (a + b) q ≤ R.rpow ((1 + 1) * m) q :=
    R.rpow_mono (by have := R.add_le_add ha hb; rwa [R.add_zero] at this) hsum_le hqpos
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  rw [R.rpow_mul_base h2pos.1 hm_nn] at h1
  have hm_le : R.rpow m q ≤ R.rpow a q + R.rpow b q := by
    unfold m R.max
    by_cases hab : a ≤ b
    · simp only [hab, ↓reduceIte]
      have := R.add_le_add_right (R.rpow_nonneg a q) (R.rpow b q); rwa [R.zero_add] at this
    · simp only [hab, ↓reduceIte]
      have := R.add_le_add_right (R.rpow_nonneg b q) (R.rpow a q); rwa [R.zero_add, R.add_comm] at this
  exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left hm_le (R.rpow_nonneg _ _))

-- InEllQ is closed under 0, +, neg, smul
theorem InEllQ_zero (q : R) (X : BanachSpace) : InEllQ q X (fun _ => X.zero) := by
  refine ⟨0, fun N => ?_⟩
  have h0 : ∀ m, finSum (fun _ => R.rpow (X.norm X.zero) q) m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => rw [finSum_succ, ih, X.norm_zero, R.rpow_zero_base, R.add_zero]
  rw [h0 N]; exact R.le_refl 0

theorem InEllQ_add {q : R} (hq : 1 < q) (X : BanachSpace) {u v : Nat → X.Carrier}
    (hu : InEllQ q X u) (hv : InEllQ q X v) :
    InEllQ q X (fun n => X.add (u n) (v n)) := by
  obtain ⟨Mu, hMu⟩ := hu
  obtain ⟨Mv, hMv⟩ := hv
  refine ⟨R.rpow (1 + 1) q * (Mu + Mv), fun N => ?_⟩
  have hqpos : 0 < q := R.lt_trans R.zero_lt_one hq
  have hle : finSum (fun n => R.rpow (X.norm (X.add (u n) (v n))) q) N ≤
             finSum (fun n => R.rpow (1 + 1) q * (R.rpow (X.norm (u n)) q + R.rpow (X.norm (v n)) q)) N := by
    apply finSum_le N; intro i _
    exact R.le_trans (R.rpow_mono (X.norm_nonneg _) (X.norm_add_le _ _) hqpos)
                     (R.rpow_add_le_two_rpow hq (X.norm_nonneg _) (X.norm_nonneg _))
  rw [finSum_mul_left, finSum_add] at hle
  exact R.le_trans hle (R.mul_le_mul_of_nonneg_left (R.add_le_add (hMu N) (hMv N)) (R.rpow_nonneg _ _))

theorem InEllQ_smul (q : R) (X : BanachSpace) (a : R) {u : Nat → X.Carrier}
    (hu : InEllQ q X u) : InEllQ q X (fun n => X.smul a (u n)) := by
  obtain ⟨Mu, hMu⟩ := hu
  refine ⟨R.rpow (R.abs a) q * Mu, fun N => ?_⟩
  have heq : finSum (fun n => R.rpow (X.norm (X.smul a (u n))) q) N =
             R.rpow (R.abs a) q * finSum (fun n => R.rpow (X.norm (u n)) q) N := by
    rw [← finSum_mul_left]
    apply finSum_eq_of_eq; intro i _
    rw [X.norm_smul, R.rpow_mul_base (R.abs_nonneg a) (X.norm_nonneg _)]
  rw [heq]
  exact R.mul_le_mul_of_nonneg_left (hMu N) (R.rpow_nonneg _ _)

theorem InEllQ_neg (q : R) (X : BanachSpace) {u : Nat → X.Carrier}
    (hu : InEllQ q X u) : InEllQ q X (fun n => X.neg (u n)) := by
  obtain ⟨Mu, hMu⟩ := hu
  refine ⟨Mu, fun N => ?_⟩
  have heq : finSum (fun n => R.rpow (X.norm (X.neg (u n))) q) N =
             finSum (fun n => R.rpow (X.norm (u n)) q) N :=
    finSum_eq_of_eq N fun i _ => by rw [X.norm_neg]
  rw [heq]; exact hMu N

def EllQVec {q : R} (hq : 1 < q) (X : BanachSpace) : RVec where
  Carrier := { u : Nat → X.Carrier // InEllQ q X u }
  zero := ⟨fun _ => X.zero, InEllQ_zero q X⟩
  add := fun u v => ⟨fun n => X.add (u.val n) (v.val n), InEllQ_add hq X u.property v.property⟩
  neg := fun u => ⟨fun n => X.neg (u.val n), InEllQ_neg q X u.property⟩
  smul := fun a u => ⟨fun n => X.smul a (u.val n), InEllQ_smul q X a u.property⟩
  add_comm := fun _ _ => Subtype.ext (funext fun _ => X.add_comm _ _)
  add_assoc := fun _ _ _ => Subtype.ext (funext fun _ => X.add_assoc _ _ _)
  zero_add := fun _ => Subtype.ext (funext fun _ => X.zero_add _)
  add_neg := fun _ => Subtype.ext (funext fun _ => X.add_neg _)
  one_smul := fun _ => Subtype.ext (funext fun _ => X.one_smul _)
  mul_smul := fun _ _ _ => Subtype.ext (funext fun _ => X.mul_smul _ _ _)
  smul_add := fun _ _ _ => Subtype.ext (funext fun _ => X.smul_add _ _ _)
  add_smul := fun _ _ _ => Subtype.ext (funext fun _ => X.add_smul _ _ _)

-- For u ∈ EllQVec q X and α ∈ B_{ℓ_{q*}}, the series ∑ α_n u_n converges absolutely in X!
theorem ellQ_pair_hasSum {q : R} (hq : 1 < q) (X : BanachSpace) {u : Nat → X.Carrier}
    {M : R} (hM : ∀ N, finSum (fun n => R.rpow (X.norm (u n)) q) N ≤ M)
    {α : Nat → R} (hα : InUnitBallEllQ (conjExp q) α) :
    ∃ v : X.Carrier, X.BHasSum (fun n => X.smul (α n) (u n)) v ∧
      X.norm v ≤ R.rpow M (R.inv q) := by
  have hqpos : 0 < q := R.lt_trans R.zero_lt_one hq
  have hqspos : 0 < conjExp q := R.lt_trans R.zero_lt_one (conjExp_gt_one hq)
  apply X.abs_summable_hasSum (fun n => X.smul (α n) (u n)) (B := R.rpow M (R.inv q))
  intro N
  have heq : finSum (fun n => X.norm (X.smul (α n) (u n))) N =
             finSum (fun n => X.norm (u n) * R.abs (α n)) N :=
    finSum_eq_of_eq N fun n _ => by rw [X.norm_smul, R.mul_comm]
  rw [heq]
  have hhold := R.holder_finSum hq (fun n => X.norm (u n)) (fun n => R.abs (α n)) N
    (fun i _ => X.norm_nonneg _) (fun i _ => R.abs_nonneg _)
  have h1 : R.rpow (finSum (fun i => R.rpow (X.norm (u i)) q) N) (R.inv q) ≤ R.rpow M (R.inv q) :=
    R.rpow_mono (finSum_nonneg N fun i _ => R.rpow_nonneg _ _) (hM N) (R.inv_pos hqpos)
  have h2 : R.rpow (finSum (fun i => R.rpow (R.abs (α i)) (conjExp q)) N) (R.inv (conjExp q)) ≤ 1 := by
    rw [← R.rpow_one_base (R.inv (conjExp q))]
    exact R.rpow_mono (finSum_nonneg N fun i _ => R.rpow_nonneg _ _) (hα N) (R.inv_pos hqspos)
  have h3 := R.mul_le_mul_of_nonneg_right h1 (R.rpow_nonneg (finSum (fun i => R.rpow (R.abs (α i)) (conjExp q)) N) (R.inv (conjExp q)))
  have h4 := R.mul_le_mul_of_nonneg_left h2 (R.rpow_nonneg M (R.inv q))
  rw [R.mul_one] at h4
  exact R.le_trans hhold (R.le_trans h3 h4)

noncomputable def ellQPairSum {q : R} (hq : 1 < q) (X : BanachSpace) (u : (EllQVec hq X).Carrier)
    (α : Nat → R) (hα : InUnitBallEllQ (conjExp q) α) : X.Carrier :=
  Classical.choose (ellQ_pair_hasSum hq X (Classical.choose_spec u.property) hα)

theorem ellQPairSum_hasSum {q : R} (hq : 1 < q) (X : BanachSpace) (u : (EllQVec hq X).Carrier)
    (α : Nat → R) (hα : InUnitBallEllQ (conjExp q) α) :
    X.BHasSum (fun n => X.smul (α n) (u.val n)) (ellQPairSum hq X u α hα) :=
  (Classical.choose_spec (ellQ_pair_hasSum hq X (Classical.choose_spec u.property) hα)).1

-- The ε-seminorm on EllQVec hq X: sup_{α ∈ B_{ℓ_{q*}}} ‖∑ α_n u_n‖
noncomputable def epsNorm {q : R} (hq : 1 < q) (X : BanachSpace) (u : (EllQVec hq X).Carrier) : R :=
  R.sSup (fun r => ∃ (α : Nat → R) (hα : InUnitBallEllQ (conjExp q) α), r = X.norm (ellQPairSum hq X u α hα))

theorem epsNorm_le_rpow_bound {q : R} (hq : 1 < q) (X : BanachSpace) (u : (EllQVec hq X).Carrier)
    {M : R} (hM : ∀ N, finSum (fun n => R.rpow (X.norm (u.val n)) q) N ≤ M) :
    epsNorm hq X u ≤ R.rpow M (R.inv q) := by
  have hα0 : InUnitBallEllQ (conjExp q) (fun _ => 0) := fun N => by
    have h0 : ∀ m, finSum (fun _ => R.rpow (R.abs (0 : R)) (conjExp q)) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => rw [finSum_succ, ih, R.abs_zero, R.rpow_zero_base, R.add_zero]
    rw [h0 N]; exact R.zero_lt_one.1
  apply R.sSup_le ⟨X.norm (ellQPairSum hq X u (fun _ => 0) hα0), fun _ => 0, hα0, rfl⟩
  intro r ⟨α, hα, hr⟩
  rw [hr]
  obtain ⟨v, hv_sum, hv_le⟩ := ellQ_pair_hasSum hq X hM hα
  have heq : ellQPairSum hq X u α hα = v := X.BTendsto_unique (ellQPairSum_hasSum hq X u α hα) hv_sum
  rw [heq]; exact hv_le

theorem norm_ellQPairSum_le_epsNorm {q : R} (hq : 1 < q) (X : BanachSpace) (u : (EllQVec hq X).Carrier)
    (α : Nat → R) (hα : InUnitBallEllQ (conjExp q) α) :
    X.norm (ellQPairSum hq X u α hα) ≤ epsNorm hq X u := by
  obtain ⟨M, hM⟩ := u.property
  refine R.le_sSup ⟨α, hα, rfl⟩ ⟨R.rpow M (R.inv q), fun r ⟨β, hβ, hr⟩ => ?_⟩
  rw [hr]
  obtain ⟨v, hv_sum, hv_le⟩ := ellQ_pair_hasSum hq X hM hβ
  have heq : ellQPairSum hq X u β hβ = v := X.BTendsto_unique (ellQPairSum_hasSum hq X u β hβ) hv_sum
  rw [heq]; exact hv_le

-- Helper: BHasSum is linear
theorem BHasSum_add (X : BanachSpace) {f g : Nat → X.Carrier} {x y : X.Carrier}
    (hf : X.BHasSum f x) (hg : X.BHasSum g y) :
    X.BHasSum (fun n => X.add (f n) (g n)) (X.add x y) := by
  intro ε hε
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
  obtain ⟨N1, hN1⟩ := hf _ hε2
  obtain ⟨N2, hN2⟩ := hg _ hε2
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hfin : X.bFinSum (fun i => X.add (f i) (g i)) n = X.add (X.bFinSum f n) (X.bFinSum g n) := by
    clear hN1 hN2 hn
    induction n with
    | zero => exact (X.zero_add X.zero).symm
    | succ k ih =>
      simp only [BanachSpace.bFinSum, ih]
      rw [X.add_assoc, ← X.add_assoc (X.bFinSum g k), X.add_comm (X.bFinSum g k) (f k),
          X.add_assoc (f k), ← X.add_assoc]
  rw [hfin]
  have esub : X.sub (X.add (X.bFinSum f n) (X.bFinSum g n)) (X.add x y) =
              X.add (X.sub (X.bFinSum f n) x) (X.sub (X.bFinSum g n) y) := by
    unfold BanachSpace.sub
    rw [X.neg_add, X.add_assoc, ← X.add_assoc (X.bFinSum g n), X.add_comm (X.bFinSum g n) (X.neg x),
        X.add_assoc (X.neg x), ← X.add_assoc]
  rw [esub]
  have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
    show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
    rw [← R.mul_add]
    have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
    rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
  have hlt := R.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                           (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [hsum] at hlt
  exact R.lt_of_le_of_lt (X.norm_add_le _ _) hlt

theorem BHasSum_smul (X : BanachSpace) (a : R) {f : Nat → X.Carrier} {x : X.Carrier}
    (hf : X.BHasSum f x) :
    X.BHasSum (fun n => X.smul a (f n)) (X.smul a x) := by
  intro ε hε
  by_cases ha : a = 0
  · refine ⟨0, fun n _ => ?_⟩
    have h0 : ∀ m, X.bFinSum (fun i => X.smul 0 (f i)) m = X.zero := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => rw [BanachSpace.bFinSum, ih, X.zero_smul, X.zero_add]
    rw [ha, h0 n, X.zero_smul, X.sub_self, X.norm_zero]; exact hε
  · have hap : 0 < R.abs a := ⟨R.abs_nonneg a, fun h => ha (R.abs_eq_zero.mp h.symm)⟩
    obtain ⟨N, hN⟩ := hf (ε / R.abs a) (R.div_pos hε hap)
    refine ⟨N, fun n hn => ?_⟩
    have hfin : X.bFinSum (fun i => X.smul a (f i)) n = X.smul a (X.bFinSum f n) := by
      clear hN hn; induction n with
      | zero => exact (X.smul_zero a).symm
      | succ k ih => simp only [BanachSpace.bFinSum, ih, X.smul_add]
    rw [hfin]
    have esub : X.sub (X.smul a (X.bFinSum f n)) (X.smul a x) = X.smul a (X.sub (X.bFinSum f n) x) := by
      unfold BanachSpace.sub
      rw [X.smul_add, X.neg_eq_neg_one_smul, X.neg_eq_neg_one_smul, ← X.mul_smul, ← X.mul_smul, R.mul_comm a (-1)]
    rw [esub, X.norm_smul]
    have hlt := R.mul_lt_mul_of_pos_left (hN n hn) hap
    rwa [R.mul_comm (R.abs a) (ε / R.abs a), R.div_mul_cancel hap.2.symm] at hlt

theorem epsNorm_isSeminorm {q : R} (hq : 1 < q) (X : BanachSpace) :
    IsSeminorm (EllQVec hq X) (epsNorm hq X) := by
  have hα0 : InUnitBallEllQ (conjExp q) (fun _ => 0) := fun N => by
    have h0 : ∀ m, finSum (fun _ => R.rpow (R.abs (0 : R)) (conjExp q)) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => rw [finSum_succ, ih, R.abs_zero, R.rpow_zero_base, R.add_zero]
    rw [h0 N]; exact R.zero_lt_one.1
  refine ⟨?_, ?_, ?_⟩
  · intro u
    exact R.le_trans (X.norm_nonneg _) (norm_ellQPairSum_le_epsNorm hq X u (fun _ => 0) hα0)
  · intro u v
    apply R.sSup_le ⟨X.norm (ellQPairSum hq X ((EllQVec hq X).add u v) (fun _ => 0) hα0), fun _ => 0, hα0, rfl⟩
    intro r ⟨α, hα, hr⟩
    rw [hr]
    have hsum : X.BHasSum (fun n => X.smul (α n) (X.add (u.val n) (v.val n)))
                  (X.add (ellQPairSum hq X u α hα) (ellQPairSum hq X v α hα)) := by
      have h1 := BHasSum_add X (ellQPairSum_hasSum hq X u α hα) (ellQPairSum_hasSum hq X v α hα)
      have heq : (fun n => X.add (X.smul (α n) (u.val n)) (X.smul (α n) (v.val n))) =
                 (fun n => X.smul (α n) (X.add (u.val n) (v.val n))) := funext fun n => (X.smul_add _ _ _).symm
      rwa [heq] at h1
    have heq : ellQPairSum hq X ((EllQVec hq X).add u v) α hα =
               X.add (ellQPairSum hq X u α hα) (ellQPairSum hq X v α hα) :=
      X.BTendsto_unique (ellQPairSum_hasSum hq X ((EllQVec hq X).add u v) α hα) hsum
    rw [heq]
    exact R.le_trans (X.norm_add_le _ _)
      (R.add_le_add (norm_ellQPairSum_le_epsNorm hq X u α hα) (norm_ellQPairSum_le_epsNorm hq X v α hα))
  · intro a u
    have hpair_smul : ∀ (α : Nat → R) (hα : InUnitBallEllQ (conjExp q) α),
        ellQPairSum hq X ((EllQVec hq X).smul a u) α hα = X.smul a (ellQPairSum hq X u α hα) := by
      intro α hα
      apply X.BTendsto_unique (ellQPairSum_hasSum hq X ((EllQVec hq X).smul a u) α hα)
      have h1 := BHasSum_smul X a (ellQPairSum_hasSum hq X u α hα)
      have heq : (fun n => X.smul a (X.smul (α n) (u.val n))) =
                 (fun n => X.smul (α n) (X.smul a (u.val n))) := funext fun n => by
        rw [← X.mul_smul, ← X.mul_smul, R.mul_comm]
      rwa [heq] at h1
    apply R.le_antisymm
    · apply R.sSup_le ⟨X.norm (ellQPairSum hq X ((EllQVec hq X).smul a u) (fun _ => 0) hα0), fun _ => 0, hα0, rfl⟩
      intro r ⟨α, hα, hr⟩
      rw [hr, hpair_smul α hα, X.norm_smul]
      exact R.mul_le_mul_of_nonneg_left (norm_ellQPairSum_le_epsNorm hq X u α hα) (R.abs_nonneg a)
    · by_cases ha0 : a = 0
      · rw [ha0, R.abs_zero, R.zero_mul]
        exact R.le_trans (X.norm_nonneg _) (norm_ellQPairSum_le_epsNorm hq X ((EllQVec hq X).smul 0 u) (fun _ => 0) hα0)
      · have hap : 0 < R.abs a := ⟨R.abs_nonneg a, fun h => ha0 (R.abs_eq_zero.mp h.symm)⟩
        have hle : epsNorm hq X u ≤ R.inv (R.abs a) * epsNorm hq X ((EllQVec hq X).smul a u) := by
          apply R.sSup_le ⟨X.norm (ellQPairSum hq X u (fun _ => 0) hα0), fun _ => 0, hα0, rfl⟩
          intro r ⟨α, hα, hr⟩
          rw [hr]
          have h1 := norm_ellQPairSum_le_epsNorm hq X ((EllQVec hq X).smul a u) α hα
          rw [hpair_smul α hα, X.norm_smul] at h1
          have h2 := R.mul_le_mul_of_nonneg_left h1 (R.inv_pos hap).1
          rwa [← R.mul_assoc, R.mul_comm (R.inv (R.abs a)), R.mul_inv_cancel hap.2.symm, R.one_mul] at h2
        have hmul := R.mul_le_mul_of_nonneg_left hle hap.1
        rwa [← R.mul_assoc, R.mul_inv_cancel hap.2.symm, R.one_mul] at hmul

-- Truncation and block operators on EllQVec
def ellQBlock {q : R} (hq : 1 < q) (X : BanachSpace) (M N : Nat) (u : (EllQVec hq X).Carrier) :
    (EllQVec hq X).Carrier :=
  ⟨fun n => if M ≤ n ∧ n < N then u.val n else X.zero, by
    obtain ⟨Mu, hMu⟩ := u.property
    refine ⟨Mu, fun K => R.le_trans (finSum_le K fun i _ => ?_) (hMu K)⟩
    by_cases hi : M ≤ i ∧ i < N
    · simp only [hi, ↓reduceIte]; exact R.le_refl _
    · simp only [hi, ↓reduceIte, X.norm_zero, R.rpow_zero_base]; exact R.rpow_nonneg _ _⟩

def ellQTail {q : R} (hq : 1 < q) (X : BanachSpace) (N : Nat) (u : (EllQVec hq X).Carrier) :
    (EllQVec hq X).Carrier :=
  ⟨fun n => if N ≤ n then u.val n else X.zero, by
    obtain ⟨Mu, hMu⟩ := u.property
    refine ⟨Mu, fun K => R.le_trans (finSum_le K fun i _ => ?_) (hMu K)⟩
    by_cases hi : N ≤ i
    · simp only [hi, ↓reduceIte]; exact R.le_refl _
    · simp only [hi, ↓reduceIte, X.norm_zero, R.rpow_zero_base]; exact R.rpow_nonneg _ _⟩

-- Helper: finite sum of block elements equals X.bFinSum
theorem ellQPairSum_block {q : R} (hq : 1 < q) (X : BanachSpace) (M N : Nat)
    (u : (EllQVec hq X).Carrier) (α : Nat → R) (hα : InUnitBallEllQ (conjExp q) α) :
    ellQPairSum hq X (ellQBlock hq X M N u) α hα =
    X.bFinSum (fun n => if M ≤ n ∧ n < N then X.smul (α n) (u.val n) else X.zero) N := by
  apply X.BTendsto_unique (ellQPairSum_hasSum hq X (ellQBlock hq X M N u) α hα)
  intro ε hε
  refine ⟨N, fun K hK => ?_⟩
  have heq : X.bFinSum (fun n => X.smul (α n) ((ellQBlock hq X M N u).val n)) K =
             X.bFinSum (fun n => if M ≤ n ∧ n < N then X.smul (α n) (u.val n) else X.zero) N := by
    have hsplit : ∀ k : Nat,
        X.bFinSum (fun n => X.smul (α n) ((ellQBlock hq X M N u).val n)) (N + k) =
        X.bFinSum (fun n => X.smul (α n) ((ellQBlock hq X M N u).val n)) N := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.add_succ, BanachSpace.bFinSum, ih]
        have hnot : ¬(M ≤ N + k ∧ N + k < N) := by omega
        have hz : (ellQBlock hq X M N u).val (N + k) = X.zero := by
          show (if M ≤ N + k ∧ N + k < N then u.val (N + k) else X.zero) = X.zero
          exact ite_eq_right (fun h => absurd h hnot)
        rw [hz, X.smul_zero, X.add_zero]
    have hKeq : K = N + (K - N) := by omega
    rw [hKeq, hsplit (K - N)]
    clear hsplit hKeq hK
    have hgen : ∀ m, X.bFinSum (fun n => X.smul (α n) ((ellQBlock hq X M N u).val n)) m =
                     X.bFinSum (fun n => if M ≤ n ∧ n < N then X.smul (α n) (u.val n) else X.zero) m := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [BanachSpace.bFinSum, BanachSpace.bFinSum, ihm]
        congr 1
        by_cases hm : M ≤ m ∧ m < N
        · show X.smul (α m) (if M ≤ m ∧ m < N then u.val m else X.zero) =
               if M ≤ m ∧ m < N then X.smul (α m) (u.val m) else X.zero
          simp [hm]
        · show X.smul (α m) (if M ≤ m ∧ m < N then u.val m else X.zero) =
               if M ≤ m ∧ m < N then X.smul (α m) (u.val m) else X.zero
          simp [hm, X.smul_zero]
    exact hgen N
  rw [heq, X.sub_self, X.norm_zero]; exact hε

-- epsNorm (ellQBlock M N u) ≤ epsNorm u
theorem epsNorm_block_le {q : R} (hq : 1 < q) (X : BanachSpace) (M N : Nat)
    (u : (EllQVec hq X).Carrier) :
    epsNorm hq X (ellQBlock hq X M N u) ≤ epsNorm hq X u := by
  have hα0 : InUnitBallEllQ (conjExp q) (fun _ => 0) := fun K => by
    have h0 : ∀ m, finSum (fun _ => R.rpow (R.abs (0 : R)) (conjExp q)) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => rw [finSum_succ, ih, R.abs_zero, R.rpow_zero_base, R.add_zero]
    rw [h0 K]; exact R.zero_lt_one.1
  apply R.sSup_le ⟨X.norm (ellQPairSum hq X (ellQBlock hq X M N u) (fun _ => 0) hα0), fun _ => 0, hα0, rfl⟩
  intro r ⟨α, hα, hr⟩
  rw [hr]
  let α' : Nat → R := fun n => if M ≤ n ∧ n < N then α n else 0
  have hα' : InUnitBallEllQ (conjExp q) α' := fun K => R.le_trans (finSum_le K fun i _ => by
    unfold α'; by_cases hi : M ≤ i ∧ i < N
    · simp only [hi, ↓reduceIte]; exact R.le_refl _
    · simp only [hi, ↓reduceIte, R.abs_zero, R.rpow_zero_base]; exact R.rpow_nonneg _ _) (hα K)
  have heq : ellQPairSum hq X (ellQBlock hq X M N u) α hα = ellQPairSum hq X u α' hα' := by
    apply X.BTendsto_unique (ellQPairSum_hasSum hq X (ellQBlock hq X M N u) α hα)
    have h1 := ellQPairSum_hasSum hq X u α' hα'
    have hfeq : (fun n => X.smul (α' n) (u.val n)) = (fun n => X.smul (α n) ((ellQBlock hq X M N u).val n)) := by
      funext n; unfold α'; show X.smul (if M ≤ n ∧ n < N then α n else 0) (u.val n) =
        X.smul (α n) (if M ≤ n ∧ n < N then u.val n else X.zero)
      by_cases hn : M ≤ n ∧ n < N
      · simp [hn]
      · simp [hn, X.zero_smul, X.smul_zero]
    rwa [hfeq] at h1
  rw [heq]
  exact norm_ellQPairSum_le_epsNorm hq X u α' hα'

-- Tail decay: epsNorm (ellQTail N u) -> 0 as N -> ∞
theorem epsNorm_tail_tendsto_zero {q : R} (hq : 1 < q) (X : BanachSpace) (u : (EllQVec hq X).Carrier) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → epsNorm hq X (ellQTail hq X n u) < ε := by
  intro ε hε
  have hqpos : 0 < q := R.lt_trans R.zero_lt_one hq
  obtain ⟨Mu, hMu⟩ := u.property
  obtain ⟨S, hS, hleS, _⟩ := R.nonneg_summable_converges (fun n => R.rpow_nonneg (X.norm (u.val n)) q) hMu
  have hεq : 0 < R.rpow ε q := R.rpow_pos hε q
  obtain ⟨N, hN⟩ := hS (R.rpow ε q / (1 + 1)) (R.div_pos hεq (R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)))
  refine ⟨N, fun n hn => ?_⟩
  have htail_bound : ∀ K : Nat, finSum (fun i => R.rpow (X.norm ((ellQTail hq X n u).val i)) q) K ≤
                     R.rpow ε q / (1 + 1) := by
    intro K
    by_cases hKn : K ≤ n
    · have h0 : ∀ m, m ≤ n → finSum (fun i => R.rpow (X.norm ((ellQTail hq X n u).val i)) q) m = 0 := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ k ih =>
          intro hkn
          rw [finSum_succ, ih (by omega)]
          have hnot : ¬(n ≤ k) := by omega
          have hz : (ellQTail hq X n u).val k = X.zero := by
            show (if n ≤ k then u.val k else X.zero) = X.zero; exact ite_eq_right fun h => absurd h hnot
          rw [hz, X.norm_zero, R.rpow_zero_base, R.add_zero]
      rw [h0 K hKn]
      exact (R.div_pos hεq (R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this))).1
    · have hsplit : finSum (fun i => R.rpow (X.norm ((ellQTail hq X n u).val i)) q) K =
                    finSum (fun i => R.rpow (X.norm (u.val i)) q) K - finSum (fun i => R.rpow (X.norm (u.val i)) q) n := by
        have hgen : ∀ k : Nat,
            finSum (fun i => R.rpow (X.norm ((ellQTail hq X n u).val i)) q) (n + k) +
            finSum (fun i => R.rpow (X.norm (u.val i)) q) n =
            finSum (fun i => R.rpow (X.norm (u.val i)) q) (n + k) := by
          intro k; induction k with
          | zero =>
            simp only [Nat.add_zero]
            have h0 : ∀ m, m ≤ n → finSum (fun i => R.rpow (X.norm ((ellQTail hq X n u).val i)) q) m = 0 := by
              intro m; induction m with
              | zero => intro _; rfl
              | succ j ihj =>
                intro hjn; rw [finSum_succ, ihj (by omega)]
                have hz : (ellQTail hq X n u).val j = X.zero := by
                  show (if n ≤ j then u.val j else X.zero) = X.zero; exact ite_eq_right fun h => by omega
                rw [hz, X.norm_zero, R.rpow_zero_base, R.add_zero]
            rw [h0 n (Nat.le_refl n), R.zero_add]
          | succ k ihk =>
            rw [Nat.add_succ, finSum_succ, finSum_succ]
            have hge : n ≤ n + k := Nat.le_add_right n k
            have hval : (ellQTail hq X n u).val (n + k) = u.val (n + k) := by
              show (if n ≤ n + k then u.val (n + k) else X.zero) = _; simp only [hge, ↓reduceIte]
            rw [hval, R.add_assoc, R.add_comm (R.rpow (X.norm (u.val (n + k))) q), ← R.add_assoc, ihk]
        have hKeq : K = n + (K - n) := by omega
        have h1 := hgen (K - n)
        rw [← hKeq] at h1
        have h2 := congrArg (fun z => z + -(finSum (fun i => R.rpow (X.norm (u.val i)) q) n)) h1
        rwa [R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
      rw [hsplit]
      have h1 : finSum (fun i => R.rpow (X.norm (u.val i)) q) K - finSum (fun i => R.rpow (X.norm (u.val i)) q) n ≤
                S - finSum (fun i => R.rpow (X.norm (u.val i)) q) n := R.add_le_add_right (hleS K) _
      have h2 : S - finSum (fun i => R.rpow (X.norm (u.val i)) q) n ≤ R.abs (finSum (fun i => R.rpow (X.norm (u.val i)) q) n - S) := by
        have e : S - finSum (fun i => R.rpow (X.norm (u.val i)) q) n = -(finSum (fun i => R.rpow (X.norm (u.val i)) q) n - S) := by
          show _ + -_ = -(_ + -_); rw [R.neg_add, R.neg_neg, R.add_comm]
        rw [e]; exact R.neg_le_abs _
      exact R.le_trans h1 (R.le_trans h2 (hN n hn).1)
  have hle := epsNorm_le_rpow_bound hq X (ellQTail hq X n u) htail_bound
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  have hlt_half : R.rpow ε q / (1 + 1) < R.rpow ε q := by
    have hsum : R.rpow ε q / (1 + 1) + R.rpow ε q / (1 + 1) = R.rpow ε q := by
      show _ * R.inv (1 + 1) + _ * R.inv (1 + 1) = _
      rw [← R.mul_add]
      have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
      rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
    have := R.add_lt_add_right (R.div_pos hεq h2pos) (R.rpow ε q / (1 + 1))
    rwa [R.zero_add, hsum] at this
  have hlt_rpow : R.rpow (R.rpow ε q / (1 + 1)) (R.inv q) < ε := by
    have h_eq : R.rpow (R.rpow ε q) (R.inv q) = ε := by
      rw [R.rpow_rpow hε.1, R.mul_inv_cancel hqpos.2.symm, R.rpow_one_exp hε.1]
    have hlt_rpow_aux : R.rpow (R.rpow ε q / (1 + 1)) (R.inv q) < R.rpow (R.rpow ε q) (R.inv q) := by
      have h1 := R.div_pos hεq h2pos
      have hlog_lt : R.log (R.rpow ε q / (1 + 1)) < R.log (R.rpow ε q) := by
        cases R.le_total (R.log (R.rpow ε q)) (R.log (R.rpow ε q / (1 + 1))) with
        | inl h =>
          have := R.exp_mono h; rw [R.exp_log hεq, R.exp_log h1] at this
          exact absurd this (R.not_le.mpr hlt_half)
        | inr h =>
          refine ⟨h, fun heq => hlt_half.2 ?_⟩
          have := congrArg R.exp heq; rwa [R.exp_log h1, R.exp_log hεq] at this
      have hmul := R.mul_lt_mul_of_pos_left hlog_lt (R.inv_pos hqpos)
      have hr1 : R.rpow (R.rpow ε q / (1 + 1)) (R.inv q) = R.exp (R.inv q * R.log (R.rpow ε q / (1 + 1))) := by
        classical
        show (if 0 < R.rpow ε q / (1 + 1) then R.exp (R.inv q * R.log (R.rpow ε q / (1 + 1))) else 0) = _
        simp only [h1, ↓reduceIte]
      have hr2 : R.rpow (R.rpow ε q) (R.inv q) = R.exp (R.inv q * R.log (R.rpow ε q)) := by
        classical
        show (if 0 < R.rpow ε q then R.exp (R.inv q * R.log (R.rpow ε q)) else 0) = _
        simp only [hεq, ↓reduceIte]
      rw [hr1, hr2]
      exact R.exp_strictMono hmul
    rwa [h_eq] at hlt_rpow_aux
  exact R.lt_of_le_of_lt hle hlt_rpow

-- CLAIM A (Block-Cauchy): Any ψ on (EllQVec, epsNorm) with |ψ u| ≤ epsNorm u has vanishing block norms!
theorem block_cauchy {q : R} (hq : 1 < q) (X : BanachSpace)
    (ψ : (EllQVec hq X).Carrier → R)
    (hψ_add : ∀ u v, ψ ((EllQVec hq X).add u v) = ψ u + ψ v)
    (hψ_smul : ∀ a u, ψ ((EllQVec hq X).smul a u) = a * ψ u)
    (hψ_le : ∀ u, R.abs (ψ u) ≤ epsNorm hq X u) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ M1 M2 : Nat, N ≤ M1 → M1 ≤ M2 →
      ∀ u : (EllQVec hq X).Carrier, R.abs (ψ (ellQBlock hq X M1 M2 u)) ≤ ε * epsNorm hq X u := by
  intro ε hε
  have hqpos : 0 < q := R.lt_trans R.zero_lt_one hq
  have hqspos : 0 < conjExp q := R.lt_trans R.zero_lt_one (conjExp_gt_one hq)
  apply Classical.byContradiction
  intro hno
  -- For every N, there exist M1, M2 with N ≤ M1 ≤ M2 and v = block M1 M2 u with epsNorm v ≤ 1 and ψ v > ε!
  have hstep : ∀ N : Nat, ∃ M1 M2 : Nat, N ≤ M1 ∧ M1 ≤ M2 ∧
      ∃ v : (EllQVec hq X).Carrier,
        (∀ n, ¬(M1 ≤ n ∧ n < M2) → v.val n = X.zero) ∧
        epsNorm hq X v ≤ 1 ∧ ε < ψ v := by
    intro N
    have hex : ∃ M1 M2 : Nat, N ≤ M1 ∧ M1 ≤ M2 ∧ ∃ u : (EllQVec hq X).Carrier,
        ε * epsNorm hq X u < R.abs (ψ (ellQBlock hq X M1 M2 u)) := by
      apply Classical.byContradiction
      intro hall
      apply hno
      refine ⟨N, fun M1 M2 h1 h2 u => Classical.byContradiction fun hlt =>
        hall ⟨M1, M2, h1, h2, u, R.not_le.mp hlt⟩⟩
    obtain ⟨M1, M2, h1, h2, u, hlt⟩ := hex
    let b := ellQBlock hq X M1 M2 u
    have hb_norm_pos : 0 < epsNorm hq X b := by
      have hnn := (epsNorm_isSeminorm hq X).nonneg b
      refine ⟨hnn, fun h0 => ?_⟩
      have hψ0 : R.abs (ψ b) = 0 := R.le_antisymm (h0 ▸ hψ_le b) (R.abs_nonneg _)
      rw [hψ0] at hlt
      exact (R.not_le.mpr hlt) (R.mul_nonneg hε.1 ((epsNorm_isSeminorm hq X).nonneg u))
    have hle_u : epsNorm hq X b ≤ epsNorm hq X u := epsNorm_block_le hq X M1 M2 u
    have hlt_b : ε * epsNorm hq X b < R.abs (ψ b) :=
      R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left hle_u hε.1) hlt
    let sgn : R := by classical exact if 0 ≤ ψ b then 1 else -1
    have hsgn_abs : R.abs sgn = 1 := by
      unfold sgn; split
      · exact R.abs_of_nonneg R.zero_lt_one.1
      · rw [R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1]
    have hsgn_mul : sgn * ψ b = R.abs (ψ b) := by
      unfold sgn; split
      · rename_i h; rw [R.one_mul, R.abs_of_nonneg h]
      · rename_i h; rw [R.neg_mul, R.one_mul, R.abs_of_nonpos (R.not_le.mp h).1]
    let v := (EllQVec hq X).smul (sgn * R.inv (epsNorm hq X b)) b
    refine ⟨M1, M2, h1, h2, v, ?_, ?_, ?_⟩
    · intro n hn
      show X.smul _ (if M1 ≤ n ∧ n < M2 then u.val n else X.zero) = X.zero
      simp only [hn, ↓reduceIte, X.smul_zero]
    · rw [(epsNorm_isSeminorm hq X).smul_eq, R.abs_mul, hsgn_abs, R.one_mul,
          R.abs_of_nonneg (R.inv_pos hb_norm_pos).1, R.mul_comm, R.mul_inv_cancel hb_norm_pos.2.symm]
      exact R.le_refl 1
    · rw [hψ_smul, R.mul_comm sgn, R.mul_assoc, hsgn_mul]
      have h3 := R.mul_lt_mul_of_pos_left hlt_b (R.inv_pos hb_norm_pos)
      rwa [R.mul_left_comm (R.inv _), R.mul_comm (R.inv _), R.mul_inv_cancel hb_norm_pos.2.symm, R.mul_one] at h3
  -- Build a sequence of disjoint blocks (M1_k, M2_k, v_k) recursively via Nat.rec!
  let build : Nat → Nat × Nat × (EllQVec hq X).Carrier :=
    Nat.rec
      (let M1 := Classical.choose (hstep 0)
       let h1 := Classical.choose_spec (hstep 0)
       let M2 := Classical.choose h1
       let h2 := Classical.choose_spec h1
       (M1, M2, Classical.choose h2.2.2))
      (fun _ prev =>
       let M1 := Classical.choose (hstep prev.2.1)
       let h1 := Classical.choose_spec (hstep prev.2.1)
       let M2 := Classical.choose h1
       let h2 := Classical.choose_spec h1
       (M1, M2, Classical.choose h2.2.2))
  have hbuild_spec : ∀ k : Nat,
      let t := build k
      t.1 ≤ t.2.1 ∧
      (∀ n, ¬(t.1 ≤ n ∧ n < t.2.1) → t.2.2.val n = X.zero) ∧
      epsNorm hq X t.2.2 ≤ 1 ∧ ε < ψ t.2.2 ∧
      (∀ j, j < k → (build j).2.1 ≤ t.1) := by
    intro k
    induction k with
    | zero =>
      have h1 := Classical.choose_spec (hstep 0)
      have h2 := Classical.choose_spec h1
      have h3 := Classical.choose_spec h2.2.2
      exact ⟨h2.2.1, h3.1, h3.2.1, h3.2.2, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ k ih =>
      have h1 := Classical.choose_spec (hstep (build k).2.1)
      have h2 := Classical.choose_spec h1
      have h3 := Classical.choose_spec h2.2.2
      refine ⟨h2.2.1, h3.1, h3.2.1, h3.2.2, fun j hj => ?_⟩
      cases Nat.lt_succ_iff_lt_or_eq.mp hj with
      | inl hlt => exact Nat.le_trans (ih.2.2.2.2 j hlt) (Nat.le_trans ih.1 h2.1)
      | inr heq => subst heq; exact h2.1
  -- Sum of first K blocks
  let sumV : Nat → (EllQVec hq X).Carrier :=
    Nat.rec (EllQVec hq X).zero (fun k acc => (EllQVec hq X).add acc (build k).2.2)
  have hψ_sum : ∀ K : Nat, R.ofNat K * ε ≤ ψ (sumV K) := by
    intro K; induction K with
    | zero =>
      show (0 : R) * ε ≤ ψ (EllQVec hq X).zero
      rw [R.zero_mul]
      have h0 : ψ (EllQVec hq X).zero = 0 := by
        have h := hψ_smul 0 (EllQVec hq X).zero; rwa [(EllQVec hq X).zero_smul, R.zero_mul] at h
      rw [h0]; exact R.le_refl 0
    | succ K ih =>
      rw [R.ofNat_succ, R.add_mul, R.one_mul]
      show R.ofNat K * ε + ε ≤ ψ ((EllQVec hq X).add (sumV K) (build K).2.2)
      rw [hψ_add]
      exact R.add_le_add ih (hbuild_spec K).2.2.2.1.1
  -- Key estimate: epsNorm (sumV K) ≤ (R.ofNat K)^(1/q) for every K!
  have heps_sum : ∀ K : Nat, epsNorm hq X (sumV K) ≤ R.rpow (R.ofNat K) (R.inv q) := by
    intro K
    have hα0 : InUnitBallEllQ (conjExp q) (fun _ => 0) := fun N => by
      have h0 : ∀ m, finSum (fun _ => R.rpow (R.abs (0 : R)) (conjExp q)) m = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ k ih => rw [finSum_succ, ih, R.abs_zero, R.rpow_zero_base, R.add_zero]
      rw [h0 N]; exact R.zero_lt_one.1
    apply R.sSup_le ⟨X.norm (ellQPairSum hq X (sumV K) (fun _ => 0) hα0), fun _ => 0, hα0, rfl⟩
    intro r ⟨α, hα, hr⟩
    rw [hr]
    -- ellQPairSum (sumV K) α = ∑_{k < K} ellQPairSum (build k).2.2 α
    have hpair_add : ∀ m, ellQPairSum hq X (sumV m) α hα =
        X.bFinSum (fun k => ellQPairSum hq X (build k).2.2 α hα) m := by
      intro m; induction m with
      | zero =>
        apply X.BTendsto_unique (ellQPairSum_hasSum hq X (EllQVec hq X).zero α hα)
        intro δ hδ; refine ⟨0, fun n _ => ?_⟩
        have h0 : ∀ j, X.bFinSum (fun i => X.smul (α i) ((EllQVec hq X).zero.val i)) j = X.zero := by
          intro j; induction j with
          | zero => rfl
          | succ j ihj => rw [BanachSpace.bFinSum, ihj]; show X.add X.zero (X.smul (α j) X.zero) = X.zero; rw [X.smul_zero, X.zero_add]
        show X.norm (X.sub (X.bFinSum (fun i => X.smul (α i) ((EllQVec hq X).zero.val i)) n) X.zero) < δ
        rw [h0 n, X.sub_self, X.norm_zero]; exact hδ
      | succ m ihm =>
        rw [BanachSpace.bFinSum, ← ihm]
        apply X.BTendsto_unique (ellQPairSum_hasSum hq X (sumV (m + 1)) α hα)
        have h1 := BHasSum_add X (ellQPairSum_hasSum hq X (sumV m) α hα)
                                 (ellQPairSum_hasSum hq X (build m).2.2 α hα)
        have heq : (fun n => X.add (X.smul (α n) ((sumV m).val n)) (X.smul (α n) ((build m).2.2.val n))) =
                   (fun n => X.smul (α n) (((EllQVec hq X).add (sumV m) (build m).2.2).val n)) :=
          funext fun n => (X.smul_add _ _ _).symm
        rwa [heq] at h1
    rw [hpair_add K]
    -- For each k < K, let blkSum k := ∑_{n ∈ [M1_k, M2_k)} |α n|^{q*}
    let blkSum : Nat → R := fun k =>
      finSum (fun n => if (build k).1 ≤ n ∧ n < (build k).2.1 then R.rpow (R.abs (α n)) (conjExp q) else 0) (build k).2.1
    have hblk_nn : ∀ k, 0 ≤ blkSum k := fun k => finSum_nonneg _ fun n _ => by
      by_cases hn : (build k).1 ≤ n ∧ n < (build k).2.1
      · simp only [hn, ↓reduceIte]; exact R.rpow_nonneg _ _
      · simp only [hn, ↓reduceIte]; exact R.le_refl 0
    -- For each k, ‖ellQPairSum (build k).2.2 α‖ ≤ (blkSum k)^(1/q*)
    have hterm_le : ∀ k, X.norm (ellQPairSum hq X (build k).2.2 α hα) ≤ R.rpow (blkSum k) (R.inv (conjExp q)) := by
      intro k
      let bk := (build k).2.2
      have hspec := hbuild_spec k
      by_cases h0 : blkSum k = 0
      · -- Every α n on [M1_k, M2_k) is 0, so ellQPairSum bk α = 0
        have hα0_blk : ∀ n, (build k).1 ≤ n ∧ n < (build k).2.1 → α n = 0 := by
          intro n hn
          apply Classical.byContradiction; intro hne
          have hap : 0 < R.abs (α n) := ⟨R.abs_nonneg _, fun h => hne (R.abs_eq_zero.mp h.symm)⟩
          have htp : 0 < R.rpow (R.abs (α n)) (conjExp q) := R.rpow_pos hap _
          have hle_blk : R.rpow (R.abs (α n)) (conjExp q) ≤ blkSum k := by
            have hgen : ∀ m, n < m → (if (build k).1 ≤ n ∧ n < (build k).2.1 then R.rpow (R.abs (α n)) (conjExp q) else 0) ≤
                finSum (fun i => if (build k).1 ≤ i ∧ i < (build k).2.1 then R.rpow (R.abs (α i)) (conjExp q) else 0) m := by
              intro m; induction m with
              | zero => intro h; exact absurd h (Nat.not_lt_zero n)
              | succ m ihm =>
                intro hlt; rw [finSum_succ]
                cases Nat.lt_succ_iff_lt_or_eq.mp hlt with
                | inl h =>
                  have hnn : 0 ≤ (if (build k).1 ≤ m ∧ m < (build k).2.1 then R.rpow (R.abs (α m)) (conjExp q) else 0) := by
                    by_cases hm : (build k).1 ≤ m ∧ m < (build k).2.1
                    · simp [hm]; exact R.rpow_nonneg _ _
                    · simp [hm]; exact R.le_refl 0
                  exact R.le_trans (ihm h) (by have := R.add_le_add_right hnn (finSum (fun i => if (build k).1 ≤ i ∧ i < (build k).2.1 then R.rpow (R.abs (α i)) (conjExp q) else 0) m); rwa [R.zero_add, R.add_comm] at this)
                | inr heq =>
                  subst heq
                  have hnn : 0 ≤ finSum (fun i => if (build k).1 ≤ i ∧ i < (build k).2.1 then R.rpow (R.abs (α i)) (conjExp q) else 0) n :=
                    finSum_nonneg n fun i _ => by
                      by_cases hi : (build k).1 ≤ i ∧ i < (build k).2.1
                      · simp [hi]; exact R.rpow_nonneg _ _
                      · simp [hi]; exact R.le_refl 0
                  have := R.add_le_add_right hnn (if (build k).1 ≤ n ∧ n < (build k).2.1 then R.rpow (R.abs (α n)) (conjExp q) else 0)
                  rwa [R.zero_add] at this
            have h1 := hgen (build k).2.1 hn.2
            simp [hn] at h1
            exact h1
          rw [h0] at hle_blk; exact (R.not_le.mpr htp) hle_blk
        have hsum0 : ellQPairSum hq X bk α hα = X.zero := by
          apply X.BTendsto_unique (ellQPairSum_hasSum hq X bk α hα)
          intro δ hδ; refine ⟨0, fun N _ => ?_⟩
          have hz : ∀ m, X.bFinSum (fun n => X.smul (α n) (bk.val n)) m = X.zero := by
            intro m; induction m with
            | zero => rfl
            | succ j ihj =>
              rw [BanachSpace.bFinSum, ihj]
              by_cases hj : (build k).1 ≤ j ∧ j < (build k).2.1
              · rw [hα0_blk j hj, X.zero_smul, X.zero_add]
              · rw [hspec.2.1 j hj, X.smul_zero, X.zero_add]
          rw [hz N, X.sub_self, X.norm_zero]; exact hδ
        rw [hsum0, X.norm_zero]; exact R.rpow_nonneg _ _
      · have hpos : 0 < blkSum k := ⟨hblk_nn k, fun h => h0 h.symm⟩
        let s := R.rpow (blkSum k) (R.inv (conjExp q))
        have hspos : 0 < s := R.rpow_pos hpos _
        let α' : Nat → R := fun n => if (build k).1 ≤ n ∧ n < (build k).2.1 then α n / s else 0
        have hα' : InUnitBallEllQ (conjExp q) α' := by
          intro N
          have hpow_s : R.rpow (R.inv s) (conjExp q) = R.inv (blkSum k) := by
            have h1 : R.rpow s (conjExp q) = blkSum k := by
              show R.rpow (R.rpow (blkSum k) (R.inv (conjExp q))) (conjExp q) = blkSum k
              rw [R.rpow_rpow (hblk_nn k), R.mul_comm (R.inv _), R.mul_inv_cancel hqspos.2.symm, R.rpow_one_exp (hblk_nn k)]
            have h2 : R.rpow s (conjExp q) * R.rpow (R.inv s) (conjExp q) = 1 := by
              rw [← R.rpow_mul_base hspos.1 (R.inv_pos hspos).1, R.mul_inv_cancel hspos.2.symm, R.rpow_one_base]
            rw [h1] at h2
            have h3 := congrArg (fun z => R.inv (blkSum k) * z) h2
            rwa [← R.mul_assoc, R.mul_comm (R.inv (blkSum k)), R.mul_inv_cancel hpos.2.symm, R.one_mul, R.mul_one] at h3
          have hle_full : finSum (fun n => R.rpow (R.abs (α' n)) (conjExp q)) N ≤ blkSum k * R.inv (blkSum k) := by
            have hrew : finSum (fun n => R.rpow (R.abs (α' n)) (conjExp q)) N =
                        finSum (fun n => if (build k).1 ≤ n ∧ n < (build k).2.1 then R.rpow (R.abs (α n)) (conjExp q) else 0) N * R.inv (blkSum k) := by
              rw [← finSum_mul_right]
              apply finSum_eq_of_eq; intro n _
              unfold α'; by_cases hn : (build k).1 ≤ n ∧ n < (build k).2.1
              · simp [hn]
                show R.rpow (R.abs (α n * R.inv s)) (conjExp q) = R.rpow (R.abs (α n)) (conjExp q) * R.inv (blkSum k)
                rw [R.abs_mul, R.abs_of_nonneg (R.inv_pos hspos).1, R.rpow_mul_base (R.abs_nonneg _) (R.inv_pos hspos).1, hpow_s]
              · simp [hn, R.abs_zero, R.rpow_zero_base, R.zero_mul]
            rw [hrew]
            apply R.mul_le_mul_of_nonneg_right _ (R.inv_pos hpos).1
            -- finSum ... N ≤ blkSum k (since terms are 0 for n ≥ (build k).2.1)
            by_cases hNle : N ≤ (build k).2.1
            · exact finSum_mono (fun n => by
                by_cases hn : (build k).1 ≤ n ∧ n < (build k).2.1
                · simp [hn]; exact R.rpow_nonneg _ _
                · simp [hn]; exact R.le_refl 0) hNle
            · have hge : (build k).2.1 ≤ N := by omega
              have heq_sum : ∀ j, finSum (fun n => if (build k).1 ≤ n ∧ n < (build k).2.1 then R.rpow (R.abs (α n)) (conjExp q) else 0) ((build k).2.1 + j) = blkSum k := by
                intro j; induction j with
                | zero => rfl
                | succ j ihj =>
                  rw [Nat.add_succ, finSum_succ, ihj]
                  have hnot : ¬((build k).1 ≤ (build k).2.1 + j ∧ (build k).2.1 + j < (build k).2.1) := by omega
                  simp [hnot, R.add_zero]
              have hNeq : N = (build k).2.1 + (N - (build k).2.1) := by omega
              rw [hNeq, heq_sum]; exact R.le_refl _
          rwa [R.mul_inv_cancel hpos.2.symm] at hle_full
        have hscale : ellQPairSum hq X bk α hα = X.smul s (ellQPairSum hq X bk α' hα') := by
          apply X.BTendsto_unique (ellQPairSum_hasSum hq X bk α hα)
          have h1 := BHasSum_smul X s (ellQPairSum_hasSum hq X bk α' hα')
          have heq : (fun n => X.smul s (X.smul (α' n) (bk.val n))) = (fun n => X.smul (α n) (bk.val n)) := by
            funext n; unfold α'; by_cases hn : (build k).1 ≤ n ∧ n < (build k).2.1
            · simp [hn, ← X.mul_smul]
              have hc : s * (α n / s) = α n := by rw [R.mul_comm, R.div_mul_cancel hspos.2.symm]
              rw [hc]
            · simp [hn]
              rw [X.zero_smul, X.smul_zero, hspec.2.1 n hn, X.smul_zero]
          rwa [heq] at h1
        rw [hscale, X.norm_smul, R.abs_of_nonneg hspos.1]
        have h1 := R.le_trans (norm_ellQPairSum_le_epsNorm hq X bk α' hα') hspec.2.2.1
        have h2 := R.mul_le_mul_of_nonneg_left h1 hspos.1
        rwa [R.mul_one] at h2
    -- Disjointness: ∑_{k < K} blkSum k ≤ 1!
    have hblk_sum_le1 : finSum blkSum K ≤ 1 := by
      have hgen : ∀ m, finSum blkSum m ≤
          finSum (fun n => R.rpow (R.abs (α n)) (conjExp q)) (if m = 0 then 0 else (build (m - 1)).2.1) := by
        intro m; induction m with
        | zero => simp only [finSum_zero, ↓reduceIte]; exact R.le_refl 0
        | succ m ihm =>
          rw [finSum_succ]
          have hne : m + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
          cases m with
          | zero =>
            simp only [finSum_zero, R.zero_add]
            apply finSum_le; intro n _
            by_cases hn : (build 0).1 ≤ n ∧ n < (build 0).2.1
            · simp only [hn, ↓reduceIte]; exact R.le_refl _
            · simp only [hn, ↓reduceIte]; exact R.rpow_nonneg _ _
          | succ m =>
            have hne' : m + 1 ≠ 0 := by omega
            simp only [hne', ↓reduceIte, Nat.add_sub_cancel] at ihm
            have hdisj : (build m).2.1 ≤ (build (m + 1)).1 := (hbuild_spec (m + 1)).2.2.2.2 m (Nat.lt_succ_self m)
            have hle_end : (build (m + 1)).1 ≤ (build (m + 1)).2.1 := (hbuild_spec (m + 1)).1
            have hsplit : finSum (fun n => R.rpow (R.abs (α n)) (conjExp q)) (build (m + 1)).2.1 ≥
                          finSum (fun n => R.rpow (R.abs (α n)) (conjExp q)) (build m).2.1 + blkSum (m + 1) := by
              -- Split at (build (m+1)).1
              have hle1 : finSum (fun n => R.rpow (R.abs (α n)) (conjExp q)) (build m).2.1 ≤
                          finSum (fun n => R.rpow (R.abs (α n)) (conjExp q)) (build (m + 1)).1 :=
                finSum_mono (fun _ => R.rpow_nonneg _ _) hdisj
              have hsplit2 : finSum (fun n => R.rpow (R.abs (α n)) (conjExp q)) (build (m + 1)).1 + blkSum (m + 1) =
                             finSum (fun n => R.rpow (R.abs (α n)) (conjExp q)) (build (m + 1)).2.1 := by
                have haux2 : ∀ j, (build (m + 1)).1 + j ≤ (build (m + 1)).2.1 →
                    finSum (fun n => R.rpow (R.abs (α n)) (conjExp q)) (build (m + 1)).1 +
                    finSum (fun n => if (build (m + 1)).1 ≤ n ∧ n < (build (m + 1)).2.1 then R.rpow (R.abs (α n)) (conjExp q) else 0) ((build (m + 1)).1 + j) =
                    finSum (fun n => R.rpow (R.abs (α n)) (conjExp q)) ((build (m + 1)).1 + j) := by
                  intro j; induction j with
                  | zero =>
                    intro _; simp only [Nat.add_zero]
                    have h0 : ∀ l, l ≤ (build (m + 1)).1 →
                        finSum (fun n => if (build (m + 1)).1 ≤ n ∧ n < (build (m + 1)).2.1 then R.rpow (R.abs (α n)) (conjExp q) else 0) l = 0 := by
                      intro l; induction l with
                      | zero => intro _; rfl
                      | succ l ihl =>
                        intro hl; rw [finSum_succ, ihl (by omega)]
                        have hnot : ¬((build (m + 1)).1 ≤ l ∧ l < (build (m + 1)).2.1) := by omega
                        simp [hnot, R.add_zero]
                    rw [h0 _ (Nat.le_refl _), R.add_zero]
                  | succ j ihj =>
                    intro hj
                    rw [← Nat.add_assoc, finSum_succ, finSum_succ, ← R.add_assoc, ihj (by omega)]
                    have hin : (build (m + 1)).1 ≤ (build (m + 1)).1 + j ∧ (build (m + 1)).1 + j < (build (m + 1)).2.1 := by omega
                    simp [hin]
                have h := haux2 ((build (m + 1)).2.1 - (build (m + 1)).1) (by omega)
                have heq : (build (m + 1)).1 + ((build (m + 1)).2.1 - (build (m + 1)).1) = (build (m + 1)).2.1 := by omega
                rwa [heq] at h
              rw [← hsplit2]
              exact R.add_le_add hle1 (R.le_refl _)
            exact R.le_trans (R.add_le_add ihm (R.le_refl _)) hsplit
      exact R.le_trans (hgen K) (hα _)
    -- Apply Holder to ∑_{k < K} 1 * (blkSum k)^(1/q*)
    have hnorm_le := R.le_trans (X.bFinSum_norm_le _ K) (finSum_le K fun k _ => hterm_le k)
    have hhold := R.holder_finSum hq (fun _ => 1) (fun k => R.rpow (blkSum k) (R.inv (conjExp q))) K
      (fun _ _ => R.zero_lt_one.1) (fun _ _ => R.rpow_nonneg _ _)
    have hlhs_eq : finSum (fun k => 1 * R.rpow (blkSum k) (R.inv (conjExp q))) K =
                   finSum (fun k => R.rpow (blkSum k) (R.inv (conjExp q))) K :=
      finSum_eq_of_eq K fun k _ => R.one_mul _
    rw [hlhs_eq] at hhold
    have hsum1 : finSum (fun _ => R.rpow (1 : R) q) K = R.ofNat K := by
      have heq : finSum (fun _ => R.rpow (1 : R) q) K = finSum (fun _ => (1 : R)) K :=
        finSum_eq_of_eq K fun _ _ => R.rpow_one_base q
      rw [heq, finSum_const, R.mul_one]
    have hsum2 : finSum (fun k => R.rpow (R.rpow (blkSum k) (R.inv (conjExp q))) (conjExp q)) K = finSum blkSum K :=
      finSum_eq_of_eq K fun k _ => by
        rw [R.rpow_rpow (hblk_nn k), R.mul_comm (R.inv _), R.mul_inv_cancel hqspos.2.symm, R.rpow_one_exp (hblk_nn k)]
    rw [hsum1, hsum2] at hhold
    have hr2_le1 : R.rpow (finSum blkSum K) (R.inv (conjExp q)) ≤ 1 := by
      rw [← R.rpow_one_base (R.inv (conjExp q))]
      exact R.rpow_mono (finSum_nonneg K fun k _ => hblk_nn k) hblk_sum_le1 (R.inv_pos hqspos)
    have hfin := R.le_trans hhold (by have := R.mul_le_mul_of_nonneg_left hr2_le1 (R.rpow_nonneg (R.ofNat K) (R.inv q)); rwa [R.mul_one] at this)
    exact R.le_trans hnorm_le hfin
  -- Now derive contradiction: ∀ K ≥ 1, K * ε ≤ K^(1/q), so K^(1/q*) ≤ 1/ε!
  obtain ⟨K0, hK0⟩ := R.exists_nat_gt (R.rpow (R.inv ε) (conjExp q))
  let K := K0 + 1
  have hKpos : (0 : R) < R.ofNat K := R.ofNat_pos (Nat.succ_pos K0)
  have hK_gt : R.rpow (R.inv ε) (conjExp q) < R.ofNat K := by
    have hle : R.ofNat K0 ≤ R.ofNat K := by rw [R.ofNat_succ]; have := R.add_le_add_right R.zero_lt_one.1 (R.ofNat K0); rwa [R.zero_add, R.add_comm 1] at this
    exact R.lt_of_lt_of_le hK0 hle
  have h1 : R.ofNat K * ε ≤ R.rpow (R.ofNat K) (R.inv q) :=
    R.le_trans (hψ_sum K) (R.le_trans (R.le_abs _) (R.le_trans (hψ_le (sumV K)) (heps_sum K)))
  -- Multiply by (R.ofNat K)^(-1/q) * inv ε:
  have hK_split : R.ofNat K = R.rpow (R.ofNat K) (R.inv q) * R.rpow (R.ofNat K) (R.inv (conjExp q)) := by
    rw [← R.rpow_add hKpos, inv_add_inv_conjExp hq, R.rpow_one_exp hKpos.1]
  have hKq_pos : 0 < R.rpow (R.ofNat K) (R.inv q) := R.rpow_pos hKpos _
  have h1' : R.rpow (R.ofNat K) (R.inv q) * (R.rpow (R.ofNat K) (R.inv (conjExp q)) * ε) ≤
             R.rpow (R.ofNat K) (R.inv q) := by
    rwa [← R.mul_assoc, ← hK_split]
  have h2 := R.mul_le_mul_of_nonneg_left h1' (R.inv_pos hKq_pos).1
  rw [← R.mul_assoc, R.mul_comm (R.inv _) (R.rpow (R.ofNat K) (R.inv q)), R.mul_inv_cancel hKq_pos.2.symm, R.one_mul] at h2
  have h3 := R.mul_le_mul_of_nonneg_right h2 (R.inv_pos hε).1
  rw [R.mul_assoc, R.mul_inv_cancel hε.2.symm, R.mul_one, R.one_mul] at h3
  have h4 := R.rpow_mono (R.rpow_nonneg _ _) h3 hqspos
  rw [R.rpow_rpow hKpos.1, R.mul_comm (R.inv _), R.mul_inv_cancel hqspos.2.symm, R.rpow_one_exp hKpos.1] at h4
  exact (R.not_le.mpr hK_gt) h4

end KimZhengProblem2

namespace KimZhengProblem2

-- ============================================================================
-- SECTION 7b: Claim B (Finite-Block Projective Rep) & Claim C (Choi-Kim Rep)
-- ============================================================================

-- Helper: X.norm (u.val n) ≤ epsNorm hq X u
theorem norm_coord_le_epsNorm {q : R} (hq : 1 < q) (X : BanachSpace)
    (u : (EllQVec hq X).Carrier) (n0 : Nat) :
    X.norm (u.val n0) ≤ epsNorm hq X u := by
  let e : Nat → R := fun n => if n = n0 then 1 else 0
  have he : InUnitBallEllQ (conjExp q) e := by
    intro N
    have hgen : ∀ m, finSum (fun n => R.rpow (R.abs (e n)) (conjExp q)) m ≤ 1 := by
      intro m; induction m with
      | zero => rw [finSum_zero]; exact R.zero_lt_one.1
      | succ m ihm =>
        rw [finSum_succ]
        by_cases hm : m = n0
        · subst hm
          have h0 : ∀ l, l ≤ m → finSum (fun n => R.rpow (R.abs (e n)) (conjExp q)) l = 0 := by
            intro l; induction l with
            | zero => intro _; rfl
            | succ j ihj =>
              intro hj; rw [finSum_succ, ihj (by omega)]
              have hne : j ≠ m := by omega
              show 0 + R.rpow (R.abs (if j = m then 1 else 0)) (conjExp q) = 0
              simp [hne, R.abs_zero, R.rpow_zero_base, R.add_zero]
          rw [h0 m (Nat.le_refl m), R.zero_add]
          show R.rpow (R.abs (if m = m then 1 else 0)) (conjExp q) ≤ 1
          simp [R.abs_of_nonneg R.zero_lt_one.1, R.rpow_one_base]; exact R.le_refl 1
        · have hz : R.rpow (R.abs (e m)) (conjExp q) = 0 := by
            show R.rpow (R.abs (if m = n0 then 1 else 0)) (conjExp q) = 0
            simp [hm, R.abs_zero, R.rpow_zero_base]
          rw [hz, R.add_zero]; exact ihm
    exact hgen N
  have hsum : ellQPairSum hq X u e he = u.val n0 := by
    apply X.BTendsto_unique (ellQPairSum_hasSum hq X u e he)
    intro ε hε; refine ⟨n0 + 1, fun N hN => ?_⟩
    have hfin : ∀ m, n0 < m → X.bFinSum (fun n => X.smul (e n) (u.val n)) m = u.val n0 := by
      intro m; induction m with
      | zero => intro h; exact absurd h (Nat.not_lt_zero _)
      | succ m ihm =>
        intro hlt; rw [BanachSpace.bFinSum]
        cases Nat.lt_succ_iff_lt_or_eq.mp hlt with
        | inl h =>
          rw [ihm h]
          have hne : m ≠ n0 := by omega
          have hz : e m = 0 := by show (if m = n0 then 1 else 0) = 0; simp [hne]
          rw [hz, X.zero_smul, X.add_zero]
        | inr heq =>
          subst heq
          have h0 : ∀ l, l ≤ n0 → X.bFinSum (fun n => X.smul (e n) (u.val n)) l = X.zero := by
            intro l; induction l with
            | zero => intro _; rfl
            | succ j ihj =>
              intro hj; rw [BanachSpace.bFinSum, ihj (by omega)]
              have hne : j ≠ n0 := by omega
              have hz : e j = 0 := by show (if j = n0 then 1 else 0) = 0; simp [hne]
              rw [hz, X.zero_smul, X.zero_add]
          rw [h0 n0 (Nat.le_refl n0), X.zero_add]
          have h1 : e n0 = 1 := by show (if n0 = n0 then 1 else 0) = 1; simp
          rw [h1, X.one_smul]
    rw [hfin N (by omega), X.sub_self, X.norm_zero]; exact hε
  rw [← hsum]
  exact norm_ellQPairSum_le_epsNorm hq X u e he

-- Helper: rounding toward zero on [-1, 1] with grid step 1/m (m ≥ 1)
theorem round_toward_zero (m : Nat) (hm : 0 < m) (x : R) (hx : R.abs x ≤ 1) :
    ∃ c : Nat, c < 2 * m + 1 ∧
      let g : R := (R.ofNat c - R.ofNat m) / R.ofNat m
      R.abs g ≤ R.abs x ∧ R.abs (x - g) ≤ R.inv (R.ofNat m) := by
  have hmpos : (0 : R) < R.ofNat m := R.ofNat_pos hm
  -- Find k ∈ {0, ..., m} such that k ≤ m * |x| < k + 1
  have hex_k : ∃ k : Nat, k ≤ m ∧ R.ofNat k ≤ R.ofNat m * R.abs x ∧ R.ofNat m * R.abs x ≤ R.ofNat (k + 1) := by
    have htop : R.ofNat m * R.abs x ≤ R.ofNat m := by
      have := R.mul_le_mul_of_nonneg_left hx hmpos.1; rwa [R.mul_one] at this
    -- By induction on m, find largest k ≤ m with R.ofNat k ≤ R.ofNat m * R.abs x
    have hgen : ∀ n : Nat, R.ofNat m * R.abs x ≤ R.ofNat n →
        ∃ k : Nat, k ≤ n ∧ R.ofNat k ≤ R.ofNat m * R.abs x ∧ R.ofNat m * R.abs x ≤ R.ofNat (k + 1) := by
      intro n; induction n with
      | zero =>
        intro hle0
        have h0 : R.ofNat m * R.abs x = 0 := R.le_antisymm hle0 (R.mul_nonneg hmpos.1 (R.abs_nonneg x))
        refine ⟨0, Nat.le_refl 0, by rw [h0]; exact R.le_refl 0, ?_⟩
        rw [h0, R.ofNat_succ]; show (0 : R) ≤ 0 + 1; rw [R.zero_add]; exact R.zero_lt_one.1
      | succ n ihn =>
        intro hle
        cases R.le_total (R.ofNat n) (R.ofNat m * R.abs x) with
        | inl hge => exact ⟨n, Nat.le_succ n, hge, hle⟩
        | inr hle' =>
          obtain ⟨k, hkn, hk1, hk2⟩ := ihn hle'
          exact ⟨k, Nat.le_trans hkn (Nat.le_succ n), hk1, hk2⟩
    exact hgen m htop
  obtain ⟨k, hkm, hk1, hk2⟩ := hex_k
  have hk_div_le : R.ofNat k / R.ofNat m ≤ R.abs x := by
    have h := R.mul_le_mul_of_nonneg_right hk1 (R.inv_pos hmpos).1
    rwa [R.mul_comm (R.ofNat m), R.mul_assoc, R.mul_inv_cancel hmpos.2.symm, R.mul_one] at h
  have hk_err : R.abs x - R.ofNat k / R.ofNat m ≤ R.inv (R.ofNat m) := by
    rw [R.ofNat_succ] at hk2
    have h := R.mul_le_mul_of_nonneg_right hk2 (R.inv_pos hmpos).1
    rw [R.mul_comm (R.ofNat m), R.mul_assoc, R.mul_inv_cancel hmpos.2.symm, R.mul_one, R.add_mul, R.one_mul] at h
    have h2 := R.add_le_add_right h (-(R.ofNat k / R.ofNat m))
    have e : R.ofNat k * R.inv (R.ofNat m) + R.inv (R.ofNat m) + -(R.ofNat k / R.ofNat m) = R.inv (R.ofNat m) := by
      show R.ofNat k * R.inv (R.ofNat m) + R.inv (R.ofNat m) + -(R.ofNat k * R.inv (R.ofNat m)) = R.inv (R.ofNat m)
      rw [R.add_comm (R.ofNat k * R.inv (R.ofNat m)), R.add_assoc, R.add_neg_cancel, R.add_zero]
    rwa [e] at h2
  cases R.le_total 0 x with
  | inl hx_nn =>
    refine ⟨m + k, by omega, ?_, ?_⟩
    · have hg : (R.ofNat (m + k) - R.ofNat m) / R.ofNat m = R.ofNat k / R.ofNat m := by
        rw [R.ofNat_add]
        have e : R.ofNat m + R.ofNat k - R.ofNat m = R.ofNat k := by
          show R.ofNat m + R.ofNat k + -(R.ofNat m) = R.ofNat k
          rw [R.add_comm (R.ofNat m), R.add_assoc, R.add_neg_cancel, R.add_zero]
        rw [e]
      show R.abs ((R.ofNat (m + k) - R.ofNat m) / R.ofNat m) ≤ R.abs x
      rw [hg, R.abs_of_nonneg (show 0 ≤ R.ofNat k / R.ofNat m from R.mul_nonneg (R.ofNat_nonneg k) (R.inv_pos hmpos).1)]
      exact hk_div_le
    · have hg : (R.ofNat (m + k) - R.ofNat m) / R.ofNat m = R.ofNat k / R.ofNat m := by
        rw [R.ofNat_add]
        have e : R.ofNat m + R.ofNat k - R.ofNat m = R.ofNat k := by
          show R.ofNat m + R.ofNat k + -(R.ofNat m) = R.ofNat k
          rw [R.add_comm (R.ofNat m), R.add_assoc, R.add_neg_cancel, R.add_zero]
        rw [e]
      show R.abs (x - (R.ofNat (m + k) - R.ofNat m) / R.ofNat m) ≤ R.inv (R.ofNat m)
      rw [hg]
      rw [R.abs_of_nonneg hx_nn] at hk_div_le hk_err
      rw [R.abs_of_nonneg (R.sub_nonneg.mpr hk_div_le)]
      exact hk_err
  | inr hx_np =>
    have hsub_mk : R.ofNat (m - k) - R.ofNat m = -(R.ofNat k) := by
      have hm_eq : m = (m - k) + k := by omega
      have hof : R.ofNat m = R.ofNat (m - k) + R.ofNat k := by
        have h1 := R.ofNat_add (m - k) k; rwa [← hm_eq] at h1
      show R.ofNat (m - k) + -(R.ofNat m) = -(R.ofNat k)
      rw [hof, R.neg_add, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have hg : (R.ofNat (m - k) - R.ofNat m) / R.ofNat m = -(R.ofNat k / R.ofNat m) := by
      rw [hsub_mk]; show (-R.ofNat k) * R.inv (R.ofNat m) = -(R.ofNat k * R.inv (R.ofNat m)); exact R.neg_mul _ _
    refine ⟨m - k, by omega, ?_, ?_⟩
    · show R.abs ((R.ofNat (m - k) - R.ofNat m) / R.ofNat m) ≤ R.abs x
      rw [hg, R.abs_neg, R.abs_of_nonneg (show 0 ≤ R.ofNat k / R.ofNat m from R.mul_nonneg (R.ofNat_nonneg k) (R.inv_pos hmpos).1)]
      exact hk_div_le
    · show R.abs (x - (R.ofNat (m - k) - R.ofNat m) / R.ofNat m) ≤ R.inv (R.ofNat m)
      rw [hg]
      rw [R.abs_of_nonpos hx_np] at hk_div_le hk_err
      have e : x - -(R.ofNat k / R.ofNat m) = -((-x) - R.ofNat k / R.ofNat m) := by
        show x + -(-(R.ofNat k / R.ofNat m)) = -(-x + -(R.ofNat k / R.ofNat m))
        rw [R.neg_add, R.neg_neg, R.neg_neg]
      rw [e, R.abs_neg, R.abs_of_nonneg (R.sub_nonneg.mpr hk_div_le)]
      exact hk_err

-- Base-B digit encoding/decoding for finite grids of dimension d
def natPowNat : Nat → Nat → Nat
  | _, 0 => 1
  | b, n + 1 => b * natPowNat b n

def digit (b k i : Nat) : Nat := (k / natPowNat b i) % b

def encodeDigits (b : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => encodeDigits b c d + c d * natPowNat b d

theorem encodeDigits_lt (b : Nat) (hb : 0 < b) (c : Nat → Nat) (d : Nat) (hc : ∀ i < d, c i < b) :
    encodeDigits b c d < natPowNat b d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    rw [encodeDigits, natPowNat]
    have h1 := ih fun i hi => hc i (Nat.lt_succ_of_lt hi)
    have h2 : c d + 1 ≤ b := hc d (Nat.lt_succ_self d)
    have h3 : (c d + 1) * natPowNat b d ≤ b * natPowNat b d := Nat.mul_le_mul_right _ h2
    have h4 : (c d + 1) * natPowNat b d = c d * natPowNat b d + natPowNat b d := Nat.succ_mul _ _
    omega

theorem digit_encodeDigits (b : Nat) (hb : 0 < b) (c : Nat → Nat) (d : Nat) (hc : ∀ i < d, c i < b) :
    ∀ i < d, digit b (encodeDigits b c d) i = c i := by
  have hpow_pos : ∀ n, 0 < natPowNat b n := by
    intro n; induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ihn => exact Nat.mul_pos hb ihn
  have hpow_add : ∀ i j, natPowNat b (i + j) = natPowNat b i * natPowNat b j := by
    intro i j; induction j with
    | zero => simp only [Nat.add_zero, natPowNat, Nat.mul_one]
    | succ j ihj => rw [Nat.add_succ, natPowNat, ihj, natPowNat]; grind
  -- Split encodeDigits b c d = low + c i * b^i + high * b^(i+1)
  have hsplit : ∀ n i, i < n →
      ∃ q : Nat, encodeDigits b c n = encodeDigits b c i + c i * natPowNat b i + q * natPowNat b (i + 1) := by
    intro n; induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ n ihn =>
      intro i hi
      cases Nat.lt_succ_iff_lt_or_eq.mp hi with
      | inl hlt =>
        obtain ⟨q, hq⟩ := ihn i hlt
        have hdiv : natPowNat b n = natPowNat b (i + 1) * natPowNat b (n - (i + 1)) := by
          have heq : n = (i + 1) + (n - (i + 1)) := by omega
          have h1 := hpow_add (i + 1) (n - (i + 1))
          rwa [← heq] at h1
        refine ⟨q + c n * natPowNat b (n - (i + 1)), ?_⟩
        rw [encodeDigits, hq, hdiv]; grind
      | inr heq =>
        subst heq
        refine ⟨0, ?_⟩
        rw [encodeDigits]; omega
  intro i hi
  obtain ⟨q, hq⟩ := hsplit d i hi
  unfold digit
  rw [hq]
  have hlow : encodeDigits b c i < natPowNat b i := encodeDigits_lt b hb c i fun j hj => hc j (Nat.lt_trans hj hi)
  have hpi : 0 < natPowNat b i := hpow_pos i
  have hmul : natPowNat b (i + 1) = b * natPowNat b i := rfl
  rw [hmul]
  have hrew : encodeDigits b c i + c i * natPowNat b i + q * (b * natPowNat b i) =
              encodeDigits b c i + (c i + q * b) * natPowNat b i := by grind
  rw [hrew, Nat.add_mul_div_right _ _ hpi, Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (hc i hi)

-- Finite product vector space ProdVec K X = (Nat → X.Carrier) with maxNorm over k < K
def ProdVec (X : BanachSpace) : RVec where
  Carrier := Nat → X.Carrier
  zero := fun _ => X.zero
  add := fun v w k => X.add (v k) (w k)
  neg := fun v k => X.neg (v k)
  smul := fun a v k => X.smul a (v k)
  add_comm := fun _ _ => funext fun _ => X.add_comm _ _
  add_assoc := fun _ _ _ => funext fun _ => X.add_assoc _ _ _
  zero_add := fun _ => funext fun _ => X.zero_add _
  add_neg := fun _ => funext fun _ => X.add_neg _
  one_smul := fun _ => funext fun _ => X.one_smul _
  mul_smul := fun _ _ _ => funext fun _ => X.mul_smul _ _ _
  smul_add := fun _ _ _ => funext fun _ => X.smul_add _ _ _
  add_smul := fun _ _ _ => funext fun _ => X.add_smul _ _ _

noncomputable def maxNorm (X : BanachSpace) (K : Nat) (v : Nat → X.Carrier) : R :=
  Nat.rec (0 : R) (fun k acc => R.max acc (X.norm (v k))) K

theorem maxNorm_nonneg (X : BanachSpace) (K : Nat) (v : Nat → X.Carrier) : 0 ≤ maxNorm X K v := by
  induction K with
  | zero => exact R.le_refl 0
  | succ k ih => exact R.le_trans ih (R.le_max_left _ _)

theorem norm_le_maxNorm (X : BanachSpace) (K : Nat) (v : Nat → X.Carrier) {k : Nat} (hk : k < K) :
    X.norm (v k) ≤ maxNorm X K v := by
  induction K with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ihn =>
    cases Nat.lt_succ_iff_lt_or_eq.mp hk with
    | inl h => exact R.le_trans (ihn h) (R.le_max_left _ _)
    | inr heq => subst heq; exact R.le_max_right _ _

theorem maxNorm_le (X : BanachSpace) (K : Nat) (v : Nat → X.Carrier) {B : R}
    (hB0 : 0 ≤ B) (hB : ∀ k < K, X.norm (v k) ≤ B) : maxNorm X K v ≤ B := by
  induction K with
  | zero => exact hB0
  | succ n ihn =>
    exact R.max_le (ihn fun k hk => hB k (Nat.lt_succ_of_lt hk)) (hB n (Nat.lt_succ_self n))

theorem maxNorm_isSeminorm (X : BanachSpace) (K : Nat) (C : R) (hC : 0 ≤ C) :
    IsSeminorm (ProdVec X) (fun v => C * maxNorm X K v) := by
  refine ⟨fun v => R.mul_nonneg hC (maxNorm_nonneg X K v), ?_, ?_⟩
  · intro v w
    rw [← R.mul_add]
    apply R.mul_le_mul_of_nonneg_left _ hC
    apply maxNorm_le X K _ (by have := R.add_le_add (maxNorm_nonneg X K v) (maxNorm_nonneg X K w); rwa [R.add_zero] at this)
    intro k hk
    exact R.le_trans (X.norm_add_le _ _) (R.add_le_add (norm_le_maxNorm X K v hk) (norm_le_maxNorm X K w hk))
  · intro a v
    rw [R.mul_left_comm]
    congr 1
    induction K with
    | zero => exact (R.mul_zero _).symm
    | succ k ih =>
      show R.max (maxNorm X k (fun i => X.smul a (v i))) (X.norm (X.smul a (v k))) =
           R.abs a * R.max (maxNorm X k v) (X.norm (v k))
      have hih : maxNorm X k (fun i => X.smul a (v i)) = R.abs a * maxNorm X k v := ih
      rw [hih, X.norm_smul]
      apply R.le_antisymm
      · exact R.max_le (R.mul_le_mul_of_nonneg_left (R.le_max_left _ _) (R.abs_nonneg a))
                       (R.mul_le_mul_of_nonneg_left (R.le_max_right _ _) (R.abs_nonneg a))
      · cases R.le_total (maxNorm X k v) (X.norm (v k)) with
        | inl h =>
          have h1 : R.max (maxNorm X k v) (X.norm (v k)) = X.norm (v k) := by unfold R.max; simp [h]
          rw [h1]; exact R.le_max_right _ _
        | inr h =>
          have h1 : R.max (maxNorm X k v) (X.norm (v k)) = maxNorm X k v := by
            unfold R.max; by_cases h' : maxNorm X k v ≤ X.norm (v k)
            · simp [h', R.le_antisymm h' h]
            · simp [h']
          rw [h1]; exact R.le_max_left _ _

-- CLAIM B (Finite-Block Projective Representation via rounding-toward-zero 1/2-net + Hahn-Banach!)
theorem finite_block_proj_rep {q : R} (hq : 1 < q) (X : BanachSpace) (M N : Nat) (hMN : M ≤ N)
    {C : R} (hC : 0 ≤ C)
    (w : (EllQVec hq X).Carrier → R)
    (hw_add : ∀ u v, w ((EllQVec hq X).add u v) = w u + w v)
    (hw_smul : ∀ a u, w ((EllQVec hq X).smul a u) = a * w u)
    (hw_blk : ∀ u, w (ellQBlock hq X M N u) = w u)
    (hw_le : ∀ u, R.abs (w u) ≤ C * epsNorm hq X u) :
    ∃ (K : Nat) (α : Nat → Nat → R) (z : Nat → (Dual X).Carrier),
      (∀ k < K, InUnitBallEllQ (conjExp q) (α k)) ∧
      (∀ k < K, ∀ n, ¬(M ≤ n ∧ n < N) → α k n = 0) ∧
      finSum (fun k => (z k).opNorm) K ≤ (1 + 1) * C ∧
      ∀ u : (EllQVec hq X).Carrier,
        w u = finSum (fun k => finSum (fun n => α k n * (z k).toFun (u.val n)) N) K := by
  classical
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  by_cases hd0 : N = M
  · -- Empty block [M, M): w u = 0 for all u!
    refine ⟨0, fun _ _ => 0, fun _ => BoundedLinearMap.zero X RealBanach,
            fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
            R.mul_nonneg h2pos.1 hC, fun u => ?_⟩
    rw [finSum_zero, ← hw_blk u]
    have hb0 : ellQBlock hq X M N u = (EllQVec hq X).zero := by
      apply Subtype.ext; funext n
      show (if M ≤ n ∧ n < N then u.val n else X.zero) = X.zero
      have hnot : ¬(M ≤ n ∧ n < N) := by omega
      simp [hnot]
    rw [hb0]
    have h0 := hw_smul 0 (EllQVec hq X).zero
    rwa [(EllQVec hq X).zero_smul, R.zero_mul] at h0
  · let d := N - M
    have hd_pos : 0 < d := by omega
    let m := 2 * d
    have hm_pos : 0 < m := by omega
    let B := 2 * m + 1
    have hB_pos : 0 < B := by omega
    let K := natPowNat B d
    -- Raw grid vector for index k < K
    let rawVec : Nat → Nat → R := fun k n =>
      if M ≤ n ∧ n < N then (R.ofNat (digit B k (n - M)) - R.ofNat m) / R.ofNat m else 0
    -- Filter to unit ball of ℓ_{q*}: if rawVec k ∈ B_{ℓ_{q*}}, keep it, else 0
    let α : Nat → Nat → R := fun k =>
      if InUnitBallEllQ (conjExp q) (rawVec k) then rawVec k else (fun _ => 0)
    have hα_ball : ∀ k, InUnitBallEllQ (conjExp q) (α k) := by
      intro k; unfold α; split
      · assumption
      · intro L
        have h0 : ∀ l, finSum (fun _ => R.rpow (R.abs (0 : R)) (conjExp q)) l = 0 := by
          intro l; induction l with
          | zero => rfl
          | succ j ihj => rw [finSum_succ, ihj, R.abs_zero, R.rpow_zero_base, R.add_zero]
        rw [h0 L]; exact R.zero_lt_one.1
    have hα_supp : ∀ k n, ¬(M ≤ n ∧ n < N) → α k n = 0 := by
      intro k n hn; unfold α; split
      · show (if M ≤ n ∧ n < N then _ else 0) = 0; simp [hn]
      · rfl
    -- Map Ψ : EllQVec hq X → ProdVec X defined by Ψ u k = ∑_{n < N} α k n • u n
    let Ψ : (EllQVec hq X).Carrier → (ProdVec X).Carrier := fun u k =>
      X.bFinSum (fun n => X.smul (α k n) (u.val n)) N
    have hΨ_add : ∀ u v, Ψ ((EllQVec hq X).add u v) = (ProdVec X).add (Ψ u) (Ψ v) := by
      intro u v; funext k
      show X.bFinSum (fun n => X.smul (α k n) (X.add (u.val n) (v.val n))) N =
           X.add (X.bFinSum (fun n => X.smul (α k n) (u.val n)) N) (X.bFinSum (fun n => X.smul (α k n) (v.val n)) N)
      have hgen : ∀ L, X.bFinSum (fun n => X.smul (α k n) (X.add (u.val n) (v.val n))) L =
                       X.add (X.bFinSum (fun n => X.smul (α k n) (u.val n)) L) (X.bFinSum (fun n => X.smul (α k n) (v.val n)) L) := by
        intro L; induction L with
        | zero => exact (X.zero_add X.zero).symm
        | succ L ihL =>
          rw [BanachSpace.bFinSum, BanachSpace.bFinSum, BanachSpace.bFinSum, ihL, X.smul_add,
              X.add_assoc, ← X.add_assoc (X.bFinSum (fun n => X.smul (α k n) (v.val n)) L),
              X.add_comm (X.bFinSum (fun n => X.smul (α k n) (v.val n)) L),
              X.add_assoc (X.smul (α k L) (u.val L)), ← X.add_assoc]
      exact hgen N
    have hΨ_smul : ∀ a u, Ψ ((EllQVec hq X).smul a u) = (ProdVec X).smul a (Ψ u) := by
      intro a u; funext k
      show X.bFinSum (fun n => X.smul (α k n) (X.smul a (u.val n))) N =
           X.smul a (X.bFinSum (fun n => X.smul (α k n) (u.val n)) N)
      have hgen : ∀ L, X.bFinSum (fun n => X.smul (α k n) (X.smul a (u.val n))) L =
                       X.smul a (X.bFinSum (fun n => X.smul (α k n) (u.val n)) L) := by
        intro L; induction L with
        | zero => exact (X.smul_zero a).symm
        | succ L ihL =>
          rw [BanachSpace.bFinSum, BanachSpace.bFinSum, ihL, X.smul_add, ← X.mul_smul, ← X.mul_smul, R.mul_comm]
      exact hgen N
    -- Key 1/2-net estimate: epsNorm (ellQBlock M N u) ≤ 2 * maxNorm X K (Ψ u)!
    have hnet_est : ∀ u : (EllQVec hq X).Carrier,
        epsNorm hq X (ellQBlock hq X M N u) ≤ (1 + 1) * maxNorm X K (Ψ u) := by
      intro u
      let ub := ellQBlock hq X M N u
      have hα0 : InUnitBallEllQ (conjExp q) (fun _ => 0) := fun L => by
        have h0 : ∀ l, finSum (fun _ => R.rpow (R.abs (0 : R)) (conjExp q)) l = 0 := by
          intro l; induction l with
          | zero => rfl
          | succ j ihj => rw [finSum_succ, ihj, R.abs_zero, R.rpow_zero_base, R.add_zero]
        rw [h0 L]; exact R.zero_lt_one.1
      have hhalf : epsNorm hq X ub ≤ maxNorm X K (Ψ u) + epsNorm hq X ub / (1 + 1) := by
        apply R.sSup_le ⟨X.norm (ellQPairSum hq X ub (fun _ => 0) hα0), fun _ => 0, hα0, rfl⟩
        intro r ⟨γ, hγ, hr⟩
        rw [hr, ellQPairSum_block hq X M N u γ hγ]
        -- For each i < d, |γ(M+i)| ≤ 1, round toward 0!
        have hγ_le1 : ∀ i < d, R.abs (γ (M + i)) ≤ 1 := by
          intro i _
          have h1 : R.rpow (R.abs (γ (M + i))) (conjExp q) ≤ 1 := by
            have hgen : ∀ L, M + i < L → R.rpow (R.abs (γ (M + i))) (conjExp q) ≤ finSum (fun n => R.rpow (R.abs (γ n)) (conjExp q)) L := by
              intro L; induction L with
              | zero => intro h; exact absurd h (Nat.not_lt_zero _)
              | succ L ihL =>
                intro hlt; rw [finSum_succ]
                cases Nat.lt_succ_iff_lt_or_eq.mp hlt with
                | inl h => exact R.le_trans (ihL h) (by have := R.add_le_add_right (R.rpow_nonneg (R.abs (γ L)) (conjExp q)) (finSum (fun n => R.rpow (R.abs (γ n)) (conjExp q)) L); rwa [R.zero_add, R.add_comm] at this)
                | inr heq => subst heq; have := R.add_le_add_right (finSum_nonneg (M + i) fun j _ => R.rpow_nonneg (R.abs (γ j)) (conjExp q)) (R.rpow (R.abs (γ (M + i))) (conjExp q)); rwa [R.zero_add] at this
            exact R.le_trans (hgen (M + i + 1) (Nat.lt_succ_self _)) (hγ (M + i + 1))
          have hqspos : 0 < conjExp q := R.lt_trans R.zero_lt_one (conjExp_gt_one hq)
          have h2 := R.rpow_mono (R.rpow_nonneg _ _) h1 (R.inv_pos hqspos)
          rwa [R.rpow_rpow (R.abs_nonneg _), R.mul_inv_cancel hqspos.2.symm, R.rpow_one_exp (R.abs_nonneg _), R.rpow_one_base] at h2
        let c : Nat → Nat := fun i => if hi : i < d then Classical.choose (round_toward_zero m hm_pos (γ (M + i)) (hγ_le1 i hi)) else 0
        have hc_lt : ∀ i < d, c i < B := fun i hi => by
          unfold c; simp only [hi, ↓reduceDIte]; exact (Classical.choose_spec (round_toward_zero m hm_pos (γ (M + i)) (hγ_le1 i hi))).1
        let k0 := encodeDigits B c d
        have hk0_lt : k0 < K := encodeDigits_lt B hB_pos c d hc_lt
        have hraw_le : ∀ n, R.abs (rawVec k0 n) ≤ R.abs (γ n) := by
          intro n; unfold rawVec
          by_cases hn : M ≤ n ∧ n < N
          · simp only [hn, ↓reduceIte]
            have hi : n - M < d := by omega
            have hdig := digit_encodeDigits B hB_pos c d hc_lt (n - M) hi
            rw [hdig]
            have hspec : R.abs ((R.ofNat (c (n - M)) - R.ofNat m) / R.ofNat m) ≤ R.abs (γ (M + (n - M))) := by
              have hs := (Classical.choose_spec (round_toward_zero m hm_pos (γ (M + (n - M))) (hγ_le1 (n - M) hi))).2.1
              have hci : c (n - M) = Classical.choose (round_toward_zero m hm_pos (γ (M + (n - M))) (hγ_le1 (n - M) hi)) := by
                unfold c; simp only [hi, ↓reduceDIte]
              rw [hci]; exact hs
            have hmn : M + (n - M) = n := by omega
            rwa [hmn] at hspec
          · simp only [hn, ↓reduceIte, R.abs_zero]; exact R.abs_nonneg _
        have hraw_ball : InUnitBallEllQ (conjExp q) (rawVec k0) := by
          intro L
          have hqspos : 0 < conjExp q := R.lt_trans R.zero_lt_one (conjExp_gt_one hq)
          exact R.le_trans (finSum_le L fun n _ => R.rpow_mono (R.abs_nonneg _) (hraw_le n) hqspos) (hγ L)
        have hαk0 : α k0 = rawVec k0 := by unfold α; simp only [hraw_ball, ↓reduceIte]
        have herr_n : ∀ n, M ≤ n ∧ n < N → R.abs (γ n - α k0 n) ≤ R.inv (R.ofNat m) := by
          intro n hn
          rw [hαk0]; unfold rawVec; simp only [hn, ↓reduceIte]
          have hi : n - M < d := by omega
          have hdig := digit_encodeDigits B hB_pos c d hc_lt (n - M) hi
          rw [hdig]
          have hspec : R.abs (γ (M + (n - M)) - (R.ofNat (c (n - M)) - R.ofNat m) / R.ofNat m) ≤ R.inv (R.ofNat m) := by
            have hs := (Classical.choose_spec (round_toward_zero m hm_pos (γ (M + (n - M))) (hγ_le1 (n - M) hi))).2.2
            have hci : c (n - M) = Classical.choose (round_toward_zero m hm_pos (γ (M + (n - M))) (hγ_le1 (n - M) hi)) := by
              unfold c; simp only [hi, ↓reduceDIte]
            rw [hci]; exact hs
          have hmn : M + (n - M) = n := by omega
          rwa [hmn] at hspec
        -- Split ∑ γ n • u n = Ψ u k0 + ∑ (γ n - α k0 n) • u n (for M ≤ n < N)
        have hdiff_vec : X.bFinSum (fun n => if M ≤ n ∧ n < N then X.smul (γ n) (u.val n) else X.zero) N =
            X.add (Ψ u k0) (X.bFinSum (fun n => if M ≤ n ∧ n < N then X.smul (γ n - α k0 n) (u.val n) else X.zero) N) := by
          have hgen : ∀ L, X.bFinSum (fun n => if M ≤ n ∧ n < N then X.smul (γ n) (u.val n) else X.zero) L =
              X.add (X.bFinSum (fun n => X.smul (α k0 n) (u.val n)) L)
                    (X.bFinSum (fun n => if M ≤ n ∧ n < N then X.smul (γ n - α k0 n) (u.val n) else X.zero) L) := by
            intro L; induction L with
            | zero => exact (X.zero_add X.zero).symm
            | succ L ihL =>
              rw [BanachSpace.bFinSum, BanachSpace.bFinSum, BanachSpace.bFinSum, ihL]
              have hL_eq : (if M ≤ L ∧ L < N then X.smul (γ L) (u.val L) else X.zero) =
                           X.add (X.smul (α k0 L) (u.val L)) (if M ≤ L ∧ L < N then X.smul (γ L - α k0 L) (u.val L) else X.zero) := by
                by_cases hL : M ≤ L ∧ L < N
                · simp [hL]
                  rw [← X.add_smul]
                  have e : α k0 L + (γ L - α k0 L) = γ L := by
                    show α k0 L + (γ L + -(α k0 L)) = γ L
                    rw [R.add_comm (γ L), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
                  rw [e]
                · simp [hL, hα_supp k0 L hL, X.zero_smul, X.zero_add]
              rw [hL_eq, X.add_assoc, ← X.add_assoc (X.bFinSum (fun n => if M ≤ n ∧ n < N then X.smul (γ n - α k0 n) (u.val n) else X.zero) L),
                  X.add_comm (X.bFinSum (fun n => if M ≤ n ∧ n < N then X.smul (γ n - α k0 n) (u.val n) else X.zero) L),
                  X.add_assoc (X.smul (α k0 L) (u.val L)), ← X.add_assoc]
          exact hgen N
        rw [hdiff_vec]
        apply R.le_trans (X.norm_add_le _ _)
        apply R.add_le_add (norm_le_maxNorm X K (Ψ u) hk0_lt)
        -- Bound ‖∑_{M ≤ n < N} (γ n - α k0 n) • u n‖ ≤ (d / m) * epsNorm ub = epsNorm ub / 2!
        have herr_sum : X.norm (X.bFinSum (fun n => if M ≤ n ∧ n < N then X.smul (γ n - α k0 n) (u.val n) else X.zero) N) ≤
                        epsNorm hq X ub / (1 + 1) := by
          have h1 := X.bFinSum_norm_le (fun n => if M ≤ n ∧ n < N then X.smul (γ n - α k0 n) (u.val n) else X.zero) N
          have h2 : finSum (fun n => X.norm (if M ≤ n ∧ n < N then X.smul (γ n - α k0 n) (u.val n) else X.zero)) N ≤
                    finSum (fun n => if M ≤ n ∧ n < N then R.inv (R.ofNat m) * epsNorm hq X ub else 0) N := by
            apply finSum_le N; intro n _
            by_cases hn : M ≤ n ∧ n < N
            · simp [hn]
              rw [X.norm_smul]
              have hcoord : X.norm (u.val n) ≤ epsNorm hq X ub := by
                have hub_n : ub.val n = u.val n := by show (if M ≤ n ∧ n < N then u.val n else X.zero) = _; simp [hn]
                rw [← hub_n]; exact norm_coord_le_epsNorm hq X ub n
              exact R.le_trans (R.mul_le_mul_of_nonneg_right (herr_n n hn) (X.norm_nonneg _))
                               (R.mul_le_mul_of_nonneg_left hcoord (R.inv_pos (R.ofNat_pos hm_pos)).1)
            · simp [hn, X.norm_zero]; exact R.le_refl 0
          have hcount : finSum (fun n => if M ≤ n ∧ n < N then R.inv (R.ofNat m) * epsNorm hq X ub else 0) N =
                        R.ofNat d * (R.inv (R.ofNat m) * epsNorm hq X ub) := by
            have hgen : ∀ j, j ≤ d →
                finSum (fun n => if M ≤ n ∧ n < N then R.inv (R.ofNat m) * epsNorm hq X ub else 0) (M + j) =
                R.ofNat j * (R.inv (R.ofNat m) * epsNorm hq X ub) := by
              intro j; induction j with
              | zero =>
                intro _; simp only [Nat.add_zero]
                have h0 : ∀ l, l ≤ M → finSum (fun n => if M ≤ n ∧ n < N then R.inv (R.ofNat m) * epsNorm hq X ub else 0) l = 0 := by
                  intro l; induction l with
                  | zero => intro _; rfl
                  | succ l ihl =>
                    intro hl; rw [finSum_succ, ihl (by omega)]
                    have hnot : ¬(M ≤ l ∧ l < N) := by omega
                    simp [hnot, R.add_zero]
                rw [h0 M (Nat.le_refl M)]; show (0 : R) = (0 : R) * _; rw [R.zero_mul]
              | succ j ihj =>
                intro hj
                rw [← Nat.add_assoc, finSum_succ, ihj (by omega)]
                have hin : M ≤ M + j ∧ M + j < N := by omega
                simp [hin, R.ofNat_succ, R.add_mul, R.one_mul]
            have hNeq : N = M + d := by omega
            have h := hgen d (Nat.le_refl d); rwa [← hNeq] at h
          have hdm : R.ofNat d * R.inv (R.ofNat m) = R.inv (1 + 1) := by
            have hm_eq : R.ofNat m = (1 + 1) * R.ofNat d := by
              show R.ofNat (2 * d) = (1 + 1) * R.ofNat d
              rw [R.ofNat_mul, show R.ofNat 2 = 1 + 1 from R.ofNat_add 1 1]
            rw [hm_eq, R.inv_mul_eq h2pos.2.symm (R.ofNat_pos hd_pos).2.symm,
                R.mul_comm (R.inv (1 + 1)), ← R.mul_assoc, R.mul_inv_cancel (R.ofNat_pos hd_pos).2.symm, R.one_mul]
          rw [hcount, ← R.mul_assoc, hdm, R.mul_comm] at h2
          exact R.le_trans h1 h2
        exact herr_sum
      -- From epsNorm ub ≤ maxNorm + epsNorm ub / 2, multiply by 2 to get epsNorm ub ≤ 2 * maxNorm!
      have hmul := R.mul_le_mul_of_nonneg_left hhalf h2pos.1
      rw [R.mul_add] at hmul
      have hc : (1 + 1) * (epsNorm hq X ub / (1 + 1)) = epsNorm hq X ub := by
        rw [R.mul_comm, R.div_mul_cancel h2pos.2.symm]
      rw [hc, R.add_mul, R.one_mul] at hmul
      have hsub := R.add_le_add_right hmul (-(epsNorm hq X ub))
      rwa [R.add_assoc, R.add_neg_cancel, R.add_zero, R.add_assoc, R.add_neg_cancel, R.add_zero] at hsub
    -- Apply Hahn-Banach on (ProdVec X, fun v => ((1+1) * C) * maxNorm X K v) to extend w from im(Ψ)!
    let W : (ProdVec X).Carrier → Prop := fun v => ∃ u : (EllQVec hq X).Carrier, v = Ψ u
    have hwell : ∀ u1 u2 : (EllQVec hq X).Carrier, Ψ u1 = Ψ u2 → w u1 = w u2 := by
      intro u1 u2 heq
      have hdiff : Ψ ((EllQVec hq X).sub u1 u2) = (ProdVec X).zero := by
        unfold RVec.sub; rw [hΨ_add, (EllQVec hq X).neg_eq_neg_one_smul, hΨ_smul]
        rw [← heq]
        funext k; show X.add (Ψ u1 k) (X.smul (-1) (Ψ u1 k)) = X.zero
        rw [← X.neg_eq_neg_one_smul, X.add_neg]
      have hmax0 : maxNorm X K (Ψ ((EllQVec hq X).sub u1 u2)) = 0 := by
        rw [hdiff]
        apply R.le_antisymm _ (maxNorm_nonneg X K _)
        exact maxNorm_le X K _ (R.le_refl 0) fun k _ => by show X.norm X.zero ≤ 0; rw [X.norm_zero]; exact R.le_refl 0
      have hle0 : R.abs (w ((EllQVec hq X).sub u1 u2)) ≤ 0 := by
        rw [← hw_blk]
        have h1 := hw_le (ellQBlock hq X M N ((EllQVec hq X).sub u1 u2))
        have h2 := R.mul_le_mul_of_nonneg_left (hnet_est ((EllQVec hq X).sub u1 u2)) hC
        rw [hmax0, R.mul_zero, R.mul_zero] at h2
        exact R.le_trans h1 h2
      have hw0 := R.abs_eq_zero.mp (R.le_antisymm hle0 (R.abs_nonneg _))
      unfold RVec.sub at hw0
      rw [hw_add, (EllQVec hq X).neg_eq_neg_one_smul, hw_smul, R.neg_mul, R.one_mul] at hw0
      have h3 := congrArg (fun z => z + w u2) hw0
      rw [R.zero_add, R.add_assoc, R.add_comm (-(w u2)), R.add_neg_cancel, R.add_zero] at h3
      exact h3
    let f0 : (ProdVec X).Carrier → R := fun v => if h : W v then w (Classical.choose h) else 0
    have hf0_eq : ∀ u : (EllQVec hq X).Carrier, f0 (Ψ u) = w u := by
      intro u; have hu : W (Ψ u) := ⟨u, rfl⟩
      unfold f0; simp only [hu, ↓reduceDIte]
      exact hwell _ u (Classical.choose_spec hu).symm
    obtain ⟨F, hFadd, hFsmul, hFext, hFle⟩ := hahn_banach_extend
      (maxNorm_isSeminorm X K ((1 + 1) * C) (R.mul_nonneg h2pos.1 hC))
      W ⟨(EllQVec hq X).zero, by
          funext k; show X.zero = X.bFinSum (fun n => X.smul (α k n) X.zero) N
          have h0 : ∀ L, X.bFinSum (fun n => X.smul (α k n) X.zero) L = X.zero := by
            intro L; induction L with
            | zero => rfl
            | succ L ihL => rw [BanachSpace.bFinSum, ihL, X.smul_zero, X.zero_add]
          exact (h0 N).symm⟩
      (fun {_ _} ⟨u1, h1⟩ ⟨u2, h2⟩ => ⟨(EllQVec hq X).add u1 u2, by rw [h1, h2, hΨ_add]⟩)
      (fun a {_} ⟨u1, h1⟩ => ⟨(EllQVec hq X).smul a u1, by rw [h1, hΨ_smul]⟩)
      f0
      (fun {_ _} ⟨u1, h1⟩ ⟨u2, h2⟩ => by rw [h1, h2, ← hΨ_add, hf0_eq, hf0_eq, hf0_eq, hw_add])
      (fun a {_} ⟨u1, h1⟩ => by rw [h1, ← hΨ_smul, hf0_eq, hf0_eq, hw_smul])
      (fun {_} ⟨u, hu⟩ => by
        rw [hu, hf0_eq u, ← hw_blk u]
        have h1 := R.le_trans (R.le_abs _) (hw_le (ellQBlock hq X M N u))
        have h2 := R.mul_le_mul_of_nonneg_left (hnet_est u) hC
        rw [← R.mul_assoc, R.mul_comm C (1 + 1)] at h2
        exact R.le_trans h1 h2)
    -- Extract coordinate functionals z k ∈ Dual X from F!
    let single : Nat → X.Carrier → (ProdVec X).Carrier := fun k x i => if i = k then x else X.zero
    have hsingle_add : ∀ k x y, single k (X.add x y) = (ProdVec X).add (single k x) (single k y) := by
      intro k x y; funext i
      show (if i = k then X.add x y else X.zero) = X.add (if i = k then x else X.zero) (if i = k then y else X.zero)
      by_cases hi : i = k
      · simp [hi]
      · simp [hi, X.zero_add]
    have hsingle_smul : ∀ k a x, single k (X.smul a x) = (ProdVec X).smul a (single k x) := by
      intro k a x; funext i
      show (if i = k then X.smul a x else X.zero) = X.smul a (if i = k then x else X.zero)
      by_cases hi : i = k
      · simp [hi]
      · simp [hi, X.smul_zero]
    let z : Nat → (Dual X).Carrier := fun k => {
      toFun := fun x => F (single k x),
      map_add := fun x y => by show F (single k (X.add x y)) = F (single k x) + F (single k y); rw [hsingle_add, hFadd],
      map_smul := fun a x => by show F (single k (X.smul a x)) = a * F (single k x); rw [hsingle_smul, hFsmul],
      bounded := ⟨(1 + 1) * C, R.mul_nonneg h2pos.1 hC, fun x => by
        have h1 := hFle (single k x)
        have hmax : maxNorm X K (single k x) ≤ X.norm x :=
          maxNorm_le X K _ (X.norm_nonneg x) fun i _ => by
            unfold single; by_cases hi : i = k
            · simp [hi]; exact R.le_refl _
            · simp [hi, X.norm_zero]; exact X.norm_nonneg x
        exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left hmax (R.mul_nonneg h2pos.1 hC))⟩
    }
    -- Prove ∑_{k < K} ‖z k‖ ≤ 2 * C!
    have hsum_z : finSum (fun k => (z k).opNorm) K ≤ (1 + 1) * C := by
      apply R.le_of_forall_pos_le_add
      intro ε hε
      have hKpos : 0 < K := by
        have hgen : ∀ n, 0 < natPowNat B n := by
          intro n; induction n with
          | zero => exact Nat.zero_lt_one
          | succ n ihn => exact Nat.mul_pos hB_pos ihn
        exact hgen d
      have hεK : 0 < ε / R.ofNat K := R.div_pos hε (R.ofNat_pos hKpos)
      -- For each k < K, pick x_k ∈ X with ‖x_k‖ ≤ 1 and z k x_k ≥ ‖z k‖ - ε/K!
      have hex_x : ∀ k, ∃ x : X.Carrier, X.norm x ≤ 1 ∧ (z k).opNorm - ε / R.ofNat K ≤ (z k).toFun x := by
        intro k
        have hnot_ub : ¬IsUpperBound (fun r => ∃ x : X.Carrier, X.norm x ≤ 1 ∧ r = R.abs ((z k).toFun x))
            ((z k).opNorm - ε / R.ofNat K) := by
          intro hub
          have hle := R.sSup_le ⟨0, X.zero, by rw [X.norm_zero]; exact R.zero_lt_one.1, by rw [(z k).map_zero, R.abs_zero]⟩ hub
          have hlt : (z k).opNorm - ε / R.ofNat K < (z k).opNorm := by
            have := R.add_lt_add_right hεK ((z k).opNorm - ε / R.ofNat K); rw [R.zero_add] at this
            have e : ε / R.ofNat K + ((z k).opNorm - ε / R.ofNat K) = (z k).opNorm := by
              show _ + (_ + -_) = _; rw [R.add_comm (z k).opNorm, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
            rwa [e] at this
          exact (R.not_le.mpr hlt) hle
        have hex : ∃ x : X.Carrier, X.norm x ≤ 1 ∧ (z k).opNorm - ε / R.ofNat K < R.abs ((z k).toFun x) := by
          apply Classical.byContradiction; intro hall; apply hnot_ub
          intro r ⟨x, hx, hr⟩; rw [hr]
          exact Classical.byContradiction fun hlt => hall ⟨x, hx, R.not_le.mp hlt⟩
        obtain ⟨x, hx, hlt⟩ := hex
        cases R.le_total 0 ((z k).toFun x) with
        | inl hnn => rw [R.abs_of_nonneg hnn] at hlt; exact ⟨x, hx, hlt.1⟩
        | inr hnp =>
          rw [R.abs_of_nonpos hnp] at hlt
          refine ⟨X.neg x, by rwa [X.norm_neg], ?_⟩
          rw [(z k).map_neg]; exact hlt.1
      let v : (ProdVec X).Carrier := fun k => Classical.choose (hex_x k)
      have hv_norm : ∀ k, X.norm (v k) ≤ 1 := fun k => (Classical.choose_spec (hex_x k)).1
      have hv_val : ∀ k, (z k).opNorm - ε / R.ofNat K ≤ (z k).toFun (v k) := fun k => (Classical.choose_spec (hex_x k)).2
      -- v truncated to K is ∑_{k < K} single k (v k)
      let vK : (ProdVec X).Carrier := fun i => if i < K then v i else X.zero
      have hFvK : F vK = finSum (fun k => (z k).toFun (v k)) K := by
        have hgen : ∀ L, F (fun i => if i < L then v i else X.zero) = finSum (fun k => (z k).toFun (v k)) L := by
          intro L; induction L with
          | zero =>
            rw [finSum_zero]
            have h0 : (fun i => if i < 0 then v i else X.zero) = (ProdVec X).zero :=
              funext fun i => by show (if i < 0 then v i else X.zero) = X.zero; simp
            rw [h0]
            have hz := hFsmul 0 (ProdVec X).zero; rwa [(ProdVec X).zero_smul, R.zero_mul] at hz
          | succ L ihL =>
            rw [finSum_succ, ← ihL]
            have hadd : (fun i => if i < L + 1 then v i else X.zero) =
                        (ProdVec X).add (fun i => if i < L then v i else X.zero) (single L (v L)) := by
              funext i
              show (if i < L + 1 then v i else X.zero) = X.add (if i < L then v i else X.zero) (if i = L then v L else X.zero)
              by_cases h1 : i < L
              · have h2 : i < L + 1 := Nat.lt_succ_of_lt h1
                have h3 : i ≠ L := by omega
                simp [h1, h2, h3, X.add_zero]
              · by_cases h2 : i = L
                · subst h2; simp [X.zero_add]
                · have h3 : ¬(i < L + 1) := by omega
                  simp [h1, h2, h3, X.zero_add]
            rw [hadd]; exact hFadd _ _
        exact hgen K
      have hmax_le1 : maxNorm X K vK ≤ 1 :=
        maxNorm_le X K vK R.zero_lt_one.1 fun k hk => by unfold vK; simp only [hk, ↓reduceIte]; exact hv_norm k
      have hF_le : F vK ≤ (1 + 1) * C := by
        have h1 := R.le_trans (R.le_abs _) (hFle vK)
        have h2 := R.mul_le_mul_of_nonneg_left hmax_le1 (R.mul_nonneg h2pos.1 hC)
        rw [R.mul_one] at h2
        exact R.le_trans h1 h2
      rw [hFvK] at hF_le
      have hsum_lb := finSum_le K fun k _ => hv_val k
      rw [finSum_sub, finSum_const, R.mul_comm (R.ofNat K), R.div_mul_cancel (R.ofNat_pos hKpos).2.symm] at hsum_lb
      have hcomb := R.le_trans hsum_lb hF_le
      have h3 := R.add_le_add_right hcomb ε
      have e : finSum (fun k => (z k).opNorm) K - ε + ε = finSum (fun k => (z k).opNorm) K := by
        show _ + -ε + ε = _; rw [R.add_assoc, R.add_comm (-ε) ε, R.add_neg_cancel, R.add_zero]
      rwa [e] at h3
    -- Finally, show w u = ∑_{k < K} ∑_{n < N} α k n * (z k) (u n)!
    refine ⟨K, α, z, fun k _ => hα_ball k, fun k _ n hn => hα_supp k n hn, hsum_z, fun u => ?_⟩
    rw [← hf0_eq u, ← hFext (Ψ u) ⟨u, rfl⟩]
    -- F (Ψ u) = F (Ψ u truncated to K) = ∑_{k < K} z k (Ψ u k) = ∑_{k < K} ∑_{n < N} α k n * z k (u n)
    have hF_trunc : F (Ψ u) = F (fun i => if i < K then Ψ u i else X.zero) := by
      have hdiff0 : maxNorm X K ((ProdVec X).sub (Ψ u) (fun i => if i < K then Ψ u i else X.zero)) = 0 := by
        apply R.le_antisymm _ (maxNorm_nonneg X K _)
        exact maxNorm_le X K _ (R.le_refl 0) fun k hk => by
          show X.norm (X.add (Ψ u k) (X.neg (if k < K then Ψ u k else X.zero))) ≤ 0
          simp only [hk, ↓reduceIte, X.add_neg, X.norm_zero]; exact R.le_refl 0
      have hle0 : R.abs (F ((ProdVec X).sub (Ψ u) (fun i => if i < K then Ψ u i else X.zero))) ≤ 0 := by
        have h := hFle ((ProdVec X).sub (Ψ u) (fun i => if i < K then Ψ u i else X.zero))
        rwa [hdiff0, R.mul_zero] at h
      have h0 := R.abs_eq_zero.mp (R.le_antisymm hle0 (R.abs_nonneg _))
      let tK : (ProdVec X).Carrier := fun i => if i < K then Ψ u i else X.zero
      have h0' : F ((ProdVec X).add (Ψ u) ((ProdVec X).neg tK)) = 0 := h0
      rw [hFadd, (ProdVec X).neg_eq_neg_one_smul tK, hFsmul, R.neg_mul, R.one_mul] at h0'
      have h3 := congrArg (fun r => r + F tK) h0'
      rw [R.zero_add, R.add_assoc, R.add_comm (-(F tK)), R.add_neg_cancel, R.add_zero] at h3
      exact h3
    rw [hF_trunc]
    have hFsum : ∀ L, F (fun i => if i < L then Ψ u i else X.zero) = finSum (fun k => (z k).toFun (Ψ u k)) L := by
      intro L; induction L with
      | zero =>
        rw [finSum_zero]
        have h0 : (fun i => if i < 0 then Ψ u i else X.zero) = (ProdVec X).zero :=
          funext fun i => by show (if i < 0 then Ψ u i else X.zero) = X.zero; simp
        rw [h0]; have hz := hFsmul 0 (ProdVec X).zero; rwa [(ProdVec X).zero_smul, R.zero_mul] at hz
      | succ L ihL =>
        rw [finSum_succ, ← ihL]
        have hadd : (fun i => if i < L + 1 then Ψ u i else X.zero) =
                    (ProdVec X).add (fun i => if i < L then Ψ u i else X.zero) (single L (Ψ u L)) := by
          funext i
          show (if i < L + 1 then Ψ u i else X.zero) = X.add (if i < L then Ψ u i else X.zero) (if i = L then Ψ u L else X.zero)
          by_cases h1 : i < L
          · have h2 : i < L + 1 := Nat.lt_succ_of_lt h1
            have h3 : i ≠ L := by omega
            simp [h1, h2, h3, X.add_zero]
          · by_cases h2 : i = L
            · subst h2; simp [X.zero_add]
            · have h3 : ¬(i < L + 1) := by omega
              simp [h1, h2, h3, X.zero_add]
        rw [hadd]; exact hFadd _ _
    rw [hFsum K]
    apply finSum_eq_of_eq; intro k _
    show (z k).toFun (X.bFinSum (fun n => X.smul (α k n) (u.val n)) N) =
         finSum (fun n => α k n * (z k).toFun (u.val n)) N
    have hgen : ∀ L, (z k).toFun (X.bFinSum (fun n => X.smul (α k n) (u.val n)) L) =
                     finSum (fun n => α k n * (z k).toFun (u.val n)) L := by
      intro L; induction L with
      | zero => exact (z k).map_zero
      | succ L ihL =>
        rw [BanachSpace.bFinSum, finSum_succ]
        have h1 : (z k).toFun (X.add (X.bFinSum (fun n => X.smul (α k n) (u.val n)) L) (X.smul (α k L) (u.val L))) =
                  (z k).toFun (X.bFinSum (fun n => X.smul (α k n) (u.val n)) L) + (z k).toFun (X.smul (α k L) (u.val L)) :=
          (z k).map_add _ _
        have h2 : (z k).toFun (X.smul (α k L) (u.val L)) = α k L * (z k).toFun (u.val L) := (z k).map_smul _ _
        rw [h1, ihL, h2]
    exact hgen N

end KimZhengProblem2

namespace KimZhengProblem2

-- ============================================================================
-- SECTION 8a: Claim C (Full Measure-Free Choi-Kim Representation Theorem)
-- ============================================================================

noncomputable def halfPow : Nat → R
  | 0 => 1
  | n + 1 => halfPow n / (1 + 1)

theorem halfPow_pos (n : Nat) : 0 < halfPow n := by
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  induction n with
  | zero => exact R.zero_lt_one
  | succ n ih => exact R.div_pos ih h2pos

theorem halfPow_add_self (n : Nat) : halfPow (n + 1) + halfPow (n + 1) = halfPow n := by
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  show halfPow n * R.inv (1 + 1) + halfPow n * R.inv (1 + 1) = halfPow n
  rw [← R.mul_add]
  have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
  rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]

theorem finSum_halfPow_eq (N : Nat) : finSum halfPow N + (1 + 1) * halfPow N = 1 + 1 := by
  induction N with
  | zero => rw [finSum_zero, R.zero_add]; exact R.mul_one (1 + 1)
  | succ N ih =>
    rw [finSum_succ, R.add_assoc]
    have h2 : halfPow N + (1 + 1) * halfPow (N + 1) = (1 + 1) * halfPow N := by
      rw [R.add_mul (1 : R) 1 (halfPow (N + 1)), R.one_mul, halfPow_add_self N,
          R.add_mul (1 : R) 1 (halfPow N), R.one_mul]
    rw [h2, ih]

theorem finSum_halfPow_le (N : Nat) : finSum halfPow N ≤ 1 + 1 := by
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  have hnn : 0 ≤ (1 + 1) * halfPow N := R.mul_nonneg h2pos.1 (halfPow_pos N).1
  have h1 := R.add_le_add_right hnn (finSum halfPow N)
  rwa [R.zero_add, R.add_comm ((1 + 1) * halfPow N), finSum_halfPow_eq N] at h1


theorem halfPow_le_inv_nat (n : Nat) : halfPow n ≤ R.inv (R.ofNat (n + 1)) := by
  -- Prove (n + 1) * halfPow n ≤ 1 by induction!
  have hmul : R.ofNat (n + 1) * halfPow n ≤ 1 := by
    induction n with
    | zero => show (1 : R) * 1 ≤ 1; rw [R.one_mul]; exact R.le_refl 1
    | succ n ih =>
      have hle : R.ofNat (n + 2) ≤ (1 + 1) * R.ofNat (n + 1) := by
        rw [R.add_mul, R.one_mul, R.ofNat_succ (n + 1)]
        have h1 : (1 : R) ≤ R.ofNat (n + 1) := by
          rw [R.ofNat_succ]; have := R.add_le_add_right (R.ofNat_nonneg n) 1; rwa [R.zero_add] at this
        exact R.add_le_add (R.le_refl _) h1
      have h1 := R.mul_le_mul_of_nonneg_right hle (halfPow_pos (n + 1)).1
      rw [R.mul_assoc, R.mul_comm (1 + 1), R.mul_assoc, R.mul_comm (halfPow (n + 1)) (1 + 1)] at h1
      have h2 : (1 + 1) * halfPow (n + 1) = halfPow n := by
        rw [R.add_mul, R.one_mul, halfPow_add_self n]
      rw [h2] at h1
      exact R.le_trans h1 ih
  have hpos := R.ofNat_pos (Nat.succ_pos n)
  have h1 := R.mul_le_mul_of_nonneg_left hmul (R.inv_pos hpos).1
  rwa [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel hpos.2.symm, R.one_mul, R.mul_one] at h1

-- Helper: finSum of nonnegative terms over a finite set of indices j < J bounded by sum over r < R_max
-- Specifically: for Cantor-paired (r, k) = cantorUnpair j, r ≤ j always!
theorem cantorUnpair_fst_le (j : Nat) : (cantorUnpair j).1 ≤ j := by
  have h := cantorPair_unpair j
  unfold cantorPair at h
  let m := (cantorUnpair j).1
  let n := (cantorUnpair j).2
  have hge : m ≤ (m + n) * (m + n + 1) / 2 + n := by
    have h1 : 2 * m ≤ (m + n) * (m + n + 1) := by
      cases m with
      | zero => exact Nat.zero_le _
      | succ m' =>
        have h2 : 2 ≤ m' + 1 + n + 1 := by omega
        have h3 : (m' + 1) * 2 ≤ (m' + 1 + n) * (m' + 1 + n + 1) :=
          Nat.mul_le_mul (by omega) h2
        omega
    omega
  exact Nat.le_trans hge (Nat.le_of_eq h)

-- Helper: finSum of a function over j < J where each j maps to (r, k) = cantorUnpair j
theorem finSum_cantor_le_double (f : Nat → Nat → R) (hf : ∀ r k, 0 ≤ f r k) (J : Nat) :
    finSum (fun j => f (cantorUnpair j).1 (cantorUnpair j).2) J ≤
    finSum (fun r => finSum (fun k => f r k) (J + 1)) (J + 1) := by
  -- Prove for any R0 K0 with ∀ j < J, (cantorUnpair j).1 < R0 ∧ (cantorUnpair j).2 < K0!
  have hgen : ∀ R0 K0 M : Nat, M ≤ J →
      (∀ j < M, (cantorUnpair j).1 < R0 ∧ (cantorUnpair j).2 < K0) →
      finSum (fun j => f (cantorUnpair j).1 (cantorUnpair j).2) M ≤
      finSum (fun r => finSum (fun k => if cantorPair r k < M then f r k else 0) K0) R0 := by
    intro R0 K0 M hMJ hbd
    induction M with
    | zero =>
      rw [finSum_zero]
      exact finSum_nonneg R0 fun r _ => finSum_nonneg K0 fun k _ => by simp; exact R.le_refl 0
    | succ M ihM =>
      rw [finSum_succ]
      have hbdM : ∀ j < M, (cantorUnpair j).1 < R0 ∧ (cantorUnpair j).2 < K0 :=
        fun j hj => hbd j (Nat.lt_succ_of_lt hj)
      have h1 := ihM (Nat.le_trans (Nat.le_succ M) hMJ) hbdM
      let r0 := (cantorUnpair M).1
      let k0 := (cantorUnpair M).2
      have hr0 : r0 < R0 := (hbd M (Nat.lt_succ_self M)).1
      have hk0 : k0 < K0 := (hbd M (Nat.lt_succ_self M)).2
      -- Show RHS(M+1) = RHS(M) + f r0 k0!
      have hstep_rhs : finSum (fun r => finSum (fun k => if cantorPair r k < M + 1 then f r k else 0) K0) R0 =
                       finSum (fun r => finSum (fun k => if cantorPair r k < M then f r k else 0) K0) R0 + f r0 k0 := by
        -- Indicator difference: (if cantorPair r k < M+1 then f else 0) = (if < M then f else 0) + (if r = r0 ∧ k = k0 then f r0 k0 else 0)
        have hdiff : ∀ r k, (if cantorPair r k < M + 1 then f r k else 0) =
            (if cantorPair r k < M then f r k else 0) + (if r = r0 ∧ k = k0 then f r0 k0 else 0) := by
          intro r k
          by_cases hlt : cantorPair r k < M
          · have hlt1 : cantorPair r k < M + 1 := Nat.lt_succ_of_lt hlt
            have hne : ¬(r = r0 ∧ k = k0) := by
              intro ⟨h1, h2⟩; subst h1 h2; rw [cantorPair_unpair M] at hlt; omega
            simp [hlt, hlt1, hne, R.add_zero]
          · by_cases heq : cantorPair r k = M
            · have hlt1 : cantorPair r k < M + 1 := by omega
              have hpair : r = r0 ∧ k = k0 := by
                have h := congrArg cantorUnpair heq
                rw [cantorUnpair_pair] at h
                exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
              rcases hpair with ⟨rfl, rfl⟩
              simp [hlt, hlt1, R.zero_add]
            · have hnot1 : ¬(cantorPair r k < M + 1) := by omega
              have hne : ¬(r = r0 ∧ k = k0) := by
                intro ⟨h1, h2⟩; subst h1 h2; rw [cantorPair_unpair M] at heq; exact heq rfl
              simp [hlt, hnot1, hne, R.add_zero]
        have hrew : finSum (fun r => finSum (fun k => if cantorPair r k < M + 1 then f r k else 0) K0) R0 =
                    finSum (fun r => finSum (fun k => if cantorPair r k < M then f r k else 0) K0 +
                                     finSum (fun k => if r = r0 ∧ k = k0 then f r0 k0 else 0) K0) R0 := by
          apply finSum_eq_of_eq; intro r _
          rw [← finSum_add]; exact finSum_eq_of_eq K0 fun k _ => hdiff r k
        rw [hrew, finSum_add]
        congr 1
        -- Show double sum of delta at (r0, k0) equals f r0 k0!
        have hdelta : ∀ (L : Nat) (x0 : Nat) (v : R), x0 < L →
            finSum (fun i => if i = x0 then v else 0) L = v := by
          intro L x0 v hx0; induction L with
          | zero => exact absurd hx0 (Nat.not_lt_zero _)
          | succ L ihL =>
            rw [finSum_succ]
            cases Nat.lt_succ_iff_lt_or_eq.mp hx0 with
            | inl h =>
              have hne : L ≠ x0 := by omega
              simp [hne, ihL h, R.add_zero]
            | inr heq =>
              rw [← heq]
              have h0 : ∀ l, l ≤ x0 → finSum (fun i => if i = x0 then v else 0) l = 0 := by
                intro l; induction l with
                | zero => intro _; rfl
                | succ j ihj =>
                  intro hj; rw [finSum_succ, ihj (by omega)]
                  have hne : j ≠ x0 := by omega
                  simp [hne, R.add_zero]
              rw [h0 x0 (Nat.le_refl x0), R.zero_add]; simp
        have hinner : ∀ r, finSum (fun k => if r = r0 ∧ k = k0 then f r0 k0 else 0) K0 =
                           if r = r0 then f r0 k0 else 0 := by
          intro r; by_cases hr : r = r0
          · rw [hr]; simp only [true_and, ↓reduceIte]; exact hdelta K0 k0 (f r0 k0) hk0
          · simp only [hr, false_and, ↓reduceIte]
            have h0 : ∀ l, finSum (fun _ => (0 : R)) l = 0 := by
              intro l; induction l with | zero => rfl | succ j ihj => rw [finSum_succ, ihj, R.add_zero]
            exact h0 K0
        rw [finSum_eq_of_eq R0 fun r _ => hinner r]
        exact hdelta R0 r0 (f r0 k0) hr0
      rw [hstep_rhs]
      exact R.add_le_add h1 (R.le_refl _)
  have hsnd_le : ∀ j, (cantorUnpair j).2 ≤ j := by
    intro j; have h := cantorPair_unpair j; unfold cantorPair at h; omega
  have h1 := hgen (J + 1) (J + 1) J (Nat.le_refl J) fun j hj =>
    ⟨Nat.lt_succ_of_le (Nat.le_trans (cantorUnpair_fst_le j) (Nat.le_of_lt hj)),
     Nat.lt_succ_of_le (Nat.le_trans (hsnd_le j) (Nat.le_of_lt hj))⟩
  exact R.le_trans h1 (finSum_le (J + 1) fun r _ => finSum_le (J + 1) fun k _ => by
    by_cases hlt : cantorPair r k < J
    · simp [hlt]; exact R.le_refl _
    · simp [hlt]; exact hf r k)

-- Helper: exact equality for Cantor sums of ANY (possibly signed) function over a finite box
theorem finSum_cantor_eq_double_box (f : Nat → Nat → R) (R0 K0 J : Nat)
    (hcov : ∀ r < R0, ∀ k < K0, cantorPair r k < J) :
    finSum (fun j => f (cantorUnpair j).1 (cantorUnpair j).2) J -
    finSum (fun r => finSum (fun k => f r k) K0) R0 =
    finSum (fun j => if (cantorUnpair j).1 < R0 ∧ (cantorUnpair j).2 < K0 then 0 else f (cantorUnpair j).1 (cantorUnpair j).2) J := by
  -- Prove: finSum_{j < J} (if in box then f else 0) = finSum_{r < R0} finSum_{k < K0} f r k!
  have hbox : finSum (fun j => if (cantorUnpair j).1 < R0 ∧ (cantorUnpair j).2 < K0 then f (cantorUnpair j).1 (cantorUnpair j).2 else 0) J =
              finSum (fun r => finSum (fun k => f r k) K0) R0 := by
    have hgen : ∀ M, finSum (fun j => if (cantorUnpair j).1 < R0 ∧ (cantorUnpair j).2 < K0 then f (cantorUnpair j).1 (cantorUnpair j).2 else 0) M =
                     finSum (fun r => finSum (fun k => if cantorPair r k < M then f r k else 0) K0) R0 := by
      intro M; induction M with
      | zero =>
        rw [finSum_zero]
        have h0 : ∀ L, finSum (fun r => finSum (fun k => if cantorPair r k < 0 then f r k else 0) K0) L = 0 := by
          intro L; induction L with
          | zero => rfl
          | succ L ihL =>
            rw [finSum_succ, ihL, R.zero_add]
            have h0' : ∀ l, finSum (fun k => if cantorPair L k < 0 then f L k else 0) l = 0 := by
              intro l; induction l with
              | zero => rfl
              | succ j ihj => rw [finSum_succ, ihj]; simp [R.zero_add]
            exact h0' K0
        exact (h0 R0).symm
      | succ M ihM =>
        rw [finSum_succ, ihM]
        let r0 := (cantorUnpair M).1
        let k0 := (cantorUnpair M).2
        have hdiff : ∀ r k, (if cantorPair r k < M + 1 then f r k else 0) =
            (if cantorPair r k < M then f r k else 0) + (if r = r0 ∧ k = k0 then f r0 k0 else 0) := by
          intro r k
          by_cases hlt : cantorPair r k < M
          · have hlt1 : cantorPair r k < M + 1 := Nat.lt_succ_of_lt hlt
            have hne : ¬(r = r0 ∧ k = k0) := by
              intro ⟨h1, h2⟩; subst h1 h2; rw [cantorPair_unpair M] at hlt; omega
            simp [hlt, hlt1, hne, R.add_zero]
          · by_cases heq : cantorPair r k = M
            · have hlt1 : cantorPair r k < M + 1 := by omega
              have hpair : r = r0 ∧ k = k0 := by
                have h := congrArg cantorUnpair heq; rw [cantorUnpair_pair] at h
                exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
              rcases hpair with ⟨rfl, rfl⟩
              simp [hlt, hlt1, R.zero_add]
            · have hnot1 : ¬(cantorPair r k < M + 1) := by omega
              have hne : ¬(r = r0 ∧ k = k0) := by
                intro ⟨h1, h2⟩; subst h1 h2; rw [cantorPair_unpair M] at heq; exact heq rfl
              simp [hlt, hnot1, hne, R.add_zero]
        have hrew : finSum (fun r => finSum (fun k => if cantorPair r k < M + 1 then f r k else 0) K0) R0 =
                    finSum (fun r => finSum (fun k => if cantorPair r k < M then f r k else 0) K0) R0 +
                    finSum (fun r => finSum (fun k => if r = r0 ∧ k = k0 then f r0 k0 else 0) K0) R0 := by
          rw [← finSum_add]; apply finSum_eq_of_eq; intro r _
          rw [← finSum_add]; exact finSum_eq_of_eq K0 fun k _ => hdiff r k
        rw [hrew]; congr 1
        have hdelta : ∀ (L : Nat) (x0 : Nat) (v : R),
            finSum (fun i => if i = x0 then v else 0) L = if x0 < L then v else 0 := by
          intro L x0 v; induction L with
          | zero => simp [finSum_zero]
          | succ L ihL =>
            rw [finSum_succ, ihL]
            by_cases h1 : x0 < L
            · have h2 : x0 < L + 1 := Nat.lt_succ_of_lt h1
              have hne : L ≠ x0 := by omega
              simp [h1, h2, hne, R.add_zero]
            · by_cases h2 : x0 = L
              · subst h2; simp [R.zero_add]
              · have h3 : ¬(x0 < L + 1) := by omega
                have hne : L ≠ x0 := by omega
                simp [h1, h3, hne, R.add_zero]
        have hinner : ∀ r, finSum (fun k => if r = r0 ∧ k = k0 then f r0 k0 else 0) K0 =
                           if r = r0 then (if k0 < K0 then f r0 k0 else 0) else 0 := by
          intro r; by_cases hr : r = r0
          · rw [hr]; simp only [true_and, ↓reduceIte]; exact hdelta K0 k0 (f r0 k0)
          · simp only [hr, false_and, ↓reduceIte]
            have h0 : ∀ l, finSum (fun _ => (0 : R)) l = 0 := by
              intro l; induction l with | zero => rfl | succ j ihj => rw [finSum_succ, ihj, R.add_zero]
            exact h0 K0
        rw [finSum_eq_of_eq R0 fun r _ => hinner r, hdelta R0 r0]
        show (if r0 < R0 ∧ k0 < K0 then f r0 k0 else 0) = _
        by_cases hr0 : r0 < R0
        · by_cases hk0 : k0 < K0
          · simp [hr0, hk0]
          · simp [hr0, hk0]
        · simp [hr0]
    rw [hgen J]
    apply finSum_eq_of_eq; intro r hr
    apply finSum_eq_of_eq; intro k hk
    have hlt := hcov r hr k hk
    simp [hlt]
  rw [← hbox, ← finSum_sub]
  apply finSum_eq_of_eq; intro j _
  by_cases hin : (cantorUnpair j).1 < R0 ∧ (cantorUnpair j).2 < K0
  · simp [hin, R.sub_self]
  · simp [hin]
    show f (cantorUnpair j).1 (cantorUnpair j).2 + -(0 : R) = _
    have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
    rw [h0, R.add_zero]

-- CLAIM C (Choi-Kim Representation Theorem, completely elementary & measure-free!)
theorem choi_kim_rep {q : R} (hq : 1 < q) (X : BanachSpace)
    (ψ : (EllQVec hq X).Carrier → R)
    (hψ_add : ∀ u v, ψ ((EllQVec hq X).add u v) = ψ u + ψ v)
    (hψ_smul : ∀ a u, ψ ((EllQVec hq X).smul a u) = a * ψ u)
    (hψ_le : ∀ u, R.abs (ψ u) ≤ epsNorm hq X u) :
    ∃ (lam : Nat → Nat → R) (xstar : Nat → (Dual X).Carrier) (suppBound : Nat → Nat),
      (∀ j, InUnitBallEllQ (conjExp q) (lam j)) ∧
      (∀ j n, suppBound j ≤ n → lam j n = 0) ∧
      (∃ M : R, ∀ J : Nat, finSum (fun j => (xstar j).opNorm) J ≤ M) ∧
      ∀ u : (EllQVec hq X).Carrier,
        RHasSum (fun j => finSum (fun n => lam j n * (xstar j).toFun (u.val n)) (suppBound j)) (ψ u) := by
  -- Choose increasing cutoffs Nseq : Nat → Nat with Nseq 0 = 0 and block norm on [Nseq r, Nseq (r+1)) ≤ halfPow r
  have hcut : ∀ r : Nat, ∃ N : Nat, ∀ M1 M2, N ≤ M1 → M1 ≤ M2 →
      ∀ u : (EllQVec hq X).Carrier, R.abs (ψ (ellQBlock hq X M1 M2 u)) ≤ halfPow (r + 1) * epsNorm hq X u :=
    fun r => block_cauchy hq X ψ hψ_add hψ_smul hψ_le (halfPow (r + 1)) (halfPow_pos (r + 1))
  let Nseq : Nat → Nat := Nat.rec 0 (fun r prev => Nat.max (prev + 1) (Classical.choose (hcut r)))
  have hNseq_mono : ∀ r, Nseq r ≤ Nseq (r + 1) := fun r => Nat.le_trans (Nat.le_succ _) (Nat.le_max_left _ _)
  have hNseq_ge : ∀ r, r ≤ Nseq r := by
    intro r; induction r with
    | zero => exact Nat.le_refl 0
    | succ r ih => exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_max_left _ _)
  have hNseq_bound : ∀ r : Nat, ∀ u : (EllQVec hq X).Carrier,
      R.abs (ψ (ellQBlock hq X (Nseq r) (Nseq (r + 1)) u)) ≤ halfPow r * epsNorm hq X u := by
    intro r u
    cases r with
    | zero =>
      show R.abs (ψ (ellQBlock hq X 0 (Nseq 1) u)) ≤ 1 * epsNorm hq X u
      rw [R.one_mul]
      exact R.le_trans (hψ_le _) (epsNorm_block_le hq X 0 (Nseq 1) u)
    | succ r =>
      have hge : Classical.choose (hcut r) ≤ Nseq (r + 1) := Nat.le_max_right _ _
      exact Classical.choose_spec (hcut r) (Nseq (r + 1)) (Nseq (r + 2)) hge (hNseq_mono (r + 1)) u
  -- Apply Claim B (finite_block_proj_rep) to each block r!
  have hblk_rep : ∀ r : Nat,
      ∃ (K : Nat) (α : Nat → Nat → R) (z : Nat → (Dual X).Carrier),
        (∀ k < K, InUnitBallEllQ (conjExp q) (α k)) ∧
        (∀ k < K, ∀ n, ¬(Nseq r ≤ n ∧ n < Nseq (r + 1)) → α k n = 0) ∧
        finSum (fun k => (z k).opNorm) K ≤ (1 + 1) * halfPow r ∧
        ∀ u : (EllQVec hq X).Carrier,
          ψ (ellQBlock hq X (Nseq r) (Nseq (r + 1)) u) =
          finSum (fun k => finSum (fun n => α k n * (z k).toFun (u.val n)) (Nseq (r + 1))) K := by
    intro r
    apply finite_block_proj_rep hq X (Nseq r) (Nseq (r + 1)) (hNseq_mono r) (halfPow_pos r).1
      (fun u => ψ (ellQBlock hq X (Nseq r) (Nseq (r + 1)) u))
    · intro u v
      have heq : ellQBlock hq X (Nseq r) (Nseq (r + 1)) ((EllQVec hq X).add u v) =
                 (EllQVec hq X).add (ellQBlock hq X (Nseq r) (Nseq (r + 1)) u) (ellQBlock hq X (Nseq r) (Nseq (r + 1)) v) := by
        apply Subtype.ext; funext n
        dsimp only [ellQBlock, EllQVec]
        split
        · rfl
        · exact (X.zero_add X.zero).symm
      rw [heq, hψ_add]
    · intro a u
      have heq : ellQBlock hq X (Nseq r) (Nseq (r + 1)) ((EllQVec hq X).smul a u) =
                 (EllQVec hq X).smul a (ellQBlock hq X (Nseq r) (Nseq (r + 1)) u) := by
        apply Subtype.ext; funext n
        dsimp only [ellQBlock, EllQVec]
        split
        · rfl
        · exact (X.smul_zero a).symm
      rw [heq, hψ_smul]
    · intro u
      have heq : ellQBlock hq X (Nseq r) (Nseq (r + 1)) (ellQBlock hq X (Nseq r) (Nseq (r + 1)) u) =
                 ellQBlock hq X (Nseq r) (Nseq (r + 1)) u := by
        apply Subtype.ext; funext n
        dsimp only [ellQBlock]
        split <;> simp_all
      rw [heq]
    · intro u
      exact R.le_trans (hNseq_bound r u) (R.le_refl _)
  let Kr : Nat → Nat := fun r => Classical.choose (hblk_rep r)
  let αr : Nat → Nat → Nat → R := fun r => Classical.choose (Classical.choose_spec (hblk_rep r))
  let zr : Nat → Nat → (Dual X).Carrier := fun r => Classical.choose (Classical.choose_spec (Classical.choose_spec (hblk_rep r)))
  have hspec : ∀ r,
      (∀ k < Kr r, InUnitBallEllQ (conjExp q) (αr r k)) ∧
      (∀ k < Kr r, ∀ n, ¬(Nseq r ≤ n ∧ n < Nseq (r + 1)) → αr r k n = 0) ∧
      finSum (fun k => (zr r k).opNorm) (Kr r) ≤ (1 + 1) * halfPow r ∧
      ∀ u : (EllQVec hq X).Carrier,
        ψ (ellQBlock hq X (Nseq r) (Nseq (r + 1)) u) =
        finSum (fun k => finSum (fun n => αr r k n * (zr r k).toFun (u.val n)) (Nseq (r + 1))) (Kr r) :=
    fun r => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hblk_rep r)))
  -- Pack (r, k) via cantorUnpair j!
  let lam : Nat → Nat → R := fun j =>
    let r := (cantorUnpair j).1; let k := (cantorUnpair j).2
    if k < Kr r then αr r k else fun _ => 0
  let xstar : Nat → (Dual X).Carrier := fun j =>
    let r := (cantorUnpair j).1; let k := (cantorUnpair j).2
    if k < Kr r then zr r k else BoundedLinearMap.zero X RealBanach
  let suppBound : Nat → Nat := fun j => Nseq ((cantorUnpair j).1 + 1)
  have hlam_ball : ∀ j, InUnitBallEllQ (conjExp q) (lam j) := by
    intro j; unfold lam; dsimp only; split
    · rename_i hk; exact (hspec _).1 _ hk
    · intro L
      have h0 : ∀ l, finSum (fun _ => R.rpow (R.abs (0 : R)) (conjExp q)) l = 0 := by
        intro l; induction l with | zero => rfl | succ i ihi => rw [finSum_succ, ihi, R.abs_zero, R.rpow_zero_base, R.add_zero]
      rw [h0 L]; exact R.zero_lt_one.1
  have hlam_supp : ∀ j n, suppBound j ≤ n → lam j n = 0 := by
    intro j n hn; unfold lam suppBound at *; dsimp only at *; split
    · rename_i hk; exact (hspec _).2.1 _ hk n (by omega)
    · rfl
  have hxstar_sum : ∀ J : Nat, finSum (fun j => (xstar j).opNorm) J ≤ (1 + 1) * (1 + 1) := by
    intro J
    let f : Nat → Nat → R := fun r k => if k < Kr r then (zr r k).opNorm else 0
    have hrew : finSum (fun j => (xstar j).opNorm) J = finSum (fun j => f (cantorUnpair j).1 (cantorUnpair j).2) J := by
      apply finSum_eq_of_eq; intro j _; unfold xstar f; dsimp only
      by_cases hk : (cantorUnpair j).2 < Kr (cantorUnpair j).1
      · simp only [hk, ↓reduceIte]
      · simp only [hk, ↓reduceIte]; exact ((Dual X).norm_eq_zero (BoundedLinearMap.zero X RealBanach)).mpr rfl
    rw [hrew]
    have h1 := finSum_cantor_le_double f (fun r k => by
      unfold f; by_cases hk : k < Kr r
      · simp only [hk, ↓reduceIte]; exact (zr r k).opNorm_nonneg
      · simp only [hk, ↓reduceIte]; exact R.le_refl 0) J
    have h2 : finSum (fun r => finSum (fun k => f r k) (J + 1)) (J + 1) ≤
              finSum (fun r => (1 + 1) * halfPow r) (J + 1) := by
      apply finSum_le (J + 1); intro r _
      have hrow : finSum (fun k => f r k) (J + 1) ≤ finSum (fun k => (zr r k).opNorm) (Kr r) := by
        by_cases hle : J + 1 ≤ Kr r
        · have heq : finSum (fun k => f r k) (J + 1) = finSum (fun k => (zr r k).opNorm) (J + 1) :=
            finSum_eq_of_eq (J + 1) fun k hk => by
              unfold f; have hlt : k < Kr r := by omega
              simp [hlt]
          rw [heq]; exact finSum_mono (fun k => (zr r k).opNorm_nonneg) hle
        · have hge : Kr r ≤ J + 1 := by omega
          have heq : ∀ d, finSum (fun k => f r k) (Kr r + d) = finSum (fun k => (zr r k).opNorm) (Kr r) := by
            intro d; induction d with
            | zero => exact finSum_eq_of_eq (Kr r) fun k hk => by unfold f; simp [hk]
            | succ d ihd =>
              rw [Nat.add_succ, finSum_succ, ihd]
              unfold f; have hnot : ¬(Kr r + d < Kr r) := by omega
              simp [hnot, R.add_zero]
          have hJeq : J + 1 = Kr r + (J + 1 - Kr r) := by omega
          rw [hJeq, heq]; exact R.le_refl _
      exact R.le_trans hrow (hspec r).2.2.1
    rw [finSum_mul_left] at h2
    have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
    exact R.le_trans h1 (R.le_trans h2 (R.mul_le_mul_of_nonneg_left (finSum_halfPow_le (J + 1)) h2pos.1))
  refine ⟨lam, xstar, suppBound, hlam_ball, hlam_supp, ⟨(1 + 1) * (1 + 1), hxstar_sum⟩, ?_⟩
  -- Prove RHasSum for every u ∈ EllQVec hq X!
  intro u ε hε
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
  have hu_nn : 0 ≤ epsNorm hq X u := (epsNorm_isSeminorm hq X).nonneg u
  have hu1 : 0 < epsNorm hq X u + 1 := R.lt_of_le_of_lt hu_nn (by have := R.add_lt_add_right R.zero_lt_one (epsNorm hq X u); rwa [R.zero_add, R.add_comm 1] at this)
  -- Pick R1 so that epsNorm (ellQTail (Nseq R1) u) < ε/2
  obtain ⟨Ntail, hNtail⟩ := epsNorm_tail_tendsto_zero hq X u (ε / (1 + 1)) hε2
  -- Pick R2 so that 4 * halfPow R2 * (epsNorm u + 1) < ε/2
  obtain ⟨R2, hR2⟩ := R.exists_nat_gt (((1 + 1) * (1 + 1) * (epsNorm hq X u + 1)) / (ε / (1 + 1)))
  let R0 := Nat.max Ntail R2
  -- Pick K0 large enough to cover Kr r for all r < R0
  have hex_K0 : ∃ K0 : Nat, ∀ r < R0, Kr r ≤ K0 := by
    have hgen : ∀ m, ∃ K0 : Nat, ∀ r < m, Kr r ≤ K0 := by
      intro m; induction m with
      | zero => exact ⟨0, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
      | succ m ihm =>
        obtain ⟨K0, hK0⟩ := ihm
        refine ⟨Nat.max K0 (Kr m), fun r hr => ?_⟩
        cases Nat.lt_succ_iff_lt_or_eq.mp hr with
        | inl h => exact Nat.le_trans (hK0 r h) (Nat.le_max_left _ _)
        | inr heq => subst heq; exact Nat.le_max_right _ _
    exact hgen R0
  obtain ⟨K0, hK0⟩ := hex_K0
  -- Pick J0 > cantorPair r k for all r < R0, k < K0
  have hex_J0 : ∃ J0 : Nat, ∀ r < R0, ∀ k < K0, cantorPair r k < J0 := by
    refine ⟨(R0 + K0) * (R0 + K0 + 1) / 2 + K0 + 1, fun r hr k hk => ?_⟩
    unfold cantorPair
    have hle : (r + k) * (r + k + 1) ≤ (R0 + K0) * (R0 + K0 + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hdiv : (r + k) * (r + k + 1) / 2 ≤ (R0 + K0) * (R0 + K0 + 1) / 2 := Nat.div_le_div_right hle
    omega
  obtain ⟨J0, hJ0⟩ := hex_J0
  refine ⟨J0, fun J hJ => ?_⟩
  let term : Nat → Nat → R := fun r k =>
    if k < Kr r then finSum (fun n => αr r k n * (zr r k).toFun (u.val n)) (Nseq (r + 1)) else 0
  have hfin_eq : finSum (fun j => finSum (fun n => lam j n * (xstar j).toFun (u.val n)) (suppBound j)) J =
                 finSum (fun j => term (cantorUnpair j).1 (cantorUnpair j).2) J := by
    apply finSum_eq_of_eq; intro j _
    unfold lam xstar suppBound term; dsimp only
    by_cases hk : (cantorUnpair j).2 < Kr (cantorUnpair j).1
    · simp only [hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte]
      have h0 : ∀ L, finSum (fun n => (0 : R) * (BoundedLinearMap.zero X RealBanach).toFun (u.val n)) L = 0 := by
        intro L; induction L with
        | zero => rfl
        | succ l ihl => rw [finSum_succ, ihl, R.zero_mul, R.add_zero]
      exact h0 _
  rw [hfin_eq]
  -- 1. Box sum equals ψ (ellQBlock 0 (Nseq R0) u)!
  have hbox_eq : finSum (fun r => finSum (fun k => term r k) K0) R0 =
                 ψ (ellQBlock hq X 0 (Nseq R0) u) := by
    have hrow : ∀ r < R0, finSum (fun k => term r k) K0 = ψ (ellQBlock hq X (Nseq r) (Nseq (r + 1)) u) := by
      intro r hr
      rw [(hspec r).2.2.2 u]
      have hleK := hK0 r hr
      have hgen : ∀ d, finSum (fun k => term r k) (Kr r + d) =
                       finSum (fun k => finSum (fun n => αr r k n * (zr r k).toFun (u.val n)) (Nseq (r + 1))) (Kr r) := by
        intro d; induction d with
        | zero =>
          simp only [Nat.add_zero]
          exact finSum_eq_of_eq (Kr r) fun k hk => by unfold term; simp [hk]
        | succ d ihd =>
          rw [Nat.add_succ, finSum_succ, ihd]
          unfold term; have hnot : ¬(Kr r + d < Kr r) := by omega
          simp [hnot, R.add_zero]
      have hKeq : K0 = Kr r + (K0 - Kr r) := by omega
      rw [hKeq, hgen]
    rw [finSum_eq_of_eq R0 hrow]
    -- Telescope ∑_{r < R0} ψ (ellQBlock (Nseq r) (Nseq (r+1)) u) = ψ (ellQBlock 0 (Nseq R0) u)
    have htel : ∀ m, finSum (fun r => ψ (ellQBlock hq X (Nseq r) (Nseq (r + 1)) u)) m =
                     ψ (ellQBlock hq X 0 (Nseq m) u) := by
      intro m; induction m with
      | zero =>
        rw [finSum_zero]
        have hb0 : ellQBlock hq X 0 (Nseq 0) u = (EllQVec hq X).zero := by
          apply Subtype.ext; funext n; show (if 0 ≤ n ∧ n < 0 then u.val n else X.zero) = X.zero; simp
        rw [hb0]
        have h0 := hψ_smul 0 (EllQVec hq X).zero
        rw [(EllQVec hq X).zero_smul, R.zero_mul] at h0
        exact h0.symm
      | succ m ihm =>
        rw [finSum_succ, ihm, ← hψ_add]
        congr 1
        apply Subtype.ext; funext n
        dsimp only [ellQBlock, EllQVec]
        have hm_le := hNseq_mono m
        cases Nat.lt_or_ge n (Nseq m) with
        | inl h1 =>
          have h3 : ¬(Nseq m ≤ n) := by omega
          have h4 : n < Nseq (m + 1) := by omega
          simp [h1, h3, h4, X.add_zero]
        | inr h1 =>
          have hnotm : ¬(n < Nseq m) := by omega
          cases Nat.lt_or_ge n (Nseq (m + 1)) with
          | inl h2 =>
            have h4 : Nseq m ≤ n ∧ n < Nseq (m + 1) := ⟨h1, h2⟩
            simp [hnotm, h4, h2, X.zero_add]
          | inr h2 =>
            have hnotm1 : ¬(n < Nseq (m + 1)) := by omega
            have h4 : ¬(Nseq m ≤ n ∧ n < Nseq (m + 1)) := by omega
            simp [hnotm, h4, hnotm1, X.zero_add]
    exact htel R0
  -- 2. Split diff = (finSum - box) + (box - ψ u)
  have hcov : ∀ r < R0, ∀ k < K0, cantorPair r k < J := fun r hr k hk => Nat.lt_of_lt_of_le (hJ0 r hr k hk) hJ
  have hdiff1 := finSum_cantor_eq_double_box term R0 K0 J hcov
  rw [hbox_eq] at hdiff1
  -- Bound |finSum - box| < ε/2!
  have htail_est : R.abs (finSum (fun j => term (cantorUnpair j).1 (cantorUnpair j).2) J - ψ (ellQBlock hq X 0 (Nseq R0) u)) < ε / (1 + 1) := by
    rw [hdiff1]
    -- Every nonzero term outside the box (r < R0 ∧ k < K0) must have r ≥ R0 (since if r < R0 and k ≥ K0 ≥ Kr r, term r k = 0!)
    let rem : Nat → Nat → R := fun r k => if R0 ≤ r then R.abs (term r k) else 0
    have hle_rem : R.abs (finSum (fun j => if (cantorUnpair j).1 < R0 ∧ (cantorUnpair j).2 < K0 then 0 else term (cantorUnpair j).1 (cantorUnpair j).2) J) ≤
                   finSum (fun j => rem (cantorUnpair j).1 (cantorUnpair j).2) J := by
      apply R.le_trans (finSum_abs_le _ J)
      apply finSum_le J; intro j _
      unfold rem
      by_cases hr : (cantorUnpair j).1 < R0
      · have hnotR : ¬(R0 ≤ (cantorUnpair j).1) := by omega
        by_cases hk : (cantorUnpair j).2 < K0
        · simp [hr, hk, hnotR, R.abs_zero]; exact R.le_refl 0
        · have hnotKr : ¬((cantorUnpair j).2 < Kr (cantorUnpair j).1) := by have := hK0 _ hr; omega
          have ht0 : term (cantorUnpair j).1 (cantorUnpair j).2 = 0 := by unfold term; simp [hnotKr]
          simp [hr, hk, hnotR, ht0, R.abs_zero]; exact R.le_refl 0
      · have hgeR : R0 ≤ (cantorUnpair j).1 := by omega
        simp [hr, hgeR]; exact R.le_refl _
    have hle_dbl := finSum_cantor_le_double rem (fun r k => by
      unfold rem; by_cases hr : R0 ≤ r
      · simp only [hr, ↓reduceIte]; exact R.abs_nonneg _
      · simp only [hr, ↓reduceIte]; exact R.le_refl 0) J
    -- For each r and k < Kr r: |term r k| ≤ ‖zr r k‖ * epsNorm u!
    have hterm_bd : ∀ r k, R.abs (term r k) ≤ (if k < Kr r then (zr r k).opNorm * epsNorm hq X u else 0) := by
      intro r k; unfold term
      by_cases hk : k < Kr r
      · simp only [hk, ↓reduceIte]
        have hlin : finSum (fun n => αr r k n * (zr r k).toFun (u.val n)) (Nseq (r + 1)) =
                    (zr r k).toFun (X.bFinSum (fun n => X.smul (αr r k n) (u.val n)) (Nseq (r + 1))) := by
          have hgen : ∀ L, finSum (fun n => αr r k n * (zr r k).toFun (u.val n)) L =
                           (zr r k).toFun (X.bFinSum (fun n => X.smul (αr r k n) (u.val n)) L) := by
            intro L; induction L with
            | zero => exact (zr r k).map_zero.symm
            | succ L ihL =>
              rw [finSum_succ, BanachSpace.bFinSum, ihL]
              have h1 := (zr r k).map_add (X.bFinSum (fun n => X.smul (αr r k n) (u.val n)) L) (X.smul (αr r k L) (u.val L))
              have h2 := (zr r k).map_smul (αr r k L) (u.val L)
              rw [h1, h2]; rfl
          exact hgen (Nseq (r + 1))
        rw [hlin]
        have hnorm1 : R.abs ((zr r k).toFun (X.bFinSum (fun n => X.smul (αr r k n) (u.val n)) (Nseq (r + 1)))) ≤
                      (zr r k).opNorm * X.norm (X.bFinSum (fun n => X.smul (αr r k n) (u.val n)) (Nseq (r + 1))) :=
          (zr r k).le_opNorm_mul _
        have hsum_eq : X.bFinSum (fun n => X.smul (αr r k n) (u.val n)) (Nseq (r + 1)) =
                       ellQPairSum hq X u (αr r k) ((hspec r).1 k hk) := by
          apply X.BTendsto_unique _ (ellQPairSum_hasSum hq X u (αr r k) ((hspec r).1 k hk))
          intro δ hδ; refine ⟨Nseq (r + 1), fun L hL => ?_⟩
          have hconst : ∀ d, X.bFinSum (fun n => X.smul (αr r k n) (u.val n)) (Nseq (r + 1) + d) =
                             X.bFinSum (fun n => X.smul (αr r k n) (u.val n)) (Nseq (r + 1)) := by
            intro d; induction d with
            | zero => rfl
            | succ d ihd =>
              rw [Nat.add_succ, BanachSpace.bFinSum, ihd, (hspec r).2.1 k hk (Nseq (r + 1) + d) (by omega),
                  X.zero_smul, X.add_zero]
          have hLeq : L = Nseq (r + 1) + (L - Nseq (r + 1)) := by omega
          rw [hLeq, hconst, X.sub_self, X.norm_zero]; exact hδ
        rw [hsum_eq] at hnorm1 ⊢
        exact R.le_trans hnorm1 (R.mul_le_mul_of_nonneg_left (norm_ellQPairSum_le_epsNorm hq X u _ _) (zr r k).opNorm_nonneg)
      · simp only [hk, ↓reduceIte, R.abs_zero]; exact R.le_refl 0
    have hdbl_le : finSum (fun r => finSum (fun k => rem r k) (J + 1)) (J + 1) ≤
                   ((1 + 1) * (1 + 1)) * halfPow R0 * epsNorm hq X u := by
      have h1 : finSum (fun r => finSum (fun k => rem r k) (J + 1)) (J + 1) ≤
                finSum (fun r => if R0 ≤ r then ((1 + 1) * halfPow r) * epsNorm hq X u else 0) (J + 1) := by
        apply finSum_le (J + 1); intro r _
        by_cases hr : R0 ≤ r
        · simp only [hr, ↓reduceIte]
          have hrow1 : finSum (fun k => rem r k) (J + 1) ≤
                       finSum (fun k => if k < Kr r then (zr r k).opNorm * epsNorm hq X u else 0) (J + 1) :=
            finSum_le (J + 1) fun k _ => by unfold rem; simp only [hr, ↓reduceIte]; exact hterm_bd r k
          have hrow2 : finSum (fun k => if k < Kr r then (zr r k).opNorm * epsNorm hq X u else 0) (J + 1) ≤
                       finSum (fun k => (zr r k).opNorm) (Kr r) * epsNorm hq X u := by
            rw [← finSum_mul_right]
            by_cases hle : J + 1 ≤ Kr r
            · have heq : finSum (fun k => if k < Kr r then (zr r k).opNorm * epsNorm hq X u else 0) (J + 1) =
                         finSum (fun k => (zr r k).opNorm * epsNorm hq X u) (J + 1) :=
                finSum_eq_of_eq (J + 1) fun k hk => by
                  have hlt : k < Kr r := by omega
                  simp [hlt]
              rw [heq]; exact finSum_mono (fun k => R.mul_nonneg (zr r k).opNorm_nonneg hu_nn) hle
            · have hge : Kr r ≤ J + 1 := by omega
              have hgen : ∀ d, finSum (fun k => if k < Kr r then (zr r k).opNorm * epsNorm hq X u else 0) (Kr r + d) =
                               finSum (fun k => (zr r k).opNorm * epsNorm hq X u) (Kr r) := by
                intro d; induction d with
                | zero => exact finSum_eq_of_eq (Kr r) fun k hk => by simp [hk]
                | succ d ihd =>
                  rw [Nat.add_succ, finSum_succ, ihd]
                  have hnot : ¬(Kr r + d < Kr r) := by omega
                  simp [hnot, R.add_zero]
              have hJeq : J + 1 = Kr r + (J + 1 - Kr r) := by omega
              rw [hJeq, hgen]; exact R.le_refl _
          exact R.le_trans hrow1 (R.le_trans hrow2 (R.mul_le_mul_of_nonneg_right (hspec r).2.2.1 hu_nn))
        · simp only [hr, ↓reduceIte]
          have h0 : ∀ l, finSum (fun k => rem r k) l = 0 := by
            intro l; induction l with
            | zero => rfl
            | succ i ihi => rw [finSum_succ, ihi]; unfold rem; simp [hr, R.add_zero]
          rw [h0 (J + 1)]; exact R.le_refl 0
      -- Bound ∑_{R0 ≤ r < J+1} 2 * halfPow r ≤ 4 * halfPow R0!
      have htail_half : finSum (fun r => if R0 ≤ r then ((1 + 1) * halfPow r) * epsNorm hq X u else 0) (J + 1) ≤
                        ((1 + 1) * (1 + 1)) * halfPow R0 * epsNorm hq X u := by
        have hpull : finSum (fun r => if R0 ≤ r then ((1 + 1) * halfPow r) * epsNorm hq X u else 0) (J + 1) =
                     finSum (fun r => if R0 ≤ r then halfPow r else 0) (J + 1) * ((1 + 1) * epsNorm hq X u) := by
          rw [← finSum_mul_right]
          apply finSum_eq_of_eq; intro r _
          by_cases hr : R0 ≤ r
          · simp only [hr, ↓reduceIte]; rw [R.mul_comm (1 + 1) (halfPow r), R.mul_assoc]
          · simp only [hr, ↓reduceIte, R.zero_mul]
        rw [hpull]
        have hhalf_shift : ∀ m, finSum (fun r => if R0 ≤ r then halfPow r else 0) m ≤ (1 + 1) * halfPow R0 := by
          intro m
          by_cases hm : m ≤ R0
          · have h0 : ∀ l, l ≤ R0 → finSum (fun r => if R0 ≤ r then halfPow r else 0) l = 0 := by
              intro l; induction l with
              | zero => intro _; rfl
              | succ l ihl =>
                intro hl; rw [finSum_succ, ihl (by omega)]
                have hnot : ¬(R0 ≤ l) := by omega
                simp [hnot, R.add_zero]
            rw [h0 m hm]; exact R.mul_nonneg h2pos.1 (halfPow_pos R0).1
          · have hgen : ∀ d, finSum (fun r => if R0 ≤ r then halfPow r else 0) (R0 + d) =
                             halfPow R0 * finSum halfPow d := by
              intro d; induction d with
              | zero =>
                simp only [Nat.add_zero, finSum_zero, R.mul_zero]
                have h0 : ∀ l, l ≤ R0 → finSum (fun r => if R0 ≤ r then halfPow r else 0) l = 0 := by
                  intro l; induction l with
                  | zero => intro _; rfl
                  | succ l ihl =>
                    intro hl; rw [finSum_succ, ihl (by omega)]
                    have hnot : ¬(R0 ≤ l) := by omega
                    simp [hnot, R.add_zero]
                exact h0 R0 (Nat.le_refl R0)
              | succ d ihd =>
                rw [Nat.add_succ, finSum_succ, finSum_succ, ihd, R.mul_add]
                have hge : R0 ≤ R0 + d := Nat.le_add_right R0 d
                simp only [hge, ↓reduceIte]
                congr 1
                -- halfPow (R0 + d) = halfPow R0 * halfPow d
                clear ihd hge
                induction d with
                | zero => simp only [Nat.add_zero]; exact (R.mul_one _).symm
                | succ d ihd => rw [Nat.add_succ]; show halfPow (R0 + d) * R.inv (1 + 1) = halfPow R0 * (halfPow d * R.inv (1 + 1)); rw [ihd, R.mul_assoc]
            have hmeq : m = R0 + (m - R0) := by omega
            rw [hmeq, hgen, R.mul_comm (1 + 1)]
            exact R.mul_le_mul_of_nonneg_left (finSum_halfPow_le _) (halfPow_pos R0).1
        have h2 := R.mul_le_mul_of_nonneg_right (hhalf_shift (J + 1)) (R.mul_nonneg h2pos.1 hu_nn)
        have heq : (1 + 1) * halfPow R0 * ((1 + 1) * epsNorm hq X u) = ((1 + 1) * (1 + 1)) * halfPow R0 * epsNorm hq X u := by
          rw [← R.mul_assoc ((1 + 1) * halfPow R0) (1 + 1) (epsNorm hq X u),
              R.mul_assoc (1 + 1) (halfPow R0) (1 + 1),
              R.mul_comm (halfPow R0) (1 + 1),
              ← R.mul_assoc (1 + 1) (1 + 1) (halfPow R0)]
        rwa [heq] at h2
      exact R.le_trans h1 htail_half
    have h4_lt : ((1 + 1) * (1 + 1)) * halfPow R0 * epsNorm hq X u < ε / (1 + 1) := by
      have hle_u1 : ((1 + 1) * (1 + 1)) * halfPow R0 * epsNorm hq X u ≤
                    ((1 + 1) * (1 + 1)) * halfPow R0 * (epsNorm hq X u + 1) :=
        R.mul_le_mul_of_nonneg_left (by have := R.add_le_add_right R.zero_lt_one.1 (epsNorm hq X u); rwa [R.zero_add, R.add_comm 1] at this)
          (R.mul_nonneg (R.mul_pos h2pos h2pos).1 (halfPow_pos R0).1)
      have hhalf_lt : halfPow R0 ≤ R.inv (R.ofNat (R0 + 1)) := halfPow_le_inv_nat R0
      have hR2_le : R.ofNat R2 < R.ofNat (R0 + 1) := by
        have hle : R2 ≤ R0 := Nat.le_max_right _ _
        have hdiff : R0 + 1 = R2 + (R0 - R2 + 1) := by omega
        rw [hdiff, R.ofNat_add]
        have := R.add_lt_add_right (R.ofNat_pos (Nat.succ_pos (R0 - R2))) (R.ofNat R2)
        rwa [R.zero_add, R.add_comm (R.ofNat (R0 - R2 + 1))] at this
      have hgt : ((1 + 1) * (1 + 1) * (epsNorm hq X u + 1)) / (ε / (1 + 1)) < R.ofNat (R0 + 1) := R.lt_trans hR2 hR2_le
      have h1 := R.mul_lt_mul_of_pos_right hgt hε2
      rw [R.div_mul_cancel hε2.2.symm] at h1
      have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos (R.ofNat_pos (Nat.succ_pos R0)))
      rw [R.mul_comm (R.ofNat (R0 + 1)) (ε / (1 + 1)), R.mul_assoc (ε / (1 + 1)),
          R.mul_inv_cancel (R.ofNat_pos (Nat.succ_pos R0)).2.symm, R.mul_one] at h2
      have h3 := R.mul_le_mul_of_nonneg_left hhalf_lt (R.mul_pos (R.mul_pos h2pos h2pos) hu1).1
      have heq1 : (1 + 1) * (1 + 1) * (epsNorm hq X u + 1) * halfPow R0 =
                  ((1 + 1) * (1 + 1)) * halfPow R0 * (epsNorm hq X u + 1) := by
        rw [R.mul_assoc ((1 + 1) * (1 + 1)), R.mul_comm (epsNorm hq X u + 1), ← R.mul_assoc]
      rw [heq1] at h3
      exact R.lt_of_le_of_lt (R.le_trans hle_u1 h3) h2
    exact R.lt_of_le_of_lt (R.le_trans hle_rem (R.le_trans hle_dbl hdbl_le)) h4_lt
  -- 3. Bound |ψ (ellQBlock 0 (Nseq R0) u) - ψ u| < ε/2!
  have hblk_tail : R.abs (ψ (ellQBlock hq X 0 (Nseq R0) u) - ψ u) < ε / (1 + 1) := by
    have hsplit : u = (EllQVec hq X).add (ellQBlock hq X 0 (Nseq R0) u) (ellQTail hq X (Nseq R0) u) := by
      apply Subtype.ext; funext n
      dsimp only [ellQBlock, ellQTail, EllQVec]
      cases Nat.lt_or_ge n (Nseq R0) with
      | inl hn =>
        have h1 : 0 ≤ n ∧ n < Nseq R0 := ⟨Nat.zero_le n, hn⟩
        have h2 : ¬(Nseq R0 ≤ n) := by omega
        simp [h1, h2, X.add_zero]
      | inr hn =>
        have hnot : ¬(n < Nseq R0) := by omega
        simp [hnot, hn, X.zero_add]
    have hdiff_eq : ψ (ellQBlock hq X 0 (Nseq R0) u) - ψ u = -(ψ (ellQTail hq X (Nseq R0) u)) := by
      have hadd : ψ u = ψ (ellQBlock hq X 0 (Nseq R0) u) + ψ (ellQTail hq X (Nseq R0) u) := by
        rw [← hψ_add, ← hsplit]
      show ψ (ellQBlock hq X 0 (Nseq R0) u) + -(ψ u) = _
      rw [hadd, R.neg_add, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rw [hdiff_eq, R.abs_neg]
    exact R.lt_of_le_of_lt (hψ_le _) (hNtail (Nseq R0) (Nat.le_trans (Nat.le_max_left _ _) (hNseq_ge R0)))
  -- Combine both < ε/2 bounds!
  have ecomb : finSum (fun j => term (cantorUnpair j).1 (cantorUnpair j).2) J - ψ u =
               (finSum (fun j => term (cantorUnpair j).1 (cantorUnpair j).2) J - ψ (ellQBlock hq X 0 (Nseq R0) u)) +
               (ψ (ellQBlock hq X 0 (Nseq R0) u) - ψ u) := by
    show _ + -_ = (_ + -_) + (_ + -_)
    rw [R.add_assoc, ← R.add_assoc (-(ψ (ellQBlock hq X 0 (Nseq R0) u))),
        R.add_comm (-(ψ (ellQBlock hq X 0 (Nseq R0) u))), R.add_neg_cancel, R.zero_add]
  rw [ecomb]
  have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
    show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
    rw [← R.mul_add]
    have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
    rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
  have hlt := R.add_lt_add htail_est hblk_tail
  rw [hsum] at hlt
  exact R.lt_of_le_of_lt (R.abs_add _ _) hlt

-- ============================================================================
-- SECTION 8b: Fubini, Operator Space, Dualization, and Main Theorem
-- ============================================================================

theorem finSum_swap (f : Nat → Nat → R) (M N : Nat) :
    finSum (fun i => finSum (fun j => f i j) N) M =
    finSum (fun j => finSum (fun i => f i j) M) N := by
  induction M with
  | zero =>
    rw [finSum_zero]
    have h0 : ∀ L, finSum (fun j => finSum (fun i => f i j) 0) L = 0 := by
      intro L; induction L with
      | zero => rfl
      | succ l ihl => rw [finSum_succ, ihl, finSum_zero, R.add_zero]
    exact (h0 N).symm
  | succ M ihM =>
    rw [finSum_succ, ihM]
    have hstep : ∀ L, finSum (fun j => finSum (fun i => f i j) M) L + finSum (fun j => f M j) L =
                      finSum (fun j => finSum (fun i => f i j) (M + 1)) L := by
      intro L
      rw [← finSum_add]
      exact finSum_eq_of_eq L fun j _ => (finSum_succ _ M).symm
    exact hstep N

theorem finSum_rhasSum (f : Nat → Nat → R) (s : Nat → R) (M : Nat)
    (hf : ∀ i < M, RHasSum (fun j => f i j) (s i)) :
    RHasSum (fun j => finSum (fun i => f i j) M) (finSum s M) := by
  induction M with
  | zero =>
    intro ε hε; refine ⟨0, fun N _ => ?_⟩
    have h0 : ∀ L, finSum (fun j => finSum (fun i => f i j) 0) L = 0 := by
      intro L; induction L with
      | zero => rfl
      | succ l ihl => rw [finSum_succ, ihl, finSum_zero, R.add_zero]
    rw [h0 N, finSum_zero, R.sub_self, R.abs_zero]; exact hε
  | succ M ihM =>
    have h1 := ihM (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf M (Nat.lt_succ_self M)
    intro ε hε
    have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
    have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
    obtain ⟨N1, hN1⟩ := h1 (ε / (1 + 1)) hε2
    obtain ⟨N2, hN2⟩ := h2 (ε / (1 + 1)) hε2
    refine ⟨Nat.max N1 N2, fun N hN => ?_⟩
    have heq : finSum (fun j => finSum (fun i => f i j) (M + 1)) N =
               finSum (fun j => finSum (fun i => f i j) M) N + finSum (fun j => f M j) N := by
      rw [← finSum_add]; exact finSum_eq_of_eq N fun j _ => finSum_succ _ M
    rw [heq, finSum_succ]
    have hsub : (finSum (fun j => finSum (fun i => f i j) M) N + finSum (fun j => f M j) N) - (finSum s M + s M) =
                (finSum (fun j => finSum (fun i => f i j) M) N - finSum s M) + (finSum (fun j => f M j) N - s M) := by
      show (_ + _) + -(_ + _) = (_ + -_) + (_ + -_)
      rw [R.neg_add, R.add_assoc, ← R.add_assoc (finSum (fun j => f M j) N),
          R.add_comm (finSum (fun j => f M j) N) (-(finSum s M)),
          R.add_assoc (-(finSum s M)), ← R.add_assoc]
    rw [hsub]
    have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
      show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
      rw [← R.mul_add]
      have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
      rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
    have hlt := R.add_lt_add (hN1 N (Nat.le_trans (Nat.le_max_left _ _) hN)) (hN2 N (Nat.le_trans (Nat.le_max_right _ _) hN))
    rw [hsum] at hlt
    exact R.lt_of_le_of_lt (R.abs_add _ _) hlt

theorem rhasSum_abs_le {f : Nat → R} {s B : R} (hf : RHasSum f s)
    (hB : ∀ N, R.abs (finSum f N) ≤ B) : R.abs s ≤ B := by
  apply Classical.byContradiction; intro hnot
  have hlt : B < R.abs s := R.not_le.mp hnot
  have hε : 0 < R.abs s - B := R.sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := hf (R.abs s - B) hε
  have h1 := hN N (Nat.le_refl N)
  have h2 := hB N
  have htri : R.abs s ≤ R.abs (finSum f N) + R.abs (finSum f N - s) := by
    have heq : s = finSum f N + -(finSum f N - s) := by
      show s = finSum f N + -(finSum f N + -s)
      rw [R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have h3 := R.abs_add (finSum f N) (-(finSum f N - s))
    rw [← heq, R.abs_neg] at h3; exact h3
  have h4 : R.abs s < B + (R.abs s - B) :=
    R.lt_of_le_of_lt htri (R.lt_of_le_of_lt (R.add_le_add_right h2 _)
      (by rw [R.add_comm B, R.add_comm B]; exact R.add_lt_add_right h1 B))
  have heq2 : B + (R.abs s - B) = R.abs s := by
    show B + (R.abs s + -B) = R.abs s
    rw [R.add_comm (R.abs s), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rw [heq2] at h4
  exact h4.2 rfl

theorem fubini_abs_summable_col (a : Nat → Nat → R) (rowSum colSum : Nat → R) (B : R)
    (hrow : ∀ j, RHasSum (fun n => a j n) (rowSum j))
    (hcol : ∀ n, RHasSum (fun j => a j n) (colSum n))
    (habs : ∀ J N, finSum (fun j => finSum (fun n => R.abs (a j n)) N) J ≤ B)
    (S : R) (hS : RHasSum rowSum S) :
    RHasSum colSum S := by
  let boxSet : R → Prop := fun s => ∃ J N, s = finSum (fun j => finSum (fun n => R.abs (a j n)) N) J
  have hne : ∃ s, boxSet s := ⟨0, 0, 0, rfl⟩
  have hbd : ∃ M, ∀ s, boxSet s → s ≤ M := ⟨B, fun s ⟨J, N, hs⟩ => hs ▸ habs J N⟩
  let T := R.sSup boxSet
  have hleT : ∀ J N, finSum (fun j => finSum (fun n => R.abs (a j n)) N) J ≤ T :=
    fun J N => R.le_sSup ⟨J, N, rfl⟩ hbd
  intro ε hε
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  have h4pos : (0 : R) < (1 + 1) * (1 + 1) := R.mul_pos h2pos h2pos
  have hε4 : 0 < ε / ((1 + 1) * (1 + 1)) := R.div_pos hε h4pos
  have hltT : T - ε / ((1 + 1) * (1 + 1)) < T := by
    have := R.add_lt_add_right hε4 (T - ε / ((1 + 1) * (1 + 1)))
    have heq : (T - ε / ((1 + 1) * (1 + 1))) + ε / ((1 + 1) * (1 + 1)) = T := by
      show (T + -(ε / ((1 + 1) * (1 + 1)))) + ε / ((1 + 1) * (1 + 1)) = T
      rw [R.add_assoc, R.add_comm (-(ε / _)), R.add_neg_cancel, R.add_zero]
    rw [R.zero_add, R.add_comm (ε / _), heq] at this; exact this
  have hex_s0 : ∃ s0, boxSet s0 ∧ T - ε / ((1 + 1) * (1 + 1)) < s0 := by
    apply Classical.byContradiction; intro hnot
    have hle : ∀ s, boxSet s → s ≤ T - ε / ((1 + 1) * (1 + 1)) := fun s hs =>
      Classical.byContradiction fun h => hnot ⟨s, hs, R.not_le.mp h⟩
    exact (R.not_le.mpr hltT) (R.sSup_le hne hle)
  obtain ⟨s0, ⟨J1, N0, rfl⟩, hs0⟩ := hex_s0
  obtain ⟨J2, hJ2⟩ := hS (ε / ((1 + 1) * (1 + 1))) hε4
  let J0 := Nat.max J1 J2
  have hbox_gt : T - ε / ((1 + 1) * (1 + 1)) < finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0 := by
    have hmono : finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J1 ≤
                 finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0 :=
      finSum_mono (fun j => finSum_nonneg N0 fun n _ => R.abs_nonneg _) (Nat.le_max_left J1 J2)
    exact R.lt_of_lt_of_le hs0 hmono
  have htail_j : ∀ (N J : Nat), J0 ≤ J → N0 ≤ N →
      finSum (fun j => finSum (fun n => R.abs (a j n)) N) J -
      finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0 < ε / ((1 + 1) * (1 + 1)) := by
    intro N J _ _
    have h1 := hleT J N
    have h2 : T - finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0 < ε / ((1 + 1) * (1 + 1)) := by
      have h3 := R.add_lt_add_right hbox_gt (ε / ((1 + 1) * (1 + 1)) - finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0)
      have hl : (T - ε / ((1 + 1) * (1 + 1))) + (ε / ((1 + 1) * (1 + 1)) - finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0) =
                T - finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0 := by
        show (T + -_) + (_ + -_) = T + -_
        rw [R.add_assoc, ← R.add_assoc (-(ε / _)), R.add_comm (-(ε / _)), R.add_neg_cancel, R.zero_add]
      have hr : finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0 +
                (ε / ((1 + 1) * (1 + 1)) - finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0) =
                ε / ((1 + 1) * (1 + 1)) := by
        show _ + (_ + -_) = _
        rw [R.add_comm (ε / _), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [hl, hr] at h3
      exact h3
    exact R.lt_of_le_of_lt (R.add_le_add_right h1 _) h2
  refine ⟨N0, fun N hN => ?_⟩
  have hpart1 : R.abs (finSum colSum N - finSum (fun j => finSum (fun n => a j n) N) J0) ≤ ε / ((1 + 1) * (1 + 1)) := by
    have hsum_col : RHasSum (fun j => finSum (fun n => a j n) N) (finSum colSum N) :=
      finSum_rhasSum (fun n j => a j n) colSum N (fun n _ => hcol n)
    have hsum_tail : RHasSum (fun j => if J0 ≤ j then finSum (fun n => a j n) N else 0)
                             (finSum colSum N - finSum (fun j => finSum (fun n => a j n) N) J0) := by
      intro δ hδ
      obtain ⟨J3, hJ3⟩ := hsum_col δ hδ
      refine ⟨Nat.max J0 J3, fun J hJ => ?_⟩
      have hge0 : J0 ≤ J := Nat.le_trans (Nat.le_max_left _ _) hJ
      have hsplit : finSum (fun j => if J0 ≤ j then finSum (fun n => a j n) N else 0) J =
                    finSum (fun j => finSum (fun n => a j n) N) J -
                    finSum (fun j => finSum (fun n => a j n) N) J0 := by
        have hgen : ∀ d, finSum (fun j => if J0 ≤ j then finSum (fun n => a j n) N else 0) (J0 + d) =
                         finSum (fun j => finSum (fun n => a j n) N) (J0 + d) -
                         finSum (fun j => finSum (fun n => a j n) N) J0 := by
          intro d; induction d with
          | zero =>
            simp only [Nat.add_zero, R.sub_self]
            have h0 : ∀ l, l ≤ J0 → finSum (fun j => if J0 ≤ j then finSum (fun n => a j n) N else 0) l = 0 := by
              intro l; induction l with
              | zero => intro _; rfl
              | succ l ihl =>
                intro hl; rw [finSum_succ, ihl (by omega)]
                have hnot : ¬(J0 ≤ l) := by omega
                simp [hnot, R.add_zero]
            exact h0 J0 (Nat.le_refl J0)
          | succ d ihd =>
            rw [Nat.add_succ, finSum_succ, finSum_succ, ihd]
            have hge : J0 ≤ J0 + d := Nat.le_add_right J0 d
            simp only [hge, ↓reduceIte]
            show (_ + -_) + _ = (_ + _) + -_
            rw [R.add_assoc, R.add_comm (-(finSum _ J0)), ← R.add_assoc]
        have hJeq : J = J0 + (J - J0) := by omega
        rw [hJeq, hgen]
      rw [hsplit]
      have hsub_eq : (finSum (fun j => finSum (fun n => a j n) N) J - finSum (fun j => finSum (fun n => a j n) N) J0) -
                     (finSum colSum N - finSum (fun j => finSum (fun n => a j n) N) J0) =
                     finSum (fun j => finSum (fun n => a j n) N) J - finSum colSum N := by
        show (_ + -_) + -(_ + -_) = _ + -_
        rw [R.neg_add, R.neg_neg, R.add_assoc, ← R.add_assoc (-(finSum _ J0)),
            R.add_comm (-(finSum _ J0)) (-(finSum colSum N)), R.add_assoc (-(finSum colSum N)),
            R.add_comm (-(finSum _ J0)), R.add_neg_cancel, R.add_zero]
      rw [hsub_eq]
      exact hJ3 J (Nat.le_trans (Nat.le_max_right _ _) hJ)
    apply rhasSum_abs_le hsum_tail
    intro J
    by_cases hJ : J ≤ J0
    · have h0 : ∀ l, l ≤ J0 → finSum (fun j => if J0 ≤ j then finSum (fun n => a j n) N else 0) l = 0 := by
        intro l; induction l with
        | zero => intro _; rfl
        | succ l ihl =>
          intro hl; rw [finSum_succ, ihl (by omega)]
          have hnot : ¬(J0 ≤ l) := by omega
          simp [hnot, R.add_zero]
      rw [h0 J hJ, R.abs_zero]; exact hε4.1
    · have hge0 : J0 ≤ J := by omega
      have hle1 : R.abs (finSum (fun j => if J0 ≤ j then finSum (fun n => a j n) N else 0) J) ≤
                  finSum (fun j => if J0 ≤ j then finSum (fun n => R.abs (a j n)) N else 0) J := by
        apply R.le_trans (finSum_abs_le _ J)
        apply finSum_le J; intro j _
        by_cases hj : J0 ≤ j
        · simp only [hj, ↓reduceIte]; exact finSum_abs_le _ N
        · simp only [hj, ↓reduceIte, R.abs_zero]; exact R.le_refl 0
      have hsplit_abs : finSum (fun j => if J0 ≤ j then finSum (fun n => R.abs (a j n)) N else 0) J =
                        finSum (fun j => finSum (fun n => R.abs (a j n)) N) J -
                        finSum (fun j => finSum (fun n => R.abs (a j n)) N) J0 := by
        have hgen : ∀ d, finSum (fun j => if J0 ≤ j then finSum (fun n => R.abs (a j n)) N else 0) (J0 + d) =
                         finSum (fun j => finSum (fun n => R.abs (a j n)) N) (J0 + d) -
                         finSum (fun j => finSum (fun n => R.abs (a j n)) N) J0 := by
          intro d; induction d with
          | zero =>
            simp only [Nat.add_zero, R.sub_self]
            have h0 : ∀ l, l ≤ J0 → finSum (fun j => if J0 ≤ j then finSum (fun n => R.abs (a j n)) N else 0) l = 0 := by
              intro l; induction l with
              | zero => intro _; rfl
              | succ l ihl =>
                intro hl; rw [finSum_succ, ihl (by omega)]
                have hnot : ¬(J0 ≤ l) := by omega
                simp [hnot, R.add_zero]
            exact h0 J0 (Nat.le_refl J0)
          | succ d ihd =>
            rw [Nat.add_succ, finSum_succ, finSum_succ, ihd]
            have hge : J0 ≤ J0 + d := Nat.le_add_right J0 d
            simp only [hge, ↓reduceIte]
            show (_ + -_) + _ = (_ + _) + -_
            rw [R.add_assoc, R.add_comm (-(finSum _ J0)), ← R.add_assoc]
        have hJeq : J = J0 + (J - J0) := by omega
        rw [hJeq, hgen]
      rw [hsplit_abs] at hle1
      have hmonoN : finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0 ≤
                    finSum (fun j => finSum (fun n => R.abs (a j n)) N) J0 :=
        finSum_le J0 fun j _ => finSum_mono (fun n => R.abs_nonneg _) hN
      have hneg_mono : -(finSum (fun j => finSum (fun n => R.abs (a j n)) N) J0) ≤
                       -(finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0) := by
        have h1 := R.add_le_add_right hmonoN (-(finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0) +
                                              -(finSum (fun j => finSum (fun n => R.abs (a j n)) N) J0))
        rw [← R.add_assoc, R.add_neg_cancel, R.zero_add] at h1
        rw [R.add_comm (-(finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0)),
            ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h1
        exact h1
      have hdiff_le : finSum (fun j => finSum (fun n => R.abs (a j n)) N) J -
                      finSum (fun j => finSum (fun n => R.abs (a j n)) N) J0 ≤
                      finSum (fun j => finSum (fun n => R.abs (a j n)) N) J -
                      finSum (fun j => finSum (fun n => R.abs (a j n)) N0) J0 :=
        R.add_le_add (R.le_refl _) hneg_mono
      exact R.le_trans hle1 (R.le_trans hdiff_le (htail_j N J hge0 hN).1)
  have hpart2 : R.abs (finSum (fun j => finSum (fun n => a j n) N) J0 -
                       finSum (fun j => finSum (fun n => a j n) N0) J0) < ε / ((1 + 1) * (1 + 1)) := by
    rw [← finSum_sub]
    have hle1 : R.abs (finSum (fun j => finSum (fun n => a j n) N - finSum (fun n => a j n) N0) J0) ≤
                finSum (fun j => finSum (fun n => R.abs (a j n)) N - finSum (fun n => R.abs (a j n)) N0) J0 := by
      apply R.le_trans (finSum_abs_le _ J0)
      apply finSum_le J0; intro j _
      have hgen : ∀ d, R.abs (finSum (fun n => a j n) (N0 + d) - finSum (fun n => a j n) N0) ≤
                       finSum (fun n => R.abs (a j n)) (N0 + d) - finSum (fun n => R.abs (a j n)) N0 := by
        intro d; induction d with
        | zero => simp only [Nat.add_zero, R.sub_self, R.abs_zero]; exact R.le_refl 0
        | succ d ihd =>
          rw [Nat.add_succ, finSum_succ, finSum_succ]
          have h1 : (finSum (fun n => a j n) (N0 + d) + a j (N0 + d)) - finSum (fun n => a j n) N0 =
                    (finSum (fun n => a j n) (N0 + d) - finSum (fun n => a j n) N0) + a j (N0 + d) := by
            show (_ + _) + -_ = (_ + -_) + _
            rw [R.add_assoc, R.add_comm (a j (N0 + d)), ← R.add_assoc]
          have h2 : (finSum (fun n => R.abs (a j n)) (N0 + d) + R.abs (a j (N0 + d))) - finSum (fun n => R.abs (a j n)) N0 =
                    (finSum (fun n => R.abs (a j n)) (N0 + d) - finSum (fun n => R.abs (a j n)) N0) + R.abs (a j (N0 + d)) := by
            show (_ + _) + -_ = (_ + -_) + _
            rw [R.add_assoc, R.add_comm (R.abs (a j (N0 + d))), ← R.add_assoc]
          rw [h1, h2]
          exact R.le_trans (R.abs_add _ _) (R.add_le_add ihd (R.le_refl _))
      have hNeq : N = N0 + (N - N0) := by omega
      rw [hNeq]; exact hgen (N - N0)
    rw [finSum_sub (fun j => finSum (fun n => R.abs (a j n)) N) (fun j => finSum (fun n => R.abs (a j n)) N0) J0] at hle1
    exact R.lt_of_le_of_lt hle1 (htail_j N J0 (Nat.le_refl J0) hN)
  have hpart3 : R.abs (finSum (fun j => finSum (fun n => a j n) N0) J0 - finSum rowSum J0) ≤ ε / ((1 + 1) * (1 + 1)) := by
    have hsum_row : RHasSum (fun n => finSum (fun j => a j n) J0) (finSum rowSum J0) :=
      finSum_rhasSum a rowSum J0 (fun j _ => hrow j)
    have hsum_tail : RHasSum (fun n => if N0 ≤ n then finSum (fun j => a j n) J0 else 0)
                             (finSum rowSum J0 - finSum (fun j => finSum (fun n => a j n) N0) J0) := by
      intro δ hδ
      obtain ⟨N3, hN3⟩ := hsum_row δ hδ
      refine ⟨Nat.max N0 N3, fun M hM => ?_⟩
      have hge0 : N0 ≤ M := Nat.le_trans (Nat.le_max_left _ _) hM
      have hsplit : finSum (fun n => if N0 ≤ n then finSum (fun j => a j n) J0 else 0) M =
                    finSum (fun n => finSum (fun j => a j n) J0) M -
                    finSum (fun n => finSum (fun j => a j n) J0) N0 := by
        have hgen : ∀ d, finSum (fun n => if N0 ≤ n then finSum (fun j => a j n) J0 else 0) (N0 + d) =
                         finSum (fun n => finSum (fun j => a j n) J0) (N0 + d) -
                         finSum (fun n => finSum (fun j => a j n) J0) N0 := by
          intro d; induction d with
          | zero =>
            simp only [Nat.add_zero, R.sub_self]
            have h0 : ∀ l, l ≤ N0 → finSum (fun n => if N0 ≤ n then finSum (fun j => a j n) J0 else 0) l = 0 := by
              intro l; induction l with
              | zero => intro _; rfl
              | succ l ihl =>
                intro hl; rw [finSum_succ, ihl (by omega)]
                have hnot : ¬(N0 ≤ l) := by omega
                simp [hnot, R.add_zero]
            exact h0 N0 (Nat.le_refl N0)
          | succ d ihd =>
            rw [Nat.add_succ, finSum_succ, finSum_succ, ihd]
            have hge : N0 ≤ N0 + d := Nat.le_add_right N0 d
            simp only [hge, ↓reduceIte]
            show (_ + -_) + _ = (_ + _) + -_
            rw [R.add_assoc, R.add_comm (-(finSum _ N0)), ← R.add_assoc]
        have hMeq : M = N0 + (M - N0) := by omega
        rw [hMeq, hgen]
      rw [hsplit, finSum_swap a J0 N0]
      have hsub_eq : (finSum (fun n => finSum (fun j => a j n) J0) M - finSum (fun n => finSum (fun j => a j n) J0) N0) -
                     (finSum rowSum J0 - finSum (fun n => finSum (fun j => a j n) J0) N0) =
                     finSum (fun n => finSum (fun j => a j n) J0) M - finSum rowSum J0 := by
        show (_ + -_) + -(_ + -_) = _ + -_
        rw [R.neg_add, R.neg_neg, R.add_assoc, ← R.add_assoc (-(finSum _ N0)),
            R.add_comm (-(finSum _ N0)) (-(finSum rowSum J0)), R.add_assoc (-(finSum rowSum J0)),
            R.add_comm (-(finSum _ N0)), R.add_neg_cancel, R.add_zero]
      rw [hsub_eq]
      exact hN3 M (Nat.le_trans (Nat.le_max_right _ _) hM)
    have hneg_eq : finSum (fun j => finSum (fun n => a j n) N0) J0 - finSum rowSum J0 =
                   -(finSum rowSum J0 - finSum (fun j => finSum (fun n => a j n) N0) J0) := by
      show _ + -_ = -(_ + -_)
      rw [R.neg_add, R.neg_neg, R.add_comm]
    rw [hneg_eq, R.abs_neg]
    apply rhasSum_abs_le hsum_tail
    intro M
    by_cases hM : M ≤ N0
    · have h0 : ∀ l, l ≤ N0 → finSum (fun n => if N0 ≤ n then finSum (fun j => a j n) J0 else 0) l = 0 := by
        intro l; induction l with
        | zero => intro _; rfl
        | succ l ihl =>
          intro hl; rw [finSum_succ, ihl (by omega)]
          have hnot : ¬(N0 ≤ l) := by omega
          simp [hnot, R.add_zero]
      rw [h0 M hM, R.abs_zero]; exact hε4.1
    · have hge0 : N0 ≤ M := by omega
      have hle1 : R.abs (finSum (fun n => if N0 ≤ n then finSum (fun j => a j n) J0 else 0) M) ≤
                  finSum (fun n => if N0 ≤ n then finSum (fun j => R.abs (a j n)) J0 else 0) M := by
        apply R.le_trans (finSum_abs_le _ M)
        apply finSum_le M; intro n _
        by_cases hn : N0 ≤ n
        · simp only [hn, ↓reduceIte]; exact finSum_abs_le _ J0
        · simp only [hn, ↓reduceIte, R.abs_zero]; exact R.le_refl 0
      have hsplit_abs : finSum (fun n => if N0 ≤ n then finSum (fun j => R.abs (a j n)) J0 else 0) M =
                        finSum (fun n => finSum (fun j => R.abs (a j n)) J0) M -
                        finSum (fun n => finSum (fun j => R.abs (a j n)) J0) N0 := by
        have hgen : ∀ d, finSum (fun n => if N0 ≤ n then finSum (fun j => R.abs (a j n)) J0 else 0) (N0 + d) =
                         finSum (fun n => finSum (fun j => R.abs (a j n)) J0) (N0 + d) -
                         finSum (fun n => finSum (fun j => R.abs (a j n)) J0) N0 := by
          intro d; induction d with
          | zero =>
            simp only [Nat.add_zero, R.sub_self]
            have h0 : ∀ l, l ≤ N0 → finSum (fun n => if N0 ≤ n then finSum (fun j => R.abs (a j n)) J0 else 0) l = 0 := by
              intro l; induction l with
              | zero => intro _; rfl
              | succ l ihl =>
                intro hl; rw [finSum_succ, ihl (by omega)]
                have hnot : ¬(N0 ≤ l) := by omega
                simp [hnot, R.add_zero]
            exact h0 N0 (Nat.le_refl N0)
          | succ d ihd =>
            rw [Nat.add_succ, finSum_succ, finSum_succ, ihd]
            have hge : N0 ≤ N0 + d := Nat.le_add_right N0 d
            simp only [hge, ↓reduceIte]
            show (_ + -_) + _ = (_ + _) + -_
            rw [R.add_assoc, R.add_comm (-(finSum _ N0)), ← R.add_assoc]
        have hMeq : M = N0 + (M - N0) := by omega
        rw [hMeq, hgen]
      rw [hsplit_abs, ← finSum_swap (fun j n => R.abs (a j n)) J0 M, ← finSum_swap (fun j n => R.abs (a j n)) J0 N0] at hle1
      exact R.le_trans hle1 (htail_j M J0 (Nat.le_refl J0) hge0).1
  have hpart4 : R.abs (finSum rowSum J0 - S) < ε / ((1 + 1) * (1 + 1)) :=
    hJ2 J0 (Nat.le_max_right J1 J2)
  let x1 := finSum colSum N
  let x2 := finSum (fun j => finSum (fun n => a j n) N) J0
  let x3 := finSum (fun j => finSum (fun n => a j n) N0) J0
  let x4 := finSum rowSum J0
  have htelesc : x1 - S = ((x1 - x2) + (x2 - x3)) + ((x3 - x4) + (x4 - S)) := by
    have hstep : ∀ p q r : R, (p - q) + (q - r) = p - r := fun p q r => by
      show (p + -q) + (q + -r) = p + -r
      rw [R.add_assoc, ← R.add_assoc (-q), R.add_comm (-q) q, R.add_neg_cancel, R.zero_add]
    rw [hstep x1 x2 x3, hstep x3 x4 S, hstep x1 x3 S]
  have hle_sum : R.abs (x1 - S) ≤ (R.abs (x1 - x2) + R.abs (x2 - x3)) + (R.abs (x3 - x4) + R.abs (x4 - S)) := by
    rw [htelesc]
    exact R.le_trans (R.abs_add _ _) (R.add_le_add (R.abs_add _ _) (R.abs_add _ _))
  have hsum4 : (ε / ((1 + 1) * (1 + 1)) + ε / ((1 + 1) * (1 + 1))) +
               (ε / ((1 + 1) * (1 + 1)) + ε / ((1 + 1) * (1 + 1))) = ε := by
    show (ε * R.inv ((1 + 1) * (1 + 1)) + ε * R.inv ((1 + 1) * (1 + 1))) +
         (ε * R.inv ((1 + 1) * (1 + 1)) + ε * R.inv ((1 + 1) * (1 + 1))) = ε
    have h1 : ∀ z : R, (z + z) + (z + z) = ((1 + 1) * (1 + 1)) * z := fun z => by
      rw [R.mul_assoc (1 + 1) (1 + 1) z, R.add_mul 1 1 ((1 + 1) * z), R.one_mul, R.add_mul 1 1 z, R.one_mul]
    rw [h1, R.mul_comm ((1 + 1) * (1 + 1)), R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel h4pos.2.symm, R.mul_one]
  have hlt1 : R.abs (x1 - x2) + R.abs (x2 - x3) < ε / ((1 + 1) * (1 + 1)) + ε / ((1 + 1) * (1 + 1)) :=
    R.lt_of_le_of_lt (R.add_le_add_right hpart1 _)
      (by rw [R.add_comm (ε / ((1 + 1) * (1 + 1))) (R.abs (x2 - x3)), R.add_comm (ε / ((1 + 1) * (1 + 1)))]; exact R.add_lt_add_right hpart2 _)
  have hlt2 : R.abs (x3 - x4) + R.abs (x4 - S) < ε / ((1 + 1) * (1 + 1)) + ε / ((1 + 1) * (1 + 1)) :=
    R.lt_of_le_of_lt (R.add_le_add_right hpart3 _)
      (by rw [R.add_comm (ε / ((1 + 1) * (1 + 1))) (R.abs (x4 - S)), R.add_comm (ε / ((1 + 1) * (1 + 1)))]; exact R.add_lt_add_right hpart4 _)
  have hlt_all := R.add_lt_add hlt1 hlt2
  rw [hsum4] at hlt_all
  exact R.lt_of_le_of_lt hle_sum hlt_all

-- Operator vector space L(X, X) and finite-rank subspace
abbrev OpVec (X : BanachSpace) : RVec where
  Carrier := BoundedLinearMap X X
  zero := BoundedLinearMap.zero X X
  add := BoundedLinearMap.add
  neg := fun T => BoundedLinearMap.smul (-1) T
  smul := BoundedLinearMap.smul
  add_comm := fun T S => BoundedLinearMap.ext fun x => X.add_comm _ _
  add_assoc := fun T S U => BoundedLinearMap.ext fun x => X.add_assoc _ _ _
  zero_add := fun T => BoundedLinearMap.ext fun x => X.zero_add _
  add_neg := fun T => BoundedLinearMap.ext fun x => by
    show X.add (T.toFun x) (X.smul (-1) (T.toFun x)) = X.zero
    have h2 := X.add_smul 1 (-1) (T.toFun x)
    rw [R.add_neg_cancel, X.zero_smul, X.one_smul] at h2
    exact h2.symm
  one_smul := fun T => BoundedLinearMap.ext fun x => X.one_smul _
  mul_smul := fun a b T => BoundedLinearMap.ext fun x => X.mul_smul a b _
  smul_add := fun a T S => BoundedLinearMap.ext fun x => X.smul_add a _ _
  add_smul := fun a b T => BoundedLinearMap.ext fun x => X.add_smul a b _

def rankOne (X : BanachSpace) (y_star : (Dual X).Carrier) (z : X.Carrier) : BoundedLinearMap X X where
  toFun := fun x => X.smul (y_star.toFun x) z
  map_add := fun x1 x2 => by rw [y_star.map_add]; exact X.add_smul _ _ z
  map_smul := fun a x => by rw [y_star.map_smul]; exact X.mul_smul a _ z
  bounded := ⟨y_star.opNorm * X.norm z, R.mul_nonneg y_star.opNorm_nonneg (X.norm_nonneg z), fun x => by
    rw [X.norm_smul, R.mul_comm (R.abs (y_star.toFun x)) (X.norm z), R.mul_comm (y_star.opNorm) (X.norm z), R.mul_assoc]
    exact R.mul_le_mul_of_nonneg_left (y_star.le_opNorm_mul x) (X.norm_nonneg z)⟩

theorem isFiniteRank_zero (X : BanachSpace) : IsFiniteRank (BoundedLinearMap.zero X X) :=
  ⟨0, fun _ => BoundedLinearMap.zero X RealBanach, fun _ => X.zero, fun _ => rfl⟩

theorem isFiniteRank_add {X : BanachSpace} {T S : BoundedLinearMap X X}
    (hT : IsFiniteRank T) (hS : IsFiniteRank S) : IsFiniteRank (BoundedLinearMap.add T S) := by
  obtain ⟨m1, φ1, y1, h1⟩ := hT
  obtain ⟨m2, φ2, y2, h2⟩ := hS
  refine ⟨m1 + m2, fun i => if i < m1 then φ1 i else φ2 (i - m1),
          fun i => if i < m1 then y1 i else y2 (i - m1), fun x => ?_⟩
  show X.add (T.toFun x) (S.toFun x) = _
  rw [h1 x, h2 x]
  have hgen : ∀ d, X.bFinSum (fun i => X.smul ((if i < m1 then φ1 i else φ2 (i - m1)).toFun x)
                                              (if i < m1 then y1 i else y2 (i - m1))) (m1 + d) =
                   X.add (X.bFinSum (fun i => X.smul ((φ1 i).toFun x) (y1 i)) m1)
                         (X.bFinSum (fun i => X.smul ((φ2 i).toFun x) (y2 i)) d) := by
    intro d; induction d with
    | zero =>
      simp only [Nat.add_zero]
      rw [BanachSpace.bFinSum, X.add_zero]
      have heq : ∀ l, l ≤ m1 →
          X.bFinSum (fun i => X.smul ((if i < m1 then φ1 i else φ2 (i - m1)).toFun x)
                                     (if i < m1 then y1 i else y2 (i - m1))) l =
          X.bFinSum (fun i => X.smul ((φ1 i).toFun x) (y1 i)) l := by
        intro l; induction l with
        | zero => intro _; rfl
        | succ l ihl =>
          intro hl; rw [BanachSpace.bFinSum, BanachSpace.bFinSum, ihl (by omega)]
          have hlt : l < m1 := by omega
          simp [hlt]
      exact heq m1 (Nat.le_refl m1)
    | succ d ihd =>
      rw [Nat.add_succ, BanachSpace.bFinSum, ihd, BanachSpace.bFinSum, X.add_assoc]
      have hnot : ¬(m1 + d < m1) := by omega
      have hsub : m1 + d - m1 = d := by omega
      simp [hnot, hsub]
  exact (hgen m2).symm

theorem isFiniteRank_smul {X : BanachSpace} (a : R) {T : BoundedLinearMap X X}
    (hT : IsFiniteRank T) : IsFiniteRank (BoundedLinearMap.smul a T) := by
  obtain ⟨m, φ, y, h⟩ := hT
  refine ⟨m, φ, fun i => X.smul a (y i), fun x => ?_⟩
  show X.smul a (T.toFun x) = _
  rw [h x]
  have hgen : ∀ l, X.smul a (X.bFinSum (fun i => X.smul ((φ i).toFun x) (y i)) l) =
                   X.bFinSum (fun i => X.smul ((φ i).toFun x) (X.smul a (y i))) l := by
    intro l; induction l with
    | zero => exact X.smul_zero a
    | succ l ihl =>
      rw [BanachSpace.bFinSum, BanachSpace.bFinSum, X.smul_add, ihl, ← X.mul_smul, ← X.mul_smul, R.mul_comm a]
  exact hgen m

theorem isFiniteRank_rankOne (X : BanachSpace) (y_star : (Dual X).Carrier) (z : X.Carrier) :
    IsFiniteRank (rankOne X y_star z) :=
  ⟨1, fun _ => y_star, fun _ => z, fun x => by
    show X.smul (y_star.toFun x) z = X.add X.zero (X.smul (y_star.toFun x) z)
    exact (X.zero_add _).symm⟩

-- Continuity of bounded linear map with respect to BHasSum
theorem boundedLinearMap_bHasSum {X Y : BanachSpace} (T : BoundedLinearMap X Y)
    {f : Nat → X.Carrier} {x : X.Carrier} (hf : X.BHasSum f x) :
    Y.BHasSum (fun n => T.toFun (f n)) (T.toFun x) := by
  intro ε hε
  have hCpos : 0 < T.opNorm + 1 := R.lt_of_le_of_lt T.opNorm_nonneg
    (by have := R.add_lt_add_right R.zero_lt_one T.opNorm; rwa [R.zero_add, R.add_comm 1] at this)
  obtain ⟨N, hN⟩ := hf (ε / (T.opNorm + 1)) (R.div_pos hε hCpos)
  refine ⟨N, fun n hn => ?_⟩
  have hlin : ∀ m, Y.bFinSum (fun k => T.toFun (f k)) m = T.toFun (X.bFinSum f m) := by
    intro m; induction m with
    | zero => exact T.map_zero.symm
    | succ m ihm => rw [BanachSpace.bFinSum, BanachSpace.bFinSum, ihm, T.map_add]
  rw [hlin n]
  have hsub : Y.sub (T.toFun (X.bFinSum f n)) (T.toFun x) = T.toFun (X.sub (X.bFinSum f n) x) := by
    unfold BanachSpace.sub
    rw [T.map_add]
    have hneg : T.toFun (X.neg x) = Y.neg (T.toFun x) := by
      have h1 := T.map_smul (-1) x
      have hx : X.smul (-1) x = X.neg x := by
        have h2 := X.add_smul 1 (-1) x
        rw [R.add_neg_cancel, X.zero_smul, X.one_smul] at h2
        have h3 := congrArg (X.add (X.neg x)) h2
        rw [← X.add_assoc, X.add_comm (X.neg x) x, X.add_neg, X.zero_add, X.add_zero] at h3
        exact h3.symm
      have hy : Y.smul (-1) (T.toFun x) = Y.neg (T.toFun x) := by
        have h2 := Y.add_smul 1 (-1) (T.toFun x)
        rw [R.add_neg_cancel, Y.zero_smul, Y.one_smul] at h2
        have h3 := congrArg (Y.add (Y.neg (T.toFun x))) h2
        rw [← Y.add_assoc, Y.add_comm (Y.neg (T.toFun x)) (T.toFun x), Y.add_neg, Y.zero_add, Y.add_zero] at h3
        exact h3.symm
      rw [← hx, ← hy]; exact h1
    rw [hneg]
  rw [hsub]
  have h1 := T.le_opNorm_mul (X.sub (X.bFinSum f n) x)
  have h2 := R.mul_le_mul_of_nonneg_right (by have := R.add_le_add_right R.zero_lt_one.1 T.opNorm; rwa [R.zero_add, R.add_comm 1] at this) (X.norm_nonneg (X.sub (X.bFinSum f n) x))
  have h3 := R.mul_lt_mul_of_pos_left (hN n hn) hCpos
  rw [R.mul_comm (T.opNorm + 1) (ε / (T.opNorm + 1)), R.div_mul_cancel hCpos.2.symm] at h3
  exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3

-- Evaluation of a BHasSum in Dual X at a point x ∈ X gives RHasSum
theorem dual_eval_bHasSum (X : BanachSpace) {f : Nat → (Dual X).Carrier} {u : (Dual X).Carrier}
    (hf : (Dual X).BHasSum f u) (x : X.Carrier) :
    RHasSum (fun n => (f n).toFun x) (u.toFun x) := by
  let ev : BoundedLinearMap (Dual X) RealBanach := {
    toFun := fun φ => φ.toFun x
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    bounded := ⟨X.norm x, X.norm_nonneg x, fun φ => by
      show R.abs (φ.toFun x) ≤ X.norm x * φ.opNorm
      rw [R.mul_comm]; exact φ.le_opNorm_mul x⟩
  }
  have h := boundedLinearMap_bHasSum ev hf
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have heq : ∀ m, finSum (fun k => (f k).toFun x) m = RealBanach.bFinSum (fun k => ev.toFun (f k)) m := by
    intro m; induction m with
    | zero => rfl
    | succ m ihm => rw [finSum_succ, BanachSpace.bFinSum, ihm]; rfl
  rw [heq n]; exact hN n hn

-- Helper: rpow x 0 = 1 for x > 0
theorem R.rpow_zero_exp {x : R} (hx : 0 < x) : R.rpow x 0 = 1 := by
  unfold R.rpow; simp only [hx, ↓reduceIte, R.zero_mul]; exact R.exp_zero

-- PART IV: Dual q-AP implies q-AP (via Hahn-Banach + Choi-Kim Theorem 29 + Fubini)
theorem hasQAP_dual_implies_hasQAP {q : R} (hq : 1 < q) (X : BanachSpace)
    (hdual : HasQAP q (Dual X)) : HasQAP q X := by
  classical
  have hle_of_not_lt : ∀ {x y : R}, ¬(x < y) → y ≤ x := fun h =>
    Classical.byContradiction fun h' => h (R.not_le.mp h')
  apply Classical.byContradiction; intro hnot
  -- Unpack ¬HasQAP q X: obtain q-compact K ⊆ QCo q X x and ε0 > 0 with no finite-rank ε0-approximation
  have h1 : ∃ K : X.Carrier → Prop, IsQCompact q X K ∧
      ∃ ε0 : R, 0 < ε0 ∧ ∀ S : BoundedLinearMap X X, IsFiniteRank S →
        ∃ v : X.Carrier, K v ∧ ε0 < X.norm (X.sub v (S.toFun v)) := by
    apply Classical.byContradiction; intro hnone
    apply hnot; intro K hK ε hε
    apply Classical.byContradiction; intro hnoS
    apply hnone; refine ⟨K, hK, ε, hε, fun S hS => ?_⟩
    apply Classical.byContradiction; intro hnov
    apply hnoS; refine ⟨S, hS, fun v hv => ?_⟩
    exact Classical.byContradiction fun hgt => hnov ⟨v, hv, R.not_le.mp hgt⟩
  obtain ⟨K, ⟨xseq, hx_ellq, hKsub⟩, ε0, hε0, hfar⟩ := h1
  obtain ⟨Mx, hMx⟩ := hx_ellq
  have hMx_nn : 0 ≤ Mx := by
    have h0 := hMx 0; rw [finSum_zero] at h0; exact h0
  have hq_pos : 0 < q := R.lt_trans R.zero_lt_one hq
  have hqstar : 1 < conjExp q := conjExp_gt_one hq
  have hqstar_pos : 0 < conjExp q := R.lt_trans R.zero_lt_one hqstar
  let xvec : (EllQVec hq X).Carrier := ⟨xseq, ⟨Mx, hMx⟩⟩
  -- Linear map Φ : OpVec X → EllQVec hq X, T ↦ (T (xseq n))_n
  let Φ : BoundedLinearMap X X → (EllQVec hq X).Carrier := fun T =>
    ⟨fun n => T.toFun (xseq n), by
      refine ⟨R.rpow T.opNorm q * Mx, fun N => ?_⟩
      have hle : finSum (fun n => R.rpow (X.norm (T.toFun (xseq n))) q) N ≤
                 finSum (fun n => R.rpow T.opNorm q * R.rpow (X.norm (xseq n)) q) N := by
        apply finSum_le N; intro n _
        have h1 := R.rpow_mono (X.norm_nonneg _) (T.le_opNorm_mul (xseq n)) hq_pos
        rw [R.rpow_mul_base T.opNorm_nonneg (X.norm_nonneg _) q] at h1
        exact h1
      rw [finSum_mul_left] at hle
      exact R.le_trans hle (R.mul_le_mul_of_nonneg_left (hMx N) (R.rpow_nonneg _ _))⟩
  have hΦ_add : ∀ T S, Φ ((OpVec X).add T S) = (EllQVec hq X).add (Φ T) (Φ S) :=
    fun T S => Subtype.ext (funext fun n => rfl)
  have hΦ_smul : ∀ a T, Φ ((OpVec X).smul a T) = (EllQVec hq X).smul a (Φ T) :=
    fun a T => Subtype.ext (funext fun n => rfl)
  have hΦ_zero : Φ (OpVec X).zero = (EllQVec hq X).zero := Subtype.ext (funext fun _ => rfl)
  -- Pullback seminorm p_x T := epsNorm hq X (Φ T) on OpVec X
  let px : BoundedLinearMap X X → R := fun T => epsNorm hq X (Φ T)
  have hpx_semi : IsSeminorm (OpVec X) px := {
    nonneg := fun T => (epsNorm_isSeminorm hq X).nonneg (Φ T)
    add_le := fun T S => by show epsNorm hq X (Φ ((OpVec X).add T S)) ≤ _; rw [hΦ_add]; exact (epsNorm_isSeminorm hq X).add_le _ _
    smul_eq := fun a T => by show epsNorm hq X (Φ ((OpVec X).smul a T)) = _; rw [hΦ_smul]; exact (epsNorm_isSeminorm hq X).smul_eq a _
  }
  -- Distance from id_X to IsFiniteRank in seminorm px is ≥ ε0
  have hdist : ∀ S, IsFiniteRank S → ε0 ≤ px ((OpVec X).sub (BoundedLinearMap.id X) S) := by
    intro S hS
    obtain ⟨v, hvK, hfar_v⟩ := hfar S hS
    obtain ⟨α, hα_ball, hα_sum⟩ := hKsub v hvK
    let D := (OpVec X).sub (BoundedLinearMap.id X) S
    have hDv : D.toFun v = X.sub v (S.toFun v) := by
      show X.add v (X.smul (-1) (S.toFun v)) = X.add v (X.neg (S.toFun v))
      congr 1
      have h2 := X.add_smul 1 (-1) (S.toFun v)
      rw [R.add_neg_cancel, X.zero_smul, X.one_smul] at h2
      have h3 := congrArg (X.add (X.neg (S.toFun v))) h2
      rw [← X.add_assoc, X.add_comm (X.neg (S.toFun v)) (S.toFun v), X.add_neg, X.zero_add, X.add_zero] at h3
      exact h3.symm
    have hDsum : X.BHasSum (fun n => X.smul (α n) ((Φ D).val n)) (D.toFun v) := by
      have h1 := boundedLinearMap_bHasSum D hα_sum
      have heq : (fun n => D.toFun (X.smul (α n) (xseq n))) = (fun n => X.smul (α n) ((Φ D).val n)) :=
        funext fun n => D.map_smul (α n) (xseq n)
      rwa [heq] at h1
    have heq_pair : D.toFun v = ellQPairSum hq X (Φ D) α hα_ball :=
      X.BTendsto_unique hDsum (ellQPairSum_hasSum hq X (Φ D) α hα_ball)
    have hle_eps : X.norm (X.sub v (S.toFun v)) ≤ epsNorm hq X (Φ D) := by
      rw [← hDv, heq_pair]
      exact norm_ellQPairSum_le_epsNorm hq X (Φ D) α hα_ball
    exact R.le_trans hfar_v.1 hle_eps
  -- Step 1: Hahn-Banach separation on (OpVec X, px)
  obtain ⟨φ, hφ_add, hφ_smul, hφ_fin, hφ_id, hφ_le⟩ :=
    hahn_banach_separate hpx_semi IsFiniteRank
      (isFiniteRank_zero X) (fun {_ _} h1 h2 => isFiniteRank_add h1 h2) (fun a {_} h => isFiniteRank_smul a h)
      (BoundedLinearMap.id X) hε0 hdist
  -- Step 2: Hahn-Banach extension of φ from im(Φ) to EllQVec hq X
  let Wim : (EllQVec hq X).Carrier → Prop := fun u => ∃ T : BoundedLinearMap X X, Φ T = u
  have hWim0 : Wim (EllQVec hq X).zero := ⟨(OpVec X).zero, hΦ_zero⟩
  have hWim_add : ∀ {u v}, Wim u → Wim v → Wim ((EllQVec hq X).add u v) :=
    fun {_ _} ⟨T, hT⟩ ⟨S, hS⟩ => ⟨(OpVec X).add T S, by rw [hΦ_add, hT, hS]⟩
  have hWim_smul : ∀ a {u}, Wim u → Wim ((EllQVec hq X).smul a u) :=
    fun a {_} ⟨T, hT⟩ => ⟨(OpVec X).smul a T, by rw [hΦ_smul, hT]⟩
  have hφ_wd : ∀ T S, Φ T = Φ S → φ T = φ S := by
    intro T S hEq
    have hsub0 : Φ ((OpVec X).sub T S) = (EllQVec hq X).zero := by
      have h1 : (OpVec X).sub T S = (OpVec X).add T ((OpVec X).smul (-1) S) := rfl
      rw [h1, hΦ_add, hΦ_smul, hEq]
      have := (EllQVec hq X).add_smul 1 (-1) (Φ S)
      rw [R.add_neg_cancel, (EllQVec hq X).zero_smul, (EllQVec hq X).one_smul] at this
      exact this.symm
    have hle0 := hφ_le ((OpVec X).sub T S)
    have heps0 : epsNorm hq X (EllQVec hq X).zero = 0 := by
      have h0 := (epsNorm_isSeminorm hq X).smul_eq 0 (EllQVec hq X).zero
      rw [(EllQVec hq X).zero_smul, R.abs_zero, R.zero_mul] at h0; exact h0
    show φ T = φ S
    have hsub_val : φ ((OpVec X).sub T S) = φ T - φ S := by
      have h1 : (OpVec X).sub T S = (OpVec X).add T ((OpVec X).smul (-1) S) := rfl
      rw [h1, hφ_add, hφ_smul]
      show φ T + (-1) * φ S = φ T + -(φ S)
      congr 1; rw [R.neg_mul, R.one_mul]
    rw [hsub_val] at hle0
    have hpx0 : px ((OpVec X).sub T S) = 0 := by show epsNorm hq X (Φ ((OpVec X).sub T S)) = 0; rw [hsub0, heps0]
    rw [hpx0] at hle0
    have habs0 : R.abs (φ T - φ S) = 0 := R.le_antisymm hle0 (R.abs_nonneg _)
    have hdiff0 : φ T - φ S = 0 := by
      by_cases h : 0 ≤ φ T - φ S
      · unfold R.abs at habs0; simp only [h, ↓reduceIte] at habs0; exact habs0
      · unfold R.abs at habs0; simp only [h, ↓reduceIte] at habs0
        have := congrArg (fun z : R => -z) habs0; rw [R.neg_neg] at this
        have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
        rwa [h0] at this
    have := congrArg (· + φ S) hdiff0
    show φ T = φ S
    rw [R.zero_add] at this
    have heq2 : (φ T - φ S) + φ S = φ T := by
      show (φ T + -(φ S)) + φ S = φ T
      rw [R.add_assoc, R.add_comm (-(φ S)), R.add_neg_cancel, R.add_zero]
    rwa [heq2] at this
  let f0 : (EllQVec hq X).Carrier → R := fun u =>
    if h : Wim u then φ (Classical.choose h) else 0
  have hf0_Φ : ∀ T, f0 (Φ T) = φ T := fun T => by
    unfold f0; have hmem : Wim (Φ T) := ⟨T, rfl⟩
    simp only [hmem, ↓reduceDIte]
    exact hφ_wd _ T (Classical.choose_spec hmem)
  obtain ⟨ψ, hψ_add, hψ_smul, hψ_ext, hψ_le⟩ :=
    hahn_banach_extend (epsNorm_isSeminorm hq X) Wim hWim0 hWim_add hWim_smul f0
      (fun {_ _} ⟨T, hT⟩ ⟨S, hS⟩ => by rw [← hT, ← hS, ← hΦ_add, hf0_Φ, hf0_Φ, hf0_Φ, hφ_add])
      (fun a {_} ⟨T, hT⟩ => by rw [← hT, ← hΦ_smul, hf0_Φ, hf0_Φ, hφ_smul])
      (fun {_} ⟨T, hT⟩ => by rw [← hT, hf0_Φ]; exact R.le_trans (R.le_abs _) (hφ_le T))
  have hψ_Φ : ∀ T, ψ (Φ T) = φ T := fun T => by rw [hψ_ext (Φ T) ⟨T, rfl⟩, hf0_Φ]
  -- Step 3: Apply Choi-Kim Representation Theorem (Claim C)!
  obtain ⟨lam, xstar, suppBound, hlam_ball, hlam_supp, ⟨M, hM⟩, hψ_rep⟩ :=
    choi_kim_rep hq X ψ hψ_add hψ_smul hψ_le
  have hM_nn : 0 ≤ M := by have h0 := hM 0; rw [finSum_zero] at h0; exact h0
  -- Step 4: Rescale by a_j = ‖xstar j‖ (zero division by ‖lam j‖_{q*}!)
  let a : Nat → R := fun j => (xstar j).opNorm
  let txstar : Nat → (Dual X).Carrier := fun j =>
    if 0 < a j then (Dual X).smul (R.rpow (a j) (R.inv q - 1)) (xstar j)
    else (Dual X).zero
  let tlam : Nat → Nat → R := fun j n => R.rpow (a j) (R.inv (conjExp q)) * lam j n
  -- Identity 1: tlam j n • txstar j = lam j n • xstar j
  have hres_eq : ∀ j n, (Dual X).smul (tlam j n) (txstar j) = (Dual X).smul (lam j n) (xstar j) := by
    intro j n; unfold txstar tlam
    by_cases ha : 0 < a j
    · simp only [ha, ↓reduceIte]
      rw [← (Dual X).mul_smul]
      congr 1
      rw [R.mul_comm (R.rpow (a j) (R.inv (conjExp q))) (lam j n), R.mul_assoc,
          ← R.rpow_add ha (R.inv (conjExp q)) (R.inv q - 1)]
      have hexp : R.inv (conjExp q) + (R.inv q - 1) = 0 := by
        show R.inv (conjExp q) + (R.inv q + -1) = 0
        rw [← R.add_assoc, R.add_comm (R.inv (conjExp q)) (R.inv q), inv_add_inv_conjExp hq, R.add_neg_cancel]
      rw [hexp, R.rpow_zero_exp ha, R.mul_one]
    · simp only [ha, ↓reduceIte]
      have ha0 : a j = 0 := R.le_antisymm (hle_of_not_lt ha) (xstar j).opNorm_nonneg
      have hx0 : xstar j = (Dual X).zero := ((Dual X).norm_eq_zero (xstar j)).mp ha0
      rw [hx0, (Dual X).smul_zero, (Dual X).smul_zero]
  -- Identity 2: (Dual X).norm (txstar j) = R.rpow (a j) (R.inv q) and R.rpow ‖txstar j‖ q = a j
  have htx_norm : ∀ j, (Dual X).norm (txstar j) = R.rpow (a j) (R.inv q) := by
    intro j; unfold txstar
    by_cases ha : 0 < a j
    · simp only [ha, ↓reduceIte]
      rw [(Dual X).norm_smul]
      have hrp_pos := R.rpow_pos ha (R.inv q - 1)
      have habs : R.abs (R.rpow (a j) (R.inv q - 1)) = R.rpow (a j) (R.inv q - 1) := by
        unfold R.abs; simp [hrp_pos.1]
      rw [habs]
      show R.rpow (a j) (R.inv q - 1) * a j = R.rpow (a j) (R.inv q)
      have h1 := R.rpow_add ha (R.inv q - 1) 1
      rw [R.rpow_one_exp ha.1] at h1
      rw [← h1]
      congr 1
      show (R.inv q + -1) + 1 = R.inv q
      rw [R.add_assoc, R.add_comm (-1) 1, R.add_neg_cancel, R.add_zero]
    · simp only [ha, ↓reduceIte]
      have ha0 : a j = 0 := R.le_antisymm (hle_of_not_lt ha) (xstar j).opNorm_nonneg
      rw [ha0, R.rpow_zero_base]
      exact ((Dual X).norm_eq_zero _).mpr rfl
  have htx_ellq : InEllQ q (Dual X) txstar := by
    refine ⟨M, fun J => ?_⟩
    have heq : finSum (fun j => R.rpow ((Dual X).norm (txstar j)) q) J = finSum (fun j => a j) J := by
      apply finSum_eq_of_eq; intro j _
      rw [htx_norm j, R.rpow_rpow (xstar j).opNorm_nonneg, R.mul_comm (R.inv q) q, R.mul_inv_cancel hq_pos.2.symm,
          R.rpow_one_exp (xstar j).opNorm_nonneg]
    rw [heq]; exact hM J
  -- Identity 3: double sum of |tlam j n|^{q*} ≤ M
  have htlam_dbl : ∀ J N, finSum (fun n => finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) J) N ≤ M := by
    intro J N
    rw [← finSum_swap]
    have hle1 : finSum (fun j => finSum (fun n => R.rpow (R.abs (tlam j n)) (conjExp q)) N) J ≤
                finSum (fun j => a j) J := by
      apply finSum_le J; intro j _
      have heq_row : finSum (fun n => R.rpow (R.abs (tlam j n)) (conjExp q)) N =
                     a j * finSum (fun n => R.rpow (R.abs (lam j n)) (conjExp q)) N := by
        rw [← finSum_mul_left]
        apply finSum_eq_of_eq; intro n _
        unfold tlam
        rw [R.abs_mul]
        have hrp_nn : 0 ≤ R.rpow (a j) (R.inv (conjExp q)) := R.rpow_nonneg _ _
        have habs : R.abs (R.rpow (a j) (R.inv (conjExp q))) = R.rpow (a j) (R.inv (conjExp q)) := by
          unfold R.abs; simp [hrp_nn]
        rw [habs, R.rpow_mul_base hrp_nn (R.abs_nonneg _) (conjExp q),
            R.rpow_rpow (xstar j).opNorm_nonneg, R.mul_comm (R.inv (conjExp q)) (conjExp q),
            R.mul_inv_cancel hqstar_pos.2.symm, R.rpow_one_exp (xstar j).opNorm_nonneg]
      rw [heq_row]
      have h1 := R.mul_le_mul_of_nonneg_left (hlam_ball j N) (xstar j).opNorm_nonneg
      rwa [R.mul_one] at h1
    exact R.le_trans hle1 (hM J)
  -- Step 5: Define W_n and u_n^* = ∑_j tlam j n • txstar j ∈ Dual X
  let Wn_qstar : Nat → R := fun n =>
    R.sSup (fun s => ∃ J, s = finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) J)
  let Wn : Nat → R := fun n => R.rpow (Wn_qstar n) (R.inv (conjExp q))
  have hWn_qstar_bdd : ∀ n, ∃ B, ∀ s, (∃ J, s = finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) J) → s ≤ B := by
    intro n; refine ⟨M, fun s ⟨J, hs⟩ => ?_⟩
    rw [hs]
    have h1 := htlam_dbl J (n + 1)
    have h2 : finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) J ≤
              finSum (fun k => finSum (fun j => R.rpow (R.abs (tlam j k)) (conjExp q)) J) (n + 1) := by
      rw [finSum_succ]
      have hnn : 0 ≤ finSum (fun k => finSum (fun j => R.rpow (R.abs (tlam j k)) (conjExp q)) J) n :=
        finSum_nonneg n fun k _ => finSum_nonneg J fun j _ => R.rpow_nonneg _ _
      have h3 := R.add_le_add_right hnn (finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) J)
      rw [R.zero_add] at h3; exact h3
    exact R.le_trans h2 h1
  have hWn_qstar_nn : ∀ n, 0 ≤ Wn_qstar n := fun n =>
    R.le_sSup ⟨0, rfl⟩ (hWn_qstar_bdd n)
  have hWn_qstar_bd : ∀ n J, finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) J ≤ Wn_qstar n := fun n J =>
    R.le_sSup ⟨J, rfl⟩ (hWn_qstar_bdd n)
  have hWn_sum : ∀ N, finSum (fun n => Wn_qstar n) N ≤ M := by
    intro N
    apply Classical.byContradiction; intro hnot
    have hlt : M < finSum (fun n => Wn_qstar n) N := R.not_le.mp hnot
    have hδ : 0 < (finSum (fun n => Wn_qstar n) N - M) / R.ofNat (N + 1) :=
      R.div_pos (R.sub_pos.mpr hlt) (R.ofNat_pos (Nat.succ_pos N))
    have hexJ : ∀ n, ∃ J, Wn_qstar n - (finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1) <
                          finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) J := by
      intro n
      apply Classical.byContradiction; intro hno
      have hle : ∀ s, (∃ J, s = finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) J) →
                      s ≤ Wn_qstar n - (finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1) :=
        fun s ⟨J, hs⟩ => Classical.byContradiction fun h => hno ⟨J, hs ▸ R.not_le.mp h⟩
      have hsup := R.sSup_le ⟨0, 0, rfl⟩ hle
      have hlt' : Wn_qstar n - (finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1) < Wn_qstar n := by
        have := R.add_lt_add_right hδ (Wn_qstar n - (finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1))
        have heq : (Wn_qstar n - (finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1)) +
                   (finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1) = Wn_qstar n := by
          show (Wn_qstar n + -_) + _ = Wn_qstar n
          rw [R.add_assoc, R.add_comm (-_), R.add_neg_cancel, R.add_zero]
        rw [R.zero_add, R.add_comm ((finSum _ N - M) / _), heq] at this; exact this
      exact (R.not_le.mpr hlt') hsup
    -- Take Jmax = max_{n < N} J_n
    have hexJmax : ∃ Jmax, ∀ n < N,
        Wn_qstar n - (finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1) ≤
        finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) Jmax := by
      have hgen : ∀ m, ∃ Jmax, ∀ n < m,
          Wn_qstar n - (finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1) ≤
          finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) Jmax := by
        intro m; induction m with
        | zero => exact ⟨0, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
        | succ m ihm =>
          obtain ⟨J1, hJ1⟩ := ihm
          obtain ⟨J2, hJ2⟩ := hexJ m
          refine ⟨Nat.max J1 J2, fun n hn => ?_⟩
          cases Nat.lt_succ_iff_lt_or_eq.mp hn with
          | inl h => exact R.le_trans (hJ1 n h) (finSum_mono (fun j => R.rpow_nonneg _ _) (Nat.le_max_left _ _))
          | inr heq => subst heq; exact R.le_trans hJ2.1 (finSum_mono (fun j => R.rpow_nonneg _ _) (Nat.le_max_right _ _))
      exact hgen N
    obtain ⟨Jmax, hJmax⟩ := hexJmax
    have hsum_le := finSum_le N hJmax
    rw [finSum_sub, finSum_const] at hsum_le
    have hleM := R.le_trans hsum_le (htlam_dbl Jmax N)
    -- Show N * ((S - M) / (N + 1)) < S - M, contradicting S - N * ((S - M) / (N + 1)) ≤ M
    have hlt_N : R.ofNat N < R.ofNat (N + 1) := by
      rw [R.ofNat_succ]; have := R.add_lt_add_right R.zero_lt_one (R.ofNat N); rwa [R.zero_add, R.add_comm 1] at this
    have hmul_lt := R.mul_lt_mul_of_pos_right hlt_N hδ
    rw [R.mul_comm (R.ofNat (N + 1)), R.div_mul_cancel (R.ofNat_pos (Nat.succ_pos N)).2.symm] at hmul_lt
    -- From S - T ≤ M we get S - M ≤ T, contradicting T < S - M!
    have h1 := R.add_le_add_right hleM (R.ofNat N * ((finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1)) - M)
    have hl : (finSum (fun n => Wn_qstar n) N - R.ofNat N * ((finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1))) +
              (R.ofNat N * ((finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1)) - M) =
              finSum (fun n => Wn_qstar n) N - M := by
      show (_ + -_) + (_ + -_) = _ + -_
      rw [R.add_assoc, ← R.add_assoc (-(R.ofNat N * _)), R.add_comm (-(R.ofNat N * _)), R.add_neg_cancel, R.zero_add]
    have hr : M + (R.ofNat N * ((finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1)) - M) =
              R.ofNat N * ((finSum (fun k => Wn_qstar k) N - M) / R.ofNat (N + 1)) := by
      show M + (_ + -M) = _
      rw [R.add_comm (R.ofNat N * _), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rw [hl, hr] at h1
    exact (R.not_le.mpr hmul_lt) h1
  -- Construct ustar n ∈ Dual X via abs_summable_hasSum (Dual X)
  have hustar_ex : ∀ n, ∃ u : (Dual X).Carrier,
      (Dual X).BHasSum (fun j => (Dual X).smul (tlam j n) (txstar j)) u ∧
      (Dual X).norm u ≤ Wn n * R.rpow M (R.inv q) := by
    intro n
    apply BanachSpace.abs_summable_hasSum (Dual X)
    intro J
    have heq : finSum (fun j => (Dual X).norm ((Dual X).smul (tlam j n) (txstar j))) J =
               finSum (fun j => R.abs (tlam j n) * (Dual X).norm (txstar j)) J :=
      finSum_eq_of_eq J fun j _ => (Dual X).norm_smul (tlam j n) (txstar j)
    rw [heq]
    have hhold := R.holder_finSum hq (fun j => (Dual X).norm (txstar j)) (fun j => R.abs (tlam j n)) J
      (fun j _ => (Dual X).norm_nonneg _) (fun j _ => R.abs_nonneg _)
    have hswap : finSum (fun j => R.abs (tlam j n) * (Dual X).norm (txstar j)) J =
                 finSum (fun j => (Dual X).norm (txstar j) * R.abs (tlam j n)) J :=
      finSum_eq_of_eq J fun j _ => R.mul_comm _ _
    rw [hswap]
    have h1 := R.rpow_mono (finSum_nonneg J fun j _ => R.rpow_nonneg _ _) (htx_ellq.choose_spec J) (R.inv_pos hq_pos)
    have h1' : R.rpow (finSum (fun j => R.rpow ((Dual X).norm (txstar j)) q) J) (R.inv q) ≤ R.rpow M (R.inv q) := by
      have hM' : finSum (fun j => R.rpow ((Dual X).norm (txstar j)) q) J ≤ M := by
        have heq2 : finSum (fun j => R.rpow ((Dual X).norm (txstar j)) q) J = finSum (fun j => a j) J := by
          apply finSum_eq_of_eq; intro j _
          rw [htx_norm j, R.rpow_rpow (xstar j).opNorm_nonneg, R.mul_comm (R.inv q) q,
              R.mul_inv_cancel hq_pos.2.symm, R.rpow_one_exp (xstar j).opNorm_nonneg]
        rw [heq2]; exact hM J
      exact R.rpow_mono (finSum_nonneg J fun j _ => R.rpow_nonneg _ _) hM' (R.inv_pos hq_pos)
    have h2 : R.rpow (finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) J) (R.inv (conjExp q)) ≤ Wn n :=
      R.rpow_mono (finSum_nonneg J fun j _ => R.rpow_nonneg _ _) (hWn_qstar_bd n J) (R.inv_pos hqstar_pos)
    rw [R.mul_comm (Wn n) (R.rpow M (R.inv q))]
    exact R.le_trans hhold (R.le_trans (R.mul_le_mul_of_nonneg_right h1' (R.rpow_nonneg _ _))
                                       (R.mul_le_mul_of_nonneg_left h2 (R.rpow_nonneg _ _)))
  let ustar : Nat → (Dual X).Carrier := fun n => Classical.choose (hustar_ex n)
  have hustar_sum : ∀ n, (Dual X).BHasSum (fun j => (Dual X).smul (tlam j n) (txstar j)) (ustar n) :=
    fun n => (Classical.choose_spec (hustar_ex n)).1
  have hustar_norm : ∀ n, (Dual X).norm (ustar n) ≤ Wn n * R.rpow M (R.inv q) :=
    fun n => (Classical.choose_spec (hustar_ex n)).2
  -- Key scaling property: ustar n is a Wn n-multiple of an element of QCo q (Dual X) txstar!
  have hustar_qco_bound : ∀ (T : BoundedLinearMap (Dual X) (Dual X)) (δ : R), 0 ≤ δ →
      (∀ v, QCo q (Dual X) txstar v → (Dual X).norm (T.toFun v) ≤ δ) →
      ∀ n, (Dual X).norm (T.toFun (ustar n)) ≤ δ * Wn n := by
    intro T δ hδ hT n
    by_cases hW : 0 < Wn n
    · have hWq : 0 < Wn_qstar n := by
        apply Classical.byContradiction; intro hnot
        have h0 : Wn_qstar n = 0 := R.le_antisymm (hle_of_not_lt hnot) (hWn_qstar_nn n)
        have : Wn n = 0 := by unfold Wn; rw [h0, R.rpow_zero_base]
        rw [this] at hW; exact hW.2 rfl
      let v : (Dual X).Carrier := (Dual X).smul (R.inv (Wn n)) (ustar n)
      have hv_qco : QCo q (Dual X) txstar v := by
        refine ⟨fun j => R.inv (Wn n) * tlam j n, ?_, ?_⟩
        · intro J
          have heq : finSum (fun j => R.rpow (R.abs (R.inv (Wn n) * tlam j n)) (conjExp q)) J =
                     R.inv (Wn_qstar n) * finSum (fun j => R.rpow (R.abs (tlam j n)) (conjExp q)) J := by
            rw [← finSum_mul_left]
            apply finSum_eq_of_eq; intro j _
            rw [R.abs_mul]
            have hinv_pos : 0 < R.inv (Wn n) := R.inv_pos hW
            have habs : R.abs (R.inv (Wn n)) = R.inv (Wn n) := by unfold R.abs; simp [hinv_pos.1]
            rw [habs, R.rpow_mul_base hinv_pos.1 (R.abs_nonneg _) (conjExp q)]
            congr 1
            have h1 : R.rpow (R.inv (Wn n)) (conjExp q) * Wn_qstar n = 1 := by
              have hWpow : R.rpow (Wn n) (conjExp q) = Wn_qstar n := by
                unfold Wn; rw [R.rpow_rpow (hWn_qstar_nn n), R.mul_comm (R.inv (conjExp q)),
                  R.mul_inv_cancel hqstar_pos.2.symm, R.rpow_one_exp (hWn_qstar_nn n)]
              rw [← hWpow, ← R.rpow_mul_base hinv_pos.1 hW.1 (conjExp q),
                  R.mul_comm (R.inv (Wn n)) (Wn n), R.mul_inv_cancel hW.2.symm, R.rpow_one_base]
            have h2 := congrArg (· * R.inv (Wn_qstar n)) h1
            rw [R.mul_assoc, R.mul_inv_cancel hWq.2.symm, R.mul_one, R.one_mul] at h2
            exact h2
          rw [heq]
          have h1 := R.mul_le_mul_of_nonneg_left (hWn_qstar_bd n J) (R.inv_pos hWq).1
          rw [R.mul_comm (R.inv (Wn_qstar n)) (Wn_qstar n), R.mul_inv_cancel hWq.2.symm] at h1
          exact h1
        · have hscale : (Dual X).BHasSum (fun j => (Dual X).smul (R.inv (Wn n)) ((Dual X).smul (tlam j n) (txstar j))) v :=
            boundedLinearMap_bHasSum (BoundedLinearMap.smul (R.inv (Wn n)) (BoundedLinearMap.id (Dual X))) (hustar_sum n)
          have heq : (fun j => (Dual X).smul (R.inv (Wn n)) ((Dual X).smul (tlam j n) (txstar j))) =
                     (fun j => (Dual X).smul (R.inv (Wn n) * tlam j n) (txstar j)) :=
            funext fun j => ((Dual X).mul_smul (R.inv (Wn n)) (tlam j n) (txstar j)).symm
          rwa [heq] at hscale
      have hu_eq : ustar n = (Dual X).smul (Wn n) v := by
        unfold v; rw [← (Dual X).mul_smul, R.mul_inv_cancel hW.2.symm, (Dual X).one_smul]
      rw [hu_eq, T.map_smul, (Dual X).norm_smul]
      have habs : R.abs (Wn n) = Wn n := by unfold R.abs; simp [hW.1]
      rw [habs, R.mul_comm δ (Wn n)]
      exact R.mul_le_mul_of_nonneg_left (hT v hv_qco) hW.1
    · have hW0 : Wn n = 0 := R.le_antisymm (hle_of_not_lt hW) (R.rpow_nonneg _ _)
      have hunorm0 : (Dual X).norm (ustar n) = 0 := by
        have h1 := hustar_norm n; rw [hW0, R.zero_mul] at h1
        exact R.le_antisymm h1 ((Dual X).norm_nonneg _)
      have hu0 : ustar n = (Dual X).zero := ((Dual X).norm_eq_zero _).mp hunorm0
      rw [hu0, T.map_zero, (Dual X).norm_zero, hW0, R.mul_zero]; exact R.le_refl 0
  -- Bound C := M^{1/q*} * Mx^{1/q} for ∑_n Wn n * ‖xseq n‖
  let C : R := R.rpow M (R.inv (conjExp q)) * R.rpow Mx (R.inv q)
  have hC_nn : 0 ≤ C := R.mul_nonneg (R.rpow_nonneg _ _) (R.rpow_nonneg _ _)
  have hWx_sum : ∀ N, finSum (fun n => Wn n * X.norm (xseq n)) N ≤ C := by
    intro N
    have hhold := R.holder_finSum hq (fun n => X.norm (xseq n)) Wn N
      (fun n _ => X.norm_nonneg _) (fun n _ => R.rpow_nonneg _ _)
    have hswap : finSum (fun n => Wn n * X.norm (xseq n)) N = finSum (fun n => X.norm (xseq n) * Wn n) N :=
      finSum_eq_of_eq N fun n _ => R.mul_comm _ _
    rw [hswap]
    have h1 : R.rpow (finSum (fun n => R.rpow (X.norm (xseq n)) q) N) (R.inv q) ≤ R.rpow Mx (R.inv q) :=
      R.rpow_mono (finSum_nonneg N fun n _ => R.rpow_nonneg _ _) (hMx N) (R.inv_pos hq_pos)
    have h2 : R.rpow (finSum (fun n => R.rpow (Wn n) (conjExp q)) N) (R.inv (conjExp q)) ≤ R.rpow M (R.inv (conjExp q)) := by
      have heq : finSum (fun n => R.rpow (Wn n) (conjExp q)) N = finSum (fun n => Wn_qstar n) N := by
        apply finSum_eq_of_eq; intro n _
        unfold Wn; rw [R.rpow_rpow (hWn_qstar_nn n), R.mul_comm (R.inv (conjExp q)),
          R.mul_inv_cancel hqstar_pos.2.symm, R.rpow_one_exp (hWn_qstar_nn n)]
      rw [heq]
      exact R.rpow_mono (finSum_nonneg N fun n _ => hWn_qstar_nn n) (hWn_sum N) (R.inv_pos hqstar_pos)
    unfold C; rw [R.mul_comm (R.rpow M (R.inv (conjExp q))) (R.rpow Mx (R.inv q))]
    exact R.le_trans hhold (R.le_trans (R.mul_le_mul_of_nonneg_right h1 (R.rpow_nonneg _ _))
                                       (R.mul_le_mul_of_nonneg_left h2 (R.rpow_nonneg _ _)))
  -- Step 6: Apply HasQAP q (Dual X) to K* = QCo q (Dual X) txstar with δ = ε0 / (2 * (C + 1))!
  have h2pos : (0 : R) < 1 + 1 := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_right R.zero_lt_one 1; rwa [R.zero_add] at this)
  have hC1_pos : 0 < C + 1 := R.lt_of_le_of_lt hC_nn
    (by have := R.add_lt_add_right R.zero_lt_one C; rwa [R.zero_add, R.add_comm 1] at this)
  let δ : R := ε0 / ((1 + 1) * (C + 1))
  have hδ_pos : 0 < δ := R.div_pos hε0 (R.mul_pos h2pos hC1_pos)
  obtain ⟨S, hS_fin, hS_approx⟩ := hdual (QCo q (Dual X) txstar) ⟨txstar, htx_ellq, fun _ hv => hv⟩ δ hδ_pos
  -- Bound |finSum_{n<N} ((ustar n)(xseq n) - (S (ustar n))(xseq n))| ≤ δ * C!
  have hdiff_bd : ∀ N, R.abs (finSum (fun n => (ustar n).toFun (xseq n) - (S.toFun (ustar n)).toFun (xseq n)) N) ≤ δ * C := by
    intro N
    let Dstar : BoundedLinearMap (Dual X) (Dual X) := (OpVec (Dual X)).sub (BoundedLinearMap.id (Dual X)) S
    have hDstar_bd : ∀ v, QCo q (Dual X) txstar v → (Dual X).norm (Dstar.toFun v) ≤ δ := by
      intro v hv
      have heq : Dstar.toFun v = (Dual X).sub v (S.toFun v) := by
        show (Dual X).add v ((Dual X).smul (-1) (S.toFun v)) = (Dual X).add v ((Dual X).neg (S.toFun v))
        congr 1
        have h2 := (Dual X).add_smul 1 (-1) (S.toFun v)
        rw [R.add_neg_cancel, (Dual X).zero_smul, (Dual X).one_smul] at h2
        have h3 := congrArg ((Dual X).add ((Dual X).neg (S.toFun v))) h2
        rw [← (Dual X).add_assoc, (Dual X).add_comm ((Dual X).neg (S.toFun v)) (S.toFun v),
            (Dual X).add_neg, (Dual X).zero_add, (Dual X).add_zero] at h3
        exact h3.symm
      rw [heq]; exact hS_approx v hv
    have hle1 : R.abs (finSum (fun n => (ustar n).toFun (xseq n) - (S.toFun (ustar n)).toFun (xseq n)) N) ≤
                finSum (fun n => δ * (Wn n * X.norm (xseq n))) N := by
      apply R.le_trans (finSum_abs_le _ N)
      apply finSum_le N; intro n _
      have heval : (ustar n).toFun (xseq n) - (S.toFun (ustar n)).toFun (xseq n) =
                   (Dstar.toFun (ustar n)).toFun (xseq n) := by
        show (ustar n).toFun (xseq n) + -((S.toFun (ustar n)).toFun (xseq n)) =
             (ustar n).toFun (xseq n) + (-1) * (S.toFun (ustar n)).toFun (xseq n)
        congr 1; rw [R.neg_mul, R.one_mul]
      rw [heval, ← R.mul_assoc]
      exact R.le_trans ((Dstar.toFun (ustar n)).le_opNorm_mul (xseq n))
        (R.mul_le_mul_of_nonneg_right (hustar_qco_bound Dstar δ hδ_pos.1 hDstar_bd n) (X.norm_nonneg _))
    rw [finSum_mul_left] at hle1
    exact R.le_trans hle1 (R.mul_le_mul_of_nonneg_left (hWx_sum N) hδ_pos.1)
  -- Step 7A: Prove RHasSum (fun n => (S.toFun (ustar n)).toFun (xseq n)) 0!
  have hS_sum_zero : RHasSum (fun n => (S.toFun (ustar n)).toFun (xseq n)) 0 := by
    obtain ⟨m, Φs, ystars, hS_eq⟩ := hS_fin
    have hterm_eq : ∀ n, (S.toFun (ustar n)).toFun (xseq n) =
                         finSum (fun i => (Φs i).toFun (ustar n) * (ystars i).toFun (xseq n)) m := by
      intro n; rw [hS_eq (ustar n)]
      have hgen : ∀ l, ((Dual X).bFinSum (fun i => (Dual X).smul ((Φs i).toFun (ustar n)) (ystars i)) l).toFun (xseq n) =
                       finSum (fun i => (Φs i).toFun (ustar n) * (ystars i).toFun (xseq n)) l := by
        intro l; induction l with
        | zero => rfl
        | succ l ihl => rw [BanachSpace.bFinSum, finSum_succ, ← ihl]; rfl
      exact hgen m
    have h0_sum : finSum (fun _ : Nat => (0 : R)) m = 0 := by
      have hgen : ∀ l, finSum (fun _ : Nat => (0 : R)) l = 0 := by
        intro l; induction l with | zero => rfl | succ l ihl => rw [finSum_succ, ihl, R.add_zero]
      exact hgen m
    have hterm_i : ∀ i < m, RHasSum (fun n => (Φs i).toFun (ustar n) * (ystars i).toFun (xseq n)) 0 := by
        intro i _
        -- For fixed Φi ∈ X** and y* ∈ X*, show ∑_n (y*(xseq n)) • ustar n converges to 0 in Dual X!
        have hw_ex : ∃ w : (Dual X).Carrier,
            (Dual X).BHasSum (fun n => (Dual X).smul ((ystars i).toFun (xseq n)) (ustar n)) w ∧
            (Dual X).norm w ≤ (ystars i).opNorm * R.rpow M (R.inv q) * C := by
          apply BanachSpace.abs_summable_hasSum (Dual X)
          intro N
          have hle1 : finSum (fun n => (Dual X).norm ((Dual X).smul ((ystars i).toFun (xseq n)) (ustar n))) N ≤
                      finSum (fun n => ((ystars i).opNorm * R.rpow M (R.inv q)) * (Wn n * X.norm (xseq n))) N := by
            apply finSum_le N; intro n _
            rw [(Dual X).norm_smul]
            have h1 := R.mul_le_mul_of_nonneg_right ((ystars i).le_opNorm_mul (xseq n)) ((Dual X).norm_nonneg (ustar n))
            have h2 := R.mul_le_mul_of_nonneg_left (hustar_norm n) (R.mul_nonneg (ystars i).opNorm_nonneg (X.norm_nonneg (xseq n)))
            have heq : (ystars i).opNorm * X.norm (xseq n) * (Wn n * R.rpow M (R.inv q)) =
                       (ystars i).opNorm * R.rpow M (R.inv q) * (Wn n * X.norm (xseq n)) := by
              rw [R.mul_comm (Wn n) (R.rpow M (R.inv q)),
                  R.mul_assoc ((ystars i).opNorm) (X.norm (xseq n)),
                  ← R.mul_assoc (X.norm (xseq n)),
                  R.mul_comm (X.norm (xseq n)) (R.rpow M (R.inv q)),
                  R.mul_assoc (R.rpow M (R.inv q)),
                  R.mul_comm (X.norm (xseq n)) (Wn n),
                  ← R.mul_assoc ((ystars i).opNorm)]
            rw [← heq]; exact R.le_trans h1 h2
          rw [finSum_mul_left] at hle1
          exact R.le_trans hle1 (R.mul_le_mul_of_nonneg_left (hWx_sum N) (R.mul_nonneg (ystars i).opNorm_nonneg (R.rpow_nonneg _ _)))
        obtain ⟨w, hw_sum, _⟩ := hw_ex
        -- Show w = 0 in Dual X by evaluating at every z ∈ X and using Fubini!
        have hw_zero : w = (Dual X).zero := by
          apply BoundedLinearMap.ext; intro z
          have hev_col : RHasSum (fun n => (ystars i).toFun (xseq n) * (ustar n).toFun z) (w.toFun z) :=
            dual_eval_bHasSum X hw_sum z
          -- Define double array b j n = lam j n * (xstar j).toFun z * (ystars i).toFun (xseq n)
          let b : Nat → Nat → R := fun j n => lam j n * (xstar j).toFun z * (ystars i).toFun (xseq n)
          have hrow_b : ∀ j, RHasSum (fun n => b j n) (finSum (fun n => b j n) (suppBound j)) := by
            intro j ε hε; refine ⟨suppBound j, fun N hN => ?_⟩
            have hconst : ∀ d, finSum (fun n => b j n) (suppBound j + d) = finSum (fun n => b j n) (suppBound j) := by
              intro d; induction d with
              | zero => rfl
              | succ d ihd =>
                rw [Nat.add_succ, finSum_succ, ihd]
                have h0 : b j (suppBound j + d) = 0 := by
                  unfold b; rw [hlam_supp j (suppBound j + d) (Nat.le_add_right _ _), R.zero_mul, R.zero_mul]
                rw [h0, R.add_zero]
            have hNeq : N = suppBound j + (N - suppBound j) := by omega
            rw [hNeq, hconst, R.sub_self, R.abs_zero]; exact hε
          have hcol_b : ∀ n, RHasSum (fun j => b j n) ((ystars i).toFun (xseq n) * (ustar n).toFun z) := by
            intro n
            have hu_ev := dual_eval_bHasSum X (hustar_sum n) z
            intro ε hε
            let c := R.abs ((ystars i).toFun (xseq n)) + 1
            have hc_pos : 0 < c := R.lt_of_le_of_lt (R.abs_nonneg _)
              (by have := R.add_lt_add_right R.zero_lt_one (R.abs ((ystars i).toFun (xseq n))); rwa [R.zero_add, R.add_comm 1] at this)
            obtain ⟨J0, hJ0⟩ := hu_ev (ε / c) (R.div_pos hε hc_pos)
            refine ⟨J0, fun J hJ => ?_⟩
            have heq_f : finSum (fun j => b j n) J =
                         (ystars i).toFun (xseq n) * finSum (fun j => ((Dual X).smul (tlam j n) (txstar j)).toFun z) J := by
              rw [← finSum_mul_left]; apply finSum_eq_of_eq; intro j _
              rw [hres_eq j n]; unfold b; show lam j n * (xstar j).toFun z * (ystars i).toFun (xseq n) =
                (ystars i).toFun (xseq n) * (lam j n * (xstar j).toFun z)
              exact R.mul_comm _ _
            have hmsub : (ystars i).toFun (xseq n) * finSum (fun j => ((Dual X).smul (tlam j n) (txstar j)).toFun z) J -
                         (ystars i).toFun (xseq n) * (ustar n).toFun z =
                         (ystars i).toFun (xseq n) * (finSum (fun j => ((Dual X).smul (tlam j n) (txstar j)).toFun z) J - (ustar n).toFun z) := by
              show _ + -(_ * _) = _ * (_ + -_)
              rw [R.mul_add, R.mul_neg]
            rw [heq_f, hmsub, R.abs_mul]
            have h1 := R.mul_le_mul_of_nonneg_right
              (by have := R.add_le_add_right R.zero_lt_one.1 (R.abs ((ystars i).toFun (xseq n))); rwa [R.zero_add, R.add_comm 1] at this)
              (R.abs_nonneg (finSum (fun j => ((Dual X).smul (tlam j n) (txstar j)).toFun z) J - (ustar n).toFun z))
            have h2 := R.mul_lt_mul_of_pos_left (hJ0 J hJ) hc_pos
            rw [R.mul_comm c (ε / c), R.div_mul_cancel hc_pos.2.symm] at h2
            exact R.lt_of_le_of_lt h1 h2
          have habs_b : ∀ J N, finSum (fun j => finSum (fun n => R.abs (b j n)) N) J ≤
              M * (X.norm z * ((ystars i).opNorm * R.rpow Mx (R.inv q))) := by
            intro J N
            have hle1 : finSum (fun j => finSum (fun n => R.abs (b j n)) N) J ≤
                        finSum (fun j => a j * (X.norm z * ((ystars i).opNorm * R.rpow Mx (R.inv q)))) J := by
              apply finSum_le J; intro j _
              have hrow_le : finSum (fun n => R.abs (b j n)) N ≤
                             R.abs ((xstar j).toFun z) * (ystars i).opNorm * finSum (fun n => R.abs (lam j n) * X.norm (xseq n)) N := by
                rw [← finSum_mul_left]; apply finSum_le N; intro n _
                unfold b; rw [R.abs_mul, R.abs_mul]
                have h1 := R.mul_le_mul_of_nonneg_left ((ystars i).le_opNorm_mul (xseq n))
                  (R.mul_nonneg (R.abs_nonneg (lam j n)) (R.abs_nonneg ((xstar j).toFun z)))
                have heq : R.abs (lam j n) * R.abs ((xstar j).toFun z) * ((ystars i).opNorm * X.norm (xseq n)) =
                           R.abs ((xstar j).toFun z) * (ystars i).opNorm * (R.abs (lam j n) * X.norm (xseq n)) := by
                  rw [R.mul_comm (R.abs (lam j n)) (R.abs ((xstar j).toFun z)),
                      R.mul_assoc (R.abs ((xstar j).toFun z)) (R.abs (lam j n)),
                      ← R.mul_assoc (R.abs (lam j n)) ((ystars i).opNorm),
                      R.mul_comm (R.abs (lam j n)) ((ystars i).opNorm),
                      R.mul_assoc ((ystars i).opNorm), ← R.mul_assoc (R.abs ((xstar j).toFun z))]
                rwa [heq] at h1
              have hhold := R.holder_finSum hq (fun n => X.norm (xseq n)) (fun n => R.abs (lam j n)) N
                (fun n _ => X.norm_nonneg _) (fun n _ => R.abs_nonneg _)
              have hswap : finSum (fun n => R.abs (lam j n) * X.norm (xseq n)) N =
                           finSum (fun n => X.norm (xseq n) * R.abs (lam j n)) N :=
                finSum_eq_of_eq N fun n _ => R.mul_comm _ _
              rw [hswap] at hrow_le
              have h1 : R.rpow (finSum (fun n => R.rpow (X.norm (xseq n)) q) N) (R.inv q) ≤ R.rpow Mx (R.inv q) :=
                R.rpow_mono (finSum_nonneg N fun n _ => R.rpow_nonneg _ _) (hMx N) (R.inv_pos hq_pos)
              have h2 : R.rpow (finSum (fun n => R.rpow (R.abs (lam j n)) (conjExp q)) N) (R.inv (conjExp q)) ≤ 1 := by
                have := R.rpow_mono (finSum_nonneg N fun n _ => R.rpow_nonneg _ _) (hlam_ball j N) (R.inv_pos hqstar_pos)
                rwa [R.rpow_one_base] at this
              have h3 : finSum (fun n => X.norm (xseq n) * R.abs (lam j n)) N ≤ R.rpow Mx (R.inv q) := by
                have := R.le_trans hhold (R.le_trans (R.mul_le_mul_of_nonneg_right h1 (R.rpow_nonneg _ _))
                                                     (R.mul_le_mul_of_nonneg_left h2 (R.rpow_nonneg _ _)))
                rwa [R.mul_one] at this
              have h4 := R.le_trans hrow_le (R.mul_le_mul_of_nonneg_left h3 (R.mul_nonneg (R.abs_nonneg ((xstar j).toFun z)) (ystars i).opNorm_nonneg))
              have h5 := R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_right ((xstar j).le_opNorm_mul z) (ystars i).opNorm_nonneg) (R.rpow_nonneg Mx (R.inv q))
              have heq2 : a j * X.norm z * (ystars i).opNorm * R.rpow Mx (R.inv q) =
                          a j * (X.norm z * ((ystars i).opNorm * R.rpow Mx (R.inv q))) := by
                rw [R.mul_assoc (a j) (X.norm z), R.mul_assoc (a j) (X.norm z * (ystars i).opNorm), R.mul_assoc (X.norm z)]
              rw [← heq2]; exact R.le_trans h4 h5
            rw [finSum_mul_right] at hle1
            exact R.le_trans hle1 (R.mul_le_mul_of_nonneg_right (hM J) (R.mul_nonneg (X.norm_nonneg z) (R.mul_nonneg (ystars i).opNorm_nonneg (R.rpow_nonneg _ _))))
          have hS_row : RHasSum (fun j => finSum (fun n => b j n) (suppBound j)) 0 := by
            have hrep := hψ_rep (Φ (rankOne X (ystars i) z))
            rw [hψ_Φ, hφ_fin _ (isFiniteRank_rankOne X (ystars i) z)] at hrep
            have heq : (fun j => finSum (fun n => lam j n * (xstar j).toFun ((Φ (rankOne X (ystars i) z)).val n)) (suppBound j)) =
                       (fun j => finSum (fun n => b j n) (suppBound j)) := by
              funext j; apply finSum_eq_of_eq; intro n _
              show lam j n * (xstar j).toFun (X.smul ((ystars i).toFun (xseq n)) z) = lam j n * (xstar j).toFun z * (ystars i).toFun (xseq n)
              rw [(xstar j).map_smul]; show lam j n * ((ystars i).toFun (xseq n) * (xstar j).toFun z) = _
              rw [R.mul_comm ((ystars i).toFun (xseq n)) ((xstar j).toFun z), ← R.mul_assoc]
            rwa [heq] at hrep
          have hcol0 := fubini_abs_summable_col b (fun j => finSum (fun n => b j n) (suppBound j))
            (fun n => (ystars i).toFun (xseq n) * (ustar n).toFun z) _ hrow_b hcol_b habs_b 0 hS_row
          exact RTendsto_unique hev_col hcol0
        -- Now apply continuity of Φs i to hw_sum!
        have hΦi := boundedLinearMap_bHasSum (Φs i) hw_sum
        rw [hw_zero, (Φs i).map_zero] at hΦi
        intro ε hε; obtain ⟨N, hN⟩ := hΦi ε hε
        refine ⟨N, fun n hn => ?_⟩
        have heq : ∀ l, finSum (fun k => (Φs i).toFun (ustar k) * (ystars i).toFun (xseq k)) l =
                        RealBanach.bFinSum (fun k => (Φs i).toFun ((Dual X).smul ((ystars i).toFun (xseq k)) (ustar k))) l := by
          intro l; induction l with
          | zero => rfl
          | succ l ihl =>
            rw [finSum_succ, BanachSpace.bFinSum, ihl, (Φs i).map_smul]
            show _ + (Φs i).toFun (ustar l) * (ystars i).toFun (xseq l) = _ + (ystars i).toFun (xseq l) * (Φs i).toFun (ustar l)
            rw [R.mul_comm]
        rw [heq n]; exact hN n hn
    have hfin := finSum_rhasSum (fun i n => (Φs i).toFun (ustar n) * (ystars i).toFun (xseq n)) (fun _ => 0) m hterm_i
    rw [h0_sum] at hfin
    have heq_fn : (fun n => (S.toFun (ustar n)).toFun (xseq n)) =
                  (fun n => finSum (fun i => (Φs i).toFun (ustar n) * (ystars i).toFun (xseq n)) m) :=
      funext hterm_eq
    rwa [heq_fn]
  -- Step 7B: Prove RHasSum (fun n => (ustar n).toFun (xseq n)) (φ (BoundedLinearMap.id X))!
  have hid_sum : RHasSum (fun n => (ustar n).toFun (xseq n)) (φ (BoundedLinearMap.id X)) := by
    let b : Nat → Nat → R := fun j n => lam j n * (xstar j).toFun (xseq n)
    have hrow_b : ∀ j, RHasSum (fun n => b j n) (finSum (fun n => b j n) (suppBound j)) := by
      intro j ε hε; refine ⟨suppBound j, fun N hN => ?_⟩
      have hconst : ∀ d, finSum (fun n => b j n) (suppBound j + d) = finSum (fun n => b j n) (suppBound j) := by
        intro d; induction d with
        | zero => rfl
        | succ d ihd =>
          rw [Nat.add_succ, finSum_succ, ihd]
          have h0 : b j (suppBound j + d) = 0 := by
            unfold b; rw [hlam_supp j (suppBound j + d) (Nat.le_add_right _ _), R.zero_mul]
          rw [h0, R.add_zero]
      have hNeq : N = suppBound j + (N - suppBound j) := by omega
      rw [hNeq, hconst, R.sub_self, R.abs_zero]; exact hε
    have hcol_b : ∀ n, RHasSum (fun j => b j n) ((ustar n).toFun (xseq n)) := by
      intro n
      have heq : (fun j => b j n) = (fun j => ((Dual X).smul (tlam j n) (txstar j)).toFun (xseq n)) := by
        funext j; rw [hres_eq j n]; rfl
      rw [heq]; exact dual_eval_bHasSum X (hustar_sum n) (xseq n)
    have habs_b : ∀ J N, finSum (fun j => finSum (fun n => R.abs (b j n)) N) J ≤ M * R.rpow Mx (R.inv q) := by
      intro J N
      have hle1 : finSum (fun j => finSum (fun n => R.abs (b j n)) N) J ≤
                  finSum (fun j => a j * R.rpow Mx (R.inv q)) J := by
        apply finSum_le J; intro j _
        have hrow_le : finSum (fun n => R.abs (b j n)) N ≤
                       a j * finSum (fun n => X.norm (xseq n) * R.abs (lam j n)) N := by
          rw [← finSum_mul_left]; apply finSum_le N; intro n _
          unfold b; rw [R.abs_mul]
          have h1 := R.mul_le_mul_of_nonneg_left ((xstar j).le_opNorm_mul (xseq n)) (R.abs_nonneg (lam j n))
          have heq : R.abs (lam j n) * (a j * X.norm (xseq n)) = a j * (X.norm (xseq n) * R.abs (lam j n)) := by
            rw [← R.mul_assoc, R.mul_comm (R.abs (lam j n)) (a j), R.mul_assoc, R.mul_comm (R.abs (lam j n))]
          rwa [heq] at h1
        have hhold := R.holder_finSum hq (fun n => X.norm (xseq n)) (fun n => R.abs (lam j n)) N
          (fun n _ => X.norm_nonneg _) (fun n _ => R.abs_nonneg _)
        have h1 : R.rpow (finSum (fun n => R.rpow (X.norm (xseq n)) q) N) (R.inv q) ≤ R.rpow Mx (R.inv q) :=
          R.rpow_mono (finSum_nonneg N fun n _ => R.rpow_nonneg _ _) (hMx N) (R.inv_pos hq_pos)
        have h2 : R.rpow (finSum (fun n => R.rpow (R.abs (lam j n)) (conjExp q)) N) (R.inv (conjExp q)) ≤ 1 := by
          have := R.rpow_mono (finSum_nonneg N fun n _ => R.rpow_nonneg _ _) (hlam_ball j N) (R.inv_pos hqstar_pos)
          rwa [R.rpow_one_base] at this
        have h3 : finSum (fun n => X.norm (xseq n) * R.abs (lam j n)) N ≤ R.rpow Mx (R.inv q) := by
          have := R.le_trans hhold (R.le_trans (R.mul_le_mul_of_nonneg_right h1 (R.rpow_nonneg _ _))
                                               (R.mul_le_mul_of_nonneg_left h2 (R.rpow_nonneg _ _)))
          rwa [R.mul_one] at this
        exact R.le_trans hrow_le (R.mul_le_mul_of_nonneg_left h3 (xstar j).opNorm_nonneg)
      rw [finSum_mul_right] at hle1
      exact R.le_trans hle1 (R.mul_le_mul_of_nonneg_right (hM J) (R.rpow_nonneg _ _))
    have hS_row : RHasSum (fun j => finSum (fun n => b j n) (suppBound j)) (φ (BoundedLinearMap.id X)) := by
      have hrep := hψ_rep (Φ (BoundedLinearMap.id X))
      rwa [hψ_Φ] at hrep
    exact fubini_abs_summable_col b (fun j => finSum (fun n => b j n) (suppBound j))
      (fun n => (ustar n).toFun (xseq n)) _ hrow_b hcol_b habs_b (φ (BoundedLinearMap.id X)) hS_row
  -- Step 8: Combine 7A and 7B to derive contradiction!
  have hdiff_sum : RHasSum (fun n => (ustar n).toFun (xseq n) - (S.toFun (ustar n)).toFun (xseq n)) (φ (BoundedLinearMap.id X)) := by
    intro ε hε
    have hε2 : 0 < ε / (1 + 1) := R.div_pos hε h2pos
    obtain ⟨N1, hN1⟩ := hid_sum (ε / (1 + 1)) hε2
    obtain ⟨N2, hN2⟩ := hS_sum_zero (ε / (1 + 1)) hε2
    refine ⟨Nat.max N1 N2, fun N hN => ?_⟩
    rw [finSum_sub]
    have hsub_eq : (finSum (fun n => (ustar n).toFun (xseq n)) N - finSum (fun n => (S.toFun (ustar n)).toFun (xseq n)) N) -
                   φ (BoundedLinearMap.id X) =
                   (finSum (fun n => (ustar n).toFun (xseq n)) N - φ (BoundedLinearMap.id X)) +
                   -(finSum (fun n => (S.toFun (ustar n)).toFun (xseq n)) N - 0) := by
      show (_ + -_) + -_ = (_ + -_) + -(_ + -(0 : R))
      have h0 : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
      rw [h0, R.add_zero, R.add_assoc, R.add_comm (-(finSum (fun n => (S.toFun (ustar n)).toFun (xseq n)) N)), ← R.add_assoc]
    rw [hsub_eq]
    have hsum : ε / (1 + 1) + ε / (1 + 1) = ε := by
      show ε * R.inv (1 + 1) + ε * R.inv (1 + 1) = ε
      rw [← R.mul_add]
      have h11 : R.inv (1 + 1) + R.inv (1 + 1) = (1 + 1) * R.inv (1 + 1) := by rw [R.add_mul, R.one_mul]
      rw [h11, R.mul_inv_cancel h2pos.2.symm, R.mul_one]
    have hlt := R.add_lt_add (hN1 N (Nat.le_trans (Nat.le_max_left _ _) hN)) (hN2 N (Nat.le_trans (Nat.le_max_right _ _) hN))
    rw [hsum] at hlt
    exact R.lt_of_le_of_lt (by rw [← R.abs_neg (finSum (fun n => (S.toFun (ustar n)).toFun (xseq n)) N - 0)]; exact R.abs_add _ _) hlt
  have hle_lim : R.abs (φ (BoundedLinearMap.id X)) ≤ δ * C := rhasSum_abs_le hdiff_sum hdiff_bd
  have hδC_lt : δ * C < ε0 := by
    have hlt1 : C < (1 + 1) * (C + 1) := by
      have h1 : C < C + 1 := by have := R.add_lt_add_right R.zero_lt_one C; rwa [R.zero_add, R.add_comm 1] at this
      have h2 : C + 1 < (1 + 1) * (C + 1) := by
        rw [R.add_mul, R.one_mul]; have := R.add_lt_add_right hC1_pos (C + 1); rwa [R.zero_add, R.add_comm (C + 1)] at this
      exact R.lt_trans h1 h2
    have hmul := R.mul_lt_mul_of_pos_left hlt1 hδ_pos
    have h1 : δ * ((1 + 1) * (C + 1)) = ε0 := by
      unfold δ; exact R.div_mul_cancel (R.mul_pos h2pos hC1_pos).2.symm
    rwa [h1] at hmul
  have hcontra : ε0 < ε0 := R.lt_of_le_of_lt (R.le_trans hφ_id (R.le_trans (R.le_abs _) hle_lim)) hδC_lt
  exact hcontra.2 rfl

-- ============================================================================
-- MAIN THEOREM: Affirmative Resolution of Kim & Zheng (2020), Problem 2
-- ============================================================================

/--
Resolution of Problem 2 of J. M. Kim and B. Zheng,
"History, Developments and Open Problems on Approximation Properties",
Mathematics 8(7) (2020), 1117:

For every 1 < q < ∞ and every Banach space X, if X* has the (∑ ℓ_q)_1-AP,
then X has the q-AP.
-/
theorem kim_zheng_2020_problem2
    {q : R} (hq : 1 < q) (X : BanachSpace)
    (h : HasSumEllQ1AP q (Dual X)) :
    HasQAP q X :=
  hasQAP_dual_implies_hasQAP hq X (hasSumEllQ1AP_implies_hasQAP hq (Dual X) h)

end KimZhengProblem2

#print axioms KimZhengProblem2.kim_zheng_2020_problem2
#print axioms KimZhengProblem2.hasSumEllQ1AP_implies_hasQAP
#print axioms KimZhengProblem2.hasQAP_dual_implies_hasQAP
#print axioms KimZhengProblem2.choi_kim_rep
