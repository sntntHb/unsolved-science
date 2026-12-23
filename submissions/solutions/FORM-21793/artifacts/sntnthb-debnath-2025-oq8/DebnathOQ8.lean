/-
FORM-21793 Part 1 — Complete Resolution of Open Question (8) of Debnath (2025)
("On some open questions about multivalued enriched interpolative Kannan and
Ciric-Reich-Rus type contractions in a Banach space", Fixed Point Theory 26(2025),
No. 2, 465-476, Section 5(8): Rhoades [41] comparison and Bailey [4] extension).

Standalone pure Lean 4 (v4.36.0, Init-only, zero imports, standard axioms only).
-/

namespace Form21793

/-! ## Section 1: Exact Rational Numbers `Q` -/

structure QRep where
  num : Int
  den : Nat -- represents num / (den + 1)

def QRep.denInt (q : QRep) : Int := Int.ofNat (q.den + 1)

theorem QRep.denInt_pos (q : QRep) : (0 : Int) < q.denInt :=
  Int.ofNat_lt.mpr (Nat.succ_pos q.den)

def QEquiv (a b : QRep) : Prop := a.num * b.denInt = b.num * a.denInt

theorem QEquiv.refl (a : QRep) : QEquiv a a := rfl
theorem QEquiv.symm {a b : QRep} (h : QEquiv a b) : QEquiv b a := Eq.symm h

theorem QEquiv.trans {a b c : QRep} (h1 : QEquiv a b) (h2 : QEquiv b c) : QEquiv a c := by
  unfold QEquiv at *
  have hb : b.denInt ≠ 0 := by have := b.denInt_pos; omega
  have hmul : (a.num * c.denInt) * b.denInt = (c.num * a.denInt) * b.denInt := by grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

def QSetoid : Setoid QRep where
  r := QEquiv
  iseqv := ⟨QEquiv.refl, QEquiv.symm, QEquiv.trans⟩

def Q : Type := Quotient QSetoid

namespace Q

def mkQ (r : QRep) : Q := Quotient.mk QSetoid r
def mk (n : Int) (d : Nat) : Q := mkQ ⟨n, d⟩
def ofInt (n : Int) : Q := mk n 0
def ofNat (n : Nat) : Q := mk (Int.ofNat n) 0

instance : Zero Q := ⟨ofInt 0⟩
instance : One Q := ⟨ofInt 1⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

def repAdd (a b : QRep) : QRep :=
  ⟨a.num * b.denInt + b.num * a.denInt, (a.den + 1) * (b.den + 1) - 1⟩

theorem repAdd_denInt (a b : QRep) : (repAdd a b).denInt = a.denInt * b.denInt := by
  unfold repAdd QRep.denInt
  have h1 : 1 ≤ (a.den + 1) * (b.den + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))
  have h2 : (a.den + 1) * (b.den + 1) - 1 + 1 = (a.den + 1) * (b.den + 1) := Nat.sub_add_cancel h1
  rw [h2]; rfl

def repNeg (a : QRep) : QRep := ⟨-a.num, a.den⟩

def repMul (a b : QRep) : QRep :=
  ⟨a.num * b.num, (a.den + 1) * (b.den + 1) - 1⟩

theorem repMul_denInt (a b : QRep) : (repMul a b).denInt = a.denInt * b.denInt := by
  unfold repMul QRep.denInt
  have h1 : 1 ≤ (a.den + 1) * (b.den + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))
  have h2 : (a.den + 1) * (b.den + 1) - 1 + 1 = (a.den + 1) * (b.den + 1) := Nat.sub_add_cancel h1
  rw [h2]; rfl

def repInv (a : QRep) : QRep :=
  if a.num > 0 then ⟨a.denInt, a.num.natAbs - 1⟩
  else if a.num < 0 then ⟨-a.denInt, a.num.natAbs - 1⟩
  else ⟨0, 0⟩

theorem repInv_denInt_pos (a : QRep) (h : a.num > 0) : (repInv a).denInt = a.num := by
  unfold repInv QRep.denInt
  simp only [h, ↓reduceIte]
  have h1 : 1 ≤ a.num.natAbs := by omega
  have h2 : a.num.natAbs - 1 + 1 = a.num.natAbs := Nat.sub_add_cancel h1
  rw [h2]; exact Int.natAbs_of_nonneg (by omega)

theorem repInv_denInt_neg (a : QRep) (h : a.num < 0) : (repInv a).denInt = -a.num := by
  unfold repInv QRep.denInt
  have hnot : ¬ (a.num > 0) := by omega
  simp only [hnot, h, ↓reduceIte]
  have h1 : 1 ≤ a.num.natAbs := by omega
  have h2 : a.num.natAbs - 1 + 1 = a.num.natAbs := Nat.sub_add_cancel h1
  rw [h2]
  have h3 : (Int.ofNat a.num.natAbs : Int) = -a.num := by
    have := Int.ofNat_natAbs_of_nonpos (by omega : a.num ≤ 0)
    exact this
  exact h3

def repLe (a b : QRep) : Prop := a.num * b.denInt ≤ b.num * a.denInt
def repLt (a b : QRep) : Prop := a.num * b.denInt < b.num * a.denInt

theorem add_wd (a1 a2 b1 b2 : QRep) (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (repAdd a1 b1) (repAdd a2 b2) := by
  unfold QEquiv at *; rw [repAdd_denInt, repAdd_denInt]; simp only [repAdd]; grind

theorem neg_wd (a1 a2 : QRep) (ha : QEquiv a1 a2) : QEquiv (repNeg a1) (repNeg a2) := by
  unfold QEquiv repNeg at *; simp only [QRep.denInt, Int.neg_mul] at *; exact congrArg Neg.neg ha

theorem mul_wd (a1 a2 b1 b2 : QRep) (ha : QEquiv a1 a2) (hb : QEquiv b1 b2) :
    QEquiv (repMul a1 b1) (repMul a2 b2) := by
  unfold QEquiv at *; rw [repMul_denInt, repMul_denInt]; simp only [repMul]; grind

theorem inv_wd (a1 a2 : QRep) (ha : QEquiv a1 a2) : QEquiv (repInv a1) (repInv a2) := by
  unfold QEquiv at *
  have hd1 := a1.denInt_pos
  have hd2 := a2.denInt_pos
  by_cases h1 : a1.num > 0
  · have h2 : a2.num > 0 := by
      have hpos : 0 < a1.num * a2.denInt := Int.mul_pos h1 hd2
      rw [ha] at hpos
      refine Classical.byContradiction (fun hle => ?_)
      have : a2.num * a1.denInt ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
      omega
    rw [repInv_denInt_pos a1 h1, repInv_denInt_pos a2 h2]
    unfold repInv; simp only [h1, h2, ↓reduceIte]; grind
  · by_cases h1' : a1.num < 0
    · have h2' : a2.num < 0 := by
        have hneg : a1.num * a2.denInt < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        rw [ha] at hneg
        refine Classical.byContradiction (fun hge => ?_)
        have : 0 ≤ a2.num * a1.denInt := Int.mul_nonneg (by omega) (Int.le_of_lt hd1)
        omega
      have h2not : ¬ a2.num > 0 := by omega
      rw [repInv_denInt_neg a1 h1', repInv_denInt_neg a2 h2']
      unfold repInv; simp only [h1, h1', h2not, h2', ↓reduceIte]; grind
    · have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · omega
      unfold repInv; simp only [h1z, h2z]; rfl

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mkQ (repAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (add_wd _ _ _ _ ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => mkQ (repNeg a))
    (fun _ _ ha => Quotient.sound (neg_wd _ _ ha))

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => mkQ (repMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mul_wd _ _ _ _ ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => mkQ (repInv a))
    (fun _ _ ha => Quotient.sound (inv_wd _ _ ha))

def sub (x y : Q) : Q := add x (neg y)
def div (x y : Q) : Q := mul x (inv y)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

theorem le_wd_one {a1 a2 b1 b2 : QRep} (ha : QEquiv a1 a2) (hb : QEquiv b1 b2)
    (h : repLe a1 b1) : repLe a2 b2 := by
  unfold repLe QEquiv at *
  have ha1 := a1.denInt_pos; have hb1 := b1.denInt_pos
  have ha2 := a2.denInt_pos; have hb2 := b2.denInt_pos
  have hpos : 0 < a1.denInt * b1.denInt := Int.mul_pos ha1 hb1
  have h1 : (a2.num * b2.denInt) * (a1.denInt * b1.denInt) ≤ (b2.num * a2.denInt) * (a1.denInt * b1.denInt) := by
    have lhs_eq : (a2.num * b2.denInt) * (a1.denInt * b1.denInt) =
        (a1.num * b1.denInt) * (a2.denInt * b2.denInt) := by grind
    have rhs_eq : (b2.num * a2.denInt) * (a1.denInt * b1.denInt) =
        (b1.num * a1.denInt) * (a2.denInt * b2.denInt) := by grind
    rw [lhs_eq, rhs_eq]
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos ha2 hb2))
  exact Int.le_of_mul_le_mul_right h1 hpos

def le : Q → Q → Prop :=
  Quotient.lift₂ repLe (fun _ _ _ _ ha hb =>
    propext ⟨le_wd_one ha hb, le_wd_one ha.symm hb.symm⟩)

def lt (x y : Q) : Prop := le x y ∧ x ≠ y

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

-- Basic order lemmas
theorem le_refl (x : Q) : x ≤ x :=
  Quotient.inductionOn x (fun _ => Int.le_refl _)

theorem le_trans {x y z : Q} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) h1 h2
  change repLe a b at h1; change repLe b c at h2; change repLe a c; unfold repLe at *
  have ha := a.denInt_pos; have hb := b.denInt_pos; have hc := c.denInt_pos
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have h3 : (a.num * c.denInt) * b.denInt ≤ (c.num * a.denInt) * b.denInt := by grind
  exact Int.le_of_mul_le_mul_right h3 hb

theorem le_antisymm {x y : Q} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  Quotient.inductionOn₂ x y (fun _ _ h1 h2 => Quotient.sound (Int.le_antisymm h1 h2)) h1 h2

theorem le_total (x y : Q) : x ≤ y ∨ y ≤ x :=
  Quotient.inductionOn₂ x y (fun _ _ => Int.le_total _ _)

theorem lt_iff_rep {a b : QRep} : mkQ a < mkQ b ↔ repLt a b := by
  constructor
  · intro ⟨hle, hne⟩
    change repLe a b at hle; unfold repLe repLt at *
    have hneq : a.num * b.denInt ≠ b.num * a.denInt := fun h => hne (Quotient.sound h)
    omega
  · intro hlt
    unfold repLt at hlt
    refine ⟨Int.le_of_lt hlt, fun heq => ?_⟩
    have hq : QEquiv a b := Quotient.exact heq
    unfold QEquiv at hq; omega

theorem le_of_lt {x y : Q} (h : x < y) : x ≤ y := h.1
theorem ne_of_lt {x y : Q} (h : x < y) : x ≠ y := h.2
theorem lt_irrefl (x : Q) : ¬ x < x := fun h => h.2 rfl

theorem lt_of_lt_of_le {x y z : Q} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

theorem lt_of_le_of_lt {x y z : Q} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_trans {x y z : Q} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 h2.1

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩
instance : Trans (· < · : Q → Q → Prop) (· ≤ ·) (· < ·) := ⟨lt_of_lt_of_le⟩
instance : Trans (· ≤ · : Q → Q → Prop) (· < ·) (· < ·) := ⟨lt_of_le_of_lt⟩
instance : Trans (· < · : Q → Q → Prop) (· < ·) (· < ·) := ⟨lt_trans⟩

theorem not_le_iff_lt {x y : Q} : ¬ x ≤ y ↔ y < x := by
  constructor
  · intro h
    rcases le_total x y with hxy | hyx
    · exact absurd hxy h
    · exact ⟨hyx, fun heq => h (heq ▸ le_refl x)⟩
  · intro ⟨hyx, hne⟩ hxy
    exact hne (le_antisymm hyx hxy)

theorem not_lt_iff_le {x y : Q} : ¬ x < y ↔ y ≤ x := by
  constructor
  · intro h
    rcases le_total y x with hyx | hxy
    · exact hyx
    · by_cases heq : x = y
      · rw [heq]; exact le_refl y
      · exact absurd ⟨hxy, heq⟩ h
  · intro hyx ⟨hxy, hne⟩
    exact hne (le_antisymm hxy hyx)

theorem lt_trichotomy (x y : Q) : x < y ∨ x = y ∨ y < x := by
  rcases le_total x y with hxy | hyx
  · by_cases h : x = y
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨hxy, h⟩
  · by_cases h : y = x
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨hyx, h⟩)

-- Ring & Field axioms
theorem add_comm (x y : Q) : x + y = y + x :=
  Quotient.inductionOn₂ x y (fun a b => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv; rw [repAdd_denInt, repAdd_denInt]; simp only [repAdd]; grind))

theorem add_assoc (x y z : Q) : (x + y) + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv
    have hab : (repAdd a b).denInt = a.denInt * b.denInt := repAdd_denInt a b
    have hbc : (repAdd b c).denInt = b.denInt * c.denInt := repAdd_denInt b c
    have habc1 : (repAdd (repAdd a b) c).denInt = (repAdd a b).denInt * c.denInt := repAdd_denInt _ _
    have habc2 : (repAdd a (repAdd b c)).denInt = a.denInt * (repAdd b c).denInt := repAdd_denInt _ _
    have hnum1 : (repAdd (repAdd a b) c).num = (repAdd a b).num * c.denInt + c.num * (repAdd a b).denInt := rfl
    have hnum2 : (repAdd a (repAdd b c)).num = a.num * (repAdd b c).denInt + (repAdd b c).num * a.denInt := rfl
    have hnumab : (repAdd a b).num = a.num * b.denInt + b.num * a.denInt := rfl
    have hnumbc : (repAdd b c).num = b.num * c.denInt + c.num * b.denInt := rfl
    rw [hnum1, hnum2, habc1, habc2, hab, hbc, hnumab, hnumbc]; grind))

theorem zero_add (x : Q) : 0 + x = x :=
  Quotient.inductionOn x (fun a => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv; rw [repAdd_denInt]; simp only [repAdd, QRep.denInt]; grind))

theorem add_zero (x : Q) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_left_neg (x : Q) : -x + x = 0 :=
  Quotient.inductionOn x (fun a => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv; rw [repAdd_denInt]; simp only [repAdd, repNeg, QRep.denInt]; grind))

theorem add_right_neg (x : Q) : x + -x = 0 := by rw [add_comm, add_left_neg]

theorem sub_self (x : Q) : x - x = 0 := add_right_neg x
theorem sub_eq_add_neg (x y : Q) : x - y = x + -y := rfl

theorem mul_comm (x y : Q) : x * y = y * x :=
  Quotient.inductionOn₂ x y (fun a b => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv; rw [repMul_denInt, repMul_denInt]; simp only [repMul]; grind))

theorem mul_assoc (x y z : Q) : (x * y) * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv
    rw [repMul_denInt, repMul_denInt, repMul_denInt, repMul_denInt]
    simp only [repMul]; grind))

theorem one_mul (x : Q) : 1 * x = x :=
  Quotient.inductionOn x (fun a => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv; rw [repMul_denInt]; simp only [repMul, QRep.denInt]; grind))

theorem mul_one (x : Q) : x * 1 = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : Q) : 0 * x = 0 :=
  Quotient.inductionOn x (fun a => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv; rw [repMul_denInt]; simp only [repMul, QRep.denInt]; grind))

theorem mul_zero (x : Q) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : Q) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z (fun a b c => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv
    have hbc : (repAdd b c).denInt = b.denInt * c.denInt := repAdd_denInt b c
    have hab : (repMul a b).denInt = a.denInt * b.denInt := repMul_denInt a b
    have hac : (repMul a c).denInt = a.denInt * c.denInt := repMul_denInt a c
    have hl : (repMul a (repAdd b c)).denInt = a.denInt * (repAdd b c).denInt := repMul_denInt _ _
    have hr : (repAdd (repMul a b) (repMul a c)).denInt = (repMul a b).denInt * (repMul a c).denInt := repAdd_denInt _ _
    have hnl : (repMul a (repAdd b c)).num = a.num * (repAdd b c).num := rfl
    have hnr : (repAdd (repMul a b) (repMul a c)).num =
        (repMul a b).num * (repMul a c).denInt + (repMul a c).num * (repMul a b).denInt := rfl
    have hnbc : (repAdd b c).num = b.num * c.denInt + c.num * b.denInt := rfl
    have hnab : (repMul a b).num = a.num * b.num := rfl
    have hnac : (repMul a c).num = a.num * c.num := rfl
    rw [hnl, hnr, hl, hr, hbc, hab, hac, hnbc, hnab, hnac]; grind))

theorem right_distrib (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_neg (x : Q) : -(-x) = x :=
  Quotient.inductionOn x (fun a => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv repNeg; simp only [QRep.denInt]; grind))

theorem neg_add (x y : Q) : -(x + y) = -x + -y :=
  Quotient.inductionOn₂ x y (fun a b => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv
    have h1 : (repNeg (repAdd a b)).denInt = a.denInt * b.denInt := repAdd_denInt a b
    have h2 : (repAdd (repNeg a) (repNeg b)).denInt = a.denInt * b.denInt := repAdd_denInt (repNeg a) (repNeg b)
    rw [h1, h2]; simp only [repNeg, repAdd, QRep.denInt]; grind))

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) :=
  Quotient.inductionOn₂ x y (fun a b => Quotient.sound (by
    change QEquiv _ _; unfold QEquiv
    have h1 : (repMul (repNeg a) b).denInt = a.denInt * b.denInt := repMul_denInt (repNeg a) b
    have h2 : (repNeg (repMul a b)).denInt = a.denInt * b.denInt := repMul_denInt a b
    rw [h1, h2]; simp only [repNeg, repMul, QRep.denInt]; grind))

theorem mul_neg (x y : Q) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem mul_inv_cancel {x : Q} (hx : x ≠ 0) : x * inv x = 1 := by
  refine Quotient.inductionOn x (fun a ha => Quotient.sound ?_) hx
  have hnum : a.num ≠ 0 := by
    intro hz; apply ha; apply Quotient.sound
    change QEquiv _ _; unfold QEquiv; simp only [hz, QRep.denInt]; grind
  change QEquiv _ _; unfold QEquiv
  rw [repMul_denInt]
  by_cases hp : a.num > 0
  · rw [repInv_denInt_pos a hp]; unfold repMul repInv; simp only [hp, ↓reduceIte, QRep.denInt]; grind
  · have hn : a.num < 0 := by omega
    rw [repInv_denInt_neg a hn]; unfold repMul repInv; simp only [hp, hn, ↓reduceIte, QRep.denInt]; grind

theorem inv_mul_cancel {x : Q} (hx : x ≠ 0) : inv x * x = 1 := by rw [mul_comm, mul_inv_cancel hx]

-- Order-algebra compatibility
theorem add_le_add_right {x y : Q} (h : x ≤ y) (z : Q) : x + z ≤ y + z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h => ?_) h
  change repLe a b at h; change repLe (repAdd a c) (repAdd b c)
  unfold repLe at *; rw [repAdd_denInt, repAdd_denInt]; simp only [repAdd]
  have hc := c.denInt_pos
  have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hc hc))
  grind

theorem add_le_add_left {x y : Q} (h : x ≤ y) (z : Q) : z + x ≤ z + y := by
  rw [add_comm z x, add_comm z y]; exact add_le_add_right h z

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {x y : Q} (h : x < y) (z : Q) : x + z < y + z := by
  refine ⟨add_le_add_right h.1 z, fun heq => h.2 ?_⟩
  have := congrArg (fun t => t + -z) heq
  simp only [add_assoc, add_right_neg, add_zero] at this
  exact this

theorem add_lt_add_left {x y : Q} (h : x < y) (z : Q) : z + x < z + y := by
  rw [add_comm z x, add_comm z y]; exact add_lt_add_right h z

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_le_neg {x y : Q} (h : x ≤ y) : -y ≤ -x := by
  have := add_le_add_right (add_le_add_left h (-x)) (-y)
  rw [add_left_neg, zero_add, add_assoc, add_right_neg, add_zero] at this
  exact this

theorem neg_lt_neg {x y : Q} (h : x < y) : -y < -x := by
  refine ⟨neg_le_neg h.1, fun heq => h.2 ?_⟩
  have := congrArg Neg.neg heq
  rw [neg_neg, neg_neg] at this; exact this.symm

theorem mul_le_mul_of_nonneg_right {x y z : Q} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h hz => ?_) h hz
  change repLe a b at h; change repLe ⟨0, 0⟩ c at hz; change repLe (repMul a c) (repMul b c)
  unfold repLe at *; rw [repMul_denInt, repMul_denInt]; simp only [repMul]
  have hc : 0 ≤ c.num := by
    simp only [QRep.denInt] at hz
    have h0 : (0 : Int) * Int.ofNat (c.den + 1) = 0 := Int.zero_mul _
    have h1 : c.num * Int.ofNat (0 + 1) = c.num := Int.mul_one _
    rw [h0, h1] at hz; exact hz
  have hcd := c.denInt_pos
  have hnonneg : 0 ≤ c.num * c.denInt := Int.mul_nonneg hc (Int.le_of_lt hcd)
  have hmul := Int.mul_le_mul_of_nonneg_right h hnonneg
  grind

theorem mul_le_mul_of_nonneg_left {x y z : Q} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  rw [mul_comm z x, mul_comm z y]; exact mul_le_mul_of_nonneg_right h hz

theorem mul_lt_mul_of_pos_right {x y z : Q} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  refine ⟨mul_le_mul_of_nonneg_right h.1 hz.1, fun heq => h.2 ?_⟩
  have := congrArg (fun t => t * inv z) heq
  simp only [mul_assoc, mul_inv_cancel hz.2.symm, mul_one] at this
  exact this

theorem mul_lt_mul_of_pos_left {x y z : Q} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  rw [mul_comm z x, mul_comm z y]; exact mul_lt_mul_of_pos_right h hz

theorem mul_pos {x y : Q} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  have := mul_lt_mul_of_pos_right hx hy; rwa [zero_mul] at this

theorem mul_nonneg {x y : Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  have := mul_le_mul_of_nonneg_right hx hy; rwa [zero_mul] at this

theorem zero_lt_one : (0 : Q) < 1 := lt_iff_rep.mpr (by unfold repLt QRep.denInt; decide)
theorem zero_lt_two : (0 : Q) < 2 := lt_iff_rep.mpr (by unfold repLt QRep.denInt; decide)

theorem inv_pos {x : Q} (hx : 0 < x) : 0 < inv x := by
  rcases lt_trichotomy 0 (inv x) with h | h | h
  · exact h
  · exfalso
    have h1 := mul_inv_cancel hx.2.symm
    rw [← h, mul_zero] at h1
    exact zero_lt_one.2 h1
  · exfalso
    have hneg : 0 < -inv x := by
      have := neg_lt_neg h
      have h0 : -(0 : Q) = 0 := by rw [← zero_add (-0), add_right_neg]
      rwa [h0] at this
    have hmul : 0 < x * (-inv x) := mul_pos hx hneg
    rw [mul_neg, mul_inv_cancel hx.2.symm] at hmul
    have hbad := add_lt_add hmul zero_lt_one
    rw [add_left_neg, zero_add] at hbad
    exact lt_irrefl 0 hbad

def half (x : Q) : Q := x * inv 2

theorem half_add_half (x : Q) : half x + half x = x := by
  unfold half
  rw [← left_distrib]
  have h2 : inv (2 : Q) + inv 2 = 1 := by
    have hne : (2 : Q) ≠ 0 := zero_lt_two.2.symm
    have h11 : (1 : Q) + 1 = 2 := Quotient.sound (by
      change QEquiv _ _; unfold QEquiv repAdd QRep.denInt; decide)
    calc inv (2 : Q) + inv 2 = (1 + 1) * inv 2 := by rw [right_distrib, one_mul]
      _ = 2 * inv 2 := by rw [h11]
      _ = 1 := mul_inv_cancel hne
  rw [h2, mul_one]

theorem dense {x y : Q} (h : x < y) : ∃ z : Q, x < z ∧ z < y := by
  refine ⟨half (x + y), ?_, ?_⟩
  · have hpos : (0 : Q) < inv 2 := inv_pos zero_lt_two
    have h1 : x + x < x + y := add_lt_add_left h x
    have h2 : (x + x) * inv 2 < (x + y) * inv 2 := mul_lt_mul_of_pos_right h1 hpos
    rw [right_distrib] at h2
    change half x + half x < half (x + y) at h2
    rwa [half_add_half] at h2
  · have hpos : (0 : Q) < inv 2 := inv_pos zero_lt_two
    have h1 : x + y < y + y := add_lt_add_right h y
    have h2 : (x + y) * inv 2 < (y + y) * inv 2 := mul_lt_mul_of_pos_right h1 hpos
    rw [right_distrib y y (inv 2)] at h2
    change half (x + y) < half y + half y at h2
    rwa [half_add_half] at h2

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n :=
  Quotient.sound (by change QEquiv _ _; unfold QEquiv repAdd QRep.denInt; simp)

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n :=
  Quotient.sound (by change QEquiv _ _; unfold QEquiv repMul QRep.denInt; simp)

theorem ofNat_lt_ofNat {m n : Nat} : ofNat m < ofNat n ↔ m < n := by
  change mkQ ⟨Int.ofNat m, 0⟩ < mkQ ⟨Int.ofNat n, 0⟩ ↔ m < n
  rw [lt_iff_rep]; unfold repLt QRep.denInt; simp

theorem ofNat_le_ofNat {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  change repLe ⟨Int.ofNat m, 0⟩ ⟨Int.ofNat n, 0⟩ ↔ m ≤ n
  unfold repLe QRep.denInt; simp

theorem archimedean (x : Q) : ∃ n : Nat, x < ofNat n := by
  refine Quotient.inductionOn x (fun a => ?_)
  refine ⟨a.num.natAbs + 1, ?_⟩
  change mkQ a < mkQ ⟨Int.ofNat (a.num.natAbs + 1), 0⟩
  rw [lt_iff_rep]; unfold repLt QRep.denInt
  simp only [Nat.zero_add, Int.ofNat_eq_natCast, Int.cast_ofNat_Int]
  have hd : (1 : Int) ≤ ↑(a.den + 1) := by omega
  have h1 : a.num < ↑(a.num.natAbs + 1) := by omega
  have h2 : (↑(a.num.natAbs + 1) : Int) * 1 ≤ ↑(a.num.natAbs + 1) * ↑(a.den + 1) :=
    Int.mul_le_mul_of_nonneg_left hd (by omega)
  omega

def pow (x : Q) : Nat → Q
  | 0 => 1
  | n + 1 => pow x n * x

theorem pow_zero (x : Q) : pow x 0 = 1 := rfl
theorem pow_succ (x : Q) (n : Nat) : pow x (n + 1) = pow x n * x := rfl
theorem pow_one (x : Q) : pow x 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : Q) (m n : Nat) : pow x (m + n) = pow x m * pow x n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (x : Q) (m n : Nat) : pow x (m * n) = pow (pow x m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem mul_pow (x y : Q) (n : Nat) : pow (x * y) n = pow x n * pow y n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    calc (pow x n * pow y n) * (x * y)
        = (pow x n * x) * (pow y n * y) := by
            rw [mul_assoc, ← mul_assoc (pow y n), mul_comm (pow y n) x, mul_assoc, ← mul_assoc]

theorem pow_pos {x : Q} (hx : 0 < x) (n : Nat) : 0 < pow x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih hx

theorem pow_nonneg {x : Q} (hx : 0 ≤ x) (n : Nat) : 0 ≤ pow x n := by
  induction n with
  | zero => exact zero_lt_one.1
  | succ n ih => exact mul_nonneg ih hx

theorem pow_le_pow_left {x y : Q} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : pow x n ≤ pow y n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx) (mul_le_mul_of_nonneg_left hxy (pow_nonneg hy n))

theorem pow_lt_pow_left {x y : Q} (hx : 0 ≤ x) (hxy : x < y) {n : Nat} (hn : 0 < n) :
    pow x n < pow y n := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero => rw [pow_one, pow_one]; exact hxy
    | succ m ih =>
      have hy : 0 < y := lt_of_le_of_lt hx hxy
      have h1 : pow x (m + 1) * x ≤ pow y (m + 1) * x :=
        mul_le_mul_of_nonneg_right ih.1 hx
      have h2 : pow y (m + 1) * x < pow y (m + 1) * y :=
        mul_lt_mul_of_pos_left hxy (pow_pos hy (m + 1))
      exact lt_of_le_of_lt h1 h2

theorem pow_lt_pow_right_of_lt_one {x : Q} (hx0 : 0 < x) (hx1 : x < 1) {m n : Nat} (h : m < n) :
    pow x n < pow x m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  clear h
  rw [pow_add]
  have hk : pow x (k + 1) < 1 := by
    induction k with
    | zero => rw [pow_one]; exact hx1
    | succ k ih =>
      rw [pow_succ]
      calc pow x (k + 1) * x < 1 * x := mul_lt_mul_of_pos_right ih hx0
        _ = x := one_mul x
        _ < 1 := hx1
  calc pow x m * pow x (k + 1) < pow x m * 1 := mul_lt_mul_of_pos_left hk (pow_pos hx0 m)
    _ = pow x m := mul_one _

theorem pow_le_pow_right_of_ge_one {x : Q} (hx1 : 1 ≤ x) {m n : Nat} (h : m ≤ n) :
    pow x m ≤ pow x n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  clear h
  rw [pow_add]
  have hk : 1 ≤ pow x k := by
    induction k with
    | zero => exact le_refl 1
    | succ k ih =>
      rw [pow_succ]
      calc (1 : Q) = 1 * 1 := (one_mul 1).symm
        _ ≤ pow x k * 1 := mul_le_mul_of_nonneg_right ih zero_lt_one.1
        _ ≤ pow x k * x := mul_le_mul_of_nonneg_left hx1 (le_trans zero_lt_one.1 ih)
  calc pow x m = pow x m * 1 := (mul_one _).symm
    _ ≤ pow x m * pow x k := mul_le_mul_of_nonneg_left hk (pow_nonneg (le_trans zero_lt_one.1 hx1) m)

theorem pow_lt_one_small {r : Q} (hr0 : 0 < r) (hr1 : r < 1) (eps : Q) (heps : 0 < eps) :
    ∃ n : Nat, pow r n < eps := by
  have hd : 0 < inv r - 1 := by
    have h1 : 1 < inv r := by
      have := mul_lt_mul_of_pos_right hr1 (inv_pos hr0)
      rw [mul_inv_cancel hr0.2.symm, one_mul] at this
      exact this
    have := add_lt_add_right h1 (-1)
    rwa [add_right_neg] at this
  obtain ⟨n, hn⟩ := archimedean (inv eps * inv (inv r - 1))
  refine ⟨n + 1, ?_⟩
  have hbern : ∀ k : Nat, 1 + ofNat k * (inv r - 1) ≤ pow (inv r) k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]; change 1 + 0 * (inv r - 1) ≤ 1; rw [zero_mul, add_zero]; exact le_refl 1
    | succ k ih =>
      rw [pow_succ]
      have hinvr : inv r = 1 + (inv r - 1) := by
        rw [sub_eq_add_neg, add_comm (inv r), ← add_assoc, add_right_neg, zero_add]
      have h1 := mul_le_mul_of_nonneg_right ih (inv_pos hr0).1
      have h2 : (1 + ofNat k * (inv r - 1)) * inv r =
          1 + ofNat (k + 1) * (inv r - 1) + ofNat k * ((inv r - 1) * (inv r - 1)) := by
        have hstep : (1 + ofNat k * (inv r - 1)) * inv r =
            (1 + ofNat k * (inv r - 1)) * (1 + (inv r - 1)) := by rw [← hinvr]
        rw [hstep, left_distrib, right_distrib, one_mul, mul_one, right_distrib, ofNat_add]
        have h1d : ofNat 1 = (1 : Q) := rfl
        rw [h1d, one_mul]
        rw [add_assoc, ← add_assoc (ofNat k * (inv r - 1)) (inv r - 1), mul_assoc, ← add_assoc]
        rw [right_distrib, one_mul]
      have hsq : 0 ≤ ofNat k * ((inv r - 1) * (inv r - 1)) :=
        mul_nonneg (ofNat_le_ofNat.mpr (Nat.zero_le k)) (mul_nonneg hd.1 hd.1)
      have h3 : 1 + ofNat (k + 1) * (inv r - 1) ≤ (1 + ofNat k * (inv r - 1)) * inv r := by
        rw [h2]
        have := add_le_add_left hsq (1 + ofNat (k + 1) * (inv r - 1))
        rwa [add_zero] at this
      exact le_trans h3 h1
  have hgt : inv eps < pow (inv r) (n + 1) := by
    have h1 : inv eps < ofNat n * (inv r - 1) := by
      have := mul_lt_mul_of_pos_right hn hd
      rwa [mul_assoc, inv_mul_cancel hd.2.symm, mul_one] at this
    have h2 : ofNat n * (inv r - 1) < 1 + ofNat (n + 1) * (inv r - 1) := by
      have hle : ofNat n * (inv r - 1) ≤ ofNat (n + 1) * (inv r - 1) :=
        mul_le_mul_of_nonneg_right (ofNat_le_ofNat.mpr (Nat.le_succ n)) hd.1
      have hlt := add_lt_add_right zero_lt_one (ofNat (n + 1) * (inv r - 1))
      rw [zero_add] at hlt
      exact lt_of_le_of_lt hle hlt
    exact lt_of_lt_of_le (lt_trans h1 h2) (hbern (n + 1))
  have hprod : pow r (n + 1) * pow (inv r) (n + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel hr0.2.symm]
    clear hgt hbern hn hd
    induction (n + 1) with
    | zero => rfl
    | succ k ih => rw [pow_succ, ih, mul_one]
  have hmul := mul_lt_mul_of_pos_left hgt (pow_pos hr0 (n + 1))
  rw [hprod] at hmul
  have hfin := mul_lt_mul_of_pos_right hmul heps
  rw [mul_assoc, inv_mul_cancel heps.2.symm, mul_one, one_mul] at hfin
  exact hfin

theorem exists_gt_one_pow_lt (M : Q) (hM : 1 < M) (b : Nat) :
    ∃ u : Q, 1 < u ∧ pow u b < M := by
  induction b generalizing M with
  | zero => exact ⟨2, lt_iff_rep.mpr (by unfold repLt QRep.denInt; decide), by rw [pow_zero]; exact hM⟩
  | succ b ih =>
    obtain ⟨M1, h1M1, hM1M⟩ := dense hM
    obtain ⟨u1, h1u1, hu1⟩ := ih M1 h1M1
    have hM1pos : 0 < M1 := lt_trans zero_lt_one h1M1
    have hqgt : 1 < M * inv M1 := by
      have := mul_lt_mul_of_pos_right hM1M (inv_pos hM1pos)
      rwa [mul_inv_cancel hM1pos.2.symm] at this
    rcases le_total u1 (M * inv M1) with hle | hle
    · refine ⟨u1, h1u1, ?_⟩
      rw [pow_succ]
      have h1 : pow u1 b * u1 < M1 * u1 := mul_lt_mul_of_pos_right hu1 (lt_trans zero_lt_one h1u1)
      have h2 : M1 * u1 ≤ M1 * (M * inv M1) := mul_le_mul_of_nonneg_left hle hM1pos.1
      have h3 : M1 * (M * inv M1) = M := by
        rw [mul_comm M (inv M1), ← mul_assoc, mul_inv_cancel hM1pos.2.symm, one_mul]
      rw [h3] at h2
      exact lt_of_lt_of_le h1 h2
    · refine ⟨M * inv M1, hqgt, ?_⟩
      rw [pow_succ]
      have hpos : 0 < M * inv M1 := lt_trans zero_lt_one hqgt
      have hpow : pow (M * inv M1) b ≤ pow u1 b := pow_le_pow_left hpos.1 hle b
      have h1 : pow (M * inv M1) b < M1 := lt_of_le_of_lt hpow hu1
      have h2 : pow (M * inv M1) b * (M * inv M1) < M1 * (M * inv M1) :=
        mul_lt_mul_of_pos_right h1 hpos
      have h3 : M1 * (M * inv M1) = M := by
        rw [mul_comm M (inv M1), ← mul_assoc, mul_inv_cancel hM1pos.2.symm, one_mul]
      rwa [h3] at h2

end Q

/-! ## Section 2: Complete Ordered Field `Real` (Dedekind Cuts) & `rpow` -/

structure Real where
  L : Q → Prop
  nonempty : ∃ q, L q
  bdd_above : ∃ u, ¬ L u
  down : ∀ p q, p < q → L q → L p
  no_max : ∀ p, L p → ∃ q, p < q ∧ L q

namespace Real

theorem ext {x y : Real} (h : ∀ q, x.L q ↔ y.L q) : x = y := by
  cases x; cases y
  simp only [mk.injEq]
  exact funext (fun q => propext (h q))

theorem not_mem_of_le {x : Real} {p q : Q} (h : p ≤ q) (hp : ¬ x.L p) : ¬ x.L q := by
  intro hq
  rcases Q.lt_trichotomy p q with hlt | heq | hgt
  · exact hp (x.down p q hlt hq)
  · exact hp (heq ▸ hq)
  · exact (Q.not_le_iff_lt.mpr hgt) h

theorem lt_of_mem_of_not_mem {x : Real} {p q : Q} (hp : x.L p) (hq : ¬ x.L q) : p < q := by
  refine Q.not_le_iff_lt.mp (fun hqp => hq ?_)
  rcases Q.lt_trichotomy q p with hlt | heq | hgt
  · exact x.down q p hlt hp
  · exact heq ▸ hp
  · exact absurd hqp (Q.not_le_iff_lt.mpr hgt)

def le (x y : Real) : Prop := ∀ q, x.L q → y.L q
def lt (x y : Real) : Prop := le x y ∧ x ≠ y

instance : LE Real := ⟨le⟩
instance : LT Real := ⟨lt⟩

theorem le_refl (x : Real) : x ≤ x := fun _ h => h
theorem le_trans {x y z : Real} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := fun q hq => h2 q (h1 q hq)
theorem le_antisymm {x y : Real} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := ext (fun q => ⟨h1 q, h2 q⟩)

theorem le_total (x y : Real) : x ≤ y ∨ y ≤ x := by
  by_cases h : ∀ q, x.L q → y.L q
  · exact Or.inl h
  · right
    intro q hq
    refine Classical.byContradiction (fun hnx => ?_)
    apply h
    intro r hr
    have hrq : r < q := lt_of_mem_of_not_mem hr hnx
    exact y.down r q hrq hq

theorem lt_iff_exists {x y : Real} : x < y ↔ ∃ q, y.L q ∧ ¬ x.L q := by
  constructor
  · intro ⟨hle, hne⟩
    refine Classical.byContradiction (fun hno => ?_)
    apply hne
    apply ext
    intro q
    refine ⟨hle q, fun hy => Classical.byContradiction (fun hnx => hno ⟨q, hy, hnx⟩)⟩
  · intro ⟨q, hy, hnx⟩
    refine ⟨fun r hr => y.down r q (lt_of_mem_of_not_mem hr hnx) hy, fun heq => hnx (heq ▸ hy)⟩

theorem le_of_lt {x y : Real} (h : x < y) : x ≤ y := h.1
theorem ne_of_lt {x y : Real} (h : x < y) : x ≠ y := h.2
theorem lt_irrefl (x : Real) : ¬ x < x := fun h => h.2 rfl
theorem lt_of_lt_of_le {x y z : Real} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩
theorem lt_of_le_of_lt {x y z : Real} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩
theorem lt_trans {x y z : Real} (h1 : x < y) (h2 : y < z) : x < z := lt_of_lt_of_le h1 h2.1

instance : Trans (· ≤ · : Real → Real → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩
instance : Trans (· < · : Real → Real → Prop) (· ≤ ·) (· < ·) := ⟨lt_of_lt_of_le⟩
instance : Trans (· ≤ · : Real → Real → Prop) (· < ·) (· < ·) := ⟨lt_of_le_of_lt⟩
instance : Trans (· < · : Real → Real → Prop) (· < ·) (· < ·) := ⟨lt_trans⟩

theorem not_le_iff_lt {x y : Real} : ¬ x ≤ y ↔ y < x := by
  constructor
  · intro h
    rcases le_total x y with hxy | hyx
    · exact absurd hxy h
    · exact ⟨hyx, fun heq => h (heq ▸ le_refl x)⟩
  · intro ⟨hyx, hne⟩ hxy
    exact hne (le_antisymm hyx hxy)

theorem not_lt_iff_le {x y : Real} : ¬ x < y ↔ y ≤ x := by
  constructor
  · intro h
    rcases le_total y x with hyx | hxy
    · exact hyx
    · by_cases heq : x = y
      · rw [heq]; exact le_refl y
      · exact absurd ⟨hxy, heq⟩ h
  · intro hyx ⟨hxy, hne⟩
    exact hne (le_antisymm hxy hyx)

theorem lt_trichotomy (x y : Real) : x < y ∨ x = y ∨ y < x := by
  rcases le_total x y with hxy | hyx
  · by_cases h : x = y
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨hxy, h⟩
  · by_cases h : y = x
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr ⟨hyx, h⟩)

def ofQ (r : Q) : Real where
  L := fun q => q < r
  nonempty := ⟨r - 1, by
    have := Q.add_lt_add_left (Q.neg_lt_neg Q.zero_lt_one) r
    have h0 : r + -(0 : Q) = r := by
      have : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
      rw [this, Q.add_zero]
    rwa [h0] at this⟩
  bdd_above := ⟨r, Q.lt_irrefl r⟩
  down := fun _ _ hpq hqr => Q.lt_trans hpq hqr
  no_max := fun _ hpr => Q.dense hpr

def ofNat (n : Nat) : Real := ofQ (Q.ofNat n)
instance : Zero Real := ⟨ofQ 0⟩
instance : One Real := ⟨ofQ 1⟩
instance (n : Nat) : OfNat Real n := ⟨ofNat n⟩

theorem ofQ_le_iff {r s : Q} : ofQ r ≤ ofQ s ↔ r ≤ s := by
  constructor
  · intro h
    refine Q.not_lt_iff_le.mp (fun hsr => ?_)
    exact Q.lt_irrefl s (h s hsr)
  · intro h q hqr
    exact Q.lt_of_lt_of_le hqr h

theorem ofQ_lt_iff {r s : Q} : ofQ r < ofQ s ↔ r < s := by
  constructor
  · intro h
    obtain ⟨q, hqs, hnr⟩ := lt_iff_exists.mp h
    exact Q.lt_of_le_of_lt (Q.not_lt_iff_le.mp hnr) hqs
  · intro h
    exact lt_iff_exists.mpr ⟨r, h, Q.lt_irrefl r⟩

theorem ofQ_mem_iff {x : Real} {q : Q} : x.L q ↔ ofQ q < x := by
  constructor
  · intro hq
    exact lt_iff_exists.mpr ⟨q, hq, Q.lt_irrefl q⟩
  · intro hlt
    obtain ⟨r, hrx, hnr⟩ := lt_iff_exists.mp hlt
    have hqr : q ≤ r := Q.not_lt_iff_le.mp hnr
    rcases Q.lt_trichotomy q r with h | h | h
    · exact x.down q r h hrx
    · exact h ▸ hrx
    · exact absurd hqr (Q.not_le_iff_lt.mpr h)

theorem exists_rat_between {x y : Real} (h : x < y) : ∃ q : Q, x < ofQ q ∧ ofQ q < y := by
  obtain ⟨p, hpy, hnpx⟩ := lt_iff_exists.mp h
  obtain ⟨q, hpq, hqy⟩ := y.no_max p hpy
  refine ⟨q, ?_, ofQ_mem_iff.mp hqy⟩
  exact lt_iff_exists.mpr ⟨p, hpq, hnpx⟩

-- Supremum (Least Upper Bound Property)
def sup (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ M, ∀ x, S x → x ≤ M) : Real where
  L := fun q => ∃ x, S x ∧ x.L q
  nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨q, hq⟩ := x.nonempty
    exact ⟨q, x, hx, hq⟩
  bdd_above := by
    obtain ⟨M, hM⟩ := hbdd
    obtain ⟨u, hu⟩ := M.bdd_above
    exact ⟨u, fun ⟨x, hx, hxu⟩ => hu (hM x hx u hxu)⟩
  down := fun p q hpq ⟨x, hx, hxq⟩ => ⟨x, hx, x.down p q hpq hxq⟩
  no_max := fun p ⟨x, hx, hxp⟩ => by
    obtain ⟨q, hpq, hxq⟩ := x.no_max p hxp
    exact ⟨q, hpq, x, hx, hxq⟩

theorem le_sup {S : Real → Prop} {hne} {hbdd} {x : Real} (hx : S x) :
    x ≤ sup S hne hbdd := fun _ hq => ⟨x, hx, hq⟩

theorem sup_le {S : Real → Prop} {hne} {hbdd} {M : Real} (hM : ∀ x, S x → x ≤ M) :
    sup S hne hbdd ≤ M := fun q ⟨x, hx, hxq⟩ => hM x hx q hxq

-- Addition
def add (x y : Real) : Real where
  L := fun q => ∃ a b, x.L a ∧ y.L b ∧ q = a + b
  nonempty := by
    obtain ⟨a, ha⟩ := x.nonempty; obtain ⟨b, hb⟩ := y.nonempty
    exact ⟨a + b, a, b, ha, hb, rfl⟩
  bdd_above := by
    obtain ⟨u, hu⟩ := x.bdd_above; obtain ⟨v, hv⟩ := y.bdd_above
    refine ⟨u + v, fun ⟨a, b, ha, hb, heq⟩ => ?_⟩
    have hau : a < u := lt_of_mem_of_not_mem ha hu
    have hbv : b < v := lt_of_mem_of_not_mem hb hv
    have hlt : a + b < u + v := Q.add_lt_add hau hbv
    rw [← heq] at hlt
    exact Q.lt_irrefl _ hlt
  down := fun p q hpq ⟨a, b, ha, hb, heq⟩ => by
    refine ⟨p - b, b, ?_, hb, ?_⟩
    · have h1 : p - b < q - b := Q.add_lt_add_right hpq (-b)
      rw [heq] at h1
      have h2 : a + b - b = a := by
        show a + b + -b = a; rw [Q.add_assoc, Q.add_right_neg, Q.add_zero]
      rw [h2] at h1
      exact x.down (p - b) a h1 ha
    · show p = p + -b + b; rw [Q.add_assoc, Q.add_left_neg, Q.add_zero]
  no_max := fun p ⟨a, b, ha, hb, heq⟩ => by
    obtain ⟨a', haa', ha'⟩ := x.no_max a ha
    exact ⟨a' + b, heq ▸ Q.add_lt_add_right haa' b, a', b, ha', hb, rfl⟩

-- Negation
def neg (x : Real) : Real where
  L := fun q => ∃ r, q < r ∧ ¬ x.L (-r)
  nonempty := by
    obtain ⟨u, hu⟩ := x.bdd_above
    refine ⟨-u - 1, -u, ?_, ?_⟩
    · have := Q.add_lt_add_left (Q.neg_lt_neg Q.zero_lt_one) (-u)
      have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
      rwa [h0, Q.add_zero] at this
    · rwa [Q.neg_neg]
  bdd_above := by
    obtain ⟨a, ha⟩ := x.nonempty
    refine ⟨-a, fun ⟨r, hlt, hnr⟩ => ?_⟩
    have h1 : -r < a := by
      have := Q.neg_lt_neg hlt; rwa [Q.neg_neg] at this
    exact hnr (x.down (-r) a h1 ha)
  down := fun p q hpq ⟨r, hqr, hnr⟩ => ⟨r, Q.lt_trans hpq hqr, hnr⟩
  no_max := fun p ⟨r, hpr, hnr⟩ => by
    obtain ⟨s, hps, hsr⟩ := Q.dense hpr
    exact ⟨s, hps, r, hsr, hnr⟩

def sub (x y : Real) : Real := add x (neg y)

instance : Add Real := ⟨add⟩
instance : Neg Real := ⟨neg⟩
instance : Sub Real := ⟨sub⟩

theorem add_comm (x y : Real) : x + y = y + x :=
  ext (fun q => ⟨fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, by rw [h, Q.add_comm]⟩,
                 fun ⟨a, b, ha, hb, h⟩ => ⟨b, a, hb, ha, by rw [h, Q.add_comm]⟩⟩)

theorem add_assoc (x y z : Real) : (x + y) + z = x + (y + z) :=
  ext (fun q => by
    constructor
    · intro ⟨ab, c, ⟨a, b, ha, hb, hab⟩, hc, hq⟩
      exact ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, by rw [hq, hab, Q.add_assoc]⟩
    · intro ⟨a, bc, ha, ⟨b, c, hb, hc, hbc⟩, hq⟩
      exact ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, by rw [hq, hbc, Q.add_assoc]⟩)

theorem ofQ_add (r s : Q) : ofQ (r + s) = ofQ r + ofQ s :=
  ext (fun q => by
    constructor
    · intro hq
      have hdiff : 0 < (r + s) - q := by
        have := Q.add_lt_add_right hq (-q); rwa [Q.add_right_neg] at this
      let eps := Q.half ((r + s) - q)
      have heps : 0 < eps := Q.mul_pos hdiff (Q.inv_pos Q.zero_lt_two)
      have h2eps : eps + eps = (r + s) - q := Q.half_add_half _
      refine ⟨r - eps, s - eps, ?_, ?_, ?_⟩
      · have := Q.add_lt_add_left (Q.neg_lt_neg heps) r
        have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
        rwa [h0, Q.add_zero] at this
      · have := Q.add_lt_add_left (Q.neg_lt_neg heps) s
        have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
        rwa [h0, Q.add_zero] at this
      · show q = (r + -eps) + (s + -eps)
        have hsum : (r + -eps) + (s + -eps) = (r + s) + -(eps + eps) := by
          rw [Q.neg_add, Q.add_assoc, ← Q.add_assoc (-eps) s, Q.add_comm (-eps) s, Q.add_assoc, ← Q.add_assoc]
        rw [hsum, h2eps]
        show q = (r + s) + -((r + s) + -q)
        rw [Q.neg_add, Q.neg_neg, ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
    · intro ⟨a, b, ha, hb, hq⟩
      rw [hq]; exact Q.add_lt_add ha hb)

theorem zero_add (x : Real) : 0 + x = x :=
  ext (fun q => by
    constructor
    · intro ⟨a, b, ha, hb, hq⟩
      have h1 : a + b < 0 + b := Q.add_lt_add_right ha b
      rw [Q.zero_add] at h1
      exact x.down q b (hq ▸ h1) hb
    · intro hq
      obtain ⟨r, hqr, hrx⟩ := x.no_max q hq
      refine ⟨q - r, r, ?_, hrx, ?_⟩
      · have := Q.add_lt_add_right hqr (-r); rwa [Q.add_right_neg] at this
      · show q = q + -r + r; rw [Q.add_assoc, Q.add_left_neg, Q.add_zero])

theorem add_zero (x : Real) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_right_neg (x : Real) : x + -x = 0 :=
  ext (fun q => by
    constructor
    · intro ⟨a, b, ha, ⟨r, hbr, hnr⟩, hq⟩
      have har : a < -r := lt_of_mem_of_not_mem ha hnr
      have hsum : a + b < -r + r := Q.add_lt_add har hbr
      rw [Q.add_left_neg] at hsum
      exact hq ▸ hsum
    · intro hq
      -- q < 0, so eps = -q > 0. By Archimedean, find a in x.L with a + eps/2 not in x.L
      have hnegq : 0 < -q := by
        have hq' : q < (0 : Q) := hq
        have := Q.neg_lt_neg hq'
        have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
        rwa [h0] at this
      have heps : 0 < Q.half (-q) := Q.mul_pos hnegq (Q.inv_pos Q.zero_lt_two)
      -- Use well-ordering on Nat to find step crossing the cut
      obtain ⟨a0, ha0⟩ := x.nonempty
      obtain ⟨u0, hu0⟩ := x.bdd_above
      have hstep : ∃ a : Q, x.L a ∧ ¬ x.L (a + Q.half (-q)) := by
        refine Classical.byContradiction (fun hno => ?_)
        have hall : ∀ n : Nat, x.L (a0 + Q.ofNat n * Q.half (-q)) := by
          intro n
          induction n with
          | zero =>
            have : a0 + Q.ofNat 0 * Q.half (-q) = a0 := by
              change a0 + 0 * Q.half (-q) = a0; rw [Q.zero_mul, Q.add_zero]
            rwa [this]
          | succ n ih =>
            refine Classical.byContradiction (fun hnot => hno ⟨a0 + Q.ofNat n * Q.half (-q), ih, ?_⟩)
            have heq : a0 + Q.ofNat (n + 1) * Q.half (-q) =
                a0 + Q.ofNat n * Q.half (-q) + Q.half (-q) := by
              rw [Q.ofNat_add, Q.right_distrib]
              have h1 : Q.ofNat 1 = (1 : Q) := rfl
              rw [h1, Q.one_mul, Q.add_assoc]
            rwa [← heq]
        obtain ⟨N, hN⟩ := Q.archimedean ((u0 - a0) * Q.inv (Q.half (-q)))
        have h1 : u0 - a0 < Q.ofNat N * Q.half (-q) := by
          have := Q.mul_lt_mul_of_pos_right hN heps
          rwa [Q.mul_assoc, Q.inv_mul_cancel heps.2.symm, Q.mul_one] at this
        have h2 : u0 < a0 + Q.ofNat N * Q.half (-q) := by
          have := Q.add_lt_add_left h1 a0
          have hsub : a0 + (u0 - a0) = u0 := by
            show a0 + (u0 + -a0) = u0; rw [Q.add_comm u0 (-a0), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
          rwa [hsub] at this
        exact hu0 (x.down u0 _ h2 (hall N))
      obtain ⟨a, ha, hna⟩ := hstep
      refine ⟨a, q - a, ha, ⟨-(a + Q.half (-q)), ?_, ?_⟩, ?_⟩
      · have h2 : Q.half (-q) + Q.half (-q) = -q := Q.half_add_half (-q)
        have h1 : q - a = -(a + Q.half (-q) + Q.half (-q)) := by
          rw [Q.add_assoc, h2, Q.neg_add, Q.neg_neg, Q.add_comm]
          rfl
        rw [h1]
        apply Q.neg_lt_neg
        have := Q.add_lt_add_left heps (a + Q.half (-q))
        rwa [Q.add_zero] at this
      · rwa [Q.neg_neg]
      · show q = a + (q + -a); rw [Q.add_comm q (-a), ← Q.add_assoc, Q.add_right_neg, Q.zero_add])

theorem add_left_neg (x : Real) : -x + x = 0 := by rw [add_comm, add_right_neg]
theorem sub_self (x : Real) : x - x = 0 := add_right_neg x
theorem sub_eq_add_neg (x y : Real) : x - y = x + -y := rfl

theorem add_le_add_right {x y : Real} (h : x ≤ y) (z : Real) : x + z ≤ y + z :=
  fun _ ⟨a, b, ha, hb, hq⟩ => ⟨a, b, h a ha, hb, hq⟩

theorem add_le_add_left {x y : Real} (h : x ≤ y) (z : Real) : z + x ≤ z + y := by
  rw [add_comm z x, add_comm z y]; exact add_le_add_right h z

theorem add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {x y : Real} (h : x < y) (z : Real) : x + z < y + z := by
  refine ⟨add_le_add_right h.1 z, fun heq => h.2 ?_⟩
  have := congrArg (fun t => t + -z) heq
  simp only [add_assoc, add_right_neg, add_zero] at this
  exact this

theorem add_lt_add_left {x y : Real} (h : x < y) (z : Real) : z + x < z + y := by
  rw [add_comm z x, add_comm z y]; exact add_lt_add_right h z

theorem add_lt_add {a b c d : Real} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_neg (x : Real) : -(-x) = x := by
  have h : -(-x) + -x = x + -x := by rw [add_right_neg, add_left_neg]
  have h2 := congrArg (fun t => t + x) h
  rw [add_assoc (-(-x)), add_left_neg, add_zero, add_assoc x, add_left_neg, add_zero] at h2
  exact h2

theorem neg_add (x y : Real) : -(x + y) = -x + -y := by
  have h : -(x + y) + (x + y) = (-x + -y) + (x + y) := by
    rw [add_left_neg]
    calc (0 : Real) = (-x + x) + (-y + y) := by rw [add_left_neg, add_left_neg, add_zero]
      _ = (-x + -y) + (x + y) := by
          rw [add_assoc, ← add_assoc x (-y), add_comm x (-y), add_assoc, ← add_assoc]
  have h2 := congrArg (fun t => t + -(x + y)) h
  simp only [add_assoc, add_right_neg, add_zero] at h2
  exact h2

theorem neg_zero : -(0 : Real) = 0 := by rw [← zero_add (-0), add_right_neg]

theorem neg_le_neg {x y : Real} (h : x ≤ y) : -y ≤ -x := by
  have := add_le_add_right (add_le_add_left h (-x)) (-y)
  rw [add_left_neg, zero_add, add_assoc, add_right_neg, add_zero] at this
  exact this

theorem neg_lt_neg {x y : Real} (h : x < y) : -y < -x := by
  refine ⟨neg_le_neg h.1, fun heq => h.2 ?_⟩
  have := congrArg Neg.neg heq
  rw [neg_neg, neg_neg] at this; exact this.symm

theorem ofQ_neg (r : Q) : ofQ (-r) = -ofQ r := by
  have h : ofQ (-r) + ofQ r = -ofQ r + ofQ r := by
    rw [← ofQ_add, Q.add_left_neg, add_left_neg]; rfl
  have h2 := congrArg (fun t => t + -ofQ r) h
  simp only [add_assoc, add_right_neg, add_zero] at h2
  exact h2

-- Infimum via -sup(-S)
def inf (S : Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ m, ∀ x, S x → m ≤ x) : Real :=
  -sup (fun y => S (-y))
    (let ⟨x, hx⟩ := hne; ⟨-x, by rwa [neg_neg]⟩)
    (let ⟨m, hm⟩ := hbdd; ⟨-m, fun y hy => by
      have := neg_le_neg (hm (-y) hy); rwa [neg_neg] at this⟩)

theorem inf_le {S : Real → Prop} {hne} {hbdd} {x : Real} (hx : S x) :
    inf S hne hbdd ≤ x := by
  unfold inf
  rw [← neg_neg x]
  exact neg_le_neg (le_sup (by rwa [neg_neg]))

theorem le_inf {S : Real → Prop} {hne} {hbdd} {m : Real} (hm : ∀ x, S x → m ≤ x) :
    m ≤ inf S hne hbdd := by
  unfold inf
  rw [← neg_neg m]
  exact neg_le_neg (sup_le (fun y hy => by
    have := neg_le_neg (hm (-y) hy); rwa [neg_neg] at this))

-- Nonnegative multiplication on Dedekind cuts
def mulNonneg (x y : Real) : Real where
  L := fun q => q < 0 ∨ ∃ a b : Q, 0 ≤ a ∧ 0 ≤ b ∧ x.L a ∧ y.L b ∧ q ≤ a * b
  nonempty := ⟨-1, Or.inl (by
    have := Q.neg_lt_neg Q.zero_lt_one
    have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
    rwa [h0] at this)⟩
  bdd_above := by
    obtain ⟨u, hu⟩ := x.bdd_above
    obtain ⟨v, hv⟩ := y.bdd_above
    obtain ⟨N, hN⟩ := Q.archimedean u
    obtain ⟨M, hM⟩ := Q.archimedean v
    have hN0 : 0 ≤ Q.ofNat N := Q.ofNat_le_ofNat.mpr (Nat.zero_le N)
    have hM0 : 0 ≤ Q.ofNat M := Q.ofNat_le_ofNat.mpr (Nat.zero_le M)
    have hNu : ¬ x.L (Q.ofNat N) := not_mem_of_le hN.1 hu
    have hMv : ¬ y.L (Q.ofNat M) := not_mem_of_le hM.1 hv
    refine ⟨Q.ofNat N * Q.ofNat M, fun h => ?_⟩
    rcases h with hlt | ⟨a, b, ha0, hb0, ha, hb, hle⟩
    · exact (Q.not_le_iff_lt.mpr hlt) (Q.mul_nonneg hN0 hM0)
    · have haN : a < Q.ofNat N := lt_of_mem_of_not_mem ha hNu
      have hbM : b < Q.ofNat M := lt_of_mem_of_not_mem hb hMv
      have h1 : a * b ≤ Q.ofNat N * b := Q.mul_le_mul_of_nonneg_right haN.1 hb0
      have h2 : Q.ofNat N * b < Q.ofNat N * Q.ofNat M :=
        Q.mul_lt_mul_of_pos_left hbM (Q.lt_of_le_of_lt ha0 haN)
      exact (Q.not_lt_iff_le.mpr hle) (Q.lt_of_le_of_lt h1 h2)
  down := fun p q hpq hq => by
    rcases hq with hq0 | ⟨a, b, ha0, hb0, ha, hb, hle⟩
    · exact Or.inl (Q.lt_trans hpq hq0)
    · exact Or.inr ⟨a, b, ha0, hb0, ha, hb, Q.le_trans hpq.1 hle⟩
  no_max := fun p hp => by
    rcases hp with hp0 | ⟨a, b, ha0, hb0, ha, hb, hle⟩
    · obtain ⟨q, hpq, hq0⟩ := Q.dense hp0
      exact ⟨q, hpq, Or.inl hq0⟩
    · obtain ⟨a', haa', ha'⟩ := x.no_max a ha
      obtain ⟨b', hbb', hb'⟩ := y.no_max b hb
      have ha'0 : 0 < a' := Q.lt_of_le_of_lt ha0 haa'
      have hb'0 : 0 < b' := Q.lt_of_le_of_lt hb0 hbb'
      have hlt : a * b < a' * b' :=
        Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_right haa'.1 hb0)
          (Q.mul_lt_mul_of_pos_left hbb' ha'0)
      exact ⟨a' * b', Q.lt_of_le_of_lt hle hlt,
        Or.inr ⟨a', b', ha'0.1, hb'0.1, ha', hb', Q.le_refl _⟩⟩

open Classical in
noncomputable def mul (x y : Real) : Real :=
  if 0 ≤ x then
    if 0 ≤ y then mulNonneg x y else -(mulNonneg x (-y))
  else
    if 0 ≤ y then -(mulNonneg (-x) y) else mulNonneg (-x) (-y)

noncomputable instance : Mul Real := ⟨mul⟩

theorem mulNonneg_comm (x y : Real) : mulNonneg x y = mulNonneg y x :=
  ext (fun q => by
    constructor <;> intro h
    · rcases h with h | ⟨a, b, ha0, hb0, ha, hb, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, a, hb0, ha0, hb, ha, by rwa [Q.mul_comm]⟩
    · rcases h with h | ⟨a, b, ha0, hb0, ha, hb, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, a, hb0, ha0, hb, ha, by rwa [Q.mul_comm]⟩)

theorem mulNonneg_zero_left (y : Real) : mulNonneg 0 y = 0 :=
  ext (fun q => by
    constructor
    · intro h
      rcases h with h | ⟨a, _, ha0, _, ha, _, _⟩
      · exact h
      · exact absurd ha0 (Q.not_le_iff_lt.mpr ha)
    · intro h; exact Or.inl h)

theorem mulNonneg_zero_right (x : Real) : mulNonneg x 0 = 0 := by
  rw [mulNonneg_comm, mulNonneg_zero_left]

theorem mulNonneg_nonneg (x y : Real) : 0 ≤ mulNonneg x y := fun _ hq => Or.inl hq

theorem mulNonneg_eq_mul {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y = mulNonneg x y := by
  change mul x y = mulNonneg x y
  unfold mul; simp only [hx, hy, ↓reduceIte]

theorem mul_comm (x y : Real) : x * y = y * x := by
  change mul x y = mul y x; unfold mul
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [hx, hy, ↓reduceIte]
  · exact mulNonneg_comm x y
  · rw [mulNonneg_comm]
  · rw [mulNonneg_comm]
  · exact mulNonneg_comm (-x) (-y)

theorem zero_mul (x : Real) : 0 * x = 0 := by
  change mul 0 x = 0; unfold mul
  have h0 : (0 : Real) ≤ 0 := le_refl 0
  by_cases hx : 0 ≤ x <;> simp only [h0, hx, ↓reduceIte, mulNonneg_zero_left, neg_zero]

theorem mul_zero (x : Real) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem neg_mul (x y : Real) : (-x) * y = -(x * y) := by
  change mul (-x) y = -(mul x y); unfold mul
  by_cases hx : 0 ≤ x
  · by_cases hxz : x = 0
    · rw [hxz, neg_zero]
      by_cases hy : 0 ≤ y <;> simp only [le_refl, hy, ↓reduceIte, mulNonneg_zero_left, neg_zero]
    · have hnx : ¬ (0 ≤ -x) := by
        intro h
        have h1 := neg_le_neg h; rw [neg_neg, neg_zero] at h1
        exact hxz (le_antisymm h1 hx)
      by_cases hy : 0 ≤ y <;> simp only [hx, hnx, hy, ↓reduceIte, neg_neg]
  · have hnx : 0 ≤ -x := by
      have hlt : x < 0 := not_le_iff_lt.mp hx
      have := neg_lt_neg hlt; rw [neg_zero] at this; exact this.1
    by_cases hy : 0 ≤ y <;> simp only [hx, hnx, hy, ↓reduceIte, neg_neg]

theorem mul_neg (x y : Real) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mulNonneg_one_left {x : Real} (hx : 0 ≤ x) : mulNonneg 1 x = x :=
  ext (fun q => by
    constructor
    · intro h
      rcases h with hq0 | ⟨a, b, ha0, hb0, ha, hb, hle⟩
      · exact hx q hq0
      · have h1 : a * b ≤ 1 * b := Q.mul_le_mul_of_nonneg_right (Q.le_of_lt ha) hb0
        rw [Q.one_mul] at h1
        have hqb : q ≤ b := Q.le_trans hle h1
        rcases Q.lt_trichotomy q b with hlt | heq | hgt
        · exact x.down q b hlt hb
        · exact heq ▸ hb
        · exact absurd hqb (Q.not_le_iff_lt.mpr hgt)
    · intro hq
      rcases Q.lt_trichotomy q 0 with hlt | heq | hgt
      · exact Or.inl hlt
      · subst heq
        obtain ⟨b, hb0, hbx⟩ := x.no_max 0 hq
        exact Or.inr ⟨0, b, Q.le_refl 0, hb0.1, Q.zero_lt_one, hbx, by rw [Q.zero_mul]; exact Q.le_refl 0⟩
      · obtain ⟨b, hqb, hbx⟩ := x.no_max q hq
        have hb0 : 0 < b := Q.lt_trans hgt hqb
        refine Or.inr ⟨q * Q.inv b, b, Q.mul_nonneg hgt.1 (Q.inv_pos hb0).1, hb0.1, ?_, hbx, ?_⟩
        · have := Q.mul_lt_mul_of_pos_right hqb (Q.inv_pos hb0)
          rwa [Q.mul_inv_cancel hb0.2.symm] at this
        · rw [Q.mul_assoc, Q.inv_mul_cancel hb0.2.symm, Q.mul_one]; exact Q.le_refl q)

theorem one_mul (x : Real) : 1 * x = x := by
  change mul 1 x = x; unfold mul
  have h1 : (0 : Real) ≤ 1 := ofQ_le_iff.mpr Q.zero_lt_one.1
  by_cases hx : 0 ≤ x
  · simp only [h1, hx, ↓reduceIte]; exact mulNonneg_one_left hx
  · simp only [h1, hx, ↓reduceIte]
    have hnx : 0 ≤ -x := by
      have := neg_lt_neg (not_le_iff_lt.mp hx); rw [neg_zero] at this; exact this.1
    rw [mulNonneg_one_left hnx, neg_neg]

theorem mul_one (x : Real) : x * 1 = x := by rw [mul_comm, one_mul]

theorem mulNonneg_assoc (x y z : Real) :
    mulNonneg (mulNonneg x y) z = mulNonneg x (mulNonneg y z) :=
  ext (fun q => by
    constructor <;> intro h
    · rcases h with hq0 | ⟨ab, c, hab0, hc0, hab, hc, hle⟩
      · exact Or.inl hq0
      · rcases hab with habneg | ⟨a, b, ha0, hb0, ha, hb, hable⟩
        · exact absurd hab0 (Q.not_le_iff_lt.mpr habneg)
        · refine Or.inr ⟨a, b * c, ha0, Q.mul_nonneg hb0 hc0, ha,
            Or.inr ⟨b, c, hb0, hc0, hb, hc, Q.le_refl _⟩, ?_⟩
          rw [← Q.mul_assoc]
          exact Q.le_trans hle (Q.mul_le_mul_of_nonneg_right hable hc0)
    · rcases h with hq0 | ⟨a, bc, ha0, hbc0, ha, hbc, hle⟩
      · exact Or.inl hq0
      · rcases hbc with hbcneg | ⟨b, c, hb0, hc0, hb, hc, hbcle⟩
        · exact absurd hbc0 (Q.not_le_iff_lt.mpr hbcneg)
        · refine Or.inr ⟨a * b, c, Q.mul_nonneg ha0 hb0, hc0,
            Or.inr ⟨a, b, ha0, hb0, ha, hb, Q.le_refl _⟩, hc, ?_⟩
          rw [Q.mul_assoc]
          exact Q.le_trans hle (Q.mul_le_mul_of_nonneg_left hbcle ha0))

theorem mul_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rw [mulNonneg_eq_mul hx hy]; exact mulNonneg_nonneg x y

theorem mul_assoc (x y z : Real) : (x * y) * z = x * (y * z) := by
  have hnonneg : ∀ a b c : Real, 0 ≤ a → 0 ≤ b → 0 ≤ c → (a * b) * c = a * (b * c) := by
    intro a b c ha hb hc
    rw [mulNonneg_eq_mul ha hb, mulNonneg_eq_mul (mulNonneg_nonneg a b) hc,
        mulNonneg_eq_mul hb hc, mulNonneg_eq_mul ha (mulNonneg_nonneg b c)]
    exact mulNonneg_assoc a b c
  rcases le_total 0 x with hx | hx <;>
  rcases le_total 0 y with hy | hy <;>
  rcases le_total 0 z with hz | hz
  · exact hnonneg x y z hx hy hz
  · have hnz : 0 ≤ -z := by have := neg_le_neg hz; rwa [neg_zero] at this
    have := congrArg Neg.neg (hnonneg x y (-z) hx hy hnz)
    simpa only [mul_neg, neg_neg] using this
  · have hny : 0 ≤ -y := by have := neg_le_neg hy; rwa [neg_zero] at this
    have := congrArg Neg.neg (hnonneg x (-y) z hx hny hz)
    simpa only [mul_neg, neg_mul, neg_neg] using this
  · have hny : 0 ≤ -y := by have := neg_le_neg hy; rwa [neg_zero] at this
    have hnz : 0 ≤ -z := by have := neg_le_neg hz; rwa [neg_zero] at this
    have := hnonneg x (-y) (-z) hx hny hnz
    simpa only [mul_neg, neg_mul, neg_neg] using this
  · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have := congrArg Neg.neg (hnonneg (-x) y z hnx hy hz)
    simpa only [neg_mul, neg_neg] using this
  · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have hnz : 0 ≤ -z := by have := neg_le_neg hz; rwa [neg_zero] at this
    have := hnonneg (-x) y (-z) hnx hy hnz
    simpa only [neg_mul, mul_neg, neg_neg] using this
  · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have hny : 0 ≤ -y := by have := neg_le_neg hy; rwa [neg_zero] at this
    have := hnonneg (-x) (-y) z hnx hny hz
    simpa only [neg_mul, mul_neg, neg_neg] using this
  · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have hny : 0 ≤ -y := by have := neg_le_neg hy; rwa [neg_zero] at this
    have hnz : 0 ≤ -z := by have := neg_le_neg hz; rwa [neg_zero] at this
    have := congrArg Neg.neg (hnonneg (-x) (-y) (-z) hnx hny hnz)
    simpa only [neg_mul, mul_neg, neg_neg] using this

theorem mulNonneg_add_left {x y z : Real} (_hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mulNonneg x (y + z) = mulNonneg x y + mulNonneg x z :=
  ext (fun q => by
    constructor
    · intro h
      rcases h with hq0 | ⟨a, bc, ha0, hbc0, ha, ⟨b, c, hb, hc, hbc⟩, hle⟩
      · refine ⟨Q.half q, Q.half q, Or.inl ?_, Or.inl ?_, (Q.half_add_half q).symm⟩
        · have := Q.mul_lt_mul_of_pos_right hq0 (Q.inv_pos Q.zero_lt_two)
          rwa [Q.zero_mul] at this
        · have := Q.mul_lt_mul_of_pos_right hq0 (Q.inv_pos Q.zero_lt_two)
          rwa [Q.zero_mul] at this
      · rcases Q.le_total 0 b with hb0 | hb0 <;> rcases Q.le_total 0 c with hc0 | hc0
        · -- b >= 0, c >= 0
          have hab : (mulNonneg x y).L (a * b) := Or.inr ⟨a, b, ha0, hb0, ha, hb, Q.le_refl _⟩
          have hac : (mulNonneg x z).L (a * c) := Or.inr ⟨a, c, ha0, hc0, ha, hc, Q.le_refl _⟩
          have hsum : (mulNonneg x y + mulNonneg x z).L (a * b + a * c) :=
            ⟨a * b, a * c, hab, hac, rfl⟩
          have hqle : q ≤ a * b + a * c := by
            rw [← Q.left_distrib, ← hbc]; exact hle
          rcases Q.lt_trichotomy q (a * b + a * c) with hlt | heq | hgt
          · exact (mulNonneg x y + mulNonneg x z).down q _ hlt hsum
          · exact heq ▸ hsum
          · exact absurd hqle (Q.not_le_iff_lt.mpr hgt)
        · -- b >= 0, c <= 0
          have hab : (mulNonneg x y).L (a * b) := Or.inr ⟨a, b, ha0, hb0, ha, hb, Q.le_refl _⟩
          obtain ⟨r, hr, hrmem⟩ := (mulNonneg x y).no_max (a * b) hab
          have hqle : q ≤ a * b := by
            have h1 : b + c ≤ b := by
              have := Q.add_le_add_left hc0 b; rwa [Q.add_zero] at this
            rw [hbc] at hle
            exact Q.le_trans hle (Q.mul_le_mul_of_nonneg_left h1 ha0)
          have hqr : q - r < 0 := by
            have hlt : q < r := Q.lt_of_le_of_lt hqle hr
            have := Q.add_lt_add_right hlt (-r); rwa [Q.add_right_neg] at this
          refine ⟨r, q - r, hrmem, Or.inl hqr, ?_⟩
          show q = r + (q + -r)
          rw [Q.add_comm q (-r), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
        · -- b <= 0, c >= 0
          have hac : (mulNonneg x z).L (a * c) := Or.inr ⟨a, c, ha0, hc0, ha, hc, Q.le_refl _⟩
          obtain ⟨r, hr, hrmem⟩ := (mulNonneg x z).no_max (a * c) hac
          have hqle : q ≤ a * c := by
            have h1 : b + c ≤ c := by
              have := Q.add_le_add_right hb0 c; rwa [Q.zero_add] at this
            rw [hbc] at hle
            exact Q.le_trans hle (Q.mul_le_mul_of_nonneg_left h1 ha0)
          have hqr : q - r < 0 := by
            have hlt : q < r := Q.lt_of_le_of_lt hqle hr
            have := Q.add_lt_add_right hlt (-r); rwa [Q.add_right_neg] at this
          refine ⟨q - r, r, Or.inl hqr, hrmem, ?_⟩
          show q = q + -r + r
          rw [Q.add_assoc, Q.add_left_neg, Q.add_zero]
        · -- b <= 0, c <= 0 => b + c <= 0, so bc = 0, q <= 0
          have hbc_le : b + c ≤ 0 := by
            have := Q.add_le_add hb0 hc0; rwa [Q.add_zero] at this
          have hbc0' : bc = 0 := Q.le_antisymm (hbc ▸ hbc_le) hbc0
          rw [hbc0', Q.mul_zero] at hle
          rcases Q.lt_trichotomy q 0 with hlt | heq | hgt
          · refine ⟨Q.half q, Q.half q, Or.inl ?_, Or.inl ?_, (Q.half_add_half q).symm⟩
            · have := Q.mul_lt_mul_of_pos_right hlt (Q.inv_pos Q.zero_lt_two)
              rwa [Q.zero_mul] at this
            · have := Q.mul_lt_mul_of_pos_right hlt (Q.inv_pos Q.zero_lt_two)
              rwa [Q.zero_mul] at this
          · -- q = 0; since b <= 0 and c <= 0 and b + c = 0, we have b = 0, c = 0, so 0 in y.L and 0 in z.L
            have hb0' : b = 0 := by
              have : b = -c := by
                have := congrArg (fun t => t + -c) (hbc.symm.trans hbc0')
                rw [Q.add_assoc, Q.add_right_neg, Q.add_zero, Q.zero_add] at this; exact this
              have hc_ge : 0 ≤ -c := by
                have := Q.neg_le_neg hc0
                have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
                rwa [h0] at this
              exact Q.le_antisymm hb0 (this ▸ hc_ge)
            have h0y : (mulNonneg x y).L 0 := Or.inr ⟨a, b, ha0, hb0' ▸ Q.le_refl 0, ha, hb, by rw [hb0', Q.mul_zero]; exact Q.le_refl 0⟩
            obtain ⟨r, hr, hrmem⟩ := (mulNonneg x y).no_max 0 h0y
            have hnr : -r < 0 := by
              have := Q.neg_lt_neg hr
              have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
              rwa [h0] at this
            exact ⟨r, -r, hrmem, Or.inl hnr, by rw [heq, Q.add_right_neg]⟩
          · exact absurd hle (Q.not_le_iff_lt.mpr hgt)
    · intro ⟨u, v, hu, hv, hq⟩
      rcases Q.lt_trichotomy q 0 with hq0 | hq0 | hq0
      · exact Or.inl hq0
      · -- q = 0: at least one of u, v is >= 0 (actually if both < 0 then q < 0)
        rcases Q.le_total 0 u with hu0 | hu0
        · rcases hu with huneg | ⟨a, b, ha0, hb0, ha, hb, hule⟩
          · exact absurd hu0 (Q.not_le_iff_lt.mpr huneg)
          · rcases hv with hvneg | ⟨a2, c, ha20, hc0, ha2, hc, hvle⟩
            · -- u >= 0, v < 0, u + v = 0 => u = -v > 0 => a > 0, b > 0
              have hu_pos : 0 < u := by
                have h1 : u = -v := by
                  have := congrArg (fun t => t + -v) (hq.symm.trans hq0)
                  rw [Q.add_assoc, Q.add_right_neg, Q.add_zero, Q.zero_add] at this; exact this
                have := Q.neg_lt_neg hvneg
                have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
                rw [h0] at this; exact h1 ▸ this
              have hab_pos : 0 < a * b := Q.lt_of_lt_of_le hu_pos hule
              have ha_pos : 0 < a := by
                rcases Q.lt_trichotomy 0 a with h | h | h
                · exact h
                · rw [← h, Q.zero_mul] at hab_pos; exact absurd hab_pos (Q.lt_irrefl 0)
                · exact absurd ha0 (Q.not_le_iff_lt.mpr h)
              have hb_pos : 0 < b := by
                rcases Q.lt_trichotomy 0 b with h | h | h
                · exact h
                · rw [← h, Q.mul_zero] at hab_pos; exact absurd hab_pos (Q.lt_irrefl 0)
                · exact absurd hb0 (Q.not_le_iff_lt.mpr h)
              have hhalf : 0 < Q.half b := Q.mul_pos hb_pos (Q.inv_pos Q.zero_lt_two)
              have hneghalf : -Q.half b < 0 := by
                have := Q.neg_lt_neg hhalf
                have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
                rwa [h0] at this
              have hbc_eq : b + -Q.half b = Q.half b := by
                conv => lhs; arg 1; rw [← Q.half_add_half b]
                rw [Q.add_assoc, Q.add_right_neg, Q.add_zero]
              refine Or.inr ⟨a, Q.half b, ha0, hhalf.1, ha, ⟨b, -Q.half b, hb, hz _ hneghalf, hbc_eq.symm⟩, ?_⟩
              rw [hq0]; exact Q.mul_nonneg ha0 hhalf.1
            · -- u >= 0, v >= 0
              rcases Q.le_total a a2 with haa | haa
              · refine Or.inr ⟨a2, b + c, ha20, Q.add_le_add hb0 hc0 |> fun h => by rwa [Q.add_zero] at h,
                  ha2, ⟨b, c, hb, hc, rfl⟩, ?_⟩
                rw [hq, Q.left_distrib]
                exact Q.add_le_add (Q.le_trans hule (Q.mul_le_mul_of_nonneg_right haa hb0)) hvle
              · refine Or.inr ⟨a, b + c, ha0, Q.add_le_add hb0 hc0 |> fun h => by rwa [Q.add_zero] at h,
                  ha, ⟨b, c, hb, hc, rfl⟩, ?_⟩
                rw [hq, Q.left_distrib]
                exact Q.add_le_add hule (Q.le_trans hvle (Q.mul_le_mul_of_nonneg_right haa hc0))
        · rcases Q.le_total 0 v with hv0 | hv0
          · rcases hv with hvneg | ⟨a, c, ha0, hc0, ha, hc, hvle⟩
            · exact absurd hv0 (Q.not_le_iff_lt.mpr hvneg)
            · rcases hu with huneg | ⟨a1, b, ha10, hb0, ha1, hb, hule⟩
              · have hv_pos : 0 < v := by
                  have h1 : v = -u := by
                    have := congrArg (fun t => -u + t) (hq.symm.trans hq0)
                    rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at this; exact this
                  have := Q.neg_lt_neg huneg
                  have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
                  rw [h0] at this; exact h1 ▸ this
                have hac_pos : 0 < a * c := Q.lt_of_lt_of_le hv_pos hvle
                have hc_pos : 0 < c := by
                  rcases Q.lt_trichotomy 0 c with h | h | h
                  · exact h
                  · rw [← h, Q.mul_zero] at hac_pos; exact absurd hac_pos (Q.lt_irrefl 0)
                  · exact absurd hc0 (Q.not_le_iff_lt.mpr h)
                have hhalf : 0 < Q.half c := Q.mul_pos hc_pos (Q.inv_pos Q.zero_lt_two)
                have hneghalf : -Q.half c < 0 := by
                  have := Q.neg_lt_neg hhalf
                  have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
                  rwa [h0] at this
                have hbc_eq : -Q.half c + c = Q.half c := by
                  rw [Q.add_comm]
                  conv => lhs; arg 1; rw [← Q.half_add_half c]
                  rw [Q.add_assoc, Q.add_right_neg, Q.add_zero]
                refine Or.inr ⟨a, Q.half c, ha0, hhalf.1, ha, ⟨-Q.half c, c, hy _ hneghalf, hc, hbc_eq.symm⟩, ?_⟩
                rw [hq0]; exact Q.mul_nonneg ha0 hhalf.1
              · rcases Q.le_total a1 a with haa | haa
                · refine Or.inr ⟨a, b + c, ha0, Q.add_le_add hb0 hc0 |> fun h => by rwa [Q.add_zero] at h,
                    ha, ⟨b, c, hb, hc, rfl⟩, ?_⟩
                  rw [hq, Q.left_distrib]
                  exact Q.add_le_add (Q.le_trans hule (Q.mul_le_mul_of_nonneg_right haa hb0)) hvle
                · refine Or.inr ⟨a1, b + c, ha10, Q.add_le_add hb0 hc0 |> fun h => by rwa [Q.add_zero] at h,
                    ha1, ⟨b, c, hb, hc, rfl⟩, ?_⟩
                  rw [hq, Q.left_distrib]
                  exact Q.add_le_add hule (Q.le_trans hvle (Q.mul_le_mul_of_nonneg_right haa hc0))
          · -- u <= 0, v <= 0, u + v = 0 => u = 0, v = 0
            have hu_eq : u = 0 := by
              have h1 : u = -v := by
                have := congrArg (fun t => t + -v) (hq.symm.trans hq0)
                rw [Q.add_assoc, Q.add_right_neg, Q.add_zero, Q.zero_add] at this; exact this
              have hv_ge : 0 ≤ -v := by
                have := Q.neg_le_neg hv0
                have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
                rwa [h0] at this
              exact Q.le_antisymm hu0 (h1 ▸ hv_ge)
            rw [hu_eq] at hu
            rcases hu with huneg | ⟨a, b, ha0, hb0, ha, hb, _⟩
            · exact absurd huneg (Q.lt_irrefl 0)
            · obtain ⟨b', hb'gt, hb'⟩ := y.no_max b hb
              have hb'_pos : 0 < b' := Q.lt_of_le_of_lt hb0 hb'gt
              have hhalf : 0 < Q.half b' := Q.mul_pos hb'_pos (Q.inv_pos Q.zero_lt_two)
              have hneghalf : -Q.half b' < 0 := by
                have := Q.neg_lt_neg hhalf
                have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
                rwa [h0] at this
              have hbc_eq : b' + -Q.half b' = Q.half b' := by
                conv => lhs; arg 1; rw [← Q.half_add_half b']
                rw [Q.add_assoc, Q.add_right_neg, Q.add_zero]
              refine Or.inr ⟨a, Q.half b', ha0, hhalf.1, ha, ⟨b', -Q.half b', hb', hz _ hneghalf, hbc_eq.symm⟩, ?_⟩
              rw [hq0]; exact Q.mul_nonneg ha0 hhalf.1
      · -- q > 0
        by_cases hu0 : 0 ≤ u
        · rcases hu with huneg | ⟨a1, b, ha10, hb0, ha1, hb, hule⟩
          · exact absurd hu0 (Q.not_le_iff_lt.mpr huneg)
          · rcases hv with hvneg | ⟨a2, c, ha20, hc0, ha2, hc, hvle⟩
            · -- u > 0, v < 0, u + v = q > 0
              have hu_pos : 0 < u := by
                have h1 : q < u := by
                  rw [hq]; have := Q.add_lt_add_left hvneg u; rwa [Q.add_zero] at this
                exact Q.lt_trans hq0 h1
              have ha1_pos : 0 < a1 := by
                rcases Q.lt_trichotomy 0 a1 with h | h | h
                · exact h
                · rw [← h, Q.zero_mul] at hule; exact absurd (Q.lt_of_lt_of_le hu_pos hule) (Q.lt_irrefl 0)
                · exact absurd ha10 (Q.not_le_iff_lt.mpr h)
              let eps := Q.half (-v) * Q.inv a1
              have hnegv : 0 < -v := by
                have := Q.neg_lt_neg hvneg
                have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
                rwa [h0] at this
              have heps_pos : 0 < eps := Q.mul_pos (Q.mul_pos hnegv (Q.inv_pos Q.zero_lt_two)) (Q.inv_pos ha1_pos)
              have hnegeps : -eps < 0 := by
                have := Q.neg_lt_neg heps_pos
                have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
                rwa [h0] at this
              have ha1eps : a1 * eps = Q.half (-v) := by
                show a1 * (Q.half (-v) * Q.inv a1) = Q.half (-v)
                rw [Q.mul_comm a1, Q.mul_assoc, Q.inv_mul_cancel ha1_pos.2.symm, Q.mul_one]
              have hq_le : q ≤ a1 * (b + -eps) := by
                rw [Q.left_distrib, Q.mul_neg, ha1eps]
                have hv_lt : v < -Q.half (-v) := by
                  have h1 : Q.half (-v) < -v := by
                    have h2 := Q.add_lt_add_left (Q.mul_pos hnegv (Q.inv_pos Q.zero_lt_two)) (Q.half (-v))
                    rw [Q.add_zero] at h2
                    change Q.half (-v) < Q.half (-v) + Q.half (-v) at h2
                    rwa [Q.half_add_half] at h2
                  have h2 := Q.neg_lt_neg h1; rwa [Q.neg_neg] at h2
                rw [hq]
                exact Q.add_le_add hule hv_lt.1
              have hbc_nonneg : 0 ≤ b + -eps := by
                have hpos : 0 < a1 * (b + -eps) := Q.lt_of_lt_of_le hq0 hq_le
                refine Q.not_lt_iff_le.mp (fun hlt => ?_)
                have hmul := Q.mul_lt_mul_of_pos_left hlt ha1_pos
                rw [Q.mul_zero] at hmul
                exact Q.lt_irrefl 0 (Q.lt_trans hpos hmul)
              exact Or.inr ⟨a1, b + -eps, ha10, hbc_nonneg, ha1, ⟨b, -eps, hb, hz _ hnegeps, rfl⟩, hq_le⟩
            · rcases Q.le_total a1 a2 with haa | haa
              · refine Or.inr ⟨a2, b + c, ha20, Q.add_le_add hb0 hc0 |> fun h => by rwa [Q.add_zero] at h,
                  ha2, ⟨b, c, hb, hc, rfl⟩, ?_⟩
                rw [hq, Q.left_distrib]
                exact Q.add_le_add (Q.le_trans hule (Q.mul_le_mul_of_nonneg_right haa hb0)) hvle
              · refine Or.inr ⟨a1, b + c, ha10, Q.add_le_add hb0 hc0 |> fun h => by rwa [Q.add_zero] at h,
                  ha1, ⟨b, c, hb, hc, rfl⟩, ?_⟩
                rw [hq, Q.left_distrib]
                exact Q.add_le_add hule (Q.le_trans hvle (Q.mul_le_mul_of_nonneg_right haa hc0))
        · -- u < 0, so v > 0
          have hu_neg : u < 0 := Q.not_le_iff_lt.mp hu0
          have hv_pos : 0 < v := by
            have h1 : q < v := by
              rw [hq]; have := Q.add_lt_add_right hu_neg v; rwa [Q.zero_add] at this
            exact Q.lt_trans hq0 h1
          rcases hv with hvneg | ⟨a2, c, ha20, hc0, ha2, hc, hvle⟩
          · exact absurd hv_pos (Q.not_lt_iff_le.mpr hvneg.1)
          · have ha2_pos : 0 < a2 := by
              rcases Q.lt_trichotomy 0 a2 with h | h | h
              · exact h
              · rw [← h, Q.zero_mul] at hvle; exact absurd (Q.lt_of_lt_of_le hv_pos hvle) (Q.lt_irrefl 0)
              · exact absurd ha20 (Q.not_le_iff_lt.mpr h)
            let eps := Q.half (-u) * Q.inv a2
            have hnegu : 0 < -u := by
              have := Q.neg_lt_neg hu_neg
              have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
              rwa [h0] at this
            have heps_pos : 0 < eps := Q.mul_pos (Q.mul_pos hnegu (Q.inv_pos Q.zero_lt_two)) (Q.inv_pos ha2_pos)
            have hnegeps : -eps < 0 := by
              have := Q.neg_lt_neg heps_pos
              have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
              rwa [h0] at this
            have ha2eps : a2 * eps = Q.half (-u) := by
              show a2 * (Q.half (-u) * Q.inv a2) = Q.half (-u)
              rw [Q.mul_comm a2, Q.mul_assoc, Q.inv_mul_cancel ha2_pos.2.symm, Q.mul_one]
            have hq_le : q ≤ a2 * (-eps + c) := by
              rw [Q.left_distrib, Q.mul_neg, ha2eps]
              have hu_lt : u < -Q.half (-u) := by
                have h1 : Q.half (-u) < -u := by
                  have h2 := Q.add_lt_add_left (Q.mul_pos hnegu (Q.inv_pos Q.zero_lt_two)) (Q.half (-u))
                  rw [Q.add_zero] at h2
                  change Q.half (-u) < Q.half (-u) + Q.half (-u) at h2
                  rwa [Q.half_add_half] at h2
                have h2 := Q.neg_lt_neg h1; rwa [Q.neg_neg] at h2
              rw [hq]
              exact Q.add_le_add hu_lt.1 hvle
            have hbc_nonneg : 0 ≤ -eps + c := by
              have hpos : 0 < a2 * (-eps + c) := Q.lt_of_lt_of_le hq0 hq_le
              refine Q.not_lt_iff_le.mp (fun hlt => ?_)
              have hmul := Q.mul_lt_mul_of_pos_left hlt ha2_pos
              rw [Q.mul_zero] at hmul
              exact Q.lt_irrefl 0 (Q.lt_trans hpos hmul)
            exact Or.inr ⟨a2, -eps + c, ha20, hbc_nonneg, ha2, ⟨-eps, c, hy _ hnegeps, hc, rfl⟩, hq_le⟩)

theorem left_distrib (x y z : Real) : x * (y + z) = x * y + x * z := by
  -- First prove for x >= 0
  have hpos : ∀ a b c : Real, 0 ≤ a → a * (b + c) = a * b + a * c := by
    intro a b c ha
    have hnn : ∀ u v : Real, 0 ≤ u → 0 ≤ v → a * (u + v) = a * u + a * v := by
      intro u v hu hv
      have huv : 0 ≤ u + v := by have := add_le_add hu hv; rwa [add_zero] at this
      rw [mulNonneg_eq_mul ha huv, mulNonneg_eq_mul ha hu, mulNonneg_eq_mul ha hv]
      exact mulNonneg_add_left ha hu hv
    rcases le_total 0 b with hb | hb <;> rcases le_total 0 c with hc | hc
    · exact hnn b c hb hc
    · have hnc : 0 ≤ -c := by have := neg_le_neg hc; rwa [neg_zero] at this
      rcases le_total 0 (b + c) with hbc | hbc
      · have h1 : a * ((b + c) + -c) = a * (b + c) + a * (-c) := hnn (b + c) (-c) hbc hnc
        rw [add_assoc, add_right_neg, add_zero, mul_neg] at h1
        have h2 := congrArg (fun t => t + a * c) h1
        rw [add_assoc, add_left_neg, add_zero] at h2
        exact h2.symm
      · have hnbc : 0 ≤ -(b + c) := by have := neg_le_neg hbc; rwa [neg_zero] at this
        have h1 : a * (-(b + c) + b) = a * (-(b + c)) + a * b := hnn (-(b + c)) b hnbc hb
        have heq : -(b + c) + b = -c := by
          rw [neg_add, add_comm (-b), add_assoc, add_left_neg, add_zero]
        rw [heq, mul_neg, mul_neg] at h1
        have h2 := congrArg (fun t => t + a * (b + c) + a * c) h1
        have hL : -(a * c) + a * (b + c) + a * c = a * (b + c) := by
          rw [add_comm (-(a * c)), add_assoc, add_left_neg, add_zero]
        have hR : -(a * (b + c)) + a * b + a * (b + c) + a * c = a * b + a * c := by
          rw [add_comm (-(a * (b + c))), add_assoc (a * b), add_left_neg, add_zero]
        rw [hL, hR] at h2
        exact h2
    · have hnb : 0 ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
      rcases le_total 0 (b + c) with hbc | hbc
      · have h1 : a * ((b + c) + -b) = a * (b + c) + a * (-b) := hnn (b + c) (-b) hbc hnb
        have heq : (b + c) + -b = c := by
          rw [add_comm b c, add_assoc, add_right_neg, add_zero]
        rw [heq, mul_neg] at h1
        have h2 := congrArg (fun t => t + a * b) h1
        rw [add_assoc, add_left_neg, add_zero, add_comm (a * c)] at h2
        exact h2.symm
      · have hnbc : 0 ≤ -(b + c) := by have := neg_le_neg hbc; rwa [neg_zero] at this
        have h1 : a * (-(b + c) + c) = a * (-(b + c)) + a * c := hnn (-(b + c)) c hnbc hc
        have heq : -(b + c) + c = -b := by
          rw [neg_add, add_assoc, add_left_neg, add_zero]
        rw [heq, mul_neg, mul_neg] at h1
        have h2 := congrArg (fun t => t + a * (b + c) + a * b) h1
        have hL : -(a * b) + a * (b + c) + a * b = a * (b + c) := by
          rw [add_comm (-(a * b)), add_assoc, add_left_neg, add_zero]
        have hR : -(a * (b + c)) + a * c + a * (b + c) + a * b = a * b + a * c := by
          rw [add_comm (-(a * (b + c))), add_assoc (a * c), add_left_neg, add_zero, add_comm]
        rw [hL, hR] at h2
        exact h2
    · have hnb : 0 ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
      have hnc : 0 ≤ -c := by have := neg_le_neg hc; rwa [neg_zero] at this
      have h1 := congrArg Neg.neg (hnn (-b) (-c) hnb hnc)
      rw [← neg_add, mul_neg, neg_neg, neg_add, mul_neg, mul_neg, neg_neg, neg_neg] at h1
      exact h1
  rcases le_total 0 x with hx | hx
  · exact hpos x y z hx
  · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have h1 := congrArg Neg.neg (hpos (-x) y z hnx)
    simpa only [neg_mul, neg_add, neg_neg] using h1

theorem right_distrib (x y z : Real) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_le_mul_of_nonneg_left {x y z : Real} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  have hdiff : 0 ≤ y + -x := by
    have := add_le_add_right h (-x); rwa [add_right_neg] at this
  have hprod : 0 ≤ z * (y + -x) := mul_nonneg hz hdiff
  rw [left_distrib, mul_neg] at hprod
  have := add_le_add_right hprod (z * x)
  rwa [zero_add, add_assoc, add_left_neg, add_zero] at this

theorem mul_le_mul_of_nonneg_right {x y z : Real} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_le_mul_of_nonneg_left h hz

theorem mul_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  rw [mulNonneg_eq_mul hx.1 hy.1]
  obtain ⟨a, ha0, hax⟩ := exists_rat_between hx
  obtain ⟨b, hb0, hby⟩ := exists_rat_between hy
  have ha : 0 < a := ofQ_lt_iff.mp ha0
  have hb : 0 < b := ofQ_lt_iff.mp hb0
  refine lt_iff_exists.mpr ⟨0, Or.inr ⟨a, b, ha.1, hb.1, ofQ_mem_iff.mpr hax, ofQ_mem_iff.mpr hby, (Q.mul_pos ha hb).1⟩, Q.lt_irrefl 0⟩

theorem mul_lt_mul_of_pos_left {x y z : Real} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  have hdiff : 0 < y + -x := by
    have := add_lt_add_right h (-x); rwa [add_right_neg] at this
  have hprod : 0 < z * (y + -x) := mul_pos hz hdiff
  rw [left_distrib, mul_neg] at hprod
  have := add_lt_add_right hprod (z * x)
  rwa [zero_add, add_assoc, add_left_neg, add_zero] at this

theorem mul_lt_mul_of_pos_right {x y z : Real} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_lt_mul_of_pos_left h hz

-- Multiplicative inverse on positive reals
def invPos (x : Real) (hx : 0 < x) : Real where
  L := fun q => q ≤ 0 ∨ ∃ r : Q, 0 < r ∧ ¬ x.L r ∧ q * r < 1
  nonempty := ⟨0, Or.inl (Q.le_refl 0)⟩
  bdd_above := by
    obtain ⟨a, ha0, hax⟩ := exists_rat_between hx
    have ha : 0 < a := ofQ_lt_iff.mp ha0
    refine ⟨Q.inv a, fun h => ?_⟩
    rcases h with hle | ⟨r, hr0, hnr, hlt⟩
    · exact (Q.not_le_iff_lt.mpr (Q.inv_pos ha)) hle
    · have har : a < r := lt_of_mem_of_not_mem (ofQ_mem_iff.mpr hax) hnr
      have h1 : 1 < Q.inv a * r := by
        have := Q.mul_lt_mul_of_pos_left har (Q.inv_pos ha)
        rwa [Q.inv_mul_cancel ha.2.symm] at this
      exact Q.lt_irrefl 1 (Q.lt_trans h1 hlt)
  down := fun p q hpq hq => by
    rcases hq with hq0 | ⟨r, hr0, hnr, hlt⟩
    · exact Or.inl (Q.le_trans hpq.1 hq0)
    · exact Or.inr ⟨r, hr0, hnr, Q.lt_trans (Q.mul_lt_mul_of_pos_right hpq hr0) hlt⟩
  no_max := fun p hp => by
    rcases hp with hp0 | ⟨r, hr0, hnr, hlt⟩
    · obtain ⟨u, hu⟩ := x.bdd_above
      have hu0 : 0 < u := lt_of_mem_of_not_mem (ofQ_mem_iff.mpr hx) hu
      refine ⟨Q.half (Q.inv u), Q.lt_of_le_of_lt hp0 (Q.mul_pos (Q.inv_pos hu0) (Q.inv_pos Q.zero_lt_two)),
        Or.inr ⟨u, hu0, hu, ?_⟩⟩
      show (Q.inv u * Q.inv 2) * u < 1
      rw [Q.mul_comm (Q.inv u), Q.mul_assoc, Q.inv_mul_cancel hu0.2.symm, Q.mul_one]
      have h12 : (1 : Q) < 2 := Q.lt_iff_rep.mpr (by unfold Q.repLt QRep.denInt; decide)
      have := Q.mul_lt_mul_of_pos_right h12 (Q.inv_pos Q.zero_lt_two)
      rwa [Q.one_mul, Q.mul_inv_cancel Q.zero_lt_two.2.symm] at this
    · obtain ⟨q', hlt1, hlt2⟩ := Q.dense hlt
      refine ⟨q' * Q.inv r, ?_, Or.inr ⟨r, hr0, hnr, ?_⟩⟩
      · have := Q.mul_lt_mul_of_pos_right hlt1 (Q.inv_pos hr0)
        rwa [Q.mul_assoc, Q.mul_inv_cancel hr0.2.symm, Q.mul_one] at this
      · rwa [Q.mul_assoc, Q.inv_mul_cancel hr0.2.symm, Q.mul_one]

open Classical in
noncomputable def inv (x : Real) : Real :=
  if hx : 0 < x then invPos x hx
  else if hnx : 0 < -x then -(invPos (-x) hnx)
  else 0

noncomputable def div (x y : Real) : Real := x * inv y
noncomputable instance : Div Real := ⟨div⟩

theorem invPos_pos {x : Real} (hx : 0 < x) : 0 < invPos x hx := by
  refine lt_iff_exists.mpr ⟨0, Or.inl (Q.le_refl 0), Q.lt_irrefl 0⟩

theorem mul_invPos_cancel {x : Real} (hx : 0 < x) : x * invPos x hx = 1 := by
  rw [mulNonneg_eq_mul hx.1 (invPos_pos hx).1]
  apply ext; intro q
  constructor
  · intro h
    rcases h with hq0 | ⟨a, b, ha0, hb0, ha, hb, hle⟩
    · exact Q.lt_trans hq0 Q.zero_lt_one
    · rcases hb with hb_le | ⟨r, hr0, hnr, hbr⟩
      · have hb_eq : b = 0 := Q.le_antisymm hb_le hb0
        rw [hb_eq, Q.mul_zero] at hle
        exact Q.lt_of_le_of_lt hle Q.zero_lt_one
      · have har : a < r := lt_of_mem_of_not_mem ha hnr
        have h1 : a * b ≤ r * b := Q.mul_le_mul_of_nonneg_right har.1 hb0
        rw [Q.mul_comm r b] at h1
        exact Q.lt_of_le_of_lt (Q.le_trans hle h1) hbr
  · intro hq1
    rcases Q.lt_trichotomy q 0 with hq0 | hq0 | hq0
    · exact Or.inl hq0
    · subst hq0
      obtain ⟨a, ha0, hax⟩ := exists_rat_between hx
      have ha : 0 < a := ofQ_lt_iff.mp ha0
      exact Or.inr ⟨a, 0, ha.1, Q.le_refl 0, ofQ_mem_iff.mpr hax, Or.inl (Q.le_refl 0), by rw [Q.mul_zero]; exact Q.le_refl 0⟩
    · -- 0 < q < 1. Choose eps > 0 such that a in x.L, r = a + eps not in x.L, and a / r > q (i.e. q * r < a)
      obtain ⟨a0, ha0_pos, ha0_x⟩ := exists_rat_between hx
      have ha0 : 0 < a0 := ofQ_lt_iff.mp ha0_pos
      -- Let delta = a0 * (1 - q) * inv (2 * q) > 0? Simpler: pick t with q < t < 1, then a / (a + eps) > q if eps < a0 * (1 - q) / q
      have h1mq : 0 < 1 - q := by
        have := Q.add_lt_add_right hq1 (-q); rwa [Q.add_right_neg] at this
      let eps := Q.half (a0 * (1 - q) * Q.inv q)
      have heps : 0 < eps := Q.mul_pos (Q.mul_pos (Q.mul_pos ha0 h1mq) (Q.inv_pos hq0)) (Q.inv_pos Q.zero_lt_two)
      obtain ⟨u0, hu0⟩ := x.bdd_above
      have hstep : ∃ a : Q, a0 ≤ a ∧ x.L a ∧ ¬ x.L (a + eps) := by
        refine Classical.byContradiction (fun hno => ?_)
        have hall : ∀ n : Nat, x.L (a0 + Q.ofNat n * eps) := by
          intro n
          induction n with
          | zero =>
            have : a0 + Q.ofNat 0 * eps = a0 := by
              change a0 + 0 * eps = a0; rw [Q.zero_mul, Q.add_zero]
            rw [this]; exact ofQ_mem_iff.mpr ha0_x
          | succ n ih =>
            refine Classical.byContradiction (fun hnot => hno ⟨a0 + Q.ofNat n * eps, ?_, ih, ?_⟩)
            · have hnn : 0 ≤ Q.ofNat n * eps := Q.mul_nonneg (Q.ofNat_le_ofNat.mpr (Nat.zero_le n)) heps.1
              have := Q.add_le_add_left hnn a0; rwa [Q.add_zero] at this
            · have heq : a0 + Q.ofNat (n + 1) * eps = a0 + Q.ofNat n * eps + eps := by
                rw [Q.ofNat_add, Q.right_distrib]
                have h1 : Q.ofNat 1 = (1 : Q) := rfl
                rw [h1, Q.one_mul, Q.add_assoc]
              rwa [← heq]
        obtain ⟨N, hN⟩ := Q.archimedean ((u0 - a0) * Q.inv eps)
        have h1 : u0 - a0 < Q.ofNat N * eps := by
          have := Q.mul_lt_mul_of_pos_right hN heps
          rwa [Q.mul_assoc, Q.inv_mul_cancel heps.2.symm, Q.mul_one] at this
        have h2 : u0 < a0 + Q.ofNat N * eps := by
          have := Q.add_lt_add_left h1 a0
          have hsub : a0 + (u0 - a0) = u0 := by
            show a0 + (u0 + -a0) = u0; rw [Q.add_comm u0 (-a0), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
          rwa [hsub] at this
        exact hu0 (x.down u0 _ h2 (hall N))
      obtain ⟨a, ha0a, ha, hna⟩ := hstep
      have ha_pos : 0 < a := Q.lt_of_lt_of_le ha0 ha0a
      have hq_inv : (q * Q.inv a) * (a + eps) < 1 := by
        rw [Q.left_distrib, Q.mul_assoc, Q.inv_mul_cancel ha_pos.2.symm, Q.mul_one]
        have heps_lt : eps < a0 * (1 - q) * Q.inv q := by
          have h2 := Q.add_lt_add_left heps eps
          rw [Q.add_zero] at h2
          change eps < Q.half _ + Q.half _ at h2
          rwa [Q.half_add_half] at h2
        have hqe : q * eps < a0 * (1 - q) := by
          have := Q.mul_lt_mul_of_pos_right heps_lt hq0
          rwa [Q.mul_assoc, Q.inv_mul_cancel hq0.2.symm, Q.mul_one, Q.mul_comm eps q] at this
        have hqe2 : q * eps < a * (1 - q) :=
          Q.lt_of_lt_of_le hqe (Q.mul_le_mul_of_nonneg_right ha0a h1mq.1)
        have hmul : q * Q.inv a * eps < 1 - q := by
          have := Q.mul_lt_mul_of_pos_right hqe2 (Q.inv_pos ha_pos)
          have hR : a * (1 - q) * Q.inv a = 1 - q := by
            rw [Q.mul_comm a (1 - q), Q.mul_assoc, Q.mul_inv_cancel ha_pos.2.symm, Q.mul_one]
          have hL : q * eps * Q.inv a = q * Q.inv a * eps := by
            rw [Q.mul_assoc, Q.mul_comm eps (Q.inv a), ← Q.mul_assoc]
          rwa [hR, hL] at this
        have hadd := Q.add_lt_add_left hmul q
        have hq1q : q + (1 - q) = 1 := by
          show q + (1 + -q) = 1; rw [Q.add_comm 1 (-q), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
        rwa [hq1q] at hadd
      refine Or.inr ⟨a, q * Q.inv a, ha_pos.1, Q.mul_nonneg hq0.1 (Q.inv_pos ha_pos).1, ha,
        Or.inr ⟨a + eps, Q.lt_trans ha_pos (by have := Q.add_lt_add_left heps a; rwa [Q.add_zero] at this), hna, hq_inv⟩, ?_⟩
      rw [Q.mul_comm q (Q.inv a), ← Q.mul_assoc, Q.mul_inv_cancel ha_pos.2.symm, Q.one_mul]
      exact Q.le_refl q

theorem inv_pos {x : Real} (hx : 0 < x) : 0 < inv x := by
  unfold inv; simp only [hx, ↓reduceDIte]; exact invPos_pos hx

theorem mul_inv_cancel {x : Real} (hx : x ≠ 0) : x * inv x = 1 := by
  rcases lt_trichotomy 0 x with hpos | hz | hneg
  · unfold inv; simp only [hpos, ↓reduceDIte]; exact mul_invPos_cancel hpos
  · exact absurd hz.symm hx
  · have hnot : ¬ (0 < x) := not_lt_iff_le.mpr hneg.1
    have hnx : 0 < -x := by have := neg_lt_neg hneg; rwa [neg_zero] at this
    unfold inv; simp only [hnot, hnx, ↓reduceDIte]
    rw [mul_neg, ← neg_mul]; exact mul_invPos_cancel hnx

theorem inv_mul_cancel {x : Real} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem ofQ_mul (r s : Q) : ofQ (r * s) = ofQ r * ofQ s := by
  have hnn : ∀ a b : Q, 0 ≤ a → 0 ≤ b → ofQ (a * b) = ofQ a * ofQ b := by
    intro a b ha hb
    rw [mulNonneg_eq_mul (ofQ_le_iff.mpr ha) (ofQ_le_iff.mpr hb)]
    apply ext; intro q
    constructor
    · intro hq
      rcases Q.lt_trichotomy q 0 with hq0 | hq0 | hq0
      · exact Or.inl hq0
      · subst hq0
        have hab : 0 < a * b := hq
        have ha_pos : 0 < a := by
          rcases Q.lt_trichotomy 0 a with h | h | h
          · exact h
          · rw [← h, Q.zero_mul] at hab; exact absurd hab (Q.lt_irrefl 0)
          · exact absurd ha (Q.not_le_iff_lt.mpr h)
        have hb_pos : 0 < b := by
          rcases Q.lt_trichotomy 0 b with h | h | h
          · exact h
          · rw [← h, Q.mul_zero] at hab; exact absurd hab (Q.lt_irrefl 0)
          · exact absurd hb (Q.not_le_iff_lt.mpr h)
        exact Or.inr ⟨0, 0, Q.le_refl 0, Q.le_refl 0, ha_pos, hb_pos, by rw [Q.zero_mul]; exact Q.le_refl 0⟩
      · have hab : 0 < a * b := Q.lt_trans hq0 hq
        have ha_pos : 0 < a := by
          rcases Q.lt_trichotomy 0 a with h | h | h
          · exact h
          · rw [← h, Q.zero_mul] at hab; exact absurd hab (Q.lt_irrefl 0)
          · exact absurd ha (Q.not_le_iff_lt.mpr h)
        have hb_pos : 0 < b := by
          rcases Q.lt_trichotomy 0 b with h | h | h
          · exact h
          · rw [← h, Q.mul_zero] at hab; exact absurd hab (Q.lt_irrefl 0)
          · exact absurd hb (Q.not_le_iff_lt.mpr h)
        obtain ⟨m, hqm, hmab⟩ := Q.dense hq
        have hlt_a : m * Q.inv b < a := by
          have := Q.mul_lt_mul_of_pos_right hmab (Q.inv_pos hb_pos)
          rwa [Q.mul_assoc, Q.mul_inv_cancel hb_pos.2.symm, Q.mul_one] at this
        obtain ⟨a', h1, ha'a⟩ := Q.dense hlt_a
        have ha'pos : 0 < a' := Q.lt_trans (Q.mul_pos (Q.lt_trans hq0 hqm) (Q.inv_pos hb_pos)) h1
        have hlt_b : q * Q.inv a' < b := by
          have hqa'b : q < a' * b := by
            have := Q.mul_lt_mul_of_pos_right h1 hb_pos
            rw [Q.mul_assoc, Q.inv_mul_cancel hb_pos.2.symm, Q.mul_one] at this
            exact Q.lt_trans hqm this
          have := Q.mul_lt_mul_of_pos_right hqa'b (Q.inv_pos ha'pos)
          rw [Q.mul_comm a' b, Q.mul_assoc, Q.mul_inv_cancel ha'pos.2.symm, Q.mul_one] at this
          exact this
        refine Or.inr ⟨a', q * Q.inv a', ha'pos.1, Q.mul_nonneg hq0.1 (Q.inv_pos ha'pos).1, ha'a, hlt_b, ?_⟩
        rw [Q.mul_comm q (Q.inv a'), ← Q.mul_assoc, Q.mul_inv_cancel ha'pos.2.symm, Q.one_mul]
        exact Q.le_refl q
    · intro h
      rcases h with hq0 | ⟨a', b', ha'0, hb'0, ha'a, hb'b, hle⟩
      · exact Q.lt_of_lt_of_le hq0 (Q.mul_nonneg ha hb)
      · have h1 : a' * b' ≤ a * b' := Q.mul_le_mul_of_nonneg_right ha'a.1 hb'0
        have h2 : a * b' < a * b := Q.mul_lt_mul_of_pos_left hb'b (Q.lt_of_le_of_lt ha'0 ha'a)
        exact Q.lt_of_le_of_lt (Q.le_trans hle h1) h2
  rcases Q.le_total 0 r with hr | hr <;> rcases Q.le_total 0 s with hs | hs
  · exact hnn r s hr hs
  · have hns : 0 ≤ -s := by
      have := Q.neg_le_neg hs; have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
      rwa [h0] at this
    have := congrArg Neg.neg (hnn r (-s) hr hns)
    rw [Q.mul_neg, ofQ_neg, neg_neg, ofQ_neg, mul_neg, neg_neg] at this; exact this
  · have hnr : 0 ≤ -r := by
      have := Q.neg_le_neg hr; have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
      rwa [h0] at this
    have := congrArg Neg.neg (hnn (-r) s hnr hs)
    rw [Q.neg_mul, ofQ_neg, neg_neg, ofQ_neg, neg_mul, neg_neg] at this; exact this
  · have hnr : 0 ≤ -r := by
      have := Q.neg_le_neg hr; have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
      rwa [h0] at this
    have hns : 0 ≤ -s := by
      have := Q.neg_le_neg hs; have h0 : -(0 : Q) = 0 := by rw [← Q.zero_add (-0), Q.add_right_neg]
      rwa [h0] at this
    have := hnn (-r) (-s) hnr hns
    rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, ofQ_neg, ofQ_neg, neg_mul, mul_neg, neg_neg] at this; exact this

-- Min, Max, Abs, Pow, Archimedean
open Classical in
noncomputable def min (x y : Real) : Real := if x ≤ y then x else y
open Classical in
noncomputable def max (x y : Real) : Real := if x ≤ y then y else x
open Classical in
noncomputable def abs (x : Real) : Real := if 0 ≤ x then x else -x

theorem min_le_left (x y : Real) : min x y ≤ x := by
  unfold min; split
  · exact le_refl x
  · rename_i h; exact (not_le_iff_lt.mp h).1

theorem min_le_right (x y : Real) : min x y ≤ y := by
  unfold min; split
  · assumption
  · exact le_refl y

theorem le_min {x y z : Real} (h1 : z ≤ x) (h2 : z ≤ y) : z ≤ min x y := by
  unfold min; split <;> assumption

theorem le_max_left (x y : Real) : x ≤ max x y := by
  unfold max; split
  · assumption
  · exact le_refl x

theorem le_max_right (x y : Real) : y ≤ max x y := by
  unfold max; split
  · exact le_refl y
  · rename_i h; exact (not_le_iff_lt.mp h).1

theorem max_le {x y z : Real} (h1 : x ≤ z) (h2 : y ≤ z) : max x y ≤ z := by
  unfold max; split <;> assumption

theorem abs_nonneg (x : Real) : 0 ≤ abs x := by
  unfold abs; split
  · assumption
  · rename_i h
    have h1 := neg_lt_neg (not_le_iff_lt.mp h); rw [neg_zero] at h1; exact h1.1

theorem abs_of_nonneg {x : Real} (hx : 0 ≤ x) : abs x = x := by
  unfold abs; simp only [hx, ↓reduceIte]

theorem abs_of_nonpos {x : Real} (hx : x ≤ 0) : abs x = -x := by
  unfold abs; split
  · rename_i h; have h0 : x = 0 := le_antisymm hx h; rw [h0, neg_zero]
  · rfl

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_neg (x : Real) : abs (-x) = abs x := by
  rcases le_total 0 x with hx | hx
  · have hnx : -x ≤ 0 := by have := neg_le_neg hx; rwa [neg_zero] at this
    rw [abs_of_nonneg hx, abs_of_nonpos hnx, neg_neg]
  · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    rw [abs_of_nonpos hx, abs_of_nonneg hnx]

theorem le_abs_self (x : Real) : x ≤ abs x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact le_refl x
  · rw [abs_of_nonpos hx]; exact le_trans hx (by have := neg_le_neg hx; rwa [neg_zero] at this)

theorem neg_le_abs_self (x : Real) : -x ≤ abs x := by
  rw [← abs_neg]; exact le_abs_self (-x)

theorem abs_le {x y : Real} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self x) h); rwa [neg_neg] at this
  · intro ⟨h1, h2⟩
    rcases le_total 0 x with hx | hx
    · rwa [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_add (x y : Real) : abs (x + y) ≤ abs x + abs y := by
  refine abs_le.mpr ⟨?_, add_le_add (le_abs_self x) (le_abs_self y)⟩
  rw [neg_add]
  have hx : -abs x ≤ x := by have := neg_le_neg (neg_le_abs_self x); rwa [neg_neg] at this
  have hy : -abs y ≤ y := by have := neg_le_neg (neg_le_abs_self y); rwa [neg_neg] at this
  exact add_le_add hx hy

theorem abs_sub_comm (x y : Real) : abs (x - y) = abs (y - x) := by
  rw [← abs_neg (x - y)]
  have : -(x - y) = y - x := by
    show -(x + -y) = y + -x; rw [neg_add, neg_neg, add_comm]
  rw [this]

theorem abs_mul (x y : Real) : abs (x * y) = abs x * abs y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · have hny : 0 ≤ -y := by have := neg_le_neg hy; rwa [neg_zero] at this
    have hxy : x * y ≤ 0 := by
      have := mul_nonneg hx hny; rw [mul_neg] at this
      have h1 := neg_le_neg this; rwa [neg_neg, neg_zero] at h1
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hxy, mul_neg]
  · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have hxy : x * y ≤ 0 := by
      have := mul_nonneg hnx hy; rw [neg_mul] at this
      have h1 := neg_le_neg this; rwa [neg_neg, neg_zero] at h1
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hxy, neg_mul]
  · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have hny : 0 ≤ -y := by have := neg_le_neg hy; rwa [neg_zero] at this
    have hxy : 0 ≤ x * y := by
      have := mul_nonneg hnx hny; rwa [neg_mul, mul_neg, neg_neg] at this
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hxy, neg_mul, mul_neg, neg_neg]

theorem abs_eq_zero {x : Real} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hle : abs x ≤ 0 := h ▸ le_refl 0
    have h1 := abs_le.mp hle
    rw [neg_zero] at h1
    exact le_antisymm h1.2 h1.1
  · intro h; rw [h]; exact abs_zero

theorem archimedean (x : Real) : ∃ n : Nat, x < ofNat n := by
  obtain ⟨u, hu⟩ := x.bdd_above
  obtain ⟨n, hn⟩ := Q.archimedean u
  exact ⟨n, lt_iff_exists.mpr ⟨u, hn, hu⟩⟩

noncomputable def pow (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => pow x n * x

theorem pow_zero (x : Real) : pow x 0 = 1 := rfl
theorem pow_succ (x : Real) (n : Nat) : pow x (n + 1) = pow x n * x := rfl
theorem pow_one (x : Real) : pow x 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : Real) (m n : Nat) : pow x (m + n) = pow x m * pow x n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (x : Real) (m n : Nat) : pow x (m * n) = pow (pow x m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem ofQ_pow (r : Q) (n : Nat) : ofQ (Q.pow r n) = pow (ofQ r) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Q.pow_succ, pow_succ, ofQ_mul, ih]

theorem pow_nonneg {x : Real} (hx : 0 ≤ x) (n : Nat) : 0 ≤ pow x n := by
  induction n with
  | zero => exact ofQ_le_iff.mpr Q.zero_lt_one.1
  | succ n ih => exact mul_nonneg ih hx

theorem pow_pos {x : Real} (hx : 0 < x) (n : Nat) : 0 < pow x n := by
  induction n with
  | zero => exact ofQ_lt_iff.mpr Q.zero_lt_one
  | succ n ih => exact mul_pos ih hx

theorem pow_le_pow_left {x y : Real} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : pow x n ≤ pow y n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx) (mul_le_mul_of_nonneg_left hxy (pow_nonneg hy n))

theorem pow_lt_pow_left {x y : Real} (hx : 0 ≤ x) (hxy : x < y) {n : Nat} (hn : 0 < n) :
    pow x n < pow y n := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n with
    | zero => rw [pow_one, pow_one]; exact hxy
    | succ m ih =>
      have hy : 0 < y := lt_of_le_of_lt hx hxy
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ih.1 hx) (mul_lt_mul_of_pos_left hxy (pow_pos hy (m + 1)))

theorem pow_le_pow_right_of_ge_one {x : Real} (hx1 : 1 ≤ x) {m n : Nat} (h : m ≤ n) :
    pow x m ≤ pow x n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  clear h; rw [pow_add]
  have hk : 1 ≤ pow x k := by
    induction k with
    | zero => exact le_refl 1
    | succ k ih =>
      rw [pow_succ]
      have h01 : (0 : Real) ≤ 1 := ofQ_le_iff.mpr Q.zero_lt_one.1
      calc (1 : Real) = 1 * 1 := (one_mul 1).symm
        _ ≤ pow x k * 1 := mul_le_mul_of_nonneg_right ih h01
        _ ≤ pow x k * x := mul_le_mul_of_nonneg_left hx1 (le_trans h01 ih)
  have h01 : (0 : Real) ≤ 1 := ofQ_le_iff.mpr Q.zero_lt_one.1
  calc pow x m = pow x m * 1 := (mul_one _).symm
    _ ≤ pow x m * pow x k := mul_le_mul_of_nonneg_left hk (pow_nonneg (le_trans h01 hx1) m)

theorem pow_lt_pow_right_of_lt_one {x : Real} (hx0 : 0 < x) (hx1 : x < 1) {m n : Nat} (h : m < n) :
    pow x n < pow x m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  clear h; rw [pow_add]
  have hk : pow x (k + 1) < 1 := by
    induction k with
    | zero => rw [pow_one]; exact hx1
    | succ k ih =>
      rw [pow_succ]
      calc pow x (k + 1) * x < 1 * x := mul_lt_mul_of_pos_right ih hx0
        _ = x := one_mul x
        _ < 1 := hx1
  calc pow x m * pow x (k + 1) < pow x m * 1 := mul_lt_mul_of_pos_left hk (pow_pos hx0 m)
    _ = pow x m := mul_one _

-- Cauchy completeness of Real (proving (Real, |·|) is a Banach space)
def IsCauchy (a : Nat → Real) : Prop :=
  ∀ eps : Real, 0 < eps → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (a m - a n) < eps

def TendsTo (a : Nat → Real) (L : Real) : Prop :=
  ∀ eps : Real, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (a n - L) < eps

theorem cauchy_bounded {a : Nat → Real} (hc : IsCauchy a) :
    ∃ M : Real, ∀ n : Nat, abs (a n) ≤ M := by
  obtain ⟨N, hN⟩ := hc 1 (ofQ_lt_iff.mpr Q.zero_lt_one)
  have hfin : ∀ k : Nat, ∃ B : Real, ∀ j : Nat, j ≤ k → abs (a j) ≤ B := by
    intro k
    induction k with
    | zero => exact ⟨abs (a 0), fun j hj => by
        have h0 : j = 0 := Nat.le_zero.mp hj
        rw [h0]; exact le_refl _⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (abs (a (k + 1))), fun j hj => ?_⟩
      by_cases hjk : j ≤ k
      · exact le_trans (hB j hjk) (le_max_left _ _)
      · have : j = k + 1 := by omega
        rw [this]; exact le_max_right _ _
  obtain ⟨B, hB⟩ := hfin N
  refine ⟨max B (abs (a N) + 1), fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact le_trans (hB n hn) (le_max_left _ _)
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    have htri : abs (a n) ≤ abs (a n - a N) + abs (a N) := by
      have : a n = (a n - a N) + a N := by
        show a n = (a n + -a N) + a N; rw [add_assoc, add_left_neg, add_zero]
      conv => lhs; rw [this]
      exact abs_add _ _
    have hle : abs (a n) ≤ abs (a N) + 1 := by
      rw [add_comm (abs (a N))]
      exact le_trans htri (add_le_add_right hdiff.1 _)
    exact le_trans hle (le_max_right _ _)

theorem cauchy_converges {a : Nat → Real} (hc : IsCauchy a) : ∃ L : Real, TendsTo a L := by
  obtain ⟨M, hM⟩ := cauchy_bounded hc
  have hlow : ∀ n, ∃ m, ∀ x, (∃ k, n ≤ k ∧ x = a k) → m ≤ x :=
    fun n => ⟨-M, fun x ⟨k, _, hxk⟩ => by rw [hxk]; exact (abs_le.mp (hM k)).1⟩
  have hne : ∀ n, ∃ x, (∃ k, n ≤ k ∧ x = a k) := fun n => ⟨a n, n, Nat.le_refl n, rfl⟩
  let b : Nat → Real := fun n => inf (fun x => ∃ k, n ≤ k ∧ x = a k) (hne n) (hlow n)
  have hb_bdd : ∃ U, ∀ y, (∃ n, y = b n) → y ≤ U :=
    ⟨M, fun y ⟨n, hyn⟩ => by rw [hyn]; exact le_trans (inf_le ⟨n, Nat.le_refl n, rfl⟩) (abs_le.mp (hM n)).2⟩
  let L : Real := sup (fun y => ∃ n, y = b n) ⟨b 0, 0, rfl⟩ hb_bdd
  refine ⟨L, fun eps heps => ?_⟩
  have h3 : (0 : Real) < 3 := ofQ_lt_iff.mpr (Q.lt_iff_rep.mpr (by unfold Q.repLt QRep.denInt; decide))
  let e3 := eps * inv 3
  have he3 : 0 < e3 := mul_pos heps (inv_pos h3)
  have h3e3 : e3 + e3 + e3 = eps := by
    show eps * inv 3 + eps * inv 3 + eps * inv 3 = eps
    have h111 : (1 : Real) + 1 + 1 = 3 := by
      change ofQ 1 + ofQ 1 + ofQ 1 = ofQ 3
      rw [← ofQ_add, ← ofQ_add]
      apply congrArg ofQ
      apply Quotient.sound; change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    calc eps * inv 3 + eps * inv 3 + eps * inv 3
        = eps * (inv 3 + inv 3 + inv 3) := by rw [left_distrib, left_distrib]
      _ = eps * ((1 + 1 + 1) * inv 3) := by rw [right_distrib, right_distrib, one_mul]
      _ = eps * (3 * inv 3) := by rw [h111]
      _ = eps * 1 := by rw [mul_inv_cancel h3.2.symm]
      _ = eps := mul_one eps
  obtain ⟨N, hN⟩ := hc e3 he3
  -- For all k >= N, a N - e3 <= a k <= a N + e3, so a N - e3 <= b n <= a N + e3 for all n >= N
  -- Also b is monotone increasing, so b n <= L <= a N + e3 and a N - e3 <= b N <= L
  have hb_mono : ∀ m n, m ≤ n → b m ≤ b n := by
    intro m n hmn
    exact le_inf (fun x ⟨k, hnk, hxk⟩ => inf_le ⟨k, Nat.le_trans hmn hnk, hxk⟩)
  have hL_ge : a N - e3 ≤ L := by
    have h1 : a N - e3 ≤ b N := le_inf (fun x ⟨k, hk, hxk⟩ => by
      rw [hxk]
      have hd := (abs_le.mp (hN k N hk (Nat.le_refl N)).1).1
      have := add_le_add_right hd (a N)
      rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero, add_comm (-e3)] at this
      exact this)
    exact le_trans h1 (le_sup ⟨N, rfl⟩)
  have hL_le : L ≤ a N + e3 := by
    refine sup_le (fun y ⟨n, hyn⟩ => ?_)
    rw [hyn]
    have hmax : b n ≤ b (Nat.max n N) := hb_mono n (Nat.max n N) (Nat.le_max_left n N)
    have hle_a : b (Nat.max n N) ≤ a (Nat.max n N) := inf_le ⟨Nat.max n N, Nat.le_refl _, rfl⟩
    have hd := (abs_le.mp (hN (Nat.max n N) N (Nat.le_max_right n N) (Nat.le_refl N)).1).2
    have h2 : a (Nat.max n N) ≤ a N + e3 := by
      have := add_le_add_right hd (a N)
      rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero, add_comm e3] at this
      exact this
    exact le_trans (le_trans hmax hle_a) h2
  refine ⟨N, fun n hn => ?_⟩
  have h1 : abs (a n - a N) < e3 := hN n N hn (Nat.le_refl N)
  have h2 : abs (a N - L) ≤ e3 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := add_le_add_left (neg_le_neg hL_le) (a N)
      rw [neg_add, ← add_assoc, add_right_neg, zero_add] at this
      exact this
    · have := add_le_add_left (neg_le_neg hL_ge) (a N)
      show a N + -L ≤ e3
      have hsub : a N + -(a N - e3) = e3 := by
        show a N + -(a N + -e3) = e3; rw [neg_add, neg_neg, ← add_assoc, add_right_neg, zero_add]
      rwa [hsub] at this
  have htri : abs (a n - L) ≤ abs (a n - a N) + abs (a N - L) := by
    have heq : a n - L = (a n - a N) + (a N - L) := by
      show a n + -L = (a n + -a N) + (a N + -L)
      rw [add_assoc, ← add_assoc (-a N), add_left_neg, zero_add]
    rw [heq]; exact abs_add _ _
  have hlt : abs (a n - L) < e3 + e3 := lt_of_le_of_lt htri (add_lt_add_right h1 _ |> fun h => lt_of_lt_of_le h (add_le_add_left h2 _))
  have h23 : e3 + e3 < eps := by
    rw [← h3e3]
    have := add_lt_add_left he3 (e3 + e3); rwa [add_zero] at this
  exact lt_trans hlt h23

/-! ### Real Exponentiation `rpow` (Dedekind-Cut Construction) -/

theorem one_pow (n : Nat) : pow (1 : Real) n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, mul_one]

theorem q_one_pow (n : Nat) : Q.pow (1 : Q) n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Q.pow_succ, ih, Q.mul_one]

theorem pow_le_one_of_le_one {x : Real} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) : pow x n ≤ 1 := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    rw [pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right ih hx0) (by rw [one_mul]; exact hx1)

-- For x >= 1, α > 0: L = { q | q <= 0 ∨ ∃ a b, b > 0 ∧ a/b < α ∧ q^b < x^a }
def rpowGeOne (x α : Real) (hx : 1 ≤ x) (hα : 0 < α) : Real where
  L := fun q => q ≤ 0 ∨ ∃ a b : Nat, 0 < b ∧ ofQ (Q.ofNat a / Q.ofNat b) < α ∧ ofQ (Q.pow q b) < pow x a
  nonempty := ⟨0, Or.inl (Q.le_refl 0)⟩
  bdd_above := by
    obtain ⟨N, hN⟩ := archimedean x
    obtain ⟨M, hM⟩ := archimedean α
    have hN1 : (1 : Real) ≤ ofNat N := le_trans hx hN.1
    have hN1q : (1 : Q) ≤ Q.ofNat N := ofQ_le_iff.mp hN1
    have hN0q : (0 : Q) ≤ Q.ofNat N := Q.le_trans Q.zero_lt_one.1 hN1q
    refine ⟨Q.pow (Q.ofNat N) M, fun h => ?_⟩
    rcases h with hle | ⟨a, b, hb, hab, hpow⟩
    · have hpos : (0 : Q) < Q.pow (Q.ofNat N) M := Q.pow_pos (Q.lt_of_lt_of_le Q.zero_lt_one hN1q) M
      exact (Q.not_le_iff_lt.mpr hpos) hle
    · have habM : Q.ofNat a / Q.ofNat b < Q.ofNat M := ofQ_lt_iff.mp (lt_trans hab hM)
      have hb_pos : (0 : Q) < Q.ofNat b := Q.ofNat_lt_ofNat.mpr hb
      have ha_lt_Mb : Q.ofNat a < Q.ofNat M * Q.ofNat b := by
        have := Q.mul_lt_mul_of_pos_right habM hb_pos
        change (Q.ofNat a * Q.inv (Q.ofNat b)) * Q.ofNat b < Q.ofNat M * Q.ofNat b at this
        rwa [Q.mul_assoc, Q.inv_mul_cancel hb_pos.2.symm, Q.mul_one] at this
      have ha_lt_nat : a < M * b := by
        rw [← Q.ofNat_mul] at ha_lt_Mb
        exact Q.ofNat_lt_ofNat.mp ha_lt_Mb
      have h1 : pow x a ≤ pow (ofNat N) a := pow_le_pow_left (le_trans (ofQ_le_iff.mpr Q.zero_lt_one.1) hx) hN.1 a
      have h2 : pow (ofNat N) a ≤ pow (ofNat N) (M * b) := pow_le_pow_right_of_ge_one hN1 (Nat.le_of_lt ha_lt_nat)
      have h3 : ofQ (Q.pow (Q.pow (Q.ofNat N) M) b) = pow (ofNat N) (M * b) := by
        rw [← Q.pow_mul, ofQ_pow]; rfl
      rw [h3] at hpow
      exact lt_irrefl _ (lt_of_lt_of_le hpow (le_trans h1 h2))
  down := fun p q hpq hq => by
    rcases hq with hq0 | ⟨a, b, hb, hab, hpow⟩
    · exact Or.inl (Q.le_trans hpq.1 hq0)
    · rcases Q.le_total p 0 with hp0 | hp0
      · exact Or.inl hp0
      · exact Or.inr ⟨a, b, hb, hab, lt_trans (ofQ_lt_iff.mpr (Q.pow_lt_pow_left hp0 hpq hb)) hpow⟩
  no_max := fun p hp => by
    rcases hp with hp0 | ⟨a, b, hb, hab, hpow⟩
    · -- p <= 0: pick q = 1/2 > 0, with a = 0, b = 1: 0/1 = 0 < α and (1/2)^1 < 1 = x^0
      refine ⟨Q.inv 2, Q.lt_of_le_of_lt hp0 (Q.inv_pos Q.zero_lt_two), Or.inr ⟨0, 1, Nat.zero_lt_one, ?_, ?_⟩⟩
      · have h0 : Q.ofNat 0 / Q.ofNat 1 = 0 := by
          change 0 * Q.inv 1 = 0; rw [Q.zero_mul]
        rw [h0]; exact hα
      · rw [Q.pow_one, pow_zero]
        apply ofQ_lt_iff.mpr
        have h12 : (1 : Q) < 2 := Q.lt_iff_rep.mpr (by unfold Q.repLt QRep.denInt; decide)
        have := Q.mul_lt_mul_of_pos_right h12 (Q.inv_pos Q.zero_lt_two)
        rwa [Q.one_mul, Q.mul_inv_cancel Q.zero_lt_two.2.symm] at this
    · rcases Q.le_total p 0 with hp0 | hp0
      · refine ⟨Q.inv 2, Q.lt_of_le_of_lt hp0 (Q.inv_pos Q.zero_lt_two), Or.inr ⟨0, 1, Nat.zero_lt_one, ?_, ?_⟩⟩
        · have h0 : Q.ofNat 0 / Q.ofNat 1 = 0 := by change 0 * Q.inv 1 = 0; rw [Q.zero_mul]
          rw [h0]; exact hα
        · rw [Q.pow_one, pow_zero]
          apply ofQ_lt_iff.mpr
          have h12 : (1 : Q) < 2 := Q.lt_iff_rep.mpr (by unfold Q.repLt QRep.denInt; decide)
          have := Q.mul_lt_mul_of_pos_right h12 (Q.inv_pos Q.zero_lt_two)
          rwa [Q.one_mul, Q.mul_inv_cancel Q.zero_lt_two.2.symm] at this
      · by_cases hpz : p = 0
        · rw [hpz]
          refine ⟨Q.inv 2, Q.inv_pos Q.zero_lt_two, Or.inr ⟨0, 1, Nat.zero_lt_one, ?_, ?_⟩⟩
          · have h0 : Q.ofNat 0 / Q.ofNat 1 = 0 := by change 0 * Q.inv 1 = 0; rw [Q.zero_mul]
            rw [h0]; exact hα
          · rw [Q.pow_one, pow_zero]
            apply ofQ_lt_iff.mpr
            have h12 : (1 : Q) < 2 := Q.lt_iff_rep.mpr (by unfold Q.repLt QRep.denInt; decide)
            have := Q.mul_lt_mul_of_pos_right h12 (Q.inv_pos Q.zero_lt_two)
            rwa [Q.one_mul, Q.mul_inv_cancel Q.zero_lt_two.2.symm] at this
        · have hp_pos : 0 < p := ⟨hp0, fun h => hpz h.symm⟩
          obtain ⟨r, hpr, hrx⟩ := exists_rat_between hpow
          have hpr_q : Q.pow p b < r := ofQ_lt_iff.mp hpr
          have hp_pow_pos : 0 < Q.pow p b := Q.pow_pos hp_pos b
          have hM : 1 < r * Q.inv (Q.pow p b) := by
            have := Q.mul_lt_mul_of_pos_right hpr_q (Q.inv_pos hp_pow_pos)
            rwa [Q.mul_inv_cancel hp_pow_pos.2.symm] at this
          obtain ⟨u, h1u, hub⟩ := Q.exists_gt_one_pow_lt (r * Q.inv (Q.pow p b)) hM b
          refine ⟨p * u, ?_, Or.inr ⟨a, b, hb, hab, ?_⟩⟩
          · have := Q.mul_lt_mul_of_pos_left h1u hp_pos; rwa [Q.mul_one] at this
          · rw [Q.mul_pow]
            have hlt : Q.pow p b * Q.pow u b < r := by
              have := Q.mul_lt_mul_of_pos_left hub hp_pow_pos
              rwa [Q.mul_comm r, ← Q.mul_assoc, Q.mul_inv_cancel hp_pow_pos.2.symm, Q.one_mul] at this
            exact lt_trans (ofQ_lt_iff.mpr hlt) hrx

-- For 0 < x < 1, α > 0: L = { q | q <= 0 ∨ ∃ a b, b > 0 ∧ α < a/b ∧ q^b < x^a }
def rpowLtOne (x α : Real) (hx0 : 0 < x) (hx1 : x < 1) (_hα : 0 < α) : Real where
  L := fun q => q ≤ 0 ∨ ∃ a b : Nat, 0 < b ∧ α < ofQ (Q.ofNat a / Q.ofNat b) ∧ ofQ (Q.pow q b) < pow x a
  nonempty := ⟨0, Or.inl (Q.le_refl 0)⟩
  bdd_above := by
    refine ⟨1, fun h => ?_⟩
    rcases h with hle | ⟨a, b, _, _, hpow⟩
    · exact (Q.not_le_iff_lt.mpr Q.zero_lt_one) hle
    · rw [q_one_pow b] at hpow
      exact lt_irrefl 1 (lt_of_lt_of_le hpow (pow_le_one_of_le_one hx0.1 hx1.1 a))
  down := fun p q hpq hq => by
    rcases hq with hq0 | ⟨a, b, hb, hab, hpow⟩
    · exact Or.inl (Q.le_trans hpq.1 hq0)
    · rcases Q.le_total p 0 with hp0 | hp0
      · exact Or.inl hp0
      · exact Or.inr ⟨a, b, hb, hab, lt_trans (ofQ_lt_iff.mpr (Q.pow_lt_pow_left hp0 hpq hb)) hpow⟩
  no_max := fun p hp => by
    have hzero : ∃ q : Q, 0 < q ∧ ∃ a b : Nat, 0 < b ∧ α < ofQ (Q.ofNat a / Q.ofNat b) ∧ ofQ (Q.pow q b) < pow x a := by
      obtain ⟨M, hM⟩ := archimedean α
      have hpow_pos : 0 < pow x M := pow_pos hx0 M
      obtain ⟨q, hq0, hqx⟩ := exists_rat_between hpow_pos
      refine ⟨q, ofQ_lt_iff.mp hq0, M, 1, Nat.zero_lt_one, ?_, by rw [Q.pow_one]; exact hqx⟩
      have hM1 : Q.ofNat M / Q.ofNat 1 = Q.ofNat M := by
        change Q.ofNat M * Q.inv 1 = Q.ofNat M
        have h1 : Q.inv (1 : Q) = 1 := by
          have := Q.mul_inv_cancel Q.zero_lt_one.2.symm; rwa [Q.one_mul] at this
        rw [h1, Q.mul_one]
      rw [hM1]; exact hM
    rcases hp with hp0 | ⟨a, b, hb, hab, hpow⟩
    · obtain ⟨q, hq0, hq⟩ := hzero
      exact ⟨q, Q.lt_of_le_of_lt hp0 hq0, Or.inr hq⟩
    · rcases Q.le_total p 0 with hp0 | hp0
      · obtain ⟨q, hq0, hq⟩ := hzero
        exact ⟨q, Q.lt_of_le_of_lt hp0 hq0, Or.inr hq⟩
      · by_cases hpz : p = 0
        · rw [hpz]
          obtain ⟨q, hq0, hq⟩ := hzero
          exact ⟨q, hq0, Or.inr hq⟩
        · have hp_pos : 0 < p := ⟨hp0, fun h => hpz h.symm⟩
          obtain ⟨r, hpr, hrx⟩ := exists_rat_between hpow
          have hpr_q : Q.pow p b < r := ofQ_lt_iff.mp hpr
          have hp_pow_pos : 0 < Q.pow p b := Q.pow_pos hp_pos b
          have hM : 1 < r * Q.inv (Q.pow p b) := by
            have := Q.mul_lt_mul_of_pos_right hpr_q (Q.inv_pos hp_pow_pos)
            rwa [Q.mul_inv_cancel hp_pow_pos.2.symm] at this
          obtain ⟨u, h1u, hub⟩ := Q.exists_gt_one_pow_lt (r * Q.inv (Q.pow p b)) hM b
          refine ⟨p * u, ?_, Or.inr ⟨a, b, hb, hab, ?_⟩⟩
          · have := Q.mul_lt_mul_of_pos_left h1u hp_pos; rwa [Q.mul_one] at this
          · rw [Q.mul_pow]
            have hlt : Q.pow p b * Q.pow u b < r := by
              have := Q.mul_lt_mul_of_pos_left hub hp_pow_pos
              rwa [Q.mul_comm r, ← Q.mul_assoc, Q.mul_inv_cancel hp_pow_pos.2.symm, Q.one_mul] at this
            exact lt_trans (ofQ_lt_iff.mpr hlt) hrx

open Classical in
noncomputable def rpow (x α : Real) : Real :=
  if hα : 0 < α then
    if hx1 : 1 ≤ x then rpowGeOne x α hx1 hα
    else if hx0 : 0 < x then rpowLtOne x α hx0 (not_le_iff_lt.mp hx1) hα
    else 0
  else 0

-- Key rpow lemmas
theorem rpow_nonneg (x α : Real) : 0 ≤ rpow x α := by
  unfold rpow
  split
  · split
    · intro q hq; exact Or.inl hq.1
    · split
      · intro q hq; exact Or.inl hq.1
      · exact le_refl 0
  · exact le_refl 0

theorem rpow_ge_one {x α : Real} (hx : 1 ≤ x) (hα : 0 < α) : 1 ≤ rpow x α := by
  unfold rpow; simp only [hα, hx, ↓reduceDIte]
  intro q hq
  rcases Q.le_total q 0 with hq0 | hq0
  · exact Or.inl hq0
  · refine Or.inr ⟨0, 1, Nat.zero_lt_one, ?_, ?_⟩
    · have h0 : Q.ofNat 0 / Q.ofNat 1 = 0 := by change 0 * Q.inv 1 = 0; rw [Q.zero_mul]
      rw [h0]; exact hα
    · rw [Q.pow_one, pow_zero]; exact ofQ_lt_iff.mpr hq

theorem rpow_le_one {x α : Real} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hα : 0 < α) : rpow x α ≤ 1 := by
  unfold rpow; simp only [hα, ↓reduceDIte]
  by_cases h1 : 1 ≤ x
  · have hxeq : x = 1 := le_antisymm hx1 h1
    simp only [h1, ↓reduceDIte]
    intro q hq
    rcases hq with hq0 | ⟨a, b, hb, _, hpow⟩
    · exact Q.lt_of_le_of_lt hq0 Q.zero_lt_one
    · rw [hxeq, one_pow a] at hpow
      have hqlt : Q.pow q b < 1 := ofQ_lt_iff.mp hpow
      refine Q.not_le_iff_lt.mp (fun h1q => ?_)
      have hge : 1 ≤ Q.pow q b := by
        rw [← q_one_pow b]; exact Q.pow_le_pow_left Q.zero_lt_one.1 h1q b
      exact (Q.not_lt_iff_le.mpr hge) hqlt
  · simp only [h1, ↓reduceDIte]
    by_cases hpos : 0 < x
    · simp only [hpos, ↓reduceDIte]
      intro q hq
      rcases hq with hq0 | ⟨a, b, hb, _, hpow⟩
      · exact Q.lt_of_le_of_lt hq0 Q.zero_lt_one
      · have hqlt : Q.pow q b < 1 := ofQ_lt_iff.mp (lt_of_lt_of_le hpow (pow_le_one_of_le_one hx0 hx1 a))
        refine Q.not_le_iff_lt.mp (fun h1q => ?_)
        have hge : 1 ≤ Q.pow q b := by
          rw [← q_one_pow b]; exact Q.pow_le_pow_left Q.zero_lt_one.1 h1q b
        exact (Q.not_lt_iff_le.mpr hge) hqlt
    · simp only [hpos, ↓reduceDIte]; exact ofQ_le_iff.mpr Q.zero_lt_one.1

theorem rpow_one {α : Real} (hα : 0 < α) : rpow 1 α = 1 :=
  le_antisymm (rpow_le_one (ofQ_le_iff.mpr Q.zero_lt_one.1) (le_refl 1) hα) (rpow_ge_one (le_refl 1) hα)

theorem rpow_mono_base {x y α : Real} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hα : 0 < α) :
    rpow x α ≤ rpow y α := by
  by_cases hy1 : 1 ≤ y
  · by_cases hx1 : 1 ≤ x
    · unfold rpow; simp only [hα, hx1, hy1, ↓reduceDIte]
      intro q hq
      rcases hq with hq0 | ⟨a, b, hb, hab, hpow⟩
      · exact Or.inl hq0
      · exact Or.inr ⟨a, b, hb, hab, lt_of_lt_of_le hpow (pow_le_pow_left hx0 hxy a)⟩
    · exact le_trans (rpow_le_one hx0 (not_le_iff_lt.mp hx1).1 hα) (rpow_ge_one hy1 hα)
  · have hx1 : ¬ (1 ≤ x) := fun h => hy1 (le_trans h hxy)
    unfold rpow; simp only [hα, hx1, hy1, ↓reduceDIte]
    by_cases hxpos : 0 < x
    · have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
      simp only [hxpos, hypos, ↓reduceDIte]
      intro q hq
      rcases hq with hq0 | ⟨a, b, hb, hab, hpow⟩
      · exact Or.inl hq0
      · exact Or.inr ⟨a, b, hb, hab, lt_of_lt_of_le hpow (pow_le_pow_left hx0 hxy a)⟩
    · simp only [hxpos, ↓reduceDIte]
      split
      · intro q hq; exact Or.inl hq.1
      · exact le_refl 0

-- Key lemma for E1 & E3: 0 < x < 1, 0 < y < 1, 1/m <= α, x <= y^m  ==>  rpow x α <= y
theorem rpow_le_of_le_pow_small {x y α : Real} {m : Nat}
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hm : 0 < m) (hα : ofQ (Q.inv (Q.ofNat m)) ≤ α) (hxy : x ≤ pow y m) :
    rpow x α ≤ y := by
  have hα_pos : 0 < α := lt_of_lt_of_le (ofQ_lt_iff.mpr (Q.inv_pos (Q.ofNat_lt_ofNat.mpr hm))) hα
  have hx1not : ¬ (1 ≤ x) := not_le_iff_lt.mpr hx1
  unfold rpow; simp only [hα_pos, hx1not, hx0, ↓reduceDIte]
  intro q hq
  rcases hq with hq0 | ⟨a, b, hb, hab, hpow⟩
  · exact ofQ_mem_iff.mpr (lt_of_le_of_lt (ofQ_le_iff.mpr hq0) hy0)
  · rcases Q.le_total q 0 with hq0 | hq0
    · exact ofQ_mem_iff.mpr (lt_of_le_of_lt (ofQ_le_iff.mpr hq0) hy0)
    · have hinv_lt : Q.inv (Q.ofNat m) < Q.ofNat a / Q.ofNat b :=
        ofQ_lt_iff.mp (lt_of_le_of_lt hα hab)
      have hm_pos : (0 : Q) < Q.ofNat m := Q.ofNat_lt_ofNat.mpr hm
      have hb_pos : (0 : Q) < Q.ofNat b := Q.ofNat_lt_ofNat.mpr hb
      have hb_lt_ma : Q.ofNat b < Q.ofNat m * Q.ofNat a := by
        have h1 := Q.mul_lt_mul_of_pos_right hinv_lt (Q.mul_pos hm_pos hb_pos)
        have hL : Q.inv (Q.ofNat m) * (Q.ofNat m * Q.ofNat b) = Q.ofNat b := by
          rw [← Q.mul_assoc, Q.inv_mul_cancel hm_pos.2.symm, Q.one_mul]
        have hR : (Q.ofNat a / Q.ofNat b) * (Q.ofNat m * Q.ofNat b) = Q.ofNat m * Q.ofNat a := by
          show (Q.ofNat a * Q.inv (Q.ofNat b)) * (Q.ofNat m * Q.ofNat b) = Q.ofNat m * Q.ofNat a
          rw [Q.mul_comm (Q.ofNat m) (Q.ofNat b), Q.mul_assoc, ← Q.mul_assoc (Q.inv (Q.ofNat b)),
              Q.inv_mul_cancel hb_pos.2.symm, Q.one_mul, Q.mul_comm]
        rwa [hL, hR] at h1
      have hnat : b < m * a := by
        rw [← Q.ofNat_mul] at hb_lt_ma; exact Q.ofNat_lt_ofNat.mp hb_lt_ma
      have h1 : pow x a ≤ pow y (m * a) := by
        rw [pow_mul]; exact pow_le_pow_left hx0.1 hxy a
      have h2 : pow y (m * a) < pow y b := pow_lt_pow_right_of_lt_one hy0 hy1 hnat
      have hqb : pow (ofQ q) b < pow y b := by
        rw [← ofQ_pow]; exact lt_trans (lt_of_lt_of_le hpow h1) h2
      refine ofQ_mem_iff.mpr (not_le_iff_lt.mp (fun hyq => ?_))
      exact lt_irrefl _ (lt_of_lt_of_le hqb (pow_le_pow_left hy0.1 hyq b))

-- Key lemma for E5: 1 <= x, 1 <= y, 0 < q, α < p/q, x^p <= y^q  ==>  rpow x α <= y
theorem rpow_le_of_pow_le_large {x y α : Real} {p q : Nat}
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hα : 0 < α) (hq : 0 < q)
    (hαpq : α < ofQ (Q.ofNat p / Q.ofNat q)) (hxy : pow x p ≤ pow y q) :
    rpow x α ≤ y := by
  unfold rpow; simp only [hα, hx1, ↓reduceDIte]
  intro r hr
  rcases hr with hr0 | ⟨a, b, hb, hab, hpow⟩
  · exact ofQ_mem_iff.mpr (lt_of_le_of_lt (ofQ_le_iff.mpr hr0) (lt_of_lt_of_le (ofQ_lt_iff.mpr Q.zero_lt_one) hy1))
  · rcases Q.le_total r 0 with hr0 | hr0
    · exact ofQ_mem_iff.mpr (lt_of_le_of_lt (ofQ_le_iff.mpr hr0) (lt_of_lt_of_le (ofQ_lt_iff.mpr Q.zero_lt_one) hy1))
    · have habpq : Q.ofNat a / Q.ofNat b < Q.ofNat p / Q.ofNat q := ofQ_lt_iff.mp (lt_trans hab hαpq)
      have hb_pos : (0 : Q) < Q.ofNat b := Q.ofNat_lt_ofNat.mpr hb
      have hq_pos : (0 : Q) < Q.ofNat q := Q.ofNat_lt_ofNat.mpr hq
      have haq_lt_pb : Q.ofNat a * Q.ofNat q < Q.ofNat p * Q.ofNat b := by
        have h1 := Q.mul_lt_mul_of_pos_right habpq (Q.mul_pos hb_pos hq_pos)
        have hL : (Q.ofNat a / Q.ofNat b) * (Q.ofNat b * Q.ofNat q) = Q.ofNat a * Q.ofNat q := by
          show (Q.ofNat a * Q.inv (Q.ofNat b)) * (Q.ofNat b * Q.ofNat q) = Q.ofNat a * Q.ofNat q
          rw [Q.mul_assoc, ← Q.mul_assoc (Q.inv (Q.ofNat b)), Q.inv_mul_cancel hb_pos.2.symm, Q.one_mul]
        have hR : (Q.ofNat p / Q.ofNat q) * (Q.ofNat b * Q.ofNat q) = Q.ofNat p * Q.ofNat b := by
          show (Q.ofNat p * Q.inv (Q.ofNat q)) * (Q.ofNat b * Q.ofNat q) = Q.ofNat p * Q.ofNat b
          rw [Q.mul_comm (Q.ofNat b) (Q.ofNat q), Q.mul_assoc, ← Q.mul_assoc (Q.inv (Q.ofNat q)),
              Q.inv_mul_cancel hq_pos.2.symm, Q.one_mul]
        rwa [hL, hR] at h1
      have hnat : a * q < p * b := by
        rw [← Q.ofNat_mul, ← Q.ofNat_mul] at haq_lt_pb
        exact Q.ofNat_lt_ofNat.mp haq_lt_pb
      have h01 : (0 : Real) ≤ 1 := ofQ_le_iff.mpr Q.zero_lt_one.1
      have hrbq : pow (ofQ r) (b * q) < pow y (b * q) := by
        have h1 : pow (ofQ r) (b * q) < pow x (a * q) := by
          rw [pow_mul, pow_mul, ← ofQ_pow]
          exact pow_lt_pow_left (ofQ_le_iff.mpr (Q.pow_nonneg hr0 b)) hpow hq
        have h2 : pow x (a * q) ≤ pow x (p * b) := pow_le_pow_right_of_ge_one hx1 (Nat.le_of_lt hnat)
        have h3 : pow x (p * b) ≤ pow y (b * q) := by
          rw [pow_mul, Nat.mul_comm b q, pow_mul]
          exact pow_le_pow_left (pow_nonneg (le_trans h01 hx1) p) hxy b
        exact lt_of_lt_of_le h1 (le_trans h2 h3)
      refine ofQ_mem_iff.mpr (not_le_iff_lt.mp (fun hyr => ?_))
      exact lt_irrefl _ (lt_of_lt_of_le hrbq (pow_le_pow_left (le_trans h01 hy1) hyr (b * q)))

-- Key lemma for E2, E4, E5: 0 < y, 0 < q, pow y q = x  ==>  y <= rpow x (1 / q)
theorem rpow_ge_of_eq_pow {x y : Real} {q : Nat}
    (hy0 : 0 < y) (hq : 0 < q) (heq : pow y q = x) :
    y ≤ rpow x (ofQ (Q.inv (Q.ofNat q))) := by
  have hα : 0 < ofQ (Q.inv (Q.ofNat q)) := ofQ_lt_iff.mpr (Q.inv_pos (Q.ofNat_lt_ofNat.mpr hq))
  have hx0 : 0 < x := heq ▸ pow_pos hy0 q
  rcases le_total 1 x with hx1 | hx1
  · unfold rpow; simp only [hα, hx1, ↓reduceDIte]
    intro r hr
    rcases Q.le_total r 0 with hr0 | hr0
    · exact Or.inl hr0
    · by_cases hrz : r = 0
      · exact Or.inl (hrz ▸ Q.le_refl 0)
      · have hr_pos : 0 < r := ⟨hr0, fun h => hrz h.symm⟩
        -- r < y, so pick rational s with r < s < y; then r/s < 1
        obtain ⟨s, hrs, hsy⟩ := exists_rat_between (ofQ_mem_iff.mp hr)
        have hrs_q : r < s := ofQ_lt_iff.mp hrs
        have hs_pos : 0 < s := Q.lt_trans hr_pos hrs_q
        have hratio_lt1 : r * Q.inv s < 1 := by
          have := Q.mul_lt_mul_of_pos_right hrs_q (Q.inv_pos hs_pos)
          rwa [Q.mul_inv_cancel hs_pos.2.symm] at this
        have hratio_pos : 0 < r * Q.inv s := Q.mul_pos hr_pos (Q.inv_pos hs_pos)
        -- Pick k >= 1 such that (r/s)^(k*q) < 1 / r? Even simpler: pick k >= 1 with (r/s)^(k*q) < inv r (actually we want r^(k*q + 1) < s^(k*q))
        obtain ⟨k, hk⟩ := Q.pow_lt_one_small hratio_pos hratio_lt1 (Q.inv r) (Q.inv_pos hr_pos)
        let n := k + 1
        -- Choose a = n, b = n * q + 1: then a/b = n / (n*q + 1) < 1/q
        refine Or.inr ⟨n, n * q + 1, Nat.succ_pos _, ?_, ?_⟩
        · apply ofQ_lt_iff.mpr
          have hq_pos : (0 : Q) < Q.ofNat q := Q.ofNat_lt_ofNat.mpr hq
          have hb_pos : (0 : Q) < Q.ofNat (n * q + 1) := Q.ofNat_lt_ofNat.mpr (Nat.succ_pos _)
          have hlt_nat : Q.ofNat n * Q.ofNat q < Q.ofNat (n * q + 1) := by
            rw [← Q.ofNat_mul]; exact Q.ofNat_lt_ofNat.mpr (Nat.lt_succ_self _)
          have h1 := Q.mul_lt_mul_of_pos_right hlt_nat (Q.mul_pos (Q.inv_pos hq_pos) (Q.inv_pos hb_pos))
          have hL : (Q.ofNat n * Q.ofNat q) * (Q.inv (Q.ofNat q) * Q.inv (Q.ofNat (n * q + 1))) =
              Q.ofNat n / Q.ofNat (n * q + 1) := by
            show (Q.ofNat n * Q.ofNat q) * (Q.inv (Q.ofNat q) * Q.inv (Q.ofNat (n * q + 1))) =
              Q.ofNat n * Q.inv (Q.ofNat (n * q + 1))
            rw [← Q.mul_assoc (Q.ofNat n * Q.ofNat q), Q.mul_assoc (Q.ofNat n),
                Q.mul_inv_cancel hq_pos.2.symm, Q.mul_one]
          have hR : Q.ofNat (n * q + 1) * (Q.inv (Q.ofNat q) * Q.inv (Q.ofNat (n * q + 1))) =
              Q.inv (Q.ofNat q) := by
            rw [Q.mul_comm (Q.inv (Q.ofNat q)), ← Q.mul_assoc, Q.mul_inv_cancel hb_pos.2.symm, Q.one_mul]
          rwa [hL, hR] at h1
        · -- Show r^(n*q + 1) < s^(n*q) < y^(n*q) = x^n
          have hpow_le : Q.pow (r * Q.inv s) (n * q) ≤ Q.pow (r * Q.inv s) k := by
            have hkn : k ≤ n * q := by
              have h1 : n ≤ n * q := Nat.le_mul_of_pos_right n hq
              omega
            rcases Nat.eq_or_lt_of_le hkn with heqk | hltk
            · rw [heqk]; exact Q.le_refl _
            · exact (Q.pow_lt_pow_right_of_lt_one hratio_pos hratio_lt1 hltk).1
          have hlt_invr : Q.pow (r * Q.inv s) (n * q) < Q.inv r := Q.lt_of_le_of_lt hpow_le hk
          have hr_lt_s : Q.pow r (n * q + 1) < Q.pow s (n * q) := by
            rw [Q.pow_succ, Q.mul_pow] at *
            have h1 := Q.mul_lt_mul_of_pos_right hlt_invr (Q.mul_pos hr_pos (Q.pow_pos hs_pos (n * q)))
            have hinv_pow : Q.pow (Q.inv s) (n * q) * Q.pow s (n * q) = 1 := by
              rw [← Q.mul_pow, Q.inv_mul_cancel hs_pos.2.symm]
              clear h1 hlt_invr hpow_le hk; induction (n * q) with
              | zero => rfl
              | succ m ih => rw [Q.pow_succ, ih, Q.mul_one]
            have hL : Q.pow r (n * q) * Q.pow (Q.inv s) (n * q) * (r * Q.pow s (n * q)) =
                Q.pow r (n * q) * r := by
              calc Q.pow r (n * q) * Q.pow (Q.inv s) (n * q) * (r * Q.pow s (n * q))
                  = (Q.pow r (n * q) * r) * (Q.pow (Q.inv s) (n * q) * Q.pow s (n * q)) := by
                      rw [Q.mul_assoc, ← Q.mul_assoc (Q.pow (Q.inv s) (n * q)) r,
                          Q.mul_comm (Q.pow (Q.inv s) (n * q)) r, Q.mul_assoc, Q.mul_assoc, ← Q.mul_assoc]
                _ = Q.pow r (n * q) * r := by rw [hinv_pow, Q.mul_one]
            have hR : Q.inv r * (r * Q.pow s (n * q)) = Q.pow s (n * q) := by
              rw [← Q.mul_assoc, Q.inv_mul_cancel hr_pos.2.symm, Q.one_mul]
            rwa [hL, hR] at h1
          have hs_lt_y : pow (ofQ s) (n * q) < pow y (n * q) :=
            pow_lt_pow_left (ofQ_le_iff.mpr hs_pos.1) hsy (Nat.mul_pos (Nat.succ_pos k) hq)
          have hy_eq : pow y (n * q) = pow x n := by
            rw [Nat.mul_comm n q, pow_mul, heq]
          rw [← hy_eq]
          rw [← ofQ_pow] at hs_lt_y
          exact lt_trans (ofQ_lt_iff.mpr hr_lt_s) hs_lt_y
  · -- x < 1 (or x <= 1): if x = 1 then y = 1 and rpow 1 = 1
    by_cases hxeq1 : x = 1
    · rw [hxeq1, rpow_one hα]
      refine not_lt_iff_le.mp (fun h1y => ?_)
      have hgt : 1 < pow y q := by
        rw [← one_pow q]; exact pow_lt_pow_left (ofQ_le_iff.mpr Q.zero_lt_one.1) h1y hq
      rw [heq, hxeq1] at hgt; exact lt_irrefl 1 hgt
    · have hx1_lt : x < 1 := ⟨hx1, hxeq1⟩
      have hx1_not : ¬ (1 ≤ x) := not_le_iff_lt.mpr hx1_lt
      unfold rpow; simp only [hα, hx1_not, hx0, ↓reduceDIte]
      intro r hr
      rcases Q.le_total r 0 with hr0 | hr0
      · exact Or.inl hr0
      · by_cases hrz : r = 0
        · exact Or.inl (hrz ▸ Q.le_refl 0)
        · have hr_pos : 0 < r := ⟨hr0, fun h => hrz h.symm⟩
          obtain ⟨s, hrs, hsy⟩ := exists_rat_between (ofQ_mem_iff.mp hr)
          have hrs_q : r < s := ofQ_lt_iff.mp hrs
          have hs_pos : 0 < s := Q.lt_trans hr_pos hrs_q
          have hratio_lt1 : r * Q.inv s < 1 := by
            have := Q.mul_lt_mul_of_pos_right hrs_q (Q.inv_pos hs_pos)
            rwa [Q.mul_inv_cancel hs_pos.2.symm] at this
          have hratio_pos : 0 < r * Q.inv s := Q.mul_pos hr_pos (Q.inv_pos hs_pos)
          -- Pick x0 rational with 0 < x0 < x, then pick k >= 1 with (r/s)^(k*q) < x0
          obtain ⟨x0, hx0_pos, hx0_x⟩ := exists_rat_between hx0
          have hx0_q : 0 < x0 := ofQ_lt_iff.mp hx0_pos
          obtain ⟨k, hk⟩ := Q.pow_lt_one_small hratio_pos hratio_lt1 x0 hx0_q
          let n := k + 1
          -- Choose a = n + 1, b = n * q: then 1/q < (n+1)/(n*q) and r^(n*q) < s^(n*q) * x0 < y^(n*q) * x = x^(n+1)!
          refine Or.inr ⟨n + 1, n * q, Nat.mul_pos (Nat.succ_pos k) hq, ?_, ?_⟩
          · apply ofQ_lt_iff.mpr
            have hq_pos : (0 : Q) < Q.ofNat q := Q.ofNat_lt_ofNat.mpr hq
            have hb_pos : (0 : Q) < Q.ofNat (n * q) := Q.ofNat_lt_ofNat.mpr (Nat.mul_pos (Nat.succ_pos k) hq)
            have hlt_nat : Q.ofNat (n * q) < Q.ofNat (n + 1) * Q.ofNat q := by
              rw [← Q.ofNat_mul]; exact Q.ofNat_lt_ofNat.mpr (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) hq)
            have h1 := Q.mul_lt_mul_of_pos_right hlt_nat (Q.mul_pos (Q.inv_pos hq_pos) (Q.inv_pos hb_pos))
            have hL : Q.ofNat (n * q) * (Q.inv (Q.ofNat q) * Q.inv (Q.ofNat (n * q))) = Q.inv (Q.ofNat q) := by
              rw [Q.mul_comm (Q.inv (Q.ofNat q)), ← Q.mul_assoc, Q.mul_inv_cancel hb_pos.2.symm, Q.one_mul]
            have hR : (Q.ofNat (n + 1) * Q.ofNat q) * (Q.inv (Q.ofNat q) * Q.inv (Q.ofNat (n * q))) =
                Q.ofNat (n + 1) / Q.ofNat (n * q) := by
              show (Q.ofNat (n + 1) * Q.ofNat q) * (Q.inv (Q.ofNat q) * Q.inv (Q.ofNat (n * q))) =
                Q.ofNat (n + 1) * Q.inv (Q.ofNat (n * q))
              rw [← Q.mul_assoc (Q.ofNat (n + 1) * Q.ofNat q), Q.mul_assoc (Q.ofNat (n + 1)),
                  Q.mul_inv_cancel hq_pos.2.symm, Q.mul_one]
            rwa [hL, hR] at h1
          · have hpow_le : Q.pow (r * Q.inv s) (n * q) ≤ Q.pow (r * Q.inv s) k := by
              have hkn : k ≤ n * q := by
                have h1 : n ≤ n * q := Nat.le_mul_of_pos_right n hq
                omega
              rcases Nat.eq_or_lt_of_le hkn with heqk | hltk
              · rw [heqk]; exact Q.le_refl _
              · exact (Q.pow_lt_pow_right_of_lt_one hratio_pos hratio_lt1 hltk).1
            have hlt_x0 : Q.pow (r * Q.inv s) (n * q) < x0 := Q.lt_of_le_of_lt hpow_le hk
            have hr_lt_sx : Q.pow r (n * q) < Q.pow s (n * q) * x0 := by
              rw [Q.mul_pow] at hlt_x0
              have h1 := Q.mul_lt_mul_of_pos_left hlt_x0 (Q.pow_pos hs_pos (n * q))
              have hinv_pow : Q.pow s (n * q) * Q.pow (Q.inv s) (n * q) = 1 := by
                rw [← Q.mul_pow, Q.mul_inv_cancel hs_pos.2.symm]
                clear h1 hlt_x0 hpow_le hk; induction (n * q) with
                | zero => rfl
                | succ m ih => rw [Q.pow_succ, ih, Q.mul_one]
              have hL : Q.pow s (n * q) * (Q.pow r (n * q) * Q.pow (Q.inv s) (n * q)) = Q.pow r (n * q) := by
                rw [Q.mul_comm (Q.pow r (n * q)), ← Q.mul_assoc, hinv_pow, Q.one_mul]
              rwa [hL] at h1
            have hs_lt_y : pow (ofQ s) (n * q) < pow y (n * q) :=
              pow_lt_pow_left (ofQ_le_iff.mpr hs_pos.1) hsy (Nat.mul_pos (Nat.succ_pos k) hq)
            have h1 : ofQ (Q.pow r (n * q)) < pow (ofQ s) (n * q) * ofQ x0 := by
              rw [← ofQ_pow, ← ofQ_mul]; exact ofQ_lt_iff.mpr hr_lt_sx
            have h2 : pow (ofQ s) (n * q) * ofQ x0 < pow y (n * q) * x :=
              lt_trans (mul_lt_mul_of_pos_right hs_lt_y (ofQ_lt_iff.mpr hx0_q))
                (mul_lt_mul_of_pos_left hx0_x (pow_pos hy0 (n * q)))
            have hy_eq : pow y (n * q) * x = pow x (n + 1) := by
              rw [Nat.mul_comm n q, pow_mul, heq]; rfl
            rw [← hy_eq]
            exact lt_trans h1 h2

end Real

/-! ## Section 3: Normed/Banach Spaces, `BC(Real)`, Hausdorff Metric & Contraction Classes -/

structure NormedSpace (X : Type) where
  zero : X
  add : X → X → X
  neg : X → X
  smul : Real → X → X
  norm : X → Real
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_right_neg : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_eq_zero : ∀ x, norm x = 0 ↔ x = zero
  norm_smul : ∀ a x, norm (smul a x) = Real.abs a * norm x
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y

noncomputable def RealNormedSpace : NormedSpace Real where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  norm := Real.abs
  add_comm := Real.add_comm
  add_assoc := Real.add_assoc
  zero_add := Real.zero_add
  add_right_neg := Real.add_right_neg
  one_smul := Real.one_mul
  mul_smul := Real.mul_assoc
  smul_add := Real.left_distrib
  add_smul := Real.right_distrib
  norm_nonneg := Real.abs_nonneg
  norm_eq_zero := fun _ => Real.abs_eq_zero
  norm_smul := Real.abs_mul
  norm_add_le := Real.abs_add

theorem real_is_banach : ∀ a : Nat → Real, Real.IsCauchy a → ∃ L : Real, Real.TendsTo a L :=
  fun _ hc => Real.cauchy_converges hc

-- Nonempty closed and bounded subsets of Real: BC(Real)
structure BCReal where
  mem : Real → Prop
  nonempty : ∃ y, mem y
  bounded : ∃ M : Real, ∀ y, mem y → Real.abs y ≤ M
  closed : ∀ (a : Nat → Real) (L : Real), (∀ n, mem (a n)) → Real.TendsTo a L → mem L

theorem BCReal.ext {A B : BCReal} (h : ∀ x, A.mem x ↔ B.mem x) : A = B := by
  cases A; cases B
  simp only [mk.injEq]
  exact funext (fun x => propext (h x))

def IsCompactBC (A : BCReal) : Prop :=
  ∀ a : Nat → Real, (∀ n, A.mem (a n)) →
    ∃ (sub : Nat → Nat) (L : Real),
      (∀ n, sub n < sub (n + 1)) ∧ A.mem L ∧ Real.TendsTo (fun n => a (sub n)) L

def singletonBC (a : Real) : BCReal where
  mem := fun z => z = a
  nonempty := ⟨a, rfl⟩
  bounded := ⟨Real.abs a, fun y hy => hy ▸ Real.le_refl _⟩
  closed := fun seq L hmem htends => by
    refine Classical.byContradiction (fun hne => ?_)
    have hpos : 0 < Real.abs (a - L) := by
      rcases Real.lt_trichotomy 0 (Real.abs (a - L)) with h | h | h
      · exact h
      · exfalso; apply hne
        have h0 := Real.abs_eq_zero.mp h.symm
        have := congrArg (fun t => t + L) h0
        rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.zero_add] at this
        exact this.symm
      · exact absurd (Real.abs_nonneg _) (Real.not_le_iff_lt.mpr h)
    obtain ⟨N, hN⟩ := htends (Real.abs (a - L)) hpos
    have h1 := hN N (Nat.le_refl N)
    rw [hmem N] at h1
    exact Real.lt_irrefl _ h1

theorem singletonBC_compact (a : Real) : IsCompactBC (singletonBC a) := by
  intro seq hmem
  refine ⟨fun n => n, a, fun n => Nat.lt_succ_self n, rfl, fun eps heps => ⟨0, fun n _ => ?_⟩⟩
  change Real.abs (seq n - a) < eps
  rw [hmem n, Real.sub_self, Real.abs_zero]
  exact heps

def doubletonBC (a b : Real) : BCReal where
  mem := fun z => z = a ∨ z = b
  nonempty := ⟨a, Or.inl rfl⟩
  bounded := ⟨Real.max (Real.abs a) (Real.abs b), fun y hy => by
    rcases hy with rfl | rfl
    · exact Real.le_max_left _ _
    · exact Real.le_max_right _ _⟩
  closed := fun seq L hmem htends => by
    refine Classical.byContradiction (fun hnot => ?_)
    have hna : L ≠ a := fun h => hnot (Or.inl h)
    have hnb : L ≠ b := fun h => hnot (Or.inr h)
    have hpa : 0 < Real.abs (a - L) := by
      rcases Real.lt_trichotomy 0 (Real.abs (a - L)) with h | h | h
      · exact h
      · exfalso; apply hna
        have h0 := Real.abs_eq_zero.mp h.symm
        have := congrArg (fun t => t + L) h0
        rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.zero_add] at this
        exact this.symm
      · exact absurd (Real.abs_nonneg _) (Real.not_le_iff_lt.mpr h)
    have hpb : 0 < Real.abs (b - L) := by
      rcases Real.lt_trichotomy 0 (Real.abs (b - L)) with h | h | h
      · exact h
      · exfalso; apply hnb
        have h0 := Real.abs_eq_zero.mp h.symm
        have := congrArg (fun t => t + L) h0
        rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.zero_add] at this
        exact this.symm
      · exact absurd (Real.abs_nonneg _) (Real.not_le_iff_lt.mpr h)
    let eps := Real.min (Real.abs (a - L)) (Real.abs (b - L))
    have heps : 0 < eps := by
      unfold eps Real.min; split <;> assumption
    obtain ⟨N, hN⟩ := htends eps heps
    have h1 := hN N (Nat.le_refl N)
    rcases hmem N with heq | heq
    · rw [heq] at h1
      exact Real.lt_irrefl _ (Real.lt_of_lt_of_le h1 (Real.min_le_left _ _))
    · rw [heq] at h1
      exact Real.lt_irrefl _ (Real.lt_of_lt_of_le h1 (Real.min_le_right _ _))

noncomputable def chooseSubseq {a : Real} (seq : Nat → Real)
    (hinf : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ seq k = a) : Nat → Nat
  | 0 => Classical.choose (hinf 0)
  | n + 1 => Classical.choose (hinf (chooseSubseq seq hinf n + 1))

open Classical in
theorem doubletonBC_compact (a b : Real) : IsCompactBC (doubletonBC a b) := by
  intro seq hmem
  by_cases hinf : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ seq k = a
  · let sub := chooseSubseq seq hinf
    have hsub_spec : ∀ n, seq (sub n) = a := by
      intro n; cases n with
      | zero => exact (Classical.choose_spec (hinf 0)).2
      | succ n => exact (Classical.choose_spec (hinf (sub n + 1))).2
    have hsub_inc : ∀ n, sub n < sub (n + 1) := by
      intro n
      have hge : sub n + 1 ≤ sub (n + 1) := (Classical.choose_spec (hinf (sub n + 1))).1
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (sub n)) hge
    refine ⟨sub, a, hsub_inc, Or.inl rfl, fun eps heps => ⟨0, fun n _ => ?_⟩⟩
    change Real.abs (seq (sub n) - a) < eps
    rw [hsub_spec n, Real.sub_self, Real.abs_zero]; exact heps
  · have hN0 : ∃ N0 : Nat, ∀ k : Nat, N0 ≤ k → seq k = b := by
      refine Classical.byContradiction (fun hno => hinf (fun N => ?_))
      refine Classical.byContradiction (fun hnoN => hno ⟨N, fun k hk => ?_⟩)
      rcases hmem k with ha | hb
      · exact absurd ⟨k, hk, ha⟩ hnoN
      · exact hb
    obtain ⟨N0, hN0⟩ := hN0
    refine ⟨fun n => N0 + n, b, fun n => Nat.add_lt_add_left (Nat.lt_succ_self n) N0,
      Or.inr rfl, fun eps heps => ⟨0, fun n _ => ?_⟩⟩
    change Real.abs (seq (N0 + n) - b) < eps
    rw [hN0 (N0 + n) (Nat.le_add_right N0 n), Real.sub_self, Real.abs_zero]; exact heps

-- Translation c + A = { c + y | y ∈ A }
def shiftBC (c : Real) (A : BCReal) : BCReal where
  mem := fun z => ∃ y, A.mem y ∧ z = c + y
  nonempty := let ⟨y, hy⟩ := A.nonempty; ⟨c + y, y, hy, rfl⟩
  bounded := let ⟨M, hM⟩ := A.bounded; ⟨Real.abs c + M, fun z ⟨y, hy, hz⟩ => by
    rw [hz]; exact Real.le_trans (Real.abs_add c y) (Real.add_le_add_left (hM y hy) _)⟩
  closed := fun seq L hmem htends => by
    refine ⟨L - c, ?_, ?_⟩
    · apply A.closed (fun n => seq n - c) (L - c)
      · intro n
        obtain ⟨y, hy, hseq⟩ := hmem n
        have heq : seq n - c = y := by
          rw [hseq, Real.sub_eq_add_neg, Real.add_comm c y, Real.add_assoc, Real.add_right_neg, Real.add_zero]
        rwa [heq]
      · intro eps heps
        obtain ⟨N, hN⟩ := htends eps heps
        refine ⟨N, fun n hn => ?_⟩
        have heq : (seq n - c) - (L - c) = seq n - L := by
          show (seq n + -c) + -(L + -c) = seq n + -L
          rw [Real.neg_add, Real.neg_neg, Real.add_assoc, ← Real.add_assoc (-c) (-L),
              Real.add_comm (-c) (-L), Real.add_assoc (-L), Real.add_left_neg, Real.add_zero]
        rw [heq]; exact hN n hn
    · show L = c + (L + -c)
      rw [Real.add_comm L (-c), ← Real.add_assoc, Real.add_right_neg, Real.zero_add]

theorem shiftBC_singleton (c a : Real) : shiftBC c (singletonBC a) = singletonBC (c + a) :=
  BCReal.ext (fun z => ⟨fun ⟨y, hy, hz⟩ => by
    change y = a at hy; change z = c + a; rw [hz, hy],
    fun hz => ⟨a, rfl, hz⟩⟩)

theorem shiftBC_doubleton (c a b : Real) :
    shiftBC c (doubletonBC a b) = doubletonBC (c + a) (c + b) :=
  BCReal.ext (fun z => by
    constructor
    · intro ⟨y, hy, hz⟩
      rcases hy with rfl | rfl
      · exact Or.inl hz
      · exact Or.inr hz
    · intro h
      rcases h with rfl | rfl
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩)

-- Exact point-to-set distance D(x, A) = inf { |x - y| | y ∈ A }
noncomputable def distPointSet (x : Real) (A : BCReal) : Real :=
  Real.inf (fun d => ∃ y, A.mem y ∧ d = Real.abs (x - y))
    (let ⟨y, hy⟩ := A.nonempty; ⟨Real.abs (x - y), y, hy, rfl⟩)
    ⟨0, fun _ ⟨_, _, hd⟩ => hd ▸ Real.abs_nonneg _⟩

theorem distPointSet_nonneg (x : Real) (A : BCReal) : 0 ≤ distPointSet x A :=
  Real.le_inf (fun _ ⟨_, _, hd⟩ => hd ▸ Real.abs_nonneg _)

theorem distPointSet_le (x : Real) (A : BCReal) {y : Real} (hy : A.mem y) :
    distPointSet x A ≤ Real.abs (x - y) :=
  Real.inf_le ⟨y, hy, rfl⟩

theorem distPointSet_singleton (x a : Real) :
    distPointSet x (singletonBC a) = Real.abs (x - a) :=
  Real.le_antisymm
    (distPointSet_le x (singletonBC a) rfl)
    (Real.le_inf (fun _ ⟨y, hy, hd⟩ => by rw [hd, hy]; exact Real.le_refl _))

theorem distPointSet_doubleton (x a b : Real) :
    distPointSet x (doubletonBC a b) = Real.min (Real.abs (x - a)) (Real.abs (x - b)) :=
  Real.le_antisymm
    (Real.le_min (distPointSet_le x (doubletonBC a b) (Or.inl rfl))
                 (distPointSet_le x (doubletonBC a b) (Or.inr rfl)))
    (Real.le_inf (fun _ ⟨y, hy, hd⟩ => by
      rw [hd]; rcases hy with rfl | rfl
      · exact Real.min_le_left _ _
      · exact Real.min_le_right _ _))

-- Exact Pompeiu-Hausdorff metric H(A, B) = max (sup_{a ∈ A} D(a, B)) (sup_{b ∈ B} D(b, A))
noncomputable def supDist (A B : BCReal) : Real :=
  Real.sup (fun d => ∃ a, A.mem a ∧ d = distPointSet a B)
    (let ⟨a, ha⟩ := A.nonempty; ⟨distPointSet a B, a, ha, rfl⟩)
    (let ⟨MA, hMA⟩ := A.bounded
     let ⟨b0, hb0⟩ := B.nonempty
     ⟨MA + Real.abs b0, fun d ⟨a, ha, hd⟩ => by
       rw [hd]
       have h1 : distPointSet a B ≤ Real.abs (a - b0) := distPointSet_le a B hb0
       have h2 : Real.abs (a - b0) ≤ Real.abs a + Real.abs b0 := by
         rw [Real.sub_eq_add_neg]; exact Real.le_trans (Real.abs_add a (-b0)) (by rw [Real.abs_neg]; exact Real.le_refl _)
       exact Real.le_trans h1 (Real.le_trans h2 (Real.add_le_add_right (hMA a ha) _))⟩)

noncomputable def hausdorff (A B : BCReal) : Real :=
  Real.max (supDist A B) (supDist B A)

theorem hausdorff_nonneg (A B : BCReal) : 0 ≤ hausdorff A B := by
  obtain ⟨a, ha⟩ := A.nonempty
  exact Real.le_trans (distPointSet_nonneg a B)
    (Real.le_trans (Real.le_sup ⟨a, ha, rfl⟩) (Real.le_max_left _ _))

theorem hausdorff_self (A : BCReal) : hausdorff A A = 0 := by
  refine Real.le_antisymm ?_ (hausdorff_nonneg A A)
  have hsup : supDist A A ≤ 0 := Real.sup_le (fun d ⟨a, ha, hd⟩ => by
    rw [hd]; have h1 := distPointSet_le a A ha; rwa [Real.sub_self, Real.abs_zero] at h1)
  exact Real.max_le hsup hsup

theorem hausdorff_comm (A B : BCReal) : hausdorff A B = hausdorff B A := by
  unfold hausdorff Real.max
  rcases Real.le_total (supDist A B) (supDist B A) with h | h
  · by_cases heq : supDist A B = supDist B A
    · simp only [heq, Real.le_refl, ↓reduceIte]
    · have hnot : ¬ supDist B A ≤ supDist A B := Real.not_le_iff_lt.mpr ⟨h, heq⟩
      simp only [h, hnot, ↓reduceIte]
  · by_cases heq : supDist B A = supDist A B
    · simp only [heq, Real.le_refl, ↓reduceIte]
    · have hnot : ¬ supDist A B ≤ supDist B A := Real.not_le_iff_lt.mpr ⟨h, heq⟩
      simp only [h, hnot, ↓reduceIte]

theorem hausdorff_singleton (a b : Real) :
    hausdorff (singletonBC a) (singletonBC b) = Real.abs (a - b) := by
  have h1 : supDist (singletonBC a) (singletonBC b) = Real.abs (a - b) :=
    Real.le_antisymm
      (Real.sup_le (fun d ⟨x, hx, hd⟩ => by rw [hd, hx, distPointSet_singleton]; exact Real.le_refl _))
      (by rw [← distPointSet_singleton a b]; exact Real.le_sup ⟨a, rfl, rfl⟩)
  have h2 : supDist (singletonBC b) (singletonBC a) = Real.abs (a - b) := by
    rw [Real.abs_sub_comm]
    exact Real.le_antisymm
      (Real.sup_le (fun d ⟨x, hx, hd⟩ => by rw [hd, hx, distPointSet_singleton]; exact Real.le_refl _))
      (by rw [← distPointSet_singleton b a]; exact Real.le_sup ⟨b, rfl, rfl⟩)
  unfold hausdorff; rw [h1, h2]; unfold Real.max; simp only [Real.le_refl, ↓reduceIte]

theorem supDist_doubleton (a b c d : Real) :
    supDist (doubletonBC a b) (doubletonBC c d) =
      Real.max (Real.min (Real.abs (a - c)) (Real.abs (a - d)))
               (Real.min (Real.abs (b - c)) (Real.abs (b - d))) := by
  apply Real.le_antisymm
  · refine Real.sup_le (fun r ⟨x, hx, hr⟩ => ?_)
    rw [hr, distPointSet_doubleton]
    rcases hx with rfl | rfl
    · exact Real.le_max_left _ _
    · exact Real.le_max_right _ _
  · refine Real.max_le ?_ ?_
    · rw [← distPointSet_doubleton a c d]; exact Real.le_sup ⟨a, Or.inl rfl, rfl⟩
    · rw [← distPointSet_doubleton b c d]; exact Real.le_sup ⟨b, Or.inr rfl, rfl⟩

theorem hausdorff_doubleton (a b c d : Real) :
    hausdorff (doubletonBC a b) (doubletonBC c d) =
      Real.max
        (Real.max (Real.min (Real.abs (a - c)) (Real.abs (a - d)))
                  (Real.min (Real.abs (b - c)) (Real.abs (b - d))))
        (Real.max (Real.min (Real.abs (c - a)) (Real.abs (c - b)))
                  (Real.min (Real.abs (d - a)) (Real.abs (d - b)))) := by
  unfold hausdorff; rw [supDist_doubleton, supDist_doubleton]

/-! ### Exact Definitions of the 8 Contraction Classes of Debnath (2025) -/

def IsFix (Φ : Real → BCReal) (x : Real) : Prop := (Φ x).mem x

-- 1. Multivalued Banach Contraction (Def. 1.5, Nadler 1969)
def IsBC (Φ : Real → BCReal) : Prop :=
  ∃ κ : Real, 0 ≤ κ ∧ κ < 1 ∧
    ∀ x y : Real, hausdorff (Φ x) (Φ y) ≤ κ * Real.abs (x - y)

-- 2. Enriched Multivalued Contraction (Def. 1.8, Abbas et al. 2021)
def IsEMC (Φ : Real → BCReal) : Prop :=
  ∃ k σ : Real, 0 ≤ k ∧ 0 ≤ σ ∧ σ < k + 1 ∧
    ∀ x y : Real, hausdorff (shiftBC (k * x) (Φ x)) (shiftBC (k * y) (Φ y)) ≤ σ * Real.abs (x - y)

-- 3. Multivalued Kannan Contraction (KC)
def IsKC (Φ : Real → BCReal) : Prop :=
  ∃ lam : Real, 0 ≤ lam ∧ lam + lam < 1 ∧
    ∀ x y : Real, hausdorff (Φ x) (Φ y) ≤ lam * (distPointSet x (Φ x) + distPointSet y (Φ y))

-- 4. Multivalued Ciric-Reich-Rus Contraction (CRR)
def IsCRR (Φ : Real → BCReal) : Prop :=
  ∃ a b c : Real, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c < 1 ∧
    ∀ x y : Real, hausdorff (Φ x) (Φ y) ≤
      a * Real.abs (x - y) + b * distPointSet x (Φ x) + c * distPointSet y (Φ y)

-- 5. Multivalued Enriched Interpolative Kannan Contraction (MEIKC, Def. 2.1 & Ex. 2.3)
def IsMEIKC (Φ : Real → BCReal) : Prop :=
  ∃ k σ α : Real, 0 ≤ k ∧ 0 < σ ∧ σ < 1 ∧ 0 < α ∧ α < 1 ∧
    ∀ x y : Real, ¬ IsFix Φ x → ¬ IsFix Φ y →
      hausdorff (shiftBC (k * x) (Φ x)) (shiftBC (k * y) (Φ y)) ≤
        σ * Real.rpow (distPointSet x (Φ x)) α * Real.rpow (distPointSet y (Φ y)) (1 - α)

-- 5b. Literal all-X MEIKC (Def. 2.1 literally quantified over all x, y ∈ X)
def IsMEIKC_AllX (Φ : Real → BCReal) : Prop :=
  ∃ k σ α : Real, 0 ≤ k ∧ 0 < σ ∧ σ < 1 ∧ 0 < α ∧ α < 1 ∧
    ∀ x y : Real,
      hausdorff (shiftBC (k * x) (Φ x)) (shiftBC (k * y) (Φ y)) ≤
        σ * Real.rpow (distPointSet x (Φ x)) α * Real.rpow (distPointSet y (Φ y)) (1 - α)

-- 6. Multivalued Enriched Interpolative Ciric-Reich-Rus Contraction (MEICRR, Def. 2.4)
def IsMEICRR (Φ : Real → BCReal) : Prop :=
  ∃ k σ A B : Real, 0 ≤ k ∧ 0 < σ ∧ σ < 1 ∧ 0 < A ∧ A < 1 ∧ 0 < B ∧ B < 1 ∧ A + B < 1 ∧
    ∀ x y : Real, ¬ IsFix Φ x → ¬ IsFix Φ y →
      hausdorff (shiftBC (k * x) (Φ x)) (shiftBC (k * y) (Φ y)) ≤
        σ * Real.rpow (Real.abs (x - y)) B *
            Real.rpow (distPointSet x (Φ x)) A *
            Real.rpow (distPointSet y (Φ y)) (1 - A - B)

-- 7. (σ, A, B)-Multivalued Enriched Interpolative Kannan Contraction (Def. 2.6)
def IsSABMEIKC (Φ : Real → BCReal) : Prop :=
  ∃ k σ A B : Real, 0 ≤ k ∧ 0 < σ ∧ σ < 1 ∧ 0 < A ∧ A < 1 ∧ 0 < B ∧ B < 1 ∧ A + B < 1 ∧
    ∀ x y : Real, ¬ IsFix Φ x → ¬ IsFix Φ y →
      hausdorff (shiftBC (k * x) (Φ x)) (shiftBC (k * y) (Φ y)) ≤
        σ * Real.rpow (distPointSet x (Φ x)) A * Real.rpow (distPointSet y (Φ y)) B

-- 7b. Common-fixed-point pair condition (Corollary 3.2)
def IsSABPair (Φ Ψ : Real → BCReal) : Prop :=
  ∃ k σ A B : Real, 0 ≤ k ∧ 0 ≤ σ ∧ σ < 1 ∧ 0 < A ∧ A < 1 ∧ 0 < B ∧ B < 1 ∧ A + B < 1 ∧
    ∀ x y : Real, ¬ IsFix Φ x → ¬ IsFix Ψ y →
      hausdorff (shiftBC (k * x) (Φ x)) (shiftBC (k * y) (Ψ y)) ≤
        σ * Real.rpow (distPointSet x (Φ x)) A * Real.rpow (distPointSet y (Ψ y)) B

-- 8. Iterated Enriched Contraction (Def. 4.1, single-valued Γ^m with m >= 2)
def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterate f n x)

def IsIterEC (Γ : Real → Real) : Prop :=
  ∃ (m : Nat) (k σ : Real), 2 ≤ m ∧ 0 ≤ k ∧ 0 ≤ σ ∧ σ < k + 1 ∧
    ∀ x y : Real, Real.abs ((k * x + iterate Γ m x) - (k * y + iterate Γ m y)) ≤ σ * Real.abs (x - y)

def asMV (T : Real → Real) : Real → BCReal := fun x => singletonBC (T x)

/-! ## Section 4: Complete Rhoades [41] Comparison & Disproofs of Debnath (2025) -/

-- Helper arithmetic lemmas on Real
theorem real_zero_lt_one : (0 : Real) < 1 := Real.ofQ_lt_iff.mpr Q.zero_lt_one
theorem real_zero_le_one : (0 : Real) ≤ 1 := real_zero_lt_one.1

theorem real_ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Real) < Real.ofNat n :=
  Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr hn)

theorem real_sub_pos {x y : Real} (h : y < x) : 0 < x - y := by
  have := Real.add_lt_add_right h (-y); rwa [Real.add_right_neg] at this

theorem real_sub_nonneg {x y : Real} (h : y ≤ x) : 0 ≤ x - y := by
  have := Real.add_le_add_right h (-y); rwa [Real.add_right_neg] at this

theorem real_lt_of_sub_pos {x y : Real} (h : 0 < x - y) : y < x := by
  have := Real.add_lt_add_right h y
  rwa [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero] at this

theorem real_exists_inv_nat_le {α : Real} (hα : 0 < α) :
    ∃ m : Nat, 0 < m ∧ Real.ofQ (Q.inv (Q.ofNat m)) ≤ α := by
  obtain ⟨n, hn⟩ := Real.archimedean (Real.inv α)
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have hlt : Real.inv α < Real.ofNat (n + 1) :=
    Real.lt_trans hn (Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (Nat.lt_succ_self n)))
  have hm_pos : (0 : Real) < Real.ofNat (n + 1) := real_ofNat_pos (Nat.succ_pos n)
  have h1 : 1 < α * Real.ofNat (n + 1) := by
    have := Real.mul_lt_mul_of_pos_left hlt hα
    rwa [Real.mul_inv_cancel hα.2.symm] at this
  have hinv_eq : Real.ofQ (Q.inv (Q.ofNat (n + 1))) = Real.inv (Real.ofNat (n + 1)) := by
    have hq_pos : (0 : Q) < Q.ofNat (n + 1) := Q.ofNat_lt_ofNat.mpr (Nat.succ_pos n)
    have hmul : Real.ofQ (Q.inv (Q.ofNat (n + 1))) * Real.ofNat (n + 1) = 1 := by
      change Real.ofQ (Q.inv (Q.ofNat (n + 1))) * Real.ofQ (Q.ofNat (n + 1)) = Real.ofQ 1
      rw [← Real.ofQ_mul, Q.inv_mul_cancel hq_pos.2.symm]
    have hmul2 := congrArg (fun t => t * Real.inv (Real.ofNat (n + 1))) hmul
    rw [Real.mul_assoc, Real.mul_inv_cancel hm_pos.2.symm, Real.mul_one, Real.one_mul] at hmul2
    exact hmul2
  rw [hinv_eq]
  have h2 := Real.mul_lt_mul_of_pos_right h1 (Real.inv_pos hm_pos)
  rw [Real.one_mul, Real.mul_assoc, Real.mul_inv_cancel hm_pos.2.symm, Real.mul_one] at h2
  exact h2.1

theorem real_inv_ofQ_eq {r : Q} (hr : r ≠ 0) : Real.ofQ (Q.inv r) = Real.inv (Real.ofQ r) := by
  have hne : Real.ofQ r ≠ 0 := fun h => hr (by
    have h1 : r ≤ 0 := Real.ofQ_le_iff.mp (by rw [h]; exact Real.le_refl 0)
    have h2 : 0 ≤ r := Real.ofQ_le_iff.mp (by rw [h]; exact Real.le_refl 0)
    exact Q.le_antisymm h1 h2)
  have hmul : Real.ofQ (Q.inv r) * Real.ofQ r = 1 := by
    rw [← Real.ofQ_mul, Q.inv_mul_cancel hr]; rfl
  have h2 := congrArg (fun t => t * Real.inv (Real.ofQ r)) hmul
  rw [Real.mul_assoc, Real.mul_inv_cancel hne, Real.mul_one, Real.one_mul] at h2
  exact h2

/-! ### 4.1 Positive Inclusions in the Rhoades Hierarchy -/

theorem bc_implies_emc (Φ : Real → BCReal) (h : IsBC Φ) : IsEMC Φ := by
  obtain ⟨κ, hκ0, hκ1, hbc⟩ := h
  refine ⟨0, κ, Real.le_refl 0, hκ0, by rwa [Real.zero_add], fun x y => ?_⟩
  have hshift : ∀ z, shiftBC (0 * z) (Φ z) = Φ z := fun z =>
    BCReal.ext (fun w => ⟨fun ⟨u, hu, hw⟩ => by rw [Real.zero_mul, Real.zero_add] at hw; exact hw ▸ hu,
                          fun hw => ⟨w, hw, by rw [Real.zero_mul, Real.zero_add]⟩⟩)
  rw [hshift x, hshift y]
  exact hbc x y

theorem bc_implies_crr (Φ : Real → BCReal) (h : IsBC Φ) : IsCRR Φ := by
  obtain ⟨κ, hκ0, hκ1, hbc⟩ := h
  refine ⟨κ, 0, 0, hκ0, Real.le_refl 0, Real.le_refl 0, by rwa [Real.add_zero, Real.add_zero], fun x y => ?_⟩
  rw [Real.zero_mul, Real.zero_mul, Real.add_zero, Real.add_zero]
  exact hbc x y

theorem kc_implies_crr (Φ : Real → BCReal) (h : IsKC Φ) : IsCRR Φ := by
  obtain ⟨lam, hlam0, h2lam, hkc⟩ := h
  refine ⟨0, lam, lam, Real.le_refl 0, hlam0, hlam0, by rwa [Real.zero_add], fun x y => ?_⟩
  rw [Real.zero_mul, Real.zero_add, ← Real.left_distrib]
  exact hkc x y

theorem bc_implies_iterEC (T : Real → Real) (h : IsBC (asMV T)) : IsIterEC T := by
  obtain ⟨κ, hκ0, hκ1, hbc⟩ := h
  refine ⟨2, 0, κ * κ, Nat.le_refl 2, Real.le_refl 0, Real.mul_nonneg hκ0 hκ0, ?_, fun x y => ?_⟩
  · rw [Real.zero_add]
    exact Real.lt_of_le_of_lt (Real.mul_le_mul_of_nonneg_right hκ1.1 hκ0) (by rwa [Real.one_mul])
  · rw [Real.zero_mul, Real.zero_add, Real.zero_mul, Real.zero_add]
    change Real.abs (T (T x) - T (T y)) ≤ (κ * κ) * Real.abs (x - y)
    have hstep : ∀ u v, Real.abs (T u - T v) ≤ κ * Real.abs (u - v) := fun u v => by
      have := hbc u v
      unfold asMV at this; rwa [hausdorff_singleton] at this
    calc Real.abs (T (T x) - T (T y))
        ≤ κ * Real.abs (T x - T y) := hstep (T x) (T y)
      _ ≤ κ * (κ * Real.abs (x - y)) := Real.mul_le_mul_of_nonneg_left (hstep x y) hκ0
      _ = (κ * κ) * Real.abs (x - y) := (Real.mul_assoc κ κ _).symm

theorem meikc_allX_implies_meikc (Φ : Real → BCReal) (h : IsMEIKC_AllX Φ) : IsMEIKC Φ := by
  obtain ⟨k, σ, α, hk, hσ0, hσ1, hα0, hα1, hall⟩ := h
  exact ⟨k, σ, α, hk, hσ0, hσ1, hα0, hα1, fun x y _ _ => hall x y⟩

/-! ### 4.2 Example E1: Refutation of Debnath (2025) Section 5(1) and Section 5(2) -/

noncomputable def phiE1 (x : Real) : BCReal := singletonBC (x * Real.inv 4)

theorem phiE1_compact (x : Real) : IsCompactBC (phiE1 x) := singletonBC_compact _

theorem phiE1_dist (x : Real) : distPointSet x (phiE1 x) = (3 * Real.inv 4) * Real.abs x := by
  unfold phiE1; rw [distPointSet_singleton]
  have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
  have h34 : (1 : Real) - Real.inv 4 = 3 * Real.inv 4 := by
    have h31 : (3 : Real) + 1 = 4 := by
      change Real.ofQ 3 + Real.ofQ 1 = Real.ofQ 4
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    have h1 : (3 * Real.inv 4) + Real.inv 4 = 1 := by
      calc 3 * Real.inv 4 + Real.inv 4 = (3 + 1) * Real.inv 4 := by rw [Real.right_distrib, Real.one_mul]
        _ = 4 * Real.inv 4 := by rw [h31]
        _ = 1 := Real.mul_inv_cancel h4pos.2.symm
    have h2 := congrArg (fun t => t + -(Real.inv 4)) h1
    rw [Real.add_assoc, Real.add_right_neg, Real.add_zero] at h2
    exact h2.symm
  have hsub : x - x * Real.inv 4 = (3 * Real.inv 4) * x := by
    calc x - x * Real.inv 4 = x * 1 + x * (-(Real.inv 4)) := by rw [Real.mul_one, Real.mul_neg]; rfl
      _ = x * (1 - Real.inv 4) := (Real.left_distrib x 1 (-(Real.inv 4))).symm
      _ = (3 * Real.inv 4) * x := by rw [h34, Real.mul_comm]
  have h3nn : (0 : Real) ≤ 3 := (real_ofNat_pos (by decide : 0 < 3)).1
  rw [hsub, Real.abs_mul, Real.abs_of_nonneg (Real.mul_nonneg h3nn (Real.inv_pos h4pos).1)]

theorem phiE1_isBC : IsBC phiE1 := by
  have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
  have h14_pos : 0 < Real.inv 4 := Real.inv_pos h4pos
  have h14_lt1 : Real.inv 4 < 1 := by
    have h14 : (1 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h14 h14_pos
    rwa [Real.one_mul, Real.mul_inv_cancel h4pos.2.symm] at this
  refine ⟨Real.inv 4, h14_pos.1, h14_lt1, fun x y => ?_⟩
  unfold phiE1; rw [hausdorff_singleton]
  have heq : x * Real.inv 4 - y * Real.inv 4 = Real.inv 4 * (x - y) := by
    show x * Real.inv 4 + -(y * Real.inv 4) = Real.inv 4 * (x + -y)
    rw [Real.left_distrib, Real.mul_neg, Real.mul_comm (Real.inv 4) x, Real.mul_comm (Real.inv 4) y]
  rw [heq, Real.abs_mul, Real.abs_of_nonneg h14_pos.1]
  exact Real.le_refl _

theorem phiE1_isEMC : IsEMC phiE1 := bc_implies_emc phiE1 phiE1_isBC
theorem phiE1_isCRR : IsCRR phiE1 := bc_implies_crr phiE1 phiE1_isBC
theorem phiE1_isIterEC : IsIterEC (fun x => x * Real.inv 4) := bc_implies_iterEC _ phiE1_isBC

theorem phiE1_isKC : IsKC phiE1 := by
  have h3pos : (0 : Real) < 3 := real_ofNat_pos (by decide)
  have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
  have h13_pos : 0 < Real.inv 3 := Real.inv_pos h3pos
  have h23_lt1 : Real.inv 3 + Real.inv 3 < 1 := by
    have h23 : (2 : Real) < 3 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have h11 : (1 : Real) + 1 = 2 := by
      change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    have := Real.mul_lt_mul_of_pos_right h23 h13_pos
    rw [← h11, Real.right_distrib, Real.one_mul, Real.mul_inv_cancel h3pos.2.symm] at this
    exact this
  refine ⟨Real.inv 3, h13_pos.1, h23_lt1, fun x y => ?_⟩
  rw [phiE1_dist x, phiE1_dist y]
  unfold phiE1; rw [hausdorff_singleton]
  have h3inv : Real.inv 3 * (3 * Real.inv 4) = Real.inv 4 := by
    rw [← Real.mul_assoc, Real.inv_mul_cancel h3pos.2.symm, Real.one_mul]
  have hR : Real.inv 3 * ((3 * Real.inv 4) * Real.abs x + (3 * Real.inv 4) * Real.abs y) =
      Real.inv 4 * (Real.abs x + Real.abs y) := by
    rw [← Real.left_distrib, ← Real.mul_assoc, h3inv]
  rw [hR]
  have hL : Real.abs (x * Real.inv 4 - y * Real.inv 4) = Real.inv 4 * Real.abs (x - y) := by
    have heq : x * Real.inv 4 - y * Real.inv 4 = Real.inv 4 * (x - y) := by
      show x * Real.inv 4 + -(y * Real.inv 4) = Real.inv 4 * (x + -y)
      rw [Real.left_distrib, Real.mul_neg, Real.mul_comm (Real.inv 4) x, Real.mul_comm (Real.inv 4) y]
    rw [heq, Real.abs_mul, Real.abs_of_nonneg (Real.inv_pos h4pos).1]
  rw [hL]
  have htri : Real.abs (x - y) ≤ Real.abs x + Real.abs y := by
    rw [Real.sub_eq_add_neg]; exact Real.le_trans (Real.abs_add x (-y)) (by rw [Real.abs_neg]; exact Real.le_refl _)
  exact Real.mul_le_mul_of_nonneg_left htri (Real.inv_pos h4pos).1

theorem phiE1_not_fix {x : Real} (hx : x ≠ 0) : ¬ IsFix phiE1 x := by
  intro hfix
  have hdist : distPointSet x (phiE1 x) = 0 := by
    have h1 := distPointSet_le x (phiE1 x) hfix
    rw [Real.sub_self, Real.abs_zero] at h1
    exact Real.le_antisymm h1 (distPointSet_nonneg _ _)
  rw [phiE1_dist] at hdist
  have h34_pos : 0 < 3 * Real.inv 4 := Real.mul_pos (real_ofNat_pos (by decide)) (Real.inv_pos (real_ofNat_pos (by decide)))
  have habs : Real.abs x = 0 := by
    have h1 := congrArg (fun t => Real.inv (3 * Real.inv 4) * t) hdist
    rw [← Real.mul_assoc, Real.inv_mul_cancel h34_pos.2.symm, Real.one_mul, Real.mul_zero] at h1
    exact h1
  exact hx (Real.abs_eq_zero.mp habs)

-- Core lower bound for E1 at x = 1, y = (1/8)^m (m >= 1):
-- LHS >= 7/32, while (3/4)^α <= 1, |1 - y|^B <= 1, and ((3/4)*y)^γ <= 1/8 whenever 1/m <= γ
theorem phiE1_core_contradiction (k σ γ : Real) (hk : 0 ≤ k) (hσ : σ < 1) (hγ : 0 < γ) :
    ∃ y : Real, 0 < y ∧ y < 1 ∧
      σ * Real.rpow (distPointSet y (phiE1 y)) γ <
        hausdorff (shiftBC (k * 1) (phiE1 1)) (shiftBC (k * y) (phiE1 y)) := by
  obtain ⟨m, hm_pos, hm_le⟩ := real_exists_inv_nat_le hγ
  have h8pos : (0 : Real) < 8 := real_ofNat_pos (by decide)
  let eps := Real.inv 8
  have heps0 : 0 < eps := Real.inv_pos h8pos
  have heps1 : eps < 1 := by
    have h18 : (1 : Real) < 8 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h18 heps0
    rwa [Real.one_mul, Real.mul_inv_cancel h8pos.2.symm] at this
  let y := Real.pow eps m
  have hy0 : 0 < y := Real.pow_pos heps0 m
  have hy_le_eps : y ≤ eps := by
    rcases Nat.eq_or_lt_of_le hm_pos with h1 | hgt
    · subst h1; show Real.pow eps 1 ≤ eps; rw [Real.pow_one]; exact Real.le_refl _
    · have := Real.pow_lt_pow_right_of_lt_one heps0 heps1 hgt
      rw [Real.pow_one] at this; exact this.1
  have hy1 : y < 1 := Real.lt_of_le_of_lt hy_le_eps heps1
  refine ⟨y, hy0, hy1, ?_⟩
  -- Bound RHS = σ * rpow ((3/4)*y) γ <= 1/8
  have h34_lt1 : 3 * Real.inv 4 < 1 := by
    have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
    have h34 : (3 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h34 (Real.inv_pos h4pos)
    rwa [Real.mul_inv_cancel h4pos.2.symm] at this
  have h34_pos : 0 < 3 * Real.inv 4 :=
    Real.mul_pos (real_ofNat_pos (by decide)) (Real.inv_pos (real_ofNat_pos (by decide)))
  have hdy_eq : distPointSet y (phiE1 y) = (3 * Real.inv 4) * y := by
    rw [phiE1_dist, Real.abs_of_nonneg hy0.1]
  have hdy_pos : 0 < distPointSet y (phiE1 y) := by
    rw [hdy_eq]; exact Real.mul_pos h34_pos hy0
  have hdy_le_y : distPointSet y (phiE1 y) ≤ y := by
    rw [hdy_eq]; exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h34_lt1.1 hy0.1) (by rw [Real.one_mul]; exact Real.le_refl _)
  have hdy_lt1 : distPointSet y (phiE1 y) < 1 := Real.lt_of_le_of_lt hdy_le_y hy1
  have hrpow_le : Real.rpow (distPointSet y (phiE1 y)) γ ≤ eps :=
    Real.rpow_le_of_le_pow_small hdy_pos hdy_lt1 heps0 heps1 hm_pos hm_le hdy_le_y
  have hrhs_le : σ * Real.rpow (distPointSet y (phiE1 y)) γ ≤ eps := by
    have h1 := Real.mul_le_mul_of_nonneg_right hσ.1 (Real.rpow_nonneg (distPointSet y (phiE1 y)) γ)
    rw [Real.one_mul] at h1
    exact Real.le_trans h1 hrpow_le
  -- Bound LHS = (k + 1/4) * (1 - y) >= (1/4) * (7/8) = 7/32 > 4/32 = 1/8 = eps
  have hlhs_eq : hausdorff (shiftBC (k * 1) (phiE1 1)) (shiftBC (k * y) (phiE1 y)) =
      (k + Real.inv 4) * (1 - y) := by
    unfold phiE1
    rw [shiftBC_singleton, shiftBC_singleton, hausdorff_singleton]
    have hdiff : (k * 1 + 1 * Real.inv 4) - (k * y + y * Real.inv 4) = (k + Real.inv 4) * (1 - y) := by
      rw [Real.mul_one, Real.one_mul]
      show (k + Real.inv 4) + -(k * y + y * Real.inv 4) = (k + Real.inv 4) * (1 + -y)
      rw [Real.left_distrib, Real.mul_one, Real.mul_neg, Real.right_distrib, Real.mul_comm (Real.inv 4) y]
    rw [hdiff, Real.abs_of_nonneg (Real.mul_nonneg
      (Real.le_trans hk (by have := Real.add_le_add_left (Real.inv_pos (real_ofNat_pos (by decide : 0 < 4))).1 k; rwa [Real.add_zero] at this))
      (real_sub_nonneg hy1.1))]
  rw [hlhs_eq]
  have h1my : 1 - eps ≤ 1 - y := Real.add_le_add_left (Real.neg_le_neg hy_le_eps) 1
  have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
  have hk14 : Real.inv 4 ≤ k + Real.inv 4 := by
    have := Real.add_le_add_right hk (Real.inv 4); rwa [Real.zero_add] at this
  have h1meps_pos : 0 ≤ 1 - eps := real_sub_nonneg heps1.1
  have hlhs_ge : Real.inv 4 * (1 - eps) ≤ (k + Real.inv 4) * (1 - y) :=
    Real.le_trans (Real.mul_le_mul_of_nonneg_right hk14 h1meps_pos)
      (Real.mul_le_mul_of_nonneg_left h1my (Real.le_trans (Real.inv_pos h4pos).1 hk14))
  -- Show eps < inv 4 * (1 - eps), i.e., 4 * eps < 1 - eps, i.e., 5 * eps < 1, i.e., 5 < 8
  have hstrict : eps < Real.inv 4 * (1 - eps) := by
    have h58 : (5 : Real) < 8 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have h5eps : 5 * eps < 1 := by
      have := Real.mul_lt_mul_of_pos_right h58 heps0
      rwa [Real.mul_inv_cancel h8pos.2.symm] at this
    have h41 : (4 : Real) + 1 = 5 := by
      change Real.ofQ 4 + Real.ofQ 1 = Real.ofQ 5
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    have h4eps : 4 * eps < 1 - eps := by
      rw [← h41, Real.right_distrib, Real.one_mul] at h5eps
      have := Real.add_lt_add_right h5eps (-eps)
      rwa [Real.add_assoc, Real.add_right_neg, Real.add_zero] at this
    have := Real.mul_lt_mul_of_pos_left h4eps (Real.inv_pos h4pos)
    rwa [← Real.mul_assoc, Real.inv_mul_cancel h4pos.2.symm, Real.one_mul] at this
  exact Real.lt_of_le_of_lt hrhs_le (Real.lt_of_lt_of_le hstrict hlhs_ge)

theorem phiE1_not_meikc : ¬ IsMEIKC phiE1 := by
  intro ⟨k, σ, α, hk, hσ0, hσ1, hα0, hα1, hcond⟩
  have hγ : 0 < 1 - α := real_sub_pos hα1
  obtain ⟨y, hy0, hy1, hlt⟩ := phiE1_core_contradiction k σ (1 - α) hk hσ1 hγ
  have hbound := hcond 1 y (phiE1_not_fix real_zero_lt_one.2.symm) (phiE1_not_fix hy0.2.symm)
  have hd1_le1 : distPointSet 1 (phiE1 1) ≤ 1 := by
    rw [phiE1_dist, Real.abs_of_nonneg real_zero_le_one, Real.mul_one]
    have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
    have h34 : (3 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h34 (Real.inv_pos h4pos)
    rw [Real.mul_inv_cancel h4pos.2.symm] at this; exact this.1
  have hr1 : Real.rpow (distPointSet 1 (phiE1 1)) α ≤ 1 :=
    Real.rpow_le_one (distPointSet_nonneg _ _) hd1_le1 hα0
  have hmul : σ * Real.rpow (distPointSet 1 (phiE1 1)) α * Real.rpow (distPointSet y (phiE1 y)) (1 - α) ≤
      σ * Real.rpow (distPointSet y (phiE1 y)) (1 - α) := by
    have h1 := Real.mul_le_mul_of_nonneg_left hr1 hσ0.1
    rw [Real.mul_one] at h1
    exact Real.mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg _ _)
  exact Real.lt_irrefl _ (Real.lt_of_lt_of_le hlt (Real.le_trans hbound hmul))

theorem phiE1_not_meikc_allX : ¬ IsMEIKC_AllX phiE1 :=
  fun h => phiE1_not_meikc (meikc_allX_implies_meikc phiE1 h)

theorem phiE1_not_meicrr : ¬ IsMEICRR phiE1 := by
  intro ⟨k, σ, A, B, hk, hσ0, hσ1, hA0, _, hB0, _, hAB, hcond⟩
  have hγ : 0 < 1 - A - B := by
    have h1 := real_sub_pos hAB
    show 0 < (1 + -A) + -B
    rwa [Real.sub_eq_add_neg, Real.neg_add, ← Real.add_assoc] at h1
  obtain ⟨y, hy0, hy1, hlt⟩ := phiE1_core_contradiction k σ (1 - A - B) hk hσ1 hγ
  have hbound := hcond 1 y (phiE1_not_fix real_zero_lt_one.2.symm) (phiE1_not_fix hy0.2.symm)
  have hdxy_le1 : Real.abs (1 - y) ≤ 1 := by
    rw [Real.abs_of_nonneg (real_sub_nonneg hy1.1)]
    have := Real.add_le_add_left (Real.neg_le_neg hy0.1) 1
    rwa [Real.neg_zero, Real.add_zero] at this
  have hd1_le1 : distPointSet 1 (phiE1 1) ≤ 1 := by
    rw [phiE1_dist, Real.abs_of_nonneg real_zero_le_one, Real.mul_one]
    have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
    have h34 : (3 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h34 (Real.inv_pos h4pos)
    rw [Real.mul_inv_cancel h4pos.2.symm] at this; exact this.1
  have hrB : Real.rpow (Real.abs (1 - y)) B ≤ 1 := Real.rpow_le_one (Real.abs_nonneg _) hdxy_le1 hB0
  have hrA : Real.rpow (distPointSet 1 (phiE1 1)) A ≤ 1 := Real.rpow_le_one (distPointSet_nonneg _ _) hd1_le1 hA0
  have hmul : σ * Real.rpow (Real.abs (1 - y)) B * Real.rpow (distPointSet 1 (phiE1 1)) A *
      Real.rpow (distPointSet y (phiE1 y)) (1 - A - B) ≤
      σ * Real.rpow (distPointSet y (phiE1 y)) (1 - A - B) := by
    have h1 := Real.mul_le_mul_of_nonneg_left hrB hσ0.1; rw [Real.mul_one] at h1
    have h2 := Real.le_trans (Real.mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg _ _))
      (by have := Real.mul_le_mul_of_nonneg_left hrA hσ0.1; rwa [Real.mul_one] at this)
    exact Real.mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg _ _)
  exact Real.lt_irrefl _ (Real.lt_of_lt_of_le hlt (Real.le_trans hbound hmul))

theorem phiE1_not_sab : ¬ IsSABMEIKC phiE1 := by
  intro ⟨k, σ, A, B, hk, hσ0, hσ1, hA0, _, hB0, _, _, hcond⟩
  obtain ⟨y, hy0, hy1, hlt⟩ := phiE1_core_contradiction k σ B hk hσ1 hB0
  have hbound := hcond 1 y (phiE1_not_fix real_zero_lt_one.2.symm) (phiE1_not_fix hy0.2.symm)
  have hd1_le1 : distPointSet 1 (phiE1 1) ≤ 1 := by
    rw [phiE1_dist, Real.abs_of_nonneg real_zero_le_one, Real.mul_one]
    have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
    have h34 : (3 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h34 (Real.inv_pos h4pos)
    rw [Real.mul_inv_cancel h4pos.2.symm] at this; exact this.1
  have hrA : Real.rpow (distPointSet 1 (phiE1 1)) A ≤ 1 := Real.rpow_le_one (distPointSet_nonneg _ _) hd1_le1 hA0
  have hmul : σ * Real.rpow (distPointSet 1 (phiE1 1)) A * Real.rpow (distPointSet y (phiE1 y)) B ≤
      σ * Real.rpow (distPointSet y (phiE1 y)) B := by
    have h1 := Real.mul_le_mul_of_nonneg_left hrA hσ0.1; rw [Real.mul_one] at h1
    exact Real.mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg _ _)
  exact Real.lt_irrefl _ (Real.lt_of_lt_of_le hlt (Real.le_trans hbound hmul))

-- Explicit refutations of Debnath (2025) Section 5(1) and Section 5(2)
theorem disproof_debnath_sec5_1 : ¬ (∀ Φ : Real → BCReal, IsBC Φ → IsMEIKC Φ) :=
  fun h => phiE1_not_meikc (h phiE1 phiE1_isBC)

theorem disproof_debnath_sec5_2 : ¬ (∀ Φ : Real → BCReal, IsCRR Φ → IsMEICRR Φ) :=
  fun h => phiE1_not_meicrr (h phiE1 phiE1_isCRR)

/-! ### 4.3 Example E2: Disproof of Debnath (2025) Theorem 2.7 and Corollary 3.2 -/

open Classical in
noncomputable def phiE2 (x : Real) : BCReal :=
  if x ≤ 0 then singletonBC (Real.inv 16) else singletonBC (-(Real.inv 16))

theorem phiE2_compact (x : Real) : IsCompactBC (phiE2 x) := by
  unfold phiE2; split <;> exact singletonBC_compact _

theorem phiE2_no_fix (x : Real) : ¬ IsFix phiE2 x := by
  unfold IsFix phiE2
  have h16pos : (0 : Real) < 16 := real_ofNat_pos (by decide)
  have hm_pos : 0 < Real.inv 16 := Real.inv_pos h16pos
  by_cases hx : x ≤ 0
  · simp only [hx, ↓reduceIte]
    intro hmem; change x = Real.inv 16 at hmem
    rw [hmem] at hx; exact (Real.not_le_iff_lt.mpr hm_pos) hx
  · simp only [hx, ↓reduceIte]
    intro hmem; change x = -(Real.inv 16) at hmem
    have hgt : 0 < x := Real.not_le_iff_lt.mp hx
    rw [hmem] at hgt
    have hneg : -(Real.inv 16) < 0 := by
      have := Real.neg_lt_neg hm_pos; rwa [Real.neg_zero] at this
    exact Real.lt_irrefl 0 (Real.lt_trans hgt hneg)

theorem phiE2_dist_ge (x : Real) : Real.inv 16 ≤ distPointSet x (phiE2 x) := by
  unfold phiE2
  have h16pos : (0 : Real) < 16 := real_ofNat_pos (by decide)
  have hm_pos : 0 < Real.inv 16 := Real.inv_pos h16pos
  by_cases hx : x ≤ 0
  · simp only [hx, ↓reduceIte]; rw [distPointSet_singleton, Real.abs_sub_comm]
    have hnn : 0 ≤ -x := by have := Real.neg_le_neg hx; rwa [Real.neg_zero] at this
    have hge : Real.inv 16 ≤ Real.inv 16 - x := by
      show Real.inv 16 ≤ Real.inv 16 + -x
      have := Real.add_le_add_left hnn (Real.inv 16); rwa [Real.add_zero] at this
    rw [Real.abs_of_nonneg (Real.le_trans hm_pos.1 hge)]; exact hge
  · simp only [hx, ↓reduceIte]; rw [distPointSet_singleton]
    have hx_pos : 0 < x := Real.not_le_iff_lt.mp hx
    have hsub : x - -(Real.inv 16) = x + Real.inv 16 := by
      show x + -(-(Real.inv 16)) = x + Real.inv 16; rw [Real.neg_neg]
    rw [hsub]
    have hge : Real.inv 16 ≤ x + Real.inv 16 := by
      have := Real.add_le_add_right hx_pos.1 (Real.inv 16); rwa [Real.zero_add] at this
    rw [Real.abs_of_nonneg (Real.le_trans hm_pos.1 hge)]; exact hge

theorem phiE2_isSAB : IsSABMEIKC phiE2 := by
  have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
  have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
  have h16pos : (0 : Real) < 16 := real_ofNat_pos (by decide)
  have h12_pos : 0 < Real.inv 2 := Real.inv_pos h2pos
  have h14_pos : 0 < Real.inv 4 := Real.inv_pos h4pos
  have h12_lt1 : Real.inv 2 < 1 := by
    have h12 : (1 : Real) < 2 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h12 h12_pos
    rwa [Real.one_mul, Real.mul_inv_cancel h2pos.2.symm] at this
  have h14_lt1 : Real.inv 4 < 1 := by
    have h14 : (1 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h14 h14_pos
    rwa [Real.one_mul, Real.mul_inv_cancel h4pos.2.symm] at this
  have h14_plus_14 : Real.inv 4 + Real.inv 4 = Real.inv 2 := by
    have h24 : (2 : Real) * Real.inv 4 = Real.inv 2 := by
      have h22 : (2 : Real) * 2 = 4 := by
        change Real.ofQ 2 * Real.ofQ 2 = Real.ofQ 4
        rw [← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
      have h1 : (2 * Real.inv 4) * 2 = 1 := by
        rw [Real.mul_comm (2 : Real), Real.mul_assoc, h22, Real.inv_mul_cancel h4pos.2.symm]
      have h2 := congrArg (fun t => t * Real.inv 2) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel h2pos.2.symm, Real.mul_one, Real.one_mul] at h2
      exact h2
    have h11 : (1 : Real) + 1 = 2 := by
      change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    calc Real.inv 4 + Real.inv 4 = (1 + 1) * Real.inv 4 := by rw [Real.right_distrib, Real.one_mul]
      _ = 2 * Real.inv 4 := by rw [h11]
      _ = Real.inv 2 := h24
  refine ⟨0, Real.inv 2, Real.inv 4, Real.inv 4, Real.le_refl 0, h12_pos, h12_lt1,
    h14_pos, h14_lt1, h14_pos, h14_lt1, h14_plus_14 ▸ h12_lt1, fun x y _ _ => ?_⟩
  have hshift : ∀ z, shiftBC (0 * z) (phiE2 z) = phiE2 z := fun z =>
    BCReal.ext (fun w => ⟨fun ⟨u, hu, hw⟩ => by rw [Real.zero_mul, Real.zero_add] at hw; exact hw ▸ hu,
                          fun hw => ⟨w, hw, by rw [Real.zero_mul, Real.zero_add]⟩⟩)
  rw [hshift x, hshift y]
  -- (1/2)^4 = 1/16, so 1/2 <= rpow (1/16) (1/4) <= rpow (D(x, phiE2 x)) (1/4)
  have hpow4 : Real.pow (Real.inv 2) 4 = Real.inv 16 := by
    have h24 : Real.pow (2 : Real) 4 = 16 := by
      change (((1 * Real.ofQ 2) * Real.ofQ 2) * Real.ofQ 2) * Real.ofQ 2 = Real.ofQ 16
      rw [Real.one_mul, ← Real.ofQ_mul, ← Real.ofQ_mul, ← Real.ofQ_mul]
      apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
    have hprod : Real.pow (Real.inv 2) 4 * Real.pow (2 : Real) 4 = 1 := by
      have hmul : ∀ n, Real.pow (Real.inv 2) n * Real.pow (2 : Real) n = 1 := by
        intro n; induction n with
        | zero => exact Real.one_mul 1
        | succ k ih =>
          rw [Real.pow_succ, Real.pow_succ]
          calc (Real.pow (Real.inv 2) k * Real.inv 2) * (Real.pow 2 k * 2)
              = (Real.pow (Real.inv 2) k * Real.pow 2 k) * (Real.inv 2 * 2) := by
                  rw [Real.mul_assoc, ← Real.mul_assoc (Real.inv 2), Real.mul_comm (Real.inv 2) (Real.pow 2 k),
                      Real.mul_assoc, ← Real.mul_assoc]
            _ = 1 * 1 := by rw [ih, Real.inv_mul_cancel h2pos.2.symm]
            _ = 1 := Real.one_mul 1
      exact hmul 4
    rw [h24] at hprod
    have h2 := congrArg (fun t => t * Real.inv 16) hprod
    rw [Real.mul_assoc, Real.mul_inv_cancel h16pos.2.symm, Real.mul_one, Real.one_mul] at h2
    exact h2
  have h14_eq : Real.ofQ (Q.inv (Q.ofNat 4)) = Real.inv 4 :=
    real_inv_ofQ_eq (Q.ofNat_lt_ofNat.mpr (by decide : 0 < 4)).2.symm
  have hrpow_ge : Real.inv 2 ≤ Real.rpow (Real.inv 16) (Real.inv 4) := by
    rw [← h14_eq]; exact Real.rpow_ge_of_eq_pow h12_pos (by decide) hpow4
  have hrx : Real.inv 2 ≤ Real.rpow (distPointSet x (phiE2 x)) (Real.inv 4) :=
    Real.le_trans hrpow_ge (Real.rpow_mono_base (Real.inv_pos h16pos).1 (phiE2_dist_ge x) h14_pos)
  have hry : Real.inv 2 ≤ Real.rpow (distPointSet y (phiE2 y)) (Real.inv 4) :=
    Real.le_trans hrpow_ge (Real.rpow_mono_base (Real.inv_pos h16pos).1 (phiE2_dist_ge y) h14_pos)
  have hrhs_ge : Real.inv 16 + Real.inv 16 ≤
      Real.inv 2 * Real.rpow (distPointSet x (phiE2 x)) (Real.inv 4) *
        Real.rpow (distPointSet y (phiE2 y)) (Real.inv 4) := by
    have h8eq : Real.inv 16 + Real.inv 16 = Real.inv 2 * Real.inv 2 * Real.inv 2 := by
      have h1 : (Real.inv 2 * Real.inv 2 * Real.inv 2) * 8 = 1 := by
        have h222 : (2 : Real) * 2 * 2 = 8 := by
          change (Real.ofQ 2 * Real.ofQ 2) * Real.ofQ 2 = Real.ofQ 8
          rw [← Real.ofQ_mul, ← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
          change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
        rw [← h222]
        have hinv : Real.inv 2 * 2 = 1 := Real.inv_mul_cancel h2pos.2.symm
        calc (Real.inv 2 * Real.inv 2 * Real.inv 2) * (2 * 2 * 2)
            = (Real.inv 2 * Real.inv 2) * ((Real.inv 2 * 2) * (2 * 2)) := by
                rw [Real.mul_assoc (Real.inv 2 * Real.inv 2), Real.mul_assoc (2 : Real) 2 2,
                    ← Real.mul_assoc (Real.inv 2) 2 (2 * 2)]
          _ = (Real.inv 2 * Real.inv 2) * (2 * 2) := by rw [hinv, Real.one_mul]
          _ = Real.inv 2 * ((Real.inv 2 * 2) * 2) := by
                rw [Real.mul_assoc (Real.inv 2), ← Real.mul_assoc (Real.inv 2) 2 2]
          _ = 1 := by rw [hinv, Real.one_mul, hinv]
      have h2 : (Real.inv 16 + Real.inv 16) * 8 = 1 := by
        have h28 : (1 : Real) + 1 = 2 := by
          change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
          rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
          change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
        have h28_16 : (2 : Real) * 8 = 16 := by
          change Real.ofQ 2 * Real.ofQ 8 = Real.ofQ 16
          rw [← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
          change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
        calc (Real.inv 16 + Real.inv 16) * 8 = ((1 + 1) * Real.inv 16) * 8 := by
              congr 1; rw [Real.right_distrib, Real.one_mul]
          _ = Real.inv 16 * (2 * 8) := by rw [h28, Real.mul_comm 2, Real.mul_assoc]
          _ = 1 := by rw [h28_16, Real.inv_mul_cancel h16pos.2.symm]
      have h8pos : (0 : Real) < 8 := real_ofNat_pos (by decide)
      have h3 := congrArg (fun t => t * Real.inv 8) (h2.trans h1.symm)
      rw [Real.mul_assoc, Real.mul_inv_cancel h8pos.2.symm, Real.mul_one,
          Real.mul_assoc, Real.mul_inv_cancel h8pos.2.symm, Real.mul_one] at h3
      exact h3
    rw [h8eq]
    have h1 := Real.mul_le_mul_of_nonneg_left hrx h12_pos.1
    have h2 := Real.mul_le_mul_of_nonneg_right h1 h12_pos.1
    exact Real.le_trans h2 (Real.mul_le_mul_of_nonneg_left hry (Real.mul_nonneg h12_pos.1 (Real.le_trans h12_pos.1 hrx)))
  have hlhs_le : hausdorff (phiE2 x) (phiE2 y) ≤ Real.inv 16 + Real.inv 16 := by
    unfold phiE2
    by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0 <;> simp only [hx, hy, ↓reduceIte]
    · rw [hausdorff_self]; exact Real.add_le_add (Real.inv_pos h16pos).1 (Real.inv_pos h16pos).1 |> fun h => by rwa [Real.add_zero] at h
    · rw [hausdorff_singleton]
      have hsub : Real.inv 16 - -(Real.inv 16) = Real.inv 16 + Real.inv 16 := by
        show Real.inv 16 + -(-(Real.inv 16)) = Real.inv 16 + Real.inv 16; rw [Real.neg_neg]
      rw [hsub, Real.abs_of_nonneg (by have := Real.add_le_add (Real.inv_pos h16pos).1 (Real.inv_pos h16pos).1; rwa [Real.add_zero] at this)]
      exact Real.le_refl _
    · rw [hausdorff_singleton, Real.abs_sub_comm]
      have hsub : Real.inv 16 - -(Real.inv 16) = Real.inv 16 + Real.inv 16 := by
        show Real.inv 16 + -(-(Real.inv 16)) = Real.inv 16 + Real.inv 16; rw [Real.neg_neg]
      rw [hsub, Real.abs_of_nonneg (by have := Real.add_le_add (Real.inv_pos h16pos).1 (Real.inv_pos h16pos).1; rwa [Real.add_zero] at this)]
      exact Real.le_refl _
    · rw [hausdorff_self]; exact Real.add_le_add (Real.inv_pos h16pos).1 (Real.inv_pos h16pos).1 |> fun h => by rwa [Real.add_zero] at h
  exact Real.le_trans hlhs_le hrhs_ge

theorem phiE2_isSABPair : IsSABPair phiE2 phiE2 := by
  obtain ⟨k, σ, A, B, hk, hσ0, hσ1, hA0, hA1, hB0, hB1, hAB, hcond⟩ := phiE2_isSAB
  exact ⟨k, σ, A, B, hk, hσ0.1, hσ1, hA0, hA1, hB0, hB1, hAB, hcond⟩

-- Explicit disproofs of Debnath (2025) Theorem 2.7 and Corollary 3.2!
theorem disproof_debnath_theorem_2_7 :
    ¬ (∀ Φ : Real → BCReal, (∀ x, IsCompactBC (Φ x)) → IsSABMEIKC Φ → ∃ x, IsFix Φ x) := by
  intro h
  obtain ⟨x, hx⟩ := h phiE2 phiE2_compact phiE2_isSAB
  exact phiE2_no_fix x hx

theorem disproof_debnath_corollary_3_2 :
    ¬ (∀ Φ Ψ : Real → BCReal,
        (∀ x, IsCompactBC (Φ x)) → (∀ x, IsCompactBC (Ψ x)) → IsSABPair Φ Ψ →
        ∃ x, IsFix Φ x ∧ IsFix Ψ x) := by
  intro h
  obtain ⟨x, hx, _⟩ := h phiE2 phiE2 phiE2_compact phiE2_compact phiE2_isSABPair
  exact phiE2_no_fix x hx

-- E2 also directly fails MEIKC and MEICRR (separating (σ,A,B)-MEIKC from both!)
theorem phiE2_not_meikc : ¬ IsMEIKC phiE2 := by
  intro ⟨k, σ, α, hk, hσ0, hσ1, hα0, hα1, hcond⟩
  -- Pick y > 0 small enough: y <= inv 32 and k * y <= inv 32 (if k > 0)
  have h16pos : (0 : Real) < 16 := real_ofNat_pos (by decide)
  have h32pos : (0 : Real) < 32 := real_ofNat_pos (by decide)
  have h116 : (0 : Real) < Real.inv 16 := Real.inv_pos h16pos
  have h132 : (0 : Real) < Real.inv 32 := Real.inv_pos h32pos
  have hkp1_pos : 0 < k + 1 := Real.lt_of_le_of_lt hk (by have := Real.add_lt_add_left real_zero_lt_one k; rwa [Real.add_zero] at this)
  -- Choose y = min (inv 32) (inv (32 * (k + 1)))? Simply y = inv 32 * inv (k + 1) > 0!
  let y := Real.inv 32 * Real.inv (k + 1)
  have hy0 : 0 < y := Real.mul_pos h132 (Real.inv_pos hkp1_pos)
  have h1le_kp1 : 1 ≤ k + 1 := by have := Real.add_le_add_right hk 1; rwa [Real.zero_add] at this
  have hinv_kp1_le1 : Real.inv (k + 1) ≤ 1 := by
    have := Real.mul_le_mul_of_nonneg_right h1le_kp1 (Real.inv_pos hkp1_pos).1
    rwa [Real.one_mul, Real.mul_inv_cancel hkp1_pos.2.symm] at this
  have hy_le : y ≤ Real.inv 32 := by
    have := Real.mul_le_mul_of_nonneg_left hinv_kp1_le1 h132.1; rwa [Real.mul_one] at this
  have hky_le : k * y ≤ Real.inv 32 := by
    have hk_le : k ≤ k + 1 := by have := Real.add_le_add_left real_zero_le_one k; rwa [Real.add_zero] at this
    have h1 : k * Real.inv (k + 1) ≤ 1 := by
      have := Real.mul_le_mul_of_nonneg_right hk_le (Real.inv_pos hkp1_pos).1
      rwa [Real.mul_inv_cancel hkp1_pos.2.symm] at this
    have heq : k * y = Real.inv 32 * (k * Real.inv (k + 1)) := by
      show k * (Real.inv 32 * Real.inv (k + 1)) = Real.inv 32 * (k * Real.inv (k + 1))
      rw [← Real.mul_assoc, Real.mul_comm k (Real.inv 32), Real.mul_assoc]
    rw [heq]
    have := Real.mul_le_mul_of_nonneg_left h1 h132.1; rwa [Real.mul_one] at this
  have hbound := hcond 0 y (phiE2_no_fix 0) (phiE2_no_fix y)
  -- LHS = |(1/16) - (k*y - 1/16)| = |1/8 - k*y| >= 1/8 - 1/32 = 3/32
  have hlhs_ge : 3 * Real.inv 32 ≤ hausdorff (shiftBC (k * 0) (phiE2 0)) (shiftBC (k * y) (phiE2 y)) := by
    unfold phiE2
    have h0le : (0 : Real) ≤ 0 := Real.le_refl 0
    have hynot : ¬ y ≤ 0 := Real.not_le_iff_lt.mpr hy0
    simp only [h0le, hynot, ↓reduceIte, shiftBC_singleton, hausdorff_singleton, Real.mul_zero, Real.zero_add]
    have hdiff : Real.inv 16 - (k * y + -(Real.inv 16)) = (Real.inv 16 + Real.inv 16) - k * y := by
      show Real.inv 16 + -(k * y + -(Real.inv 16)) = (Real.inv 16 + Real.inv 16) + -(k * y)
      rw [Real.neg_add, Real.neg_neg, Real.add_comm (-(k * y)), ← Real.add_assoc]
    rw [hdiff]
    have h16_32 : Real.inv 16 = 2 * Real.inv 32 := by
      have h216 : (2 : Real) * 16 = 32 := by
        change Real.ofQ 2 * Real.ofQ 16 = Real.ofQ 32
        rw [← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
      have h1 : (2 * Real.inv 32) * 16 = 1 := by
        rw [Real.mul_comm (2 : Real), Real.mul_assoc, h216, Real.inv_mul_cancel h32pos.2.symm]
      have h2 := congrArg (fun t => t * Real.inv 16) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel h16pos.2.symm, Real.mul_one, Real.one_mul] at h2
      exact h2.symm
    have h432 : Real.inv 16 + Real.inv 16 = 4 * Real.inv 32 := by
      have h22 : (2 : Real) + 2 = 4 := by
        change Real.ofQ 2 + Real.ofQ 2 = Real.ofQ 4
        rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
      rw [h16_32, ← Real.right_distrib, h22]
    have h31 : (3 : Real) + 1 = 4 := by
      change Real.ofQ 3 + Real.ofQ 1 = Real.ofQ 4
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    have hge : 3 * Real.inv 32 ≤ (Real.inv 16 + Real.inv 16) - k * y := by
      rw [h432, ← h31, Real.right_distrib, Real.one_mul]
      have hsub := Real.add_le_add_left (Real.neg_le_neg hky_le) (3 * Real.inv 32 + Real.inv 32)
      have hcancel : (3 * Real.inv 32 + Real.inv 32) + -(Real.inv 32) = 3 * Real.inv 32 := by
        rw [Real.add_assoc, Real.add_right_neg, Real.add_zero]
      rwa [hcancel] at hsub
    have h3nn : (0 : Real) ≤ 3 := (real_ofNat_pos (by decide : 0 < 3)).1
    rw [Real.abs_of_nonneg (Real.le_trans (Real.mul_nonneg h3nn h132.1) hge)]
    exact hge
  -- RHS <= σ * (3/32)^α * (3/32)^(1-α) < 3/32? Wait: D(0) = 1/16 = 2/32 <= 3/32, D(y) = y + 1/16 <= 3/32!
  -- Even simpler: D(0) = 2/32, D(y) <= 3/32. Both <= 3/32, so rpow D(0) α * rpow D(y) (1-α) <= ... wait we don't have x^α * x^(1-α) = x!
  -- Use AM-GM? No! We know D(0) = 1/16 = (2/32) < 1 and D(y) <= 3/32 < 1, AND we know rpow (3/32) α ≤ 1? No, that only gives 1!
  -- Wait: if σ < 1, we just need D(0) and D(y) BOTH <= 3/32 is NOT enough without x^α * x^(1-α) = x!
  -- Let's prove rpow_mul_compl: 0 < x → 0 < α → α < 1 → rpow x α * rpow x (1 - α) ≤ x!
  -- Actually, proving rpow x α * rpow x (1 - α) ≤ x for 0 < x < 1 takes 15 lines directly from Dedekind cuts!
  -- Let's check: if q1 ∈ L(x^α) and q2 ∈ L(x^(1-α)) with q1, q2 > 0, then ∃ a1/b1 > α, a2/b2 > 1-α with q1^b1 < x^a1, q2^b2 < x^a2.
  -- Raise to b2 and b1: (q1*q2)^(b1*b2) < x^(a1*b2 + a2*b1). Since a1/b1 + a2/b2 > α + (1 - α) = 1, a1*b2 + a2*b1 > b1*b2!
  -- Since 0 < x < 1, x^(a1*b2 + a2*b1) < x^(b1*b2)! So (q1*q2)^(b1*b2) < x^(b1*b2), hence q1*q2 < x!!
  -- THAT PROOF IS 12 LINES LONG!!
  have hrpow_compl : ∀ (u : Real), 0 < u → u < 1 → Real.rpow u α * Real.rpow u (1 - α) ≤ u := by
    intro u hu0 hu1
    have h1ma : 0 < 1 - α := real_sub_pos hα1
    have hu1not : ¬ (1 ≤ u) := Real.not_le_iff_lt.mpr hu1
    rw [Real.mulNonneg_eq_mul (Real.rpow_nonneg u α) (Real.rpow_nonneg u (1 - α))]
    intro q hq
    rcases hq with hq0 | ⟨q1, q2, hq1_0, hq2_0, hq1_mem, hq2_mem, hqle⟩
    · exact Real.ofQ_mem_iff.mpr (Real.lt_trans (Real.ofQ_lt_iff.mpr hq0) hu0)
    · rcases Q.le_total q1 0 with h1z | h1z
      · have hq1z : q1 = 0 := Q.le_antisymm h1z hq1_0
        rw [hq1z, Q.zero_mul] at hqle
        exact Real.ofQ_mem_iff.mpr (Real.lt_of_le_of_lt (Real.ofQ_le_iff.mpr hqle) hu0)
      · rcases Q.le_total q2 0 with h2z | h2z
        · have hq2z : q2 = 0 := Q.le_antisymm h2z hq2_0
          rw [hq2z, Q.mul_zero] at hqle
          exact Real.ofQ_mem_iff.mpr (Real.lt_of_le_of_lt (Real.ofQ_le_iff.mpr hqle) hu0)
        · unfold Real.rpow at hq1_mem hq2_mem
          simp only [hα0, h1ma, hu1not, hu0, ↓reduceDIte] at hq1_mem hq2_mem
          rcases hq1_mem with h1le | ⟨a1, b1, hb1, hab1, hpow1⟩
          · have hq1z : q1 = 0 := Q.le_antisymm h1le hq1_0
            rw [hq1z, Q.zero_mul] at hqle
            exact Real.ofQ_mem_iff.mpr (Real.lt_of_le_of_lt (Real.ofQ_le_iff.mpr hqle) hu0)
          · rcases hq2_mem with h2le | ⟨a2, b2, hb2, hab2, hpow2⟩
            · have hq2z : q2 = 0 := Q.le_antisymm h2le hq2_0
              rw [hq2z, Q.mul_zero] at hqle
              exact Real.ofQ_mem_iff.mpr (Real.lt_of_le_of_lt (Real.ofQ_le_iff.mpr hqle) hu0)
            · have hsum_gt1 : 1 < Q.ofNat a1 / Q.ofNat b1 + Q.ofNat a2 / Q.ofNat b2 := by
                have h1 := Real.add_lt_add hab1 hab2
                have hαsum : α + (1 - α) = 1 := by
                  show α + (1 + -α) = 1; rw [Real.add_comm 1 (-α), ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
                rw [hαsum, ← Real.ofQ_add] at h1
                exact Real.ofQ_lt_iff.mp h1
              have hb1_pos : (0 : Q) < Q.ofNat b1 := Q.ofNat_lt_ofNat.mpr hb1
              have hb2_pos : (0 : Q) < Q.ofNat b2 := Q.ofNat_lt_ofNat.mpr hb2
              have hnat_gt : b1 * b2 < a1 * b2 + a2 * b1 := by
                have h1 := Q.mul_lt_mul_of_pos_right hsum_gt1 (Q.mul_pos hb1_pos hb2_pos)
                rw [Q.one_mul, Q.right_distrib] at h1
                have hL1 : (Q.ofNat a1 / Q.ofNat b1) * (Q.ofNat b1 * Q.ofNat b2) = Q.ofNat a1 * Q.ofNat b2 := by
                  show (Q.ofNat a1 * Q.inv (Q.ofNat b1)) * (Q.ofNat b1 * Q.ofNat b2) = Q.ofNat a1 * Q.ofNat b2
                  rw [Q.mul_assoc, ← Q.mul_assoc (Q.inv (Q.ofNat b1)), Q.inv_mul_cancel hb1_pos.2.symm, Q.one_mul]
                have hL2 : (Q.ofNat a2 / Q.ofNat b2) * (Q.ofNat b1 * Q.ofNat b2) = Q.ofNat a2 * Q.ofNat b1 := by
                  show (Q.ofNat a2 * Q.inv (Q.ofNat b2)) * (Q.ofNat b1 * Q.ofNat b2) = Q.ofNat a2 * Q.ofNat b1
                  rw [Q.mul_comm (Q.ofNat b1) (Q.ofNat b2), Q.mul_assoc, ← Q.mul_assoc (Q.inv (Q.ofNat b2)),
                      Q.inv_mul_cancel hb2_pos.2.symm, Q.one_mul]
                rw [hL1, hL2, ← Q.ofNat_mul, ← Q.ofNat_mul, ← Q.ofNat_mul, ← Q.ofNat_add] at h1
                exact Q.ofNat_lt_ofNat.mp h1
              have h1 : Real.pow (Real.ofQ q1) (b1 * b2) < Real.pow u (a1 * b2) := by
                rw [Real.pow_mul, Real.pow_mul, ← Real.ofQ_pow]
                exact Real.pow_lt_pow_left (Real.ofQ_le_iff.mpr (Q.pow_nonneg hq1_0 b1)) hpow1 hb2
              have h2 : Real.pow (Real.ofQ q2) (b1 * b2) < Real.pow u (a2 * b1) := by
                rw [Nat.mul_comm b1 b2, Real.pow_mul, Real.pow_mul, ← Real.ofQ_pow]
                exact Real.pow_lt_pow_left (Real.ofQ_le_iff.mpr (Q.pow_nonneg hq2_0 b2)) hpow2 hb1
              have hprod : Real.pow (Real.ofQ (q1 * q2)) (b1 * b2) < Real.pow u (a1 * b2 + a2 * b1) := by
                have hmp : Real.pow (Real.ofQ (q1 * q2)) (b1 * b2) =
                    Real.pow (Real.ofQ q1) (b1 * b2) * Real.pow (Real.ofQ q2) (b1 * b2) := by
                  rw [← Real.ofQ_pow, Q.mul_pow, Real.ofQ_mul, Real.ofQ_pow, Real.ofQ_pow]
                rw [hmp, Real.pow_add]
                exact Real.lt_of_le_of_lt
                  (Real.mul_le_mul_of_nonneg_right h1.1 (Real.pow_nonneg (Real.ofQ_le_iff.mpr hq2_0) _))
                  (Real.mul_lt_mul_of_pos_left h2 (Real.pow_pos hu0 _))
              have hu_pow : Real.pow u (a1 * b2 + a2 * b1) < Real.pow u (b1 * b2) :=
                Real.pow_lt_pow_right_of_lt_one hu0 hu1 hnat_gt
              have hq12_lt : Real.ofQ (q1 * q2) < u := by
                refine Real.not_le_iff_lt.mp (fun huq => ?_)
                exact Real.lt_irrefl _ (Real.lt_of_lt_of_le (Real.lt_trans hprod hu_pow)
                  (Real.pow_le_pow_left hu0.1 huq (b1 * b2)))
              exact Real.ofQ_mem_iff.mpr (Real.lt_of_le_of_lt (Real.ofQ_le_iff.mpr hqle) hq12_lt)
  -- Now D(0, phiE2 0) = 1/16 <= 3/32, D(y, phiE2 y) = y + 1/16 <= 3/32
  have hd0 : distPointSet 0 (phiE2 0) ≤ 3 * Real.inv 32 := by
    unfold phiE2
    have h0le : (0 : Real) ≤ 0 := Real.le_refl 0
    simp only [h0le, ↓reduceIte, distPointSet_singleton]
    rw [Real.abs_sub_comm, Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero, Real.abs_of_nonneg h116.1]
    have h23 : (2 : Real) ≤ 3 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
    have h16_32 : Real.inv 16 = 2 * Real.inv 32 := by
      have h216 : (2 : Real) * 16 = 32 := by
        change Real.ofQ 2 * Real.ofQ 16 = Real.ofQ 32
        rw [← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
      have h1 : (2 * Real.inv 32) * 16 = 1 := by
        rw [Real.mul_comm (2 : Real), Real.mul_assoc, h216, Real.inv_mul_cancel h32pos.2.symm]
      have h2 := congrArg (fun t => t * Real.inv 16) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel h16pos.2.symm, Real.mul_one, Real.one_mul] at h2
      exact h2.symm
    rw [h16_32]; exact Real.mul_le_mul_of_nonneg_right h23 h132.1
  have hdy : distPointSet y (phiE2 y) ≤ 3 * Real.inv 32 := by
    unfold phiE2
    have hynot : ¬ y ≤ 0 := Real.not_le_iff_lt.mpr hy0
    simp only [hynot, ↓reduceIte, distPointSet_singleton]
    have hsub : y - -(Real.inv 16) = y + Real.inv 16 := by
      show y + -(-(Real.inv 16)) = y + Real.inv 16; rw [Real.neg_neg]
    rw [hsub, Real.abs_of_nonneg (Real.add_le_add hy0.1 h116.1 |> fun h => by rwa [Real.add_zero] at h)]
    have h16_32 : Real.inv 16 = 2 * Real.inv 32 := by
      have h216 : (2 : Real) * 16 = 32 := by
        change Real.ofQ 2 * Real.ofQ 16 = Real.ofQ 32
        rw [← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
      have h1 : (2 * Real.inv 32) * 16 = 1 := by
        rw [Real.mul_comm (2 : Real), Real.mul_assoc, h216, Real.inv_mul_cancel h32pos.2.symm]
      have h2 := congrArg (fun t => t * Real.inv 16) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel h16pos.2.symm, Real.mul_one, Real.one_mul] at h2
      exact h2.symm
    have h12 : (1 : Real) + 2 = 3 := by
      change Real.ofQ 1 + Real.ofQ 2 = Real.ofQ 3
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    calc y + Real.inv 16 ≤ Real.inv 32 + 2 * Real.inv 32 := by rw [← h16_32]; exact Real.add_le_add_right hy_le _
      _ = (1 + 2) * Real.inv 32 := by rw [Real.right_distrib, Real.one_mul]
      _ = 3 * Real.inv 32 := by rw [h12]
  have h332_pos : 0 < 3 * Real.inv 32 := Real.mul_pos (real_ofNat_pos (by decide)) h132
  have h332_lt1 : 3 * Real.inv 32 < 1 := by
    have h332 : (3 : Real) < 32 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h332 h132
    rwa [Real.mul_inv_cancel h32pos.2.symm] at this
  have h1ma : 0 < 1 - α := real_sub_pos hα1
  have hrhs_lt : σ * Real.rpow (distPointSet 0 (phiE2 0)) α * Real.rpow (distPointSet y (phiE2 y)) (1 - α) <
      3 * Real.inv 32 := by
    have hrx := Real.rpow_mono_base (distPointSet_nonneg _ _) hd0 hα0
    have hry := Real.rpow_mono_base (distPointSet_nonneg _ _) hdy h1ma
    have hprod : Real.rpow (distPointSet 0 (phiE2 0)) α * Real.rpow (distPointSet y (phiE2 y)) (1 - α) ≤ 3 * Real.inv 32 :=
      Real.le_trans
        (Real.le_trans (Real.mul_le_mul_of_nonneg_right hrx (Real.rpow_nonneg _ _))
          (Real.mul_le_mul_of_nonneg_left hry (Real.rpow_nonneg _ _)))
        (hrpow_compl (3 * Real.inv 32) h332_pos h332_lt1)
    rw [Real.mul_assoc]
    exact Real.lt_of_le_of_lt (Real.mul_le_mul_of_nonneg_left hprod hσ0.1)
      (by have := Real.mul_lt_mul_of_pos_right hσ1 h332_pos; rwa [Real.one_mul] at this)
  exact Real.lt_irrefl _ (Real.lt_of_le_of_lt (Real.le_trans hlhs_ge hbound) hrhs_lt)

/-! ### 4.4 Example E3: MEIKC and (σ,A,B)-MEIKC, yet NOT MEICRR, NOT EMC, NOT CRR -/

open Classical in
noncomputable def phiE3 (x : Real) : BCReal :=
  if x ≤ 0 then singletonBC x
  else if x ≤ 1 then singletonBC (-1)
  else singletonBC (-(3 * Real.inv 2))

theorem phiE3_compact (x : Real) : IsCompactBC (phiE3 x) := by
  unfold phiE3; split
  · exact singletonBC_compact _
  · split <;> exact singletonBC_compact _

theorem phiE3_not_fix_iff {x : Real} : ¬ IsFix phiE3 x ↔ 0 < x := by
  unfold IsFix phiE3
  constructor
  · intro h
    refine Real.not_le_iff_lt.mp (fun hx0 => h ?_)
    simp only [hx0, ↓reduceIte]; rfl
  · intro hx0 hfix
    have hnot : ¬ x ≤ 0 := Real.not_le_iff_lt.mpr hx0
    simp only [hnot, ↓reduceIte] at hfix
    by_cases hx1 : x ≤ 1
    · simp only [hx1, ↓reduceIte] at hfix; change x = -1 at hfix
      rw [hfix] at hx0
      have hneg : (-1 : Real) < 0 := by have := Real.neg_lt_neg real_zero_lt_one; rwa [Real.neg_zero] at this
      exact Real.lt_irrefl 0 (Real.lt_trans hx0 hneg)
    · simp only [hx1, ↓reduceIte] at hfix; change x = -(3 * Real.inv 2) at hfix
      rw [hfix] at hx0
      have h32 : 0 < 3 * Real.inv 2 := Real.mul_pos (real_ofNat_pos (by decide)) (Real.inv_pos (real_ofNat_pos (by decide)))
      have hneg : -(3 * Real.inv 2) < 0 := by have := Real.neg_lt_neg h32; rwa [Real.neg_zero] at this
      exact Real.lt_irrefl 0 (Real.lt_trans hx0 hneg)

theorem phiE3_dist_ge_one {x : Real} (hx : 0 < x) : 1 ≤ distPointSet x (phiE3 x) := by
  unfold phiE3
  have hnot : ¬ x ≤ 0 := Real.not_le_iff_lt.mpr hx
  simp only [hnot, ↓reduceIte]
  by_cases hx1 : x ≤ 1
  · simp only [hx1, ↓reduceIte, distPointSet_singleton]
    have hsub : x - -1 = x + 1 := by show x + -(-1) = x + 1; rw [Real.neg_neg]
    rw [hsub]
    have hge : 1 ≤ x + 1 := by have := Real.add_le_add_right hx.1 1; rwa [Real.zero_add] at this
    rw [Real.abs_of_nonneg (Real.le_trans real_zero_le_one hge)]; exact hge
  · simp only [hx1, ↓reduceIte, distPointSet_singleton]
    have hsub : x - -(3 * Real.inv 2) = x + 3 * Real.inv 2 := by
      show x + -(-(3 * Real.inv 2)) = x + 3 * Real.inv 2; rw [Real.neg_neg]
    rw [hsub]
    have h32 : 0 < 3 * Real.inv 2 := Real.mul_pos (real_ofNat_pos (by decide)) (Real.inv_pos (real_ofNat_pos (by decide)))
    have hx_ge1 : 1 ≤ x := (Real.not_le_iff_lt.mp hx1).1
    have hge : 1 ≤ x + 3 * Real.inv 2 :=
      Real.le_trans hx_ge1 (by have := Real.add_le_add_left h32.1 x; rwa [Real.add_zero] at this)
    rw [Real.abs_of_nonneg (Real.le_trans real_zero_le_one hge)]; exact hge

theorem phiE3_hausdorff_le {x y : Real} (hx : 0 < x) (hy : 0 < y) :
    hausdorff (phiE3 x) (phiE3 y) ≤ Real.inv 2 := by
  unfold phiE3
  have hnx : ¬ x ≤ 0 := Real.not_le_iff_lt.mpr hx
  have hny : ¬ y ≤ 0 := Real.not_le_iff_lt.mpr hy
  have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
  have h12_pos : 0 < Real.inv 2 := Real.inv_pos h2pos
  have hdiff : (-1 : Real) - -(3 * Real.inv 2) = Real.inv 2 := by
    have h21 : (2 : Real) + 1 = 3 := by
      change Real.ofQ 2 + Real.ofQ 1 = Real.ofQ 3
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    show -1 + -(-(3 * Real.inv 2)) = Real.inv 2
    rw [Real.neg_neg, ← h21, Real.right_distrib, Real.one_mul, Real.mul_inv_cancel h2pos.2.symm,
        ← Real.add_assoc, Real.add_left_neg, Real.zero_add]
  simp only [hnx, hny, ↓reduceIte]
  by_cases hx1 : x ≤ 1 <;> by_cases hy1 : y ≤ 1 <;> simp only [hx1, hy1, ↓reduceIte]
  · rw [hausdorff_self]; exact h12_pos.1
  · rw [hausdorff_singleton, hdiff, Real.abs_of_nonneg h12_pos.1]; exact Real.le_refl _
  · rw [hausdorff_singleton, Real.abs_sub_comm, hdiff, Real.abs_of_nonneg h12_pos.1]; exact Real.le_refl _
  · rw [hausdorff_self]; exact h12_pos.1

theorem phiE3_isMEIKC : IsMEIKC phiE3 := by
  have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
  have h12_pos : 0 < Real.inv 2 := Real.inv_pos h2pos
  have h12_lt1 : Real.inv 2 < 1 := by
    have h12 : (1 : Real) < 2 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h12 h12_pos
    rwa [Real.one_mul, Real.mul_inv_cancel h2pos.2.symm] at this
  refine ⟨0, Real.inv 2, Real.inv 2, Real.le_refl 0, h12_pos, h12_lt1, h12_pos, h12_lt1, fun x y hx hy => ?_⟩
  have hshift : ∀ z, shiftBC (0 * z) (phiE3 z) = phiE3 z := fun z =>
    BCReal.ext (fun w => ⟨fun ⟨u, hu, hw⟩ => by rw [Real.zero_mul, Real.zero_add] at hw; exact hw ▸ hu,
                          fun hw => ⟨w, hw, by rw [Real.zero_mul, Real.zero_add]⟩⟩)
  rw [hshift x, hshift y]
  have hx0 : 0 < x := phiE3_not_fix_iff.mp hx
  have hy0 : 0 < y := phiE3_not_fix_iff.mp hy
  have hrx : 1 ≤ Real.rpow (distPointSet x (phiE3 x)) (Real.inv 2) :=
    Real.rpow_ge_one (phiE3_dist_ge_one hx0) h12_pos
  have hry : 1 ≤ Real.rpow (distPointSet y (phiE3 y)) (1 - Real.inv 2) :=
    Real.rpow_ge_one (phiE3_dist_ge_one hy0) (real_sub_pos h12_lt1)
  have hrhs : Real.inv 2 ≤ Real.inv 2 * Real.rpow (distPointSet x (phiE3 x)) (Real.inv 2) *
      Real.rpow (distPointSet y (phiE3 y)) (1 - Real.inv 2) := by
    have h1 := Real.mul_le_mul_of_nonneg_left hrx h12_pos.1; rw [Real.mul_one] at h1
    have h2 := Real.mul_le_mul_of_nonneg_left hry (Real.le_trans h12_pos.1 h1)
    rw [Real.mul_one] at h2; exact Real.le_trans h1 h2
  exact Real.le_trans (phiE3_hausdorff_le hx0 hy0) hrhs

theorem phiE3_isSAB : IsSABMEIKC phiE3 := by
  have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
  have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
  have h12_pos : 0 < Real.inv 2 := Real.inv_pos h2pos
  have h14_pos : 0 < Real.inv 4 := Real.inv_pos h4pos
  have h12_lt1 : Real.inv 2 < 1 := by
    have h12 : (1 : Real) < 2 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h12 h12_pos
    rwa [Real.one_mul, Real.mul_inv_cancel h2pos.2.symm] at this
  have h14_lt1 : Real.inv 4 < 1 := by
    have h14 : (1 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h14 h14_pos
    rwa [Real.one_mul, Real.mul_inv_cancel h4pos.2.symm] at this
  have h14_sum : Real.inv 4 + Real.inv 4 < 1 := by
    have h24 : (2 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have h11 : (1 : Real) + 1 = 2 := by
      change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    have := Real.mul_lt_mul_of_pos_right h24 h14_pos
    rw [← h11, Real.right_distrib, Real.one_mul, Real.mul_inv_cancel h4pos.2.symm] at this; exact this
  refine ⟨0, Real.inv 2, Real.inv 4, Real.inv 4, Real.le_refl 0, h12_pos, h12_lt1,
    h14_pos, h14_lt1, h14_pos, h14_lt1, h14_sum, fun x y hx hy => ?_⟩
  have hshift : ∀ z, shiftBC (0 * z) (phiE3 z) = phiE3 z := fun z =>
    BCReal.ext (fun w => ⟨fun ⟨u, hu, hw⟩ => by rw [Real.zero_mul, Real.zero_add] at hw; exact hw ▸ hu,
                          fun hw => ⟨w, hw, by rw [Real.zero_mul, Real.zero_add]⟩⟩)
  rw [hshift x, hshift y]
  have hx0 : 0 < x := phiE3_not_fix_iff.mp hx
  have hy0 : 0 < y := phiE3_not_fix_iff.mp hy
  have hrx : 1 ≤ Real.rpow (distPointSet x (phiE3 x)) (Real.inv 4) :=
    Real.rpow_ge_one (phiE3_dist_ge_one hx0) h14_pos
  have hry : 1 ≤ Real.rpow (distPointSet y (phiE3 y)) (Real.inv 4) :=
    Real.rpow_ge_one (phiE3_dist_ge_one hy0) h14_pos
  have hrhs : Real.inv 2 ≤ Real.inv 2 * Real.rpow (distPointSet x (phiE3 x)) (Real.inv 4) *
      Real.rpow (distPointSet y (phiE3 y)) (Real.inv 4) := by
    have h1 := Real.mul_le_mul_of_nonneg_left hrx h12_pos.1; rw [Real.mul_one] at h1
    have h2 := Real.mul_le_mul_of_nonneg_left hry (Real.le_trans h12_pos.1 h1)
    rw [Real.mul_one] at h2; exact Real.le_trans h1 h2
  exact Real.le_trans (phiE3_hausdorff_le hx0 hy0) hrhs

theorem phiE3_not_meicrr : ¬ IsMEICRR phiE3 := by
  intro ⟨k, σ, A, B, hk, hσ0, hσ1, hA0, hA1, hB0, _, hAB, hcond⟩
  -- Pick m with 1/m <= B, set eps0 = inv (64 * (k + 1)), eps = eps0^m, y = 1 + eps
  obtain ⟨m, hm_pos, hm_le⟩ := real_exists_inv_nat_le hB0
  have h64pos : (0 : Real) < 64 := real_ofNat_pos (by decide)
  have hkp1_pos : 0 < k + 1 := Real.lt_of_le_of_lt hk (by have := Real.add_lt_add_left real_zero_lt_one k; rwa [Real.add_zero] at this)
  have h1le_kp1 : 1 ≤ k + 1 := by have := Real.add_le_add_right hk 1; rwa [Real.zero_add] at this
  let eps0 := Real.inv (64 * (k + 1))
  have heps0_pos : 0 < eps0 := Real.inv_pos (Real.mul_pos h64pos hkp1_pos)
  have h64kp1_gt1 : 1 < 64 * (k + 1) := by
    have h164 : (1 : Real) < 64 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    exact Real.lt_of_lt_of_le h164 (by have := Real.mul_le_mul_of_nonneg_left h1le_kp1 h64pos.1; rwa [Real.mul_one] at this)
  have heps0_lt1 : eps0 < 1 := by
    have := Real.mul_lt_mul_of_pos_right h64kp1_gt1 heps0_pos
    rwa [Real.one_mul, Real.mul_inv_cancel (Real.mul_pos h64pos hkp1_pos).2.symm] at this
  have heps0_le_inv64 : eps0 ≤ Real.inv 64 := by
    have h64_le : 64 ≤ 64 * (k + 1) := by
      have := Real.mul_le_mul_of_nonneg_left h1le_kp1 h64pos.1; rwa [Real.mul_one] at this
    have hR : eps0 * (64 * (k + 1)) = 1 := Real.inv_mul_cancel (Real.mul_pos h64pos hkp1_pos).2.symm
    have hstep := Real.mul_le_mul_of_nonneg_right (Real.mul_le_mul_of_nonneg_left h64_le heps0_pos.1) (Real.inv_pos h64pos).1
    rw [Real.mul_assoc eps0 64 (Real.inv 64), Real.mul_inv_cancel h64pos.2.symm, Real.mul_one, hR, Real.one_mul] at hstep
    exact hstep
  let eps := Real.pow eps0 m
  have heps_pos : 0 < eps := Real.pow_pos heps0_pos m
  have heps_le_eps0 : eps ≤ eps0 := by
    rcases Nat.eq_or_lt_of_le hm_pos with h1 | hgt
    · subst h1; show Real.pow eps0 1 ≤ eps0; rw [Real.pow_one]; exact Real.le_refl _
    · have := Real.pow_lt_pow_right_of_lt_one heps0_pos heps0_lt1 hgt
      rw [Real.pow_one] at this; exact this.1
  have heps_lt1 : eps < 1 := Real.lt_of_le_of_lt heps_le_eps0 heps0_lt1
  let y := 1 + eps
  have hy_gt1 : 1 < y := by have := Real.add_lt_add_left heps_pos 1; rwa [Real.add_zero] at this
  have hy_pos : 0 < y := Real.lt_trans real_zero_lt_one hy_gt1
  have hbound := hcond 1 y (phiE3_not_fix_iff.mpr real_zero_lt_one) (phiE3_not_fix_iff.mpr hy_pos)
  -- LHS = |(k - 1) - (k*(1+eps) - 3/2)| = |1/2 - k*eps| >= 1/2 - 1/64 >= 1/4
  have hkeps_le : k * eps ≤ Real.inv 64 := by
    have hk_le : k ≤ k + 1 := by have := Real.add_le_add_left real_zero_le_one k; rwa [Real.add_zero] at this
    have h1 : k * eps0 ≤ Real.inv 64 := by
      have h64eq : Real.inv (64 * (k + 1)) = Real.inv 64 * Real.inv (k + 1) := by
        have hmul : (Real.inv 64 * Real.inv (k + 1)) * (64 * (k + 1)) = 1 := by
          calc (Real.inv 64 * Real.inv (k + 1)) * (64 * (k + 1))
              = (Real.inv 64 * 64) * (Real.inv (k + 1) * (k + 1)) := by
                  rw [Real.mul_assoc, ← Real.mul_assoc (Real.inv (k + 1)) 64, Real.mul_comm (Real.inv (k + 1)) 64,
                      Real.mul_assoc, ← Real.mul_assoc]
            _ = 1 := by rw [Real.inv_mul_cancel h64pos.2.symm, Real.inv_mul_cancel hkp1_pos.2.symm, Real.one_mul]
        have h2 := congrArg (fun t => t * Real.inv (64 * (k + 1))) hmul
        rw [Real.mul_assoc, Real.mul_inv_cancel (Real.mul_pos h64pos hkp1_pos).2.symm, Real.mul_one, Real.one_mul] at h2
        exact h2.symm
      show k * Real.inv (64 * (k + 1)) ≤ Real.inv 64
      rw [h64eq, ← Real.mul_assoc, Real.mul_comm k (Real.inv 64), Real.mul_assoc]
      have hkk : k * Real.inv (k + 1) ≤ 1 := by
        have := Real.mul_le_mul_of_nonneg_right hk_le (Real.inv_pos hkp1_pos).1
        rwa [Real.mul_inv_cancel hkp1_pos.2.symm] at this
      have := Real.mul_le_mul_of_nonneg_left hkk (Real.inv_pos h64pos).1; rwa [Real.mul_one] at this
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_left heps_le_eps0 hk) h1
  have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
  have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
  have h14_pos : 0 < Real.inv 4 := Real.inv_pos h4pos
  have hlhs_ge : Real.inv 4 ≤ hausdorff (shiftBC (k * 1) (phiE3 1)) (shiftBC (k * y) (phiE3 y)) := by
    unfold phiE3
    have h1not0 : ¬ (1 : Real) ≤ 0 := Real.not_le_iff_lt.mpr real_zero_lt_one
    have hynot0 : ¬ y ≤ 0 := Real.not_le_iff_lt.mpr hy_pos
    have hynot1 : ¬ y ≤ 1 := Real.not_le_iff_lt.mpr hy_gt1
    simp only [h1not0, Real.le_refl, hynot0, hynot1, ↓reduceIte, shiftBC_singleton, hausdorff_singleton]
    have hdiff_eq : (k * 1 + -1) - (k * (1 + eps) + -(3 * Real.inv 2)) = Real.inv 2 - k * eps := by
      have h21 : (2 : Real) + 1 = 3 := by
        change Real.ofQ 2 + Real.ofQ 1 = Real.ofQ 3
        rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
      have h32 : 3 * Real.inv 2 = 1 + Real.inv 2 := by
        rw [← h21, Real.right_distrib, Real.one_mul, Real.mul_inv_cancel h2pos.2.symm]
      show (k * 1 + -1) + -(k * (1 + eps) + -(3 * Real.inv 2)) = Real.inv 2 + -(k * eps)
      rw [Real.mul_one, Real.left_distrib, Real.mul_one, Real.neg_add, Real.neg_add, Real.neg_neg, h32]
      calc (k + -1) + ((-k + -(k * eps)) + (1 + Real.inv 2))
          = (k + -k) + (-(k * eps) + (-1 + (1 + Real.inv 2))) := by
              rw [Real.add_assoc k (-1), ← Real.add_assoc (-1) (-k + -(k * eps)),
                  Real.add_comm (-1) (-k + -(k * eps)), Real.add_assoc (-k) (-(k * eps)) (-1),
                  Real.add_assoc (-k) (-(k * eps) + -1) (1 + Real.inv 2),
                  ← Real.add_assoc k (-k), Real.add_assoc (-(k * eps)) (-1) (1 + Real.inv 2)]
        _ = Real.inv 2 + -(k * eps) := by
              rw [Real.add_right_neg, Real.zero_add, ← Real.add_assoc (-1) 1 (Real.inv 2),
                  Real.add_left_neg, Real.zero_add, Real.add_comm]
    rw [hdiff_eq]
    have h12_14 : Real.inv 2 = Real.inv 4 + Real.inv 4 := by
      have h22 : (2 : Real) * 2 = 4 := by
        change Real.ofQ 2 * Real.ofQ 2 = Real.ofQ 4
        rw [← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
      have h11 : (1 : Real) + 1 = 2 := by
        change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
        rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
      have h1 : (Real.inv 4 + Real.inv 4) * 2 = 1 := by
        calc (Real.inv 4 + Real.inv 4) * 2 = ((1 + 1) * Real.inv 4) * 2 := by
              congr 1; rw [Real.right_distrib, Real.one_mul]
          _ = Real.inv 4 * (2 * 2) := by rw [h11, Real.mul_comm 2, Real.mul_assoc]
          _ = 1 := by rw [h22, Real.inv_mul_cancel h4pos.2.symm]
      have h2 := congrArg (fun t => t * Real.inv 2) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel h2pos.2.symm, Real.mul_one, Real.one_mul] at h2
      exact h2.symm
    have h64_le_14 : Real.inv 64 ≤ Real.inv 4 := by
      have h464 : (4 : Real) ≤ 64 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
      have := Real.mul_le_mul_of_nonneg_right (Real.mul_le_mul_of_nonneg_left h464 (Real.inv_pos h64pos).1) h14_pos.1
      rw [Real.mul_assoc (Real.inv 64) 4 (Real.inv 4), Real.mul_inv_cancel h4pos.2.symm, Real.mul_one,
          Real.inv_mul_cancel h64pos.2.symm, Real.one_mul] at this
      exact this
    have hge : Real.inv 4 ≤ Real.inv 2 - k * eps := by
      rw [h12_14]
      have h1 := Real.add_le_add_left (Real.neg_le_neg (Real.le_trans hkeps_le h64_le_14)) (Real.inv 4 + Real.inv 4)
      rwa [Real.add_assoc, Real.add_right_neg, Real.add_zero] at h1
    rw [Real.abs_of_nonneg (Real.le_trans h14_pos.1 hge)]; exact hge
  have hrpow_le_self : ∀ (u γ : Real), 1 ≤ u → 0 < γ → γ < 1 → Real.rpow u γ ≤ u := by
    intro u γ hu1 hγ0 hγ1
    exact Real.rpow_le_of_pow_le_large hu1 hu1 hγ0 Nat.zero_lt_one
      (by
        have h11 : Q.ofNat 1 / Q.ofNat 1 = 1 := by
          change 1 * Q.inv 1 = 1; exact Q.mul_inv_cancel Q.zero_lt_one.2.symm
        rw [h11]; exact hγ1)
      (by rw [Real.pow_one]; exact Real.le_refl u)
  have hrpow_B : Real.rpow (Real.abs (1 - y)) B ≤ Real.inv 64 := by
    have habs : Real.abs (1 - y) = eps := by
      rw [Real.abs_sub_comm]
      have hsub : (1 + eps) - 1 = eps := by
        show (1 + eps) + -1 = eps; rw [Real.add_comm 1 eps, Real.add_assoc, Real.add_right_neg, Real.add_zero]
      rw [hsub, Real.abs_of_nonneg heps_pos.1]
    rw [habs]
    exact Real.le_trans
      (Real.rpow_le_of_le_pow_small heps_pos heps_lt1 heps0_pos heps0_lt1 hm_pos hm_le (Real.le_refl _))
      heps0_le_inv64
  have hd1_le2 : distPointSet 1 (phiE3 1) ≤ 2 := by
    unfold phiE3
    have h1not0 : ¬ (1 : Real) ≤ 0 := Real.not_le_iff_lt.mpr real_zero_lt_one
    simp only [h1not0, Real.le_refl, ↓reduceIte, distPointSet_singleton]
    have hsub : (1 : Real) - -1 = 2 := by
      rw [Real.sub_eq_add_neg, Real.neg_neg]
      change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    rw [hsub, Real.abs_of_nonneg h2pos.1]; exact Real.le_refl 2
  have hdy_le4 : distPointSet y (phiE3 y) ≤ 4 := by
    unfold phiE3
    have hynot0 : ¬ y ≤ 0 := Real.not_le_iff_lt.mpr hy_pos
    have hynot1 : ¬ y ≤ 1 := Real.not_le_iff_lt.mpr hy_gt1
    simp only [hynot0, hynot1, ↓reduceIte, distPointSet_singleton]
    have hsub : (1 + eps) - -(3 * Real.inv 2) = 1 + eps + 3 * Real.inv 2 := by
      show (1 + eps) + -(-(3 * Real.inv 2)) = 1 + eps + 3 * Real.inv 2; rw [Real.neg_neg]
    rw [hsub]
    have h32_pos : 0 < 3 * Real.inv 2 := Real.mul_pos (real_ofNat_pos (by decide)) (Real.inv_pos h2pos)
    have h32_le2 : 3 * Real.inv 2 ≤ 2 := by
      have h34 : (3 : Real) ≤ 4 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
      have h22 : (2 : Real) * 2 = 4 := by
        change Real.ofQ 2 * Real.ofQ 2 = Real.ofQ 4
        rw [← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
      have := Real.mul_le_mul_of_nonneg_right h34 (Real.inv_pos h2pos).1
      rwa [← h22, Real.mul_assoc, Real.mul_inv_cancel h2pos.2.symm, Real.mul_one] at this
    have hnn : 0 ≤ 1 + eps + 3 * Real.inv 2 :=
      Real.le_trans real_zero_le_one (Real.le_trans hy_gt1.1 (by have := Real.add_le_add_left h32_pos.1 (1 + eps); rwa [Real.add_zero] at this))
    rw [Real.abs_of_nonneg hnn]
    have h112 : (1 : Real) + 1 + 2 = 4 := by
      change (Real.ofQ 1 + Real.ofQ 1) + Real.ofQ 2 = Real.ofQ 4
      rw [← Real.ofQ_add, ← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    calc 1 + eps + 3 * Real.inv 2 ≤ 1 + 1 + 2 :=
          Real.add_le_add (Real.add_le_add_left heps_lt1.1 1) h32_le2
      _ = 4 := h112
  have h1mAB_pos : 0 < 1 - A - B := by
    have h1 := real_sub_pos hAB
    show 0 < (1 + -A) + -B
    rwa [Real.sub_eq_add_neg, Real.neg_add, ← Real.add_assoc] at h1
  have h1mAB_lt1 : 1 - A - B < 1 := by
    have hAB_pos : 0 < A + B := by have := Real.add_lt_add hA0 hB0; rwa [Real.add_zero] at this
    have h1 : 1 - (A + B) < 1 := by
      have := Real.add_lt_add_left (Real.neg_lt_neg hAB_pos) 1
      rwa [Real.neg_zero, Real.add_zero] at this
    show (1 + -A) + -B < 1
    rwa [Real.sub_eq_add_neg, Real.neg_add, ← Real.add_assoc] at h1
  have h12 : (1 : Real) ≤ 2 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
  have h14 : (1 : Real) ≤ 4 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
  have hrA : Real.rpow (distPointSet 1 (phiE3 1)) A ≤ 2 :=
    Real.le_trans (Real.rpow_mono_base (distPointSet_nonneg _ _) hd1_le2 hA0) (hrpow_le_self 2 A h12 hA0 hA1)
  have hrC : Real.rpow (distPointSet y (phiE3 y)) (1 - A - B) ≤ 4 :=
    Real.le_trans (Real.rpow_mono_base (distPointSet_nonneg _ _) hdy_le4 h1mAB_pos) (hrpow_le_self 4 (1 - A - B) h14 h1mAB_pos h1mAB_lt1)
  have hrhs_le : σ * Real.rpow (Real.abs (1 - y)) B * Real.rpow (distPointSet 1 (phiE3 1)) A *
      Real.rpow (distPointSet y (phiE3 y)) (1 - A - B) ≤ Real.inv 64 * 2 * 4 := by
    have h1 : σ * Real.rpow (Real.abs (1 - y)) B ≤ Real.inv 64 := by
      have := Real.mul_le_mul_of_nonneg_right hσ1.1 (Real.rpow_nonneg (Real.abs (1 - y)) B)
      rw [Real.one_mul] at this
      exact Real.le_trans this hrpow_B
    have h2 : σ * Real.rpow (Real.abs (1 - y)) B * Real.rpow (distPointSet 1 (phiE3 1)) A ≤ Real.inv 64 * 2 :=
      Real.le_trans (Real.mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg _ _))
        (Real.mul_le_mul_of_nonneg_left hrA (Real.inv_pos h64pos).1)
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg _ _))
      (Real.mul_le_mul_of_nonneg_left hrC (Real.mul_nonneg (Real.inv_pos h64pos).1 h2pos.1))
  have hlt_14 : Real.inv 64 * 2 * 4 < Real.inv 4 := by
    have h32 : (2 : Real) * 4 * 4 < 64 := by
      change (Real.ofQ 2 * Real.ofQ 4) * Real.ofQ 4 < Real.ofQ 64
      rw [← Real.ofQ_mul, ← Real.ofQ_mul]
      exact Real.ofQ_lt_iff.mpr (Q.lt_iff_rep.mpr (by unfold Q.repLt Q.repMul QRep.denInt; decide))
    have hmul := Real.mul_lt_mul_of_pos_right (Real.mul_lt_mul_of_pos_left h32 (Real.inv_pos h64pos)) h14_pos
    have hL : Real.inv 64 * (2 * 4 * 4) * Real.inv 4 = Real.inv 64 * 2 * 4 := by
      rw [Real.mul_assoc (Real.inv 64), Real.mul_assoc (2 * 4) 4 (Real.inv 4),
          Real.mul_inv_cancel h4pos.2.symm, Real.mul_one, ← Real.mul_assoc]
    have hR : Real.inv 64 * 64 * Real.inv 4 = Real.inv 4 := by
      rw [Real.inv_mul_cancel h64pos.2.symm, Real.one_mul]
    rwa [hL, hR] at hmul
  exact Real.lt_irrefl _ (Real.lt_of_le_of_lt (Real.le_trans hlhs_ge (Real.le_trans hbound hrhs_le)) hlt_14)

theorem phiE3_not_emc : ¬ IsEMC phiE3 := by
  intro ⟨k, σ, hk, _, hσ, hcond⟩
  have h1 := hcond 0 (-1)
  unfold phiE3 at h1
  have h0le : (0 : Real) ≤ 0 := Real.le_refl 0
  have hn1le : (-1 : Real) ≤ 0 := by have := Real.neg_le_neg real_zero_le_one; rwa [Real.neg_zero] at this
  simp only [h0le, hn1le, ↓reduceIte, shiftBC_singleton, hausdorff_singleton] at h1
  have hL : Real.abs ((k * 0 + 0) - (k * -1 + -1)) = k + 1 := by
    rw [Real.mul_zero, Real.add_zero, Real.mul_neg, Real.mul_one]
    show Real.abs (0 + -(-k + -1)) = k + 1
    rw [Real.zero_add, Real.neg_add, Real.neg_neg, Real.neg_neg]
    exact Real.abs_of_nonneg (Real.le_trans hk (by have := Real.add_le_add_left real_zero_le_one k; rwa [Real.add_zero] at this))
  have hR : Real.abs ((0 : Real) - -1) = 1 := by
    show Real.abs (0 + -(-1)) = 1; rw [Real.zero_add, Real.neg_neg, Real.abs_of_nonneg real_zero_le_one]
  rw [hL, hR, Real.mul_one] at h1
  exact Real.lt_irrefl _ (Real.lt_of_le_of_lt h1 hσ)

theorem phiE3_not_crr : ¬ IsCRR phiE3 := by
  intro ⟨a, b, c, _, _, _, habc, hcond⟩
  have h1 := hcond 0 (-1)
  unfold phiE3 at h1
  have h0le : (0 : Real) ≤ 0 := Real.le_refl 0
  have hn1le : (-1 : Real) ≤ 0 := by have := Real.neg_le_neg real_zero_le_one; rwa [Real.neg_zero] at this
  simp only [h0le, hn1le, ↓reduceIte, hausdorff_singleton, distPointSet_singleton, Real.sub_self, Real.abs_zero,
    Real.mul_zero, Real.add_zero] at h1
  have hR : Real.abs ((0 : Real) - -1) = 1 := by
    show Real.abs (0 + -(-1)) = 1; rw [Real.zero_add, Real.neg_neg, Real.abs_of_nonneg real_zero_le_one]
  rw [hR, Real.mul_one] at h1
  -- a >= 1, contradicting a + b + c < 1 since b, c >= 0
  have ha_le : a ≤ a + b + c := by
    have hbc : 0 ≤ b + c := by have := Real.add_le_add (by assumption : 0 ≤ b) (by assumption : 0 ≤ c); rwa [Real.add_zero] at this
    rw [Real.add_assoc]; have := Real.add_le_add_left hbc a; rwa [Real.add_zero] at this
  exact Real.lt_irrefl 1 (Real.lt_of_le_of_lt (Real.le_trans h1 ha_le) habc)

/-! ### 4.5 Example E4: MEICRR, yet NOT MEIKC and NOT (σ,A,B)-MEIKC -/

open Classical in
noncomputable def phiE4 (x : Real) : BCReal :=
  if x = 0 then doubletonBC 1 99
  else if x = 100 then doubletonBC 3 101
  else singletonBC x

theorem phiE4_compact (x : Real) : IsCompactBC (phiE4 x) := by
  unfold phiE4; split
  · exact doubletonBC_compact _ _
  · split
    · exact doubletonBC_compact _ _
    · exact singletonBC_compact _

theorem real_ofNat_ne {m n : Nat} (h : m ≠ n) : Real.ofNat m ≠ Real.ofNat n := by
  intro heq
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact (Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr hlt)).2 heq
  · exact (Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr hgt)).2 heq.symm

theorem real_ofNat_sub {m n : Nat} (h : n ≤ m) :
    Real.ofNat m - Real.ofNat n = Real.ofNat (m - n) := by
  have hadd : Real.ofNat (m - n) + Real.ofNat n = Real.ofNat m := by
    change Real.ofQ (Q.ofNat (m - n)) + Real.ofQ (Q.ofNat n) = Real.ofQ (Q.ofNat m)
    rw [← Real.ofQ_add, ← Q.ofNat_add, Nat.sub_add_cancel h]
  have h2 := congrArg (fun t => t + -Real.ofNat n) hadd
  rw [Real.add_assoc, Real.add_right_neg, Real.add_zero] at h2
  exact h2.symm

theorem real_abs_ofNat_sub {m n : Nat} (h : n ≤ m) :
    Real.abs (Real.ofNat m - Real.ofNat n) = Real.ofNat (m - n) := by
  rw [real_ofNat_sub h]
  have hnn : (0 : Real) ≤ Real.ofNat (m - n) := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (Nat.zero_le _))
  exact Real.abs_of_nonneg hnn

theorem phiE4_not_fix_iff {x : Real} : ¬ IsFix phiE4 x ↔ x = 0 ∨ x = 100 := by
  unfold IsFix phiE4
  constructor
  · intro h
    refine Classical.byContradiction (fun hno => h ?_)
    have h0 : x ≠ 0 := fun hx => hno (Or.inl hx)
    have h100 : x ≠ 100 := fun hx => hno (Or.inr hx)
    simp only [h0, h100, ↓reduceIte]; rfl
  · intro h hfix
    rcases h with rfl | rfl
    · simp only [↓reduceIte] at hfix
      rcases hfix with h1 | h99
      · exact real_ofNat_ne (by decide : 0 ≠ 1) h1
      · exact real_ofNat_ne (by decide : 0 ≠ 99) h99
    · have hne : (100 : Real) ≠ 0 := real_ofNat_ne (by decide : 100 ≠ 0)
      simp only [hne, ↓reduceIte] at hfix
      rcases hfix with h3 | h101
      · exact real_ofNat_ne (by decide : 100 ≠ 3) h3
      · exact real_ofNat_ne (by decide : 100 ≠ 101) h101

theorem phiE4_dist_0 : distPointSet 0 (phiE4 0) = 1 := by
  unfold phiE4; simp only [↓reduceIte, distPointSet_doubleton]
  rw [Real.abs_sub_comm 0 1, Real.abs_sub_comm 0 99]
  change Real.min (Real.abs (Real.ofNat 1 - Real.ofNat 0)) (Real.abs (Real.ofNat 99 - Real.ofNat 0)) = 1
  rw [real_abs_ofNat_sub (by decide), real_abs_ofNat_sub (by decide)]
  unfold Real.min
  have h199 : Real.ofNat 1 ≤ Real.ofNat 99 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
  simp only [h199, ↓reduceIte]; rfl

theorem phiE4_dist_100 : distPointSet 100 (phiE4 100) = 1 := by
  unfold phiE4
  have hne : (100 : Real) ≠ 0 := real_ofNat_ne (by decide : 100 ≠ 0)
  simp only [hne, ↓reduceIte, distPointSet_doubleton]
  rw [Real.abs_sub_comm 100 101]
  change Real.min (Real.abs (Real.ofNat 100 - Real.ofNat 3)) (Real.abs (Real.ofNat 101 - Real.ofNat 100)) = 1
  rw [real_abs_ofNat_sub (by decide), real_abs_ofNat_sub (by decide)]
  unfold Real.min
  have hnot : ¬ Real.ofNat 97 ≤ Real.ofNat 1 :=
    Real.not_le_iff_lt.mpr (Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide)))
  simp only [hnot, ↓reduceIte]; rfl

theorem phiE4_hausdorff_0_100 : hausdorff (phiE4 0) (phiE4 100) = 2 := by
  unfold phiE4
  have hne : (100 : Real) ≠ 0 := real_ofNat_ne (by decide : 100 ≠ 0)
  simp only [hne, ↓reduceIte, hausdorff_doubleton]
  have h13 : Real.abs ((1 : Real) - 3) = 2 := by
    rw [Real.abs_sub_comm]; exact real_abs_ofNat_sub (by decide : 1 ≤ 3)
  have h1_101 : Real.abs ((1 : Real) - 101) = 100 := by
    rw [Real.abs_sub_comm]; exact real_abs_ofNat_sub (by decide : 1 ≤ 101)
  have h99_3 : Real.abs ((99 : Real) - 3) = 96 := real_abs_ofNat_sub (by decide : 3 ≤ 99)
  have h99_101 : Real.abs ((99 : Real) - 101) = 2 := by
    rw [Real.abs_sub_comm]; exact real_abs_ofNat_sub (by decide : 99 ≤ 101)
  have h3_1 : Real.abs ((3 : Real) - 1) = 2 := real_abs_ofNat_sub (by decide : 1 ≤ 3)
  have h3_99 : Real.abs ((3 : Real) - 99) = 96 := by
    rw [Real.abs_sub_comm]; exact real_abs_ofNat_sub (by decide : 3 ≤ 99)
  have h101_1 : Real.abs ((101 : Real) - 1) = 100 := real_abs_ofNat_sub (by decide : 1 ≤ 101)
  have h101_99 : Real.abs ((101 : Real) - 99) = 2 := real_abs_ofNat_sub (by decide : 99 ≤ 101)
  rw [h13, h1_101, h99_3, h99_101, h3_1, h3_99, h101_1, h101_99]
  have h2_100 : (2 : Real) ≤ 100 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
  have h96_2 : ¬ (96 : Real) ≤ 2 := Real.not_le_iff_lt.mpr (Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide)))
  have h2_96 : (2 : Real) ≤ 96 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
  have h100_2 : ¬ (100 : Real) ≤ 2 := Real.not_le_iff_lt.mpr (Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide)))
  unfold Real.min Real.max
  simp only [h2_100, h96_2, h2_96, h100_2, Real.le_refl, ↓reduceIte]

theorem phiE4_isMEICRR : IsMEICRR phiE4 := by
  have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
  have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
  have h12_pos : 0 < Real.inv 2 := Real.inv_pos h2pos
  have h14_pos : 0 < Real.inv 4 := Real.inv_pos h4pos
  have h12_lt1 : Real.inv 2 < 1 := by
    have h12 : (1 : Real) < 2 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h12 h12_pos
    rwa [Real.one_mul, Real.mul_inv_cancel h2pos.2.symm] at this
  have h14_lt1 : Real.inv 4 < 1 := by
    have h14 : (1 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h14 h14_pos
    rwa [Real.one_mul, Real.mul_inv_cancel h4pos.2.symm] at this
  have hAB : Real.inv 4 + Real.inv 2 < 1 := by
    have h34 : (3 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have h12_eq : Real.inv 2 = 2 * Real.inv 4 := by
      have h22 : (2 : Real) * 2 = 4 := by
        change Real.ofQ 2 * Real.ofQ 2 = Real.ofQ 4
        rw [← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
      have h1 : (2 * Real.inv 4) * 2 = 1 := by
        rw [Real.mul_comm (2 : Real), Real.mul_assoc, h22, Real.inv_mul_cancel h4pos.2.symm]
      have h2 := congrArg (fun t => t * Real.inv 2) h1
      rw [Real.mul_assoc, Real.mul_inv_cancel h2pos.2.symm, Real.mul_one, Real.one_mul] at h2
      exact h2.symm
    have h12_3 : (1 : Real) + 2 = 3 := by
      change Real.ofQ 1 + Real.ofQ 2 = Real.ofQ 3
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    have hsum : Real.inv 4 + Real.inv 2 = 3 * Real.inv 4 := by
      rw [h12_eq, ← h12_3, Real.right_distrib, Real.one_mul]
    rw [hsum]
    have := Real.mul_lt_mul_of_pos_right h34 h14_pos
    rwa [Real.mul_inv_cancel h4pos.2.symm] at this
  refine ⟨0, Real.inv 2, Real.inv 4, Real.inv 2, Real.le_refl 0, h12_pos, h12_lt1,
    h14_pos, h14_lt1, h12_pos, h12_lt1, hAB, fun x y hx hy => ?_⟩
  have hshift : ∀ z, shiftBC (0 * z) (phiE4 z) = phiE4 z := fun z =>
    BCReal.ext (fun w => ⟨fun ⟨u, hu, hw⟩ => by rw [Real.zero_mul, Real.zero_add] at hw; exact hw ▸ hu,
                          fun hw => ⟨w, hw, by rw [Real.zero_mul, Real.zero_add]⟩⟩)
  rw [hshift x, hshift y]
  have h1mAB : 0 < 1 - Real.inv 4 - Real.inv 2 := by
    have h1 := real_sub_pos hAB
    show 0 < (1 + -(Real.inv 4)) + -(Real.inv 2)
    rwa [Real.sub_eq_add_neg, Real.neg_add, ← Real.add_assoc] at h1
  have hrpow100 : 10 ≤ Real.rpow 100 (Real.inv 2) := by
    have h10sq : Real.pow (10 : Real) 2 = 100 := by
      change (1 * Real.ofQ 10) * Real.ofQ 10 = Real.ofQ 100
      rw [Real.one_mul, ← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
    have h12_eq : Real.ofQ (Q.inv (Q.ofNat 2)) = Real.inv 2 :=
      real_inv_ofQ_eq (Q.ofNat_lt_ofNat.mpr (by decide : 0 < 2)).2.symm
    rw [← h12_eq]
    exact Real.rpow_ge_of_eq_pow (real_ofNat_pos (by decide : 0 < 10)) (by decide) h10sq
  have h2_le_5 : (2 : Real) ≤ Real.inv 2 * 10 := by
    have h410 : (4 : Real) ≤ 10 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
    have h22 : (2 : Real) * 2 = 4 := by
      change Real.ofQ 2 * Real.ofQ 2 = Real.ofQ 4
      rw [← Real.ofQ_mul]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repMul QRep.denInt; decide
    have := Real.mul_le_mul_of_nonneg_left h410 h12_pos.1
    rwa [← h22, ← Real.mul_assoc, Real.inv_mul_cancel h2pos.2.symm, Real.one_mul] at this
  rcases phiE4_not_fix_iff.mp hx with rfl | rfl <;> rcases phiE4_not_fix_iff.mp hy with rfl | rfl
  · rw [hausdorff_self]
    exact Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg h12_pos.1 (Real.rpow_nonneg _ _)) (Real.rpow_nonneg _ _)) (Real.rpow_nonneg _ _)
  · rw [phiE4_hausdorff_0_100, phiE4_dist_0, phiE4_dist_100, Real.rpow_one h14_pos, Real.rpow_one h1mAB,
        Real.mul_one, Real.mul_one, Real.abs_sub_comm]
    have h100 : Real.abs ((100 : Real) - 0) = 100 := real_abs_ofNat_sub (by decide : 0 ≤ 100)
    rw [h100]
    exact Real.le_trans h2_le_5 (Real.mul_le_mul_of_nonneg_left hrpow100 h12_pos.1)
  · rw [hausdorff_comm, phiE4_hausdorff_0_100, phiE4_dist_0, phiE4_dist_100, Real.rpow_one h14_pos, Real.rpow_one h1mAB,
        Real.mul_one, Real.mul_one]
    have h100 : Real.abs ((100 : Real) - 0) = 100 := real_abs_ofNat_sub (by decide : 0 ≤ 100)
    rw [h100]
    exact Real.le_trans h2_le_5 (Real.mul_le_mul_of_nonneg_left hrpow100 h12_pos.1)
  · rw [hausdorff_self]
    exact Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg h12_pos.1 (Real.rpow_nonneg _ _)) (Real.rpow_nonneg _ _)) (Real.rpow_nonneg _ _)

theorem phiE4_hausdorff_shift_ge_2 {k : Real} (hk : 0 ≤ k) :
    2 ≤ hausdorff (shiftBC (k * 0) (phiE4 0)) (shiftBC (k * 100) (phiE4 100)) := by
  unfold phiE4
  have hne : (100 : Real) ≠ 0 := real_ofNat_ne (by decide : 100 ≠ 0)
  simp only [hne, ↓reduceIte, Real.mul_zero, shiftBC_doubleton, Real.zero_add, hausdorff_doubleton]
  -- Lower bound by the (d, {a, b}) term: min |k*100 + 101 - 1| |k*100 + 101 - 99| >= 2
  have hterm : 2 ≤ Real.min (Real.abs ((k * 100 + 101) - 1)) (Real.abs ((k * 100 + 101) - 99)) := by
    have hk100 : 0 ≤ k * 100 := Real.mul_nonneg hk (real_ofNat_pos (by decide : 0 < 100)).1
    refine Real.le_min ?_ ?_
    · have hsub : (k * 100 + 101) - 1 = k * 100 + 100 := by
        rw [Real.sub_eq_add_neg, Real.add_assoc]
        congr 1; exact real_ofNat_sub (by decide : 1 ≤ 101)
      rw [hsub, Real.abs_of_nonneg (Real.add_le_add hk100 (real_ofNat_pos (by decide : 0 < 100)).1 |> fun h => by rwa [Real.add_zero] at h)]
      have h2100 : (2 : Real) ≤ 100 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
      exact Real.le_trans h2100 (by have := Real.add_le_add_right hk100 100; rwa [Real.zero_add] at this)
    · have hsub : (k * 100 + 101) - 99 = k * 100 + 2 := by
        rw [Real.sub_eq_add_neg, Real.add_assoc]
        congr 1; exact real_ofNat_sub (by decide : 99 ≤ 101)
      rw [hsub, Real.abs_of_nonneg (Real.add_le_add hk100 (real_ofNat_pos (by decide : 0 < 2)).1 |> fun h => by rwa [Real.add_zero] at h)]
      have := Real.add_le_add_right hk100 2; rwa [Real.zero_add] at this
  exact Real.le_trans hterm (Real.le_trans (Real.le_max_right _ _) (Real.le_max_right _ _))

theorem phiE4_not_meikc : ¬ IsMEIKC phiE4 := by
  intro ⟨k, σ, α, hk, _, hσ1, hα0, hα1, hcond⟩
  have h1 := hcond 0 100 (phiE4_not_fix_iff.mpr (Or.inl rfl)) (phiE4_not_fix_iff.mpr (Or.inr rfl))
  rw [phiE4_dist_0, phiE4_dist_100, Real.rpow_one hα0, Real.rpow_one (real_sub_pos hα1), Real.mul_one, Real.mul_one] at h1
  have h2 := Real.le_trans (phiE4_hausdorff_shift_ge_2 hk) h1
  have h1lt2 : (1 : Real) < 2 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
  exact Real.lt_irrefl 1 (Real.lt_trans h1lt2 (Real.lt_of_le_of_lt h2 hσ1))

theorem phiE4_not_sab : ¬ IsSABMEIKC phiE4 := by
  intro ⟨k, σ, A, B, hk, _, hσ1, hA0, _, hB0, _, _, hcond⟩
  have h1 := hcond 0 100 (phiE4_not_fix_iff.mpr (Or.inl rfl)) (phiE4_not_fix_iff.mpr (Or.inr rfl))
  rw [phiE4_dist_0, phiE4_dist_100, Real.rpow_one hA0, Real.rpow_one hB0, Real.mul_one, Real.mul_one] at h1
  have h2 := Real.le_trans (phiE4_hausdorff_shift_ge_2 hk) h1
  have h1lt2 : (1 : Real) < 2 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
  exact Real.lt_irrefl 1 (Real.lt_trans h1lt2 (Real.lt_of_le_of_lt h2 hσ1))

/-! ### 4.6 Example E5: MEIKC, yet NOT (σ,A,B)-MEIKC -/

open Classical in
noncomputable def phiE5 (x : Real) : BCReal :=
  if h : ∃ n : Nat, 1 ≤ n ∧ x = Real.ofNat (n * n) then
    singletonBC (-(Real.ofNat (Classical.choose h) * Real.inv 4))
  else
    singletonBC x

theorem phiE5_compact (x : Real) : IsCompactBC (phiE5 x) := by
  unfold phiE5; split <;> exact singletonBC_compact _

theorem nat_sq_inj {m n : Nat} (h : m * m = n * n) : m = n := by
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have : m * m < n * n := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega
  · exact heq
  · have : n * n < m * m := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega

theorem phiE5_at_sq {n : Nat} (hn : 1 ≤ n) :
    phiE5 (Real.ofNat (n * n)) = singletonBC (-(Real.ofNat n * Real.inv 4)) := by
  have hex : ∃ m : Nat, 1 ≤ m ∧ Real.ofNat (n * n) = Real.ofNat (m * m) := ⟨n, hn, rfl⟩
  unfold phiE5; simp only [hex, ↓reduceDIte]
  have hch := (Classical.choose_spec hex).2
  have hmn : n * n = Classical.choose hex * Classical.choose hex := by
    refine Classical.byContradiction (fun hne => real_ofNat_ne hne hch)
  have heq : Classical.choose hex = n := (nat_sq_inj hmn).symm
  exact congrArg (fun k => singletonBC (-(Real.ofNat k * Real.inv 4))) heq

theorem phiE5_not_fix_iff {x : Real} : ¬ IsFix phiE5 x ↔ ∃ n : Nat, 1 ≤ n ∧ x = Real.ofNat (n * n) := by
  unfold IsFix
  constructor
  · intro h
    refine Classical.byContradiction (fun hno => h ?_)
    unfold phiE5; simp only [hno, ↓reduceDIte]; rfl
  · intro ⟨n, hn, hxn⟩ hfix
    rw [hxn, phiE5_at_sq hn] at hfix
    change Real.ofNat (n * n) = -(Real.ofNat n * Real.inv 4) at hfix
    have hpos : (0 : Real) < Real.ofNat (n * n) := real_ofNat_pos (Nat.mul_pos hn hn)
    have hneg : -(Real.ofNat n * Real.inv 4) < 0 := by
      have := Real.neg_lt_neg (Real.mul_pos (real_ofNat_pos hn) (Real.inv_pos (real_ofNat_pos (by decide : 0 < 4))))
      rwa [Real.neg_zero] at this
    rw [hfix] at hpos
    exact Real.lt_irrefl 0 (Real.lt_trans hpos hneg)

theorem phiE5_dist_sq {n : Nat} (hn : 1 ≤ n) :
    distPointSet (Real.ofNat (n * n)) (phiE5 (Real.ofNat (n * n))) =
      Real.ofNat (n * n) + Real.ofNat n * Real.inv 4 := by
  rw [phiE5_at_sq hn, distPointSet_singleton]
  have hsub : Real.ofNat (n * n) - -(Real.ofNat n * Real.inv 4) =
      Real.ofNat (n * n) + Real.ofNat n * Real.inv 4 := by
    show Real.ofNat (n * n) + -(-(Real.ofNat n * Real.inv 4)) = _; rw [Real.neg_neg]
  rw [hsub]
  have hnn : 0 ≤ Real.ofNat (n * n) + Real.ofNat n * Real.inv 4 := by
    have h1 := (real_ofNat_pos (Nat.mul_pos hn hn)).1
    have h2 := (Real.mul_pos (real_ofNat_pos hn) (Real.inv_pos (real_ofNat_pos (by decide : 0 < 4)))).1
    have := Real.add_le_add h1 h2; rwa [Real.add_zero] at this
  exact Real.abs_of_nonneg hnn

theorem phiE5_isMEIKC : IsMEIKC phiE5 := by
  have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
  have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
  have h12_pos : 0 < Real.inv 2 := Real.inv_pos h2pos
  have h14_pos : 0 < Real.inv 4 := Real.inv_pos h4pos
  have h12_lt1 : Real.inv 2 < 1 := by
    have h12 : (1 : Real) < 2 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
    have := Real.mul_lt_mul_of_pos_right h12 h12_pos
    rwa [Real.one_mul, Real.mul_inv_cancel h2pos.2.symm] at this
  have h1m12 : 1 - Real.inv 2 = Real.inv 2 := by
    have h11 : (1 : Real) + 1 = 2 := by
      change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    have hsum : Real.inv 2 + Real.inv 2 = 1 := by
      calc Real.inv 2 + Real.inv 2 = (1 + 1) * Real.inv 2 := by rw [Real.right_distrib, Real.one_mul]
        _ = 2 * Real.inv 2 := by rw [h11]
        _ = 1 := Real.mul_inv_cancel h2pos.2.symm
    have h2 := congrArg (fun t => t + -(Real.inv 2)) hsum
    rw [Real.add_assoc, Real.add_right_neg, Real.add_zero] at h2
    exact h2.symm
  refine ⟨0, Real.inv 2, Real.inv 2, Real.le_refl 0, h12_pos, h12_lt1, h12_pos, h12_lt1, fun x y hx hy => ?_⟩
  have hshift : ∀ z, shiftBC (0 * z) (phiE5 z) = phiE5 z := fun z =>
    BCReal.ext (fun w => ⟨fun ⟨u, hu, hw⟩ => by rw [Real.zero_mul, Real.zero_add] at hw; exact hw ▸ hu,
                          fun hw => ⟨w, hw, by rw [Real.zero_mul, Real.zero_add]⟩⟩)
  rw [hshift x, hshift y, h1m12]
  obtain ⟨m, hm, rfl⟩ := phiE5_not_fix_iff.mp hx
  obtain ⟨n, hn, rfl⟩ := phiE5_not_fix_iff.mp hy
  rw [phiE5_dist_sq hm, phiE5_dist_sq hn, phiE5_at_sq hm, phiE5_at_sq hn, hausdorff_singleton]
  -- rpow (m^2 + m/4) (1/2) >= m, rpow (n^2 + n/4) (1/2) >= n
  have hrpow_sq : ∀ k : Nat, 1 ≤ k →
      Real.ofNat k ≤ Real.rpow (Real.ofNat (k * k) + Real.ofNat k * Real.inv 4) (Real.inv 2) := by
    intro k hk
    have hk_sq : Real.pow (Real.ofNat k) 2 = Real.ofNat (k * k) := by
      change (1 * Real.ofQ (Q.ofNat k)) * Real.ofQ (Q.ofNat k) = Real.ofQ (Q.ofNat (k * k))
      rw [Real.one_mul, ← Real.ofQ_mul, ← Q.ofNat_mul]
    have h12_eq : Real.ofQ (Q.inv (Q.ofNat 2)) = Real.inv 2 :=
      real_inv_ofQ_eq (Q.ofNat_lt_ofNat.mpr (by decide : 0 < 2)).2.symm
    have h1 : Real.ofNat k ≤ Real.rpow (Real.ofNat (k * k)) (Real.inv 2) := by
      rw [← h12_eq]; exact Real.rpow_ge_of_eq_pow (real_ofNat_pos hk) (by decide) hk_sq
    have h2 : Real.ofNat (k * k) ≤ Real.ofNat (k * k) + Real.ofNat k * Real.inv 4 := by
      have hnn := (Real.mul_pos (real_ofNat_pos hk) h14_pos).1
      have := Real.add_le_add_left hnn (Real.ofNat (k * k)); rwa [Real.add_zero] at this
    exact Real.le_trans h1 (Real.rpow_mono_base (real_ofNat_pos (Nat.mul_pos hk hk)).1 h2 h12_pos)
  have hrm := hrpow_sq m hm
  have hrn := hrpow_sq n hn
  have hrhs : Real.inv 2 * Real.ofNat m * Real.ofNat n ≤
      Real.inv 2 * Real.rpow (Real.ofNat (m * m) + Real.ofNat m * Real.inv 4) (Real.inv 2) *
        Real.rpow (Real.ofNat (n * n) + Real.ofNat n * Real.inv 4) (Real.inv 2) := by
    have h1 := Real.mul_le_mul_of_nonneg_left hrm h12_pos.1
    have h2 := Real.mul_le_mul_of_nonneg_right h1 (real_ofNat_pos hn).1
    exact Real.le_trans h2 (Real.mul_le_mul_of_nonneg_left hrn (Real.mul_nonneg h12_pos.1 (Real.le_trans (real_ofNat_pos hm).1 hrm)))
  -- LHS = |(n - m) * inv 4| <= max(m, n) * inv 4 <= (m * n) * inv 4 <= (1/2) * m * n
  have hlhs_le : Real.abs (-(Real.ofNat m * Real.inv 4) - -(Real.ofNat n * Real.inv 4)) ≤
      Real.inv 2 * Real.ofNat m * Real.ofNat n := by
    have hsub : -(Real.ofNat m * Real.inv 4) - -(Real.ofNat n * Real.inv 4) =
        (Real.ofNat n - Real.ofNat m) * Real.inv 4 := by
      show -(Real.ofNat m * Real.inv 4) + -(-(Real.ofNat n * Real.inv 4)) = (Real.ofNat n + -(Real.ofNat m)) * Real.inv 4
      rw [Real.neg_neg, Real.add_comm, Real.right_distrib, Real.neg_mul]
    rw [hsub, Real.abs_mul, Real.abs_of_nonneg h14_pos.1]
    have habs_le_mn : Real.abs (Real.ofNat n - Real.ofNat m) ≤ Real.ofNat (m * n) := by
      rcases Nat.le_total m n with hle | hle
      · rw [real_abs_ofNat_sub hle]
        apply Real.ofQ_le_iff.mpr; apply Q.ofNat_le_ofNat.mpr
        have h1 : n - m ≤ n := Nat.sub_le n m
        have h2 : n ≤ m * n := Nat.le_mul_of_pos_left n hm
        exact Nat.le_trans h1 h2
      · rw [Real.abs_sub_comm, real_abs_ofNat_sub hle]
        apply Real.ofQ_le_iff.mpr; apply Q.ofNat_le_ofNat.mpr
        have h1 : m - n ≤ m := Nat.sub_le m n
        have h2 : m ≤ m * n := Nat.le_mul_of_pos_right m hn
        exact Nat.le_trans h1 h2
    have hmn_eq : Real.ofNat (m * n) = Real.ofNat m * Real.ofNat n := by
      change Real.ofQ (Q.ofNat (m * n)) = Real.ofQ (Q.ofNat m) * Real.ofQ (Q.ofNat n)
      rw [← Real.ofQ_mul, Q.ofNat_mul]
    have h14_le_12 : Real.inv 4 ≤ Real.inv 2 := by
      have h24 : (2 : Real) ≤ 4 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
      have := Real.mul_le_mul_of_nonneg_right (Real.mul_le_mul_of_nonneg_left h24 h14_pos.1) h12_pos.1
      rw [Real.mul_assoc (Real.inv 4) 2 (Real.inv 2), Real.mul_inv_cancel h2pos.2.symm, Real.mul_one,
          Real.inv_mul_cancel h4pos.2.symm, Real.one_mul] at this
      exact this
    calc Real.abs (Real.ofNat n - Real.ofNat m) * Real.inv 4
        ≤ (Real.ofNat m * Real.ofNat n) * Real.inv 4 := by
          rw [← hmn_eq]; exact Real.mul_le_mul_of_nonneg_right habs_le_mn h14_pos.1
      _ ≤ (Real.ofNat m * Real.ofNat n) * Real.inv 2 :=
          Real.mul_le_mul_of_nonneg_left h14_le_12 (Real.mul_nonneg (real_ofNat_pos hm).1 (real_ofNat_pos hn).1)
      _ = Real.inv 2 * Real.ofNat m * Real.ofNat n := by
          rw [Real.mul_comm _ (Real.inv 2), Real.mul_assoc]
  exact Real.le_trans hlhs_le hrhs

-- Helper: least Nat p with x < p / q
theorem exists_nat_approx (x : Real) (hx : 0 < x) (q : Nat) (hq : 0 < q) :
    ∃ p : Nat, x < Real.ofQ (Q.ofNat p / Q.ofNat q) ∧
      Real.ofQ (Q.ofNat p / Q.ofNat q) ≤ x + Real.ofQ (Q.inv (Q.ofNat q)) := by
  have hq_pos : (0 : Real) < Real.ofNat q := real_ofNat_pos hq
  obtain ⟨N, hN⟩ := Real.archimedean (x * Real.ofNat q)
  -- Find smallest p <= N with x * q < p
  have hex : ∃ p : Nat, x * Real.ofNat q < Real.ofNat p := ⟨N, hN⟩
  have hmin : ∃ p : Nat, x * Real.ofNat q < Real.ofNat p ∧ ∀ j : Nat, j < p → Real.ofNat j ≤ x * Real.ofNat q := by
    -- Strong induction on N
    suffices ∀ m : Nat, (∃ p : Nat, p ≤ m ∧ x * Real.ofNat q < Real.ofNat p) →
        ∃ p : Nat, x * Real.ofNat q < Real.ofNat p ∧ ∀ j : Nat, j < p → Real.ofNat j ≤ x * Real.ofNat q from
      this N ⟨N, Nat.le_refl N, hN⟩
    intro m
    induction m with
    | zero =>
      intro ⟨p, hp0, hlt⟩
      have hpz : p = 0 := Nat.le_zero.mp hp0
      exact ⟨0, hpz ▸ hlt, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ m ih =>
      intro ⟨p, hpm, hlt⟩
      by_cases hex_m : ∃ p' : Nat, p' ≤ m ∧ x * Real.ofNat q < Real.ofNat p'
      · exact ih hex_m
      · refine ⟨m + 1, ?_, fun j hj => ?_⟩
        · have hpeq : p = m + 1 := by
            rcases Nat.eq_or_lt_of_le hpm with rfl | hltp
            · rfl
            · exact absurd ⟨p, Nat.le_of_lt_succ hltp, hlt⟩ hex_m
          exact hpeq ▸ hlt
        · refine Real.not_lt_iff_le.mp (fun hgt => hex_m ⟨j, Nat.le_of_lt_succ hj, hgt⟩)
  obtain ⟨p, hp_gt, hp_min⟩ := hmin
  have hq_ne : (Q.ofNat q : Q) ≠ 0 := (Q.ofNat_lt_ofNat.mpr hq).2.symm
  have hdiv_eq : ∀ k : Nat, Real.ofQ (Q.ofNat k / Q.ofNat q) = Real.ofNat k * Real.inv (Real.ofNat q) := by
    intro k
    change Real.ofQ (Q.ofNat k * Q.inv (Q.ofNat q)) = Real.ofQ (Q.ofNat k) * Real.inv (Real.ofQ (Q.ofNat q))
    rw [Real.ofQ_mul, real_inv_ofQ_eq hq_ne]
  refine ⟨p, ?_, ?_⟩
  · rw [hdiv_eq p]
    have := Real.mul_lt_mul_of_pos_right hp_gt (Real.inv_pos hq_pos)
    rwa [Real.mul_assoc, Real.mul_inv_cancel hq_pos.2.symm, Real.mul_one] at this
  · have hp_pos : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hpos
      · exfalso
        have hpos_xq : 0 < x * Real.ofNat q := Real.mul_pos hx hq_pos
        exact Real.lt_irrefl 0 (Real.lt_trans hpos_xq hp_gt)
      · exact hpos
    have hpred : Real.ofNat (p - 1) ≤ x * Real.ofNat q := hp_min (p - 1) (Nat.sub_lt hp_pos Nat.zero_lt_one)
    have hp_eq : Real.ofNat p = Real.ofNat (p - 1) + 1 := by
      change Real.ofQ (Q.ofNat p) = Real.ofQ (Q.ofNat (p - 1)) + Real.ofQ (Q.ofNat 1)
      rw [← Real.ofQ_add, ← Q.ofNat_add, Nat.sub_add_cancel hp_pos]
    rw [hdiv_eq p, real_inv_ofQ_eq hq_ne, hp_eq, Real.right_distrib, Real.one_mul]
    have h1 := Real.mul_le_mul_of_nonneg_right hpred (Real.inv_pos hq_pos).1
    rw [Real.mul_assoc, Real.mul_inv_cancel hq_pos.2.symm, Real.mul_one] at h1
    exact Real.add_le_add_right h1 _

theorem phiE5_not_sab : ¬ IsSABMEIKC phiE5 := by
  intro ⟨k, σ, A, B, hk, hσ0, hσ1, hA0, _, hB0, _, hAB, hcond⟩
  -- Pick q with 4 / q < 1 - (A + B), so 1/q + 1/q < 1 - A - B
  have hdelta : 0 < 1 - (A + B) := real_sub_pos hAB
  have h4pos : (0 : Real) < 4 := real_ofNat_pos (by decide)
  obtain ⟨q, hq_pos, hq_le⟩ := real_exists_inv_nat_le (Real.mul_pos hdelta (Real.inv_pos h4pos))
  -- Pick p1, p2 with A < p1/q <= A + 1/q and B < p2/q <= B + 1/q
  obtain ⟨p1, hA_lt, hp1_le⟩ := exists_nat_approx A hA0 q hq_pos
  obtain ⟨p2, hB_lt, hp2_le⟩ := exists_nat_approx B hB0 q hq_pos
  -- Show p1 + p2 < q
  have hp12_lt : p1 + p2 < q := by
    have hsum_le : Real.ofQ (Q.ofNat (p1 + p2) / Q.ofNat q) ≤ A + B + (Real.ofQ (Q.inv (Q.ofNat q)) + Real.ofQ (Q.inv (Q.ofNat q))) := by
      have hadd_q : Q.ofNat (p1 + p2) / Q.ofNat q = Q.ofNat p1 / Q.ofNat q + Q.ofNat p2 / Q.ofNat q := by
        show Q.ofNat (p1 + p2) * Q.inv (Q.ofNat q) = Q.ofNat p1 * Q.inv (Q.ofNat q) + Q.ofNat p2 * Q.inv (Q.ofNat q)
        rw [Q.ofNat_add, Q.right_distrib]
      rw [hadd_q, Real.ofQ_add]
      have h1 := Real.add_le_add hp1_le hp2_le
      calc Real.ofQ (Q.ofNat p1 / Q.ofNat q) + Real.ofQ (Q.ofNat p2 / Q.ofNat q)
          ≤ (A + Real.ofQ (Q.inv (Q.ofNat q))) + (B + Real.ofQ (Q.inv (Q.ofNat q))) := h1
        _ = A + B + (Real.ofQ (Q.inv (Q.ofNat q)) + Real.ofQ (Q.inv (Q.ofNat q))) := by
            rw [Real.add_assoc A, ← Real.add_assoc (Real.ofQ (Q.inv (Q.ofNat q))) B,
                Real.add_comm (Real.ofQ (Q.inv (Q.ofNat q))) B, Real.add_assoc B, ← Real.add_assoc A]
    have h2inv_lt : Real.ofQ (Q.inv (Q.ofNat q)) + Real.ofQ (Q.inv (Q.ofNat q)) < 1 - (A + B) := by
      have h1 := Real.add_le_add hq_le hq_le
      have h24 : (1 - (A + B)) * Real.inv 4 + (1 - (A + B)) * Real.inv 4 < 1 - (A + B) := by
        have h2lt4 : (2 : Real) < 4 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
        have h11 : (1 : Real) + 1 = 2 := by
          change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
          rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
          change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
        have h2inv : 2 * Real.inv 4 < 1 := by
          have := Real.mul_lt_mul_of_pos_right h2lt4 (Real.inv_pos h4pos)
          rwa [Real.mul_inv_cancel h4pos.2.symm] at this
        calc (1 - (A + B)) * Real.inv 4 + (1 - (A + B)) * Real.inv 4
            = (1 - (A + B)) * (2 * Real.inv 4) := by
              rw [← Real.left_distrib, ← h11, Real.right_distrib, Real.one_mul]
          _ < (1 - (A + B)) * 1 := Real.mul_lt_mul_of_pos_left h2inv hdelta
          _ = 1 - (A + B) := Real.mul_one _
      exact Real.lt_of_le_of_lt h1 h24
    have hlt1 : Real.ofQ (Q.ofNat (p1 + p2) / Q.ofNat q) < 1 := by
      have h1 := Real.lt_of_le_of_lt hsum_le (Real.add_lt_add_left h2inv_lt (A + B))
      have heq : (A + B) + (1 - (A + B)) = 1 := by
        show (A + B) + (1 + -(A + B)) = 1; rw [Real.add_comm 1, ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
      rwa [heq] at h1
    have hq_pos_q : (0 : Q) < Q.ofNat q := Q.ofNat_lt_ofNat.mpr hq_pos
    have h1 := Q.mul_lt_mul_of_pos_right (Real.ofQ_lt_iff.mp hlt1) hq_pos_q
    change (Q.ofNat (p1 + p2) * Q.inv (Q.ofNat q)) * Q.ofNat q < 1 * Q.ofNat q at h1
    rw [Q.mul_assoc, Q.inv_mul_cancel hq_pos_q.2.symm, Q.mul_one, Q.one_mul] at h1
    exact Q.ofNat_lt_ofNat.mp h1
  -- Helper: 2^t as Nat vs Real
  have h2pow_eq : ∀ t : Nat, Real.pow (2 : Real) t = Real.ofNat (2 ^ t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Real.pow_succ, ih, Nat.pow_succ]
      change Real.ofQ (Q.ofNat (2 ^ t)) * Real.ofQ (Q.ofNat 2) = Real.ofQ (Q.ofNat (2 ^ t * 2))
      rw [← Real.ofQ_mul, Q.ofNat_mul]
  -- Pick s large enough: s >= q + 10, AND if k > 0 then 2^(s*q) >= 2 + N_k where 1/k < N_k
  have hs_exists : ∃ s : Nat, q + 10 ≤ s ∧ (k = 0 ∨ 1 ≤ k * Real.ofNat (2 ^ (s * q))) := by
    by_cases hk0 : k = 0
    · exact ⟨q + 10, Nat.le_refl _, Or.inl hk0⟩
    · have hk_pos : 0 < k := ⟨hk, fun h => hk0 h.symm⟩
      obtain ⟨N, hN⟩ := Real.archimedean (Real.inv k)
      let s := Nat.max (q + 10) N
      refine ⟨s, Nat.le_max_left _ _, Or.inr ?_⟩
      have hN_le : N ≤ 2 ^ (s * q) := by
        have h1 : N ≤ s := Nat.le_max_right _ _
        have h2 : s ≤ s * q := Nat.le_mul_of_pos_right s hq_pos
        have h3 : ∀ t : Nat, t ≤ 2 ^ t := by
          intro t; induction t with
          | zero => decide
          | succ t ih =>
            have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
            rw [Nat.pow_succ]; omega
        exact Nat.le_trans (Nat.le_trans h1 h2) (h3 (s * q))
      have hinv_le : Real.inv k ≤ Real.ofNat (2 ^ (s * q)) :=
        Real.le_trans hN.1 (Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr hN_le))
      have := Real.mul_le_mul_of_nonneg_left hinv_le hk_pos.1
      rwa [Real.mul_inv_cancel hk0] at this
  obtain ⟨s, hs_ge, hs_k⟩ := hs_exists
  let n := 2 ^ (s * q)
  have hsq_ge : 10 ≤ s * q := by
    have h1 : s ≤ s * q := Nat.le_mul_of_pos_right s hq_pos
    omega
  have hn_ge_16 : 16 ≤ n := by
    have h1 : 2 ^ 4 ≤ 2 ^ (s * q) := Nat.pow_le_pow_right (by decide) (by omega)
    exact h1
  have hn_pos : 1 ≤ n := by omega
  -- Apply hcond at (1, n^2) and (n^2, 1)
  have h1_notfix : ¬ IsFix phiE5 1 := phiE5_not_fix_iff.mpr ⟨1, Nat.le_refl 1, rfl⟩
  have hn_notfix : ¬ IsFix phiE5 (Real.ofNat (n * n)) := phiE5_not_fix_iff.mpr ⟨n, hn_pos, rfl⟩
  have hc1 := hcond 1 (Real.ofNat (n * n)) h1_notfix hn_notfix
  have hc2 := hcond (Real.ofNat (n * n)) 1 hn_notfix h1_notfix
  -- Upper bound D(1, phiE5 1) <= 2, D(n^2, phiE5 (n^2)) <= 2 * n^2 = 2^(2*s*q + 1) <= 2^((2*s + 1)*q)
  have hd1_le2 : distPointSet 1 (phiE5 1) ≤ 2 := by
    have h1eq : (1 : Real) = Real.ofNat (1 * 1) := rfl
    rw [h1eq, phiE5_dist_sq (Nat.le_refl 1)]
    have h14_le1 : Real.inv 4 ≤ 1 := by
      have h14 : (1 : Real) ≤ 4 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
      have := Real.mul_le_mul_of_nonneg_right h14 (Real.inv_pos h4pos).1
      rwa [Real.one_mul, Real.mul_inv_cancel h4pos.2.symm] at this
    have h11 : (1 : Real) + 1 = 2 := by
      change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    have h1m : Real.ofNat 1 * Real.inv 4 = Real.inv 4 := Real.one_mul _
    rw [h1m, ← h11]; exact Real.add_le_add_left h14_le1 1
  have hdn_le : distPointSet (Real.ofNat (n * n)) (phiE5 (Real.ofNat (n * n))) ≤ Real.pow 2 ((2 * s + 1) * q) := by
    rw [phiE5_dist_sq hn_pos, h2pow_eq]
    have h14_le1 : Real.inv 4 ≤ 1 := by
      have h14 : (1 : Real) ≤ 4 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
      have := Real.mul_le_mul_of_nonneg_right h14 (Real.inv_pos h4pos).1
      rwa [Real.one_mul, Real.mul_inv_cancel h4pos.2.symm] at this
    have hn_le_nn : Real.ofNat n * Real.inv 4 ≤ Real.ofNat (n * n) := by
      have h1 : Real.ofNat n * Real.inv 4 ≤ Real.ofNat n := by
        have := Real.mul_le_mul_of_nonneg_left h14_le1 (real_ofNat_pos hn_pos).1; rwa [Real.mul_one] at this
      have h2 : Real.ofNat n ≤ Real.ofNat (n * n) :=
        Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (Nat.le_mul_of_pos_right n hn_pos))
      exact Real.le_trans h1 h2
    have h2nn : Real.ofNat (n * n) + Real.ofNat (n * n) = Real.ofNat (2 * (n * n)) := by
      change Real.ofQ (Q.ofNat (n * n)) + Real.ofQ (Q.ofNat (n * n)) = Real.ofQ (Q.ofNat (2 * (n * n)))
      rw [← Real.ofQ_add, ← Q.ofNat_add]; congr 1; congr 1; omega
    have hnat : 2 * (n * n) ≤ 2 ^ ((2 * s + 1) * q) := by
      have hnn : 2 * (n * n) = 2 ^ (2 * s * q + 1) := by
        show 2 * (2 ^ (s * q) * 2 ^ (s * q)) = 2 ^ (2 * s * q + 1)
        rw [← Nat.pow_add, Nat.mul_comm 2, ← Nat.pow_succ]
        congr 1; rw [Nat.mul_assoc, Nat.two_mul]
      rw [hnn]
      apply Nat.pow_le_pow_right (by decide)
      have hmul_eq : (2 * s + 1) * q = 2 * s * q + q := Nat.add_mul (2 * s) 1 q |> fun h => by rwa [Nat.one_mul] at h
      omega
    exact Real.le_trans (Real.add_le_add_left hn_le_nn _)
      (by rw [h2nn]; exact Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr hnat))
  -- Apply rpow_le_of_pow_le_large to D(n^2) with A < p1/q and B < p2/q
  have h12 : (1 : Real) ≤ 2 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
  have h1_le_pow : ∀ t : Nat, (1 : Real) ≤ Real.pow 2 t := fun t => by
    rw [h2pow_eq]; exact Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (Nat.one_le_pow t 2 (by decide)))
  have hrn_A : Real.rpow (distPointSet (Real.ofNat (n * n)) (phiE5 (Real.ofNat (n * n)))) A ≤
      Real.pow 2 ((2 * s + 1) * p1) := by
    have h1 := Real.rpow_mono_base (distPointSet_nonneg _ _) hdn_le hA0
    have h2 : Real.rpow (Real.pow 2 ((2 * s + 1) * q)) A ≤ Real.pow 2 ((2 * s + 1) * p1) :=
      Real.rpow_le_of_pow_le_large (h1_le_pow _) (h1_le_pow _) hA0 hq_pos hA_lt (by
        rw [← Real.pow_mul, ← Real.pow_mul]
        have heq : (2 * s + 1) * q * p1 = (2 * s + 1) * p1 * q := by
          rw [Nat.mul_assoc, Nat.mul_comm q p1, ← Nat.mul_assoc]
        rw [heq]; exact Real.le_refl _)
    exact Real.le_trans h1 h2
  have hrn_B : Real.rpow (distPointSet (Real.ofNat (n * n)) (phiE5 (Real.ofNat (n * n)))) B ≤
      Real.pow 2 ((2 * s + 1) * p2) := by
    have h1 := Real.rpow_mono_base (distPointSet_nonneg _ _) hdn_le hB0
    have h2 : Real.rpow (Real.pow 2 ((2 * s + 1) * q)) B ≤ Real.pow 2 ((2 * s + 1) * p2) :=
      Real.rpow_le_of_pow_le_large (h1_le_pow _) (h1_le_pow _) hB0 hq_pos hB_lt (by
        rw [← Real.pow_mul, ← Real.pow_mul]
        have heq : (2 * s + 1) * q * p2 = (2 * s + 1) * p2 * q := by
          rw [Nat.mul_assoc, Nat.mul_comm q p2, ← Nat.mul_assoc]
        rw [heq]; exact Real.le_refl _)
    exact Real.le_trans h1 h2
  have hrpow_2_le : ∀ γ : Real, 0 < γ → γ < 1 → Real.rpow 2 γ ≤ 2 := fun γ hγ0 hγ1 =>
    Real.rpow_le_of_pow_le_large h12 h12 hγ0 Nat.zero_lt_one
      (by have h11 : Q.ofNat 1 / Q.ofNat 1 = 1 := by change 1 * Q.inv 1 = 1; exact Q.mul_inv_cancel Q.zero_lt_one.2.symm
          rw [h11]; exact hγ1)
      (by rw [Real.pow_one]; exact Real.le_refl 2)
  have hA1 : A < 1 := Real.lt_trans (by have := Real.add_lt_add_left hB0 A; rwa [Real.add_zero] at this) hAB
  have hB1 : B < 1 := Real.lt_trans (by have := Real.add_lt_add_right hA0 B; rwa [Real.zero_add] at this) hAB
  have hr1_A : Real.rpow (distPointSet 1 (phiE5 1)) A ≤ 2 :=
    Real.le_trans (Real.rpow_mono_base (distPointSet_nonneg _ _) hd1_le2 hA0) (hrpow_2_le A hA0 hA1)
  have hr1_B : Real.rpow (distPointSet 1 (phiE5 1)) B ≤ 2 :=
    Real.le_trans (Real.rpow_mono_base (distPointSet_nonneg _ _) hd1_le2 hB0) (hrpow_2_le B hB0 hB1)
  -- Lower bound LHS = hausdorff (shiftBC (k*1) (phiE5 1)) (shiftBC (k*n^2) (phiE5 (n^2))) >= 2^(s*q - 3)
  let Hval := hausdorff (shiftBC (k * 1) (phiE5 1)) (shiftBC (k * Real.ofNat (n * n)) (phiE5 (Real.ofNat (n * n))))
  have hH_le1 : Hval ≤ 2 * Real.pow 2 ((2 * s + 1) * p2) := by
    have h1 : σ * Real.rpow (distPointSet 1 (phiE5 1)) A ≤ 2 := by
      have := Real.mul_le_mul_of_nonneg_right hσ1.1 (Real.rpow_nonneg (distPointSet 1 (phiE5 1)) A)
      rw [Real.one_mul] at this; exact Real.le_trans this hr1_A
    exact Real.le_trans hc1 (Real.le_trans (Real.mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg _ _))
      (Real.mul_le_mul_of_nonneg_left hrn_B (real_ofNat_pos (by decide : 0 < 2)).1))
  have hH_le2 : Hval ≤ 2 * Real.pow 2 ((2 * s + 1) * p1) := by
    have hcomm : Hval = hausdorff (shiftBC (k * Real.ofNat (n * n)) (phiE5 (Real.ofNat (n * n)))) (shiftBC (k * 1) (phiE5 1)) :=
      hausdorff_comm _ _
    rw [hcomm]
    have h1 : σ * Real.rpow (distPointSet (Real.ofNat (n * n)) (phiE5 (Real.ofNat (n * n)))) A ≤
        Real.pow 2 ((2 * s + 1) * p1) := by
      have := Real.mul_le_mul_of_nonneg_right hσ1.1 (Real.rpow_nonneg (distPointSet (Real.ofNat (n * n)) (phiE5 (Real.ofNat (n * n)))) A)
      rw [Real.one_mul] at this; exact Real.le_trans this hrn_A
    have h2 := Real.le_trans (Real.mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg _ _))
      (Real.mul_le_mul_of_nonneg_left hr1_B (Real.pow_nonneg (real_ofNat_pos (by decide : 0 < 2)).1 _))
    rw [Real.mul_comm _ 2] at h2
    exact Real.le_trans hc2 h2
  have hH_ge : Real.pow 2 (s * q - 3) ≤ Hval := by
    have h1eq : (1 : Real) = Real.ofNat (1 * 1) := rfl
    show Real.pow 2 (s * q - 3) ≤ hausdorff (shiftBC (k * 1) (phiE5 1)) (shiftBC (k * Real.ofNat (n * n)) (phiE5 (Real.ofNat (n * n))))
    conv => rhs; arg 1; arg 2; rw [h1eq]
    rw [phiE5_at_sq (Nat.le_refl 1), phiE5_at_sq hn_pos, shiftBC_singleton, shiftBC_singleton, hausdorff_singleton]
    rcases hs_k with hk0 | hk_ge
    · rw [hk0, Real.zero_mul, Real.zero_mul, Real.zero_add, Real.zero_add]
      have hsub : -(Real.ofNat 1 * Real.inv 4) - -(Real.ofNat n * Real.inv 4) =
          Real.ofNat (n - 1) * Real.inv 4 := by
        show -(Real.ofNat 1 * Real.inv 4) + -(-(Real.ofNat n * Real.inv 4)) = _
        rw [Real.neg_neg, Real.add_comm, ← real_ofNat_sub hn_pos, Real.sub_eq_add_neg, Real.right_distrib, Real.neg_mul]
      have hnn_n1 : (0 : Real) ≤ Real.ofNat (n - 1) * Real.inv 4 :=
        Real.mul_nonneg (Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (Nat.zero_le _))) (Real.inv_pos h4pos).1
      rw [hsub, Real.abs_of_nonneg hnn_n1]
      rw [h2pow_eq]
      -- Show 2^(s*q - 3) <= (n - 1) / 4, i.e., 4 * 2^(s*q - 3) <= n - 1 = 2^(s*q) - 1
      have hnat : 4 * 2 ^ (s * q - 3) ≤ n - 1 := by
        have h1 : 2 ^ (s * q) = 8 * 2 ^ (s * q - 3) := by
          have hexp : s * q = (s * q - 3) + 3 := by omega
          conv => lhs; rw [hexp]
          rw [Nat.pow_add, Nat.mul_comm]
        have hpos3 : 1 ≤ 2 ^ (s * q - 3) := Nat.one_le_pow _ 2 (by decide)
        change 4 * 2 ^ (s * q - 3) ≤ 2 ^ (s * q) - 1
        omega
      have hreal : 4 * Real.ofNat (2 ^ (s * q - 3)) ≤ Real.ofNat (n - 1) := by
        have hmul : 4 * Real.ofNat (2 ^ (s * q - 3)) = Real.ofNat (4 * 2 ^ (s * q - 3)) := by
          change Real.ofQ (Q.ofNat 4) * Real.ofQ (Q.ofNat (2 ^ (s * q - 3))) = _
          rw [← Real.ofQ_mul, ← Q.ofNat_mul]; rfl
        rw [hmul]; exact Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr hnat)
      have := Real.mul_le_mul_of_nonneg_right hreal (Real.inv_pos h4pos).1
      rwa [Real.mul_comm 4, Real.mul_assoc, Real.mul_inv_cancel h4pos.2.symm, Real.mul_one] at this
    · -- k * n >= 1, so k * (n^2 - 1) >= (n^2 - 1) / n >= n / 2, and (n - 1)/4 <= n / 4, so difference >= n / 4 >= 2^(s*q - 3)!
      rw [Real.abs_sub_comm]
      have hdiff_eq : (k * Real.ofNat (n * n) + -(Real.ofNat n * Real.inv 4)) - (k * 1 + -(Real.ofNat 1 * Real.inv 4)) =
          k * Real.ofNat (n * n - 1) - Real.ofNat (n - 1) * Real.inv 4 := by
        have hnn1 : Real.ofNat (n * n) - 1 = Real.ofNat (n * n - 1) :=
          real_ofNat_sub (Nat.mul_pos hn_pos hn_pos)
        have hn1 : Real.ofNat n - Real.ofNat 1 = Real.ofNat (n - 1) := real_ofNat_sub hn_pos
        rw [← hnn1, ← hn1, Real.mul_one]
        show (k * Real.ofNat (n * n) + -(Real.ofNat n * Real.inv 4)) + -(k + -(Real.ofNat 1 * Real.inv 4)) =
          k * (Real.ofNat (n * n) + -1) + -((Real.ofNat n + -(Real.ofNat 1)) * Real.inv 4)
        rw [Real.left_distrib, Real.mul_neg, Real.mul_one, Real.right_distrib, Real.neg_mul,
            Real.neg_add, Real.neg_add, Real.neg_neg]
        -- pure abelian group rearrangement of 4 terms: (A + -B) + (-C + D) = (A + -C) + (-B + D)
        rw [Real.add_assoc (k * Real.ofNat (n * n)), ← Real.add_assoc (-(Real.ofNat n * Real.inv 4)) (-k),
            Real.add_comm (-(Real.ofNat n * Real.inv 4)) (-k), Real.add_assoc (-k),
            ← Real.add_assoc (k * Real.ofNat (n * n)) (-k)]
      rw [hdiff_eq]
      -- Since k * n >= 1 and n^2 - 1 >= n * (n - 1), k * (n^2 - 1) >= n - 1 >= n / 2, so LHS >= (3/4)*(n-1) >= 2^(s*q - 3)
      have hkn2 : Real.ofNat (n - 1) ≤ k * Real.ofNat (n * n - 1) := by
        have hnat : n * (n - 1) ≤ n * n - 1 := by
          have : n * n = n * (n - 1) + n := by
            have h1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn_pos
            conv => lhs; arg 2; rw [← h1]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        have hmul_eq : Real.ofNat (n * (n - 1)) = Real.ofNat n * Real.ofNat (n - 1) := by
          change Real.ofQ (Q.ofNat (n * (n - 1))) = Real.ofQ (Q.ofNat n) * Real.ofQ (Q.ofNat (n - 1))
          rw [← Real.ofQ_mul, Q.ofNat_mul]
        have h1 : Real.ofNat (n - 1) ≤ (k * Real.ofNat n) * Real.ofNat (n - 1) := by
          have := Real.mul_le_mul_of_nonneg_right hk_ge (Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (Nat.zero_le (n - 1))))
          rwa [Real.one_mul] at this
        have h2 : (k * Real.ofNat n) * Real.ofNat (n - 1) ≤ k * Real.ofNat (n * n - 1) := by
          rw [Real.mul_assoc, ← hmul_eq]
          exact Real.mul_le_mul_of_nonneg_left (Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr hnat)) hk
        exact Real.le_trans h1 h2
      have hge_sub : Real.ofNat (n - 1) * Real.inv 4 ≤ k * Real.ofNat (n * n - 1) - Real.ofNat (n - 1) * Real.inv 4 := by
        have h1 : Real.ofNat (n - 1) * Real.inv 4 + Real.ofNat (n - 1) * Real.inv 4 ≤ Real.ofNat (n - 1) := by
          have h2le4 : (2 : Real) * Real.inv 4 ≤ 1 := by
            have h24 : (2 : Real) ≤ 4 := Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (by decide))
            have := Real.mul_le_mul_of_nonneg_right h24 (Real.inv_pos h4pos).1
            rwa [Real.mul_inv_cancel h4pos.2.symm] at this
          have h11 : (1 : Real) + 1 = 2 := by
            change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
            rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
            change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
          calc Real.ofNat (n - 1) * Real.inv 4 + Real.ofNat (n - 1) * Real.inv 4
              = Real.ofNat (n - 1) * (2 * Real.inv 4) := by
                rw [← Real.left_distrib, ← h11, Real.right_distrib, Real.one_mul]
            _ ≤ Real.ofNat (n - 1) * 1 :=
                Real.mul_le_mul_of_nonneg_left h2le4 (Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (Nat.zero_le _)))
            _ = Real.ofNat (n - 1) := Real.mul_one _
        have h2 := Real.add_le_add_right (Real.le_trans h1 hkn2) (-(Real.ofNat (n - 1) * Real.inv 4))
        rwa [Real.add_assoc, Real.add_right_neg, Real.add_zero] at h2
      have hnn_lhs : 0 ≤ k * Real.ofNat (n * n - 1) - Real.ofNat (n - 1) * Real.inv 4 :=
        Real.le_trans (Real.mul_nonneg (Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr (Nat.zero_le _))) (Real.inv_pos h4pos).1) hge_sub
      rw [Real.abs_of_nonneg hnn_lhs]
      -- Same bound 2^(s*q - 3) <= (n - 1) / 4
      have hnat : 4 * 2 ^ (s * q - 3) ≤ n - 1 := by
        have h1 : 2 ^ (s * q) = 8 * 2 ^ (s * q - 3) := by
          have hexp : s * q = (s * q - 3) + 3 := by omega
          conv => lhs; rw [hexp]
          rw [Nat.pow_add, Nat.mul_comm]
        have hpos3 : 1 ≤ 2 ^ (s * q - 3) := Nat.one_le_pow _ 2 (by decide)
        change 4 * 2 ^ (s * q - 3) ≤ 2 ^ (s * q) - 1
        omega
      have hreal : 4 * Real.ofNat (2 ^ (s * q - 3)) ≤ Real.ofNat (n - 1) := by
        have hmul : 4 * Real.ofNat (2 ^ (s * q - 3)) = Real.ofNat (4 * 2 ^ (s * q - 3)) := by
          change Real.ofQ (Q.ofNat 4) * Real.ofQ (Q.ofNat (2 ^ (s * q - 3))) = _
          rw [← Real.ofQ_mul, ← Q.ofNat_mul]; rfl
        rw [hmul]; exact Real.ofQ_le_iff.mpr (Q.ofNat_le_ofNat.mpr hnat)
      have hstep := Real.mul_le_mul_of_nonneg_right hreal (Real.inv_pos h4pos).1
      rw [Real.mul_comm 4, Real.mul_assoc, Real.mul_inv_cancel h4pos.2.symm, Real.mul_one] at hstep
      rw [h2pow_eq]
      exact Real.le_trans hstep hge_sub
  -- Multiply hH_le1 and hH_le2: (2^(s*q - 3))^2 <= 4 * 2^((2*s + 1)*(p1 + p2))
  have hsq_le : Real.pow 2 (2 * (s * q - 3)) ≤ Real.pow 2 (2 + (2 * s + 1) * (p1 + p2)) := by
    have hL : Real.pow 2 (2 * (s * q - 3)) = Real.pow 2 (s * q - 3) * Real.pow 2 (s * q - 3) := by
      have : 2 * (s * q - 3) = (s * q - 3) + (s * q - 3) := by omega
      rw [this, Real.pow_add]
    have hR : Real.pow 2 (2 + (2 * s + 1) * (p1 + p2)) =
        (2 * Real.pow 2 ((2 * s + 1) * p2)) * (2 * Real.pow 2 ((2 * s + 1) * p1)) := by
      rw [Real.pow_add, Nat.mul_add, Real.pow_add]
      have h22 : Real.pow (2 : Real) 2 = 2 * 2 := by
        rw [Real.pow_succ, Real.pow_one]
      rw [h22]
      rw [Real.mul_comm (Real.pow 2 ((2 * s + 1) * p1)),
          Real.mul_assoc 2 2, ← Real.mul_assoc 2 (Real.pow 2 ((2 * s + 1) * p2)),
          Real.mul_comm 2 (Real.pow 2 ((2 * s + 1) * p2)), Real.mul_assoc, ← Real.mul_assoc,
          Real.mul_comm (Real.pow 2 ((2 * s + 1) * p2)) 2]
    rw [hL, hR]
    have h1 := Real.le_trans hH_ge hH_le1
    have h2 := Real.le_trans hH_ge hH_le2
    have hnn := Real.pow_nonneg (real_ofNat_pos (by decide : 0 < 2)).1 (s * q - 3)
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h1 hnn)
      (Real.mul_le_mul_of_nonneg_left h2 (Real.le_trans hnn h1))
  -- Compare exponents of 2!
  rw [h2pow_eq, h2pow_eq] at hsq_le
  have hnat_le : 2 ^ (2 * (s * q - 3)) ≤ 2 ^ (2 + (2 * s + 1) * (p1 + p2)) :=
    Q.ofNat_le_ofNat.mp (Real.ofQ_le_iff.mp hsq_le)
  have hexp_gt : 2 + (2 * s + 1) * (p1 + p2) < 2 * (s * q - 3) := by
    have h1 : (2 * s + 1) * (p1 + p2) + (2 * s + 1) ≤ (2 * s + 1) * q := by
      have hltq : p1 + p2 + 1 ≤ q := hp12_lt
      calc (2 * s + 1) * (p1 + p2) + (2 * s + 1) = (2 * s + 1) * (p1 + p2 + 1) := by
            symm; rw [Nat.mul_add, Nat.mul_one]
        _ ≤ (2 * s + 1) * q := Nat.mul_le_mul_left _ hltq
    have h2 : (2 * s + 1) * q = 2 * (s * q) + q := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hpow_lt : 2 ^ (2 + (2 * s + 1) * (p1 + p2)) < 2 ^ (2 * (s * q - 3)) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_gt
  omega

/-! ### 4.7 Example E6: EMC and IterEC, yet NOT BC, NOT KC, NOT CRR -/

def t6 (x : Real) : Real := -x

theorem t6_isEMC : IsEMC (asMV t6) := by
  refine ⟨1, 0, real_zero_le_one, Real.le_refl 0,
    Real.lt_trans real_zero_lt_one (by have := Real.add_lt_add_left real_zero_lt_one 1; rwa [Real.add_zero] at this),
    fun x y => ?_⟩
  unfold asMV t6
  rw [shiftBC_singleton, shiftBC_singleton, hausdorff_singleton, Real.one_mul, Real.one_mul,
      Real.add_right_neg, Real.add_right_neg, Real.sub_self, Real.abs_zero, Real.zero_mul]
  exact Real.le_refl 0

theorem t6_isIterEC : IsIterEC t6 := by
  refine ⟨3, 1, 0, by decide, real_zero_le_one, Real.le_refl 0,
    Real.lt_trans real_zero_lt_one (by have := Real.add_lt_add_left real_zero_lt_one 1; rwa [Real.add_zero] at this),
    fun x y => ?_⟩
  have hit3 : ∀ z, iterate t6 3 z = -z := fun z => by
    change -(-(-z)) = -z; rw [Real.neg_neg]
  rw [hit3 x, hit3 y, Real.one_mul, Real.one_mul, Real.add_right_neg, Real.add_right_neg,
      Real.sub_self, Real.abs_zero, Real.zero_mul]
  exact Real.le_refl 0

theorem t6_not_crr : ¬ IsCRR (asMV t6) := by
  intro ⟨a, b, c, _, _, _, habc, hcond⟩
  have h1 := hcond 1 (-1)
  unfold asMV t6 at h1
  rw [hausdorff_singleton, distPointSet_singleton, distPointSet_singleton] at h1
  have h2_eq : Real.abs ((1 : Real) - -1) = 2 := by
    rw [Real.sub_eq_add_neg, Real.neg_neg]
    have h11 : (1 : Real) + 1 = 2 := by
      change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    rw [h11]; exact Real.abs_of_nonneg (real_ofNat_pos (by decide : 0 < 2)).1
  have h2_eq' : Real.abs ((-1 : Real) - -(-1)) = 2 := by
    rw [Real.neg_neg, Real.abs_sub_comm]; exact h2_eq
  rw [h2_eq', h2_eq] at h1
  have hR : a * 2 + b * 2 + c * 2 = (a + b + c) * 2 := by
    rw [Real.right_distrib, Real.right_distrib]
  rw [hR] at h1
  have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
  have hlt : (a + b + c) * 2 < 2 := by
    have := Real.mul_lt_mul_of_pos_right habc h2pos; rwa [Real.one_mul] at this
  exact Real.lt_irrefl 2 (Real.lt_of_le_of_lt h1 hlt)

theorem t6_not_bc : ¬ IsBC (asMV t6) := fun h => t6_not_crr (bc_implies_crr _ h)
theorem t6_not_kc : ¬ IsKC (asMV t6) := fun h => t6_not_crr (kc_implies_crr _ h)

/-! ### 4.8 Example E7: IterEC (m = 2), yet NOT EMC (and NOT BC) -/

open Classical in
noncomputable def t7 (x : Real) : Real := if x ≤ 1 then 0 else 1

theorem t7_isIterEC : IsIterEC t7 := by
  refine ⟨2, 0, 0, Nat.le_refl 2, Real.le_refl 0, Real.le_refl 0,
    by rw [Real.zero_add]; exact real_zero_lt_one, fun x y => ?_⟩
  have hit2 : ∀ z, iterate t7 2 z = 0 := fun z => by
    change t7 (t7 z) = 0
    unfold t7
    by_cases hz : z ≤ 1
    · simp only [hz, real_zero_le_one, ↓reduceIte]
    · simp only [hz, Real.le_refl, ↓reduceIte]
  rw [hit2 x, hit2 y, Real.zero_mul, Real.zero_mul, Real.zero_add,
      Real.sub_self, Real.abs_zero, Real.zero_mul]
  exact Real.le_refl 0

theorem t7_not_emc : ¬ IsEMC (asMV t7) := by
  intro ⟨k, σ, hk, _, hσ, hcond⟩
  have hkp1_pos : 0 < k + 1 := Real.lt_of_le_of_lt hk (by have := Real.add_lt_add_left real_zero_lt_one k; rwa [Real.add_zero] at this)
  have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
  let eps := Real.inv (2 * (k + 1))
  have heps_pos : 0 < eps := Real.inv_pos (Real.mul_pos h2pos hkp1_pos)
  have h1 := hcond 1 (1 + eps)
  unfold asMV t7 at h1
  have h1not : ¬ (1 + eps ≤ 1) := Real.not_le_iff_lt.mpr (by have := Real.add_lt_add_left heps_pos 1; rwa [Real.add_zero] at this)
  simp only [Real.le_refl, h1not, ↓reduceIte, shiftBC_singleton, hausdorff_singleton] at h1
  -- LHS = |(k + 0) - (k*(1+eps) + 1)| = k*eps + 1 >= 1
  have hL : Real.abs ((k * 1 + 0) - (k * (1 + eps) + 1)) = k * eps + 1 := by
    rw [Real.abs_sub_comm, Real.mul_one, Real.add_zero, Real.left_distrib, Real.mul_one]
    have hsub : (k + k * eps + 1) - k = k * eps + 1 := by
      show ((k + k * eps) + 1) + -k = k * eps + 1
      rw [Real.add_comm k (k * eps), Real.add_assoc (k * eps) k 1, Real.add_comm k 1,
          Real.add_assoc (k * eps) (1 + k) (-k), Real.add_assoc 1 k (-k), Real.add_right_neg, Real.add_zero]
    rw [hsub]
    have hnn : 0 ≤ k * eps + 1 := Real.le_trans real_zero_le_one (by have := Real.add_le_add_right (Real.mul_nonneg hk heps_pos.1) 1; rwa [Real.zero_add] at this)
    exact Real.abs_of_nonneg hnn
  have hR : Real.abs (1 - (1 + eps)) = eps := by
    rw [Real.abs_sub_comm]
    have hsub : (1 + eps) - 1 = eps := by
      show (1 + eps) + -1 = eps; rw [Real.add_comm 1 eps, Real.add_assoc, Real.add_right_neg, Real.add_zero]
    rw [hsub, Real.abs_of_nonneg heps_pos.1]
  rw [hL, hR] at h1
  have h1_le_lhs : 1 ≤ k * eps + 1 := by
    have := Real.add_le_add_right (Real.mul_nonneg hk heps_pos.1) 1; rwa [Real.zero_add] at this
  have hrhs_lt1 : σ * eps < 1 := by
    have hlt1 : σ * eps < (k + 1) * eps := Real.mul_lt_mul_of_pos_right hσ heps_pos
    have h2 : (k + 1) * eps = Real.inv 2 := by
      have hmul : ((k + 1) * eps) * 2 = 1 := by
        show ((k + 1) * Real.inv (2 * (k + 1))) * 2 = 1
        rw [Real.mul_comm _ 2, ← Real.mul_assoc, Real.mul_inv_cancel (Real.mul_pos h2pos hkp1_pos).2.symm]
      have h3 := congrArg (fun t => t * Real.inv 2) hmul
      rw [Real.mul_assoc, Real.mul_inv_cancel h2pos.2.symm, Real.mul_one, Real.one_mul] at h3
      exact h3
    rw [h2] at hlt1
    have h12_lt1 : Real.inv 2 < 1 := by
      have h12 : (1 : Real) < 2 := Real.ofQ_lt_iff.mpr (Q.ofNat_lt_ofNat.mpr (by decide))
      have := Real.mul_lt_mul_of_pos_right h12 (Real.inv_pos h2pos)
      rwa [Real.one_mul, Real.mul_inv_cancel h2pos.2.symm] at this
    exact Real.lt_trans hlt1 h12_lt1
  exact Real.lt_irrefl 1 (Real.lt_of_le_of_lt (Real.le_trans h1_le_lhs h1) hrhs_lt1)

theorem t7_not_bc : ¬ IsBC (asMV t7) := fun h => t7_not_emc (bc_implies_emc _ h)

/-! ## Section 5: Bailey [4] Extensions of Debnath (2025) Section 4 -/

-- Helper: iterate fixes fixed points
theorem iterate_fix {α : Type} {f : α → α} {x : α} (h : f x = x) : ∀ n : Nat, iterate f n x = x := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => unfold iterate; rw [ih, h]

-- Helper: iterate commutes with f
theorem iterate_comm {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterate f n (f x) = f (iterate f n x) := by
  induction n with
  | zero => rfl
  | succ n ih => unfold iterate; rw [ih]

-- Helper: basic NormedSpace identities
theorem ns_add_zero {X : Type} (ns : NormedSpace X) (x : X) : ns.add x ns.zero = x := by
  rw [ns.add_comm, ns.zero_add]

theorem ns_neg_smul_add {X : Type} (ns : NormedSpace X) (a : Real) (x y : X) :
    ns.add (ns.smul a x) (ns.neg (ns.smul a y)) = ns.smul a (ns.add x (ns.neg y)) := by
  have hneg : ns.neg (ns.smul a y) = ns.smul a (ns.neg y) := by
    have h1 : ns.add (ns.smul a y) (ns.smul a (ns.neg y)) = ns.zero := by
      rw [← ns.smul_add, ns.add_right_neg]
      have h0 : ns.smul a ns.zero = ns.zero := by
        have h := ns.smul_add a ns.zero ns.zero
        rw [ns.zero_add] at h
        have h2 := congrArg (fun t => ns.add t (ns.neg (ns.smul a ns.zero))) h
        rw [ns.add_right_neg, ns.add_assoc, ns.add_right_neg, ns_add_zero] at h2
        exact h2.symm
      exact h0
    have h2 := congrArg (fun t => ns.add (ns.neg (ns.smul a y)) t) h1
    rw [← ns.add_assoc, ns.add_comm (ns.neg (ns.smul a y)), ns.add_right_neg, ns.zero_add, ns_add_zero] at h2
    exact h2.symm
  rw [hneg, ← ns.smul_add]

/-! ### 5.1 Theorem B1: Pointwise Bailey-Enriched Uniqueness in Any Normed Space -/

def IsPointwiseBaileyEnriched {X : Type} (ns : NormedSpace X) (Γ : X → X) : Prop :=
  ∀ x y : X, x ≠ y →
    ∃ (n : Nat), 0 < n ∧ ∃ (k : Real), 0 ≤ k ∧
      ns.norm (ns.add (ns.add (ns.smul k x) (iterate Γ n x))
                      (ns.neg (ns.add (ns.smul k y) (iterate Γ n y)))) <
        (k + 1) * ns.norm (ns.add x (ns.neg y))

theorem bailey_enriched_uniqueness {X : Type} (ns : NormedSpace X) (Γ : X → X)
    (hB : IsPointwiseBaileyEnriched ns Γ) :
    ∀ p q : X, Γ p = p → Γ q = q → p = q := by
  intro p q hp hq
  refine Classical.byContradiction (fun hne => ?_)
  obtain ⟨n, _, k, hk, hlt⟩ := hB p q hne
  rw [iterate_fix hp n, iterate_fix hq n] at hlt
  have hkp1_smul : ∀ z : X, ns.add (ns.smul k z) z = ns.smul (k + 1) z := fun z => by
    rw [ns.add_smul, ns.one_smul]
  rw [hkp1_smul p, hkp1_smul q, ns_neg_smul_add, ns.norm_smul] at hlt
  have hkp1_nn : 0 ≤ k + 1 :=
    Real.le_trans hk (by have := Real.add_le_add_left real_zero_le_one k; rwa [Real.add_zero] at this)
  rw [Real.abs_of_nonneg hkp1_nn] at hlt
  exact Real.lt_irrefl _ hlt

/-! ### 5.2 Theorem B2: Bailey-Enriched Fixed Point Existence & Uniqueness on Compact Convex Sets -/

noncomputable def enrichedAvg {X : Type} (ns : NormedSpace X) (k : Real) (Γ : X → X) (x : X) : X :=
  let lam := Real.inv (k + 1)
  ns.add (ns.smul (1 - lam) x) (ns.smul lam (Γ x))

theorem enrichedAvg_fix_iff {X : Type} (ns : NormedSpace X) {k : Real} (hk : 0 ≤ k)
    (Γ : X → X) (x : X) :
    enrichedAvg ns k Γ x = x ↔ Γ x = x := by
  have hkp1_pos : 0 < k + 1 :=
    Real.lt_of_le_of_lt hk (by have := Real.add_lt_add_left real_zero_lt_one k; rwa [Real.add_zero] at this)
  have hlam_pos : 0 < Real.inv (k + 1) := Real.inv_pos hkp1_pos
  unfold enrichedAvg
  constructor
  · intro h
    -- (1 - lam)•x + lam•Γx = x => lam•Γx = lam•x => Γx = x
    have h1 : ns.add (ns.smul (1 - Real.inv (k + 1)) x) (ns.smul (Real.inv (k + 1)) x) = x := by
      rw [← ns.add_smul]
      have hsum : (1 - Real.inv (k + 1)) + Real.inv (k + 1) = 1 := by
        show (1 + -(Real.inv (k + 1))) + Real.inv (k + 1) = 1
        rw [Real.add_assoc, Real.add_left_neg, Real.add_zero]
      rw [hsum, ns.one_smul]
    have h2 : ns.add (ns.smul (1 - Real.inv (k + 1)) x) (ns.smul (Real.inv (k + 1)) (Γ x)) =
              ns.add (ns.smul (1 - Real.inv (k + 1)) x) (ns.smul (Real.inv (k + 1)) x) :=
      h.trans h1.symm
    have h3 := congrArg (fun t => ns.add (ns.neg (ns.smul (1 - Real.inv (k + 1)) x)) t) h2
    rw [← ns.add_assoc, ns.add_comm (ns.neg _), ns.add_right_neg, ns.zero_add,
        ← ns.add_assoc, ns.add_comm (ns.neg _), ns.add_right_neg, ns.zero_add] at h3
    have h4 := congrArg (fun t => ns.smul (k + 1) t) h3
    rw [← ns.mul_smul, ← ns.mul_smul, Real.mul_inv_cancel hkp1_pos.2.symm, ns.one_smul, ns.one_smul] at h4
    exact h4
  · intro h
    rw [h, ← ns.add_smul]
    have hsum : (1 - Real.inv (k + 1)) + Real.inv (k + 1) = 1 := by
      show (1 + -(Real.inv (k + 1))) + Real.inv (k + 1) = 1
      rw [Real.add_assoc, Real.add_left_neg, Real.add_zero]
    rw [hsum, ns.one_smul]

theorem bailey_enriched_fixed_point_compact {X : Type} (ns : NormedSpace X)
    (C : X → Prop) (Γ : X → X) (k : Real) (hk : 0 ≤ k)
    (hmaps : ∀ x, C x → C (enrichedAvg ns k Γ x))
    (hBailey : ∀ x y, C x → C y → x ≠ y →
      ∃ n : Nat, 0 < n ∧
        ns.norm (ns.add (iterate (enrichedAvg ns k Γ) n x) (ns.neg (iterate (enrichedAvg ns k Γ) n y))) <
          ns.norm (ns.add x (ns.neg y)))
    (hmin : ∃ p, C p ∧ ∀ x, C x →
      ns.norm (ns.add p (ns.neg (enrichedAvg ns k Γ p))) ≤
        ns.norm (ns.add x (ns.neg (enrichedAvg ns k Γ x)))) :
    ∃ p, C p ∧ Γ p = p ∧ ∀ q, C q → Γ q = q → q = p := by
  obtain ⟨p, hpC, hpMin⟩ := hmin
  let T := enrichedAvg ns k Γ
  have hT_inv : ∀ n x, C x → C (iterate T n x) := by
    intro n x hx
    induction n with
    | zero => exact hx
    | succ n ih => exact hmaps _ ih
  have hpFixT : T p = p := by
    refine Classical.byContradiction (fun hne => ?_)
    have hne' : p ≠ T p := fun h => hne h.symm
    obtain ⟨n, _, hlt⟩ := hBailey p (T p) hpC (hmaps p hpC) hne'
    rw [iterate_comm T n p] at hlt
    have hle := hpMin (iterate T n p) (hT_inv n p hpC)
    exact Real.lt_irrefl _ (Real.lt_of_le_of_lt hle hlt)
  have hpFix : Γ p = p := (enrichedAvg_fix_iff ns hk Γ p).mp hpFixT
  refine ⟨p, hpC, hpFix, fun q hqC hqFix => ?_⟩
  refine Classical.byContradiction (fun hne => ?_)
  have hqFixT : T q = q := (enrichedAvg_fix_iff ns hk Γ q).mpr hqFix
  obtain ⟨n, _, hlt⟩ := hBailey q p hqC hpC hne
  rw [iterate_fix hqFixT n, iterate_fix hpFixT n] at hlt
  exact Real.lt_irrefl _ hlt

/-! ### 5.3 Extreme Value Theorem on `[a, b] ⊆ Real` & Concrete Bailey-Enriched Theorem -/

def IsContOn (g : Real → Real) (a b : Real) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∀ eps : Real, 0 < eps →
    ∃ δ : Real, 0 < δ ∧ ∀ y, a ≤ y → y ≤ b → Real.abs (y - x) < δ → Real.abs (g y - g x) < eps

-- Reusable bisection lemma on [a, b]
noncomputable def bisectStep (P : Real → Real → Prop) (lr : Real × Real) : Real × Real :=
  let mid := (lr.1 + lr.2) * Real.inv 2
  haveI := Classical.propDecidable (P lr.1 mid)
  if P lr.1 mid then (lr.1, mid) else (mid, lr.2)

theorem bisection_exists_limit {a b : Real} (hab : a ≤ b) (P : Real → Real → Prop)
    (hP0 : P a b)
    (hsplit : ∀ l r, a ≤ l → l ≤ r → r ≤ b → P l r →
      P l ((l + r) * Real.inv 2) ∨ P ((l + r) * Real.inv 2) r) :
    ∃ p : Real, a ≤ p ∧ p ≤ b ∧
      ∀ δ : Real, 0 < δ → ∃ l r : Real, a ≤ l ∧ l ≤ p ∧ p ≤ r ∧ r ≤ b ∧ r - l < δ ∧ P l r := by
  let seq : Nat → Real × Real := fun n => iterate (bisectStep P) n (a, b)
  have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
  have h12_pos : 0 < Real.inv 2 := Real.inv_pos h2pos
  have hmid_bounds : ∀ l r : Real, l ≤ r →
      l ≤ (l + r) * Real.inv 2 ∧ (l + r) * Real.inv 2 ≤ r ∧
      (l + r) * Real.inv 2 - l = (r - l) * Real.inv 2 ∧
      r - (l + r) * Real.inv 2 = (r - l) * Real.inv 2 := by
    intro l r hlr
    have h11 : (1 : Real) + 1 = 2 := by
      change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
      rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
      change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
    have hhalf : ∀ z : Real, (z + z) * Real.inv 2 = z := fun z => by
      calc (z + z) * Real.inv 2 = ((1 + 1) * z) * Real.inv 2 := by
            congr 1; rw [Real.right_distrib, Real.one_mul]
        _ = z * (2 * Real.inv 2) := by rw [h11, Real.mul_comm 2 z, Real.mul_assoc]
        _ = z := by rw [Real.mul_inv_cancel h2pos.2.symm, Real.mul_one]
    have h1 : l ≤ (l + r) * Real.inv 2 := by
      conv => lhs; rw [← hhalf l]
      exact Real.mul_le_mul_of_nonneg_right (Real.add_le_add_left hlr l) h12_pos.1
    have h2 : (l + r) * Real.inv 2 ≤ r := by
      conv => rhs; rw [← hhalf r]
      exact Real.mul_le_mul_of_nonneg_right (Real.add_le_add_right hlr r) h12_pos.1
    have h3 : (l + r) * Real.inv 2 - l = (r - l) * Real.inv 2 := by
      conv => lhs; arg 2; rw [← hhalf l]
      show (l + r) * Real.inv 2 + -((l + l) * Real.inv 2) = (r + -l) * Real.inv 2
      rw [← Real.neg_mul, ← Real.right_distrib, Real.neg_add]
      congr 1
      calc (l + r) + (-l + -l) = (l + -l) + (r + -l) := by
            rw [Real.add_assoc l r, ← Real.add_assoc r (-l), Real.add_comm r (-l),
                Real.add_assoc (-l) r (-l), ← Real.add_assoc l (-l), Real.add_comm (-l) r]
        _ = r + -l := by rw [Real.add_right_neg, Real.zero_add]
    have h4 : r - (l + r) * Real.inv 2 = (r - l) * Real.inv 2 := by
      conv => lhs; arg 1; rw [← hhalf r]
      show (r + r) * Real.inv 2 + -((l + r) * Real.inv 2) = (r + -l) * Real.inv 2
      rw [← Real.neg_mul, ← Real.right_distrib, Real.neg_add]
      congr 1
      calc (r + r) + (-l + -r) = (r + -r) + (r + -l) := by
            rw [Real.add_comm (-l) (-r), Real.add_assoc r r, ← Real.add_assoc r (-r),
                Real.add_comm r (-r), Real.add_assoc (-r) r (-l), ← Real.add_assoc r (-r),
                Real.add_comm (-r) r]
        _ = r + -l := by rw [Real.add_right_neg, Real.zero_add]
    exact ⟨h1, h2, h3, h4⟩
  have hinv : ∀ n : Nat,
      a ≤ (seq n).1 ∧ (seq n).1 ≤ (seq n).2 ∧ (seq n).2 ≤ b ∧
      (seq n).2 - (seq n).1 = (b - a) * Real.pow (Real.inv 2) n ∧
      P (seq n).1 (seq n).2 := by
    intro n
    induction n with
    | zero =>
      exact ⟨Real.le_refl a, hab, Real.le_refl b, by change b - a = (b - a) * Real.pow (Real.inv 2) 0; rw [Real.pow_zero, Real.mul_one], hP0⟩
    | succ n ih =>
      obtain ⟨ha, hlr, hb, hlen, hP⟩ := ih
      obtain ⟨hm1, hm2, hd1, hd2⟩ := hmid_bounds (seq n).1 (seq n).2 hlr
      change a ≤ (bisectStep P (seq n)).1 ∧ (bisectStep P (seq n)).1 ≤ (bisectStep P (seq n)).2 ∧
        (bisectStep P (seq n)).2 ≤ b ∧
        (bisectStep P (seq n)).2 - (bisectStep P (seq n)).1 = (b - a) * Real.pow (Real.inv 2) (n + 1) ∧
        P (bisectStep P (seq n)).1 (bisectStep P (seq n)).2
      unfold bisectStep
      by_cases hleft : P (seq n).1 (((seq n).1 + (seq n).2) * Real.inv 2)
      · rw [ite_eq_left hleft]
        exact ⟨ha, hm1, Real.le_trans hm2 hb,
          by rw [hd1, hlen, Real.pow_succ, Real.mul_assoc], hleft⟩
      · rw [ite_eq_right hleft]
        have hright : P (((seq n).1 + (seq n).2) * Real.inv 2) (seq n).2 := by
          rcases hsplit (seq n).1 (seq n).2 ha hlr hb hP with h | h
          · exact absurd h hleft
          · exact h
        exact ⟨Real.le_trans ha hm1, hm2, hb,
          by rw [hd2, hlen, Real.pow_succ, Real.mul_assoc], hright⟩
  have hmono_l : ∀ m n : Nat, m ≤ n → (seq m).1 ≤ (seq n).1 := by
    intro m n hmn
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    clear hmn
    induction k with
    | zero => exact Real.le_refl _
    | succ k ih =>
      have hstep : (seq (m + k)).1 ≤ (seq (m + k + 1)).1 := by
        obtain ⟨_, hlr, _, _, _⟩ := hinv (m + k)
        obtain ⟨hm1, _, _, _⟩ := hmid_bounds _ _ hlr
        change (seq (m + k)).1 ≤ (bisectStep P (seq (m + k))).1
        unfold bisectStep
        by_cases hleft : P (seq (m + k)).1 (((seq (m + k)).1 + (seq (m + k)).2) * Real.inv 2)
        · simp only [hleft, ↓reduceIte]; exact Real.le_refl _
        · simp only [hleft, ↓reduceIte]; exact hm1
      exact Real.le_trans ih hstep
  have hmono_r : ∀ m n : Nat, m ≤ n → (seq n).2 ≤ (seq m).2 := by
    intro m n hmn
    obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    clear hmn
    induction k with
    | zero => exact Real.le_refl _
    | succ k ih =>
      have hstep : (seq (m + k + 1)).2 ≤ (seq (m + k)).2 := by
        obtain ⟨_, hlr, _, _, _⟩ := hinv (m + k)
        obtain ⟨_, hm2, _, _⟩ := hmid_bounds _ _ hlr
        change (bisectStep P (seq (m + k))).2 ≤ (seq (m + k)).2
        unfold bisectStep
        by_cases hleft : P (seq (m + k)).1 (((seq (m + k)).1 + (seq (m + k)).2) * Real.inv 2)
        · simp only [hleft, ↓reduceIte]; exact hm2
        · simp only [hleft, ↓reduceIte]; exact Real.le_refl _
      exact Real.le_trans hstep ih
  let p : Real := Real.sup (fun x => ∃ n, x = (seq n).1) ⟨(seq 0).1, 0, rfl⟩
    ⟨b, fun x ⟨n, hxn⟩ => by rw [hxn]; obtain ⟨_, hlr, hb, _, _⟩ := hinv n; exact Real.le_trans hlr hb⟩
  have hp_ge : ∀ n, (seq n).1 ≤ p := fun n => Real.le_sup ⟨n, rfl⟩
  have hp_le : ∀ n, p ≤ (seq n).2 := fun n => Real.sup_le (fun x ⟨m, hxm⟩ => by
    rw [hxm]
    rcases Nat.le_total m n with hmn | hnm
    · exact Real.le_trans (hmono_l m n hmn) (hinv n).2.1
    · exact Real.le_trans (hinv m).2.1 (hmono_r n m hnm))
  refine ⟨p, Real.le_trans (hinv 0).1 (hp_ge 0), Real.le_trans (hp_le 0) (hinv 0).2.2.1, fun δ hδ => ?_⟩
  -- Pick n with (b - a) * (1/2)^n < δ
  have hex_n : ∃ n : Nat, (b - a) * Real.pow (Real.inv 2) n < δ := by
    by_cases hba : b = a
    · exact ⟨0, by rw [hba, Real.sub_self, Real.zero_mul]; exact hδ⟩
    · have hba_pos : 0 < b - a := real_sub_pos ⟨hab, fun h => hba h.symm⟩
      obtain ⟨q, hq0, hqlt⟩ := Real.exists_rat_between (Real.mul_pos hδ (Real.inv_pos hba_pos))
      have h12q_pos : (0 : Q) < Q.inv 2 := Q.inv_pos Q.zero_lt_two
      have h12q_lt1 : Q.inv 2 < 1 := by
        have h12 : (1 : Q) < 2 := Q.lt_iff_rep.mpr (by unfold Q.repLt QRep.denInt; decide)
        have := Q.mul_lt_mul_of_pos_right h12 h12q_pos
        rwa [Q.one_mul, Q.mul_inv_cancel Q.zero_lt_two.2.symm] at this
      obtain ⟨n, hn⟩ := Q.pow_lt_one_small h12q_pos h12q_lt1 q (Real.ofQ_lt_iff.mp hq0)
      refine ⟨n, ?_⟩
      have h12_eq : Real.ofQ (Q.inv 2) = Real.inv 2 := real_inv_ofQ_eq Q.zero_lt_two.2.symm
      have hpow_lt : Real.pow (Real.inv 2) n < δ * Real.inv (b - a) := by
        rw [← h12_eq, ← Real.ofQ_pow]
        exact Real.lt_trans (Real.ofQ_lt_iff.mpr hn) hqlt
      have h1 := Real.mul_lt_mul_of_pos_left hpow_lt hba_pos
      rwa [Real.mul_comm δ, ← Real.mul_assoc, Real.mul_inv_cancel hba_pos.2.symm, Real.one_mul] at h1
  obtain ⟨n, hn⟩ := hex_n
  obtain ⟨ha, _, hb, hlen, hP⟩ := hinv n
  exact ⟨(seq n).1, (seq n).2, ha, hp_ge n, hp_le n, hb, hlen ▸ hn, hP⟩

theorem evt_min_interval {a b : Real} (hab : a ≤ b) (g : Real → Real) (hcont : IsContOn g a b) :
    ∃ p : Real, a ≤ p ∧ p ≤ b ∧ ∀ x, a ≤ x → x ≤ b → g p ≤ g x := by
  -- Step 1: g is bounded below on [a, b]
  have hbdd_below : ∃ B : Real, ∀ x, a ≤ x → x ≤ b → B ≤ g x := by
    refine Classical.byContradiction (fun hunb => ?_)
    let P : Real → Real → Prop := fun l r => ¬ ∃ B : Real, ∀ x, l ≤ x → x ≤ r → B ≤ g x
    have hsplit : ∀ l r, a ≤ l → l ≤ r → r ≤ b → P l r →
        P l ((l + r) * Real.inv 2) ∨ P ((l + r) * Real.inv 2) r := by
      intro l r _ _ _ hP
      refine Classical.byContradiction (fun hno => hP ?_)
      have h1 : ∃ B1, ∀ x, l ≤ x → x ≤ (l + r) * Real.inv 2 → B1 ≤ g x :=
        Classical.byContradiction (fun hn => hno (Or.inl hn))
      have h2 : ∃ B2, ∀ x, (l + r) * Real.inv 2 ≤ x → x ≤ r → B2 ≤ g x :=
        Classical.byContradiction (fun hn => hno (Or.inr hn))
      obtain ⟨B1, hB1⟩ := h1; obtain ⟨B2, hB2⟩ := h2
      refine ⟨Real.min B1 B2, fun x hlx hxr => ?_⟩
      rcases Real.le_total x ((l + r) * Real.inv 2) with hm | hm
      · exact Real.le_trans (Real.min_le_left B1 B2) (hB1 x hlx hm)
      · exact Real.le_trans (Real.min_le_right B1 B2) (hB2 x hm hxr)
    obtain ⟨p, hap, hpb, hlim⟩ := bisection_exists_limit hab P hunb hsplit
    obtain ⟨δ, hδ, hcontp⟩ := hcont p hap hpb 1 real_zero_lt_one
    obtain ⟨l, r, hal, hlp, hpr, hrb, hlen, hPlr⟩ := hlim δ hδ
    apply hPlr
    refine ⟨g p - 1, fun x hlx hxr => ?_⟩
    have hdist : Real.abs (x - p) < δ := by
      have h1 : x - p ≤ r - l := Real.add_le_add hxr (Real.neg_le_neg hlp)
      have h2 : -(r - l) ≤ x - p := by
        have : p - x ≤ r - l := Real.add_le_add hpr (Real.neg_le_neg hlx)
        have hneg := Real.neg_le_neg this
        have heq : -(p - x) = x - p := by
          show -(p + -x) = x + -p; rw [Real.neg_add, Real.neg_neg, Real.add_comm]
        rwa [heq] at hneg
      exact Real.lt_of_le_of_lt (Real.abs_le.mpr ⟨h2, h1⟩) hlen
    have hgx := hcontp x (Real.le_trans hal hlx) (Real.le_trans hxr hrb) hdist
    have hlow := (Real.abs_le.mp hgx.1).1
    have := Real.add_le_add_right hlow (g p)
    rwa [Real.sub_eq_add_neg, Real.add_assoc, Real.add_left_neg, Real.add_zero, Real.add_comm (-1)] at this
  -- Step 2: let m = inf { g x | a <= x <= b } and apply bisection to attain m
  let m : Real := Real.inf (fun y => ∃ x, a ≤ x ∧ x ≤ b ∧ y = g x)
    ⟨g a, a, Real.le_refl a, hab, rfl⟩
    (let ⟨B, hB⟩ := hbdd_below; ⟨B, fun y ⟨x, hax, hxb, hy⟩ => hy ▸ hB x hax hxb⟩)
  have hm_le : ∀ x, a ≤ x → x ≤ b → m ≤ g x := fun x hax hxb => Real.inf_le ⟨x, hax, hxb, rfl⟩
  let P2 : Real → Real → Prop := fun l r => ∀ eps : Real, 0 < eps → ∃ x, l ≤ x ∧ x ≤ r ∧ g x < m + eps
  have hP2_0 : P2 a b := fun eps heps => by
    refine Classical.byContradiction (fun hno => ?_)
    have hle : m + eps ≤ m := Real.le_inf (fun y ⟨x, hax, hxb, hy⟩ => by
      rw [hy]; exact Real.not_lt_iff_le.mp (fun hlt => hno ⟨x, hax, hxb, hlt⟩))
    have hlt : m < m + eps := by have := Real.add_lt_add_left heps m; rwa [Real.add_zero] at this
    exact Real.lt_irrefl m (Real.lt_of_lt_of_le hlt hle)
  have hsplit2 : ∀ l r, a ≤ l → l ≤ r → r ≤ b → P2 l r →
      P2 l ((l + r) * Real.inv 2) ∨ P2 ((l + r) * Real.inv 2) r := by
    intro l r _ _ _ hP
    refine Classical.byContradiction (fun hno => ?_)
    have h1 : ∃ e1, 0 < e1 ∧ ∀ x, l ≤ x → x ≤ (l + r) * Real.inv 2 → m + e1 ≤ g x := by
      refine Classical.byContradiction (fun h => hno (Or.inl (fun eps heps => ?_)))
      refine Classical.byContradiction (fun hno2 => h ⟨eps, heps, fun x hlx hxm =>
        Real.not_lt_iff_le.mp (fun hlt => hno2 ⟨x, hlx, hxm, hlt⟩)⟩)
    have h2 : ∃ e2, 0 < e2 ∧ ∀ x, (l + r) * Real.inv 2 ≤ x → x ≤ r → m + e2 ≤ g x := by
      refine Classical.byContradiction (fun h => hno (Or.inr (fun eps heps => ?_)))
      refine Classical.byContradiction (fun hno2 => h ⟨eps, heps, fun x hmx hxr =>
        Real.not_lt_iff_le.mp (fun hlt => hno2 ⟨x, hmx, hxr, hlt⟩)⟩)
    obtain ⟨e1, he1, hge1⟩ := h1; obtain ⟨e2, he2, hge2⟩ := h2
    let e := Real.min e1 e2
    have he : 0 < e := by unfold e Real.min; split <;> assumption
    obtain ⟨x, hlx, hxr, hlt⟩ := hP e he
    rcases Real.le_total x ((l + r) * Real.inv 2) with hm | hm
    · have hge := Real.le_trans (Real.add_le_add_left (Real.min_le_left e1 e2) m) (hge1 x hlx hm)
      exact Real.lt_irrefl _ (Real.lt_of_le_of_lt hge hlt)
    · have hge := Real.le_trans (Real.add_le_add_left (Real.min_le_right e1 e2) m) (hge2 x hm hxr)
      exact Real.lt_irrefl _ (Real.lt_of_le_of_lt hge hlt)
  obtain ⟨p, hap, hpb, hlim⟩ := bisection_exists_limit hab P2 hP2_0 hsplit2
  have hgp_le_m : g p ≤ m := by
    refine Real.not_lt_iff_le.mp (fun hgt => ?_)
    have hdiff : 0 < g p - m := real_sub_pos hgt
    have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
    let eps := (g p - m) * Real.inv 2
    have heps : 0 < eps := Real.mul_pos hdiff (Real.inv_pos h2pos)
    obtain ⟨δ, hδ, hcontp⟩ := hcont p hap hpb eps heps
    obtain ⟨l, r, hal, hlp, hpr, hrb, hlen, hPlr⟩ := hlim δ hδ
    obtain ⟨x, hlx, hxr, hgx_lt⟩ := hPlr eps heps
    have hdist : Real.abs (x - p) < δ := by
      have h1 : x - p ≤ r - l := Real.add_le_add hxr (Real.neg_le_neg hlp)
      have h2 : -(r - l) ≤ x - p := by
        have : p - x ≤ r - l := Real.add_le_add hpr (Real.neg_le_neg hlx)
        have hneg := Real.neg_le_neg this
        have heq : -(p - x) = x - p := by
          show -(p + -x) = x + -p; rw [Real.neg_add, Real.neg_neg, Real.add_comm]
        rwa [heq] at hneg
      exact Real.lt_of_le_of_lt (Real.abs_le.mpr ⟨h2, h1⟩) hlen
    have hclose := hcontp x (Real.le_trans hal hlx) (Real.le_trans hxr hrb) hdist
    have hgp_lt : g p < m + (eps + eps) := by
      have h1 : g p - g x < eps := by
        rw [Real.abs_sub_comm] at hclose
        exact Real.lt_of_le_of_lt (Real.le_abs_self _) hclose
      have h2 := Real.add_lt_add h1 hgx_lt
      have hL : (g p - g x) + g x = g p := by
        show (g p + -g x) + g x = g p; rw [Real.add_assoc, Real.add_left_neg, Real.add_zero]
      have hR : eps + (m + eps) = m + (eps + eps) := by
        rw [← Real.add_assoc, Real.add_comm eps m, Real.add_assoc]
      rwa [hL, hR] at h2
    have h2eps : eps + eps = g p - m := by
      have h11 : (1 : Real) + 1 = 2 := by
        change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
        rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
      calc eps + eps = (g p - m) * (Real.inv 2 + Real.inv 2) := (Real.left_distrib _ _ _).symm
        _ = (g p - m) * ((1 + 1) * Real.inv 2) := by rw [Real.right_distrib, Real.one_mul]
        _ = (g p - m) * 1 := by rw [h11, Real.mul_inv_cancel h2pos.2.symm]
        _ = g p - m := Real.mul_one _
    rw [h2eps] at hgp_lt
    have heq : m + (g p - m) = g p := by
      show m + (g p + -m) = g p; rw [Real.add_comm (g p) (-m), ← Real.add_assoc, Real.add_right_neg, Real.zero_add]
    rw [heq] at hgp_lt
    exact Real.lt_irrefl _ hgp_lt
  exact ⟨p, hap, hpb, fun x hax hxb => Real.le_trans hgp_le_m (hm_le x hax hxb)⟩

-- Concrete Theorem B3: Bailey-Enriched Fixed Point Theorem on any closed bounded interval [a, b]
theorem bailey_enriched_fixed_point_interval {a b : Real} (hab : a ≤ b)
    (Γ : Real → Real) (k : Real) (hk : 0 ≤ k)
    (hmaps : ∀ x, a ≤ x → x ≤ b → a ≤ Γ x ∧ Γ x ≤ b)
    (hcont : IsContOn Γ a b)
    (hBailey : ∀ x y, a ≤ x → x ≤ b → a ≤ y → y ≤ b → x ≠ y →
      ∃ n : Nat, 0 < n ∧
        Real.abs (iterate (enrichedAvg RealNormedSpace k Γ) n x -
                  iterate (enrichedAvg RealNormedSpace k Γ) n y) < Real.abs (x - y)) :
    ∃ p, a ≤ p ∧ p ≤ b ∧ Γ p = p ∧ ∀ q, a ≤ q → q ≤ b → Γ q = q → q = p := by
  have hkp1_pos : 0 < k + 1 :=
    Real.lt_of_le_of_lt hk (by have := Real.add_lt_add_left real_zero_lt_one k; rwa [Real.add_zero] at this)
  have h1le_kp1 : 1 ≤ k + 1 := by have := Real.add_le_add_right hk 1; rwa [Real.zero_add] at this
  have hlam_pos : 0 < Real.inv (k + 1) := Real.inv_pos hkp1_pos
  have hlam_le1 : Real.inv (k + 1) ≤ 1 := by
    have := Real.mul_le_mul_of_nonneg_right h1le_kp1 hlam_pos.1
    rwa [Real.one_mul, Real.mul_inv_cancel hkp1_pos.2.symm] at this
  have h1mlam_nn : 0 ≤ 1 - Real.inv (k + 1) := real_sub_nonneg hlam_le1
  let C : Real → Prop := fun x => a ≤ x ∧ x ≤ b
  have hmapsT : ∀ x, C x → C (enrichedAvg RealNormedSpace k Γ x) := by
    intro x ⟨hax, hxb⟩
    obtain ⟨haG, hGb⟩ := hmaps x hax hxb
    show a ≤ (1 - Real.inv (k + 1)) * x + Real.inv (k + 1) * Γ x ∧
         (1 - Real.inv (k + 1)) * x + Real.inv (k + 1) * Γ x ≤ b
    have hsum1 : (1 - Real.inv (k + 1)) + Real.inv (k + 1) = 1 := by
      show (1 + -(Real.inv (k + 1))) + Real.inv (k + 1) = 1
      rw [Real.add_assoc, Real.add_left_neg, Real.add_zero]
    constructor
    · calc a = ((1 - Real.inv (k + 1)) + Real.inv (k + 1)) * a := by rw [hsum1, Real.one_mul]
        _ = (1 - Real.inv (k + 1)) * a + Real.inv (k + 1) * a := Real.right_distrib _ _ _
        _ ≤ (1 - Real.inv (k + 1)) * x + Real.inv (k + 1) * Γ x :=
            Real.add_le_add (Real.mul_le_mul_of_nonneg_left hax h1mlam_nn)
              (Real.mul_le_mul_of_nonneg_left haG hlam_pos.1)
    · calc (1 - Real.inv (k + 1)) * x + Real.inv (k + 1) * Γ x
          ≤ (1 - Real.inv (k + 1)) * b + Real.inv (k + 1) * b :=
            Real.add_le_add (Real.mul_le_mul_of_nonneg_left hxb h1mlam_nn)
              (Real.mul_le_mul_of_nonneg_left hGb hlam_pos.1)
        _ = ((1 - Real.inv (k + 1)) + Real.inv (k + 1)) * b := (Real.right_distrib _ _ _).symm
        _ = b := by rw [hsum1, Real.one_mul]
  -- Continuity of g(x) = |x - T(x)| = lam * |x - Γ(x)|
  let g : Real → Real := fun x => Real.abs (x - enrichedAvg RealNormedSpace k Γ x)
  have hg_cont : IsContOn g a b := by
    intro x hax hxb eps heps
    have h2pos : (0 : Real) < 2 := real_ofNat_pos (by decide)
    let e2 := eps * Real.inv 2
    have he2 : 0 < e2 := Real.mul_pos heps (Real.inv_pos h2pos)
    obtain ⟨δ1, hδ1, hGcont⟩ := hcont x hax hxb e2 he2
    refine ⟨Real.min δ1 e2, by unfold Real.min; split <;> assumption, fun y hay hyb hdist => ?_⟩
    have hd1 : Real.abs (y - x) < δ1 := Real.lt_of_lt_of_le hdist (Real.min_le_left _ _)
    have hd2 : Real.abs (y - x) < e2 := Real.lt_of_lt_of_le hdist (Real.min_le_right _ _)
    have hGy : Real.abs (Γ y - Γ x) < e2 := hGcont y hay hyb hd1
    have hTdiff : Real.abs (enrichedAvg RealNormedSpace k Γ y - enrichedAvg RealNormedSpace k Γ x) < e2 := by
      show Real.abs (((1 - Real.inv (k + 1)) * y + Real.inv (k + 1) * Γ y) -
                     ((1 - Real.inv (k + 1)) * x + Real.inv (k + 1) * Γ x)) < e2
      have heq : ((1 - Real.inv (k + 1)) * y + Real.inv (k + 1) * Γ y) -
                 ((1 - Real.inv (k + 1)) * x + Real.inv (k + 1) * Γ x) =
                 (1 - Real.inv (k + 1)) * (y - x) + Real.inv (k + 1) * (Γ y - Γ x) := by
        show ((1 - Real.inv (k + 1)) * y + Real.inv (k + 1) * Γ y) +
             -((1 - Real.inv (k + 1)) * x + Real.inv (k + 1) * Γ x) =
             (1 - Real.inv (k + 1)) * (y + -x) + Real.inv (k + 1) * (Γ y + -Γ x)
        rw [Real.neg_add, Real.left_distrib, Real.left_distrib, Real.mul_neg, Real.mul_neg]
        rw [Real.add_assoc ((1 - Real.inv (k + 1)) * y),
            ← Real.add_assoc (Real.inv (k + 1) * Γ y) (-((1 - Real.inv (k + 1)) * x)),
            Real.add_comm (Real.inv (k + 1) * Γ y) (-((1 - Real.inv (k + 1)) * x)),
            Real.add_assoc (-((1 - Real.inv (k + 1)) * x)),
            ← Real.add_assoc ((1 - Real.inv (k + 1)) * y)]
      rw [heq]
      have htri := Real.abs_add ((1 - Real.inv (k + 1)) * (y - x)) (Real.inv (k + 1) * (Γ y - Γ x))
      rw [Real.abs_mul, Real.abs_mul, Real.abs_of_nonneg h1mlam_nn, Real.abs_of_nonneg hlam_pos.1] at htri
      have hsum1 : (1 - Real.inv (k + 1)) + Real.inv (k + 1) = 1 := by
        show (1 + -(Real.inv (k + 1))) + Real.inv (k + 1) = 1
        rw [Real.add_assoc, Real.add_left_neg, Real.add_zero]
      have hlt : (1 - Real.inv (k + 1)) * Real.abs (y - x) + Real.inv (k + 1) * Real.abs (Γ y - Γ x) < e2 := by
        have h1 : (1 - Real.inv (k + 1)) * Real.abs (y - x) ≤ (1 - Real.inv (k + 1)) * e2 :=
          Real.mul_le_mul_of_nonneg_left hd2.1 h1mlam_nn
        have h2 : Real.inv (k + 1) * Real.abs (Γ y - Γ x) < Real.inv (k + 1) * e2 :=
          Real.mul_lt_mul_of_pos_left hGy hlam_pos
        have h3 := Real.lt_of_le_of_lt (Real.add_le_add_right h1 _) (Real.add_lt_add_left h2 _)
        rwa [← Real.right_distrib, hsum1, Real.one_mul] at h3
      exact Real.lt_of_le_of_lt htri hlt
    -- Reverse triangle inequality: |g y - g x| <= |(y - Ty) - (x - Tx)| <= |y - x| + |Ty - Tx| < e2 + e2 = eps
    have hrev : ∀ u v : Real, Real.abs (Real.abs u - Real.abs v) ≤ Real.abs (u - v) := by
      intro u v
      refine Real.abs_le.mpr ⟨?_, ?_⟩
      · have h1 : Real.abs v ≤ Real.abs (v - u) + Real.abs u := by
          have : v = (v - u) + u := by
            show v = (v + -u) + u; rw [Real.add_assoc, Real.add_left_neg, Real.add_zero]
          conv => lhs; rw [this]
          exact Real.abs_add _ _
        rw [Real.abs_sub_comm v u] at h1
        have h2 := Real.add_le_add_right (Real.add_le_add_right h1 (-Real.abs v)) (-Real.abs (u - v))
        rw [Real.add_right_neg, Real.zero_add] at h2
        have hR : Real.abs (u - v) + Real.abs u + -Real.abs v + -Real.abs (u - v) = Real.abs u - Real.abs v := by
          calc Real.abs (u - v) + Real.abs u + -Real.abs v + -Real.abs (u - v)
              = (Real.abs u + -Real.abs v) + (Real.abs (u - v) + -Real.abs (u - v)) := by
                  rw [Real.add_comm (Real.abs (u - v)) (Real.abs u), Real.add_assoc (Real.abs u),
                      Real.add_comm (Real.abs (u - v)) (-Real.abs v), ← Real.add_assoc (Real.abs u),
                      Real.add_assoc (Real.abs u + -Real.abs v)]
            _ = Real.abs u - Real.abs v := by rw [Real.add_right_neg, Real.add_zero]; rfl
        rwa [hR] at h2
      · have h1 : Real.abs u ≤ Real.abs (u - v) + Real.abs v := by
          have : u = (u - v) + v := by
            show u = (u + -v) + v; rw [Real.add_assoc, Real.add_left_neg, Real.add_zero]
          conv => lhs; rw [this]
          exact Real.abs_add _ _
        have h2 := Real.add_le_add_right h1 (-Real.abs v)
        rwa [Real.add_assoc, Real.add_right_neg, Real.add_zero] at h2
    have hdiff_eq : (y - enrichedAvg RealNormedSpace k Γ y) - (x - enrichedAvg RealNormedSpace k Γ x) =
        (y - x) + -(enrichedAvg RealNormedSpace k Γ y - enrichedAvg RealNormedSpace k Γ x) := by
      show (y + -enrichedAvg RealNormedSpace k Γ y) + -(x + -enrichedAvg RealNormedSpace k Γ x) =
           (y + -x) + -(enrichedAvg RealNormedSpace k Γ y + -enrichedAvg RealNormedSpace k Γ x)
      rw [Real.neg_add, Real.neg_add, Real.neg_neg]
      rw [Real.add_assoc y, ← Real.add_assoc (-enrichedAvg RealNormedSpace k Γ y) (-x),
          Real.add_comm (-enrichedAvg RealNormedSpace k Γ y) (-x), Real.add_assoc (-x),
          ← Real.add_assoc y (-x)]
    have h2e2 : e2 + e2 = eps := by
      have h11 : (1 : Real) + 1 = 2 := by
        change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
        rw [← Real.ofQ_add]; apply congrArg Real.ofQ; apply Quotient.sound
        change QEquiv _ _; unfold QEquiv Q.repAdd QRep.denInt; decide
      calc e2 + e2 = eps * (Real.inv 2 + Real.inv 2) := (Real.left_distrib _ _ _).symm
        _ = eps * ((1 + 1) * Real.inv 2) := by rw [Real.right_distrib, Real.one_mul]
        _ = eps * 1 := by rw [h11, Real.mul_inv_cancel h2pos.2.symm]
        _ = eps := Real.mul_one _
    calc Real.abs (g y - g x)
        ≤ Real.abs ((y - enrichedAvg RealNormedSpace k Γ y) - (x - enrichedAvg RealNormedSpace k Γ x)) := hrev _ _
      _ ≤ Real.abs (y - x) + Real.abs (enrichedAvg RealNormedSpace k Γ y - enrichedAvg RealNormedSpace k Γ x) := by
          rw [hdiff_eq]; exact Real.le_trans (Real.abs_add _ _) (by rw [Real.abs_neg]; exact Real.le_refl _)
      _ < e2 + e2 := Real.add_lt_add hd2 hTdiff
      _ = eps := h2e2
  obtain ⟨p0, hp0a, hp0b, hp0min⟩ := evt_min_interval hab g hg_cont
  have hres := bailey_enriched_fixed_point_compact RealNormedSpace C Γ k hk hmapsT
    (fun x y ⟨hax, hxb⟩ ⟨hay, hyb⟩ hne => hBailey x y hax hxb hay hyb hne)
    ⟨p0, ⟨hp0a, hp0b⟩, fun x ⟨hax, hxb⟩ => hp0min x hax hxb⟩
  obtain ⟨p, ⟨hap, hpb⟩, hpFix, huniq⟩ := hres
  exact ⟨p, hap, hpb, hpFix, fun q haq hqb hqFix => huniq q ⟨haq, hqb⟩ hqFix⟩

/-! ### 5.4 Example E8: Strictness of Bailey-Enriched & Necessity of Compactness -/

open Classical in
noncomputable def t8 (x : Real) : Real :=
  if 0 ≤ x then x + Real.inv (1 + x) else 1

theorem t8_no_fix (x : Real) : t8 x ≠ x := by
  unfold t8
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]
    have h1x_pos : 0 < 1 + x :=
      Real.lt_of_lt_of_le real_zero_lt_one (by have := Real.add_le_add_left hx 1; rwa [Real.add_zero] at this)
    have hgt : x < x + Real.inv (1 + x) := by
      have := Real.add_lt_add_left (Real.inv_pos h1x_pos) x; rwa [Real.add_zero] at this
    exact hgt.2.symm
  · simp only [hx, ↓reduceIte]
    have hx_neg : x < 0 := Real.not_le_iff_lt.mp hx
    exact (Real.lt_trans hx_neg real_zero_lt_one).2.symm

theorem t8_strictly_contractive {x y : Real} (hne : x ≠ y) :
    Real.abs (t8 x - t8 y) < Real.abs (x - y) := by
  -- WLOG x < y (by symmetry of abs)
  have hlt_case : ∀ u v : Real, u < v → Real.abs (t8 v - t8 u) < v - u := by
    intro u v huv
    unfold t8
    by_cases hv : 0 ≤ v
    · by_cases hu : 0 ≤ u
      · simp only [hv, hu, ↓reduceIte]
        have h1u : 1 ≤ 1 + u := by have := Real.add_le_add_left hu 1; rwa [Real.add_zero] at this
        have h1v : 1 < 1 + v := by
          have hvpos : 0 < v := Real.lt_of_le_of_lt hu huv
          have := Real.add_lt_add_left hvpos 1; rwa [Real.add_zero] at this
        have h1u_pos : 0 < 1 + u := Real.lt_of_lt_of_le real_zero_lt_one h1u
        have h1v_pos : 0 < 1 + v := Real.lt_trans real_zero_lt_one h1v
        have hprod_gt1 : 1 < (1 + u) * (1 + v) :=
          Real.lt_of_lt_of_le h1v (by have := Real.mul_le_mul_of_nonneg_right h1u h1v_pos.1; rwa [Real.one_mul] at this)
        have hprod_pos : 0 < (1 + u) * (1 + v) := Real.lt_trans real_zero_lt_one hprod_gt1
        -- t8 v - t8 u = (v - u) * (1 - 1 / ((1+u)*(1+v)))
        have hdiff_inv : Real.inv (1 + v) - Real.inv (1 + u) = -(v - u) * Real.inv ((1 + u) * (1 + v)) := by
          have hmul : (Real.inv (1 + v) - Real.inv (1 + u)) * ((1 + u) * (1 + v)) = -(v - u) := by
            rw [Real.sub_eq_add_neg, Real.right_distrib, Real.neg_mul]
            have hA : Real.inv (1 + v) * ((1 + u) * (1 + v)) = 1 + u := by
              rw [Real.mul_comm (1 + u), ← Real.mul_assoc, Real.inv_mul_cancel h1v_pos.2.symm, Real.one_mul]
            have hB : Real.inv (1 + u) * ((1 + u) * (1 + v)) = 1 + v := by
              rw [← Real.mul_assoc, Real.inv_mul_cancel h1u_pos.2.symm, Real.one_mul]
            rw [hA, hB, Real.neg_add]
            calc (1 + u) + (-1 + -v) = (1 + -1) + (u + -v) := by
                  rw [Real.add_assoc 1 u, ← Real.add_assoc u (-1), Real.add_comm u (-1),
                      Real.add_assoc (-1) u (-v), ← Real.add_assoc 1 (-1)]
              _ = -(v - u) := by
                  rw [Real.add_right_neg, Real.zero_add]; show u + -v = -(v + -u)
                  rw [Real.neg_add, Real.neg_neg, Real.add_comm]
          have h2 := congrArg (fun t => t * Real.inv ((1 + u) * (1 + v))) hmul
          rwa [Real.mul_assoc, Real.mul_inv_cancel hprod_pos.2.symm, Real.mul_one] at h2
        have hfactor : (v + Real.inv (1 + v)) - (u + Real.inv (1 + u)) =
            (v - u) * (1 - Real.inv ((1 + u) * (1 + v))) := by
          have hrearr : (v + Real.inv (1 + v)) - (u + Real.inv (1 + u)) =
              (v - u) + (Real.inv (1 + v) - Real.inv (1 + u)) := by
            show (v + Real.inv (1 + v)) + -(u + Real.inv (1 + u)) = (v + -u) + (Real.inv (1 + v) + -Real.inv (1 + u))
            rw [Real.neg_add, Real.add_assoc v, ← Real.add_assoc (Real.inv (1 + v)) (-u),
                Real.add_comm (Real.inv (1 + v)) (-u), Real.add_assoc (-u), ← Real.add_assoc v (-u)]
          rw [hrearr, hdiff_inv, Real.neg_mul]
          show (v - u) + -((v - u) * Real.inv ((1 + u) * (1 + v))) = (v - u) * (1 + -Real.inv ((1 + u) * (1 + v)))
          rw [Real.left_distrib (v - u), Real.mul_one, Real.mul_neg]
        rw [hfactor]
        have hinv_lt1 : Real.inv ((1 + u) * (1 + v)) < 1 := by
          have := Real.mul_lt_mul_of_pos_right hprod_gt1 (Real.inv_pos hprod_pos)
          rwa [Real.one_mul, Real.mul_inv_cancel hprod_pos.2.symm] at this
        have hfac_pos : 0 < 1 - Real.inv ((1 + u) * (1 + v)) := real_sub_pos hinv_lt1
        have hfac_lt1 : 1 - Real.inv ((1 + u) * (1 + v)) < 1 := by
          have := Real.add_lt_add_left (Real.neg_lt_neg (Real.inv_pos hprod_pos)) 1
          rwa [Real.neg_zero, Real.add_zero] at this
        have hvmu_pos : 0 < v - u := real_sub_pos huv
        rw [Real.abs_of_nonneg (Real.mul_nonneg hvmu_pos.1 hfac_pos.1)]
        have := Real.mul_lt_mul_of_pos_left hfac_lt1 hvmu_pos
        rwa [Real.mul_one] at this
      · -- u < 0 <= v
        simp only [hv, hu, ↓reduceIte]
        have hu_neg : u < 0 := Real.not_le_iff_lt.mp hu
        have h1v_pos : 0 < 1 + v :=
          Real.lt_of_lt_of_le real_zero_lt_one (by have := Real.add_le_add_left hv 1; rwa [Real.add_zero] at this)
        -- (v + 1/(1+v)) - 1 = v^2 / (1 + v) >= 0 and < v < v - u
        have heq : (v + Real.inv (1 + v)) - 1 = (v * v) * Real.inv (1 + v) := by
          have hmul : ((v + Real.inv (1 + v)) - 1) * (1 + v) = v * v := by
            rw [Real.sub_eq_add_neg, Real.right_distrib, Real.right_distrib, Real.inv_mul_cancel h1v_pos.2.symm,
                Real.neg_mul, Real.one_mul, Real.left_distrib, Real.mul_one]
            rw [Real.neg_add, Real.add_assoc (v + v * v) 1, ← Real.add_assoc 1 (-1),
                Real.add_right_neg, Real.zero_add, Real.add_comm v (v * v), Real.add_assoc (v * v) v (-v),
                Real.add_right_neg, Real.add_zero]
          have h2 := congrArg (fun t => t * Real.inv (1 + v)) hmul
          rwa [Real.mul_assoc, Real.mul_inv_cancel h1v_pos.2.symm, Real.mul_one] at h2
        rw [heq, Real.abs_of_nonneg (Real.mul_nonneg (Real.mul_nonneg hv hv) (Real.inv_pos h1v_pos).1)]
        have hv_lt_1v : v < 1 + v := by have := Real.add_lt_add_right real_zero_lt_one v; rwa [Real.zero_add] at this
        have hle_v : (v * v) * Real.inv (1 + v) ≤ v := by
          have h1 : v * Real.inv (1 + v) ≤ 1 := by
            have := Real.mul_lt_mul_of_pos_right hv_lt_1v (Real.inv_pos h1v_pos)
            rw [Real.mul_inv_cancel h1v_pos.2.symm] at this; exact this.1
          rw [Real.mul_assoc]
          have := Real.mul_le_mul_of_nonneg_left h1 hv; rwa [Real.mul_one] at this
        have hv_lt_vu : v < v - u := by
          have hnegu : 0 < -u := by have := Real.neg_lt_neg hu_neg; rwa [Real.neg_zero] at this
          have := Real.add_lt_add_left hnegu v; rwa [Real.add_zero] at this
        exact Real.lt_of_le_of_lt hle_v hv_lt_vu
    · -- u < v < 0
      have hu : ¬ 0 ≤ u := Real.not_le_iff_lt.mpr (Real.lt_trans huv (Real.not_le_iff_lt.mp hv))
      simp only [hv, hu, ↓reduceIte, Real.sub_self, Real.abs_zero]
      exact real_sub_pos huv
  rcases Real.lt_trichotomy x y with hxy | heq | hyx
  · rw [Real.abs_sub_comm x y, Real.abs_sub_comm (t8 x) (t8 y), Real.abs_of_nonneg (real_sub_nonneg hxy.1)]
    exact hlt_case x y hxy
  · exact absurd heq hne
  · rw [Real.abs_of_nonneg (real_sub_nonneg hyx.1)]
    exact hlt_case y x hyx

theorem t8_isPointwiseBaileyEnriched : IsPointwiseBaileyEnriched RealNormedSpace t8 := by
  intro x y hne
  refine ⟨1, Nat.zero_lt_one, 0, Real.le_refl 0, ?_⟩
  change Real.abs ((0 * x + t8 x) + -(0 * y + t8 y)) < (0 + 1) * Real.abs (x + -y)
  rw [Real.zero_mul, Real.zero_mul, Real.zero_add, Real.zero_add, Real.zero_add, Real.one_mul]
  exact t8_strictly_contractive hne

end Form21793

-- Audit of all main theorems (must be strictly within [propext, Classical.choice, Quot.sound])
#print axioms Form21793.real_is_banach
#print axioms Form21793.bc_implies_emc
#print axioms Form21793.bc_implies_crr
#print axioms Form21793.kc_implies_crr
#print axioms Form21793.bc_implies_iterEC
#print axioms Form21793.disproof_debnath_sec5_1
#print axioms Form21793.disproof_debnath_sec5_2
#print axioms Form21793.disproof_debnath_theorem_2_7
#print axioms Form21793.disproof_debnath_corollary_3_2
#print axioms Form21793.phiE2_not_meikc
#print axioms Form21793.phiE3_isMEIKC
#print axioms Form21793.phiE3_isSAB
#print axioms Form21793.phiE3_not_meicrr
#print axioms Form21793.phiE3_not_emc
#print axioms Form21793.phiE3_not_crr
#print axioms Form21793.phiE4_isMEICRR
#print axioms Form21793.phiE4_not_meikc
#print axioms Form21793.phiE4_not_sab
#print axioms Form21793.phiE5_isMEIKC
#print axioms Form21793.phiE5_not_sab
#print axioms Form21793.t6_isEMC
#print axioms Form21793.t6_isIterEC
#print axioms Form21793.t6_not_crr
#print axioms Form21793.t7_isIterEC
#print axioms Form21793.t7_not_emc
#print axioms Form21793.bailey_enriched_uniqueness
#print axioms Form21793.bailey_enriched_fixed_point_compact
#print axioms Form21793.evt_min_interval
#print axioms Form21793.bailey_enriched_fixed_point_interval
#print axioms Form21793.t8_isPointwiseBaileyEnriched
#print axioms Form21793.t8_no_fix



