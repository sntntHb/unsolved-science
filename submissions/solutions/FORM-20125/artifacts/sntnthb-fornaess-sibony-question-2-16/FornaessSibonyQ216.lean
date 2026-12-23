/-
  Complete Formal Resolution of Question 2.16 of
  J. E. Fornaess and N. Sibony,
  "Some open problems in higher dimensional complex analysis and complex dynamics",
  Publicacions Matematiques 45 (2001), 529-547 (p. 533).

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace FornaessSibonyQ216

/-! ## Section 1: Exact Rational Numbers `Q` -/

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QRep

def equiv (a b : QRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : QRep) : equiv a a := rfl

theorem equiv_symm {a b : QRep} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : QRep} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance : Setoid QRep where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

instance (a b : QRep) : Decidable (a ≈ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

def zero : QRep := ⟨0, 1, by omega⟩
def one : QRep := ⟨1, 1, by omega⟩
def ofInt (n : Int) : QRep := ⟨n, 1, by omega⟩

def add (a b : QRep) : QRep :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRep) : QRep :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : QRep) : QRep :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else zero

def le (a b : QRep) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance (a b : QRep) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

end QRep

def Q : Type := Quotient (inferInstance : Setoid QRep)

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk' ⟨n, d, hd⟩
def ofInt (n : Int) : Q := Quotient.mk' (QRep.ofInt n)
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : Zero Q := ⟨ofInt 0⟩
instance : One Q := ⟨ofInt 1⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

private theorem int_mul_pos_iff {a b : Int} (hb : 0 < b) : 0 < a * b ↔ 0 < a := by
  constructor
  · intro h
    exact Classical.byContradiction fun hna => by
      have ha : a ≤ 0 := by omega
      have : a * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg ha (by omega)
      omega
  · intro ha
    exact Int.mul_pos ha hb

private theorem int_mul_neg_iff {a b : Int} (hb : 0 < b) : a * b < 0 ↔ a < 0 := by
  have h := int_mul_pos_iff (a := -a) hb
  rw [Int.neg_mul] at h
  omega

private theorem add_sound (a1 a2 b1 b2 : QRep) (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    QRep.add a1 b1 ≈ QRep.add a2 b2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  change b1.num * b2.den = b2.num * b1.den at hb
  change (a1.num * b1.den + b1.num * a1.den) * ((a2.den * b2.den : Nat) : Int) =
         (a2.num * b2.den + b2.num * a2.den) * ((a1.den * b1.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  grind

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk' (QRep.add a b)) (fun a1 b1 a2 b2 ha hb =>
    Quotient.sound (add_sound a1 a2 b1 b2 ha hb))

private theorem neg_sound (a1 a2 : QRep) (ha : a1 ≈ a2) :
    QRep.neg a1 ≈ QRep.neg a2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  change (-a1.num) * a2.den = (-a2.num) * a1.den
  grind

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk' (QRep.neg a)) (fun a1 a2 ha =>
    Quotient.sound (neg_sound a1 a2 ha))

private theorem mul_sound (a1 a2 b1 b2 : QRep) (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    QRep.mul a1 b1 ≈ QRep.mul a2 b2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  change b1.num * b2.den = b2.num * b1.den at hb
  change (a1.num * b1.num) * ((a2.den * b2.den : Nat) : Int) =
         (a2.num * b2.num) * ((a1.den * b1.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  grind

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk' (QRep.mul a b)) (fun a1 b1 a2 b2 ha hb =>
    Quotient.sound (mul_sound a1 a2 b1 b2 ha hb))

private theorem inv_sound (a1 a2 : QRep) (ha : a1 ≈ a2) :
    QRep.inv a1 ≈ QRep.inv a2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  have hd1 : (0 : Int) < a1.den := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.den_pos; omega
  unfold QRep.inv
  by_cases h1 : a1.num > 0
  · have h2 : a2.num > 0 := by
      have : 0 < a2.num * a1.den := by rw [← ha]; exact Int.mul_pos h1 hd2
      exact (int_mul_pos_iff hd1).mp this
    simp only [h1, h2, ↓reduceDIte]
    change (a1.den : Int) * (a2.num.toNat : Int) = (a2.den : Int) * (a1.num.toNat : Int)
    have e1 : (a1.num.toNat : Int) = a1.num := by omega
    have e2 : (a2.num.toNat : Int) = a2.num := by omega
    rw [e1, e2]; grind
  · by_cases h1n : a1.num < 0
    · have h2n : a2.num < 0 := by
        have : a2.num * a1.den < 0 := by rw [← ha]; exact (int_mul_neg_iff hd2).mpr h1n
        exact (int_mul_neg_iff hd1).mp this
      have h2 : ¬ (a2.num > 0) := by omega
      simp only [h1, h1n, h2, h2n, ↓reduceDIte]
      change (-(a1.den : Int)) * ((-a2.num).toNat : Int) = (-(a2.den : Int)) * ((-a1.num).toNat : Int)
      have e1 : ((-a1.num).toNat : Int) = -a1.num := by omega
      have e2 : ((-a2.num).toNat : Int) = -a2.num := by omega
      rw [e1, e2]; grind
    · have ha10 : a1.num = 0 := by omega
      have ha20 : a2.num = 0 := by
        have : a2.num * (a1.den : Int) = 0 := by rw [← ha, ha10]; simp
        exact (Int.mul_eq_zero.mp this).resolve_right (by omega)
      have h2 : ¬ (a2.num > 0) := by omega
      have h2n : ¬ (a2.num < 0) := by omega
      simp only [h1, h1n, h2, h2n, ↓reduceDIte]
      exact QRep.equiv_refl _

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk' (QRep.inv a)) (fun a1 a2 ha =>
    Quotient.sound (inv_sound a1 a2 ha))

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨fun a b => add a (neg b)⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨fun a b => mul a (inv b)⟩

private theorem le_sound (a1 a2 b1 b2 : QRep) (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    QRep.le a1 b1 ↔ QRep.le a2 b2 := by
  change a1.num * a2.den = a2.num * a1.den at ha
  change b1.num * b2.den = b2.num * b1.den at hb
  have hd1 : (0 : Int) < a1.den := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.den_pos; omega
  have hb1 : (0 : Int) < b1.den := by have := b1.den_pos; omega
  have hb2 : (0 : Int) < b2.den := by have := b2.den_pos; omega
  have hp1 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos hd1 hb1
  have hp2 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos hd2 hb2
  unfold QRep.le
  constructor <;> intro h
  · have hmul : a2.num * b2.den * (a1.den * b1.den) ≤ b2.num * a2.den * (a1.den * b1.den) := by
      have h1 : a2.num * b2.den * (a1.den * b1.den) = (a1.num * b1.den) * (a2.den * b2.den) := by grind
      have h2 : b2.num * a2.den * (a1.den * b1.den) = (b1.num * a1.den) * (a2.den * b2.den) := by grind
      rw [h1, h2]
      exact Int.mul_le_mul_of_nonneg_right h (by omega)
    exact Int.le_of_mul_le_mul_right hmul hp1
  · have hmul : a1.num * b1.den * (a2.den * b2.den) ≤ b1.num * a1.den * (a2.den * b2.den) := by
      have h1 : a1.num * b1.den * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by grind
      have h2 : b1.num * a1.den * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by grind
      rw [h1, h2]
      exact Int.mul_le_mul_of_nonneg_right h (by omega)
    exact Int.le_of_mul_le_mul_right hmul hp2

def le : Q → Q → Prop :=
  Quotient.lift₂ QRep.le (fun a1 b1 a2 b2 ha hb => propext (le_sound a1 a2 b1 b2 ha hb))

def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

-- Ring & field laws for Q
theorem add_comm (a b : Q) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change (x.num * y.den + y.num * x.den) * ((y.den * x.den : Nat) : Int) =
           (y.num * x.den + x.num * y.den) * ((x.den * y.den : Nat) : Int)
    rw [Int.natCast_mul, Int.natCast_mul]; grind)

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * ((x.den * y.den : Nat) : Int)) *
             ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * ((y.den * z.den : Nat) : Int) + (y.num * z.den + z.num * y.den) * x.den) *
             (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem zero_add (a : Q) : (0 : Q) + a = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (0 * x.den + x.num * 1) * x.den = x.num * ((1 * x.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem add_zero (a : Q) : a + (0 : Q) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (x.num * x.den + (-x.num) * x.den) * 1 = 0 * ((x.den * x.den : Nat) : Int)
    grind)

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem mul_comm (a b : Q) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change (x.num * y.num) * ((y.den * x.den : Nat) : Int) =
           (y.num * x.num) * ((x.den * y.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem one_mul (a : Q) : (1 : Q) * a = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (1 * x.num) * x.den = x.num * ((1 * x.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem mul_one (a : Q) : a * (1 : Q) = a := by rw [mul_comm, one_mul]

theorem mul_add (a b c : Q) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change (x.num * (y.num * z.den + z.num * y.den)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
           ((x.num * y.num) * ((x.den * z.den : Nat) : Int) + (x.num * z.num) * ((x.den * y.den : Nat) : Int)) *
             ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_zero (a : Q) : a * 0 = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (x.num * 0) * 1 = 0 * ((x.den * 1 : Nat) : Int); grind)

theorem zero_mul (a : Q) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem neg_neg (a : Q) : -(-a) = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (-(-x.num)) * x.den = x.num * x.den; grind)

theorem neg_add (a b : Q) : -(a + b) = -a + -b :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change (-(x.num * y.den + y.num * x.den)) * ((x.den * y.den : Nat) : Int) =
           ((-x.num) * y.den + (-y.num) * x.den) * ((x.den * y.den : Nat) : Int)
    grind)

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change (x.num * (-y.num)) * ((x.den * y.den : Nat) : Int) =
           (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int)
    grind)

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hx0 : x.num ≠ 0 := by
    intro h0
    apply hx
    exact Quotient.sound (by change x.num * 1 = 0 * x.den; omega)
  apply Quotient.sound
  unfold QRep.mul QRep.inv
  by_cases h1 : x.num > 0
  · simp only [h1, ↓reduceDIte]
    change (x.num * x.den) * 1 = 1 * ((x.den * x.num.toNat : Nat) : Int)
    rw [Int.natCast_mul]
    have e1 : (x.num.toNat : Int) = x.num := by omega
    rw [e1]; grind
  · have h2 : x.num < 0 := by omega
    simp only [h1, h2, ↓reduceDIte]
    change (x.num * (-x.den)) * 1 = 1 * ((x.den * (-x.num).toNat : Nat) : Int)
    rw [Int.natCast_mul]
    have e1 : ((-x.num).toNat : Int) = -x.num := by omega
    rw [e1]; grind

theorem zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  have := Quotient.exact h
  change (0 : Int) * 1 = 1 * 1 at this
  omega

-- Order lemmas for Q
theorem le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a fun x => by change x.num * x.den ≤ x.num * x.den; omega

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_) h1 h2
  change x.num * y.den ≤ y.num * x.den at h1
  change y.num * z.den ≤ z.num * y.den at h2
  change x.num * z.den ≤ z.num * x.den
  have hx : (0 : Int) < x.den := by have := x.den_pos; omega
  have hy : (0 : Int) < y.den := by have := y.den_pos; omega
  have hz : (0 : Int) < z.den := by have := z.den_pos; omega
  have m1 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have m3 : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
    have e1 : (x.num * z.den) * y.den = (x.num * y.den) * z.den := by grind
    have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by grind
    have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by grind
    omega
  exact Int.le_of_mul_le_mul_right m3 hy

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound ?_) h1 h2
  change x.num * y.den ≤ y.num * x.den at h1
  change y.num * x.den ≤ x.num * y.den at h2
  change x.num * y.den = y.num * x.den
  omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun x y => by
    change x.num * y.den ≤ y.num * x.den ∨ y.num * x.den ≤ x.num * y.den
    omega

theorem lt_iff (a b : Q) : a < b ↔ a ≤ b ∧ a ≠ b := Iff.rfl

theorem lt_iff_not_le {a b : Q} : a < b ↔ ¬ (b ≤ a) := by
  constructor
  · intro ⟨h1, h2⟩ hba
    exact h2 (le_antisymm h1 hba)
  · intro h
    cases le_total a b with
    | inl hab => exact ⟨hab, fun heq => h (heq ▸ le_refl b)⟩
    | inr hba => exact absurd hba h

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_not_le] at h2 ⊢
  intro hca
  exact h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_not_le] at h1 ⊢
  intro hca
  exact h1 (le_trans h2 hca)

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) h
  change x.num * y.den ≤ y.num * x.den at h
  change (z.num * x.den + x.num * z.den) * ((z.den * y.den : Nat) : Int) ≤
         (z.num * y.den + y.num * z.den) * ((z.den * x.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hz : (0 : Int) < z.den := by have := z.den_pos; omega
  have hz2 : (0 : Int) ≤ (z.den : Int) * (z.den : Int) := Int.mul_nonneg (by omega) (by omega)
  have hm := Int.mul_le_mul_of_nonneg_right h hz2
  have e1 : (z.num * x.den + x.num * z.den) * (z.den * y.den) =
            z.num * z.den * x.den * y.den + (x.num * y.den) * (z.den * z.den) := by grind
  have e2 : (z.num * y.den + y.num * z.den) * (z.den * x.den) =
            z.num * z.den * x.den * y.den + (y.num * x.den) * (z.den * z.den) := by grind
  rw [e1, e2]; omega

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have s1 : a + c ≤ a + d := add_le_add_left h2 a
  have s2 : a + d ≤ b + d := by rw [add_comm a d, add_comm b d]; exact add_le_add_left h1 d
  exact le_trans s1 s2

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have e1 : (-a + -b) + a = -b := by
    rw [add_comm (-a) (-b), add_assoc, add_comm (-a) a, add_neg_cancel, add_zero]
  have e2 : (-a + -b) + b = -a := by
    rw [add_assoc, add_comm (-b) b, add_neg_cancel, add_zero]
  rw [e1, e2] at h1
  exact h1

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb => ?_) ha hb
  change 0 * x.den ≤ x.num * 1 at ha
  change 0 * y.den ≤ y.num * 1 at hb
  change 0 * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * 1
  have hx : 0 ≤ x.num := by omega
  have hy : 0 ≤ y.num := by omega
  have := Int.mul_nonneg hx hy
  omega

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by
    have := add_le_add_left h (-a)
    rw [add_comm (-a) a, add_neg_cancel] at this
    rwa [add_comm (-a) b] at this
  have hm : 0 ≤ c * (b - a) := mul_nonneg hc hba
  have hd : c * (b - a) = c * b + -(c * a) := by
    rw [sub_eq_add_neg, mul_add, mul_neg]
  rw [hd] at hm
  have h2 := add_le_add_left hm (c * a)
  rw [add_zero, add_comm (c * b) (-(c * a)), ← add_assoc, add_neg_cancel, zero_add] at h2
  exact h2

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg (le_of_lt ha) (le_of_lt hb), fun h0 => ?_⟩
  have hmul : (a * b) * inv b = 0 * inv b := congrArg (· * inv b) h0.symm
  rw [mul_assoc, mul_inv_cancel hb.2.symm, mul_one, zero_mul] at hmul
  exact ha.2 hmul.symm

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  rw [lt_iff_not_le]
  intro hle
  have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
  rw [mul_inv_cancel ha.2.symm, mul_zero] at h1
  have h01 : (0 : Q) < 1 := by
    refine ⟨?_, zero_ne_one⟩
    change (0 : Int) * 1 ≤ 1 * 1; omega
  exact (lt_iff_not_le.mp h01) h1

noncomputable def abs (a : Q) : Q :=
  open Classical in if 0 ≤ a then a else -a

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  unfold abs
  split
  · assumption
  · rename_i h
    have ha : a ≤ 0 := le_of_lt (lt_iff_not_le.mpr h)
    have := neg_le_neg ha
    have h0 : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * 1 = 0 * 1; omega)
    rwa [h0] at this

theorem le_abs_self (a : Q) : a ≤ abs a := by
  unfold abs
  split
  · exact le_refl a
  · rename_i h
    have ha : a ≤ 0 := le_of_lt (lt_iff_not_le.mpr h)
    have h0 : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * 1 = 0 * 1; omega)
    have hna : 0 ≤ -a := by rw [← h0]; exact neg_le_neg ha
    exact le_trans ha hna

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  unfold abs
  split
  · rename_i h
    have h0 : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * 1 = 0 * 1; omega)
    have hna : -a ≤ 0 := by rw [← h0]; exact neg_le_neg h
    exact le_trans hna h
  · exact le_refl (-a)

theorem abs_le_iff {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self a) h)
    rwa [neg_neg] at this
  · intro ⟨h1, h2⟩
    unfold abs
    split
    · exact h2
    · have := neg_le_neg h1
      rwa [neg_neg] at this

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  apply le_antisymm
  · rw [abs_le_iff]
    refine ⟨?_, neg_le_abs_self a⟩
    have := neg_le_neg (le_abs_self a)
    exact this
  · rw [abs_le_iff]
    refine ⟨?_, ?_⟩
    · have := neg_le_neg (le_abs_self (-a))
      rwa [neg_neg] at this
    · have := neg_le_abs_self (-a)
      rwa [neg_neg] at this

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]
  rw [← h, abs_neg]

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]
    have h1 : -abs a ≤ a := by
      have := neg_le_neg (neg_le_abs_self a); rwa [neg_neg] at this
    have h2 : -abs b ≤ b := by
      have := neg_le_neg (neg_le_abs_self b); rwa [neg_neg] at this
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  have h0 : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * 1 = 0 * 1; omega)
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := mul_nonneg ha hb
    simp only [abs, ha, hb, hab, ↓reduceIte]
  · have hb' : b ≤ 0 := le_of_lt (lt_iff_not_le.mpr hb)
    have hnb : 0 ≤ -b := by rw [← h0]; exact neg_le_neg hb'
    have hm : 0 ≤ -(a * b) := by rw [← mul_neg]; exact mul_nonneg ha hnb
    simp only [abs, ha, hb, ↓reduceIte]
    split
    · rename_i hab
      have hle : a * b ≤ 0 := by have := neg_le_neg hm; rwa [neg_neg, h0] at this
      have h0ab : a * b = 0 := le_antisymm hle hab
      rw [mul_neg, h0ab, h0]
    · rw [mul_neg]
  · have ha' : a ≤ 0 := le_of_lt (lt_iff_not_le.mpr ha)
    have hna : 0 ≤ -a := by rw [← h0]; exact neg_le_neg ha'
    have hm : 0 ≤ -(a * b) := by rw [← neg_mul]; exact mul_nonneg hna hb
    simp only [abs, ha, hb, ↓reduceIte]
    split
    · rename_i hab
      have hle : a * b ≤ 0 := by have := neg_le_neg hm; rwa [neg_neg, h0] at this
      have h0ab : a * b = 0 := le_antisymm hle hab
      rw [neg_mul, h0ab, h0]
    · rw [neg_mul]
  · have ha' : a ≤ 0 := le_of_lt (lt_iff_not_le.mpr ha)
    have hb' : b ≤ 0 := le_of_lt (lt_iff_not_le.mpr hb)
    have hna : 0 ≤ -a := by rw [← h0]; exact neg_le_neg ha'
    have hnb : 0 ≤ -b := by rw [← h0]; exact neg_le_neg hb'
    have eq1 : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]
    have hab : 0 ≤ a * b := by rw [← eq1]; exact mul_nonneg hna hnb
    simp only [abs, ha, hb, hab, ↓reduceIte, eq1]

def invNat (n : Nat) : Q := mk 1 (n + 1) (by omega)

theorem invNat_pos (n : Nat) : (0 : Q) < invNat n := by
  refine ⟨?_, ?_⟩
  · change (0 : Int) * ((n + 1 : Nat) : Int) ≤ 1 * 1; omega
  · intro h
    have := Quotient.exact h
    change (0 : Int) * ((n + 1 : Nat) : Int) = 1 * 1 at this
    omega

theorem invNat_anti {m n : Nat} (h : m ≤ n) : invNat n ≤ invNat m := by
  change (1 : Int) * ((m + 1 : Nat) : Int) ≤ 1 * ((n + 1 : Nat) : Int)
  omega

theorem archimedean_invNat {ε : Q} (hε : 0 < ε) : ∃ n : Nat, invNat n < ε := by
  refine Quotient.inductionOn ε (fun x hx => ?_) hε
  have hle : (0 : Int) * x.den ≤ x.num * 1 := hx.1
  have hne : x.num ≠ 0 := by
    intro h0
    apply hx.2
    exact Quotient.sound (by change 0 * x.den = x.num * 1; omega)
  have hxpos : 0 < x.num := by omega
  refine ⟨x.den, ?_, ?_⟩
  · change (1 : Int) * x.den ≤ x.num * ((x.den + 1 : Nat) : Int)
    have h1 : (1 : Int) * x.den ≤ x.num * x.den :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : x.num * x.den ≤ x.num * ((x.den + 1 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · intro h
    have he := Quotient.exact h
    change (1 : Int) * x.den = x.num * ((x.den + 1 : Nat) : Int) at he
    have h1 : x.num * ((x.den + 1 : Nat) : Int) ≥ 1 * ((x.den + 1 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem archimedean_nat (q : Q) : ∃ n : Nat, q ≤ ofNat n := by
  refine Quotient.inductionOn q fun x => ?_
  by_cases hx : x.num ≤ 0
  · refine ⟨0, ?_⟩
    change x.num * 1 ≤ (0 : Int) * x.den
    omega
  · refine ⟨x.num.toNat, ?_⟩
    change x.num * 1 ≤ (x.num.toNat : Int) * x.den
    have hd : (1 : Int) ≤ x.den := by have := x.den_pos; omega
    have e1 : (x.num.toNat : Int) = x.num := by omega
    rw [e1]
    have := Int.mul_le_mul_of_nonneg_left hd (by omega : (0 : Int) ≤ x.num)
    omega

theorem half_pos {ε : Q} (hε : 0 < ε) : 0 < ε / 2 := by
  have h2 : (0 : Q) < 2 := by
    refine ⟨?_, ?_⟩
    · change (0 : Int) * 1 ≤ 2 * 1; omega
    · intro h; have := Quotient.exact h; change (0 : Int) * 1 = 2 * 1 at this; omega
  exact mul_pos hε (inv_pos h2)

theorem half_add_half (ε : Q) : ε / 2 + ε / 2 = ε := by
  have h2ne : (2 : Q) ≠ 0 := by
    intro h; have := Quotient.exact h; change (2 : Int) * 1 = 0 * 1 at this; omega
  have h11 : (1 : Q) + 1 = 2 := Quotient.sound (by change (1 * 1 + 1 * 1 : Int) * 1 = 2 * 1; omega)
  change ε * inv 2 + ε * inv 2 = ε
  calc ε * inv 2 + ε * inv 2 = (1 * ε + 1 * ε) * inv 2 := by
        rw [one_mul, add_mul]
    _ = ((1 + 1) * ε) * inv 2 := by rw [← add_mul]
    _ = (2 * ε) * inv 2 := by rw [h11]
    _ = ε * (2 * inv 2) := by rw [mul_comm 2 ε, mul_assoc]
    _ = ε * 1 := by rw [mul_inv_cancel h2ne]
    _ = ε := mul_one ε

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem abs_zero : abs (0 : Q) = 0 := by
  have h : (0 : Q) ≤ 0 := le_refl 0
  simp [abs, h]

theorem abs_sub_le (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
        add_comm (-b) b, add_neg_cancel, zero_add]
  rw [h]
  exact abs_add_le (a - b) (b - c)

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  refine ⟨add_le_add (le_of_lt h1) (le_of_lt h2), fun heq => ?_⟩
  have hle : b + c ≤ a + c := by
    have s1 : b + c ≤ b + d := add_le_add_left (le_of_lt h2) b
    rw [← heq] at s1
    exact s1
  have hba : b ≤ a := by
    have := add_le_add_left hle (-c)
    rw [add_comm (-c) (b + c), add_assoc, add_neg_cancel, add_zero,
        add_comm (-c) (a + c), add_assoc, add_neg_cancel, add_zero] at this
    exact this
  exact (lt_iff_not_le.mp h1) hba

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  refine ⟨add_le_add_left (le_of_lt h) c, fun heq => ?_⟩
  have h1 : -c + (c + a) = -c + (c + b) := congrArg (fun x => -c + x) heq
  rw [← add_assoc, add_comm (-c) c, add_neg_cancel, zero_add,
      ← add_assoc, add_comm (-c) c, add_neg_cancel, zero_add] at h1
  exact h.2 h1

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  refine ⟨mul_le_mul_of_nonneg_left (le_of_lt h) (le_of_lt hc), fun heq => ?_⟩
  have h1 : inv c * (c * a) = inv c * (c * b) := congrArg (fun x => inv c * x) heq
  rw [← mul_assoc, mul_comm (inv c) c, mul_inv_cancel hc.2.symm, one_mul,
      ← mul_assoc, mul_comm (inv c) c, mul_inv_cancel hc.2.symm, one_mul] at h1
  exact h.2 h1

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change (m : Int) * 1 ≤ (n : Int) * 1; omega

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n :=
  Quotient.sound (by change ((m + n : Nat) : Int) * 1 = ((m : Int) * 1 + (n : Int) * 1) * 1; omega)

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n :=
  Quotient.sound (by change ((m * n : Nat) : Int) * 1 = ((m : Int) * (n : Int)) * 1; rw [Int.natCast_mul])

theorem div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)

theorem mul_div_cancel {a b : Q} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * inv b) * b = a
  rw [mul_assoc, mul_comm (inv b) b, mul_inv_cancel hb, mul_one]

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm, mul_div_cancel hb]

end Q

/-! ## Section 2: Complete Ordered Field of Cauchy Reals `R` -/

def IsCauchyQ (a : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (a m - a n) < ε

structure CSeq where
  seq : Nat → Q
  cauchy : IsCauchyQ seq

namespace CSeq

def equiv (a b : CSeq) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem equiv_refl (a : CSeq) : equiv a a := fun ε hε =>
  ⟨0, fun n _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem equiv_symm {a b : CSeq} (h : equiv a b) : equiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem equiv_trans {a b c : CSeq} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := fun ε hε => by
  have hε2 : 0 < ε / 2 := Q.half_pos hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have s1 := Q.abs_sub_le (a.seq n) (b.seq n) (c.seq n)
  have s2 := Q.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                          (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Q.half_add_half] at s2
  exact Q.lt_of_le_of_lt s1 s2

instance : Setoid CSeq where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

theorem bounded (a : CSeq) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  have h01 : (0 : Q) < 1 := ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩
  obtain ⟨N, hN⟩ := a.cauchy 1 h01
  -- Bound the first N terms inductively
  have hfin : ∀ k : Nat, ∃ M : Q, 0 < M ∧ ∀ i < k, Q.abs (a.seq i) ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨1, h01, fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨M, hMpos, hM⟩ := ih
      refine ⟨M + Q.abs (a.seq k) + 1, ?_, fun i hi => ?_⟩
      · have h1 : 0 ≤ Q.abs (a.seq k) := Q.abs_nonneg _
        have h2 : 0 < M + Q.abs (a.seq k) :=
          Q.lt_of_lt_of_le hMpos (by
            have := Q.add_le_add_left h1 M
            rwa [Q.add_zero] at this)
        exact Q.lt_of_lt_of_le h2 (by
          have := Q.add_le_add_left (Q.le_of_lt h01) (M + Q.abs (a.seq k))
          rwa [Q.add_zero] at this)
      · by_cases hik : i < k
        · have h1 := hM i hik
          have h2 : M ≤ M + Q.abs (a.seq k) := by
            have := Q.add_le_add_left (Q.abs_nonneg (a.seq k)) M
            rwa [Q.add_zero] at this
          have h3 : M + Q.abs (a.seq k) ≤ M + Q.abs (a.seq k) + 1 := by
            have := Q.add_le_add_left (Q.le_of_lt h01) (M + Q.abs (a.seq k))
            rwa [Q.add_zero] at this
          exact Q.le_trans h1 (Q.le_trans h2 h3)
        · have hik' : i = k := by omega
          subst hik'
          have h1 : Q.abs (a.seq i) ≤ M + Q.abs (a.seq i) := by
            have := Q.add_le_add_left (Q.le_of_lt hMpos) (Q.abs (a.seq i))
            rw [Q.add_zero, Q.add_comm] at this
            exact this
          have h2 : M + Q.abs (a.seq i) ≤ M + Q.abs (a.seq i) + 1 := by
            have := Q.add_le_add_left (Q.le_of_lt h01) (M + Q.abs (a.seq i))
            rwa [Q.add_zero] at this
          exact Q.le_trans h1 h2
  obtain ⟨M, hMpos, hM⟩ := hfin N
  refine ⟨M + Q.abs (a.seq N) + 1, ?_, fun n => ?_⟩
  · have h1 : 0 < M + Q.abs (a.seq N) :=
      Q.lt_of_lt_of_le hMpos (by
        have := Q.add_le_add_left (Q.abs_nonneg (a.seq N)) M
        rwa [Q.add_zero] at this)
    exact Q.lt_of_lt_of_le h1 (by
      have := Q.add_le_add_left (Q.le_of_lt h01) (M + Q.abs (a.seq N))
      rwa [Q.add_zero] at this)
  · by_cases hn : n < N
    · have h1 := hM n hn
      have h2 : M ≤ M + Q.abs (a.seq N) := by
        have := Q.add_le_add_left (Q.abs_nonneg (a.seq N)) M
        rwa [Q.add_zero] at this
      have h3 : M + Q.abs (a.seq N) ≤ M + Q.abs (a.seq N) + 1 := by
        have := Q.add_le_add_left (Q.le_of_lt h01) (M + Q.abs (a.seq N))
        rwa [Q.add_zero] at this
      exact Q.le_trans h1 (Q.le_trans h2 h3)
    · have hn' : N ≤ n := by omega
      have hdiff : Q.abs (a.seq n - a.seq N) < 1 := hN n N hn' (Nat.le_refl N)
      have htri : Q.abs (a.seq n) ≤ Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) := by
        have heq : a.seq n = (a.seq n - a.seq N) + a.seq N := by
          rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq N) (a.seq N), Q.add_neg_cancel, Q.add_zero]
        have hle := Q.abs_add_le (a.seq n - a.seq N) (a.seq N)
        rwa [← heq] at hle
      have h1 : Q.abs (a.seq n) ≤ 1 + Q.abs (a.seq N) :=
        Q.le_trans htri (Q.add_le_add (Q.le_of_lt hdiff) (Q.le_refl _))
      have h2 : 1 + Q.abs (a.seq N) ≤ M + Q.abs (a.seq N) + 1 := by
        have eq1 : M + Q.abs (a.seq N) + 1 = (1 + Q.abs (a.seq N)) + M := by
          rw [Q.add_comm M (Q.abs (a.seq N)), Q.add_assoc, Q.add_comm M 1, ← Q.add_assoc, Q.add_comm (Q.abs (a.seq N)) 1]
        rw [eq1]
        have := Q.add_le_add_left (Q.le_of_lt hMpos) (1 + Q.abs (a.seq N))
        rwa [Q.add_zero] at this
      exact Q.le_trans h1 h2

def const (q : Q) : CSeq :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩⟩

def add (a b : CSeq) : CSeq :=
  ⟨fun n => a.seq n + b.seq n, fun ε hε => by
    obtain ⟨Na, hNa⟩ := a.cauchy (ε / 2) (Q.half_pos hε)
    obtain ⟨Nb, hNb⟩ := b.cauchy (ε / 2) (Q.half_pos hε)
    refine ⟨max Na Nb, fun m n hm hn => ?_⟩
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
               (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
      rw [Q.add_assoc, ← Q.add_assoc (b.seq m) (-a.seq n) (-b.seq n),
          Q.add_comm (b.seq m) (-a.seq n), Q.add_assoc (-a.seq n) (b.seq m) (-b.seq n),
          ← Q.add_assoc]
    rw [heq]
    have s1 := Q.abs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)
    have s2 := Q.add_lt_add
      (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [Q.half_add_half] at s2
    exact Q.lt_of_le_of_lt s1 s2⟩

def neg (a : CSeq) : CSeq :=
  ⟨fun n => -(a.seq n), fun ε hε => by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - (-a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn⟩

def mul (a b : CSeq) : CSeq :=
  ⟨fun n => a.seq n * b.seq n, fun ε hε => by
    obtain ⟨Ba, hBa, hBa_le⟩ := a.bounded
    obtain ⟨Bb, hBb, hBb_le⟩ := b.bounded
    have hεa : 0 < (ε / 2) / Bb := Q.div_pos (Q.half_pos hε) hBb
    have hεb : 0 < (ε / 2) / Ba := Q.div_pos (Q.half_pos hε) hBa
    obtain ⟨Na, hNa⟩ := a.cauchy ((ε / 2) / Bb) hεa
    obtain ⟨Nb, hNb⟩ := b.cauchy ((ε / 2) / Ba) hεb
    refine ⟨max Na Nb, fun m n hm hn => ?_⟩
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
               (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)) (a.seq n * b.seq m) (-(a.seq n * b.seq n)),
          Q.add_comm (-(a.seq n * b.seq m)) (a.seq n * b.seq m), Q.add_neg_cancel, Q.zero_add]
    rw [heq]
    have s1 := Q.abs_add_le ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [Q.abs_mul, Q.abs_mul] at s1
    have t1 : Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) < ε / 2 := by
      have p1 : Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) ≤ Q.abs (a.seq m - a.seq n) * Bb :=
        Q.mul_le_mul_of_nonneg_left (hBb_le m) (Q.abs_nonneg _)
      have p2 : Q.abs (a.seq m - a.seq n) * Bb < ((ε / 2) / Bb) * Bb :=
        Q.mul_lt_mul_of_pos_right
          (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)) hBb
      rw [Q.mul_div_cancel hBb.2.symm] at p2
      exact Q.lt_of_le_of_lt p1 p2
    have t2 : Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) < ε / 2 := by
      have p1 : Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) ≤ Ba * Q.abs (b.seq m - b.seq n) :=
        Q.mul_le_mul_of_nonneg_right (hBa_le n) (Q.abs_nonneg _)
      have p2 : Ba * Q.abs (b.seq m - b.seq n) < Ba * ((ε / 2) / Ba) :=
        Q.mul_lt_mul_of_pos_left
          (hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)) hBa
      rw [Q.div_mul_cancel hBa.2.symm] at p2
      exact Q.lt_of_le_of_lt p1 p2
    have s2 := Q.add_lt_add t1 t2
    rw [Q.half_add_half] at s2
    exact Q.lt_of_le_of_lt s1 s2⟩

def le (a b : CSeq) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

end CSeq

def R : Type := Quotient (inferInstance : Setoid CSeq)

namespace R

def mk (x : CSeq) : R := Quotient.mk' x
def ofQ (q : Q) : R := mk (CSeq.const q)
def ofInt (n : Int) : R := ofQ (Q.ofInt n)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)

instance : Zero R := ⟨ofQ 0⟩
instance : One R := ⟨ofQ 1⟩
instance (n : Nat) : OfNat R n := ⟨ofNat n⟩

private theorem add_sound (a1 a2 b1 b2 : CSeq) (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.add a1 b1 ≈ CSeq.add a2 b2 := fun ε hε => by
  obtain ⟨Na, hNa⟩ := ha (ε / 2) (Q.half_pos hε)
  obtain ⟨Nb, hNb⟩ := hb (ε / 2) (Q.half_pos hε)
  refine ⟨max Na Nb, fun n hn => ?_⟩
  change Q.abs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) < ε
  have heq : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
             (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [Q.add_assoc, ← Q.add_assoc (b1.seq n) (-a2.seq n) (-b2.seq n),
        Q.add_comm (b1.seq n) (-a2.seq n), Q.add_assoc (-a2.seq n) (b1.seq n) (-b2.seq n),
        ← Q.add_assoc]
  rw [heq]
  have s1 := Q.abs_add_le (a1.seq n - a2.seq n) (b1.seq n - b2.seq n)
  have s2 := Q.add_lt_add (hNa n (Nat.le_trans (Nat.le_max_left _ _) hn))
                          (hNb n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Q.half_add_half] at s2
  exact Q.lt_of_le_of_lt s1 s2

def add : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk' (CSeq.add a b)) (fun a1 b1 a2 b2 ha hb =>
    Quotient.sound (add_sound a1 a2 b1 b2 ha hb))

private theorem neg_sound (a1 a2 : CSeq) (ha : a1 ≈ a2) :
    CSeq.neg a1 ≈ CSeq.neg a2 := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (-a1.seq n - (-a2.seq n)) < ε
  have heq : -a1.seq n - (-a2.seq n) = -(a1.seq n - a2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
  rw [heq, Q.abs_neg]
  exact hN n hn

def neg : R → R :=
  Quotient.lift (fun a => Quotient.mk' (CSeq.neg a)) (fun a1 a2 ha =>
    Quotient.sound (neg_sound a1 a2 ha))

private theorem mul_sound (a1 a2 b1 b2 : CSeq) (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.mul a1 b1 ≈ CSeq.mul a2 b2 := fun ε hε => by
  obtain ⟨Ba, hBa, hBa_le⟩ := a2.bounded
  obtain ⟨Bb, hBb, hBb_le⟩ := b1.bounded
  obtain ⟨Na, hNa⟩ := ha ((ε / 2) / Bb) (Q.div_pos (Q.half_pos hε) hBb)
  obtain ⟨Nb, hNb⟩ := hb ((ε / 2) / Ba) (Q.div_pos (Q.half_pos hε) hBa)
  refine ⟨max Na Nb, fun n hn => ?_⟩
  change Q.abs (a1.seq n * b1.seq n - a2.seq n * b2.seq n) < ε
  have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
             (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a2.seq n * b1.seq n)) (a2.seq n * b1.seq n) (-(a2.seq n * b2.seq n)),
        Q.add_comm (-(a2.seq n * b1.seq n)) (a2.seq n * b1.seq n), Q.add_neg_cancel, Q.zero_add]
  rw [heq]
  have s1 := Q.abs_add_le ((a1.seq n - a2.seq n) * b1.seq n) (a2.seq n * (b1.seq n - b2.seq n))
  rw [Q.abs_mul, Q.abs_mul] at s1
  have t1 : Q.abs (a1.seq n - a2.seq n) * Q.abs (b1.seq n) < ε / 2 := by
    have p1 := Q.mul_le_mul_of_nonneg_left (hBb_le n) (Q.abs_nonneg (a1.seq n - a2.seq n))
    have p2 := Q.mul_lt_mul_of_pos_right (hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)) hBb
    rw [Q.mul_div_cancel hBb.2.symm] at p2
    exact Q.lt_of_le_of_lt p1 p2
  have t2 : Q.abs (a2.seq n) * Q.abs (b1.seq n - b2.seq n) < ε / 2 := by
    have p1 := Q.mul_le_mul_of_nonneg_right (hBa_le n) (Q.abs_nonneg (b1.seq n - b2.seq n))
    have p2 := Q.mul_lt_mul_of_pos_left (hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)) hBa
    rw [Q.div_mul_cancel hBa.2.symm] at p2
    exact Q.lt_of_le_of_lt p1 p2
  have s2 := Q.add_lt_add t1 t2
  rw [Q.half_add_half] at s2
  exact Q.lt_of_le_of_lt s1 s2

def mul : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk' (CSeq.mul a b)) (fun a1 b1 a2 b2 ha hb =>
    Quotient.sound (mul_sound a1 a2 b1 b2 ha hb))

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨fun a b => add a (neg b)⟩
instance : Mul R := ⟨mul⟩

private theorem le_sound (a1 a2 b1 b2 : CSeq) (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.le a1 b1 ↔ CSeq.le a2 b2 := by
  have dir : ∀ x1 x2 y1 y2 : CSeq, x1 ≈ x2 → y1 ≈ y2 → CSeq.le x1 y1 → CSeq.le x2 y2 := by
    intro x1 x2 y1 y2 hx hy hle ε hε
    have hε4 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨N1, hN1⟩ := hx ((ε / 2) / 2) hε4
    obtain ⟨N2, hN2⟩ := hy ((ε / 2) / 2) hε4
    obtain ⟨N3, hN3⟩ := hle (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have s1 := Q.le_of_lt (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    have s2 := Q.le_of_lt (hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn))
    have s3 := hN3 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
    have hxa : x2.seq n ≤ x1.seq n + (ε / 2) / 2 := by
      have := (Q.abs_le_iff.mp s1).1
      -- -(ε/4) ≤ x1 - x2 -> x2 ≤ x1 + ε/4
      have h1 := Q.add_le_add_left this (x2.seq n + (ε / 2) / 2)
      have e1 : x2.seq n + (ε / 2) / 2 + -((ε / 2) / 2) = x2.seq n := by
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      have e2 : x2.seq n + (ε / 2) / 2 + (x1.seq n - x2.seq n) = x1.seq n + (ε / 2) / 2 := by
        rw [Q.sub_eq_add_neg, Q.add_comm (x1.seq n) (-x2.seq n), ← Q.add_assoc,
            Q.add_comm (x2.seq n) ((ε / 2) / 2), Q.add_assoc ((ε / 2) / 2) (x2.seq n) (-x2.seq n),
            Q.add_neg_cancel, Q.add_zero, Q.add_comm]
      rwa [e1, e2] at h1
    have hyb : y1.seq n ≤ y2.seq n + (ε / 2) / 2 := by
      have := (Q.abs_le_iff.mp s2).2
      have h1 := Q.add_le_add_left this (y2.seq n)
      have e1 : y2.seq n + (y1.seq n - y2.seq n) = y1.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_comm (y1.seq n) (-y2.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rwa [e1] at h1
    have hsum : x2.seq n ≤ (y2.seq n + (ε / 2) / 2) + ε / 2 + (ε / 2) / 2 := by
      have t1 : x2.seq n ≤ (y1.seq n + ε / 2) + (ε / 2) / 2 :=
        Q.le_trans hxa (Q.add_le_add s3 (Q.le_refl _))
      have t2 : (y1.seq n + ε / 2) + (ε / 2) / 2 ≤ ((y2.seq n + (ε / 2) / 2) + ε / 2) + (ε / 2) / 2 :=
        Q.add_le_add (Q.add_le_add hyb (Q.le_refl _)) (Q.le_refl _)
      exact Q.le_trans t1 t2
    have heq : (y2.seq n + (ε / 2) / 2) + ε / 2 + (ε / 2) / 2 = y2.seq n + ε := by
      have h1 : (ε / 2) / 2 + ε / 2 + (ε / 2) / 2 = ε := by
        rw [Q.add_comm ((ε / 2) / 2) (ε / 2), Q.add_assoc, Q.half_add_half, Q.half_add_half]
      rw [Q.add_assoc (y2.seq n), Q.add_assoc (y2.seq n), h1]
    rwa [heq] at hsum
  exact ⟨dir a1 a2 b1 b2 ha hb, dir a2 a1 b2 b1 (CSeq.equiv_symm ha) (CSeq.equiv_symm hb)⟩

def le : R → R → Prop :=
  Quotient.lift₂ CSeq.le (fun a1 b1 a2 b2 ha hb => propext (le_sound a1 a2 b1 b2 ha hb))

def lt (a b : R) : Prop := le a b ∧ a ≠ b

instance : LE R := ⟨le⟩
instance : LT R := ⟨lt⟩

-- Ring laws for R
theorem add_comm (a b : R) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) < ε; rw [Q.add_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact hε⟩

theorem add_assoc (a b c : R) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs ((x.seq n + y.seq n + z.seq n) - (x.seq n + (y.seq n + z.seq n))) < ε; rw [Q.add_assoc, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem zero_add (a : R) : (0 : R) + a = a :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs ((0 + x.seq n) - x.seq n) < ε; rw [Q.zero_add, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem add_zero (a : R) : a + (0 : R) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs ((x.seq n + -x.seq n) - 0) < ε; rw [Q.add_neg_cancel, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem mul_comm (a b : R) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs (x.seq n * y.seq n - y.seq n * x.seq n) < ε; rw [Q.mul_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact hε⟩

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs (x.seq n * y.seq n * z.seq n - x.seq n * (y.seq n * z.seq n)) < ε; rw [Q.mul_assoc, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem one_mul (a : R) : (1 : R) * a = a :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs (1 * x.seq n - x.seq n) < ε; rw [Q.one_mul, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem mul_one (a : R) : a * (1 : R) = a := by rw [mul_comm, one_mul]

theorem mul_add (a b c : R) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs (x.seq n * (y.seq n + z.seq n) - (x.seq n * y.seq n + x.seq n * z.seq n)) < ε; rw [Q.mul_add, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : a * 0 = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs (x.seq n * 0 - 0) < ε; rw [Q.mul_zero, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem neg_neg (a : R) : -(-a) = a :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs (-(-x.seq n) - x.seq n) < ε; rw [Q.neg_neg, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem neg_add (a b : R) : -(a + b) = -a + -b :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs (-(x.seq n + y.seq n) - (-x.seq n + -y.seq n)) < ε; rw [Q.neg_add, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem mul_neg (a b : R) : a * (-b) = -(a * b) :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε =>
    ⟨0, fun n _ => by change Q.abs (x.seq n * (-y.seq n) - -(x.seq n * y.seq n)) < ε; rw [Q.mul_neg, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a

theorem zero_ne_one : (0 : R) ≠ 1 := by
  intro h
  have heq := Quotient.exact h
  have h01 : (0 : Q) < 1 := ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩
  obtain ⟨N, hN⟩ := heq 1 h01
  have h1 := hN N (Nat.le_refl N)
  change Q.abs ((0 : Q) - 1) < 1 at h1
  rw [Q.sub_eq_add_neg, Q.zero_add, Q.abs_neg] at h1
  have h1le : (1 : Q) ≤ Q.abs 1 := Q.le_abs_self 1
  exact (Q.lt_iff_not_le.mp h1) h1le

-- Order laws for R
theorem le_refl (a : R) : a ≤ a :=
  Quotient.inductionOn a fun x ε hε => ⟨0, fun n _ => by
    have := Q.add_le_add_left (Q.le_of_lt hε) (x.seq n)
    rwa [Q.add_zero] at this⟩

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 ε hε => ?_) h1 h2
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have s3 : x.seq n ≤ (z.seq n + ε / 2) + ε / 2 :=
    Q.le_trans s1 (Q.add_le_add s2 (Q.le_refl _))
  rwa [Q.add_assoc, Q.half_add_half] at s3

theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound fun ε hε => ?_) h1 h2
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have habs : Q.abs (x.seq n - y.seq n) ≤ ε / 2 := by
    rw [Q.abs_le_iff]
    constructor
    · -- -(ε/2) ≤ x - y from y ≤ x + ε/2
      have h := Q.add_le_add_left s2 (-y.seq n + -(ε / 2))
      have e1 : -y.seq n + -(ε / 2) + y.seq n = -(ε / 2) := by
        rw [Q.add_comm (-y.seq n), Q.add_assoc, Q.add_comm (-y.seq n), Q.add_neg_cancel, Q.add_zero]
      have e2 : -y.seq n + -(ε / 2) + (x.seq n + ε / 2) = x.seq n - y.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(ε / 2)), Q.add_assoc (x.seq n),
            Q.add_comm (ε / 2), Q.add_comm (-(ε / 2)), Q.add_neg_cancel, Q.add_zero, Q.add_comm]
      rwa [e1, e2] at h
    · -- x - y ≤ ε/2 from x ≤ y + ε/2
      have h := Q.add_le_add_left s1 (-y.seq n)
      have e1 : -y.seq n + x.seq n = x.seq n - y.seq n := by rw [Q.add_comm, Q.sub_eq_add_neg]
      have e2 : -y.seq n + (y.seq n + ε / 2) = ε / 2 := by
        rw [← Q.add_assoc, Q.add_comm (-y.seq n), Q.add_neg_cancel, Q.zero_add]
      rwa [e1, e2] at h
  have hlt : ε / 2 < ε := by
    have := Q.add_lt_add_left (Q.half_pos hε) (ε / 2)
    rwa [Q.add_zero, Q.half_add_half] at this
  exact Q.lt_of_le_of_lt habs hlt

private theorem cseq_not_le_iff {x y : CSeq} :
    ¬ CSeq.le x y ↔ ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → y.seq n + δ ≤ x.seq n := by
  constructor
  · intro h
    -- ¬ ∀ ε > 0, ∃ N, ∀ n ≥ N, x n ≤ y n + ε
    have h1 : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ y.seq n + ε < x.seq n := by
      exact Classical.byContradiction fun hno => h fun ε hε =>
        Classical.byContradiction fun hN => hno ⟨ε, hε, fun N =>
          Classical.byContradiction fun hn => hN ⟨N, fun n hNn =>
            Classical.byContradiction fun hlt => hn ⟨n, hNn, Q.lt_iff_not_le.mpr hlt⟩⟩⟩
    obtain ⟨ε, hε, hex⟩ := h1
    have hε4 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨Nx, hNx⟩ := x.cauchy ((ε / 2) / 2) hε4
    obtain ⟨Ny, hNy⟩ := y.cauchy ((ε / 2) / 2) hε4
    obtain ⟨m, hm, hltm⟩ := hex (max Nx Ny)
    refine ⟨ε / 2, Q.half_pos hε, max Nx Ny, fun n hn => ?_⟩
    have hx := (Q.abs_le_iff.mp (Q.le_of_lt (hNx m n
      (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)))).2
    have hy := (Q.abs_le_iff.mp (Q.le_of_lt (hNy n m
      (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)))).2
    -- x m - x n ≤ ε/4 -> x m ≤ x n + ε/4
    -- y n - y m ≤ ε/4 -> y n ≤ y m + ε/4
    -- y m + ε ≤ x m -> y n + ε/2 ≤ y m + ε/4 + ε/2 = y m + 3ε/4 ≤ x m - ε/4 ≤ x n
    have hxm : x.seq m ≤ x.seq n + (ε / 2) / 2 := by
      have h' := Q.add_le_add_left hx (x.seq n)
      have e1 : x.seq n + (x.seq m - x.seq n) = x.seq m := by
        rw [Q.sub_eq_add_neg, Q.add_comm (x.seq m), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rwa [e1] at h'
    have hyn : y.seq n ≤ y.seq m + (ε / 2) / 2 := by
      have h' := Q.add_le_add_left hy (y.seq m)
      have e1 : y.seq m + (y.seq n - y.seq m) = y.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_comm (y.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rwa [e1] at h'
    have s1 : y.seq n + ε / 2 + (ε / 2) / 2 ≤ y.seq m + ε := by
      have t1 := Q.add_le_add hyn (Q.le_refl (ε / 2 + (ε / 2) / 2))
      have e1 : y.seq n + ε / 2 + (ε / 2) / 2 = y.seq n + (ε / 2 + (ε / 2) / 2) := Q.add_assoc _ _ _
      have e2 : (y.seq m + (ε / 2) / 2) + (ε / 2 + (ε / 2) / 2) = y.seq m + ε := by
        rw [Q.add_assoc, Q.add_comm (ε / 2) ((ε / 2) / 2), ← Q.add_assoc ((ε / 2) / 2),
            Q.half_add_half, Q.half_add_half]
      rw [e1, ← e2]; exact t1
    have s2 : y.seq n + ε / 2 + (ε / 2) / 2 ≤ x.seq n + (ε / 2) / 2 :=
      Q.le_trans s1 (Q.le_trans (Q.le_of_lt hltm) hxm)
    have s3 := Q.add_le_add_left s2 (-((ε / 2) / 2))
    have e1 : -((ε / 2) / 2) + (y.seq n + ε / 2 + (ε / 2) / 2) = y.seq n + ε / 2 := by
      rw [Q.add_comm (-((ε / 2) / 2)), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    have e2 : -((ε / 2) / 2) + (x.seq n + (ε / 2) / 2) = x.seq n := by
      rw [Q.add_comm (-((ε / 2) / 2)), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rwa [e1, e2] at s3
  · intro ⟨δ, hδ, N, hN⟩ hle
    obtain ⟨M, hM⟩ := hle (δ / 2) (Q.half_pos hδ)
    let k := max N M
    have h1 := hN k (Nat.le_max_left _ _)
    have h2 := hM k (Nat.le_max_right _ _)
    have h3 : y.seq k + δ ≤ y.seq k + δ / 2 := Q.le_trans h1 h2
    have h4 := Q.add_le_add_left h3 (-y.seq k)
    rw [← Q.add_assoc, Q.add_comm (-y.seq k), Q.add_neg_cancel, Q.zero_add,
        ← Q.add_assoc, Q.add_comm (-y.seq k), Q.add_neg_cancel, Q.zero_add] at h4
    have hlt : δ / 2 < δ := by
      have := Q.add_lt_add_left (Q.half_pos hδ) (δ / 2)
      rwa [Q.add_zero, Q.half_add_half] at this
    exact (Q.lt_iff_not_le.mp hlt) h4

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun x y => by
    by_cases h : CSeq.le x y
    · exact Or.inl h
    · right
      obtain ⟨δ, hδ, N, hN⟩ := cseq_not_le_iff.mp h
      intro ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 : y.seq n ≤ y.seq n + δ := by
        have := Q.add_le_add_left (Q.le_of_lt hδ) (y.seq n); rwa [Q.add_zero] at this
      have h2 : x.seq n ≤ x.seq n + ε := by
        have := Q.add_le_add_left (Q.le_of_lt hε) (x.seq n); rwa [Q.add_zero] at this
      exact Q.le_trans h1 (Q.le_trans (hN n hn) h2)

theorem lt_iff_not_le {a b : R} : a < b ↔ ¬ (b ≤ a) := by
  constructor
  · intro ⟨h1, h2⟩ hba
    exact h2 (le_antisymm h1 hba)
  · intro h
    cases le_total a b with
    | inl hab => exact ⟨hab, fun heq => h (heq ▸ le_refl b)⟩
    | inr hba => exact absurd hba h

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := h.1

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_not_le] at h2 ⊢
  intro hca; exact h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_not_le] at h1 ⊢
  intro hca; exact h1 (le_trans h2 hca)

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  refine Quotient.inductionOn₃ a b c (fun x y z h ε hε => ?_) h
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  change z.seq n + x.seq n ≤ z.seq n + y.seq n + ε
  rw [Q.add_assoc]
  exact Q.add_le_add_left (hN n hn) (z.seq n)

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have s1 := add_le_add_left h2 a
  have s2 : a + d ≤ b + d := by rw [add_comm a d, add_comm b d]; exact add_le_add_left h1 d
  exact le_trans s1 s2

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  refine ⟨add_le_add_left (le_of_lt h) c, fun heq => ?_⟩
  have h1 : -c + (c + a) = -c + (c + b) := congrArg (fun x => -c + x) heq
  rw [← add_assoc, add_comm (-c) c, add_neg_cancel, zero_add,
      ← add_assoc, add_comm (-c) c, add_neg_cancel, zero_add] at h1
  exact h.2 h1

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have s1 := add_lt_add_left h2 a
  have s2 : a + d < b + d := by rw [add_comm a d, add_comm b d]; exact add_lt_add_left h1 d
  exact lt_trans s1 s2

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have e1 : (-a + -b) + a = -b := by
    rw [add_comm (-a) (-b), add_assoc, add_comm (-a) a, add_neg_cancel, add_zero]
  have e2 : (-a + -b) + b = -a := by
    rw [add_assoc, add_comm (-b) b, add_neg_cancel, add_zero]
  rwa [e1, e2] at h1

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb ε hε => ?_) ha hb
  obtain ⟨Bx, hBx, hBx_le⟩ := x.bounded
  obtain ⟨By, hBy, hBy_le⟩ := y.bounded
  have hδ : 0 < (ε / 2) / (Bx + By) := by
    have hsum : 0 < Bx + By := by
      have := Q.add_lt_add hBx hBy; rwa [Q.add_zero] at this
    exact Q.div_pos (Q.half_pos hε) hsum
  -- Choose δ' = min δ 1 so δ'^2 ≤ δ' * 1
  have h01 : (0 : Q) < 1 := ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩
  have hδ1 : 0 < (ε / 2) / (Bx + By + 1) := by
    have hsum : 0 < Bx + By + 1 := by
      have s1 : 0 < Bx + By := by have := Q.add_lt_add hBx hBy; rwa [Q.add_zero] at this
      have s2 := Q.add_lt_add s1 h01; rwa [Q.add_zero] at s2
    exact Q.div_pos (Q.half_pos hε) hsum
  obtain ⟨Nx, hNx⟩ := ha ((ε / 2) / (Bx + By + 1)) hδ1
  obtain ⟨Ny, hNy⟩ := hb ((ε / 2) / (Bx + By + 1)) hδ1
  refine ⟨max Nx Ny, fun n hn => ?_⟩
  let δ := (ε / 2) / (Bx + By + 1)
  have hx0 : (0 : Q) ≤ x.seq n + δ := hNx n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy0 : (0 : Q) ≤ y.seq n + δ := hNy n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change (0 : Q) ≤ x.seq n * y.seq n + ε
  by_cases hxn : 0 ≤ x.seq n <;> by_cases hyn : 0 ≤ y.seq n
  · have hm : 0 ≤ x.seq n * y.seq n := Q.mul_nonneg hxn hyn
    have := Q.add_le_add hm (Q.le_of_lt hε); rwa [Q.add_zero] at this
  · have hyn' : y.seq n ≤ 0 := Q.le_of_lt (Q.lt_iff_not_le.mpr hyn)
    have hneg_y : -y.seq n ≤ δ := by
      have := Q.add_le_add_left hy0 (-y.seq n)
      rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-y.seq n), Q.add_neg_cancel, Q.zero_add] at this
      exact this
    have hx_le : x.seq n ≤ Bx := Q.le_trans (Q.le_abs_self _) (hBx_le n)
    have hmul_le : x.seq n * (-y.seq n) ≤ Bx * δ :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_left hneg_y hxn)
        (Q.mul_le_mul_of_nonneg_right hx_le (Q.le_of_lt hδ1))
    have hBx_lt : Bx ≤ Bx + By + 1 := by
      have s1 : Bx ≤ Bx + By := by have := Q.add_le_add_left (Q.le_of_lt hBy) Bx; rwa [Q.add_zero] at this
      have s2 : Bx + By ≤ Bx + By + 1 := by have := Q.add_le_add_left (Q.le_of_lt h01) (Bx + By); rwa [Q.add_zero] at this
      exact Q.le_trans s1 s2
    have hBδ : Bx * δ ≤ ε / 2 := by
      have s1 := Q.mul_le_mul_of_nonneg_right hBx_lt (Q.le_of_lt hδ1)
      have hsum_pos : (0 : Q) < Bx + By + 1 := by
        have t1 : 0 < Bx + By := by have := Q.add_lt_add hBx hBy; rwa [Q.add_zero] at this
        have t2 := Q.add_lt_add t1 h01; rwa [Q.add_zero] at t2
      rwa [Q.div_mul_cancel hsum_pos.2.symm] at s1
    have hε2 : ε / 2 ≤ ε := by
      have := Q.add_le_add_left (Q.le_of_lt (Q.half_pos hε)) (ε / 2)
      rwa [Q.add_zero, Q.half_add_half] at this
    have hfin : -(x.seq n * y.seq n) ≤ ε := by
      rw [← Q.mul_neg]; exact Q.le_trans hmul_le (Q.le_trans hBδ hε2)
    have := Q.add_le_add_left hfin (x.seq n * y.seq n)
    rwa [Q.add_neg_cancel] at this
  · have hxn' : x.seq n ≤ 0 := Q.le_of_lt (Q.lt_iff_not_le.mpr hxn)
    have hneg_x : -x.seq n ≤ δ := by
      have := Q.add_le_add_left hx0 (-x.seq n)
      rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-x.seq n), Q.add_neg_cancel, Q.zero_add] at this
      exact this
    have hy_le : y.seq n ≤ By := Q.le_trans (Q.le_abs_self _) (hBy_le n)
    have hmul_le : (-x.seq n) * y.seq n ≤ δ * By :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right hneg_x hyn)
        (Q.mul_le_mul_of_nonneg_left hy_le (Q.le_of_lt hδ1))
    have hBy_lt : By ≤ Bx + By + 1 := by
      have s1 : By ≤ Bx + By := by have := Q.add_le_add_left (Q.le_of_lt hBx) By; rw [Q.add_zero, Q.add_comm] at this; exact this
      have s2 : Bx + By ≤ Bx + By + 1 := by have := Q.add_le_add_left (Q.le_of_lt h01) (Bx + By); rwa [Q.add_zero] at this
      exact Q.le_trans s1 s2
    have hBδ : δ * By ≤ ε / 2 := by
      rw [Q.mul_comm]
      have s1 := Q.mul_le_mul_of_nonneg_right hBy_lt (Q.le_of_lt hδ1)
      have hsum_pos : (0 : Q) < Bx + By + 1 := by
        have t1 : 0 < Bx + By := by have := Q.add_lt_add hBx hBy; rwa [Q.add_zero] at this
        have t2 := Q.add_lt_add t1 h01; rwa [Q.add_zero] at t2
      rwa [Q.div_mul_cancel hsum_pos.2.symm] at s1
    have hε2 : ε / 2 ≤ ε := by
      have := Q.add_le_add_left (Q.le_of_lt (Q.half_pos hε)) (ε / 2)
      rwa [Q.add_zero, Q.half_add_half] at this
    have hfin : -(x.seq n * y.seq n) ≤ ε := by
      rw [← Q.neg_mul]; exact Q.le_trans hmul_le (Q.le_trans hBδ hε2)
    have := Q.add_le_add_left hfin (x.seq n * y.seq n)
    rwa [Q.add_neg_cancel] at this
  · have hxn' : x.seq n ≤ 0 := Q.le_of_lt (Q.lt_iff_not_le.mpr hxn)
    have hyn' : y.seq n ≤ 0 := Q.le_of_lt (Q.lt_iff_not_le.mpr hyn)
    have h0 : -(0 : Q) = 0 := Quotient.sound (by change (-0 : Int) * 1 = 0 * 1; omega)
    have h1 : 0 ≤ -x.seq n := by rw [← h0]; exact Q.neg_le_neg hxn'
    have h2 : 0 ≤ -y.seq n := by rw [← h0]; exact Q.neg_le_neg hyn'
    have hm : 0 ≤ x.seq n * y.seq n := by
      have := Q.mul_nonneg h1 h2; rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this
    have := Q.add_le_add hm (Q.le_of_lt hε); rwa [Q.add_zero] at this

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by
    have := add_le_add_left h (-a)
    rw [add_comm (-a) a, add_neg_cancel] at this
    rwa [add_comm (-a) b] at this
  have hm := mul_nonneg hc hba
  have hd : c * (b - a) = c * b + -(c * a) := by rw [sub_eq_add_neg, mul_add, mul_neg]
  rw [hd] at hm
  have h2 := add_le_add_left hm (c * a)
  rw [add_zero, add_comm (c * b) (-(c * a)), ← add_assoc, add_neg_cancel, zero_add] at h2
  exact h2

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

-- Multiplicative inverse on R
private noncomputable def outR (a : R) : CSeq := Classical.choose (Quotient.exists_rep a)
private theorem outR_eq (a : R) : mk (outR a) = a := Classical.choose_spec (Quotient.exists_rep a)

private theorem cseq_nonzero_bound {x : CSeq} (hx : mk x ≠ (0 : R)) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs (x.seq n) := by
  have hord : ¬ ((0 : R) ≤ mk x) ∨ ¬ (mk x ≤ (0 : R)) := by
    exact Classical.byContradiction fun h => hx (le_antisymm
      (Classical.byContradiction fun h2 => h (Or.inr h2))
      (Classical.byContradiction fun h1 => h (Or.inl h1)))
  cases hord with
  | inl h =>
    have h' : ¬ CSeq.le (CSeq.const 0) x := h
    obtain ⟨δ, hδ, N, hN⟩ := cseq_not_le_iff.mp h'
    refine ⟨δ, hδ, N, fun n hn => ?_⟩
    have h1 : x.seq n + δ ≤ (0 : Q) := hN n hn
    have h2 : δ ≤ -x.seq n := by
      have := Q.add_le_add_left h1 (-x.seq n)
      rw [Q.add_zero, ← Q.add_assoc, Q.add_comm (-x.seq n), Q.add_neg_cancel, Q.zero_add] at this
      exact this
    exact Q.le_trans h2 (Q.neg_le_abs_self (x.seq n))
  | inr h =>
    have h' : ¬ CSeq.le x (CSeq.const 0) := h
    obtain ⟨δ, hδ, N, hN⟩ := cseq_not_le_iff.mp h'
    refine ⟨δ, hδ, N, fun n hn => ?_⟩
    have h1 : (0 : Q) + δ ≤ x.seq n := hN n hn
    rw [Q.zero_add] at h1
    exact Q.le_trans h1 (Q.le_abs_self (x.seq n))

private noncomputable def invCSeq (x : CSeq) (hx : mk x ≠ (0 : R)) : CSeq := by
  have hbd := cseq_nonzero_bound hx
  let δ := Classical.choose hbd
  have hδ : 0 < δ := (Classical.choose_spec hbd).1
  let N0 := Classical.choose (Classical.choose_spec hbd).2
  have hN0 : ∀ n, N0 ≤ n → δ ≤ Q.abs (x.seq n) := Classical.choose_spec (Classical.choose_spec hbd).2
  refine ⟨fun n => if n < N0 then 0 else Q.inv (x.seq n), fun ε hε => ?_⟩
  have hδ2 : 0 < δ * δ := Q.mul_pos hδ hδ
  obtain ⟨N1, hN1⟩ := x.cauchy (ε * (δ * δ)) (Q.mul_pos hε hδ2)
  refine ⟨max N0 N1, fun m n hm hn => ?_⟩
  have hm0 : ¬ (m < N0) := by omega
  have hn0 : ¬ (n < N0) := by omega
  simp only [hm0, hn0, ↓reduceIte]
  have hxm : δ ≤ Q.abs (x.seq m) := hN0 m (Nat.le_trans (Nat.le_max_left _ _) hm)
  have hxn : δ ≤ Q.abs (x.seq n) := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hxm_ne : x.seq m ≠ 0 := fun h0 => by
    rw [h0, Q.abs_zero] at hxm; exact (Q.lt_iff_not_le.mp hδ) hxm
  have hxn_ne : x.seq n ≠ 0 := fun h0 => by
    rw [h0, Q.abs_zero] at hxn; exact (Q.lt_iff_not_le.mp hδ) hxn
  have hdiff : Q.inv (x.seq m) - Q.inv (x.seq n) =
               (x.seq n - x.seq m) * (Q.inv (x.seq m) * Q.inv (x.seq n)) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_mul, Q.neg_mul]
    have t1 : x.seq n * (Q.inv (x.seq m) * Q.inv (x.seq n)) = Q.inv (x.seq m) := by
      rw [Q.mul_comm (Q.inv (x.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel hxn_ne, Q.one_mul]
    have t2 : x.seq m * (Q.inv (x.seq m) * Q.inv (x.seq n)) = Q.inv (x.seq n) := by
      rw [← Q.mul_assoc, Q.mul_inv_cancel hxm_ne, Q.one_mul]
    rw [t1, t2]
  rw [hdiff, Q.abs_mul, Q.abs_mul]
  have hinv_le : ∀ q : Q, δ ≤ Q.abs q → Q.abs (Q.inv q) ≤ Q.inv δ := by
    intro q hq
    have hq_ne : q ≠ 0 := fun h0 => by rw [h0, Q.abs_zero] at hq; exact (Q.lt_iff_not_le.mp hδ) hq
    have hqpos : 0 < Q.abs q := Q.lt_of_lt_of_le hδ hq
    have hprod : Q.abs q * Q.abs (Q.inv q) = 1 := by
      rw [← Q.abs_mul, Q.mul_inv_cancel hq_ne]
      have h01 : (0 : Q) ≤ 1 := by change (0 : Int) * 1 ≤ 1 * 1; omega
      simp [Q.abs, h01]
    have h1 : δ * Q.abs (Q.inv q) ≤ 1 := by
      rw [← hprod]; exact Q.mul_le_mul_of_nonneg_right hq (Q.abs_nonneg _)
    have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.le_of_lt (Q.inv_pos hδ))
    rw [← Q.mul_assoc, Q.mul_comm (Q.inv δ) δ, Q.mul_inv_cancel hδ.2.symm, Q.one_mul, Q.mul_one] at h2
    exact h2
  have him : Q.abs (Q.inv (x.seq m)) ≤ Q.inv δ := hinv_le _ hxm
  have hin : Q.abs (Q.inv (x.seq n)) ≤ Q.inv δ := hinv_le _ hxn
  have hprod_inv : Q.abs (Q.inv (x.seq m)) * Q.abs (Q.inv (x.seq n)) ≤ Q.inv δ * Q.inv δ :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_right him (Q.abs_nonneg _))
      (Q.mul_le_mul_of_nonneg_left hin (Q.le_of_lt (Q.inv_pos hδ)))
  have hnm : Q.abs (x.seq n - x.seq m) < ε * (δ * δ) :=
    hN1 n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)
  have s1 := Q.mul_le_mul_of_nonneg_left hprod_inv (Q.abs_nonneg (x.seq n - x.seq m))
  have s2 := Q.mul_lt_mul_of_pos_right hnm (Q.mul_pos (Q.inv_pos hδ) (Q.inv_pos hδ))
  have eq_eps : ε * (δ * δ) * (Q.inv δ * Q.inv δ) = ε := by
    calc ε * (δ * δ) * (Q.inv δ * Q.inv δ)
        = ε * ((δ * Q.inv δ) * (δ * Q.inv δ)) := by
          rw [Q.mul_assoc ε, Q.mul_assoc δ δ, Q.mul_comm δ (Q.inv δ * Q.inv δ),
              Q.mul_assoc (Q.inv δ) (Q.inv δ) δ, Q.mul_comm (Q.inv δ) δ,
              ← Q.mul_assoc δ (Q.inv δ) (δ * Q.inv δ)]
      _ = ε * (1 * 1) := by rw [Q.mul_inv_cancel hδ.2.symm]
      _ = ε := by rw [Q.one_mul, Q.mul_one]
  rw [eq_eps] at s2
  exact Q.lt_of_le_of_lt s1 s2

noncomputable def inv (a : R) : R :=
  open Classical in
  if h : a = 0 then 0
  else mk (invCSeq (outR a) (by rw [outR_eq]; exact h))

noncomputable instance : Div R := ⟨fun a b => a * inv b⟩

theorem mul_inv_cancel {a : R} (ha : a ≠ 0) : a * inv a = 1 := by
  unfold inv
  simp only [ha, ↓reduceDIte]
  have hout : mk (outR a) = a := outR_eq a
  have hgoal : mk (outR a) * mk (invCSeq (outR a) (by rw [hout]; exact ha)) = 1 := by
    apply Quotient.sound
    intro ε hε
    have hbd := cseq_nonzero_bound (x := outR a) (by rw [hout]; exact ha)
    let N0 := Classical.choose (Classical.choose_spec hbd).2
    have hδ : 0 < Classical.choose hbd := (Classical.choose_spec hbd).1
    have hN0 : ∀ n, N0 ≤ n → Classical.choose hbd ≤ Q.abs ((outR a).seq n) :=
      Classical.choose_spec (Classical.choose_spec hbd).2
    refine ⟨N0, fun n hn => ?_⟩
    change Q.abs ((outR a).seq n * (if n < N0 then 0 else Q.inv ((outR a).seq n)) - 1) < ε
    have hnotlt : ¬ (n < N0) := by omega
    simp only [hnotlt, ↓reduceIte]
    have hne : (outR a).seq n ≠ 0 := fun h0 => by
      have := hN0 n hn; rw [h0, Q.abs_zero] at this; exact (Q.lt_iff_not_le.mp hδ) this
    rw [Q.mul_inv_cancel hne, Q.sub_self, Q.abs_zero]
    exact hε
  exact Eq.trans (congrArg (· * mk (invCSeq (outR a) (by rw [hout]; exact ha))) hout.symm) hgoal

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  rw [lt_iff_not_le]
  intro hle
  have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
  rw [mul_inv_cancel ha.2.symm, mul_zero] at h1
  have h01 : (0 : R) < 1 := by
    refine ⟨?_, zero_ne_one⟩
    intro ε hε; refine ⟨0, fun _ _ => ?_⟩
    change (0 : Q) ≤ 1 + ε
    have h1pos : (0 : Q) ≤ 1 := by change (0 : Int) * 1 ≤ 1 * 1; omega
    have := Q.add_le_add h1pos (Q.le_of_lt hε); rwa [Q.add_zero] at this
  exact (lt_iff_not_le.mp h01) h1

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg (le_of_lt ha) (le_of_lt hb), fun h0 => ?_⟩
  have hmul := congrArg (· * inv b) h0.symm
  rw [mul_assoc, mul_inv_cancel hb.2.symm, mul_one, zero_mul] at hmul
  exact ha.2 hmul.symm

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  refine ⟨mul_le_mul_of_nonneg_left (le_of_lt h) (le_of_lt hc), fun heq => ?_⟩
  have h1 : inv c * (c * a) = inv c * (c * b) := congrArg (fun x => inv c * x) heq
  rw [← mul_assoc, mul_comm (inv c) c, mul_inv_cancel hc.2.symm, one_mul,
      ← mul_assoc, mul_comm (inv c) c, mul_inv_cancel hc.2.symm, one_mul] at h1
  exact h.2 h1

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem ofQ_le {p q : Q} (h : p ≤ q) : ofQ p ≤ ofQ q := fun ε hε =>
  ⟨0, fun _ _ => Q.le_trans h (by have := Q.add_le_add_left (Q.le_of_lt hε) q; rwa [Q.add_zero] at this)⟩

theorem ofQ_lt {p q : Q} (h : p < q) : ofQ p < ofQ q := by
  rw [lt_iff_not_le]
  intro hle
  have hdiff : 0 < q - p := by
    have := Q.add_lt_add_left h (-p)
    rw [Q.add_comm (-p) p, Q.add_neg_cancel, Q.add_comm (-p) q] at this
    exact this
  obtain ⟨N, hN⟩ := hle ((q - p) / 2) (Q.half_pos hdiff)
  have h1 := hN N (Nat.le_refl N)
  change q ≤ p + (q - p) / 2 at h1
  have h2 := Q.add_le_add_left h1 (-p)
  rw [Q.add_comm (-p) q, ← Q.add_assoc, Q.add_comm (-p) p, Q.add_neg_cancel, Q.zero_add] at h2
  have hlt : (q - p) / 2 < q - p := by
    have := Q.add_lt_add_left (Q.half_pos hdiff) ((q - p) / 2)
    rwa [Q.add_zero, Q.half_add_half] at this
  exact (Q.lt_iff_not_le.mp hlt) h2

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by change Q.abs ((p + q) - (p + q)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by change Q.abs (-p - (-p)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by change Q.abs (p * q - p * q) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem ofQ_sub (p q : Q) : ofQ (p - q) = ofQ p - ofQ q := by
  rw [Q.sub_eq_add_neg, ofQ_add, ofQ_neg, sub_eq_add_neg]

theorem neg_zero : -(0 : R) = 0 := by
  have h : -ofQ 0 = ofQ (-0) := (ofQ_neg 0).symm
  change -ofQ 0 = ofQ 0
  rw [h]
  exact congrArg ofQ (Quotient.sound (by change (-0 : Int) * 1 = 0 * 1; omega))

noncomputable def abs (a : R) : R :=
  open Classical in if 0 ≤ a then a else -a

theorem abs_nonneg (a : R) : 0 ≤ abs a := by
  unfold abs
  split
  · assumption
  · rename_i h
    have ha : a ≤ 0 := le_of_lt (lt_iff_not_le.mpr h)
    have := neg_le_neg ha; rwa [neg_zero] at this

theorem le_abs_self (a : R) : a ≤ abs a := by
  unfold abs
  split
  · exact le_refl a
  · rename_i h
    have ha : a ≤ 0 := le_of_lt (lt_iff_not_le.mpr h)
    have hna : 0 ≤ -a := by rw [← neg_zero]; exact neg_le_neg ha
    exact le_trans ha hna

theorem neg_le_abs_self (a : R) : -a ≤ abs a := by
  unfold abs
  split
  · rename_i h
    have hna : -a ≤ 0 := by rw [← neg_zero]; exact neg_le_neg h
    exact le_trans hna h
  · exact le_refl (-a)

theorem abs_le_iff {a b : R} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self a) h)
    rwa [neg_neg] at this
  · intro ⟨h1, h2⟩
    unfold abs
    split
    · exact h2
    · have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_add_le (a b : R) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]
    have h1 : -abs a ≤ a := by have := neg_le_neg (neg_le_abs_self a); rwa [neg_neg] at this
    have h2 : -abs b ≤ b := by have := neg_le_neg (neg_le_abs_self b); rwa [neg_neg] at this
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_sub_le (a b c : R) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
        add_comm (-b) b, add_neg_cancel, zero_add]
  rw [h]
  exact abs_add_le (a - b) (b - c)

theorem abs_neg (a : R) : abs (-a) = abs a := by
  apply le_antisymm
  · rw [abs_le_iff]
    exact ⟨neg_le_neg (le_abs_self a), neg_le_abs_self a⟩
  · rw [abs_le_iff]
    refine ⟨?_, ?_⟩
    · have := neg_le_neg (le_abs_self (-a)); rwa [neg_neg] at this
    · have := neg_le_abs_self (-a); rwa [neg_neg] at this

theorem abs_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]
  rw [← h, abs_neg]

theorem abs_zero : abs (0 : R) = 0 := by
  have h : (0 : R) ≤ 0 := le_refl 0
  simp [abs, h]

theorem abs_of_nonneg {a : R} (ha : 0 ≤ a) : abs a = a := by simp [abs, ha]

theorem abs_mul (a b : R) : abs (a * b) = abs a * abs b := by
  have h0 : -(0 : R) = 0 := neg_zero
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := mul_nonneg ha hb
    simp only [abs, ha, hb, hab, ↓reduceIte]
  · have hb' : b ≤ 0 := le_of_lt (lt_iff_not_le.mpr hb)
    have hnb : 0 ≤ -b := by rw [← h0]; exact neg_le_neg hb'
    have hm : 0 ≤ -(a * b) := by rw [← mul_neg]; exact mul_nonneg ha hnb
    simp only [abs, ha, hb, ↓reduceIte]
    split
    · rename_i hab
      have hle : a * b ≤ 0 := by have := neg_le_neg hm; rwa [neg_neg, h0] at this
      have h0ab : a * b = 0 := le_antisymm hle hab
      rw [mul_neg, h0ab, h0]
    · rw [mul_neg]
  · have ha' : a ≤ 0 := le_of_lt (lt_iff_not_le.mpr ha)
    have hna : 0 ≤ -a := by rw [← h0]; exact neg_le_neg ha'
    have hm : 0 ≤ -(a * b) := by rw [← neg_mul]; exact mul_nonneg hna hb
    simp only [abs, ha, hb, ↓reduceIte]
    split
    · rename_i hab
      have hle : a * b ≤ 0 := by have := neg_le_neg hm; rwa [neg_neg, h0] at this
      have h0ab : a * b = 0 := le_antisymm hle hab
      rw [neg_mul, h0ab, h0]
    · rw [neg_mul]
  · have ha' : a ≤ 0 := le_of_lt (lt_iff_not_le.mpr ha)
    have hb' : b ≤ 0 := le_of_lt (lt_iff_not_le.mpr hb)
    have hna : 0 ≤ -a := by rw [← h0]; exact neg_le_neg ha'
    have hnb : 0 ≤ -b := by rw [← h0]; exact neg_le_neg hb'
    have eq1 : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]
    have hab : 0 ≤ a * b := by rw [← eq1]; exact mul_nonneg hna hnb
    simp only [abs, ha, hb, hab, ↓reduceIte, eq1]

theorem ofQ_approx (a : R) {ε : Q} (hε : 0 < ε) : ∃ q : Q, abs (a - ofQ q) < ofQ ε := by
  refine Quotient.inductionOn a (fun x => ?_)
  obtain ⟨N, hN⟩ := x.cauchy (ε / 2) (Q.half_pos hε)
  refine ⟨x.seq N, ?_⟩
  change abs (mk x - ofQ (x.seq N)) < ofQ ε
  have hle : abs (mk x - ofQ (x.seq N)) ≤ ofQ (ε / 2) := by
    rw [abs_le_iff]
    constructor
    · intro δ hδ
      refine ⟨N, fun n hn => ?_⟩
      change -(ε / 2) ≤ (x.seq n + -x.seq N) + δ
      have h1 := (Q.abs_le_iff.mp (Q.le_of_lt (hN n N hn (Nat.le_refl N)))).1
      have h2 : x.seq n - x.seq N ≤ (x.seq n - x.seq N) + δ := by
        have := Q.add_le_add_left (Q.le_of_lt hδ) (x.seq n - x.seq N); rwa [Q.add_zero] at this
      exact Q.le_trans h1 h2
    · intro δ hδ
      refine ⟨N, fun n hn => ?_⟩
      change x.seq n + -x.seq N ≤ ε / 2 + δ
      have h1 := (Q.abs_le_iff.mp (Q.le_of_lt (hN n N hn (Nat.le_refl N)))).2
      have h2 : ε / 2 ≤ ε / 2 + δ := by
        have := Q.add_le_add_left (Q.le_of_lt hδ) (ε / 2); rwa [Q.add_zero] at this
      exact Q.le_trans h1 h2
  have hlt : ε / 2 < ε := by
    have := Q.add_lt_add_left (Q.half_pos hε) (ε / 2); rwa [Q.add_zero, Q.half_add_half] at this
  exact lt_of_le_of_lt hle (ofQ_lt hlt)

theorem exists_pos_ofQ_lt {ε : R} (hε : 0 < ε) : ∃ q : Q, 0 < q ∧ ofQ q < ε := by
  refine Quotient.inductionOn ε (fun x hx => ?_) hε
  have hx' : (0 : R) < mk x := hx
  have hnot : ¬ CSeq.le x (CSeq.const 0) := lt_iff_not_le.mp hx'
  obtain ⟨δ, hδ, N, hN⟩ := cseq_not_le_iff.mp hnot
  refine ⟨δ / 2, Q.half_pos hδ, ?_⟩
  change ofQ (δ / 2) < mk x
  rw [lt_iff_not_le]
  intro hle
  obtain ⟨M, hM⟩ := hle ((δ / 2) / 2) (Q.half_pos (Q.half_pos hδ))
  let k := max N M
  have h1 := hN k (Nat.le_max_left _ _)
  change (0 : Q) + δ ≤ x.seq k at h1
  rw [Q.zero_add] at h1
  have h2 := hM k (Nat.le_max_right _ _)
  change x.seq k ≤ δ / 2 + (δ / 2) / 2 at h2
  have h3 : δ ≤ δ / 2 + (δ / 2) / 2 := Q.le_trans h1 h2
  have hlt : δ / 2 + (δ / 2) / 2 < δ := by
    have t1 : (δ / 2) / 2 < δ / 2 := by
      have := Q.add_lt_add_left (Q.half_pos (Q.half_pos hδ)) ((δ / 2) / 2)
      rwa [Q.add_zero, Q.half_add_half] at this
    have t2 := Q.add_lt_add_left t1 (δ / 2)
    rwa [Q.half_add_half] at t2
  exact (Q.lt_iff_not_le.mp hlt) h3

theorem half_pos {ε : R} (hε : 0 < ε) : 0 < ε / 2 := by
  have h2 : (0 : R) < 2 := ofQ_lt ⟨by change (0 : Int) * 1 ≤ 2 * 1; omega, by
    intro h; have := Quotient.exact h; change (0 : Int) * 1 = 2 * 1 at this; omega⟩
  exact mul_pos hε (inv_pos h2)

theorem half_add_half (ε : R) : ε / 2 + ε / 2 = ε := by
  have h2ne : (2 : R) ≠ 0 := by
    intro h
    have h02 : (0 : R) < 2 := ofQ_lt ⟨by change (0 : Int) * 1 ≤ 2 * 1; omega, by
      intro h'; have := Quotient.exact h'; change (0 : Int) * 1 = 2 * 1 at this; omega⟩
    exact h02.2 h.symm
  have h11 : (1 : R) + 1 = 2 := by
    change ofQ 1 + ofQ 1 = ofQ 2
    rw [← ofQ_add]
    exact congrArg ofQ (Quotient.sound (by change (1 * 1 + 1 * 1 : Int) * 1 = 2 * 1; omega))
  change ε * inv 2 + ε * inv 2 = ε
  calc ε * inv 2 + ε * inv 2 = (1 * ε + 1 * ε) * inv 2 := by rw [one_mul, add_mul]
    _ = ((1 + 1) * ε) * inv 2 := by rw [← add_mul]
    _ = (2 * ε) * inv 2 := by rw [h11]
    _ = ε * (2 * inv 2) := by rw [mul_comm 2 ε, mul_assoc]
    _ = ε * 1 := by rw [mul_inv_cancel h2ne]
    _ = ε := mul_one ε

-- Cauchy completeness of R
def IsCauchy (f : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (f m - f n) < ε

def Tendsto (f : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (f n - L) < ε

theorem cauchy_complete {f : Nat → R} (hf : IsCauchy f) : ∃ L : R, Tendsto f L := by
  -- For each n, choose q n : Q with |f n - ofQ (q n)| < ofQ (invNat n)
  have hq : ∀ n : Nat, ∃ q : Q, abs (f n - ofQ q) < ofQ (Q.invNat n) :=
    fun n => ofQ_approx (f n) (Q.invNat_pos n)
  let q : Nat → Q := fun n => Classical.choose (hq n)
  have hq_spec : ∀ n : Nat, abs (f n - ofQ (q n)) < ofQ (Q.invNat n) :=
    fun n => Classical.choose_spec (hq n)
  have hqc : IsCauchyQ q := by
    intro ε hε
    have hε3 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨N1, hN1⟩ := hf (ofQ (ε / 2)) (ofQ_lt (Q.half_pos hε))
    obtain ⟨N2, hN2⟩ := Q.archimedean_invNat hε3
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
    have hR : abs (ofQ (q m) - ofQ (q n)) < ofQ ε := by
      have t1 : abs (ofQ (q m) - ofQ (q n)) ≤ abs (ofQ (q m) - f m) + abs (f m - ofQ (q n)) :=
        abs_sub_le _ _ _
      have t2 : abs (f m - ofQ (q n)) ≤ abs (f m - f n) + abs (f n - ofQ (q n)) :=
        abs_sub_le _ _ _
      have s1 : abs (ofQ (q m) - f m) < ofQ ((ε / 2) / 2) := by
        rw [abs_sub_comm]
        exact lt_trans (hq_spec m) (ofQ_lt (Q.lt_of_le_of_lt (Q.invNat_anti hm2) hN2))
      have s2 : abs (f m - f n) < ofQ (ε / 2) := hN1 m n hm1 hn1
      have s3 : abs (f n - ofQ (q n)) < ofQ ((ε / 2) / 2) :=
        lt_trans (hq_spec n) (ofQ_lt (Q.lt_of_le_of_lt (Q.invNat_anti hn2) hN2))
      have s4 : abs (ofQ (q m) - f m) + (abs (f m - f n) + abs (f n - ofQ (q n))) <
                ofQ ((ε / 2) / 2) + (ofQ (ε / 2) + ofQ ((ε / 2) / 2)) :=
        add_lt_add s1 (add_lt_add s2 s3)
      have heq : ofQ ((ε / 2) / 2) + (ofQ (ε / 2) + ofQ ((ε / 2) / 2)) = ofQ ε := by
        rw [← ofQ_add, ← ofQ_add, Q.add_comm (ε / 2) ((ε / 2) / 2), ← Q.add_assoc,
            Q.half_add_half, Q.half_add_half]
      rw [heq] at s4
      exact lt_of_le_of_lt (le_trans t1 (add_le_add_left t2 _)) s4
    -- Extract Q.abs (q m - q n) < ε from R.abs (ofQ (q m - q n)) < ofQ ε
    rw [← ofQ_sub] at hR
    rw [Q.lt_iff_not_le]
    intro hle
    have hleR : ofQ ε ≤ abs (ofQ (q m - q n)) := by
      have hqabs : Q.abs (q m - q n) = q m - q n ∨ Q.abs (q m - q n) = -(q m - q n) := by
        unfold Q.abs; split
        · exact Or.inl rfl
        · exact Or.inr rfl
      cases hqabs with
      | inl he => rw [he] at hle; exact le_trans (ofQ_le hle) (le_abs_self _)
      | inr he => rw [he] at hle; have := ofQ_le hle; rw [ofQ_neg] at this; exact le_trans this (neg_le_abs_self _)
    exact (lt_iff_not_le.mp hR) hleR
  let L : R := Quotient.mk' ⟨q, hqc⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδlt⟩ := exists_pos_ofQ_lt hε
  obtain ⟨N1, hN1⟩ := Q.archimedean_invNat (Q.half_pos hδ)
  obtain ⟨N2, hN2⟩ := hqc ((δ / 2) / 2) (Q.half_pos (Q.half_pos hδ))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
  have s1 : abs (f n - ofQ (q n)) < ofQ (δ / 2) :=
    lt_trans (hq_spec n) (ofQ_lt (Q.lt_of_le_of_lt (Q.invNat_anti hn1) hN1))
  have s2 : abs (ofQ (q n) - L) ≤ ofQ ((δ / 2) / 2) := by
    rw [abs_le_iff]
    constructor
    · intro γ hγ
      refine ⟨max N1 N2, fun m hm => ?_⟩
      change -((δ / 2) / 2) ≤ (q n + -q m) + γ
      have hm2 := Nat.le_trans (Nat.le_max_right _ _) hm
      have h1 := (Q.abs_le_iff.mp (Q.le_of_lt (hN2 n m hn2 hm2))).1
      have h2 : q n - q m ≤ (q n - q m) + γ := by
        have := Q.add_le_add_left (Q.le_of_lt hγ) (q n - q m); rwa [Q.add_zero] at this
      exact Q.le_trans h1 h2
    · intro γ hγ
      refine ⟨max N1 N2, fun m hm => ?_⟩
      change q n + -q m ≤ (δ / 2) / 2 + γ
      have hm2 := Nat.le_trans (Nat.le_max_right _ _) hm
      have h1 := (Q.abs_le_iff.mp (Q.le_of_lt (hN2 n m hn2 hm2))).2
      have h2 : (δ / 2) / 2 ≤ (δ / 2) / 2 + γ := by
        have := Q.add_le_add_left (Q.le_of_lt hγ) ((δ / 2) / 2); rwa [Q.add_zero] at this
      exact Q.le_trans h1 h2
  have s2' : abs (ofQ (q n) - L) < ofQ (δ / 2) := by
    have hlt : (δ / 2) / 2 < δ / 2 := by
      have := Q.add_lt_add_left (Q.half_pos (Q.half_pos hδ)) ((δ / 2) / 2)
      rwa [Q.add_zero, Q.half_add_half] at this
    exact lt_of_le_of_lt s2 (ofQ_lt hlt)
  have s3 := lt_of_le_of_lt (abs_sub_le (f n) (ofQ (q n)) L) (add_lt_add s1 s2')
  rw [← ofQ_add, Q.half_add_half] at s3
  exact lt_trans s3 hδlt

-- Natural powers on R
def pow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow R Nat R := ⟨pow⟩

theorem pow_zero (a : R) : a ^ (0 : Nat) = 1 := rfl
theorem pow_succ (a : R) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

theorem pow_add (a : R) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_nonneg {a : R} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => exact le_of_lt (ofQ_lt ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩)
  | succ n ih => exact mul_nonneg ih ha

theorem pow_pos {a : R} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => exact ofQ_lt ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩
  | succ n ih => exact mul_pos ih ha

theorem pow_le_pow {a b : R} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    have hb : 0 ≤ b := le_trans ha h
    exact le_trans (mul_le_mul_of_nonneg_right ih ha) (mul_le_mul_of_nonneg_left h (pow_nonneg hb n))

theorem mul_pow (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [mul_assoc (a ^ n) (b ^ n) (a * b), ← mul_assoc (b ^ n) a b,
        mul_comm (b ^ n) a, mul_assoc a (b ^ n) b, ← mul_assoc (a ^ n) a]

theorem archimedean_pow2 {ε : R} (hε : 0 < ε) : ∃ n : Nat, (1 : R) / ((2 : R) ^ n) < ε := by
  obtain ⟨q, hq, hqlt⟩ := exists_pos_ofQ_lt hε
  obtain ⟨m, hm⟩ := Q.archimedean_invNat hq
  -- 2^m ≥ m + 1 for all m : Nat
  have h2m : ∀ k : Nat, k + 1 ≤ 2 ^ k := by
    intro k; induction k with
    | zero => omega
    | succ k ih =>
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
  have hpow : ∀ k : Nat, (2 : R) ^ k = ofQ (Q.ofNat (2 ^ k)) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, ih, Nat.pow_succ, Q.ofNat_mul, ofQ_mul]; rfl
  refine ⟨m, ?_⟩
  have hle : (1 : R) / ((2 : R) ^ m) ≤ ofQ (Q.invNat m) := by
    rw [hpow m]
    have hm_pos : 0 < 2 ^ m := by have := h2m m; omega
    have h2pos : (0 : R) < ofQ (Q.ofNat (2 ^ m)) := ofQ_lt ⟨by change (0 : Int) * 1 ≤ ((2 ^ m : Nat) : Int) * 1; omega, by
      intro h; have := Quotient.exact h; change (0 : Int) * 1 = ((2 ^ m : Nat) : Int) * 1 at this
      omega⟩
    have hm1 : (1 : R) ≤ ofQ (Q.invNat m) * ofQ (Q.ofNat (2 ^ m)) := by
      rw [← ofQ_mul]
      apply ofQ_le
      change (1 : Int) * ((m + 1) * 1 : Nat) ≤ (1 * ((2 ^ m : Nat) : Int)) * 1
      have := h2m m; omega
    have h2 := mul_le_mul_of_nonneg_right hm1 (le_of_lt (inv_pos h2pos))
    rw [mul_assoc, mul_inv_cancel h2pos.2.symm, mul_one] at h2
    exact h2
  exact lt_of_le_of_lt hle (lt_trans (ofQ_lt hm) hqlt)

-- Intermediate Value Theorem (Bisection) on R
theorem ivt {f : R → R} {a b : R} (hab : a ≤ b)
    (hcont : ∀ x, a ≤ x → x ≤ b → ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ y, abs (y - x) < δ → abs (f y - f x) < ε)
    (ha : 0 ≤ f a) (hb : f b ≤ 0) :
    ∃ c : R, a ≤ c ∧ c ≤ b ∧ f c = 0 := by
  -- Bisection sequence of intervals [l n, r n] with f(l n) ≥ 0 and f(r n) ≤ 0
  let step : R × R → R × R := fun p =>
    open Classical in
    let mid := (p.1 + p.2) / 2
    if 0 ≤ f mid then (mid, p.2) else (p.1, mid)
  let seq : Nat → R × R := fun n => Nat.rec (a, b) (fun _ p => step p) n
  have h2pos : (0 : R) < 2 := ofQ_lt ⟨by change (0 : Int) * 1 ≤ 2 * 1; omega, by
    intro h; have := Quotient.exact h; change (0 : Int) * 1 = 2 * 1 at this; omega⟩
  have hinv : ∀ n : Nat, a ≤ (seq n).1 ∧ (seq n).1 ≤ (seq n).2 ∧ (seq n).2 ≤ b ∧
      0 ≤ f (seq n).1 ∧ f (seq n).2 ≤ 0 ∧ (seq n).2 - (seq n).1 = (b - a) / ((2 : R) ^ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨le_refl a, hab, le_refl b, ha, hb, ?_⟩
      change b - a = (b - a) * inv 1
      have h1 : inv (1 : R) = 1 := by
        have := mul_inv_cancel zero_ne_one.symm; rwa [one_mul] at this
      rw [h1, mul_one]
    | succ n ih =>
      obtain ⟨hl_a, hlr, hr_b, hfl, hfr, hlen⟩ := ih
      change a ≤ (step (seq n)).1 ∧ (step (seq n)).1 ≤ (step (seq n)).2 ∧ (step (seq n)).2 ≤ b ∧
             0 ≤ f (step (seq n)).1 ∧ f (step (seq n)).2 ≤ 0 ∧
             (step (seq n)).2 - (step (seq n)).1 = (b - a) / ((2 : R) ^ (n + 1))
      let l := (seq n).1
      let r := (seq n).2
      let m := (l + r) / 2
      have hlm : l ≤ m := by
        have s1 : l + l ≤ l + r := add_le_add_left hlr l
        have s2 := mul_le_mul_of_nonneg_right s1 (le_of_lt (inv_pos h2pos))
        change (l + l) / 2 ≤ m at s2
        have e1 : (l + l) / 2 = l := by
          change (l + l) * inv 2 = l
          rw [add_mul]; exact half_add_half l
        rwa [e1] at s2
      have hmr : m ≤ r := by
        have s1 : l + r ≤ r + r := by rw [add_comm l r, add_comm r r]; exact add_le_add_left hlr r
        have s2 := mul_le_mul_of_nonneg_right s1 (le_of_lt (inv_pos h2pos))
        change m ≤ (r + r) / 2 at s2
        have e1 : (r + r) / 2 = r := by
          change (r + r) * inv 2 = r
          rw [add_mul]; exact half_add_half r
        rwa [e1] at s2
      have hhalf_eq : (r - l) / 2 = (b - a) / ((2 : R) ^ (n + 1)) := by
        rw [hlen, pow_succ]
        change ((b - a) * inv ((2 : R) ^ n)) * inv 2 = (b - a) * inv ((2 : R) ^ n * 2)
        have hinv_mul : inv ((2 : R) ^ n) * inv 2 = inv ((2 : R) ^ n * 2) := by
          have hp : (2 : R) ^ n * 2 ≠ 0 := (mul_pos (pow_pos h2pos n) h2pos).2.symm
          have h1 : ((2 : R) ^ n * 2) * (inv ((2 : R) ^ n) * inv 2) = 1 := by
            rw [mul_assoc ((2 : R) ^ n) 2, ← mul_assoc 2 (inv ((2 : R) ^ n)) (inv 2),
                mul_comm 2 (inv ((2 : R) ^ n)), mul_assoc (inv ((2 : R) ^ n)) 2 (inv 2),
                mul_inv_cancel h2pos.2.symm, mul_one, mul_inv_cancel (pow_pos h2pos n).2.symm]
          have h2 := congrArg (fun x => inv ((2 : R) ^ n * 2) * x) h1
          rw [← mul_assoc, mul_comm (inv ((2 : R) ^ n * 2)), mul_inv_cancel hp, one_mul, mul_one] at h2
          exact h2
        rw [mul_assoc, hinv_mul]
      have hrm : r - m = (r - l) / 2 := by
        have hsum : (r - m) + (r - m) = r - l := by
          have e1 : r - m + (r - m) = (r + r) - (m + m) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc, ← add_assoc (-m) r (-m),
                add_comm (-m) r, add_assoc r (-m) (-m), ← add_assoc]
          rw [e1]
          have hm2 : m + m = l + r := half_add_half (l + r)
          rw [hm2, sub_eq_add_neg, neg_add, add_assoc r r (-l + -r),
              add_comm (-l) (-r), ← add_assoc r (-r) (-l), add_neg_cancel, zero_add, sub_eq_add_neg]
        have h1 := congrArg (fun x => x / 2) hsum
        have h2 : ((r - m) + (r - m)) / 2 = r - m := by
          change ((r - m) + (r - m)) * inv 2 = r - m
          rw [add_mul]; exact half_add_half (r - m)
        rwa [h2] at h1
      have hml : m - l = (r - l) / 2 := by
        have hsum : (m - l) + (m - l) = r - l := by
          have e1 : m - l + (m - l) = (m + m) - (l + l) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc, ← add_assoc (-l) m (-l),
                add_comm (-l) m, add_assoc m (-l) (-l), ← add_assoc]
          rw [e1]
          have hm2 : m + m = l + r := half_add_half (l + r)
          rw [hm2, sub_eq_add_neg, neg_add, add_comm l r, add_assoc r l (-l + -l),
              ← add_assoc l (-l) (-l), add_neg_cancel, zero_add, sub_eq_add_neg]
        have h1 := congrArg (fun x => x / 2) hsum
        have h2 : ((m - l) + (m - l)) / 2 = m - l := by
          change ((m - l) + (m - l)) * inv 2 = m - l
          rw [add_mul]; exact half_add_half (m - l)
        rwa [h2] at h1
      unfold step
      dsimp only
      split
      · rename_i hfm
        exact ⟨le_trans hl_a hlm, hmr, hr_b, hfm, hfr, by rw [hrm, hhalf_eq]⟩
      · rename_i hfm
        exact ⟨hl_a, hlm, le_trans hmr hr_b, hfl, le_of_lt (lt_iff_not_le.mpr hfm), by rw [hml, hhalf_eq]⟩
  -- Monotonicity of endpoints
  have hmono : ∀ m n : Nat, m ≤ n → (seq m).1 ≤ (seq n).1 ∧ (seq n).2 ≤ (seq m).2 := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨le_refl _, le_refl _⟩
    | step h ih =>
      rename_i k
      obtain ⟨_, hlr, _, _, _, _⟩ := hinv k
      have hlm : (seq k).1 ≤ ((seq k).1 + (seq k).2) / 2 := by
        have s1 : (seq k).1 + (seq k).1 ≤ (seq k).1 + (seq k).2 := add_le_add_left hlr _
        have s2 := mul_le_mul_of_nonneg_right s1 (le_of_lt (inv_pos h2pos))
        have e1 : ((seq k).1 + (seq k).1) * inv 2 = (seq k).1 := by
          rw [add_mul]; exact half_add_half (seq k).1
        rwa [e1] at s2
      have hmr : ((seq k).1 + (seq k).2) / 2 ≤ (seq k).2 := by
        have s1 : (seq k).1 + (seq k).2 ≤ (seq k).2 + (seq k).2 := by
          rw [add_comm (seq k).1 (seq k).2]; exact add_le_add_left hlr (seq k).2
        have s2 := mul_le_mul_of_nonneg_right s1 (le_of_lt (inv_pos h2pos))
        have e1 : ((seq k).2 + (seq k).2) * inv 2 = (seq k).2 := by
          rw [add_mul]; exact half_add_half (seq k).2
        rwa [e1] at s2
      change (seq m).1 ≤ (step (seq k)).1 ∧ (step (seq k)).2 ≤ (seq m).2
      unfold step; dsimp only; split
      · exact ⟨le_trans ih.1 hlm, ih.2⟩
      · exact ⟨ih.1, le_trans hmr ih.2⟩
  -- Left endpoints form a Cauchy sequence
  have hcauchy : IsCauchy (fun n => (seq n).1) := by
    intro ε hε
    have hba : 0 ≤ b - a := by
      have := add_le_add_left hab (-a); rw [add_comm (-a) a, add_neg_cancel, add_comm (-a) b] at this; exact this
    have hba1 : 0 < (b - a) + 1 := by
      have h01 : (0 : R) < 1 := ofQ_lt ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩
      have := add_lt_add_left h01 (b - a); rw [add_zero] at this; exact lt_of_le_of_lt hba this
    obtain ⟨N, hN⟩ := archimedean_pow2 (mul_pos hε (inv_pos hba1))
    refine ⟨N, fun m n hm hn => ?_⟩
    have hbound : ∀ k, N ≤ k → abs ((seq k).1 - (seq N).1) ≤ (b - a) / ((2 : R) ^ N) := by
      intro k hk
      have h1 : (seq N).1 ≤ (seq k).1 := (hmono N k hk).1
      have h2 : (seq k).1 ≤ (seq N).2 := le_trans (hinv k).2.1 (hmono N k hk).2
      have hnn : 0 ≤ (seq k).1 - (seq N).1 := by
        have := add_le_add_left h1 (-(seq N).1)
        rw [add_comm (-(seq N).1), add_neg_cancel, add_comm (-(seq N).1)] at this; exact this
      rw [abs_of_nonneg hnn, ← (hinv N).2.2.2.2.2]
      have := add_le_add_left h2 (-(seq N).1)
      rwa [add_comm (-(seq N).1), add_comm (-(seq N).1)] at this
    -- Better: directly bound |seq m .1 - seq n .1| ≤ (b - a) / 2^N < ε
    have hdiff : abs ((seq m).1 - (seq n).1) ≤ (b - a) / ((2 : R) ^ N) := by
      have hm1 := (hmono N m hm).1
      have hm2 := le_trans (hinv m).2.1 (hmono N m hm).2
      have hn1 := (hmono N n hn).1
      have hn2 := le_trans (hinv n).2.1 (hmono N n hn).2
      rw [← (hinv N).2.2.2.2.2, abs_le_iff]
      constructor
      · -- -((seq N).2 - (seq N).1) ≤ (seq m).1 - (seq n).1
        have s1 : (seq n).1 - (seq m).1 ≤ (seq N).2 - (seq N).1 :=
          add_le_add hn2 (neg_le_neg hm1)
        have s2 := neg_le_neg s1
        have e1 : -((seq n).1 - (seq m).1) = (seq m).1 - (seq n).1 := by
          rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]
        rwa [e1] at s2
      · exact add_le_add hm2 (neg_le_neg hn1)
    have hlt : (b - a) / ((2 : R) ^ N) < ε := by
      have hba_lt : b - a < (b - a) + 1 := by
        have h01 : (0 : R) < 1 := ofQ_lt ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩
        have := add_lt_add_left h01 (b - a); rwa [add_zero] at this
      have s1 : (b - a) / ((2 : R) ^ N) < ((b - a) + 1) * ((1 : R) / ((2 : R) ^ N)) := by
        change (b - a) * inv ((2 : R) ^ N) < ((b - a) + 1) * (1 * inv ((2 : R) ^ N))
        rw [one_mul]
        exact mul_lt_mul_of_pos_right hba_lt (inv_pos (pow_pos h2pos N))
      have s2 : ((b - a) + 1) * ((1 : R) / ((2 : R) ^ N)) < ((b - a) + 1) * (ε * inv ((b - a) + 1)) :=
        mul_lt_mul_of_pos_left hN hba1
      have e1 : ((b - a) + 1) * (ε * inv ((b - a) + 1)) = ε := by
        rw [mul_comm ε, ← mul_assoc, mul_inv_cancel hba1.2.symm, one_mul]
      rw [e1] at s2
      exact lt_trans s1 s2
    exact lt_of_le_of_lt hdiff hlt
  obtain ⟨c, hc⟩ := cauchy_complete hcauchy
  have hca : a ≤ c := Classical.byContradiction fun hna => by
    have hlt : c < a := lt_iff_not_le.mpr hna
    have hpos : 0 < a - c := by
      have := add_lt_add_left hlt (-c); rw [add_comm (-c) c, add_neg_cancel, add_comm (-c) a] at this; exact this
    obtain ⟨N, hN⟩ := hc (a - c) hpos
    have h2 : a - c ≤ (seq N).1 - c := by
      have := add_le_add_left (hinv N).1 (-c); rwa [add_comm (-c) a, add_comm (-c) (seq N).1] at this
    have h3 := (abs_le_iff.mp (le_of_lt (hN N (Nat.le_refl N)))).2
    have hne : (seq N).1 - c ≠ a - c := fun heq => by
      have hnn : 0 ≤ (seq N).1 - c := le_trans (le_of_lt hpos) h2
      have habs : abs ((seq N).1 - c) = a - c := by rw [abs_of_nonneg hnn, heq]
      exact (lt_iff_not_le.mp (hN N (Nat.le_refl N))) (by rw [habs]; exact le_refl _)
    exact hne (le_antisymm h3 h2)
  have hcb : c ≤ b := Classical.byContradiction fun hnb => by
    have hlt : b < c := lt_iff_not_le.mpr hnb
    have hpos : 0 < c - b := by
      have := add_lt_add_left hlt (-b); rw [add_comm (-b) b, add_neg_cancel, add_comm (-b) c] at this; exact this
    obtain ⟨N, hN⟩ := hc (c - b) hpos
    have hlb : (seq N).1 ≤ b := le_trans (hinv N).2.1 (hinv N).2.2.1
    have h2 : c - b ≤ c - (seq N).1 := add_le_add_left (neg_le_neg hlb) c
    have hnn : 0 ≤ c - (seq N).1 := le_trans (le_of_lt hpos) h2
    have habs : abs ((seq N).1 - c) = c - (seq N).1 := by rw [abs_sub_comm, abs_of_nonneg hnn]
    exact (lt_iff_not_le.mp (hN N (Nat.le_refl N))) (by rw [habs]; exact h2)
  -- Also (seq n).2 → c
  have hcr : Tendsto (fun n => (seq n).2) c := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := hc (ε / 2) (half_pos hε)
    have hba : 0 ≤ b - a := by
      have := add_le_add_left hab (-a); rw [add_comm (-a) a, add_neg_cancel, add_comm (-a) b] at this; exact this
    have hba1 : 0 < (b - a) + 1 := by
      have h01 : (0 : R) < 1 := ofQ_lt ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩
      have := add_lt_add_left h01 (b - a); rw [add_zero] at this; exact lt_of_le_of_lt hba this
    obtain ⟨N2, hN2⟩ := archimedean_pow2 (mul_pos (half_pos hε) (inv_pos hba1))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
    have s1 := abs_sub_le (seq n).2 (seq n).1 c
    have s2 : abs ((seq n).2 - (seq n).1) < ε / 2 := by
      have hnn : 0 ≤ (seq n).2 - (seq n).1 := by
        have := add_le_add_left (hinv n).2.1 (-(seq n).1)
        rw [add_comm (-(seq n).1), add_neg_cancel, add_comm (-(seq n).1)] at this; exact this
      rw [abs_of_nonneg hnn, (hinv n).2.2.2.2.2]
      have hpow_le : (2 : R) ^ N2 ≤ (2 : R) ^ n := by
        have hd : n = N2 + (n - N2) := by omega
        rw [hd, pow_add]
        have h1le : (1 : R) ≤ (2 : R) ^ (n - N2) := by
          have h12 : (1 : R) ≤ 2 := ofQ_le (by change (1 : Int) * 1 ≤ 2 * 1; omega)
          have h01 : (0 : R) ≤ 1 := le_of_lt (ofQ_lt ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩)
          have h := pow_le_pow h01 h12 (n - N2)
          have h1p : (1 : R) ^ (n - N2) = 1 := by
            induction (n - N2) with
            | zero => rfl
            | succ k ih => rw [pow_succ, ih, mul_one]
          rwa [h1p] at h
        have := mul_le_mul_of_nonneg_left h1le (le_of_lt (pow_pos h2pos N2))
        rwa [mul_one] at this
      have hinv_le : inv ((2 : R) ^ n) ≤ inv ((2 : R) ^ N2) := by
        have hp1 := pow_pos h2pos n
        have hp2 := pow_pos h2pos N2
        have h1 := mul_le_mul_of_nonneg_left hpow_le (le_of_lt (inv_pos hp1))
        rw [mul_comm (inv ((2 : R) ^ n)) ((2 : R) ^ n), mul_inv_cancel hp1.2.symm] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hp2))
        rw [mul_assoc, mul_inv_cancel hp2.2.symm, mul_one, one_mul] at h2
        exact h2
      have hba_lt : b - a < (b - a) + 1 := by
        have h01 : (0 : R) < 1 := ofQ_lt ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩
        have := add_lt_add_left h01 (b - a); rwa [add_zero] at this
      have p1 : (b - a) * inv ((2 : R) ^ n) ≤ (b - a) * inv ((2 : R) ^ N2) :=
        mul_le_mul_of_nonneg_left hinv_le hba
      have p2 : (b - a) * inv ((2 : R) ^ N2) < ((b - a) + 1) * (1 * inv ((2 : R) ^ N2)) := by
        rw [one_mul]; exact mul_lt_mul_of_pos_right hba_lt (inv_pos (pow_pos h2pos N2))
      have p3 : ((b - a) + 1) * ((1 : R) / ((2 : R) ^ N2)) < ((b - a) + 1) * ((ε / 2) * inv ((b - a) + 1)) :=
        mul_lt_mul_of_pos_left hN2 hba1
      have e1 : ((b - a) + 1) * ((ε / 2) * inv ((b - a) + 1)) = ε / 2 := by
        rw [mul_comm (ε / 2), ← mul_assoc, mul_inv_cancel hba1.2.symm, one_mul]
      rw [e1] at p3
      exact lt_of_le_of_lt p1 (lt_trans p2 p3)
    have s3 := add_lt_add s2 (hN1 n hn1)
    rw [half_add_half] at s3
    exact lt_of_le_of_lt s1 s3
  -- Finally f c = 0 by continuity at c
  refine ⟨c, hca, hcb, ?_⟩
  apply le_antisymm
  · exact Classical.byContradiction fun hn => by
      have hpos : 0 < f c := lt_iff_not_le.mpr hn
      obtain ⟨δ, hδ, hδspec⟩ := hcont c hca hcb (f c) hpos
      obtain ⟨N, hN⟩ := hcr δ hδ
      have hfc := hδspec (seq N).2 (hN N (Nat.le_refl N))
      have hfr : f (seq N).2 ≤ 0 := (hinv N).2.2.2.2.1
      have hle : f c ≤ f c - f (seq N).2 := by
        have hnf : 0 ≤ -f (seq N).2 := by rw [← neg_zero]; exact neg_le_neg hfr
        have := add_le_add_left hnf (f c); rwa [add_zero] at this
      have habs : abs (f (seq N).2 - f c) = f c - f (seq N).2 := by
        rw [abs_sub_comm, abs_of_nonneg (le_trans (le_of_lt hpos) hle)]
      exact (lt_iff_not_le.mp hfc) (by rw [habs]; exact hle)
  · exact Classical.byContradiction fun hn => by
      have hneg : f c < 0 := lt_iff_not_le.mpr hn
      have hpos : 0 < -f c := by
        have := add_lt_add_left hneg (-f c); rwa [add_comm (-f c) (f c), add_neg_cancel, add_zero] at this
      obtain ⟨δ, hδ, hδspec⟩ := hcont c hca hcb (-f c) hpos
      obtain ⟨N, hN⟩ := hc δ hδ
      have hfc := hδspec (seq N).1 (hN N (Nat.le_refl N))
      have hfl : 0 ≤ f (seq N).1 := (hinv N).2.2.2.1
      have hle : -f c ≤ f (seq N).1 - f c := by
        have := add_le_add_left hfl (-f c); rw [add_zero, add_comm] at this; exact this
      have habs : abs (f (seq N).1 - f c) = f (seq N).1 - f c :=
        abs_of_nonneg (le_trans (le_of_lt hpos) hle)
      exact (lt_iff_not_le.mp hfc) (by rw [habs]; exact hle)

theorem tendsto_unique {f : Nat → R} {L1 L2 : R} (h1 : Tendsto f L1) (h2 : Tendsto f L2) : L1 = L2 := by
  exact Classical.byContradiction fun hne => by
    have hpos : 0 < abs (L1 - L2) := by
      refine ⟨abs_nonneg _, fun h0 => hne ?_⟩
      have hle : abs (L1 - L2) ≤ 0 := h0.symm ▸ le_refl 0
      have ⟨hge, hle'⟩ := abs_le_iff.mp hle
      rw [neg_zero] at hge
      have hd : L1 - L2 = 0 := le_antisymm hle' hge
      have := congrArg (· + L2) hd
      rw [sub_eq_add_neg, add_assoc, add_comm (-L2) L2, add_neg_cancel, add_zero, zero_add] at this
      exact this
    obtain ⟨N1, hN1⟩ := h1 (abs (L1 - L2) / 2) (half_pos hpos)
    obtain ⟨N2, hN2⟩ := h2 (abs (L1 - L2) / 2) (half_pos hpos)
    let k := max N1 N2
    have s1 : abs (L1 - f k) < abs (L1 - L2) / 2 := by rw [abs_sub_comm]; exact hN1 k (Nat.le_max_left _ _)
    have s2 : abs (f k - L2) < abs (L1 - L2) / 2 := hN2 k (Nat.le_max_right _ _)
    have s3 := lt_of_le_of_lt (abs_sub_le L1 (f k) L2) (add_lt_add s1 s2)
    rw [half_add_half] at s3
    exact s3.2 rfl

theorem tendsto_le_of_le {f : Nat → R} {L c : R} (hf : Tendsto f L) (h : ∃ N, ∀ n, N ≤ n → f n ≤ c) : L ≤ c := by
  exact Classical.byContradiction fun hnot => by
    have hlt : c < L := lt_iff_not_le.mpr hnot
    have hpos : 0 < L - c := by
      have := add_lt_add_left hlt (-c); rw [add_comm (-c) c, add_neg_cancel, add_comm (-c) L] at this; exact this
    obtain ⟨N1, hN1⟩ := hf (L - c) hpos
    obtain ⟨N2, hN2⟩ := h
    let k := max N1 N2
    have h1 := hN1 k (Nat.le_max_left _ _)
    have h2 := hN2 k (Nat.le_max_right _ _)
    have h3 : L - c ≤ L - f k := add_le_add_left (neg_le_neg h2) L
    have habs : abs (f k - L) = L - f k := by
      rw [abs_sub_comm, abs_of_nonneg (le_trans (le_of_lt hpos) h3)]
    exact (lt_iff_not_le.mp h1) (by rw [habs]; exact h3)

theorem tendsto_ge_of_ge {f : Nat → R} {L c : R} (hf : Tendsto f L) (h : ∃ N, ∀ n, N ≤ n → c ≤ f n) : c ≤ L := by
  have hneg : Tendsto (fun n => -f n) (-L) := fun ε hε => by
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun n hn => ?_⟩
    have heq : -f n - (-L) = -(f n - L) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    rw [heq, abs_neg]; exact hN n hn
  obtain ⟨N, hN⟩ := h
  have hle : -L ≤ -c := tendsto_le_of_le hneg ⟨N, fun n hn => neg_le_neg (hN n hn)⟩
  have := neg_le_neg hle
  rwa [neg_neg, neg_neg] at this

theorem tendsto_const (c : R) : Tendsto (fun _ => c) c := fun ε hε =>
  ⟨0, fun _ _ => by rw [sub_self, abs_zero]; exact hε⟩

theorem tendsto_add {f g : Nat → R} {Lf Lg : R} (hf : Tendsto f Lf) (hg : Tendsto g Lg) :
    Tendsto (fun n => f n + g n) (Lf + Lg) := fun ε hε => by
  obtain ⟨N1, hN1⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have heq : (f n + g n) - (Lf + Lg) = (f n - Lf) + (g n - Lg) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc,
        ← add_assoc (g n) (-Lf) (-Lg), add_comm (g n) (-Lf), add_assoc (-Lf) (g n) (-Lg), ← add_assoc]
  rw [heq]
  have s1 := add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                        (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [half_add_half] at s1
  exact lt_of_le_of_lt (abs_add_le _ _) s1

theorem tendsto_neg {f : Nat → R} {L : R} (hf : Tendsto f L) : Tendsto (fun n => -f n) (-L) := fun ε hε => by
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn => ?_⟩
  have heq : -f n - (-L) = -(f n - L) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
  rw [heq, abs_neg]; exact hN n hn

theorem tendsto_mul {f g : Nat → R} {Lf Lg : R} (hf : Tendsto f Lf) (hg : Tendsto g Lg) :
    Tendsto (fun n => f n * g n) (Lf * Lg) := fun ε hε => by
  have h01 : (0 : R) < 1 := ofQ_lt ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩
  have hB1 : 0 < abs Lf + 1 := lt_of_le_of_lt (abs_nonneg Lf) (by have := add_lt_add_left h01 (abs Lf); rwa [add_zero] at this)
  have hB2 : 0 < abs Lg + 1 := lt_of_le_of_lt (abs_nonneg Lg) (by have := add_lt_add_left h01 (abs Lg); rwa [add_zero] at this)
  obtain ⟨N0, hN0⟩ := hg 1 h01
  obtain ⟨N1, hN1⟩ := hf ((ε / 2) * inv (abs Lg + 1)) (mul_pos (half_pos hε) (inv_pos hB2))
  obtain ⟨N2, hN2⟩ := hg ((ε / 2) * inv (abs Lf + 1)) (mul_pos (half_pos hε) (inv_pos hB1))
  refine ⟨max N0 (max N1 N2), fun n hn => ?_⟩
  have hn0 := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn1 := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
  have hn2 := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
  have hgn_bd : abs (g n) ≤ abs Lg + 1 := by
    have heq : g n = (g n - Lg) + Lg := by
      rw [sub_eq_add_neg, add_assoc, add_comm (-Lg) Lg, add_neg_cancel, add_zero]
    have htri : abs (g n) ≤ abs (g n - Lg) + abs Lg := by
      have := abs_add_le (g n - Lg) Lg; rwa [← heq] at this
    have h1 := add_le_add (le_of_lt (hN0 n hn0)) (le_refl (abs Lg))
    rw [add_comm 1 (abs Lg)] at h1
    exact le_trans htri h1
  have heq : f n * g n - Lf * Lg = (f n - Lf) * g n + Lf * (g n - Lg) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg,
        add_assoc, ← add_assoc (-(Lf * g n)) (Lf * g n) (-(Lf * Lg)),
        add_comm (-(Lf * g n)) (Lf * g n), add_neg_cancel, zero_add]
  rw [heq]
  have s1 := abs_add_le ((f n - Lf) * g n) (Lf * (g n - Lg))
  rw [abs_mul, abs_mul] at s1
  have t1 : abs (f n - Lf) * abs (g n) < ε / 2 := by
    have p1 := mul_le_mul_of_nonneg_left hgn_bd (abs_nonneg (f n - Lf))
    have p2 := mul_lt_mul_of_pos_right (hN1 n hn1) hB2
    rw [mul_assoc, mul_comm (inv (abs Lg + 1)), mul_inv_cancel hB2.2.symm, mul_one] at p2
    exact lt_of_le_of_lt p1 p2
  have t2 : abs Lf * abs (g n - Lg) < ε / 2 := by
    have hLf_le : abs Lf ≤ abs Lf + 1 := by
      have := add_le_add_left (le_of_lt h01) (abs Lf); rwa [add_zero] at this
    have p1 := mul_le_mul_of_nonneg_right hLf_le (abs_nonneg (g n - Lg))
    have p2 := mul_lt_mul_of_pos_left (hN2 n hn2) hB1
    rw [mul_comm (ε / 2), ← mul_assoc, mul_inv_cancel hB1.2.symm, one_mul] at p2
    exact lt_of_le_of_lt p1 p2
  have s2 := add_lt_add t1 t2
  rw [half_add_half] at s2
  exact lt_of_le_of_lt s1 s2

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  change ofQ (Q.ofNat (m + n)) = ofQ (Q.ofNat m) + ofQ (Q.ofNat n)
  rw [Q.ofNat_add, ofQ_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  change ofQ (Q.ofNat (m * n)) = ofQ (Q.ofNat m) * ofQ (Q.ofNat n)
  rw [Q.ofNat_mul, ofQ_mul]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n := ofQ_lt ⟨by
  change (0 : Int) * 1 ≤ (n : Int) * 1; omega, by
  intro h; have := Quotient.exact h; change (0 : Int) * 1 = (n : Int) * 1 at this; omega⟩

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n :=
  ofQ_le (Q.ofNat_le_ofNat h)

theorem archimedean_nat (x : R) : ∃ n : Nat, x ≤ ofNat n := by
  have h01 : (0 : Q) < 1 := ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩
  obtain ⟨q, hq⟩ := ofQ_approx x h01
  obtain ⟨n, hn⟩ := Q.archimedean_nat q
  refine ⟨n + 1, ?_⟩
  have h1 : x - ofQ q ≤ 1 := (abs_le_iff.mp (le_of_lt hq)).2
  have h2 := add_le_add_left h1 (ofQ q)
  have e1 : ofQ q + (x - ofQ q) = x := by
    rw [sub_eq_add_neg, add_comm x (-ofQ q), ← add_assoc, add_neg_cancel, zero_add]
  rw [e1] at h2
  have h3 : ofQ q + 1 ≤ ofNat (n + 1) := by
    rw [ofNat_add]
    exact add_le_add (ofQ_le hn) (le_refl 1)
  exact le_trans h2 h3

end R

/-! ## Section 3: Complex Numbers `C`, `cexp`, `cos`, `sin`, and `pi` -/

structure C where
  re : R
  im : R

namespace C

def ofR (x : R) : C := ⟨x, 0⟩
def ofNat (n : Nat) : C := ofR (R.ofNat n)
def I : C := ⟨0, 1⟩

instance : Zero C := ⟨⟨0, 0⟩⟩
instance : One C := ⟨⟨1, 0⟩⟩
instance (n : Nat) : OfNat C n := ⟨ofNat n⟩

def add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : C) : C := ⟨-z.re, -z.im⟩
def mul (z w : C) : C := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : C) : C := ⟨z.re, -z.im⟩
def normSq (z : C) : R := z.re * z.re + z.im * z.im
noncomputable def l1 (z : C) : R := R.abs z.re + R.abs z.im

instance : Add C := ⟨add⟩
instance : Neg C := ⟨neg⟩
instance : Sub C := ⟨fun z w => add z (neg w)⟩
instance : Mul C := ⟨mul⟩

theorem ext {z w : C} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only at hre him; rw [hre, him]

-- Helper ring lemma for R expressions (to keep C ring proofs short)
private theorem R_sub_add_cancel (a b : R) : a - b + b = a := by
  rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-b) b, R.add_neg_cancel, R.add_zero]

theorem add_comm (z w : C) : z + w = w + z :=
  ext (R.add_comm _ _) (R.add_comm _ _)

theorem add_assoc (a b c : C) : a + b + c = a + (b + c) :=
  ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)

theorem zero_add (z : C) : (0 : C) + z = z :=
  ext (R.zero_add _) (R.zero_add _)

theorem add_zero (z : C) : z + (0 : C) = z :=
  ext (R.add_zero _) (R.add_zero _)

theorem add_neg_cancel (z : C) : z + (-z) = 0 :=
  ext (R.add_neg_cancel _) (R.add_neg_cancel _)

theorem sub_eq_add_neg (z w : C) : z - w = z + (-w) := rfl

theorem sub_self (z : C) : z - z = 0 := add_neg_cancel z

theorem mul_comm (z w : C) : z * w = w * z :=
  ext (by change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; rw [R.mul_comm z.re, R.mul_comm z.im])
      (by change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; rw [R.mul_comm z.re, R.mul_comm z.im, R.add_comm])

theorem mul_assoc (a b c : C) : a * b * c = a * (b * c) := by
  apply ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    simp only [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.neg_mul, R.mul_neg, R.neg_add, R.mul_assoc]
    rw [R.add_assoc (a.re * (b.re * c.re)), R.add_assoc (a.re * (b.re * c.re)),
        R.add_comm (-(a.im * (b.im * c.re))), R.add_assoc]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    simp only [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.neg_mul, R.mul_neg, R.mul_assoc]
    rw [R.add_assoc (a.re * (b.re * c.im)), R.add_assoc (a.re * (b.re * c.im)),
        ← R.add_assoc (-(a.im * (b.im * c.im))) (a.re * (b.im * c.re)) (a.im * (b.re * c.re)),
        R.add_comm (-(a.im * (b.im * c.im))) (a.re * (b.im * c.re)),
        R.add_assoc (a.re * (b.im * c.re)),
        R.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re)),
        ← R.add_assoc (a.re * (b.re * c.im))]

theorem one_mul (z : C) : (1 : C) * z = z :=
  ext (by change 1 * z.re - 0 * z.im = z.re; rw [R.one_mul, R.zero_mul, R.sub_eq_add_neg, R.neg_zero, R.add_zero])
      (by change 1 * z.im + 0 * z.re = z.im; rw [R.one_mul, R.zero_mul, R.add_zero])

theorem mul_one (z : C) : z * (1 : C) = z := by rw [mul_comm, one_mul]

theorem mul_zero (z : C) : z * 0 = 0 :=
  ext (by change z.re * 0 - z.im * 0 = 0; rw [R.mul_zero, R.mul_zero, R.sub_self])
      (by change z.re * 0 + z.im * 0 = 0; rw [R.mul_zero, R.mul_zero, R.add_zero])

theorem zero_mul (z : C) : 0 * z = 0 := by rw [mul_comm, mul_zero]

theorem mul_add (a b c : C) : a * (b + c) = a * b + a * c := by
  apply ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
           (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    simp only [R.sub_eq_add_neg, R.mul_add, R.neg_add]
    rw [R.add_assoc (a.re * b.re), ← R.add_assoc (a.re * c.re) (-(a.im * b.im)) (-(a.im * c.im)),
        R.add_comm (a.re * c.re) (-(a.im * b.im)), R.add_assoc (-(a.im * b.im)), ← R.add_assoc]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
           (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    simp only [R.mul_add]
    rw [R.add_assoc (a.re * b.im), ← R.add_assoc (a.re * c.im) (a.im * b.re) (a.im * c.re),
        R.add_comm (a.re * c.im) (a.im * b.re), R.add_assoc (a.im * b.re), ← R.add_assoc]

theorem add_mul (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_neg (a b : C) : a * (-b) = -(a * b) := by
  apply ext
  · change a.re * (-b.re) - a.im * (-b.im) = -(a.re * b.re - a.im * b.im)
    simp only [R.sub_eq_add_neg, R.mul_neg, R.neg_add, R.neg_neg]
  · change a.re * (-b.im) + a.im * (-b.re) = -(a.re * b.im + a.im * b.re)
    simp only [R.mul_neg, R.neg_add]

theorem neg_mul (a b : C) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]

theorem neg_add (a b : C) : -(a + b) = -a + -b := ext (R.neg_add _ _) (R.neg_add _ _)

theorem neg_neg (a : C) : -(-a) = a := ext (R.neg_neg _) (R.neg_neg _)

theorem conj_add (z w : C) : conj (z + w) = conj z + conj w :=
  ext rfl (R.neg_add _ _)

theorem conj_mul (z w : C) : conj (z * w) = conj z * conj w := by
  apply ext
  · change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [R.neg_mul, R.mul_neg, R.neg_neg]
  · change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [R.neg_add, R.mul_neg, R.neg_mul]

theorem mul_conj (z : C) : z * conj z = ofR (normSq z) := by
  apply ext
  · change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im
    rw [R.sub_eq_add_neg, R.mul_neg, R.neg_neg]
  · change z.re * (-z.im) + z.im * z.re = 0
    rw [R.mul_neg, R.mul_comm z.im z.re, R.add_comm, R.add_neg_cancel]

theorem ofR_add (x y : R) : ofR (x + y) = ofR x + ofR y :=
  ext rfl (R.add_zero 0).symm

theorem ofR_mul (x y : R) : ofR (x * y) = ofR x * ofR y :=
  ext (by change x * y = x * y - 0 * 0; rw [R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero])
      (by change 0 = x * 0 + 0 * y; rw [R.mul_zero, R.zero_mul, R.add_zero])

theorem normSq_nonneg (z : C) : 0 ≤ normSq z := by
  have hsq : ∀ x : R, 0 ≤ x * x := fun x => by
    cases R.le_total 0 x with
    | inl h => exact R.mul_nonneg h h
    | inr h =>
      have hnx : 0 ≤ -x := by rw [← R.neg_zero]; exact R.neg_le_neg h
      have := R.mul_nonneg hnx hnx
      rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
  have := R.add_le_add (hsq z.re) (hsq z.im)
  rwa [R.add_zero] at this

theorem normSq_eq_zero {z : C} : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hsq : ∀ x : R, 0 ≤ x * x := fun x => by
      cases R.le_total 0 x with
      | inl hx => exact R.mul_nonneg hx hx
      | inr hx =>
        have hnx : 0 ≤ -x := by rw [← R.neg_zero]; exact R.neg_le_neg hx
        have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    have hre0 : z.re * z.re = 0 := R.le_antisymm (by
      have := R.add_le_add_left (hsq z.im) (z.re * z.re); rw [R.add_zero] at this; exact h ▸ this) (hsq z.re)
    have him0 : z.im * z.im = 0 := R.le_antisymm (by
      have := R.add_le_add_left (hsq z.re) (z.im * z.im); rw [R.add_zero, R.add_comm] at this; exact h ▸ this) (hsq z.im)
    have hmul0 : ∀ x : R, x * x = 0 → x = 0 := fun x hx =>
      Classical.byContradiction fun hne => by
        have h1 := congrArg (· * R.inv x) hx
        rw [R.mul_assoc, R.mul_inv_cancel hne, R.mul_one, R.zero_mul] at h1
        exact hne h1
    exact ext (hmul0 z.re hre0) (hmul0 z.im him0)
  · intro h; rw [h]; change (0 : R) * 0 + 0 * 0 = 0; rw [R.mul_zero, R.add_zero]

theorem normSq_mul (z w : C) : normSq (z * w) = normSq z * normSq w := by
  have h : ofR (normSq (z * w)) = ofR (normSq z * normSq w) := by
    rw [ofR_mul, ← mul_conj, ← mul_conj, ← mul_conj, conj_mul]
    rw [mul_assoc z w (conj z * conj w), ← mul_assoc w (conj z) (conj w),
        mul_comm w (conj z), mul_assoc (conj z) w (conj w), ← mul_assoc z (conj z)]
  exact congrArg C.re h

theorem normSq_ofR (x : R) : normSq (ofR x) = x * x := by
  change x * x + 0 * 0 = x * x; rw [R.mul_zero, R.add_zero]

theorem normSq_one : normSq (1 : C) = 1 := by
  change (1 : R) * 1 + 0 * 0 = 1; rw [R.mul_one, R.mul_zero, R.add_zero]

theorem normSq_zero : normSq (0 : C) = 0 := normSq_eq_zero.mpr rfl

theorem normSq_neg (z : C) : normSq (-z) = normSq z := by
  change (-z.re) * (-z.re) + (-z.im) * (-z.im) = z.re * z.re + z.im * z.im
  rw [R.neg_mul, R.mul_neg, R.neg_neg, R.neg_mul, R.mul_neg, R.neg_neg]

theorem normSq_add_le (z w : C) : normSq (z + w) ≤ (2 : R) * (normSq z + normSq w) := by
  have hsq : ∀ a b : R, (a + b) * (a + b) ≤ (2 : R) * (a * a + b * b) := fun a b => by
    have hd : (2 : R) * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
      have h2 : (2 : R) = 1 + 1 := by
        change R.ofQ 2 = R.ofQ 1 + R.ofQ 1
        rw [← R.ofQ_add]; exact congrArg R.ofQ (Quotient.sound (by change (2 : Int) * 1 = (1 * 1 + 1 * 1) * 1; omega))
      rw [h2, R.add_mul, R.one_mul]
      simp only [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.neg_mul, R.mul_neg, R.neg_add, R.neg_neg]
      rw [R.mul_comm b a]
      -- LHS: (a*a + b*b) + (a*a + b*b) + (-(a*a) + -(a*b) + (-(a*b) + -(b*b)))
      -- RHS: a*a + -(a*b) + (-(a*b) + b*b)
      have cancel1 : (a * a + b * b) + (a * a + b * b) + (-(a * a) + -(a * b) + (-(a * b) + -(b * b))) =
                     (a * a + -(a * b)) + (-(a * b) + b * b) := by
        have p1 : (a * a + b * b) + (-(a * a) + -(b * b)) = 0 := by
          rw [R.add_assoc (a * a), ← R.add_assoc (b * b) (-(a * a)) (-(b * b)),
              R.add_comm (b * b) (-(a * a)), R.add_assoc (-(a * a)), R.add_neg_cancel, R.add_zero, R.add_neg_cancel]
        have p2 : -(a * a) + -(a * b) + (-(a * b) + -(b * b)) = (-(a * a) + -(b * b)) + (-(a * b) + -(a * b)) := by
          rw [R.add_assoc (-(a * a)), ← R.add_assoc (-(a * b)) (-(a * b)) (-(b * b)),
              R.add_comm (-(a * b) + -(a * b)) (-(b * b)), ← R.add_assoc (-(a * a))]
        rw [p2, ← R.add_assoc ((a * a + b * b) + (a * a + b * b)), R.add_assoc (a * a + b * b) (a * a + b * b),
            p1, R.add_zero, R.add_assoc (a * a) (b * b), R.add_comm (b * b),
            R.add_assoc (-(a * b)) (-(a * b)) (b * b), ← R.add_assoc (a * a)]
      exact cancel1
    have hnn : 0 ≤ (a - b) * (a - b) := by
      cases R.le_total 0 (a - b) with
      | inl h => exact R.mul_nonneg h h
      | inr h =>
        have hnx : 0 ≤ -(a - b) := by rw [← R.neg_zero]; exact R.neg_le_neg h
        have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    rw [← hd] at hnn
    have := R.add_le_add_left hnn ((a + b) * (a + b))
    rw [R.add_zero, R.add_comm ((a + b) * (a + b)), R_sub_add_cancel] at this
    exact this
  change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) ≤
         (2 : R) * ((z.re * z.re + z.im * z.im) + (w.re * w.re + w.im * w.im))
  have h := R.add_le_add (hsq z.re w.re) (hsq z.im w.im)
  have heq : (2 : R) * (z.re * z.re + w.re * w.re) + (2 : R) * (z.im * z.im + w.im * w.im) =
             (2 : R) * ((z.re * z.re + z.im * z.im) + (w.re * w.re + w.im * w.im)) := by
    rw [← R.mul_add]
    congr 1
    rw [R.add_assoc (z.re * z.re), ← R.add_assoc (w.re * w.re) (z.im * z.im) (w.im * w.im),
        R.add_comm (w.re * w.re) (z.im * z.im), R.add_assoc (z.im * z.im), ← R.add_assoc]
  rwa [heq] at h

noncomputable def inv (z : C) : C :=
  ⟨z.re * R.inv (normSq z), (-z.im) * R.inv (normSq z)⟩

theorem mul_inv_cancel {z : C} (hz : z ≠ 0) : z * inv z = 1 := by
  have hns : normSq z ≠ 0 := fun h0 => hz (normSq_eq_zero.mp h0)
  apply ext
  · change z.re * (z.re * R.inv (normSq z)) - z.im * ((-z.im) * R.inv (normSq z)) = 1
    rw [R.sub_eq_add_neg, R.neg_mul, R.mul_neg, R.neg_neg, ← R.mul_assoc, ← R.mul_assoc, ← R.add_mul]
    exact R.mul_inv_cancel hns
  · change z.re * ((-z.im) * R.inv (normSq z)) + z.im * (z.re * R.inv (normSq z)) = 0
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_neg, R.mul_comm z.im z.re, ← R.add_mul,
        R.add_comm, R.add_neg_cancel, R.zero_mul]

def pow (z : C) : Nat → C
  | 0 => 1
  | n + 1 => pow z n * z

instance : HPow C Nat C := ⟨pow⟩

theorem pow_zero (z : C) : z ^ (0 : Nat) = 1 := rfl
theorem pow_succ (z : C) (n : Nat) : z ^ (n + 1) = z ^ n * z := rfl

theorem pow_add (z : C) (m n : Nat) : z ^ (m + n) = z ^ m * z ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (z : C) (m n : Nat) : z ^ (m * n) = (z ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem mul_pow (z w : C) (n : Nat) : (z * w) ^ n = z ^ n * w ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [mul_assoc (z ^ n) (w ^ n) (z * w), ← mul_assoc (w ^ n) z w,
        mul_comm (w ^ n) z, mul_assoc z (w ^ n) w, ← mul_assoc (z ^ n) z]

theorem normSq_pow (z : C) (n : Nat) : normSq (z ^ n) = (normSq z) ^ n := by
  induction n with
  | zero => exact normSq_one
  | succ n ih => rw [pow_succ, normSq_mul, ih, R.pow_succ]

theorem conj_pow (z : C) (n : Nat) : conj (z ^ n) = (conj z) ^ n := by
  induction n with
  | zero => exact ext rfl R.neg_zero
  | succ n ih => rw [pow_succ, conj_mul, ih, pow_succ]

-- l1 norm properties
theorem l1_nonneg (z : C) : 0 ≤ l1 z := by
  have := R.add_le_add (R.abs_nonneg z.re) (R.abs_nonneg z.im); rwa [R.add_zero] at this

theorem l1_add_le (z w : C) : l1 (z + w) ≤ l1 z + l1 w := by
  unfold l1
  have h := R.add_le_add (R.abs_add_le z.re w.re) (R.abs_add_le z.im w.im)
  have heq : (R.abs z.re + R.abs w.re) + (R.abs z.im + R.abs w.im) =
             (R.abs z.re + R.abs z.im) + (R.abs w.re + R.abs w.im) := by
    rw [R.add_assoc (R.abs z.re), ← R.add_assoc (R.abs w.re) (R.abs z.im) (R.abs w.im),
        R.add_comm (R.abs w.re) (R.abs z.im), R.add_assoc (R.abs z.im), ← R.add_assoc]
  rwa [heq] at h

theorem l1_mul_le (z w : C) : l1 (z * w) ≤ l1 z * l1 w := by
  unfold l1
  have h1 : R.abs (z.re * w.re - z.im * w.im) ≤ R.abs z.re * R.abs w.re + R.abs z.im * R.abs w.im := by
    rw [R.sub_eq_add_neg]
    have s := R.abs_add_le (z.re * w.re) (-(z.im * w.im))
    rwa [R.abs_neg, R.abs_mul, R.abs_mul] at s
  have h2 : R.abs (z.re * w.im + z.im * w.re) ≤ R.abs z.re * R.abs w.im + R.abs z.im * R.abs w.re := by
    have s := R.abs_add_le (z.re * w.im) (z.im * w.re)
    rwa [R.abs_mul, R.abs_mul] at s
  have h := R.add_le_add h1 h2
  have heq : (R.abs z.re * R.abs w.re + R.abs z.im * R.abs w.im) +
             (R.abs z.re * R.abs w.im + R.abs z.im * R.abs w.re) =
             (R.abs z.re + R.abs z.im) * (R.abs w.re + R.abs w.im) := by
    rw [R.add_mul, R.mul_add, R.mul_add]
    rw [R.add_assoc (R.abs z.re * R.abs w.re),
        ← R.add_assoc (R.abs z.im * R.abs w.im) (R.abs z.re * R.abs w.im) (R.abs z.im * R.abs w.re),
        R.add_comm (R.abs z.im * R.abs w.im) (R.abs z.re * R.abs w.im),
        R.add_assoc (R.abs z.re * R.abs w.im),
        R.add_comm (R.abs z.im * R.abs w.im) (R.abs z.im * R.abs w.re),
        ← R.add_assoc (R.abs z.re * R.abs w.re)]
  rwa [heq] at h

theorem l1_pow_le (z : C) (n : Nat) : l1 (z ^ n) ≤ (l1 z) ^ n := by
  induction n with
  | zero =>
    unfold l1
    change R.abs 1 + R.abs 0 ≤ 1
    have h01 : (0 : R) ≤ 1 := R.le_of_lt (R.ofQ_lt ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, Q.zero_ne_one⟩)
    rw [R.abs_of_nonneg h01, R.abs_zero, R.add_zero]; exact R.le_refl 1
  | succ n ih =>
    rw [pow_succ, R.pow_succ]
    exact R.le_trans (l1_mul_le (z ^ n) z) (R.mul_le_mul_of_nonneg_right ih (l1_nonneg z))

theorem abs_re_le_l1 (z : C) : R.abs z.re ≤ l1 z := by
  unfold l1; have := R.add_le_add_left (R.abs_nonneg z.im) (R.abs z.re); rwa [R.add_zero] at this

theorem abs_im_le_l1 (z : C) : R.abs z.im ≤ l1 z := by
  unfold l1; have := R.add_le_add_left (R.abs_nonneg z.re) (R.abs z.im); rw [R.add_zero, R.add_comm] at this; exact this

theorem normSq_le_l1_sq (z : C) : normSq z ≤ l1 z * l1 z := by
  have hsq : ∀ x : R, x * x = R.abs x * R.abs x := fun x => by
    rw [← R.abs_mul]
    have hnn : 0 ≤ x * x := by
      cases R.le_total 0 x with
      | inl h => exact R.mul_nonneg h h
      | inr h =>
        have hnx : 0 ≤ -x := by rw [← R.neg_zero]; exact R.neg_le_neg h
        have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    exact (R.abs_of_nonneg hnn).symm
  unfold normSq l1
  rw [hsq z.re, hsq z.im, R.add_mul, R.mul_add, R.mul_add]
  have hcross : 0 ≤ R.abs z.re * R.abs z.im + R.abs z.im * R.abs z.re := by
    have := R.add_le_add (R.mul_nonneg (R.abs_nonneg z.re) (R.abs_nonneg z.im))
                         (R.mul_nonneg (R.abs_nonneg z.im) (R.abs_nonneg z.re))
    rwa [R.add_zero] at this
  have h1 := R.add_le_add_left hcross (R.abs z.re * R.abs z.re + R.abs z.im * R.abs z.im)
  rw [R.add_zero] at h1
  have heq : (R.abs z.re * R.abs z.re + R.abs z.im * R.abs z.im) +
             (R.abs z.re * R.abs z.im + R.abs z.im * R.abs z.re) =
             (R.abs z.re * R.abs z.re + R.abs z.re * R.abs z.im) +
             (R.abs z.im * R.abs z.re + R.abs z.im * R.abs z.im) := by
    rw [R.add_assoc (R.abs z.re * R.abs z.re),
        ← R.add_assoc (R.abs z.im * R.abs z.im) (R.abs z.re * R.abs z.im) (R.abs z.im * R.abs z.re),
        R.add_comm (R.abs z.im * R.abs z.im) (R.abs z.re * R.abs z.im),
        R.add_assoc (R.abs z.re * R.abs z.im),
        R.add_comm (R.abs z.im * R.abs z.im) (R.abs z.im * R.abs z.re),
        ← R.add_assoc (R.abs z.re * R.abs z.re)]
  rwa [heq] at h1

theorem l1_ofR (x : R) : l1 (ofR x) = R.abs x := by
  unfold l1 ofR; rw [R.abs_zero, R.add_zero]

/-! ### Section 3b: Complex Exponential `cexp`, `cos`, `sin`, and `pi` -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : ∀ m k, m < k → choose m k = 0 := by
      intro m; induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k => rfl
      | succ m ihm =>
        intro k hk; cases k with
        | zero => omega
        | succ k => unfold choose; rw [ihm k (by omega), ihm (k + 1) (by omega)]
    unfold choose; rw [ih, h0 n (n + 1) (by omega)]

theorem choose_fact (n k : Nat) (hk : k ≤ n) : choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have h1 : k = n := by omega
        subst h1
        rw [choose_self, Nat.sub_self]
        simp [fact]
      · have hk1 : k ≤ n := by omega
        have hk2 : k + 1 ≤ n := by omega
        unfold choose
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        have s1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          have := ih k hk1
          have hfk : fact (k + 1) = (k + 1) * fact k := rfl
          rw [hfk]
          calc choose n k * ((k + 1) * fact k) * fact (n - k)
              = (k + 1) * (choose n k * fact k * fact (n - k)) := by grind
            _ = (k + 1) * fact n := by rw [this]
        have s2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          have := ih (k + 1) hk2
          have hf : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            have h1 : fact ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * fact (n - (k + 1)) := rfl
            rwa [← hsub2] at h1
          rw [hf]
          calc choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1)))
              = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by grind
            _ = (n - k) * fact n := by rw [this]
        rw [Nat.add_mul, Nat.add_mul, s1, s2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

def rsum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => rsum f n + f n

def csum (f : Nat → C) : Nat → C
  | 0 => 0
  | n + 1 => csum f n + f n

theorem csum_re (f : Nat → C) (n : Nat) : (csum f n).re = rsum (fun k => (f k).re) n := by
  induction n with
  | zero => rfl
  | succ n ih => change (csum f n).re + (f n).re = rsum (fun k => (f k).re) n + (f n).re; rw [ih]

theorem csum_im (f : Nat → C) (n : Nat) : (csum f n).im = rsum (fun k => (f k).im) n := by
  induction n with
  | zero => rfl
  | succ n ih => change (csum f n).im + (f n).im = rsum (fun k => (f k).im) n + (f n).im; rw [ih]

theorem csum_conj (f : Nat → C) (n : Nat) : conj (csum f n) = csum (fun k => conj (f k)) n := by
  induction n with
  | zero => exact ext rfl R.neg_zero
  | succ n ih => unfold csum; rw [conj_add, ih]

theorem rsum_nonneg {f : Nat → R} (hf : ∀ k, 0 ≤ f k) (n : Nat) : 0 ≤ rsum f n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih =>
    unfold rsum
    have := R.add_le_add ih (hf n); rwa [R.add_zero] at this

theorem rsum_le_rsum {f g : Nat → R} (h : ∀ k, f k ≤ g k) (n : Nat) : rsum f n ≤ rsum g n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ n ih => exact R.add_le_add ih (h n)

theorem rsum_add (f g : Nat → R) (n : Nat) : rsum (fun k => f k + g k) n = rsum f n + rsum g n := by
  induction n with
  | zero => exact (R.add_zero 0).symm
  | succ n ih =>
    unfold rsum; rw [ih]
    rw [R.add_assoc (rsum f n), ← R.add_assoc (rsum g n) (f n) (g n),
        R.add_comm (rsum g n) (f n), R.add_assoc (f n), ← R.add_assoc]

theorem rsum_mul_left (c : R) (f : Nat → R) (n : Nat) : rsum (fun k => c * f k) n = c * rsum f n := by
  induction n with
  | zero => exact (R.mul_zero c).symm
  | succ n ih => unfold rsum; rw [ih, R.mul_add]

theorem csum_add (f g : Nat → C) (n : Nat) : csum (fun k => f k + g k) n = csum f n + csum g n := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ n ih =>
    unfold csum; rw [ih]
    rw [add_assoc (csum f n), ← add_assoc (csum g n) (f n) (g n),
        add_comm (csum g n) (f n), add_assoc (f n), ← add_assoc]

theorem csum_mul_left (c : C) (f : Nat → C) (n : Nat) : csum (fun k => c * f k) n = c * csum f n := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ n ih => unfold csum; rw [ih, mul_add]

theorem csum_mul_right (f : Nat → C) (c : C) (n : Nat) : csum (fun k => f k * c) n = csum f n * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ n ih => unfold csum; rw [ih, add_mul]

theorem l1_csum_le (f : Nat → C) (n : Nat) : l1 (csum f n) ≤ rsum (fun k => l1 (f k)) n := by
  induction n with
  | zero =>
    unfold csum rsum l1
    change R.abs 0 + R.abs 0 ≤ 0
    rw [R.abs_zero, R.add_zero]; exact R.le_refl 0
  | succ n ih =>
    unfold csum rsum
    exact R.le_trans (l1_add_le _ _) (R.add_le_add ih (R.le_refl _))

theorem csum_zero (f : Nat → C) : csum f 0 = 0 := rfl
theorem csum_succ (f : Nat → C) (n : Nat) : csum f (n + 1) = csum f n + f n := rfl
theorem rsum_zero (f : Nat → R) : rsum f 0 = 0 := rfl
theorem rsum_succ (f : Nat → R) (n : Nat) : rsum f (n + 1) = rsum f n + f n := rfl

theorem csum_split (f : Nat → C) (m n : Nat) :
    csum f (m + n) = csum f m + csum (fun k => f (m + k)) n := by
  induction n with
  | zero => rw [Nat.add_zero, csum_zero, add_zero]
  | succ n ih =>
    rw [Nat.add_succ, csum_succ, csum_succ, ih, add_assoc]

theorem rsum_split (f : Nat → R) (m n : Nat) :
    rsum f (m + n) = rsum f m + rsum (fun k => f (m + k)) n := by
  induction n with
  | zero => rw [Nat.add_zero, rsum_zero, R.add_zero]
  | succ n ih =>
    rw [Nat.add_succ, rsum_succ, rsum_succ, ih, R.add_assoc]

theorem rsum_geom_half (n : Nat) :
    rsum (fun k => ((1 : R) / 2) ^ k) n ≤ 2 := by
  have hclosed : rsum (fun k => ((1 : R) / 2) ^ k) n = 2 - 2 * ((1 : R) / 2) ^ n := by
    induction n with
    | zero => rw [rsum_zero, R.pow_zero, R.mul_one, R.sub_self]
    | succ k ih =>
      rw [rsum_succ, ih, R.pow_succ]
      have h2h : (2 : R) * ((1 : R) / 2) = 1 := by
        change (2 : R) * (1 * R.inv 2) = 1
        rw [R.one_mul]
        exact R.mul_inv_cancel (R.ofNat_pos (by omega : 0 < 2)).2.symm
      have heq : 2 * (((1 : R) / 2) ^ k * ((1 : R) / 2)) = ((1 : R) / 2) ^ k := by
        rw [R.mul_comm (((1 : R) / 2) ^ k), ← R.mul_assoc, h2h, R.one_mul]
      have h2a : ((1 : R) / 2) ^ k + ((1 : R) / 2) ^ k = 2 * ((1 : R) / 2) ^ k := by
        have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
        rw [← h11, R.add_mul, R.one_mul]
      rw [heq, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc]
      congr 1
      rw [← h2a, R.neg_add, R.add_assoc, R.add_comm (-(((1 : R) / 2) ^ k)) (((1 : R) / 2) ^ k),
          R.add_neg_cancel, R.add_zero]
  rw [hclosed, R.sub_eq_add_neg]
  have hnn : 0 ≤ 2 * ((1 : R) / 2) ^ n := by
    have h2pos := R.ofNat_pos (by omega : 0 < 2)
    have hhp : 0 ≤ (1 : R) / 2 := R.le_of_lt (R.half_pos (R.ofNat_pos (by omega : 0 < 1)))
    exact R.mul_nonneg (R.le_of_lt h2pos) (R.pow_nonneg hhp n)
  have hneg : -(2 * ((1 : R) / 2) ^ n) ≤ 0 := by
    have := R.neg_le_neg hnn; rwa [R.neg_zero] at this
  have := R.add_le_add_left hneg 2
  rwa [R.add_zero] at this

noncomputable def expTerm (z : C) (k : Nat) : C :=
  z ^ k * ofR (R.inv (R.ofNat (fact k)))

noncomputable def expPartial (z : C) (N : Nat) : C :=
  csum (expTerm z) N

theorem expTerm_real_bound (z : C) (k : Nat) :
    l1 (expTerm z k) ≤ (l1 z) ^ k * R.inv (R.ofNat (fact k)) := by
  unfold expTerm
  have hinv_nn : 0 ≤ R.inv (R.ofNat (fact k)) := R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos k)))
  have h1 := l1_mul_le (z ^ k) (ofR (R.inv (R.ofNat (fact k))))
  rw [l1_ofR, R.abs_of_nonneg hinv_nn] at h1
  exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right (l1_pow_le z k) hinv_nn)

theorem exp_tail_bound (x : R) (hx : 0 ≤ x) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → m ≤ n →
      rsum (fun k => x ^ (m + k) * R.inv (R.ofNat (fact (m + k)))) (n - m) < ε := by
  intro ε hε
  obtain ⟨B, hB⟩ := R.archimedean_nat x
  let M := 2 * B + 1
  -- For any k ≥ M, x / (k + 1) ≤ 1/2
  have hstep : ∀ k : Nat, M ≤ k → x * R.inv (R.ofNat (k + 1)) ≤ (1 : R) / 2 := by
    intro k hk
    have hkpos := R.ofNat_pos (by omega : 0 < k + 1)
    have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
    have h1 : 2 * x ≤ R.ofNat (k + 1) := by
      have s1 : 2 * x ≤ 2 * R.ofNat B := R.mul_le_mul_of_nonneg_left hB (R.le_of_lt h2pos)
      have s2 : 2 * R.ofNat B = R.ofNat (2 * B) := (R.ofNat_mul 2 B).symm
      rw [s2] at s1
      exact R.le_trans s1 (R.ofNat_le_ofNat (by omega))
    have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos hkpos))
    rw [R.mul_inv_cancel hkpos.2.symm] at h2
    have h3 := R.mul_le_mul_of_nonneg_left h2 (R.le_of_lt (R.inv_pos h2pos))
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel h2pos.2.symm, R.one_mul, R.mul_one] at h3
    change x * R.inv (R.ofNat (k + 1)) ≤ 1 * R.inv 2
    rwa [R.one_mul]
  let cM := x ^ M * R.inv (R.ofNat (fact M))
  have hcM_nn : 0 ≤ cM := R.mul_nonneg (R.pow_nonneg hx M) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos M))))
  have hdecay : ∀ j : Nat, x ^ (M + j) * R.inv (R.ofNat (fact (M + j))) ≤ cM * ((1 : R) / 2) ^ j := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero, R.pow_zero, R.mul_one]; exact R.le_refl cM
    | succ j ih =>
      rw [Nat.add_succ, R.pow_succ, R.pow_succ]
      have hfact : R.ofNat (fact (M + j + 1)) = R.ofNat (M + j + 1) * R.ofNat (fact (M + j)) := by
        have hf : fact (M + j + 1) = (M + j + 1) * fact (M + j) := rfl
        rw [hf]; exact R.ofNat_mul (M + j + 1) (fact (M + j))
      have hinv_mul : R.inv (R.ofNat (fact (M + j + 1))) =
                      R.inv (R.ofNat (M + j + 1)) * R.inv (R.ofNat (fact (M + j))) := by
        rw [hfact]
        have hp1 := R.ofNat_pos (by omega : 0 < M + j + 1)
        have hp2 := R.ofNat_pos (fact_pos (M + j))
        have h1 : (R.ofNat (M + j + 1) * R.ofNat (fact (M + j))) *
                  (R.inv (R.ofNat (M + j + 1)) * R.inv (R.ofNat (fact (M + j)))) = 1 := by
          rw [R.mul_assoc (R.ofNat (M + j + 1)), ← R.mul_assoc (R.ofNat (fact (M + j))) (R.inv (R.ofNat (M + j + 1))),
              R.mul_comm (R.ofNat (fact (M + j))) (R.inv (R.ofNat (M + j + 1))),
              R.mul_assoc (R.inv (R.ofNat (M + j + 1))), R.mul_inv_cancel hp2.2.symm, R.mul_one,
              R.mul_inv_cancel hp1.2.symm]
        have h2 := congrArg (fun t => R.inv (R.ofNat (M + j + 1) * R.ofNat (fact (M + j))) * t) h1
        rw [← R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel (R.mul_pos hp1 hp2).2.symm, R.one_mul, R.mul_one] at h2
        exact h2.symm
      rw [hinv_mul]
      have heq : (x ^ (M + j) * x) * (R.inv (R.ofNat (M + j + 1)) * R.inv (R.ofNat (fact (M + j)))) =
                 (x ^ (M + j) * R.inv (R.ofNat (fact (M + j)))) * (x * R.inv (R.ofNat (M + j + 1))) := by
        rw [R.mul_assoc (x ^ (M + j)) x, ← R.mul_assoc x (R.inv (R.ofNat (M + j + 1))),
            R.mul_comm (x * R.inv (R.ofNat (M + j + 1))) (R.inv (R.ofNat (fact (M + j)))),
            ← R.mul_assoc (x ^ (M + j))]
      rw [heq]
      have hst := hstep (M + j) (by omega)
      have hnn1 : 0 ≤ x * R.inv (R.ofNat (M + j + 1)) :=
        R.mul_nonneg hx (R.le_of_lt (R.inv_pos (R.ofNat_pos (by omega : 0 < M + j + 1))))
      have hnn2 : 0 ≤ cM * ((1 : R) / 2) ^ j :=
        R.mul_nonneg hcM_nn (R.pow_nonneg (R.le_of_lt (R.half_pos (R.ofNat_pos (by omega : 0 < 1)))) j)
      have s1 := R.mul_le_mul_of_nonneg_right ih hnn1
      have s2 := R.mul_le_mul_of_nonneg_left hst hnn2
      rw [R.mul_assoc cM (((1 : R) / 2) ^ j) ((1 : R) / 2)] at s2
      exact R.le_trans s1 s2
  have h2cM_pos : 0 < 2 * cM + 1 := by
    have h01 := R.ofNat_pos (by omega : 0 < 1)
    have h2nn : 0 ≤ 2 * cM := R.mul_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))) hcM_nn
    exact R.lt_of_le_of_lt h2nn (by have := R.add_lt_add_left h01 (2 * cM); rwa [R.add_zero] at this)
  obtain ⟨K, hK⟩ := R.archimedean_pow2 (R.mul_pos hε (R.inv_pos h2cM_pos))
  refine ⟨M + K, fun m n hm hmn => ?_⟩
  have hterm : ∀ k : Nat, x ^ (m + k) * R.inv (R.ofNat (fact (m + k))) ≤
      (cM * ((1 : R) / 2) ^ K) * ((1 : R) / 2) ^ k := by
    intro k
    have hidx : m + k = M + ((m - M) + k) := by omega
    rw [hidx]
    have hd := hdecay ((m - M) + k)
    have hpow_le : ((1 : R) / 2) ^ ((m - M) + k) ≤ ((1 : R) / 2) ^ K * ((1 : R) / 2) ^ k := by
      rw [R.pow_add]
      have hhalf_nn : 0 ≤ (1 : R) / 2 := R.le_of_lt (R.half_pos (R.ofNat_pos (by omega : 0 < 1)))
      have hhalf_le1 : (1 : R) / 2 ≤ 1 := by
        have := R.add_le_add_left hhalf_nn ((1 : R) / 2); rwa [R.add_zero, R.half_add_half] at this
      have hmono : ∀ a b : Nat, a ≤ b → ((1 : R) / 2) ^ b ≤ ((1 : R) / 2) ^ a := by
        intro a b hab
        have hba : b = a + (b - a) := by omega
        rw [hba, R.pow_add]
        have h1 : ((1 : R) / 2) ^ (b - a) ≤ 1 := by
          have := R.pow_le_pow hhalf_nn hhalf_le1 (b - a)
          have h1p : (1 : R) ^ (b - a) = 1 := by
            induction (b - a) with | zero => rfl | succ t iht => rw [R.pow_succ, iht, R.mul_one]
          rwa [h1p] at this
        have := R.mul_le_mul_of_nonneg_left h1 (R.pow_nonneg hhalf_nn a)
        rwa [R.mul_one] at this
      exact R.mul_le_mul_of_nonneg_right (hmono K (m - M) (by omega)) (R.pow_nonneg hhalf_nn k)
    have s := R.mul_le_mul_of_nonneg_left hpow_le hcM_nn
    rw [← R.mul_assoc cM (((1 : R) / 2) ^ K) (((1 : R) / 2) ^ k)] at s
    exact R.le_trans hd s
  have hsum_le : rsum (fun k => x ^ (m + k) * R.inv (R.ofNat (fact (m + k)))) (n - m) ≤
      (cM * ((1 : R) / 2) ^ K) * 2 := by
    have s1 := rsum_le_rsum hterm (n - m)
    rw [rsum_mul_left] at s1
    have hnn : 0 ≤ cM * ((1 : R) / 2) ^ K :=
      R.mul_nonneg hcM_nn (R.pow_nonneg (R.le_of_lt (R.half_pos (R.ofNat_pos (by omega : 0 < 1)))) K)
    exact R.le_trans s1 (R.mul_le_mul_of_nonneg_left (rsum_geom_half (n - m)) hnn)
  have hpow_eq : ∀ t : Nat, ((1 : R) / 2) ^ t = (1 : R) / ((2 : R) ^ t) := by
    intro t
    induction t with
    | zero =>
      rw [R.pow_zero, R.pow_zero]
      change (1 : R) = 1 * R.inv 1
      have h1 : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_ne_one.symm; rwa [R.one_mul] at this
      rw [h1, R.mul_one]
    | succ t iht =>
      rw [R.pow_succ, R.pow_succ, iht]
      change ((1 : R) * R.inv ((2 : R) ^ t)) * (1 * R.inv 2) = 1 * R.inv ((2 : R) ^ t * 2)
      rw [R.one_mul, R.one_mul, R.one_mul]
      have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
      have hpt := R.pow_pos h2pos t
      have h1 : ((2 : R) ^ t * 2) * (R.inv ((2 : R) ^ t) * R.inv 2) = 1 := by
        rw [R.mul_assoc ((2 : R) ^ t) 2, ← R.mul_assoc 2 (R.inv ((2 : R) ^ t)) (R.inv 2),
            R.mul_comm 2 (R.inv ((2 : R) ^ t)), R.mul_assoc (R.inv ((2 : R) ^ t)) 2 (R.inv 2),
            R.mul_inv_cancel h2pos.2.symm, R.mul_one, R.mul_inv_cancel hpt.2.symm]
      have h2 := congrArg (fun u => R.inv ((2 : R) ^ t * 2) * u) h1
      rw [← R.mul_assoc, R.mul_comm (R.inv ((2 : R) ^ t * 2)) ((2 : R) ^ t * 2),
          R.mul_inv_cancel (R.mul_pos hpt h2pos).2.symm, R.one_mul, R.mul_one] at h2
      exact h2
  have hlt : (cM * ((1 : R) / 2) ^ K) * 2 < ε := by
    rw [hpow_eq K, R.mul_comm (cM * _), ← R.mul_assoc]
    have h2cM_lt : 2 * cM < 2 * cM + 1 := by
      have := R.add_lt_add_left (R.ofNat_pos (by omega : 0 < 1)) (2 * cM); rwa [R.add_zero] at this
    have hp_pos : 0 < (1 : R) / ((2 : R) ^ K) :=
      R.mul_pos (R.ofNat_pos (by omega : 0 < 1)) (R.inv_pos (R.pow_pos (R.ofNat_pos (by omega : 0 < 2)) K))
    have s1 := R.mul_lt_mul_of_pos_right h2cM_lt hp_pos
    have s2 := R.mul_lt_mul_of_pos_left hK h2cM_pos
    have eq_eps : (2 * cM + 1) * (ε * R.inv (2 * cM + 1)) = ε := by
      rw [R.mul_comm ε, ← R.mul_assoc, R.mul_inv_cancel h2cM_pos.2.symm, R.one_mul]
    rw [eq_eps] at s2
    exact R.lt_trans s1 s2
  exact R.lt_of_le_of_lt hsum_le hlt

theorem expPartial_cauchy (z : C) :
    R.IsCauchy (fun N => (expPartial z N).re) ∧ R.IsCauchy (fun N => (expPartial z N).im) := by
  have hmain : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      l1 (expPartial z m - expPartial z n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exp_tail_bound (l1 z) (l1_nonneg z) ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hle_case : ∀ a b : Nat, N ≤ a → a ≤ b → l1 (expPartial z b - expPartial z a) < ε := by
      intro a b ha hab
      have hba : b = a + (b - a) := by omega
      have hdiff : expPartial z b - expPartial z a = csum (fun k => expTerm z (a + k)) (b - a) := by
        unfold expPartial
        have hsp : csum (expTerm z) b = csum (expTerm z) a + csum (fun k => expTerm z (a + k)) (b - a) := by
          rw [← csum_split, ← hba]
        rw [hsp, sub_eq_add_neg, add_comm (csum (expTerm z) a), add_assoc, add_neg_cancel, add_zero]
      rw [hdiff]
      have s1 := l1_csum_le (fun k => expTerm z (a + k)) (b - a)
      have s2 := rsum_le_rsum (fun k => expTerm_real_bound z (a + k)) (b - a)
      exact R.lt_of_le_of_lt (R.le_trans s1 s2) (hN a b ha hab)
    cases Nat.le_total m n with
    | inl hmn =>
      have heq : l1 (expPartial z m - expPartial z n) = l1 (expPartial z n - expPartial z m) := by
        have h : expPartial z m - expPartial z n = -(expPartial z n - expPartial z m) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        rw [h]; unfold l1; change R.abs (-(expPartial z n - expPartial z m).re) + R.abs (-(expPartial z n - expPartial z m).im) = _
        rw [R.abs_neg, R.abs_neg]
      rw [heq]; exact hle_case m n hm hmn
    | inr hnm => exact hle_case n m hn hnm
  constructor
  · intro ε hε
    obtain ⟨N, hN⟩ := hmain ε hε
    exact ⟨N, fun m n hm hn => R.lt_of_le_of_lt (abs_re_le_l1 (expPartial z m - expPartial z n)) (hN m n hm hn)⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := hmain ε hε
    exact ⟨N, fun m n hm hn => R.lt_of_le_of_lt (abs_im_le_l1 (expPartial z m - expPartial z n)) (hN m n hm hn)⟩

noncomputable def cexp (z : C) : C :=
  ⟨Classical.choose (R.cauchy_complete (expPartial_cauchy z).1),
   Classical.choose (R.cauchy_complete (expPartial_cauchy z).2)⟩

theorem cexp_tendsto (z : C) :
    R.Tendsto (fun N => (expPartial z N).re) (cexp z).re ∧
    R.Tendsto (fun N => (expPartial z N).im) (cexp z).im :=
  ⟨Classical.choose_spec (R.cauchy_complete (expPartial_cauchy z).1),
   Classical.choose_spec (R.cauchy_complete (expPartial_cauchy z).2)⟩

theorem cexp_zero : cexp 0 = 1 := by
  have hval : ∀ N : Nat, 1 ≤ N → expPartial 0 N = 1 := by
    intro N hN
    induction N with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        unfold expPartial
        rw [csum_succ, csum_zero, zero_add]
        unfold expTerm
        rw [pow_zero, one_mul]
        change ofR (R.inv 1) = 1
        have h1 : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_ne_one.symm; rwa [R.one_mul] at this
        rw [h1]; rfl
      | succ k =>
        have ih' : expPartial 0 (k + 1) = 1 := ih (by omega)
        unfold expPartial at ih' ⊢
        rw [csum_succ, ih']
        unfold expTerm
        rw [pow_succ, mul_zero, zero_mul, add_zero]
  apply ext
  · exact R.tendsto_unique (cexp_tendsto 0).1 (fun ε hε => ⟨1, fun n hn => by
      rw [hval n hn]; change R.abs (1 - 1) < ε; rw [R.sub_self, R.abs_zero]; exact hε⟩)
  · exact R.tendsto_unique (cexp_tendsto 0).2 (fun ε hε => ⟨1, fun n hn => by
      rw [hval n hn]; change R.abs (0 - 0) < ε; rw [R.sub_self, R.abs_zero]; exact hε⟩)

theorem cexp_conj (z : C) : conj (cexp z) = cexp (conj z) := by
  have hterm : ∀ k, conj (expTerm z k) = expTerm (conj z) k := fun k => by
    unfold expTerm
    rw [conj_mul, conj_pow]
    exact congrArg (conj z ^ k * ·) (ext rfl R.neg_zero)
  have hpart : ∀ N, conj (expPartial z N) = expPartial (conj z) N := fun N => by
    unfold expPartial; rw [csum_conj]
    have : (fun k => conj (expTerm z k)) = expTerm (conj z) := funext hterm
    rw [this]
  apply ext
  · have h1 : (fun N => (expPartial (conj z) N).re) = (fun N => (expPartial z N).re) :=
      funext fun N => by rw [← hpart N]; rfl
    have ht := (cexp_tendsto (conj z)).1
    rw [h1] at ht
    exact R.tendsto_unique (cexp_tendsto z).1 ht
  · have h1 : (fun N => (expPartial (conj z) N).im) = (fun N => -(expPartial z N).im) :=
      funext fun N => by rw [← hpart N]; rfl
    have ht := (cexp_tendsto (conj z)).2
    rw [h1] at ht
    exact R.tendsto_unique (R.tendsto_neg (cexp_tendsto z).2) ht

-- Binomial identity for expTerm
theorem expTerm_add (z w : C) (n : Nat) :
    expTerm (z + w) n = csum (fun k => expTerm z k * expTerm w (n - k)) (n + 1) := by
  -- First prove (z + w)^n = csum (fun k => ofNat (choose n k) * z^k * w^(n-k)) (n+1)
  have hbinom : ∀ m : Nat, (z + w) ^ m = csum (fun k => ofNat (choose m k) * (z ^ k * w ^ (m - k))) (m + 1) := by
    intro m
    induction m with
    | zero =>
      rw [csum_succ, csum_zero, zero_add, Nat.sub_zero, pow_zero, pow_zero, pow_zero, mul_one]; exact (one_mul 1).symm
    | succ m ih =>
      rw [pow_succ, ih, mul_add, ← csum_mul_right, ← csum_mul_right]
      have hshift : ∀ f : Nat → C, ∀ t : Nat, csum f (t + 1) = f 0 + csum (fun k => f (k + 1)) t := by
        intro f t; induction t with
        | zero => rw [csum_succ, csum_zero, zero_add, csum_zero, add_zero]
        | succ t iht => rw [csum_succ f (t + 1), iht, csum_succ (fun k => f (k + 1)) t, add_assoc]
      have hterm_z : csum (fun k => ofNat (choose m k) * (z ^ k * w ^ (m - k)) * z) (m + 1) =
                     csum (fun k => ofNat (choose m k) * (z ^ (k + 1) * w ^ (m - k))) (m + 1) := by
        congr 1; funext k
        rw [mul_assoc, mul_assoc (z ^ k), mul_comm (w ^ (m - k)) z, ← mul_assoc (z ^ k) z, pow_succ]
      have hterm_w : csum (fun k => ofNat (choose m k) * (z ^ k * w ^ (m - k)) * w) (m + 1) =
                     csum (fun k => ofNat (choose m k) * (z ^ k * w ^ (m - k + 1))) (m + 1) := by
        congr 1; funext k
        rw [mul_assoc, mul_assoc (z ^ k), pow_succ]
      rw [hterm_z, hterm_w]
      rw [hshift _ (m + 1)]
      have hlast : csum (fun k => ofNat (choose m k) * (z ^ (k + 1) * w ^ (m - k))) (m + 1) =
                   csum (fun k => ofNat (choose m k) * (z ^ (k + 1) * w ^ (m - k))) m +
                   ofNat (choose m m) * (z ^ (m + 1) * w ^ 0) := by
        rw [csum_succ, Nat.sub_self]
      rw [hlast, hshift (fun k => ofNat (choose m k) * (z ^ k * w ^ (m - k + 1))) m]
      have h0 : ofNat (choose (m + 1) 0) * (z ^ 0 * w ^ (m + 1 - 0)) =
                ofNat (choose m 0) * (z ^ 0 * w ^ (m - 0 + 1)) := by
        have hc1 : choose (m + 1) 0 = 1 := rfl
        have hc2 : choose m 0 = 1 := by cases m <;> rfl
        rw [hc1, hc2, Nat.sub_zero, Nat.sub_zero]
      have hm1 : ofNat (choose (m + 1) (m + 1)) * (z ^ (m + 1) * w ^ (m + 1 - (m + 1))) =
                 ofNat (choose m m) * (z ^ (m + 1) * w ^ 0) := by
        rw [choose_self, choose_self, Nat.sub_self]
      have hmid : csum (fun k => ofNat (choose (m + 1) (k + 1)) * (z ^ (k + 1) * w ^ (m + 1 - (k + 1)))) (m + 1) =
                  csum (fun k => ofNat (choose (m + 1) (k + 1)) * (z ^ (k + 1) * w ^ (m - k))) m +
                  ofNat (choose (m + 1) (m + 1)) * (z ^ (m + 1) * w ^ (m + 1 - (m + 1))) := by
        have h1 : csum (fun k => ofNat (choose (m + 1) (k + 1)) * (z ^ (k + 1) * w ^ (m + 1 - (k + 1)))) (m + 1) =
                  csum (fun k => ofNat (choose (m + 1) (k + 1)) * (z ^ (k + 1) * w ^ (m + 1 - (k + 1)))) m +
                  ofNat (choose (m + 1) (m + 1)) * (z ^ (m + 1) * w ^ (m + 1 - (m + 1))) := rfl
        rw [h1]
        congr 1
        have heq_sub : ∀ k, m + 1 - (k + 1) = m - k := fun k => by omega
        have hfun : (fun k => ofNat (choose (m + 1) (k + 1)) * (z ^ (k + 1) * w ^ (m + 1 - (k + 1)))) =
                    (fun k => ofNat (choose (m + 1) (k + 1)) * (z ^ (k + 1) * w ^ (m - k))) :=
          funext fun k => by rw [heq_sub k]
        rw [hfun]
      rw [hmid, ← h0, hm1]
      -- Now need: (S1 + last) + (first + S2) = first + (S_mid + last), where S1 + S2 = S_mid
      have hS : csum (fun k => ofNat (choose m k) * (z ^ (k + 1) * w ^ (m - k))) m +
                csum (fun k => ofNat (choose m (k + 1)) * (z ^ (k + 1) * w ^ (m - (k + 1) + 1))) m =
                csum (fun k => ofNat (choose (m + 1) (k + 1)) * (z ^ (k + 1) * w ^ (m - k))) m := by
        rw [← csum_add]
        have hgen : ∀ t : Nat, t ≤ m →
            csum (fun k => ofNat (choose m k) * (z ^ (k + 1) * w ^ (m - k)) +
                           ofNat (choose m (k + 1)) * (z ^ (k + 1) * w ^ (m - (k + 1) + 1))) t =
            csum (fun k => ofNat (choose (m + 1) (k + 1)) * (z ^ (k + 1) * w ^ (m - k))) t := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t iht =>
            unfold csum; rw [iht (by omega)]
            congr 1
            have heq : m - (t + 1) + 1 = m - t := by omega
            rw [heq, ← add_mul]
            congr 1
            have hc : choose (m + 1) (t + 1) = choose m t + choose m (t + 1) := rfl
            rw [hc]
            unfold ofNat
            rw [R.ofNat_add, ofR_add]
        exact hgen m (Nat.le_refl m)
      -- Rearrange (S1 + last) + (first + S2) = first + ((S1 + S2) + last)
      rw [← hS]
      let S1 := csum (fun k => ofNat (choose m k) * (z ^ (k + 1) * w ^ (m - k))) m
      let S2 := csum (fun k => ofNat (choose m (k + 1)) * (z ^ (k + 1) * w ^ (m - (k + 1) + 1))) m
      let F := ofNat (choose (m + 1) 0) * (z ^ 0 * w ^ (m + 1 - 0))
      let L := ofNat (choose m m) * (z ^ (m + 1) * w ^ 0)
      change (S1 + L) + (F + S2) = F + ((S1 + S2) + L)
      rw [add_assoc S1 L (F + S2), add_comm L (F + S2), add_assoc F S2 L, ← add_assoc S1 F (S2 + L),
          add_comm S1 F, add_assoc F S1 (S2 + L), ← add_assoc S1 S2 L]
  unfold expTerm
  rw [hbinom n, ← csum_mul_right]
  have hgen : ∀ t : Nat, t ≤ n + 1 →
      csum (fun k => ofNat (choose n k) * (z ^ k * w ^ (n - k)) * ofR (R.inv (R.ofNat (fact n)))) t =
      csum (fun k => z ^ k * ofR (R.inv (R.ofNat (fact k))) * (w ^ (n - k) * ofR (R.inv (R.ofNat (fact (n - k)))))) t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t iht =>
      unfold csum; rw [iht (by omega)]
      congr 1
      have htn : t ≤ n := by omega
      have hcf := choose_fact n t htn
      have hscalar : R.ofNat (choose n t) * R.inv (R.ofNat (fact n)) =
                     R.inv (R.ofNat (fact t)) * R.inv (R.ofNat (fact (n - t))) := by
        have hp_n := R.ofNat_pos (fact_pos n)
        have hp_t := R.ofNat_pos (fact_pos t)
        have hp_nt := R.ofNat_pos (fact_pos (n - t))
        have hmul : R.ofNat (choose n t) * (R.ofNat (fact t) * R.ofNat (fact (n - t))) = R.ofNat (fact n) := by
          rw [← R.ofNat_mul, ← R.ofNat_mul, ← Nat.mul_assoc, hcf]
        have h1 : (R.ofNat (choose n t) * R.inv (R.ofNat (fact n))) * (R.ofNat (fact t) * R.ofNat (fact (n - t))) = 1 := by
          rw [R.mul_assoc, R.mul_comm (R.inv (R.ofNat (fact n))), ← R.mul_assoc, hmul, R.mul_inv_cancel hp_n.2.symm]
        have h2 : (R.inv (R.ofNat (fact t)) * R.inv (R.ofNat (fact (n - t)))) *
                  (R.ofNat (fact t) * R.ofNat (fact (n - t))) = 1 := by
          rw [R.mul_assoc (R.inv (R.ofNat (fact t))),
              ← R.mul_assoc (R.inv (R.ofNat (fact (n - t)))) (R.ofNat (fact t)),
              R.mul_comm (R.inv (R.ofNat (fact (n - t)))) (R.ofNat (fact t)),
              R.mul_assoc (R.ofNat (fact t)), R.mul_comm (R.inv (R.ofNat (fact (n - t)))),
              R.mul_inv_cancel hp_nt.2.symm, R.mul_one, R.mul_comm (R.inv _), R.mul_inv_cancel hp_t.2.symm]
        have h3 : ((R.ofNat (choose n t) * R.inv (R.ofNat (fact n))) * (R.ofNat (fact t) * R.ofNat (fact (n - t)))) *
                  (R.inv (R.ofNat (fact t)) * R.inv (R.ofNat (fact (n - t)))) =
                  1 * (R.inv (R.ofNat (fact t)) * R.inv (R.ofNat (fact (n - t)))) := congrArg (· * _) h1
        rw [R.mul_assoc, R.mul_comm (R.ofNat (fact t) * R.ofNat (fact (n - t))), h2, R.mul_one, R.one_mul] at h3
        exact h3
      have hsc : ofNat (choose n t) * ofR (R.inv (R.ofNat (fact n))) =
                 ofR (R.inv (R.ofNat (fact t))) * ofR (R.inv (R.ofNat (fact (n - t)))) := by
        unfold ofNat; rw [← ofR_mul, ← ofR_mul, hscalar]
      calc ofNat (choose n t) * (z ^ t * w ^ (n - t)) * ofR (R.inv (R.ofNat (fact n)))
          = (ofNat (choose n t) * ofR (R.inv (R.ofNat (fact n)))) * (z ^ t * w ^ (n - t)) := by
            rw [mul_comm (ofNat (choose n t) * _), ← mul_assoc, mul_comm (ofR _)]
        _ = (ofR (R.inv (R.ofNat (fact t))) * ofR (R.inv (R.ofNat (fact (n - t))))) * (z ^ t * w ^ (n - t)) := by
            rw [hsc]
        _ = z ^ t * ofR (R.inv (R.ofNat (fact t))) * (w ^ (n - t) * ofR (R.inv (R.ofNat (fact (n - t))))) := by
            rw [mul_assoc (ofR (R.inv (R.ofNat (fact t)))),
                ← mul_assoc (ofR (R.inv (R.ofNat (fact (n - t))))) (z ^ t),
                mul_comm (ofR (R.inv (R.ofNat (fact (n - t))))) (z ^ t),
                mul_assoc (z ^ t), ← mul_assoc (ofR (R.inv (R.ofNat (fact t)))),
                mul_comm (ofR (R.inv (R.ofNat (fact t)))) (z ^ t),
                mul_comm (ofR (R.inv (R.ofNat (fact (n - t))))) (w ^ (n - t))]
  exact hgen (n + 1) (Nat.le_refl _)

-- Triangle-sum reindexing identity
theorem csum_triangle (f : Nat → Nat → C) (N : Nat) :
    csum (fun k => csum (fun i => f i (k - i)) (k + 1)) N =
    csum (fun i => csum (fun j => f i j) (N - i)) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [csum_succ, ih]
    have hsplit : csum (fun i => csum (fun j => f i j) (N + 1 - i)) (N + 1) =
                  csum (fun i => csum (fun j => f i j) (N - i)) N +
                  csum (fun i => f i (N - i)) (N + 1) := by
      rw [csum_succ (fun i => csum (fun j => f i j) (N + 1 - i)) N]
      have hlast : csum (fun j => f N j) (N + 1 - N) = f N (N - N) := by
        have h1 : N + 1 - N = 1 := by omega
        rw [h1, Nat.sub_self, csum_succ, csum_zero, zero_add]
      rw [hlast, csum_succ (fun i => f i (N - i)) N, ← add_assoc]
      congr 1
      rw [← csum_add]
      have hgen : ∀ t : Nat, t ≤ N →
          csum (fun i => csum (fun j => f i j) (N + 1 - i)) t =
          csum (fun i => csum (fun j => f i j) (N - i) + f i (N - i)) t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [csum_succ, csum_succ, iht (by omega)]
          congr 1
          have hsub : N + 1 - t = (N - t) + 1 := by omega
          rw [hsub, csum_succ]
      exact hgen N (Nat.le_refl N)
    exact hsplit.symm

theorem rsum_triangle (f : Nat → Nat → R) (N : Nat) :
    rsum (fun k => rsum (fun i => f i (k - i)) (k + 1)) N =
    rsum (fun i => rsum (fun j => f i j) (N - i)) N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [rsum_succ, ih]
    have hsplit : rsum (fun i => rsum (fun j => f i j) (N + 1 - i)) (N + 1) =
                  rsum (fun i => rsum (fun j => f i j) (N - i)) N +
                  rsum (fun i => f i (N - i)) (N + 1) := by
      rw [rsum_succ (fun i => rsum (fun j => f i j) (N + 1 - i)) N]
      have hlast : rsum (fun j => f N j) (N + 1 - N) = f N (N - N) := by
        have h1 : N + 1 - N = 1 := by omega
        rw [h1, Nat.sub_self, rsum_succ, rsum_zero, R.zero_add]
      rw [hlast, rsum_succ (fun i => f i (N - i)) N, ← R.add_assoc]
      congr 1
      rw [← rsum_add]
      have hgen : ∀ t : Nat, t ≤ N →
          rsum (fun i => rsum (fun j => f i j) (N + 1 - i)) t =
          rsum (fun i => rsum (fun j => f i j) (N - i) + f i (N - i)) t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t iht =>
          rw [rsum_succ, rsum_succ, iht (by omega)]
          congr 1
          have hsub : N + 1 - t = (N - t) + 1 := by omega
          rw [hsub, rsum_succ]
      exact hgen N (Nat.le_refl N)
    exact hsplit.symm

theorem cexp_add (z w : C) : cexp (z + w) = cexp z * cexp w := by
  -- First show l1 (expPartial z N * expPartial w N - expPartial (z + w) N) ≤ tail of exp(l1 z + l1 w)
  have hdiff_bound : ∀ N : Nat,
      l1 (expPartial z N * expPartial w N - expPartial (z + w) N) ≤
      rsum (fun k => (l1 z + l1 w) ^ (N + k) * R.inv (R.ofNat (fact (N + k)))) N := by
    intro N
    have hprod : expPartial z N * expPartial w N =
                 csum (fun i => csum (fun j => expTerm z i * expTerm w j) N) N := by
      unfold expPartial
      rw [← csum_mul_right]
      congr 1; funext i; exact (csum_mul_left (expTerm z i) (expTerm w) N).symm
    have hsum : expPartial (z + w) N =
                csum (fun i => csum (fun j => expTerm z i * expTerm w j) (N - i)) N := by
      unfold expPartial
      have h1 : csum (expTerm (z + w)) N =
                csum (fun k => csum (fun i => expTerm z i * expTerm w (k - i)) (k + 1)) N := by
        congr 1; funext k; exact expTerm_add z w k
      exact Eq.trans h1 (csum_triangle (fun i j => expTerm z i * expTerm w j) N)
    have hrem : expPartial z N * expPartial w N - expPartial (z + w) N =
                csum (fun i => csum (fun t => expTerm z i * expTerm w ((N - i) + t)) i) N := by
      rw [hprod, hsum]
      have hsplit : csum (fun i => csum (fun j => expTerm z i * expTerm w j) N) N =
                    csum (fun i => csum (fun j => expTerm z i * expTerm w j) (N - i)) N +
                    csum (fun i => csum (fun t => expTerm z i * expTerm w ((N - i) + t)) i) N := by
        rw [← csum_add]
        have hgen : ∀ m : Nat, m ≤ N →
            csum (fun i => csum (fun j => expTerm z i * expTerm w j) N) m =
            csum (fun i => csum (fun j => expTerm z i * expTerm w j) (N - i) +
                           csum (fun t => expTerm z i * expTerm w ((N - i) + t)) i) m := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [csum_succ, csum_succ, ihm (by omega)]
            congr 1
            have hN : N = (N - m) + m := by omega
            have hsp := csum_split (fun j => expTerm z m * expTerm w j) (N - m) m
            rwa [← hN] at hsp
        exact hgen N (Nat.le_refl N)
      rw [hsplit, sub_eq_add_neg, add_comm (csum _ N), add_assoc, add_neg_cancel, add_zero]
    rw [hrem]
    -- Bound l1 by real sum
    let g : Nat → Nat → R := fun i j =>
      ((l1 z) ^ i * R.inv (R.ofNat (fact i))) * ((l1 w) ^ j * R.inv (R.ofNat (fact j)))
    have hg_nn : ∀ i j, 0 ≤ g i j := fun i j =>
      R.mul_nonneg (R.mul_nonneg (R.pow_nonneg (l1_nonneg z) i) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos i)))))
                   (R.mul_nonneg (R.pow_nonneg (l1_nonneg w) j) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos j)))))
    have hterm_le : ∀ i j, l1 (expTerm z i * expTerm w j) ≤ g i j := fun i j => by
      have s1 := l1_mul_le (expTerm z i) (expTerm w j)
      have s2 := R.mul_le_mul_of_nonneg_right (expTerm_real_bound z i) (l1_nonneg (expTerm w j))
      have s3 := R.mul_le_mul_of_nonneg_left (expTerm_real_bound w j)
        (R.mul_nonneg (R.pow_nonneg (l1_nonneg z) i) (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos i)))))
      exact R.le_trans s1 (R.le_trans s2 s3)
    have h1 : l1 (csum (fun i => csum (fun t => expTerm z i * expTerm w ((N - i) + t)) i) N) ≤
              rsum (fun i => rsum (fun t => g i ((N - i) + t)) i) N := by
      refine R.le_trans (l1_csum_le _ N) (rsum_le_rsum (fun i => ?_) N)
      exact R.le_trans (l1_csum_le _ i) (rsum_le_rsum (fun t => hterm_le i ((N - i) + t)) i)
    -- Show rsum (fun i => rsum (fun t => g i (N - i + t)) i) N ≤ rsum (fun k => (l1 z + l1 w)^(N+k)/(N+k)!) N
    -- Notice: rsum_{i<N} rsum_{j<N-i} g i j + rsum_{i<N} rsum_{t<i} g i (N-i+t) = rsum_{i<N} rsum_{j<N} g i j
    --         ≤ rsum_{i<2N} rsum_{j<2N-i} g i j = rsum_{k<2N} (l1 z + l1 w)^k / k!
    have hbinom_r : ∀ k : Nat, rsum (fun i => g i (k - i)) (k + 1) =
        (l1 z + l1 w) ^ k * R.inv (R.ofNat (fact k)) := by
      intro k
      have hc := congrArg C.re (expTerm_add (ofR (l1 z)) (ofR (l1 w)) k)
      rw [csum_re] at hc
      have hlhs : (expTerm (ofR (l1 z) + ofR (l1 w)) k).re = (l1 z + l1 w) ^ k * R.inv (R.ofNat (fact k)) := by
        rw [← ofR_add]
        have hpow : ∀ t : Nat, (ofR (l1 z + l1 w)) ^ t = ofR ((l1 z + l1 w) ^ t) := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ, iht, ← ofR_mul, R.pow_succ]
        unfold expTerm; rw [hpow k, ← ofR_mul]; rfl
      have hrhs : (fun i => (expTerm (ofR (l1 z)) i * expTerm (ofR (l1 w)) (k - i)).re) =
                  (fun i => g i (k - i)) := by
        funext i
        have hpow : ∀ (x : R) (t : Nat), (ofR x) ^ t = ofR (x ^ t) := fun x t => by
          induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ, iht, ← ofR_mul, R.pow_succ]
        unfold expTerm g
        rw [hpow (l1 z) i, hpow (l1 w) (k - i), ← ofR_mul, ← ofR_mul, ← ofR_mul]; rfl
      rw [hlhs, hrhs] at hc
      exact hc.symm
    have htriN : rsum (fun i => rsum (fun j => g i j) (N - i)) N =
                 rsum (fun k => (l1 z + l1 w) ^ k * R.inv (R.ofNat (fact k))) N := by
      rw [← rsum_triangle]; congr 1; funext k; exact hbinom_r k
    have htri2N : rsum (fun i => rsum (fun j => g i j) (N + N - i)) (N + N) =
                  rsum (fun k => (l1 z + l1 w) ^ k * R.inv (R.ofNat (fact k))) (N + N) := by
      rw [← rsum_triangle]; congr 1; funext k; exact hbinom_r k
    have hle_2N : rsum (fun i => rsum (fun j => g i j) (N - i)) N +
                  rsum (fun i => rsum (fun t => g i ((N - i) + t)) i) N ≤
                  rsum (fun i => rsum (fun j => g i j) (N + N - i)) (N + N) := by
      have hLHS : rsum (fun i => rsum (fun j => g i j) (N - i)) N +
                  rsum (fun i => rsum (fun t => g i ((N - i) + t)) i) N =
                  rsum (fun i => rsum (fun j => g i j) N) N := by
        rw [← rsum_add]
        have hgen : ∀ m : Nat, m ≤ N →
            rsum (fun i => rsum (fun j => g i j) (N - i) + rsum (fun t => g i ((N - i) + t)) i) m =
            rsum (fun i => rsum (fun j => g i j) N) m := by
          intro m hm; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [rsum_succ, rsum_succ, ihm (by omega)]
            congr 1
            have hN : N = (N - m) + m := by omega
            have hsp := rsum_split (fun j => g m j) (N - m) m
            rw [← hN] at hsp
            exact hsp.symm
        exact hgen N (Nat.le_refl N)
      rw [hLHS, rsum_split (fun i => rsum (fun j => g i j) (N + N - i)) N N]
      have htail_nn : 0 ≤ rsum (fun k => rsum (fun j => g (N + k) j) (N + N - (N + k))) N :=
        rsum_nonneg (fun k => rsum_nonneg (fun j => hg_nn (N + k) j) _) N
      have hfirst : rsum (fun i => rsum (fun j => g i j) N) N ≤
                    rsum (fun i => rsum (fun j => g i j) (N + N - i)) N := by
        have hgen : ∀ m : Nat, m ≤ N →
            rsum (fun i => rsum (fun j => g i j) N) m ≤
            rsum (fun i => rsum (fun j => g i j) (N + N - i)) m := by
          intro m hm; induction m with
          | zero => exact R.le_refl 0
          | succ m ihm =>
            rw [rsum_succ, rsum_succ]
            apply R.add_le_add (ihm (by omega))
            have hd : N + N - m = N + (N - m) := by omega
            rw [hd, rsum_split]
            have := R.add_le_add_left (rsum_nonneg (fun k => hg_nn m (N + k)) (N - m)) (rsum (fun j => g m j) N)
            rwa [R.add_zero] at this
        exact hgen N (Nat.le_refl N)
      exact R.le_trans hfirst (by have := R.add_le_add_left htail_nn (rsum (fun i => rsum (fun j => g i j) (N + N - i)) N); rwa [R.add_zero] at this)
    rw [htriN, htri2N, rsum_split (fun k => (l1 z + l1 w) ^ k * R.inv (R.ofNat (fact k))) N N] at hle_2N
    have hcancel := R.add_le_add_left hle_2N (-(rsum (fun k => (l1 z + l1 w) ^ k * R.inv (R.ofNat (fact k))) N))
    rw [← R.add_assoc, R.add_comm (-rsum _ N), R.add_neg_cancel, R.zero_add,
        ← R.add_assoc, R.add_comm (-rsum _ N), R.add_neg_cancel, R.zero_add] at hcancel
    exact R.le_trans h1 hcancel
  -- Now take N → ∞
  have hre_prod : R.Tendsto (fun N => (expPartial z N * expPartial w N).re) (cexp z * cexp w).re := by
    have h1 := R.tendsto_mul (cexp_tendsto z).1 (cexp_tendsto w).1
    have h2 := R.tendsto_neg (R.tendsto_mul (cexp_tendsto z).2 (cexp_tendsto w).2)
    exact R.tendsto_add h1 h2
  have him_prod : R.Tendsto (fun N => (expPartial z N * expPartial w N).im) (cexp z * cexp w).im := by
    have h1 := R.tendsto_mul (cexp_tendsto z).1 (cexp_tendsto w).2
    have h2 := R.tendsto_mul (cexp_tendsto z).2 (cexp_tendsto w).1
    exact R.tendsto_add h1 h2
  have hre_zero : R.Tendsto (fun N => (expPartial z N * expPartial w N).re - (expPartial (z + w) N).re) 0 := by
    intro ε hε
    have hnn : 0 ≤ l1 z + l1 w := by have := R.add_le_add (l1_nonneg z) (l1_nonneg w); rwa [R.add_zero] at this
    obtain ⟨N0, hN0⟩ := exp_tail_bound (l1 z + l1 w) hnn ε hε
    refine ⟨N0, fun N hN => ?_⟩
    rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    have h1 : R.abs ((expPartial z N * expPartial w N - expPartial (z + w) N).re) ≤
              l1 (expPartial z N * expPartial w N - expPartial (z + w) N) := abs_re_le_l1 _
    have h2 := hN0 N (N + N) hN (by omega)
    have hsub : N + N - N = N := by omega
    rw [hsub] at h2
    exact R.lt_of_le_of_lt (R.le_trans h1 (hdiff_bound N)) h2
  have him_zero : R.Tendsto (fun N => (expPartial z N * expPartial w N).im - (expPartial (z + w) N).im) 0 := by
    intro ε hε
    have hnn : 0 ≤ l1 z + l1 w := by have := R.add_le_add (l1_nonneg z) (l1_nonneg w); rwa [R.add_zero] at this
    obtain ⟨N0, hN0⟩ := exp_tail_bound (l1 z + l1 w) hnn ε hε
    refine ⟨N0, fun N hN => ?_⟩
    rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    have h1 : R.abs ((expPartial z N * expPartial w N - expPartial (z + w) N).im) ≤
              l1 (expPartial z N * expPartial w N - expPartial (z + w) N) := abs_im_le_l1 _
    have h2 := hN0 N (N + N) hN (by omega)
    have hsub : N + N - N = N := by omega
    rw [hsub] at h2
    exact R.lt_of_le_of_lt (R.le_trans h1 (hdiff_bound N)) h2
  have hre_eq : (cexp z * cexp w).re - (cexp (z + w)).re = 0 :=
    R.tendsto_unique (R.tendsto_add hre_prod (R.tendsto_neg (cexp_tendsto (z + w)).1)) hre_zero
  have him_eq : (cexp z * cexp w).im - (cexp (z + w)).im = 0 :=
    R.tendsto_unique (R.tendsto_add him_prod (R.tendsto_neg (cexp_tendsto (z + w)).2)) him_zero
  apply ext
  · have h := congrArg (· + (cexp (z + w)).re) hre_eq
    rw [R_sub_add_cancel, R.zero_add] at h; exact h.symm
  · have h := congrArg (· + (cexp (z + w)).im) him_eq
    rw [R_sub_add_cancel, R.zero_add] at h; exact h.symm

/-! ### Section 3c: `cexpI`, `cos`, `sin`, `pi`, and Trigonometric Bounds -/

noncomputable def cexpI (x : R) : C := cexp ⟨0, x⟩
noncomputable def cos (x : R) : R := (cexpI x).re
noncomputable def sin (x : R) : R := (cexpI x).im

theorem cexpI_zero : cexpI 0 = 1 := cexp_zero

theorem cexpI_add (x y : R) : cexpI (x + y) = cexpI x * cexpI y := by
  unfold cexpI
  have h : (⟨0, x + y⟩ : C) = ⟨0, x⟩ + ⟨0, y⟩ := ext (R.add_zero 0).symm rfl
  rw [h, cexp_add]

theorem cexpI_neg (x : R) : cexpI (-x) = conj (cexpI x) := by
  unfold cexpI
  have h : (⟨0, -x⟩ : C) = conj ⟨0, x⟩ := rfl
  rw [h, ← cexp_conj]

theorem normSq_cexpI (x : R) : normSq (cexpI x) = 1 := by
  have h : ofR (normSq (cexpI x)) = 1 := by
    rw [← mul_conj, ← cexpI_neg, ← cexpI_add, R.add_neg_cancel, cexpI_zero]
  exact congrArg C.re h

theorem cexpI_pow (x : R) (m : Nat) : (cexpI x) ^ m = cexpI (R.ofNat m * x) := by
  induction m with
  | zero => rw [pow_zero]; change 1 = cexpI (0 * x); rw [R.zero_mul, cexpI_zero]
  | succ m ih =>
    rw [pow_succ, ih, ← cexpI_add, R.ofNat_add, R.add_mul]
    have h1 : R.ofNat 1 * x = x := R.one_mul x
    rw [h1]

theorem l1_cexpI_le_two (x : R) : l1 (cexpI x) ≤ 2 := by
  have hns : cos x * cos x + sin x * sin x = 1 := normSq_cexpI x
  have hle1 : ∀ t : R, t * t ≤ 1 → R.abs t ≤ 1 := fun t ht => by
    exact Classical.byContradiction fun hnot => by
      have hgt : (1 : R) < R.abs t := R.lt_iff_not_le.mpr hnot
      have h1pos : (0 : R) < 1 := R.ofNat_pos (by omega : 0 < 1)
      have hsq : 1 < R.abs t * R.abs t := by
        have s1 : 1 * 1 < R.abs t * 1 := R.mul_lt_mul_of_pos_right hgt h1pos
        have s2 : R.abs t * 1 < R.abs t * R.abs t := R.mul_lt_mul_of_pos_left hgt (R.lt_trans h1pos hgt)
        rw [R.mul_one] at s1; exact R.lt_trans s1 s2
      have habs_sq : R.abs t * R.abs t = t * t := by
        rw [← R.abs_mul]
        have hnn : 0 ≤ t * t := by
          cases R.le_total 0 t with
          | inl h => exact R.mul_nonneg h h
          | inr h =>
            have hnx : 0 ≤ -t := by rw [← R.neg_zero]; exact R.neg_le_neg h
            have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
        exact R.abs_of_nonneg hnn
      rw [habs_sq] at hsq
      exact (R.lt_iff_not_le.mp hsq) ht
  have hsq_nn : ∀ t : R, 0 ≤ t * t := fun t => by
    cases R.le_total 0 t with
    | inl h => exact R.mul_nonneg h h
    | inr h =>
      have hnx : 0 ≤ -t := by rw [← R.neg_zero]; exact R.neg_le_neg h
      have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
  have hcos1 : R.abs (cos x) ≤ 1 := hle1 (cos x) (by
    have := R.add_le_add_left (hsq_nn (sin x)) (cos x * cos x); rw [R.add_zero, hns] at this; exact this)
  have hsin1 : R.abs (sin x) ≤ 1 := hle1 (sin x) (by
    have := R.add_le_add_left (hsq_nn (cos x)) (sin x * sin x); rw [R.add_zero, R.add_comm, hns] at this; exact this)
  unfold l1
  change R.abs (cos x) + R.abs (sin x) ≤ 2
  have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
  rw [← h11]; exact R.add_le_add hcos1 hsin1

-- Explicit power formula for ⟨0, x⟩^k
theorem imag_pow_even (x : R) (k : Nat) :
    ((⟨0, x⟩ : C) ^ (2 * k)) =
      if k % 2 = 0 then ⟨x ^ (2 * k), 0⟩ else ⟨-(x ^ (2 * k)), 0⟩ := by
  induction k with
  | zero => simp [pow_zero]; rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2, pow_succ, pow_succ, ih]
    have hstep : (⟨0, x⟩ : C) * ⟨0, x⟩ = ⟨-(x * x), 0⟩ := by
      apply ext
      · change 0 * 0 - x * x = -(x * x); rw [R.mul_zero, R.sub_eq_add_neg, R.zero_add]
      · change 0 * x + x * 0 = 0; rw [R.zero_mul, R.mul_zero, R.add_zero]
    rw [mul_assoc, hstep]
    by_cases hk : k % 2 = 0
    · have hk1 : ¬ ((k + 1) % 2 = 0) := by omega
      simp only [hk, hk1, ↓reduceIte]
      apply ext
      · change x ^ (2 * k) * (-(x * x)) - 0 * 0 = -(x ^ (2 * k + 1 + 1))
        rw [R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.mul_neg, ← R.mul_assoc]; rfl
      · change x ^ (2 * k) * 0 + 0 * (-(x * x)) = 0; rw [R.mul_zero, R.zero_mul, R.add_zero]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk, hk1, ↓reduceIte]
      apply ext
      · change (-(x ^ (2 * k))) * (-(x * x)) - 0 * 0 = x ^ (2 * k + 1 + 1)
        rw [R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.neg_mul, R.mul_neg, R.neg_neg, ← R.mul_assoc]; rfl
      · change (-(x ^ (2 * k))) * 0 + 0 * (-(x * x)) = 0; rw [R.mul_zero, R.zero_mul, R.add_zero]

theorem imag_pow_odd (x : R) (k : Nat) :
    ((⟨0, x⟩ : C) ^ (2 * k + 1)) =
      if k % 2 = 0 then ⟨0, x ^ (2 * k + 1)⟩ else ⟨0, -(x ^ (2 * k + 1))⟩ := by
  rw [pow_succ, imag_pow_even]
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte]
    apply ext
    · change x ^ (2 * k) * 0 - 0 * x = 0; rw [R.mul_zero, R.zero_mul, R.sub_self]
    · change x ^ (2 * k) * x + 0 * 0 = x ^ (2 * k + 1); rw [R.mul_zero, R.add_zero]; rfl
  · simp only [hk, ↓reduceIte]
    apply ext
    · change (-(x ^ (2 * k))) * 0 - 0 * x = 0; rw [R.mul_zero, R.zero_mul, R.sub_self]
    · change (-(x ^ (2 * k))) * x + 0 * 0 = -(x ^ (2 * k + 1)); rw [R.mul_zero, R.add_zero, R.neg_mul]; rfl

-- Bound |cexpI x - 1|_1 ≤ 2 * |x| for |x| ≤ 1
theorem l1_cexpI_sub_one_le {x : R} (hx : R.abs x ≤ 1) : l1 (cexpI x - 1) ≤ 2 * R.abs x := by
  have hpart : ∀ N : Nat, 1 ≤ N → l1 (expPartial ⟨0, x⟩ N - 1) ≤ 2 * R.abs x := by
    intro N hN
    have hN1 : N = 1 + (N - 1) := by omega
    have hterm0 : expTerm ⟨0, x⟩ 0 = 1 := by
      unfold expTerm; rw [pow_zero, one_mul]
      change ofR (R.inv 1) = 1
      have h1 : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_ne_one.symm; rwa [R.one_mul] at this
      rw [h1]; rfl
    have hdiff : expPartial ⟨0, x⟩ N - 1 = csum (fun k => expTerm ⟨0, x⟩ (1 + k)) (N - 1) := by
      unfold expPartial
      have hsp : csum (expTerm ⟨0, x⟩) N = csum (expTerm ⟨0, x⟩) 1 + csum (fun k => expTerm ⟨0, x⟩ (1 + k)) (N - 1) := by
        rw [← csum_split, ← hN1]
      rw [hsp, csum_succ, csum_zero, zero_add, hterm0, sub_eq_add_neg, add_comm 1, add_assoc, add_neg_cancel, add_zero]
    rw [hdiff]
    have hl1_x : l1 ⟨0, x⟩ = R.abs x := by unfold l1; rw [R.abs_zero, R.zero_add]
    have hterm_bd : ∀ k : Nat, l1 (expTerm ⟨0, x⟩ (1 + k)) ≤ R.abs x * ((1 : R) / 2) ^ k := by
      intro k
      have h1 := expTerm_real_bound ⟨0, x⟩ (1 + k)
      rw [hl1_x] at h1
      -- |x|^(1+k) / (1+k)! ≤ |x| * (1/2)^k because |x| ≤ 1 and 2^k ≤ (1+k)!
      have hfact_ge : ∀ t : Nat, 2 ^ t ≤ fact (1 + t) := by
        intro t; induction t with
        | zero => exact Nat.le_refl 1
        | succ t iht =>
          have h1 : 1 + (t + 1) = (1 + t) + 1 := by omega
          rw [h1]
          have hf : fact ((1 + t) + 1) = (t + 2) * fact (1 + t) := by
            have : fact ((1 + t) + 1) = ((1 + t) + 1) * fact (1 + t) := rfl
            rw [this]; congr 1; omega
          rw [hf, Nat.pow_succ]
          have : 2 * fact (1 + t) ≤ (t + 2) * fact (1 + t) := Nat.mul_le_mul_right _ (by omega)
          omega
      have h1pow : ∀ t : Nat, (1 : R) ^ t = 1 := fun t => by
        induction t with | zero => rfl | succ t iht => rw [R.pow_succ, iht, R.mul_one]
      have hxpow : (R.abs x) ^ (1 + k) ≤ R.abs x := by
        rw [R.pow_add, R.pow_succ, R.pow_zero, R.one_mul]
        have hk1 : (R.abs x) ^ k ≤ 1 := by
          have := R.pow_le_pow (R.abs_nonneg x) hx k
          rwa [h1pow k] at this
        have := R.mul_le_mul_of_nonneg_left hk1 (R.abs_nonneg x); rwa [R.mul_one] at this
      have hpow2_all : ∀ t : Nat, ((1 : R) / 2) ^ t = R.inv (R.ofNat (2 ^ t)) := fun t => by
        induction t with
        | zero =>
          rw [R.pow_zero]
          have h1 : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_ne_one.symm; rwa [R.one_mul] at this
          exact h1.symm
        | succ t iht =>
          rw [R.pow_succ, iht, Nat.pow_succ, R.ofNat_mul]
          change R.inv (R.ofNat (2 ^ t)) * (1 * R.inv 2) = R.inv (R.ofNat (2 ^ t) * R.ofNat 2)
          rw [R.one_mul]
          have hp1 := R.ofNat_pos (by have := Nat.one_le_two_pow (n := t); omega : 0 < 2 ^ t)
          have hp2 : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
          have h1 : (R.ofNat (2 ^ t) * 2) * (R.inv (R.ofNat (2 ^ t)) * R.inv 2) = 1 := by
            rw [R.mul_assoc (R.ofNat (2 ^ t)) 2, ← R.mul_assoc 2 (R.inv (R.ofNat (2 ^ t))) (R.inv 2),
                R.mul_comm 2 (R.inv (R.ofNat (2 ^ t))), R.mul_assoc (R.inv (R.ofNat (2 ^ t))) 2 (R.inv 2),
                R.mul_inv_cancel hp2.2.symm, R.mul_one, R.mul_inv_cancel hp1.2.symm]
          have h2 := congrArg (fun u => R.inv (R.ofNat (2 ^ t) * 2) * u) h1
          rw [← R.mul_assoc, R.mul_comm (R.inv (R.ofNat (2 ^ t) * 2)),
              R.mul_inv_cancel (R.mul_pos hp1 hp2).2.symm, R.one_mul, R.mul_one] at h2
          exact h2
      have hinv_le : R.inv (R.ofNat (fact (1 + k))) ≤ ((1 : R) / 2) ^ k := by
        rw [hpow2_all k]
        have hp1 := R.ofNat_pos (by have := Nat.one_le_two_pow (n := k); omega : 0 < 2 ^ k)
        have hp2 := R.ofNat_pos (fact_pos (1 + k))
        have hle := R.ofNat_le_ofNat (hfact_ge k)
        have s1 := R.mul_le_mul_of_nonneg_left hle (R.le_of_lt (R.inv_pos hp2))
        rw [R.mul_comm (R.inv (R.ofNat (fact (1 + k)))) (R.ofNat (fact (1 + k))), R.mul_inv_cancel hp2.2.symm] at s1
        have s2 := R.mul_le_mul_of_nonneg_right s1 (R.le_of_lt (R.inv_pos hp1))
        rw [R.mul_assoc, R.mul_inv_cancel hp1.2.symm, R.mul_one, R.one_mul] at s2
        exact s2
      have s1 := R.mul_le_mul_of_nonneg_right hxpow (R.le_of_lt (R.inv_pos (R.ofNat_pos (fact_pos (1 + k)))))
      have s2 := R.mul_le_mul_of_nonneg_left hinv_le (R.abs_nonneg x)
      exact R.le_trans h1 (R.le_trans s1 s2)
    have s1 := R.le_trans (l1_csum_le _ (N - 1)) (rsum_le_rsum hterm_bd (N - 1))
    rw [rsum_mul_left] at s1
    exact R.le_trans s1 (by rw [R.mul_comm 2]; exact R.mul_le_mul_of_nonneg_left (rsum_geom_half (N - 1)) (R.abs_nonneg x))
  -- Take N → ∞ using Tendsto
  have htre : R.Tendsto (fun N => R.abs ((expPartial ⟨0, x⟩ N).re - 1)) (R.abs (cos x - 1)) := by
    intro ε hε
    obtain ⟨N, hN⟩ := (cexp_tendsto ⟨0, x⟩).1 ε hε
    refine ⟨N, fun n hn => ?_⟩
    have htri : R.abs (R.abs ((expPartial ⟨0, x⟩ n).re - 1) - R.abs (cos x - 1)) ≤
                R.abs ((expPartial ⟨0, x⟩ n).re - cos x) := by
      rw [R.abs_le_iff]
      constructor
      · have s1 : R.abs (cos x - 1) ≤ R.abs ((expPartial ⟨0, x⟩ n).re - 1) + R.abs ((expPartial ⟨0, x⟩ n).re - cos x) := by
          rw [R.abs_sub_comm (expPartial ⟨0, x⟩ n).re (cos x)]
          have heq : cos x - 1 = (cos x - (expPartial ⟨0, x⟩ n).re) + ((expPartial ⟨0, x⟩ n).re - 1) := by
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
                ← R.add_assoc (-(expPartial ⟨0, x⟩ n).re) (expPartial ⟨0, x⟩ n).re (-1),
                R.add_comm (-(expPartial ⟨0, x⟩ n).re), R.add_neg_cancel, R.zero_add]
          rw [heq, R.add_comm (R.abs ((expPartial ⟨0, x⟩ n).re - 1))]
          exact R.abs_add_le _ _
        have s2 := R.add_le_add_left s1 (-R.abs (cos x - 1) + -R.abs ((expPartial ⟨0, x⟩ n).re - cos x))
        have e1 : -R.abs (cos x - 1) + -R.abs ((expPartial ⟨0, x⟩ n).re - cos x) + R.abs (cos x - 1) =
                  -R.abs ((expPartial ⟨0, x⟩ n).re - cos x) := by
          rw [R.add_comm (-R.abs (cos x - 1)), R.add_assoc, R.add_comm (-R.abs (cos x - 1)), R.add_neg_cancel, R.add_zero]
        have e2 : -R.abs (cos x - 1) + -R.abs ((expPartial ⟨0, x⟩ n).re - cos x) +
                  (R.abs ((expPartial ⟨0, x⟩ n).re - 1) + R.abs ((expPartial ⟨0, x⟩ n).re - cos x)) =
                  R.abs ((expPartial ⟨0, x⟩ n).re - 1) - R.abs (cos x - 1) := by
          rw [R.add_assoc (-R.abs (cos x - 1)), R.add_comm (R.abs ((expPartial ⟨0, x⟩ n).re - 1)),
              ← R.add_assoc (-R.abs ((expPartial ⟨0, x⟩ n).re - cos x)), R.add_comm (-R.abs ((expPartial ⟨0, x⟩ n).re - cos x)),
              R.add_neg_cancel, R.zero_add, R.add_comm]
          rfl
        rwa [e1, e2] at s2
      · have s1 : R.abs ((expPartial ⟨0, x⟩ n).re - 1) ≤ R.abs ((expPartial ⟨0, x⟩ n).re - cos x) + R.abs (cos x - 1) := by
          have heq : (expPartial ⟨0, x⟩ n).re - 1 = ((expPartial ⟨0, x⟩ n).re - cos x) + (cos x - 1) := by
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
                ← R.add_assoc (-cos x) (cos x) (-1), R.add_comm (-cos x), R.add_neg_cancel, R.zero_add]
          rw [heq]; exact R.abs_add_le _ _
        have s2 := R.add_le_add_left s1 (-R.abs (cos x - 1))
        rw [R.add_comm (-R.abs (cos x - 1)) (R.abs ((expPartial ⟨0, x⟩ n).re - 1)),
            R.add_comm (-R.abs (cos x - 1)), R.add_assoc, R.add_neg_cancel, R.add_zero] at s2
        exact s2
    exact R.lt_of_le_of_lt htri (hN n hn)
  have htim : R.Tendsto (fun N => R.abs (expPartial ⟨0, x⟩ N).im) (R.abs (sin x)) := by
    intro ε hε
    obtain ⟨N, hN⟩ := (cexp_tendsto ⟨0, x⟩).2 ε hε
    refine ⟨N, fun n hn => ?_⟩
    have htri : R.abs (R.abs (expPartial ⟨0, x⟩ n).im - R.abs (sin x)) ≤
                R.abs ((expPartial ⟨0, x⟩ n).im - sin x) := by
      rw [R.abs_le_iff]
      constructor
      · have s1 : R.abs (sin x) ≤ R.abs (expPartial ⟨0, x⟩ n).im + R.abs ((expPartial ⟨0, x⟩ n).im - sin x) := by
          rw [R.abs_sub_comm (expPartial ⟨0, x⟩ n).im (sin x)]
          have heq : sin x = (sin x - (expPartial ⟨0, x⟩ n).im) + (expPartial ⟨0, x⟩ n).im := by
            rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(expPartial ⟨0, x⟩ n).im), R.add_neg_cancel, R.add_zero]
          have h := R.abs_add_le (sin x - (expPartial ⟨0, x⟩ n).im) (expPartial ⟨0, x⟩ n).im
          rw [← heq, R.add_comm (R.abs (sin x - (expPartial ⟨0, x⟩ n).im))] at h
          exact h
        have s2 := R.add_le_add_left s1 (-R.abs (sin x) + -R.abs ((expPartial ⟨0, x⟩ n).im - sin x))
        have e1 : -R.abs (sin x) + -R.abs ((expPartial ⟨0, x⟩ n).im - sin x) + R.abs (sin x) =
                  -R.abs ((expPartial ⟨0, x⟩ n).im - sin x) := by
          rw [R.add_comm (-R.abs (sin x)), R.add_assoc, R.add_comm (-R.abs (sin x)), R.add_neg_cancel, R.add_zero]
        have e2 : -R.abs (sin x) + -R.abs ((expPartial ⟨0, x⟩ n).im - sin x) +
                  (R.abs (expPartial ⟨0, x⟩ n).im + R.abs ((expPartial ⟨0, x⟩ n).im - sin x)) =
                  R.abs (expPartial ⟨0, x⟩ n).im - R.abs (sin x) := by
          rw [R.add_assoc (-R.abs (sin x)), R.add_comm (R.abs (expPartial ⟨0, x⟩ n).im),
              ← R.add_assoc (-R.abs ((expPartial ⟨0, x⟩ n).im - sin x)),
              R.add_comm (-R.abs ((expPartial ⟨0, x⟩ n).im - sin x)),
              R.add_neg_cancel, R.zero_add, R.add_comm, R.sub_eq_add_neg]
        rwa [e1, e2] at s2
      · have s1 : R.abs (expPartial ⟨0, x⟩ n).im ≤ R.abs ((expPartial ⟨0, x⟩ n).im - sin x) + R.abs (sin x) := by
          have heq : (expPartial ⟨0, x⟩ n).im = ((expPartial ⟨0, x⟩ n).im - sin x) + sin x := by
            rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-sin x), R.add_neg_cancel, R.add_zero]
          have h := R.abs_add_le ((expPartial ⟨0, x⟩ n).im - sin x) (sin x)
          rwa [← heq] at h
        have s2 := R.add_le_add_left s1 (-R.abs (sin x))
        rw [R.add_comm (-R.abs (sin x)) (R.abs (expPartial ⟨0, x⟩ n).im),
            R.add_comm (-R.abs (sin x)), R.add_assoc, R.add_neg_cancel, R.add_zero] at s2
        exact s2
    exact R.lt_of_le_of_lt htri (hN n hn)
  have ht_sum := R.tendsto_add htre htim
  have hgoal : R.abs (cos x - 1) + R.abs (sin x) ≤ 2 * R.abs x :=
    R.tendsto_le_of_le ht_sum ⟨1, fun n hn => by
      have hp := hpart n hn
      unfold l1 at hp
      have him : (expPartial ⟨0, x⟩ n - 1).im = (expPartial ⟨0, x⟩ n).im := by
        change (expPartial ⟨0, x⟩ n).im + -(0 : R) = _; rw [R.neg_zero, R.add_zero]
      rwa [him] at hp⟩
  unfold l1
  have him : (cexpI x - 1).im = sin x := by
    change sin x + -(0 : R) = sin x; rw [R.neg_zero, R.add_zero]
  rwa [him]

theorem cos_continuous (x : R) :
    ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ y : R, R.abs (y - x) < δ → R.abs (cos y - cos x) < ε := by
  intro ε hε
  have h4pos : (0 : R) < 4 := R.ofNat_pos (by omega : 0 < 4)
  have h1pos : (0 : R) < 1 := R.ofNat_pos (by omega : 0 < 1)
  -- Take δ = min 1 (ε / 4)
  let δ := open Classical in if 1 ≤ ε * R.inv 4 then (1 : R) else ε * R.inv 4
  have hδpos : 0 < δ := by
    dsimp only [δ]; split
    · exact h1pos
    · exact R.mul_pos hε (R.inv_pos h4pos)
  have hδle1 : δ ≤ 1 := by
    dsimp only [δ]; split
    · exact R.le_refl 1
    · rename_i h; exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  have hδleε4 : δ ≤ ε * R.inv 4 := by
    dsimp only [δ]; split
    · assumption
    · exact R.le_refl _
  refine ⟨δ, hδpos, fun y hy => ?_⟩
  have hyx1 : R.abs (y - x) ≤ 1 := R.le_trans (R.le_of_lt hy) hδle1
  have hdiff : cexpI y - cexpI x = cexpI x * (cexpI (y - x) - 1) := by
    rw [sub_eq_add_neg (cexpI (y - x)) 1, mul_add, mul_neg, mul_one, ← cexpI_add,
        R.add_comm x (y - x), R_sub_add_cancel, sub_eq_add_neg]
  have h1 : R.abs (cos y - cos x) ≤ l1 (cexpI y - cexpI x) := abs_re_le_l1 (cexpI y - cexpI x)
  rw [hdiff] at h1
  have h2 := R.le_trans h1 (l1_mul_le (cexpI x) (cexpI (y - x) - 1))
  have h3 := R.le_trans h2 (R.mul_le_mul_of_nonneg_right (l1_cexpI_le_two x) (l1_nonneg _))
  have h4 := R.le_trans h3 (R.mul_le_mul_of_nonneg_left (l1_cexpI_sub_one_le hyx1) (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))))
  have h22 : (2 : R) * (2 * R.abs (y - x)) = 4 * R.abs (y - x) := by
    rw [← R.mul_assoc]; exact congrArg (· * R.abs (y - x)) (R.ofNat_mul 2 2).symm
  rw [h22] at h4
  have h5 : 4 * R.abs (y - x) < 4 * δ := R.mul_lt_mul_of_pos_left hy h4pos
  have h6 : 4 * δ ≤ ε := by
    have := R.mul_le_mul_of_nonneg_left hδleε4 (R.le_of_lt h4pos)
    rw [R.mul_comm ε, ← R.mul_assoc, R.mul_inv_cancel h4pos.2.symm, R.one_mul] at this
    exact this
  exact R.lt_of_le_of_lt h4 (R.lt_of_lt_of_le h5 h6)

/-! ### Section 3d: Alternating-Series Bounds, `halfPi`, and `pi` -/

noncomputable def cosTerm (x : R) (k : Nat) : R :=
  let t := x ^ (2 * k) * R.inv (R.ofNat (fact (2 * k)))
  if k % 2 = 0 then t else -t

noncomputable def sinTerm (x : R) (k : Nat) : R :=
  let t := x ^ (2 * k + 1) * R.inv (R.ofNat (fact (2 * k + 1)))
  if k % 2 = 0 then t else -t

theorem expPartial_even_re (x : R) (m : Nat) :
    (expPartial ⟨0, x⟩ (2 * m)).re = rsum (cosTerm x) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    unfold expPartial at ih ⊢
    rw [h2, csum_succ, csum_succ, rsum_succ, ← ih]
    change ((csum (expTerm ⟨0, x⟩) (2 * m)).re + (expTerm ⟨0, x⟩ (2 * m)).re) + (expTerm ⟨0, x⟩ (2 * m + 1)).re =
           (csum (expTerm ⟨0, x⟩) (2 * m)).re + cosTerm x m
    have hodd : (expTerm ⟨0, x⟩ (2 * m + 1)).re = 0 := by
      unfold expTerm
      rw [imag_pow_odd]
      by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte]
      · change 0 * R.inv (R.ofNat (fact (2 * m + 1))) - x ^ (2 * m + 1) * 0 = 0
        rw [R.zero_mul, R.mul_zero, R.sub_self]
      · change 0 * R.inv (R.ofNat (fact (2 * m + 1))) - (-(x ^ (2 * m + 1))) * 0 = 0
        rw [R.zero_mul, R.mul_zero, R.sub_self]
    have heven : (expTerm ⟨0, x⟩ (2 * m)).re = cosTerm x m := by
      unfold expTerm cosTerm
      rw [imag_pow_even]
      by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte]
      · change x ^ (2 * m) * R.inv (R.ofNat (fact (2 * m))) - 0 * 0 = _
        rw [R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
      · change (-(x ^ (2 * m))) * R.inv (R.ofNat (fact (2 * m))) - 0 * 0 = _
        rw [R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero, R.neg_mul]
    rw [hodd, R.add_zero, heven]

theorem expPartial_even_im (x : R) (m : Nat) :
    (expPartial ⟨0, x⟩ (2 * m)).im = rsum (sinTerm x) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    unfold expPartial at ih ⊢
    rw [h2, csum_succ, csum_succ, rsum_succ, ← ih]
    change ((csum (expTerm ⟨0, x⟩) (2 * m)).im + (expTerm ⟨0, x⟩ (2 * m)).im) + (expTerm ⟨0, x⟩ (2 * m + 1)).im =
           (csum (expTerm ⟨0, x⟩) (2 * m)).im + sinTerm x m
    have heven : (expTerm ⟨0, x⟩ (2 * m)).im = 0 := by
      unfold expTerm
      rw [imag_pow_even]
      by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte]
      · change x ^ (2 * m) * 0 + 0 * R.inv (R.ofNat (fact (2 * m))) = 0
        rw [R.mul_zero, R.zero_mul, R.add_zero]
      · change (-(x ^ (2 * m))) * 0 + 0 * R.inv (R.ofNat (fact (2 * m))) = 0
        rw [R.mul_zero, R.zero_mul, R.add_zero]
    have hodd : (expTerm ⟨0, x⟩ (2 * m + 1)).im = sinTerm x m := by
      unfold expTerm sinTerm
      rw [imag_pow_odd]
      by_cases hm : m % 2 = 0 <;> simp only [hm, ↓reduceIte]
      · change 0 * 0 + x ^ (2 * m + 1) * R.inv (R.ofNat (fact (2 * m + 1))) = _
        rw [R.mul_zero, R.zero_add]
      · change 0 * 0 + (-(x ^ (2 * m + 1))) * R.inv (R.ofNat (fact (2 * m + 1))) = _
        rw [R.mul_zero, R.zero_add, R.neg_mul]
    rw [heven, R.add_zero, hodd]

theorem cosTerm_pair_nonneg {x : R} (hx : R.abs x ≤ 2) (j : Nat) (hj : 1 ≤ j) :
    0 ≤ cosTerm x (2 * j) + cosTerm x (2 * j + 1) := by
  unfold cosTerm
  have he : (2 * j) % 2 = 0 := by omega
  have ho : ¬ ((2 * j + 1) % 2 = 0) := by omega
  simp only [he, ho, ↓reduceIte]
  -- Need x^(4j+2)/(4j+2)! ≤ x^(4j)/(4j)!
  have hx2 : x * x ≤ 4 := by
    have hsq : x * x = R.abs x * R.abs x := by
      rw [← R.abs_mul]
      have hnn : 0 ≤ x * x := by
        cases R.le_total 0 x with
        | inl h => exact R.mul_nonneg h h
        | inr h =>
          have hnx : 0 ≤ -x := by rw [← R.neg_zero]; exact R.neg_le_neg h
          have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
      exact (R.abs_of_nonneg hnn).symm
    rw [hsq]
    have h22 : (2 : R) * 2 = 4 := (R.ofNat_mul 2 2).symm
    rw [← h22]
    exact R.le_trans (R.mul_le_mul_of_nonneg_right hx (R.abs_nonneg x))
      (R.mul_le_mul_of_nonneg_left hx (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))))
  have hfact : fact (2 * (2 * j + 1)) = ((4 * j + 2) * (4 * j + 1)) * fact (2 * (2 * j)) := by
    have h1 : 2 * (2 * j + 1) = (4 * j + 1) + 1 := by omega
    have h2 : 4 * j + 1 = 2 * (2 * j) + 1 := by omega
    rw [h1]
    have f1 : fact ((4 * j + 1) + 1) = (4 * j + 2) * fact (4 * j + 1) := rfl
    rw [f1, h2]
    have f2 : fact (2 * (2 * j) + 1) = (4 * j + 1) * fact (2 * (2 * j)) := by
      have : fact (2 * (2 * j) + 1) = (2 * (2 * j) + 1) * fact (2 * (2 * j)) := rfl
      rw [this]; exact congrArg (· * fact (2 * (2 * j))) (by omega)
    rw [f2, ← Nat.mul_assoc]
    exact congrArg (· * fact (2 * (2 * j))) (by grind)
  have hden_ge : (4 : R) ≤ R.ofNat ((4 * j + 2) * (4 * j + 1)) := by
    apply R.ofNat_le_ofNat
    have : 4 ≤ 4 * j + 2 := by omega
    have : 1 ≤ 4 * j + 1 := by omega
    exact Nat.le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hx2_le : x * x ≤ R.ofNat ((4 * j + 2) * (4 * j + 1)) := R.le_trans hx2 hden_ge
  have hpow_even_nn : 0 ≤ x ^ (2 * (2 * j)) := by
    have hmul : 2 * (2 * j) = 2 * (2 * j) := rfl
    have hsq_nn : 0 ≤ x * x := by
      cases R.le_total 0 x with
      | inl h => exact R.mul_nonneg h h
      | inr h =>
        have hnx : 0 ≤ -x := by rw [← R.neg_zero]; exact R.neg_le_neg h
        have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    have hev : ∀ k : Nat, x ^ (2 * k) = (x * x) ^ k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [h2, R.pow_succ, R.pow_succ, ih, R.pow_succ, R.mul_assoc]
    rw [hev (2 * j)]
    exact R.pow_nonneg hsq_nn (2 * j)
  have hpow2 : x ^ (2 * (2 * j + 1)) = x ^ (2 * (2 * j)) * (x * x) := by
    have h2 : 2 * (2 * j + 1) = 2 * (2 * j) + 1 + 1 := by omega
    rw [h2, R.pow_succ, R.pow_succ, R.mul_assoc]
  have hle : x ^ (2 * (2 * j + 1)) * R.inv (R.ofNat (fact (2 * (2 * j + 1)))) ≤
             x ^ (2 * (2 * j)) * R.inv (R.ofNat (fact (2 * (2 * j)))) := by
    have hfp1 := R.ofNat_pos (fact_pos (2 * (2 * j)))
    have hfp2 := R.ofNat_pos (fact_pos (2 * (2 * j + 1)))
    have h1 : x ^ (2 * (2 * j + 1)) * R.ofNat (fact (2 * (2 * j))) ≤
              x ^ (2 * (2 * j)) * R.ofNat (fact (2 * (2 * j + 1))) := by
      rw [hpow2, hfact, R.ofNat_mul, R.mul_assoc (x ^ (2 * (2 * j))),
          R.mul_comm (x * x), ← R.mul_assoc (x ^ (2 * (2 * j))),
          R.mul_comm (R.ofNat ((4 * j + 2) * (4 * j + 1))), ← R.mul_assoc (x ^ (2 * (2 * j)))]
      exact R.mul_le_mul_of_nonneg_left hx2_le (R.mul_nonneg hpow_even_nn (R.le_of_lt hfp1))
    have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos hfp1))
    rw [R.mul_assoc (x ^ (2 * (2 * j + 1))), R.mul_inv_cancel hfp1.2.symm, R.mul_one] at h2
    have h3 := R.mul_le_mul_of_nonneg_right h2 (R.le_of_lt (R.inv_pos hfp2))
    rw [R.mul_assoc (x ^ (2 * (2 * j))),
        R.mul_comm (R.ofNat (fact (2 * (2 * j + 1)))) (R.inv (R.ofNat (fact (2 * (2 * j))))),
        R.mul_assoc (x ^ (2 * (2 * j))),
        R.mul_assoc (R.inv (R.ofNat (fact (2 * (2 * j))))),
        R.mul_inv_cancel hfp2.2.symm, R.mul_one] at h3
    exact h3
  have hsub := R.add_le_add_left hle (-(x ^ (2 * (2 * j + 1)) * R.inv (R.ofNat (fact (2 * (2 * j + 1))))))
  rw [R.add_comm (-(_ * _)), R.add_neg_cancel, R.add_comm (-(_ * _))] at hsub
  exact hsub

theorem sinTerm_pair_nonneg {x : R} (h0 : 0 ≤ x) (h2 : x ≤ 2) (j : Nat) (hj : 1 ≤ j) :
    0 ≤ sinTerm x (2 * j) + sinTerm x (2 * j + 1) := by
  unfold sinTerm
  have he : (2 * j) % 2 = 0 := by omega
  have ho : ¬ ((2 * j + 1) % 2 = 0) := by omega
  simp only [he, ho, ↓reduceIte]
  have hx2 : x * x ≤ 4 := by
    have h22 : (2 : R) * 2 = 4 := (R.ofNat_mul 2 2).symm
    rw [← h22]
    exact R.le_trans (R.mul_le_mul_of_nonneg_right h2 h0)
      (R.mul_le_mul_of_nonneg_left h2 (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))))
  have hfact : fact (2 * (2 * j + 1) + 1) = ((4 * j + 3) * (4 * j + 2)) * fact (2 * (2 * j) + 1) := by
    have h1 : 2 * (2 * j + 1) + 1 = (4 * j + 2) + 1 := by omega
    have h2 : 4 * j + 2 = (2 * (2 * j) + 1) + 1 := by omega
    rw [h1]
    have f1 : fact ((4 * j + 2) + 1) = (4 * j + 3) * fact (4 * j + 2) := rfl
    rw [f1, h2]
    have f2 : fact ((2 * (2 * j) + 1) + 1) = (4 * j + 2) * fact (2 * (2 * j) + 1) := by
      have : fact ((2 * (2 * j) + 1) + 1) = ((2 * (2 * j) + 1) + 1) * fact (2 * (2 * j) + 1) := rfl
      rw [this]; exact congrArg (· * fact (2 * (2 * j) + 1)) (by omega)
    rw [f2, ← Nat.mul_assoc]
    exact congrArg (· * fact (2 * (2 * j) + 1)) (by grind)
  have hx2_le : x * x ≤ R.ofNat ((4 * j + 3) * (4 * j + 2)) :=
    R.le_trans hx2 (R.ofNat_le_ofNat (Nat.le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))))
  have hpow2 : x ^ (2 * (2 * j + 1) + 1) = x ^ (2 * (2 * j) + 1) * (x * x) := by
    have h2 : 2 * (2 * j + 1) + 1 = (2 * (2 * j) + 1) + 1 + 1 := by omega
    rw [h2, R.pow_succ, R.pow_succ, R.mul_assoc]
  have hle : x ^ (2 * (2 * j + 1) + 1) * R.inv (R.ofNat (fact (2 * (2 * j + 1) + 1))) ≤
             x ^ (2 * (2 * j) + 1) * R.inv (R.ofNat (fact (2 * (2 * j) + 1))) := by
    have hfp1 := R.ofNat_pos (fact_pos (2 * (2 * j) + 1))
    have hfp2 := R.ofNat_pos (fact_pos (2 * (2 * j + 1) + 1))
    have h1 : x ^ (2 * (2 * j + 1) + 1) * R.ofNat (fact (2 * (2 * j) + 1)) ≤
              x ^ (2 * (2 * j) + 1) * R.ofNat (fact (2 * (2 * j + 1) + 1)) := by
      rw [hpow2, hfact, R.ofNat_mul, R.mul_assoc (x ^ (2 * (2 * j) + 1)),
          R.mul_comm (x * x), ← R.mul_assoc (x ^ (2 * (2 * j) + 1)),
          R.mul_comm (R.ofNat ((4 * j + 3) * (4 * j + 2))), ← R.mul_assoc (x ^ (2 * (2 * j) + 1))]
      exact R.mul_le_mul_of_nonneg_left hx2_le (R.mul_nonneg (R.pow_nonneg h0 _) (R.le_of_lt hfp1))
    have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos hfp1))
    rw [R.mul_assoc (x ^ (2 * (2 * j + 1) + 1)), R.mul_inv_cancel hfp1.2.symm, R.mul_one] at h2
    have h3 := R.mul_le_mul_of_nonneg_right h2 (R.le_of_lt (R.inv_pos hfp2))
    rw [R.mul_assoc (x ^ (2 * (2 * j) + 1)),
        R.mul_comm (R.ofNat (fact (2 * (2 * j + 1) + 1))) (R.inv (R.ofNat (fact (2 * (2 * j) + 1)))),
        R.mul_assoc (x ^ (2 * (2 * j) + 1)),
        R.mul_assoc (R.inv (R.ofNat (fact (2 * (2 * j) + 1)))),
        R.mul_inv_cancel hfp2.2.symm, R.mul_one] at h3
    exact h3
  have hsub := R.add_le_add_left hle (-(x ^ (2 * (2 * j + 1) + 1) * R.inv (R.ofNat (fact (2 * (2 * j + 1) + 1)))))
  rw [R.add_comm (-(_ * _)), R.add_neg_cancel, R.add_comm (-(_ * _))] at hsub
  exact hsub

theorem cosTerm_pair_nonpos {x : R} (hx : R.abs x ≤ 2) (j : Nat) (hj : 1 ≤ j) :
    cosTerm x (2 * j + 1) + cosTerm x (2 * j + 2) ≤ 0 := by
  -- Identical proof: x^(4j+4)/(4j+4)! ≤ x^(4j+2)/(4j+2)!
  unfold cosTerm
  have ho : ¬ ((2 * j + 1) % 2 = 0) := by omega
  have he : (2 * j + 2) % 2 = 0 := by omega
  simp only [ho, he, ↓reduceIte]
  have hx2 : x * x ≤ 4 := by
    have hsq : x * x = R.abs x * R.abs x := by
      rw [← R.abs_mul]
      have hnn : 0 ≤ x * x := by
        cases R.le_total 0 x with
        | inl h => exact R.mul_nonneg h h
        | inr h =>
          have hnx : 0 ≤ -x := by rw [← R.neg_zero]; exact R.neg_le_neg h
          have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
      exact (R.abs_of_nonneg hnn).symm
    rw [hsq]
    have h22 : (2 : R) * 2 = 4 := (R.ofNat_mul 2 2).symm
    rw [← h22]
    exact R.le_trans (R.mul_le_mul_of_nonneg_right hx (R.abs_nonneg x))
      (R.mul_le_mul_of_nonneg_left hx (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))))
  have hfact : fact (2 * (2 * j + 2)) = ((4 * j + 4) * (4 * j + 3)) * fact (2 * (2 * j + 1)) := by
    have h1 : 2 * (2 * j + 2) = (4 * j + 3) + 1 := by omega
    have h2 : 4 * j + 3 = 2 * (2 * j + 1) + 1 := by omega
    rw [h1]
    have f1 : fact ((4 * j + 3) + 1) = (4 * j + 4) * fact (4 * j + 3) := rfl
    rw [f1, h2]
    have f2 : fact (2 * (2 * j + 1) + 1) = (4 * j + 3) * fact (2 * (2 * j + 1)) := by
      have : fact (2 * (2 * j + 1) + 1) = (2 * (2 * j + 1) + 1) * fact (2 * (2 * j + 1)) := rfl
      rw [this]; exact congrArg (· * fact (2 * (2 * j + 1))) (by omega)
    rw [f2, ← Nat.mul_assoc]
    exact congrArg (· * fact (2 * (2 * j + 1))) (by grind)
  have hx2_le : x * x ≤ R.ofNat ((4 * j + 4) * (4 * j + 3)) :=
    R.le_trans hx2 (R.ofNat_le_ofNat (Nat.le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))))
  have hpow_even_nn : 0 ≤ x ^ (2 * (2 * j + 1)) := by
    have hsq_nn : 0 ≤ x * x := by
      cases R.le_total 0 x with
      | inl h => exact R.mul_nonneg h h
      | inr h =>
        have hnx : 0 ≤ -x := by rw [← R.neg_zero]; exact R.neg_le_neg h
        have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    have hev : ∀ k : Nat, x ^ (2 * k) = (x * x) ^ k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [h2, R.pow_succ, R.pow_succ, ih, R.pow_succ, R.mul_assoc]
    rw [hev (2 * j + 1)]
    exact R.pow_nonneg hsq_nn (2 * j + 1)
  have hpow2 : x ^ (2 * (2 * j + 2)) = x ^ (2 * (2 * j + 1)) * (x * x) := by
    have h2 : 2 * (2 * j + 2) = 2 * (2 * j + 1) + 1 + 1 := by omega
    rw [h2, R.pow_succ, R.pow_succ, R.mul_assoc]
  have hle : x ^ (2 * (2 * j + 2)) * R.inv (R.ofNat (fact (2 * (2 * j + 2)))) ≤
             x ^ (2 * (2 * j + 1)) * R.inv (R.ofNat (fact (2 * (2 * j + 1)))) := by
    have hfp1 := R.ofNat_pos (fact_pos (2 * (2 * j + 1)))
    have hfp2 := R.ofNat_pos (fact_pos (2 * (2 * j + 2)))
    have h1 : x ^ (2 * (2 * j + 2)) * R.ofNat (fact (2 * (2 * j + 1))) ≤
              x ^ (2 * (2 * j + 1)) * R.ofNat (fact (2 * (2 * j + 2))) := by
      rw [hpow2, hfact, R.ofNat_mul, R.mul_assoc (x ^ (2 * (2 * j + 1))),
          R.mul_comm (x * x), ← R.mul_assoc (x ^ (2 * (2 * j + 1))),
          R.mul_comm (R.ofNat ((4 * j + 4) * (4 * j + 3))), ← R.mul_assoc (x ^ (2 * (2 * j + 1)))]
      exact R.mul_le_mul_of_nonneg_left hx2_le (R.mul_nonneg hpow_even_nn (R.le_of_lt hfp1))
    have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos hfp1))
    rw [R.mul_assoc (x ^ (2 * (2 * j + 2))), R.mul_inv_cancel hfp1.2.symm, R.mul_one] at h2
    have h3 := R.mul_le_mul_of_nonneg_right h2 (R.le_of_lt (R.inv_pos hfp2))
    rw [R.mul_assoc (x ^ (2 * (2 * j + 1))),
        R.mul_comm (R.ofNat (fact (2 * (2 * j + 2)))) (R.inv (R.ofNat (fact (2 * (2 * j + 1))))),
        R.mul_assoc (x ^ (2 * (2 * j + 1))),
        R.mul_assoc (R.inv (R.ofNat (fact (2 * (2 * j + 1))))),
        R.mul_inv_cancel hfp2.2.symm, R.mul_one] at h3
    exact h3
  have hsub := R.add_le_add_left hle (-(x ^ (2 * (2 * j + 1)) * R.inv (R.ofNat (fact (2 * (2 * j + 1))))))
  rw [R.add_comm (-(x ^ (2 * (2 * j + 1)) * R.inv (R.ofNat (fact (2 * (2 * j + 1)))))) (x ^ (2 * (2 * j + 1)) * R.inv (R.ofNat (fact (2 * (2 * j + 1))))),
      R.add_neg_cancel] at hsub
  exact hsub

-- Subsequence limit helper
theorem tendsto_subseq {f : Nat → R} {L : R} (hf : R.Tendsto f L) (g : Nat → Nat)
    (hg : ∀ n, n ≤ g n) : R.Tendsto (fun n => f (g n)) L := fun ε hε => by
  obtain ⟨N, hN⟩ := hf ε hε
  exact ⟨N, fun n hn => hN (g n) (Nat.le_trans hn (hg n))⟩

theorem cos_ge_partial_even {x : R} (hx : R.abs x ≤ 2) (k : Nat) (hk : 1 ≤ k) :
    rsum (cosTerm x) (2 * k) ≤ cos x := by
  have hsub : R.Tendsto (fun m => rsum (cosTerm x) (2 * k + 2 * m)) (cos x) := by
    have h1 := tendsto_subseq (cexp_tendsto ⟨0, x⟩).1 (fun m => 2 * (2 * k + 2 * m)) (fun m => by omega)
    have heq : (fun m => (expPartial ⟨0, x⟩ (2 * (2 * k + 2 * m))).re) =
               (fun m => rsum (cosTerm x) (2 * k + 2 * m)) :=
      funext fun m => expPartial_even_re x (2 * k + 2 * m)
    rwa [heq] at h1
  apply R.tendsto_ge_of_ge hsub
  refine ⟨0, fun m _ => ?_⟩
  induction m with
  | zero => rw [Nat.mul_zero, Nat.add_zero]; exact R.le_refl _
  | succ m ih =>
    have hidx : 2 * k + 2 * (m + 1) = (2 * k + 2 * m) + 1 + 1 := by omega
    rw [hidx, rsum_succ, rsum_succ, R.add_assoc]
    have hpair : 0 ≤ cosTerm x (2 * (k + m)) + cosTerm x (2 * (k + m) + 1) :=
      cosTerm_pair_nonneg hx (k + m) (by omega)
    have e1 : 2 * k + 2 * m = 2 * (k + m) := by omega
    rw [e1]
    have ih' : rsum (cosTerm x) (2 * k) ≤ rsum (cosTerm x) (2 * (k + m)) := by rw [← e1]; exact ih (by omega)
    have := R.add_le_add ih' hpair
    rwa [R.add_zero] at this

theorem cos_le_partial_odd {x : R} (hx : R.abs x ≤ 2) (k : Nat) (hk : 1 ≤ k) :
    cos x ≤ rsum (cosTerm x) (2 * k + 1) := by
  have hsub : R.Tendsto (fun m => rsum (cosTerm x) ((2 * k + 1) + 2 * m)) (cos x) := by
    have h1 := tendsto_subseq (cexp_tendsto ⟨0, x⟩).1 (fun m => 2 * ((2 * k + 1) + 2 * m)) (fun m => by omega)
    have heq : (fun m => (expPartial ⟨0, x⟩ (2 * ((2 * k + 1) + 2 * m))).re) =
               (fun m => rsum (cosTerm x) ((2 * k + 1) + 2 * m)) :=
      funext fun m => expPartial_even_re x ((2 * k + 1) + 2 * m)
    rwa [heq] at h1
  apply R.tendsto_le_of_le hsub
  refine ⟨0, fun m _ => ?_⟩
  induction m with
  | zero => rw [Nat.mul_zero, Nat.add_zero]; exact R.le_refl _
  | succ m ih =>
    have hidx : (2 * k + 1) + 2 * (m + 1) = ((2 * k + 1) + 2 * m) + 1 + 1 := by omega
    rw [hidx, rsum_succ, rsum_succ, R.add_assoc]
    have hpair : cosTerm x (2 * (k + m) + 1) + cosTerm x (2 * (k + m) + 2) ≤ 0 :=
      cosTerm_pair_nonpos hx (k + m) (by omega)
    have e1 : (2 * k + 1) + 2 * m = 2 * (k + m) + 1 := by omega
    rw [e1]
    have e2 : (2 * (k + m) + 1) + 1 = 2 * (k + m) + 2 := by omega
    rw [e2]
    have ih' : rsum (cosTerm x) (2 * (k + m) + 1) ≤ rsum (cosTerm x) (2 * k + 1) := by rw [← e1]; exact ih (by omega)
    have := R.add_le_add ih' hpair
    rwa [R.add_zero] at this

theorem sin_ge_partial_even {x : R} (h0 : 0 ≤ x) (h2 : x ≤ 2) (k : Nat) (hk : 1 ≤ k) :
    rsum (sinTerm x) (2 * k) ≤ sin x := by
  have hsub : R.Tendsto (fun m => rsum (sinTerm x) (2 * k + 2 * m)) (sin x) := by
    have h1 := tendsto_subseq (cexp_tendsto ⟨0, x⟩).2 (fun m => 2 * (2 * k + 2 * m)) (fun m => by omega)
    have heq : (fun m => (expPartial ⟨0, x⟩ (2 * (2 * k + 2 * m))).im) =
               (fun m => rsum (sinTerm x) (2 * k + 2 * m)) :=
      funext fun m => expPartial_even_im x (2 * k + 2 * m)
    rwa [heq] at h1
  apply R.tendsto_ge_of_ge hsub
  refine ⟨0, fun m _ => ?_⟩
  induction m with
  | zero => rw [Nat.mul_zero, Nat.add_zero]; exact R.le_refl _
  | succ m ih =>
    have hidx : 2 * k + 2 * (m + 1) = (2 * k + 2 * m) + 1 + 1 := by omega
    rw [hidx, rsum_succ, rsum_succ, R.add_assoc]
    have hpair : 0 ≤ sinTerm x (2 * (k + m)) + sinTerm x (2 * (k + m) + 1) :=
      sinTerm_pair_nonneg h0 h2 (k + m) (by omega)
    have e1 : 2 * k + 2 * m = 2 * (k + m) := by omega
    rw [e1]
    have ih' : rsum (sinTerm x) (2 * k) ≤ rsum (sinTerm x) (2 * (k + m)) := by rw [← e1]; exact ih (by omega)
    have := R.add_le_add ih' hpair
    rwa [R.add_zero] at this

theorem cos_ge_one_sub_half_sq {x : R} (hx : R.abs x ≤ 2) :
    1 - x * x * R.inv 2 ≤ cos x := by
  have h := cos_ge_partial_even hx 1 (Nat.le_refl 1)
  have hsum : rsum (cosTerm x) 2 = 1 - x * x * R.inv 2 := by
    rw [rsum_succ, rsum_succ, rsum_zero, R.zero_add]
    unfold cosTerm
    simp only [Nat.zero_mod, ↓reduceIte]
    have h1m : ¬ (1 % 2 = 0) := by omega
    simp only [h1m, ↓reduceIte]
    have h0 : x ^ 0 * R.inv (R.ofNat (fact 0)) = 1 := by
      rw [R.pow_zero, R.one_mul]
      have h1 : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_ne_one.symm; rwa [R.one_mul] at this
      exact h1
    have h2 : x ^ 2 = x * x := by rw [R.pow_succ, R.pow_succ, R.pow_zero, R.one_mul]
    rw [h0, h2]; rfl
  rwa [hsum] at h

theorem sin_ge_sub_cube {x : R} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    x - x * x * x * R.inv 6 ≤ sin x := by
  have h := sin_ge_partial_even h0 h2 1 (Nat.le_refl 1)
  have hsum : rsum (sinTerm x) 2 = x - x * x * x * R.inv 6 := by
    rw [rsum_succ, rsum_succ, rsum_zero, R.zero_add]
    unfold sinTerm
    simp only [Nat.zero_mod, ↓reduceIte]
    have h1m : ¬ (1 % 2 = 0) := by omega
    simp only [h1m, ↓reduceIte]
    have h1 : x ^ 1 * R.inv (R.ofNat (fact 1)) = x := by
      rw [R.pow_succ, R.pow_zero, R.one_mul]
      have hf1 : R.ofNat (fact 1) = 1 := rfl
      have hi : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_ne_one.symm; rwa [R.one_mul] at this
      rw [hf1, hi, R.mul_one]
    have h3 : x ^ 3 = x * x * x := by rw [R.pow_succ, R.pow_succ, R.pow_succ, R.pow_zero, R.one_mul]
    rw [h1, h3]; rfl
  rwa [hsum] at h

-- Helper: ofQ preserves pow and inv for positive rationals
theorem R_ofQ_pow (q : Q) (n : Nat) : R.ofQ q ^ n = R.ofQ (Nat.rec (1 : Q) (fun _ acc => acc * q) n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R.pow_succ, ih, R.ofQ_mul]

theorem R_ofQ_inv_ofNat (n : Nat) (hn : 0 < n) : R.inv (R.ofNat n) = R.ofQ (Q.mk 1 n hn) := by
  have hpos := R.ofNat_pos hn
  have hmul : R.ofNat n * R.ofQ (Q.mk 1 n hn) = 1 := by
    change R.ofQ (Q.ofNat n) * R.ofQ (Q.mk 1 n hn) = R.ofQ 1
    rw [← R.ofQ_mul]
    exact congrArg R.ofQ (Quotient.sound (by
      change ((n : Int) * 1) * 1 = 1 * ((1 * n : Nat) : Int); omega))
  have h := congrArg (R.inv (R.ofNat n) * ·) hmul
  rw [← R.mul_assoc, R.mul_comm (R.inv (R.ofNat n)), R.mul_inv_cancel hpos.2.symm, R.one_mul, R.mul_one] at h
  exact h.symm

-- Helper: exact rational evaluation of cosTerm
theorem cos_three_halves_pos : 0 < cos (R.ofQ (Q.mk 3 2 (by omega))) := by
  let xq : Q := Q.mk 3 2 (by omega)
  let x : R := R.ofQ xq
  have hx0 : 0 ≤ x := R.ofQ_le (by change (0 : Int) * 2 ≤ 3 * 1; omega)
  have hx2 : R.abs x ≤ 2 := by
    rw [R.abs_of_nonneg hx0]
    exact R.ofQ_le (by change (3 : Int) * 1 ≤ 2 * 2; omega)
  have hge := cos_ge_partial_even hx2 2 (by omega)
  -- rsum (cosTerm x) 4 = 1 - (9/4)/2 + (81/16)/24 - (729/64)/720 = 359/5120 > 0
  have hval : rsum (cosTerm x) 4 = R.ofQ (Q.mk 359 5120 (by omega)) := by
    rw [rsum_succ, rsum_succ, rsum_succ, rsum_succ, rsum_zero, R.zero_add]
    unfold cosTerm
    have m0 : 0 % 2 = 0 := rfl
    have m1 : ¬ (1 % 2 = 0) := by omega
    have m2 : 2 % 2 = 0 := rfl
    have m3 : ¬ (3 % 2 = 0) := by omega
    simp only [m0, m1, ↓reduceIte]
    rw [R_ofQ_pow, R_ofQ_pow, R_ofQ_pow, R_ofQ_pow,
        R_ofQ_inv_ofNat (fact 0) (fact_pos 0),
        R_ofQ_inv_ofNat (fact 2) (fact_pos 2),
        R_ofQ_inv_ofNat (fact 4) (fact_pos 4),
        R_ofQ_inv_ofNat (fact 6) (fact_pos 6)]
    simp only [← R.ofQ_mul, ← R.ofQ_neg, ← R.ofQ_add]
    exact congrArg R.ofQ (Quotient.sound (by
      change _ = _
      decide))
  rw [hval] at hge
  exact R.lt_of_lt_of_le (R.ofQ_lt ⟨by change (0 : Int) * 5120 ≤ 359 * 1; omega, by
    intro h; have := Quotient.exact h; change (0 : Int) * 5120 = 359 * 1 at this; omega⟩) hge

theorem cos_eight_fifths_neg : cos (R.ofQ (Q.mk 8 5 (by omega))) < 0 := by
  let xq : Q := Q.mk 8 5 (by omega)
  let x : R := R.ofQ xq
  have hx0 : 0 ≤ x := R.ofQ_le (by change (0 : Int) * 5 ≤ 8 * 1; omega)
  have hx2 : R.abs x ≤ 2 := by
    rw [R.abs_of_nonneg hx0]
    exact R.ofQ_le (by change (8 : Int) * 1 ≤ 2 * 5; omega)
  have hle := cos_le_partial_odd hx2 2 (by omega)
  -- rsum (cosTerm x) 5 = -459424384 / 15750000000 < 0
  have hval : rsum (cosTerm x) 5 = R.ofQ (Q.mk (-459424384) 15750000000 (by omega)) := by
    rw [rsum_succ, rsum_succ, rsum_succ, rsum_succ, rsum_succ, rsum_zero, R.zero_add]
    unfold cosTerm
    have m0 : 0 % 2 = 0 := rfl
    have m1 : ¬ (1 % 2 = 0) := by omega
    have m2 : 2 % 2 = 0 := rfl
    have m3 : ¬ (3 % 2 = 0) := by omega
    have m4 : 4 % 2 = 0 := rfl
    simp only [m0, m1, ↓reduceIte]
    rw [R_ofQ_pow, R_ofQ_pow, R_ofQ_pow, R_ofQ_pow, R_ofQ_pow,
        R_ofQ_inv_ofNat (fact 0) (fact_pos 0),
        R_ofQ_inv_ofNat (fact 2) (fact_pos 2),
        R_ofQ_inv_ofNat (fact 4) (fact_pos 4),
        R_ofQ_inv_ofNat (fact 6) (fact_pos 6),
        R_ofQ_inv_ofNat (fact 8) (fact_pos 8)]
    simp only [← R.ofQ_mul, ← R.ofQ_neg, ← R.ofQ_add]
    exact congrArg R.ofQ (Quotient.sound (by
      change _ = _
      decide))
  rw [hval] at hle
  exact R.lt_of_le_of_lt hle (R.ofQ_lt ⟨by change (-459424384 : Int) * 1 ≤ 0 * 15750000000; omega, by
    intro h; have := Quotient.exact h; change (-459424384 : Int) * 1 = 0 * 15750000000 at this; omega⟩)

theorem exists_halfPi :
    ∃ c : R, R.ofQ (Q.mk 3 2 (by omega)) ≤ c ∧ c ≤ R.ofQ (Q.mk 8 5 (by omega)) ∧ cos c = 0 :=
  R.ivt (R.ofQ_le (by change (3 : Int) * 5 ≤ 8 * 2; omega))
    (fun x _ _ => cos_continuous x)
    (R.le_of_lt cos_three_halves_pos)
    (R.le_of_lt cos_eight_fifths_neg)

noncomputable def halfPi : R := Classical.choose exists_halfPi
theorem halfPi_ge : R.ofQ (Q.mk 3 2 (by omega)) ≤ halfPi := (Classical.choose_spec exists_halfPi).1
theorem halfPi_le : halfPi ≤ R.ofQ (Q.mk 8 5 (by omega)) := (Classical.choose_spec exists_halfPi).2.1
theorem cos_halfPi : cos halfPi = 0 := (Classical.choose_spec exists_halfPi).2.2

theorem sin_halfPi : sin halfPi = 1 := by
  have h0 : 0 ≤ halfPi := R.le_trans (R.ofQ_le (by change (0 : Int) * 2 ≤ 3 * 1; omega)) halfPi_ge
  have h2 : halfPi ≤ 2 := R.le_trans halfPi_le (R.ofQ_le (by change (8 : Int) * 1 ≤ 2 * 5; omega))
  have hsin_pos : 0 < sin halfPi := by
    have hge := sin_ge_sub_cube h0 h2
    -- halfPi ≥ 3/2, halfPi^3 / 6 ≤ (8/5)^3 / 6 = 512 / 750 < 1 < 3/2
    have hcube : halfPi * halfPi * halfPi * R.inv 6 ≤ R.ofQ (Q.mk 512 750 (by omega)) := by
      have h85 : halfPi ≤ R.ofQ (Q.mk 8 5 (by omega)) := halfPi_le
      have h85_0 : (0 : R) ≤ R.ofQ (Q.mk 8 5 (by omega)) := R.ofQ_le (by change (0 : Int) * 5 ≤ 8 * 1; omega)
      have hsq : halfPi * halfPi ≤ R.ofQ (Q.mk 8 5 (by omega)) * R.ofQ (Q.mk 8 5 (by omega)) :=
        R.le_trans (R.mul_le_mul_of_nonneg_right h85 h0) (R.mul_le_mul_of_nonneg_left h85 h85_0)
      have hcu : halfPi * halfPi * halfPi ≤
                 R.ofQ (Q.mk 8 5 (by omega)) * R.ofQ (Q.mk 8 5 (by omega)) * R.ofQ (Q.mk 8 5 (by omega)) :=
        R.le_trans (R.mul_le_mul_of_nonneg_right hsq h0)
          (R.mul_le_mul_of_nonneg_left h85 (R.mul_nonneg h85_0 h85_0))
      have h6pos : (0 : R) < 6 := R.ofNat_pos (by omega : 0 < 6)
      have hm := R.mul_le_mul_of_nonneg_right hcu (R.le_of_lt (R.inv_pos h6pos))
      have hinv6 : R.inv (6 : R) = R.ofQ (Q.mk 1 6 (by omega)) := R_ofQ_inv_ofNat 6 (by omega)
      rw [hinv6]
      rw [hinv6] at hm
      simp only [← R.ofQ_mul] at hm
      have heq : R.ofQ (Q.mk 8 5 (by omega) * Q.mk 8 5 (by omega) * Q.mk 8 5 (by omega) * Q.mk 1 6 (by omega)) =
                 R.ofQ (Q.mk 512 750 (by omega)) :=
        congrArg R.ofQ (Quotient.sound (by decide))
      rwa [heq] at hm
    have hdiff : R.ofQ (Q.mk 3 2 (by omega)) - R.ofQ (Q.mk 512 750 (by omega)) ≤ halfPi - halfPi * halfPi * halfPi * R.inv 6 :=
      R.add_le_add halfPi_ge (R.neg_le_neg hcube)
    have hpos : (0 : R) < R.ofQ (Q.mk 3 2 (by omega)) - R.ofQ (Q.mk 512 750 (by omega)) := by
      rw [← R.ofQ_sub]
      exact R.ofQ_lt ⟨by change (0 : Int) * _ ≤ _ * 1; decide, by
        intro h; have := Quotient.exact h; exact absurd this (by decide)⟩
    exact R.lt_of_lt_of_le hpos (R.le_trans hdiff hge)
  have hsq : sin halfPi * sin halfPi = 1 := by
    have hns : cos halfPi * cos halfPi + sin halfPi * sin halfPi = 1 := normSq_cexpI halfPi
    rwa [cos_halfPi, R.mul_zero, R.zero_add] at hns
  -- (sin halfPi - 1) * (sin halfPi + 1) = 0 and sin halfPi + 1 > 0
  have hfac : (sin halfPi - 1) * (sin halfPi + 1) = 0 := by
    rw [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.mul_one, R.neg_mul, R.one_mul, R.neg_add,
        R.add_assoc (sin halfPi * sin halfPi), ← R.add_assoc (sin halfPi) (-sin halfPi) (-1),
        R.add_neg_cancel, R.zero_add, hsq, R.add_neg_cancel]
  have hsum_pos : 0 < sin halfPi + 1 := by
    have := R.add_lt_add hsin_pos (R.ofNat_pos (by omega : 0 < 1)); rwa [R.add_zero] at this
  have hsub0 : sin halfPi - 1 = 0 := by
    have h := congrArg (· * R.inv (sin halfPi + 1)) hfac
    rw [R.mul_assoc, R.mul_inv_cancel hsum_pos.2.symm, R.mul_one, R.zero_mul] at h
    exact h
  have h := congrArg (· + 1) hsub0
  rwa [R_sub_add_cancel, R.zero_add] at h

theorem cexpI_halfPi : cexpI halfPi = I := ext cos_halfPi sin_halfPi

noncomputable def pi : R := 2 * halfPi

theorem pi_ge : 3 ≤ pi := by
  unfold pi
  have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
  have h := R.mul_le_mul_of_nonneg_left halfPi_ge (R.le_of_lt h2pos)
  have heq : (2 : R) * R.ofQ (Q.mk 3 2 (by omega)) = 3 := by
    change R.ofQ 2 * R.ofQ (Q.mk 3 2 (by omega)) = R.ofQ 3
    rw [← R.ofQ_mul]
    exact congrArg R.ofQ (Quotient.sound (by decide))
  rwa [heq] at h

theorem pi_le : pi ≤ R.ofQ (Q.mk 16 5 (by omega)) := by
  unfold pi
  have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
  have h := R.mul_le_mul_of_nonneg_left halfPi_le (R.le_of_lt h2pos)
  have heq : (2 : R) * R.ofQ (Q.mk 8 5 (by omega)) = R.ofQ (Q.mk 16 5 (by omega)) := by
    change R.ofQ 2 * R.ofQ (Q.mk 8 5 (by omega)) = R.ofQ (Q.mk 16 5 (by omega))
    rw [← R.ofQ_mul]
    exact congrArg R.ofQ (Quotient.sound (by decide))
  rwa [heq] at h

theorem pi_pos : 0 < pi := R.lt_of_lt_of_le (R.ofNat_pos (by omega : 0 < 3)) pi_ge

theorem cexpI_pi : cexpI pi = -1 := by
  unfold pi
  have h2 : (2 : R) * halfPi = halfPi + halfPi := by
    have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
    rw [← h11, R.add_mul, R.one_mul]
  rw [h2, cexpI_add, cexpI_halfPi]
  apply ext
  · change 0 * 0 - 1 * 1 = -1; rw [R.mul_zero, R.mul_one, R.sub_eq_add_neg, R.zero_add]
  · change 0 * 1 + 1 * 0 = -0; rw [R.mul_zero, R.zero_mul, R.add_zero, R.neg_zero]

theorem cexpI_two_pi : cexpI (2 * pi) = 1 := by
  have h2 : (2 : R) * pi = pi + pi := by
    have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
    rw [← h11, R.add_mul, R.one_mul]
  rw [h2, cexpI_add, cexpI_pi, neg_mul, mul_neg, neg_neg, mul_one]

theorem sin_pos_of_pos_lt_pi {x : R} (h0 : 0 < x) (hpi : x < pi) : 0 < sin x := by
  -- Helper for 0 < t ≤ halfPi: sin t ≥ t * (1 - t^2 / 6) > 0 since t ≤ 8/5 < 2
  have hhalf : ∀ t : R, 0 < t → t ≤ halfPi → 0 < sin t := fun t ht0 hth => by
    have ht2 : t ≤ 2 := R.le_trans hth (R.le_trans halfPi_le (R.ofQ_le (by change (8 : Int) * 1 ≤ 2 * 5; omega)))
    have hge := sin_ge_sub_cube (R.le_of_lt ht0) ht2
    have hsq : t * t ≤ 4 := by
      have h22 : (2 : R) * 2 = 4 := (R.ofNat_mul 2 2).symm
      rw [← h22]
      exact R.le_trans (R.mul_le_mul_of_nonneg_right ht2 (R.le_of_lt ht0))
        (R.mul_le_mul_of_nonneg_left ht2 (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))))
    have hfac : t - t * t * t * R.inv 6 = t * (1 - t * t * R.inv 6) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.mul_add, R.mul_one, R.mul_neg,
          R.mul_assoc t t t, R.mul_assoc t (t * t) (R.inv 6)]
    have hpos2 : 0 < 1 - t * t * R.inv 6 := by
      have h46 : t * t * R.inv 6 ≤ R.ofQ (Q.mk 4 6 (by omega)) := by
        have h6pos : (0 : R) < 6 := R.ofNat_pos (by omega : 0 < 6)
        have hm := R.mul_le_mul_of_nonneg_right hsq (R.le_of_lt (R.inv_pos h6pos))
        have hinv6 : R.inv (6 : R) = R.ofQ (Q.mk 1 6 (by omega)) := R_ofQ_inv_ofNat 6 (by omega)
        rw [hinv6]
        rw [hinv6] at hm
        have heq : (4 : R) * R.ofQ (Q.mk 1 6 (by omega)) = R.ofQ (Q.mk 4 6 (by omega)) := by
          change R.ofQ 4 * R.ofQ (Q.mk 1 6 (by omega)) = _; rw [← R.ofQ_mul]
          exact congrArg R.ofQ (Quotient.sound (by decide))
        rwa [heq] at hm
      have hlt : R.ofQ (Q.mk 4 6 (by omega)) < 1 := R.ofQ_lt ⟨by change (4 : Int) * 1 ≤ 1 * 6; omega, by
        intro h; have := Quotient.exact h; change (4 : Int) * 1 = 1 * 6 at this; omega⟩
      have hsub := R.add_lt_add_left (R.lt_of_le_of_lt h46 hlt) (-(t * t * R.inv 6))
      rwa [R.add_comm (-(_ * _)) (_ * _), R.add_neg_cancel, R.add_comm (-(_ * _)) 1] at hsub
    rw [hfac] at hge
    exact R.lt_of_lt_of_le (R.mul_pos ht0 hpos2) hge
  cases R.le_total x halfPi with
  | inl h => exact hhalf x h0 h
  | inr h =>
    -- sin x = sin (pi - x), and 0 < pi - x ≤ halfPi
    have hsym : sin (pi - x) = sin x := by
      have hce : cexpI (pi - x) = -conj (cexpI x) := by
        rw [R.sub_eq_add_neg, cexpI_add, cexpI_pi, cexpI_neg, neg_mul, one_mul]
      have him := congrArg C.im hce
      change sin (pi - x) = -(-sin x) at him
      rwa [R.neg_neg] at him
    rw [← hsym]
    have hpos : 0 < pi - x := by
      have := R.add_lt_add_left hpi (-x)
      rwa [R.add_comm (-x) x, R.add_neg_cancel, R.add_comm (-x) pi] at this
    have hle : pi - x ≤ halfPi := by
      have h2 : pi = halfPi + halfPi := by
        unfold pi
        have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
        rw [← h11, R.add_mul, R.one_mul]
      rw [h2, R.sub_eq_add_neg, R.add_assoc]
      have hneg : halfPi + -x ≤ 0 := by
        have := R.add_le_add_left h (-x); rwa [R.add_comm (-x) x, R.add_neg_cancel, R.add_comm (-x)] at this
      have := R.add_le_add_left hneg halfPi; rwa [R.add_zero] at this
    exact hhalf (pi - x) hpos hle

theorem cexpI_ne_one_of_pos_lt_pi {x : R} (h0 : 0 < x) (hpi : x < pi) : cexpI x ≠ 1 := fun h => by
  have him : sin x = 0 := congrArg C.im h
  exact (sin_pos_of_pos_lt_pi h0 hpi).2 him.symm

-- Bounds needed for Map 2 (oscillating orbits)
theorem cos_ge_half_of_le_eighth {α : R} (h0 : 0 ≤ α) (h1 : α ≤ R.ofQ (Q.mk 1 8 (by omega))) :
    R.ofQ (Q.mk 1 2 (by omega)) ≤ cos (2 * pi * α) := by
  have h2pi_nn : 0 ≤ 2 * pi := R.mul_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))) (R.le_of_lt pi_pos)
  have h0x : 0 ≤ 2 * pi * α := R.mul_nonneg h2pi_nn h0
  have h2pi_le : 2 * pi ≤ R.ofQ (Q.mk 32 5 (by omega)) := by
    have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
    have hm := R.mul_le_mul_of_nonneg_left pi_le (R.le_of_lt h2pos)
    have heq : (2 : R) * R.ofQ (Q.mk 16 5 (by omega)) = R.ofQ (Q.mk 32 5 (by omega)) := by
      change R.ofQ 2 * R.ofQ (Q.mk 16 5 (by omega)) = R.ofQ (Q.mk 32 5 (by omega))
      rw [← R.ofQ_mul]
      exact congrArg R.ofQ (Quotient.sound (by decide))
    rwa [heq] at hm
  have hx_le : 2 * pi * α ≤ R.ofQ (Q.mk 4 5 (by omega)) := by
    have s1 := R.mul_le_mul_of_nonneg_right h2pi_le h0
    have h32_nn : (0 : R) ≤ R.ofQ (Q.mk 32 5 (by omega)) := R.ofQ_le (by change (0 : Int) * 5 ≤ 32 * 1; omega)
    have s2 := R.mul_le_mul_of_nonneg_left h1 h32_nn
    have heq : R.ofQ (Q.mk 32 5 (by omega)) * R.ofQ (Q.mk 1 8 (by omega)) = R.ofQ (Q.mk 4 5 (by omega)) := by
      rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
    rw [heq] at s2
    exact R.le_trans s1 s2
  have hx2 : R.abs (2 * pi * α) ≤ 2 := by
    rw [R.abs_of_nonneg h0x]
    exact R.le_trans hx_le (R.ofQ_le (by change (4 : Int) * 1 ≤ 2 * 5; omega))
  have hge := cos_ge_one_sub_half_sq hx2
  have hsq : (2 * pi * α) * (2 * pi * α) * R.inv 2 ≤ R.ofQ (Q.mk 8 25 (by omega)) := by
    have h45_nn : (0 : R) ≤ R.ofQ (Q.mk 4 5 (by omega)) := R.ofQ_le (by change (0 : Int) * 5 ≤ 4 * 1; omega)
    have s := R.le_trans (R.mul_le_mul_of_nonneg_right hx_le h0x) (R.mul_le_mul_of_nonneg_left hx_le h45_nn)
    have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
    have hm := R.mul_le_mul_of_nonneg_right s (R.le_of_lt (R.inv_pos h2pos))
    have hinv2 : R.inv (2 : R) = R.ofQ (Q.mk 1 2 (by omega)) := R_ofQ_inv_ofNat 2 (by omega)
    rw [hinv2]
    rw [hinv2] at hm
    simp only [← R.ofQ_mul] at hm
    have heq : R.ofQ (Q.mk 4 5 (by omega) * Q.mk 4 5 (by omega) * Q.mk 1 2 (by omega)) = R.ofQ (Q.mk 8 25 (by omega)) :=
      congrArg R.ofQ (Quotient.sound (by decide))
    rwa [heq] at hm
  have hhalf : R.ofQ (Q.mk 1 2 (by omega)) ≤ 1 - (2 * pi * α) * (2 * pi * α) * R.inv 2 := by
    have h1 : R.ofQ (Q.mk 1 2 (by omega)) ≤ 1 - R.ofQ (Q.mk 8 25 (by omega)) := by
      change R.ofQ (Q.mk 1 2 (by omega)) ≤ R.ofQ 1 - R.ofQ (Q.mk 8 25 (by omega))
      rw [← R.ofQ_sub]; exact R.ofQ_le (by change QRep.le _ _; decide)
    exact R.le_trans h1 (R.add_le_add_left (R.neg_le_neg hsq) 1)
  exact R.le_trans hhalf hge

theorem cos_le_neg_quarter {α : R}
    (h1 : R.ofQ (Q.mk 5 16 (by omega)) ≤ α) (h2 : α ≤ R.ofQ (Q.mk 11 16 (by omega))) :
    cos (2 * pi * α) ≤ R.ofQ (Q.mk (-1) 4 (by omega)) := by
  let t := 2 * pi * α - pi
  have hcos_shift : cos (2 * pi * α) = -cos t := by
    have hce : cexpI (2 * pi * α) = -cexpI t := by
      have heq : 2 * pi * α = pi + t := by
        dsimp only [t]; rw [R.add_comm, R_sub_add_cancel]
      rw [heq, cexpI_add, cexpI_pi, neg_mul, one_mul]
    exact congrArg C.re hce
  rw [hcos_shift]
  have ht_abs : R.abs t ≤ R.ofQ (Q.mk 6 5 (by omega)) := by
    have hteq : t = 2 * pi * (α - R.ofQ (Q.mk 1 2 (by omega))) := by
      dsimp only [t]
      rw [R.sub_eq_add_neg α, R.mul_add, R.mul_neg]
      have hhalf : 2 * pi * R.ofQ (Q.mk 1 2 (by omega)) = pi := by
        rw [R.mul_comm 2 pi, R.mul_assoc]
        have h2h : (2 : R) * R.ofQ (Q.mk 1 2 (by omega)) = 1 := by
          change R.ofQ 2 * R.ofQ (Q.mk 1 2 (by omega)) = R.ofQ 1
          rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
        rw [h2h, R.mul_one]
      rw [hhalf]; rfl
    rw [hteq, R.abs_mul]
    have h2pi_nn : 0 ≤ 2 * pi := R.mul_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))) (R.le_of_lt pi_pos)
    rw [R.abs_of_nonneg h2pi_nn]
    have h2pi_le : 2 * pi ≤ R.ofQ (Q.mk 32 5 (by omega)) := by
      have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
      have hm := R.mul_le_mul_of_nonneg_left pi_le (R.le_of_lt h2pos)
      have heq : (2 : R) * R.ofQ (Q.mk 16 5 (by omega)) = R.ofQ (Q.mk 32 5 (by omega)) := by
        change R.ofQ 2 * R.ofQ (Q.mk 16 5 (by omega)) = _; rw [← R.ofQ_mul]
        exact congrArg R.ofQ (Quotient.sound (by decide))
      rwa [heq] at hm
    have hα_abs : R.abs (α - R.ofQ (Q.mk 1 2 (by omega))) ≤ R.ofQ (Q.mk 3 16 (by omega)) := by
      rw [R.abs_le_iff]
      constructor
      · have s1 := R.add_le_add_left h1 (-R.ofQ (Q.mk 1 2 (by omega)))
        rw [R.add_comm (-R.ofQ (Q.mk 1 2 (by omega))) α] at s1
        have heq : -R.ofQ (Q.mk 1 2 (by omega)) + R.ofQ (Q.mk 5 16 (by omega)) = -R.ofQ (Q.mk 3 16 (by omega)) := by
          rw [← R.ofQ_neg, ← R.ofQ_add, ← R.ofQ_neg]
          exact congrArg R.ofQ (Quotient.sound (by decide))
        rwa [heq] at s1
      · have s1 := R.add_le_add_left h2 (-R.ofQ (Q.mk 1 2 (by omega)))
        rw [R.add_comm (-R.ofQ (Q.mk 1 2 (by omega))) α] at s1
        have heq : -R.ofQ (Q.mk 1 2 (by omega)) + R.ofQ (Q.mk 11 16 (by omega)) = R.ofQ (Q.mk 3 16 (by omega)) := by
          rw [← R.ofQ_neg, ← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (by decide))
        rwa [heq] at s1
    have s1 := R.mul_le_mul_of_nonneg_right h2pi_le (R.abs_nonneg (α - R.ofQ (Q.mk 1 2 (by omega))))
    have h32_nn : (0 : R) ≤ R.ofQ (Q.mk 32 5 (by omega)) := R.ofQ_le (by change (0 : Int) * 5 ≤ 32 * 1; omega)
    have s2 := R.mul_le_mul_of_nonneg_left hα_abs h32_nn
    have heq : R.ofQ (Q.mk 32 5 (by omega)) * R.ofQ (Q.mk 3 16 (by omega)) = R.ofQ (Q.mk 6 5 (by omega)) := by
      rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
    rw [heq] at s2
    exact R.le_trans s1 s2
  have ht2 : R.abs t ≤ 2 := R.le_trans ht_abs (R.ofQ_le (by change (6 : Int) * 1 ≤ 2 * 5; omega))
  have hge := cos_ge_one_sub_half_sq ht2
  have hsq : t * t * R.inv 2 ≤ R.ofQ (Q.mk 18 25 (by omega)) := by
    have hsq_eq : t * t = R.abs t * R.abs t := by
      rw [← R.abs_mul]
      have hnn : 0 ≤ t * t := by
        cases R.le_total 0 t with
        | inl h => exact R.mul_nonneg h h
        | inr h =>
          have hnx : 0 ≤ -t := by rw [← R.neg_zero]; exact R.neg_le_neg h
          have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
      exact (R.abs_of_nonneg hnn).symm
    rw [hsq_eq]
    have h65_nn : (0 : R) ≤ R.ofQ (Q.mk 6 5 (by omega)) := R.ofQ_le (by change (0 : Int) * 5 ≤ 6 * 1; omega)
    have s := R.le_trans (R.mul_le_mul_of_nonneg_right ht_abs (R.abs_nonneg t)) (R.mul_le_mul_of_nonneg_left ht_abs h65_nn)
    have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
    have hm := R.mul_le_mul_of_nonneg_right s (R.le_of_lt (R.inv_pos h2pos))
    have hinv2 : R.inv (2 : R) = R.ofQ (Q.mk 1 2 (by omega)) := R_ofQ_inv_ofNat 2 (by omega)
    rw [hinv2]
    rw [hinv2] at hm
    simp only [← R.ofQ_mul] at hm
    have heq : R.ofQ (Q.mk 6 5 (by omega) * Q.mk 6 5 (by omega) * Q.mk 1 2 (by omega)) = R.ofQ (Q.mk 18 25 (by omega)) :=
      congrArg R.ofQ (Quotient.sound (by decide))
    rwa [heq] at hm
  have hqtr : R.ofQ (Q.mk 1 4 (by omega)) ≤ cos t := by
    have h1 : R.ofQ (Q.mk 1 4 (by omega)) ≤ 1 - R.ofQ (Q.mk 18 25 (by omega)) := by
      change R.ofQ (Q.mk 1 4 (by omega)) ≤ R.ofQ 1 - R.ofQ (Q.mk 18 25 (by omega))
      rw [← R.ofQ_sub]; exact R.ofQ_le (by change QRep.le _ _; decide)
    exact R.le_trans h1 (R.le_trans (R.add_le_add_left (R.neg_le_neg hsq) 1) hge)
  have hneg := R.neg_le_neg hqtr
  have heq : -R.ofQ (Q.mk 1 4 (by omega)) = R.ofQ (Q.mk (-1) 4 (by omega)) := by
    rw [← R.ofQ_neg]; exact congrArg R.ofQ (Quotient.sound (by decide))
  rwa [heq] at hneg

end C

/-! ## Section 4: Complex Dynamics Definitions on `C^n` -/

def Vec (n : Nat) : Type := Fin n → C

namespace Vec

def zero (n : Nat) : Vec n := fun _ => 0
def add {n : Nat} (u v : Vec n) : Vec n := fun i => u i + v i
def sub {n : Nat} (u v : Vec n) : Vec n := fun i => u i - v i
def smul {n : Nat} (c : C) (v : Vec n) : Vec n := fun i => c * v i

def normSq {n : Nat} (v : Vec n) : R :=
  C.rsum (fun k => if h : k < n then C.normSq (v ⟨k, h⟩) else 0) n

theorem normSq_nonneg {n : Nat} (v : Vec n) : 0 ≤ normSq v :=
  C.rsum_nonneg (fun k => by split; exact C.normSq_nonneg _; exact R.le_refl 0) n

theorem normSq_coord_le {n : Nat} (v : Vec n) (i : Fin n) : C.normSq (v i) ≤ normSq v := by
  unfold normSq
  have hgen : ∀ m : Nat, i.val < m → C.normSq (v i) ≤
      C.rsum (fun k => if h : k < n then C.normSq (v ⟨k, h⟩) else 0) m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rw [C.rsum_succ]
      by_cases him : i.val = m
      · have hlt : m < n := by omega
        have heq : (⟨m, hlt⟩ : Fin n) = i := Fin.ext him.symm
        simp only [hlt, ↓reduceDIte, heq]
        have hnn : 0 ≤ C.rsum (fun k => if h : k < n then C.normSq (v ⟨k, h⟩) else 0) m :=
          C.rsum_nonneg (fun k => by split; exact C.normSq_nonneg _; exact R.le_refl 0) m
        have := R.add_le_add_left hnn (C.normSq (v i))
        rwa [R.add_zero, R.add_comm] at this
      · have hlt : i.val < m := by omega
        have hnn : 0 ≤ (if h : m < n then C.normSq (v ⟨m, h⟩) else 0) := by
          split; exact C.normSq_nonneg _; exact R.le_refl 0
        have := R.add_le_add (ih hlt) hnn
        rwa [R.add_zero] at this
  exact hgen n i.isLt

theorem normSq_eq_zero {n : Nat} {v : Vec n} : normSq v = 0 ↔ v = zero n := by
  constructor
  · intro h
    funext i
    have hle : C.normSq (v i) ≤ 0 := h ▸ normSq_coord_le v i
    exact C.normSq_eq_zero.mp (R.le_antisymm hle (C.normSq_nonneg (v i)))
  · intro h; rw [h]; unfold normSq zero
    have hgen : ∀ m : Nat, C.rsum (fun k => if h : k < n then C.normSq (0 : C) else 0) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [C.rsum_succ, ih, R.zero_add]
        split; exact C.normSq_zero; rfl
    exact hgen n

theorem normSq_single {n : Nat} (v : Vec n) (i : Fin n) (h0 : ∀ j : Fin n, j ≠ i → v j = 0) :
    normSq v = C.normSq (v i) := by
  unfold normSq
  have hgen : ∀ m : Nat, m ≤ n →
      C.rsum (fun k => if h : k < n then C.normSq (v ⟨k, h⟩) else 0) m =
      if i.val < m then C.normSq (v i) else 0 := by
    intro m hm
    induction m with
    | zero => simp [C.rsum_zero]
    | succ m ih =>
      rw [C.rsum_succ, ih (by omega)]
      have hmn : m < n := by omega
      simp only [hmn, ↓reduceDIte]
      by_cases him : i.val = m
      · have heq : (⟨m, hmn⟩ : Fin n) = i := Fin.ext him.symm
        have h1 : ¬ (i.val < m) := by omega
        have h2 : i.val < m + 1 := by omega
        simp only [heq, h1, h2, ↓reduceIte, R.zero_add]
      · have hv0 : v ⟨m, hmn⟩ = 0 := h0 ⟨m, hmn⟩ (fun heq => him (congrArg Fin.val heq).symm)
        rw [hv0, C.normSq_zero, R.add_zero]
        by_cases hlt : i.val < m
        · have hlt1 : i.val < m + 1 := by omega
          simp only [hlt, hlt1, ↓reduceIte]
        · have hlt1 : ¬ (i.val < m + 1) := by omega
          simp only [hlt, hlt1, ↓reduceIte]
  have h := hgen n (Nat.le_refl n)
  simp only [i.isLt, ↓reduceIte] at h
  exact h

end Vec

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | m + 1, x => f (iter f m x)

def IsCLinear {n : Nat} (L : Vec n → Vec n) : Prop :=
  (∀ u v : Vec n, L (Vec.add u v) = Vec.add (L u) (L v)) ∧
  (∀ (c : C) (v : Vec n), L (Vec.smul c v) = Vec.smul c (L v))

def HasFrechetDerivAt {n : Nat} (f : Vec n → Vec n) (L : Vec n → Vec n) (x : Vec n) : Prop :=
  IsCLinear L ∧
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ h : Vec n, Vec.normSq h < δ * δ →
    Vec.normSq (Vec.sub (Vec.sub (f (Vec.add x h)) (f x)) (L h)) ≤ ε * ε * Vec.normSq h

def IsEntire {n : Nat} (f : Vec n → Vec n) : Prop :=
  ∀ x : Vec n, ∃ L : Vec n → Vec n, HasFrechetDerivAt f L x

def IsEigenvalue {n : Nat} (L : Vec n → Vec n) (lam : C) : Prop :=
  ∃ v : Vec n, v ≠ Vec.zero n ∧ L v = Vec.smul lam v

def IsRepellingPeriodic {n : Nat} (f : Vec n → Vec n) (m : Nat) (p : Vec n) : Prop :=
  1 ≤ m ∧ iter f m p = p ∧
  ∃ L : Vec n → Vec n, HasFrechetDerivAt (iter f m) L p ∧
    ∀ lam : C, IsEigenvalue L lam → 1 < C.normSq lam

def IsSaddlePeriodic {n : Nat} (f : Vec n → Vec n) (m : Nat) (p : Vec n) : Prop :=
  1 ≤ m ∧ iter f m p = p ∧
  ∃ L : Vec n → Vec n, HasFrechetDerivAt (iter f m) L p ∧
    (∃ lam1 : C, IsEigenvalue L lam1 ∧ 1 < C.normSq lam1) ∧
    (∃ lam2 : C, IsEigenvalue L lam2 ∧ C.normSq lam2 < 1)

def RepellingPeriodicSet {n : Nat} (f : Vec n → Vec n) : Vec n → Prop :=
  fun p => ∃ m : Nat, IsRepellingPeriodic f m p

def Closure {n : Nat} (S : Vec n → Prop) : Vec n → Prop :=
  fun p => ∀ r : R, 0 < r → ∃ q : Vec n, S q ∧ Vec.normSq (Vec.sub q p) < r * r

def Nonwandering {n : Nat} (f : Vec n → Vec n) : Vec n → Prop :=
  fun p => ∀ r : R, 0 < r → ∃ k : Nat, 1 < k ∧ ∃ q : Vec n,
    Vec.normSq (Vec.sub q p) < r * r ∧ Vec.normSq (Vec.sub (iter f k q) p) < r * r

def IsOpenInSubspace {n : Nat} (A B : Vec n → Prop) : Prop :=
  (∀ p, A p → B p) ∧
  ∀ p, A p → ∃ r : R, 0 < r ∧ ∀ q, B q → Vec.normSq (Vec.sub q p) < r * r → A q

def ConvergesTo {n : Nat} (seq : Nat → Vec n) (p : Vec n) : Prop :=
  ∀ r : R, 0 < r → ∃ N : Nat, ∀ k : Nat, N ≤ k → Vec.normSq (Vec.sub (seq k) p) < r * r

def IsOscillatingOrbit {n : Nat} (f : Vec n → Vec n) (p : Vec n) : Prop :=
  (∃ B : R, ∃ a : Nat → Nat, (∀ j : Nat, a j < a (j + 1)) ∧ ∀ j : Nat, Vec.normSq (iter f (a j) p) ≤ B) ∧
  (∃ b : Nat → Nat, (∀ j : Nat, b j < b (j + 1)) ∧ ∀ M : R, ∃ J : Nat, ∀ j : Nat, J ≤ j → M ≤ Vec.normSq (iter f (b j) p))

-- Every periodic point of period m ≥ 1 is nonwandering
theorem periodic_mem_nonwandering {n : Nat} {f : Vec n → Vec n} {m : Nat} {p : Vec n}
    (hm : 1 ≤ m) (hper : iter f m p = p) : Nonwandering f p := by
  intro r hr
  refine ⟨2 * m, by omega, p, ?_, ?_⟩
  · have h0 : Vec.sub p p = Vec.zero n := funext fun _ => C.sub_self _
    rw [h0, Vec.normSq_eq_zero.mpr rfl]; exact R.mul_pos hr hr
  · have h2m : iter f (2 * m) p = p := by
      have hadd : ∀ a b : Nat, iter f (a + b) p = iter f a (iter f b p) := by
        intro a b; induction a with
        | zero => simp [iter]
        | succ a ih =>
          have h1 : (a + 1) + b = (a + b) + 1 := by omega
          rw [h1]; unfold iter; rw [ih]
      have h2 : 2 * m = m + m := by omega
      rw [h2, hadd, hper, hper]
    rw [h2m]
    have h0 : Vec.sub p p = Vec.zero n := funext fun _ => C.sub_self _
    rw [h0, Vec.normSq_eq_zero.mpr rfl]; exact R.mul_pos hr hr

-- Helper: diagonal linear map properties
def diagLinear {n : Nat} (d : Fin n → C) : Vec n → Vec n :=
  fun v i => d i * v i

theorem diagLinear_isCLinear {n : Nat} (d : Fin n → C) : IsCLinear (diagLinear d) := by
  constructor
  · intro u v; funext i; exact C.mul_add (d i) (u i) (v i)
  · intro c v; funext i
    change d i * (c * v i) = c * (d i * v i)
    rw [← C.mul_assoc, C.mul_comm (d i) c, C.mul_assoc]

theorem diagLinear_eigenvalue_of_coord {n : Nat} (d : Fin n → C) (i : Fin n) :
    IsEigenvalue (diagLinear d) (d i) := by
  let e : Vec n := fun j => if j = i then 1 else 0
  have hne : e ≠ Vec.zero n := fun h => by
    have hi : e i = 0 := congrFun h i
    simp only [e, ↓reduceIte] at hi
    exact R.zero_ne_one (congrArg C.re hi).symm
  refine ⟨e, hne, ?_⟩
  funext j
  change d j * (if j = i then 1 else 0) = d i * (if j = i then 1 else 0)
  by_cases hj : j = i
  · subst hj; simp only [↓reduceIte]
  · simp only [hj, ↓reduceIte, C.mul_zero]

theorem diagLinear_eigenvalue_mem {n : Nat} (d : Fin n → C) {lam : C}
    (h : IsEigenvalue (diagLinear d) lam) : ∃ i : Fin n, lam = d i := by
  obtain ⟨v, hne, hv⟩ := h
  have hex : ∃ i : Fin n, v i ≠ 0 := Classical.byContradiction fun hno =>
    hne (funext fun i => Classical.byContradiction fun hvi => hno ⟨i, hvi⟩)
  obtain ⟨i, hvi⟩ := hex
  have hi : d i * v i = lam * v i := congrFun hv i
  have h1 := congrArg (· * C.inv (v i)) hi
  rw [C.mul_assoc, C.mul_inv_cancel hvi, C.mul_one, C.mul_assoc, C.mul_inv_cancel hvi, C.mul_one] at h1
  exact ⟨i, h1.symm⟩

/-! ## Section 5: Map 1 (`f1`) Resolving Question 2.16 Parts 1, 2, and 4 on `C^n` (`n ≥ 2`) -/

def threeFourths : C := C.ofR (R.ofQ (Q.mk 3 4 (by omega)))

def f1 (n : Nat) (hn : 2 ≤ n) (x : Vec n) : Vec n :=
  fun i =>
    if i.val = 0 then x ⟨0, by omega⟩ * x ⟨0, by omega⟩
    else threeFourths * (x ⟨0, by omega⟩ + 1) * x i

def p1 (n : Nat) (_hn : 2 ≤ n) : Vec n :=
  fun i => if i.val = 0 then 1 else 0

-- Telescoping product P_prod z m = ∏_{j=0}^{m-1} (z^(2^j) + 1)
def P_prod (z : C) : Nat → C
  | 0 => 1
  | m + 1 => P_prod z m * (z ^ (2 ^ m) + 1)

theorem P_prod_telescope (z : C) (m : Nat) : (z - 1) * P_prod z m = z ^ (2 ^ m) - 1 := by
  induction m with
  | zero =>
    unfold P_prod; rw [C.mul_one, Nat.pow_zero, C.pow_succ, C.pow_zero, C.one_mul]
  | succ m ih =>
    unfold P_prod
    rw [← C.mul_assoc, ih, Nat.pow_succ, C.pow_mul]
    have hsq : ∀ a : C, (a - 1) * (a + 1) = a ^ 2 - 1 := fun a => by
      rw [C.pow_succ, C.pow_succ, C.pow_zero, C.one_mul,
          C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_mul, C.mul_add, C.mul_one,
          C.neg_mul, C.one_mul, C.neg_add, C.add_assoc (a * a),
          ← C.add_assoc a (-a) (-1), C.add_neg_cancel, C.zero_add]
    exact hsq (z ^ (2 ^ m))

theorem P_prod_zero (m : Nat) : P_prod 0 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold P_prod; rw [ih, C.one_mul]
    have hp : 0 < 2 ^ m := Nat.one_le_two_pow
    have hz : (0 : C) ^ (2 ^ m) = 0 := by
      have h : 2 ^ m = (2 ^ m - 1) + 1 := by omega
      rw [h, C.pow_succ, C.mul_zero]
    rw [hz, C.zero_add]

theorem P_prod_one (m : Nat) : P_prod 1 m = C.ofNat (2 ^ m) := by
  have h1pow : ∀ k : Nat, (1 : C) ^ k = 1 := fun k => by
    induction k with | zero => rfl | succ k ih => rw [C.pow_succ, ih, C.mul_one]
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold P_prod; rw [ih, h1pow, Nat.pow_succ]
    have h2 : (1 : C) + 1 = C.ofNat 2 := by
      change C.ofR 1 + C.ofR 1 = C.ofR (R.ofNat 2)
      rw [← C.ofR_add]; exact congrArg C.ofR (R.ofNat_add 1 1).symm
    rw [h2]; unfold C.ofNat; rw [← C.ofR_mul, ← R.ofNat_mul]

theorem f1_iter_formula (n : Nat) (hn : 2 ≤ n) (m : Nat) (x : Vec n) :
    (iter (f1 n hn) m x ⟨0, by omega⟩ = (x ⟨0, by omega⟩) ^ (2 ^ m)) ∧
    (∀ i : Fin n, i.val ≠ 0 →
      iter (f1 n hn) m x i = threeFourths ^ m * P_prod (x ⟨0, by omega⟩) m * x i) := by
  induction m with
  | zero =>
    constructor
    · change x ⟨0, by omega⟩ = (x ⟨0, by omega⟩) ^ 1
      rw [C.pow_succ, C.pow_zero, C.one_mul]
    · intro i _
      change x i = 1 * 1 * x i
      rw [C.mul_one, C.one_mul]
  | succ m ih =>
    obtain ⟨ih0, ihi⟩ := ih
    constructor
    · change iter (f1 n hn) m x ⟨0, by omega⟩ * iter (f1 n hn) m x ⟨0, by omega⟩ = (x ⟨0, by omega⟩) ^ (2 ^ (m + 1))
      rw [ih0, Nat.pow_succ, C.pow_mul, C.pow_succ, C.pow_succ, C.pow_zero, C.one_mul]
    · intro i hi
      have hstep : f1 n hn (iter (f1 n hn) m x) i =
                   threeFourths * (iter (f1 n hn) m x ⟨0, by omega⟩ + 1) * iter (f1 n hn) m x i := by
        unfold f1; simp only [hi, ↓reduceIte]
      change f1 n hn (iter (f1 n hn) m x) i = threeFourths ^ (m + 1) * P_prod (x ⟨0, by omega⟩) (m + 1) * x i
      rw [hstep, ih0, ihi i hi, C.pow_succ]
      have hP : P_prod (x ⟨0, by omega⟩) (m + 1) = P_prod (x ⟨0, by omega⟩) m * ((x ⟨0, by omega⟩) ^ (2 ^ m) + 1) := rfl
      rw [hP]
      let z := x ⟨0, by omega⟩
      let a := z ^ (2 ^ m) + 1
      let P := P_prod z m
      let c := threeFourths
      change c * a * (c ^ m * P * x i) = (c ^ m * c) * (P * a) * x i
      calc c * a * (c ^ m * P * x i)
          = (c * a * (c ^ m * P)) * x i := by rw [← C.mul_assoc (c * a)]
        _ = (c ^ m * c * (P * a)) * x i := by
            congr 1
            rw [C.mul_comm c a, C.mul_assoc a c (c ^ m * P), ← C.mul_assoc c (c ^ m) P,
                C.mul_comm c (c ^ m), C.mul_comm a (c ^ m * c * P),
                C.mul_assoc (c ^ m * c) P a]

-- Uniqueness of Frechet derivative
theorem frechetDeriv_unique {n : Nat} {f L1 L2 : Vec n → Vec n} {x : Vec n}
    (h1 : HasFrechetDerivAt f L1 x) (h2 : HasFrechetDerivAt f L2 x) : L1 = L2 := by
  funext v
  by_cases hv : v = Vec.zero n
  · subst hv
    have hz : ∀ L : Vec n → Vec n, IsCLinear L → L (Vec.zero n) = Vec.zero n := fun L hL => by
      have h0 : Vec.smul (0 : C) (Vec.zero n) = Vec.zero n := funext fun _ => C.zero_mul 0
      have h := hL.2 0 (Vec.zero n)
      rw [h0] at h
      have h' : Vec.smul (0 : C) (L (Vec.zero n)) = Vec.zero n := funext fun _ => C.zero_mul _
      rw [h'] at h; exact h
    rw [hz L1 h1.1, hz L2 h2.1]
  · have hv_pos : 0 < Vec.normSq v := by
      refine ⟨Vec.normSq_nonneg v, fun h0 => hv (Vec.normSq_eq_zero.mp h0.symm)⟩
    have hdiff0 : Vec.normSq (Vec.sub (L1 v) (L2 v)) = 0 := by
      apply R.le_antisymm _ (Vec.normSq_nonneg _)
      exact Classical.byContradiction fun hnot => by
        have hpos : 0 < Vec.normSq (Vec.sub (L1 v) (L2 v)) := R.lt_iff_not_le.mpr hnot
        -- Choose ε > 0 with 4 * ε^2 * normSq v < normSq (L1 v - L2 v)
        -- Use ε := min 1 (normSq(L1 v - L2 v) / (8 * normSq v + 1))
        have h4v : 0 < 4 * Vec.normSq v := R.mul_pos (R.ofNat_pos (by omega : 0 < 4)) hv_pos
        have hratio_pos : 0 < Vec.normSq (Vec.sub (L1 v) (L2 v)) * R.inv (4 * Vec.normSq v) :=
          R.mul_pos hpos (R.inv_pos h4v)
        -- Find ε > 0 with ε * ε < ratio: take ε := min (1/2) (ratio / 2)
        let r0 := Vec.normSq (Vec.sub (L1 v) (L2 v)) * R.inv (4 * Vec.normSq v)
        let ε := open Classical in if (1 : R) ≤ r0 / 2 then (1 : R) / 2 else r0 / 2
        have hε_pos : 0 < ε := by
          dsimp only [ε]; split
          · exact R.half_pos (R.ofNat_pos (by omega : 0 < 1))
          · exact R.half_pos hratio_pos
        have hε_le1 : ε ≤ 1 := by
          dsimp only [ε]; split
          · have h1 : (0 : R) ≤ 1 / 2 := R.le_of_lt (R.half_pos (R.ofNat_pos (by omega : 0 < 1)))
            have := R.add_le_add_left h1 (1 / 2); rwa [R.add_zero, R.half_add_half] at this
          · rename_i h; exact R.le_of_lt (R.lt_iff_not_le.mpr h)
        have hε_lt : ε < r0 := by
          have hr2 : r0 / 2 < r0 := by
            have := R.add_lt_add_left (R.half_pos hratio_pos) (r0 / 2); rwa [R.add_zero, R.half_add_half] at this
          dsimp only [ε]; split
          · rename_i h
            have h1pos : (0 : R) < 1 := R.ofNat_pos (by omega : 0 < 1)
            have h1 : (1 : R) / 2 < 1 := by
              have := R.add_lt_add_left (R.half_pos h1pos) (1 / 2)
              rwa [R.add_zero, R.half_add_half] at this
            exact R.lt_trans (R.lt_of_lt_of_le h1 h) hr2
          · exact hr2
        have hε2_lt : ε * ε < r0 := by
          have s1 := R.mul_le_mul_of_nonneg_left hε_le1 (R.le_of_lt hε_pos)
          rw [R.mul_one] at s1
          exact R.lt_of_le_of_lt s1 hε_lt
        obtain ⟨δ1, hδ1, hD1⟩ := h1.2 ε hε_pos
        obtain ⟨δ2, hδ2, hD2⟩ := h2.2 ε hε_pos
        let δ := open Classical in if δ1 ≤ δ2 then δ1 else δ2
        have hδ_pos : 0 < δ := by dsimp only [δ]; split <;> assumption
        have hδ_le1 : δ ≤ δ1 := by dsimp only [δ]; split; exact R.le_refl _; rename_i h; exact R.le_of_lt (R.lt_iff_not_le.mpr h)
        have hδ_le2 : δ ≤ δ2 := by dsimp only [δ]; split; assumption; exact R.le_refl _
        -- Choose t > 0 with t^2 * normSq v < δ^2: take t := min 1 (δ / (normSq v + 1)) / 2?
        -- Actually t := (δ / 2) * inv (normSq v + 1) satisfies t * t * normSq v ≤ (δ/2)^2 < δ^2 when δ ≤ 1!
        let δ' := open Classical in if (1 : R) ≤ δ then (1 : R) else δ
        have hδ'_pos : 0 < δ' := by dsimp only [δ']; split; exact R.ofNat_pos (by omega : 0 < 1); exact hδ_pos
        have hδ'_le1 : δ' ≤ 1 := by dsimp only [δ']; split; exact R.le_refl 1; rename_i h; exact R.le_of_lt (R.lt_iff_not_le.mpr h)
        have hδ'_leδ : δ' ≤ δ := by dsimp only [δ']; split; assumption; exact R.le_refl _
        have hv1_pos : 0 < Vec.normSq v + 1 := by
          have := R.add_lt_add_left (R.ofNat_pos (by omega : 0 < 1)) (Vec.normSq v); rw [R.add_zero] at this
          exact R.lt_of_le_of_lt (Vec.normSq_nonneg v) this
        let t := (δ' / 2) * R.inv (Vec.normSq v + 1)
        have ht_pos : 0 < t := R.mul_pos (R.half_pos hδ'_pos) (R.inv_pos hv1_pos)
        have htv_norm : Vec.normSq (Vec.smul (C.ofR t) v) = t * t * Vec.normSq v := by
          unfold Vec.normSq Vec.smul
          rw [← C.rsum_mul_left]
          congr 1; funext k; split
          · rw [C.normSq_mul, C.normSq_ofR]
          · rw [R.mul_zero]
        have htv_lt : Vec.normSq (Vec.smul (C.ofR t) v) < δ * δ := by
          rw [htv_norm]
          have hv_lt : Vec.normSq v < Vec.normSq v + 1 := by
            have := R.add_lt_add_left (R.ofNat_pos (by omega : 0 < 1)) (Vec.normSq v); rwa [R.add_zero] at this
          have ht_le : t ≤ δ' / 2 := by
            have h1le : (1 : R) ≤ Vec.normSq v + 1 := by
              have := R.add_le_add_left (Vec.normSq_nonneg v) 1; rwa [R.add_zero, R.add_comm] at this
            have hinv_le : R.inv (Vec.normSq v + 1) ≤ 1 := by
              have s1 := R.mul_le_mul_of_nonneg_left h1le (R.le_of_lt (R.inv_pos hv1_pos))
              rw [R.mul_one, R.mul_comm (R.inv (Vec.normSq v + 1)) (Vec.normSq v + 1), R.mul_inv_cancel hv1_pos.2.symm] at s1
              exact s1
            have := R.mul_le_mul_of_nonneg_left hinv_le (R.le_of_lt (R.half_pos hδ'_pos))
            rwa [R.mul_one] at this
          have h1 : t * t * Vec.normSq v < t * (δ' / 2) := by
            have s := R.mul_lt_mul_of_pos_left (R.mul_lt_mul_of_pos_left hv_lt ht_pos) ht_pos
            have hlhs' : t * (t * Vec.normSq v) = t * t * Vec.normSq v := (R.mul_assoc t t (Vec.normSq v)).symm
            have hrhs' : t * (t * (Vec.normSq v + 1)) = t * (δ' / 2) := by
              congr 1; dsimp only [t]
              rw [R.mul_assoc (δ' / 2), R.mul_comm (R.inv (Vec.normSq v + 1)), R.mul_inv_cancel hv1_pos.2.symm, R.mul_one]
            rwa [hlhs', hrhs'] at s
          have h2 : t * (δ' / 2) ≤ (δ' / 2) * (δ' / 2) := R.mul_le_mul_of_nonneg_right ht_le (R.le_of_lt (R.half_pos hδ'_pos))
          have h3 : (δ' / 2) * (δ' / 2) ≤ δ * δ := by
            have hd2 : δ' / 2 ≤ δ := R.le_trans (by
              have := R.add_le_add_left (R.le_of_lt (R.half_pos hδ'_pos)) (δ' / 2)
              rwa [R.add_zero, R.half_add_half] at this) hδ'_leδ
            exact R.le_trans (R.mul_le_mul_of_nonneg_right hd2 (R.le_of_lt (R.half_pos hδ'_pos)))
              (R.mul_le_mul_of_nonneg_left hd2 (R.le_of_lt hδ_pos))
          exact R.lt_of_lt_of_le h1 (R.le_trans h2 h3)
        have hlt1 : Vec.normSq (Vec.smul (C.ofR t) v) < δ1 * δ1 :=
          R.lt_of_lt_of_le htv_lt (R.le_trans (R.mul_le_mul_of_nonneg_right hδ_le1 (R.le_of_lt hδ_pos))
            (R.mul_le_mul_of_nonneg_left hδ_le1 (R.le_of_lt hδ1)))
        have hlt2 : Vec.normSq (Vec.smul (C.ofR t) v) < δ2 * δ2 :=
          R.lt_of_lt_of_le htv_lt (R.le_trans (R.mul_le_mul_of_nonneg_right hδ_le2 (R.le_of_lt hδ_pos))
            (R.mul_le_mul_of_nonneg_left hδ_le2 (R.le_of_lt hδ2)))
        let h := Vec.smul (C.ofR t) v
        have hb1 := hD1 h hlt1
        have hb2 := hD2 h hlt2
        -- normSq (L1 h - L2 h) ≤ 2 * (normSq (R1) + normSq (R2))
        have htri : Vec.normSq (Vec.sub (L1 h) (L2 h)) ≤
            2 * (Vec.normSq (Vec.sub (Vec.sub (f (Vec.add x h)) (f x)) (L1 h)) +
                 Vec.normSq (Vec.sub (Vec.sub (f (Vec.add x h)) (f x)) (L2 h))) := by
          unfold Vec.normSq
          rw [← C.rsum_add, ← C.rsum_mul_left]
          apply C.rsum_le_rsum; intro k
          split
          · rename_i hk
            have heq : (Vec.sub (L1 h) (L2 h)) ⟨k, hk⟩ =
                       -((Vec.sub (Vec.sub (f (Vec.add x h)) (f x)) (L1 h)) ⟨k, hk⟩) +
                        (Vec.sub (Vec.sub (f (Vec.add x h)) (f x)) (L2 h)) ⟨k, hk⟩ := by
              change L1 h ⟨k, hk⟩ - L2 h ⟨k, hk⟩ =
                     -(f (Vec.add x h) ⟨k, hk⟩ - f x ⟨k, hk⟩ - L1 h ⟨k, hk⟩) +
                      (f (Vec.add x h) ⟨k, hk⟩ - f x ⟨k, hk⟩ - L2 h ⟨k, hk⟩)
              let A := f (Vec.add x h) ⟨k, hk⟩ - f x ⟨k, hk⟩
              change L1 h ⟨k, hk⟩ - L2 h ⟨k, hk⟩ = -(A - L1 h ⟨k, hk⟩) + (A - L2 h ⟨k, hk⟩)
              rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.neg_add, C.neg_neg,
                  C.add_comm (-A) (L1 h ⟨k, hk⟩), C.add_assoc (L1 h ⟨k, hk⟩),
                  ← C.add_assoc (-A) A, C.add_comm (-A) A, C.add_neg_cancel, C.zero_add]
            rw [heq]
            have hle := C.normSq_add_le
              (-((Vec.sub (Vec.sub (f (Vec.add x h)) (f x)) (L1 h)) ⟨k, hk⟩))
              ((Vec.sub (Vec.sub (f (Vec.add x h)) (f x)) (L2 h)) ⟨k, hk⟩)
            rwa [C.normSq_neg] at hle
          · rw [R.add_zero, R.mul_zero]; exact R.le_refl 0
        have hbound : Vec.normSq (Vec.sub (L1 h) (L2 h)) ≤ 4 * (ε * ε) * Vec.normSq h := by
          have s1 := R.add_le_add hb1 hb2
          have h2a : ε * ε * Vec.normSq h + ε * ε * Vec.normSq h = 2 * (ε * ε * Vec.normSq h) := by
            have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
            rw [← h11, R.add_mul, R.one_mul]
          rw [h2a] at s1
          have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
          have s2 := R.mul_le_mul_of_nonneg_left s1 (R.le_of_lt h2pos)
          have h4eq : (2 : R) * (2 * (ε * ε * Vec.normSq h)) = 4 * (ε * ε) * Vec.normSq h := by
            rw [← R.mul_assoc 2 2, ← R.mul_assoc]
            exact congrArg (· * (ε * ε) * Vec.normSq h) (R.ofNat_mul 2 2).symm
          rw [h4eq] at s2
          exact R.le_trans htri s2
        have hlhs : Vec.normSq (Vec.sub (L1 h) (L2 h)) = t * t * Vec.normSq (Vec.sub (L1 v) (L2 v)) := by
          have hsub : Vec.sub (L1 h) (L2 h) = Vec.smul (C.ofR t) (Vec.sub (L1 v) (L2 v)) := by
            dsimp only [h]; rw [h1.1.2, h2.1.2]
            funext i; change C.ofR t * L1 v i - C.ofR t * L2 v i = C.ofR t * (L1 v i - L2 v i)
            rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add, C.mul_neg]
          rw [hsub]
          unfold Vec.normSq Vec.smul
          rw [← C.rsum_mul_left]
          congr 1; funext k; split
          · rw [C.normSq_mul, C.normSq_ofR]
          · rw [R.mul_zero]
        rw [hlhs, htv_norm] at hbound
        -- Cancel t * t > 0
        have ht2_pos : 0 < t * t := R.mul_pos ht_pos ht_pos
        have hle_final : Vec.normSq (Vec.sub (L1 v) (L2 v)) ≤ 4 * (ε * ε) * Vec.normSq v := by
          have hmul := R.mul_le_mul_of_nonneg_left hbound (R.le_of_lt (R.inv_pos ht2_pos))
          rw [← R.mul_assoc, R.mul_comm (R.inv (t * t)) (t * t), R.mul_inv_cancel ht2_pos.2.symm, R.one_mul] at hmul
          have hrhs : R.inv (t * t) * (4 * (ε * ε) * (t * t * Vec.normSq v)) = 4 * (ε * ε) * Vec.normSq v := by
            rw [R.mul_comm (4 * (ε * ε)) (t * t * Vec.normSq v), R.mul_assoc (t * t) (Vec.normSq v),
                ← R.mul_assoc (R.inv (t * t)) (t * t), R.mul_comm (R.inv (t * t)) (t * t),
                R.mul_inv_cancel ht2_pos.2.symm, R.one_mul, R.mul_comm]
          rwa [hrhs] at hmul
        -- Contradicts 4 * ε^2 * normSq v < normSq (L1 v - L2 v)
        have hstrict : 4 * (ε * ε) * Vec.normSq v < Vec.normSq (Vec.sub (L1 v) (L2 v)) := by
          have s1 := R.mul_lt_mul_of_pos_right hε2_lt h4v
          have e1 : ε * ε * (4 * Vec.normSq v) = 4 * (ε * ε) * Vec.normSq v := by
            rw [← R.mul_assoc, R.mul_comm (ε * ε) 4]
          have e2 : r0 * (4 * Vec.normSq v) = Vec.normSq (Vec.sub (L1 v) (L2 v)) := by
            dsimp only [r0]; rw [R.mul_assoc, R.mul_comm (R.inv _), R.mul_inv_cancel h4v.2.symm, R.mul_one]
          rwa [e1, e2] at s1
        exact (R.lt_iff_not_le.mp hstrict) hle_final
    have hv0 : Vec.sub (L1 v) (L2 v) = Vec.zero n := Vec.normSq_eq_zero.mp hdiff0
    funext i
    have hi : L1 v i - L2 v i = 0 := congrFun hv0 i
    have h := congrArg (· + L2 v i) hi
    rwa [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-L2 v i) (L2 v i), C.add_neg_cancel, C.add_zero, C.zero_add] at h

-- f1 is entire on C^n for all n ≥ 2
theorem f1_entire (n : Nat) (hn : 2 ≤ n) : IsEntire (f1 n hn) := by
  intro x
  let L : Vec n → Vec n := fun h i =>
    if i.val = 0 then C.ofNat 2 * x ⟨0, by omega⟩ * h ⟨0, by omega⟩
    else threeFourths * ((x ⟨0, by omega⟩ + 1) * h i + x i * h ⟨0, by omega⟩)
  refine ⟨L, ?_, ?_⟩
  · constructor
    · intro u v; funext i; dsimp only [L, Vec.add]
      split
      · exact C.mul_add _ _ _
      · have h1 : (x ⟨0, by omega⟩ + 1) * (u i + v i) + x i * (u ⟨0, by omega⟩ + v ⟨0, by omega⟩) =
                  ((x ⟨0, by omega⟩ + 1) * u i + x i * u ⟨0, by omega⟩) +
                  ((x ⟨0, by omega⟩ + 1) * v i + x i * v ⟨0, by omega⟩) := by
          rw [C.mul_add (x ⟨0, by omega⟩ + 1) (u i) (v i), C.mul_add (x i) (u ⟨0, by omega⟩) (v ⟨0, by omega⟩)]
          rw [C.add_assoc ((x ⟨0, by omega⟩ + 1) * u i),
              ← C.add_assoc ((x ⟨0, by omega⟩ + 1) * v i) (x i * u ⟨0, by omega⟩),
              C.add_comm ((x ⟨0, by omega⟩ + 1) * v i) (x i * u ⟨0, by omega⟩),
              C.add_assoc (x i * u ⟨0, by omega⟩), ← C.add_assoc]
        rw [h1, C.mul_add]
    · intro c v; funext i; dsimp only [L, Vec.smul]
      split
      · rw [← C.mul_assoc, C.mul_comm (C.ofNat 2 * x ⟨0, by omega⟩) c, C.mul_assoc]
      · have h1 : (x ⟨0, by omega⟩ + 1) * (c * v i) = c * ((x ⟨0, by omega⟩ + 1) * v i) := by
          rw [← C.mul_assoc, C.mul_comm _ c, C.mul_assoc]
        have h2 : x i * (c * v ⟨0, by omega⟩) = c * (x i * v ⟨0, by omega⟩) := by
          rw [← C.mul_assoc, C.mul_comm _ c, C.mul_assoc]
        rw [h1, h2, ← C.mul_add, ← C.mul_assoc, C.mul_comm threeFourths c, C.mul_assoc]
  · intro ε hε
    have hn1_pos : (0 : R) < R.ofNat (n + 1) := R.ofNat_pos (by omega)
    let δ := ε * R.inv (R.ofNat (n + 1))
    refine ⟨δ, R.mul_pos hε (R.inv_pos hn1_pos), fun h hh => ?_⟩
    -- Each coordinate of remainder has normSq ≤ (Vec.normSq h)^2
    have hcoord : ∀ i : Fin n,
        C.normSq (Vec.sub (Vec.sub (f1 n hn (Vec.add x h)) (f1 n hn x)) (L h) i) ≤
        Vec.normSq h * Vec.normSq h := by
      intro i
      dsimp only [Vec.sub, Vec.add, f1, L]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        have hrem : (x ⟨0, by omega⟩ + h ⟨0, by omega⟩) * (x ⟨0, by omega⟩ + h ⟨0, by omega⟩) -
                    x ⟨0, by omega⟩ * x ⟨0, by omega⟩ -
                    C.ofNat 2 * x ⟨0, by omega⟩ * h ⟨0, by omega⟩ =
                    h ⟨0, by omega⟩ * h ⟨0, by omega⟩ := by
          let a := x ⟨0, by omega⟩
          let b := h ⟨0, by omega⟩
          have h2 : C.ofNat 2 = 1 + 1 := by
            change C.ofR (R.ofNat 2) = C.ofR 1 + C.ofR 1
            rw [← C.ofR_add]; exact congrArg C.ofR (R.ofNat_add 1 1)
          change (a + b) * (a + b) - a * a - C.ofNat 2 * a * b = b * b
          have hexp : (a + b) * (a + b) = (a * a + (a * b + a * b)) + b * b := by
            rw [C.add_mul, C.mul_add, C.mul_add, C.mul_comm b a, C.add_assoc (a * a) (a * b),
                ← C.add_assoc (a * b) (a * b) (b * b), ← C.add_assoc (a * a)]
          have h2ab : C.ofNat 2 * a * b = a * b + a * b := by
            rw [h2, C.add_mul 1 1 a, C.one_mul, C.add_mul]
          rw [hexp, h2ab, C.sub_eq_add_neg, C.sub_eq_add_neg]
          rw [C.add_comm (a * a + (a * b + a * b)) (b * b), C.add_assoc (b * b),
              C.add_comm (a * a) (a * b + a * b), C.add_assoc (a * b + a * b) (a * a) (-(a * a)),
              C.add_neg_cancel, C.add_zero, C.add_assoc (b * b), C.add_neg_cancel, C.add_zero]
        rw [hrem, C.normSq_mul]
        have h0 := Vec.normSq_coord_le h ⟨0, by omega⟩
        exact R.le_trans (R.mul_le_mul_of_nonneg_right h0 (C.normSq_nonneg _))
          (R.mul_le_mul_of_nonneg_left h0 (Vec.normSq_nonneg h))
      · simp only [hi, ↓reduceIte]
        have hrem : threeFourths * (x ⟨0, by omega⟩ + h ⟨0, by omega⟩ + 1) * (x i + h i) -
                    threeFourths * (x ⟨0, by omega⟩ + 1) * x i -
                    threeFourths * ((x ⟨0, by omega⟩ + 1) * h i + x i * h ⟨0, by omega⟩) =
                    threeFourths * (h ⟨0, by omega⟩ * h i) := by
          let a := x ⟨0, by omega⟩ + 1
          let b := h ⟨0, by omega⟩
          let c := x i
          let d := h i
          have hsum : x ⟨0, by omega⟩ + h ⟨0, by omega⟩ + 1 = a + b := by
            dsimp only [a, b]; rw [C.add_assoc, C.add_comm (h ⟨0, by omega⟩) 1, ← C.add_assoc]
          rw [hsum]
          change threeFourths * (a + b) * (c + d) - threeFourths * a * c -
                 threeFourths * (a * d + c * b) = threeFourths * (b * d)
          rw [C.mul_assoc threeFourths (a + b), C.mul_assoc threeFourths a c,
              C.sub_eq_add_neg, C.sub_eq_add_neg, ← C.mul_neg threeFourths (a * c),
              ← C.mul_neg threeFourths (a * d + c * b), ← C.mul_add, ← C.mul_add]
          congr 1
          have hexp : (a + b) * (c + d) = (a * c + (a * d + c * b)) + b * d := by
            rw [C.add_mul, C.mul_add, C.mul_add, C.mul_comm b c, C.add_assoc (a * c) (a * d),
                ← C.add_assoc (a * d) (c * b) (b * d), ← C.add_assoc (a * c)]
          rw [hexp, C.add_comm (a * c + (a * d + c * b)) (b * d), C.add_assoc (b * d),
              C.add_comm (a * c) (a * d + c * b), C.add_assoc (a * d + c * b) (a * c) (-(a * c)),
              C.add_neg_cancel, C.add_zero, C.add_assoc (b * d), C.add_neg_cancel, C.add_zero]
        rw [hrem, C.normSq_mul, C.normSq_mul]
        have h34 : C.normSq threeFourths ≤ 1 := by
          unfold threeFourths; rw [C.normSq_ofR, ← R.ofQ_mul]
          exact R.ofQ_le (by change QRep.le _ _; decide)
        have h0 := Vec.normSq_coord_le h ⟨0, by omega⟩
        have hi' := Vec.normSq_coord_le h i
        have hprod : C.normSq (h ⟨0, by omega⟩) * C.normSq (h i) ≤ Vec.normSq h * Vec.normSq h :=
          R.le_trans (R.mul_le_mul_of_nonneg_right h0 (C.normSq_nonneg _))
            (R.mul_le_mul_of_nonneg_left hi' (Vec.normSq_nonneg h))
        have h1 := R.mul_le_mul_of_nonneg_right h34 (R.mul_nonneg (C.normSq_nonneg (h ⟨0, by omega⟩)) (C.normSq_nonneg (h i)))
        rw [R.one_mul] at h1
        exact R.le_trans h1 hprod
    -- Sum over n coordinates
    have hsum : Vec.normSq (Vec.sub (Vec.sub (f1 n hn (Vec.add x h)) (f1 n hn x)) (L h)) ≤
                R.ofNat n * (Vec.normSq h * Vec.normSq h) := by
      have hconst : C.rsum (fun _ => Vec.normSq h * Vec.normSq h) n = R.ofNat n * (Vec.normSq h * Vec.normSq h) := by
        have hgen : ∀ k : Nat, C.rsum (fun _ => Vec.normSq h * Vec.normSq h) k = R.ofNat k * (Vec.normSq h * Vec.normSq h) := by
          intro k; induction k with
          | zero => rw [C.rsum_zero]; exact (R.zero_mul _).symm
          | succ k ih =>
            rw [C.rsum_succ, ih, R.ofNat_add, R.add_mul]
            have h1 : R.ofNat 1 * (Vec.normSq h * Vec.normSq h) = Vec.normSq h * Vec.normSq h := R.one_mul _
            rw [h1]
        exact hgen n
      rw [← hconst]
      unfold Vec.normSq
      apply C.rsum_le_rsum; intro k
      split
      · rename_i hk; exact hcoord ⟨k, hk⟩
      · exact R.mul_nonneg (Vec.normSq_nonneg h) (Vec.normSq_nonneg h)
    have hbd : R.ofNat n * (Vec.normSq h * Vec.normSq h) ≤ ε * ε * Vec.normSq h := by
      have h1 : R.ofNat n * Vec.normSq h ≤ ε * ε := by
        have hδ2 : R.ofNat n * (δ * δ) ≤ ε * ε := by
          dsimp only [δ]
          have hle1 : R.ofNat n * R.inv (R.ofNat (n + 1)) ≤ 1 := by
            have s := R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat (by omega : n ≤ n + 1)) (R.le_of_lt (R.inv_pos hn1_pos))
            rwa [R.mul_inv_cancel hn1_pos.2.symm] at s
          have hinv_le1 : R.inv (R.ofNat (n + 1)) ≤ 1 := by
            have h1le : (1 : R) ≤ R.ofNat (n + 1) := R.ofNat_le_ofNat (by omega : 1 ≤ n + 1)
            have s := R.mul_le_mul_of_nonneg_right h1le (R.le_of_lt (R.inv_pos hn1_pos))
            rwa [R.one_mul, R.mul_inv_cancel hn1_pos.2.symm] at s
          have heq : R.ofNat n * (ε * R.inv (R.ofNat (n + 1)) * (ε * R.inv (R.ofNat (n + 1)))) =
                     (R.ofNat n * R.inv (R.ofNat (n + 1))) * (R.inv (R.ofNat (n + 1)) * (ε * ε)) := by
            rw [R.mul_assoc ε (R.inv _) (ε * R.inv _), R.mul_comm (R.inv _) (ε * R.inv _),
                R.mul_assoc ε (R.inv _) (R.inv _), ← R.mul_assoc ε ε, R.mul_comm (ε * ε),
                ← R.mul_assoc (R.ofNat n), ← R.mul_assoc (R.ofNat n), R.mul_assoc (R.ofNat n * R.inv (R.ofNat (n + 1)))]
          rw [heq]
          have s1 := R.mul_le_mul_of_nonneg_right hinv_le1 (R.mul_nonneg (R.le_of_lt hε) (R.le_of_lt hε))
          rw [R.one_mul] at s1
          have s2 := R.mul_le_mul_of_nonneg_right hle1 (R.mul_nonneg (R.le_of_lt (R.inv_pos hn1_pos)) (R.mul_nonneg (R.le_of_lt hε) (R.le_of_lt hε)))
          rw [R.one_mul] at s2
          exact R.le_trans s2 s1
        exact R.le_trans (R.mul_le_mul_of_nonneg_left (R.le_of_lt hh) (R.ofNat_le_ofNat (by omega : 0 ≤ n))) hδ2
      rw [← R.mul_assoc]
      exact R.mul_le_mul_of_nonneg_right h1 (Vec.normSq_nonneg h)
    exact R.le_trans hsum hbd

/-! ### Section 5b: Iterated Derivatives, Classification of Periodic Points, and Resolution of Parts 1, 2, 4 -/

theorem pow_lipschitz (z : C) (K : Nat) :
    ∃ C1 : R, 0 ≤ C1 ∧ ∀ h : C, C.normSq h ≤ 1 → C.normSq ((z + h) ^ K - z ^ K) ≤ C1 * C.normSq h := by
  induction K with
  | zero =>
    refine ⟨0, R.le_refl 0, fun h _ => ?_⟩
    rw [C.pow_zero, C.pow_zero, C.sub_self, C.normSq_zero, R.zero_mul]; exact R.le_refl 0
  | succ K ih =>
    obtain ⟨C1, hC1_nn, hC1⟩ := ih
    let M := 2 * (C.normSq z + 1)
    have hM_nn : 0 ≤ M := R.mul_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2)))
      (by have := R.add_le_add (C.normSq_nonneg z) (R.le_of_lt (R.ofNat_pos (by omega : 0 < 1))); rwa [R.add_zero] at this)
    refine ⟨2 * (M * C1 + C.normSq (z ^ K)), ?_, fun h hh => ?_⟩
    · have h1 := R.add_le_add (R.mul_nonneg hM_nn hC1_nn) (C.normSq_nonneg (z ^ K)); rw [R.add_zero] at h1
      exact R.mul_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))) h1
    · have heq : (z + h) ^ (K + 1) - z ^ (K + 1) = (z + h) * ((z + h) ^ K - z ^ K) + h * z ^ K := by
        rw [C.pow_succ, C.pow_succ, C.mul_comm ((z + h) ^ K) (z + h), C.mul_comm (z ^ K) z]
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add (z + h), C.mul_neg,
            C.add_mul z h (z ^ K), C.neg_add, C.add_assoc ((z + h) * (z + h) ^ K),
            C.add_assoc (-(z * z ^ K)) (-(h * z ^ K)) (h * z ^ K),
            C.add_comm (-(h * z ^ K)) (h * z ^ K), C.add_neg_cancel, C.add_zero]
      rw [heq]
      have htri := C.normSq_add_le ((z + h) * ((z + h) ^ K - z ^ K)) (h * z ^ K)
      rw [C.normSq_mul, C.normSq_mul] at htri
      have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
      have hzh : C.normSq (z + h) ≤ M :=
        R.le_trans (C.normSq_add_le z h)
          (R.mul_le_mul_of_nonneg_left (R.add_le_add_left hh (C.normSq z)) (R.le_of_lt h2pos))
      have t1 : C.normSq (z + h) * C.normSq ((z + h) ^ K - z ^ K) ≤ M * C1 * C.normSq h := by
        have s1 := R.mul_le_mul_of_nonneg_right hzh (C.normSq_nonneg ((z + h) ^ K - z ^ K))
        have s2 := R.mul_le_mul_of_nonneg_left (hC1 h hh) hM_nn
        rw [← R.mul_assoc] at s2
        exact R.le_trans s1 s2
      have t2 : C.normSq h * C.normSq (z ^ K) ≤ C.normSq (z ^ K) * C.normSq h := by
        rw [R.mul_comm]; exact R.le_refl _
      have s := R.add_le_add t1 t2
      rw [← R.add_mul] at s
      have s' := R.mul_le_mul_of_nonneg_left s (R.le_of_lt h2pos)
      rw [← R.mul_assoc] at s'
      exact R.le_trans htri s'

theorem pow_taylor_bound (z : C) (K : Nat) (hK : 1 ≤ K) :
    ∃ C0 : R, 0 ≤ C0 ∧ ∀ h : C, C.normSq h ≤ 1 →
      C.normSq ((z + h) ^ K - z ^ K - C.ofNat K * z ^ (K - 1) * h) ≤ C0 * (C.normSq h * C.normSq h) := by
  induction K with
  | zero => omega
  | succ K ih =>
    cases K with
    | zero =>
      refine ⟨0, R.le_refl 0, fun h _ => ?_⟩
      rw [Nat.sub_self, C.pow_succ, C.pow_zero, C.one_mul, C.pow_succ, C.pow_zero, C.one_mul, C.mul_one]
      have h1 : C.ofNat 1 * h = h := C.one_mul h
      rw [h1, C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_comm z h, C.add_assoc h z (-z), C.add_neg_cancel, C.add_zero,
          C.add_neg_cancel, C.normSq_zero, R.zero_mul]; exact R.le_refl 0
    | succ K =>
      obtain ⟨C0, hC0_nn, hC0⟩ := ih (by omega)
      obtain ⟨C1, hC1_nn, hC1⟩ := pow_lipschitz z (K + 1)
      have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
      refine ⟨2 * (C.normSq z * C0 + C1), ?_, fun h hh => ?_⟩
      · have h1 := R.add_le_add (R.mul_nonneg (C.normSq_nonneg z) hC0_nn) hC1_nn; rw [R.add_zero] at h1
        exact R.mul_nonneg (R.le_of_lt h2pos) h1
      · have heq : (z + h) ^ (K + 2) - z ^ (K + 2) - C.ofNat (K + 2) * z ^ (K + 1) * h =
                   z * ((z + h) ^ (K + 1) - z ^ (K + 1) - C.ofNat (K + 1) * z ^ K * h) +
                   h * ((z + h) ^ (K + 1) - z ^ (K + 1)) := by
          have hK2 : C.ofNat (K + 2) = C.ofNat (K + 1) + 1 := by
            change C.ofR (R.ofNat ((K + 1) + 1)) = C.ofR (R.ofNat (K + 1)) + C.ofR 1
            rw [R.ofNat_add, C.ofR_add]; rfl
          rw [C.pow_succ (z + h) (K + 1), C.pow_succ z (K + 1),
              C.mul_comm ((z + h) ^ (K + 1)) (z + h), C.mul_comm (z ^ (K + 1)) z,
              hK2, C.add_mul (C.ofNat (K + 1)) 1 (z ^ (K + 1)), C.one_mul, C.add_mul _ _ h]
          have hterm1 : C.ofNat (K + 1) * z ^ (K + 1) * h = z * (C.ofNat (K + 1) * z ^ K * h) := by
            rw [C.pow_succ z K, C.mul_comm (z ^ K) z, ← C.mul_assoc (C.ofNat (K + 1)) z,
                C.mul_comm (C.ofNat (K + 1)) z, C.mul_assoc z (C.ofNat (K + 1)) (z ^ K), C.mul_assoc z]
          have hterm2 : z ^ (K + 1) * h = h * z ^ (K + 1) := C.mul_comm _ _
          rw [hterm1, hterm2]
          let A := (z + h) ^ (K + 1)
          let B := z ^ (K + 1)
          let D := C.ofNat (K + 1) * z ^ K * h
          change (z + h) * A - z * B - (z * D + h * B) = z * (A - B - D) + h * (A - B)
          rw [C.add_mul z h A, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
              C.mul_add z (A + -B) (-D), C.mul_add z A (-B), C.mul_add h A (-B),
              C.mul_neg z B, C.mul_neg z D, C.mul_neg h B, C.neg_add]
          rw [C.add_assoc (z * A) (-(z * B)) (-(z * D)),
              C.add_assoc (z * A) (-(z * B) + -(z * D)) (h * A + -(h * B)),
              C.add_comm (-(z * B) + -(z * D)) (h * A + -(h * B)),
              ← C.add_assoc (z * A) (h * A + -(h * B)),
              ← C.add_assoc (z * A) (h * A) (-(h * B)),
              C.add_assoc (z * A + h * A) (-(h * B)) (-(z * B) + -(z * D)),
              C.add_comm (-(h * B)) (-(z * B) + -(z * D)),
              C.add_assoc (-(z * B)) (-(z * D)) (-(h * B)),
              ← C.add_assoc (z * A + h * A) (-(z * B))]
        have hsub : (K + 2) - 1 = K + 1 := by omega
        rw [hsub, heq]
        have htri := C.normSq_add_le
          (z * ((z + h) ^ (K + 1) - z ^ (K + 1) - C.ofNat (K + 1) * z ^ K * h))
          (h * ((z + h) ^ (K + 1) - z ^ (K + 1)))
        rw [C.normSq_mul, C.normSq_mul] at htri
        have t1 : C.normSq z * C.normSq ((z + h) ^ (K + 1) - z ^ (K + 1) - C.ofNat (K + 1) * z ^ K * h) ≤
                  C.normSq z * C0 * (C.normSq h * C.normSq h) := by
          have s := R.mul_le_mul_of_nonneg_left (hC0 h hh) (C.normSq_nonneg z)
          rwa [← R.mul_assoc] at s
        have t2 : C.normSq h * C.normSq ((z + h) ^ (K + 1) - z ^ (K + 1)) ≤
                  C1 * (C.normSq h * C.normSq h) := by
          have s := R.mul_le_mul_of_nonneg_left (hC1 h hh) (C.normSq_nonneg h)
          rwa [← R.mul_assoc, R.mul_comm (C.normSq h) C1, R.mul_assoc C1] at s
        have s := R.add_le_add t1 t2
        rw [← R.add_mul] at s
        have s' := R.mul_le_mul_of_nonneg_left s (R.le_of_lt h2pos)
        rw [← R.mul_assoc] at s'
        exact R.le_trans htri s'

theorem P_prod_lipschitz (z : C) (m : Nat) :
    ∃ C1 : R, 0 ≤ C1 ∧ ∀ h : C, C.normSq h ≤ 1 → C.normSq (P_prod (z + h) m - P_prod z m) ≤ C1 * C.normSq h := by
  induction m with
  | zero =>
    refine ⟨0, R.le_refl 0, fun h _ => ?_⟩
    change C.normSq (1 - 1) ≤ 0 * C.normSq h
    rw [C.sub_self, C.normSq_zero, R.zero_mul]; exact R.le_refl 0
  | succ m ih =>
    obtain ⟨C1, hC1_nn, hC1⟩ := ih
    obtain ⟨C2, hC2_nn, hC2⟩ := pow_lipschitz z (2 ^ m)
    have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
    let M := 2 * (C2 + C.normSq (z ^ (2 ^ m) + 1))
    have hM_nn : 0 ≤ M := R.mul_nonneg (R.le_of_lt h2pos)
      (by have := R.add_le_add hC2_nn (C.normSq_nonneg (z ^ (2 ^ m) + 1)); rwa [R.add_zero] at this)
    refine ⟨2 * (C1 * M + C.normSq (P_prod z m) * C2), ?_, fun h hh => ?_⟩
    · have h1 := R.add_le_add (R.mul_nonneg hC1_nn hM_nn) (R.mul_nonneg (C.normSq_nonneg (P_prod z m)) hC2_nn)
      rw [R.add_zero] at h1
      exact R.mul_nonneg (R.le_of_lt h2pos) h1
    · have hP1 : P_prod (z + h) (m + 1) = P_prod (z + h) m * ((z + h) ^ (2 ^ m) + 1) := rfl
      have hP2 : P_prod z (m + 1) = P_prod z m * (z ^ (2 ^ m) + 1) := rfl
      rw [hP1, hP2]
      have heq : P_prod (z + h) m * ((z + h) ^ (2 ^ m) + 1) - P_prod z m * (z ^ (2 ^ m) + 1) =
                 (P_prod (z + h) m - P_prod z m) * ((z + h) ^ (2 ^ m) + 1) +
                 P_prod z m * ((z + h) ^ (2 ^ m) - z ^ (2 ^ m)) := by
        let A := P_prod (z + h) m
        let B := P_prod z m
        let U := (z + h) ^ (2 ^ m)
        let V := z ^ (2 ^ m)
        change A * (U + 1) - B * (V + 1) = (A - B) * (U + 1) + B * (U - V)
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg,
            C.add_mul A (-B) (U + 1), C.neg_mul, C.mul_add B U (-V), C.mul_neg,
            C.mul_add B U 1, C.mul_add B V 1, C.mul_one, C.neg_add, C.neg_add,
            C.add_assoc (A * (U + 1)), ← C.add_assoc (-(B * U) + -B) (B * U) (-(B * V)),
            C.add_comm (-(B * U)) (-B), C.add_assoc (-B) (-(B * U)) (B * U),
            C.add_comm (-(B * U)) (B * U), C.add_neg_cancel, C.add_zero, C.add_comm (-B) (-(B * V))]
      rw [heq]
      have htri := C.normSq_add_le
        ((P_prod (z + h) m - P_prod z m) * ((z + h) ^ (2 ^ m) + 1))
        (P_prod z m * ((z + h) ^ (2 ^ m) - z ^ (2 ^ m)))
      rw [C.normSq_mul, C.normSq_mul] at htri
      have hU_bd : C.normSq ((z + h) ^ (2 ^ m) + 1) ≤ M := by
        have hdecomp : (z + h) ^ (2 ^ m) + 1 = ((z + h) ^ (2 ^ m) - z ^ (2 ^ m)) + (z ^ (2 ^ m) + 1) := by
          rw [C.sub_eq_add_neg, C.add_assoc, ← C.add_assoc (-(z ^ (2 ^ m))) (z ^ (2 ^ m)) 1,
              C.add_comm (-(z ^ (2 ^ m))), C.add_neg_cancel, C.zero_add]
        rw [hdecomp]
        have h2 := C.normSq_add_le ((z + h) ^ (2 ^ m) - z ^ (2 ^ m)) (z ^ (2 ^ m) + 1)
        have hC2_1 : C.normSq ((z + h) ^ (2 ^ m) - z ^ (2 ^ m)) ≤ C2 := by
          have s := R.mul_le_mul_of_nonneg_left hh hC2_nn; rw [R.mul_one] at s
          exact R.le_trans (hC2 h hh) s
        exact R.le_trans h2 (R.mul_le_mul_of_nonneg_left (R.add_le_add hC2_1 (R.le_refl _)) (R.le_of_lt h2pos))
      have t1 : C.normSq (P_prod (z + h) m - P_prod z m) * C.normSq ((z + h) ^ (2 ^ m) + 1) ≤
                C1 * M * C.normSq h := by
        have s1 := R.mul_le_mul_of_nonneg_left hU_bd (C.normSq_nonneg (P_prod (z + h) m - P_prod z m))
        have s2 := R.mul_le_mul_of_nonneg_right (hC1 h hh) hM_nn
        rw [R.mul_assoc C1 (C.normSq h) M, R.mul_comm (C.normSq h) M, ← R.mul_assoc C1 M] at s2
        exact R.le_trans s1 s2
      have t2 : C.normSq (P_prod z m) * C.normSq ((z + h) ^ (2 ^ m) - z ^ (2 ^ m)) ≤
                C.normSq (P_prod z m) * C2 * C.normSq h := by
        have s := R.mul_le_mul_of_nonneg_left (hC2 h hh) (C.normSq_nonneg (P_prod z m))
        rwa [← R.mul_assoc] at s
      have s := R.add_le_add t1 t2
      rw [← R.add_mul] at s
      have s' := R.mul_le_mul_of_nonneg_left s (R.le_of_lt h2pos)
      rw [← R.mul_assoc] at s'
      exact R.le_trans htri s'

theorem f1_iter_deriv_at_zero_w (n : Nat) (hn : 2 ≤ n) (m : Nat) (x : Vec n)
    (hw : ∀ i : Fin n, i.val ≠ 0 → x i = 0) :
    HasFrechetDerivAt (iter (f1 n hn) m)
      (diagLinear (fun i =>
        if i.val = 0 then C.ofNat (2 ^ m) * (x ⟨0, by omega⟩) ^ (2 ^ m - 1)
        else threeFourths ^ m * P_prod (x ⟨0, by omega⟩) m)) x := by
  let d : Fin n → C := fun i =>
    if i.val = 0 then C.ofNat (2 ^ m) * (x ⟨0, by omega⟩) ^ (2 ^ m - 1)
    else threeFourths ^ m * P_prod (x ⟨0, by omega⟩) m
  refine ⟨diagLinear_isCLinear d, fun ε hε => ?_⟩
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨C0, hC0_nn, hC0⟩ := pow_taylor_bound (x ⟨0, by omega⟩) (2 ^ m) h2m_pos
  obtain ⟨C1, hC1_nn, hC1⟩ := P_prod_lipschitz (x ⟨0, by omega⟩) m
  let B := R.ofNat n * (C0 + C1 + 1)
  have hB_pos : 0 < B := by
    have h1 : (0 : R) < C0 + C1 + 1 := by
      have h01 : (0 : R) < 1 := R.ofNat_pos (by omega : 0 < 1)
      have hnn := R.add_le_add hC0_nn hC1_nn; rw [R.add_zero] at hnn
      exact R.lt_of_le_of_lt hnn (by have := R.add_lt_add_left h01 (C0 + C1); rwa [R.add_zero] at this)
    exact R.mul_pos (R.ofNat_pos (by omega : 0 < n)) h1
  let δ := open Classical in if (1 : R) ≤ ε * R.inv (B + 1) then (1 : R) else ε * R.inv (B + 1)
  have hB1_pos : 0 < B + 1 := by
    have := R.add_lt_add_left (R.ofNat_pos (by omega : 0 < 1)) B; rw [R.add_zero] at this
    exact R.lt_trans hB_pos this
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split
    · exact R.ofNat_pos (by omega : 0 < 1)
    · exact R.mul_pos hε (R.inv_pos hB1_pos)
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; split; exact R.le_refl 1; rename_i h; exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  have hδ_leε : δ ≤ ε * R.inv (B + 1) := by
    dsimp only [δ]; split; assumption; exact R.le_refl _
  refine ⟨δ, hδ_pos, fun h hh => ?_⟩
  have hh_le1 : Vec.normSq h ≤ 1 := by
    have hδ2 : δ * δ ≤ 1 := by
      have s := R.le_trans (R.mul_le_mul_of_nonneg_right hδ_le1 (R.le_of_lt hδ_pos))
        (R.mul_le_mul_of_nonneg_left hδ_le1 (R.le_of_lt (R.ofNat_pos (by omega : 0 < 1))))
      rwa [R.mul_one] at s
    exact R.le_trans (R.le_of_lt hh) hδ2
  have hh0_le1 : C.normSq (h ⟨0, by omega⟩) ≤ 1 := R.le_trans (Vec.normSq_coord_le h ⟨0, by omega⟩) hh_le1
  have hcoord : ∀ i : Fin n,
      C.normSq (Vec.sub (Vec.sub (iter (f1 n hn) m (Vec.add x h)) (iter (f1 n hn) m x)) (diagLinear d h) i) ≤
      (C0 + C1 + 1) * (Vec.normSq h * Vec.normSq h) := by
    intro i
    dsimp only [Vec.sub, diagLinear]
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]
      have hd0 : d ⟨0, by omega⟩ = C.ofNat (2 ^ m) * (x ⟨0, by omega⟩) ^ (2 ^ m - 1) := by
        dsimp only [d]; simp only [↓reduceIte]
      rw [hd0, (f1_iter_formula n hn m (Vec.add x h)).1, (f1_iter_formula n hn m x).1]
      change C.normSq ((x ⟨0, by omega⟩ + h ⟨0, by omega⟩) ^ (2 ^ m) - (x ⟨0, by omega⟩) ^ (2 ^ m) -
                       C.ofNat (2 ^ m) * (x ⟨0, by omega⟩) ^ (2 ^ m - 1) * h ⟨0, by omega⟩) ≤ _
      have h1 := hC0 (h ⟨0, by omega⟩) hh0_le1
      have h0le := Vec.normSq_coord_le h ⟨0, by omega⟩
      have hsq_le : C.normSq (h ⟨0, by omega⟩) * C.normSq (h ⟨0, by omega⟩) ≤ Vec.normSq h * Vec.normSq h :=
        R.le_trans (R.mul_le_mul_of_nonneg_right h0le (C.normSq_nonneg _))
          (R.mul_le_mul_of_nonneg_left h0le (Vec.normSq_nonneg h))
      have hC0_le : C0 ≤ C0 + C1 + 1 := by
        have s1 : C0 ≤ C0 + C1 := by have := R.add_le_add_left hC1_nn C0; rwa [R.add_zero] at this
        have s2 : C0 + C1 ≤ C0 + C1 + 1 := by
          have := R.add_le_add_left (R.le_of_lt (R.ofNat_pos (by omega : 0 < 1))) (C0 + C1); rwa [R.add_zero] at this
        exact R.le_trans s1 s2
      exact R.le_trans h1 (R.le_trans (R.mul_le_mul_of_nonneg_left hsq_le hC0_nn)
        (R.mul_le_mul_of_nonneg_right hC0_le (R.mul_nonneg (Vec.normSq_nonneg h) (Vec.normSq_nonneg h))))
    · have hdi : d i = threeFourths ^ m * P_prod (x ⟨0, by omega⟩) m := by
        dsimp only [d]; simp only [hi, ↓reduceIte]
      rw [hdi, (f1_iter_formula n hn m (Vec.add x h)).2 i hi, (f1_iter_formula n hn m x).2 i hi]
      have hxi0 : x i = 0 := hw i hi
      change C.normSq (threeFourths ^ m * P_prod (x ⟨0, by omega⟩ + h ⟨0, by omega⟩) m * (x i + h i) -
                       threeFourths ^ m * P_prod (x ⟨0, by omega⟩) m * x i -
                       threeFourths ^ m * P_prod (x ⟨0, by omega⟩) m * h i) ≤ _
      rw [hxi0, C.zero_add, C.mul_zero, C.sub_eq_add_neg _ 0]
      have hneg0 : -(0 : C) = 0 := C.ext R.neg_zero R.neg_zero
      rw [hneg0, C.add_zero]
      have hfac : threeFourths ^ m * P_prod (x ⟨0, by omega⟩ + h ⟨0, by omega⟩) m * h i -
                  threeFourths ^ m * P_prod (x ⟨0, by omega⟩) m * h i =
                  threeFourths ^ m * (P_prod (x ⟨0, by omega⟩ + h ⟨0, by omega⟩) m - P_prod (x ⟨0, by omega⟩) m) * h i := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.mul_add (threeFourths ^ m), C.mul_neg,
            C.add_mul, C.neg_mul]
      rw [hfac, C.normSq_mul, C.normSq_mul, C.normSq_pow]
      have h34_pow : C.normSq threeFourths ^ m ≤ 1 := by
        have h34 : C.normSq threeFourths ≤ 1 := by
          unfold threeFourths; rw [C.normSq_ofR, ← R.ofQ_mul]
          exact R.ofQ_le (by change QRep.le _ _; decide)
        have s := R.pow_le_pow (C.normSq_nonneg threeFourths) h34 m
        have h1p : ∀ t : Nat, (1 : R) ^ t = 1 := fun t => by
          induction t with | zero => rfl | succ t iht => rw [R.pow_succ, iht, R.mul_one]
        rwa [h1p m] at s
      have s1 := R.mul_le_mul_of_nonneg_right h34_pow (C.normSq_nonneg (P_prod (x ⟨0, by omega⟩ + h ⟨0, by omega⟩) m - P_prod (x ⟨0, by omega⟩) m))
      rw [R.one_mul] at s1
      have s2 := R.mul_le_mul_of_nonneg_right (R.le_trans s1 (hC1 (h ⟨0, by omega⟩) hh0_le1)) (C.normSq_nonneg (h i))
      have h0le := Vec.normSq_coord_le h ⟨0, by omega⟩
      have hile := Vec.normSq_coord_le h i
      have hprod_le : C.normSq (h ⟨0, by omega⟩) * C.normSq (h i) ≤ Vec.normSq h * Vec.normSq h :=
        R.le_trans (R.mul_le_mul_of_nonneg_right h0le (C.normSq_nonneg _))
          (R.mul_le_mul_of_nonneg_left hile (Vec.normSq_nonneg h))
      have hC1_le : C1 ≤ C0 + C1 + 1 := by
        have s1' : C1 ≤ C0 + C1 := by have := R.add_le_add_left hC0_nn C1; rw [R.add_zero, R.add_comm] at this; exact this
        have s2' : C0 + C1 ≤ C0 + C1 + 1 := by
          have := R.add_le_add_left (R.le_of_lt (R.ofNat_pos (by omega : 0 < 1))) (C0 + C1); rwa [R.add_zero] at this
        exact R.le_trans s1' s2'
      rw [R.mul_assoc C1] at s2
      exact R.le_trans s2 (R.le_trans (R.mul_le_mul_of_nonneg_left hprod_le hC1_nn)
        (R.mul_le_mul_of_nonneg_right hC1_le (R.mul_nonneg (Vec.normSq_nonneg h) (Vec.normSq_nonneg h))))
  have hsum : Vec.normSq (Vec.sub (Vec.sub (iter (f1 n hn) m (Vec.add x h)) (iter (f1 n hn) m x)) (diagLinear d h)) ≤
              B * (Vec.normSq h * Vec.normSq h) := by
    have hconst : C.rsum (fun _ => (C0 + C1 + 1) * (Vec.normSq h * Vec.normSq h)) n =
                  B * (Vec.normSq h * Vec.normSq h) := by
      have hgen : ∀ k : Nat, C.rsum (fun _ => (C0 + C1 + 1) * (Vec.normSq h * Vec.normSq h)) k =
                             R.ofNat k * ((C0 + C1 + 1) * (Vec.normSq h * Vec.normSq h)) := by
        intro k; induction k with
        | zero => rw [C.rsum_zero]; exact (R.zero_mul _).symm
        | succ k ih =>
          rw [C.rsum_succ, ih, R.ofNat_add]
          let T := (C0 + C1 + 1) * (Vec.normSq h * Vec.normSq h)
          change R.ofNat k * T + T = (R.ofNat k + R.ofNat 1) * T
          rw [R.add_mul]
          have h1 : R.ofNat 1 * T = T := R.one_mul T
          rw [h1]
      rw [hgen n, ← R.mul_assoc]
    rw [← hconst]
    unfold Vec.normSq
    apply C.rsum_le_rsum; intro k
    split
    · rename_i hk; exact hcoord ⟨k, hk⟩
    · have hnn : 0 ≤ C0 + C1 + 1 := by
        have h1 := R.add_le_add hC0_nn hC1_nn; rw [R.add_zero] at h1
        have h2 := R.add_le_add h1 (R.le_of_lt (R.ofNat_pos (by omega : 0 < 1))); rwa [R.add_zero] at h2
      exact R.mul_nonneg hnn (R.mul_nonneg (Vec.normSq_nonneg h) (Vec.normSq_nonneg h))
  have hB_le : B * Vec.normSq h ≤ ε * ε := by
    have hBδ : B * (δ * δ) ≤ ε * ε := by
      have hδ2 : δ * δ ≤ (ε * R.inv (B + 1)) * (ε * R.inv (B + 1)) :=
        R.le_trans (R.mul_le_mul_of_nonneg_right hδ_leε (R.le_of_lt hδ_pos))
          (R.mul_le_mul_of_nonneg_left hδ_leε (R.le_of_lt (R.mul_pos hε (R.inv_pos hB1_pos))))
      have hle1 : B * R.inv (B + 1) ≤ 1 := by
        have hBB1 : B ≤ B + 1 := by
          have := R.add_le_add_left (R.le_of_lt (R.ofNat_pos (by omega : 0 < 1))) B; rwa [R.add_zero] at this
        have s := R.mul_le_mul_of_nonneg_right hBB1 (R.le_of_lt (R.inv_pos hB1_pos))
        rwa [R.mul_inv_cancel hB1_pos.2.symm] at s
      have hinv_le1 : R.inv (B + 1) ≤ 1 := by
        have h1B : (1 : R) ≤ B + 1 := by
          have := R.add_le_add_left (R.le_of_lt hB_pos) 1; rwa [R.add_zero, R.add_comm] at this
        have s := R.mul_le_mul_of_nonneg_right h1B (R.le_of_lt (R.inv_pos hB1_pos))
        rwa [R.one_mul, R.mul_inv_cancel hB1_pos.2.symm] at s
      have heq : B * (ε * R.inv (B + 1) * (ε * R.inv (B + 1))) =
                 (B * R.inv (B + 1)) * (R.inv (B + 1) * (ε * ε)) := by
        rw [R.mul_assoc ε (R.inv _) (ε * R.inv _), R.mul_comm (R.inv _) (ε * R.inv _),
            R.mul_assoc ε (R.inv _) (R.inv _), ← R.mul_assoc ε ε, R.mul_comm (ε * ε),
            ← R.mul_assoc B, ← R.mul_assoc B, R.mul_assoc (B * R.inv (B + 1))]
      have s1 := R.mul_le_mul_of_nonneg_right hinv_le1 (R.mul_nonneg (R.le_of_lt hε) (R.le_of_lt hε))
      rw [R.one_mul] at s1
      have s2 := R.mul_le_mul_of_nonneg_right hle1 (R.mul_nonneg (R.le_of_lt (R.inv_pos hB1_pos)) (R.mul_nonneg (R.le_of_lt hε) (R.le_of_lt hε)))
      rw [R.one_mul] at s2
      exact R.le_trans (R.mul_le_mul_of_nonneg_left hδ2 (R.le_of_lt hB_pos)) (by rw [heq]; exact R.le_trans s2 s1)
    exact R.le_trans (R.mul_le_mul_of_nonneg_left (R.le_of_lt hh) (R.le_of_lt hB_pos)) hBδ
  rw [← R.mul_assoc] at hsum
  exact R.le_trans hsum (R.mul_le_mul_of_nonneg_right hB_le (Vec.normSq_nonneg h))

theorem f1_p1_repelling (n : Nat) (hn : 2 ≤ n) : IsRepellingPeriodic (f1 n hn) 1 (p1 n hn) := by
  have hfix : iter (f1 n hn) 1 (p1 n hn) = p1 n hn := by
    funext i
    have h1 := f1_iter_formula n hn 1 (p1 n hn)
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0, h1.1]; unfold p1; simp only [↓reduceIte]
      rw [Nat.pow_one, C.pow_succ, C.pow_succ, C.pow_zero, C.one_mul, C.mul_one]
    · rw [h1.2 i hi]; unfold p1; simp only [hi, ↓reduceIte, C.mul_zero]
  have hw : ∀ i : Fin n, i.val ≠ 0 → p1 n hn i = 0 := fun i hi => by unfold p1; simp only [hi, ↓reduceIte]
  refine ⟨Nat.le_refl 1, hfix, _, f1_iter_deriv_at_zero_w n hn 1 (p1 n hn) hw, fun lam hlam => ?_⟩
  obtain ⟨i, hi⟩ := diagLinear_eigenvalue_mem _ hlam
  rw [hi]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    have hp10 : p1 n hn ⟨0, by omega⟩ = 1 := by unfold p1; simp only [↓reduceIte]
    rw [hp10, C.pow_succ, C.pow_zero, C.one_mul, C.mul_one]
    change 1 < C.normSq (C.ofR (R.ofNat 2))
    rw [C.normSq_ofR]
    exact R.ofQ_lt ⟨by change (1 : Int) * 1 ≤ (2 * 2) * 1; omega, by
      intro h; have := Quotient.exact h; change (1 : Int) * 1 = (2 * 2) * 1 at this; omega⟩
  · simp only [hi0, ↓reduceIte]
    have hp10 : p1 n hn ⟨0, by omega⟩ = 1 := by unfold p1; simp only [↓reduceIte]
    rw [hp10, P_prod_one, C.pow_succ, C.pow_zero, C.one_mul]
    have hval : threeFourths * C.ofNat (2 ^ 1) = C.ofR (R.ofQ (Q.mk 3 2 (Nat.zero_lt_succ 1))) := by
      unfold threeFourths C.ofNat; rw [← C.ofR_mul]
      congr 1; change R.ofQ (Q.mk 3 4 (Nat.zero_lt_succ 3)) * R.ofQ (Q.ofNat 2) = R.ofQ (Q.mk 3 2 (Nat.zero_lt_succ 1))
      rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
    rw [hval, C.normSq_ofR, ← R.ofQ_mul]
    exact R.ofQ_lt ⟨by change QRep.le _ _; decide, by
      intro h; have := Quotient.exact h; exact absurd this (by decide)⟩

theorem f1_repelling_eq_p1 (n : Nat) (hn : 2 ≤ n) {p : Vec n}
    (hp : RepellingPeriodicSet (f1 n hn) p) : p = p1 n hn := by
  obtain ⟨m, hm, hper, L, hL, hrep⟩ := hp
  let z := p ⟨0, by omega⟩
  have hz_per : z ^ (2 ^ m) = z := by
    have h := congrFun hper ⟨0, by omega⟩
    rw [(f1_iter_formula n hn m p).1] at h
    exact h
  have h1p : ∀ t : Nat, (1 : R) ^ t = 1 := fun t => by
    induction t with | zero => rfl | succ t iht => rw [R.pow_succ, iht, R.mul_one]
  have h34_lt1 : C.normSq (threeFourths ^ m) < 1 := by
    rw [C.normSq_pow]
    have h34 : C.normSq threeFourths < 1 := by
      unfold threeFourths; rw [C.normSq_ofR, ← R.ofQ_mul]
      exact R.ofQ_lt ⟨by change QRep.le _ _; decide, by
        intro h; have := Quotient.exact h; exact absurd this (by decide)⟩
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1, R.pow_succ]
    have hle1 : C.normSq threeFourths ^ (m - 1) ≤ 1 := by
      have s := R.pow_le_pow (C.normSq_nonneg threeFourths) (R.le_of_lt h34) (m - 1)
      rwa [h1p (m - 1)] at s
    have s1 := R.mul_le_mul_of_nonneg_right hle1 (C.normSq_nonneg threeFourths)
    rw [R.one_mul] at s1
    exact R.lt_of_le_of_lt s1 h34
  have h34_ne1 : threeFourths ^ m ≠ 1 := fun h => by
    rw [h, C.normSq_one] at h34_lt1; exact h34_lt1.2 rfl
  have hfix_zero : ∀ c w : C, c ≠ 1 → c * w = w → w = 0 := fun c w hc hcw =>
    Classical.byContradiction fun hw0 => by
      have h := congrArg (· * C.inv w) hcw
      rw [C.mul_assoc, C.mul_inv_cancel hw0, C.mul_one] at h
      exact hc h
  by_cases hz1 : z = 1
  · have h32_gt1 : 1 < C.normSq (threeFourths ^ m * P_prod 1 m) := by
      rw [P_prod_one]
      have h2p : ∀ t : Nat, C.ofNat (2 ^ t) = (C.ofNat 2) ^ t := fun t => by
        induction t with
        | zero => rfl
        | succ k ih =>
          rw [Nat.pow_succ, C.pow_succ, ← ih]
          unfold C.ofNat; rw [R.ofNat_mul, C.ofR_mul]
      have h32 : threeFourths ^ m * C.ofNat (2 ^ m) = (C.ofR (R.ofQ (Q.mk 3 2 (Nat.zero_lt_succ 1)))) ^ m := by
        rw [h2p m, ← C.mul_pow]
        congr 1
        unfold threeFourths C.ofNat; rw [← C.ofR_mul]
        congr 1; change R.ofQ (Q.mk 3 4 (Nat.zero_lt_succ 3)) * R.ofQ (Q.ofNat 2) = R.ofQ (Q.mk 3 2 (Nat.zero_lt_succ 1))
        rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
      rw [h32, C.normSq_pow]
      have h1lt : 1 < C.normSq (C.ofR (R.ofQ (Q.mk 3 2 (Nat.zero_lt_succ 1)))) := by
        rw [C.normSq_ofR, ← R.ofQ_mul]
        exact R.ofQ_lt ⟨by change QRep.le _ _; decide, by
          intro h; have := Quotient.exact h; exact absurd this (by decide)⟩
      have hm1 : m = (m - 1) + 1 := by omega
      rw [hm1, R.pow_succ]
      have hge1 : 1 ≤ C.normSq (C.ofR (R.ofQ (Q.mk 3 2 (Nat.zero_lt_succ 1)))) ^ (m - 1) := by
        have h01 : (0 : R) ≤ 1 := R.le_of_lt (R.ofNat_pos (by omega : 0 < 1))
        have s := R.pow_le_pow h01 (R.le_of_lt h1lt) (m - 1)
        rwa [h1p (m - 1)] at s
      have s1 := R.mul_le_mul_of_nonneg_right hge1 (C.normSq_nonneg (C.ofR (R.ofQ (Q.mk 3 2 (Nat.zero_lt_succ 1)))))
      rw [R.one_mul] at s1
      exact R.lt_of_lt_of_le h1lt s1
    have h32_ne1 : threeFourths ^ m * P_prod 1 m ≠ 1 := fun h => by
      rw [h, C.normSq_one] at h32_gt1; exact h32_gt1.2 rfl
    funext i
    unfold p1
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]; exact hz1
    · simp only [hi, ↓reduceIte]
      have h := congrFun hper i
      rw [(f1_iter_formula n hn m p).2 i hi] at h
      change threeFourths ^ m * P_prod z m * p i = p i at h
      rw [hz1] at h
      exact hfix_zero _ (p i) h32_ne1 h
  · have hP1 : P_prod z m = 1 := by
      by_cases hz0 : z = 0
      · rw [hz0]; exact P_prod_zero m
      · have htel := P_prod_telescope z m
        rw [hz_per] at htel
        have hzm1_ne : z - 1 ≠ 0 := fun h => hz1 (by
          have h' := congrArg (· + 1) h
          rwa [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-1) 1, C.add_neg_cancel, C.add_zero, C.zero_add] at h')
        have hmul := congrArg (C.inv (z - 1) * ·) htel
        rw [← C.mul_assoc, C.mul_comm (C.inv (z - 1)) (z - 1), C.mul_inv_cancel hzm1_ne, C.one_mul] at hmul
        exact hmul
    have hw0 : ∀ i : Fin n, i.val ≠ 0 → p i = 0 := fun i hi => by
      have h := congrFun hper i
      rw [(f1_iter_formula n hn m p).2 i hi] at h
      change threeFourths ^ m * P_prod z m * p i = p i at h
      rw [hP1, C.mul_one] at h
      exact hfix_zero _ (p i) h34_ne1 h
    have hL_eq := frechetDeriv_unique hL (f1_iter_deriv_at_zero_w n hn m p hw0)
    rw [hL_eq] at hrep
    have heig := diagLinear_eigenvalue_of_coord
      (fun i : Fin n =>
        if i.val = 0 then C.ofNat (2 ^ m) * (p ⟨0, by omega⟩) ^ (2 ^ m - 1)
        else threeFourths ^ m * P_prod (p ⟨0, by omega⟩) m)
      ⟨1, by omega⟩
    have hgt1 := hrep _ heig
    simp only [Nat.one_ne_zero, ↓reduceIte] at hgt1
    change 1 < C.normSq (threeFourths ^ m * P_prod z m) at hgt1
    rw [hP1, C.mul_one] at hgt1
    exact absurd (R.lt_trans hgt1 h34_lt1) (fun h => h.2 rfl)

theorem f1_closure_repelling_eq_p1 (n : Nat) (hn : 2 ≤ n) (p : Vec n) :
    Closure (RepellingPeriodicSet (f1 n hn)) p ↔ p = p1 n hn := by
  constructor
  · intro hcl
    exact Classical.byContradiction fun hne => by
      have hpos : 0 < Vec.normSq (Vec.sub (p1 n hn) p) := by
        refine ⟨Vec.normSq_nonneg _, fun h0 => hne ?_⟩
        have hsub0 : Vec.sub (p1 n hn) p = Vec.zero n := Vec.normSq_eq_zero.mp h0.symm
        funext i
        have hi : p1 n hn i - p i = 0 := congrFun hsub0 i
        have h := congrArg (· + p i) hi
        rw [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-p i) (p i), C.add_neg_cancel, C.add_zero, C.zero_add] at h
        exact h.symm
      let d := Vec.normSq (Vec.sub (p1 n hn) p)
      let r := open Classical in if (1 : R) ≤ d then (1 : R) else d
      have hr_pos : 0 < r := by dsimp only [r]; split; exact R.ofNat_pos (by omega : 0 < 1); exact hpos
      have hr2_le : r * r ≤ d := by
        dsimp only [r]; split
        · rename_i h; rwa [R.mul_one]
        · rename_i h
          have hd1 : d ≤ 1 := R.le_of_lt (R.lt_iff_not_le.mpr h)
          have s := R.mul_le_mul_of_nonneg_left hd1 (R.le_of_lt hpos)
          rwa [R.mul_one] at s
      obtain ⟨q, hq_rep, hq_lt⟩ := hcl r hr_pos
      have hqp1 : q = p1 n hn := f1_repelling_eq_p1 n hn hq_rep
      rw [hqp1] at hq_lt
      exact (R.lt_iff_not_le.mp hq_lt) hr2_le
  · intro heq r hr
    subst heq
    refine ⟨p1 n hn, ⟨1, f1_p1_repelling n hn⟩, ?_⟩
    have h0 : Vec.sub (p1 n hn) (p1 n hn) = Vec.zero n := funext fun _ => C.sub_self _
    rw [h0, Vec.normSq_eq_zero.mpr rfl]; exact R.mul_pos hr hr

noncomputable def saddleSeq (n : Nat) (_hn : 2 ≤ n) (k : Nat) : Vec n :=
  fun i =>
    if i.val = 0 then C.cexpI (2 * C.pi * R.inv (R.ofNat (2 ^ (k + 2) - 1)))
    else 0

theorem saddleSeq_ne_p1 (n : Nat) (hn : 2 ≤ n) (k : Nat) :
    saddleSeq n hn k ≠ p1 n hn := by
  intro heq
  have h0 := congrFun heq ⟨0, by omega⟩
  unfold saddleSeq p1 at h0
  simp only [↓reduceIte] at h0
  have hden_ge3 : 3 ≤ 2 ^ (k + 2) - 1 := by
    have h4 : 4 ≤ 2 ^ (k + 2) := by
      have : 2 ^ (k + 2) = 2 ^ k * 4 := Nat.pow_add 2 k 2
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    omega
  have hden_pos : (0 : R) < R.ofNat (2 ^ (k + 2) - 1) := R.ofNat_pos (by omega)
  have hθ_pos : 0 < 2 * C.pi * R.inv (R.ofNat (2 ^ (k + 2) - 1)) :=
    R.mul_pos (R.mul_pos (R.ofNat_pos (by omega : 0 < 2)) C.pi_pos) (R.inv_pos hden_pos)
  have hθ_lt_pi : 2 * C.pi * R.inv (R.ofNat (2 ^ (k + 2) - 1)) < C.pi := by
    have h2lt : (2 : R) < R.ofNat (2 ^ (k + 2) - 1) := R.ofQ_lt ⟨by
      change (2 : Int) * 1 ≤ ((2 ^ (k + 2) - 1 : Nat) : Int) * 1; omega, by
      intro h; have := Quotient.exact h; change (2 : Int) * 1 = ((2 ^ (k + 2) - 1 : Nat) : Int) * 1 at this; omega⟩
    have h1 := R.mul_lt_mul_of_pos_right h2lt (R.inv_pos hden_pos)
    rw [R.mul_inv_cancel hden_pos.2.symm] at h1
    have h2 := R.mul_lt_mul_of_pos_left h1 C.pi_pos
    rw [R.mul_one, ← R.mul_assoc, R.mul_comm C.pi 2] at h2
    exact h2
  exact C.cexpI_ne_one_of_pos_lt_pi hθ_pos hθ_lt_pi h0

theorem saddleSeq_isSaddle (n : Nat) (hn : 2 ≤ n) (k : Nat) :
    IsSaddlePeriodic (f1 n hn) (k + 2) (saddleSeq n hn k) := by
  let m := k + 2
  let N := 2 ^ m - 1
  have hN_ge3 : 3 ≤ N := by
    have h4 : 4 ≤ 2 ^ m := by
      have : 2 ^ m = 2 ^ k * 4 := Nat.pow_add 2 k 2
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    omega
  have hN_pos : (0 : R) < R.ofNat N := R.ofNat_pos (by omega)
  let z := C.cexpI (2 * C.pi * R.inv (R.ofNat N))
  have hzN : z ^ N = 1 := by
    dsimp only [z]
    rw [C.cexpI_pow, R.mul_comm (R.ofNat N), R.mul_assoc (2 * C.pi),
        R.mul_comm (R.inv (R.ofNat N)), R.mul_inv_cancel hN_pos.2.symm, R.mul_one, C.cexpI_two_pi]
  have hz_per : z ^ (2 ^ m) = z := by
    have h2m : 2 ^ m = N + 1 := by omega
    rw [h2m, C.pow_succ, hzN, C.one_mul]
  have hz_ne1 : z ≠ 1 := fun h => saddleSeq_ne_p1 n hn k (by
    funext i; unfold saddleSeq p1
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]; exact h
    · simp only [hi, ↓reduceIte])
  have hP1 : P_prod z m = 1 := by
    have htel := P_prod_telescope z m
    rw [hz_per] at htel
    have hzm1_ne : z - 1 ≠ 0 := fun h => hz_ne1 (by
      have h' := congrArg (· + 1) h
      rwa [C.sub_eq_add_neg, C.add_assoc, C.add_comm (-1) 1, C.add_neg_cancel, C.add_zero, C.zero_add] at h')
    have hmul := congrArg (C.inv (z - 1) * ·) htel
    rw [← C.mul_assoc, C.mul_comm (C.inv (z - 1)) (z - 1), C.mul_inv_cancel hzm1_ne, C.one_mul] at hmul
    exact hmul
  have hper : iter (f1 n hn) m (saddleSeq n hn k) = saddleSeq n hn k := by
    funext i
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0, (f1_iter_formula n hn m (saddleSeq n hn k)).1]
      exact hz_per
    · rw [(f1_iter_formula n hn m (saddleSeq n hn k)).2 i hi]
      have h0 : saddleSeq n hn k i = 0 := by unfold saddleSeq; simp only [hi, ↓reduceIte]
      rw [h0, C.mul_zero]
  have hw : ∀ i : Fin n, i.val ≠ 0 → saddleSeq n hn k i = 0 := fun i hi => by
    unfold saddleSeq; simp only [hi, ↓reduceIte]
  refine ⟨by omega, hper, _, f1_iter_deriv_at_zero_w n hn m (saddleSeq n hn k) hw, ?_, ?_⟩
  · refine ⟨C.ofNat (2 ^ m) * z ^ N, ?_, ?_⟩
    · have h := diagLinear_eigenvalue_of_coord
        (fun i : Fin n =>
          if i.val = 0 then C.ofNat (2 ^ m) * (saddleSeq n hn k ⟨0, by omega⟩) ^ (2 ^ m - 1)
          else threeFourths ^ m * P_prod (saddleSeq n hn k ⟨0, by omega⟩) m)
        ⟨0, by omega⟩
      simp only [↓reduceIte] at h
      exact h
    · rw [hzN, C.mul_one]
      change 1 < C.normSq (C.ofR (R.ofNat (2 ^ m)))
      rw [C.normSq_ofR]
      have h2m_gt1 : (1 : R) < R.ofNat (2 ^ m) := R.ofQ_lt ⟨by
        change (1 : Int) * 1 ≤ ((2 ^ m : Nat) : Int) * 1; omega, by
        intro h; have := Quotient.exact h; change (1 : Int) * 1 = ((2 ^ m : Nat) : Int) * 1 at this; omega⟩
      have h1pos : (0 : R) < 1 := R.ofNat_pos (by omega : 0 < 1)
      have s1 := R.mul_lt_mul_of_pos_right h2m_gt1 h1pos
      have s2 := R.mul_lt_mul_of_pos_left h2m_gt1 (R.ofNat_pos (by omega : 0 < 2 ^ m))
      rw [R.one_mul, R.mul_one] at s1
      rw [R.mul_one] at s2
      exact R.lt_trans s1 s2
  · refine ⟨threeFourths ^ m * P_prod z m, ?_, ?_⟩
    · have h := diagLinear_eigenvalue_of_coord
        (fun i : Fin n =>
          if i.val = 0 then C.ofNat (2 ^ m) * (saddleSeq n hn k ⟨0, by omega⟩) ^ (2 ^ m - 1)
          else threeFourths ^ m * P_prod (saddleSeq n hn k ⟨0, by omega⟩) m)
        ⟨1, by omega⟩
      simp only [Nat.one_ne_zero, ↓reduceIte] at h
      exact h
    · rw [hP1, C.mul_one, C.normSq_pow]
      have h34 : C.normSq threeFourths < 1 := by
        unfold threeFourths; rw [C.normSq_ofR, ← R.ofQ_mul]
        exact R.ofQ_lt ⟨by change QRep.le _ _; decide, by
          intro h; have := Quotient.exact h; exact absurd this (by decide)⟩
      have hm1 : m = (m - 1) + 1 := by omega
      rw [hm1, R.pow_succ]
      have h1p : ∀ t : Nat, (1 : R) ^ t = 1 := fun t => by
        induction t with | zero => rfl | succ t iht => rw [R.pow_succ, iht, R.mul_one]
      have hle1 : C.normSq threeFourths ^ (m - 1) ≤ 1 := by
        have s := R.pow_le_pow (C.normSq_nonneg threeFourths) (R.le_of_lt h34) (m - 1)
        rwa [h1p (m - 1)] at s
      have s1 := R.mul_le_mul_of_nonneg_right hle1 (C.normSq_nonneg threeFourths)
      rw [R.one_mul] at s1
      exact R.lt_of_le_of_lt s1 h34

theorem saddleSeq_converges (n : Nat) (hn : 2 ≤ n) :
    ConvergesTo (saddleSeq n hn) (p1 n hn) := by
  intro r hr
  have h14_pos : (0 : R) < 14 := R.ofNat_pos (by omega : 0 < 14)
  let r' := open Classical in if (1 : R) ≤ r then (1 : R) else r
  have hr'_pos : 0 < r' := by dsimp only [r']; split; exact R.ofNat_pos (by omega : 0 < 1); exact hr
  have hr'_le1 : r' ≤ 1 := by dsimp only [r']; split; exact R.le_refl 1; rename_i h; exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  have hr'_ler : r' ≤ r := by dsimp only [r']; split; assumption; exact R.le_refl _
  obtain ⟨K, hK⟩ := R.archimedean_pow2 (R.mul_pos hr'_pos (R.inv_pos h14_pos))
  refine ⟨K, fun k hk => ?_⟩
  have hsingle : Vec.normSq (Vec.sub (saddleSeq n hn k) (p1 n hn)) =
                 C.normSq (C.cexpI (2 * C.pi * R.inv (R.ofNat (2 ^ (k + 2) - 1))) - 1) := by
    have h := Vec.normSq_single (Vec.sub (saddleSeq n hn k) (p1 n hn)) ⟨0, by omega⟩ (fun j hj => by
      have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      unfold Vec.sub saddleSeq p1; simp only [hj0, ↓reduceIte, C.sub_self])
    rw [h]; unfold Vec.sub saddleSeq p1; simp only [↓reduceIte]
  rw [hsingle]
  let θ := 2 * C.pi * R.inv (R.ofNat (2 ^ (k + 2) - 1))
  have hden_ge : 2 ^ K ≤ 2 ^ (k + 2) - 1 := by
    have h1 : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have h2 : 2 ^ (k + 2) = 2 ^ k * 4 := Nat.pow_add 2 k 2
    have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hden_pos : (0 : R) < R.ofNat (2 ^ (k + 2) - 1) := R.ofNat_pos (by
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow; omega)
  have h2K_eq : ∀ t : Nat, (2 : R) ^ t = R.ofNat (2 ^ t) := fun t => by
    induction t with
    | zero => rfl
    | succ t iht => rw [R.pow_succ, iht, Nat.pow_succ, R.ofNat_mul]; rfl
  have hθ_nn : 0 ≤ θ := R.mul_nonneg (R.mul_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))) (R.le_of_lt C.pi_pos))
    (R.le_of_lt (R.inv_pos hden_pos))
  have h2pi_lt7 : 2 * C.pi ≤ 7 := by
    have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
    have h1 := R.mul_le_mul_of_nonneg_left C.pi_le (R.le_of_lt h2pos)
    have h2 : (2 : R) * R.ofQ (Q.mk 16 5 (Nat.zero_lt_succ 4)) ≤ 7 := by
      change R.ofQ 2 * R.ofQ (Q.mk 16 5 (Nat.zero_lt_succ 4)) ≤ R.ofQ 7
      rw [← R.ofQ_mul]; exact R.ofQ_le (by change QRep.le _ _; decide)
    exact R.le_trans h1 h2
  have hinv_le : R.inv (R.ofNat (2 ^ (k + 2) - 1)) ≤ (1 : R) / ((2 : R) ^ K) := by
    change R.inv (R.ofNat (2 ^ (k + 2) - 1)) ≤ 1 * R.inv ((2 : R) ^ K)
    rw [R.one_mul, h2K_eq K]
    have hle := R.ofNat_le_ofNat hden_ge
    have hpK := R.ofNat_pos (by have := Nat.one_le_two_pow (n := K); omega : 0 < 2 ^ K)
    have s1 := R.mul_le_mul_of_nonneg_left hle (R.le_of_lt (R.inv_pos hden_pos))
    rw [R.mul_comm (R.inv _) (R.ofNat (2 ^ (k + 2) - 1)), R.mul_inv_cancel hden_pos.2.symm] at s1
    have s2 := R.mul_le_mul_of_nonneg_right s1 (R.le_of_lt (R.inv_pos hpK))
    rwa [R.mul_assoc, R.mul_inv_cancel hpK.2.symm, R.mul_one, R.one_mul] at s2
  have h2θ_lt : 2 * θ < r' := by
    have h14θ : 2 * θ ≤ 14 * ((1 : R) / ((2 : R) ^ K)) := by
      dsimp only [θ]
      have h7pos : (0 : R) < 7 := R.ofNat_pos (by omega : 0 < 7)
      have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
      have s1 := R.mul_le_mul_of_nonneg_right h2pi_lt7 (R.le_of_lt (R.inv_pos hden_pos))
      have s2 := R.mul_le_mul_of_nonneg_left hinv_le (R.le_of_lt h7pos)
      have s3 := R.mul_le_mul_of_nonneg_left (R.le_trans s1 s2) (R.le_of_lt h2pos)
      have h27 : (2 : R) * (7 * ((1 : R) / ((2 : R) ^ K))) = 14 * ((1 : R) / ((2 : R) ^ K)) := by
        rw [← R.mul_assoc]; exact congrArg (· * _) (R.ofNat_mul 2 7).symm
      rwa [h27] at s3
    have h14K := R.mul_lt_mul_of_pos_left hK h14_pos
    rw [R.mul_comm r', ← R.mul_assoc, R.mul_inv_cancel h14_pos.2.symm, R.one_mul] at h14K
    exact R.lt_of_le_of_lt h14θ h14K
  have hθ_le1 : R.abs θ ≤ 1 := by
    rw [R.abs_of_nonneg hθ_nn]
    have hθ2θ : θ ≤ 2 * θ := by
      have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
      rw [← h11, R.add_mul, R.one_mul]
      have := R.add_le_add_left hθ_nn θ; rwa [R.add_zero] at this
    exact R.le_trans hθ2θ (R.le_trans (R.le_of_lt h2θ_lt) hr'_le1)
  have hl1_le : C.l1 (C.cexpI θ - 1) ≤ 2 * θ := by
    have h := C.l1_cexpI_sub_one_le hθ_le1
    rwa [R.abs_of_nonneg hθ_nn] at h
  have hsq : C.normSq (C.cexpI θ - 1) ≤ (2 * θ) * (2 * θ) :=
    R.le_trans (C.normSq_le_l1_sq _)
      (R.le_trans (R.mul_le_mul_of_nonneg_right hl1_le (C.l1_nonneg _))
        (R.mul_le_mul_of_nonneg_left hl1_le (R.mul_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))) hθ_nn)))
  have h2θ_ltr : 2 * θ < r := R.lt_of_lt_of_le h2θ_lt hr'_ler
  have hsq_lt : (2 * θ) * (2 * θ) < r * r := by
    have h2θ_nn : 0 ≤ 2 * θ := R.mul_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))) hθ_nn
    have s1 := R.mul_le_mul_of_nonneg_right (R.le_of_lt h2θ_ltr) h2θ_nn
    have s2 := R.mul_lt_mul_of_pos_left h2θ_ltr hr
    exact R.lt_of_le_of_lt s1 s2
  exact R.lt_of_le_of_lt hsq hsq_lt

theorem question_2_16_parts_1_2_4 (n : Nat) (hn : 2 ≤ n) :
    IsEntire (f1 n hn) ∧
    IsRepellingPeriodic (f1 n hn) 1 (p1 n hn) ∧
    ¬ IsOpenInSubspace (Closure (RepellingPeriodicSet (f1 n hn))) (Nonwandering (f1 n hn)) ∧
    (∀ k : Nat, IsSaddlePeriodic (f1 n hn) (k + 2) (saddleSeq n hn k)) ∧
    ConvergesTo (saddleSeq n hn) (p1 n hn) := by
  refine ⟨f1_entire n hn, f1_p1_repelling n hn, ?_, saddleSeq_isSaddle n hn, saddleSeq_converges n hn⟩
  intro hopen
  have hp1_cl : Closure (RepellingPeriodicSet (f1 n hn)) (p1 n hn) :=
    (f1_closure_repelling_eq_p1 n hn (p1 n hn)).mpr rfl
  obtain ⟨r, hr, hball⟩ := hopen.2 (p1 n hn) hp1_cl
  obtain ⟨N, hN⟩ := saddleSeq_converges n hn r hr
  have hsad := saddleSeq_isSaddle n hn N
  have hnw : Nonwandering (f1 n hn) (saddleSeq n hn N) :=
    periodic_mem_nonwandering hsad.1 hsad.2.1
  have hcl := hball (saddleSeq n hn N) hnw (hN N (Nat.le_refl N))
  have heq := (f1_closure_repelling_eq_p1 n hn (saddleSeq n hn N)).mp hcl
  exact saddleSeq_ne_p1 n hn N heq

/-! ## Section 6: Map 2 (`f2`) Resolving Question 2.16 Part 3 (Oscillating Orbits Converging to a Repelling Point) -/

def fourNinths : C := C.ofR (R.ofQ (Q.mk 4 9 (Nat.zero_lt_succ 8)))

def f2 (x : Vec 2) : Vec 2 :=
  fun i =>
    if i.val = 0 then x ⟨0, by omega⟩ * x ⟨0, by omega⟩
    else fourNinths * (x ⟨0, by omega⟩ + C.ofNat 2) * x i

theorem f2_entire : IsEntire f2 := by
  intro x
  let L : Vec 2 → Vec 2 := fun h i =>
    if i.val = 0 then C.ofNat 2 * x ⟨0, by omega⟩ * h ⟨0, by omega⟩
    else fourNinths * ((x ⟨0, by omega⟩ + C.ofNat 2) * h i + x i * h ⟨0, by omega⟩)
  refine ⟨L, ?_, ?_⟩
  · constructor
    · intro u v; funext i; dsimp only [L, Vec.add]
      split
      · exact C.mul_add _ _ _
      · have h1 : (x ⟨0, by omega⟩ + C.ofNat 2) * (u i + v i) + x i * (u ⟨0, by omega⟩ + v ⟨0, by omega⟩) =
                  ((x ⟨0, by omega⟩ + C.ofNat 2) * u i + x i * u ⟨0, by omega⟩) +
                  ((x ⟨0, by omega⟩ + C.ofNat 2) * v i + x i * v ⟨0, by omega⟩) := by
          rw [C.mul_add (x ⟨0, by omega⟩ + C.ofNat 2) (u i) (v i),
              C.mul_add (x i) (u ⟨0, by omega⟩) (v ⟨0, by omega⟩)]
          rw [C.add_assoc ((x ⟨0, by omega⟩ + C.ofNat 2) * u i),
              ← C.add_assoc ((x ⟨0, by omega⟩ + C.ofNat 2) * v i) (x i * u ⟨0, by omega⟩),
              C.add_comm ((x ⟨0, by omega⟩ + C.ofNat 2) * v i) (x i * u ⟨0, by omega⟩),
              C.add_assoc (x i * u ⟨0, by omega⟩), ← C.add_assoc]
        rw [h1, C.mul_add]
    · intro c v; funext i; dsimp only [L, Vec.smul]
      split
      · rw [← C.mul_assoc, C.mul_comm (C.ofNat 2 * x ⟨0, by omega⟩) c, C.mul_assoc]
      · have h1 : (x ⟨0, by omega⟩ + C.ofNat 2) * (c * v i) = c * ((x ⟨0, by omega⟩ + C.ofNat 2) * v i) := by
          rw [← C.mul_assoc, C.mul_comm _ c, C.mul_assoc]
        have h2 : x i * (c * v ⟨0, by omega⟩) = c * (x i * v ⟨0, by omega⟩) := by
          rw [← C.mul_assoc, C.mul_comm _ c, C.mul_assoc]
        rw [h1, h2, ← C.mul_add, ← C.mul_assoc, C.mul_comm fourNinths c, C.mul_assoc]
  · intro ε hε
    have h3pos : (0 : R) < 3 := R.ofNat_pos (by omega : 0 < 3)
    let δ := ε * R.inv 3
    refine ⟨δ, R.mul_pos hε (R.inv_pos h3pos), fun h hh => ?_⟩
    have hcoord : ∀ i : Fin 2,
        C.normSq (Vec.sub (Vec.sub (f2 (Vec.add x h)) (f2 x)) (L h) i) ≤
        Vec.normSq h * Vec.normSq h := by
      intro i
      dsimp only [Vec.sub, Vec.add, f2, L]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        let a := x ⟨0, by omega⟩
        let b := h ⟨0, by omega⟩
        have h2 : C.ofNat 2 = 1 + 1 := by
          change C.ofR (R.ofNat 2) = C.ofR 1 + C.ofR 1
          rw [← C.ofR_add]; exact congrArg C.ofR (R.ofNat_add 1 1)
        have hrem : (a + b) * (a + b) - a * a - C.ofNat 2 * a * b = b * b := by
          have hexp : (a + b) * (a + b) = (a * a + (a * b + a * b)) + b * b := by
            rw [C.add_mul, C.mul_add, C.mul_add, C.mul_comm b a, C.add_assoc (a * a) (a * b),
                ← C.add_assoc (a * b) (a * b) (b * b), ← C.add_assoc (a * a)]
          have h2ab : C.ofNat 2 * a * b = a * b + a * b := by
            rw [h2, C.add_mul 1 1 a, C.one_mul, C.add_mul]
          rw [hexp, h2ab, C.sub_eq_add_neg, C.sub_eq_add_neg]
          rw [C.add_comm (a * a + (a * b + a * b)) (b * b), C.add_assoc (b * b),
              C.add_comm (a * a) (a * b + a * b), C.add_assoc (a * b + a * b) (a * a) (-(a * a)),
              C.add_neg_cancel, C.add_zero, C.add_assoc (b * b), C.add_neg_cancel, C.add_zero]
        change C.normSq ((a + b) * (a + b) - a * a - C.ofNat 2 * a * b) ≤ _
        rw [hrem, C.normSq_mul]
        have h0 := Vec.normSq_coord_le h ⟨0, by omega⟩
        exact R.le_trans (R.mul_le_mul_of_nonneg_right h0 (C.normSq_nonneg b))
          (R.mul_le_mul_of_nonneg_left h0 (Vec.normSq_nonneg h))
      · simp only [hi, ↓reduceIte]
        let a := x ⟨0, by omega⟩ + C.ofNat 2
        let b := h ⟨0, by omega⟩
        let c := x i
        let d := h i
        have hsum : x ⟨0, by omega⟩ + h ⟨0, by omega⟩ + C.ofNat 2 = a + b := by
          dsimp only [a, b]; rw [C.add_assoc, C.add_comm (h ⟨0, by omega⟩) (C.ofNat 2), ← C.add_assoc]
        rw [hsum]
        have hrem : fourNinths * (a + b) * (c + d) - fourNinths * a * c -
                    fourNinths * (a * d + c * b) = fourNinths * (b * d) := by
          rw [C.mul_assoc fourNinths (a + b), C.mul_assoc fourNinths a c,
              C.sub_eq_add_neg, C.sub_eq_add_neg, ← C.mul_neg fourNinths (a * c),
              ← C.mul_neg fourNinths (a * d + c * b), ← C.mul_add, ← C.mul_add]
          congr 1
          have hexp : (a + b) * (c + d) = (a * c + (a * d + c * b)) + b * d := by
            rw [C.add_mul, C.mul_add, C.mul_add, C.mul_comm b c, C.add_assoc (a * c) (a * d),
                ← C.add_assoc (a * d) (c * b) (b * d), ← C.add_assoc (a * c)]
          rw [hexp, C.add_comm (a * c + (a * d + c * b)) (b * d), C.add_assoc (b * d),
              C.add_comm (a * c) (a * d + c * b), C.add_assoc (a * d + c * b) (a * c) (-(a * c)),
              C.add_neg_cancel, C.add_zero, C.add_assoc (b * d), C.add_neg_cancel, C.add_zero]
        change C.normSq (fourNinths * (a + b) * (c + d) - fourNinths * a * c - fourNinths * (a * d + c * b)) ≤ _
        rw [hrem, C.normSq_mul, C.normSq_mul]
        have h49 : C.normSq fourNinths ≤ 1 := by
          unfold fourNinths; rw [C.normSq_ofR, ← R.ofQ_mul]
          exact R.ofQ_le (by change QRep.le _ _; decide)
        have h0 := Vec.normSq_coord_le h ⟨0, by omega⟩
        have hi' := Vec.normSq_coord_le h i
        have hprod : C.normSq b * C.normSq d ≤ Vec.normSq h * Vec.normSq h :=
          R.le_trans (R.mul_le_mul_of_nonneg_right h0 (C.normSq_nonneg d))
            (R.mul_le_mul_of_nonneg_left hi' (Vec.normSq_nonneg h))
        have h1 := R.mul_le_mul_of_nonneg_right h49 (R.mul_nonneg (C.normSq_nonneg b) (C.normSq_nonneg d))
        rw [R.one_mul] at h1
        exact R.le_trans h1 hprod
    have hsum : Vec.normSq (Vec.sub (Vec.sub (f2 (Vec.add x h)) (f2 x)) (L h)) ≤
                2 * (Vec.normSq h * Vec.normSq h) := by
      have hconst : C.rsum (fun _ => Vec.normSq h * Vec.normSq h) 2 = 2 * (Vec.normSq h * Vec.normSq h) := by
        rw [C.rsum_succ, C.rsum_succ, C.rsum_zero, R.zero_add]
        have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
        rw [← h11, R.add_mul, R.one_mul]
      rw [← hconst]; unfold Vec.normSq
      apply C.rsum_le_rsum; intro k; split
      · rename_i hk; exact hcoord ⟨k, hk⟩
      · exact R.mul_nonneg (Vec.normSq_nonneg h) (Vec.normSq_nonneg h)
    have h2δ : 2 * (δ * δ) ≤ ε * ε := by
      dsimp only [δ]
      have h29 : (2 : R) * (R.inv 3 * R.inv 3) ≤ 1 := by
        change R.ofQ 2 * ((R.ofNat 3).inv * (R.ofNat 3).inv) ≤ R.ofQ 1
        rw [C.R_ofQ_inv_ofNat 3 (Nat.zero_lt_succ 2)]
        simp only [← R.ofQ_mul]
        exact R.ofQ_le (by change QRep.le _ _; decide)
      have heq : 2 * (ε * R.inv 3 * (ε * R.inv 3)) = (2 * (R.inv 3 * R.inv 3)) * (ε * ε) := by
        rw [R.mul_assoc ε (R.inv 3) (ε * R.inv 3), R.mul_comm (R.inv 3) (ε * R.inv 3),
            R.mul_assoc ε (R.inv 3) (R.inv 3), ← R.mul_assoc ε ε, R.mul_comm (ε * ε), ← R.mul_assoc]
      rw [heq]
      have s := R.mul_le_mul_of_nonneg_right h29 (R.mul_nonneg (R.le_of_lt hε) (R.le_of_lt hε))
      rwa [R.one_mul] at s
    have h1 : 2 * Vec.normSq h ≤ ε * ε :=
      R.le_trans (R.mul_le_mul_of_nonneg_left (R.le_of_lt hh) (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2)))) h2δ
    rw [← R.mul_assoc] at hsum
    exact R.le_trans hsum (R.mul_le_mul_of_nonneg_right h1 (Vec.normSq_nonneg h))

theorem f2_p1_repelling : IsRepellingPeriodic f2 1 (p1 2 (Nat.le_refl 2)) := by
  have hfix : iter f2 1 (p1 2 (Nat.le_refl 2)) = p1 2 (Nat.le_refl 2) := by
    funext i; dsimp only [iter, f2, p1]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte, C.mul_one]
    · simp only [hi, ↓reduceIte, C.mul_zero]
  let d : Fin 2 → C := fun i => if i.val = 0 then C.ofNat 2 else fourNinths * C.ofNat 3
  have hderiv : HasFrechetDerivAt (iter f2 1) (diagLinear d) (p1 2 (Nat.le_refl 2)) := by
    refine ⟨diagLinear_isCLinear d, fun ε hε => ?_⟩
    -- At p1 = (1, 0), f2(p1 + h) - f2(p1) - diag(2, 4/3) h = (h0^2, 4/9 * h0 * h1)
    have h3pos : (0 : R) < 3 := R.ofNat_pos (by omega : 0 < 3)
    let δ := ε * R.inv 3
    refine ⟨δ, R.mul_pos hε (R.inv_pos h3pos), fun h hh => ?_⟩
    have hcoord : ∀ i : Fin 2,
        C.normSq (Vec.sub (Vec.sub (iter f2 1 (Vec.add (p1 2 (Nat.le_refl 2)) h)) (iter f2 1 (p1 2 (Nat.le_refl 2)))) (diagLinear d h) i) ≤
        Vec.normSq h * Vec.normSq h := by
      intro i
      dsimp only [Vec.sub, Vec.add, iter, f2, diagLinear, d, p1]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]
        let b := h ⟨0, by omega⟩
        have h2 : C.ofNat 2 = 1 + 1 := by
          change C.ofR (R.ofNat 2) = C.ofR 1 + C.ofR 1
          rw [← C.ofR_add]; exact congrArg C.ofR (R.ofNat_add 1 1)
        have hrem : (1 + b) * (1 + b) - 1 * 1 - C.ofNat 2 * b = b * b := by
          have hexp : (1 + b) * (1 + b) = (1 + (b + b)) + b * b := by
            rw [C.add_mul, C.mul_add, C.mul_add, C.one_mul, C.one_mul, C.mul_one, C.add_assoc 1 b,
                ← C.add_assoc b b (b * b), ← C.add_assoc 1]
          have h2b : C.ofNat 2 * b = b + b := by rw [h2, C.add_mul, C.one_mul]
          rw [hexp, C.mul_one, h2b, C.sub_eq_add_neg, C.sub_eq_add_neg,
              C.add_comm (1 + (b + b)) (b * b), C.add_assoc (b * b),
              C.add_comm 1 (b + b), C.add_assoc (b + b) 1 (-1),
              C.add_neg_cancel, C.add_zero, C.add_assoc (b * b), C.add_neg_cancel, C.add_zero]
        change C.normSq ((1 + b) * (1 + b) - 1 * 1 - C.ofNat 2 * b) ≤ _
        rw [hrem, C.normSq_mul]
        have h0 := Vec.normSq_coord_le h ⟨0, by omega⟩
        exact R.le_trans (R.mul_le_mul_of_nonneg_right h0 (C.normSq_nonneg b))
          (R.mul_le_mul_of_nonneg_left h0 (Vec.normSq_nonneg h))
      · simp only [hi, ↓reduceIte, C.zero_add, C.mul_zero]
        have hneg0 : -(0 : C) = 0 := C.ext R.neg_zero R.neg_zero
        have h12 : (1 : C) + C.ofNat 2 = C.ofNat 3 := by
          change C.ofR 1 + C.ofR (R.ofNat 2) = C.ofR (R.ofNat 3)
          rw [← C.ofR_add]; exact congrArg C.ofR (R.ofNat_add 1 2).symm
        have hrem : fourNinths * (1 + h ⟨0, by omega⟩ + C.ofNat 2) * h i - 0 -
                    fourNinths * C.ofNat 3 * h i = fourNinths * (h ⟨0, by omega⟩ * h i) := by
          rw [C.add_assoc 1 (h ⟨0, by omega⟩) (C.ofNat 2), C.add_comm (h ⟨0, by omega⟩) (C.ofNat 2),
              ← C.add_assoc 1 (C.ofNat 2), h12, C.sub_eq_add_neg _ 0, hneg0, C.add_zero,
              C.mul_add fourNinths (C.ofNat 3) (h ⟨0, by omega⟩), C.add_mul,
              C.sub_eq_add_neg, C.add_comm (fourNinths * C.ofNat 3 * h i), C.add_assoc,
              C.add_neg_cancel, C.add_zero, C.mul_assoc]
        rw [hrem, C.normSq_mul, C.normSq_mul]
        have h49 : C.normSq fourNinths ≤ 1 := by
          unfold fourNinths; rw [C.normSq_ofR, ← R.ofQ_mul]
          exact R.ofQ_le (by change QRep.le _ _; decide)
        have h0 := Vec.normSq_coord_le h ⟨0, by omega⟩
        have hi' := Vec.normSq_coord_le h i
        have hprod := R.le_trans (R.mul_le_mul_of_nonneg_right h0 (C.normSq_nonneg (h i)))
          (R.mul_le_mul_of_nonneg_left hi' (Vec.normSq_nonneg h))
        have h1 := R.mul_le_mul_of_nonneg_right h49 (R.mul_nonneg (C.normSq_nonneg (h ⟨0, by omega⟩)) (C.normSq_nonneg (h i)))
        rw [R.one_mul] at h1
        exact R.le_trans h1 hprod
    have hsum : Vec.normSq (Vec.sub (Vec.sub (iter f2 1 (Vec.add (p1 2 (Nat.le_refl 2)) h)) (iter f2 1 (p1 2 (Nat.le_refl 2)))) (diagLinear d h)) ≤
                2 * (Vec.normSq h * Vec.normSq h) := by
      have hconst : C.rsum (fun _ => Vec.normSq h * Vec.normSq h) 2 = 2 * (Vec.normSq h * Vec.normSq h) := by
        rw [C.rsum_succ, C.rsum_succ, C.rsum_zero, R.zero_add]
        have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
        rw [← h11, R.add_mul, R.one_mul]
      rw [← hconst]; unfold Vec.normSq
      apply C.rsum_le_rsum; intro k; split
      · rename_i hk; exact hcoord ⟨k, hk⟩
      · exact R.mul_nonneg (Vec.normSq_nonneg h) (Vec.normSq_nonneg h)
    have h2δ : 2 * (δ * δ) ≤ ε * ε := by
      dsimp only [δ]
      have h29 : (2 : R) * (R.inv 3 * R.inv 3) ≤ 1 := by
        change R.ofQ 2 * ((R.ofNat 3).inv * (R.ofNat 3).inv) ≤ R.ofQ 1
        rw [C.R_ofQ_inv_ofNat 3 (Nat.zero_lt_succ 2)]
        simp only [← R.ofQ_mul]
        exact R.ofQ_le (by change QRep.le _ _; decide)
      have heq : 2 * (ε * R.inv 3 * (ε * R.inv 3)) = (2 * (R.inv 3 * R.inv 3)) * (ε * ε) := by
        rw [R.mul_assoc ε (R.inv 3) (ε * R.inv 3), R.mul_comm (R.inv 3) (ε * R.inv 3),
            R.mul_assoc ε (R.inv 3) (R.inv 3), ← R.mul_assoc ε ε, R.mul_comm (ε * ε), ← R.mul_assoc]
      rw [heq]
      have s := R.mul_le_mul_of_nonneg_right h29 (R.mul_nonneg (R.le_of_lt hε) (R.le_of_lt hε))
      rwa [R.one_mul] at s
    have h1 : 2 * Vec.normSq h ≤ ε * ε :=
      R.le_trans (R.mul_le_mul_of_nonneg_left (R.le_of_lt hh) (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2)))) h2δ
    rw [← R.mul_assoc] at hsum
    exact R.le_trans hsum (R.mul_le_mul_of_nonneg_right h1 (Vec.normSq_nonneg h))
  refine ⟨Nat.le_refl 1, hfix, diagLinear d, hderiv, fun lam hlam => ?_⟩
  obtain ⟨i, hi⟩ := diagLinear_eigenvalue_mem d hlam
  rw [hi]; dsimp only [d]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    change 1 < C.normSq (C.ofR (R.ofNat 2))
    rw [C.normSq_ofR]
    exact R.ofQ_lt ⟨by change (1 : Int) * 1 ≤ (2 * 2) * 1; omega, by
      intro h; have := Quotient.exact h; change (1 : Int) * 1 = (2 * 2) * 1 at this; omega⟩
  · simp only [hi0, ↓reduceIte]
    have hval : fourNinths * C.ofNat 3 = C.ofR (R.ofQ (Q.mk 4 3 (Nat.zero_lt_succ 2))) := by
      unfold fourNinths C.ofNat; rw [← C.ofR_mul]
      congr 1; change R.ofQ (Q.mk 4 9 (Nat.zero_lt_succ 8)) * R.ofQ (Q.ofNat 3) = R.ofQ (Q.mk 4 3 (Nat.zero_lt_succ 2))
      rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
    rw [hval, C.normSq_ofR, ← R.ofQ_mul]
    exact R.ofQ_lt ⟨by change QRep.le _ _; decide, by
      intro h; have := Quotient.exact h; exact absurd this (by decide)⟩

-- Exact normSq of the fiber multiplier a2(z) = 4/9 * (z + 2) on the unit circle
theorem a2_normSq_eq (α : R) :
    C.normSq (fourNinths * (C.cexpI (2 * C.pi * α) + C.ofNat 2)) =
    R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) * (5 + 4 * C.cos (2 * C.pi * α)) := by
  rw [C.normSq_mul]
  have h49 : C.normSq fourNinths = R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) := by
    unfold fourNinths; rw [C.normSq_ofR, ← R.ofQ_mul]
    exact congrArg R.ofQ (Quotient.sound (by decide))
  rw [h49]; congr 1
  let c := C.cos (2 * C.pi * α)
  let s := C.sin (2 * C.pi * α)
  have hcs : c * c + s * s = 1 := C.normSq_cexpI (2 * C.pi * α)
  change (c + 2) * (c + 2) + (s + 0) * (s + 0) = 5 + 4 * c
  rw [R.add_zero, R.add_mul, R.mul_add, R.mul_add, R.mul_comm 2 c]
  have h2c : c * 2 + c * 2 = 4 * c := by
    rw [R.mul_comm c 2, ← R.add_mul]
    exact congrArg (· * c) (R.ofNat_add 2 2).symm
  have h22 : (2 : R) * 2 = 4 := (R.ofNat_mul 2 2).symm
  have h14 : (1 : R) + 4 = 5 := (R.ofNat_add 1 4).symm
  rw [R.add_assoc (c * c) (c * 2), ← R.add_assoc (c * 2) (c * 2) (2 * 2), h2c, h22,
      R.add_assoc (c * c) (4 * c + 4) (s * s), R.add_comm (4 * c + 4) (s * s),
      ← R.add_assoc (c * c) (s * s), hcs, R.add_comm (4 * c) 4, ← R.add_assoc 1 4, h14]

theorem a2_normSq_bounds (α : R) :
    R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ≤ C.normSq (fourNinths * (C.cexpI (2 * C.pi * α) + C.ofNat 2)) ∧
    C.normSq (fourNinths * (C.cexpI (2 * C.pi * α) + C.ofNat 2)) ≤ R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) := by
  rw [a2_normSq_eq]
  have hcos_abs : R.abs (C.cos (2 * C.pi * α)) ≤ 1 := by
    have hns : C.cos (2 * C.pi * α) * C.cos (2 * C.pi * α) + C.sin (2 * C.pi * α) * C.sin (2 * C.pi * α) = 1 :=
      C.normSq_cexpI _
    have hsq_nn : ∀ t : R, 0 ≤ t * t := fun t => by
      cases R.le_total 0 t with
      | inl h => exact R.mul_nonneg h h
      | inr h =>
        have hnx : 0 ≤ -t := by rw [← R.neg_zero]; exact R.neg_le_neg h
        have := R.mul_nonneg hnx hnx; rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
    have hle1 : C.cos (2 * C.pi * α) * C.cos (2 * C.pi * α) ≤ 1 := by
      have := R.add_le_add_left (hsq_nn (C.sin (2 * C.pi * α))) (C.cos (2 * C.pi * α) * C.cos (2 * C.pi * α))
      rw [R.add_zero, hns] at this; exact this
    exact Classical.byContradiction fun hnot => by
      have hgt : (1 : R) < R.abs (C.cos (2 * C.pi * α)) := R.lt_iff_not_le.mpr hnot
      have h1pos : (0 : R) < 1 := R.ofNat_pos (by omega : 0 < 1)
      have hsq : 1 < R.abs (C.cos (2 * C.pi * α)) * R.abs (C.cos (2 * C.pi * α)) := by
        have s1 := R.mul_lt_mul_of_pos_right hgt h1pos
        have s2 := R.mul_lt_mul_of_pos_left hgt (R.lt_trans h1pos hgt)
        rw [R.one_mul, R.mul_one] at s1; rw [R.mul_one] at s2
        exact R.lt_trans s1 s2
      rw [← R.abs_mul, R.abs_of_nonneg (hsq_nn _)] at hsq
      exact (R.lt_iff_not_le.mp hsq) hle1
  have ⟨hge_m1, hle_p1⟩ := R.abs_le_iff.mp hcos_abs
  have h1681_nn : (0 : R) ≤ R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) :=
    R.ofQ_le (by change QRep.le _ _; decide)
  have h4pos : (0 : R) < 4 := R.ofNat_pos (by omega : 0 < 4)
  constructor
  · have h1 : (1 : R) ≤ 5 + 4 * C.cos (2 * C.pi * α) := by
      have s := R.add_le_add_left (R.mul_le_mul_of_nonneg_left hge_m1 (R.le_of_lt h4pos)) 5
      have heq : (5 : R) + 4 * (-1) = 1 := by
        rw [R.mul_neg, R.mul_one]
        change R.ofQ 5 + -R.ofQ 4 = R.ofQ 1
        rw [← R.ofQ_neg, ← R.ofQ_add]; exact congrArg R.ofQ (Quotient.sound (by decide))
      rwa [heq] at s
    have := R.mul_le_mul_of_nonneg_left h1 h1681_nn
    rwa [R.mul_one] at this
  · have h9 : 5 + 4 * C.cos (2 * C.pi * α) ≤ 9 := by
      have s := R.add_le_add_left (R.mul_le_mul_of_nonneg_left hle_p1 (R.le_of_lt h4pos)) 5
      rw [R.mul_one] at s
      have heq : (5 : R) + 4 = 9 := (R.ofNat_add 5 4).symm
      rwa [heq] at s
    have hm := R.mul_le_mul_of_nonneg_left h9 h1681_nn
    have heq : R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) * 9 = R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) := by
      change R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) * R.ofQ 9 = _
      rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
    rwa [heq] at hm

theorem a2_normSq_expand {α : R} (h0 : 0 ≤ α) (h1 : α ≤ R.ofQ (Q.mk 1 8 (Nat.zero_lt_succ 7))) :
    R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ≤ C.normSq (fourNinths * (C.cexpI (2 * C.pi * α) + C.ofNat 2)) := by
  rw [a2_normSq_eq]
  have hcos := C.cos_ge_half_of_le_eighth h0 h1
  have h4pos : (0 : R) < 4 := R.ofNat_pos (by omega : 0 < 4)
  have h7 : (7 : R) ≤ 5 + 4 * C.cos (2 * C.pi * α) := by
    have s := R.add_le_add_left (R.mul_le_mul_of_nonneg_left hcos (R.le_of_lt h4pos)) 5
    have heq : (5 : R) + 4 * R.ofQ (Q.mk 1 2 (Nat.zero_lt_succ 1)) = 7 := by
      change R.ofQ 5 + R.ofQ 4 * R.ofQ (Q.mk 1 2 (Nat.zero_lt_succ 1)) = R.ofQ 7
      rw [← R.ofQ_mul, ← R.ofQ_add]; exact congrArg R.ofQ (Quotient.sound (by decide))
    rwa [heq] at s
  have h1681_nn : (0 : R) ≤ R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) :=
    R.ofQ_le (by change QRep.le _ _; decide)
  have hm := R.mul_le_mul_of_nonneg_left h7 h1681_nn
  have hle : R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ≤ R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) * 7 := by
    change R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ≤ R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) * R.ofQ 7
    rw [← R.ofQ_mul]; exact R.ofQ_le (by change QRep.le _ _; decide)
  exact R.le_trans hle hm

theorem a2_normSq_contract {α : R}
    (h1 : R.ofQ (Q.mk 5 16 (Nat.zero_lt_succ 15)) ≤ α) (h2 : α ≤ R.ofQ (Q.mk 11 16 (Nat.zero_lt_succ 15))) :
    C.normSq (fourNinths * (C.cexpI (2 * C.pi * α) + C.ofNat 2)) ≤ R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) := by
  rw [a2_normSq_eq]
  have hcos := C.cos_le_neg_quarter h1 h2
  have h4pos : (0 : R) < 4 := R.ofNat_pos (by omega : 0 < 4)
  have h4 : 5 + 4 * C.cos (2 * C.pi * α) ≤ 4 := by
    have s := R.add_le_add_left (R.mul_le_mul_of_nonneg_left hcos (R.le_of_lt h4pos)) 5
    have heq : (5 : R) + 4 * R.ofQ (Q.mk (-1) 4 (Nat.zero_lt_succ 3)) = 4 := by
      change R.ofQ 5 + R.ofQ 4 * R.ofQ (Q.mk (-1) 4 (Nat.zero_lt_succ 3)) = R.ofQ 4
      rw [← R.ofQ_mul, ← R.ofQ_add]; exact congrArg R.ofQ (Quotient.sound (by decide))
    rwa [heq] at s
  have h1681_nn : (0 : R) ≤ R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) :=
    R.ofQ_le (by change QRep.le _ _; decide)
  have hm := R.mul_le_mul_of_nonneg_left h4 h1681_nn
  have heq : R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) * 4 = R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) := by
    change R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) * R.ofQ 4 = _
    rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
  rwa [heq] at hm

-- Binary series representation: binVal b hb = ∑_{j=0}^∞ b(j) * (1/2)^(j+1)
noncomputable def binPartial (b : Nat → Nat) (N : Nat) : R :=
  C.rsum (fun j => R.ofNat (b j) * ((1 : R) / 2) ^ (j + 1)) N

theorem binPartial_cauchy (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) : R.IsCauchy (binPartial b) := by
  intro ε hε
  obtain ⟨N, hN⟩ := R.archimedean_pow2 hε
  have hhalf_nn : (0 : R) ≤ (1 : R) / 2 := R.le_of_lt (R.half_pos (R.ofNat_pos (by omega : 0 < 1)))
  have hpow_eq : ∀ t : Nat, ((1 : R) / 2) ^ t = (1 : R) / ((2 : R) ^ t) := fun t => by
    induction t with
    | zero =>
      rw [R.pow_zero, R.pow_zero]; change (1 : R) = 1 * R.inv 1
      have h1 : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_ne_one.symm; rwa [R.one_mul] at this
      rw [h1, R.mul_one]
    | succ t iht =>
      rw [R.pow_succ, R.pow_succ, iht]
      change ((1 : R) * R.inv ((2 : R) ^ t)) * (1 * R.inv 2) = 1 * R.inv ((2 : R) ^ t * 2)
      rw [R.one_mul, R.one_mul, R.one_mul]
      have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
      have hpt := R.pow_pos h2pos t
      have h1 : ((2 : R) ^ t * 2) * (R.inv ((2 : R) ^ t) * R.inv 2) = 1 := by
        rw [R.mul_assoc ((2 : R) ^ t) 2, ← R.mul_assoc 2 (R.inv ((2 : R) ^ t)) (R.inv 2),
            R.mul_comm 2 (R.inv ((2 : R) ^ t)), R.mul_assoc (R.inv ((2 : R) ^ t)) 2 (R.inv 2),
            R.mul_inv_cancel h2pos.2.symm, R.mul_one, R.mul_inv_cancel hpt.2.symm]
      have h2 := congrArg (fun u => R.inv ((2 : R) ^ t * 2) * u) h1
      rw [← R.mul_assoc, R.mul_comm (R.inv ((2 : R) ^ t * 2)) ((2 : R) ^ t * 2),
          R.mul_inv_cancel (R.mul_pos hpt h2pos).2.symm, R.one_mul, R.mul_one] at h2
      exact h2
  have hmono : ∀ a b' : Nat, a ≤ b' → ((1 : R) / 2) ^ b' ≤ ((1 : R) / 2) ^ a := fun a b' hab => by
    have hba : b' = a + (b' - a) := by omega
    rw [hba, R.pow_add]
    have hle1 : (1 : R) / 2 ≤ 1 := by
      have := R.add_le_add_left hhalf_nn ((1 : R) / 2); rwa [R.add_zero, R.half_add_half] at this
    have hp1 : ((1 : R) / 2) ^ (b' - a) ≤ 1 := by
      have s := R.pow_le_pow hhalf_nn hle1 (b' - a)
      have h1p : ∀ t : Nat, (1 : R) ^ t = 1 := fun t => by induction t with | zero => rfl | succ t iht => rw [R.pow_succ, iht, R.mul_one]
      rwa [h1p (b' - a)] at s
    have := R.mul_le_mul_of_nonneg_left hp1 (R.pow_nonneg hhalf_nn a); rwa [R.mul_one] at this
  refine ⟨N, fun m n hm hn => ?_⟩
  have hcase : ∀ p q : Nat, N ≤ p → p ≤ q → R.abs (binPartial b q - binPartial b p) < ε := fun p q hp hpq => by
    have hqp : q = p + (q - p) := by omega
    have hdiff : binPartial b q - binPartial b p =
                 C.rsum (fun k => R.ofNat (b (p + k)) * ((1 : R) / 2) ^ (p + k + 1)) (q - p) := by
      unfold binPartial
      have hsp := C.rsum_split (fun j => R.ofNat (b j) * ((1 : R) / 2) ^ (j + 1)) p (q - p)
      rw [← hqp] at hsp
      rw [hsp, R.sub_eq_add_neg, R.add_comm (C.rsum _ p), R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [hdiff]
    have hnn : 0 ≤ C.rsum (fun k => R.ofNat (b (p + k)) * ((1 : R) / 2) ^ (p + k + 1)) (q - p) :=
      C.rsum_nonneg (fun k => R.mul_nonneg (R.ofNat_le_ofNat (Nat.zero_le _)) (R.pow_nonneg hhalf_nn _)) _
    rw [R.abs_of_nonneg hnn]
    have hle_sum : C.rsum (fun k => R.ofNat (b (p + k)) * ((1 : R) / 2) ^ (p + k + 1)) (q - p) ≤
                   ((1 : R) / 2) ^ (p + 1) * C.rsum (fun k => ((1 : R) / 2) ^ k) (q - p) := by
      rw [← C.rsum_mul_left]
      apply C.rsum_le_rsum; intro k
      have hb1 : R.ofNat (b (p + k)) ≤ 1 := R.ofNat_le_ofNat (hb (p + k))
      have s1 := R.mul_le_mul_of_nonneg_right hb1 (R.pow_nonneg hhalf_nn (p + k + 1))
      rw [R.one_mul] at s1
      have hpow_sp : ((1 : R) / 2) ^ (p + k + 1) = ((1 : R) / 2) ^ (p + 1) * ((1 : R) / 2) ^ k := by
        have : p + k + 1 = (p + 1) + k := by omega
        rw [this, R.pow_add]
      rw [← hpow_sp]; exact s1
    have hle2 : ((1 : R) / 2) ^ (p + 1) * C.rsum (fun k => ((1 : R) / 2) ^ k) (q - p) ≤ ((1 : R) / 2) ^ p := by
      have s1 := R.mul_le_mul_of_nonneg_left (C.rsum_geom_half (q - p)) (R.pow_nonneg hhalf_nn (p + 1))
      have heq : ((1 : R) / 2) ^ (p + 1) * 2 = ((1 : R) / 2) ^ p := by
        rw [R.pow_succ, R.mul_assoc]
        have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
        have h1 : ((1 : R) / 2) * 2 = 1 := by
          change (1 * R.inv 2) * 2 = 1
          rw [R.one_mul, R.mul_comm, R.mul_inv_cancel h2pos.2.symm]
        rw [h1, R.mul_one]
      rwa [heq] at s1
    have hleN : ((1 : R) / 2) ^ p ≤ ((1 : R) / 2) ^ N := hmono N p hp
    rw [hpow_eq N] at hleN
    exact R.lt_of_le_of_lt (R.le_trans hle_sum (R.le_trans hle2 hleN)) hN
  cases Nat.le_total m n with
  | inl hmn => rw [R.abs_sub_comm]; exact hcase m n hm hmn
  | inr hnm => exact hcase n m hn hnm

noncomputable def binVal (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) : R :=
  Classical.choose (R.cauchy_complete (binPartial_cauchy b hb))

theorem binVal_tendsto (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) : R.Tendsto (binPartial b) (binVal b hb) :=
  Classical.choose_spec (R.cauchy_complete (binPartial_cauchy b hb))

theorem binVal_bounds (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) : 0 ≤ binVal b hb ∧ binVal b hb ≤ 1 := by
  have hhalf_nn : (0 : R) ≤ (1 : R) / 2 := R.le_of_lt (R.half_pos (R.ofNat_pos (by omega : 0 < 1)))
  constructor
  · exact R.tendsto_ge_of_ge (binVal_tendsto b hb) ⟨0, fun N _ =>
      C.rsum_nonneg (fun j => R.mul_nonneg (R.ofNat_le_ofNat (Nat.zero_le _)) (R.pow_nonneg hhalf_nn _)) N⟩
  · refine R.tendsto_le_of_le (binVal_tendsto b hb) ⟨0, fun N _ => ?_⟩
    unfold binPartial
    have h1 : C.rsum (fun j => R.ofNat (b j) * ((1 : R) / 2) ^ (j + 1)) N ≤
              ((1 : R) / 2) * C.rsum (fun j => ((1 : R) / 2) ^ j) N := by
      rw [← C.rsum_mul_left]
      apply C.rsum_le_rsum; intro j
      have hbj : R.ofNat (b j) ≤ 1 := R.ofNat_le_ofNat (hb j)
      have s := R.mul_le_mul_of_nonneg_right hbj (R.pow_nonneg hhalf_nn (j + 1))
      rw [R.one_mul] at s
      have hp : ((1 : R) / 2) ^ (j + 1) = (1 / 2) * ((1 : R) / 2) ^ j := by
        rw [R.pow_succ, R.mul_comm]
      rw [← hp]; exact s
    have h2 := R.mul_le_mul_of_nonneg_left (C.rsum_geom_half N) hhalf_nn
    have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
    have h12 : ((1 : R) / 2) * 2 = 1 := by
      change (1 * R.inv 2) * 2 = 1
      rw [R.one_mul, R.mul_comm, R.mul_inv_cancel h2pos.2.symm]
    rw [h12] at h2
    exact R.le_trans h1 h2

theorem binVal_shift (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) :
    2 * binVal b hb = R.ofNat (b 0) + binVal (fun j => b (j + 1)) (fun j => hb (j + 1)) := by
  have hpart : ∀ N : Nat, 2 * binPartial b (N + 1) = R.ofNat (b 0) + binPartial (fun j => b (j + 1)) N := by
    intro N
    have hshift : ∀ f : Nat → R, ∀ t : Nat, C.rsum f (t + 1) = f 0 + C.rsum (fun k => f (k + 1)) t := by
      intro f t; induction t with
      | zero => rw [C.rsum_succ, C.rsum_zero, R.zero_add, C.rsum_zero, R.add_zero]
      | succ t iht => rw [C.rsum_succ f (t + 1), iht, C.rsum_succ (fun k => f (k + 1)) t, R.add_assoc]
    unfold binPartial
    rw [hshift _ N, R.mul_add, ← C.rsum_mul_left]
    have h2h : (2 : R) * ((1 : R) / 2) = 1 := by
      change (2 : R) * (1 * R.inv 2) = 1
      rw [R.one_mul]; exact R.mul_inv_cancel (R.ofNat_pos (by omega : 0 < 2)).2.symm
    have h0 : 2 * (R.ofNat (b 0) * ((1 : R) / 2) ^ 1) = R.ofNat (b 0) := by
      rw [R.pow_succ, R.pow_zero, R.one_mul, R.mul_comm (R.ofNat (b 0)), ← R.mul_assoc, h2h, R.one_mul]
    rw [h0]
    congr 1; congr 1; funext j
    rw [R.pow_succ ((1 : R) / 2) (j + 1), R.mul_comm (((1 : R) / 2) ^ (j + 1)) ((1 : R) / 2),
        ← R.mul_assoc (R.ofNat (b (j + 1))), R.mul_comm (R.ofNat (b (j + 1))) ((1 : R) / 2),
        ← R.mul_assoc 2 ((1 : R) / 2 * R.ofNat (b (j + 1))), ← R.mul_assoc 2 ((1 : R) / 2), h2h, R.one_mul]
  have ht_lhs : R.Tendsto (fun N => 2 * binPartial b (N + 1)) (2 * binVal b hb) :=
    R.tendsto_mul (R.tendsto_const 2) (C.tendsto_subseq (binVal_tendsto b hb) (fun N => N + 1) (fun N => by omega))
  have ht_rhs : R.Tendsto (fun N => R.ofNat (b 0) + binPartial (fun j => b (j + 1)) N)
      (R.ofNat (b 0) + binVal (fun j => b (j + 1)) (fun j => hb (j + 1))) :=
    R.tendsto_add (R.tendsto_const _) (binVal_tendsto _ _)
  have hfun : (fun N => 2 * binPartial b (N + 1)) = (fun N => R.ofNat (b 0) + binPartial (fun j => b (j + 1)) N) :=
    funext hpart
  rw [hfun] at ht_lhs
  exact R.tendsto_unique ht_lhs ht_rhs

theorem binVal_shift_k (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) (k : Nat) :
    ∃ M : Nat, (2 : R) ^ k * binVal b hb = R.ofNat M + binVal (fun j => b (k + j)) (fun j => hb (k + j)) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [R.pow_zero, R.one_mul]; change binVal b hb = 0 + binVal (fun j => b (0 + j)) _
    rw [R.zero_add]
    have hfun : (fun j => b (0 + j)) = b := funext fun j => by rw [Nat.zero_add]
    exact R.tendsto_unique (binVal_tendsto b hb) (by
      have ht := binVal_tendsto (fun j => b (0 + j)) (fun j => hb (0 + j))
      simpa only [hfun] using ht)
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨2 * M + b k, ?_⟩
    rw [R.pow_succ, R.mul_comm ((2 : R) ^ k) 2, R.mul_assoc, hM, R.mul_add]
    have h2M : (2 : R) * R.ofNat M = R.ofNat (2 * M) := (R.ofNat_mul 2 M).symm
    rw [h2M, binVal_shift (fun j => b (k + j)) (fun j => hb (k + j)), Nat.add_zero,
        ← R.add_assoc, ← R.ofNat_add]
    congr 1
    have hfun : (fun j => b (k + (j + 1))) = (fun j => b ((k + 1) + j)) :=
      funext fun j => by congr 1; omega
    exact R.tendsto_unique (binVal_tendsto (fun j => b (k + (j + 1))) (fun j => hb (k + (j + 1)))) (by
      have ht := binVal_tendsto (fun j => b ((k + 1) + j)) (fun j => hb ((k + 1) + j))
      have hpart_eq : binPartial (fun j => b (k + (j + 1))) = binPartial (fun j => b ((k + 1) + j)) := by
        rw [hfun]
      rwa [← hpart_eq] at ht)

theorem binVal_leading_zeros (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) (k : Nat) (hz : ∀ j < k, b j = 0) :
    binVal b hb ≤ ((1 : R) / 2) ^ k := by
  have hpart : ∀ N : Nat, binPartial b N ≤ ((1 : R) / 2) ^ k := by
    intro N
    have hhalf_nn : (0 : R) ≤ (1 : R) / 2 := R.le_of_lt (R.half_pos (R.ofNat_pos (by omega : 0 < 1)))
    by_cases hNk : N ≤ k
    · have h0 : binPartial b N = 0 := by
        unfold binPartial
        have hgen : ∀ t : Nat, t ≤ k → C.rsum (fun j => R.ofNat (b j) * ((1 : R) / 2) ^ (j + 1)) t = 0 := by
          intro t ht; induction t with
          | zero => rfl
          | succ t iht =>
            rw [C.rsum_succ, iht (by omega), R.zero_add, hz t (by omega)]
            change (0 : R) * _ = 0; rw [R.zero_mul]
        exact hgen N hNk
      rw [h0]; exact R.pow_nonneg hhalf_nn k
    · have hsp : binPartial b N = binPartial b k + C.rsum (fun j => R.ofNat (b (k + j)) * ((1 : R) / 2) ^ (k + j + 1)) (N - k) := by
        unfold binPartial
        have hN : N = k + (N - k) := by omega
        have s := C.rsum_split (fun j => R.ofNat (b j) * ((1 : R) / 2) ^ (j + 1)) k (N - k)
        rwa [← hN] at s
      have hk0 : binPartial b k = 0 := by
        unfold binPartial
        have hgen : ∀ t : Nat, t ≤ k → C.rsum (fun j => R.ofNat (b j) * ((1 : R) / 2) ^ (j + 1)) t = 0 := by
          intro t ht; induction t with
          | zero => rfl
          | succ t iht =>
            rw [C.rsum_succ, iht (by omega), R.zero_add, hz t (by omega)]
            change (0 : R) * _ = 0; rw [R.zero_mul]
        exact hgen k (Nat.le_refl k)
      rw [hsp, hk0, R.zero_add]
      have h1 : C.rsum (fun j => R.ofNat (b (k + j)) * ((1 : R) / 2) ^ (k + j + 1)) (N - k) ≤
                ((1 : R) / 2) ^ (k + 1) * C.rsum (fun j => ((1 : R) / 2) ^ j) (N - k) := by
        rw [← C.rsum_mul_left]
        apply C.rsum_le_rsum; intro j
        have hbkj : R.ofNat (b (k + j)) ≤ 1 := R.ofNat_le_ofNat (hb (k + j))
        have s := R.mul_le_mul_of_nonneg_right hbkj (R.pow_nonneg hhalf_nn (k + j + 1))
        rw [R.one_mul] at s
        have heq : ((1 : R) / 2) ^ (k + j + 1) = ((1 : R) / 2) ^ (k + 1) * ((1 : R) / 2) ^ j := by
          have : k + j + 1 = (k + 1) + j := by omega
          rw [this, R.pow_add]
        rw [← heq]; exact s
      have h2 := R.mul_le_mul_of_nonneg_left (C.rsum_geom_half (N - k)) (R.pow_nonneg hhalf_nn (k + 1))
      have heq : ((1 : R) / 2) ^ (k + 1) * 2 = ((1 : R) / 2) ^ k := by
        rw [R.pow_succ, R.mul_assoc]
        have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
        have h12 : ((1 : R) / 2) * 2 = 1 := by
          change (1 * R.inv 2) * 2 = 1
          rw [R.one_mul, R.mul_comm, R.mul_inv_cancel h2pos.2.symm]
        rw [h12, R.mul_one]
      rw [heq] at h2
      exact R.le_trans h1 h2
  exact R.tendsto_le_of_le (binVal_tendsto b hb) ⟨0, fun N _ => hpart N⟩

-- 4-bit prefix interval bound: if b 0..3 are fixed, binVal lies in [n/16, (n+1)/16]
theorem binVal_prefix4 (b : Nat → Nat) (hb : ∀ j, b j ≤ 1) :
    R.ofNat (8 * b 0 + 4 * b 1 + 2 * b 2 + b 3) * R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) ≤ binVal b hb ∧
    binVal b hb ≤ R.ofNat (8 * b 0 + 4 * b 1 + 2 * b 2 + b 3 + 1) * R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) := by
  -- Use 4-fold shift: 16 * binVal b = (8*b0 + 4*b1 + 2*b2 + b3) + tail4, where 0 ≤ tail4 ≤ 1
  have h1 := binVal_shift b hb
  have h2 := binVal_shift (fun j => b (j + 1)) (fun j => hb (j + 1))
  have h3 := binVal_shift (fun j => b (j + 2)) (fun j => hb (j + 2))
  have h4 := binVal_shift (fun j => b (j + 3)) (fun j => hb (j + 3))
  have h16 : (16 : R) * binVal b hb =
             R.ofNat (8 * b 0 + 4 * b 1 + 2 * b 2 + b 3) +
             binVal (fun j => b (j + 4)) (fun j => hb (j + 4)) := by
    have step2 : (4 : R) * binVal b hb =
        R.ofNat (2 * b 0 + b 1) + binVal (fun j => b (j + 2)) (fun j => hb (j + 2)) := by
      have e4 : (2 : R) * (2 * binVal b hb) = 4 * binVal b hb := by
        rw [← R.mul_assoc]; exact congrArg (· * _) (R.ofNat_mul 2 2).symm
      rw [← e4, h1, R.mul_add, h2, ← R.add_assoc]
      have e2 : (2 : R) * R.ofNat (b 0) = R.ofNat (2 * b 0) := (R.ofNat_mul 2 (b 0)).symm
      rw [e2, ← R.ofNat_add]
    have step3 : (8 : R) * binVal b hb =
        R.ofNat (4 * b 0 + 2 * b 1 + b 2) + binVal (fun j => b (j + 3)) (fun j => hb (j + 3)) := by
      have e8 : (2 : R) * (4 * binVal b hb) = 8 * binVal b hb := by
        rw [← R.mul_assoc]; exact congrArg (· * _) (R.ofNat_mul 2 4).symm
      rw [← e8, step2, R.mul_add, h3, ← R.add_assoc]
      have e2 : (2 : R) * R.ofNat (2 * b 0 + b 1) = R.ofNat (4 * b 0 + 2 * b 1) := by
        exact Eq.trans (R.ofNat_mul 2 (2 * b 0 + b 1)).symm (congrArg R.ofNat (by omega))
      rw [e2, ← R.ofNat_add]
    have e16 : (2 : R) * (8 * binVal b hb) = 16 * binVal b hb := by
      rw [← R.mul_assoc]; exact congrArg (· * _) (R.ofNat_mul 2 8).symm
    rw [← e16, step3, R.mul_add, h4, ← R.add_assoc]
    have e2 : (2 : R) * R.ofNat (4 * b 0 + 2 * b 1 + b 2) = R.ofNat (8 * b 0 + 4 * b 1 + 2 * b 2) := by
      exact Eq.trans (R.ofNat_mul 2 (4 * b 0 + 2 * b 1 + b 2)).symm (congrArg R.ofNat (by omega))
    rw [e2, ← R.ofNat_add]
  have ⟨ht0, ht1⟩ := binVal_bounds (fun j => b (j + 4)) (fun j => hb (j + 4))
  have hinv16 : R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) * 16 = 1 := by
    change R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) * R.ofQ 16 = R.ofQ 1
    rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
  have hinv16_nn : (0 : R) ≤ R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) :=
    R.ofQ_le (by change QRep.le _ _; decide)
  constructor
  · have hge : R.ofNat (8 * b 0 + 4 * b 1 + 2 * b 2 + b 3) ≤ 16 * binVal b hb := by
      rw [h16]; have := R.add_le_add_left ht0 (R.ofNat (8 * b 0 + 4 * b 1 + 2 * b 2 + b 3))
      rwa [R.add_zero] at this
    have hm := R.mul_le_mul_of_nonneg_right hge hinv16_nn
    rw [R.mul_comm (16 * binVal b hb), ← R.mul_assoc, hinv16, R.one_mul] at hm
    exact hm
  · have hle : 16 * binVal b hb ≤ R.ofNat (8 * b 0 + 4 * b 1 + 2 * b 2 + b 3 + 1) := by
      rw [h16, R.ofNat_add (8 * b 0 + 4 * b 1 + 2 * b 2 + b 3) 1]
      exact R.add_le_add_left ht1 (R.ofNat (8 * b 0 + 4 * b 1 + 2 * b 2 + b 3))
    have hm := R.mul_le_mul_of_nonneg_right hle hinv16_nn
    rw [R.mul_comm (16 * binVal b hb), ← R.mul_assoc, hinv16, R.one_mul] at hm
    exact hm

-- Explicit recursive block schedule for oscillating orbits
def schedS (m : Nat) : Nat → Nat
  | 0 => m
  | r + 1 =>
    let t := schedS m r + 7 * (schedS m r + m + r + 5)
    t + 2 * (4 * (t + 5))

def schedT (m r : Nat) : Nat :=
  schedS m r + 7 * (schedS m r + m + r + 5)

theorem sched_lt (m r : Nat) : schedS m r < schedT m r ∧ schedT m r < schedS m (r + 1) := by
  unfold schedT
  have hS : schedS m (r + 1) = (schedS m r + 7 * (schedS m r + m + r + 5)) + 2 * (4 * ((schedS m r + 7 * (schedS m r + m + r + 5)) + 5)) := rfl
  rw [hS]; omega

theorem schedS_strict_mono (m r : Nat) : schedS m r < schedS m (r + 1) :=
  Nat.lt_trans (sched_lt m r).1 (sched_lt m r).2

theorem schedT_strict_mono (m r : Nat) : schedT m r < schedT m (r + 1) :=
  Nat.lt_trans (sched_lt m r).2 (sched_lt m (r + 1)).1

theorem schedS_ge (m r : Nat) : m + r ≤ schedS m r := by
  induction r with
  | zero => unfold schedS; omega
  | succ r ih => have := schedS_strict_mono m r; omega

-- Recursive bit generator: finds the unique block containing j
def oscBitAux (m j : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, r =>
    if j < schedS m r then 0
    else if j < schedT m r then 0
    else if j < schedS m (r + 1) then (j - schedT m r) % 2
    else oscBitAux m j fuel (r + 1)

def oscBit (m j : Nat) : Nat := oscBitAux m j (j + 1) 0

theorem oscBitAux_le1 (m j fuel r : Nat) : oscBitAux m j fuel r ≤ 1 := by
  induction fuel generalizing r with
  | zero => exact Nat.zero_le 1
  | succ fuel ih =>
    unfold oscBitAux
    split
    · exact Nat.zero_le 1
    · split
      · exact Nat.zero_le 1
      · split
        · omega
        · exact ih (r + 1)

theorem oscBit_le1 (m j : Nat) : oscBit m j ≤ 1 := oscBitAux_le1 m j (j + 1) 0

theorem oscBit_prefix (m j : Nat) (hj : j < m) : oscBit m j = 0 := by
  unfold oscBit oscBitAux
  have hS0 : schedS m 0 = m := rfl
  simp only [hS0, hj, ↓reduceIte]

theorem oscBitAux_of_ge (m j fuel r0 r : Nat) (hge : r0 ≤ r) (hfuel : r - r0 < fuel)
    (hj1 : schedS m r ≤ j) (hj2 : j < schedS m (r + 1)) :
    oscBitAux m j fuel r0 = if j < schedT m r then 0 else (j - schedT m r) % 2 := by
  induction fuel generalizing r0 with
  | zero => omega
  | succ fuel ih =>
    unfold oscBitAux
    by_cases heq : r0 = r
    · subst heq
      have hn1 : ¬ (j < schedS m r0) := by omega
      simp only [hn1, hj2, ↓reduceIte]
    · have hlt : r0 < r := by omega
      have hSr0 : schedS m (r0 + 1) ≤ schedS m r := by
        have hmono : ∀ a b, a ≤ b → schedS m a ≤ schedS m b := by
          intro a b hab; induction hab with
          | refl => exact Nat.le_refl _
          | step _ ih' => exact Nat.le_trans ih' (Nat.le_of_lt (schedS_strict_mono m _))
        exact hmono (r0 + 1) r (by omega)
      have hn1 : ¬ (j < schedS m r0) := by have := schedS_strict_mono m r0; omega
      have hn2 : ¬ (j < schedT m r0) := by have := (sched_lt m r0).2; omega
      have hn3 : ¬ (j < schedS m (r0 + 1)) := by omega
      simp only [hn1, hn2, hn3, ↓reduceIte]
      exact ih (r0 + 1) (by omega) (by omega)

theorem oscBit_expand (m r j : Nat) (h1 : schedS m r ≤ j) (h2 : j < schedT m r) :
    oscBit m j = 0 := by
  have hj_lt : j < schedS m (r + 1) := Nat.lt_trans h2 (sched_lt m r).2
  have hr_le : r ≤ j := by have := schedS_ge m r; omega
  unfold oscBit
  rw [oscBitAux_of_ge m j (j + 1) 0 r (Nat.zero_le r) (by omega) h1 hj_lt]
  simp only [h2, ↓reduceIte]

theorem oscBit_contract (m r j : Nat) (h1 : schedT m r ≤ j) (h2 : j < schedS m (r + 1)) :
    oscBit m j = (j - schedT m r) % 2 := by
  have hj_ge : schedS m r ≤ j := Nat.le_trans (Nat.le_of_lt (sched_lt m r).1) h1
  have hr_le : r ≤ j := by have := schedS_ge m r; omega
  unfold oscBit
  rw [oscBitAux_of_ge m j (j + 1) 0 r (Nat.zero_le r) (by omega) hj_ge h2]
  have hn : ¬ (j < schedT m r) := by omega
  simp only [hn, ↓reduceIte]

-- Closed form for f2 iterates on (cexpI (2*pi*θ), w)
theorem f2_iter_z (θ : R) (w : C) (k : Nat) :
    iter f2 k (fun i => if i.val = 0 then C.cexpI (2 * C.pi * θ) else w) ⟨0, by omega⟩ =
    C.cexpI (2 * C.pi * ((2 : R) ^ k * θ)) := by
  induction k with
  | zero =>
    change (if (0 : Nat) = 0 then C.cexpI (2 * C.pi * θ) else w) = C.cexpI (2 * C.pi * ((2 : R) ^ 0 * θ))
    simp only [↓reduceIte, R.pow_zero, R.one_mul]
  | succ k ih =>
    have hstep : iter f2 (k + 1) (fun i => if i.val = 0 then C.cexpI (2 * C.pi * θ) else w) ⟨0, by omega⟩ =
                 iter f2 k (fun i => if i.val = 0 then C.cexpI (2 * C.pi * θ) else w) ⟨0, by omega⟩ *
                 iter f2 k (fun i => if i.val = 0 then C.cexpI (2 * C.pi * θ) else w) ⟨0, by omega⟩ := rfl
    rw [hstep, ih, ← C.cexpI_add, ← R.mul_add, ← R.add_mul, R.pow_succ]
    have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
    have h2pow : (2 : R) ^ k + (2 : R) ^ k = (2 : R) ^ k * 2 := by
      rw [← h11, R.mul_add, R.mul_one]
    rw [h2pow]

-- Helper: cexpI (2 * pi * (M + x)) = cexpI (2 * pi * x)
theorem cexpI_two_pi_add_nat (M : Nat) (x : R) :
    C.cexpI (2 * C.pi * (R.ofNat M + x)) = C.cexpI (2 * C.pi * x) := by
  rw [R.mul_add, C.cexpI_add, R.mul_comm (2 * C.pi) (R.ofNat M), ← C.cexpI_pow, C.cexpI_two_pi]
  have h1p : ∀ t : Nat, (1 : C) ^ t = 1 := fun t => by
    induction t with | zero => rfl | succ t iht => rw [C.pow_succ, iht, C.mul_one]
  rw [h1p M, C.one_mul]

-- Multiplicative step for w-coordinate normSq under f2
theorem f2_iter_w_step (x : Vec 2) (k : Nat) :
    C.normSq (iter f2 (k + 1) x ⟨1, by omega⟩) =
    C.normSq (fourNinths * (iter f2 k x ⟨0, by omega⟩ + C.ofNat 2)) * C.normSq (iter f2 k x ⟨1, by omega⟩) := by
  have hstep : iter f2 (k + 1) x ⟨1, by omega⟩ =
               fourNinths * (iter f2 k x ⟨0, by omega⟩ + C.ofNat 2) * iter f2 k x ⟨1, by omega⟩ := rfl
  rw [hstep, C.normSq_mul]

-- Explicit sequence of oscillating orbits converging to (1, 0)
noncomputable def oscSeq (m : Nat) : Vec 2 :=
  fun i =>
    if i.val = 0 then C.cexpI (2 * C.pi * binVal (oscBit m) (oscBit_le1 m))
    else C.ofR (((1 : R) / 2) ^ m)

theorem oscSeq_converges : ConvergesTo oscSeq (p1 2 (Nat.le_refl 2)) := by
  intro r hr
  -- For m large enough, 1/2^m < min 1 (r / 20)
  -- Then normSq (z_m - 1) ≤ (2 * 2*pi / 2^m)^2 ≤ (14 / 2^m)^2 < r^2 / 2
  -- and normSq (w_m - 0) = (1/2^m)^2 < r^2 / 2, sum < r^2!
  have h20pos : (0 : R) < 20 := R.ofNat_pos (by omega : 0 < 20)
  let r' := open Classical in if (1 : R) ≤ r then (1 : R) else r
  have hr'_pos : 0 < r' := by dsimp only [r']; split; exact R.ofNat_pos (by omega : 0 < 1); exact hr
  have hr'_le1 : r' ≤ 1 := by dsimp only [r']; split; exact R.le_refl 1; rename_i h; exact R.le_of_lt (R.lt_iff_not_le.mpr h)
  have hr'_ler : r' ≤ r := by dsimp only [r']; split; assumption; exact R.le_refl _
  obtain ⟨K, hK⟩ := R.archimedean_pow2 (R.mul_pos hr'_pos (R.inv_pos h20pos))
  refine ⟨K, fun m hm => ?_⟩
  have hhalf_nn : (0 : R) ≤ (1 : R) / 2 := R.le_of_lt (R.half_pos (R.ofNat_pos (by omega : 0 < 1)))
  have hpow_eq : ∀ t : Nat, ((1 : R) / 2) ^ t = (1 : R) / ((2 : R) ^ t) := fun t => by
    induction t with
    | zero =>
      rw [R.pow_zero, R.pow_zero]; change (1 : R) = 1 * R.inv 1
      have h1 : R.inv (1 : R) = 1 := by have := R.mul_inv_cancel R.zero_ne_one.symm; rwa [R.one_mul] at this
      rw [h1, R.mul_one]
    | succ t iht =>
      rw [R.pow_succ, R.pow_succ, iht]
      change ((1 : R) * R.inv ((2 : R) ^ t)) * (1 * R.inv 2) = 1 * R.inv ((2 : R) ^ t * 2)
      rw [R.one_mul, R.one_mul, R.one_mul]
      have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
      have hpt := R.pow_pos h2pos t
      have h1 : ((2 : R) ^ t * 2) * (R.inv ((2 : R) ^ t) * R.inv 2) = 1 := by
        rw [R.mul_assoc ((2 : R) ^ t) 2, ← R.mul_assoc 2 (R.inv ((2 : R) ^ t)) (R.inv 2),
            R.mul_comm 2 (R.inv ((2 : R) ^ t)), R.mul_assoc (R.inv ((2 : R) ^ t)) 2 (R.inv 2),
            R.mul_inv_cancel h2pos.2.symm, R.mul_one, R.mul_inv_cancel hpt.2.symm]
      have h2 := congrArg (fun u => R.inv ((2 : R) ^ t * 2) * u) h1
      rw [← R.mul_assoc, R.mul_comm (R.inv ((2 : R) ^ t * 2)) ((2 : R) ^ t * 2),
          R.mul_inv_cancel (R.mul_pos hpt h2pos).2.symm, R.one_mul, R.mul_one] at h2
      exact h2
  have hmono : ((1 : R) / 2) ^ m ≤ ((1 : R) / 2) ^ K := by
    have hmk : m = K + (m - K) := by omega
    rw [hmk, R.pow_add]
    have hle1 : (1 : R) / 2 ≤ 1 := by
      have := R.add_le_add_left hhalf_nn ((1 : R) / 2); rwa [R.add_zero, R.half_add_half] at this
    have hp1 : ((1 : R) / 2) ^ (m - K) ≤ 1 := by
      have s := R.pow_le_pow hhalf_nn hle1 (m - K)
      have h1p : ∀ t : Nat, (1 : R) ^ t = 1 := fun t => by induction t with | zero => rfl | succ t iht => rw [R.pow_succ, iht, R.mul_one]
      rwa [h1p (m - K)] at s
    have := R.mul_le_mul_of_nonneg_left hp1 (R.pow_nonneg hhalf_nn K); rwa [R.mul_one] at this
  have h20m : 20 * ((1 : R) / 2) ^ m < r' := by
    have s1 := R.mul_le_mul_of_nonneg_left hmono (R.le_of_lt h20pos)
    rw [hpow_eq K] at s1
    have s2 := R.mul_lt_mul_of_pos_left hK h20pos
    rw [R.mul_comm r', ← R.mul_assoc, R.mul_inv_cancel h20pos.2.symm, R.one_mul] at s2
    exact R.lt_of_le_of_lt s1 s2
  -- Expand Vec.normSq on Fin 2
  have hns : Vec.normSq (Vec.sub (oscSeq m) (p1 2 (Nat.le_refl 2))) =
             C.normSq (C.cexpI (2 * C.pi * binVal (oscBit m) (oscBit_le1 m)) - 1) +
             ((1 : R) / 2) ^ m * ((1 : R) / 2) ^ m := by
    unfold Vec.normSq
    rw [C.rsum_succ, C.rsum_succ, C.rsum_zero, R.zero_add]
    simp only [Nat.zero_lt_succ, Nat.lt_succ_self, ↓reduceDIte]
    unfold Vec.sub oscSeq p1; simp only [Nat.one_ne_zero, ↓reduceIte]
    have hneg0 : -(0 : C) = 0 := C.ext R.neg_zero R.neg_zero
    rw [C.sub_eq_add_neg _ 0, hneg0, C.add_zero, C.normSq_ofR]
  rw [hns]
  let θ := binVal (oscBit m) (oscBit_le1 m)
  have hθ0 : 0 ≤ θ := (binVal_bounds _ _).1
  have hθ_le : θ ≤ ((1 : R) / 2) ^ m := binVal_leading_zeros (oscBit m) (oscBit_le1 m) m (oscBit_prefix m)
  have h2pi_le7 : 2 * C.pi ≤ 7 := by
    have h2pos : (0 : R) < 2 := R.ofNat_pos (by omega : 0 < 2)
    have h1 := R.mul_le_mul_of_nonneg_left C.pi_le (R.le_of_lt h2pos)
    have h2 : (2 : R) * R.ofQ (Q.mk 16 5 (Nat.zero_lt_succ 4)) ≤ 7 := by
      change R.ofQ 2 * R.ofQ (Q.mk 16 5 (Nat.zero_lt_succ 4)) ≤ R.ofQ 7
      rw [← R.ofQ_mul]; exact R.ofQ_le (by change QRep.le _ _; decide)
    exact R.le_trans h1 h2
  have h2piθ_nn : 0 ≤ 2 * C.pi * θ :=
    R.mul_nonneg (R.mul_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2))) (R.le_of_lt C.pi_pos)) hθ0
  have h2piθ_le : 2 * C.pi * θ ≤ 7 * ((1 : R) / 2) ^ m :=
    R.le_trans (R.mul_le_mul_of_nonneg_right h2pi_le7 hθ0)
      (R.mul_le_mul_of_nonneg_left hθ_le (R.le_of_lt (R.ofNat_pos (by omega : 0 < 7))))
  have h2piθ_le1 : R.abs (2 * C.pi * θ) ≤ 1 := by
    rw [R.abs_of_nonneg h2piθ_nn]
    have h720 : 7 * ((1 : R) / 2) ^ m ≤ 20 * ((1 : R) / 2) ^ m :=
      R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat (by omega : 7 ≤ 20)) (R.pow_nonneg hhalf_nn m)
    exact R.le_trans h2piθ_le (R.le_trans h720 (R.le_trans (R.le_of_lt h20m) hr'_le1))
  have hl1 : C.l1 (C.cexpI (2 * C.pi * θ) - 1) ≤ 14 * ((1 : R) / 2) ^ m := by
    have h1 := C.l1_cexpI_sub_one_le h2piθ_le1
    rw [R.abs_of_nonneg h2piθ_nn] at h1
    have h2 := R.mul_le_mul_of_nonneg_left h2piθ_le (R.le_of_lt (R.ofNat_pos (by omega : 0 < 2)))
    have h27 : (2 : R) * (7 * ((1 : R) / 2) ^ m) = 14 * ((1 : R) / 2) ^ m := by
      rw [← R.mul_assoc]; exact congrArg (· * _) (R.ofNat_mul 2 7).symm
    change C.l1 (C.cexpI (2 * C.pi * θ) - 1) ≤ 2 * (2 * C.pi * θ) at h1
    change 2 * (2 * C.pi * θ) ≤ 2 * (7 * ((1 : R) / 2) ^ m) at h2
    rw [h27] at h2
    exact R.le_trans h1 h2
  have h14_lt : 14 * ((1 : R) / 2) ^ m < r := by
    have h1 := R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat (by omega : 14 ≤ 20)) (R.pow_nonneg hhalf_nn m)
    exact R.lt_of_le_of_lt h1 (R.lt_of_lt_of_le h20m hr'_ler)
  have h1_lt : ((1 : R) / 2) ^ m < r := by
    have h120 : (1 : R) ≤ 20 := R.ofNat_le_ofNat (by omega : 1 ≤ 20)
    have h1 := R.mul_le_mul_of_nonneg_right h120 (R.pow_nonneg hhalf_nn m)
    rw [R.one_mul] at h1
    exact R.lt_of_le_of_lt h1 (R.lt_of_lt_of_le h20m hr'_ler)
  -- Sum ≤ (14^2 + 1) * (1/2^m)^2 = 197 * (1/2^m)^2 ≤ 400 * (1/2^m)^2 = (20/2^m)^2 < r'^2 ≤ r^2!
  have hsq1 : C.normSq (C.cexpI (2 * C.pi * θ) - 1) ≤ (14 * ((1 : R) / 2) ^ m) * (14 * ((1 : R) / 2) ^ m) :=
    R.le_trans (C.normSq_le_l1_sq _)
      (R.le_trans (R.mul_le_mul_of_nonneg_right hl1 (C.l1_nonneg _))
        (R.mul_le_mul_of_nonneg_left hl1 (R.mul_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 14))) (R.pow_nonneg hhalf_nn m))))
  have hsum_le : C.normSq (C.cexpI (2 * C.pi * θ) - 1) + ((1 : R) / 2) ^ m * ((1 : R) / 2) ^ m ≤
                 (20 * ((1 : R) / 2) ^ m) * (20 * ((1 : R) / 2) ^ m) := by
    have h1 := R.add_le_add hsq1 (R.le_refl (((1 : R) / 2) ^ m * ((1 : R) / 2) ^ m))
    have hlhs : (14 * ((1 : R) / 2) ^ m) * (14 * ((1 : R) / 2) ^ m) + ((1 : R) / 2) ^ m * ((1 : R) / 2) ^ m =
                197 * (((1 : R) / 2) ^ m * ((1 : R) / 2) ^ m) := by
      have e1 : (14 * ((1 : R) / 2) ^ m) * (14 * ((1 : R) / 2) ^ m) = 196 * (((1 : R) / 2) ^ m * ((1 : R) / 2) ^ m) := by
        rw [R.mul_assoc 14 (((1 : R) / 2) ^ m), R.mul_comm (((1 : R) / 2) ^ m) (14 * ((1 : R) / 2) ^ m),
            R.mul_assoc 14 (((1 : R) / 2) ^ m), ← R.mul_assoc 14 14]
        exact congrArg (· * _) (R.ofNat_mul 14 14).symm
      rw [e1]
      have h197 : (196 : R) * (((1 : R) / 2) ^ m * ((1 : R) / 2) ^ m) + 1 * (((1 : R) / 2) ^ m * ((1 : R) / 2) ^ m) =
                  197 * (((1 : R) / 2) ^ m * ((1 : R) / 2) ^ m) := by
        rw [← R.add_mul]; exact congrArg (· * _) (R.ofNat_add 196 1).symm
      rwa [R.one_mul] at h197
    have hrhs : (20 * ((1 : R) / 2) ^ m) * (20 * ((1 : R) / 2) ^ m) =
                400 * (((1 : R) / 2) ^ m * ((1 : R) / 2) ^ m) := by
      rw [R.mul_assoc 20 (((1 : R) / 2) ^ m), R.mul_comm (((1 : R) / 2) ^ m) (20 * ((1 : R) / 2) ^ m),
          R.mul_assoc 20 (((1 : R) / 2) ^ m), ← R.mul_assoc 20 20]
      exact congrArg (· * _) (R.ofNat_mul 20 20).symm
    rw [hlhs] at h1; rw [hrhs]
    exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat (by omega : 197 ≤ 400))
      (R.mul_nonneg (R.pow_nonneg hhalf_nn m) (R.pow_nonneg hhalf_nn m)))
  have h20_ltr : 20 * ((1 : R) / 2) ^ m < r := R.lt_of_lt_of_le h20m hr'_ler
  have h20_nn : 0 ≤ 20 * ((1 : R) / 2) ^ m := R.mul_nonneg (R.le_of_lt h20pos) (R.pow_nonneg hhalf_nn m)
  have hlt : (20 * ((1 : R) / 2) ^ m) * (20 * ((1 : R) / 2) ^ m) < r * r :=
    R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_right (R.le_of_lt h20_ltr) h20_nn)
      (R.mul_lt_mul_of_pos_left h20_ltr hr)
  exact R.lt_of_le_of_lt hsum_le hlt

-- Helper lemmas for oscillating orbits (split to keep elaboration shallow and fast)
theorem oscSeq_z_tail (m k : Nat) :
    iter f2 k (oscSeq m) ⟨0, by omega⟩ =
    C.cexpI (2 * C.pi * binVal (fun j => oscBit m (k + j)) (fun j => oscBit_le1 m (k + j))) := by
  have h1 := f2_iter_z (binVal (oscBit m) (oscBit_le1 m)) (C.ofR (((1 : R) / 2) ^ m)) k
  obtain ⟨M, hM⟩ := binVal_shift_k (oscBit m) (oscBit_le1 m) k
  change iter f2 k (fun i => if i.val = 0 then C.cexpI (2 * C.pi * binVal (oscBit m) (oscBit_le1 m))
                    else C.ofR (((1 : R) / 2) ^ m)) ⟨0, by omega⟩ = _
  rw [h1, hM, cexpI_two_pi_add_nat]

theorem oscSeq_w_global_ge (m a d : Nat) :
    R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ d * C.normSq (iter f2 a (oscSeq m) ⟨1, by omega⟩) ≤
    C.normSq (iter f2 (a + d) (oscSeq m) ⟨1, by omega⟩) := by
  induction d with
  | zero => rw [Nat.add_zero, R.pow_zero, R.one_mul]; exact R.le_refl _
  | succ d ih =>
    rw [Nat.add_succ, R.pow_succ, R.mul_comm (R.ofQ _ ^ d), R.mul_assoc]
    have hstep : R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) * C.normSq (iter f2 (a + d) (oscSeq m) ⟨1, by omega⟩) ≤
        C.normSq (iter f2 (a + d + 1) (oscSeq m) ⟨1, by omega⟩) := by
      rw [f2_iter_w_step, oscSeq_z_tail m (a + d)]
      exact R.mul_le_mul_of_nonneg_right (a2_normSq_bounds _).1 (C.normSq_nonneg _)
    exact R.le_trans (R.mul_le_mul_of_nonneg_left ih (R.ofQ_le (by change QRep.le _ _; decide))) hstep

theorem oscSeq_w_global_le (m a d : Nat) :
    C.normSq (iter f2 (a + d) (oscSeq m) ⟨1, by omega⟩) ≤
    R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ^ d * C.normSq (iter f2 a (oscSeq m) ⟨1, by omega⟩) := by
  induction d with
  | zero => rw [Nat.add_zero, R.pow_zero, R.one_mul]; exact R.le_refl _
  | succ d ih =>
    rw [Nat.add_succ, R.pow_succ, R.mul_comm (R.ofQ _ ^ d), R.mul_assoc]
    have hstep : C.normSq (iter f2 (a + d + 1) (oscSeq m) ⟨1, by omega⟩) ≤
        R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) * C.normSq (iter f2 (a + d) (oscSeq m) ⟨1, by omega⟩) := by
      rw [f2_iter_w_step, oscSeq_z_tail m (a + d)]
      exact R.mul_le_mul_of_nonneg_right (a2_normSq_bounds _).2 (C.normSq_nonneg _)
    exact R.le_trans hstep (R.mul_le_mul_of_nonneg_left ih (R.ofQ_le (by change QRep.le _ _; decide)))

theorem oscSeq_bounded_subseq (m : Nat) :
    ∃ (B : R) (a : Nat → Nat), (∀ k, a k < a (k + 1)) ∧ (∀ k, Vec.normSq (iter f2 (a k) (oscSeq m)) ≤ B) := by
  have hhalf_nn : (0 : R) ≤ (1 : R) / 2 := R.le_of_lt (R.half_pos (R.ofNat_pos (by omega : 0 < 1)))
  have h64_3_le : R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) ^ 3 * R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ≤ 1 := by
    rw [C.R_ofQ_pow, ← R.ofQ_mul]
    exact R.ofQ_le (by change QRep.le _ _; decide)
  have h1p : ∀ t : Nat, (1 : R) ^ t = 1 := fun t => by
    induction t with | zero => rfl | succ t iht => rw [R.pow_succ, iht, R.mul_one]
  refine ⟨2, fun j => schedS m (j + 1), fun j => schedS_strict_mono m (j + 1), fun j => ?_⟩
  dsimp only
  generalize hN : schedS m (j + 1) = N
  have hns : Vec.normSq (iter f2 N (oscSeq m)) =
             1 + C.normSq (iter f2 N (oscSeq m) ⟨1, by omega⟩) := by
    unfold Vec.normSq
    rw [C.rsum_succ, C.rsum_succ, C.rsum_zero, R.zero_add]
    simp only [Nat.zero_lt_succ, Nat.lt_succ_self, ↓reduceDIte]
    rw [oscSeq_z_tail m N, C.normSq_cexpI]
  rw [hns]
  have h11 : (1 : R) + 1 = 2 := (R.ofNat_add 1 1).symm
  rw [← h11]
  suffices hle1 : C.normSq (iter f2 N (oscSeq m) ⟨1, by omega⟩) ≤ 1 from
    R.add_le_add_left hle1 1
  generalize hT : schedT m j = T
  generalize hB : 4 * (T + 5) = B
  have hS_eq : schedS m (j + 1) = T + 2 * B := by
    have h0 : schedS m (j + 1) = schedT m j + 2 * (4 * (schedT m j + 5)) := rfl
    rw [h0, hT, hB]
  have hw0_le1 : C.normSq (iter f2 0 (oscSeq m) ⟨1, by omega⟩) ≤ 1 := by
    change C.normSq (C.ofR (((1 : R) / 2) ^ m)) ≤ 1
    rw [C.normSq_ofR]
    have hle1 : (1 : R) / 2 ≤ 1 := by
      have := R.add_le_add_left hhalf_nn ((1 : R) / 2); rwa [R.add_zero, R.half_add_half] at this
    have hm1 : ((1 : R) / 2) ^ m ≤ 1 := by
      have s := R.pow_le_pow hhalf_nn hle1 m; rwa [h1p m] at s
    exact R.le_trans (R.mul_le_mul_of_nonneg_right hm1 (R.pow_nonneg hhalf_nn m))
      (by rw [R.one_mul]; exact hm1)
  have hwT : C.normSq (iter f2 T (oscSeq m) ⟨1, by omega⟩) ≤ R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ^ T := by
    have h := oscSeq_w_global_le m 0 T
    rw [Nat.zero_add] at h
    have hnn : (0 : R) ≤ R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ^ T :=
      R.pow_nonneg (R.ofQ_le (by change QRep.le _ _; decide)) T
    exact R.le_trans h (by have := R.mul_le_mul_of_nonneg_left hw0_le1 hnn; rwa [R.mul_one] at this)
  have hw_contract_step : ∀ k : Nat, k < 2 * B - 4 →
      C.normSq (iter f2 (T + k + 1) (oscSeq m) ⟨1, by omega⟩) ≤
      R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) * C.normSq (iter f2 (T + k) (oscSeq m) ⟨1, by omega⟩) := by
    intro k hk
    rw [f2_iter_w_step, oscSeq_z_tail m (T + k)]
    apply R.mul_le_mul_of_nonneg_right _ (C.normSq_nonneg _)
    have hp := binVal_prefix4 (fun t => oscBit m (T + k + t)) (fun t => oscBit_le1 m (T + k + t))
    have hb0 : oscBit m (T + k + 0) = k % 2 := by
      rw [oscBit_contract m j (T + k + 0) (by rw [hT]; omega) (by rw [hS_eq]; omega), hT]
      have : T + k + 0 - T = k := by omega
      rw [this]
    have hb1 : oscBit m (T + k + 1) = (k + 1) % 2 := by
      rw [oscBit_contract m j (T + k + 1) (by rw [hT]; omega) (by rw [hS_eq]; omega), hT]
      have : T + k + 1 - T = k + 1 := by omega
      rw [this]
    have hb2 : oscBit m (T + k + 2) = (k + 2) % 2 := by
      rw [oscBit_contract m j (T + k + 2) (by rw [hT]; omega) (by rw [hS_eq]; omega), hT]
      have : T + k + 2 - T = k + 2 := by omega
      rw [this]
    have hb3 : oscBit m (T + k + 3) = (k + 3) % 2 := by
      rw [oscBit_contract m j (T + k + 3) (by rw [hT]; omega) (by rw [hS_eq]; omega), hT]
      have : T + k + 3 - T = k + 3 := by omega
      rw [this]
    apply a2_normSq_contract
    · have hge5 : 5 ≤ 8 * oscBit m (T + k + 0) + 4 * oscBit m (T + k + 1) +
                      2 * oscBit m (T + k + 2) + oscBit m (T + k + 3) := by
        rw [hb0, hb1, hb2, hb3]; omega
      have h5 : R.ofQ (Q.mk 5 16 (Nat.zero_lt_succ 15)) ≤
                R.ofNat (8 * oscBit m (T + k + 0) + 4 * oscBit m (T + k + 1) +
                         2 * oscBit m (T + k + 2) + oscBit m (T + k + 3)) *
                R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) := by
        have s := R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat hge5)
          (R.ofQ_le (by change QRep.le _ _; decide) : (0 : R) ≤ R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)))
        have heq : R.ofNat 5 * R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) = R.ofQ (Q.mk 5 16 (Nat.zero_lt_succ 15)) := by
          change R.ofQ 5 * R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) = _
          rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
        rwa [heq] at s
      exact R.le_trans h5 hp.1
    · have hle11 : 8 * oscBit m (T + k + 0) + 4 * oscBit m (T + k + 1) +
                   2 * oscBit m (T + k + 2) + oscBit m (T + k + 3) + 1 ≤ 11 := by
        rw [hb0, hb1, hb2, hb3]; omega
      have h11' : R.ofNat (8 * oscBit m (T + k + 0) + 4 * oscBit m (T + k + 1) +
                           2 * oscBit m (T + k + 2) + oscBit m (T + k + 3) + 1) *
                  R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) ≤ R.ofQ (Q.mk 11 16 (Nat.zero_lt_succ 15)) := by
        have s := R.mul_le_mul_of_nonneg_right (R.ofNat_le_ofNat hle11)
          (R.ofQ_le (by change QRep.le _ _; decide) : (0 : R) ≤ R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)))
        have heq : R.ofNat 11 * R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) = R.ofQ (Q.mk 11 16 (Nat.zero_lt_succ 15)) := by
          change R.ofQ 11 * R.ofQ (Q.mk 1 16 (Nat.zero_lt_succ 15)) = _
          rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
        rwa [heq] at s
      exact R.le_trans hp.2 h11'
  have hw_contract_all : ∀ d : Nat, d ≤ 2 * B - 4 →
      C.normSq (iter f2 (T + d) (oscSeq m) ⟨1, by omega⟩) ≤
      R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) ^ d * C.normSq (iter f2 T (oscSeq m) ⟨1, by omega⟩) := by
    intro d hd; induction d with
    | zero => rw [Nat.add_zero, R.pow_zero, R.one_mul]; exact R.le_refl _
    | succ d ih =>
      rw [Nat.add_succ, R.pow_succ, R.mul_comm (R.ofQ _ ^ d), R.mul_assoc]
      exact R.le_trans (hw_contract_step d (by omega))
        (R.mul_le_mul_of_nonneg_left (ih (by omega)) (R.ofQ_le (by change QRep.le _ _; decide)))
  have hS_split : N = (T + (2 * B - 4)) + 4 := by rw [← hN, hS_eq]; omega
  rw [hS_split]
  have h169_nn : (0 : R) ≤ R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) := R.ofQ_le (by change QRep.le _ _; decide)
  have h64_le1 : R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) ≤ 1 := R.ofQ_le (by change QRep.le _ _; decide)
  have h64_nn : (0 : R) ≤ R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) := R.ofQ_le (by change QRep.le _ _; decide)
  have s1 := oscSeq_w_global_le m (T + (2 * B - 4)) 4
  have s2 := R.mul_le_mul_of_nonneg_left (hw_contract_all (2 * B - 4) (Nat.le_refl _))
    (R.pow_nonneg h169_nn 4)
  have s3 := R.mul_le_mul_of_nonneg_left hwT
    (R.mul_nonneg (R.pow_nonneg h169_nn 4)
                  (R.pow_nonneg h64_nn (2 * B - 4)))
  have hcomb : C.normSq (iter f2 ((T + (2 * B - 4)) + 4) (oscSeq m) ⟨1, by omega⟩) ≤
               R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) ^ (2 * B - 4) *
               R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ^ (T + 4) := by
    have h := R.le_trans s1 (R.le_trans s2 (by rw [← R.mul_assoc]; exact s3))
    have heq : R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ^ 4 *
               R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) ^ (2 * B - 4) *
               R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ^ T =
               R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) ^ (2 * B - 4) *
               R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ^ (T + 4) := by
      rw [R.mul_comm (R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ^ 4), R.mul_assoc,
          R.mul_comm (R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ^ 4), ← R.pow_add]
    rwa [heq] at h
  have hdeg : 2 * B - 4 = 3 * (T + 4) + (2 * B - 4 - 3 * (T + 4)) := by omega
  have hpow_le : R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) ^ (2 * B - 4) ≤
                 (R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) ^ 3) ^ (T + 4) := by
    have hpow_mul : ∀ (a : R) (p q : Nat), a ^ (p * q) = (a ^ p) ^ q := fun a p q => by
      induction q with
      | zero => rw [Nat.mul_zero, R.pow_zero, R.pow_zero]
      | succ q ih => rw [Nat.mul_succ, R.pow_add, R.pow_succ, ih]
    rw [hdeg, R.pow_add, hpow_mul]
    have hrem : R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) ^ (2 * B - 4 - 3 * (T + 4)) ≤ 1 := by
      have s := R.pow_le_pow h64_nn h64_le1 (2 * B - 4 - 3 * (T + 4)); rwa [h1p _] at s
    have := R.mul_le_mul_of_nonneg_left hrem (R.pow_nonneg (R.pow_nonneg h64_nn 3) (T + 4))
    rwa [R.mul_one] at this
  have hfinal : (R.ofQ (Q.mk 64 81 (Nat.zero_lt_succ 80)) ^ 3) ^ (T + 4) *
                R.ofQ (Q.mk 16 9 (Nat.zero_lt_succ 8)) ^ (T + 4) ≤ 1 := by
    rw [← R.mul_pow]
    have s := R.pow_le_pow (R.mul_nonneg (R.pow_nonneg h64_nn 3) (R.ofQ_le (by change QRep.le _ _; decide))) h64_3_le (T + 4)
    rwa [h1p (T + 4)] at s
  exact R.le_trans hcomb (R.le_trans (R.mul_le_mul_of_nonneg_right hpow_le (R.pow_nonneg (R.ofQ_le (by change QRep.le _ _; decide)) (T + 4))) hfinal)

theorem oscSeq_unbounded_subseq (m : Nat) :
    ∃ (b : Nat → Nat), (∀ k, b k < b (k + 1)) ∧ (∀ M : R, ∃ K : Nat, ∀ k, K ≤ k → M ≤ Vec.normSq (iter f2 (b k) (oscSeq m))) := by
  have h49_6_ge : R.ofQ (Q.mk 81 16 (Nat.zero_lt_succ 15)) ≤ R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6 := by
    rw [C.R_ofQ_pow]
    exact R.ofQ_le (by change QRep.le _ _; decide)
  have h49_6_ge4 : (4 : R) ≤ R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6 := by
    rw [C.R_ofQ_pow]
    exact R.ofQ_le (by change QRep.le _ _; decide)
  have h1681_49 : (1 : R) ≤ R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6 * R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) := by
    have h1 := R.mul_le_mul_of_nonneg_right h49_6_ge (R.ofQ_le (by change QRep.le _ _; decide) : (0 : R) ≤ R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)))
    have heq : R.ofQ (Q.mk 81 16 (Nat.zero_lt_succ 15)) * R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) = 1 := by
      rw [← R.ofQ_mul]; exact congrArg R.ofQ (Quotient.sound (by decide))
    rwa [heq] at h1
  have h1p : ∀ t : Nat, (1 : R) ^ t = 1 := fun t => by
    induction t with | zero => rfl | succ t iht => rw [R.pow_succ, iht, R.mul_one]
  refine ⟨fun r => schedT m r, fun r => schedT_strict_mono m r, fun M => ?_⟩
  obtain ⟨J, hJ⟩ := R.archimedean_nat M
  refine ⟨J, fun r hr => ?_⟩
  dsimp only
  generalize hN : schedT m r = N
  have h1681_nn : (0 : R) ≤ R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) :=
    R.ofQ_le (by change QRep.le _ _; decide)
  have hge_w : C.normSq (iter f2 N (oscSeq m) ⟨1, by omega⟩) ≤ Vec.normSq (iter f2 N (oscSeq m)) :=
    Vec.normSq_coord_le (iter f2 N (oscSeq m)) ⟨1, by omega⟩
  let S := schedS m r
  let A := 7 * (S + m + r + 5)
  have hT_eq : schedT m r = S + A := rfl
  have hw0_ge : R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ m ≤ C.normSq (iter f2 0 (oscSeq m) ⟨1, by omega⟩) := by
    change R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ m ≤ C.normSq (C.ofR (((1 : R) / 2) ^ m))
    rw [C.normSq_ofR, ← R.mul_pow]
    have hle : R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ≤ ((1 : R) / 2) * ((1 : R) / 2) := by
      change R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ≤ (1 * (R.ofNat 2).inv) * (1 * (R.ofNat 2).inv)
      rw [R.one_mul, C.R_ofQ_inv_ofNat 2 (Nat.zero_lt_succ 1), ← R.ofQ_mul]
      exact R.ofQ_le (by change QRep.le _ _; decide)
    exact R.pow_le_pow (R.ofQ_le (by change QRep.le _ _; decide)) hle m
  have hwS_ge : R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ (S + m) ≤ C.normSq (iter f2 S (oscSeq m) ⟨1, by omega⟩) := by
    have h := oscSeq_w_global_ge m 0 S
    rw [Nat.zero_add] at h
    rw [R.pow_add]
    exact R.le_trans (R.mul_le_mul_of_nonneg_left hw0_ge (R.pow_nonneg (R.ofQ_le (by change QRep.le _ _; decide)) S)) h
  have hw_expand_step : ∀ k : Nat, k < A - 3 →
      R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) * C.normSq (iter f2 (S + k) (oscSeq m) ⟨1, by omega⟩) ≤
      C.normSq (iter f2 (S + k + 1) (oscSeq m) ⟨1, by omega⟩) := by
    intro k hk
    rw [f2_iter_w_step, oscSeq_z_tail m (S + k)]
    apply R.mul_le_mul_of_nonneg_right _ (C.normSq_nonneg _)
    apply a2_normSq_expand (binVal_bounds _ _).1
    have h3z : binVal (fun j => oscBit m (S + k + j)) (fun j => oscBit_le1 m (S + k + j)) ≤ ((1 : R) / 2) ^ 3 :=
      binVal_leading_zeros _ _ 3 (fun j hj => oscBit_expand m r (S + k + j) (by omega) (by rw [hT_eq]; omega))
    have heq : ((1 : R) / 2) ^ 3 = R.ofQ (Q.mk 1 8 (Nat.zero_lt_succ 7)) := by
      rw [R.pow_succ, R.pow_succ, R.pow_succ, R.pow_zero, R.one_mul]
      change (1 * (R.ofNat 2).inv) * (1 * (R.ofNat 2).inv) * (1 * (R.ofNat 2).inv) = _
      rw [R.one_mul, C.R_ofQ_inv_ofNat 2 (Nat.zero_lt_succ 1), ← R.ofQ_mul, ← R.ofQ_mul]
      exact congrArg R.ofQ (Quotient.sound (by decide))
    rwa [heq] at h3z
  have hw_expand_all : ∀ d : Nat, d ≤ A - 3 →
      R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ d * C.normSq (iter f2 S (oscSeq m) ⟨1, by omega⟩) ≤
      C.normSq (iter f2 (S + d) (oscSeq m) ⟨1, by omega⟩) := by
    intro d hd; induction d with
    | zero => rw [Nat.add_zero, R.pow_zero, R.one_mul]; exact R.le_refl _
    | succ d ih =>
      rw [Nat.add_succ, R.pow_succ, R.mul_comm (R.ofQ _ ^ d), R.mul_assoc]
      exact R.le_trans (R.mul_le_mul_of_nonneg_left (ih (by omega)) (R.ofQ_le (by change QRep.le _ _; decide)))
        (hw_expand_step d (by omega))
  have hT_split : N = (S + (A - 3)) + 3 := by dsimp only [A]; rw [← hN, hT_eq]; omega
  have hcomb : R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ (A - 3) *
               R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ (S + m + 3) ≤
               C.normSq (iter f2 N (oscSeq m) ⟨1, by omega⟩) := by
    rw [hT_split]
    have s1 := oscSeq_w_global_ge m (S + (A - 3)) 3
    have s2 := R.mul_le_mul_of_nonneg_left (hw_expand_all (A - 3) (Nat.le_refl _))
      (R.pow_nonneg h1681_nn 3)
    have s3 := R.mul_le_mul_of_nonneg_left hwS_ge
      (R.mul_nonneg (R.pow_nonneg h1681_nn 3)
                    (R.pow_nonneg (R.ofQ_le (by change QRep.le _ _; decide) : (0 : R) ≤ R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35))) (A - 3)))
    have h := R.le_trans (by rw [← R.mul_assoc]; exact s3) (R.le_trans s2 s1)
    have heq : R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ 3 *
               R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ (A - 3) *
               R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ (S + m) =
               R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ (A - 3) *
               R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ (S + m + 3) := by
      rw [R.mul_comm (R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ 3), R.mul_assoc,
          R.mul_comm (R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ 3), ← R.pow_add]
    rwa [heq] at h
  have h49_ge1 : 1 ≤ R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) := R.ofQ_le (by change QRep.le _ _; decide)
  have h49_nn : (0 : R) ≤ R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) := R.ofQ_le (by change QRep.le _ _; decide)
  have hdeg : A - 3 = (6 * (S + m + 3) + 6 * r) + (A - 3 - (6 * (S + m + 3) + 6 * r)) := by dsimp only [A]; omega
  have hpow_mul : ∀ (a : R) (p q : Nat), a ^ (p * q) = (a ^ p) ^ q := fun a p q => by
    induction q with
    | zero => rw [Nat.mul_zero, R.pow_zero, R.pow_zero]
    | succ q ih => rw [Nat.mul_succ, R.pow_add, R.pow_succ, ih]
  have hpow_ge : (R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6) ^ (S + m + 3) *
                 (R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6) ^ r ≤
                 R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ (A - 3) := by
    rw [hdeg, R.pow_add (R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35))) (6 * (S + m + 3) + 6 * r),
        R.pow_add (R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35))) (6 * (S + m + 3)), hpow_mul, hpow_mul]
    have hrem : 1 ≤ R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ (A - 3 - (6 * (S + m + 3) + 6 * r)) := by
      have h01 : (0 : R) ≤ 1 := R.le_of_lt (R.ofNat_pos (by omega : 0 < 1))
      have s := R.pow_le_pow h01 h49_ge1 (A - 3 - (6 * (S + m + 3) + 6 * r)); rwa [h1p _] at s
    have := R.mul_le_mul_of_nonneg_left hrem
      (R.mul_nonneg (R.pow_nonneg (R.pow_nonneg h49_nn 6) (S + m + 3)) (R.pow_nonneg (R.pow_nonneg h49_nn 6) r))
    rwa [R.mul_one] at this
  have h4r_le : (4 : R) ^ r ≤ C.normSq (iter f2 N (oscSeq m) ⟨1, by omega⟩) := by
    have s1 : (1 : R) ≤ ((R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6) * R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80))) ^ (S + m + 3) := by
      have h01 : (0 : R) ≤ 1 := R.le_of_lt (R.ofNat_pos (by omega : 0 < 1))
      have s := R.pow_le_pow h01 h1681_49 (S + m + 3); rwa [h1p _] at s
    rw [R.mul_pow] at s1
    have s2 : (4 : R) ^ r ≤ (R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6) ^ r :=
      R.pow_le_pow (R.le_of_lt (R.ofNat_pos (by omega : 0 < 4))) h49_6_ge4 r
    have s3 := R.mul_le_mul_of_nonneg_right s1 (R.pow_nonneg (R.le_of_lt (R.ofNat_pos (by omega : 0 < 4))) r)
    rw [R.one_mul] at s3
    have s4 := R.mul_le_mul_of_nonneg_left s2
      (R.mul_nonneg (R.pow_nonneg (R.pow_nonneg h49_nn 6) (S + m + 3))
                    (R.pow_nonneg h1681_nn (S + m + 3)))
    have heq : (R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6) ^ (S + m + 3) *
               R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ (S + m + 3) *
               (R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6) ^ r =
               ((R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6) ^ (S + m + 3) *
                (R.ofQ (Q.mk 49 36 (Nat.zero_lt_succ 35)) ^ 6) ^ r) *
               R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ (S + m + 3) := by
      rw [R.mul_assoc, R.mul_comm (R.ofQ (Q.mk 16 81 (Nat.zero_lt_succ 80)) ^ (S + m + 3)), ← R.mul_assoc]
    have s5 := R.le_trans s3 s4
    rw [heq] at s5
    exact R.le_trans s5 (R.le_trans (R.mul_le_mul_of_nonneg_right hpow_ge (R.pow_nonneg h1681_nn (S + m + 3))) hcomb)
  have h4r_ge_r : R.ofNat r ≤ (4 : R) ^ r := by
    have hnat : ∀ t : Nat, t ≤ 4 ^ t := fun t => by
      induction t with
      | zero => omega
      | succ t iht =>
        have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by omega)
        rw [Nat.pow_succ]; omega
    have hpow4 : ∀ t : Nat, (4 : R) ^ t = R.ofNat (4 ^ t) := fun t => by
      induction t with
      | zero => rfl
      | succ t iht => rw [R.pow_succ, iht, Nat.pow_succ, R.ofNat_mul]; rfl
    rw [hpow4 r]; exact R.ofNat_le_ofNat (hnat r)
  exact R.le_trans hJ (R.le_trans (R.ofNat_le_ofNat hr) (R.le_trans h4r_ge_r (R.le_trans h4r_le hge_w)))

-- Every point oscSeq m has an oscillating orbit under f2!
theorem oscSeq_oscillating (m : Nat) : IsOscillatingOrbit f2 (oscSeq m) :=
  ⟨oscSeq_bounded_subseq m, oscSeq_unbounded_subseq m⟩

-- Resolution of Question 2.16 Part 3!
theorem question_2_16_part_3 :
    IsEntire f2 ∧
    IsRepellingPeriodic f2 1 (p1 2 (Nat.le_refl 2)) ∧
    (∀ m : Nat, IsOscillatingOrbit f2 (oscSeq m)) ∧
    ConvergesTo oscSeq (p1 2 (Nat.le_refl 2)) :=
  ⟨f2_entire, f2_p1_repelling, oscSeq_oscillating, oscSeq_converges⟩

/-! ## Section 7: Combined Master Theorem for Fornaess-Sibony (2001), Question 2.16 -/

theorem fornaess_sibony_2001_question_2_16 :
    -- Parts 1, 2, and 4 (for every dimension n ≥ 2):
    -- Entire self-map f1 on C^n whose closure of repelling periodic orbits is NOT open in Omega(f1),
    -- and which has a sequence of hyperbolic saddle periodic points converging to its repelling fixed point.
    (∀ (n : Nat) (hn : 2 ≤ n),
      IsEntire (f1 n hn) ∧
      IsRepellingPeriodic (f1 n hn) 1 (p1 n hn) ∧
      ¬ IsOpenInSubspace (Closure (RepellingPeriodicSet (f1 n hn))) (Nonwandering (f1 n hn)) ∧
      (∀ k : Nat, IsSaddlePeriodic (f1 n hn) (k + 2) (saddleSeq n hn k)) ∧
      ConvergesTo (saddleSeq n hn) (p1 n hn)) ∧
    -- Part 3:
    -- Entire self-map f2 on C^2 with a repelling fixed point and a sequence of points
    -- converging to it whose orbits are all oscillating.
    (IsEntire f2 ∧
      IsRepellingPeriodic f2 1 (p1 2 (Nat.le_refl 2)) ∧
      (∀ m : Nat, IsOscillatingOrbit f2 (oscSeq m)) ∧
      ConvergesTo oscSeq (p1 2 (Nat.le_refl 2))) :=
  ⟨question_2_16_parts_1_2_4, question_2_16_part_3⟩

end FornaessSibonyQ216

#print axioms FornaessSibonyQ216.fornaess_sibony_2001_question_2_16
