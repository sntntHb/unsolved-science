/-
  Disproof of the Conjecture in Problem 4.4 of:
    M. Baran, L. Bialas-Ciez, R. Eggink, A. Kowalska, B. Nagy, and R. Pierzchala (2017),
    "Selected open problems in polynomial approximation and potential theory",
    Dolomites Research Notes on Approximation (DRNA) 10, pp. 161-168.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace Form21135Problem44

-- ============================================================================
-- Section 1: Exact Rationals Q (constructed from Int and Nat via Quotient)
-- ============================================================================

structure QRaw where
  num : Int
  den : Int
  den_pos : 0 < den

def qEquiv (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

theorem qEquiv_refl (a : QRaw) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QRaw} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QRaw} (hab : qEquiv a b) (hbc : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by
          rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by
          rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by
          rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  have hbp := b.den_pos
  have hne : b.den ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_right hne h1

instance qSetoid : Setoid QRaw where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

def Q : Type := Quotient qSetoid

namespace Q

def mk (n d : Int) (hd : 0 < d) : Q := Quotient.mk qSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : Q := mk n 1 (by omega)
def ofNat (n : Nat) : Q := ofInt (Int.ofNat n)

instance : OfNat Q n where ofNat := Q.ofNat n

def addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def invRaw (a : QRaw) : QRaw :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

theorem add_wd {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (addRaw a₁ b₁) (addRaw a₂ b₂) := by
  unfold qEquiv addRaw at *
  dsimp only
  grind

theorem neg_wd {a₁ a₂ : QRaw} (ha : qEquiv a₁ a₂) : qEquiv (negRaw a₁) (negRaw a₂) := by
  unfold qEquiv negRaw at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_wd {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (mulRaw a₁ b₁) (mulRaw a₂ b₂) := by
  unfold qEquiv mulRaw at *
  dsimp only
  calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
      = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b₁.num a₂.den b₂.den, ← Int.mul_assoc]
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm a₁.den b₂.num b₁.den, ← Int.mul_assoc]

theorem inv_wd {a₁ a₂ : QRaw} (ha : qEquiv a₁ a₂) : qEquiv (invRaw a₁) (invRaw a₂) := by
  unfold qEquiv invRaw at *
  have h1 := a₁.den_pos
  have h2 := a₂.den_pos
  by_cases hp1 : 0 < a₁.num
  · have hp2 : 0 < a₂.num := by
      have hm : 0 < a₁.num * a₂.den := Int.mul_pos hp1 h2
      rw [ha] at hm
      by_cases h : 0 < a₂.num
      · exact h
      · have : a₂.num * a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    simp [hp1, hp2]
    grind
  · by_cases hn1 : a₁.num < 0
    · have hp2 : ¬ (0 < a₂.num) := by
        intro hpos
        have hm1 : a₁.num * a₂.den < 0 := Int.mul_neg_of_neg_of_pos hn1 h2
        have hm2 : 0 < a₂.num * a₁.den := Int.mul_pos hpos h1
        omega
      have hn2 : a₂.num < 0 := by
        have hm1 : a₁.num * a₂.den < 0 := Int.mul_neg_of_neg_of_pos hn1 h2
        rw [ha] at hm1
        by_cases h : a₂.num < 0
        · exact h
        · have : 0 ≤ a₂.num * a₁.den := Int.mul_nonneg (by omega) (by omega)
          omega
      simp [hp1, hn1, hp2, hn2]
      grind
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        cases Int.mul_eq_zero.mp ha.symm with
        | inl h => exact h
        | inr h => omega
      simp [hz1, hz2]

def add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (addRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (add_wd ha hb))

def neg : Q → Q := Quotient.lift (fun a => Quotient.mk qSetoid (negRaw a))
  (fun _ _ ha => Quotient.sound (neg_wd ha))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (mulRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (mul_wd ha hb))

def inv : Q → Q := Quotient.lift (fun a => Quotient.mk qSetoid (invRaw a))
  (fun _ _ ha => Quotient.sound (inv_wd ha))

def div (a b : Q) : Q := mul a (inv b)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

def leRaw (a b : QRaw) : Prop := a.num * b.den ≤ b.num * a.den
def ltRaw (a b : QRaw) : Prop := a.num * b.den < b.num * a.den

theorem le_wd {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    leRaw a₁ b₁ = leRaw a₂ b₂ := by
  apply propext
  unfold leRaw qEquiv at *
  have h1 := a₁.den_pos; have h2 := a₂.den_pos; have h3 := b₁.den_pos; have h4 := b₂.den_pos
  constructor <;> intro h
  · have hm : (a₁.num * b₁.den) * (a₂.den * b₂.den) ≤ (b₁.num * a₁.den) * (a₂.den * b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (by exact Int.le_of_lt (Int.mul_pos h2 h4))
    have hl : (a₁.num * b₁.den) * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      calc (a₁.num * b₁.den) * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b₁.den a₂.den b₂.den, ← Int.mul_assoc]
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha]
        _ = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm b₁.den b₂.den,
                Int.mul_left_comm a₁.den b₂.den b₁.den, ← Int.mul_assoc]
    have hr : (b₁.num * a₁.den) * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      calc (b₁.num * a₁.den) * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a₂.den b₂.den,
                Int.mul_left_comm a₁.den b₂.den a₂.den, ← Int.mul_assoc]
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb]
        _ = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a₁.den a₂.den,
                Int.mul_left_comm b₁.den a₂.den a₁.den, ← Int.mul_assoc, Int.mul_assoc b₂.num,
                Int.mul_comm b₁.den a₁.den]
    rw [hl, hr] at hm
    exact Int.le_of_mul_le_mul_right hm (Int.mul_pos h1 h3)
  · have hm : (a₂.num * b₂.den) * (a₁.den * b₁.den) ≤ (b₂.num * a₂.den) * (a₁.den * b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (by exact Int.le_of_lt (Int.mul_pos h1 h3))
    have hl : (a₂.num * b₂.den) * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
      calc (a₂.num * b₂.den) * (a₁.den * b₁.den)
          = (a₂.num * a₁.den) * (b₂.den * b₁.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b₂.den a₁.den b₁.den, ← Int.mul_assoc]
        _ = (a₁.num * a₂.den) * (b₂.den * b₁.den) := by rw [← ha]
        _ = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm b₂.den b₁.den,
                Int.mul_left_comm a₂.den b₁.den b₂.den, ← Int.mul_assoc]
    have hr : (b₂.num * a₂.den) * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
      calc (b₂.num * a₂.den) * (a₁.den * b₁.den)
          = (b₂.num * b₁.den) * (a₂.den * a₁.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a₁.den b₁.den,
                Int.mul_left_comm a₂.den b₁.den a₁.den, ← Int.mul_assoc]
        _ = (b₁.num * b₂.den) * (a₂.den * a₁.den) := by rw [← hb]
        _ = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
            rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm a₂.den a₁.den,
                Int.mul_left_comm b₂.den a₁.den a₂.den, ← Int.mul_assoc, Int.mul_assoc b₁.num,
                Int.mul_comm b₂.den a₂.den]
    rw [hl, hr] at hm
    exact Int.le_of_mul_le_mul_right hm (Int.mul_pos h2 h4)

def le : Q → Q → Prop := Quotient.lift₂ leRaw (fun _ _ _ _ ha hb => le_wd ha hb)
def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

def mkRaw (a : QRaw) : Q := Quotient.mk qSetoid a

theorem q_eq_iff (a b : QRaw) :
    (mkRaw a = mkRaw b) ↔ a.num * b.den = b.num * a.den := by
  constructor
  · intro h; exact Quotient.exact h
  · intro h; exact Quotient.sound h

theorem q_le_iff (a b : QRaw) :
    (mkRaw a ≤ mkRaw b) ↔ a.num * b.den ≤ b.num * a.den := Iff.rfl

theorem q_lt_iff (a b : QRaw) :
    (mkRaw a < mkRaw b) ↔ a.num * b.den < b.num * a.den := by
  change (leRaw a b ∧ mkRaw a ≠ mkRaw b) ↔ a.num * b.den < b.num * a.den
  rw [ne_eq, q_eq_iff]
  unfold leRaw
  omega

theorem add_comm (a b : Q) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by change _ = _; dsimp [addRaw]; grind)

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by change _ = _; dsimp [addRaw]; grind)

theorem zero_add (a : Q) : 0 + a = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; dsimp [addRaw]; grind)

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; dsimp [addRaw, negRaw]; grind)

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : Q) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by change _ = _; dsimp [mulRaw]; grind)

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by change _ = _; dsimp [mulRaw]; grind)

theorem one_mul (a : Q) : 1 * a = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; dsimp [mulRaw]; grind)

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem mul_add (a b c : Q) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by change _ = _; dsimp [mulRaw, addRaw]; grind)

theorem add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_zero (a : Q) : a * 0 = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; dsimp [mulRaw]; grind)

theorem zero_mul (a : Q) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by change _ = _; dsimp [mulRaw, negRaw]; grind)

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : Q) : -(-a) = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by change _ = _; dsimp [negRaw]; grind)

theorem neg_add (a b : Q) : -(a + b) = (-a) + (-b) :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by change _ = _; dsimp [addRaw, negRaw]; grind)

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem mul_inv_cancel (a : Q) (ha : a ≠ 0) : a * inv a = 1 := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hne : x.num ≠ 0 := by
    intro h0
    apply hx
    exact Quotient.sound (by change _ = _; dsimp; rw [h0]; grind)
  apply Quotient.sound
  change (mulRaw x (invRaw x)).num * 1 = 1 * (mulRaw x (invRaw x)).den
  unfold mulRaw invRaw
  by_cases hp : 0 < x.num
  · simp [hp]; grind
  · have hn : x.num < 0 := by omega
    simp [hp, hn]; grind

theorem zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  have := Quotient.exact h
  change (0 : Int) * 1 = 1 * 1 at this
  omega

theorem le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a fun _ => Int.le_refl _

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound (by change x.num * y.den = y.num * x.den; exact Int.le_antisymm h1 h2)) h1 h2

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Quotient.inductionOn₃ a b c (fun x y z h1 h2 => by
    change x.num * y.den ≤ y.num * x.den at h1
    change y.num * z.den ≤ z.num * y.den at h2
    change x.num * z.den ≤ z.num * x.den
    have hx := x.den_pos; have hy := y.den_pos; have hz := z.den_pos
    have m1 : x.num * y.den * z.den ≤ y.num * x.den * z.den :=
      Int.mul_le_mul_of_nonneg_right h1 (by omega)
    have m2 : y.num * z.den * x.den ≤ z.num * y.den * x.den :=
      Int.mul_le_mul_of_nonneg_right h2 (by omega)
    have m3 : x.num * z.den * y.den ≤ z.num * x.den * y.den := by grind
    exact Int.le_of_mul_le_mul_right m3 hy) h1 h2

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun x y => by
    change x.num * y.den ≤ y.num * x.den ∨ y.num * x.den ≤ x.num * y.den
    omega

theorem lt_iff_not_le {a b : Q} : a < b ↔ ¬ (b ≤ a) := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change mkRaw x < mkRaw y ↔ ¬ (mkRaw y ≤ mkRaw x)
  rw [q_lt_iff, q_le_iff]; omega

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c :=
  Quotient.inductionOn₃ a b c (fun x y z h => by
    change x.num * y.den ≤ y.num * x.den at h
    change (x.num * z.den + z.num * x.den) * (y.den * z.den) ≤
           (y.num * z.den + z.num * y.den) * (x.den * z.den)
    have hz : 0 ≤ z.den * z.den := Int.mul_nonneg (by have := z.den_pos; omega) (by have := z.den_pos; omega)
    have m := Int.mul_le_mul_of_nonneg_right h hz
    grind) h

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_le_add_right h2 b)

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Quotient.inductionOn₂ a b (fun x y ha hb => by
    change 0 * x.den ≤ x.num * 1 at ha
    change 0 * y.den ≤ y.num * 1 at hb
    change 0 * (x.den * y.den) ≤ (x.num * y.num) * 1
    have hxn : 0 ≤ x.num := by omega
    have hyn : 0 ≤ y.num := by omega
    have := Int.mul_nonneg hxn hyn
    omega) ha hb

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Quotient.inductionOn₂ a b (fun x y ha hb => by
    change mkRaw ⟨0, 1, by omega⟩ < mkRaw x at ha
    change mkRaw ⟨0, 1, by omega⟩ < mkRaw y at hb
    change mkRaw ⟨0, 1, by omega⟩ < mkRaw (mulRaw x y)
    rw [q_lt_iff] at ha hb ⊢
    dsimp [mulRaw] at ha hb ⊢
    have hxn : 0 < x.num := by omega
    have hyn : 0 < y.num := by omega
    have := Int.mul_pos hxn hyn
    omega) ha hb

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by
    have := add_le_add_right h (-a)
    rwa [add_neg_cancel] at this
  have h2 : 0 ≤ c * (b - a) := mul_nonneg hc h1
  have h3 := add_le_add_right h2 (c * a)
  rw [zero_add, sub_eq_add_neg, mul_add, mul_neg, add_assoc, neg_add_cancel, add_zero] at h3
  exact h3

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hr : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rw [hl, hr] at h1
  exact h1

def abs (a : Q) : Q :=
  Quotient.lift (fun x => Quotient.mk qSetoid ⟨if 0 ≤ x.num then x.num else -x.num, x.den, x.den_pos⟩)
    (fun x y h => by
      apply Quotient.sound
      change (if 0 ≤ x.num then x.num else -x.num) * y.den = (if 0 ≤ y.num then y.num else -y.num) * x.den
      change x.num * y.den = y.num * x.den at h
      have hx := x.den_pos; have hy := y.den_pos
      by_cases h1 : 0 ≤ x.num <;> by_cases h2 : 0 ≤ y.num <;> simp [h1, h2]
      · exact h
      · have : 0 ≤ x.num * y.den := Int.mul_nonneg h1 (by omega)
        have : y.num * x.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) hx
        omega
      · have : x.num * y.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) hy
        have : 0 ≤ y.num * x.den := Int.mul_nonneg h2 (by omega)
        omega
      · grind) a

theorem abs_nonneg (a : Q) : 0 ≤ abs a :=
  Quotient.inductionOn a fun x => by
    change 0 * x.den ≤ (if 0 ≤ x.num then x.num else -x.num) * 1
    split <;> omega

theorem abs_le_iff {a b : Q} : abs a ≤ b ↔ (-b ≤ a ∧ a ≤ b) :=
  Quotient.inductionOn₂ a b fun x y => by
    change (if 0 ≤ x.num then x.num else -x.num) * y.den ≤ y.num * x.den ↔
           ((-y.num) * x.den ≤ x.num * y.den ∧ x.num * y.den ≤ y.num * x.den)
    have hx := x.den_pos; have hy := y.den_pos
    split
    · rename_i h
      have hnn : 0 ≤ x.num * y.den := Int.mul_nonneg h (by omega)
      constructor
      · intro hle; exact ⟨by rw [Int.neg_mul]; omega, hle⟩
      · intro ⟨_, hle⟩; exact hle
    · rename_i h
      have hng : x.num * y.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) hy
      rw [Int.neg_mul, Int.neg_mul]
      omega

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  have ha := abs_le_iff.mp (le_refl (abs a))
  have hb := abs_le_iff.mp (le_refl (abs b))
  constructor
  · rw [neg_add]; exact add_le_add ha.1 hb.1
  · exact add_le_add ha.2 hb.2

theorem abs_neg (a : Q) : abs (-a) = abs a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (if 0 ≤ -x.num then -x.num else -(-x.num)) * x.den = (if 0 ≤ x.num then x.num else -x.num) * x.den
    by_cases h1 : 0 ≤ -x.num <;> by_cases h2 : 0 ≤ x.num <;> simp only [h1, h2, ite_true, ite_false] <;> grind)

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have : a - b = -(b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [this, abs_neg]

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change (if 0 ≤ x.num * y.num then x.num * y.num else -(x.num * y.num)) * (x.den * y.den) =
           ((if 0 ≤ x.num then x.num else -x.num) * (if 0 ≤ y.num then y.num else -y.num)) * (x.den * y.den)
    have hx := x.den_pos; have hy := y.den_pos
    by_cases h1 : 0 ≤ x.num <;> by_cases h2 : 0 ≤ y.num
    · have h3 : 0 ≤ x.num * y.num := Int.mul_nonneg h1 h2
      simp [h1, h2, h3]
    · by_cases h3 : 0 ≤ x.num * y.num
      · have hz : x.num = 0 := by
          by_cases hx0 : x.num = 0
          · exact hx0
          · have : x.num * y.num < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
            omega
        simp [hz]
      · simp [h1, h2, h3]; grind
    · by_cases h3 : 0 ≤ x.num * y.num
      · have hz : y.num = 0 := by
          by_cases hy0 : y.num = 0
          · exact hy0
          · have : x.num * y.num < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega)
            omega
        simp [hz]
      · simp [h1, h2, h3]; grind
    · have h3 : 0 ≤ x.num * y.num := by
        have : 0 ≤ (-x.num) * (-y.num) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.neg_mul_neg] at this; exact this
      simp [h1, h2, h3]; grind)

def invNat (n : Nat) : Q := mk 1 ((n : Int) + 1) (by omega)

theorem invNat_pos (n : Nat) : (0 : Q) < invNat n := by
  change mkRaw ⟨0, 1, by omega⟩ < mkRaw ⟨1, (n : Int) + 1, by omega⟩
  rw [q_lt_iff]; dsimp; omega

theorem invNat_anti {m n : Nat} (h : m ≤ n) : invNat n ≤ invNat m := by
  change mkRaw ⟨1, (n : Int) + 1, by omega⟩ ≤ mkRaw ⟨1, (m : Int) + 1, by omega⟩
  rw [q_le_iff]; dsimp; omega

theorem archimedean (a : Q) : ∃ N : Nat, a ≤ ofNat N :=
  Quotient.inductionOn a fun x => by
    have hd := x.den_pos
    refine ⟨x.num.natAbs, ?_⟩
    change mkRaw x ≤ mkRaw ⟨(x.num.natAbs : Int), 1, by omega⟩
    rw [q_le_iff]; dsimp
    have h1 : x.num ≤ (x.num.natAbs : Int) := Int.le_natAbs
    have h2 : (x.num.natAbs : Int) * 1 ≤ (x.num.natAbs : Int) * x.den :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

theorem exists_invNat_lt {eps : Q} (he : 0 < eps) : ∃ N : Nat, invNat N < eps := by
  refine Quotient.inductionOn eps (fun x hx => ?_) he
  change mkRaw ⟨0, 1, by omega⟩ < mkRaw x at hx
  rw [q_lt_iff] at hx; dsimp at hx
  have hxn : 0 < x.num := by omega
  have hxd := x.den_pos
  refine ⟨x.den.natAbs, ?_⟩
  change mkRaw ⟨1, (x.den.natAbs : Int) + 1, by omega⟩ < mkRaw x
  rw [q_lt_iff]; dsimp
  have h1 : x.den ≤ (x.den.natAbs : Int) := Int.le_natAbs
  have h2 : ((x.den.natAbs : Int) + 1) ≤ x.num * ((x.den.natAbs : Int) + 1) := by
    have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ x.num by omega) (by omega : (0 : Int) ≤ (x.den.natAbs : Int) + 1)
    omega
  omega

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_not_le] at h2 ⊢
  intro hca; exact h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_not_le] at h1 ⊢
  intro hca; exact h1 (le_trans h2 hca)

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem lt_irrefl (a : Q) : ¬ (a < a) := by
  rw [lt_iff_not_le]; intro h; exact h (le_refl a)

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [lt_iff_not_le] at h ⊢
  intro hle
  have h1 := add_le_add_right hle (-c)
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h1
  exact h h1

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_lt_add_right h2 b)

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem sub_zero (a : Q) : a - 0 = a := by
  rw [sub_eq_add_neg]; change a + (-0) = a
  have h0 : -(0 : Q) = 0 := Quotient.sound (by change (-0) * 1 = 0 * 1; omega)
  rw [h0, add_zero]

theorem abs_zero : abs 0 = 0 := Quotient.sound (by change (if (0 : Int) ≤ 0 then (0 : Int) else -0) * 1 = 0 * 1; simp)

theorem abs_pos_of_ne_zero {a : Q} (ha : a ≠ 0) : 0 < abs a := by
  rw [lt_iff_not_le]; intro hle
  have h0 : abs a = 0 := le_antisymm hle (abs_nonneg a)
  have h1 := abs_le_iff.mp (by rw [h0]; exact le_refl 0)
  have hneg0 : -(0 : Q) = 0 := Quotient.sound (by change (-0) * 1 = 0 * 1; omega)
  rw [hneg0] at h1
  exact ha (le_antisymm h1.2 h1.1)

theorem abs_sub_le (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
        neg_add_cancel, zero_add]
  rw [h]; exact abs_add_le _ _

theorem two_pos : (0 : Q) < 2 := by
  change mkRaw ⟨0, 1, by omega⟩ < mkRaw ⟨2, 1, by omega⟩
  rw [q_lt_iff]; dsimp; omega

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  change mkRaw ⟨0, 1, by omega⟩ < mkRaw x at hx
  rw [q_lt_iff] at hx; dsimp at hx
  have hxn : 0 < x.num := by omega
  change mkRaw ⟨0, 1, by omega⟩ < mkRaw (invRaw x)
  rw [q_lt_iff]; unfold invRaw; simp [hxn]; have := x.den_pos; omega

theorem half_pos {a : Q} (ha : 0 < a) : 0 < a / 2 :=
  mul_pos ha (inv_pos two_pos)

theorem add_halves (a : Q) : a / 2 + a / 2 = a := by
  change a * inv 2 + a * inv 2 = a
  rw [← mul_add]
  have h2 : inv 2 + inv 2 = 1 := by
    have h1 : (2 : Q) * inv 2 = 1 := mul_inv_cancel 2 (by intro h; exact lt_irrefl 0 (h ▸ two_pos))
    have h11 : (2 : Q) = 1 + 1 := Quotient.sound (by change 2 * 1 = (1 * 1 + 1 * 1) * 1; omega)
    rw [h11, add_mul, one_mul] at h1
    exact h1
  rw [h2, mul_one]

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < b - a := by
    have := add_lt_add_right h (-a)
    rwa [add_neg_cancel] at this
  have h2 : 0 < c * (b - a) := mul_pos hc h1
  have h3 := add_lt_add_right h2 (c * a)
  rw [zero_add, sub_eq_add_neg, mul_add, mul_neg, add_assoc, neg_add_cancel, add_zero] at h3
  exact h3

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)

theorem mul_div_cancel {a b : Q} (hb : b ≠ 0) : (a / b) * b = a := by
  change a * inv b * b = a
  rw [mul_assoc, mul_comm (inv b) b, mul_inv_cancel b hb, mul_one]

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm, mul_div_cancel hb]

theorem inv_abs (a : Q) : inv (abs a) = abs (inv a) := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  have hx := x.den_pos
  change (invRaw ⟨if 0 ≤ x.num then x.num else -x.num, x.den, x.den_pos⟩).num * (invRaw x).den =
         (if 0 ≤ (invRaw x).num then (invRaw x).num else -(invRaw x).num) *
         (invRaw ⟨if 0 ≤ x.num then x.num else -x.num, x.den, x.den_pos⟩).den
  unfold invRaw
  by_cases hp : 0 < x.num
  · have hge : 0 ≤ x.num := by omega
    have hxd : 0 ≤ x.den := by omega
    simp [hp, hge, hxd]
  · by_cases hn : x.num < 0
    · have hge : ¬ (0 ≤ x.num) := by omega
      have hdn : ¬ (x.den ≤ 0) := by omega
      simp [hp, hn, hge, hdn]
    · have hz : x.num = 0 := by omega
      simp [hz]

theorem abs_of_nonneg {a : Q} (h : 0 ≤ a) : abs a = a := by
  refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) h
  change (0 : Int) * x.den ≤ x.num * 1 at hx
  have hxn : 0 ≤ x.num := by omega
  change (if 0 ≤ x.num then x.num else -x.num) * x.den = x.num * x.den
  simp [hxn]

theorem eq_of_abs_sub_lt_all {a b : Q} (h : ∀ eps : Q, 0 < eps → abs (a - b) < eps) : a = b := by
  by_cases hab : a = b
  · exact hab
  · have hne : a - b ≠ 0 := by
      intro h0
      apply hab
      have := congrArg (fun t => t + b) h0
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
      exact this
    exact False.elim (lt_irrefl _ (h _ (abs_pos_of_ne_zero hne)))

end Q

-- ============================================================================
-- Section 2: Cauchy Reals R (complete ordered field, zero custom axioms)
-- ============================================================================

structure CRaw where
  seq : Nat → Q
  cauchy : ∀ eps : Q, 0 < eps → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (seq m - seq n) < eps

def rEquiv (a b : CRaw) : Prop :=
  ∀ eps : Q, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < eps

theorem rEquiv_refl (a : CRaw) : rEquiv a a := fun eps he =>
  ⟨0, fun n _ => by rw [Q.sub_self, Q.abs_zero]; exact he⟩

theorem rEquiv_symm {a b : CRaw} (h : rEquiv a b) : rEquiv b a := fun eps he => by
  obtain ⟨N, hN⟩ := h eps he
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem rEquiv_trans {a b c : CRaw} (hab : rEquiv a b) (hbc : rEquiv b c) : rEquiv a c :=
  fun eps he => by
    obtain ⟨N1, hN1⟩ := hab (eps / 2) (Q.half_pos he)
    obtain ⟨N2, hN2⟩ := hbc (eps / 2) (Q.half_pos he)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have h3 := Q.add_lt_add h1 h2
    rw [Q.add_halves] at h3
    exact Q.lt_of_le_of_lt (Q.abs_sub_le _ (b.seq n) _) h3

instance rSetoid : Setoid CRaw where
  r := rEquiv
  iseqv := ⟨rEquiv_refl, rEquiv_symm, rEquiv_trans⟩

def R : Type := Quotient rSetoid

namespace R

def mkRaw (a : CRaw) : R := Quotient.mk rSetoid a

def ofQRaw (q : Q) : CRaw :=
  ⟨fun _ => q, fun eps he => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact he⟩⟩

def ofQ (q : Q) : R := mkRaw (ofQRaw q)
def ofInt (n : Int) : R := ofQ (Q.ofInt n)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)

instance : OfNat R n where ofNat := R.ofNat n

theorem seq_bounded (a : CRaw) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 1 (by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega)
  have hfin : ∀ k : Nat, ∃ M : Q, 0 < M ∧ ∀ i : Nat, i ≤ k → Q.abs (a.seq i) ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨Q.abs (a.seq 0) + 1, ?_, fun i hi => ?_⟩
      · have h0 := Q.abs_nonneg (a.seq 0)
        have h1 : (0 : Q) < 1 := by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega
        exact Q.lt_of_le_of_lt h0 (by have := Q.add_lt_add_right h1 (Q.abs (a.seq 0)); rw [Q.zero_add, Q.add_comm] at this; exact this)
      · have hi0 : i = 0 := by omega
        rw [hi0]
        have h1 : (0 : Q) ≤ 1 := Q.le_of_lt (by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega)
        have := Q.add_le_add_right h1 (Q.abs (a.seq 0))
        rwa [Q.zero_add, Q.add_comm] at this
    | succ k ih =>
      obtain ⟨M, hMpos, hM⟩ := ih
      refine ⟨M + Q.abs (a.seq (k + 1)), ?_, fun i hi => ?_⟩
      · have := Q.add_le_add_right (Q.abs_nonneg (a.seq (k + 1))) M
        rw [Q.zero_add, Q.add_comm] at this
        exact Q.lt_of_lt_of_le hMpos this
      · by_cases hik : i ≤ k
        · have := Q.add_le_add_right (Q.abs_nonneg (a.seq (k + 1))) M
          rw [Q.zero_add, Q.add_comm] at this
          exact Q.le_trans (hM i hik) this
        · have hieq : i = k + 1 := by omega
          rw [hieq]
          have := Q.add_le_add_right (Q.le_of_lt hMpos) (Q.abs (a.seq (k + 1)))
          rwa [Q.zero_add] at this
  obtain ⟨M, hMpos, hM⟩ := hfin N
  refine ⟨M + 1, ?_, fun n => ?_⟩
  · have h1 : (0 : Q) ≤ 1 := Q.le_of_lt (by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega)
    have := Q.add_le_add_right h1 M; rw [Q.zero_add, Q.add_comm] at this
    exact Q.lt_of_lt_of_le hMpos this
  · by_cases hn : n ≤ N
    · have h1 : (0 : Q) ≤ 1 := Q.le_of_lt (by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega)
      have := Q.add_le_add_right h1 M; rw [Q.zero_add, Q.add_comm] at this
      exact Q.le_trans (hM n hn) this
    · have hge : N ≤ n := by omega
      have hdiff := Q.le_of_lt (hN n N hge (Nat.le_refl N))
      have htri : Q.abs (a.seq n) ≤ Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) := by
        have := Q.abs_sub_le (a.seq n) (a.seq N) 0
        rwa [Q.sub_zero, Q.sub_zero] at this
      have h2 := Q.add_le_add hdiff (hM N (Nat.le_refl N))
      rw [Q.add_comm 1 M] at h2
      exact Q.le_trans htri h2

def addRaw (a b : CRaw) : CRaw where
  seq n := a.seq n + b.seq n
  cauchy eps he := by
    obtain ⟨N1, hN1⟩ := a.cauchy (eps / 2) (Q.half_pos he)
    obtain ⟨N2, hN2⟩ := b.cauchy (eps / 2) (Q.half_pos he)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [heq]
    have h3 := Q.add_lt_add h1 h2
    rw [Q.add_halves] at h3
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) h3

def negRaw (a : CRaw) : CRaw where
  seq n := -a.seq n
  cauchy eps he := by
    obtain ⟨N, hN⟩ := a.cauchy eps he
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : (-a.seq m) - (-a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn

def mulRaw (a b : CRaw) : CRaw where
  seq n := a.seq n * b.seq n
  cauchy eps he := by
    obtain ⟨Ba, hBa, hB⟩ := seq_bounded a
    obtain ⟨Bb, hBb, hBb_le⟩ := seq_bounded b
    have he1 : 0 < (eps / 2) / Bb := Q.div_pos (Q.half_pos he) hBb
    have he2 : 0 < (eps / 2) / Ba := Q.div_pos (Q.half_pos he) hBa
    obtain ⟨N1, hN1⟩ := a.cauchy _ he1
    obtain ⟨N2, hN2⟩ := b.cauchy _ he2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hident : a.seq m * b.seq m - a.seq n * b.seq n =
        a.seq m * (b.seq m - b.seq n) + (a.seq m - a.seq n) * b.seq n := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.mul_add, Q.add_mul,
          Q.mul_neg, Q.neg_mul, Q.add_assoc, ← Q.add_assoc (-(a.seq m * b.seq n)),
          Q.neg_add_cancel, Q.zero_add]
    rw [hident]
    have hm1 : Q.abs (a.seq m * (b.seq m - b.seq n)) < eps / 2 := by
      rw [Q.abs_mul]
      have p1 := Q.mul_le_mul_of_nonneg_right (hB m) (Q.abs_nonneg (b.seq m - b.seq n))
      have p2 := Q.mul_lt_mul_of_pos_left h2 hBa
      have hne : Ba ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ hBa)
      rw [Q.div_mul_cancel hne] at p2
      exact Q.lt_of_le_of_lt p1 p2
    have hm2 : Q.abs ((a.seq m - a.seq n) * b.seq n) < eps / 2 := by
      rw [Q.abs_mul]
      have p1 := Q.mul_le_mul_of_nonneg_left (hBb_le n) (Q.abs_nonneg (a.seq m - a.seq n))
      have p2 := Q.mul_lt_mul_of_pos_right h1 hBb
      have hne : Bb ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ hBb)
      rw [Q.mul_div_cancel hne] at p2
      exact Q.lt_of_le_of_lt p1 p2
    have hsum := Q.add_lt_add hm1 hm2
    rw [Q.add_halves] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

theorem add_wd {a₁ a₂ b₁ b₂ : CRaw} (ha : rEquiv a₁ a₂) (hb : rEquiv b₁ b₂) :
    rEquiv (addRaw a₁ b₁) (addRaw a₂ b₂) := fun eps he => by
  obtain ⟨N1, hN1⟩ := ha (eps / 2) (Q.half_pos he)
  obtain ⟨N2, hN2⟩ := hb (eps / 2) (Q.half_pos he)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change Q.abs ((a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n)) < eps
  have heq : (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) =
      (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc, Q.add_assoc, ← Q.add_assoc (b₁.seq n), Q.add_comm (b₁.seq n) (-a₂.seq n),
        Q.add_assoc (-a₂.seq n), ← Q.add_assoc]
  rw [heq]
  have h3 := Q.add_lt_add h1 h2
  rw [Q.add_halves] at h3
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) h3

theorem neg_wd {a₁ a₂ : CRaw} (ha : rEquiv a₁ a₂) : rEquiv (negRaw a₁) (negRaw a₂) :=
  fun eps he => by
    obtain ⟨N, hN⟩ := ha eps he
    refine ⟨N, fun n hn => ?_⟩
    change Q.abs ((-a₁.seq n) - (-a₂.seq n)) < eps
    have heq : (-a₁.seq n) - (-a₂.seq n) = -(a₁.seq n - a₂.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [heq, Q.abs_neg]
    exact hN n hn

theorem mul_wd {a₁ a₂ b₁ b₂ : CRaw} (ha : rEquiv a₁ a₂) (hb : rEquiv b₁ b₂) :
    rEquiv (mulRaw a₁ b₁) (mulRaw a₂ b₂) := fun eps he => by
  obtain ⟨Ba, hBa, hB⟩ := seq_bounded a₁
  obtain ⟨Bb, hBb, hBb_le⟩ := seq_bounded b₂
  obtain ⟨N1, hN1⟩ := ha ((eps / 2) / Bb) (Q.div_pos (Q.half_pos he) hBb)
  obtain ⟨N2, hN2⟩ := hb ((eps / 2) / Ba) (Q.div_pos (Q.half_pos he) hBa)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change Q.abs (a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n) < eps
  have hident : a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n =
      a₁.seq n * (b₁.seq n - b₂.seq n) + (a₁.seq n - a₂.seq n) * b₂.seq n := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.mul_add, Q.add_mul,
        Q.mul_neg, Q.neg_mul, Q.add_assoc, ← Q.add_assoc (-(a₁.seq n * b₂.seq n)),
        Q.neg_add_cancel, Q.zero_add]
  rw [hident]
  have hm1 : Q.abs (a₁.seq n * (b₁.seq n - b₂.seq n)) < eps / 2 := by
    rw [Q.abs_mul]
    have p1 := Q.mul_le_mul_of_nonneg_right (hB n) (Q.abs_nonneg (b₁.seq n - b₂.seq n))
    have p2 := Q.mul_lt_mul_of_pos_left h2 hBa
    have hne : Ba ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ hBa)
    rw [Q.div_mul_cancel hne] at p2
    exact Q.lt_of_le_of_lt p1 p2
  have hm2 : Q.abs ((a₁.seq n - a₂.seq n) * b₂.seq n) < eps / 2 := by
    rw [Q.abs_mul]
    have p1 := Q.mul_le_mul_of_nonneg_left (hBb_le n) (Q.abs_nonneg (a₁.seq n - a₂.seq n))
    have p2 := Q.mul_lt_mul_of_pos_right h1 hBb
    have hne : Bb ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ hBb)
    rw [Q.mul_div_cancel hne] at p2
    exact Q.lt_of_le_of_lt p1 p2
  have hsum := Q.add_lt_add hm1 hm2
  rw [Q.add_halves] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) hsum

def add : R → R → R := Quotient.lift₂ (fun a b => mkRaw (addRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (add_wd ha hb))

def neg : R → R := Quotient.lift (fun a => mkRaw (negRaw a))
  (fun _ _ ha => Quotient.sound (neg_wd ha))

def sub (a b : R) : R := add a (neg b)

def mul : R → R → R := Quotient.lift₂ (fun a b => mkRaw (mulRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (mul_wd ha hb))

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨sub⟩
instance : Mul R := ⟨mul⟩

def leRaw (a b : CRaw) : Prop :=
  ∀ eps : Q, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + eps

theorem le_wd {a₁ a₂ b₁ b₂ : CRaw} (ha : rEquiv a₁ a₂) (hb : rEquiv b₁ b₂) :
    leRaw a₁ b₁ = leRaw a₂ b₂ := by
  apply propext
  suffices ∀ x₁ x₂ y₁ y₂ : CRaw, rEquiv x₁ x₂ → rEquiv y₁ y₂ → leRaw x₁ y₁ → leRaw x₂ y₂ from
    ⟨this a₁ a₂ b₁ b₂ ha hb, this a₂ a₁ b₂ b₁ (rEquiv_symm ha) (rEquiv_symm hb)⟩
  intro x₁ x₂ y₁ y₂ hx hy hle eps he
  have he2 := Q.half_pos he
  have he4 := Q.half_pos he2
  obtain ⟨N1, hN1⟩ := hx (eps / 2 / 2) he4
  obtain ⟨N2, hN2⟩ := hy (eps / 2 / 2) he4
  obtain ⟨N3, hN3⟩ := hle (eps / 2) he2
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
  have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
  have d1 := (Q.abs_le_iff.mp (Q.le_of_lt (hN1 n hn1))).1
  have d2 := (Q.abs_le_iff.mp (Q.le_of_lt (hN2 n hn2))).2
  have d3 := hN3 n hn3
  -- x2 - x1 ≤ eps/4, x1 ≤ y1 + eps/2, y1 - y2 ≤ eps/4
  have p1 : x₂.seq n ≤ x₁.seq n + (eps / 2 / 2) := by
    have := Q.add_le_add_right (Q.neg_le_neg d1) (x₁.seq n)
    rw [Q.neg_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm (-x₁.seq n), Q.add_assoc,
        Q.neg_add_cancel, Q.add_zero] at this
    rwa [Q.add_comm] at this
  have p2 : y₁.seq n ≤ y₂.seq n + (eps / 2 / 2) := by
    have := Q.add_le_add_right d2 (y₂.seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at this
    exact this
  have p3 := Q.le_trans p1 (Q.add_le_add_right d3 (eps / 2 / 2))
  have p4 := Q.le_trans p3 (Q.add_le_add_right (Q.add_le_add_right p2 (eps / 2)) (eps / 2 / 2))
  have hr : y₂.seq n + eps / 2 / 2 + eps / 2 + eps / 2 / 2 = y₂.seq n + eps := by
    rw [Q.add_assoc, Q.add_assoc, Q.add_comm (eps / 2) (eps / 2 / 2), ← Q.add_assoc (eps / 2 / 2) (eps / 2 / 2),
        Q.add_halves, Q.add_halves]
  rwa [hr] at p4

def le : R → R → Prop := Quotient.lift₂ leRaw (fun _ _ _ _ ha hb => le_wd ha hb)
def lt (a b : R) : Prop := le a b ∧ a ≠ b

instance : LE R := ⟨le⟩
instance : LT R := ⟨lt⟩

-- Ring laws on R (all pointwise from Q!)
theorem add_comm (a b : R) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) < eps
                      rw [Q.add_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact he⟩

theorem add_assoc (a b c : R) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs (((x.seq n + y.seq n) + z.seq n) - (x.seq n + (y.seq n + z.seq n))) < eps
                      rw [Q.add_assoc, Q.sub_self, Q.abs_zero]; exact he⟩

theorem zero_add (a : R) : 0 + a = a :=
  Quotient.inductionOn a fun x => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs ((0 + x.seq n) - x.seq n) < eps
                      rw [Q.zero_add, Q.sub_self, Q.abs_zero]; exact he⟩

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs ((x.seq n + -x.seq n) - 0) < eps
                      rw [Q.add_neg_cancel, Q.sub_self, Q.abs_zero]; exact he⟩

theorem neg_add_cancel (a : R) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : R) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs (x.seq n * y.seq n - y.seq n * x.seq n) < eps
                      rw [Q.mul_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact he⟩

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs (x.seq n * y.seq n * z.seq n - x.seq n * (y.seq n * z.seq n)) < eps
                      rw [Q.mul_assoc, Q.sub_self, Q.abs_zero]; exact he⟩

theorem one_mul (a : R) : 1 * a = a :=
  Quotient.inductionOn a fun x => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs (1 * x.seq n - x.seq n) < eps
                      rw [Q.one_mul, Q.sub_self, Q.abs_zero]; exact he⟩

theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]

theorem mul_add (a b c : R) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs (x.seq n * (y.seq n + z.seq n) - (x.seq n * y.seq n + x.seq n * z.seq n)) < eps
                      rw [Q.mul_add, Q.sub_self, Q.abs_zero]; exact he⟩

theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : a * 0 = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs (x.seq n * 0 - 0) < eps
                      rw [Q.mul_zero, Q.sub_self, Q.abs_zero]; exact he⟩

theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs ((-x.seq n) * y.seq n - -(x.seq n * y.seq n)) < eps
                      rw [Q.neg_mul, Q.sub_self, Q.abs_zero]; exact he⟩

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : R) : -(-a) = a :=
  Quotient.inductionOn a fun x => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs (-(-x.seq n) - x.seq n) < eps
                      rw [Q.neg_neg, Q.sub_self, Q.abs_zero]; exact he⟩

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun eps he =>
    ⟨0, fun n _ => by change Q.abs (-(x.seq n + y.seq n) - (-x.seq n + -y.seq n)) < eps
                      rw [Q.neg_add, Q.sub_self, Q.abs_zero]; exact he⟩

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a
theorem neg_zero : -(0 : R) = 0 := by
  have := add_neg_cancel (0 : R); rwa [zero_add] at this
theorem sub_zero (a : R) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_ne_one : (0 : R) ≠ 1 := by
  intro h
  have h1 := Quotient.exact h
  have hpos : (0 : Q) < 1 := by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega
  obtain ⟨N, hN⟩ := h1 1 hpos
  have h2 := hN N (Nat.le_refl N)
  change Q.abs ((0 : Q) - 1) < 1 at h2
  rw [Q.sub_eq_add_neg, Q.zero_add, Q.abs_neg, Q.abs_of_nonneg (Q.le_of_lt hpos)] at h2
  exact Q.lt_irrefl 1 h2

-- Homomorphism ofQ
theorem ofQ_add (a b : Q) : ofQ (a + b) = ofQ a + ofQ b :=
  Quotient.sound fun eps he => ⟨0, fun _ _ => by change Q.abs ((a + b) - (a + b)) < eps; rw [Q.sub_self, Q.abs_zero]; exact he⟩

theorem ofQ_neg (a : Q) : ofQ (-a) = -ofQ a :=
  Quotient.sound fun eps he => ⟨0, fun _ _ => by change Q.abs ((-a) - (-a)) < eps; rw [Q.sub_self, Q.abs_zero]; exact he⟩

theorem ofQ_sub (a b : Q) : ofQ (a - b) = ofQ a - ofQ b := by
  rw [Q.sub_eq_add_neg, ofQ_add, ofQ_neg]; rfl

theorem ofQ_mul (a b : Q) : ofQ (a * b) = ofQ a * ofQ b :=
  Quotient.sound fun eps he => ⟨0, fun _ _ => by change Q.abs ((a * b) - (a * b)) < eps; rw [Q.sub_self, Q.abs_zero]; exact he⟩

theorem ofQ_le_iff {a b : Q} : ofQ a ≤ ofQ b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · have hba : b < a := Q.lt_iff_not_le.mpr hab
      have hpos : 0 < a - b := by
        have := Q.add_lt_add_right hba (-b); rwa [Q.add_neg_cancel] at this
      obtain ⟨N, hN⟩ := h ((a - b) / 2) (Q.half_pos hpos)
      have h1 := hN N (Nat.le_refl N)
      change a ≤ b + (a - b) / 2 at h1
      have h2 := Q.add_le_add_right h1 (-b)
      rw [Q.add_comm b ((a - b) / 2), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
      have h3 : (a - b) / 2 < a - b := by
        have := Q.add_lt_add_right (Q.half_pos hpos) ((a - b) / 2)
        rwa [Q.zero_add, Q.add_halves] at this
      exact False.elim (Q.lt_irrefl _ (Q.lt_of_le_of_lt h2 h3))
  · intro h eps he
    refine ⟨0, fun _ _ => ?_⟩
    change a ≤ b + eps
    have := Q.add_le_add_right (Q.le_of_lt he) b
    rw [Q.zero_add, Q.add_comm] at this
    exact Q.le_trans h this

-- Order laws on R
theorem le_refl (a : R) : a ≤ a :=
  Quotient.inductionOn a fun x eps he => ⟨0, fun n _ => by
    have := Q.add_le_add_right (Q.le_of_lt he) (x.seq n)
    rwa [Q.zero_add, Q.add_comm] at this⟩

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Quotient.inductionOn₃ a b c (fun x y z h1 h2 eps he => by
    obtain ⟨N1, hN1⟩ := h1 (eps / 2) (Q.half_pos he)
    obtain ⟨N2, hN2⟩ := h2 (eps / 2) (Q.half_pos he)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have p1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have p2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have p3 := Q.le_trans p1 (Q.add_le_add_right p2 (eps / 2))
    rwa [Q.add_assoc, Q.add_halves] at p3) h1 h2

theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound fun eps he => by
    obtain ⟨N1, hN1⟩ := h1 (eps / 2) (Q.half_pos he)
    obtain ⟨N2, hN2⟩ := h2 (eps / 2) (Q.half_pos he)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have p1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have p2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hlt : eps / 2 < eps := by
      have := Q.add_lt_add_right (Q.half_pos he) (eps / 2); rwa [Q.zero_add, Q.add_halves] at this
    have hab : Q.abs (x.seq n - y.seq n) ≤ eps / 2 := by
      rw [Q.abs_le_iff]
      constructor
      · have q1 := Q.add_le_add_right p2 (-y.seq n + -(eps / 2))
        have hl : y.seq n + (-y.seq n + -(eps / 2)) = -(eps / 2) := by
          rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
        have hr : x.seq n + eps / 2 + (-y.seq n + -(eps / 2)) = x.seq n - y.seq n := by
          rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-y.seq n), ← Q.add_assoc (eps / 2),
              Q.add_neg_cancel, Q.zero_add]
        rwa [hl, hr] at q1
      · have q1 := Q.add_le_add_right p1 (-y.seq n)
        rw [Q.add_comm (y.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at q1
        exact q1
    exact Q.lt_of_le_of_lt hab hlt) h1 h2

theorem raw_ne_zero_sep {a : CRaw} (ha : ¬ rEquiv a (ofQRaw 0)) :
    ∃ c : Q, 0 < c ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → c ≤ Q.abs (a.seq n) := by
  have h1 : ∃ eps : Q, 0 < eps ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (Q.abs (a.seq n - 0) < eps) := by
    apply Classical.byContradiction
    intro h
    apply ha
    intro eps he
    apply Classical.byContradiction
    intro hN
    apply h
    refine ⟨eps, he, fun N => ?_⟩
    apply Classical.byContradiction
    intro hn
    apply hN
    refine ⟨N, fun n hle => ?_⟩
    apply Classical.byContradiction
    intro hlt
    exact hn ⟨n, hle, hlt⟩
  obtain ⟨eps, he, hbig⟩ := h1
  obtain ⟨N0, hN0⟩ := a.cauchy (eps / 2) (Q.half_pos he)
  obtain ⟨n0, hn0_ge, hn0_big⟩ := hbig N0
  rw [Q.sub_zero] at hn0_big
  have hge : eps ≤ Q.abs (a.seq n0) :=
    Classical.byContradiction (fun hnot => hn0_big (Q.lt_iff_not_le.mpr hnot))
  refine ⟨eps / 2, Q.half_pos he, N0, fun n hn => ?_⟩
  have hdiff := Q.le_of_lt (hN0 n0 n hn0_ge hn)
  have htri : Q.abs (a.seq n0) ≤ Q.abs (a.seq n0 - a.seq n) + Q.abs (a.seq n) := by
    have := Q.abs_sub_le (a.seq n0) (a.seq n) 0
    rwa [Q.sub_zero, Q.sub_zero] at this
  have hsum := Q.le_trans hge (Q.le_trans htri (Q.add_le_add_right hdiff (Q.abs (a.seq n))))
  have hfin := Q.add_le_add_right hsum (-(eps / 2))
  have hl : eps + -(eps / 2) = eps / 2 := by
    calc eps + -(eps / 2) = (eps / 2 + eps / 2) + -(eps / 2) := by rw [Q.add_halves]
      _ = eps / 2 + (eps / 2 + -(eps / 2)) := Q.add_assoc _ _ _
      _ = eps / 2 := by rw [Q.add_neg_cancel, Q.add_zero]
  have hr : eps / 2 + Q.abs (a.seq n) + -(eps / 2) = Q.abs (a.seq n) := by
    rw [Q.add_comm (eps / 2), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
  rwa [hl, hr] at hfin

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  by_cases h : leRaw x y
  · exact Or.inl h
  · right
    have hnot : ∃ eps : Q, 0 < eps ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (x.seq n ≤ y.seq n + eps) := by
      apply Classical.byContradiction
      intro hno
      apply h
      intro eps he
      apply Classical.byContradiction
      intro hN
      apply hno
      refine ⟨eps, he, fun N => ?_⟩
      apply Classical.byContradiction
      intro hn
      apply hN
      refine ⟨N, fun n hle => ?_⟩
      apply Classical.byContradiction
      intro hle'
      exact hn ⟨n, hle, hle'⟩
    obtain ⟨eps, he, hbig⟩ := hnot
    intro delta hd
    have he4 := Q.half_pos (Q.half_pos he)
    obtain ⟨Nx, hNx⟩ := x.cauchy (eps / 2 / 2) he4
    obtain ⟨Ny, hNy⟩ := y.cauchy (eps / 2 / 2) he4
    obtain ⟨n0, hn0, hn0_big⟩ := hbig (max Nx Ny)
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    have hyn0 : y.seq n0 + eps < x.seq n0 := Q.lt_iff_not_le.mpr hn0_big
    have dx := (Q.abs_le_iff.mp (Q.le_of_lt (hNx n0 n (Nat.le_trans (Nat.le_max_left _ _) hn0) (Nat.le_trans (Nat.le_max_left _ _) hn)))).2
    have dy := (Q.abs_le_iff.mp (Q.le_of_lt (hNy n n0 (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hn0)))).2
    -- y n ≤ y n0 + eps/4, x n0 ≤ x n + eps/4, y n0 + eps ≤ x n0 => y n ≤ x n ≤ x n + delta
    have p1 : y.seq n ≤ y.seq n0 + eps / 2 / 2 := by
      have := Q.add_le_add_right dy (y.seq n0)
      rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at this
    have p2 : x.seq n0 ≤ x.seq n + eps / 2 / 2 := by
      have := Q.add_le_add_right dx (x.seq n)
      rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm] at this
    have p3 : y.seq n + eps / 2 ≤ x.seq n := by
      have q1 := Q.add_le_add_right p1 (eps / 2 + eps / 2 / 2)
      have q2 : y.seq n0 + eps / 2 / 2 + (eps / 2 + eps / 2 / 2) = y.seq n0 + eps := by
        rw [Q.add_assoc, Q.add_comm (eps / 2), ← Q.add_assoc (eps / 2 / 2), Q.add_halves, Q.add_halves]
      rw [q2] at q1
      have q3 := Q.le_trans q1 (Q.le_trans (Q.le_of_lt hyn0) p2)
      have q4 := Q.add_le_add_right q3 (-(eps / 2 / 2))
      have hl : y.seq n + (eps / 2 + eps / 2 / 2) + -(eps / 2 / 2) = y.seq n + eps / 2 := by
        rw [← Q.add_assoc, Q.add_assoc (y.seq n + eps / 2), Q.add_neg_cancel, Q.add_zero]
      have hr : x.seq n + eps / 2 / 2 + -(eps / 2 / 2) = x.seq n := by
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rwa [hl, hr] at q4
    have p4 : y.seq n ≤ x.seq n := by
      have := Q.add_le_add_right (Q.le_of_lt (Q.half_pos he)) (y.seq n)
      rw [Q.zero_add, Q.add_comm] at this
      exact Q.le_trans this p3
    have p5 := Q.add_le_add_right (Q.le_of_lt hd) (x.seq n)
    rw [Q.zero_add, Q.add_comm] at p5
    exact Q.le_trans p4 p5

theorem lt_iff_not_le {a b : R} : a < b ↔ ¬ (b ≤ a) := by
  constructor
  · intro ⟨hab, hne⟩ hba; exact hne (le_antisymm hab hba)
  · intro h
    cases le_total a b with
    | inl hab => exact ⟨hab, fun heq => h (heq ▸ le_refl a)⟩
    | inr hba => exact False.elim (h hba)

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := h.1

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_not_le] at h2 ⊢; intro hca; exact h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_not_le] at h1 ⊢; intro hca; exact h1 (le_trans h2 hca)

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem lt_irrefl (a : R) : ¬ (a < a) := by
  rw [lt_iff_not_le]; intro h; exact h (le_refl a)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c :=
  Quotient.inductionOn₃ a b c (fun x y z h eps he => by
    obtain ⟨N, hN⟩ := h eps he
    refine ⟨N, fun n hn => ?_⟩
    change x.seq n + z.seq n ≤ y.seq n + z.seq n + eps
    have := Q.add_le_add_right (hN n hn) (z.seq n)
    rwa [Q.add_assoc, Q.add_comm eps (z.seq n), ← Q.add_assoc] at this) h

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (by rw [add_comm b c, add_comm b d]; exact add_le_add_right h2 b)

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [lt_iff_not_le] at h ⊢
  intro hle
  have h1 := add_le_add_right hle (-c)
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h1
  exact h h1

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h (-a + -b)
  have hl : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have hr : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rwa [hl, hr] at h1

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Quotient.inductionOn₂ a b (fun x y ha hb eps he => by
    obtain ⟨Bx, hBx, hBx_le⟩ := seq_bounded x
    obtain ⟨By, hBy, hBy_le⟩ := seq_bounded y
    have he1 : 0 < (eps / 2) / (Bx + By + 1) := by
      have h1 : (0 : Q) < 1 := by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega
      have hpos : 0 < Bx + By + 1 := Q.add_lt_add (Q.add_lt_add hBx hBy) h1 |> fun h => by rwa [Q.zero_add, Q.zero_add] at h
      exact Q.div_pos (Q.half_pos he) hpos
    obtain ⟨N1, hN1⟩ := ha ((eps / 2) / (Bx + By + 1)) he1
    obtain ⟨N2, hN2⟩ := hb ((eps / 2) / (Bx + By + 1)) he1
    -- Even simpler: if x n ≥ -δ and y n ≥ -δ, then x n * y n ≥ -(Bx + By) * δ - δ^2!
    -- Wait: let δ = min (eps/2 / (Bx + By + 1)) (1), even cleaner: just bound x n ≥ -δ and y n ≥ -δ
    -- Wait: (x n + δ) ≥ 0 and (y n + δ) ≥ 0 => (x n + δ)(y n + δ) ≥ 0 => x n * y n ≥ -δ(x n + y n + δ) ≥ -δ(Bx + By + δ)
    -- If δ ≤ 1 and δ ≤ eps / (Bx + By + 1), then δ(Bx + By + δ) ≤ δ(Bx + By + 1) ≤ eps!
    have h1 : (0 : Q) < 1 := by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega
    have hDpos : 0 < Bx + By + 1 := by
      have := Q.add_lt_add (Q.add_lt_add hBx hBy) h1; rwa [Q.zero_add, Q.zero_add] at this
    have hDne : Bx + By + 1 ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ hDpos)
    have ⟨delta, hd_pos, hd_le1, hd_le_div⟩ : ∃ delta : Q, 0 < delta ∧ delta ≤ 1 ∧ delta ≤ eps / (Bx + By + 1) := by
      cases Q.le_total (eps / (Bx + By + 1)) 1 with
      | inl hle => exact ⟨eps / (Bx + By + 1), Q.div_pos he hDpos, hle, Q.le_refl _⟩
      | inr hge => exact ⟨1, h1, Q.le_refl 1, hge⟩
    obtain ⟨M1, hM1⟩ := ha delta hd_pos
    obtain ⟨M2, hM2⟩ := hb delta hd_pos
    refine ⟨max M1 M2, fun n hn => ?_⟩
    have hx := hM1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hy := hM2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    change (0 : Q) ≤ x.seq n + delta at hx
    change (0 : Q) ≤ y.seq n + delta at hy
    change (0 : Q) ≤ x.seq n * y.seq n + eps
    have hprod : 0 ≤ (x.seq n + delta) * (y.seq n + delta) := Q.mul_nonneg hx hy
    have hbound : delta * (x.seq n + y.seq n + delta) ≤ eps := by
      have hxle : x.seq n ≤ Bx := Q.le_trans (Q.abs_le_iff.mp (Q.le_refl _)).2 (hBx_le n)
      have hyle : y.seq n ≤ By := Q.le_trans (Q.abs_le_iff.mp (Q.le_refl _)).2 (hBy_le n)
      have hsum : x.seq n + y.seq n + delta ≤ Bx + By + 1 :=
        Q.add_le_add (Q.add_le_add hxle hyle) hd_le1
      have hmul := Q.mul_le_mul_of_nonneg_left hsum (Q.le_of_lt hd_pos)
      have hmul2 := Q.mul_le_mul_of_nonneg_right hd_le_div (Q.le_of_lt hDpos)
      rw [Q.mul_div_cancel hDne] at hmul2
      exact Q.le_trans hmul hmul2
    have hexp : (x.seq n + delta) * (y.seq n + delta) = x.seq n * y.seq n + delta * (x.seq n + y.seq n + delta) := by
      rw [Q.add_mul, Q.mul_add, Q.mul_add, Q.mul_add, Q.mul_add, Q.mul_comm (x.seq n) delta,
          Q.add_assoc, Q.add_assoc]
    rw [hexp] at hprod
    exact Q.le_trans hprod (by
      have := Q.add_le_add_right hbound (x.seq n * y.seq n)
      rwa [Q.add_comm _ (x.seq n * y.seq n), Q.add_comm eps (x.seq n * y.seq n)] at this)) ha hb

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by
    have := add_le_add_right h (-a); rwa [add_neg_cancel] at this
  have h2 : 0 ≤ c * (b - a) := mul_nonneg hc h1
  have h3 := add_le_add_right h2 (c * a)
  rw [zero_add, sub_eq_add_neg, mul_add, mul_neg, add_assoc, neg_add_cancel, add_zero] at h3
  exact h3

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

-- Inverse on R (via Classical.choice on raw_ne_zero_sep)
noncomputable def out (a : R) : CRaw := Classical.choose (Quotient.exists_rep a)
theorem out_eq (a : R) : mkRaw (out a) = a := Classical.choose_spec (Quotient.exists_rep a)

theorem q_inv_le_of_le {a b : Q} (ha : 0 < a) (hab : a ≤ b) : Q.inv b ≤ Q.inv a := by
  have hb : 0 < b := Q.lt_of_lt_of_le ha hab
  have hane : a ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ ha)
  have hbne : b ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ hb)
  have h1 := Q.mul_le_mul_of_nonneg_right hab (Q.le_of_lt (Q.inv_pos hb))
  rw [Q.mul_inv_cancel b hbne] at h1
  have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.le_of_lt (Q.inv_pos ha))
  rw [← Q.mul_assoc, Q.mul_comm (Q.inv a) a, Q.mul_inv_cancel a hane, Q.one_mul, Q.mul_one] at h2
  exact h2

noncomputable def inv (a : R) : R :=
  letI := Classical.propDecidable
  if h : a = 0 then 0
  else
    let x : CRaw := out a
    have hx : ¬ rEquiv x (ofQRaw 0) := fun heq => h (by rw [← out_eq a]; exact Quotient.sound heq)
    let c : Q := Classical.choose (raw_ne_zero_sep hx)
    have hc_spec := Classical.choose_spec (raw_ne_zero_sep hx)
    let N0 : Nat := Classical.choose hc_spec.2
    have hN0_spec := Classical.choose_spec hc_spec.2
    mkRaw ⟨fun n => if n < N0 then 0 else Q.inv (x.seq n), fun eps he => by
      have hc_pos : 0 < c := hc_spec.1
      have hc2_pos : 0 < c * c := Q.mul_pos hc_pos hc_pos
      obtain ⟨N1, hN1⟩ := x.cauchy (eps * (c * c)) (Q.mul_pos he hc2_pos)
      refine ⟨max N0 N1, fun m n hm hn => ?_⟩
      have hm0 : ¬ (m < N0) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) hm)
      have hn0 : ¬ (n < N0) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_max_left _ _) hn)
      simp only [hm0, hn0, ite_false]
      have hcm : c ≤ Q.abs (x.seq m) := hN0_spec m (Nat.le_trans (Nat.le_max_left _ _) hm)
      have hcn : c ≤ Q.abs (x.seq n) := hN0_spec n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hxm_ne : x.seq m ≠ 0 := fun h0 => by
        rw [h0, Q.abs_zero] at hcm; exact Q.lt_irrefl 0 (Q.lt_of_lt_of_le hc_pos hcm)
      have hxn_ne : x.seq n ≠ 0 := fun h0 => by
        rw [h0, Q.abs_zero] at hcn; exact Q.lt_irrefl 0 (Q.lt_of_lt_of_le hc_pos hcn)
      have hdiff : Q.inv (x.seq m) - Q.inv (x.seq n) = (x.seq n - x.seq m) * (Q.inv (x.seq m) * Q.inv (x.seq n)) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_mul, Q.neg_mul,
            Q.mul_comm (Q.inv (x.seq m)), ← Q.mul_assoc (x.seq n), Q.mul_inv_cancel _ hxn_ne, Q.one_mul,
            Q.mul_comm (Q.inv (x.seq n)), ← Q.mul_assoc (x.seq m), Q.mul_inv_cancel _ hxm_ne, Q.one_mul]
      rw [hdiff, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
      have hlt := hN1 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hinv_m : Q.abs (Q.inv (x.seq m)) ≤ Q.inv c := by rw [← Q.inv_abs]; exact q_inv_le_of_le hc_pos hcm
      have hinv_n : Q.abs (Q.inv (x.seq n)) ≤ Q.inv c := by rw [← Q.inv_abs]; exact q_inv_le_of_le hc_pos hcn
      have hprod_inv : Q.abs (Q.inv (x.seq m)) * Q.abs (Q.inv (x.seq n)) ≤ Q.inv c * Q.inv c :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right hinv_m (Q.abs_nonneg _))
                   (Q.mul_le_mul_of_nonneg_left hinv_n (Q.le_of_lt (Q.inv_pos hc_pos)))
      have hp1 := Q.mul_le_mul_of_nonneg_left hprod_inv (Q.abs_nonneg (x.seq m - x.seq n))
      have hp2 := Q.mul_lt_mul_of_pos_right hlt (Q.mul_pos (Q.inv_pos hc_pos) (Q.inv_pos hc_pos))
      have hcancel : eps * (c * c) * (Q.inv c * Q.inv c) = eps := by
        have hcne : c ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ hc_pos)
        rw [Q.mul_assoc, Q.mul_assoc, ← Q.mul_assoc c (Q.inv c), Q.mul_inv_cancel c hcne, Q.one_mul,
            ← Q.mul_assoc, Q.mul_assoc eps c, Q.mul_inv_cancel c hcne, Q.mul_one]
      rw [hcancel] at hp2
      exact Q.lt_of_le_of_lt hp1 hp2⟩

noncomputable def div (a b : R) : R := a * inv b
noncomputable instance : Div R := ⟨div⟩

theorem mul_inv_cancel (a : R) (ha : a ≠ 0) : a * inv a = 1 := by
  unfold inv
  simp only [ha, dite_false]
  conv => lhs; arg 1; rw [← out_eq a]
  apply Quotient.sound
  intro eps he
  have hx : ¬ rEquiv (out a) (ofQRaw 0) := fun heq => ha (by rw [← out_eq a]; exact Quotient.sound heq)
  have hc_spec := Classical.choose_spec (raw_ne_zero_sep hx)
  have hN0_spec := Classical.choose_spec hc_spec.2
  refine ⟨Classical.choose hc_spec.2, fun n hn => ?_⟩
  have hge : ¬ (n < Classical.choose hc_spec.2) := Nat.not_lt.mpr hn
  dsimp only [mulRaw, ofQRaw]
  simp only [hge, ite_false]
  have hcm := hN0_spec n hn
  have hne : (out a).seq n ≠ 0 := fun h0 => by
    rw [h0, Q.abs_zero] at hcm; exact Q.lt_irrefl 0 (Q.lt_of_lt_of_le hc_spec.1 hcm)
  rw [Q.mul_inv_cancel _ hne]
  change Q.abs ((1 : Q) - 1) < eps
  rw [Q.sub_self, Q.abs_zero]
  exact he

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg (le_of_lt ha) (le_of_lt hb), fun h0 => ?_⟩
  have ha0 : a ≠ 0 := fun h => lt_irrefl 0 (h ▸ ha)
  have hb0 : b ≠ 0 := fun h => lt_irrefl 0 (h ▸ hb)
  have h1 : inv a * (a * b) = 0 := by rw [← h0, mul_zero]
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel a ha0, one_mul] at h1
  exact hb0 h1

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < b - a := by
    have := add_lt_add_right h (-a); rwa [add_neg_cancel] at this
  have h2 : 0 < c * (b - a) := mul_pos hc h1
  have h3 := add_lt_add_right h2 (c * a)
  rw [zero_add, sub_eq_add_neg, mul_add, mul_neg, add_assoc, neg_add_cancel, add_zero] at h3
  exact h3

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  have hne : a ≠ 0 := fun h => lt_irrefl 0 (h ▸ ha)
  rw [lt_iff_not_le]
  intro hle
  have h1 : 0 ≤ -inv a := by
    have := neg_le_neg hle; rwa [neg_zero] at this
  have h2 : 0 ≤ a * (-inv a) := mul_nonneg (le_of_lt ha) h1
  rw [mul_neg, mul_inv_cancel a hne] at h2
  have h3 : (1 : R) ≤ 0 := by
    have := neg_le_neg h2; rwa [neg_neg, neg_zero] at this
  have h01 : (0 : R) < 1 := by
    refine ⟨ofQ_le_iff.mpr (Q.le_of_lt (by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega)), zero_ne_one⟩
  exact lt_irrefl 0 (lt_of_lt_of_le h01 h3)

theorem mul_div_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  change a * inv b * b = a
  rw [mul_assoc, mul_comm (inv b) b, mul_inv_cancel b hb, mul_one]

theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm, mul_div_cancel hb]

theorem mul_eq_zero {a b : R} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : inv a * (a * b) = 0 := by rw [h, mul_zero]
    rwa [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel a ha, one_mul] at h1

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  cases le_total 0 a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -a := by have := neg_le_neg h; rwa [neg_zero] at this
    have h2 : 0 ≤ (-a) * (-a) := mul_nonneg h1 h1
    rwa [neg_mul, mul_neg, neg_neg] at h2

noncomputable def abs (a : R) : R :=
  letI := Classical.propDecidable
  if 0 ≤ a then a else -a

theorem abs_nonneg (a : R) : 0 ≤ abs a := by
  unfold abs; split
  · assumption
  · rename_i h
    have hlt : a < 0 := lt_iff_not_le.mpr h
    have := neg_le_neg (le_of_lt hlt)
    rwa [neg_zero] at this

theorem abs_of_nonneg {a : R} (h : 0 ≤ a) : abs a = a := by
  unfold abs; simp only [h, ite_true]

theorem abs_of_nonpos {a : R} (h : a ≤ 0) : abs a = -a := by
  unfold abs; split
  · rename_i hp
    have h0 : a = 0 := le_antisymm h hp
    rw [h0, neg_zero]
  · rfl

theorem abs_le_iff {a b : R} : abs a ≤ b ↔ (-b ≤ a ∧ a ≤ b) := by
  unfold abs; split
  · rename_i h
    constructor
    · intro hle
      have hnb : -b ≤ 0 := by have := neg_le_neg (le_trans h hle); rwa [neg_zero] at this
      exact ⟨le_trans hnb h, hle⟩
    · intro ⟨_, hle⟩; exact hle
  · rename_i h
    have hlt : a < 0 := lt_iff_not_le.mpr h
    constructor
    · intro hle
      have h1 : -b ≤ a := by have := neg_le_neg hle; rwa [neg_neg] at this
      have hb0 : 0 ≤ b := le_trans (by have := neg_le_neg (le_of_lt hlt); rwa [neg_zero] at this) hle
      exact ⟨h1, le_trans (le_of_lt hlt) hb0⟩
    · intro ⟨h1, _⟩; have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_neg (a : R) : abs (-a) = abs a := by
  cases le_total 0 a with
  | inl h =>
    have h1 : -a ≤ 0 := by have := neg_le_neg h; rwa [neg_zero] at this
    rw [abs_of_nonneg h, abs_of_nonpos h1, neg_neg]
  | inr h =>
    have h1 : 0 ≤ -a := by have := neg_le_neg h; rwa [neg_zero] at this
    rw [abs_of_nonpos h, abs_of_nonneg h1]

theorem abs_add_le (a b : R) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  have ha := abs_le_iff.mp (le_refl (abs a))
  have hb := abs_le_iff.mp (le_refl (abs b))
  exact ⟨by rw [neg_add]; exact add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem abs_mul (a b : R) : abs (a * b) = abs a * abs b := by
  cases le_total 0 a with
  | inl ha =>
    cases le_total 0 b with
    | inl hb => rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
    | inr hb =>
      have hnb : 0 ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
      have hab : a * b ≤ 0 := by
        have := neg_le_neg (mul_nonneg ha hnb); rwa [mul_neg, neg_neg, neg_zero] at this
      rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos hab, mul_neg]
  | inr ha =>
    have hna : 0 ≤ -a := by have := neg_le_neg ha; rwa [neg_zero] at this
    cases le_total 0 b with
    | inl hb =>
      have hab : a * b ≤ 0 := by
        have := neg_le_neg (mul_nonneg hna hb); rwa [neg_mul, neg_neg, neg_zero] at this
      rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos hab, neg_mul]
    | inr hb =>
      have hnb : 0 ≤ -b := by have := neg_le_neg hb; rwa [neg_zero] at this
      have hab : 0 ≤ a * b := by
        have := mul_nonneg hna hnb; rwa [neg_mul, mul_neg, neg_neg] at this
      rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg hab, neg_mul, mul_neg, neg_neg]

theorem abs_sq (a : R) : abs a * abs a = a * a := by
  rw [← abs_mul, abs_of_nonneg (sq_nonneg a)]

theorem archimedean_q (a : R) : ∃ q : Q, a ≤ ofQ q :=
  Quotient.inductionOn a fun x => by
    obtain ⟨B, _, hB⟩ := seq_bounded x
    refine ⟨B, fun eps he => ⟨0, fun n _ => ?_⟩⟩
    have hx : x.seq n ≤ B := Q.le_trans (Q.abs_le_iff.mp (Q.le_refl _)).2 (hB n)
    have h1 := Q.add_le_add_right (Q.le_of_lt he) B
    rw [Q.zero_add, Q.add_comm] at h1
    exact Q.le_trans hx h1

theorem archimedean_nat (a : R) : ∃ N : Nat, a ≤ ofNat N := by
  obtain ⟨q, hq⟩ := archimedean_q a
  obtain ⟨N, hN⟩ := Q.archimedean q
  exact ⟨N, le_trans hq (ofQ_le_iff.mpr hN)⟩

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem q_two_pow_bound (a : Q) (ha : 0 ≤ a) (eps : Q) (he : 0 < eps) :
    ∃ N : Nat, a / Q.ofNat (2 ^ N) < eps := by
  have hq : 0 < a / eps + 1 := by
    have h0 : 0 ≤ a / eps := Q.mul_nonneg ha (Q.le_of_lt (Q.inv_pos he))
    have h1 : (0 : Q) < 1 := by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega
    have := Q.add_lt_add_right h1 (a / eps); rw [Q.zero_add, Q.add_comm] at this
    exact Q.lt_of_le_of_lt h0 this
  obtain ⟨N, hN⟩ := Q.archimedean (a / eps + 1)
  have hpow : N < 2 ^ N := nat_lt_two_pow N
  have hlt1 : a / eps < Q.ofNat (2 ^ N) := by
    have h1 : (0 : Q) < 1 := by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega
    have hlt_add : a / eps < a / eps + 1 := by
      have := Q.add_lt_add_right h1 (a / eps); rwa [Q.zero_add, Q.add_comm] at this
    have hle_pow : Q.ofNat N ≤ Q.ofNat (2 ^ N) := by
      change Q.mkRaw ⟨Int.ofNat N, 1, by omega⟩ ≤ Q.mkRaw ⟨Int.ofNat (2 ^ N), 1, by omega⟩
      rw [Q.q_le_iff]; dsimp
      rw [Int.mul_one, Int.mul_one]
      exact Int.ofNat_le.mpr (Nat.le_of_lt hpow)
    exact Q.lt_of_lt_of_le (Q.lt_of_lt_of_le hlt_add hN) hle_pow
  refine ⟨N, ?_⟩
  have h2pos : (0 : Q) < Q.ofNat (2 ^ N) := by
    change Q.mkRaw ⟨Int.ofNat 0, 1, by omega⟩ < Q.mkRaw ⟨Int.ofNat (2 ^ N), 1, by omega⟩
    rw [Q.q_lt_iff]; dsimp
    rw [Int.mul_one]
    exact Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one Nat.one_le_two_pow)
  have h2ne : Q.ofNat (2 ^ N) ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ h2pos)
  have hene : eps ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ he)
  have hm := Q.mul_lt_mul_of_pos_right hlt1 he
  rw [Q.mul_div_cancel hene] at hm
  have hm2 := Q.mul_lt_mul_of_pos_right hm (Q.inv_pos h2pos)
  change a / Q.ofNat (2 ^ N) < Q.ofNat (2 ^ N) * eps * Q.inv (Q.ofNat (2 ^ N)) at hm2
  rw [Q.mul_comm (Q.ofNat (2 ^ N)) eps, Q.mul_assoc, Q.mul_inv_cancel _ h2ne, Q.mul_one] at hm2
  exact hm2

-- Dedekind Completeness of R via dyadic bisection!
noncomputable def bisectStep (S : R → Prop) (p : Q × Q) : Q × Q :=
  letI := Classical.propDecidable
  let m := (p.1 + p.2) / 2
  if ∃ x : R, S x ∧ ofQ m ≤ x then (m, p.2) else (p.1, m)

noncomputable def bisectSeq (S : R → Prop) (l u : Q) : Nat → Q × Q
  | 0 => (l, u)
  | n + 1 => bisectStep S (bisectSeq S l u n)

theorem ofQ_lt_iff {a b : Q} : ofQ a < ofQ b ↔ a < b := by
  rw [lt_iff_not_le, Q.lt_iff_not_le, ofQ_le_iff]

theorem exists_pos_q_lt {d : R} (hd : 0 < d) : ∃ q : Q, 0 < q ∧ ofQ q < d := by
  obtain ⟨B, hB⟩ := archimedean_q (inv d)
  have h01 : (0 : Q) < 1 := by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega
  have hBnn : (0 : Q) ≤ B := ofQ_le_iff.mp (le_trans (le_of_lt (inv_pos hd)) hB)
  have hB1 : 0 < B + 1 := by
    have := Q.add_lt_add_right h01 B; rw [Q.zero_add, Q.add_comm] at this
    exact Q.lt_of_le_of_lt hBnn this
  have hlt1 : inv d < ofQ (B + 1) := by
    have : B < B + 1 := by
      have := Q.add_lt_add_right h01 B; rwa [Q.zero_add, Q.add_comm] at this
    exact lt_of_le_of_lt hB (ofQ_lt_iff.mpr this)
  refine ⟨Q.inv (B + 1), Q.inv_pos hB1, ?_⟩
  have hne : B + 1 ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ hB1)
  have hdne : d ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ hd)
  have hm1 := mul_lt_mul_of_pos_right hlt1 hd
  rw [mul_comm (inv d) d, mul_inv_cancel d hdne] at hm1
  have hm2 := mul_lt_mul_of_pos_left hm1 (ofQ_lt_iff.mpr (Q.inv_pos hB1))
  rw [mul_one, ← mul_assoc, ← ofQ_mul, Q.mul_comm (Q.inv (B + 1)), Q.mul_inv_cancel _ hne] at hm2
  change ofQ (Q.inv (B + 1)) < 1 * d at hm2
  rwa [one_mul] at hm2

theorem exists_isLUB (S : R → Prop) (hne : ∃ x, S x) (hub : ∃ u, ∀ x, S x → x ≤ u) :
    ∃ s : R, (∀ x, S x → x ≤ s) ∧ (∀ y, y < s → ∃ x, S x ∧ y < x) := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨u0, hu0⟩ := hub
  obtain ⟨ql, hql⟩ := archimedean_q (-x0)
  obtain ⟨qu, hqu⟩ := archimedean_q u0
  let l : Q := -ql
  let u : Q := qu
  have hl_le : ofQ l ≤ x0 := by
    have := neg_le_neg hql; rwa [neg_neg, ← ofQ_neg] at this
  have hu_ge : ∀ x, S x → x ≤ ofQ u := fun x hx => le_trans (hu0 x hx) hqu
  have hlu : l ≤ u := ofQ_le_iff.mp (le_trans hl_le (hu_ge x0 hx0))
  -- Inductive invariants of bisectSeq
  have hinv : ∀ n : Nat,
      let p := bisectSeq S l u n
      p.1 ≤ p.2 ∧
      p.2 - p.1 = (u - l) / Q.ofNat (2 ^ n) ∧
      (∃ x, S x ∧ ofQ p.1 ≤ x) ∧
      (∀ x, S x → x ≤ ofQ p.2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hlu, ?_, ⟨x0, hx0, hl_le⟩, hu_ge⟩
      change u - l = (u - l) * Q.inv 1
      have h1 : Q.inv (1 : Q) = 1 := by
        have := Q.mul_inv_cancel 1 Q.zero_ne_one.symm; rwa [Q.one_mul] at this
      rw [h1, Q.mul_one]
    | succ k ih =>
      obtain ⟨hle, hlen, hex, hall⟩ := ih
      change let p := bisectStep S (bisectSeq S l u k); _
      unfold bisectStep
      let a := (bisectSeq S l u k).1
      let b := (bisectSeq S l u k).2
      let m := (a + b) / 2
      have ham : a ≤ m := by
        have h1 := Q.add_le_add_right hle a; rw [Q.add_comm b a] at h1
        have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt (Q.inv_pos Q.two_pos))
        change (a + a) / 2 ≤ m at h2
        have haa : (a + a) / 2 = a := by
          change (a + a) * Q.inv 2 = a; rw [Q.add_mul]; exact Q.add_halves a
        rwa [haa] at h2
      have hmb : m ≤ b := by
        have h1 := Q.add_le_add_right hle b
        have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt (Q.inv_pos Q.two_pos))
        change m ≤ (b + b) / 2 at h2
        have hbb : (b + b) / 2 = b := by
          change (b + b) * Q.inv 2 = b; rw [Q.add_mul]; exact Q.add_halves b
        rwa [hbb] at h2
      have hhalf_len : (b - a) / 2 = (u - l) / Q.ofNat (2 ^ (k + 1)) := by
        rw [hlen]
        change (u - l) * Q.inv (Q.ofNat (2 ^ k)) * Q.inv 2 = (u - l) * Q.inv (Q.ofNat (2 ^ (k + 1)))
        rw [Q.mul_assoc]
        congr 1
        have h2pow : Q.ofNat (2 ^ (k + 1)) = Q.ofNat (2 ^ k) * 2 :=
          Quotient.sound (by change ((2 ^ (k + 1) : Nat) : Int) * (1 * 1) = (((2 ^ k : Nat) : Int) * 2) * 1
                             have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
                             rw [this]; grind)
        have hne1 : Q.ofNat (2 ^ k) ≠ 0 := by
          intro h0
          have : (0 : Q) < Q.ofNat (2 ^ k) := by
            change Q.mkRaw ⟨Int.ofNat 0, 1, by omega⟩ < Q.mkRaw ⟨Int.ofNat (2 ^ k), 1, by omega⟩
            rw [Q.q_lt_iff]; dsimp
            rw [Int.mul_one]
            exact Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one Nat.one_le_two_pow)
          exact Q.lt_irrefl 0 (h0 ▸ this)
        have hne2 : (2 : Q) ≠ 0 := fun h0 => Q.lt_irrefl 0 (h0 ▸ Q.two_pos)
        have hmul : (Q.ofNat (2 ^ k) * 2) * (Q.inv (Q.ofNat (2 ^ k)) * Q.inv 2) = 1 := by
          rw [Q.mul_assoc, Q.mul_comm 2, Q.mul_assoc, ← Q.mul_assoc (Q.ofNat (2 ^ k)),
              Q.mul_inv_cancel _ hne1, Q.one_mul, Q.mul_comm (Q.inv 2) 2, Q.mul_inv_cancel 2 hne2]
        have hne12 : Q.ofNat (2 ^ (k + 1)) ≠ 0 := by
          rw [h2pow]; intro h0
          have := congrArg (fun t => t * (Q.inv (Q.ofNat (2 ^ k)) * Q.inv 2)) h0
          rw [hmul, Q.zero_mul] at this; exact Q.zero_ne_one this.symm
        calc Q.inv (Q.ofNat (2 ^ k)) * Q.inv 2
            = 1 * (Q.inv (Q.ofNat (2 ^ k)) * Q.inv 2) := (Q.one_mul _).symm
          _ = (Q.inv (Q.ofNat (2 ^ (k + 1))) * Q.ofNat (2 ^ (k + 1))) * (Q.inv (Q.ofNat (2 ^ k)) * Q.inv 2) := by
              rw [Q.mul_comm (Q.inv (Q.ofNat (2 ^ (k + 1)))) (Q.ofNat (2 ^ (k + 1))), Q.mul_inv_cancel _ hne12]
          _ = Q.inv (Q.ofNat (2 ^ (k + 1))) * ((Q.ofNat (2 ^ k) * 2) * (Q.inv (Q.ofNat (2 ^ k)) * Q.inv 2)) := by
              rw [h2pow, Q.mul_assoc]
          _ = Q.inv (Q.ofNat (2 ^ (k + 1))) := by rw [hmul, Q.mul_one]
      have hbm : b - m = (b - a) / 2 := by
        change b + -((a + b) * Q.inv 2) = (b + -a) * Q.inv 2
        have hb : b = b * Q.inv 2 + b * Q.inv 2 := (Q.add_halves b).symm
        conv => lhs; arg 1; rw [hb]
        rw [Q.add_mul, Q.neg_add, Q.add_mul, Q.neg_mul, Q.add_assoc, Q.add_comm (-(a * Q.inv 2)),
            ← Q.add_assoc (b * Q.inv 2) (-(b * Q.inv 2)), Q.add_neg_cancel, Q.zero_add]
      have hma : m - a = (b - a) / 2 := by
        change (a + b) * Q.inv 2 + -a = (b + -a) * Q.inv 2
        have ha : a = a * Q.inv 2 + a * Q.inv 2 := (Q.add_halves a).symm
        conv => lhs; arg 2; rw [ha]
        rw [Q.add_mul, Q.neg_add, Q.add_mul, Q.neg_mul, Q.add_comm (a * Q.inv 2) (b * Q.inv 2),
            Q.add_assoc, Q.add_comm (-(a * Q.inv 2)), ← Q.add_assoc (a * Q.inv 2),
            Q.add_neg_cancel, Q.zero_add]
      change (bisectStep S (bisectSeq S l u k)).1 ≤ (bisectStep S (bisectSeq S l u k)).2 ∧
             (bisectStep S (bisectSeq S l u k)).2 - (bisectStep S (bisectSeq S l u k)).1 = (u - l) / Q.ofNat (2 ^ (k + 1)) ∧
             (∃ x, S x ∧ ofQ (bisectStep S (bisectSeq S l u k)).1 ≤ x) ∧
             (∀ x, S x → x ≤ ofQ (bisectStep S (bisectSeq S l u k)).2)
      unfold bisectStep
      dsimp only
      split
      · rename_i hyes
        exact ⟨hmb, by rw [hbm, hhalf_len], hyes, hall⟩
      · rename_i hno
        refine ⟨ham, by rw [hma, hhalf_len], hex, fun x hx => ?_⟩
        cases le_total x (ofQ m) with
        | inl h => exact h
        | inr h => exact False.elim (hno ⟨x, hx, h⟩)
  -- Monotonicity of left endpoints and right endpoints
  have hmono_l : ∀ m n : Nat, m ≤ n → (bisectSeq S l u m).1 ≤ (bisectSeq S l u n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Q.le_refl _
    | step _ ih =>
      rename_i k _
      apply Q.le_trans ih
      change (bisectSeq S l u k).1 ≤ (bisectStep S (bisectSeq S l u k)).1
      unfold bisectStep; dsimp only; split
      · have hle := (hinv k).1
        have h1 := Q.add_le_add_right hle (bisectSeq S l u k).1; rw [Q.add_comm (bisectSeq S l u k).2] at h1
        have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt (Q.inv_pos Q.two_pos))
        have haa : ((bisectSeq S l u k).1 + (bisectSeq S l u k).1) * Q.inv 2 = (bisectSeq S l u k).1 := by
          rw [Q.add_mul]; exact Q.add_halves _
        rwa [haa] at h2
      · exact Q.le_refl _
  have hmono_r : ∀ m n : Nat, m ≤ n → (bisectSeq S l u n).2 ≤ (bisectSeq S l u m).2 := by
    intro m n hmn
    induction hmn with
    | refl => exact Q.le_refl _
    | step _ ih =>
      rename_i k _
      apply Q.le_trans _ ih
      change (bisectStep S (bisectSeq S l u k)).2 ≤ (bisectSeq S l u k).2
      unfold bisectStep; dsimp only; split
      · exact Q.le_refl _
      · have hle := (hinv k).1
        have h1 := Q.add_le_add_right hle (bisectSeq S l u k).2
        have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt (Q.inv_pos Q.two_pos))
        have hbb : ((bisectSeq S l u k).2 + (bisectSeq S l u k).2) * Q.inv 2 = (bisectSeq S l u k).2 := by
          rw [Q.add_mul]; exact Q.add_halves _
        rwa [hbb] at h2
  -- Left endpoints form a Cauchy sequence
  have hdiff_nn : (0 : Q) ≤ u - l := by
    have := Q.add_le_add_right hlu (-l); rwa [Q.add_neg_cancel] at this
  let sRaw : CRaw := ⟨fun n => (bisectSeq S l u n).1, fun eps he => by
    obtain ⟨N, hN⟩ := q_two_pow_bound (u - l) hdiff_nn eps he
    refine ⟨N, fun m n hm hn => ?_⟩
    have hm1 : (bisectSeq S l u N).1 ≤ (bisectSeq S l u m).1 := hmono_l N m hm
    have hm2 : (bisectSeq S l u m).1 ≤ (bisectSeq S l u N).2 := Q.le_trans (hinv m).1 (hmono_r N m hm)
    have hn1 : (bisectSeq S l u N).1 ≤ (bisectSeq S l u n).1 := hmono_l N n hn
    have hn2 : (bisectSeq S l u n).1 ≤ (bisectSeq S l u N).2 := Q.le_trans (hinv n).1 (hmono_r N n hn)
    have hbd : Q.abs ((bisectSeq S l u m).1 - (bisectSeq S l u n).1) ≤ (bisectSeq S l u N).2 - (bisectSeq S l u N).1 := by
      rw [Q.abs_le_iff]
      constructor
      · have h1 := Q.add_le_add hm1 (Q.neg_le_neg hn2)
        have h2 : (bisectSeq S l u N).1 + -(bisectSeq S l u N).2 = -((bisectSeq S l u N).2 - (bisectSeq S l u N).1) := by
          rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
        rwa [h2] at h1
      · exact Q.add_le_add hm2 (Q.neg_le_neg hn1)
    rw [(hinv N).2.1] at hbd
    exact Q.lt_of_le_of_lt hbd hN⟩
  let s : R := mkRaw sRaw
  have hs_ge_l : ∀ k : Nat, ofQ (bisectSeq S l u k).1 ≤ s := fun k eps he => by
    refine ⟨k, fun n hn => ?_⟩
    have h1 := hmono_l k n hn
    have h2 := Q.add_le_add_right (Q.le_of_lt he) (bisectSeq S l u n).1
    rw [Q.zero_add, Q.add_comm] at h2
    exact Q.le_trans h1 h2
  have hs_le_r : ∀ k : Nat, s ≤ ofQ (bisectSeq S l u k).2 := fun k eps he => by
    refine ⟨k, fun n hn => ?_⟩
    have h1 := Q.le_trans (hinv n).1 (hmono_r k n hn)
    have h2 := Q.add_le_add_right (Q.le_of_lt he) (bisectSeq S l u k).2
    rw [Q.zero_add, Q.add_comm] at h2
    exact Q.le_trans h1 h2
  refine ⟨s, ?_, ?_⟩
  · -- Upper bound: ∀ x, S x → x ≤ s
    intro x hx
    apply Classical.byContradiction
    intro hnot
    have hgt : s < x := lt_iff_not_le.mpr hnot
    have hd : 0 < x - s := by have := add_lt_add_right hgt (-s); rwa [add_neg_cancel] at this
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_pos_q_lt hd
    obtain ⟨N, hN⟩ := q_two_pow_bound (u - l) hdiff_nn q hq_pos
    have hx_le : x ≤ ofQ (bisectSeq S l u N).2 := (hinv N).2.2.2 x hx
    have hr_eq : ofQ (bisectSeq S l u N).2 = ofQ (bisectSeq S l u N).1 + ofQ ((u - l) / Q.ofNat (2 ^ N)) := by
      rw [← ofQ_add, ← (hinv N).2.1]
      congr 1
      rw [Q.sub_eq_add_neg, Q.add_comm (bisectSeq S l u N).2, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have hlt1 : ofQ (bisectSeq S l u N).2 < s + ofQ q := by
      rw [hr_eq]
      have p1 := add_le_add_right (hs_ge_l N) (ofQ ((u - l) / Q.ofNat (2 ^ N)))
      have p2 := add_lt_add_right (ofQ_lt_iff.mpr hN) s
      rw [add_comm (ofQ ((u - l) / Q.ofNat (2 ^ N))) s, add_comm (ofQ q) s] at p2
      exact lt_of_le_of_lt p1 p2
    have hlt2 : s + ofQ q < x := by
      have := add_lt_add_right hq_lt s
      rwa [add_comm (ofQ q) s, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
    exact lt_irrefl x (lt_of_le_of_lt hx_le (lt_trans hlt1 hlt2))
  · -- Least upper bound: ∀ y < s, ∃ x, S x ∧ y < x
    intro y hy
    have hd : 0 < s - y := by have := add_lt_add_right hy (-y); rwa [add_neg_cancel] at this
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_pos_q_lt hd
    obtain ⟨N, hN⟩ := q_two_pow_bound (u - l) hdiff_nn q hq_pos
    obtain ⟨x, hx, hxl⟩ := (hinv N).2.2.1
    refine ⟨x, hx, ?_⟩
    have hr_eq : ofQ (bisectSeq S l u N).2 = ofQ (bisectSeq S l u N).1 + ofQ ((u - l) / Q.ofNat (2 ^ N)) := by
      rw [← ofQ_add, ← (hinv N).2.1]
      congr 1
      rw [Q.sub_eq_add_neg, Q.add_comm (bisectSeq S l u N).2, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have h1 : y + ofQ q < s := by
      have := add_lt_add_right hq_lt y
      rwa [add_comm (ofQ q) y, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
    have h2 : y + ofQ q < ofQ (bisectSeq S l u N).1 + ofQ ((u - l) / Q.ofNat (2 ^ N)) := by
      rw [← hr_eq]; exact lt_of_lt_of_le h1 (hs_le_r N)
    have h3 : ofQ (bisectSeq S l u N).1 + ofQ ((u - l) / Q.ofNat (2 ^ N)) < ofQ (bisectSeq S l u N).1 + ofQ q := by
      have := add_lt_add_right (ofQ_lt_iff.mpr hN) (ofQ (bisectSeq S l u N).1)
      rwa [add_comm _ (ofQ (bisectSeq S l u N).1), add_comm (ofQ q) (ofQ (bisectSeq S l u N).1)] at this
    have h4 : y < ofQ (bisectSeq S l u N).1 := by
      have := add_lt_add_right (lt_trans h2 h3) (-ofQ q)
      rwa [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at this
    exact lt_of_lt_of_le h4 hxl

-- Useful small R arithmetic lemmas
theorem zero_lt_one : (0 : R) < 1 :=
  ofQ_lt_iff.mpr (by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨1, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega)

theorem two_pos : (0 : R) < 2 :=
  ofQ_lt_iff.mpr Q.two_pos

theorem half_pos {a : R} (ha : 0 < a) : 0 < a / 2 :=
  mul_pos ha (inv_pos two_pos)

theorem two_eq_one_add_one : (2 : R) = 1 + 1 := by
  change ofQ 2 = ofQ 1 + ofQ 1
  rw [← ofQ_add]
  exact congrArg ofQ (Quotient.sound (by change 2 * 1 = (1 * 1 + 1 * 1) * 1; omega))

theorem add_halves (a : R) : a / 2 + a / 2 = a := by
  change a * inv 2 + a * inv 2 = a
  rw [← mul_add]
  have h2ne : (2 : R) ≠ 0 := fun h => lt_irrefl 0 (h ▸ two_pos)
  have h1 : (1 + 1) * inv 2 = 1 := by rw [← two_eq_one_add_one]; exact mul_inv_cancel 2 h2ne
  rw [add_mul, one_mul] at h1
  rw [h1, mul_one]

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  change ofQ (Q.ofNat (m + n)) = ofQ (Q.ofNat m) + ofQ (Q.ofNat n)
  rw [← ofQ_add]
  exact congrArg ofQ (Quotient.sound (by change Int.ofNat (m + n) * 1 = (Int.ofNat m * 1 + Int.ofNat n * 1) * 1; grind))

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  change ofQ (Q.ofNat (m * n)) = ofQ (Q.ofNat m) * ofQ (Q.ofNat n)
  rw [← ofQ_mul]
  exact congrArg ofQ (Quotient.sound (by change Int.ofNat (m * n) * (1 * 1) = (Int.ofNat m * Int.ofNat n) * 1; grind))

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n :=
  ofQ_lt_iff.mpr (by change Q.mkRaw ⟨0, 1, by omega⟩ < Q.mkRaw ⟨Int.ofNat n, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega)

theorem ofNat_nonneg (n : Nat) : (0 : R) ≤ ofNat n :=
  ofQ_le_iff.mpr (by change Q.mkRaw ⟨0, 1, by omega⟩ ≤ Q.mkRaw ⟨Int.ofNat n, 1, by omega⟩; rw [Q.q_le_iff]; dsimp; omega)

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n :=
  ofQ_le_iff.mpr (by change Q.mkRaw ⟨Int.ofNat m, 1, by omega⟩ ≤ Q.mkRaw ⟨Int.ofNat n, 1, by omega⟩; rw [Q.q_le_iff]; dsimp; omega)

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n :=
  ofQ_lt_iff.mpr (by change Q.mkRaw ⟨Int.ofNat m, 1, by omega⟩ < Q.mkRaw ⟨Int.ofNat n, 1, by omega⟩; rw [Q.q_lt_iff]; dsimp; omega)

def pow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => pow x n * x

theorem pow_zero (x : R) : pow x 0 = 1 := rfl
theorem pow_succ (x : R) (n : Nat) : pow x (n + 1) = pow x n * x := rfl

theorem pow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ pow x n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg ih hx

theorem pow_pos {x : R} (hx : 0 < x) (n : Nat) : 0 < pow x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih hx

theorem abs_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  have : a - b = -(b - a) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [this, abs_neg]

theorem abs_sub_le (a b c : R) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
        neg_add_cancel, zero_add]
  rw [this]; exact abs_add_le _ _

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_pos_of_ne_zero {a : R} (ha : a ≠ 0) : 0 < abs a := by
  refine ⟨abs_nonneg a, fun h0 => ha ?_⟩
  have h1 := abs_le_iff.mp (by rw [← h0]; exact le_refl 0)
  rw [neg_zero] at h1
  exact le_antisymm h1.2 h1.1

noncomputable def maxR (a b : R) : R :=
  letI := Classical.propDecidable
  if a ≤ b then b else a

theorem le_maxR_left (a b : R) : a ≤ maxR a b := by
  unfold maxR; split
  · assumption
  · exact le_refl a

theorem le_maxR_right (a b : R) : b ≤ maxR a b := by
  unfold maxR; split
  · exact le_refl b
  · rename_i h; exact le_of_lt (lt_iff_not_le.mpr h)

theorem sqrt_exists_lub {x : R} (hx : 0 ≤ x) :
    ∃ s : R, (∀ t, 0 ≤ t ∧ t * t ≤ x → t ≤ s) ∧ (∀ y, y < s → ∃ t, (0 ≤ t ∧ t * t ≤ x) ∧ y < t) :=
  exists_isLUB (fun t => 0 ≤ t ∧ t * t ≤ x)
    ⟨0, le_refl 0, by rw [mul_zero]; exact hx⟩
    ⟨x + 1, fun t ⟨ht0, htsq⟩ => by
      cases le_total t 1 with
      | inl h1 =>
        have h2 := add_le_add hx (le_refl (1 : R)); rw [zero_add] at h2
        exact le_trans h1 h2
      | inr h1 =>
        have htx : t ≤ x := le_trans (by have := mul_le_mul_of_nonneg_right h1 ht0; rwa [one_mul] at this) htsq
        have hx1 : x ≤ x + 1 := by
          have := add_le_add_right (le_of_lt zero_lt_one) x; rwa [zero_add, add_comm] at this
        exact le_trans htx hx1⟩

noncomputable def sqrt (x : R) : R :=
  letI := Classical.propDecidable
  if h : 0 ≤ x then Classical.choose (sqrt_exists_lub h) else 0

theorem sqrt_nonneg (x : R) : 0 ≤ sqrt x := by
  unfold sqrt; split
  · rename_i h
    exact (Classical.choose_spec (sqrt_exists_lub h)).1 0 ⟨le_refl 0, by rw [mul_zero]; exact h⟩
  · exact le_refl 0

theorem sqrt_sq_eq {x : R} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  unfold sqrt; simp only [hx, dite_true]
  let s := Classical.choose (sqrt_exists_lub hx)
  change s * s = x
  have hspec := Classical.choose_spec (sqrt_exists_lub hx)
  have hs0 : 0 ≤ s := hspec.1 0 ⟨le_refl 0, by rw [mul_zero]; exact hx⟩
  apply le_antisymm
  · -- s * s ≤ x
    apply Classical.byContradiction
    intro hnot
    have hgt : x < s * s := lt_iff_not_le.mpr hnot
    have hs_pos : 0 < s := by
      refine ⟨hs0, fun h0 => ?_⟩
      rw [← h0, mul_zero] at hgt
      exact lt_irrefl 0 (lt_of_le_of_lt hx hgt)
    -- Let d = (s * s - x) / (2 * s) > 0, wait: if d < s then (s - d)^2 = s^2 - 2sd + d^2 > s^2 - 2sd = x!
    have hnum : 0 < s * s - x := by have := add_lt_add_right hgt (-x); rwa [add_neg_cancel] at this
    have h2s : 0 < 2 * s := mul_pos two_pos hs_pos
    let d1 := (s * s - x) / (2 * s)
    have hd1_pos : 0 < d1 := mul_pos hnum (inv_pos h2s)
    have ⟨d, hd_pos, hd_le1, hd_les⟩ : ∃ d : R, 0 < d ∧ d ≤ d1 ∧ d ≤ s := by
      cases le_total d1 s with
      | inl h => exact ⟨d1, hd1_pos, le_refl _, h⟩
      | inr h => exact ⟨s, hs_pos, h, le_refl _⟩
    have hy_lt : s - d < s := by
      have h1 := add_lt_add_right hd_pos (s - d)
      rw [zero_add, add_comm d (s - d), sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
      exact h1
    obtain ⟨t, ⟨ht0, htsq⟩, hyt⟩ := hspec.2 (s - d) hy_lt
    have hy0 : 0 ≤ s - d := by have := add_le_add_right hd_les (-d); rwa [add_neg_cancel] at this
    have hysq : (s - d) * (s - d) < t * t := by
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hyt) hy0
      have h2 := mul_lt_mul_of_pos_right hyt (lt_of_le_of_lt hy0 hyt)
      exact lt_of_le_of_lt h1 h2
    have h2sne : 2 * s ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ h2s)
    have h2sd : 2 * s * d ≤ s * s - x := by
      have h1 := mul_le_mul_of_nonneg_left hd_le1 (le_of_lt h2s)
      rwa [div_mul_cancel h2sne] at h1
    have hx_le : x < (s - d) * (s - d) := by
      have hexp : (s - d) * (s - d) = (s * s - 2 * s * d) + d * d := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_mul, mul_add, mul_add, mul_neg, neg_mul,
            neg_mul, mul_neg, neg_neg, two_eq_one_add_one, add_mul, one_mul, add_mul, neg_add,
            mul_comm d s, add_assoc, add_assoc, ← add_assoc (-(s * d)) (-(s * d))]
      rw [hexp]
      have hx1 : x ≤ s * s - 2 * s * d := by
        have h1 := add_le_add_right (neg_le_neg h2sd) (s * s)
        rw [sub_eq_add_neg, neg_add, neg_neg, add_comm (-(s * s)) x, add_assoc, neg_add_cancel,
            add_zero, add_comm (-(2 * s * d)) (s * s)] at h1
        exact h1
      have hd2 : 0 < d * d := mul_pos hd_pos hd_pos
      have h2 := add_lt_add_right hd2 (s * s - 2 * s * d)
      rw [zero_add, add_comm] at h2
      exact lt_of_le_of_lt hx1 h2
    exact lt_irrefl x (lt_of_lt_of_le (lt_trans hx_le hysq) htsq)
  · -- x ≤ s * s
    apply Classical.byContradiction
    intro hnot
    have hlt : s * s < x := lt_iff_not_le.mpr hnot
    have hnum : 0 < x - s * s := by have := add_lt_add_right hlt (- (s * s)); rwa [add_neg_cancel] at this
    have hden : 0 < 2 * s + 1 := by
      have h1 : 0 ≤ 2 * s := mul_nonneg (le_of_lt two_pos) hs0
      have := add_lt_add_right zero_lt_one (2 * s); rw [zero_add, add_comm] at this
      exact lt_of_le_of_lt h1 this
    let d1 := (x - s * s) / (2 * s + 1)
    have hd1_pos : 0 < d1 := mul_pos hnum (inv_pos hden)
    have ⟨d, hd_pos, hd_le1, hd_le_d1⟩ : ∃ d : R, 0 < d ∧ d ≤ 1 ∧ d ≤ d1 := by
      cases le_total 1 d1 with
      | inl h => exact ⟨1, zero_lt_one, le_refl 1, h⟩
      | inr h => exact ⟨d1, hd1_pos, h, le_refl _⟩
    have hden_ne : 2 * s + 1 ≠ 0 := fun h0 => lt_irrefl 0 (h0 ▸ hden)
    have hsd_sq : (s + d) * (s + d) ≤ x := by
      have hexp : (s + d) * (s + d) = s * s + (2 * s + d) * d := by
        rw [add_mul, mul_add, mul_add, two_eq_one_add_one, add_mul, add_mul, one_mul, add_mul,
            mul_comm d s, add_assoc, add_assoc]
      rw [hexp]
      have h1 : (2 * s + d) * d ≤ (2 * s + 1) * d1 := by
        have p1 : 2 * s + d ≤ 2 * s + 1 := by
          have := add_le_add_right hd_le1 (2 * s); rwa [add_comm d, add_comm 1] at this
        have p2 := mul_le_mul_of_nonneg_right p1 (le_of_lt hd_pos)
        have p3 := mul_le_mul_of_nonneg_left hd_le_d1 (le_of_lt hden)
        exact le_trans p2 p3
      rw [div_mul_cancel hden_ne] at h1
      have h2 := add_le_add_right h1 (s * s)
      rwa [add_comm ((2 * s + d) * d), sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h2
    have hsd_ge : 0 ≤ s + d := add_le_add hs0 (le_of_lt hd_pos) |> fun h => by rwa [zero_add] at h
    have hle_s : s + d ≤ s := hspec.1 (s + d) ⟨hsd_ge, hsd_sq⟩
    have hgt_s : s < s + d := by
      have := add_lt_add_right hd_pos s; rwa [zero_add, add_comm] at this
    exact lt_irrefl s (lt_of_lt_of_le hgt_s hle_s)

theorem sqrt_ge_of_sq_le {a x : R} (_ha : 0 ≤ a) (h : a * a ≤ x) : a ≤ sqrt x := by
  have hx : 0 ≤ x := le_trans (sq_nonneg a) h
  apply Classical.byContradiction
  intro hnot
  have hgt : sqrt x < a := lt_iff_not_le.mpr hnot
  have hs0 : 0 ≤ sqrt x := sqrt_nonneg x
  have h1 := mul_le_mul_of_nonneg_left (le_of_lt hgt) hs0
  have h2 := mul_lt_mul_of_pos_right hgt (lt_of_le_of_lt hs0 hgt)
  have hsq : x < a * a := by rw [← sqrt_sq_eq hx]; exact lt_of_le_of_lt h1 h2
  exact lt_irrefl x (lt_of_lt_of_le hsq h)

theorem sqrt_sq {a : R} (ha : 0 ≤ a) : sqrt (a * a) = a := by
  apply le_antisymm
  · apply Classical.byContradiction
    intro hnot
    have hgt : a < sqrt (a * a) := lt_iff_not_le.mpr hnot
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hgt) ha
    have h2 := mul_lt_mul_of_pos_right hgt (lt_of_le_of_lt ha hgt)
    have hsq : a * a < a * a := by
      have := lt_of_le_of_lt h1 h2
      rwa [sqrt_sq_eq (sq_nonneg a)] at this
    exact lt_irrefl _ hsq
  · exact sqrt_ge_of_sq_le ha (le_refl _)

end R

-- ============================================================================
-- Section 3: Univariate Polynomials over R, Root Count, IVT, EVT, and Rolle
-- ============================================================================

abbrev RPoly := List R

namespace RPoly

def eval : RPoly → R → R
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

def coeff : RPoly → Nat → R
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => coeff cs k

def degLe (p : RPoly) (d : Nat) : Prop := ∀ k : Nat, d < k → coeff p k = 0

def add : RPoly → RPoly → RPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: add as bs

def neg : RPoly → RPoly
  | [] => []
  | a :: as => (-a) :: neg as

def sub (p q : RPoly) : RPoly := add p (neg q)

def scale (c : R) : RPoly → RPoly
  | [] => []
  | a :: as => (c * a) :: scale c as

def mul : RPoly → RPoly → RPoly
  | [], _ => []
  | a :: as, q => add (scale a q) (0 :: mul as q)

def deriv : RPoly → RPoly
  | [] => []
  | _ :: cs => add cs (0 :: deriv cs)

def comp : RPoly → RPoly → RPoly
  | [], _ => []
  | c :: cs, q => add [c] (mul q (comp cs q))

def const (c : R) : RPoly := [c]
def X : RPoly := [0, 1]

theorem eval_add (p q : RPoly) (x : R) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => cases q <;> simp [add, eval, R.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [add, eval, R.add_zero]
    | cons b bs =>
      simp only [add, eval, ih bs, R.mul_add]
      rw [R.add_assoc, R.add_assoc, ← R.add_assoc b, R.add_comm b (x * eval as x), R.add_assoc (x * eval as x)]

theorem eval_neg (p : RPoly) (x : R) : eval (neg p) x = -eval p x := by
  induction p with
  | nil => simp [neg, eval, R.neg_zero]
  | cons a as ih =>
    simp only [neg, eval, ih, R.mul_neg, R.neg_add]

theorem eval_sub (p q : RPoly) (x : R) : eval (sub p q) x = eval p x - eval q x := by
  rw [sub, eval_add, eval_neg, R.sub_eq_add_neg]

theorem eval_scale (c : R) (p : RPoly) (x : R) : eval (scale c p) x = c * eval p x := by
  induction p with
  | nil => simp [scale, eval, R.mul_zero]
  | cons a as ih =>
    simp only [scale, eval, ih, R.mul_add]
    rw [← R.mul_assoc, R.mul_comm x c, R.mul_assoc]

theorem eval_mul (p q : RPoly) (x : R) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval, R.zero_mul]
  | cons a as ih =>
    simp only [mul, eval_add, eval_scale, eval, ih, R.zero_add, R.add_mul, R.mul_assoc]

theorem eval_comp (p q : RPoly) (x : R) : eval (comp p q) x = eval p (eval q x) := by
  induction p with
  | nil => simp [comp, eval]
  | cons c cs ih =>
    simp only [comp, eval_add, eval_mul, eval, ih, R.mul_zero, R.add_zero]

theorem eval_deriv_add (p q : RPoly) (x : R) : eval (deriv (add p q)) x = eval (deriv p) x + eval (deriv q) x := by
  induction p generalizing q with
  | nil => cases q <;> simp [add, deriv, eval, R.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [add, deriv, eval, R.add_zero]
    | cons b bs =>
      simp only [add, deriv, eval_add, eval, ih bs, R.zero_add, R.mul_add]
      rw [R.add_assoc, R.add_assoc, ← R.add_assoc (eval bs x), R.add_comm (eval bs x), R.add_assoc]

theorem eval_deriv_neg (p : RPoly) (x : R) : eval (deriv (neg p)) x = -eval (deriv p) x := by
  induction p with
  | nil => simp [neg, deriv, eval, R.neg_zero]
  | cons a as ih =>
    simp only [neg, deriv, eval_add, eval_neg, eval, ih, R.zero_add, R.mul_neg, R.neg_add]

theorem eval_deriv_sub (p q : RPoly) (x : R) : eval (deriv (sub p q)) x = eval (deriv p) x - eval (deriv q) x := by
  rw [sub, eval_deriv_add, eval_deriv_neg, R.sub_eq_add_neg]

theorem eval_deriv_scale (c : R) (p : RPoly) (x : R) : eval (deriv (scale c p)) x = c * eval (deriv p) x := by
  induction p with
  | nil => simp [scale, deriv, eval, R.mul_zero]
  | cons a as ih =>
    simp only [scale, deriv, eval_add, eval_scale, eval, ih, R.zero_add, R.mul_add]
    rw [← R.mul_assoc, R.mul_comm x c, R.mul_assoc]

theorem eval_deriv_mul (p q : RPoly) (x : R) :
    eval (deriv (mul p q)) x = eval (deriv p) x * eval q x + eval p x * eval (deriv q) x := by
  induction p with
  | nil => simp [mul, deriv, eval, R.zero_mul, R.add_zero]
  | cons a as ih =>
    simp only [mul, eval_deriv_add, eval_deriv_scale, deriv, eval_add, eval, ih,
               R.zero_add, eval_mul, R.add_mul, R.mul_add]
    -- LHS: a * q'(x) + (as(x) * q(x) + x * (as'(x) * q(x) + as(x) * q'(x)))
    -- RHS: (as(x) * q(x) + x * as'(x) * q(x)) + (a * q'(x) + x * as(x) * q'(x))
    rw [← R.mul_assoc x (eval (deriv as) x), ← R.mul_assoc x (eval as x)]
    rw [R.add_comm (a * eval (deriv q) x),
        R.add_assoc (eval as x * eval q x), R.add_assoc (x * eval (deriv as) x * eval q x),
        R.add_comm (x * eval as x * eval (deriv q) x) (a * eval (deriv q) x),
        ← R.add_assoc (eval as x * eval q x)]

theorem eval_deriv_comp (p q : RPoly) (x : R) :
    eval (deriv (comp p q)) x = eval (deriv p) (eval q x) * eval (deriv q) x := by
  induction p with
  | nil => simp [comp, deriv, eval, R.zero_mul]
  | cons c cs ih =>
    simp only [comp, eval_deriv_add, deriv, eval_add, eval, eval_deriv_mul, ih,
               R.zero_add, R.mul_zero, eval_comp, R.add_mul]
    rw [R.mul_comm (eval q x) (eval (deriv cs) (eval q x) * eval (deriv q) x),
        R.mul_assoc (eval (deriv cs) (eval q x)), R.mul_comm (eval (deriv q) x) (eval q x),
        ← R.mul_assoc (eval (deriv cs) (eval q x)), R.mul_comm (eval (deriv cs) (eval q x)) (eval q x),
        R.mul_comm (eval (deriv q) x) (eval cs (eval q x))]

-- Degree lemmas
theorem coeff_add (p q : RPoly) (k : Nat) : coeff (add p q) k = coeff p k + coeff q k := by
  induction p generalizing q k with
  | nil => cases q <;> simp [add, coeff, R.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [add, coeff, R.add_zero]
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ k => exact ih bs k

theorem coeff_neg (p : RPoly) (k : Nat) : coeff (neg p) k = -coeff p k := by
  induction p generalizing k with
  | nil => simp [neg, coeff, R.neg_zero]
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem coeff_scale (c : R) (p : RPoly) (k : Nat) : coeff (scale c p) k = c * coeff p k := by
  induction p generalizing k with
  | nil => simp [scale, coeff, R.mul_zero]
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem degLe_of_le {p : RPoly} {d1 d2 : Nat} (h : degLe p d1) (hle : d1 ≤ d2) : degLe p d2 :=
  fun k hk => h k (Nat.lt_of_le_of_lt hle hk)

theorem degLe_add {p q : RPoly} {d : Nat} (hp : degLe p d) (hq : degLe q d) : degLe (add p q) d :=
  fun k hk => by rw [coeff_add, hp k hk, hq k hk, R.add_zero]

theorem degLe_neg {p : RPoly} {d : Nat} (hp : degLe p d) : degLe (neg p) d :=
  fun k hk => by rw [coeff_neg, hp k hk, R.neg_zero]

theorem degLe_sub {p q : RPoly} {d : Nat} (hp : degLe p d) (hq : degLe q d) : degLe (sub p q) d :=
  degLe_add hp (degLe_neg hq)

theorem degLe_scale {p : RPoly} {d : Nat} (c : R) (hp : degLe p d) : degLe (scale c p) d :=
  fun k hk => by rw [coeff_scale, hp k hk, R.mul_zero]

theorem degLe_cons {a : R} {as : RPoly} {d : Nat} (h : degLe as d) : degLe (a :: as) (d + 1) := by
  intro k hk
  cases k with
  | zero => omega
  | succ k => exact h k (by omega)

theorem degLe_tail {a : R} {as : RPoly} {d : Nat} (h : degLe (a :: as) (d + 1)) : degLe as d :=
  fun k hk => h (k + 1) (by omega)

theorem degLe_mul {p q : RPoly} {d1 d2 : Nat} (hp : degLe p d1) (hq : degLe q d2) :
    degLe (mul p q) (d1 + d2) := by
  induction p generalizing d1 with
  | nil => intro k _; rfl
  | cons a as ih =>
    unfold mul
    cases d1 with
    | zero =>
      have has : ∀ k, coeff as k = 0 := fun k => hp (k + 1) (by omega)
      have hmul0 : ∀ k, coeff (mul as q) k = 0 := by
        clear hp ih
        induction as with
        | nil => intro k; rfl
        | cons b bs ihb =>
          intro k
          have hb : b = 0 := has 0
          have hbs : ∀ j, coeff bs j = 0 := fun j => has (j + 1)
          unfold mul
          rw [coeff_add, coeff_scale, hb, R.zero_mul, R.zero_add]
          cases k with
          | zero => rfl
          | succ k => exact ihb hbs k
      intro k hk
      rw [coeff_add, coeff_scale, hq k (by omega), R.mul_zero, R.zero_add]
      cases k with
      | zero => rfl
      | succ k => exact hmul0 k
    | succ d1' =>
      have h1 : degLe (scale a q) (d1' + 1 + d2) := degLe_of_le (degLe_scale a hq) (by omega)
      have h2 : degLe (0 :: mul as q) (d1' + 1 + d2) := by
        have := degLe_cons (a := 0) (ih (degLe_tail hp))
        exact degLe_of_le this (by omega)
      exact degLe_add h1 h2

theorem degLe_deriv {p : RPoly} {d : Nat} (hp : degLe p (d + 1)) : degLe (deriv p) d := by
  induction p generalizing d with
  | nil => intro k _; rfl
  | cons a as ih =>
    unfold deriv
    have htail : degLe as d := degLe_tail hp
    cases d with
    | zero =>
      have has0 : ∀ k, coeff (deriv as) k = 0 := by
        have h' : ∀ k, coeff as (k + 1) = 0 := fun k => htail (k + 1) (by omega)
        clear hp htail ih
        induction as with
        | nil => intro k; rfl
        | cons b bs ihb =>
          intro k
          unfold deriv
          have hbs : ∀ j, coeff bs j = 0 := fun j => h' j
          have hbs2 : ∀ j, coeff bs (j + 1) = 0 := fun j => hbs (j + 1)
          rw [coeff_add, hbs k, R.zero_add]
          cases k with
          | zero => rfl
          | succ k => exact ihb hbs2 k
      intro k hk
      rw [coeff_add, htail k hk, R.zero_add]
      cases k with
      | zero => omega
      | succ k => exact has0 k
    | succ d' =>
      exact degLe_add htail (degLe_cons (ih htail))

theorem degLe_zero_const {p : RPoly} (hp : degLe p 0) : ∀ x : R, eval p x = coeff p 0 := by
  cases p with
  | nil => intro x; rfl
  | cons a as =>
    intro x
    have has : ∀ k, coeff as k = 0 := fun k => hp (k + 1) (by omega)
    have hev : eval as x = 0 := by
      clear hp
      induction as with
      | nil => rfl
      | cons b bs ih =>
        have hb : b = 0 := has 0
        simp only [eval, hb, ih (fun k => has (k + 1)), R.mul_zero, R.add_zero]
    simp only [eval, coeff, hev, R.mul_zero, R.add_zero]

theorem coeff_mul_zero_right (p q : RPoly) (hq : ∀ k, coeff q k = 0) :
    ∀ k, coeff (mul p q) k = 0 := by
  induction p with
  | nil => intro k; rfl
  | cons a as ih =>
    intro k; unfold mul
    rw [coeff_add, coeff_scale, hq k, R.mul_zero, R.zero_add]
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem degLe_comp {p q : RPoly} {d1 d2 : Nat} (hp : degLe p d1) (hq : degLe q d2) :
    degLe (comp p q) (d1 * d2) := by
  induction p generalizing d1 with
  | nil => intro k _; rfl
  | cons c cs ih =>
    unfold comp
    cases d1 with
    | zero =>
      have hcs : ∀ k, coeff cs k = 0 := fun k => hp (k + 1) (by omega)
      have hcomp0 : ∀ k, coeff (comp cs q) k = 0 := by
        clear hp ih hq
        induction cs with
        | nil => intro k; rfl
        | cons b bs ihb =>
          intro k
          unfold comp
          rw [coeff_add]
          have hb : b = 0 := hcs 0
          have h1 : coeff [b] k = 0 := by cases k <;> simp [coeff, hb]
          rw [h1, R.zero_add]
          exact coeff_mul_zero_right q (comp bs q) (ihb (fun j => hcs (j + 1))) k
      intro k hk
      rw [coeff_add]
      have h1 : coeff [c] k = 0 := by cases k with | zero => omega | succ _ => rfl
      rw [h1, R.zero_add]
      exact coeff_mul_zero_right q (comp cs q) hcomp0 k
    | succ d1' =>
      have hc : degLe [c] ((d1' + 1) * d2) := fun k hk => by cases k with | zero => omega | succ _ => rfl
      have hmul : degLe (mul q (comp cs q)) ((d1' + 1) * d2) := by
        have h := degLe_mul hq (ih (degLe_tail hp))
        have heq : d2 + d1' * d2 = (d1' + 1) * d2 := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rwa [heq] at h
      exact degLe_add hc hmul

-- Factor theorem and Root-count bound
def divLinear (r : R) : RPoly → RPoly
  | [] => []
  | _ :: cs => add cs (scale r (divLinear r cs))

theorem eval_divLinear (p : RPoly) (r x : R) :
    eval p x = eval p r + (x - r) * eval (divLinear r p) x := by
  induction p with
  | nil => simp [eval, divLinear, R.mul_zero, R.add_zero]
  | cons c cs ih =>
    simp only [eval, divLinear, eval_add, eval_scale]
    rw [R.mul_add, ← R.mul_assoc (x - r) r, R.mul_comm (x - r) r, R.mul_assoc r (x - r)]
    have h1 : r * ((x - r) * eval (divLinear r cs) x) = r * eval cs x - r * eval cs r := by
      have h0 := congrArg (fun t => r * t) ih
      rw [R.mul_add] at h0
      have h2 := congrArg (fun t => t - r * eval cs r) h0
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_comm (r * eval cs r), R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
      exact h2.symm
    rw [h1, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_mul, R.neg_mul]
    rw [R.add_assoc c, R.add_assoc (x * eval cs x),
        ← R.add_assoc (-(r * eval cs x)) (r * eval cs x), R.neg_add_cancel, R.zero_add,
        R.add_comm (x * eval cs x) (-(r * eval cs r)), ← R.add_assoc (r * eval cs r),
        R.add_neg_cancel, R.zero_add]

theorem degLe_divLinear (p : RPoly) (r : R) (d : Nat) (hp : degLe p (d + 1)) :
    degLe (divLinear r p) d := by
  induction p generalizing d with
  | nil => intro k _; rfl
  | cons c cs ih =>
    unfold divLinear
    have htail : degLe cs d := degLe_tail hp
    cases d with
    | zero =>
      have hcs0 : ∀ k, coeff (divLinear r cs) k = 0 := by
        have h' : ∀ k, coeff cs (k + 1) = 0 := fun k => htail (k + 1) (by omega)
        clear hp htail ih
        induction cs with
        | nil => intro k; rfl
        | cons b bs ihb =>
          intro k; unfold divLinear
          have hbs : ∀ j, coeff bs j = 0 := fun j => h' j
          rw [coeff_add, coeff_scale, hbs k, ihb (fun j => hbs (j + 1)) k, R.mul_zero, R.add_zero]
      intro k hk
      rw [coeff_add, coeff_scale, htail k hk, hcs0 k, R.mul_zero, R.add_zero]
    | succ d' =>
      exact degLe_add htail (degLe_of_le (degLe_scale r (ih d' htail)) (by omega))

theorem root_count_bound :
    ∀ (d : Nat) (p : RPoly), degLe p d →
    ∀ (rs : Fin (d + 1) → R), (∀ i j, i ≠ j → rs i ≠ rs j) → (∀ i, eval p (rs i) = 0) →
    ∀ x : R, eval p x = 0 := by
  intro d
  induction d with
  | zero =>
    intro p hp rs _ hroots x
    have hc := degLe_zero_const hp x
    have h0 := degLe_zero_const hp (rs ⟨0, by omega⟩)
    rw [hroots ⟨0, by omega⟩] at h0
    rw [hc, ← h0]
  | succ d ih =>
    intro p hp rs hinj hroots x
    let r0 := rs ⟨d + 1, by omega⟩
    let q := divLinear r0 p
    have hq_deg : degLe q d := degLe_divLinear p r0 d hp
    have hfac : ∀ y, eval p y = (y - r0) * eval q y := fun y => by
      have := eval_divLinear p r0 y
      rw [hroots ⟨d + 1, by omega⟩, R.zero_add] at this
      exact this
    have hq_roots : ∀ i : Fin (d + 1), eval q (rs ⟨i.val, by omega⟩) = 0 := by
      intro i
      have h0 := hroots ⟨i.val, by omega⟩
      rw [hfac] at h0
      cases R.mul_eq_zero h0 with
      | inl hsub =>
        exfalso
        have heq : rs ⟨i.val, by omega⟩ = r0 := by
          have := congrArg (fun t => t + r0) hsub
          rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at this
        exact hinj ⟨i.val, by omega⟩ ⟨d + 1, by omega⟩ (by intro h; injection h with h; omega) heq
      | inr hq0 => exact hq0
    have hq_zero := ih q hq_deg (fun i => rs ⟨i.val, by omega⟩)
      (fun i j hij => hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun h => hij (Fin.ext (by injection h))))
      hq_roots x
    rw [hfac x, hq_zero, R.mul_zero]

-- Boundedness, Lipschitz, and Quadratic Taylor for RPoly
theorem poly_bounded (p : RPoly) (a b : R) :
    ∃ M : R, 0 ≤ M ∧ ∀ x : R, a ≤ x → x ≤ b → R.abs (eval p x) ≤ M := by
  let B := R.maxR (R.abs a) (R.abs b)
  have hB : ∀ x : R, a ≤ x → x ≤ b → R.abs x ≤ B := fun x hax hxb => by
    rw [R.abs_le_iff]
    constructor
    · have ha : -B ≤ a := by
        have h1 := (R.abs_le_iff.mp (R.le_maxR_left (R.abs a) (R.abs b))).1
        exact h1
      exact R.le_trans ha hax
    · have hb : b ≤ B := (R.abs_le_iff.mp (R.le_maxR_right (R.abs a) (R.abs b))).2
      exact R.le_trans hxb hb
  have hB0 : 0 ≤ B := R.le_trans (R.abs_nonneg a) (R.le_maxR_left _ _)
  induction p with
  | nil => exact ⟨0, R.le_refl 0, fun _ _ _ => by simp [eval, R.abs_zero, R.le_refl]⟩
  | cons c cs ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    refine ⟨R.abs c + B * M, R.add_le_add (R.abs_nonneg c) (R.mul_nonneg hB0 hM0) |> fun h => by rwa [R.zero_add] at h,
            fun x hax hxb => ?_⟩
    simp only [eval]
    have h1 := R.abs_add_le c (x * eval cs x)
    rw [R.abs_mul] at h1
    have h2 : R.abs x * R.abs (eval cs x) ≤ B * M :=
      R.le_trans (R.mul_le_mul_of_nonneg_right (hB x hax hxb) (R.abs_nonneg _))
                 (R.mul_le_mul_of_nonneg_left (hM x hax hxb) hB0)
    exact R.le_trans h1 (R.add_le_add (R.le_refl _) h2)

theorem poly_lipschitz (p : RPoly) (a b : R) :
    ∃ L : R, 0 < L ∧ ∀ x y : R, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
      R.abs (eval p x - eval p y) ≤ L * R.abs (x - y) := by
  let B := R.maxR (R.abs a) (R.abs b)
  have hB : ∀ x : R, a ≤ x → x ≤ b → R.abs x ≤ B := fun x hax hxb => by
    rw [R.abs_le_iff]
    exact ⟨R.le_trans (R.abs_le_iff.mp (R.le_maxR_left (R.abs a) (R.abs b))).1 hax,
           R.le_trans hxb (R.abs_le_iff.mp (R.le_maxR_right (R.abs a) (R.abs b))).2⟩
  have hB0 : 0 ≤ B := R.le_trans (R.abs_nonneg a) (R.le_maxR_left _ _)
  induction p with
  | nil =>
    refine ⟨1, R.zero_lt_one, fun x y _ _ _ _ => ?_⟩
    simp only [eval, R.sub_self, R.abs_zero, R.one_mul, R.abs_nonneg]
  | cons c cs ih =>
    obtain ⟨L, hLpos, hL⟩ := ih
    obtain ⟨M, hM0, hM⟩ := poly_bounded cs a b
    refine ⟨M + B * L + 1, ?_, fun x y hax hxb hay hyb => ?_⟩
    · have h1 : 0 ≤ M + B * L := R.add_le_add hM0 (R.mul_nonneg hB0 (R.le_of_lt hLpos)) |> fun h => by rwa [R.zero_add] at h
      have h2 := R.add_lt_add_right R.zero_lt_one (M + B * L)
      rw [R.zero_add, R.add_comm 1 (M + B * L)] at h2
      exact R.lt_of_le_of_lt h1 h2
    · simp only [eval]
      have hdiff : (c + x * eval cs x) - (c + y * eval cs y) =
          (x - y) * eval cs x + y * (eval cs x - eval cs y) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.add_mul, R.mul_add,
            R.neg_mul, R.mul_neg, R.add_assoc (x * eval cs x), ← R.add_assoc (-(y * eval cs x)),
            R.neg_add_cancel, R.zero_add, R.add_comm c (x * eval cs x), R.add_assoc,
            R.add_comm (-c), R.add_comm (-(y * eval cs y)) (-c), ← R.add_assoc c (-c),
            R.add_neg_cancel, R.zero_add]
      rw [hdiff]
      have htri := R.abs_add_le ((x - y) * eval cs x) (y * (eval cs x - eval cs y))
      rw [R.abs_mul, R.abs_mul] at htri
      have p1 : R.abs (x - y) * R.abs (eval cs x) ≤ M * R.abs (x - y) := by
        rw [R.mul_comm M]; exact R.mul_le_mul_of_nonneg_left (hM x hax hxb) (R.abs_nonneg _)
      have p2 : R.abs y * R.abs (eval cs x - eval cs y) ≤ B * L * R.abs (x - y) := by
        rw [R.mul_assoc]
        exact R.le_trans (R.mul_le_mul_of_nonneg_right (hB y hay hyb) (R.abs_nonneg _))
                         (R.mul_le_mul_of_nonneg_left (hL x y hax hxb hay hyb) hB0)
      have p3 : (M + B * L) * R.abs (x - y) ≤ (M + B * L + 1) * R.abs (x - y) := by
        have hle : M + B * L ≤ M + B * L + 1 := by
          have := R.add_le_add_right (R.le_of_lt R.zero_lt_one) (M + B * L)
          rwa [R.zero_add, R.add_comm 1 (M + B * L)] at this
        exact R.mul_le_mul_of_nonneg_right hle (R.abs_nonneg _)
      exact R.le_trans htri (R.le_trans (R.add_le_add p1 p2) (by rw [← R.add_mul]; exact p3))

theorem poly_taylor_quad (p : RPoly) (c : R) :
    ∃ q : RPoly, ∀ h : R, eval p (c + h) = eval p c + h * eval (deriv p) c + h * h * eval q h := by
  induction p with
  | nil => exact ⟨[], fun _ => by simp [eval, deriv, R.mul_zero, R.add_zero]⟩
  | cons a as ih =>
    obtain ⟨q, hq⟩ := ih
    -- (c + h) * eval as (c + h) = (c + h) * (eval as c + h * eval (deriv as) c + h^2 * eval q h)
    -- = c * eval as c + h * (eval as c + c * eval (deriv as) c) + h^2 * (eval (deriv as) c + (c + h) * eval q h)
    let q' : RPoly := add [eval (deriv as) c] (mul [c, 1] q)
    refine ⟨q', fun h => ?_⟩
    simp only [eval, deriv, eval_add, R.zero_add, q', eval_mul, R.mul_zero, R.add_zero, R.mul_one, hq h]
    -- Pure ring identity in R!
    rw [R.add_mul, R.mul_add, R.mul_add, R.mul_add, R.mul_add, R.mul_add, R.mul_add]
    rw [← R.mul_assoc h h (eval (deriv as) c), ← R.mul_assoc c (h * h), ← R.mul_assoc h (h * h)]
    rw [R.mul_comm c (h * h), R.mul_comm h (h * h)]
    have hlhs : a + (c * eval as c + c * (h * eval (deriv as) c) + h * h * c * eval q h +
                     (h * eval as c + h * h * eval (deriv as) c + h * h * h * eval q h)) =
                (a + c * eval as c) + (h * eval as c + h * (c * eval (deriv as) c)) +
                (h * h * eval (deriv as) c + h * h * ((c + h) * eval q h)) := by
      rw [R.add_mul c h (eval q h), R.mul_add (h * h), ← R.mul_assoc (h * h) c, ← R.mul_assoc (h * h) h]
      rw [R.mul_comm h (c * eval (deriv as) c), R.mul_assoc c (eval (deriv as) c) h,
          R.mul_comm (eval (deriv as) c) h]
      let T1 := c * eval as c
      let T2 := c * (h * eval (deriv as) c)
      let T3 := h * eval as c
      let T4 := h * h * eval (deriv as) c
      let T5 := h * h * c * eval q h
      let T6 := h * h * h * eval q h
      change a + (T1 + T2 + T5 + (T3 + T4 + T6)) = (a + T1) + (T3 + T2) + (T4 + (T5 + T6))
      rw [R.add_assoc a T1, R.add_assoc a (T1 + (T3 + T2))]
      congr 1
      rw [R.add_assoc T1 T2 T5, R.add_assoc T1 (T2 + T5), R.add_assoc T1]
      congr 1
      rw [R.add_comm T3 T2, R.add_assoc T2 T3, R.add_assoc T2 T5,
          R.add_comm T5 (T3 + T4 + T6), R.add_assoc T3 T4 T6,
          R.add_assoc T3 (T4 + T6), R.add_assoc T4 T6 T5, R.add_comm T6 T5]
    exact hlhs

-- Intermediate Value Theorem for RPoly
theorem poly_ivt (p : RPoly) {a b : R} (hab : a < b) (ha : eval p a < 0) (hb : 0 < eval p b) :
    ∃ c : R, a < c ∧ c < b ∧ eval p c = 0 := by
  let S : R → Prop := fun x => a ≤ x ∧ x ≤ b ∧ eval p x ≤ 0
  obtain ⟨c, hcu, hcl⟩ := R.exists_isLUB S ⟨a, R.le_refl a, R.le_of_lt hab, R.le_of_lt ha⟩ ⟨b, fun _ hx => hx.2.1⟩
  have hac : a ≤ c := hcu a ⟨R.le_refl a, R.le_of_lt hab, R.le_of_lt ha⟩
  have hcb : c ≤ b := by
    apply Classical.byContradiction
    intro hnot
    obtain ⟨x, hx, hbx⟩ := hcl b (R.lt_iff_not_le.mpr hnot)
    exact R.lt_irrefl b (R.lt_of_lt_of_le hbx hx.2.1)
  obtain ⟨L, hLpos, hL⟩ := poly_lipschitz p a b
  have hpc : eval p c = 0 := by
    apply R.le_antisymm
    · -- eval p c ≤ 0
      apply Classical.byContradiction
      intro hnot
      have hpos : 0 < eval p c := R.lt_iff_not_le.mpr hnot
      let delta := eval p c / L
      have hd_pos : 0 < delta := R.mul_pos hpos (R.inv_pos hLpos)
      have hylt : c - delta < c := by
        have := R.add_lt_add_right hd_pos (c - delta)
        rwa [R.zero_add, R.add_comm delta, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
      obtain ⟨x, ⟨hax, hxb, hpx⟩, hcx⟩ := hcl (c - delta) hylt
      have hxc : x ≤ c := hcu x ⟨hax, hxb, hpx⟩
      have hdist : R.abs (c - x) < delta := by
        have hnn : 0 ≤ c - x := by have := R.add_le_add_right hxc (-x); rwa [R.add_neg_cancel] at this
        rw [R.abs_of_nonneg hnn]
        have h1 := R.add_lt_add_right hcx (delta - x)
        have hl : c - delta + (delta - x) = c - x := by
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
              ← R.add_assoc (-delta) delta, R.neg_add_cancel, R.zero_add]
        have hr : x + (delta - x) = delta := by
          rw [R.sub_eq_add_neg, R.add_comm delta (-x), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rwa [hl, hr] at h1
      have hlip := hL c x hac hcb hax hxb
      have hLne : L ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hLpos)
      have hbound : R.abs (eval p c - eval p x) < eval p c := by
        have hm := R.mul_lt_mul_of_pos_left hdist hLpos
        rw [R.div_mul_cancel hLne] at hm
        exact R.lt_of_le_of_lt hlip hm
      have hge : eval p c ≤ R.abs (eval p c - eval p x) := by
        have h1 : eval p c ≤ eval p c - eval p x := by
          have := R.add_le_add_right (R.neg_le_neg hpx) (eval p c)
          rwa [R.neg_zero, R.zero_add, R.add_comm (-eval p x)] at this
        exact R.le_trans h1 (R.abs_le_iff.mp (R.le_refl _)).2
      exact R.lt_irrefl _ (R.lt_of_le_of_lt hge hbound)
    · -- 0 ≤ eval p c
      apply Classical.byContradiction
      intro hnot
      have hneg : eval p c < 0 := R.lt_iff_not_le.mpr hnot
      have hcb_lt : c < b := ⟨hcb, fun heq => by rw [heq] at hneg; exact R.lt_irrefl 0 (R.lt_trans hb hneg)⟩
      let delta1 := (-eval p c) / L
      have hd1_pos : 0 < delta1 := R.mul_pos (by have := R.add_lt_add_right hneg (-eval p c); rwa [R.add_neg_cancel, R.zero_add] at this) (R.inv_pos hLpos)
      have hbc_pos : 0 < b - c := by have := R.add_lt_add_right hcb_lt (-c); rwa [R.add_neg_cancel] at this
      have ⟨d, hd_pos, hd_le1, hd_leb⟩ : ∃ d : R, 0 < d ∧ d ≤ delta1 / 2 ∧ d ≤ b - c := by
        cases R.le_total (delta1 / 2) (b - c) with
        | inl h => exact ⟨delta1 / 2, R.half_pos hd1_pos, R.le_refl _, h⟩
        | inr h => exact ⟨b - c, hbc_pos, h, R.le_refl _⟩
      have hcd_le_b : c + d ≤ b := by
        have := R.add_le_add_right hd_leb c
        rwa [R.add_comm d c, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
      have hcd_ge_a : a ≤ c + d := R.le_trans hac (by have := R.add_le_add_right (R.le_of_lt hd_pos) c; rwa [R.zero_add, R.add_comm] at this)
      have hlip := hL (c + d) c hcd_ge_a hcd_le_b hac hcb
      have hdiff : (c + d) - c = d := by rw [R.sub_eq_add_neg, R.add_comm c d, R.add_assoc, R.add_neg_cancel, R.add_zero]
      rw [hdiff, R.abs_of_nonneg (R.le_of_lt hd_pos)] at hlip
      have hLne : L ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hLpos)
      have hLd : L * d ≤ -eval p c := by
        have h1 : d ≤ delta1 := R.le_trans hd_le1 (by
          have := R.add_le_add_right (R.le_of_lt (R.half_pos hd1_pos)) (delta1 / 2)
          rwa [R.zero_add, R.add_halves] at this)
        have h2 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt hLpos)
        rwa [R.div_mul_cancel hLne] at h2
      have hpcd : eval p (c + d) ≤ 0 := by
        have h1 := R.le_trans (R.abs_le_iff.mp hlip).2 hLd
        have h2 := R.add_le_add_right h1 (eval p c)
        rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h2
      have hle_c : c + d ≤ c := hcu (c + d) ⟨hcd_ge_a, hcd_le_b, hpcd⟩
      have hgt_c : c < c + d := by have := R.add_lt_add_right hd_pos c; rwa [R.zero_add, R.add_comm] at this
      exact R.lt_irrefl c (R.lt_of_lt_of_le hgt_c hle_c)
  refine ⟨c, ⟨hac, fun heq => R.lt_irrefl 0 (by rw [heq, hpc] at ha; exact ha)⟩,
             ⟨hcb, fun heq => R.lt_irrefl 0 (by rw [← heq, hpc] at hb; exact hb)⟩, hpc⟩

-- Extreme Value Theorem (maximum) for RPoly on [a, b]
theorem poly_evt_max (p : RPoly) {a b : R} (hab : a ≤ b) :
    ∃ c : R, a ≤ c ∧ c ≤ b ∧ ∀ x : R, a ≤ x → x ≤ b → eval p x ≤ eval p c := by
  obtain ⟨B, _, hB⟩ := poly_bounded p a b
  let Img : R → Prop := fun y => ∃ x : R, a ≤ x ∧ x ≤ b ∧ eval p x = y
  obtain ⟨M, hMu, hMl⟩ := R.exists_isLUB Img ⟨eval p a, a, R.le_refl a, hab, rfl⟩
    ⟨B, fun _ ⟨x, hax, hxb, hpx⟩ => hpx ▸ R.le_trans (R.abs_le_iff.mp (R.le_refl _)).2 (hB x hax hxb)⟩
  let T : R → Prop := fun t => a ≤ t ∧ t ≤ b ∧ ∀ eps : R, 0 < eps → ∃ x : R, t ≤ x ∧ x ≤ b ∧ M - eps < eval p x
  have hTa : T a := ⟨R.le_refl a, hab, fun eps he => by
    have hlt : M - eps < M := by
      have := R.add_lt_add_right he (M - eps)
      rwa [R.zero_add, R.add_comm eps, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
    obtain ⟨y, ⟨x, hax, hxb, hpx⟩, hlt'⟩ := hMl (M - eps) hlt
    exact ⟨x, hax, hxb, hpx ▸ hlt'⟩⟩
  obtain ⟨c, hcu, hcl⟩ := R.exists_isLUB T ⟨a, hTa⟩ ⟨b, fun _ ht => ht.2.1⟩
  have hac : a ≤ c := hcu a hTa
  have hcb : c ≤ b := by
    apply Classical.byContradiction
    intro hnot
    obtain ⟨t, ht, hbt⟩ := hcl b (R.lt_iff_not_le.mpr hnot)
    exact R.lt_irrefl b (R.lt_of_lt_of_le hbt ht.2.1)
  have hpc_eq : eval p c = M := by
    apply R.le_antisymm
    · exact hMu (eval p c) ⟨c, hac, hcb, rfl⟩
    · apply Classical.byContradiction
      intro hnot
      have hlt : eval p c < M := R.lt_iff_not_le.mpr hnot
      let d := (M - eval p c) / 2
      have hd_pos : 0 < d := R.half_pos (by have := R.add_lt_add_right hlt (-eval p c); rwa [R.add_neg_cancel] at this)
      obtain ⟨L, hLpos, hL⟩ := poly_lipschitz p a b
      have hLne : L ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hLpos)
      let delta := d / L
      have hdel_pos : 0 < delta := R.mul_pos hd_pos (R.inv_pos hLpos)
      -- Any x ∈ [a, b] with |x - c| < delta has eval p x < M - d
      have hnear : ∀ x : R, a ≤ x → x ≤ b → R.abs (x - c) < delta → eval p x < M - d := by
        intro x hax hxb hxc
        have hlip := hL x c hax hxb hac hcb
        have h1 : R.abs (eval p x - eval p c) < d := by
          have hm := R.mul_lt_mul_of_pos_left hxc hLpos
          rw [R.div_mul_cancel hLne] at hm
          exact R.lt_of_le_of_lt hlip hm
        have h2 : eval p x - eval p c < d := R.lt_of_le_of_lt (R.abs_le_iff.mp (R.le_refl _)).2 h1
        have h3 := R.add_lt_add_right h2 (eval p c)
        rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at h3
        have hMd : d + eval p c = M - d := by
          have hsum : d + d = M - eval p c := R.add_halves _
          have h4 := congrArg (fun t => t + eval p c - d) hsum
          rw [R.sub_eq_add_neg M (eval p c), R.add_assoc M, R.neg_add_cancel, R.add_zero] at h4
          rw [R.sub_eq_add_neg (d + d + eval p c) d, R.add_assoc d d (eval p c),
              R.add_comm d (eval p c), ← R.add_assoc d (eval p c) d,
              R.add_assoc (d + eval p c) d (-d), R.add_neg_cancel, R.add_zero] at h4
          exact h4
        rwa [hMd] at h3
      -- Pick t ∈ T with c - delta < t ≤ c
      have hct_lt : c - delta < c := by
        have := R.add_lt_add_right hdel_pos (c - delta)
        rwa [R.zero_add, R.add_comm delta, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
      obtain ⟨t, ht, hct⟩ := hcl (c - delta) hct_lt
      -- For every eps > 0, there is x ≥ c + delta/2 with x ≤ b and M - eps < eval p x!
      -- Wait: take eps' = min eps d > 0; get x ∈ [t, b] with M - eps' < eval p x.
      -- Then M - d ≤ M - eps' < eval p x, so |x - c| ≥ delta, and since x ≥ t > c - delta, we must have x ≥ c + delta!
      have hfar : ∀ eps : R, 0 < eps → ∃ x : R, c + delta ≤ x ∧ x ≤ b ∧ M - eps < eval p x := by
        intro eps he
        have ⟨eps', he'_pos, he'_le_eps, he'_le_d⟩ : ∃ eps' : R, 0 < eps' ∧ eps' ≤ eps ∧ eps' ≤ d := by
          cases R.le_total eps d with
          | inl h => exact ⟨eps, he, R.le_refl _, h⟩
          | inr h => exact ⟨d, hd_pos, h, R.le_refl _⟩
        obtain ⟨x, htx, hxb, hpx⟩ := ht.2.2 eps' he'_pos
        have hax : a ≤ x := R.le_trans ht.1 htx
        have hpx_d : M - d < eval p x := by
          have h1 : M - d ≤ M - eps' := by
            have := R.add_le_add_right (R.neg_le_neg he'_le_d) M
            rwa [R.add_comm (-d) M, R.add_comm (-eps') M] at this
          exact R.lt_of_le_of_lt h1 hpx
        have hpx_eps : M - eps < eval p x := by
          have h1 : M - eps ≤ M - eps' := by
            have := R.add_le_add_right (R.neg_le_neg he'_le_eps) M
            rwa [R.add_comm (-eps) M, R.add_comm (-eps') M] at this
          exact R.lt_of_le_of_lt h1 hpx
        have hge : delta ≤ R.abs (x - c) :=
          Classical.byContradiction (fun hnot' => R.lt_irrefl _ (R.lt_trans hpx_d (hnear x hax hxb (R.lt_iff_not_le.mpr hnot'))))
        have hx_ge : c + delta ≤ x := by
          cases R.le_total c x with
          | inl hcx =>
            have hnn : 0 ≤ x - c := by have := R.add_le_add_right hcx (-c); rwa [R.add_neg_cancel] at this
            rw [R.abs_of_nonneg hnn] at hge
            have := R.add_le_add_right hge c
            rwa [R.add_comm delta c, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
          | inr hxc =>
            exfalso
            have hnp : x - c ≤ 0 := by have := R.add_le_add_right hxc (-c); rwa [R.add_neg_cancel] at this
            rw [R.abs_of_nonpos hnp] at hge
            have hneg : -(x - c) = c - x := by
              rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
            rw [hneg] at hge
            have h1 := R.add_le_add_right hge (x - delta)
            have hl : delta + (x - delta) = x := by
              rw [R.sub_eq_add_neg, R.add_comm x (-delta), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
            have hr : c - x + (x - delta) = c - delta := by
              rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
                  ← R.add_assoc (-x) x, R.neg_add_cancel, R.zero_add]
            rw [hl, hr] at h1
            exact R.lt_irrefl (c - delta) (R.lt_of_lt_of_le (R.lt_of_lt_of_le hct htx) h1)
        exact ⟨x, hx_ge, hxb, hpx_eps⟩
      -- From hfar with eps = 1, we get c + delta ≤ b, so T (c + delta) holds!
      obtain ⟨x1, hx1_ge, hx1_le, _⟩ := hfar 1 R.zero_lt_one
      have hcd_le_b : c + delta ≤ b := R.le_trans hx1_ge hx1_le
      have hcd_ge_a : a ≤ c + delta := R.le_trans hac (by have := R.add_le_add_right (R.le_of_lt hdel_pos) c; rwa [R.zero_add, R.add_comm] at this)
      have hle_c : c + delta ≤ c := hcu (c + delta) ⟨hcd_ge_a, hcd_le_b, hfar⟩
      have hgt_c : c < c + delta := by have := R.add_lt_add_right hdel_pos c; rwa [R.zero_add, R.add_comm] at this
      exact R.lt_irrefl c (R.lt_of_lt_of_le hgt_c hle_c)
  exact ⟨c, hac, hcb, fun x hax hxb => by rw [hpc_eq]; exact hMu (eval p x) ⟨x, hax, hxb, rfl⟩⟩

-- Fermat's theorem for interior maximum of RPoly
theorem poly_fermat_max (p : RPoly) {a b c : R} (hac : a < c) (hcb : c < b)
    (hmax : ∀ x : R, a ≤ x → x ≤ b → eval p x ≤ eval p c) :
    eval (deriv p) c = 0 := by
  obtain ⟨q, hq⟩ := poly_taylor_quad p c
  obtain ⟨Mq, hMq0, hMq⟩ := poly_bounded q (a - c) (b - c)
  have hM1 : 0 < Mq + 1 := by
    have := R.add_lt_add_right R.zero_lt_one Mq; rw [R.zero_add, R.add_comm] at this
    exact R.lt_of_le_of_lt hMq0 this
  have hM1_ne : Mq + 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hM1)
  apply Classical.byContradiction
  intro hne
  cases R.le_total 0 (eval (deriv p) c) with
  | inl hpos_le =>
    have hpos : 0 < eval (deriv p) c := ⟨hpos_le, fun h => hne h.symm⟩
    have hbc : 0 < b - c := by have := R.add_lt_add_right hcb (-c); rwa [R.add_neg_cancel] at this
    let d1 := eval (deriv p) c / (Mq + 1)
    have hd1 : 0 < d1 := R.mul_pos hpos (R.inv_pos hM1)
    have ⟨h, hh_pos, hh_le1, hh_leb⟩ : ∃ h : R, 0 < h ∧ h ≤ d1 / 2 ∧ h ≤ b - c := by
      cases R.le_total (d1 / 2) (b - c) with
      | inl hle => exact ⟨d1 / 2, R.half_pos hd1, R.le_refl _, hle⟩
      | inr hge => exact ⟨b - c, hbc, hge, R.le_refl _⟩
    have hch_a : a ≤ c + h := R.le_trans (R.le_of_lt hac) (by have := R.add_le_add_right (R.le_of_lt hh_pos) c; rwa [R.zero_add, R.add_comm] at this)
    have hch_b : c + h ≤ b := by
      have := R.add_le_add_right hh_leb c
      rwa [R.add_comm h c, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
    have hh_ac : a - c ≤ h := R.le_trans (by have := R.add_le_add_right (R.le_of_lt hac) (-c); rwa [R.add_neg_cancel] at this) (R.le_of_lt hh_pos)
    have hq_bd : R.abs (eval q h) ≤ Mq := hMq h hh_ac hh_leb
    have hq_ge : -Mq ≤ eval q h := (R.abs_le_iff.mp hq_bd).1
    have hlt_d1 : h < d1 := R.lt_of_le_of_lt hh_le1 (by
      have := R.add_lt_add_right (R.half_pos hd1) (d1 / 2); rwa [R.zero_add, R.add_halves] at this)
    have hprod_lt : h * (Mq + 1) < eval (deriv p) c := by
      have := R.mul_lt_mul_of_pos_right hlt_d1 hM1
      rwa [R.mul_div_cancel hM1_ne] at this
    have hMq_lt : h * Mq < eval (deriv p) c := by
      have h1 : Mq ≤ Mq + 1 := by have := R.add_le_add_right (R.le_of_lt R.zero_lt_one) Mq; rwa [R.zero_add, R.add_comm] at this
      exact R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt hh_pos)) hprod_lt
    have hterm_pos : 0 < h * (eval (deriv p) c + h * eval q h) := by
      have h1 : 0 < eval (deriv p) c + h * eval q h := by
        have h2 : 0 < eval (deriv p) c - h * Mq := by
          have := R.add_lt_add_right hMq_lt (-(h * Mq)); rwa [R.add_neg_cancel] at this
        have h3 : -(h * Mq) ≤ h * eval q h := by
          have := R.mul_le_mul_of_nonneg_left hq_ge (R.le_of_lt hh_pos); rwa [R.mul_neg] at this
        have h4 := R.add_le_add_right h3 (eval (deriv p) c)
        rw [R.add_comm (-(h * Mq)), R.add_comm (h * eval q h)] at h4
        exact R.lt_of_lt_of_le h2 h4
      exact R.mul_pos hh_pos h1
    have hgt : eval p c < eval p (c + h) := by
      rw [hq h, R.add_assoc, R.mul_assoc h h (eval q h), ← R.mul_add]
      have := R.add_lt_add_right hterm_pos (eval p c)
      rwa [R.zero_add, R.add_comm] at this
    exact R.lt_irrefl _ (R.lt_of_lt_of_le hgt (hmax (c + h) hch_a hch_b))
  | inr hneg_le =>
    have hneg : eval (deriv p) c < 0 := ⟨hneg_le, hne⟩
    have hpos : 0 < -eval (deriv p) c := by
      have := R.add_lt_add_right hneg (-eval (deriv p) c); rwa [R.add_neg_cancel, R.zero_add] at this
    have hca : 0 < c - a := by have := R.add_lt_add_right hac (-a); rwa [R.add_neg_cancel] at this
    let d1 := (-eval (deriv p) c) / (Mq + 1)
    have hd1 : 0 < d1 := R.mul_pos hpos (R.inv_pos hM1)
    have ⟨s, hs_pos, hs_le1, hs_lca⟩ : ∃ s : R, 0 < s ∧ s ≤ d1 / 2 ∧ s ≤ c - a := by
      cases R.le_total (d1 / 2) (c - a) with
      | inl hle => exact ⟨d1 / 2, R.half_pos hd1, R.le_refl _, hle⟩
      | inr hge => exact ⟨c - a, hca, hge, R.le_refl _⟩
    let h := -s
    have hch_a : a ≤ c + h := by
      have h1 := R.add_le_add_right (R.neg_le_neg hs_lca) c
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm (-c) a, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm (-s) c] at h1
      exact h1
    have hch_b : c + h ≤ b := R.le_trans (by
      have := R.add_le_add_right (R.neg_le_neg (R.le_of_lt hs_pos)) c; rwa [R.neg_zero, R.zero_add, R.add_comm (-s) c] at this) (R.le_of_lt hcb)
    have hh_ac : a - c ≤ h := by
      have := R.add_le_add_right hch_a (-c); rwa [R.add_comm c h, R.add_assoc, R.add_neg_cancel, R.add_zero] at this
    have hh_bc : h ≤ b - c := R.le_trans (by have := R.neg_le_neg (R.le_of_lt hs_pos); rwa [R.neg_zero] at this)
      (by have := R.add_le_add_right (R.le_of_lt hcb) (-c); rwa [R.add_neg_cancel] at this)
    have hq_ge : -Mq ≤ eval q h := (R.abs_le_iff.mp (hMq h hh_ac hh_bc)).1
    have hlt_d1 : s < d1 := R.lt_of_le_of_lt hs_le1 (by
      have := R.add_lt_add_right (R.half_pos hd1) (d1 / 2); rwa [R.zero_add, R.add_halves] at this)
    have hMq_lt : s * Mq < -eval (deriv p) c := by
      have h1 : Mq ≤ Mq + 1 := by have := R.add_le_add_right (R.le_of_lt R.zero_lt_one) Mq; rwa [R.zero_add, R.add_comm] at this
      have h2 := R.mul_lt_mul_of_pos_right hlt_d1 hM1
      rw [R.mul_div_cancel hM1_ne] at h2
      exact R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt hs_pos)) h2
    have hterm_pos : 0 < h * eval (deriv p) c + h * h * eval q h := by
      have heq : h * eval (deriv p) c + h * h * eval q h = s * (-eval (deriv p) c + s * eval q h) := by
        dsimp [h]
        rw [R.neg_mul, R.neg_mul, R.mul_neg, R.neg_neg, R.mul_add, R.mul_neg, R.mul_assoc]
      rw [heq]
      have h1 : 0 < -eval (deriv p) c + s * eval q h := by
        have h2 : 0 < -eval (deriv p) c - s * Mq := by
          have := R.add_lt_add_right hMq_lt (-(s * Mq)); rwa [R.add_neg_cancel] at this
        have h3 : -(s * Mq) ≤ s * eval q h := by
          have := R.mul_le_mul_of_nonneg_left hq_ge (R.le_of_lt hs_pos); rwa [R.mul_neg] at this
        have h4 := R.add_le_add_right h3 (-eval (deriv p) c)
        rw [R.add_comm (-(s * Mq)), R.add_comm (s * eval q h)] at h4
        exact R.lt_of_lt_of_le h2 h4
      exact R.mul_pos hs_pos h1
    have hgt : eval p c < eval p (c + h) := by
      rw [hq h, R.add_assoc]
      have := R.add_lt_add_right hterm_pos (eval p c)
      rwa [R.zero_add, R.add_comm] at this
    exact R.lt_irrefl _ (R.lt_of_lt_of_le hgt (hmax (c + h) hch_a hch_b))

-- Rolle's Theorem for RPoly
theorem poly_rolle (p : RPoly) {a b : R} (hab : a < b) (ha : eval p a = 0) (hb : eval p b = 0) :
    ∃ c : R, a < c ∧ c < b ∧ eval (deriv p) c = 0 := by
  obtain ⟨c1, hac1, hc1b, hmax1⟩ := poly_evt_max p (R.le_of_lt hab)
  obtain ⟨c2, hac2, hc2b, hmax2⟩ := poly_evt_max (neg p) (R.le_of_lt hab)
  by_cases h1 : 0 < eval p c1
  · have ha1 : a < c1 := ⟨hac1, fun heq => R.lt_irrefl 0 (by rw [← heq, ha] at h1; exact h1)⟩
    have hb1 : c1 < b := ⟨hc1b, fun heq => R.lt_irrefl 0 (by rw [heq, hb] at h1; exact h1)⟩
    exact ⟨c1, ha1, hb1, poly_fermat_max p ha1 hb1 hmax1⟩
  · by_cases h2 : 0 < eval (neg p) c2
    · have ha2 : a < c2 := ⟨hac2, fun heq => R.lt_irrefl 0 (by rw [← heq, eval_neg, ha, R.neg_zero] at h2; exact h2)⟩
      have hb2 : c2 < b := ⟨hc2b, fun heq => R.lt_irrefl 0 (by rw [heq, eval_neg, hb, R.neg_zero] at h2; exact h2)⟩
      have hd := poly_fermat_max (neg p) ha2 hb2 hmax2
      rw [eval_deriv_neg] at hd
      have hd0 : eval (deriv p) c2 = 0 := by
        have := congrArg (fun t => -t) hd; rwa [R.neg_neg, R.neg_zero] at this
      exact ⟨c2, ha2, hb2, hd0⟩
    · -- p is identically 0 on [a, b], so take midpoint m = (a + b) / 2!
      let m := (a + b) / 2
      have ham : a < m := by
        have h1' := R.add_lt_add_right hab a; rw [R.add_comm b a] at h1'
        have h2' := R.mul_lt_mul_of_pos_right h1' (R.inv_pos R.two_pos)
        change (a + a) / 2 < m at h2'
        have haa : (a + a) / 2 = a := by change (a + a) * R.inv 2 = a; rw [R.add_mul]; exact R.add_halves a
        rwa [haa] at h2'
      have hmb : m < b := by
        have h1' := R.add_lt_add_right hab b
        have h2' := R.mul_lt_mul_of_pos_right h1' (R.inv_pos R.two_pos)
        change m < (b + b) / 2 at h2'
        have hbb : (b + b) / 2 = b := by change (b + b) * R.inv 2 = b; rw [R.add_mul]; exact R.add_halves b
        rwa [hbb] at h2'
      have hzero : ∀ x : R, a ≤ x → x ≤ b → eval p x = 0 := fun x hax hxb => by
        apply R.le_antisymm
        · exact R.le_trans (hmax1 x hax hxb) (Classical.byContradiction (fun hn => h1 (R.lt_iff_not_le.mpr hn)))
        · have hle0 : eval (neg p) c2 ≤ 0 := Classical.byContradiction (fun hn => h2 (R.lt_iff_not_le.mpr hn))
          have hnx : -eval p x ≤ 0 := R.le_trans (by rw [← eval_neg]; exact hmax2 x hax hxb) hle0
          have := R.neg_le_neg hnx; rwa [R.neg_neg, R.neg_zero] at this
      refine ⟨m, ham, hmb, poly_fermat_max p ham hmb (fun x hax hxb => ?_)⟩
      rw [hzero x hax hxb, hzero m (R.le_of_lt ham) (R.le_of_lt hmb)]
      exact R.le_refl 0

-- ============================================================================
-- Section 4: Chebyshev Polynomials T_n, U_n and Markov's Inequality
-- ============================================================================

def chebT : Nat → RPoly
  | 0 => [1]
  | 1 => [0, 1]
  | n + 2 => sub (mul [0, 2] (chebT (n + 1))) (chebT n)

def chebU : Nat → RPoly
  | 0 => [1]
  | 1 => [0, 2]
  | n + 2 => sub (mul [0, 2] (chebU (n + 1))) (chebU n)

theorem eval_twoX (x : R) : eval [0, 2] x = 2 * x := by
  simp only [eval, R.mul_zero, R.add_zero, R.zero_add, R.mul_comm]

theorem chebT_rec (n : Nat) (x : R) :
    eval (chebT (n + 2)) x = 2 * x * eval (chebT (n + 1)) x - eval (chebT n) x := by
  simp only [chebT, eval_sub, eval_mul, eval_twoX]

theorem chebU_rec (n : Nat) (x : R) :
    eval (chebU (n + 2)) x = 2 * x * eval (chebU (n + 1)) x - eval (chebU n) x := by
  simp only [chebU, eval_sub, eval_mul, eval_twoX]

theorem chebT_degLe (n : Nat) : degLe (chebT n) n := by
  match n with
  | 0 => intro k hk; cases k with | zero => omega | succ _ => rfl
  | 1 => intro k hk; cases k with | zero => omega | succ k => cases k with | zero => omega | succ _ => rfl
  | n + 2 =>
    have h1 := chebT_degLe (n + 1)
    have h0 := chebT_degLe n
    have h2x : degLe [0, 2] 1 := fun k hk => by
      cases k with | zero => omega | succ k => cases k with | zero => omega | succ _ => rfl
    have hm := degLe_mul h2x h1
    have hmeq : 1 + (n + 1) = n + 2 := by omega
    rw [hmeq] at hm
    exact degLe_sub hm (degLe_of_le h0 (by omega))

theorem chebU_degLe (n : Nat) : degLe (chebU n) n := by
  match n with
  | 0 => intro k hk; cases k with | zero => omega | succ _ => rfl
  | 1 => intro k hk; cases k with | zero => omega | succ k => cases k with | zero => omega | succ _ => rfl
  | n + 2 =>
    have h1 := chebU_degLe (n + 1)
    have h0 := chebU_degLe n
    have h2x : degLe [0, 2] 1 := fun k hk => by
      cases k with | zero => omega | succ k => cases k with | zero => omega | succ _ => rfl
    have hm := degLe_mul h2x h1
    have hmeq : 1 + (n + 1) = n + 2 := by omega
    rw [hmeq] at hm
    exact degLe_sub hm (degLe_of_le h0 (by omega))

theorem chebT_one (n : Nat) : eval (chebT n) 1 = 1 := by
  match n with
  | 0 => simp [chebT, eval, R.mul_zero, R.add_zero]
  | 1 => simp [chebT, eval, R.mul_zero, R.add_zero, R.zero_add, R.mul_one]
  | n + 2 =>
    rw [chebT_rec, chebT_one (n + 1), chebT_one n, R.mul_one, R.mul_one, R.two_eq_one_add_one,
        R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero]

theorem chebT_neg_one (n : Nat) : eval (chebT n) (-1) = R.pow (-1) n := by
  match n with
  | 0 => simp [chebT, eval, R.mul_zero, R.add_zero, R.pow]
  | 1 => simp [chebT, eval, R.mul_zero, R.add_zero, R.zero_add, R.mul_one, R.pow, R.one_mul]
  | n + 2 =>
    rw [chebT_rec, chebT_neg_one (n + 1), chebT_neg_one n]
    simp only [R.pow_succ]
    rw [R.mul_neg, R.mul_one, R.mul_neg, R.mul_one, R.neg_mul, R.mul_neg, R.neg_neg,
        R.two_eq_one_add_one, R.add_mul, R.one_mul, R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero,
        R.mul_neg, R.mul_one, R.neg_neg]

theorem chebU_one (n : Nat) : eval (chebU n) 1 = R.ofNat (n + 1) := by
  match n with
  | 0 => simp [chebU, eval, R.mul_zero, R.add_zero]; rfl
  | 1 => simp [chebU, eval, R.mul_zero, R.add_zero, R.zero_add]; rfl
  | n + 2 =>
    rw [chebU_rec, chebU_one (n + 1), chebU_one n, R.mul_one, R.two_eq_one_add_one, R.add_mul, R.one_mul]
    have h1 : R.ofNat (n + 2) = R.ofNat (n + 1) + 1 := R.ofNat_add (n + 1) 1
    have h2 : R.ofNat (n + 3) = R.ofNat (n + 2) + 1 := R.ofNat_add (n + 2) 1
    rw [h2, R.sub_eq_add_neg]
    conv => lhs; arg 1; arg 2; rw [h1]
    rw [R.add_assoc, R.add_assoc (R.ofNat (n + 1)), R.add_comm (1 : R) (-R.ofNat (n + 1)),
        ← R.add_assoc (R.ofNat (n + 1)), R.add_neg_cancel, R.zero_add]

theorem chebU_neg_one (n : Nat) : eval (chebU n) (-1) = R.pow (-1) n * R.ofNat (n + 1) := by
  match n with
  | 0 => simp [chebU, eval, R.mul_zero, R.add_zero, R.pow, R.one_mul]; rfl
  | 1 =>
    simp [chebU, eval, R.mul_zero, R.add_zero, R.zero_add, R.pow, R.one_mul, R.neg_mul, R.mul_neg, R.mul_one]
    rfl
  | n + 2 =>
    rw [chebU_rec, chebU_neg_one (n + 1), chebU_neg_one n]
    simp only [R.pow_succ]
    rw [R.mul_neg, R.mul_one, R.mul_neg, R.mul_one, R.neg_mul, R.neg_mul, R.mul_neg, R.neg_neg,
        ← R.mul_assoc 2, R.mul_comm 2 (R.pow (-1) n), R.mul_assoc (R.pow (-1) n),
        R.sub_eq_add_neg, ← R.mul_neg, ← R.mul_add, R.mul_neg, R.mul_one, R.neg_neg]
    congr 1
    rw [R.two_eq_one_add_one, R.add_mul, R.one_mul]
    have h1 : R.ofNat (n + 2) = R.ofNat (n + 1) + 1 := R.ofNat_add (n + 1) 1
    have h2 : R.ofNat (n + 3) = R.ofNat (n + 2) + 1 := R.ofNat_add (n + 2) 1
    rw [h2]
    conv => lhs; arg 1; arg 2; rw [h1]
    rw [R.add_assoc, R.add_assoc (R.ofNat (n + 1)), R.add_comm (1 : R) (-R.ofNat (n + 1)),
        ← R.add_assoc (R.ofNat (n + 1)), R.add_neg_cancel, R.zero_add]

theorem chebT_deriv_one (n : Nat) : eval (deriv (chebT n)) 1 = R.ofNat (n * n) := by
  match n with
  | 0 => simp [chebT, deriv]; rfl
  | 1 => simp [chebT, deriv]; rfl
  | n + 2 =>
    have hrec : deriv (chebT (n + 2)) = deriv (sub (mul [0, 2] (chebT (n + 1))) (chebT n)) := rfl
    rw [hrec, eval_deriv_sub, eval_deriv_mul]
    have hd2x : eval (deriv [0, 2]) 1 = 2 := by simp [deriv, add, eval, R.mul_zero, R.add_zero]
    rw [hd2x, eval_twoX, R.mul_one, chebT_one (n + 1), R.mul_one,
        chebT_deriv_one (n + 1), chebT_deriv_one n]
    have hlhs : R.ofNat 2 + R.ofNat 2 * R.ofNat ((n + 1) * (n + 1)) = R.ofNat ((n + 2) * (n + 2)) + R.ofNat (n * n) := by
      rw [← R.ofNat_mul 2 ((n + 1) * (n + 1)), ← R.ofNat_add 2, ← R.ofNat_add ((n + 2) * (n + 2))]
      congr 1
      have : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
      have : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by grind
      omega
    change R.ofNat 2 + R.ofNat 2 * R.ofNat ((n + 1) * (n + 1)) - R.ofNat (n * n) = R.ofNat ((n + 2) * (n + 2))
    rw [hlhs, R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero]

theorem chebU_eq_T_add_X_U (n : Nat) (x : R) :
    eval (chebU (n + 1)) x = eval (chebT (n + 1)) x + x * eval (chebU n) x := by
  match n with
  | 0 =>
    simp only [chebU, chebT, eval, R.mul_zero, R.add_zero, R.zero_add, R.mul_one]
    rw [R.two_eq_one_add_one, R.mul_add, R.mul_one]
  | 1 =>
    rw [chebU_rec, chebT_rec]
    simp only [chebU, chebT, eval, R.mul_zero, R.add_zero, R.zero_add, R.mul_one]
    rw [R.two_eq_one_add_one, R.add_mul, R.one_mul, R.add_mul, R.mul_add, R.mul_one,
        R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_mul, R.mul_add]
    rw [R.add_assoc (x * x + x * x) (x * x + x * x) (-1), R.add_comm (x * x + x * x) (-1),
        ← R.add_assoc (x * x + x * x) (-1), R.add_comm (x * x + x * x) (-1)]
  | m + 2 =>
    rw [chebU_rec, chebT_rec]
    have ih1 : eval (chebU (m + 2)) x = eval (chebT (m + 2)) x + x * eval (chebU (m + 1)) x :=
      chebU_eq_T_add_X_U (m + 1) x
    have ih0 : eval (chebU (m + 1)) x = eval (chebT (m + 1)) x + x * eval (chebU m) x :=
      chebU_eq_T_add_X_U m x
    have hT2 : eval (chebT (m + 2)) x = eval (chebU (m + 2)) x - x * eval (chebU (m + 1)) x := by
      have h := congrArg (fun t => t - x * eval (chebU (m + 1)) x) ih1
      rw [R.sub_eq_add_neg (eval (chebT (m + 2)) x + _), R.add_assoc, R.add_neg_cancel, R.add_zero] at h
      exact h.symm
    have hT1 : eval (chebT (m + 1)) x = eval (chebU (m + 1)) x - x * eval (chebU m) x := by
      have h := congrArg (fun t => t - x * eval (chebU m) x) ih0
      rw [R.sub_eq_add_neg (eval (chebT (m + 1)) x + _), R.add_assoc, R.add_neg_cancel, R.add_zero] at h
      exact h.symm
    have hU2 : eval (chebU (m + 2)) x = 2 * x * eval (chebU (m + 1)) x - eval (chebU m) x := chebU_rec m x
    have hxUm : x * eval (chebU m) x = 2 * x * (x * eval (chebU (m + 1)) x) - x * eval (chebU (m + 2)) x := by
      have h1 := congrArg (fun t => x * t) hU2
      rw [R.sub_eq_add_neg, R.mul_add, R.mul_neg, ← R.mul_assoc x (2 * x), R.mul_comm x (2 * x),
          R.mul_assoc (2 * x) x] at h1
      have h2 := congrArg (fun t => t + x * eval (chebU m) x - x * eval (chebU (m + 2)) x) h1
      rw [R.sub_eq_add_neg (x * eval (chebU (m + 2)) x + x * eval (chebU m) x),
          R.add_comm (x * eval (chebU (m + 2)) x), R.add_assoc, R.add_neg_cancel, R.add_zero,
          R.add_assoc (2 * x * (x * eval (chebU (m + 1)) x)), R.neg_add_cancel, R.add_zero] at h2
      exact h2
    rw [hT2, hT1, hxUm]
    let A := 2 * x * eval (chebU (m + 2)) x
    let B := 2 * x * (x * eval (chebU (m + 1)) x)
    let C := eval (chebU (m + 1)) x
    let D := x * eval (chebU (m + 2)) x
    change A - C = 2 * x * (eval (chebU (m + 2)) x - x * eval (chebU (m + 1)) x) - (C - (B - D)) + D
    rw [R.sub_eq_add_neg (eval (chebU (m + 2)) x), R.mul_add, R.mul_neg]
    change A - C = (A + -B) - (C - (B - D)) + D
    rw [R.sub_eq_add_neg A C, R.sub_eq_add_neg (A + -B), R.sub_eq_add_neg C, R.sub_eq_add_neg B D,
        R.neg_add, R.neg_neg, R.add_assoc A (-B), R.add_comm (-C) (B + -D),
        ← R.add_assoc (-B) (B + -D), ← R.add_assoc (-B) B (-D), R.neg_add_cancel, R.zero_add,
        R.add_assoc A (-D + -C) D, R.add_comm (-D) (-C), R.add_assoc (-C) (-D) D,
        R.neg_add_cancel, R.add_zero]

theorem chebT_eq_X_U_sub_U (n : Nat) (x : R) :
    eval (chebT (n + 2)) x = x * eval (chebU (n + 1)) x - eval (chebU n) x := by
  have h1 := chebU_eq_T_add_X_U (n + 1) x
  have h2 := chebU_rec n x
  have h3 : eval (chebT (n + 2)) x + x * eval (chebU (n + 1)) x =
            2 * x * eval (chebU (n + 1)) x - eval (chebU n) x := by rw [← h1, h2]
  have h4 := congrArg (fun t => t - x * eval (chebU (n + 1)) x) h3
  rw [R.sub_eq_add_neg (eval (chebT (n + 2)) x + _), R.add_assoc, R.add_neg_cancel, R.add_zero] at h4
  rw [h4, R.two_eq_one_add_one, R.add_mul, R.one_mul, R.add_mul,
      R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
      R.add_assoc (x * eval (chebU (n + 1)) x), R.add_assoc (x * eval (chebU (n + 1)) x),
      R.add_assoc (x * eval (chebU (n + 1)) x) (-eval (chebU n) x),
      R.add_comm (-eval (chebU n) x), ← R.add_assoc (x * eval (chebU (n + 1)) x) (-(x * eval (chebU (n + 1)) x)),
      R.add_neg_cancel, R.zero_add]

theorem chebT_eq_X_T_sub_U (n : Nat) (x : R) :
    eval (chebT (n + 2)) x = x * eval (chebT (n + 1)) x - (1 - x * x) * eval (chebU n) x := by
  rw [chebT_eq_X_U_sub_U n x, chebU_eq_T_add_X_U n x]
  rw [R.mul_add, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
      R.add_mul, R.one_mul, R.neg_mul, R.neg_add, R.neg_neg,
      R.mul_assoc x x (eval (chebU n) x), R.add_assoc, R.add_comm (-eval (chebU n) x)]

theorem cheb_pell (n : Nat) (x : R) :
    eval (chebT (n + 1)) x * eval (chebT (n + 1)) x +
    (1 - x * x) * (eval (chebU n) x * eval (chebU n) x) = 1 := by
  induction n with
  | zero =>
    simp only [chebT, chebU, eval, R.mul_zero, R.add_zero, R.zero_add, R.mul_one]
    rw [R.sub_eq_add_neg, R.add_comm (x * x), R.add_assoc, R.neg_add_cancel, R.add_zero]
  | succ k ih =>
    rw [chebT_eq_X_T_sub_U k x, chebU_eq_T_add_X_U k x]
    let T := eval (chebT (k + 1)) x
    let U := eval (chebU k) x
    let S := 1 - x * x
    change (x * T - S * U) * (x * T - S * U) + S * ((T + x * U) * (T + x * U)) = 1
    -- Expand:
    -- (xT - SU)^2 = x^2 T^2 - 2 x S T U + S^2 U^2
    -- S(T + xU)^2 = S T^2 + 2 x S T U + S x^2 U^2
    -- Sum = (x^2 + S) T^2 + S (S + x^2) U^2 = 1 * T^2 + S * 1 * U^2 = T^2 + S U^2 = 1!
    have hS : x * x + S = 1 := by
      dsimp [S]
      rw [R.sub_eq_add_neg, R.add_comm (1 : R), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have h1 : (x * T - S * U) * (x * T - S * U) =
        x * x * (T * T) + (-(x * S * T * U) + -(x * S * T * U)) + S * S * (U * U) := by
      rw [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.mul_add, R.mul_neg, R.neg_mul,
          R.neg_mul, R.mul_neg, R.neg_neg]
      have ha : x * T * (x * T) = x * x * (T * T) := by
        rw [R.mul_assoc, ← R.mul_assoc T x T, R.mul_comm T x, R.mul_assoc x T T, ← R.mul_assoc]
      have hb : S * U * (S * U) = S * S * (U * U) := by
        rw [R.mul_assoc, ← R.mul_assoc U S U, R.mul_comm U S, R.mul_assoc S U U, ← R.mul_assoc]
      have hc : x * T * (S * U) = x * S * T * U := by
        rw [R.mul_assoc, ← R.mul_assoc T S U, R.mul_comm T S, R.mul_assoc S T U, ← R.mul_assoc, ← R.mul_assoc]
      have hd : S * U * (x * T) = x * S * T * U := by
        rw [R.mul_comm (S * U) (x * T), hc]
      rw [ha, hb, hc, hd, R.add_assoc, R.add_assoc, ← R.add_assoc (-(x * S * T * U)) (-(x * S * T * U))]
    have h2 : S * ((T + x * U) * (T + x * U)) =
        S * (T * T) + (x * S * T * U + x * S * T * U) + S * (x * x) * (U * U) := by
      rw [R.add_mul, R.mul_add, R.mul_add, R.mul_add, R.mul_add, R.mul_add]
      have ha : S * (T * (x * U)) = x * S * T * U := by
        rw [← R.mul_assoc, ← R.mul_assoc, R.mul_assoc S T x, R.mul_comm T x, ← R.mul_assoc S x T, R.mul_comm S x]
      have hb : S * (x * U * T) = x * S * T * U := by
        rw [R.mul_comm (x * U) T, ha]
      have hc : S * (x * U * (x * U)) = S * (x * x) * (U * U) := by
        have hxu : x * U * (x * U) = x * x * (U * U) := by
          rw [R.mul_assoc, ← R.mul_assoc U x U, R.mul_comm U x, R.mul_assoc x U U, ← R.mul_assoc]
        rw [hxu, ← R.mul_assoc]
      rw [ha, hb, hc, R.add_assoc, R.add_assoc, ← R.add_assoc (x * S * T * U) (x * S * T * U)]
    rw [h1, h2]
    let P1 := x * x * (T * T)
    let P2 := S * (T * T)
    let Q1 := S * S * (U * U)
    let Q2 := S * (x * x) * (U * U)
    let M := x * S * T * U + x * S * T * U
    have hnegM : -(x * S * T * U) + -(x * S * T * U) = -M := (R.neg_add _ _).symm
    rw [hnegM]
    change P1 + -M + Q1 + (P2 + M + Q2) = 1
    have hrearr : P1 + -M + Q1 + (P2 + M + Q2) = (P1 + P2) + (Q1 + Q2) := by
      rw [R.add_assoc P1 (-M) Q1, R.add_assoc P1 (-M + Q1),
          R.add_comm (-M) Q1, R.add_assoc Q1 (-M),
          R.add_comm P2 M, R.add_assoc M P2 Q2, ← R.add_assoc (-M) M (P2 + Q2),
          R.neg_add_cancel, R.zero_add,
          R.add_comm P2 Q2, ← R.add_assoc Q1 Q2 P2, R.add_comm (Q1 + Q2) P2, ← R.add_assoc P1 P2]
    rw [hrearr]
    have hP : P1 + P2 = T * T := by
      dsimp [P1, P2]; rw [← R.add_mul, hS, R.one_mul]
    have hQ : Q1 + Q2 = S * (U * U) := by
      dsimp [Q1, Q2]; rw [← R.add_mul, ← R.mul_add, R.add_comm S (x * x), hS, R.mul_one]
    rw [hP, hQ]
    exact ih

theorem chebT_abs_le_one (n : Nat) {x : R} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    R.abs (eval (chebT n) x) ≤ 1 := by
  cases n with
  | zero =>
    simp only [chebT, eval, R.mul_zero, R.add_zero, R.abs_of_nonneg (R.le_of_lt R.zero_lt_one), R.le_refl]
  | succ k =>
    have h1x : 0 ≤ 1 - x * x := by
      have habs : R.abs x ≤ 1 := R.abs_le_iff.mpr ⟨hx1, hx2⟩
      have hsq : x * x ≤ 1 := by
        rw [← R.abs_sq]
        have h1 := R.mul_le_mul_of_nonneg_left habs (R.abs_nonneg x)
        rw [R.mul_one] at h1
        exact R.le_trans h1 habs
      have := R.add_le_add_right (R.neg_le_neg hsq) 1
      rwa [R.neg_add_cancel, R.add_comm (-(x * x)) 1] at this
    have hpell := cheb_pell k x
    have hsq_le : eval (chebT (k + 1)) x * eval (chebT (k + 1)) x ≤ 1 := by
      have hterm : 0 ≤ (1 - x * x) * (eval (chebU k) x * eval (chebU k) x) :=
        R.mul_nonneg h1x (R.sq_nonneg _)
      have h1 := R.add_le_add_right hterm (eval (chebT (k + 1)) x * eval (chebT (k + 1)) x)
      rwa [R.zero_add, R.add_comm _ (eval (chebT (k + 1)) x * eval (chebT (k + 1)) x), hpell] at h1
    -- |y| ≤ 1 from y^2 ≤ 1
    apply Classical.byContradiction
    intro hnot
    have hgt : 1 < R.abs (eval (chebT (k + 1)) x) := R.lt_iff_not_le.mpr hnot
    have h1 := R.mul_lt_mul_of_pos_right hgt (R.lt_trans R.zero_lt_one hgt)
    rw [R.one_mul, R.abs_sq] at h1
    exact R.lt_irrefl 1 (R.lt_trans hgt (R.lt_of_lt_of_le h1 hsq_le))

-- Product of linear factors over a finite list of roots
def linProd : List R → R → R
  | [], _ => 1
  | r :: rs, x => (x - r) * linProd rs x

theorem factor_list :
    ∀ (n : Nat) (p : RPoly), degLe p n →
    ∀ (rs : List R), rs.length = n →
    (∀ i j : Nat, (hi : i < rs.length) → (hj : j < rs.length) → i ≠ j → rs[i] ≠ rs[j]) →
    (∀ r ∈ rs, eval p r = 0) →
    ∃ c : R, ∀ x : R, eval p x = c * linProd rs x := by
  intro n
  induction n with
  | zero =>
    intro p hp rs hlen _ _
    cases rs with
    | nil => exact ⟨coeff p 0, fun x => by simp [linProd, R.mul_one, degLe_zero_const hp]⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro p hp rs hlen hinj hroots
    cases rs with
    | nil => simp at hlen
    | cons r0 rs' =>
      have hlen' : rs'.length = k := by simp at hlen; omega
      let q := divLinear r0 p
      have hq_deg : degLe q k := degLe_divLinear p r0 k hp
      have hr0 : eval p r0 = 0 := hroots r0 (List.Mem.head _)
      have hfac : ∀ x, eval p x = (x - r0) * eval q x := fun x => by
        have := eval_divLinear p r0 x; rwa [hr0, R.zero_add] at this
      have hinj' : ∀ i j : Nat, (hi : i < rs'.length) → (hj : j < rs'.length) → i ≠ j → rs'[i] ≠ rs'[j] := by
        intro i j hi hj hij
        have := hinj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
        exact this
      have hroots' : ∀ r ∈ rs', eval q r = 0 := by
        intro r hr
        have hpr := hroots r (List.Mem.tail _ hr)
        rw [hfac r] at hpr
        cases R.mul_eq_zero hpr with
        | inl hsub =>
          exfalso
          have hreq : r = r0 := by
            have := congrArg (fun t => t + r0) hsub
            rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at this
          -- r is in rs', so r = rs'[i] for some i, contradicting hinj (i+1) 0
          obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
          have hne := hinj (i + 1) 0 (by simp; omega) (by simp) (by omega)
          exact hne (by simp [hri, hreq])
        | inr hq0 => exact hq0
      obtain ⟨c, hc⟩ := ih q hq_deg rs' hlen' hinj' hroots'
      refine ⟨c, fun x => ?_⟩
      simp only [linProd]
      rw [hfac x, hc x, ← R.mul_assoc, R.mul_comm (x - r0) c, R.mul_assoc]

-- Sign lemma for linProd when rs is sorted and x lies between rs[j-1] and rs[j]
theorem linProd_pos_of_gt (rs : List R) (x : R) (hgt : ∀ r ∈ rs, r < x) :
    0 < linProd rs x := by
  induction rs with
  | nil => exact R.zero_lt_one
  | cons r rs' ih =>
    simp only [linProd]
    have h1 : 0 < x - r := by
      have := R.add_lt_add_right (hgt r (List.Mem.head _)) (-r); rwa [R.add_neg_cancel] at this
    exact R.mul_pos h1 (ih (fun y hy => hgt y (List.Mem.tail _ hy)))

theorem linProd_sign_of_split :
    ∀ (rs : List R) (k : Nat) (x : R),
    (∀ i : Nat, (hi : i < rs.length) → i < k → rs[i] < x) →
    (∀ i : Nat, (hi : i < rs.length) → k ≤ i → x < rs[i]) →
    0 < R.pow (-1) (rs.length - k) * linProd rs x := by
  intro rs
  induction rs with
  | nil =>
    intro k x _ _
    simp [linProd, R.pow, R.mul_one, R.zero_lt_one]
  | cons r rs' ih =>
    intro k x hlt hgt
    cases k with
    | zero =>
      -- All elements are > x, so rs.length - 0 = rs'.length + 1
      have hr : x < r := hgt 0 (by simp) (by omega)
      have hneg : 0 < -(x - r) := by
        have h1 : 0 < r - x := by have := R.add_lt_add_right hr (-x); rwa [R.add_neg_cancel] at this
        have h2 : -(x - r) = r - x := by rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
        rwa [h2]
      have ih' := ih 0 x (fun i _ hi => by omega) (fun i hi _ => hgt (i + 1) (by simp; omega) (by omega))
      simp only [List.length_cons, Nat.sub_zero, R.pow_succ, linProd]
      -- (-1)^len * (-1) * ((x - r) * linProd rs' x) = (-(x - r)) * ((-1)^len * linProd rs' x) > 0
      have heq : R.pow (-1) rs'.length * (-1) * ((x - r) * linProd rs' x) =
                 (-(x - r)) * (R.pow (-1) rs'.length * linProd rs' x) := by
        rw [R.mul_neg, R.mul_one, R.neg_mul, ← R.mul_assoc, R.mul_comm (R.pow (-1) rs'.length) (x - r),
            R.mul_assoc (x - r), ← R.neg_mul]
      rw [heq]
      exact R.mul_pos hneg ih'
    | succ k' =>
      -- r < x, and rs' splits at k'
      have hr : r < x := hlt 0 (by simp) (by omega)
      have hpos : 0 < x - r := by have := R.add_lt_add_right hr (-r); rwa [R.add_neg_cancel] at this
      have ih' := ih k' x
        (fun i hi hik => hlt (i + 1) (by simp; omega) (by omega))
        (fun i hi hik => hgt (i + 1) (by simp; omega) (by omega))
      simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, linProd]
      have heq : R.pow (-1) (rs'.length - k') * ((x - r) * linProd rs' x) =
                 (x - r) * (R.pow (-1) (rs'.length - k') * linProd rs' x) := by
        rw [← R.mul_assoc, R.mul_comm (R.pow (-1) (rs'.length - k')) (x - r), R.mul_assoc]
      rw [heq]
      exact R.mul_pos hpos ih'

-- Helper: neg_one_pow_sq = 1 and sign matching
theorem neg_one_pow_sq (k : Nat) : R.pow (-1) k * R.pow (-1) k = 1 := by
  induction k with
  | zero => simp [R.pow, R.mul_one]
  | succ m ih =>
    simp only [R.pow_succ]
    rw [R.mul_neg, R.mul_one, R.neg_mul, R.mul_neg, R.neg_neg, ih]

theorem eq_neg_one_pow_of_sq_one_and_pos {y : R} {k : Nat}
    (hsq : y * y = 1) (hpos : 0 < R.pow (-1) k * y) : y = R.pow (-1) k := by
  have h1 : (y - R.pow (-1) k) * (y + R.pow (-1) k) = 0 := by
    rw [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.mul_add, R.neg_mul, R.neg_mul,
        hsq, neg_one_pow_sq k, R.mul_comm (R.pow (-1) k) y,
        R.add_assoc (1 : R), ← R.add_assoc (y * R.pow (-1) k) (-(y * R.pow (-1) k)),
        R.add_neg_cancel, R.zero_add, R.add_neg_cancel]
  cases R.mul_eq_zero h1 with
  | inl hsub =>
    have := congrArg (fun t => t + R.pow (-1) k) hsub
    rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at this
  | inr hadd =>
    exfalso
    have hy : y = -R.pow (-1) k := by
      have := congrArg (fun t => t - R.pow (-1) k) hadd
      rwa [R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero, R.sub_eq_add_neg, R.zero_add] at this
    rw [hy, R.mul_neg, neg_one_pow_sq k] at hpos
    have h10 : (1 : R) < 0 := by
      have := R.add_lt_add_right hpos 1; rwa [R.zero_add, R.neg_add_cancel] at this
    exact R.lt_irrefl 0 (R.lt_trans R.zero_lt_one h10)

-- Alternating extrema of chebT d (d ≥ 1) via induction on d!
theorem chebT_extrema (d : Nat) (hd : 1 ≤ d) :
    ∃ s : Fin (d + 1) → R,
      (∀ i j : Fin (d + 1), i.val < j.val → s i < s j) ∧
      s ⟨0, by omega⟩ = -1 ∧
      s ⟨d, by omega⟩ = 1 ∧
      (∀ j : Fin (d + 1), eval (chebT d) (s j) = R.pow (-1) (d - j.val)) ∧
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → eval (chebU (d - 1)) (s j) = 0) := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- d = 1: s 0 = -1, s 1 = 1
      let s : Fin 2 → R := fun i => if i.val = 0 then -1 else 1
      refine ⟨s, ?_, rfl, rfl, ?_, fun j hj1 hj2 => by omega⟩
      · intro i j hij
        have hi : i.val = 0 := by omega
        have hj : j.val = 1 := by omega
        simp only [s, hi, hj, ite_true]
        have hneg1 : (-1 : R) < 0 := by
          have := R.add_lt_add_right R.zero_lt_one (-1); rwa [R.zero_add, R.add_neg_cancel] at this
        exact R.lt_trans hneg1 R.zero_lt_one
      · intro j
        by_cases hj : j.val = 0
        · simp only [s, hj, ite_true, Nat.sub_zero]; exact chebT_neg_one 1
        · have hj1 : j.val = 1 := by omega
          simp only [s, hj1, Nat.sub_self]; exact chebT_one 1
    | succ m =>
      -- d = m + 2, induction hypothesis for m + 1 ≥ 1
      obtain ⟨s, hinc, hs0, hsd, hT, hU⟩ := ih (by omega)
      -- At s 0, s 1, ..., s (m+1), chebU (m+1) alternates sign:
      -- R.pow (-1) (m + 1 - j) * eval (chebU (m + 1)) (s j) > 0!
      have hUsign : ∀ j : Fin (m + 2), 0 < R.pow (-1) (m + 1 - j.val) * eval (chebU (m + 1)) (s j) := by
        intro j
        by_cases hj0 : j.val = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hjeq, hs0, chebU_neg_one (m + 1)]
          dsimp only
          rw [Nat.sub_zero, ← R.mul_assoc, neg_one_pow_sq, R.one_mul]
          exact R.ofNat_pos (by omega)
        · by_cases hjd : j.val = m + 1
          · have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext hjd
            rw [hjeq, hsd, chebU_one (m + 1)]
            dsimp only
            rw [Nat.sub_self, R.pow_zero, R.one_mul]
            exact R.ofNat_pos (by omega)
          · have hUj : eval (chebU m) (s j) = 0 := hU j (by omega) (by omega)
            rw [chebU_eq_T_add_X_U m (s j), hUj, R.mul_zero, R.add_zero, hT j, neg_one_pow_sq]
            exact R.zero_lt_one
      -- By IVT on each interval (s j, s (j + 1)) for j = 0, ..., m, chebU (m + 1) has a root r_j!
      have hroot_ex : ∀ j : Fin (m + 1), ∃ r : R,
          s ⟨j.val, by omega⟩ < r ∧ r < s ⟨j.val + 1, by omega⟩ ∧ eval (chebU (m + 1)) r = 0 := by
        intro j
        have hlt_s : s ⟨j.val, by omega⟩ < s ⟨j.val + 1, by omega⟩ := hinc _ _ (by dsimp; omega)
        have ha := hUsign ⟨j.val, by omega⟩
        have hb := hUsign ⟨j.val + 1, by omega⟩
        -- Notice R.pow (-1) (m + 1 - j) = - R.pow (-1) (m + 1 - (j + 1))!
        have hsub : m + 1 - j.val = (m + 1 - (j.val + 1)) + 1 := by omega
        -- Multiply chebU (m+1) by R.pow (-1) (m + 1 - (j.val + 1)): negative at s j, positive at s (j+1)!
        let sig := R.pow (-1) (m + 1 - (j.val + 1))
        let p := scale sig (chebU (m + 1))
        have hpa : eval p (s ⟨j.val, by omega⟩) < 0 := by
          rw [eval_scale]
          rw [hsub, R.pow_succ, R.mul_neg, R.mul_one, R.neg_mul] at ha
          have := R.add_lt_add_right ha (sig * eval (chebU (m + 1)) (s ⟨j.val, by omega⟩))
          rwa [R.zero_add, R.neg_add_cancel] at this
        have hpb : 0 < eval p (s ⟨j.val + 1, by omega⟩) := by
          rw [eval_scale]; exact hb
        obtain ⟨r, hr1, hr2, hpr⟩ := poly_ivt p hlt_s hpa hpb
        rw [eval_scale] at hpr
        cases R.mul_eq_zero hpr with
        | inl hsig0 =>
          exfalso
          have := congrArg (fun t => t * sig) hsig0
          rw [R.zero_mul, neg_one_pow_sq] at this
          exact R.zero_ne_one this.symm
        | inr hU0 => exact ⟨r, hr1, hr2, hU0⟩
      -- Define s' : Fin (m + 3) → R with s' 0 = -1, s' (j+1) = r_j, s' (m+2) = 1
      let rfn : Fin (m + 1) → R := fun j => Classical.choose (hroot_ex j)
      have hr_spec : ∀ j : Fin (m + 1),
          s ⟨j.val, by omega⟩ < rfn j ∧ rfn j < s ⟨j.val + 1, by omega⟩ ∧ eval (chebU (m + 1)) (rfn j) = 0 :=
        fun j => Classical.choose_spec (hroot_ex j)
      let s' : Fin (m + 3) → R := fun i =>
        if h0 : i.val = 0 then -1
        else if hlast : i.val = m + 2 then 1
        else rfn ⟨i.val - 1, by omega⟩
      -- List of roots of chebU m: rs = [s 1, s 2, ..., s m]
      let rs : List R := List.ofFn (fun i : Fin m => s ⟨i.val + 1, by omega⟩)
      have hrs_len : rs.length = m := List.length_ofFn
      have hrs_get : ∀ i : Nat, (hi : i < rs.length) → rs[i] = s ⟨i + 1, by omega⟩ := fun i hi => by
        simp [rs]
      have hrs_inj : ∀ i j : Nat, (hi : i < rs.length) → (hj : j < rs.length) → i ≠ j → rs[i] ≠ rs[j] := by
        intro i j hi hj hij heq
        rw [hrs_get i hi, hrs_get j hj] at heq
        cases Nat.lt_or_gt_of_ne hij with
        | inl hlt => exact R.lt_irrefl _ (heq ▸ hinc ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩ (by dsimp; omega))
        | inr hgt => exact R.lt_irrefl _ (heq ▸ hinc ⟨j + 1, by omega⟩ ⟨i + 1, by omega⟩ (by dsimp; omega))
      have hrs_roots : ∀ r ∈ rs, eval (chebU m) r = 0 := by
        intro r hr
        obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
        rw [← hri, hrs_get i hi]
        exact hU ⟨i + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      obtain ⟨c, hc⟩ := factor_list m (chebU m) (chebU_degLe m) rs hrs_len hrs_inj hrs_roots
      -- c > 0 because eval (chebU m) 1 = m + 1 > 0 and linProd rs 1 > 0
      have hc_pos : 0 < c := by
        have h1pos : 0 < eval (chebU m) 1 := by rw [chebU_one m]; exact R.ofNat_pos (by omega)
        have hlp_pos : 0 < linProd rs 1 := linProd_pos_of_gt rs 1 (fun r hr => by
          obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
          rw [← hri, hrs_get i hi, ← hsd]
          exact hinc ⟨i + 1, by omega⟩ ⟨m + 1, by omega⟩ (by dsimp; omega))
        rw [hc 1] at h1pos
        apply Classical.byContradiction
        intro hnot
        have hcle : c ≤ 0 := Classical.byContradiction (fun h => hnot (R.lt_iff_not_le.mpr h))
        have hneg : 0 ≤ (-c) * linProd rs 1 := R.mul_nonneg (by have := R.neg_le_neg hcle; rwa [R.neg_zero] at this) (R.le_of_lt hlp_pos)
        rw [R.neg_mul] at hneg
        have hle0 : c * linProd rs 1 ≤ 0 := by have := R.neg_le_neg hneg; rwa [R.neg_neg, R.neg_zero] at this
        exact R.lt_irrefl 0 (R.lt_of_lt_of_le h1pos hle0)
      -- Now prove the 5 properties of s'!
      refine ⟨s', ?_, ?_, ?_, ?_, ?_⟩
      · -- Strictly increasing
        intro i j hij
        by_cases hi0 : i.val = 0
        · simp only [s', hi0, dite_true]
          by_cases hjlast : j.val = m + 2
          · simp only [hjlast, show ¬ (m + 2 = 0) by omega, dite_false, dite_true]
            have hneg1 : (-1 : R) < 0 := by have := R.add_lt_add_right R.zero_lt_one (-1); rwa [R.zero_add, R.add_neg_cancel] at this
            exact R.lt_trans hneg1 R.zero_lt_one
          · have hjne0 : j.val ≠ 0 := by omega
            simp only [hjne0, hjlast, dite_false]
            have h1 := (hr_spec ⟨j.val - 1, by omega⟩).1
            rw [← hs0]
            by_cases hjm : j.val - 1 = 0
            · have heq : (⟨j.val - 1, by omega⟩ : Fin (m + 2)) = ⟨0, by omega⟩ := Fin.ext hjm
              rwa [heq] at h1
            · exact R.lt_trans (hinc ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega)) h1
        · by_cases hjlast : j.val = m + 2
          · have hilast : i.val ≠ m + 2 := by omega
            simp only [s', hi0, hilast, hjlast, show ¬ (m + 2 = 0) by omega, dite_false, dite_true]
            have h2 := (hr_spec ⟨i.val - 1, by omega⟩).2.1
            rw [← hsd]
            by_cases him : i.val - 1 + 1 = m + 1
            · have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ := Fin.ext him
              rwa [heq] at h2
            · exact R.lt_trans h2 (hinc ⟨i.val - 1 + 1, by omega⟩ ⟨m + 1, by omega⟩ (by dsimp; omega))
          · have hilast : i.val ≠ m + 2 := by omega
            have hj0 : j.val ≠ 0 := by omega
            simp only [s', hi0, hilast, hj0, hjlast, dite_false]
            have h1 := (hr_spec ⟨i.val - 1, by omega⟩).2.1
            have h2 := (hr_spec ⟨j.val - 1, by omega⟩).1
            by_cases heq : i.val - 1 + 1 = j.val - 1
            · have hf : (⟨i.val - 1 + 1, by omega⟩ : Fin (m + 2)) = ⟨j.val - 1, by omega⟩ := Fin.ext heq
              rw [hf] at h1; exact R.lt_trans h1 h2
            · exact R.lt_trans h1 (R.lt_trans (hinc ⟨i.val - 1 + 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by dsimp; omega)) h2)
      · simp [s']
      · simp [s']
      · -- Values of chebT (m + 2) at s' j
        intro j
        by_cases hj0 : j.val = 0
        · simp only [s', hj0, dite_true, Nat.sub_zero]; exact chebT_neg_one (m + 2)
        · by_cases hjlast : j.val = m + 2
          · simp only [s', hjlast, dite_true, Nat.sub_self]; exact chebT_one (m + 2)
          · simp only [s', hj0, hjlast, dite_false]
            let idx : Fin (m + 1) := ⟨j.val - 1, by omega⟩
            let r := rfn idx
            have hr1 := (hr_spec idx).1
            have hr2 := (hr_spec idx).2.1
            have hrU := (hr_spec idx).2.2
            -- T_{m+2}(r)^2 = 1 by Pell identity
            have hsq : eval (chebT (m + 2)) r * eval (chebT (m + 2)) r = 1 := by
              have hp := cheb_pell (m + 1) r
              rw [hrU, R.mul_zero, R.mul_zero, R.add_zero] at hp
              exact hp
            -- T_{m+2}(r) = -U_m(r) by chebT_eq_X_U_sub_U
            have hTU : eval (chebT (m + 2)) r = -eval (chebU m) r := by
              rw [chebT_eq_X_U_sub_U m r, hrU, R.mul_zero, R.sub_eq_add_neg, R.zero_add]
            -- Sign of U_m(r) via linProd_sign_of_split at k = idx.val!
            have hsign_lp := linProd_sign_of_split rs idx.val r
              (fun i hi hik => by
                rw [hrs_get i hi]
                by_cases heq : i + 1 = idx.val
                · have hf : (⟨i + 1, by omega⟩ : Fin (m + 2)) = ⟨idx.val, by omega⟩ := Fin.ext heq
                  rw [hf]; exact hr1
                · exact R.lt_trans (hinc ⟨i + 1, by omega⟩ ⟨idx.val, by omega⟩ (by dsimp; omega)) hr1)
              (fun i hi hik => by
                rw [hrs_get i hi]
                by_cases heq : i + 1 = idx.val + 1
                · have hf : (⟨i + 1, by omega⟩ : Fin (m + 2)) = ⟨idx.val + 1, by omega⟩ := Fin.ext heq
                  rw [hf]; exact hr2
                · exact R.lt_trans hr2 (hinc ⟨idx.val + 1, by omega⟩ ⟨i + 1, by omega⟩ (by dsimp; omega)))
            rw [hrs_len] at hsign_lp
            have hsign_U : 0 < R.pow (-1) (m - idx.val) * eval (chebU m) r := by
              rw [hc r]
              have heq : R.pow (-1) (m - idx.val) * (c * linProd rs r) =
                         c * (R.pow (-1) (m - idx.val) * linProd rs r) := by
                rw [← R.mul_assoc, R.mul_comm (R.pow (-1) (m - idx.val)) c, R.mul_assoc]
              rw [heq]; exact R.mul_pos hc_pos hsign_lp
            have hsub_eq : m + 2 - j.val = (m - idx.val) + 1 := by dsimp [idx]; omega
            have hsign_T : 0 < R.pow (-1) (m + 2 - j.val) * eval (chebT (m + 2)) r := by
              rw [hsub_eq, hTU, R.pow_succ, R.mul_neg, R.mul_neg, R.mul_one, R.neg_mul, R.neg_neg]
              exact hsign_U
            exact eq_neg_one_pow_of_sq_one_and_pos hsq hsign_T
      · -- Roots of chebU (m + 1) at interior s' j
        intro j hj1 hj2
        have hj0 : j.val ≠ 0 := by omega
        have hjlast : j.val ≠ m + 2 := by omega
        simp only [s', hj0, hjlast, dite_false]
        exact (hr_spec ⟨j.val - 1, by omega⟩).2.2

-- Endpoint Markov Inequality: |q'(1)| ≤ d^2 * B for deg q ≤ d and |q| ≤ B on [-1, 1]
theorem markov_endpoint (d : Nat) (hd : 1 ≤ d) (q : RPoly) (hq_deg : degLe q d)
    (B : R) (hB0 : 0 ≤ B) (hB : ∀ x : R, -1 ≤ x → x ≤ 1 → R.abs (eval q x) ≤ B) :
    R.abs (eval (deriv q) 1) ≤ R.ofNat (d * d) * B := by
  -- Helper: prove q'(1) ≤ d^2 * B (apply to q and neg q)
  suffices hpos : ∀ p : RPoly, degLe p d → (∀ x : R, -1 ≤ x → x ≤ 1 → R.abs (eval p x) ≤ B) →
      eval (deriv p) 1 ≤ R.ofNat (d * d) * B by
    rw [R.abs_le_iff]
    refine ⟨?_, hpos q hq_deg hB⟩
    have hneg := hpos (neg q) (degLe_neg hq_deg) (fun x h1 h2 => by rw [eval_neg, R.abs_neg]; exact hB x h1 h2)
    rw [eval_deriv_neg] at hneg
    have := R.neg_le_neg hneg; rwa [R.neg_neg] at this
  intro p hp_deg hpB
  apply Classical.byContradiction
  intro hnot
  have hgt : R.ofNat (d * d) * B < eval (deriv p) 1 := R.lt_iff_not_le.mpr hnot
  have hdd_pos : (0 : R) < R.ofNat (d * d) := R.ofNat_pos (Nat.mul_pos hd hd)
  have hp'_pos : 0 < eval (deriv p) 1 := R.lt_of_le_of_lt (R.mul_nonneg (R.le_of_lt hdd_pos) hB0) hgt
  have hp'_ne : eval (deriv p) 1 ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hp'_pos)
  let lam : R := R.ofNat (d * d) / eval (deriv p) 1
  have hlam_pos : 0 < lam := R.mul_pos hdd_pos (R.inv_pos hp'_pos)
  have hlam_B_lt : lam * B < 1 := by
    have h1 := R.mul_lt_mul_of_pos_right hgt (R.inv_pos hp'_pos)
    rw [R.mul_inv_cancel _ hp'_ne, R.mul_comm (R.ofNat (d * d)) B, R.mul_assoc, R.mul_comm B] at h1
    exact h1
  -- Consider h(x) = T_d(x) - lam * p(x)
  let h : RPoly := sub (chebT d) (scale lam p)
  have hh_deg : degLe h d := degLe_sub (chebT_degLe d) (degLe_scale lam hp_deg)
  -- h'(1) = d^2 - lam * p'(1) = 0!
  have hh'_one : eval (deriv h) 1 = 0 := by
    simp only [h, eval_deriv_sub, eval_deriv_scale, chebT_deriv_one d]
    dsimp [lam]
    rw [R.mul_div_cancel hp'_ne, R.sub_self]
  -- At the d + 1 alternating extrema s 0 < s 1 < ... < s d of T_d:
  -- (-1)^(d - j) * h(s j) = 1 - (-1)^(d - j) * lam * p(s j) ≥ 1 - lam * B > 0!
  obtain ⟨s, hinc, hs0, hsd, hT, _⟩ := chebT_extrema d hd
  have hh_sign : ∀ j : Fin (d + 1), 0 < R.pow (-1) (d - j.val) * eval h (s j) := by
    intro j
    have hs_ge : -1 ≤ s j := by
      by_cases hj : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj; rw [this, hs0]; exact R.le_refl _
      · rw [← hs0]; exact R.le_of_lt (hinc ⟨0, by omega⟩ j (by dsimp; omega))
    have hs_le : s j ≤ 1 := by
      by_cases hj : j.val = d
      · have : j = ⟨d, by omega⟩ := Fin.ext hj; rw [this, hsd]; exact R.le_refl _
      · rw [← hsd]; exact R.le_of_lt (hinc j ⟨d, by omega⟩ (by dsimp; omega))
    have hlp : R.abs (R.pow (-1) (d - j.val) * (lam * eval p (s j))) < 1 := by
      rw [R.abs_mul, R.abs_mul]
      have habs1 : R.abs (R.pow (-1) (d - j.val)) = 1 := by
        have hsq : R.abs (R.pow (-1) (d - j.val)) * R.abs (R.pow (-1) (d - j.val)) = 1 := by
          rw [R.abs_sq, neg_one_pow_sq]
        have := R.sqrt_sq (R.abs_nonneg (R.pow (-1) (d - j.val)))
        rw [hsq] at this
        have h1sq : (1 : R) * 1 = 1 := R.mul_one 1
        have hsq1 := R.sqrt_sq (R.le_of_lt R.zero_lt_one)
        rw [h1sq] at hsq1
        rw [← this, hsq1]
      rw [habs1, R.one_mul, R.abs_of_nonneg (R.le_of_lt hlam_pos)]
      exact R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_left (hpB (s j) hs_ge hs_le) (R.le_of_lt hlam_pos)) hlam_B_lt
    simp only [h, eval_sub, eval_scale, R.sub_eq_add_neg, R.mul_add, R.mul_neg, hT j, neg_one_pow_sq]
    have hlt1 : R.pow (-1) (d - j.val) * (lam * eval p (s j)) < 1 :=
      R.lt_of_le_of_lt (R.abs_le_iff.mp (R.le_refl _)).2 hlp
    have := R.add_lt_add_right hlt1 (-(R.pow (-1) (d - j.val) * (lam * eval p (s j))))
    rwa [R.add_neg_cancel] at this
  -- By IVT on each (s j, s (j + 1)) for j = 0, ..., d - 1, h has d distinct roots r_0 < ... < r_{d-1} in (-1, 1)!
  have hroot_ex : ∀ j : Fin d, ∃ r : R,
      s ⟨j.val, by omega⟩ < r ∧ r < s ⟨j.val + 1, by omega⟩ ∧ eval h r = 0 := by
    intro j
    have hlt_s : s ⟨j.val, by omega⟩ < s ⟨j.val + 1, by omega⟩ := hinc _ _ (by dsimp; omega)
    have ha := hh_sign ⟨j.val, by omega⟩
    have hb := hh_sign ⟨j.val + 1, by omega⟩
    have hsub : d - j.val = (d - (j.val + 1)) + 1 := by omega
    let sig := R.pow (-1) (d - (j.val + 1))
    let hscl := scale sig h
    have hpa : eval hscl (s ⟨j.val, by omega⟩) < 0 := by
      rw [eval_scale]
      rw [hsub, R.pow_succ, R.mul_neg, R.mul_one, R.neg_mul] at ha
      have := R.add_lt_add_right ha (sig * eval h (s ⟨j.val, by omega⟩))
      rwa [R.zero_add, R.neg_add_cancel] at this
    have hpb : 0 < eval hscl (s ⟨j.val + 1, by omega⟩) := by rw [eval_scale]; exact hb
    obtain ⟨r, hr1, hr2, hpr⟩ := poly_ivt hscl hlt_s hpa hpb
    rw [eval_scale] at hpr
    cases R.mul_eq_zero hpr with
    | inl hsig0 =>
      exfalso
      have := congrArg (fun t => t * sig) hsig0
      rw [R.zero_mul, neg_one_pow_sq] at this
      exact R.zero_ne_one this.symm
    | inr hh0 => exact ⟨r, hr1, hr2, hh0⟩
  let rfn : Fin d → R := fun j => Classical.choose (hroot_ex j)
  have hr_spec : ∀ j : Fin d,
      s ⟨j.val, by omega⟩ < rfn j ∧ rfn j < s ⟨j.val + 1, by omega⟩ ∧ eval h (rfn j) = 0 :=
    fun j => Classical.choose_spec (hroot_ex j)
  -- rfn is strictly increasing and every rfn j < 1!
  have hr_inc : ∀ i j : Fin d, i.val < j.val → rfn i < rfn j := by
    intro i j hij
    have h1 := (hr_spec i).2.1
    have h2 := (hr_spec j).1
    by_cases heq : i.val + 1 = j.val
    · have hf : (⟨i.val + 1, by omega⟩ : Fin (d + 1)) = ⟨j.val, by omega⟩ := Fin.ext heq
      rw [hf] at h1; exact R.lt_trans h1 h2
    · exact R.lt_trans h1 (R.lt_trans (hinc ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ (by dsimp; omega)) h2)
  have hr_lt1 : ∀ j : Fin d, rfn j < 1 := by
    intro j
    have h1 := (hr_spec j).2.1
    rw [← hsd]
    by_cases heq : j.val + 1 = d
    · have hf : (⟨j.val + 1, by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ := Fin.ext heq
      rwa [hf] at h1
    · exact R.lt_trans h1 (hinc ⟨j.val + 1, by omega⟩ ⟨d, by omega⟩ (by dsimp; omega))
  -- By Rolle's theorem on each (rfn j, rfn (j + 1)) for j = 0, ..., d - 2, deriv h has d - 1 roots c_j < 1!
  have hrolle_ex : ∀ j : Fin (d - 1), ∃ c : R,
      rfn ⟨j.val, by omega⟩ < c ∧ c < rfn ⟨j.val + 1, by omega⟩ ∧ eval (deriv h) c = 0 := by
    intro j
    exact poly_rolle h (hr_inc ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp; omega))
      (hr_spec ⟨j.val, by omega⟩).2.2 (hr_spec ⟨j.val + 1, by omega⟩).2.2
  let cfn : Fin (d - 1) → R := fun j => Classical.choose (hrolle_ex j)
  have hc_spec : ∀ j : Fin (d - 1),
      rfn ⟨j.val, by omega⟩ < cfn j ∧ cfn j < rfn ⟨j.val + 1, by omega⟩ ∧ eval (deriv h) (cfn j) = 0 :=
    fun j => Classical.choose_spec (hrolle_ex j)
  -- Collect d distinct roots of deriv h: c_0, ..., c_{d-2}, and 1!
  let droots : Fin ((d - 1) + 1) → R := fun i =>
    if hi : i.val < d - 1 then cfn ⟨i.val, hi⟩ else 1
  have hd_inc : ∀ i j : Fin ((d - 1) + 1), i.val < j.val → droots i < droots j := by
    intro i j hij
    by_cases hj : j.val < d - 1
    · have hi : i.val < d - 1 := by omega
      simp only [droots, hi, hj, dite_true]
      have h1 := (hc_spec ⟨i.val, hi⟩).2.1
      have h2 := (hc_spec ⟨j.val, hj⟩).1
      by_cases heq : i.val + 1 = j.val
      · have hf : (⟨i.val + 1, by omega⟩ : Fin d) = ⟨j.val, by omega⟩ := Fin.ext heq
        rw [hf] at h1; exact R.lt_trans h1 h2
      · exact R.lt_trans h1 (R.lt_trans (hr_inc ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ (by dsimp; omega)) h2)
    · have hi : i.val < d - 1 := by omega
      simp only [droots, hi, hj, dite_true, dite_false]
      exact R.lt_trans (hc_spec ⟨i.val, hi⟩).2.1 (hr_lt1 ⟨i.val + 1, by omega⟩)
  have hd_inj : ∀ i j : Fin ((d - 1) + 1), i ≠ j → droots i ≠ droots j := by
    intro i j hij heq
    cases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with
    | inl hlt => exact R.lt_irrefl _ (heq ▸ hd_inc i j hlt)
    | inr hgt => exact R.lt_irrefl _ (heq ▸ hd_inc j i hgt)
  have hd_roots : ∀ i : Fin ((d - 1) + 1), eval (deriv h) (droots i) = 0 := by
    intro i
    by_cases hi : i.val < d - 1
    · simp only [droots, hi, dite_true]; exact (hc_spec ⟨i.val, hi⟩).2.2
    · simp only [droots, hi, dite_false]; exact hh'_one
  have hdeg_dh : degLe (deriv h) (d - 1) := by
    have hdeq : d = (d - 1) + 1 := by omega
    rw [hdeq] at hh_deg
    exact degLe_deriv hh_deg
  -- By root_count_bound, deriv h ≡ 0!
  have hdh_zero : ∀ x : R, eval (deriv h) x = 0 :=
    root_count_bound (d - 1) (deriv h) hdeg_dh droots hd_inj hd_roots
  -- Wait: if deriv h ≡ 0, then h is constant! (Specifically h(s 0) = h(s 1)!)
  -- Even simpler: if h(rfn 0) = 0 and h(s 0) ≠ 0, apply poly_rolle? No, h(s 0) ≠ h(s 1) since they have opposite signs!
  -- Wait: we know h(s 0) and h(s 1) have OPPOSITE SIGNS, so h(s 0) ≠ h(s 1), hence h - const (h(s 0)) has derivative 0!
  -- Better: if deriv h ≡ 0, then all coefficients of h of index ≥ 1 are 0!
  -- Let's prove: (∀ x, eval (deriv h) x = 0) → degLe h 0 (via h_const_of_deriv_zero)!
  -- Even simpler: apply poly_rolle to g(x) = (h(x) - h(s 0)) * (s 1 - s 0) - (h(s 1) - h(s 0)) * (x - s 0) on [s 0, s 1]!
  -- Then g(s 0) = 0, g(s 1) = 0, so ∃ c, g'(c) = 0 => 0 * (s 1 - s 0) - (h(s 1) - h(s 0)) = 0 => h(s 1) = h(s 0)!
  let s0 := s ⟨0, by omega⟩
  let s1 := s ⟨1, by omega⟩
  have hs01 : s0 < s1 := hinc ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega)
  let g : RPoly := sub (scale (s1 - s0) (sub h [eval h s0]))
                       (scale (eval h s1 - eval h s0) (sub [0, 1] [s0]))
  have hg0 : eval g s0 = 0 := by
    simp only [g, eval_sub, eval_scale, eval, R.mul_zero, R.add_zero, R.zero_add, R.mul_one, R.sub_self, R.mul_zero]
  have hg1 : eval g s1 = 0 := by
    simp only [g, eval_sub, eval_scale, eval, R.mul_zero, R.add_zero, R.zero_add, R.mul_one]
    rw [R.mul_comm (s1 - s0) (eval h s1 - eval h s0), R.sub_self]
  obtain ⟨c, _, _, hgc⟩ := poly_rolle g hs01 hg0 hg1
  have hg'_eq : eval (deriv g) c = -(eval h s1 - eval h s0) := by
    simp only [g, eval_deriv_sub, eval_deriv_scale, hdh_zero c]
    have hdconst : ∀ k : R, eval (deriv [k]) c = 0 := fun _ => by simp [deriv, add, eval, R.mul_zero, R.add_zero]
    have hdX : eval (deriv [0, 1]) c = 1 := by simp [deriv, add, eval, R.mul_zero, R.add_zero]
    rw [hdconst, hdconst, hdX, R.sub_zero, R.sub_zero, R.mul_zero, R.mul_one, R.sub_eq_add_neg, R.zero_add]
  rw [hg'_eq] at hgc
  have hheq : eval h s1 = eval h s0 := by
    have h1 := congrArg (fun t => -t + eval h s0) hgc
    rw [R.neg_neg, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.neg_zero, R.zero_add] at h1
    exact h1
  -- Contradiction: hh_sign 0 and hh_sign 1 have opposite signs!
  have hsgn0 := hh_sign ⟨0, by omega⟩
  have hsgn1 := hh_sign ⟨1, by omega⟩
  change 0 < R.pow (-1) (d - 0) * eval h s0 at hsgn0
  change 0 < R.pow (-1) (d - 1) * eval h s1 at hsgn1
  rw [hheq] at hsgn1
  have hdeq : d - 0 = (d - 1) + 1 := by omega
  rw [hdeq, R.pow_succ, R.mul_neg, R.mul_one, R.neg_mul] at hsgn0
  have hsum := R.add_lt_add_right hsgn0 (R.pow (-1) (d - 1) * eval h s0)
  rw [R.zero_add, R.neg_add_cancel] at hsum
  exact R.lt_irrefl 0 (R.lt_trans hsgn1 hsum)

-- Global Markov Inequality on [-1, 1]: |q'(x0)| ≤ 2 * d^2 * B
theorem markov_interval_neg1_1 (d : Nat) (hd : 1 ≤ d) (q : RPoly) (hq_deg : degLe q d)
    (B : R) (hB0 : 0 ≤ B) (hB : ∀ x : R, -1 ≤ x → x ≤ 1 → R.abs (eval q x) ≤ B)
    (x0 : R) (hx1 : -1 ≤ x0) (hx2 : x0 ≤ 1) :
    R.abs (eval (deriv q) x0) ≤ R.ofNat (2 * d * d) * B := by
  have h2dd : R.ofNat (2 * d * d) = 2 * R.ofNat (d * d) := by
    rw [Nat.mul_assoc, R.ofNat_mul 2 (d * d)]; rfl
  have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.two_pos)
  rw [h2dd, R.mul_assoc]
  cases R.le_total 0 x0 with
  | inl hx0_nn =>
    -- Rescale [-1, x0] to [-1, 1]: lin(u) = (x0 - 1)/2 + ((x0 + 1)/2) * u
    let a := (x0 - 1) / 2
    let b := (x0 + 1) / 2
    let lin : RPoly := [a, b]
    let qt : RPoly := comp q lin
    have hlin_deg : degLe lin 1 := fun k hk => by
      cases k with | zero => omega | succ k => cases k with | zero => omega | succ _ => rfl
    have hqt_deg : degLe qt d := by
      have := degLe_comp hq_deg hlin_deg; rwa [Nat.mul_one] at this
    have hb_ge_half : (1 : R) / 2 ≤ b := by
      have h1 : (1 : R) ≤ x0 + 1 := by
        have := R.add_le_add_right hx0_nn 1; rwa [R.zero_add] at this
      exact R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos R.two_pos))
    have hb_pos : 0 < b := R.lt_of_lt_of_le (R.half_pos R.zero_lt_one) hb_ge_half
    have hlin_eval : ∀ u : R, eval lin u = a + b * u := fun u => by
      simp only [lin, eval, R.mul_zero, R.add_zero, R.mul_comm u b]
    have hlin_one : eval lin 1 = x0 := by
      rw [hlin_eval 1, R.mul_one]
      dsimp [a, b]
      change (x0 - 1) * R.inv 2 + (x0 + 1) * R.inv 2 = x0
      rw [← R.add_mul, R.sub_eq_add_neg, R.add_assoc x0 (-1), ← R.add_assoc (-1) x0 1,
          R.add_comm (-1) x0, R.add_assoc x0 (-1) 1, R.neg_add_cancel, R.add_zero,
          R.add_mul]
      exact R.add_halves x0
    have hlin_neg1 : eval lin (-1) = -1 := by
      rw [hlin_eval (-1), R.mul_neg, R.mul_one]
      dsimp [a, b]
      change (x0 - 1) * R.inv 2 + -((x0 + 1) * R.inv 2) = -1
      rw [← R.neg_mul, ← R.add_mul, R.sub_eq_add_neg, R.neg_add,
          R.add_assoc x0 (-1), R.add_comm (-1) (-x0 + -1), R.add_assoc (-x0) (-1) (-1),
          ← R.add_assoc x0 (-x0), R.add_neg_cancel, R.zero_add, R.add_mul]
      exact R.add_halves (-1)
    have hqt_B : ∀ u : R, -1 ≤ u → u ≤ 1 → R.abs (eval qt u) ≤ B := fun u hu1 hu2 => by
      rw [eval_comp]
      apply hB
      · have h1 := R.mul_le_mul_of_nonneg_left hu1 (R.le_of_lt hb_pos)
        have h2 := R.add_le_add_right h1 a
        rw [R.add_comm _ a, R.add_comm _ a, ← hlin_eval (-1), hlin_neg1, ← hlin_eval u] at h2
        exact h2
      · have h1 := R.mul_le_mul_of_nonneg_left hu2 (R.le_of_lt hb_pos)
        have h2 := R.add_le_add_right h1 a
        rw [R.add_comm _ a, R.add_comm _ a, ← hlin_eval 1, hlin_one, ← hlin_eval u] at h2
        exact R.le_trans h2 hx2
    have hmark := markov_endpoint d hd qt hqt_deg B hB0 hqt_B
    have hqt'_one : eval (deriv qt) 1 = eval (deriv q) x0 * b := by
      rw [eval_deriv_comp, hlin_one]
      congr 1
      simp [lin, deriv, add, eval, R.mul_zero, R.add_zero]
    rw [hqt'_one, R.abs_mul, R.abs_of_nonneg (R.le_of_lt hb_pos)] at hmark
    have h1 : R.abs (eval (deriv q) x0) * ((1 : R) / 2) ≤ R.ofNat (d * d) * B :=
      R.le_trans (R.mul_le_mul_of_nonneg_left hb_ge_half (R.abs_nonneg _)) hmark
    have h2 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt R.two_pos)
    have hlhs : 2 * (R.abs (eval (deriv q) x0) * ((1 : R) / 2)) = R.abs (eval (deriv q) x0) := by
      rw [R.mul_comm 2, R.mul_assoc, R.mul_div_cancel h2ne, R.mul_one]
    rwa [hlhs] at h2
  | inr hx0_np =>
    -- Rescale [x0, 1] to [-1, 1] reversing orientation: lin(u) = (1 + x0)/2 - ((1 - x0)/2) * u
    let a := (1 + x0) / 2
    let b := (1 - x0) / 2
    let lin : RPoly := [a, -b]
    let qt : RPoly := comp q lin
    have hlin_deg : degLe lin 1 := fun k hk => by
      cases k with | zero => omega | succ k => cases k with | zero => omega | succ _ => rfl
    have hqt_deg : degLe qt d := by
      have := degLe_comp hq_deg hlin_deg; rwa [Nat.mul_one] at this
    have hb_ge_half : (1 : R) / 2 ≤ b := by
      have h1 : (1 : R) ≤ 1 - x0 := by
        have := R.add_le_add_right (R.neg_le_neg hx0_np) 1
        rwa [R.neg_zero, R.zero_add, R.add_comm (-x0) 1] at this
      exact R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos R.two_pos))
    have hb_pos : 0 < b := R.lt_of_lt_of_le (R.half_pos R.zero_lt_one) hb_ge_half
    have hlin_eval : ∀ u : R, eval lin u = a + (-b) * u := fun u => by
      simp only [lin, eval, R.mul_zero, R.add_zero, R.mul_comm u (-b)]
    have hlin_one : eval lin 1 = x0 := by
      rw [hlin_eval 1, R.mul_one]
      dsimp [a, b]
      change (1 + x0) * R.inv 2 + -((1 - x0) * R.inv 2) = x0
      rw [← R.neg_mul, ← R.add_mul, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
          R.add_assoc (1 : R) x0, R.add_comm x0 (-1 + x0), R.add_assoc (-1) x0 x0,
          ← R.add_assoc (1 : R) (-1) (x0 + x0), R.add_neg_cancel, R.zero_add, R.add_mul]
      exact R.add_halves x0
    have hlin_neg1 : eval lin (-1) = 1 := by
      rw [hlin_eval (-1), R.mul_neg, R.mul_one, R.neg_neg]
      dsimp [a, b]
      change (1 + x0) * R.inv 2 + (1 - x0) * R.inv 2 = 1
      rw [← R.add_mul, R.sub_eq_add_neg, R.add_assoc (1 : R) x0,
          R.add_comm (1 : R) (-x0), ← R.add_assoc x0 (-x0) 1, R.add_neg_cancel, R.zero_add, R.add_mul]
      exact R.add_halves 1
    have hqt_B : ∀ u : R, -1 ≤ u → u ≤ 1 → R.abs (eval qt u) ≤ B := fun u hu1 hu2 => by
      rw [eval_comp]
      apply hB
      · have h1 := R.mul_le_mul_of_nonneg_left hu2 (R.le_of_lt hb_pos)
        have h2 := R.add_le_add_right (R.neg_le_neg h1) a
        rw [R.add_comm _ a, R.add_comm _ a, ← R.neg_mul, ← R.neg_mul,
            ← hlin_eval 1, hlin_one, ← hlin_eval u] at h2
        exact R.le_trans hx1 h2
      · have h1 := R.mul_le_mul_of_nonneg_left hu1 (R.le_of_lt hb_pos)
        have h2 := R.add_le_add_right (R.neg_le_neg h1) a
        rw [R.add_comm _ a, R.add_comm _ a, ← R.neg_mul, ← R.neg_mul,
            ← hlin_eval (-1), hlin_neg1, ← hlin_eval u] at h2
        exact h2
    have hmark := markov_endpoint d hd qt hqt_deg B hB0 hqt_B
    have hqt'_one : eval (deriv qt) 1 = eval (deriv q) x0 * (-b) := by
      rw [eval_deriv_comp, hlin_one]
      congr 1
      simp [lin, deriv, add, eval, R.mul_zero, R.add_zero]
    rw [hqt'_one, R.abs_mul, R.abs_neg, R.abs_of_nonneg (R.le_of_lt hb_pos)] at hmark
    have h1 : R.abs (eval (deriv q) x0) * ((1 : R) / 2) ≤ R.ofNat (d * d) * B :=
      R.le_trans (R.mul_le_mul_of_nonneg_left hb_ge_half (R.abs_nonneg _)) hmark
    have h2 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt R.two_pos)
    have hlhs : 2 * (R.abs (eval (deriv q) x0) * ((1 : R) / 2)) = R.abs (eval (deriv q) x0) := by
      rw [R.mul_comm 2, R.mul_assoc, R.mul_div_cancel h2ne, R.mul_one]
    rwa [hlhs] at h2

-- Markov Inequality on [0, 1]: |g'(t)| ≤ 4 * d^2 * B
theorem markov_unit_interval (d : Nat) (hd : 1 ≤ d) (g : RPoly) (hg_deg : degLe g d)
    (B : R) (hB0 : 0 ≤ B) (hB : ∀ t : R, 0 ≤ t → t ≤ 1 → R.abs (eval g t) ≤ B)
    (t0 : R) (ht1 : 0 ≤ t0) (ht2 : t0 ≤ 1) :
    R.abs (eval (deriv g) t0) ≤ R.ofNat (4 * d * d) * B := by
  -- Rescale [0, 1] to [-1, 1]: lin(u) = (1/2) + (1/2) * u
  let half : R := (1 : R) / 2
  have hhalf_pos : 0 < half := R.half_pos R.zero_lt_one
  let lin : RPoly := [half, half]
  let q : RPoly := comp g lin
  have hlin_deg : degLe lin 1 := fun k hk => by
    cases k with | zero => omega | succ k => cases k with | zero => omega | succ _ => rfl
  have hq_deg : degLe q d := by
    have := degLe_comp hg_deg hlin_deg; rwa [Nat.mul_one] at this
  have hlin_eval : ∀ u : R, eval lin u = half + half * u := fun u => by
    simp only [lin, eval, R.mul_zero, R.add_zero, R.mul_comm u half]
  have hq_B : ∀ u : R, -1 ≤ u → u ≤ 1 → R.abs (eval q u) ≤ B := fun u hu1 hu2 => by
    rw [eval_comp]
    apply hB
    · have h1 := R.mul_le_mul_of_nonneg_left hu1 (R.le_of_lt hhalf_pos)
      rw [R.mul_neg, R.mul_one] at h1
      have h2 := R.add_le_add_right h1 half
      rwa [R.neg_add_cancel, R.add_comm (half * u) half, ← hlin_eval u] at h2
    · have h1 := R.mul_le_mul_of_nonneg_left hu2 (R.le_of_lt hhalf_pos)
      rw [R.mul_one] at h1
      have h2 := R.add_le_add_right h1 half
      rwa [R.add_halves 1, R.add_comm (half * u) half, ← hlin_eval u] at h2
  -- Pick u0 = 2 * t0 - 1 ∈ [-1, 1], then lin(u0) = t0!
  let u0 : R := 2 * t0 - 1
  have hu0_1 : -1 ≤ u0 := by
    have h1 : 0 ≤ 2 * t0 := R.mul_nonneg (R.le_of_lt R.two_pos) ht1
    have h2 := R.add_le_add_right h1 (-1)
    rwa [R.zero_add] at h2
  have hu0_2 : u0 ≤ 1 := by
    have h1 : 2 * t0 ≤ 2 := by
      have := R.mul_le_mul_of_nonneg_left ht2 (R.le_of_lt R.two_pos); rwa [R.mul_one] at this
    have h2 := R.add_le_add_right h1 (-1)
    have hr : 2 + -1 = (1 : R) := by
      rw [R.two_eq_one_add_one, R.add_assoc, R.add_neg_cancel, R.add_zero]
    rwa [hr] at h2
  have hlin_u0 : eval lin u0 = t0 := by
    rw [hlin_eval u0]
    dsimp [half, u0]
    change (1 : R) * R.inv 2 + ((1 : R) * R.inv 2) * (2 * t0 - 1) = t0
    rw [R.one_mul, R.sub_eq_add_neg, R.mul_add, R.mul_neg, R.mul_one,
        ← R.mul_assoc (R.inv 2) 2 t0, R.mul_comm (R.inv 2) 2,
        R.mul_inv_cancel 2 (fun h0 => R.lt_irrefl 0 (h0 ▸ R.two_pos)), R.one_mul,
        R.add_comm t0 (-R.inv 2), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  have hmark := markov_interval_neg1_1 d hd q hq_deg B hB0 hq_B u0 hu0_1 hu0_2
  have hq'_u0 : eval (deriv q) u0 = eval (deriv g) t0 * half := by
    rw [eval_deriv_comp, hlin_u0]
    congr 1
    simp [lin, deriv, add, eval, R.mul_zero, R.add_zero]
  rw [hq'_u0, R.abs_mul, R.abs_of_nonneg (R.le_of_lt hhalf_pos)] at hmark
  have h2 := R.mul_le_mul_of_nonneg_left hmark (R.le_of_lt R.two_pos)
  have h2ne : (2 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ R.two_pos)
  have hlhs : 2 * (R.abs (eval (deriv g) t0) * half) = R.abs (eval (deriv g) t0) := by
    dsimp [half]
    rw [R.mul_comm 2, R.mul_assoc, R.mul_div_cancel h2ne, R.mul_one]
  have hrhs : 2 * (R.ofNat (2 * d * d) * B) = R.ofNat (4 * d * d) * B := by
    change R.ofNat 2 * (R.ofNat (2 * d * d) * B) = R.ofNat (4 * d * d) * B
    rw [← R.mul_assoc, ← R.ofNat_mul 2 (2 * d * d)]
    congr 2; grind
  rwa [hlhs, hrhs] at h2

end RPoly

-- ============================================================================
-- Section 5: Complex Numbers C, Bivariate Polynomials, and the Counterexample
-- ============================================================================

structure C where
  re : R
  im : R

namespace C

def ofR (r : R) : C := ⟨r, 0⟩
def ofNat (n : Nat) : C := ofR (R.ofNat n)
instance : OfNat C n where ofNat := C.ofNat n

def add (a b : C) : C := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : C) : C := ⟨-a.re, -a.im⟩
def sub (a b : C) : C := add a (neg b)
def mul (a b : C) : C := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def normSq (a : C) : R := a.re * a.re + a.im * a.im

instance : Add C := ⟨add⟩
instance : Neg C := ⟨neg⟩
instance : Sub C := ⟨sub⟩
instance : Mul C := ⟨mul⟩

def pow (z : C) : Nat → C
  | 0 => 1
  | n + 1 => pow z n * z

theorem ext {a b : C} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp at h1 h2; rw [h1, h2]

theorem add_comm (a b : C) : a + b = b + a :=
  ext (R.add_comm _ _) (R.add_comm _ _)

theorem add_assoc (a b c : C) : a + b + c = a + (b + c) :=
  ext (R.add_assoc _ _ _) (R.add_assoc _ _ _)

theorem zero_add (a : C) : 0 + a = a :=
  ext (R.zero_add _) (R.zero_add _)

theorem add_zero (a : C) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : C) : a + (-a) = 0 :=
  ext (R.add_neg_cancel _) (R.add_neg_cancel _)

theorem neg_add_cancel (a : C) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem neg_zero : -(0 : C) = 0 := ext R.neg_zero R.neg_zero
theorem sub_eq_add_neg (a b : C) : a - b = a + (-b) := rfl
theorem sub_self (a : C) : a - a = 0 := add_neg_cancel a

theorem mul_comm (a b : C) : a * b = b * a :=
  ext (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
          rw [R.mul_comm a.re, R.mul_comm a.im])
      (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
          rw [R.mul_comm a.re, R.mul_comm a.im, R.add_comm])

theorem one_mul (a : C) : 1 * a = a :=
  ext (by change 1 * a.re - 0 * a.im = a.re; rw [R.one_mul, R.zero_mul, R.sub_zero])
      (by change 1 * a.im + 0 * a.re = a.im; rw [R.one_mul, R.zero_mul, R.add_zero])

theorem mul_one (a : C) : a * 1 = a := by rw [mul_comm, one_mul]

theorem mul_zero (a : C) : a * 0 = 0 :=
  ext (by change a.re * 0 - a.im * 0 = 0; rw [R.mul_zero, R.mul_zero, R.sub_self])
      (by change a.re * 0 + a.im * 0 = 0; rw [R.mul_zero, R.mul_zero, R.add_zero])

theorem zero_mul (a : C) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem mul_add (a b c : C) : a * (b + c) = a * b + a * c :=
  ext (by change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
                 (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
          rw [R.mul_add, R.mul_add, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
              R.add_assoc, R.add_assoc, ← R.add_assoc (a.re * c.re), R.add_comm (a.re * c.re) (-(a.im * b.im)),
              R.add_assoc (-(a.im * b.im))])
      (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
                 (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
          rw [R.mul_add, R.mul_add, R.add_assoc, R.add_assoc, ← R.add_assoc (a.re * c.im),
              R.add_comm (a.re * c.im) (a.im * b.re), R.add_assoc (a.im * b.re)])

theorem add_mul (a b c : C) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : C) : a * b * c = a * (b * c) :=
  ext (by change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
                 a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
              R.add_mul, R.add_mul, R.neg_mul, R.mul_add, R.mul_add, R.mul_neg,
              R.neg_add, R.neg_add, R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc,
              R.add_assoc, R.add_assoc]
          congr 1
          rw [R.add_comm (-(a.im * (b.im * c.re))), R.add_assoc (-(a.re * (b.im * c.im)))] )
      (by change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
                 a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_mul, R.add_mul, R.neg_mul,
              R.mul_add, R.mul_add, R.mul_neg, R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc,
              R.add_assoc, R.add_assoc]
          congr 1
          rw [R.add_comm (-(a.im * (b.im * c.im))), R.add_assoc (a.re * (b.im * c.re))])

theorem neg_mul (a b : C) : (-a) * b = -(a * b) :=
  ext (by change (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_mul, R.neg_mul, R.neg_add])
      (by change (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
          rw [R.neg_mul, R.neg_mul, R.neg_add])

theorem mul_neg (a b : C) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem neg_neg (a : C) : -(-a) = a := ext (R.neg_neg _) (R.neg_neg _)
theorem neg_add (a b : C) : -(a + b) = (-a) + (-b) := ext (R.neg_add _ _) (R.neg_add _ _)

theorem normSq_nonneg (a : C) : 0 ≤ normSq a := by
  have := R.add_le_add (R.sq_nonneg a.re) (R.sq_nonneg a.im); rwa [R.zero_add] at this

theorem normSq_eq_zero {a : C} (h : normSq a = 0) : a = 0 := by
  have h1 : a.re * a.re = 0 := by
    apply R.le_antisymm _ (R.sq_nonneg a.re)
    have := R.add_le_add_right (R.sq_nonneg a.im) (a.re * a.re)
    rw [R.zero_add, R.add_comm] at this
    exact R.le_trans this (h ▸ R.le_refl 0)
  have h2 : a.im * a.im = 0 := by
    apply R.le_antisymm _ (R.sq_nonneg a.im)
    have := R.add_le_add_right (R.sq_nonneg a.re) (a.im * a.im)
    rw [R.zero_add] at this
    exact R.le_trans this (h ▸ R.le_refl 0)
  have hr : a.re = 0 := by cases R.mul_eq_zero h1 with | inl h => exact h | inr h => exact h
  have hi : a.im = 0 := by cases R.mul_eq_zero h2 with | inl h => exact h | inr h => exact h
  exact ext hr hi

theorem normSq_mul (a b : C) : normSq (a * b) = normSq a * normSq b := by
  change (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) +
         (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) =
         (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im)
  let x := a.re; let y := a.im; let u := b.re; let v := b.im
  change (x * u - y * v) * (x * u - y * v) + (x * v + y * u) * (x * v + y * u) =
         (x * x + y * y) * (u * u + v * v)
  have h1 : (x * u - y * v) * (x * u - y * v) =
      x * x * (u * u) + (-(x * y * u * v) + -(x * y * u * v)) + y * y * (v * v) := by
    rw [R.sub_eq_add_neg, R.add_mul, R.mul_add, R.mul_add, R.mul_neg, R.neg_mul,
        R.neg_mul, R.mul_neg, R.neg_neg]
    have ha : x * u * (x * u) = x * x * (u * u) := by
      rw [R.mul_assoc, ← R.mul_assoc u x u, R.mul_comm u x, R.mul_assoc x u u, ← R.mul_assoc]
    have hb : y * v * (y * v) = y * y * (v * v) := by
      rw [R.mul_assoc, ← R.mul_assoc v y v, R.mul_comm v y, R.mul_assoc y v v, ← R.mul_assoc]
    have hc : x * u * (y * v) = x * y * u * v := by
      rw [R.mul_assoc, ← R.mul_assoc u y v, R.mul_comm u y, R.mul_assoc y u v, ← R.mul_assoc, ← R.mul_assoc]
    have hd : y * v * (x * u) = x * y * u * v := by rw [R.mul_comm (y * v) (x * u), hc]
    rw [ha, hb, hc, hd, R.add_assoc, R.add_assoc, ← R.add_assoc (-(x * y * u * v)) (-(x * y * u * v))]
  have h2 : (x * v + y * u) * (x * v + y * u) =
      x * x * (v * v) + (x * y * u * v + x * y * u * v) + y * y * (u * u) := by
    rw [R.add_mul, R.mul_add, R.mul_add]
    have ha : x * v * (x * v) = x * x * (v * v) := by
      rw [R.mul_assoc, ← R.mul_assoc v x v, R.mul_comm v x, R.mul_assoc x v v, ← R.mul_assoc]
    have hb : y * u * (y * u) = y * y * (u * u) := by
      rw [R.mul_assoc, ← R.mul_assoc u y u, R.mul_comm u y, R.mul_assoc y u u, ← R.mul_assoc]
    have hc : x * v * (y * u) = x * y * u * v := by
      rw [R.mul_assoc, ← R.mul_assoc v y u, R.mul_comm v y, R.mul_assoc y v u, R.mul_comm v u,
          ← R.mul_assoc, ← R.mul_assoc]
    have hd : y * u * (x * v) = x * y * u * v := by rw [R.mul_comm (y * u) (x * v), hc]
    rw [ha, hb, hc, hd, R.add_assoc, R.add_assoc, ← R.add_assoc (x * y * u * v) (x * y * u * v)]
  rw [h1, h2]
  let P1 := x * x * (u * u); let P2 := x * x * (v * v)
  let Q1 := y * y * (v * v); let Q2 := y * y * (u * u)
  let M := x * y * u * v + x * y * u * v
  have hnegM : -(x * y * u * v) + -(x * y * u * v) = -M := (R.neg_add _ _).symm
  rw [hnegM]
  change P1 + -M + Q1 + (P2 + M + Q2) = (x * x + y * y) * (u * u + v * v)
  have hrearr : P1 + -M + Q1 + (P2 + M + Q2) = (P1 + P2) + (Q2 + Q1) := by
    rw [R.add_assoc P1 (-M) Q1, R.add_assoc P1 (-M + Q1),
        R.add_comm (-M) Q1, R.add_assoc Q1 (-M),
        R.add_comm P2 M, R.add_assoc M P2 Q2, ← R.add_assoc (-M) M (P2 + Q2),
        R.neg_add_cancel, R.zero_add,
        R.add_comm P2 Q2, ← R.add_assoc Q1 Q2 P2, R.add_comm Q1 Q2,
        R.add_comm (Q2 + Q1) P2, ← R.add_assoc P1 P2]
  rw [hrearr]
  dsimp [P1, P2, Q1, Q2]
  rw [← R.mul_add (x * x), ← R.mul_add (y * y), ← R.add_mul]

theorem mul_eq_zero {a b : C} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hns : normSq (a * b) = 0 := by rw [h]; change 0 * 0 + 0 * 0 = 0; rw [R.mul_zero, R.add_zero]
  rw [normSq_mul] at hns
  cases R.mul_eq_zero hns with
  | inl ha => exact Or.inl (normSq_eq_zero ha)
  | inr hb => exact Or.inr (normSq_eq_zero hb)

theorem ofR_add (a b : R) : ofR (a + b) = ofR a + ofR b := ext rfl (R.add_zero 0).symm
theorem ofR_neg (a : R) : ofR (-a) = -ofR a := ext rfl R.neg_zero.symm
theorem ofR_sub (a b : R) : ofR (a - b) = ofR a - ofR b := by rw [R.sub_eq_add_neg, ofR_add, ofR_neg]; rfl
theorem ofR_mul (a b : R) : ofR (a * b) = ofR a * ofR b :=
  ext (by change a * b = a * b - 0 * 0; rw [R.mul_zero, R.sub_zero])
      (by change 0 = a * 0 + 0 * b; rw [R.mul_zero, R.zero_mul, R.add_zero])

theorem zero_ne_one : (0 : C) ≠ 1 := fun h => R.zero_ne_one (congrArg C.re h)

end C

-- ============================================================================
-- Section 6: Univariate Polynomials over C (with exact degree & leading coeff)
-- ============================================================================

abbrev CPoly := List C

namespace CPoly

def coeff : CPoly → Nat → C
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => coeff cs k

def eval : CPoly → C → C
  | [], _ => 0
  | c :: cs, z => c + z * eval cs z

def add : CPoly → CPoly → CPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: add as bs

def neg : CPoly → CPoly
  | [] => []
  | a :: as => (-a) :: neg as

def sub (p q : CPoly) : CPoly := add p (neg q)

def scale (c : C) : CPoly → CPoly
  | [] => []
  | a :: as => (c * a) :: scale c as

def mul : CPoly → CPoly → CPoly
  | [], _ => []
  | a :: as, q => add (scale a q) (0 :: mul as q)

def comp : CPoly → CPoly → CPoly
  | [], _ => []
  | c :: cs, q => add [c] (mul q (comp cs q))

def isZero (p : CPoly) : Prop := ∀ k : Nat, coeff p k = 0

-- Exact degree of a nonzero polynomial: degOf p d := coeff p d ≠ 0 ∧ ∀ k > d, coeff p k = 0
def hasDeg (p : CPoly) (d : Nat) : Prop := coeff p d ≠ 0 ∧ ∀ k : Nat, d < k → coeff p k = 0

theorem exists_hasDeg_of_not_isZero : ∀ (p : CPoly), ¬ isZero p → ∃ d : Nat, hasDeg p d := by
  intro p
  induction p with
  | nil => intro h; exact False.elim (h (fun _ => rfl))
  | cons a as ih =>
    intro h
    by_cases has : isZero as
    · have ha : a ≠ 0 := by
        intro ha0; apply h; intro k
        cases k with | zero => exact ha0 | succ k => exact has k
      exact ⟨0, ha, fun k hk => by cases k with | zero => omega | succ k => exact has k⟩
    · obtain ⟨d, hd1, hd2⟩ := ih has
      exact ⟨d + 1, hd1, fun k hk => by cases k with | zero => omega | succ k => exact hd2 k (by omega)⟩

theorem coeff_add (p q : CPoly) (k : Nat) : coeff (add p q) k = coeff p k + coeff q k := by
  induction p generalizing q k with
  | nil => cases q <;> simp [add, coeff, C.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [add, coeff, C.add_zero]
    | cons b bs => cases k with | zero => rfl | succ k => exact ih bs k

theorem coeff_neg (p : CPoly) (k : Nat) : coeff (neg p) k = -coeff p k := by
  induction p generalizing k with
  | nil => simp [neg, coeff, C.neg_zero]
  | cons a as ih => cases k with | zero => rfl | succ k => exact ih k

theorem coeff_scale (c : C) (p : CPoly) (k : Nat) : coeff (scale c p) k = c * coeff p k := by
  induction p generalizing k with
  | nil => simp [scale, coeff, C.mul_zero]
  | cons a as ih => cases k with | zero => rfl | succ k => exact ih k

theorem eval_add (p q : CPoly) (z : C) : eval (add p q) z = eval p z + eval q z := by
  induction p generalizing q with
  | nil => cases q <;> simp [add, eval, C.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [add, eval, C.add_zero]
    | cons b bs =>
      simp only [add, eval, ih bs, C.mul_add]
      rw [C.add_assoc, C.add_assoc, ← C.add_assoc b, C.add_comm b (z * eval as z), C.add_assoc (z * eval as z)]

theorem eval_neg (p : CPoly) (z : C) : eval (neg p) z = -eval p z := by
  induction p with
  | nil => simp [neg, eval, C.neg_zero]
  | cons a as ih => simp only [neg, eval, ih, C.mul_neg, C.neg_add]

theorem eval_sub (p q : CPoly) (z : C) : eval (sub p q) z = eval p z - eval q z := by
  rw [sub, eval_add, eval_neg, C.sub_eq_add_neg]

theorem eval_scale (c : C) (p : CPoly) (z : C) : eval (scale c p) z = c * eval p z := by
  induction p with
  | nil => simp [scale, eval, C.mul_zero]
  | cons a as ih =>
    simp only [scale, eval, ih, C.mul_add]
    rw [← C.mul_assoc, C.mul_comm z c, C.mul_assoc]

theorem eval_mul (p q : CPoly) (z : C) : eval (mul p q) z = eval p z * eval q z := by
  induction p with
  | nil => simp [mul, eval, C.zero_mul]
  | cons a as ih =>
    simp only [mul, eval_add, eval_scale, eval, ih, C.zero_add, C.add_mul, C.mul_assoc]

theorem eval_comp (p q : CPoly) (z : C) : eval (comp p q) z = eval p (eval q z) := by
  induction p with
  | nil => simp [comp, eval]
  | cons c cs ih =>
    simp only [comp, eval_add, eval_mul, eval, ih, C.mul_zero, C.add_zero]

theorem hasDeg_mul {p q : CPoly} {dp dq : Nat} (hp : hasDeg p dp) (hq : hasDeg q dq) :
    hasDeg (mul p q) (dp + dq) ∧ coeff (mul p q) (dp + dq) = coeff p dp * coeff q dq := by
  induction p generalizing dp with
  | nil => exact False.elim (hp.1 rfl)
  | cons a as ih =>
    unfold mul
    cases dp with
    | zero =>
      have has : ∀ k, coeff as k = 0 := fun k => hp.2 (k + 1) (by omega)
      have hmul0 : ∀ k, coeff (mul as q) k = 0 := by
        clear hp ih hq
        induction as with
        | nil => intro k; rfl
        | cons b bs ihb =>
          intro k; unfold mul
          have hb : b = 0 := has 0
          rw [coeff_add, coeff_scale, hb, C.zero_mul, C.zero_add]
          cases k with | zero => rfl | succ k => exact ihb (fun j => has (j + 1)) k
      have hcoeff : coeff (add (scale a q) (0 :: mul as q)) (0 + dq) = a * coeff q dq := by
        rw [Nat.zero_add, coeff_add, coeff_scale]
        cases dq with
        | zero => simp [coeff, C.add_zero]
        | succ k => simp [coeff, hmul0 k, C.add_zero]
      refine ⟨⟨?_, ?_⟩, hcoeff⟩
      · rw [hcoeff]; intro h0
        cases C.mul_eq_zero h0 with
        | inl h => exact hp.1 h
        | inr h => exact hq.1 h
      · intro k hk
        rw [coeff_add, coeff_scale, hq.2 k (by omega), C.mul_zero, C.zero_add]
        cases k with | zero => rfl | succ k => exact hmul0 k
    | succ dp' =>
      have has : hasDeg as dp' := ⟨hp.1, fun k hk => hp.2 (k + 1) (by omega)⟩
      obtain ⟨⟨hd1, hd2⟩, hlead⟩ := ih has
      have heq : dp' + 1 + dq = (dp' + dq) + 1 := by omega
      have hcoeff : coeff (add (scale a q) (0 :: mul as q)) (dp' + 1 + dq) = coeff as dp' * coeff q dq := by
        rw [heq, coeff_add, coeff_scale, hq.2 (dp' + dq + 1) (by omega), C.mul_zero, C.zero_add]
        exact hlead
      refine ⟨⟨?_, ?_⟩, hcoeff⟩
      · rw [hcoeff]; intro h0
        cases C.mul_eq_zero h0 with
        | inl h => exact hp.1 h
        | inr h => exact hq.1 h
      · intro k hk
        rw [coeff_add, coeff_scale, hq.2 k (by omega), C.mul_zero, C.zero_add]
        cases k with | zero => omega | succ k => exact hd2 k (by omega)

theorem coeff_mul_zero_right (p q : CPoly) (hq : ∀ k, coeff q k = 0) :
    ∀ k, coeff (mul p q) k = 0 := by
  induction p with
  | nil => intro k; rfl
  | cons a as ih =>
    intro k; unfold mul
    rw [coeff_add, coeff_scale, hq k, C.mul_zero, C.zero_add]
    cases k with | zero => rfl | succ k => exact ih k

-- Degree of p(q(z)) when hasDeg p dp and hasDeg q dq (dq ≥ 1) is dp * dq!
theorem hasDeg_comp {p q : CPoly} {dp dq : Nat} (hp : hasDeg p dp) (hq : hasDeg q dq) (hdq : 1 ≤ dq) :
    hasDeg (comp p q) (dp * dq) := by
  induction p generalizing dp with
  | nil => exact False.elim (hp.1 rfl)
  | cons c cs ih =>
    unfold comp
    cases dp with
    | zero =>
      have hcs : ∀ k, coeff cs k = 0 := fun k => hp.2 (k + 1) (by omega)
      have hcomp0 : ∀ k, coeff (comp cs q) k = 0 := by
        clear hp ih hq hdq
        induction cs with
        | nil => intro k; rfl
        | cons b bs ihb =>
          intro k; unfold comp
          rw [coeff_add]
          have hb : b = 0 := hcs 0
          have h1 : coeff [b] k = 0 := by cases k <;> simp [coeff, hb]
          rw [h1, C.zero_add]
          exact coeff_mul_zero_right q (comp bs q) (ihb (fun j => hcs (j + 1))) k
      have hmul0 : ∀ k, coeff (mul q (comp cs q)) k = 0 :=
        coeff_mul_zero_right q (comp cs q) hcomp0
      refine ⟨?_, ?_⟩
      · rw [Nat.zero_mul, coeff_add, hmul0 0, C.add_zero]; exact hp.1
      · intro k hk
        rw [coeff_add, hmul0 k, C.add_zero]
        cases k with | zero => omega | succ _ => rfl
    | succ dp' =>
      have hcs : hasDeg cs dp' := ⟨hp.1, fun k hk => hp.2 (k + 1) (by omega)⟩
      have hcomp := ih hcs
      have hmul := (hasDeg_mul hq hcomp).1
      have heq : dq + dp' * dq = (dp' + 1) * dq := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [heq] at hmul
      refine ⟨?_, ?_⟩
      · rw [coeff_add]
        have hpos : 0 < (dp' + 1) * dq := Nat.mul_pos (by omega) hdq
        have hc0 : coeff [c] ((dp' + 1) * dq) = 0 := by cases h : (dp' + 1) * dq with | zero => omega | succ _ => rfl
        rw [hc0, C.zero_add]; exact hmul.1
      · intro k hk
        rw [coeff_add, hmul.2 k hk, C.add_zero]
        have hpos : 0 < (dp' + 1) * dq := Nat.mul_pos (by omega) hdq
        cases k with | zero => omega | succ _ => rfl

-- Real-to-complex polynomial root vanishing: if eval p (C.ofR t) = 0 for all t ∈ [0, 1], then isZero p!
-- (Wait: we just split into Re and Im, which are RPolys, and apply RPoly.root_count_bound on d+1 points in [0,1]!)
def rePoly : CPoly → RPoly
  | [] => []
  | c :: cs => c.re :: rePoly cs

def imPoly : CPoly → RPoly
  | [] => []
  | c :: cs => c.im :: imPoly cs

theorem eval_ofR_re (p : CPoly) (t : R) : (eval p (C.ofR t)).re = RPoly.eval (rePoly p) t := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [eval, rePoly, RPoly.eval, ← ih]
    change c.re + (t * (eval cs (C.ofR t)).re - 0 * (eval cs (C.ofR t)).im) = c.re + t * (eval cs (C.ofR t)).re
    rw [R.zero_mul, R.sub_zero]

theorem eval_ofR_im (p : CPoly) (t : R) : (eval p (C.ofR t)).im = RPoly.eval (imPoly p) t := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [eval, imPoly, RPoly.eval, ← ih]
    change c.im + (t * (eval cs (C.ofR t)).im + 0 * (eval cs (C.ofR t)).re) = c.im + t * (eval cs (C.ofR t)).im
    rw [R.zero_mul, R.add_zero]

theorem rpoly_coeff_zero_of_eval_zero : ∀ (p : RPoly), (∀ x : R, RPoly.eval p x = 0) → ∀ k : Nat, RPoly.coeff p k = 0 := by
  intro p
  induction p with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro h k
    have hc : c = 0 := by
      have h0 := h 0
      simp only [RPoly.eval, R.zero_mul, R.add_zero] at h0
      exact h0
    cases k with
    | zero => exact hc
    | succ k =>
      apply ih _ k
      intro x
      by_cases hx : x = 0
      · -- By Lipschitz continuity at 0, if eval cs y = 0 for all y ≠ 0, then eval cs 0 = 0!
        rw [hx]
        obtain ⟨L, hLpos, hL⟩ := RPoly.poly_lipschitz cs 0 1
        apply Classical.byContradiction
        intro hne
        have habs : 0 < R.abs (RPoly.eval cs 0) := R.abs_pos_of_ne_zero hne
        let y := R.abs (RPoly.eval cs 0) / (2 * L)
        have h2L : 0 < 2 * L := R.mul_pos R.two_pos hLpos
        have hy_pos : 0 < y := R.mul_pos habs (R.inv_pos h2L)
        have ⟨t, ht_pos, ht_le1, ht_ley⟩ : ∃ t : R, 0 < t ∧ t ≤ 1 ∧ t ≤ y := by
          cases R.le_total 1 y with
          | inl hle => exact ⟨1, R.zero_lt_one, R.le_refl 1, hle⟩
          | inr hge => exact ⟨y, hy_pos, hge, R.le_refl _⟩
        have ht_ne : t ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ ht_pos)
        have hcst : RPoly.eval cs t = 0 := by
          have h1 := h t
          simp only [RPoly.eval, hc, R.zero_add] at h1
          cases R.mul_eq_zero h1 with
          | inl h0 => exact False.elim (ht_ne h0)
          | inr h0 => exact h0
        have hlip := hL 0 t (R.le_refl 0) (R.le_of_lt R.zero_lt_one) (R.le_of_lt ht_pos) ht_le1
        rw [hcst, R.sub_zero, R.abs_sub_comm, R.sub_zero, R.abs_of_nonneg (R.le_of_lt ht_pos)] at hlip
        have hLt : L * t < R.abs (RPoly.eval cs 0) := by
          have h1 := R.mul_le_mul_of_nonneg_left ht_ley (R.le_of_lt hLpos)
          have hLne : L ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hLpos)
          have h2Lne : 2 * L ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h2L)
          have heq : L * y = R.abs (RPoly.eval cs 0) / 2 := by
            dsimp [y]
            have hinv : R.inv (2 * L) = R.inv 2 * R.inv L := by
              have hmul : (2 * L) * (R.inv 2 * R.inv L) = 1 := by
                rw [R.mul_assoc, R.mul_comm L, R.mul_assoc, ← R.mul_assoc 2,
                    R.mul_inv_cancel 2 (fun h0 => R.lt_irrefl 0 (h0 ▸ R.two_pos)), R.one_mul,
                    R.mul_comm (R.inv L) L, R.mul_inv_cancel L hLne]
              calc R.inv (2 * L) = R.inv (2 * L) * 1 := (R.mul_one _).symm
                _ = R.inv (2 * L) * ((2 * L) * (R.inv 2 * R.inv L)) := by rw [hmul]
                _ = (R.inv (2 * L) * (2 * L)) * (R.inv 2 * R.inv L) := (R.mul_assoc _ _ _).symm
                _ = R.inv 2 * R.inv L := by rw [R.mul_comm (R.inv (2 * L)), R.mul_inv_cancel _ h2Lne, R.one_mul]
            change L * (R.abs (RPoly.eval cs 0) * R.inv (2 * L)) = R.abs (RPoly.eval cs 0) * R.inv 2
            rw [hinv, ← R.mul_assoc, R.mul_comm L (R.abs (RPoly.eval cs 0)),
                R.mul_assoc (R.abs (RPoly.eval cs 0)) L, R.mul_comm (R.inv 2) (R.inv L),
                ← R.mul_assoc L (R.inv L), R.mul_inv_cancel L hLne, R.one_mul]
          rw [heq] at h1
          have hhalf : R.abs (RPoly.eval cs 0) / 2 < R.abs (RPoly.eval cs 0) := by
            have := R.add_lt_add_right (R.half_pos habs) (R.abs (RPoly.eval cs 0) / 2)
            rwa [R.zero_add, R.add_halves] at this
          exact R.lt_of_le_of_lt h1 hhalf
        exact R.lt_irrefl _ (R.lt_of_le_of_lt hlip hLt)
      · have h1 := h x
        simp only [RPoly.eval, hc, R.zero_add] at h1
        cases R.mul_eq_zero h1 with
        | inl h0 => exact False.elim (hx h0)
        | inr h0 => exact h0

theorem rePoly_degLe (p : CPoly) : RPoly.degLe (rePoly p) p.length := by
  induction p with
  | nil => intro _ _; rfl
  | cons _ _ ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k => exact ih k (by simp at hk; omega)

theorem imPoly_degLe (p : CPoly) : RPoly.degLe (imPoly p) p.length := by
  induction p with
  | nil => intro _ _; rfl
  | cons _ _ ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k => exact ih k (by simp at hk; omega)

theorem coeff_rePoly (p : CPoly) (k : Nat) : (coeff p k).re = RPoly.coeff (rePoly p) k := by
  induction p generalizing k with
  | nil => rfl
  | cons _ _ ih => cases k with | zero => rfl | succ k => exact ih k

theorem coeff_imPoly (p : CPoly) (k : Nat) : (coeff p k).im = RPoly.coeff (imPoly p) k := by
  induction p generalizing k with
  | nil => rfl
  | cons _ _ ih => cases k with | zero => rfl | succ k => exact ih k

theorem isZero_of_eval_unit_zero (p : CPoly)
    (h : ∀ t : R, 0 ≤ t → t ≤ 1 → eval p (C.ofR t) = 0) : isZero p := by
  have hre : ∀ t : R, 0 ≤ t → t ≤ 1 → RPoly.eval (rePoly p) t = 0 := fun t h1 h2 => by
    rw [← eval_ofR_re, h t h1 h2]; rfl
  have him : ∀ t : R, 0 ≤ t → t ≤ 1 → RPoly.eval (imPoly p) t = 0 := fun t h1 h2 => by
    rw [← eval_ofR_im, h t h1 h2]; rfl
  let n := p.length
  let pts : Fin (n + 1) → R := fun i => R.ofNat i.val / R.ofNat (n + 1)
  have hden_pos : (0 : R) < R.ofNat (n + 1) := R.ofNat_pos (by omega)
  have hden_ne : R.ofNat (n + 1) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hden_pos)
  have hpts_in : ∀ i : Fin (n + 1), 0 ≤ pts i ∧ pts i ≤ 1 := fun i => by
    refine ⟨R.mul_nonneg (R.ofNat_nonneg i.val) (R.le_of_lt (R.inv_pos hden_pos)), ?_⟩
    have hle : R.ofNat i.val ≤ R.ofNat (n + 1) := R.ofNat_le_ofNat (by omega)
    have h1 := R.mul_le_mul_of_nonneg_right hle (R.le_of_lt (R.inv_pos hden_pos))
    rwa [R.mul_inv_cancel _ hden_ne] at h1
  have hpts_inj : ∀ i j : Fin (n + 1), i ≠ j → pts i ≠ pts j := by
    intro i j hij heq
    have h1 := congrArg (fun t => t * R.ofNat (n + 1)) heq
    rw [R.mul_div_cancel hden_ne, R.mul_div_cancel hden_ne] at h1
    cases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with
    | inl hlt => exact R.lt_irrefl _ (h1 ▸ R.ofNat_lt_ofNat hlt)
    | inr hgt => exact R.lt_irrefl _ (h1 ▸ R.ofNat_lt_ofNat hgt)
  have hre0 := RPoly.root_count_bound n (rePoly p) (rePoly_degLe p) pts hpts_inj (fun i => hre (pts i) (hpts_in i).1 (hpts_in i).2)
  have him0 := RPoly.root_count_bound n (imPoly p) (imPoly_degLe p) pts hpts_inj (fun i => him (pts i) (hpts_in i).1 (hpts_in i).2)
  have hrc := rpoly_coeff_zero_of_eval_zero (rePoly p) hre0
  have hic := rpoly_coeff_zero_of_eval_zero (imPoly p) him0
  intro k
  exact C.ext (by rw [coeff_rePoly, hrc k]; rfl) (by rw [coeff_imPoly, hic k]; rfl)

end CPoly

-- ============================================================================
-- Section 7: Bivariate Polynomials, the Singular Algebraic Curve F = 0,
--            Multiplicity 3, Best Tangential Markov Exponent 2, and Disproof
-- ============================================================================

-- Real bivariate polynomials R[x][y]
abbrev RBiPoly := List RPoly

namespace RBiPoly

def eval : RBiPoly → R → R → R
  | [], _, _ => 0
  | p :: ps, x, y => RPoly.eval p x + y * eval ps x y

def coeffY : RBiPoly → Nat → RPoly
  | [], _ => []
  | p :: _, 0 => p
  | _ :: ps, k + 1 => coeffY ps k

def totalDegLe (P : RBiPoly) (n : Nat) : Prop :=
  ∀ j i : Nat, n < i + j → RPoly.coeff (coeffY P j) i = 0

def liftX (p : RPoly) : RBiPoly := [p]

theorem totalDegLe_liftX {p : RPoly} {n : Nat} (hp : RPoly.degLe p n) :
    totalDegLe (liftX p) n := by
  intro j i hij
  cases j with
  | zero => exact hp i (by omega)
  | succ _ => rfl

-- Curve parametrization gamma(t) = (t^3 - 4*t, t^4 - 4*t^2)
def gammaXPoly : RPoly := [0, -4, 0, 1]
def gammaYPoly : RPoly := [0, 0, -4, 0, 1]

def gammaX (t : R) : R := RPoly.eval gammaXPoly t
def gammaY (t : R) : R := RPoly.eval gammaYPoly t
def gamma (t : R) : R × R := (gammaX t, gammaY t)

theorem gammaX_eq (t : R) : gammaX t = t * (t * t - 4) := by
  simp only [gammaX, gammaXPoly, RPoly.eval, R.mul_zero, R.add_zero, R.mul_one, R.zero_add]
  rw [R.sub_eq_add_neg, R.add_comm (-4)]

theorem gammaY_eq (t : R) : gammaY t = t * t * (t * t - 4) := by
  simp only [gammaY, gammaYPoly, RPoly.eval, R.mul_zero, R.add_zero, R.mul_one, R.zero_add]
  rw [R.sub_eq_add_neg, R.mul_assoc, R.mul_add, R.mul_neg, R.add_comm]
  congr 1; rw [R.mul_add, R.mul_neg, R.add_comm]

theorem gammaY_eq_t_mul_gammaX (t : R) : gammaY t = t * gammaX t := by
  rw [gammaY_eq, gammaX_eq, R.mul_assoc]

-- Defining polynomial F(x, y) = x^4 + 4*x^2*y - y^3
def evalF (x y : R) : R := x * x * (x * x) + 4 * (x * x) * y - y * y * y

theorem gamma_on_curve (t : R) : evalF (gammaX t) (gammaY t) = 0 := by
  rw [evalF, gammaY_eq_t_mul_gammaX]
  let x := gammaX t
  let u := t * t - 4
  have hx : x = t * u := gammaX_eq t
  -- x^4 + 4*x^2*(t*x) - (t*x)^3 = x^3 * (x + 4*t - t^3) = x^3 * (t*(t^2 - 4) + 4*t - t^3) = 0!
  have h1 : x * x * (x * x) = x * x * x * x := by rw [← R.mul_assoc]
  have h2 : 4 * (x * x) * (t * x) = x * x * x * (4 * t) := by
    rw [R.mul_assoc 4 (x * x), R.mul_comm 4, ← R.mul_assoc (x * x) t x, R.mul_comm (x * x) t,
        R.mul_assoc t (x * x) x, R.mul_comm t (x * x * x), R.mul_assoc (x * x * x) t 4, R.mul_comm t 4]
  have h3 : t * x * (t * x) * (t * x) = x * x * x * (t * t * t) := by
    have ha : t * x * (t * x) = x * x * (t * t) := by
      rw [R.mul_assoc, ← R.mul_assoc x t x, R.mul_comm x t, R.mul_assoc t x x,
          ← R.mul_assoc t t (x * x), R.mul_comm (t * t)]
    rw [ha, R.mul_assoc (x * x) (t * t), ← R.mul_assoc (t * t) t x, R.mul_comm (t * t * t) x,
        ← R.mul_assoc (x * x) x]
  rw [h1, h2, h3, R.sub_eq_add_neg, ← R.mul_add, ← R.mul_neg, ← R.mul_add]
  have hzero : x + 4 * t + -(t * t * t) = 0 := by
    rw [hx]
    dsimp [u]
    rw [R.sub_eq_add_neg, R.mul_add, R.mul_neg, R.mul_comm t 4, ← R.mul_assoc t t t,
        R.add_assoc (t * t * t), R.neg_add_cancel, R.add_zero, R.add_neg_cancel]
  rw [hzero, R.mul_zero]

-- Partial derivatives of F(x, y) = x^4 + 4*x^2*y - y^3 vanish at (0, 0)
def dFx (x y : R) : R := 4 * x * x * x + 8 * x * y
def dFy (x y : R) : R := 4 * x * x - 3 * y * y

theorem origin_is_singular :
    evalF 0 0 = 0 ∧ dFx 0 0 = 0 ∧ dFy 0 0 = 0 ∧
    gamma 0 = (0, 0) ∧ gamma 2 = (0, 0) ∧ gamma (-2) = (0, 0) := by
  have h0 : gammaX 0 = 0 := by rw [gammaX_eq, R.zero_mul]
  have hy0 : gammaY 0 = 0 := by rw [gammaY_eq_t_mul_gammaX, R.zero_mul]
  have h4 : (2 : R) * 2 = 4 := by
    change R.ofNat 2 * R.ofNat 2 = R.ofNat 4
    rw [← R.ofNat_mul]
  have h2 : gammaX 2 = 0 := by rw [gammaX_eq, h4, R.sub_self, R.mul_zero]
  have hy2 : gammaY 2 = 0 := by rw [gammaY_eq_t_mul_gammaX, h2, R.mul_zero]
  have hn2 : gammaX (-2) = 0 := by
    rw [gammaX_eq, R.neg_mul 2 (-2), R.mul_neg 2 2, R.neg_neg, h4, R.sub_self, R.mul_zero]
  have hyn2 : gammaY (-2) = 0 := by rw [gammaY_eq_t_mul_gammaX, hn2, R.mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalF, R.mul_zero, R.add_zero, R.sub_self]
  · simp [dFx, R.mul_zero, R.add_zero]
  · simp [dFy, R.mul_zero, R.sub_self]
  · simp [gamma, h0, hy0]
  · simp [gamma, h2, hy2]
  · simp [gamma, hn2, hyn2]

-- Injectivity of gamma on [0, 1] (since x(t) = t^3 - 4t is strictly decreasing on [0, 1])
theorem gammaX_strict_anti {t1 t2 : R} (h1a : 0 ≤ t1) (h1b : t1 ≤ 1)
    (h2a : 0 ≤ t2) (h2b : t2 ≤ 1) (hlt : t1 < t2) : gammaX t2 < gammaX t1 := by
  -- gammaX t1 - gammaX t2 = (t2 - t1) * (4 - (t1^2 + t1*t2 + t2^2)) > 0!
  have hdiff : gammaX t1 - gammaX t2 = (t2 - t1) * (4 - (t1 * t1 + t1 * t2 + t2 * t2)) := by
    rw [gammaX_eq t1, gammaX_eq t2]
    rw [R.sub_eq_add_neg (t1 * t1) 4, R.sub_eq_add_neg (t2 * t2) 4,
        R.mul_add t1, R.mul_add t2, R.mul_neg, R.mul_neg,
        R.sub_eq_add_neg, R.sub_eq_add_neg t2 t1, R.sub_eq_add_neg 4,
        R.neg_add, R.neg_neg]
    -- Expand RHS: (t2 - t1)*4 - (t2 - t1)*(t1^2 + t1*t2 + t2^2) = 4*t2 - 4*t1 - (t2^3 - t1^3)
    have hcube : (t2 + -t1) * (t1 * t1 + t1 * t2 + t2 * t2) = t2 * (t2 * t2) + -(t1 * (t1 * t1)) := by
      rw [R.add_mul, R.mul_add, R.mul_add, R.neg_mul, R.mul_add, R.mul_add, R.neg_add, R.neg_add]
      have ha : t2 * (t1 * t1) = t1 * (t1 * t2) := by
        rw [R.mul_comm t2, R.mul_assoc, R.mul_comm t1 t2]
      have hb : t2 * (t1 * t2) = t1 * (t2 * t2) := by
        rw [← R.mul_assoc, R.mul_comm t2 t1, R.mul_assoc]
      rw [ha, hb]
      let A := t1 * (t1 * t2); let B := t1 * (t2 * t2)
      let C1 := t2 * (t2 * t2); let D1 := t1 * (t1 * t1)
      change (A + B + C1) + (-D1 + -A + -B) = C1 + -D1
      rw [R.add_assoc (A + B) C1, R.add_comm C1, ← R.add_assoc (A + B),
          R.add_assoc A B, R.add_comm (-D1) (-A), R.add_assoc (-A) (-D1) (-B),
          R.add_comm (-D1) (-B), ← R.add_assoc (-A) (-B) (-D1),
          R.add_comm (-A) (-B), R.add_assoc (-B) (-A) (-D1),
          ← R.add_assoc B (-B) (-A + -D1), R.add_neg_cancel, R.zero_add,
          ← R.add_assoc A (-A) (-D1), R.add_neg_cancel, R.zero_add, R.add_comm]
    rw [R.mul_add (t2 + -t1) 4, R.mul_neg, hcube, R.neg_add, R.neg_neg,
        R.add_mul t2 (-t1) 4, R.neg_mul, R.mul_comm t2 4, R.mul_comm t1 4]
    let X1 := t1 * (t1 * t1); let X2 := t2 * (t2 * t2)
    let Y1 := 4 * t1; let Y2 := 4 * t2
    change X1 + -Y1 + (-X2 + Y2) = (Y2 + -Y1) + (-X2 + X1)
    rw [R.add_assoc X1 (-Y1), R.add_comm (-Y1) (-X2 + Y2), R.add_assoc (-X2) Y2 (-Y1),
        R.add_comm (-X2) (Y2 + -Y1), ← R.add_assoc X1 (Y2 + -Y1) (-X2),
        R.add_comm X1 (Y2 + -Y1), R.add_assoc (Y2 + -Y1) X1 (-X2), R.add_comm X1 (-X2)]
  have ht21 : 0 < t2 - t1 := by have := R.add_lt_add_right hlt (-t1); rwa [R.add_neg_cancel] at this
  have hsq1 : t1 * t1 ≤ 1 := by
    have := R.mul_le_mul_of_nonneg_left h1b h1a; rw [R.mul_one] at this; exact R.le_trans this h1b
  have hsq2 : t2 * t2 ≤ 1 := by
    have := R.mul_le_mul_of_nonneg_left h2b h2a; rw [R.mul_one] at this; exact R.le_trans this h2b
  have hprod : t1 * t2 ≤ 1 := by
    have := R.mul_le_mul_of_nonneg_left h2b h1a; rw [R.mul_one] at this; exact R.le_trans this h1b
  have hsum3 : t1 * t1 + t1 * t2 + t2 * t2 ≤ 3 := by
    have h1 := R.add_le_add (R.add_le_add hsq1 hprod) hsq2
    have h3 : (1 : R) + 1 + 1 = 3 := by
      change R.ofNat 1 + R.ofNat 1 + R.ofNat 1 = R.ofNat 3
      rw [← R.ofNat_add, ← R.ofNat_add]
    rwa [h3] at h1
  have h4gt3 : (3 : R) < 4 := R.ofNat_lt_ofNat (by decide)
  have hfac_pos : 0 < 4 - (t1 * t1 + t1 * t2 + t2 * t2) := by
    have h1 : t1 * t1 + t1 * t2 + t2 * t2 < 4 := R.lt_of_le_of_lt hsum3 h4gt3
    have := R.add_lt_add_right h1 (-(t1 * t1 + t1 * t2 + t2 * t2))
    rwa [R.add_neg_cancel] at this
  have hpos : 0 < gammaX t1 - gammaX t2 := by rw [hdiff]; exact R.mul_pos ht21 hfac_pos
  have := R.add_lt_add_right hpos (gammaX t2)
  rwa [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this

theorem gamma_inj_on_unit {t1 t2 : R} (h1a : 0 ≤ t1) (h1b : t1 ≤ 1)
    (h2a : 0 ≤ t2) (h2b : t2 ≤ 1) (heq : gamma t1 = gamma t2) : t1 = t2 := by
  have hx : gammaX t1 = gammaX t2 := congrArg Prod.fst heq
  cases R.le_total t1 t2 with
  | inl hle =>
    by_cases h : t1 = t2
    · exact h
    · exact False.elim (R.lt_irrefl _ (hx ▸ gammaX_strict_anti h1a h1b h2a h2b ⟨hle, h⟩))
  | inr hge =>
    by_cases h : t2 = t1
    · exact h.symm
    · exact False.elim (R.lt_irrefl _ (hx ▸ gammaX_strict_anti h2a h2b h1a h1b ⟨hge, h⟩))

-- Speed ||gamma'(t)|| ≥ 1 on [0, 1], and ||gamma'(0)|| = 4
noncomputable def gammaSpeed (t : R) : R :=
  R.sqrt (RPoly.eval (RPoly.deriv gammaXPoly) t * RPoly.eval (RPoly.deriv gammaXPoly) t +
          RPoly.eval (RPoly.deriv gammaYPoly) t * RPoly.eval (RPoly.deriv gammaYPoly) t)

theorem gammaX'_eq (t : R) : RPoly.eval (RPoly.deriv gammaXPoly) t = 3 * (t * t) - 4 := by
  simp only [gammaXPoly, RPoly.deriv, RPoly.add, RPoly.eval, R.mul_zero, R.add_zero, R.zero_add]
  rw [R.sub_eq_add_neg, R.add_comm (-4)]
  congr 1
  have h3 : (3 : R) = 1 + (1 + 1) := by
    change R.ofNat 3 = R.ofNat 1 + (R.ofNat 1 + R.ofNat 1)
    rw [← R.ofNat_add, ← R.ofNat_add]
  rw [h3, R.add_mul, R.add_mul, R.one_mul, R.mul_add, R.mul_add, R.mul_one, R.mul_add, R.mul_one, R.mul_add t t t]

theorem gammaY'_zero : RPoly.eval (RPoly.deriv gammaYPoly) 0 = 0 := by
  simp only [gammaYPoly, RPoly.deriv, RPoly.add, RPoly.eval, R.mul_zero, R.zero_mul, R.add_zero]

theorem gammaSpeed_ge_one {t : R} (ht1 : 0 ≤ t) (ht2 : t ≤ 1) : 1 ≤ gammaSpeed t := by
  unfold gammaSpeed
  apply R.sqrt_ge_of_sq_le (R.le_of_lt R.zero_lt_one)
  rw [R.one_mul]
  have ht2_le1 : t * t ≤ 1 := by
    have := R.mul_le_mul_of_nonneg_left ht2 ht1; rw [R.mul_one] at this; exact R.le_trans this ht2
  have h3t2 : 3 * (t * t) ≤ 3 := by
    have := R.mul_le_mul_of_nonneg_left ht2_le1 (R.ofNat_nonneg 3); rwa [R.mul_one] at this
  have h1le : (1 : R) ≤ 4 - 3 * (t * t) := by
    have h43 : (1 : R) = 4 - 3 := by
      have h31 : (4 : R) = 1 + 3 := by change R.ofNat 4 = R.ofNat 1 + R.ofNat 3; rw [← R.ofNat_add]
      rw [h31, R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [h43]
    have := R.add_le_add_right (R.neg_le_neg h3t2) 4
    rwa [R.add_comm (-3) 4, R.add_comm (-(3 * (t * t))) 4] at this
  have hsq_ge1 : (1 : R) ≤ (3 * (t * t) - 4) * (3 * (t * t) - 4) := by
    have hneg : (3 * (t * t) - 4) * (3 * (t * t) - 4) = (4 - 3 * (t * t)) * (4 - 3 * (t * t)) := by
      have h : 3 * (t * t) - 4 = -(4 - 3 * (t * t)) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
      rw [h, R.neg_mul, R.mul_neg, R.neg_neg]
    rw [hneg]
    have h2 := R.mul_le_mul_of_nonneg_right h1le (R.le_trans (R.le_of_lt R.zero_lt_one) h1le)
    rw [R.one_mul] at h2
    exact R.le_trans h1le h2
  rw [gammaX'_eq]
  have hnn := R.sq_nonneg (RPoly.eval (RPoly.deriv gammaYPoly) t)
  have hadd := R.add_le_add_right hnn ((3 * (t * t) - 4) * (3 * (t * t) - 4))
  rw [R.zero_add, R.add_comm] at hadd
  exact R.le_trans hsq_ge1 hadd

theorem gammaSpeed_zero : gammaSpeed 0 = 4 := by
  unfold gammaSpeed
  rw [gammaX'_eq 0, gammaY'_zero, R.mul_zero, R.mul_zero, R.add_zero, R.sub_eq_add_neg, R.zero_add,
      R.neg_mul, R.mul_neg, R.neg_neg]
  exact R.sqrt_sq (R.ofNat_nonneg 4)

-- Restriction of RBiPoly to gamma(t) as a univariate polynomial in RPoly
def restrictGamma : RBiPoly → RPoly
  | [] => []
  | p :: ps => RPoly.add (RPoly.comp p gammaXPoly) (RPoly.mul gammaYPoly (restrictGamma ps))

theorem eval_restrictGamma (P : RBiPoly) (t : R) :
    RPoly.eval (restrictGamma P) t = eval P (gammaX t) (gammaY t) := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    simp only [restrictGamma, eval, RPoly.eval_add, RPoly.eval_comp, RPoly.eval_mul, ih]
    rfl

theorem gammaXPoly_degLe : RPoly.degLe gammaXPoly 3 := fun k hk => by
  cases k with | zero => omega | succ k =>
  cases k with | zero => omega | succ k =>
  cases k with | zero => omega | succ k =>
  cases k with | zero => omega | succ _ => rfl

theorem gammaYPoly_degLe : RPoly.degLe gammaYPoly 4 := fun k hk => by
  cases k with | zero => omega | succ k =>
  cases k with | zero => omega | succ k =>
  cases k with | zero => omega | succ k =>
  cases k with | zero => omega | succ k =>
  cases k with | zero => omega | succ _ => rfl

theorem degLe_restrictGamma : ∀ (P : RBiPoly) (n : Nat), totalDegLe P n →
    RPoly.degLe (restrictGamma P) (4 * n) := by
  intro P
  induction P with
  | nil => intro n _ _ _; rfl
  | cons p ps ih =>
    intro n hdeg
    unfold restrictGamma
    have hp : RPoly.degLe p n := fun i hi => hdeg 0 i (by omega)
    have hcomp : RPoly.degLe (RPoly.comp p gammaXPoly) (4 * n) :=
      RPoly.degLe_of_le (RPoly.degLe_comp hp gammaXPoly_degLe) (by omega)
    cases n with
    | zero =>
      have hps0 : ∀ j i, RPoly.coeff (coeffY ps j) i = 0 := fun j i => hdeg (j + 1) i (by omega)
      have hrg0 : ∀ k, RPoly.coeff (restrictGamma ps) k = 0 := by
        clear hp hcomp hdeg ih
        induction ps with
        | nil => intro _; rfl
        | cons q qs ihq =>
          intro k; unfold restrictGamma
          rw [RPoly.coeff_add]
          have hq0 : ∀ i, RPoly.coeff q i = 0 := fun i => hps0 0 i
          have hqc : RPoly.coeff (RPoly.comp q gammaXPoly) k = 0 := by
            have hqd0 : RPoly.degLe q 0 := fun i _ => hq0 i
            have hd0 : RPoly.degLe (RPoly.comp q gammaXPoly) 0 := by
              have := RPoly.degLe_comp hqd0 gammaXPoly_degLe
              rwa [Nat.zero_mul] at this
            cases k with
            | zero =>
              have hev : RPoly.eval (RPoly.comp q gammaXPoly) 0 = RPoly.coeff (RPoly.comp q gammaXPoly) 0 :=
                RPoly.degLe_zero_const hd0 0
              rw [← hev, RPoly.eval_comp, RPoly.degLe_zero_const hqd0, hq0 0]
            | succ k => exact hd0 (k + 1) (by omega)
          rw [hqc, R.zero_add]
          exact RPoly.coeff_mul_zero_right gammaYPoly (restrictGamma qs) (ihq (fun j i => hps0 (j + 1) i)) k
      exact RPoly.degLe_add hcomp (fun k _ => RPoly.coeff_mul_zero_right gammaYPoly (restrictGamma ps) hrg0 k)
    | succ m =>
      have hps : totalDegLe ps m := fun j i hij => hdeg (j + 1) i (by omega)
      have hmul : RPoly.degLe (RPoly.mul gammaYPoly (restrictGamma ps)) (4 * (m + 1)) := by
        have h := RPoly.degLe_mul gammaYPoly_degLe (ih m hps)
        have heq : 4 + 4 * m = 4 * (m + 1) := by omega
        rwa [heq] at h
      exact RPoly.degLe_add hcomp hmul

-- Unit tangential derivative of P along K at gamma(t)
noncomputable def unitTangentialDeriv (P : RBiPoly) (t : R) : R :=
  RPoly.eval (RPoly.deriv (restrictGamma P)) t / gammaSpeed t

-- THEOREM (Upper Bound): K satisfies the tangential Markov inequality with exponent l = 2 and M = 64!
theorem tangential_markov_upper_bound (P : RBiPoly) (n : Nat) (hn : 1 ≤ n)
    (hdeg : totalDegLe P n) (B : R) (hB0 : 0 ≤ B)
    (hB : ∀ t : R, 0 ≤ t → t ≤ 1 → R.abs (eval P (gammaX t) (gammaY t)) ≤ B)
    (t : R) (ht1 : 0 ≤ t) (ht2 : t ≤ 1) :
    R.abs (unitTangentialDeriv P t) ≤ 64 * R.ofNat (n * n) * B := by
  have hrg_deg : RPoly.degLe (restrictGamma P) (4 * n) := degLe_restrictGamma P n hdeg
  have hrg_B : ∀ s : R, 0 ≤ s → s ≤ 1 → R.abs (RPoly.eval (restrictGamma P) s) ≤ B := fun s h1 h2 => by
    rw [eval_restrictGamma]; exact hB s h1 h2
  have hmark := RPoly.markov_unit_interval (4 * n) (by omega) (restrictGamma P) hrg_deg B hB0 hrg_B t ht1 ht2
  have hspd_ge : 1 ≤ gammaSpeed t := gammaSpeed_ge_one ht1 ht2
  have hspd_pos : 0 < gammaSpeed t := R.lt_of_lt_of_le R.zero_lt_one hspd_ge
  have hspd_ne : gammaSpeed t ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hspd_pos)
  have hinv_le1 : R.inv (gammaSpeed t) ≤ 1 := by
    have h1 := R.mul_le_mul_of_nonneg_right hspd_ge (R.le_of_lt (R.inv_pos hspd_pos))
    rwa [R.one_mul, R.mul_inv_cancel _ hspd_ne] at h1
  unfold unitTangentialDeriv
  change R.abs (RPoly.eval (RPoly.deriv (restrictGamma P)) t * R.inv (gammaSpeed t)) ≤ 64 * R.ofNat (n * n) * B
  rw [R.abs_mul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hspd_pos))]
  have hdiv_le : R.abs (RPoly.eval (RPoly.deriv (restrictGamma P)) t) * R.inv (gammaSpeed t) ≤
                 R.abs (RPoly.eval (RPoly.deriv (restrictGamma P)) t) := by
    have := R.mul_le_mul_of_nonneg_left hinv_le1 (R.abs_nonneg (RPoly.eval (RPoly.deriv (restrictGamma P)) t))
    rwa [R.mul_one] at this
  have h64 : R.ofNat (4 * (4 * n) * (4 * n)) = 64 * R.ofNat (n * n) := by
    change R.ofNat (4 * (4 * n) * (4 * n)) = R.ofNat 64 * R.ofNat (n * n)
    rw [← R.ofNat_mul]; congr 1; grind
  rw [h64] at hmark
  exact R.le_trans hdiv_le hmark

-- THEOREM (Lower Bound): P_n(x, y) = T_n(1 + 2x/3) has ||P_n||_K ≤ 1 and |D_T P_n(0, 0)| = (2/3) * n^2!
noncomputable def testPoly (n : Nat) : RBiPoly :=
  liftX (RPoly.comp (RPoly.chebT n) [1, (2 : R) / 3])

theorem testPoly_degLe (n : Nat) : totalDegLe (testPoly n) n := by
  apply totalDegLe_liftX
  have hlin : RPoly.degLe ([1, (2 : R) / 3] : RPoly) 1 := fun k hk => by
    cases k with | zero => omega | succ k => cases k with | zero => omega | succ _ => rfl
  have := RPoly.degLe_comp (RPoly.chebT_degLe n) hlin
  rwa [Nat.mul_one] at this

theorem testPoly_bound_on_K (n : Nat) (t : R) (ht1 : 0 ≤ t) (ht2 : t ≤ 1) :
    R.abs (eval (testPoly n) (gammaX t) (gammaY t)) ≤ 1 := by
  simp only [testPoly, liftX, eval, R.mul_zero, R.add_zero, RPoly.eval_comp]
  apply RPoly.chebT_abs_le_one n
  · -- -1 ≤ 1 + (2/3) * gammaX t  (since gammaX t ≥ gammaX 1 = -3)
    have hx_ge : -3 ≤ gammaX t := by
      have h1 : gammaX 1 = -3 := by
        rw [gammaX_eq, R.one_mul, R.one_mul]
        have h4 : (4 : R) = 1 + 3 := by change R.ofNat 4 = R.ofNat 1 + R.ofNat 3; rw [← R.ofNat_add]
        rw [h4, R.sub_eq_add_neg, R.neg_add, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [← h1]
      by_cases heq : t = 1
      · rw [heq]; exact R.le_refl _
      · exact R.le_of_lt (gammaX_strict_anti ht1 ht2 (R.le_of_lt R.zero_lt_one) (R.le_refl 1) ⟨ht2, heq⟩)
    have h3pos : (0 : R) < 3 := R.ofNat_pos (by decide)
    have h3ne : (3 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h3pos)
    have h23pos : (0 : R) < (2 : R) / 3 := R.mul_pos R.two_pos (R.inv_pos h3pos)
    have hm := R.mul_le_mul_of_nonneg_left hx_ge (R.le_of_lt h23pos)
    have hval : (2 : R) / 3 * (-3) = -2 := by
      rw [R.mul_neg, R.mul_div_cancel h3ne]
    rw [hval] at hm
    have hadd := R.add_le_add_right hm 1
    have hlhs : -2 + 1 = (-1 : R) := by
      rw [R.two_eq_one_add_one, R.neg_add, R.add_assoc, R.neg_add_cancel, R.add_zero]
    rw [hlhs, R.add_comm _ 1] at hadd
    simp only [RPoly.eval, R.mul_zero, R.add_zero]
    rwa [R.mul_comm (gammaX t)]
  · -- 1 + (2/3) * gammaX t ≤ 1  (since gammaX t ≤ gammaX 0 = 0)
    have hx_le : gammaX t ≤ 0 := by
      have h0 : gammaX 0 = 0 := by rw [gammaX_eq, R.zero_mul]
      rw [← h0]
      by_cases heq : 0 = t
      · rw [← heq]; exact R.le_refl _
      · exact R.le_of_lt (gammaX_strict_anti (R.le_refl 0) (R.le_of_lt R.zero_lt_one) ht1 ht2 ⟨ht1, heq⟩)
    have h3pos : (0 : R) < 3 := R.ofNat_pos (by decide)
    have h23pos : (0 : R) < (2 : R) / 3 := R.mul_pos R.two_pos (R.inv_pos h3pos)
    have hm := R.mul_le_mul_of_nonneg_left hx_le (R.le_of_lt h23pos)
    rw [R.mul_zero] at hm
    have hadd := R.add_le_add_right hm 1
    rw [R.zero_add, R.add_comm _ 1] at hadd
    simp only [RPoly.eval, R.mul_zero, R.add_zero]
    rwa [R.mul_comm (gammaX t)]

theorem testPoly_deriv_at_origin (n : Nat) :
    R.abs (unitTangentialDeriv (testPoly n) 0) = ((2 : R) / 3) * R.ofNat (n * n) := by
  unfold unitTangentialDeriv
  rw [gammaSpeed_zero]
  have hrg : restrictGamma (testPoly n) =
      RPoly.add (RPoly.comp (RPoly.comp (RPoly.chebT n) [1, (2 : R) / 3]) gammaXPoly)
                (RPoly.mul gammaYPoly []) := rfl
  have hmul_nil : ∀ t, RPoly.eval (RPoly.deriv (RPoly.mul gammaYPoly [])) t = 0 := fun t => by
    rw [RPoly.eval_deriv_mul]; simp [RPoly.eval, RPoly.deriv, R.mul_zero, R.add_zero]
  have hderiv : RPoly.eval (RPoly.deriv (restrictGamma (testPoly n))) 0 =
      R.ofNat (n * n) * ((2 : R) / 3) * (-4) := by
    rw [hrg, RPoly.eval_deriv_add, hmul_nil 0, R.add_zero, RPoly.eval_deriv_comp, RPoly.eval_deriv_comp]
    have hx0 : RPoly.eval gammaXPoly 0 = 0 := by change gammaX 0 = 0; rw [gammaX_eq, R.zero_mul]
    have hlin0 : RPoly.eval ([1, (2 : R) / 3] : RPoly) 0 = 1 := by simp [RPoly.eval, R.zero_mul, R.add_zero]
    have hlin' : RPoly.eval (RPoly.deriv ([1, (2 : R) / 3] : RPoly)) 0 = (2 : R) / 3 := by
      simp [RPoly.deriv, RPoly.add, RPoly.eval, R.mul_zero, R.add_zero]
    have hx'0 : RPoly.eval (RPoly.deriv gammaXPoly) 0 = -4 := by
      rw [gammaX'_eq 0, R.mul_zero, R.mul_zero, R.sub_eq_add_neg, R.zero_add]
    rw [hx0, hlin0, hlin', hx'0, RPoly.chebT_deriv_one n]
  rw [hderiv]
  have h4pos : (0 : R) < 4 := R.ofNat_pos (by decide)
  have h4ne : (4 : R) ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h4pos)
  have hdiv : R.ofNat (n * n) * ((2 : R) / 3) * (-4) / 4 = -(((2 : R) / 3) * R.ofNat (n * n)) := by
    change R.ofNat (n * n) * ((2 : R) / 3) * (-4) * R.inv 4 = -(((2 : R) / 3) * R.ofNat (n * n))
    rw [R.mul_assoc, R.neg_mul, R.mul_inv_cancel 4 h4ne, R.mul_neg, R.mul_one, R.mul_comm]
  rw [hdiv, R.abs_neg]
  have hnn : 0 ≤ ((2 : R) / 3) * R.ofNat (n * n) :=
    R.mul_nonneg (R.mul_nonneg (R.le_of_lt R.two_pos) (R.le_of_lt (R.inv_pos (R.ofNat_pos (by decide)))))
                 (R.ofNat_nonneg _)
  exact R.abs_of_nonneg hnn

-- No exponent l < 2 works (stated for every rational exponent k / m < 2, and in particular every l ∈ Nat with l < 2)!
theorem no_exponent_lt_two (M : R) (_hM : 0 < M) (k m : Nat) (_hm : 0 < m) (hkm : k < 2 * m) :
    ∃ n : Nat, 1 ≤ n ∧
      R.pow M m * R.pow (R.ofNat n) k < R.pow (R.abs (unitTangentialDeriv (testPoly n) 0)) m := by
  have h3pos : (0 : R) < 3 := R.ofNat_pos (by decide)
  have h23pos : (0 : R) < (2 : R) / 3 := R.mul_pos R.two_pos (R.inv_pos h3pos)
  have h23m_pos : 0 < R.pow ((2 : R) / 3) m := R.pow_pos h23pos m
  have h23m_ne : R.pow ((2 : R) / 3) m ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ h23m_pos)
  obtain ⟨N, hN⟩ := R.archimedean_nat (R.pow M m / R.pow ((2 : R) / 3) m)
  let n : Nat := N + 1
  refine ⟨n, by omega, ?_⟩
  rw [testPoly_deriv_at_origin n]
  have hpow_mul : ∀ (a b : R) (r : Nat), R.pow (a * b) r = R.pow a r * R.pow b r := by
    intro a b r
    induction r with
    | zero => simp [R.pow, R.mul_one]
    | succ r ih =>
      simp only [R.pow_succ, ih]
      rw [R.mul_assoc, ← R.mul_assoc (R.pow b r) a b, R.mul_comm (R.pow b r) a,
          R.mul_assoc a (R.pow b r) b, ← R.mul_assoc]
  have hpow_add : ∀ (a : R) (r s : Nat), R.pow a (r + s) = R.pow a r * R.pow a s := by
    intro a r s
    induction s with
    | zero => simp [R.pow, R.mul_one]
    | succ s ih => simp only [Nat.add_succ, R.pow_succ, ih, R.mul_assoc]
  have hpow_n2 : R.pow (R.ofNat (n * n)) m = R.pow (R.ofNat n) (2 * m) := by
    rw [R.ofNat_mul n n]
    clear h23m_pos h23m_ne hN _hm hkm
    induction m with
    | zero => rfl
    | succ r ih =>
      have h2r : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [R.pow_succ, ih, h2r, hpow_add, R.pow_succ, R.pow_succ, R.pow_zero, R.one_mul]
  rw [hpow_mul, hpow_n2]
  have hlt_n : R.pow M m / R.pow ((2 : R) / 3) m < R.ofNat n :=
    R.lt_of_le_of_lt hN (R.ofNat_lt_ofNat (by omega))
  have hm1 := R.mul_lt_mul_of_pos_left hlt_n h23m_pos
  rw [R.div_mul_cancel h23m_ne] at hm1
  have h2mk : 2 * m = k + (2 * m - k) := by omega
  have hge_n : R.ofNat n ≤ R.pow (R.ofNat n) (2 * m - k) := by
    have h1le_n : (1 : R) ≤ R.ofNat n := R.ofNat_le_ofNat (Nat.succ_le_succ (Nat.zero_le N))
    have hpow_ge1 : ∀ r : Nat, 1 ≤ R.pow (R.ofNat n) r := by
      intro r; induction r with
      | zero => exact R.le_refl 1
      | succ r ih =>
        rw [R.pow_succ]
        have := R.mul_le_mul_of_nonneg_left h1le_n (R.le_trans (R.le_of_lt R.zero_lt_one) ih)
        rw [R.mul_one] at this; exact R.le_trans ih this
    have heq : 2 * m - k = (2 * m - k - 1) + 1 := by omega
    rw [heq, R.pow_succ]
    have := R.mul_le_mul_of_nonneg_right (hpow_ge1 (2 * m - k - 1)) (R.ofNat_nonneg n)
    rwa [R.one_mul] at this
  have hnk_pos : 0 < R.pow (R.ofNat n) k := R.pow_pos (R.ofNat_pos (Nat.succ_pos N)) k
  have hm2 := R.mul_lt_mul_of_pos_right hm1 hnk_pos
  have hm3 : R.pow ((2 : R) / 3) m * R.ofNat n * R.pow (R.ofNat n) k ≤
             R.pow ((2 : R) / 3) m * R.pow (R.ofNat n) (2 * m) := by
    rw [h2mk, hpow_add]
    have h1 := R.mul_le_mul_of_nonneg_left hge_n (R.le_of_lt (R.mul_pos h23m_pos hnk_pos))
    rw [R.mul_assoc (R.pow ((2 : R) / 3) m), R.mul_assoc (R.pow ((2 : R) / 3) m)] at h1
    rwa [R.mul_assoc (R.pow ((2 : R) / 3) m), R.mul_comm (R.ofNat n)]
  exact R.lt_of_lt_of_le hm2 hm3

end RBiPoly

-- ============================================================================
-- Section 8: Complex Bivariate Polynomials, Irreducibility of F, Smallest
--            Complex Algebraic Curve, Multiplicity 3, and Main Disproof
-- ============================================================================

abbrev CBiPoly := List CPoly

namespace CBiPoly

def eval : CBiPoly → C → C → C
  | [], _, _ => 0
  | p :: ps, z, w => CPoly.eval p z + w * eval ps z w

def coeffW : CBiPoly → Nat → CPoly
  | [], _ => []
  | p :: _, 0 => p
  | _ :: ps, k + 1 => coeffW ps k

def add : CBiPoly → CBiPoly → CBiPoly
  | [], Q => Q
  | P, [] => P
  | p :: ps, q :: qs => CPoly.add p q :: add ps qs

def scaleZ (p : CPoly) : CBiPoly → CBiPoly
  | [] => []
  | q :: qs => CPoly.mul p q :: scaleZ p qs

def mul : CBiPoly → CBiPoly → CBiPoly
  | [], _ => []
  | p :: ps, Q => add (scaleZ p Q) ([] :: mul ps Q)

def isZeroW (P : CBiPoly) : Prop := ∀ j : Nat, CPoly.isZero (coeffW P j)
def hasDegW (P : CBiPoly) (d : Nat) : Prop := ¬ CPoly.isZero (coeffW P d) ∧ ∀ j : Nat, d < j → CPoly.isZero (coeffW P j)

-- F_C(z, w) = z^4 + 4*z^2*w - w^3 in C[z][w]
def F_C : CBiPoly := [[0, 0, 0, 0, 1], [0, 0, 4], [], [-1]]

theorem eval_F_C (z w : C) : eval F_C z w = z * z * (z * z) + 4 * (z * z) * w - w * w * w := by
  simp only [F_C, eval, CPoly.eval, C.mul_zero, C.add_zero, C.zero_add, C.mul_one, C.mul_neg, C.sub_eq_add_neg]
  rw [C.mul_add]
  have h1 : z * (z * (z * z)) = z * z * (z * z) := by rw [C.mul_assoc]
  have h2 : w * (z * (z * 4)) = 4 * (z * z) * w := by
    rw [C.mul_comm w, ← C.mul_assoc z z 4, C.mul_comm (z * z) 4]
  have h3 : w * -(w * w) = -(w * w * w) := by
    rw [C.mul_neg, C.mul_assoc]
  rw [h1, h2, h3, ← C.add_assoc]

theorem coeffW_add (P Q : CBiPoly) (j : Nat) (k : Nat) :
    CPoly.coeff (coeffW (add P Q) j) k = CPoly.coeff (coeffW P j) k + CPoly.coeff (coeffW Q j) k := by
  induction P generalizing Q j with
  | nil => cases Q <;> simp [add, coeffW, CPoly.coeff, C.zero_add]
  | cons p ps ih =>
    cases Q with
    | nil => simp [add, coeffW, CPoly.coeff, C.add_zero]
    | cons q qs =>
      cases j with
      | zero => exact CPoly.coeff_add p q k
      | succ j => exact ih qs j

theorem cpoly_mul_nil_coeff (p : CPoly) (k : Nat) : CPoly.coeff (CPoly.mul p []) k = 0 :=
  CPoly.coeff_mul_zero_right p [] (fun _ => rfl) k

theorem coeffW_scaleZ (p : CPoly) (Q : CBiPoly) (j : Nat) (k : Nat) :
    CPoly.coeff (coeffW (scaleZ p Q) j) k = CPoly.coeff (CPoly.mul p (coeffW Q j)) k := by
  induction Q generalizing j with
  | nil =>
    cases j <;> simp [scaleZ, coeffW, CPoly.coeff, cpoly_mul_nil_coeff]
  | cons q qs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem eval_add (P Q : CBiPoly) (z w : C) : eval (add P Q) z w = eval P z w + eval Q z w := by
  induction P generalizing Q with
  | nil => cases Q <;> simp [add, eval, C.zero_add]
  | cons p ps ih =>
    cases Q with
    | nil => simp [add, eval, C.add_zero]
    | cons q qs =>
      simp only [add, eval, CPoly.eval_add, ih qs, C.mul_add]
      rw [C.add_assoc, C.add_assoc, ← C.add_assoc (CPoly.eval q z),
          C.add_comm (CPoly.eval q z) (w * eval ps z w), C.add_assoc (w * eval ps z w)]

theorem eval_scaleZ (p : CPoly) (Q : CBiPoly) (z w : C) :
    eval (scaleZ p Q) z w = CPoly.eval p z * eval Q z w := by
  induction Q with
  | nil => simp [scaleZ, eval, C.mul_zero]
  | cons q qs ih =>
    simp only [scaleZ, eval, CPoly.eval_mul, ih, C.mul_add]
    rw [← C.mul_assoc, C.mul_comm w (CPoly.eval p z), C.mul_assoc]

theorem eval_mul (P Q : CBiPoly) (z w : C) : eval (mul P Q) z w = eval P z w * eval Q z w := by
  induction P with
  | nil => simp [mul, eval, C.zero_mul]
  | cons p ps ih =>
    simp only [mul, eval_add, eval_scaleZ, eval, CPoly.eval, ih, C.zero_add, C.add_mul, C.mul_assoc]

-- Leading w-degree of a product of nonzero CBiPolys
theorem exists_hasDegW_of_not_isZeroW : ∀ (P : CBiPoly), ¬ isZeroW P → ∃ d : Nat, hasDegW P d := by
  intro P
  induction P with
  | nil => intro h; exact False.elim (h (fun _ _ => rfl))
  | cons p ps ih =>
    intro h
    by_cases hps : isZeroW ps
    · have hp : ¬ CPoly.isZero p := by
        intro hp0; apply h; intro j
        cases j with | zero => exact hp0 | succ j => exact hps j
      exact ⟨0, hp, fun j hj => by cases j with | zero => omega | succ j => exact hps j⟩
    · obtain ⟨d, hd1, hd2⟩ := ih hps
      exact ⟨d + 1, hd1, fun j hj => by cases j with | zero => omega | succ j => exact hd2 j (by omega)⟩

theorem cpoly_mul_not_isZero {p q : CPoly} (hp : ¬ CPoly.isZero p) (hq : ¬ CPoly.isZero q) :
    ¬ CPoly.isZero (CPoly.mul p q) := by
  obtain ⟨dp, hdp⟩ := CPoly.exists_hasDeg_of_not_isZero p hp
  obtain ⟨dq, hdq⟩ := CPoly.exists_hasDeg_of_not_isZero q hq
  have hm := (CPoly.hasDeg_mul hdp hdq).1
  intro hz; exact hm.1 (hz (dp + dq))

theorem cpoly_mul_zero_left (p q : CPoly) (hp : CPoly.isZero p) :
    ∀ k, CPoly.coeff (CPoly.mul p q) k = 0 := by
  induction p with
  | nil => intro _; rfl
  | cons a as ih =>
    intro k; unfold CPoly.mul; rw [CPoly.coeff_add, CPoly.coeff_scale]
    have ha : a = 0 := hp 0
    rw [ha, C.zero_mul, C.zero_add]
    cases k with | zero => rfl | succ k => exact ih (fun m => hp (m + 1)) k

theorem cpoly_eval_zero_of_isZero (p : CPoly) (hp : CPoly.isZero p) (z : C) :
    CPoly.eval p z = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    have ha : a = 0 := hp 0
    simp only [CPoly.eval, ha, ih (fun k => hp (k + 1)), C.mul_zero, C.add_zero]

theorem cpoly_eval_eq_of_coeff_eq (a b : CPoly) (h0 : ∀ k, CPoly.coeff a k = CPoly.coeff b k) (z : C) :
    CPoly.eval a z = CPoly.eval b z := by
  induction a generalizing b with
  | nil =>
    exact (cpoly_eval_zero_of_isZero b (fun k => (h0 k).symm) z).symm
  | cons c cs ihc =>
    cases b with
    | nil => exact cpoly_eval_zero_of_isZero (c :: cs) h0 z
    | cons d ds =>
      have hcd : c = d := h0 0
      simp only [CPoly.eval, hcd, ihc ds (fun k => h0 (k + 1))]

theorem hasDegW_mul {P Q : CBiPoly} {dP dQ : Nat} (hP : hasDegW P dP) (hQ : hasDegW Q dQ) :
    hasDegW (mul P Q) (dP + dQ) ∧
    (∀ k : Nat, CPoly.coeff (coeffW (mul P Q) (dP + dQ)) k =
                CPoly.coeff (CPoly.mul (coeffW P dP) (coeffW Q dQ)) k) := by
  induction P generalizing dP with
  | nil => exact False.elim (hP.1 (fun _ => rfl))
  | cons p ps ih =>
    unfold mul
    cases dP with
    | zero =>
      have hps : ∀ j, CPoly.isZero (coeffW ps j) := fun j => hP.2 (j + 1) (by omega)
      have hmul0 : ∀ j k, CPoly.coeff (coeffW (mul ps Q) j) k = 0 := by
        clear hP ih hQ
        induction ps with
        | nil => intro _ _; rfl
        | cons r rs ihr =>
          intro j k; unfold mul
          rw [coeffW_add, coeffW_scaleZ, cpoly_mul_zero_left r _ (hps 0) k, C.zero_add]
          cases j with | zero => rfl | succ j => exact ihr (fun m => hps (m + 1)) j k
      have hlead : ∀ k, CPoly.coeff (coeffW (add (scaleZ p Q) ([] :: mul ps Q)) (0 + dQ)) k =
                        CPoly.coeff (CPoly.mul p (coeffW Q dQ)) k := by
        intro k; rw [Nat.zero_add, coeffW_add, coeffW_scaleZ]
        cases dQ with
        | zero => simp [coeffW, CPoly.coeff, C.add_zero]
        | succ m => simp [coeffW, hmul0 m k, C.add_zero]
      refine ⟨⟨fun hz => cpoly_mul_not_isZero hP.1 hQ.1 (fun k => by change CPoly.coeff (CPoly.mul p (coeffW Q dQ)) k = 0; rw [← hlead k]; exact hz k), ?_⟩, hlead⟩
      intro j hj k
      rw [coeffW_add, coeffW_scaleZ, CPoly.coeff_mul_zero_right p _ (hQ.2 j (by omega)) k, C.zero_add]
      cases j with | zero => rfl | succ m => exact hmul0 m k
    | succ dP' =>
      have hps : hasDegW ps dP' := ⟨hP.1, fun j hj => hP.2 (j + 1) (by omega)⟩
      obtain ⟨⟨hd1, hd2⟩, hlead⟩ := ih hps
      have heq : dP' + 1 + dQ = (dP' + dQ) + 1 := by omega
      have hcoeff : ∀ k, CPoly.coeff (coeffW (add (scaleZ p Q) ([] :: mul ps Q)) (dP' + 1 + dQ)) k =
                         CPoly.coeff (CPoly.mul (coeffW ps dP') (coeffW Q dQ)) k := by
        intro k
        rw [heq, coeffW_add, coeffW_scaleZ, CPoly.coeff_mul_zero_right p _ (hQ.2 (dP' + dQ + 1) (by omega)) k,
            C.zero_add]
        exact hlead k
      refine ⟨⟨fun hz => cpoly_mul_not_isZero hP.1 hQ.1 (fun k => by change CPoly.coeff (CPoly.mul (coeffW ps dP') (coeffW Q dQ)) k = 0; rw [← hcoeff k]; exact hz k), ?_⟩, hcoeff⟩
      intro j hj k
      rw [coeffW_add, coeffW_scaleZ, CPoly.coeff_mul_zero_right p _ (hQ.2 j (by omega)) k, C.zero_add]
      cases j with | zero => omega | succ m => exact hd2 m (by omega) k

-- IRREDUCIBILITY OF F_C IN C[z, w]!
def isConst (P : CBiPoly) : Prop := hasDegW P 0 ∧ CPoly.hasDeg (coeffW P 0) 0

theorem F_C_irreducible_over_C (G H : CBiPoly)
    (hfac : ∀ j k : Nat, CPoly.coeff (coeffW F_C j) k = CPoly.coeff (coeffW (mul G H) j) k) :
    isConst G ∨ isConst H := by
  have hF_degW : hasDegW F_C 3 := by
    refine ⟨fun hz => ?_, fun j hj k => ?_⟩
    · have h0 := hz 0; simp [F_C, coeffW, CPoly.coeff] at h0
      have h1 : (1 : C) = 0 := by have := congrArg (fun t => -t) h0; rwa [C.neg_neg, C.neg_zero] at this
      exact C.zero_ne_one h1.symm
    · cases j with | zero => omega | succ j =>
      cases j with | zero => omega | succ j =>
      cases j with | zero => omega | succ j =>
      cases j with | zero => omega | succ _ => rfl
  have hG_nz : ¬ isZeroW G := by
    intro hG0
    have hmul0 : ∀ j k, CPoly.coeff (coeffW (mul G H) j) k = 0 := by
      clear hfac
      induction G with
      | nil => intro _ _; rfl
      | cons g gs ih =>
        intro j k; unfold mul; rw [coeffW_add, coeffW_scaleZ, cpoly_mul_zero_left g _ (hG0 0) k, C.zero_add]
        cases j with | zero => rfl | succ m => exact ih (fun r => hG0 (r + 1)) m k
    exact hF_degW.1 (fun k => by rw [hfac 3 k]; exact hmul0 3 k)
  have hH_nz : ¬ isZeroW H := by
    intro hH0
    have hmul0 : ∀ j k, CPoly.coeff (coeffW (mul G H) j) k = 0 := by
      clear hfac hG_nz
      induction G with
      | nil => intro _ _; rfl
      | cons g gs ih =>
        intro j k; unfold mul; rw [coeffW_add, coeffW_scaleZ,
          CPoly.coeff_mul_zero_right g _ (hH0 j) k, C.zero_add]
        cases j with | zero => rfl | succ m => exact ih m k
    exact hF_degW.1 (fun k => by rw [hfac 3 k]; exact hmul0 3 k)
  obtain ⟨dG, hdG⟩ := exists_hasDegW_of_not_isZeroW G hG_nz
  obtain ⟨dH, hdH⟩ := exists_hasDegW_of_not_isZeroW H hH_nz
  obtain ⟨hGH_deg, hGH_lead⟩ := hasDegW_mul hdG hdH
  -- dG + dH = 3
  have hd_sum : dG + dH = 3 := by
    by_cases hlt : dG + dH < 3
    · exact False.elim (hF_degW.1 (fun k => by rw [hfac 3 k]; exact hGH_deg.2 3 hlt k))
    · by_cases hgt : 3 < dG + dH
      · exact False.elim (hGH_deg.1 (fun k => by rw [← hfac (dG + dH) k]; exact hF_degW.2 (dG + dH) hgt k))
      · omega
  -- Leading w-coefficient of G * H is -1 (degree 0 in z), so both lead(G) and lead(H) have degree 0 in z!
  obtain ⟨dzG, hdzG⟩ := CPoly.exists_hasDeg_of_not_isZero (coeffW G dG) hdG.1
  obtain ⟨dzH, hdzH⟩ := CPoly.exists_hasDeg_of_not_isZero (coeffW H dH) hdH.1
  have hlead_deg := (CPoly.hasDeg_mul hdzG hdzH).1
  have hdz_sum : dzG + dzH = 0 := by
    by_cases hpos : 0 < dzG + dzH
    · exfalso
      have h0 : CPoly.coeff (CPoly.mul (coeffW G dG) (coeffW H dH)) (dzG + dzH) = 0 := by
        rw [← hGH_lead (dzG + dzH), ← hfac (dG + dH) (dzG + dzH), hd_sum]
        cases h : dzG + dzH with | zero => omega | succ _ => rfl
      exact hlead_deg.1 h0
    · omega
  have hdzG0 : dzG = 0 := by omega
  have hdzH0 : dzH = 0 := by omega
  rw [hdzG0] at hdzG; rw [hdzH0] at hdzH
  -- If dG = 0, G is a nonzero constant; if dH = 0, H is a nonzero constant!
  by_cases hdG0 : dG = 0
  · exact Or.inl ⟨hdG0 ▸ hdG, hdG0 ▸ hdzG⟩
  · by_cases hdH0 : dH = 0
    · exact Or.inr ⟨hdH0 ▸ hdH, hdH0 ▸ hdzH⟩
    · -- Otherwise (dG = 1 ∧ dH = 2) ∨ (dG = 2 ∧ dH = 1). In either case, there is a linear factor in w!
      -- Extract a factor L with hasDegW L 1 and leading coeff c ≠ 0 (degree 0 in z), such that ∀ z w, eval F_C z w = eval L z w * eval M z w!
      have hlin : ∃ L M : CBiPoly, hasDegW L 1 ∧ CPoly.hasDeg (coeffW L 1) 0 ∧
          ∀ z w : C, eval F_C z w = eval L z w * eval M z w := by
        have heval_eq : ∀ z w : C, eval F_C z w = eval G z w * eval H z w := by
          intro z w
          rw [← eval_mul]
          -- Two CBiPolys with identical coefficients have identical eval!
          have hce : ∀ A B : CBiPoly, (∀ j k, CPoly.coeff (coeffW A j) k = CPoly.coeff (coeffW B j) k) →
              eval A z w = eval B z w := by
            intro A
            induction A with
            | nil =>
              intro B hAB
              induction B with
              | nil => rfl
              | cons b bs ihb =>
                simp only [eval, cpoly_eval_zero_of_isZero b (fun k => (hAB 0 k).symm) z,
                           ← ihb (fun j k => hAB (j + 1) k), C.mul_zero, C.add_zero]
            | cons a as iha =>
              intro B hAB
              cases B with
              | nil =>
                simp only [eval, cpoly_eval_zero_of_isZero a (fun k => hAB 0 k) z,
                           iha [] (fun j k => hAB (j + 1) k), C.mul_zero, C.add_zero]
              | cons b bs =>
                simp only [eval, cpoly_eval_eq_of_coeff_eq a b (fun k => hAB 0 k) z,
                           iha bs (fun j k => hAB (j + 1) k)]
          exact hce F_C (mul G H) hfac
        by_cases hdG1 : dG = 1
        · exact ⟨G, H, hdG1 ▸ hdG, hdG1 ▸ hdzG, heval_eq⟩
        · have hdH1 : dH = 1 := by omega
          exact ⟨H, G, hdH1 ▸ hdH, hdH1 ▸ hdzH, fun z w => by rw [heval_eq z w, C.mul_comm]⟩
      exfalso
      obtain ⟨L, M, hL1, hLc, hLM⟩ := hlin
      -- L(z, w) = p(z) + c * w where c = coeff (coeffW L 1) 0 ≠ 0!
      -- Substitute w = -c^{-1} * p(z) (or even simpler: evaluate at w = -p(z) / c, wait: we have C.inv?
      -- Even simpler without C.inv: scale F_C(z, w) by c^3! Then (c*w)^3 - 4*c^2*z^2*(c*w) - c^3*z^4 = 0 at c*w = -p(z)!)
      -- YES!! ZERO C.inv NEEDED!!
      -- Substitute c * w = -p(z) into c^3 * F_C(z, w) = c^3 * (p(z) + c*w) * M(z, w) = 0!
      -- Wait: in C[z], let c = CPoly.coeff (coeffW L 1) 0 ≠ 0 and p = CPoly.neg (coeffW L 0)!
      -- Wait: for EVERY z ∈ C, we can't plug w = p(z)/c without C.inv, UNLESS we define C.inv (5 lines: conj z / normSq z)!
      -- Let's just prove C.inv in 5 lines right here!
      let c : C := CPoly.coeff (coeffW L 1) 0
      have hc_ne : c ≠ 0 := hLc.1
      have hns_pos : 0 < C.normSq c := ⟨C.normSq_nonneg c, fun h0 => hc_ne (C.normSq_eq_zero h0.symm)⟩
      let cinv : C := ⟨c.re / C.normSq c, -(c.im / C.normSq c)⟩
      have hcinv : c * cinv = 1 := by
        have hns_ne : C.normSq c ≠ 0 := fun h0 => R.lt_irrefl 0 (h0 ▸ hns_pos)
        apply C.ext
        · change c.re * (c.re * R.inv (C.normSq c)) - c.im * -(c.im * R.inv (C.normSq c)) = 1
          rw [R.sub_eq_add_neg, R.mul_neg, R.neg_neg, ← R.mul_assoc, ← R.mul_assoc, ← R.add_mul]
          exact R.mul_inv_cancel (C.normSq c) hns_ne
        · change c.re * -(c.im * R.inv (C.normSq c)) + c.im * (c.re * R.inv (C.normSq c)) = 0
          rw [R.mul_neg, ← R.mul_assoc, ← R.mul_assoc, R.mul_comm c.im c.re, R.neg_add_cancel]
      -- Define r(z) = -cinv * coeffW L 0 ∈ CPoly!
      let r : CPoly := CPoly.scale (-cinv) (coeffW L 0)
      -- Then for all z, eval L z (eval r z) = 0, so eval F_C z (eval r z) = 0!
      have hFr : ∀ z : C, CPoly.eval (CPoly.sub (CPoly.add [0, 0, 0, 0, 1] (CPoly.mul [0, 0, 4] r))
                                                 (CPoly.mul r (CPoly.mul r r))) z = 0 := by
        intro z
        have hL_eval : eval L z (CPoly.eval r z) = 0 := by
          -- L has w-degree 1, so eval L z w = eval (coeffW L 0) z + w * c!
          have hL_form : ∀ w : C, eval L z w = CPoly.eval (coeffW L 0) z + w * c := by
            intro w
            cases L with
            | nil => exact False.elim (hL1.1 (fun _ => rfl))
            | cons l0 ls =>
              cases ls with
              | nil => exact False.elim (hL1.1 (fun _ => rfl))
              | cons l1 ls' =>
                have hls'_0 : eval ls' z w = 0 := by
                  have hz : ∀ j, CPoly.isZero (coeffW ls' j) := fun j => hL1.2 (j + 2) (by omega)
                  have hev0 : ∀ P : CBiPoly, (∀ j, CPoly.isZero (coeffW P j)) → eval P z w = 0 := by
                    intro P hP
                    induction P with
                    | nil => rfl
                    | cons q qs ihq =>
                      simp only [eval, cpoly_eval_zero_of_isZero q (hP 0) z,
                                 ihq (fun j => hP (j + 1)), C.mul_zero, C.add_zero]
                  exact hev0 ls' hz
                have hl1_c : CPoly.eval l1 z = c := by
                  have h1 : ∀ k, 0 < k → CPoly.coeff l1 k = 0 := hLc.2
                  cases l1 with
                  | nil => rfl
                  | cons a as =>
                    simp only [CPoly.eval, cpoly_eval_zero_of_isZero as (fun k => h1 (k + 1) (by omega)) z,
                               C.mul_zero, C.add_zero]; rfl
                simp only [eval, coeffW, hls'_0, C.mul_zero, C.add_zero, hl1_c]
          rw [hL_form, CPoly.eval_scale, C.neg_mul, C.neg_mul, C.mul_comm (cinv * _), ← C.mul_assoc,
              hcinv, C.one_mul, C.add_neg_cancel]
        have hF0 : eval F_C z (CPoly.eval r z) = 0 := by rw [hLM z (CPoly.eval r z), hL_eval, C.zero_mul]
        rw [eval_F_C] at hF0
        simp only [CPoly.eval_sub, CPoly.eval_add, CPoly.eval_mul, CPoly.eval,
                   C.mul_zero, C.add_zero, C.zero_add, C.mul_one]
        have h1 : z * (z * (z * z)) = z * z * (z * z) := by rw [C.mul_assoc]
        have h2 : z * (z * 4) * CPoly.eval r z = 4 * (z * z) * CPoly.eval r z := by
          rw [← C.mul_assoc z z 4, C.mul_comm (z * z) 4]
        have h3 : CPoly.eval r z * (CPoly.eval r z * CPoly.eval r z) = CPoly.eval r z * CPoly.eval r z * CPoly.eval r z := by
          rw [← C.mul_assoc]
        rw [h1, h2, h3]
        exact hF0
      -- Therefore the polynomial P_r(z) = z^4 + 4*z^2*r(z) - r(z)^3 is identically zero!
      let P_r := CPoly.sub (CPoly.add [0, 0, 0, 0, 1] (CPoly.mul [0, 0, 4] r)) (CPoly.mul r (CPoly.mul r r))
      have hPr_zero : CPoly.isZero P_r :=
        CPoly.isZero_of_eval_unit_zero P_r (fun t _ _ => hFr (C.ofR t))
      -- Compare degrees of z^4 (deg 4), 4*z^2*r (deg dr + 2), r^3 (deg 3*dr): impossible!
      by_cases hr0 : CPoly.isZero r
      · -- r = 0 => coeff P_r 4 = 1 ≠ 0!
        have h4 : CPoly.coeff P_r 4 = 1 := by
          dsimp [P_r]
          rw [CPoly.sub, CPoly.coeff_add, CPoly.coeff_add, CPoly.coeff_neg,
              CPoly.coeff_mul_zero_right [0, 0, 4] r hr0 4,
              CPoly.coeff_mul_zero_right r (CPoly.mul r r) (CPoly.coeff_mul_zero_right r r hr0) 4]
          simp [CPoly.coeff, C.neg_zero, C.add_zero]
        exact C.zero_ne_one (by rw [← h4, hPr_zero 4])
      · obtain ⟨dr, hdr⟩ := CPoly.exists_hasDeg_of_not_isZero r hr0
        have h4z2 : CPoly.hasDeg ([0, 0, 4] : CPoly) 2 := by
          refine ⟨?_, fun k hk => ?_⟩
          · simp [CPoly.coeff]; intro h0
            have : (4 : R) = 0 := congrArg C.re h0
            exact R.lt_irrefl 0 (this ▸ R.ofNat_pos (by decide))
          · cases k with | zero => omega | succ k =>
            cases k with | zero => omega | succ k =>
            cases k with | zero => omega | succ _ => rfl
        have hterm2 := (CPoly.hasDeg_mul h4z2 hdr).1
        have hr2 := (CPoly.hasDeg_mul hdr hdr).1
        have hr3 := (CPoly.hasDeg_mul hdr hr2).1
        by_cases hdr_le1 : dr ≤ 1
        · -- Unique top degree is 4 (since 2 + dr ≤ 3 < 4 and dr + (dr + dr) ≤ 3 < 4)!
          have h4 : CPoly.coeff P_r 4 = 1 := by
            dsimp [P_r]
            rw [CPoly.sub, CPoly.coeff_add, CPoly.coeff_add, CPoly.coeff_neg,
                hterm2.2 4 (by omega), hr3.2 4 (by omega)]
            simp [CPoly.coeff, C.neg_zero, C.add_zero]
          exact C.zero_ne_one (by rw [← h4, hPr_zero 4])
        · -- dr ≥ 2: unique top degree is 3*dr (since 3*dr > 4 and 3*dr > 2 + dr)!
          have htop : CPoly.coeff P_r (dr + (dr + dr)) = -CPoly.coeff (CPoly.mul r (CPoly.mul r r)) (dr + (dr + dr)) := by
            dsimp [P_r]
            rw [CPoly.sub, CPoly.coeff_add, CPoly.coeff_add, CPoly.coeff_neg, hterm2.2 (dr + (dr + dr)) (by omega)]
            have hz4 : CPoly.coeff ([0, 0, 0, 0, 1] : CPoly) (dr + (dr + dr)) = 0 := by
              have hge : 5 ≤ dr + (dr + dr) := by omega
              cases h : dr + (dr + dr) with | zero => omega | succ k =>
              cases k with | zero => omega | succ k =>
              cases k with | zero => omega | succ k =>
              cases k with | zero => omega | succ k =>
              cases k with | zero => omega | succ _ => rfl
            rw [hz4, C.add_zero, C.zero_add]
          have h0 := hPr_zero (dr + (dr + dr))
          rw [htop] at h0
          have hpos0 : CPoly.coeff (CPoly.mul r (CPoly.mul r r)) (dr + (dr + dr)) = 0 := by
            have := congrArg (fun t => -t) h0; rwa [C.neg_neg, C.neg_zero] at this
          exact hr3.1 hpos0

-- SMALLEST COMPLEX ALGEBRAIC CURVE: if Q ∈ C[z, w] vanishes on K, then F_C divides Q!
-- Step 1: Division by F_C = -w^3 + 4z^2 w + z^4 in C[z][w] (reducing w-degree to ≤ 2)
def divRemF_aux : Nat → CBiPoly → CBiPoly × CPoly × CPoly × CPoly
  | 0, Q => ([], coeffW Q 0, coeffW Q 1, coeffW Q 2)
  | n + 1, Q =>
    -- Q = q_0 + w * Q_tail; recursively divide Q_tail = S' * F_C + r0 + r1*w + r2*w^2
    -- Then Q = (w * S') * F_C + q_0 + r0*w + r1*w^2 + r2*w^3
    -- Substitute w^3 = -F_C + z^4 + 4*z^2*w:
    -- Q = (-r2 + w * S') * F_C + (q_0 + r2*z^4) + (r0 + 4*z^2*r2)*w + r1*w^2!
    match Q with
    | [] => ([], [], [], [])
    | q0 :: qs =>
      let (S', r0, r1, r2) := divRemF_aux n qs
      (CPoly.neg r2 :: S',
       CPoly.add q0 (CPoly.mul [0, 0, 0, 0, 1] r2),
       CPoly.add r0 (CPoly.mul [0, 0, 4] r2),
       r1)

theorem divRemF_eval : ∀ (n : Nat) (Q : CBiPoly) (z w : C),
    Q.length ≤ n + 3 →
    let (S, r0, r1, r2) := divRemF_aux n Q
    eval Q z w = eval S z w * eval F_C z w +
                 (CPoly.eval r0 z + w * CPoly.eval r1 z + w * w * CPoly.eval r2 z) := by
  intro n
  induction n with
  | zero =>
    intro Q z w hlen
    dsimp [divRemF_aux]
    cases Q with
    | nil => simp [eval, coeffW, CPoly.eval, C.zero_mul, C.mul_zero, C.add_zero]
    | cons q0 qs1 =>
      cases qs1 with
      | nil => simp [eval, coeffW, CPoly.eval, C.zero_mul, C.mul_zero, C.add_zero, C.zero_add]
      | cons q1 qs2 =>
        cases qs2 with
        | nil => simp [eval, coeffW, CPoly.eval, C.zero_mul, C.mul_zero, C.add_zero, C.zero_add]
        | cons q2 qs3 =>
          cases qs3 with
          | nil =>
            simp only [eval, coeffW, C.zero_mul, C.zero_add, C.mul_zero, C.add_zero, C.mul_add, C.add_assoc]
            rw [← C.mul_assoc]
          | cons _ _ => simp at hlen
  | succ k ih =>
    intro Q z w hlen
    cases Q with
    | nil => simp [divRemF_aux, eval, CPoly.eval, C.zero_mul, C.mul_zero, C.add_zero]
    | cons q0 qs =>
      have hlen' : qs.length ≤ k + 3 := by simp at hlen; omega
      have ih' := ih qs z w hlen'
      dsimp only [divRemF_aux]
      let S' := (divRemF_aux k qs).1
      let r0 := (divRemF_aux k qs).2.1
      let r1 := (divRemF_aux k qs).2.2.1
      let r2 := (divRemF_aux k qs).2.2.2
      change eval (q0 :: qs) z w =
             eval (CPoly.neg r2 :: S') z w * eval F_C z w +
             (CPoly.eval (CPoly.add q0 (CPoly.mul [0, 0, 0, 0, 1] r2)) z +
              w * CPoly.eval (CPoly.add r0 (CPoly.mul [0, 0, 4] r2)) z +
              w * w * CPoly.eval r1 z)
      simp only [eval, ih', CPoly.eval_neg, CPoly.eval_add, CPoly.eval_mul, CPoly.eval,
                 C.mul_zero, C.add_zero, C.zero_add, C.mul_one]
      rw [eval_F_C z w]
      -- Pure ring identity:
      -- LHS = q0 + w * (S'*F + (r0 + w*r1 + w^2*r2))
      -- RHS = (-r2 + w*S')*F + ((q0 + z^4*r2) + w*(r0 + 4*z^2*r2) + w^2*r1)
      -- Since -r2*F = -r2*(z^4 + 4*z^2*w - w^3) = -r2*z^4 - 4*z^2*w*r2 + w^3*r2, the z^4 and 4z^2w terms cancel!
      let A := CPoly.eval q0 z
      let B := CPoly.eval r0 z
      let D := CPoly.eval r1 z
      let E := CPoly.eval r2 z
      let Fv := z * z * (z * z) + 4 * (z * z) * w - w * w * w
      have hz4 : z * (z * (z * z)) = z * z * (z * z) := by rw [C.mul_assoc]
      have hz2 : z * (z * 4) = 4 * (z * z) := by rw [← C.mul_assoc z z 4, C.mul_comm (z * z) 4]
      rw [hz4, hz2]
      change A + w * (eval S' z w * Fv + (B + w * D + w * w * E)) =
             (-E + w * eval S' z w) * Fv + (A + z * z * (z * z) * E + w * (B + 4 * (z * z) * E) + w * w * D)
      have hEF : (-E) * Fv + (z * z * (z * z) * E + w * (4 * (z * z) * E)) = w * (w * w * E) := by
        dsimp [Fv]
        rw [C.neg_mul, C.sub_eq_add_neg, C.mul_add, C.mul_add, C.mul_neg, C.neg_add, C.neg_add, C.neg_neg]
        have h1 : E * (z * z * (z * z)) = z * z * (z * z) * E := C.mul_comm _ _
        have h2 : E * (4 * (z * z) * w) = w * (4 * (z * z) * E) := by
          rw [C.mul_comm E, C.mul_assoc (4 * (z * z)) w E, C.mul_comm w E, ← C.mul_assoc, C.mul_comm _ w]
        have h3 : E * (w * w * w) = w * (w * w * E) := by
          rw [C.mul_comm E (w * w * w), C.mul_assoc (w * w) w E, C.mul_assoc w w (w * E),
              ← C.mul_assoc w w E]
        rw [h1, h2, h3]
        let U1 := z * z * (z * z) * E
        let U2 := w * (4 * (z * z) * E)
        let U3 := w * (w * w * E)
        change -U1 + -U2 + U3 + (U1 + U2) = U3
        rw [C.add_assoc (-U1) (-U2) U3, C.add_assoc (-U1) (-U2 + U3) (U1 + U2),
            C.add_comm (-U2 + U3) (U1 + U2), ← C.add_assoc (-U1) (U1 + U2),
            ← C.add_assoc (-U1) U1 U2, C.neg_add_cancel, C.zero_add,
            ← C.add_assoc U2 (-U2) U3, C.add_neg_cancel, C.zero_add]
      rw [C.add_mul (-E) (w * eval S' z w) Fv, C.mul_add w (eval S' z w * Fv),
          C.mul_add w (B + w * D), C.mul_add w B (w * D), C.mul_add w B (4 * (z * z) * E),
          ← C.mul_assoc w (eval S' z w) Fv, ← C.mul_assoc w w D]
      let T0 := w * eval S' z w * Fv
      let T1 := w * B
      let T2 := w * w * D
      let T3 := w * (w * w * E)
      let U1 := z * z * (z * z) * E
      let U2 := w * (4 * (z * z) * E)
      change A + (T0 + (T1 + T2 + T3)) =
             ((-E) * Fv + T0) + (A + U1 + (T1 + U2) + T2)
      have hrhs : ((-E) * Fv + T0) + (A + U1 + (T1 + U2) + T2) =
                  A + (T0 + (T1 + T2 + ((-E) * Fv + (U1 + U2)))) := by
        rw [C.add_comm ((-E) * Fv) T0, C.add_assoc T0 ((-E) * Fv),
            C.add_assoc A U1 (T1 + U2), C.add_assoc A (U1 + (T1 + U2)) T2,
            C.add_comm ((-E) * Fv) (A + ((U1 + (T1 + U2)) + T2)),
            C.add_assoc A ((U1 + (T1 + U2)) + T2) ((-E) * Fv),
            ← C.add_assoc T0 A, C.add_comm T0 A, C.add_assoc A T0]
        congr 1; congr 1
        rw [C.add_comm T1 U2, ← C.add_assoc U1 U2 T1,
            C.add_comm (U1 + U2) T1, C.add_assoc T1 (U1 + U2) T2,
            C.add_comm (U1 + U2) T2, ← C.add_assoc T1 T2 (U1 + U2),
            C.add_assoc (T1 + T2) (U1 + U2) ((-E) * Fv), C.add_comm (U1 + U2) ((-E) * Fv)]
      rw [hrhs, hEF]

-- Degree-mod-3 lemma: if A(t^3 - 4t) + t*B(t^3 - 4t) + t^2*C(t^3 - 4t) ≡ 0, then A = B = C = 0!
def gammaXC : CPoly := [0, -4, 0, 1]

theorem deg_mod_3_zero (A B C0 : CPoly)
    (h0 : CPoly.isZero (CPoly.add (CPoly.comp A gammaXC)
                       (CPoly.add (CPoly.mul [0, 1] (CPoly.comp B gammaXC))
                                  (CPoly.mul [0, 0, 1] (CPoly.comp C0 gammaXC))))) :
    CPoly.isZero A ∧ CPoly.isZero B ∧ CPoly.isZero C0 := by
  have hx_deg : CPoly.hasDeg gammaXC 3 := by
    refine ⟨C.zero_ne_one.symm, fun k hk => ?_⟩
    cases k with | zero => omega | succ k =>
    cases k with | zero => omega | succ k =>
    cases k with | zero => omega | succ k =>
    cases k with | zero => omega | succ _ => rfl
  have ht1_deg : CPoly.hasDeg ([0, 1] : CPoly) 1 := by
    refine ⟨C.zero_ne_one.symm, fun k hk => ?_⟩
    cases k with | zero => omega | succ k => cases k with | zero => omega | succ _ => rfl
  have ht2_deg : CPoly.hasDeg ([0, 0, 1] : CPoly) 2 := by
    refine ⟨C.zero_ne_one.symm, fun k hk => ?_⟩
    cases k with | zero => omega | succ k => cases k with | zero => omega | succ k =>
    cases k with | zero => omega | succ _ => rfl
  -- Helper: if a polynomial has degree d, any sum with two other polynomials whose degrees are ≠ d mod 3 cannot vanish!
  let P0 := CPoly.comp A gammaXC
  let P1 := CPoly.mul [0, 1] (CPoly.comp B gammaXC)
  let P2 := CPoly.mul [0, 0, 1] (CPoly.comp C0 gammaXC)
  have hP0_zero : CPoly.isZero A → CPoly.isZero P0 := fun hA k => by
    have : ∀ p : CPoly, CPoly.isZero p → ∀ j, CPoly.coeff (CPoly.comp p gammaXC) j = 0 := by
      intro p hp
      induction p with
      | nil => intro _; rfl
      | cons a as ih =>
        intro j; unfold CPoly.comp; rw [CPoly.coeff_add]
        have ha : a = 0 := hp 0
        have h1 : CPoly.coeff [a] j = 0 := by cases j <;> simp [CPoly.coeff, ha]
        rw [h1, C.zero_add]
        exact CPoly.coeff_mul_zero_right gammaXC (CPoly.comp as gammaXC) (ih (fun m => hp (m + 1))) j
    exact this A hA k
  have hP1_zero : CPoly.isZero B → CPoly.isZero P1 := fun hB k => by
    have hcomp : CPoly.isZero (CPoly.comp B gammaXC) := by
      have : ∀ p : CPoly, CPoly.isZero p → ∀ j, CPoly.coeff (CPoly.comp p gammaXC) j = 0 := by
        intro p hp
        induction p with
        | nil => intro _; rfl
        | cons a as ih =>
          intro j; unfold CPoly.comp; rw [CPoly.coeff_add]
          have ha : a = 0 := hp 0
          have h1 : CPoly.coeff [a] j = 0 := by cases j <;> simp [CPoly.coeff, ha]
          rw [h1, C.zero_add]
          exact CPoly.coeff_mul_zero_right gammaXC (CPoly.comp as gammaXC) (ih (fun m => hp (m + 1))) j
      exact this B hB
    exact CPoly.coeff_mul_zero_right [0, 1] _ hcomp k
  have hP2_zero : CPoly.isZero C0 → CPoly.isZero P2 := fun hC k => by
    have hcomp : CPoly.isZero (CPoly.comp C0 gammaXC) := by
      have : ∀ p : CPoly, CPoly.isZero p → ∀ j, CPoly.coeff (CPoly.comp p gammaXC) j = 0 := by
        intro p hp
        induction p with
        | nil => intro _; rfl
        | cons a as ih =>
          intro j; unfold CPoly.comp; rw [CPoly.coeff_add]
          have ha : a = 0 := hp 0
          have h1 : CPoly.coeff [a] j = 0 := by cases j <;> simp [CPoly.coeff, ha]
          rw [h1, C.zero_add]
          exact CPoly.coeff_mul_zero_right gammaXC (CPoly.comp as gammaXC) (ih (fun m => hp (m + 1))) j
      exact this C0 hC
    exact CPoly.coeff_mul_zero_right [0, 0, 1] _ hcomp k
  -- If any of A, B, C0 is nonzero, take the maximum of their degrees among the nonzero ones!
  -- Their degrees are 3*dA (≡ 0 mod 3), 3*dB + 1 (≡ 1 mod 3), 3*dC + 2 (≡ 2 mod 3) — pairwise distinct!
  suffices hfalse : ¬ (¬ CPoly.isZero A ∨ ¬ CPoly.isZero B ∨ ¬ CPoly.isZero C0) by
    exact ⟨Classical.byContradiction (fun h => hfalse (Or.inl h)),
           Classical.byContradiction (fun h => hfalse (Or.inr (Or.inl h))),
           Classical.byContradiction (fun h => hfalse (Or.inr (Or.inr h)))⟩
  intro hsome
  -- Assign a Nat degree (or 0 if zero) and find the unique strict max!
  have hdeg0 : ¬ CPoly.isZero A → ∃ d, CPoly.hasDeg P0 (3 * d) := fun hA => by
    obtain ⟨d, hd⟩ := CPoly.exists_hasDeg_of_not_isZero A hA
    have := CPoly.hasDeg_comp hd hx_deg (by omega)
    rw [Nat.mul_comm] at this; exact ⟨d, this⟩
  have hdeg1 : ¬ CPoly.isZero B → ∃ d, CPoly.hasDeg P1 (3 * d + 1) := fun hB => by
    obtain ⟨d, hd⟩ := CPoly.exists_hasDeg_of_not_isZero B hB
    have hc := CPoly.hasDeg_comp hd hx_deg (by omega)
    have hm := (CPoly.hasDeg_mul ht1_deg hc).1
    have heq : 1 + d * 3 = 3 * d + 1 := by omega
    rw [heq] at hm; exact ⟨d, hm⟩
  have hdeg2 : ¬ CPoly.isZero C0 → ∃ d, CPoly.hasDeg P2 (3 * d + 2) := fun hC => by
    obtain ⟨d, hd⟩ := CPoly.exists_hasDeg_of_not_isZero C0 hC
    have hc := CPoly.hasDeg_comp hd hx_deg (by omega)
    have hm := (CPoly.hasDeg_mul ht2_deg hc).1
    have heq : 2 + d * 3 = 3 * d + 2 := by omega
    rw [heq] at hm; exact ⟨d, hm⟩
  -- For each of the 3 terms, either it's zero or has a degree with residue 0, 1, 2 mod 3.
  -- Check cases on whether A, B, C0 are zero:
  have h_elim : ∀ (X Y Z : CPoly) (dX : Nat),
      CPoly.hasDeg X dX →
      (∀ k, dX ≤ k → CPoly.coeff Y k = 0) →
      (∀ k, dX ≤ k → CPoly.coeff Z k = 0) →
      (∀ k, CPoly.coeff X k + CPoly.coeff Y k + CPoly.coeff Z k = 0) → False := by
    intro X Y Z dX hX hY hZ hsum
    have h1 := hsum dX
    rw [hY dX (Nat.le_refl _), hZ dX (Nat.le_refl _), C.add_zero, C.add_zero] at h1
    exact hX.1 h1
  have hsum_all : ∀ k, CPoly.coeff P0 k + CPoly.coeff P1 k + CPoly.coeff P2 k = 0 := fun k => by
    have hk := h0 k
    rw [CPoly.coeff_add, CPoly.coeff_add, ← C.add_assoc] at hk
    exact hk
  -- Extract degree or 0 for each of the 3 polynomials
  by_cases hA : CPoly.isZero A
  · by_cases hB : CPoly.isZero B
    · by_cases hC : CPoly.isZero C0
      · rcases hsome with h | h | h <;> contradiction
      · obtain ⟨dC, hdC⟩ := hdeg2 hC
        exact h_elim P2 P0 P1 (3 * dC + 2) hdC (fun k _ => hP0_zero hA k) (fun k _ => hP1_zero hB k)
          (fun k => by have := hsum_all k; rw [C.add_comm (CPoly.coeff P0 k + CPoly.coeff P1 k), ← C.add_assoc] at this; exact this)
    · obtain ⟨dB, hdB⟩ := hdeg1 hB
      by_cases hC : CPoly.isZero C0
      · exact h_elim P1 P0 P2 (3 * dB + 1) hdB (fun k _ => hP0_zero hA k) (fun k _ => hP2_zero hC k)
          (fun k => by have := hsum_all k; rw [C.add_comm (CPoly.coeff P0 k) (CPoly.coeff P1 k)] at this; exact this)
      · obtain ⟨dC, hdC⟩ := hdeg2 hC
        by_cases hcmp : 3 * dC + 2 < 3 * dB + 1
        · exact h_elim P1 P0 P2 (3 * dB + 1) hdB (fun k _ => hP0_zero hA k) (fun k hk => hdC.2 k (by omega))
            (fun k => by have := hsum_all k; rw [C.add_comm (CPoly.coeff P0 k) (CPoly.coeff P1 k)] at this; exact this)
        · exact h_elim P2 P0 P1 (3 * dC + 2) hdC (fun k _ => hP0_zero hA k) (fun k hk => hdB.2 k (by omega))
            (fun k => by have := hsum_all k; rw [C.add_comm (CPoly.coeff P0 k + CPoly.coeff P1 k), ← C.add_assoc] at this; exact this)
  · obtain ⟨dA, hdA⟩ := hdeg0 hA
    by_cases hB : CPoly.isZero B
    · by_cases hC : CPoly.isZero C0
      · exact h_elim P0 P1 P2 (3 * dA) hdA (fun k _ => hP1_zero hB k) (fun k _ => hP2_zero hC k) hsum_all
      · obtain ⟨dC, hdC⟩ := hdeg2 hC
        by_cases hcmp : 3 * dC + 2 < 3 * dA
        · exact h_elim P0 P1 P2 (3 * dA) hdA (fun k _ => hP1_zero hB k) (fun k hk => hdC.2 k (by omega)) hsum_all
        · exact h_elim P2 P0 P1 (3 * dC + 2) hdC (fun k hk => hdA.2 k (by omega)) (fun k _ => hP1_zero hB k)
            (fun k => by have := hsum_all k; rw [C.add_comm (CPoly.coeff P0 k + CPoly.coeff P1 k), ← C.add_assoc] at this; exact this)
    · obtain ⟨dB, hdB⟩ := hdeg1 hB
      by_cases hC : CPoly.isZero C0
      · by_cases hcmp : 3 * dB + 1 < 3 * dA
        · exact h_elim P0 P1 P2 (3 * dA) hdA (fun k hk => hdB.2 k (by omega)) (fun k _ => hP2_zero hC k) hsum_all
        · exact h_elim P1 P0 P2 (3 * dB + 1) hdB (fun k hk => hdA.2 k (by omega)) (fun k _ => hP2_zero hC k)
            (fun k => by have := hsum_all k; rw [C.add_comm (CPoly.coeff P0 k) (CPoly.coeff P1 k)] at this; exact this)
      · obtain ⟨dC, hdC⟩ := hdeg2 hC
        by_cases h1 : 3 * dB + 1 < 3 * dA ∧ 3 * dC + 2 < 3 * dA
        · exact h_elim P0 P1 P2 (3 * dA) hdA (fun k hk => hdB.2 k (by omega)) (fun k hk => hdC.2 k (by omega)) hsum_all
        · by_cases h2 : 3 * dA < 3 * dB + 1 ∧ 3 * dC + 2 < 3 * dB + 1
          · exact h_elim P1 P0 P2 (3 * dB + 1) hdB (fun k hk => hdA.2 k (by omega)) (fun k hk => hdC.2 k (by omega))
              (fun k => by have := hsum_all k; rw [C.add_comm (CPoly.coeff P0 k) (CPoly.coeff P1 k)] at this; exact this)
          · exact h_elim P2 P0 P1 (3 * dC + 2) hdC (fun k hk => hdA.2 k (by omega)) (fun k hk => hdB.2 k (by omega))
              (fun k => by have := hsum_all k; rw [C.add_comm (CPoly.coeff P0 k + CPoly.coeff P1 k), ← C.add_assoc] at this; exact this)

theorem F_C_divides_vanishing_on_K (Q : CBiPoly)
    (hQ : ∀ t : R, 0 ≤ t → t ≤ 1 → eval Q (C.ofR (RBiPoly.gammaX t)) (C.ofR (RBiPoly.gammaY t)) = 0) :
    ∃ S : CBiPoly, ∀ z w : C, eval Q z w = eval S z w * eval F_C z w := by
  let res := divRemF_aux Q.length Q
  let S := res.1; let r0 := res.2.1; let r1 := res.2.2.1; let r2 := res.2.2.2
  have hdiv : ∀ z w : C, eval Q z w = eval S z w * eval F_C z w +
      (CPoly.eval r0 z + w * CPoly.eval r1 z + w * w * CPoly.eval r2 z) :=
    fun z w => divRemF_eval Q.length Q z w (by omega)
  -- On K, eval F_C (gammaX t) (gammaY t) = 0 and gammaY t = t * gammaX t!
  -- So r0(x(t)) + t * (x * r1)(x(t)) + t^2 * (x^2 * r2)(x(t)) = 0 for all t ∈ [0, 1]!
  let A : CPoly := r0
  let B : CPoly := CPoly.mul [0, 1] r1
  let C0 : CPoly := CPoly.mul [0, 0, 1] r2
  let P_t := CPoly.add (CPoly.comp A gammaXC)
             (CPoly.add (CPoly.mul [0, 1] (CPoly.comp B gammaXC))
                        (CPoly.mul [0, 0, 1] (CPoly.comp C0 gammaXC)))
  have hPt : ∀ t : R, 0 ≤ t → t ≤ 1 → CPoly.eval P_t (C.ofR t) = 0 := by
    intro t ht1 ht2
    have hgammaXC : CPoly.eval gammaXC (C.ofR t) = C.ofR (RBiPoly.gammaX t) := by
      simp only [gammaXC, RBiPoly.gammaX, RBiPoly.gammaXPoly, CPoly.eval, RPoly.eval,
                 C.mul_zero, C.add_zero, C.zero_add, C.mul_one, R.mul_zero, R.add_zero, R.zero_add, R.mul_one]
      have hn4 : (-4 : C) = C.ofR (-4) := C.ofR_neg 4 |>.symm
      rw [hn4, ← C.ofR_mul, ← C.ofR_add, ← C.ofR_mul]
    have hgammaY_C : C.ofR (RBiPoly.gammaY t) = C.ofR t * C.ofR (RBiPoly.gammaX t) := by
      rw [RBiPoly.gammaY_eq_t_mul_gammaX, C.ofR_mul]
    have hF0 : eval F_C (C.ofR (RBiPoly.gammaX t)) (C.ofR (RBiPoly.gammaY t)) = 0 := by
      rw [eval_F_C]
      have h4C : (4 : C) = C.ofR 4 := rfl
      rw [h4C, ← C.ofR_mul, ← C.ofR_mul, ← C.ofR_mul, ← C.ofR_mul, ← C.ofR_mul, ← C.ofR_mul,
          ← C.ofR_add, ← C.ofR_sub]
      change C.ofR (RBiPoly.evalF (RBiPoly.gammaX t) (RBiPoly.gammaY t)) = 0
      rw [RBiPoly.gamma_on_curve t]; rfl
    have hrem0 : CPoly.eval r0 (C.ofR (RBiPoly.gammaX t)) +
                 C.ofR (RBiPoly.gammaY t) * CPoly.eval r1 (C.ofR (RBiPoly.gammaX t)) +
                 C.ofR (RBiPoly.gammaY t) * C.ofR (RBiPoly.gammaY t) * CPoly.eval r2 (C.ofR (RBiPoly.gammaX t)) = 0 := by
      have h1 := hdiv (C.ofR (RBiPoly.gammaX t)) (C.ofR (RBiPoly.gammaY t))
      rw [hQ t ht1 ht2, hF0, C.mul_zero, C.zero_add] at h1
      exact h1.symm
    dsimp only [P_t, A, B, C0]
    simp only [CPoly.eval_add, CPoly.eval_mul, CPoly.eval_comp, hgammaXC, CPoly.eval,
               C.mul_zero, C.add_zero, C.zero_add, C.mul_one]
    rw [← hrem0, hgammaY_C]
    let tc := C.ofR t
    let xc := C.ofR (RBiPoly.gammaX t)
    change CPoly.eval r0 xc + (tc * (xc * CPoly.eval r1 xc) + tc * tc * (xc * xc * CPoly.eval r2 xc)) =
           CPoly.eval r0 xc + tc * xc * CPoly.eval r1 xc + tc * xc * (tc * xc) * CPoly.eval r2 xc
    have hsq : tc * xc * (tc * xc) = tc * tc * (xc * xc) := by
      rw [C.mul_assoc, ← C.mul_assoc xc tc xc, C.mul_comm xc tc, C.mul_assoc tc xc xc, ← C.mul_assoc]
    rw [hsq, C.add_assoc, C.mul_assoc tc xc, C.mul_assoc (tc * tc) (xc * xc)]
  obtain ⟨hA0, hB0, hC0⟩ := deg_mod_3_zero A B C0 (CPoly.isZero_of_eval_unit_zero P_t hPt)
  have hr0_zero : CPoly.isZero r0 := hA0
  have hr1_zero : CPoly.isZero r1 := fun k => by
    have hk := hB0 (k + 1)
    dsimp [B] at hk
    unfold CPoly.mul at hk
    rw [CPoly.coeff_add, CPoly.coeff_scale, C.zero_mul, C.zero_add] at hk
    change CPoly.coeff (CPoly.add (CPoly.scale 1 r1) (0 :: CPoly.mul [] r1)) k = 0 at hk
    rw [CPoly.coeff_add, CPoly.coeff_scale, C.one_mul] at hk
    have hnil : CPoly.coeff (0 :: CPoly.mul [] r1) k = 0 := by cases k <;> rfl
    rwa [hnil, C.add_zero] at hk
  have hr2_zero : CPoly.isZero r2 := fun k => by
    have hk := hC0 (k + 2)
    dsimp [C0] at hk
    unfold CPoly.mul at hk
    rw [CPoly.coeff_add, CPoly.coeff_scale, C.zero_mul, C.zero_add] at hk
    change CPoly.coeff (CPoly.add (CPoly.scale 0 r2) (0 :: CPoly.mul [1] r2)) (k + 1) = 0 at hk
    rw [CPoly.coeff_add, CPoly.coeff_scale, C.zero_mul, C.zero_add] at hk
    change CPoly.coeff (CPoly.add (CPoly.scale 1 r2) (0 :: CPoly.mul [] r2)) k = 0 at hk
    rw [CPoly.coeff_add, CPoly.coeff_scale, C.one_mul] at hk
    have hnil : CPoly.coeff (0 :: CPoly.mul [] r2) k = 0 := by cases k <;> rfl
    rwa [hnil, C.add_zero] at hk
  refine ⟨S, fun z w => ?_⟩
  rw [hdiv z w, cpoly_eval_zero_of_isZero r0 hr0_zero z, cpoly_eval_zero_of_isZero r1 hr1_zero z,
      cpoly_eval_zero_of_isZero r2 hr2_zero z,
      C.mul_zero, C.mul_zero, C.add_zero, C.add_zero, C.add_zero]

-- MULTIPLICITY AT THE ORIGIN IS 3:
-- (1) Restriction to any complex line L = C*(a, b) ≠ {(0,0)}:
--     F_C(a*s, b*s) = s^3 * (b*(4*a^2 - b^2) + a^4*s), so order ≥ 3 for all L,
--     equals 3 when b*(4*a^2 - b^2) ≠ 0 (e.g. a = 0, b = 1), and equals 4 otherwise!
-- (2) For 0 < |z|^2 < 1, the w-discriminant z^6 * (256 - 27*z^2) ≠ 0 (3 distinct sheets)!
theorem line_restriction_F_C (a b s : C) :
    eval F_C (a * s) (b * s) = s * s * s * (b * (4 * (a * a) - b * b) + a * a * (a * a) * s) := by
  rw [eval_F_C]
  have h1 : a * s * (a * s) * (a * s * (a * s)) = s * s * s * (a * a * (a * a) * s) := by
    have h2 : a * s * (a * s) = a * a * (s * s) := by
      rw [C.mul_assoc, ← C.mul_assoc s a s, C.mul_comm s a, C.mul_assoc a s s, ← C.mul_assoc]
    rw [h2, C.mul_assoc (a * a) (s * s), ← C.mul_assoc (s * s) (a * a) (s * s),
        C.mul_comm (s * s) (a * a), C.mul_assoc (a * a) (s * s) (s * s),
        ← C.mul_assoc (a * a) (a * a), C.mul_comm (a * a * (a * a)),
        ← C.mul_assoc (s * s) s s, C.mul_assoc (s * s * s) s, C.mul_comm s (a * a * (a * a))]
  have h2 : 4 * (a * s * (a * s)) * (b * s) = s * s * s * (b * (4 * (a * a))) := by
    have ha : a * s * (a * s) = a * a * (s * s) := by
      rw [C.mul_assoc, ← C.mul_assoc s a s, C.mul_comm s a, C.mul_assoc a s s, ← C.mul_assoc]
    rw [ha, ← C.mul_assoc 4 (a * a), C.mul_assoc (4 * (a * a)) (s * s),
        C.mul_comm (s * s) (b * s), C.mul_assoc b s (s * s), C.mul_comm s (s * s),
        ← C.mul_assoc (4 * (a * a)) b, C.mul_comm (4 * (a * a)) b, C.mul_comm (b * (4 * (a * a)))]
  have h3 : b * s * (b * s) * (b * s) = s * s * s * (b * (b * b)) := by
    have hb : b * s * (b * s) = b * b * (s * s) := by
      rw [C.mul_assoc, ← C.mul_assoc s b s, C.mul_comm s b, C.mul_assoc b s s, ← C.mul_assoc]
    rw [hb, C.mul_assoc (b * b) (s * s), C.mul_comm (s * s) (b * s),
        C.mul_assoc b s (s * s), C.mul_comm s (s * s), ← C.mul_assoc (b * b) b,
        C.mul_comm (b * b) b, C.mul_comm (b * (b * b))]
  rw [h1, h2, h3, C.sub_eq_add_neg, C.sub_eq_add_neg, ← C.mul_neg, ← C.mul_add, ← C.mul_add,
      C.mul_add b, C.mul_neg, C.add_comm (a * a * (a * a) * s), C.add_assoc (b * (4 * (a * a))),
      C.add_comm (a * a * (a * a) * s) (-(b * (b * b))), ← C.add_assoc (b * (4 * (a * a)))]

theorem multiplicity_at_origin_eq_3 :
    (∀ a b : C, (a ≠ 0 ∨ b ≠ 0) →
      (b * (4 * (a * a) - b * b) ≠ 0 ∨ a * a * (a * a) ≠ 0)) ∧
    ((1 : C) * (4 * ((0 : C) * 0) - 1 * 1) ≠ 0) ∧
    (∀ z : C, 0 < C.normSq z → C.normSq z < 1 →
      C.pow z 6 * (256 - 27 * (z * z)) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    by_cases h3 : b * (4 * (a * a) - b * b) ≠ 0
    · exact Or.inl h3
    · right
      have h0 : b * (4 * (a * a) - b * b) = 0 := Classical.byContradiction h3
      intro ha4
      have ha : a = 0 := by
        cases C.mul_eq_zero ha4 with
        | inl h => cases C.mul_eq_zero h with | inl h' => exact h' | inr h' => exact h'
        | inr h => cases C.mul_eq_zero h with | inl h' => exact h' | inr h' => exact h'
      rw [ha, C.mul_zero, C.mul_zero, C.sub_eq_add_neg, C.zero_add, C.mul_neg] at h0
      have hb3 : b * (b * b) = 0 := by
        have := congrArg (fun t => -t) h0; rwa [C.neg_neg, C.neg_zero] at this
      have hb : b = 0 := by
        cases C.mul_eq_zero hb3 with
        | inl h => exact h
        | inr h => cases C.mul_eq_zero h with | inl h' => exact h' | inr h' => exact h'
      rcases hab with h | h <;> contradiction
  · simp only [C.mul_zero, C.one_mul, C.sub_eq_add_neg, C.zero_add]
    intro h0
    have := congrArg (fun t => -t) h0
    rw [C.neg_neg, C.neg_zero] at this
    exact C.zero_ne_one this.symm
  · intro z hz_pos hz_lt1 hprod
    cases C.mul_eq_zero hprod with
    | inl hz6 =>
      have hz0 : z = 0 := by
        have : ∀ k, C.pow z k = 0 → z = 0 := by
          intro k; induction k with
          | zero => intro h; exact False.elim (C.zero_ne_one h.symm)
          | succ m ih =>
            intro h; cases C.mul_eq_zero h with
            | inl hm => exact ih hm
            | inr hz => exact hz
        exact this 6 hz6
      rw [hz0] at hz_pos
      change (0 : R) < 0 * 0 + 0 * 0 at hz_pos
      rw [R.mul_zero, R.add_zero] at hz_pos
      exact R.lt_irrefl 0 hz_pos
    | inr h256 =>
      -- 256 = 27 * z^2 => 256^2 = 27^2 * |z|^4 < 27^2, contradiction!
      have heq : (256 : C) = 27 * (z * z) := by
        have := congrArg (fun t => t + 27 * (z * z)) h256
        rwa [C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero, C.zero_add] at this
      have hns := congrArg C.normSq heq
      rw [C.normSq_mul, C.normSq_mul] at hns
      have h256_ns : C.normSq (256 : C) = R.ofNat (256 * 256) := by
        change R.ofNat 256 * R.ofNat 256 + 0 * 0 = R.ofNat (256 * 256)
        rw [R.mul_zero, R.add_zero, R.ofNat_mul]
      have h27_ns : C.normSq (27 : C) = R.ofNat (27 * 27) := by
        change R.ofNat 27 * R.ofNat 27 + 0 * 0 = R.ofNat (27 * 27)
        rw [R.mul_zero, R.add_zero, R.ofNat_mul]
      rw [h256_ns, h27_ns] at hns
      have hz2_lt1 : C.normSq z * C.normSq z < 1 := by
        have h1 := R.mul_lt_mul_of_pos_left hz_lt1 hz_pos
        rw [R.mul_one] at h1; exact R.lt_trans h1 hz_lt1
      have h2 : R.ofNat (27 * 27) > 0 := R.ofNat_pos (by decide)
      have hlt : R.ofNat (27 * 27) * (C.normSq z * C.normSq z) < R.ofNat (27 * 27) := by
        have := R.mul_lt_mul_of_pos_left hz2_lt1 h2
        rwa [R.mul_one] at this
      rw [← hns] at hlt
      exact R.lt_irrefl _ (R.lt_trans (R.ofNat_lt_ofNat (by decide : 27 * 27 < 256 * 256)) hlt)

end CBiPoly

-- ============================================================================
-- Section 9: Main Theorem — Complete Disproof of the Conjecture in Problem 4.4
-- ============================================================================

theorem disproof_problem_4_4_conjecture :
    -- 1. K = gamma([0, 1]) lies in A = {F = 0}, is a smooth embedded arc with endpoint (0, 0),
    --    and (0, 0) is a singular point of A with 3 real branches.
    (∀ t : R, RBiPoly.evalF (RBiPoly.gammaX t) (RBiPoly.gammaY t) = 0) ∧
    (RBiPoly.gamma 0 = (0, 0) ∧ RBiPoly.dFx 0 0 = 0 ∧ RBiPoly.dFy 0 0 = 0) ∧
    (∀ t1 t2 : R, 0 ≤ t1 → t1 ≤ 1 → 0 ≤ t2 → t2 ≤ 1 → RBiPoly.gamma t1 = RBiPoly.gamma t2 → t1 = t2) ∧
    -- 2. F_C is irreducible in C[z, w] and divides every Q ∈ C[z, w] vanishing on K,
    --    so A_C = {F_C = 0} is the smallest complex algebraic curve containing K.
    (∀ G H : CBiPoly,
      (∀ j k : Nat, CPoly.coeff (CBiPoly.coeffW CBiPoly.F_C j) k =
                    CPoly.coeff (CBiPoly.coeffW (CBiPoly.mul G H) j) k) →
      CBiPoly.isConst G ∨ CBiPoly.isConst H) ∧
    (∀ Q : CBiPoly,
      (∀ t : R, 0 ≤ t → t ≤ 1 → CBiPoly.eval Q (C.ofR (RBiPoly.gammaX t)) (C.ofR (RBiPoly.gammaY t)) = 0) →
      ∃ S : CBiPoly, ∀ z w : C, CBiPoly.eval Q z w = CBiPoly.eval S z w * CBiPoly.eval CBiPoly.F_C z w) ∧
    -- 3. Multiplicity of A_C at (0, 0) is mu = 3.
    ((∀ a b s : C, CBiPoly.eval CBiPoly.F_C (a * s) (b * s) =
        s * s * s * (b * (4 * (a * a) - b * b) + a * a * (a * a) * s)) ∧
     ((1 : C) * (4 * ((0 : C) * 0) - 1 * 1) ≠ 0) ∧
     (∀ z : C, 0 < C.normSq z → C.normSq z < 1 → C.pow z 6 * (256 - 27 * (z * z)) ≠ 0)) ∧
    -- 4. Best tangential Markov exponent on K is l* = 2:
    --    (a) Upper bound with l = 2, M = 64
    (∀ (P : RBiPoly) (n : Nat), 1 ≤ n → RBiPoly.totalDegLe P n →
      ∀ (B : R), 0 ≤ B →
      (∀ t : R, 0 ≤ t → t ≤ 1 → R.abs (RBiPoly.eval P (RBiPoly.gammaX t) (RBiPoly.gammaY t)) ≤ B) →
      ∀ t : R, 0 ≤ t → t ≤ 1 → R.abs (RBiPoly.unitTangentialDeriv P t) ≤ 64 * R.ofNat (n * n) * B) ∧
    --    (b) Lower bound: no rational exponent k/m < 2 holds
    (∀ (M : R), 0 < M → ∀ (k m : Nat), 0 < m → k < 2 * m →
      ∃ n : Nat, 1 ≤ n ∧
        R.pow M m * R.pow (R.ofNat n) k < R.pow (R.abs (RBiPoly.unitTangentialDeriv (RBiPoly.testPoly n) 0)) m) ∧
    -- 5. Best exponent 2 is NOT a multiple of the multiplicity 3!
    (¬ ∃ k : Nat, 2 = 3 * k) ∧ (¬ ∃ k : Int, (2 : Int) = 3 * k) := by
  refine ⟨RBiPoly.gamma_on_curve,
          ⟨RBiPoly.origin_is_singular.2.2.2.1, RBiPoly.origin_is_singular.2.1, RBiPoly.origin_is_singular.2.2.1⟩,
          fun _ _ h1 h2 h3 h4 heq => RBiPoly.gamma_inj_on_unit h1 h2 h3 h4 heq,
          CBiPoly.F_C_irreducible_over_C,
          CBiPoly.F_C_divides_vanishing_on_K,
          ⟨CBiPoly.line_restriction_F_C,
           CBiPoly.multiplicity_at_origin_eq_3.2.1,
           CBiPoly.multiplicity_at_origin_eq_3.2.2⟩,
          RBiPoly.tangential_markov_upper_bound,
          RBiPoly.no_exponent_lt_two,
          fun ⟨k, hk⟩ => by omega,
          fun ⟨k, hk⟩ => by omega⟩

#print axioms disproof_problem_4_4_conjecture

end Form21135Problem44
