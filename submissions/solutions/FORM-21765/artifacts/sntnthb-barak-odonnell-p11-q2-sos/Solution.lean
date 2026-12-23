/-
  FORM-21765 (Part 2) — Boaz Barak, "Sum of Squares Upper Bounds, Lower Bounds,
  and Open Questions" (MIT Fall 2014 Seminar Lecture Notes, Dec 10, 2014),
  Chapter 9, Problem 11, Question 2 (suggested by Ryan O'Donnell).

  Resolution: POSITIVE, with an explicit degree-2 Sum-of-Squares (SoS) refutation
  (constant degree d = 2, independent of dimension ℓ, density δ, and radius c).

  For every rational δ > 0, there exists c : Nat such that for every dimension
  ℓ : Nat and radius r : Nat with r ≥ ⌊c √ℓ⌋ (hence also for the notes' literal
  radius ⌊c √(2^ℓ)⌋ since ℓ ≤ 2^ℓ), the polynomial system encoding two subsets
  A, B ⊆ {0, 1}^ℓ of sizes |A|, |B| ≥ δ · 2^ℓ with no pair (x, y) ∈ A × B at
  Hamming distance ≤ r has an explicit degree-2 SoS refutation (syntactic degree ≤ 2
  in Barak's Definition 1.8–1.9).

  Self-contained pure Lean 4 (v4.36.0), Init-only, zero external imports.
-/

namespace HypercubeSoS

/-! ## Section 1: Self-Contained Ordered Rational Field `Q` -/

structure QRaw where
  num : Int
  den : Nat
  hden : 0 < den

def qEq (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qEq_refl (a : QRaw) : qEq a a := rfl

theorem qEq_symm {a b : QRaw} (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans {a b c : QRaw} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb_pos := b.hden
  have hb : (b.den : Int) ≠ 0 := by omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance qSetoid : Setoid QRaw where
  r := qEq
  iseqv := ⟨qEq_refl, qEq_symm, qEq_trans⟩

def Q : Type := Quotient qSetoid

namespace Q

def mk (num : Int) (den : Nat) (hden : 0 < den) : Q :=
  Quotient.mk qSetoid ⟨num, den, hden⟩

def ofInt (n : Int) : Q := mk n 1 (by omega)
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : NatCast Q := ⟨ofNat⟩
instance : IntCast Q := ⟨ofInt⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

theorem sound {a b : QRaw} (h : qEq a b) : Quotient.mk qSetoid a = Quotient.mk qSetoid b :=
  Quotient.sound h

theorem exact {a b : QRaw} (h : Quotient.mk qSetoid a = Quotient.mk qSetoid b) : qEq a b :=
  Quotient.exact h

def addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def negRaw (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.hden⟩

def mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def invRaw (a : QRaw) : QRaw :=
  if h : a.num = 0 then ⟨0, 1, by omega⟩
  else if a.num > 0 then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨-(a.den : Int), a.num.natAbs, by omega⟩

theorem addRaw_wd {a a' b b' : QRaw} (ha : qEq a a') (hb : qEq b b') :
    qEq (addRaw a b) (addRaw a' b') := by
  unfold qEq addRaw at *
  simp only [Int.natCast_mul]
  grind

theorem negRaw_wd {a a' : QRaw} (ha : qEq a a') : qEq (negRaw a) (negRaw a') := by
  unfold qEq negRaw at *; grind

theorem mulRaw_wd {a a' b b' : QRaw} (ha : qEq a a') (hb : qEq b b') :
    qEq (mulRaw a b) (mulRaw a' b') := by
  unfold qEq mulRaw at *
  simp only [Int.natCast_mul]
  grind

theorem invRaw_wd {a a' : QRaw} (ha : qEq a a') : qEq (invRaw a) (invRaw a') := by
  unfold qEq at ha
  have ha_pos := a.hden
  have ha'_pos := a'.hden
  have hda : (a.den : Int) > 0 := by omega
  have hda' : (a'.den : Int) > 0 := by omega
  by_cases h0 : a.num = 0
  · have h0' : a'.num = 0 := by
      have : a'.num * (a.den : Int) = 0 * (a.den : Int) := by rw [← ha, h0, Int.zero_mul, Int.zero_mul]
      exact Int.eq_of_mul_eq_mul_right (by omega) this
    unfold invRaw; simp [h0, h0', qEq]
  · have h0' : a'.num ≠ 0 := by
      intro hc
      have : a.num * (a'.den : Int) = 0 * (a'.den : Int) := by rw [ha, hc, Int.zero_mul, Int.zero_mul]
      exact h0 (Int.eq_of_mul_eq_mul_right (by omega) this)
    by_cases hp : a.num > 0
    · have hp' : a'.num > 0 := by
        have hpos : a'.num * (a.den : Int) > 0 := by rw [← ha]; exact Int.mul_pos hp hda'
        exact Classical.byContradiction fun hle => by
          have hle' : a'.num ≤ 0 := by omega
          have := Int.mul_nonpos_of_nonpos_of_nonneg hle' (by omega : (0 : Int) ≤ (a.den : Int))
          omega
      unfold invRaw
      simp only [h0, h0', hp, hp', ↓reduceDIte, ↓reduceIte, qEq]
      have ha1 : (a.num.natAbs : Int) = a.num := by omega
      have ha2 : (a'.num.natAbs : Int) = a'.num := by omega
      rw [ha1, ha2]; grind
    · have hn : a.num < 0 := by omega
      have hn' : a'.num < 0 := by
        have hneg : a'.num * (a.den : Int) < 0 := by rw [← ha]; exact Int.mul_neg_of_neg_of_pos hn hda'
        exact Classical.byContradiction fun hge => by
          have hge' : a'.num ≥ 0 := by omega
          have := Int.mul_nonneg hge' (by omega : (0 : Int) ≤ (a.den : Int))
          omega
      have hnp' : ¬(a'.num > 0) := by omega
      unfold invRaw
      simp only [h0, h0', hp, hnp', ↓reduceDIte, ↓reduceIte, qEq]
      have ha1 : (a.num.natAbs : Int) = -a.num := by omega
      have ha2 : (a'.num.natAbs : Int) = -a'.num := by omega
      rw [ha1, ha2]; grind

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (addRaw a b))
    (fun _ _ _ _ ha hb => sound (addRaw_wd ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (negRaw a))
    (fun _ _ ha => sound (negRaw_wd ha))

def sub (x y : Q) : Q := add x (neg y)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (mulRaw a b))
    (fun _ _ _ _ ha hb => sound (mulRaw_wd ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (invRaw a))
    (fun _ _ ha => sound (invRaw_wd ha))

def div (x y : Q) : Q := mul x (inv y)

def pow : Q → Nat → Q
  | _, 0 => 1
  | x, n + 1 => mul (pow x n) x

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : HPow Q Nat Q := ⟨pow⟩
instance : SMul Nat Q := ⟨fun n x => mul (ofNat n) x⟩
instance : SMul Int Q := ⟨fun i x => mul (ofInt i) x⟩

def leRaw (a b : QRaw) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem leRaw_wd {a a' b b' : QRaw} (ha : qEq a a') (hb : qEq b b') :
    leRaw a b = leRaw a' b' := by
  apply propext
  unfold leRaw qEq at *
  have ha_p := a.hden; have ha'_p := a'.hden; have hb_p := b.hden; have hb'_p := b'.hden
  have hda : (a.den : Int) > 0 := by omega
  have hda' : (a'.den : Int) > 0 := by omega
  have hdb : (b.den : Int) > 0 := by omega
  have hdb' : (b'.den : Int) > 0 := by omega
  have hpos1 : (a'.den : Int) * (b'.den : Int) > 0 := Int.mul_pos hda' hdb'
  have hpos2 : (a.den : Int) * (b.den : Int) > 0 := Int.mul_pos hda hdb
  have heqL : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
              a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by grind
  have heqR : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
              b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by grind
  constructor
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
    rw [heqL, heqR] at h1
    exact Int.le_of_mul_le_mul_right h1 hpos2
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
    rw [← heqL, ← heqR] at h1
    exact Int.le_of_mul_le_mul_right h1 hpos1

def le : Q → Q → Prop :=
  Quotient.lift₂ leRaw (fun _ _ _ _ ha hb => leRaw_wd ha hb)

def lt (x y : Q) : Prop := le x y ∧ x ≠ y

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

-- Ring axioms and Lean.Grind.CommRing instance
theorem add_comm (x y : Q) : x + y = y + x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply sound; unfold qEq addRaw; simp only [Int.natCast_mul]; grind

theorem add_assoc (x y z : Q) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply sound; unfold qEq addRaw; simp only [Int.natCast_mul]; grind

theorem add_zero (x : Q) : x + (0 : Q) = x := by
  induction x using Quotient.ind with | _ a =>
  apply sound; unfold qEq addRaw; simp only [Int.natCast_mul]; grind

theorem zero_add (x : Q) : (0 : Q) + x = x := by rw [add_comm, add_zero]

theorem neg_add_cancel (x : Q) : (-x) + x = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply sound; unfold qEq addRaw negRaw; simp only [Int.natCast_mul]; grind

theorem add_neg_cancel (x : Q) : x + (-x) = 0 := by rw [add_comm, neg_add_cancel]

theorem sub_eq_add_neg (x y : Q) : x - y = x + (-y) := rfl

theorem mul_comm (x y : Q) : x * y = y * x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply sound; unfold qEq mulRaw; simp only [Int.natCast_mul]; grind

theorem mul_assoc (x y z : Q) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply sound; unfold qEq mulRaw; simp only [Int.natCast_mul]; grind

theorem mul_one (x : Q) : x * (1 : Q) = x := by
  induction x using Quotient.ind with | _ a =>
  apply sound; unfold qEq mulRaw; simp only [Int.natCast_mul]; grind

theorem one_mul (x : Q) : (1 : Q) * x = x := by rw [mul_comm, mul_one]

theorem zero_mul (x : Q) : (0 : Q) * x = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply sound; unfold qEq mulRaw; simp only [Int.natCast_mul]; grind

theorem mul_zero (x : Q) : x * (0 : Q) = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : Q) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply sound; unfold qEq mulRaw addRaw; simp only [Int.natCast_mul]; grind

theorem right_distrib (x y z : Q) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply sound; unfold qEq addRaw; simp [Int.natCast_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply sound; unfold qEq mulRaw; simp [Int.natCast_mul]

theorem ofInt_neg (i : Int) : ofInt (-i) = -ofInt i := by
  apply sound; unfold qEq negRaw; simp

theorem neg_mul (x y : Q) : (-x) * y = -(x * y) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply sound; unfold qEq mulRaw negRaw; simp only [Int.natCast_mul]; grind

instance : Lean.Grind.CommRing Q where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  left_distrib := left_distrib
  zero_mul := zero_mul
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => ofNat_add n 1
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul := fun i x => by
    show mul (ofInt (-i)) x = -(mul (ofInt i) x)
    rw [ofInt_neg]; exact neg_mul (ofInt i) x
  intCast_neg := ofInt_neg
  mul_comm := mul_comm

theorem mul_inv_cancel {x : Q} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quotient.ind with | _ a =>
  have hnum : a.num ≠ 0 := by
    intro hc; apply hx; exact sound (by unfold qEq; simp [hc])
  apply sound
  unfold qEq mulRaw invRaw
  by_cases hp : a.num > 0
  · simp only [hnum, hp, ↓reduceDIte, ↓reduceIte, Int.natCast_mul]
    have habs : (a.num.natAbs : Int) = a.num := by omega
    rw [habs]; grind
  · simp only [hnum, hp, ↓reduceDIte, ↓reduceIte, Int.natCast_mul]
    have habs : (a.num.natAbs : Int) = -a.num := by omega
    rw [habs]; grind

theorem inv_mul_cancel {x : Q} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm]; exact mul_inv_cancel hx

theorem div_mul_cancel {x y : Q} (hy : y ≠ 0) : (x / y) * y = x := by
  show (x * inv y) * y = x
  rw [mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel {x y : Q} (hy : y ≠ 0) : (x * y) / y = x := by
  show (x * y) * inv y = x
  rw [mul_assoc, mul_inv_cancel hy, mul_one]

theorem div_self {x : Q} (hx : x ≠ 0) : x / x = 1 := mul_inv_cancel hx

theorem add_div (x y z : Q) : (x + y) / z = x / z + y / z := right_distrib x y (inv z)
theorem sub_div (x y z : Q) : (x - y) / z = x / z - y / z := by
  show (x - y) * inv z = x * inv z - y * inv z; grind
theorem mul_div_assoc (x y z : Q) : x * (y / z) = (x * y) / z := (mul_assoc x y (inv z)).symm
theorem div_mul_div (a b c d : Q) : (a / b) * (c / d) = (a * c) / (b * d) := by
  show (a * inv b) * (c * inv d) = (a * c) * inv (b * d)
  by_cases hb : b = 0
  · subst hb
    have hi : inv (0 : Q) = 0 := sound (by unfold qEq invRaw; simp)
    rw [zero_mul, hi]; grind
  · by_cases hd : d = 0
    · subst hd
      have hi : inv (0 : Q) = 0 := sound (by unfold qEq invRaw; simp)
      rw [mul_zero, hi]; grind
    · have hbd : b * d ≠ 0 := by
        intro hc
        have : inv b * (b * d) = 0 := by rw [hc, mul_zero]
        rw [← mul_assoc, inv_mul_cancel hb, one_mul] at this
        exact hd this
      have hinv : inv b * inv d = inv (b * d) := by
        have h1 : (b * d) * (inv b * inv d) = 1 := by
          calc (b * d) * (inv b * inv d) = (b * inv b) * (d * inv d) := by grind
            _ = 1 * 1 := by rw [mul_inv_cancel hb, mul_inv_cancel hd]
            _ = 1 := by grind
        calc inv b * inv d = (inv (b * d) * (b * d)) * (inv b * inv d) := by
                rw [inv_mul_cancel hbd, one_mul]
          _ = inv (b * d) * ((b * d) * (inv b * inv d)) := mul_assoc _ _ _
          _ = inv (b * d) * 1 := by rw [h1]
          _ = inv (b * d) := mul_one _
      calc (a * inv b) * (c * inv d) = (a * c) * (inv b * inv d) := by grind
        _ = (a * c) * inv (b * d) := by rw [hinv]

-- Order lemmas
theorem le_refl (x : Q) : x ≤ x := by
  induction x using Quotient.ind with | _ a => exact Int.le_refl _

theorem le_antisymm {x y : Q} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  exact sound (Int.le_antisymm hxy hyx)

theorem le_trans {x y z : Q} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  show leRaw a c
  have h1 : leRaw a b := hxy
  have h2 : leRaw b c := hyz
  unfold leRaw at *
  have ha_p := a.hden; have hb_p := b.hden; have hc_p := c.hden
  have hda : (a.den : Int) > 0 := by omega
  have hdb : (b.den : Int) > 0 := by omega
  have hdc : (c.den : Int) > 0 := by omega
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdc)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hda)
  have e1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
  rw [e1] at m1
  have m3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have eL : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by grind
    have eR : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by grind
    rw [eL, eR]; exact Int.le_trans m1 m2
  exact Int.le_of_mul_le_mul_right m3 hdb

theorem le_total (x y : Q) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  exact Int.le_total _ _

theorem le_of_lt {x y : Q} (h : x < y) : x ≤ y := h.1

theorem ne_of_gt {x y : Q} (h : y < x) : x ≠ y := fun heq => h.2 heq.symm

theorem lt_or_le (x y : Q) : x < y ∨ y ≤ x := by
  rcases le_total x y with h | h
  · by_cases heq : x = y
    · right; rw [heq]; exact le_refl y
    · left; exact ⟨h, heq⟩
  · right; exact h

theorem lt_of_le_of_lt {x y z : Q} (hxy : x ≤ y) (hyz : y < z) : x < z :=
  ⟨le_trans hxy hyz.1, fun hxz => hyz.2 (le_antisymm hyz.1 (hxz ▸ hxy))⟩

theorem lt_of_lt_of_le {x y z : Q} (hxy : x < y) (hyz : y ≤ z) : x < z :=
  ⟨le_trans hxy.1 hyz, fun hxz => hxy.2 (le_antisymm hxy.1 (hxz ▸ hyz))⟩

theorem add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  induction c using Quotient.ind with | _ r =>
  induction d using Quotient.ind with | _ s =>
  show leRaw (addRaw p r) (addRaw q s)
  have h1 : leRaw p q := hab
  have h2 : leRaw r s := hcd
  unfold leRaw addRaw at *
  simp only [Int.natCast_mul]
  have hp_p := p.hden; have hq_p := q.hden; have hr_p := r.hden; have hs_p := s.hden
  have hp : (p.den : Int) > 0 := by omega
  have hq : (q.den : Int) > 0 := by omega
  have hr : (r.den : Int) > 0 := by omega
  have hs : (s.den : Int) > 0 := by omega
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos hr hs))
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (Int.mul_pos hp hq))
  have hsum := Int.add_le_add m1 m2
  have eL : (p.num * (r.den : Int) + r.num * (p.den : Int)) * ((q.den : Int) * (s.den : Int)) =
            p.num * (q.den : Int) * ((r.den : Int) * (s.den : Int)) +
            r.num * (s.den : Int) * ((p.den : Int) * (q.den : Int)) := by grind
  have eR : (q.num * (s.den : Int) + s.num * (q.den : Int)) * ((p.den : Int) * (r.den : Int)) =
            q.num * (p.den : Int) * ((r.den : Int) * (s.den : Int)) +
            s.num * (r.den : Int) * ((p.den : Int) * (q.den : Int)) := by grind
  rw [eL, eR]; exact hsum

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := add_le_add (le_refl c) h
theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := add_le_add h (le_refl c)

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c :=
  ⟨add_le_add_right h.1 c, fun heq => h.2 (by grind)⟩

theorem sub_nonneg {a b : Q} : (0 : Q) ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h; have := add_le_add_right h a; have h1 : (0 : Q) + a = a := by grind
    have h2 : (b - a) + a = b := by grind
    rw [h1, h2] at this; exact this
  · intro h; have := add_le_add_right h (-a); have h1 : a + (-a) = 0 := by grind
    rw [h1] at this; exact this

theorem sub_pos {a b : Q} : (0 : Q) < b - a ↔ a < b := by
  constructor
  · intro h; have := add_lt_add_right h a; have h1 : (0 : Q) + a = a := by grind
    have h2 : (b - a) + a = b := by grind
    rw [h1, h2] at this; exact this
  · intro h; have := add_lt_add_right h (-a); have h1 : a + (-a) = 0 := by grind
    rw [h1] at this; exact this

theorem mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  show leRaw ⟨0, 1, by omega⟩ (mulRaw p q)
  have hp : leRaw ⟨0, 1, by omega⟩ p := ha
  have hq : leRaw ⟨0, 1, by omega⟩ q := hb
  unfold leRaw mulRaw at *; simp only [Int.zero_mul] at *
  have hp' : 0 ≤ p.num := by omega
  have hq' : 0 ≤ q.num := by omega
  have hmul : 0 ≤ p.num * q.num := Int.mul_nonneg hp' hq'
  omega

theorem mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, fun h0 => ne_of_gt hb ?_⟩
  have : inv a * (a * b) = 0 := by rw [← h0, mul_zero]
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul] at this
  exact this

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) :
    c * a ≤ c * b := by
  rw [← sub_nonneg]
  have hid : c * b - c * a = c * (b - a) := by grind
  rw [hid]; exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : (0 : Q) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  show leRaw ⟨(m : Int), 1, by omega⟩ ⟨(n : Int), 1, by omega⟩
  unfold leRaw; simp; omega

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n := by
  refine ⟨ofNat_le_ofNat (Nat.le_of_lt h), fun heq => ?_⟩
  have := exact heq; unfold qEq at this; simp at this; omega

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : Q) < ofNat n := ofNat_lt_ofNat h
theorem ofNat_ne_zero {n : Nat} (h : 0 < n) : ofNat n ≠ 0 := ne_of_gt (ofNat_pos h)

theorem inv_pos {a : Q} (ha : (0 : Q) < a) : (0 : Q) < inv a := by
  rcases le_total 0 (inv a) with h | h
  · refine ⟨h, fun h0 => ?_⟩
    have := mul_inv_cancel (ne_of_gt ha)
    rw [← h0, mul_zero] at this
    exact (ofNat_lt_ofNat (by omega : 0 < 1)).2 this
  · exfalso
    have hneg := mul_le_mul_of_nonneg_left h ha.1
    rw [mul_inv_cancel (ne_of_gt ha), mul_zero] at hneg
    have hlt := ofNat_lt_ofNat (by omega : 0 < 1)
    exact hlt.2 (le_antisymm hlt.1 hneg)

theorem div_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) < b) : (0 : Q) ≤ a / b :=
  mul_nonneg ha (le_of_lt (inv_pos hb))

theorem inv_le_inv_of_le {a b : Q} (ha : (0 : Q) < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : (0 : Q) < b := lt_of_lt_of_le ha hab
  have h1 := mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos ha))
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hb))
  have eL : inv a * a * inv b = inv b := by rw [inv_mul_cancel (ne_of_gt ha), one_mul]
  have eR : inv a * b * inv b = inv a := by rw [mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one]
  rw [eL, eR] at h2; exact h2

theorem sq_nonneg (x : Q) : (0 : Q) ≤ x * x := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h h
  · have hn : (0 : Q) ≤ -x := by
      have := add_le_add_right h (-x); have h1 : x + (-x) = 0 := by grind
      have h2 : (0 : Q) + (-x) = -x := by grind
      rw [h1, h2] at this; exact this
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]; exact mul_nonneg hn hn

theorem neg_one_lt_one : (-1 : Q) < (1 : Q) := by
  have h2 : (0 : Q) < (1 : Q) - (-1 : Q) := by
    have heq : (1 : Q) - (-1 : Q) = ofNat 2 := by
      show (1 : Q) - (-1 : Q) = (2 : Q); grind
    rw [heq]; exact ofNat_pos (by omega)
  exact sub_pos.mp h2

theorem abs_le_one_of_sq_le_one {x : Q} (h : x * x ≤ 1) : (-1 : Q) ≤ x ∧ x ≤ 1 := by
  constructor
  · rcases lt_or_le x (-1 : Q) with hlt | hle
    · exfalso
      have h1 : (0 : Q) < (-1 : Q) - x := sub_pos.mpr hlt
      have h2 : (0 : Q) < (1 : Q) - x := sub_pos.mpr (lt_of_lt_of_le hlt (le_of_lt neg_one_lt_one))
      have hprod := mul_pos h1 h2
      have hid : ((-1 : Q) - x) * ((1 : Q) - x) = x * x - 1 := by grind
      rw [hid] at hprod
      have hlt1 : (1 : Q) < x * x := sub_pos.mp hprod
      exact hlt1.2 (le_antisymm hlt1.1 h)
    · exact hle
  · rcases lt_or_le (1 : Q) x with hlt | hle
    · exfalso
      have h1 : (0 : Q) < x - 1 := sub_pos.mpr hlt
      have h2 : (0 : Q) < x - (-1 : Q) := sub_pos.mpr (lt_of_lt_of_le neg_one_lt_one hlt.1)
      have hprod := mul_pos h1 h2
      have hid : (x - 1) * (x - (-1 : Q)) = x * x - 1 := by grind
      rw [hid] at hprod
      have hlt1 : (1 : Q) < x * x := sub_pos.mp hprod
      exact hlt1.2 (le_antisymm hlt1.1 h)
    · exact hle

theorem exists_nat_mul_ge_one {δ : Q} (hδ : (0 : Q) < δ) :
    ∃ m : Nat, 0 < m ∧ (1 : Q) ≤ ofNat m * δ := by
  induction δ using Quotient.ind with | _ a =>
  have hnum : a.num > 0 := by
    have hle : (0 : Int) ≤ a.num := by
      have h1 : leRaw ⟨0, 1, by omega⟩ a := hδ.1
      unfold leRaw at h1; simp at h1; exact h1
    have hne : a.num ≠ 0 := by
      intro hc; apply hδ.2; exact (sound (by unfold qEq; simp [hc])).symm
    omega
  refine ⟨a.den, a.hden, ?_⟩
  show leRaw ⟨1, 1, by omega⟩ (mulRaw ⟨(a.den : Int), 1, by omega⟩ a)
  unfold leRaw mulRaw; simp
  calc (a.den : Int) = (a.den : Int) * 1 := (Int.mul_one _).symm
    _ ≤ (a.den : Int) * a.num := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

end Q

/-! ## Section 2: Chebyshev Polynomials, Pell Identity, and Growth Bound -/

def chebT : Nat → Q → Q
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => (2 : Q) * x * chebT (k + 1) x - chebT k x

def chebV : Nat → Q → Q
  | 0, _ => 0
  | 1, _ => 1
  | k + 2, x => (2 : Q) * x * chebV (k + 1) x - chebV k x

theorem cheb_coupled (k : Nat) (x : Q) :
    chebT (k + 1) x = x * chebT k x - (1 - x * x) * chebV k x ∧
    chebV (k + 1) x = chebT k x + x * chebV k x := by
  induction k with
  | zero =>
    constructor <;> (simp only [chebT, chebV]; grind)
  | succ k ih =>
    rcases ih with ⟨ihT, ihV⟩
    constructor
    · show (2 : Q) * x * chebT (k + 1) x - chebT k x =
           x * chebT (k + 1) x - (1 - x * x) * chebV (k + 1) x
      grind
    · show (2 : Q) * x * chebV (k + 1) x - chebV k x = chebT (k + 1) x + x * chebV (k + 1) x
      grind

theorem cheb_pell (k : Nat) (x : Q) :
    chebT k x * chebT k x + (1 - x * x) * (chebV k x * chebV k x) = 1 := by
  induction k with
  | zero => simp only [chebT, chebV]; grind
  | succ k ih =>
    rcases cheb_coupled k x with ⟨hT, hV⟩
    rw [hT, hV]; grind

theorem chebT_abs_le_one (r : Nat) {x : Q} (hlo : (-1 : Q) ≤ x) (hhi : x ≤ 1) :
    (-1 : Q) ≤ chebT r x ∧ chebT r x ≤ 1 := by
  apply Q.abs_le_one_of_sq_le_one
  have h1mx : (0 : Q) ≤ 1 - x := Q.sub_nonneg.mpr hhi
  have h1px : (0 : Q) ≤ 1 + x := by
    have := Q.sub_nonneg.mpr hlo
    have hid : (1 : Q) + x = x - (-1 : Q) := by grind
    rw [hid]; exact this
  have h1mx2 : (0 : Q) ≤ 1 - x * x := by
    have hid : (1 - x) * (1 + x) = 1 - x * x := by grind
    rw [← hid]; exact Q.mul_nonneg h1mx h1px
  have hterm : (0 : Q) ≤ (1 - x * x) * (chebV r x * chebV r x) :=
    Q.mul_nonneg h1mx2 (Q.sq_nonneg _)
  have hpell := cheb_pell r x
  have hle := Q.add_le_add_left hterm (chebT r x * chebT r x)
  rw [Q.add_zero, hpell] at hle
  exact hle

theorem chebT_growth (r : Nat) {η : Q} (hη : (0 : Q) ≤ η) :
    1 + Q.ofNat (r * r) * η ≤ chebT r (1 + η) ∧
    Q.ofNat (2 * r + 1) * η ≤ chebT (r + 1) (1 + η) - chebT r (1 + η) := by
  induction r with
  | zero =>
    constructor
    · simp only [Nat.zero_mul, chebT]
      show 1 + (0 : Q) * η ≤ 1
      have hid : 1 + (0 : Q) * η = 1 := by grind
      rw [hid]; exact Q.le_refl 1
    · simp only [Nat.mul_zero, Nat.zero_add, chebT]
      show (1 : Q) * η ≤ (1 + η) - 1
      have hid1 : (1 : Q) * η = η := by grind
      have hid2 : (1 + η) - 1 = η := by grind
      rw [hid1, hid2]; exact Q.le_refl η
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hstep1 : 1 + Q.ofNat ((k + 1) * (k + 1)) * η ≤ chebT (k + 1) (1 + η) := by
      have hsum := Q.add_le_add ih1 ih2
      have hnat : k * k + (2 * k + 1) = (k + 1) * (k + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      have hL : (1 + Q.ofNat (k * k) * η) + Q.ofNat (2 * k + 1) * η =
                1 + Q.ofNat ((k + 1) * (k + 1)) * η := by
        rw [Q.add_assoc, ← Q.right_distrib, ← Q.ofNat_add, hnat]
      have hR : chebT k (1 + η) + (chebT (k + 1) (1 + η) - chebT k (1 + η)) =
                chebT (k + 1) (1 + η) := by grind
      rw [hL, hR] at hsum; exact hsum
    have hTge1 : (1 : Q) ≤ chebT (k + 1) (1 + η) := by
      have hnn := Q.mul_nonneg (Q.ofNat_le_ofNat (Nat.zero_le ((k + 1) * (k + 1)))) hη
      have h1 := Q.add_le_add_left hnn 1
      rw [Q.add_zero] at h1
      exact Q.le_trans h1 hstep1
    have hstep2 : Q.ofNat (2 * (k + 1) + 1) * η ≤
                  chebT (k + 2) (1 + η) - chebT (k + 1) (1 + η) := by
      have hid : chebT (k + 2) (1 + η) - chebT (k + 1) (1 + η) =
                 (chebT (k + 1) (1 + η) - chebT k (1 + η)) + (2 : Q) * η * chebT (k + 1) (1 + η) := by
        show ((2 : Q) * (1 + η) * chebT (k + 1) (1 + η) - chebT k (1 + η)) - chebT (k + 1) (1 + η) = _
        grind
      rw [hid]
      have h2η : (2 : Q) * η ≤ (2 : Q) * η * chebT (k + 1) (1 + η) := by
        have := Q.mul_le_mul_of_nonneg_left hTge1 (Q.mul_nonneg (Q.ofNat_le_ofNat (Nat.zero_le 2)) hη)
        rw [Q.mul_one] at this; exact this
      have hsum := Q.add_le_add ih2 h2η
      have hnat : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
      have hL : Q.ofNat (2 * k + 1) * η + (2 : Q) * η = Q.ofNat (2 * (k + 1) + 1) * η := by
        show Q.ofNat (2 * k + 1) * η + Q.ofNat 2 * η = Q.ofNat (2 * (k + 1) + 1) * η
        rw [← Q.right_distrib, ← Q.ofNat_add, hnat]
      rw [hL] at hsum; exact hsum
    exact ⟨hstep1, hstep2⟩

/-! ## Section 3: Boolean Hypercube, Walsh-Fourier Analysis, and Chebyshev Filter -/

def Cube : Nat → Type
  | 0 => Unit
  | ℓ + 1 => Bool × Cube ℓ

def cubeEq : {ℓ : Nat} → Cube ℓ → Cube ℓ → Bool
  | 0, _, _ => true
  | _ + 1, (b1, x1), (b2, x2) => (b1 == b2) && cubeEq x1 x2

theorem cubeEq_true_iff {ℓ : Nat} (x y : Cube ℓ) : cubeEq x y = true ↔ x = y := by
  induction ℓ with
  | zero =>
    cases x; cases y; simp [cubeEq]
    rfl
  | succ ℓ ih =>
    rcases x with ⟨b1, x1⟩; rcases y with ⟨b2, x2⟩
    simp only [cubeEq, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; injection h with h1 h2; exact ⟨h1, h2⟩

theorem cubeEq_refl {ℓ : Nat} (x : Cube ℓ) : cubeEq x x = true :=
  (cubeEq_true_iff x x).mpr rfl

def zeroCube : {ℓ : Nat} → Cube ℓ
  | 0 => ()
  | _ + 1 => (false, zeroCube)

def sumCube : {ℓ : Nat} → (Cube ℓ → Q) → Q
  | 0, f => f ()
  | _ + 1, f => sumCube (fun x => f (false, x)) + sumCube (fun x => f (true, x))

theorem sumCube_congr {ℓ : Nat} {f g : Cube ℓ → Q} (h : ∀ x, f x = g x) :
    sumCube f = sumCube g := by
  induction ℓ with
  | zero => exact h ()
  | succ ℓ ih =>
    simp only [sumCube]
    rw [ih (fun x => h (false, x)), ih (fun x => h (true, x))]

theorem sumCube_zero {ℓ : Nat} : sumCube (ℓ := ℓ) (fun _ => (0 : Q)) = 0 := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => simp only [sumCube, ih]; grind

theorem sumCube_add {ℓ : Nat} (f g : Cube ℓ → Q) :
    sumCube (fun x => f x + g x) = sumCube f + sumCube g := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    simp only [sumCube, ih]; grind

theorem sumCube_sub {ℓ : Nat} (f g : Cube ℓ → Q) :
    sumCube (fun x => f x - g x) = sumCube f - sumCube g := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    simp only [sumCube, ih]; grind

theorem sumCube_mul_left {ℓ : Nat} (c : Q) (f : Cube ℓ → Q) :
    sumCube (fun x => c * f x) = c * sumCube f := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    simp only [sumCube, ih]; grind

theorem sumCube_mul_right {ℓ : Nat} (f : Cube ℓ → Q) (c : Q) :
    sumCube (fun x => f x * c) = sumCube f * c := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    simp only [sumCube, ih]; grind

theorem sumCube_div {ℓ : Nat} (f : Cube ℓ → Q) (c : Q) :
    sumCube (fun x => f x / c) = sumCube f / c :=
  sumCube_mul_right f (Q.inv c)

theorem sumCube_comm_gen {ℓ₁ ℓ₂ : Nat} (f : Cube ℓ₁ → Cube ℓ₂ → Q) :
    sumCube (fun x => sumCube (fun y => f x y)) =
    sumCube (fun y => sumCube (fun x => f x y)) := by
  induction ℓ₁ with
  | zero => rfl
  | succ ℓ₁ ih =>
    simp only [sumCube]
    rw [ih (fun x y => f (false, x) y), ih (fun x y => f (true, x) y), ← sumCube_add]

theorem sumCube_comm {ℓ : Nat} (f : Cube ℓ → Cube ℓ → Q) :
    sumCube (fun x => sumCube (fun y => f x y)) =
    sumCube (fun y => sumCube (fun x => f x y)) :=
  sumCube_comm_gen f

theorem sumCube_const {ℓ : Nat} (c : Q) :
    sumCube (ℓ := ℓ) (fun _ => c) = Q.ofNat (2 ^ ℓ) * c := by
  induction ℓ with
  | zero =>
    simp only [sumCube, Nat.pow_zero]; show c = (1 : Q) * c; grind
  | succ ℓ ih =>
    simp only [sumCube, ih, Nat.pow_succ, Q.ofNat_mul]
    show Q.ofNat (2 ^ ℓ) * c + Q.ofNat (2 ^ ℓ) * c = Q.ofNat (2 ^ ℓ) * (2 : Q) * c
    grind

theorem sumCube_nonneg {ℓ : Nat} {f : Cube ℓ → Q} (h : ∀ x, (0 : Q) ≤ f x) :
    (0 : Q) ≤ sumCube f := by
  induction ℓ with
  | zero => exact h ()
  | succ ℓ ih =>
    simp only [sumCube]
    have h1 := ih (fun x => h (false, x))
    have h2 := ih (fun x => h (true, x))
    have h3 := Q.add_le_add h1 h2
    rw [Q.add_zero] at h3; exact h3

theorem sumCube_delta_right {ℓ : Nat} (f : Cube ℓ → Q) (y : Cube ℓ) :
    sumCube (fun x => if cubeEq x y then f x else 0) = f y := by
  induction ℓ with
  | zero =>
    cases y; simp [sumCube, cubeEq]
  | succ ℓ ih =>
    rcases y with ⟨by_, y'⟩
    cases by_
    · simp only [sumCube, cubeEq, beq_self_eq_true, Bool.true_and]
      have hfalse : (true == false) = false := rfl
      simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumCube_zero, Q.add_zero]
      exact ih (fun x => f (false, x)) y'
    · simp only [sumCube, cubeEq, beq_self_eq_true, Bool.true_and]
      have hfalse : (false == true) = false := rfl
      simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumCube_zero, Q.zero_add]
      exact ih (fun x => f (true, x)) y'

theorem sumCube_delta_left {ℓ : Nat} (f : Cube ℓ → Q) (y : Cube ℓ) :
    sumCube (fun x => if cubeEq y x then f x else 0) = f y := by
  rw [← sumCube_delta_right f y]
  apply sumCube_congr
  intro x
  by_cases h : x = y
  · subst h; simp [cubeEq_refl]
  · have h1 : cubeEq x y = false := by
      cases hc : cubeEq x y
      · rfl
      · exact absurd ((cubeEq_true_iff x y).mp hc) h
    have h2 : cubeEq y x = false := by
      cases hc : cubeEq y x
      · rfl
      · exact absurd ((cubeEq_true_iff y x).mp hc).symm h
    simp [h1, h2]

theorem sumCube_split_zero {ℓ : Nat} (f : Cube ℓ → Q) :
    sumCube f = f zeroCube + sumCube (fun x => if cubeEq x zeroCube then 0 else f x) := by
  have h1 : sumCube (fun x => (if cubeEq x zeroCube then f x else 0) +
                              (if cubeEq x zeroCube then 0 else f x)) = sumCube f := by
    apply sumCube_congr
    intro x
    cases cubeEq x zeroCube <;> simp [Q.add_zero, Q.zero_add]
  rw [← h1, sumCube_add, sumCube_delta_right f zeroCube]

def hammingDist : {ℓ : Nat} → Cube ℓ → Cube ℓ → Nat
  | 0, _, _ => 0
  | _ + 1, (b1, x1), (b2, x2) => (if b1 == b2 then 0 else 1) + hammingDist x1 x2

theorem hammingDist_self {ℓ : Nat} (x : Cube ℓ) : hammingDist x x = 0 := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rcases x with ⟨b, x⟩
    simp only [hammingDist, beq_self_eq_true, ↓reduceIte, Nat.zero_add, ih]

theorem hammingDist_eq_zero_iff {ℓ : Nat} (x y : Cube ℓ) : hammingDist x y = 0 ↔ x = y := by
  induction ℓ with
  | zero => cases x; cases y; simp [hammingDist]; rfl
  | succ ℓ ih =>
    rcases x with ⟨b1, x1⟩; rcases y with ⟨b2, x2⟩
    cases b1 <;> cases b2
    · constructor
      · intro h
        have h' : hammingDist x1 x2 = 0 := by simpa [hammingDist] using h
        rw [(ih x1 x2).mp h']
      · intro h; injection h with _ h2; subst h2; simpa [hammingDist] using hammingDist_self x1
    · constructor
      · intro h; simp [hammingDist] at h
      · intro h; injection h with h1; cases h1
    · constructor
      · intro h; simp [hammingDist] at h
      · intro h; injection h with h1; cases h1
    · constructor
      · intro h
        have h' : hammingDist x1 x2 = 0 := by simpa [hammingDist] using h
        rw [(ih x1 x2).mp h']
      · intro h; injection h with _ h2; subst h2; simpa [hammingDist] using hammingDist_self x1

theorem hammingDist_comm {ℓ : Nat} (x y : Cube ℓ) : hammingDist x y = hammingDist y x := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rcases x with ⟨b1, x1⟩; rcases y with ⟨b2, x2⟩
    simp only [hammingDist, ih]
    cases b1 <;> cases b2 <;> rfl

theorem hammingDist_triangle {ℓ : Nat} (x y z : Cube ℓ) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  induction ℓ with
  | zero => exact Nat.le_refl 0
  | succ ℓ ih =>
    rcases x with ⟨b1, x1⟩; rcases y with ⟨b2, x2⟩; rcases z with ⟨b3, x3⟩
    simp only [hammingDist]
    have hih := ih x1 x2 x3
    cases b1 <;> cases b2 <;> cases b3 <;> simp <;> omega

theorem hammingDist_le {ℓ : Nat} (x y : Cube ℓ) : hammingDist x y ≤ ℓ := by
  induction ℓ with
  | zero => exact Nat.le_refl 0
  | succ ℓ ih =>
    rcases x with ⟨b1, x1⟩; rcases y with ⟨b2, x2⟩
    simp only [hammingDist]
    have hih := ih x1 x2
    cases b1 <;> cases b2 <;> simp <;> omega

def weight : {ℓ : Nat} → Cube ℓ → Nat
  | 0, _ => 0
  | _ + 1, (b, x) => (if b then 1 else 0) + weight x

theorem weight_le {ℓ : Nat} (x : Cube ℓ) : weight x ≤ ℓ := by
  induction ℓ with
  | zero => exact Nat.le_refl 0
  | succ ℓ ih =>
    rcases x with ⟨b, x⟩; simp only [weight]; have := ih x; cases b <;> simp <;> omega

theorem weight_zeroCube {ℓ : Nat} : weight (zeroCube (ℓ := ℓ)) = 0 := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => simp [zeroCube, weight, ih]

theorem weight_eq_zero_iff {ℓ : Nat} (S : Cube ℓ) : weight S = 0 ↔ S = zeroCube := by
  induction ℓ with
  | zero => cases S; simp [weight, zeroCube]; rfl
  | succ ℓ ih =>
    rcases S with ⟨b, s⟩
    simp only [weight, zeroCube]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      constructor
      · intro h; rw [h]
      · intro h; injection h
    · simp only [↓reduceIte]
      constructor
      · intro h; omega
      · intro h; injection h with h1; cases h1

def chi : {ℓ : Nat} → Cube ℓ → Cube ℓ → Q
  | 0, _, _ => 1
  | _ + 1, (sb, s), (xb, x) => (if sb && xb then (-1 : Q) else 1) * chi s x

theorem chi_zeroCube {ℓ : Nat} (x : Cube ℓ) : chi zeroCube x = 1 := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rcases x with ⟨b, x⟩
    simp only [zeroCube, chi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Q.one_mul, ih]

theorem chi_orthog {ℓ : Nat} (S T : Cube ℓ) :
    sumCube (fun x => chi S x * chi T x) =
    if cubeEq S T then Q.ofNat (2 ^ ℓ) else 0 := by
  induction ℓ with
  | zero =>
    cases S; cases T; simp [sumCube, chi, cubeEq, Q.mul_one]; rfl
  | succ ℓ ih =>
    rcases S with ⟨sb, s⟩; rcases T with ⟨tb, t⟩
    simp only [sumCube, chi, cubeEq]
    have hfactor : ∀ b : Bool,
        sumCube (fun x => ((if sb && b then (-1 : Q) else 1) * chi s x) *
                          ((if tb && b then (-1 : Q) else 1) * chi t x)) =
        ((if sb && b then (-1 : Q) else 1) * (if tb && b then (-1 : Q) else 1)) *
        sumCube (fun x => chi s x * chi t x) := fun b => by
      rw [← sumCube_mul_left]
      apply sumCube_congr; intro x; grind
    rw [hfactor false, hfactor true, ih s t]
    cases sb <;> cases tb <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true, Bool.true_and]
    · -- false, false
      cases cubeEq s t
      · simp [Q.mul_zero, Q.add_zero]
      · simp only [↓reduceIte, Nat.pow_succ, Q.ofNat_mul]
        show (1 : Q) * 1 * Q.ofNat (2 ^ ℓ) + 1 * 1 * Q.ofNat (2 ^ ℓ) = Q.ofNat (2 ^ ℓ) * (2 : Q)
        grind
    · -- false, true
      have hft : (false == true) = false := rfl
      simp only [hft, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases cubeEq s t <;> simp <;> grind
    · -- true, false
      have htf : (true == false) = false := rfl
      simp only [htf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases cubeEq s t <;> simp <;> grind
    · -- true, true
      cases cubeEq s t
      · simp [Q.mul_zero, Q.add_zero]
      · simp only [↓reduceIte, Nat.pow_succ, Q.ofNat_mul]
        show (1 : Q) * 1 * Q.ofNat (2 ^ ℓ) + (-1 : Q) * (-1 : Q) * Q.ofNat (2 ^ ℓ) =
             Q.ofNat (2 ^ ℓ) * (2 : Q)
        grind

def hat {ℓ : Nat} (f : Cube ℓ → Q) (S : Cube ℓ) : Q :=
  sumCube (fun x => f x * chi S x) / Q.ofNat (2 ^ ℓ)

theorem hat_zero {ℓ : Nat} (f : Cube ℓ → Q) :
    hat f zeroCube = sumCube f / Q.ofNat (2 ^ ℓ) := by
  unfold hat
  congr 1
  apply sumCube_congr
  intro x; rw [chi_zeroCube, Q.mul_one]

theorem pow2_pos (ℓ : Nat) : 0 < 2 ^ ℓ := Nat.pow_pos (by omega)

theorem fourier_inversion {ℓ : Nat} (f : Cube ℓ → Q) (x : Cube ℓ) :
    sumCube (fun S => hat f S * chi S x) = f x := by
  have h2ne : Q.ofNat (2 ^ ℓ) ≠ 0 := Q.ofNat_ne_zero (pow2_pos ℓ)
  have h1 : sumCube (fun S => hat f S * chi S x) =
            sumCube (fun S => sumCube (fun y => f y * (chi S y * chi S x))) / Q.ofNat (2 ^ ℓ) := by
    rw [← sumCube_div]
    apply sumCube_congr
    intro S
    unfold hat
    rw [Q.mul_comm (sumCube _ / _), Q.mul_div_assoc, ← sumCube_mul_left]
    congr 1
    apply sumCube_congr; intro y; grind
  rw [h1, sumCube_comm]
  have h2 : sumCube (fun y => sumCube (fun S => f y * (chi S y * chi S x))) =
            sumCube (fun y => if cubeEq y x then f y * Q.ofNat (2 ^ ℓ) else 0) := by
    apply sumCube_congr; intro y
    rw [sumCube_mul_left]
    -- Use chi S y = chi y S (symmetry of chi)
    have hsym : ∀ S : Cube ℓ, chi S y = chi y S := by
      clear h1 h2ne f x
      induction ℓ with
      | zero => intro S; rfl
      | succ ℓ ih =>
        rcases y with ⟨yb, y'⟩; intro S; rcases S with ⟨sb, s'⟩
        simp only [chi, Bool.and_comm sb yb, ih y' s']
    have hsum : sumCube (fun S => chi S y * chi S x) =
                if cubeEq y x then Q.ofNat (2 ^ ℓ) else 0 := by
      have hcongr : sumCube (fun S => chi S y * chi S x) =
                    sumCube (fun S => chi y S * chi x S) := by
        apply sumCube_congr; intro S
        have h1' : chi S y = chi y S := hsym S
        have h2' : chi S x = chi x S := by
          clear h1 h2ne f y hsym h1'
          induction ℓ with
          | zero => rfl
          | succ ℓ ih =>
            rcases x with ⟨xb, x'⟩; rcases S with ⟨sb, s'⟩
            simp only [chi, Bool.and_comm sb xb, ih x' s']
        rw [h1', h2']
      rw [hcongr]; exact chi_orthog y x
    rw [hsum]
    cases cubeEq y x <;> simp [Q.mul_zero]
  rw [h2, sumCube_delta_right (fun y => f y * Q.ofNat (2 ^ ℓ)) x, Q.mul_div_cancel h2ne]

theorem parseval {ℓ : Nat} (f : Cube ℓ → Q) :
    sumCube (fun S => hat f S * hat f S) =
    sumCube (fun x => f x * f x) / Q.ofNat (2 ^ ℓ) := by
  have h2ne : Q.ofNat (2 ^ ℓ) ≠ 0 := Q.ofNat_ne_zero (pow2_pos ℓ)
  have h1 : sumCube (fun x => f x * f x) =
            sumCube (fun x => f x * sumCube (fun S => hat f S * chi S x)) := by
    apply sumCube_congr; intro x; rw [fourier_inversion f x]
  rw [h1]
  have h2 : sumCube (fun x => f x * sumCube (fun S => hat f S * chi S x)) =
            sumCube (fun S => hat f S * sumCube (fun x => f x * chi S x)) := by
    calc sumCube (fun x => f x * sumCube (fun S => hat f S * chi S x))
        = sumCube (fun x => sumCube (fun S => f x * (hat f S * chi S x))) := by
            apply sumCube_congr; intro x; rw [← sumCube_mul_left]
      _ = sumCube (fun S => sumCube (fun x => f x * (hat f S * chi S x))) := sumCube_comm _
      _ = sumCube (fun S => hat f S * sumCube (fun x => f x * chi S x)) := by
            apply sumCube_congr; intro S
            rw [← sumCube_mul_left]
            apply sumCube_congr; intro x; grind
  rw [h2, ← sumCube_div]
  apply sumCube_congr; intro S
  rw [← Q.mul_div_assoc]; rfl

-- Hypercube adjacency operator A₁
def applyA1 : {ℓ : Nat} → (Cube ℓ → Q) → Cube ℓ → Q
  | 0, _, _ => 0
  | _ + 1, f, (b, x) => f (!b, x) + applyA1 (fun y => f (b, y)) x

theorem applyA1_congr {ℓ : Nat} {f g : Cube ℓ → Q} (h : ∀ x, f x = g x) (x : Cube ℓ) :
    applyA1 f x = applyA1 g x := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rcases x with ⟨b, x⟩
    simp only [applyA1, h (!b, x), ih (fun y => h (b, y)) x]

theorem applyA1_add {ℓ : Nat} (f g : Cube ℓ → Q) (x : Cube ℓ) :
    applyA1 (fun y => f y + g y) x = applyA1 f x + applyA1 g x := by
  induction ℓ with
  | zero => simp only [applyA1]; grind
  | succ ℓ ih =>
    rcases x with ⟨b, x⟩
    simp only [applyA1, ih (fun y => f (b, y)) (fun y => g (b, y)) x]; grind

theorem applyA1_sub {ℓ : Nat} (f g : Cube ℓ → Q) (x : Cube ℓ) :
    applyA1 (fun y => f y - g y) x = applyA1 f x - applyA1 g x := by
  induction ℓ with
  | zero => simp only [applyA1]; grind
  | succ ℓ ih =>
    rcases x with ⟨b, x⟩
    simp only [applyA1, ih (fun y => f (b, y)) (fun y => g (b, y)) x]; grind

theorem applyA1_smul {ℓ : Nat} (c : Q) (f : Cube ℓ → Q) (x : Cube ℓ) :
    applyA1 (fun y => c * f y) x = c * applyA1 f x := by
  induction ℓ with
  | zero => simp only [applyA1]; grind
  | succ ℓ ih =>
    rcases x with ⟨b, x⟩
    simp only [applyA1, ih (fun y => f (b, y)) x]; grind

theorem applyA1_sumCube {ℓ ℓ' : Nat} (F : Cube ℓ' → Cube ℓ → Q) (x : Cube ℓ) :
    applyA1 (fun y => sumCube (fun S => F S y)) x =
    sumCube (fun S => applyA1 (F S) x) := by
  induction ℓ' with
  | zero => rfl
  | succ ℓ' ih =>
    simp only [sumCube]
    rw [applyA1_add, ih (fun S y => F (false, S) y), ih (fun S y => F (true, S) y)]

theorem applyA1_local {ℓ : Nat} (f : Cube ℓ → Q) (x : Cube ℓ)
    (h : ∀ z, hammingDist x z = 1 → f z = 0) : applyA1 f x = 0 := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rcases x with ⟨b, x⟩
    simp only [applyA1]
    have h1 : f (!b, x) = 0 := by
      apply h (!b, x)
      simp only [hammingDist, hammingDist_self, Nat.add_zero]
      cases b <;> rfl
    have h2 : applyA1 (fun y => f (b, y)) x = 0 := by
      apply ih (fun y => f (b, y)) x
      intro z hz
      apply h (b, z)
      simp only [hammingDist, beq_self_eq_true, ↓reduceIte, Nat.zero_add, hz]
    rw [h1, h2, Q.add_zero]

theorem applyA1_chi {ℓ : Nat} (S x : Cube ℓ) :
    applyA1 (chi S) x = (Q.ofNat ℓ - (2 : Q) * Q.ofNat (weight S)) * chi S x := by
  induction ℓ with
  | zero =>
    simp only [applyA1, weight]
    show (0 : Q) = ((0 : Q) - (2 : Q) * (0 : Q)) * chi S x
    grind
  | succ ℓ ih =>
    rcases S with ⟨sb, s⟩; rcases x with ⟨b, x⟩
    simp only [applyA1, weight]
    have hflip : chi (ℓ := ℓ + 1) (sb, s) (!b, x) =
                 (if sb then (-1 : Q) else 1) * chi (ℓ := ℓ + 1) (sb, s) (b, x) := by
      simp only [chi]
      cases sb <;> cases b <;> simp <;> grind
    have hrest : applyA1 (fun y => chi (ℓ := ℓ + 1) (sb, s) (b, y)) x =
                 (Q.ofNat ℓ - (2 : Q) * Q.ofNat (weight s)) * chi (ℓ := ℓ + 1) (sb, s) (b, x) := by
      have hcongr : applyA1 (fun y => chi (ℓ := ℓ + 1) (sb, s) (b, y)) x =
                    applyA1 (fun y => (if sb && b then (-1 : Q) else 1) * chi s y) x :=
        applyA1_congr (fun y => rfl) x
      rw [hcongr, applyA1_smul, ih s x]
      simp only [chi]; grind
    rw [hflip, hrest]
    rw [Q.ofNat_add ℓ 1]
    cases sb
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      show (1 : Q) * chi (ℓ := ℓ + 1) (false, s) (b, x) +
           (Q.ofNat ℓ - (2 : Q) * Q.ofNat (weight s)) * chi (ℓ := ℓ + 1) (false, s) (b, x) =
           (Q.ofNat ℓ + (1 : Q) - (2 : Q) * Q.ofNat (weight s)) * chi (ℓ := ℓ + 1) (false, s) (b, x)
      grind
    · simp only [↓reduceIte, Q.ofNat_add 1 (weight s)]
      show (-1 : Q) * chi (ℓ := ℓ + 1) (true, s) (b, x) +
           (Q.ofNat ℓ - (2 : Q) * Q.ofNat (weight s)) * chi (ℓ := ℓ + 1) (true, s) (b, x) =
           (Q.ofNat ℓ + (1 : Q) - (2 : Q) * ((1 : Q) + Q.ofNat (weight s))) * chi (ℓ := ℓ + 1) (true, s) (b, x)
      grind

-- Shifted adjacency operator B_op = (A₁ + I) / (ℓ - 1) and Chebyshev operator T_op
def B_op {ℓ : Nat} (f : Cube ℓ → Q) (x : Cube ℓ) : Q :=
  (applyA1 f x + f x) / Q.ofNat (ℓ - 1)

def T_op {ℓ : Nat} : Nat → (Cube ℓ → Q) → Cube ℓ → Q
  | 0, f, x => f x
  | 1, f, x => B_op f x
  | k + 2, f, x => (2 : Q) * B_op (T_op (k + 1) f) x - T_op k f x

theorem B_op_add {ℓ : Nat} (f g : Cube ℓ → Q) (x : Cube ℓ) :
    B_op (fun y => f y + g y) x = B_op f x + B_op g x := by
  unfold B_op; rw [applyA1_add, ← Q.add_div]; congr 1; grind

theorem B_op_smul {ℓ : Nat} (c : Q) (f : Cube ℓ → Q) (x : Cube ℓ) :
    B_op (fun y => c * f y) x = c * B_op f x := by
  unfold B_op; rw [applyA1_smul, Q.mul_div_assoc]; congr 1; grind

theorem B_op_congr {ℓ : Nat} {f g : Cube ℓ → Q} (h : ∀ x, f x = g x) (x : Cube ℓ) :
    B_op f x = B_op g x := by
  unfold B_op; rw [applyA1_congr h x, h x]

theorem T_op_congr_pair {ℓ : Nat} (r : Nat) {f g : Cube ℓ → Q} (h : ∀ x, f x = g x) :
    (∀ x, T_op r f x = T_op r g x) ∧ (∀ x, T_op (r + 1) f x = T_op (r + 1) g x) := by
  induction r with
  | zero => exact ⟨h, fun x => B_op_congr h x⟩
  | succ r ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, fun x => ?_⟩
    show (2 : Q) * B_op (T_op (r + 1) f) x - T_op r f x =
         (2 : Q) * B_op (T_op (r + 1) g) x - T_op r g x
    rw [B_op_congr ih1 x, ih0 x]

theorem T_op_congr {ℓ : Nat} (r : Nat) {f g : Cube ℓ → Q} (h : ∀ x, f x = g x) (x : Cube ℓ) :
    T_op r f x = T_op r g x := (T_op_congr_pair r h).1 x

theorem T_op_add_pair {ℓ : Nat} (r : Nat) (f g : Cube ℓ → Q) :
    (∀ x, T_op r (fun y => f y + g y) x = T_op r f x + T_op r g x) ∧
    (∀ x, T_op (r + 1) (fun y => f y + g y) x = T_op (r + 1) f x + T_op (r + 1) g x) := by
  induction r with
  | zero => exact ⟨fun _ => rfl, fun x => B_op_add f g x⟩
  | succ r ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, fun x => ?_⟩
    show (2 : Q) * B_op (T_op (r + 1) (fun y => f y + g y)) x - T_op r (fun y => f y + g y) x =
         ((2 : Q) * B_op (T_op (r + 1) f) x - T_op r f x) +
         ((2 : Q) * B_op (T_op (r + 1) g) x - T_op r g x)
    rw [B_op_congr ih1 x, B_op_add, ih0 x]; grind

theorem T_op_add {ℓ : Nat} (r : Nat) (f g : Cube ℓ → Q) (x : Cube ℓ) :
    T_op r (fun y => f y + g y) x = T_op r f x + T_op r g x := (T_op_add_pair r f g).1 x

theorem T_op_smul_pair {ℓ : Nat} (r : Nat) (c : Q) (f : Cube ℓ → Q) :
    (∀ x, T_op r (fun y => c * f y) x = c * T_op r f x) ∧
    (∀ x, T_op (r + 1) (fun y => c * f y) x = c * T_op (r + 1) f x) := by
  induction r with
  | zero => exact ⟨fun _ => rfl, fun x => B_op_smul c f x⟩
  | succ r ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, fun x => ?_⟩
    show (2 : Q) * B_op (T_op (r + 1) (fun y => c * f y)) x - T_op r (fun y => c * f y) x =
         c * ((2 : Q) * B_op (T_op (r + 1) f) x - T_op r f x)
    rw [B_op_congr ih1 x, B_op_smul, ih0 x]; grind

theorem T_op_smul {ℓ : Nat} (r : Nat) (c : Q) (f : Cube ℓ → Q) (x : Cube ℓ) :
    T_op r (fun y => c * f y) x = c * T_op r f x := (T_op_smul_pair r c f).1 x

theorem T_op_sumCube {ℓ ℓ' : Nat} (r : Nat) (F : Cube ℓ' → Cube ℓ → Q) (x : Cube ℓ) :
    T_op r (fun y => sumCube (fun S => F S y)) x = sumCube (fun S => T_op r (F S) x) := by
  induction ℓ' with
  | zero => rfl
  | succ ℓ' ih =>
    simp only [sumCube]
    rw [T_op_add, ih (fun S y => F (false, S) y), ih (fun S y => F (true, S) y)]

def eigVal (ℓ j : Nat) : Q :=
  (Q.ofNat ℓ - (2 : Q) * Q.ofNat j + 1) / Q.ofNat (ℓ - 1)

theorem B_op_chi {ℓ : Nat} (S x : Cube ℓ) :
    B_op (chi S) x = eigVal ℓ (weight S) * chi S x := by
  unfold B_op eigVal
  rw [applyA1_chi S x]
  show ((Q.ofNat ℓ - (2 : Q) * Q.ofNat (weight S)) * chi S x + chi S x) * Q.inv (Q.ofNat (ℓ - 1)) =
       ((Q.ofNat ℓ - (2 : Q) * Q.ofNat (weight S) + 1) * Q.inv (Q.ofNat (ℓ - 1))) * chi S x
  grind

theorem T_op_chi_pair {ℓ : Nat} (r : Nat) (S : Cube ℓ) :
    (∀ x, T_op r (chi S) x = chebT r (eigVal ℓ (weight S)) * chi S x) ∧
    (∀ x, T_op (r + 1) (chi S) x = chebT (r + 1) (eigVal ℓ (weight S)) * chi S x) := by
  induction r with
  | zero =>
    constructor
    · intro x; simp only [T_op, chebT, Q.one_mul]
    · intro x; simp only [T_op, chebT]; exact B_op_chi S x
  | succ r ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, fun x => ?_⟩
    show (2 : Q) * B_op (T_op (r + 1) (chi S)) x - T_op r (chi S) x =
         ((2 : Q) * eigVal ℓ (weight S) * chebT (r + 1) (eigVal ℓ (weight S)) -
          chebT r (eigVal ℓ (weight S))) * chi S x
    rw [B_op_congr ih1 x, B_op_smul, B_op_chi, ih0 x]; grind

theorem T_op_chi {ℓ : Nat} (r : Nat) (S x : Cube ℓ) :
    T_op r (chi S) x = chebT r (eigVal ℓ (weight S)) * chi S x := (T_op_chi_pair r S).1 x

theorem B_op_local {ℓ : Nat} (f : Cube ℓ → Q) (x : Cube ℓ)
    (h : ∀ z, hammingDist x z ≤ 1 → f z = 0) : B_op f x = 0 := by
  unfold B_op
  have h1 : applyA1 f x = 0 := applyA1_local f x (fun z hz => h z (by omega))
  have h0 : f x = 0 := h x (by rw [hammingDist_self]; omega)
  rw [h1, h0, Q.add_zero]
  show (0 : Q) * Q.inv (Q.ofNat (ℓ - 1)) = 0
  exact Q.zero_mul _

theorem T_op_local_pair {ℓ : Nat} (r : Nat) :
    (∀ (f : Cube ℓ → Q) (x : Cube ℓ), (∀ z, hammingDist x z ≤ r → f z = 0) → T_op r f x = 0) ∧
    (∀ (f : Cube ℓ → Q) (x : Cube ℓ), (∀ z, hammingDist x z ≤ r + 1 → f z = 0) → T_op (r + 1) f x = 0) := by
  induction r with
  | zero =>
    constructor
    · intro f x h; exact h x (by rw [hammingDist_self]; exact Nat.le_refl 0)
    · intro f x h; exact B_op_local f x h
  | succ r ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, fun f x h => ?_⟩
    show (2 : Q) * B_op (T_op (r + 1) f) x - T_op r f x = 0
    have h0 : T_op r f x = 0 := ih0 f x (fun z hz => h z (by omega))
    have hB : B_op (T_op (r + 1) f) x = 0 := by
      apply B_op_local (T_op (r + 1) f) x
      intro y hy
      apply ih1 f y
      intro z hz
      apply h z
      have htri := hammingDist_triangle x y z
      omega
    rw [hB, h0]; grind

theorem T_op_local {ℓ : Nat} (r : Nat) (f : Cube ℓ → Q) (x : Cube ℓ)
    (h : ∀ z, hammingDist x z ≤ r → f z = 0) : T_op r f x = 0 :=
  (T_op_local_pair r).1 f x h

-- Chebyshev spectral filter matrix C_mat and its eigenvalues P_eig
def chebDenom (ℓ r : Nat) : Q :=
  chebT r (eigVal ℓ 0)

def P_eig (ℓ r j : Nat) : Q :=
  chebT r (eigVal ℓ j) / chebDenom ℓ r

def delta {ℓ : Nat} (y z : Cube ℓ) : Q :=
  if cubeEq z y then 1 else 0

def C_mat {ℓ : Nat} (r : Nat) (x y : Cube ℓ) : Q :=
  T_op r (delta y) x / chebDenom ℓ r

theorem C_mat_eq_zero_of_gt {ℓ : Nat} (r : Nat) (x y : Cube ℓ) (h : r < hammingDist x y) :
    C_mat r x y = 0 := by
  unfold C_mat
  have h0 : T_op r (delta y) x = 0 := by
    apply T_op_local r (delta y) x
    intro z hz
    unfold delta
    cases hc : cubeEq z y
    · rfl
    · exfalso
      have heq := (cubeEq_true_iff z y).mp hc
      subst heq; omega
  rw [h0]; show (0 : Q) * Q.inv (chebDenom ℓ r) = 0; exact Q.zero_mul _

theorem C_mat_bilinear_fourier {ℓ : Nat} (r : Nat) (a b : Cube ℓ → Q) :
    sumCube (fun x => sumCube (fun y => C_mat r x y * a x * b y)) / Q.ofNat (2 ^ ℓ) =
    sumCube (fun S => P_eig ℓ r (weight S) * hat a S * hat b S) := by
  -- Step 1: sum_y C_mat r x y * b y = T_op r b x / chebDenom ℓ r
  have hrow : ∀ x : Cube ℓ,
      sumCube (fun y => C_mat r x y * b y) = T_op r b x / chebDenom ℓ r := by
    intro x
    have hb_eq : ∀ z : Cube ℓ, b z = sumCube (fun y => b y * delta y z) := fun z => by
      have := sumCube_delta_left b z
      rw [← this]
      apply sumCube_congr; intro y; unfold delta
      by_cases hyz : z = y
      · subst hyz; simp [cubeEq_refl, Q.mul_one]
      · have h1 : cubeEq z y = false := by
          cases hc : cubeEq z y
          · rfl
          · exact absurd ((cubeEq_true_iff z y).mp hc) hyz
        have h2 : cubeEq y z = false := by
          cases hc : cubeEq y z
          · rfl
          · exact absurd ((cubeEq_true_iff y z).mp hc).symm hyz
        simp [h1, Q.mul_zero]
    rw [T_op_congr r hb_eq x, T_op_sumCube r (fun y z => b y * delta y z) x, ← sumCube_div]
    apply sumCube_congr; intro y
    rw [T_op_smul r (b y) (delta y) x]
    unfold C_mat
    show (T_op r (delta y) x / chebDenom ℓ r) * b y = (b y * T_op r (delta y) x) / chebDenom ℓ r
    rw [Q.mul_comm (T_op r (delta y) x / chebDenom ℓ r), Q.mul_div_assoc]
  -- Step 2: T_op r b x = sum_S chebT r (eigVal ℓ (weight S)) * hat b S * chi S x
  have hTb : ∀ x : Cube ℓ,
      T_op r b x = sumCube (fun S => (hat b S * chebT r (eigVal ℓ (weight S))) * chi S x) := by
    intro x
    have hinv : ∀ z : Cube ℓ, b z = sumCube (fun S => hat b S * chi S z) :=
      fun z => (fourier_inversion b z).symm
    rw [T_op_congr r hinv x, T_op_sumCube r (fun S z => hat b S * chi S z) x]
    apply sumCube_congr; intro S
    rw [T_op_smul r (hat b S) (chi S) x, T_op_chi r S x]; grind
  -- Combine Steps 1 and 2
  have hlhs : sumCube (fun x => sumCube (fun y => C_mat r x y * a x * b y)) =
              sumCube (fun x => a x * (T_op r b x / chebDenom ℓ r)) := by
    apply sumCube_congr; intro x
    rw [← hrow x, ← sumCube_mul_left]
    apply sumCube_congr; intro y; grind
  rw [hlhs]
  have hstep : sumCube (fun x => a x * (T_op r b x / chebDenom ℓ r)) =
               sumCube (fun S => P_eig ℓ r (weight S) * hat b S * sumCube (fun x => a x * chi S x)) := by
    calc sumCube (fun x => a x * (T_op r b x / chebDenom ℓ r))
        = sumCube (fun x => sumCube (fun S =>
            a x * (((hat b S * chebT r (eigVal ℓ (weight S))) * chi S x) / chebDenom ℓ r))) := by
            apply sumCube_congr; intro x
            rw [hTb x, ← sumCube_div, ← sumCube_mul_left]
      _ = sumCube (fun S => sumCube (fun x =>
            a x * (((hat b S * chebT r (eigVal ℓ (weight S))) * chi S x) / chebDenom ℓ r))) :=
            sumCube_comm _
      _ = sumCube (fun S => P_eig ℓ r (weight S) * hat b S * sumCube (fun x => a x * chi S x)) := by
            apply sumCube_congr; intro S
            rw [← sumCube_mul_left]
            apply sumCube_congr; intro x
            unfold P_eig
            show a x * (((hat b S * chebT r (eigVal ℓ (weight S))) * chi S x) * Q.inv (chebDenom ℓ r)) =
                 ((chebT r (eigVal ℓ (weight S)) * Q.inv (chebDenom ℓ r)) * hat b S) * (a x * chi S x)
            grind
  rw [hstep, ← sumCube_div]
  apply sumCube_congr; intro S
  unfold hat
  show (P_eig ℓ r (weight S) * hat b S * sumCube (fun x => a x * chi S x)) * Q.inv (Q.ofNat (2 ^ ℓ)) =
       P_eig ℓ r (weight S) * (sumCube (fun x => a x * chi S x) * Q.inv (Q.ofNat (2 ^ ℓ))) * hat b S
  grind

-- Eigenvalue properties for ℓ ≥ 2
theorem eigVal_zero_eq {ℓ : Nat} (hℓ : 2 ≤ ℓ) :
    eigVal ℓ 0 = 1 + (2 : Q) / Q.ofNat (ℓ - 1) := by
  unfold eigVal
  have hne : Q.ofNat (ℓ - 1) ≠ 0 := Q.ofNat_ne_zero (by omega)
  have hnat : ℓ + 1 = (ℓ - 1) + 2 := by omega
  have hnum : Q.ofNat ℓ - (2 : Q) * Q.ofNat 0 + 1 = Q.ofNat (ℓ - 1) + (2 : Q) := by
    have h0 : Q.ofNat 0 = (0 : Q) := rfl
    have h1 : Q.ofNat ℓ + (1 : Q) = Q.ofNat (ℓ + 1) := (Q.ofNat_add ℓ 1).symm
    have h2 : Q.ofNat ((ℓ - 1) + 2) = Q.ofNat (ℓ - 1) + (2 : Q) := Q.ofNat_add (ℓ - 1) 2
    rw [h0, Q.mul_zero]; rw [← h2, ← hnat, ← h1]; grind
  rw [hnum, Q.add_div, Q.div_self hne]

theorem eigVal_in_unit {ℓ j : Nat} (hℓ : 2 ≤ ℓ) (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ) :
    (-1 : Q) ≤ eigVal ℓ j ∧ eigVal ℓ j ≤ 1 := by
  unfold eigVal
  have hpos : (0 : Q) < Q.ofNat (ℓ - 1) := Q.ofNat_pos (by omega)
  have hne : Q.ofNat (ℓ - 1) ≠ 0 := Q.ne_of_gt hpos
  have hinv_pos : (0 : Q) < Q.inv (Q.ofNat (ℓ - 1)) := Q.inv_pos hpos
  constructor
  · -- -1 ≤ (ℓ - 2j + 1) / (ℓ - 1) ↔ -(ℓ - 1) ≤ ℓ - 2j + 1 ↔ 2j ≤ 2ℓ
    have hnum : -Q.ofNat (ℓ - 1) ≤ Q.ofNat ℓ - (2 : Q) * Q.ofNat j + 1 := by
      have hle : Q.ofNat (2 * j) ≤ Q.ofNat (2 * ℓ) := Q.ofNat_le_ofNat (by omega)
      have h1 : Q.ofNat ℓ = Q.ofNat (ℓ - 1) + 1 := by
        have hnat : ℓ = (ℓ - 1) + 1 := by omega
        conv => lhs; rw [hnat]
        exact Q.ofNat_add (ℓ - 1) 1
      have hsub := Q.sub_nonneg.mpr hle
      rw [Q.ofNat_mul 2 j, Q.ofNat_mul 2 ℓ] at hsub
      have hid : (Q.ofNat ℓ - (2 : Q) * Q.ofNat j + 1) - (-Q.ofNat (ℓ - 1)) =
                 (2 : Q) * Q.ofNat ℓ - (2 : Q) * Q.ofNat j := by
        rw [h1]; grind
      exact Q.sub_nonneg.mp (by rw [hid]; exact hsub)
    have hmul := Q.mul_le_mul_of_nonneg_right hnum (Q.le_of_lt hinv_pos)
    have eL : (-Q.ofNat (ℓ - 1)) * Q.inv (Q.ofNat (ℓ - 1)) = (-1 : Q) := by
      rw [Q.neg_mul, Q.mul_inv_cancel hne]
    rw [eL] at hmul; exact hmul
  · -- (ℓ - 2j + 1) / (ℓ - 1) ≤ 1 ↔ ℓ - 2j + 1 ≤ ℓ - 1 ↔ 2 ≤ 2j
    have hnum : Q.ofNat ℓ - (2 : Q) * Q.ofNat j + 1 ≤ Q.ofNat (ℓ - 1) := by
      have hle : Q.ofNat 2 ≤ Q.ofNat (2 * j) := Q.ofNat_le_ofNat (by omega)
      have h1 : Q.ofNat ℓ = Q.ofNat (ℓ - 1) + 1 := by
        have hnat : ℓ = (ℓ - 1) + 1 := by omega
        conv => lhs; rw [hnat]
        exact Q.ofNat_add (ℓ - 1) 1
      have hsub := Q.sub_nonneg.mpr hle
      rw [Q.ofNat_mul 2 j] at hsub
      have hid : Q.ofNat (ℓ - 1) - (Q.ofNat ℓ - (2 : Q) * Q.ofNat j + 1) =
                 (2 : Q) * Q.ofNat j - (2 : Q) := by
        rw [h1]; grind
      exact Q.sub_nonneg.mp (by rw [hid]; exact hsub)
    have hmul := Q.mul_le_mul_of_nonneg_right hnum (Q.le_of_lt hinv_pos)
    rw [Q.mul_inv_cancel hne] at hmul; exact hmul

theorem chebDenom_ge {ℓ r : Nat} (hℓ : 2 ≤ ℓ) :
    1 + Q.ofNat (2 * r * r) / Q.ofNat (ℓ - 1) ≤ chebDenom ℓ r := by
  unfold chebDenom
  rw [eigVal_zero_eq hℓ]
  have hη : (0 : Q) ≤ (2 : Q) / Q.ofNat (ℓ - 1) :=
    Q.div_nonneg (Q.ofNat_le_ofNat (Nat.zero_le 2)) (Q.ofNat_pos (by omega))
  have hgr := (chebT_growth r hη).1
  have heq : 1 + Q.ofNat (r * r) * ((2 : Q) / Q.ofNat (ℓ - 1)) =
             1 + Q.ofNat (2 * r * r) / Q.ofNat (ℓ - 1) := by
    rw [Q.mul_div_assoc, Nat.mul_assoc 2 r r, Q.ofNat_mul 2 (r * r)]
    show 1 + (Q.ofNat (r * r) * (2 : Q)) / Q.ofNat (ℓ - 1) =
         1 + ((2 : Q) * Q.ofNat (r * r)) / Q.ofNat (ℓ - 1)
    rw [Q.mul_comm (Q.ofNat (r * r)) (2 : Q)]
  rw [← heq]; exact hgr

theorem chebDenom_pos {ℓ r : Nat} (hℓ : 2 ≤ ℓ) : (0 : Q) < chebDenom ℓ r := by
  have hge := chebDenom_ge (r := r) hℓ
  have hnn : (0 : Q) ≤ Q.ofNat (2 * r * r) / Q.ofNat (ℓ - 1) :=
    Q.div_nonneg (Q.ofNat_le_ofNat (Nat.zero_le _)) (Q.ofNat_pos (n := ℓ - 1) (by omega))
  have h1 : (0 : Q) < (1 : Q) := Q.ofNat_pos (n := 1) (by omega)
  have h2 : (1 : Q) ≤ 1 + Q.ofNat (2 * r * r) / Q.ofNat (ℓ - 1) := by
    have := Q.add_le_add_left hnn 1; rw [Q.add_zero] at this; exact this
  exact Q.lt_of_lt_of_le h1 (Q.le_trans h2 hge)

theorem P_eig_zero {ℓ r : Nat} (hℓ : 2 ≤ ℓ) : P_eig ℓ r 0 = 1 :=
  Q.div_self (Q.ne_of_gt (chebDenom_pos hℓ))

theorem P_eig_bound {ℓ r j : Nat} (hℓ : 2 ≤ ℓ) (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ) :
    -(1 / chebDenom ℓ r) ≤ P_eig ℓ r j ∧ P_eig ℓ r j ≤ 1 / chebDenom ℓ r := by
  have hden_pos : (0 : Q) < chebDenom ℓ r := chebDenom_pos hℓ
  have hinv_nn : (0 : Q) ≤ Q.inv (chebDenom ℓ r) := Q.le_of_lt (Q.inv_pos hden_pos)
  rcases eigVal_in_unit hℓ hj1 hj2 with ⟨hlo, hhi⟩
  rcases chebT_abs_le_one r hlo hhi with ⟨htlo, hthi⟩
  unfold P_eig
  constructor
  · have := Q.mul_le_mul_of_nonneg_right htlo hinv_nn
    have eL : (-1 : Q) * Q.inv (chebDenom ℓ r) = -(1 / chebDenom ℓ r) := by
      show (-1 : Q) * Q.inv (chebDenom ℓ r) = -((1 : Q) * Q.inv (chebDenom ℓ r)); grind
    rw [eL] at this; exact this
  · exact Q.mul_le_mul_of_nonneg_right hthi hinv_nn

/-! ## Section 4: Formal Sum-of-Squares Proof System (Barak Def. 1.8–1.9) and Main Theorems -/

inductive PolyExpr (ℓ : Nat) where
  | const : Q → PolyExpr ℓ
  | varA  : Cube ℓ → PolyExpr ℓ
  | varB  : Cube ℓ → PolyExpr ℓ
  | add   : PolyExpr ℓ → PolyExpr ℓ → PolyExpr ℓ
  | mul   : PolyExpr ℓ → PolyExpr ℓ → PolyExpr ℓ

namespace PolyExpr

def synDeg {ℓ : Nat} : PolyExpr ℓ → Nat
  | .const _ => 0
  | .varA _  => 1
  | .varB _  => 1
  | .add p q => max p.synDeg q.synDeg
  | .mul p q => p.synDeg + q.synDeg

def eval {ℓ : Nat} (a b : Cube ℓ → Q) : PolyExpr ℓ → Q
  | .const c => c
  | .varA x  => a x
  | .varB x  => b x
  | .add p q => p.eval a b + q.eval a b
  | .mul p q => p.eval a b * q.eval a b

def neg {ℓ : Nat} (p : PolyExpr ℓ) : PolyExpr ℓ := .mul (.const (-1)) p
def sub {ℓ : Nat} (p q : PolyExpr ℓ) : PolyExpr ℓ := .add p (neg q)
def smul {ℓ : Nat} (c : Q) (p : PolyExpr ℓ) : PolyExpr ℓ := .mul (.const c) p
def sq {ℓ : Nat} (p : PolyExpr ℓ) : PolyExpr ℓ := .mul p p

theorem neg_synDeg {ℓ : Nat} (p : PolyExpr ℓ) : (neg p).synDeg = p.synDeg := by
  simp [neg, synDeg]

theorem sub_synDeg {ℓ : Nat} (p q : PolyExpr ℓ) : (sub p q).synDeg = max p.synDeg q.synDeg := by
  simp [sub, neg, synDeg]

theorem smul_synDeg {ℓ : Nat} (c : Q) (p : PolyExpr ℓ) : (smul c p).synDeg = p.synDeg := by
  simp [smul, synDeg]

theorem neg_eval {ℓ : Nat} (a b : Cube ℓ → Q) (p : PolyExpr ℓ) :
    (neg p).eval a b = -(p.eval a b) := by
  simp only [neg, eval]; grind

theorem sub_eval {ℓ : Nat} (a b : Cube ℓ → Q) (p q : PolyExpr ℓ) :
    (sub p q).eval a b = p.eval a b - q.eval a b := by
  simp only [sub, neg, eval]; grind

theorem smul_eval {ℓ : Nat} (a b : Cube ℓ → Q) (c : Q) (p : PolyExpr ℓ) :
    (smul c p).eval a b = c * p.eval a b := rfl

def sumCubeE {ℓ : Nat} : {m : Nat} → (Cube m → PolyExpr ℓ) → PolyExpr ℓ
  | 0, f => f ()
  | _ + 1, f => .add (sumCubeE (fun x => f (false, x))) (sumCubeE (fun x => f (true, x)))

theorem sumCubeE_eval {ℓ m : Nat} (a b : Cube ℓ → Q) (f : Cube m → PolyExpr ℓ) :
    (sumCubeE f).eval a b = sumCube (fun x => (f x).eval a b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumCubeE, eval, sumCube, ih]

theorem sumCubeE_synDeg {ℓ m d : Nat} (f : Cube m → PolyExpr ℓ)
    (h : ∀ x, (f x).synDeg ≤ d) : (sumCubeE f).synDeg ≤ d := by
  induction m with
  | zero => exact h ()
  | succ m ih =>
    simp only [sumCubeE, synDeg]
    have h1 := ih (fun x => f (false, x)) (fun x => h (false, x))
    have h2 := ih (fun x => f (true, x)) (fun x => h (true, x))
    omega

end PolyExpr

/-- Formal degree-d Sum-of-Squares proof system (Barak 2014, Definition 1.8–1.9).
    `SoSDeriv E d p` states that `E ⊨_d p ≥ 0` using only inference steps whose
    intermediate polynomials have syntactic degree ≤ d. -/
inductive SoSDeriv {ℓ : Nat} (E : PolyExpr ℓ → Prop) (d : Nat) : PolyExpr ℓ → Prop where
  | axiom_in {p} : E p → p.synDeg ≤ d → SoSDeriv E d p
  | const_nn {c} : (0 : Q) ≤ c → SoSDeriv E d (.const c)
  | add      {p q} : SoSDeriv E d p → SoSDeriv E d q → SoSDeriv E d (.add p q)
  | mul      {p q} : SoSDeriv E d p → SoSDeriv E d q → p.synDeg + q.synDeg ≤ d →
                     SoSDeriv E d (.mul p q)
  | sq       {p} : p.synDeg + p.synDeg ≤ d → SoSDeriv E d (.mul p p)
  | poly_eq  {p q} : SoSDeriv E d p → (∀ a b, p.eval a b = q.eval a b) → q.synDeg ≤ d →
                     SoSDeriv E d q

theorem SoSDeriv.smul_nn {ℓ d : Nat} {E : PolyExpr ℓ → Prop} {c : Q} {p : PolyExpr ℓ}
    (hc : (0 : Q) ≤ c) (hp : SoSDeriv E d p) (hdeg : p.synDeg ≤ d) :
    SoSDeriv E d (PolyExpr.smul c p) :=
  SoSDeriv.mul (SoSDeriv.const_nn hc) hp (by simp [PolyExpr.synDeg, hdeg])

theorem SoSDeriv.sumCubeE {ℓ m d : Nat} {E : PolyExpr ℓ → Prop} (f : Cube m → PolyExpr ℓ)
    (h : ∀ x, SoSDeriv E d (f x)) : SoSDeriv E d (PolyExpr.sumCubeE f) := by
  induction m with
  | zero => exact h ()
  | succ m ih =>
    exact SoSDeriv.add (ih (fun x => f (false, x)) (fun x => h (false, x)))
                       (ih (fun x => f (true, x)) (fun x => h (true, x)))

theorem SoSDeriv.eq_scale {ℓ d : Nat} {E : PolyExpr ℓ → Prop} {p : PolyExpr ℓ}
    (hpos : E p) (hneg : E (PolyExpr.neg p)) (hdeg : p.synDeg ≤ d) (c : Q) :
    SoSDeriv E d (PolyExpr.smul c p) := by
  rcases Q.le_total 0 c with hc | hc
  · exact SoSDeriv.smul_nn hc (SoSDeriv.axiom_in hpos hdeg) hdeg
  · have hnc : (0 : Q) ≤ -c := by
      have := Q.sub_nonneg.mpr hc
      have hid : (0 : Q) - c = -c := by grind
      rw [hid] at this; exact this
    have hderiv : SoSDeriv E d (PolyExpr.smul (-c) (PolyExpr.neg p)) :=
      SoSDeriv.smul_nn hnc (SoSDeriv.axiom_in hneg (by rw [PolyExpr.neg_synDeg]; exact hdeg))
        (by rw [PolyExpr.neg_synDeg]; exact hdeg)
    refine SoSDeriv.poly_eq hderiv ?_ (by rw [PolyExpr.smul_synDeg]; exact hdeg)
    intro a b
    simp only [PolyExpr.smul_eval, PolyExpr.neg_eval]; grind

-- The exact polynomial constraints of Barak Ch. 9, Problem 11, Question 2
def boolA_pos {ℓ : Nat} (x : Cube ℓ) : PolyExpr ℓ :=
  PolyExpr.sub (.mul (.varA x) (.varA x)) (.varA x)

def boolB_pos {ℓ : Nat} (x : Cube ℓ) : PolyExpr ℓ :=
  PolyExpr.sub (.mul (.varB x) (.varB x)) (.varB x)

def edge_pos {ℓ : Nat} (x y : Cube ℓ) : PolyExpr ℓ :=
  .mul (.varA x) (.varB y)

def avgA (ℓ : Nat) : PolyExpr ℓ :=
  PolyExpr.smul (Q.inv (Q.ofNat (2 ^ ℓ))) (PolyExpr.sumCubeE (fun x => .varA x))

def avgB (ℓ : Nat) : PolyExpr ℓ :=
  PolyExpr.smul (Q.inv (Q.ofNat (2 ^ ℓ))) (PolyExpr.sumCubeE (fun x => .varB x))

def sizeA (ℓ : Nat) (δ : Q) : PolyExpr ℓ := PolyExpr.sub (avgA ℓ) (.const δ)
def sizeB (ℓ : Nat) (δ : Q) : PolyExpr ℓ := PolyExpr.sub (avgB ℓ) (.const δ)

theorem avgA_synDeg (ℓ : Nat) : (avgA ℓ).synDeg ≤ 1 := by
  unfold avgA; rw [PolyExpr.smul_synDeg]
  exact PolyExpr.sumCubeE_synDeg _ (fun _ => Nat.le_refl 1)

theorem avgB_synDeg (ℓ : Nat) : (avgB ℓ).synDeg ≤ 1 := by
  unfold avgB; rw [PolyExpr.smul_synDeg]
  exact PolyExpr.sumCubeE_synDeg _ (fun _ => Nat.le_refl 1)

theorem sizeA_synDeg (ℓ : Nat) (δ : Q) : (sizeA ℓ δ).synDeg ≤ 1 := by
  unfold sizeA; rw [PolyExpr.sub_synDeg]
  have := avgA_synDeg ℓ; simp [PolyExpr.synDeg]; omega

theorem sizeB_synDeg (ℓ : Nat) (δ : Q) : (sizeB ℓ δ).synDeg ≤ 1 := by
  unfold sizeB; rw [PolyExpr.sub_synDeg]
  have := avgB_synDeg ℓ; simp [PolyExpr.synDeg]; omega

theorem sizeA_eval {ℓ : Nat} (δ : Q) (a b : Cube ℓ → Q) :
    (sizeA ℓ δ).eval a b = hat a zeroCube - δ := by
  unfold sizeA avgA
  rw [PolyExpr.sub_eval, PolyExpr.smul_eval, PolyExpr.sumCubeE_eval, hat_zero]
  show Q.inv (Q.ofNat (2 ^ ℓ)) * sumCube a - δ = sumCube a * Q.inv (Q.ofNat (2 ^ ℓ)) - δ
  grind

theorem sizeB_eval {ℓ : Nat} (δ : Q) (a b : Cube ℓ → Q) :
    (sizeB ℓ δ).eval a b = hat b zeroCube - δ := by
  unfold sizeB avgB
  rw [PolyExpr.sub_eval, PolyExpr.smul_eval, PolyExpr.sumCubeE_eval, hat_zero]
  show Q.inv (Q.ofNat (2 ^ ℓ)) * sumCube b - δ = sumCube b * Q.inv (Q.ofNat (2 ^ ℓ)) - δ
  grind

/-- The polynomial system encoding subsets A, B ⊆ {0,1}^ℓ with |A|, |B| ≥ δ · 2^ℓ
    and no pair (x, y) ∈ A × B at Hamming distance ≤ r.
    Equalities p = 0 are encoded as {p ≥ 0, -p ≥ 0} per Barak (p. 18). -/
inductive hypercubeConstraints (ℓ r : Nat) (δ : Q) : PolyExpr ℓ → Prop where
  | boolA_p (x : Cube ℓ) : hypercubeConstraints ℓ r δ (boolA_pos x)
  | boolA_n (x : Cube ℓ) : hypercubeConstraints ℓ r δ (PolyExpr.neg (boolA_pos x))
  | boolB_p (x : Cube ℓ) : hypercubeConstraints ℓ r δ (boolB_pos x)
  | boolB_n (x : Cube ℓ) : hypercubeConstraints ℓ r δ (PolyExpr.neg (boolB_pos x))
  | edge_p  (x y : Cube ℓ) (h : hammingDist x y ≤ r) : hypercubeConstraints ℓ r δ (edge_pos x y)
  | edge_n  (x y : Cube ℓ) (h : hammingDist x y ≤ r) :
      hypercubeConstraints ℓ r δ (PolyExpr.neg (edge_pos x y))
  | sizeA_ge : hypercubeConstraints ℓ r δ (sizeA ℓ δ)
  | sizeB_ge : hypercubeConstraints ℓ r δ (sizeB ℓ δ)

-- Linear Walsh-Fourier polynomial expressions hatA_expr S, hatB_expr S (synDeg ≤ 1)
def hatA_expr {ℓ : Nat} (S : Cube ℓ) : PolyExpr ℓ :=
  PolyExpr.smul (Q.inv (Q.ofNat (2 ^ ℓ)))
    (PolyExpr.sumCubeE (fun x => PolyExpr.smul (chi S x) (.varA x)))

def hatB_expr {ℓ : Nat} (S : Cube ℓ) : PolyExpr ℓ :=
  PolyExpr.smul (Q.inv (Q.ofNat (2 ^ ℓ)))
    (PolyExpr.sumCubeE (fun x => PolyExpr.smul (chi S x) (.varB x)))

theorem hatA_expr_synDeg {ℓ : Nat} (S : Cube ℓ) : (hatA_expr S).synDeg ≤ 1 := by
  unfold hatA_expr; rw [PolyExpr.smul_synDeg]
  exact PolyExpr.sumCubeE_synDeg _ (fun _ => by simp [PolyExpr.smul, PolyExpr.synDeg])

theorem hatB_expr_synDeg {ℓ : Nat} (S : Cube ℓ) : (hatB_expr S).synDeg ≤ 1 := by
  unfold hatB_expr; rw [PolyExpr.smul_synDeg]
  exact PolyExpr.sumCubeE_synDeg _ (fun _ => by simp [PolyExpr.smul, PolyExpr.synDeg])

theorem hatA_expr_eval {ℓ : Nat} (S : Cube ℓ) (a b : Cube ℓ → Q) :
    (hatA_expr S).eval a b = hat a S := by
  unfold hatA_expr hat
  rw [PolyExpr.smul_eval, PolyExpr.sumCubeE_eval]
  show Q.inv (Q.ofNat (2 ^ ℓ)) * sumCube (fun x => chi S x * a x) =
       sumCube (fun x => a x * chi S x) * Q.inv (Q.ofNat (2 ^ ℓ))
  rw [Q.mul_comm (Q.inv (Q.ofNat (2 ^ ℓ)))]
  congr 1; apply sumCube_congr; intro x; grind

theorem hatB_expr_eval {ℓ : Nat} (S : Cube ℓ) (a b : Cube ℓ → Q) :
    (hatB_expr S).eval a b = hat b S := by
  unfold hatB_expr hat
  rw [PolyExpr.smul_eval, PolyExpr.sumCubeE_eval]
  show Q.inv (Q.ofNat (2 ^ ℓ)) * sumCube (fun x => chi S x * b x) =
       sumCube (fun x => b x * chi S x) * Q.inv (Q.ofNat (2 ^ ℓ))
  rw [Q.mul_comm (Q.inv (Q.ofNat (2 ^ ℓ)))]
  congr 1; apply sumCube_congr; intro x; grind

-- Case 1: Complete-graph regime (ℓ ≤ r) — trivial degree-2 SoS refutation
theorem degree2_refutation_of_le_radius {ℓ r : Nat} {δ : Q} (hδ : (0 : Q) < δ) (hℓr : ℓ ≤ r) :
    SoSDeriv (hypercubeConstraints ℓ r δ) 2 (.const (-1)) := by
  -- Every pair (x, y) has hammingDist x y ≤ ℓ ≤ r, so -(1/4^ℓ) Σ_{x,y} a_x b_y ≥ 0.
  let invN := Q.inv (Q.ofNat (2 ^ ℓ))
  let negI : PolyExpr ℓ :=
    PolyExpr.sumCubeE (fun x => PolyExpr.sumCubeE (fun y =>
      PolyExpr.smul (-(invN * invN)) (edge_pos x y)))
  have hnegI : SoSDeriv (hypercubeConstraints ℓ r δ) 2 negI := by
    apply SoSDeriv.sumCubeE; intro x
    apply SoSDeriv.sumCubeE; intro y
    have hdist : hammingDist x y ≤ r := Nat.le_trans (hammingDist_le x y) hℓr
    exact SoSDeriv.eq_scale (.edge_p x y hdist) (.edge_n x y hdist)
      (by simp [edge_pos, PolyExpr.synDeg]) (-(invN * invN))
  let sE := sizeA ℓ δ
  let tE := sizeB ℓ δ
  have hs1 : sE.synDeg ≤ 1 := sizeA_synDeg ℓ δ
  have ht1 : tE.synDeg ≤ 1 := sizeB_synDeg ℓ δ
  have hs : SoSDeriv (hypercubeConstraints ℓ r δ) 2 sE :=
    SoSDeriv.axiom_in .sizeA_ge (by omega)
  have ht : SoSDeriv (hypercubeConstraints ℓ r δ) 2 tE :=
    SoSDeriv.axiom_in .sizeB_ge (by omega)
  have hΓ : SoSDeriv (hypercubeConstraints ℓ r δ) 2
      (.add (PolyExpr.smul δ sE) (.add (PolyExpr.smul δ tE) (.mul sE tE))) := by
    refine SoSDeriv.add (SoSDeriv.smul_nn (Q.le_of_lt hδ) hs (by omega))
      (SoSDeriv.add (SoSDeriv.smul_nn (Q.le_of_lt hδ) ht (by omega))
        (SoSDeriv.mul hs ht (by omega)))
  have hcomb := SoSDeriv.add hnegI hΓ
  have hκ_pos : (0 : Q) < δ * δ := Q.mul_pos hδ hδ
  have hscaled := SoSDeriv.smul_nn (Q.le_of_lt (Q.inv_pos hκ_pos)) hcomb (by
    have hnegI_deg : negI.synDeg ≤ 2 :=
      PolyExpr.sumCubeE_synDeg _ (fun _ => PolyExpr.sumCubeE_synDeg _ (fun _ => by
        simp [PolyExpr.smul, edge_pos, PolyExpr.synDeg]))
    simp only [PolyExpr.synDeg, PolyExpr.smul_synDeg]; omega)
  refine SoSDeriv.poly_eq hscaled ?_ (by simp [PolyExpr.synDeg])
  intro a b
  have hnegI_ev : negI.eval a b = -(hat a zeroCube * hat b zeroCube) := by
    simp only [negI, PolyExpr.sumCubeE_eval, PolyExpr.smul_eval, edge_pos, PolyExpr.eval]
    rw [hat_zero, hat_zero]
    show sumCube (fun x => sumCube (fun y => -(invN * invN) * (a x * b y))) =
         -(sumCube a * invN * (sumCube b * invN))
    have hpull : sumCube (fun x => sumCube (fun y => -(invN * invN) * (a x * b y))) =
                 -(invN * invN) * (sumCube a * sumCube b) := by
      calc sumCube (fun x => sumCube (fun y => -(invN * invN) * (a x * b y)))
          = sumCube (fun x => -(invN * invN) * (a x * sumCube b)) := by
              apply sumCube_congr; intro x
              rw [← sumCube_mul_left, ← sumCube_mul_left]
        _ = -(invN * invN) * (sumCube a * sumCube b) := by
              rw [sumCube_mul_left, sumCube_mul_right]
    rw [hpull]; grind
  simp only [PolyExpr.smul_eval, PolyExpr.eval, hnegI_ev, sE, tE, sizeA_eval, sizeB_eval]
  have hid : -(hat a zeroCube * hat b zeroCube) +
             (δ * (hat a zeroCube - δ) + (δ * (hat b zeroCube - δ) +
              (hat a zeroCube - δ) * (hat b zeroCube - δ))) = -(δ * δ) := by grind
  rw [hid]
  have hne : δ * δ ≠ 0 := Q.ne_of_gt hκ_pos
  have hcancel : Q.inv (δ * δ) * -(δ * δ) = -(Q.inv (δ * δ) * (δ * δ)) := by grind
  rw [hcancel, Q.inv_mul_cancel hne]

-- Case 2: Main Chebyshev degree-2 SoS refutation for ℓ ≥ 2 when ε ≤ δ / 2
theorem degree2_refutation_chebyshev {ℓ r : Nat} {δ : Q}
    (hℓ : 2 ≤ ℓ) (hδ : (0 : Q) < δ)
    (hε : 1 / chebDenom ℓ r ≤ δ / (2 : Q)) :
    SoSDeriv (hypercubeConstraints ℓ r δ) 2 (.const (-1)) := by
  let ε : Q := 1 / chebDenom ℓ r
  let invN : Q := Q.inv (Q.ofNat (2 ^ ℓ))
  have hden_pos : (0 : Q) < chebDenom ℓ r := chebDenom_pos hℓ
  have hε_pos : (0 : Q) < ε := Q.div_pos (Q.ofNat_pos (n := 1) (by omega)) hden_pos
  have hε_nn : (0 : Q) ≤ ε := Q.le_of_lt hε_pos
  have h2pos : (0 : Q) < (2 : Q) := Q.ofNat_pos (n := 2) (by omega)
  have h4pos : (0 : Q) < (4 : Q) := Q.ofNat_pos (n := 4) (by omega)
  have h2ne : (2 : Q) ≠ 0 := Q.ne_of_gt h2pos
  have h4ne : (4 : Q) ≠ 0 := Q.ne_of_gt h4pos
  -- 1. Build -I_expr and prove SoSDeriv E 2 negI_expr
  let negIA : PolyExpr ℓ :=
    PolyExpr.sumCubeE (fun x => PolyExpr.smul (-(ε * invN / (2 : Q))) (boolA_pos x))
  let negIB : PolyExpr ℓ :=
    PolyExpr.sumCubeE (fun x => PolyExpr.smul (-(ε * invN / (2 : Q))) (boolB_pos x))
  let negIEdge : PolyExpr ℓ :=
    PolyExpr.sumCubeE (fun x => PolyExpr.sumCubeE (fun y =>
      if h : hammingDist x y ≤ r then
        PolyExpr.smul (-(C_mat r x y * invN)) (edge_pos x y)
      else .const 0))
  let negI : PolyExpr ℓ := .add negIA (.add negIB negIEdge)
  have hnegIA : SoSDeriv (hypercubeConstraints ℓ r δ) 2 negIA := by
    apply SoSDeriv.sumCubeE; intro x
    exact SoSDeriv.eq_scale (.boolA_p x) (.boolA_n x)
      (by simp [boolA_pos, PolyExpr.sub, PolyExpr.neg, PolyExpr.synDeg]) _
  have hnegIB : SoSDeriv (hypercubeConstraints ℓ r δ) 2 negIB := by
    apply SoSDeriv.sumCubeE; intro x
    exact SoSDeriv.eq_scale (.boolB_p x) (.boolB_n x)
      (by simp [boolB_pos, PolyExpr.sub, PolyExpr.neg, PolyExpr.synDeg]) _
  have hnegIEdge : SoSDeriv (hypercubeConstraints ℓ r δ) 2 negIEdge := by
    apply SoSDeriv.sumCubeE; intro x
    apply SoSDeriv.sumCubeE; intro y
    by_cases h : hammingDist x y ≤ r
    · simp only [h, ↓reduceDIte]
      exact SoSDeriv.eq_scale (.edge_p x y h) (.edge_n x y h)
        (by simp [edge_pos, PolyExpr.synDeg]) _
    · simp only [h, ↓reduceDIte]
      exact SoSDeriv.const_nn (Q.le_refl 0)
  have hnegI : SoSDeriv (hypercubeConstraints ℓ r δ) 2 negI :=
    SoSDeriv.add hnegIA (SoSDeriv.add hnegIB hnegIEdge)
  -- 2. Build Σ_expr (sum of squares of degree-1 Walsh forms + (ε/2)(s^2 + t^2))
  let sE := sizeA ℓ δ
  let tE := sizeB ℓ δ
  let sosWalsh : PolyExpr ℓ :=
    PolyExpr.sumCubeE (fun S =>
      if cubeEq S zeroCube then .const 0
      else
        .add (PolyExpr.smul ((ε + P_eig ℓ r (weight S)) / (4 : Q))
                (PolyExpr.sq (.add (hatA_expr S) (hatB_expr S))))
             (PolyExpr.smul ((ε - P_eig ℓ r (weight S)) / (4 : Q))
                (PolyExpr.sq (PolyExpr.sub (hatA_expr S) (hatB_expr S)))))
  let sosST : PolyExpr ℓ :=
    .add (PolyExpr.smul (ε / (2 : Q)) (PolyExpr.sq sE))
         (PolyExpr.smul (ε / (2 : Q)) (PolyExpr.sq tE))
  let sosExpr : PolyExpr ℓ := .add sosWalsh sosST
  have hsosWalsh : SoSDeriv (hypercubeConstraints ℓ r δ) 2 sosWalsh := by
    apply SoSDeriv.sumCubeE; intro S
    cases hc : cubeEq S zeroCube
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne0 : S ≠ zeroCube := fun heq => by
        rw [heq, cubeEq_refl] at hc; cases hc
      have hw1 : 1 ≤ weight S := by
        by_cases hw0 : weight S = 0
        · exact absurd ((weight_eq_zero_iff S).mp hw0) hne0
        · omega
      have hw2 : weight S ≤ ℓ := weight_le S
      rcases P_eig_bound (r := r) hℓ hw1 hw2 with ⟨hlo, hhi⟩
      have hp_nn : (0 : Q) ≤ (ε + P_eig ℓ r (weight S)) / (4 : Q) := by
        apply Q.div_nonneg _ h4pos
        have := Q.sub_nonneg.mpr hlo
        have hid : ε + P_eig ℓ r (weight S) = P_eig ℓ r (weight S) - (-ε) := by grind
        rw [hid]; exact this
      have hm_nn : (0 : Q) ≤ (ε - P_eig ℓ r (weight S)) / (4 : Q) :=
        Q.div_nonneg (Q.sub_nonneg.mpr hhi) h4pos
      have hdeg_add : (PolyExpr.add (hatA_expr S) (hatB_expr S)).synDeg ≤ 1 := by
        simp only [PolyExpr.synDeg]; have := hatA_expr_synDeg S; have := hatB_expr_synDeg S; omega
      have hdeg_sub : (PolyExpr.sub (hatA_expr S) (hatB_expr S)).synDeg ≤ 1 := by
        rw [PolyExpr.sub_synDeg]; have := hatA_expr_synDeg S; have := hatB_expr_synDeg S; omega
      refine SoSDeriv.add
        (SoSDeriv.smul_nn hp_nn (SoSDeriv.sq (by omega))
          (by show ((hatA_expr S).add (hatB_expr S)).synDeg + ((hatA_expr S).add (hatB_expr S)).synDeg ≤ 2; omega))
        (SoSDeriv.smul_nn hm_nn (SoSDeriv.sq (by omega))
          (by show ((hatA_expr S).sub (hatB_expr S)).synDeg + ((hatA_expr S).sub (hatB_expr S)).synDeg ≤ 2; omega))
    · simp only [↓reduceIte]; exact SoSDeriv.const_nn (Q.le_refl 0)
  have hs1 : sE.synDeg ≤ 1 := sizeA_synDeg ℓ δ
  have ht1 : tE.synDeg ≤ 1 := sizeB_synDeg ℓ δ
  have hsosST : SoSDeriv (hypercubeConstraints ℓ r δ) 2 sosST := by
    have hε2_nn : (0 : Q) ≤ ε / (2 : Q) := Q.div_nonneg hε_nn h2pos
    refine SoSDeriv.add
      (SoSDeriv.smul_nn hε2_nn (SoSDeriv.sq (by omega)) (by simp [PolyExpr.sq, PolyExpr.synDeg]; omega))
      (SoSDeriv.smul_nn hε2_nn (SoSDeriv.sq (by omega)) (by simp [PolyExpr.sq, PolyExpr.synDeg]; omega))
  have hsos : SoSDeriv (hypercubeConstraints ℓ r δ) 2 sosExpr := SoSDeriv.add hsosWalsh hsosST
  -- 3. Build Γ_expr = coeff * s + coeff * t + s * t where coeff = δ + ε*δ - ε/2 ≥ 0
  let coeff : Q := δ + ε * δ - ε / (2 : Q)
  have hcoeff_nn : (0 : Q) ≤ coeff := by
    -- ε ≤ δ/2 ⇒ ε/2 ≤ δ/4 ≤ δ, and ε*δ ≥ 0, so δ + ε*δ - ε/2 ≥ 0
    have hε2_le : ε / (2 : Q) ≤ δ / (4 : Q) := by
      have h := Q.mul_le_mul_of_nonneg_right hε (Q.le_of_lt (Q.inv_pos h2pos))
      have hR : (δ / (2 : Q)) * Q.inv (2 : Q) = δ / (4 : Q) := by
        show (δ / (2 : Q)) * ((1 : Q) / (2 : Q)) = δ / (4 : Q)
        rw [Q.div_mul_div, Q.mul_one]
        have h22 : (2 : Q) * (2 : Q) = (4 : Q) := by grind
        rw [h22]
      rw [hR] at h; exact h
    have hδ4_le : δ / (4 : Q) ≤ δ := by
      have h14 : Q.ofNat 1 ≤ Q.ofNat 4 := Q.ofNat_le_ofNat (by omega)
      have hinv := Q.inv_le_inv_of_le (Q.ofNat_pos (n := 1) (by omega)) h14
      have hmul := Q.mul_le_mul_of_nonneg_left hinv (Q.le_of_lt hδ)
      have hinv1 : Q.inv (Q.ofNat 1) = (1 : Q) := by
        have h1ne : Q.ofNat 1 ≠ 0 := Q.ofNat_ne_zero (n := 1) (by omega)
        have h := Q.mul_inv_cancel h1ne
        have h1eq : Q.ofNat 1 = (1 : Q) := rfl
        rw [h1eq, Q.one_mul] at h; exact h
      rw [hinv1, Q.mul_one] at hmul; exact hmul
    have h1 : (0 : Q) ≤ δ - ε / (2 : Q) := Q.sub_nonneg.mpr (Q.le_trans hε2_le hδ4_le)
    have h2 : (0 : Q) ≤ ε * δ := Q.mul_nonneg hε_nn (Q.le_of_lt hδ)
    have h3 := Q.add_le_add h1 h2
    have hid : (δ - ε / (2 : Q)) + ε * δ = coeff := by unfold coeff; grind
    rw [Q.add_zero, hid] at h3; exact h3
  let coneExpr : PolyExpr ℓ :=
    .add (PolyExpr.smul coeff sE) (.add (PolyExpr.smul coeff tE) (.mul sE tE))
  have hs : SoSDeriv (hypercubeConstraints ℓ r δ) 2 sE :=
    SoSDeriv.axiom_in .sizeA_ge (by omega)
  have ht : SoSDeriv (hypercubeConstraints ℓ r δ) 2 tE :=
    SoSDeriv.axiom_in .sizeB_ge (by omega)
  have hcone : SoSDeriv (hypercubeConstraints ℓ r δ) 2 coneExpr :=
    SoSDeriv.add (SoSDeriv.smul_nn hcoeff_nn hs (by omega))
      (SoSDeriv.add (SoSDeriv.smul_nn hcoeff_nn ht (by omega))
        (SoSDeriv.mul hs ht (by omega)))
  -- 4. Combine (-I) + Σ + Γ = -κ with κ = δ^2 - ε*δ*(1 - δ) > 0
  let κ : Q := δ * δ - ε * δ * (1 - δ)
  have hκ_pos : (0 : Q) < κ := by
    -- κ = δ*(δ - ε) + ε*δ^2 ≥ δ*(δ/2) + 0 > 0
    have hδ_half : (0 : Q) < δ / (2 : Q) := Q.div_pos hδ h2pos
    have hδ_sub : δ / (2 : Q) ≤ δ - ε := by
      have h1 := Q.sub_nonneg.mpr hε
      have hid : (δ - ε) - δ / (2 : Q) = δ / (2 : Q) - ε := by
        have h2d : (2 : Q) * (δ / (2 : Q)) = δ := by
          rw [Q.mul_comm, Q.div_mul_cancel h2ne]
        grind
      exact Q.sub_nonneg.mp (by rw [hid]; exact h1)
    have hterm1 : (0 : Q) < δ * (δ - ε) := Q.mul_pos hδ (Q.lt_of_lt_of_le hδ_half hδ_sub)
    have hterm2 : (0 : Q) ≤ ε * (δ * δ) := Q.mul_nonneg hε_nn (Q.sq_nonneg δ)
    have hsum := Q.add_le_add_left hterm2 (δ * (δ - ε))
    rw [Q.add_zero] at hsum
    have hid : δ * (δ - ε) + ε * (δ * δ) = κ := by unfold κ; grind
    rw [hid] at hsum
    exact Q.lt_of_lt_of_le hterm1 hsum
  let totalExpr : PolyExpr ℓ := .add negI (.add sosExpr coneExpr)
  have htotal : SoSDeriv (hypercubeConstraints ℓ r δ) 2 totalExpr :=
    SoSDeriv.add hnegI (SoSDeriv.add hsos hcone)
  have htotal_deg : totalExpr.synDeg ≤ 2 := by
    have hd1 : negIA.synDeg ≤ 2 := PolyExpr.sumCubeE_synDeg _ (fun _ => by
      simp [PolyExpr.smul, boolA_pos, PolyExpr.sub, PolyExpr.neg, PolyExpr.synDeg])
    have hd2 : negIB.synDeg ≤ 2 := PolyExpr.sumCubeE_synDeg _ (fun _ => by
      simp [PolyExpr.smul, boolB_pos, PolyExpr.sub, PolyExpr.neg, PolyExpr.synDeg])
    have hd3 : negIEdge.synDeg ≤ 2 := PolyExpr.sumCubeE_synDeg _ (fun x =>
      PolyExpr.sumCubeE_synDeg _ (fun y => by
        by_cases h : hammingDist x y ≤ r <;> simp [h, PolyExpr.smul, edge_pos, PolyExpr.synDeg]))
    have hd4 : sosWalsh.synDeg ≤ 2 := PolyExpr.sumCubeE_synDeg _ (fun S => by
      cases cubeEq S zeroCube
      · simp only [Bool.false_eq_true, ↓reduceIte, PolyExpr.synDeg, PolyExpr.smul_synDeg,
                   PolyExpr.sq, PolyExpr.sub_synDeg]
        have := hatA_expr_synDeg S; have := hatB_expr_synDeg S; omega
      · simp [PolyExpr.synDeg])
    simp only [totalExpr, negI, sosExpr, sosST, coneExpr, PolyExpr.synDeg,
               PolyExpr.smul_synDeg, PolyExpr.sq]; omega
  have hscaled := SoSDeriv.smul_nn (Q.le_of_lt (Q.inv_pos hκ_pos)) htotal htotal_deg
  refine SoSDeriv.poly_eq hscaled ?_ (by simp [PolyExpr.synDeg])
  intro a b
  -- Evaluate totalExpr at (a, b) and show it equals -κ
  have hev_negIA : negIA.eval a b = -(ε / (2 : Q)) * (sumCube (fun x => a x * a x) / Q.ofNat (2 ^ ℓ) - hat a zeroCube) := by
    simp only [negIA, PolyExpr.sumCubeE_eval, PolyExpr.smul_eval, boolA_pos, PolyExpr.sub_eval, PolyExpr.eval]
    rw [sumCube_mul_left, sumCube_sub, hat_zero]
    show -(ε * invN / (2 : Q)) * (sumCube (fun x => a x * a x) - sumCube a) =
         -(ε / (2 : Q)) * (sumCube (fun x => a x * a x) * invN - sumCube a * invN)
    show -((ε * invN) * Q.inv (2 : Q)) * (sumCube (fun x => a x * a x) - sumCube a) =
         -(ε * Q.inv (2 : Q)) * (sumCube (fun x => a x * a x) * invN - sumCube a * invN)
    grind
  have hev_negIB : negIB.eval a b = -(ε / (2 : Q)) * (sumCube (fun x => b x * b x) / Q.ofNat (2 ^ ℓ) - hat b zeroCube) := by
    simp only [negIB, PolyExpr.sumCubeE_eval, PolyExpr.smul_eval, boolB_pos, PolyExpr.sub_eval, PolyExpr.eval]
    rw [sumCube_mul_left, sumCube_sub, hat_zero]
    show -((ε * invN) * Q.inv (2 : Q)) * (sumCube (fun x => b x * b x) - sumCube b) =
         -(ε * Q.inv (2 : Q)) * (sumCube (fun x => b x * b x) * invN - sumCube b * invN)
    grind
  have hev_negIEdge : negIEdge.eval a b = -(sumCube (fun S => P_eig ℓ r (weight S) * hat a S * hat b S)) := by
    simp only [negIEdge, PolyExpr.sumCubeE_eval]
    have hcongr : sumCube (fun x => sumCube (fun y =>
        (if h : hammingDist x y ≤ r then PolyExpr.smul (-(C_mat r x y * invN)) (edge_pos x y)
         else .const 0).eval a b)) =
        -(sumCube (fun x => sumCube (fun y => C_mat r x y * a x * b y)) / Q.ofNat (2 ^ ℓ)) := by
      have h1 : sumCube (fun x => sumCube (fun y =>
          (if h : hammingDist x y ≤ r then PolyExpr.smul (-(C_mat r x y * invN)) (edge_pos x y)
           else .const 0).eval a b)) =
          sumCube (fun x => sumCube (fun y => (-invN) * (C_mat r x y * a x * b y))) := by
        apply sumCube_congr; intro x
        apply sumCube_congr; intro y
        by_cases h : hammingDist x y ≤ r
        · simp only [h, ↓reduceDIte, PolyExpr.smul_eval, edge_pos, PolyExpr.eval]; grind
        · simp only [h, ↓reduceDIte, PolyExpr.eval]
          have hgt : r < hammingDist x y := by omega
          rw [C_mat_eq_zero_of_gt r x y hgt]; grind
      rw [h1]
      have hpull : sumCube (fun x => sumCube (fun y => (-invN) * (C_mat r x y * a x * b y))) =
                   (-invN) * sumCube (fun x => sumCube (fun y => C_mat r x y * a x * b y)) := by
        rw [← sumCube_mul_left]
        apply sumCube_congr; intro x; rw [sumCube_mul_left]
      rw [hpull]
      show (-invN) * sumCube (fun x => sumCube (fun y => C_mat r x y * a x * b y)) =
           -(sumCube (fun x => sumCube (fun y => C_mat r x y * a x * b y)) * invN)
      grind
    rw [hcongr, C_mat_bilinear_fourier r a b]
  have hev_sosWalsh : sosWalsh.eval a b =
      (ε / (2 : Q)) * (sumCube (fun S => hat a S * hat a S) - hat a zeroCube * hat a zeroCube) +
      (ε / (2 : Q)) * (sumCube (fun S => hat b S * hat b S) - hat b zeroCube * hat b zeroCube) +
      (sumCube (fun S => P_eig ℓ r (weight S) * hat a S * hat b S) - hat a zeroCube * hat b zeroCube) := by
    simp only [sosWalsh, PolyExpr.sumCubeE_eval]
    have hterm : ∀ S : Cube ℓ,
        (if cubeEq S zeroCube then (PolyExpr.const 0).eval a b
         else ((PolyExpr.smul ((ε + P_eig ℓ r (weight S)) / (4 : Q))
                  (PolyExpr.sq (.add (hatA_expr S) (hatB_expr S)))).eval a b +
               (PolyExpr.smul ((ε - P_eig ℓ r (weight S)) / (4 : Q))
                  (PolyExpr.sq (PolyExpr.sub (hatA_expr S) (hatB_expr S)))).eval a b)) =
        if cubeEq S zeroCube then 0
        else (ε / (2 : Q)) * (hat a S * hat a S) + (ε / (2 : Q)) * (hat b S * hat b S) +
             P_eig ℓ r (weight S) * hat a S * hat b S := by
      intro S
      cases cubeEq S zeroCube
      · simp only [Bool.false_eq_true, ↓reduceIte, PolyExpr.smul_eval, PolyExpr.sq,
                   PolyExpr.eval, PolyExpr.sub_eval, hatA_expr_eval, hatB_expr_eval]
        have h4inv : (4 : Q) * Q.inv (4 : Q) = 1 := Q.mul_inv_cancel h4ne
        have h2inv : (2 : Q) * Q.inv (4 : Q) = Q.inv (2 : Q) := by
          have : (2 : Q) * ((2 : Q) * Q.inv (4 : Q)) = (2 : Q) * Q.inv (2 : Q) := by
            rw [Q.mul_inv_cancel h2ne]; have h22 : (2 : Q) * (2 : Q) = (4 : Q) := by grind
            rw [← Q.mul_assoc, h22, h4inv]
          have hmul := congrArg (fun z => Q.inv (2 : Q) * z) this
          rw [← Q.mul_assoc, Q.inv_mul_cancel h2ne, Q.one_mul, ← Q.mul_assoc,
              Q.inv_mul_cancel h2ne, Q.one_mul] at hmul
          exact hmul
        show ((ε + P_eig ℓ r (weight S)) * Q.inv (4 : Q)) * ((hat a S + hat b S) * (hat a S + hat b S)) +
             ((ε - P_eig ℓ r (weight S)) * Q.inv (4 : Q)) * ((hat a S - hat b S) * (hat a S - hat b S)) =
             (ε * Q.inv (2 : Q)) * (hat a S * hat a S) + (ε * Q.inv (2 : Q)) * (hat b S * hat b S) +
             P_eig ℓ r (weight S) * hat a S * hat b S
        rw [← h2inv]; grind
      · rfl
    have hcongr : sumCube (fun S => (if cubeEq S zeroCube then PolyExpr.const 0
          else .add (PolyExpr.smul ((ε + P_eig ℓ r (weight S)) / (4 : Q))
                      (PolyExpr.sq (.add (hatA_expr S) (hatB_expr S))))
                    (PolyExpr.smul ((ε - P_eig ℓ r (weight S)) / (4 : Q))
                      (PolyExpr.sq (PolyExpr.sub (hatA_expr S) (hatB_expr S))))).eval a b) =
        sumCube (fun S => if cubeEq S zeroCube then 0
          else (ε / (2 : Q)) * (hat a S * hat a S) + (ε / (2 : Q)) * (hat b S * hat b S) +
               P_eig ℓ r (weight S) * hat a S * hat b S) := by
      apply sumCube_congr; intro S
      cases hc : cubeEq S zeroCube
      · simp only [Bool.false_eq_true, ↓reduceIte, PolyExpr.eval]
        have := hterm S; simp only [hc, Bool.false_eq_true, ↓reduceIte] at this; exact this
      · rfl
    rw [hcongr]
    have hsplit_a := sumCube_split_zero (fun S => hat a S * hat a S)
    have hsplit_b := sumCube_split_zero (fun S => hat b S * hat b S)
    have hsplit_p := sumCube_split_zero (fun S => P_eig ℓ r (weight S) * hat a S * hat b S)
    rw [weight_zeroCube, P_eig_zero hℓ, Q.one_mul] at hsplit_p
    have h3 : sumCube (fun S => if cubeEq S zeroCube then (0 : Q)
                else (ε / (2 : Q)) * (hat a S * hat a S) + (ε / (2 : Q)) * (hat b S * hat b S) +
                     P_eig ℓ r (weight S) * hat a S * hat b S) =
              (ε / (2 : Q)) * sumCube (fun S => if cubeEq S zeroCube then 0 else hat a S * hat a S) +
              (ε / (2 : Q)) * sumCube (fun S => if cubeEq S zeroCube then 0 else hat b S * hat b S) +
              sumCube (fun S => if cubeEq S zeroCube then 0 else P_eig ℓ r (weight S) * hat a S * hat b S) := by
      rw [← sumCube_mul_left, ← sumCube_mul_left, ← sumCube_add, ← sumCube_add]
      apply sumCube_congr; intro S
      cases cubeEq S zeroCube <;> simp [Q.mul_zero, Q.add_zero]
    rw [h3]; grind
  rw [parseval a, parseval b] at hev_sosWalsh
  simp only [PolyExpr.smul_eval, totalExpr, negI, sosExpr, sosST, coneExpr,
             PolyExpr.eval, PolyExpr.sq, hev_negIA, hev_negIB, hev_negIEdge,
             hev_sosWalsh, sE, tE, sizeA_eval, sizeB_eval]
  have htotal_ev :
      -(ε / (2 : Q)) * (sumCube (fun x => a x * a x) / Q.ofNat (2 ^ ℓ) - hat a zeroCube) +
      (-(ε / (2 : Q)) * (sumCube (fun x => b x * b x) / Q.ofNat (2 ^ ℓ) - hat b zeroCube) +
       -sumCube (fun S => P_eig ℓ r (weight S) * hat a S * hat b S)) +
      ((ε / (2 : Q) * (sumCube (fun x => a x * a x) / Q.ofNat (2 ^ ℓ) - hat a zeroCube * hat a zeroCube) +
        ε / (2 : Q) * (sumCube (fun x => b x * b x) / Q.ofNat (2 ^ ℓ) - hat b zeroCube * hat b zeroCube) +
        (sumCube (fun S => P_eig ℓ r (weight S) * hat a S * hat b S) - hat a zeroCube * hat b zeroCube) +
        (ε / (2 : Q) * ((hat a zeroCube - δ) * (hat a zeroCube - δ)) +
         ε / (2 : Q) * ((hat b zeroCube - δ) * (hat b zeroCube - δ)))) +
       (coeff * (hat a zeroCube - δ) +
        (coeff * (hat b zeroCube - δ) + (hat a zeroCube - δ) * (hat b zeroCube - δ)))) = -κ := by
    unfold coeff κ
    have h2e : (2 : Q) * (ε / (2 : Q)) = ε := by rw [Q.mul_comm, Q.div_mul_cancel h2ne]
    grind
  rw [htotal_ev]
  have hne : κ ≠ 0 := Q.ne_of_gt hκ_pos
  have hcancel : Q.inv κ * (-κ) = -(Q.inv κ * κ) := by grind
  rw [hcancel, Q.inv_mul_cancel hne]

/-! ## Section 5: Main Resolution Theorems and Corollaries -/

/-- Auxiliary arithmetic: if c₀^2 · δ ≥ 1 and c₀^2 · ℓ ≤ r^2 with ℓ ≥ 2, then
    1 / chebDenom ℓ r ≤ δ / 2. -/
theorem eps_le_half_delta {ℓ r c₀ : Nat} {δ : Q}
    (hℓ : 2 ≤ ℓ) (hδ : (0 : Q) < δ)
    (hc0 : (1 : Q) ≤ Q.ofNat (c₀ * c₀) * δ)
    (hr : c₀ * c₀ * ℓ ≤ r * r) :
    1 / chebDenom ℓ r ≤ δ / (2 : Q) := by
  have h2pos : (0 : Q) < (2 : Q) := Q.ofNat_pos (n := 2) (by omega)
  have hδ2_pos : (0 : Q) < δ / (2 : Q) := Q.div_pos hδ h2pos
  have hden_ge := chebDenom_ge (r := r) hℓ
  -- Suffices to show 2 / δ ≤ chebDenom ℓ r, since then 1 / chebDenom ≤ δ / 2.
  have h2δ_le : (2 : Q) / δ ≤ chebDenom ℓ r := by
    -- We have 2 / δ ≤ 2 * (c₀^2) ≤ 2 * r^2 / ℓ ≤ 2 * r^2 / (ℓ - 1) ≤ 1 + 2*r^2/(ℓ-1) ≤ chebDenom
    have h1 : (2 : Q) / δ ≤ Q.ofNat (2 * (c₀ * c₀)) := by
      have hmul := Q.mul_le_mul_of_nonneg_left hc0 (Q.le_of_lt (Q.div_pos h2pos hδ))
      rw [Q.mul_one] at hmul
      have hR : ((2 : Q) / δ) * (Q.ofNat (c₀ * c₀) * δ) = Q.ofNat (2 * (c₀ * c₀)) := by
        rw [Q.ofNat_mul 2 (c₀ * c₀)]
        have hcancel : ((2 : Q) / δ) * δ = (2 : Q) := Q.div_mul_cancel (Q.ne_of_gt hδ)
        calc ((2 : Q) / δ) * (Q.ofNat (c₀ * c₀) * δ)
            = (((2 : Q) / δ) * δ) * Q.ofNat (c₀ * c₀) := by grind
          _ = (2 : Q) * Q.ofNat (c₀ * c₀) := by rw [hcancel]
      rw [hR] at hmul; exact hmul
    have h2 : Q.ofNat (2 * (c₀ * c₀)) ≤ Q.ofNat (2 * r * r) / Q.ofNat (ℓ - 1) := by
      have hnat : 2 * (c₀ * c₀) * (ℓ - 1) ≤ 2 * r * r := by
        have h1' : c₀ * c₀ * (ℓ - 1) ≤ c₀ * c₀ * ℓ := Nat.mul_le_mul_left _ (by omega)
        have h2' : 2 * (c₀ * c₀ * (ℓ - 1)) ≤ 2 * (r * r) := Nat.mul_le_mul_left 2 (Nat.le_trans h1' hr)
        grind
      have hq := Q.ofNat_le_ofNat hnat
      rw [Q.ofNat_mul (2 * (c₀ * c₀)) (ℓ - 1)] at hq
      have hmul := Q.mul_le_mul_of_nonneg_right hq (Q.le_of_lt (Q.inv_pos (Q.ofNat_pos (n := ℓ - 1) (by omega))))
      rw [Q.mul_assoc, Q.mul_inv_cancel (Q.ofNat_ne_zero (n := ℓ - 1) (by omega)), Q.mul_one] at hmul
      exact hmul
    have h3 : Q.ofNat (2 * r * r) / Q.ofNat (ℓ - 1) ≤ 1 + Q.ofNat (2 * r * r) / Q.ofNat (ℓ - 1) := by
      have h01 : (0 : Q) ≤ (1 : Q) := Q.ofNat_le_ofNat (Nat.zero_le 1)
      have := Q.add_le_add_right h01 (Q.ofNat (2 * r * r) / Q.ofNat (ℓ - 1))
      rw [Q.zero_add] at this; exact this
    exact Q.le_trans h1 (Q.le_trans h2 (Q.le_trans h3 hden_ge))
  have hinv := Q.inv_le_inv_of_le (Q.div_pos h2pos hδ) h2δ_le
  have hL : Q.inv (chebDenom ℓ r) = 1 / chebDenom ℓ r := by
    show Q.inv (chebDenom ℓ r) = (1 : Q) * Q.inv (chebDenom ℓ r); grind
  have hR : Q.inv ((2 : Q) / δ) = δ / (2 : Q) := by
    have hne : (2 : Q) / δ ≠ 0 := Q.ne_of_gt (Q.div_pos h2pos hδ)
    have hprod : ((2 : Q) / δ) * (δ / (2 : Q)) = 1 := by
      rw [Q.div_mul_div, Q.mul_comm (2 : Q) δ, Q.div_self (Q.ne_of_gt (Q.mul_pos hδ h2pos))]
    calc Q.inv ((2 : Q) / δ)
        = Q.inv ((2 : Q) / δ) * (((2 : Q) / δ) * (δ / (2 : Q))) := by rw [hprod, Q.mul_one]
      _ = (Q.inv ((2 : Q) / δ) * ((2 : Q) / δ)) * (δ / (2 : Q)) := (Q.mul_assoc _ _ _).symm
      _ = 1 * (δ / (2 : Q)) := by rw [Q.inv_mul_cancel hne]
      _ = δ / (2 : Q) := Q.one_mul _
  rw [hL, hR] at hinv; exact hinv

/-- **Main Theorem (Barak 2014, Chapter 9, Problem 11, Question 2 — Constant-Degree SoS)**:
    For every rational δ > 0, there exists c > 0 such that for every dimension ℓ and
    every radius r with r ≥ c √ℓ (i.e., c² · ℓ ≤ r²), the polynomial system encoding
    subsets A, B ⊆ {0, 1}^ℓ with |A|, |B| ≥ δ · 2^ℓ and no pair at Hamming distance ≤ r
    has a **degree-2 Sum-of-Squares refutation** (`SoSDeriv ... 2 (.const (-1))`). -/
theorem problem11_q2_sos_refutation (δ : Q) (hδ : (0 : Q) < δ) :
    ∃ c : Nat, 0 < c ∧
      ∀ (ℓ r : Nat),
        c * c * ℓ ≤ r * r →
        SoSDeriv (hypercubeConstraints ℓ r δ) 2 (.const (-1)) := by
  rcases Q.exists_nat_mul_ge_one hδ with ⟨m, hm_pos, hm_ge⟩
  refine ⟨m, hm_pos, fun ℓ r hr => ?_⟩
  by_cases hℓ2 : 2 ≤ ℓ
  · have hc0 : (1 : Q) ≤ Q.ofNat (m * m) * δ := by
      have hm_le : m ≤ m * m := Nat.le_mul_of_pos_left m hm_pos
      have := Q.mul_le_mul_of_nonneg_right (Q.ofNat_le_ofNat hm_le) (Q.le_of_lt hδ)
      exact Q.le_trans hm_ge this
    exact degree2_refutation_chebyshev hℓ2 hδ (eps_le_half_delta hℓ2 hδ hc0 hr)
  · -- ℓ = 0 or ℓ = 1: since m ≥ 1 and m^2 * ℓ ≤ r^2, we have ℓ ≤ r
    have hℓr : ℓ ≤ r := by
      cases ℓ with
      | zero => exact Nat.zero_le r
      | succ ℓ' =>
        have hℓ1 : ℓ' = 0 := by omega
        subst hℓ1
        have h1 : 1 ≤ r * r := by
          have : 1 ≤ m * m := Nat.mul_pos hm_pos hm_pos
          omega
        cases r with
        | zero => simp at h1
        | succ r' => omega
    exact degree2_refutation_of_le_radius hδ hℓr

/-- Pure Nat helper: if (c₀ + 1)^2 * ℓ < (r + 1)^2 with ℓ ≥ 1, then c₀^2 * ℓ ≤ r^2. -/
theorem nat_sq_ge_of_succ_sq_gt {c₀ ℓ r : Nat} (hℓ : 1 ≤ ℓ)
    (hlt : (c₀ + 1) * (c₀ + 1) * ℓ < (r + 1) * (r + 1)) :
    c₀ * c₀ * ℓ ≤ r * r := by
  by_cases h : c₀ * c₀ * ℓ ≤ r * r
  · exact h
  · exfalso
    have hr_le : r * r ≤ c₀ * c₀ * ℓ := by omega
    have hr_le2 : r ≤ c₀ * ℓ := by
      by_cases h2 : r ≤ c₀ * ℓ
      · exact h2
      · exfalso
        have hgt : c₀ * ℓ + 1 ≤ r := by omega
        have hmul1 : (c₀ * ℓ + 1) * (c₀ * ℓ + 1) ≤ r * r := Nat.mul_le_mul hgt hgt
        have hmul2 : c₀ * c₀ * ℓ * 1 ≤ c₀ * c₀ * ℓ * ℓ := Nat.mul_le_mul_left _ hℓ
        have h3 : c₀ * c₀ * ℓ ≤ c₀ * ℓ * (c₀ * ℓ) := by grind
        have h4 : c₀ * ℓ * (c₀ * ℓ) < (c₀ * ℓ + 1) * (c₀ * ℓ + 1) := by grind
        omega
    have hstep : (r + 1) * (r + 1) ≤ (c₀ + 1) * (c₀ + 1) * ℓ := by grind
    omega

/-- Exact floor-threshold formulation: for every δ > 0, there exists c > 0 such that
    for every ℓ and r = ⌊c √ℓ⌋ = `Nat.sqrt (c * c * ℓ)`, there is a degree-2 SoS refutation. -/
theorem problem11_q2_sqrt_ell (δ : Q) (hδ : (0 : Q) < δ) :
    ∃ c : Nat, 0 < c ∧
      ∀ (ℓ : Nat),
        SoSDeriv (hypercubeConstraints ℓ (Nat.sqrt (c * c * ℓ)) δ) 2 (.const (-1)) := by
  rcases problem11_q2_sos_refutation δ hδ with ⟨c₀, hc0_pos, hmain⟩
  refine ⟨c₀ + 1, by omega, fun ℓ => ?_⟩
  cases ℓ with
  | zero => exact hmain 0 _ (by simp)
  | succ ℓ' =>
    exact hmain (ℓ' + 1) (Nat.sqrt ((c₀ + 1) * (c₀ + 1) * (ℓ' + 1)))
      (nat_sq_ge_of_succ_sq_gt (by omega) (Nat.lt_succ_sqrt _))

/-- Literal-text corollary for Barak's notes (where the radius is written `c √n` with `n = 2^ℓ`):
    since `ℓ ≤ 2^ℓ`, `⌊c √ℓ⌋ ≤ ⌊c √(2^ℓ)⌋`, so the exact same degree-2 SoS refutation holds. -/
theorem nat_le_pow2 (ℓ : Nat) : ℓ ≤ 2 ^ ℓ := by
  induction ℓ with
  | zero => omega
  | succ ℓ ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ ℓ := Nat.pow_pos (by omega)
    omega

theorem problem11_q2_literal_sqrt_n (δ : Q) (hδ : (0 : Q) < δ) :
    ∃ c : Nat, 0 < c ∧
      ∀ (ℓ : Nat),
        SoSDeriv (hypercubeConstraints ℓ (Nat.sqrt (c * c * 2 ^ ℓ)) δ) 2 (.const (-1)) := by
  rcases problem11_q2_sos_refutation δ hδ with ⟨c₀, hc0_pos, hmain⟩
  refine ⟨c₀ + 1, by omega, fun ℓ => ?_⟩
  cases ℓ with
  | zero => exact hmain 0 _ (by simp)
  | succ ℓ' =>
    have hle_n : (c₀ + 1) * (c₀ + 1) * (ℓ' + 1) ≤ (c₀ + 1) * (c₀ + 1) * 2 ^ (ℓ' + 1) :=
      Nat.mul_le_mul_left _ (nat_le_pow2 (ℓ' + 1))
    exact hmain (ℓ' + 1) (Nat.sqrt ((c₀ + 1) * (c₀ + 1) * 2 ^ (ℓ' + 1)))
      (nat_sq_ge_of_succ_sq_gt (by omega) (Nat.lt_of_le_of_lt hle_n (Nat.lt_succ_sqrt _)))

/-! ## Section 6: Soundness for Degree-2 Pseudo-Expectations and Classical Corollary -/

/-- A degree-d pseudo-expectation operator consistent with constraints `E`
    (Barak 2014, Definitions 1.4 & 1.6, Exercise 1.15). -/
structure PseudoExpectation (ℓ d : Nat) (E : PolyExpr ℓ → Prop) where
  Etilde : PolyExpr ℓ → Q
  norm_const : ∀ c : Q, Etilde (.const c) = c
  add_linear : ∀ p q, Etilde (.add p q) = Etilde p + Etilde q
  poly_equiv : ∀ p q, (∀ a b, p.eval a b = q.eval a b) → Etilde p = Etilde q
  psd : ∀ p, p.synDeg + p.synDeg ≤ d → (0 : Q) ≤ Etilde (.mul p p)
  consistent_axiom : ∀ p, E p → p.synDeg ≤ d → (0 : Q) ≤ Etilde p
  consistent_mul : ∀ p q,
      SoSDeriv E d p → SoSDeriv E d q → p.synDeg + q.synDeg ≤ d →
      (0 : Q) ≤ Etilde p → (0 : Q) ≤ Etilde q → (0 : Q) ≤ Etilde (.mul p q)

/-- Soundness of degree-d SoS derivations against any consistent degree-d pseudo-expectation
    (Barak 2014, Exercise 1.15). -/
theorem sosDeriv_pseudo_nonneg {ℓ d : Nat} {E : PolyExpr ℓ → Prop}
    (μ : PseudoExpectation ℓ d E) {p : PolyExpr ℓ} (h : SoSDeriv E d p) :
    (0 : Q) ≤ μ.Etilde p := by
  induction h with
  | axiom_in hp hdeg => exact μ.consistent_axiom _ hp hdeg
  | const_nn hc => rw [μ.norm_const]; exact hc
  | add _ _ ih1 ih2 =>
    rw [μ.add_linear]; have := Q.add_le_add ih1 ih2; rw [Q.add_zero] at this; exact this
  | mul hp hq hdeg ih1 ih2 => exact μ.consistent_mul _ _ hp hq hdeg ih1 ih2
  | sq hdeg => exact μ.psd _ hdeg
  | poly_eq _ heq _ ih => rw [← μ.poly_equiv _ _ heq]; exact ih

/-- No degree-2 pseudo-expectation consistent with `hypercubeConstraints ℓ r δ` exists
    whenever a degree-2 SoS refutation exists. -/
theorem no_degree2_pseudo_expectation {ℓ r : Nat} {δ : Q}
    (hRef : SoSDeriv (hypercubeConstraints ℓ r δ) 2 (.const (-1)))
    (μ : PseudoExpectation ℓ 2 (hypercubeConstraints ℓ r δ)) : False := by
  have hneg1 : (0 : Q) ≤ (-1 : Q) := by
    have := sosDeriv_pseudo_nonneg μ hRef
    rw [μ.norm_const] at this; exact this
  have h1 : (0 : Q) < (1 : Q) := Q.ofNat_pos (n := 1) (by omega)
  have hlt : (-1 : Q) < (0 : Q) := by
    have := Q.add_lt_add_right h1 (-1 : Q)
    have eL : (0 : Q) + (-1 : Q) = (-1 : Q) := by grind
    have eR : (1 : Q) + (-1 : Q) = (0 : Q) := by grind
    rw [eL, eR] at this; exact this
  exact hlt.2 (Q.le_antisymm hlt.1 hneg1)

/-- Soundness of degree-2 SoS proofs for actual solutions (evaluating at a, b). -/
theorem sosDeriv_eval_nonneg {ℓ d : Nat} {E : PolyExpr ℓ → Prop}
    {a b : Cube ℓ → Q} (hE : ∀ p, E p → (0 : Q) ≤ p.eval a b)
    {p : PolyExpr ℓ} (h : SoSDeriv E d p) : (0 : Q) ≤ p.eval a b := by
  induction h with
  | axiom_in hp _ => exact hE _ hp
  | const_nn hc => exact hc
  | add _ _ ih1 ih2 =>
    have := Q.add_le_add ih1 ih2; rw [Q.add_zero] at this; exact this
  | mul _ _ _ ih1 ih2 => exact Q.mul_nonneg ih1 ih2
  | sq _ => exact Q.sq_nonneg _
  | poly_eq _ heq _ ih => rw [← heq a b]; exact ih

/-- Classical combinatorial corollary: for any subsets A, B ⊆ {0, 1}^ℓ of sizes
    |A|, |B| ≥ δ · 2^ℓ, there exist x ∈ A, y ∈ B with Hamming distance ≤ r. -/
theorem hypercube_isoperimetry_of_sos {ℓ r : Nat} {δ : Q}
    (hRef : SoSDeriv (hypercubeConstraints ℓ r δ) 2 (.const (-1)))
    (A B : Cube ℓ → Bool)
    (hA : δ * Q.ofNat (2 ^ ℓ) ≤ sumCube (fun x => if A x then (1 : Q) else 0))
    (hB : δ * Q.ofNat (2 ^ ℓ) ≤ sumCube (fun x => if B x then (1 : Q) else 0)) :
    ∃ x y : Cube ℓ, A x = true ∧ B y = true ∧ hammingDist x y ≤ r := by
  refine Classical.byContradiction fun hno => ?_
  let a : Cube ℓ → Q := fun x => if A x then 1 else 0
  let b : Cube ℓ → Q := fun x => if B x then 1 else 0
  have hE : ∀ p, hypercubeConstraints ℓ r δ p → (0 : Q) ≤ p.eval a b := by
    intro p hp
    cases hp with
    | boolA_p x =>
      simp only [boolA_pos, PolyExpr.sub_eval, PolyExpr.eval, a]
      cases A x <;> simp <;> (have : (1 : Q) * 1 - 1 = 0 := by grind; try rw [this];
                              have : (0 : Q) * 0 - 0 = 0 := by grind; try rw [this];
                              exact Q.le_refl 0)
    | boolA_n x =>
      simp only [PolyExpr.neg_eval, boolA_pos, PolyExpr.sub_eval, PolyExpr.eval, a]
      cases A x <;> simp <;> (have : -((1 : Q) * 1 - 1) = 0 := by grind; try rw [this];
                              have : -((0 : Q) * 0 - 0) = 0 := by grind; try rw [this];
                              exact Q.le_refl 0)
    | boolB_p x =>
      simp only [boolB_pos, PolyExpr.sub_eval, PolyExpr.eval, b]
      cases B x <;> simp <;> (have : (1 : Q) * 1 - 1 = 0 := by grind; try rw [this];
                              have : (0 : Q) * 0 - 0 = 0 := by grind; try rw [this];
                              exact Q.le_refl 0)
    | boolB_n x =>
      simp only [PolyExpr.neg_eval, boolB_pos, PolyExpr.sub_eval, PolyExpr.eval, b]
      cases B x <;> simp <;> (have : -((1 : Q) * 1 - 1) = 0 := by grind; try rw [this];
                              have : -((0 : Q) * 0 - 0) = 0 := by grind; try rw [this];
                              exact Q.le_refl 0)
    | edge_p x y hdist =>
      simp only [edge_pos, PolyExpr.eval, a, b]
      cases hAx : A x <;> cases hBy : B y
      · simp [Q.zero_mul]; exact Q.le_refl 0
      · simp [Q.zero_mul]; exact Q.le_refl 0
      · simp [Q.mul_zero]; exact Q.le_refl 0
      · exact absurd ⟨x, y, hAx, hBy, hdist⟩ hno
    | edge_n x y hdist =>
      simp only [PolyExpr.neg_eval, edge_pos, PolyExpr.eval, a, b]
      cases hAx : A x <;> cases hBy : B y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 : -((0 : Q) * 0) = 0 := by grind
        rw [h0]; exact Q.le_refl 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 : -((0 : Q) * 1) = 0 := by grind
        rw [h0]; exact Q.le_refl 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h0 : -((1 : Q) * 0) = 0 := by grind
        rw [h0]; exact Q.le_refl 0
      · exact absurd ⟨x, y, hAx, hBy, hdist⟩ hno
    | sizeA_ge =>
      rw [sizeA_eval, hat_zero]
      apply Q.sub_nonneg.mpr
      have hmul := Q.mul_le_mul_of_nonneg_right hA (Q.le_of_lt (Q.inv_pos (Q.ofNat_pos (pow2_pos ℓ))))
      rw [Q.mul_assoc, Q.mul_inv_cancel (Q.ofNat_ne_zero (pow2_pos ℓ)), Q.mul_one] at hmul
      exact hmul
    | sizeB_ge =>
      rw [sizeB_eval, hat_zero]
      apply Q.sub_nonneg.mpr
      have hmul := Q.mul_le_mul_of_nonneg_right hB (Q.le_of_lt (Q.inv_pos (Q.ofNat_pos (pow2_pos ℓ))))
      rw [Q.mul_assoc, Q.mul_inv_cancel (Q.ofNat_ne_zero (pow2_pos ℓ)), Q.mul_one] at hmul
      exact hmul
  have hneg1 : (0 : Q) ≤ (-1 : Q) := sosDeriv_eval_nonneg hE hRef
  have h1 : (0 : Q) < (1 : Q) := Q.ofNat_pos (n := 1) (by omega)
  have hlt : (-1 : Q) < (0 : Q) := by
    have := Q.add_lt_add_right h1 (-1 : Q)
    have eL : (0 : Q) + (-1 : Q) = (-1 : Q) := by grind
    have eR : (1 : Q) + (-1 : Q) = (0 : Q) := by grind
    rw [eL, eR] at this; exact this
  exact hlt.2 (Q.le_antisymm hlt.1 hneg1)

end HypercubeSoS

#print axioms HypercubeSoS.problem11_q2_sos_refutation
#print axioms HypercubeSoS.problem11_q2_sqrt_ell
#print axioms HypercubeSoS.problem11_q2_literal_sqrt_n
#print axioms HypercubeSoS.no_degree2_pseudo_expectation
#print axioms HypercubeSoS.hypercube_isoperimetry_of_sos

