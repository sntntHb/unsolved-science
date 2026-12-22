/-
  Simons Workshop Open Problem 2.16 (arXiv:2602.05394):
  Finite-Precision Separation Between Conjugate Gradient (Hestenes-Stiefel)
  and the Lanczos Algorithm on Symmetric Positive Definite Linear Systems.

  Pure Lean 4 (v4.36.0), Init-only (zero external imports), zero custom axioms.
-/

namespace CGvsLanczos

/-! ### Part 1: Exact Rational Field `Q` (Init-only) -/

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

private theorem int_le_of_mul_le_mul_right {x y k : Int} (hk : 0 < k) (h : x * k ≤ y * k) :
    x ≤ y := by
  cases Int.le_total x y with
  | inl hxy => exact hxy
  | inr hyx =>
    cases Int.lt_or_eq_of_le hyx with
    | inl hlt =>
      have : y * k < x * k := Int.mul_lt_mul_of_pos_right hlt hk
      omega
    | inr heq => omega

private theorem int_pos_of_mul_pos_right {x k : Int} (hk : 0 < k) (h : 0 < x * k) : 0 < x := by
  by_cases hx : 0 < x
  · exact hx
  · have hle : x ≤ 0 := by omega
    have : x * k ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    omega

private theorem int_neg_of_mul_neg_right {x k : Int} (hk : 0 < k) (h : x * k < 0) : x < 0 := by
  by_cases hx : x < 0
  · exact hx
  · have hge : 0 ≤ x := by omega
    have : 0 ≤ x * k := Int.mul_nonneg hge (by omega)
    omega

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEquiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qEquiv_refl (a : QRaw) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QRaw} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QRaw} (h1 : qEquiv a b) (h2 : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have hbp := b.den_pos
  have hb : (b.den : Int) ≠ 0 := by omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance qSetoid : Setoid QRaw where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

def Q : Type := Quotient qSetoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  Quotient.mk qSetoid ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance : OfNat Q n where ofNat := Q.ofNat n

theorem Q.mk_eq {n1 n2 : Int} {d1 d2 : Nat} {h1 : 0 < d1} {h2 : 0 < d2} :
    Q.mk n1 d1 h1 = Q.mk n2 d2 h2 ↔ n1 * (d2 : Int) = n2 * (d1 : Int) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def qAddRaw (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNegRaw (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def qMulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qInvRaw (a : QRaw) : QRaw :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    ⟨0, 1, by omega⟩

theorem qAddRaw_resp {a1 a2 b1 b2 : QRaw} (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (qAddRaw a1 b1) (qAddRaw a2 b2) := by
  unfold qEquiv qAddRaw at *
  simp only [Int.natCast_mul]
  grind

theorem qNegRaw_resp {a1 a2 : QRaw} (ha : qEquiv a1 a2) :
    qEquiv (qNegRaw a1) (qNegRaw a2) := by
  unfold qEquiv qNegRaw at *
  grind

theorem qMulRaw_resp {a1 a2 b1 b2 : QRaw} (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (qMulRaw a1 b1) (qMulRaw a2 b2) := by
  unfold qEquiv qMulRaw at *
  simp only [Int.natCast_mul]
  grind

theorem qInvRaw_resp {a1 a2 : QRaw} (ha : qEquiv a1 a2) :
    qEquiv (qInvRaw a1) (qInvRaw a2) := by
  unfold qEquiv qInvRaw at *
  have hd1 : (0 : Int) < (a1.den : Int) := int_ofNat_pos a1.den_pos
  have hd2 : (0 : Int) < (a2.den : Int) := int_ofNat_pos a2.den_pos
  by_cases h1 : a1.num > 0
  · have h2 : a2.num > 0 := int_pos_of_mul_pos_right hd1 (by rw [← ha]; exact Int.mul_pos h1 hd2)
    simp only [h1, h2, dite_true]
    have ht1 : ((a1.num.toNat : Nat) : Int) = a1.num := by omega
    have ht2 : ((a2.num.toNat : Nat) : Int) = a2.num := by omega
    grind
  · by_cases h1n : a1.num < 0
    · have h2n : a2.num < 0 := int_neg_of_mul_neg_right hd1 (by rw [← ha]; exact Int.mul_neg_of_neg_of_pos h1n hd2)
      have h2p : ¬ (a2.num > 0) := by omega
      simp only [h1, h1n, h2p, h2n, dite_false, dite_true]
      have ht1 : (((-a1.num).toNat : Nat) : Int) = -a1.num := by omega
      have ht2 : (((-a2.num).toNat : Nat) : Int) = -a2.num := by omega
      grind
    · have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · omega
      have h2p : ¬ (a2.num > 0) := by omega
      have h2n : ¬ (a2.num < 0) := by omega
      simp only [h1, h1n, h2p, h2n, dite_false]

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qAddRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (qAddRaw_resp ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qNegRaw a))
    (fun _ _ ha => Quotient.sound (qNegRaw_resp ha))

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qMulRaw a b))
    (fun _ _ _ _ ha hb => Quotient.sound (qMulRaw_resp ha hb))

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qInvRaw a))
    (fun _ _ ha => Quotient.sound (qInvRaw_resp ha))

def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)
def Q.div (a b : Q) : Q := Q.mul a (Q.inv b)

instance : Add Q where add := Q.add
instance : Neg Q where neg := Q.neg
instance : Sub Q where sub := Q.sub
instance : Mul Q where mul := Q.mul
instance : Div Q where div := Q.div

def qLeRaw (a b : QRaw) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem qLeRaw_resp {a1 a2 b1 b2 : QRaw} (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qLeRaw a1 b1 = qLeRaw a2 b2 := by
  apply propext
  unfold qLeRaw qEquiv at *
  have hd1 : (0 : Int) < (a1.den : Int) := int_ofNat_pos a1.den_pos
  have hd2 : (0 : Int) < (a2.den : Int) := int_ofNat_pos a2.den_pos
  have hb1 : (0 : Int) < (b1.den : Int) := int_ofNat_pos b1.den_pos
  have hb2 : (0 : Int) < (b2.den : Int) := int_ofNat_pos b2.den_pos
  have hp12 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos hd2 hb2
  have hp11 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos hd1 hb1
  have hL : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by grind
  have hR : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by grind
  constructor
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ (a2.den : Int) * (b2.den : Int))
    apply int_le_of_mul_le_mul_right hp11
    omega
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ (a1.den : Int) * (b1.den : Int))
    apply int_le_of_mul_le_mul_right hp12
    omega

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ qLeRaw (fun _ _ _ _ ha hb => qLeRaw_resp ha hb)

def Q.lt (a b : Q) : Prop := Q.le a b ∧ a ≠ b

instance : LE Q where le := Q.le
instance : LT Q where lt := Q.lt

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      change a.num * ↑b.den ≤ b.num * ↑a.den ∨ b.num * ↑a.den ≤ a.num * ↑b.den
      omega

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      change a.num * ↑b.den = b.num * ↑a.den
      change a.num * ↑b.den ≤ b.num * ↑a.den at h1
      change b.num * ↑a.den ≤ a.num * ↑b.den at h2
      omega

theorem Q.le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with
  | _ a => exact Int.le_refl _

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        change a.num * ↑c.den ≤ c.num * ↑a.den
        change a.num * ↑b.den ≤ b.num * ↑a.den at h1
        change b.num * ↑c.den ≤ c.num * ↑b.den at h2
        have hb := int_ofNat_pos b.den_pos
        have hc := int_ofNat_pos c.den_pos
        have ha := int_ofNat_pos a.den_pos
        have h1' := Int.mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ (c.den : Int))
        have h2' := Int.mul_le_mul_of_nonneg_right h2 (by omega : 0 ≤ (a.den : Int))
        have e1 : a.num * ↑c.den * ↑b.den = a.num * ↑b.den * ↑c.den := by grind
        have e2 : b.num * ↑a.den * ↑c.den = b.num * ↑c.den * ↑a.den := by grind
        have e3 : c.num * ↑b.den * ↑a.den = c.num * ↑a.den * ↑b.den := by grind
        apply int_le_of_mul_le_mul_right hb
        omega

/-! ### Part 2: Field & Order Axioms for `Q`, Powers of 2, and `Q.abs` -/

theorem Q.add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; simp only [Int.natCast_mul]; grind

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; simp only [Int.natCast_mul]; grind

theorem Q.zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; change (0 * ↑a.den + a.num * 1) * ↑a.den = a.num * ↑(1 * a.den); simp only [Int.natCast_mul]; grind

theorem Q.add_zero (a : Q) : a + (0 : Q) = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_cancel (a : Q) : a + (-a) = (0 : Q) := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw; change (a.num * ↑a.den + -a.num * ↑a.den) * 1 = 0 * ↑(a.den * a.den); grind

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem Q.sub_self (a : Q) : a - a = (0 : Q) := Q.add_neg_cancel a

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qNegRaw; grind

theorem Q.neg_zero : -(0 : Q) = (0 : Q) := by
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qNegRaw; decide

theorem Q.neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw; simp only [Int.natCast_mul]; grind

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; simp only [Int.natCast_mul]; grind

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; simp only [Int.natCast_mul]; grind

theorem Q.mul_left_comm (a b c : Q) : a * (b * c) = b * (a * c) := by
  rw [← Q.mul_assoc, Q.mul_comm a b, Q.mul_assoc]

theorem Q.one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; change (1 * a.num) * ↑a.den = a.num * ↑(1 * a.den); simp only [Int.natCast_mul]; grind

theorem Q.mul_one (a : Q) : a * (1 : Q) = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.zero_mul (a : Q) : (0 : Q) * a = (0 : Q) := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; change (0 * a.num) * 1 = 0 * ↑(1 * a.den); grind

theorem Q.mul_zero (a : Q) : a * (0 : Q) = (0 : Q) := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qMulRaw; simp only [Int.natCast_mul]; grind

theorem Q.right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw qNegRaw; grind

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg, ← Q.sub_eq_add_neg]

theorem Q.sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul, ← Q.sub_eq_add_neg]

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  induction a using Quotient.ind with | _ a =>
  have hne : a.num ≠ 0 := by
    intro hz
    apply ha
    apply Quotient.sound
    change a.num * 1 = 0 * ↑a.den
    omega
  apply Quotient.sound
  show qEquiv _ _
  unfold qEquiv qMulRaw qInvRaw
  by_cases hp : a.num > 0
  · simp only [hp, dite_true, Int.natCast_mul]
    have ht : ((a.num.toNat : Nat) : Int) = a.num := by omega
    grind
  · have hn : a.num < 0 := by omega
    simp only [hp, hn, dite_false, dite_true, Int.natCast_mul]
    have ht : (((-a.num).toNat : Nat) : Int) = -a.num := by omega
    grind

theorem Q.inv_mul_cancel {a : Q} (ha : a ≠ 0) : Q.inv a * a = 1 := by
  rw [Q.mul_comm, Q.mul_inv_cancel ha]

theorem Q.div_eq_mul_inv (a b : Q) : a / b = a * Q.inv b := rfl

theorem Q.div_self {a : Q} (ha : a ≠ 0) : a / a = 1 := Q.mul_inv_cancel ha

theorem Q.mul_div_cancel {a b : Q} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Q.div_eq_mul_inv, Q.mul_assoc, Q.mul_inv_cancel hb, Q.mul_one]

theorem Q.div_mul_cancel {a b : Q} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Q.div_eq_mul_inv, Q.mul_assoc, Q.inv_mul_cancel hb, Q.mul_one]

theorem Q.mul_eq_zero {a b : Q} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have := congrArg (fun z => Q.inv a * z) h
      simp only [Q.mul_zero] at this
      rw [← Q.mul_assoc, Q.inv_mul_cancel ha, Q.one_mul] at this
      exact this
  · rintro (rfl | rfl)
    · exact Q.zero_mul _
    · exact Q.mul_zero _

theorem Q.lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := by
  constructor
  · rintro ⟨hle, hne⟩
    exact ⟨hle, fun hba => hne (Q.le_antisymm hle hba)⟩
  · rintro ⟨hle, hnle⟩
    exact ⟨hle, fun heq => hnle (heq ▸ Q.le_refl a)⟩

theorem Q.not_le {a b : Q} : ¬ (a ≤ b) ↔ b < a := by
  rw [Q.lt_iff_le_not_le]
  constructor
  · intro h
    cases Q.le_total a b with
    | inl hab => exact False.elim (h hab)
    | inr hba => exact ⟨hba, h⟩
  · exact fun h => h.2

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Q.lt_iff_le_not_le] at *
  exact ⟨Q.le_trans h1.1 h2, fun hca => h1.2 (Q.le_trans h2 hca)⟩

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Q.lt_iff_le_not_le] at *
  exact ⟨Q.le_trans h1 h2.1, fun hca => h2.2 (Q.le_trans hca h1)⟩

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  Q.lt_of_lt_of_le h1 h2.1

theorem Q.add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change (c.num * ↑a.den + a.num * ↑c.den) * ↑(c.den * b.den) ≤
    (c.num * ↑b.den + b.num * ↑c.den) * ↑(c.den * a.den)
  change a.num * ↑b.den ≤ b.num * ↑a.den at h
  simp only [Int.natCast_mul]
  have hc := int_ofNat_pos c.den_pos
  have hcc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg (by omega) (by omega)
  have h1 := Int.mul_le_mul_of_nonneg_right h hcc
  have eL : (c.num * ↑a.den + a.num * ↑c.den) * (↑c.den * ↑b.den) =
      c.num * ↑c.den * ↑a.den * ↑b.den + a.num * ↑b.den * (↑c.den * ↑c.den) := by grind
  have eR : (c.num * ↑b.den + b.num * ↑c.den) * (↑c.den * ↑a.den) =
      c.num * ↑c.den * ↑a.den * ↑b.den + b.num * ↑a.den * (↑c.den * ↑c.den) := by grind
  omega

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [Q.add_comm a c, Q.add_comm b c]; exact Q.add_le_add_left h c

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Q.le_trans (Q.add_le_add_right h1 c) (Q.add_le_add_left h2 b)

theorem Q.add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  refine ⟨Q.add_le_add_left h.1 c, fun heq => h.2 ?_⟩
  have := congrArg (fun z => (-c) + z) heq
  rw [← Q.add_assoc, ← Q.add_assoc, Q.add_comm (-c) c, Q.add_neg_cancel, Q.zero_add, Q.zero_add] at this
  exact this

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [Q.add_comm a c, Q.add_comm b c]; exact Q.add_lt_add_left h c

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Q.add_le_add_left h (-a + -b)
  have e1 : (-a + -b) + a = -b := by
    rw [Q.add_comm (-a) (-b), Q.add_assoc, Q.add_comm (-a) a, Q.add_neg_cancel, Q.add_zero]
  have e2 : (-a + -b) + b = -a := by
    rw [Q.add_assoc, Q.add_comm (-b) b, Q.add_neg_cancel, Q.add_zero]
  rw [e1, e2] at h1
  exact h1

theorem Q.neg_lt_neg {a b : Q} (h : a < b) : -b < -a :=
  ⟨Q.neg_le_neg h.1, fun heq => h.2 (by rw [← Q.neg_neg a, ← Q.neg_neg b, heq])⟩

theorem Q.sub_nonneg {a b : Q} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := Q.add_le_add_right h b
    rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b) b, Q.add_neg_cancel, Q.add_zero] at h1
    exact h1
  · intro h
    have h1 := Q.add_le_add_right h (-b)
    rw [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at h1
    exact h1

theorem Q.sub_pos {a b : Q} : 0 < a - b ↔ b < a := by
  rw [Q.lt_iff_le_not_le, Q.lt_iff_le_not_le, Q.sub_nonneg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hab => h2 ?_⟩
    have := Q.add_le_add_right hab (-b)
    rw [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h0 => h2 ?_⟩
    have := Q.add_le_add_right h0 b
    rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b) b, Q.add_neg_cancel, Q.add_zero] at this
    exact this

theorem Q.mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change 0 * ↑(a.den * b.den) ≤ (a.num * b.num) * 1
  change 0 * ↑a.den ≤ a.num * 1 at ha
  change 0 * ↑b.den ≤ b.num * 1 at hb
  have ha' : 0 ≤ a.num := by omega
  have hb' : 0 ≤ b.num := by omega
  have := Int.mul_nonneg ha' hb'
  omega

theorem Q.mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨Q.mul_nonneg ha.1 hb.1, fun heq => ?_⟩
  rcases Q.mul_eq_zero.mp heq.symm with rfl | rfl
  · exact ha.2 rfl
  · exact hb.2 rfl

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← Q.sub_nonneg, ← Q.mul_sub]
  exact Q.mul_nonneg hc (Q.sub_nonneg.mpr h)

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_le_mul_of_nonneg_left h hc

theorem Q.mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [← Q.sub_pos, ← Q.mul_sub]
  exact Q.mul_pos hc (Q.sub_pos.mpr h)

theorem Q.mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_lt_mul_of_pos_left h hc

theorem Q.inv_pos {a : Q} (ha : 0 < a) : 0 < Q.inv a := by
  cases Q.le_total (Q.inv a) 0 with
  | inl hle =>
    have hmul := Q.mul_le_mul_of_nonneg_left hle ha.1
    rw [Q.mul_zero, Q.mul_inv_cancel ha.2.symm] at hmul
    exfalso
    change (1 : Int) * 1 ≤ 0 * 1 at hmul
    omega
  | inr hge =>
    refine ⟨hge, fun hz => ?_⟩
    have h1 := Q.mul_inv_cancel ha.2.symm
    rw [← hz, Q.mul_zero] at h1
    have h01 : (0 : Q) = 1 := h1
    have := Quotient.exact h01
    change (0 : Int) * 1 = 1 * 1 at this
    omega

theorem Q.div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Q.mul_pos ha (Q.inv_pos hb)

theorem Q.ofNat_add (m n : Nat) : Q.ofNat (m + n) = Q.ofNat m + Q.ofNat n := by
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; change ((m + n : Nat) : Int) * 1 = (↑m * 1 + ↑n * 1) * 1; omega

theorem Q.ofNat_mul (m n : Nat) : Q.ofNat (m * n) = Q.ofNat m * Q.ofNat n := by
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; change ((m * n : Nat) : Int) * 1 = (↑m * ↑n) * 1; rw [Int.natCast_mul]

theorem Q.ofNat_le {m n : Nat} : Q.ofNat m ≤ Q.ofNat n ↔ m ≤ n := by
  change (m : Int) * 1 ≤ (n : Int) * 1 ↔ m ≤ n; omega

theorem Q.ofNat_lt {m n : Nat} : Q.ofNat m < Q.ofNat n ↔ m < n := by
  rw [Q.lt_iff_le_not_le, Q.ofNat_le, Q.ofNat_le]; omega

theorem Q.ofNat_eq {m n : Nat} : Q.ofNat m = Q.ofNat n ↔ m = n := by
  constructor
  · intro h; exact Nat.le_antisymm (Q.ofNat_le.mp (h ▸ Q.le_refl _)) (Q.ofNat_le.mp (h ▸ Q.le_refl _))
  · intro h; rw [h]

/-! #### Absolute value and integer powers of 2 -/

noncomputable def Q.abs (x : Q) : Q :=
  open Classical in if 0 ≤ x then x else -x

theorem Q.abs_of_nonneg {x : Q} (hx : 0 ≤ x) : Q.abs x = x := by
  unfold Q.abs; simp [hx]

theorem Q.abs_of_neg {x : Q} (hx : x < 0) : Q.abs x = -x := by
  unfold Q.abs
  have hn : ¬ (0 ≤ x) := Q.not_le.mpr hx
  simp [hn]

theorem Q.abs_nonneg (x : Q) : 0 ≤ Q.abs x := by
  by_cases hx : 0 ≤ x
  · rw [Q.abs_of_nonneg hx]; exact hx
  · rw [Q.abs_of_neg (Q.not_le.mp hx)]
    have hlt := Q.neg_lt_neg (Q.not_le.mp hx)
    rw [Q.neg_zero] at hlt
    exact hlt.1

theorem Q.abs_neg (x : Q) : Q.abs (-x) = Q.abs x := by
  by_cases hx : 0 ≤ x
  · by_cases hz : x = 0
    · rw [hz, Q.neg_zero]
    · have hpos : 0 < x := ⟨hx, fun h => hz h.symm⟩
      have hneg : -x < 0 := by have := Q.neg_lt_neg hpos; rw [Q.neg_zero] at this; exact this
      rw [Q.abs_of_nonneg hx, Q.abs_of_neg hneg, Q.neg_neg]
  · have hneg : x < 0 := Q.not_le.mp hx
    have hpos : 0 ≤ -x := by have := Q.neg_lt_neg hneg; rw [Q.neg_zero] at this; exact this.1
    rw [Q.abs_of_neg hneg, Q.abs_of_nonneg hpos]

theorem Q.abs_le {x y : Q} : Q.abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  by_cases hx : 0 ≤ x
  · rw [Q.abs_of_nonneg hx]
    constructor
    · intro h
      refine ⟨Q.le_trans ?_ hx, h⟩
      have := Q.neg_le_neg (Q.le_trans hx h)
      rw [Q.neg_zero] at this; exact this
    · exact fun h => h.2
  · have hneg : x < 0 := Q.not_le.mp hx
    rw [Q.abs_of_neg hneg]
    constructor
    · intro h
      have h1 := Q.neg_le_neg h
      rw [Q.neg_neg] at h1
      refine ⟨h1, Q.le_trans hneg.1 (Q.le_trans ?_ h)⟩
      have := Q.neg_lt_neg hneg; rw [Q.neg_zero] at this; exact this.1
    · intro h
      have := Q.neg_le_neg h.1; rw [Q.neg_neg] at this; exact this

theorem Q.abs_lt {x y : Q} : Q.abs x < y ↔ -y < x ∧ x < y := by
  by_cases hx : 0 ≤ x
  · rw [Q.abs_of_nonneg hx]
    constructor
    · intro h
      refine ⟨Q.lt_of_lt_of_le ?_ hx, h⟩
      have := Q.neg_lt_neg (Q.lt_of_le_of_lt hx h)
      rw [Q.neg_zero] at this; exact this
    · exact fun h => h.2
  · have hneg : x < 0 := Q.not_le.mp hx
    rw [Q.abs_of_neg hneg]
    constructor
    · intro h
      have h1 := Q.neg_lt_neg h
      rw [Q.neg_neg] at h1
      refine ⟨h1, Q.lt_trans hneg (Q.lt_of_le_of_lt ?_ h)⟩
      have := Q.neg_lt_neg hneg; rw [Q.neg_zero] at this; exact this.1
    · intro h
      have := Q.neg_lt_neg h.1; rw [Q.neg_neg] at this; exact this

theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  rw [← Q.abs_neg]
  congr 1
  rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm, ← Q.sub_eq_add_neg]

def pow2Nat (n : Nat) : Q := Q.ofNat (2 ^ n)

def pow2 (e : Int) : Q :=
  if e ≥ 0 then pow2Nat e.toNat else Q.inv (pow2Nat (-e).toNat)

theorem pow2Nat_pos (n : Nat) : (0 : Q) < pow2Nat n := by
  unfold pow2Nat
  have h : 0 < 2 ^ n := Nat.two_pow_pos n
  exact Q.ofNat_lt.mpr h

theorem pow2Nat_ne_zero (n : Nat) : pow2Nat n ≠ 0 := (pow2Nat_pos n).2.symm

theorem pow2Nat_add (m n : Nat) : pow2Nat (m + n) = pow2Nat m * pow2Nat n := by
  unfold pow2Nat
  rw [Nat.pow_add, Q.ofNat_mul]

theorem pow2_pos (e : Int) : (0 : Q) < pow2 e := by
  unfold pow2
  by_cases h : e ≥ 0
  · simp only [h, ite_true]; exact pow2Nat_pos _
  · simp only [h, ite_false]; exact Q.inv_pos (pow2Nat_pos _)

theorem pow2_ne_zero (e : Int) : pow2 e ≠ 0 := (pow2_pos e).2.symm

theorem pow2_zero : pow2 0 = 1 := by
  unfold pow2 pow2Nat; rfl

theorem pow2_ofNat (n : Nat) : pow2 (n : Int) = pow2Nat n := by
  unfold pow2; simp

theorem pow2_neg (e : Int) : pow2 (-e) = Q.inv (pow2 e) := by
  unfold pow2
  by_cases h0 : e = 0
  · subst h0; simp [pow2Nat]
    apply Quotient.sound; show qEquiv _ _; unfold qEquiv qInvRaw; decide
  · by_cases hp : e ≥ 0
    · have hn : ¬ (-e ≥ 0) := by omega
      simp only [hp, hn, ite_true, ite_false, Int.neg_neg]
    · have hn : -e ≥ 0 := by omega
      simp only [hp, hn, ite_true, ite_false]
      have hne := pow2Nat_ne_zero (-e).toNat
      have h1 : Q.inv (Q.inv (pow2Nat (-e).toNat)) * Q.inv (pow2Nat (-e).toNat) = 1 :=
        Q.inv_mul_cancel (Q.inv_pos (pow2Nat_pos _)).2.symm
      have h2 := congrArg (fun z => z * pow2Nat (-e).toNat) h1
      rw [Q.one_mul, Q.mul_assoc, Q.inv_mul_cancel hne, Q.mul_one] at h2
      exact h2.symm

theorem pow2_add (a b : Int) : pow2 (a + b) = pow2 a * pow2 b := by
  have helper : ∀ m n : Nat, pow2 ((m : Int) - (n : Int)) = pow2Nat m * Q.inv (pow2Nat n) := by
    intro m n
    by_cases h : n ≤ m
    · have heq : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [heq, pow2_ofNat]
      have hm : m = (m - n) + n := by omega
      have hmul : pow2Nat (m - n) * pow2Nat n = pow2Nat m := by rw [← pow2Nat_add, ← hm]
      have h2 := congrArg (fun z => z * Q.inv (pow2Nat n)) hmul
      rw [Q.mul_assoc, Q.mul_inv_cancel (pow2Nat_ne_zero n), Q.mul_one] at h2
      exact h2
    · have hlt : m < n := by omega
      have heq : (m : Int) - (n : Int) = -(((n - m : Nat) : Int)) := by omega
      rw [heq, pow2_neg, pow2_ofNat]
      have hn : n = m + (n - m) := by omega
      have hmul : pow2Nat m * pow2Nat (n - m) = pow2Nat n := by rw [← pow2Nat_add, ← hn]
      have h2 := congrArg (fun z => z * Q.inv (pow2Nat n) * Q.inv (pow2Nat (n - m))) hmul
      have hne1 := pow2Nat_ne_zero n
      have hne2 := pow2Nat_ne_zero (n - m)
      calc Q.inv (pow2Nat (n - m))
          = (pow2Nat n * Q.inv (pow2Nat n)) * Q.inv (pow2Nat (n - m)) := by rw [Q.mul_inv_cancel hne1, Q.one_mul]
        _ = (pow2Nat m * pow2Nat (n - m)) * Q.inv (pow2Nat n) * Q.inv (pow2Nat (n - m)) := by rw [hmul]
        _ = pow2Nat m * Q.inv (pow2Nat n) * (pow2Nat (n - m) * Q.inv (pow2Nat (n - m))) := by
            rw [Q.mul_assoc (pow2Nat m), Q.mul_comm (pow2Nat (n - m)) (Q.inv (pow2Nat n)),
                ← Q.mul_assoc (pow2Nat m), Q.mul_assoc (pow2Nat m * Q.inv (pow2Nat n))]
        _ = pow2Nat m * Q.inv (pow2Nat n) := by rw [Q.mul_inv_cancel hne2, Q.mul_one]
  -- Write a = a1 - a2, b = b1 - b2
  have decomp : ∀ z : Int, ∃ u v : Nat, z = (u : Int) - (v : Int) := fun z => by
    by_cases hz : z ≥ 0
    · exact ⟨z.toNat, 0, by omega⟩
    · exact ⟨0, (-z).toNat, by omega⟩
  rcases decomp a with ⟨a1, a2, rfl⟩
  rcases decomp b with ⟨b1, b2, rfl⟩
  have hsum : ((a1 : Int) - (a2 : Int)) + ((b1 : Int) - (b2 : Int)) = ((a1 + b1 : Nat) : Int) - ((a2 + b2 : Nat) : Int) := by omega
  rw [hsum, helper (a1 + b1) (a2 + b2), helper a1 a2, helper b1 b2, pow2Nat_add, pow2Nat_add]
  have hinv_mul : Q.inv (pow2Nat a2 * pow2Nat b2) = Q.inv (pow2Nat a2) * Q.inv (pow2Nat b2) := by
    have hne : pow2Nat a2 * pow2Nat b2 ≠ 0 := (Q.mul_pos (pow2Nat_pos a2) (pow2Nat_pos b2)).2.symm
    have h1 : (pow2Nat a2 * pow2Nat b2) * (Q.inv (pow2Nat a2) * Q.inv (pow2Nat b2)) = 1 := by
      calc (pow2Nat a2 * pow2Nat b2) * (Q.inv (pow2Nat a2) * Q.inv (pow2Nat b2))
          = (pow2Nat a2 * Q.inv (pow2Nat a2)) * (pow2Nat b2 * Q.inv (pow2Nat b2)) := by
              rw [Q.mul_assoc, Q.mul_left_comm (pow2Nat b2), ← Q.mul_assoc]
        _ = 1 * 1 := by rw [Q.mul_inv_cancel (pow2Nat_ne_zero a2), Q.mul_inv_cancel (pow2Nat_ne_zero b2)]
        _ = 1 := Q.one_mul 1
    have h2 := congrArg (fun z => Q.inv (pow2Nat a2 * pow2Nat b2) * z) h1
    rw [Q.mul_one, ← Q.mul_assoc, Q.inv_mul_cancel hne, Q.one_mul] at h2
    exact h2.symm
  rw [hinv_mul]
  rw [Q.mul_assoc, Q.mul_left_comm (pow2Nat b1), ← Q.mul_assoc]

theorem pow2_sub (a b : Int) : pow2 (a - b) = pow2 a * Q.inv (pow2 b) := by
  have h : a - b = a + (-b) := by omega
  rw [h, pow2_add, pow2_neg]

theorem pow2_lt_pow2 {a b : Int} (h : a < b) : pow2 a < pow2 b := by
  have hd : b = a + (((b - a).toNat : Nat) : Int) := by omega
  have hpos : 0 < (b - a).toNat := by omega
  have hgt : (1 : Q) < pow2Nat (b - a).toNat := by
    change Q.ofNat 1 < Q.ofNat (2 ^ (b - a).toNat)
    rw [Q.ofNat_lt]
    have : 2 ^ 1 ≤ 2 ^ (b - a).toNat := Nat.pow_le_pow_right (by omega) hpos
    omega
  rw [hd, pow2_add, pow2_ofNat]
  have := Q.mul_lt_mul_of_pos_left hgt (pow2_pos a)
  rw [Q.mul_one] at this
  exact this

theorem pow2_le_pow2 {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  by_cases heq : a = b
  · rw [heq]; exact Q.le_refl _
  · exact (pow2_lt_pow2 (by omega)).1

theorem pow2_succ (e : Int) : pow2 (e + 1) = 2 * pow2 e := by
  rw [pow2_add, Q.mul_comm]
  congr 1

theorem pow2_pred_two (e : Int) : 2 * pow2 (e - 1) = pow2 e := by
  have h : (e - 1) + 1 = e := by omega
  rw [← pow2_succ (e - 1), h]

theorem Q.half_add_half (a : Q) : a + a = 2 * a := by
  have h2 : (2 : Q) = 1 + 1 := by
    apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
  rw [h2, Q.right_distrib, Q.one_mul]

theorem Q.abs_add_le (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q.abs_le]
  have ha := Q.abs_le.mp (Q.le_refl (Q.abs a))
  have hb := Q.abs_le.mp (Q.le_refl (Q.abs b))
  constructor
  · rw [Q.neg_add]; exact Q.add_le_add ha.1 hb.1
  · exact Q.add_le_add ha.2 hb.2

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [Q.abs_of_nonneg ha, Q.abs_of_nonneg hb, Q.abs_of_nonneg (Q.mul_nonneg ha hb)]
    · have hbn : b < 0 := Q.not_le.mp hb
      have hnb : 0 ≤ -b := by have := Q.neg_lt_neg hbn; rw [Q.neg_zero] at this; exact this.1
      rw [Q.abs_of_nonneg ha, Q.abs_of_neg hbn, ← Q.abs_neg (a * b), ← Q.mul_neg,
          Q.abs_of_nonneg (Q.mul_nonneg ha hnb)]
  · have han : a < 0 := Q.not_le.mp ha
    have hna : 0 ≤ -a := by have := Q.neg_lt_neg han; rw [Q.neg_zero] at this; exact this.1
    by_cases hb : 0 ≤ b
    · rw [Q.abs_of_neg han, Q.abs_of_nonneg hb, ← Q.abs_neg (a * b), ← Q.neg_mul,
          Q.abs_of_nonneg (Q.mul_nonneg hna hb)]
    · have hbn : b < 0 := Q.not_le.mp hb
      have hnb : 0 ≤ -b := by have := Q.neg_lt_neg hbn; rw [Q.neg_zero] at this; exact this.1
      have hprod : a * b = (-a) * (-b) := by rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
      rw [Q.abs_of_neg han, Q.abs_of_neg hbn, hprod, Q.abs_of_nonneg (Q.mul_nonneg hna hnb)]

/-! ### Part 3: Exact IEEE-754 Round-to-Nearest-Even (`fl` and `fsqrt`) -/

/-- Exact IEEE-754 round-to-nearest-even relation on positive rationals at precision `p`. -/
def IsRoundedPos (p : Nat) (x y : Q) : Prop :=
  ∃ (e : Int) (m : Nat),
    pow2 e ≤ x ∧ x < pow2 (e + 1) ∧
    y = Q.ofNat m * pow2 (e - ((p : Int) - 1)) ∧
    Q.abs (x - y) ≤ pow2 (e - (p : Int)) ∧
    (Q.abs (x - y) = pow2 (e - (p : Int)) → m % 2 = 0)

/-- Exact IEEE-754 round-to-nearest-even relation on all rationals at precision `p`. -/
def IsRounded (p : Nat) (x y : Q) : Prop :=
  (x = 0 ∧ y = 0) ∨
  (0 < x ∧ IsRoundedPos p x y) ∨
  (x < 0 ∧ IsRoundedPos p (-x) (-y))

private theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have h1 : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    omega

private theorem Q.ofNat_one : Q.ofNat 1 = (1 : Q) := rfl
private theorem Q.ofNat_zero : Q.ofNat 0 = (0 : Q) := rfl
private theorem Q.not_lt {a b : Q} (h : ¬ a < b) : b ≤ a := by
  cases Q.le_total b a with
  | inl hba => exact hba
  | inr hab =>
    by_cases heq : a = b
    · rw [heq]; exact Q.le_refl b
    · exact False.elim (h ⟨hab, heq⟩)

private theorem Q.inv_two_eq : Q.inv 2 = Q.mk 1 2 (by omega) := by
  apply Quotient.sound; show qEquiv _ _; unfold qEquiv qInvRaw; decide

private theorem exists_binade {x : Q} (hx : 0 < x) :
    ∃ e : Int, pow2 e ≤ x ∧ x < pow2 (e + 1) := by
  have hbounds : ∃ (lo hi : Int), lo ≤ hi ∧ pow2 lo ≤ x ∧ x < pow2 hi := by
    induction x using Quotient.ind with | _ a =>
    let qx : Q := Quotient.mk qSetoid a
    have hpos : 0 < a.num := by
      have hle : (0 : Int) * ↑a.den ≤ a.num * 1 := hx.1
      have hne : a.num * 1 ≠ 0 * ↑a.den := fun heq => hx.2 (Quotient.sound heq.symm)
      omega
    have hlo : pow2 (-(a.den : Int)) ≤ qx := by
      rw [pow2_neg, pow2_ofNat]
      have hmul : (1 : Q) ≤ qx * pow2Nat a.den := by
        change (1 : Int) * ↑(a.den * 1) ≤ (a.num * ((2 ^ a.den : Nat) : Int)) * 1
        have h1 : a.den < 2 ^ a.den := nat_lt_two_pow a.den
        have h3 : (1 : Int) * ((2 ^ a.den : Nat) : Int) ≤ a.num * ((2 ^ a.den : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have h2 := Q.mul_le_mul_of_nonneg_right hmul (Q.inv_pos (pow2Nat_pos a.den)).1
      rw [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (pow2Nat_ne_zero a.den), Q.mul_one] at h2
      exact h2
    have hhi : qx < pow2 (a.num.toNat : Int) := by
      rw [pow2_ofNat]
      refine ⟨?_, ?_⟩
      · change a.num * 1 ≤ ((2 ^ a.num.toNat : Nat) : Int) * ↑a.den
        have h1 : a.num.toNat < 2 ^ a.num.toNat := nat_lt_two_pow a.num.toNat
        have h3 : ((2 ^ a.num.toNat : Nat) : Int) * 1 ≤ ((2 ^ a.num.toNat : Nat) : Int) * (a.den : Int) :=
          Int.mul_le_mul_of_nonneg_left (by have := a.den_pos; omega) (by omega)
        omega
      · intro heq
        have hq := Quotient.exact heq
        change a.num * 1 = ((2 ^ a.num.toNat : Nat) : Int) * ↑a.den at hq
        have h1 : a.num.toNat < 2 ^ a.num.toNat := nat_lt_two_pow a.num.toNat
        have h3 : ((2 ^ a.num.toNat : Nat) : Int) * 1 ≤ ((2 ^ a.num.toNat : Nat) : Int) * (a.den : Int) :=
          Int.mul_le_mul_of_nonneg_left (by have := a.den_pos; omega) (by omega)
        omega
    exact ⟨-(a.den : Int), (a.num.toNat : Int), by omega, hlo, hhi⟩
  rcases hbounds with ⟨lo, hi, hle, hlo, hhi⟩
  suffices ∀ (d : Nat) (lo : Int), pow2 lo ≤ x → x < pow2 (lo + d) →
      ∃ e : Int, pow2 e ≤ x ∧ x < pow2 (e + 1) by
    apply this (hi - lo).toNat lo hlo
    have heq : lo + ((hi - lo).toNat : Int) = hi := by omega
    rw [heq]; exact hhi
  intro d
  induction d with
  | zero =>
    intro lo h1 h2
    have heq : lo + (0 : Nat) = lo := by omega
    rw [heq] at h2
    exact False.elim (h2.2 (Q.le_antisymm h2.1 h1))
  | succ k ih =>
    intro lo h1 h2
    cases Q.le_total (pow2 (lo + 1)) x with
    | inl hge =>
      apply ih (lo + 1) hge
      have heq : (lo + 1) + (k : Int) = lo + ((k + 1 : Nat) : Int) := by omega
      rw [heq]; exact h2
    | inr hle' =>
      by_cases heq : x = pow2 (lo + 1)
      · apply ih (lo + 1) (heq ▸ Q.le_refl _)
        have heq2 : (lo + 1) + (k : Int) = lo + ((k + 1 : Nat) : Int) := by omega
        rw [heq2]; exact h2
      · exact ⟨lo, h1, ⟨hle', heq⟩⟩

private theorem binade_unique {x : Q} {e1 e2 : Int}
    (h1 : pow2 e1 ≤ x ∧ x < pow2 (e1 + 1)) (h2 : pow2 e2 ≤ x ∧ x < pow2 (e2 + 1)) :
    e1 = e2 := by
  by_cases hlt : e1 < e2
  · have : x < x := Q.lt_of_lt_of_le h1.2 (Q.le_trans (pow2_le_pow2 (by omega)) h2.1)
    exact False.elim (this.2 rfl)
  · by_cases hgt : e2 < e1
    · have : x < x := Q.lt_of_lt_of_le h2.2 (Q.le_trans (pow2_le_pow2 (by omega)) h1.1)
      exact False.elim (this.2 rfl)
    · omega

private theorem exists_IsRoundedPos (p : Nat) {x : Q} (hx : 0 < x) :
    ∃ y : Q, IsRoundedPos p x y := by
  rcases exists_binade hx with ⟨e, hlo, hhi⟩
  let u := pow2 (e - ((p : Int) - 1))
  let h := pow2 (e - (p : Int))
  have hu_pos : 0 < u := pow2_pos _
  have hh_pos : 0 < h := pow2_pos _
  have hu_eq : 2 * h = u := by
    show 2 * pow2 (e - (p : Int)) = pow2 (e - ((p : Int) - 1))
    rw [← pow2_succ]
    congr 1; omega
  have hz_pos : 0 < x / u := Q.div_pos hx hu_pos
  -- Extract quotient and remainder of z = x / u
  have hqr : ∃ (m : Nat), Q.abs (x / u - Q.ofNat m) ≤ Q.inv 2 ∧
      (Q.abs (x / u - Q.ofNat m) = Q.inv 2 → m % 2 = 0) := by
    have hrec : ∀ z : Q, 0 < z → ∃ (m : Nat), Q.abs (z - Q.ofNat m) ≤ Q.inv 2 ∧
        (Q.abs (z - Q.ofNat m) = Q.inv 2 → m % 2 = 0) := by
      intro z hz
      induction z using Quotient.ind with | _ a =>
      let qa : Q := Quotient.mk qSetoid a
      have hap : 0 < a.num := by
        have hle : (0 : Int) * ↑a.den ≤ a.num * 1 := hz.1
        have hne : a.num * 1 ≠ 0 * ↑a.den := fun heq => hz.2 (Quotient.sound heq.symm)
        omega
      let q := a.num.toNat / a.den
      let r := a.num.toNat % a.den
      have hdiv : a.num.toNat = a.den * q + r := (Nat.div_add_mod a.num.toNat a.den).symm
      have hr_lt : r < a.den := Nat.mod_lt _ a.den_pos
      have hz_sub_q : qa - Q.ofNat q = Q.mk (r : Int) a.den a.den_pos := by
        apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw
        change (a.num * 1 + -↑q * ↑a.den) * ↑a.den = ↑r * ↑(a.den * 1)
        have ha : (a.num.toNat : Int) = a.num := by omega
        have hd : (a.num.toNat : Int) = (a.den : Int) * (q : Int) + (r : Int) := by
          have := congrArg (fun t : Nat => (t : Int)) hdiv
          simp only [Int.natCast_add, Int.natCast_mul] at this
          exact this
        grind
      have hq1_sub_z : Q.ofNat (q + 1) - qa = Q.mk ((a.den - r : Nat) : Int) a.den a.den_pos := by
        apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw
        change (↑(q + 1) * ↑a.den + -a.num * 1) * ↑a.den = ↑(a.den - r) * ↑(1 * a.den)
        have ha : (a.num.toNat : Int) = a.num := by omega
        have hd : (a.num.toNat : Int) = (a.den : Int) * (q : Int) + (r : Int) := by
          have := congrArg (fun t : Nat => (t : Int)) hdiv
          simp only [Int.natCast_add, Int.natCast_mul] at this
          exact this
        have hs : ((a.den - r : Nat) : Int) = (a.den : Int) - (r : Int) := by omega
        have hq1 : ((q + 1 : Nat) : Int) = (q : Int) + 1 := by omega
        rw [hs, hq1]; grind
      have hmk_nonneg : ∀ (k : Nat), 0 ≤ Q.mk (k : Int) a.den a.den_pos := fun k => by
        change (0 : Int) * ↑a.den ≤ (k : Int) * 1; omega
      have hmk_cmp : ∀ (k : Nat), (Q.mk (k : Int) a.den a.den_pos ≤ Q.inv 2 ↔ 2 * k ≤ a.den) ∧
          (Q.mk (k : Int) a.den a.den_pos = Q.inv 2 ↔ 2 * k = a.den) := fun k => by
        rw [Q.inv_two_eq]
        constructor
        · change (k : Int) * 2 ≤ 1 * ↑a.den ↔ 2 * k ≤ a.den; omega
        · rw [Q.mk_eq]; omega
      show ∃ (m : Nat), Q.abs (qa - Q.ofNat m) ≤ Q.inv 2 ∧
        (Q.abs (qa - Q.ofNat m) = Q.inv 2 → m % 2 = 0)
      by_cases hlt : 2 * r < a.den
      · refine ⟨q, ?_, ?_⟩
        · rw [hz_sub_q, Q.abs_of_nonneg (hmk_nonneg r), (hmk_cmp r).1]; omega
        · rw [hz_sub_q, Q.abs_of_nonneg (hmk_nonneg r), (hmk_cmp r).2]; omega
      · by_cases hgt : 2 * r > a.den
        · refine ⟨q + 1, ?_, ?_⟩
          · rw [Q.abs_sub_comm, hq1_sub_z, Q.abs_of_nonneg (hmk_nonneg _), (hmk_cmp _).1]; omega
          · rw [Q.abs_sub_comm, hq1_sub_z, Q.abs_of_nonneg (hmk_nonneg _), (hmk_cmp _).2]; omega
        · have heq : 2 * r = a.den := by omega
          by_cases heven : q % 2 = 0
          · refine ⟨q, ?_, fun _ => heven⟩
            rw [hz_sub_q, Q.abs_of_nonneg (hmk_nonneg r), (hmk_cmp r).1]; omega
          · refine ⟨q + 1, ?_, fun _ => by omega⟩
            rw [Q.abs_sub_comm, hq1_sub_z, Q.abs_of_nonneg (hmk_nonneg _), (hmk_cmp _).1]; omega
    exact hrec (x / u) hz_pos
  rcases hqr with ⟨m, hle, htie⟩
  have hscale : Q.abs (x - Q.ofNat m * u) = Q.abs (x / u - Q.ofNat m) * u := by
    calc Q.abs (x - Q.ofNat m * u)
        = Q.abs ((x / u - Q.ofNat m) * u) := by rw [Q.sub_mul, Q.div_mul_cancel hu_pos.2.symm]
      _ = Q.abs (x / u - Q.ofNat m) * Q.abs u := Q.abs_mul _ _
      _ = Q.abs (x / u - Q.ofNat m) * u := by rw [Q.abs_of_nonneg hu_pos.1]
  have hinv_u : Q.inv 2 * u = h := by
    have h2ne : (2 : Q) ≠ 0 := fun hz => by
      have := Quotient.exact hz; change (2 : Int) * 1 = 0 * 1 at this; omega
    rw [← hu_eq, ← Q.mul_assoc, Q.inv_mul_cancel h2ne, Q.one_mul]
  refine ⟨Q.ofNat m * u, e, m, hlo, hhi, rfl, ?_, ?_⟩
  · rw [hscale]
    have hmul := Q.mul_le_mul_of_nonneg_right hle hu_pos.1
    rw [hinv_u] at hmul
    exact hmul
  · intro heq
    apply htie
    change Q.abs (x - Q.ofNat m * u) = h at heq
    rw [hscale, ← hinv_u] at heq
    have h2 := congrArg (fun z => z * Q.inv u) heq
    rw [Q.mul_assoc, Q.mul_assoc, Q.mul_inv_cancel hu_pos.2.symm, Q.mul_one, Q.mul_one] at h2
    exact h2

private theorem unique_IsRoundedPos {p : Nat} {x y1 y2 : Q}
    (h1 : IsRoundedPos p x y1) (h2 : IsRoundedPos p x y2) : y1 = y2 := by
  rcases h1 with ⟨e1, m1, hb1, hb1', rfl, hd1, ht1⟩
  rcases h2 with ⟨e2, m2, hb2, hb2', rfl, hd2, ht2⟩
  have he : e1 = e2 := binade_unique ⟨hb1, hb1'⟩ ⟨hb2, hb2'⟩
  subst he
  let u := pow2 (e1 - ((p : Int) - 1))
  let h := pow2 (e1 - (p : Int))
  have hu_pos : 0 < u := pow2_pos _
  have hu_eq : 2 * h = u := by
    show 2 * pow2 (e1 - (p : Int)) = pow2 (e1 - ((p : Int) - 1))
    rw [← pow2_succ]; congr 1; omega
  have hdiff : Q.abs (Q.ofNat m1 * u - Q.ofNat m2 * u) ≤ u := by
    have htri : Q.ofNat m1 * u - Q.ofNat m2 * u = (Q.ofNat m1 * u - x) + (x - Q.ofNat m2 * u) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
          ← Q.add_assoc (-x) x _, Q.add_comm (-x) x, Q.add_neg_cancel, Q.zero_add]
    rw [htri]
    have hle := Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (by rw [Q.abs_sub_comm]; exact hd1) hd2)
    rw [Q.half_add_half, hu_eq] at hle
    exact hle
  suffices m1 = m2 by rw [this]
  by_cases hlt : m1 < m2
  · by_cases hgap : m1 + 2 ≤ m2
    · have hge : Q.ofNat 2 ≤ Q.ofNat m2 - Q.ofNat m1 := by
        have : Q.ofNat (m1 + 2) ≤ Q.ofNat m2 := Q.ofNat_le.mpr hgap
        rw [Q.ofNat_add] at this
        have hsub := Q.add_le_add_right this (-Q.ofNat m1)
        rw [Q.add_comm (Q.ofNat m1) (Q.ofNat 2), Q.add_assoc, Q.add_neg_cancel, Q.add_zero,
            ← Q.sub_eq_add_neg] at hsub
        exact hsub
      have h2u : 2 * u ≤ Q.abs (Q.ofNat m1 * u - Q.ofNat m2 * u) := by
        rw [Q.abs_sub_comm, ← Q.sub_mul, Q.abs_mul, Q.abs_of_nonneg hu_pos.1]
        have hnn : 0 ≤ Q.ofNat m2 - Q.ofNat m1 := Q.sub_nonneg.mpr (Q.ofNat_le.mpr (by omega))
        rw [Q.abs_of_nonneg hnn]
        exact Q.mul_le_mul_of_nonneg_right hge hu_pos.1
      have hle2 := Q.le_trans h2u hdiff
      have h1lt2 : (1 : Q) < 2 := Q.ofNat_lt.mpr (by decide)
      have hult2u : u < 2 * u := by
        have := Q.mul_lt_mul_of_pos_right h1lt2 hu_pos
        rw [Q.one_mul] at this; exact this
      exact False.elim ((Q.lt_of_lt_of_le hult2u hle2).2 rfl)
    · have hm2 : m2 = m1 + 1 := by omega
      have hsum_eq : Q.abs (x - Q.ofNat m1 * u) + Q.abs (x - Q.ofNat m2 * u) = u := by
        apply Q.le_antisymm
        · have := Q.add_le_add hd1 hd2; rw [Q.half_add_half, hu_eq] at this; exact this
        · have htri : Q.ofNat m2 * u - Q.ofNat m1 * u = (Q.ofNat m2 * u - x) + (x - Q.ofNat m1 * u) := by
            rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
                ← Q.add_assoc (-x) x _, Q.add_comm (-x) x, Q.add_neg_cancel, Q.zero_add]
          have h1u : Q.ofNat m2 * u - Q.ofNat m1 * u = u := by
            rw [hm2, Q.ofNat_add, Q.right_distrib, Q.ofNat_one, Q.one_mul, Q.sub_eq_add_neg,
                Q.add_comm (Q.ofNat m1 * u) u, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
          have hle := Q.abs_add_le (Q.ofNat m2 * u - x) (x - Q.ofNat m1 * u)
          rw [← htri, h1u, Q.abs_of_nonneg hu_pos.1, Q.abs_sub_comm (Q.ofNat m2 * u) x, Q.add_comm] at hle
          exact hle
      have heq1 : Q.abs (x - Q.ofNat m1 * u) = h := by
        apply Q.le_antisymm hd1
        by_cases hlt1 : Q.abs (x - Q.ofNat m1 * u) < h
        · have := Q.lt_of_lt_of_le (Q.add_lt_add_right hlt1 (Q.abs (x - Q.ofNat m2 * u)))
            (Q.add_le_add_left hd2 h)
          rw [hsum_eq, Q.half_add_half, hu_eq] at this
          exact False.elim (this.2 rfl)
        · exact Q.not_lt hlt1
      have heq2 : Q.abs (x - Q.ofNat m2 * u) = h := by
        apply Q.le_antisymm hd2
        by_cases hlt2 : Q.abs (x - Q.ofNat m2 * u) < h
        · have := Q.lt_of_lt_of_le (Q.add_lt_add_left hlt2 (Q.abs (x - Q.ofNat m1 * u)))
            (Q.add_le_add_right hd1 h)
          rw [hsum_eq, Q.half_add_half, hu_eq] at this
          exact False.elim (this.2 rfl)
        · exact Q.not_lt hlt2
      have he1 := ht1 heq1
      have he2 := ht2 heq2
      omega
  · by_cases hgt : m2 < m1
    · exfalso
      have hsym : m2 = m1 := by
        -- Symmetric case: swap m1 and m2
        by_cases hgap : m2 + 2 ≤ m1
        · have hge : Q.ofNat 2 ≤ Q.ofNat m1 - Q.ofNat m2 := by
            have : Q.ofNat (m2 + 2) ≤ Q.ofNat m1 := Q.ofNat_le.mpr hgap
            rw [Q.ofNat_add] at this
            have hsub := Q.add_le_add_right this (-Q.ofNat m2)
            rw [Q.add_comm (Q.ofNat m2) (Q.ofNat 2), Q.add_assoc, Q.add_neg_cancel, Q.add_zero,
                ← Q.sub_eq_add_neg] at hsub
            exact hsub
          have h2u : 2 * u ≤ Q.abs (Q.ofNat m1 * u - Q.ofNat m2 * u) := by
            rw [← Q.sub_mul, Q.abs_mul, Q.abs_of_nonneg hu_pos.1]
            have hnn : 0 ≤ Q.ofNat m1 - Q.ofNat m2 := Q.sub_nonneg.mpr (Q.ofNat_le.mpr (by omega))
            rw [Q.abs_of_nonneg hnn]
            exact Q.mul_le_mul_of_nonneg_right hge hu_pos.1
          have hle2 := Q.le_trans h2u hdiff
          have hult2u : u < 2 * u := by
            have := Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 1 < 2)) hu_pos
            rw [Q.ofNat_one, Q.one_mul] at this; exact this
          exact False.elim ((Q.lt_of_lt_of_le hult2u hle2).2 rfl)
        · have hm1 : m1 = m2 + 1 := by omega
          have hsum_eq : Q.abs (x - Q.ofNat m2 * u) + Q.abs (x - Q.ofNat m1 * u) = u := by
            apply Q.le_antisymm
            · have := Q.add_le_add hd2 hd1; rw [Q.half_add_half, hu_eq] at this; exact this
            · have htri : Q.ofNat m1 * u - Q.ofNat m2 * u = (Q.ofNat m1 * u - x) + (x - Q.ofNat m2 * u) := by
                rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
                    ← Q.add_assoc (-x) x _, Q.add_comm (-x) x, Q.add_neg_cancel, Q.zero_add]
              have h1u : Q.ofNat m1 * u - Q.ofNat m2 * u = u := by
                rw [hm1, Q.ofNat_add, Q.right_distrib, Q.ofNat_one, Q.one_mul, Q.sub_eq_add_neg,
                    Q.add_comm (Q.ofNat m2 * u) u, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
              have hle := Q.abs_add_le (Q.ofNat m1 * u - x) (x - Q.ofNat m2 * u)
              rw [← htri, h1u, Q.abs_of_nonneg hu_pos.1, Q.abs_sub_comm (Q.ofNat m1 * u) x, Q.add_comm] at hle
              exact hle
          have heq1 : Q.abs (x - Q.ofNat m1 * u) = h := by
            apply Q.le_antisymm hd1
            by_cases hlt1 : Q.abs (x - Q.ofNat m1 * u) < h
            · have := Q.lt_of_lt_of_le (Q.add_lt_add_left hlt1 (Q.abs (x - Q.ofNat m2 * u)))
                (Q.add_le_add_right hd2 h)
              rw [hsum_eq, Q.half_add_half, hu_eq] at this
              exact False.elim (this.2 rfl)
            · exact Q.not_lt hlt1
          have heq2 : Q.abs (x - Q.ofNat m2 * u) = h := by
            apply Q.le_antisymm hd2
            by_cases hlt2 : Q.abs (x - Q.ofNat m2 * u) < h
            · have := Q.lt_of_lt_of_le (Q.add_lt_add_right hlt2 (Q.abs (x - Q.ofNat m1 * u)))
                (Q.add_le_add_left hd1 h)
              rw [hsum_eq, Q.half_add_half, hu_eq] at this
              exact False.elim (this.2 rfl)
            · exact Q.not_lt hlt2
          have he1 := ht1 heq1
          have he2 := ht2 heq2
          omega
      omega
    · omega

theorem exists_IsRounded (p : Nat) (x : Q) : ∃ y : Q, IsRounded p x y := by
  by_cases hz : x = 0
  · exact ⟨0, Or.inl ⟨hz, rfl⟩⟩
  · cases Q.le_total 0 x with
    | inl hle =>
      have hpos : 0 < x := ⟨hle, fun h => hz h.symm⟩
      rcases exists_IsRoundedPos p hpos with ⟨y, hy⟩
      exact ⟨y, Or.inr (Or.inl ⟨hpos, hy⟩)⟩
    | inr hle =>
      have hneg : x < 0 := ⟨hle, hz⟩
      have hnpos : 0 < -x := by have := Q.neg_lt_neg hneg; rw [Q.neg_zero] at this; exact this
      rcases exists_IsRoundedPos p hnpos with ⟨y, hy⟩
      exact ⟨-y, Or.inr (Or.inr ⟨hneg, by rw [Q.neg_neg]; exact hy⟩)⟩

theorem unique_IsRounded {p : Nat} {x y1 y2 : Q}
    (h1 : IsRounded p x y1) (h2 : IsRounded p x y2) : y1 = y2 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨hp1, hr1⟩ | ⟨hn1, hr1⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hp2, _⟩ | ⟨hn2, _⟩
    · rfl
    · exact False.elim (hp2.2 rfl)
    · exact False.elim (hn2.2 rfl)
  · rcases h2 with ⟨rfl, _⟩ | ⟨_, hr2⟩ | ⟨hn2, _⟩
    · exact False.elim (hp1.2 rfl)
    · exact unique_IsRoundedPos hr1 hr2
    · exact False.elim ((Q.lt_trans hp1 hn2).2 rfl)
  · rcases h2 with ⟨rfl, _⟩ | ⟨hp2, _⟩ | ⟨_, hr2⟩
    · exact False.elim (hn1.2 rfl)
    · exact False.elim ((Q.lt_trans hp2 hn1).2 rfl)
    · have h := unique_IsRoundedPos hr1 hr2
      rw [← Q.neg_neg y1, ← Q.neg_neg y2, h]

/-- Exact IEEE-754 binary round-to-nearest-even operator at significand width `p`. -/
noncomputable def fl (p : Nat) (x : Q) : Q :=
  Classical.choose (exists_IsRounded p x)

theorem fl_spec (p : Nat) (x : Q) : IsRounded p x (fl p x) :=
  Classical.choose_spec (exists_IsRounded p x)

theorem fl_of_isRounded {p : Nat} {x y : Q} (h : IsRounded p x y) : fl p x = y :=
  unique_IsRounded (fl_spec p x) h

theorem fl_zero (p : Nat) : fl p 0 = 0 :=
  fl_of_isRounded (Or.inl ⟨rfl, rfl⟩)

theorem fl_neg (p : Nat) (x : Q) : fl p (-x) = -(fl p x) := by
  have hx := fl_spec p x
  apply fl_of_isRounded
  rcases hx with ⟨rfl, hy⟩ | ⟨hp, hr⟩ | ⟨hn, hr⟩
  · rw [Q.neg_zero, hy, Q.neg_zero]; exact Or.inl ⟨rfl, rfl⟩
  · have hnx : -x < 0 := by have := Q.neg_lt_neg hp; rw [Q.neg_zero] at this; exact this
    exact Or.inr (Or.inr ⟨hnx, by rw [Q.neg_neg, Q.neg_neg]; exact hr⟩)
  · have hpx : 0 < -x := by have := Q.neg_lt_neg hn; rw [Q.neg_zero] at this; exact this
    exact Or.inr (Or.inl ⟨hpx, hr⟩)

/-- Fundamental IEEE-754 relative error bound: `|fl p x - x| ≤ 2^(-p) * |x|`. -/
theorem fl_rel_err (p : Nat) (x : Q) :
    Q.abs (fl p x - x) ≤ pow2 (-(p : Int)) * Q.abs x := by
  have hx := fl_spec p x
  rcases hx with ⟨rfl, hy⟩ | ⟨hp, ⟨e, m, hlo, _, _, hd, _⟩⟩ | ⟨hn, ⟨e, m, hlo, _, _, hd, _⟩⟩
  · rw [hy, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0), Q.mul_zero]; exact Q.le_refl 0
  · rw [Q.abs_sub_comm, Q.abs_of_nonneg hp.1]
    have h1 : pow2 (e - (p : Int)) = pow2 (-(p : Int)) * pow2 e := by
      rw [← pow2_add]; congr 1; omega
    exact Q.le_trans hd (by rw [h1]; exact Q.mul_le_mul_of_nonneg_left hlo (pow2_pos _).1)
  · have hdiff : fl p x - x = (-x) - (-(fl p x)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_neg, Q.add_comm]
    rw [hdiff, Q.abs_of_neg hn]
    have h1 : pow2 (e - (p : Int)) = pow2 (-(p : Int)) * pow2 e := by
      rw [← pow2_add]; congr 1; omega
    exact Q.le_trans hd (by rw [h1]; exact Q.mul_le_mul_of_nonneg_left hlo (pow2_pos _).1)

/-- Strict-nearest rounding helper for positive `x`. -/
theorem fl_pos_of_strict {p : Nat} {x : Q} {e : Int} {m : Nat}
    (hlo : pow2 e ≤ x) (hhi : x < pow2 (e + 1))
    (hdist : Q.abs (x - Q.ofNat m * pow2 (e - ((p : Int) - 1))) < pow2 (e - (p : Int))) :
    fl p x = Q.ofNat m * pow2 (e - ((p : Int) - 1)) := by
  apply fl_of_isRounded
  refine Or.inr (Or.inl ⟨Q.lt_of_lt_of_le (pow2_pos e) hlo, e, m, hlo, hhi, rfl, hdist.1, ?_⟩)
  intro heq; exact False.elim (hdist.2 heq)

/-- Exact-midpoint tie-to-even rounding helper for positive `x`. -/
theorem fl_pos_of_tie_even {p : Nat} {x : Q} {e : Int} {m : Nat}
    (hlo : pow2 e ≤ x) (hhi : x < pow2 (e + 1))
    (hdist : Q.abs (x - Q.ofNat m * pow2 (e - ((p : Int) - 1))) ≤ pow2 (e - (p : Int)))
    (heven : m % 2 = 0) :
    fl p x = Q.ofNat m * pow2 (e - ((p : Int) - 1)) := by
  apply fl_of_isRounded
  exact Or.inr (Or.inl ⟨Q.lt_of_lt_of_le (pow2_pos e) hlo, e, m, hlo, hhi, rfl, hdist, fun _ => heven⟩)

/-- Exact representability helper: if `x = m * 2^(e - (p - 1))` lies in `[2^e, 2^(e+1))`, `fl p x = x`. -/
theorem fl_pos_exact {p : Nat} {x : Q} {e : Int} {m : Nat}
    (hlo : pow2 e ≤ x) (hhi : x < pow2 (e + 1))
    (heq : x = Q.ofNat m * pow2 (e - ((p : Int) - 1))) :
    fl p x = x := by
  rw [heq]
  apply fl_pos_of_strict (heq ▸ hlo) (heq ▸ hhi)
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]
  exact pow2_pos _

/-- Exact IEEE-754 round-to-nearest-even square root relation on `x ≥ 0`. -/
def IsRoundedSqrtPos (p : Nat) (x y : Q) : Prop :=
  ∃ (e : Int) (m : Nat),
    pow2 (2 * e) ≤ x ∧ x < pow2 (2 * e + 2) ∧
    y = Q.ofNat m * pow2 (e - ((p : Int) - 1)) ∧
    (let h := pow2 (e - (p : Int));
     (0 ≤ y - h → (y - h) * (y - h) ≤ x) ∧
     x ≤ (y + h) * (y + h) ∧
     (((0 ≤ y - h ∧ (y - h) * (y - h) = x) ∨ (y + h) * (y + h) = x) → m % 2 = 0))

def IsRoundedSqrt (p : Nat) (x y : Q) : Prop :=
  (x ≤ 0 ∧ y = 0) ∨ (0 < x ∧ IsRoundedSqrtPos p x y)

private theorem unique_IsRoundedSqrtPos {p : Nat} {x y1 y2 : Q}
    (h1 : IsRoundedSqrtPos p x y1) (h2 : IsRoundedSqrtPos p x y2) : y1 = y2 := by
  rcases h1 with ⟨e1, m1, hb1, hb1', rfl, hl1, hu1, ht1⟩
  rcases h2 with ⟨e2, m2, hb2, hb2', rfl, hl2, hu2, ht2⟩
  have he : e1 = e2 := by
    by_cases hlt : e1 < e2
    · have : x < x := Q.lt_of_lt_of_le hb1' (Q.le_trans (pow2_le_pow2 (by omega)) hb2)
      exact False.elim (this.2 rfl)
    · by_cases hgt : e2 < e1
      · have : x < x := Q.lt_of_lt_of_le hb2' (Q.le_trans (pow2_le_pow2 (by omega)) hb1)
        exact False.elim (this.2 rfl)
      · omega
  subst he
  let u := pow2 (e1 - ((p : Int) - 1))
  let h := pow2 (e1 - (p : Int))
  have hu_pos : 0 < u := pow2_pos _
  have hh_pos : 0 < h := pow2_pos _
  have hu_eq : 2 * h = u := by
    show 2 * pow2 (e1 - (p : Int)) = pow2 (e1 - ((p : Int) - 1))
    rw [← pow2_succ]; congr 1; omega
  have hsq_lt : ∀ a b : Q, 0 ≤ a → a < b → a * a < b * b := fun a b ha hab => by
    have hb : 0 < b := Q.lt_of_le_of_lt ha hab
    exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hab.1 ha) (Q.mul_lt_mul_of_pos_right hab hb)
  have hstep : ∀ k1 k2 : Nat, k1 < k2 →
      (0 ≤ Q.ofNat k2 * u - h → (Q.ofNat k2 * u - h) * (Q.ofNat k2 * u - h) ≤ x) →
      x ≤ (Q.ofNat k1 * u + h) * (Q.ofNat k1 * u + h) →
      (((0 ≤ Q.ofNat k1 * u - h ∧ (Q.ofNat k1 * u - h) * (Q.ofNat k1 * u - h) = x) ∨
        (Q.ofNat k1 * u + h) * (Q.ofNat k1 * u + h) = x) → k1 % 2 = 0) →
      (((0 ≤ Q.ofNat k2 * u - h ∧ (Q.ofNat k2 * u - h) * (Q.ofNat k2 * u - h) = x) ∨
        (Q.ofNat k2 * u + h) * (Q.ofNat k2 * u + h) = x) → k2 % 2 = 0) →
      False := by
    intro k1 k2 hk hlo2 hhi1 htie1 htie2
    have hnn1 : 0 ≤ Q.ofNat k1 * u + h := Q.add_le_add (Q.mul_nonneg (Q.ofNat_le.mpr (Nat.zero_le _)) hu_pos.1) hh_pos.1 |> fun t => by rw [Q.zero_add] at t; exact t
    have h1eq : Q.ofNat (k1 + 1) * u - h = Q.ofNat k1 * u + h := by
      calc Q.ofNat (k1 + 1) * u - h
          = Q.ofNat k1 * u + (u - h) := by rw [Q.ofNat_add, Q.right_distrib, Q.ofNat_one, Q.one_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc]
        _ = Q.ofNat k1 * u + h := by rw [← hu_eq, ← Q.half_add_half h, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    by_cases hgap : k1 + 2 ≤ k2
    · have hlt_mid : Q.ofNat k1 * u + h < Q.ofNat k2 * u - h := by
        rw [← h1eq, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        exact Q.add_lt_add_right (Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by omega)) hu_pos) (-h)
      have hnn2 : 0 ≤ Q.ofNat k2 * u - h := (Q.lt_of_le_of_lt hnn1 hlt_mid).1
      have hlt_sq := hsq_lt _ _ hnn1 hlt_mid
      have : x < x := Q.lt_of_le_of_lt hhi1 (Q.lt_of_lt_of_le hlt_sq (hlo2 hnn2))
      exact this.2 rfl
    · have hk2 : k2 = k1 + 1 := by omega
      subst hk2
      have hnn2 : 0 ≤ Q.ofNat (k1 + 1) * u - h := by rw [h1eq]; exact hnn1
      have hle_eq : (Q.ofNat k1 * u + h) * (Q.ofNat k1 * u + h) = x :=
        Q.le_antisymm (by rw [← h1eq]; exact hlo2 hnn2) hhi1
      have he1 := htie1 (Or.inr hle_eq)
      have he2 := htie2 (Or.inl ⟨hnn2, by rw [h1eq]; exact hle_eq⟩)
      omega
  by_cases hlt : m1 < m2
  · exact False.elim (hstep m1 m2 hlt hl2 hu1 ht1 ht2)
  · by_cases hgt : m2 < m1
    · exact False.elim (hstep m2 m1 hgt hl1 hu2 ht2 ht1)
    · have : m1 = m2 := by omega
      rw [this]

private theorem exists_IsRoundedSqrtPos (p : Nat) {x : Q} (hx : 0 < x) :
    ∃ y : Q, IsRoundedSqrtPos p x y := by
  rcases exists_binade hx with ⟨e2, hlo2, hhi2⟩
  let e : Int := e2 / 2
  have he_lo : pow2 (2 * e) ≤ x := Q.le_trans (pow2_le_pow2 (by omega)) hlo2
  have he_hi : x < pow2 (2 * e + 2) := Q.lt_of_lt_of_le hhi2 (pow2_le_pow2 (by omega))
  let u := pow2 (e - ((p : Int) - 1))
  let h := pow2 (e - (p : Int))
  have hu_pos : 0 < u := pow2_pos _
  have hh_pos : 0 < h := pow2_pos _
  have hu_eq : 2 * h = u := by
    show 2 * pow2 (e - (p : Int)) = pow2 (e - ((p : Int) - 1))
    rw [← pow2_succ]; congr 1; omega
  -- Find m0 : Nat such that (m0 * u)^2 ≤ x < ((m0 + 1) * u)^2
  have hbound : ∃ N : Nat, x < (Q.ofNat N * u) * (Q.ofNat N * u) := by
    refine ⟨2 ^ (p + 1), ?_⟩
    have hval : Q.ofNat (2 ^ (p + 1)) * u = pow2 (e + 2) := by
      change pow2Nat (p + 1) * pow2 (e - ((p : Int) - 1)) = pow2 (e + 2)
      rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
    rw [hval, ← pow2_add]
    exact Q.lt_of_lt_of_le he_hi (pow2_le_pow2 (by omega))
  rcases hbound with ⟨N, hN⟩
  have hm0 : ∃ m0 : Nat, (Q.ofNat m0 * u) * (Q.ofNat m0 * u) ≤ x ∧
      x < (Q.ofNat (m0 + 1) * u) * (Q.ofNat (m0 + 1) * u) := by
    suffices ∀ k : Nat, x < (Q.ofNat k * u) * (Q.ofNat k * u) →
        ∃ m0 : Nat, (Q.ofNat m0 * u) * (Q.ofNat m0 * u) ≤ x ∧
        x < (Q.ofNat (m0 + 1) * u) * (Q.ofNat (m0 + 1) * u) from this N hN
    intro k
    induction k with
    | zero =>
      intro h0
      have hz : (Q.ofNat 0 * u) * (Q.ofNat 0 * u) = 0 := by
        change ((0 : Q) * u) * ((0 : Q) * u) = 0; rw [Q.zero_mul, Q.zero_mul]
      rw [hz] at h0
      exact False.elim ((Q.lt_trans hx h0).2 rfl)
    | succ k ih =>
      intro hk
      cases Q.le_total ((Q.ofNat k * u) * (Q.ofNat k * u)) x with
      | inl hle => exact ⟨k, hle, hk⟩
      | inr hge =>
        by_cases heq : x = (Q.ofNat k * u) * (Q.ofNat k * u)
        · exact ⟨k, heq ▸ Q.le_refl _, hk⟩
        · exact ih ⟨hge, heq⟩
  rcases hm0 with ⟨m0, hm0_lo, hm0_hi⟩
  let mid := Q.ofNat m0 * u + h
  have hmid_eq : Q.ofNat (m0 + 1) * u - h = mid := by
    calc Q.ofNat (m0 + 1) * u - h
        = Q.ofNat m0 * u + (u - h) := by rw [Q.ofNat_add, Q.right_distrib, Q.ofNat_one, Q.one_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc]
      _ = Q.ofNat m0 * u + h := by rw [← hu_eq, ← Q.half_add_half h, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
  have hm0_minus_le : 0 ≤ Q.ofNat m0 * u - h →
      (Q.ofNat m0 * u - h) * (Q.ofNat m0 * u - h) < x := by
    intro hnn
    have hlt : Q.ofNat m0 * u - h < Q.ofNat m0 * u := by
      rw [← Q.sub_pos, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
          Q.add_comm (-(Q.ofNat m0 * u)) h, ← Q.add_assoc, Q.add_comm (Q.ofNat m0 * u) h,
          Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      exact hh_pos
    have hsq : (Q.ofNat m0 * u - h) * (Q.ofNat m0 * u - h) < (Q.ofNat m0 * u) * (Q.ofNat m0 * u) :=
      Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hlt.1 hnn)
        (Q.mul_lt_mul_of_pos_right hlt (Q.lt_of_le_of_lt hnn hlt))
    exact Q.lt_of_lt_of_le hsq hm0_lo
  have hm01_plus_gt : x < (Q.ofNat (m0 + 1) * u + h) * (Q.ofNat (m0 + 1) * u + h) := by
    have hnn : 0 ≤ Q.ofNat (m0 + 1) * u := Q.mul_nonneg (Q.ofNat_le.mpr (Nat.zero_le _)) hu_pos.1
    have hlt : Q.ofNat (m0 + 1) * u < Q.ofNat (m0 + 1) * u + h := by
      have := Q.add_lt_add_left hh_pos (Q.ofNat (m0 + 1) * u); rw [Q.add_zero] at this; exact this
    have hsq : (Q.ofNat (m0 + 1) * u) * (Q.ofNat (m0 + 1) * u) <
        (Q.ofNat (m0 + 1) * u + h) * (Q.ofNat (m0 + 1) * u + h) :=
      Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hlt.1 hnn)
        (Q.mul_lt_mul_of_pos_right hlt (Q.lt_of_le_of_lt hnn hlt))
    exact Q.lt_trans hm0_hi hsq
  by_cases hlt : x < mid * mid
  · refine ⟨Q.ofNat m0 * u, e, m0, he_lo, he_hi, rfl,
      fun hnn => (hm0_minus_le hnn).1, hlt.1, ?_⟩
    rintro (⟨hnn, heq⟩ | heq)
    · exact False.elim ((hm0_minus_le hnn).2 heq)
    · exact False.elim (hlt.2 heq.symm)
  · by_cases hgt : mid * mid < x
    · refine ⟨Q.ofNat (m0 + 1) * u, e, m0 + 1, he_lo, he_hi, rfl,
        fun _ => by rw [hmid_eq]; exact hgt.1, hm01_plus_gt.1, ?_⟩
      rintro (⟨_, heq⟩ | heq)
      · rw [hmid_eq] at heq; exact False.elim (hgt.2 heq)
      · exact False.elim (hm01_plus_gt.2 heq.symm)
    · have heq : x = mid * mid := Q.le_antisymm (Q.not_lt hgt) (Q.not_lt hlt)
      by_cases heven : m0 % 2 = 0
      · exact ⟨Q.ofNat m0 * u, e, m0, he_lo, he_hi, rfl,
          fun hnn => (hm0_minus_le hnn).1, heq ▸ Q.le_refl _, fun _ => heven⟩
      · exact ⟨Q.ofNat (m0 + 1) * u, e, m0 + 1, he_lo, he_hi, rfl,
          fun _ => by rw [hmid_eq, heq]; exact Q.le_refl _, hm01_plus_gt.1, fun _ => by omega⟩

theorem exists_IsRoundedSqrt (p : Nat) (x : Q) : ∃ y : Q, IsRoundedSqrt p x y := by
  cases Q.le_total x 0 with
  | inl hle => exact ⟨0, Or.inl ⟨hle, rfl⟩⟩
  | inr hge =>
    by_cases hz : x = 0
    · exact ⟨0, Or.inl ⟨hz ▸ Q.le_refl 0, rfl⟩⟩
    · have hpos : 0 < x := ⟨hge, fun h => hz h.symm⟩
      rcases exists_IsRoundedSqrtPos p hpos with ⟨y, hy⟩
      exact ⟨y, Or.inr ⟨hpos, hy⟩⟩

theorem unique_IsRoundedSqrt {p : Nat} {x y1 y2 : Q}
    (h1 : IsRoundedSqrt p x y1) (h2 : IsRoundedSqrt p x y2) : y1 = y2 := by
  rcases h1 with ⟨hle1, rfl⟩ | ⟨hp1, hs1⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hp2, _⟩
    · rfl
    · exact False.elim ((Q.lt_of_lt_of_le hp2 hle1).2 rfl)
  · rcases h2 with ⟨hle2, _⟩ | ⟨_, hs2⟩
    · exact False.elim ((Q.lt_of_lt_of_le hp1 hle2).2 rfl)
    · exact unique_IsRoundedSqrtPos hs1 hs2

/-- Exact IEEE-754 binary round-to-nearest-even square root at significand width `p`. -/
noncomputable def fsqrt (p : Nat) (x : Q) : Q :=
  Classical.choose (exists_IsRoundedSqrt p x)

theorem fsqrt_spec (p : Nat) (x : Q) : IsRoundedSqrt p x (fsqrt p x) :=
  Classical.choose_spec (exists_IsRoundedSqrt p x)

theorem fsqrt_of_isRoundedSqrt {p : Nat} {x y : Q} (h : IsRoundedSqrt p x y) : fsqrt p x = y :=
  unique_IsRoundedSqrt (fsqrt_spec p x) h

theorem fsqrt_zero (p : Nat) : fsqrt p 0 = 0 :=
  fsqrt_of_isRoundedSqrt (Or.inl ⟨Q.le_refl 0, rfl⟩)

theorem fsqrt_pos_strict {p : Nat} {x : Q} {e : Int} {m : Nat}
    (hlo : pow2 (2 * e) ≤ x) (hhi : x < pow2 (2 * e + 2))
    (hy_lo : 0 ≤ Q.ofNat m * pow2 (e - ((p : Int) - 1)) - pow2 (e - (p : Int)) →
      (Q.ofNat m * pow2 (e - ((p : Int) - 1)) - pow2 (e - (p : Int))) *
      (Q.ofNat m * pow2 (e - ((p : Int) - 1)) - pow2 (e - (p : Int))) < x)
    (hy_hi : x < (Q.ofNat m * pow2 (e - ((p : Int) - 1)) + pow2 (e - (p : Int))) *
      (Q.ofNat m * pow2 (e - ((p : Int) - 1)) + pow2 (e - (p : Int)))) :
    fsqrt p x = Q.ofNat m * pow2 (e - ((p : Int) - 1)) := by
  apply fsqrt_of_isRoundedSqrt
  refine Or.inr ⟨Q.lt_of_lt_of_le (pow2_pos _) hlo, e, m, hlo, hhi, rfl,
    fun hnn => (hy_lo hnn).1, hy_hi.1, ?_⟩
  rintro (⟨hnn, heq⟩ | heq)
  · exact False.elim ((hy_lo hnn).2 heq)
  · exact False.elim (hy_hi.2 heq.symm)

theorem fsqrt_exact_sq {p : Nat} {e : Int} {m : Nat}
    (hlo : pow2 e ≤ Q.ofNat m * pow2 (e - ((p : Int) - 1)))
    (hhi : Q.ofNat m * pow2 (e - ((p : Int) - 1)) < pow2 (e + 1)) :
    fsqrt p ((Q.ofNat m * pow2 (e - ((p : Int) - 1))) * (Q.ofNat m * pow2 (e - ((p : Int) - 1)))) =
      Q.ofNat m * pow2 (e - ((p : Int) - 1)) := by
  let y := Q.ofNat m * pow2 (e - ((p : Int) - 1))
  let h := pow2 (e - (p : Int))
  have hy_pos : 0 < y := Q.lt_of_lt_of_le (pow2_pos e) hlo
  have hh_pos : 0 < h := pow2_pos _
  apply fsqrt_pos_strict
  · have : pow2 (2 * e) = pow2 e * pow2 e := by rw [← pow2_add]; congr 1; omega
    rw [this]
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hlo (pow2_pos e).1) (Q.mul_le_mul_of_nonneg_right hlo hy_pos.1)
  · have : pow2 (2 * e + 2) = pow2 (e + 1) * pow2 (e + 1) := by rw [← pow2_add]; congr 1; omega
    rw [this]
    exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hhi.1 hy_pos.1) (Q.mul_lt_mul_of_pos_right hhi (pow2_pos _))
  · intro hnn
    have hlt : y - h < y := by
      rw [← Q.sub_pos, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
          Q.add_comm (-y) h, ← Q.add_assoc, Q.add_comm y h, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      exact hh_pos
    exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hlt.1 hnn) (Q.mul_lt_mul_of_pos_right hlt hy_pos)
  · have hlt : y < y + h := by
      have := Q.add_lt_add_left hh_pos y; rw [Q.add_zero] at this; exact this
    exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hlt.1 hy_pos.1)
      (Q.mul_lt_mul_of_pos_right hlt (Q.lt_trans hy_pos hlt))

/-! ### Part 4: Floating-Point Arithmetic Operations and 4D Vector/Algorithm Definitions -/

noncomputable def fadd (p : Nat) (a b : Q) : Q := fl p (a + b)
noncomputable def fsub (p : Nat) (a b : Q) : Q := fl p (a - b)
noncomputable def fmul (p : Nat) (a b : Q) : Q := fl p (a * b)
noncomputable def fdiv (p : Nat) (a b : Q) : Q := fl p (a / b)

structure Vec4 where
  v0 : Q
  v1 : Q
  v2 : Q
  v3 : Q

noncomputable def fdot4 (p : Nat) (x y : Vec4) : Q :=
  let s0 := fmul p x.v0 y.v0
  let s1 := fadd p s0 (fmul p x.v1 y.v1)
  let s2 := fadd p s1 (fmul p x.v2 y.v2)
  fadd p s2 (fmul p x.v3 y.v3)

noncomputable def fnorm4 (p : Nat) (x : Vec4) : Q :=
  fsqrt p (fdot4 p x x)

noncomputable def fmatvecDiag4 (p : Nat) (d x : Vec4) : Vec4 :=
  ⟨fmul p d.v0 x.v0, fmul p d.v1 x.v1, fmul p d.v2 x.v2, fmul p d.v3 x.v3⟩

noncomputable def faxpy4 (p : Nat) (a : Q) (x y : Vec4) : Vec4 :=
  ⟨fadd p y.v0 (fmul p a x.v0), fadd p y.v1 (fmul p a x.v1),
   fadd p y.v2 (fmul p a x.v2), fadd p y.v3 (fmul p a x.v3)⟩

noncomputable def fsubAxpy4 (p : Nat) (a : Q) (x y : Vec4) : Vec4 :=
  ⟨fsub p y.v0 (fmul p a x.v0), fsub p y.v1 (fmul p a x.v1),
   fsub p y.v2 (fmul p a x.v2), fsub p y.v3 (fmul p a x.v3)⟩

noncomputable def fscaleDiv4 (p : Nat) (x : Vec4) (s : Q) : Vec4 :=
  ⟨fdiv p x.v0 s, fdiv p x.v1 s, fdiv p x.v2 s, fdiv p x.v3 s⟩

/-- Exact Euclidean squared norm of a 4D vector. -/
def normSq4 (x : Vec4) : Q :=
  x.v0 * x.v0 + x.v1 * x.v1 + x.v2 * x.v2 + x.v3 * x.v3

/-- Exact true residual `b - A x` for `A = diag(d)`. -/
def trueResidual4 (d b x : Vec4) : Vec4 :=
  ⟨b.v0 - d.v0 * x.v0, b.v1 - d.v1 * x.v1, b.v2 - d.v2 * x.v2, b.v3 - d.v3 * x.v3⟩

/-- Exact squared relative true residual `‖b - A x‖₂² / ‖b‖₂²`. -/
def relResSq4 (d b x : Vec4) : Q :=
  normSq4 (trueResidual4 d b x) / normSq4 b

/-- Exact squared relative forward error `‖x - x*‖₂² / ‖x*‖₂²`. -/
def relFerrSq4 (x xStar : Vec4) : Q :=
  normSq4 ⟨x.v0 - xStar.v0, x.v1 - xStar.v1, x.v2 - xStar.v2, x.v3 - xStar.v3⟩ / normSq4 xStar

/-! ### Part 5: Exact Definitions of Hestenes--Stiefel CG and Three Standard Lanczos Variants -/

/-- State of standard Hestenes--Stiefel Conjugate Gradient. -/
structure CGState where
  x : Vec4
  r : Vec4
  pvec : Vec4
  rr : Q

noncomputable def hsCGInit (p : Nat) (b : Vec4) : CGState :=
  ⟨⟨0, 0, 0, 0⟩, b, b, fdot4 p b b⟩

/-- One iteration of standard Hestenes--Stiefel CG in precision `p`. -/
noncomputable def hsCGStep (p : Nat) (d : Vec4) (st : CGState) : CGState :=
  let Ap := fmatvecDiag4 p d st.pvec
  let pAp := fdot4 p st.pvec Ap
  let alpha := fdiv p st.rr pAp
  let xNew := faxpy4 p alpha st.pvec st.x
  let rNew := fsubAxpy4 p alpha Ap st.r
  let rrNew := fdot4 p rNew rNew
  let beta := fdiv p rrNew st.rr
  let pNew := faxpy4 p beta st.pvec rNew
  ⟨xNew, rNew, pNew, rrNew⟩

noncomputable def hsCG (p : Nat) (d b : Vec4) : Nat → CGState
  | 0 => hsCGInit p b
  | k + 1 => hsCGStep p d (hsCG p d b k)

/-- Output of two steps of Lanczos tridiagonalization on a 4D SPD system. -/
structure Lanczos2Out where
  bnorm : Q
  q1 : Vec4
  alpha1 : Q
  beta1 : Q
  q2 : Vec4
  alpha2 : Q
  beta2 : Q

/-- Standard 3-term Lanczos (`w = A q_k - β_{k-1} q_{k-1}; α_k = q_k^T w; w' = w - α_k q_k`). -/
noncomputable def lanczosStd2 (p : Nat) (d b : Vec4) : Lanczos2Out :=
  let bnorm := fnorm4 p b
  let q1 := fscaleDiv4 p b bnorm
  let Aq1 := fmatvecDiag4 p d q1
  let alpha1 := fdot4 p q1 Aq1
  let w1 := fsubAxpy4 p alpha1 q1 Aq1
  let beta1 := fnorm4 p w1
  let q2 := fscaleDiv4 p w1 beta1
  let Aq2 := fmatvecDiag4 p d q2
  let w2a := fsubAxpy4 p beta1 q1 Aq2
  let alpha2 := fdot4 p q2 w2a
  let w2 := fsubAxpy4 p alpha2 q2 w2a
  let beta2 := fnorm4 p w2
  ⟨bnorm, q1, alpha1, beta1, q2, alpha2, beta2⟩

/-- Paige's recommended 3-term Lanczos (`v = A q_k; α_k = q_k^T v; w' = (v - α_k q_k) - β_{k-1} q_{k-1}`). -/
noncomputable def lanczosPaige2 (p : Nat) (d b : Vec4) : Lanczos2Out :=
  let bnorm := fnorm4 p b
  let q1 := fscaleDiv4 p b bnorm
  let Aq1 := fmatvecDiag4 p d q1
  let alpha1 := fdot4 p q1 Aq1
  let w1 := fsubAxpy4 p alpha1 q1 Aq1
  let beta1 := fnorm4 p w1
  let q2 := fscaleDiv4 p w1 beta1
  let Aq2 := fmatvecDiag4 p d q2
  let alpha2 := fdot4 p q2 Aq2
  let w2a := fsubAxpy4 p alpha2 q2 Aq2
  let w2 := fsubAxpy4 p beta1 q1 w2a
  let beta2 := fnorm4 p w2
  ⟨bnorm, q1, alpha1, beta1, q2, alpha2, beta2⟩

/-- Full-reorthogonalization Lanczos (Paige recurrence + MGS against `q1, q2`). -/
noncomputable def lanczosReorth2 (p : Nat) (d b : Vec4) : Lanczos2Out :=
  let bnorm := fnorm4 p b
  let q1 := fscaleDiv4 p b bnorm
  let Aq1 := fmatvecDiag4 p d q1
  let alpha1 := fdot4 p q1 Aq1
  let w1 := fsubAxpy4 p alpha1 q1 Aq1
  let beta1 := fnorm4 p w1
  let q2 := fscaleDiv4 p w1 beta1
  let Aq2 := fmatvecDiag4 p d q2
  let alpha2 := fdot4 p q2 Aq2
  let w2a := fsubAxpy4 p alpha2 q2 Aq2
  let w2b := fsubAxpy4 p beta1 q1 w2a
  let c1 := fdot4 p q1 w2b
  let w2c := fsubAxpy4 p c1 q1 w2b
  let c2 := fdot4 p q2 w2c
  let w2 := fsubAxpy4 p c2 q2 w2c
  let beta2 := fnorm4 p w2
  ⟨bnorm, q1, alpha1, beta1, q2, alpha2, beta2⟩

/-- Determinant of the 2x2 Lanczos tridiagonal matrix `T_2`. -/
def tridiagDet2 (o : Lanczos2Out) : Q :=
  o.alpha1 * o.alpha2 - o.beta1 * o.beta1

/-- Second `LDL^T` pivot `D_2 = α_2 - β_1^2 / α_1` of `T_2`. -/
def tridiagLDLPivot2 (o : Lanczos2Out) : Q :=
  o.alpha2 - (o.beta1 * o.beta1) / o.alpha1

/-- Exact (infinite-precision) solution `x_2 = Q_2 T_2⁻¹ (‖b‖₂ e_1)` when `det(T_2) ≠ 0`. -/
def lanczosExactSolve2 (o : Lanczos2Out) : Vec4 :=
  let det := tridiagDet2 o
  let y1 := (o.bnorm * o.alpha2) / det
  let y2 := (-(o.bnorm * o.beta1)) / det
  ⟨y1 * o.q1.v0 + y2 * o.q2.v0, y1 * o.q1.v1 + y2 * o.q2.v1,
   y1 * o.q1.v2 + y2 * o.q2.v2, y1 * o.q1.v3 + y2 * o.q2.v3⟩

/-- Moore--Penrose pseudoinverse fallback `x_2 = Q_2 T_2⁺ (‖b‖₂ e_1)` for rank-1 `T_2 = α [[1,1],[1,1]]`. -/
def lanczosPseudoinv2 (o : Lanczos2Out) : Vec4 :=
  let denom := 4 * o.alpha1
  let y1 := o.bnorm / denom
  let y2 := o.bnorm / denom
  ⟨y1 * o.q1.v0 + y2 * o.q2.v0, y1 * o.q1.v1 + y2 * o.q2.v1,
   y1 * o.q1.v2 + y2 * o.q2.v2, y1 * o.q1.v3 + y2 * o.q2.v3⟩

/-! ### Part 6: Power-of-2 Exact Rounding Helpers -/

theorem fl_pow2 {p : Nat} (hp : 1 ≤ p) (e : Int) : fl p (pow2 e) = pow2 e := by
  have heq : pow2 e = Q.ofNat (2 ^ (p - 1)) * pow2 (e - ((p : Int) - 1)) := by
    change pow2 e = pow2Nat (p - 1) * pow2 (e - ((p : Int) - 1))
    rw [← pow2_ofNat, ← pow2_add]
    congr 1; omega
  exact fl_pos_exact (Q.le_refl (pow2 e)) (pow2_lt_pow2 (by omega)) heq

theorem fl_neg_pow2 {p : Nat} (hp : 1 ≤ p) (e : Int) : fl p (-pow2 e) = -pow2 e := by
  rw [fl_neg, fl_pow2 hp e]

theorem fsqrt_pow2_even {p : Nat} (hp : 1 ≤ p) (e : Int) :
    fsqrt p (pow2 (2 * e)) = pow2 e := by
  have hsq : pow2 (2 * e) = pow2 e * pow2 e := by rw [← pow2_add]; congr 1; omega
  have heq : pow2 e = Q.ofNat (2 ^ (p - 1)) * pow2 (e - ((p : Int) - 1)) := by
    change pow2 e = pow2Nat (p - 1) * pow2 (e - ((p : Int) - 1))
    rw [← pow2_ofNat, ← pow2_add]
    congr 1; omega
  rw [hsq, heq]
  exact fsqrt_exact_sq (heq ▸ Q.le_refl _) (heq ▸ pow2_lt_pow2 (by omega))

/-- If `x = pow2 e + δ` with `0 ≤ δ < pow2 (e - p)`, then `fl p x = pow2 e`. -/
theorem fl_pow2_add_small {p : Nat} (hp : 1 ≤ p) {e : Int} {δ : Q}
    (h0 : 0 ≤ δ) (hsmall : δ < pow2 (e - (p : Int))) :
    fl p (pow2 e + δ) = pow2 e := by
  have heq : pow2 e = Q.ofNat (2 ^ (p - 1)) * pow2 (e - ((p : Int) - 1)) := by
    change pow2 e = pow2Nat (p - 1) * pow2 (e - ((p : Int) - 1))
    rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
  rw [heq]
  apply fl_pos_of_strict
  · rw [← heq]
    have := Q.add_le_add_left h0 (pow2 e); rw [Q.add_zero] at this; exact this
  · rw [← heq]
    have h1 : pow2 e + δ < pow2 e + pow2 e :=
      Q.add_lt_add_left (Q.lt_of_lt_of_le hsmall (pow2_le_pow2 (by omega))) (pow2 e)
    rw [Q.half_add_half, ← pow2_succ] at h1
    exact h1
  · rw [← heq, Q.sub_eq_add_neg, Q.add_comm (pow2 e) δ, Q.add_assoc, Q.add_neg_cancel,
        Q.add_zero, Q.abs_of_nonneg h0]
    exact hsmall

/-- If `x = pow2 e - δ` with `0 ≤ δ ≤ pow2 (e - p - 1)` (half-ulp of `[2^(e-1), 2^e)`), then `fl p x = pow2 e` (ties to even `2^p`). -/
theorem fl_pow2_sub_small {p : Nat} (hp : 1 ≤ p) {e : Int} {δ : Q}
    (h0 : 0 ≤ δ) (hsmall : δ ≤ pow2 (e - (p : Int) - 1)) :
    fl p (pow2 e - δ) = pow2 e := by
  by_cases hdz : δ = 0
  · rw [hdz, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]; exact fl_pow2 hp e
  · have hdpos : 0 < δ := ⟨h0, fun h => hdz h.symm⟩
    have heq : pow2 e = Q.ofNat (2 ^ p) * pow2 ((e - 1) - ((p : Int) - 1)) := by
      change pow2 e = pow2Nat p * pow2 ((e - 1) - ((p : Int) - 1))
      rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
    have heven : (2 ^ p) % 2 = 0 := by
      have h1 : p = (p - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]; omega
    rw [heq]
    apply fl_pos_of_tie_even (e := e - 1) (m := 2 ^ p)
    · rw [← heq]
      have h1 : δ < pow2 (e - 1) := Q.lt_of_le_of_lt hsmall (pow2_lt_pow2 (by omega))
      have h2 := Q.add_lt_add_left (Q.neg_lt_neg h1) (pow2 e)
      rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h2
      have hhalf : pow2 e - pow2 (e - 1) = pow2 (e - 1) := by
        rw [← pow2_pred_two e, ← Q.half_add_half, Q.sub_eq_add_neg, Q.add_assoc,
            Q.add_neg_cancel, Q.add_zero]
      rw [hhalf] at h2
      exact h2.1
    · rw [← heq]
      have h1 : (e - 1) + 1 = e := by omega
      rw [h1, ← Q.sub_pos, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
          Q.add_comm (-(pow2 e)) δ, ← Q.add_assoc, Q.add_comm (pow2 e) δ, Q.add_assoc,
          Q.add_neg_cancel, Q.add_zero]
      exact hdpos
    · rw [← heq]
      have hsub : (pow2 e - δ) - pow2 e = -δ := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_comm (pow2 e) (-δ), Q.add_assoc,
            Q.add_neg_cancel, Q.add_zero]
      rw [hsub, Q.abs_neg, Q.abs_of_nonneg h0]
      have hidx : (e - 1) - (p : Int) = e - (p : Int) - 1 := by omega
      rw [hidx]; exact hsmall
    · exact heven

/-- Helper: `fadd p (pow2 e) (pow2 (e - 1)) = Q.ofNat 3 * pow2 (e - 1)` for `p ≥ 2`. -/
theorem fadd_pow2_half {p : Nat} (hp : 2 ≤ p) (e : Int) :
    fadd p (pow2 e) (pow2 (e - 1)) = Q.ofNat 3 * pow2 (e - 1) := by
  unfold fadd
  have hsum : pow2 e + pow2 (e - 1) = Q.ofNat 3 * pow2 (e - 1) := by
    rw [← pow2_pred_two e]
    have h3eq : Q.ofNat 3 = (2 : Q) + 1 := by
      apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
    rw [h3eq, Q.right_distrib, Q.one_mul]
  rw [hsum]
  have heq : Q.ofNat 3 * pow2 (e - 1) = Q.ofNat (3 * 2 ^ (p - 2)) * pow2 (e - ((p : Int) - 1)) := by
    rw [Q.ofNat_mul, Q.mul_assoc]
    congr 1
    change pow2 (e - 1) = pow2Nat (p - 2) * pow2 (e - ((p : Int) - 1))
    rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
  exact fl_pos_exact
    (by rw [← pow2_pred_two e]
        exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 2 ≤ 3)) (pow2_pos _).1)
    (by have h4eq : pow2 (e + 1) = Q.ofNat 4 * pow2 (e - 1) := by
          have : Q.ofNat 4 = pow2 2 := rfl
          rw [this, ← pow2_add]; congr 1; omega
        rw [h4eq]
        exact Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 3 < 4)) (pow2_pos _)) heq

/-- Helper: `fadd p (Q.ofNat 3 * pow2 (e - 1)) (pow2 (e - 1)) = pow2 (e + 1)` for `p ≥ 1`. -/
theorem fadd_three_one_pow2 {p : Nat} (hp : 1 ≤ p) (e : Int) :
    fadd p (Q.ofNat 3 * pow2 (e - 1)) (pow2 (e - 1)) = pow2 (e + 1) := by
  unfold fadd
  have hsum : Q.ofNat 3 * pow2 (e - 1) + pow2 (e - 1) = pow2 (e + 1) := by
    have h31 : Q.ofNat 3 + 1 = pow2 2 := by
      change Q.ofNat 3 + 1 = Q.ofNat 4
      apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
    calc Q.ofNat 3 * pow2 (e - 1) + pow2 (e - 1)
        = (Q.ofNat 3 + 1) * pow2 (e - 1) := by rw [Q.right_distrib, Q.one_mul]
      _ = pow2 2 * pow2 (e - 1) := by rw [h31]
      _ = pow2 (e + 1) := by rw [← pow2_add]; congr 1; omega
  rw [hsum, fl_pow2 hp]

/-- Helper: `fdot4` of four equal-magnitude powers of 2 gives `4 * 2^(2e) = 2^(2e + 2)`. -/
theorem fdot4_same_pow2 {p : Nat} (hp : 2 ≤ p) (e : Int) :
    fadd p (fadd p (fadd p (pow2 (2 * e)) (pow2 (2 * e))) (pow2 (2 * e))) (pow2 (2 * e)) = pow2 (2 * e + 2) := by
  have hp1 : 1 ≤ p := by omega
  have h1 : fadd p (pow2 (2 * e)) (pow2 (2 * e)) = pow2 (2 * e + 1) := by
    unfold fadd; rw [Q.half_add_half, ← pow2_succ, fl_pow2 hp1]
  rw [h1]
  have h2 : fadd p (pow2 (2 * e + 1)) (pow2 (2 * e)) = Q.ofNat 3 * pow2 (2 * e) := by
    have := fadd_pow2_half hp (2 * e + 1)
    rw [show (2 * e + 1) - 1 = 2 * e by omega] at this
    exact this
  rw [h2]
  have h3 := fadd_three_one_pow2 hp1 (2 * e + 1)
  rw [show (2 * e + 1) - 1 = 2 * e by omega, show (2 * e + 1) + 1 = 2 * e + 2 by omega] at h3
  exact h3

private theorem Q.one_eq_pow2_zero : (1 : Q) = pow2 0 := pow2_zero.symm
private theorem Q.two_eq_pow2_one : (2 : Q) = pow2 1 := by
  unfold pow2 pow2Nat; rfl
private theorem Q.four_eq_pow2_two : (4 : Q) = pow2 2 := by
  unfold pow2 pow2Nat; rfl
private theorem Q.eight_eq_pow2_three : (8 : Q) = pow2 3 := by
  unfold pow2 pow2Nat; rfl

/-! ### Part 7: Theorem 1 — Exact All-Precision Breakdown Separation (`p ≥ 2`, `ε = 2^(-(p+2))`) -/

private theorem thm1_cg_step0 (p : Nat) (hp : 2 ≤ p) :
    let eps : Q := pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    hsCG p d b 0 = ⟨⟨0, 0, 0, 0⟩, ⟨pow2 0, pow2 0, pow2 0, pow2 0⟩, ⟨pow2 0, pow2 0, pow2 0, pow2 0⟩, pow2 2⟩ := by
  intro eps d b
  have hp1 : 1 ≤ p := by omega
  have h1 : (1 : Q) = pow2 0 := Q.one_eq_pow2_zero
  have hm : fmul p (pow2 0) (pow2 0) = pow2 (2 * 0) := by
    unfold fmul; rw [← pow2_add, show (0 : Int) + 0 = 2 * 0 by omega, fl_pow2 hp1]
  show (⟨⟨0, 0, 0, 0⟩, b, b, fdot4 p b b⟩ : CGState) = _
  simp only [b, h1, fdot4, hm]
  rw [fdot4_same_pow2 hp 0, show 2 * (0 : Int) + 2 = 2 by omega]

private theorem thm1_cg_step1 (p : Nat) (hp : 2 ≤ p) :
    let eps : Q := pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    hsCG p d b 1 = ⟨⟨pow2 1, pow2 1, pow2 1, pow2 1⟩,
      ⟨-pow2 0, pow2 0, -pow2 0, pow2 0⟩,
      ⟨0, pow2 1, 0, pow2 1⟩, pow2 2⟩ := by
  intro eps d b
  have hp1 : 1 ≤ p := by omega
  have h1 : (1 : Q) = pow2 0 := Q.one_eq_pow2_zero
  have h2 : (2 : Q) = pow2 1 := Q.two_eq_pow2_one
  have hfl0 : fl p 0 = 0 := fl_zero p
  have hflp : ∀ e : Int, fl p (pow2 e) = pow2 e := fun e => fl_pow2 hp1 e
  have hflnp : ∀ e : Int, fl p (-pow2 e) = -pow2 e := fun e => fl_neg_pow2 hp1 e
  have hmul_p : ∀ a b : Int, fmul p (pow2 a) (pow2 b) = pow2 (a + b) := fun a b => by
    unfold fmul; rw [← pow2_add, hflp]
  have hdiv_p : ∀ a b : Int, fdiv p (pow2 a) (pow2 b) = pow2 (a - b) := fun a b => by
    unfold fdiv; rw [Q.div_eq_mul_inv, ← pow2_sub, hflp]
  have hadd_same : ∀ e : Int, fadd p (pow2 e) (pow2 e) = pow2 (e + 1) := fun e => by
    unfold fadd; rw [Q.half_add_half, ← pow2_succ, hflp]
  change hsCGStep p d (hsCG p d b 0) = _
  rw [thm1_cg_step0 p hp]
  unfold hsCGStep fmatvecDiag4 fdot4 faxpy4 fsubAxpy4
  dsimp only [d, eps]
  simp only [h1, hmul_p, show (0 : Int) + 0 = 0 by omega,
      show -((p : Int) + 2) + 0 = -((p : Int) + 2) by omega]
  have h1_add_eps : fadd p (pow2 0) (pow2 (-((p : Int) + 2))) = pow2 0 :=
    fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
  have h2_add_eps : fadd p (pow2 1) (pow2 (-((p : Int) + 2))) = pow2 1 :=
    fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
  have h1_sub_2eps : fsub p (pow2 0) (pow2 (-((p : Int) + 1))) = pow2 0 :=
    fl_pow2_sub_small hp1 (pow2_pos _).1 (pow2_le_pow2 (by omega))
  have h0_add_2 : fadd p 0 (pow2 1) = pow2 1 := by unfold fadd; rw [Q.zero_add, hflp]
  have h1_sub_2 : fsub p (pow2 0) (pow2 1) = -pow2 0 := by
    unfold fsub
    have : pow2 0 - pow2 1 = -pow2 0 := by
      rw [pow2_zero, ← h2]
      apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw; decide
    rw [this, hflnp]
  have hnm1 : fmul p (-pow2 0) (-pow2 0) = pow2 0 := by
    unfold fmul; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, ← pow2_add, show (0 : Int) + 0 = 0 by omega, hflp]
  have hneg_add : fadd p (-pow2 0) (pow2 0) = 0 := by
    unfold fadd; rw [Q.add_comm, Q.add_neg_cancel, hfl0]
  rw [show (0 : Int) + -((p : Int) + 2) = -((p : Int) + 2) by omega]
  rw [h1_add_eps, hadd_same, show (0 : Int) + 1 = 1 by omega, h2_add_eps,
      hdiv_p, show (2 : Int) - 1 = 1 by omega,
      hmul_p, show (1 : Int) + 0 = 1 by omega,
      hmul_p, show (1 : Int) + -((p : Int) + 2) = -((p : Int) + 1) by omega,
      h0_add_2, h1_sub_2, h1_sub_2eps, hnm1, hmul_p, show (0 : Int) + 0 = 0 by omega,
      show pow2 0 = pow2 (2 * 0) by rfl, fdot4_same_pow2 hp 0,
      show 2 * (0 : Int) + 2 = 2 by omega, hdiv_p, show (2 : Int) - 2 = 0 by omega,
      show pow2 (2 * 0) = pow2 0 by rfl, hmul_p, show (0 : Int) + 0 = 0 by omega,
      hneg_add, hadd_same, show (0 : Int) + 1 = 1 by omega]

private theorem thm1_cg_step2 (p : Nat) (hp : 2 ≤ p) :
    let eps : Q := pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    hsCG p d b 2 = ⟨⟨pow2 1, pow2 ((p : Int) + 2), pow2 1, pow2 ((p : Int) + 2)⟩,
      ⟨-pow2 0, 0, -pow2 0, 0⟩,
      ⟨-pow2 0, pow2 0, -pow2 0, pow2 0⟩, pow2 1⟩ := by
  intro eps d b
  have hp1 : 1 ≤ p := by omega
  have h1 : (1 : Q) = pow2 0 := Q.one_eq_pow2_zero
  have hfl0 : fl p 0 = 0 := fl_zero p
  have hflp : ∀ e : Int, fl p (pow2 e) = pow2 e := fun e => fl_pow2 hp1 e
  have hflnp : ∀ e : Int, fl p (-pow2 e) = -pow2 e := fun e => fl_neg_pow2 hp1 e
  have hmul_p : ∀ a b : Int, fmul p (pow2 a) (pow2 b) = pow2 (a + b) := fun a b => by
    unfold fmul; rw [← pow2_add, hflp]
  have hdiv_p : ∀ a b : Int, fdiv p (pow2 a) (pow2 b) = pow2 (a - b) := fun a b => by
    unfold fdiv; rw [Q.div_eq_mul_inv, ← pow2_sub, hflp]
  have hadd_same : ∀ e : Int, fadd p (pow2 e) (pow2 e) = pow2 (e + 1) := fun e => by
    unfold fadd; rw [Q.half_add_half, ← pow2_succ, hflp]
  have hm0 : ∀ a : Q, fmul p a 0 = 0 := fun a => by unfold fmul; rw [Q.mul_zero, hfl0]
  have hm0l : ∀ a : Q, fmul p 0 a = 0 := fun a => by unfold fmul; rw [Q.zero_mul, hfl0]
  have ha0l : ∀ e : Int, fadd p 0 (pow2 e) = pow2 e := fun e => by unfold fadd; rw [Q.zero_add, hflp]
  have ha0r : ∀ e : Int, fadd p (pow2 e) 0 = pow2 e := fun e => by unfold fadd; rw [Q.add_zero, hflp]
  have ha0rn : ∀ e : Int, fadd p (-pow2 e) 0 = -pow2 e := fun e => by unfold fadd; rw [Q.add_zero, hflnp]
  have hs0rn : ∀ e : Int, fsub p (-pow2 e) 0 = -pow2 e := fun e => by
    unfold fsub; rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero, hflnp]
  have h2_add_inv_eps : fadd p (pow2 1) (pow2 ((p : Int) + 2)) = pow2 ((p : Int) + 2) := by
    unfold fadd; rw [Q.add_comm]
    exact fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
  have hs_self : fsub p (pow2 0) (pow2 0) = 0 := by unfold fsub; rw [Q.sub_self, hfl0]
  have hnm1 : fmul p (-pow2 0) (-pow2 0) = pow2 0 := by
    unfold fmul; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, ← pow2_add, show (0 : Int) + 0 = 0 by omega, hflp]
  change hsCGStep p d (hsCG p d b 1) = _
  rw [thm1_cg_step1 p hp]
  unfold hsCGStep fmatvecDiag4 fdot4 faxpy4 fsubAxpy4
  dsimp only [d, eps]
  simp only [h1, hm0, hmul_p, show -((p : Int) + 2) + 1 = -((p : Int) + 1) by omega,
      show (1 : Int) + -((p : Int) + 1) = -(p : Int) by omega,
      ha0l, ha0r, hadd_same, show -(p : Int) + 1 = 1 - (p : Int) by omega,
      hdiv_p, show (2 : Int) - (1 - (p : Int)) = (p : Int) + 1 by omega,
      show ((p : Int) + 1) + 1 = (p : Int) + 2 by omega,
      show ((p : Int) + 1) + -((p : Int) + 1) = 0 by omega,
      h2_add_inv_eps, hs0rn, hs_self,
      hnm1, show (0 : Int) + 1 = 1 by omega,
      show (1 : Int) - 2 = -1 by omega,
      show (-1 : Int) + 1 = 0 by omega, ha0rn]

private theorem thm1_cg_step3 (p : Nat) (hp : 2 ≤ p) :
    let eps : Q := pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    (hsCG p d b 3).x = ⟨1, pow2 ((p : Int) + 2), 1, pow2 ((p : Int) + 2)⟩ := by
  intro eps d b
  have hp1 : 1 ≤ p := by omega
  have h1 : (1 : Q) = pow2 0 := Q.one_eq_pow2_zero
  have h2 : (2 : Q) = pow2 1 := Q.two_eq_pow2_one
  have hflp : ∀ e : Int, fl p (pow2 e) = pow2 e := fun e => fl_pow2 hp1 e
  have hflnp : ∀ e : Int, fl p (-pow2 e) = -pow2 e := fun e => fl_neg_pow2 hp1 e
  have hmul_p : ∀ a b : Int, fmul p (pow2 a) (pow2 b) = pow2 (a + b) := fun a b => by
    unfold fmul; rw [← pow2_add, hflp]
  have hdiv_p : ∀ a b : Int, fdiv p (pow2 a) (pow2 b) = pow2 (a - b) := fun a b => by
    unfold fdiv; rw [Q.div_eq_mul_inv, ← pow2_sub, hflp]
  have hadd_same : ∀ e : Int, fadd p (pow2 e) (pow2 e) = pow2 (e + 1) := fun e => by
    unfold fadd; rw [Q.half_add_half, ← pow2_succ, hflp]
  have hmn1 : fmul p (pow2 0) (-pow2 0) = -pow2 0 := by
    unfold fmul; rw [pow2_zero, Q.one_mul, h1, hflnp]
  have hnm1 : fmul p (-pow2 0) (-pow2 0) = pow2 0 := by
    unfold fmul; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, ← pow2_add, show (0 : Int) + 0 = 0 by omega, hflp]
  have h1_add_eps : fadd p (pow2 0) (pow2 (-((p : Int) + 2))) = pow2 0 :=
    fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
  have h2_add_eps : fadd p (pow2 1) (pow2 (-((p : Int) + 2))) = pow2 1 :=
    fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
  have h1_add_inv_eps : fadd p (pow2 ((p : Int) + 2)) (pow2 0) = pow2 ((p : Int) + 2) :=
    fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
  have h2_sub_1 : fadd p (pow2 1) (-pow2 0) = pow2 0 := by
    unfold fadd
    have : pow2 1 + -pow2 0 = pow2 0 := by
      rw [pow2_zero, ← h2]; apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw; decide
    rw [this, hflp]
  change (hsCGStep p d (hsCG p d b 2)).x = _
  rw [thm1_cg_step2 p hp]
  unfold hsCGStep fmatvecDiag4 fdot4 faxpy4
  dsimp only [d]
  rw [h1, hmn1, hmul_p, show -((p : Int) + 2) + 0 = -((p : Int) + 2) by omega,
      hnm1, hmul_p, show (0 : Int) + -((p : Int) + 2) = -((p : Int) + 2) by omega,
      h1_add_eps, hadd_same, show (0 : Int) + 1 = 1 by omega, h2_add_eps,
      hdiv_p, show (1 : Int) - 1 = 0 by omega,
      hmn1, hmul_p, show (0 : Int) + 0 = 0 by omega,
      h2_sub_1, h1_add_inv_eps]

private theorem thm1_lanczos_all (p : Nat) (hp : 2 ≤ p) :
    let eps : Q := pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    let q1v : Vec4 := ⟨pow2 (-1), pow2 (-1), pow2 (-1), pow2 (-1)⟩
    let q2v : Vec4 := ⟨pow2 (-1), -pow2 (-1), pow2 (-1), -pow2 (-1)⟩
    let target : Lanczos2Out := ⟨pow2 1, q1v, pow2 (-1), pow2 (-1), q2v, pow2 (-1), 0⟩
    lanczosStd2 p d b = target ∧ lanczosPaige2 p d b = target ∧ lanczosReorth2 p d b = target := by
  intro eps d b q1v q2v target
  have hp1 : 1 ≤ p := by omega
  have h1 : (1 : Q) = pow2 0 := Q.one_eq_pow2_zero
  have hfl0 : fl p 0 = 0 := fl_zero p
  have hflp : ∀ e : Int, fl p (pow2 e) = pow2 e := fun e => fl_pow2 hp1 e
  have hmul_p : ∀ a b : Int, fmul p (pow2 a) (pow2 b) = pow2 (a + b) := fun a b => by
    unfold fmul; rw [← pow2_add, hflp]
  have hdiv_p : ∀ a b : Int, fdiv p (pow2 a) (pow2 b) = pow2 (a - b) := fun a b => by
    unfold fdiv; rw [Q.div_eq_mul_inv, ← pow2_sub, hflp]
  have hadd_same : ∀ e : Int, fadd p (pow2 e) (pow2 e) = pow2 (e + 1) := fun e => by
    unfold fadd; rw [Q.half_add_half, ← pow2_succ, hflp]
  have hbnorm : fnorm4 p b = pow2 1 := by
    unfold fnorm4 fdot4; simp only [b, h1, hmul_p]
    rw [show (0 : Int) + 0 = 2 * 0 by omega, fdot4_same_pow2 hp 0,
        show 2 * (0 : Int) + 2 = 2 * 1 by omega, fsqrt_pow2_even hp1 1]
  have hq1_val : fscaleDiv4 p b (pow2 1) = q1v := by
    unfold fscaleDiv4; simp only [b, q1v, h1, hdiv_p, show (0 : Int) - 1 = -1 by omega]
  have hAq1 : fmatvecDiag4 p d q1v = ⟨pow2 (-1), pow2 (-((p : Int) + 3)), pow2 (-1), pow2 (-((p : Int) + 3))⟩ := by
    unfold fmatvecDiag4; simp only [d, eps, q1v, h1, hmul_p, show (0 : Int) + -1 = -1 by omega,
      show -((p : Int) + 2) + -1 = -((p : Int) + 3) by omega]
  have halpha1 : fdot4 p q1v (fmatvecDiag4 p d q1v) = pow2 (-1) := by
    rw [hAq1]; unfold fdot4; simp only [q1v, hmul_p, show (-1 : Int) + -1 = -2 by omega,
      show (-1 : Int) + -((p : Int) + 3) = -((p : Int) + 4) by omega]
    have h_m2 : fadd p (pow2 (-2)) (pow2 (-((p : Int) + 4))) = pow2 (-2) :=
      fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
    have h_m1 : fadd p (pow2 (-1)) (pow2 (-((p : Int) + 4))) = pow2 (-1) :=
      fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
    rw [h_m2, hadd_same, show (-2 : Int) + 1 = -1 by omega, h_m1]
  have hw1 : fsubAxpy4 p (pow2 (-1)) q1v (fmatvecDiag4 p d q1v) =
      ⟨pow2 (-2), -pow2 (-2), pow2 (-2), -pow2 (-2)⟩ := by
    rw [hAq1]; unfold fsubAxpy4; simp only [q1v, hmul_p, show (-1 : Int) + -1 = -2 by omega]
    have hs1 : fsub p (pow2 (-1)) (pow2 (-2)) = pow2 (-2) := by
      unfold fsub
      have : pow2 (-1) - pow2 (-2) = pow2 (-2) := by
        rw [← pow2_pred_two (-1), show (-1 : Int) - 1 = -2 by omega, ← Q.half_add_half,
            Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [this, hflp]
    have hs2 : fsub p (pow2 (-((p : Int) + 3))) (pow2 (-2)) = -pow2 (-2) := by
      unfold fsub
      have : pow2 (-((p : Int) + 3)) - pow2 (-2) = -(pow2 (-2) - pow2 (-((p : Int) + 3))) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]
      rw [this, fl_neg]
      congr 1
      exact fl_pow2_sub_small hp1 (pow2_pos _).1 (pow2_le_pow2 (by omega))
    rw [hs1, hs2]
  have hbeta1 : fnorm4 p ⟨pow2 (-2), -pow2 (-2), pow2 (-2), -pow2 (-2)⟩ = pow2 (-1) := by
    unfold fnorm4 fdot4
    have hnsq : fmul p (-pow2 (-2)) (-pow2 (-2)) = pow2 (2 * (-2)) := by
      unfold fmul; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, ← pow2_add, show (-2 : Int) + -2 = 2 * (-2) by omega, hflp]
    rw [hmul_p, hnsq, show (-2 : Int) + -2 = 2 * (-2) by omega,
        fdot4_same_pow2 hp (-2), show 2 * (-2 : Int) + 2 = 2 * (-1) by omega,
        fsqrt_pow2_even hp1 (-1)]
  have hq2_val : fscaleDiv4 p ⟨pow2 (-2), -pow2 (-2), pow2 (-2), -pow2 (-2)⟩ (pow2 (-1)) = q2v := by
    unfold fscaleDiv4
    have hdn : fdiv p (-pow2 (-2)) (pow2 (-1)) = -pow2 (-1) := by
      unfold fdiv; rw [Q.div_eq_mul_inv, Q.neg_mul, fl_neg, ← pow2_sub,
        show (-2 : Int) - -1 = -1 by omega, hflp]
    simp only [q2v, hdiv_p, hdn, show (-2 : Int) - -1 = -1 by omega]
  have hAq2 : fmatvecDiag4 p d q2v = ⟨pow2 (-1), -pow2 (-((p : Int) + 3)), pow2 (-1), -pow2 (-((p : Int) + 3))⟩ := by
    unfold fmatvecDiag4
    have hmn : fmul p eps (-pow2 (-1)) = -pow2 (-((p : Int) + 3)) := by
      unfold fmul; rw [Q.mul_neg, fl_neg, ← pow2_add, show -((p : Int) + 2) + -1 = -((p : Int) + 3) by omega, hflp]
    simp only [d, q2v, h1, hmul_p, hmn, show (0 : Int) + -1 = -1 by omega]
  have hw2_std : fsubAxpy4 p (pow2 (-1)) q1v (fmatvecDiag4 p d q2v) =
      ⟨pow2 (-2), -pow2 (-2), pow2 (-2), -pow2 (-2)⟩ := by
    rw [hAq2]; unfold fsubAxpy4; simp only [q1v, hmul_p, show (-1 : Int) + -1 = -2 by omega]
    have hs1 : fsub p (pow2 (-1)) (pow2 (-2)) = pow2 (-2) := by
      unfold fsub
      have : pow2 (-1) - pow2 (-2) = pow2 (-2) := by
        rw [← pow2_pred_two (-1), show (-1 : Int) - 1 = -2 by omega, ← Q.half_add_half,
            Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [this, hflp]
    have hs2 : fsub p (-pow2 (-((p : Int) + 3))) (pow2 (-2)) = -pow2 (-2) := by
      unfold fsub
      have : -pow2 (-((p : Int) + 3)) - pow2 (-2) = -(pow2 (-2) + pow2 (-((p : Int) + 3))) := by
        rw [Q.sub_eq_add_neg, Q.neg_add, Q.add_comm]
      rw [this, fl_neg]
      congr 1
      exact fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
    rw [hs1, hs2]
  have halpha2_std : fdot4 p q2v ⟨pow2 (-2), -pow2 (-2), pow2 (-2), -pow2 (-2)⟩ = pow2 (-1) := by
    unfold fdot4
    have hmn : fmul p (-pow2 (-1)) (-pow2 (-2)) = pow2 (-3) := by
      unfold fmul; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, ← pow2_add, show (-1 : Int) + -2 = -3 by omega, hflp]
    simp only [q2v, hmul_p, hmn, show (-1 : Int) + -2 = -3 by omega, hadd_same, show (-3 : Int) + 1 = -2 by omega]
    have h3 := fadd_pow2_half hp (-2)
    rw [show (-2 : Int) - 1 = -3 by omega] at h3
    rw [h3]
    have h4 := fadd_three_one_pow2 hp1 (-2)
    rw [show (-2 : Int) - 1 = -3 by omega, show (-2 : Int) + 1 = -1 by omega] at h4
    exact h4
  have halpha2_paige : fdot4 p q2v (fmatvecDiag4 p d q2v) = pow2 (-1) := by
    rw [hAq2]; unfold fdot4
    have hmn : fmul p (-pow2 (-1)) (-pow2 (-((p : Int) + 3))) = pow2 (-((p : Int) + 4)) := by
      unfold fmul; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, ← pow2_add,
        show (-1 : Int) + -((p : Int) + 3) = -((p : Int) + 4) by omega, hflp]
    simp only [q2v, hmul_p, hmn, show (-1 : Int) + -1 = -2 by omega]
    have h_m2 : fadd p (pow2 (-2)) (pow2 (-((p : Int) + 4))) = pow2 (-2) :=
      fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
    have h_m1 : fadd p (pow2 (-1)) (pow2 (-((p : Int) + 4))) = pow2 (-1) :=
      fl_pow2_add_small hp1 (pow2_pos _).1 (pow2_lt_pow2 (by omega))
    rw [h_m2, hadd_same, show (-2 : Int) + 1 = -1 by omega, h_m1]
  have hw2_zero_std : fsubAxpy4 p (pow2 (-1)) q2v ⟨pow2 (-2), -pow2 (-2), pow2 (-2), -pow2 (-2)⟩ = ⟨0, 0, 0, 0⟩ := by
    unfold fsubAxpy4
    have hmn : fmul p (pow2 (-1)) (-pow2 (-1)) = -pow2 (-2) := by
      unfold fmul; rw [Q.mul_neg, fl_neg, ← pow2_add, show (-1 : Int) + -1 = -2 by omega, hflp]
    simp only [q2v, hmul_p, hmn, show (-1 : Int) + -1 = -2 by omega]
    have hs : ∀ a : Q, fsub p a a = 0 := fun a => by unfold fsub; rw [Q.sub_self, hfl0]
    rw [hs, hs]
  have hw2_zero_paige : fsubAxpy4 p (pow2 (-1)) q1v (fsubAxpy4 p (pow2 (-1)) q2v (fmatvecDiag4 p d q2v)) = ⟨0, 0, 0, 0⟩ := by
    rw [hAq2]; unfold fsubAxpy4
    have hmn : fmul p (pow2 (-1)) (-pow2 (-1)) = -pow2 (-2) := by
      unfold fmul; rw [Q.mul_neg, fl_neg, ← pow2_add, show (-1 : Int) + -1 = -2 by omega, hflp]
    simp only [q1v, q2v, hmul_p, hmn, show (-1 : Int) + -1 = -2 by omega]
    have hs1 : fsub p (pow2 (-1)) (pow2 (-2)) = pow2 (-2) := by
      unfold fsub
      have : pow2 (-1) - pow2 (-2) = pow2 (-2) := by
        rw [← pow2_pred_two (-1), show (-1 : Int) - 1 = -2 by omega, ← Q.half_add_half,
            Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [this, hflp]
    have hs2 : fsub p (-pow2 (-((p : Int) + 3))) (-pow2 (-2)) = pow2 (-2) := by
      unfold fsub
      have : -pow2 (-((p : Int) + 3)) - -pow2 (-2) = pow2 (-2) - pow2 (-((p : Int) + 3)) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_neg, Q.add_comm]
      rw [this]
      exact fl_pow2_sub_small hp1 (pow2_pos _).1 (pow2_le_pow2 (by omega))
    have hs3 : fsub p (pow2 (-2)) (pow2 (-2)) = 0 := by unfold fsub; rw [Q.sub_self, hfl0]
    rw [hs1, hs2, hs3]
  have hnorm_zero : fnorm4 p ⟨0, 0, 0, 0⟩ = 0 := by
    unfold fnorm4 fdot4 fmul fadd
    dsimp only
    rw [Q.zero_mul, hfl0, Q.zero_add, hfl0, Q.zero_add, hfl0, Q.zero_add, hfl0, fsqrt_zero]
  have hreorth_zero : ∀ q : Vec4, fsubAxpy4 p (fdot4 p q ⟨0, 0, 0, 0⟩) q ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := fun q => by
    unfold fdot4 fsubAxpy4 fmul fadd fsub
    dsimp only
    simp only [Q.mul_zero, hfl0, Q.zero_add, Q.zero_mul, Q.sub_self]
  refine ⟨?_, ?_, ?_⟩
  · unfold lanczosStd2; dsimp only
    rw [hbnorm, hq1_val, halpha1, hw1, hbeta1, hq2_val, hw2_std, halpha2_std, hw2_zero_std, hnorm_zero]
  · unfold lanczosPaige2; dsimp only
    rw [hbnorm, hq1_val, halpha1, hw1, hbeta1, hq2_val, halpha2_paige, hw2_zero_paige, hnorm_zero]
  · unfold lanczosReorth2; dsimp only
    rw [hbnorm, hq1_val, halpha1, hw1, hbeta1, hq2_val, halpha2_paige, hw2_zero_paige,
        hreorth_zero, hreorth_zero, hnorm_zero]

/-- **Theorem 1 (Exact All-Precision Breakdown Separation):**
    For EVERY binary floating-point precision `p ≥ 2` (round-to-nearest-even) on the 4x4 SPD system
    `A = diag(1, ε, 1, ε)`, `b = (1, 1, 1, 1)` with `ε = 2^(-(p+2))`:
    1. Standard Hestenes--Stiefel CG produces the EXACT solution `x* = A⁻¹ b` at step 3 with ZERO
       true residual and ZERO forward error.
    2. ALL THREE standard Lanczos implementations (standard 3-term, Paige 3-term, and full-reorth)
       terminate at step 2 with `β_2 = 0` and produce the EXACTLY SINGULAR tridiagonal matrix
       `T_2 = [[1/2, 1/2], [1/2, 1/2]]` (`det(T_2) = 0`, `LDL^T` pivot `D_2 = 0`).
    3. Even with Moore--Penrose pseudoinverse fallback `y_2 = T_2⁺ (‖b‖₂ e_1)`, Lanczos suffers
       squared relative true residual `1/2` and squared relative forward error `> 1/2`. -/
theorem theorem_breakdown_all_precisions (p : Nat) (hp : 2 ≤ p) :
    let eps : Q := pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    let xStar : Vec4 := ⟨1, pow2 ((p : Int) + 2), 1, pow2 ((p : Int) + 2)⟩
    let cg3 := (hsCG p d b 3).x
    let oStd := lanczosStd2 p d b
    let oPaige := lanczosPaige2 p d b
    let oReorth := lanczosReorth2 p d b
    cg3 = xStar ∧
    relResSq4 d b cg3 = 0 ∧
    relFerrSq4 cg3 xStar = 0 ∧
    oStd = oPaige ∧
    oPaige = oReorth ∧
    oStd.alpha1 = pow2 (-1) ∧
    oStd.beta1 = pow2 (-1) ∧
    oStd.alpha2 = pow2 (-1) ∧
    oStd.beta2 = 0 ∧
    tridiagDet2 oStd = 0 ∧
    tridiagLDLPivot2 oStd = 0 ∧
    relResSq4 d b (lanczosPseudoinv2 oStd) = pow2 (-1) ∧
    pow2 (-1) < relFerrSq4 (lanczosPseudoinv2 oStd) xStar := by
  intro eps d b xStar cg3 oStd oPaige oReorth
  have hcg3 : cg3 = xStar := thm1_cg_step3 p hp
  have hcg_res : relResSq4 d b cg3 = 0 := by
    rw [hcg3]; unfold relResSq4 trueResidual4 normSq4; simp only [d, b, xStar, eps]
    have he : pow2 (-((p : Int) + 2)) * pow2 ((p : Int) + 2) = 1 := by
      rw [← pow2_add, show -((p : Int) + 2) + ((p : Int) + 2) = 0 by omega, pow2_zero]
    rw [Q.one_mul, he, Q.sub_self, Q.zero_mul, Q.add_zero, Q.add_zero, Q.add_zero, Q.div_eq_mul_inv, Q.zero_mul]
  have hcg_ferr : relFerrSq4 cg3 xStar = 0 := by
    rw [hcg3]; unfold relFerrSq4 normSq4
    rw [Q.sub_self, Q.sub_self, Q.zero_mul, Q.add_zero, Q.add_zero, Q.add_zero, Q.div_eq_mul_inv, Q.zero_mul]
  rcases thm1_lanczos_all p hp with ⟨hoStd, hoPaige, hoReorth⟩
  have hoStd' : oStd = _ := hoStd
  have h2 : (2 : Q) = pow2 1 := Q.two_eq_pow2_one
  have h4 : (4 : Q) = pow2 2 := Q.four_eq_pow2_two
  have hdet : tridiagDet2 oStd = 0 := by
    rw [hoStd']; unfold tridiagDet2; exact Q.sub_self _
  have hldl : tridiagLDLPivot2 oStd = 0 := by
    rw [hoStd']; unfold tridiagLDLPivot2
    rw [Q.mul_div_cancel (pow2_ne_zero (-1)), Q.sub_self]
  have hpseud : lanczosPseudoinv2 oStd = ⟨1, 0, 1, 0⟩ := by
    rw [hoStd']; unfold lanczosPseudoinv2; dsimp only
    have hy : pow2 1 / (4 * pow2 (-1)) = 1 := by
      rw [h4, ← pow2_add, show (2 : Int) + -1 = 1 by omega, Q.div_self (pow2_ne_zero 1)]
    rw [hy, Q.one_mul, Q.one_mul, Q.half_add_half, ← pow2_succ, show (-1 : Int) + 1 = 0 by omega,
        pow2_zero, Q.add_neg_cancel]
  have hpseud_res : relResSq4 d b (lanczosPseudoinv2 oStd) = pow2 (-1) := by
    rw [hpseud]; unfold relResSq4 trueResidual4 normSq4; simp only [d, b]
    rw [Q.one_mul, Q.mul_zero, Q.sub_self, Q.sub_eq_add_neg 1 0, Q.neg_zero, Q.add_zero,
        Q.zero_mul, Q.one_mul, Q.zero_add, Q.add_zero]
    have hnum : (1 : Q) + 1 = pow2 1 := by rw [Q.half_add_half, Q.mul_one, h2]
    have hden : (1 : Q) + 1 + 1 + 1 = pow2 2 := by
      rw [← h4]; apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
    rw [hden, hnum, Q.div_eq_mul_inv, ← pow2_sub, show (1 : Int) - 2 = -1 by omega]
  have hpseud_ferr : pow2 (-1) < relFerrSq4 (lanczosPseudoinv2 oStd) xStar := by
    rw [hpseud]; unfold relFerrSq4 normSq4; simp only [xStar]
    rw [Q.sub_self, Q.zero_mul, Q.zero_add, Q.add_zero]
    have h0sub : (0 : Q) - pow2 ((p : Int) + 2) = -pow2 ((p : Int) + 2) := by
      rw [Q.sub_eq_add_neg, Q.zero_add]
    rw [h0sub, Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul]
    let S := pow2 ((p : Int) + 2) * pow2 ((p : Int) + 2)
    have hS_gt1 : (1 : Q) < S := by
      show pow2 0 < pow2 ((p : Int) + 2) * pow2 ((p : Int) + 2)
      rw [← pow2_add]; exact pow2_lt_pow2 (by omega)
    have hnum : S + S = 2 * S := Q.half_add_half S
    have hden : (1 : Q) + S + 1 + S = 2 + 2 * S := by
      calc (1 : Q) + S + 1 + S
          = (1 + 1) + (S + S) := by rw [Q.add_assoc 1 S 1, Q.add_comm S 1, ← Q.add_assoc 1 1 S, Q.add_assoc]
        _ = 2 + 2 * S := by rw [Q.half_add_half 1, Q.mul_one, Q.half_add_half S]
    have hden_pos : 0 < 2 + 2 * S := by
      have h2p : (0 : Q) < 2 := Q.ofNat_lt.mpr (by decide)
      have hSp : 0 < 2 * S := Q.mul_pos h2p (Q.lt_trans (pow2_pos 0) hS_gt1)
      exact Q.lt_trans h2p (by have := Q.add_lt_add_left hSp 2; rw [Q.add_zero] at this; exact this)
    change pow2 (-1) < (S + S) / (1 + S + 1 + S)
    rw [hnum, hden]
    have hlt_mul : pow2 (-1) * (2 + 2 * S) < 2 * S := by
      rw [Q.left_distrib, h2, ← pow2_add, show (-1 : Int) + 1 = 0 by omega, pow2_zero,
          ← Q.mul_assoc, ← pow2_add, show (-1 : Int) + 1 = 0 by omega, pow2_zero, Q.one_mul,
          ← h2, ← Q.half_add_half S]
      exact Q.add_lt_add_right hS_gt1 S
    have hdiv := Q.mul_lt_mul_of_pos_right hlt_mul (Q.inv_pos hden_pos)
    rw [Q.mul_assoc, Q.mul_inv_cancel hden_pos.2.symm, Q.mul_one, ← Q.div_eq_mul_inv] at hdiv
    exact hdiv
  exact ⟨hcg3, hcg_res, hcg_ferr,
    hoStd.trans hoPaige.symm, hoPaige.trans hoReorth.symm,
    by rw [hoStd'], by rw [hoStd'], by rw [hoStd'], by rw [hoStd'],
    hdet, hldl, hpseud_res, hpseud_ferr⟩

/-! ### Part 8: Theorem 2 — Well-Conditioned Lanczos Failure (`p ≥ 8`, `2s ≥ p + 2`, `s ≤ p - 3`) -/

instance : Std.Associative (α := Q) (· + ·) where assoc := Q.add_assoc
instance : Std.Commutative (α := Q) (· + ·) where comm := Q.add_comm
instance : Std.Associative (α := Q) (· * ·) where assoc := Q.mul_assoc
instance : Std.Commutative (α := Q) (· * ·) where comm := Q.mul_comm

private theorem Q.sub_le_self {a δ : Q} (h : 0 ≤ δ) : a - δ ≤ a := by
  have h1 := Q.add_le_add_left (Q.neg_le_neg h) a
  rw [Q.neg_zero, Q.add_zero, ← Q.sub_eq_add_neg] at h1
  exact h1

private theorem Q.sub_add_sub (a b c d : Q) : (a - b) + (c - d) = (a + c) - (b + d) := by
  rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]; ac_rfl

private theorem Q.sub_sq_eq (a b : Q) : (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  rw [Q.mul_sub, Q.sub_mul, Q.sub_mul, Q.mul_comm b a, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
      Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.sub_eq_add_neg]
  have h2ab : -(a * b) + -(a * b) = -(2 * a * b) := by
    rw [← Q.neg_add, Q.half_add_half, Q.mul_assoc]
  calc a * a + -(a * b) + (-(a * b) + b * b)
      = a * a + (-(a * b) + -(a * b)) + b * b := by ac_rfl
    _ = a * a + -(2 * a * b) + b * b := by rw [h2ab]

private theorem Q.sq_add_sub_sq_sub (a t : Q) : (a + t) * (a + t) - (a - t) * (a - t) = 4 * a * t := by
  have h1 : (a + t) * (a + t) = a * a + 2 * a * t + t * t := by
    rw [Q.left_distrib, Q.right_distrib, Q.right_distrib, Q.mul_comm t a]
    have h2 : a * t + a * t = 2 * a * t := by rw [Q.half_add_half, Q.mul_assoc]
    calc a * a + a * t + (a * t + t * t) = a * a + (a * t + a * t) + t * t := by ac_rfl
      _ = a * a + 2 * a * t + t * t := by rw [h2]
  have h2 := Q.sub_sq_eq a t
  rw [h1, h2, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_add, Q.neg_neg]
  have h4 : 2 * a * t + 2 * a * t = 4 * a * t := by
    have h22 : (2 : Q) + 2 = 4 := by
      apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
    rw [← Q.right_distrib, ← Q.right_distrib, h22]
  calc a * a + 2 * a * t + t * t + (-(a * a) + 2 * a * t + -(t * t))
      = (2 * a * t + 2 * a * t) + (a * a + -(a * a)) + (t * t + -(t * t)) := by ac_rfl
    _ = 4 * a * t := by rw [h4, Q.add_neg_cancel, Q.add_neg_cancel, Q.add_zero, Q.add_zero]

/-- Exact rounding of `2^a + 2^b` when `b < a` and `a - b ≤ p - 1`. -/
theorem fl_pow2_add_pow2_exact {p : Nat} {a b : Int}
    (hlt : b < a) (hspan : a - b ≤ (p : Int) - 1) :
    fl p (pow2 a + pow2 b) = pow2 a + pow2 b := by
  let m : Nat := 2 ^ (p - 1) + 2 ^ ((b - (a - ((p : Int) - 1))).toNat)
  have heq : pow2 a + pow2 b = Q.ofNat m * pow2 (a - ((p : Int) - 1)) := by
    show pow2 a + pow2 b = Q.ofNat (2 ^ (p - 1) + 2 ^ ((b - (a - ((p : Int) - 1))).toNat)) * pow2 (a - ((p : Int) - 1))
    rw [Q.ofNat_add, Q.right_distrib]
    congr 1
    · change pow2 a = pow2Nat (p - 1) * pow2 (a - ((p : Int) - 1))
      rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
    · change pow2 b = pow2Nat ((b - (a - ((p : Int) - 1))).toNat) * pow2 (a - ((p : Int) - 1))
      rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
  exact fl_pos_exact
    (by have := Q.add_le_add_left (pow2_pos b).1 (pow2 a); rw [Q.add_zero] at this; exact this)
    (by have := Q.add_lt_add_left (pow2_lt_pow2 hlt) (pow2 a)
        rw [Q.half_add_half, ← pow2_succ] at this; exact this)
    heq

/-- Exact rounding of `2^a - 2^b` when `b ≤ a - 2` and `a - b ≤ p`. -/
theorem fl_pow2_sub_pow2_exact {p : Nat} {a b : Int}
    (hgap : b ≤ a - 2) (hspan : a - b ≤ (p : Int)) :
    fl p (pow2 a - pow2 b) = pow2 a - pow2 b := by
  let k : Nat := (b - ((a - 1) - ((p : Int) - 1))).toNat
  have hk_le : 2 ^ k ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  let m : Nat := 2 ^ p - 2 ^ k
  have hm_add : m + 2 ^ k = 2 ^ p := Nat.sub_add_cancel hk_le
  have heq : pow2 a - pow2 b = Q.ofNat m * pow2 ((a - 1) - ((p : Int) - 1)) := by
    have h1 : Q.ofNat m * pow2 ((a - 1) - ((p : Int) - 1)) + pow2 b = pow2 a := by
      have hb_eq : pow2 b = Q.ofNat (2 ^ k) * pow2 ((a - 1) - ((p : Int) - 1)) := by
        change pow2 b = pow2Nat k * pow2 ((a - 1) - ((p : Int) - 1))
        rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
      rw [hb_eq, ← Q.right_distrib, ← Q.ofNat_add, hm_add]
      change pow2Nat p * pow2 ((a - 1) - ((p : Int) - 1)) = pow2 a
      rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
    have h2 := congrArg (fun z => z - pow2 b) h1
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
    exact h2.symm
  exact fl_pos_exact (e := a - 1) (m := m)
    (by have hlt : pow2 b < pow2 (a - 1) := pow2_lt_pow2 (by omega)
        have h1 := Q.add_lt_add_left (Q.neg_lt_neg hlt) (pow2 a)
        rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h1
        have hhalf : pow2 a - pow2 (a - 1) = pow2 (a - 1) := by
          rw [← pow2_pred_two a, ← Q.half_add_half, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        rw [hhalf] at h1; exact h1.1)
    (by rw [show (a - 1) + 1 = a by omega, ← Q.sub_pos, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.neg_add, Q.neg_neg, Q.add_comm (-(pow2 a)) (pow2 b), ← Q.add_assoc,
            Q.add_comm (pow2 a) (pow2 b), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        exact pow2_pos b)
    heq

/-- Strict-nearest rounding of `(2^a + 2^b) + δ` to `2^a + 2^b` when `0 ≤ δ < 2^(a - p)`. -/
theorem fl_pow2_add_pow2_pert {p : Nat} {a b : Int} {δ : Q}
    (hlt : b < a) (hspan : a - b ≤ (p : Int) - 1)
    (h0 : 0 ≤ δ) (hsmall : δ < pow2 (a - (p : Int)))
    (hhi : pow2 a + pow2 b + δ < pow2 (a + 1)) :
    fl p (pow2 a + pow2 b + δ) = pow2 a + pow2 b := by
  let m : Nat := 2 ^ (p - 1) + 2 ^ ((b - (a - ((p : Int) - 1))).toNat)
  have heq : pow2 a + pow2 b = Q.ofNat m * pow2 (a - ((p : Int) - 1)) := by
    show pow2 a + pow2 b = Q.ofNat (2 ^ (p - 1) + 2 ^ ((b - (a - ((p : Int) - 1))).toNat)) * pow2 (a - ((p : Int) - 1))
    rw [Q.ofNat_add, Q.right_distrib]
    congr 1
    · change pow2 a = pow2Nat (p - 1) * pow2 (a - ((p : Int) - 1))
      rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
    · change pow2 b = pow2Nat ((b - (a - ((p : Int) - 1))).toNat) * pow2 (a - ((p : Int) - 1))
      rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
  rw [heq]
  apply fl_pos_of_strict (e := a) (m := m)
  · rw [← heq]
    have h1 := Q.add_le_add_left (pow2_pos b).1 (pow2 a); rw [Q.add_zero] at h1
    have h2 := Q.add_le_add_left h0 (pow2 a + pow2 b); rw [Q.add_zero] at h2
    exact Q.le_trans h1 h2
  · rw [← heq]; exact hhi
  · rw [← heq, Q.sub_eq_add_neg, Q.add_comm (pow2 a + pow2 b) δ, Q.add_assoc,
        Q.add_neg_cancel, Q.add_zero, Q.abs_of_nonneg h0]
    exact hsmall

/-- Tie-to-even rounding of `(2^a - 2^b) - δ` to `2^a - 2^b` when `a - b ≤ p - 1` (so significand is even)
    and `0 ≤ δ ≤ 2^(a - 1 - p)`. -/
theorem fl_pow2_sub_pow2_sub_tie {p : Nat} {a b : Int} {δ : Q}
    (hp : 2 ≤ p) (hgap : b ≤ a - 2) (hspan : a - b ≤ (p : Int) - 1)
    (h0 : 0 ≤ δ) (hsmall : δ ≤ pow2 ((a - 1) - (p : Int)))
    (hlo : pow2 (a - 1) ≤ (pow2 a - pow2 b) - δ) :
    fl p ((pow2 a - pow2 b) - δ) = pow2 a - pow2 b := by
  let k : Nat := (b - ((a - 1) - ((p : Int) - 1))).toNat
  have hk_pos : 1 ≤ k := by omega
  have hk_le : 2 ^ k ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  let m : Nat := 2 ^ p - 2 ^ k
  have hm_add : m + 2 ^ k = 2 ^ p := Nat.sub_add_cancel hk_le
  have heven : m % 2 = 0 := by
    have h2p : (2 ^ p) % 2 = 0 := by
      have : p = (p - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h2k : (2 ^ k) % 2 = 0 := by
      have : k = (k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    omega
  have heq : pow2 a - pow2 b = Q.ofNat m * pow2 ((a - 1) - ((p : Int) - 1)) := by
    have h1 : Q.ofNat m * pow2 ((a - 1) - ((p : Int) - 1)) + pow2 b = pow2 a := by
      have hb_eq : pow2 b = Q.ofNat (2 ^ k) * pow2 ((a - 1) - ((p : Int) - 1)) := by
        change pow2 b = pow2Nat k * pow2 ((a - 1) - ((p : Int) - 1))
        rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
      rw [hb_eq, ← Q.right_distrib, ← Q.ofNat_add, hm_add]
      change pow2Nat p * pow2 ((a - 1) - ((p : Int) - 1)) = pow2 a
      rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
    have h2 := congrArg (fun z => z - pow2 b) h1
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
    exact h2.symm
  rw [heq]
  apply fl_pos_of_tie_even (e := a - 1) (m := m)
  · rw [← heq]; exact hlo
  · rw [← heq, show (a - 1) + 1 = a by omega]
    have h1 : pow2 a - pow2 b < pow2 a := by
      rw [← Q.sub_pos, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
          Q.add_comm (-(pow2 a)) (pow2 b), ← Q.add_assoc, Q.add_comm (pow2 a) (pow2 b),
          Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      exact pow2_pos b
    have h2 : (pow2 a - pow2 b) - δ ≤ pow2 a - pow2 b := Q.sub_le_self h0
    exact Q.lt_of_le_of_lt h2 h1
  · rw [← heq]
    have hdiff : ((pow2 a - pow2 b) - δ) - (pow2 a - pow2 b) = -δ := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_comm (pow2 a - pow2 b) (-δ),
          Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hdiff, Q.abs_neg, Q.abs_of_nonneg h0]
    exact hsmall
  · exact heven

/-- Strict-nearest rounding of `(2^a - 2^b) + δ` to `2^a - 2^b` when `0 ≤ δ < 2^(a - 1 - p)`. -/
theorem fl_pow2_sub_pow2_add_pert {p : Nat} {a b : Int} {δ : Q}
    (hgap : b ≤ a - 2) (hspan : a - b ≤ (p : Int))
    (h0 : 0 ≤ δ) (hsmall : δ < pow2 ((a - 1) - (p : Int)))
    (hhi : (pow2 a - pow2 b) + δ < pow2 a) :
    fl p ((pow2 a - pow2 b) + δ) = pow2 a - pow2 b := by
  let k : Nat := (b - ((a - 1) - ((p : Int) - 1))).toNat
  have hk_le : 2 ^ k ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
  let m : Nat := 2 ^ p - 2 ^ k
  have hm_add : m + 2 ^ k = 2 ^ p := Nat.sub_add_cancel hk_le
  have heq : pow2 a - pow2 b = Q.ofNat m * pow2 ((a - 1) - ((p : Int) - 1)) := by
    have h1 : Q.ofNat m * pow2 ((a - 1) - ((p : Int) - 1)) + pow2 b = pow2 a := by
      have hb_eq : pow2 b = Q.ofNat (2 ^ k) * pow2 ((a - 1) - ((p : Int) - 1)) := by
        change pow2 b = pow2Nat k * pow2 ((a - 1) - ((p : Int) - 1))
        rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
      rw [hb_eq, ← Q.right_distrib, ← Q.ofNat_add, hm_add]
      change pow2Nat p * pow2 ((a - 1) - ((p : Int) - 1)) = pow2 a
      rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
    have h2 := congrArg (fun z => z - pow2 b) h1
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
    exact h2.symm
  rw [heq]
  apply fl_pos_of_strict (e := a - 1) (m := m)
  · rw [← heq]
    have hlt : pow2 b < pow2 (a - 1) := pow2_lt_pow2 (by omega)
    have h1 := Q.add_lt_add_left (Q.neg_lt_neg hlt) (pow2 a)
    rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h1
    have hhalf : pow2 a - pow2 (a - 1) = pow2 (a - 1) := by
      rw [← pow2_pred_two a, ← Q.half_add_half, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hhalf] at h1
    have h2 := Q.add_le_add_left h0 (pow2 a - pow2 b); rw [Q.add_zero] at h2
    exact Q.le_trans h1.1 h2
  · rw [← heq, show (a - 1) + 1 = a by omega]; exact hhi
  · rw [← heq, Q.sub_eq_add_neg, Q.add_comm (pow2 a - pow2 b) δ, Q.add_assoc,
        Q.add_neg_cancel, Q.add_zero, Q.abs_of_nonneg h0]
    exact hsmall

/-- Helper: `fdot4` of four copies of `(2^a - 2^b)` when `b ≤ a - 3` and `a - b ≤ p - 2` gives `4 * (2^a - 2^b)`. -/
private theorem fadd4_sub_pow2 {p : Nat} {a b : Int}
    (_hp : 4 ≤ p) (hgap : b ≤ a - 3) (hspan : a - b ≤ (p : Int) - 2) :
    let v := pow2 a - pow2 b
    fadd p (fadd p (fadd p v v) v) v = pow2 (a + 2) - pow2 (b + 2) := by
  intro v
  have hv_pos : 0 < v := Q.sub_pos.mpr (pow2_lt_pow2 (by omega))
  have h2v : v + v = pow2 (a + 1) - pow2 (b + 1) := by
    show (pow2 a - pow2 b) + (pow2 a - pow2 b) = pow2 (a + 1) - pow2 (b + 1)
    rw [Q.half_add_half, Q.mul_sub, ← pow2_succ, ← pow2_succ]
  have hf2v : fadd p v v = pow2 (a + 1) - pow2 (b + 1) := by
    unfold fadd; rw [h2v]
    exact fl_pow2_sub_pow2_exact (by omega) (by omega)
  have h3v : (pow2 (a + 1) - pow2 (b + 1)) + v = Q.ofNat 3 * pow2 a - Q.ofNat 3 * pow2 b := by
    have h3 : Q.ofNat 3 = (2 : Q) + 1 := by
      apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
    calc (pow2 (a + 1) - pow2 (b + 1)) + (pow2 a - pow2 b)
        = (pow2 (a + 1) + pow2 a) - (pow2 (b + 1) + pow2 b) := Q.sub_add_sub _ _ _ _
      _ = Q.ofNat 3 * pow2 a - Q.ofNat 3 * pow2 b := by
            rw [pow2_succ, pow2_succ, h3, Q.right_distrib, Q.right_distrib, Q.one_mul, Q.one_mul]
  have hf3v : fadd p (pow2 (a + 1) - pow2 (b + 1)) v = Q.ofNat 3 * pow2 a - Q.ofNat 3 * pow2 b := by
    unfold fadd; rw [h3v]
    -- Binade of 3*2^a - 3*2^b is [2^(a+1), 2^(a+2)), ulp = 2^(a + 2 - p).
    let ka : Nat := (a - ((a + 1) - ((p : Int) - 1))).toNat
    let kb : Nat := (b - ((a + 1) - ((p : Int) - 1))).toNat
    have hkb_le : 3 * 2 ^ kb ≤ 3 * 2 ^ ka := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by omega))
    let m : Nat := 3 * 2 ^ ka - 3 * 2 ^ kb
    have hm_add : m + 3 * 2 ^ kb = 3 * 2 ^ ka := Nat.sub_add_cancel hkb_le
    have heq : Q.ofNat 3 * pow2 a - Q.ofNat 3 * pow2 b = Q.ofNat m * pow2 ((a + 1) - ((p : Int) - 1)) := by
      have ha_eq : pow2 a = Q.ofNat (2 ^ ka) * pow2 ((a + 1) - ((p : Int) - 1)) := by
        change pow2 a = pow2Nat ka * pow2 ((a + 1) - ((p : Int) - 1))
        rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
      have hb_eq : pow2 b = Q.ofNat (2 ^ kb) * pow2 ((a + 1) - ((p : Int) - 1)) := by
        change pow2 b = pow2Nat kb * pow2 ((a + 1) - ((p : Int) - 1))
        rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
      have h1 : Q.ofNat m * pow2 ((a + 1) - ((p : Int) - 1)) + Q.ofNat 3 * pow2 b = Q.ofNat 3 * pow2 a := by
        rw [ha_eq, hb_eq, ← Q.mul_assoc, ← Q.mul_assoc, ← Q.ofNat_mul, ← Q.ofNat_mul,
            ← Q.right_distrib, ← Q.ofNat_add, hm_add]
      have h2 := congrArg (fun z => z - Q.ofNat 3 * pow2 b) h1
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
      exact h2.symm
    exact fl_pos_exact (e := a + 1) (m := m)
      (by -- 2^(a+1) ≤ 3*2^a - 3*2^b since 3*2^b < 2^a (b ≤ a - 3 => 3*2^b ≤ 3*2^(a-3) < 8*2^(a-3) = 2^a)
          have h3b_lt : Q.ofNat 3 * pow2 b < pow2 a := by
            have h8 : pow2 a = Q.ofNat 8 * pow2 (a - 3) := by
              have : Q.ofNat 8 = pow2 3 := rfl
              rw [this, ← pow2_add]; congr 1; omega
            rw [h8]
            exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (pow2_le_pow2 hgap) (Q.ofNat_le.mpr (Nat.zero_le _)))
              (Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 3 < 8)) (pow2_pos _))
          have h3a : Q.ofNat 3 * pow2 a = pow2 (a + 1) + pow2 a := by
            have h3 : Q.ofNat 3 = (2 : Q) + 1 := by
              apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
            rw [h3, Q.right_distrib, Q.one_mul, ← pow2_succ]
          rw [h3a, ← Q.sub_nonneg]
          have hre : (pow2 (a + 1) + pow2 a - Q.ofNat 3 * pow2 b) - pow2 (a + 1) = pow2 a - Q.ofNat 3 * pow2 b := by
            rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg,
                show pow2 (a + 1) + pow2 a + -(Q.ofNat 3 * pow2 b) + -pow2 (a + 1) =
                  (pow2 a + -(Q.ofNat 3 * pow2 b)) + (pow2 (a + 1) + -pow2 (a + 1)) by ac_rfl,
                Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg]
          rw [hre, Q.sub_nonneg]; exact h3b_lt.1)
      (by -- 3*2^a - 3*2^b < 3*2^a < 4*2^a = 2^(a+2)
          have hlt1 : Q.ofNat 3 * pow2 a - Q.ofNat 3 * pow2 b < Q.ofNat 3 * pow2 a := by
            rw [← Q.sub_pos, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
                Q.add_comm (-(Q.ofNat 3 * pow2 a)) _, ← Q.add_assoc, Q.add_comm (Q.ofNat 3 * pow2 a) _,
                Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
            exact Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 3)) (pow2_pos b)
          have hlt2 : Q.ofNat 3 * pow2 a < pow2 ((a + 1) + 1) := by
            have h4 : pow2 ((a + 1) + 1) = Q.ofNat 4 * pow2 a := by
              have : Q.ofNat 4 = pow2 2 := rfl
              rw [this, ← pow2_add]; congr 1; omega
            rw [h4]
            exact Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 3 < 4)) (pow2_pos a)
          exact Q.lt_trans hlt1 hlt2)
      heq
  rw [hf2v, hf3v]
  unfold fadd
  have h4v : (Q.ofNat 3 * pow2 a - Q.ofNat 3 * pow2 b) + v = pow2 (a + 2) - pow2 (b + 2) := by
    have h31 : Q.ofNat 3 + 1 = pow2 2 := by
      change Q.ofNat 3 + 1 = Q.ofNat 4
      apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
    calc (Q.ofNat 3 * pow2 a - Q.ofNat 3 * pow2 b) + (pow2 a - pow2 b)
        = (Q.ofNat 3 * pow2 a + pow2 a) - (Q.ofNat 3 * pow2 b + pow2 b) := Q.sub_add_sub _ _ _ _
      _ = (Q.ofNat 3 + 1) * pow2 a - (Q.ofNat 3 + 1) * pow2 b := by
            rw [Q.right_distrib, Q.right_distrib, Q.one_mul, Q.one_mul]
      _ = pow2 (a + 2) - pow2 (b + 2) := by
            rw [h31, ← pow2_add, ← pow2_add, show (2 : Int) + a = a + 2 by omega, show (2 : Int) + b = b + 2 by omega]
  rw [h4v]
  exact fl_pow2_sub_pow2_exact (by omega) (by omega)

/-- Exact Lanczos trace for the well-conditioned family `ε = 2^(-s) + 2^(-(p+2))` (`p ≥ 8`, `2s ≥ p + 2`, `s ≤ p - 3`). -/
private theorem thm2_lanczos_all (p s : Nat) (hp : 8 ≤ p) (hs_lo : p + 2 ≤ 2 * s) (hs_hi : s ≤ p - 3) :
    let eps : Q := pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    let q1v : Vec4 := ⟨pow2 (-1), pow2 (-1), pow2 (-1), pow2 (-1)⟩
    let q2v : Vec4 := ⟨pow2 (-1), -pow2 (-1), pow2 (-1), -pow2 (-1)⟩
    let aVal : Q := pow2 (-1) + pow2 (-((s : Int) + 1))
    let bVal : Q := pow2 (-1) - pow2 (-((s : Int) + 1))
    let target : Lanczos2Out := ⟨pow2 1, q1v, aVal, bVal, q2v, aVal, 0⟩
    lanczosStd2 p d b = target ∧ lanczosPaige2 p d b = target ∧ lanczosReorth2 p d b = target := by
  intro eps d b q1v q2v aVal bVal target
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have hp4 : 4 ≤ p := by omega
  have hs5 : 5 ≤ s := by omega
  have h1 : (1 : Q) = pow2 0 := Q.one_eq_pow2_zero
  have hfl0 : fl p 0 = 0 := fl_zero p
  have hflp : ∀ e : Int, fl p (pow2 e) = pow2 e := fun e => fl_pow2 hp1 e
  have hmul_p : ∀ a b : Int, fmul p (pow2 a) (pow2 b) = pow2 (a + b) := fun a b => by
    unfold fmul; rw [← pow2_add, hflp]
  have hdiv_p : ∀ a b : Int, fdiv p (pow2 a) (pow2 b) = pow2 (a - b) := fun a b => by
    unfold fdiv; rw [Q.div_eq_mul_inv, ← pow2_sub, hflp]
  have hbnorm : fnorm4 p b = pow2 1 := by
    unfold fnorm4 fdot4; simp only [b, h1, hmul_p]
    rw [show (0 : Int) + 0 = 2 * 0 by omega, fdot4_same_pow2 hp2 0,
        show 2 * (0 : Int) + 2 = 2 * 1 by omega, fsqrt_pow2_even hp1 1]
  have hq1_val : fscaleDiv4 p b (pow2 1) = q1v := by
    unfold fscaleDiv4; simp only [b, q1v, h1, hdiv_p, show (0 : Int) - 1 = -1 by omega]
  let halfEps : Q := pow2 (-((s : Int) + 1)) + pow2 (-((p : Int) + 3))
  let qtrEps : Q := pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 4))
  have h_eps_half : fmul p eps (pow2 (-1)) = halfEps := by
    unfold fmul; dsimp only [eps, halfEps]
    rw [Q.right_distrib, ← pow2_add, ← pow2_add,
        show -(s : Int) + -1 = -((s : Int) + 1) by omega,
        show -((p : Int) + 2) + -1 = -((p : Int) + 3) by omega]
    exact fl_pow2_add_pow2_exact (by omega) (by omega)
  have h_half_qtr : fmul p (pow2 (-1)) halfEps = qtrEps := by
    unfold fmul; dsimp only [halfEps, qtrEps]
    rw [Q.left_distrib, ← pow2_add, ← pow2_add,
        show (-1 : Int) + -((s : Int) + 1) = -((s : Int) + 2) by omega,
        show (-1 : Int) + -((p : Int) + 3) = -((p : Int) + 4) by omega]
    exact fl_pow2_add_pow2_exact (by omega) (by omega)
  have hAq1 : fmatvecDiag4 p d q1v = ⟨pow2 (-1), halfEps, pow2 (-1), halfEps⟩ := by
    unfold fmatvecDiag4; simp only [d, q1v, h1, hmul_p, h_eps_half, show (0 : Int) + -1 = -1 by omega]
  have halpha1 : fdot4 p q1v (fmatvecDiag4 p d q1v) = aVal := by
    rw [hAq1]; unfold fdot4; simp only [q1v, hmul_p, h_half_qtr, show (-1 : Int) + -1 = -2 by omega]
    have hs1 : fadd p (pow2 (-2)) qtrEps = pow2 (-2) + pow2 (-((s : Int) + 2)) := by
      unfold fadd; dsimp only [qtrEps]; rw [← Q.add_assoc]
      apply fl_pow2_add_pow2_pert (by omega) (by omega) (pow2_pos _).1 (pow2_lt_pow2 (by omega))
      have h1 : pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 4)) < pow2 (-2) := by
        have ha : pow2 (-((s : Int) + 2)) < pow2 (-3) := pow2_lt_pow2 (by omega)
        have hb : pow2 (-((p : Int) + 4)) < pow2 (-3) := pow2_lt_pow2 (by omega)
        have hc := Q.add_lt_add_right ha (pow2 (-((p : Int) + 4)))
        have hd := Q.add_lt_add_left hb (pow2 (-3))
        have he := Q.lt_trans hc hd
        rw [Q.half_add_half, ← pow2_succ, show (-3 : Int) + 1 = -2 by omega] at he; exact he
      rw [Q.add_assoc]
      have := Q.add_lt_add_left h1 (pow2 (-2))
      rw [Q.half_add_half, ← pow2_succ] at this; exact this
    have hs2 : fadd p (pow2 (-2) + pow2 (-((s : Int) + 2))) (pow2 (-2)) = pow2 (-1) + pow2 (-((s : Int) + 2)) := by
      unfold fadd
      have hre : (pow2 (-2) + pow2 (-((s : Int) + 2))) + pow2 (-2) = pow2 (-1) + pow2 (-((s : Int) + 2)) := by
        rw [Q.add_comm (pow2 (-2)) _, Q.add_assoc, Q.half_add_half, ← pow2_succ,
            show (-2 : Int) + 1 = -1 by omega, Q.add_comm]
      rw [hre]; exact fl_pow2_add_pow2_exact (by omega) (by omega)
    have hs3 : fadd p (pow2 (-1) + pow2 (-((s : Int) + 2))) qtrEps = aVal := by
      unfold fadd; dsimp only [qtrEps, aVal]
      have hre : (pow2 (-1) + pow2 (-((s : Int) + 2))) + (pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 4))) =
          pow2 (-1) + pow2 (-((s : Int) + 1)) + pow2 (-((p : Int) + 4)) := by
        rw [Q.add_assoc (pow2 (-1)), ← Q.add_assoc (pow2 (-((s : Int) + 2))), Q.half_add_half,
            ← pow2_succ, show -((s : Int) + 2) + 1 = -((s : Int) + 1) by omega, ← Q.add_assoc]
      rw [hre]
      apply fl_pow2_add_pow2_pert (by omega) (by omega) (pow2_pos _).1 (pow2_lt_pow2 (by omega))
      have h1 : pow2 (-((s : Int) + 1)) + pow2 (-((p : Int) + 4)) < pow2 (-1) := by
        have ha : pow2 (-((s : Int) + 1)) < pow2 (-2) := pow2_lt_pow2 (by omega)
        have hb : pow2 (-((p : Int) + 4)) < pow2 (-2) := pow2_lt_pow2 (by omega)
        have he := Q.lt_trans (Q.add_lt_add_right ha _) (Q.add_lt_add_left hb _)
        rw [Q.half_add_half, ← pow2_succ, show (-2 : Int) + 1 = -1 by omega] at he; exact he
      rw [Q.add_assoc]
      have := Q.add_lt_add_left h1 (pow2 (-1))
      rw [Q.half_add_half, ← pow2_succ] at this; exact this
    rw [hs1, hs2, hs3]
  let cVal : Q := pow2 (-2) - pow2 (-((s : Int) + 2))
  have h_aVal_half : fmul p aVal (pow2 (-1)) = pow2 (-2) + pow2 (-((s : Int) + 2)) := by
    unfold fmul; dsimp only [aVal]
    rw [Q.right_distrib, ← pow2_add, ← pow2_add,
        show (-1 : Int) + -1 = -2 by omega, show -((s : Int) + 1) + -1 = -((s : Int) + 2) by omega]
    exact fl_pow2_add_pow2_exact (by omega) (by omega)
  have h_cVal_sub_tie : fl p (cVal - pow2 (-((p : Int) + 3))) = cVal := by
    dsimp only [cVal]
    apply fl_pow2_sub_pow2_sub_tie hp2 (by omega) (by omega) (pow2_pos _).1 (pow2_le_pow2 (by omega))
    -- 2^(-3) ≤ 2^(-2) - 2^(-(s+2)) - 2^(-(p+3)), i.e., 2^(-(s+2)) + 2^(-(p+3)) ≤ 2^(-3)
    have hsum_le : pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 3)) ≤ pow2 (-3) := by
      have ha : pow2 (-((s : Int) + 2)) ≤ pow2 (-4) := pow2_le_pow2 (by omega)
      have hb : pow2 (-((p : Int) + 3)) ≤ pow2 (-4) := pow2_le_pow2 (by omega)
      have hc := Q.add_le_add ha hb
      rw [Q.half_add_half, ← pow2_succ, show (-4 : Int) + 1 = -3 by omega] at hc; exact hc
    have h1 := Q.add_le_add_left (Q.neg_le_neg hsum_le) (pow2 (-2))
    rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg, Q.sub_eq_add_neg (pow2 (-2)) (_ + _), Q.neg_add,
        ← Q.add_assoc, ← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h1
    have hhalf : pow2 (-2) - pow2 (-3) = pow2 (-3) := by
      rw [← pow2_pred_two (-2), show (-2 : Int) - 1 = -3 by omega, ← Q.half_add_half,
          Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hhalf] at h1; exact h1
  have hw1 : fsubAxpy4 p aVal q1v (fmatvecDiag4 p d q1v) = ⟨cVal, -cVal, cVal, -cVal⟩ := by
    rw [hAq1]; unfold fsubAxpy4; simp only [q1v, h_aVal_half]
    have hs1 : fsub p (pow2 (-1)) (pow2 (-2) + pow2 (-((s : Int) + 2))) = cVal := by
      unfold fsub; dsimp only [cVal]
      have hre : pow2 (-1) - (pow2 (-2) + pow2 (-((s : Int) + 2))) = pow2 (-2) - pow2 (-((s : Int) + 2)) := by
        rw [← pow2_pred_two (-1), show (-1 : Int) - 1 = -2 by omega, ← Q.half_add_half,
            Q.sub_eq_add_neg, Q.neg_add, ← Q.add_assoc, Q.add_assoc (pow2 (-2)),
            Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg]
      rw [hre]; exact fl_pow2_sub_pow2_exact (by omega) (by omega)
    have hs2 : fsub p halfEps (pow2 (-2) + pow2 (-((s : Int) + 2))) = -cVal := by
      unfold fsub; dsimp only [halfEps, cVal]
      have hre : (pow2 (-((s : Int) + 1)) + pow2 (-((p : Int) + 3))) - (pow2 (-2) + pow2 (-((s : Int) + 2))) =
          -((pow2 (-2) - pow2 (-((s : Int) + 2))) - pow2 (-((p : Int) + 3))) := by
        have h2s : pow2 (-((s : Int) + 1)) = pow2 (-((s : Int) + 2)) + pow2 (-((s : Int) + 2)) := by
          rw [Q.half_add_half, ← pow2_succ, show -((s : Int) + 2) + 1 = -((s : Int) + 1) by omega]
        rw [h2s, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_add,
            Q.neg_add, Q.neg_neg, Q.neg_neg]
        calc pow2 (-((s : Int) + 2)) + pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 3)) +
              (-pow2 (-2) + -pow2 (-((s : Int) + 2)))
            = (-pow2 (-2) + pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 3))) +
              (pow2 (-((s : Int) + 2)) + -pow2 (-((s : Int) + 2))) := by ac_rfl
          _ = -pow2 (-2) + pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 3)) := by
              rw [Q.add_neg_cancel, Q.add_zero]
      rw [hre, fl_neg]; exact congrArg Neg.neg h_cVal_sub_tie
    rw [hs1, hs2]
  have h_cVal_sq : fmul p cVal cVal = pow2 (-4) - pow2 (-((s : Int) + 3)) := by
    unfold fmul; dsimp only [cVal]
    have hsq : (pow2 (-2) - pow2 (-((s : Int) + 2))) * (pow2 (-2) - pow2 (-((s : Int) + 2))) =
        (pow2 (-4) - pow2 (-((s : Int) + 3))) + pow2 (-(2 * (s : Int) + 4)) := by
      rw [Q.sub_sq_eq, ← pow2_add, ← pow2_add, Q.mul_assoc, ← pow2_add, ← pow2_succ,
          show (-2 : Int) + -2 = -4 by omega,
          show (-2 : Int) + -((s : Int) + 2) + 1 = -((s : Int) + 3) by omega,
          show -((s : Int) + 2) + -((s : Int) + 2) = -(2 * (s : Int) + 4) by omega]
    rw [hsq]
    apply fl_pow2_sub_pow2_add_pert (by omega) (by omega) (pow2_pos _).1 (pow2_lt_pow2 (by omega))
    rw [← Q.sub_pos]
    have hre : pow2 (-4) - (pow2 (-4) - pow2 (-((s : Int) + 3)) + pow2 (-(2 * (s : Int) + 4))) =
        pow2 (-((s : Int) + 3)) - pow2 (-(2 * (s : Int) + 4)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_add, Q.neg_neg,
          ← Q.add_assoc, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, ← Q.sub_eq_add_neg]
    rw [hre, Q.sub_pos]; exact pow2_lt_pow2 (by omega)
  have hbeta1 : fnorm4 p ⟨cVal, -cVal, cVal, -cVal⟩ = bVal := by
    unfold fnorm4 fdot4
    have hnsq : fmul p (-cVal) (-cVal) = fmul p cVal cVal := by
      unfold fmul; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
    rw [hnsq, h_cVal_sq, fadd4_sub_pow2 hp4 (by omega) (by omega),
        show (-4 : Int) + 2 = -2 by omega, show -((s : Int) + 3) + 2 = -((s : Int) + 1) by omega]
    -- fsqrt p (2^(-2) - 2^(-(s+1))) = 2^(-1) - 2^(-(s+1))
    let k : Nat := (-((s : Int) + 1) - ((-2 : Int) - ((p : Int) - 1))).toNat
    have hk_le : 2 ^ k ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    let m : Nat := 2 ^ p - 2 ^ k
    have hm_add : m + 2 ^ k = 2 ^ p := Nat.sub_add_cancel hk_le
    have hbVal_eq : bVal = Q.ofNat m * pow2 ((-2 : Int) - ((p : Int) - 1)) := by
      dsimp only [bVal]
      have h1 : Q.ofNat m * pow2 ((-2 : Int) - ((p : Int) - 1)) + pow2 (-((s : Int) + 1)) = pow2 (-1) := by
        have hb_eq : pow2 (-((s : Int) + 1)) = Q.ofNat (2 ^ k) * pow2 ((-2 : Int) - ((p : Int) - 1)) := by
          change pow2 (-((s : Int) + 1)) = pow2Nat k * pow2 ((-2 : Int) - ((p : Int) - 1))
          rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
        rw [hb_eq, ← Q.right_distrib, ← Q.ofNat_add, hm_add]
        change pow2Nat p * pow2 ((-2 : Int) - ((p : Int) - 1)) = pow2 (-1)
        rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
      have h2 := congrArg (fun z => z - pow2 (-((s : Int) + 1))) h1
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
      exact h2.symm
    rw [hbVal_eq]
    apply fsqrt_pos_strict (e := -2) (m := m)
    · -- 2^(-4) ≤ 2^(-2) - 2^(-(s+1))
      rw [show 2 * (-2 : Int) = -4 by omega]
      have h1 : pow2 (-((s : Int) + 1)) < pow2 (-3) := pow2_lt_pow2 (by omega)
      have h2 := Q.add_lt_add_left (Q.neg_lt_neg h1) (pow2 (-2))
      rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h2
      have hhalf : pow2 (-2) - pow2 (-3) = pow2 (-3) := by
        rw [← pow2_pred_two (-2), show (-2 : Int) - 1 = -3 by omega, ← Q.half_add_half,
            Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [hhalf] at h2
      exact Q.le_trans (pow2_le_pow2 (by omega)) h2.1
    · -- 2^(-2) - 2^(-(s+1)) < 2^(-2)
      rw [show 2 * (-2 : Int) + 2 = -2 by omega, ← Q.sub_pos, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.neg_add, Q.neg_neg, Q.add_comm (-(pow2 (-2))) _, ← Q.add_assoc,
          Q.add_comm (pow2 (-2)) _, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      exact pow2_pos _
    · -- (bVal - h)^2 < 2^(-2) - 2^(-(s+1))
      intro _; rw [← hbVal_eq]
      let h := pow2 ((-2 : Int) - (p : Int))
      have hb_sq : bVal * bVal = (pow2 (-2) - pow2 (-((s : Int) + 1))) + pow2 (-(2 * (s : Int) + 2)) := by
        dsimp only [bVal]
        rw [Q.sub_sq_eq, ← pow2_add, ← pow2_add, Q.mul_assoc, ← pow2_add, ← pow2_succ,
            show (-1 : Int) + -1 = -2 by omega,
            show (-1 : Int) + -((s : Int) + 1) + 1 = -((s : Int) + 1) by omega,
            show -((s : Int) + 1) + -((s : Int) + 1) = -(2 * (s : Int) + 2) by omega]
      have hexp : (bVal - h) * (bVal - h) = (pow2 (-2) - pow2 (-((s : Int) + 1))) +
          ((pow2 (-(2 * (s : Int) + 2)) + h * h) - 2 * bVal * h) := by
        rw [Q.sub_sq_eq, hb_sq, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        ac_rfl
      rw [hexp]
      -- Show pow2(-(2s+2)) + h*h < 2 * bVal * h
      have hlt : pow2 (-(2 * (s : Int) + 2)) + h * h < 2 * bVal * h := by
        have hb_ge : pow2 (-2) ≤ bVal := by
          dsimp only [bVal]
          have h1 := Q.add_lt_add_left (Q.neg_lt_neg (pow2_lt_pow2 (show -((s : Int) + 1) < -2 by omega))) (pow2 (-1))
          rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h1
          have hhalf : pow2 (-1) - pow2 (-2) = pow2 (-2) := by
            rw [← pow2_pred_two (-1), show (-1 : Int) - 1 = -2 by omega, ← Q.half_add_half,
                Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
          rw [hhalf] at h1; exact h1.1
        have h2bh_ge : pow2 (-((p : Int) + 3)) ≤ 2 * bVal * h := by
          have h1 : 2 * pow2 (-2) * h = pow2 (-((p : Int) + 3)) := by
            rw [← pow2_succ, show (-2 : Int) + 1 = -1 by omega]
            show pow2 (-1) * pow2 ((-2 : Int) - (p : Int)) = pow2 (-((p : Int) + 3))
            rw [← pow2_add]; congr 1; omega
          rw [← h1]
          exact Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_left hb_ge (Q.ofNat_le.mpr (Nat.zero_le _))) (pow2_pos _).1
        have hs_lt : pow2 (-(2 * (s : Int) + 2)) ≤ pow2 (-((p : Int) + 4)) := pow2_le_pow2 (by omega)
        have hhh_lt : h * h < pow2 (-((p : Int) + 4)) := by
          show pow2 ((-2 : Int) - (p : Int)) * pow2 ((-2 : Int) - (p : Int)) < pow2 (-((p : Int) + 4))
          rw [← pow2_add]; exact pow2_lt_pow2 (by omega)
        have hsum_lt : pow2 (-(2 * (s : Int) + 2)) + h * h < pow2 (-((p : Int) + 3)) := by
          have := Q.lt_of_le_of_lt (Q.add_le_add_right hs_lt (h * h)) (Q.add_lt_add_left hhh_lt (pow2 (-((p : Int) + 4))))
          rw [Q.half_add_half, ← pow2_succ, show -((p : Int) + 4) + 1 = -((p : Int) + 3) by omega] at this
          exact this
        exact Q.lt_of_lt_of_le hsum_lt h2bh_ge
      have hneg : (pow2 (-(2 * (s : Int) + 2)) + h * h) - 2 * bVal * h < 0 := by
        have := Q.add_lt_add_right hlt (-(2 * bVal * h))
        rw [Q.add_neg_cancel, ← Q.sub_eq_add_neg] at this; exact this
      have := Q.add_lt_add_left hneg (pow2 (-2) - pow2 (-((s : Int) + 1)))
      rw [Q.add_zero] at this; exact this
    · -- 2^(-2) - 2^(-(s+1)) < (bVal + h)^2
      rw [← hbVal_eq]
      let h := pow2 ((-2 : Int) - (p : Int))
      have hb_pos : 0 < bVal := Q.sub_pos.mpr (pow2_lt_pow2 (by omega))
      have hb_sq : bVal * bVal = (pow2 (-2) - pow2 (-((s : Int) + 1))) + pow2 (-(2 * (s : Int) + 2)) := by
        dsimp only [bVal]
        rw [Q.sub_sq_eq, ← pow2_add, ← pow2_add, Q.mul_assoc, ← pow2_add, ← pow2_succ,
            show (-1 : Int) + -1 = -2 by omega,
            show (-1 : Int) + -((s : Int) + 1) + 1 = -((s : Int) + 1) by omega,
            show -((s : Int) + 1) + -((s : Int) + 1) = -(2 * (s : Int) + 2) by omega]
      have h1 : pow2 (-2) - pow2 (-((s : Int) + 1)) < bVal * bVal := by
        rw [hb_sq]; have := Q.add_lt_add_left (pow2_pos (-(2 * (s : Int) + 2))) (pow2 (-2) - pow2 (-((s : Int) + 1)))
        rw [Q.add_zero] at this; exact this
      have h2 : bVal < bVal + h := by
        have := Q.add_lt_add_left (pow2_pos ((-2 : Int) - (p : Int))) bVal; rw [Q.add_zero] at this; exact this
      have h3 : bVal * bVal < (bVal + h) * (bVal + h) :=
        Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left h2.1 hb_pos.1) (Q.mul_lt_mul_of_pos_right h2 (Q.lt_trans hb_pos h2))
      exact Q.lt_trans h1 h3
  have h_cVal_div : fdiv p cVal bVal = pow2 (-1) := by
    unfold fdiv
    have hb_ne : bVal ≠ 0 := (Q.sub_pos.mpr (pow2_lt_pow2 (by omega))).2.symm
    have heq : cVal = pow2 (-1) * bVal := by
      dsimp only [cVal, bVal]
      rw [Q.mul_sub, ← pow2_add, ← pow2_add, show (-1 : Int) + -1 = -2 by omega,
          show (-1 : Int) + -((s : Int) + 1) = -((s : Int) + 2) by omega]
    rw [heq, Q.mul_div_cancel hb_ne, hflp]
  have hq2_val : fscaleDiv4 p ⟨cVal, -cVal, cVal, -cVal⟩ bVal = q2v := by
    unfold fscaleDiv4
    have hdn : fdiv p (-cVal) bVal = -pow2 (-1) := by
      unfold fdiv; rw [Q.div_eq_mul_inv, Q.neg_mul, fl_neg, ← Q.div_eq_mul_inv]
      exact congrArg Neg.neg h_cVal_div
    simp only [q2v, h_cVal_div, hdn]
  have hAq2 : fmatvecDiag4 p d q2v = ⟨pow2 (-1), -halfEps, pow2 (-1), -halfEps⟩ := by
    unfold fmatvecDiag4
    have hmn : fmul p eps (-pow2 (-1)) = -halfEps := by
      unfold fmul; rw [Q.mul_neg, fl_neg]; exact congrArg Neg.neg h_eps_half
    simp only [d, q2v, h1, hmul_p, hmn, show (0 : Int) + -1 = -1 by omega]
  have h_bVal_half : fmul p bVal (pow2 (-1)) = cVal := by
    unfold fmul; dsimp only [bVal, cVal]
    rw [Q.sub_mul, ← pow2_add, ← pow2_add, show (-1 : Int) + -1 = -2 by omega,
        show -((s : Int) + 1) + -1 = -((s : Int) + 2) by omega]
    exact fl_pow2_sub_pow2_exact (by omega) (by omega)
  have halpha2_paige : fdot4 p q2v (fmatvecDiag4 p d q2v) = aVal := by
    rw [hAq2]; unfold fdot4
    have hmn : fmul p (-pow2 (-1)) (-halfEps) = qtrEps := by
      unfold fmul; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]; exact h_half_qtr
    simp only [q2v, hmul_p, hmn, show (-1 : Int) + -1 = -2 by omega]
    -- Exact same 3 additions as halpha1
    have hsame : fdot4 p q1v (fmatvecDiag4 p d q1v) = aVal := halpha1
    rw [hAq1] at hsame; unfold fdot4 at hsame
    simp only [q1v, hmul_p, h_half_qtr, show (-1 : Int) + -1 = -2 by omega] at hsame
    exact hsame
  have hw2_zero_paige : fsubAxpy4 p bVal q1v (fsubAxpy4 p aVal q2v (fmatvecDiag4 p d q2v)) = ⟨0, 0, 0, 0⟩ := by
    rw [hAq2]; unfold fsubAxpy4
    have hmn : fmul p aVal (-pow2 (-1)) = -(pow2 (-2) + pow2 (-((s : Int) + 2))) := by
      unfold fmul; rw [Q.mul_neg, fl_neg]; exact congrArg Neg.neg h_aVal_half
    simp only [q1v, q2v, h_aVal_half, hmn, h_bVal_half]
    have hs1 : fsub p (pow2 (-1)) (pow2 (-2) + pow2 (-((s : Int) + 2))) = cVal := by
      unfold fsub; dsimp only [cVal]
      have hre : pow2 (-1) - (pow2 (-2) + pow2 (-((s : Int) + 2))) = pow2 (-2) - pow2 (-((s : Int) + 2)) := by
        rw [← pow2_pred_two (-1), show (-1 : Int) - 1 = -2 by omega, ← Q.half_add_half,
            Q.sub_eq_add_neg, Q.neg_add, ← Q.add_assoc, Q.add_assoc (pow2 (-2)),
            Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg]
      rw [hre]; exact fl_pow2_sub_pow2_exact (by omega) (by omega)
    have hs2 : fsub p (-halfEps) (-(pow2 (-2) + pow2 (-((s : Int) + 2)))) = cVal := by
      unfold fsub
      have hre : -halfEps - -(pow2 (-2) + pow2 (-((s : Int) + 2))) =
          -(halfEps - (pow2 (-2) + pow2 (-((s : Int) + 2)))) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_neg, Q.neg_add halfEps, Q.neg_neg]
      rw [hre, fl_neg]
      have hprev : fl p (halfEps - (pow2 (-2) + pow2 (-((s : Int) + 2)))) = -cVal := by
        dsimp only [halfEps, cVal]
        have hre2 : (pow2 (-((s : Int) + 1)) + pow2 (-((p : Int) + 3))) - (pow2 (-2) + pow2 (-((s : Int) + 2))) =
            -((pow2 (-2) - pow2 (-((s : Int) + 2))) - pow2 (-((p : Int) + 3))) := by
          have h2s : pow2 (-((s : Int) + 1)) = pow2 (-((s : Int) + 2)) + pow2 (-((s : Int) + 2)) := by
            rw [Q.half_add_half, ← pow2_succ, show -((s : Int) + 2) + 1 = -((s : Int) + 1) by omega]
          rw [h2s, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_add,
              Q.neg_add, Q.neg_neg, Q.neg_neg]
          calc pow2 (-((s : Int) + 2)) + pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 3)) +
                (-pow2 (-2) + -pow2 (-((s : Int) + 2)))
              = (-pow2 (-2) + pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 3))) +
                (pow2 (-((s : Int) + 2)) + -pow2 (-((s : Int) + 2))) := by ac_rfl
            _ = -pow2 (-2) + pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 3)) := by
                rw [Q.add_neg_cancel, Q.add_zero]
        rw [hre2, fl_neg]; exact congrArg Neg.neg h_cVal_sub_tie
      rw [hprev, Q.neg_neg]
    have hs3 : fsub p cVal cVal = 0 := by unfold fsub; rw [Q.sub_self, hfl0]
    rw [hs1, hs2, hs3]
  -- Standard 3-term Lanczos step 2
  let dVal : Q := pow2 (-2) + pow2 (-((s : Int) + 2))
  have hw2a_std : fsubAxpy4 p bVal q1v (fmatvecDiag4 p d q2v) = ⟨dVal, -dVal, dVal, -dVal⟩ := by
    rw [hAq2]; unfold fsubAxpy4; simp only [q1v, h_bVal_half]
    have hs1 : fsub p (pow2 (-1)) cVal = dVal := by
      unfold fsub; dsimp only [cVal, dVal]
      have hre : pow2 (-1) - (pow2 (-2) - pow2 (-((s : Int) + 2))) = pow2 (-2) + pow2 (-((s : Int) + 2)) := by
        rw [← pow2_pred_two (-1), show (-1 : Int) - 1 = -2 by omega, ← Q.half_add_half,
            Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, ← Q.add_assoc,
            Q.add_assoc (pow2 (-2)), Q.add_neg_cancel, Q.add_zero]
      rw [hre]; exact fl_pow2_add_pow2_exact (by omega) (by omega)
    have hs2 : fsub p (-halfEps) cVal = -dVal := by
      unfold fsub; dsimp only [halfEps, cVal, dVal]
      have hre : -(pow2 (-((s : Int) + 1)) + pow2 (-((p : Int) + 3))) - (pow2 (-2) - pow2 (-((s : Int) + 2))) =
          -(pow2 (-2) + pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 3))) := by
        have h2s : pow2 (-((s : Int) + 1)) = pow2 (-((s : Int) + 2)) + pow2 (-((s : Int) + 2)) := by
          rw [Q.half_add_half, ← pow2_succ, show -((s : Int) + 2) + 1 = -((s : Int) + 1) by omega]
        rw [h2s, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_add, Q.neg_add, Q.neg_add, Q.neg_add, Q.neg_neg]
        calc (-pow2 (-((s : Int) + 2)) + -pow2 (-((s : Int) + 2)) + -pow2 (-((p : Int) + 3))) +
              (-pow2 (-2) + pow2 (-((s : Int) + 2)))
            = (-pow2 (-2) + -pow2 (-((s : Int) + 2)) + -pow2 (-((p : Int) + 3))) +
              (pow2 (-((s : Int) + 2)) + -pow2 (-((s : Int) + 2))) := by ac_rfl
          _ = -pow2 (-2) + -pow2 (-((s : Int) + 2)) + -pow2 (-((p : Int) + 3)) := by
              rw [Q.add_neg_cancel, Q.add_zero]
      rw [hre, fl_neg]
      apply congrArg Neg.neg
      apply fl_pow2_add_pow2_pert (by omega) (by omega) (pow2_pos _).1 (pow2_lt_pow2 (by omega))
      have h1 : pow2 (-((s : Int) + 2)) + pow2 (-((p : Int) + 3)) < pow2 (-2) := by
        have ha : pow2 (-((s : Int) + 2)) < pow2 (-3) := pow2_lt_pow2 (by omega)
        have hb : pow2 (-((p : Int) + 3)) < pow2 (-3) := pow2_lt_pow2 (by omega)
        have he := Q.lt_trans (Q.add_lt_add_right ha _) (Q.add_lt_add_left hb _)
        rw [Q.half_add_half, ← pow2_succ, show (-3 : Int) + 1 = -2 by omega] at he; exact he
      rw [Q.add_assoc]
      have := Q.add_lt_add_left h1 (pow2 (-2))
      rw [Q.half_add_half, ← pow2_succ] at this; exact this
    rw [hs1, hs2]
  have halpha2_std : fdot4 p q2v ⟨dVal, -dVal, dVal, -dVal⟩ = aVal := by
    unfold fdot4
    have hmul_d : fmul p (pow2 (-1)) dVal = pow2 (-3) + pow2 (-((s : Int) + 3)) := by
      unfold fmul; dsimp only [dVal]
      rw [Q.left_distrib, ← pow2_add, ← pow2_add, show (-1 : Int) + -2 = -3 by omega,
          show (-1 : Int) + -((s : Int) + 2) = -((s : Int) + 3) by omega]
      exact fl_pow2_add_pow2_exact (by omega) (by omega)
    have hmul_dn : fmul p (-pow2 (-1)) (-dVal) = pow2 (-3) + pow2 (-((s : Int) + 3)) := by
      unfold fmul; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]; exact hmul_d
    simp only [q2v, hmul_d, hmul_dn]
    let t := pow2 (-3) + pow2 (-((s : Int) + 3))
    have h2t : fadd p t t = pow2 (-2) + pow2 (-((s : Int) + 2)) := by
      unfold fadd; dsimp only [t]
      rw [Q.half_add_half, Q.left_distrib, ← pow2_succ, ← pow2_succ,
          show (-3 : Int) + 1 = -2 by omega, show -((s : Int) + 3) + 1 = -((s : Int) + 2) by omega]
      exact fl_pow2_add_pow2_exact (by omega) (by omega)
    have h3t : fadd p (pow2 (-2) + pow2 (-((s : Int) + 2))) t = Q.ofNat 3 * pow2 (-3) + Q.ofNat 3 * pow2 (-((s : Int) + 3)) := by
      unfold fadd; dsimp only [t]
      have hsum : (pow2 (-2) + pow2 (-((s : Int) + 2))) + (pow2 (-3) + pow2 (-((s : Int) + 3))) =
          Q.ofNat 3 * pow2 (-3) + Q.ofNat 3 * pow2 (-((s : Int) + 3)) := by
        have h3 : Q.ofNat 3 = (2 : Q) + 1 := by
          apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
        rw [h3, Q.right_distrib, Q.right_distrib, Q.one_mul, Q.one_mul,
            ← pow2_succ, ← pow2_succ, show (-3 : Int) + 1 = -2 by omega,
            show -((s : Int) + 3) + 1 = -((s : Int) + 2) by omega]
        ac_rfl
      rw [hsum]
      let ka : Nat := ((-3 : Int) - ((-2 : Int) - ((p : Int) - 1))).toNat
      let kb : Nat := (-((s : Int) + 3) - ((-2 : Int) - ((p : Int) - 1))).toNat
      let m : Nat := 3 * 2 ^ ka + 3 * 2 ^ kb
      have heq : Q.ofNat 3 * pow2 (-3) + Q.ofNat 3 * pow2 (-((s : Int) + 3)) =
          Q.ofNat m * pow2 ((-2 : Int) - ((p : Int) - 1)) := by
        have ha_eq : pow2 (-3) = Q.ofNat (2 ^ ka) * pow2 ((-2 : Int) - ((p : Int) - 1)) := by
          change pow2 (-3) = pow2Nat ka * pow2 ((-2 : Int) - ((p : Int) - 1))
          rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
        have hb_eq : pow2 (-((s : Int) + 3)) = Q.ofNat (2 ^ kb) * pow2 ((-2 : Int) - ((p : Int) - 1)) := by
          change pow2 (-((s : Int) + 3)) = pow2Nat kb * pow2 ((-2 : Int) - ((p : Int) - 1))
          rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
        rw [ha_eq, hb_eq, ← Q.mul_assoc, ← Q.mul_assoc, ← Q.ofNat_mul, ← Q.ofNat_mul,
            ← Q.right_distrib, ← Q.ofNat_add]
      exact fl_pos_exact (e := -2) (m := m)
        (by have h1 : pow2 (-2) ≤ Q.ofNat 3 * pow2 (-3) := by
              rw [← pow2_pred_two (-2), show (-2 : Int) - 1 = -3 by omega]
              exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 2 ≤ 3)) (pow2_pos _).1
            have hnn : (0 : Q) ≤ Q.ofNat 3 * pow2 (-((s : Int) + 3)) :=
              Q.mul_nonneg (Q.ofNat_le.mpr (Nat.zero_le _)) (pow2_pos _).1
            have h2 := Q.add_le_add_left hnn (Q.ofNat 3 * pow2 (-3))
            rw [Q.add_zero] at h2; exact Q.le_trans h1 h2)
        (by rw [show (-2 : Int) + 1 = -1 by omega]
            have h3b_lt : Q.ofNat 3 * pow2 (-((s : Int) + 3)) < pow2 (-3) := by
              have h8 : pow2 (-3) = Q.ofNat 8 * pow2 (-6) := by
                have : Q.ofNat 8 = pow2 3 := rfl
                rw [this, ← pow2_add]; congr 1
              rw [h8]
              exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (pow2_le_pow2 (by omega)) (Q.ofNat_le.mpr (Nat.zero_le _)))
                (Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 3 < 8)) (pow2_pos _))
            have h4 : Q.ofNat 3 * pow2 (-3) + pow2 (-3) = pow2 (-1) := by
              have h31 : Q.ofNat 3 + 1 = pow2 2 := by
                change Q.ofNat 3 + 1 = Q.ofNat 4
                apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
              calc Q.ofNat 3 * pow2 (-3) + pow2 (-3)
                  = (Q.ofNat 3 + 1) * pow2 (-3) := by rw [Q.right_distrib, Q.one_mul]
                _ = pow2 2 * pow2 (-3) := by rw [h31]
                _ = pow2 (-1) := by rw [← pow2_add]; congr 1
            rw [← h4]; exact Q.add_lt_add_left h3b_lt _)
        heq
    rw [h2t, h3t]
    unfold fadd; dsimp only [t, aVal]
    have h4t : (Q.ofNat 3 * pow2 (-3) + Q.ofNat 3 * pow2 (-((s : Int) + 3))) +
        (pow2 (-3) + pow2 (-((s : Int) + 3))) = pow2 (-1) + pow2 (-((s : Int) + 1)) := by
      have h31 : Q.ofNat 3 + 1 = pow2 2 := by
        change Q.ofNat 3 + 1 = Q.ofNat 4
        apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      calc (Q.ofNat 3 * pow2 (-3) + Q.ofNat 3 * pow2 (-((s : Int) + 3))) +
            (pow2 (-3) + pow2 (-((s : Int) + 3)))
          = (Q.ofNat 3 * pow2 (-3) + pow2 (-3)) +
            (Q.ofNat 3 * pow2 (-((s : Int) + 3)) + pow2 (-((s : Int) + 3))) := by ac_rfl
        _ = (Q.ofNat 3 + 1) * pow2 (-3) + (Q.ofNat 3 + 1) * pow2 (-((s : Int) + 3)) := by
              rw [Q.right_distrib, Q.right_distrib, Q.one_mul, Q.one_mul]
        _ = pow2 (-1) + pow2 (-((s : Int) + 1)) := by
              rw [h31, ← pow2_add, ← pow2_add, show (2 : Int) + -3 = -1 by omega,
                  show (2 : Int) + -((s : Int) + 3) = -((s : Int) + 1) by omega]
    rw [h4t]; exact fl_pow2_add_pow2_exact (by omega) (by omega)
  have hw2_zero_std : fsubAxpy4 p aVal q2v ⟨dVal, -dVal, dVal, -dVal⟩ = ⟨0, 0, 0, 0⟩ := by
    unfold fsubAxpy4
    have hmn : fmul p aVal (-pow2 (-1)) = -dVal := by
      unfold fmul; rw [Q.mul_neg, fl_neg]; exact congrArg Neg.neg h_aVal_half
    simp only [q2v, h_aVal_half, hmn]
    have hs : ∀ a : Q, fsub p a a = 0 := fun a => by unfold fsub; rw [Q.sub_self, hfl0]
    rw [hs, hs]
  have hnorm_zero : fnorm4 p ⟨0, 0, 0, 0⟩ = 0 := by
    unfold fnorm4 fdot4 fmul fadd; dsimp only
    rw [Q.zero_mul, hfl0, Q.zero_add, hfl0, Q.zero_add, hfl0, Q.zero_add, hfl0, fsqrt_zero]
  have hreorth_zero : ∀ q : Vec4, fsubAxpy4 p (fdot4 p q ⟨0, 0, 0, 0⟩) q ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := fun q => by
    unfold fdot4 fsubAxpy4 fmul fadd fsub; dsimp only
    simp only [Q.mul_zero, hfl0, Q.zero_add, Q.zero_mul, Q.sub_self]
  refine ⟨?_, ?_, ?_⟩
  · unfold lanczosStd2; dsimp only
    rw [hbnorm, hq1_val, halpha1, hw1, hbeta1, hq2_val, hw2a_std, halpha2_std, hw2_zero_std, hnorm_zero]
  · unfold lanczosPaige2; dsimp only
    rw [hbnorm, hq1_val, halpha1, hw1, hbeta1, hq2_val, halpha2_paige, hw2_zero_paige, hnorm_zero]
  · unfold lanczosReorth2; dsimp only
    rw [hbnorm, hq1_val, halpha1, hw1, hbeta1, hq2_val, halpha2_paige, hw2_zero_paige,
        hreorth_zero, hreorth_zero, hnorm_zero]

/-- **Theorem 2 (Well-Conditioned Lanczos Failure for ALL `p ≥ 8`, `2s ≥ p + 2`, `s ≤ p - 3`):**
    On the strictly well-conditioned 4x4 SPD system `A = diag(1, ε, 1, ε)`, `b = (1, 1, 1, 1)` with
    `ε = 2^(-s) + 2^(-(p+2))` (an exact `p`-bit float with `κ(A) = ε⁻¹ < 2^s ≤ (1/8) u⁻¹`):
    1. ALL THREE standard Lanczos implementations (`std`, `paige`, `reorth`) terminate permanently
       at step 2 with `β_2 = 0` and produce the exact tridiagonal matrix
       `T_2 = [[1/2 + 2^(-(s+1)), 1/2 - 2^(-(s+1))], [1/2 - 2^(-(s+1)), 1/2 + 2^(-(s+1))]]`.
    2. Even when `T_2 y_2 = ‖b‖₂ e_1` is solved in **exact infinite-precision arithmetic**, the
       resulting iterate `x_2 = (1, 2^s, 1, 2^s)` suffers EXACT squared relative true residual
       `(1/32) * (2^s * u)^2 > (1/32) * (κ(A) * u)^2`.
    3. At `s = p - 3` (`κ(A) < (1/8) u⁻¹`), this is the precision-independent constant `1/2048`
       (`‖b - A x_2‖₂ / ‖b‖₂ = 1/(32√2) ≈ 0.0221`). -/
theorem theorem_well_conditioned_lanczos_all_precisions
    (p s : Nat) (hp : 8 ≤ p) (hs_lo : p + 2 ≤ 2 * s) (hs_hi : s ≤ p - 3) :
    let eps : Q := pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    let u : Q := pow2 (-(p : Int))
    let oStd := lanczosStd2 p d b
    let oPaige := lanczosPaige2 p d b
    let oReorth := lanczosReorth2 p d b
    fl p eps = eps ∧
    Q.inv eps < pow2 (s : Int) ∧
    oStd = oPaige ∧
    oPaige = oReorth ∧
    oStd.beta2 = 0 ∧
    lanczosExactSolve2 oStd = ⟨1, pow2 (s : Int), 1, pow2 (s : Int)⟩ ∧
    relResSq4 d b (lanczosExactSolve2 oStd) = pow2 (-5) * (pow2 (s : Int) * u) * (pow2 (s : Int) * u) ∧
    pow2 (-5) * (Q.inv eps * u) * (Q.inv eps * u) < relResSq4 d b (lanczosExactSolve2 oStd) := by
  intro eps d b u oStd oPaige oReorth
  have heps_exact : fl p eps = eps := fl_pow2_add_pow2_exact (by omega) (by omega)
  have heps_pos : 0 < eps := by
    have := Q.add_lt_add_left (pow2_pos (-((p : Int) + 2))) (pow2 (-(s : Int)))
    rw [Q.add_zero] at this
    exact Q.lt_trans (pow2_pos (-(s : Int))) this
  have hkappa_lt : Q.inv eps < pow2 (s : Int) := by
    have hgt : pow2 (-(s : Int)) < eps := by
      have := Q.add_lt_add_left (pow2_pos (-((p : Int) + 2))) (pow2 (-(s : Int)))
      rw [Q.add_zero] at this; exact this
    have h1 := Q.mul_lt_mul_of_pos_right hgt (pow2_pos (s : Int))
    rw [← pow2_add, show -(s : Int) + (s : Int) = 0 by omega, pow2_zero] at h1
    have h2 := Q.mul_lt_mul_of_pos_left h1 (Q.inv_pos heps_pos)
    rw [Q.mul_one, ← Q.mul_assoc, Q.inv_mul_cancel heps_pos.2.symm, Q.one_mul] at h2
    exact h2
  rcases thm2_lanczos_all p s hp hs_lo hs_hi with ⟨hoStd, hoPaige, hoReorth⟩
  have hoStd' : oStd = _ := hoStd
  have hsolve : lanczosExactSolve2 oStd = ⟨1, pow2 (s : Int), 1, pow2 (s : Int)⟩ := by
    rw [hoStd']; unfold lanczosExactSolve2 tridiagDet2; dsimp only
    let a := pow2 (-1)
    let t := pow2 (-((s : Int) + 1))
    have hdet : (a + t) * (a + t) - (a - t) * (a - t) = pow2 (-(s : Int)) := by
      rw [Q.sq_add_sub_sq_sub, Q.four_eq_pow2_two]; dsimp only [a, t]
      rw [← pow2_add, ← pow2_add]; congr 1; omega
    have hy1 : pow2 1 * (a + t) / pow2 (-(s : Int)) = pow2 (s : Int) + 1 := by
      rw [Q.div_eq_mul_inv, ← pow2_neg, Int.neg_neg, Q.left_distrib]
      dsimp only [a, t]
      rw [← pow2_add, ← pow2_add, show (1 : Int) + -1 = 0 by omega,
          show (1 : Int) + -((s : Int) + 1) = -(s : Int) by omega,
          Q.right_distrib, pow2_zero, Q.one_mul, ← pow2_add,
          show -(s : Int) + (s : Int) = 0 by omega, pow2_zero]
    have hy2 : -(pow2 1 * (a - t)) / pow2 (-(s : Int)) = -pow2 (s : Int) + 1 := by
      rw [Q.div_eq_mul_inv, ← pow2_neg, Int.neg_neg, Q.mul_sub]
      dsimp only [a, t]
      rw [← pow2_add, ← pow2_add, show (1 : Int) + -1 = 0 by omega,
          show (1 : Int) + -((s : Int) + 1) = -(s : Int) by omega,
          Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.right_distrib, pow2_zero,
          Q.neg_mul, Q.one_mul, ← pow2_add, show -(s : Int) + (s : Int) = 0 by omega, pow2_zero]
    rw [hdet, hy1, hy2]
    have hc0 : (pow2 (s : Int) + 1) * pow2 (-1) + (-pow2 (s : Int) + 1) * pow2 (-1) = 1 := by
      rw [← Q.right_distrib,
          show (pow2 (s : Int) + 1) + (-pow2 (s : Int) + 1) = (1 + 1) + (pow2 (s : Int) + -pow2 (s : Int)) by ac_rfl,
          Q.add_neg_cancel, Q.add_zero, Q.half_add_half 1, Q.mul_one, Q.two_eq_pow2_one, ← pow2_add,
          show (1 : Int) + -1 = 0 by omega, pow2_zero]
    have hc1 : (pow2 (s : Int) + 1) * pow2 (-1) + (-pow2 (s : Int) + 1) * (-pow2 (-1)) = pow2 (s : Int) := by
      rw [Q.mul_neg, ← Q.neg_mul, Q.neg_add, Q.neg_neg, ← Q.right_distrib,
          show (pow2 (s : Int) + 1) + (pow2 (s : Int) + -1) = (pow2 (s : Int) + pow2 (s : Int)) + (1 + -1) by ac_rfl,
          Q.add_neg_cancel, Q.add_zero, Q.half_add_half,
          show 2 * pow2 (s : Int) * pow2 (-1) = (2 * pow2 (-1)) * pow2 (s : Int) by ac_rfl,
          Q.two_eq_pow2_one, ← pow2_add, show (1 : Int) + -1 = 0 by omega, pow2_zero, Q.one_mul]
    rw [hc0, hc1]
  have hres : relResSq4 d b (lanczosExactSolve2 oStd) =
      pow2 (-5) * (pow2 (s : Int) * u) * (pow2 (s : Int) * u) := by
    rw [hsolve]; unfold relResSq4 trueResidual4 normSq4; simp only [d, b, eps, u]
    have hmul : (pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))) * pow2 (s : Int) =
        1 + pow2 ((s : Int) - ((p : Int) + 2)) := by
      rw [Q.right_distrib, ← pow2_add, ← pow2_add, show -(s : Int) + (s : Int) = 0 by omega,
          pow2_zero, show -((p : Int) + 2) + (s : Int) = (s : Int) - ((p : Int) + 2) by omega]
    have hsub1 : (1 : Q) - (1 + pow2 ((s : Int) - ((p : Int) + 2))) = -pow2 ((s : Int) - ((p : Int) + 2)) := by
      rw [Q.sub_eq_add_neg, Q.neg_add, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    rw [Q.one_mul, Q.sub_self, Q.zero_mul, Q.zero_add, hmul, hsub1,
        Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.add_zero, Q.half_add_half]
    have hden : (1 : Q) + 1 + 1 + 1 = pow2 2 := by
      rw [← Q.four_eq_pow2_two]; apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
    rw [hden, Q.two_eq_pow2_one, Q.div_eq_mul_inv, ← pow2_neg]
    simp only [← pow2_add]
    congr 1; omega
  have hres_gt : pow2 (-5) * (Q.inv eps * u) * (Q.inv eps * u) < relResSq4 d b (lanczosExactSolve2 oStd) := by
    rw [hres]
    have hku_lt : Q.inv eps * u < pow2 (s : Int) * u :=
      Q.mul_lt_mul_of_pos_right hkappa_lt (pow2_pos _)
    have hku_pos : 0 < Q.inv eps * u := Q.mul_pos (Q.inv_pos heps_pos) (pow2_pos _)
    have hsq_lt : (Q.inv eps * u) * (Q.inv eps * u) < (pow2 (s : Int) * u) * (pow2 (s : Int) * u) :=
      Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hku_lt.1 hku_pos.1)
        (Q.mul_lt_mul_of_pos_right hku_lt (Q.lt_trans hku_pos hku_lt))
    rw [Q.mul_assoc (pow2 (-5)), Q.mul_assoc (pow2 (-5))]
    exact Q.mul_lt_mul_of_pos_left hsq_lt (pow2_pos _)
  exact ⟨heps_exact, hkappa_lt, hoStd.trans hoPaige.symm, hoPaige.trans hoReorth.symm,
    by rw [hoStd'], hsolve, hres, hres_gt⟩

/-! ### Part 9: Theorem 3 — Well-Conditioned HS-CG `O(u)` Accuracy and `Ω(κ(A))` Separation -/

/-- Relative error consequence of `fl_rel_err` for nonnegative `x`:
    `(1 - u) * x ≤ fl p x ≤ (1 + u) * x`. -/
theorem fl_bounds_nonneg {p : Nat} {x : Q} (hx : 0 ≤ x) :
    (1 - pow2 (-(p : Int))) * x ≤ fl p x ∧ fl p x ≤ (1 + pow2 (-(p : Int))) * x := by
  have h := fl_rel_err p x
  rw [Q.abs_of_nonneg hx, Q.abs_le] at h
  constructor
  · have h1 := Q.add_le_add_right h.1 x
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-x) x, Q.add_neg_cancel, Q.add_zero] at h1
    rw [Q.sub_mul, Q.one_mul, Q.sub_eq_add_neg, Q.add_comm]
    exact h1
  · have h2 := Q.add_le_add_right h.2 x
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-x) x, Q.add_neg_cancel, Q.add_zero] at h2
    rw [Q.right_distrib, Q.one_mul, Q.add_comm]
    exact h2

/-- Relative error consequence of `fl_rel_err` for any `x`:
    `Q.abs (fl p x) ≤ (1 + u) * Q.abs x`. -/
theorem fl_abs_le {p : Nat} (x : Q) :
    Q.abs (fl p x) ≤ (1 + pow2 (-(p : Int))) * Q.abs x := by
  have h := fl_rel_err p x
  have htri : fl p x = (fl p x - x) + x := by
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-x) x, Q.add_neg_cancel, Q.add_zero]
  rw [htri]
  have h1 := Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add_right h (Q.abs x))
  rw [Q.right_distrib, Q.one_mul, Q.add_comm (Q.abs x)]; exact h1

/-- Exact step 1 of Hestenes--Stiefel CG for `p ≥ 10`, `2s ≥ p + 4`, `s ≤ p - 3`, `ε = 2^(-s) + 2^(-(p+2))`. -/
private theorem thm3_cg_step1 (p s : Nat) (hp : 10 ≤ p) (hs_lo : p + 4 ≤ 2 * s) (hs_hi : s ≤ p - 3) :
    let eps : Q := pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    let x1v : Q := pow2 1 - pow2 (1 - (s : Int))
    let r1v : Q := pow2 0 - pow2 (1 - (s : Int))
    let p1a : Q := -pow2 (1 - (s : Int))
    let p1c : Q := pow2 1 - Q.ofNat 3 * pow2 (1 - (s : Int))
    let rr1 : Q := pow2 2 - pow2 (4 - (s : Int))
    hsCG p d b 1 = ⟨⟨x1v, x1v, x1v, x1v⟩, ⟨-r1v, r1v, -r1v, r1v⟩, ⟨p1a, p1c, p1a, p1c⟩, rr1⟩ := by
  intro eps d b x1v r1v p1a p1c rr1
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have hp4 : 4 ≤ p := by omega
  have hs7 : 7 ≤ s := by omega
  have h1 : (1 : Q) = pow2 0 := Q.one_eq_pow2_zero
  have hflp : ∀ e : Int, fl p (pow2 e) = pow2 e := fun e => fl_pow2 hp1 e
  have hmul_p : ∀ a b : Int, fmul p (pow2 a) (pow2 b) = pow2 (a + b) := fun a b => by
    unfold fmul; rw [← pow2_add, hflp]
  have hcg0 : hsCG p d b 0 = ⟨⟨0, 0, 0, 0⟩, ⟨pow2 0, pow2 0, pow2 0, pow2 0⟩, ⟨pow2 0, pow2 0, pow2 0, pow2 0⟩, pow2 2⟩ := by
    show (⟨⟨0, 0, 0, 0⟩, b, b, fdot4 p b b⟩ : CGState) = _
    have hm : fmul p (pow2 0) (pow2 0) = pow2 (2 * 0) := by
      unfold fmul; rw [← pow2_add, show (0 : Int) + 0 = 2 * 0 by omega, hflp]
    simp only [b, h1, fdot4, hm]
    rw [fdot4_same_pow2 hp2 0, show 2 * (0 : Int) + 2 = 2 by omega]
  change hsCGStep p d (hsCG p d b 0) = _
  rw [hcg0]
  unfold hsCGStep fmatvecDiag4 fdot4 faxpy4 fsubAxpy4
  dsimp only [d]
  have heps_exact : fl p eps = eps := fl_pow2_add_pow2_exact (by omega) (by omega)
  have hm_eps1 : fmul p eps (pow2 0) = eps := by unfold fmul; rw [pow2_zero, Q.mul_one, heps_exact]
  have hm_1eps : fmul p (pow2 0) eps = eps := by unfold fmul; rw [pow2_zero, Q.one_mul, heps_exact]
  simp only [h1, hmul_p, hm_eps1, hm_1eps, show (0 : Int) + 0 = 0 by omega]
  -- Compute p0^T A p0 = 2 + 2^(1-s)
  have hpAp : fadd p (fadd p (fadd p (pow2 0) eps) (pow2 0)) eps = pow2 1 + pow2 (1 - (s : Int)) := by
    have hs1 : fadd p (pow2 0) eps = pow2 0 + pow2 (-(s : Int)) := by
      unfold fadd; dsimp only [eps]; rw [← Q.add_assoc]
      apply fl_pow2_add_pow2_pert (by omega) (by omega) (pow2_pos _).1 (pow2_lt_pow2 (by omega))
      have hsm : pow2 (-(s : Int)) + pow2 (-((p : Int) + 2)) < pow2 0 := by
        have ha : pow2 (-(s : Int)) < pow2 (-1) := pow2_lt_pow2 (by omega)
        have hb : pow2 (-((p : Int) + 2)) < pow2 (-1) := pow2_lt_pow2 (by omega)
        have he := Q.lt_trans (Q.add_lt_add_right ha _) (Q.add_lt_add_left hb _)
        rw [Q.half_add_half, ← pow2_succ, show (-1 : Int) + 1 = 0 by omega] at he; exact he
      rw [Q.add_assoc]
      have := Q.add_lt_add_left hsm (pow2 0); rw [Q.half_add_half, ← pow2_succ] at this; exact this
    have hs2 : fadd p (pow2 0 + pow2 (-(s : Int))) (pow2 0) = pow2 1 + pow2 (-(s : Int)) := by
      unfold fadd
      have hre : (pow2 0 + pow2 (-(s : Int))) + pow2 0 = pow2 1 + pow2 (-(s : Int)) := by
        rw [show (pow2 0 + pow2 (-(s : Int))) + pow2 0 = (pow2 0 + pow2 0) + pow2 (-(s : Int)) by ac_rfl,
            Q.half_add_half, ← pow2_succ, show (0 : Int) + 1 = 1 by omega]
      rw [hre]; exact fl_pow2_add_pow2_exact (by omega) (by omega)
    have hs3 : fadd p (pow2 1 + pow2 (-(s : Int))) eps = pow2 1 + pow2 (1 - (s : Int)) := by
      unfold fadd; dsimp only [eps]
      have hre : (pow2 1 + pow2 (-(s : Int))) + (pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))) =
          pow2 1 + pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 2)) := by
        have h2s : pow2 (-(s : Int)) + pow2 (-(s : Int)) = pow2 (1 - (s : Int)) := by
          rw [Q.half_add_half, ← pow2_succ]; congr 1; omega
        rw [show (pow2 1 + pow2 (-(s : Int))) + (pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))) =
              pow2 1 + (pow2 (-(s : Int)) + pow2 (-(s : Int))) + pow2 (-((p : Int) + 2)) by ac_rfl, h2s]
      rw [hre]
      apply fl_pow2_add_pow2_pert (by omega) (by omega) (pow2_pos _).1 (pow2_lt_pow2 (by omega))
      have hsm : pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 2)) < pow2 1 := by
        have ha : pow2 (1 - (s : Int)) < pow2 0 := pow2_lt_pow2 (by omega)
        have hb : pow2 (-((p : Int) + 2)) < pow2 0 := pow2_lt_pow2 (by omega)
        have he := Q.lt_trans (Q.add_lt_add_right ha _) (Q.add_lt_add_left hb _)
        rw [Q.half_add_half, ← pow2_succ] at he; exact he
      rw [Q.add_assoc]
      have := Q.add_lt_add_left hsm (pow2 1); rw [Q.half_add_half, ← pow2_succ] at this; exact this
    rw [hs1, hs2, hs3]
  -- Compute alpha0 = fdiv p 4 (2 + 2^(1-s)) = 2 - 2^(1-s) = x1v
  have halpha0 : fdiv p (pow2 2) (pow2 1 + pow2 (1 - (s : Int))) = x1v := by
    unfold fdiv; dsimp only [x1v]
    let D := pow2 1 + pow2 (1 - (s : Int))
    have hD_pos : 0 < D := Q.lt_trans (pow2_pos 1) (by
      have := Q.add_lt_add_left (pow2_pos (1 - (s : Int))) (pow2 1); rw [Q.add_zero] at this; exact this)
    have hdiff : pow2 2 / D - (pow2 1 - pow2 (1 - (s : Int))) = pow2 (2 - 2 * (s : Int)) / D := by
      have hmul : (pow2 1 - pow2 (1 - (s : Int))) * D = pow2 2 - pow2 (2 - 2 * (s : Int)) := by
        dsimp only [D]
        rw [Q.sub_mul, Q.left_distrib, Q.left_distrib, ← pow2_add, ← pow2_add, ← pow2_add, ← pow2_add,
            show (1 : Int) + 1 = 2 by omega,
            show (1 - (s : Int)) + 1 = 1 + (1 - (s : Int)) by omega,
            show (1 - (s : Int)) + (1 - (s : Int)) = 2 - 2 * (s : Int) by omega,
            Q.sub_eq_add_neg, Q.neg_add]
        calc pow2 2 + pow2 (1 + (1 - (s : Int))) + (-pow2 (1 + (1 - (s : Int))) + -pow2 (2 - 2 * (s : Int)))
            = pow2 2 + -pow2 (2 - 2 * (s : Int)) + (pow2 (1 + (1 - (s : Int))) + -pow2 (1 + (1 - (s : Int)))) := by ac_rfl
          _ = pow2 2 - pow2 (2 - 2 * (s : Int)) := by rw [Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg]
      have hnum : pow2 2 - (pow2 1 - pow2 (1 - (s : Int))) * D = pow2 (2 - 2 * (s : Int)) := by
        rw [hmul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
            show pow2 2 + (-pow2 2 + pow2 (2 - 2 * (s : Int))) = pow2 (2 - 2 * (s : Int)) + (pow2 2 + -pow2 2) by ac_rfl,
            Q.add_neg_cancel, Q.add_zero]
      calc pow2 2 / D - (pow2 1 - pow2 (1 - (s : Int)))
          = pow2 2 * Q.inv D - ((pow2 1 - pow2 (1 - (s : Int))) * D) * Q.inv D := by
              rw [Q.div_eq_mul_inv, Q.mul_assoc, Q.mul_inv_cancel hD_pos.2.symm, Q.mul_one]
        _ = (pow2 2 - (pow2 1 - pow2 (1 - (s : Int))) * D) * Q.inv D := (Q.sub_mul _ _ _).symm
        _ = pow2 (2 - 2 * (s : Int)) / D := by rw [hnum, Q.div_eq_mul_inv]
    have hdiff_pos : 0 < pow2 (2 - 2 * (s : Int)) / D := Q.div_pos (pow2_pos _) hD_pos
    have hdiff_lt : pow2 (2 - 2 * (s : Int)) / D < pow2 (1 - 2 * (s : Int)) := by
      have hD_gt : pow2 1 < D := by
        have := Q.add_lt_add_left (pow2_pos (1 - (s : Int))) (pow2 1); rw [Q.add_zero] at this; exact this
      have h1 : pow2 (2 - 2 * (s : Int)) < pow2 (1 - 2 * (s : Int)) * D := by
        have := Q.mul_lt_mul_of_pos_left hD_gt (pow2_pos (1 - 2 * (s : Int)))
        rw [← pow2_add, show (1 - 2 * (s : Int)) + 1 = 2 - 2 * (s : Int) by omega] at this
        exact this
      have h2 := Q.mul_lt_mul_of_pos_right h1 (Q.inv_pos hD_pos)
      rw [Q.mul_assoc, Q.mul_inv_cancel hD_pos.2.symm, Q.mul_one, ← Q.div_eq_mul_inv] at h2
      exact h2
    have hrewrite : pow2 2 / D = (pow2 1 - pow2 (1 - (s : Int))) + pow2 (2 - 2 * (s : Int)) / D := by
      rw [← hdiff, Q.sub_eq_add_neg (pow2 2 / D),
          show pow2 1 - pow2 (1 - (s : Int)) + (pow2 2 / D + -(pow2 1 - pow2 (1 - (s : Int)))) =
            pow2 2 / D + ((pow2 1 - pow2 (1 - (s : Int))) + -(pow2 1 - pow2 (1 - (s : Int)))) by ac_rfl,
          Q.add_neg_cancel, Q.add_zero]
    rw [hrewrite]
    apply fl_pow2_sub_pow2_add_pert (by omega) (by omega) hdiff_pos.1
      (Q.lt_of_lt_of_le hdiff_lt (pow2_le_pow2 (by omega)))
    have hlt : pow2 (2 - 2 * (s : Int)) / D < pow2 (1 - (s : Int)) :=
      Q.lt_trans hdiff_lt (pow2_lt_pow2 (by omega))
    have h1 := Q.add_lt_add_left hlt (pow2 1 - pow2 (1 - (s : Int)))
    have h2 : pow2 1 - pow2 (1 - (s : Int)) + pow2 (1 - (s : Int)) = pow2 1 := by
      rw [Q.sub_eq_add_neg, show pow2 1 + -pow2 (1 - (s : Int)) + pow2 (1 - (s : Int)) =
        pow2 1 + (pow2 (1 - (s : Int)) + -pow2 (1 - (s : Int))) by ac_rfl, Q.add_neg_cancel, Q.add_zero]
    rw [h2] at h1; exact h1
  rw [hpAp, halpha0]
  -- Now simplify x1, r1, rr1, beta0, p1
  have hx1_exact : fl p x1v = x1v := fl_pow2_sub_pow2_exact (by omega) (by omega)
  have hmx1 : fmul p x1v (pow2 0) = x1v := by unfold fmul; rw [pow2_zero, Q.mul_one, hx1_exact]
  have h0x1 : fadd p 0 x1v = x1v := by unfold fadd; rw [Q.zero_add, hx1_exact]
  have hr1_exact : fl p r1v = r1v := fl_pow2_sub_pow2_exact (by omega) (by omega)
  have hr1_0 : fsub p (pow2 0) x1v = -r1v := by
    unfold fsub; dsimp only [x1v, r1v]
    have hre : pow2 0 - (pow2 1 - pow2 (1 - (s : Int))) = -(pow2 0 - pow2 (1 - (s : Int))) := by
      rw [← pow2_pred_two 1, show (1 : Int) - 1 = 0 by omega, ← Q.half_add_half,
          Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_add, Q.neg_add, Q.neg_neg]
      calc pow2 0 + (-pow2 0 + -pow2 0 + pow2 (1 - (s : Int)))
          = (-pow2 0 + pow2 (1 - (s : Int))) + (pow2 0 + -pow2 0) := by ac_rfl
        _ = -pow2 0 + pow2 (1 - (s : Int)) := by rw [Q.add_neg_cancel, Q.add_zero]
    rw [hre, fl_neg, hr1_exact]
  have hr1_1 : fsub p (pow2 0) (fmul p x1v eps) = r1v := by
    -- Show 2^(1-s) < fmul p x1v eps < 2^(1-s) + 2^(-(p+1))
    have hprod_lo : pow2 (1 - (s : Int)) < x1v * eps := by
      dsimp only [x1v, eps]
      rw [Q.sub_mul, Q.left_distrib, Q.left_distrib, ← pow2_add, ← pow2_add, ← pow2_add, ← pow2_add,
          show (1 : Int) + -(s : Int) = 1 - (s : Int) by omega,
          show (1 : Int) + -((p : Int) + 2) = -((p : Int) + 1) by omega,
          show (1 - (s : Int)) + -(s : Int) = 1 - 2 * (s : Int) by omega,
          show (1 - (s : Int)) + -((p : Int) + 2) = -((p : Int) + (s : Int) + 1) by omega,
          ← Q.sub_pos]
      have hre : pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) -
          (pow2 (1 - 2 * (s : Int)) + pow2 (-((p : Int) + (s : Int) + 1))) - pow2 (1 - (s : Int)) =
          pow2 (-((p : Int) + 1)) - (pow2 (1 - 2 * (s : Int)) + pow2 (-((p : Int) + (s : Int) + 1))) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            show pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) +
              -(pow2 (1 - 2 * (s : Int)) + pow2 (-((p : Int) + (s : Int) + 1))) + -pow2 (1 - (s : Int)) =
              pow2 (-((p : Int) + 1)) + -(pow2 (1 - 2 * (s : Int)) + pow2 (-((p : Int) + (s : Int) + 1))) +
              (pow2 (1 - (s : Int)) + -pow2 (1 - (s : Int))) by ac_rfl,
            Q.add_neg_cancel, Q.add_zero]
      rw [hre, Q.sub_pos]
      have ha : pow2 (1 - 2 * (s : Int)) < pow2 (-((p : Int) + 2)) := pow2_lt_pow2 (by omega)
      have hb : pow2 (-((p : Int) + (s : Int) + 1)) < pow2 (-((p : Int) + 2)) := pow2_lt_pow2 (by omega)
      have he := Q.lt_trans (Q.add_lt_add_right ha _) (Q.add_lt_add_left hb _)
      rw [Q.half_add_half, ← pow2_succ, show -((p : Int) + 2) + 1 = -((p : Int) + 1) by omega] at he
      exact he
    have hprod_hi : x1v * eps < pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) := by
      dsimp only [x1v, eps]
      rw [Q.sub_mul, Q.left_distrib, ← pow2_add, ← pow2_add,
          show (1 : Int) + -(s : Int) = 1 - (s : Int) by omega,
          show (1 : Int) + -((p : Int) + 2) = -((p : Int) + 1) by omega, ← Q.sub_pos]
      have hre : pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) -
          (pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) -
           pow2 (1 - (s : Int)) * (pow2 (-(s : Int)) + pow2 (-((p : Int) + 2)))) =
          pow2 (1 - (s : Int)) * (pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
            show pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) +
              (-(pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1))) +
               pow2 (1 - (s : Int)) * (pow2 (-(s : Int)) + pow2 (-((p : Int) + 2)))) =
              pow2 (1 - (s : Int)) * (pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))) +
              ((pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1))) +
               -(pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)))) by ac_rfl,
            Q.add_neg_cancel, Q.add_zero]
      rw [hre]
      exact Q.mul_pos (pow2_pos _) (Q.lt_trans (pow2_pos (-(s : Int))) (by
        have := Q.add_lt_add_left (pow2_pos (-((p : Int) + 2))) (pow2 (-(s : Int)))
        rw [Q.add_zero] at this; exact this))
    -- From fl_rel_err on x1v * eps: |fmul p x1v eps - x1v * eps| ≤ 2^(-p) * (x1v * eps) < 2^(2 - s - p) ≤ 2^(-(p+5))
    have hfl_prod_bounds : pow2 (1 - (s : Int)) - pow2 (-((p : Int) + 3)) < fmul p x1v eps ∧
        fmul p x1v eps < pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) := by
      have hpos : 0 < x1v * eps := Q.lt_trans (pow2_pos _) hprod_lo
      have hre := fl_rel_err p (x1v * eps)
      rw [Q.abs_of_nonneg hpos.1, Q.abs_le] at hre
      have hup_xe : x1v * eps < pow2 (2 - (s : Int)) := by
        have h1 : pow2 (-((p : Int) + 1)) < pow2 (1 - (s : Int)) := pow2_lt_pow2 (by omega)
        have h2 := Q.add_lt_add_left h1 (pow2 (1 - (s : Int)))
        rw [Q.half_add_half, ← pow2_succ, show (1 - (s : Int)) + 1 = 2 - (s : Int) by omega] at h2
        exact Q.lt_trans hprod_hi h2
      have herr_lt : pow2 (-(p : Int)) * (x1v * eps) < pow2 (-((p : Int) + 3)) := by
        have h1 := Q.mul_lt_mul_of_pos_left hup_xe (pow2_pos (-(p : Int)))
        rw [← pow2_add] at h1
        exact Q.lt_of_lt_of_le h1 (pow2_le_pow2 (by omega))
      constructor
      · have h1 := Q.add_le_add_right hre.1 (x1v * eps)
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(x1v * eps)), Q.add_neg_cancel, Q.add_zero] at h1
        have h2 : pow2 (1 - (s : Int)) - pow2 (-((p : Int) + 3)) < -(pow2 (-(p : Int)) * (x1v * eps)) + x1v * eps := by
          rw [Q.sub_eq_add_neg, Q.add_comm (-(pow2 (-(p : Int)) * (x1v * eps)))]
          exact Q.lt_trans (Q.add_lt_add_right hprod_lo _) (Q.add_lt_add_left (Q.neg_lt_neg herr_lt) _)
        exact Q.lt_of_lt_of_le h2 h1
      · -- Even sharper upper bound: x1v * eps ≤ pow2(1-s) + pow2(-(p+1)) - pow2(1-2s),
        -- wait: pow2(1-2s) might be smaller than 2^(-(p+3)), so bound x1v * eps + herr directly!
        -- Actually x1v * eps = 2^(1-s) + 2^(-(p+1)) - 2^(1-2s) - 2^(-(p+s+1))
        -- and herr < 2^(2 - s - p) ≤ 2^(-(p+5)), whereas 2^(1-2s) ≥ ... wait: 2s can be 2p-6!
        -- Wait: 2^(1-s) + 2^(-(p+1)) + 2^(-(p+5)) is STILL < 2^(1-s) + 2^(-p)!!
        -- Wait: we only need |pow2 0 - fmul p x1v eps - r1v| < 2^(-(p+1)) = half-ulp of [1/2, 1)!
        -- Let's check: fmul p x1v eps - 2^(1-s) ≤ x1v * eps - 2^(1-s) + herr
        -- WAIT: x1v * eps - 2^(1-s) = 2^(-(p+1)) - 2^(1-2s) - 2^(-(p+s+1))!
        -- What if 2s = 2p - 6 (s = p - 3)? Then 2^(1-2s) = 2^(7 - 2p) << 2^(2 - s - p) = 2^(5 - 2p)...
        -- Wait: for s = p - 3, 2 - s - p = 5 - 2p, AND 1 - 2s = 7 - 2p > 5 - 2p!!
        -- YES!! For ALL s ≤ p - 3:
        -- 1 - 2s vs 2 - s - p: (1 - 2s) - (2 - s - p) = p - s - 1 ≥ 2!!
        -- SO 2^(1 - 2s) ≥ 4 * 2^(2 - s - p) > herr FOR ALL s ≤ p - 3!!
        have herr_lt2 : pow2 (-(p : Int)) * (x1v * eps) < pow2 (1 - 2 * (s : Int)) := by
          have h1 := Q.mul_lt_mul_of_pos_left hup_xe (pow2_pos (-(p : Int)))
          rw [← pow2_add] at h1
          exact Q.lt_of_lt_of_le h1 (pow2_le_pow2 (by omega))
        have hxe_ub : x1v * eps ≤ pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) - pow2 (1 - 2 * (s : Int)) := by
          dsimp only [x1v, eps]
          rw [Q.sub_mul, Q.left_distrib, Q.left_distrib, ← pow2_add, ← pow2_add, ← pow2_add, ← pow2_add,
              show (1 : Int) + -(s : Int) = 1 - (s : Int) by omega,
              show (1 : Int) + -((p : Int) + 2) = -((p : Int) + 1) by omega,
              show (1 - (s : Int)) + -(s : Int) = 1 - 2 * (s : Int) by omega,
              show (1 - (s : Int)) + -((p : Int) + 2) = -((p : Int) + (s : Int) + 1) by omega,
              Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg,
              show pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) +
                (-pow2 (1 - 2 * (s : Int)) + -pow2 (-((p : Int) + (s : Int) + 1))) =
                (pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) + -pow2 (1 - 2 * (s : Int))) -
                pow2 (-((p : Int) + (s : Int) + 1)) by rw [Q.sub_eq_add_neg]; ac_rfl]
          exact Q.sub_le_self (pow2_pos _).1
        have h1 := Q.add_le_add_right hre.2 (x1v * eps)
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(x1v * eps)), Q.add_neg_cancel, Q.add_zero] at h1
        have h2 : pow2 (-(p : Int)) * (x1v * eps) + x1v * eps < pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) := by
          have h3 := Q.lt_of_lt_of_le (Q.add_lt_add_right herr_lt2 (x1v * eps)) (Q.add_le_add_left hxe_ub _)
          rw [Q.sub_eq_add_neg,
              show pow2 (1 - 2 * (s : Int)) + (pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) + -pow2 (1 - 2 * (s : Int))) =
                pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) + (pow2 (1 - 2 * (s : Int)) + -pow2 (1 - 2 * (s : Int))) by ac_rfl,
              Q.add_neg_cancel, Q.add_zero] at h3
          exact h3
        exact Q.lt_of_le_of_lt h1 h2
    -- Now fl p (1 - fmul p x1v eps) = r1v by strict nearest in [1/2, 1)!
    unfold fsub
    let k : Nat := ((1 - (s : Int)) - ((-1 : Int) - ((p : Int) - 1))).toNat
    have hk_le : 2 ^ k ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    let m : Nat := 2 ^ p - 2 ^ k
    have hm_add : m + 2 ^ k = 2 ^ p := Nat.sub_add_cancel hk_le
    have hr1_eq : r1v = Q.ofNat m * pow2 ((-1 : Int) - ((p : Int) - 1)) := by
      dsimp only [r1v]
      have h1 : Q.ofNat m * pow2 ((-1 : Int) - ((p : Int) - 1)) + pow2 (1 - (s : Int)) = pow2 0 := by
        have hb_eq : pow2 (1 - (s : Int)) = Q.ofNat (2 ^ k) * pow2 ((-1 : Int) - ((p : Int) - 1)) := by
          change pow2 (1 - (s : Int)) = pow2Nat k * pow2 ((-1 : Int) - ((p : Int) - 1))
          rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
        rw [hb_eq, ← Q.right_distrib, ← Q.ofNat_add, hm_add]
        change pow2Nat p * pow2 ((-1 : Int) - ((p : Int) - 1)) = pow2 0
        rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
      have h2 := congrArg (fun z => z - pow2 (1 - (s : Int))) h1
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
      exact h2.symm
    rw [hr1_eq]
    apply fl_pos_of_strict (e := -1) (m := m)
    · -- 1/2 ≤ 1 - fmul p x1v eps
      have hlt : fmul p x1v eps < pow2 (-1) := by
        have hsum : pow2 (1 - (s : Int)) + pow2 (-((p : Int) + 1)) < pow2 (-1) := by
          have ha : pow2 (1 - (s : Int)) < pow2 (-2) := pow2_lt_pow2 (by omega)
          have hb : pow2 (-((p : Int) + 1)) < pow2 (-2) := pow2_lt_pow2 (by omega)
          have he := Q.lt_trans (Q.add_lt_add_right ha _) (Q.add_lt_add_left hb _)
          rw [Q.half_add_half, ← pow2_succ, show (-2 : Int) + 1 = -1 by omega] at he; exact he
        exact Q.lt_trans hfl_prod_bounds.2 hsum
      have h1 := Q.add_lt_add_left (Q.neg_lt_neg hlt) (pow2 0)
      rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h1
      have hhalf : pow2 0 - pow2 (-1) = pow2 (-1) := by
        rw [← pow2_pred_two 0, show (0 : Int) - 1 = -1 by omega, ← Q.half_add_half,
            Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rw [hhalf] at h1; exact h1.1
    · -- 1 - fmul p x1v eps < 1
      rw [show (-1 : Int) + 1 = 0 by omega, ← Q.sub_pos]
      have hre : pow2 0 - (pow2 0 - fmul p x1v eps) = fmul p x1v eps := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
            show pow2 0 + (-pow2 0 + fmul p x1v eps) = fmul p x1v eps + (pow2 0 + -pow2 0) by ac_rfl,
            Q.add_neg_cancel, Q.add_zero]
      rw [hre]
      exact Q.lt_trans (Q.sub_pos.mpr (pow2_lt_pow2 (by omega))) hfl_prod_bounds.1
    · -- |(1 - fmul p x1v eps) - r1v| < 2^(-(p+1))
      rw [← hr1_eq, Q.abs_lt]
      have hdiff : (pow2 0 - fmul p x1v eps) - r1v = pow2 (1 - (s : Int)) - fmul p x1v eps := by
        dsimp only [r1v]; rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
        calc pow2 0 + -fmul p x1v eps + (-pow2 0 + pow2 (1 - (s : Int)))
            = (pow2 (1 - (s : Int)) + -fmul p x1v eps) + (pow2 0 + -pow2 0) := by ac_rfl
          _ = pow2 (1 - (s : Int)) - fmul p x1v eps := by rw [Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg]
      rw [hdiff, show (-1 : Int) - (p : Int) = -((p : Int) + 1) by omega]
      constructor
      · have h1 := Q.add_lt_add_left (Q.neg_lt_neg hfl_prod_bounds.2) (pow2 (1 - (s : Int)))
        rw [Q.neg_add, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, ← Q.sub_eq_add_neg] at h1
        exact h1
      · have h1 := Q.add_lt_add_left (Q.neg_lt_neg hfl_prod_bounds.1) (pow2 (1 - (s : Int)))
        rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, ← Q.sub_eq_add_neg] at h1
        exact Q.lt_trans h1 (pow2_lt_pow2 (by omega))
  -- Square of r1v and rr1 = 4 - 2^(4-s)
  have hr1_sq : fmul p r1v r1v = pow2 0 - pow2 (2 - (s : Int)) := by
    unfold fmul; dsimp only [r1v]
    have hsq : (pow2 0 - pow2 (1 - (s : Int))) * (pow2 0 - pow2 (1 - (s : Int))) =
        (pow2 0 - pow2 (2 - (s : Int))) + pow2 (2 - 2 * (s : Int)) := by
      rw [Q.sub_sq_eq, ← pow2_add, ← pow2_add, Q.mul_assoc, ← pow2_add, ← pow2_succ,
          show (0 : Int) + 0 = 0 by omega,
          show (0 : Int) + (1 - (s : Int)) + 1 = 2 - (s : Int) by omega,
          show (1 - (s : Int)) + (1 - (s : Int)) = 2 - 2 * (s : Int) by omega]
    rw [hsq]
    apply fl_pow2_sub_pow2_add_pert (by omega) (by omega) (pow2_pos _).1 (pow2_lt_pow2 (by omega))
    rw [← Q.sub_pos]
    have hre : pow2 0 - (pow2 0 - pow2 (2 - (s : Int)) + pow2 (2 - 2 * (s : Int))) =
        pow2 (2 - (s : Int)) - pow2 (2 - 2 * (s : Int)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_add, Q.neg_neg,
          show pow2 0 + (-pow2 0 + pow2 (2 - (s : Int)) + -pow2 (2 - 2 * (s : Int))) =
            (pow2 (2 - (s : Int)) + -pow2 (2 - 2 * (s : Int))) + (pow2 0 + -pow2 0) by ac_rfl,
          Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg]
    rw [hre, Q.sub_pos]; exact pow2_lt_pow2 (by omega)
  have hr1_nsq : fmul p (-r1v) (-r1v) = pow2 0 - pow2 (2 - (s : Int)) := by
    unfold fmul; rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]; exact hr1_sq
  have hrr1 : fadd p (fadd p (fadd p (pow2 0 - pow2 (2 - (s : Int))) (pow2 0 - pow2 (2 - (s : Int))))
      (pow2 0 - pow2 (2 - (s : Int)))) (pow2 0 - pow2 (2 - (s : Int))) = rr1 := by
    dsimp only [rr1]
    have h := fadd4_sub_pow2 (p := p) (a := 0) (b := 2 - (s : Int)) hp4 (by omega) (by omega)
    rw [show (0 : Int) + 2 = 2 by omega, show (2 - (s : Int)) + 2 = 4 - (s : Int) by omega] at h
    exact h
  have hbeta0 : fdiv p rr1 (pow2 2) = pow2 0 - pow2 (2 - (s : Int)) := by
    unfold fdiv; dsimp only [rr1]
    rw [Q.div_eq_mul_inv, Q.sub_mul, ← pow2_sub, ← pow2_sub,
        show (2 : Int) - 2 = 0 by omega, show (4 - (s : Int)) - 2 = 2 - (s : Int) by omega]
    exact fl_pow2_sub_pow2_exact (by omega) (by omega)
  have hmb0 : fmul p (pow2 0 - pow2 (2 - (s : Int))) (pow2 0) = pow2 0 - pow2 (2 - (s : Int)) := by
    unfold fmul
    have hmul1 : (pow2 0 - pow2 (2 - (s : Int))) * pow2 0 = pow2 0 - pow2 (2 - (s : Int)) := by
      rw [pow2_zero, Q.mul_one]
    rw [hmul1]
    exact fl_pow2_sub_pow2_exact (by omega) (by omega)
  have hp1_0 : fadd p (-r1v) (pow2 0 - pow2 (2 - (s : Int))) = p1a := by
    unfold fadd; dsimp only [r1v, p1a]
    have hre : -(pow2 0 - pow2 (1 - (s : Int))) + (pow2 0 - pow2 (2 - (s : Int))) = -pow2 (1 - (s : Int)) := by
      have h2s : pow2 (2 - (s : Int)) = pow2 (1 - (s : Int)) + pow2 (1 - (s : Int)) := by
        rw [Q.half_add_half, ← pow2_succ, show (1 - (s : Int)) + 1 = 2 - (s : Int) by omega]
      rw [h2s, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.neg_add]
      calc -pow2 0 + pow2 (1 - (s : Int)) + (pow2 0 + (-pow2 (1 - (s : Int)) + -pow2 (1 - (s : Int))))
          = -pow2 (1 - (s : Int)) + (pow2 0 + -pow2 0) + (pow2 (1 - (s : Int)) + -pow2 (1 - (s : Int))) := by ac_rfl
        _ = -pow2 (1 - (s : Int)) := by rw [Q.add_neg_cancel, Q.add_neg_cancel, Q.add_zero, Q.add_zero]
    rw [hre, fl_neg_pow2 hp1]
  have hp1_1 : fadd p r1v (pow2 0 - pow2 (2 - (s : Int))) = p1c := by
    unfold fadd; dsimp only [r1v, p1c]
    have hre : (pow2 0 - pow2 (1 - (s : Int))) + (pow2 0 - pow2 (2 - (s : Int))) =
        pow2 1 - Q.ofNat 3 * pow2 (1 - (s : Int)) := by
      rw [Q.sub_add_sub, Q.half_add_half, ← pow2_succ, show (0 : Int) + 1 = 1 by omega]
      congr 1
      have h3 : Q.ofNat 3 = 1 + (2 : Q) := by
        apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      rw [h3, Q.right_distrib, Q.one_mul, Q.two_eq_pow2_one, ← pow2_add,
          show (1 : Int) + (1 - (s : Int)) = 2 - (s : Int) by omega]
    rw [hre]
    -- Exact representability of 2 - 3 * 2^(1-s) in [1, 2)
    let k : Nat := ((1 - (s : Int)) - (0 - ((p : Int) - 1))).toNat
    have hk_le : 3 * 2 ^ k ≤ 2 ^ p := by
      have h1 : 2 ^ k ≤ 2 ^ (p - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 4 * 2 ^ (p - 2) = 2 ^ p := by
        have : p = (p - 2) + 2 := by omega
        conv => rhs; rw [this, Nat.pow_add]
        omega
      omega
    let m : Nat := 2 ^ p - 3 * 2 ^ k
    have hm_add : m + 3 * 2 ^ k = 2 ^ p := Nat.sub_add_cancel hk_le
    have heq : pow2 1 - Q.ofNat 3 * pow2 (1 - (s : Int)) = Q.ofNat m * pow2 (0 - ((p : Int) - 1)) := by
      have h1 : Q.ofNat m * pow2 (0 - ((p : Int) - 1)) + Q.ofNat 3 * pow2 (1 - (s : Int)) = pow2 1 := by
        have hb_eq : pow2 (1 - (s : Int)) = Q.ofNat (2 ^ k) * pow2 (0 - ((p : Int) - 1)) := by
          change pow2 (1 - (s : Int)) = pow2Nat k * pow2 (0 - ((p : Int) - 1))
          rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
        rw [hb_eq, ← Q.mul_assoc, ← Q.ofNat_mul, ← Q.right_distrib, ← Q.ofNat_add, hm_add]
        change pow2Nat p * pow2 (0 - ((p : Int) - 1)) = pow2 1
        rw [← pow2_ofNat, ← pow2_add]; congr 1; omega
      have h2 := congrArg (fun z => z - Q.ofNat 3 * pow2 (1 - (s : Int))) h1
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
      exact h2.symm
    exact fl_pos_exact (e := 0) (m := m)
      (by have h3lt : Q.ofNat 3 * pow2 (1 - (s : Int)) < pow2 0 := by
            have h4 : pow2 0 = Q.ofNat 4 * pow2 (-2) := by
              have : Q.ofNat 4 = pow2 2 := rfl
              rw [this, ← pow2_add]; congr 1
            rw [h4]
            exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (pow2_le_pow2 (by omega)) (Q.ofNat_le.mpr (Nat.zero_le _)))
              (Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 3 < 4)) (pow2_pos _))
          have h1 := Q.add_lt_add_left (Q.neg_lt_neg h3lt) (pow2 1)
          rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h1
          have hhalf : pow2 1 - pow2 0 = pow2 0 := by
            rw [← pow2_pred_two 1, show (1 : Int) - 1 = 0 by omega, ← Q.half_add_half,
                Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
          rw [hhalf] at h1; exact h1.1)
      (by rw [show (0 : Int) + 1 = 1 by omega, ← Q.sub_pos]
          have hre2 : pow2 1 - (pow2 1 - Q.ofNat 3 * pow2 (1 - (s : Int))) = Q.ofNat 3 * pow2 (1 - (s : Int)) := by
            rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
                show pow2 1 + (-pow2 1 + Q.ofNat 3 * pow2 (1 - (s : Int))) =
                  Q.ofNat 3 * pow2 (1 - (s : Int)) + (pow2 1 + -pow2 1) by ac_rfl,
                Q.add_neg_cancel, Q.add_zero]
          rw [hre2]; exact Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 3)) (pow2_pos _))
      heq
  rw [hmx1, h0x1, hr1_0, hr1_1, hr1_nsq, hr1_sq, hrr1, hbeta0, hmb0, hp1_0, hp1_1]

/-! #### General Floating-Point Perturbation Lemmas for `p ≥ 10` -/

private theorem Q.le_of_sub_abs {a b c : Q} (h : Q.abs (a - b) ≤ c) :
    b - c ≤ a ∧ a ≤ b + c := by
  rw [Q.abs_le] at h
  constructor
  · have h1 := Q.add_le_add_left h.1 b
    rw [Q.sub_eq_add_neg, Q.add_comm b (a + -b), Q.add_assoc, Q.add_comm (-b) b,
        Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg] at h1
    exact h1
  · have h2 := Q.add_le_add_left h.2 b
    rw [Q.sub_eq_add_neg, Q.add_comm b (a + -b), Q.add_assoc, Q.add_comm (-b) b,
        Q.add_neg_cancel, Q.add_zero] at h2
    exact h2

private theorem Q.abs_sub_le_of_bounds {a b c : Q} (h1 : b - c ≤ a) (h2 : a ≤ b + c) :
    Q.abs (a - b) ≤ c := by
  rw [Q.abs_le]
  constructor
  · have := Q.add_le_add_right h1 (-b)
    rw [Q.sub_eq_add_neg, show b + -c + -b = -c + (b + -b) by ac_rfl,
        Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg] at this
    exact this
  · have := Q.add_le_add_right h2 (-b)
    rw [show b + c + -b = c + (b + -b) by ac_rfl, Q.add_neg_cancel, Q.add_zero,
        ← Q.sub_eq_add_neg] at this
    exact this

private theorem Q.abs_sub_tri (a b c : Q) : Q.abs (a - c) ≤ Q.abs (a - b) + Q.abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        show a + -b + (b + -c) = a + -c + (b + -b) by ac_rfl, Q.add_neg_cancel, Q.add_zero]
  rw [h]; exact Q.abs_add_le _ _

private theorem Q.mul_le_mul_nonneg {a b c d : Q}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  Q.le_trans (Q.mul_le_mul_of_nonneg_right hab hc)
    (Q.mul_le_mul_of_nonneg_left hcd (Q.le_trans ha hab))

private theorem Q.add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := Q.add_le_add ha hb; rw [Q.zero_add] at this; exact this

private theorem Q.ofNat_nonneg (n : Nat) : (0 : Q) ≤ Q.ofNat n :=
  Q.ofNat_le.mpr (Nat.zero_le n)

private theorem Q.u_le_inv1024 {p : Nat} (hp : 10 ≤ p) :
    Q.ofNat 1024 * pow2 (-(p : Int)) ≤ 1 := by
  have h1024 : Q.ofNat 1024 = pow2 10 := by
    change pow2Nat 10 = pow2 10; rw [← pow2_ofNat]; rfl
  rw [h1024, ← pow2_add, ← pow2_zero]
  exact pow2_le_pow2 (by omega)

/-- Product of `(1 + a*u) * (1 + b*u) ≤ 1 + (a + b + 1)*u` when `a * b ≤ 1024` and `p ≥ 10`. -/
private theorem one_add_mul_le {p a b : Nat} (hp : 10 ≤ p) (hab : a * b ≤ 1024) :
    (1 + Q.ofNat a * pow2 (-(p : Int))) * (1 + Q.ofNat b * pow2 (-(p : Int))) ≤
      1 + Q.ofNat (a + b + 1) * pow2 (-(p : Int)) := by
  let u := pow2 (-(p : Int))
  have hu : 0 ≤ u := (pow2_pos _).1
  have hab_u : Q.ofNat (a * b) * u ≤ 1 :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr hab) hu) (Q.u_le_inv1024 hp)
  have hquad : (Q.ofNat a * u) * (Q.ofNat b * u) ≤ u := by
    have hre : (Q.ofNat a * u) * (Q.ofNat b * u) = (Q.ofNat (a * b) * u) * u := by
      rw [Q.ofNat_mul]; ac_rfl
    rw [hre]
    have := Q.mul_le_mul_of_nonneg_right hab_u hu
    rw [Q.one_mul] at this; exact this
  have hexp : (1 + Q.ofNat a * u) * (1 + Q.ofNat b * u) =
      1 + Q.ofNat (a + b) * u + (Q.ofNat a * u) * (Q.ofNat b * u) := by
    rw [Q.left_distrib, Q.right_distrib, Q.right_distrib, Q.one_mul, Q.mul_one, Q.one_mul,
        Q.ofNat_add, Q.right_distrib]
    ac_rfl
  change (1 + Q.ofNat a * u) * (1 + Q.ofNat b * u) ≤ 1 + Q.ofNat (a + b + 1) * u
  rw [hexp, Q.ofNat_add (a + b) 1, Q.right_distrib, Q.ofNat_one, Q.one_mul, ← Q.add_assoc]
  exact Q.add_le_add_left hquad _

/-- Product of `(1 - a*u) * (1 - b*u) ≥ 1 - (a + b)*u` for all `a, b : Nat`. -/
private theorem one_sub_mul_ge {p a b : Nat} :
    1 - Q.ofNat (a + b) * pow2 (-(p : Int)) ≤
      (1 - Q.ofNat a * pow2 (-(p : Int))) * (1 - Q.ofNat b * pow2 (-(p : Int))) := by
  let u := pow2 (-(p : Int))
  have hu : 0 ≤ u := (pow2_pos _).1
  have hnn : 0 ≤ (Q.ofNat a * u) * (Q.ofNat b * u) :=
    Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg _) hu) (Q.mul_nonneg (Q.ofNat_nonneg _) hu)
  have hexp : (1 - Q.ofNat a * u) * (1 - Q.ofNat b * u) =
      (1 - Q.ofNat (a + b) * u) + (Q.ofNat a * u) * (Q.ofNat b * u) := by
    rw [Q.mul_sub, Q.sub_mul, Q.sub_mul, Q.one_mul, Q.mul_one, Q.one_mul, Q.ofNat_add, Q.right_distrib,
        Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.neg_add, Q.neg_add, Q.neg_neg]
    ac_rfl
  change 1 - Q.ofNat (a + b) * u ≤ (1 - Q.ofNat a * u) * (1 - Q.ofNat b * u)
  rw [hexp]
  have := Q.add_le_add_left hnn (1 - Q.ofNat (a + b) * u)
  rw [Q.add_zero] at this; exact this

/-- Bounds on `fdot4 p x y` when `x = (a, c, a, c)`, `y = (a', c', a', c')` with `a*a' ≥ 0, c*c' ≥ 0`, `p ≥ 10`. -/
private theorem fdot4_pos_symm_bounds {p : Nat} (hp : 10 ≤ p) {a c a' c' : Q}
    (ha : 0 ≤ a * a') (hc : 0 ≤ c * c') :
    let u := pow2 (-(p : Int))
    let T := 2 * (a * a' + c * c')
    (1 - Q.ofNat 5 * u) * T ≤ fdot4 p ⟨a, c, a, c⟩ ⟨a', c', a', c'⟩ ∧
    fdot4 p ⟨a, c, a, c⟩ ⟨a', c', a', c'⟩ ≤ (1 + Q.ofNat 5 * u) * T := by
  intro u T
  have hu : 0 ≤ u := (pow2_pos _).1
  have h1mu : 0 ≤ 1 - u := by
    rw [Q.sub_nonneg]; exact pow2_le_pow2 (show -(p : Int) ≤ 0 by omega)
  have h1pu : 0 ≤ 1 + u := Q.add_nonneg (Q.ofNat_nonneg 1) hu
  have hm_a := fl_bounds_nonneg (p := p) ha
  have hm_c := fl_bounds_nonneg (p := p) hc
  have hm_a_nn : 0 ≤ fmul p a a' := Q.le_trans (Q.mul_nonneg h1mu ha) hm_a.1
  have hm_c_nn : 0 ≤ fmul p c c' := Q.le_trans (Q.mul_nonneg h1mu hc) hm_c.1
  -- s0 = fmul a a', s1 = fadd s0 (fmul c c'), s2 = fadd s1 s0, s3 = fadd s2 (fmul c c')
  let s0 := fmul p a a'
  let sc := fmul p c c'
  let s1 := fadd p s0 sc
  let s2 := fadd p s1 s0
  let s3 := fadd p s2 sc
  have hs1_nn : 0 ≤ s0 + sc := Q.add_le_add hm_a_nn hm_c_nn |> fun t => by rw [Q.zero_add] at t; exact t
  have hs1 := fl_bounds_nonneg (p := p) hs1_nn
  have hs1_lo : (1 - u) * ((1 - u) * (a * a' + c * c')) ≤ s1 := by
    have hsum : (1 - u) * (a * a' + c * c') ≤ s0 + sc := by
      rw [Q.left_distrib]; exact Q.add_le_add hm_a.1 hm_c.1
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hsum h1mu) hs1.1
  have hs1_hi : s1 ≤ (1 + u) * ((1 + u) * (a * a' + c * c')) := by
    have hsum : s0 + sc ≤ (1 + u) * (a * a' + c * c') := by
      rw [Q.left_distrib]; exact Q.add_le_add hm_a.2 hm_c.2
    exact Q.le_trans hs1.2 (Q.mul_le_mul_of_nonneg_left hsum h1pu)
  have hs1_pos_nn : 0 ≤ s1 := Q.le_trans (Q.mul_nonneg h1mu hs1_nn) hs1.1
  have hs2_nn : 0 ≤ s1 + s0 := Q.add_le_add hs1_pos_nn hm_a_nn |> fun t => by rw [Q.zero_add] at t; exact t
  have hs2 := fl_bounds_nonneg (p := p) hs2_nn
  have hs2_pos_nn : 0 ≤ s2 := Q.le_trans (Q.mul_nonneg h1mu hs2_nn) hs2.1
  have hs3_nn : 0 ≤ s2 + sc := Q.add_le_add hs2_pos_nn hm_c_nn |> fun t => by rw [Q.zero_add] at t; exact t
  have hs3 := fl_bounds_nonneg (p := p) hs3_nn
  have h1m2 : 1 - Q.ofNat 2 * u ≤ (1 - u) * (1 - u) := by
    have := one_sub_mul_ge (p := p) (a := 1) (b := 1)
    rw [Q.ofNat_one, Q.one_mul] at this; exact this
  have h1m3 : 1 - Q.ofNat 3 * u ≤ (1 - u) * (1 - Q.ofNat 2 * u) := by
    have := one_sub_mul_ge (p := p) (a := 1) (b := 2)
    rw [Q.ofNat_one, Q.one_mul] at this; exact this
  have h1m4 : 1 - Q.ofNat 4 * u ≤ (1 - u) * (1 - Q.ofNat 3 * u) := by
    have := one_sub_mul_ge (p := p) (a := 1) (b := 3)
    rw [Q.ofNat_one, Q.one_mul] at this; exact this
  have h1p2 : (1 + u) * (1 + u) ≤ 1 + Q.ofNat 3 * u := by
    have := one_add_mul_le (p := p) (a := 1) (b := 1) hp (by decide)
    rw [Q.ofNat_one, Q.one_mul] at this; exact this
  have h1p3 : (1 + u) * (1 + Q.ofNat 3 * u) ≤ 1 + Q.ofNat 5 * u := by
    have := one_add_mul_le (p := p) (a := 1) (b := 3) hp (by decide)
    rw [Q.ofNat_one, Q.one_mul] at this; exact this
  have h1m2_le : 1 - Q.ofNat 2 * u ≤ 1 - u := by
    rw [← Q.sub_nonneg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    have h2 : Q.ofNat 2 * u = u + u := (Q.half_add_half u).symm
    rw [h2, show 1 + -u + (-1 + (u + u)) = u + (1 + -1) + (u + -u) by ac_rfl,
        Q.add_neg_cancel, Q.add_neg_cancel, Q.add_zero, Q.add_zero]; exact hu
  have h1m3_le : 1 - Q.ofNat 3 * u ≤ 1 - u := by
    rw [← Q.sub_nonneg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    have h3 : Q.ofNat 3 * u = Q.ofNat 2 * u + u := by
      have : Q.ofNat 3 = Q.ofNat 2 + 1 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      rw [this, Q.right_distrib, Q.one_mul]
    rw [h3, show 1 + -u + (-1 + (Q.ofNat 2 * u + u)) = Q.ofNat 2 * u + (1 + -1) + (u + -u) by ac_rfl,
        Q.add_neg_cancel, Q.add_neg_cancel, Q.add_zero, Q.add_zero]
    exact Q.mul_nonneg (Q.ofNat_le.mpr (Nat.zero_le _)) hu
  have h1m4_le : 1 - Q.ofNat 5 * u ≤ 1 - Q.ofNat 4 * u := by
    rw [← Q.sub_nonneg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    have h5 : Q.ofNat 5 * u = Q.ofNat 4 * u + u := by
      have : Q.ofNat 5 = Q.ofNat 4 + 1 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      rw [this, Q.right_distrib, Q.one_mul]
    rw [h5, show 1 + -(Q.ofNat 4 * u) + (-1 + (Q.ofNat 4 * u + u)) = u + (1 + -1) + (Q.ofNat 4 * u + -(Q.ofNat 4 * u)) by ac_rfl,
        Q.add_neg_cancel, Q.add_neg_cancel, Q.add_zero, Q.add_zero]; exact hu
  have h1pu_le2 : 1 + u ≤ 1 + Q.ofNat 3 * u :=
    Q.add_le_add_left (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 1 ≤ 3)) hu |> fun t => by rw [Q.ofNat_one, Q.one_mul] at t; exact t) 1
  have h1pu_le3 : 1 + u ≤ 1 + Q.ofNat 5 * u :=
    Q.add_le_add_left (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 1 ≤ 5)) hu |> fun t => by rw [Q.ofNat_one, Q.one_mul] at t; exact t) 1
  have h1p2_le : (1 + u) * (1 + u) ≤ 1 + Q.ofNat 3 * u := h1p2
  have h1m2_nn : 0 ≤ 1 - Q.ofNat 2 * u := by
    rw [Q.sub_nonneg]
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 2 ≤ 1024)) hu) (Q.u_le_inv1024 hp)
  have h1m3_nn : 0 ≤ 1 - Q.ofNat 3 * u := by
    rw [Q.sub_nonneg]
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 3 ≤ 1024)) hu) (Q.u_le_inv1024 hp)
  have hT_eq : (a * a' + c * c') + a * a' + c * c' = T := by
    dsimp only [T]; rw [← Q.half_add_half]; ac_rfl
  have hac_nn : 0 ≤ a * a' + c * c' := Q.add_le_add ha hc |> fun t => by rw [Q.zero_add] at t; exact t
  have hT_nn : 0 ≤ T := Q.mul_nonneg (Q.ofNat_le.mpr (Nat.zero_le _)) hac_nn
  constructor
  · -- Lower bound: (1 - 5u) * T ≤ s3
    have hs1_lo' : (1 - Q.ofNat 2 * u) * (a * a' + c * c') ≤ s1 :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right h1m2 hac_nn) (by rw [Q.mul_assoc]; exact hs1_lo)
    have hs2_lo : (1 - Q.ofNat 3 * u) * ((a * a' + c * c') + a * a') ≤ s2 := by
      have hsum : (1 - Q.ofNat 2 * u) * ((a * a' + c * c') + a * a') ≤ s1 + s0 := by
        rw [Q.left_distrib]
        exact Q.add_le_add hs1_lo' (Q.le_trans (Q.mul_le_mul_of_nonneg_right h1m2_le ha) hm_a.1)
      have hnn : 0 ≤ (a * a' + c * c') + a * a' := Q.add_le_add hac_nn ha |> fun t => by rw [Q.zero_add] at t; exact t
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right h1m3 hnn)
        (by rw [Q.mul_assoc]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hsum h1mu) hs2.1)
    have hs3_lo : (1 - Q.ofNat 4 * u) * T ≤ s3 := by
      have hsum : (1 - Q.ofNat 3 * u) * T ≤ s2 + sc := by
        rw [← hT_eq, Q.left_distrib]
        exact Q.add_le_add hs2_lo (Q.le_trans (Q.mul_le_mul_of_nonneg_right h1m3_le hc) hm_c.1)
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right h1m4 hT_nn)
        (by rw [Q.mul_assoc]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hsum h1mu) hs3.1)
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right h1m4_le hT_nn) hs3_lo
  · -- Upper bound: s3 ≤ (1 + 5u) * T
    -- Wait: (1+u)^4 ≤ 1 + 5u since (1+u)^2 ≤ 1 + 2.001u, let's use exact (1+u)^4 ≤ 1 + 5u directly!
    have h1p4 : (1 + u) * ((1 + u) * ((1 + u) * (1 + u))) ≤ 1 + Q.ofNat 5 * u := by
      -- (1+u)^4 = 1 + 4u + 6u^2 + 4u^3 + u^4 ≤ 1 + 4u + 11u^2 ≤ 1 + 5u
      have hu1 : u ≤ 1 := pow2_le_pow2 (show -(p : Int) ≤ 0 by omega)
      have h2u : u * u ≤ u := by
        have := Q.mul_le_mul_of_nonneg_right hu1 hu; rw [Q.one_mul] at this; exact this
      have h16u : Q.ofNat 16 * (u * u) ≤ u := by
        have h1 : Q.ofNat 16 * u ≤ 1 :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 16 ≤ 1024)) hu) (Q.u_le_inv1024 hp)
        have h2 := Q.mul_le_mul_of_nonneg_right h1 hu
        rw [Q.one_mul, Q.mul_assoc] at h2; exact h2
      have hsq : (1 + u) * (1 + u) = 1 + Q.ofNat 2 * u + u * u := by
        rw [Q.left_distrib, Q.right_distrib, Q.right_distrib, Q.one_mul, Q.mul_one, Q.one_mul]
        have : u + u = Q.ofNat 2 * u := Q.half_add_half u
        calc 1 + u + (u + u * u) = 1 + (u + u) + u * u := by ac_rfl
          _ = 1 + Q.ofNat 2 * u + u * u := by rw [this]
      have h4_eq : (1 + u) * ((1 + u) * ((1 + u) * (1 + u))) = ((1 + u) * (1 + u)) * ((1 + u) * (1 + u)) := by ac_rfl
      rw [h4_eq, hsq]
      -- (1 + 2u + u^2)^2 = 1 + 4u + 6u^2 + 4u^3 + u^4 ≤ 1 + 4u + 16u^2 ≤ 1 + 5u
      have hu2_le : 1 + Q.ofNat 2 * u + u * u ≤ 1 + Q.ofNat 3 * u := by
        rw [Q.add_assoc]; apply Q.add_le_add_left
        have h3 : Q.ofNat 3 * u = Q.ofNat 2 * u + u := by
          have : Q.ofNat 3 = Q.ofNat 2 + 1 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          rw [this, Q.right_distrib, Q.one_mul]
        rw [h3]; exact Q.add_le_add_left h2u _
      have h4_ub : (1 + Q.ofNat 2 * u + u * u) * (1 + Q.ofNat 2 * u + u * u) ≤
          1 + Q.ofNat 4 * u + Q.ofNat 16 * (u * u) := by
        have h_mid : (1 + Q.ofNat 2 * u + u * u) * (1 + Q.ofNat 2 * u + u * u) =
            1 + Q.ofNat 4 * u + (Q.ofNat 6 * (u * u) + Q.ofNat 4 * (u * u * u) + (u * u) * (u * u)) := by
          have h22 : Q.ofNat 2 + Q.ofNat 2 = Q.ofNat 4 := (Q.ofNat_add 2 2).symm
          have h411 : Q.ofNat 4 + 1 + 1 = Q.ofNat 6 := by
            apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          have h2x2 : Q.ofNat 2 * Q.ofNat 2 = Q.ofNat 4 := (Q.ofNat_mul 2 2).symm
          rw [Q.left_distrib, Q.left_distrib, Q.right_distrib, Q.right_distrib, Q.right_distrib,
              Q.right_distrib, Q.right_distrib, Q.right_distrib]
          simp only [Q.one_mul, Q.mul_one]
          have e1 : Q.ofNat 2 * u + Q.ofNat 2 * u = Q.ofNat 4 * u := by rw [← Q.right_distrib, h22]
          have e2 : Q.ofNat 2 * u * (Q.ofNat 2 * u) + u * u + u * u = Q.ofNat 6 * (u * u) := by
            have h4u : Q.ofNat 2 * u * (Q.ofNat 2 * u) = Q.ofNat 4 * (u * u) := by
              rw [← h2x2]; ac_rfl
            rw [h4u, ← h411, Q.right_distrib, Q.right_distrib, Q.one_mul]
          have e3 : Q.ofNat 2 * u * (u * u) + u * u * (Q.ofNat 2 * u) = Q.ofNat 4 * (u * u * u) := by
            have ha : Q.ofNat 2 * u * (u * u) = Q.ofNat 2 * (u * u * u) := by ac_rfl
            have hb : u * u * (Q.ofNat 2 * u) = Q.ofNat 2 * (u * u * u) := by ac_rfl
            rw [ha, hb, ← Q.right_distrib, h22]
          calc 1 + Q.ofNat 2 * u + u * u +
                (Q.ofNat 2 * u + Q.ofNat 2 * u * (Q.ofNat 2 * u) + u * u * (Q.ofNat 2 * u)) +
                (u * u + Q.ofNat 2 * u * (u * u) + u * u * (u * u))
              = 1 + (Q.ofNat 2 * u + Q.ofNat 2 * u) +
                ((Q.ofNat 2 * u * (Q.ofNat 2 * u) + u * u + u * u) +
                 (Q.ofNat 2 * u * (u * u) + u * u * (Q.ofNat 2 * u)) +
                 (u * u) * (u * u)) := by ac_rfl
            _ = 1 + Q.ofNat 4 * u + (Q.ofNat 6 * (u * u) + Q.ofNat 4 * (u * u * u) + (u * u) * (u * u)) := by
                rw [e1, e2, e3]
        rw [h_mid]; apply Q.add_le_add_left
        have hu3 : u * u * u ≤ u * u := by
          have := Q.mul_le_mul_of_nonneg_left hu1 (Q.mul_nonneg hu hu); rw [Q.mul_one] at this; exact this
        have hu4 : (u * u) * (u * u) ≤ u * u := by
          have hu2_1 : u * u ≤ 1 := Q.le_trans h2u hu1
          have := Q.mul_le_mul_of_nonneg_left hu2_1 (Q.mul_nonneg hu hu); rw [Q.mul_one] at this; exact this
        have hsum_le : Q.ofNat 6 * (u * u) + Q.ofNat 4 * (u * u * u) + (u * u) * (u * u) ≤
            Q.ofNat 11 * (u * u) := by
          have h11 : Q.ofNat 6 + Q.ofNat 4 + 1 = Q.ofNat 11 := by
            apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          have h1 := Q.add_le_add (Q.add_le_add (Q.le_refl (Q.ofNat 6 * (u * u)))
            (Q.mul_le_mul_of_nonneg_left hu3 (Q.ofNat_nonneg 4))) hu4
          have h2 : Q.ofNat 6 * (u * u) + Q.ofNat 4 * (u * u) + u * u = Q.ofNat 11 * (u * u) := by
            conv => lhs; rhs; rw [← Q.one_mul (u * u)]
            rw [← Q.right_distrib, ← Q.right_distrib, h11]
          rw [h2] at h1; exact h1
        exact Q.le_trans hsum_le (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 11 ≤ 16)) (Q.mul_nonneg hu hu))
      have h5 : 1 + Q.ofNat 4 * u + Q.ofNat 16 * (u * u) ≤ 1 + Q.ofNat 5 * u := by
        have h41 : Q.ofNat 5 * u = Q.ofNat 4 * u + u := by
          have : Q.ofNat 5 = Q.ofNat 4 + 1 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          rw [this, Q.right_distrib, Q.one_mul]
        rw [h41, ← Q.add_assoc]; exact Q.add_le_add_left h16u _
      exact Q.le_trans h4_ub h5
    have h1le1pu : 1 ≤ 1 + u := by have := Q.add_le_add_left hu 1; rw [Q.add_zero] at this; exact this
    have hs0_le2 : s0 ≤ (1 + u) * ((1 + u) * (a * a')) := by
      have := Q.mul_le_mul_of_nonneg_right h1le1pu (Q.mul_nonneg h1pu ha)
      rw [Q.one_mul] at this; exact Q.le_trans hm_a.2 this
    have hs2_hi : s2 ≤ (1 + u) * ((1 + u) * ((1 + u) * ((a * a' + c * c') + a * a'))) := by
      have hsum : s1 + s0 ≤ (1 + u) * ((1 + u) * ((a * a' + c * c') + a * a')) := by
        rw [Q.left_distrib, Q.left_distrib]; exact Q.add_le_add hs1_hi hs0_le2
      exact Q.le_trans hs2.2 (Q.mul_le_mul_of_nonneg_left hsum h1pu)
    have hsc_le3 : sc ≤ (1 + u) * ((1 + u) * ((1 + u) * (c * c'))) := by
      have h1 := Q.mul_le_mul_of_nonneg_right h1le1pu (Q.mul_nonneg h1pu hc); rw [Q.one_mul] at h1
      have h2 := Q.mul_le_mul_of_nonneg_right h1le1pu (Q.mul_nonneg h1pu (Q.mul_nonneg h1pu hc)); rw [Q.one_mul] at h2
      exact Q.le_trans hm_c.2 (Q.le_trans h1 h2)
    have hs3_hi : s3 ≤ (1 + u) * ((1 + u) * ((1 + u) * ((1 + u) * T))) := by
      have hsum : s2 + sc ≤ (1 + u) * ((1 + u) * ((1 + u) * T)) := by
        rw [← hT_eq, Q.left_distrib, Q.left_distrib, Q.left_distrib]
        exact Q.add_le_add hs2_hi hsc_le3
      exact Q.le_trans hs3.2 (Q.mul_le_mul_of_nonneg_left hsum h1pu)
    have hassoc : (1 + u) * ((1 + u) * ((1 + u) * ((1 + u) * T))) =
        ((1 + u) * ((1 + u) * ((1 + u) * (1 + u)))) * T := by ac_rfl
    rw [hassoc] at hs3_hi
    exact Q.le_trans hs3_hi (Q.mul_le_mul_of_nonneg_right h1p4 hT_nn)

/-- Bounds on `fdot4 p v (fmatvecDiag4 p d v)` for `d = (1, eps, 1, eps)`, `v = (a, c, a, c)`, `eps > 0`, `p ≥ 10`. -/
private theorem fdot4_matvec_pos_symm_bounds {p : Nat} (hp : 10 ≤ p) {eps a c : Q} (heps : 0 < eps) :
    let u := pow2 (-(p : Int))
    let T := 2 * (a * a + eps * (c * c))
    (1 - Q.ofNat 7 * u) * T ≤ fdot4 p ⟨a, c, a, c⟩ (fmatvecDiag4 p ⟨1, eps, 1, eps⟩ ⟨a, c, a, c⟩) ∧
    fdot4 p ⟨a, c, a, c⟩ (fmatvecDiag4 p ⟨1, eps, 1, eps⟩ ⟨a, c, a, c⟩) ≤ (1 + Q.ofNat 7 * u) * T := by
  intro u T
  have hu : 0 ≤ u := (pow2_pos _).1
  have h1mu : 0 ≤ 1 - u := by rw [Q.sub_nonneg]; exact pow2_le_pow2 (show -(p : Int) ≤ 0 by omega)
  have h1pu : 0 ≤ 1 + u := Q.add_nonneg (Q.ofNat_nonneg 1) hu
  have ha2 : 0 ≤ a * a := by
    cases Q.le_total 0 a with
    | inl h => exact Q.mul_nonneg h h
    | inr h =>
      have hn : 0 ≤ -a := by have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this
      rw [show a * a = (-a) * (-a) by rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]]
      exact Q.mul_nonneg hn hn
  have hc2 : 0 ≤ c * c := by
    cases Q.le_total 0 c with
    | inl h => exact Q.mul_nonneg h h
    | inr h =>
      have hn : 0 ≤ -c := by have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this
      rw [show c * c = (-c) * (-c) by rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]]
      exact Q.mul_nonneg hn hn
  -- Relate a * fmul 1 a and c * fmul eps c to a*a and eps*(c*c)
  have hfa : (1 - u) * (a * a) ≤ a * fmul p 1 a ∧ a * fmul p 1 a ≤ (1 + u) * (a * a) := by
    unfold fmul; rw [Q.one_mul]
    cases Q.le_total 0 a with
    | inl h =>
      have hb := fl_bounds_nonneg (p := p) h
      constructor
      · have := Q.mul_le_mul_of_nonneg_left hb.1 h; rw [show a * ((1 - u) * a) = (1 - u) * (a * a) by ac_rfl] at this; exact this
      · have := Q.mul_le_mul_of_nonneg_left hb.2 h; rw [show a * ((1 + u) * a) = (1 + u) * (a * a) by ac_rfl] at this; exact this
    | inr h =>
      have hn : 0 ≤ -a := by have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this
      have hb := fl_bounds_nonneg (p := p) hn
      rw [fl_neg] at hb
      have heq : a * fl p a = (-a) * (-(fl p a)) := by rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
      have haa : a * a = (-a) * (-a) := by rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
      rw [heq, haa]
      constructor
      · have := Q.mul_le_mul_of_nonneg_left hb.1 hn; rw [show (-a) * ((1 - u) * (-a)) = (1 - u) * ((-a) * (-a)) by ac_rfl] at this; exact this
      · have := Q.mul_le_mul_of_nonneg_left hb.2 hn; rw [show (-a) * ((1 + u) * (-a)) = (1 + u) * ((-a) * (-a)) by ac_rfl] at this; exact this
  have hfc : (1 - u) * (eps * (c * c)) ≤ c * fmul p eps c ∧ c * fmul p eps c ≤ (1 + u) * (eps * (c * c)) := by
    unfold fmul
    cases Q.le_total 0 c with
    | inl h =>
      have hb := fl_bounds_nonneg (p := p) (Q.mul_nonneg heps.1 h)
      constructor
      · have := Q.mul_le_mul_of_nonneg_left hb.1 h; rw [show c * ((1 - u) * (eps * c)) = (1 - u) * (eps * (c * c)) by ac_rfl] at this; exact this
      · have := Q.mul_le_mul_of_nonneg_left hb.2 h; rw [show c * ((1 + u) * (eps * c)) = (1 + u) * (eps * (c * c)) by ac_rfl] at this; exact this
    | inr h =>
      have hn : 0 ≤ -c := by have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this
      have hb := fl_bounds_nonneg (p := p) (Q.mul_nonneg heps.1 hn)
      rw [Q.mul_neg, fl_neg] at hb
      have heq : c * fl p (eps * c) = (-c) * (-(fl p (eps * c))) := by rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]
      have hcc : eps * (c * c) = (-c) * (-(eps * c)) := by rw [Q.neg_mul, Q.mul_neg, Q.neg_neg]; ac_rfl
      rw [heq, hcc]
      constructor
      · have := Q.mul_le_mul_of_nonneg_left hb.1 hn; rw [show (-c) * ((1 - u) * -(eps * c)) = (1 - u) * ((-c) * -(eps * c)) by ac_rfl] at this; exact this
      · have := Q.mul_le_mul_of_nonneg_left hb.2 hn; rw [show (-c) * ((1 + u) * -(eps * c)) = (1 + u) * ((-c) * -(eps * c)) by ac_rfl] at this; exact this
  have hdot := fdot4_pos_symm_bounds hp
    (Q.le_trans (Q.mul_nonneg h1mu ha2) hfa.1)
    (Q.le_trans (Q.mul_nonneg h1mu (Q.mul_nonneg heps.1 hc2)) hfc.1)
  have hT_nn : 0 ≤ T := Q.mul_nonneg (Q.ofNat_le.mpr (Nat.zero_le _))
    (Q.add_le_add ha2 (Q.mul_nonneg heps.1 hc2) |> fun t => by rw [Q.zero_add] at t; exact t)
  have h1m5_nn : 0 ≤ 1 - Q.ofNat 5 * u := by
    rw [Q.sub_nonneg]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 5 ≤ 1024)) hu) (Q.u_le_inv1024 hp)
  have h1p5_nn : 0 ≤ 1 + Q.ofNat 5 * u := Q.add_nonneg (Q.ofNat_nonneg 1) (Q.mul_nonneg (Q.ofNat_nonneg _) hu)
  have hsum_lo : (1 - u) * T ≤ 2 * (a * fmul p 1 a + c * fmul p eps c) := by
    dsimp only [T]
    have h1 : (1 - u) * (a * a + eps * (c * c)) ≤ a * fmul p 1 a + c * fmul p eps c := by
      rw [Q.left_distrib]; exact Q.add_le_add hfa.1 hfc.1
    have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.ofNat_nonneg 2)
    change (2 : Q) * ((1 - u) * (a * a + eps * (c * c))) ≤ (2 : Q) * (a * fmul p 1 a + c * fmul p eps c) at h2
    rw [show (2 : Q) * ((1 - u) * (a * a + eps * (c * c))) = (1 - u) * (2 * (a * a + eps * (c * c))) by ac_rfl] at h2
    exact h2
  have hsum_hi : 2 * (a * fmul p 1 a + c * fmul p eps c) ≤ (1 + u) * T := by
    dsimp only [T]
    have h1 : a * fmul p 1 a + c * fmul p eps c ≤ (1 + u) * (a * a + eps * (c * c)) := by
      rw [Q.left_distrib]; exact Q.add_le_add hfa.2 hfc.2
    have h2 := Q.mul_le_mul_of_nonneg_left h1 (Q.ofNat_nonneg 2)
    change (2 : Q) * (a * fmul p 1 a + c * fmul p eps c) ≤ (2 : Q) * ((1 + u) * (a * a + eps * (c * c))) at h2
    rw [show (2 : Q) * ((1 + u) * (a * a + eps * (c * c))) = (1 + u) * (2 * (a * a + eps * (c * c))) by ac_rfl] at h2
    exact h2
  constructor
  · have h6 : 1 - Q.ofNat 6 * u ≤ (1 - Q.ofNat 5 * u) * (1 - u) := by
      have := one_sub_mul_ge (p := p) (a := 5) (b := 1); rw [Q.ofNat_one, Q.one_mul] at this; exact this
    have h7 : 1 - Q.ofNat 7 * u ≤ 1 - Q.ofNat 6 * u := by
      rw [← Q.sub_nonneg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
      have h76 : Q.ofNat 7 * u = Q.ofNat 6 * u + u := by
        have : Q.ofNat 7 = Q.ofNat 6 + 1 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
        rw [this, Q.right_distrib, Q.one_mul]
      rw [h76, show 1 + -(Q.ofNat 6 * u) + (-1 + (Q.ofNat 6 * u + u)) = u + (1 + -1) + (Q.ofNat 6 * u + -(Q.ofNat 6 * u)) by ac_rfl,
          Q.add_neg_cancel, Q.add_neg_cancel, Q.add_zero, Q.add_zero]; exact hu
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.le_trans h7 h6) hT_nn)
      (by rw [Q.mul_assoc]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hsum_lo h1m5_nn) hdot.1)
  · have h7 : (1 + Q.ofNat 5 * u) * (1 + u) ≤ 1 + Q.ofNat 7 * u := by
      have := one_add_mul_le (p := p) (a := 5) (b := 1) hp (by decide); rw [Q.ofNat_one, Q.one_mul] at this; exact this
    exact Q.le_trans hdot.2 (Q.le_trans (Q.mul_le_mul_of_nonneg_left hsum_hi h1p5_nn)
      (by rw [← Q.mul_assoc]; exact Q.mul_le_mul_of_nonneg_right h7 hT_nn))

/-- Relative error bounds for `fdiv p num den` when `den` approximates `exactDen` within `± k * u`. -/
private theorem fdiv_rel_bounds {p k : Nat} (hp : 10 ≤ p) (hk : k ≤ 16)
    {num den exactDen : Q} (hnum : 0 < num) (hden_e : 0 < exactDen)
    (hlo : (1 - Q.ofNat k * pow2 (-(p : Int))) * exactDen ≤ den)
    (hhi : den ≤ (1 + Q.ofNat k * pow2 (-(p : Int))) * exactDen) :
    let u := pow2 (-(p : Int))
    (1 - Q.ofNat (k + 2) * u) * (num / exactDen) ≤ fdiv p num den ∧
    fdiv p num den ≤ (1 + Q.ofNat (k + 3) * u) * (num / exactDen) := by
  intro u
  have hu : 0 ≤ u := (pow2_pos _).1
  have h1mk : 0 < 1 - Q.ofNat k * u := by
    rw [Q.sub_pos]
    have hlt : Q.ofNat k * u < Q.ofNat 1024 * u :=
      Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by omega)) (pow2_pos _)
    exact Q.lt_of_lt_of_le hlt (Q.u_le_inv1024 hp)
  have hden_pos : 0 < den := Q.lt_of_lt_of_le (Q.mul_pos h1mk hden_e) hlo
  have hfl := fl_bounds_nonneg (p := p) (Q.div_pos hnum hden_pos).1
  have h1mu_nn : 0 ≤ 1 - u := by rw [Q.sub_nonneg]; exact pow2_le_pow2 (show -(p : Int) ≤ 0 by omega)
  have h1pu_nn : 0 ≤ 1 + u := Q.add_nonneg (Q.ofNat_nonneg 1) hu
  have hq_pos : 0 < num / exactDen := Q.div_pos hnum hden_e
  constructor
  · -- Lower: (1 - (k+2)u) * (num / exactDen) ≤ (1 - u) * (num / den) ≤ fdiv p num den
    -- Suffices (1 - (k+1)u) * (1 + ku) ≤ 1
    have hprod : (1 - Q.ofNat (k + 1) * u) * (1 + Q.ofNat k * u) ≤ 1 := by
      have hexp : (1 - Q.ofNat (k + 1) * u) * (1 + Q.ofNat k * u) =
          1 - u - (Q.ofNat (k + 1) * u) * (Q.ofNat k * u) := by
        rw [Q.left_distrib, Q.sub_mul, Q.sub_mul, Q.one_mul, Q.mul_one, Q.one_mul, Q.ofNat_add, Q.ofNat_one,
            Q.right_distrib, Q.one_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.sub_eq_add_neg, Q.neg_add]
        calc 1 + (-(Q.ofNat k * u) + -u) + (Q.ofNat k * u + -((Q.ofNat k * u + u) * (Q.ofNat k * u)))
            = 1 + -u + -((Q.ofNat k * u + u) * (Q.ofNat k * u)) + (Q.ofNat k * u + -(Q.ofNat k * u)) := by ac_rfl
          _ = 1 + -u + -((Q.ofNat k * u + u) * (Q.ofNat k * u)) := by rw [Q.add_neg_cancel, Q.add_zero]
      rw [hexp]
      have h1 := Q.sub_le_self (a := 1 - u) (Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg (k + 1)) hu)
        (Q.mul_nonneg (Q.ofNat_nonneg k) hu))
      exact Q.le_trans h1 (Q.sub_le_self hu)
    have hdiv_lo : (1 - Q.ofNat (k + 1) * u) * (num / exactDen) ≤ num / den := by
      have h1 : (1 - Q.ofNat (k + 1) * u) * (num / exactDen) * den ≤ num := by
        have h1mk1_nn : 0 ≤ 1 - Q.ofNat (k + 1) * u := by
          rw [Q.sub_nonneg]
          exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by omega : k + 1 ≤ 1024)) hu) (Q.u_le_inv1024 hp)
        have h2 := Q.mul_le_mul_of_nonneg_left hhi (Q.mul_nonneg h1mk1_nn hq_pos.1)
        have hre : (1 - Q.ofNat (k + 1) * u) * (num / exactDen) * ((1 + Q.ofNat k * u) * exactDen) =
            ((1 - Q.ofNat (k + 1) * u) * (1 + Q.ofNat k * u)) * num := by
          calc (1 - Q.ofNat (k + 1) * u) * (num / exactDen) * ((1 + Q.ofNat k * u) * exactDen)
              = ((1 - Q.ofNat (k + 1) * u) * (1 + Q.ofNat k * u)) * ((num / exactDen) * exactDen) := by ac_rfl
            _ = ((1 - Q.ofNat (k + 1) * u) * (1 + Q.ofNat k * u)) * num := by rw [Q.div_mul_cancel hden_e.2.symm]
        rw [hre] at h2
        have h3 := Q.mul_le_mul_of_nonneg_right hprod hnum.1
        rw [Q.one_mul] at h3
        exact Q.le_trans h2 h3
      have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos hden_pos).1
      rw [Q.mul_assoc, Q.mul_inv_cancel hden_pos.2.symm, Q.mul_one, ← Q.div_eq_mul_inv] at h2
      exact h2
    have hcomb : 1 - Q.ofNat (k + 2) * u ≤ (1 - u) * (1 - Q.ofNat (k + 1) * u) := by
      have := one_sub_mul_ge (p := p) (a := 1) (b := k + 1)
      rw [Q.ofNat_one, Q.one_mul, show 1 + (k + 1) = k + 2 by omega] at this; exact this
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hcomb hq_pos.1)
      (by rw [Q.mul_assoc]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hdiv_lo h1mu_nn) hfl.1)
  · -- Upper: fdiv p num den ≤ (1 + u) * (num / den) ≤ (1 + (k+3)u) * (num / exactDen)
    -- Suffices 1 ≤ (1 + (k+1)u) * (1 - ku)
    have hprod : 1 ≤ (1 + Q.ofNat (k + 1) * u) * (1 - Q.ofNat k * u) := by
      have hexp : (1 + Q.ofNat (k + 1) * u) * (1 - Q.ofNat k * u) =
          1 + (u - (Q.ofNat (k + 1) * u) * (Q.ofNat k * u)) := by
        rw [Q.mul_sub, Q.right_distrib, Q.right_distrib, Q.one_mul, Q.mul_one, Q.one_mul, Q.ofNat_add, Q.ofNat_one,
            Q.right_distrib, Q.one_mul, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        calc 1 + (Q.ofNat k * u + u) + -(Q.ofNat k * u + (Q.ofNat k * u + u) * (Q.ofNat k * u))
            = 1 + (u + -((Q.ofNat k * u + u) * (Q.ofNat k * u))) + (Q.ofNat k * u + -(Q.ofNat k * u)) := by
                rw [Q.neg_add]; ac_rfl
          _ = 1 + (u + -((Q.ofNat k * u + u) * (Q.ofNat k * u))) := by rw [Q.add_neg_cancel, Q.add_zero]
      rw [hexp]
      have hge0 : 0 ≤ u - (Q.ofNat (k + 1) * u) * (Q.ofNat k * u) := by
        rw [Q.sub_nonneg]
        have hre : (Q.ofNat (k + 1) * u) * (Q.ofNat k * u) = (Q.ofNat ((k + 1) * k) * u) * u := by
          rw [Q.ofNat_mul]; ac_rfl
        rw [hre]
        have hle1 : Q.ofNat ((k + 1) * k) * u ≤ 1 :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by have : (k + 1) * k ≤ 17 * 16 := Nat.mul_le_mul (by omega) hk; omega)) hu) (Q.u_le_inv1024 hp)
        have := Q.mul_le_mul_of_nonneg_right hle1 hu; rw [Q.one_mul] at this; exact this
      have := Q.add_le_add_left hge0 1; rw [Q.add_zero] at this; exact this
    have hdiv_hi : num / den ≤ (1 + Q.ofNat (k + 1) * u) * (num / exactDen) := by
      have h1 : num ≤ (1 + Q.ofNat (k + 1) * u) * (num / exactDen) * den := by
        have h1pk1_nn : 0 ≤ 1 + Q.ofNat (k + 1) * u :=
          Q.add_nonneg (Q.ofNat_nonneg 1) (Q.mul_nonneg (Q.ofNat_nonneg _) hu)
        have h2 := Q.mul_le_mul_of_nonneg_left hlo (Q.mul_nonneg h1pk1_nn hq_pos.1)
        have hre : (1 + Q.ofNat (k + 1) * u) * (num / exactDen) * ((1 - Q.ofNat k * u) * exactDen) =
            ((1 + Q.ofNat (k + 1) * u) * (1 - Q.ofNat k * u)) * num := by
          calc (1 + Q.ofNat (k + 1) * u) * (num / exactDen) * ((1 - Q.ofNat k * u) * exactDen)
              = ((1 + Q.ofNat (k + 1) * u) * (1 - Q.ofNat k * u)) * ((num / exactDen) * exactDen) := by ac_rfl
            _ = ((1 + Q.ofNat (k + 1) * u) * (1 - Q.ofNat k * u)) * num := by rw [Q.div_mul_cancel hden_e.2.symm]
        rw [hre] at h2
        have h3 := Q.mul_le_mul_of_nonneg_right hprod hnum.1
        rw [Q.one_mul] at h3
        exact Q.le_trans h3 h2
      have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos hden_pos).1
      rw [Q.mul_assoc, Q.mul_inv_cancel hden_pos.2.symm, Q.mul_one, ← Q.div_eq_mul_inv] at h2
      exact h2
    have hcomb : (1 + u) * (1 + Q.ofNat (k + 1) * u) ≤ 1 + Q.ofNat (k + 3) * u := by
      have := one_add_mul_le (p := p) (a := 1) (b := k + 1) hp (by omega)
      rw [Q.ofNat_one, Q.one_mul, show 1 + (k + 1) + 1 = k + 3 by omega] at this; exact this
    exact Q.le_trans hfl.2 (Q.le_trans (Q.mul_le_mul_of_nonneg_left hdiv_hi h1pu_nn)
      (by rw [← Q.mul_assoc]; exact Q.mul_le_mul_of_nonneg_right hcomb hq_pos.1))

/-- Algebraic identity for exact step-1 CG update. -/
private theorem thm3_exact_update_close (p s : Nat) (hp : 10 ≤ p) (hs_lo : p + 4 ≤ 2 * s) (hs_hi : s ≤ p - 3) :
    let u : Q := pow2 (-(p : Int))
    let eps : Q := pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))
    let x1v : Q := pow2 1 - pow2 (1 - (s : Int))
    let a1 : Q := pow2 (1 - (s : Int))
    let c1 : Q := pow2 1 - Q.ofNat 3 * pow2 (1 - (s : Int))
    let rr1 : Q := pow2 2 - pow2 (4 - (s : Int))
    let D : Q := 2 * (a1 * a1 + eps * (c1 * c1))
    0 < D ∧
    Q.abs (eps * (x1v + (rr1 / D) * c1) - 1) ≤ Q.ofNat 12 * u ∧
    Q.abs (x1v - (rr1 / D) * a1 - 1) ≤ pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 48 * pow2 (-(s : Int)) ∧
    pow2 ((s : Int) - 2) ≤ rr1 / D ∧
    rr1 / D ≤ pow2 (s : Int) := by
  intro u eps x1v a1 c1 rr1 D
  have hs7 : 7 ≤ s := by omega
  have heps_pos : 0 < eps := Q.lt_trans (pow2_pos (-(s : Int))) (by
    have := Q.add_lt_add_left (pow2_pos (-((p : Int) + 2))) (pow2 (-(s : Int)))
    rw [Q.add_zero] at this; exact this)
  have hc1_lo : pow2 0 < c1 := by
    dsimp only [c1]
    have h3lt : Q.ofNat 3 * pow2 (1 - (s : Int)) < pow2 0 := by
      have h4 : pow2 0 = Q.ofNat 4 * pow2 (-2) := by
        have : Q.ofNat 4 = pow2 2 := rfl; rw [this, ← pow2_add]; congr 1
      rw [h4]
      exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (pow2_le_pow2 (by omega)) (Q.ofNat_nonneg 3))
        (Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 3 < 4)) (pow2_pos _))
    have h1 := Q.add_lt_add_left (Q.neg_lt_neg h3lt) (pow2 1)
    rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h1
    have hhalf : pow2 1 - pow2 0 = pow2 0 := by
      rw [← pow2_pred_two 1, show (1 : Int) - 1 = 0 by omega, ← Q.half_add_half,
          Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hhalf] at h1; exact h1
  have hc1_hi : c1 < pow2 1 := by
    dsimp only [c1]; rw [← Q.sub_pos]
    have hre : pow2 1 - (pow2 1 - Q.ofNat 3 * pow2 (1 - (s : Int))) = Q.ofNat 3 * pow2 (1 - (s : Int)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
          show pow2 1 + (-pow2 1 + Q.ofNat 3 * pow2 (1 - (s : Int))) =
            Q.ofNat 3 * pow2 (1 - (s : Int)) + (pow2 1 + -pow2 1) by ac_rfl, Q.add_neg_cancel, Q.add_zero]
    rw [hre]; exact Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 3)) (pow2_pos _)
  have ha1_pos : 0 < a1 := pow2_pos _
  have hD_pos : 0 < D := Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 2))
    (Q.lt_trans (Q.mul_pos ha1_pos ha1_pos) (by
      have := Q.add_lt_add_left (Q.mul_pos heps_pos (Q.mul_pos (Q.lt_trans (pow2_pos 0) hc1_lo) (Q.lt_trans (pow2_pos 0) hc1_lo))) (a1 * a1)
      rw [Q.add_zero] at this; exact this))
  have hrr1_lo : pow2 1 < rr1 := by
    dsimp only [rr1]
    have h1 := Q.add_lt_add_left (Q.neg_lt_neg (pow2_lt_pow2 (show 4 - (s : Int) < 1 by omega))) (pow2 2)
    rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h1
    have hhalf : pow2 2 - pow2 1 = pow2 1 := by
      rw [← pow2_pred_two 2, show (2 : Int) - 1 = 1 by omega, ← Q.half_add_half,
          Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hhalf] at h1; exact h1
  have hrr1_hi : rr1 < pow2 2 := by
    dsimp only [rr1]; rw [← Q.sub_pos]
    have hre : pow2 2 - (pow2 2 - pow2 (4 - (s : Int))) = pow2 (4 - (s : Int)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg,
          show pow2 2 + (-pow2 2 + pow2 (4 - (s : Int))) = pow2 (4 - (s : Int)) + (pow2 2 + -pow2 2) by ac_rfl,
          Q.add_neg_cancel, Q.add_zero]
    rw [hre]; exact pow2_pos _
  -- Bounds on D: 2 * eps ≤ D ≤ 8 * eps + 8 * 2^(-2s) ≤ 9 * eps < 16 * 2^(-s)
  have hD_lo : pow2 (1 - (s : Int)) < D := by
    have h1 : pow2 (1 - (s : Int)) < 2 * (eps * (c1 * c1)) := by
      have hc2 : (1 : Q) < c1 * c1 := by
        have h1 : (1 : Q) < c1 := hc1_lo
        exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left h1.1 (pow2_pos 0).1)
          (Q.mul_lt_mul_of_pos_right h1 (Q.lt_trans (pow2_pos 0) h1)) |> fun t => by rw [pow2_zero, Q.one_mul] at t; exact t
      have he1 : pow2 (-(s : Int)) < eps := by
        dsimp only [eps]; have := Q.add_lt_add_left (pow2_pos (-((p : Int) + 2))) (pow2 (-(s : Int)))
        rw [Q.add_zero] at this; exact this
      have hec : pow2 (-(s : Int)) < eps * (c1 * c1) := by
        have := Q.mul_lt_mul_of_pos_left hc2 heps_pos; rw [Q.mul_one] at this; exact Q.lt_trans he1 this
      have h2p : (0 : Q) < 2 := Q.ofNat_lt.mpr (by decide)
      have h2 := Q.mul_lt_mul_of_pos_left hec h2p
      rw [Q.two_eq_pow2_one, ← pow2_add, show (1 : Int) + -(s : Int) = 1 - (s : Int) by omega] at h2
      exact h2
    have h2 : 2 * (eps * (c1 * c1)) < D := by
      dsimp only [D]; rw [Q.left_distrib]
      have := Q.add_lt_add_right (Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 2)) (Q.mul_pos ha1_pos ha1_pos)) (2 * (eps * (c1 * c1)))
      rw [Q.zero_add] at this; exact this
    exact Q.lt_trans h1 h2
  have hD_lo2 : pow2 (2 - (s : Int)) < D := by
    -- Actually c1 = 2 - 3*2^(1-s) > 3/2, so c1^2 > 9/4 > 2, so 2 * eps * c1^2 > 4 * 2^(-s) = 2^(2-s)!
    have hc_gt : Q.ofNat 3 * pow2 (-1) < c1 := by
      dsimp only [c1]
      have h3lt : Q.ofNat 3 * pow2 (1 - (s : Int)) < pow2 (-1) := by
        have h4 : pow2 (-1) = Q.ofNat 4 * pow2 (-3) := by
          have : Q.ofNat 4 = pow2 2 := rfl; rw [this, ← pow2_add]; congr 1
        rw [h4]
        exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (pow2_le_pow2 (by omega)) (Q.ofNat_nonneg 3))
          (Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 3 < 4)) (pow2_pos _))
      have h1 := Q.add_lt_add_left (Q.neg_lt_neg h3lt) (pow2 1)
      rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h1
      have h32 : pow2 1 - pow2 (-1) = Q.ofNat 3 * pow2 (-1) := by
        have h4 : pow2 1 = Q.ofNat 4 * pow2 (-1) := by
          have : Q.ofNat 4 = pow2 2 := rfl; rw [this, ← pow2_add]; congr 1
        have h31 : Q.ofNat 4 - 1 = Q.ofNat 3 := by
          apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw; decide
        rw [h4, show Q.ofNat 4 * pow2 (-1) - pow2 (-1) = Q.ofNat 4 * pow2 (-1) - 1 * pow2 (-1) by rw [Q.one_mul], ← Q.sub_mul, h31]
      rw [h32] at h1; exact h1
    have hc2_gt2 : (2 : Q) < c1 * c1 := by
      have h94 : (2 : Q) < (Q.ofNat 3 * pow2 (-1)) * (Q.ofNat 3 * pow2 (-1)) := by
        have h8 : (2 : Q) = Q.ofNat 8 * pow2 (-2) := by
          have : Q.ofNat 8 = pow2 3 := rfl; rw [this, ← pow2_add]; exact Q.two_eq_pow2_one
        have h9 : (Q.ofNat 3 * pow2 (-1)) * (Q.ofNat 3 * pow2 (-1)) = Q.ofNat 9 * pow2 (-2) := by
          have : Q.ofNat 3 * Q.ofNat 3 = Q.ofNat 9 := (Q.ofNat_mul 3 3).symm
          rw [show (Q.ofNat 3 * pow2 (-1)) * (Q.ofNat 3 * pow2 (-1)) =
            (Q.ofNat 3 * Q.ofNat 3) * (pow2 (-1) * pow2 (-1)) by ac_rfl, this, ← pow2_add]; rfl
        rw [h8, h9]; exact Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 8 < 9)) (pow2_pos _)
      have h32_pos : 0 < Q.ofNat 3 * pow2 (-1) := Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 3)) (pow2_pos _)
      have hsq := Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hc_gt.1 h32_pos.1)
        (Q.mul_lt_mul_of_pos_right hc_gt (Q.lt_trans h32_pos hc_gt))
      exact Q.lt_trans h94 hsq
    have he1 : pow2 (-(s : Int)) < eps := by
      dsimp only [eps]; have := Q.add_lt_add_left (pow2_pos (-((p : Int) + 2))) (pow2 (-(s : Int)))
      rw [Q.add_zero] at this; exact this
    have hec : pow2 (1 - (s : Int)) < eps * (c1 * c1) := by
      have h1 := Q.mul_lt_mul_of_pos_left hc2_gt2 heps_pos
      have h2p : (0 : Q) < 2 := Q.ofNat_lt.mpr (by decide)
      have h2 := Q.mul_lt_mul_of_pos_right he1 h2p
      rw [Q.mul_comm (pow2 _) 2, Q.two_eq_pow2_one, ← pow2_add, show (1 : Int) + -(s : Int) = 1 - (s : Int) by omega] at h2
      rw [Q.two_eq_pow2_one] at h1
      exact Q.lt_trans h2 h1
    have h2 : pow2 (2 - (s : Int)) < 2 * (eps * (c1 * c1)) := by
      have h2p : (0 : Q) < 2 := Q.ofNat_lt.mpr (by decide)
      have := Q.mul_lt_mul_of_pos_left hec h2p
      rw [Q.two_eq_pow2_one, ← pow2_add, show (1 : Int) + (1 - (s : Int)) = 2 - (s : Int) by omega] at this
      exact this
    have h3 : 2 * (eps * (c1 * c1)) < D := by
      dsimp only [D]; rw [Q.left_distrib]
      have := Q.add_lt_add_right (Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 2)) (Q.mul_pos ha1_pos ha1_pos)) (2 * (eps * (c1 * c1)))
      rw [Q.zero_add] at this; exact this
    exact Q.lt_trans h2 h3
  have hD_hi : D < pow2 (4 - (s : Int)) := by
    -- D = 2 * a1^2 + 2 * eps * c1^2 < 2 * 2^(2-2s) + 2 * (2^(1-s)) * 4 = 2^(3-2s) + 2^(4-s)
    -- Wait: eps < 2^(-s) + 2^(-s-4) < (3/2) * 2^(-s), c1 < 2, so 2 * eps * c1^2 < 12 * 2^(-s), plus 2*a1^2 < 2^(-s) => D < 13 * 2^(-s) < 16 * 2^(-s) = 2^(4-s)!
    have heps_lt : eps < Q.ofNat 3 * pow2 (-(s : Int) - 1) := by
      dsimp only [eps]
      have h1 : pow2 (-((p : Int) + 2)) < pow2 (-(s : Int) - 1) := pow2_lt_pow2 (by omega)
      have h2 := Q.add_lt_add_left h1 (pow2 (-(s : Int)))
      have h3 : pow2 (-(s : Int)) + pow2 (-(s : Int) - 1) = Q.ofNat 3 * pow2 (-(s : Int) - 1) := by
        rw [← pow2_pred_two (-(s : Int))]
        have : Q.ofNat 3 = (2 : Q) + 1 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
        rw [this, Q.right_distrib, Q.one_mul]
      rw [h3] at h2; exact h2
    have hc2_lt : c1 * c1 < pow2 2 := by
      have hc_nn : 0 ≤ c1 := (Q.lt_trans (pow2_pos 0) hc1_lo).1
      have := Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hc1_hi.1 hc_nn) (Q.mul_lt_mul_of_pos_right hc1_hi (pow2_pos 1))
      rw [← pow2_add] at this; exact this
    have hterm2 : 2 * (eps * (c1 * c1)) < Q.ofNat 12 * pow2 (-(s : Int)) := by
      have h1 : eps * (c1 * c1) < (Q.ofNat 3 * pow2 (-(s : Int) - 1)) * pow2 2 :=
        Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hc2_lt.1 heps_pos.1)
          (Q.mul_lt_mul_of_pos_right heps_lt (pow2_pos 2))
      have h2p : (0 : Q) < 2 := Q.ofNat_lt.mpr (by decide)
      have h2 := Q.mul_lt_mul_of_pos_left h1 h2p
      have h12 : 2 * (Q.ofNat 3 * pow2 (-(s : Int) - 1) * pow2 2) = Q.ofNat 12 * pow2 (-(s : Int)) := by
        have h34 : Q.ofNat 3 * 4 = Q.ofNat 12 := (Q.ofNat_mul 3 4).symm
        rw [Q.two_eq_pow2_one, show pow2 1 * (Q.ofNat 3 * pow2 (-(s : Int) - 1) * pow2 2) =
          Q.ofNat 3 * (pow2 1 * (pow2 (-(s : Int) - 1) * pow2 2)) by ac_rfl,
          ← pow2_add, ← pow2_add, show (1 : Int) + (-(s : Int) - 1 + 2) = 2 + -(s : Int) by omega,
          pow2_add, ← Q.mul_assoc, ← Q.four_eq_pow2_two, h34]
      rw [h12] at h2; exact h2
    have hterm1 : 2 * (a1 * a1) < pow2 (-(s : Int)) := by
      dsimp only [a1]; rw [Q.two_eq_pow2_one, ← pow2_add, ← pow2_add]
      exact pow2_lt_pow2 (by omega)
    dsimp only [D]; rw [Q.left_distrib]
    have hsum := Q.add_lt_add_right hterm1 (2 * (eps * (c1 * c1)))
    have hsum2 := Q.lt_trans hsum (Q.add_lt_add_left hterm2 (pow2 (-(s : Int))))
    have h13 : pow2 (-(s : Int)) + Q.ofNat 12 * pow2 (-(s : Int)) < pow2 (4 - (s : Int)) := by
      have h16 : pow2 (4 - (s : Int)) = Q.ofNat 16 * pow2 (-(s : Int)) := by
        have : Q.ofNat 16 = pow2 4 := by change pow2Nat 4 = pow2 4; rw [← pow2_ofNat]; rfl
        rw [this, ← pow2_add]; exact congrArg pow2 (by omega)
      have h13eq : pow2 (-(s : Int)) + Q.ofNat 12 * pow2 (-(s : Int)) = Q.ofNat 13 * pow2 (-(s : Int)) := by
        have : 1 + Q.ofNat 12 = Q.ofNat 13 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
        rw [← this, Q.right_distrib, Q.one_mul]
      rw [h13eq, h16]
      exact Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 13 < 16)) (pow2_pos _)
    exact Q.lt_trans hsum2 h13
  -- Bounds on rr1 / D: 2^(s-2) ≤ rr1 / D ≤ 2^s
  have hq_lo : pow2 ((s : Int) - 2) ≤ rr1 / D := by
    have h1 : pow2 ((s : Int) - 2) * D ≤ rr1 := by
      have h2 := Q.mul_lt_mul_of_pos_left hD_hi (pow2_pos ((s : Int) - 2))
      rw [← pow2_add, show ((s : Int) - 2) + (4 - (s : Int)) = 2 by omega] at h2
      -- Wait: hrr1_lo is pow2 1 < rr1, so use pow2 (s - 3) or refine hD_hi < 2^(3-s)?
      -- Check: D = 2*a1^2 + 2*eps*c1^2 < 2*2^(2-2s) + 2*(2^(-s)+2^(-p-2))*4 < 9 * 2^(-s)!
      -- Wait: 2^(s-2) * 9 * 2^(-s) = 9/4 = 2.25 < 4 - 2^(4-s) = rr1!
      -- Even simpler: rr1 ≥ 3 and D ≤ 10 * 2^(-s), so rr1 / D ≥ 3/10 * 2^s > 1/4 * 2^s = 2^(s-2)!
      have hrr1_ge3 : Q.ofNat 3 ≤ rr1 := by
        dsimp only [rr1]
        have hlt1 : pow2 (4 - (s : Int)) < pow2 0 := pow2_lt_pow2 (by omega)
        have h31 : pow2 2 - pow2 0 = Q.ofNat 3 := by
          rw [pow2_zero, ← Q.four_eq_pow2_two]
          apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw; decide
        have h3 := Q.add_lt_add_left (Q.neg_lt_neg hlt1) (pow2 2)
        rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg, h31] at h3; exact h3.1
      have hD_lt12 : D < Q.ofNat 12 * pow2 (-(s : Int)) := by
        -- eps < (17/16) * 2^(-s), c1^2 < 4 => 2 * eps * c1^2 < (17/2) * 2^(-s) = 8.5 * 2^(-s); 2*a1^2 < 2^(-s) => D < 10 * 2^(-s) < 12 * 2^(-s)
        have heps_lt : eps < Q.ofNat 5 * pow2 (-(s : Int) - 2) := by
          dsimp only [eps]
          have h1 : pow2 (-((p : Int) + 2)) < pow2 (-(s : Int) - 2) := pow2_lt_pow2 (by omega)
          have h2 := Q.add_lt_add_left h1 (pow2 (-(s : Int)))
          have h5 : pow2 (-(s : Int)) + pow2 (-(s : Int) - 2) = Q.ofNat 5 * pow2 (-(s : Int) - 2) := by
            have h4 : pow2 (-(s : Int)) = Q.ofNat 4 * pow2 (-(s : Int) - 2) := by
              have : Q.ofNat 4 = pow2 2 := rfl; rw [this, ← pow2_add]; congr 1; omega
            have h41 : Q.ofNat 4 + 1 = Q.ofNat 5 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
            rw [h4, ← h41, Q.right_distrib, Q.one_mul]
          rw [h5] at h2; exact h2
        have hc2_lt : c1 * c1 < pow2 2 := by
          have hc_nn : 0 ≤ c1 := (Q.lt_trans (pow2_pos 0) hc1_lo).1
          have := Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hc1_hi.1 hc_nn) (Q.mul_lt_mul_of_pos_right hc1_hi (pow2_pos 1))
          rw [← pow2_add] at this; exact this
        have ht2 : 2 * (eps * (c1 * c1)) < Q.ofNat 10 * pow2 (-(s : Int)) := by
          have h1 : eps * (c1 * c1) < (Q.ofNat 5 * pow2 (-(s : Int) - 2)) * pow2 2 :=
            Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hc2_lt.1 heps_pos.1)
              (Q.mul_lt_mul_of_pos_right heps_lt (pow2_pos 2))
          have h2p : (0 : Q) < 2 := Q.ofNat_lt.mpr (by decide)
          have h2 := Q.mul_lt_mul_of_pos_left h1 h2p
          have h10 : 2 * (Q.ofNat 5 * pow2 (-(s : Int) - 2) * pow2 2) = Q.ofNat 10 * pow2 (-(s : Int)) := by
            have h25 : (2 : Q) * Q.ofNat 5 = Q.ofNat 10 := (Q.ofNat_mul 2 5).symm
            rw [show (2 : Q) * (Q.ofNat 5 * pow2 (-(s : Int) - 2) * pow2 2) =
              ((2 : Q) * Q.ofNat 5) * (pow2 (-(s : Int) - 2) * pow2 2) by ac_rfl,
              h25, ← pow2_add, show (-(s : Int) - 2) + 2 = -(s : Int) by omega]
          rw [h10] at h2; exact h2
        have ht1 : 2 * (a1 * a1) < pow2 (-(s : Int)) := by
          dsimp only [a1]; rw [Q.two_eq_pow2_one, ← pow2_add, ← pow2_add]; exact pow2_lt_pow2 (by omega)
        dsimp only [D]; rw [Q.left_distrib]
        have hsum := Q.lt_trans (Q.add_lt_add_right ht1 _) (Q.add_lt_add_left ht2 _)
        have h11 : pow2 (-(s : Int)) + Q.ofNat 10 * pow2 (-(s : Int)) = Q.ofNat 11 * pow2 (-(s : Int)) := by
          have : 1 + Q.ofNat 10 = Q.ofNat 11 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          rw [← this, Q.right_distrib, Q.one_mul]
        rw [h11] at hsum
        exact Q.lt_trans hsum (Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 11 < 12)) (pow2_pos _))
      have hmul := Q.mul_lt_mul_of_pos_left hD_lt12 (pow2_pos ((s : Int) - 2))
      have h3eq : pow2 ((s : Int) - 2) * (Q.ofNat 12 * pow2 (-(s : Int))) = Q.ofNat 3 := by
        have h12 : Q.ofNat 12 = Q.ofNat 3 * pow2 2 := by
          rw [← Q.four_eq_pow2_two]; exact (Q.ofNat_mul 3 4).symm
        rw [h12, show pow2 ((s : Int) - 2) * (Q.ofNat 3 * pow2 2 * pow2 (-(s : Int))) =
          Q.ofNat 3 * (pow2 ((s : Int) - 2) * pow2 2 * pow2 (-(s : Int))) by ac_rfl,
          ← pow2_add, ← pow2_add, show ((s : Int) - 2) + 2 + -(s : Int) = 0 by omega, pow2_zero, Q.mul_one]
      rw [h3eq] at hmul
      exact Q.le_trans hmul.1 hrr1_ge3
    have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos hD_pos).1
    rw [Q.mul_assoc, Q.mul_inv_cancel hD_pos.2.symm, Q.mul_one, ← Q.div_eq_mul_inv] at h2
    exact h2
  have hq_hi : rr1 / D ≤ pow2 (s : Int) := by
    have h1 : rr1 ≤ pow2 (s : Int) * D := by
      have h2 := Q.mul_lt_mul_of_pos_left hD_lo2 (pow2_pos (s : Int))
      rw [← pow2_add, show (s : Int) + (2 - (s : Int)) = 2 by omega] at h2
      exact (Q.lt_trans hrr1_hi h2).1
    have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos hD_pos).1
    rw [Q.mul_assoc, Q.mul_inv_cancel hD_pos.2.symm, Q.mul_one, ← Q.div_eq_mul_inv] at h2
    exact h2
  -- Key algebraic identity 1: |eps * (x1v + (rr1 / D) * c1) - 1| ≤ 12 * u
  let t : Q := pow2 (-(s : Int))
  let δ : Q := pow2 (-((p : Int) + 2))
  have ht_pos : 0 < t := pow2_pos _
  have hδ_pos : 0 < δ := pow2_pos _
  have ht_le : t ≤ pow2 (-7) := pow2_le_pow2 (by omega)
  have ht2_le : t * t ≤ pow2 (-4) * u := by
    dsimp only [t, u]; rw [← pow2_add, ← pow2_add]; exact pow2_le_pow2 (by omega)
  have hδ_eq : δ = pow2 (-2) * u := by
    dsimp only [δ, u]; rw [← pow2_add]; congr 1; omega
  have heps_le2t : eps ≤ 2 * t := by
    dsimp only [eps, t]
    have h1 : pow2 (-((p : Int) + 2)) ≤ pow2 (-(s : Int)) := pow2_le_pow2 (by omega)
    have h2 := Q.add_le_add_left h1 (pow2 (-(s : Int)))
    rw [Q.half_add_half] at h2; exact h2
  have ha1_eq : a1 = 2 * t := by
    dsimp only [a1, t]; rw [Q.two_eq_pow2_one, ← pow2_add]; exact congrArg pow2 (by omega)
  have hx1v_eq : x1v = 2 - 2 * t := by dsimp only [x1v]; rw [← ha1_eq, Q.two_eq_pow2_one]
  have hc1_eq : c1 = 2 - Q.ofNat 6 * t := by
    dsimp only [c1]; rw [show pow2 (1 - (s : Int)) = a1 from rfl, ha1_eq, ← Q.mul_assoc,
      show Q.ofNat 3 * 2 = Q.ofNat 6 from (Q.ofNat_mul 3 2).symm, Q.two_eq_pow2_one]
  have hrr1_eq : rr1 = 4 - Q.ofNat 16 * t := by
    dsimp only [rr1, t]
    have h16 : pow2 (4 - (s : Int)) = Q.ofNat 16 * pow2 (-(s : Int)) := by
      have : Q.ofNat 16 = pow2 4 := by change pow2Nat 4 = pow2 4; rw [← pow2_ofNat]; rfl
      rw [this, ← pow2_add]; exact congrArg pow2 (by omega)
    rw [h16, Q.four_eq_pow2_two]
  have hpoly1 : ∀ e t : Q,
      let x1 := (2 : Q) - 2 * t
      let a := 2 * t
      let c := (2 : Q) - Q.ofNat 6 * t
      let r := (4 : Q) - Q.ofNat 16 * t
      let d := 2 * (a * a + e * (c * c))
      e * x1 * d + e * r * c - d =
        Q.ofNat 8 * ((e - t) * (2 * e + t) +
          e * (t * t) * (Q.ofNat 5 - 2 * t) +
          2 * (e * e) * t * (-(Q.ofNat 7) + Q.ofNat 15 * t - Q.ofNat 9 * (t * t))) := by
    intro e t
    induction e using Quotient.ind with | _ e =>
    induction t using Quotient.ind with | _ t =>
    apply Quotient.sound; show qEquiv _ _
    unfold qEquiv qAddRaw qNegRaw qMulRaw
    simp only [Int.natCast_mul]
    grind
  have hpoly2 : ∀ e t : Q,
      let x1 := (2 : Q) - 2 * t
      let a := 2 * t
      let c := (2 : Q) - Q.ofNat 6 * t
      let r := (4 : Q) - Q.ofNat 16 * t
      let d := 2 * (a * a + e * (c * c))
      (x1 - 1) * d - r * a =
        Q.ofNat 8 * ((e - t) + Q.ofNat 5 * (t * t) - Q.ofNat 8 * e * t +
          Q.ofNat 21 * e * (t * t) - 2 * (t * t * t) - Q.ofNat 18 * e * (t * t * t)) := by
    intro e t
    induction e using Quotient.ind with | _ e =>
    induction t using Quotient.ind with | _ t =>
    apply Quotient.sound; show qEquiv _ _
    unfold qEquiv qAddRaw qNegRaw qMulRaw
    simp only [Int.natCast_mul]
    grind
  have heps_sub_t : eps - t = δ := by
    dsimp only [eps, t, δ]; rw [Q.sub_eq_add_neg, show pow2 (-(s : Int)) + pow2 (-((p : Int) + 2)) + -pow2 (-(s : Int)) =
      pow2 (-((p : Int) + 2)) + (pow2 (-(s : Int)) + -pow2 (-(s : Int))) by ac_rfl, Q.add_neg_cancel, Q.add_zero]
  have hD_ge4t : 4 * t < D := by
    have : 4 * t = pow2 (2 - (s : Int)) := by
      dsimp only [t]; rw [Q.four_eq_pow2_two, ← pow2_add]; exact congrArg pow2 (by omega)
    rw [this]; exact hD_lo2
  have hupd1 : Q.abs (eps * (x1v + (rr1 / D) * c1) - 1) ≤ Q.ofNat 12 * u := by
    have hmul_D : (eps * (x1v + (rr1 / D) * c1) - 1) * D = eps * x1v * D + eps * rr1 * c1 - D := by
      rw [Q.sub_mul, Q.one_mul, Q.left_distrib, Q.right_distrib, Q.mul_assoc eps x1v D]
      congr 1; congr 1
      calc eps * ((rr1 / D) * c1) * D = eps * ((rr1 / D) * D) * c1 := by ac_rfl
        _ = eps * rr1 * c1 := by rw [Q.div_mul_cancel hD_pos.2.symm]
    have hD_eq : D = 2 * ((2 * t) * (2 * t) + eps * ((2 - Q.ofNat 6 * t) * (2 - Q.ofNat 6 * t))) := by
      dsimp only [D]; rw [ha1_eq, hc1_eq]
    have hN_eq : (eps * (x1v + (rr1 / D) * c1) - 1) * D =
        Q.ofNat 8 * (δ * (2 * eps + t) +
          eps * (t * t) * (Q.ofNat 5 - 2 * t) +
          2 * (eps * eps) * t * (-(Q.ofNat 7) + Q.ofNat 15 * t - Q.ofNat 9 * (t * t))) := by
      rw [hmul_D, hx1v_eq, hc1_eq, hrr1_eq, hD_eq, hpoly1 eps t, heps_sub_t]
    -- Bound the 3 terms inside Q.ofNat 8 * (...) by 6 * t * u
    have hb1 : Q.abs (δ * (2 * eps + t)) ≤ t * u := by
      have hnn : 0 ≤ δ * (2 * eps + t) :=
        Q.mul_nonneg hδ_pos.1 (Q.add_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 2) heps_pos.1) ht_pos.1)
      rw [Q.abs_of_nonneg hnn]
      have h2et : 2 * eps + t ≤ 5 * t := by
        have h1 : 2 * eps ≤ 4 * t := by
          have := Q.mul_le_mul_of_nonneg_left heps_le2t (Q.ofNat_nonneg 2)
          change (2 : Q) * eps ≤ (2 : Q) * (2 * t) at this
          rw [← Q.mul_assoc, show (2 : Q) * 2 = 4 by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; decide] at this
          exact this
        have h41 : (4 : Q) * t + t = 5 * t := by
          have : (4 : Q) + 1 = 5 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          rw [← this, Q.right_distrib, Q.one_mul]
        rw [← h41]; exact Q.add_le_add_right h1 t
      -- Actually 2*eps + t ≤ 4*t is NOT true since 2*eps = 2t + 2δ, so 2*eps + t = 3t + 2δ ≤ 4t!
      have h3t : 2 * eps + t ≤ 4 * t := by
        have h2d : 2 * δ ≤ t := by
          dsimp only [δ, t]; rw [Q.two_eq_pow2_one, ← pow2_add]; exact pow2_le_pow2 (by omega)
        have hex : 2 * eps + t = 3 * t + 2 * δ := by
          have : eps = t + δ := rfl
          have h21 : (2 : Q) * t + t = 3 * t := by
            have : (2 : Q) + 1 = 3 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
            rw [← this, Q.right_distrib, Q.one_mul]
          rw [this, Q.left_distrib, show 2 * t + 2 * δ + t = (2 * t + t) + 2 * δ by ac_rfl, h21]
        have h31 : (3 : Q) * t + t = 4 * t := by
          have : (3 : Q) + 1 = 4 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          rw [← this, Q.right_distrib, Q.one_mul]
        rw [hex, ← h31]; exact Q.add_le_add_left h2d _
      have h1 := Q.mul_le_mul_of_nonneg_left h3t hδ_pos.1
      have h4eq : δ * (4 * t) = t * u := by
        rw [hδ_eq, show pow2 (-2) * u * (4 * t) = (4 * pow2 (-2)) * (t * u) by ac_rfl,
            Q.four_eq_pow2_two, ← pow2_add, show (2 : Int) + -2 = 0 by omega, pow2_zero, Q.one_mul]
      rw [h4eq] at h1; exact h1
    have hb2 : Q.abs (eps * (t * t) * (Q.ofNat 5 - 2 * t)) ≤ t * u := by
      have h5m_nn : 0 ≤ Q.ofNat 5 - 2 * t := by
        rw [Q.sub_nonneg]
        have h1 : 2 * t ≤ 1 := by
          dsimp only [t]; rw [Q.two_eq_pow2_one, ← pow2_add, ← pow2_zero]; exact pow2_le_pow2 (by omega)
        exact Q.le_trans h1 (Q.ofNat_le.mpr (by decide : 1 ≤ 5))
      have hnn : 0 ≤ eps * (t * t) * (Q.ofNat 5 - 2 * t) :=
        Q.mul_nonneg (Q.mul_nonneg heps_pos.1 (Q.mul_nonneg ht_pos.1 ht_pos.1)) h5m_nn
      rw [Q.abs_of_nonneg hnn]
      have h1 : eps * (t * t) * (Q.ofNat 5 - 2 * t) ≤ (2 * t) * (pow2 (-4) * u) * Q.ofNat 5 :=
        Q.mul_le_mul_nonneg (Q.mul_nonneg heps_pos.1 (Q.mul_nonneg ht_pos.1 ht_pos.1)) h5m_nn
          (Q.mul_le_mul_nonneg heps_pos.1 (Q.mul_nonneg ht_pos.1 ht_pos.1) heps_le2t ht2_le)
          (Q.sub_le_self (Q.mul_nonneg (Q.ofNat_nonneg 2) ht_pos.1))
      have h10 : 2 * t * (pow2 (-4) * u) * Q.ofNat 5 = (Q.ofNat 10 * pow2 (-4)) * (t * u) := by
        have h25 : (2 : Q) * Q.ofNat 5 = Q.ofNat 10 := (Q.ofNat_mul 2 5).symm
        rw [show 2 * t * (pow2 (-4) * u) * Q.ofNat 5 = ((2 : Q) * Q.ofNat 5 * pow2 (-4)) * (t * u) by ac_rfl, h25]
      have h10le : Q.ofNat 10 * pow2 (-4) ≤ 1 := by
        have h16 : Q.ofNat 16 * pow2 (-4) = 1 := by
          have : Q.ofNat 16 = pow2 4 := by change pow2Nat 4 = pow2 4; rw [← pow2_ofNat]; rfl
          rw [this, ← pow2_add, show (4 : Int) + -4 = 0 by omega, pow2_zero]
        rw [← h16]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 10 ≤ 16)) (pow2_pos _).1
      rw [h10] at h1
      exact Q.le_trans h1 (by have := Q.mul_le_mul_of_nonneg_right h10le (Q.mul_nonneg ht_pos.1 (pow2_pos (-(p : Int))).1); rw [Q.one_mul] at this; exact this)
    have hb3 : Q.abs (2 * (eps * eps) * t * (-(Q.ofNat 7) + Q.ofNat 15 * t - Q.ofNat 9 * (t * t))) ≤ Q.ofNat 4 * (t * u) := by
      have hmid_abs : Q.abs (-(Q.ofNat 7) + Q.ofNat 15 * t - Q.ofNat 9 * (t * t)) ≤ Q.ofNat 8 := by
        -- Notice -8 ≤ -7 + 15t - 9t^2 ≤ 8 since 0 < 15t ≤ 1 and 0 < 9t^2 ≤ 1
        have h15t : Q.ofNat 15 * t ≤ 1 := by
          have h128 : Q.ofNat 128 * pow2 (-7) = 1 := by
            have : Q.ofNat 128 = pow2 7 := by change pow2Nat 7 = pow2 7; rw [← pow2_ofNat]; rfl
            rw [this, ← pow2_add, show (7 : Int) + -7 = 0 by omega, pow2_zero]
          rw [← h128]
          exact Q.mul_le_mul_nonneg (Q.ofNat_nonneg 15) ht_pos.1 (Q.ofNat_le.mpr (by decide : 15 ≤ 128)) ht_le
        have h9t2 : Q.ofNat 9 * (t * t) ≤ 1 := by
          have ht1 : t ≤ 1 := Q.le_trans ht_le (by rw [← pow2_zero]; exact pow2_le_pow2 (by omega))
          have ht2 : t * t ≤ t := by have := Q.mul_le_mul_of_nonneg_left ht1 ht_pos.1; rw [Q.mul_one] at this; exact this
          exact Q.le_trans (Q.mul_le_mul_nonneg (Q.ofNat_nonneg 9) (Q.mul_nonneg ht_pos.1 ht_pos.1)
            (Q.ofNat_le.mpr (by decide : 9 ≤ 15)) ht2) h15t
        rw [Q.abs_le]
        constructor
        · have h87 : -(Q.ofNat 8) = -(Q.ofNat 7) + -1 := by
            have : Q.ofNat 8 = Q.ofNat 7 + 1 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
            rw [this, Q.neg_add]
          rw [h87, Q.sub_eq_add_neg, Q.add_assoc (-(Q.ofNat 7))]
          apply Q.add_le_add_left
          have h1 := Q.add_le_add (Q.mul_nonneg (Q.ofNat_nonneg 15) ht_pos.1) (Q.neg_le_neg h9t2)
          rw [Q.zero_add] at h1; exact h1
        · have h1 : -(Q.ofNat 7) + Q.ofNat 15 * t - Q.ofNat 9 * (t * t) ≤ -(Q.ofNat 7) + 1 :=
            Q.le_trans (Q.sub_le_self (Q.mul_nonneg (Q.ofNat_nonneg 9) (Q.mul_nonneg ht_pos.1 ht_pos.1)))
              (Q.add_le_add_left h15t _)
          have h2 : -(Q.ofNat 7) + 1 ≤ Q.ofNat 8 := by
            change (-7 * 1 + 1 * 1) * 1 ≤ 8 * 1; omega
          exact Q.le_trans h1 h2
      have h2nn : (0 : Q) ≤ 2 := Q.ofNat_nonneg 2
      rw [Q.abs_mul, Q.abs_of_nonneg (Q.mul_nonneg (Q.mul_nonneg h2nn (Q.mul_nonneg heps_pos.1 heps_pos.1)) ht_pos.1)]
      have heps2 : eps * eps ≤ 4 * (t * t) := by
        have := Q.mul_le_mul_nonneg heps_pos.1 heps_pos.1 heps_le2t heps_le2t
        have h4 : (2 * t) * (2 * t) = 4 * (t * t) := by
          have : (2 : Q) * 2 = 4 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; decide
          rw [← this]; ac_rfl
        rw [h4] at this; exact this
      have h2e2t : 2 * (eps * eps) * t ≤ 8 * t * (pow2 (-4) * u) := by
        have h1 := Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_left heps2 h2nn) ht_pos.1
        have h8 : 2 * (4 * (t * t)) * t = 8 * t * (t * t) := by
          have : (2 : Q) * 4 = 8 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; decide
          rw [← this]; ac_rfl
        rw [h8] at h1
        have h8nn : (0 : Q) ≤ 8 := Q.ofNat_nonneg 8
        exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left ht2_le (Q.mul_nonneg h8nn ht_pos.1))
      have hprod := Q.mul_le_mul_nonneg
        (Q.mul_nonneg (Q.mul_nonneg h2nn (Q.mul_nonneg heps_pos.1 heps_pos.1)) ht_pos.1)
        (Q.abs_nonneg _) h2e2t hmid_abs
      have h4eq : 8 * t * (pow2 (-4) * u) * Q.ofNat 8 = Q.ofNat 4 * (t * u) := by
        have h64 : (8 : Q) * Q.ofNat 8 * pow2 (-4) = Q.ofNat 4 := by
          rw [Q.eight_eq_pow2_three, show Q.ofNat 8 = pow2 3 from Q.eight_eq_pow2_three,
              ← pow2_add, ← pow2_add, show (3 : Int) + 3 + -4 = 2 by omega]
          exact Q.four_eq_pow2_two.symm
        rw [show 8 * t * (pow2 (-4) * u) * Q.ofNat 8 = ((8 : Q) * Q.ofNat 8 * pow2 (-4)) * (t * u) by ac_rfl, h64]
      rw [h4eq] at hprod; exact hprod
    have hN_abs : Q.abs ((eps * (x1v + (rr1 / D) * c1) - 1) * D) ≤ Q.ofNat 48 * (t * u) := by
      rw [hN_eq, Q.abs_mul, Q.abs_of_nonneg (Q.ofNat_nonneg 8)]
      have hsum_abs : Q.abs (δ * (2 * eps + t) + eps * (t * t) * (Q.ofNat 5 - 2 * t) +
          2 * (eps * eps) * t * (-(Q.ofNat 7) + Q.ofNat 15 * t - Q.ofNat 9 * (t * t))) ≤ Q.ofNat 6 * (t * u) := by
        have h1 := Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hb1 hb2)) hb3)
        have h6 : t * u + t * u + Q.ofNat 4 * (t * u) = Q.ofNat 6 * (t * u) := by
          have : (1 : Q) + 1 + Q.ofNat 4 = Q.ofNat 6 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          rw [← this, Q.right_distrib, Q.right_distrib, Q.one_mul]
        rw [h6] at h1; exact h1
      have h48 : Q.ofNat 8 * (Q.ofNat 6 * (t * u)) = Q.ofNat 48 * (t * u) := by
        rw [← Q.mul_assoc, ← Q.ofNat_mul]
      rw [← h48]; exact Q.mul_le_mul_of_nonneg_left hsum_abs (Q.ofNat_nonneg 8)
    -- Divide by D > 4 * t
    rw [Q.abs_mul, Q.abs_of_nonneg hD_pos.1] at hN_abs
    have h48_lt : Q.ofNat 48 * (t * u) ≤ Q.ofNat 12 * u * D := by
      have h1 := Q.mul_le_mul_of_nonneg_left hD_ge4t.1 (Q.mul_nonneg (Q.ofNat_nonneg 12) (pow2_pos (-(p : Int))).1)
      have h48 : Q.ofNat 12 * u * (4 * t) = Q.ofNat 48 * (t * u) := by
        have : Q.ofNat 12 * 4 = Q.ofNat 48 := (Q.ofNat_mul 12 4).symm
        rw [show Q.ofNat 12 * u * (4 * t) = (Q.ofNat 12 * 4) * (t * u) by ac_rfl, this]
      rw [h48] at h1; exact h1
    have hfin := Q.mul_le_mul_of_nonneg_right (Q.le_trans hN_abs h48_lt) (Q.inv_pos hD_pos).1
    rw [Q.mul_assoc (Q.abs _), Q.mul_assoc (Q.ofNat 12 * u), Q.mul_inv_cancel hD_pos.2.symm, Q.mul_one, Q.mul_one] at hfin
    exact hfin
  -- Key algebraic identity 2: |x1v - (rr1 / D) * a1 - 1| ≤ 2^(s - p - 1) + 48 * t
  have hupd2 : Q.abs (x1v - (rr1 / D) * a1 - 1) ≤ pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 48 * t := by
    have hmul_D : (x1v - (rr1 / D) * a1 - 1) * D = (x1v - 1) * D - rr1 * a1 := by
      have hre : x1v - (rr1 / D) * a1 - 1 = (x1v - 1) - (rr1 / D) * a1 := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg]; ac_rfl
      rw [hre, Q.sub_mul]
      congr 1
      calc (rr1 / D) * a1 * D = ((rr1 / D) * D) * a1 := by ac_rfl
        _ = rr1 * a1 := by rw [Q.div_mul_cancel hD_pos.2.symm]
    have hD_eq : D = 2 * ((2 * t) * (2 * t) + eps * ((2 - Q.ofNat 6 * t) * (2 - Q.ofNat 6 * t))) := by
      dsimp only [D]; rw [ha1_eq, hc1_eq]
    have hN_eq : (x1v - (rr1 / D) * a1 - 1) * D =
        Q.ofNat 8 * (δ + Q.ofNat 5 * (t * t) - Q.ofNat 8 * eps * t +
          Q.ofNat 21 * eps * (t * t) - 2 * (t * t * t) - Q.ofNat 18 * eps * (t * t * t)) := by
      rw [hmul_D, hx1v_eq, ha1_eq, hrr1_eq, hD_eq, hpoly2 eps t, heps_sub_t]
    have ht1 : t ≤ 1 := Q.le_trans ht_le (by rw [← pow2_zero]; exact pow2_le_pow2 (by omega))
    have het_le : eps * t ≤ 2 * (t * t) := by
      have := Q.mul_le_mul_of_nonneg_right heps_le2t ht_pos.1
      rw [Q.mul_assoc] at this; exact this
    have ht_cub : Q.ofNat 128 * (t * t * t) ≤ t * t := by
      have h128 : Q.ofNat 128 * t ≤ 1 := by
        have h1 : Q.ofNat 128 * pow2 (-7) = 1 := by
          have : Q.ofNat 128 = pow2 7 := by change pow2Nat 7 = pow2 7; rw [← pow2_ofNat]; rfl
          rw [this, ← pow2_add, show (7 : Int) + -7 = 0 by omega, pow2_zero]
        rw [← h1]; exact Q.mul_le_mul_of_nonneg_left ht_le (Q.ofNat_nonneg 128)
      have := Q.mul_le_mul_of_nonneg_right h128 (Q.mul_nonneg ht_pos.1 ht_pos.1)
      rw [Q.one_mul] at this
      rw [show Q.ofNat 128 * (t * t * t) = Q.ofNat 128 * t * (t * t) by ac_rfl]; exact this
    have hinner24 : Q.abs (δ + Q.ofNat 5 * (t * t) - Q.ofNat 8 * eps * t +
        Q.ofNat 21 * eps * (t * t) - 2 * (t * t * t) - Q.ofNat 18 * eps * (t * t * t)) ≤
        δ + Q.ofNat 24 * (t * t) := by
      have habs_sub : ∀ x y : Q, Q.abs (x - y) ≤ Q.abs x + Q.abs y := fun x y => by
        rw [Q.sub_eq_add_neg]; exact Q.le_trans (Q.abs_add_le x (-y)) (by rw [Q.abs_neg]; exact Q.le_refl _)
      have htot := Q.le_trans (habs_sub _ (Q.ofNat 18 * eps * (t * t * t))) (Q.add_le_add_right
        (Q.le_trans (habs_sub _ (2 * (t * t * t))) (Q.add_le_add_right
          (Q.le_trans (Q.abs_add_le (δ + Q.ofNat 5 * (t * t) - Q.ofNat 8 * eps * t) (Q.ofNat 21 * eps * (t * t)))
            (Q.add_le_add_right (Q.le_trans (habs_sub (δ + Q.ofNat 5 * (t * t)) (Q.ofNat 8 * eps * t))
              (Q.add_le_add_right (Q.abs_add_le δ (Q.ofNat 5 * (t * t))) _)) _)) _)) _)
      have ha0 : Q.abs δ = δ := Q.abs_of_nonneg hδ_pos.1
      have ha1 : Q.abs (Q.ofNat 5 * (t * t)) = Q.ofNat 5 * (t * t) :=
        Q.abs_of_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 5) (Q.mul_nonneg ht_pos.1 ht_pos.1))
      have ha2 : Q.abs (Q.ofNat 8 * eps * t) ≤ Q.ofNat 16 * (t * t) := by
        rw [Q.abs_of_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 8) heps_pos.1) ht_pos.1),
            Q.mul_assoc (Q.ofNat 8), show Q.ofNat 16 = Q.ofNat 8 * 2 from (Q.ofNat_mul 8 2).symm, Q.mul_assoc (Q.ofNat 8)]
        exact Q.mul_le_mul_of_nonneg_left het_le (Q.ofNat_nonneg 8)
      have ha3 : Q.abs (Q.ofNat 21 * eps * (t * t)) ≤ t * t := by
        rw [Q.abs_of_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 21) heps_pos.1) (Q.mul_nonneg ht_pos.1 ht_pos.1))]
        have h1 : Q.ofNat 21 * eps * (t * t) ≤ Q.ofNat 42 * (t * t * t) := by
          have := Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_left heps_le2t (Q.ofNat_nonneg 21)) (Q.mul_nonneg ht_pos.1 ht_pos.1)
          have h42 : Q.ofNat 21 * (2 * t) * (t * t) = Q.ofNat 42 * (t * t * t) := by
            have : Q.ofNat 21 * 2 = Q.ofNat 42 := (Q.ofNat_mul 21 2).symm
            rw [show Q.ofNat 21 * (2 * t) * (t * t) = (Q.ofNat 21 * 2) * (t * t * t) by ac_rfl, this]
          rw [h42] at this; exact this
        exact Q.le_trans h1 (Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 42 ≤ 128))
          (Q.mul_nonneg (Q.mul_nonneg ht_pos.1 ht_pos.1) ht_pos.1)) ht_cub)
      have ha4 : Q.abs (2 * (t * t * t)) ≤ t * t := by
        have h2nn : (0 : Q) ≤ 2 := Q.ofNat_nonneg 2
        rw [Q.abs_of_nonneg (Q.mul_nonneg h2nn (Q.mul_nonneg (Q.mul_nonneg ht_pos.1 ht_pos.1) ht_pos.1))]
        exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 2 ≤ 128))
          (Q.mul_nonneg (Q.mul_nonneg ht_pos.1 ht_pos.1) ht_pos.1)) ht_cub
      have ha5 : Q.abs (Q.ofNat 18 * eps * (t * t * t)) ≤ t * t := by
        rw [Q.abs_of_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 18) heps_pos.1)
          (Q.mul_nonneg (Q.mul_nonneg ht_pos.1 ht_pos.1) ht_pos.1))]
        have h1 : Q.ofNat 18 * eps * (t * t * t) ≤ Q.ofNat 36 * (t * t * t) := by
          have h2 : eps * (t * t * t) ≤ 2 * (t * t * t) := by
            have := Q.mul_le_mul_of_nonneg_right (Q.le_trans heps_le2t (by
              have := Q.mul_le_mul_of_nonneg_left ht1 (Q.ofNat_nonneg 2); rw [Q.mul_one] at this; exact this))
              (Q.mul_nonneg (Q.mul_nonneg ht_pos.1 ht_pos.1) ht_pos.1)
            exact this
          rw [Q.mul_assoc (Q.ofNat 18), show Q.ofNat 36 = Q.ofNat 18 * 2 from (Q.ofNat_mul 18 2).symm, Q.mul_assoc (Q.ofNat 18) 2]
          exact Q.mul_le_mul_of_nonneg_left h2 (Q.ofNat_nonneg 18)
        exact Q.le_trans h1 (Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 36 ≤ 128))
          (Q.mul_nonneg (Q.mul_nonneg ht_pos.1 ht_pos.1) ht_pos.1)) ht_cub)
      rw [ha0, ha1] at htot
      have hcomb := Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.add_le_add (Q.le_refl (δ + Q.ofNat 5 * (t * t))) ha2) ha3) ha4) ha5
      have h24 : δ + Q.ofNat 5 * (t * t) + Q.ofNat 16 * (t * t) + t * t + t * t + t * t = δ + Q.ofNat 24 * (t * t) := by
        have hc : Q.ofNat 5 + Q.ofNat 16 + 1 + 1 + 1 = Q.ofNat 24 := by
          apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
        rw [← hc, Q.right_distrib, Q.right_distrib, Q.right_distrib, Q.right_distrib, Q.one_mul]; ac_rfl
      rw [h24] at hcomb
      exact Q.le_trans htot hcomb
    have hN_abs : Q.abs ((x1v - (rr1 / D) * a1 - 1) * D) ≤ Q.ofNat 8 * (δ + Q.ofNat 24 * (t * t)) := by
      rw [hN_eq, Q.abs_mul, Q.abs_of_nonneg (Q.ofNat_nonneg 8)]
      exact Q.mul_le_mul_of_nonneg_left hinner24 (Q.ofNat_nonneg 8)
    rw [Q.abs_mul, Q.abs_of_nonneg hD_pos.1] at hN_abs
    have hrhs_le : Q.ofNat 8 * (δ + Q.ofNat 24 * (t * t)) ≤ (pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 48 * t) * D := by
      have hnn : 0 ≤ pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 48 * t :=
        Q.add_nonneg (pow2_pos _).1 (Q.mul_nonneg (Q.ofNat_nonneg 48) ht_pos.1)
      have h1 := Q.mul_le_mul_of_nonneg_left hD_ge4t.1 hnn
      have heq : (pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 48 * t) * (4 * t) =
          Q.ofNat 8 * (δ + Q.ofNat 24 * (t * t)) := by
        rw [Q.right_distrib, Q.left_distrib]
        congr 1
        · dsimp only [t, δ]
          rw [Q.four_eq_pow2_two, show Q.ofNat 8 = pow2 3 from Q.eight_eq_pow2_three,
              show pow2 ((s : Int) - (p : Int) - 1) * (pow2 2 * pow2 (-(s : Int))) =
                pow2 ((s : Int) - (p : Int) - 1) * pow2 2 * pow2 (-(s : Int)) by ac_rfl,
              ← pow2_add, ← pow2_add, ← pow2_add]; exact congrArg pow2 (by omega)
        · have h192 : Q.ofNat 48 * 4 = Q.ofNat 8 * Q.ofNat 24 := by
            apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; decide
          rw [show Q.ofNat 48 * t * (4 * t) = (Q.ofNat 48 * 4) * (t * t) by ac_rfl,
              h192, show Q.ofNat 8 * Q.ofNat 24 * (t * t) = Q.ofNat 8 * (Q.ofNat 24 * (t * t)) by ac_rfl]
      rw [heq] at h1; exact h1
    have hfin := Q.mul_le_mul_of_nonneg_right (Q.le_trans hN_abs hrhs_le) (Q.inv_pos hD_pos).1
    rw [Q.mul_assoc (Q.abs _), Q.mul_assoc (pow2 _ + _), Q.mul_inv_cancel hD_pos.2.symm, Q.mul_one, Q.mul_one] at hfin
    exact hfin
  exact ⟨hD_pos, hupd1, hupd2, hq_lo, hq_hi⟩

private theorem fl_abs_le_mul (p : Nat) (x : Q) :
    Q.abs (fl p x) ≤ (1 + pow2 (-(p : Int))) * Q.abs x := by
  have herr := fl_rel_err p x
  have h1 : Q.abs (fl p x) ≤ Q.abs (fl p x - x) + Q.abs x := by
    have := Q.abs_add_le (fl p x - x) x
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-x) x, Q.add_neg_cancel, Q.add_zero] at this
    exact this
  have h2 := Q.le_trans h1 (Q.add_le_add_right herr (Q.abs x))
  rw [Q.right_distrib, Q.one_mul, Q.add_comm (Q.abs x)]; exact h2

private theorem Q.sub_zero (a : Q) : a - 0 = a := by
  rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]

private theorem Q.neg_sub (a b : Q) : -(a - b) = b - a := by
  rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm]

private theorem Q.div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Q.div_eq_mul_inv]; exact Q.mul_nonneg ha (Q.inv_pos hb).1

private theorem Q.mul_self_nonneg (x : Q) : 0 ≤ x * x := by
  cases Q.le_total 0 x with
  | inl h => exact Q.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := by have := Q.neg_le_neg h; rw [Q.neg_zero] at this; exact this
    have := Q.mul_nonneg hn hn
    rw [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this; exact this

private theorem Q.abs_mul_abs (x : Q) : Q.abs x * Q.abs x = x * x := by
  rw [← Q.abs_mul, Q.abs_of_nonneg (Q.mul_self_nonneg x)]

private theorem fdot4_symm_bounds (p : Nat) (hp : 10 ≤ p) (a c : Q) :
    let u : Q := pow2 (-(p : Int))
    let T : Q := 2 * (a * a + c * c)
    (1 - Q.ofNat 5 * u) * T ≤ fdot4 p ⟨a, c, a, c⟩ ⟨a, c, a, c⟩ ∧
    fdot4 p ⟨a, c, a, c⟩ ⟨a, c, a, c⟩ ≤ (1 + Q.ofNat 5 * u) * T :=
  fdot4_pos_symm_bounds (p := p) hp (Q.mul_self_nonneg a) (Q.mul_self_nonneg c)

private theorem abs_sub_le_add_sub (x y z : Q) :
    Q.abs (x - z) ≤ Q.abs (x - y) + Q.abs (y - z) := by
  have h : x - z = (x - y) + (y - z) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
    calc x + -z = x + -z + (y + -y) := by rw [Q.add_neg_cancel, Q.add_zero]
      _ = (x + -y) + (y + -z) := by ac_rfl
  rw [h]; exact Q.abs_add_le _ _

/-- Step-2 bounds for well-conditioned Hestenes–Stiefel CG. -/
private theorem thm3_cg_step2_bounds (p s : Nat) (hp : 10 ≤ p) (hs_lo : p + 4 ≤ 2 * s) (hs_hi : s ≤ p - 3) :
    let u : Q := pow2 (-(p : Int))
    let t : Q := pow2 (-(s : Int))
    let eps : Q := pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    let st2 := hsCG p d b 2
    st2.x.v0 = st2.x.v2 ∧ st2.x.v1 = st2.x.v3 ∧
    st2.r.v0 = st2.r.v2 ∧ st2.r.v1 = st2.r.v3 ∧
    st2.pvec.v0 = st2.pvec.v2 ∧ st2.pvec.v1 = st2.pvec.v3 ∧
    Q.abs (1 - eps * st2.x.v1) ≤ Q.ofNat 72 * u ∧
    Q.abs st2.r.v1 ≤ Q.ofNat 36 * u ∧
    Q.abs (1 - st2.x.v0) ≤ pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 48 * t + Q.ofNat 32 * u ∧
    Q.abs (st2.r.v0 - (1 - st2.x.v0)) ≤ Q.ofNat 64 * u ∧
    Q.abs (st2.pvec.v0 - st2.r.v0) ≤ Q.ofNat 24 * u ∧
    eps * Q.abs st2.pvec.v1 ≤ Q.ofNat 48 * u ∧
    eps * (st2.pvec.v1 * st2.pvec.v1) ≤ Q.ofNat 180 * u * (st2.r.v0 * st2.r.v0) + Q.ofNat 300 * (u * u) := by
  intro u t eps d b st2
  have hs7 : 7 ≤ s := by omega
  have hp1 : 1 ≤ p := by omega
  have hu_pos : 0 < u := pow2_pos _
  have ht_pos : 0 < t := pow2_pos _
  have heps_pos : 0 < eps := Q.lt_trans (pow2_pos (-(s : Int))) (by
    dsimp only [eps]; have := Q.add_lt_add_left (pow2_pos (-((p : Int) + 2))) (pow2 (-(s : Int)))
    rw [Q.add_zero] at this; exact this)
  have hu_le : u ≤ pow2 (-10) := pow2_le_pow2 (by omega)
  have ht_le : t ≤ pow2 (-7) := pow2_le_pow2 (by omega)
  have hu_le_t : u ≤ pow2 (-3) * t := by
    dsimp only [u, t]; rw [← pow2_add]; exact pow2_le_pow2 (by omega)
  have ht2_le : t * t ≤ pow2 (-4) * u := by
    dsimp only [t, u]; rw [← pow2_add, ← pow2_add]; exact pow2_le_pow2 (by omega)
  have heps_le2t : eps ≤ 2 * t := by
    dsimp only [eps, t]
    have h1 := Q.add_le_add_left (pow2_le_pow2 (show -((p : Int) + 2) ≤ -(s : Int) by omega)) (pow2 (-(s : Int)))
    rw [Q.half_add_half] at h1; exact h1
  let x1v : Q := pow2 1 - pow2 (1 - (s : Int))
  let r1v : Q := pow2 0 - pow2 (1 - (s : Int))
  let a1 : Q := pow2 (1 - (s : Int))
  let c1 : Q := pow2 1 - Q.ofNat 3 * pow2 (1 - (s : Int))
  let rr1 : Q := pow2 2 - pow2 (4 - (s : Int))
  let D : Q := 2 * (a1 * a1 + eps * (c1 * c1))
  have hst1 := thm3_cg_step1 p s hp hs_lo hs_hi
  have hexact := thm3_exact_update_close p s hp hs_lo hs_hi
  rcases hexact with ⟨hD_pos, hupd1, hupd2, hq_lo, hq_hi⟩
  -- Unfold st2 = hsCGStep p d (hsCG p d b 1)
  have hst2_eq : st2 = hsCGStep p d ⟨⟨x1v, x1v, x1v, x1v⟩, ⟨-r1v, r1v, -r1v, r1v⟩, ⟨-a1, c1, -a1, c1⟩, rr1⟩ := by
    change hsCGStep p d (hsCG p d b 1) = _; rw [hst1]
  -- Useful bounds on x1v, r1v, a1, c1, rr1
  have ha1_pos : 0 < a1 := pow2_pos _
  have ha1_eq : a1 = 2 * t := by dsimp only [a1, t]; rw [Q.two_eq_pow2_one, ← pow2_add]; exact congrArg pow2 (by omega)
  have hx1v_pos : 0 < x1v := by dsimp only [x1v]; rw [Q.sub_pos]; exact pow2_lt_pow2 (by omega)
  have hx1v_le2 : x1v ≤ 2 := by dsimp only [x1v]; rw [Q.two_eq_pow2_one]; exact Q.sub_le_self (pow2_pos _).1
  have hc1_pos : 0 < c1 := by
    dsimp only [c1]; rw [Q.sub_pos]
    have h1 : Q.ofNat 3 * pow2 (1 - (s : Int)) < Q.ofNat 4 * pow2 (-3) :=
      Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (pow2_le_pow2 (by omega)) (Q.ofNat_nonneg 3))
        (Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 3 < 4)) (pow2_pos _))
    have h4 : Q.ofNat 4 * pow2 (-3) = pow2 (-1) := by
      have : Q.ofNat 4 = pow2 2 := rfl; rw [this, ← pow2_add]; rfl
    rw [h4] at h1; exact Q.lt_trans h1 (pow2_lt_pow2 (by omega))
  have hc1_le2 : c1 ≤ 2 := by
    dsimp only [c1]; rw [Q.two_eq_pow2_one]; exact Q.sub_le_self (Q.mul_nonneg (Q.ofNat_nonneg 3) (pow2_pos _).1)
  have hrr1_ge3 : Q.ofNat 3 ≤ rr1 := by
    dsimp only [rr1]
    have hlt1 : pow2 (4 - (s : Int)) < pow2 0 := pow2_lt_pow2 (by omega)
    have h31 : pow2 2 - pow2 0 = Q.ofNat 3 := by
      rw [pow2_zero, ← Q.four_eq_pow2_two]
      apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw; decide
    have h3 := Q.add_lt_add_left (Q.neg_lt_neg hlt1) (pow2 2)
    rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg, h31] at h3; exact h3.1
  have hrr1_pos : 0 < rr1 := Q.lt_of_lt_of_le (Q.ofNat_lt.mpr (by decide : 0 < 3)) hrr1_ge3
  -- Define step-2 intermediate values matching hsCGStep
  let p1 : Vec4 := ⟨-a1, c1, -a1, c1⟩
  let Ap1 := fmatvecDiag4 p d p1
  let denom1 := fdot4 p p1 Ap1
  let alpha1 := fdiv p rr1 denom1
  let q := rr1 / D
  have hq_pos : 0 < q := Q.div_pos hrr1_pos hD_pos
  -- Symmetry of st2
  have hsym_x0 : st2.x.v0 = st2.x.v2 := by rw [hst2_eq]; rfl
  have hsym_x1 : st2.x.v1 = st2.x.v3 := by rw [hst2_eq]; rfl
  have hsym_r0 : st2.r.v0 = st2.r.v2 := by rw [hst2_eq]; rfl
  have hsym_r1 : st2.r.v1 = st2.r.v3 := by rw [hst2_eq]; rfl
  have hsym_p0 : st2.pvec.v0 = st2.pvec.v2 := by rw [hst2_eq]; rfl
  have hsym_p1 : st2.pvec.v1 = st2.pvec.v3 := by rw [hst2_eq]; rfl
  -- Bounds on denom1 and alpha1
  have hdenom1_7 : (1 - Q.ofNat 7 * u) * D ≤ denom1 ∧ denom1 ≤ (1 + Q.ofNat 7 * u) * D := by
    have h := fdot4_matvec_pos_symm_bounds (p := p) hp (eps := eps) (a := -a1) (c := c1) heps_pos
    rw [Q.neg_mul, Q.mul_neg, Q.neg_neg] at h
    exact h
  have halpha1 := fdiv_rel_bounds (p := p) (k := 7) hp (by decide) hrr1_pos hD_pos hdenom1_7.1 hdenom1_7.2
  have halpha1_err : Q.abs (alpha1 - q) ≤ Q.ofNat 10 * u * q := by
    rw [Q.abs_le]; constructor
    · have h1 : -(Q.ofNat 10 * u * q) ≤ -(Q.ofNat 9 * u * q) :=
        Q.neg_le_neg (Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 9 ≤ 10)) hu_pos.1) hq_pos.1)
      have h2 := Q.add_le_add_right halpha1.1 (-q)
      rw [Q.sub_mul, Q.one_mul, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(Q.ofNat 9 * u * q)),
          ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, ← Q.sub_eq_add_neg] at h2
      exact Q.le_trans h1 h2
    · have h2 := Q.add_le_add_right halpha1.2 (-q)
      rw [Q.right_distrib, Q.one_mul, Q.add_comm q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero,
          ← Q.sub_eq_add_neg] at h2
      exact h2
  have halpha1_pos : 0 ≤ alpha1 := by
    have h1m9 : 0 ≤ 1 - Q.ofNat 9 * u := by
      rw [Q.sub_nonneg]
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 9 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
    exact Q.le_trans (Q.mul_nonneg h1m9 hq_pos.1) halpha1.1
  have halpha1_le : alpha1 ≤ (1 + Q.ofNat 10 * u) * q := halpha1.2
  have h1p10u_le : 1 + Q.ofNat 10 * u ≤ pow2 0 + pow2 (-6) := by
    apply Q.add_le_add_left
    have : Q.ofNat 10 * u ≤ Q.ofNat 16 * pow2 (-10) :=
      Q.mul_le_mul_nonneg (Q.ofNat_nonneg 10) hu_pos.1 (Q.ofNat_le.mpr (by decide : 10 ≤ 16)) hu_le
    have h16 : Q.ofNat 16 * pow2 (-10) = pow2 (-6) := by
      have : Q.ofNat 16 = pow2 4 := by change pow2Nat 4 = pow2 4; rw [← pow2_ofNat]; rfl
      rw [this, ← pow2_add]; rfl
    rw [h16] at this; exact this
  have hu10_le1 : Q.ofNat 10 * u ≤ 1 :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 10 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
  -- Coordinate 1: x2.v1 = fadd p x1v (fmul p alpha1 c1)
  have hx2_1_def : st2.x.v1 = fadd p x1v (fmul p alpha1 c1) := by rw [hst2_eq]; rfl
  have hmc1_err : Q.abs (fmul p alpha1 c1 - q * c1) ≤ Q.ofNat 12 * u * (q * c1) := by
    have h1 := fl_rel_err p (alpha1 * c1)
    have h2 : Q.abs (alpha1 * c1 - q * c1) ≤ Q.ofNat 10 * u * (q * c1) := by
      rw [← Q.sub_mul, Q.abs_mul, Q.abs_of_nonneg hc1_pos.1]
      have := Q.mul_le_mul_of_nonneg_right halpha1_err hc1_pos.1
      rw [Q.mul_assoc] at this; exact this
    have h3 : u * Q.abs (alpha1 * c1) ≤ Q.ofNat 2 * u * (q * c1) := by
      rw [Q.abs_of_nonneg (Q.mul_nonneg halpha1_pos hc1_pos.1)]
      have ha2 : alpha1 ≤ 2 * q := Q.le_trans halpha1_le
        (Q.mul_le_mul_of_nonneg_right (by
          have := Q.add_le_add_left hu10_le1 1; rw [Q.half_add_half, Q.mul_one] at this; exact this) hq_pos.1)
      have := Q.mul_le_mul_of_nonneg_left (Q.mul_le_mul_of_nonneg_right ha2 hc1_pos.1) hu_pos.1
      rw [show u * (2 * q * c1) = Q.ofNat 2 * u * (q * c1) by
        change u * (Q.ofNat 2 * q * c1) = Q.ofNat 2 * u * (q * c1); ac_rfl] at this; exact this
    have htot := Q.le_trans (abs_sub_le_add_sub (fmul p alpha1 c1) (alpha1 * c1) (q * c1))
      (Q.add_le_add (Q.le_trans h1 h3) h2)
    have h12 : Q.ofNat 2 * u * (q * c1) + Q.ofNat 10 * u * (q * c1) = Q.ofNat 12 * u * (q * c1) := by
      have : Q.ofNat 2 + Q.ofNat 10 = Q.ofNat 12 := (Q.ofNat_add 2 10).symm
      rw [← Q.right_distrib, ← Q.right_distrib, this]
    rw [h12] at htot; exact htot
  have hx2_1_err : Q.abs (st2.x.v1 - (x1v + q * c1)) ≤ Q.ofNat 30 * u * pow2 (s : Int) := by
    rw [hx2_1_def]
    have hqc_le : q * c1 ≤ 2 * pow2 (s : Int) :=
      Q.le_trans (Q.mul_le_mul_nonneg hq_pos.1 hc1_pos.1 hq_hi hc1_le2) (by rw [Q.mul_comm]; exact Q.le_refl _)
    have hx_le : x1v + q * c1 ≤ Q.ofNat 3 * pow2 (s : Int) := by
      have h2le : x1v ≤ pow2 (s : Int) := Q.le_trans hx1v_le2 (by rw [Q.two_eq_pow2_one]; exact pow2_le_pow2 (by omega))
      have hsum := Q.add_le_add h2le hqc_le
      have h3 : pow2 (s : Int) + 2 * pow2 (s : Int) = Q.ofNat 3 * pow2 (s : Int) := by
        have : (1 : Q) + 2 = Q.ofNat 3 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
        rw [← this, Q.right_distrib, Q.one_mul]
      rw [h3] at hsum; exact hsum
    have hmc_le : Q.abs (fmul p alpha1 c1 - q * c1) ≤ Q.ofNat 24 * u * pow2 (s : Int) := by
      have := Q.le_trans hmc1_err (Q.mul_le_mul_of_nonneg_left hqc_le (Q.mul_nonneg (Q.ofNat_nonneg 12) hu_pos.1))
      have h24 : Q.ofNat 12 * u * (2 * pow2 (s : Int)) = Q.ofNat 24 * u * pow2 (s : Int) := by
        have : Q.ofNat 12 * 2 = Q.ofNat 24 := (Q.ofNat_mul 12 2).symm
        rw [show Q.ofNat 12 * u * (2 * pow2 (s : Int)) = (Q.ofNat 12 * 2) * u * pow2 (s : Int) by ac_rfl, this]
      rw [h24] at this; exact this
    have hsum_abs : Q.abs (x1v + fmul p alpha1 c1) ≤ Q.ofNat 4 * pow2 (s : Int) := by
      have h1 : Q.abs (x1v + fmul p alpha1 c1) ≤ Q.abs (x1v + q * c1) + Q.abs (fmul p alpha1 c1 - q * c1) := by
        have hre : x1v + fmul p alpha1 c1 = (x1v + q * c1) + (fmul p alpha1 c1 - q * c1) := by
          rw [Q.sub_eq_add_neg]; calc x1v + fmul p alpha1 c1 = x1v + fmul p alpha1 c1 + (q * c1 + -(q * c1)) := by rw [Q.add_neg_cancel, Q.add_zero]
            _ = (x1v + q * c1) + (fmul p alpha1 c1 + -(q * c1)) := by ac_rfl
        rw [hre]; exact Q.abs_add_le _ _
      rw [Q.abs_of_nonneg (Q.add_nonneg hx1v_pos.1 (Q.mul_nonneg hq_pos.1 hc1_pos.1))] at h1
      have h24u : Q.ofNat 24 * u ≤ 1 :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 24 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
      have h24le : Q.ofNat 24 * u * pow2 (s : Int) ≤ pow2 (s : Int) := by
        have := Q.mul_le_mul_of_nonneg_right h24u (pow2_pos (s : Int)).1; rw [Q.one_mul] at this; exact this
      have h31 : Q.ofNat 3 * pow2 (s : Int) + pow2 (s : Int) = Q.ofNat 4 * pow2 (s : Int) := by
        have : Q.ofNat 3 + 1 = Q.ofNat 4 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
        rw [← this, Q.right_distrib, Q.one_mul]
      exact Q.le_trans h1 (by rw [← h31]; exact Q.add_le_add hx_le (Q.le_trans hmc_le h24le))
    have hfl_err := fl_rel_err p (x1v + fmul p alpha1 c1)
    have htri := abs_sub_le_add_sub (fadd p x1v (fmul p alpha1 c1)) (x1v + fmul p alpha1 c1) (x1v + q * c1)
    have hdiff : (x1v + fmul p alpha1 c1) - (x1v + q * c1) = fmul p alpha1 c1 - q * c1 := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
      calc x1v + fmul p alpha1 c1 + (-x1v + -(q * c1))
          = fmul p alpha1 c1 + -(q * c1) + (x1v + -x1v) := by ac_rfl
        _ = fmul p alpha1 c1 + -(q * c1) := by rw [Q.add_neg_cancel, Q.add_zero]
    rw [hdiff] at htri
    have h4u : u * Q.abs (x1v + fmul p alpha1 c1) ≤ Q.ofNat 4 * u * pow2 (s : Int) := by
      have := Q.mul_le_mul_of_nonneg_left hsum_abs hu_pos.1
      rw [show u * (Q.ofNat 4 * pow2 (s : Int)) = Q.ofNat 4 * u * pow2 (s : Int) by ac_rfl] at this; exact this
    have htot := Q.le_trans htri (Q.add_le_add (Q.le_trans hfl_err h4u) hmc_le)
    have h28 : Q.ofNat 4 * u * pow2 (s : Int) + Q.ofNat 24 * u * pow2 (s : Int) = Q.ofNat 28 * u * pow2 (s : Int) := by
      have : Q.ofNat 4 + Q.ofNat 24 = Q.ofNat 28 := (Q.ofNat_add 4 24).symm
      rw [← Q.right_distrib, ← Q.right_distrib, this]
    rw [h28] at htot
    exact Q.le_trans htot (Q.mul_le_mul_of_nonneg_right
      (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 28 ≤ 30)) hu_pos.1) (pow2_pos _).1)
  have hres1_x : Q.abs (1 - eps * st2.x.v1) ≤ Q.ofNat 72 * u := by
    have hre : 1 - eps * st2.x.v1 = -(eps * (x1v + q * c1) - 1) - eps * (st2.x.v1 - (x1v + q * c1)) := by
      have h1 : eps * (st2.x.v1 - (x1v + q * c1)) = eps * st2.x.v1 - eps * (x1v + q * c1) := Q.mul_sub _ _ _
      rw [h1, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.neg_add, Q.neg_neg]
      calc 1 + -(eps * st2.x.v1)
          = 1 + -(eps * st2.x.v1) + (eps * (x1v + q * c1) + -(eps * (x1v + q * c1))) := by rw [Q.add_neg_cancel, Q.add_zero]
        _ = -(eps * (x1v + q * c1)) + 1 + (-(eps * st2.x.v1) + eps * (x1v + q * c1)) := by ac_rfl
    rw [hre, Q.sub_eq_add_neg]
    have htri := Q.abs_add_le (-(eps * (x1v + q * c1) - 1)) (-(eps * (st2.x.v1 - (x1v + q * c1))))
    rw [Q.abs_neg, Q.abs_neg, Q.abs_mul, Q.abs_of_nonneg heps_pos.1] at htri
    have h2 : eps * Q.abs (st2.x.v1 - (x1v + q * c1)) ≤ Q.ofNat 60 * u := by
      have hprod := Q.mul_le_mul_nonneg heps_pos.1 (Q.abs_nonneg _) heps_le2t hx2_1_err
      have h60 : 2 * t * (Q.ofNat 30 * u * pow2 (s : Int)) = Q.ofNat 60 * u := by
        dsimp only [t]
        have h230 : (2 : Q) * Q.ofNat 30 = Q.ofNat 60 := (Q.ofNat_mul 2 30).symm
        rw [show 2 * pow2 (-(s : Int)) * (Q.ofNat 30 * u * pow2 (s : Int)) =
              ((2 : Q) * Q.ofNat 30) * u * (pow2 (-(s : Int)) * pow2 (s : Int)) by ac_rfl,
            h230, ← pow2_add, show -(s : Int) + (s : Int) = 0 by omega, pow2_zero, Q.mul_one]
      rw [h60] at hprod; exact hprod
    have h72 : Q.ofNat 12 * u + Q.ofNat 60 * u = Q.ofNat 72 * u := by
      rw [← Q.right_distrib, ← Q.ofNat_add]
    exact Q.le_trans htri (by rw [← h72]; exact Q.add_le_add hupd1 h2)
  -- Coordinate 1 residual: st2.r.v1 = fsub p r1v (fmul p alpha1 (fmul p eps c1))
  have hr2_1_def : st2.r.v1 = fsub p r1v (fmul p alpha1 (fmul p eps c1)) := by rw [hst2_eq]; rfl
  have hr2_1_bound : Q.abs st2.r.v1 ≤ Q.ofNat 36 * u := by
    rw [hr2_1_def]
    -- First bound |fmul p alpha1 (fmul p eps c1) - eps * (q * c1)| ≤ 16 * u
    have heqc_le : eps * (q * c1) ≤ 1 := by
      -- eps * (x1v + q * c1) ≤ 1 + 12u, and eps * x1v ≥ t * 1 = t ≥ 8u > 12u? Wait: t ≥ 8u, actually eps * x1v ≥ 2^(-s) * (3/2) ≥ 12 * u!
      have hx1v_ge : Q.ofNat 3 * pow2 (-1) ≤ x1v := by
        dsimp only [x1v]
        have h1 : pow2 (1 - (s : Int)) ≤ pow2 (-1) := pow2_le_pow2 (by omega)
        have h2 := Q.add_le_add_left (Q.neg_le_neg h1) (pow2 1)
        rw [← Q.sub_eq_add_neg, ← Q.sub_eq_add_neg] at h2
        have h32 : pow2 1 - pow2 (-1) = Q.ofNat 3 * pow2 (-1) := by
          have h4 : pow2 1 = Q.ofNat 4 * pow2 (-1) := by have : Q.ofNat 4 = pow2 2 := rfl; rw [this, ← pow2_add]; rfl
          have h31 : Q.ofNat 4 - 1 = Q.ofNat 3 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw; decide
          rw [h4, show Q.ofNat 4 * pow2 (-1) - pow2 (-1) = Q.ofNat 4 * pow2 (-1) - 1 * pow2 (-1) by rw [Q.one_mul], ← Q.sub_mul, h31]
        rw [h32] at h2; exact h2
      have hex1_ge : Q.ofNat 12 * u ≤ eps * x1v := by
        have ht_ge : Q.ofNat 8 * u ≤ t := by
          dsimp only [u, t]; rw [show Q.ofNat 8 = pow2 3 from Q.eight_eq_pow2_three, ← pow2_add]; exact pow2_le_pow2 (by omega)
        have he_ge : t ≤ eps := by dsimp only [eps, t]; have := Q.add_le_add_left (pow2_pos (-((p : Int) + 2))).1 t; rw [Q.add_zero] at this; exact this
        have hprod := Q.mul_le_mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 8) hu_pos.1)
          (Q.mul_nonneg (Q.ofNat_nonneg 3) (pow2_pos _).1) (Q.le_trans ht_ge he_ge) hx1v_ge
        have h12 : Q.ofNat 8 * u * (Q.ofNat 3 * pow2 (-1)) = Q.ofNat 12 * u := by
          have h82 : Q.ofNat 8 * pow2 (-1) = Q.ofNat 4 := by
            rw [show Q.ofNat 8 = pow2 3 from Q.eight_eq_pow2_three, ← pow2_add]; exact Q.four_eq_pow2_two.symm
          have h43 : Q.ofNat 4 * Q.ofNat 3 = Q.ofNat 12 := (Q.ofNat_mul 4 3).symm
          rw [show Q.ofNat 8 * u * (Q.ofNat 3 * pow2 (-1)) = (Q.ofNat 8 * pow2 (-1)) * Q.ofNat 3 * u by ac_rfl, h82, h43]
        rw [h12] at hprod; exact hprod
      have hub := (Q.abs_le.mp hupd1).2
      have h1 := Q.add_le_add_right hub 1
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-1) 1, Q.add_neg_cancel, Q.add_zero, Q.left_distrib] at h1
      have h2 := Q.le_trans (Q.add_le_add_right hex1_ge (eps * (q * c1))) h1
      have h3 := Q.add_le_add_left h2 (-(Q.ofNat 12 * u))
      rw [← Q.add_assoc, Q.add_comm (-(Q.ofNat 12 * u)), Q.add_neg_cancel, Q.zero_add,
          ← Q.add_assoc, Q.add_comm (-(Q.ofNat 12 * u)), Q.add_neg_cancel, Q.zero_add] at h3
      exact h3
    have hprod_err : Q.abs (fmul p alpha1 (fmul p eps c1) - eps * (q * c1)) ≤ Q.ofNat 16 * u := by
      have hec := fl_bounds_nonneg (p := p) (Q.mul_nonneg heps_pos.1 hc1_pos.1)
      have h1m10 : (1 - Q.ofNat 10 * u) * q ≤ alpha1 := by
        refine Q.le_trans ?_ halpha1.1
        apply Q.mul_le_mul_of_nonneg_right _ hq_pos.1
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        exact Q.add_le_add_left (Q.neg_le_neg (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 9 ≤ 10)) hu_pos.1)) 1
      have h1mu_nn : 0 ≤ 1 - u := by rw [Q.sub_nonneg]; exact pow2_le_pow2 (show -(p : Int) ≤ 0 by omega)
      have h1m10_nn : 0 ≤ 1 - Q.ofNat 10 * u := by rw [Q.sub_nonneg]; exact hu10_le1
      have hprod_lo : (1 - Q.ofNat 11 * u) * (eps * (q * c1)) ≤ alpha1 * fmul p eps c1 := by
        have h1 := Q.mul_le_mul_nonneg (Q.mul_nonneg h1m10_nn hq_pos.1)
          (Q.mul_nonneg h1mu_nn (Q.mul_nonneg heps_pos.1 hc1_pos.1)) h1m10 hec.1
        have hcomb : 1 - Q.ofNat 11 * u ≤ (1 - Q.ofNat 10 * u) * (1 - u) := by
          have := one_sub_mul_ge (p := p) (a := 10) (b := 1)
          rw [Q.ofNat_one, Q.one_mul] at this; exact this
        have hre : (1 - Q.ofNat 10 * u) * q * ((1 - u) * (eps * c1)) =
            ((1 - Q.ofNat 10 * u) * (1 - u)) * (eps * (q * c1)) := by ac_rfl
        rw [hre] at h1
        exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hcomb (Q.mul_nonneg heps_pos.1 (Q.mul_nonneg hq_pos.1 hc1_pos.1))) h1
      have hprod_hi : alpha1 * fmul p eps c1 ≤ (1 + Q.ofNat 12 * u) * (eps * (q * c1)) := by
        have h1 := Q.mul_le_mul_nonneg halpha1_pos (Q.le_trans (Q.mul_nonneg h1mu_nn (Q.mul_nonneg heps_pos.1 hc1_pos.1)) hec.1)
          halpha1_le hec.2
        have hcomb : (1 + Q.ofNat 10 * u) * (1 + u) ≤ 1 + Q.ofNat 12 * u := by
          have := one_add_mul_le (p := p) (a := 10) (b := 1) hp (by decide)
          rw [Q.ofNat_one, Q.one_mul] at this; exact this
        have hre : (1 + Q.ofNat 10 * u) * q * ((1 + u) * (eps * c1)) =
            ((1 + Q.ofNat 10 * u) * (1 + u)) * (eps * (q * c1)) := by ac_rfl
        rw [hre] at h1
        exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_right hcomb (Q.mul_nonneg heps_pos.1 (Q.mul_nonneg hq_pos.1 hc1_pos.1)))
      have hfl := fl_bounds_nonneg (p := p) (Q.le_trans (Q.mul_nonneg (by
        rw [Q.sub_nonneg]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 11 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp))
        (Q.mul_nonneg heps_pos.1 (Q.mul_nonneg hq_pos.1 hc1_pos.1))) hprod_lo)
      have htot_lo : (1 - Q.ofNat 12 * u) * (eps * (q * c1)) ≤ fmul p alpha1 (fmul p eps c1) := by
        have h1 := Q.le_trans (Q.mul_le_mul_of_nonneg_left hprod_lo h1mu_nn) hfl.1
        rw [← Q.mul_assoc] at h1
        have hcomb : 1 - Q.ofNat 12 * u ≤ (1 - u) * (1 - Q.ofNat 11 * u) := by
          have := one_sub_mul_ge (p := p) (a := 1) (b := 11)
          rw [Q.ofNat_one, Q.one_mul] at this; exact this
        exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hcomb (Q.mul_nonneg heps_pos.1 (Q.mul_nonneg hq_pos.1 hc1_pos.1))) h1
      have htot_hi : fmul p alpha1 (fmul p eps c1) ≤ (1 + Q.ofNat 14 * u) * (eps * (q * c1)) := by
        have h1 := Q.le_trans hfl.2 (Q.mul_le_mul_of_nonneg_left hprod_hi (Q.add_nonneg (Q.ofNat_nonneg 1) hu_pos.1))
        rw [← Q.mul_assoc] at h1
        have hcomb : (1 + u) * (1 + Q.ofNat 12 * u) ≤ 1 + Q.ofNat 14 * u := by
          have := one_add_mul_le (p := p) (a := 1) (b := 12) hp (by decide)
          rw [Q.ofNat_one, Q.one_mul] at this; exact this
        exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_right hcomb (Q.mul_nonneg heps_pos.1 (Q.mul_nonneg hq_pos.1 hc1_pos.1)))
      have heqc_nn : 0 ≤ eps * (q * c1) := Q.mul_nonneg heps_pos.1 (Q.mul_nonneg hq_pos.1 hc1_pos.1)
      rw [Q.abs_le]; constructor
      · have h1 := Q.add_le_add_right htot_lo (-(eps * (q * c1)))
        rw [Q.sub_mul, Q.one_mul, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(Q.ofNat 12 * u * _)),
            ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, ← Q.sub_eq_add_neg] at h1
        have h2 : -(Q.ofNat 16 * u) ≤ -(Q.ofNat 12 * u * (eps * (q * c1))) := Q.neg_le_neg (by
          have := Q.mul_le_mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 12) hu_pos.1) heqc_nn
            (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 12 ≤ 16)) hu_pos.1) heqc_le
          rw [Q.mul_one] at this; exact this)
        exact Q.le_trans h2 h1
      · have h1 := Q.add_le_add_right htot_hi (-(eps * (q * c1)))
        rw [Q.right_distrib (1 : Q) (Q.ofNat 14 * u) (eps * (q * c1)), Q.one_mul, Q.add_comm (eps * (q * c1)),
            Q.add_assoc, Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg] at h1
        have h2 : Q.ofNat 14 * u * (eps * (q * c1)) ≤ Q.ofNat 16 * u := by
          have := Q.mul_le_mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 14) hu_pos.1) heqc_nn
            (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 14 ≤ 16)) hu_pos.1) heqc_le
          rw [Q.mul_one] at this; exact this
        exact Q.le_trans h1 h2
    -- Also |r1v - eps * (q * c1)| ≤ 14 * u
    have hr1_diff : Q.abs (r1v - eps * (q * c1)) ≤ Q.ofNat 14 * u := by
      -- r1v - eps * q * c1 = (eps * x1v - 2t) - (eps * (x1v + q * c1) - 1)
      have hre : r1v - eps * (q * c1) = (eps * x1v - 2 * t) - (eps * (x1v + q * c1) - 1) := by
        have hr1_eq : r1v = 1 - 2 * t := by dsimp only [r1v]; rw [pow2_zero, show pow2 (1 - (s : Int)) = a1 from rfl, ha1_eq]
        rw [hr1_eq, Q.left_distrib, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.sub_eq_add_neg, Q.neg_add, Q.neg_add, Q.neg_neg]
        calc 1 + -(2 * t) + -(eps * (q * c1))
            = 1 + -(2 * t) + -(eps * (q * c1)) + (eps * x1v + -(eps * x1v)) := by rw [Q.add_neg_cancel, Q.add_zero]
          _ = eps * x1v + -(2 * t) + (-(eps * x1v) + -(eps * (q * c1)) + 1) := by ac_rfl
      rw [hre, Q.sub_eq_add_neg]
      have htri := Q.abs_add_le (eps * x1v - 2 * t) (-(eps * (x1v + q * c1) - 1))
      rw [Q.abs_neg] at htri
      have hex_err : Q.abs (eps * x1v - 2 * t) ≤ Q.ofNat 2 * u := by
        -- eps * x1v - 2t = (t + δ)(2 - 2t) - 2t = 2δ - 2t^2 - 2δt
        let δ : Q := pow2 (-((p : Int) + 2))
        have hx1_eq : x1v = 2 - 2 * t := by
          dsimp only [x1v]; rw [← Q.two_eq_pow2_one, show pow2 (1 - (s : Int)) = a1 from rfl, ha1_eq]
        have he_eq : eps = t + δ := rfl
        have hpoly : (t + δ) * (2 - 2 * t) - 2 * t = 2 * δ - 2 * (t * t) - 2 * (δ * t) := by
          rw [Q.right_distrib, Q.mul_sub, Q.mul_sub, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
              Q.sub_eq_add_neg, Q.sub_eq_add_neg]
          calc t * 2 + -(t * (2 * t)) + (δ * 2 + -(δ * (2 * t))) + -(2 * t)
              = 2 * δ + -(2 * (t * t)) + -(2 * (δ * t)) + (2 * t + -(2 * t)) := by
                  have e1 : t * 2 = 2 * t := Q.mul_comm _ _
                  have e2 : t * (2 * t) = 2 * (t * t) := by ac_rfl
                  have e3 : δ * 2 = 2 * δ := Q.mul_comm _ _
                  have e4 : δ * (2 * t) = 2 * (δ * t) := by ac_rfl
                  rw [e1, e2, e3, e4]; ac_rfl
            _ = 2 * δ + -(2 * (t * t)) + -(2 * (δ * t)) := by rw [Q.add_neg_cancel, Q.add_zero]
        rw [he_eq, hx1_eq, hpoly]
        have h2d : 2 * δ = pow2 (-1) * u := by dsimp only [δ, u]; rw [Q.two_eq_pow2_one, ← pow2_add, ← pow2_add]; exact congrArg pow2 (by omega)
        have h2d_le : 2 * δ ≤ u := by rw [h2d]; have := Q.mul_le_mul_of_nonneg_right (pow2_le_pow2 (show (-1 : Int) ≤ 0 by omega)) hu_pos.1; rw [pow2_zero, Q.one_mul] at this; exact this
        have h2t2_le : 2 * (t * t) ≤ pow2 (-1) * u := by
          have h2nn : (0 : Q) ≤ 2 := Q.ofNat_nonneg 2
          have h1 := Q.mul_le_mul_of_nonneg_left ht2_le h2nn
          have h2 : (2 : Q) * (pow2 (-4) * u) = pow2 (-3) * u := by
            rw [Q.two_eq_pow2_one, ← Q.mul_assoc, ← pow2_add]; rfl
          rw [h2] at h1
          exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_right (pow2_le_pow2 (by omega)) hu_pos.1)
        have h2dt_le : 2 * (δ * t) ≤ pow2 (-1) * u := by
          have ht1 : t ≤ 1 := Q.le_trans ht_le (by rw [← pow2_zero]; exact pow2_le_pow2 (by omega))
          have h2nn : (0 : Q) ≤ 2 := Q.ofNat_nonneg 2
          have h1 : 2 * (δ * t) ≤ 2 * δ := by
            have := Q.mul_le_mul_of_nonneg_left (Q.mul_le_mul_of_nonneg_left ht1 (pow2_pos (-((p : Int) + 2))).1) h2nn
            rw [Q.mul_one] at this; exact this
          rw [h2d] at h1; exact h1
        have hsub1 := Q.abs_add_le (2 * δ - 2 * (t * t)) (-(2 * (δ * t)))
        have hsub2 := Q.abs_add_le (2 * δ) (-(2 * (t * t)))
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        have h2nn : (0 : Q) ≤ 2 := Q.ofNat_nonneg 2
        rw [Q.abs_neg, Q.abs_of_nonneg (Q.mul_nonneg h2nn (Q.mul_nonneg (pow2_pos _).1 ht_pos.1))] at hsub1
        rw [Q.abs_neg, Q.abs_of_nonneg (Q.mul_nonneg h2nn (pow2_pos _).1),
            Q.abs_of_nonneg (Q.mul_nonneg h2nn (Q.mul_nonneg ht_pos.1 ht_pos.1))] at hsub2
        rw [Q.sub_eq_add_neg] at hsub1
        have htot := Q.le_trans hsub1 (Q.add_le_add (Q.le_trans hsub2 (Q.add_le_add h2d_le h2t2_le)) h2dt_le)
        have h2u : u + pow2 (-1) * u + pow2 (-1) * u = Q.ofNat 2 * u := by
          rw [Q.add_assoc, ← Q.right_distrib, Q.half_add_half, ← pow2_succ, show (-1 : Int) + 1 = 0 by omega,
              pow2_zero, Q.one_mul, Q.half_add_half]; rfl
        rw [h2u] at htot; exact htot
      have h14 : Q.ofNat 2 * u + Q.ofNat 12 * u = Q.ofNat 14 * u := by
        rw [← Q.right_distrib, ← Q.ofNat_add]
      exact Q.le_trans htri (by rw [← h14]; exact Q.add_le_add hex_err hupd1)
    have hdiff_abs : Q.abs (r1v - fmul p alpha1 (fmul p eps c1)) ≤ Q.ofNat 30 * u := by
      have htri := abs_sub_le_add_sub r1v (eps * (q * c1)) (fmul p alpha1 (fmul p eps c1))
      rw [Q.abs_sub_comm (eps * (q * c1))] at htri
      have h30 : Q.ofNat 14 * u + Q.ofNat 16 * u = Q.ofNat 30 * u := by
        rw [← Q.right_distrib, ← Q.ofNat_add]
      exact Q.le_trans htri (by rw [← h30]; exact Q.add_le_add hr1_diff hprod_err)
    have hfl := fl_abs_le_mul p (r1v - fmul p alpha1 (fmul p eps c1))
    have h1 : (1 + u) * (Q.ofNat 30 * u) ≤ Q.ofNat 36 * u := by
      rw [Q.right_distrib, Q.one_mul]
      have hu30 : u * (Q.ofNat 30 * u) ≤ Q.ofNat 6 * u := by
        rw [show u * (Q.ofNat 30 * u) = (Q.ofNat 30 * u) * u by ac_rfl]
        exact Q.mul_le_mul_of_nonneg_right (Q.le_trans
          (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 30 ≤ 1024)) hu_pos.1)
          (Q.le_trans (Q.u_le_inv1024 hp) (Q.ofNat_le.mpr (by decide : 1 ≤ 6)))) hu_pos.1
      have h36 : Q.ofNat 30 * u + Q.ofNat 6 * u = Q.ofNat 36 * u := by
        rw [← Q.right_distrib, ← Q.ofNat_add]
      rw [← h36]; exact Q.add_le_add_left hu30 _
    exact Q.le_trans hfl (Q.le_trans (Q.mul_le_mul_of_nonneg_left hdiff_abs (Q.add_nonneg (Q.ofNat_nonneg 1) hu_pos.1)) h1)
  -- Coordinate 0: x2.v0 = fadd p x1v (fmul p alpha1 (-a1)) and r2.v0 = fsub p (-r1v) (fmul p alpha1 (-a1))
  have hx2_0_def : st2.x.v0 = fadd p x1v (fmul p alpha1 (-a1)) := by rw [hst2_eq]; rfl
  have hr2_0_def : st2.r.v0 = fsub p (-r1v) (fmul p alpha1 (fmul p 1 (-a1))) := by rw [hst2_eq]; rfl
  have h1mul_na1 : fmul p 1 (-a1) = -a1 := by
    unfold fmul; rw [Q.one_mul]; exact fl_neg_pow2 hp1 (1 - (s : Int))
  have hma1_err : Q.abs (fmul p alpha1 (-a1) - (-(q * a1))) ≤ Q.ofNat 24 * u := by
    have hqa_le2 : q * a1 ≤ 2 := by
      have h1 := Q.mul_le_mul_of_nonneg_right hq_hi ha1_pos.1
      have h2 : pow2 (s : Int) * a1 = 2 := by
        dsimp only [a1]; rw [← pow2_add, show (s : Int) + (1 - (s : Int)) = 1 by omega, ← Q.two_eq_pow2_one]
      rw [h2] at h1; exact h1
    have hfl := fl_rel_err p (alpha1 * (-a1))
    have h2 : Q.abs (alpha1 * (-a1) - (-(q * a1))) ≤ Q.ofNat 20 * u := by
      rw [Q.mul_neg, Q.sub_eq_add_neg, Q.neg_neg, Q.add_comm, ← Q.sub_eq_add_neg, Q.abs_sub_comm,
          ← Q.sub_mul, Q.abs_mul, Q.abs_of_nonneg ha1_pos.1]
      have h1 := Q.mul_le_mul_of_nonneg_right halpha1_err ha1_pos.1
      rw [Q.mul_assoc] at h1
      have h2 := Q.mul_le_mul_of_nonneg_left hqa_le2 (Q.mul_nonneg (Q.ofNat_nonneg 10) hu_pos.1)
      have h20 : Q.ofNat 10 * u * 2 = Q.ofNat 20 * u := by
        have : Q.ofNat 10 * 2 = Q.ofNat 20 := (Q.ofNat_mul 10 2).symm
        rw [show Q.ofNat 10 * u * 2 = (Q.ofNat 10 * 2) * u by ac_rfl, this]
      rw [h20] at h2; exact Q.le_trans h1 h2
    have h3 : u * Q.abs (alpha1 * (-a1)) ≤ Q.ofNat 4 * u := by
      rw [Q.mul_neg, Q.abs_neg, Q.abs_of_nonneg (Q.mul_nonneg halpha1_pos ha1_pos.1)]
      have ha2 : alpha1 ≤ 2 * q := Q.le_trans halpha1_le
        (Q.mul_le_mul_of_nonneg_right (by
          have := Q.add_le_add_left hu10_le1 1; rw [Q.half_add_half, Q.mul_one] at this; exact this) hq_pos.1)
      have h1 := Q.mul_le_mul_of_nonneg_right ha2 ha1_pos.1
      rw [Q.mul_assoc] at h1
      have h4 : 2 * (q * a1) ≤ Q.ofNat 4 := by
        have h2nn : (0 : Q) ≤ 2 := Q.ofNat_nonneg 2
        have := Q.mul_le_mul_of_nonneg_left hqa_le2 h2nn
        have h22 : (2 : Q) * 2 = Q.ofNat 4 := (Q.ofNat_mul 2 2).symm
        rw [h22] at this; exact this
      have := Q.mul_le_mul_of_nonneg_left (Q.le_trans h1 h4) hu_pos.1
      rw [Q.mul_comm u (Q.ofNat 4)] at this; exact this
    have htot := Q.le_trans (abs_sub_le_add_sub (fmul p alpha1 (-a1)) (alpha1 * (-a1)) (-(q * a1)))
      (Q.add_le_add (Q.le_trans hfl h3) h2)
    have h24 : Q.ofNat 4 * u + Q.ofNat 20 * u = Q.ofNat 24 * u := by
      rw [← Q.right_distrib, ← Q.ofNat_add]
    rw [h24] at htot; exact htot
  -- Bound |x2.v0 - (x1v - q * a1)| ≤ 32 * u and |r2.v0 - (1 - (x1v - q * a1))| ≤ 32 * u
  have hx1mqa_abs : Q.abs (x1v - q * a1) ≤ 2 := by
    have hqa_le2 : q * a1 ≤ 2 := by
      have h1 := Q.mul_le_mul_of_nonneg_right hq_hi ha1_pos.1
      have h2 : pow2 (s : Int) * a1 = 2 := by
        dsimp only [a1]; rw [← pow2_add, show (s : Int) + (1 - (s : Int)) = 1 by omega, ← Q.two_eq_pow2_one]
      rw [h2] at h1; exact h1
    rw [Q.abs_le]; constructor
    · have h1 := Q.add_le_add hx1v_pos.1 (Q.neg_le_neg hqa_le2)
      rw [Q.zero_add, ← Q.sub_eq_add_neg] at h1; exact h1
    · exact Q.le_trans (Q.sub_le_self (Q.mul_nonneg hq_pos.1 ha1_pos.1)) hx1v_le2
  have hx2_0_err : Q.abs (st2.x.v0 - (x1v - q * a1)) ≤ Q.ofNat 32 * u := by
    rw [hx2_0_def]
    have htri := abs_sub_le_add_sub (fadd p x1v (fmul p alpha1 (-a1))) (x1v + fmul p alpha1 (-a1)) (x1v - q * a1)
    have hdiff : (x1v + fmul p alpha1 (-a1)) - (x1v - q * a1) = fmul p alpha1 (-a1) - (-(q * a1)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
      calc x1v + fmul p alpha1 (-a1) + (-x1v + q * a1)
          = fmul p alpha1 (-a1) + q * a1 + (x1v + -x1v) := by ac_rfl
        _ = fmul p alpha1 (-a1) + q * a1 := by rw [Q.add_neg_cancel, Q.add_zero]
    rw [hdiff] at htri
    have hsum_le : Q.abs (x1v + fmul p alpha1 (-a1)) ≤ Q.ofNat 4 := by
      have hre : x1v + fmul p alpha1 (-a1) = (x1v - q * a1) + (fmul p alpha1 (-a1) - (-(q * a1))) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_neg]
        calc x1v + fmul p alpha1 (-a1)
            = x1v + fmul p alpha1 (-a1) + (q * a1 + -(q * a1)) := by rw [Q.add_neg_cancel, Q.add_zero]
          _ = x1v + -(q * a1) + (fmul p alpha1 (-a1) + q * a1) := by ac_rfl
      rw [hre]
      have h24u : Q.ofNat 24 * u ≤ 2 := Q.le_trans
        (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 24 ≤ 1024)) hu_pos.1)
        (Q.le_trans (Q.u_le_inv1024 hp) (Q.ofNat_le.mpr (by decide : 1 ≤ 2)))
      have h22 : (2 : Q) + 2 = Q.ofNat 4 := (Q.ofNat_add 2 2).symm
      exact Q.le_trans (Q.abs_add_le _ _) (by rw [← h22]; exact Q.add_le_add hx1mqa_abs (Q.le_trans hma1_err h24u))
    have hfl := fl_rel_err p (x1v + fmul p alpha1 (-a1))
    have h4u : u * Q.abs (x1v + fmul p alpha1 (-a1)) ≤ Q.ofNat 4 * u := by
      have := Q.mul_le_mul_of_nonneg_left hsum_le hu_pos.1; rw [Q.mul_comm u (Q.ofNat 4)] at this; exact this
    have h28 : Q.ofNat 4 * u + Q.ofNat 24 * u = Q.ofNat 28 * u := by rw [← Q.right_distrib, ← Q.ofNat_add]
    exact Q.le_trans htri (Q.le_trans (Q.add_le_add (Q.le_trans hfl h4u) hma1_err)
      (by rw [h28]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 28 ≤ 32)) hu_pos.1))
  have hx2_0_close : Q.abs (1 - st2.x.v0) ≤ pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 48 * t + Q.ofNat 32 * u := by
    rw [Q.abs_sub_comm 1]
    have htri := abs_sub_le_add_sub st2.x.v0 (x1v - q * a1) 1
    exact Q.le_trans htri (by rw [Q.add_comm]; exact Q.add_le_add hupd2 hx2_0_err)
  -- Key exact identity: -r1v - (-(q * a1)) = 1 - (x1v - q * a1)
  have hr1_eq_1mx1 : -r1v = 1 - x1v := by
    dsimp only [r1v, x1v]
    rw [pow2_zero, ← Q.two_eq_pow2_one, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.neg_add, Q.neg_neg]
    have h12 : (1 : Q) + -2 = -1 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw; decide
    rw [← Q.add_assoc, h12]
  have hr2_0_err : Q.abs (st2.r.v0 - (1 - (x1v - q * a1))) ≤ Q.ofNat 32 * u := by
    rw [hr2_0_def, h1mul_na1]
    have htri := abs_sub_le_add_sub (fsub p (-r1v) (fmul p alpha1 (-a1)))
      (-r1v - fmul p alpha1 (-a1)) (1 - (x1v - q * a1))
    have hdiff : (-r1v - fmul p alpha1 (-a1)) - (1 - (x1v - q * a1)) = -(fmul p alpha1 (-a1) - (-(q * a1))) := by
      rw [hr1_eq_1mx1, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add, Q.neg_add, Q.neg_add, Q.neg_neg, Q.neg_neg]
      calc 1 + -x1v + -fmul p alpha1 (-a1) + (-1 + (x1v + -(q * a1)))
          = -fmul p alpha1 (-a1) + -(q * a1) + (1 + -1) + (x1v + -x1v) := by ac_rfl
        _ = -fmul p alpha1 (-a1) + -(q * a1) := by rw [Q.add_neg_cancel, Q.add_neg_cancel, Q.add_zero, Q.add_zero]
        _ = -(fmul p alpha1 (-a1) + - -(q * a1)) := by rw [Q.neg_add, Q.neg_neg]
    rw [hdiff, Q.abs_neg] at htri
    have hsum_le : Q.abs (-r1v - fmul p alpha1 (-a1)) ≤ Q.ofNat 4 := by
      have h1m_le : Q.abs (1 - (x1v - q * a1)) ≤ Q.ofNat 3 := by
        have h1 := Q.abs_add_le (1 : Q) (-(x1v - q * a1))
        have h1nn : (0 : Q) ≤ 1 := Q.ofNat_nonneg 1
        rw [← Q.sub_eq_add_neg, Q.abs_neg, Q.abs_of_nonneg h1nn] at h1
        have h12 : (1 : Q) + 2 = Q.ofNat 3 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
        exact Q.le_trans h1 (by rw [← h12]; exact Q.add_le_add_left hx1mqa_abs 1)
      have hre : -r1v - fmul p alpha1 (-a1) = (1 - (x1v - q * a1)) + ((-r1v - fmul p alpha1 (-a1)) - (1 - (x1v - q * a1))) := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]
        calc -r1v + -fmul p alpha1 (-a1)
            = -r1v + -fmul p alpha1 (-a1) + ((1 - (x1v - q * a1)) + -(1 - (x1v - q * a1))) := by rw [Q.add_neg_cancel, Q.add_zero]
          _ = 1 - (x1v - q * a1) + (-r1v + -fmul p alpha1 (-a1) + -(1 - (x1v - q * a1))) := by ac_rfl
      rw [hre, hdiff]
      have h24u : Q.ofNat 24 * u ≤ 1 :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 24 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
      have h31 : Q.ofNat 3 + 1 = Q.ofNat 4 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      exact Q.le_trans (Q.abs_add_le _ _) (by rw [Q.abs_neg, ← h31]; exact Q.add_le_add h1m_le (Q.le_trans hma1_err h24u))
    have hfl := fl_rel_err p (-r1v - fmul p alpha1 (-a1))
    have h4u : u * Q.abs (-r1v - fmul p alpha1 (-a1)) ≤ Q.ofNat 4 * u := by
      have := Q.mul_le_mul_of_nonneg_left hsum_le hu_pos.1; rw [Q.mul_comm u (Q.ofNat 4)] at this; exact this
    have h28 : Q.ofNat 4 * u + Q.ofNat 24 * u = Q.ofNat 28 * u := by rw [← Q.right_distrib, ← Q.ofNat_add]
    exact Q.le_trans htri (Q.le_trans (Q.add_le_add (Q.le_trans hfl h4u) hma1_err)
      (by rw [h28]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 28 ≤ 32)) hu_pos.1))
  have hr2_0_close : Q.abs (st2.r.v0 - (1 - st2.x.v0)) ≤ Q.ofNat 64 * u := by
    have htri := abs_sub_le_add_sub st2.r.v0 (1 - (x1v - q * a1)) (1 - st2.x.v0)
    have hdiff : (1 - (x1v - q * a1)) - (1 - st2.x.v0) = st2.x.v0 - (x1v - q * a1) := by
      rw [Q.sub_eq_add_neg (1 - _), Q.sub_eq_add_neg 1 st2.x.v0, Q.sub_eq_add_neg 1 (x1v - _),
          Q.sub_eq_add_neg st2.x.v0, Q.neg_add, Q.neg_neg]
      calc 1 + -(x1v - q * a1) + (-1 + st2.x.v0)
          = st2.x.v0 + -(x1v - q * a1) + (1 + -1) := by ac_rfl
        _ = st2.x.v0 + -(x1v - q * a1) := by rw [Q.add_neg_cancel, Q.add_zero]
    rw [hdiff] at htri
    have h64 : Q.ofNat 32 * u + Q.ofNat 32 * u = Q.ofNat 64 * u := by rw [← Q.right_distrib, ← Q.ofNat_add]
    exact Q.le_trans htri (by rw [← h64]; exact Q.add_le_add hr2_0_err hx2_0_err)
  -- Bound |r2.v0| ≤ 2^(s-p-1) + 52 * t and t * (r2.v0^2 + r2.v1^2) ≤ 4 * u
  have hr2_0_abs : Q.abs st2.r.v0 ≤ pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 52 * t := by
    have htri := abs_sub_le_add_sub st2.r.v0 (1 - (x1v - q * a1)) 0
    rw [Q.sub_zero, Q.sub_zero, Q.abs_sub_comm 1] at htri
    have h32u_le : Q.ofNat 32 * u ≤ Q.ofNat 4 * t := by
      have := Q.mul_le_mul_of_nonneg_left hu_le_t (Q.ofNat_nonneg 32)
      have h4 : Q.ofNat 32 * (pow2 (-3) * t) = Q.ofNat 4 * t := by
        have h32 : Q.ofNat 32 = pow2 5 := by change pow2Nat 5 = pow2 5; rw [← pow2_ofNat]; rfl
        rw [← Q.mul_assoc, h32, ← pow2_add]; exact congrArg (· * t) Q.four_eq_pow2_two.symm
      rw [h4] at this; exact this
    have htot := Q.le_trans htri (Q.add_le_add hr2_0_err hupd2)
    have h52 : Q.ofNat 4 * t + (pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 48 * t) =
        pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 52 * t := by
      have : Q.ofNat 4 + Q.ofNat 48 = Q.ofNat 52 := (Q.ofNat_add 4 48).symm
      rw [← this, Q.right_distrib]; ac_rfl
    exact Q.le_trans htot (by rw [← h52]; exact Q.add_le_add_right h32u_le _)
  have ht_r2sq : t * (st2.r.v0 * st2.r.v0) ≤ Q.ofNat 4 * u := by
    -- (A + B)^2 ≤ 2 A^2 + 2 B^2 since 2AB ≤ A^2 + B^2
    let A : Q := pow2 ((s : Int) - (p : Int) - 1)
    let B : Q := Q.ofNat 52 * t
    have hA_nn : 0 ≤ A := (pow2_pos _).1
    have hB_nn : 0 ≤ B := Q.mul_nonneg (Q.ofNat_nonneg 52) ht_pos.1
    have hr2sq : st2.r.v0 * st2.r.v0 ≤ 2 * (A * A) + 2 * (B * B) := by
      rw [← Q.abs_mul_abs]
      have hsq := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hr2_0_abs hr2_0_abs
      have hab : (A + B) * (A + B) ≤ 2 * (A * A) + 2 * (B * B) := by
        have hdiff : 2 * (A * A) + 2 * (B * B) - (A + B) * (A + B) = (A - B) * (A - B) := by
          induction A using Quotient.ind with | _ A =>
          induction B using Quotient.ind with | _ B =>
          apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw qMulRaw; simp only [Int.natCast_mul]; grind
        rw [← Q.sub_nonneg, hdiff]; exact Q.mul_self_nonneg _
      exact Q.le_trans hsq hab
    have h1 : t * (2 * (A * A)) ≤ u := by
      dsimp only [t, A, u]
      rw [show pow2 (-(s : Int)) * (2 * (pow2 ((s : Int) - (p : Int) - 1) * pow2 ((s : Int) - (p : Int) - 1))) =
            pow2 1 * pow2 (-(s : Int)) * pow2 ((s : Int) - (p : Int) - 1) * pow2 ((s : Int) - (p : Int) - 1) by
            rw [Q.two_eq_pow2_one]; ac_rfl,
          ← pow2_add, ← pow2_add, ← pow2_add]
      exact pow2_le_pow2 (by omega)
    have h2 : t * (2 * (B * B)) ≤ Q.ofNat 3 * u := by
      dsimp only [B]
      have h5408 : t * (2 * (Q.ofNat 52 * t * (Q.ofNat 52 * t))) = Q.ofNat 5408 * (t * (t * t)) := by
        have hc : (2 : Q) * Q.ofNat 52 * Q.ofNat 52 = Q.ofNat 5408 := by
          apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; decide
        rw [show t * (2 * (Q.ofNat 52 * t * (Q.ofNat 52 * t))) = ((2 : Q) * Q.ofNat 52 * Q.ofNat 52) * (t * (t * t)) by ac_rfl, hc]
      rw [h5408]
      have ht3 : t * (t * t) ≤ pow2 (-11) * u := by
        have h1 := Q.mul_le_mul_nonneg ht_pos.1 (Q.mul_nonneg ht_pos.1 ht_pos.1) ht_le ht2_le
        have h2 : pow2 (-7) * (pow2 (-4) * u) = pow2 (-11) * u := by rw [← Q.mul_assoc, ← pow2_add]; rfl
        rw [h2] at h1; exact h1
      have h3 := Q.mul_le_mul_of_nonneg_left ht3 (Q.ofNat_nonneg 5408)
      rw [← Q.mul_assoc (Q.ofNat 5408) (pow2 (-11))] at h3
      have h5408_le : Q.ofNat 5408 * pow2 (-11) ≤ Q.ofNat 3 := by
        have h6144 : Q.ofNat 6144 * pow2 (-11) = Q.ofNat 3 := by
          have h2048 : Q.ofNat 2048 = pow2 11 := by change pow2Nat 11 = pow2 11; rw [← pow2_ofNat]; rfl
          have h3x : Q.ofNat 6144 = Q.ofNat 3 * Q.ofNat 2048 := (Q.ofNat_mul 3 2048).symm
          rw [h3x, h2048, Q.mul_assoc, ← pow2_add, show (11 : Int) + -11 = 0 by omega, pow2_zero, Q.mul_one]
        rw [← h6144]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 5408 ≤ 6144)) (pow2_pos _).1
      exact Q.le_trans h3 (Q.mul_le_mul_of_nonneg_right h5408_le hu_pos.1)
    have h4 : u + Q.ofNat 3 * u = Q.ofNat 4 * u := by
      have : (1 : Q) + Q.ofNat 3 = Q.ofNat 4 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      rw [← this, Q.right_distrib, Q.one_mul]
    have hmul := Q.mul_le_mul_of_nonneg_left hr2sq ht_pos.1
    rw [Q.left_distrib] at hmul
    exact Q.le_trans hmul (by rw [← h4]; exact Q.add_le_add h1 h2)
  have hr2_1sq_le : st2.r.v1 * st2.r.v1 ≤ Q.ofNat 1296 * (u * u) := by
    rw [← Q.abs_mul_abs]
    have h := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hr2_1_bound hr2_1_bound
    have hc : Q.ofNat 36 * Q.ofNat 36 = Q.ofNat 1296 := (Q.ofNat_mul 36 36).symm
    rw [show Q.ofNat 36 * u * (Q.ofNat 36 * u) = (Q.ofNat 36 * Q.ofNat 36) * (u * u) by ac_rfl, hc] at h
    exact h
  have ht_r21sq : t * (st2.r.v1 * st2.r.v1) ≤ u := by
    have h1 := Q.mul_le_mul_of_nonneg_left hr2_1sq_le ht_pos.1
    have h2 : t * (Q.ofNat 1296 * (u * u)) = (Q.ofNat 1296 * t * u) * u := by ac_rfl
    rw [h2] at h1
    have hle1 : Q.ofNat 1296 * t * u ≤ 1 := by
      have hprod := Q.mul_le_mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 1296) ht_pos.1) hu_pos.1
        (Q.mul_le_mul_of_nonneg_left ht_le (Q.ofNat_nonneg 1296)) hu_le
      rw [Q.mul_assoc (Q.ofNat 1296) (pow2 (-7)), ← pow2_add] at hprod
      have h131072 : Q.ofNat 131072 * pow2 (-17) = 1 := by
        have : Q.ofNat 131072 = pow2 17 := by change pow2Nat 17 = pow2 17; rw [← pow2_ofNat]; rfl
        rw [this, ← pow2_add, show (17 : Int) + -17 = 0 by omega, pow2_zero]
      exact Q.le_trans hprod (by rw [← h131072]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 1296 ≤ 131072)) (pow2_pos _).1)
    have := Q.mul_le_mul_of_nonneg_right hle1 hu_pos.1; rw [Q.one_mul] at this
    exact Q.le_trans h1 this
  -- Bounds on rr2, beta1, p2.v0, p2.v1
  let rr2 := st2.rr
  let beta1 := fdiv p rr2 rr1
  have hrr2_eq : rr2 = fdot4 p ⟨st2.r.v0, st2.r.v1, st2.r.v0, st2.r.v1⟩ ⟨st2.r.v0, st2.r.v1, st2.r.v0, st2.r.v1⟩ := by
    dsimp only [rr2]; rw [hst2_eq]; rfl
  have hrr2_b := fdot4_symm_bounds p hp st2.r.v0 st2.r.v1
  rw [← hrr2_eq] at hrr2_b
  have hrr2_nn : 0 ≤ rr2 := by
    have h1m5 : 0 ≤ 1 - Q.ofNat 5 * u := by
      rw [Q.sub_nonneg]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 5 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
    exact Q.le_trans (Q.mul_nonneg h1m5 (Q.mul_nonneg (Q.ofNat_nonneg 2)
      (Q.add_nonneg (Q.mul_self_nonneg _) (Q.mul_self_nonneg _)))) hrr2_b.1
  have hbeta1_nn : 0 ≤ beta1 := by
    unfold beta1 fdiv; exact (fl_bounds_nonneg (p := p) (Q.div_nonneg hrr2_nn hrr1_pos)).1 |>
      Q.le_trans (Q.mul_nonneg (by rw [Q.sub_nonneg]; exact pow2_le_pow2 (show -(p : Int) ≤ 0 by omega)) (Q.div_nonneg hrr2_nn hrr1_pos))
  have hbeta1_le : beta1 ≤ st2.r.v0 * st2.r.v0 + st2.r.v1 * st2.r.v1 := by
    -- rr2 ≤ (1 + 5u) * 2 * (r2_0^2 + r2_1^2), rr1 ≥ 3, so (1 + u) * rr2 / rr1 ≤ (1 + 7u) * (2/3) * (...) ≤ 1 * (...)
    have hfl := (fl_bounds_nonneg (p := p) (Q.div_nonneg hrr2_nn hrr1_pos)).2
    have h1 : rr2 / rr1 ≤ rr2 / Q.ofNat 3 := by
      rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv]
      apply Q.mul_le_mul_of_nonneg_left _ hrr2_nn
      have h3p : (0 : Q) < Q.ofNat 3 := Q.ofNat_lt.mpr (by decide)
      have := Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_left hrr1_ge3 (Q.inv_pos hrr1_pos).1) (Q.inv_pos h3p).1
      rw [Q.inv_mul_cancel hrr1_pos.2.symm, Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel h3p.2.symm, Q.mul_one] at this
      exact this
    have h2 : (1 + u) * (rr2 / Q.ofNat 3) ≤ (1 + u) * ((1 + Q.ofNat 5 * u) * (2 * (st2.r.v0 * st2.r.v0 + st2.r.v1 * st2.r.v1)) / Q.ofNat 3) := by
      apply Q.mul_le_mul_of_nonneg_left _ (Q.add_nonneg (Q.ofNat_nonneg 1) hu_pos.1)
      rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv]
      exact Q.mul_le_mul_of_nonneg_right hrr2_b.2 (Q.inv_pos (Q.ofNat_lt.mpr (by decide : 0 < 3))).1
    have h3 : (1 + u) * (1 + Q.ofNat 5 * u) * 2 ≤ Q.ofNat 3 := by
      have h17 : (1 + u) * (1 + Q.ofNat 5 * u) ≤ 1 + Q.ofNat 7 * u := by
        have := one_add_mul_le (p := p) (a := 1) (b := 5) hp (by decide)
        rw [Q.ofNat_one, Q.one_mul] at this; exact this
      have h7u : Q.ofNat 7 * u ≤ pow2 (-1) := by
        have := Q.mul_le_mul_of_nonneg_left hu_le (Q.ofNat_nonneg 7)
        have h512 : Q.ofNat 512 * pow2 (-10) = pow2 (-1) := by
          have : Q.ofNat 512 = pow2 9 := by change pow2Nat 9 = pow2 9; rw [← pow2_ofNat]; rfl
          rw [this, ← pow2_add]; rfl
        exact Q.le_trans this (by rw [← h512]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 7 ≤ 512)) (pow2_pos _).1)
      have hle32 : 1 + Q.ofNat 7 * u ≤ 1 + pow2 (-1) := Q.add_le_add_left h7u 1
      have h2nn : (0 : Q) ≤ 2 := Q.ofNat_nonneg 2
      have hmul := Q.mul_le_mul_of_nonneg_right (Q.le_trans h17 hle32) h2nn
      have h3eq : (1 + pow2 (-1)) * 2 = Q.ofNat 3 := by
        rw [Q.right_distrib, Q.one_mul, Q.two_eq_pow2_one, ← pow2_add, show (-1 : Int) + 1 = 0 by omega, pow2_zero]
        apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      rw [h3eq] at hmul; exact hmul
    have h4 : (1 + u) * ((1 + Q.ofNat 5 * u) * (2 * (st2.r.v0 * st2.r.v0 + st2.r.v1 * st2.r.v1)) / Q.ofNat 3) ≤
        st2.r.v0 * st2.r.v0 + st2.r.v1 * st2.r.v1 := by
      have hre : (1 + u) * ((1 + Q.ofNat 5 * u) * (2 * (st2.r.v0 * st2.r.v0 + st2.r.v1 * st2.r.v1)) / Q.ofNat 3) =
          ((1 + u) * (1 + Q.ofNat 5 * u) * 2 * (Q.ofNat 3).inv) * (st2.r.v0 * st2.r.v0 + st2.r.v1 * st2.r.v1) := by
        rw [Q.div_eq_mul_inv]; ac_rfl
      rw [hre]
      have h3p : (0 : Q) < Q.ofNat 3 := Q.ofNat_lt.mpr (by decide)
      have hle1 : (1 + u) * (1 + Q.ofNat 5 * u) * 2 * (Q.ofNat 3).inv ≤ 1 := by
        have := Q.mul_le_mul_of_nonneg_right h3 (Q.inv_pos h3p).1
        rw [Q.mul_inv_cancel h3p.2.symm] at this; exact this
      have := Q.mul_le_mul_of_nonneg_right hle1 (Q.add_nonneg (Q.mul_self_nonneg st2.r.v0) (Q.mul_self_nonneg st2.r.v1))
      rw [Q.one_mul] at this; exact this
    exact Q.le_trans hfl (Q.le_trans (Q.mul_le_mul_of_nonneg_left h1 (Q.add_nonneg (Q.ofNat_nonneg 1) hu_pos.1)) (Q.le_trans h2 h4))
  have ht_beta1 : t * beta1 ≤ Q.ofNat 5 * u := by
    have h1 := Q.mul_le_mul_of_nonneg_left hbeta1_le ht_pos.1
    rw [Q.left_distrib] at h1
    have h5 : Q.ofNat 4 * u + u = Q.ofNat 5 * u := by
      have : Q.ofNat 4 + 1 = Q.ofNat 5 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      rw [← this, Q.right_distrib, Q.one_mul]
    exact Q.le_trans h1 (by rw [← h5]; exact Q.add_le_add ht_r2sq ht_r21sq)
  -- p2.v0 = fadd p st2.r.v0 (fmul p beta1 (-a1))
  have hp2_0_def : st2.pvec.v0 = fadd p st2.r.v0 (fmul p beta1 (-a1)) := by dsimp only [beta1, rr2]; rw [hst2_eq]; rfl
  have hp2_0_close : Q.abs (st2.pvec.v0 - st2.r.v0) ≤ Q.ofNat 24 * u := by
    rw [hp2_0_def]
    have hmb_le : Q.abs (fmul p beta1 (-a1)) ≤ Q.ofNat 12 * u := by
      have hfl := fl_abs_le_mul p (beta1 * (-a1))
      rw [Q.mul_neg, Q.abs_neg, Q.abs_of_nonneg (Q.mul_nonneg hbeta1_nn ha1_pos.1)] at hfl
      have h2t : beta1 * a1 ≤ Q.ofNat 10 * u := by
        rw [ha1_eq, show beta1 * (2 * t) = 2 * (t * beta1) by ac_rfl]
        have h2nn : (0 : Q) ≤ 2 := Q.ofNat_nonneg 2
        have := Q.mul_le_mul_of_nonneg_left ht_beta1 h2nn
        have h10 : (2 : Q) * (Q.ofNat 5 * u) = Q.ofNat 10 * u := by
          have : (2 : Q) * Q.ofNat 5 = Q.ofNat 10 := (Q.ofNat_mul 2 5).symm
          rw [← Q.mul_assoc, this]
        rw [h10] at this; exact this
      have h1pu : (1 + u) * (Q.ofNat 10 * u) ≤ Q.ofNat 12 * u := by
        rw [Q.right_distrib, Q.one_mul]
        have hu10 : u * (Q.ofNat 10 * u) ≤ Q.ofNat 2 * u := by
          rw [show u * (Q.ofNat 10 * u) = (Q.ofNat 10 * u) * u by ac_rfl]
          exact Q.mul_le_mul_of_nonneg_right (Q.le_trans hu10_le1 (Q.ofNat_le.mpr (by decide : 1 ≤ 2))) hu_pos.1
        have h12 : Q.ofNat 10 * u + Q.ofNat 2 * u = Q.ofNat 12 * u := by rw [← Q.right_distrib, ← Q.ofNat_add]
        rw [← h12]; exact Q.add_le_add_left hu10 _
      have h1nn : (0 : Q) ≤ 1 := Q.ofNat_nonneg 1
      rw [← Q.mul_neg] at hfl
      exact Q.le_trans hfl (Q.le_trans (Q.mul_le_mul_of_nonneg_left h2t (Q.add_nonneg h1nn hu_pos.1)) h1pu)
    have hr2_le2 : Q.abs st2.r.v0 ≤ 2 := by
      have h1 : pow2 ((s : Int) - (p : Int) - 1) ≤ 1 := by rw [← pow2_zero]; exact pow2_le_pow2 (by omega)
      have h2 : Q.ofNat 52 * t ≤ 1 := by
        have h128 : Q.ofNat 128 * pow2 (-7) = 1 := by
          have : Q.ofNat 128 = pow2 7 := by change pow2Nat 7 = pow2 7; rw [← pow2_ofNat]; rfl
          rw [this, ← pow2_add, show (7 : Int) + -7 = 0 by omega, pow2_zero]
        exact Q.le_trans (Q.mul_le_mul_nonneg (Q.ofNat_nonneg 52) ht_pos.1 (Q.ofNat_le.mpr (by decide : 52 ≤ 128)) ht_le)
          (by rw [h128]; exact Q.le_refl 1)
      have h11 : (1 : Q) + 1 = 2 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      exact Q.le_trans hr2_0_abs (by rw [← h11]; exact Q.add_le_add h1 h2)
    have htri := abs_sub_le_add_sub (fadd p st2.r.v0 (fmul p beta1 (-a1))) (st2.r.v0 + fmul p beta1 (-a1)) st2.r.v0
    have hdiff : (st2.r.v0 + fmul p beta1 (-a1)) - st2.r.v0 = fmul p beta1 (-a1) := by
      rw [Q.sub_eq_add_neg, Q.add_comm st2.r.v0, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hdiff] at htri
    have hfl := fl_rel_err p (st2.r.v0 + fmul p beta1 (-a1))
    have hsum_le : Q.abs (st2.r.v0 + fmul p beta1 (-a1)) ≤ Q.ofNat 3 := by
      have h12u : Q.ofNat 12 * u ≤ 1 :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 12 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
      have h21 : (2 : Q) + 1 = Q.ofNat 3 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      exact Q.le_trans (Q.abs_add_le _ _) (by rw [← h21]; exact Q.add_le_add hr2_le2 (Q.le_trans hmb_le h12u))
    have h3u : u * Q.abs (st2.r.v0 + fmul p beta1 (-a1)) ≤ Q.ofNat 3 * u := by
      have := Q.mul_le_mul_of_nonneg_left hsum_le hu_pos.1; rw [Q.mul_comm u (Q.ofNat 3)] at this; exact this
    have h15 : Q.ofNat 3 * u + Q.ofNat 12 * u = Q.ofNat 15 * u := by rw [← Q.right_distrib, ← Q.ofNat_add]
    exact Q.le_trans htri (Q.le_trans (Q.add_le_add (Q.le_trans hfl h3u) hmb_le)
      (by rw [h15]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 15 ≤ 24)) hu_pos.1))
  -- p2.v1 = fadd p st2.r.v1 (fmul p beta1 c1)
  have hp2_1_def : st2.pvec.v1 = fadd p st2.r.v1 (fmul p beta1 c1) := by dsimp only [beta1, rr2]; rw [hst2_eq]; rfl
  have hp2_1_abs : Q.abs st2.pvec.v1 ≤ (1 + u) * (Q.abs st2.r.v1 + (1 + u) * (2 * beta1)) := by
    rw [hp2_1_def]
    have h1 := fl_abs_le_mul p (st2.r.v1 + fmul p beta1 c1)
    have h2 := Q.abs_add_le st2.r.v1 (fmul p beta1 c1)
    have h3 := fl_abs_le_mul p (beta1 * c1)
    rw [Q.abs_of_nonneg (Q.mul_nonneg hbeta1_nn hc1_pos.1)] at h3
    have hbc : beta1 * c1 ≤ 2 * beta1 := by rw [Q.mul_comm 2]; exact Q.mul_le_mul_of_nonneg_left hc1_le2 hbeta1_nn
    have h3' := Q.le_trans h3 (Q.mul_le_mul_of_nonneg_left hbc (Q.add_nonneg (Q.ofNat_nonneg 1) hu_pos.1))
    exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_left (Q.le_trans h2 (Q.add_le_add_left h3' _))
      (Q.add_nonneg (Q.ofNat_nonneg 1) hu_pos.1))
  have h1pu_le2 : 1 + u ≤ 2 := by
    have hu1 : u ≤ 1 := by rw [← pow2_zero]; exact pow2_le_pow2 (by omega)
    have h11 : (1 : Q) + 1 = 2 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
    rw [← h11]; exact Q.add_le_add_left hu1 1
  have hp2_1_simple : Q.abs st2.pvec.v1 ≤ Q.ofNat 40 * u + Q.ofNat 3 * beta1 := by
    have h1pu_le : 1 + u ≤ Q.ofNat 10 * pow2 (-3) := by
      -- 1 + u ≤ 1 + 1/1024 ≤ 10/8 = 5/4
      have h108 : Q.ofNat 10 * pow2 (-3) = 1 + pow2 (-2) := by
        have h8 : Q.ofNat 8 * pow2 (-3) = 1 := by rw [show Q.ofNat 8 = pow2 3 from Q.eight_eq_pow2_three, ← pow2_add]; exact pow2_zero
        have h2 : Q.ofNat 2 * pow2 (-3) = pow2 (-2) := by rw [show Q.ofNat 2 = pow2 1 from Q.two_eq_pow2_one, ← pow2_add]; rfl
        have h82 : Q.ofNat 10 = Q.ofNat 8 + Q.ofNat 2 := (Q.ofNat_add 8 2).symm
        rw [h82, Q.right_distrib, h8, h2]
      rw [h108]; exact Q.add_le_add_left (pow2_le_pow2 (by omega)) 1
    have hsq_le : (1 + u) * (1 + u) * 2 ≤ Q.ofNat 3 := by
      have h13 : (1 + u) * (1 + u) ≤ 1 + Q.ofNat 3 * u := by
        have := one_add_mul_le (p := p) (a := 1) (b := 1) hp (by decide)
        rw [Q.ofNat_one, Q.one_mul] at this; exact this
      have h3u : Q.ofNat 3 * u ≤ pow2 (-1) := by
        have h512 : Q.ofNat 512 * pow2 (-10) = pow2 (-1) := by
          have : Q.ofNat 512 = pow2 9 := by change pow2Nat 9 = pow2 9; rw [← pow2_ofNat]; rfl
          rw [this, ← pow2_add]; rfl
        exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hu_le (Q.ofNat_nonneg 3))
          (by rw [← h512]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 3 ≤ 512)) (pow2_pos _).1)
      have h3eq : (1 + pow2 (-1)) * 2 = Q.ofNat 3 := by
        rw [Q.right_distrib, Q.one_mul, Q.two_eq_pow2_one, ← pow2_add, show (-1 : Int) + 1 = 0 by omega, pow2_zero]
        apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      rw [← h3eq]
      exact Q.mul_le_mul_of_nonneg_right (Q.le_trans h13 (Q.add_le_add_left h3u 1)) (Q.ofNat_nonneg 2)
    have h1 := hp2_1_abs
    rw [Q.left_distrib] at h1
    have ht1 : (1 + u) * Q.abs st2.r.v1 ≤ Q.ofNat 40 * u := by
      have h1 := Q.mul_le_mul_of_nonneg_left hr2_1_bound (Q.add_nonneg (Q.ofNat_nonneg 1) hu_pos.1)
      have h2 : (1 + u) * (Q.ofNat 36 * u) ≤ Q.ofNat 40 * u := by
        rw [Q.right_distrib, Q.one_mul]
        have hu36 : u * (Q.ofNat 36 * u) ≤ Q.ofNat 4 * u := by
          rw [show u * (Q.ofNat 36 * u) = (Q.ofNat 36 * u) * u by ac_rfl]
          exact Q.mul_le_mul_of_nonneg_right (Q.le_trans
            (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 36 ≤ 1024)) hu_pos.1)
            (Q.le_trans (Q.u_le_inv1024 hp) (Q.ofNat_le.mpr (by decide : 1 ≤ 4)))) hu_pos.1
        have h40 : Q.ofNat 36 * u + Q.ofNat 4 * u = Q.ofNat 40 * u := by rw [← Q.right_distrib, ← Q.ofNat_add]
        rw [← h40]; exact Q.add_le_add_left hu36 _
      exact Q.le_trans h1 h2
    have ht2 : (1 + u) * ((1 + u) * (2 * beta1)) ≤ Q.ofNat 3 * beta1 := by
      rw [show (1 + u) * ((1 + u) * (2 * beta1)) = ((1 + u) * (1 + u) * 2) * beta1 by ac_rfl]
      exact Q.mul_le_mul_of_nonneg_right hsq_le hbeta1_nn
    exact Q.le_trans h1 (Q.add_le_add ht1 ht2)
  -- eps * |p2.v1| ≤ 48 * u
  have heps_p2_1 : eps * Q.abs st2.pvec.v1 ≤ Q.ofNat 48 * u := by
    have h1 := Q.mul_le_mul_nonneg heps_pos.1 (Q.abs_nonneg _) heps_le2t hp2_1_simple
    rw [Q.left_distrib] at h1
    have ht1 : 2 * t * (Q.ofNat 40 * u) ≤ Q.ofNat 18 * u := by
      have h80t : 2 * t * (Q.ofNat 40 * u) = (Q.ofNat 80 * t) * u := by
        have : (2 : Q) * Q.ofNat 40 = Q.ofNat 80 := (Q.ofNat_mul 2 40).symm
        rw [show 2 * t * (Q.ofNat 40 * u) = ((2 : Q) * Q.ofNat 40) * t * u by ac_rfl, this]
      rw [h80t]
      have hle1 : Q.ofNat 80 * t ≤ 1 := by
        have h128 : Q.ofNat 128 * pow2 (-7) = 1 := by
          have : Q.ofNat 128 = pow2 7 := by change pow2Nat 7 = pow2 7; rw [← pow2_ofNat]; rfl
          rw [this, ← pow2_add, show (7 : Int) + -7 = 0 by omega, pow2_zero]
        exact Q.le_trans (Q.mul_le_mul_nonneg (Q.ofNat_nonneg 80) ht_pos.1 (Q.ofNat_le.mpr (by decide : 80 ≤ 128)) ht_le)
          (by rw [h128]; exact Q.le_refl 1)
      exact Q.mul_le_mul_of_nonneg_right (Q.le_trans hle1 (Q.ofNat_le.mpr (by decide : 1 ≤ 18))) hu_pos.1
    have ht2 : 2 * t * (Q.ofNat 3 * beta1) ≤ Q.ofNat 30 * u := by
      rw [show 2 * t * (Q.ofNat 3 * beta1) = Q.ofNat 6 * (t * beta1) by
        have : (2 : Q) * Q.ofNat 3 = Q.ofNat 6 := (Q.ofNat_mul 2 3).symm
        rw [← this]; ac_rfl]
      have := Q.mul_le_mul_of_nonneg_left ht_beta1 (Q.ofNat_nonneg 6)
      rw [← Q.mul_assoc (Q.ofNat 6) (Q.ofNat 5), ← Q.ofNat_mul] at this; exact this
    have h48 : Q.ofNat 18 * u + Q.ofNat 30 * u = Q.ofNat 48 * u := by rw [← Q.right_distrib, ← Q.ofNat_add]
    exact Q.le_trans h1 (by rw [← h48]; exact Q.add_le_add ht1 ht2)
  -- eps * p2.v1^2 ≤ 180 * u * r2.v0^2 + 300 * u^2
  have heps_p2_1_sq : eps * (st2.pvec.v1 * st2.pvec.v1) ≤ Q.ofNat 180 * u * (st2.r.v0 * st2.r.v0) + Q.ofNat 300 * (u * u) := by
    rw [← Q.abs_mul_abs]
    have hsq : Q.abs st2.pvec.v1 * Q.abs st2.pvec.v1 ≤ 2 * ((Q.ofNat 40 * u) * (Q.ofNat 40 * u)) + 2 * ((Q.ofNat 3 * beta1) * (Q.ofNat 3 * beta1)) := by
      have h1 := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hp2_1_simple hp2_1_simple
      have hab : ∀ A B : Q, (A + B) * (A + B) ≤ 2 * (A * A) + 2 * (B * B) := fun A B => by
        have hdiff : 2 * (A * A) + 2 * (B * B) - (A + B) * (A + B) = (A - B) * (A - B) := by
          induction A using Quotient.ind with | _ A =>
          induction B using Quotient.ind with | _ B =>
          apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw qMulRaw; simp only [Int.natCast_mul]; grind
        rw [← Q.sub_nonneg, hdiff]; exact Q.mul_self_nonneg _
      exact Q.le_trans h1 (hab _ _)
    have h1 := Q.mul_le_mul_nonneg heps_pos.1 (Q.mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)) heps_le2t hsq
    rw [Q.left_distrib] at h1
    have hterm1 : 2 * t * (2 * (Q.ofNat 40 * u * (Q.ofNat 40 * u))) ≤ Q.ofNat 50 * (u * u) := by
      have h6400 : 2 * t * (2 * (Q.ofNat 40 * u * (Q.ofNat 40 * u))) = (Q.ofNat 6400 * t) * (u * u) := by
        have hc : (2 : Q) * 2 * Q.ofNat 40 * Q.ofNat 40 = Q.ofNat 6400 := by
          apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; decide
        rw [show 2 * t * (2 * (Q.ofNat 40 * u * (Q.ofNat 40 * u))) =
            ((2 : Q) * 2 * Q.ofNat 40 * Q.ofNat 40) * t * (u * u) by ac_rfl, hc]
      rw [h6400]
      have h50 : Q.ofNat 6400 * t ≤ Q.ofNat 50 := by
        have heq : Q.ofNat 6400 * pow2 (-7) = Q.ofNat 50 := by
          have h128 : Q.ofNat 128 = pow2 7 := by change pow2Nat 7 = pow2 7; rw [← pow2_ofNat]; rfl
          have h50x : Q.ofNat 6400 = Q.ofNat 50 * Q.ofNat 128 := (Q.ofNat_mul 50 128).symm
          rw [h50x, h128, Q.mul_assoc, ← pow2_add, show (7 : Int) + -7 = 0 by omega, pow2_zero, Q.mul_one]
        rw [← heq]; exact Q.mul_le_mul_of_nonneg_left ht_le (Q.ofNat_nonneg 6400)
      exact Q.mul_le_mul_of_nonneg_right h50 (Q.mul_nonneg hu_pos.1 hu_pos.1)
    have hterm2 : 2 * t * (2 * (Q.ofNat 3 * beta1 * (Q.ofNat 3 * beta1))) ≤
        Q.ofNat 180 * u * (st2.r.v0 * st2.r.v0) + Q.ofNat 250 * (u * u) := by
      have h36 : 2 * t * (2 * (Q.ofNat 3 * beta1 * (Q.ofNat 3 * beta1))) = Q.ofNat 36 * (t * beta1) * beta1 := by
        have hc : (2 : Q) * 2 * Q.ofNat 3 * Q.ofNat 3 = Q.ofNat 36 := by
          apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; decide
        rw [show 2 * t * (2 * (Q.ofNat 3 * beta1 * (Q.ofNat 3 * beta1))) =
            ((2 : Q) * 2 * Q.ofNat 3 * Q.ofNat 3) * (t * beta1) * beta1 by ac_rfl, hc]
      rw [h36]
      have h180 : Q.ofNat 36 * (t * beta1) * beta1 ≤ Q.ofNat 180 * u * (st2.r.v0 * st2.r.v0 + st2.r.v1 * st2.r.v1) := by
        have htb := Q.mul_le_mul_of_nonneg_left ht_beta1 (Q.ofNat_nonneg 36)
        rw [← Q.mul_assoc (Q.ofNat 36) (Q.ofNat 5), ← Q.ofNat_mul] at htb
        exact Q.mul_le_mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 36) (Q.mul_nonneg ht_pos.1 hbeta1_nn)) hbeta1_nn htb hbeta1_le
      rw [Q.left_distrib] at h180
      have hr1_part : Q.ofNat 180 * u * (st2.r.v1 * st2.r.v1) ≤ Q.ofNat 250 * (u * u) := by
        have h1 := Q.mul_le_mul_of_nonneg_left hr2_1sq_le (Q.mul_nonneg (Q.ofNat_nonneg 180) hu_pos.1)
        have hre : Q.ofNat 180 * u * (Q.ofNat 1296 * (u * u)) = (Q.ofNat 233280 * u) * (u * u) := by
          have hc : Q.ofNat 180 * Q.ofNat 1296 = Q.ofNat 233280 := (Q.ofNat_mul 180 1296).symm
          rw [show Q.ofNat 180 * u * (Q.ofNat 1296 * (u * u)) = (Q.ofNat 180 * Q.ofNat 1296) * u * (u * u) by ac_rfl, hc]
        rw [hre] at h1
        have hle250 : Q.ofNat 233280 * u ≤ Q.ofNat 250 := by
          have h256k : Q.ofNat 256000 * pow2 (-10) = Q.ofNat 250 := by
            have h1024 : Q.ofNat 1024 = pow2 10 := by change pow2Nat 10 = pow2 10; rw [← pow2_ofNat]; rfl
            have h250x : Q.ofNat 256000 = Q.ofNat 250 * Q.ofNat 1024 := (Q.ofNat_mul 250 1024).symm
            rw [h250x, h1024, Q.mul_assoc, ← pow2_add, show (10 : Int) + -10 = 0 by omega, pow2_zero, Q.mul_one]
          exact Q.le_trans (Q.mul_le_mul_nonneg (Q.ofNat_nonneg 233280) hu_pos.1
            (Q.ofNat_le.mpr (by decide : 233280 ≤ 256000)) hu_le) (by rw [h256k]; exact Q.le_refl _)
        exact Q.le_trans h1 (Q.mul_le_mul_of_nonneg_right hle250 (Q.mul_nonneg hu_pos.1 hu_pos.1))
      exact Q.le_trans h180 (Q.add_le_add_left hr1_part _)
    have h300 : Q.ofNat 50 * (u * u) + (Q.ofNat 180 * u * (st2.r.v0 * st2.r.v0) + Q.ofNat 250 * (u * u)) =
        Q.ofNat 180 * u * (st2.r.v0 * st2.r.v0) + Q.ofNat 300 * (u * u) := by
      have : Q.ofNat 50 + Q.ofNat 250 = Q.ofNat 300 := (Q.ofNat_add 50 250).symm
      rw [← this, Q.right_distrib]; ac_rfl
    exact Q.le_trans h1 (by rw [← h300]; exact Q.add_le_add hterm1 hterm2)
  exact ⟨hsym_x0, hsym_x1, hsym_r0, hsym_r1, hsym_p0, hsym_p1, hres1_x, hr2_1_bound, hx2_0_close, hr2_0_close, hp2_0_close, heps_p2_1, heps_p2_1_sq⟩

private theorem relResSq4_symm_le (eps x0 x1 B : Q)
    (h0 : Q.abs (1 - x0) ≤ B) (h1 : Q.abs (1 - eps * x1) ≤ B) :
    relResSq4 ⟨1, eps, 1, eps⟩ ⟨1, 1, 1, 1⟩ ⟨x0, x1, x0, x1⟩ ≤ B * B := by
  unfold relResSq4 trueResidual4 normSq4
  dsimp only
  simp only [Q.one_mul]
  have hsq0 : (1 - x0) * (1 - x0) ≤ B * B := by
    rw [← Q.abs_mul_abs]; exact Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) h0 h0
  have hsq1 : (1 - eps * x1) * (1 - eps * x1) ≤ B * B := by
    rw [← Q.abs_mul_abs]; exact Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) h1 h1
  have hnum : (1 - x0) * (1 - x0) + (1 - eps * x1) * (1 - eps * x1) +
      (1 - x0) * (1 - x0) + (1 - eps * x1) * (1 - eps * x1) ≤ Q.ofNat 4 * (B * B) := by
    have h4 : B * B + B * B + B * B + B * B = Q.ofNat 4 * (B * B) := by
      have : (1 : Q) + 1 + 1 + 1 = Q.ofNat 4 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
      rw [← this, Q.right_distrib, Q.right_distrib, Q.right_distrib, Q.one_mul]
    rw [← h4]
    exact Q.add_le_add (Q.add_le_add (Q.add_le_add hsq0 hsq1) hsq0) hsq1
  have hden : (1 : Q) + 1 + 1 + 1 = Q.ofNat 4 := by
    apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
  rw [hden, Q.div_eq_mul_inv]
  have h4p : (0 : Q) < Q.ofNat 4 := Q.ofNat_lt.mpr (by decide)
  have hdiv := Q.mul_le_mul_of_nonneg_right hnum (Q.inv_pos h4p).1
  rw [show Q.ofNat 4 * (B * B) * (Q.ofNat 4).inv = (Q.ofNat 4 * (Q.ofNat 4).inv) * (B * B) by ac_rfl,
      Q.mul_inv_cancel h4p.2.symm, Q.one_mul] at hdiv
  exact hdiv

/-- **Theorem 3 (Well-Conditioned Hestenes–Stiefel CG `O(u)` Accuracy & `Ω(κ(A))` Separation).**
    For EVERY IEEE-754 precision `p ≥ 10` and every `s` with `p + 4 ≤ 2 * s` and `s ≤ p - 3`,
    on the EXACT SAME well-conditioned SPD system `A = diag(1, ε, 1, ε)` (`ε = 2^(-s) + 2^(-(p+2))`,
    `κ(A) < 2^s ≤ (1/8) u⁻¹`), `b = (1, 1, 1, 1)^T` where ALL THREE standard Lanczos implementations
    (standard 3-term, Paige, and full MGS reorthogonalization) terminate at step 2 with residual
    `‖r_Lanczos‖₂ / ‖b‖₂ = 2^(-5/2) * 2^s * u` (Theorem 2), standard Hestenes–Stiefel CG achieves
    `O(u)` relative residual (`relResSq4 ≤ (512 * u)^2 = pow2 (18 - 2 * p)`) within at most 3 steps,
    yielding an `Ω(2^s) = Ω(κ(A))` accuracy separation (up to `Ω(u⁻¹)` at `s = p - 3`). -/
theorem theorem_well_conditioned_cg_separation (p s : Nat)
    (hp : 10 ≤ p) (hs_lo : p + 4 ≤ 2 * s) (hs_hi : s ≤ p - 3) :
    let u : Q := pow2 (-(p : Int))
    let eps : Q := pow2 (-(s : Int)) + pow2 (-((p : Int) + 2))
    let d : Vec4 := ⟨1, eps, 1, eps⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    let stL := lanczosStd2 p d b
    let xL := lanczosExactSolve2 stL
    (∃ k : Nat, k ≤ 3 ∧
      relResSq4 d b (hsCG p d b k).x ≤ (Q.ofNat 512 * u) * (Q.ofNat 512 * u) ∧
      relResSq4 d b (hsCG p d b k).x ≤ pow2 (23 - 2 * (s : Int)) * relResSq4 d b xL) := by
  intro u eps d b stL xL
  have hs7 : 7 ≤ s := by omega
  have hu_pos : 0 < u := pow2_pos _
  let t : Q := pow2 (-(s : Int))
  have ht_pos : 0 < t := pow2_pos _
  have hu_le : u ≤ pow2 (-10) := pow2_le_pow2 (by omega)
  have ht_le : t ≤ pow2 (-7) := pow2_le_pow2 (by omega)
  have heps_pos : 0 < eps := Q.lt_trans (pow2_pos (-(s : Int))) (by
    dsimp only [eps]; have := Q.add_lt_add_left (pow2_pos (-((p : Int) + 2))) (pow2 (-(s : Int)))
    rw [Q.add_zero] at this; exact this)
  -- Lanczos residual from Theorem 2
  have hL := theorem_well_conditioned_lanczos_all_precisions p s (by omega) (by omega) hs_hi
  have hL_res : relResSq4 d b xL = pow2 (-5) * ((pow2 (s : Int) * u) * (pow2 (s : Int) * u)) := by
    have hr := hL.2.2.2.2.2.2.1
    dsimp only [u]; rw [hr]; ac_rfl
  -- Helper: from relResSq4 ≤ (512 * u)^2, deduce the ratio bound ≤ pow2 (23 - 2s) * relResSq4 d b xL
  have hratio : ∀ x : Vec4, relResSq4 d b x ≤ (Q.ofNat 512 * u) * (Q.ofNat 512 * u) →
      relResSq4 d b x ≤ pow2 (23 - 2 * (s : Int)) * relResSq4 d b xL := by
    intro x hx
    have heq : (Q.ofNat 512 * u) * (Q.ofNat 512 * u) = pow2 (23 - 2 * (s : Int)) * relResSq4 d b xL := by
      rw [hL_res]
      have h512 : Q.ofNat 512 = pow2 9 := by change pow2Nat 9 = pow2 9; rw [← pow2_ofNat]; rfl
      rw [h512]; dsimp only [u]
      rw [show pow2 9 * pow2 (-(p : Int)) * (pow2 9 * pow2 (-(p : Int))) =
            pow2 9 * pow2 9 * pow2 (-(p : Int)) * pow2 (-(p : Int)) by ac_rfl,
          ← pow2_add, ← pow2_add, ← pow2_add,
          show pow2 (23 - 2 * (s : Int)) * (pow2 (-5) * (pow2 (s : Int) * pow2 (-(p : Int)) * (pow2 (s : Int) * pow2 (-(p : Int))))) =
            pow2 (23 - 2 * (s : Int)) * pow2 (-5) * pow2 (s : Int) * pow2 (s : Int) * pow2 (-(p : Int)) * pow2 (-(p : Int)) by ac_rfl,
          ← pow2_add, ← pow2_add, ← pow2_add, ← pow2_add, ← pow2_add]
      exact congrArg pow2 (by omega)
    rw [← heq]; exact hx
  -- Step-2 bounds
  let st2 := hsCG p d b 2
  have h2 := thm3_cg_step2_bounds p s hp hs_lo hs_hi
  rcases h2 with ⟨hsym_x0, hsym_x1, hsym_r0, hsym_r1, hsym_p0, hsym_p1,
    hres1_x, hr2_1_bound, hx2_0_close, hr2_0_close, hp2_0_close, heps_p2_1, heps_p2_1_sq⟩
  -- Case split on |st2.r.v0| ≤ 100 * u
  cases Q.le_total (Q.abs st2.r.v0) (Q.ofNat 100 * u) with
  | inl hsmall =>
    -- Case 1: k = 2 already achieves O(u) residual!
    have hx2_eq : st2.x = ⟨st2.x.v0, st2.x.v1, st2.x.v0, st2.x.v1⟩ := by
      cases h : st2.x; change _ = _; rw [h] at hsym_x0 hsym_x1; dsimp only at hsym_x0 hsym_x1; rw [hsym_x0, hsym_x1]
    have hres2 : relResSq4 d b (hsCG p d b 2).x ≤ (Q.ofNat 512 * u) * (Q.ofNat 512 * u) := by
      have h0 : Q.abs (1 - st2.x.v0) ≤ Q.ofNat 512 * u := by
        have htri := abs_sub_le_add_sub (1 - st2.x.v0) st2.r.v0 0
        rw [Q.sub_zero, Q.sub_zero, Q.abs_sub_comm (1 - st2.x.v0)] at htri
        have h164 : Q.ofNat 64 * u + Q.ofNat 100 * u = Q.ofNat 164 * u := by rw [← Q.right_distrib, ← Q.ofNat_add]
        exact Q.le_trans htri (Q.le_trans (Q.add_le_add hr2_0_close hsmall)
          (by rw [h164]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 164 ≤ 512)) hu_pos.1))
      have h1 : Q.abs (1 - eps * st2.x.v1) ≤ Q.ofNat 512 * u :=
        Q.le_trans hres1_x (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 72 ≤ 512)) hu_pos.1)
      have hres := relResSq4_symm_le eps st2.x.v0 st2.x.v1 (Q.ofNat 512 * u) h0 h1
      change relResSq4 d b st2.x ≤ _; rw [hx2_eq]; exact hres
    exact ⟨2, by omega, hres2, hratio _ hres2⟩
  | inr hlarge =>
    -- Case 2: 100 * u ≤ |st2.r.v0|, so k = 3 achieves O(u) residual!
    let st3 := hsCG p d b 3
    have hst3_eq : st3 = hsCGStep p d st2 := rfl
    let r0 := st2.r.v0
    let r1 := st2.r.v1
    let p0 := st2.pvec.v0
    let p1 := st2.pvec.v1
    let x0 := st2.x.v0
    let x1 := st2.x.v1
    have hr0_pos : 0 < Q.abs r0 := Q.lt_of_lt_of_le (Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 100)) hu_pos) hlarge
    -- Bounds on |p0| relative to |r0|: (3/4) * |r0| ≤ |p0| ≤ (5/4) * |r0|
    have hp0_lo : Q.ofNat 3 * pow2 (-2) * Q.abs r0 ≤ Q.abs p0 := by
      have htri : Q.abs r0 ≤ Q.abs p0 + Q.abs (p0 - r0) := by
        have := Q.abs_add_le p0 (-(p0 - r0))
        rw [Q.abs_neg] at this
        have hre : p0 + -(p0 - r0) = r0 := by
          rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm (-p0), ← Q.add_assoc, Q.add_comm p0,
              Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        rw [hre] at this; exact this
      have h24 : Q.abs (p0 - r0) ≤ pow2 (-2) * Q.abs r0 := by
        have h25 : Q.ofNat 24 * u ≤ Q.ofNat 25 * u :=
          Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 24 ≤ 25)) hu_pos.1
        have h100 : pow2 (-2) * (Q.ofNat 100 * u) = Q.ofNat 25 * u := by
          have h4 : Q.ofNat 100 = Q.ofNat 25 * pow2 2 := by rw [← Q.four_eq_pow2_two]; exact (Q.ofNat_mul 25 4).symm
          rw [h4, show pow2 (-2) * (Q.ofNat 25 * pow2 2 * u) = Q.ofNat 25 * (pow2 (-2) * pow2 2) * u by ac_rfl,
              ← pow2_add, show (-2 : Int) + 2 = 0 by omega, pow2_zero, Q.mul_one]
        exact Q.le_trans hp2_0_close (Q.le_trans h25 (by rw [← h100]; exact Q.mul_le_mul_of_nonneg_left hlarge (pow2_pos _).1))
      have h1 := Q.le_trans htri (Q.add_le_add_left h24 _)
      have h2 := Q.add_le_add_right h1 (-(pow2 (-2) * Q.abs r0))
      rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, ← Q.sub_eq_add_neg] at h2
      have h34 : Q.abs r0 - pow2 (-2) * Q.abs r0 = Q.ofNat 3 * pow2 (-2) * Q.abs r0 := by
        have h1eq : (1 : Q) = Q.ofNat 4 * pow2 (-2) := by
          rw [show Q.ofNat 4 = pow2 2 from Q.four_eq_pow2_two, ← pow2_add]; exact pow2_zero.symm
        have h41 : Q.ofNat 4 - 1 = Q.ofNat 3 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw; decide
        calc Q.abs r0 - pow2 (-2) * Q.abs r0
            = (Q.ofNat 4 * pow2 (-2)) * Q.abs r0 - (1 * pow2 (-2)) * Q.abs r0 := by rw [← h1eq, Q.one_mul, Q.one_mul]
          _ = (Q.ofNat 4 - 1) * pow2 (-2) * Q.abs r0 := by rw [← Q.sub_mul, ← Q.sub_mul]
          _ = Q.ofNat 3 * pow2 (-2) * Q.abs r0 := by rw [h41]
      rw [h34] at h2; exact h2
    have hp0_hi : Q.abs p0 ≤ Q.ofNat 5 * pow2 (-2) * Q.abs r0 := by
      have htri : Q.abs p0 ≤ Q.abs r0 + Q.abs (p0 - r0) := by
        have := Q.abs_add_le r0 (p0 - r0)
        have hre : r0 + (p0 - r0) = p0 := by
          rw [Q.sub_eq_add_neg, Q.add_comm p0, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
        rw [hre] at this; exact this
      have h24 : Q.abs (p0 - r0) ≤ pow2 (-2) * Q.abs r0 := by
        have h25 : Q.ofNat 24 * u ≤ Q.ofNat 25 * u :=
          Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 24 ≤ 25)) hu_pos.1
        have h100 : pow2 (-2) * (Q.ofNat 100 * u) = Q.ofNat 25 * u := by
          have h4 : Q.ofNat 100 = Q.ofNat 25 * pow2 2 := by rw [← Q.four_eq_pow2_two]; exact (Q.ofNat_mul 25 4).symm
          rw [h4, show pow2 (-2) * (Q.ofNat 25 * pow2 2 * u) = Q.ofNat 25 * (pow2 (-2) * pow2 2) * u by ac_rfl,
              ← pow2_add, show (-2 : Int) + 2 = 0 by omega, pow2_zero, Q.mul_one]
        exact Q.le_trans hp2_0_close (Q.le_trans h25 (by rw [← h100]; exact Q.mul_le_mul_of_nonneg_left hlarge (pow2_pos _).1))
      have h54 : Q.abs r0 + pow2 (-2) * Q.abs r0 = Q.ofNat 5 * pow2 (-2) * Q.abs r0 := by
        have h1eq : (1 : Q) = Q.ofNat 4 * pow2 (-2) := by
          rw [show Q.ofNat 4 = pow2 2 from Q.four_eq_pow2_two, ← pow2_add]; exact pow2_zero.symm
        have h41 : Q.ofNat 4 + 1 = Q.ofNat 5 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
        calc Q.abs r0 + pow2 (-2) * Q.abs r0
            = (Q.ofNat 4 * pow2 (-2)) * Q.abs r0 + (1 * pow2 (-2)) * Q.abs r0 := by rw [← h1eq, Q.one_mul, Q.one_mul]
          _ = (Q.ofNat 4 + 1) * pow2 (-2) * Q.abs r0 := by rw [← Q.right_distrib, ← Q.right_distrib]
          _ = Q.ofNat 5 * pow2 (-2) * Q.abs r0 := by rw [h41]
      exact Q.le_trans htri (by rw [← h54]; exact Q.add_le_add_left h24 _)
    have hp0_pos : 0 < Q.abs p0 := Q.lt_of_lt_of_le
      (Q.mul_pos (Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 3)) (pow2_pos _)) hr0_pos) hp0_lo
    -- Square bounds: (9/16) * r0^2 ≤ p0^2, i.e., r0^2 ≤ (16/9) * p0^2
    have hr0sq_le_p0sq : Q.ofNat 9 * (r0 * r0) ≤ Q.ofNat 16 * (p0 * p0) := by
      have hsq := Q.mul_le_mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 3) (pow2_pos _).1) (Q.abs_nonneg _))
        (Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 3) (pow2_pos _).1) (Q.abs_nonneg _)) hp0_lo hp0_lo
      rw [Q.abs_mul_abs] at hsq
      have hmul := Q.mul_le_mul_of_nonneg_left hsq (Q.ofNat_nonneg 16)
      have hlhs : Q.ofNat 16 * (Q.ofNat 3 * pow2 (-2) * Q.abs r0 * (Q.ofNat 3 * pow2 (-2) * Q.abs r0)) = Q.ofNat 9 * (r0 * r0) := by
        have h16 : Q.ofNat 16 = pow2 4 := by change pow2Nat 4 = pow2 4; rw [← pow2_ofNat]; rfl
        have h9 : Q.ofNat 3 * Q.ofNat 3 = Q.ofNat 9 := (Q.ofNat_mul 3 3).symm
        rw [show Q.ofNat 16 * (Q.ofNat 3 * pow2 (-2) * Q.abs r0 * (Q.ofNat 3 * pow2 (-2) * Q.abs r0)) =
              (Q.ofNat 3 * Q.ofNat 3) * (Q.ofNat 16 * pow2 (-2) * pow2 (-2)) * (Q.abs r0 * Q.abs r0) by ac_rfl,
            h9, h16, ← pow2_add, ← pow2_add, show (4 : Int) + -2 + -2 = 0 by omega, pow2_zero, Q.mul_one, Q.abs_mul_abs]
      rw [hlhs] at hmul; exact hmul
    -- Define R2, D2, q2, alpha2
    let R2 : Q := 2 * (r0 * r0 + r1 * r1)
    let D2 : Q := 2 * (p0 * p0 + eps * (p1 * p1))
    let q2 : Q := R2 / D2
    let Ap2 := fmatvecDiag4 p d st2.pvec
    let denom2 := fdot4 p st2.pvec Ap2
    let alpha2 := fdiv p st2.rr denom2
    have hR2_pos : 0 < R2 := by
      dsimp only [R2]
      have hr0sq_pos : 0 < r0 * r0 := by rw [← Q.abs_mul_abs]; exact Q.mul_pos hr0_pos hr0_pos
      exact Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 2))
        (Q.lt_of_lt_of_le hr0sq_pos (by have := Q.add_le_add_left (Q.mul_self_nonneg r1) (r0 * r0); rw [Q.add_zero] at this; exact this))
    have hD2_pos : 0 < D2 := by
      dsimp only [D2]
      have hp0sq_pos : 0 < p0 * p0 := by rw [← Q.abs_mul_abs]; exact Q.mul_pos hp0_pos hp0_pos
      exact Q.mul_pos (Q.ofNat_lt.mpr (by decide : 0 < 2))
        (Q.lt_of_lt_of_le hp0sq_pos (by have := Q.add_le_add_left (Q.mul_nonneg heps_pos.1 (Q.mul_self_nonneg p1)) (p0 * p0); rw [Q.add_zero] at this; exact this))
    have hq2_pos : 0 < q2 := Q.div_pos hR2_pos hD2_pos
    -- Bounds on rr2 and denom2
    have hrr2_b : (1 - Q.ofNat 5 * u) * R2 ≤ st2.rr ∧ st2.rr ≤ (1 + Q.ofNat 5 * u) * R2 := by
      have hr_eq : st2.r = ⟨r0, r1, r0, r1⟩ := by
        cases h : st2.r; dsimp only [r0, r1]; rw [h] at hsym_r0 hsym_r1 ⊢; dsimp only at hsym_r0 hsym_r1 ⊢; rw [hsym_r0, hsym_r1]
      have hrr_eq : st2.rr = fdot4 p ⟨r0, r1, r0, r1⟩ ⟨r0, r1, r0, r1⟩ := by
        have : st2.rr = fdot4 p st2.r st2.r := rfl
        rw [this, hr_eq]
      rw [hrr_eq]; exact fdot4_symm_bounds p hp r0 r1
    have hdenom2_b : (1 - Q.ofNat 7 * u) * D2 ≤ denom2 ∧ denom2 ≤ (1 + Q.ofNat 7 * u) * D2 := by
      have hp_eq : st2.pvec = ⟨p0, p1, p0, p1⟩ := by
        cases h : st2.pvec; dsimp only [p0, p1]; rw [h] at hsym_p0 hsym_p1 ⊢; dsimp only at hsym_p0 hsym_p1 ⊢; rw [hsym_p0, hsym_p1]
      dsimp only [denom2, Ap2]; rw [hp_eq]
      exact fdot4_matvec_pos_symm_bounds (p := p) hp (eps := eps) (a := p0) (c := p1) heps_pos
    have hrr2_pos : 0 < st2.rr := by
      have h1m5 : 0 < 1 - Q.ofNat 5 * u := by
        rw [Q.sub_pos]
        exact Q.lt_of_lt_of_le (Q.mul_lt_mul_of_pos_right (Q.ofNat_lt.mpr (by decide : 5 < 1024)) hu_pos) (Q.u_le_inv1024 hp)
      exact Q.lt_of_lt_of_le (Q.mul_pos h1m5 hR2_pos) hrr2_b.1
    have halpha2_mid := fdiv_rel_bounds (p := p) (k := 7) hp (by decide) hrr2_pos hD2_pos hdenom2_b.1 hdenom2_b.2
    -- Combine hrr2_b and halpha2_mid: (1 - 14u) * q2 ≤ alpha2 ≤ (1 + 16u) * q2
    have halpha2_lo : (1 - Q.ofNat 14 * u) * q2 ≤ alpha2 := by
      have h1m9_nn : 0 ≤ 1 - Q.ofNat 9 * u := by
        rw [Q.sub_nonneg]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 9 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
      have hdiv : (1 - Q.ofNat 5 * u) * q2 ≤ st2.rr / D2 := by
        dsimp only [q2]; rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv, ← Q.mul_assoc]
        exact Q.mul_le_mul_of_nonneg_right hrr2_b.1 (Q.inv_pos hD2_pos).1
      have hcomb : 1 - Q.ofNat 14 * u ≤ (1 - Q.ofNat 9 * u) * (1 - Q.ofNat 5 * u) :=
        one_sub_mul_ge (p := p) (a := 9) (b := 5)
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_right hcomb hq2_pos.1)
        (by rw [Q.mul_assoc]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hdiv h1m9_nn) halpha2_mid.1)
    have halpha2_hi : alpha2 ≤ (1 + Q.ofNat 16 * u) * q2 := by
      have h1p10_nn : 0 ≤ 1 + Q.ofNat 10 * u := Q.add_nonneg (Q.ofNat_nonneg 1) (Q.mul_nonneg (Q.ofNat_nonneg 10) hu_pos.1)
      have hdiv : st2.rr / D2 ≤ (1 + Q.ofNat 5 * u) * q2 := by
        dsimp only [q2]; rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv, ← Q.mul_assoc]
        exact Q.mul_le_mul_of_nonneg_right hrr2_b.2 (Q.inv_pos hD2_pos).1
      have hcomb : (1 + Q.ofNat 10 * u) * (1 + Q.ofNat 5 * u) ≤ 1 + Q.ofNat 16 * u :=
        one_add_mul_le (p := p) (a := 10) (b := 5) hp (by decide)
      exact Q.le_trans halpha2_mid.2 (Q.le_trans (Q.mul_le_mul_of_nonneg_left hdiv h1p10_nn)
        (by rw [← Q.mul_assoc]; exact Q.mul_le_mul_of_nonneg_right hcomb hq2_pos.1))
    have halpha2_nn : 0 ≤ alpha2 := by
      have h1m14 : 0 ≤ 1 - Q.ofNat 14 * u := by
        rw [Q.sub_nonneg]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 14 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
      exact Q.le_trans (Q.mul_nonneg h1m14 hq2_pos.1) halpha2_lo
    have halpha2_err : Q.abs (alpha2 - q2) ≤ Q.ofNat 16 * u * q2 := by
      rw [Q.abs_le]; constructor
      · have h1 : -(Q.ofNat 16 * u * q2) ≤ -(Q.ofNat 14 * u * q2) :=
          Q.neg_le_neg (Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 14 ≤ 16)) hu_pos.1) hq2_pos.1)
        have h2 := Q.add_le_add_right halpha2_lo (-q2)
        rw [Q.sub_mul, Q.one_mul, Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-(Q.ofNat 14 * u * q2)),
            ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, ← Q.sub_eq_add_neg] at h2
        exact Q.le_trans h1 h2
      · have h2 := Q.add_le_add_right halpha2_hi (-q2)
        rw [Q.right_distrib, Q.one_mul, Q.add_comm q2, Q.add_assoc, Q.add_neg_cancel, Q.add_zero,
            ← Q.sub_eq_add_neg] at h2
        exact h2
    -- Bound q2 ≤ 5/2 and alpha2 ≤ 3
    have hq2_le : q2 ≤ Q.ofNat 5 * pow2 (-1) := by
      -- R2 = 2 * (r0^2 + r1^2) ≤ 2 * (5/4) * r0^2 = (5/2) * r0^2; D2 ≥ 2 * p0^2 ≥ (9/8) * r0^2;
      -- (5/2) / (9/8) = 20/9 ≤ 5/2!
      have hr1_le_half : Q.abs r1 ≤ pow2 (-1) * Q.abs r0 := by
        have h36 : Q.ofNat 36 * u ≤ Q.ofNat 50 * u :=
          Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 36 ≤ 50)) hu_pos.1
        have h50 : pow2 (-1) * (Q.ofNat 100 * u) = Q.ofNat 50 * u := by
          have h2 : Q.ofNat 100 = Q.ofNat 50 * pow2 1 := by rw [← Q.two_eq_pow2_one]; exact (Q.ofNat_mul 50 2).symm
          rw [h2, show pow2 (-1) * (Q.ofNat 50 * pow2 1 * u) = Q.ofNat 50 * (pow2 (-1) * pow2 1) * u by ac_rfl,
              ← pow2_add, show (-1 : Int) + 1 = 0 by omega, pow2_zero, Q.mul_one]
        exact Q.le_trans hr2_1_bound (Q.le_trans h36 (by rw [← h50]; exact Q.mul_le_mul_of_nonneg_left hlarge (pow2_pos _).1))
      have hr1sq_le : r1 * r1 ≤ pow2 (-2) * (r0 * r0) := by
        rw [← Q.abs_mul_abs r1, ← Q.abs_mul_abs r0]
        have := Q.mul_le_mul_nonneg (Q.abs_nonneg r1) (Q.abs_nonneg r1) hr1_le_half hr1_le_half
        rw [show pow2 (-1) * Q.abs r0 * (pow2 (-1) * Q.abs r0) = (pow2 (-1) * pow2 (-1)) * (Q.abs r0 * Q.abs r0) by ac_rfl,
            ← pow2_add] at this
        exact this
      have hR2_le : R2 ≤ Q.ofNat 5 * pow2 (-1) * D2 := by
        -- 16 * R2 = 32 * (r0^2 + r1^2) ≤ 40 * r0^2; 16 * (5/2) * D2 ≥ 80 * p0^2 ≥ 45 * r0^2!
        have h40 : Q.ofNat 16 * R2 ≤ Q.ofNat 40 * (r0 * r0) := by
          dsimp only [R2]
          have h1 := Q.add_le_add_left hr1sq_le (r0 * r0)
          have h54 : r0 * r0 + pow2 (-2) * (r0 * r0) = Q.ofNat 5 * pow2 (-2) * (r0 * r0) := by
            have h1eq : (1 : Q) = Q.ofNat 4 * pow2 (-2) := by rw [show Q.ofNat 4 = pow2 2 from Q.four_eq_pow2_two, ← pow2_add]; exact pow2_zero.symm
            have h41 : Q.ofNat 4 + 1 = Q.ofNat 5 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
            calc r0 * r0 + pow2 (-2) * (r0 * r0)
                = (Q.ofNat 4 * pow2 (-2)) * (r0 * r0) + (1 * pow2 (-2)) * (r0 * r0) := by rw [← h1eq, Q.one_mul, Q.one_mul]
              _ = (Q.ofNat 4 + 1) * pow2 (-2) * (r0 * r0) := by rw [← Q.right_distrib, ← Q.right_distrib]
              _ = Q.ofNat 5 * pow2 (-2) * (r0 * r0) := by rw [h41]
          rw [h54] at h1
          have h2 := Q.mul_le_mul_of_nonneg_left (Q.mul_le_mul_of_nonneg_left h1 (Q.ofNat_nonneg 2)) (Q.ofNat_nonneg 16)
          have h40eq : Q.ofNat 16 * (Q.ofNat 2 * (Q.ofNat 5 * pow2 (-2) * (r0 * r0))) = Q.ofNat 40 * (r0 * r0) := by
            have h16 : Q.ofNat 16 = pow2 4 := by change pow2Nat 4 = pow2 4; rw [← pow2_ofNat]; rfl
            have h25 : Q.ofNat 2 * Q.ofNat 5 = Q.ofNat 10 := (Q.ofNat_mul 2 5).symm
            have h40 : Q.ofNat 10 * Q.ofNat 4 = Q.ofNat 40 := (Q.ofNat_mul 10 4).symm
            rw [show Q.ofNat 16 * (Q.ofNat 2 * (Q.ofNat 5 * pow2 (-2) * (r0 * r0))) =
                  (Q.ofNat 2 * Q.ofNat 5) * (Q.ofNat 16 * pow2 (-2)) * (r0 * r0) by ac_rfl,
                h25, h16, ← pow2_add, show (4 : Int) + -2 = 2 by omega, ← Q.four_eq_pow2_two]
            exact congrArg (· * (r0 * r0)) h40
          rw [h40eq] at h2; exact h2
        have h45 : Q.ofNat 45 * (r0 * r0) ≤ Q.ofNat 16 * (Q.ofNat 5 * pow2 (-1) * D2) := by
          have hD_ge : 2 * (p0 * p0) ≤ D2 := by
            dsimp only [D2]; rw [Q.left_distrib]
            have := Q.add_le_add_left (Q.mul_nonneg (Q.ofNat_nonneg 2) (Q.mul_nonneg heps_pos.1 (Q.mul_self_nonneg p1))) (2 * (p0 * p0))
            rw [Q.add_zero] at this; exact this
          have h1 := Q.mul_le_mul_of_nonneg_left hr0sq_le_p0sq (Q.ofNat_nonneg 5)
          rw [← Q.mul_assoc (Q.ofNat 5) (Q.ofNat 9), ← Q.ofNat_mul, ← Q.mul_assoc (Q.ofNat 5) (Q.ofNat 16), ← Q.ofNat_mul] at h1
          have h80 : Q.ofNat 16 * (Q.ofNat 5 * pow2 (-1) * (2 * (p0 * p0))) = Q.ofNat 80 * (p0 * p0) := by
            have h165 : Q.ofNat 16 * Q.ofNat 5 = Q.ofNat 80 := (Q.ofNat_mul 16 5).symm
            rw [show Q.ofNat 16 * (Q.ofNat 5 * pow2 (-1) * (2 * (p0 * p0))) =
                  (Q.ofNat 16 * Q.ofNat 5) * (pow2 (-1) * 2) * (p0 * p0) by ac_rfl,
                h165, Q.two_eq_pow2_one, ← pow2_add, show (-1 : Int) + 1 = 0 by omega, pow2_zero, Q.mul_one]
          have h2 := Q.mul_le_mul_of_nonneg_left hD_ge (Q.mul_nonneg (Q.ofNat_nonneg 16) (Q.mul_nonneg (Q.ofNat_nonneg 5) (pow2_pos (-1)).1))
          rw [show Q.ofNat 16 * (Q.ofNat 5 * pow2 (-1)) * (2 * (p0 * p0)) = Q.ofNat 16 * (Q.ofNat 5 * pow2 (-1) * (2 * (p0 * p0))) by ac_rfl,
              show Q.ofNat 16 * (Q.ofNat 5 * pow2 (-1)) * D2 = Q.ofNat 16 * (Q.ofNat 5 * pow2 (-1) * D2) by ac_rfl, h80] at h2
          exact Q.le_trans h1 h2
        have h40_45 := Q.le_trans h40 (Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 40 ≤ 45)) (Q.mul_self_nonneg r0)) h45)
        have h16p : (0 : Q) < Q.ofNat 16 := Q.ofNat_lt.mpr (by decide)
        have hfin := Q.mul_le_mul_of_nonneg_left h40_45 (Q.inv_pos h16p).1
        rw [← Q.mul_assoc (Q.ofNat 16).inv (Q.ofNat 16), ← Q.mul_assoc (Q.ofNat 16).inv (Q.ofNat 16), Q.inv_mul_cancel h16p.2.symm, Q.one_mul, Q.one_mul] at hfin
        exact hfin
      have hfin := Q.mul_le_mul_of_nonneg_right hR2_le (Q.inv_pos hD2_pos).1
      rw [← Q.div_eq_mul_inv, Q.mul_assoc (Q.ofNat 5 * pow2 (-1)), Q.mul_inv_cancel hD2_pos.2.symm, Q.mul_one] at hfin
      exact hfin
    have halpha2_le3 : alpha2 ≤ Q.ofNat 3 := by
      have h16u : Q.ofNat 16 * u ≤ pow2 (-2) := by
        have h16 : Q.ofNat 16 = pow2 4 := by change pow2Nat 4 = pow2 4; rw [← pow2_ofNat]; rfl
        rw [h16]; dsimp only [u]; rw [← pow2_add]; exact pow2_le_pow2 (by omega)
      have h1 : alpha2 ≤ (1 + pow2 (-2)) * (Q.ofNat 5 * pow2 (-1)) :=
        Q.le_trans halpha2_hi (Q.mul_le_mul_nonneg (Q.add_nonneg (Q.ofNat_nonneg 1) (Q.mul_nonneg (Q.ofNat_nonneg 16) hu_pos.1))
          hq2_pos.1 (Q.add_le_add_left h16u 1) hq2_le)
      -- Wait: (5/4) * (5/2) = 25/8 = 3.125 > 3! Use 16u ≤ 2^(-6) => (1 + 2^(-6)) * (5/2) = 325/128 < 3!
      have h16u6 : Q.ofNat 16 * u ≤ pow2 (-6) := by
        have h16 : Q.ofNat 16 = pow2 4 := by change pow2Nat 4 = pow2 4; rw [← pow2_ofNat]; rfl
        rw [h16]; dsimp only [u]; rw [← pow2_add]; exact pow2_le_pow2 (by omega)
      have h2 : alpha2 ≤ (1 + pow2 (-6)) * (Q.ofNat 5 * pow2 (-1)) :=
        Q.le_trans halpha2_hi (Q.mul_le_mul_nonneg (Q.add_nonneg (Q.ofNat_nonneg 1) (Q.mul_nonneg (Q.ofNat_nonneg 16) hu_pos.1))
          hq2_pos.1 (Q.add_le_add_left h16u6 1) hq2_le)
      have h3 : (1 + pow2 (-6)) * (Q.ofNat 5 * pow2 (-1)) ≤ Q.ofNat 3 := by
        have h64 : 1 + pow2 (-6) = Q.ofNat 65 * pow2 (-6) := by
          have h1eq : (1 : Q) = Q.ofNat 64 * pow2 (-6) := by
            have : Q.ofNat 64 = pow2 6 := by change pow2Nat 6 = pow2 6; rw [← pow2_ofNat]; rfl
            rw [this, ← pow2_add]; exact pow2_zero.symm
          have h65 : Q.ofNat 64 + 1 = Q.ofNat 65 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          rw [h1eq, ← h65, Q.right_distrib, Q.one_mul]
        rw [h64]
        have h3eq : Q.ofNat 3 = Q.ofNat 384 * pow2 (-7) := by
          have h128 : Q.ofNat 128 = pow2 7 := by change pow2Nat 7 = pow2 7; rw [← pow2_ofNat]; rfl
          have h384 : Q.ofNat 384 = Q.ofNat 3 * Q.ofNat 128 := (Q.ofNat_mul 3 128).symm
          rw [h384, h128, Q.mul_assoc, ← pow2_add, show (7 : Int) + -7 = 0 by omega, pow2_zero, Q.mul_one]
        have hlhs : Q.ofNat 65 * pow2 (-6) * (Q.ofNat 5 * pow2 (-1)) = Q.ofNat 325 * pow2 (-7) := by
          have h325 : Q.ofNat 65 * Q.ofNat 5 = Q.ofNat 325 := (Q.ofNat_mul 65 5).symm
          rw [show Q.ofNat 65 * pow2 (-6) * (Q.ofNat 5 * pow2 (-1)) =
                (Q.ofNat 65 * Q.ofNat 5) * (pow2 (-6) * pow2 (-1)) by ac_rfl, h325, ← pow2_add]; rfl
        rw [hlhs, h3eq]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 325 ≤ 384)) (pow2_pos _).1
      exact Q.le_trans h2 h3
    -- Symmetry of st3.x
    have hx3_sym0 : st3.x.v0 = st3.x.v2 := by
      change (hsCGStep p d st2).x.v0 = (hsCGStep p d st2).x.v2
      unfold hsCGStep faxpy4; dsimp only; rw [hsym_x0, hsym_p0]
    have hx3_sym1 : st3.x.v1 = st3.x.v3 := by
      change (hsCGStep p d st2).x.v1 = (hsCGStep p d st2).x.v3
      unfold hsCGStep faxpy4; dsimp only; rw [hsym_x1, hsym_p1]
    have hx3_eq : st3.x = ⟨st3.x.v0, st3.x.v1, st3.x.v0, st3.x.v1⟩ := by
      cases h : st3.x; rw [h] at hx3_sym0 hx3_sym1; dsimp only at hx3_sym0 hx3_sym1; rw [hx3_sym0, hx3_sym1]
    -- Coordinate 1 of st3.x: |1 - eps * st3.x.v1| ≤ 512 * u
    have hres3_1 : Q.abs (1 - eps * st3.x.v1) ≤ Q.ofNat 512 * u := by
      have hx3_1_def : st3.x.v1 = fadd p x1 (fmul p alpha2 p1) := rfl
      have hterm : eps * Q.abs (fmul p alpha2 p1) ≤ Q.ofNat 150 * u := by
        have hfl := fl_abs_le_mul p (alpha2 * p1)
        rw [Q.abs_mul, Q.abs_of_nonneg halpha2_nn] at hfl
        have h1 := Q.mul_le_mul_of_nonneg_left hfl heps_pos.1
        have h2 : eps * ((1 + u) * (alpha2 * Q.abs p1)) ≤ (1 + u) * (Q.ofNat 3 * (Q.ofNat 48 * u)) := by
          rw [show eps * ((1 + u) * (alpha2 * Q.abs p1)) = (1 + u) * (alpha2 * (eps * Q.abs p1)) by ac_rfl]
          exact Q.mul_le_mul_of_nonneg_left
            (Q.mul_le_mul_nonneg halpha2_nn (Q.mul_nonneg heps_pos.1 (Q.abs_nonneg _)) halpha2_le3 heps_p2_1)
            (Q.add_nonneg (Q.ofNat_nonneg 1) hu_pos.1)
        have h144 : Q.ofNat 3 * (Q.ofNat 48 * u) = Q.ofNat 144 * u := by rw [← Q.mul_assoc, ← Q.ofNat_mul]
        rw [h144] at h2
        have h150 : (1 + u) * (Q.ofNat 144 * u) ≤ Q.ofNat 150 * u := by
          rw [Q.right_distrib, Q.one_mul]
          have hu144 : u * (Q.ofNat 144 * u) ≤ Q.ofNat 6 * u := by
            rw [show u * (Q.ofNat 144 * u) = (Q.ofNat 144 * u) * u by ac_rfl]
            exact Q.mul_le_mul_of_nonneg_right (Q.le_trans
              (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 144 ≤ 1024)) hu_pos.1)
              (Q.le_trans (Q.u_le_inv1024 hp) (Q.ofNat_le.mpr (by decide : 1 ≤ 6)))) hu_pos.1
          have hsum : Q.ofNat 144 * u + Q.ofNat 6 * u = Q.ofNat 150 * u := by rw [← Q.right_distrib, ← Q.ofNat_add]
          rw [← hsum]; exact Q.add_le_add_left hu144 _
        exact Q.le_trans h1 (Q.le_trans h2 h150)
      have heps_x1_le : eps * Q.abs x1 ≤ Q.ofNat 2 := by
        have h1 : Q.abs (eps * x1) ≤ 1 + Q.ofNat 72 * u := by
          have := Q.abs_add_le (1 : Q) (-(1 - eps * x1))
          have hre : 1 + -(1 - eps * x1) = eps * x1 := by
            rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
          have h1nn : (0 : Q) ≤ 1 := Q.ofNat_nonneg 1
          rw [hre, Q.abs_neg, Q.abs_of_nonneg h1nn] at this
          exact Q.le_trans this (Q.add_le_add_left hres1_x 1)
        rw [Q.abs_mul, Q.abs_of_nonneg heps_pos.1] at h1
        have h72 : Q.ofNat 72 * u ≤ 1 := Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 72 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
        have h11 : (1 : Q) + 1 = Q.ofNat 2 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
        exact Q.le_trans h1 (by rw [← h11]; exact Q.add_le_add_left h72 1)
      have hfl_err : eps * Q.abs (st3.x.v1 - (x1 + fmul p alpha2 p1)) ≤ Q.ofNat 3 * u := by
        rw [hx3_1_def]
        have hfl := fl_rel_err p (x1 + fmul p alpha2 p1)
        have h1 := Q.mul_le_mul_of_nonneg_left hfl heps_pos.1
        rw [show eps * (u * Q.abs (x1 + fmul p alpha2 p1)) = u * (eps * Q.abs (x1 + fmul p alpha2 p1)) by ac_rfl] at h1
        have hsum : eps * Q.abs (x1 + fmul p alpha2 p1) ≤ Q.ofNat 3 := by
          have ha := Q.mul_le_mul_of_nonneg_left (Q.abs_add_le x1 (fmul p alpha2 p1)) heps_pos.1
          rw [Q.left_distrib] at ha
          have h150 : Q.ofNat 150 * u ≤ 1 := Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 150 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
          have h21 : Q.ofNat 2 + 1 = Q.ofNat 3 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          exact Q.le_trans ha (by rw [← h21]; exact Q.add_le_add heps_x1_le (Q.le_trans hterm h150))
        exact Q.le_trans h1 (by have := Q.mul_le_mul_of_nonneg_left hsum hu_pos.1; rw [Q.mul_comm u (Q.ofNat 3)] at this; exact this)
      have hre : 1 - eps * st3.x.v1 = (1 - eps * x1) - eps * (fmul p alpha2 p1) - eps * (st3.x.v1 - (x1 + fmul p alpha2 p1)) := by
        have h1 : eps * (st3.x.v1 - (x1 + fmul p alpha2 p1)) = eps * st3.x.v1 - (eps * x1 + eps * fmul p alpha2 p1) := by
          rw [Q.mul_sub, Q.left_distrib]
        rw [h1, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.neg_add, Q.neg_neg]
        calc 1 + -(eps * st3.x.v1)
            = 1 + -(eps * st3.x.v1) + (eps * x1 + -(eps * x1)) + (eps * fmul p alpha2 p1 + -(eps * fmul p alpha2 p1)) := by
                rw [Q.add_neg_cancel, Q.add_neg_cancel, Q.add_zero, Q.add_zero]
          _ = 1 + -(eps * x1) + -(eps * fmul p alpha2 p1) + (-(eps * st3.x.v1) + (eps * x1 + eps * fmul p alpha2 p1)) := by ac_rfl
      rw [hre, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      have htri : Q.abs (1 - eps * x1 + -(eps * fmul p alpha2 p1) + -(eps * (st3.x.v1 - (x1 + fmul p alpha2 p1)))) ≤
          Q.abs (1 - eps * x1) + Q.abs (-(eps * fmul p alpha2 p1)) + Q.abs (-(eps * (st3.x.v1 - (x1 + fmul p alpha2 p1)))) :=
        Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add_right (Q.abs_add_le _ _) _)
      rw [Q.abs_neg, Q.abs_neg, Q.abs_mul, Q.abs_mul, Q.abs_of_nonneg heps_pos.1] at htri
      have h225 : Q.ofNat 72 * u + Q.ofNat 150 * u + Q.ofNat 3 * u = Q.ofNat 225 * u := by
        rw [← Q.right_distrib, ← Q.right_distrib, ← Q.ofNat_add, ← Q.ofNat_add]
      exact Q.le_trans htri (Q.le_trans (Q.add_le_add (Q.add_le_add hres1_x hterm) hfl_err)
        (by rw [h225]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 225 ≤ 512)) hu_pos.1))
    -- Coordinate 0 of st3.x: |1 - st3.x.v0| ≤ 512 * u
    -- First fix |r0| ≤ 3/4 (actually 2^(s-p-1) + 48t + 96u ≤ 1/16 + 3/8 + 3/32 = 17/32 ≤ 3/4)
    have hr0_le_34 : Q.abs r0 ≤ Q.ofNat 3 * pow2 (-2) := by
      have htri := abs_sub_le_add_sub r0 (1 - x0) 0
      rw [Q.sub_zero, Q.sub_zero] at htri
      have h1 := Q.le_trans htri (Q.add_le_add hr2_0_close hx2_0_close)
      have ha : pow2 ((s : Int) - (p : Int) - 1) ≤ pow2 (-4) := pow2_le_pow2 (by omega)
      have hb : Q.ofNat 48 * t ≤ Q.ofNat 3 * pow2 (-3) := by
        have h48 : Q.ofNat 48 * pow2 (-7) = Q.ofNat 3 * pow2 (-3) := by
          have h16 : Q.ofNat 48 = Q.ofNat 3 * pow2 4 := by
            have : Q.ofNat 16 = pow2 4 := by change pow2Nat 4 = pow2 4; rw [← pow2_ofNat]; rfl
            rw [← this]; exact (Q.ofNat_mul 3 16).symm
          rw [h16, Q.mul_assoc, ← pow2_add]; rfl
        rw [← h48]; exact Q.mul_le_mul_of_nonneg_left ht_le (Q.ofNat_nonneg 48)
      have hc : Q.ofNat 96 * u ≤ pow2 (-3) := by
        have h128 : Q.ofNat 128 * pow2 (-10) = pow2 (-3) := by
          have : Q.ofNat 128 = pow2 7 := by change pow2Nat 7 = pow2 7; rw [← pow2_ofNat]; rfl
          rw [this, ← pow2_add]; rfl
        exact Q.le_trans (Q.mul_le_mul_nonneg (Q.ofNat_nonneg 96) hu_pos.1
          (Q.ofNat_le.mpr (by decide : 96 ≤ 128)) hu_le) (by rw [h128]; exact Q.le_refl _)
      have hre : Q.ofNat 64 * u + (pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 48 * t + Q.ofNat 32 * u) =
          pow2 ((s : Int) - (p : Int) - 1) + Q.ofNat 48 * t + Q.ofNat 96 * u := by
        have : Q.ofNat 64 + Q.ofNat 32 = Q.ofNat 96 := (Q.ofNat_add 64 32).symm
        rw [← this, Q.right_distrib]; ac_rfl
      rw [hre] at h1
      have hsum : pow2 (-4) + Q.ofNat 3 * pow2 (-3) + pow2 (-3) ≤ Q.ofNat 3 * pow2 (-2) := by
        have h2 : pow2 (-3) = Q.ofNat 2 * pow2 (-4) := by rw [show Q.ofNat 2 = pow2 1 from Q.two_eq_pow2_one, ← pow2_add]; rfl
        have h4 : pow2 (-2) = Q.ofNat 4 * pow2 (-4) := by rw [show Q.ofNat 4 = pow2 2 from Q.four_eq_pow2_two, ← pow2_add]; rfl
        rw [h2, h4, ← Q.mul_assoc, ← Q.ofNat_mul, ← Q.mul_assoc, ← Q.ofNat_mul]
        have h9 : pow2 (-4) + Q.ofNat 6 * pow2 (-4) + Q.ofNat 2 * pow2 (-4) = Q.ofNat 9 * pow2 (-4) := by
          have : (1 : Q) + Q.ofNat 6 + Q.ofNat 2 = Q.ofNat 9 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          rw [← this, Q.right_distrib, Q.right_distrib, Q.one_mul]
        rw [h9]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 9 ≤ 12)) (pow2_pos _).1
      exact Q.le_trans h1 (Q.le_trans (Q.add_le_add (Q.add_le_add ha hb) hc) hsum)
    have hres3_0 : Q.abs (1 - st3.x.v0) ≤ Q.ofNat 512 * u := by
      have hx3_0_def : st3.x.v0 = fadd p x0 (fmul p alpha2 p0) := rfl
      -- Key algebraic bound: |r0 - q2 * p0| ≤ 300 * u
      have hq2_alg : Q.abs (r0 - q2 * p0) ≤ Q.ofNat 300 * u := by
        have hmul_D : (r0 - q2 * p0) * (p0 * p0 + eps * (p1 * p1)) =
            r0 * p0 * (p0 - r0) + r0 * (eps * (p1 * p1)) - (r1 * r1) * p0 := by
          have hq2_eq : q2 = (r0 * r0 + r1 * r1) / (p0 * p0 + eps * (p1 * p1)) := by
            dsimp only [q2, R2, D2]
            have h2p : (0 : Q) < 2 := Q.ofNat_lt.mpr (by decide)
            have hdn : p0 * p0 + eps * (p1 * p1) ≠ 0 := by
              have hpos : 0 < p0 * p0 + eps * (p1 * p1) := by
                have hp0sq : 0 < p0 * p0 := by rw [← Q.abs_mul_abs]; exact Q.mul_pos hp0_pos hp0_pos
                exact Q.lt_of_lt_of_le hp0sq (by have := Q.add_le_add_left (Q.mul_nonneg heps_pos.1 (Q.mul_self_nonneg p1)) (p0 * p0); rw [Q.add_zero] at this; exact this)
              exact hpos.2.symm
            rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv]
            have hinv : (2 * (p0 * p0 + eps * (p1 * p1))).inv = (2 : Q).inv * (p0 * p0 + eps * (p1 * p1)).inv := by
              have hprod : (2 * (p0 * p0 + eps * (p1 * p1))) * ((2 : Q).inv * (p0 * p0 + eps * (p1 * p1)).inv) = 1 := by
                calc (2 * (p0 * p0 + eps * (p1 * p1))) * ((2 : Q).inv * (p0 * p0 + eps * (p1 * p1)).inv)
                    = (2 * (2 : Q).inv) * ((p0 * p0 + eps * (p1 * p1)) * (p0 * p0 + eps * (p1 * p1)).inv) := by ac_rfl
                  _ = 1 * 1 := by rw [Q.mul_inv_cancel h2p.2.symm, Q.mul_inv_cancel hdn]
                  _ = 1 := Q.one_mul 1
              have hne : 2 * (p0 * p0 + eps * (p1 * p1)) ≠ 0 := hD2_pos.2.symm
              calc (2 * (p0 * p0 + eps * (p1 * p1))).inv
                  = (2 * (p0 * p0 + eps * (p1 * p1))).inv * 1 := (Q.mul_one _).symm
                _ = (2 * (p0 * p0 + eps * (p1 * p1))).inv * ((2 * (p0 * p0 + eps * (p1 * p1))) * ((2 : Q).inv * (p0 * p0 + eps * (p1 * p1)).inv)) := by rw [hprod]
                _ = ((2 * (p0 * p0 + eps * (p1 * p1))).inv * (2 * (p0 * p0 + eps * (p1 * p1)))) * ((2 : Q).inv * (p0 * p0 + eps * (p1 * p1)).inv) := by ac_rfl
                _ = (2 : Q).inv * (p0 * p0 + eps * (p1 * p1)).inv := by rw [Q.inv_mul_cancel hne, Q.one_mul]
            rw [hinv]
            calc 2 * (r0 * r0 + r1 * r1) * ((2 : Q).inv * (p0 * p0 + eps * (p1 * p1)).inv)
                = (2 * (2 : Q).inv) * ((r0 * r0 + r1 * r1) * (p0 * p0 + eps * (p1 * p1)).inv) := by ac_rfl
              _ = (r0 * r0 + r1 * r1) * (p0 * p0 + eps * (p1 * p1)).inv := by rw [Q.mul_inv_cancel h2p.2.symm, Q.one_mul]
          have hdn : p0 * p0 + eps * (p1 * p1) ≠ 0 := by
            have hp0sq : 0 < p0 * p0 := by rw [← Q.abs_mul_abs]; exact Q.mul_pos hp0_pos hp0_pos
            exact (Q.lt_of_lt_of_le hp0sq (by have := Q.add_le_add_left (Q.mul_nonneg heps_pos.1 (Q.mul_self_nonneg p1)) (p0 * p0); rw [Q.add_zero] at this; exact this)).2.symm
          rw [hq2_eq, Q.sub_mul]
          have hcanc : (r0 * r0 + r1 * r1) / (p0 * p0 + eps * (p1 * p1)) * p0 * (p0 * p0 + eps * (p1 * p1)) = (r0 * r0 + r1 * r1) * p0 := by
            calc (r0 * r0 + r1 * r1) / (p0 * p0 + eps * (p1 * p1)) * p0 * (p0 * p0 + eps * (p1 * p1))
                = ((r0 * r0 + r1 * r1) / (p0 * p0 + eps * (p1 * p1)) * (p0 * p0 + eps * (p1 * p1))) * p0 := by ac_rfl
              _ = (r0 * r0 + r1 * r1) * p0 := by rw [Q.div_mul_cancel hdn]
          rw [hcanc]
          generalize hE : eps * (p1 * p1) = E
          induction r0 using Quotient.ind with | _ r0 =>
          induction r1 using Quotient.ind with | _ r1 =>
          induction p0 using Quotient.ind with | _ p0 =>
          induction E using Quotient.ind with | _ E =>
          apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw qMulRaw; simp only [Int.natCast_mul]; grind
        -- Bound the 3 terms by (32 + 246 + 22) * u * p0^2 = 300 * u * p0^2
        have ht1 : Q.abs (r0 * p0 * (p0 - r0)) ≤ Q.ofNat 32 * u * (p0 * p0) := by
          rw [Q.abs_mul, Q.abs_mul]
          -- |r0| ≤ (4/3) * |p0|, |p0 - r0| ≤ 24u => |r0| * |p0| * 24u ≤ 32u * p0^2
          have hr_le : Q.ofNat 3 * Q.abs r0 ≤ Q.ofNat 4 * Q.abs p0 := by
            have := Q.mul_le_mul_of_nonneg_left hp0_lo (Q.ofNat_nonneg 4)
            have h3 : Q.ofNat 4 * (Q.ofNat 3 * pow2 (-2) * Q.abs r0) = Q.ofNat 3 * Q.abs r0 := by
              rw [show Q.ofNat 4 * (Q.ofNat 3 * pow2 (-2) * Q.abs r0) = Q.ofNat 3 * (Q.ofNat 4 * pow2 (-2)) * Q.abs r0 by ac_rfl,
                  show Q.ofNat 4 = pow2 2 from Q.four_eq_pow2_two, ← pow2_add, show (2 : Int) + -2 = 0 by omega, pow2_zero, Q.mul_one]
            rw [h3] at this; exact this
          have h1 := Q.mul_le_mul_of_nonneg_left (Q.mul_le_mul_of_nonneg_left hp2_0_close (Q.mul_nonneg (Q.abs_nonneg r0) (Q.abs_nonneg p0))) (Q.ofNat_nonneg 3)
          have h2 : Q.ofNat 3 * (Q.abs r0 * Q.abs p0 * (Q.ofNat 24 * u)) ≤ Q.ofNat 3 * (Q.ofNat 32 * u * (p0 * p0)) := by
            rw [show Q.ofNat 3 * (Q.abs r0 * Q.abs p0 * (Q.ofNat 24 * u)) = (Q.ofNat 3 * Q.abs r0) * (Q.abs p0 * (Q.ofNat 24 * u)) by ac_rfl]
            have := Q.mul_le_mul_of_nonneg_right hr_le (Q.mul_nonneg (Q.abs_nonneg p0) (Q.mul_nonneg (Q.ofNat_nonneg 24) hu_pos.1))
            have h96 : Q.ofNat 4 * Q.abs p0 * (Q.abs p0 * (Q.ofNat 24 * u)) = Q.ofNat 3 * (Q.ofNat 32 * u * (p0 * p0)) := by
              have hc : Q.ofNat 4 * Q.ofNat 24 = Q.ofNat 3 * Q.ofNat 32 := by rw [← Q.ofNat_mul, ← Q.ofNat_mul]
              rw [show Q.ofNat 4 * Q.abs p0 * (Q.abs p0 * (Q.ofNat 24 * u)) = (Q.ofNat 4 * Q.ofNat 24) * u * (Q.abs p0 * Q.abs p0) by ac_rfl,
                  hc, Q.abs_mul_abs]; ac_rfl
            rw [h96] at this; exact this
          have h3p : (0 : Q) < Q.ofNat 3 := Q.ofNat_lt.mpr (by decide)
          have hfin := Q.mul_le_mul_of_nonneg_left (Q.le_trans h1 h2) (Q.inv_pos h3p).1
          rw [← Q.mul_assoc (Q.ofNat 3).inv (Q.ofNat 3), ← Q.mul_assoc (Q.ofNat 3).inv (Q.ofNat 3), Q.inv_mul_cancel h3p.2.symm, Q.one_mul, Q.one_mul] at hfin
          exact hfin
        have ht2 : Q.abs (r0 * (eps * (p1 * p1))) ≤ Q.ofNat 246 * u * (p0 * p0) := by
          rw [Q.abs_mul, Q.abs_of_nonneg (Q.mul_nonneg heps_pos.1 (Q.mul_self_nonneg p1))]
          have h1 := Q.mul_le_mul_of_nonneg_left heps_p2_1_sq (Q.abs_nonneg r0)
          rw [Q.left_distrib] at h1
          -- Part 2a: |r0| * 180 * u * r0^2 ≤ (3/4) * 180 * u * (16/9) * p0^2 = 240 * u * p0^2
          have h2a : Q.abs r0 * (Q.ofNat 180 * u * (r0 * r0)) ≤ Q.ofNat 240 * u * (p0 * p0) := by
            have ha := Q.mul_le_mul_of_nonneg_right hr0_le_34 (Q.mul_nonneg (Q.mul_nonneg (Q.ofNat_nonneg 180) hu_pos.1) (Q.mul_self_nonneg r0))
            have hb : Q.ofNat 3 * pow2 (-2) * (Q.ofNat 180 * u * (r0 * r0)) = Q.ofNat 15 * u * (Q.ofNat 9 * (r0 * r0)) := by
              have h135 : Q.ofNat 3 * Q.ofNat 180 = Q.ofNat 15 * Q.ofNat 9 * pow2 2 := by
                rw [← Q.four_eq_pow2_two]; apply Quotient.sound; show qEquiv _ _; unfold qEquiv qMulRaw; decide
              rw [show Q.ofNat 3 * pow2 (-2) * (Q.ofNat 180 * u * (r0 * r0)) =
                    (Q.ofNat 3 * Q.ofNat 180) * pow2 (-2) * u * (r0 * r0) by ac_rfl,
                  h135, show Q.ofNat 15 * Q.ofNat 9 * pow2 2 * pow2 (-2) * u * (r0 * r0) =
                    Q.ofNat 15 * u * (Q.ofNat 9 * (r0 * r0)) * (pow2 2 * pow2 (-2)) by ac_rfl,
                  ← pow2_add, show (2 : Int) + -2 = 0 by omega, pow2_zero, Q.mul_one]
            rw [hb] at ha
            have hc := Q.mul_le_mul_of_nonneg_left hr0sq_le_p0sq (Q.mul_nonneg (Q.ofNat_nonneg 15) hu_pos.1)
            have h240 : Q.ofNat 15 * u * (Q.ofNat 16 * (p0 * p0)) = Q.ofNat 240 * u * (p0 * p0) := by
              have : Q.ofNat 15 * Q.ofNat 16 = Q.ofNat 240 := (Q.ofNat_mul 15 16).symm
              rw [show Q.ofNat 15 * u * (Q.ofNat 16 * (p0 * p0)) = (Q.ofNat 15 * Q.ofNat 16) * u * (p0 * p0) by ac_rfl, this]
            rw [h240] at hc; exact Q.le_trans ha hc
          -- Part 2b: |r0| * 300 * u^2 ≤ 3 * u * r0^2 ≤ 6 * u * p0^2
          have h2b : Q.abs r0 * (Q.ofNat 300 * (u * u)) ≤ Q.ofNat 6 * u * (p0 * p0) := by
            have h3 : Q.abs r0 * (Q.ofNat 300 * (u * u)) ≤ Q.ofNat 3 * u * (r0 * r0) := by
              rw [show Q.abs r0 * (Q.ofNat 300 * (u * u)) = Q.ofNat 3 * u * (Q.abs r0 * (Q.ofNat 100 * u)) by
                have : Q.ofNat 3 * Q.ofNat 100 = Q.ofNat 300 := (Q.ofNat_mul 3 100).symm
                rw [← this]; ac_rfl]
              have := Q.mul_le_mul_of_nonneg_left (Q.mul_le_mul_of_nonneg_left hlarge (Q.abs_nonneg r0)) (Q.mul_nonneg (Q.ofNat_nonneg 3) hu_pos.1)
              rw [Q.abs_mul_abs] at this; exact this
            have h6 : Q.ofNat 3 * u * (r0 * r0) ≤ Q.ofNat 6 * u * (p0 * p0) := by
              have hmul := Q.mul_le_mul_of_nonneg_left hr0sq_le_p0sq hu_pos.1
              have h27 : u * (Q.ofNat 9 * (r0 * r0)) = Q.ofNat 3 * (Q.ofNat 3 * u * (r0 * r0)) := by
                have : Q.ofNat 3 * Q.ofNat 3 = Q.ofNat 9 := (Q.ofNat_mul 3 3).symm
                rw [← this]; ac_rfl
              have h54 : u * (Q.ofNat 16 * (p0 * p0)) ≤ Q.ofNat 3 * (Q.ofNat 6 * u * (p0 * p0)) := by
                have h18 : Q.ofNat 3 * (Q.ofNat 6 * u * (p0 * p0)) = Q.ofNat 18 * u * (p0 * p0) := by
                  have : Q.ofNat 3 * Q.ofNat 6 = Q.ofNat 18 := (Q.ofNat_mul 3 6).symm
                  rw [← this]; ac_rfl
                rw [h18, show u * (Q.ofNat 16 * (p0 * p0)) = Q.ofNat 16 * u * (p0 * p0) by ac_rfl]
                exact Q.mul_le_mul_of_nonneg_right (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 16 ≤ 18)) hu_pos.1) (Q.mul_self_nonneg p0)
              rw [h27] at hmul
              have h3p : (0 : Q) < Q.ofNat 3 := Q.ofNat_lt.mpr (by decide)
              have hfin := Q.mul_le_mul_of_nonneg_left (Q.le_trans hmul h54) (Q.inv_pos h3p).1
              rw [← Q.mul_assoc (Q.ofNat 3).inv (Q.ofNat 3), ← Q.mul_assoc (Q.ofNat 3).inv (Q.ofNat 3), Q.inv_mul_cancel h3p.2.symm, Q.one_mul, Q.one_mul] at hfin
              exact hfin
            exact Q.le_trans h3 h6
          have h246 : Q.ofNat 240 * u * (p0 * p0) + Q.ofNat 6 * u * (p0 * p0) = Q.ofNat 246 * u * (p0 * p0) := by
            rw [← Q.right_distrib, ← Q.right_distrib, ← Q.ofNat_add]
          exact Q.le_trans h1 (by rw [← h246]; exact Q.add_le_add h2a h2b)
        have ht3 : Q.abs ((r1 * r1) * p0) ≤ Q.ofNat 22 * u * (p0 * p0) := by
          rw [Q.abs_mul, Q.abs_of_nonneg (Q.mul_self_nonneg r1)]
          -- r1^2 ≤ 1296 * u^2, and 75 * u ≤ |p0|, so 1296 * u ≤ 22 * |p0| (since 22 * 75 = 1650 ≥ 1296)!
          have h75u : Q.ofNat 75 * u ≤ Q.abs p0 := by
            have h1 := Q.le_trans (Q.mul_le_mul_of_nonneg_left hlarge (Q.mul_nonneg (Q.ofNat_nonneg 3) (pow2_pos _).1)) hp0_lo
            have h75 : Q.ofNat 3 * pow2 (-2) * (Q.ofNat 100 * u) = Q.ofNat 75 * u := by
              have h100 : Q.ofNat 100 = Q.ofNat 25 * pow2 2 := by rw [← Q.four_eq_pow2_two]; exact (Q.ofNat_mul 25 4).symm
              have h325 : Q.ofNat 3 * Q.ofNat 25 = Q.ofNat 75 := (Q.ofNat_mul 3 25).symm
              rw [h100, show Q.ofNat 3 * pow2 (-2) * (Q.ofNat 25 * pow2 2 * u) =
                    (Q.ofNat 3 * Q.ofNat 25) * (pow2 (-2) * pow2 2) * u by ac_rfl,
                  h325, ← pow2_add, show (-2 : Int) + 2 = 0 by omega, pow2_zero, Q.mul_one]
            rw [h75] at h1; exact h1
          have hr1sq : r1 * r1 ≤ Q.ofNat 1296 * (u * u) := by
            rw [← Q.abs_mul_abs]
            have h := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) hr2_1_bound hr2_1_bound
            have hc : Q.ofNat 36 * Q.ofNat 36 = Q.ofNat 1296 := (Q.ofNat_mul 36 36).symm
            rw [show Q.ofNat 36 * u * (Q.ofNat 36 * u) = (Q.ofNat 36 * Q.ofNat 36) * (u * u) by ac_rfl, hc] at h
            exact h
          have h1296 : Q.ofNat 1296 * (u * u) ≤ Q.ofNat 22 * u * Q.abs p0 := by
            have hle : Q.ofNat 1296 * (u * u) ≤ Q.ofNat 1650 * (u * u) :=
              Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 1296 ≤ 1650)) (Q.mul_nonneg hu_pos.1 hu_pos.1)
            have h1650 : Q.ofNat 1650 * (u * u) = Q.ofNat 22 * u * (Q.ofNat 75 * u) := by
              have : Q.ofNat 22 * Q.ofNat 75 = Q.ofNat 1650 := (Q.ofNat_mul 22 75).symm
              rw [← this]; ac_rfl
            rw [h1650] at hle
            exact Q.le_trans hle (Q.mul_le_mul_of_nonneg_left h75u (Q.mul_nonneg (Q.ofNat_nonneg 22) hu_pos.1))
          have hfin := Q.mul_le_mul_of_nonneg_right (Q.le_trans hr1sq h1296) (Q.abs_nonneg p0)
          rw [Q.mul_assoc (Q.ofNat 22 * u), Q.abs_mul_abs] at hfin; exact hfin
        -- Combine ht1, ht2, ht3 and divide by p0^2 + eps * p1^2 ≥ p0^2
        have hden_ge : p0 * p0 ≤ p0 * p0 + eps * (p1 * p1) := by
          have := Q.add_le_add_left (Q.mul_nonneg heps_pos.1 (Q.mul_self_nonneg p1)) (p0 * p0)
          rw [Q.add_zero] at this; exact this
        have hden_pos : 0 < p0 * p0 + eps * (p1 * p1) :=
          Q.lt_of_lt_of_le (by rw [← Q.abs_mul_abs]; exact Q.mul_pos hp0_pos hp0_pos) hden_ge
        have hN_abs : Q.abs ((r0 - q2 * p0) * (p0 * p0 + eps * (p1 * p1))) ≤ Q.ofNat 300 * u * (p0 * p0 + eps * (p1 * p1)) := by
          rw [hmul_D, Q.sub_eq_add_neg]
          have htri : Q.abs (r0 * p0 * (p0 - r0) + r0 * (eps * (p1 * p1)) + -(r1 * r1 * p0)) ≤
              Q.abs (r0 * p0 * (p0 - r0)) + Q.abs (r0 * (eps * (p1 * p1))) + Q.abs (-(r1 * r1 * p0)) :=
            Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add_right (Q.abs_add_le _ _) _)
          rw [Q.abs_neg] at htri
          have h300 : Q.ofNat 32 * u * (p0 * p0) + Q.ofNat 246 * u * (p0 * p0) + Q.ofNat 22 * u * (p0 * p0) =
              Q.ofNat 300 * u * (p0 * p0) := by
            rw [← Q.right_distrib, ← Q.right_distrib, ← Q.right_distrib, ← Q.right_distrib, ← Q.ofNat_add, ← Q.ofNat_add]
          exact Q.le_trans htri (Q.le_trans (Q.add_le_add (Q.add_le_add ht1 ht2) ht3)
            (by rw [h300]; exact Q.mul_le_mul_of_nonneg_left hden_ge (Q.mul_nonneg (Q.ofNat_nonneg 300) hu_pos.1)))
        rw [Q.abs_mul, Q.abs_of_nonneg hden_pos.1] at hN_abs
        have hfin := Q.mul_le_mul_of_nonneg_right hN_abs (Q.inv_pos hden_pos).1
        rw [Q.mul_assoc (Q.abs _), Q.mul_assoc (Q.ofNat 300 * u), Q.mul_inv_cancel hden_pos.2.symm, Q.mul_one, Q.mul_one] at hfin
        exact hfin
      -- Bound |p0| ≤ 1 (since |r0| ≤ 3/4 and |p0| ≤ (5/4) * |r0| ≤ 15/16 < 1)
      have hp0_le1 : Q.abs p0 ≤ 1 := by
        have h1 := Q.le_trans hp0_hi (Q.mul_le_mul_of_nonneg_left hr0_le_34 (Q.mul_nonneg (Q.ofNat_nonneg 5) (pow2_pos _).1))
        have h15 : Q.ofNat 5 * pow2 (-2) * (Q.ofNat 3 * pow2 (-2)) = Q.ofNat 15 * pow2 (-4) := by
          have : Q.ofNat 5 * Q.ofNat 3 = Q.ofNat 15 := (Q.ofNat_mul 5 3).symm
          rw [show Q.ofNat 5 * pow2 (-2) * (Q.ofNat 3 * pow2 (-2)) = (Q.ofNat 5 * Q.ofNat 3) * (pow2 (-2) * pow2 (-2)) by ac_rfl,
              this, ← pow2_add]; rfl
        have h16 : Q.ofNat 16 * pow2 (-4) = 1 := by
          have : Q.ofNat 16 = pow2 4 := by change pow2Nat 4 = pow2 4; rw [← pow2_ofNat]; rfl
          rw [this, ← pow2_add, show (4 : Int) + -4 = 0 by omega, pow2_zero]
        rw [h15] at h1
        exact Q.le_trans h1 (by rw [← h16]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 15 ≤ 16)) (pow2_pos _).1)
      -- Rounding error in fmul p alpha2 p0 vs q2 * p0: ≤ 51 * u
      have hmul_err : Q.abs (fmul p alpha2 p0 - q2 * p0) ≤ Q.ofNat 51 * u := by
        have htri := abs_sub_le_add_sub (fmul p alpha2 p0) (alpha2 * p0) (q2 * p0)
        have hfl := fl_rel_err p (alpha2 * p0)
        rw [Q.abs_mul, Q.abs_of_nonneg halpha2_nn] at hfl
        have h1 : u * (alpha2 * Q.abs p0) ≤ Q.ofNat 3 * u := by
          have := Q.mul_le_mul_nonneg halpha2_nn (Q.abs_nonneg p0) halpha2_le3 hp0_le1
          rw [Q.mul_one] at this
          have h2 := Q.mul_le_mul_of_nonneg_left this hu_pos.1
          rw [Q.mul_comm u (Q.ofNat 3)] at h2; exact h2
        have h2 : Q.abs (alpha2 * p0 - q2 * p0) ≤ Q.ofNat 48 * u := by
          rw [← Q.sub_mul, Q.abs_mul]
          have ha := Q.mul_le_mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _) halpha2_err hp0_le1
          rw [Q.mul_one] at ha
          have hq3 : q2 ≤ Q.ofNat 3 := by
            have h6 : Q.ofNat 3 = Q.ofNat 6 * pow2 (-1) := by
              have : Q.ofNat 6 = Q.ofNat 3 * pow2 1 := by rw [← Q.two_eq_pow2_one]; exact (Q.ofNat_mul 3 2).symm
              rw [this, Q.mul_assoc, ← pow2_add, show (1 : Int) + -1 = 0 by omega, pow2_zero, Q.mul_one]
            exact Q.le_trans hq2_le (by rw [h6]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 5 ≤ 6)) (pow2_pos _).1)
          have hb := Q.mul_le_mul_of_nonneg_left hq3 (Q.mul_nonneg (Q.ofNat_nonneg 16) hu_pos.1)
          have h48 : Q.ofNat 16 * u * Q.ofNat 3 = Q.ofNat 48 * u := by
            have : Q.ofNat 16 * Q.ofNat 3 = Q.ofNat 48 := (Q.ofNat_mul 16 3).symm
            rw [show Q.ofNat 16 * u * Q.ofNat 3 = (Q.ofNat 16 * Q.ofNat 3) * u by ac_rfl, this]
          rw [h48] at hb; exact Q.le_trans ha hb
        have h51 : Q.ofNat 3 * u + Q.ofNat 48 * u = Q.ofNat 51 * u := by rw [← Q.right_distrib, ← Q.ofNat_add]
        exact Q.le_trans htri (by rw [← h51]; exact Q.add_le_add (Q.le_trans hfl h1) h2)
      -- Rounding error in fadd p x0 (fmul p alpha2 p0): ≤ 6 * u
      have hadd_err : Q.abs (st3.x.v0 - (x0 + fmul p alpha2 p0)) ≤ Q.ofNat 6 * u := by
        rw [hx3_0_def]
        have hfl := fl_rel_err p (x0 + fmul p alpha2 p0)
        have hx0_le2 : Q.abs x0 ≤ Q.ofNat 2 := by
          have h1 : Q.abs x0 ≤ 1 + Q.abs (1 - x0) := by
            have := Q.abs_add_le (1 : Q) (-(1 - x0))
            have hre : 1 + -(1 - x0) = x0 := by rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
            have h1nn : (0 : Q) ≤ 1 := Q.ofNat_nonneg 1
            rw [hre, Q.abs_neg, Q.abs_of_nonneg h1nn] at this; exact this
          have h1mx0 : Q.abs (1 - x0) ≤ 1 := by
            have htri := abs_sub_le_add_sub (1 - x0) r0 0
            rw [Q.sub_zero, Q.sub_zero, Q.abs_sub_comm (1 - x0)] at htri
            have h64 : Q.ofNat 64 * u ≤ pow2 (-2) := by
              have : Q.ofNat 64 = pow2 6 := by change pow2Nat 6 = pow2 6; rw [← pow2_ofNat]; rfl
              rw [this]; dsimp only [u]; rw [← pow2_add]; exact pow2_le_pow2 (by omega)
            have h1eq : pow2 (-2) + Q.ofNat 3 * pow2 (-2) = 1 := by
              have h4 : (1 : Q) + Q.ofNat 3 = Q.ofNat 4 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
              calc pow2 (-2) + Q.ofNat 3 * pow2 (-2)
                  = 1 * pow2 (-2) + Q.ofNat 3 * pow2 (-2) := by rw [Q.one_mul]
                _ = (1 + Q.ofNat 3) * pow2 (-2) := (Q.right_distrib _ _ _).symm
                _ = Q.ofNat 4 * pow2 (-2) := by rw [h4]
                _ = 1 := by rw [show Q.ofNat 4 = pow2 2 from Q.four_eq_pow2_two, ← pow2_add]; exact pow2_zero
            exact Q.le_trans htri (Q.le_trans (Q.add_le_add (Q.le_trans hr2_0_close h64) hr0_le_34) (by rw [h1eq]; exact Q.le_refl _))
          have h11 : (1 : Q) + 1 = Q.ofNat 2 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
          exact Q.le_trans h1 (by rw [← h11]; exact Q.add_le_add_left h1mx0 1)
        have hmp_le4 : Q.abs (fmul p alpha2 p0) ≤ Q.ofNat 4 := by
          have hflm := fl_abs_le_mul p (alpha2 * p0)
          rw [Q.abs_mul, Q.abs_of_nonneg halpha2_nn] at hflm
          have h1 := Q.mul_le_mul_nonneg halpha2_nn (Q.abs_nonneg p0) halpha2_le3 hp0_le1
          rw [Q.mul_one] at h1
          have h1pu : (1 + u) * Q.ofNat 3 ≤ Q.ofNat 4 := by
            rw [Q.right_distrib, Q.one_mul]
            have h3u : u * Q.ofNat 3 ≤ 1 := by
              rw [Q.mul_comm]; exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 3 ≤ 1024)) hu_pos.1) (Q.u_le_inv1024 hp)
            have h31 : Q.ofNat 3 + 1 = Q.ofNat 4 := by apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw; decide
            rw [← h31]; exact Q.add_le_add_left h3u _
          exact Q.le_trans hflm (Q.le_trans (Q.mul_le_mul_of_nonneg_left h1 (Q.add_nonneg (Q.ofNat_nonneg 1) hu_pos.1)) h1pu)
        have hsum_le6 : Q.abs (x0 + fmul p alpha2 p0) ≤ Q.ofNat 6 := by
          have h24 : Q.ofNat 2 + Q.ofNat 4 = Q.ofNat 6 := (Q.ofNat_add 2 4).symm
          exact Q.le_trans (Q.abs_add_le _ _) (by rw [← h24]; exact Q.add_le_add hx0_le2 hmp_le4)
        exact Q.le_trans hfl (by have := Q.mul_le_mul_of_nonneg_left hsum_le6 hu_pos.1; rw [Q.mul_comm u (Q.ofNat 6)] at this; exact this)
      -- Combine all 4 terms: 64 + 300 + 51 + 6 = 421 ≤ 512!
      have hre : 1 - st3.x.v0 = -(r0 - (1 - x0)) + (r0 - q2 * p0) - (fmul p alpha2 p0 - q2 * p0) - (st3.x.v0 - (x0 + fmul p alpha2 p0)) := by
        generalize hm : fmul p alpha2 p0 = m
        generalize hx3 : st3.x.v0 = y
        induction x0 using Quotient.ind with | _ x0 =>
        induction r0 using Quotient.ind with | _ r0 =>
        induction q2 using Quotient.ind with | _ q2 =>
        induction p0 using Quotient.ind with | _ p0 =>
        induction m using Quotient.ind with | _ m =>
        induction y using Quotient.ind with | _ y =>
        apply Quotient.sound; show qEquiv _ _; unfold qEquiv qAddRaw qNegRaw qMulRaw; simp only [Int.natCast_mul]; grind
      rw [hre, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      have htri : Q.abs (-(r0 - (1 - x0)) + (r0 - q2 * p0) + -(fmul p alpha2 p0 - q2 * p0) + -(st3.x.v0 - (x0 + fmul p alpha2 p0))) ≤
          Q.abs (-(r0 - (1 - x0))) + Q.abs (r0 - q2 * p0) + Q.abs (-(fmul p alpha2 p0 - q2 * p0)) + Q.abs (-(st3.x.v0 - (x0 + fmul p alpha2 p0))) :=
        Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add_right
          (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add_right (Q.abs_add_le _ _) _)) _)
      rw [Q.abs_neg, Q.abs_neg, Q.abs_neg] at htri
      have h421 : Q.ofNat 64 * u + Q.ofNat 300 * u + Q.ofNat 51 * u + Q.ofNat 6 * u = Q.ofNat 421 * u := by
        rw [← Q.right_distrib, ← Q.right_distrib, ← Q.right_distrib, ← Q.ofNat_add, ← Q.ofNat_add, ← Q.ofNat_add]
      exact Q.le_trans htri (Q.le_trans (Q.add_le_add (Q.add_le_add (Q.add_le_add hr2_0_close hq2_alg) hmul_err) hadd_err)
        (by rw [h421]; exact Q.mul_le_mul_of_nonneg_right (Q.ofNat_le.mpr (by decide : 421 ≤ 512)) hu_pos.1))
    -- Conclude Case 2 with k = 3!
    have hres3 := relResSq4_symm_le eps st3.x.v0 st3.x.v1 (Q.ofNat 512 * u) hres3_0 hres3_1
    have hres3' : relResSq4 d b (hsCG p d b 3).x ≤ (Q.ofNat 512 * u) * (Q.ofNat 512 * u) := by
      change relResSq4 d b st3.x ≤ _; rw [hx3_eq]; exact hres3
    exact ⟨3, by omega, hres3', hratio _ hres3'⟩

/-! ### Part 10: IEEE-754 `binary64` (`p = 53`) Specializations -/

/-- **Theorem 4 (IEEE-754 `binary64`, `p = 53` Specializations).**
    Explicit instantiations of Theorems 1, 2, and 3 at IEEE-754 double precision (`p = 53`,
    `u = 2^(-53)`):
    1. **Exact breakdown (`ε = 2^(-55)`):** All three standard Lanczos implementations terminate
       with `β_2 = 0` and an exactly singular tridiagonal matrix `T_2` (`det = 0`, `LDL^T` pivot `0`),
       and even Moore–Penrose pseudoinverse fallback gives `relResSq4 = 1/2`, whereas Hestenes–Stiefel
       CG reaches the exact solution (`relResSq4 = 0`, `relFerrSq4 = 0`) at step 3.
    2. **Well-conditioned separation (`s = 50`, `ε = 2^(-50) + 2^(-55)`, `κ(A) < 2^50 = u⁻¹ / 8`):**
       All three standard Lanczos implementations terminate at step 2 with `β_2 = 0` and exact
       tridiagonal solve residual `relResSq4 = 2^(-11) = 1/2048` (`‖r‖₂/‖b‖₂ = 1/(32√2) ≈ 0.0221`),
       while Hestenes–Stiefel CG achieves `relResSq4 ≤ 2^(-88)` (`‖r‖₂/‖b‖₂ ≤ 2^(-44) ≈ 5.68 × 10⁻¹⁴`)
       within 3 steps — a formally certified separation factor exceeding `2^77` in squared residual
       (`> 2^38 > 2.7 × 10¹¹` in residual norm). -/
theorem theorem_binary64_specializations :
    let eps1 : Q := pow2 (-55)
    let d1 : Vec4 := ⟨1, eps1, 1, eps1⟩
    let b : Vec4 := ⟨1, 1, 1, 1⟩
    let st1 := lanczosStd2 53 d1 b
    let xP1 := lanczosPseudoinv2 st1
    let eps2 : Q := pow2 (-50) + pow2 (-55)
    let d2 : Vec4 := ⟨1, eps2, 1, eps2⟩
    let st2 := lanczosStd2 53 d2 b
    let xL2 := lanczosExactSolve2 st2
    -- Part 1: Breakdown separation at p = 53
    (st1 = lanczosPaige2 53 d1 b ∧
     lanczosPaige2 53 d1 b = lanczosReorth2 53 d1 b ∧
     st1.beta2 = 0 ∧
     tridiagDet2 st1 = 0 ∧
     tridiagLDLPivot2 st1 = 0 ∧
     relResSq4 d1 b xP1 = pow2 (-1) ∧
     relResSq4 d1 b (hsCG 53 d1 b 3).x = 0 ∧
     relFerrSq4 (hsCG 53 d1 b 3).x ⟨1, pow2 55, 1, pow2 55⟩ = 0) ∧
    -- Part 2: Well-conditioned separation at p = 53, s = 50
    (st2 = lanczosPaige2 53 d2 b ∧
     lanczosPaige2 53 d2 b = lanczosReorth2 53 d2 b ∧
     st2.beta2 = 0 ∧
     relResSq4 d2 b xL2 = pow2 (-11) ∧
     ∃ k : Nat, k ≤ 3 ∧
       relResSq4 d2 b (hsCG 53 d2 b k).x ≤ pow2 (-88) ∧
       relResSq4 d2 b (hsCG 53 d2 b k).x ≤ pow2 (-77) * relResSq4 d2 b xL2) := by
  have h1 := theorem_breakdown_all_precisions 53 (by decide)
  have h2 := theorem_well_conditioned_lanczos_all_precisions 53 50 (by decide) (by decide) (by decide)
  have h3 := theorem_well_conditioned_cg_separation 53 50 (by decide) (by decide) (by decide)
  refine ⟨⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1,
           h1.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.1,
           h1.2.1, h1.2.2.1⟩,
          ⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, ?_, ?_⟩⟩
  · have hr := h2.2.2.2.2.2.2.1
    change relResSq4 { v0 := 1, v1 := pow2 (-50) + pow2 (-55), v2 := 1, v3 := pow2 (-50) + pow2 (-55) }
      { v0 := 1, v1 := 1, v2 := 1, v3 := 1 }
      (lanczosExactSolve2
        (lanczosStd2 53 { v0 := 1, v1 := pow2 (-50) + pow2 (-55), v2 := 1, v3 := pow2 (-50) + pow2 (-55) }
          { v0 := 1, v1 := 1, v2 := 1, v3 := 1 })) =
      pow2 (-5) * (pow2 50 * pow2 (-53)) * (pow2 50 * pow2 (-53)) at hr
    rw [hr, ← pow2_add, ← pow2_add, ← pow2_add]; rfl
  · rcases h3 with ⟨k, hk, hcg, hrat⟩
    refine ⟨k, hk, ?_, ?_⟩
    · have h512 : (Q.ofNat 512 * pow2 (-53)) * (Q.ofNat 512 * pow2 (-53)) = pow2 (-88) := by
        have h9 : Q.ofNat 512 = pow2 9 := by change pow2Nat 9 = pow2 9; rw [← pow2_ofNat]; rfl
        rw [h9, show pow2 9 * pow2 (-53) * (pow2 9 * pow2 (-53)) = pow2 9 * pow2 9 * pow2 (-53) * pow2 (-53) by ac_rfl,
            ← pow2_add, ← pow2_add, ← pow2_add]; rfl
      change relResSq4 _ _ _ ≤ (Q.ofNat 512 * pow2 (-53)) * (Q.ofNat 512 * pow2 (-53)) at hcg
      rw [h512] at hcg; exact hcg
    · exact hrat

end CGvsLanczos

#print axioms CGvsLanczos.theorem_breakdown_all_precisions
#print axioms CGvsLanczos.theorem_well_conditioned_lanczos_all_precisions
#print axioms CGvsLanczos.theorem_well_conditioned_cg_separation
#print axioms CGvsLanczos.theorem_binary64_specializations
