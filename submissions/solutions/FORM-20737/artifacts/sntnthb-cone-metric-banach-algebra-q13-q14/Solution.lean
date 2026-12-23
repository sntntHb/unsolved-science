/-!
# Complete Resolution of Sastry–Naidu–Bakeshie Open Problems (Questions 1.3 and 1.4)
# and Refutation of Theorem 2.5 in Ahmed–Mitrović–Salunke (2017)

This standalone Lean 4 file (`Init`-only, zero external imports) constructs the
Cauchy-complete ordered field of real numbers `Real`, defines real unital Banach
algebras, Banach algebra cones (closed, solid, normal), and complete cone metric
spaces over Banach algebras, and proves the complete resolution of both open
problems stated in:
  A. Ahmed, Z. D. Mitrović, J. N. Salunke,
  "On some open problems in cone metric space over Banach algebra",
  Journal of Linear and Topological Algebra 06(04) (2017), 261–267
  (originally posed by K. P. R. Sastry, G. A. Naidu, T. Bakeshie, 2012).

Main results:
1. `question_1_3_prec_disproof`:
   Question 1.3 with `θ ≺ k ≺ e` is FALSE (explicit counterexample in `ℝ²`).
2. `question_1_3_ll_proof`:
   Question 1.3 with `θ ≺ k ≪ e` is TRUE (for every solid cone, without normality).
3. `question_1_4_prec_and_theorem_2_5_disproof`:
   Question 1.4 with `θ ≺ k ≺ (1/2)e` is FALSE, and Theorem 2.5 of Ahmed–Mitrović–Salunke
   (2017) is FALSE (explicit counterexample in `ℝ²` where `k⁻¹ ∈ P` and `(e - k)⁻¹ ∈ P`).
4. `question_1_4_ll_proof`:
   Question 1.4 with `θ ≺ k ≪ (1/2)e` is TRUE (for every solid cone, without normality
   or invertibility of `k`).
-/

namespace ConeMetricBanachAlgebra

/-! ## Part 1: Rational Numbers `Q` -/

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace QRep

def eqv (a b : QRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem eqv_refl (a : QRep) : eqv a a := rfl

theorem eqv_symm {a b : QRep} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : QRep} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance instSetoid : Setoid QRep where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def ofInt (n : Int) : QRep := ⟨n, 1, by omega⟩

def add (a b : QRep) : QRep :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : QRep) : QRep := ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : QRep) : QRep :=
  if h1 : 0 < a.num then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    ⟨0, 1, by omega⟩

def le (a b : QRep) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : QRep) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

theorem add_resp {a₁ a₂ b₁ b₂ : QRep} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (add a₁ b₁) (add a₂ b₂) := by
  unfold eqv add at *; simp only [Int.natCast_mul]; grind

theorem neg_resp {a₁ a₂ : QRep} (ha : eqv a₁ a₂) : eqv (neg a₁) (neg a₂) := by
  unfold eqv neg at *; grind

theorem mul_resp {a₁ a₂ b₁ b₂ : QRep} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (mul a₁ b₁) (mul a₂ b₂) := by
  unfold eqv mul at *; simp only [Int.natCast_mul]; grind

theorem inv_resp {a₁ a₂ : QRep} (ha : eqv a₁ a₂) : eqv (inv a₁) (inv a₂) := by
  unfold eqv inv at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  by_cases h1 : 0 < a₁.num
  · have h2 : 0 < a₂.num := by
      have hp : 0 < a₁.num * (a₂.den : Int) := Int.mul_pos h1 hd2
      rw [ha] at hp
      exact Classical.byContradiction fun hle => by
        have : a₂.num * (a₁.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
    simp only [h1, h2, dite_true]
    have e1 : ((a₁.num.toNat : Nat) : Int) = a₁.num := by omega
    have e2 : ((a₂.num.toNat : Nat) : Int) = a₂.num := by omega
    rw [e1, e2]; grind
  · by_cases h1' : a₁.num < 0
    · have h2 : ¬(0 < a₂.num) := by
        intro hc
        have : 0 < a₂.num * (a₁.den : Int) := Int.mul_pos hc hd1
        have : a₁.num * (a₂.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        omega
      have h2' : a₂.num < 0 := by
        have hn : a₁.num * (a₂.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        rw [ha] at hn
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a₂.num * (a₁.den : Int) := Int.mul_nonneg (by omega) (by omega)
          omega
      simp only [h1, h1', h2, h2', dite_false, dite_true]
      have e1 : (((-a₁.num).toNat : Nat) : Int) = -a₁.num := by omega
      have e2 : (((-a₂.num).toNat : Nat) : Int) = -a₂.num := by omega
      rw [e1, e2]; grind
    · have ha1 : a₁.num = 0 := by omega
      have ha2 : a₂.num = 0 := by
        rw [ha1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (by omega)
      simp only [ha1, ha2, Int.lt_irrefl, dite_false]

theorem le_resp {a₁ a₂ b₁ b₂ : QRep} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    le a₁ b₁ ↔ le a₂ b₂ := by
  unfold eqv le at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  have he1 : (0 : Int) < b₁.den := by have := b₁.den_pos; omega
  have he2 : (0 : Int) < b₂.den := by have := b₂.den_pos; omega
  constructor <;> intro h
  · have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) ≤ b₁.num * a₁.den * (a₂.den * b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (by omega) (by omega))
    have eL : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by grind
    have eR : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by grind
    rw [eL, eR] at h1
    exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos hd1 he1)
  · have h1 : a₂.num * b₂.den * (a₁.den * b₁.den) ≤ b₂.num * a₂.den * (a₁.den * b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (by omega) (by omega))
    have eL : a₂.num * b₂.den * (a₁.den * b₁.den) = a₁.num * b₁.den * (a₂.den * b₂.den) := by grind
    have eR : b₂.num * a₂.den * (a₁.den * b₁.den) = b₁.num * a₁.den * (a₂.den * b₂.den) := by grind
    rw [eL, eR] at h1
    exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos hd2 he2)

theorem lt_resp {a₁ a₂ b₁ b₂ : QRep} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    lt a₁ b₁ ↔ lt a₂ b₂ := by
  unfold eqv lt at *
  have hd1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have hd2 : (0 : Int) < a₂.den := by have := a₂.den_pos; omega
  have he1 : (0 : Int) < b₁.den := by have := b₁.den_pos; omega
  have he2 : (0 : Int) < b₂.den := by have := b₂.den_pos; omega
  constructor <;> intro h
  · have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) < b₁.num * a₁.den * (a₂.den * b₂.den) :=
      Int.mul_lt_mul_of_pos_right h (Int.mul_pos hd2 he2)
    have eL : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by grind
    have eR : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by grind
    rw [eL, eR] at h1
    exact Int.lt_of_mul_lt_mul_right h1 (Int.mul_nonneg (by omega) (by omega))
  · have h1 : a₂.num * b₂.den * (a₁.den * b₁.den) < b₂.num * a₂.den * (a₁.den * b₁.den) :=
      Int.mul_lt_mul_of_pos_right h (Int.mul_pos hd1 he1)
    have eL : a₂.num * b₂.den * (a₁.den * b₁.den) = a₁.num * b₁.den * (a₂.den * b₂.den) := by grind
    have eR : b₂.num * a₂.den * (a₁.den * b₁.den) = b₁.num * a₁.den * (a₂.den * b₂.den) := by grind
    rw [eL, eR] at h1
    exact Int.lt_of_mul_lt_mul_right h1 (Int.mul_nonneg (by omega) (by omega))

end QRep

def Q : Type := Quotient QRep.instSetoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk QRep.instSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : Q := mk n 1 (by omega)
def ofNat (n : Nat) : Q := ofInt n

instance : Zero Q := ⟨ofInt 0⟩
instance : One Q := ⟨ofInt 1⟩
instance : OfNat Q n := ⟨ofNat n⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (QRep.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRep.add_resp ha hb))

def neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk _ (QRep.neg a))
    (fun _ _ ha => Quotient.sound (QRep.neg_resp ha))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (QRep.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRep.mul_resp ha hb))

def inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk _ (QRep.inv a))
    (fun _ _ ha => Quotient.sound (QRep.inv_resp ha))

def div (a b : Q) : Q := mul a (inv b)

def le : Q → Q → Prop :=
  Quotient.lift₂ QRep.le (fun _ _ _ _ ha hb => propext (QRep.le_resp ha hb))

def lt : Q → Q → Prop :=
  Quotient.lift₂ QRep.lt (fun _ _ _ _ ha hb => propext (QRep.lt_resp ha hb))

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.add; simp only [Int.natCast_mul]; grind

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.add; simp only [Int.natCast_mul]; grind

theorem zero_add (a : Q) : 0 + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.add; simp only [Int.natCast_mul]; grind

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.add QRep.neg; simp only [Int.natCast_mul]; grind

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.mul; simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.mul; simp only [Int.natCast_mul]; grind

theorem one_mul (a : Q) : 1 * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.mul; simp only [Int.natCast_mul]; grind

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.mul; simp only [Int.natCast_mul]; grind

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.add QRep.mul; simp only [Int.natCast_mul]; grind

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel (a : Q) (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ a =>
  have hnum : a.num ≠ 0 := by
    intro h0; apply ha; apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv; dsimp only; omega
  apply Quotient.sound; show QRep.eqv _ _
  unfold QRep.eqv QRep.mul QRep.inv
  by_cases h1 : 0 < a.num
  · simp only [h1, dite_true, Int.natCast_mul]
    have e1 : ((a.num.toNat : Nat) : Int) = a.num := by omega
    rw [e1]; grind
  · have h2 : a.num < 0 := by omega
    simp only [h1, h2, dite_false, dite_true, Int.natCast_mul]
    have e1 : (((-a.num).toNat : Nat) : Int) = -a.num := by omega
    rw [e1]; grind

theorem neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with | _ a =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.neg; grind

theorem neg_zero : -(0 : Q) = 0 := by
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.neg; dsimp only; omega

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.add QRep.neg; simp only [Int.natCast_mul]; grind

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.mul QRep.neg; simp only [Int.natCast_mul]; grind

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ a => exact Int.le_refl _

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change QRep.le a b at hab; change QRep.le b c at hbc; change QRep.le a c
  unfold QRep.le at *
  have ha : (0 : Int) < a.den := by have := a.den_pos; omega
  have hb : (0 : Int) < b.den := by have := b.den_pos; omega
  have hc : (0 : Int) < c.den := by have := c.den_pos; omega
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (by omega)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (by omega)
  have e1 : b.num * a.den * c.den = b.num * c.den * a.den := by grind
  have e2 : a.num * b.den * c.den = a.num * c.den * b.den := by grind
  have e3 : c.num * b.den * a.den = c.num * a.den * b.den := by grind
  rw [e2] at h1; rw [← e1] at h2; rw [e3] at h2
  exact Int.le_of_mul_le_mul_right (Int.le_trans h1 h2) hb

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change QRep.le a b at hab; change QRep.le b a at hba
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.le at *; omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change QRep.le a b ∨ QRep.le b a; unfold QRep.le; omega

theorem lt_iff_le_not_le (a b : Q) : a < b ↔ a ≤ b ∧ ¬(b ≤ a) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change QRep.lt a b ↔ QRep.le a b ∧ ¬QRep.le b a; unfold QRep.lt QRep.le; omega

theorem not_le_iff_lt (a b : Q) : ¬(a ≤ b) ↔ b < a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change ¬QRep.le a b ↔ QRep.lt b a; unfold QRep.lt QRep.le; omega

theorem not_lt_iff_le (a b : Q) : ¬(a < b) ↔ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change ¬QRep.lt a b ↔ QRep.le b a; unfold QRep.lt QRep.le; omega

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := ((lt_iff_le_not_le a b).mp h).1

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun hc => h2.2 (le_trans hc h1)⟩

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at h1 ⊢
  exact ⟨le_trans h1.1 h2, fun hc => h1.2 (le_trans h2 hc)⟩

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt (le_of_lt h1) h2

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  change QRep.le a b at h; change QRep.le (QRep.add c a) (QRep.add c b)
  unfold QRep.le QRep.add at *; simp only [Int.natCast_mul]
  have hc : (0 : Int) < c.den := by have := c.den_pos; omega
  have h1 : a.num * b.den * (c.den * c.den) ≤ b.num * a.den * (c.den * c.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (by omega) (by omega))
  have eL : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
      c.num * a.den * c.den * b.den + a.num * b.den * (c.den * c.den) := by grind
  have eR : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
      c.num * a.den * c.den * b.den + b.num * a.den * (c.den * c.den) := by grind
  rw [eL, eR]; omega

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_left h.1 c, fun hc => h.2 ?_⟩
  have := add_le_add_left hc (-c)
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at this
  exact this

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have := add_le_add_left (add_le_add_right h (-a)) (-b)
  rw [add_neg_cancel, ← add_assoc, neg_add_cancel, zero_add, add_zero] at this
  exact this

theorem neg_lt_neg {a b : Q} (h : a < b) : -b < -a := by
  rw [lt_iff_le_not_le] at h ⊢
  exact ⟨neg_le_neg h.1, fun hc => h.2 (by have := neg_le_neg hc; rw [neg_neg, neg_neg] at this; exact this)⟩

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change QRep.le (QRep.ofInt 0) a at ha
  change QRep.le (QRep.ofInt 0) b at hb
  change QRep.le (QRep.ofInt 0) (QRep.mul a b)
  unfold QRep.le QRep.ofInt QRep.mul at *; dsimp only at *
  have ha' : 0 ≤ a.num := by omega
  have hb' : 0 ≤ b.num := by omega
  have hab := Int.mul_nonneg ha' hb'
  omega

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  change QRep.lt (QRep.ofInt 0) a at ha
  change QRep.lt (QRep.ofInt 0) b at hb
  change QRep.lt (QRep.ofInt 0) (QRep.mul a b)
  unfold QRep.lt QRep.ofInt QRep.mul at *; dsimp only at *
  have ha' : 0 < a.num := by omega
  have hb' : 0 < b.num := by omega
  have hab := Int.mul_pos ha' hb'
  omega

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by
    have := add_le_add_right h (-a); rw [add_neg_cancel] at this; exact this
  have hmul : 0 ≤ c * (b - a) := mul_nonneg hc hba
  have := add_le_add_right hmul (c * a)
  rw [zero_add, sub_eq_add_neg, left_distrib, mul_neg, add_assoc, neg_add_cancel, add_zero] at this
  exact this

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hba : 0 < b - a := by
    have := add_lt_add_right h (-a); rw [add_neg_cancel] at this; exact this
  have hmul : 0 < c * (b - a) := mul_pos hc hba
  have := add_lt_add_right hmul (c * a)
  rw [zero_add, sub_eq_add_neg, left_distrib, mul_neg, add_assoc, neg_add_cancel, add_zero] at this
  exact this

theorem zero_lt_one : (0 : Q) < 1 := by
  change QRep.lt (QRep.ofInt 0) (QRep.ofInt 1); unfold QRep.lt QRep.ofInt; dsimp only; omega

theorem zero_lt_two : (0 : Q) < 2 := by
  change QRep.lt (QRep.ofInt 0) (QRep.ofInt 2); unfold QRep.lt QRep.ofInt; dsimp only; omega

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  have hne : a ≠ 0 := fun heq => by rw [heq] at ha; exact (lt_iff_le_not_le 0 0).mp ha |>.2 (le_refl 0)
  rcases le_total (inv a) 0 with h | h
  · exfalso
    have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left h (le_of_lt ha)
    rw [mul_inv_cancel a hne, mul_zero] at h1
    exact (lt_iff_le_not_le 0 1).mp zero_lt_one |>.2 h1
  · have hne' : inv a ≠ 0 := by
      intro h0
      have := mul_inv_cancel a hne
      rw [h0, mul_zero] at this
      have h01 := zero_lt_one
      rw [← this] at h01
      exact (lt_iff_le_not_le 0 0).mp h01 |>.2 (le_refl 0)
    rw [lt_iff_le_not_le]
    exact ⟨h, fun hle => hne' (le_antisymm hle h)⟩

noncomputable def abs (a : Q) : Q :=
  letI := Classical.propDecidable
  if 0 ≤ a then a else -a

theorem abs_of_nonneg {a : Q} (h : 0 ≤ a) : abs a = a := by
  unfold abs; simp [h]

theorem abs_of_neg {a : Q} (h : ¬(0 ≤ a)) : abs a = -a := by
  unfold abs; simp [h]

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h]; exact h
  · rw [abs_of_neg h]
    have := neg_le_neg (le_of_lt ((not_le_iff_lt 0 a).mp h))
    rw [neg_zero] at this; exact this

theorem le_abs_self (a : Q) : a ≤ abs a := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h]; exact le_refl a
  · rw [abs_of_neg h]
    have hlt : a < 0 := (not_le_iff_lt 0 a).mp h
    have hpos : 0 ≤ -a := by have := neg_le_neg (le_of_lt hlt); rw [neg_zero] at this; exact this
    exact le_trans (le_of_lt hlt) hpos

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h]
    have hneg : -a ≤ 0 := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    exact le_trans hneg h
  · rw [abs_of_neg h]; exact le_refl (-a)

theorem abs_le_iff {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self a) h)
    rw [neg_neg] at this; exact this
  · rintro ⟨h1, h2⟩
    by_cases h : 0 ≤ a
    · rw [abs_of_nonneg h]; exact h2
    · rw [abs_of_neg h]; have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem abs_lt_iff {a b : Q} : abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_abs_self a) h⟩
    have := neg_lt_neg (lt_of_le_of_lt (neg_le_abs_self a) h)
    rw [neg_neg] at this; exact this
  · rintro ⟨h1, h2⟩
    by_cases h : 0 ≤ a
    · rw [abs_of_nonneg h]; exact h2
    · rw [abs_of_neg h]; have := neg_lt_neg h1; rw [neg_neg] at this; exact this

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  apply le_antisymm
  · rw [abs_le_iff]
    exact ⟨neg_le_neg (le_abs_self a), neg_le_abs_self a⟩
  · rw [abs_le_iff]
    refine ⟨?_, ?_⟩
    · have := neg_le_neg (le_abs_self (-a)); rw [neg_neg] at this; exact this
    · have := neg_le_abs_self (-a); rw [neg_neg] at this; exact this

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : a - b = -(b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [h, abs_neg]

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]
    exact add_le_add (by have := neg_le_neg (neg_le_abs_self a); rw [neg_neg] at this; exact this)
                     (by have := neg_le_neg (neg_le_abs_self b); rw [neg_neg] at this; exact this)
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · rw [abs_of_nonneg ha, abs_of_neg hb]
    have hbn : 0 ≤ -b := by have := neg_le_neg (le_of_lt ((not_le_iff_lt 0 b).mp hb)); rw [neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg ha hbn); rw [mul_neg, neg_neg, neg_zero] at this; exact this
    by_cases h0 : 0 ≤ a * b
    · have heq : a * b = 0 := le_antisymm hab h0
      rw [abs_of_nonneg h0, mul_neg, heq, neg_zero]
    · rw [abs_of_neg h0, mul_neg]
  · rw [abs_of_neg ha, abs_of_nonneg hb]
    have han : 0 ≤ -a := by have := neg_le_neg (le_of_lt ((not_le_iff_lt 0 a).mp ha)); rw [neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg han hb); rw [neg_mul, neg_neg, neg_zero] at this; exact this
    by_cases h0 : 0 ≤ a * b
    · have heq : a * b = 0 := le_antisymm hab h0
      rw [abs_of_nonneg h0, neg_mul, heq, neg_zero]
    · rw [abs_of_neg h0, neg_mul]
  · rw [abs_of_neg ha, abs_of_neg hb]
    have han : 0 ≤ -a := by have := neg_le_neg (le_of_lt ((not_le_iff_lt 0 a).mp ha)); rw [neg_zero] at this; exact this
    have hbn : 0 ≤ -b := by have := neg_le_neg (le_of_lt ((not_le_iff_lt 0 b).mp hb)); rw [neg_zero] at this; exact this
    have heq : (-a) * (-b) = a * b := by rw [neg_mul, mul_neg, neg_neg]
    have hab : 0 ≤ a * b := by rw [← heq]; exact mul_nonneg han hbn
    rw [abs_of_nonneg hab, heq]

theorem abs_sub_abs_le (a b : Q) : abs (abs a - abs b) ≤ abs (a - b) := by
  rw [abs_le_iff]
  have h1 : abs a ≤ abs (a - b) + abs b := by
    have heq : a = (a - b) + b := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    have := abs_add_le (a - b) b; rwa [← heq] at this
  have h2 : abs b ≤ abs (a - b) + abs a := by
    have heq : b = (b - a) + a := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    have := abs_add_le (b - a) a; rw [← heq, abs_sub_comm] at this; exact this
  constructor
  · have h3 := add_le_add_right h2 (-abs b)
    rw [add_neg_cancel] at h3
    have h4 := add_le_add_left h3 (-abs (a - b))
    rw [add_zero, ← add_assoc, ← add_assoc, neg_add_cancel, zero_add] at h4
    exact h4
  · have h4 := add_le_add_right h1 (-abs b)
    rw [add_assoc, add_neg_cancel, add_zero] at h4
    exact h4

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem half_pos {ε : Q} (hε : 0 < ε) : 0 < ε / 2 := mul_pos hε (inv_pos zero_lt_two)

theorem half_add_half (ε : Q) : ε / 2 + ε / 2 = ε := by
  change ε * inv 2 + ε * inv 2 = ε
  rw [← left_distrib]
  have h2 : (2 : Q) ≠ 0 := fun hc => by
    have hlt := zero_lt_two; rw [hc] at hlt
    exact (lt_iff_le_not_le 0 0).mp hlt |>.2 (le_refl 0)
  have h11 : inv 2 + inv 2 = (2 : Q) * inv 2 := by
    have : (2 : Q) = 1 + 1 := by
      apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.add; dsimp only; omega
    rw [this, right_distrib, one_mul]
  rw [h11, mul_inv_cancel 2 h2, mul_one]

theorem exists_nat_gt (q : Q) : ∃ n : Nat, q < ofNat n := by
  induction q using Quotient.ind with | _ q =>
  refine ⟨q.num.toNat + 1, ?_⟩
  change QRep.lt q (QRep.ofInt (q.num.toNat + 1 : Nat))
  unfold QRep.lt QRep.ofInt; dsimp only
  have hd : (1 : Int) ≤ q.den := by have := q.den_pos; omega
  have h1 : q.num < ((q.num.toNat + 1 : Nat) : Int) := by omega
  have h2 : ((q.num.toNat + 1 : Nat) : Int) * 1 ≤ ((q.num.toNat + 1 : Nat) : Int) * q.den :=
    Int.mul_le_mul_of_nonneg_left hd (by omega)
  omega

theorem ofNat_pos (n : Nat) : (0 : Q) < ofNat (n + 1) := by
  change QRep.lt (QRep.ofInt 0) (QRep.ofInt (n + 1 : Nat))
  unfold QRep.lt QRep.ofInt; dsimp only; omega

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change QRep.le (QRep.ofInt m) (QRep.ofInt n)
  unfold QRep.le QRep.ofInt; dsimp only; omega

theorem inv_le_inv_of_pos {a b : Q} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hna : a ≠ 0 := fun h => by rw [h] at ha; exact (lt_iff_le_not_le 0 0).mp ha |>.2 (le_refl 0)
  have hnb : b ≠ 0 := fun h => by rw [h] at hb; exact (lt_iff_le_not_le 0 0).mp hb |>.2 (le_refl 0)
  have h1 : a * inv b ≤ b * inv b := mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hb))
  rw [mul_inv_cancel b hnb] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos ha))
  rw [← mul_assoc, mul_comm (inv a) a, mul_inv_cancel a hna, one_mul, mul_one] at h2
  exact h2

theorem inv_lt_of_lt_inv {a b : Q} (ha : 0 < a) (hb : 0 < b) (h : inv b < a) : inv a < b := by
  have hna : a ≠ 0 := fun hc => by rw [hc] at ha; exact (lt_iff_le_not_le 0 0).mp ha |>.2 (le_refl 0)
  have hnb : b ≠ 0 := fun hc => by rw [hc] at hb; exact (lt_iff_le_not_le 0 0).mp hb |>.2 (le_refl 0)
  have h1 : b * inv b < b * a := mul_lt_mul_of_pos_left h hb
  rw [mul_inv_cancel b hnb] at h1
  have h2 := mul_lt_mul_of_pos_left h1 (inv_pos ha)
  rw [mul_one, mul_comm b a, ← mul_assoc, mul_comm (inv a) a, mul_inv_cancel a hna, one_mul] at h2
  exact h2

theorem exists_inv_nat_lt {ε : Q} (hε : 0 < ε) : ∃ n : Nat, inv (ofNat (n + 1)) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (inv ε)
  refine ⟨n, ?_⟩
  have hn1 : inv ε < ofNat (n + 1) := lt_of_lt_of_le hn (ofNat_le_ofNat (Nat.le_succ n))
  exact inv_lt_of_lt_inv (ofNat_pos n) hε hn1

instance : Trans (· ≤ · : Q → Q → Prop) (· < ·) (· < ·) where
  trans := Q.lt_of_le_of_lt

instance : Trans (· < · : Q → Q → Prop) (· ≤ ·) (· < ·) where
  trans := Q.lt_of_lt_of_le

instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ ·) (· ≤ ·) where
  trans := Q.le_trans

instance : Trans (· < · : Q → Q → Prop) (· < ·) (· < ·) where
  trans := Q.lt_trans

end Q

/-! ## Part 2: Cauchy-Complete Real Numbers `Real` -/

def IsCauchyQ (f : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (f m - f n) < ε

structure CauchySeq where
  seq : Nat → Q
  isCauchy : IsCauchyQ seq

namespace CauchySeq

def eqv (f g : CauchySeq) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (f.seq n - g.seq n) < ε

theorem eqv_refl (f : CauchySeq) : eqv f f := fun ε hε =>
  ⟨0, fun n _ => by
    rw [Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε⟩

theorem eqv_symm {f g : CauchySeq} (h : eqv f g) : eqv g f := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem eqv_trans {f g h : CauchySeq} (hfg : eqv f g) (hgh : eqv g h) : eqv f h := fun ε hε => by
  obtain ⟨N1, hN1⟩ := hfg (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hgh (ε / 2) (Q.half_pos hε)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right N1 N2) hn
  have hsub : f.seq n - h.seq n = (f.seq n - g.seq n) + (g.seq n - h.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.add_assoc, ← Q.add_assoc (-g.seq n) (g.seq n), Q.neg_add_cancel, Q.zero_add]
  rw [hsub]
  calc Q.abs ((f.seq n - g.seq n) + (g.seq n - h.seq n))
      ≤ Q.abs (f.seq n - g.seq n) + Q.abs (g.seq n - h.seq n) := Q.abs_add_le _ _
    _ < ε / 2 + ε / 2 := Q.add_lt_add (hN1 n hn1) (hN2 n hn2)
    _ = ε := Q.half_add_half ε

instance instSetoid : Setoid CauchySeq where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

theorem bounded (f : CauchySeq) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (f.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := f.isCauchy 1 Q.zero_lt_one
  have hfin : ∀ k : Nat, ∃ M : Q, 0 < M ∧ ∀ n : Nat, n ≤ k → Q.abs (f.seq n) ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨Q.abs (f.seq 0) + 1, ?_, fun n hn => ?_⟩
      · exact Q.lt_of_le_of_lt (Q.abs_nonneg _) (by
          have := Q.add_lt_add_left Q.zero_lt_one (Q.abs (f.seq 0))
          rwa [Q.add_zero] at this)
      · have h0 : n = 0 := by omega
        rw [h0]
        have := Q.add_le_add_left (Q.le_of_lt Q.zero_lt_one) (Q.abs (f.seq 0))
        rwa [Q.add_zero] at this
    | succ k ih =>
      obtain ⟨M, hMpos, hM⟩ := ih
      refine ⟨M + Q.abs (f.seq (k + 1)), ?_, fun n hn => ?_⟩
      · exact Q.lt_of_lt_of_le hMpos (by
          have := Q.add_le_add_left (Q.abs_nonneg (f.seq (k + 1))) M
          rwa [Q.add_zero] at this)
      · by_cases hle : n ≤ k
        · exact Q.le_trans (hM n hle) (by
            have := Q.add_le_add_left (Q.abs_nonneg (f.seq (k + 1))) M
            rwa [Q.add_zero] at this)
        · have heq : n = k + 1 := by omega
          rw [heq]
          have := Q.add_le_add_right (Q.le_of_lt hMpos) (Q.abs (f.seq (k + 1)))
          rwa [Q.zero_add] at this
  obtain ⟨M, hMpos, hM⟩ := hfin N
  refine ⟨M + 1, ?_, fun n => ?_⟩
  · exact Q.lt_trans hMpos (by
      have := Q.add_lt_add_left Q.zero_lt_one M; rwa [Q.add_zero] at this)
  · by_cases hn : n ≤ N
    · exact Q.le_trans (hM n hn) (by
        have := Q.add_le_add_left (Q.le_of_lt Q.zero_lt_one) M; rwa [Q.add_zero] at this)
    · have hge : N ≤ n := by omega
      have hdiff := hN n N hge (Nat.le_refl N)
      have heq : f.seq n = (f.seq n - f.seq N) + f.seq N := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      have hab : Q.abs (f.seq n) ≤ Q.abs (f.seq n - f.seq N) + Q.abs (f.seq N) := by
        have := Q.abs_add_le (f.seq n - f.seq N) (f.seq N); rwa [← heq] at this
      have h1 : Q.abs (f.seq n) ≤ 1 + M :=
        Q.le_trans hab (Q.add_le_add (Q.le_of_lt hdiff) (hM N (Nat.le_refl N)))
      rwa [Q.add_comm] at h1

def ofQ (q : Q) : CauchySeq :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by
    rw [Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε⟩⟩

def add (f g : CauchySeq) : CauchySeq :=
  ⟨fun n => f.seq n + g.seq n, fun ε hε => by
    obtain ⟨N1, hN1⟩ := f.isCauchy (ε / 2) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := g.isCauchy (ε / 2) (Q.half_pos hε)
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left N1 N2) hm
    have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
    have hm2 := Nat.le_trans (Nat.le_max_right N1 N2) hm
    have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
    have hre : (f.seq m + g.seq m) - (f.seq n + g.seq n) =
        (f.seq m - f.seq n) + (g.seq m - g.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
      rw [Q.add_assoc, Q.add_assoc, Q.add_comm (g.seq m), Q.add_assoc (-f.seq n),
          Q.add_comm (-g.seq n) (g.seq m), ← Q.add_assoc (-f.seq n)]
    rw [hre]
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _)
      (by have := Q.add_lt_add (hN1 m n hm1 hn1) (hN2 m n hm2 hn2); rwa [Q.half_add_half] at this)⟩

def neg (f : CauchySeq) : CauchySeq :=
  ⟨fun n => -(f.seq n), fun ε hε => by
    obtain ⟨N, hN⟩ := f.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hre : (-f.seq m) - (-f.seq n) = -(f.seq m - f.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [hre, Q.abs_neg]
    exact hN m n hm hn⟩

def mul (f g : CauchySeq) : CauchySeq :=
  ⟨fun n => f.seq n * g.seq n, fun ε hε => by
    obtain ⟨Bf, hBfpos, hBf⟩ := bounded f
    obtain ⟨Bg, hBgpos, hBg⟩ := bounded g
    have hε1 : 0 < (ε / 2) * Q.inv Bg := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBgpos)
    have hε2 : 0 < (ε / 2) * Q.inv Bf := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBfpos)
    obtain ⟨N1, hN1⟩ := f.isCauchy _ hε1
    obtain ⟨N2, hN2⟩ := g.isCauchy _ hε2
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left N1 N2) hm
    have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
    have hm2 := Nat.le_trans (Nat.le_max_right N1 N2) hm
    have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
    have hre : f.seq m * g.seq m - f.seq n * g.seq n =
        (f.seq m - f.seq n) * g.seq m + f.seq n * (g.seq m - g.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(f.seq n * g.seq m)), Q.neg_add_cancel, Q.zero_add]
    rw [hre]
    have hBgne : Bg ≠ 0 := fun h => by
      rw [h] at hBgpos; exact (Q.lt_iff_le_not_le 0 0).mp hBgpos |>.2 (Q.le_refl 0)
    have hBfne : Bf ≠ 0 := fun h => by
      rw [h] at hBfpos; exact (Q.lt_iff_le_not_le 0 0).mp hBfpos |>.2 (Q.le_refl 0)
    have t1 : Q.abs ((f.seq m - f.seq n) * g.seq m) < ε / 2 := by
      rw [Q.abs_mul]
      calc Q.abs (f.seq m - f.seq n) * Q.abs (g.seq m)
          ≤ Q.abs (f.seq m - f.seq n) * Bg := Q.mul_le_mul_of_nonneg_left (hBg m) (Q.abs_nonneg _)
        _ < ((ε / 2) * Q.inv Bg) * Bg := by
            rw [Q.mul_comm _ Bg, Q.mul_comm _ Bg]
            exact Q.mul_lt_mul_of_pos_left (hN1 m n hm1 hn1) hBgpos
        _ = ε / 2 := by rw [Q.mul_assoc, Q.mul_comm (Q.inv Bg) Bg, Q.mul_inv_cancel Bg hBgne, Q.mul_one]
    have t2 : Q.abs (f.seq n * (g.seq m - g.seq n)) < ε / 2 := by
      rw [Q.abs_mul]
      calc Q.abs (f.seq n) * Q.abs (g.seq m - g.seq n)
          ≤ Bf * Q.abs (g.seq m - g.seq n) := Q.mul_le_mul_of_nonneg_right (hBf n) (Q.abs_nonneg _)
        _ < Bf * ((ε / 2) * Q.inv Bf) := Q.mul_lt_mul_of_pos_left (hN2 m n hm2 hn2) hBfpos
        _ = ε / 2 := by rw [Q.mul_comm Bf, Q.mul_assoc, Q.mul_comm (Q.inv Bf) Bf, Q.mul_inv_cancel Bf hBfne, Q.mul_one]
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _)
      (by have := Q.add_lt_add t1 t2; rwa [Q.half_add_half] at this)⟩

noncomputable def abs (f : CauchySeq) : CauchySeq :=
  ⟨fun n => Q.abs (f.seq n), fun ε hε => by
    obtain ⟨N, hN⟩ := f.isCauchy ε hε
    exact ⟨N, fun m n hm hn => Q.lt_of_le_of_lt (Q.abs_sub_abs_le _ _) (hN m n hm hn)⟩⟩

theorem add_resp {f₁ f₂ g₁ g₂ : CauchySeq} (hf : eqv f₁ f₂) (hg : eqv g₁ g₂) :
    eqv (add f₁ g₁) (add f₂ g₂) := fun ε hε => by
  obtain ⟨N1, hN1⟩ := hf (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hg (ε / 2) (Q.half_pos hε)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
  have hre : (f₁.seq n + g₁.seq n) - (f₂.seq n + g₂.seq n) =
      (f₁.seq n - f₂.seq n) + (g₁.seq n - g₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [Q.add_assoc, Q.add_assoc, Q.add_comm (g₁.seq n), Q.add_assoc (-f₂.seq n),
        Q.add_comm (-g₂.seq n) (g₁.seq n), ← Q.add_assoc (-f₂.seq n)]
  show Q.abs ((f₁.seq n + g₁.seq n) - (f₂.seq n + g₂.seq n)) < ε
  rw [hre]
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _)
    (by have := Q.add_lt_add (hN1 n hn1) (hN2 n hn2); rwa [Q.half_add_half] at this)

theorem neg_resp {f₁ f₂ : CauchySeq} (hf : eqv f₁ f₂) : eqv (neg f₁) (neg f₂) := fun ε hε => by
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn => ?_⟩
  show Q.abs ((-f₁.seq n) - (-f₂.seq n)) < ε
  have hre : (-f₁.seq n) - (-f₂.seq n) = -(f₁.seq n - f₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  rw [hre, Q.abs_neg]
  exact hN n hn

theorem mul_resp {f₁ f₂ g₁ g₂ : CauchySeq} (hf : eqv f₁ f₂) (hg : eqv g₁ g₂) :
    eqv (mul f₁ g₁) (mul f₂ g₂) := fun ε hε => by
  obtain ⟨Bg, hBgpos, hBg⟩ := bounded g₁
  obtain ⟨Bf, hBfpos, hBf⟩ := bounded f₂
  have hBgne : Bg ≠ 0 := fun h => by
    rw [h] at hBgpos; exact (Q.lt_iff_le_not_le 0 0).mp hBgpos |>.2 (Q.le_refl 0)
  have hBfne : Bf ≠ 0 := fun h => by
    rw [h] at hBfpos; exact (Q.lt_iff_le_not_le 0 0).mp hBfpos |>.2 (Q.le_refl 0)
  obtain ⟨N1, hN1⟩ := hf ((ε / 2) * Q.inv Bg) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBgpos))
  obtain ⟨N2, hN2⟩ := hg ((ε / 2) * Q.inv Bf) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBfpos))
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
  show Q.abs (f₁.seq n * g₁.seq n - f₂.seq n * g₂.seq n) < ε
  have hre : f₁.seq n * g₁.seq n - f₂.seq n * g₂.seq n =
      (f₁.seq n - f₂.seq n) * g₁.seq n + f₂.seq n * (g₁.seq n - g₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(f₂.seq n * g₁.seq n)), Q.neg_add_cancel, Q.zero_add]
  rw [hre]
  have t1 : Q.abs ((f₁.seq n - f₂.seq n) * g₁.seq n) < ε / 2 := by
    rw [Q.abs_mul]
    calc Q.abs (f₁.seq n - f₂.seq n) * Q.abs (g₁.seq n)
        ≤ Q.abs (f₁.seq n - f₂.seq n) * Bg := Q.mul_le_mul_of_nonneg_left (hBg n) (Q.abs_nonneg _)
      _ < ((ε / 2) * Q.inv Bg) * Bg := by
          rw [Q.mul_comm _ Bg, Q.mul_comm _ Bg]
          exact Q.mul_lt_mul_of_pos_left (hN1 n hn1) hBgpos
      _ = ε / 2 := by rw [Q.mul_assoc, Q.mul_comm (Q.inv Bg) Bg, Q.mul_inv_cancel Bg hBgne, Q.mul_one]
  have t2 : Q.abs (f₂.seq n * (g₁.seq n - g₂.seq n)) < ε / 2 := by
    rw [Q.abs_mul]
    calc Q.abs (f₂.seq n) * Q.abs (g₁.seq n - g₂.seq n)
        ≤ Bf * Q.abs (g₁.seq n - g₂.seq n) := Q.mul_le_mul_of_nonneg_right (hBf n) (Q.abs_nonneg _)
      _ < Bf * ((ε / 2) * Q.inv Bf) := Q.mul_lt_mul_of_pos_left (hN2 n hn2) hBfpos
      _ = ε / 2 := by rw [Q.mul_comm Bf, Q.mul_assoc, Q.mul_comm (Q.inv Bf) Bf, Q.mul_inv_cancel Bf hBfne, Q.mul_one]
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _)
    (by have := Q.add_lt_add t1 t2; rwa [Q.half_add_half] at this)

theorem abs_resp {f₁ f₂ : CauchySeq} (hf : eqv f₁ f₂) : eqv (abs f₁) (abs f₂) := fun ε hε => by
  obtain ⟨N, hN⟩ := hf ε hε
  exact ⟨N, fun n hn => Q.lt_of_le_of_lt (Q.abs_sub_abs_le _ _) (hN n hn)⟩

def Pos (f : CauchySeq) : Prop :=
  ∃ ε : Q, 0 < ε ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → ε ≤ f.seq n

def Nonneg (f : CauchySeq) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → -ε ≤ f.seq n

theorem pos_resp {f₁ f₂ : CauchySeq} (hf : eqv f₁ f₂) : Pos f₁ ↔ Pos f₂ := by
  suffices h : ∀ {a b : CauchySeq}, eqv a b → Pos a → Pos b from ⟨h hf, h (eqv_symm hf)⟩
  intro a b hab ⟨ε, hε, N1, hN1⟩
  obtain ⟨N2, hN2⟩ := hab (ε / 2) (Q.half_pos hε)
  refine ⟨ε / 2, Q.half_pos hε, Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
  have h1 : ε ≤ a.seq n := hN1 n hn1
  have h2 : a.seq n - b.seq n < ε / 2 := ((Q.abs_lt_iff).mp (hN2 n hn2)).2
  have h3 := Q.add_le_add_right h1 (-(ε / 2))
  have h4 : ε + -(ε / 2) = ε / 2 := by
    have := congrArg (fun t => t + -(ε / 2)) (Q.half_add_half ε)
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
    exact this.symm
  rw [h4] at h3
  have h5 := Q.add_lt_add_right h2 (b.seq n - ε / 2)
  have hL : a.seq n - b.seq n + (b.seq n - ε / 2) = a.seq n + -(ε / 2) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-b.seq n),
        Q.neg_add_cancel, Q.zero_add]
  have hR : ε / 2 + (b.seq n - ε / 2) = b.seq n := by
    rw [Q.sub_eq_add_neg, Q.add_comm (b.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  rw [hL, hR] at h5
  exact Q.le_of_lt (Q.lt_of_le_of_lt h3 h5)

theorem nonneg_resp {f₁ f₂ : CauchySeq} (hf : eqv f₁ f₂) : Nonneg f₁ ↔ Nonneg f₂ := by
  suffices h : ∀ {a b : CauchySeq}, eqv a b → Nonneg a → Nonneg b from ⟨h hf, h (eqv_symm hf)⟩
  intro a b hab ha ε hε
  obtain ⟨N1, hN1⟩ := ha (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hab (ε / 2) (Q.half_pos hε)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
  have h1 : -(ε / 2) ≤ a.seq n := hN1 n hn1
  have h2 : -(ε / 2) < b.seq n - a.seq n := by
    have := ((Q.abs_lt_iff).mp (by rw [Q.abs_sub_comm]; exact hN2 n hn2)).1
    exact this
  have h3 := Q.add_le_add h1 (Q.le_of_lt h2)
  have hL : -(ε / 2) + -(ε / 2) = -ε := by rw [← Q.neg_add, Q.half_add_half]
  have hR : a.seq n + (b.seq n - a.seq n) = b.seq n := by
    rw [Q.sub_eq_add_neg, Q.add_comm (b.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  rw [hL, hR] at h3
  exact h3

end CauchySeq

def Real : Type := Quotient CauchySeq.instSetoid

namespace Real

def ofQ (q : Q) : Real := Quotient.mk _ (CauchySeq.ofQ q)
def ofInt (n : Int) : Real := ofQ (Q.ofInt n)
def ofNat (n : Nat) : Real := ofQ (Q.ofNat n)

instance : Zero Real := ⟨ofQ 0⟩
instance : One Real := ⟨ofQ 1⟩
instance : OfNat Real n := ⟨ofNat n⟩

def add : Real → Real → Real :=
  Quotient.lift₂ (fun f g => Quotient.mk _ (CauchySeq.add f g))
    (fun _ _ _ _ hf hg => Quotient.sound (CauchySeq.add_resp hf hg))

def neg : Real → Real :=
  Quotient.lift (fun f => Quotient.mk _ (CauchySeq.neg f))
    (fun _ _ hf => Quotient.sound (CauchySeq.neg_resp hf))

def sub (x y : Real) : Real := add x (neg y)

def mul : Real → Real → Real :=
  Quotient.lift₂ (fun f g => Quotient.mk _ (CauchySeq.mul f g))
    (fun _ _ _ _ hf hg => Quotient.sound (CauchySeq.mul_resp hf hg))

noncomputable def abs : Real → Real :=
  Quotient.lift (fun f => Quotient.mk _ (CauchySeq.abs f))
    (fun _ _ hf => Quotient.sound (CauchySeq.abs_resp hf))

def Pos : Real → Prop :=
  Quotient.lift CauchySeq.Pos (fun _ _ hf => propext (CauchySeq.pos_resp hf))

def Nonneg : Real → Prop :=
  Quotient.lift CauchySeq.Nonneg (fun _ _ hf => propext (CauchySeq.nonneg_resp hf))

def lt (x y : Real) : Prop := Pos (sub y x)
def le (x y : Real) : Prop := Nonneg (sub y x)

instance : Add Real := ⟨add⟩
instance : Neg Real := ⟨neg⟩
instance : Sub Real := ⟨sub⟩
instance : Mul Real := ⟨mul⟩
instance : LE Real := ⟨le⟩
instance : LT Real := ⟨lt⟩

theorem add_comm (x y : Real) : x + y = y + x := by
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((f.seq n + g.seq n) - (g.seq n + f.seq n)) < ε
  rw [Q.add_comm (g.seq n), Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem add_assoc (x y z : Real) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  induction z using Quotient.ind with | _ h =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show Q.abs (((f.seq n + g.seq n) + h.seq n) - (f.seq n + (g.seq n + h.seq n))) < ε
  rw [Q.add_assoc, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem zero_add (x : Real) : 0 + x = x := by
  induction x using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((0 + f.seq n) - f.seq n) < ε
  rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem add_zero (x : Real) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : Real) : x + (-x) = 0 := by
  induction x using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((f.seq n + (-f.seq n)) - 0) < ε
  rw [Q.add_neg_cancel, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero, Q.abs_zero]; exact hε

theorem neg_add_cancel (x : Real) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (x y : Real) : x * y = y * x := by
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show Q.abs (f.seq n * g.seq n - g.seq n * f.seq n) < ε
  rw [Q.mul_comm (g.seq n), Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem mul_assoc (x y z : Real) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  induction z using Quotient.ind with | _ h =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show Q.abs ((f.seq n * g.seq n) * h.seq n - f.seq n * (g.seq n * h.seq n)) < ε
  rw [Q.mul_assoc, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem one_mul (x : Real) : 1 * x = x := by
  induction x using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show Q.abs (1 * f.seq n - f.seq n) < ε
  rw [Q.one_mul, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem mul_one (x : Real) : x * 1 = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : Real) : 0 * x = 0 := by
  induction x using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show Q.abs (0 * f.seq n - 0) < ε
  rw [Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero, Q.abs_zero]; exact hε

theorem mul_zero (x : Real) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : Real) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  induction z using Quotient.ind with | _ h =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show Q.abs (f.seq n * (g.seq n + h.seq n) - (f.seq n * g.seq n + f.seq n * h.seq n)) < ε
  rw [Q.left_distrib, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem right_distrib (x y z : Real) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem sub_eq_add_neg (x y : Real) : x - y = x + (-y) := rfl

theorem neg_neg (x : Real) : -(-x) = x := by
  rw [← add_zero (-(-x)), ← neg_add_cancel x, ← add_assoc, add_comm (-(-x)), add_neg_cancel, zero_add]

theorem neg_zero : -(0 : Real) = 0 := by
  have := add_neg_cancel (0 : Real); rwa [zero_add] at this

theorem neg_add (x y : Real) : -(x + y) = (-x) + (-y) := by
  have h : (x + y) + ((-x) + (-y)) = 0 := by
    rw [add_assoc, ← add_assoc y (-x), add_comm y (-x), add_assoc (-x) y, add_neg_cancel,
        add_zero, add_neg_cancel]
  have := congrArg (fun t => (-(x + y)) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at this
  exact this.symm

theorem neg_mul (x y : Real) : (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by rw [← right_distrib, add_neg_cancel, zero_mul]
  have := congrArg (fun t => -(x * y) + t) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at this
  exact this

theorem mul_neg (x y : Real) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sub_self (x : Real) : x - x = 0 := add_neg_cancel x

theorem sub_zero (x : Real) : x - 0 = x := by rw [sub_eq_add_neg, neg_zero, add_zero]

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := by
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  show Q.abs ((p + q) - (p + q)) < ε
  rw [Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p := by
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  show Q.abs ((-p) - (-p)) < ε
  rw [Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := by
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  show Q.abs (p * q - p * q) < ε
  rw [Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem ofQ_lt {p q : Q} (h : p < q) : ofQ p < ofQ q := by
  change CauchySeq.Pos (CauchySeq.add (CauchySeq.ofQ q) (CauchySeq.neg (CauchySeq.ofQ p)))
  refine ⟨q - p, ?_, 0, fun _ _ => Q.le_refl _⟩
  have := Q.add_lt_add_right h (-p); rwa [Q.add_neg_cancel] at this

theorem ofQ_le {p q : Q} (h : p ≤ q) : ofQ p ≤ ofQ q := by
  change CauchySeq.Nonneg (CauchySeq.add (CauchySeq.ofQ q) (CauchySeq.neg (CauchySeq.ofQ p)))
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  show -ε ≤ q + (-p)
  have h0 : 0 ≤ q + (-p) := by
    have := Q.add_le_add_right h (-p); rwa [Q.add_neg_cancel] at this
  have hneg : -ε ≤ 0 := by
    have := Q.neg_le_neg (Q.le_of_lt hε); rwa [Q.neg_zero] at this
  exact Q.le_trans hneg h0

theorem zero_lt_one : (0 : Real) < 1 := ofQ_lt Q.zero_lt_one

theorem nonneg_zero : Nonneg 0 := fun ε hε => ⟨0, fun _ _ => by
  have := Q.neg_le_neg (Q.le_of_lt hε); rwa [Q.neg_zero] at this⟩

theorem le_refl (x : Real) : x ≤ x := by
  show Nonneg (x - x); rw [sub_self]; exact nonneg_zero

theorem nonneg_add {x y : Real} (hx : Nonneg x) (hy : Nonneg y) : Nonneg (x + y) := by
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  intro ε hε
  obtain ⟨N1, hN1⟩ := hx (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hy (ε / 2) (Q.half_pos hε)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
  have h := Q.add_le_add (hN1 n hn1) (hN2 n hn2)
  have hL : -(ε / 2) + -(ε / 2) = -ε := by rw [← Q.neg_add, Q.half_add_half]
  rw [hL] at h; exact h

theorem le_trans {x y z : Real} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  have h : Nonneg ((z - y) + (y - x)) := nonneg_add hyz hxy
  have heq : (z - y) + (y - x) = z - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y),
        neg_add_cancel, zero_add]
  rw [heq] at h; exact h

theorem nonneg_antisymm {x : Real} (h1 : Nonneg x) (h2 : Nonneg (-x)) : x = 0 := by
  induction x using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q.half_pos hε)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
  show Q.abs (f.seq n - 0) < ε
  rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  have hlo : -(ε / 2) ≤ f.seq n := hN1 n hn1
  have hhi : f.seq n ≤ ε / 2 := by
    have h2' : -(ε / 2) ≤ -f.seq n := hN2 n hn2
    have := Q.neg_le_neg h2'
    rwa [Q.neg_neg, Q.neg_neg] at this
  have hhalf_lt : ε / 2 < ε := by
    have := Q.add_lt_add_left (Q.half_pos hε) (ε / 2)
    rwa [Q.add_zero, Q.half_add_half] at this
  rw [Q.abs_lt_iff]
  exact ⟨Q.lt_of_lt_of_le (Q.neg_lt_neg hhalf_lt) hlo, Q.lt_of_le_of_lt hhi hhalf_lt⟩

theorem le_antisymm {x y : Real} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  have hneg : -(y - x) = x - y := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  have h0 : y - x = 0 := nonneg_antisymm hxy (by rw [hneg]; exact hyx)
  have := congrArg (fun t => t + x) h0
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
  exact this.symm

theorem pos_or_nonneg_neg (x : Real) : Pos x ∨ Nonneg (-x) := by
  induction x using Quotient.ind with | _ f =>
  by_cases h : CauchySeq.Pos f
  · exact Or.inl h
  · right
    intro ε hε
    obtain ⟨N, hN⟩ := f.isCauchy (ε / 2) (Q.half_pos hε)
    -- If for all n ≥ N, f.seq n > ε, that would contradict ¬Pos f
    have hex : ∃ m : Nat, N ≤ m ∧ f.seq m < ε / 2 := by
      exact Classical.byContradiction fun hno => h ⟨ε / 2, Q.half_pos hε, N, fun n hn => by
        exact Classical.byContradiction fun hlt =>
          hno ⟨n, hn, (Q.not_le_iff_lt _ _).mp hlt⟩⟩
    obtain ⟨m, hmN, hm⟩ := hex
    refine ⟨N, fun n hn => ?_⟩
    show -ε ≤ -f.seq n
    have hdiff : f.seq n - f.seq m < ε / 2 := ((Q.abs_lt_iff).mp (hN n m hn hmN)).2
    have hsum : f.seq n < ε := by
      have h1 := Q.add_lt_add hdiff hm
      have hL : (f.seq n - f.seq m) + f.seq m = f.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      rw [hL, Q.half_add_half] at h1; exact h1
    exact Q.le_of_lt (Q.neg_lt_neg hsum)

theorem not_pos_and_nonneg_neg {x : Real} (h1 : Pos x) (h2 : Nonneg (-x)) : False := by
  induction x using Quotient.ind with | _ f =>
  obtain ⟨ε, hε, N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q.half_pos hε)
  let n := Nat.max N1 N2
  have ha : ε ≤ f.seq n := hN1 n (Nat.le_max_left N1 N2)
  have hb : -(ε / 2) ≤ -f.seq n := hN2 n (Nat.le_max_right N1 N2)
  have hc : f.seq n ≤ ε / 2 := by have := Q.neg_le_neg hb; rwa [Q.neg_neg, Q.neg_neg] at this
  have hle : ε ≤ ε / 2 := Q.le_trans ha hc
  have hlt : ε / 2 < ε := by
    have := Q.add_lt_add_left (Q.half_pos hε) (ε / 2); rwa [Q.add_zero, Q.half_add_half] at this
  exact (Q.lt_iff_le_not_le _ _).mp hlt |>.2 hle

theorem nonneg_of_pos {x : Real} (h : Pos x) : Nonneg x := by
  induction x using Quotient.ind with | _ f =>
  obtain ⟨δ, hδ, N, hN⟩ := h
  intro ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 : -ε ≤ 0 := by have := Q.neg_le_neg (Q.le_of_lt hε); rwa [Q.neg_zero] at this
  exact Q.le_trans h1 (Q.le_trans (Q.le_of_lt hδ) (hN n hn))

theorem le_of_lt {x y : Real} (h : x < y) : x ≤ y := nonneg_of_pos h

theorem not_le_iff_lt (x y : Real) : ¬(x ≤ y) ↔ y < x := by
  have hneg : -(x - y) = y - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  constructor
  · intro h
    rcases pos_or_nonneg_neg (x - y) with hp | hn
    · exact hp
    · rw [hneg] at hn; exact absurd hn h
  · intro hlt hle
    have hle' : Nonneg (-(x - y)) := by rw [hneg]; exact hle
    exact not_pos_and_nonneg_neg hlt hle'

theorem not_lt_iff_le (x y : Real) : ¬(x < y) ↔ y ≤ x := by
  constructor
  · intro h; exact Classical.byContradiction fun hnl => h ((not_le_iff_lt y x).mp hnl)
  · intro hle hlt; exact (not_le_iff_lt y x).mpr hlt hle

theorem le_total (x y : Real) : x ≤ y ∨ y ≤ x := by
  by_cases h : x ≤ y
  · exact Or.inl h
  · exact Or.inr (le_of_lt ((not_le_iff_lt x y).mp h))

theorem lt_iff_le_not_le (x y : Real) : x < y ↔ x ≤ y ∧ ¬(y ≤ x) :=
  ⟨fun h => ⟨le_of_lt h, fun hle => (not_lt_iff_le x y).mpr hle h⟩,
   fun ⟨_, h⟩ => (not_le_iff_lt y x).mp h⟩

theorem lt_of_le_of_lt {x y z : Real} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [lt_iff_le_not_le] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun hc => h2.2 (le_trans hc h1)⟩

theorem lt_of_lt_of_le {x y z : Real} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [lt_iff_le_not_le] at h1 ⊢
  exact ⟨le_trans h1.1 h2, fun hc => h1.2 (le_trans h2 hc)⟩

theorem lt_trans {x y z : Real} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_le_of_lt (le_of_lt h1) h2

theorem lt_irrefl (x : Real) : ¬(x < x) := fun h =>
  ((lt_iff_le_not_le x x).mp h).2 (le_refl x)

theorem ne_of_lt {x y : Real} (h : x < y) : x ≠ y := fun heq => by
  rw [heq] at h; exact lt_irrefl y h

theorem add_le_add_left {x y : Real} (h : x ≤ y) (z : Real) : z + x ≤ z + y := by
  show Nonneg ((z + y) - (z + x))
  have heq : (z + y) - (z + x) = y - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc, ← add_assoc y (-z),
        add_comm y (-z), ← add_assoc, ← add_assoc, add_neg_cancel, zero_add]
  rw [heq]; exact h

theorem add_le_add_right {x y : Real} (h : x ≤ y) (z : Real) : x + z ≤ y + z := by
  rw [add_comm x z, add_comm y z]; exact add_le_add_left h z

theorem add_lt_add_left {x y : Real} (h : x < y) (z : Real) : z + x < z + y := by
  show Pos ((z + y) - (z + x))
  have heq : (z + y) - (z + x) = y - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc, ← add_assoc y (-z),
        add_comm y (-z), ← add_assoc, ← add_assoc, add_neg_cancel, zero_add]
  rw [heq]; exact h

theorem add_lt_add_right {x y : Real} (h : x < y) (z : Real) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]; exact add_lt_add_left h z

theorem add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add {a b c d : Real} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_le_neg {x y : Real} (h : x ≤ y) : -y ≤ -x := by
  show Nonneg ((-x) - (-y))
  have heq : (-x) - (-y) = y - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]
  rw [heq]; exact h

theorem neg_lt_neg {x y : Real} (h : x < y) : -y < -x := by
  show Pos ((-x) - (-y))
  have heq : (-x) - (-y) = y - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]
  rw [heq]; exact h

theorem mul_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  have hx' : Pos x := by rwa [← sub_zero x]
  have hy' : Pos y := by rwa [← sub_zero y]
  suffices Pos (x * y) by rwa [← sub_zero (x * y)] at this
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  obtain ⟨ε1, hε1, N1, hN1⟩ := hx'
  obtain ⟨ε2, hε2, N2, hN2⟩ := hy'
  refine ⟨ε1 * ε2, Q.mul_pos hε1 hε2, Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have h1p : 0 ≤ f.seq n := Q.le_trans (Q.le_of_lt hε1) h1
  exact Q.le_trans (Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt hε2))
                   (Q.mul_le_mul_of_nonneg_left h2 h1p)

theorem mul_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact le_refl 0
  · by_cases hy0 : y = 0
    · rw [hy0, mul_zero]; exact le_refl 0
    · have hx' : 0 < x := (lt_iff_le_not_le 0 x).mpr ⟨hx, fun h => hx0 (le_antisymm h hx)⟩
      have hy' : 0 < y := (lt_iff_le_not_le 0 y).mpr ⟨hy, fun h => hy0 (le_antisymm h hy)⟩
      exact le_of_lt (mul_pos hx' hy')

theorem mul_le_mul_of_nonneg_left {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by
    have := add_le_add_right h (-a); rwa [add_neg_cancel] at this
  have hmul := mul_nonneg hc hba
  have := add_le_add_right hmul (c * a)
  rw [zero_add, sub_eq_add_neg, left_distrib, mul_neg, add_assoc, neg_add_cancel, add_zero] at this
  exact this

theorem mul_le_mul_of_nonneg_right {a b c : Real} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : Real} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hba : 0 < b - a := by
    have := add_lt_add_right h (-a); rwa [add_neg_cancel] at this
  have hmul := mul_pos hc hba
  have := add_lt_add_right hmul (c * a)
  rw [zero_add, sub_eq_add_neg, left_distrib, mul_neg, add_assoc, neg_add_cancel, add_zero] at this
  exact this

theorem mul_lt_mul_of_pos_right {a b c : Real} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem inv_exists_of_pos {x : Real} (hx : 0 < x) : ∃ y : Real, 0 < y ∧ x * y = 1 := by
  have hx' : Pos x := by rwa [← sub_zero x]
  induction x using Quotient.ind with | _ f =>
  obtain ⟨δ, hδ, N0, hN0⟩ := hx'
  have hδne : δ ≠ 0 := fun h => by
    rw [h] at hδ; exact (Q.lt_iff_le_not_le 0 0).mp hδ |>.2 (Q.le_refl 0)
  have hfn_pos : ∀ n, N0 ≤ n → 0 < f.seq n := fun n hn => Q.lt_of_lt_of_le hδ (hN0 n hn)
  have hfn_ne : ∀ n, N0 ≤ n → f.seq n ≠ 0 := fun n hn h0 => by
    have := hfn_pos n hn; rw [h0] at this; exact (Q.lt_iff_le_not_le 0 0).mp this |>.2 (Q.le_refl 0)
  let gseq : Nat → Q := fun n => if n < N0 then 1 else Q.inv (f.seq n)
  have hgCauchy : IsCauchyQ gseq := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := f.isCauchy (ε * (δ * δ)) (Q.mul_pos hε (Q.mul_pos hδ hδ))
    refine ⟨Nat.max N0 N1, fun m n hm hn => ?_⟩
    have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left N0 N1) hm
    have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left N0 N1) hn
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right N0 N1) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right N0 N1) hn
    have hgm : gseq m = Q.inv (f.seq m) := by dsimp [gseq]; simp [Nat.not_lt.mpr hm0]
    have hgn : gseq n = Q.inv (f.seq n) := by dsimp [gseq]; simp [Nat.not_lt.mpr hn0]
    rw [hgm, hgn]
    have hdiff : Q.inv (f.seq m) - Q.inv (f.seq n) =
        (f.seq n - f.seq m) * (Q.inv (f.seq m) * Q.inv (f.seq n)) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
      have t1 : f.seq n * (Q.inv (f.seq m) * Q.inv (f.seq n)) = Q.inv (f.seq m) := by
        rw [Q.mul_comm (Q.inv (f.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel _ (hfn_ne n hn0), Q.one_mul]
      have t2 : f.seq m * (Q.inv (f.seq m) * Q.inv (f.seq n)) = Q.inv (f.seq n) := by
        rw [← Q.mul_assoc, Q.mul_inv_cancel _ (hfn_ne m hm0), Q.one_mul]
      rw [t1, t2]
    rw [hdiff, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
    have him : Q.abs (Q.inv (f.seq m)) ≤ Q.inv δ := by
      rw [Q.abs_of_nonneg (Q.le_of_lt (Q.inv_pos (hfn_pos m hm0)))]
      exact Q.inv_le_inv_of_pos hδ (hN0 m hm0)
    have hin : Q.abs (Q.inv (f.seq n)) ≤ Q.inv δ := by
      rw [Q.abs_of_nonneg (Q.le_of_lt (Q.inv_pos (hfn_pos n hn0)))]
      exact Q.inv_le_inv_of_pos hδ (hN0 n hn0)
    have himn : Q.abs (Q.inv (f.seq m)) * Q.abs (Q.inv (f.seq n)) ≤ Q.inv δ * Q.inv δ :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right him (Q.abs_nonneg _))
                 (Q.mul_le_mul_of_nonneg_left hin (Q.le_of_lt (Q.inv_pos hδ)))
    have hprod_pos : 0 < Q.inv δ * Q.inv δ := Q.mul_pos (Q.inv_pos hδ) (Q.inv_pos hδ)
    calc Q.abs (f.seq m - f.seq n) * (Q.abs (Q.inv (f.seq m)) * Q.abs (Q.inv (f.seq n)))
        ≤ Q.abs (f.seq m - f.seq n) * (Q.inv δ * Q.inv δ) :=
          Q.mul_le_mul_of_nonneg_left himn (Q.abs_nonneg _)
      _ < (ε * (δ * δ)) * (Q.inv δ * Q.inv δ) := by
          rw [Q.mul_comm _ (Q.inv δ * Q.inv δ), Q.mul_comm _ (Q.inv δ * Q.inv δ)]
          exact Q.mul_lt_mul_of_pos_left (hN1 m n hm1 hn1) hprod_pos
      _ = ε := by
          have h1 : (δ * δ) * (Q.inv δ * Q.inv δ) = 1 := by
            rw [Q.mul_assoc, ← Q.mul_assoc δ (Q.inv δ), Q.mul_inv_cancel δ hδne,
                Q.one_mul, Q.mul_inv_cancel δ hδne]
          rw [Q.mul_assoc, h1, Q.mul_one]
  let g : CauchySeq := ⟨gseq, hgCauchy⟩
  let gR : Real := Quotient.mk _ g
  refine ⟨gR, ?_, ?_⟩
  · -- 0 < gR
    obtain ⟨B, hBpos, hB⟩ := CauchySeq.bounded f
    have hpos : CauchySeq.Pos g := by
      refine ⟨Q.inv B, Q.inv_pos hBpos, N0, fun n hn => ?_⟩
      have hgn : gseq n = Q.inv (f.seq n) := by dsimp [gseq]; simp [Nat.not_lt.mpr hn]
      show Q.inv B ≤ gseq n
      rw [hgn]
      have hfnB : f.seq n ≤ B := Q.le_trans (Q.le_abs_self _) (hB n)
      exact Q.inv_le_inv_of_pos (hfn_pos n hn) hfnB
    show Pos (gR - 0)
    rw [sub_zero]; exact hpos
  · -- f * g = 1
    apply Quotient.sound; intro ε hε
    refine ⟨N0, fun n hn => ?_⟩
    have hgn : gseq n = Q.inv (f.seq n) := by dsimp [gseq]; simp [Nat.not_lt.mpr hn]
    show Q.abs (f.seq n * gseq n - 1) < ε
    rw [hgn, Q.mul_inv_cancel _ (hfn_ne n hn), Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]
    exact hε

noncomputable def inv (x : Real) : Real :=
  letI := Classical.propDecidable
  if h1 : 0 < x then Classical.choose (inv_exists_of_pos h1)
  else if h2 : x < 0 then -(Classical.choose (inv_exists_of_pos (by
    have := neg_lt_neg h2; rwa [neg_zero] at this)))
  else 0

theorem inv_pos {x : Real} (hx : 0 < x) : 0 < inv x := by
  unfold inv; simp only [hx, dite_true]
  exact (Classical.choose_spec (inv_exists_of_pos hx)).1

theorem mul_inv_cancel {x : Real} (hx : x ≠ 0) : x * inv x = 1 := by
  unfold inv
  by_cases h1 : 0 < x
  · simp only [h1, dite_true]
    exact (Classical.choose_spec (inv_exists_of_pos h1)).2
  · have h2 : x < 0 := by
      have hle : x ≤ 0 := (not_lt_iff_le 0 x).mp h1
      exact (lt_iff_le_not_le x 0).mpr ⟨hle, fun h0 => hx (le_antisymm hle h0)⟩
    simp only [h1, h2, dite_false, dite_true]
    have hnx : 0 < -x := by have := neg_lt_neg h2; rwa [neg_zero] at this
    have hspec := (Classical.choose_spec (inv_exists_of_pos hnx)).2
    rw [mul_neg, ← neg_mul]; exact hspec

noncomputable def div (x y : Real) : Real := x * inv y
noncomputable instance : Div Real := ⟨div⟩

theorem abs_of_nonneg {x : Real} (hx : 0 ≤ x) : abs x = x := by
  have hx' : Nonneg x := by rwa [← sub_zero x]
  induction x using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε
  obtain ⟨N, hN⟩ := hx' ((ε / 2) / 2) (Q.half_pos (Q.half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  show Q.abs (Q.abs (f.seq n) - f.seq n) < ε
  by_cases h0 : 0 ≤ f.seq n
  · rw [Q.abs_of_nonneg h0, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε
  · rw [Q.abs_of_neg h0]
    have hlo : -((ε / 2) / 2) ≤ f.seq n := hN n hn
    have hneg : f.seq n < 0 := (Q.not_le_iff_lt 0 _).mp h0
    have hpos : 0 < -f.seq n := by have := Q.neg_lt_neg hneg; rwa [Q.neg_zero] at this
    have hsum : (-f.seq n) - f.seq n = (-f.seq n) + (-f.seq n) := rfl
    rw [hsum, Q.abs_of_nonneg (Q.le_of_lt (by have := Q.add_lt_add hpos hpos; rwa [Q.add_zero] at this))]
    have hle : -f.seq n ≤ (ε / 2) / 2 := by have := Q.neg_le_neg hlo; rwa [Q.neg_neg] at this
    have h2 : (-f.seq n) + (-f.seq n) ≤ ε / 2 := by
      have := Q.add_le_add hle hle; rwa [Q.half_add_half] at this
    have hhalf_lt : ε / 2 < ε := by
      have := Q.add_lt_add_left (Q.half_pos hε) (ε / 2); rwa [Q.add_zero, Q.half_add_half] at this
    exact Q.lt_of_le_of_lt h2 hhalf_lt

theorem abs_neg (x : Real) : abs (-x) = abs x := by
  induction x using Quotient.ind with | _ f =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show Q.abs (Q.abs (-f.seq n) - Q.abs (f.seq n)) < ε
  rw [Q.abs_neg, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem abs_of_nonpos {x : Real} (hx : x ≤ 0) : abs x = -x := by
  have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
  rw [← abs_neg, abs_of_nonneg hnx]

theorem abs_nonneg (x : Real) : 0 ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact h
  · rw [abs_of_nonpos h]; have := neg_le_neg h; rwa [neg_zero] at this

theorem le_abs_self (x : Real) : x ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact le_refl x
  · rw [abs_of_nonpos h]; exact le_trans h (by have := neg_le_neg h; rwa [neg_zero] at this)

theorem neg_le_abs_self (x : Real) : -x ≤ abs x := by
  have := le_abs_self (-x); rwa [abs_neg] at this

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_eq_zero {x : Real} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : x ≤ 0 := by rw [← h]; exact le_abs_self x
    have h2 : -x ≤ 0 := by rw [← h]; exact neg_le_abs_self x
    have h3 : 0 ≤ x := by have := neg_le_neg h2; rwa [neg_neg, neg_zero] at this
    exact le_antisymm h1 h3
  · intro h; rw [h, abs_zero]

theorem abs_sub_comm (x y : Real) : abs (x - y) = abs (y - x) := by
  have h : x - y = -(y - x) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [h, abs_neg]

theorem abs_add_le (x y : Real) : abs (x + y) ≤ abs x + abs y := by
  rcases le_total 0 (x + y) with h | h
  · rw [abs_of_nonneg h]; exact add_le_add (le_abs_self x) (le_abs_self y)
  · rw [abs_of_nonpos h, neg_add]; exact add_le_add (neg_le_abs_self x) (neg_le_abs_self y)

theorem abs_mul (x y : Real) : abs (x * y) = abs x * abs y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    have hny : 0 ≤ -y := by have := neg_le_neg hy; rwa [neg_zero] at this
    have hxy : x * y ≤ 0 := by
      have := neg_le_neg (mul_nonneg hx hny); rwa [mul_neg, neg_neg, neg_zero] at this
    rw [abs_of_nonpos hxy, mul_neg]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy]
    have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have hxy : x * y ≤ 0 := by
      have := neg_le_neg (mul_nonneg hnx hy); rwa [neg_mul, neg_neg, neg_zero] at this
    rw [abs_of_nonpos hxy, neg_mul]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy]
    have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have hny : 0 ≤ -y := by have := neg_le_neg hy; rwa [neg_zero] at this
    have heq : (-x) * (-y) = x * y := by rw [neg_mul, mul_neg, neg_neg]
    have hxy : 0 ≤ x * y := by rw [← heq]; exact mul_nonneg hnx hny
    rw [abs_of_nonneg hxy, heq]

theorem abs_le_iff {x y : Real} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self x) h); rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact h2
    · rw [abs_of_nonpos hx]; have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_lt_iff {x y : Real} : abs x < y ↔ -y < x ∧ x < y := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_abs_self x) h⟩
    have := neg_lt_neg (lt_of_le_of_lt (neg_le_abs_self x) h); rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact h2
    · rw [abs_of_nonpos hx]; have := neg_lt_neg h1; rwa [neg_neg] at this

noncomputable def max (x y : Real) : Real :=
  letI := Classical.propDecidable
  if x ≤ y then y else x

noncomputable def min (x y : Real) : Real :=
  letI := Classical.propDecidable
  if x ≤ y then x else y

theorem le_max_left (x y : Real) : x ≤ max x y := by
  unfold max; by_cases h : x ≤ y <;> simp [h, le_refl]

theorem le_max_right (x y : Real) : y ≤ max x y := by
  unfold max; by_cases h : x ≤ y
  · simp [h, le_refl]
  · simp [h, le_of_lt ((not_le_iff_lt x y).mp h)]

theorem max_le {x y z : Real} (hx : x ≤ z) (hy : y ≤ z) : max x y ≤ z := by
  unfold max; by_cases h : x ≤ y <;> simp [h, hx, hy]

theorem min_le_left (x y : Real) : min x y ≤ x := by
  unfold min; by_cases h : x ≤ y
  · simp [h, le_refl]
  · simp [h, le_of_lt ((not_le_iff_lt x y).mp h)]

theorem min_le_right (x y : Real) : min x y ≤ y := by
  unfold min; by_cases h : x ≤ y
  · simp [h]
  · simp [h, le_refl]

theorem lt_min {x y z : Real} (hx : z < x) (hy : z < y) : z < min x y := by
  unfold min; by_cases h : x ≤ y <;> simp [h, hx, hy]

def pow (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => pow x n * x

theorem pow_nonneg {x : Real} (hx : 0 ≤ x) (n : Nat) : 0 ≤ pow x n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ n ih => exact mul_nonneg ih hx

theorem zero_lt_two : (0 : Real) < 2 := ofQ_lt Q.zero_lt_two

theorem half_pos {ε : Real} (hε : 0 < ε) : 0 < ε / 2 := mul_pos hε (inv_pos zero_lt_two)

theorem half_add_half (ε : Real) : ε / 2 + ε / 2 = ε := by
  change ε * inv 2 + ε * inv 2 = ε
  rw [← left_distrib]
  have h2ne : (2 : Real) ≠ 0 := (ne_of_lt zero_lt_two).symm
  have h2eq : (2 : Real) = 1 + 1 := by
    change ofQ 2 = ofQ 1 + ofQ 1
    rw [← ofQ_add]; congr 1
  have h11 : inv 2 + inv 2 = (2 : Real) * inv 2 := by rw [h2eq, right_distrib, one_mul]
  rw [h11, mul_inv_cancel h2ne, mul_one]

theorem ofNat_succ (n : Nat) : ofNat (n + 1) = ofNat n + 1 := by
  change ofQ (Q.ofNat (n + 1)) = ofQ (Q.ofNat n) + ofQ 1
  rw [← ofQ_add]; congr 1
  apply Quotient.sound; show QRep.eqv _ _; unfold QRep.eqv QRep.add; dsimp only; omega

theorem ofNat_pos (n : Nat) : (0 : Real) < ofNat (n + 1) := ofQ_lt (Q.ofNat_pos n)

theorem exists_nat_gt (x : Real) : ∃ n : Nat, x < ofNat n := by
  induction x using Quotient.ind with | _ f =>
  obtain ⟨B, _, hB⟩ := CauchySeq.bounded f
  obtain ⟨n, hn⟩ := Q.exists_nat_gt B
  refine ⟨n, ?_⟩
  change CauchySeq.Pos (CauchySeq.add (CauchySeq.ofQ (Q.ofNat n)) (CauchySeq.neg f))
  refine ⟨Q.ofNat n - B, ?_, 0, fun k _ => ?_⟩
  · have := Q.add_lt_add_right hn (-B); rwa [Q.add_neg_cancel] at this
  · show Q.ofNat n - B ≤ Q.ofNat n + (-f.seq k)
    have hfk : f.seq k ≤ B := Q.le_trans (Q.le_abs_self _) (hB k)
    exact Q.add_le_add_left (Q.neg_le_neg hfk) (Q.ofNat n)

theorem bernoulli {t : Real} (ht : 0 ≤ t) (n : Nat) : 1 + ofNat n * t ≤ pow (1 + t) n := by
  induction n with
  | zero =>
    have h0 : ofNat 0 = 0 := rfl
    rw [h0, zero_mul, add_zero]; exact le_refl 1
  | succ n ih =>
    change 1 + ofNat (n + 1) * t ≤ pow (1 + t) n * (1 + t)
    have h1t : 0 ≤ 1 + t := le_of_lt (lt_of_lt_of_le zero_lt_one (by
      have := add_le_add_left ht 1; rwa [add_zero] at this))
    have h1 := mul_le_mul_of_nonneg_right ih h1t
    have hmul : (1 + ofNat n * t) * (1 + t) =
        (1 + ofNat (n + 1) * t) + ofNat n * (t * t) := by
      rw [ofNat_succ, left_distrib, right_distrib, right_distrib, one_mul, mul_one,
          mul_assoc, right_distrib, one_mul]
      rw [add_assoc, add_assoc]
      congr 1
      rw [← add_assoc (ofNat n * t), add_comm (ofNat n * t) t, add_assoc]
    have hnn : 0 ≤ ofNat n * (t * t) :=
      mul_nonneg (ofQ_le (Q.ofNat_le_ofNat (Nat.zero_le n))) (mul_nonneg ht ht)
    have h2 : 1 + ofNat (n + 1) * t ≤ (1 + ofNat n * t) * (1 + t) := by
      rw [hmul]; have := add_le_add_left hnn (1 + ofNat (n + 1) * t); rwa [add_zero] at this
    exact le_trans h2 h1

theorem pow_lt_of_lt_one {r ε : Real} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ n : Nat, pow r n < ε := by
  by_cases h0 : r = 0
  · refine ⟨1, ?_⟩; change 1 * r < ε; rw [h0, mul_zero]; exact hε
  · have hrpos : 0 < r := (lt_iff_le_not_le 0 r).mpr ⟨hr0, fun h => h0 (le_antisymm h hr0)⟩
    have h1mr : 0 < 1 - r := by have := add_lt_add_right hr1 (-r); rwa [add_neg_cancel] at this
    let t : Real := (1 - r) * inv r
    have htpos : 0 < t := mul_pos h1mr (inv_pos hrpos)
    have h1t : 1 + t = inv r := by
      dsimp [t]
      rw [sub_eq_add_neg, right_distrib, one_mul, neg_mul, mul_inv_cancel h0,
          add_comm 1, add_assoc, neg_add_cancel, add_zero]
    obtain ⟨n, hn⟩ := exists_nat_gt (inv ε * inv t)
    refine ⟨n, ?_⟩
    have hpow_prod_all : ∀ k : Nat, pow r k * pow (inv r) k = 1 := by
      intro k; induction k with
      | zero => exact mul_one 1
      | succ k ih =>
        change (pow r k * r) * (pow (inv r) k * inv r) = 1
        rw [mul_assoc, ← mul_assoc r, mul_comm r (pow (inv r) k), mul_assoc (pow (inv r) k),
            mul_inv_cancel h0, mul_one, ih]
    have hpow_prod : pow r n * pow (inv r) n = 1 := hpow_prod_all n
    have hbern : 1 + ofNat n * t ≤ pow (inv r) n := by
      rw [← h1t]; exact bernoulli (le_of_lt htpos) n
    have hnt_gt : inv ε < ofNat n * t := by
      have := mul_lt_mul_of_pos_right hn htpos
      rwa [mul_assoc, mul_comm (inv t) t, mul_inv_cancel (ne_of_lt htpos).symm, mul_one] at this
    have hlt_pow : inv ε < pow (inv r) n := by
      have h1 : ofNat n * t < 1 + ofNat n * t := by
        have := add_lt_add_right zero_lt_one (ofNat n * t); rwa [zero_add] at this
      exact lt_of_lt_of_le (lt_trans hnt_gt h1) hbern
    have hpow_pos_all : ∀ k : Nat, 0 < pow r k := by
      intro k; induction k with
      | zero => exact zero_lt_one
      | succ k ih => exact mul_pos ih hrpos
    have hpow_pos : 0 < pow r n := hpow_pos_all n
    have hmul1 : pow r n * inv ε < pow r n * pow (inv r) n :=
      mul_lt_mul_of_pos_left hlt_pow hpow_pos
    rw [hpow_prod] at hmul1
    have hmul2 := mul_lt_mul_of_pos_right hmul1 hε
    rw [mul_assoc, mul_comm (inv ε) ε, mul_inv_cancel (ne_of_lt hε).symm, mul_one, one_mul] at hmul2
    exact hmul2

theorem exists_ofQ_lt {ε : Real} (hε : 0 < ε) : ∃ q : Q, 0 < q ∧ ofQ q < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (inv ε)
  refine ⟨Q.inv (Q.ofNat (n + 1)), Q.inv_pos (Q.ofNat_pos n), ?_⟩
  have h1 : inv ε < ofNat (n + 1) := lt_trans hn (by
    rw [ofNat_succ]; have := add_lt_add_left zero_lt_one (ofNat n); rwa [add_zero] at this)
  have hq : ofQ (Q.inv (Q.ofNat (n + 1))) * ofNat (n + 1) = 1 := by
    change ofQ (Q.inv (Q.ofNat (n + 1))) * ofQ (Q.ofNat (n + 1)) = ofQ 1
    rw [← ofQ_mul, Q.mul_comm, Q.mul_inv_cancel]
    intro hc; have hp := Q.ofNat_pos n; rw [hc] at hp
    exact (Q.lt_iff_le_not_le 0 0).mp hp |>.2 (Q.le_refl 0)
  have hpos_q : 0 < ofQ (Q.inv (Q.ofNat (n + 1))) := ofQ_lt (Q.inv_pos (Q.ofNat_pos n))
  have h2 := mul_lt_mul_of_pos_left h1 hpos_q
  rw [hq] at h2
  have h3 := mul_lt_mul_of_pos_right h2 hε
  rw [mul_assoc, mul_comm (inv ε) ε, mul_inv_cancel (ne_of_lt hε).symm, mul_one, one_mul] at h3
  exact h3

theorem exists_Q_near (x : Real) {δ : Q} (hδ : 0 < δ) :
    ∃ q : Q, abs (x - ofQ q) < ofQ δ := by
  induction x using Quotient.ind with | _ f =>
  obtain ⟨N, hN⟩ := f.isCauchy (δ / 2) (Q.half_pos hδ)
  refine ⟨f.seq N, ?_⟩
  rw [abs_lt_iff]
  have hhalf_pos : 0 < δ / 2 := Q.half_pos hδ
  have hδ_sub : δ - δ / 2 = δ / 2 := by
    rw [Q.sub_eq_add_neg]
    have := congrArg (fun t => t + -(δ / 2)) (Q.half_add_half δ)
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
    exact this.symm
  constructor
  · -- -(ofQ δ) < x - ofQ (f.seq N)
    show CauchySeq.Pos _
    refine ⟨δ / 2, hhalf_pos, N, fun n hn => ?_⟩
    have h1 := ((Q.abs_lt_iff).mp (hN n N hn (Nat.le_refl N))).1
    show δ / 2 ≤ (f.seq n + -f.seq N) + -(-δ)
    rw [Q.neg_neg]
    have h2 := Q.add_lt_add_right h1 δ
    have hL : -(δ / 2) + δ = δ / 2 := by
      rw [Q.add_comm]; exact hδ_sub
    rw [hL] at h2; exact Q.le_of_lt h2
  · -- x - ofQ (f.seq N) < ofQ δ
    show CauchySeq.Pos _
    refine ⟨δ / 2, hhalf_pos, N, fun n hn => ?_⟩
    have h1 := ((Q.abs_lt_iff).mp (hN n N hn (Nat.le_refl N))).2
    show δ / 2 ≤ δ + -(f.seq n + -f.seq N)
    have h2 := Q.add_lt_add_left (Q.neg_lt_neg h1) δ
    rw [← Q.sub_eq_add_neg, hδ_sub] at h2
    exact Q.le_of_lt h2

/-- Cauchy completeness of `Real`: every Cauchy sequence in `Real` converges. -/
theorem cauchy_complete (u : Nat → Real)
    (hu : ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (u m - u n) < ε) :
    ∃ L : Real, ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (u n - L) < ε := by
  let q : Nat → Q := fun n =>
    Classical.choose (exists_Q_near (u n) (Q.inv_pos (Q.ofNat_pos n)))
  have hq : ∀ n : Nat, abs (u n - ofQ (q n)) < ofQ (Q.inv (Q.ofNat (n + 1))) := fun n =>
    Classical.choose_spec (exists_Q_near (u n) (Q.inv_pos (Q.ofNat_pos n)))
  have hqCauchy : IsCauchyQ q := by
    intro ε hε
    have hε3 : 0 < (ε / 2) / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨N1, hN1⟩ := hu (ofQ (ε / 2)) (ofQ_lt (Q.half_pos hε))
    obtain ⟨N2, hN2⟩ := Q.exists_inv_nat_lt hε3
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left N1 N2) hm
    have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
    have hm2 := Nat.le_trans (Nat.le_max_right N1 N2) hm
    have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
    have hinv_m : Q.inv (Q.ofNat (m + 1)) < (ε / 2) / 2 :=
      Q.lt_of_le_of_lt (Q.inv_le_inv_of_pos (Q.ofNat_pos N2)
        (Q.ofNat_le_ofNat (Nat.succ_le_succ hm2))) hN2
    have hinv_n : Q.inv (Q.ofNat (n + 1)) < (ε / 2) / 2 :=
      Q.lt_of_le_of_lt (Q.inv_le_inv_of_pos (Q.ofNat_pos N2)
        (Q.ofNat_le_ofNat (Nat.succ_le_succ hn2))) hN2
    have hdiff : ofQ (q m) - ofQ (q n) =
        ((ofQ (q m) - u m) + (u m - u n)) + (u n - ofQ (q n)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          add_assoc (ofQ (q m)), ← add_assoc (-u m), neg_add_cancel, zero_add,
          add_assoc (ofQ (q m)), ← add_assoc (-u n), neg_add_cancel, zero_add]
    have hreal : abs (ofQ (q m) - ofQ (q n)) < ofQ ε := by
      rw [hdiff]
      have h1 : abs (ofQ (q m) - u m) < ofQ ((ε / 2) / 2) := by
        rw [abs_sub_comm]; exact lt_trans (hq m) (ofQ_lt hinv_m)
      have h2 : abs (u m - u n) < ofQ (ε / 2) := hN1 m n hm1 hn1
      have h3 : abs (u n - ofQ (q n)) < ofQ ((ε / 2) / 2) := lt_trans (hq n) (ofQ_lt hinv_n)
      have htri : abs (((ofQ (q m) - u m) + (u m - u n)) + (u n - ofQ (q n))) ≤
          (abs (ofQ (q m) - u m) + abs (u m - u n)) + abs (u n - ofQ (q n)) :=
        le_trans (abs_add_le _ _) (add_le_add_right (abs_add_le _ _) _)
      have hsum : (ofQ ((ε / 2) / 2) + ofQ (ε / 2)) + ofQ ((ε / 2) / 2) = ofQ ε := by
        rw [← ofQ_add, ← ofQ_add, Q.add_assoc, Q.add_comm (ε / 2), ← Q.add_assoc,
            Q.half_add_half, Q.half_add_half]
      exact lt_of_le_of_lt htri (by rw [← hsum]; exact add_lt_add (add_lt_add h1 h2) h3)
    -- Convert Real inequality back to Q inequality
    exact Classical.byContradiction fun hge => by
      have hle : ε ≤ Q.abs (q m - q n) := (Q.not_lt_iff_le _ _).mp hge
      have hof : ofQ (Q.abs (q m - q n)) = abs (ofQ (q m) - ofQ (q n)) := by
        have hsub : ofQ (q m - q n) = ofQ (q m) - ofQ (q n) := by
          rw [Q.sub_eq_add_neg, ofQ_add, ofQ_neg]; rfl
        rw [← hsub]
        by_cases h0 : 0 ≤ q m - q n
        · rw [Q.abs_of_nonneg h0, abs_of_nonneg (ofQ_le h0)]
        · have hneg : q m - q n ≤ 0 := Q.le_of_lt ((Q.not_le_iff_lt _ _).mp h0)
          rw [Q.abs_of_neg h0, abs_of_nonpos (ofQ_le hneg), ofQ_neg]
      have hle' : ofQ ε ≤ abs (ofQ (q m) - ofQ (q n)) := by rw [← hof]; exact ofQ_le hle
      exact (lt_iff_le_not_le _ _).mp hreal |>.2 hle'
  let L : Real := Quotient.mk _ ⟨q, hqCauchy⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδlt⟩ := exists_ofQ_lt hε
  obtain ⟨N1, hN1⟩ := hqCauchy (δ / 2) (Q.half_pos hδ)
  obtain ⟨N2, hN2⟩ := Q.exists_inv_nat_lt (Q.half_pos hδ)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
  have hinv_n : Q.inv (Q.ofNat (n + 1)) < δ / 2 :=
    Q.lt_of_le_of_lt (Q.inv_le_inv_of_pos (Q.ofNat_pos N2)
      (Q.ofNat_le_ofNat (Nat.succ_le_succ hn2))) hN2
  have h1 : abs (u n - ofQ (q n)) < ofQ (δ / 2) := lt_trans (hq n) (ofQ_lt hinv_n)
  -- |ofQ (q n) - L| ≤ ofQ (δ / 2)
  have h2 : abs (ofQ (q n) - L) ≤ ofQ (δ / 2) := by
    rw [abs_le_iff]
    constructor
    · -- -ofQ (δ / 2) ≤ ofQ (q n) - L
      show CauchySeq.Nonneg _
      intro η hη
      refine ⟨N1, fun m hm => ?_⟩
      show -η ≤ (q n + -q m) + -(-(δ / 2))
      rw [Q.neg_neg]
      have hnm := ((Q.abs_lt_iff).mp (hN1 n m hn1 hm)).1
      have h0 : 0 ≤ (q n - q m) + δ / 2 := by
        have := Q.add_lt_add_right hnm (δ / 2); rw [Q.neg_add_cancel] at this; exact Q.le_of_lt this
      have hηn : -η ≤ 0 := by have := Q.neg_le_neg (Q.le_of_lt hη); rwa [Q.neg_zero] at this
      exact Q.le_trans hηn h0
    · -- ofQ (q n) - L ≤ ofQ (δ / 2)
      show CauchySeq.Nonneg _
      intro η hη
      refine ⟨N1, fun m hm => ?_⟩
      show -η ≤ δ / 2 + -(q n + -q m)
      have hnm := ((Q.abs_lt_iff).mp (hN1 n m hn1 hm)).2
      have h0 : 0 ≤ δ / 2 - (q n - q m) := by
        have := Q.add_lt_add_right hnm (-(q n - q m)); rw [Q.add_neg_cancel] at this; exact Q.le_of_lt this
      have hηn : -η ≤ 0 := by have := Q.neg_le_neg (Q.le_of_lt hη); rwa [Q.neg_zero] at this
      exact Q.le_trans hηn h0
  have hsplit : u n - L = (u n - ofQ (q n)) + (ofQ (q n) - L) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-ofQ (q n)),
        neg_add_cancel, zero_add]
  rw [hsplit]
  have hsum : abs (u n - ofQ (q n)) + abs (ofQ (q n) - L) < ofQ δ := by
    have : ofQ (δ / 2) + ofQ (δ / 2) = ofQ δ := by rw [← ofQ_add, Q.half_add_half]
    rw [← this]
    exact lt_of_lt_of_le (add_lt_add_right h1 _) (add_le_add_left h2 _)
  exact lt_trans (lt_of_le_of_lt (abs_add_le _ _) hsum) hδlt

end Real

/-! ## Part 3: Real Unital Banach Algebras, Cones, and Cone Metric Spaces -/

structure RealBanachAlgebra where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : Real → Carrier → Carrier
  norm : Carrier → Real
  -- Additive abelian group
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  -- Real vector space
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  -- Associative unital algebra (axioms (1)–(3) of Ahmed et al. p. 262)
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  smul_mul : ∀ a x y, smul a (mul x y) = mul (smul a x) y
  mul_smul_right : ∀ a x y, smul a (mul x y) = mul x (smul a y)
  -- Banach algebra norm (axiom (4) of Ahmed et al. p. 262)
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_eq_zero_iff : ∀ x, norm x = 0 ↔ x = zero
  norm_smul : ∀ a x, norm (smul a x) = Real.abs a * norm x
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y
  norm_mul_le : ∀ x y, norm (mul x y) ≤ norm x * norm y
  -- Completeness
  complete : ∀ u : Nat → Carrier,
    (∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      norm (add (u m) (neg (u n))) < ε) →
    ∃ L : Carrier, ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      norm (add (u n) (neg L)) < ε

namespace RealBanachAlgebra

def sub (A : RealBanachAlgebra) (x y : A.Carrier) : A.Carrier := A.add x (A.neg y)

def NormConverges (A : RealBanachAlgebra) (u : Nat → A.Carrier) (L : A.Carrier) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → A.norm (A.sub (u n) L) < ε

theorem add_zero (A : RealBanachAlgebra) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem neg_add_cancel (A : RealBanachAlgebra) (x : A.Carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg_cancel]

theorem neg_neg (A : RealBanachAlgebra) (x : A.Carrier) : A.neg (A.neg x) = x := by
  rw [← A.add_zero (A.neg (A.neg x)), ← A.neg_add_cancel x, ← A.add_assoc,
      A.add_comm (A.neg (A.neg x)), A.add_neg_cancel, A.zero_add]

theorem neg_zero (A : RealBanachAlgebra) : A.neg A.zero = A.zero := by
  have := A.add_neg_cancel A.zero; rwa [A.zero_add] at this

theorem neg_add (A : RealBanachAlgebra) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc y (A.neg x), A.add_comm y (A.neg x),
        A.add_assoc (A.neg x) y, A.add_neg_cancel, A.add_zero, A.add_neg_cancel]
  have := congrArg (fun t => A.add (A.neg (A.add x y)) t) h
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add, A.add_zero] at this
  exact this.symm

theorem zero_smul (A : RealBanachAlgebra) (x : A.Carrier) : A.smul 0 x = A.zero := by
  have h : A.add (A.smul 0 x) (A.smul 0 x) = A.smul 0 x := by
    rw [← A.add_smul, Real.zero_add]
  have := congrArg (fun t => A.add t (A.neg (A.smul 0 x))) h
  rw [A.add_assoc, A.add_neg_cancel, A.add_zero] at this
  exact this

theorem smul_zero (A : RealBanachAlgebra) (a : Real) : A.smul a A.zero = A.zero := by
  have h : A.add (A.smul a A.zero) (A.smul a A.zero) = A.smul a A.zero := by
    rw [← A.smul_add, A.zero_add]
  have := congrArg (fun t => A.add t (A.neg (A.smul a A.zero))) h
  rw [A.add_assoc, A.add_neg_cancel, A.add_zero] at this
  exact this

theorem neg_smul (A : RealBanachAlgebra) (a : Real) (x : A.Carrier) :
    A.smul (-a) x = A.neg (A.smul a x) := by
  have h : A.add (A.smul a x) (A.smul (-a) x) = A.zero := by
    rw [← A.add_smul, Real.add_neg_cancel, A.zero_smul]
  have := congrArg (fun t => A.add (A.neg (A.smul a x)) t) h
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add, A.add_zero] at this
  exact this

theorem smul_neg (A : RealBanachAlgebra) (a : Real) (x : A.Carrier) :
    A.smul a (A.neg x) = A.neg (A.smul a x) := by
  have h : A.add (A.smul a x) (A.smul a (A.neg x)) = A.zero := by
    rw [← A.smul_add, A.add_neg_cancel, A.smul_zero]
  have := congrArg (fun t => A.add (A.neg (A.smul a x)) t) h
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add, A.add_zero] at this
  exact this

theorem neg_one_smul (A : RealBanachAlgebra) (x : A.Carrier) :
    A.smul (-1) x = A.neg x := by
  rw [A.neg_smul, A.one_smul]

theorem zero_mul (A : RealBanachAlgebra) (x : A.Carrier) : A.mul A.zero x = A.zero := by
  have h : A.add (A.mul A.zero x) (A.mul A.zero x) = A.mul A.zero x := by
    rw [← A.right_distrib, A.zero_add]
  have := congrArg (fun t => A.add t (A.neg (A.mul A.zero x))) h
  rw [A.add_assoc, A.add_neg_cancel, A.add_zero] at this
  exact this

theorem neg_mul (A : RealBanachAlgebra) (x y : A.Carrier) :
    A.mul (A.neg x) y = A.neg (A.mul x y) := by
  rw [← A.neg_one_smul x, ← A.smul_mul, A.neg_one_smul]

theorem sub_self (A : RealBanachAlgebra) (x : A.Carrier) : A.sub x x = A.zero :=
  A.add_neg_cancel x

theorem sub_zero (A : RealBanachAlgebra) (x : A.Carrier) : A.sub x A.zero = x := by
  rw [sub, A.neg_zero, A.add_zero]

theorem norm_neg (A : RealBanachAlgebra) (x : A.Carrier) : A.norm (A.neg x) = A.norm x := by
  rw [← A.neg_one_smul, A.norm_smul, Real.abs_neg, Real.abs_of_nonneg (Real.le_of_lt Real.zero_lt_one),
      Real.one_mul]

theorem norm_zero (A : RealBanachAlgebra) : A.norm A.zero = 0 :=
  (A.norm_eq_zero_iff A.zero).mpr rfl

theorem norm_sub_comm (A : RealBanachAlgebra) (x y : A.Carrier) :
    A.norm (A.sub x y) = A.norm (A.sub y x) := by
  have h : A.sub x y = A.neg (A.sub y x) := by
    rw [sub, sub, A.neg_add, A.neg_neg, A.add_comm]
  rw [h, A.norm_neg]

end RealBanachAlgebra

/-- A Banach algebra cone `P ⊆ A` (exact definition from Ahmed et al., p. 262). -/
structure BanachAlgebraCone (A : RealBanachAlgebra) where
  mem : A.Carrier → Prop
  zero_mem : mem A.zero
  one_mem : mem A.one
  isClosed : ∀ (u : Nat → A.Carrier) (x : A.Carrier),
    (∀ n, mem (u n)) → A.NormConverges u x → mem x
  cone_comb : ∀ (a b : Real) (x y : A.Carrier),
    0 ≤ a → 0 ≤ b → mem x → mem y → mem (A.add (A.smul a x) (A.smul b y))
  mul_mem : ∀ x y : A.Carrier, mem x → mem y → mem (A.mul x y)
  pointed : ∀ x : A.Carrier, mem x → mem (A.neg x) → x = A.zero

namespace BanachAlgebraCone

variable {A : RealBanachAlgebra} (P : BanachAlgebraCone A)

def le (x y : A.Carrier) : Prop := P.mem (A.sub y x)
def lt (x y : A.Carrier) : Prop := P.le x y ∧ x ≠ y
def inInt (x : A.Carrier) : Prop :=
  ∃ ε : Real, 0 < ε ∧ ∀ y : A.Carrier, A.norm (A.sub y x) < ε → P.mem y
def ll (x y : A.Carrier) : Prop := P.inInt (A.sub y x)

def IsSolid : Prop := ∃ c : A.Carrier, P.inInt c
def IsNormal : Prop :=
  ∃ M : Real, 0 < M ∧ ∀ x y : A.Carrier, P.le A.zero x → P.le x y → A.norm x ≤ M * A.norm y

theorem add_mem {x y : A.Carrier} (hx : P.mem x) (hy : P.mem y) : P.mem (A.add x y) := by
  have h := P.cone_comb 1 1 x y (Real.le_of_lt Real.zero_lt_one) (Real.le_of_lt Real.zero_lt_one) hx hy
  rwa [A.one_smul, A.one_smul] at h

theorem smul_mem {a : Real} {x : A.Carrier} (ha : 0 ≤ a) (hx : P.mem x) : P.mem (A.smul a x) := by
  have h := P.cone_comb a 0 x A.zero ha (Real.le_refl 0) hx P.zero_mem
  rwa [A.zero_smul, A.add_zero] at h

theorem le_refl (x : A.Carrier) : P.le x x := by
  unfold le; rw [A.sub_self]; exact P.zero_mem

theorem le_trans {x y z : A.Carrier} (hxy : P.le x y) (hyz : P.le y z) : P.le x z := by
  unfold le at *
  have h := P.add_mem hyz hxy
  have heq : A.add (A.sub z y) (A.sub y x) = A.sub z x := by
    rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, RealBanachAlgebra.sub,
        A.add_assoc, ← A.add_assoc (A.neg y), A.neg_add_cancel, A.zero_add]
  rwa [heq] at h

theorem le_add_le {x₁ y₁ x₂ y₂ : A.Carrier} (h1 : P.le x₁ y₁) (h2 : P.le x₂ y₂) :
    P.le (A.add x₁ x₂) (A.add y₁ y₂) := by
  unfold le at *
  have h := P.add_mem h1 h2
  have heq : A.add (A.sub y₁ x₁) (A.sub y₂ x₂) = A.sub (A.add y₁ y₂) (A.add x₁ x₂) := by
    rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, RealBanachAlgebra.sub, A.neg_add]
    rw [A.add_assoc, A.add_assoc, A.add_comm (A.neg x₁), ← A.add_assoc y₂,
        A.add_comm y₂ (A.neg x₁), A.add_assoc (A.neg x₁), A.add_comm (A.neg x₁)]
  rwa [heq] at h

theorem smul_le_smul {a : Real} {x y : A.Carrier} (ha : 0 ≤ a) (h : P.le x y) :
    P.le (A.smul a x) (A.smul a y) := by
  unfold le at *
  have h1 := P.smul_mem ha h
  have heq : A.smul a (A.sub y x) = A.sub (A.smul a y) (A.smul a x) := by
    rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, A.smul_add, A.smul_neg]
  rwa [heq] at h1

theorem smul_le_smul_right {a b : Real} {x : A.Carrier} (hab : a ≤ b) (hx : P.mem x) :
    P.le (A.smul a x) (A.smul b x) := by
  unfold le
  have hba : 0 ≤ b - a := by
    have := Real.add_le_add_right hab (-a); rwa [Real.add_neg_cancel] at this
  have h1 := P.smul_mem hba hx
  have heq : A.smul (b - a) x = A.sub (A.smul b x) (A.smul a x) := by
    rw [Real.sub_eq_add_neg, A.add_smul, A.neg_smul]; rfl
  rwa [heq] at h1

theorem mul_le_mul_right {x y z : A.Carrier} (hxy : P.le x y) (hz : P.mem z) :
    P.le (A.mul x z) (A.mul y z) := by
  unfold le at *
  have h1 := P.mul_mem _ _ hxy hz
  have heq : A.mul (A.sub y x) z = A.sub (A.mul y z) (A.mul x z) := by
    rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, A.right_distrib, A.neg_mul]
  rwa [heq] at h1

theorem mem_of_le_zero_left {x : A.Carrier} (h : P.le A.zero x) : P.mem x := by
  unfold le at h; rwa [A.sub_zero] at h

theorem inInt_add_mem {a b : A.Carrier} (ha : P.inInt a) (hb : P.mem b) :
    P.inInt (A.add a b) := by
  obtain ⟨ε, hε, hball⟩ := ha
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hsub : A.sub (A.sub y b) a = A.sub y (A.add a b) := by
    rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, RealBanachAlgebra.sub,
        A.neg_add, A.add_assoc, A.add_comm (A.neg b) (A.neg a)]
  have hyb : P.mem (A.sub y b) := hball (A.sub y b) (by rw [hsub]; exact hy)
  have heq : A.add (A.sub y b) b = y := by
    rw [RealBanachAlgebra.sub, A.add_assoc, A.neg_add_cancel, A.add_zero]
  rw [← heq]; exact P.add_mem hyb hb

theorem inInt_mem {a : A.Carrier} (ha : P.inInt a) : P.mem a := by
  obtain ⟨ε, hε, hball⟩ := ha
  exact hball a (by rw [A.sub_self, A.norm_zero]; exact hε)

theorem inInt_add_inInt {a b : A.Carrier} (ha : P.inInt a) (hb : P.inInt b) :
    P.inInt (A.add a b) :=
  P.inInt_add_mem ha (P.inInt_mem hb)

theorem inInt_smul {α : Real} {a : A.Carrier} (hα : 0 < α) (ha : P.inInt a) :
    P.inInt (A.smul α a) := by
  obtain ⟨ε, hε, hball⟩ := ha
  refine ⟨α * ε, Real.mul_pos hα hε, fun y hy => ?_⟩
  have hαne : α ≠ 0 := (Real.ne_of_lt hα).symm
  have hinv_pos : 0 < Real.inv α := Real.inv_pos hα
  have hsub : A.sub (A.smul (Real.inv α) y) a = A.smul (Real.inv α) (A.sub y (A.smul α a)) := by
    rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, A.smul_add, A.smul_neg,
        ← A.mul_smul, Real.mul_comm (Real.inv α) α, Real.mul_inv_cancel hαne, A.one_smul]
  have hnorm : A.norm (A.sub (A.smul (Real.inv α) y) a) < ε := by
    rw [hsub, A.norm_smul, Real.abs_of_nonneg (Real.le_of_lt hinv_pos)]
    have h1 := Real.mul_lt_mul_of_pos_left hy hinv_pos
    rwa [← Real.mul_assoc, Real.mul_comm (Real.inv α) α, Real.mul_inv_cancel hαne, Real.one_mul] at h1
  have hmem := hball _ hnorm
  have hy_eq : A.smul α (A.smul (Real.inv α) y) = y := by
    rw [← A.mul_smul, Real.mul_inv_cancel hαne, A.one_smul]
  rw [← hy_eq]; exact P.smul_mem (Real.le_of_lt hα) hmem

theorem ll_of_le_of_ll {u v c : A.Carrier} (huv : P.le u v) (hvc : P.ll v c) : P.ll u c := by
  unfold ll at *
  have heq : A.sub c u = A.add (A.sub c v) (A.sub v u) := by
    rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, RealBanachAlgebra.sub,
        A.add_assoc, ← A.add_assoc (A.neg v), A.neg_add_cancel, A.zero_add]
  rw [heq]; exact P.inInt_add_mem hvc huv

theorem ll_of_norm_lt {v c : A.Carrier} {ε : Real} (hε : 0 < ε)
    (hball : ∀ y : A.Carrier, A.norm (A.sub y c) < ε → P.mem y)
    (hv : A.norm v < ε / 2) : P.ll v c := by
  refine ⟨ε / 2, Real.half_pos hε, fun y hy => hball y ?_⟩
  have hsplit : A.sub y c = A.add (A.sub y (A.sub c v)) (A.neg v) := by
    rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, RealBanachAlgebra.sub,
        A.neg_add, A.neg_neg, A.add_assoc y, A.add_assoc (A.neg c), A.add_neg_cancel, A.add_zero]
  rw [hsplit]
  have h1 := A.norm_add_le (A.sub y (A.sub c v)) (A.neg v)
  rw [A.norm_neg] at h1
  have h2 := Real.add_lt_add hy hv
  rw [Real.half_add_half] at h2
  exact Real.lt_of_le_of_lt h1 h2

/-- Lemma 1.8 (Radenović–Rhoades 2009 / Ahmed et al. p. 263), without normality. -/
theorem eq_zero_of_forall_ll (hsolid : P.IsSolid) {u : A.Carrier}
    (hu : P.mem u) (hll : ∀ c : A.Carrier, P.ll A.zero c → P.ll u c) : u = A.zero := by
  obtain ⟨c0, hc0⟩ := hsolid
  let seq : Nat → A.Carrier := fun n => A.sub (A.smul (Real.inv (Real.ofNat (n + 1))) c0) u
  have hmem : ∀ n : Nat, P.mem (seq n) := fun n => by
    have hpos : 0 < Real.inv (Real.ofNat (n + 1)) := Real.inv_pos (Real.ofNat_pos n)
    have hcin : P.inInt (A.smul (Real.inv (Real.ofNat (n + 1))) c0) := P.inInt_smul hpos hc0
    have hll0 : P.ll A.zero (A.smul (Real.inv (Real.ofNat (n + 1))) c0) := by
      unfold ll; rwa [A.sub_zero]
    exact P.inInt_mem (hll _ hll0)
  have hconv : A.NormConverges seq (A.neg u) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Real.exists_nat_gt (A.norm c0 * Real.inv ε)
    refine ⟨N, fun n hn => ?_⟩
    have hdiff : A.sub (seq n) (A.neg u) = A.smul (Real.inv (Real.ofNat (n + 1))) c0 := by
      dsimp [seq]
      rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, A.neg_neg, A.add_assoc,
          A.neg_add_cancel, A.add_zero]
    rw [hdiff, A.norm_smul]
    have hpos : 0 < Real.inv (Real.ofNat (n + 1)) := Real.inv_pos (Real.ofNat_pos n)
    rw [Real.abs_of_nonneg (Real.le_of_lt hpos)]
    have hn_lt : A.norm c0 * Real.inv ε < Real.ofNat (n + 1) := by
      have hle : Real.ofNat N ≤ Real.ofNat (n + 1) :=
        Real.ofQ_le (Q.ofNat_le_ofNat (Nat.le_trans hn (Nat.le_succ n)))
      exact Real.lt_of_lt_of_le hN hle
    have h1 := Real.mul_lt_mul_of_pos_right hn_lt hε
    rw [Real.mul_assoc, Real.mul_comm (Real.inv ε) ε,
        Real.mul_inv_cancel (Real.ne_of_lt hε).symm, Real.mul_one] at h1
    have h2 := Real.mul_lt_mul_of_pos_left h1 hpos
    rw [← Real.mul_assoc, Real.mul_comm (Real.inv (Real.ofNat (n + 1))) (Real.ofNat (n + 1)),
        Real.mul_inv_cancel (Real.ne_of_lt (Real.ofNat_pos n)).symm, Real.one_mul] at h2
    exact h2
  have hnegu : P.mem (A.neg u) := P.isClosed seq (A.neg u) hmem hconv
  exact P.pointed u hu hnegu

end BanachAlgebraCone

/-- A cone metric space over a Banach algebra `(A, P)` (Definition 1.5 of Ahmed et al., p. 263). -/
structure ConeMetricSpace (A : RealBanachAlgebra) (P : BanachAlgebraCone A) where
  X : Type
  nonempty : Nonempty X
  d : X → X → A.Carrier
  d_nonneg : ∀ x y : X, P.le A.zero (d x y)
  d_eq_zero : ∀ x y : X, d x y = A.zero ↔ x = y
  d_symm : ∀ x y : X, d x y = d y x
  d_tri : ∀ x y z : X, P.le (d x y) (A.add (d x z) (d z y))

namespace ConeMetricSpace

variable {A : RealBanachAlgebra} {P : BanachAlgebraCone A} (M : ConeMetricSpace A P)

/-- Definition 1.7 (1)–(3) of Ahmed et al., p. 263. -/
def ConeConverges (u : Nat → M.X) (x : M.X) : Prop :=
  ∀ c : A.Carrier, P.ll A.zero c → ∃ N : Nat, ∀ n : Nat, N ≤ n → P.ll (M.d (u n) x) c

def ConeCauchy (u : Nat → M.X) : Prop :=
  ∀ c : A.Carrier, P.ll A.zero c →
    ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → P.ll (M.d (u m) (u n)) c

def IsComplete : Prop :=
  ∀ u : Nat → M.X, M.ConeCauchy u → ∃ x : M.X, M.ConeConverges u x

theorem d_mem (x y : M.X) : P.mem (M.d x y) :=
  P.mem_of_le_zero_left (M.d_nonneg x y)

theorem d_self (x : M.X) : M.d x x = A.zero := (M.d_eq_zero x x).mpr rfl

end ConeMetricSpace

/-! ## Part 4: Concrete Counterexample Space `ℝ²` with Cone `[0, ∞)²` and `X = Bool` -/

structure R2 where
  fst : Real
  snd : Real

namespace R2

def zero : R2 := ⟨0, 0⟩
def one : R2 := ⟨1, 1⟩
def add (x y : R2) : R2 := ⟨x.fst + y.fst, x.snd + y.snd⟩
def neg (x : R2) : R2 := ⟨-x.fst, -x.snd⟩
def mul (x y : R2) : R2 := ⟨x.fst * y.fst, x.snd * y.snd⟩
def smul (a : Real) (x : R2) : R2 := ⟨a * x.fst, a * x.snd⟩
noncomputable def norm (x : R2) : Real := Real.max (Real.abs x.fst) (Real.abs x.snd)

theorem ext {x y : R2} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp only at h1 h2; rw [h1, h2]

noncomputable def alg : RealBanachAlgebra where
  Carrier := R2
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  smul := smul
  norm := norm
  add_comm x y := ext (Real.add_comm _ _) (Real.add_comm _ _)
  add_assoc x y z := ext (Real.add_assoc _ _ _) (Real.add_assoc _ _ _)
  zero_add x := ext (Real.zero_add _) (Real.zero_add _)
  add_neg_cancel x := ext (Real.add_neg_cancel _) (Real.add_neg_cancel _)
  one_smul x := ext (Real.one_mul _) (Real.one_mul _)
  mul_smul a b x := ext (Real.mul_assoc _ _ _) (Real.mul_assoc _ _ _)
  smul_add a x y := ext (Real.left_distrib _ _ _) (Real.left_distrib _ _ _)
  add_smul a b x := ext (Real.right_distrib _ _ _) (Real.right_distrib _ _ _)
  mul_assoc x y z := ext (Real.mul_assoc _ _ _) (Real.mul_assoc _ _ _)
  left_distrib x y z := ext (Real.left_distrib _ _ _) (Real.left_distrib _ _ _)
  right_distrib x y z := ext (Real.right_distrib _ _ _) (Real.right_distrib _ _ _)
  one_mul x := ext (Real.one_mul _) (Real.one_mul _)
  mul_one x := ext (Real.mul_one _) (Real.mul_one _)
  smul_mul a x y := ext (Real.mul_assoc _ _ _).symm (Real.mul_assoc _ _ _).symm
  mul_smul_right a x y := ext
    (by change a * (x.fst * y.fst) = x.fst * (a * y.fst); rw [← Real.mul_assoc, Real.mul_comm a x.fst, Real.mul_assoc])
    (by change a * (x.snd * y.snd) = x.snd * (a * y.snd); rw [← Real.mul_assoc, Real.mul_comm a x.snd, Real.mul_assoc])
  norm_nonneg x := Real.le_trans (Real.abs_nonneg x.fst) (Real.le_max_left _ _)
  norm_eq_zero_iff x := by
    constructor
    · intro h
      have h1 : Real.abs x.fst ≤ 0 := by rw [← h]; exact Real.le_max_left _ _
      have h2 : Real.abs x.snd ≤ 0 := by rw [← h]; exact Real.le_max_right _ _
      have e1 : x.fst = 0 := Real.abs_eq_zero.mp (Real.le_antisymm h1 (Real.abs_nonneg _))
      have e2 : x.snd = 0 := Real.abs_eq_zero.mp (Real.le_antisymm h2 (Real.abs_nonneg _))
      exact ext e1 e2
    · intro h; rw [h]; unfold norm zero
      rw [Real.abs_zero]; exact Real.le_antisymm (Real.max_le (Real.le_refl 0) (Real.le_refl 0)) (Real.le_max_left 0 0)
  norm_smul a x := by
    unfold norm smul
    rw [Real.abs_mul, Real.abs_mul]
    apply Real.le_antisymm
    · exact Real.max_le
        (Real.mul_le_mul_of_nonneg_left (Real.le_max_left _ _) (Real.abs_nonneg a))
        (Real.mul_le_mul_of_nonneg_left (Real.le_max_right _ _) (Real.abs_nonneg a))
    · rcases Real.le_total (Real.abs x.fst) (Real.abs x.snd) with h | h
      · have hm : Real.max (Real.abs x.fst) (Real.abs x.snd) = Real.abs x.snd :=
          Real.le_antisymm (Real.max_le h (Real.le_refl _)) (Real.le_max_right _ _)
        rw [hm]; exact Real.le_max_right _ _
      · have hm : Real.max (Real.abs x.fst) (Real.abs x.snd) = Real.abs x.fst :=
          Real.le_antisymm (Real.max_le (Real.le_refl _) h) (Real.le_max_left _ _)
        rw [hm]; exact Real.le_max_left _ _
  norm_add_le x y := by
    unfold norm add
    exact Real.max_le
      (Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add (Real.le_max_left _ _) (Real.le_max_left _ _)))
      (Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add (Real.le_max_right _ _) (Real.le_max_right _ _)))
  norm_mul_le x y := by
    unfold norm mul
    rw [Real.abs_mul, Real.abs_mul]
    have hnn_y : 0 ≤ Real.max (Real.abs y.fst) (Real.abs y.snd) :=
      Real.le_trans (Real.abs_nonneg _) (Real.le_max_left _ _)
    exact Real.max_le
      (Real.le_trans (Real.mul_le_mul_of_nonneg_left (Real.le_max_left _ _) (Real.abs_nonneg _))
                     (Real.mul_le_mul_of_nonneg_right (Real.le_max_left _ _) hnn_y))
      (Real.le_trans (Real.mul_le_mul_of_nonneg_left (Real.le_max_right _ _) (Real.abs_nonneg _))
                     (Real.mul_le_mul_of_nonneg_right (Real.le_max_right _ _) hnn_y))
  complete u hu := by
    have h1 : ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
        Real.abs ((u m).fst - (u n).fst) < ε := fun ε hε => by
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m n hm hn => Real.lt_of_le_of_lt (Real.le_max_left _ _) (hN m n hm hn)⟩
    have h2 : ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
        Real.abs ((u m).snd - (u n).snd) < ε := fun ε hε => by
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m n hm hn => Real.lt_of_le_of_lt (Real.le_max_right _ _) (hN m n hm hn)⟩
    obtain ⟨L1, hL1⟩ := Real.cauchy_complete (fun n => (u n).fst) h1
    obtain ⟨L2, hL2⟩ := Real.cauchy_complete (fun n => (u n).snd) h2
    refine ⟨⟨L1, L2⟩, fun ε hε => ?_⟩
    obtain ⟨N1, hN1⟩ := hL1 ε hε
    obtain ⟨N2, hN2⟩ := hL2 ε hε
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
    have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
    show Real.max (Real.abs ((u n).fst - L1)) (Real.abs ((u n).snd - L2)) < ε
    unfold Real.max
    by_cases hc : Real.abs ((u n).fst - L1) ≤ Real.abs ((u n).snd - L2)
    · simp only [hc, ite_true]; exact hN2 n hn2
    · simp only [hc, ite_false]; exact hN1 n hn1

noncomputable def cone : BanachAlgebraCone alg where
  mem x := 0 ≤ x.fst ∧ 0 ≤ x.snd
  zero_mem := ⟨Real.le_refl 0, Real.le_refl 0⟩
  one_mem := ⟨Real.le_of_lt Real.zero_lt_one, Real.le_of_lt Real.zero_lt_one⟩
  isClosed u x hmem hconv := by
    constructor
    · exact Classical.byContradiction fun hlt => by
        have hx : x.fst < 0 := (Real.not_le_iff_lt 0 x.fst).mp hlt
        have hε : 0 < -x.fst := by have := Real.neg_lt_neg hx; rwa [Real.neg_zero] at this
        obtain ⟨N, hN⟩ := hconv (-x.fst) hε
        have h1 : Real.abs ((u N).fst - x.fst) < -x.fst :=
          Real.lt_of_le_of_lt (Real.le_max_left _ _) (hN N (Nat.le_refl N))
        have h2 : (u N).fst - x.fst < -x.fst := ((Real.abs_lt_iff).mp h1).2
        have h3 := Real.add_lt_add_right h2 x.fst
        rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at h3
        exact (Real.lt_iff_le_not_le _ _).mp h3 |>.2 (hmem N).1
    · exact Classical.byContradiction fun hlt => by
        have hx : x.snd < 0 := (Real.not_le_iff_lt 0 x.snd).mp hlt
        have hε : 0 < -x.snd := by have := Real.neg_lt_neg hx; rwa [Real.neg_zero] at this
        obtain ⟨N, hN⟩ := hconv (-x.snd) hε
        have h1 : Real.abs ((u N).snd - x.snd) < -x.snd :=
          Real.lt_of_le_of_lt (Real.le_max_right _ _) (hN N (Nat.le_refl N))
        have h2 : (u N).snd - x.snd < -x.snd := ((Real.abs_lt_iff).mp h1).2
        have h3 := Real.add_lt_add_right h2 x.snd
        rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at h3
        exact (Real.lt_iff_le_not_le _ _).mp h3 |>.2 (hmem N).2
  cone_comb a b x y ha hb hx hy :=
    ⟨by have := Real.add_le_add (Real.mul_nonneg ha hx.1) (Real.mul_nonneg hb hy.1); rwa [Real.add_zero] at this,
     by have := Real.add_le_add (Real.mul_nonneg ha hx.2) (Real.mul_nonneg hb hy.2); rwa [Real.add_zero] at this⟩
  mul_mem x y hx hy := ⟨Real.mul_nonneg hx.1 hy.1, Real.mul_nonneg hx.2 hy.2⟩
  pointed x hx hnx := by
    have hnx1 : 0 ≤ -x.fst := hnx.1
    have hnx2 : 0 ≤ -x.snd := hnx.2
    have h1 : x.fst ≤ 0 := by have := Real.neg_le_neg hnx1; rwa [Real.neg_neg, Real.neg_zero] at this
    have h2 : x.snd ≤ 0 := by have := Real.neg_le_neg hnx2; rwa [Real.neg_neg, Real.neg_zero] at this
    exact ext (Real.le_antisymm h1 hx.1) (Real.le_antisymm h2 hx.2)

theorem cone_isSolid : cone.IsSolid := by
  refine ⟨one, 1, Real.zero_lt_one, fun y hy => ?_⟩
  have h1 : Real.abs (y.fst - 1) < 1 := Real.lt_of_le_of_lt (Real.le_max_left _ _) hy
  have h2 : Real.abs (y.snd - 1) < 1 := Real.lt_of_le_of_lt (Real.le_max_right _ _) hy
  have h1lo := ((Real.abs_lt_iff).mp h1).1
  have h2lo := ((Real.abs_lt_iff).mp h2).1
  have hy1 : 0 < y.fst := by
    have := Real.add_lt_add_right h1lo 1
    rwa [Real.neg_add_cancel, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
  have hy2 : 0 < y.snd := by
    have := Real.add_lt_add_right h2lo 1
    rwa [Real.neg_add_cancel, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
  exact ⟨Real.le_of_lt hy1, Real.le_of_lt hy2⟩

theorem cone_isNormal : cone.IsNormal := by
  refine ⟨1, Real.zero_lt_one, fun x y hx hxy => ?_⟩
  rw [Real.one_mul]
  have hx' : 0 ≤ x.fst ∧ 0 ≤ x.snd := by
    have h := cone.mem_of_le_zero_left hx; exact h
  have hxy1 : 0 ≤ y.fst - x.fst := hxy.1
  have hxy2 : 0 ≤ y.snd - x.snd := hxy.2
  have hy1 : x.fst ≤ y.fst := by
    have := Real.add_le_add_right hxy1 x.fst
    rwa [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
  have hy2 : x.snd ≤ y.snd := by
    have := Real.add_le_add_right hxy2 x.snd
    rwa [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
  have h1 : Real.abs x.fst ≤ Real.abs y.fst := by
    rw [Real.abs_of_nonneg hx'.1, Real.abs_of_nonneg (Real.le_trans hx'.1 hy1)]; exact hy1
  have h2 : Real.abs x.snd ≤ Real.abs y.snd := by
    rw [Real.abs_of_nonneg hx'.2, Real.abs_of_nonneg (Real.le_trans hx'.2 hy2)]; exact hy2
  exact Real.max_le (Real.le_trans h1 (Real.le_max_left _ _)) (Real.le_trans h2 (Real.le_max_right _ _))

/-- Two-point cone metric space `X = Bool` with `d(false, true) = (1, 0)`. -/
def twoPtDist (x y : Bool) : R2 :=
  if x == y then ⟨0, 0⟩ else ⟨1, 0⟩

noncomputable def twoPtSpace : ConeMetricSpace alg cone where
  X := Bool
  nonempty := ⟨false⟩
  d := twoPtDist
  d_nonneg x y := by
    unfold twoPtDist
    have h00 : (0 : Real) ≤ (0 : Real) - 0 := by rw [Real.sub_self]; exact Real.le_refl 0
    have h10 : (0 : Real) ≤ (1 : Real) - 0 := by rw [Real.sub_zero]; exact Real.le_of_lt Real.zero_lt_one
    cases x <;> cases y
    · exact ⟨h00, h00⟩
    · exact ⟨h10, h00⟩
    · exact ⟨h10, h00⟩
    · exact ⟨h00, h00⟩
  d_eq_zero x y := by
    unfold twoPtDist
    cases x <;> cases y
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · refine ⟨fun h => ?_, fun h => Bool.noConfusion h⟩
      have h1 : (1 : Real) = 0 := congrArg R2.fst h
      exact False.elim ((Real.ne_of_lt Real.zero_lt_one).symm h1)
    · refine ⟨fun h => ?_, fun h => Bool.noConfusion h⟩
      have h1 : (1 : Real) = 0 := congrArg R2.fst h
      exact False.elim ((Real.ne_of_lt Real.zero_lt_one).symm h1)
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
  d_symm x y := by cases x <;> cases y <;> rfl
  d_tri x y z := by
    unfold twoPtDist
    have h01 : (0 : Real) ≤ 1 := Real.le_of_lt Real.zero_lt_one
    have h00 : (0 : Real) ≤ (0 : Real) + 0 - 0 := by rw [Real.zero_add, Real.sub_self]; exact Real.le_refl 0
    have h10 : (0 : Real) ≤ (1 : Real) + 0 - 0 := by rw [Real.add_zero, Real.sub_zero]; exact h01
    have h01_0 : (0 : Real) ≤ (0 : Real) + 1 - 0 := by rw [Real.zero_add, Real.sub_zero]; exact h01
    have h10_1 : (0 : Real) ≤ (1 : Real) + 0 - 1 := by rw [Real.add_zero, Real.sub_self]; exact Real.le_refl 0
    have h01_1 : (0 : Real) ≤ (0 : Real) + 1 - 1 := by rw [Real.zero_add, Real.sub_self]; exact Real.le_refl 0
    have h20 : (0 : Real) ≤ ((1 : Real) + 1) - 0 := by
      rw [Real.sub_zero]; have := Real.add_le_add h01 h01; rwa [Real.add_zero] at this
    have h21 : (0 : Real) ≤ ((1 : Real) + 1) - 1 := by
      rw [Real.sub_eq_add_neg, Real.add_assoc, Real.add_neg_cancel, Real.add_zero]; exact h01
    cases x <;> cases y <;> cases z
    · exact ⟨h00, h00⟩
    · exact ⟨h20, h00⟩
    · exact ⟨h01_1, h00⟩
    · exact ⟨h10_1, h00⟩
    · exact ⟨h10_1, h00⟩
    · exact ⟨h01_1, h00⟩
    · exact ⟨h20, h00⟩
    · exact ⟨h00, h00⟩

theorem twoPtSpace_isComplete : twoPtSpace.IsComplete := by
  intro u hu
  -- Choose c = (1/2, 1/2) ∈ int(P)
  let half : Real := Real.inv 2
  have hhalf_pos : 0 < half := Real.inv_pos Real.zero_lt_two
  let c0 : alg.Carrier := (⟨half, half⟩ : R2)
  have hc_ll : cone.ll alg.zero c0 := by
    unfold BanachAlgebraCone.ll; rw [alg.sub_zero]
    refine ⟨half, hhalf_pos, fun y hy => ?_⟩
    have h1 : -half < y.fst - half := ((Real.abs_lt_iff).mp (Real.lt_of_le_of_lt (Real.le_max_left _ _) hy)).1
    have h2 : -half < y.snd - half := ((Real.abs_lt_iff).mp (Real.lt_of_le_of_lt (Real.le_max_right _ _) hy)).1
    have hy1 : 0 < y.fst := by
      have := Real.add_lt_add_right h1 half
      rwa [Real.neg_add_cancel, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
    have hy2 : 0 < y.snd := by
      have := Real.add_lt_add_right h2 half
      rwa [Real.neg_add_cancel, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
    exact ⟨Real.le_of_lt hy1, Real.le_of_lt hy2⟩
  obtain ⟨N, hN⟩ := hu c0 hc_ll
  -- For all n ≥ N, u n = u N
  have heq : ∀ n : Nat, N ≤ n → u n = u N := fun n hn => by
    have hll := hN n N hn (Nat.le_refl N)
    have hmem := cone.inInt_mem hll
    have hfst : 0 ≤ half - (twoPtDist (u n) (u N)).fst := hmem.1
    cases h1 : u n <;> cases h2 : u N
    · rfl
    · exfalso
      rw [h1, h2] at hfst
      change 0 ≤ half - 1 at hfst
      have hle : (1 : Real) ≤ half := by
        have := Real.add_le_add_right hfst 1
        rwa [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
      have hlt : half < 1 := by
        have h := Real.add_lt_add_left hhalf_pos half
        rw [Real.add_zero] at h
        have hsum : half + half = 1 := by
          have := Real.half_add_half 1
          change 1 * half + 1 * half = 1 at this
          rwa [Real.one_mul] at this
        rwa [hsum] at h
      exact (Real.lt_iff_le_not_le _ _).mp hlt |>.2 hle
    · exfalso
      rw [h1, h2] at hfst
      change 0 ≤ half - 1 at hfst
      have hle : (1 : Real) ≤ half := by
        have := Real.add_le_add_right hfst 1
        rwa [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at this
      have hlt : half < 1 := by
        have h := Real.add_lt_add_left hhalf_pos half
        rw [Real.add_zero] at h
        have hsum : half + half = 1 := by
          have := Real.half_add_half 1
          change 1 * half + 1 * half = 1 at this
          rwa [Real.one_mul] at this
        rwa [hsum] at h
      exact (Real.lt_iff_le_not_le _ _).mp hlt |>.2 hle
    · rfl
  refine ⟨u N, fun c hc => ⟨N, fun n hn => ?_⟩⟩
  rw [heq n hn, twoPtSpace.d_self]
  exact hc

end R2

/-! ## Part 5: Main Theorems — Complete Resolution of Questions 1.3 and 1.4 -/

/--
### Theorem 1 (Disproof of Question 1.3, `θ ≺ k ≺ e` branch)

In Sastry–Naidu–Bakeshie (2012) / Ahmed–Mitrović–Salunke (2017), Question 1.3 asks whether
replacing `0 < ‖k‖ < 1` by `θ ≺ k ≺ e` in Theorem 1.1 still guarantees a unique fixed point.
The answer is **NO**: there exists a real unital Banach algebra `A` (`ℝ²`), a solid normal
Banach algebra cone `P` (`[0, ∞)²`), a complete cone metric space `(X, d)` over `(A, P)`,
an element `k ∈ P` with `θ ≺ k ≺ e`, and a self-map `T : X → X` satisfying
`d(Tx, Ty) ⪯ k d(x, y)` for all `x, y ∈ X`, such that `T` has **no fixed point**.
-/
theorem question_1_3_prec_disproof :
    ∃ (A : RealBanachAlgebra) (P : BanachAlgebraCone A) (M : ConeMetricSpace A P)
      (k : A.Carrier) (T : M.X → M.X),
      P.IsSolid ∧ P.IsNormal ∧ M.IsComplete ∧
      P.mem k ∧ P.lt A.zero k ∧ P.lt k A.one ∧
      (∀ x y : M.X, P.le (M.d (T x) (T y)) (A.mul k (M.d x y))) ∧
      (∀ x : M.X, T x ≠ x) := by
  let k : R2 := ⟨1, 0⟩
  let T : Bool → Bool := fun b => !b
  refine ⟨R2.alg, R2.cone, R2.twoPtSpace, k, T,
    R2.cone_isSolid, R2.cone_isNormal, R2.twoPtSpace_isComplete, ?_, ?_, ?_, ?_, ?_⟩
  · -- k ∈ P
    exact ⟨Real.le_of_lt Real.zero_lt_one, Real.le_refl 0⟩
  · -- θ ≺ k
    refine ⟨?_, ?_⟩
    · exact ⟨by show 0 ≤ (1 : Real) - 0; rw [Real.sub_zero]; exact Real.le_of_lt Real.zero_lt_one,
             by show 0 ≤ (0 : Real) - 0; rw [Real.sub_self]; exact Real.le_refl 0⟩
    · intro heq
      have h1 : (0 : Real) = 1 := congrArg R2.fst heq
      exact Real.ne_of_lt Real.zero_lt_one h1
  · -- k ≺ e
    refine ⟨?_, ?_⟩
    · exact ⟨by show 0 ≤ (1 : Real) - 1; rw [Real.sub_self]; exact Real.le_refl 0,
             by show 0 ≤ (1 : Real) - 0; rw [Real.sub_zero]; exact Real.le_of_lt Real.zero_lt_one⟩
    · intro heq
      have h2 : (0 : Real) = 1 := congrArg R2.snd heq
      exact Real.ne_of_lt Real.zero_lt_one h2
  · -- ∀ x y, d(Tx, Ty) ⪯ k d(x, y)
    intro x y
    show R2.cone.le (R2.twoPtDist (!x) (!y)) (R2.mul k (R2.twoPtDist x y))
    cases x <;> cases y <;> unfold R2.twoPtDist R2.mul <;> dsimp [k]
    · rw [Real.one_mul, Real.zero_mul]; exact R2.cone.le_refl _
    · rw [Real.one_mul, Real.zero_mul]; exact R2.cone.le_refl _
    · rw [Real.one_mul, Real.zero_mul]; exact R2.cone.le_refl _
    · rw [Real.one_mul, Real.zero_mul]; exact R2.cone.le_refl _
  · -- ∀ x, T x ≠ x
    intro x; cases x <;> intro h <;> exact Bool.noConfusion h

/--
### Helper Lemma: Scalar Geometric Contraction in Any Complete Cone Metric Space (No Normality)

If `x_n` is a sequence in a complete cone metric space `(X, d)` over a solid cone `P`
satisfying `d(x_{n+1}, x_n) ⪯ r^n * u` for some real `0 ≤ r < 1` and `u ∈ P`,
then `x_n` is cone-Cauchy.
-/
private theorem coneCauchy_of_geom_bound
    {A : RealBanachAlgebra} {P : BanachAlgebraCone A} {M : ConeMetricSpace A P}
    (x : Nat → M.X) (r : Real) (u : A.Carrier)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : P.mem u)
    (hstep : ∀ n : Nat, P.le (M.d (x (n + 1)) (x n)) (A.smul (Real.pow r n) u)) :
    M.ConeCauchy x := by
  have h1mr : 0 < 1 - r := by
    have := Real.add_lt_add_right hr1 (-r); rwa [Real.add_neg_cancel] at this
  have h1mr_ne : 1 - r ≠ 0 := (Real.ne_of_lt h1mr).symm
  have hinv_pos : 0 < Real.inv (1 - r) := Real.inv_pos h1mr
  -- Induction on j for all n simultaneously:
  -- d(x (n + j), x n) ⪯ (r^n * (1 - r)⁻¹) • u
  have hsum : ∀ j n : Nat,
      P.le (M.d (x (n + j)) (x n)) (A.smul (Real.pow r n * Real.inv (1 - r)) u) := by
    intro j
    induction j with
    | zero =>
      intro n
      rw [Nat.add_zero, M.d_self]
      have hcoeff : 0 ≤ Real.pow r n * Real.inv (1 - r) :=
        Real.mul_nonneg (Real.pow_nonneg hr0 n) (Real.le_of_lt hinv_pos)
      show P.mem (A.sub _ A.zero); rw [A.sub_zero]
      exact P.smul_mem hcoeff hu
    | succ j ih =>
      intro n
      have hidx : n + (j + 1) = (n + 1) + j := by omega
      rw [hidx]
      have htri := M.d_tri (x ((n + 1) + j)) (x n) (x (n + 1))
      have h1 := ih (n + 1)
      have h2 := hstep n
      have hcomb := P.le_trans htri (P.le_add_le h1 h2)
      have hscalar : Real.pow r (n + 1) * Real.inv (1 - r) + Real.pow r n =
          Real.pow r n * Real.inv (1 - r) := by
        change (Real.pow r n * r) * Real.inv (1 - r) + Real.pow r n =
            Real.pow r n * Real.inv (1 - r)
        have h1eq : (1 : Real) = (1 - r) * Real.inv (1 - r) :=
          (Real.mul_inv_cancel h1mr_ne).symm
        calc (Real.pow r n * r) * Real.inv (1 - r) + Real.pow r n
            = Real.pow r n * (r * Real.inv (1 - r)) + Real.pow r n * 1 := by
                rw [Real.mul_assoc, Real.mul_one]
          _ = Real.pow r n * (r * Real.inv (1 - r) + (1 - r) * Real.inv (1 - r)) := by
                rw [← Real.left_distrib, ← h1eq]
          _ = Real.pow r n * ((r + (1 - r)) * Real.inv (1 - r)) := by
                rw [Real.right_distrib]
          _ = Real.pow r n * (1 * Real.inv (1 - r)) := by
                have hr1' : r + (1 - r) = 1 := by
                  rw [Real.sub_eq_add_neg, Real.add_comm 1 (-r), ← Real.add_assoc,
                      Real.add_neg_cancel, Real.zero_add]
                rw [hr1']
          _ = Real.pow r n * Real.inv (1 - r) := by rw [Real.one_mul]
      rw [← A.add_smul, hscalar] at hcomb
      exact hcomb
  -- Monotonicity of r^n
  have hpow_anti : ∀ {a b : Nat}, a ≤ b → Real.pow r b ≤ Real.pow r a := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction k with
    | zero => rw [Nat.add_zero]; exact Real.le_refl _
    | succ k ih =>
      rw [← Nat.add_assoc]
      change Real.pow r (a + k) * r ≤ Real.pow r a
      have h1 : Real.pow r (a + k) * r ≤ Real.pow r (a + k) * 1 :=
        Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hr1) (Real.pow_nonneg hr0 _)
      rw [Real.mul_one] at h1
      exact Real.le_trans h1 ih
  -- Now show ConeCauchy
  intro c hc
  unfold BanachAlgebraCone.ll at hc
  rw [A.sub_zero] at hc
  obtain ⟨ε, hε, hball⟩ := hc
  -- Choose N such that (r^N * (1 - r)⁻¹) * ‖u‖ < ε / 2
  have hden_pos : 0 < Real.inv (1 - r) * (A.norm u + 1) :=
    Real.mul_pos hinv_pos (Real.lt_of_le_of_lt (A.norm_nonneg u) (by
      have := Real.add_lt_add_left Real.zero_lt_one (A.norm u); rwa [Real.add_zero] at this))
  have htarget_pos : 0 < (ε / 2) * Real.inv (Real.inv (1 - r) * (A.norm u + 1)) :=
    Real.mul_pos (Real.half_pos hε) (Real.inv_pos hden_pos)
  obtain ⟨N, hN⟩ := Real.pow_lt_of_lt_one hr0 hr1 htarget_pos
  refine ⟨N, fun m n hm hn => ?_⟩
  -- Bound d(x m, x n) ⪯ (r^N * (1 - r)⁻¹) • u
  have hbound : P.le (M.d (x m) (x n)) (A.smul (Real.pow r N * Real.inv (1 - r)) u) := by
    rcases Nat.le_total m n with hmn | hnm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [M.d_symm]
      exact P.le_trans (hsum j m)
        (P.smul_le_smul_right (Real.mul_le_mul_of_nonneg_right (hpow_anti hm) (Real.le_of_lt hinv_pos)) hu)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact P.le_trans (hsum j n)
        (P.smul_le_smul_right (Real.mul_le_mul_of_nonneg_right (hpow_anti hn) (Real.le_of_lt hinv_pos)) hu)
  -- Norm of (r^N * (1 - r)⁻¹) • u is < ε / 2
  have hnorm_lt : A.norm (A.smul (Real.pow r N * Real.inv (1 - r)) u) < ε / 2 := by
    rw [A.norm_smul]
    have hcoeff_nn : 0 ≤ Real.pow r N * Real.inv (1 - r) :=
      Real.mul_nonneg (Real.pow_nonneg hr0 N) (Real.le_of_lt hinv_pos)
    rw [Real.abs_of_nonneg hcoeff_nn]
    have hu_le : A.norm u ≤ A.norm u + 1 := by
      have := Real.add_le_add_left (Real.le_of_lt Real.zero_lt_one) (A.norm u); rwa [Real.add_zero] at this
    have h1 : (Real.pow r N * Real.inv (1 - r)) * A.norm u ≤
        Real.pow r N * (Real.inv (1 - r) * (A.norm u + 1)) := by
      rw [Real.mul_assoc]
      exact Real.mul_le_mul_of_nonneg_left
        (Real.mul_le_mul_of_nonneg_left hu_le (Real.le_of_lt hinv_pos)) (Real.pow_nonneg hr0 N)
    have h2 : Real.pow r N * (Real.inv (1 - r) * (A.norm u + 1)) < ε / 2 := by
      let den := Real.inv (1 - r) * (A.norm u + 1)
      have hmul : Real.pow r N * den < ((ε / 2) * Real.inv den) * den :=
        Real.mul_lt_mul_of_pos_right hN hden_pos
      rwa [Real.mul_assoc, Real.mul_comm (Real.inv den) den,
           Real.mul_inv_cancel (Real.ne_of_lt hden_pos).symm, Real.mul_one] at hmul
    exact Real.lt_of_le_of_lt h1 h2
  exact P.ll_of_le_of_ll hbound (P.ll_of_norm_lt hε hball hnorm_lt)

/--
### Helper Lemma: Extracting a Scalar Upper Bound from `k ≪ α • e`

If `k ∈ P`, `θ ≺ k`, and `k ≪ α • e` (with `α > 0`), then there exists a real scalar
`λ` with `0 < λ < α` such that `k ⪯ λ • e`.
-/
private theorem exists_scalar_bound_of_ll
    {A : RealBanachAlgebra} {P : BanachAlgebraCone A}
    {k : A.Carrier} {α : Real} (hα : 0 < α)
    (hk_lt0 : P.lt A.zero k) (hk_ll : P.ll k (A.smul α A.one)) :
    ∃ lam : Real, 0 < lam ∧ lam < α ∧ P.le k (A.smul lam A.one) := by
  -- First, 0 < ‖e‖ because k ≠ 0 implies e ≠ 0
  have he_ne : A.one ≠ A.zero := by
    intro h0
    apply hk_lt0.2
    have : k = A.mul A.one k := (A.one_mul k).symm
    rw [h0, A.zero_mul] at this
    exact this.symm
  have he_pos : 0 < A.norm A.one := by
    have hnn := A.norm_nonneg A.one
    exact (Real.lt_iff_le_not_le _ _).mpr ⟨hnn, fun hle =>
      he_ne ((A.norm_eq_zero_iff A.one).mp (Real.le_antisymm hle hnn))⟩
  obtain ⟨ε, hε, hball⟩ := hk_ll
  -- Choose δ = min (α / 2) ((ε / 2) * ‖e‖⁻¹) > 0
  let δ : Real := Real.min (α / 2) ((ε / 2) * Real.inv (A.norm A.one))
  have hδ_pos : 0 < δ :=
    Real.lt_min (Real.half_pos hα) (Real.mul_pos (Real.half_pos hε) (Real.inv_pos he_pos))
  have hδ_le_half : δ ≤ α / 2 := Real.min_le_left _ _
  have hδ_le_eps : δ ≤ (ε / 2) * Real.inv (A.norm A.one) := Real.min_le_right _ _
  let lam : Real := α - δ
  have hlam_pos : 0 < lam := by
    have hhalf_lt : α / 2 < α := by
      have := Real.add_lt_add_left (Real.half_pos hα) (α / 2)
      rwa [Real.add_zero, Real.half_add_half] at this
    have hδ_lt : δ < α := Real.lt_of_le_of_lt hδ_le_half hhalf_lt
    have := Real.add_lt_add_right hδ_lt (-δ)
    rwa [Real.add_neg_cancel] at this
  have hlam_lt : lam < α := by
    have hneg : -δ < 0 := by have := Real.neg_lt_neg hδ_pos; rwa [Real.neg_zero] at this
    have := Real.add_lt_add_left hneg α
    rwa [Real.add_zero] at this
  refine ⟨lam, hlam_pos, hlam_lt, ?_⟩
  -- Show (lam • e) - k ∈ P using hball at center (α • e) - k
  show P.mem (A.sub (A.smul lam A.one) k)
  apply hball
  have hdiff : A.sub (A.sub (A.smul lam A.one) k) (A.sub (A.smul α A.one) k) =
      A.smul (-δ) A.one := by
    rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, RealBanachAlgebra.sub, A.neg_add, A.neg_neg]
    -- (lam • e + -k) + (-(α • e) + k) = lam • e + -(α • e)
    rw [A.add_assoc, ← A.add_assoc (A.neg k), A.add_comm (A.neg k) (A.neg (A.smul α A.one)),
        A.add_assoc (A.neg (A.smul α A.one)), A.neg_add_cancel, A.add_zero,
        ← A.neg_smul, ← A.add_smul]
    congr 1
    dsimp [lam]
    rw [Real.sub_eq_add_neg, Real.add_comm α (-δ), Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
  rw [hdiff, A.norm_smul, Real.abs_neg, Real.abs_of_nonneg (Real.le_of_lt hδ_pos)]
  have h1 : δ * A.norm A.one ≤ ε / 2 := by
    have := Real.mul_le_mul_of_nonneg_right hδ_le_eps (Real.le_of_lt he_pos)
    rwa [Real.mul_assoc, Real.mul_comm (Real.inv _),
         Real.mul_inv_cancel (Real.ne_of_lt he_pos).symm, Real.mul_one] at this
  have h2 : ε / 2 < ε := by
    have := Real.add_lt_add_left (Real.half_pos hε) (ε / 2)
    rwa [Real.add_zero, Real.half_add_half] at this
  exact Real.lt_of_le_of_lt h1 h2

/--
### Theorem 2 (Proof of Question 1.3, `θ ≺ k ≪ e` branch)

In Sastry–Naidu–Bakeshie (2012) / Ahmed–Mitrović–Salunke (2017), Question 1.3 asks whether
replacing `0 < ‖k‖ < 1` by `θ ≺ k ≪ e` in Theorem 1.1 still guarantees a unique fixed point.
The answer is **YES**, for every real unital Banach algebra `A`, every solid Banach algebra
cone `P ⊆ A` (without assuming normality of `P` or invertibility of `e - k`), and every
complete cone metric space `(X, d)` over `(A, P)`.
-/
theorem question_1_3_ll_proof
    (A : RealBanachAlgebra) (P : BanachAlgebraCone A) (M : ConeMetricSpace A P)
    (k : A.Carrier) (T : M.X → M.X)
    (hsolid : P.IsSolid) (hcomp : M.IsComplete)
    (_hk_mem : P.mem k) (hk_gt0 : P.lt A.zero k) (hk_ll : P.ll k A.one)
    (hcontr : ∀ x y : M.X, P.le (M.d (T x) (T y)) (A.mul k (M.d x y))) :
    ∃ x : M.X, T x = x ∧ ∀ y : M.X, T y = y → y = x := by
  have hk_ll' : P.ll k (A.smul 1 A.one) := by rwa [A.one_smul]
  obtain ⟨lam, hlam_pos, hlam_lt1, hkle⟩ :=
    exists_scalar_bound_of_ll Real.zero_lt_one hk_gt0 hk_ll'
  -- Scalar contraction: d(Tx, Ty) ⪯ lam • d(x, y)
  have hscal : ∀ x y : M.X, P.le (M.d (T x) (T y)) (A.smul lam (M.d x y)) := fun x y => by
    have h1 := P.mul_le_mul_right hkle (M.d_mem x y)
    rw [← A.smul_mul, A.one_mul] at h1
    exact P.le_trans (hcontr x y) h1
  -- Picard iteration from x0 ∈ X
  let x0 : M.X := Classical.choice M.nonempty
  let seq : Nat → M.X := Nat.rec x0 (fun _ acc => T acc)
  have hstep : ∀ n : Nat, P.le (M.d (seq (n + 1)) (seq n)) (A.smul (Real.pow lam n) (M.d (seq 1) (seq 0))) := by
    intro n
    induction n with
    | zero =>
      change P.le (M.d (seq 1) (seq 0)) (A.smul 1 (M.d (seq 1) (seq 0)))
      rw [A.one_smul]; exact P.le_refl _
    | succ n ih =>
      change P.le (M.d (T (seq (n + 1))) (T (seq n)))
          (A.smul (Real.pow lam n * lam) (M.d (seq 1) (seq 0)))
      have h1 := hscal (seq (n + 1)) (seq n)
      have h2 := P.smul_le_smul (Real.le_of_lt hlam_pos) ih
      rw [← A.mul_smul, Real.mul_comm lam] at h2
      exact P.le_trans h1 h2
  have hcauchy : M.ConeCauchy seq :=
    coneCauchy_of_geom_bound seq lam (M.d (seq 1) (seq 0))
      (Real.le_of_lt hlam_pos) hlam_lt1 (M.d_mem _ _) hstep
  obtain ⟨xstar, hconv⟩ := hcomp seq hcauchy
  -- Show T xstar = xstar via Lemma 1.8
  have hfix : T xstar = xstar := by
    have hd0 : M.d (T xstar) xstar = A.zero := by
      apply P.eq_zero_of_forall_ll hsolid (M.d_mem _ _)
      intro c hc
      unfold BanachAlgebraCone.ll at hc
      rw [A.sub_zero] at hc
      have hhalf_in : P.inInt (A.smul (Real.inv 2) c) :=
        P.inInt_smul (Real.inv_pos Real.zero_lt_two) hc
      have hhalf_ll : P.ll A.zero (A.smul (Real.inv 2) c) := by
        unfold BanachAlgebraCone.ll; rwa [A.sub_zero]
      obtain ⟨N, hN⟩ := hconv (A.smul (Real.inv 2) c) hhalf_ll
      have hN0 := hN N (Nat.le_refl N)
      have hN1 := hN (N + 1) (Nat.le_succ N)
      have htri := M.d_tri (T xstar) xstar (seq (N + 1))
      have h1 : P.le (M.d (T xstar) (seq (N + 1))) (A.smul lam (M.d xstar (seq N))) :=
        hscal xstar (seq N)
      have h2 : P.le (A.smul lam (M.d xstar (seq N))) (M.d (seq N) xstar) := by
        rw [M.d_symm xstar (seq N)]
        have := P.smul_le_smul_right (Real.le_of_lt hlam_lt1) (M.d_mem (seq N) xstar)
        rwa [A.one_smul] at this
      have hle_sum : P.le (M.d (T xstar) xstar) (A.add (M.d (seq N) xstar) (M.d (seq (N + 1)) xstar)) :=
        P.le_trans htri (P.le_add_le (P.le_trans h1 h2) (P.le_refl _))
      have hll_sum : P.ll (A.add (M.d (seq N) xstar) (M.d (seq (N + 1)) xstar)) c := by
        unfold BanachAlgebraCone.ll
        let c2 := A.smul (Real.inv 2) c
        let u1 := M.d (seq N) xstar
        let u2 := M.d (seq (N + 1)) xstar
        have hc2 : A.add c2 c2 = c := by
          dsimp [c2]; rw [← A.add_smul]
          have h12 : Real.inv 2 + Real.inv 2 = 1 := by
            have := Real.half_add_half 1
            change 1 * Real.inv 2 + 1 * Real.inv 2 = 1 at this
            rwa [Real.one_mul] at this
          rw [h12, A.one_smul]
        have hsplit : A.sub c (A.add u1 u2) = A.add (A.sub c2 u1) (A.sub c2 u2) := by
          rw [← hc2, RealBanachAlgebra.sub, RealBanachAlgebra.sub, RealBanachAlgebra.sub, A.neg_add]
          rw [A.add_assoc, A.add_assoc, ← A.add_assoc c2 (A.neg u1), A.add_comm c2 (A.neg u1),
              A.add_assoc (A.neg u1)]
        rw [hsplit]
        exact P.inInt_add_inInt hN0 hN1
      exact P.ll_of_le_of_ll hle_sum hll_sum
    exact (M.d_eq_zero _ _).mp hd0
  -- Uniqueness
  refine ⟨xstar, hfix, fun y hy => ?_⟩
  have hle : P.le (M.d y xstar) (A.smul lam (M.d y xstar)) := by
    have h := hscal y xstar; rwa [hy, hfix] at h
  have h1ml : 0 < 1 - lam := by
    have := Real.add_lt_add_right hlam_lt1 (-lam); rwa [Real.add_neg_cancel] at this
  have hneg_mem : P.mem (A.neg (M.d y xstar)) := by
    have hmem : P.mem (A.smul (-(1 - lam)) (M.d y xstar)) := by
      have heq : A.sub (A.smul lam (M.d y xstar)) (M.d y xstar) =
          A.smul (-(1 - lam)) (M.d y xstar) := by
        rw [RealBanachAlgebra.sub, ← A.neg_one_smul (M.d y xstar), ← A.add_smul]
        congr 1
        rw [Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
      rwa [← heq]
    have hsc := P.smul_mem (Real.le_of_lt (Real.inv_pos h1ml)) hmem
    rw [← A.mul_smul, Real.mul_neg, Real.mul_comm (Real.inv (1 - lam)),
        Real.mul_inv_cancel (Real.ne_of_lt h1ml).symm, A.neg_one_smul] at hsc
    exact hsc
  exact (M.d_eq_zero y xstar).mp (P.pointed _ (M.d_mem y xstar) hneg_mem)

/--
### Theorem 3 (Disproof of Question 1.4, `θ ≺ k ≺ (1/2)e` branch, AND Refutation of Theorem 2.5 of Ahmed–Mitrović–Salunke 2017)

There exists a real unital Banach algebra `A` (`ℝ²`), a solid normal Banach algebra cone `P`
(`[0, ∞)²`), a complete cone metric space `(X, d)` over `(A, P)`, an element `k = (1/2, 1/4) ∈ P`
such that:
- `k` is invertible with `k⁻¹ = (2, 4) ∈ P`,
- `e - k = (1/2, 3/4)` is invertible with `(e - k)⁻¹ = (2, 4/3) ∈ P`,
- `θ ≺ k ≺ (1/2)e`,
and a self-map `T : X → X` satisfying the Kannan condition
`d(Tx, Ty) ⪯ k (d(Tx, x) + d(Ty, y))` for all `x, y ∈ X`,
such that `T` has **no fixed point**.

This simultaneously gives a negative answer to Question 1.4 (`θ ≺ k ≺ (1/2)e`) and
refutes Theorem 2.5 of Ahmed–Mitrović–Salunke (2017, p. 265).
-/
theorem question_1_4_prec_and_theorem_2_5_disproof :
    ∃ (A : RealBanachAlgebra) (P : BanachAlgebraCone A) (M : ConeMetricSpace A P)
      (k kinv emkinv : A.Carrier) (T : M.X → M.X),
      P.IsSolid ∧ P.IsNormal ∧ M.IsComplete ∧
      P.mem k ∧
      P.mem kinv ∧ A.mul k kinv = A.one ∧ A.mul kinv k = A.one ∧
      P.mem emkinv ∧ A.mul (A.sub A.one k) emkinv = A.one ∧ A.mul emkinv (A.sub A.one k) = A.one ∧
      P.lt A.zero k ∧ P.lt k (A.smul (Real.inv 2) A.one) ∧
      (∀ x y : M.X, P.le (M.d (T x) (T y)) (A.mul k (A.add (M.d (T x) x) (M.d (T y) y)))) ∧
      (∀ x : M.X, T x ≠ x) := by
  let half : Real := Real.inv 2
  let quarter : Real := Real.inv 4
  let threeQuarters : Real := 1 - quarter
  let fourThirds : Real := Real.inv threeQuarters
  have h2pos : (0 : Real) < 2 := Real.zero_lt_two
  have h4pos : (0 : Real) < 4 := Real.ofQ_lt (by
    change QRep.lt (QRep.ofInt 0) (QRep.ofInt 4); unfold QRep.lt QRep.ofInt; dsimp only; omega)
  have hhalf_pos : 0 < half := Real.inv_pos h2pos
  have hquarter_pos : 0 < quarter := Real.inv_pos h4pos
  have h2_lt_4 : (2 : Real) < 4 := Real.ofQ_lt (by
    change QRep.lt (QRep.ofInt 2) (QRep.ofInt 4); unfold QRep.lt QRep.ofInt; dsimp only; omega)
  have hquarter_lt_half : quarter < half := by
    have h1 := Real.mul_lt_mul_of_pos_left h2_lt_4 hquarter_pos
    rw [Real.mul_comm quarter 4, Real.mul_inv_cancel (Real.ne_of_lt h4pos).symm] at h1
    have h2 := Real.mul_lt_mul_of_pos_right h1 hhalf_pos
    rwa [Real.mul_assoc, Real.mul_inv_cancel (Real.ne_of_lt h2pos).symm, Real.mul_one, Real.one_mul] at h2
  have hhalf_lt_1 : half < 1 := by
    have h := Real.add_lt_add_left hhalf_pos half
    rw [Real.add_zero] at h
    have hsum : half + half = 1 := by
      have := Real.half_add_half 1
      change 1 * half + 1 * half = 1 at this
      rwa [Real.one_mul] at this
    rwa [hsum] at h
  have h34_pos : 0 < threeQuarters := by
    have hq1 : quarter < 1 := Real.lt_trans hquarter_lt_half hhalf_lt_1
    have := Real.add_lt_add_right hq1 (-quarter); rwa [Real.add_neg_cancel] at this
  have h1mhalf : (1 : Real) - half = half := by
    have hsum : half + half = 1 := by
      have := Real.half_add_half 1
      change 1 * half + 1 * half = 1 at this
      rwa [Real.one_mul] at this
    have := congrArg (fun t => t + -half) hsum
    rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this
    exact this.symm
  let k : R2 := ⟨half, quarter⟩
  let kinv : R2 := ⟨2, 4⟩
  let emkinv : R2 := ⟨2, fourThirds⟩
  let T : Bool → Bool := fun b => !b
  refine ⟨R2.alg, R2.cone, R2.twoPtSpace, k, kinv, emkinv, T,
    R2.cone_isSolid, R2.cone_isNormal, R2.twoPtSpace_isComplete,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- k ∈ P
    exact ⟨Real.le_of_lt hhalf_pos, Real.le_of_lt hquarter_pos⟩
  · -- kinv ∈ P
    exact ⟨Real.le_of_lt h2pos, Real.le_of_lt h4pos⟩
  · -- k * kinv = 1
    apply R2.ext
    · change half * 2 = 1; rw [Real.mul_comm, Real.mul_inv_cancel (Real.ne_of_lt h2pos).symm]
    · change quarter * 4 = 1; rw [Real.mul_comm, Real.mul_inv_cancel (Real.ne_of_lt h4pos).symm]
  · -- kinv * k = 1
    apply R2.ext
    · change 2 * half = 1; exact Real.mul_inv_cancel (Real.ne_of_lt h2pos).symm
    · change 4 * quarter = 1; exact Real.mul_inv_cancel (Real.ne_of_lt h4pos).symm
  · -- emkinv ∈ P
    exact ⟨Real.le_of_lt h2pos, Real.le_of_lt (Real.inv_pos h34_pos)⟩
  · -- (1 - k) * emkinv = 1
    apply R2.ext
    · change (1 - half) * 2 = 1
      rw [h1mhalf, Real.mul_comm, Real.mul_inv_cancel (Real.ne_of_lt h2pos).symm]
    · change threeQuarters * fourThirds = 1
      exact Real.mul_inv_cancel (Real.ne_of_lt h34_pos).symm
  · -- emkinv * (1 - k) = 1
    apply R2.ext
    · change 2 * (1 - half) = 1
      rw [h1mhalf]; exact Real.mul_inv_cancel (Real.ne_of_lt h2pos).symm
    · change fourThirds * threeQuarters = 1
      rw [Real.mul_comm]; exact Real.mul_inv_cancel (Real.ne_of_lt h34_pos).symm
  · -- θ ≺ k
    refine ⟨?_, ?_⟩
    · exact ⟨by show 0 ≤ half - 0; rw [Real.sub_zero]; exact Real.le_of_lt hhalf_pos,
             by show 0 ≤ quarter - 0; rw [Real.sub_zero]; exact Real.le_of_lt hquarter_pos⟩
    · intro heq
      have h1 : (0 : Real) = half := congrArg R2.fst heq
      exact Real.ne_of_lt hhalf_pos h1
  · -- k ≺ (1/2) e
    refine ⟨?_, ?_⟩
    · exact ⟨by show 0 ≤ half * 1 - half; rw [Real.mul_one, Real.sub_self]; exact Real.le_refl 0,
             by show 0 ≤ half * 1 - quarter; rw [Real.mul_one]
                have := Real.add_lt_add_right hquarter_lt_half (-quarter)
                rw [Real.add_neg_cancel] at this; exact Real.le_of_lt this⟩
    · intro heq
      have h2 : quarter = half * 1 := congrArg R2.snd heq
      rw [Real.mul_one] at h2
      exact Real.ne_of_lt hquarter_lt_half h2
  · -- ∀ x y, d(Tx, Ty) ⪯ k (d(Tx, x) + d(Ty, y))
    intro x y
    have h2half : half * (1 + 1) = 1 := by
      have h2eq : (1 : Real) + 1 = 2 := by
        change Real.ofQ 1 + Real.ofQ 1 = Real.ofQ 2
        rw [← Real.ofQ_add]; congr 1
      rw [h2eq, Real.mul_comm, Real.mul_inv_cancel (Real.ne_of_lt h2pos).symm]
    show R2.cone.le (R2.twoPtDist (!x) (!y))
      (R2.mul k (R2.add (R2.twoPtDist (!x) x) (R2.twoPtDist (!y) y)))
    cases x <;> cases y <;> unfold R2.twoPtDist R2.mul R2.add <;> dsimp [k]
    · -- false, false: LHS = (0,0), RHS = (1, 0)
      rw [h2half, Real.zero_add, Real.mul_zero]
      exact ⟨by show 0 ≤ (1 : Real) - 0; rw [Real.sub_zero]; exact Real.le_of_lt Real.zero_lt_one,
             by show 0 ≤ (0 : Real) - 0; rw [Real.sub_self]; exact Real.le_refl 0⟩
    · -- false, true: LHS = (1,0), RHS = (1, 0)
      rw [h2half, Real.zero_add, Real.mul_zero]; exact R2.cone.le_refl _
    · -- true, false: LHS = (1,0), RHS = (1, 0)
      rw [h2half, Real.zero_add, Real.mul_zero]; exact R2.cone.le_refl _
    · -- true, true: LHS = (0,0), RHS = (1, 0)
      rw [h2half, Real.zero_add, Real.mul_zero]
      exact ⟨by show 0 ≤ (1 : Real) - 0; rw [Real.sub_zero]; exact Real.le_of_lt Real.zero_lt_one,
             by show 0 ≤ (0 : Real) - 0; rw [Real.sub_self]; exact Real.le_refl 0⟩
  · -- ∀ x, T x ≠ x
    intro x; cases x <;> intro h <;> exact Bool.noConfusion h

/--
### Theorem 4 (Proof of Question 1.4, `θ ≺ k ≪ (1/2)e` branch)

In Sastry–Naidu–Bakeshie (2012) / Ahmed–Mitrović–Salunke (2017), Question 1.4 asks whether
replacing `0 < ‖k‖ < 1/2` by `θ ≺ k ≪ (1/2)e` in Theorem 1.2 still guarantees a unique fixed point.
The answer is **YES**, for every real unital Banach algebra `A`, every solid Banach algebra
cone `P ⊆ A` (without assuming normality of `P`, invertibility of `k`, or invertibility of
`e - k`), and every complete cone metric space `(X, d)` over `(A, P)`.
-/
theorem question_1_4_ll_proof
    (A : RealBanachAlgebra) (P : BanachAlgebraCone A) (M : ConeMetricSpace A P)
    (k : A.Carrier) (T : M.X → M.X)
    (hsolid : P.IsSolid) (hcomp : M.IsComplete)
    (_hk_mem : P.mem k) (hk_gt0 : P.lt A.zero k) (hk_ll : P.ll k (A.smul (Real.inv 2) A.one))
    (hcontr : ∀ x y : M.X, P.le (M.d (T x) (T y)) (A.mul k (A.add (M.d (T x) x) (M.d (T y) y)))) :
    ∃ x : M.X, T x = x ∧ ∀ y : M.X, T y = y → y = x := by
  have hhalf_pos : 0 < Real.inv 2 := Real.inv_pos Real.zero_lt_two
  obtain ⟨lam, hlam_pos, hlam_lt_half, hkle⟩ :=
    exists_scalar_bound_of_ll hhalf_pos hk_gt0 hk_ll
  -- Scalar Kannan contraction: d(Tx, Ty) ⪯ lam • (d(Tx, x) + d(Ty, y))
  have hscal : ∀ x y : M.X, P.le (M.d (T x) (T y)) (A.smul lam (A.add (M.d (T x) x) (M.d (T y) y))) :=
    fun x y => by
      have h1 := P.mul_le_mul_right hkle (P.add_mem (M.d_mem (T x) x) (M.d_mem (T y) y))
      rw [← A.smul_mul, A.one_mul] at h1
      exact P.le_trans (hcontr x y) h1
  -- Set r = lam / (1 - lam), verify 0 < r < 1
  have hhalf_lt1 : Real.inv 2 < 1 := by
    have h := Real.add_lt_add_left hhalf_pos (Real.inv 2)
    rw [Real.add_zero] at h
    have hsum : Real.inv 2 + Real.inv 2 = 1 := by
      have := Real.half_add_half 1
      change 1 * Real.inv 2 + 1 * Real.inv 2 = 1 at this
      rwa [Real.one_mul] at this
    rwa [hsum] at h
  have hlam_lt1 : lam < 1 := Real.lt_trans hlam_lt_half hhalf_lt1
  have h1ml_pos : 0 < 1 - lam := by
    have := Real.add_lt_add_right hlam_lt1 (-lam); rwa [Real.add_neg_cancel] at this
  have h1ml_ne : 1 - lam ≠ 0 := (Real.ne_of_lt h1ml_pos).symm
  have hinv_pos : 0 < Real.inv (1 - lam) := Real.inv_pos h1ml_pos
  have hlam_lt_1ml : lam < 1 - lam := by
    have hsum : lam + lam < 1 := by
      have h := Real.add_lt_add hlam_lt_half hlam_lt_half
      have h1 : Real.inv 2 + Real.inv 2 = 1 := by
        have := Real.half_add_half 1
        change 1 * Real.inv 2 + 1 * Real.inv 2 = 1 at this
        rwa [Real.one_mul] at this
      rwa [h1] at h
    have := Real.add_lt_add_right hsum (-lam)
    rwa [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this
  let r : Real := lam * Real.inv (1 - lam)
  have hr_pos : 0 < r := Real.mul_pos hlam_pos hinv_pos
  have hr_lt1 : r < 1 := by
    have h := Real.mul_lt_mul_of_pos_right hlam_lt_1ml hinv_pos
    rwa [Real.mul_inv_cancel h1ml_ne] at h
  -- Helper: from u ⪯ lam • u + v, deduce u ⪯ (1 - lam)⁻¹ • v
  have hcancel_lam : ∀ {u v : A.Carrier},
      P.le u (A.add (A.smul lam u) v) → P.le u (A.smul (Real.inv (1 - lam)) v) := by
    intro u v h
    have h1 : P.le (A.smul (1 - lam) u) v := by
      unfold BanachAlgebraCone.le at h ⊢
      have heq : A.sub v (A.smul (1 - lam) u) = A.sub (A.add (A.smul lam u) v) u := by
        rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, Real.sub_eq_add_neg,
            A.add_smul, A.one_smul, A.neg_smul, A.neg_add, A.neg_neg]
        rw [A.add_comm v, A.add_assoc (A.neg u), A.add_comm (A.smul lam u) v,
            A.add_comm (A.neg u), A.add_assoc v, A.add_comm (A.smul lam u) (A.neg u),
            ← A.add_assoc]
      rwa [heq]
    have h2 := P.smul_le_smul (Real.le_of_lt hinv_pos) h1
    rw [← A.mul_smul, Real.mul_comm (Real.inv (1 - lam)), Real.mul_inv_cancel h1ml_ne, A.one_smul] at h2
    exact h2
  -- Picard iteration
  let x0 : M.X := Classical.choice M.nonempty
  let seq : Nat → M.X := Nat.rec x0 (fun _ acc => T acc)
  have hstep1 : ∀ n : Nat, P.le (M.d (seq (n + 2)) (seq (n + 1))) (A.smul r (M.d (seq (n + 1)) (seq n))) := by
    intro n
    have h := hscal (seq (n + 1)) (seq n)
    rw [A.smul_add] at h
    have h2 := hcancel_lam h
    rwa [← A.mul_smul, Real.mul_comm (Real.inv (1 - lam)) lam] at h2
  have hstep : ∀ n : Nat, P.le (M.d (seq (n + 1)) (seq n)) (A.smul (Real.pow r n) (M.d (seq 1) (seq 0))) := by
    intro n
    induction n with
    | zero =>
      change P.le (M.d (seq 1) (seq 0)) (A.smul 1 (M.d (seq 1) (seq 0)))
      rw [A.one_smul]; exact P.le_refl _
    | succ n ih =>
      change P.le (M.d (seq (n + 2)) (seq (n + 1))) (A.smul (Real.pow r n * r) (M.d (seq 1) (seq 0)))
      have h1 := hstep1 n
      have h2 := P.smul_le_smul (Real.le_of_lt hr_pos) ih
      rw [← A.mul_smul, Real.mul_comm r] at h2
      exact P.le_trans h1 h2
  have hcauchy : M.ConeCauchy seq :=
    coneCauchy_of_geom_bound seq r (M.d (seq 1) (seq 0))
      (Real.le_of_lt hr_pos) hr_lt1 (M.d_mem _ _) hstep
  obtain ⟨xstar, hconv⟩ := hcomp seq hcauchy
  -- Show T xstar = xstar via Lemma 1.8
  have hfix : T xstar = xstar := by
    have hd0 : M.d (T xstar) xstar = A.zero := by
      apply P.eq_zero_of_forall_ll hsolid (M.d_mem _ _)
      intro c hc
      unfold BanachAlgebraCone.ll at hc
      rw [A.sub_zero] at hc
      have hc2_in : P.inInt (A.smul (Real.inv 2) c) :=
        P.inInt_smul hhalf_pos hc
      -- Choose N1 such that r^(N1+1) • d(x1, x0) ≪ (1/2) c
      obtain ⟨ε2, hε2, hball2⟩ := hc2_in
      have hu_den_pos : 0 < A.norm (M.d (seq 1) (seq 0)) + 1 :=
        Real.lt_of_le_of_lt (A.norm_nonneg _) (by
          have := Real.add_lt_add_left Real.zero_lt_one (A.norm (M.d (seq 1) (seq 0)))
          rwa [Real.add_zero] at this)
      obtain ⟨N1, hN1⟩ := Real.pow_lt_of_lt_one (Real.le_of_lt hr_pos) hr_lt1
        (Real.mul_pos (Real.half_pos hε2) (Real.inv_pos hu_den_pos))
      -- Choose N2 such that for n ≥ N2, d(seq n, xstar) ≪ ((1 - lam)/2) c
      have hc_scaled_ll : P.ll A.zero (A.smul ((1 - lam) * Real.inv 2) c) := by
        unfold BanachAlgebraCone.ll; rw [A.sub_zero]
        exact P.inInt_smul (Real.mul_pos h1ml_pos hhalf_pos) hc
      obtain ⟨N2, hN2⟩ := hconv _ hc_scaled_ll
      let N := Nat.max N1 N2
      have hN1_le : N1 ≤ N := Nat.le_max_left N1 N2
      have hN2_le : N2 ≤ N + 1 := Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_succ N)
      -- Bound d(T xstar, xstar) ⪯ r^(N+1) • d(x1, x0) + (1 - lam)⁻¹ • d(seq (N+1), xstar)
      have htri := M.d_tri (T xstar) xstar (seq (N + 1))
      have h1 := hscal xstar (seq N)
      have hcomb : P.le (M.d (T xstar) xstar)
          (A.add (A.smul lam (M.d (T xstar) xstar))
                 (A.add (A.smul lam (M.d (seq (N + 1)) (seq N))) (M.d (seq (N + 1)) xstar))) := by
        have h' := P.le_trans htri (P.le_add_le h1 (P.le_refl _))
        rw [A.smul_add, A.add_assoc] at h'
        exact h'
      have hbound1 := hcancel_lam hcomb
      rw [A.smul_add, ← A.mul_smul, Real.mul_comm (Real.inv (1 - lam)) lam] at hbound1
      have hbound2 : P.le (M.d (T xstar) xstar)
          (A.add (A.smul (Real.pow r (N + 1)) (M.d (seq 1) (seq 0)))
                 (A.smul (Real.inv (1 - lam)) (M.d (seq (N + 1)) xstar))) := by
        have hs := P.smul_le_smul (Real.le_of_lt hr_pos) (hstep N)
        rw [← A.mul_smul, Real.mul_comm r] at hs
        exact P.le_trans hbound1 (P.le_add_le hs (P.le_refl _))
      -- First summand ≪ (1/2) c
      have hpow_le : Real.pow r (N + 1) ≤ Real.pow r N1 := by
        have hanti : ∀ {a b : Nat}, a ≤ b → Real.pow r b ≤ Real.pow r a := by
          intro a b hab
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
          clear hab
          induction j with
          | zero => rw [Nat.add_zero]; exact Real.le_refl _
          | succ j ih =>
            rw [← Nat.add_assoc]
            change Real.pow r (a + j) * r ≤ Real.pow r a
            have hl : Real.pow r (a + j) * r ≤ Real.pow r (a + j) * 1 :=
              Real.mul_le_mul_of_nonneg_left (Real.le_of_lt hr_lt1) (Real.pow_nonneg (Real.le_of_lt hr_pos) (a + j))
            rw [Real.mul_one] at hl
            exact Real.le_trans hl ih
        exact hanti (Nat.le_trans hN1_le (Nat.le_succ N))
      have hll1 : P.ll (A.smul (Real.pow r (N + 1)) (M.d (seq 1) (seq 0))) (A.smul (Real.inv 2) c) := by
        apply P.ll_of_norm_lt hε2 hball2
        rw [A.norm_smul, Real.abs_of_nonneg (Real.pow_nonneg (Real.le_of_lt hr_pos) _)]
        have hu_le : A.norm (M.d (seq 1) (seq 0)) ≤ A.norm (M.d (seq 1) (seq 0)) + 1 := by
          have := Real.add_le_add_left (Real.le_of_lt Real.zero_lt_one) (A.norm (M.d (seq 1) (seq 0)))
          rwa [Real.add_zero] at this
        have hlt1 : Real.pow r (N + 1) * A.norm (M.d (seq 1) (seq 0)) ≤
            Real.pow r N1 * (A.norm (M.d (seq 1) (seq 0)) + 1) :=
          Real.le_trans (Real.mul_le_mul_of_nonneg_right hpow_le (A.norm_nonneg _))
            (Real.mul_le_mul_of_nonneg_left hu_le (Real.pow_nonneg (Real.le_of_lt hr_pos) _))
        have hlt2 : Real.pow r N1 * (A.norm (M.d (seq 1) (seq 0)) + 1) < ε2 / 2 := by
          have := Real.mul_lt_mul_of_pos_right hN1 hu_den_pos
          rwa [Real.mul_assoc, Real.mul_comm (Real.inv _),
               Real.mul_inv_cancel (Real.ne_of_lt hu_den_pos).symm, Real.mul_one] at this
        exact Real.lt_of_le_of_lt hlt1 hlt2
      -- Second summand ≪ (1/2) c
      have hll2 : P.ll (A.smul (Real.inv (1 - lam)) (M.d (seq (N + 1)) xstar)) (A.smul (Real.inv 2) c) := by
        have h2 := P.inInt_smul hinv_pos (hN2 (N + 1) hN2_le)
        unfold BanachAlgebraCone.ll
        have heq : A.smul (Real.inv (1 - lam))
            (A.sub (A.smul ((1 - lam) * Real.inv 2) c) (M.d (seq (N + 1)) xstar)) =
            A.sub (A.smul (Real.inv 2) c) (A.smul (Real.inv (1 - lam)) (M.d (seq (N + 1)) xstar)) := by
          rw [RealBanachAlgebra.sub, RealBanachAlgebra.sub, A.smul_add, A.smul_neg,
              ← A.mul_smul, ← Real.mul_assoc, Real.mul_comm (Real.inv (1 - lam)) (1 - lam),
              Real.mul_inv_cancel h1ml_ne, Real.one_mul]
        rwa [heq] at h2
      -- Add the two ≪ inequalities
      have hll_sum : P.ll
          (A.add (A.smul (Real.pow r (N + 1)) (M.d (seq 1) (seq 0)))
                 (A.smul (Real.inv (1 - lam)) (M.d (seq (N + 1)) xstar))) c := by
        unfold BanachAlgebraCone.ll
        let c2 := A.smul (Real.inv 2) c
        have hc2 : A.add c2 c2 = c := by
          dsimp [c2]; rw [← A.add_smul]
          have h12 : Real.inv 2 + Real.inv 2 = 1 := by
            have := Real.half_add_half 1
            change 1 * Real.inv 2 + 1 * Real.inv 2 = 1 at this
            rwa [Real.one_mul] at this
          rw [h12, A.one_smul]
        let u1 := A.smul (Real.pow r (N + 1)) (M.d (seq 1) (seq 0))
        let u2 := A.smul (Real.inv (1 - lam)) (M.d (seq (N + 1)) xstar)
        have hsplit : A.sub c (A.add u1 u2) = A.add (A.sub c2 u1) (A.sub c2 u2) := by
          rw [← hc2, RealBanachAlgebra.sub, RealBanachAlgebra.sub, RealBanachAlgebra.sub, A.neg_add]
          rw [A.add_assoc, A.add_assoc, ← A.add_assoc c2 (A.neg u1), A.add_comm c2 (A.neg u1),
              A.add_assoc (A.neg u1)]
        rw [hsplit]
        exact P.inInt_add_inInt hll1 hll2
      exact P.ll_of_le_of_ll hbound2 hll_sum
    exact (M.d_eq_zero _ _).mp hd0
  -- Uniqueness
  refine ⟨xstar, hfix, fun y hy => ?_⟩
  have hle : P.le (M.d y xstar) A.zero := by
    have h := hscal y xstar
    rw [hy, hfix, M.d_self, M.d_self, A.add_zero, A.smul_zero] at h
    exact h
  have hneg_mem : P.mem (A.neg (M.d y xstar)) := by
    unfold BanachAlgebraCone.le at hle
    rwa [RealBanachAlgebra.sub, A.zero_add] at hle
  exact (M.d_eq_zero y xstar).mp (P.pointed _ (M.d_mem y xstar) hneg_mem)

end ConeMetricBanachAlgebra

#print axioms ConeMetricBanachAlgebra.Real.cauchy_complete
#print axioms ConeMetricBanachAlgebra.question_1_3_prec_disproof
#print axioms ConeMetricBanachAlgebra.question_1_3_ll_proof
#print axioms ConeMetricBanachAlgebra.question_1_4_prec_and_theorem_2_5_disproof
#print axioms ConeMetricBanachAlgebra.question_1_4_ll_proof



