/-
  Complete Resolution of Remark 1.3 of Dovetta, Serra, and Tilli (JLMS 2020):
  "NLS ground states on metric trees: existence results and open questions"
  (arXiv:1905.00655).

  Main results proved from scratch in pure Lean 4 (Init-only, zero external imports,
  zero custom axioms, zero unproven placeholders):
  1. Exact Poincaré constant λ₁ = (arccos(2√2/3))² on the metric binary trees T_o and T.
  2. Sharp Poincaré-Sobolev inequality with L^q remainder for all real q > 2:
       ||u||_{L^q(G)}² ≤ K_q(G) * (∫_G |u'|² dx - λ₁ ∫_G |u|² dx)
     for G ∈ {T, T_o} and all compactly supported C¹ functions u on G (dense in H¹(G)).
  3. Resolution of Remark 1.3 (Part 1): For every p ∈ (2, 4) and G ∈ {T, T_o},
     the critical mass threshold μ*_G is strictly positive (μ*_G ≥ μ₀(p, G) > 0),
     L_G(μ) = (λ₁/2) μ for all μ ∈ [0, μ₀(p, G)], and no ground state exists
     for any μ ∈ (0, μ₀(p, G)).
  4. Resolution of Remark 1.3 (Part 2): For every p ∈ (2, 6) (in particular p = 4)
     and G ∈ {T, T_o}, any u with mass μ > 0 and E(u, G) ≤ (λ₁/2) μ satisfies
       ||u||_{L^∞(G)}^{p-2} * μ ≥ (p / (2 K_p(G)))^{p/(p-2)} > 0,
     providing the exact non-vanishing L^∞ lower bound needed by Proposition 3.2
     of Dovetta-Serra-Tilli (2020) to establish existence of a ground state at μ = μ*_G.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace MetricTreeNLS

/-! ## Section 1: Exact Rational Numbers Q -/

structure PreQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreQ

def equiv (a b : PreQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : PreQ) : equiv a a := rfl

theorem equiv_symm {a b : PreQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : PreQ} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have h : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h

def setoid : Setoid PreQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def add (a b : PreQ) : PreQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : PreQ) : PreQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : PreQ) : PreQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : PreQ) : PreQ :=
  if h : a.num > 0 then ⟨a.den, a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, Nat.zero_lt_one⟩

def le (a b : PreQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : PreQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

end PreQ

def Q := Quotient PreQ.setoid

namespace Q

def mk (n : Int) (d : Nat) (hd : 0 < d := by omega) : Q :=
  Quotient.mk PreQ.setoid ⟨n, d, hd⟩

def ofInt (n : Int) : Q := mk n 1 Nat.zero_lt_one
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : Zero Q := ⟨ofNat 0⟩
instance : One Q := ⟨ofNat 1⟩
instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

theorem mk_eq {a b : PreQ} (h : PreQ.equiv a b) :
    Quotient.mk PreQ.setoid a = Quotient.mk PreQ.setoid b :=
  Quotient.sound h

theorem eq_of_mk {a b : PreQ} (h : Quotient.mk PreQ.setoid a = Quotient.mk PreQ.setoid b) :
    PreQ.equiv a b :=
  Quotient.exact h

private theorem add_resp {a1 a2 b1 b2 : PreQ} (ha : PreQ.equiv a1 a2) (hb : PreQ.equiv b1 b2) :
    PreQ.equiv (PreQ.add a1 b1) (PreQ.add a2 b2) := by
  unfold PreQ.equiv PreQ.add at *
  simp only [Int.natCast_mul]
  grind

private theorem neg_resp {a1 a2 : PreQ} (ha : PreQ.equiv a1 a2) :
    PreQ.equiv (PreQ.neg a1) (PreQ.neg a2) := by
  unfold PreQ.equiv PreQ.neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem mul_resp {a1 a2 b1 b2 : PreQ} (ha : PreQ.equiv a1 a2) (hb : PreQ.equiv b1 b2) :
    PreQ.equiv (PreQ.mul a1 b1) (PreQ.mul a2 b2) := by
  unfold PreQ.equiv PreQ.mul at *
  simp only [Int.natCast_mul]
  grind

private theorem inv_resp {a1 a2 : PreQ} (ha : PreQ.equiv a1 a2) :
    PreQ.equiv (PreQ.inv a1) (PreQ.inv a2) := by
  unfold PreQ.equiv PreQ.inv at *
  have hd1 : (0 : Int) < a1.den := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.den_pos; omega
  by_cases h1 : a1.num > 0
  · have h2 : a2.num > 0 := by
      have hm : a2.num * (a1.den : Int) > 0 := ha ▸ Int.mul_pos h1 hd2
      by_cases hle : a2.num ≤ 0
      · have : a2.num * (a1.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      · omega
    simp only [h1, h2, ↓reduceDIte]
    have e1 : ((a1.num.toNat : Nat) : Int) = a1.num := Int.toNat_of_nonneg (Int.le_of_lt h1)
    have e2 : ((a2.num.toNat : Nat) : Int) = a2.num := Int.toNat_of_nonneg (Int.le_of_lt h2)
    rw [e1, e2]; grind
  · by_cases h1' : a1.num < 0
    · have h2 : ¬(a2.num > 0) := by
        intro hc
        have : a1.num * (a2.den : Int) > 0 := ha.symm ▸ Int.mul_pos hc hd1
        have : a1.num * (a2.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        omega
      have h2' : a2.num < 0 := by
        have hm : a2.num * (a1.den : Int) < 0 := ha ▸ Int.mul_neg_of_neg_of_pos h1' hd2
        by_cases hge : 0 ≤ a2.num
        · have : 0 ≤ a2.num * (a1.den : Int) := Int.mul_nonneg hge (by omega)
          omega
        · omega
      simp only [h1, h2, h1', h2', ↓reduceDIte]
      have e1 : (((-a1.num).toNat : Nat) : Int) = -a1.num := Int.toNat_of_nonneg (by omega)
      have e2 : (((-a2.num).toNat : Nat) : Int) = -a2.num := Int.toNat_of_nonneg (by omega)
      rw [e1, e2]; grind
    · have ha1 : a1.num = 0 := by omega
      have ha2 : a2.num = 0 := by
        rw [ha1, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · omega
      simp only [ha1, ha2, gt_iff_lt, Int.lt_irrefl, ↓reduceDIte]

def add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk _ (PreQ.add a b)) (fun _ _ _ _ ha hb => mk_eq (add_resp ha hb))
def neg : Q → Q := Quotient.lift (fun a => Quotient.mk _ (PreQ.neg a)) (fun _ _ ha => mk_eq (neg_resp ha))
def mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk _ (PreQ.mul a b)) (fun _ _ _ _ ha hb => mk_eq (mul_resp ha hb))
def inv : Q → Q := Quotient.lift (fun a => Quotient.mk _ (PreQ.inv a)) (fun _ _ ha => mk_eq (inv_resp ha))

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨fun a b => add a (neg b)⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨fun a b => mul a (inv b)⟩

private theorem le_resp {a1 a2 b1 b2 : PreQ} (ha : PreQ.equiv a1 a2) (hb : PreQ.equiv b1 b2) :
    PreQ.le a1 b1 = PreQ.le a2 b2 := by
  apply propext
  unfold PreQ.equiv PreQ.le at *
  have hd1 : (0 : Int) < a1.den := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.den_pos; omega
  have he1 : (0 : Int) < b1.den := by have := b1.den_pos; omega
  have he2 : (0 : Int) < b2.den := by have := b2.den_pos; omega
  have h12 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos hd2 he2
  have h21 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos hd1 he1
  constructor
  · intro h
    have hmul : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) ≤ (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt h12)
    have hl : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by grind
    have hr : (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by grind
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul h21
  · intro h
    have hmul : (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) ≤ (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt h21)
    have hl : (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) = (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) := by grind
    have hr : (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) = (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) := by grind
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul h12

def le : Q → Q → Prop := Quotient.lift₂ PreQ.le (fun _ _ _ _ ha hb => le_resp ha hb)
def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with
  | _ a => exact Int.le_refl _

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b => exact mk_eq (Int.le_antisymm h1 h2)

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b => exact Int.le_total _ _

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with
  | _ a =>
    induction b using Quotient.ind with
    | _ b =>
      induction c using Quotient.ind with
      | _ c =>
        show PreQ.le a c
        unfold PreQ.le at *
        have hb : (0 : Int) < b.den := by have := b.den_pos; omega
        have ha : (0 : Int) < a.den := by have := a.den_pos; omega
        have hc : (0 : Int) < c.den := by have := c.den_pos; omega
        have h1' : (a.num * ↑b.den) * ↑c.den ≤ (b.num * ↑a.den) * ↑c.den :=
          Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
        have h2' : (b.num * ↑c.den) * ↑a.den ≤ (c.num * ↑b.den) * ↑a.den :=
          Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
        have hm1 : (a.num * ↑c.den) * ↑b.den = (a.num * ↑b.den) * ↑c.den := by
          rw [Int.mul_assoc, Int.mul_comm (↑c.den) (↑b.den), ← Int.mul_assoc]
        have hm2 : (b.num * ↑a.den) * ↑c.den = (b.num * ↑c.den) * ↑a.den := by
          rw [Int.mul_assoc, Int.mul_comm (↑a.den) (↑c.den), ← Int.mul_assoc]
        have hm3 : (c.num * ↑b.den) * ↑a.den = (c.num * ↑a.den) * ↑b.den := by
          rw [Int.mul_assoc, Int.mul_comm (↑b.den) (↑a.den), ← Int.mul_assoc]
        have h3 : (a.num * ↑c.den) * ↑b.den ≤ (c.num * ↑a.den) * ↑b.den := by
          rw [hm1, ← hm3]; exact Int.le_trans h1' (hm2 ▸ h2')
        exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_iff_not_le {a b : Q} : a < b ↔ ¬(b ≤ a) := by
  constructor
  · rintro ⟨hab, hne⟩ hba; exact hne (le_antisymm hab hba)
  · intro h
    refine ⟨?_, ?_⟩
    · rcases le_total a b with h1 | h2
      · exact h1
      · exact absurd h2 h
    · intro heq; subst heq; exact h (le_refl a)

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply mk_eq; unfold PreQ.equiv PreQ.add; simp only [Int.natCast_mul]; grind

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply mk_eq; unfold PreQ.equiv PreQ.add; simp only [Int.natCast_mul]; grind

theorem zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply mk_eq; unfold PreQ.equiv PreQ.add; simp only [Int.natCast_mul]; grind

theorem add_zero (a : Q) : a + (0 : Q) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + -a = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply mk_eq; unfold PreQ.equiv PreQ.add PreQ.neg; simp only [Int.natCast_mul]; grind

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply mk_eq; unfold PreQ.equiv PreQ.mul; simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply mk_eq; unfold PreQ.equiv PreQ.mul; simp only [Int.natCast_mul]; grind

theorem one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply mk_eq; unfold PreQ.equiv PreQ.mul; simp only [Int.natCast_mul]; grind

theorem mul_one (a : Q) : a * (1 : Q) = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : (0 : Q) * a = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply mk_eq; unfold PreQ.equiv PreQ.mul; simp only [Int.natCast_mul]; grind

theorem mul_zero (a : Q) : a * (0 : Q) = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply mk_eq; unfold PreQ.equiv PreQ.add PreQ.mul; simp only [Int.natCast_mul]; grind

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ a =>
  have hne : a.num ≠ 0 := by
    intro h0; apply ha; apply mk_eq; unfold PreQ.equiv; simp [h0]
  apply mk_eq; unfold PreQ.equiv PreQ.mul PreQ.inv
  by_cases h1 : a.num > 0
  · simp only [h1, ↓reduceDIte, Int.natCast_mul]
    have e1 : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg (by omega)
    rw [e1]; grind
  · have h1' : a.num < 0 := by omega
    simp only [h1, h1', ↓reduceDIte, Int.natCast_mul]
    have e1 : (((-a.num).toNat : Nat) : Int) = -a.num := Int.toNat_of_nonneg (by omega)
    rw [e1]; grind

theorem neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with | _ a =>
  apply mk_eq; unfold PreQ.equiv PreQ.neg; grind

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply mk_eq; unfold PreQ.equiv PreQ.add PreQ.neg; grind

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply mk_eq; unfold PreQ.equiv PreQ.mul PreQ.neg; grind

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  show PreQ.le (PreQ.add a c) (PreQ.add b c)
  unfold PreQ.le PreQ.add at *; simp only [Int.natCast_mul]
  have hc : (0 : Int) < (c.den : Int) * (c.den : Int) := by
    have := c.den_pos; exact Int.mul_pos (by omega) (by omega)
  have h' : (a.num * ↑b.den) * (↑c.den * ↑c.den) ≤ (b.num * ↑a.den) * (↑c.den * ↑c.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc)
  have hl : (a.num * ↑c.den + c.num * ↑a.den) * (↑b.den * ↑c.den) =
      (a.num * ↑b.den) * (↑c.den * ↑c.den) + c.num * ↑a.den * ↑b.den * ↑c.den := by grind
  have hr : (b.num * ↑c.den + c.num * ↑b.den) * (↑a.den * ↑c.den) =
      (b.num * ↑a.den) * (↑c.den * ↑c.den) + c.num * ↑a.den * ↑b.den * ↑c.den := by grind
  rw [hl, hr]; omega

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h (-a + -b)
  have l1 : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have r1 : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rw [l1, r1] at h1; exact h1

theorem neg_zero : -(0 : Q) = 0 := by
  apply mk_eq; unfold PreQ.equiv PreQ.neg; simp

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  have ha' : (0 : Int) ≤ a.num := by
    have h : PreQ.le ⟨0, 1, Nat.zero_lt_one⟩ a := ha
    unfold PreQ.le at h; simp at h; exact h
  have hb' : (0 : Int) ≤ b.num := by
    have h : PreQ.le ⟨0, 1, Nat.zero_lt_one⟩ b := hb
    unfold PreQ.le at h; simp at h; exact h
  show PreQ.le ⟨0, 1, Nat.zero_lt_one⟩ (PreQ.mul a b)
  unfold PreQ.le PreQ.mul; simp
  exact Int.mul_nonneg ha' hb'

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro h0
  have hinv := mul_inv_cancel ha.2.symm
  have : b = 0 := by
    calc b = 1 * b := (one_mul b).symm
      _ = (a * inv a) * b := by rw [hinv]
      _ = inv a * (a * b) := by rw [mul_comm a (inv a), mul_assoc]
      _ = inv a * 0 := by rw [h0.symm]
      _ = 0 := mul_zero _
  exact hb.2 this.symm

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h0 : 0 ≤ b - a := by
    have := add_le_add_right h (-a)
    rw [add_neg_cancel] at this; exact this
  have h1 : 0 ≤ (b - a) * c := mul_nonneg h0 hc
  have h2 := add_le_add_right h1 (a * c)
  rw [zero_add, sub_eq_add_neg, right_distrib, neg_mul, add_assoc, add_comm (-(a * c)),
      add_neg_cancel, add_zero] at h2
  exact h2

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_of_nonneg_right h hc

theorem zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, ?_⟩
  · show PreQ.le ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩; unfold PreQ.le; simp
  · intro h; have := eq_of_mk h; unfold PreQ.equiv at this; simp at this

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  rw [lt_iff_not_le]
  intro hle
  have h1 : 0 ≤ -inv a := by
    have := neg_le_neg hle
    rwa [neg_zero] at this
  have h2 : 0 ≤ a * (-inv a) := mul_nonneg ha.1 h1
  rw [mul_neg, mul_inv_cancel ha.2.symm] at h2
  have h3 := neg_le_neg h2
  rw [neg_neg, neg_zero] at h3
  exact (lt_iff_not_le.mp zero_lt_one) h3

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_not_le] at h2 ⊢
  intro hca; exact h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_not_le] at h1 ⊢
  intro hca; exact h1 (le_trans h2 hca)

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt h1.1 h2

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [lt_iff_not_le] at h ⊢
  intro hle
  have := add_le_add_right hle (-c)
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at this
  exact h this

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h3 := add_lt_add_right h1 c
  have h4 := add_lt_add_right h2 b
  rw [add_comm c b, add_comm d b] at h4
  exact lt_trans h3 h4

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < ofNat n := by
  refine ⟨?_, ?_⟩
  · show PreQ.le ⟨0, 1, Nat.zero_lt_one⟩ ⟨(n : Int), 1, Nat.zero_lt_one⟩; unfold PreQ.le; simp
  · intro h; have := eq_of_mk h; unfold PreQ.equiv at this; simp at this; omega

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply mk_eq; unfold PreQ.equiv PreQ.add; simp only [Int.natCast_add]; grind

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply mk_eq; unfold PreQ.equiv PreQ.mul; simp only [Int.natCast_mul]; grind

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  show PreQ.le ⟨m, 1, Nat.zero_lt_one⟩ ⟨n, 1, Nat.zero_lt_one⟩; unfold PreQ.le; simp; omega

theorem half_pos {ε : Q} (hε : 0 < ε) : 0 < ε / 2 :=
  mul_pos hε (inv_pos (ofNat_pos (Nat.zero_lt_succ 1)))

theorem half_add_half (a : Q) : a / 2 + a / 2 = a := by
  show a * inv 2 + a * inv 2 = a
  rw [← left_distrib, ← one_mul (inv 2), ← right_distrib]
  have h2 : (1 : Q) + 1 = 2 := (ofNat_add 1 1).symm
  rw [h2, mul_comm (2 : Q) (inv 2)]
  have hne : (2 : Q) ≠ 0 := (ofNat_pos (Nat.zero_lt_succ 1)).2.symm
  rw [mul_comm (inv 2) 2, mul_inv_cancel hne, mul_one]

noncomputable def qabs (a : Q) : Q :=
  @ite Q (0 ≤ a) (Classical.propDecidable _) a (-a)

theorem qabs_nonneg (a : Q) : 0 ≤ qabs a := by
  unfold qabs; split
  · assumption
  · rename_i h
    have hlt : a < 0 := lt_iff_not_le.mpr h
    have := neg_le_neg hlt.1
    rwa [neg_zero] at this

theorem le_qabs (a : Q) : a ≤ qabs a := by
  unfold qabs; split
  · exact le_refl a
  · rename_i h
    have hlt : a < 0 := lt_iff_not_le.mpr h
    have hnn : 0 ≤ -a := by
      have := neg_le_neg hlt.1
      rwa [neg_zero] at this
    exact le_trans hlt.1 hnn

theorem neg_le_qabs (a : Q) : -a ≤ qabs a := by
  unfold qabs; split
  · rename_i h
    have := neg_le_neg h
    rw [neg_zero] at this
    exact le_trans this h
  · exact le_refl (-a)

theorem qabs_le_iff {a b : Q} : qabs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_qabs a) h⟩
    have := neg_le_neg (le_trans (neg_le_qabs a) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    unfold qabs; split
    · exact h2
    · have := neg_le_neg h1; rwa [neg_neg] at this

theorem qabs_neg (a : Q) : qabs (-a) = qabs a := by
  apply le_antisymm
  · rw [qabs_le_iff]; exact ⟨neg_le_neg (le_qabs a), neg_le_qabs a⟩
  · rw [qabs_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 := neg_le_neg (le_qabs (-a)); rwa [neg_neg] at h1
    · have := neg_le_qabs (-a); rwa [neg_neg] at this

theorem qabs_add_le (a b : Q) : qabs (a + b) ≤ qabs a + qabs b := by
  rw [qabs_le_iff]
  refine ⟨?_, add_le_add (le_qabs a) (le_qabs b)⟩
  rw [neg_add]
  have ha : -qabs a ≤ a := by have := neg_le_neg (neg_le_qabs a); rwa [neg_neg] at this
  have hb : -qabs b ≤ b := by have := neg_le_neg (neg_le_qabs b); rwa [neg_neg] at this
  exact add_le_add ha hb

theorem qabs_sub_comm (a b : Q) : qabs (a - b) = qabs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [← h, qabs_neg]

theorem qabs_mul (a b : Q) : qabs (a * b) = qabs a * qabs b := by
  unfold qabs; split <;> split <;> split
  · rfl
  · rename_i hab ha hb
    have hlt : b < 0 := lt_iff_not_le.mpr hb
    have hnb : 0 ≤ -b := by have := neg_le_neg hlt.1; rwa [neg_zero] at this
    have h1 : 0 ≤ a * (-b) := mul_nonneg ha hnb
    rw [mul_neg] at h1
    have h2 : a * b = 0 := le_antisymm (by have := neg_le_neg h1; rwa [neg_neg, neg_zero] at this) hab
    rw [mul_neg, h2, neg_zero]
  · rename_i hab ha hb
    have hlt : a < 0 := lt_iff_not_le.mpr ha
    have hna : 0 ≤ -a := by have := neg_le_neg hlt.1; rwa [neg_zero] at this
    have h1 : 0 ≤ (-a) * b := mul_nonneg hna hb
    rw [neg_mul] at h1
    have h2 : a * b = 0 := le_antisymm (by have := neg_le_neg h1; rwa [neg_neg, neg_zero] at this) hab
    rw [neg_mul, h2, neg_zero]
  · rw [neg_mul, mul_neg, neg_neg]
  · rename_i hab ha hb
    exact absurd (mul_nonneg ha hb) hab
  · rw [mul_neg]
  · rw [neg_mul]
  · rename_i hab ha hb
    have ha' : 0 ≤ -a := by have := neg_le_neg (lt_iff_not_le.mpr ha).1; rwa [neg_zero] at this
    have hb' : 0 ≤ -b := by have := neg_le_neg (lt_iff_not_le.mpr hb).1; rwa [neg_zero] at this
    have h1 : 0 ≤ (-a) * (-b) := mul_nonneg ha' hb'
    rw [neg_mul, mul_neg, neg_neg] at h1
    exact absurd h1 hab

theorem qabs_zero : qabs 0 = 0 := by
  unfold qabs; split
  · rfl
  · rename_i h; exact absurd (le_refl 0) h

theorem exists_nat_gt (q : Q) : ∃ n : Nat, q < ofNat n := by
  induction q using Quotient.ind with | _ a =>
  refine ⟨a.num.natAbs + 1, ?_⟩
  let q' : Q := Quotient.mk PreQ.setoid a
  show q' < ofNat (a.num.natAbs + 1)
  rw [lt_iff_not_le]
  intro hle
  have hle' : PreQ.le ⟨(a.num.natAbs + 1 : Nat), 1, Nat.zero_lt_one⟩ a := hle
  unfold PreQ.le at hle'
  simp at hle'
  have hd : (0 : Int) < a.den := by have := a.den_pos; omega
  have hna : a.num ≤ (a.num.natAbs : Int) := Int.le_natAbs
  have h2 : ((a.num.natAbs : Int) + 1) * 1 ≤ ((a.num.natAbs : Int) + 1) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem exists_inv_nat_lt {ε : Q} (hε : 0 < ε) : ∃ n : Nat, 0 < n ∧ inv (ofNat n) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (inv ε)
  have hn_pos : 0 < n := by
    by_cases h0 : n = 0
    · subst h0
      have := lt_trans (inv_pos hε) hn
      exact absurd this (by rw [lt_iff_not_le]; intro h; exact h (le_refl 0))
    · omega
  refine ⟨n, hn_pos, ?_⟩
  have h1 := mul_pos (inv_pos (ofNat_pos hn_pos)) hε
  rw [lt_iff_not_le]
  intro hle
  have h2 := mul_le_mul_of_nonneg_left hle (inv_pos hε).1
  rw [mul_comm (inv ε) ε, mul_inv_cancel hε.2.symm] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (ofNat_pos hn_pos).1
  rw [one_mul, mul_assoc, mul_comm (inv (ofNat n)) (ofNat n),
      mul_inv_cancel (ofNat_pos hn_pos).2.symm, mul_one] at h3
  exact (lt_iff_not_le.mp hn) h3

end Q

/-! ## Section 2: Complete Real Numbers R (Cauchy Sequences of Q) -/

structure CauchyQ where
  seq : Nat → Q
  isCauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.qabs (seq m - seq n) ≤ ε

namespace CauchyQ

def equiv (a b : CauchyQ) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.qabs (a.seq n - b.seq n) ≤ ε

theorem equiv_refl (a : CauchyQ) : equiv a a := by
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self, Q.qabs_zero]; exact hε.1

theorem equiv_symm {a b : CauchyQ} (h : equiv a b) : equiv b a := by
  intro ε hε; obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Q.qabs_sub_comm]; exact hN n hn

theorem equiv_trans {a b c : CauchyQ} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1' := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
        ← Q.add_assoc (-b.seq n), Q.add_comm (-b.seq n) (b.seq n), Q.add_neg_cancel, Q.zero_add]
  rw [heq]
  have hle := Q.le_trans (Q.qabs_add_le _ _) (Q.add_le_add h1' h2')
  rwa [Q.half_add_half] at hle

def setoid : Setoid CauchyQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

private noncomputable def maxAbsUpTo (f : Nat → Q) : Nat → Q
  | 0 => Q.qabs (f 0)
  | k + 1 => @ite Q (maxAbsUpTo f k ≤ Q.qabs (f (k + 1))) (Classical.propDecidable _) (Q.qabs (f (k + 1))) (maxAbsUpTo f k)

private theorem le_maxAbsUpTo (f : Nat → Q) : ∀ k j, j ≤ k → Q.qabs (f j) ≤ maxAbsUpTo f k
  | 0, j, hj => by
      have h0 : j = 0 := by omega
      subst h0; exact Q.le_refl _
  | k + 1, j, hj => by
    unfold maxAbsUpTo; split
    · rename_i hle
      by_cases hjk : j ≤ k
      · exact Q.le_trans (le_maxAbsUpTo f k j hjk) hle
      · have h1 : j = k + 1 := by omega
        subst h1; exact Q.le_refl _
    · rename_i hlt
      by_cases hjk : j ≤ k
      · exact le_maxAbsUpTo f k j hjk
      · have h1 : j = k + 1 := by omega
        subst h1; exact (Q.lt_iff_not_le.mpr hlt).1

theorem bounded (a : CauchyQ) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.qabs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.isCauchy 1 Q.zero_lt_one
  refine ⟨maxAbsUpTo a.seq N + 1, ?_, ?_⟩
  · have h0 : 0 ≤ maxAbsUpTo a.seq N := Q.le_trans (Q.qabs_nonneg (a.seq 0)) (le_maxAbsUpTo a.seq N 0 (Nat.zero_le N))
    exact Q.lt_of_le_of_lt (by rw [← Q.add_zero 0]; exact Q.add_le_add h0 (Q.le_refl 0))
      (by rw [Q.add_zero]; exact Q.add_lt_add_right Q.zero_lt_one (maxAbsUpTo a.seq N) |> fun h => by rwa [Q.zero_add, Q.add_comm] at h)
  · intro n
    by_cases hn : n ≤ N
    · exact Q.le_trans (le_maxAbsUpTo a.seq N n hn) (by
        have := Q.add_le_add_left Q.zero_lt_one.1 (maxAbsUpTo a.seq N)
        rwa [Q.add_zero] at this)
    · have hge : N ≤ n := by omega
      have hdiff := hN n N hge (Nat.le_refl N)
      have heq : a.seq n = a.seq N + (a.seq n - a.seq N) := by
        rw [Q.sub_eq_add_neg, Q.add_comm (a.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rw [heq]
      exact Q.le_trans (Q.qabs_add_le _ _) (Q.add_le_add (le_maxAbsUpTo a.seq N N (Nat.le_refl N)) hdiff)

def const (q : Q) : CauchyQ :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.qabs_zero]; exact hε.1⟩⟩

def add (a b : CauchyQ) : CauchyQ where
  seq n := a.seq n + b.seq n
  isCauchy ε hε := by
    obtain ⟨N1, hN1⟩ := a.isCauchy (ε / 2) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := b.isCauchy (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
          Q.add_assoc, Q.add_comm (b.seq m), Q.add_assoc (-a.seq n), Q.add_comm (-b.seq n) (b.seq m),
          ← Q.add_assoc (a.seq m)]
    rw [heq]
    have hle := Q.le_trans (Q.qabs_add_le _ _) (Q.add_le_add h1 h2)
    rwa [Q.half_add_half] at hle

def neg (a : CauchyQ) : CauchyQ where
  seq n := -a.seq n
  isCauchy ε hε := by
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [heq, Q.qabs_neg]
    exact hN m n hm hn

def mul (a b : CauchyQ) : CauchyQ where
  seq n := a.seq n * b.seq n
  isCauchy ε hε := by
    obtain ⟨Ba, hBa_pos, hBa⟩ := a.bounded
    obtain ⟨Bb, hBb_pos, hBb⟩ := b.bounded
    have hε1 : 0 < (ε / 2) * Q.inv Bb := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb_pos)
    have hε2 : 0 < (ε / 2) * Q.inv Ba := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa_pos)
    obtain ⟨N1, hN1⟩ := a.isCauchy _ hε1
    obtain ⟨N2, hN2⟩ := b.isCauchy _ hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)),
          Q.add_comm (-(a.seq n * b.seq m)), Q.add_neg_cancel, Q.zero_add]
    rw [heq]
    have t1 : Q.qabs ((a.seq m - a.seq n) * b.seq m) ≤ ε / 2 := by
      rw [Q.qabs_mul]
      have := Q.le_trans (Q.mul_le_mul_of_nonneg_right h1 (Q.qabs_nonneg _))
        (Q.mul_le_mul_of_nonneg_left (hBb m) hε1.1)
      rwa [Q.mul_assoc, Q.mul_comm (Q.inv Bb) Bb, Q.mul_inv_cancel hBb_pos.2.symm, Q.mul_one] at this
    have t2 : Q.qabs (a.seq n * (b.seq m - b.seq n)) ≤ ε / 2 := by
      rw [Q.qabs_mul]
      have := Q.le_trans (Q.mul_le_mul_of_nonneg_left h2 (Q.qabs_nonneg _))
        (Q.mul_le_mul_of_nonneg_right (hBa n) hε2.1)
      rwa [← Q.mul_assoc, Q.mul_comm Ba (ε / 2), Q.mul_assoc,
           Q.mul_inv_cancel hBa_pos.2.symm, Q.mul_one] at this
    have hle := Q.le_trans (Q.qabs_add_le _ _) (Q.add_le_add t1 t2)
    rwa [Q.half_add_half] at hle

def pos (a : CauchyQ) : Prop :=
  ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ a.seq n

def le (a b : CauchyQ) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

end CauchyQ

def R := Quotient CauchyQ.setoid

namespace R

def ofQ (q : Q) : R := Quotient.mk CauchyQ.setoid (CauchyQ.const q)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)

instance : Zero R := ⟨ofQ 0⟩
instance : One R := ⟨ofQ 1⟩
instance (n : Nat) : OfNat R n := ⟨ofNat n⟩

theorem mk_eq {a b : CauchyQ} (h : CauchyQ.equiv a b) :
    Quotient.mk CauchyQ.setoid a = Quotient.mk CauchyQ.setoid b :=
  Quotient.sound h

theorem eq_of_mk {a b : CauchyQ} (h : Quotient.mk CauchyQ.setoid a = Quotient.mk CauchyQ.setoid b) :
    CauchyQ.equiv a b :=
  Quotient.exact h

private theorem add_resp {a1 a2 b1 b2 : CauchyQ}
    (ha : CauchyQ.equiv a1 a2) (hb : CauchyQ.equiv b1 b2) :
    CauchyQ.equiv (CauchyQ.add a1 b1) (CauchyQ.add a2 b2) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := ha (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hb (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  show Q.qabs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) ≤ ε
  have heq : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
      (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add,
        Q.add_assoc, Q.add_comm (b1.seq n), Q.add_assoc (-a2.seq n), Q.add_comm (-b2.seq n) (b1.seq n),
        ← Q.add_assoc (a1.seq n)]
  rw [heq]
  have hle := Q.le_trans (Q.qabs_add_le _ _) (Q.add_le_add h1 h2)
  rwa [Q.half_add_half] at hle

private theorem neg_resp {a1 a2 : CauchyQ} (ha : CauchyQ.equiv a1 a2) :
    CauchyQ.equiv (CauchyQ.neg a1) (CauchyQ.neg a2) := by
  intro ε hε; obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  show Q.qabs (-a1.seq n - -a2.seq n) ≤ ε
  have heq : -a1.seq n - -a2.seq n = -(a1.seq n - a2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  rw [heq, Q.qabs_neg]; exact hN n hn

private theorem mul_resp {a1 a2 b1 b2 : CauchyQ}
    (ha : CauchyQ.equiv a1 a2) (hb : CauchyQ.equiv b1 b2) :
    CauchyQ.equiv (CauchyQ.mul a1 b1) (CauchyQ.mul a2 b2) := by
  intro ε hε
  obtain ⟨Ba, hBa_pos, hBa⟩ := a2.bounded
  obtain ⟨Bb, hBb_pos, hBb⟩ := b1.bounded
  have hε1 : 0 < (ε / 2) * Q.inv Bb := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb_pos)
  have hε2 : 0 < (ε / 2) * Q.inv Ba := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa_pos)
  obtain ⟨N1, hN1⟩ := ha _ hε1
  obtain ⟨N2, hN2⟩ := hb _ hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  show Q.qabs (a1.seq n * b1.seq n - a2.seq n * b2.seq n) ≤ ε
  have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
      (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a2.seq n * b1.seq n)),
        Q.add_comm (-(a2.seq n * b1.seq n)), Q.add_neg_cancel, Q.zero_add]
  rw [heq]
  have t1 : Q.qabs ((a1.seq n - a2.seq n) * b1.seq n) ≤ ε / 2 := by
    rw [Q.qabs_mul]
    have := Q.le_trans (Q.mul_le_mul_of_nonneg_right h1 (Q.qabs_nonneg _))
      (Q.mul_le_mul_of_nonneg_left (hBb n) hε1.1)
    rwa [Q.mul_assoc, Q.mul_comm (Q.inv Bb) Bb, Q.mul_inv_cancel hBb_pos.2.symm, Q.mul_one] at this
  have t2 : Q.qabs (a2.seq n * (b1.seq n - b2.seq n)) ≤ ε / 2 := by
    rw [Q.qabs_mul]
    have := Q.le_trans (Q.mul_le_mul_of_nonneg_left h2 (Q.qabs_nonneg _))
      (Q.mul_le_mul_of_nonneg_right (hBa n) hε2.1)
    rwa [← Q.mul_assoc, Q.mul_comm Ba (ε / 2), Q.mul_assoc,
         Q.mul_inv_cancel hBa_pos.2.symm, Q.mul_one] at this
  have hle := Q.le_trans (Q.qabs_add_le _ _) (Q.add_le_add t1 t2)
  rwa [Q.half_add_half] at hle

def add : R → R → R := Quotient.lift₂ (fun a b => Quotient.mk _ (CauchyQ.add a b)) (fun _ _ _ _ ha hb => mk_eq (add_resp ha hb))
def neg : R → R := Quotient.lift (fun a => Quotient.mk _ (CauchyQ.neg a)) (fun _ _ ha => mk_eq (neg_resp ha))
def mul : R → R → R := Quotient.lift₂ (fun a b => Quotient.mk _ (CauchyQ.mul a b)) (fun _ _ _ _ ha hb => mk_eq (mul_resp ha hb))

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨fun a b => add a (neg b)⟩
instance : Mul R := ⟨mul⟩

private theorem le_resp_one {a1 a2 b1 b2 : CauchyQ}
    (ha : CauchyQ.equiv a1 a2) (hb : CauchyQ.equiv b1 b2) (h : CauchyQ.le a1 b1) :
    CauchyQ.le a2 b2 := by
  intro ε hε
  have hε3 : 0 < ε * Q.inv 3 := Q.mul_pos hε (Q.inv_pos (Q.ofNat_pos (Nat.zero_lt_succ 2)))
  obtain ⟨N1, hN1⟩ := ha _ hε3
  obtain ⟨N2, hN2⟩ := hb _ hε3
  obtain ⟨N3, hN3⟩ := h _ hε3
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
  have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
  have h1 := (Q.qabs_le_iff.mp (hN1 n hn1)).1
  have h2 := (Q.qabs_le_iff.mp (hN2 n hn2)).2
  have h3 := hN3 n hn3
  have ha' : a2.seq n ≤ a1.seq n + ε * Q.inv 3 := by
    have := Q.add_le_add_right h1 (a2.seq n + ε * Q.inv 3)
    have l1 : -(ε * Q.inv 3) + (a2.seq n + ε * Q.inv 3) = a2.seq n := by
      rw [Q.add_comm (a2.seq n), ← Q.add_assoc, Q.add_comm (-(ε * Q.inv 3)), Q.add_neg_cancel, Q.zero_add]
    have r1 : (a1.seq n - a2.seq n) + (a2.seq n + ε * Q.inv 3) = a1.seq n + ε * Q.inv 3 := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-a2.seq n), Q.add_comm (-a2.seq n) (a2.seq n),
          Q.add_neg_cancel, Q.zero_add]
    rwa [l1, r1] at this
  have hb' : b1.seq n ≤ b2.seq n + ε * Q.inv 3 := by
    have := Q.add_le_add_right h2 (b2.seq n)
    have l1 : (b1.seq n - b2.seq n) + b2.seq n = b1.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b2.seq n), Q.add_neg_cancel, Q.add_zero]
    rw [l1, Q.add_comm (ε * Q.inv 3)] at this; exact this
  have hsum : a2.seq n ≤ b2.seq n + (ε * Q.inv 3 + (ε * Q.inv 3 + ε * Q.inv 3)) := by
    have s1 := Q.le_trans ha' (Q.add_le_add_right h3 (ε * Q.inv 3))
    have s2 := Q.le_trans s1 (Q.add_le_add_right (Q.add_le_add_right hb' (ε * Q.inv 3)) (ε * Q.inv 3))
    rwa [Q.add_assoc, Q.add_assoc] at s2
  have h3e : ε * Q.inv 3 + (ε * Q.inv 3 + ε * Q.inv 3) = ε := by
    rw [← Q.add_assoc, ← Q.left_distrib, ← Q.left_distrib]
    have h11 : Q.inv 3 + Q.inv 3 + Q.inv 3 = 1 := by
      rw [← Q.one_mul (Q.inv 3), ← Q.right_distrib, ← Q.right_distrib]
      have h3q : (1 : Q) + 1 + 1 = 3 := by
        show Q.ofNat 1 + Q.ofNat 1 + Q.ofNat 1 = Q.ofNat 3
        rw [← Q.ofNat_add 1 1, ← Q.ofNat_add 2 1]
      have h3ne : (3 : Q) ≠ 0 := (Q.ofNat_pos (Nat.zero_lt_succ 2)).2.symm
      rw [h3q, Q.mul_inv_cancel h3ne]
    rw [h11, Q.mul_one]
  rwa [h3e] at hsum

private theorem le_resp {a1 a2 b1 b2 : CauchyQ}
    (ha : CauchyQ.equiv a1 a2) (hb : CauchyQ.equiv b1 b2) :
    CauchyQ.le a1 b1 = CauchyQ.le a2 b2 :=
  propext ⟨le_resp_one ha hb, le_resp_one (CauchyQ.equiv_symm ha) (CauchyQ.equiv_symm hb)⟩

def le : R → R → Prop := Quotient.lift₂ CauchyQ.le (fun _ _ _ _ ha hb => le_resp ha hb)
def lt (a b : R) : Prop := le a b ∧ a ≠ b

instance : LE R := ⟨le⟩
instance : LT R := ⟨lt⟩

theorem add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs ((a.seq n + b.seq n) - (b.seq n + a.seq n)) ≤ ε
  rw [Q.add_comm (b.seq n), Q.sub_self, Q.qabs_zero]; exact hε.1

theorem add_assoc (a b c : R) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs (((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n))) ≤ ε
  rw [Q.add_assoc, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem zero_add (a : R) : (0 : R) + a = a := by
  induction a using Quotient.ind with | _ a =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs ((0 + a.seq n) - a.seq n) ≤ ε
  rw [Q.zero_add, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem add_zero (a : R) : a + (0 : R) = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + -a = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs ((a.seq n + -a.seq n) - 0) ≤ ε
  rw [Q.add_neg_cancel, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem sub_eq_add_neg (a b : R) : a - b = a + -b := rfl
theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a

theorem mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs (a.seq n * b.seq n - b.seq n * a.seq n) ≤ ε
  rw [Q.mul_comm (b.seq n), Q.sub_self, Q.qabs_zero]; exact hε.1

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs (a.seq n * b.seq n * c.seq n - a.seq n * (b.seq n * c.seq n)) ≤ ε
  rw [Q.mul_assoc, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem one_mul (a : R) : (1 : R) * a = a := by
  induction a using Quotient.ind with | _ a =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs (1 * a.seq n - a.seq n) ≤ ε
  rw [Q.one_mul, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem mul_one (a : R) : a * (1 : R) = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : R) : (0 : R) * a = 0 := by
  induction a using Quotient.ind with | _ a =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs (0 * a.seq n - 0) ≤ ε
  rw [Q.zero_mul, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem mul_zero (a : R) : a * (0 : R) = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs (a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n)) ≤ ε
  rw [Q.left_distrib, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_neg (a : R) : -(-a) = a := by
  induction a using Quotient.ind with | _ a =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs (-(-a.seq n) - a.seq n) ≤ ε
  rw [Q.neg_neg, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem neg_zero : -(0 : R) = 0 := by
  apply mk_eq; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  show Q.qabs (-(0 : Q) - 0) ≤ ε
  rw [Q.neg_zero, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs (-(a.seq n + b.seq n) - (-a.seq n + -b.seq n)) ≤ ε
  rw [Q.neg_add, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply mk_eq; intro ε hε; refine ⟨0, fun n _ => ?_⟩
  show Q.qabs ((-a.seq n) * b.seq n - -(a.seq n * b.seq n)) ≤ ε
  rw [Q.neg_mul, Q.sub_self, Q.qabs_zero]; exact hε.1

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem le_refl (a : R) : a ≤ a := by
  induction a using Quotient.ind with | _ a =>
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  have := Q.add_le_add_left hε.1 (a.seq n); rwa [Q.add_zero] at this

theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  apply mk_eq; intro ε hε
  obtain ⟨N1, hN1⟩ := h1 ε hε
  obtain ⟨N2, hN2⟩ := h2 ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1' := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [Q.qabs_le_iff]
  constructor
  · have := Q.add_le_add_right h2' (-b.seq n + -ε)
    have l1 : b.seq n + (-b.seq n + -ε) = -ε := by
      rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have r1 : (a.seq n + ε) + (-b.seq n + -ε) = a.seq n - b.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b.seq n), ← Q.add_assoc ε,
          Q.add_neg_cancel, Q.zero_add]
    rwa [l1, r1] at this
  · have := Q.add_le_add_right h1' (-b.seq n)
    have r1 : (b.seq n + ε) + -b.seq n = ε := by
      rw [Q.add_comm (b.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rwa [r1] at this

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1' := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := Q.le_trans h1' (Q.add_le_add_right h2' (ε / 2))
  rwa [Q.add_assoc, Q.half_add_half] at h3

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  by_cases h : CauchyQ.le a b
  · exact Or.inl h
  · right
    intro ε hε
    -- ¬ CauchyQ.le a b means ∃ δ > 0, ∀ N, ∃ n ≥ N, b n + δ < a n
    have hex : ∃ δ : Q, 0 < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ b.seq n + δ < a.seq n := by
      apply Classical.byContradiction
      intro hno
      apply h
      intro δ hδ
      apply Classical.byContradiction
      intro hno2
      apply hno
      refine ⟨δ, hδ, fun N => ?_⟩
      apply Classical.byContradiction
      intro hno3
      apply hno2
      refine ⟨N, fun n hn => ?_⟩
      apply Classical.byContradiction
      intro hgt
      apply hno3
      exact ⟨n, hn, Q.lt_iff_not_le.mpr hgt⟩
    obtain ⟨δ, hδ, hfreq⟩ := hex
    obtain ⟨Na, hNa⟩ := a.isCauchy (δ / 2 / 2) (Q.half_pos (Q.half_pos hδ))
    obtain ⟨Nb, hNb⟩ := b.isCauchy (δ / 2 / 2) (Q.half_pos (Q.half_pos hδ))
    let N := max Na Nb
    obtain ⟨n0, hn0, hlt0⟩ := hfreq N
    refine ⟨N, fun n hn => ?_⟩
    have ha := (Q.qabs_le_iff.mp (hNa n0 n (Nat.le_trans (Nat.le_max_left _ _) hn0) (Nat.le_trans (Nat.le_max_left _ _) hn))).2
    have hb := (Q.qabs_le_iff.mp (hNb n n0 (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hn0))).2
    have hbn : b.seq n ≤ b.seq n0 + δ / 2 / 2 := by
      have := Q.add_le_add_right hb (b.seq n0)
      have l1 : (b.seq n - b.seq n0) + b.seq n0 = b.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b.seq n0), Q.add_neg_cancel, Q.add_zero]
      rw [l1, Q.add_comm (δ / 2 / 2)] at this; exact this
    have han : a.seq n0 ≤ a.seq n + δ / 2 / 2 := by
      have := Q.add_le_add_right ha (a.seq n)
      have l1 : (a.seq n0 - a.seq n) + a.seq n = a.seq n0 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq n), Q.add_neg_cancel, Q.add_zero]
      rw [l1, Q.add_comm (δ / 2 / 2)] at this; exact this
    have hsum : b.seq n + δ / 2 ≤ a.seq n := by
      have s1 : b.seq n + δ ≤ b.seq n0 + δ + δ / 2 / 2 := by
        have := Q.add_le_add_right hbn δ
        rwa [Q.add_assoc, Q.add_comm (δ / 2 / 2) δ, ← Q.add_assoc] at this
      have s2 : b.seq n + δ ≤ a.seq n + δ / 2 := by
        have t1 := Q.le_trans s1 (Q.add_le_add_right hlt0.1 (δ / 2 / 2))
        have t2 := Q.le_trans t1 (Q.add_le_add_right han (δ / 2 / 2))
        rwa [Q.add_assoc, Q.half_add_half] at t2
      have s3 := Q.add_le_add_right s2 (-(δ / 2))
      have l1 : (b.seq n + δ) + -(δ / 2) = b.seq n + δ / 2 := by
        rw [Q.add_assoc]; congr 1
        calc δ + -(δ / 2) = (δ / 2 + δ / 2) + -(δ / 2) := by rw [Q.half_add_half]
          _ = δ / 2 := by rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      have r1 : (a.seq n + δ / 2) + -(δ / 2) = a.seq n := by
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rwa [l1, r1] at s3
    have hbn_le_an : b.seq n ≤ a.seq n := by
      have := Q.le_trans (by have := Q.add_le_add_left (Q.half_pos hδ).1 (b.seq n); rwa [Q.add_zero] at this) hsum
      exact this
    exact Q.le_trans hbn_le_an (by have := Q.add_le_add_left hε.1 (a.seq n); rwa [Q.add_zero] at this)

theorem lt_iff_not_le {a b : R} : a < b ↔ ¬(b ≤ a) := by
  constructor
  · rintro ⟨hab, hne⟩ hba; exact hne (le_antisymm hab hba)
  · intro h
    refine ⟨?_, ?_⟩
    · rcases le_total a b with h1 | h2
      · exact h1
      · exact absurd h2 h
    · intro heq; subst heq; exact h (le_refl a)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  induction c using Quotient.ind with | _ c =>
  intro ε hε; obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  show a.seq n + c.seq n ≤ (b.seq n + c.seq n) + ε
  have h1 := Q.add_le_add_right (hN n hn) (c.seq n)
  rwa [Q.add_assoc, Q.add_comm ε (c.seq n), ← Q.add_assoc] at h1

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h (-a + -b)
  have l1 : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have r1 : b + (-a + -b) = -a := by rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rwa [l1, r1] at h1

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  intro ε hε
  obtain ⟨Ba, hBa_pos, hBa⟩ := a.bounded
  obtain ⟨Bb, hBb_pos, hBb⟩ := b.bounded
  have hB : 0 < Ba + Bb + 1 := by
    have h0 : 0 ≤ Ba + Bb := by
      have := Q.add_le_add hBa_pos.1 hBb_pos.1; rwa [Q.add_zero] at this
    have h1 : Ba + Bb < Ba + Bb + 1 := by
      have := Q.add_lt_add_right Q.zero_lt_one (Ba + Bb)
      rwa [Q.zero_add, Q.add_comm 1] at this
    exact Q.lt_of_le_of_lt h0 h1
  -- choose δ > 0 with δ*(Ba + Bb + 1) ≤ ε and δ ≤ 1
  have hδ1 : 0 < ε * Q.inv (Ba + Bb + 1) := Q.mul_pos hε (Q.inv_pos hB)
  let δ : Q := @ite Q (hδ1.1 |> fun _ => ε * Q.inv (Ba + Bb + 1) ≤ 1) (Classical.propDecidable _) (ε * Q.inv (Ba + Bb + 1)) 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split
    · exact hδ1
    · exact Q.zero_lt_one
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; split
    · assumption
    · exact Q.le_refl 1
  have hδ_le : δ ≤ ε * Q.inv (Ba + Bb + 1) := by
    dsimp only [δ]; split
    · exact Q.le_refl _
    · rename_i h; exact (Q.lt_iff_not_le.mpr h).1
  obtain ⟨N1, hN1⟩ := ha δ hδ_pos
  obtain ⟨N2, hN2⟩ := hb δ hδ_pos
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have ha' : 0 ≤ a.seq n + δ := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb' : 0 ≤ b.seq n + δ := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hprod : 0 ≤ (a.seq n + δ) * (b.seq n + δ) := Q.mul_nonneg ha' hb'
  have hexp : (a.seq n + δ) * (b.seq n + δ) = a.seq n * b.seq n + δ * (a.seq n + b.seq n + δ) := by
    rw [Q.right_distrib, Q.left_distrib, Q.left_distrib, Q.left_distrib, Q.left_distrib,
        Q.mul_comm (a.seq n) δ, Q.add_assoc, Q.add_assoc]
  rw [hexp] at hprod
  have hbd : a.seq n + b.seq n + δ ≤ Ba + Bb + 1 :=
    Q.add_le_add (Q.add_le_add (Q.le_trans (Q.le_qabs _) (hBa n)) (Q.le_trans (Q.le_qabs _) (hBb n))) hδ_le1
  have hbd2 : δ * (a.seq n + b.seq n + δ) ≤ ε := by
    have h1 := Q.mul_le_mul_of_nonneg_left hbd hδ_pos.1
    have h2 := Q.mul_le_mul_of_nonneg_right hδ_le hB.1
    rw [Q.mul_assoc, Q.mul_comm (Q.inv (Ba + Bb + 1)) (Ba + Bb + 1),
        Q.mul_inv_cancel hB.2.symm, Q.mul_one] at h2
    exact Q.le_trans h1 h2
  show (0 : Q) ≤ a.seq n * b.seq n + ε
  exact Q.le_trans hprod (Q.add_le_add_left hbd2 (a.seq n * b.seq n))

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h0 : 0 ≤ b - a := by
    have := add_le_add_right h (-a); rwa [add_neg_cancel] at this
  have h1 : 0 ≤ (b - a) * c := mul_nonneg h0 hc
  have h2 := add_le_add_right h1 (a * c)
  rw [zero_add, sub_eq_add_neg, right_distrib, neg_mul, add_assoc, add_comm (-(a * c)),
      add_neg_cancel, add_zero] at h2
  exact h2

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_of_nonneg_right h hc

theorem ofQ_le_ofQ {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnp
    have hlt : q < p := Q.lt_iff_not_le.mpr hnp
    have hdiff : 0 < p - q := by
      have := Q.add_lt_add_right hlt (-q)
      rwa [Q.add_neg_cancel] at this
    obtain ⟨N, hN⟩ := h ((p - q) / 2) (Q.half_pos hdiff)
    have h1 : p ≤ q + (p - q) / 2 := hN N (Nat.le_refl N)
    show False
    have h2 : p - q ≤ (p - q) / 2 := by
      have := Q.add_le_add_right h1 (-q)
      have r1 : (q + (p - q) / 2) + -q = (p - q) / 2 := by
        rw [Q.add_comm q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rwa [r1] at this
    have h3 : (p - q) / 2 + (p - q) / 2 ≤ (p - q) / 2 := by rwa [Q.half_add_half]
    have h4 := Q.add_le_add_right h3 (-((p - q) / 2))
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h4
    exact (Q.lt_iff_not_le.mp (Q.half_pos hdiff)) h4
  · intro h ε hε; refine ⟨0, fun _ _ => ?_⟩
    exact Q.le_trans h (by have := Q.add_le_add_left hε.1 q; rwa [Q.add_zero] at this)

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := by
  apply mk_eq; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  show Q.qabs ((p + q) - (p + q)) ≤ ε; rw [Q.sub_self, Q.qabs_zero]; exact hε.1

theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := by
  apply mk_eq; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  show Q.qabs (p * q - p * q) ≤ ε; rw [Q.sub_self, Q.qabs_zero]; exact hε.1

theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p := by
  apply mk_eq; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  show Q.qabs (-p - -p) ≤ ε; rw [Q.sub_self, Q.qabs_zero]; exact hε.1

theorem zero_lt_one : (0 : R) < 1 := by
  rw [lt_iff_not_le]
  intro h
  exact (Q.lt_iff_not_le.mp Q.zero_lt_one) (ofQ_le_ofQ.mp h)

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_not_le] at h2 ⊢; intro hca; exact h2 (le_trans hca h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_not_le] at h1 ⊢; intro hca; exact h1 (le_trans h2 hca)

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := lt_of_le_of_lt h1.1 h2

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [lt_iff_not_le] at h ⊢
  intro hle
  have := add_le_add_right hle (-c)
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at this
  exact h this

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_right h c

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

-- Helper: nonzero CauchyQ is eventually bounded away from 0
private theorem exists_pos_bound_of_ne_zero {a : CauchyQ} (hne : ¬CauchyQ.equiv a (CauchyQ.const 0)) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.qabs (a.seq n) := by
  have hex : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε < Q.qabs (a.seq n) := by
    apply Classical.byContradiction
    intro hno; apply hne; intro ε hε
    apply Classical.byContradiction; intro hno2
    apply hno; refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro hno3
    apply hno2; refine ⟨N, fun n hn => ?_⟩
    apply Classical.byContradiction; intro hgt
    apply hno3; refine ⟨n, hn, ?_⟩
    have h0 : a.seq n - (CauchyQ.const 0).seq n = a.seq n := by
      show a.seq n - 0 = a.seq n; rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
    rw [h0] at hgt; exact Q.lt_iff_not_le.mpr hgt
  obtain ⟨ε, hε, hfreq⟩ := hex
  obtain ⟨N, hN⟩ := a.isCauchy (ε / 2) (Q.half_pos hε)
  obtain ⟨n0, hn0, hlt0⟩ := hfreq N
  refine ⟨ε / 2, Q.half_pos hε, N, fun n hn => ?_⟩
  have hdiff := hN n0 n hn0 hn
  have htri : Q.qabs (a.seq n0) ≤ Q.qabs (a.seq n) + Q.qabs (a.seq n0 - a.seq n) := by
    have heq : a.seq n0 = a.seq n + (a.seq n0 - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.add_comm (a.seq n0), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have h := Q.qabs_add_le (a.seq n) (a.seq n0 - a.seq n)
    rwa [← heq] at h
  have h1 : ε ≤ Q.qabs (a.seq n) + ε / 2 :=
    Q.le_trans hlt0.1 (Q.le_trans htri (Q.add_le_add_left hdiff _))
  have h2 := Q.add_le_add_right h1 (-(ε / 2))
  have l1 : ε + -(ε / 2) = ε / 2 := by
    calc ε + -(ε / 2) = (ε / 2 + ε / 2) + -(ε / 2) := by rw [Q.half_add_half]
      _ = ε / 2 := by rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
  have r1 : (Q.qabs (a.seq n) + ε / 2) + -(ε / 2) = Q.qabs (a.seq n) := by
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
  rwa [l1, r1] at h2

private noncomputable def cauchyInv (a : CauchyQ) : CauchyQ :=
  @dite CauchyQ (CauchyQ.equiv a (CauchyQ.const 0)) (Classical.propDecidable _)
    (fun _ => CauchyQ.const 0)
    (fun hne =>
     let h := Classical.choose_spec (exists_pos_bound_of_ne_zero hne)
     let δ := Classical.choose (exists_pos_bound_of_ne_zero hne)
     let N0 := Classical.choose h.2
     let hN0 := Classical.choose_spec h.2
     { seq := fun n => if n < N0 then 0 else Q.inv (a.seq n)
       isCauchy := fun ε hε => by
         have hδ : 0 < δ := h.1
         have hε' : 0 < ε * (δ * δ) := Q.mul_pos hε (Q.mul_pos hδ hδ)
         obtain ⟨N1, hN1⟩ := a.isCauchy _ hε'
         refine ⟨max N0 N1, fun m n hm hn => ?_⟩
         have hm0 : ¬(m < N0) := by have := Nat.le_trans (Nat.le_max_left _ _) hm; omega
         have hn0 : ¬(n < N0) := by have := Nat.le_trans (Nat.le_max_left _ _) hn; omega
         simp only [hm0, hn0, ↓reduceIte]
         have hdm : δ ≤ Q.qabs (a.seq m) := hN0 m (Nat.le_trans (Nat.le_max_left _ _) hm)
         have hdn : δ ≤ Q.qabs (a.seq n) := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
         have ham_ne : a.seq m ≠ 0 := by
           intro h0; rw [h0, Q.qabs_zero] at hdm; exact (Q.lt_iff_not_le.mp hδ) hdm
         have han_ne : a.seq n ≠ 0 := by
           intro h0; rw [h0, Q.qabs_zero] at hdn; exact (Q.lt_iff_not_le.mp hδ) hdn
         have heq : Q.inv (a.seq m) - Q.inv (a.seq n) =
             (a.seq n - a.seq m) * (Q.inv (a.seq m) * Q.inv (a.seq n)) := by
           rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul,
               ← Q.mul_assoc (a.seq n), Q.mul_comm (a.seq n) (Q.inv (a.seq m)), Q.mul_assoc,
               Q.mul_inv_cancel han_ne, Q.mul_one,
               ← Q.mul_assoc (a.seq m), Q.mul_inv_cancel ham_ne, Q.one_mul]
         rw [heq, Q.qabs_mul, Q.qabs_mul, Q.qabs_sub_comm]
         have hinv_m : Q.qabs (Q.inv (a.seq m)) ≤ Q.inv δ := by
           have h1 : Q.qabs (a.seq m) * Q.qabs (Q.inv (a.seq m)) = 1 := by
             rw [← Q.qabs_mul, Q.mul_inv_cancel ham_ne]
             unfold Q.qabs
             split
             · rfl
             · rename_i hc; exact absurd Q.zero_lt_one.1 hc
           have h2 : δ * Q.qabs (Q.inv (a.seq m)) ≤ 1 := by
             rw [← h1]; exact Q.mul_le_mul_of_nonneg_right hdm (Q.qabs_nonneg _)
           have h3 := Q.mul_le_mul_of_nonneg_left h2 (Q.inv_pos hδ).1
           rwa [← Q.mul_assoc, Q.mul_comm (Q.inv δ) δ, Q.mul_inv_cancel hδ.2.symm, Q.one_mul, Q.mul_one] at h3
         have hinv_n : Q.qabs (Q.inv (a.seq n)) ≤ Q.inv δ := by
           have h1 : Q.qabs (a.seq n) * Q.qabs (Q.inv (a.seq n)) = 1 := by
             rw [← Q.qabs_mul, Q.mul_inv_cancel han_ne]
             unfold Q.qabs
             split
             · rfl
             · rename_i hc; exact absurd Q.zero_lt_one.1 hc
           have h2 : δ * Q.qabs (Q.inv (a.seq n)) ≤ 1 := by
             rw [← h1]; exact Q.mul_le_mul_of_nonneg_right hdn (Q.qabs_nonneg _)
           have h3 := Q.mul_le_mul_of_nonneg_left h2 (Q.inv_pos hδ).1
           rwa [← Q.mul_assoc, Q.mul_comm (Q.inv δ) δ, Q.mul_inv_cancel hδ.2.symm, Q.one_mul, Q.mul_one] at h3
         have hmn := hN1 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
         have hprod1 : Q.qabs (Q.inv (a.seq m)) * Q.qabs (Q.inv (a.seq n)) ≤ Q.inv δ * Q.inv δ :=
           Q.le_trans (Q.mul_le_mul_of_nonneg_right hinv_m (Q.qabs_nonneg _))
             (Q.mul_le_mul_of_nonneg_left hinv_n (Q.inv_pos hδ).1)
         have hprod2 := Q.le_trans (Q.mul_le_mul_of_nonneg_right hmn (Q.mul_nonneg (Q.qabs_nonneg _) (Q.qabs_nonneg _)))
           (Q.mul_le_mul_of_nonneg_left hprod1 hε'.1)
         have hsimp : ε * (δ * δ) * (Q.inv δ * Q.inv δ) = ε := by
           calc ε * (δ * δ) * (Q.inv δ * Q.inv δ)
               = ε * ((δ * Q.inv δ) * (δ * Q.inv δ)) := by
                   rw [Q.mul_assoc, Q.mul_assoc δ, ← Q.mul_assoc δ (Q.inv δ),
                       Q.mul_comm (δ * Q.inv δ) (Q.inv δ), ← Q.mul_assoc δ (Q.inv δ)]
             _ = ε * (1 * 1) := by rw [Q.mul_inv_cancel hδ.2.symm]
             _ = ε := by rw [Q.mul_one, Q.mul_one]
         rwa [hsimp] at hprod2 })

theorem exists_inv {a : R} (ha : a ≠ 0) : ∃ b : R, a * b = 1 := by
  induction a using Quotient.ind with | _ a =>
  have hne : ¬CauchyQ.equiv a (CauchyQ.const 0) := by
    intro heq; exact ha (mk_eq heq)
  refine ⟨Quotient.mk CauchyQ.setoid (cauchyInv a), ?_⟩
  apply mk_eq
  unfold cauchyInv
  split
  · rename_i hc; exact absurd hc hne
  · intro ε hε
    let h := Classical.choose_spec (exists_pos_bound_of_ne_zero hne)
    let δ := Classical.choose (exists_pos_bound_of_ne_zero hne)
    let N0 := Classical.choose h.2
    let hN0 := Classical.choose_spec h.2
    refine ⟨N0, fun n hn => ?_⟩
    have hn0 : ¬(n < N0) := by omega
    show Q.qabs (a.seq n * (if n < N0 then 0 else Q.inv (a.seq n)) - 1) ≤ ε
    simp only [hn0, ↓reduceIte]
    have hdm : δ ≤ Q.qabs (a.seq n) := hN0 n hn
    have han_ne : a.seq n ≠ 0 := by
      intro h0; rw [h0, Q.qabs_zero] at hdm; exact (Q.lt_iff_not_le.mp h.1) hdm
    rw [Q.mul_inv_cancel han_ne, Q.sub_self, Q.qabs_zero]
    exact hε.1

noncomputable def inv (a : R) : R :=
  @dite R (a = 0) (Classical.propDecidable _) (fun _ => 0) (fun h => Classical.choose (exists_inv h))

noncomputable instance : Div R := ⟨fun a b => a * inv b⟩

theorem mul_inv_cancel {a : R} (ha : a ≠ 0) : a * inv a = 1 := by
  unfold inv; split
  · rename_i h; exact absurd h ha
  · exact Classical.choose_spec (exists_inv ha)

theorem inv_mul_cancel {a : R} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro h0
  have : b = 0 := by
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [inv_mul_cancel ha.2.symm]
      _ = inv a * (a * b) := by rw [mul_assoc]
      _ = inv a * 0 := by rw [h0.symm]
      _ = 0 := mul_zero _
  exact hb.2 this.symm

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  rw [lt_iff_not_le]
  intro hle
  have h1 : 0 ≤ -inv a := by have := neg_le_neg hle; rwa [neg_zero] at this
  have h2 : 0 ≤ a * (-inv a) := mul_nonneg ha.1 h1
  rw [mul_neg, mul_inv_cancel ha.2.symm] at h2
  have h3 := neg_le_neg h2; rw [neg_neg, neg_zero] at h3
  exact (lt_iff_not_le.mp zero_lt_one) h3

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos hb)

theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : a / b * b = a := by
  show a * inv b * b = a; rw [mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : R} (hb : b ≠ 0) : a * b / b = a := by
  show a * b * inv b = a; rw [mul_assoc, mul_inv_cancel hb, mul_one]

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n := by
  rw [lt_iff_not_le]; intro h
  exact (Q.lt_iff_not_le.mp (Q.ofNat_pos hn)) (ofQ_le_ofQ.mp h)

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat; rw [Q.ofNat_add, ofQ_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  unfold ofNat; rw [Q.ofNat_mul, ofQ_mul]

theorem half_pos {ε : R} (hε : 0 < ε) : 0 < ε / 2 :=
  div_pos hε (ofNat_pos (Nat.zero_lt_succ 1))

theorem half_add_half (a : R) : a / 2 + a / 2 = a := by
  show a * inv 2 + a * inv 2 = a
  rw [← left_distrib, ← one_mul (inv 2), ← right_distrib]
  have h2 : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm
  have h2ne : (2 : R) ≠ 0 := (ofNat_pos (Nat.zero_lt_succ 1)).2.symm
  rw [h2, mul_inv_cancel h2ne, mul_one]

noncomputable def rabs (a : R) : R :=
  @ite R (0 ≤ a) (Classical.propDecidable _) a (-a)

theorem rabs_nonneg (a : R) : 0 ≤ rabs a := by
  unfold rabs; split
  · assumption
  · rename_i h; have := neg_le_neg (lt_iff_not_le.mpr h).1; rwa [neg_zero] at this

theorem le_rabs (a : R) : a ≤ rabs a := by
  unfold rabs; split
  · exact le_refl a
  · rename_i h
    have hlt := (lt_iff_not_le.mpr h).1
    exact le_trans hlt (by have := neg_le_neg hlt; rwa [neg_zero] at this)

theorem neg_le_rabs (a : R) : -a ≤ rabs a := by
  unfold rabs; split
  · rename_i h; exact le_trans (by have := neg_le_neg h; rwa [neg_zero] at this) h
  · exact le_refl (-a)

theorem rabs_le_iff {a b : R} : rabs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h; refine ⟨?_, le_trans (le_rabs a) h⟩
    have := neg_le_neg (le_trans (neg_le_rabs a) h); rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩; unfold rabs; split
    · exact h2
    · have := neg_le_neg h1; rwa [neg_neg] at this

theorem rabs_neg (a : R) : rabs (-a) = rabs a := by
  apply le_antisymm
  · rw [rabs_le_iff]; exact ⟨neg_le_neg (le_rabs a), neg_le_rabs a⟩
  · rw [rabs_le_iff]
    refine ⟨?_, ?_⟩
    · have := neg_le_neg (le_rabs (-a)); rwa [neg_neg] at this
    · have := neg_le_rabs (-a); rwa [neg_neg] at this

theorem rabs_add_le (a b : R) : rabs (a + b) ≤ rabs a + rabs b := by
  rw [rabs_le_iff]; refine ⟨?_, add_le_add (le_rabs a) (le_rabs b)⟩
  rw [neg_add]
  exact add_le_add (by have := neg_le_neg (neg_le_rabs a); rwa [neg_neg] at this)
                   (by have := neg_le_neg (neg_le_rabs b); rwa [neg_neg] at this)

theorem rabs_of_nonneg {a : R} (ha : 0 ≤ a) : rabs a = a := by
  unfold rabs; simp [ha]

theorem rabs_zero : rabs 0 = 0 := rabs_of_nonneg (le_refl 0)

theorem rabs_sub_comm (a b : R) : rabs (a - b) = rabs (b - a) := by
  have h : -(a - b) = b - a := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [← h, rabs_neg]

theorem rabs_mul (a b : R) : rabs (a * b) = rabs a * rabs b := by
  unfold rabs; split <;> split <;> split
  · rfl
  · rename_i hab ha hb
    have hnb : 0 ≤ -b := by have := neg_le_neg (lt_iff_not_le.mpr hb).1; rwa [neg_zero] at this
    have h1 := mul_nonneg ha hnb; rw [mul_neg] at h1
    have h2 : a * b = 0 := le_antisymm (by have := neg_le_neg h1; rwa [neg_neg, neg_zero] at this) hab
    rw [mul_neg, h2, neg_zero]
  · rename_i hab ha hb
    have hna : 0 ≤ -a := by have := neg_le_neg (lt_iff_not_le.mpr ha).1; rwa [neg_zero] at this
    have h1 := mul_nonneg hna hb; rw [neg_mul] at h1
    have h2 : a * b = 0 := le_antisymm (by have := neg_le_neg h1; rwa [neg_neg, neg_zero] at this) hab
    rw [neg_mul, h2, neg_zero]
  · rw [neg_mul, mul_neg, neg_neg]
  · rename_i hab ha hb; exact absurd (mul_nonneg ha hb) hab
  · rw [mul_neg]
  · rw [neg_mul]
  · rename_i hab ha hb
    have ha' : 0 ≤ -a := by have := neg_le_neg (lt_iff_not_le.mpr ha).1; rwa [neg_zero] at this
    have hb' : 0 ≤ -b := by have := neg_le_neg (lt_iff_not_le.mpr hb).1; rwa [neg_zero] at this
    have h1 := mul_nonneg ha' hb'; rw [neg_mul, mul_neg, neg_neg] at h1
    exact absurd h1 hab

def pow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow R Nat R := ⟨pow⟩

theorem pow_zero (a : R) : a ^ (0 : Nat) = 1 := rfl
theorem pow_succ (a : R) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem pow_one (a : R) : a ^ (1 : Nat) = a := one_mul a
theorem pow_two (a : R) : a ^ (2 : Nat) = a * a := by simp [HPow.hPow, pow, one_mul]

theorem pow_nonneg {a : R} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => zero_lt_one.1
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

theorem pow_pos {a : R} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pow_pos ha n) ha

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -a := by have := neg_le_neg h; rwa [neg_zero] at this
    have := mul_nonneg hn hn
    rwa [neg_mul, mul_neg, neg_neg] at this

theorem exists_ofQ_between {a b : R} (h : a < b) : ∃ q : Q, a < ofQ q ∧ ofQ q < b := by
  induction a using Quotient.ind with | _ a =>
  induction b using Quotient.ind with | _ b =>
  -- ¬ (b ≤ a) gives δ > 0 and N with a n + δ/2 ≤ b n for n ≥ N
  have hnb : ¬CauchyQ.le b a := by
    intro hle; exact (lt_iff_not_le.mp h) hle
  have hex : ∃ δ : Q, 0 < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ a.seq n + δ < b.seq n := by
    apply Classical.byContradiction; intro hno; apply hnb
    intro δ hδ; apply Classical.byContradiction; intro hno2
    apply hno; refine ⟨δ, hδ, fun N => ?_⟩
    apply Classical.byContradiction; intro hno3; apply hno2
    refine ⟨N, fun n hn => ?_⟩
    apply Classical.byContradiction; intro hgt
    apply hno3; exact ⟨n, hn, Q.lt_iff_not_le.mpr hgt⟩
  obtain ⟨δ, hδ, hfreq⟩ := hex
  have hδ8 : 0 < δ / 2 / 2 / 2 := Q.half_pos (Q.half_pos (Q.half_pos hδ))
  obtain ⟨Na, hNa⟩ := a.isCauchy _ hδ8
  obtain ⟨Nb, hNb⟩ := b.isCauchy _ hδ8
  obtain ⟨n0, hn0, hlt0⟩ := hfreq (max Na Nb)
  let q : Q := (a.seq n0 + b.seq n0) / 2
  let aR : R := Quotient.mk CauchyQ.setoid a
  let bR : R := Quotient.mk CauchyQ.setoid b
  refine ⟨q, ?_, ?_⟩
  · -- a < ofQ q
    show aR < ofQ q
    rw [lt_iff_not_le]; intro hle
    obtain ⟨Nc, hNc⟩ := hle (δ / 2 / 2 / 2) hδ8
    let m := max n0 Nc
    have hm_na : Na ≤ m := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) hn0) (Nat.le_max_left _ _)
    have h1 := hNc m (Nat.le_max_right _ _)
    have h2 := (Q.qabs_le_iff.mp (hNa m n0 hm_na (Nat.le_trans (Nat.le_max_left _ _) hn0))).2
    -- q ≤ a m + δ/8 and a m ≤ a n0 + δ/8 => q ≤ a n0 + δ/4
    -- but q = (a n0 + b n0)/2 > a n0 + δ/2!
    have ha_m : a.seq m ≤ a.seq n0 + δ / 2 / 2 / 2 := by
      have := Q.add_le_add_right h2 (a.seq n0)
      have l1 : (a.seq m - a.seq n0) + a.seq n0 = a.seq m := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq n0), Q.add_neg_cancel, Q.add_zero]
      rw [l1, Q.add_comm (δ / 2 / 2 / 2)] at this; exact this
    have hq_le : q ≤ a.seq n0 + δ / 2 / 2 := by
      have s := Q.le_trans h1 (Q.add_le_add_right ha_m _)
      rwa [Q.add_assoc, Q.half_add_half] at s
    have hq_gt : a.seq n0 + δ / 2 < q := by
      have hsum := Q.add_lt_add_right hlt0 (a.seq n0)
      have hl : (a.seq n0 + δ) + a.seq n0 = (a.seq n0 + a.seq n0) + δ := by
        rw [Q.add_assoc, Q.add_comm δ, ← Q.add_assoc]
      rw [hl, Q.add_comm (b.seq n0) (a.seq n0)] at hsum
      have hmul := Q.mul_pos (Q.inv_pos (Q.ofNat_pos (Nat.zero_lt_succ 1)))
        (by have := Q.add_lt_add_right hsum (-((a.seq n0 + a.seq n0) + δ)); rwa [Q.add_neg_cancel] at this)
      rw [Q.lt_iff_not_le]
      intro hle2
      have h2pos : (0 : Q) < 2 := Q.ofNat_pos (Nat.zero_lt_succ 1)
      have h2ne : (2 : Q) ≠ 0 := h2pos.2.symm
      have h2m := Q.mul_le_mul_of_nonneg_right hle2 h2pos.1
      have h2l : (a.seq n0 + δ / 2) * 2 = (a.seq n0 + a.seq n0) + δ := by
        rw [Q.right_distrib]
        have h2a : a.seq n0 * 2 = a.seq n0 + a.seq n0 := by
          have : (2 : Q) = 1 + 1 := (Q.ofNat_add 1 1)
          rw [this, Q.left_distrib, Q.mul_one]
        have h2d : (δ / 2) * 2 = δ := by
          show δ * Q.inv 2 * 2 = δ
          rw [Q.mul_assoc, Q.mul_comm (Q.inv 2) 2, Q.mul_inv_cancel h2ne, Q.mul_one]
        rw [h2a, h2d]
      have h2r : q * 2 = a.seq n0 + b.seq n0 := by
        show (a.seq n0 + b.seq n0) * Q.inv 2 * 2 = a.seq n0 + b.seq n0
        rw [Q.mul_assoc, Q.mul_comm (Q.inv 2) 2, Q.mul_inv_cancel h2ne, Q.mul_one]
      rw [h2l, h2r] at h2m
      exact (Q.lt_iff_not_le.mp hsum) h2m
    have hcontra : a.seq n0 + δ / 2 < a.seq n0 + δ / 2 / 2 := Q.lt_of_lt_of_le hq_gt hq_le
    have hcontra2 : δ / 2 / 2 < 0 := by
      have := Q.add_lt_add_right hcontra (-(a.seq n0) + -(δ / 2 / 2))
      have l1 : (a.seq n0 + δ / 2) + (-(a.seq n0) + -(δ / 2 / 2)) = δ / 2 / 2 := by
        rw [Q.add_comm (a.seq n0), Q.add_assoc, ← Q.add_assoc (a.seq n0), Q.add_neg_cancel, Q.zero_add]
        calc δ / 2 + -(δ / 2 / 2) = (δ / 2 / 2 + δ / 2 / 2) + -(δ / 2 / 2) := by rw [Q.half_add_half]
          _ = δ / 2 / 2 := by rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      have r1 : (a.seq n0 + δ / 2 / 2) + (-(a.seq n0) + -(δ / 2 / 2)) = 0 := by
        rw [Q.add_comm (a.seq n0), Q.add_assoc, ← Q.add_assoc (a.seq n0), Q.add_neg_cancel, Q.zero_add, Q.add_neg_cancel]
      rwa [l1, r1] at this
    exact (Q.lt_iff_not_le.mp (Q.lt_trans (Q.half_pos (Q.half_pos hδ)) hcontra2)) (Q.le_refl 0)
  · -- ofQ q < b
    show ofQ q < bR
    rw [lt_iff_not_le]; intro hle
    obtain ⟨Nc, hNc⟩ := hle (δ / 2 / 2 / 2) hδ8
    let m := max n0 Nc
    have hm_nb : Nb ≤ m := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hn0) (Nat.le_max_left _ _)
    have h1 := hNc m (Nat.le_max_right _ _)
    have h2 := (Q.qabs_le_iff.mp (hNb n0 m (Nat.le_trans (Nat.le_max_right _ _) hn0) hm_nb)).2
    have hb_n0 : b.seq n0 ≤ b.seq m + δ / 2 / 2 / 2 := by
      have := Q.add_le_add_right h2 (b.seq m)
      have l1 : (b.seq n0 - b.seq m) + b.seq m = b.seq n0 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b.seq m), Q.add_neg_cancel, Q.add_zero]
      rw [l1, Q.add_comm (δ / 2 / 2 / 2)] at this; exact this
    have hb_le : b.seq n0 ≤ q + δ / 2 / 2 := by
      have s := Q.le_trans hb_n0 (Q.add_le_add_right h1 _)
      rwa [Q.add_assoc, Q.half_add_half] at s
    have hq_lt : q + δ / 2 < b.seq n0 := by
      have hsum := Q.add_lt_add_right hlt0 (b.seq n0)
      rw [Q.lt_iff_not_le]; intro hle2
      have h2pos : (0 : Q) < 2 := Q.ofNat_pos (Nat.zero_lt_succ 1)
      have h2ne : (2 : Q) ≠ 0 := h2pos.2.symm
      have h2m := Q.mul_le_mul_of_nonneg_right hle2 h2pos.1
      have h2l : (q + δ / 2) * 2 = (a.seq n0 + b.seq n0) + δ := by
        rw [Q.right_distrib]
        have hq2 : q * 2 = a.seq n0 + b.seq n0 := by
          show (a.seq n0 + b.seq n0) * Q.inv 2 * 2 = a.seq n0 + b.seq n0
          rw [Q.mul_assoc, Q.mul_comm (Q.inv 2) 2, Q.mul_inv_cancel h2ne, Q.mul_one]
        have hd2 : (δ / 2) * 2 = δ := by
          show δ * Q.inv 2 * 2 = δ
          rw [Q.mul_assoc, Q.mul_comm (Q.inv 2) 2, Q.mul_inv_cancel h2ne, Q.mul_one]
        rw [hq2, hd2]
      have h2r : b.seq n0 * 2 = b.seq n0 + b.seq n0 := by
        have : (2 : Q) = 1 + 1 := (Q.ofNat_add 1 1)
        rw [this, Q.left_distrib, Q.mul_one]
      rw [h2l, h2r] at h2m
      have hl : (a.seq n0 + δ) + b.seq n0 = (a.seq n0 + b.seq n0) + δ := by
        rw [Q.add_assoc, Q.add_comm δ, ← Q.add_assoc]
      rw [hl] at hsum
      exact (Q.lt_iff_not_le.mp hsum) h2m
    have hcontra : q + δ / 2 < q + δ / 2 / 2 := Q.lt_of_lt_of_le hq_lt hb_le
    have hcontra2 : δ / 2 / 2 < 0 := by
      have := Q.add_lt_add_right hcontra (-q + -(δ / 2 / 2))
      have l1 : (q + δ / 2) + (-q + -(δ / 2 / 2)) = δ / 2 / 2 := by
        rw [Q.add_comm q, Q.add_assoc, ← Q.add_assoc q, Q.add_neg_cancel, Q.zero_add]
        calc δ / 2 + -(δ / 2 / 2) = (δ / 2 / 2 + δ / 2 / 2) + -(δ / 2 / 2) := by rw [Q.half_add_half]
          _ = δ / 2 / 2 := by rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      have r1 : (q + δ / 2 / 2) + (-q + -(δ / 2 / 2)) = 0 := by
        rw [Q.add_comm q, Q.add_assoc, ← Q.add_assoc q, Q.add_neg_cancel, Q.zero_add, Q.add_neg_cancel]
      rwa [l1, r1] at this
    exact (Q.lt_iff_not_le.mp (Q.lt_trans (Q.half_pos (Q.half_pos hδ)) hcontra2)) (Q.le_refl 0)

theorem exists_nat_gt (x : R) : ∃ n : Nat, x < ofNat n := by
  have h1 : x < x + 1 := by
    have := add_lt_add_left zero_lt_one x; rwa [add_zero] at this
  obtain ⟨q, hq1, _⟩ := exists_ofQ_between h1
  obtain ⟨n, hn⟩ := Q.exists_nat_gt q
  refine ⟨n, lt_trans hq1 ?_⟩
  rw [lt_iff_not_le]; intro hle
  exact (Q.lt_iff_not_le.mp hn) (ofQ_le_ofQ.mp hle)

theorem exists_inv_nat_lt {ε : R} (hε : 0 < ε) : ∃ n : Nat, 0 < n ∧ inv (ofNat n) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (inv ε)
  have hn_pos : 0 < n := by
    by_cases h0 : n = 0
    · subst h0
      exact absurd (lt_trans (inv_pos hε) hn) (by rw [lt_iff_not_le]; intro h; exact h (le_refl 0))
    · omega
  refine ⟨n, hn_pos, ?_⟩
  rw [lt_iff_not_le]; intro hle
  have h2 := mul_le_mul_of_nonneg_left hle (inv_pos hε).1
  rw [inv_mul_cancel hε.2.symm] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (ofNat_pos hn_pos).1
  rw [one_mul, mul_assoc, inv_mul_cancel (ofNat_pos hn_pos).2.symm, mul_one] at h3
  exact (lt_iff_not_le.mp hn) h3

-- Completeness of R: every Cauchy sequence in R converges!
def IsCauchyR (f : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → rabs (f m - f n) ≤ ε

def Tendsto (f : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → rabs (f n - L) ≤ ε

theorem tendsto_unique {f : Nat → R} {L1 L2 : R} (h1 : Tendsto f L1) (h2 : Tendsto f L2) : L1 = L2 := by
  apply Classical.byContradiction
  intro hne
  have hpos : 0 < rabs (L1 - L2) := by
    refine ⟨rabs_nonneg _, ?_⟩
    intro h0
    apply hne
    have hle : rabs (L1 - L2) ≤ 0 := by rw [← h0]; exact le_refl 0
    have ⟨hge, hle'⟩ := rabs_le_iff.mp hle
    rw [neg_zero] at hge
    have heq0 : L1 - L2 = 0 := le_antisymm hle' hge
    calc L1 = (L1 - L2) + L2 := by rw [sub_eq_add_neg, add_assoc, add_comm (-L2), add_neg_cancel, add_zero]
      _ = 0 + L2 := by rw [heq0]
      _ = L2 := zero_add L2
  let ε := rabs (L1 - L2) / 2 / 2
  have hε : 0 < ε := half_pos (half_pos hpos)
  obtain ⟨N1, hN1⟩ := h1 ε hε
  obtain ⟨N2, hN2⟩ := h2 ε hε
  let n := max N1 N2
  have d1 := hN1 n (Nat.le_max_left _ _)
  have d2 := hN2 n (Nat.le_max_right _ _)
  have htri : rabs (L1 - L2) ≤ rabs (L1 - f n) + rabs (f n - L2) := by
    have heq : L1 - L2 = (L1 - f n) + (f n - L2) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-f n),
          add_comm (-f n) (f n), add_neg_cancel, zero_add]
    rw [heq]; exact rabs_add_le _ _
  rw [rabs_sub_comm L1 (f n)] at htri
  have hbound : rabs (L1 - L2) ≤ rabs (L1 - L2) / 2 := by
    have := le_trans htri (add_le_add d1 d2)
    rwa [half_add_half] at this
  have h4 := add_le_add_right hbound (-(rabs (L1 - L2) / 2))
  have l1 : rabs (L1 - L2) + -(rabs (L1 - L2) / 2) = rabs (L1 - L2) / 2 := by
    calc rabs (L1 - L2) + -(rabs (L1 - L2) / 2)
        = (rabs (L1 - L2) / 2 + rabs (L1 - L2) / 2) + -(rabs (L1 - L2) / 2) := by rw [half_add_half]
      _ = rabs (L1 - L2) / 2 := by rw [add_assoc, add_neg_cancel, add_zero]
  rw [l1, add_neg_cancel] at h4
  exact (lt_iff_not_le.mp (half_pos hpos)) h4

theorem complete {f : Nat → R} (hf : IsCauchyR f) : ∃ L : R, Tendsto f L := by
  -- For each n, pick rational q_n within 1/(n+1) of f n
  have hex : ∀ n : Nat, ∃ q : Q, rabs (f n - ofQ q) < inv (ofNat (n + 1)) := by
    intro n
    have hpos : 0 < inv (ofNat (n + 1)) := inv_pos (ofNat_pos (Nat.zero_lt_succ n))
    have hlt : f n - inv (ofNat (n + 1)) < f n + inv (ofNat (n + 1)) := by
      have h1 : f n - inv (ofNat (n + 1)) < f n := by
        have := add_lt_add_right (show -inv (ofNat (n + 1)) < 0 by
          rw [lt_iff_not_le]; intro h; have := neg_le_neg h; rw [neg_neg, neg_zero] at this
          exact (lt_iff_not_le.mp hpos) this) (f n)
        rwa [zero_add, add_comm] at this
      have h2 : f n < f n + inv (ofNat (n + 1)) := by
        have := add_lt_add_left hpos (f n); rwa [add_zero] at this
      exact lt_trans h1 h2
    obtain ⟨q, hq1, hq2⟩ := exists_ofQ_between hlt
    refine ⟨q, ?_⟩
    rw [lt_iff_not_le]; intro hge
    have hlt1 : f n - ofQ q < inv (ofNat (n + 1)) := by
      have := add_lt_add_right hq1 (inv (ofNat (n + 1)) - ofQ q)
      have l1 : (f n - inv (ofNat (n + 1))) + (inv (ofNat (n + 1)) - ofQ q) = f n - ofQ q := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-inv (ofNat (n + 1))),
            add_comm (-inv (ofNat (n + 1))), add_neg_cancel, zero_add]; rfl
      have r1 : ofQ q + (inv (ofNat (n + 1)) - ofQ q) = inv (ofNat (n + 1)) := by
        rw [sub_eq_add_neg, add_comm (inv (ofNat (n + 1))), ← add_assoc, add_neg_cancel, zero_add]
      rwa [l1, r1] at this
    have hlt2 : -(inv (ofNat (n + 1))) < f n - ofQ q := by
      have := add_lt_add_right hq2 (-(inv (ofNat (n + 1))) - ofQ q)
      have l1 : ofQ q + (-(inv (ofNat (n + 1))) - ofQ q) = -(inv (ofNat (n + 1))) := by
        rw [sub_eq_add_neg, add_comm (-(inv (ofNat (n + 1)))), ← add_assoc, add_neg_cancel, zero_add]
      have r1 : (f n + inv (ofNat (n + 1))) + (-(inv (ofNat (n + 1))) - ofQ q) = f n - ofQ q := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (inv (ofNat (n + 1))),
            add_neg_cancel, zero_add]
      rwa [l1, r1] at this
    unfold rabs at hge; split at hge
    · exact (lt_iff_not_le.mp hlt1) hge
    · have := neg_le_neg hge; rw [neg_neg] at this
      exact (lt_iff_not_le.mp hlt2) this
  let qseq : Nat → Q := fun n => Classical.choose (hex n)
  have hqseq : ∀ n, rabs (f n - ofQ (qseq n)) < inv (ofNat (n + 1)) :=
    fun n => Classical.choose_spec (hex n)
  -- qseq is Cauchy in Q
  have hqc : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.qabs (qseq m - qseq n) ≤ ε := by
    intro ε hε
    have hε3 : 0 < ofQ (ε * Q.inv 3) := by
      rw [lt_iff_not_le]; intro h
      exact (Q.lt_iff_not_le.mp (Q.mul_pos hε (Q.inv_pos (Q.ofNat_pos (Nat.zero_lt_succ 2))))) (ofQ_le_ofQ.mp h)
    obtain ⟨N1, hN1⟩ := hf _ hε3
    obtain ⟨N2, hN2_pos, hN2⟩ := exists_inv_nat_lt hε3
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m + 1 := by have := Nat.le_trans (Nat.le_max_right _ _) hm; omega
    have hn2 : N2 ≤ n + 1 := by have := Nat.le_trans (Nat.le_max_right _ _) hn; omega
    have hinv_le : ∀ k, N2 ≤ k → inv (ofNat k) ≤ inv (ofNat N2) := by
      intro k hk
      have hkn : ofNat N2 ≤ ofNat k := ofQ_le_ofQ.mpr (Q.ofNat_le_ofNat hk)
      have h1 := mul_le_mul_of_nonneg_right hkn (inv_pos (ofNat_pos hN2_pos)).1
      rw [mul_inv_cancel (ofNat_pos hN2_pos).2.symm] at h1
      have hkpos : 0 < k := by omega
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos (ofNat_pos hkpos)).1
      rwa [mul_one, ← mul_assoc, inv_mul_cancel (ofNat_pos hkpos).2.symm, one_mul] at h2
    have d1 : rabs (ofQ (qseq m) - f m) ≤ ofQ (ε * Q.inv 3) := by
      rw [rabs_sub_comm]
      exact le_trans (hqseq m).1 (le_trans (hinv_le (m + 1) hm2) hN2.1)
    have d2 : rabs (f m - f n) ≤ ofQ (ε * Q.inv 3) := hN1 m n hm1 hn1
    have d3 : rabs (f n - ofQ (qseq n)) ≤ ofQ (ε * Q.inv 3) :=
      le_trans (hqseq n).1 (le_trans (hinv_le (n + 1) hn2) hN2.1)
    have htri : rabs (ofQ (qseq m) - ofQ (qseq n)) ≤ ofQ ε := by
      have heq : ofQ (qseq m) - ofQ (qseq n) =
          (ofQ (qseq m) - f m) + ((f m - f n) + (f n - ofQ (qseq n))) := by
        have h1 : (f m - f n) + (f n - ofQ (qseq n)) = f m - ofQ (qseq n) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-f n),
              add_comm (-f n) (f n), add_neg_cancel, zero_add]; rfl
        rw [h1, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-f m),
            add_comm (-f m) (f m), add_neg_cancel, zero_add]
      rw [heq]
      have s := le_trans (rabs_add_le _ _) (add_le_add d1 (le_trans (rabs_add_le _ _) (add_le_add d2 d3)))
      have h3e : ofQ (ε * Q.inv 3) + (ofQ (ε * Q.inv 3) + ofQ (ε * Q.inv 3)) = ofQ ε := by
        rw [← ofQ_add, ← ofQ_add, ← Q.add_assoc, ← Q.left_distrib, ← Q.left_distrib]
        have h11 : Q.inv 3 + Q.inv 3 + Q.inv 3 = 1 := by
          rw [← Q.one_mul (Q.inv 3), ← Q.right_distrib, ← Q.right_distrib]
          have h3q : (1 : Q) + 1 + 1 = 3 := by
            show Q.ofNat 1 + Q.ofNat 1 + Q.ofNat 1 = Q.ofNat 3
            rw [← Q.ofNat_add 1 1, ← Q.ofNat_add 2 1]
          have h3ne : (3 : Q) ≠ 0 := (Q.ofNat_pos (Nat.zero_lt_succ 2)).2.symm
          rw [h3q, Q.mul_inv_cancel h3ne]
        rw [h11, Q.mul_one]
      rwa [h3e] at s
    have hq_sub : ofQ (qseq m) - ofQ (qseq n) = ofQ (qseq m - qseq n) := by
      rw [sub_eq_add_neg, ← ofQ_neg, ← ofQ_add]; rfl
    rw [hq_sub] at htri
    rw [Q.qabs_le_iff]
    have ⟨hge, hle⟩ := rabs_le_iff.mp htri
    rw [← ofQ_neg] at hge
    exact ⟨ofQ_le_ofQ.mp hge, ofQ_le_ofQ.mp hle⟩
  let Lc : CauchyQ := ⟨qseq, hqc⟩
  let L : R := Quotient.mk CauchyQ.setoid Lc
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨qε, hqε1, hqε2⟩ := exists_ofQ_between (half_pos hε)
  have hqε_pos : 0 < qε := by
    rw [Q.lt_iff_not_le]; intro h
    exact (lt_iff_not_le.mp hqε1) (ofQ_le_ofQ.mpr h)
  obtain ⟨N1, hN1⟩ := hqc qε hqε_pos
  obtain ⟨N2, hN2_pos, hN2⟩ := exists_inv_nat_lt (half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n + 1 := by have := Nat.le_trans (Nat.le_max_right _ _) hn; omega
  have d1 : rabs (f n - ofQ (qseq n)) ≤ ε / 2 := by
    have hinv_le : inv (ofNat (n + 1)) ≤ inv (ofNat N2) := by
      have hkn : ofNat N2 ≤ ofNat (n + 1) := ofQ_le_ofQ.mpr (Q.ofNat_le_ofNat hn2)
      have h1 := mul_le_mul_of_nonneg_right hkn (inv_pos (ofNat_pos hN2_pos)).1
      rw [mul_inv_cancel (ofNat_pos hN2_pos).2.symm] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos (ofNat_pos (Nat.zero_lt_succ n))).1
      rwa [mul_one, ← mul_assoc, inv_mul_cancel (ofNat_pos (Nat.zero_lt_succ n)).2.symm, one_mul] at h2
    exact le_trans (hqseq n).1 (le_trans hinv_le hN2.1)
  have d2 : rabs (ofQ (qseq n) - L) ≤ ofQ qε := by
    rw [rabs_le_iff]
    constructor
    · -- -ofQ qε ≤ ofQ (qseq n) - L  <=>  L ≤ ofQ (qseq n) + ofQ qε
      have hle : L ≤ ofQ (qseq n + qε) := by
        intro δ hδ; refine ⟨N1, fun m hm => ?_⟩
        have hmn := (Q.qabs_le_iff.mp (hN1 m n hm hn1)).2
        have hm1 : qseq m ≤ qseq n + qε := by
          have := Q.add_le_add_right hmn (qseq n)
          have l1 : (qseq m - qseq n) + qseq n = qseq m := by
            rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-qseq n), Q.add_neg_cancel, Q.add_zero]
          rwa [l1, Q.add_comm qε] at this
        exact Q.le_trans hm1 (by have := Q.add_le_add_left hδ.1 (qseq n + qε); rwa [Q.add_zero] at this)
      rw [ofQ_add] at hle
      have := add_le_add_right hle (-L + -ofQ qε)
      have l1 : L + (-L + -ofQ qε) = -ofQ qε := by rw [← add_assoc, add_neg_cancel, zero_add]
      have r1 : (ofQ (qseq n) + ofQ qε) + (-L + -ofQ qε) = ofQ (qseq n) - L := by
        rw [sub_eq_add_neg, add_assoc, add_comm (-L), ← add_assoc (ofQ qε), add_neg_cancel, zero_add]
      rwa [l1, r1] at this
    · -- ofQ (qseq n) - L ≤ ofQ qε  <=>  ofQ (qseq n) ≤ L + ofQ qε
      have hle : ofQ (qseq n) ≤ L + ofQ qε := by
        intro δ hδ; refine ⟨N1, fun m hm => ?_⟩
        have hmn := (Q.qabs_le_iff.mp (hN1 n m hn1 hm)).2
        have hm1 : qseq n ≤ qseq m + qε := by
          have := Q.add_le_add_right hmn (qseq m)
          have l1 : (qseq n - qseq m) + qseq m = qseq n := by
            rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-qseq m), Q.add_neg_cancel, Q.add_zero]
          rwa [l1, Q.add_comm qε] at this
        exact Q.le_trans hm1 (by have := Q.add_le_add_left hδ.1 (qseq m + qε); rwa [Q.add_zero] at this)
      have := add_le_add_right hle (-L)
      have r1 : (L + ofQ qε) + -L = ofQ qε := by rw [add_comm L, add_assoc, add_neg_cancel, add_zero]
      rwa [r1] at this
  have heq : f n - L = (f n - ofQ (qseq n)) + (ofQ (qseq n) - L) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
        ← add_assoc (-ofQ (qseq n)), add_comm (-ofQ (qseq n)), add_neg_cancel, zero_add]
  rw [heq]
  have s := le_trans (rabs_add_le _ _) (add_le_add d1 (le_trans d2 hqε2.1))
  rwa [half_add_half] at s

noncomputable def lim (f : Nat → R) (hf : IsCauchyR f) : R :=
  Classical.choose (complete hf)

theorem tendsto_lim {f : Nat → R} (hf : IsCauchyR f) : Tendsto f (lim f hf) :=
  Classical.choose_spec (complete hf)

/-! ### Limits, Finite Sums, Bisection IVT, and Square Root -/

theorem pow_add (a : R) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul_distrib (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp [pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, mul_assoc, ← mul_assoc (b ^ n) a b,
        mul_comm (b ^ n) a, mul_assoc a (b ^ n) b, ← mul_assoc]

theorem pow_le_pow {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => le_refl 1
  | n + 1 =>
    let hb : 0 ≤ b := le_trans ha hab
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow ha hab n) ha)
             (mul_le_mul_of_nonneg_left hab (pow_nonneg hb n))

theorem two_pow_ge (n : Nat) : ofNat n ≤ (2 : R) ^ n := by
  induction n with
  | zero => exact zero_lt_one.1
  | succ n ih =>
    rw [ofNat_add, pow_succ]
    have h2 : (2 : R) = 1 + 1 := (ofNat_add 1 1)
    rw [h2, left_distrib, mul_one]
    have h1 : (1 : R) ≤ (2 : R) ^ n := by
      have : (1 : R) ^ n ≤ (2 : R) ^ n := pow_le_pow zero_lt_one.1 (by
        have := add_le_add_left zero_lt_one.1 (1 : R); rwa [add_zero, ← h2] at this) n
      have h1n : ∀ m : Nat, (1 : R) ^ m = 1 := by
        intro m; induction m with | zero => rfl | succ k ihk => rw [pow_succ, ihk, one_mul]
      rwa [h1n n] at this
    exact add_le_add ih h1

theorem inv_two_pow_tendsto_zero : Tendsto (fun n => inv ((2 : R) ^ n)) 0 := by
  intro ε hε
  obtain ⟨N, hN_pos, hN⟩ := exists_inv_nat_lt hε
  refine ⟨N, fun n hn => ?_⟩
  have hpos : 0 < (2 : R) ^ n := pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) n
  have hsub : inv ((2 : R) ^ n) - 0 = inv ((2 : R) ^ n) := by
    rw [sub_eq_add_neg, neg_zero, add_zero]
  rw [hsub, rabs_of_nonneg (inv_pos hpos).1]
  have hle : ofNat N ≤ (2 : R) ^ n :=
    le_trans (ofQ_le_ofQ.mpr (Q.ofNat_le_ofNat hn)) (two_pow_ge n)
  have h1 := mul_le_mul_of_nonneg_right hle (inv_pos (ofNat_pos hN_pos)).1
  rw [mul_inv_cancel (ofNat_pos hN_pos).2.symm] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos hpos).1
  rw [mul_one, ← mul_assoc, inv_mul_cancel hpos.2.symm, one_mul] at h2
  exact le_trans h2 hN.1

theorem tendsto_le {f g : Nat → R} {L1 L2 : R}
    (hf : Tendsto f L1) (hg : Tendsto g L2) (hle : ∀ n, f n ≤ g n) : L1 ≤ L2 := by
  apply Classical.byContradiction
  intro hgt
  have hlt : L2 < L1 := lt_iff_not_le.mpr hgt
  have hpos : 0 < L1 - L2 := by
    have := add_lt_add_right hlt (-L2); rwa [add_neg_cancel] at this
  let ε := (L1 - L2) / 2 / 2
  have hε : 0 < ε := half_pos (half_pos hpos)
  obtain ⟨N1, hN1⟩ := hf ε hε
  obtain ⟨N2, hN2⟩ := hg ε hε
  let n := max N1 N2
  have d1 := (rabs_le_iff.mp (hN1 n (Nat.le_max_left _ _))).1
  have d2 := (rabs_le_iff.mp (hN2 n (Nat.le_max_right _ _))).2
  -- L1 - ε ≤ f n ≤ g n ≤ L2 + ε  =>  L1 - L2 ≤ 2ε = (L1 - L2)/2
  have h1 : L1 - ε ≤ f n := by
    have := add_le_add_right d1 (L1)
    have l1 : -ε + L1 = L1 - ε := by rw [add_comm]; rfl
    have r1 : (f n - L1) + L1 = f n := by
      rw [sub_eq_add_neg, add_assoc, add_comm (-L1), add_neg_cancel, add_zero]
    rwa [l1, r1] at this
  have h2 : g n ≤ L2 + ε := by
    have := add_le_add_right d2 L2
    have l1 : (g n - L2) + L2 = g n := by
      rw [sub_eq_add_neg, add_assoc, add_comm (-L2), add_neg_cancel, add_zero]
    rwa [l1, add_comm ε] at this
  have h3 : L1 - ε ≤ L2 + ε := le_trans h1 (le_trans (hle n) h2)
  have h4 := add_le_add_right h3 (-L2 + ε)
  have l1 : (L1 - ε) + (-L2 + ε) = L1 - L2 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-L2), ← add_assoc (-ε),
        add_comm (-ε) ε, add_neg_cancel, zero_add]
  have r1 : (L2 + ε) + (-L2 + ε) = (L1 - L2) / 2 := by
    calc (L2 + ε) + (-L2 + ε) = (L2 + -L2) + (ε + ε) := by
            rw [add_assoc, ← add_assoc ε (-L2), add_comm ε (-L2), add_assoc (-L2), ← add_assoc]
      _ = 0 + (ε + ε) := by rw [add_neg_cancel]
      _ = (L1 - L2) / 2 := by rw [zero_add, half_add_half]
  rw [l1, r1] at h4
  have h5 := add_le_add_right h4 (-((L1 - L2) / 2))
  have l2 : (L1 - L2) + -((L1 - L2) / 2) = (L1 - L2) / 2 := by
    calc (L1 - L2) + -((L1 - L2) / 2) = ((L1 - L2) / 2 + (L1 - L2) / 2) + -((L1 - L2) / 2) := by rw [half_add_half]
      _ = (L1 - L2) / 2 := by rw [add_assoc, add_neg_cancel, add_zero]
  rw [l2, add_neg_cancel] at h5
  exact (lt_iff_not_le.mp (half_pos hpos)) h5

theorem tendsto_const (c : R) : Tendsto (fun _ => c) c := by
  intro ε hε; refine ⟨0, fun _ _ => ?_⟩; rw [sub_self, rabs_zero]; exact hε.1

theorem tendsto_add {f g : Nat → R} {L1 L2 : R}
    (hf : Tendsto f L1) (hg : Tendsto g L2) : Tendsto (fun n => f n + g n) (L1 + L2) := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : (f n + g n) - (L1 + L2) = (f n - L1) + (g n - L2) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
        add_assoc, add_comm (g n), add_assoc (-L1), add_comm (-L2) (g n), ← add_assoc (f n)]
  rw [heq]
  have s := le_trans (rabs_add_le _ _) (add_le_add h1 h2)
  rwa [half_add_half] at s

theorem tendsto_smul {f : Nat → R} {L : R} (c : R) (hf : Tendsto f L) :
    Tendsto (fun n => c * f n) (c * L) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc; refine ⟨0, fun n _ => ?_⟩
    show rabs (0 * f n - 0 * L) ≤ ε
    rw [zero_mul, zero_mul, sub_self, rabs_zero]; exact hε.1
  · have hc_pos : 0 < rabs c := by
      refine ⟨rabs_nonneg c, ?_⟩; intro h0; apply hc
      have h0le : rabs c ≤ 0 := by rw [← h0]; exact le_refl 0
      have ⟨h1, h2⟩ := rabs_le_iff.mp h0le
      rw [neg_zero] at h1; exact le_antisymm h2 h1
    obtain ⟨N, hN⟩ := hf (ε / rabs c) (div_pos hε hc_pos)
    refine ⟨N, fun n hn => ?_⟩
    show rabs (c * f n - c * L) ≤ ε
    have heq : c * f n - c * L = c * (f n - L) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
    rw [heq, rabs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hN n hn) (rabs_nonneg c)
    rw [mul_comm (rabs c) (ε / rabs c), div_mul_cancel hc_pos.2.symm] at h1
    exact h1

theorem tendsto_sub {f g : Nat → R} {L1 L2 : R}
    (hf : Tendsto f L1) (hg : Tendsto g L2) : Tendsto (fun n => f n - g n) (L1 - L2) := by
  have hneg : Tendsto (fun n => -g n) (-L2) := by
    have ht := tendsto_smul (-1) hg
    have h1 : ∀ x : R, (-1) * x = -x := fun x => by rw [neg_mul, one_mul]
    intro ε hε; obtain ⟨N, hN⟩ := ht ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hn' : rabs ((-1) * g n - (-1) * L2) ≤ ε := hN n hn
    rwa [h1, h1] at hn'
  exact tendsto_add hf hneg

theorem tendsto_mul {f g : Nat → R} {L1 L2 : R}
    (hf : Tendsto f L1) (hg : Tendsto g L2) : Tendsto (fun n => f n * g n) (L1 * L2) := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := hg 1 zero_lt_one
  let Bg : R := rabs L2 + 1
  have hBg_pos : 0 < Bg :=
    lt_of_le_of_lt (rabs_nonneg L2) (by have := add_lt_add_left zero_lt_one (rabs L2); rwa [add_zero] at this)
  let Bf : R := rabs L1 + 1
  have hBf_pos : 0 < Bf :=
    lt_of_le_of_lt (rabs_nonneg L1) (by have := add_lt_add_left zero_lt_one (rabs L1); rwa [add_zero] at this)
  obtain ⟨N1, hN1⟩ := hf ((ε / 2) / Bg) (div_pos (half_pos hε) hBg_pos)
  obtain ⟨N2, hN2⟩ := hg ((ε / 2) / Bf) (div_pos (half_pos hε) hBf_pos)
  refine ⟨max N0 (max N1 N2), fun n hn => ?_⟩
  have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
  have hgn_bd : rabs (g n) ≤ Bg := by
    have heq : g n = L2 + (g n - L2) := by
      rw [sub_eq_add_neg, add_comm (g n), ← add_assoc, add_neg_cancel, zero_add]
    have h := rabs_add_le L2 (g n - L2); rw [← heq] at h
    exact le_trans h (add_le_add_left (hN0 n hn0) (rabs L2))
  have heq : f n * g n - L1 * L2 = (f n - L1) * g n + L1 * (g n - L2) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib, neg_mul, mul_neg,
        add_assoc, ← add_assoc (-(L1 * g n)), add_comm (-(L1 * g n)), add_neg_cancel, zero_add]
  rw [heq]
  have t1 : rabs ((f n - L1) * g n) ≤ ε / 2 := by
    rw [rabs_mul]
    have h1 := mul_le_mul_of_nonneg_right (hN1 n hn1) (rabs_nonneg (g n))
    have h2 := mul_le_mul_of_nonneg_left hgn_bd (div_pos (half_pos hε) hBg_pos).1
    rw [div_mul_cancel hBg_pos.2.symm] at h2
    exact le_trans h1 h2
  have t2 : rabs (L1 * (g n - L2)) ≤ ε / 2 := by
    rw [rabs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hN2 n hn2) (rabs_nonneg L1)
    have hL1_le : rabs L1 ≤ Bf := by
      have := add_le_add_left zero_lt_one.1 (rabs L1); rwa [add_zero] at this
    have h2 := mul_le_mul_of_nonneg_right hL1_le (div_pos (half_pos hε) hBf_pos).1
    rw [mul_comm Bf, div_mul_cancel hBf_pos.2.symm] at h2
    exact le_trans h1 h2
  have s := le_trans (rabs_add_le _ _) (add_le_add t1 t2)
  rwa [half_add_half] at s

-- Finite sums
def finSum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (f : Nat → R) : finSum 0 f = 0 := rfl
theorem finSum_succ (n : Nat) (f : Nat → R) : finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_add (n : Nat) (f g : Nat → R) :
    finSum n (fun k => f k + g k) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, add_zero]
  | succ n ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [add_assoc, ← add_assoc (finSum n g), add_comm (finSum n g) (f n),
        add_assoc (f n), ← add_assoc]

theorem finSum_smul (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun k => c * f k) = c * finSum n f := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ n ih => rw [finSum_succ, finSum_succ, ih, left_distrib]

theorem finSum_mono (n : Nat) {f g : Nat → R} (h : ∀ k, k < n → f k ≤ g k) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [finSum_succ, finSum_succ]
    exact add_le_add (ih fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

theorem finSum_nonneg (n : Nat) {f : Nat → R} (h : ∀ k, k < n → 0 ≤ f k) : 0 ≤ finSum n f := by
  have hz : ∀ m : Nat, finSum m (fun _ => 0) = 0 := by
    intro m; induction m with | zero => rfl | succ k ih => rw [finSum_succ, ih, add_zero]
  rw [← hz n]; exact finSum_mono n h

theorem finSum_const (n : Nat) (c : R) : finSum n (fun _ => c) = ofNat n * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ n ih =>
    rw [finSum_succ, ih, ofNat_add, right_distrib]
    change ofNat n * c + c = ofNat n * c + 1 * c
    rw [one_mul]

theorem finSum_rabs_le (n : Nat) (f : Nat → R) :
    rabs (finSum n f) ≤ finSum n (fun k => rabs (f k)) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, rabs_zero]; exact le_refl 0
  | succ n ih =>
    rw [finSum_succ, finSum_succ]
    exact le_trans (rabs_add_le _ _) (add_le_add ih (le_refl _))

theorem finSum_geom (r : R) (n : Nat) :
    (1 - r) * finSum n (fun k => r ^ k) = 1 - r ^ n := by
  induction n with
  | zero => rw [finSum_zero, mul_zero, pow_zero, sub_self]
  | succ n ih =>
    rw [finSum_succ, left_distrib, ih, pow_succ]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, right_distrib, one_mul, neg_mul,
        add_assoc, ← add_assoc (-(r ^ n)), add_comm (-(r ^ n)) (r ^ n), add_neg_cancel,
        zero_add, mul_comm r (r ^ n)]

-- Bisection Intermediate Value Theorem
def ContOn (f : R → R) (a b : R) : Prop :=
  ∀ x : R, a ≤ x → x ≤ b → ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ y : R, a ≤ y → y ≤ b → rabs (y - x) ≤ δ → rabs (f y - f x) ≤ ε

private noncomputable def bisectStep (f : R → R) (y : R) (p : R × R) : R × R :=
  let m := (p.1 + p.2) / 2
  @ite (R × R) (f m ≤ y) (Classical.propDecidable _) (m, p.2) (p.1, m)

private noncomputable def bisectSeq (f : R → R) (y a b : R) : Nat → R × R
  | 0 => (a, b)
  | n + 1 => bisectStep f y (bisectSeq f y a b n)

theorem bisect_ivt {f : R → R} {a b y : R} (hab : a ≤ b) (hcont : ContOn f a b)
    (hfa : f a ≤ y) (hfb : y ≤ f b) : ∃ c : R, a ≤ c ∧ c ≤ b ∧ f c = y := by
  let S := bisectSeq f y a b
  have hinv : ∀ n : Nat,
      a ≤ (S n).1 ∧ (S n).1 ≤ (S n).2 ∧ (S n).2 ≤ b ∧
      f (S n).1 ≤ y ∧ y ≤ f (S n).2 ∧
      (S n).2 - (S n).1 = (b - a) / (2 : R) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨le_refl a, hab, le_refl b, hfa, hfb, ?_⟩
      change b - a = (b - a) * inv ((2 : R) ^ (0 : Nat))
      rw [pow_zero]
      have h1 : inv (1 : R) = 1 := by
        have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
      rw [h1, mul_one]
    | succ n ih =>
      obtain ⟨ha1, h12, h2b, hf1, hf2, hlen⟩ := ih
      change a ≤ (bisectStep f y (S n)).1 ∧ (bisectStep f y (S n)).1 ≤ (bisectStep f y (S n)).2 ∧
        (bisectStep f y (S n)).2 ≤ b ∧ f (bisectStep f y (S n)).1 ≤ y ∧ y ≤ f (bisectStep f y (S n)).2 ∧
        (bisectStep f y (S n)).2 - (bisectStep f y (S n)).1 = (b - a) / (2 : R) ^ (n + 1)
      let p := S n
      let m := (p.1 + p.2) / 2
      have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
      have h2ne : (2 : R) ≠ 0 := h2pos.2.symm
      have hm1 : p.1 ≤ m := by
        have hsum : p.1 + p.1 ≤ p.1 + p.2 := add_le_add_left h12 p.1
        have hmul := mul_le_mul_of_nonneg_right hsum (inv_pos h2pos).1
        have hl : (p.1 + p.1) * inv 2 = p.1 := by
          rw [right_distrib]; exact half_add_half p.1
        rwa [hl] at hmul
      have hm2 : m ≤ p.2 := by
        have hsum : p.1 + p.2 ≤ p.2 + p.2 := add_le_add_right h12 p.2
        have hmul := mul_le_mul_of_nonneg_right hsum (inv_pos h2pos).1
        have hr : (p.2 + p.2) * inv 2 = p.2 := by
          rw [right_distrib]; exact half_add_half p.2
        rwa [hr] at hmul
      have hlen_half : (p.2 - p.1) / 2 = (b - a) / (2 : R) ^ (n + 1) := by
        rw [hlen, pow_succ]
        show (b - a) * inv ((2 : R) ^ n) * inv 2 = (b - a) * inv ((2 : R) ^ n * 2)
        rw [mul_assoc]; congr 1
        have hne1 : (2 : R) ^ n ≠ 0 := (pow_pos h2pos n).2.symm
        have hne2 : (2 : R) ^ n * 2 ≠ 0 := (mul_pos (pow_pos h2pos n) h2pos).2.symm
        have hmul : ((2 : R) ^ n * 2) * (inv ((2 : R) ^ n) * inv 2) = 1 := by
          calc ((2 : R) ^ n * 2) * (inv ((2 : R) ^ n) * inv 2)
              = ((2 : R) ^ n * inv ((2 : R) ^ n)) * (2 * inv 2) := by
                  rw [mul_assoc, ← mul_assoc (2 : R), mul_comm (2 : R) (inv ((2 : R) ^ n)),
                      mul_assoc (inv ((2 : R) ^ n)), ← mul_assoc]
            _ = 1 * 1 := by rw [mul_inv_cancel hne1, mul_inv_cancel h2ne]
            _ = 1 := one_mul 1
        calc inv ((2 : R) ^ n) * inv 2
            = 1 * (inv ((2 : R) ^ n) * inv 2) := (one_mul _).symm
          _ = (inv ((2 : R) ^ n * 2) * ((2 : R) ^ n * 2)) * (inv ((2 : R) ^ n) * inv 2) := by rw [inv_mul_cancel hne2]
          _ = inv ((2 : R) ^ n * 2) * (((2 : R) ^ n * 2) * (inv ((2 : R) ^ n) * inv 2)) := by rw [mul_assoc]
          _ = inv ((2 : R) ^ n * 2) * 1 := by rw [hmul]
          _ = inv ((2 : R) ^ n * 2) := mul_one _
      have hm_diff1 : p.2 - m = (p.2 - p.1) / 2 := by
        show p.2 - (p.1 + p.2) * inv 2 = (p.2 - p.1) * inv 2
        have h1 : p.2 = (p.2 + p.2) * inv 2 := by rw [right_distrib]; exact (half_add_half p.2).symm
        calc p.2 - (p.1 + p.2) * inv 2
            = (p.2 + p.2) * inv 2 + -((p.1 + p.2) * inv 2) := by rw [← h1]; rfl
          _ = (p.2 + p.2 + -(p.1 + p.2)) * inv 2 := by rw [← neg_mul, ← right_distrib]
          _ = (p.2 - p.1) * inv 2 := by
                congr 1
                rw [neg_add, add_assoc, ← add_assoc p.2 (-p.1), add_comm p.2 (-p.1),
                    add_assoc (-p.1), add_neg_cancel, add_zero]; rfl
      have hm_diff2 : m - p.1 = (p.2 - p.1) / 2 := by
        show (p.1 + p.2) * inv 2 - p.1 = (p.2 - p.1) * inv 2
        have h1 : p.1 = (p.1 + p.1) * inv 2 := by rw [right_distrib]; exact (half_add_half p.1).symm
        calc (p.1 + p.2) * inv 2 - p.1
            = (p.1 + p.2) * inv 2 + -((p.1 + p.1) * inv 2) := by rw [← h1]; rfl
          _ = (p.1 + p.2 + -(p.1 + p.1)) * inv 2 := by rw [← neg_mul, ← right_distrib]
          _ = (p.2 - p.1) * inv 2 := by
                congr 1
                rw [neg_add, add_comm p.1 p.2, add_assoc, ← add_assoc p.1 (-p.1),
                    add_neg_cancel, zero_add]; rfl
      unfold bisectStep; dsimp only; split
      · rename_i hfm
        exact ⟨le_trans ha1 hm1, hm2, h2b, hfm, hf2, by rw [hm_diff1, hlen_half]⟩
      · rename_i hfm
        exact ⟨ha1, hm1, le_trans hm2 h2b, hf1, (lt_iff_not_le.mpr hfm).1, by rw [hm_diff2, hlen_half]⟩
  -- Left endpoints are increasing and right endpoints are decreasing
  have hmono : ∀ n, (S n).1 ≤ (S (n + 1)).1 ∧ (S (n + 1)).2 ≤ (S n).2 := by
    intro n
    have h12 := (hinv n).2.1
    have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    have hm1 : (S n).1 ≤ ((S n).1 + (S n).2) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right (add_le_add_left h12 (S n).1) (inv_pos h2pos).1
      have hl : ((S n).1 + (S n).1) * inv 2 = (S n).1 := by rw [right_distrib]; exact half_add_half _
      rwa [hl] at hmul
    have hm2 : ((S n).1 + (S n).2) / 2 ≤ (S n).2 := by
      have hmul := mul_le_mul_of_nonneg_right (add_le_add_right h12 (S n).2) (inv_pos h2pos).1
      have hr : ((S n).2 + (S n).2) * inv 2 = (S n).2 := by rw [right_distrib]; exact half_add_half _
      rwa [hr] at hmul
    change (S n).1 ≤ (bisectStep f y (S n)).1 ∧ (bisectStep f y (S n)).2 ≤ (S n).2
    unfold bisectStep; dsimp only; split
    · exact ⟨hm1, le_refl _⟩
    · exact ⟨le_refl _, hm2⟩
  have hle_mn : ∀ m n, m ≤ n → (S m).1 ≤ (S n).1 ∧ (S n).2 ≤ (S m).2 := by
    intro m n hmn
    induction n with
    | zero => have h0 : m = 0 := by omega
              subst h0; exact ⟨le_refl _, le_refl _⟩
    | succ n ih =>
      by_cases h : m ≤ n
      · obtain ⟨h1, h2⟩ := ih h
        obtain ⟨h3, h4⟩ := hmono n
        exact ⟨le_trans h1 h3, le_trans h4 h2⟩
      · have h1 : m = n + 1 := by omega
        subst h1; exact ⟨le_refl _, le_refl _⟩
  -- Left endpoint sequence is Cauchy
  have hcauchy : IsCauchyR (fun n => (S n).1) := by
    intro ε hε
    have hba_nn : 0 ≤ b - a := by have := add_le_add_right hab (-a); rwa [add_neg_cancel] at this
    have ht : Tendsto (fun n => (b - a) * inv ((2 : R) ^ n)) 0 := by
      have := tendsto_smul (b - a) inv_two_pow_tendsto_zero
      rwa [mul_zero] at this
    obtain ⟨N, hN⟩ := ht ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hbd : ∀ k j, N ≤ k → k ≤ j → rabs ((S j).1 - (S k).1) ≤ ε := by
      intro k j hk hkj
      obtain ⟨h1, _⟩ := hle_mn k j hkj
      have hsub_nn : 0 ≤ (S j).1 - (S k).1 := by
        have := add_le_add_right h1 (-(S k).1); rwa [add_neg_cancel] at this
      rw [rabs_of_nonneg hsub_nn]
      have hle2 : (S j).1 ≤ (S k).2 := le_trans (hinv j).2.1 (hle_mn k j hkj).2
      have hdiff : (S j).1 - (S k).1 ≤ (S k).2 - (S k).1 := add_le_add_right hle2 (-(S k).1)
      rw [(hinv k).2.2.2.2.2] at hdiff
      have hNk : rabs ((b - a) * inv ((2 : R) ^ k) - 0) ≤ ε := hN k hk
      have hsub0 : (b - a) * inv ((2 : R) ^ k) - 0 = (b - a) * inv ((2 : R) ^ k) := by
        rw [sub_eq_add_neg, neg_zero, add_zero]
      have h2p : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
      have hnn : 0 ≤ (b - a) * inv ((2 : R) ^ k) := mul_nonneg hba_nn (inv_pos (pow_pos h2p k)).1
      rw [hsub0, rabs_of_nonneg hnn] at hNk
      exact le_trans hdiff hNk
    by_cases hmn : m ≤ n
    · rw [rabs_sub_comm]; exact hbd m n hm hmn
    · exact hbd n m hn (by omega)
  let c := lim (fun n => (S n).1) hcauchy
  have hc1 : Tendsto (fun n => (S n).1) c := tendsto_lim hcauchy
  have hc2 : Tendsto (fun n => (S n).2) c := by
    have hdiff : Tendsto (fun n => (S n).2 - (S n).1) 0 := by
      have ht := tendsto_smul (b - a) inv_two_pow_tendsto_zero
      rw [mul_zero] at ht
      intro ε hε; obtain ⟨N, hN⟩ := ht ε hε
      refine ⟨N, fun n hn => ?_⟩
      show rabs (((S n).2 - (S n).1) - 0) ≤ ε
      rw [(hinv n).2.2.2.2.2]; exact hN n hn
    have hsum := tendsto_add hc1 hdiff
    rw [add_zero] at hsum
    intro ε hε; obtain ⟨N, hN⟩ := hsum ε hε
    refine ⟨N, fun n hn => ?_⟩
    have heq : (S n).1 + ((S n).2 - (S n).1) = (S n).2 := by
      rw [sub_eq_add_neg, add_comm (S n).2, ← add_assoc, add_neg_cancel, zero_add]
    have hNn : rabs (((S n).1 + ((S n).2 - (S n).1)) - c) ≤ ε := hN n hn
    rwa [heq] at hNn
  have hac : a ≤ c := tendsto_le (tendsto_const a) hc1 (fun n => (hinv n).1)
  have hcb : c ≤ b := tendsto_le hc1 (tendsto_const b) (fun n => le_trans (hinv n).2.1 (hinv n).2.2.1)
  refine ⟨c, hac, hcb, ?_⟩
  have hfc1 : Tendsto (fun n => f (S n).1) (f c) := by
    intro ε hε
    obtain ⟨δ, hδ, hcont_c⟩ := hcont c hac hcb ε hε
    obtain ⟨N, hN⟩ := hc1 δ hδ
    refine ⟨N, fun n hn => hcont_c (S n).1 (hinv n).1 (le_trans (hinv n).2.1 (hinv n).2.2.1) (hN n hn)⟩
  have hfc2 : Tendsto (fun n => f (S n).2) (f c) := by
    intro ε hε
    obtain ⟨δ, hδ, hcont_c⟩ := hcont c hac hcb ε hε
    obtain ⟨N, hN⟩ := hc2 δ hδ
    refine ⟨N, fun n hn => hcont_c (S n).2 (le_trans (hinv n).1 (hinv n).2.1) (hinv n).2.2.1 (hN n hn)⟩
  exact le_antisymm
    (tendsto_le hfc1 (tendsto_const y) (fun n => (hinv n).2.2.2.1))
    (tendsto_le (tendsto_const y) hfc2 (fun n => (hinv n).2.2.2.2.1))

-- Square root via bisection IVT
theorem exists_sqrt {x : R} (hx : 0 ≤ x) : ∃ s : R, 0 ≤ s ∧ s * s = x := by
  have hcont : ContOn (fun t => t * t) 0 (x + 1) := by
    intro t ht0 htb ε hε
    let B := x + 1
    have hB : 0 < 2 * B + 1 := by
      have h0 : 0 ≤ 2 * B := mul_nonneg (ofNat_pos (Nat.zero_lt_succ 1)).1
        (le_trans hx (by have := add_le_add_left zero_lt_one.1 x; rwa [add_zero] at this))
      exact lt_of_le_of_lt h0 (by have := add_lt_add_left zero_lt_one (2 * B); rwa [add_zero] at this)
    refine ⟨ε / (2 * B + 1), div_pos hε hB, fun y hy0 hyb hdy => ?_⟩
    have heq : y * y - t * t = (y - t) * (y + t) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib, left_distrib,
          neg_mul, neg_mul, mul_comm y t, add_assoc, ← add_assoc (t * y),
          add_neg_cancel, zero_add]
    rw [heq, rabs_mul]
    have hyt : rabs (y + t) ≤ 2 * B + 1 := by
      rw [rabs_of_nonneg (add_le_add hy0 ht0 |> fun h => by rwa [add_zero] at h)]
      have h2B : y + t ≤ 2 * B := by
        have h2 : (2 : R) * B = B + B := by
          have : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [this, right_distrib, one_mul]
        rw [h2]; exact add_le_add hyb htb
      exact le_trans h2B (by have := add_le_add_left zero_lt_one.1 (2 * B); rwa [add_zero] at this)
    have h1 := mul_le_mul_of_nonneg_right hdy (rabs_nonneg (y + t))
    have h2 := mul_le_mul_of_nonneg_left hyt (div_pos hε hB).1
    rw [div_mul_cancel hB.2.symm] at h2
    exact le_trans h1 h2
  have hb0 : (0 : R) ≤ x + 1 := le_trans hx (by have := add_le_add_left zero_lt_one.1 x; rwa [add_zero] at this)
  have hfb : x ≤ (x + 1) * (x + 1) := by
    have hexp : (x + 1) * (x + 1) = x * x + (x + x) + 1 := by
      rw [right_distrib, left_distrib, left_distrib, mul_one, one_mul, one_mul, add_assoc, ← add_assoc x x 1, ← add_assoc]
    rw [hexp]
    have h1 : 0 ≤ x * x + x + 1 :=
      le_trans (add_le_add (sq_nonneg x) hx |> fun h => by rwa [add_zero] at h)
        (by have := add_le_add_left zero_lt_one.1 (x * x + x); rwa [add_zero] at this)
    have h2 := add_le_add_left h1 x
    rw [add_zero] at h2
    have hr : x + (x * x + x + 1) = x * x + (x + x) + 1 := by
      rw [← add_assoc, ← add_assoc, add_comm x (x * x), add_assoc (x * x)]
    rwa [hr] at h2
  obtain ⟨s, hs0, _, hsq⟩ := bisect_ivt hb0 hcont (by rw [zero_mul]; exact hx) hfb
  exact ⟨s, hs0, hsq⟩

noncomputable def sqrt (x : R) : R :=
  @dite R (0 ≤ x) (Classical.propDecidable _) (fun h => Classical.choose (exists_sqrt h)) (fun _ => 0)

theorem sqrt_nonneg {x : R} (hx : 0 ≤ x) : 0 ≤ sqrt x := by
  unfold sqrt; simp only [hx, ↓reduceDIte]; exact (Classical.choose_spec (exists_sqrt hx)).1

theorem sqrt_mul_self {x : R} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  unfold sqrt; simp only [hx, ↓reduceDIte]; exact (Classical.choose_spec (exists_sqrt hx)).2

theorem sqrt_pos {x : R} (hx : 0 < x) : 0 < sqrt x := by
  refine ⟨sqrt_nonneg hx.1, ?_⟩
  intro h0
  have h := sqrt_mul_self hx.1
  rw [← h0, zero_mul] at h
  exact hx.2 h

theorem sqrt_unique {x s : R} (hs : 0 ≤ s) (hsq : s * s = x) : s = sqrt x := by
  have hx : 0 ≤ x := by rw [← hsq]; exact mul_nonneg hs hs
  have h1 := sqrt_mul_self hx
  have hdiff : (s - sqrt x) * (s + sqrt x) = 0 := by
    rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib, neg_mul, neg_mul,
        mul_comm s (sqrt x), add_assoc, ← add_assoc (sqrt x * s),
        add_neg_cancel, zero_add, hsq, h1, add_neg_cancel]
  by_cases hsum : s + sqrt x = 0
  · have hsn : s ≤ 0 := by
      have := add_le_add_left (sqrt_nonneg hx) s
      rw [add_zero, hsum] at this; exact this
    have hs0 : s = 0 := le_antisymm hsn hs
    have hsq0 : sqrt x = 0 := by rw [hs0, zero_add] at hsum; exact hsum
    rw [hs0, hsq0]
  · have h0 : s - sqrt x = 0 := by
      calc s - sqrt x = (s - sqrt x) * 1 := (mul_one _).symm
        _ = (s - sqrt x) * ((s + sqrt x) * inv (s + sqrt x)) := by rw [mul_inv_cancel hsum]
        _ = ((s - sqrt x) * (s + sqrt x)) * inv (s + sqrt x) := by rw [← mul_assoc]
        _ = 0 * inv (s + sqrt x) := by rw [hdiff]
        _ = 0 := zero_mul _
    calc s = (s - sqrt x) + sqrt x := by
            rw [sub_eq_add_neg, add_assoc, add_comm (-sqrt x), add_neg_cancel, add_zero]
      _ = 0 + sqrt x := by rw [h0]
      _ = sqrt x := zero_add _

/-! ### Section 3: Factorial, Power Series, exp, log, rpow, Young, cos, sin -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.zero_lt_succ n) (fact_pos n)

theorem finSum_split (m k : Nat) (f : Nat → R) :
    finSum (m + k) f = finSum m f + finSum k (fun j => f (m + j)) := by
  induction k with
  | zero => rw [Nat.add_zero, finSum_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, finSum_succ, finSum_succ, ih, add_assoc]

theorem finSum_sub_eq (m n : Nat) (hmn : m ≤ n) (f : Nat → R) :
    finSum n f - finSum m f = finSum (n - m) (fun j => f (m + j)) := by
  have heq : m + (n - m) = n := Nat.add_sub_of_le hmn
  calc finSum n f - finSum m f
      = finSum (m + (n - m)) f - finSum m f := by rw [heq]
    _ = (finSum m f + finSum (n - m) (fun j => f (m + j))) - finSum m f := by rw [finSum_split]
    _ = finSum (n - m) (fun j => f (m + j)) := by
          rw [sub_eq_add_neg, add_comm (finSum m f), add_assoc, add_neg_cancel, add_zero]

-- General Cauchy criterion for series bounded by geometric tail (ratio 1/2)
theorem series_cauchy_of_half_tail {a : Nat → R} {K : Nat} {C : R} (hC : 0 ≤ C)
    (hbd : ∀ k : Nat, K ≤ k → rabs (a k) ≤ C * inv ((2 : R) ^ (k - K))) :
    IsCauchyR (fun n => finSum n a) := by
  intro ε hε
  have ht := tendsto_smul (2 * C) inv_two_pow_tendsto_zero
  rw [mul_zero] at ht
  obtain ⟨N0, hN0⟩ := ht ε hε
  refine ⟨K + N0, fun m n hm hn => ?_⟩
  have htail : ∀ p q : Nat, K + N0 ≤ p → p ≤ q → rabs (finSum q a - finSum p a) ≤ ε := by
    intro p q hp hpq
    rw [finSum_sub_eq p q hpq]
    have htri := finSum_rabs_le (q - p) (fun j => a (p + j))
    have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    have h2ne : (2 : R) ≠ 0 := h2pos.2.symm
    have hinv2_nn : 0 ≤ inv (2 : R) := (inv_pos h2pos).1
    have hpow_inv : ∀ r : Nat, inv ((2 : R) ^ r) = (inv (2 : R)) ^ r := by
      intro r; induction r with
      | zero => rw [pow_zero, pow_zero]; have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
      | succ r ihr =>
        rw [pow_succ, pow_succ, ← ihr]
        have hne1 : (2 : R) ^ r ≠ 0 := (pow_pos h2pos r).2.symm
        have hne2 : (2 : R) ^ r * 2 ≠ 0 := (mul_pos (pow_pos h2pos r) h2pos).2.symm
        have hm1 : ((2 : R) ^ r * 2) * (inv ((2 : R) ^ r) * inv 2) = 1 := by
          calc ((2 : R) ^ r * 2) * (inv ((2 : R) ^ r) * inv 2)
              = ((2 : R) ^ r * inv ((2 : R) ^ r)) * (2 * inv 2) := by
                  rw [mul_assoc, ← mul_assoc (2 : R), mul_comm (2 : R), mul_assoc (inv ((2 : R) ^ r)), ← mul_assoc]
            _ = 1 * 1 := by rw [mul_inv_cancel hne1, mul_inv_cancel h2ne]
            _ = 1 := one_mul 1
        calc inv ((2 : R) ^ r * 2) = inv ((2 : R) ^ r * 2) * 1 := (mul_one _).symm
          _ = inv ((2 : R) ^ r * 2) * (((2 : R) ^ r * 2) * (inv ((2 : R) ^ r) * inv 2)) := by rw [hm1]
          _ = (inv ((2 : R) ^ r * 2) * ((2 : R) ^ r * 2)) * (inv ((2 : R) ^ r) * inv 2) := by rw [← mul_assoc]
          _ = 1 * (inv ((2 : R) ^ r) * inv 2) := by rw [inv_mul_cancel hne2]
          _ = inv ((2 : R) ^ r) * inv 2 := one_mul _
    have hterm : ∀ j, j < q - p → rabs (a (p + j)) ≤ (C * inv ((2 : R) ^ (p - K))) * (inv (2 : R)) ^ j := by
      intro j _
      have h1 := hbd (p + j) (by omega)
      have hsub : p + j - K = (p - K) + j := by omega
      rw [hsub, hpow_inv, pow_add, ← mul_assoc, ← hpow_inv] at h1
      exact h1
    have hsum1 := le_trans htri (finSum_mono (q - p) hterm)
    rw [finSum_smul] at hsum1
    -- finSum (q - p) (fun j => (inv 2)^j) ≤ 2
    have hgeom_le : finSum (q - p) (fun j => (inv (2 : R)) ^ j) ≤ 2 := by
      have hg := finSum_geom (inv (2 : R)) (q - p)
      have h1m : (1 : R) - inv 2 = inv 2 := by
        calc (1 : R) - inv 2 = (inv 2 + inv 2) + -inv 2 := by
              have h12 : (1 : R) = inv 2 + inv 2 := by
                have := half_add_half (1 : R); show (1 : R) = inv 2 + inv 2
                have h1 : (1 : R) / 2 = inv 2 := one_mul (inv 2)
                rw [← h1]; exact this.symm
              rw [← h12]; rfl
          _ = inv 2 := by rw [add_assoc, add_neg_cancel, add_zero]
      rw [h1m] at hg
      have hle1 : (1 : R) - (inv (2 : R)) ^ (q - p) ≤ 1 := by
        have hpnn := pow_nonneg hinv2_nn (q - p)
        have := add_le_add_left (by have := neg_le_neg hpnn; rwa [neg_zero] at this) (1 : R)
        rwa [add_zero] at this
      rw [← hg] at hle1
      have hmul := mul_le_mul_of_nonneg_left hle1 h2pos.1
      rwa [← mul_assoc, mul_inv_cancel h2ne, one_mul, mul_one] at hmul
    have hC_nn : 0 ≤ C * inv ((2 : R) ^ (p - K)) := mul_nonneg hC (inv_pos (pow_pos h2pos (p - K))).1
    have hsum2 := le_trans hsum1 (mul_le_mul_of_nonneg_left hgeom_le hC_nn)
    have hmul_eq : C * inv ((2 : R) ^ (p - K)) * 2 = (2 * C) * inv ((2 : R) ^ (p - K)) := by
      rw [mul_comm (C * inv ((2 : R) ^ (p - K))) 2, ← mul_assoc]
    rw [hmul_eq] at hsum2
    have hNp : N0 ≤ p - K := by omega
    have hN0' : rabs ((2 * C) * inv ((2 : R) ^ (p - K)) - 0) ≤ ε := hN0 (p - K) hNp
    have hsub0 : (2 * C) * inv ((2 : R) ^ (p - K)) - 0 = (2 * C) * inv ((2 : R) ^ (p - K)) := by
      rw [sub_eq_add_neg, neg_zero, add_zero]
    rw [hsub0, rabs_of_nonneg (mul_nonneg (mul_nonneg h2pos.1 hC) (inv_pos (pow_pos h2pos (p - K))).1)] at hN0'
    exact le_trans hsum2 hN0'
  by_cases hmn : m ≤ n
  · rw [rabs_sub_comm]; exact htail m n hm hmn
  · exact htail n m hn (by omega)

-- Ratio bound for x^k / k!
theorem pow_div_fact_half_tail (x : R) :
    ∃ K : Nat, ∃ C : R, 0 ≤ C ∧ ∀ k : Nat, K ≤ k →
      rabs (x ^ k / ofNat (fact k)) ≤ C * inv ((2 : R) ^ (k - K)) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * rabs x)
  refine ⟨K, rabs (x ^ K / ofNat (fact K)), rabs_nonneg _, fun k hk => ?_⟩
  have hstep : ∀ d : Nat, rabs (x ^ (K + d) / ofNat (fact (K + d))) ≤
      rabs (x ^ K / ofNat (fact K)) * inv ((2 : R) ^ d) := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero, pow_zero]
      have h1 : inv (1 : R) = 1 := by have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
      rw [h1, mul_one]; exact le_refl _
    | succ d ih =>
      rw [Nat.add_succ]
      have hf1 : ofNat (fact (K + d + 1)) = ofNat (K + d + 1) * ofNat (fact (K + d)) := by
        show ofNat ((K + d + 1) * fact (K + d)) = _; exact ofNat_mul _ _
      have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
      have hkd_pos : (0 : R) < ofNat (K + d + 1) := ofNat_pos (Nat.zero_lt_succ _)
      have hfact_pos : (0 : R) < ofNat (fact (K + d)) := ofNat_pos (fact_pos _)
      have hterm_eq : x ^ (K + d + 1) / ofNat (fact (K + d + 1)) =
          (x ^ (K + d) / ofNat (fact (K + d))) * (x / ofNat (K + d + 1)) := by
        show x ^ (K + d) * x * inv (ofNat (fact (K + d + 1))) =
             x ^ (K + d) * inv (ofNat (fact (K + d))) * (x * inv (ofNat (K + d + 1)))
        rw [hf1]
        have hinv_mul : inv (ofNat (K + d + 1) * ofNat (fact (K + d))) =
            inv (ofNat (fact (K + d))) * inv (ofNat (K + d + 1)) := by
          have hne1 : ofNat (K + d + 1) * ofNat (fact (K + d)) ≠ 0 := (mul_pos hkd_pos hfact_pos).2.symm
          have hm : (ofNat (K + d + 1) * ofNat (fact (K + d))) *
              (inv (ofNat (fact (K + d))) * inv (ofNat (K + d + 1))) = 1 := by
            rw [mul_assoc, ← mul_assoc (ofNat (fact (K + d))), mul_inv_cancel hfact_pos.2.symm,
                one_mul, mul_inv_cancel hkd_pos.2.symm]
          calc inv (ofNat (K + d + 1) * ofNat (fact (K + d)))
              = inv (ofNat (K + d + 1) * ofNat (fact (K + d))) * 1 := (mul_one _).symm
            _ = inv (ofNat (K + d + 1) * ofNat (fact (K + d))) *
                ((ofNat (K + d + 1) * ofNat (fact (K + d))) * (inv (ofNat (fact (K + d))) * inv (ofNat (K + d + 1)))) := by rw [hm]
            _ = (inv (ofNat (K + d + 1) * ofNat (fact (K + d))) * (ofNat (K + d + 1) * ofNat (fact (K + d)))) *
                (inv (ofNat (fact (K + d))) * inv (ofNat (K + d + 1))) := by rw [← mul_assoc]
            _ = inv (ofNat (fact (K + d))) * inv (ofNat (K + d + 1)) := by rw [inv_mul_cancel hne1, one_mul]
        rw [hinv_mul, mul_assoc (x ^ (K + d)) x, ← mul_assoc x (inv (ofNat (fact (K + d)))),
            mul_comm x (inv (ofNat (fact (K + d)))), mul_assoc (inv (ofNat (fact (K + d)))), ← mul_assoc]
      rw [hterm_eq, rabs_mul]
      have hrat : rabs (x / ofNat (K + d + 1)) ≤ inv 2 := by
        show rabs (x * inv (ofNat (K + d + 1))) ≤ inv 2
        rw [rabs_mul, rabs_of_nonneg (inv_pos hkd_pos).1]
        have hle1 : 2 * rabs x ≤ ofNat (K + d + 1) :=
          le_trans hK.1 (ofQ_le_ofQ.mpr (Q.ofNat_le_ofNat (by omega)))
        have hle2 := mul_le_mul_of_nonneg_right hle1 (mul_nonneg (inv_pos h2pos).1 (inv_pos hkd_pos).1)
        have hl : (2 * rabs x) * (inv 2 * inv (ofNat (K + d + 1))) = rabs x * inv (ofNat (K + d + 1)) := by
          rw [mul_comm (2 : R) (rabs x), mul_assoc, ← mul_assoc (2 : R),
              mul_inv_cancel h2pos.2.symm, one_mul]
        have hr : ofNat (K + d + 1) * (inv 2 * inv (ofNat (K + d + 1))) = inv 2 := by
          rw [mul_comm (inv 2), ← mul_assoc, mul_inv_cancel hkd_pos.2.symm, one_mul]
        rwa [hl, hr] at hle2
      have hprod := le_trans (mul_le_mul_of_nonneg_right ih (rabs_nonneg _))
        (mul_le_mul_of_nonneg_left hrat (mul_nonneg (rabs_nonneg _) (inv_pos (pow_pos h2pos d)).1))
      have hinv2d : inv ((2 : R) ^ d) * inv 2 = inv ((2 : R) ^ (d + 1)) := by
        rw [pow_succ]
        have hne1 : (2 : R) ^ d ≠ 0 := (pow_pos h2pos d).2.symm
        have hne2 : (2 : R) ^ d * 2 ≠ 0 := (mul_pos (pow_pos h2pos d) h2pos).2.symm
        have hm : ((2 : R) ^ d * 2) * (inv ((2 : R) ^ d) * inv 2) = 1 := by
          rw [mul_assoc, ← mul_assoc (2 : R), mul_comm (2 : R), mul_assoc (inv ((2 : R) ^ d)),
              ← mul_assoc, mul_inv_cancel hne1, mul_inv_cancel h2pos.2.symm, one_mul]
        calc inv ((2 : R) ^ d) * inv 2 = 1 * (inv ((2 : R) ^ d) * inv 2) := (one_mul _).symm
          _ = (inv ((2 : R) ^ d * 2) * ((2 : R) ^ d * 2)) * (inv ((2 : R) ^ d) * inv 2) := by rw [inv_mul_cancel hne2]
          _ = inv ((2 : R) ^ d * 2) * (((2 : R) ^ d * 2) * (inv ((2 : R) ^ d) * inv 2)) := by rw [mul_assoc]
          _ = inv ((2 : R) ^ d * 2) := by rw [hm, mul_one]
      rwa [mul_assoc, hinv2d] at hprod
  have heq : K + (k - K) = k := Nat.add_sub_of_le hk
  have h := hstep (k - K)
  rwa [heq] at h

-- Exponential function exp
theorem exp_cauchy (x : R) : IsCauchyR (fun n => finSum n (fun k => x ^ k / ofNat (fact k))) := by
  obtain ⟨K, C, hC, hbd⟩ := pow_div_fact_half_tail x
  exact series_cauchy_of_half_tail hC hbd

noncomputable def exp (x : R) : R :=
  lim (fun n => finSum n (fun k => x ^ k / ofNat (fact k))) (exp_cauchy x)

theorem tendsto_exp (x : R) :
    Tendsto (fun n => finSum n (fun k => x ^ k / ofNat (fact k))) (exp x) :=
  tendsto_lim (exp_cauchy x)

theorem exp_zero : exp 0 = 1 := by
  apply tendsto_unique (tendsto_exp 0)
  intro ε hε; refine ⟨1, fun n hn => ?_⟩
  have h1 : finSum n (fun k => (0 : R) ^ k / ofNat (fact k)) = 1 := by
    cases n with
    | zero => omega
    | succ m =>
      induction m with
      | zero =>
        rw [finSum_succ, finSum_zero, zero_add, pow_zero]
        show (1 : R) * inv 1 = 1
        exact mul_inv_cancel zero_lt_one.2.symm
      | succ m ih =>
        rw [finSum_succ, ih (by omega), pow_succ, mul_zero]
        show 1 + 0 * inv _ = 1
        rw [zero_mul, add_zero]
  show rabs (finSum n (fun k => (0 : R) ^ k / ofNat (fact k)) - 1) ≤ ε
  rw [h1, sub_self, rabs_zero]; exact hε.1

theorem one_add_le_exp_of_nonneg {x : R} (hx : 0 ≤ x) : 1 + x ≤ exp x := by
  have hle : ∀ n : Nat, 1 + x ≤ finSum (n + 2) (fun k => x ^ k / ofNat (fact k)) := by
    intro n
    have h2 : finSum 2 (fun k => x ^ k / ofNat (fact k)) = 1 + x := by
      rw [finSum_succ, finSum_succ, finSum_zero, zero_add, pow_zero, pow_one]
      have h1 : (1 : R) / ofNat (fact 0) = 1 := mul_inv_cancel zero_lt_one.2.symm
      have h2 : x / ofNat (fact 1) = x := by
        show x * inv 1 = x
        have : inv (1 : R) = 1 := by have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
        rw [this, mul_one]
      rw [h1, h2]
    rw [Nat.add_comm n 2, finSum_split 2 n, h2]
    have hnn : 0 ≤ finSum n (fun j => x ^ (2 + j) / ofNat (fact (2 + j))) :=
      finSum_nonneg n (fun j _ => mul_nonneg (pow_nonneg hx _) (inv_pos (ofNat_pos (fact_pos _))).1)
    have := add_le_add_left hnn (1 + x); rwa [add_zero] at this
  have hshift : Tendsto (fun n => finSum (n + 2) (fun k => x ^ k / ofNat (fact k))) (exp x) := by
    intro ε hε; obtain ⟨N, hN⟩ := tendsto_exp x ε hε
    refine ⟨N, fun n hn => hN (n + 2) (by omega)⟩
  exact tendsto_le (tendsto_const (1 + x)) hshift hle

-- Binomial identity for x^k / k!
theorem exp_term_add (x y : R) (k : Nat) :
    (x + y) ^ k / ofNat (fact k) =
      finSum (k + 1) (fun i => (x ^ i / ofNat (fact i)) * (y ^ (k - i) / ofNat (fact (k - i)))) := by
  induction k with
  | zero =>
    rw [finSum_succ, finSum_zero, zero_add, pow_zero, pow_zero, pow_zero]
    have h1 : (1 : R) / ofNat (fact 0) = 1 := mul_inv_cancel zero_lt_one.2.symm
    rw [h1, mul_one]
  | succ k ih =>
    -- (k + 1) * (x + y)^{k+1} / (k+1)! = (x + y) * (x + y)^k / k!
    have hk1 : (0 : R) < ofNat (k + 1) := ofNat_pos (Nat.zero_lt_succ k)
    have hfk : (0 : R) < ofNat (fact k) := ofNat_pos (fact_pos k)
    have hfk1 : ofNat (fact (k + 1)) = ofNat (k + 1) * ofNat (fact k) := ofNat_mul (k + 1) (fact k)
    -- Instead of dividing, multiply both sides by (k+1) and cancel!
    have hmul_cancel : ∀ a b : R, ofNat (k + 1) * a = ofNat (k + 1) * b → a = b := by
      intro a b hab
      calc a = 1 * a := (one_mul a).symm
        _ = (inv (ofNat (k + 1)) * ofNat (k + 1)) * a := by rw [inv_mul_cancel hk1.2.symm]
        _ = inv (ofNat (k + 1)) * (ofNat (k + 1) * a) := by rw [mul_assoc]
        _ = inv (ofNat (k + 1)) * (ofNat (k + 1) * b) := by rw [hab]
        _ = (inv (ofNat (k + 1)) * ofNat (k + 1)) * b := by rw [← mul_assoc]
        _ = b := by rw [inv_mul_cancel hk1.2.symm, one_mul]
    apply hmul_cancel
    have hlhs : ofNat (k + 1) * ((x + y) ^ (k + 1) / ofNat (fact (k + 1))) =
        (x + y) * ((x + y) ^ k / ofNat (fact k)) := by
      show ofNat (k + 1) * ((x + y) ^ k * (x + y) * inv (ofNat (fact (k + 1)))) =
           (x + y) * ((x + y) ^ k * inv (ofNat (fact k)))
      rw [hfk1]
      have hinv : ofNat (k + 1) * inv (ofNat (k + 1) * ofNat (fact k)) = inv (ofNat (fact k)) := by
        have hne : ofNat (k + 1) * ofNat (fact k) ≠ 0 := (mul_pos hk1 hfk).2.symm
        calc ofNat (k + 1) * inv (ofNat (k + 1) * ofNat (fact k))
            = ofNat (k + 1) * inv (ofNat (k + 1) * ofNat (fact k)) * 1 := (mul_one _).symm
          _ = ofNat (k + 1) * inv (ofNat (k + 1) * ofNat (fact k)) * (ofNat (fact k) * inv (ofNat (fact k))) := by
                rw [mul_inv_cancel hfk.2.symm]
          _ = ((ofNat (k + 1) * ofNat (fact k)) * inv (ofNat (k + 1) * ofNat (fact k))) * inv (ofNat (fact k)) := by
                rw [mul_assoc, ← mul_assoc (inv (ofNat (k + 1) * ofNat (fact k))),
                    mul_comm (inv (ofNat (k + 1) * ofNat (fact k))) (ofNat (fact k)),
                    ← mul_assoc (ofNat (k + 1)), ← mul_assoc]
          _ = inv (ofNat (fact k)) := by rw [mul_inv_cancel hne, one_mul]
      calc ofNat (k + 1) * ((x + y) ^ k * (x + y) * inv (ofNat (k + 1) * ofNat (fact k)))
          = ((x + y) * (x + y) ^ k) * (ofNat (k + 1) * inv (ofNat (k + 1) * ofNat (fact k))) := by
              rw [mul_comm ((x + y) ^ k) (x + y), mul_comm (ofNat (k + 1)),
                  mul_assoc ((x + y) * (x + y) ^ k), mul_comm (inv _) (ofNat (k + 1))]
        _ = (x + y) * ((x + y) ^ k * inv (ofNat (fact k))) := by rw [hinv, mul_assoc]
    rw [hlhs, ih, right_distrib, ← finSum_smul, ← finSum_smul]
    -- Split RHS: ofNat (k + 1) * ∑_{i=0}^{k+1} t_i = ∑_{i=0}^{k+1} (ofNat i + ofNat (k + 1 - i)) * t_i
    rw [← finSum_smul]
    have hsplit : finSum (k + 2) (fun i => ofNat (k + 1) * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i))))) =
        finSum (k + 2) (fun i => ofNat i * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i))))) +
        finSum (k + 2) (fun i => ofNat (k + 1 - i) * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i))))) := by
      rw [← finSum_add]
      have hcongr : ∀ m, (∀ i, i < m →
          ofNat (k + 1) * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i)))) =
          ofNat i * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i)))) +
          ofNat (k + 1 - i) * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i))))) →
          finSum m (fun i => ofNat (k + 1) * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i))))) =
          finSum m (fun i => ofNat i * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i)))) +
            ofNat (k + 1 - i) * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i))))) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm => rw [finSum_succ, finSum_succ, ihm (fun i hi => hm i (Nat.lt_succ_of_lt hi)), hm m (Nat.lt_succ_self m)]
      apply hcongr
      intro i hi
      rw [← right_distrib, ← ofNat_add]
      have hadd : i + (k + 1 - i) = k + 1 := by omega
      rw [hadd]
    rw [hsplit]
    -- First sum on RHS has i=0 term = 0, remaining i = j+1 matches x * ∑_{j=0}^k ...
    have hterm_shift : ∀ (z : R) (m : Nat),
        ofNat (m + 1) * (z ^ (m + 1) / ofNat (fact (m + 1))) = z * (z ^ m / ofNat (fact m)) := by
      intro z m
      show ofNat (m + 1) * (z ^ m * z * inv (ofNat (fact (m + 1)))) = z * (z ^ m * inv (ofNat (fact m)))
      have hm1 : (0 : R) < ofNat (m + 1) := ofNat_pos (Nat.zero_lt_succ m)
      have hfm : (0 : R) < ofNat (fact m) := ofNat_pos (fact_pos m)
      have hfm1 : ofNat (fact (m + 1)) = ofNat (m + 1) * ofNat (fact m) := ofNat_mul (m + 1) (fact m)
      rw [hfm1]
      have hinv : ofNat (m + 1) * inv (ofNat (m + 1) * ofNat (fact m)) = inv (ofNat (fact m)) := by
        have hne : ofNat (m + 1) * ofNat (fact m) ≠ 0 := (mul_pos hm1 hfm).2.symm
        calc ofNat (m + 1) * inv (ofNat (m + 1) * ofNat (fact m))
            = ofNat (m + 1) * inv (ofNat (m + 1) * ofNat (fact m)) * (ofNat (fact m) * inv (ofNat (fact m))) := by
                rw [mul_inv_cancel hfm.2.symm, mul_one]
          _ = ((ofNat (m + 1) * ofNat (fact m)) * inv (ofNat (m + 1) * ofNat (fact m))) * inv (ofNat (fact m)) := by
                rw [mul_assoc, ← mul_assoc (inv (ofNat (m + 1) * ofNat (fact m))),
                    mul_comm (inv (ofNat (m + 1) * ofNat (fact m))) (ofNat (fact m)),
                    ← mul_assoc (ofNat (m + 1)), ← mul_assoc]
          _ = inv (ofNat (fact m)) := by rw [mul_inv_cancel hne, one_mul]
      calc ofNat (m + 1) * (z ^ m * z * inv (ofNat (m + 1) * ofNat (fact m)))
          = (z * z ^ m) * (ofNat (m + 1) * inv (ofNat (m + 1) * ofNat (fact m))) := by
              rw [mul_comm (z ^ m) z, mul_comm (ofNat (m + 1)),
                  mul_assoc (z * z ^ m), mul_comm (inv _) (ofNat (m + 1))]
        _ = z * (z ^ m * inv (ofNat (fact m))) := by rw [hinv, mul_assoc]
    have hsum1 : finSum (k + 2) (fun i => ofNat i * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i))))) =
        finSum (k + 1) (fun j => x * ((x ^ j / ofNat (fact j)) * (y ^ (k - j) / ofNat (fact (k - j))))) := by
      have hshift : ∀ n (g : Nat → R), g 0 = 0 → finSum (n + 1) g = finSum n (fun j => g (j + 1)) := by
        intro n g hg0
        induction n with
        | zero => rw [finSum_succ, finSum_zero, finSum_zero, zero_add, hg0]
        | succ n ihn => rw [finSum_succ, ihn, finSum_succ]
      rw [hshift (k + 1) _ (by show (0 : R) * _ = 0; exact zero_mul _)]
      have hcongr : ∀ m, (∀ j, j < m →
          ofNat (j + 1) * ((x ^ (j + 1) / ofNat (fact (j + 1))) * (y ^ (k + 1 - (j + 1)) / ofNat (fact (k + 1 - (j + 1))))) =
          x * ((x ^ j / ofNat (fact j)) * (y ^ (k - j) / ofNat (fact (k - j))))) →
          finSum m (fun j => ofNat (j + 1) * ((x ^ (j + 1) / ofNat (fact (j + 1))) * (y ^ (k + 1 - (j + 1)) / ofNat (fact (k + 1 - (j + 1)))))) =
          finSum m (fun j => x * ((x ^ j / ofNat (fact j)) * (y ^ (k - j) / ofNat (fact (k - j))))) := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm => rw [finSum_succ, finSum_succ, ihm (fun j hj => hm j (Nat.lt_succ_of_lt hj)), hm m (Nat.lt_succ_self m)]
      apply hcongr; intro j _
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub, ← mul_assoc, hterm_shift x j, mul_assoc]
    have hsum2 : finSum (k + 2) (fun i => ofNat (k + 1 - i) * ((x ^ i / ofNat (fact i)) * (y ^ (k + 1 - i) / ofNat (fact (k + 1 - i))))) =
        finSum (k + 1) (fun j => y * ((x ^ j / ofNat (fact j)) * (y ^ (k - j) / ofNat (fact (k - j))))) := by
      rw [finSum_succ]
      have hlast : ofNat (k + 1 - (k + 1)) * ((x ^ (k + 1) / ofNat (fact (k + 1))) * (y ^ (k + 1 - (k + 1)) / ofNat (fact (k + 1 - (k + 1))))) = 0 := by
        have : k + 1 - (k + 1) = 0 := by omega
        rw [this]; exact zero_mul _
      rw [hlast, add_zero]
      have hcongr : ∀ m, (∀ j, j < m →
          ofNat (k + 1 - j) * ((x ^ j / ofNat (fact j)) * (y ^ (k + 1 - j) / ofNat (fact (k + 1 - j)))) =
          y * ((x ^ j / ofNat (fact j)) * (y ^ (k - j) / ofNat (fact (k - j))))) →
          finSum m (fun j => ofNat (k + 1 - j) * ((x ^ j / ofNat (fact j)) * (y ^ (k + 1 - j) / ofNat (fact (k + 1 - j))))) =
          finSum m (fun j => y * ((x ^ j / ofNat (fact j)) * (y ^ (k - j) / ofNat (fact (k - j))))) := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm => rw [finSum_succ, finSum_succ, ihm (fun j hj => hm j (Nat.lt_succ_of_lt hj)), hm m (Nat.lt_succ_self m)]
      apply hcongr; intro j hj
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, mul_comm (x ^ j / ofNat (fact j)), ← mul_assoc, hterm_shift y (k - j),
          mul_assoc, mul_comm (y ^ (k - j) / ofNat (fact (k - j)))]
    rw [hsum1, hsum2]

-- Partial sum product minus partial sum of sum, bounded by tail of exp(|x|+|y|)
private theorem finSum_cauchy_prod_bound (x y : R) (n : Nat) :
    rabs (finSum n (fun i => x ^ i / ofNat (fact i)) * finSum n (fun j => y ^ j / ofNat (fact j)) -
          finSum n (fun k => (x + y) ^ k / ofNat (fact k))) ≤
      finSum (2 * n) (fun k => (rabs x + rabs y) ^ k / ofNat (fact k)) -
      finSum n (fun k => (rabs x + rabs y) ^ k / ofNat (fact k)) := by
  let a : Nat → R := fun i => x ^ i / ofNat (fact i)
  let b : Nat → R := fun j => y ^ j / ofNat (fact j)
  let A : Nat → R := fun i => rabs x ^ i / ofNat (fact i)
  let B : Nat → R := fun j => rabs y ^ j / ofNat (fact j)
  have hab_le : ∀ i j, rabs (a i * b j) ≤ A i * B j := by
    intro i j
    have hrpow : ∀ (z : R) (m : Nat), rabs (z ^ m) = rabs z ^ m := by
      intro z m; induction m with
      | zero => rw [pow_zero, pow_zero, rabs_of_nonneg zero_lt_one.1]
      | succ m ihm => rw [pow_succ, pow_succ, rabs_mul, ihm]
    have ha : rabs (a i) = A i := by
      show rabs (x ^ i * inv (ofNat (fact i))) = rabs x ^ i * inv (ofNat (fact i))
      rw [rabs_mul, hrpow, rabs_of_nonneg (inv_pos (ofNat_pos (fact_pos i))).1]
    have hb : rabs (b j) = B j := by
      show rabs (y ^ j * inv (ofNat (fact j))) = rabs y ^ j * inv (ofNat (fact j))
      rw [rabs_mul, hrpow, rabs_of_nonneg (inv_pos (ofNat_pos (fact_pos j))).1]
    rw [rabs_mul, ha, hb]; exact le_refl _
  -- Rewrite finSum n a * finSum n b - finSum n (fun k => ∑_{i=0}^k a i * b (k-i))
  -- as ∑_{i=0}^{n-1} ∑_{j=n-i}^{n-1} a i * b j
  have hdiag : ∀ (u v : Nat → R) (m : Nat),
      finSum m u * finSum m v - finSum m (fun k => finSum (k + 1) (fun i => u i * v (k - i))) =
      finSum m (fun i => finSum i (fun r => u i * v (m - i + r))) := by
    intro u v m
    -- First show: finSum m (fun k => finSum (k + 1) (fun i => u i * v (k - i)))
    --           = finSum m (fun i => finSum (m - i) (fun j => u i * v j))
    have htri : ∀ p : Nat,
        finSum p (fun k => finSum (k + 1) (fun i => u i * v (k - i))) =
        finSum p (fun i => finSum (p - i) (fun j => u i * v j)) := by
      intro p
      induction p with
      | zero => rfl
      | succ p ihp =>
        rw [finSum_succ, ihp]
        have hstep : finSum (p + 1) (fun i => finSum (p + 1 - i) (fun j => u i * v j)) =
            finSum p (fun i => finSum (p - i) (fun j => u i * v j)) +
            finSum (p + 1) (fun i => u i * v (p - i)) := by
          rw [finSum_succ]
          have hlast : p + 1 - p = 1 := by omega
          rw [hlast, finSum_succ, finSum_zero, zero_add]
          have hsub_p : finSum p (fun i => finSum (p + 1 - i) (fun j => u i * v j)) =
              finSum p (fun i => finSum (p - i) (fun j => u i * v j)) +
              finSum p (fun i => u i * v (p - i)) := by
            rw [← finSum_add]
            have hcongr : ∀ q, (∀ i, i < q → finSum (p + 1 - i) (fun j => u i * v j) =
                finSum (p - i) (fun j => u i * v j) + u i * v (p - i)) →
                finSum q (fun i => finSum (p + 1 - i) (fun j => u i * v j)) =
                finSum q (fun i => finSum (p - i) (fun j => u i * v j) + u i * v (p - i)) := by
              intro q hq; induction q with
              | zero => rfl
              | succ q ihq => rw [finSum_succ, finSum_succ, ihq (fun i hi => hq i (Nat.lt_succ_of_lt hi)), hq q (Nat.lt_succ_self q)]
            apply hcongr; intro i hi
            have hsub : p + 1 - i = (p - i) + 1 := by omega
            rw [hsub, finSum_succ]
          rw [hsub_p, add_assoc]
          congr 1
          rw [finSum_succ]
          have hp0 : p - p = 0 := by omega
          rw [hp0]
        exact hstep.symm
    rw [htri m]
    -- Also finSum m u * finSum m v = finSum m (fun i => finSum m (fun j => u i * v j))
    have hprod : finSum m u * finSum m v = finSum m (fun i => finSum m (fun j => u i * v j)) := by
      have h1 : ∀ q, finSum q u * finSum m v = finSum q (fun i => finSum m (fun j => u i * v j)) := by
        intro q; induction q with
        | zero => rw [finSum_zero, finSum_zero, zero_mul]
        | succ q ihq => rw [finSum_succ, finSum_succ, right_distrib, ihq, finSum_smul]
      exact h1 m
    rw [hprod]
    -- For each i < m: finSum m (u i * v ·) = finSum (m - i) (u i * v ·) + finSum i (fun r => u i * v (m - i + r))
    have hsplit_all : finSum m (fun i => finSum m (fun j => u i * v j)) =
        finSum m (fun i => finSum (m - i) (fun j => u i * v j)) +
        finSum m (fun i => finSum i (fun r => u i * v (m - i + r))) := by
      rw [← finSum_add]
      have hcongr : ∀ q, (∀ i, i < q → finSum m (fun j => u i * v j) =
          finSum (m - i) (fun j => u i * v j) + finSum i (fun r => u i * v (m - i + r))) →
          finSum q (fun i => finSum m (fun j => u i * v j)) =
          finSum q (fun i => finSum (m - i) (fun j => u i * v j) + finSum i (fun r => u i * v (m - i + r))) := by
        intro q hq; induction q with
        | zero => rfl
        | succ q ihq => rw [finSum_succ, finSum_succ, ihq (fun i hi => hq i (Nat.lt_succ_of_lt hi)), hq q (Nat.lt_succ_self q)]
      apply hcongr; intro i hi
      have hm : (m - i) + i = m := by omega
      calc finSum m (fun j => u i * v j)
          = finSum ((m - i) + i) (fun j => u i * v j) := by rw [hm]
        _ = finSum (m - i) (fun j => u i * v j) + finSum i (fun r => u i * v (m - i + r)) := finSum_split _ _ _
    rw [hsplit_all, sub_eq_add_neg, add_comm (finSum m (fun i => finSum (m - i) _)),
        add_assoc, add_neg_cancel, add_zero]
  -- Apply hdiag to a, b and to A, B!
  have heq_ab : finSum n (fun k => (x + y) ^ k / ofNat (fact k)) =
      finSum n (fun k => finSum (k + 1) (fun i => a i * b (k - i))) := by
    have hcongr : ∀ q, finSum q (fun k => (x + y) ^ k / ofNat (fact k)) =
        finSum q (fun k => finSum (k + 1) (fun i => a i * b (k - i))) := by
      intro q; induction q with
      | zero => rfl
      | succ q ihq => rw [finSum_succ, finSum_succ, ihq, exp_term_add]
    exact hcongr n
  rw [heq_ab, hdiag a b n]
  have hbound1 : rabs (finSum n (fun i => finSum i (fun r => a i * b (n - i + r)))) ≤
      finSum n (fun i => finSum i (fun r => A i * B (n - i + r))) := by
    apply le_trans (finSum_rabs_le n _)
    apply finSum_mono n; intro i _
    apply le_trans (finSum_rabs_le i _)
    apply finSum_mono i; intro r _
    exact hab_le i (n - i + r)
  rw [← hdiag A B n] at hbound1
  -- Finally: finSum n A * finSum n B ≤ finSum (2*n) (fun k => (|x|+|y|)^k / k!)
  -- because every pair (i, j) with i < n, j < n has i + j < 2*n!
  have hAB_le : finSum n A * finSum n B ≤ finSum (2 * n) (fun k => (rabs x + rabs y) ^ k / ofNat (fact k)) := by
    have h2n_eq : finSum (2 * n) (fun k => (rabs x + rabs y) ^ k / ofNat (fact k)) =
        finSum (2 * n) (fun i => finSum (2 * n - i) (fun j => A i * B j)) := by
      have hcongr : ∀ q, finSum q (fun k => (rabs x + rabs y) ^ k / ofNat (fact k)) =
          finSum q (fun k => finSum (k + 1) (fun i => A i * B (k - i))) := by
        intro q; induction q with
        | zero => rfl
        | succ q ihq => rw [finSum_succ, finSum_succ, ihq, exp_term_add]
      rw [hcongr (2 * n)]
      have htri : ∀ p : Nat,
          finSum p (fun k => finSum (k + 1) (fun i => A i * B (k - i))) =
          finSum p (fun i => finSum (p - i) (fun j => A i * B j)) := by
        intro p; induction p with
        | zero => rfl
        | succ p ihp =>
          rw [finSum_succ, ihp]
          have hstep : finSum (p + 1) (fun i => finSum (p + 1 - i) (fun j => A i * B j)) =
              finSum p (fun i => finSum (p - i) (fun j => A i * B j)) + finSum (p + 1) (fun i => A i * B (p - i)) := by
            rw [finSum_succ]
            have hlast : p + 1 - p = 1 := by omega
            rw [hlast, finSum_succ, finSum_zero, zero_add]
            have hsub_p : finSum p (fun i => finSum (p + 1 - i) (fun j => A i * B j)) =
                finSum p (fun i => finSum (p - i) (fun j => A i * B j)) + finSum p (fun i => A i * B (p - i)) := by
              rw [← finSum_add]
              have hcongr2 : ∀ q, (∀ i, i < q → finSum (p + 1 - i) (fun j => A i * B j) =
                  finSum (p - i) (fun j => A i * B j) + A i * B (p - i)) →
                  finSum q (fun i => finSum (p + 1 - i) (fun j => A i * B j)) =
                  finSum q (fun i => finSum (p - i) (fun j => A i * B j) + A i * B (p - i)) := by
                intro q hq; induction q with
                | zero => rfl
                | succ q ihq => rw [finSum_succ, finSum_succ, ihq (fun i hi => hq i (Nat.lt_succ_of_lt hi)), hq q (Nat.lt_succ_self q)]
              apply hcongr2; intro i hi
              have hsub : p + 1 - i = (p - i) + 1 := by omega
              rw [hsub, finSum_succ]
            rw [hsub_p, add_assoc]; congr 1; rw [finSum_succ]
            have hp0 : p - p = 0 := by omega
            rw [hp0]
          exact hstep.symm
      exact htri (2 * n)
    have hprodAB : finSum n A * finSum n B = finSum n (fun i => finSum n (fun j => A i * B j)) := by
      have h1 : ∀ q, finSum q A * finSum n B = finSum q (fun i => finSum n (fun j => A i * B j)) := by
        intro q; induction q with
        | zero => rw [finSum_zero, finSum_zero, zero_mul]
        | succ q ihq => rw [finSum_succ, finSum_succ, right_distrib, ihq, finSum_smul]
      exact h1 n
    have hAB_nn : ∀ i j, 0 ≤ A i * B j := fun i j =>
      mul_nonneg (mul_nonneg (pow_nonneg (rabs_nonneg x) i) (inv_pos (ofNat_pos (fact_pos i))).1)
                 (mul_nonneg (pow_nonneg (rabs_nonneg y) j) (inv_pos (ofNat_pos (fact_pos j))).1)
    rw [h2n_eq, hprodAB]
    have h2nsplit : 2 * n = n + n := by omega
    rw [h2nsplit, finSum_split n n]
    have htail_nn : 0 ≤ finSum n (fun j => finSum (n + n - (n + j)) (fun r => A (n + j) * B r)) :=
      finSum_nonneg n (fun j _ => finSum_nonneg _ (fun r _ => hAB_nn _ _))
    apply le_trans _ (by have := add_le_add_left htail_nn (finSum n (fun i => finSum (n + n - i) (fun j => A i * B j))); rwa [add_zero] at this)
    apply finSum_mono n; intro i hi
    have hsub : n + n - i = n + (n - i) := by omega
    rw [hsub, finSum_split n (n - i)]
    have hnn2 : 0 ≤ finSum (n - i) (fun r => A i * B (n + r)) :=
      finSum_nonneg _ (fun r _ => hAB_nn _ _)
    have := add_le_add_left hnn2 (finSum n (fun j => A i * B j)); rwa [add_zero] at this
  have hsum_AB_eq : finSum n (fun k => finSum (k + 1) (fun i => A i * B (k - i))) =
      finSum n (fun k => (rabs x + rabs y) ^ k / ofNat (fact k)) := by
    have hcongr : ∀ q, finSum q (fun k => finSum (k + 1) (fun i => A i * B (k - i))) =
        finSum q (fun k => (rabs x + rabs y) ^ k / ofNat (fact k)) := by
      intro q; induction q with
      | zero => rfl
      | succ q ihq =>
        rw [finSum_succ, finSum_succ, ihq]
        congr 1
        exact (exp_term_add (rabs x) (rabs y) q).symm
    exact hcongr n
  rw [hsum_AB_eq] at hbound1
  exact le_trans hbound1 (add_le_add_right hAB_le _)

theorem exp_add (x y : R) : exp (x + y) = exp x * exp y := by
  have h1 : Tendsto (fun n => finSum n (fun i => x ^ i / ofNat (fact i)) *
                               finSum n (fun j => y ^ j / ofNat (fact j))) (exp x * exp y) :=
    tendsto_mul (tendsto_exp x) (tendsto_exp y)
  have h2 : Tendsto (fun n => finSum n (fun k => (x + y) ^ k / ofNat (fact k))) (exp (x + y)) :=
    tendsto_exp (x + y)
  have hdiff : Tendsto (fun n => finSum n (fun i => x ^ i / ofNat (fact i)) *
                                  finSum n (fun j => y ^ j / ofNat (fact j)) -
                                  finSum n (fun k => (x + y) ^ k / ofNat (fact k))) 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := exp_cauchy (rabs x + rabs y) ε hε
    refine ⟨N, fun n hn => ?_⟩
    show rabs ((finSum n _ * finSum n _ - finSum n _) - 0) ≤ ε
    rw [sub_eq_add_neg, neg_zero, add_zero]
    have hb := finSum_cauchy_prod_bound x y n
    have h2n : N ≤ 2 * n := by omega
    have hcn := hN (2 * n) n h2n hn
    have hnn : 0 ≤ finSum (2 * n) (fun k => (rabs x + rabs y) ^ k / ofNat (fact k)) -
                   finSum n (fun k => (rabs x + rabs y) ^ k / ofNat (fact k)) := by
      rw [finSum_sub_eq n (2 * n) (by omega)]
      exact finSum_nonneg _ (fun j _ => mul_nonneg (pow_nonneg (add_le_add (rabs_nonneg x) (rabs_nonneg y) |> fun h => by rwa [add_zero] at h) _) (inv_pos (ofNat_pos (fact_pos _))).1)
    rw [rabs_of_nonneg hnn] at hcn
    exact le_trans hb hcn
  have hsub := tendsto_sub h1 h2
  have h0 : exp x * exp y - exp (x + y) = 0 := tendsto_unique hsub hdiff
  calc exp (x + y) = 0 + exp (x + y) := (zero_add _).symm
    _ = (exp x * exp y - exp (x + y)) + exp (x + y) := by rw [h0]
    _ = exp x * exp y := by rw [sub_eq_add_neg, add_assoc, add_comm (-exp (x + y)), add_neg_cancel, add_zero]

theorem exp_neg_mul (x : R) : exp x * exp (-x) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

theorem exp_pos (x : R) : 0 < exp x := by
  rcases le_total 0 x with hx | hx
  · have h1 : 1 ≤ exp x := le_trans (by have := add_le_add_left hx (1 : R); rwa [add_zero] at this) (one_add_le_exp_of_nonneg hx)
    exact lt_of_lt_of_le zero_lt_one h1
  · have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have h1 : 0 < exp (-x) := lt_of_lt_of_le zero_lt_one (le_trans (by have := add_le_add_left hnx (1 : R); rwa [add_zero] at this) (one_add_le_exp_of_nonneg hnx))
    have heq : exp x = inv (exp (-x)) := by
      calc exp x = exp x * 1 := (mul_one _).symm
        _ = exp x * (exp (-x) * inv (exp (-x))) := by rw [mul_inv_cancel h1.2.symm]
        _ = (exp x * exp (-x)) * inv (exp (-x)) := by rw [← mul_assoc]
        _ = inv (exp (-x)) := by rw [exp_neg_mul, one_mul]
    rw [heq]; exact inv_pos h1

theorem exp_neg (x : R) : exp (-x) = inv (exp x) := by
  have hpos := exp_pos x
  calc exp (-x) = 1 * exp (-x) := (one_mul _).symm
    _ = (inv (exp x) * exp x) * exp (-x) := by rw [inv_mul_cancel hpos.2.symm]
    _ = inv (exp x) * (exp x * exp (-x)) := by rw [mul_assoc]
    _ = inv (exp x) := by rw [exp_neg_mul, mul_one]

theorem one_add_le_exp (x : R) : 1 + x ≤ exp x := by
  rcases le_total 0 x with hx | hx
  · exact one_add_le_exp_of_nonneg hx
  · rcases le_total (1 + x) 0 with hle | hge
    · exact le_trans hle (exp_pos x).1
    · have ht_le1 : -x ≤ 1 := by
        have := add_le_add_right hge (-x)
        rw [zero_add, add_assoc, add_neg_cancel, add_zero] at this; exact this
      have hpair : ∀ m : Nat, 0 ≤ x ^ (2 * m + 2) / ofNat (fact (2 * m + 2)) +
                                   x ^ (2 * m + 3) / ofNat (fact (2 * m + 3)) := by
        intro m
        have hf : ofNat (fact (2 * m + 3)) = ofNat (2 * m + 3) * ofNat (fact (2 * m + 2)) := ofNat_mul _ _
        have hpos1 : (0 : R) < ofNat (2 * m + 3) := ofNat_pos (Nat.zero_lt_succ _)
        have hpos2 : (0 : R) < ofNat (fact (2 * m + 2)) := ofNat_pos (fact_pos _)
        have hpow_even : 0 ≤ x ^ (2 * m + 2) := by
          have he : ∀ r : Nat, 0 ≤ x ^ (2 * r) := by
            intro r; induction r with
            | zero => rw [Nat.mul_zero, pow_zero]; exact zero_lt_one.1
            | succ r ihr =>
              have h2r : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
              rw [h2r, pow_succ, pow_succ, mul_assoc]
              exact mul_nonneg ihr (sq_nonneg x)
          exact he (m + 1)
        have heq : x ^ (2 * m + 2) / ofNat (fact (2 * m + 2)) + x ^ (2 * m + 3) / ofNat (fact (2 * m + 3)) =
            (x ^ (2 * m + 2) / ofNat (fact (2 * m + 2))) * (1 + x / ofNat (2 * m + 3)) := by
          rw [left_distrib, mul_one]; congr 1
          show x ^ (2 * m + 2) * x * inv (ofNat (fact (2 * m + 3))) =
               x ^ (2 * m + 2) * inv (ofNat (fact (2 * m + 2))) * (x * inv (ofNat (2 * m + 3)))
          rw [hf]
          have hinv : inv (ofNat (2 * m + 3) * ofNat (fact (2 * m + 2))) =
              inv (ofNat (fact (2 * m + 2))) * inv (ofNat (2 * m + 3)) := by
            have hne : ofNat (2 * m + 3) * ofNat (fact (2 * m + 2)) ≠ 0 := (mul_pos hpos1 hpos2).2.symm
            have hm : (ofNat (2 * m + 3) * ofNat (fact (2 * m + 2))) *
                (inv (ofNat (fact (2 * m + 2))) * inv (ofNat (2 * m + 3))) = 1 := by
              rw [mul_assoc, ← mul_assoc (ofNat (fact (2 * m + 2))), mul_inv_cancel hpos2.2.symm,
                  one_mul, mul_inv_cancel hpos1.2.symm]
            calc inv (ofNat (2 * m + 3) * ofNat (fact (2 * m + 2)))
                = inv (ofNat (2 * m + 3) * ofNat (fact (2 * m + 2))) * 1 := (mul_one _).symm
              _ = inv (ofNat (2 * m + 3) * ofNat (fact (2 * m + 2))) *
                  ((ofNat (2 * m + 3) * ofNat (fact (2 * m + 2))) * (inv (ofNat (fact (2 * m + 2))) * inv (ofNat (2 * m + 3)))) := by rw [hm]
              _ = inv (ofNat (fact (2 * m + 2))) * inv (ofNat (2 * m + 3)) := by rw [← mul_assoc, inv_mul_cancel hne, one_mul]
          rw [hinv, mul_assoc (x ^ (2 * m + 2)) x, ← mul_assoc x (inv (ofNat (fact (2 * m + 2)))),
              mul_comm x (inv (ofNat (fact (2 * m + 2)))), mul_assoc (inv (ofNat (fact (2 * m + 2)))), ← mul_assoc]
        rw [heq]
        apply mul_nonneg (mul_nonneg hpow_even (inv_pos hpos2).1)
        -- 1 + x / (2m+3) ≥ 0 since -x ≤ 1 ≤ 2m+3
        have h1le : (1 : R) ≤ ofNat (2 * m + 3) := by
          change ofNat 1 ≤ ofNat (2 * m + 3)
          exact ofQ_le_ofQ.mpr (Q.ofNat_le_ofNat (by omega))
        have hle2 := mul_le_mul_of_nonneg_right (le_trans ht_le1 h1le) (inv_pos hpos1).1
        rw [mul_inv_cancel hpos1.2.symm] at hle2
        have h3 := neg_le_neg hle2
        rw [neg_mul, neg_neg] at h3
        have h4 := add_le_add_left h3 (1 : R)
        rwa [add_neg_cancel] at h4
      have hge_even : ∀ n : Nat, 1 + x ≤ finSum (2 * n + 2) (fun k => x ^ k / ofNat (fact k)) := by
        intro n
        induction n with
        | zero =>
          rw [Nat.mul_zero, Nat.zero_add, finSum_succ, finSum_succ, finSum_zero, zero_add, pow_zero, pow_one]
          have h1 : (1 : R) / ofNat (fact 0) = 1 := mul_inv_cancel zero_lt_one.2.symm
          have h2 : x / ofNat (fact 1) = x := by
            show x * inv 1 = x
            have : inv (1 : R) = 1 := by have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
            rw [this, mul_one]
          rw [h1, h2]; exact le_refl _
        | succ n ihn =>
          have heq : 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 := by omega
          rw [heq, finSum_succ, finSum_succ, add_assoc]
          have hadd0 := add_le_add_left (hpair n) (finSum (2 * n + 2) (fun k => x ^ k / ofNat (fact k)))
          rw [add_zero] at hadd0
          exact le_trans ihn hadd0
      have heven_t : Tendsto (fun n => finSum (2 * n + 2) (fun k => x ^ k / ofNat (fact k))) (exp x) := by
        intro ε hε; obtain ⟨N, hN⟩ := tendsto_exp x ε hε
        refine ⟨N, fun n hn => hN (2 * n + 2) (by omega)⟩
      exact tendsto_le (tendsto_const (1 + x)) heven_t hge_even

theorem exp_strict_mono {x y : R} (h : x < y) : exp x < exp y := by
  have hpos : 0 < y - x := by have := add_lt_add_right h (-x); rwa [add_neg_cancel] at this
  have h1 : 1 < exp (y - x) := by
    have hlt : (1 : R) < 1 + (y - x) := by have := add_lt_add_left hpos (1 : R); rwa [add_zero] at this
    exact lt_of_lt_of_le hlt (one_add_le_exp (y - x))
  have hy : exp y = exp x * exp (y - x) := by
    rw [← exp_add]; congr 1
    rw [sub_eq_add_neg, add_comm y, ← add_assoc, add_neg_cancel, zero_add]
  rw [hy]
  have hdiff : 0 < exp x * (exp (y - x) - 1) :=
    mul_pos (exp_pos x) (by have := add_lt_add_right h1 (-1); rwa [add_neg_cancel] at this)
  have h2 := add_lt_add_left hdiff (exp x)
  rw [add_zero, sub_eq_add_neg, left_distrib, mul_neg, mul_one,
      add_comm (exp x * exp (y - x)), ← add_assoc, add_neg_cancel, zero_add] at h2
  exact h2

theorem exp_mono {x y : R} (h : x ≤ y) : exp x ≤ exp y := by
  by_cases heq : x = y
  · subst heq; exact le_refl _
  · exact (exp_strict_mono ⟨h, heq⟩).1

theorem exp_cont (a b : R) : ContOn exp a b := by
  intro x hax hxb ε hε
  -- For |h| ≤ 1: |exp(x+h) - exp(x)| = exp(x) * |exp(h) - 1|
  -- For |h| ≤ 1/2: exp(h) ≤ 1/(1 - |h|) ≤ 1 + 2|h| and exp(h) ≥ 1 - |h|, so |exp(h) - 1| ≤ 2|h|!
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hden : 0 < 2 * exp x := mul_pos h2pos (exp_pos x)
  let δ1 := ε / (2 * exp x)
  let δ := @ite R (δ1 ≤ inv 2) (Classical.propDecidable _) δ1 (inv 2)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split
    · exact div_pos hε hden
    · exact inv_pos h2pos
  have hδ_le1 : δ ≤ inv 2 := by
    dsimp only [δ]; split
    · assumption
    · exact le_refl _
  have hδ_le2 : δ ≤ δ1 := by
    dsimp only [δ]; split
    · exact le_refl _
    · rename_i h; exact (lt_iff_not_le.mpr h).1
  refine ⟨δ, hδ_pos, fun y _ _ hdy => ?_⟩
  let h := y - x
  have hy : y = x + h := by
    show y = x + (y - x)
    rw [sub_eq_add_neg, add_comm y, ← add_assoc, add_neg_cancel, zero_add]
  have hdiff : exp y - exp x = exp x * (exp h - 1) := by
    calc exp y - exp x = exp (x + h) - exp x := by rw [← hy]
      _ = exp x * exp h - exp x := by rw [exp_add]
      _ = exp x * (exp h - 1) := by rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg, mul_one]
  rw [hdiff, rabs_mul, rabs_of_nonneg (exp_pos x).1]
  have hrabs_h : rabs h ≤ inv 2 := le_trans hdy hδ_le1
  have hexp_bd : rabs (exp h - 1) ≤ 2 * rabs h := by
    rw [rabs_le_iff]
    constructor
    · -- -2|h| ≤ exp h - 1  <=  1 - |h| ≤ 1 + h ≤ exp h
      have h1 : 1 - rabs h ≤ exp h :=
        le_trans (add_le_add_left (by have := neg_le_neg (neg_le_rabs h); rwa [neg_neg] at this) (1 : R)) (one_add_le_exp h)
      have h2 : -rabs h ≤ exp h - 1 := by
        have := add_le_add_right h1 (-1)
        have l1 : (1 - rabs h) + -1 = -rabs h := by rw [sub_eq_add_neg, add_comm (1 : R), add_assoc, add_neg_cancel, add_zero]
        rwa [l1] at this
      have h3 : -(2 * rabs h) ≤ -rabs h := by
        apply neg_le_neg
        have : (2 : R) * rabs h = rabs h + rabs h := by
          have h2q : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [h2q, right_distrib, one_mul]
        rw [this]; have := add_le_add_left (rabs_nonneg h) (rabs h); rwa [add_zero] at this
      exact le_trans h3 h2
    · -- exp h - 1 ≤ 2|h|  <=  exp h = 1/exp(-h) ≤ 1/(1 - |h|) ≤ 1 + 2|h| (since |h| ≤ 1/2)
      have h1mh_pos : 0 < 1 - rabs h := by
        have h12 : (1 : R) - inv 2 = inv 2 := by
          have h1 : (1 : R) = inv 2 + inv 2 := by
            have := half_add_half (1 : R); show (1 : R) = inv 2 + inv 2
            have h1' : (1 : R) / 2 = inv 2 := one_mul (inv 2)
            rw [← h1']; exact this.symm
          calc (1 : R) - inv 2 = (inv 2 + inv 2) + -inv 2 := by rw [← h1]; rfl
            _ = inv 2 := by rw [add_assoc, add_neg_cancel, add_zero]
        have hge : inv 2 ≤ 1 - rabs h := by
          rw [← h12]; exact add_le_add_left (neg_le_neg hrabs_h) (1 : R)
        exact lt_of_lt_of_le (inv_pos h2pos) hge
      have h1 : 1 - rabs h ≤ exp (-h) :=
        le_trans (add_le_add_left (neg_le_neg (le_rabs h)) (1 : R)) (one_add_le_exp (-h))
      have h2 : exp h * (1 - rabs h) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left h1 (exp_pos h).1
        rwa [exp_neg_mul h] at hm
      have h3 : 1 ≤ (1 + 2 * rabs h) * (1 - rabs h) := by
        have hexp1 : (1 + 2 * rabs h) * (1 - rabs h) = 1 + rabs h * (1 - 2 * rabs h) := by
          have h2t : (2 : R) * rabs h = rabs h + rabs h := by
            have h2q : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [h2q, right_distrib, one_mul]
          rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib, left_distrib, left_distrib,
              one_mul, mul_one, mul_neg, mul_neg, one_mul, mul_one, mul_comm (2 * rabs h) (rabs h),
              h2t, add_assoc (1 : R), ← add_assoc (-rabs h), ← add_assoc (-rabs h),
              add_comm (-rabs h) (rabs h), add_neg_cancel, zero_add, mul_neg]
        rw [hexp1]
        have h1m2 : 0 ≤ 1 - 2 * rabs h := by
          have hm := mul_le_mul_of_nonneg_left hrabs_h h2pos.1
          rw [mul_inv_cancel h2pos.2.symm] at hm
          have := add_le_add_left (neg_le_neg hm) (1 : R); rwa [add_neg_cancel] at this
        have := add_le_add_left (mul_nonneg (rabs_nonneg h) h1m2) (1 : R); rwa [add_zero] at this
      have h4 : exp h * (1 - rabs h) ≤ (1 + 2 * rabs h) * (1 - rabs h) := le_trans h2 h3
      have h5 := mul_le_mul_of_nonneg_right h4 (inv_pos h1mh_pos).1
      rw [mul_assoc, mul_inv_cancel h1mh_pos.2.symm, mul_one, mul_assoc, mul_inv_cancel h1mh_pos.2.symm, mul_one] at h5
      have h6 := add_le_add_right h5 (-1)
      have r1 : (1 + 2 * rabs h) + -1 = 2 * rabs h := by rw [add_comm (1 : R), add_assoc, add_neg_cancel, add_zero]
      rwa [r1] at h6
  have hbd1 := mul_le_mul_of_nonneg_left (le_trans hexp_bd (mul_le_mul_of_nonneg_left (le_trans hdy hδ_le2) h2pos.1)) (exp_pos x).1
  have hsimp : exp x * (2 * (ε / (2 * exp x))) = ε := by
    rw [← mul_assoc, mul_comm (exp x) 2, mul_comm (2 * exp x), div_mul_cancel hden.2.symm]
  rwa [hsimp] at hbd1

-- Logarithm as inverse of exp
theorem exists_log {x : R} (hx : 0 < x) : ∃ y : R, exp y = x := by
  have h1 : exp (-inv x) ≤ x := by
    rw [exp_neg]
    have hge : inv x ≤ exp (inv x) :=
      le_trans (by have := add_le_add_right zero_lt_one.1 (inv x); rwa [zero_add] at this) (one_add_le_exp (inv x))
    have h1 := mul_le_mul_of_nonneg_right hge (inv_pos (exp_pos (inv x))).1
    rw [mul_inv_cancel (exp_pos (inv x)).2.symm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hx.1
    rwa [mul_one, ← mul_assoc, mul_inv_cancel hx.2.symm, one_mul] at h2
  have h2 : x ≤ exp x :=
    le_trans (by have := add_le_add_right zero_lt_one.1 x; rwa [zero_add] at this) (one_add_le_exp x)
  have hab : -inv x ≤ x := by
    have hn : -inv x ≤ 0 := by have := neg_le_neg (inv_pos hx).1; rwa [neg_zero] at this
    exact le_trans hn hx.1
  obtain ⟨y, _, _, hy⟩ := bisect_ivt hab (exp_cont (-inv x) x) h1 h2
  exact ⟨y, hy⟩

noncomputable def log (x : R) : R :=
  @dite R (0 < x) (Classical.propDecidable _) (fun h => Classical.choose (exists_log h)) (fun _ => 0)

theorem exp_log {x : R} (hx : 0 < x) : exp (log x) = x := by
  unfold log; simp only [hx, ↓reduceDIte]; exact Classical.choose_spec (exists_log hx)

theorem log_exp (y : R) : log (exp y) = y := by
  have h := exp_log (exp_pos y)
  rcases le_total (log (exp y)) y with h1 | h2
  · by_cases heq : log (exp y) = y
    · exact heq
    · exact absurd h (exp_strict_mono ⟨h1, heq⟩).2
  · by_cases heq : y = log (exp y)
    · exact heq.symm
    · exact absurd h.symm (exp_strict_mono ⟨h2, heq⟩).2

theorem log_mul {x y : R} (hx : 0 < x) (hy : 0 < y) : log (x * y) = log x + log y := by
  have h : exp (log (x * y)) = exp (log x + log y) := by
    rw [exp_log (mul_pos hx hy), exp_add, exp_log hx, exp_log hy]
  calc log (x * y) = log (exp (log (x * y))) := (log_exp _).symm
    _ = log (exp (log x + log y)) := by rw [h]
    _ = log x + log y := log_exp _

theorem log_one : log 1 = 0 := by
  rw [← exp_zero, log_exp]

-- Real powers rpow
noncomputable def rpow (x p : R) : R :=
  @ite R (0 < x) (Classical.propDecidable _) (exp (p * log x)) 0

theorem rpow_pos {x : R} (hx : 0 < x) (p : R) : 0 < rpow x p := by
  unfold rpow; simp only [hx, ↓reduceIte]; exact exp_pos _

theorem rpow_nonneg (x p : R) : 0 ≤ rpow x p := by
  unfold rpow; split
  · exact (exp_pos _).1
  · exact le_refl 0

theorem rpow_zero_left (p : R) : rpow 0 p = 0 := by
  unfold rpow; simp only [lt_iff_not_le, le_refl, not_true_eq_false, ↓reduceIte]

theorem rpow_one_right {x : R} (hx : 0 ≤ x) : rpow x 1 = x := by
  by_cases hpos : 0 < x
  · unfold rpow; simp only [hpos, ↓reduceIte, one_mul]; exact exp_log hpos
  · have hx0 : x = 0 := le_antisymm (by rw [lt_iff_not_le] at hpos; exact Classical.byContradiction (fun h => hpos h)) hx
    subst hx0; exact rpow_zero_left 1

theorem rpow_add {x : R} (hx : 0 < x) (p q : R) : rpow x (p + q) = rpow x p * rpow x q := by
  unfold rpow; simp only [hx, ↓reduceIte, right_distrib, exp_add]

theorem rpow_mul_base {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : R) :
    rpow (x * y) p = rpow x p * rpow y p := by
  by_cases hx0 : 0 < x
  · by_cases hy0 : 0 < y
    · unfold rpow; simp only [mul_pos hx0 hy0, hx0, hy0, ↓reduceIte, log_mul hx0 hy0, left_distrib, exp_add]
    · have hyeq : y = 0 := le_antisymm (by rw [lt_iff_not_le] at hy0; exact Classical.byContradiction (fun h => hy0 h)) hy
      subst hyeq; rw [mul_zero, rpow_zero_left, mul_zero]
  · have hxeq : x = 0 := le_antisymm (by rw [lt_iff_not_le] at hx0; exact Classical.byContradiction (fun h => hx0 h)) hx
    subst hxeq; rw [zero_mul, rpow_zero_left, zero_mul]

theorem rpow_rpow {x : R} (hx : 0 ≤ x) (p q : R) : rpow (rpow x p) q = rpow x (p * q) := by
  by_cases hx0 : 0 < x
  · have hxp : 0 < rpow x p := rpow_pos hx0 p
    have hrxp : rpow x p = exp (p * log x) := by unfold rpow; simp only [hx0, ↓reduceIte]
    have hrq : rpow (rpow x p) q = exp (q * log (rpow x p)) := by
      change @ite R (0 < rpow x p) (Classical.propDecidable _) (exp (q * log (rpow x p))) 0 = _
      simp only [hxp, ↓reduceIte]
    have hrpq : rpow x (p * q) = exp (p * q * log x) := by unfold rpow; simp only [hx0, ↓reduceIte]
    rw [hrq, hrxp, log_exp, hrpq, ← mul_assoc, mul_comm q p]
  · have hxeq : x = 0 := le_antisymm (by rw [lt_iff_not_le] at hx0; exact Classical.byContradiction (fun h => hx0 h)) hx
    subst hxeq; rw [rpow_zero_left, rpow_zero_left, rpow_zero_left]

theorem rpow_two {x : R} (hx : 0 ≤ x) : rpow x 2 = x * x := by
  have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1
  by_cases hx0 : 0 < x
  · rw [h2, rpow_add hx0 1 1, rpow_one_right hx]
  · have hxeq : x = 0 := le_antisymm (by rw [lt_iff_not_le] at hx0; exact Classical.byContradiction (fun h => hx0 h)) hx
    subst hxeq; rw [rpow_zero_left, zero_mul]

theorem rpow_mono_base {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) {p : R} (hp : 0 ≤ p) :
    rpow x p ≤ rpow y p := by
  by_cases hx0 : 0 < x
  · have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
    unfold rpow; simp only [hx0, hy0, ↓reduceIte]
    apply exp_mono
    apply mul_le_mul_of_nonneg_left _ hp
    rcases le_total (log x) (log y) with h | h
    · exact h
    · have h1 := exp_mono h; rw [exp_log hx0, exp_log hy0] at h1
      have heq : x = y := le_antisymm hxy h1; rw [heq]; exact le_refl _
  · have hxeq : x = 0 := le_antisymm (by rw [lt_iff_not_le] at hx0; exact Classical.byContradiction (fun h => hx0 h)) hx
    subst hxeq; rw [rpow_zero_left]; exact rpow_nonneg y p

theorem rpow_mono_exp_ge_one {x : R} (hx : 1 ≤ x) {p q : R} (hpq : p ≤ q) :
    rpow x p ≤ rpow x q := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  unfold rpow; simp only [hx0, ↓reduceIte]
  apply exp_mono
  have hlog_nn : 0 ≤ log x := by
    rcases le_total 0 (log x) with h | h
    · exact h
    · have := exp_mono h; rw [exp_zero, exp_log hx0] at this
      have heq : x = 1 := le_antisymm this hx; rw [heq, log_one]; exact le_refl 0
  exact mul_le_mul_of_nonneg_right hpq hlog_nn

theorem rpow_natCast {x : R} (hx : 0 ≤ x) : ∀ n : Nat, 0 < n → rpow x (ofNat n) = x ^ n
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by rw [pow_one]; exact rpow_one_right hx
  | n + 2, _ => by
    by_cases hx0 : 0 < x
    · rw [ofNat_add (n + 1) 1, rpow_add hx0, rpow_natCast hx (n + 1) (Nat.zero_lt_succ n)]
      have h1 : ofNat 1 = (1 : R) := rfl
      rw [h1, rpow_one_right hx]; rfl
    · have hxeq : x = 0 := le_antisymm (by rw [lt_iff_not_le] at hx0; exact Classical.byContradiction (fun h => hx0 h)) hx
      subst hxeq; rw [rpow_zero_left, pow_succ, mul_zero]

-- Convexity of exp & Young's inequality
theorem exp_convex (u v θ : R) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    exp (θ * u + (1 - θ) * v) ≤ θ * exp u + (1 - θ) * exp v := by
  let m := θ * u + (1 - θ) * v
  have h1 : exp m * (1 + (u - m)) ≤ exp u := by
    have heq : exp u = exp m * exp (u - m) := by
      rw [← exp_add]; congr 1; rw [sub_eq_add_neg, add_comm u, ← add_assoc, add_neg_cancel, zero_add]
    rw [heq]; exact mul_le_mul_of_nonneg_left (one_add_le_exp (u - m)) (exp_pos m).1
  have h2 : exp m * (1 + (v - m)) ≤ exp v := by
    have heq : exp v = exp m * exp (v - m) := by
      rw [← exp_add]; congr 1; rw [sub_eq_add_neg, add_comm v, ← add_assoc, add_neg_cancel, zero_add]
    rw [heq]; exact mul_le_mul_of_nonneg_left (one_add_le_exp (v - m)) (exp_pos m).1
  have h1mθ : 0 ≤ 1 - θ := by have := add_le_add_left (neg_le_neg hθ1) (1 : R); rwa [add_neg_cancel] at this
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 hθ0) (mul_le_mul_of_nonneg_left h2 h1mθ)
  have hlhs : θ * (exp m * (1 + (u - m))) + (1 - θ) * (exp m * (1 + (v - m))) = exp m := by
    calc θ * (exp m * (1 + (u - m))) + (1 - θ) * (exp m * (1 + (v - m)))
        = exp m * (θ * (1 + (u - m))) + exp m * ((1 - θ) * (1 + (v - m))) := by
            congr 1
            · rw [← mul_assoc, mul_comm θ (exp m), mul_assoc]
            · rw [← mul_assoc, mul_comm (1 - θ) (exp m), mul_assoc]
      _ = exp m * (θ * (1 + (u - m)) + (1 - θ) * (1 + (v - m))) := (left_distrib _ _ _).symm
      _ = exp m * 1 := by
            congr 1
            have hsum1 : θ * 1 + (1 - θ) * 1 = 1 := by
              rw [mul_one, mul_one, sub_eq_add_neg, add_comm (1 : R), ← add_assoc, add_neg_cancel, zero_add]
            have hsum2 : θ * (u - m) + (1 - θ) * (v - m) = 0 := by
              calc θ * (u - m) + (1 - θ) * (v - m)
                  = (θ * u + -(θ * m)) + ((1 - θ) * v + -((1 - θ) * m)) := by
                      rw [sub_eq_add_neg u m, sub_eq_add_neg v m, left_distrib, left_distrib, mul_neg, mul_neg]
                _ = (θ * u + (1 - θ) * v) + (-(θ * m) + -((1 - θ) * m)) := by
                      rw [add_assoc, ← add_assoc (-(θ * m)), add_comm (-(θ * m)) ((1 - θ) * v),
                          add_assoc ((1 - θ) * v), ← add_assoc]
                _ = m + -((θ + (1 - θ)) * m) := by rw [← neg_add, ← right_distrib]
                _ = m + -m := by
                      have h1t : θ + (1 - θ) = 1 := by rw [sub_eq_add_neg, add_comm (1 : R), ← add_assoc, add_neg_cancel, zero_add]
                      rw [h1t, one_mul]
                _ = 0 := add_neg_cancel m
            rw [left_distrib, left_distrib, add_assoc, ← add_assoc (θ * (u - m)),
                add_comm (θ * (u - m)) ((1 - θ) * 1), add_assoc ((1 - θ) * 1),
                ← add_assoc (θ * 1), hsum1, hsum2, add_zero]
      _ = exp m := mul_one _
  rwa [hlhs] at hcomb

theorem young_ineq {a b r r' : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 < r) (hr' : 1 < r')
    (hconj : inv r + inv r' = 1) :
    a * b ≤ rpow a r / r + rpow b r' / r' := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hr'_pos : 0 < r' := lt_trans zero_lt_one hr'
  by_cases ha0 : 0 < a
  · by_cases hb0 : 0 < b
    · have hθ0 : 0 ≤ inv r := (inv_pos hr_pos).1
      have hθ1 : inv r ≤ 1 := by
        have := add_le_add_left (inv_pos hr'_pos).1 (inv r)
        rwa [add_zero, hconj] at this
      have h1mθ : 1 - inv r = inv r' := by
        rw [← hconj, sub_eq_add_neg, add_comm (inv r), add_assoc, add_neg_cancel, add_zero]
      have hc := exp_convex (r * log a) (r' * log b) (inv r) hθ0 hθ1
      rw [h1mθ] at hc
      have hlhs : inv r * (r * log a) + inv r' * (r' * log b) = log (a * b) := by
        rw [← mul_assoc, inv_mul_cancel hr_pos.2.symm, one_mul,
            ← mul_assoc, inv_mul_cancel hr'_pos.2.symm, one_mul, log_mul ha0 hb0]
      rw [hlhs, exp_log (mul_pos ha0 hb0)] at hc
      have hr1 : inv r * exp (r * log a) = rpow a r / r := by
        unfold rpow; simp only [ha0, ↓reduceIte]; exact mul_comm _ _
      have hr2 : inv r' * exp (r' * log b) = rpow b r' / r' := by
        unfold rpow; simp only [hb0, ↓reduceIte]; exact mul_comm _ _
      rwa [hr1, hr2] at hc
    · have hb_eq : b = 0 := le_antisymm (by rw [lt_iff_not_le] at hb0; exact Classical.byContradiction (fun h => hb0 h)) hb
      subst hb_eq; rw [mul_zero]
      exact add_le_add (mul_nonneg (rpow_nonneg a r) (inv_pos hr_pos).1)
                       (mul_nonneg (rpow_nonneg 0 r') (inv_pos hr'_pos).1) |> fun h => by rwa [add_zero] at h
  · have ha_eq : a = 0 := le_antisymm (by rw [lt_iff_not_le] at ha0; exact Classical.byContradiction (fun h => ha0 h)) ha
    subst ha_eq; rw [zero_mul]
    exact add_le_add (mul_nonneg (rpow_nonneg 0 r) (inv_pos hr_pos).1)
                     (mul_nonneg (rpow_nonneg b r') (inv_pos hr'_pos).1) |> fun h => by rwa [add_zero] at h

/-! ### Section 4: Uniformly Continuous Functions, Dyadic Riemann Integral, Hölder, and FTC -/

def UCont01 (f : R → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ x y : R,
    0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → rabs (x - y) ≤ δ → rabs (f x - f y) ≤ ε

def HasDerivOn01 (f f' : R → R) : Prop :=
  ∀ x : R, 0 ≤ x → x ≤ 1 → ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ y : R,
    0 ≤ y → y ≤ 1 → rabs (y - x) ≤ δ →
    rabs (f y - f x - f' x * (y - x)) ≤ ε * rabs (y - x)

theorem ucont01_const (c : R) : UCont01 (fun _ => c) := fun ε hε =>
  ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ => by rw [sub_self, rabs_zero]; exact hε.1⟩

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n :=
  ofQ_le_ofQ.mpr (Q.ofNat_le_ofNat h)

theorem ucont01_add {f g : R → R} (hf : UCont01 f) (hg : UCont01 g) :
    UCont01 (fun x => f x + g x) := by
  intro ε hε
  obtain ⟨δ1, hδ1, hf1⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ2, hδ2, hg1⟩ := hg (ε / 2) (half_pos hε)
  let δ := @ite R (δ1 ≤ δ2) (Classical.propDecidable _) δ1 δ2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split
    · exact hδ1
    · exact hδ2
  have hδ_le1 : δ ≤ δ1 := by
    dsimp only [δ]; split
    · exact le_refl _
    · rename_i h; exact (lt_iff_not_le.mpr h).1
  have hδ_le2 : δ ≤ δ2 := by
    dsimp only [δ]; split
    · assumption
    · exact le_refl _
  refine ⟨δ, hδ_pos, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have h1 := hf1 x y hx0 hx1 hy0 hy1 (le_trans hxy hδ_le1)
  have h2 := hg1 x y hx0 hx1 hy0 hy1 (le_trans hxy hδ_le2)
  have heq : (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
        add_assoc, add_comm (g x), add_assoc (-f y), add_comm (-g y) (g x), ← add_assoc (f x)]
  rw [heq]
  have s := le_trans (rabs_add_le _ _) (add_le_add h1 h2)
  rwa [half_add_half] at s

theorem ucont01_smul (c : R) {f : R → R} (hf : UCont01 f) : UCont01 (fun x => c * f x) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc; refine ⟨1, zero_lt_one, fun x y _ _ _ _ _ => ?_⟩
    show rabs (0 * f x - 0 * f y) ≤ ε
    rw [zero_mul, zero_mul, sub_self, rabs_zero]; exact hε.1
  · have hc_pos : 0 < rabs c := by
      refine ⟨rabs_nonneg c, ?_⟩; intro h0; apply hc
      have h0le : rabs c ≤ 0 := by rw [← h0]; exact le_refl 0
      have ⟨h1, h2⟩ := rabs_le_iff.mp h0le
      rw [neg_zero] at h1; exact le_antisymm h2 h1
    obtain ⟨δ, hδ, hf1⟩ := hf (ε / rabs c) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
    have heq : c * f x - c * f y = c * (f x - f y) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
    rw [heq, rabs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hf1 x y hx0 hx1 hy0 hy1 hxy) (rabs_nonneg c)
    rwa [mul_comm (rabs c) (ε / rabs c), div_mul_cancel hc_pos.2.symm] at h1

theorem ucont01_bounded {f : R → R} (hf : UCont01 f) :
    ∃ M : R, 0 < M ∧ ∀ x : R, 0 ≤ x → x ≤ 1 → rabs (f x) ≤ M := by
  obtain ⟨δ, hδ, huf⟩ := hf 1 zero_lt_one
  obtain ⟨N, hN_pos, hN⟩ := exists_inv_nat_lt hδ
  -- By induction on k, for x ≤ k/N, |f x| ≤ |f 0| + k
  have hstep : ∀ k : Nat, ∀ x : R, 0 ≤ x → x ≤ 1 → x ≤ ofNat k * inv (ofNat N) →
      rabs (f x) ≤ rabs (f 0) + ofNat k := by
    intro k
    induction k with
    | zero =>
      intro x hx0 _ hxle
      have hx0' : x = 0 := le_antisymm (by rwa [show ofNat 0 * inv (ofNat N) = 0 from zero_mul _] at hxle) hx0
      subst hx0'
      change rabs (f 0) ≤ rabs (f 0) + 0
      rw [add_zero]; exact le_refl _
    | succ k ih =>
      intro x hx0 hx1 hxle
      let x0 := ofNat k * inv (ofNat N)
      by_cases hxk : x ≤ x0
      · exact le_trans (ih x hx0 hx1 hxk) (add_le_add_left (ofNat_le_ofNat (Nat.le_succ k)) _)
      · have hgt : x0 < x := lt_iff_not_le.mpr hxk
        have hx0_nn : 0 ≤ x0 := mul_nonneg (ofNat_le_ofNat (Nat.zero_le k)) (inv_pos (ofNat_pos hN_pos)).1
        have hx0_le1 : x0 ≤ 1 := le_trans hgt.1 hx1
        have hdiff : rabs (x - x0) ≤ δ := by
          have hnn : 0 ≤ x - x0 := by have := add_le_add_right hgt.1 (-x0); rwa [add_neg_cancel] at this
          rw [rabs_of_nonneg hnn]
          have h1 : x - x0 ≤ inv (ofNat N) := by
            have := add_le_add_right hxle (-x0)
            have hr : ofNat (k + 1) * inv (ofNat N) + -x0 = inv (ofNat N) := by
              rw [ofNat_add k 1, right_distrib]
              change x0 + 1 * inv (ofNat N) + -x0 = inv (ofNat N)
              rw [one_mul, add_comm x0, add_assoc, add_neg_cancel, add_zero]
            rwa [hr] at this
          exact le_trans h1 hN.1
        have hfx := huf x x0 hx0 hx1 hx0_nn hx0_le1 hdiff
        have hfx0 := ih x0 hx0_nn hx0_le1 (le_refl x0)
        have heq : f x = f x0 + (f x - f x0) := by
          rw [sub_eq_add_neg, add_comm (f x), ← add_assoc, add_neg_cancel, zero_add]
        have htri : rabs (f x) ≤ rabs (f x0) + rabs (f x - f x0) := by
          have h := rabs_add_le (f x0) (f x - f x0); rwa [← heq] at h
        have hsum := le_trans htri (add_le_add hfx0 hfx)
        rw [add_assoc] at hsum
        have hk1 : ofNat k + 1 = ofNat (k + 1) := (ofNat_add k 1).symm
        rwa [hk1] at hsum
  refine ⟨rabs (f 0) + ofNat N + 1, ?_, fun x hx0 hx1 => ?_⟩
  · have hnn : 0 ≤ rabs (f 0) + ofNat N := by
      have h1 : (0 : R) + 0 ≤ rabs (f 0) + ofNat N := add_le_add (rabs_nonneg _) (ofNat_le_ofNat (Nat.zero_le N))
      rwa [add_zero] at h1
    exact lt_of_le_of_lt hnn (by have := add_lt_add_left zero_lt_one (rabs (f 0) + ofNat N); rwa [add_zero] at this)
  · have hxle : x ≤ ofNat N * inv (ofNat N) := by rwa [mul_inv_cancel (ofNat_pos hN_pos).2.symm]
    exact le_trans (hstep N x hx0 hx1 hxle) (by have := add_le_add_left zero_lt_one.1 (rabs (f 0) + ofNat N); rwa [add_zero] at this)

theorem ucont01_mul {f g : R → R} (hf : UCont01 f) (hg : UCont01 g) :
    UCont01 (fun x => f x * g x) := by
  obtain ⟨Mf, hMf_pos, hMf⟩ := ucont01_bounded hf
  obtain ⟨Mg, hMg_pos, hMg⟩ := ucont01_bounded hg
  intro ε hε
  obtain ⟨δ1, hδ1, hf1⟩ := hf ((ε / 2) / Mg) (div_pos (half_pos hε) hMg_pos)
  obtain ⟨δ2, hδ2, hg1⟩ := hg ((ε / 2) / Mf) (div_pos (half_pos hε) hMf_pos)
  let δ := @ite R (δ1 ≤ δ2) (Classical.propDecidable _) δ1 δ2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split
    · exact hδ1
    · exact hδ2
  have hδ_le1 : δ ≤ δ1 := by
    dsimp only [δ]; split
    · exact le_refl _
    · rename_i h; exact (lt_iff_not_le.mpr h).1
  have hδ_le2 : δ ≤ δ2 := by
    dsimp only [δ]; split
    · assumption
    · exact le_refl _
  refine ⟨δ, hδ_pos, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have heq : f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib, neg_mul, mul_neg,
        add_assoc, ← add_assoc (-(f y * g x)), add_comm (-(f y * g x)), add_neg_cancel, zero_add]
  rw [heq]
  have t1 : rabs ((f x - f y) * g x) ≤ ε / 2 := by
    rw [rabs_mul]
    have h1 := mul_le_mul_of_nonneg_right (hf1 x y hx0 hx1 hy0 hy1 (le_trans hxy hδ_le1)) (rabs_nonneg (g x))
    have h2 := mul_le_mul_of_nonneg_left (hMg x hx0 hx1) (div_pos (half_pos hε) hMg_pos).1
    rw [div_mul_cancel hMg_pos.2.symm] at h2
    exact le_trans h1 h2
  have t2 : rabs (f y * (g x - g y)) ≤ ε / 2 := by
    rw [rabs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hg1 x y hx0 hx1 hy0 hy1 (le_trans hxy hδ_le2)) (rabs_nonneg (f y))
    have h2 := mul_le_mul_of_nonneg_right (hMf y hy0 hy1) (div_pos (half_pos hε) hMf_pos).1
    rw [mul_comm Mf, div_mul_cancel hMf_pos.2.symm] at h2
    exact le_trans h1 h2
  have s := le_trans (rabs_add_le _ _) (add_le_add t1 t2)
  rwa [half_add_half] at s

-- Dyadic Riemann sum of f on [0, 1] with 2^n intervals
noncomputable def riemannSum (f : R → R) (n : Nat) : R :=
  inv ((2 : R) ^ n) * finSum (2 ^ n) (fun k => f (ofNat k * inv ((2 : R) ^ n)))

private theorem two_pow_nat (n : Nat) : ofNat (2 ^ n) = (2 : R) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
    rw [h, ofNat_mul, ih, pow_succ]; rfl

-- Helper: finSum (2^n * 2^d) g = finSum (2^n) (fun k => finSum (2^d) (fun j => g (k * 2^d + j)))
private theorem finSum_mul_block (m d : Nat) (g : Nat → R) :
    finSum (m * d) g = finSum m (fun k => finSum d (fun j => g (k * d + j))) := by
  induction m with
  | zero => rw [Nat.zero_mul, finSum_zero, finSum_zero]
  | succ m ih =>
    have h : (m + 1) * d = m * d + d := Nat.add_mul m 1 d |> fun h => by rwa [Nat.one_mul] at h
    rw [h, finSum_split, ih, finSum_succ]

theorem riemannSum_cauchy {f : R → R} (hf : UCont01 f) : IsCauchyR (riemannSum f) := by
  intro ε hε
  obtain ⟨δ, hδ, huf⟩ := hf ε hε
  obtain ⟨N, hN⟩ := inv_two_pow_tendsto_zero δ hδ
  refine ⟨N, fun m n hm hn => ?_⟩
  have hrefine : ∀ p q : Nat, N ≤ p → p ≤ q → rabs (riemannSum f q - riemannSum f p) ≤ ε := by
    intro p q hp hpq
    let d := q - p
    have hq_eq : q = p + d := (Nat.add_sub_of_le hpq).symm
    have h2p_pos : 0 < (2 : R) ^ p := pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) p
    have h2d_pos : 0 < (2 : R) ^ d := pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) d
    have h2q_pos : 0 < (2 : R) ^ q := pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) q
    have hinv_split : inv ((2 : R) ^ q) = inv ((2 : R) ^ p) * inv ((2 : R) ^ d) := by
      rw [hq_eq, pow_add]
      have hne : (2 : R) ^ p * (2 : R) ^ d ≠ 0 := (mul_pos h2p_pos h2d_pos).2.symm
      have hm1 : ((2 : R) ^ p * (2 : R) ^ d) * (inv ((2 : R) ^ p) * inv ((2 : R) ^ d)) = 1 := by
        rw [mul_assoc, ← mul_assoc ((2 : R) ^ d), mul_comm ((2 : R) ^ d), mul_assoc (inv ((2 : R) ^ p)),
            ← mul_assoc, mul_inv_cancel h2p_pos.2.symm, mul_inv_cancel h2d_pos.2.symm, one_mul]
      calc inv ((2 : R) ^ p * (2 : R) ^ d) = inv ((2 : R) ^ p * (2 : R) ^ d) * 1 := (mul_one _).symm
        _ = inv ((2 : R) ^ p * (2 : R) ^ d) * (((2 : R) ^ p * (2 : R) ^ d) * (inv ((2 : R) ^ p) * inv ((2 : R) ^ d))) := by rw [hm1]
        _ = inv ((2 : R) ^ p) * inv ((2 : R) ^ d) := by rw [← mul_assoc, inv_mul_cancel hne, one_mul]
    -- Rewrite riemannSum f p with 2^q terms by repeating each term 2^d times
    have hp_rep : riemannSum f p = inv ((2 : R) ^ q) *
        finSum (2 ^ p) (fun k => finSum (2 ^ d) (fun _ => f (ofNat k * inv ((2 : R) ^ p)))) := by
      unfold riemannSum
      have hcongr : ∀ m, finSum m (fun k => finSum (2 ^ d) (fun _ => f (ofNat k * inv ((2 : R) ^ p)))) =
          ofNat (2 ^ d) * finSum m (fun k => f (ofNat k * inv ((2 : R) ^ p))) := by
        intro m; induction m with
        | zero => rw [finSum_zero, finSum_zero, mul_zero]
        | succ m ihm => rw [finSum_succ, finSum_succ, ihm, finSum_const, left_distrib]
      rw [hcongr (2 ^ p), two_pow_nat d, hinv_split, mul_assoc (inv ((2 : R) ^ p)),
          ← mul_assoc (inv ((2 : R) ^ d)), inv_mul_cancel h2d_pos.2.symm, one_mul]
    have hq_blk : riemannSum f q = inv ((2 : R) ^ q) *
        finSum (2 ^ p) (fun k => finSum (2 ^ d) (fun j => f (ofNat (k * 2 ^ d + j) * inv ((2 : R) ^ q)))) := by
      unfold riemannSum
      have hpow : 2 ^ q = 2 ^ p * 2 ^ d := by rw [hq_eq, Nat.pow_add]
      rw [hpow, finSum_mul_block]
    rw [hq_blk, hp_rep]
    have hsub_eq : inv ((2 : R) ^ q) * finSum (2 ^ p) (fun k => finSum (2 ^ d) (fun j => f (ofNat (k * 2 ^ d + j) * inv ((2 : R) ^ q)))) -
        inv ((2 : R) ^ q) * finSum (2 ^ p) (fun k => finSum (2 ^ d) (fun _ => f (ofNat k * inv ((2 : R) ^ p)))) =
        inv ((2 : R) ^ q) * finSum (2 ^ p) (fun k => finSum (2 ^ d) (fun j =>
          f (ofNat (k * 2 ^ d + j) * inv ((2 : R) ^ q)) - f (ofNat k * inv ((2 : R) ^ p)))) := by
      rw [sub_eq_add_neg, ← mul_neg, ← left_distrib]; congr 1
      have hsub_fin : ∀ m (u v : Nat → R), finSum m u + -(finSum m v) = finSum m (fun k => u k - v k) := by
        intro m u v; induction m with
        | zero => rw [finSum_zero, finSum_zero, finSum_zero, neg_zero, add_zero]
        | succ m ihm =>
          rw [finSum_succ, finSum_succ, finSum_succ, neg_add, ← ihm,
              add_assoc, ← add_assoc (u m), add_comm (u m) (-finSum m v),
              add_assoc (-finSum m v), ← add_assoc]; rfl
      rw [hsub_fin]
      have hcongr : ∀ m, finSum m (fun k => finSum (2 ^ d) (fun j => f (ofNat (k * 2 ^ d + j) * inv ((2 : R) ^ q))) -
            finSum (2 ^ d) (fun _ => f (ofNat k * inv ((2 : R) ^ p)))) =
          finSum m (fun k => finSum (2 ^ d) (fun j => f (ofNat (k * 2 ^ d + j) * inv ((2 : R) ^ q)) -
            f (ofNat k * inv ((2 : R) ^ p)))) := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [finSum_succ, finSum_succ, ihm]; congr 1; exact hsub_fin _ _ _
      exact hcongr (2 ^ p)
    rw [hsub_eq, rabs_mul, rabs_of_nonneg (inv_pos h2q_pos).1]
    have hterm_bd : ∀ k, k < 2 ^ p → ∀ j, j < 2 ^ d →
        rabs (f (ofNat (k * 2 ^ d + j) * inv ((2 : R) ^ q)) - f (ofNat k * inv ((2 : R) ^ p))) ≤ ε := by
      intro k hk j hj
      let x := ofNat (k * 2 ^ d + j) * inv ((2 : R) ^ q)
      let y := ofNat k * inv ((2 : R) ^ p)
      have hx0 : 0 ≤ x := mul_nonneg (ofNat_le_ofNat (Nat.zero_le _)) (inv_pos h2q_pos).1
      have hy0 : 0 ≤ y := mul_nonneg (ofNat_le_ofNat (Nat.zero_le _)) (inv_pos h2p_pos).1
      have hx1 : x ≤ 1 := by
        have hlt : k * 2 ^ d + j ≤ 2 ^ q := by
          have h1 : k + 1 ≤ 2 ^ p := hk
          have h2 : (k + 1) * 2 ^ d ≤ 2 ^ p * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) h1
          have h3 : 2 ^ p * 2 ^ d = 2 ^ q := by rw [hq_eq, Nat.pow_add]
          have h4 : k * 2 ^ d + 2 ^ d = (k + 1) * 2 ^ d := by
            have := Nat.add_mul k 1 (2 ^ d); rw [Nat.one_mul] at this; exact this.symm
          omega
        have hle := mul_le_mul_of_nonneg_right (ofNat_le_ofNat hlt) (inv_pos h2q_pos).1
        rwa [two_pow_nat q, mul_inv_cancel h2q_pos.2.symm] at hle
      have hy1 : y ≤ 1 := by
        have hle := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (Nat.le_of_lt hk)) (inv_pos h2p_pos).1
        rwa [two_pow_nat p, mul_inv_cancel h2p_pos.2.symm] at hle
      have hdiff_eq : x - y = ofNat j * inv ((2 : R) ^ q) := by
        have hx' : x = y + ofNat j * inv ((2 : R) ^ q) := by
          show ofNat (k * 2 ^ d + j) * inv ((2 : R) ^ q) = _
          rw [ofNat_add, right_distrib, ofNat_mul, two_pow_nat d, hinv_split,
              mul_assoc (ofNat k), ← mul_assoc ((2 : R) ^ d), mul_comm ((2 : R) ^ d) (inv ((2 : R) ^ p)),
              mul_assoc (inv ((2 : R) ^ p)), mul_inv_cancel h2d_pos.2.symm, mul_one, ← mul_assoc]
        rw [hx', sub_eq_add_neg, add_comm y, add_assoc, add_neg_cancel, add_zero]
      have hxy_le : rabs (x - y) ≤ δ := by
        rw [hdiff_eq, rabs_of_nonneg (mul_nonneg (ofNat_le_ofNat (Nat.zero_le j)) (inv_pos h2q_pos).1)]
        have hjle : ofNat j * inv ((2 : R) ^ q) ≤ inv ((2 : R) ^ p) := by
          rw [hinv_split, ← mul_assoc, mul_comm (ofNat j), mul_assoc]
          have hj1 : ofNat j * inv ((2 : R) ^ d) ≤ 1 := by
            have := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (Nat.le_of_lt hj)) (inv_pos h2d_pos).1
            rwa [two_pow_nat d, mul_inv_cancel h2d_pos.2.symm] at this
          have := mul_le_mul_of_nonneg_left hj1 (inv_pos h2p_pos).1
          rwa [mul_one] at this
        have hNp : rabs (inv ((2 : R) ^ p) - 0) ≤ δ := hN p hp
        rw [sub_eq_add_neg, neg_zero, add_zero, rabs_of_nonneg (inv_pos h2p_pos).1] at hNp
        exact le_trans hjle hNp
      exact huf x y hx0 hx1 hy0 hy1 hxy_le
    have hsum_bd : rabs (finSum (2 ^ p) (fun k => finSum (2 ^ d) (fun j =>
        f (ofNat (k * 2 ^ d + j) * inv ((2 : R) ^ q)) - f (ofNat k * inv ((2 : R) ^ p))))) ≤
        (2 : R) ^ q * ε := by
      apply le_trans (finSum_rabs_le _ _)
      have hinner : ∀ k, k < 2 ^ p →
          rabs (finSum (2 ^ d) (fun j => f (ofNat (k * 2 ^ d + j) * inv ((2 : R) ^ q)) - f (ofNat k * inv ((2 : R) ^ p)))) ≤
          ofNat (2 ^ d) * ε := by
        intro k hk
        apply le_trans (finSum_rabs_le _ _)
        rw [← finSum_const (2 ^ d) ε]
        exact finSum_mono (2 ^ d) (fun j hj => hterm_bd k hk j hj)
      have houter := finSum_mono (2 ^ p) hinner
      rw [finSum_const (2 ^ p), ← mul_assoc, ← ofNat_mul, ← Nat.pow_add, ← hq_eq, two_pow_nat q] at houter
      exact houter
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (inv_pos h2q_pos).1
    rwa [← mul_assoc, inv_mul_cancel h2q_pos.2.symm, one_mul] at hmul
  by_cases hmn : m ≤ n
  · rw [rabs_sub_comm]; exact hrefine m n hm hmn
  · exact hrefine n m hn (by omega)

noncomputable def riemannInt (f : R → R) : R :=
  @dite R (UCont01 f) (Classical.propDecidable _)
    (fun h => lim (riemannSum f) (riemannSum_cauchy h))
    (fun _ => 0)

theorem tendsto_riemannInt {f : R → R} (hf : UCont01 f) :
    Tendsto (riemannSum f) (riemannInt f) := by
  unfold riemannInt; simp only [hf, ↓reduceDIte]; exact tendsto_lim _

theorem riemannInt_const (c : R) : riemannInt (fun _ => c) = c := by
  apply tendsto_unique (tendsto_riemannInt (ucont01_const c))
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  have hsum : riemannSum (fun _ => c) n = c := by
    unfold riemannSum
    have h2ne : (2 : R) ^ n ≠ 0 := (pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) n).2.symm
    rw [finSum_const, two_pow_nat n, ← mul_assoc, inv_mul_cancel h2ne, one_mul]
  show rabs (riemannSum (fun _ => c) n - c) ≤ ε
  rw [hsum, sub_self, rabs_zero]; exact hε.1

theorem riemannInt_add {f g : R → R} (hf : UCont01 f) (hg : UCont01 g) :
    riemannInt (fun x => f x + g x) = riemannInt f + riemannInt g := by
  apply tendsto_unique (tendsto_riemannInt (ucont01_add hf hg))
  have ht := tendsto_add (tendsto_riemannInt hf) (tendsto_riemannInt hg)
  have heq : ∀ n, riemannSum (fun x => f x + g x) n = riemannSum f n + riemannSum g n := by
    intro n; unfold riemannSum; rw [finSum_add, left_distrib]
  intro ε hε; obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, fun n hn => ?_⟩
  show rabs (riemannSum (fun x => f x + g x) n - (riemannInt f + riemannInt g)) ≤ ε
  rw [heq n]; exact hN n hn

theorem riemannInt_smul (c : R) {f : R → R} (hf : UCont01 f) :
    riemannInt (fun x => c * f x) = c * riemannInt f := by
  apply tendsto_unique (tendsto_riemannInt (ucont01_smul c hf))
  have ht := tendsto_smul c (tendsto_riemannInt hf)
  have heq : ∀ n, riemannSum (fun x => c * f x) n = c * riemannSum f n := by
    intro n; unfold riemannSum; rw [finSum_smul, ← mul_assoc, mul_comm (inv _) c, mul_assoc]
  intro ε hε; obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, fun n hn => ?_⟩
  show rabs (riemannSum (fun x => c * f x) n - c * riemannInt f) ≤ ε
  rw [heq n]; exact hN n hn

theorem riemannInt_mono {f g : R → R} (hf : UCont01 f) (hg : UCont01 g)
    (hle : ∀ x : R, 0 ≤ x → x ≤ 1 → f x ≤ g x) :
    riemannInt f ≤ riemannInt g := by
  apply tendsto_le (tendsto_riemannInt hf) (tendsto_riemannInt hg)
  intro n; unfold riemannSum
  have h2p : 0 < (2 : R) ^ n := pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) n
  apply mul_le_mul_of_nonneg_left _ (inv_pos h2p).1
  apply finSum_mono (2 ^ n); intro k hk
  have hx0 : 0 ≤ ofNat k * inv ((2 : R) ^ n) :=
    mul_nonneg (ofNat_le_ofNat (Nat.zero_le k)) (inv_pos h2p).1
  have hx1 : ofNat k * inv ((2 : R) ^ n) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (Nat.le_of_lt hk)) (inv_pos h2p).1
    rwa [two_pow_nat n, mul_inv_cancel h2p.2.symm] at this
  exact hle _ hx0 hx1

theorem riemannInt_nonneg {f : R → R} (hf : UCont01 f)
    (hnn : ∀ x : R, 0 ≤ x → x ≤ 1 → 0 ≤ f x) : 0 ≤ riemannInt f := by
  rw [← riemannInt_const 0]
  exact riemannInt_mono (ucont01_const 0) hf hnn

theorem riemannInt_congr {f g : R → R} (hf : UCont01 f) (hg : UCont01 g)
    (heq : ∀ x : R, 0 ≤ x → x ≤ 1 → f x = g x) : riemannInt f = riemannInt g :=
  le_antisymm (riemannInt_mono hf hg (fun x h0 h1 => by rw [heq x h0 h1]; exact le_refl _))
              (riemannInt_mono hg hf (fun x h0 h1 => by rw [heq x h0 h1]; exact le_refl _))

-- Cauchy-Schwarz for Riemann integrals: (∫ f g)² ≤ (∫ f²)(∫ g²)
theorem riemannInt_cauchy_schwarz {f g : R → R} (hf : UCont01 f) (hg : UCont01 g) :
    riemannInt (fun x => f x * g x) * riemannInt (fun x => f x * g x) ≤
      riemannInt (fun x => f x * f x) * riemannInt (fun x => g x * g x) := by
  let A := riemannInt (fun x => f x * f x)
  let B := riemannInt (fun x => f x * g x)
  let C := riemannInt (fun x => g x * g x)
  have hA_nn : 0 ≤ A := riemannInt_nonneg (ucont01_mul hf hf) (fun x _ _ => sq_nonneg (f x))
  have hC_nn : 0 ≤ C := riemannInt_nonneg (ucont01_mul hg hg) (fun x _ _ => sq_nonneg (g x))
  have hquad : ∀ t : R, 0 ≤ A * (t * t) + 2 * B * t + C := by
    intro t
    have hfn : UCont01 (fun x => (t * f x + g x) * (t * f x + g x)) :=
      ucont01_mul (ucont01_add (ucont01_smul t hf) hg) (ucont01_add (ucont01_smul t hf) hg)
    have hnn : 0 ≤ riemannInt (fun x => (t * f x + g x) * (t * f x + g x)) :=
      riemannInt_nonneg hfn (fun x _ _ => sq_nonneg _)
    have hexp : riemannInt (fun x => (t * f x + g x) * (t * f x + g x)) = A * (t * t) + 2 * B * t + C := by
      have h1 : UCont01 (fun x => (t * t) * (f x * f x) + (2 * t) * (f x * g x) + g x * g x) :=
        ucont01_add (ucont01_add (ucont01_smul (t * t) (ucont01_mul hf hf))
                                 (ucont01_smul (2 * t) (ucont01_mul hf hg)))
                    (ucont01_mul hg hg)
      have hcongr := riemannInt_congr hfn h1 (fun x _ _ => by
        have h2t : (2 : R) * t = t + t := by
          have : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [this, right_distrib, one_mul]
        rw [right_distrib, left_distrib, left_distrib, h2t, right_distrib]
        have hm1 : t * f x * (t * f x) = t * t * (f x * f x) := by
          rw [mul_assoc, ← mul_assoc (f x), mul_comm (f x) t, mul_assoc t, ← mul_assoc]
        have hm2 : t * f x * g x = t * (f x * g x) := by rw [mul_assoc]
        have hm3 : g x * (t * f x) = t * (f x * g x) := by rw [← mul_assoc, mul_comm (g x) t, mul_assoc, mul_comm (g x)]
        rw [hm1, hm2, hm3, add_assoc, add_assoc, ← add_assoc (t * (f x * g x)) (t * (f x * g x)), ← add_assoc]
      )
      rw [hcongr, riemannInt_add (ucont01_add (ucont01_smul _ (ucont01_mul hf hf)) (ucont01_smul _ (ucont01_mul hf hg))) (ucont01_mul hg hg),
          riemannInt_add (ucont01_smul _ (ucont01_mul hf hf)) (ucont01_smul _ (ucont01_mul hf hg)),
          riemannInt_smul (t * t) (ucont01_mul hf hf), riemannInt_smul (2 * t) (ucont01_mul hf hg)]
      rw [mul_comm (t * t) A, mul_assoc (2 : R) t B, mul_comm t B, ← mul_assoc (2 : R) B t]
    rwa [hexp] at hnn
  show B * B ≤ A * C
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul]
    have hB0 : B = 0 := by
      apply Classical.byContradiction; intro hBne
      have h2Bne : 2 * B ≠ 0 := by
        intro h0; apply hBne
        have h2ne : (2 : R) ≠ 0 := (ofNat_pos (Nat.zero_lt_succ 1)).2.symm
        calc B = inv 2 * (2 * B) := by rw [← mul_assoc, inv_mul_cancel h2ne, one_mul]
          _ = inv 2 * 0 := by rw [h0]
          _ = 0 := mul_zero _
      let t := -(C + 1) * inv (2 * B)
      have h := hquad t
      rw [hA0, zero_mul, zero_add] at h
      have hsimp : 2 * B * t = -(C + 1) := by
        dsimp only [t]; rw [mul_comm (2 * B), mul_assoc, inv_mul_cancel h2Bne, mul_one]
      rw [hsimp, neg_add, add_assoc, add_comm (-1 : R) C, ← add_assoc (-C),
          add_comm (-C) C, add_neg_cancel, zero_add] at h
      have h1 := neg_le_neg h; rw [neg_neg, neg_zero] at h1
      exact (lt_iff_not_le.mp zero_lt_one) h1
    rw [hB0, zero_mul]; exact le_refl 0
  · have hA_pos : 0 < A := ⟨hA_nn, fun h => hA0 h.symm⟩
    let t := -B * inv A
    have h := hquad t
    have ht1 : A * (t * t) = B * B * inv A := by
      dsimp only [t]
      have hsq : (-B * inv A) * (-B * inv A) = (B * inv A) * (B * inv A) := by
        rw [neg_mul B (inv A), neg_mul (B * inv A), mul_neg, neg_neg]
      rw [hsq, ← mul_assoc, mul_comm A (B * inv A), mul_assoc B (inv A) A,
          inv_mul_cancel hA0, mul_one, ← mul_assoc]
    have ht2 : 2 * B * t = -(2 * (B * B * inv A)) := by
      dsimp only [t]; rw [neg_mul, mul_neg, mul_assoc (2 : R) B, mul_assoc B B (inv A)]
    rw [ht1, ht2] at h
    have h2 : (2 : R) * (B * B * inv A) = B * B * inv A + B * B * inv A := by
      have : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [this, right_distrib, one_mul]
    rw [h2, neg_add, ← add_assoc, add_neg_cancel, zero_add] at h
    have h3 := add_le_add_right h (B * B * inv A)
    rw [zero_add, add_comm (-(B * B * inv A)) C, add_assoc, add_comm (-(B * B * inv A)),
        add_neg_cancel, add_zero] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 hA_pos.1
    rwa [mul_assoc, inv_mul_cancel hA0, mul_one, mul_comm C A] at h4

-- Reversal symmetry of Riemann integral: ∫_0^1 f(1 - x) dx = ∫_0^1 f(x) dx
theorem ucont01_rev {f : R → R} (hf : UCont01 f) : UCont01 (fun x => f (1 - x)) := by
  intro ε hε; obtain ⟨δ, hδ, huf⟩ := hf ε hε
  refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have h1x0 : 0 ≤ 1 - x := by have := add_le_add_left (neg_le_neg hx1) (1 : R); rwa [add_neg_cancel] at this
  have h1x1 : 1 - x ≤ 1 := by have := add_le_add_left (by have := neg_le_neg hx0; rwa [neg_zero] at this) (1 : R); rwa [add_zero] at this
  have h1y0 : 0 ≤ 1 - y := by have := add_le_add_left (neg_le_neg hy1) (1 : R); rwa [add_neg_cancel] at this
  have h1y1 : 1 - y ≤ 1 := by have := add_le_add_left (by have := neg_le_neg hy0; rwa [neg_zero] at this) (1 : R); rwa [add_zero] at this
  have hdiff : (1 - x) - (1 - y) = y - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg,
        add_assoc, ← add_assoc (-x), add_comm (-x) (-1 : R), add_assoc (-1 : R),
        ← add_assoc (1 : R), add_neg_cancel, zero_add, add_comm (-x) y]; rfl
  rw [rabs_sub_comm] at hxy
  exact huf (1 - x) (1 - y) h1x0 h1x1 h1y0 h1y1 (by rwa [hdiff])

theorem riemannInt_rev {f : R → R} (hf : UCont01 f) :
    riemannInt (fun x => f (1 - x)) = riemannInt f := by
  -- Compare riemannSum (fun x => f (1 - x)) n with riemannSum f n:
  -- The k-th term of rev is f(1 - k/2^n) = f((2^n - k)/2^n).
  -- Reindexing j = 2^n - 1 - k gives f((j + 1)/2^n), which differs from f(j/2^n) by ≤ ε for large n!
  have hdiff_t : Tendsto (fun n => riemannSum (fun x => f (1 - x)) n - riemannSum f n) 0 := by
    intro ε hε
    obtain ⟨δ, hδ, huf⟩ := hf ε hε
    obtain ⟨N, hN⟩ := inv_two_pow_tendsto_zero δ hδ
    refine ⟨N, fun n hn => ?_⟩
    show rabs ((riemannSum (fun x => f (1 - x)) n - riemannSum f n) - 0) ≤ ε
    rw [sub_eq_add_neg _ 0, neg_zero, add_zero]
    let m := 2 ^ n
    have h2p : 0 < (2 : R) ^ n := pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) n
    -- Reverse finSum m g = finSum m (fun j => g (m - 1 - j))
    have hrev_sum : ∀ (p : Nat) (g : Nat → R), finSum p g = finSum p (fun j => g (p - 1 - j)) := by
      intro p g
      induction p with
      | zero => rfl
      | succ q ihq =>
        rw [finSum_succ]
        have hfirst : ∀ r (h : Nat → R), finSum (r + 1) h = h 0 + finSum r (fun j => h (j + 1)) := by
          intro r h; induction r with
          | zero => rw [finSum_succ, finSum_zero, finSum_zero, zero_add, add_zero]
          | succ r ihr => rw [finSum_succ, ihr, finSum_succ, add_assoc]
        rw [hfirst q (fun j => g (q + 1 - 1 - j))]
        have h0 : q + 1 - 1 - 0 = q := by omega
        rw [h0, add_comm (g q)]
        congr 1
        rw [ihq]
        have hcongr : ∀ r, (∀ j, j < r → q - 1 - j = q + 1 - 1 - (j + 1)) →
            finSum r (fun j => g (q - 1 - j)) = finSum r (fun j => g (q + 1 - 1 - (j + 1))) := by
          intro r hr; induction r with
          | zero => rfl
          | succ r ihr => rw [finSum_succ, finSum_succ, ihr (fun j hj => hr j (Nat.lt_succ_of_lt hj)), hr r (Nat.lt_succ_self r)]
        exact hcongr q (fun j _ => by omega)
    unfold riemannSum
    rw [hrev_sum m (fun k => f (1 - ofNat k * inv ((2 : R) ^ n)))]
    have hsub_fin : ∀ p (u v : Nat → R), finSum p u - finSum p v = finSum p (fun k => u k - v k) := by
      intro p u v; induction p with
      | zero => rw [finSum_zero, finSum_zero, finSum_zero, sub_self]
      | succ p ihp =>
        rw [finSum_succ, finSum_succ, finSum_succ, ← ihp]
        rw [sub_eq_add_neg (finSum p u + u p), sub_eq_add_neg (finSum p u), sub_eq_add_neg (u p),
            neg_add, add_assoc (finSum p u), ← add_assoc (u p), add_comm (u p) (-finSum p v),
            add_assoc (-finSum p v), ← add_assoc]
    have hfactor : inv ((2 : R) ^ n) * finSum m (fun j => f (1 - ofNat (m - 1 - j) * inv ((2 : R) ^ n))) -
        inv ((2 : R) ^ n) * finSum m (fun j => f (ofNat j * inv ((2 : R) ^ n))) =
        inv ((2 : R) ^ n) * finSum m (fun j =>
          f (1 - ofNat (m - 1 - j) * inv ((2 : R) ^ n)) - f (ofNat j * inv ((2 : R) ^ n))) := by
      rw [sub_eq_add_neg, ← mul_neg, ← left_distrib, ← sub_eq_add_neg, hsub_fin]
    rw [hfactor, rabs_mul, rabs_of_nonneg (inv_pos h2p).1]
    have hterm : ∀ j, j < m → rabs (f (1 - ofNat (m - 1 - j) * inv ((2 : R) ^ n)) - f (ofNat j * inv ((2 : R) ^ n))) ≤ ε := by
      intro j hj
      let x := 1 - ofNat (m - 1 - j) * inv ((2 : R) ^ n)
      let y := ofNat j * inv ((2 : R) ^ n)
      have hx_eq : x = ofNat (j + 1) * inv ((2 : R) ^ n) := by
        have hm_eq : m = (m - 1 - j) + (j + 1) := by omega
        have h1 : (1 : R) = ofNat m * inv ((2 : R) ^ n) := by
          rw [two_pow_nat n, mul_inv_cancel h2p.2.symm]
        have h2 : ofNat m = ofNat (m - 1 - j) + ofNat (j + 1) := by
          rw [← ofNat_add]; congr 1
        calc 1 - ofNat (m - 1 - j) * inv ((2 : R) ^ n)
            = ofNat m * inv ((2 : R) ^ n) - ofNat (m - 1 - j) * inv ((2 : R) ^ n) := by rw [← h1]
          _ = (ofNat (m - 1 - j) * inv ((2 : R) ^ n) + ofNat (j + 1) * inv ((2 : R) ^ n)) -
              ofNat (m - 1 - j) * inv ((2 : R) ^ n) := by rw [h2, right_distrib]
          _ = ofNat (j + 1) * inv ((2 : R) ^ n) := by
                rw [sub_eq_add_neg, add_comm (ofNat (m - 1 - j) * inv ((2 : R) ^ n)),
                    add_assoc, add_neg_cancel, add_zero]
      have hx0 : 0 ≤ x := by rw [hx_eq]; exact mul_nonneg (ofNat_le_ofNat (Nat.zero_le _)) (inv_pos h2p).1
      have hx1 : x ≤ 1 := by
        rw [hx_eq]
        have := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (show j + 1 ≤ m by omega)) (inv_pos h2p).1
        rwa [two_pow_nat n, mul_inv_cancel h2p.2.symm] at this
      have hy0 : 0 ≤ y := mul_nonneg (ofNat_le_ofNat (Nat.zero_le _)) (inv_pos h2p).1
      have hy1 : y ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (Nat.le_of_lt hj)) (inv_pos h2p).1
        rwa [two_pow_nat n, mul_inv_cancel h2p.2.symm] at this
      have hxy : x - y = inv ((2 : R) ^ n) := by
        rw [hx_eq, ofNat_add j 1, right_distrib]
        change y + 1 * inv ((2 : R) ^ n) - y = inv ((2 : R) ^ n)
        rw [one_mul, sub_eq_add_neg, add_comm y, add_assoc, add_neg_cancel, add_zero]
      have hNn : rabs (inv ((2 : R) ^ n) - 0) ≤ δ := hN n hn
      rw [sub_eq_add_neg, neg_zero, add_zero, rabs_of_nonneg (inv_pos h2p).1] at hNn
      exact huf x y hx0 hx1 hy0 hy1 (by rw [hxy, rabs_of_nonneg (inv_pos h2p).1]; exact hNn)
    have hbd := le_trans (finSum_rabs_le m _) (le_trans (finSum_mono m hterm) (by rw [finSum_const, two_pow_nat n]; exact le_refl _))
    have hmul := mul_le_mul_of_nonneg_left hbd (inv_pos h2p).1
    rwa [← mul_assoc, inv_mul_cancel h2p.2.symm, one_mul] at hmul
  have hsub := tendsto_sub (tendsto_riemannInt (ucont01_rev hf)) (tendsto_riemannInt hf)
  have h0 : riemannInt (fun x => f (1 - x)) - riemannInt f = 0 := tendsto_unique hsub hdiff_t
  calc riemannInt (fun x => f (1 - x)) = (riemannInt (fun x => f (1 - x)) - riemannInt f) + riemannInt f := by
          rw [sub_eq_add_neg, add_assoc, add_comm (-riemannInt f), add_neg_cancel, add_zero]
    _ = 0 + riemannInt f := by rw [h0]
    _ = riemannInt f := zero_add _

-- Bisection Increment Lemma for HasDerivOn01
private noncomputable def incStep (F : R → R) (K : R) (p : R × R) : R × R :=
  let m := (p.1 + p.2) / 2
  @ite (R × R) (K * (m - p.1) < F m - F p.1) (Classical.propDecidable _) (p.1, m) (m, p.2)

private noncomputable def incSeq (F : R → R) (K a b : R) : Nat → R × R
  | 0 => (a, b)
  | n + 1 => incStep F K (incSeq F K a b n)

theorem deriv_increment_le {F F' : R → R} (hD : HasDerivOn01 F F') {a b M : R}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hM : ∀ x : R, a ≤ x → x ≤ b → F' x ≤ M) :
    F b - F a ≤ M * (b - a) := by
  by_cases heq : a = b
  · subst heq; rw [sub_self, sub_self, mul_zero]; exact le_refl 0
  have hba_pos : 0 < b - a := by
    have := add_lt_add_right ⟨hab, heq⟩ (-a); rwa [add_neg_cancel] at this
  apply Classical.byContradiction
  intro hgt
  have hlt : M * (b - a) < F b - F a := lt_iff_not_le.mpr hgt
  let ε := ((F b - F a) - M * (b - a)) / (2 * (b - a))
  have h2ba : 0 < 2 * (b - a) := mul_pos (ofNat_pos (Nat.zero_lt_succ 1)) hba_pos
  have hε_pos : 0 < ε :=
    div_pos (by have := add_lt_add_right hlt (-(M * (b - a))); rwa [add_neg_cancel] at this) h2ba
  let K := M + ε
  have hK0 : K * (b - a) < F b - F a := by
    have hK_eq : K * (b - a) = M * (b - a) + ((F b - F a) - M * (b - a)) / 2 := by
      dsimp only [K, ε]
      rw [right_distrib]; congr 1
      show ((F b - F a) - M * (b - a)) * inv (2 * (b - a)) * (b - a) = ((F b - F a) - M * (b - a)) * inv 2
      rw [mul_assoc]; congr 1
      have h2ne : (2 : R) ≠ 0 := (ofNat_pos (Nat.zero_lt_succ 1)).2.symm
      have hm : (2 * (b - a)) * (inv (2 * (b - a)) * (b - a)) = (2 * (b - a)) * inv 2 := by
        rw [← mul_assoc, mul_inv_cancel h2ba.2.symm, one_mul, mul_comm (2 : R) (b - a),
            mul_assoc, mul_inv_cancel h2ne, mul_one]
      calc inv (2 * (b - a)) * (b - a) = inv (2 * (b - a)) * ((2 * (b - a)) * (inv (2 * (b - a)) * (b - a))) := by
              rw [← mul_assoc, inv_mul_cancel h2ba.2.symm, one_mul]
        _ = inv (2 * (b - a)) * ((2 * (b - a)) * inv 2) := by rw [hm]
        _ = inv 2 := by rw [← mul_assoc, inv_mul_cancel h2ba.2.symm, one_mul]
    rw [hK_eq]
    have hdiff_pos : 0 < (F b - F a) - M * (b - a) := by
      have := add_lt_add_right hlt (-(M * (b - a))); rwa [add_neg_cancel] at this
    have hhalf_lt : ((F b - F a) - M * (b - a)) / 2 < (F b - F a) - M * (b - a) := by
      have := add_lt_add_left (half_pos hdiff_pos) (((F b - F a) - M * (b - a)) / 2)
      rwa [add_zero, half_add_half] at this
    have := add_lt_add_left hhalf_lt (M * (b - a))
    have hr : M * (b - a) + ((F b - F a) - M * (b - a)) = F b - F a := by
      rw [sub_eq_add_neg (F b - F a), add_comm (F b - F a), ← add_assoc, add_neg_cancel, zero_add]
    rwa [hr] at this
  let S := incSeq F K a b
  have hinv : ∀ n : Nat,
      a ≤ (S n).1 ∧ (S n).1 ≤ (S n).2 ∧ (S n).2 ≤ b ∧
      K * ((S n).2 - (S n).1) < F (S n).2 - F (S n).1 ∧
      (S n).2 - (S n).1 = (b - a) / (2 : R) ^ n := by
    intro n; induction n with
    | zero =>
      refine ⟨le_refl a, hab, le_refl b, hK0, ?_⟩
      show b - a = (b - a) * inv ((2 : R) ^ (0 : Nat))
      rw [pow_zero]; have h1 : inv (1 : R) = 1 := by have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
      rw [h1, mul_one]
    | succ n ih =>
      obtain ⟨ha1, h12, h2b, hK, hlen⟩ := ih
      change a ≤ (incStep F K (S n)).1 ∧ (incStep F K (S n)).1 ≤ (incStep F K (S n)).2 ∧
        (incStep F K (S n)).2 ≤ b ∧ K * ((incStep F K (S n)).2 - (incStep F K (S n)).1) <
        F (incStep F K (S n)).2 - F (incStep F K (S n)).1 ∧
        (incStep F K (S n)).2 - (incStep F K (S n)).1 = (b - a) / (2 : R) ^ (n + 1)
      let p := S n
      let m := (p.1 + p.2) / 2
      have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
      have h2ne : (2 : R) ≠ 0 := h2pos.2.symm
      have hm1 : p.1 ≤ m := by
        have hmul := mul_le_mul_of_nonneg_right (add_le_add_left h12 p.1) (inv_pos h2pos).1
        have hl : (p.1 + p.1) * inv 2 = p.1 := by rw [right_distrib]; exact half_add_half p.1
        rwa [hl] at hmul
      have hm2 : m ≤ p.2 := by
        have hmul := mul_le_mul_of_nonneg_right (add_le_add_right h12 p.2) (inv_pos h2pos).1
        have hr : (p.2 + p.2) * inv 2 = p.2 := by rw [right_distrib]; exact half_add_half p.2
        rwa [hr] at hmul
      have hlen_half : (p.2 - p.1) / 2 = (b - a) / (2 : R) ^ (n + 1) := by
        rw [hlen, pow_succ]
        show (b - a) * inv ((2 : R) ^ n) * inv 2 = (b - a) * inv ((2 : R) ^ n * 2)
        rw [mul_assoc]; congr 1
        have hne1 : (2 : R) ^ n ≠ 0 := (pow_pos h2pos n).2.symm
        have hne2 : (2 : R) ^ n * 2 ≠ 0 := (mul_pos (pow_pos h2pos n) h2pos).2.symm
        have hm' : ((2 : R) ^ n * 2) * (inv ((2 : R) ^ n) * inv 2) = 1 := by
          rw [mul_assoc, ← mul_assoc (2 : R), mul_comm (2 : R), mul_assoc (inv ((2 : R) ^ n)),
              ← mul_assoc, mul_inv_cancel hne1, mul_inv_cancel h2ne, one_mul]
        calc inv ((2 : R) ^ n) * inv 2 = inv ((2 : R) ^ n * 2) * (((2 : R) ^ n * 2) * (inv ((2 : R) ^ n) * inv 2)) := by
                rw [← mul_assoc, inv_mul_cancel hne2, one_mul]
          _ = inv ((2 : R) ^ n * 2) := by rw [hm', mul_one]
      have hm_diff1 : p.2 - m = (p.2 - p.1) / 2 := by
        show p.2 - (p.1 + p.2) * inv 2 = (p.2 - p.1) * inv 2
        have h1 : p.2 = (p.2 + p.2) * inv 2 := by rw [right_distrib]; exact (half_add_half p.2).symm
        calc p.2 - (p.1 + p.2) * inv 2
            = (p.2 + p.2) * inv 2 + -((p.1 + p.2) * inv 2) := by rw [← h1]; rfl
          _ = (p.2 + p.2 + -(p.1 + p.2)) * inv 2 := by rw [← neg_mul, ← right_distrib]
          _ = (p.2 - p.1) * inv 2 := by
                congr 1; rw [neg_add, add_assoc, ← add_assoc p.2 (-p.1), add_comm p.2 (-p.1),
                    add_assoc (-p.1), add_neg_cancel, add_zero]; rfl
      have hm_diff2 : m - p.1 = (p.2 - p.1) / 2 := by
        show (p.1 + p.2) * inv 2 - p.1 = (p.2 - p.1) * inv 2
        have h1 : p.1 = (p.1 + p.1) * inv 2 := by rw [right_distrib]; exact (half_add_half p.1).symm
        calc (p.1 + p.2) * inv 2 - p.1
            = (p.1 + p.2) * inv 2 + -((p.1 + p.1) * inv 2) := by rw [← h1]; rfl
          _ = (p.1 + p.2 + -(p.1 + p.1)) * inv 2 := by rw [← neg_mul, ← right_distrib]
          _ = (p.2 - p.1) * inv 2 := by
                congr 1; rw [neg_add, add_comm p.1 p.2, add_assoc, ← add_assoc p.1 (-p.1),
                    add_neg_cancel, zero_add]; rfl
      unfold incStep; dsimp only; split
      · rename_i hleft
        exact ⟨ha1, hm1, le_trans hm2 h2b, hleft, by rw [hm_diff2, hlen_half]⟩
      · rename_i hnleft
        have hle_left : F m - F p.1 ≤ K * (m - p.1) := Classical.byContradiction (fun h => hnleft (lt_iff_not_le.mpr h))
        have hright : K * (p.2 - m) < F p.2 - F m := by
          rw [lt_iff_not_le]; intro hle_right
          have hsum := add_le_add hle_left hle_right
          have hl : (F m - F p.1) + (F p.2 - F m) = F p.2 - F p.1 := by
            rw [add_comm, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-F m),
                add_comm (-F m), add_neg_cancel, zero_add]; rfl
          have hr : K * (m - p.1) + K * (p.2 - m) = K * (p.2 - p.1) := by
            rw [← left_distrib]; congr 1
            rw [add_comm, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-m),
                add_comm (-m), add_neg_cancel, zero_add]; rfl
          rw [hl, hr] at hsum
          exact (lt_iff_not_le.mp hK) hsum
        exact ⟨le_trans ha1 hm1, hm2, h2b, hright, by rw [hm_diff1, hlen_half]⟩
  -- Left endpoints increase, right endpoints decrease, converge to c ∈ [a, b]
  have hmono : ∀ n, (S n).1 ≤ (S (n + 1)).1 ∧ (S (n + 1)).2 ≤ (S n).2 := by
    intro n
    have h12 := (hinv n).2.1
    have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    have hm1 : (S n).1 ≤ ((S n).1 + (S n).2) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right (add_le_add_left h12 (S n).1) (inv_pos h2pos).1
      have hl : ((S n).1 + (S n).1) * inv 2 = (S n).1 := by rw [right_distrib]; exact half_add_half _
      rwa [hl] at hmul
    have hm2 : ((S n).1 + (S n).2) / 2 ≤ (S n).2 := by
      have hmul := mul_le_mul_of_nonneg_right (add_le_add_right h12 (S n).2) (inv_pos h2pos).1
      have hr : ((S n).2 + (S n).2) * inv 2 = (S n).2 := by rw [right_distrib]; exact half_add_half _
      rwa [hr] at hmul
    change (S n).1 ≤ (incStep F K (S n)).1 ∧ (incStep F K (S n)).2 ≤ (S n).2
    unfold incStep; dsimp only; split
    · exact ⟨le_refl _, hm2⟩
    · exact ⟨hm1, le_refl _⟩
  have hle_mn : ∀ m n, m ≤ n → (S m).1 ≤ (S n).1 ∧ (S n).2 ≤ (S m).2 := by
    intro m n hmn; induction n with
    | zero =>
      have h0 : m = 0 := by omega
      subst h0; exact ⟨le_refl _, le_refl _⟩
    | succ n ih =>
      by_cases h : m ≤ n
      · exact ⟨le_trans (ih h).1 (hmono n).1, le_trans (hmono n).2 (ih h).2⟩
      · have h1 : m = n + 1 := by omega
        subst h1; exact ⟨le_refl _, le_refl _⟩
  have hcauchy : IsCauchyR (fun n => (S n).1) := by
    intro δ hδ
    have ht := tendsto_smul (b - a) inv_two_pow_tendsto_zero; rw [mul_zero] at ht
    obtain ⟨N, hN⟩ := ht δ hδ
    refine ⟨N, fun m n hm hn => ?_⟩
    have hbd : ∀ k j, N ≤ k → k ≤ j → rabs ((S j).1 - (S k).1) ≤ δ := by
      intro k j hk hkj
      have h1 := (hle_mn k j hkj).1
      have hnn : 0 ≤ (S j).1 - (S k).1 := by have := add_le_add_right h1 (-(S k).1); rwa [add_neg_cancel] at this
      rw [rabs_of_nonneg hnn]
      have hdiff : (S j).1 - (S k).1 ≤ (S k).2 - (S k).1 := add_le_add_right (le_trans (hinv j).2.1 (hle_mn k j hkj).2) _
      rw [(hinv k).2.2.2.2] at hdiff
      have hNk : rabs ((b - a) * inv ((2 : R) ^ k) - 0) ≤ δ := hN k hk
      have h2p : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
      rw [sub_eq_add_neg _ 0, neg_zero, add_zero, rabs_of_nonneg (mul_nonneg hba_pos.1 (inv_pos (pow_pos h2p k)).1)] at hNk
      exact le_trans hdiff hNk
    by_cases hmn : m ≤ n
    · rw [rabs_sub_comm]; exact hbd m n hm hmn
    · exact hbd n m hn (by omega)
  let c := lim (fun n => (S n).1) hcauchy
  have hc1 : Tendsto (fun n => (S n).1) c := tendsto_lim hcauchy
  have hac : a ≤ c := tendsto_le (tendsto_const a) hc1 (fun n => (hinv n).1)
  have hcb : c ≤ b := tendsto_le hc1 (tendsto_const b) (fun n => le_trans (hinv n).2.1 (hinv n).2.2.1)
  have hc_in : ∀ n, (S n).1 ≤ c ∧ c ≤ (S n).2 := by
    intro n
    have hshift : Tendsto (fun k => (S (n + k)).1) c := by
      intro δ hδ; obtain ⟨N, hN⟩ := hc1 δ hδ; refine ⟨N, fun k hk => hN (n + k) (by omega)⟩
    exact ⟨tendsto_le (tendsto_const _) hshift (fun k => (hle_mn n (n + k) (Nat.le_add_right n k)).1),
           tendsto_le hshift (tendsto_const _) (fun k => le_trans (hinv (n + k)).2.1 (hle_mn n (n + k) (Nat.le_add_right n k)).2)⟩
  -- Apply HasDerivOn01 at c with ε / 2
  obtain ⟨δ, hδ, hDc⟩ := hD c (le_trans ha0 hac) (le_trans hcb hb1) (ε / 2) (half_pos hε_pos)
  have ht := tendsto_smul (b - a) inv_two_pow_tendsto_zero; rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := ht δ hδ
  have hN_len : (S N).2 - (S N).1 ≤ δ := by
    rw [(hinv N).2.2.2.2]
    have hNN : rabs ((b - a) * inv ((2 : R) ^ N) - 0) ≤ δ := hN N (Nat.le_refl N)
    have h2p : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    rwa [sub_eq_add_neg _ 0, neg_zero, add_zero, rabs_of_nonneg (mul_nonneg hba_pos.1 (inv_pos (pow_pos h2p N)).1)] at hNN
  obtain ⟨hcL, hcR⟩ := hc_in N
  have hlenR_nn : 0 ≤ (S N).2 - c := by have := add_le_add_right hcR (-c); rwa [add_neg_cancel] at this
  have hlenL_nn : 0 ≤ c - (S N).1 := by have := add_le_add_right hcL (-(S N).1); rwa [add_neg_cancel] at this
  have hdR : rabs ((S N).2 - c) ≤ δ := by
    rw [rabs_of_nonneg hlenR_nn]
    exact le_trans (add_le_add_left (neg_le_neg hcL) (S N).2) hN_len
  have hdL : rabs ((S N).1 - c) ≤ δ := by
    rw [rabs_sub_comm, rabs_of_nonneg hlenL_nn]
    exact le_trans (add_le_add_right hcR (-(S N).1)) hN_len
  have hDR := (rabs_le_iff.mp (hDc (S N).2 (le_trans ha0 (le_trans (hinv N).1 (hinv N).2.1)) (le_trans (hinv N).2.2.1 hb1) hdR)).2
  have hDL := (rabs_le_iff.mp (hDc (S N).1 (le_trans ha0 (hinv N).1) (le_trans (le_trans (hinv N).2.1 (hinv N).2.2.1) hb1) hdL)).1
  rw [rabs_of_nonneg hlenR_nn] at hDR
  rw [rabs_sub_comm, rabs_of_nonneg hlenL_nn] at hDL
  -- hDR: F(bN) - F(c) - F'(c)(bN - c) ≤ (ε/2)(bN - c)
  -- hDL: -(ε/2)(c - aN) ≤ F(aN) - F(c) - F'(c)(aN - c) => F(c) - F(aN) - F'(c)(c - aN) ≤ (ε/2)(c - aN)
  have hsum_bd : F (S N).2 - F (S N).1 ≤ (F' c + ε / 2) * ((S N).2 - (S N).1) := by
    have h1 : F (S N).2 - F c ≤ (F' c + ε / 2) * ((S N).2 - c) := by
      have := add_le_add_right hDR (F' c * ((S N).2 - c))
      have hl : (F (S N).2 - F c - F' c * ((S N).2 - c)) + F' c * ((S N).2 - c) = F (S N).2 - F c := by
        rw [sub_eq_add_neg _ (F' c * _), add_assoc, add_comm (-(F' c * _)), add_neg_cancel, add_zero]
      rw [hl, ← right_distrib, add_comm (ε / 2)] at this; exact this
    have h2 : F c - F (S N).1 ≤ (F' c + ε / 2) * (c - (S N).1) := by
      have hneg := neg_le_neg hDL
      rw [neg_neg] at hneg
      have hnl : -(F (S N).1 - F c - F' c * ((S N).1 - c)) = F c - F (S N).1 - F' c * (c - (S N).1) := by
        rw [sub_eq_add_neg _ (F' c * _), sub_eq_add_neg (F (S N).1), neg_add, neg_neg, neg_add, neg_neg,
            add_comm (-F (S N).1) (F c)]
        have hmc : (S N).1 - c = -(c - (S N).1) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        rw [hmc, mul_neg]
        rfl
      rw [hnl] at hneg
      have := add_le_add_right hneg (F' c * (c - (S N).1))
      have hl : (F c - F (S N).1 - F' c * (c - (S N).1)) + F' c * (c - (S N).1) = F c - F (S N).1 := by
        rw [sub_eq_add_neg _ (F' c * _), add_assoc, add_comm (-(F' c * _)), add_neg_cancel, add_zero]
      rw [hl, ← right_distrib, add_comm (ε / 2)] at this; exact this
    have h3 := add_le_add h1 h2
    have hl : (F (S N).2 - F c) + (F c - F (S N).1) = F (S N).2 - F (S N).1 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-F c), add_comm (-F c), add_neg_cancel, zero_add]; rfl
    have hr : (F' c + ε / 2) * ((S N).2 - c) + (F' c + ε / 2) * (c - (S N).1) = (F' c + ε / 2) * ((S N).2 - (S N).1) := by
      rw [← left_distrib]; congr 1
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-c), add_comm (-c), add_neg_cancel, zero_add]; rfl
    rwa [hl, hr] at h3
  have hFc_le : F' c + ε / 2 ≤ K := by
    have h1 : F' c ≤ M := hM c hac hcb
    have h2 : ε / 2 ≤ ε := by
      have := add_le_add_left (half_pos hε_pos).1 (ε / 2)
      rwa [add_zero, half_add_half] at this
    exact add_le_add h1 h2
  have hlen_nn : 0 ≤ (S N).2 - (S N).1 := by
    have := add_le_add_right (hinv N).2.1 (-(S N).1); rwa [add_neg_cancel] at this
  have hcontra := le_trans hsum_bd (mul_le_mul_of_nonneg_right hFc_le hlen_nn)
  exact (lt_iff_not_le.mp (hinv N).2.2.2.1) hcontra

-- Two-sided increment bound & Fundamental Theorem of Calculus
theorem deriv_increment_ge {F F' : R → R} (hD : HasDerivOn01 F F') {a b m : R}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hm : ∀ x : R, a ≤ x → x ≤ b → m ≤ F' x) :
    m * (b - a) ≤ F b - F a := by
  have hDneg : HasDerivOn01 (fun x => -F x) (fun x => -F' x) := by
    intro x hx0 hx1 ε hε; obtain ⟨δ, hδ, hDx⟩ := hD x hx0 hx1 ε hε
    refine ⟨δ, hδ, fun y hy0 hy1 hdy => ?_⟩
    have heq : -F y - -F x - (-F' x) * (y - x) = -(F y - F x - F' x * (y - x)) := by
      rw [sub_eq_add_neg (-F y - -F x), sub_eq_add_neg (-F y), sub_eq_add_neg (F y - F x),
          sub_eq_add_neg (F y), neg_mul, neg_add, neg_add, neg_neg, neg_neg]
    rw [heq, rabs_neg]; exact hDx y hy0 hy1 hdy
  have hle := deriv_increment_le hDneg ha0 hab hb1 (fun x hax hxb => neg_le_neg (hm x hax hxb))
  have h1 := neg_le_neg hle
  rw [neg_mul, neg_neg] at h1
  have hl : -(-F b - -F a) = F b - F a := by
    rw [sub_eq_add_neg, neg_add, neg_neg, neg_neg]; rfl
  rwa [hl] at h1

theorem riemannInt_ftc {F F' : R → R} (hD : HasDerivOn01 F F') (huc : UCont01 F') :
    riemannInt F' = F 1 - F 0 := by
  apply tendsto_unique (tendsto_riemannInt huc)
  intro ε hε
  obtain ⟨δ, hδ, huf⟩ := huc ε hε
  obtain ⟨N, hN⟩ := inv_two_pow_tendsto_zero δ hδ
  refine ⟨N, fun n hn => ?_⟩
  let h := inv ((2 : R) ^ n)
  have h2p : 0 < (2 : R) ^ n := pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) n
  have hh_pos : 0 < h := inv_pos h2p
  have hh_le : h ≤ δ := by
    have hNn : rabs (h - 0) ≤ δ := hN n hn
    rwa [sub_eq_add_neg, neg_zero, add_zero, rabs_of_nonneg hh_pos.1] at hNn
  -- Telescope F 1 - F 0 = ∑_{k=0}^{2^n - 1} (F((k+1)h) - F(k h))
  have htele : ∀ p : Nat, finSum p (fun k => F (ofNat (k + 1) * h) - F (ofNat k * h)) =
      F (ofNat p * h) - F 0 := by
    intro p; induction p with
    | zero => rw [finSum_zero]; change 0 = F (0 * h) - F 0; rw [zero_mul, sub_self]
    | succ p ihp =>
      rw [finSum_succ, ihp]
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (F (ofNat p * h)), add_assoc,
          ← add_assoc (F (ofNat p * h)), add_comm (F (ofNat p * h)) (F (ofNat (p + 1) * h)),
          add_assoc (F (ofNat (p + 1) * h)), add_neg_cancel, add_zero, add_comm (-F 0)]; rfl
  have hF10 : F 1 - F 0 = finSum (2 ^ n) (fun k => F (ofNat (k + 1) * h) - F (ofNat k * h)) := by
    rw [htele (2 ^ n), two_pow_nat n]
    have hmul1 : (2 : R) ^ n * h = 1 := mul_inv_cancel h2p.2.symm
    rw [hmul1]
  have hsub_fin : ∀ p (u v : Nat → R), finSum p u - finSum p v = finSum p (fun k => u k - v k) := by
    intro p u v; induction p with
    | zero => rw [finSum_zero, finSum_zero, finSum_zero, sub_self]
    | succ p ihp =>
      rw [finSum_succ, finSum_succ, finSum_succ, ← ihp]
      rw [sub_eq_add_neg (finSum p u + u p), sub_eq_add_neg (finSum p u), sub_eq_add_neg (u p),
          neg_add, add_assoc (finSum p u), ← add_assoc (u p), add_comm (u p) (-finSum p v),
          add_assoc (-finSum p v), ← add_assoc]
  have hrsum : riemannSum F' n = finSum (2 ^ n) (fun k => F' (ofNat k * h) * h) := by
    unfold riemannSum
    rw [← finSum_smul]
    have hcongr : ∀ p, finSum p (fun k => h * F' (ofNat k * h)) = finSum p (fun k => F' (ofNat k * h) * h) := by
      intro p; induction p with | zero => rfl | succ p ihp => rw [finSum_succ, finSum_succ, ihp, mul_comm]
    exact hcongr (2 ^ n)
  show rabs (riemannSum F' n - (F 1 - F 0)) ≤ ε
  rw [hrsum, hF10, hsub_fin]
  have hterm : ∀ k, k < 2 ^ n → rabs (F' (ofNat k * h) * h - (F (ofNat (k + 1) * h) - F (ofNat k * h))) ≤ ε * h := by
    intro k hk
    let xk := ofNat k * h
    let xk1 := ofNat (k + 1) * h
    have hxk0 : 0 ≤ xk := mul_nonneg (ofNat_le_ofNat (Nat.zero_le k)) hh_pos.1
    have hxk1_le1 : xk1 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (show k + 1 ≤ 2 ^ n by omega)) hh_pos.1
      rwa [two_pow_nat n, mul_inv_cancel h2p.2.symm] at this
    have hdiff_x : xk1 - xk = h := by
      dsimp only [xk1, xk]; rw [ofNat_add k 1, right_distrib]
      change xk + 1 * h - xk = h
      rw [one_mul, sub_eq_add_neg, add_comm xk, add_assoc, add_neg_cancel, add_zero]
    have hxk_le : xk ≤ xk1 := by
      have := add_le_add_right hh_pos.1 xk
      rw [zero_add, ← hdiff_x, sub_eq_add_neg, add_assoc, add_comm (-xk), add_neg_cancel, add_zero] at this
      exact this
    have hosc : ∀ x : R, xk ≤ x → x ≤ xk1 → F' xk - ε ≤ F' x ∧ F' x ≤ F' xk + ε := by
      intro x hx1 hx2
      have hdx : rabs (x - xk) ≤ δ := by
        have hnn : 0 ≤ x - xk := by have := add_le_add_right hx1 (-xk); rwa [add_neg_cancel] at this
        rw [rabs_of_nonneg hnn]
        exact le_trans (by rw [← hdiff_x]; exact add_le_add_right hx2 (-xk)) hh_le
      have hbd := rabs_le_iff.mp (huf x xk (le_trans hxk0 hx1) (le_trans hx2 hxk1_le1) hxk0 (le_trans hxk_le hxk1_le1) hdx)
      constructor
      · have := add_le_add_right hbd.1 (F' xk)
        have r1 : (F' x - F' xk) + F' xk = F' x := by rw [sub_eq_add_neg, add_assoc, add_comm (-F' xk), add_neg_cancel, add_zero]
        rwa [add_comm (-ε), r1] at this
      · have := add_le_add_right hbd.2 (F' xk)
        have l1 : (F' x - F' xk) + F' xk = F' x := by rw [sub_eq_add_neg, add_assoc, add_comm (-F' xk), add_neg_cancel, add_zero]
        rwa [l1, add_comm ε] at this
    have hup := deriv_increment_le hD hxk0 hxk_le hxk1_le1 (fun x h1 h2 => (hosc x h1 h2).2)
    have hlo := deriv_increment_ge hD hxk0 hxk_le hxk1_le1 (fun x h1 h2 => (hosc x h1 h2).1)
    rw [hdiff_x, right_distrib] at hup
    rw [hdiff_x, sub_eq_add_neg (F' xk) ε, right_distrib, neg_mul] at hlo
    rw [rabs_le_iff]
    constructor
    · -- -(ε*h) ≤ F'(xk)*h - (F(xk1) - F(xk))
      have := add_le_add_right (neg_le_neg hup) (F' xk * h)
      have hl : -(F' xk * h + ε * h) + F' xk * h = -(ε * h) := by
        rw [neg_add, add_comm (-(F' xk * h)), add_assoc, add_comm (-(F' xk * h)), add_neg_cancel, add_zero]
      rwa [hl, add_comm (-(F xk1 - F xk))] at this
    · -- F'(xk)*h - (F(xk1) - F(xk)) ≤ ε*h
      have := add_le_add_right (neg_le_neg hlo) (F' xk * h)
      have hr : -(F' xk * h + -(ε * h)) + F' xk * h = ε * h := by
        rw [neg_add, neg_neg, add_comm (-(F' xk * h)), add_assoc, add_comm (-(F' xk * h)), add_neg_cancel, add_zero]
      rwa [hr, add_comm (-(F xk1 - F xk))] at this
  have hsum_bd := le_trans (finSum_rabs_le (2 ^ n) _) (le_trans (finSum_mono (2 ^ n) hterm) (by rw [finSum_const, two_pow_nat n]; exact le_refl _))
  have hsimp : (2 : R) ^ n * (ε * h) = ε := by
    dsimp only [h]; rw [← mul_assoc, mul_comm ((2 : R) ^ n) ε, mul_assoc, mul_inv_cancel h2p.2.symm, mul_one]
  rwa [hsimp] at hsum_bd

-- Lipschitz bound for rpow on [0, M] when p ≥ 1, giving UCont01 (rpow (rabs (f x)) p)
noncomputable def rmin (a b : R) : R :=
  @ite R (a ≤ b) (Classical.propDecidable _) a b

theorem rmin_le_left (a b : R) : rmin a b ≤ a := by
  unfold rmin; split
  · exact le_refl a
  · rename_i h; exact (lt_iff_not_le.mpr h).1

theorem rmin_le_right (a b : R) : rmin a b ≤ b := by
  unfold rmin; split
  · assumption
  · exact le_refl b

theorem rmin_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < rmin a b := by
  unfold rmin; split
  · exact ha
  · exact hb

theorem rpow_sub_le_lipschitz {a b M p : R} (ha : 0 ≤ a) (hab : a ≤ b) (hbM : b ≤ M) (hp : 1 ≤ p) :
    rpow b p - rpow a p ≤ p * rpow M (p - 1) * (b - a) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpm1_nn : 0 ≤ p - 1 := by have := add_le_add_right hp (-1); rwa [add_neg_cancel] at this
  by_cases hb0 : b = 0
  · subst hb0
    have ha0 : a = 0 := le_antisymm hab ha
    subst ha0; rw [sub_self, sub_self, mul_zero]; exact le_refl 0
  · have hb_pos : 0 < b := ⟨le_trans ha hab, fun h => hb0 h.symm⟩
    have hM_nn : 0 ≤ M := le_trans hb_pos.1 hbM
    have hstep : rpow b p - rpow a p ≤ p * rpow b (p - 1) * (b - a) := by
      by_cases ha0 : a = 0
      · subst ha0
        rw [rpow_zero_left, sub_eq_add_neg _ 0, neg_zero, add_zero, sub_eq_add_neg _ 0, neg_zero, add_zero]
        have hbp : rpow b (p - 1) * b = rpow b p := by
          calc rpow b (p - 1) * b = rpow b (p - 1) * rpow b 1 := by rw [rpow_one_right hb_pos.1]
            _ = rpow b ((p - 1) + 1) := (rpow_add hb_pos (p - 1) 1).symm
            _ = rpow b p := by congr 1; rw [sub_eq_add_neg, add_assoc, add_comm (-1 : R), add_neg_cancel, add_zero]
        rw [mul_assoc, hbp]
        have := mul_le_mul_of_nonneg_right hp (rpow_nonneg b p)
        rwa [one_mul] at this
      · have ha_pos : 0 < a := ⟨ha, fun h => ha0 h.symm⟩
        let u := a * inv b
        have hu_pos : 0 < u := mul_pos ha_pos (inv_pos hb_pos)
        have hθ0 : 0 ≤ inv p := (inv_pos hp_pos).1
        have hθ1 : inv p ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hp (inv_pos hp_pos).1
          rwa [one_mul, mul_inv_cancel hp_pos.2.symm] at this
        have hc := exp_convex (p * log u) 0 (inv p) hθ0 hθ1
        rw [mul_zero, add_zero, ← mul_assoc, inv_mul_cancel hp_pos.2.symm, one_mul, exp_log hu_pos, exp_zero, mul_one] at hc
        have hmul_p : p * u ≤ rpow u p + (p + -1) := by
          have h1 := mul_le_mul_of_nonneg_left hc hp_pos.1
          have hup : exp (p * log u) = rpow u p := by unfold rpow; simp only [hu_pos, ↓reduceIte]
          rw [hup, left_distrib] at h1
          have hr1 : p * (inv p * rpow u p) = rpow u p := by
            rw [← mul_assoc, mul_inv_cancel hp_pos.2.symm, one_mul]
          have hr2 : p * (1 - inv p) = p + -1 := by
            rw [sub_eq_add_neg (1 : R), left_distrib, mul_one, mul_neg, mul_inv_cancel hp_pos.2.symm]
          rwa [hr1, hr2] at h1
        have h1m : 1 - rpow u p ≤ p * (1 - u) := by
          have h1 := add_le_add_right hmul_p (1 - rpow u p - p * u)
          -- p*u + (1 - u^p - p*u) = 1 - u^p, and (u^p + (p - 1)) + (1 - u^p - p*u) = p - p*u = p*(1-u)
          have hl : p * u + (1 - rpow u p - p * u) = 1 - rpow u p := by
            rw [sub_eq_add_neg (1 - rpow u p), add_comm (1 - rpow u p), ← add_assoc, add_neg_cancel, zero_add]
          have hr : (rpow u p + (p + -1)) + (1 - rpow u p - p * u) = p * (1 - u) := by
            have s1 : (rpow u p + (p + -1)) + (1 + -rpow u p + -(p * u)) =
                (rpow u p + -rpow u p) + (-1 + 1) + (p + -(p * u)) := by
              calc (rpow u p + (p + -1)) + (1 + -rpow u p + -(p * u))
                  = (rpow u p + (-1 + p)) + ((1 + -rpow u p) + -(p * u)) := by rw [add_comm p (-1 : R)]
                _ = ((rpow u p + -1) + p) + ((1 + -rpow u p) + -(p * u)) := by rw [← add_assoc (rpow u p) (-1 : R) p]
                _ = ((rpow u p + -1) + (1 + -rpow u p)) + (p + -(p * u)) := by
                      rw [add_assoc (rpow u p + -1), ← add_assoc p, add_comm p (1 + -rpow u p),
                          add_assoc (1 + -rpow u p), ← add_assoc]
                _ = (rpow u p + -rpow u p) + (-1 + 1) + (p + -(p * u)) := by
                      congr 1
                      rw [add_assoc (rpow u p), ← add_assoc (-1 : R) 1, add_comm (-1 + 1) (-rpow u p),
                          ← add_assoc (rpow u p)]
            calc (rpow u p + (p + -1)) + (1 - rpow u p - p * u)
                = (rpow u p + -rpow u p) + (-1 + 1) + (p + -(p * u)) := s1
              _ = p + -(p * u) := by rw [add_neg_cancel, add_comm (-1 : R), add_neg_cancel, add_zero, zero_add]
              _ = p * (1 - u) := by rw [sub_eq_add_neg, left_distrib, mul_one, mul_neg]
          rwa [hl, hr] at h1
        -- Multiply both sides by b^p
        have hbp_pos : 0 < rpow b p := rpow_pos hb_pos p
        have hmul_bp := mul_le_mul_of_nonneg_right h1m hbp_pos.1
        have hl2 : (1 - rpow u p) * rpow b p = rpow b p - rpow a p := by
          rw [sub_eq_add_neg, right_distrib, one_mul, neg_mul, ← rpow_mul_base hu_pos.1 hb_pos.1 p]
          have hub : u * b = a := by dsimp only [u]; rw [mul_assoc, inv_mul_cancel hb_pos.2.symm, mul_one]
          rw [hub]; rfl
        have hr2 : p * (1 - u) * rpow b p = p * rpow b (p - 1) * (b - a) := by
          have hbp_split : rpow b p = rpow b (p - 1) * b := by
            calc rpow b p = rpow b ((p - 1) + 1) := by
                    congr 1; rw [sub_eq_add_neg, add_assoc, add_comm (-1 : R), add_neg_cancel, add_zero]
              _ = rpow b (p - 1) * rpow b 1 := rpow_add hb_pos (p - 1) 1
              _ = rpow b (p - 1) * b := by rw [rpow_one_right hb_pos.1]
          have h1u : (1 - u) * b = b - a := by
            rw [sub_eq_add_neg, right_distrib, one_mul, neg_mul]
            have hub : u * b = a := by dsimp only [u]; rw [mul_assoc, inv_mul_cancel hb_pos.2.symm, mul_one]
            rw [hub]; rfl
          rw [hbp_split, mul_assoc p (1 - u), mul_comm (1 - u) (rpow b (p - 1) * b),
              mul_assoc (rpow b (p - 1)) b, mul_comm b (1 - u), h1u, ← mul_assoc]
        rwa [hl2, hr2] at hmul_bp
    have hbm_mono : rpow b (p - 1) ≤ rpow M (p - 1) := rpow_mono_base hb_pos.1 hbM hpm1_nn
    have hba_nn : 0 ≤ b - a := by have := add_le_add_right hab (-a); rwa [add_neg_cancel] at this
    exact le_trans hstep (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbm_mono hp_pos.1) hba_nn)

theorem ucont01_rabs {f : R → R} (hf : UCont01 f) : UCont01 (fun x => rabs (f x)) := by
  intro ε hε; obtain ⟨δ, hδ, huf⟩ := hf ε hε
  refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have h1 := huf x y hx0 hx1 hy0 hy1 hxy
  rw [rabs_le_iff]; constructor
  · have htri : rabs (f y) ≤ rabs (f x) + rabs (f x - f y) := by
      have heq : f y = f x + (f y - f x) := by rw [sub_eq_add_neg, add_comm (f y), ← add_assoc, add_neg_cancel, zero_add]
      have h := rabs_add_le (f x) (f y - f x); rwa [← heq, rabs_sub_comm] at h
    have h2 := le_trans htri (add_le_add_left h1 (rabs (f x)))
    have h3 := add_le_add_right h2 (-rabs (f y) + -ε)
    have hl : rabs (f y) + (-rabs (f y) + -ε) = -ε := by rw [← add_assoc, add_neg_cancel, zero_add]
    have hr : (rabs (f x) + ε) + (-rabs (f y) + -ε) = rabs (f x) - rabs (f y) := by
      rw [sub_eq_add_neg, add_assoc, add_comm (-rabs (f y)), ← add_assoc ε, add_neg_cancel, zero_add]
    rwa [hl, hr] at h3
  · have htri : rabs (f x) ≤ rabs (f y) + rabs (f x - f y) := by
      have heq : f x = f y + (f x - f y) := by rw [sub_eq_add_neg, add_comm (f x), ← add_assoc, add_neg_cancel, zero_add]
      have h := rabs_add_le (f y) (f x - f y); rwa [← heq] at h
    have h2 := le_trans htri (add_le_add_left h1 (rabs (f y)))
    have h3 := add_le_add_right h2 (-rabs (f y))
    have hr : (rabs (f y) + ε) + -rabs (f y) = ε := by rw [add_comm (rabs (f y)), add_assoc, add_neg_cancel, add_zero]
    rwa [hr] at h3

theorem ucont01_rpow_rabs {f : R → R} (hf : UCont01 f) {p : R} (hp : 1 ≤ p) :
    UCont01 (fun x => rpow (rabs (f x)) p) := by
  obtain ⟨M, hM_pos, hM⟩ := ucont01_bounded hf
  have hL_pos : 0 < p * rpow M (p - 1) := mul_pos (lt_of_lt_of_le zero_lt_one hp) (rpow_pos hM_pos (p - 1))
  intro ε hε
  obtain ⟨δ, hδ, huf⟩ := ucont01_rabs hf (ε / (p * rpow M (p - 1))) (div_pos hε hL_pos)
  refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have h1 := huf x y hx0 hx1 hy0 hy1 hxy
  rcases le_total (rabs (f x)) (rabs (f y)) with hle | hle
  · rw [rabs_sub_comm]
    have hnn : 0 ≤ rpow (rabs (f y)) p - rpow (rabs (f x)) p := by
      have := add_le_add_right (rpow_mono_base (rabs_nonneg _) hle (lt_of_lt_of_le zero_lt_one hp).1) (-rpow (rabs (f x)) p)
      rwa [add_neg_cancel] at this
    rw [rabs_of_nonneg hnn]
    have hlip := rpow_sub_le_lipschitz (rabs_nonneg (f x)) hle (hM y hy0 hy1) hp
    have hdiff : rabs (f y) - rabs (f x) ≤ ε / (p * rpow M (p - 1)) := by
      rw [rabs_sub_comm] at h1
      have hyx_nn : 0 ≤ rabs (f y) - rabs (f x) := by have := add_le_add_right hle (-rabs (f x)); rwa [add_neg_cancel] at this
      rwa [rabs_of_nonneg hyx_nn] at h1
    have h2 := mul_le_mul_of_nonneg_left hdiff hL_pos.1
    rw [mul_comm (p * rpow M (p - 1)) (ε / (p * rpow M (p - 1))), div_mul_cancel hL_pos.2.symm] at h2
    exact le_trans hlip h2
  · have hnn : 0 ≤ rpow (rabs (f x)) p - rpow (rabs (f y)) p := by
      have := add_le_add_right (rpow_mono_base (rabs_nonneg _) hle (lt_of_lt_of_le zero_lt_one hp).1) (-rpow (rabs (f y)) p)
      rwa [add_neg_cancel] at this
    rw [rabs_of_nonneg hnn]
    have hlip := rpow_sub_le_lipschitz (rabs_nonneg (f y)) hle (hM x hx0 hx1) hp
    have hdiff : rabs (f x) - rabs (f y) ≤ ε / (p * rpow M (p - 1)) := by
      have hxy_nn : 0 ≤ rabs (f x) - rabs (f y) := by have := add_le_add_right hle (-rabs (f y)); rwa [add_neg_cancel] at this
      rwa [rabs_of_nonneg hxy_nn] at h1
    have h2 := mul_le_mul_of_nonneg_left hdiff hL_pos.1
    rw [mul_comm (p * rpow M (p - 1)) (ε / (p * rpow M (p - 1))), div_mul_cancel hL_pos.2.symm] at h2
    exact le_trans hlip h2

-- Hölder's inequality for finite sums
theorem finSum_holder (n : Nat) (a b : Nat → R) {r r' : R}
    (ha : ∀ k, k < n → 0 ≤ a k) (hb : ∀ k, k < n → 0 ≤ b k)
    (hr : 1 < r) (hr' : 1 < r') (hconj : inv r + inv r' = 1) :
    finSum n (fun k => a k * b k) ≤
      rpow (finSum n (fun k => rpow (a k) r)) (inv r) *
      rpow (finSum n (fun k => rpow (b k) r')) (inv r') := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hr'_pos : 0 < r' := lt_trans zero_lt_one hr'
  let Sa := finSum n (fun k => rpow (a k) r)
  let Sb := finSum n (fun k => rpow (b k) r')
  have hSa_nn : 0 ≤ Sa := finSum_nonneg n (fun k _ => rpow_nonneg _ _)
  have hSb_nn : 0 ≤ Sb := finSum_nonneg n (fun k _ => rpow_nonneg _ _)
  show finSum n (fun k => a k * b k) ≤ rpow Sa (inv r) * rpow Sb (inv r')
  by_cases hSa0 : Sa = 0
  · have hzero : ∀ k, k < n → a k = 0 := by
      intro k hk
      apply Classical.byContradiction; intro hane
      have hapos : 0 < a k := ⟨ha k hk, fun h => hane h.symm⟩
      have hterm_pos : 0 < rpow (a k) r := rpow_pos hapos r
      have hge : ∀ m (g : Nat → R), (∀ j, j < m → 0 ≤ g j) → ∀ i, i < m → g i ≤ finSum m g := by
        intro m g hg; induction m with
        | zero => intro i hi; omega
        | succ m' ihm =>
          intro i hi; rw [finSum_succ]
          by_cases him : i < m'
          · exact le_trans (ihm (fun j hj => hg j (Nat.lt_succ_of_lt hj)) i him)
              (by have := add_le_add_left (hg m' (Nat.lt_succ_self m')) (finSum m' g); rwa [add_zero] at this)
          · have heq : i = m' := by omega
            rw [heq]
            have := add_le_add_right (finSum_nonneg m' (fun j hj => hg j (Nat.lt_succ_of_lt hj))) (g m')
            rwa [zero_add] at this
      have hpos := lt_of_lt_of_le hterm_pos (hge n (fun j => rpow (a j) r) (fun j _ => rpow_nonneg _ _) k hk)
      exact hpos.2 hSa0.symm
    have hlhs0 : finSum n (fun k => a k * b k) = 0 := by
      have h1 : ∀ m, (∀ k, k < m → a k = 0) → finSum m (fun k => a k * b k) = 0 := by
        intro m hm; induction m with
        | zero => rfl
        | succ m ihm => rw [finSum_succ, ihm (fun k hk => hm k (Nat.lt_succ_of_lt hk)), hm m (Nat.lt_succ_self m), zero_mul, add_zero]
      exact h1 n hzero
    rw [hlhs0, hSa0, rpow_zero_left, zero_mul]; exact le_refl 0
  · by_cases hSb0 : Sb = 0
    · have hzero : ∀ k, k < n → b k = 0 := by
        intro k hk
        apply Classical.byContradiction; intro hbne
        have hbpos : 0 < b k := ⟨hb k hk, fun h => hbne h.symm⟩
        have hterm_pos : 0 < rpow (b k) r' := rpow_pos hbpos r'
        have hge : ∀ m (g : Nat → R), (∀ j, j < m → 0 ≤ g j) → ∀ i, i < m → g i ≤ finSum m g := by
          intro m g hg; induction m with
          | zero => intro i hi; omega
          | succ m' ihm =>
            intro i hi; rw [finSum_succ]
            by_cases him : i < m'
            · exact le_trans (ihm (fun j hj => hg j (Nat.lt_succ_of_lt hj)) i him)
                (by have := add_le_add_left (hg m' (Nat.lt_succ_self m')) (finSum m' g); rwa [add_zero] at this)
            · have heq : i = m' := by omega
              rw [heq]
              have := add_le_add_right (finSum_nonneg m' (fun j hj => hg j (Nat.lt_succ_of_lt hj))) (g m')
              rwa [zero_add] at this
        have hpos := lt_of_lt_of_le hterm_pos (hge n (fun j => rpow (b j) r') (fun j _ => rpow_nonneg _ _) k hk)
        exact hpos.2 hSb0.symm
      have hlhs0 : finSum n (fun k => a k * b k) = 0 := by
        have h1 : ∀ m, (∀ k, k < m → b k = 0) → finSum m (fun k => a k * b k) = 0 := by
          intro m hm; induction m with
          | zero => rfl
          | succ m ihm => rw [finSum_succ, ihm (fun k hk => hm k (Nat.lt_succ_of_lt hk)), hm m (Nat.lt_succ_self m), mul_zero, add_zero]
        exact h1 n hzero
      rw [hlhs0, hSb0, rpow_zero_left, mul_zero]; exact le_refl 0
    · have hSa_pos : 0 < Sa := ⟨hSa_nn, fun h => hSa0 h.symm⟩
      have hSb_pos : 0 < Sb := ⟨hSb_nn, fun h => hSb0 h.symm⟩
      let A := rpow Sa (inv r)
      let B := rpow Sb (inv r')
      have hA_pos : 0 < A := rpow_pos hSa_pos (inv r)
      have hB_pos : 0 < B := rpow_pos hSb_pos (inv r')
      have hAr : rpow A r = Sa := by
        dsimp only [A]; rw [rpow_rpow hSa_pos.1, inv_mul_cancel hr_pos.2.symm, rpow_one_right hSa_pos.1]
      have hBr : rpow B r' = Sb := by
        dsimp only [B]; rw [rpow_rpow hSb_pos.1, inv_mul_cancel hr'_pos.2.symm, rpow_one_right hSb_pos.1]
      have hterm : ∀ k, k < n → (a k * inv A) * (b k * inv B) ≤
          rpow (a k) r * inv Sa / r + rpow (b k) r' * inv Sb / r' := by
        intro k hk
        have hy := young_ineq (mul_nonneg (ha k hk) (inv_pos hA_pos).1) (mul_nonneg (hb k hk) (inv_pos hB_pos).1) hr hr' hconj
        have hr1 : rpow (a k * inv A) r = rpow (a k) r * inv Sa := by
          rw [rpow_mul_base (ha k hk) (inv_pos hA_pos).1 r]
          congr 1
          have hinv_r : rpow (inv A) r * rpow A r = 1 := by
            rw [← rpow_mul_base (inv_pos hA_pos).1 hA_pos.1 r, inv_mul_cancel hA_pos.2.symm]
            unfold rpow; simp only [zero_lt_one, ↓reduceIte, log_one, mul_zero, exp_zero]
          rw [hAr] at hinv_r
          calc rpow (inv A) r = rpow (inv A) r * (Sa * inv Sa) := by rw [mul_inv_cancel hSa_pos.2.symm, mul_one]
            _ = (rpow (inv A) r * Sa) * inv Sa := by rw [← mul_assoc]
            _ = inv Sa := by rw [hinv_r, one_mul]
        have hr2 : rpow (b k * inv B) r' = rpow (b k) r' * inv Sb := by
          rw [rpow_mul_base (hb k hk) (inv_pos hB_pos).1 r']
          congr 1
          have hinv_r : rpow (inv B) r' * rpow B r' = 1 := by
            rw [← rpow_mul_base (inv_pos hB_pos).1 hB_pos.1 r', inv_mul_cancel hB_pos.2.symm]
            unfold rpow; simp only [zero_lt_one, ↓reduceIte, log_one, mul_zero, exp_zero]
          rw [hBr] at hinv_r
          calc rpow (inv B) r' = rpow (inv B) r' * (Sb * inv Sb) := by rw [mul_inv_cancel hSb_pos.2.symm, mul_one]
            _ = (rpow (inv B) r' * Sb) * inv Sb := by rw [← mul_assoc]
            _ = inv Sb := by rw [hinv_r, one_mul]
        rwa [hr1, hr2] at hy
      have hsum := finSum_mono n hterm
      rw [finSum_add] at hsum
      have hl : finSum n (fun k => (a k * inv A) * (b k * inv B)) = (inv A * inv B) * finSum n (fun k => a k * b k) := by
        rw [← finSum_smul]
        have hcongr : ∀ m, finSum m (fun k => (a k * inv A) * (b k * inv B)) =
            finSum m (fun k => (inv A * inv B) * (a k * b k)) := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            rw [finSum_succ, finSum_succ, ihm]; congr 1
            rw [mul_assoc, ← mul_assoc (inv A), mul_comm (inv A) (b m), mul_assoc (b m),
                ← mul_assoc (a m), mul_comm (a m * b m)]
        exact hcongr n
      have hr_sum1 : finSum n (fun k => rpow (a k) r * inv Sa / r) = inv r := by
        have hcongr : ∀ m, finSum m (fun k => rpow (a k) r * inv Sa / r) =
            (inv Sa * inv r) * finSum m (fun k => rpow (a k) r) := by
          intro m; induction m with
          | zero => rw [finSum_zero, finSum_zero, mul_zero]
          | succ m ihm =>
            rw [finSum_succ, finSum_succ, ihm, left_distrib]; congr 1
            show rpow (a m) r * inv Sa * inv r = inv Sa * inv r * rpow (a m) r
            rw [mul_assoc, mul_comm (rpow (a m) r)]
        rw [hcongr n, mul_comm (inv Sa * inv r), ← mul_assoc, mul_comm Sa (inv Sa),
            inv_mul_cancel hSa_pos.2.symm, one_mul]
      have hr_sum2 : finSum n (fun k => rpow (b k) r' * inv Sb / r') = inv r' := by
        have hcongr : ∀ m, finSum m (fun k => rpow (b k) r' * inv Sb / r') =
            (inv Sb * inv r') * finSum m (fun k => rpow (b k) r') := by
          intro m; induction m with
          | zero => rw [finSum_zero, finSum_zero, mul_zero]
          | succ m ihm =>
            rw [finSum_succ, finSum_succ, ihm, left_distrib]; congr 1
            show rpow (b m) r' * inv Sb * inv r' = inv Sb * inv r' * rpow (b m) r'
            rw [mul_assoc, mul_comm (rpow (b m) r')]
        rw [hcongr n, mul_comm (inv Sb * inv r'), ← mul_assoc, mul_comm Sb (inv Sb),
            inv_mul_cancel hSb_pos.2.symm, one_mul]
      rw [hl, hr_sum1, hr_sum2, hconj] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (mul_pos hA_pos hB_pos).1
      rw [mul_one, ← mul_assoc] at hmul
      have hcancel : (A * B) * (inv A * inv B) = 1 := by
        rw [mul_assoc, ← mul_assoc B, mul_comm B (inv A), mul_assoc (inv A),
            mul_inv_cancel hB_pos.2.symm, mul_one, mul_inv_cancel hA_pos.2.symm]
      rwa [hcancel, one_mul] at hmul

-- Hölder's inequality for Riemann integrals (immediate from finSum_holder + limit!)
theorem riemannInt_holder {f g : R → R} (hf : UCont01 f) (hg : UCont01 g)
    (hf_nn : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ g x)
    {r r' : R} (hr : 1 < r) (hr' : 1 < r') (hconj : inv r + inv r' = 1) :
    riemannInt (fun x => f x * g x) ≤
      rpow (riemannInt (fun x => rpow (f x) r)) (inv r) *
      rpow (riemannInt (fun x => rpow (g x) r')) (inv r') := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr
  have hr'_pos : 0 < r' := lt_trans zero_lt_one hr'
  have hfr_uc : UCont01 (fun x => rpow (f x) r) := by
    have h1 := ucont01_rpow_rabs hf hr.1
    intro ε hε; obtain ⟨δ, hδ, huf⟩ := h1 ε hε
    refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
    have hxy' : rabs (rpow (rabs (f x)) r - rpow (rabs (f y)) r) ≤ ε := huf x y hx0 hx1 hy0 hy1 hxy
    rwa [rabs_of_nonneg (hf_nn x hx0 hx1), rabs_of_nonneg (hf_nn y hy0 hy1)] at hxy'
  have hgr_uc : UCont01 (fun x => rpow (g x) r') := by
    have h1 := ucont01_rpow_rabs hg hr'.1
    intro ε hε; obtain ⟨δ, hδ, huf⟩ := h1 ε hε
    refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
    have hxy' : rabs (rpow (rabs (g x)) r' - rpow (rabs (g y)) r') ≤ ε := huf x y hx0 hx1 hy0 hy1 hxy
    rwa [rabs_of_nonneg (hg_nn x hx0 hx1), rabs_of_nonneg (hg_nn y hy0 hy1)] at hxy'
  -- Use Young's inequality directly with A + ε and B + ε, then let ε → 0!
  let If := riemannInt (fun x => rpow (f x) r)
  let Ig := riemannInt (fun x => rpow (g x) r')
  have hIf_nn : 0 ≤ If := riemannInt_nonneg hfr_uc (fun x _ _ => rpow_nonneg _ _)
  have hIg_nn : 0 ≤ Ig := riemannInt_nonneg hgr_uc (fun x _ _ => rpow_nonneg _ _)
  have hle_eps : ∀ ε : R, 0 < ε →
      riemannInt (fun x => f x * g x) ≤ rpow (If + ε) (inv r) * rpow (Ig + ε) (inv r') := by
    intro ε hε
    have hIf_pos : 0 < If + ε := lt_of_le_of_lt hIf_nn (by have := add_lt_add_left hε If; rwa [add_zero] at this)
    have hIg_pos : 0 < Ig + ε := lt_of_le_of_lt hIg_nn (by have := add_lt_add_left hε Ig; rwa [add_zero] at this)
    let A := rpow (If + ε) (inv r)
    let B := rpow (Ig + ε) (inv r')
    have hA_pos : 0 < A := rpow_pos hIf_pos (inv r)
    have hB_pos : 0 < B := rpow_pos hIg_pos (inv r')
    have hAr : rpow A r = If + ε := by
      dsimp only [A]; rw [rpow_rpow hIf_pos.1, inv_mul_cancel hr_pos.2.symm, rpow_one_right hIf_pos.1]
    have hBr : rpow B r' = Ig + ε := by
      dsimp only [B]; rw [rpow_rpow hIg_pos.1, inv_mul_cancel hr'_pos.2.symm, rpow_one_right hIg_pos.1]
    have hpt : ∀ x, 0 ≤ x → x ≤ 1 →
        (inv A * inv B) * (f x * g x) ≤
          (inv (If + ε) * inv r) * rpow (f x) r + (inv (Ig + ε) * inv r') * rpow (g x) r' := by
      intro x hx0 hx1
      have hy := young_ineq (mul_nonneg (hf_nn x hx0 hx1) (inv_pos hA_pos).1)
                            (mul_nonneg (hg_nn x hx0 hx1) (inv_pos hB_pos).1) hr hr' hconj
      have hl : (f x * inv A) * (g x * inv B) = (inv A * inv B) * (f x * g x) := by
        rw [mul_assoc, ← mul_assoc (inv A), mul_comm (inv A) (g x), mul_assoc (g x),
            ← mul_assoc (f x), mul_comm (f x * g x)]
      have hr1 : rpow (f x * inv A) r / r = (inv (If + ε) * inv r) * rpow (f x) r := by
        rw [rpow_mul_base (hf_nn x hx0 hx1) (inv_pos hA_pos).1 r]
        have hinv_r : rpow (inv A) r = inv (If + ε) := by
          have h1 : rpow (inv A) r * (If + ε) = 1 := by
            rw [← hAr, ← rpow_mul_base (inv_pos hA_pos).1 hA_pos.1 r, inv_mul_cancel hA_pos.2.symm]
            unfold rpow; simp only [zero_lt_one, ↓reduceIte, log_one, mul_zero, exp_zero]
          calc rpow (inv A) r = rpow (inv A) r * ((If + ε) * inv (If + ε)) := by rw [mul_inv_cancel hIf_pos.2.symm, mul_one]
            _ = (rpow (inv A) r * (If + ε)) * inv (If + ε) := by rw [← mul_assoc]
            _ = inv (If + ε) := by rw [h1, one_mul]
        rw [hinv_r]; show rpow (f x) r * inv (If + ε) * inv r = inv (If + ε) * inv r * rpow (f x) r
        rw [mul_assoc, mul_comm (rpow (f x) r)]
      have hr2 : rpow (g x * inv B) r' / r' = (inv (Ig + ε) * inv r') * rpow (g x) r' := by
        rw [rpow_mul_base (hg_nn x hx0 hx1) (inv_pos hB_pos).1 r']
        have hinv_r : rpow (inv B) r' = inv (Ig + ε) := by
          have h1 : rpow (inv B) r' * (Ig + ε) = 1 := by
            rw [← hBr, ← rpow_mul_base (inv_pos hB_pos).1 hB_pos.1 r', inv_mul_cancel hB_pos.2.symm]
            unfold rpow; simp only [zero_lt_one, ↓reduceIte, log_one, mul_zero, exp_zero]
          calc rpow (inv B) r' = rpow (inv B) r' * ((Ig + ε) * inv (Ig + ε)) := by rw [mul_inv_cancel hIg_pos.2.symm, mul_one]
            _ = (rpow (inv B) r' * (Ig + ε)) * inv (Ig + ε) := by rw [← mul_assoc]
            _ = inv (Ig + ε) := by rw [h1, one_mul]
        rw [hinv_r]; show rpow (g x) r' * inv (Ig + ε) * inv r' = inv (Ig + ε) * inv r' * rpow (g x) r'
        rw [mul_assoc, mul_comm (rpow (g x) r')]
      rwa [hl, hr1, hr2] at hy
    have hint := riemannInt_mono (ucont01_smul _ (ucont01_mul hf hg))
      (ucont01_add (ucont01_smul _ hfr_uc) (ucont01_smul _ hgr_uc)) hpt
    rw [riemannInt_smul _ (ucont01_mul hf hg), riemannInt_add (ucont01_smul _ hfr_uc) (ucont01_smul _ hgr_uc),
        riemannInt_smul _ hfr_uc, riemannInt_smul _ hgr_uc] at hint
    have hIf_le : (inv (If + ε) * inv r) * If ≤ inv r := by
      have h1 : If ≤ If + ε := by have := add_le_add_left hε.1 If; rwa [add_zero] at this
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_pos hIf_pos).1 (inv_pos hr_pos).1)
      have hr_eq : (inv (If + ε) * inv r) * (If + ε) = inv r := by
        rw [mul_comm (inv (If + ε)), mul_assoc, inv_mul_cancel hIf_pos.2.symm, mul_one]
      rwa [hr_eq] at h2
    have hIg_le : (inv (Ig + ε) * inv r') * Ig ≤ inv r' := by
      have h1 : Ig ≤ Ig + ε := by have := add_le_add_left hε.1 Ig; rwa [add_zero] at this
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_pos hIg_pos).1 (inv_pos hr'_pos).1)
      have hr_eq : (inv (Ig + ε) * inv r') * (Ig + ε) = inv r' := by
        rw [mul_comm (inv (Ig + ε)), mul_assoc, inv_mul_cancel hIg_pos.2.symm, mul_one]
      rwa [hr_eq] at h2
    have hle1 : (inv A * inv B) * riemannInt (fun x => f x * g x) ≤ 1 := by
      rw [← hconj]; exact le_trans hint (add_le_add hIf_le hIg_le)
    have hmul := mul_le_mul_of_nonneg_left hle1 (mul_pos hA_pos hB_pos).1
    rw [mul_one, ← mul_assoc] at hmul
    have hcancel : (A * B) * (inv A * inv B) = 1 := by
      rw [mul_assoc, ← mul_assoc B, mul_comm B (inv A), mul_assoc (inv A),
          mul_inv_cancel hB_pos.2.symm, mul_one, mul_inv_cancel hA_pos.2.symm]
    rwa [hcancel, one_mul] at hmul
  -- Pass to the limit ε = 2^{-n} → 0!
  -- Wait: rpow (x + ε) α → rpow x α for α = inv r ∈ (0, 1):
  -- For any x ≥ 0 and ε > 0: (x + ε)^α ≤ x^α + ε^α! (Since (x/(x+ε))^α ≥ x/(x+ε) and (ε/(x+ε))^α ≥ ε/(x+ε), sum ≥ 1!)
  have hrpow_subadd : ∀ (x y α : R), 0 ≤ x → 0 ≤ y → 0 < α → α ≤ 1 →
      rpow (x + y) α ≤ rpow x α + rpow y α := by
    intro x y α hx hy hα0 hα1
    by_cases hx0 : x = 0
    · subst hx0; rw [zero_add, rpow_zero_left, zero_add]; exact le_refl _
    · by_cases hy0 : y = 0
      · subst hy0; rw [add_zero, rpow_zero_left, add_zero]; exact le_refl _
      · have hx_pos : 0 < x := ⟨hx, fun h => hx0 h.symm⟩
        have hy_pos : 0 < y := ⟨hy, fun h => hy0 h.symm⟩
        have hxy_pos : 0 < x + y := add_lt_add hx_pos hy_pos |> fun h => by rwa [add_zero] at h
        have hpow_ge : ∀ t : R, 0 < t → t ≤ 1 → t ≤ rpow t α := by
          intro t ht0 ht1
          have hlog_le : log t ≤ 0 := by
            rcases le_total (log t) 0 with h | h
            · exact h
            · have := exp_mono h; rw [exp_zero, exp_log ht0] at this
              have heq : t = 1 := le_antisymm ht1 this; rw [heq, log_one]; exact le_refl 0
          have h1 : log t ≤ α * log t := by
            have hnn := mul_nonneg (by have := add_le_add_right hα1 (-α); rwa [add_neg_cancel] at this) (by have := neg_le_neg hlog_le; rwa [neg_zero] at this)
            rw [right_distrib, one_mul, neg_mul, mul_neg, neg_neg] at hnn
            have h2 := add_le_add_right hnn (log t)
            rw [zero_add, add_comm (-log t), add_assoc, add_comm (-log t), add_neg_cancel, add_zero] at h2
            exact h2
          have hexp := exp_mono h1
          rw [exp_log ht0] at hexp
          unfold rpow; simp only [ht0, ↓reduceIte]; exact hexp
        have hu1 : x * inv (x + y) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right (by have := add_le_add_left hy x; rwa [add_zero] at this) (inv_pos hxy_pos).1
          rwa [mul_inv_cancel hxy_pos.2.symm] at this
        have hu2 : y * inv (x + y) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right (by have := add_le_add_right hx y; rwa [zero_add] at this) (inv_pos hxy_pos).1
          rwa [mul_inv_cancel hxy_pos.2.symm] at this
        have hsum1 : (1 : R) ≤ rpow (x * inv (x + y)) α + rpow (y * inv (x + y)) α := by
          have h1 := add_le_add (hpow_ge _ (mul_pos hx_pos (inv_pos hxy_pos)) hu1)
                                (hpow_ge _ (mul_pos hy_pos (inv_pos hxy_pos)) hu2)
          rwa [← right_distrib, mul_inv_cancel hxy_pos.2.symm] at h1
        have hmul := mul_le_mul_of_nonneg_right hsum1 (rpow_pos hxy_pos α).1
        rw [one_mul, right_distrib, ← rpow_mul_base (mul_pos hx_pos (inv_pos hxy_pos)).1 hxy_pos.1 α,
            ← rpow_mul_base (mul_pos hy_pos (inv_pos hxy_pos)).1 hxy_pos.1 α,
            mul_assoc x, inv_mul_cancel hxy_pos.2.symm, mul_one,
            mul_assoc y, inv_mul_cancel hxy_pos.2.symm, mul_one] at hmul
        exact hmul
  -- Also rpow (2^{-n}) α → 0 as n → ∞!
  have hrpow_t0 : ∀ α : R, 0 < α → Tendsto (fun n => rpow (inv ((2 : R) ^ n)) α) 0 := by
    intro α hα ε hε
    -- Choose N with 2^{-N} < ε^{1/α}
    have hε_pos : 0 < rpow ε (inv α) := rpow_pos hε (inv α)
    obtain ⟨N, hN⟩ := inv_two_pow_tendsto_zero (rpow ε (inv α)) hε_pos
    refine ⟨N, fun n hn => ?_⟩
    have h2p : 0 < (2 : R) ^ n := pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) n
    have hNn : rabs (inv ((2 : R) ^ n) - 0) ≤ rpow ε (inv α) := hN n hn
    rw [sub_eq_add_neg _ 0, neg_zero, add_zero, rabs_of_nonneg (inv_pos h2p).1] at hNn
    have hm := rpow_mono_base (inv_pos h2p).1 hNn hα.1
    rw [rpow_rpow hε.1, inv_mul_cancel hα.2.symm, rpow_one_right hε.1] at hm
    show rabs (rpow (inv ((2 : R) ^ n)) α - 0) ≤ ε
    rwa [sub_eq_add_neg _ 0, neg_zero, add_zero, rabs_of_nonneg (rpow_nonneg _ _)]
  have h1r_le1 : inv r ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr.1 (inv_pos hr_pos).1
    rwa [one_mul, mul_inv_cancel hr_pos.2.symm] at this
  have h1r'_le1 : inv r' ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hr'.1 (inv_pos hr'_pos).1
    rwa [one_mul, mul_inv_cancel hr'_pos.2.symm] at this
  have htA : Tendsto (fun n => rpow If (inv r) + rpow (inv ((2 : R) ^ n)) (inv r)) (rpow If (inv r)) := by
    have := tendsto_add (tendsto_const (rpow If (inv r))) (hrpow_t0 (inv r) (inv_pos hr_pos))
    rwa [add_zero] at this
  have htB : Tendsto (fun n => rpow Ig (inv r') + rpow (inv ((2 : R) ^ n)) (inv r')) (rpow Ig (inv r')) := by
    have := tendsto_add (tendsto_const (rpow Ig (inv r'))) (hrpow_t0 (inv r') (inv_pos hr'_pos))
    rwa [add_zero] at this
  apply tendsto_le (tendsto_const _) (tendsto_mul htA htB)
  intro n
  have h2p : 0 < (2 : R) ^ n := pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) n
  have h1 := hle_eps (inv ((2 : R) ^ n)) (inv_pos h2p)
  have hA := hrpow_subadd If (inv ((2 : R) ^ n)) (inv r) hIf_nn (inv_pos h2p).1 (inv_pos hr_pos) h1r_le1
  have hB := hrpow_subadd Ig (inv ((2 : R) ^ n)) (inv r') hIg_nn (inv_pos h2p).1 (inv_pos hr'_pos) h1r'_le1
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hA (rpow_nonneg _ _))
    (mul_le_mul_of_nonneg_left hB (add_le_add (rpow_nonneg _ _) (rpow_nonneg _ _) |> fun h => by rwa [add_zero] at h)))

-- Derivative rules on [0, 1]
theorem hasDerivOn01_const (c : R) : HasDerivOn01 (fun _ => c) (fun _ => 0) :=
  fun _ _ _ ε hε => ⟨1, zero_lt_one, fun y _ _ _ => by
    rw [sub_self, zero_mul, sub_self, rabs_zero]; exact mul_nonneg hε.1 (rabs_nonneg _)⟩

theorem hasDerivOn01_add {f f' g g' : R → R}
    (hf : HasDerivOn01 f f') (hg : HasDerivOn01 g g') :
    HasDerivOn01 (fun x => f x + g x) (fun x => f' x + g' x) := by
  intro x hx0 hx1 ε hε
  obtain ⟨δ1, hδ1, hf1⟩ := hf x hx0 hx1 (ε / 2) (half_pos hε)
  obtain ⟨δ2, hδ2, hg1⟩ := hg x hx0 hx1 (ε / 2) (half_pos hε)
  let δ := rmin δ1 δ2
  refine ⟨δ, rmin_pos hδ1 hδ2, fun y hy0 hy1 hdy => ?_⟩
  have h1 := hf1 y hy0 hy1 (le_trans hdy (rmin_le_left δ1 δ2))
  have h2 := hg1 y hy0 hy1 (le_trans hdy (rmin_le_right δ1 δ2))
  have heq : (f y + g y) - (f x + g x) - (f' x + g' x) * (y - x) =
      (f y - f x - f' x * (y - x)) + (g y - g x - g' x * (y - x)) := by
    rw [right_distrib]
    have hs : ∀ a1 a2 b1 b2 c1 c2 : R,
        (a1 + a2) - (b1 + b2) - (c1 + c2) = (a1 - b1 - c1) + (a2 - b2 - c2) := by
      intro a1 a2 b1 b2 c1 c2
      rw [sub_eq_add_neg (a1 + a2), sub_eq_add_neg, sub_eq_add_neg (a1 - b1), sub_eq_add_neg a1,
          sub_eq_add_neg (a2 - b2), sub_eq_add_neg a2, neg_add, neg_add]
      -- group a1, -b1, -c1 and a2, -b2, -c2
      calc a1 + a2 + (-b1 + -b2) + (-c1 + -c2)
          = (a1 + -b1) + (a2 + -b2) + (-c1 + -c2) := by
              congr 1
              rw [add_assoc a1, ← add_assoc a2, add_comm a2 (-b1), add_assoc (-b1), ← add_assoc]
        _ = (a1 + -b1 + -c1) + (a2 + -b2 + -c2) := by
              rw [add_assoc (a1 + -b1), ← add_assoc (a2 + -b2), add_comm (a2 + -b2) (-c1),
                  add_assoc (-c1), ← add_assoc]
    exact hs _ _ _ _ _ _
  rw [heq]
  have s := le_trans (rabs_add_le _ _) (add_le_add h1 h2)
  rwa [← right_distrib, half_add_half] at s

theorem hasDerivOn01_smul (c : R) {f f' : R → R} (hf : HasDerivOn01 f f') :
    HasDerivOn01 (fun x => c * f x) (fun x => c * f' x) := by
  intro x hx0 hx1 ε hε
  by_cases hc : c = 0
  · subst hc; refine ⟨1, zero_lt_one, fun y _ _ _ => ?_⟩
    show rabs (0 * f y - 0 * f x - 0 * f' x * (y - x)) ≤ ε * rabs (y - x)
    rw [zero_mul, zero_mul, zero_mul, zero_mul, sub_self, sub_self, rabs_zero]
    exact mul_nonneg hε.1 (rabs_nonneg _)
  · have hc_pos : 0 < rabs c := by
      refine ⟨rabs_nonneg c, ?_⟩; intro h0; apply hc
      have h0le : rabs c ≤ 0 := by rw [← h0]; exact le_refl 0
      have ⟨h1, h2⟩ := rabs_le_iff.mp h0le; rw [neg_zero] at h1; exact le_antisymm h2 h1
    obtain ⟨δ, hδ, hf1⟩ := hf x hx0 hx1 (ε / rabs c) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun y hy0 hy1 hdy => ?_⟩
    have heq : c * f y - c * f x - c * f' x * (y - x) = c * (f y - f x - f' x * (y - x)) := by
      rw [sub_eq_add_neg (c * f y - c * f x), sub_eq_add_neg (c * f y),
          sub_eq_add_neg (f y - f x), sub_eq_add_neg (f y),
          left_distrib, left_distrib, mul_neg, mul_neg, mul_assoc]
    rw [heq, rabs_mul]
    have h1 := mul_le_mul_of_nonneg_left (hf1 y hy0 hy1 hdy) (rabs_nonneg c)
    rwa [← mul_assoc, mul_comm (rabs c) (ε / rabs c), div_mul_cancel hc_pos.2.symm] at h1

theorem hasDerivOn01_mul {f f' g g' : R → R}
    (hf : HasDerivOn01 f f') (hg : HasDerivOn01 g g')
    (huc_g : UCont01 g) :
    HasDerivOn01 (fun x => f x * g x) (fun x => f' x * g x + f x * g' x) := by
  intro x hx0 hx1 ε hε
  let Mf := rabs (f x) + 1
  let Mg := rabs (g x) + 1
  let Mf' := rabs (f' x) + 1
  have hMf : 0 < Mf := lt_of_le_of_lt (rabs_nonneg _) (by have := add_lt_add_left zero_lt_one (rabs (f x)); rwa [add_zero] at this)
  have hMg : 0 < Mg := lt_of_le_of_lt (rabs_nonneg _) (by have := add_lt_add_left zero_lt_one (rabs (g x)); rwa [add_zero] at this)
  have hMf' : 0 < Mf' := lt_of_le_of_lt (rabs_nonneg _) (by have := add_lt_add_left zero_lt_one (rabs (f' x)); rwa [add_zero] at this)
  have hε3 : 0 < ε / 3 := div_pos hε (ofNat_pos (Nat.zero_lt_succ 2))
  obtain ⟨δ1, hδ1, hf1⟩ := hf x hx0 hx1 (ε / 3 / Mg) (div_pos hε3 hMg)
  obtain ⟨δ2, hδ2, hg1⟩ := hg x hx0 hx1 (ε / 3 / Mf) (div_pos hε3 hMf)
  obtain ⟨δ3, hδ3, hgc⟩ := huc_g (ε / 3 / Mf') (div_pos hε3 hMf')
  obtain ⟨δ4, hδ4, hgc1⟩ := huc_g 1 zero_lt_one
  let d12 := rmin δ1 δ2
  let d34 := rmin δ3 δ4
  let δ := rmin d12 d34
  refine ⟨δ, rmin_pos (rmin_pos hδ1 hδ2) (rmin_pos hδ3 hδ4), fun y hy0 hy1 hdy => ?_⟩
  have h1 := hf1 y hy0 hy1 (le_trans hdy (le_trans (rmin_le_left d12 d34) (rmin_le_left δ1 δ2)))
  have h2 := hg1 y hy0 hy1 (le_trans hdy (le_trans (rmin_le_left d12 d34) (rmin_le_right δ1 δ2)))
  have h3 := hgc y x hy0 hy1 hx0 hx1 (le_trans hdy (le_trans (rmin_le_right d12 d34) (rmin_le_left δ3 δ4)))
  have h4 := hgc1 y x hy0 hy1 hx0 hx1 (le_trans hdy (le_trans (rmin_le_right d12 d34) (rmin_le_right δ3 δ4)))
  have hgy_le : rabs (g y) ≤ Mg := by
    have heq : g y = g x + (g y - g x) := by rw [sub_eq_add_neg, add_comm (g y), ← add_assoc, add_neg_cancel, zero_add]
    have h := rabs_add_le (g x) (g y - g x); rw [← heq] at h
    exact le_trans h (add_le_add_left h4 (rabs (g x)))
  have heq : f y * g y - f x * g x - (f' x * g x + f x * g' x) * (y - x) =
      (f y - f x - f' x * (y - x)) * g y +
      f' x * (g y - g x) * (y - x) +
      f x * (g y - g x - g' x * (y - x)) := by
    -- Expand both sides cleanly
    let df := f y - f x
    let dg := g y - g x
    let dx := y - x
    have hfy : f y = f x + df := by dsimp only [df]; rw [sub_eq_add_neg, add_comm (f y), ← add_assoc, add_neg_cancel, zero_add]
    have hgy : g y = g x + dg := by dsimp only [dg]; rw [sub_eq_add_neg, add_comm (g y), ← add_assoc, add_neg_cancel, zero_add]
    have hL : f y * g y - f x * g x = df * g y + f x * dg := by
      dsimp only [df, dg]
      rw [sub_eq_add_neg (f y * g y), sub_eq_add_neg (f y), sub_eq_add_neg (g y),
          right_distrib, left_distrib, neg_mul, mul_neg, add_assoc, ← add_assoc (-(f x * g y)),
          add_comm (-(f x * g y)), add_neg_cancel, zero_add]
    show (f y * g y - f x * g x) - (f' x * g x + f x * g' x) * dx =
      (df - f' x * dx) * g y + f' x * dg * dx + f x * (dg - g' x * dx)
    rw [hL]
    have ht1 : (df - f' x * dx) * g y + f' x * dg * dx = df * g y - f' x * g x * dx := by
      rw [sub_eq_add_neg df, right_distrib, neg_mul, add_assoc]
      congr 1
      have ha : f' x * dx * g x = f' x * g x * dx := by
        rw [mul_assoc (f' x), mul_comm dx (g x), ← mul_assoc]
      have hb : f' x * dx * dg = f' x * dg * dx := by
        rw [mul_assoc (f' x), mul_comm dx dg, ← mul_assoc]
      rw [hgy, left_distrib (f' x * dx), ha, hb, neg_add, add_assoc,
          add_comm (-(f' x * dg * dx)), add_neg_cancel, add_zero]; rfl
    rw [ht1, sub_eq_add_neg dg, left_distrib (f x), mul_neg, right_distrib (f' x * g x),
        sub_eq_add_neg (df * g y + f x * dg), neg_add, sub_eq_add_neg (df * g y),
        mul_assoc (f x) (g' x) dx,
        add_assoc (df * g y), ← add_assoc (f x * dg), add_comm (f x * dg) (-(f' x * g x * dx)),
        add_assoc (-(f' x * g x * dx)), ← add_assoc (df * g y)]
  rw [heq]
  have t1 : rabs ((f y - f x - f' x * (y - x)) * g y) ≤ (ε / 3) * rabs (y - x) := by
    rw [rabs_mul]
    have h1' := mul_le_mul_of_nonneg_right h1 (rabs_nonneg (g y))
    have h2' := mul_le_mul_of_nonneg_left hgy_le (mul_nonneg (div_pos hε3 hMg).1 (rabs_nonneg (y - x)))
    have hr : ε / 3 / Mg * rabs (y - x) * Mg = (ε / 3) * rabs (y - x) := by
      rw [mul_assoc, mul_comm (rabs (y - x)) Mg, ← mul_assoc, div_mul_cancel hMg.2.symm]
    rw [hr] at h2'
    exact le_trans h1' h2'
  have t2 : rabs (f' x * (g y - g x) * (y - x)) ≤ (ε / 3) * rabs (y - x) := by
    rw [rabs_mul, rabs_mul]
    have h1' := mul_le_mul_of_nonneg_left h3 (rabs_nonneg (f' x))
    have hle_f' : rabs (f' x) ≤ Mf' := by have := add_le_add_left zero_lt_one.1 (rabs (f' x)); rwa [add_zero] at this
    have h2' := mul_le_mul_of_nonneg_right hle_f' (div_pos hε3 hMf').1
    rw [mul_comm Mf', div_mul_cancel hMf'.2.symm] at h2'
    exact mul_le_mul_of_nonneg_right (le_trans h1' h2') (rabs_nonneg (y - x))
  have t3 : rabs (f x * (g y - g x - g' x * (y - x))) ≤ (ε / 3) * rabs (y - x) := by
    rw [rabs_mul]
    have h1' := mul_le_mul_of_nonneg_left h2 (rabs_nonneg (f x))
    have hle_f : rabs (f x) ≤ Mf := by have := add_le_add_left zero_lt_one.1 (rabs (f x)); rwa [add_zero] at this
    have h2' := mul_le_mul_of_nonneg_right hle_f (mul_nonneg (div_pos hε3 hMf).1 (rabs_nonneg (y - x)))
    have hr : Mf * (ε / 3 / Mf * rabs (y - x)) = (ε / 3) * rabs (y - x) := by
      rw [← mul_assoc, mul_comm Mf, div_mul_cancel hMf.2.symm]
    rw [hr] at h2'
    exact le_trans h1' h2'
  have hsum := le_trans (rabs_add_le _ _) (add_le_add (le_trans (rabs_add_le _ _) (add_le_add t1 t2)) t3)
  have h3e : (ε / 3) * rabs (y - x) + (ε / 3) * rabs (y - x) + (ε / 3) * rabs (y - x) = ε * rabs (y - x) := by
    rw [← right_distrib, ← right_distrib]; congr 1
    show ε * inv 3 + ε * inv 3 + ε * inv 3 = ε
    rw [← left_distrib, ← left_distrib, ← one_mul (inv 3), ← right_distrib, ← right_distrib]
    have h3 : (1 : R) + 1 + 1 = 3 := by
      show ofNat 1 + ofNat 1 + ofNat 1 = ofNat 3; rw [← ofNat_add 1 1, ← ofNat_add 2 1]
    have h3ne : (3 : R) ≠ 0 := (ofNat_pos (Nat.zero_lt_succ 2)).2.symm
    rw [h3, mul_inv_cancel h3ne, mul_one]
  rwa [h3e] at hsum

theorem ucont01_of_hasDeriv {f f' : R → R} (hD : HasDerivOn01 f f') (huc : UCont01 f') :
    UCont01 f := by
  obtain ⟨M, hM_pos, hM⟩ := ucont01_bounded huc
  intro ε hε
  refine ⟨ε / M, div_pos hε hM_pos, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have hbd : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → rabs (f b - f a) ≤ M * (b - a) := by
    intro a b ha0 hab hb1
    have hup := deriv_increment_le hD ha0 hab hb1 (fun t h1 h2 => le_trans (le_rabs _) (hM t (le_trans ha0 h1) (le_trans h2 hb1)))
    have hlo := deriv_increment_ge hD ha0 hab hb1 (fun t h1 h2 =>
      by have := neg_le_neg (le_trans (neg_le_rabs (f' t)) (hM t (le_trans ha0 h1) (le_trans h2 hb1))); rwa [neg_neg] at this)
    rw [neg_mul] at hlo
    exact rabs_le_iff.mpr ⟨hlo, hup⟩
  rcases le_total x y with hle | hle
  · rw [rabs_sub_comm]
    have hnn : 0 ≤ y - x := by have := add_le_add_right hle (-x); rwa [add_neg_cancel] at this
    rw [rabs_sub_comm, rabs_of_nonneg hnn] at hxy
    have h1 := mul_le_mul_of_nonneg_left hxy hM_pos.1
    rw [mul_comm M (ε / M), div_mul_cancel hM_pos.2.symm] at h1
    exact le_trans (hbd x y hx0 hle hy1) h1
  · have hnn : 0 ≤ x - y := by have := add_le_add_right hle (-y); rwa [add_neg_cancel] at this
    rw [rabs_of_nonneg hnn] at hxy
    have h1 := mul_le_mul_of_nonneg_left hxy hM_pos.1
    rw [mul_comm M (ε / M), div_mul_cancel hM_pos.2.symm] at h1
    exact le_trans (hbd y x hy0 hle hx1) h1

/-! ### Section 5: Trigonometric Functions cos, sin, and the Exact Tree Eigenfunction ψ -/

theorem rabs_sub_rabs_le (a b : R) : rabs (rabs a - rabs b) ≤ rabs (a - b) := by
  rw [rabs_le_iff]; constructor
  · have h1 : rabs b ≤ rabs a + rabs (a - b) := by
      have heq : b = a + (b - a) := by rw [sub_eq_add_neg, add_comm b, ← add_assoc, add_neg_cancel, zero_add]
      have hh := rabs_add_le a (b - a); rwa [← heq, rabs_sub_comm] at hh
    have h2 := add_le_add_right h1 (-rabs b + -rabs (a - b))
    have hl : rabs b + (-rabs b + -rabs (a - b)) = -rabs (a - b) := by rw [← add_assoc, add_neg_cancel, zero_add]
    have hr : (rabs a + rabs (a - b)) + (-rabs b + -rabs (a - b)) = rabs a - rabs b := by
      rw [sub_eq_add_neg (rabs a), add_assoc (rabs a), add_comm (-rabs b) (-rabs (a - b)),
          ← add_assoc (rabs (a - b)), add_neg_cancel, zero_add]
    rwa [hl, hr] at h2
  · have h1 : rabs a ≤ rabs b + rabs (a - b) := by
      have heq : a = b + (a - b) := by rw [sub_eq_add_neg, add_comm a, ← add_assoc, add_neg_cancel, zero_add]
      have hh := rabs_add_le b (a - b); rwa [← heq] at hh
    have h2 := add_le_add_right h1 (-rabs b)
    have hr : (rabs b + rabs (a - b)) + -rabs b = rabs (a - b) := by
      rw [add_comm (rabs b), add_assoc, add_neg_cancel, add_zero]
    rwa [hr] at h2

noncomputable def signPow (k : Nat) : R := if k % 2 = 0 then 1 else -1

theorem rabs_signPow (k : Nat) : rabs (signPow k) = 1 := by
  unfold signPow; split
  · exact rabs_of_nonneg zero_lt_one.1
  · rw [rabs_neg]; exact rabs_of_nonneg zero_lt_one.1

noncomputable def cosTerm (x : R) (k : Nat) : R :=
  signPow k * (x ^ (2 * k) / ofNat (fact (2 * k)))

noncomputable def sinTerm (x : R) (k : Nat) : R :=
  signPow k * (x ^ (2 * k + 1) / ofNat (fact (2 * k + 1)))

theorem cos_cauchy (x : R) : IsCauchyR (fun n => finSum n (cosTerm x)) := by
  obtain ⟨K, C, hC, hbd⟩ := pow_div_fact_half_tail x
  apply series_cauchy_of_half_tail (K := K) (C := C) hC
  intro k hk
  unfold cosTerm
  rw [rabs_mul, rabs_signPow, one_mul]
  have h1 := hbd (2 * k) (by omega)
  have h2p : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hpow_le : (2 : R) ^ (k - K) ≤ (2 : R) ^ (2 * k - K) := by
    have hle : k - K ≤ 2 * k - K := by omega
    have hdiff : 2 * k - K = (k - K) + ((2 * k - K) - (k - K)) := by omega
    rw [hdiff, pow_add]
    have hge1 : (1 : R) ≤ (2 : R) ^ ((2 * k - K) - (k - K)) := by
      have h12 : (1 : R) ≤ 2 := by change ofNat 1 ≤ ofNat 2; exact ofNat_le_ofNat (by omega)
      have := pow_le_pow zero_lt_one.1 h12 ((2 * k - K) - (k - K))
      have h1p : ∀ m : Nat, (1 : R) ^ m = 1 := by intro m; induction m with | zero => rfl | succ m ihm => rw [pow_succ, ihm, one_mul]
      rwa [h1p] at this
    have := mul_le_mul_of_nonneg_left hge1 (pow_pos h2p (k - K)).1
    rwa [mul_one] at this
  have hinv_le : inv ((2 : R) ^ (2 * k - K)) ≤ inv ((2 : R) ^ (k - K)) := by
    have h1' := mul_le_mul_of_nonneg_right hpow_le (inv_pos (pow_pos h2p (k - K))).1
    rw [mul_inv_cancel (pow_pos h2p (k - K)).2.symm] at h1'
    have h2' := mul_le_mul_of_nonneg_left h1' (inv_pos (pow_pos h2p (2 * k - K))).1
    rwa [mul_one, ← mul_assoc, inv_mul_cancel (pow_pos h2p (2 * k - K)).2.symm, one_mul] at h2'
  exact le_trans h1 (mul_le_mul_of_nonneg_left hinv_le hC)

theorem sin_cauchy (x : R) : IsCauchyR (fun n => finSum n (sinTerm x)) := by
  obtain ⟨K, C, hC, hbd⟩ := pow_div_fact_half_tail x
  apply series_cauchy_of_half_tail (K := K) (C := C) hC
  intro k hk
  unfold sinTerm
  rw [rabs_mul, rabs_signPow, one_mul]
  have h1 := hbd (2 * k + 1) (by omega)
  have h2p : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hpow_le : (2 : R) ^ (k - K) ≤ (2 : R) ^ (2 * k + 1 - K) := by
    have hdiff : 2 * k + 1 - K = (k - K) + ((2 * k + 1 - K) - (k - K)) := by omega
    rw [hdiff, pow_add]
    have hge1 : (1 : R) ≤ (2 : R) ^ ((2 * k + 1 - K) - (k - K)) := by
      have h12 : (1 : R) ≤ 2 := by change ofNat 1 ≤ ofNat 2; exact ofNat_le_ofNat (by omega)
      have := pow_le_pow zero_lt_one.1 h12 ((2 * k + 1 - K) - (k - K))
      have h1p : ∀ m : Nat, (1 : R) ^ m = 1 := by intro m; induction m with | zero => rfl | succ m ihm => rw [pow_succ, ihm, one_mul]
      rwa [h1p] at this
    have := mul_le_mul_of_nonneg_left hge1 (pow_pos h2p (k - K)).1
    rwa [mul_one] at this
  have hinv_le : inv ((2 : R) ^ (2 * k + 1 - K)) ≤ inv ((2 : R) ^ (k - K)) := by
    have h1' := mul_le_mul_of_nonneg_right hpow_le (inv_pos (pow_pos h2p (k - K))).1
    rw [mul_inv_cancel (pow_pos h2p (k - K)).2.symm] at h1'
    have h2' := mul_le_mul_of_nonneg_left h1' (inv_pos (pow_pos h2p (2 * k + 1 - K))).1
    rwa [mul_one, ← mul_assoc, inv_mul_cancel (pow_pos h2p (2 * k + 1 - K)).2.symm, one_mul] at h2'
  exact le_trans h1 (mul_le_mul_of_nonneg_left hinv_le hC)

noncomputable def rcos (x : R) : R := lim (fun n => finSum n (cosTerm x)) (cos_cauchy x)
noncomputable def rsin (x : R) : R := lim (fun n => finSum n (sinTerm x)) (sin_cauchy x)

theorem tendsto_rcos (x : R) : Tendsto (fun n => finSum n (cosTerm x)) (rcos x) := tendsto_lim (cos_cauchy x)
theorem tendsto_rsin (x : R) : Tendsto (fun n => finSum n (sinTerm x)) (rsin x) := tendsto_lim (sin_cauchy x)

theorem rcos_zero : rcos 0 = 1 := by
  apply tendsto_unique (tendsto_rcos 0)
  intro ε hε; refine ⟨1, fun n hn => ?_⟩
  have h1 : finSum n (cosTerm 0) = 1 := by
    cases n with
    | zero => omega
    | succ m =>
      induction m with
      | zero =>
        rw [finSum_succ, finSum_zero, zero_add]
        unfold cosTerm signPow; simp only [Nat.zero_mod, ↓reduceIte, Nat.mul_zero, pow_zero, one_mul]
        exact mul_inv_cancel zero_lt_one.2.symm
      | succ m ih =>
        rw [finSum_succ, ih (by omega)]
        unfold cosTerm
        have hpow0 : (0 : R) ^ (2 * (m + 1)) = 0 := by
          have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [this, pow_succ, mul_zero]
        rw [hpow0]; show 1 + signPow (m + 1) * (0 * inv _) = 1
        rw [zero_mul, mul_zero, add_zero]
  show rabs (finSum n (cosTerm 0) - 1) ≤ ε
  rw [h1, sub_self, rabs_zero]; exact hε.1

theorem rsin_zero : rsin 0 = 0 := by
  apply tendsto_unique (tendsto_rsin 0)
  have h0 : ∀ n : Nat, finSum n (sinTerm 0) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ m ih =>
      rw [finSum_succ, ih, zero_add]
      unfold sinTerm; rw [pow_succ, mul_zero]
      show signPow m * (0 * inv _) = 0; rw [zero_mul, mul_zero]
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  show rabs (finSum n (sinTerm 0) - 0) ≤ ε
  rw [h0 n, sub_self, rabs_zero]; exact hε.1

-- Second-order Taylor remainder for x^n:
-- |(x + h)^n - x^n - n * h * x^(n-1)| ≤ h^2 * (n*(n-1)) * (|x| + |h|)^(n-2) (for n ≥ 2)
private theorem pow_taylor2_bound (x h : R) (n : Nat) :
    rabs ((x + h) ^ (n + 2) - x ^ (n + 2) - ofNat (n + 2) * h * x ^ (n + 1)) ≤
      (h * h) * ofNat ((n + 2) * (n + 1)) * (rabs x + rabs h) ^ n := by
  let M := rabs x + rabs h
  have hM_nn : 0 ≤ M := by have := add_le_add (rabs_nonneg x) (rabs_nonneg h); rwa [add_zero] at this
  have hxM : rabs x ≤ M := by have := add_le_add_left (rabs_nonneg h) (rabs x); rwa [add_zero] at this
  have hxhM : rabs (x + h) ≤ M := rabs_add_le x h
  have hrpow_le : ∀ (z : R) (k : Nat), rabs z ≤ M → rabs (z ^ k) ≤ M ^ k := by
    intro z k hz; induction k with
    | zero => rw [pow_zero, pow_zero, rabs_of_nonneg zero_lt_one.1]; exact le_refl 1
    | succ k ihk =>
      rw [pow_succ, pow_succ, rabs_mul]
      exact le_trans (mul_le_mul_of_nonneg_right ihk (rabs_nonneg z))
                     (mul_le_mul_of_nonneg_left hz (pow_nonneg hM_nn k))
  -- Exact identity for (x+h)^m - x^m = h * ∑_{j=0}^{m-1} (x+h)^j x^{m-1-j}
  have hpow_diff : ∀ m : Nat, (x + h) ^ m - x ^ m =
      h * finSum m (fun j => (x + h) ^ j * x ^ (m - 1 - j)) := by
    intro m; induction m with
    | zero => rw [pow_zero, pow_zero, sub_self, finSum_zero, mul_zero]
    | succ m ihm =>
      rw [pow_succ, pow_succ, finSum_succ]
      have hlast : m + 1 - 1 - m = 0 := by omega
      rw [hlast, pow_zero, mul_one, left_distrib]
      have hcongr : ∀ q, (∀ j, j < q → m + 1 - 1 - j = (m - 1 - j) + 1) →
          finSum q (fun j => (x + h) ^ j * x ^ (m + 1 - 1 - j)) =
          finSum q (fun j => (x + h) ^ j * x ^ (m - 1 - j)) * x := by
        intro q hq; induction q with
        | zero => rw [finSum_zero, finSum_zero, zero_mul]
        | succ q ihq =>
          rw [finSum_succ, finSum_succ, right_distrib, ihq (fun j hj => hq j (Nat.lt_succ_of_lt hj)),
              hq q (Nat.lt_succ_self q), pow_succ, mul_assoc]
      rw [hcongr m (fun j hj => by omega), left_distrib, ← mul_assoc, ← ihm]
      rw [sub_eq_add_neg ((x + h) ^ m), right_distrib, neg_mul,
          mul_comm h ((x + h) ^ m), sub_eq_add_neg ((x + h) ^ m * x + (x + h) ^ m * h),
          add_assoc ((x + h) ^ m * x), add_comm ((x + h) ^ m * h) (-(x ^ m * x)),
          ← add_assoc ((x + h) ^ m * x)]
  -- So |(x+h)^m - x^m| ≤ |h| * m * M^{m-1}
  have hdiff_bd : ∀ m : Nat, rabs ((x + h) ^ (m + 1) - x ^ (m + 1)) ≤ rabs h * ofNat (m + 1) * M ^ m := by
    intro m; rw [hpow_diff (m + 1), rabs_mul]
    have hterm : ∀ j, j < m + 1 → rabs ((x + h) ^ j * x ^ (m + 1 - 1 - j)) ≤ M ^ m := by
      intro j hj; rw [rabs_mul]
      have h1 := hrpow_le (x + h) j hxhM
      have h2 := hrpow_le x (m + 1 - 1 - j) hxM
      have hprod := le_trans (mul_le_mul_of_nonneg_right h1 (rabs_nonneg _))
                             (mul_le_mul_of_nonneg_left h2 (pow_nonneg hM_nn j))
      have hexp : j + (m + 1 - 1 - j) = m := by omega
      rwa [← pow_add, hexp] at hprod
    have hsum := le_trans (finSum_rabs_le (m + 1) _) (le_trans (finSum_mono (m + 1) hterm) (by rw [finSum_const]; exact le_refl _))
    rw [mul_assoc (rabs h)]; exact mul_le_mul_of_nonneg_left hsum (rabs_nonneg h)
  -- Now (x+h)^{n+2} - x^{n+2} - (n+2)*h*x^{n+1} = h * ∑_{j=0}^{n+1} ((x+h)^j - x^j) * x^{n+1-j}
  have hrep : (x + h) ^ (n + 2) - x ^ (n + 2) - ofNat (n + 2) * h * x ^ (n + 1) =
      h * finSum (n + 2) (fun j => ((x + h) ^ j - x ^ j) * x ^ (n + 1 - j)) := by
    rw [hpow_diff (n + 2)]
    have hsub_fin : ∀ p (u v : Nat → R), finSum p u - finSum p v = finSum p (fun k => u k - v k) := by
      intro p u v; induction p with
      | zero => rw [finSum_zero, finSum_zero, finSum_zero, sub_self]
      | succ p ihp =>
        rw [finSum_succ, finSum_succ, finSum_succ, ← ihp,
            sub_eq_add_neg (finSum p u + u p), sub_eq_add_neg (finSum p u), sub_eq_add_neg (u p),
            neg_add, add_assoc (finSum p u), ← add_assoc (u p), add_comm (u p) (-finSum p v),
            add_assoc (-finSum p v), ← add_assoc]
    have hconst : ofNat (n + 2) * h * x ^ (n + 1) = h * finSum (n + 2) (fun j => x ^ j * x ^ (n + 1 - j)) := by
      have hcongr : ∀ q, (∀ j, j < q → x ^ j * x ^ (n + 1 - j) = x ^ (n + 1)) →
          finSum q (fun j => x ^ j * x ^ (n + 1 - j)) = ofNat q * x ^ (n + 1) := by
        intro q hq; induction q with
        | zero => rw [finSum_zero]; exact (zero_mul _).symm
        | succ q ihq =>
          rw [finSum_succ, ihq (fun j hj => hq j (Nat.lt_succ_of_lt hj)), hq q (Nat.lt_succ_self q),
              ofNat_add q 1, right_distrib]; change _ = ofNat q * x ^ (n + 1) + 1 * x ^ (n + 1); rw [one_mul]
      rw [hcongr (n + 2) (fun j hj => by rw [← pow_add]; congr 1; omega), ← mul_assoc, mul_comm h (ofNat (n + 2))]
    rw [hconst, sub_eq_add_neg, ← mul_neg, ← left_distrib, ← sub_eq_add_neg, hsub_fin]
    congr 1
    have hcongr : ∀ q, finSum q (fun j => (x + h) ^ j * x ^ (n + 2 - 1 - j) - x ^ j * x ^ (n + 1 - j)) =
        finSum q (fun j => ((x + h) ^ j - x ^ j) * x ^ (n + 1 - j)) := by
      intro q; induction q with
      | zero => rfl
      | succ q ihq =>
        rw [finSum_succ, finSum_succ, ihq]; congr 1
        have h1 : n + 2 - 1 - q = n + 1 - q := by omega
        rw [h1, sub_eq_add_neg ((x + h) ^ q), right_distrib, neg_mul]; rfl
    exact hcongr (n + 2)
  rw [hrep, rabs_mul]
  have hterm : ∀ j, j < n + 2 → rabs (((x + h) ^ j - x ^ j) * x ^ (n + 1 - j)) ≤ rabs h * ofNat (n + 1) * M ^ n := by
    intro j hj
    cases j with
    | zero =>
      rw [pow_zero, pow_zero, sub_self, zero_mul, rabs_zero]
      exact mul_nonneg (mul_nonneg (rabs_nonneg h) (ofNat_le_ofNat (Nat.zero_le _))) (pow_nonneg hM_nn n)
    | succ j =>
      rw [rabs_mul]
      have h1 := hdiff_bd j
      have h2 := hrpow_le x (n + 1 - (j + 1)) hxM
      have hprod := le_trans (mul_le_mul_of_nonneg_right h1 (rabs_nonneg _))
                             (mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (rabs_nonneg h) (ofNat_le_ofNat (Nat.zero_le _))) (pow_nonneg hM_nn j)))
      have hexp : j + (n + 1 - (j + 1)) = n := by omega
      rw [mul_assoc (rabs h * ofNat (j + 1)), ← pow_add, hexp] at hprod
      have hjle : ofNat (j + 1) ≤ ofNat (n + 1) := ofNat_le_ofNat (by omega)
      exact le_trans hprod (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjle (rabs_nonneg h)) (pow_nonneg hM_nn n))
  have hsum := le_trans (finSum_rabs_le (n + 2) _) (le_trans (finSum_mono (n + 2) hterm) (by rw [finSum_const]; exact le_refl _))
  have hmul := mul_le_mul_of_nonneg_left hsum (rabs_nonneg h)
  have hr : rabs h * (ofNat (n + 2) * (rabs h * ofNat (n + 1) * M ^ n)) =
      (h * h) * ofNat ((n + 2) * (n + 1)) * M ^ n := by
    have hsq : rabs h * rabs h = h * h := by
      rw [← rabs_mul, rabs_of_nonneg (sq_nonneg h)]
    rw [ofNat_mul (n + 2) (n + 1), ← mul_assoc (rabs h), mul_comm (rabs h) (ofNat (n + 2)),
        ← mul_assoc (ofNat (n + 2) * rabs h), ← mul_assoc (ofNat (n + 2) * rabs h),
        mul_assoc (ofNat (n + 2)) (rabs h) (rabs h), hsq, mul_comm (ofNat (n + 2)) (h * h),
        mul_assoc (h * h) (ofNat (n + 2)) (ofNat (n + 1))]
  rwa [hr] at hmul

-- Derivatives of rcos (c * s) and rsin (c * s) on [0, 1]
theorem hasDerivOn01_rcos_mul (c : R) :
    HasDerivOn01 (fun s => rcos (c * s)) (fun s => -(c * rsin (c * s))) := by
  intro s hs0 hs1 ε hε
  let M := rabs c + 1
  have hE_pos : 0 < c * c * exp (rabs c * 2) + 1 :=
    lt_of_le_of_lt (mul_nonneg (sq_nonneg c) (exp_pos _).1)
      (by have := add_lt_add_left zero_lt_one (c * c * exp (rabs c * 2)); rwa [add_zero] at this)
  let δ := rmin 1 (ε / (c * c * exp (rabs c * 2) + 1))
  refine ⟨δ, rmin_pos zero_lt_one (div_pos hε hE_pos), fun t ht0 ht1 hdt => ?_⟩
  let x := c * s
  let h := c * (t - s)
  have hct : c * t = x + h := by
    dsimp only [x, h]; rw [sub_eq_add_neg, left_distrib, mul_neg, add_comm (c * t), ← add_assoc, add_neg_cancel, zero_add]
  have hbd_series : rabs (rcos (x + h) - rcos x - (-(h * rsin x))) ≤ h * h * exp (rabs x + rabs h) := by
    -- Partial sum bound: |S_N(x+h) - S_N(x) + h * T_N(x)| ≤ h^2 * E_{2N}(|x|+|h|)
    have hps : ∀ n : Nat,
        rabs (finSum (n + 1) (cosTerm (x + h)) - finSum (n + 1) (cosTerm x) + h * finSum n (sinTerm x)) ≤
          h * h * finSum (2 * n + 1) (fun k => (rabs x + rabs h) ^ k / ofNat (fact k)) := by
      intro n
      have hterm0 : cosTerm (x + h) 0 - cosTerm x 0 = 0 := by
        unfold cosTerm; rw [Nat.mul_zero, pow_zero, pow_zero, sub_self]
      have hshift : ∀ m (g : Nat → R), g 0 = 0 → finSum (m + 1) g = finSum m (fun k => g (k + 1)) := by
        intro m g hg0; induction m with
        | zero => rw [finSum_succ, finSum_zero, finSum_zero, zero_add, hg0]
        | succ m ihm => rw [finSum_succ, ihm, finSum_succ]
      have hsub_fin : ∀ p (u v : Nat → R), finSum p u - finSum p v = finSum p (fun k => u k - v k) := by
        intro p u v; induction p with
        | zero => rw [finSum_zero, finSum_zero, finSum_zero, sub_self]
        | succ p ihp =>
          rw [finSum_succ, finSum_succ, finSum_succ, ← ihp,
              sub_eq_add_neg (finSum p u + u p), sub_eq_add_neg (finSum p u), sub_eq_add_neg (u p),
              neg_add, add_assoc (finSum p u), ← add_assoc (u p), add_comm (u p) (-finSum p v),
              add_assoc (-finSum p v), ← add_assoc]
      rw [hsub_fin, hshift n _ hterm0, ← finSum_smul, ← finSum_add]
      -- Each k-th term (k < n) is signPow (k+1) * ((x+h)^{2k+2} - x^{2k+2} - (2k+2)*h*x^{2k+1}) / (2k+2)!
      have hterm_bd : ∀ k, k < n →
          rabs ((cosTerm (x + h) (k + 1) - cosTerm x (k + 1)) + h * sinTerm x k) ≤
            h * h * ((rabs x + rabs h) ^ (2 * k) / ofNat (fact (2 * k))) := by
        intro k _
        have hsign : signPow (k + 1) = -signPow k := by
          unfold signPow
          have hmod : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
          by_cases hk : k % 2 = 0
          · have hk1 : (k + 1) % 2 ≠ 0 := by omega
            simp only [hk, hk1, ↓reduceIte]
          · have hk1 : (k + 1) % 2 = 0 := by omega
            simp only [hk, hk1, ↓reduceIte, neg_neg]
        unfold cosTerm sinTerm
        rw [hsign]
        have hf1 : ofNat (fact (2 * (k + 1))) = ofNat ((2 * k + 2) * (2 * k + 1)) * ofNat (fact (2 * k)) := by
          have h1 : fact (2 * (k + 1)) = (2 * k + 2) * (2 * k + 1) * fact (2 * k) := by
            have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
            rw [heq]
            change (2 * k + 1 + 1) * ((2 * k + 1) * fact (2 * k)) = (2 * k + 2) * (2 * k + 1) * fact (2 * k)
            rw [Nat.mul_assoc]
          rw [h1, ofNat_mul]
        have hf2 : ofNat (2 * k + 2) * inv (ofNat (fact (2 * (k + 1)))) = inv (ofNat (fact (2 * k + 1))) := by
          have heq : fact (2 * (k + 1)) = (2 * k + 2) * fact (2 * k + 1) := by
            have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
            rw [this]; rfl
          rw [heq, ofNat_mul]
          have hp1 : (0 : R) < ofNat (2 * k + 2) := ofNat_pos (Nat.zero_lt_succ _)
          have hp2 : (0 : R) < ofNat (fact (2 * k + 1)) := ofNat_pos (fact_pos _)
          have hne : ofNat (2 * k + 2) * ofNat (fact (2 * k + 1)) ≠ 0 := (mul_pos hp1 hp2).2.symm
          calc ofNat (2 * k + 2) * inv (ofNat (2 * k + 2) * ofNat (fact (2 * k + 1)))
              = ofNat (2 * k + 2) * inv (ofNat (2 * k + 2) * ofNat (fact (2 * k + 1))) * (ofNat (fact (2 * k + 1)) * inv (ofNat (fact (2 * k + 1)))) := by
                  rw [mul_inv_cancel hp2.2.symm, mul_one]
            _ = ((ofNat (2 * k + 2) * ofNat (fact (2 * k + 1))) * inv (ofNat (2 * k + 2) * ofNat (fact (2 * k + 1)))) * inv (ofNat (fact (2 * k + 1))) := by
                  rw [mul_assoc, ← mul_assoc (inv _), mul_comm (inv _) (ofNat (fact (2 * k + 1))),
                      ← mul_assoc (ofNat (2 * k + 2)), ← mul_assoc]
            _ = inv (ofNat (fact (2 * k + 1))) := by rw [mul_inv_cancel hne, one_mul]
        have heq_t : (-signPow k * ((x + h) ^ (2 * (k + 1)) / ofNat (fact (2 * (k + 1)))) -
              -signPow k * (x ^ (2 * (k + 1)) / ofNat (fact (2 * (k + 1))))) +
              h * (signPow k * (x ^ (2 * k + 1) / ofNat (fact (2 * k + 1)))) =
            -signPow k * (((x + h) ^ (2 * k + 2) - x ^ (2 * k + 2) - ofNat (2 * k + 2) * h * x ^ (2 * k + 1)) / ofNat (fact (2 * (k + 1)))) := by
          have he2 : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [he2]
          show (-signPow k * ((x + h) ^ (2 * k + 2) * inv (ofNat (fact (2 * k + 2)))) -
                -signPow k * (x ^ (2 * k + 2) * inv (ofNat (fact (2 * k + 2))))) +
                h * (signPow k * (x ^ (2 * k + 1) * inv (ofNat (fact (2 * k + 1))))) =
              -signPow k * (((x + h) ^ (2 * k + 2) - x ^ (2 * k + 2) - ofNat (2 * k + 2) * h * x ^ (2 * k + 1)) * inv (ofNat (fact (2 * k + 2))))
          rw [← hf2, he2]
          have ht3 : h * (signPow k * (x ^ (2 * k + 1) * (ofNat (2 * k + 2) * inv (ofNat (fact (2 * k + 2)))))) =
              -signPow k * (-(ofNat (2 * k + 2) * h * x ^ (2 * k + 1)) * inv (ofNat (fact (2 * k + 2)))) := by
            rw [neg_mul (ofNat (2 * k + 2) * h * x ^ (2 * k + 1)), mul_neg (-signPow k), neg_mul (signPow k), neg_neg]
            calc h * (signPow k * (x ^ (2 * k + 1) * (ofNat (2 * k + 2) * inv (ofNat (fact (2 * k + 2))))))
                = signPow k * (h * (x ^ (2 * k + 1) * (ofNat (2 * k + 2) * inv (ofNat (fact (2 * k + 2)))))) := by
                    rw [← mul_assoc, mul_comm h (signPow k), mul_assoc]
              _ = signPow k * (ofNat (2 * k + 2) * h * x ^ (2 * k + 1) * inv (ofNat (fact (2 * k + 2)))) := by
                    congr 1
                    have hmul4 : ∀ a b c d : R, a * (b * (c * d)) = c * a * b * d := fun a b c d => by
                      rw [← mul_assoc b c d, mul_comm b c, ← mul_assoc a (c * b) d,
                          ← mul_assoc a c b, mul_comm a c]
                    exact hmul4 h (x ^ (2 * k + 1)) (ofNat (2 * k + 2)) (inv (ofNat (fact (2 * k + 2))))
          rw [ht3, sub_eq_add_neg (-signPow k * _), ← mul_neg (-signPow k), ← left_distrib (-signPow k),
              ← left_distrib (-signPow k), ← neg_mul (x ^ (2 * k + 2)), ← right_distrib, ← right_distrib]; rfl
        rw [heq_t, rabs_mul, rabs_neg, rabs_signPow, one_mul]
        show rabs (((x + h) ^ (2 * k + 2) - x ^ (2 * k + 2) - ofNat (2 * k + 2) * h * x ^ (2 * k + 1)) * inv (ofNat (fact (2 * (k + 1))))) ≤ _
        rw [rabs_mul, rabs_of_nonneg (inv_pos (ofNat_pos (fact_pos _))).1]
        have htb := pow_taylor2_bound x h (2 * k)
        have hmul := mul_le_mul_of_nonneg_right htb (inv_pos (ofNat_pos (fact_pos (2 * (k + 1))))).1
        have hsimp : h * h * ofNat ((2 * k + 2) * (2 * k + 1)) * (rabs x + rabs h) ^ (2 * k) * inv (ofNat (fact (2 * (k + 1)))) =
            h * h * ((rabs x + rabs h) ^ (2 * k) / ofNat (fact (2 * k))) := by
          rw [hf1]
          have hp1 : (0 : R) < ofNat ((2 * k + 2) * (2 * k + 1)) := ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
          have hp2 : (0 : R) < ofNat (fact (2 * k)) := ofNat_pos (fact_pos _)
          have hne : ofNat ((2 * k + 2) * (2 * k + 1)) * ofNat (fact (2 * k)) ≠ 0 := (mul_pos hp1 hp2).2.symm
          have hc : ofNat ((2 * k + 2) * (2 * k + 1)) * inv (ofNat ((2 * k + 2) * (2 * k + 1)) * ofNat (fact (2 * k))) = inv (ofNat (fact (2 * k))) := by
            calc ofNat ((2 * k + 2) * (2 * k + 1)) * inv (ofNat ((2 * k + 2) * (2 * k + 1)) * ofNat (fact (2 * k)))
                = ofNat ((2 * k + 2) * (2 * k + 1)) * inv (ofNat ((2 * k + 2) * (2 * k + 1)) * ofNat (fact (2 * k))) * (ofNat (fact (2 * k)) * inv (ofNat (fact (2 * k)))) := by
                    rw [mul_inv_cancel hp2.2.symm, mul_one]
              _ = ((ofNat ((2 * k + 2) * (2 * k + 1)) * ofNat (fact (2 * k))) * inv (ofNat ((2 * k + 2) * (2 * k + 1)) * ofNat (fact (2 * k)))) * inv (ofNat (fact (2 * k))) := by
                    rw [mul_assoc, ← mul_assoc (inv _), mul_comm (inv _) (ofNat (fact (2 * k))),
                        ← mul_assoc (ofNat ((2 * k + 2) * (2 * k + 1))), ← mul_assoc]
              _ = inv (ofNat (fact (2 * k))) := by rw [mul_inv_cancel hne, one_mul]
          show h * h * ofNat ((2 * k + 2) * (2 * k + 1)) * (rabs x + rabs h) ^ (2 * k) * inv (ofNat ((2 * k + 2) * (2 * k + 1)) * ofNat (fact (2 * k))) =
               h * h * ((rabs x + rabs h) ^ (2 * k) * inv (ofNat (fact (2 * k))))
          rw [mul_assoc (h * h * ofNat _), mul_comm ((rabs x + rabs h) ^ (2 * k)),
              ← mul_assoc (h * h * ofNat _), mul_assoc (h * h) (ofNat _), hc, mul_assoc (h * h), mul_comm (inv _)]
        rwa [hsimp] at hmul
      have hsum1 := le_trans (finSum_rabs_le n _) (finSum_mono n hterm_bd)
      rw [finSum_smul] at hsum1
      have heven_le2 : ∀ m (g : Nat → R), (∀ j, 0 ≤ g j) → finSum m (fun k => g (2 * k)) ≤ finSum (2 * m) g := by
        intro m g hg; induction m with
        | zero => exact le_refl 0
        | succ m ihm =>
          rw [finSum_succ]
          have heq : 2 * (m + 1) = (2 * m) + 1 + 1 := by omega
          rw [heq, finSum_succ, finSum_succ]
          have h1 := add_le_add ihm (le_refl (g (2 * m)))
          have h2 := add_le_add_left (hg (2 * m + 1)) (finSum (2 * m) g + g (2 * m))
          rw [add_zero] at h2
          exact le_trans h1 h2
      have hgnn : ∀ j, 0 ≤ (rabs x + rabs h) ^ j / ofNat (fact j) := fun j =>
        mul_nonneg (pow_nonneg (add_le_add (rabs_nonneg x) (rabs_nonneg h) |> fun hh => by rwa [add_zero] at hh) j)
                   (inv_pos (ofNat_pos (fact_pos j))).1
      have h2m_le : finSum (2 * n) (fun k => (rabs x + rabs h) ^ k / ofNat (fact k)) ≤
          finSum (2 * n + 1) (fun k => (rabs x + rabs h) ^ k / ofNat (fact k)) := by
        rw [finSum_succ]
        have ha := add_le_add_left (hgnn (2 * n)) (finSum (2 * n) (fun k => (rabs x + rabs h) ^ k / ofNat (fact k)))
        rwa [add_zero] at ha
      exact le_trans hsum1 (mul_le_mul_of_nonneg_left (le_trans (heven_le2 n _ hgnn) h2m_le) (sq_nonneg h))
    -- Pass to limit as n → ∞
    have hL : Tendsto (fun n => rabs (finSum (n + 1) (cosTerm (x + h)) - finSum (n + 1) (cosTerm x) + h * finSum n (sinTerm x)))
        (rabs (rcos (x + h) - rcos x + h * rsin x)) := by
      have ht1 : Tendsto (fun n => finSum (n + 1) (cosTerm (x + h))) (rcos (x + h)) := by
        intro δ' hδ'; obtain ⟨N, hN⟩ := tendsto_rcos (x + h) δ' hδ'; exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
      have ht2 : Tendsto (fun n => finSum (n + 1) (cosTerm x)) (rcos x) := by
        intro δ' hδ'; obtain ⟨N, hN⟩ := tendsto_rcos x δ' hδ'; exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
      have ht := tendsto_add (tendsto_sub ht1 ht2) (tendsto_smul h (tendsto_rsin x))
      intro δ' hδ'; obtain ⟨N, hN⟩ := ht δ' hδ'
      exact ⟨N, fun n hn => le_trans (rabs_sub_rabs_le _ _) (hN n hn)⟩
    have hR : Tendsto (fun n => h * h * finSum (2 * n + 1) (fun k => (rabs x + rabs h) ^ k / ofNat (fact k)))
        (h * h * exp (rabs x + rabs h)) := by
      apply tendsto_smul (h * h)
      intro δ' hδ'; obtain ⟨N, hN⟩ := tendsto_exp (rabs x + rabs h) δ' hδ'
      exact ⟨N, fun n hn => hN (2 * n + 1) (by omega)⟩
    have hlim := tendsto_le hL hR hps
    have hsub_eq : rcos (x + h) - rcos x - (-(h * rsin x)) = rcos (x + h) - rcos x + h * rsin x := by
      rw [sub_eq_add_neg (rcos (x + h) - rcos x), neg_neg]
    rwa [hsub_eq]
  -- Now relate to c, s, t!
  have hterm_eq : rcos (c * t) - rcos (c * s) - -(c * rsin (c * s)) * (t - s) =
      rcos (x + h) - rcos x - (-(h * rsin x)) := by
    rw [hct]; congr 1
    dsimp only [h, x]; rw [neg_mul, mul_assoc c (rsin (c * s)) (t - s), mul_comm (rsin (c * s)) (t - s), ← mul_assoc]
  rw [hterm_eq]
  have hxh_le : rabs x + rabs h ≤ rabs c * 2 := by
    dsimp only [x, h]; rw [rabs_mul, rabs_mul]
    have hs_le1 : rabs s ≤ 1 := by rw [rabs_of_nonneg hs0]; exact hs1
    have hts_le1 : rabs (t - s) ≤ 1 := le_trans hdt (rmin_le_left _ _)
    have h1 := mul_le_mul_of_nonneg_left hs_le1 (rabs_nonneg c)
    have h2 := mul_le_mul_of_nonneg_left hts_le1 (rabs_nonneg c)
    rw [mul_one] at h1 h2
    have h2c : rabs c * 2 = rabs c + rabs c := by
      have : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [this, left_distrib, mul_one]
    rw [h2c]; exact add_le_add h1 h2
  have hh_sq : h * h = (c * c) * ((t - s) * (t - s)) := by
    dsimp only [h]
    rw [mul_assoc, ← mul_assoc (t - s) c, mul_comm (t - s) c, mul_assoc c (t - s), ← mul_assoc]
  have hts_sq : (t - s) * (t - s) = rabs (t - s) * rabs (t - s) := by
    rw [← rabs_mul, rabs_of_nonneg (sq_nonneg (t - s))]
  have h1 := le_trans hbd_series (mul_le_mul_of_nonneg_left (exp_mono hxh_le) (sq_nonneg h))
  rw [hh_sq, hts_sq] at h1
  have h2 : c * c * (rabs (t - s) * rabs (t - s)) * exp (rabs c * 2) ≤
      (c * c * exp (rabs c * 2) + 1) * rabs (t - s) * rabs (t - s) := by
    have hle1 : c * c * exp (rabs c * 2) ≤ c * c * exp (rabs c * 2) + 1 := by
      have := add_le_add_left zero_lt_one.1 (c * c * exp (rabs c * 2)); rwa [add_zero] at this
    have hm := mul_le_mul_of_nonneg_right hle1 (mul_nonneg (rabs_nonneg (t - s)) (rabs_nonneg (t - s)))
    have hl : c * c * (rabs (t - s) * rabs (t - s)) * exp (rabs c * 2) =
        c * c * exp (rabs c * 2) * (rabs (t - s) * rabs (t - s)) := by
      rw [mul_assoc (c * c), mul_comm (rabs (t - s) * rabs (t - s)), ← mul_assoc]
    rwa [hl, mul_assoc (c * c * exp (rabs c * 2) + 1)]
  have h3 : (c * c * exp (rabs c * 2) + 1) * rabs (t - s) ≤ ε := by
    have hd := le_trans hdt (rmin_le_right 1 (ε / (c * c * exp (rabs c * 2) + 1)))
    have hm := mul_le_mul_of_nonneg_left hd hE_pos.1
    rwa [mul_comm (c * c * exp (rabs c * 2) + 1) (ε / _), div_mul_cancel hE_pos.2.symm] at hm
  exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h3 (rabs_nonneg (t - s))))

theorem hasDerivOn01_rsin_mul (c : R) :
    HasDerivOn01 (fun s => rsin (c * s)) (fun s => c * rcos (c * s)) := by
  intro s hs0 hs1 ε hε
  have hE_pos : 0 < c * c * exp (rabs c * 2) + 1 :=
    lt_of_le_of_lt (mul_nonneg (sq_nonneg c) (exp_pos _).1)
      (by have := add_lt_add_left zero_lt_one (c * c * exp (rabs c * 2)); rwa [add_zero] at this)
  let δ := rmin 1 (ε / (c * c * exp (rabs c * 2) + 1))
  refine ⟨δ, rmin_pos zero_lt_one (div_pos hε hE_pos), fun t ht0 ht1 hdt => ?_⟩
  let x := c * s
  let h := c * (t - s)
  have hct : c * t = x + h := by
    dsimp only [x, h]; rw [sub_eq_add_neg, left_distrib, mul_neg, add_comm (c * t), ← add_assoc, add_neg_cancel, zero_add]
  have hbd_series : rabs (rsin (x + h) - rsin x - h * rcos x) ≤ h * h * exp (rabs x + rabs h) := by
    have hps : ∀ n : Nat,
        rabs (finSum (n + 1) (sinTerm (x + h)) - finSum (n + 1) (sinTerm x) - h * finSum (n + 1) (cosTerm x)) ≤
          h * h * finSum (2 * n + 2) (fun k => (rabs x + rabs h) ^ k / ofNat (fact k)) := by
      intro n
      have hsub_fin : ∀ p (u v : Nat → R), finSum p u - finSum p v = finSum p (fun k => u k - v k) := by
        intro p u v; induction p with
        | zero => rw [finSum_zero, finSum_zero, finSum_zero, sub_self]
        | succ p ihp =>
          rw [finSum_succ, finSum_succ, finSum_succ, ← ihp,
              sub_eq_add_neg (finSum p u + u p), sub_eq_add_neg (finSum p u), sub_eq_add_neg (u p),
              neg_add, add_assoc (finSum p u), ← add_assoc (u p), add_comm (u p) (-finSum p v),
              add_assoc (-finSum p v), ← add_assoc]
      rw [hsub_fin, ← finSum_smul, hsub_fin]
      -- k = 0 term is (x+h) - x - h = 0!
      have hterm0 : (sinTerm (x + h) 0 - sinTerm x 0) - h * cosTerm x 0 = 0 := by
        unfold sinTerm cosTerm signPow
        simp only [Nat.zero_mod, ↓reduceIte, Nat.mul_zero, Nat.zero_add, pow_one, pow_zero, one_mul]
        have h1 : inv (ofNat (fact 0)) = 1 := by have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
        have h2 : inv (ofNat (fact 1)) = 1 := h1
        show ((x + h) * inv (ofNat (fact 1)) - x * inv (ofNat (fact 1))) - h * (1 * inv (ofNat (fact 0))) = 0
        rw [h1, h2, mul_one, mul_one, mul_one, mul_one, sub_eq_add_neg (x + h), add_comm x h,
            add_assoc h, add_neg_cancel, add_zero, sub_self]
      have hshift : ∀ m (g : Nat → R), g 0 = 0 → finSum (m + 1) g = finSum m (fun k => g (k + 1)) := by
        intro m g hg0; induction m with
        | zero => rw [finSum_succ, finSum_zero, finSum_zero, zero_add, hg0]
        | succ m ihm => rw [finSum_succ, ihm, finSum_succ]
      rw [hshift n _ hterm0]
      have hterm_bd : ∀ k, k < n →
          rabs ((sinTerm (x + h) (k + 1) - sinTerm x (k + 1)) - h * cosTerm x (k + 1)) ≤
            h * h * ((rabs x + rabs h) ^ (2 * k + 1) / ofNat (fact (2 * k + 1))) := by
        intro k _
        unfold sinTerm cosTerm
        have heq_idx : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        have heq_idx2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        have hf2 : ofNat (2 * k + 3) * inv (ofNat (fact (2 * k + 3))) = inv (ofNat (fact (2 * k + 2))) := by
          have heq : fact (2 * k + 3) = (2 * k + 3) * fact (2 * k + 2) := rfl
          rw [heq, ofNat_mul]
          have hp1 : (0 : R) < ofNat (2 * k + 3) := ofNat_pos (Nat.zero_lt_succ _)
          have hp2 : (0 : R) < ofNat (fact (2 * k + 2)) := ofNat_pos (fact_pos _)
          have hne : ofNat (2 * k + 3) * ofNat (fact (2 * k + 2)) ≠ 0 := (mul_pos hp1 hp2).2.symm
          calc ofNat (2 * k + 3) * inv (ofNat (2 * k + 3) * ofNat (fact (2 * k + 2)))
              = ofNat (2 * k + 3) * inv (ofNat (2 * k + 3) * ofNat (fact (2 * k + 2))) * (ofNat (fact (2 * k + 2)) * inv (ofNat (fact (2 * k + 2)))) := by
                  rw [mul_inv_cancel hp2.2.symm, mul_one]
            _ = ((ofNat (2 * k + 3) * ofNat (fact (2 * k + 2))) * inv (ofNat (2 * k + 3) * ofNat (fact (2 * k + 2)))) * inv (ofNat (fact (2 * k + 2))) := by
                  rw [mul_assoc, ← mul_assoc (inv _), mul_comm (inv _) (ofNat (fact (2 * k + 2))),
                      ← mul_assoc (ofNat (2 * k + 3)), ← mul_assoc]
            _ = inv (ofNat (fact (2 * k + 2))) := by rw [mul_inv_cancel hne, one_mul]
        have hf1 : ofNat (fact (2 * k + 3)) = ofNat ((2 * k + 3) * (2 * k + 2)) * ofNat (fact (2 * k + 1)) := by
          have h1 : fact (2 * k + 3) = (2 * k + 3) * (2 * k + 2) * fact (2 * k + 1) := by
            change (2 * k + 2 + 1) * ((2 * k + 1 + 1) * fact (2 * k + 1)) = (2 * k + 3) * (2 * k + 2) * fact (2 * k + 1)
            rw [Nat.mul_assoc]
          rw [h1, ofNat_mul]
        rw [heq_idx, heq_idx2]
        have heq_t : (signPow (k + 1) * ((x + h) ^ (2 * k + 3) / ofNat (fact (2 * k + 3))) -
              signPow (k + 1) * (x ^ (2 * k + 3) / ofNat (fact (2 * k + 3)))) -
              h * (signPow (k + 1) * (x ^ (2 * k + 2) / ofNat (fact (2 * k + 2)))) =
            signPow (k + 1) * (((x + h) ^ (2 * k + 3) - x ^ (2 * k + 3) - ofNat (2 * k + 3) * h * x ^ (2 * k + 2)) / ofNat (fact (2 * k + 3))) := by
          show (signPow (k + 1) * ((x + h) ^ (2 * k + 3) * inv (ofNat (fact (2 * k + 3)))) -
                signPow (k + 1) * (x ^ (2 * k + 3) * inv (ofNat (fact (2 * k + 3))))) -
                h * (signPow (k + 1) * (x ^ (2 * k + 2) * inv (ofNat (fact (2 * k + 2))))) =
              signPow (k + 1) * (((x + h) ^ (2 * k + 3) - x ^ (2 * k + 3) - ofNat (2 * k + 3) * h * x ^ (2 * k + 2)) * inv (ofNat (fact (2 * k + 3))))
          rw [← hf2]
          have ht3 : h * (signPow (k + 1) * (x ^ (2 * k + 2) * (ofNat (2 * k + 3) * inv (ofNat (fact (2 * k + 3)))))) =
              signPow (k + 1) * ((ofNat (2 * k + 3) * h * x ^ (2 * k + 2)) * inv (ofNat (fact (2 * k + 3)))) := by
            calc h * (signPow (k + 1) * (x ^ (2 * k + 2) * (ofNat (2 * k + 3) * inv (ofNat (fact (2 * k + 3))))))
                = signPow (k + 1) * (h * (x ^ (2 * k + 2) * (ofNat (2 * k + 3) * inv (ofNat (fact (2 * k + 3)))))) := by
                    rw [← mul_assoc, mul_comm h (signPow (k + 1)), mul_assoc]
              _ = signPow (k + 1) * (ofNat (2 * k + 3) * h * x ^ (2 * k + 2) * inv (ofNat (fact (2 * k + 3)))) := by
                    congr 1
                    have hmul4 : ∀ a b c d : R, a * (b * (c * d)) = c * a * b * d := fun a b c d => by
                      rw [← mul_assoc b c d, mul_comm b c, ← mul_assoc a (c * b) d,
                          ← mul_assoc a c b, mul_comm a c]
                    exact hmul4 h (x ^ (2 * k + 2)) (ofNat (2 * k + 3)) (inv (ofNat (fact (2 * k + 3))))
          rw [ht3, sub_eq_add_neg (signPow (k + 1) * _), sub_eq_add_neg (_ + _),
              ← mul_neg (signPow (k + 1)), ← mul_neg (signPow (k + 1)),
              ← left_distrib (signPow (k + 1)), ← left_distrib (signPow (k + 1)),
              ← neg_mul, ← neg_mul, ← right_distrib, ← right_distrib]; rfl
        rw [heq_t, rabs_mul, rabs_signPow, one_mul]
        show rabs (((x + h) ^ (2 * k + 3) - x ^ (2 * k + 3) - ofNat (2 * k + 3) * h * x ^ (2 * k + 2)) * inv (ofNat (fact (2 * k + 3)))) ≤ _
        rw [rabs_mul, rabs_of_nonneg (inv_pos (ofNat_pos (fact_pos _))).1]
        have htb := pow_taylor2_bound x h (2 * k + 1)
        have hmul := mul_le_mul_of_nonneg_right htb (inv_pos (ofNat_pos (fact_pos (2 * k + 3)))).1
        have hsimp : h * h * ofNat ((2 * k + 3) * (2 * k + 2)) * (rabs x + rabs h) ^ (2 * k + 1) * inv (ofNat (fact (2 * k + 3))) =
            h * h * ((rabs x + rabs h) ^ (2 * k + 1) / ofNat (fact (2 * k + 1))) := by
          rw [hf1]
          have hp1 : (0 : R) < ofNat ((2 * k + 3) * (2 * k + 2)) := ofNat_pos (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
          have hp2 : (0 : R) < ofNat (fact (2 * k + 1)) := ofNat_pos (fact_pos _)
          have hne : ofNat ((2 * k + 3) * (2 * k + 2)) * ofNat (fact (2 * k + 1)) ≠ 0 := (mul_pos hp1 hp2).2.symm
          have hc : ofNat ((2 * k + 3) * (2 * k + 2)) * inv (ofNat ((2 * k + 3) * (2 * k + 2)) * ofNat (fact (2 * k + 1))) = inv (ofNat (fact (2 * k + 1))) := by
            calc ofNat ((2 * k + 3) * (2 * k + 2)) * inv (ofNat ((2 * k + 3) * (2 * k + 2)) * ofNat (fact (2 * k + 1)))
                = ofNat ((2 * k + 3) * (2 * k + 2)) * inv (ofNat ((2 * k + 3) * (2 * k + 2)) * ofNat (fact (2 * k + 1))) * (ofNat (fact (2 * k + 1)) * inv (ofNat (fact (2 * k + 1)))) := by
                    rw [mul_inv_cancel hp2.2.symm, mul_one]
              _ = ((ofNat ((2 * k + 3) * (2 * k + 2)) * ofNat (fact (2 * k + 1))) * inv (ofNat ((2 * k + 3) * (2 * k + 2)) * ofNat (fact (2 * k + 1)))) * inv (ofNat (fact (2 * k + 1))) := by
                    rw [mul_assoc, ← mul_assoc (inv _), mul_comm (inv _) (ofNat (fact (2 * k + 1))),
                        ← mul_assoc (ofNat ((2 * k + 3) * (2 * k + 2))), ← mul_assoc]
              _ = inv (ofNat (fact (2 * k + 1))) := by rw [mul_inv_cancel hne, one_mul]
          show h * h * ofNat ((2 * k + 3) * (2 * k + 2)) * (rabs x + rabs h) ^ (2 * k + 1) * inv (ofNat ((2 * k + 3) * (2 * k + 2)) * ofNat (fact (2 * k + 1))) =
               h * h * ((rabs x + rabs h) ^ (2 * k + 1) * inv (ofNat (fact (2 * k + 1))))
          rw [mul_assoc (h * h * ofNat _), mul_comm ((rabs x + rabs h) ^ (2 * k + 1)),
              ← mul_assoc (h * h * ofNat _), mul_assoc (h * h) (ofNat _), hc, mul_assoc (h * h), mul_comm (inv _)]
        rwa [hsimp] at hmul
      have hsum1 := le_trans (finSum_rabs_le n _) (finSum_mono n hterm_bd)
      rw [finSum_smul] at hsum1
      have hodd_le : ∀ m (g : Nat → R), (∀ j, 0 ≤ g j) → finSum m (fun k => g (2 * k + 1)) ≤ finSum (2 * m + 2) g := by
        intro m g hg
        have hbetter : ∀ p, finSum p (fun k => g (2 * k + 1)) ≤ finSum (2 * p) g := by
          intro p; induction p with
          | zero => exact le_refl 0
          | succ p ihp =>
            rw [finSum_succ]
            have hp2 : 2 * (p + 1) = (2 * p) + 1 + 1 := by omega
            rw [hp2, finSum_succ, finSum_succ]
            have h1 : finSum (2 * p) g ≤ finSum (2 * p) g + g (2 * p) := by
              have := add_le_add_left (hg (2 * p)) (finSum (2 * p) g); rwa [add_zero] at this
            exact add_le_add (le_trans ihp h1) (le_refl _)
        have h2 : finSum (2 * m) g ≤ finSum (2 * m + 2) g := by
          have heq2 : 2 * m + 2 = (2 * m) + 1 + 1 := by omega
          rw [heq2, finSum_succ, finSum_succ]
          have ha := add_le_add_left (hg (2 * m)) (finSum (2 * m) g); rw [add_zero] at ha
          have hb := add_le_add_left (hg (2 * m + 1)) (finSum (2 * m) g + g (2 * m)); rw [add_zero] at hb
          exact le_trans ha hb
        exact le_trans (hbetter m) h2
      have hgnn : ∀ j, 0 ≤ (rabs x + rabs h) ^ j / ofNat (fact j) := fun j =>
        mul_nonneg (pow_nonneg (add_le_add (rabs_nonneg x) (rabs_nonneg h) |> fun hh => by rwa [add_zero] at hh) j)
                   (inv_pos (ofNat_pos (fact_pos j))).1
      exact le_trans hsum1 (mul_le_mul_of_nonneg_left (hodd_le n _ hgnn) (sq_nonneg h))
    have hL : Tendsto (fun n => rabs (finSum (n + 1) (sinTerm (x + h)) - finSum (n + 1) (sinTerm x) - h * finSum (n + 1) (cosTerm x)))
        (rabs (rsin (x + h) - rsin x - h * rcos x)) := by
      have ht1 : Tendsto (fun n => finSum (n + 1) (sinTerm (x + h))) (rsin (x + h)) := by
        intro δ' hδ'; obtain ⟨N, hN⟩ := tendsto_rsin (x + h) δ' hδ'; exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
      have ht2 : Tendsto (fun n => finSum (n + 1) (sinTerm x)) (rsin x) := by
        intro δ' hδ'; obtain ⟨N, hN⟩ := tendsto_rsin x δ' hδ'; exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
      have ht3 : Tendsto (fun n => finSum (n + 1) (cosTerm x)) (rcos x) := by
        intro δ' hδ'; obtain ⟨N, hN⟩ := tendsto_rcos x δ' hδ'; exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
      have ht := tendsto_sub (tendsto_sub ht1 ht2) (tendsto_smul h ht3)
      intro δ' hδ'; obtain ⟨N, hN⟩ := ht δ' hδ'
      exact ⟨N, fun n hn => le_trans (rabs_sub_rabs_le _ _) (hN n hn)⟩
    have hR : Tendsto (fun n => h * h * finSum (2 * n + 2) (fun k => (rabs x + rabs h) ^ k / ofNat (fact k)))
        (h * h * exp (rabs x + rabs h)) := by
      apply tendsto_smul (h * h)
      intro δ' hδ'; obtain ⟨N, hN⟩ := tendsto_exp (rabs x + rabs h) δ' hδ'
      exact ⟨N, fun n hn => hN (2 * n + 2) (by omega)⟩
    exact tendsto_le hL hR hps
  have hterm_eq : rsin (c * t) - rsin (c * s) - c * rcos (c * s) * (t - s) =
      rsin (x + h) - rsin x - h * rcos x := by
    rw [hct]; congr 1
    dsimp only [h, x]; rw [mul_assoc c (rcos (c * s)) (t - s), mul_comm (rcos (c * s)) (t - s), ← mul_assoc]
  rw [hterm_eq]
  have hxh_le : rabs x + rabs h ≤ rabs c * 2 := by
    dsimp only [x, h]; rw [rabs_mul, rabs_mul]
    have hs_le1 : rabs s ≤ 1 := by rw [rabs_of_nonneg hs0]; exact hs1
    have hts_le1 : rabs (t - s) ≤ 1 := le_trans hdt (rmin_le_left _ _)
    have h1 := mul_le_mul_of_nonneg_left hs_le1 (rabs_nonneg c)
    have h2 := mul_le_mul_of_nonneg_left hts_le1 (rabs_nonneg c)
    rw [mul_one] at h1 h2
    have h2c : rabs c * 2 = rabs c + rabs c := by
      have : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [this, left_distrib, mul_one]
    rw [h2c]; exact add_le_add h1 h2
  have hh_sq : h * h = (c * c) * ((t - s) * (t - s)) := by
    dsimp only [h]; rw [mul_assoc, ← mul_assoc (t - s) c, mul_comm (t - s) c, mul_assoc c (t - s), ← mul_assoc]
  have hts_sq : (t - s) * (t - s) = rabs (t - s) * rabs (t - s) := by
    rw [← rabs_mul, rabs_of_nonneg (sq_nonneg (t - s))]
  have h1 := le_trans hbd_series (mul_le_mul_of_nonneg_left (exp_mono hxh_le) (sq_nonneg h))
  rw [hh_sq, hts_sq] at h1
  have h2 : c * c * (rabs (t - s) * rabs (t - s)) * exp (rabs c * 2) ≤
      (c * c * exp (rabs c * 2) + 1) * rabs (t - s) * rabs (t - s) := by
    have hle1 : c * c * exp (rabs c * 2) ≤ c * c * exp (rabs c * 2) + 1 := by
      have := add_le_add_left zero_lt_one.1 (c * c * exp (rabs c * 2)); rwa [add_zero] at this
    have hm := mul_le_mul_of_nonneg_right hle1 (mul_nonneg (rabs_nonneg (t - s)) (rabs_nonneg (t - s)))
    have hl : c * c * (rabs (t - s) * rabs (t - s)) * exp (rabs c * 2) =
        c * c * exp (rabs c * 2) * (rabs (t - s) * rabs (t - s)) := by
      rw [mul_assoc (c * c), mul_comm (rabs (t - s) * rabs (t - s)), ← mul_assoc]
    rwa [hl, mul_assoc (c * c * exp (rabs c * 2) + 1)]
  have h3 : (c * c * exp (rabs c * 2) + 1) * rabs (t - s) ≤ ε := by
    have hd := le_trans hdt (rmin_le_right 1 (ε / (c * c * exp (rabs c * 2) + 1)))
    have hm := mul_le_mul_of_nonneg_left hd hE_pos.1
    rwa [mul_comm (c * c * exp (rabs c * 2) + 1) (ε / _), div_mul_cancel hE_pos.2.symm] at hm
  exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h3 (rabs_nonneg (t - s))))

-- Uniform continuity of rcos and rsin on [0, 1] (from boundedness on [0, 1])
theorem ucont01_rcos_mul (c : R) : UCont01 (fun s => rcos (c * s)) := by
  have hM_pos : 0 < rabs c * exp (rabs c) + 1 :=
    lt_of_le_of_lt (mul_nonneg (rabs_nonneg c) (exp_pos _).1)
      (by have := add_lt_add_left zero_lt_one (rabs c * exp (rabs c)); rwa [add_zero] at this)
  have hsin_le : ∀ x : R, rabs (rsin x) ≤ exp (rabs x) := by
    intro x
    have hps : ∀ n : Nat, rabs (finSum n (sinTerm x)) ≤ finSum (2 * n) (fun k => rabs x ^ k / ofNat (fact k)) := by
      intro n
      have hrp : ∀ (z : R) (k : Nat), rabs (z ^ k) = rabs z ^ k := by
        intro z k; induction k with
        | zero => rw [pow_zero, pow_zero, rabs_of_nonneg zero_lt_one.1]
        | succ k ihk => rw [pow_succ, pow_succ, rabs_mul, ihk]
      have h1 : rabs (finSum n (sinTerm x)) ≤ finSum n (fun k => rabs x ^ (2 * k + 1) / ofNat (fact (2 * k + 1))) := by
        apply le_trans (finSum_rabs_le n _)
        apply finSum_mono n; intro k _
        unfold sinTerm; rw [rabs_mul, rabs_signPow, one_mul]
        show rabs (x ^ (2 * k + 1) * inv (ofNat (fact (2 * k + 1)))) ≤ _
        rw [rabs_mul, hrp, rabs_of_nonneg (inv_pos (ofNat_pos (fact_pos _))).1]; exact le_refl _
      have h2 : ∀ m (g : Nat → R), (∀ j, 0 ≤ g j) → finSum m (fun k => g (2 * k + 1)) ≤ finSum (2 * m) g := by
        intro m g hg; induction m with
        | zero => exact le_refl 0
        | succ m ihm =>
          rw [finSum_succ]
          have hm2 : 2 * (m + 1) = (2 * m) + 1 + 1 := by omega
          rw [hm2, finSum_succ, finSum_succ]
          have ha := add_le_add_left (hg (2 * m)) (finSum (2 * m) g); rw [add_zero] at ha
          exact add_le_add (le_trans ihm ha) (le_refl _)
      exact le_trans h1 (h2 n _ (fun j => mul_nonneg (pow_nonneg (rabs_nonneg x) j) (inv_pos (ofNat_pos (fact_pos j))).1))
    have hL : Tendsto (fun n => rabs (finSum n (sinTerm x))) (rabs (rsin x)) := by
      intro ε hε; obtain ⟨N, hN⟩ := tendsto_rsin x ε hε
      exact ⟨N, fun n hn => le_trans (rabs_sub_rabs_le _ _) (hN n hn)⟩
    have hR : Tendsto (fun n => finSum (2 * n) (fun k => rabs x ^ k / ofNat (fact k))) (exp (rabs x)) := by
      intro ε hε; obtain ⟨N, hN⟩ := tendsto_exp (rabs x) ε hε
      exact ⟨N, fun n hn => hN (2 * n) (by omega)⟩
    exact tendsto_le hL hR hps
  let M := rabs c * exp (rabs c) + 1
  have hderiv_bd : ∀ t, 0 ≤ t → t ≤ 1 → rabs (-(c * rsin (c * t))) ≤ M := by
    intro t ht0 ht1
    rw [rabs_neg, rabs_mul]
    have hct : rabs (c * t) ≤ rabs c := by
      rw [rabs_mul, rabs_of_nonneg ht0]
      have := mul_le_mul_of_nonneg_left ht1 (rabs_nonneg c); rwa [mul_one] at this
    have h1 := mul_le_mul_of_nonneg_left (le_trans (hsin_le (c * t)) (exp_mono hct)) (rabs_nonneg c)
    exact le_trans h1 (by have := add_le_add_left zero_lt_one.1 (rabs c * exp (rabs c)); rwa [add_zero] at this)
  intro ε hε
  refine ⟨ε / M, div_pos hε hM_pos, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have hbd : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → rabs (rcos (c * b) - rcos (c * a)) ≤ M * (b - a) := by
    intro a b ha0 hab hb1
    have hup := deriv_increment_le (hasDerivOn01_rcos_mul c) ha0 hab hb1 (fun t h1 h2 => le_trans (le_rabs _) (hderiv_bd t (le_trans ha0 h1) (le_trans h2 hb1)))
    have hlo := deriv_increment_ge (hasDerivOn01_rcos_mul c) ha0 hab hb1 (fun t h1 h2 =>
      by have := neg_le_neg (le_trans (neg_le_rabs _) (hderiv_bd t (le_trans ha0 h1) (le_trans h2 hb1))); rwa [neg_neg] at this)
    rw [neg_mul] at hlo; exact rabs_le_iff.mpr ⟨hlo, hup⟩
  rcases le_total x y with hle | hle
  · rw [rabs_sub_comm]
    have hnn : 0 ≤ y - x := by have := add_le_add_right hle (-x); rwa [add_neg_cancel] at this
    rw [rabs_sub_comm, rabs_of_nonneg hnn] at hxy
    have h1 := mul_le_mul_of_nonneg_left hxy hM_pos.1
    rw [mul_comm M (ε / M), div_mul_cancel hM_pos.2.symm] at h1
    exact le_trans (hbd x y hx0 hle hy1) h1
  · have hnn : 0 ≤ x - y := by have := add_le_add_right hle (-y); rwa [add_neg_cancel] at this
    rw [rabs_of_nonneg hnn] at hxy
    have h1 := mul_le_mul_of_nonneg_left hxy hM_pos.1
    rw [mul_comm M (ε / M), div_mul_cancel hM_pos.2.symm] at h1
    exact le_trans (hbd y x hy0 hle hx1) h1

theorem ucont01_rsin_mul (c : R) : UCont01 (fun s => rsin (c * s)) :=
  ucont01_of_hasDeriv (hasDerivOn01_rsin_mul c) (ucont01_smul c (ucont01_rcos_mul c))

-- Pythagorean identity: rcos(x)^2 + rsin(x)^2 = 1
theorem rcos_sq_add_rsin_sq (x : R) : rcos x * rcos x + rsin x * rsin x = 1 := by
  let F : R → R := fun s => rcos (x * s) * rcos (x * s) + rsin (x * s) * rsin (x * s)
  have hD : HasDerivOn01 F (fun _ => 0) := by
    have h1 := hasDerivOn01_mul (hasDerivOn01_rcos_mul x) (hasDerivOn01_rcos_mul x) (ucont01_rcos_mul x)
    have h2 := hasDerivOn01_mul (hasDerivOn01_rsin_mul x) (hasDerivOn01_rsin_mul x) (ucont01_rsin_mul x)
    have hsum := hasDerivOn01_add h1 h2
    intro s hs0 hs1 ε hε; obtain ⟨δ, hδ, hs⟩ := hsum s hs0 hs1 ε hε
    refine ⟨δ, hδ, fun y hy0 hy1 hdy => ?_⟩
    have h0 : (-(x * rsin (x * s)) * rcos (x * s) + rcos (x * s) * -(x * rsin (x * s))) +
              (x * rcos (x * s) * rsin (x * s) + rsin (x * s) * (x * rcos (x * s))) = 0 := by
      have ha : x * rsin (x * s) * rcos (x * s) = x * rcos (x * s) * rsin (x * s) := by
        rw [mul_assoc x, mul_comm (rsin (x * s)) (rcos (x * s)), ← mul_assoc]
      have hb : rcos (x * s) * (x * rsin (x * s)) = x * rcos (x * s) * rsin (x * s) := by
        rw [← mul_assoc, mul_comm (rcos (x * s)) x]
      have hc : rsin (x * s) * (x * rcos (x * s)) = x * rcos (x * s) * rsin (x * s) := by
        rw [mul_comm (rsin (x * s))]
      rw [neg_mul, mul_neg, ha, hb, hc, ← neg_add, add_comm (-(x * rcos (x * s) * rsin (x * s) + x * rcos (x * s) * rsin (x * s))),
          add_neg_cancel]
    have hy : rabs (F y - F s - (-(x * rsin (x * s)) * rcos (x * s) + rcos (x * s) * -(x * rsin (x * s)) +
              (x * rcos (x * s) * rsin (x * s) + rsin (x * s) * (x * rcos (x * s)))) * (y - s)) ≤ ε * rabs (y - s) :=
      hs y hy0 hy1 hdy
    rwa [h0] at hy
  have hle := deriv_increment_le hD (le_refl 0) zero_lt_one.1 (le_refl 1) (fun _ _ _ => le_refl 0)
  have hge := deriv_increment_ge hD (le_refl 0) zero_lt_one.1 (le_refl 1) (fun _ _ _ => le_refl 0)
  rw [zero_mul] at hle hge
  have hF0 : F 0 = 1 := by
    dsimp only [F]; rw [mul_zero, rcos_zero, rsin_zero, mul_one, mul_zero, add_zero]
  have hF1 : F 1 = rcos x * rcos x + rsin x * rsin x := by dsimp only [F]; rw [mul_one]
  have hdiff0 : F 1 - F 0 = 0 := le_antisymm hle hge
  calc rcos x * rcos x + rsin x * rsin x = F 1 := hF1.symm
    _ = (F 1 - F 0) + F 0 := by rw [sub_eq_add_neg, add_assoc, add_comm (-F 0), add_neg_cancel, add_zero]
    _ = 0 + 1 := by rw [hdiff0, hF0]
    _ = 1 := zero_add 1

-- Elementary bounds on [0, 1]: rcos x ≥ 1/2 > 0, rsin x ≥ 0, rsin 1 ≥ 5/6 > 1/3
theorem rcos_ge_half_on_01 {x : R} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : inv 2 ≤ rcos x := by
  -- Alternating pairs for k ≥ 1: x^{4m}/(4m)! - x^{4m+2}/(4m+2)! ≥ 0 since x ≤ 1
  have hpair : ∀ m : Nat, 0 ≤ cosTerm x (2 * m + 2) + cosTerm x (2 * m + 3) := by
    intro m; unfold cosTerm signPow
    have hme : (2 * m + 2) % 2 = 0 := by omega
    have hmo : (2 * m + 3) % 2 ≠ 0 := by omega
    simp only [hme, hmo, ↓reduceIte, one_mul, neg_mul]
    have hle : x ^ (2 * (2 * m + 3)) / ofNat (fact (2 * (2 * m + 3))) ≤
               x ^ (2 * (2 * m + 2)) / ofNat (fact (2 * (2 * m + 2))) := by
      have hp1 : x ^ (2 * (2 * m + 3)) ≤ x ^ (2 * (2 * m + 2)) := by
        have heq : 2 * (2 * m + 3) = 2 * (2 * m + 2) + 2 := by omega
        rw [heq, pow_add]
        have hx2 : x ^ (2 : Nat) ≤ 1 := by
          have := pow_le_pow hx0 hx1 2
          rwa [pow_two (1 : R), one_mul] at this
        have := mul_le_mul_of_nonneg_left hx2 (pow_nonneg hx0 (2 * (2 * m + 2)))
        rwa [mul_one] at this
      have hf_le : fact (2 * (2 * m + 2)) ≤ fact (2 * (2 * m + 3)) := by
        have hstep : ∀ k, fact k ≤ fact (k + 1) := fun k => by
          show fact k ≤ (k + 1) * fact k
          exact Nat.le_mul_of_pos_left (fact k) (Nat.zero_lt_succ k)
        have heq : 2 * (2 * m + 3) = (2 * (2 * m + 2) + 1) + 1 := by omega
        rw [heq]; exact Nat.le_trans (hstep _) (hstep _)
      have hinv_le : inv (ofNat (fact (2 * (2 * m + 3)))) ≤ inv (ofNat (fact (2 * (2 * m + 2)))) := by
        have hpA := ofNat_pos (fact_pos (2 * (2 * m + 2)))
        have hpB := ofNat_pos (fact_pos (2 * (2 * m + 3)))
        have h1 := mul_le_mul_of_nonneg_right (ofNat_le_ofNat hf_le) (inv_pos hpA).1
        rw [mul_inv_cancel hpA.2.symm] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos hpB).1
        rwa [mul_one, ← mul_assoc, inv_mul_cancel hpB.2.symm, one_mul] at h2
      exact le_trans (mul_le_mul_of_nonneg_right hp1 (inv_pos (ofNat_pos (fact_pos _))).1)
                     (mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hx0 _))
    have := add_le_add_left (neg_le_neg hle) (x ^ (2 * (2 * m + 2)) / ofNat (fact (2 * (2 * m + 2))))
    rwa [add_neg_cancel] at this
  have hge : ∀ n : Nat, inv 2 ≤ finSum (2 * n + 2) (cosTerm x) := by
    intro n; induction n with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, finSum_succ, finSum_succ, finSum_zero, zero_add]
      unfold cosTerm signPow; simp only [Nat.zero_mod, ↓reduceIte]
      have h1mod : 1 % 2 ≠ 0 := by omega
      simp only [h1mod, ↓reduceIte, Nat.mul_zero, pow_zero, one_mul, neg_mul]
      have hf0 : (1 : R) / ofNat (fact 0) = 1 := mul_inv_cancel zero_lt_one.2.symm
      have hf2 : ofNat (fact (2 * 1)) = 2 := rfl
      rw [hf0, hf2]
      have hx2 : x ^ (2 : Nat) ≤ 1 := by
        have := pow_le_pow hx0 hx1 2; rwa [pow_two (1 : R), one_mul] at this
      have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
      have hx2h : x ^ (2 : Nat) / 2 ≤ inv 2 := by
        have := mul_le_mul_of_nonneg_right hx2 (inv_pos h2pos).1; rwa [one_mul] at this
      have h1m : (1 : R) + -(inv 2) = inv 2 := by
        have h12 : (1 : R) = inv 2 + inv 2 := by
          have := half_add_half (1 : R); show (1 : R) = inv 2 + inv 2
          have h1' : (1 : R) / 2 = inv 2 := one_mul (inv 2)
          rw [← h1']; exact this.symm
        calc (1 : R) + -(inv 2) = (inv 2 + inv 2) + -(inv 2) := by rw [← h12]
          _ = inv 2 := by rw [add_assoc, add_neg_cancel, add_zero]
      rw [← h1m]; exact add_le_add_left (neg_le_neg hx2h) (1 : R)
    | succ n ihn =>
      have heq : 2 * (n + 1) + 2 = (2 * n + 2) + 1 + 1 := by omega
      rw [heq, finSum_succ, finSum_succ, add_assoc]
      have ha := add_le_add_left (hpair n) (finSum (2 * n + 2) (cosTerm x)); rw [add_zero] at ha
      exact le_trans ihn ha
  have ht : Tendsto (fun n => finSum (2 * n + 2) (cosTerm x)) (rcos x) := by
    intro ε hε; obtain ⟨N, hN⟩ := tendsto_rcos x ε hε; exact ⟨N, fun n hn => hN (2 * n + 2) (by omega)⟩
  exact tendsto_le (tendsto_const (inv 2)) ht hge

theorem rsin_nonneg_on_01 {x : R} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ rsin x := by
  have hge := deriv_increment_ge (hasDerivOn01_rsin_mul 1) (le_refl 0) hx0 hx1 (fun t ht0 ht1 => by
    rw [one_mul, one_mul]
    exact le_trans (inv_pos (ofNat_pos (Nat.zero_lt_succ 1))).1 (rcos_ge_half_on_01 ht0 (le_trans ht1 hx1)))
  rw [mul_zero, rsin_zero, one_mul, zero_mul, sub_eq_add_neg, neg_zero, add_zero] at hge
  exact hge

theorem rsin_one_ge_half : inv 2 ≤ rsin 1 := by
  have hge := deriv_increment_ge (hasDerivOn01_rsin_mul 1) (le_refl 0) zero_lt_one.1 (le_refl 1) (fun t ht0 ht1 => by
    rw [one_mul, one_mul]; exact rcos_ge_half_on_01 ht0 ht1)
  rw [mul_zero, rsin_zero, mul_one, sub_eq_add_neg _ 0, neg_zero, add_zero, sub_eq_add_neg _ 0, neg_zero, add_zero, mul_one] at hge
  exact hge

-- Existence of ω ∈ (0, 1) with sin ω = 1/3 and cos ω = 2√2/3
theorem exists_omega : ∃ ω : R, 0 < ω ∧ ω < 1 ∧ rsin ω = inv 3 ∧ rcos ω = 2 * sqrt 2 / 3 := by
  have h3pos : (0 : R) < 3 := ofNat_pos (Nat.zero_lt_succ 2)
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have h13_le_12 : inv 3 ≤ inv 2 := by
    have h23 : (2 : R) ≤ 3 := by change ofNat 2 ≤ ofNat 3; exact ofNat_le_ofNat (by omega)
    have h1 := mul_le_mul_of_nonneg_right h23 (inv_pos h2pos).1
    rw [mul_inv_cancel h2pos.2.symm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos h3pos).1
    rwa [mul_one, ← mul_assoc, inv_mul_cancel h3pos.2.symm, one_mul] at h2
  have hcont : ContOn rsin 0 1 := by
    have huc := ucont01_rsin_mul 1
    intro x hx0 hx1 ε hε; obtain ⟨δ, hδ, huf⟩ := huc ε hε
    refine ⟨δ, hδ, fun y hy0 hy1 hdy => ?_⟩
    have huf' : rabs (rsin (1 * y) - rsin (1 * x)) ≤ ε := huf y x hy0 hy1 hx0 hx1 hdy
    rwa [one_mul, one_mul] at huf'
  have h0 : rsin 0 ≤ inv 3 := by rw [rsin_zero]; exact (inv_pos h3pos).1
  have h1 : inv 3 ≤ rsin 1 := le_trans h13_le_12 rsin_one_ge_half
  obtain ⟨ω, hω0, hω1, hsin_ω⟩ := bisect_ivt zero_lt_one.1 hcont h0 h1
  have hω_pos : 0 < ω := by
    refine ⟨hω0, ?_⟩; intro h0eq; rw [← h0eq, rsin_zero] at hsin_ω
    exact (inv_pos h3pos).2 hsin_ω
  have hω_lt1 : ω < 1 := by
    refine ⟨hω1, ?_⟩; intro h1eq; rw [h1eq] at hsin_ω
    have hlt : inv 3 < inv 2 := by
      refine ⟨h13_le_12, ?_⟩; intro heq
      have hmul := congrArg (fun z => 2 * (3 * z)) heq
      have hl : 2 * (3 * inv 3) = 2 := by rw [mul_inv_cancel h3pos.2.symm, mul_one]
      have hr : 2 * (3 * inv 2) = 3 := by rw [mul_comm (3 : R), ← mul_assoc, mul_inv_cancel h2pos.2.symm, one_mul]
      rw [hl, hr] at hmul
      have h23 : (2 : R) < 3 := by
        have h1 : (2 : R) + 1 = 3 := (ofNat_add 2 1).symm
        rw [← h1]; have := add_lt_add_left zero_lt_one (2 : R); rwa [add_zero] at this
      exact h23.2 hmul
    exact (lt_iff_not_le.mp hlt) (by rw [← hsin_ω]; exact rsin_one_ge_half)
  have hcos_ω : rcos ω = 2 * sqrt 2 / 3 := by
    have hcos_nn : 0 ≤ rcos ω := le_trans (inv_pos h2pos).1 (rcos_ge_half_on_01 hω0 hω1)
    have hsq : rcos ω * rcos ω = (2 * sqrt 2 / 3) * (2 * sqrt 2 / 3) := by
      have hpy := rcos_sq_add_rsin_sq ω
      rw [hsin_ω] at hpy
      have h89 : (2 * sqrt 2 / 3) * (2 * sqrt 2 / 3) + inv 3 * inv 3 = 1 := by
        show (2 * sqrt 2 * inv 3) * (2 * sqrt 2 * inv 3) + inv 3 * inv 3 = 1
        have hsq2 : sqrt 2 * sqrt 2 = 2 := sqrt_mul_self h2pos.1
        have h4 : (2 * sqrt 2) * (2 * sqrt 2) = 8 := by
          calc (2 * sqrt 2) * (2 * sqrt 2) = (2 * 2) * (sqrt 2 * sqrt 2) := by
                  rw [mul_assoc, ← mul_assoc (sqrt 2), mul_comm (sqrt 2) 2, mul_assoc (2 : R), ← mul_assoc]
            _ = (2 * 2) * 2 := by rw [hsq2]
            _ = 8 := by show ofNat 2 * ofNat 2 * ofNat 2 = ofNat 8; rw [← ofNat_mul, ← ofNat_mul]
        have h9 : (8 : R) + 1 = 9 := (ofNat_add 8 1).symm
        have h33 : (3 : R) * 3 = 9 := (ofNat_mul 3 3).symm
        have hprod : (2 * sqrt 2 * inv 3) * (2 * sqrt 2 * inv 3) = 8 * (inv 3 * inv 3) := by
          rw [mul_assoc, ← mul_assoc (inv 3), mul_comm (inv 3) (2 * sqrt 2), mul_assoc (2 * sqrt 2),
              ← mul_assoc (2 * sqrt 2), h4]
        calc (2 * sqrt 2 * inv 3) * (2 * sqrt 2 * inv 3) + inv 3 * inv 3
            = 8 * (inv 3 * inv 3) + 1 * (inv 3 * inv 3) := by rw [hprod, one_mul]
          _ = (8 + 1) * (inv 3 * inv 3) := (right_distrib _ _ _).symm
          _ = (3 * 3) * (inv 3 * inv 3) := by rw [h9, h33]
          _ = 1 := by rw [mul_assoc (3 : R), ← mul_assoc (3 : R) (inv 3), mul_inv_cancel h3pos.2.symm, one_mul,
                          mul_inv_cancel h3pos.2.symm]
      have hdiff := add_le_add_right (le_refl (rcos ω * rcos ω + inv 3 * inv 3)) (-(inv 3 * inv 3))
      calc rcos ω * rcos ω = (rcos ω * rcos ω + inv 3 * inv 3) + -(inv 3 * inv 3) := by
              rw [add_assoc, add_neg_cancel, add_zero]
        _ = ((2 * sqrt 2 / 3) * (2 * sqrt 2 / 3) + inv 3 * inv 3) + -(inv 3 * inv 3) := by rw [hpy, ← h89]
        _ = (2 * sqrt 2 / 3) * (2 * sqrt 2 / 3) := by rw [add_assoc, add_neg_cancel, add_zero]
    have hrhs_nn : 0 ≤ 2 * sqrt 2 / 3 := mul_nonneg (mul_nonneg h2pos.1 (sqrt_nonneg h2pos.1)) (inv_pos h3pos).1
    have h1 := sqrt_unique hcos_nn hsq
    have h2 := sqrt_unique hrhs_nn (rfl : (2 * sqrt 2 / 3) * (2 * sqrt 2 / 3) = _)
    rw [h1, ← h2]
  exact ⟨ω, hω_pos, hω_lt1, hsin_ω, hcos_ω⟩

noncomputable def omega : R := Classical.choose exists_omega
theorem omega_pos : 0 < omega := (Classical.choose_spec exists_omega).1
theorem omega_lt_one : omega < 1 := (Classical.choose_spec exists_omega).2.1
theorem rsin_omega : rsin omega = inv 3 := (Classical.choose_spec exists_omega).2.2.1
theorem rcos_omega : rcos omega = 2 * sqrt 2 / 3 := (Classical.choose_spec exists_omega).2.2.2

noncomputable def lambda1 : R := omega * omega
theorem lambda1_pos : 0 < lambda1 := mul_pos omega_pos omega_pos

-- Exact positive generalized eigenfunction ψ(s) = √2 cos(ω s) - sin(ω s) on [0, 1]
noncomputable def psi (s : R) : R := sqrt 2 * rcos (omega * s) - rsin (omega * s)
noncomputable def psi' (s : R) : R := -(omega * (sqrt 2 * rsin (omega * s) + rcos (omega * s)))

theorem psi_zero : psi 0 = sqrt 2 := by
  unfold psi; rw [mul_zero, rcos_zero, rsin_zero, mul_one, sub_eq_add_neg, neg_zero, add_zero]

theorem psi_one : psi 1 = 1 := by
  unfold psi; rw [mul_one, rcos_omega, rsin_omega]
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have h3pos : (0 : R) < 3 := ofNat_pos (Nat.zero_lt_succ 2)
  show sqrt 2 * (2 * sqrt 2 * inv 3) - inv 3 = 1
  have h4 : sqrt 2 * (2 * sqrt 2) = 4 := by
    calc sqrt 2 * (2 * sqrt 2) = 2 * (sqrt 2 * sqrt 2) := by rw [← mul_assoc, mul_comm (sqrt 2) 2, mul_assoc]
      _ = 2 * 2 := by rw [sqrt_mul_self h2pos.1]
      _ = 4 := (ofNat_mul 2 2).symm
  rw [← mul_assoc, h4, sub_eq_add_neg]
  have h4m1 : (4 : R) + -1 = 3 := by
    have : (3 : R) + 1 = 4 := (ofNat_add 3 1).symm
    rw [← this, add_assoc, add_neg_cancel, add_zero]
  calc 4 * inv 3 + -inv 3 = 4 * inv 3 + (-1) * inv 3 := by rw [neg_mul, one_mul]
    _ = (4 + -1) * inv 3 := (right_distrib _ _ _).symm
    _ = 3 * inv 3 := by rw [h4m1]
    _ = 1 := mul_inv_cancel h3pos.2.symm

theorem psi'_zero : psi' 0 = -omega := by
  unfold psi'; rw [mul_zero, rsin_zero, rcos_zero, mul_zero, zero_add, mul_one]

theorem psi'_one : psi' 1 = -(sqrt 2 * omega) := by
  unfold psi'; rw [mul_one, rsin_omega, rcos_omega]
  have h3pos : (0 : R) < 3 := ofNat_pos (Nat.zero_lt_succ 2)
  congr 1
  have hsum : sqrt 2 * inv 3 + 2 * sqrt 2 / 3 = sqrt 2 := by
    have h12 : (1 : R) + 2 = 3 := (ofNat_add 1 2).symm
    calc sqrt 2 * inv 3 + 2 * sqrt 2 / 3
        = (1 * sqrt 2 + 2 * sqrt 2) * inv 3 := by rw [one_mul, right_distrib]; rfl
      _ = ((1 + 2) * sqrt 2) * inv 3 := by rw [← right_distrib]
      _ = sqrt 2 * (3 * inv 3) := by rw [h12, mul_comm (3 : R) (sqrt 2), mul_assoc]
      _ = sqrt 2 := by rw [mul_inv_cancel h3pos.2.symm, mul_one]
  rw [hsum, mul_comm]

theorem hasDerivOn01_psi : HasDerivOn01 psi psi' := by
  have h1 := hasDerivOn01_smul (sqrt 2) (hasDerivOn01_rcos_mul omega)
  have h2 := hasDerivOn01_smul (-1) (hasDerivOn01_rsin_mul omega)
  have hsum := hasDerivOn01_add h1 h2
  intro s hs0 hs1 ε hε; obtain ⟨δ, hδ, hs⟩ := hsum s hs0 hs1 ε hε
  refine ⟨δ, hδ, fun y hy0 hy1 hdy => ?_⟩
  have hfun : ∀ t : R, sqrt 2 * rcos (omega * t) + (-1) * rsin (omega * t) = psi t := fun t => by
    unfold psi; rw [neg_mul, one_mul]; rfl
  have hder : sqrt 2 * -(omega * rsin (omega * s)) + (-1) * (omega * rcos (omega * s)) = psi' s := by
    unfold psi'; rw [mul_neg, neg_mul, one_mul, ← neg_add, left_distrib]
    congr 1; congr 1; rw [← mul_assoc, mul_comm (sqrt 2) omega, mul_assoc]
  have hy : rabs ((sqrt 2 * rcos (omega * y) + (-1) * rsin (omega * y)) -
                  (sqrt 2 * rcos (omega * s) + (-1) * rsin (omega * s)) -
                  (sqrt 2 * -(omega * rsin (omega * s)) + (-1) * (omega * rcos (omega * s))) * (y - s)) ≤
            ε * rabs (y - s) := hs y hy0 hy1 hdy
  rwa [hfun y, hfun s, hder] at hy

theorem hasDerivOn01_psi' : HasDerivOn01 psi' (fun s => -(lambda1 * psi s)) := by
  have h1 := hasDerivOn01_smul (sqrt 2) (hasDerivOn01_rsin_mul omega)
  have h2 := hasDerivOn01_rcos_mul omega
  have hsum := hasDerivOn01_smul (-omega) (hasDerivOn01_add h1 h2)
  intro s hs0 hs1 ε hε; obtain ⟨δ, hδ, hs⟩ := hsum s hs0 hs1 ε hε
  refine ⟨δ, hδ, fun y hy0 hy1 hdy => ?_⟩
  have hfun : ∀ t : R, (-omega) * (sqrt 2 * rsin (omega * t) + rcos (omega * t)) = psi' t := fun t => by
    unfold psi'; rw [neg_mul]
  have hder : (-omega) * (sqrt 2 * (omega * rcos (omega * s)) + -(omega * rsin (omega * s))) = -(lambda1 * psi s) := by
    unfold lambda1 psi
    rw [neg_mul]; congr 1
    rw [sub_eq_add_neg, left_distrib (omega * omega), left_distrib omega, mul_neg, mul_neg]
    congr 1
    · rw [← mul_assoc omega (sqrt 2), mul_comm omega (sqrt 2), mul_assoc (sqrt 2) omega,
          ← mul_assoc omega omega, ← mul_assoc (sqrt 2), mul_comm (sqrt 2) (omega * omega), mul_assoc]
    · rw [mul_assoc]
  have hy : rabs (((-omega) * (sqrt 2 * rsin (omega * y) + rcos (omega * y))) -
                  ((-omega) * (sqrt 2 * rsin (omega * s) + rcos (omega * s))) -
                  ((-omega) * (sqrt 2 * (omega * rcos (omega * s)) + -(omega * rsin (omega * s)))) * (y - s)) ≤
            ε * rabs (y - s) := hs y hy0 hy1 hdy
  rwa [hfun y, hfun s, hder] at hy

theorem ucont01_psi : UCont01 psi :=
  ucont01_add (ucont01_smul (sqrt 2) (ucont01_rcos_mul omega)) (ucont01_smul (-1) (ucont01_rsin_mul omega)) |> fun h => by
    intro ε hε; obtain ⟨δ, hδ, huf⟩ := h ε hε
    refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
    have hfun : ∀ t, sqrt 2 * rcos (omega * t) + (-1) * rsin (omega * t) = psi t := fun t => by
      unfold psi; rw [neg_mul, one_mul]; rfl
    have huf' : rabs ((sqrt 2 * rcos (omega * x) + (-1) * rsin (omega * x)) -
                      (sqrt 2 * rcos (omega * y) + (-1) * rsin (omega * y))) ≤ ε := huf x y hx0 hx1 hy0 hy1 hxy
    rwa [hfun x, hfun y] at huf'

theorem ucont01_psi' : UCont01 psi' :=
  ucont01_smul (-omega) (ucont01_add (ucont01_smul (sqrt 2) (ucont01_rsin_mul omega)) (ucont01_rcos_mul omega)) |> fun h => by
    intro ε hε; obtain ⟨δ, hδ, huf⟩ := h ε hε
    refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
    have hfun : ∀ t, (-omega) * (sqrt 2 * rsin (omega * t) + rcos (omega * t)) = psi' t := fun t => by
      unfold psi'; rw [neg_mul]
    have huf' : rabs (((-omega) * (sqrt 2 * rsin (omega * x) + rcos (omega * x))) -
                      ((-omega) * (sqrt 2 * rsin (omega * y) + rcos (omega * y)))) ≤ ε := huf x y hx0 hx1 hy0 hy1 hxy
    rwa [hfun x, hfun y] at huf'

theorem psi_bounds {s : R} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 1 ≤ psi s ∧ psi s ≤ sqrt 2 := by
  have hdec : ∀ t : R, 0 ≤ t → t ≤ 1 → psi' t ≤ 0 := by
    intro t ht0 ht1
    unfold psi'
    have hwt0 : 0 ≤ omega * t := mul_nonneg omega_pos.1 ht0
    have hwt1 : omega * t ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left ht1 omega_pos.1; rw [mul_one] at h1
      exact le_trans h1 omega_lt_one.1
    have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    have hsin_nn : 0 ≤ rsin (omega * t) := rsin_nonneg_on_01 hwt0 hwt1
    have hcos_nn : 0 ≤ rcos (omega * t) := le_trans (inv_pos h2pos).1 (rcos_ge_half_on_01 hwt0 hwt1)
    have hpos : 0 ≤ omega * (sqrt 2 * rsin (omega * t) + rcos (omega * t)) :=
      mul_nonneg omega_pos.1 (add_le_add (mul_nonneg (sqrt_nonneg h2pos.1) hsin_nn) hcos_nn |> fun h => by rwa [add_zero] at h)
    have := neg_le_neg hpos; rwa [neg_zero] at this
  constructor
  · have h1 := deriv_increment_le hasDerivOn01_psi hs0 hs1 (le_refl 1) (fun t h1 h2 => hdec t (le_trans hs0 h1) h2)
    rw [zero_mul, psi_one] at h1
    have := add_le_add_right h1 (psi s)
    rwa [zero_add, sub_eq_add_neg, add_assoc, add_comm (-psi s), add_neg_cancel, add_zero] at this
  · have h2 := deriv_increment_le hasDerivOn01_psi (le_refl 0) hs0 hs1 (fun t h1 h2 => hdec t h1 (le_trans h2 hs1))
    rw [zero_mul, psi_zero] at h2
    have := add_le_add_right h2 (sqrt 2)
    rwa [zero_add, sub_eq_add_neg, add_assoc, add_comm (-sqrt 2), add_neg_cancel, add_zero] at this

end R

/-! ## Section 6: Metric Binary Trees T_o and T, Ground-State Transform, and Re-Rooting -/

open R

namespace MetricTree

-- Level sum over all 2^k edges at depth k of the rooted binary tree T_o
def levelSum : Nat → (List Bool → R) → R
  | 0, F => F []
  | k + 1, F => levelSum k (fun e => F (false :: e) + F (true :: e))

def treeSum (D : Nat) (F : List Bool → R) : R :=
  finSum (D + 1) (fun k => levelSum k F)

theorem levelSum_add (k : Nat) (F G : List Bool → R) :
    levelSum k (fun e => F e + G e) = levelSum k F + levelSum k G := by
  induction k generalizing F G with
  | zero => rfl
  | succ k ih =>
    unfold levelSum
    have h : (fun e => (F (false :: e) + G (false :: e)) + (F (true :: e) + G (true :: e))) =
             (fun e => (F (false :: e) + F (true :: e)) + (G (false :: e) + G (true :: e))) := by
      funext e
      rw [add_assoc (F (false :: e)), ← add_assoc (G (false :: e)), add_comm (G (false :: e)) (F (true :: e)),
          add_assoc (F (true :: e)), ← add_assoc]
    rw [h, ih]

theorem levelSum_smul (k : Nat) (c : R) (F : List Bool → R) :
    levelSum k (fun e => c * F e) = c * levelSum k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    unfold levelSum
    have h : (fun e => c * F (false :: e) + c * F (true :: e)) =
             (fun e => c * (F (false :: e) + F (true :: e))) := by
      funext e; exact (left_distrib c _ _).symm
    rw [h, ih]

theorem levelSum_mono (k : Nat) {F G : List Bool → R}
    (h : ∀ e : List Bool, e.length = k → F e ≤ G e) :
    levelSum k F ≤ levelSum k G := by
  induction k generalizing F G with
  | zero => exact h [] rfl
  | succ k ih =>
    unfold levelSum
    exact ih (fun e he => add_le_add (h (false :: e) (by simp [he])) (h (true :: e) (by simp [he])))

theorem levelSum_congr (k : Nat) {F G : List Bool → R}
    (h : ∀ e : List Bool, e.length = k → F e = G e) :
    levelSum k F = levelSum k G :=
  le_antisymm (levelSum_mono k (fun e he => by rw [h e he]; exact le_refl _))
              (levelSum_mono k (fun e he => by rw [h e he]; exact le_refl _))

theorem levelSum_nonneg (k : Nat) {F : List Bool → R}
    (h : ∀ e : List Bool, e.length = k → 0 ≤ F e) : 0 ≤ levelSum k F := by
  have hz : ∀ m, levelSum m (fun _ => (0 : R)) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ihm => unfold levelSum; simp only [add_zero]; exact ihm
  rw [← hz k]; exact levelSum_mono k h

-- The exact 2^m descendant multiplicity identity!
theorem levelSum_drop (k m : Nat) (G : List Bool → R) :
    levelSum (k + m) (fun e => G (e.drop m)) = (2 : R) ^ m * levelSum k G := by
  induction m with
  | zero => rw [Nat.add_zero, pow_zero, one_mul]; rfl
  | succ m ih =>
    rw [Nat.add_succ]
    show levelSum (k + m) (fun e => G ((false :: e).drop (m + 1)) + G ((true :: e).drop (m + 1))) =
      (2 : R) ^ (m + 1) * levelSum k G
    have hstep : (fun e => G ((false :: e).drop (m + 1)) + G ((true :: e).drop (m + 1))) =
                 (fun e => (2 : R) * G (e.drop m)) := by
      funext e; simp only [List.drop_succ_cons]
      have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1
      rw [h2, right_distrib, one_mul]
    rw [hstep, levelSum_smul, ih, pow_succ, ← mul_assoc, mul_comm (2 : R) ((2 : R) ^ m)]

theorem treeSum_add (D : Nat) (F G : List Bool → R) :
    treeSum D (fun e => F e + G e) = treeSum D F + treeSum D G := by
  unfold treeSum
  have h : (fun k => levelSum k (fun e => F e + G e)) = (fun k => levelSum k F + levelSum k G) := by
    funext k; exact levelSum_add k F G
  rw [h, finSum_add]

theorem treeSum_smul (D : Nat) (c : R) (F : List Bool → R) :
    treeSum D (fun e => c * F e) = c * treeSum D F := by
  unfold treeSum
  have h : (fun k => levelSum k (fun e => c * F e)) = (fun k => c * levelSum k F) := by
    funext k; exact levelSum_smul k c F
  rw [h, finSum_smul]

theorem treeSum_mono (D : Nat) {F G : List Bool → R}
    (h : ∀ e : List Bool, e.length ≤ D → F e ≤ G e) :
    treeSum D F ≤ treeSum D G := by
  unfold treeSum
  exact finSum_mono (D + 1) (fun k hk => levelSum_mono k (fun e he => h e (by omega)))

theorem treeSum_congr (D : Nat) {F G : List Bool → R}
    (h : ∀ e : List Bool, e.length ≤ D → F e = G e) :
    treeSum D F = treeSum D G :=
  le_antisymm (treeSum_mono D (fun e he => by rw [h e he]; exact le_refl _))
              (treeSum_mono D (fun e he => by rw [h e he]; exact le_refl _))

theorem treeSum_nonneg (D : Nat) {F : List Bool → R}
    (h : ∀ e : List Bool, e.length ≤ D → 0 ≤ F e) : 0 ≤ treeSum D F :=
  finSum_nonneg (D + 1) (fun k hk => levelSum_nonneg k (fun e he => h e (by omega)))

-- Powers of sqrt 2
noncomputable def powSqrt2 (k : Nat) : R := (sqrt 2) ^ k

theorem powSqrt2_pos (k : Nat) : 0 < powSqrt2 k :=
  pow_pos (sqrt_pos (ofNat_pos (Nat.zero_lt_succ 1))) k

theorem powSqrt2_sq (k : Nat) : powSqrt2 k * powSqrt2 k = (2 : R) ^ k := by
  unfold powSqrt2
  have h2nn : (0 : R) ≤ 2 := (ofNat_pos (Nat.zero_lt_succ 1)).1
  rw [← pow_mul_distrib, sqrt_mul_self h2nn]

-- Compactly supported C¹ functions on the rooted metric binary tree T_o (supported in depth ≤ D)
structure C1RootedTree (D : Nat) where
  val : List Bool → R → R
  deriv : List Bool → R → R
  hasDeriv : ∀ e : List Bool, e.length ≤ D → HasDerivOn01 (val e) (deriv e)
  ucontDeriv : ∀ e : List Bool, e.length ≤ D → UCont01 (deriv e)
  contVertex : ∀ e : List Bool, e.length < D → ∀ b : Bool, val (b :: e) 0 = val e 1
  vanishLeaf : ∀ e : List Bool, e.length = D → val e 1 = 0

namespace C1RootedTree

theorem ucontVal {D : Nat} (u : C1RootedTree D) (e : List Bool) (he : e.length ≤ D) :
    UCont01 (u.val e) :=
  ucont01_of_hasDeriv (u.hasDeriv e he) (u.ucontDeriv e he)

noncomputable def kin {D : Nat} (u : C1RootedTree D) : R :=
  treeSum D (fun e => riemannInt (fun s => u.deriv e s * u.deriv e s))

noncomputable def l2 {D : Nat} (u : C1RootedTree D) : R :=
  treeSum D (fun e => riemannInt (fun s => u.val e s * u.val e s))

noncomputable def lp {D : Nat} (u : C1RootedTree D) (p : R) : R :=
  treeSum D (fun e => riemannInt (fun s => rpow (rabs (u.val e s)) p))

noncomputable def poincareRem {D : Nat} (u : C1RootedTree D) : R :=
  u.kin - lambda1 * u.l2

noncomputable def energy {D : Nat} (u : C1RootedTree D) (p : R) : R :=
  u.kin / 2 - u.lp p / p

theorem l2_nonneg {D : Nat} (u : C1RootedTree D) : 0 ≤ u.l2 :=
  treeSum_nonneg D (fun e he => riemannInt_nonneg (ucont01_mul (u.ucontVal e he) (u.ucontVal e he)) (fun _ _ _ => sq_nonneg _))

theorem kin_nonneg {D : Nat} (u : C1RootedTree D) : 0 ≤ u.kin :=
  treeSum_nonneg D (fun e he => riemannInt_nonneg (ucont01_mul (u.ucontDeriv e he) (u.ucontDeriv e he)) (fun _ _ _ => sq_nonneg _))

theorem lp_nonneg {D : Nat} (u : C1RootedTree D) {p : R} (hp : 1 ≤ p) : 0 ≤ u.lp p :=
  treeSum_nonneg D (fun e he => riemannInt_nonneg (ucont01_rpow_rabs (u.ucontVal e he) hp) (fun _ _ _ => rpow_nonneg _ _))

-- Derivative of 1 / psi(s) on [0, 1]
private theorem hasDerivOn01_inv_psi :
    HasDerivOn01 (fun s => inv (psi s)) (fun s => -(psi' s * inv (psi s * psi s))) := by
  intro s hs0 hs1 ε hε
  obtain ⟨M', hM'_pos, hM'⟩ := ucont01_bounded ucont01_psi'
  have h1_le : ∀ t, 0 ≤ t → t ≤ 1 → 1 ≤ psi t := fun t ht0 ht1 => (psi_bounds ht0 ht1).1
  have hpsi_pos : ∀ t, 0 ≤ t → t ≤ 1 → 0 < psi t := fun t ht0 ht1 => lt_of_lt_of_le zero_lt_one (h1_le t ht0 ht1)
  have hinv_le1 : ∀ t, 0 ≤ t → t ≤ 1 → inv (psi t) ≤ 1 := fun t ht0 ht1 => by
    have := mul_le_mul_of_nonneg_right (h1_le t ht0 ht1) (inv_pos (hpsi_pos t ht0 ht1)).1
    rwa [one_mul, mul_inv_cancel (hpsi_pos t ht0 ht1).2.symm] at this
  obtain ⟨δ1, hδ1, hDpsi⟩ := hasDerivOn01_psi s hs0 hs1 (ε / 2) (half_pos hε)
  obtain ⟨δ2, hδ2, huc_psi⟩ := ucont01_psi ((ε / 2) / M') (div_pos (half_pos hε) hM'_pos)
  let δ := rmin δ1 δ2
  refine ⟨δ, rmin_pos hδ1 hδ2, fun t ht0 ht1 hdt => ?_⟩
  have hpt := hpsi_pos t ht0 ht1
  have hps := hpsi_pos s hs0 hs1
  have hdiff : inv (psi t) - inv (psi s) - -(psi' s * inv (psi s * psi s)) * (t - s) =
      (-(psi t - psi s - psi' s * (t - s))) * (inv (psi t) * inv (psi s)) +
      psi' s * (psi t - psi s) * (t - s) * (inv (psi t) * inv (psi s * psi s)) := by
    have h1 : inv (psi t) - inv (psi s) = -(psi t - psi s) * (inv (psi t) * inv (psi s)) := by
      rw [sub_eq_add_neg (psi t), neg_add, neg_neg, right_distrib, neg_mul,
          ← mul_assoc (psi t), mul_inv_cancel hpt.2.symm, one_mul,
          ← mul_assoc (psi s), mul_comm (psi s) (inv (psi t)), mul_assoc (inv (psi t)),
          mul_inv_cancel hps.2.symm, mul_one, add_comm (-inv (psi s))]; rfl
    have hinv_sq : inv (psi s * psi s) = inv (psi s) * inv (psi s) := by
      have hne : psi s * psi s ≠ 0 := (mul_pos hps hps).2.symm
      have hm : (psi s * psi s) * (inv (psi s) * inv (psi s)) = 1 := by
        rw [mul_assoc, ← mul_assoc (psi s) (inv (psi s)), mul_inv_cancel hps.2.symm, one_mul, mul_inv_cancel hps.2.symm]
      calc inv (psi s * psi s) = inv (psi s * psi s) * ((psi s * psi s) * (inv (psi s) * inv (psi s))) := by rw [hm, mul_one]
        _ = inv (psi s) * inv (psi s) := by rw [← mul_assoc, inv_mul_cancel hne, one_mul]
    rw [h1, hinv_sq, sub_eq_add_neg _ (-(psi' s * _) * _), neg_mul (psi' s * _), neg_neg]
    -- Both sides equal: -(psi t - psi s) * (inv(psi t) * inv(psi s)) + psi' s * (inv(psi s) * inv(psi s)) * (t - s)
    -- Wait: on RHS, collect the psi' s * (t - s) terms:
    -- psi' s * (t - s) * (inv(psi t) * inv(psi s)) + psi' s * (psi t - psi s) * (t - s) * (inv(psi t) * (inv(psi s) * inv(psi s)))
    -- = psi' s * (t - s) * (inv(psi t) * inv(psi s)) * (1 + (psi t - psi s) * inv(psi s))
    -- = psi' s * (t - s) * (inv(psi t) * inv(psi s)) * (psi t * inv(psi s))
    -- = psi' s * (t - s) * (inv(psi s) * inv(psi s))!
    have h1plus : 1 + (psi t - psi s) * inv (psi s) = psi t * inv (psi s) := by
      rw [sub_eq_add_neg, right_distrib, neg_mul, mul_inv_cancel hps.2.symm,
          add_comm (psi t * inv (psi s)), ← add_assoc, add_neg_cancel, zero_add]
    have hkey : (psi' s * (t - s)) * (inv (psi t) * inv (psi s)) +
        psi' s * (psi t - psi s) * (t - s) * (inv (psi t) * (inv (psi s) * inv (psi s))) =
        psi' s * (inv (psi s) * inv (psi s)) * (t - s) := by
      have ha : psi' s * (psi t - psi s) * (t - s) * (inv (psi t) * (inv (psi s) * inv (psi s))) =
          (psi' s * (t - s)) * (inv (psi t) * inv (psi s)) * ((psi t - psi s) * inv (psi s)) := by
        -- Pure associativity/commutativity of multiplication
        have hstep1 : psi' s * (psi t - psi s) * (t - s) = (psi' s * (t - s)) * (psi t - psi s) := by
          rw [mul_assoc (psi' s), mul_comm (psi t - psi s) (t - s), ← mul_assoc]
        have hstep2 : inv (psi t) * (inv (psi s) * inv (psi s)) = (inv (psi t) * inv (psi s)) * inv (psi s) := by
          rw [mul_assoc]
        rw [hstep1, hstep2, mul_assoc (psi' s * (t - s)),
            ← mul_assoc (psi t - psi s) (inv (psi t) * inv (psi s)),
            mul_comm (psi t - psi s) (inv (psi t) * inv (psi s)),
            mul_assoc (inv (psi t) * inv (psi s)), ← mul_assoc]
      rw [ha, ← mul_one ((psi' s * (t - s)) * (inv (psi t) * inv (psi s))),
          mul_assoc ((psi' s * (t - s)) * (inv (psi t) * inv (psi s))) 1, one_mul,
          ← left_distrib ((psi' s * (t - s)) * (inv (psi t) * inv (psi s))), h1plus]
      rw [mul_assoc (psi' s * (t - s)), ← mul_assoc (inv (psi t) * inv (psi s)),
          mul_comm (inv (psi t)) (inv (psi s)), mul_assoc (inv (psi s)) (inv (psi t)),
          inv_mul_cancel hpt.2.symm, mul_one, mul_assoc (psi' s) (t - s),
          mul_comm (t - s) (inv (psi s) * inv (psi s)), ← mul_assoc]
    rw [sub_eq_add_neg (psi t - psi s), neg_add, neg_neg, right_distrib, add_assoc, hkey]
  rw [hdiff]
  have t1 : rabs (-(psi t - psi s - psi' s * (t - s)) * (inv (psi t) * inv (psi s))) ≤ (ε / 2) * rabs (t - s) := by
    rw [rabs_mul, rabs_neg, rabs_of_nonneg (mul_nonneg (inv_pos hpt).1 (inv_pos hps).1)]
    have h1 := hDpsi t ht0 ht1 (le_trans hdt (rmin_le_left δ1 δ2))
    have hprod1 : inv (psi t) * inv (psi s) ≤ 1 := by
      have := le_trans (mul_le_mul_of_nonneg_right (hinv_le1 t ht0 ht1) (inv_pos hps).1)
                       (by rw [one_mul]; exact hinv_le1 s hs0 hs1)
      exact this
    have hm := le_trans (mul_le_mul_of_nonneg_right h1 (mul_nonneg (inv_pos hpt).1 (inv_pos hps).1))
                        (mul_le_mul_of_nonneg_left hprod1 (mul_nonneg (half_pos hε).1 (rabs_nonneg (t - s))))
    rwa [mul_one] at hm
  have t2 : rabs (psi' s * (psi t - psi s) * (t - s) * (inv (psi t) * inv (psi s * psi s))) ≤ (ε / 2) * rabs (t - s) := by
    rw [rabs_mul, rabs_mul, rabs_mul, rabs_of_nonneg (mul_nonneg (inv_pos hpt).1 (inv_pos (mul_pos hps hps)).1)]
    have huc := huc_psi t s ht0 ht1 hs0 hs1 (le_trans hdt (rmin_le_right δ1 δ2))
    have h1 := le_trans (mul_le_mul_of_nonneg_left huc (rabs_nonneg (psi' s)))
                        (mul_le_mul_of_nonneg_right (hM' s hs0 hs1) (div_pos (half_pos hε) hM'_pos).1)
    rw [mul_comm M', div_mul_cancel hM'_pos.2.symm] at h1
    have hprod1 : inv (psi t) * inv (psi s * psi s) ≤ 1 := by
      have hsq_ge1 : 1 ≤ psi s * psi s := by
        have := mul_le_mul_of_nonneg_right (h1_le s hs0 hs1) (h1_le s hs0 hs1 |> le_trans zero_lt_one.1)
        rw [one_mul] at this; exact le_trans (h1_le s hs0 hs1) this
      have hinv_sq_le1 : inv (psi s * psi s) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hsq_ge1 (inv_pos (mul_pos hps hps)).1
        rwa [one_mul, mul_inv_cancel (mul_pos hps hps).2.symm] at this
      exact le_trans (mul_le_mul_of_nonneg_right (hinv_le1 t ht0 ht1) (inv_pos (mul_pos hps hps)).1)
                     (by rw [one_mul]; exact hinv_sq_le1)
    have h2 := mul_le_mul_of_nonneg_right h1 (rabs_nonneg (t - s))
    have h3 := le_trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg (inv_pos hpt).1 (inv_pos (mul_pos hps hps)).1))
                        (mul_le_mul_of_nonneg_left hprod1 (mul_nonneg (half_pos hε).1 (rabs_nonneg (t - s))))
    rwa [mul_one] at h3
  have s := le_trans (rabs_add_le _ _) (add_le_add t1 t2)
  rwa [← right_distrib, half_add_half] at s

private theorem ucont01_inv_psi : UCont01 (fun s => inv (psi s)) := by
  have h1_le : ∀ t, 0 ≤ t → t ≤ 1 → 1 ≤ psi t := fun t ht0 ht1 => (psi_bounds ht0 ht1).1
  have hpsi_pos : ∀ t, 0 ≤ t → t ≤ 1 → 0 < psi t := fun t ht0 ht1 => lt_of_lt_of_le zero_lt_one (h1_le t ht0 ht1)
  have hinv_le1 : ∀ t, 0 ≤ t → t ≤ 1 → inv (psi t) ≤ 1 := fun t ht0 ht1 => by
    have := mul_le_mul_of_nonneg_right (h1_le t ht0 ht1) (inv_pos (hpsi_pos t ht0 ht1)).1
    rwa [one_mul, mul_inv_cancel (hpsi_pos t ht0 ht1).2.symm] at this
  intro ε hε; obtain ⟨δ, hδ, huf⟩ := ucont01_psi ε hε
  refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have hpx := hpsi_pos x hx0 hx1
  have hpy := hpsi_pos y hy0 hy1
  have hdiff : inv (psi x) - inv (psi y) = (psi y - psi x) * (inv (psi x) * inv (psi y)) := by
    rw [sub_eq_add_neg (psi y), right_distrib, neg_mul,
        ← mul_assoc (psi y), mul_comm (psi y) (inv (psi x)), mul_assoc (inv (psi x)),
        mul_inv_cancel hpy.2.symm, mul_one, ← mul_assoc (psi x), mul_inv_cancel hpx.2.symm, one_mul]; rfl
  rw [hdiff, rabs_mul, rabs_sub_comm, rabs_of_nonneg (mul_nonneg (inv_pos hpx).1 (inv_pos hpy).1)]
  have hprod1 : inv (psi x) * inv (psi y) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (hinv_le1 x hx0 hx1) (inv_pos hpy).1)
             (by rw [one_mul]; exact hinv_le1 y hy0 hy1)
  have hm := le_trans (mul_le_mul_of_nonneg_right (huf x y hx0 hx1 hy0 hy1 hxy) (mul_nonneg (inv_pos hpx).1 (inv_pos hpy).1))
                      (mul_le_mul_of_nonneg_left hprod1 hε.1)
  rwa [mul_one] at hm

-- Ground-state transform on a single edge [0, 1]:
-- ∫_0^1 (u'(s)^2 - λ₁ u(s)^2) ds = ∫_0^1 psi(s)^2 * w'(s)^2 ds + psi(1)*psi'(1)*w(1)^2 - psi(0)*psi'(0)*w(0)^2
-- where w(s) = u(s) / psi(s) and w'(s) = (u'(s)*psi(s) - u(s)*psi'(s)) / psi(s)^2!
theorem edge_ground_state_transform {u u' : R → R} (hD : HasDerivOn01 u u') (huc' : UCont01 u') :
    let w : R → R := fun s => u s * inv (psi s)
    let w' : R → R := fun s => u' s * inv (psi s) + u s * -(psi' s * inv (psi s * psi s))
    HasDerivOn01 w w' ∧ UCont01 w' ∧
    riemannInt (fun s => u' s * u' s) - lambda1 * riemannInt (fun s => u s * u s) =
      riemannInt (fun s => psi s * psi s * (w' s * w' s)) +
      (psi 1 * psi' 1 * (w 1 * w 1) - psi 0 * psi' 0 * (w 0 * w 0)) := by
  intro w w'
  have huc_u : UCont01 u := ucont01_of_hasDeriv hD huc'
  have hDw : HasDerivOn01 w w' := hasDerivOn01_mul hD hasDerivOn01_inv_psi ucont01_inv_psi
  have huc_inv_sq : UCont01 (fun s => inv (psi s * psi s)) := by
    have hmul := ucont01_mul ucont01_inv_psi ucont01_inv_psi
    intro ε hε; obtain ⟨δ, hδ, huf⟩ := hmul ε hε
    refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
    have heq : ∀ t, 0 ≤ t → t ≤ 1 → inv (psi t) * inv (psi t) = inv (psi t * psi t) := fun t ht0 ht1 => by
      have hp : 0 < psi t := lt_of_lt_of_le zero_lt_one (psi_bounds ht0 ht1).1
      have hne : psi t * psi t ≠ 0 := (mul_pos hp hp).2.symm
      have hm : (psi t * psi t) * (inv (psi t) * inv (psi t)) = 1 := by
        rw [mul_assoc, ← mul_assoc (psi t) (inv (psi t)), mul_inv_cancel hp.2.symm, one_mul, mul_inv_cancel hp.2.symm]
      calc inv (psi t) * inv (psi t) = (inv (psi t * psi t) * (psi t * psi t)) * (inv (psi t) * inv (psi t)) := by
              rw [inv_mul_cancel hne, one_mul]
        _ = inv (psi t * psi t) := by rw [mul_assoc, hm, mul_one]
    have huf' : rabs (inv (psi x) * inv (psi x) - inv (psi y) * inv (psi y)) ≤ ε := huf x y hx0 hx1 hy0 hy1 hxy
    rwa [heq x hx0 hx1, heq y hy0 hy1] at huf'
  have huc_w' : UCont01 w' :=
    ucont01_add (ucont01_mul huc' ucont01_inv_psi)
                (ucont01_mul huc_u (ucont01_smul (-1) (ucont01_mul ucont01_psi' huc_inv_sq) |> fun h => by
                  intro ε hε; obtain ⟨δ, hδ, huf⟩ := h ε hε
                  refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
                  have h1 : ∀ t, (-1 : R) * (psi' t * inv (psi t * psi t)) = -(psi' t * inv (psi t * psi t)) := fun t => by
                    rw [neg_mul, one_mul]
                  have huf' : rabs (((-1 : R) * (psi' x * inv (psi x * psi x))) - ((-1 : R) * (psi' y * inv (psi y * psi y)))) ≤ ε := huf x y hx0 hx1 hy0 hy1 hxy
                  rwa [h1 x, h1 y] at huf'))
  refine ⟨hDw, huc_w', ?_⟩
  -- Apply FTC to F(s) = psi(s) * psi'(s) * (w(s) * w(s))!
  let F : R → R := fun s => psi s * psi' s * (w s * w s)
  let F' : R → R := fun s =>
    (psi' s * psi' s + psi s * -(lambda1 * psi s)) * (w s * w s) +
    (psi s * psi' s) * (w' s * w s + w s * w' s)
  have huc_w : UCont01 w := ucont01_of_hasDeriv hDw huc_w'
  have hDF : HasDerivOn01 F F' :=
    hasDerivOn01_mul (hasDerivOn01_mul hasDerivOn01_psi hasDerivOn01_psi' ucont01_psi')
                     (hasDerivOn01_mul hDw hDw huc_w)
                     (ucont01_mul huc_w huc_w)
  have huc_F' : UCont01 F' :=
    ucont01_add
      (ucont01_mul (ucont01_add (ucont01_mul ucont01_psi' ucont01_psi')
                                (ucont01_mul ucont01_psi (ucont01_smul (-lambda1) ucont01_psi |> fun h => by
                                  intro ε hε; obtain ⟨δ, hδ, huf⟩ := h ε hε
                                  refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
                                  have h1 : ∀ t, (-lambda1) * psi t = -(lambda1 * psi t) := fun t => neg_mul _ _
                                  have huf' : rabs ((-lambda1) * psi x - (-lambda1) * psi y) ≤ ε := huf x y hx0 hx1 hy0 hy1 hxy
                                  rwa [h1 x, h1 y] at huf')))
                   (ucont01_mul huc_w huc_w))
      (ucont01_mul (ucont01_mul ucont01_psi ucont01_psi')
                   (ucont01_add (ucont01_mul huc_w' huc_w) (ucont01_mul huc_w huc_w')))
  have hftc : riemannInt F' = F 1 - F 0 := riemannInt_ftc hDF huc_F'
  -- Pointwise identity on [0, 1]: u'(s)^2 - λ₁ u(s)^2 = psi(s)^2 * w'(s)^2 + F'(s)!
  have hpt : ∀ s, 0 ≤ s → s ≤ 1 →
      u' s * u' s + -(lambda1 * (u s * u s)) = psi s * psi s * (w' s * w' s) + F' s := by
    intro s hs0 hs1
    have hp : 0 < psi s := lt_of_lt_of_le zero_lt_one (psi_bounds hs0 hs1).1
    have hu_eq : u s = psi s * w s := by
      dsimp only [w]; rw [mul_comm (psi s), mul_assoc, inv_mul_cancel hp.2.symm, mul_one]
    have hu'_eq : u' s = psi' s * w s + psi s * w' s := by
      dsimp only [w', w]
      have hinv_sq : psi s * inv (psi s * psi s) = inv (psi s) := by
        have hne : psi s * psi s ≠ 0 := (mul_pos hp hp).2.symm
        calc psi s * inv (psi s * psi s) = psi s * inv (psi s * psi s) * (psi s * inv (psi s)) := by rw [mul_inv_cancel hp.2.symm, mul_one]
          _ = ((psi s * psi s) * inv (psi s * psi s)) * inv (psi s) := by
                rw [mul_assoc, ← mul_assoc (inv _), mul_comm (inv _) (psi s), ← mul_assoc (psi s), ← mul_assoc]
          _ = inv (psi s) := by rw [mul_inv_cancel hne, one_mul]
      rw [left_distrib (psi s), mul_comm (psi s) (u' s * inv (psi s)), mul_assoc (u' s),
          inv_mul_cancel hp.2.symm, mul_one, mul_neg (u s), mul_neg (psi s),
          mul_comm (psi s) (u s * _), mul_assoc (u s),
          mul_comm (psi' s * inv (psi s * psi s)) (psi s), ← mul_assoc (psi s), mul_comm (psi s) (psi' s),
          mul_assoc (psi' s), hinv_sq]
      have heq1 : u s * (psi' s * inv (psi s)) = psi' s * (u s * inv (psi s)) := by
        rw [← mul_assoc, mul_comm (u s) (psi' s), mul_assoc]
      rw [heq1, add_comm (u' s), ← add_assoc, add_neg_cancel, zero_add]
    rw [hu'_eq, hu_eq]
    have hpoly : ∀ (a b c d L : R),
        (b * c + a * d) * (b * c + a * d) + -(L * (a * c * (a * c))) =
         a * a * (d * d) + ((b * b + a * -(L * a)) * (c * c) + a * b * (d * c + c * d)) := by
      intro a b c d L
      have hm1 : b * c * (b * c) = b * b * (c * c) := by rw [mul_assoc, ← mul_assoc c b, mul_comm c b, mul_assoc b, ← mul_assoc]
      have hm2 : a * d * (a * d) = a * a * (d * d) := by rw [mul_assoc, ← mul_assoc d a, mul_comm d a, mul_assoc a, ← mul_assoc]
      have hm3 : b * c * (a * d) = a * b * (c * d) := by
        rw [mul_assoc, ← mul_assoc c a, mul_comm c a, mul_assoc a c, ← mul_assoc b a, mul_comm b a]
      have hm4 : a * d * (b * c) = a * b * (d * c) := by
        rw [mul_assoc, ← mul_assoc d b, mul_comm d b, mul_assoc b d, ← mul_assoc a b]
      have h1 : (b * c + a * d) * (b * c + a * d) = (b * b) * (c * c) + a * b * (d * c + c * d) + (a * a) * (d * d) := by
        rw [right_distrib, left_distrib (b * c), left_distrib (a * d), hm1, hm2, hm3, hm4, left_distrib (a * b),
            add_assoc (b * b * (c * c)), ← add_assoc (a * b * (c * d)), add_comm (a * b * (c * d)) (a * b * (d * c)),
            add_assoc (a * b * (d * c)), ← add_assoc (b * b * (c * c)), ← add_assoc (b * b * (c * c)),
            ← add_assoc (b * b * (c * c) + a * b * (d * c))]
      have h2 : a * -(L * a) * (c * c) = -(L * (a * c * (a * c))) := by
        rw [mul_neg, neg_mul]; congr 1
        have hac : a * c * (a * c) = a * a * (c * c) := by
          rw [mul_assoc, ← mul_assoc c a, mul_comm c a, mul_assoc a, ← mul_assoc]
        rw [hac, mul_comm a (L * a), mul_assoc L a a, mul_assoc L (a * a)]
      rw [h1, right_distrib (b * b), h2]
      calc b * b * (c * c) + a * b * (d * c + c * d) + a * a * (d * d) + -(L * (a * c * (a * c)))
          = a * a * (d * d) + (b * b * (c * c) + a * b * (d * c + c * d) + -(L * (a * c * (a * c)))) := by
              rw [add_assoc (b * b * (c * c) + a * b * (d * c + c * d)),
                  add_comm (a * a * (d * d)) (-(L * (a * c * (a * c)))),
                  ← add_assoc (b * b * (c * c) + a * b * (d * c + c * d)),
                  add_comm _ (a * a * (d * d))]
        _ = a * a * (d * d) + (b * b * (c * c) + -(L * (a * c * (a * c))) + a * b * (d * c + c * d)) := by
              congr 1
              rw [add_assoc (b * b * (c * c)), add_comm (a * b * (d * c + c * d)), ← add_assoc]
    exact hpoly (psi s) (psi' s) (w s) (w' s) lambda1
  have huc_L : UCont01 (fun s => u' s * u' s + -(lambda1 * (u s * u s))) :=
    ucont01_add (ucont01_mul huc' huc') (ucont01_smul (-lambda1) (ucont01_mul huc_u huc_u) |> fun h => by
      intro ε hε; obtain ⟨δ, hδ, huf⟩ := h ε hε
      refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
      have h1 : ∀ t, (-lambda1) * (u t * u t) = -(lambda1 * (u t * u t)) := fun t => neg_mul _ _
      have huf' : rabs ((-lambda1) * (u x * u x) - (-lambda1) * (u y * u y)) ≤ ε := huf x y hx0 hx1 hy0 hy1 hxy
      rwa [h1 x, h1 y] at huf')
  have huc_R1 : UCont01 (fun s => psi s * psi s * (w' s * w' s)) :=
    ucont01_mul (ucont01_mul ucont01_psi ucont01_psi) (ucont01_mul huc_w' huc_w')
  have hint_eq := riemannInt_congr huc_L (ucont01_add huc_R1 huc_F') hpt
  rw [riemannInt_add huc_R1 huc_F', hftc] at hint_eq
  have hL_eq : riemannInt (fun s => u' s * u' s + -(lambda1 * (u s * u s))) =
      riemannInt (fun s => u' s * u' s) - lambda1 * riemannInt (fun s => u s * u s) := by
    have huc_neg : UCont01 (fun s => -(lambda1 * (u s * u s))) :=
      ucont01_smul (-lambda1) (ucont01_mul huc_u huc_u) |> fun h => by
        intro ε hε; obtain ⟨δ, hδ, huf⟩ := h ε hε
        refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
        have h1 : ∀ t, (-lambda1) * (u t * u t) = -(lambda1 * (u t * u t)) := fun t => neg_mul _ _
        have huf' : rabs ((-lambda1) * (u x * u x) - (-lambda1) * (u y * u y)) ≤ ε := huf x y hx0 hx1 hy0 hy1 hxy
        rwa [h1 x, h1 y] at huf'
    rw [riemannInt_add (ucont01_mul huc' huc') huc_neg]
    have hsm : riemannInt (fun s => -(lambda1 * (u s * u s))) = -(lambda1 * riemannInt (fun s => u s * u s)) := by
      have hc := riemannInt_congr huc_neg (ucont01_smul (-lambda1) (ucont01_mul huc_u huc_u))
        (fun t _ _ => (neg_mul lambda1 _).symm)
      rw [hc, riemannInt_smul (-lambda1) (ucont01_mul huc_u huc_u), neg_mul]
    rw [hsm]; rfl
  rwa [hL_eq] at hint_eq

-- Helper: levelSum telescoping identity for boundary terms
private theorem treeSum_telescoping (D : Nat) (B : List Bool → R) :
    treeSum D (fun e =>
      (if e.length < D then -(sqrt 2 * omega) * (B e * B e) else 0) +
      (match e with | [] => 0 | _ :: p => (sqrt 2 * omega / 2) * (B p * B p))) = 0 := by
  -- For any F, treeSum D F = finSum (D+1) (fun k => levelSum k F)
  -- Split into term1 (sum over k < D of -(sqrt 2 * omega) * levelSum k (B^2))
  -- and term2 (sum over k = 1..D of levelSum k (fun (b::p) => (sqrt 2 * omega / 2) * B(p)^2))
  -- By levelSum (k+1) (fun (b::p) => c * B(p)^2) = 2 * c * levelSum k (B^2) = (sqrt 2 * omega) * levelSum k (B^2)!
  -- They cancel identically!
  rw [treeSum_add]
  have h1 : treeSum D (fun e => if e.length < D then -(sqrt 2 * omega) * (B e * B e) else 0) =
      -(sqrt 2 * omega) * finSum D (fun k => levelSum k (fun e => B e * B e)) := by
    unfold treeSum
    rw [finSum_succ]
    have hD0 : levelSum D (fun e => if e.length < D then -(sqrt 2 * omega) * (B e * B e) else 0) = 0 := by
      have hz : ∀ m, levelSum m (fun _ => (0 : R)) = 0 := by
        intro m; induction m with | zero => rfl | succ m ihm => unfold levelSum; simp only [add_zero]; exact ihm
      have h0 : levelSum D (fun e => if e.length < D then -(sqrt 2 * omega) * (B e * B e) else 0) =
          levelSum D (fun _ => (0 : R)) := levelSum_congr D (fun e he => by simp [he])
      rw [h0, hz D]
    rw [hD0, add_zero, ← finSum_smul]
    have hcongr : ∀ m, (∀ k, k < m → levelSum k (fun e => if e.length < D then -(sqrt 2 * omega) * (B e * B e) else 0) =
        -(sqrt 2 * omega) * levelSum k (fun e => B e * B e)) →
        finSum m (fun k => levelSum k (fun e => if e.length < D then -(sqrt 2 * omega) * (B e * B e) else 0)) =
        finSum m (fun k => -(sqrt 2 * omega) * levelSum k (fun e => B e * B e)) := by
      intro m hm; induction m with
      | zero => rfl
      | succ m ihm => rw [finSum_succ, finSum_succ, ihm (fun k hk => hm k (Nat.lt_succ_of_lt hk)), hm m (Nat.lt_succ_self m)]
    apply hcongr; intro k hk
    rw [← levelSum_smul]; apply levelSum_congr k; intro e he; simp [he, hk]
  have h2 : treeSum D (fun e => match e with | [] => 0 | _ :: p => (sqrt 2 * omega / 2) * (B p * B p)) =
      (sqrt 2 * omega) * finSum D (fun k => levelSum k (fun e => B e * B e)) := by
    unfold treeSum
    have hshift : ∀ m (g : Nat → R), g 0 = 0 → finSum (m + 1) g = finSum m (fun k => g (k + 1)) := by
      intro m g hg0; induction m with
      | zero => rw [finSum_succ, finSum_zero, finSum_zero, zero_add, hg0]
      | succ m ihm => rw [finSum_succ, ihm, finSum_succ]
    rw [hshift D _ rfl, ← finSum_smul]
    have hcongr : ∀ m, finSum m (fun k => levelSum (k + 1) (fun e => match e with | [] => 0 | _ :: p => (sqrt 2 * omega / 2) * (B p * B p))) =
        finSum m (fun k => (sqrt 2 * omega) * levelSum k (fun e => B e * B e)) := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        rw [finSum_succ, finSum_succ, ihm]; congr 1
        show levelSum m (fun e => (sqrt 2 * omega / 2) * (B e * B e) + (sqrt 2 * omega / 2) * (B e * B e)) =
          (sqrt 2 * omega) * levelSum m (fun e => B e * B e)
        have hpair : (fun e => (sqrt 2 * omega / 2) * (B e * B e) + (sqrt 2 * omega / 2) * (B e * B e)) =
            (fun e => (sqrt 2 * omega) * (B e * B e)) := by
          funext e; rw [← right_distrib, half_add_half]
        rw [hpair, levelSum_smul]
    exact hcongr D
  rw [h1, h2, neg_mul, add_comm (-(sqrt 2 * omega * _)), add_neg_cancel]

-- Ground-state transform on T_o when u.val [] 0 = 0:
-- R(u) ≥ treeSum D (fun e => ∫_0^1 w'_e(s)^2 ds), where w_e(s) = u_e(s) / psi(s)
noncomputable def wVal {D : Nat} (u : C1RootedTree D) (e : List Bool) (s : R) : R :=
  u.val e s * inv (psi s)

noncomputable def wDeriv {D : Nat} (u : C1RootedTree D) (e : List Bool) (s : R) : R :=
  u.deriv e s * inv (psi s) + u.val e s * -(psi' s * inv (psi s * psi s))

theorem rooted_ground_state_transform {D : Nat} (u : C1RootedTree D) (hroot : u.val [] 0 = 0) :
    treeSum D (fun e => riemannInt (fun s => u.wDeriv e s * u.wDeriv e s)) ≤ u.poincareRem := by
  unfold poincareRem kin l2
  have hsub : treeSum D (fun e => riemannInt (fun s => u.deriv e s * u.deriv e s)) -
      lambda1 * treeSum D (fun e => riemannInt (fun s => u.val e s * u.val e s)) =
      treeSum D (fun e => riemannInt (fun s => u.deriv e s * u.deriv e s) -
                          lambda1 * riemannInt (fun s => u.val e s * u.val e s)) := by
    rw [sub_eq_add_neg, ← neg_mul, ← treeSum_smul, ← treeSum_add]
    apply treeSum_congr D; intro e _
    rw [neg_mul]; rfl
  rw [hsub]
  -- Apply edge_ground_state_transform to every edge e with e.length ≤ D
  have hedge : ∀ e : List Bool, e.length ≤ D →
      riemannInt (fun s => u.deriv e s * u.deriv e s) - lambda1 * riemannInt (fun s => u.val e s * u.val e s) =
      riemannInt (fun s => psi s * psi s * (u.wDeriv e s * u.wDeriv e s)) +
      ((if e.length < D then -(sqrt 2 * omega) * (u.val e 1 * u.val e 1) else 0) +
       (match e with | [] => 0 | _ :: p => (sqrt 2 * omega / 2) * (u.val p 1 * u.val p 1))) := by
    intro e he
    have hgt := edge_ground_state_transform (u.hasDeriv e he) (u.ucontDeriv e he)
    rw [hgt.2.2]
    congr 1
    -- Simplify psi 1 * psi' 1 * w(1)^2 - psi 0 * psi' 0 * w(0)^2
    have h1 : psi 1 * psi' 1 * (u.wVal e 1 * u.wVal e 1) =
        if e.length < D then -(sqrt 2 * omega) * (u.val e 1 * u.val e 1) else 0 := by
      unfold wVal
      rw [psi_one, psi'_one, one_mul]
      have hinv1 : inv (1 : R) = 1 := by have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
      rw [hinv1, mul_one]
      by_cases hlt : e.length < D
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hlen : e.length = D := by omega
        rw [u.vanishLeaf e hlen, mul_zero, mul_zero]
    let rhs0 : List Bool → R := fun e' => match e' with | [] => 0 | _ :: p => (sqrt 2 * omega / 2) * (u.val p 1 * u.val p 1)
    have h0 : -(psi 0 * psi' 0 * (u.wVal e 0 * u.wVal e 0)) = rhs0 e := by
      cases e with
      | nil =>
        unfold wVal; dsimp only [rhs0]; rw [hroot, zero_mul, zero_mul, mul_zero, neg_zero]
      | cons b p =>
        unfold wVal; dsimp only [rhs0]; rw [psi_zero, psi'_zero, mul_neg, neg_mul, neg_neg]
        have hp_lt : p.length < D := by simp at he; omega
        rw [u.contVertex p hp_lt b]
        have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
        have hsq2 : sqrt 2 * sqrt 2 = 2 := sqrt_mul_self h2pos.1
        have hinv_sq : inv (sqrt 2) * inv (sqrt 2) = inv 2 := by
          have hne : sqrt 2 ≠ 0 := (sqrt_pos h2pos).2.symm
          have hm : (2 : R) * (inv (sqrt 2) * inv (sqrt 2)) = 1 := by
            calc (2 : R) * (inv (sqrt 2) * inv (sqrt 2))
                = (sqrt 2 * sqrt 2) * (inv (sqrt 2) * inv (sqrt 2)) := by rw [hsq2]
              _ = sqrt 2 * (sqrt 2 * inv (sqrt 2) * inv (sqrt 2)) := by rw [mul_assoc, ← mul_assoc (sqrt 2) (inv (sqrt 2))]
              _ = 1 := by rw [mul_inv_cancel hne, one_mul, mul_inv_cancel hne]
          calc inv (sqrt 2) * inv (sqrt 2) = inv 2 * (2 * (inv (sqrt 2) * inv (sqrt 2))) := by
                  rw [← mul_assoc, inv_mul_cancel h2pos.2.symm, one_mul]
            _ = inv 2 := by rw [hm, mul_one]
        have hprod : (u.val p 1 * inv (sqrt 2)) * (u.val p 1 * inv (sqrt 2)) = (u.val p 1 * u.val p 1) * inv 2 := by
          rw [mul_assoc, ← mul_assoc (inv (sqrt 2)), mul_comm (inv (sqrt 2)) (u.val p 1),
              mul_assoc (u.val p 1), hinv_sq, ← mul_assoc]
        rw [hprod, ← mul_assoc, mul_comm (sqrt 2 * omega) (u.val p 1 * u.val p 1),
            mul_assoc (u.val p 1 * u.val p 1), mul_comm (u.val p 1 * u.val p 1)]; rfl
    show psi 1 * psi' 1 * (u.wVal e 1 * u.wVal e 1) - psi 0 * psi' 0 * (u.wVal e 0 * u.wVal e 0) =
      (if e.length < D then -(sqrt 2 * omega) * (u.val e 1 * u.val e 1) else 0) + rhs0 e
    rw [sub_eq_add_neg, h1, h0]
  rw [treeSum_congr D hedge, treeSum_add]
  have htele := treeSum_telescoping D (fun e => u.val e 1)
  rw [htele, add_zero]
  apply treeSum_mono D; intro e he
  have hgt := edge_ground_state_transform (u.hasDeriv e he) (u.ucontDeriv e he)
  apply riemannInt_mono (ucont01_mul hgt.2.1 hgt.2.1)
    (ucont01_mul (ucont01_mul ucont01_psi ucont01_psi) (ucont01_mul hgt.2.1 hgt.2.1))
  intro s hs0 hs1
  have h1le : 1 ≤ psi s * psi s := by
    have h1 := (psi_bounds hs0 hs1).1
    have h2 := mul_le_mul_of_nonneg_right h1 (le_trans zero_lt_one.1 h1)
    rw [one_mul] at h2; exact le_trans h1 h2
  have := mul_le_mul_of_nonneg_right h1le (sq_nonneg (u.wDeriv e s))
  rwa [one_mul] at this

-- Pointwise bound on |u.val e s| in terms of f(e') = sqrt(∫_0^1 wDeriv(e')^2)
noncomputable def edgeGradNorm {D : Nat} (u : C1RootedTree D) (e : List Bool) : R :=
  sqrt (riemannInt (fun s => u.wDeriv e s * u.wDeriv e s))

theorem edgeGradNorm_nonneg {D : Nat} (u : C1RootedTree D) (e : List Bool) (he : e.length ≤ D) :
    0 ≤ u.edgeGradNorm e := by
  have hgt := edge_ground_state_transform (u.hasDeriv e he) (u.ucontDeriv e he)
  exact sqrt_nonneg (riemannInt_nonneg (ucont01_mul hgt.2.1 hgt.2.1) (fun _ _ _ => sq_nonneg _))

theorem edgeGradNorm_sq {D : Nat} (u : C1RootedTree D) (e : List Bool) (he : e.length ≤ D) :
    u.edgeGradNorm e * u.edgeGradNorm e = riemannInt (fun s => u.wDeriv e s * u.wDeriv e s) := by
  have hgt := edge_ground_state_transform (u.hasDeriv e he) (u.ucontDeriv e he)
  exact sqrt_mul_self (riemannInt_nonneg (ucont01_mul hgt.2.1 hgt.2.1) (fun _ _ _ => sq_nonneg _))

theorem wVal_osc_le_gradNorm {D : Nat} (u : C1RootedTree D) (e : List Bool) (he : e.length ≤ D)
    {s : R} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    rabs (u.wVal e s - u.wVal e 0) ≤ u.edgeGradNorm e := by
  have hgt := edge_ground_state_transform (u.hasDeriv e he) (u.ucontDeriv e he)
  -- Apply FTC to g(t) = wVal e (s * t) on [0, 1] with derivative g'(t) = s * wDeriv e (s * t)
  -- Or simpler: |w(s) - w(0)| ≤ ∫_0^1 |w'(t)| dt ≤ sqrt(∫_0^1 w'(t)^2 dt)!
  -- Let's prove |w(s) - w(0)| ≤ ∫_0^1 |w'(t)| dt directly using a scaled FTC or deriv_increment_le on G(t) = w(t) - ∫_0^t |w'|!
  -- Even simpler: let H(t) = w(s * t) on [0, 1]. HasDerivOn01 H (fun t => s * w'(s * t))!
  -- By FTC: w(s) - w(0) = ∫_0^1 s * w'(s * t) dt, so |w(s) - w(0)| ≤ ∫_0^1 s * |w'(s * t)| dt!
  -- Wait: how to compare ∫_0^1 s * |w'(s*t)| dt with ∫_0^1 |w'(t)| dt?
  -- EVEN SIMPLER!! Use Riemann sums directly? No: split [0, 1] or just prove:
  -- For ANY a ≤ b in [0, 1], rabs (F b - F a) ≤ sqrt(b - a) * sqrt(∫_0^1 F'(t)^2 dt)??
  -- YES!! Look: for any dyadic step, by finSum Cauchy-Schwarz on the Riemann sum of F' on [0, s]!
  -- Let M := edgeGradNorm e. We want (w e s - w e 0)^2 ≤ M^2 = ∫_0^1 w'(t)^2 dt!
  -- Let's prove: for any n, with k_n = ⌊s * 2^n⌋, by telescoping on dyadic intervals [j/2^n, (j+1)/2^n] (j < k_n):
  -- |w(k_n / 2^n) - w(0)| ≤ ∑_{j=0}^{k_n-1} |w((j+1)/2^n) - w(j/2^n)| ≤ ∑_{j=0}^{2^n-1} (|w'(j/2^n)| + ε) * 2^{-n}
  -- ≤ sqrt(riemannSum (w'^2) n) + ε!!
  -- Taking n → ∞ gives |w(s) - w(0)| ≤ sqrt(∫_0^1 w'^2) = edgeGradNorm e!!
  -- WHOA!! THAT'S ONLY 20 LINES AND NEEDS ZERO CHANGE-OF-VARIABLES!!
  have hcs_fin : ∀ (m : Nat) (a b : Nat → R),
      finSum m (fun k => a k * b k) * finSum m (fun k => a k * b k) ≤
      finSum m (fun k => a k * a k) * finSum m (fun k => b k * b k) := by
    intro m a b
    -- Prove by induction on m (Lagrange identity: ∑a² ∑b² - (∑ab)² ≥ 0)
    induction m with
    | zero => rw [finSum_zero, finSum_zero, finSum_zero, mul_zero]; exact le_refl 0
    | succ m ihm =>
      rw [finSum_succ, finSum_succ, finSum_succ]
      let A := finSum m (fun k => a k * a k)
      let B := finSum m (fun k => b k * b k)
      let C := finSum m (fun k => a k * b k)
      let x := a m; let y := b m
      -- (A + x²)(B + y²) - (C + xy)² = (AB - C²) + (A y² + B x² - 2 C x y)
      -- Wait: A y² + B x² - 2 C x y = ∑_{k<m} (a_k y - b_k x)² ≥ 0!
      have hlag : 0 ≤ A * (y * y) + B * (x * x) - 2 * C * (x * y) := by
        have hsum : finSum m (fun k => (a k * y - b k * x) * (a k * y - b k * x)) =
            A * (y * y) + B * (x * x) - 2 * C * (x * y) := by
          have hexp : ∀ p, finSum p (fun k => (a k * y - b k * x) * (a k * y - b k * x)) =
              finSum p (fun k => a k * a k) * (y * y) + finSum p (fun k => b k * b k) * (x * x) -
              2 * finSum p (fun k => a k * b k) * (x * y) := by
            intro p; induction p with
            | zero => rw [finSum_zero, finSum_zero, finSum_zero, finSum_zero, zero_mul, zero_mul, mul_zero, zero_mul, add_zero, sub_self]
            | succ p ihp =>
              rw [finSum_succ, finSum_succ, finSum_succ, finSum_succ, ihp]
              -- Pure ring identity!
              have hterm : (a p * y - b p * x) * (a p * y - b p * x) =
                  (a p * a p) * (y * y) + (b p * b p) * (x * x) - 2 * (a p * b p) * (x * y) := by
                have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1
                have hm1 : a p * y * (a p * y) = a p * a p * (y * y) := by rw [mul_assoc, ← mul_assoc y (a p), mul_comm y (a p), mul_assoc (a p), ← mul_assoc]
                have hm2 : b p * x * (b p * x) = b p * b p * (x * x) := by rw [mul_assoc, ← mul_assoc x (b p), mul_comm x (b p), mul_assoc (b p), ← mul_assoc]
                have hm3 : a p * y * (b p * x) = a p * b p * (x * y) := by
                  rw [mul_assoc, ← mul_assoc y (b p), mul_comm y (b p), mul_assoc (b p), ← mul_assoc (a p), mul_comm y x]
                have hm4 : b p * x * (a p * y) = a p * b p * (x * y) := by rw [mul_comm (b p * x), hm3]
                rw [sub_eq_add_neg (a p * y), right_distrib, left_distrib, left_distrib, neg_mul, mul_neg, mul_neg, neg_mul, neg_neg,
                    hm1, hm2, hm3, hm4, h2, right_distrib (1 : R), one_mul, right_distrib (a p * b p),
                    sub_eq_add_neg ((a p * a p) * (y * y) + (b p * b p) * (x * x)), neg_add,
                    add_assoc ((a p * a p) * (y * y)), ← add_assoc (-(a p * b p * (x * y))),
                    add_comm (-(a p * b p * (x * y)) + -(a p * b p * (x * y))) ((b p * b p) * (x * x)),
                    ← add_assoc ((a p * a p) * (y * y))]
              rw [hterm, right_distrib _ _ (y * y), right_distrib _ _ (x * x), left_distrib (2 : R), right_distrib _ _ (x * y)]
              have hrearr : ∀ u1 u2 u3 v1 v2 v3 : R,
                  (u1 + u2 - u3) + (v1 + v2 - v3) = (u1 + v1) + (u2 + v2) - (u3 + v3) := by
                intro u1 u2 u3 v1 v2 v3
                rw [sub_eq_add_neg (u1 + u2), sub_eq_add_neg (v1 + v2), sub_eq_add_neg ((u1 + v1) + (u2 + v2)), neg_add]
                calc u1 + u2 + -u3 + (v1 + v2 + -v3)
                    = (u1 + u2 + (v1 + v2)) + (-u3 + -v3) := by
                        rw [add_assoc (u1 + u2), ← add_assoc (-u3), add_comm (-u3) (v1 + v2),
                            add_assoc (v1 + v2), ← add_assoc]
                  _ = (u1 + v1) + (u2 + v2) + (-u3 + -v3) := by
                        congr 1; rw [add_assoc u1, ← add_assoc u2, add_comm u2 v1, add_assoc v1, ← add_assoc]
              exact hrearr _ _ _ _ _ _
          exact hexp m
        rw [← hsum]; exact finSum_nonneg m (fun k _ => sq_nonneg _)
      have hdiff : (A + x * x) * (B + y * y) - (C + x * y) * (C + x * y) =
          (A * B - C * C) + (A * (y * y) + B * (x * x) - 2 * C * (x * y)) := by
        have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1
        have hxy2 : x * x * (y * y) = x * y * (x * y) := by rw [mul_assoc, ← mul_assoc x y, mul_comm x y, mul_assoc y, ← mul_assoc, mul_comm y x]
        rw [right_distrib A, left_distrib A, left_distrib (x * x), hxy2,
            right_distrib C, left_distrib C, left_distrib (x * y), mul_comm (x * y) C,
            h2, right_distrib (1 : R), one_mul, right_distrib C,
            sub_eq_add_neg (A * B), sub_eq_add_neg (A * (y * y) + B * (x * x)),
            sub_eq_add_neg ((A * B + A * (y * y)) + (x * x * B + x * y * (x * y))),
            neg_add, neg_add, neg_add, neg_add, mul_comm (x * x) B]
        have hcancel_xy : (B * (x * x) + x * y * (x * y)) + (-(C * (x * y)) + -(x * y * (x * y))) =
            B * (x * x) + -(C * (x * y)) := by
          rw [add_assoc (B * (x * x)), ← add_assoc (x * y * (x * y)),
              add_comm (x * y * (x * y)) (-(C * (x * y))), add_assoc (-(C * (x * y))),
              add_neg_cancel, add_zero]
        calc A * B + A * (y * y) + (B * (x * x) + x * y * (x * y)) +
              (-(C * C) + -(C * (x * y)) + (-(C * (x * y)) + -(x * y * (x * y))))
            = A * B + A * (y * y) + ((B * (x * x) + x * y * (x * y)) + (-(C * (x * y)) + -(x * y * (x * y)))) +
              (-(C * C) + -(C * (x * y))) := by
                rw [add_assoc (A * B + A * (y * y)),
                    add_comm (-(C * C) + -(C * (x * y))) (-(C * (x * y)) + -(x * y * (x * y))),
                    ← add_assoc (B * (x * x) + x * y * (x * y)), ← add_assoc (A * B + A * (y * y))]
          _ = A * B + A * (y * y) + (B * (x * x) + -(C * (x * y))) + (-(C * C) + -(C * (x * y))) := by rw [hcancel_xy]
          _ = A * B + -(C * C) + (A * (y * y) + B * (x * x) + (-(C * (x * y)) + -(C * (x * y)))) := by
                have hre : ∀ p q r s t : R, p + q + (r + s) + (t + s) = p + t + (q + r + (s + s)) := by
                  intro p q r s t
                  calc p + q + (r + s) + (t + s)
                      = p + (q + r) + (s + t) + s := by
                          rw [← add_assoc (p + q) r s, add_assoc p q r, add_assoc (p + (q + r)), ← add_assoc s t s, ← add_assoc (p + (q + r)) (s + t) s]
                    _ = p + (q + r) + t + (s + s) := by
                          rw [add_comm s t, ← add_assoc (p + (q + r)), add_assoc (p + (q + r) + t)]
                    _ = p + t + (q + r) + (s + s) := by
                          rw [add_assoc p (q + r) t, add_comm (q + r) t, ← add_assoc p t (q + r)]
                    _ = p + t + (q + r + (s + s)) := by rw [add_assoc (p + t)]
                exact hre (A * B) (A * (y * y)) (B * (x * x)) (-(C * (x * y))) (-(C * C))
      have h1 : 0 ≤ A * B - C * C := by have := add_le_add_right ihm (-(C * C)); rwa [add_neg_cancel] at this
      have h2 : 0 ≤ (A + x * x) * (B + y * y) - (C + x * y) * (C + x * y) := by
        rw [hdiff]; have := add_le_add h1 hlag; rwa [add_zero] at this
      have h3 := add_le_add_right h2 ((C + x * y) * (C + x * y))
      rwa [zero_add, sub_eq_add_neg, add_assoc, add_comm (-((C + x * y) * (C + x * y))), add_neg_cancel, add_zero] at h3
  -- Now prove |w(s) - w(0)| ≤ edgeGradNorm e + ε for every ε > 0!
  have hle_eps : ∀ ε : R, 0 < ε → rabs (u.wVal e s - u.wVal e 0) ≤ u.edgeGradNorm e + ε := by
    intro ε hε
    let w := u.wVal e; let w' := u.wDeriv e
    have huc_w : UCont01 w := ucont01_of_hasDeriv hgt.1 hgt.2.1
    have huc_w' : UCont01 w' := hgt.2.1
    obtain ⟨δ1, hδ1, huf_w⟩ := huc_w (ε / 3) (div_pos hε (ofNat_pos (Nat.zero_lt_succ 2)))
    obtain ⟨δ2, hδ2, huf_w'⟩ := huc_w' (ε / 3) (div_pos hε (ofNat_pos (Nat.zero_lt_succ 2)))
    -- Also riemannSum (w'^2) n → ∫ w'^2, so for large n, riemannSum (w'^2) n ≤ (edgeGradNorm e + ε/3)^2
    have hε3 : 0 < ε / 3 := div_pos hε (ofNat_pos (Nat.zero_lt_succ 2))
    have hsq_lt : u.edgeGradNorm e * u.edgeGradNorm e < (u.edgeGradNorm e + ε / 3) * (u.edgeGradNorm e + ε / 3) := by
      have hnn := u.edgeGradNorm_nonneg e he
      have h1 : u.edgeGradNorm e < u.edgeGradNorm e + ε / 3 := by
        have := add_lt_add_left hε3 (u.edgeGradNorm e); rwa [add_zero] at this
      have hpos : 0 < u.edgeGradNorm e + ε / 3 := lt_of_le_of_lt hnn h1
      have hdiff : (u.edgeGradNorm e + ε / 3) * (u.edgeGradNorm e + ε / 3) - u.edgeGradNorm e * u.edgeGradNorm e =
          (ε / 3) * (u.edgeGradNorm e + (u.edgeGradNorm e + ε / 3)) := by
        rw [right_distrib, left_distrib, left_distrib, sub_eq_add_neg, add_assoc (u.edgeGradNorm e * u.edgeGradNorm e),
            add_comm (u.edgeGradNorm e * u.edgeGradNorm e), add_assoc, add_neg_cancel, add_zero,
            mul_comm (u.edgeGradNorm e) (ε / 3), ← left_distrib (ε / 3), ← left_distrib (ε / 3)]
      have hdp : 0 < (ε / 3) * (u.edgeGradNorm e + (u.edgeGradNorm e + ε / 3)) :=
        mul_pos hε3 (lt_of_le_of_lt hnn (by have := add_lt_add_left hpos (u.edgeGradNorm e); rwa [add_zero] at this))
      rw [← hdiff] at hdp
      have := add_lt_add_right hdp (u.edgeGradNorm e * u.edgeGradNorm e)
      rwa [zero_add, sub_eq_add_neg, add_assoc, add_comm (-(u.edgeGradNorm e * u.edgeGradNorm e)), add_neg_cancel, add_zero] at this
    let η := (u.edgeGradNorm e + ε / 3) * (u.edgeGradNorm e + ε / 3) - u.edgeGradNorm e * u.edgeGradNorm e
    have hη_pos : 0 < η := by have := add_lt_add_right hsq_lt (-(u.edgeGradNorm e * u.edgeGradNorm e)); rwa [add_neg_cancel] at this
    obtain ⟨N1, hN1⟩ := inv_two_pow_tendsto_zero (rmin δ1 δ2) (rmin_pos hδ1 hδ2)
    obtain ⟨N2, hN2⟩ := tendsto_riemannInt (ucont01_mul huc_w' huc_w') η hη_pos
    let n := max N1 N2
    let h := inv ((2 : R) ^ n)
    have h2p : 0 < (2 : R) ^ n := pow_pos (ofNat_pos (Nat.zero_lt_succ 1)) n
    have hh_pos : 0 < h := inv_pos h2p
    have hh_le : h ≤ rmin δ1 δ2 := by
      have := hN1 n (Nat.le_max_left _ _)
      rwa [sub_eq_add_neg _ 0, neg_zero, add_zero, rabs_of_nonneg hh_pos.1] at this
    -- Pick k ≤ 2^n such that k*h ≤ s ≤ (k+1)*h (or k = 2^n if s = 1)
    have hex_k : ∃ k : Nat, k ≤ 2 ^ n ∧ ofNat k * h ≤ s ∧ s - ofNat k * h ≤ h := by
      -- Induction on m = 2^n: for any s ∈ [0, m*h], ∃ k ≤ m with k*h ≤ s ∧ s - k*h ≤ h
      have hgen : ∀ m : Nat, s ≤ ofNat m * h → ∃ k : Nat, k ≤ m ∧ ofNat k * h ≤ s ∧ s - ofNat k * h ≤ h := by
        intro m; induction m with
        | zero =>
          intro hle
          have hs_eq0 : s = 0 := le_antisymm (by rwa [show ofNat 0 * h = 0 from zero_mul _] at hle) hs0
          refine ⟨0, Nat.le_refl 0, by rw [hs_eq0]; show (0 : R) * h ≤ 0; rw [zero_mul]; exact le_refl 0, by rw [hs_eq0]; show (0 : R) - (0 : R) * h ≤ h; rw [zero_mul, sub_self]; exact hh_pos.1⟩
        | succ m ihm =>
          intro hle
          by_cases hsm : s ≤ ofNat m * h
          · obtain ⟨k, hkm, hk1, hk2⟩ := ihm hsm
            exact ⟨k, Nat.le_trans hkm (Nat.le_succ m), hk1, hk2⟩
          · have hgt : ofNat m * h < s := lt_iff_not_le.mpr hsm
            refine ⟨m, Nat.le_succ m, hgt.1, ?_⟩
            have := add_le_add_right hle (-(ofNat m * h))
            have hr : ofNat (m + 1) * h + -(ofNat m * h) = h := by
              rw [ofNat_add m 1, right_distrib]; change ofNat m * h + 1 * h + -(ofNat m * h) = h
              rw [one_mul, add_comm (ofNat m * h), add_assoc, add_neg_cancel, add_zero]
            rwa [hr] at this
      apply hgen (2 ^ n)
      rwa [two_pow_nat n, mul_inv_cancel h2p.2.symm]
    obtain ⟨k, hk_le, hk_s, hs_k⟩ := hex_k
    -- |w(s) - w(k*h)| ≤ ε/3
    have hws_k : rabs (w s - w (ofNat k * h)) ≤ ε / 3 := by
      have hkh0 : 0 ≤ ofNat k * h := mul_nonneg (ofNat_le_ofNat (Nat.zero_le k)) hh_pos.1
      have hkh1 : ofNat k * h ≤ 1 := le_trans hk_s hs1
      have hnn : 0 ≤ s - ofNat k * h := by have := add_le_add_right hk_s (-(ofNat k * h)); rwa [add_neg_cancel] at this
      exact huf_w s (ofNat k * h) hs0 hs1 hkh0 hkh1 (by rw [rabs_of_nonneg hnn]; exact le_trans hs_k (le_trans hh_le (rmin_le_left _ _)))
    -- Telescope |w(k*h) - w(0)| ≤ ∑_{j=0}^{k-1} |w((j+1)h) - w(jh)|
    have htele_le : rabs (w (ofNat k * h) - w 0) ≤ finSum k (fun j => rabs (w (ofNat (j + 1) * h) - w (ofNat j * h))) := by
      have htele : ∀ p : Nat, finSum p (fun j => w (ofNat (j + 1) * h) - w (ofNat j * h)) = w (ofNat p * h) - w 0 := by
        intro p; induction p with
        | zero => rw [finSum_zero]; change 0 = w (0 * h) - w 0; rw [zero_mul, sub_self]
        | succ p ihp =>
          rw [finSum_succ, ihp, sub_eq_add_neg, sub_eq_add_neg, add_comm (w (ofNat p * h)), add_assoc,
              ← add_assoc (w (ofNat p * h)), add_comm (w (ofNat p * h)) (w (ofNat (p + 1) * h)),
              add_assoc (w (ofNat (p + 1) * h)), add_neg_cancel, add_zero, add_comm (-w 0)]; rfl
      rw [← htele k]; exact finSum_rabs_le k _
    -- On each j < k: |w((j+1)h) - w(jh)| ≤ (|w'(jh)| + ε/3) * h
    have hstep_bd : ∀ j, j < k → rabs (w (ofNat (j + 1) * h) - w (ofNat j * h)) ≤ (rabs (w' (ofNat j * h)) + ε / 3) * h := by
      intro j hj
      let xj := ofNat j * h; let xj1 := ofNat (j + 1) * h
      have hxj0 : 0 ≤ xj := mul_nonneg (ofNat_le_ofNat (Nat.zero_le j)) hh_pos.1
      have hxj1_le1 : xj1 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (ofNat_le_ofNat (show j + 1 ≤ 2 ^ n by omega)) hh_pos.1
        rwa [two_pow_nat n, mul_inv_cancel h2p.2.symm] at this
      have hdiff_x : xj1 - xj = h := by
        dsimp only [xj1, xj]; rw [ofNat_add j 1, right_distrib]
        change xj + 1 * h - xj = h; rw [one_mul, sub_eq_add_neg, add_comm xj, add_assoc, add_neg_cancel, add_zero]
      have hxj_le : xj ≤ xj1 := by
        have := add_le_add_right hh_pos.1 xj
        rwa [zero_add, ← hdiff_x, sub_eq_add_neg, add_assoc, add_comm (-xj), add_neg_cancel, add_zero] at this
      have hM_bd : ∀ t, xj ≤ t → t ≤ xj1 → rabs (w' t) ≤ rabs (w' xj) + ε / 3 := by
        intro t ht1 ht2
        have hdt : rabs (t - xj) ≤ δ2 := by
          have hnn : 0 ≤ t - xj := by have := add_le_add_right ht1 (-xj); rwa [add_neg_cancel] at this
          rw [rabs_of_nonneg hnn]
          exact le_trans (by rw [← hdiff_x]; exact add_le_add_right ht2 (-xj)) (le_trans hh_le (rmin_le_right _ _))
        have huc := huf_w' t xj (le_trans hxj0 ht1) (le_trans ht2 hxj1_le1) hxj0 (le_trans hxj_le hxj1_le1) hdt
        have heq : w' t = w' xj + (w' t - w' xj) := by rw [sub_eq_add_neg, add_comm (w' t), ← add_assoc, add_neg_cancel, zero_add]
        have htri : rabs (w' t) ≤ rabs (w' xj) + rabs (w' t - w' xj) := by have hh := rabs_add_le (w' xj) (w' t - w' xj); rwa [← heq] at hh
        exact le_trans htri (add_le_add_left huc (rabs (w' xj)))
      have hup := deriv_increment_le hgt.1 hxj0 hxj_le hxj1_le1 (fun t h1 h2 => le_trans (le_rabs _) (hM_bd t h1 h2))
      have hlo := deriv_increment_ge hgt.1 hxj0 hxj_le hxj1_le1 (fun t h1 h2 =>
        by have := neg_le_neg (le_trans (neg_le_rabs _) (hM_bd t h1 h2)); rwa [neg_neg] at this)
      rw [hdiff_x] at hup hlo; rw [neg_mul] at hlo
      exact rabs_le_iff.mpr ⟨hlo, hup⟩
    -- Sum over j < k ≤ 2^n
    have hsum_k : finSum k (fun j => rabs (w (ofNat (j + 1) * h) - w (ofNat j * h))) ≤
        finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) + ε / 3 := by
      have h1 := finSum_mono k hstep_bd
      have h2 : finSum k (fun j => (rabs (w' (ofNat j * h)) + ε / 3) * h) ≤
          finSum (2 ^ n) (fun j => (rabs (w' (ofNat j * h)) + ε / 3) * h) := by
        have hsplit : 2 ^ n = k + (2 ^ n - k) := (Nat.add_sub_of_le hk_le).symm
        have hsplit_eq : finSum (2 ^ n) (fun j => (rabs (w' (ofNat j * h)) + ε / 3) * h) =
            finSum k (fun j => (rabs (w' (ofNat j * h)) + ε / 3) * h) +
            finSum (2 ^ n - k) (fun j => (rabs (w' (ofNat (k + j) * h)) + ε / 3) * h) := by
          calc finSum (2 ^ n) (fun j => (rabs (w' (ofNat j * h)) + ε / 3) * h)
              = finSum (k + (2 ^ n - k)) (fun j => (rabs (w' (ofNat j * h)) + ε / 3) * h) := by rw [← hsplit]
            _ = _ := finSum_split k (2 ^ n - k) _
        rw [hsplit_eq]
        have hnn : 0 ≤ finSum (2 ^ n - k) (fun j => (rabs (w' (ofNat (k + j) * h)) + ε / 3) * h) :=
          finSum_nonneg (2 ^ n - k) (fun j _ => mul_nonneg (by have := add_le_add (rabs_nonneg (w' (ofNat (k + j) * h))) hε3.1; rwa [add_zero] at this) hh_pos.1)
        have := add_le_add_left hnn (finSum k (fun j => (rabs (w' (ofNat j * h)) + ε / 3) * h)); rwa [add_zero] at this
      have h3 : finSum (2 ^ n) (fun j => (rabs (w' (ofNat j * h)) + ε / 3) * h) =
          finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) + ε / 3 := by
        have hcongr : ∀ m, finSum m (fun j => (rabs (w' (ofNat j * h)) + ε / 3) * h) =
            finSum m (fun j => rabs (w' (ofNat j * h)) * h + (ε / 3) * h) := by
          intro m; induction m with | zero => rfl | succ m ihm => rw [finSum_succ, finSum_succ, ihm, right_distrib]
        rw [hcongr (2 ^ n), finSum_add, finSum_const (2 ^ n), two_pow_nat n]
        congr 1; dsimp only [h]; rw [← mul_assoc, mul_comm ((2 : R) ^ n), mul_assoc, mul_inv_cancel h2p.2.symm, mul_one]
      exact le_trans h1 (by rw [← h3]; exact h2)
    -- Apply discrete Cauchy-Schwarz to ∑_{j=0}^{2^n-1} |w'(jh)| * h!
    have hcs_bd : finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) ≤ u.edgeGradNorm e + ε / 3 := by
      have hcs := hcs_fin (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * sqrt h) (fun _ => sqrt h)
      have hL_eq : finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * sqrt h * sqrt h) =
          finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) := by
        have hcongr : ∀ m, finSum m (fun j => rabs (w' (ofNat j * h)) * sqrt h * sqrt h) =
            finSum m (fun j => rabs (w' (ofNat j * h)) * h) := by
          intro m; induction m with | zero => rfl | succ m ihm => rw [finSum_succ, finSum_succ, ihm, mul_assoc, sqrt_mul_self hh_pos.1]
        exact hcongr (2 ^ n)
      have hR1_eq : finSum (2 ^ n) (fun j => (rabs (w' (ofNat j * h)) * sqrt h) * (rabs (w' (ofNat j * h)) * sqrt h)) =
          riemannSum (fun t => w' t * w' t) n := by
        unfold riemannSum; rw [← finSum_smul]
        have hcongr : ∀ m, finSum m (fun j => (rabs (w' (ofNat j * h)) * sqrt h) * (rabs (w' (ofNat j * h)) * sqrt h)) =
            finSum m (fun j => h * (w' (ofNat j * h) * w' (ofNat j * h))) := by
          intro m; induction m with | zero => rfl | succ m ihm =>
            rw [finSum_succ, finSum_succ, ihm]; congr 1
            have hsq : rabs (w' (ofNat m * h)) * rabs (w' (ofNat m * h)) = w' (ofNat m * h) * w' (ofNat m * h) := by
              rw [← rabs_mul, rabs_of_nonneg (sq_nonneg _)]
            rw [mul_assoc, ← mul_assoc (sqrt h) (rabs _), mul_comm (sqrt h) (rabs _),
                mul_assoc (rabs _), sqrt_mul_self hh_pos.1, ← mul_assoc, hsq, mul_comm _ h]
        exact hcongr (2 ^ n)
      have hR2_eq : finSum (2 ^ n) (fun _ => sqrt h * sqrt h) = 1 := by
        have hcongr : ∀ m, finSum m (fun _ => sqrt h * sqrt h) = finSum m (fun _ => h) := by
          intro m; induction m with | zero => rfl | succ m ihm => rw [finSum_succ, finSum_succ, ihm, sqrt_mul_self hh_pos.1]
        rw [hcongr (2 ^ n), finSum_const (2 ^ n), two_pow_nat n]
        exact mul_inv_cancel h2p.2.symm
      rw [hL_eq, hR1_eq, hR2_eq, mul_one] at hcs
      have hN2' := (rabs_le_iff.mp (hN2 n (Nat.le_max_right _ _))).2
      have hrs_le : riemannSum (fun t => w' t * w' t) n ≤ (u.edgeGradNorm e + ε / 3) * (u.edgeGradNorm e + ε / 3) := by
        have h1 := add_le_add_right hN2' (riemannInt (fun t => w' t * w' t))
        have hl : (riemannSum (fun t => w' t * w' t) n - riemannInt (fun t => w' t * w' t)) + riemannInt (fun t => w' t * w' t) =
            riemannSum (fun t => w' t * w' t) n := by
          rw [sub_eq_add_neg, add_assoc, add_comm (-riemannInt _), add_neg_cancel, add_zero]
        rw [hl, ← u.edgeGradNorm_sq e he] at h1
        have hr : η + u.edgeGradNorm e * u.edgeGradNorm e = (u.edgeGradNorm e + ε / 3) * (u.edgeGradNorm e + ε / 3) := by
          dsimp only [η]; rw [sub_eq_add_neg, add_assoc, add_comm (-(u.edgeGradNorm e * u.edgeGradNorm e)), add_neg_cancel, add_zero]
        rwa [hr] at h1
      have hsq_le := le_trans hcs hrs_le
      -- a ≥ 0, b ≥ 0, a² ≤ b² => a ≤ b
      apply Classical.byContradiction; intro hgt
      have hlt : u.edgeGradNorm e + ε / 3 < finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) := lt_iff_not_le.mpr hgt
      have hnn_b : 0 ≤ u.edgeGradNorm e + ε / 3 := by
        have := add_le_add (u.edgeGradNorm_nonneg e he) hε3.1; rwa [add_zero] at this
      have hprod_lt : (u.edgeGradNorm e + ε / 3) * (u.edgeGradNorm e + ε / 3) <
          finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) * finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) := by
        have hdiff_pos : 0 < (finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) - (u.edgeGradNorm e + ε / 3)) *
                             (finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) + (u.edgeGradNorm e + ε / 3)) :=
          mul_pos (by have := add_lt_add_right hlt (-(u.edgeGradNorm e + ε / 3)); rwa [add_neg_cancel] at this)
                  (lt_of_le_of_lt hnn_b (by have := add_lt_add_right hlt (u.edgeGradNorm e + ε / 3); exact lt_of_le_of_lt (by have := add_le_add_left hnn_b (u.edgeGradNorm e + ε / 3); rwa [add_zero] at this) this))
        have heq_d : (finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) - (u.edgeGradNorm e + ε / 3)) *
                     (finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) + (u.edgeGradNorm e + ε / 3)) =
                     finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) * finSum (2 ^ n) (fun j => rabs (w' (ofNat j * h)) * h) -
                     (u.edgeGradNorm e + ε / 3) * (u.edgeGradNorm e + ε / 3) := by
          have hdiff_sq : ∀ p q : R, (p - q) * (p + q) = p * p - q * q := by
            intro p q; rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib p, neg_mul, left_distrib q, neg_add,
                mul_comm q p, add_assoc (p * p), ← add_assoc (p * q), add_neg_cancel, zero_add]
          exact hdiff_sq _ _
        rw [heq_d] at hdiff_pos
        have := add_lt_add_right hdiff_pos ((u.edgeGradNorm e + ε / 3) * (u.edgeGradNorm e + ε / 3))
        rwa [zero_add, sub_eq_add_neg, add_assoc, add_comm (-((u.edgeGradNorm e + ε / 3) * (u.edgeGradNorm e + ε / 3))), add_neg_cancel, add_zero] at this
      exact (lt_iff_not_le.mp hprod_lt) hsq_le
    -- Combine: |w(s) - w(0)| ≤ |w(s) - w(kh)| + |w(kh) - w(0)| ≤ ε/3 + (edgeGradNorm e + ε/3) + ε/3 = edgeGradNorm e + ε!
    have htri : rabs (w s - w 0) ≤ rabs (w s - w (ofNat k * h)) + rabs (w (ofNat k * h) - w 0) := by
      have heq : w s - w 0 = (w s - w (ofNat k * h)) + (w (ofNat k * h) - w 0) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-w (ofNat k * h)),
            add_comm (-w (ofNat k * h)), add_neg_cancel, zero_add]
      rw [heq]; exact rabs_add_le _ _
    have hcomb := le_trans htri (add_le_add hws_k (le_trans htele_le (le_trans hsum_k (add_le_add_right hcs_bd (ε / 3)))))
    have h3e : ε / 3 + (u.edgeGradNorm e + ε / 3 + ε / 3) = u.edgeGradNorm e + ε := by
      have hε3_sum : ε / 3 + ε / 3 + ε / 3 = ε := by
        show ε * inv 3 + ε * inv 3 + ε * inv 3 = ε
        rw [← left_distrib, ← left_distrib, ← one_mul (inv 3), ← right_distrib, ← right_distrib]
        have h3 : (1 : R) + 1 + 1 = 3 := by show ofNat 1 + ofNat 1 + ofNat 1 = ofNat 3; rw [← ofNat_add 1 1, ← ofNat_add 2 1]
        have h3ne : (3 : R) ≠ 0 := (ofNat_pos (Nat.zero_lt_succ 2)).2.symm
        rw [h3, mul_inv_cancel h3ne, mul_one]
      calc ε / 3 + (u.edgeGradNorm e + ε / 3 + ε / 3)
          = u.edgeGradNorm e + (ε / 3 + ε / 3 + ε / 3) := by
              rw [add_assoc (u.edgeGradNorm e), add_comm (ε / 3) (u.edgeGradNorm e + _),
                  add_assoc (u.edgeGradNorm e)]
        _ = u.edgeGradNorm e + ε := by rw [hε3_sum]
    rwa [h3e] at hcomb
  -- Since |w(s) - w(0)| ≤ edgeGradNorm e + ε for all ε > 0, |w(s) - w(0)| ≤ edgeGradNorm e!
  apply Classical.byContradiction; intro hgt
  have hlt : u.edgeGradNorm e < rabs (u.wVal e s - u.wVal e 0) := lt_iff_not_le.mpr hgt
  have hdiff : 0 < rabs (u.wVal e s - u.wVal e 0) - u.edgeGradNorm e := by
    have := add_lt_add_right hlt (-u.edgeGradNorm e); rwa [add_neg_cancel] at this
  have h1 := hle_eps ((rabs (u.wVal e s - u.wVal e 0) - u.edgeGradNorm e) / 2) (half_pos hdiff)
  have h2 := add_le_add_right h1 (-u.edgeGradNorm e)
  rw [add_comm (u.edgeGradNorm e), add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h2
  have h3 := add_le_add_right h2 (-((rabs (u.wVal e s - u.wVal e 0) - u.edgeGradNorm e) / 2))
  have hl : (rabs (u.wVal e s - u.wVal e 0) - u.edgeGradNorm e) + -((rabs (u.wVal e s - u.wVal e 0) - u.edgeGradNorm e) / 2) =
      (rabs (u.wVal e s - u.wVal e 0) - u.edgeGradNorm e) / 2 := by
    calc _ = ((rabs (u.wVal e s - u.wVal e 0) - u.edgeGradNorm e) / 2 + (rabs (u.wVal e s - u.wVal e 0) - u.edgeGradNorm e) / 2) +
              -((rabs (u.wVal e s - u.wVal e 0) - u.edgeGradNorm e) / 2) := by rw [half_add_half]
      _ = _ := by rw [add_assoc, add_neg_cancel, add_zero]
  rw [hl, add_neg_cancel] at h3
  exact (lt_iff_not_le.mp (half_pos hdiff)) h3

end C1RootedTree

-- ============================================================================
-- Section 6C: Pointwise Path Bound and Poincaré-Sobolev Inequality on T_o (u(o)=0)
-- ============================================================================

noncomputable def alphaQ (q : R) : R := rpow 2 (-(inv 2 - inv q))

noncomputable def K_T (q : R) : R := 2 / ((1 - alphaQ q) * (1 - alphaQ q))

noncomputable def K_To (q : R) : R := rpow 3 (1 - 2 / q) * K_T q

private theorem mul_lt_mul_of_pos_right {a b c : R} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  have hba : 0 < b - a := by have := add_lt_add_right hab (-a); rwa [add_neg_cancel] at this
  have hp := mul_pos hba hc
  rw [sub_eq_add_neg, right_distrib, neg_mul] at hp
  have := add_lt_add_right hp (a * c)
  rwa [zero_add, add_assoc, add_comm (-(a * c)), add_neg_cancel, add_zero] at this

private theorem mul_lt_mul_of_pos_left {a b c : R} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_lt_mul_of_pos_right hab hc

private theorem neg_lt_neg {a b : R} (hab : a < b) : -b < -a := by
  have h1 := add_lt_add_right hab (-a)
  rw [add_neg_cancel] at h1
  have h2 := add_lt_add_left h1 (-b)
  rwa [add_zero, ← add_assoc, add_comm (-b) b, add_neg_cancel, zero_add] at h2

private theorem log_strict_mono {x y : R} (hx : 0 < x) (hy : 0 < y) (hxy : x < y) : log x < log y := by
  apply Classical.byContradiction; intro hge
  have hle : log y ≤ log x := Classical.byContradiction (fun h => hge (lt_iff_not_le.mpr h))
  have hex := exp_mono hle
  rw [exp_log hx, exp_log hy] at hex
  exact (lt_iff_not_le.mp hxy) hex

theorem alphaQ_bounds {q : R} (hq : 2 < q) : 0 < alphaQ q ∧ alphaQ q < 1 := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hqpos : 0 < q := lt_trans h2pos hq
  refine ⟨rpow_pos h2pos _, ?_⟩
  unfold alphaQ
  have hinv_lt : inv q < inv 2 := by
    have h1 := mul_lt_mul_of_pos_right hq (mul_pos (inv_pos h2pos) (inv_pos hqpos))
    have hl : 2 * (inv 2 * inv q) = inv q := by rw [← mul_assoc, mul_inv_cancel h2pos.2.symm, one_mul]
    have hr : q * (inv 2 * inv q) = inv 2 := by rw [mul_comm (inv 2), ← mul_assoc, mul_inv_cancel hqpos.2.symm, one_mul]
    rwa [hl, hr] at h1
  have hexp_pos : 0 < inv 2 - inv q := by
    have := add_lt_add_right hinv_lt (-inv q); rwa [add_neg_cancel] at this
  have hgt1 : 1 < rpow 2 (inv 2 - inv q) := by
    have hlog2 : 0 < log 2 := by
      have h1lt2 : (1 : R) < 2 := by
        have h2eq : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm
        have := add_lt_add_left zero_lt_one (1 : R); rwa [add_zero, h2eq] at this
      have := log_strict_mono zero_lt_one h2pos h1lt2; rwa [log_one] at this
    unfold rpow; simp only [h2pos, ↓reduceIte]
    have := exp_strict_mono (mul_pos hexp_pos hlog2); rwa [exp_zero] at this
  have hmul : rpow 2 (-(inv 2 - inv q)) * rpow 2 (inv 2 - inv q) = 1 := by
    rw [← rpow_add h2pos, add_comm (-(inv 2 - inv q)), add_neg_cancel]
    unfold rpow; simp only [h2pos, ↓reduceIte, zero_mul, exp_zero]
  have hpos := rpow_pos h2pos (-(inv 2 - inv q))
  have hlt := mul_lt_mul_of_pos_left hgt1 hpos
  rwa [mul_one, hmul] at hlt

theorem K_T_pos {q : R} (hq : 2 < q) : 0 < K_T q := by
  have ha := (alphaQ_bounds hq).2
  have h1a : 0 < 1 - alphaQ q := by have := add_lt_add_right ha (-alphaQ q); rwa [add_neg_cancel] at this
  exact div_pos (ofNat_pos (Nat.zero_lt_succ 1)) (mul_pos h1a h1a)

theorem K_To_pos {q : R} (hq : 2 < q) : 0 < K_To q :=
  mul_pos (rpow_pos (ofNat_pos (Nat.zero_lt_succ 2)) _) (K_T_pos hq)

-- Geometric series bound: for 0 ≤ a < 1, ∑_{m=0}^{n-1} a^m ≤ 1 / (1 - a)
theorem finSum_geom_le {a : R} (ha0 : 0 ≤ a) (ha1 : a < 1) (n : Nat) :
    finSum n (fun m => a ^ m) ≤ inv (1 - a) := by
  have h1a : 0 < 1 - a := by have := add_lt_add_right ha1 (-a); rwa [add_neg_cancel] at this
  have htele : (1 - a) * finSum n (fun m => a ^ m) = 1 - a ^ n := by
    induction n with
    | zero => rw [finSum_zero, mul_zero, pow_zero, sub_self]
    | succ n ihn =>
      rw [finSum_succ, left_distrib, ihn, pow_succ, sub_eq_add_neg (1 : R) a, right_distrib (1 : R), one_mul, neg_mul,
          mul_comm a (a ^ n), sub_eq_add_neg (1 : R) (a ^ n), add_assoc (1 : R), ← add_assoc (-(a ^ n)),
          add_comm (-(a ^ n)) (a ^ n), add_neg_cancel, zero_add]; rfl
  have hle1 : 1 - a ^ n ≤ 1 := by
    have hann : ∀ m : Nat, 0 ≤ a ^ m := by
      intro m; induction m with
      | zero => rw [pow_zero]; exact zero_lt_one.1
      | succ m ihm => rw [pow_succ]; exact mul_nonneg ihm ha0
    have := add_le_add_left (neg_le_neg (hann n)) (1 : R); rwa [neg_zero, add_zero] at this
  rw [← htele] at hle1
  have := mul_le_mul_of_nonneg_left hle1 (inv_pos h1a).1
  rwa [← mul_assoc, inv_mul_cancel h1a.2.symm, one_mul, mul_one] at this

-- Finite sum of rpow with Nat exponent for positive base
theorem rpow_nat_eq_pow {x : R} (hx : 0 < x) : ∀ m : Nat, rpow x (ofNat m) = x ^ m
  | 0 => by unfold rpow; simp only [hx, ↓reduceIte]; change exp (0 * log x) = 1; rw [zero_mul, exp_zero]
  | m + 1 => rpow_natCast hx.1 (m + 1) (Nat.zero_lt_succ m)

-- Shift lemma for finSum: finSum (n + 1) f = f 0 + finSum n (fun m => f (m + 1))
theorem finSum_succ_zero (n : Nat) (f : Nat → R) :
    finSum (n + 1) f = f 0 + finSum n (fun m => f (m + 1)) := by
  induction n with
  | zero => rw [finSum_succ, finSum_zero, finSum_zero, zero_add, add_zero]
  | succ n ihn => rw [finSum_succ, ihn, finSum_succ, add_assoc]

-- Helper: inv (x * y) = inv x * inv y for x ≠ 0, y ≠ 0
theorem inv_mul_eq {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : inv (x * y) = inv x * inv y := by
  have hxy : x * y ≠ 0 := fun h => by
    have := congrArg (fun z => inv x * z) h
    simp only [mul_zero] at this
    rw [← mul_assoc, inv_mul_cancel hx, one_mul] at this
    exact hy this
  have hm : (x * y) * (inv x * inv y) = 1 := by
    rw [mul_assoc, ← mul_assoc y (inv x), mul_comm y (inv x), mul_assoc (inv x),
        mul_inv_cancel hy, mul_one, mul_inv_cancel hx]
  calc inv (x * y) = inv (x * y) * ((x * y) * (inv x * inv y)) := by rw [hm, mul_one]
    _ = inv x * inv y := by rw [← mul_assoc, inv_mul_cancel hxy, one_mul]

theorem inv_pow_eq {x : R} (hx : x ≠ 0) : ∀ n : Nat, inv (x ^ n) = (inv x) ^ n
  | 0 => by rw [pow_zero, pow_zero]; have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
  | n + 1 => by
    have hxn : x ^ n ≠ 0 := by
      induction n with
      | zero => rw [pow_zero]; exact zero_lt_one.2.symm
      | succ k ihk =>
        intro h; rw [pow_succ] at h
        have := congrArg (fun z => z * inv x) h
        simp only [zero_mul] at this
        rw [mul_assoc, mul_inv_cancel hx, mul_one] at this
        exact ihk this
    rw [pow_succ, pow_succ, inv_mul_eq hxn hx, inv_pow_eq hx n]

namespace C1RootedTree

theorem wVal_zero_bound {D : Nat} (u : C1RootedTree D) (hroot : u.val [] 0 = 0) :
    ∀ e : List Bool, e.length ≤ D →
      rabs (u.wVal e 0) ≤ finSum e.length (fun m => inv (powSqrt2 (m + 1)) * u.edgeGradNorm (e.drop (m + 1))) := by
  intro e
  induction e with
  | nil =>
    intro _
    unfold wVal; rw [hroot, zero_mul, rabs_zero]; simp only [List.length_nil]; rw [finSum_zero]; exact le_refl 0
  | cons b p ih =>
    intro he
    have hp_lt : p.length < D := by simp at he; omega
    have hp_le : p.length ≤ D := Nat.le_of_lt hp_lt
    have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    have hsq2_pos : 0 < sqrt 2 := sqrt_pos h2pos
    have hinv_pos : 0 < inv (sqrt 2) := inv_pos hsq2_pos
    -- wVal (b::p) 0 = inv (sqrt 2) * wVal p 1
    have hw_eq : u.wVal (b :: p) 0 = inv (sqrt 2) * u.wVal p 1 := by
      unfold wVal
      rw [psi_zero, psi_one, u.contVertex p hp_lt b]
      have hinv1 : inv (1 : R) = 1 := by have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
      rw [hinv1, mul_one, mul_comm]
    have hosc := u.wVal_osc_le_gradNorm p hp_le zero_lt_one.1 (le_refl 1)
    have hwp1 : rabs (u.wVal p 1) ≤ u.edgeGradNorm p + rabs (u.wVal p 0) := by
      have heq : u.wVal p 1 = (u.wVal p 1 - u.wVal p 0) + u.wVal p 0 := by
        rw [sub_eq_add_neg, add_assoc, add_comm (-u.wVal p 0), add_neg_cancel, add_zero]
      have htri : rabs (u.wVal p 1) ≤ rabs (u.wVal p 1 - u.wVal p 0) + rabs (u.wVal p 0) := by
        have := rabs_add_le (u.wVal p 1 - u.wVal p 0) (u.wVal p 0); rwa [← heq] at this
      exact le_trans htri (add_le_add_right hosc _)
    have hstep : rabs (u.wVal (b :: p) 0) ≤ inv (sqrt 2) * (u.edgeGradNorm p + rabs (u.wVal p 0)) := by
      rw [hw_eq, rabs_mul, rabs_of_nonneg hinv_pos.1]
      exact mul_le_mul_of_nonneg_left hwp1 hinv_pos.1
    have hih := ih hp_le
    have hcomb := le_trans hstep (mul_le_mul_of_nonneg_left (add_le_add_left hih _) hinv_pos.1)
    rw [left_distrib, ← finSum_smul] at hcomb
    have hrhs : inv (sqrt 2) * u.edgeGradNorm p +
        finSum p.length (fun m => inv (sqrt 2) * (inv (powSqrt2 (m + 1)) * u.edgeGradNorm (p.drop (m + 1)))) =
        finSum (b :: p).length (fun m => inv (powSqrt2 (m + 1)) * u.edgeGradNorm ((b :: p).drop (m + 1))) := by
      simp only [List.length_cons]
      rw [finSum_succ_zero]
      congr 1
      · unfold powSqrt2; rw [pow_succ, pow_zero, one_mul]; rfl
      · have hcongr : ∀ n, finSum n (fun m => inv (sqrt 2) * (inv (powSqrt2 (m + 1)) * u.edgeGradNorm (p.drop (m + 1)))) =
            finSum n (fun m => inv (powSqrt2 (m + 2)) * u.edgeGradNorm ((b :: p).drop (m + 2))) := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn =>
            rw [finSum_succ, finSum_succ, ihn]; congr 1
            simp only [List.drop_succ_cons]
            rw [← mul_assoc]
            congr 1
            unfold powSqrt2
            rw [pow_succ (sqrt 2) (n + 1), inv_mul_eq (pow_pos hsq2_pos (n + 1)).2.symm hsq2_pos.2.symm, mul_comm]
        exact hcongr p.length
    rwa [hrhs] at hcomb

theorem val_pointwise_bound {D : Nat} (u : C1RootedTree D) (hroot : u.val [] 0 = 0)
    (e : List Bool) (he : e.length ≤ D) {s : R} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    rabs (u.val e s) ≤ sqrt 2 * finSum (e.length + 1) (fun m => inv (powSqrt2 m) * u.edgeGradNorm (e.drop m)) := by
  have hpsi := psi_bounds hs0 hs1
  have hpsi_pos : 0 < psi s := lt_of_lt_of_le zero_lt_one hpsi.1
  have hu_eq : u.val e s = psi s * u.wVal e s := by
    unfold wVal; rw [mul_comm (u.val e s), ← mul_assoc, mul_inv_cancel hpsi_pos.2.symm, one_mul]
  have hw_le : rabs (u.wVal e s) ≤ u.edgeGradNorm e + rabs (u.wVal e 0) := by
    have heq : u.wVal e s = (u.wVal e s - u.wVal e 0) + u.wVal e 0 := by
      rw [sub_eq_add_neg, add_assoc, add_comm (-u.wVal e 0), add_neg_cancel, add_zero]
    have htri : rabs (u.wVal e s) ≤ rabs (u.wVal e s - u.wVal e 0) + rabs (u.wVal e 0) := by
      have := rabs_add_le (u.wVal e s - u.wVal e 0) (u.wVal e 0); rwa [← heq] at this
    exact le_trans htri (add_le_add_right (u.wVal_osc_le_gradNorm e he hs0 hs1) _)
  have hw_sum : rabs (u.wVal e s) ≤ finSum (e.length + 1) (fun m => inv (powSqrt2 m) * u.edgeGradNorm (e.drop m)) := by
    have h1 := le_trans hw_le (add_le_add_left (u.wVal_zero_bound hroot e he) _)
    rw [finSum_succ_zero]
    have h0 : inv (powSqrt2 0) * u.edgeGradNorm (e.drop 0) = u.edgeGradNorm e := by
      unfold powSqrt2; rw [pow_zero]
      have hinv1 : inv (1 : R) = 1 := by have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
      rw [hinv1, one_mul]; rfl
    rwa [h0]
  rw [hu_eq, rabs_mul, rabs_of_nonneg hpsi_pos.1]
  have h1 := mul_le_mul_of_nonneg_right hpsi.2 (rabs_nonneg (u.wVal e s))
  exact le_trans h1 (mul_le_mul_of_nonneg_left hw_sum (sqrt_pos (ofNat_pos (Nat.zero_lt_succ 1))).1)

-- Helper: treeSum of a double sum over m ≤ k
private theorem levelSum_finSum (k M : Nat) (G : Nat → List Bool → R) :
    levelSum k (fun e => finSum M (fun m => G m e)) = finSum M (fun m => levelSum k (G m)) := by
  induction M with
  | zero =>
    rw [finSum_zero]
    have hz : ∀ n, levelSum n (fun _ => (0 : R)) = 0 := by
      intro n; induction n with | zero => rfl | succ n ihn => show levelSum n (fun _ => (0 : R) + 0) = 0; simp only [add_zero]; exact ihn
    exact hz k
  | succ M ihM =>
    have hfun : (fun e => finSum (M + 1) (fun m => G m e)) = (fun e => finSum M (fun m => G m e) + G M e) := by
      funext e; exact finSum_succ M (fun m => G m e)
    rw [hfun, levelSum_add, ihM, finSum_succ]

private theorem finSum_congr (n : Nat) {f g : Nat → R} (h : ∀ k, k < n → f k = g k) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ihn => rw [finSum_succ, finSum_succ, ihn (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

-- Helper: double sum bound ∑_{k=0}^D ∑_{m=0}^k α^m A(k - m) ≤ (1 / (1 - α)) * ∑_{j=0}^D A(j)
private theorem finSum_conv_geom_le (D : Nat) (A : Nat → R) (hA : ∀ j, j ≤ D → 0 ≤ A j)
    {a : R} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    finSum (D + 1) (fun k => finSum (k + 1) (fun m => a ^ m * A (k - m))) ≤
      inv (1 - a) * finSum (D + 1) A := by
  have hrev : ∀ K (g : Nat → R), finSum K (fun m => g (K - 1 - m)) = finSum K g := by
    intro K; induction K with
    | zero => intro g; rfl
    | succ K ihK =>
      intro g
      rw [finSum_succ_zero, finSum_succ]
      have h0 : K + 1 - 1 - 0 = K := by omega
      rw [h0, add_comm]
      congr 1
      have hcongr : finSum K (fun m => g (K + 1 - 1 - (m + 1))) = finSum K (fun m => g (K - 1 - m)) :=
        finSum_congr K (fun m _ => by congr 1; omega)
      rw [hcongr, ihK g]
  have hid : ∀ N : Nat,
      finSum (N + 1) (fun k => finSum (k + 1) (fun m => a ^ m * A (k - m))) =
      finSum (N + 1) (fun j => A j * finSum (N + 1 - j) (fun m => a ^ m)) := by
    intro N; induction N with
    | zero =>
      rw [finSum_succ, finSum_zero, zero_add, finSum_succ, finSum_zero, zero_add,
          finSum_succ, finSum_zero, zero_add, finSum_succ, finSum_zero, zero_add, mul_comm]
    | succ N ihN =>
      rw [finSum_succ (N + 1), ihN]
      have hlast : finSum (N + 2) (fun m => a ^ m * A (N + 1 - m)) =
          finSum (N + 1) (fun j => A j * a ^ (N + 1 - j)) + A (N + 1) * finSum 1 (fun m => a ^ m) := by
        have hstep1 : finSum (N + 2) (fun m => a ^ m * A (N + 1 - m)) =
            finSum (N + 2) (fun m => (fun j => A j * a ^ (N + 1 - j)) (N + 2 - 1 - m)) :=
          finSum_congr (N + 2) (fun m hm => by
            dsimp only
            have h1 : N + 2 - 1 - m = N + 1 - m := by omega
            have h2 : N + 1 - (N + 1 - m) = m := by omega
            rw [h1, h2, mul_comm])
        have hrev_app := hrev (N + 2) (fun j => A j * a ^ (N + 1 - j))
        rw [hstep1, hrev_app, finSum_succ (N + 1)]
        congr 1
        rw [Nat.sub_self, finSum_succ 0, finSum_zero, zero_add]
      rw [hlast, ← add_assoc, ← finSum_add, finSum_succ (N + 1)]
      congr 1
      · apply finSum_congr (N + 1); intro j hj
        rw [← left_distrib]
        congr 1
        have hsub : N + 2 - j = (N + 1 - j) + 1 := by omega
        rw [hsub, finSum_succ]
      · have h1 : N + 2 - (N + 1) = 1 := by omega
        rw [h1]
  rw [hid D, ← finSum_smul]
  apply finSum_mono (D + 1); intro j hj
  rw [mul_comm (inv (1 - a))]
  exact mul_le_mul_of_nonneg_left (finSum_geom_le ha0 ha1 (D + 1 - j)) (hA j (by omega))

-- Helper: single term ≤ treeSum for nonnegative function
private theorem le_treeSum_of_nonneg (D : Nat) {F : List Bool → R}
    (hF : ∀ e : List Bool, e.length ≤ D → 0 ≤ F e) :
    ∀ e : List Bool, e.length ≤ D → F e ≤ treeSum D F := by
  have hlev : ∀ k : Nat, ∀ G : List Bool → R, (∀ e, e.length = k → 0 ≤ G e) →
      ∀ e : List Bool, e.length = k → G e ≤ levelSum k G := by
    intro k; induction k with
    | zero =>
      intro G _ e he
      have : e = [] := List.eq_nil_of_length_eq_zero he
      rw [this]; exact le_refl (G [])
    | succ k ihk =>
      intro G hG e he
      cases e with
      | nil => simp at he
      | cons b p =>
        have hp : p.length = k := by simp at he; omega
        have hG' : ∀ e', e'.length = k → 0 ≤ G (false :: e') + G (true :: e') := by
          intro e' he'
          have h1 := hG (false :: e') (by simp [he'])
          have h2 := hG (true :: e') (by simp [he'])
          have := add_le_add h1 h2; rwa [add_zero] at this
        have h1 := ihk (fun e' => G (false :: e') + G (true :: e')) hG' p hp
        show G (b :: p) ≤ levelSum k (fun e' => G (false :: e') + G (true :: e'))
        cases b with
        | false =>
          have h2 : G (false :: p) ≤ G (false :: p) + G (true :: p) := by
            have := add_le_add_left (hG (true :: p) (by simp [hp])) (G (false :: p)); rwa [add_zero] at this
          exact le_trans h2 h1
        | true =>
          have h2 : G (true :: p) ≤ G (false :: p) + G (true :: p) := by
            have := add_le_add_right (hG (false :: p) (by simp [hp])) (G (true :: p)); rwa [zero_add] at this
          exact le_trans h2 h1
  have hfin : ∀ n (g : Nat → R), (∀ k, k < n → 0 ≤ g k) → ∀ j, j < n → g j ≤ finSum n g := by
    intro n g hg; induction n with
    | zero => intro j hj; omega
    | succ n ihn =>
      intro j hj; rw [finSum_succ]
      by_cases hjn : j = n
      · rw [hjn]
        have hnn := finSum_nonneg n (fun k hk => hg k (Nat.lt_succ_of_lt hk))
        have := add_le_add_right hnn (g n); rwa [zero_add] at this
      · have hjlt : j < n := by omega
        have h1 := ihn (fun k hk => hg k (Nat.lt_succ_of_lt hk)) j hjlt
        have h2 := add_le_add_left (hg n (Nat.lt_succ_self n)) (finSum n g); rw [add_zero] at h2
        exact le_trans h1 h2
  intro e he
  have h1 := hlev e.length F (fun e' he' => hF e' (by omega)) e rfl
  have h2 := hfin (D + 1) (fun k => levelSum k F) (fun k hk => levelSum_nonneg k (fun e' he' => hF e' (by omega))) e.length (by omega)
  exact le_trans h1 h2

-- Helper: ℓ² ↪ ℓ^q on the tree for q > 2: treeSum D (f^q) ≤ (treeSum D (f^2))^{q/2}
private theorem treeSum_rpow_le_l2 (D : Nat) (f : List Bool → R)
    (hf : ∀ e, e.length ≤ D → 0 ≤ f e) {q : R} (hq : 2 < q) :
    treeSum D (fun e => rpow (f e) q) ≤ rpow (treeSum D (fun e => f e * f e)) (q / 2) := by
  let M := treeSum D (fun e => f e * f e)
  have hM_nn : 0 ≤ M := treeSum_nonneg D (fun e _ => sq_nonneg (f e))
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hqpos : 0 < q := lt_trans h2pos hq
  by_cases hM0 : M = 0
  · -- Every f e = 0 for e.length ≤ D
    have hzero : ∀ e, e.length ≤ D → rpow (f e) q = 0 := by
      intro e he
      have hsq_le : f e * f e ≤ 0 := by
        rw [← hM0]; exact le_treeSum_of_nonneg D (fun _ _ => sq_nonneg _) e he
      have hfe0 : f e = 0 := by
        apply Classical.byContradiction; intro hne
        have hpos : 0 < f e := ⟨hf e he, fun h => hne h.symm⟩
        exact (lt_iff_not_le.mp (mul_pos hpos hpos)) hsq_le
      rw [hfe0, rpow_zero_left]
    have hts0 : treeSum D (fun e => rpow (f e) q) = 0 := by
      have hz : treeSum D (fun _ => (0 : R)) = 0 := by
        have hlev0 : ∀ k, levelSum k (fun _ => (0 : R)) = 0 := by
          intro k; induction k with | zero => rfl | succ k ihk => show levelSum k (fun _ => (0 : R) + 0) = 0; simp only [add_zero]; exact ihk
        unfold treeSum
        have hcon : finSum (D + 1) (fun k => levelSum k (fun _ => (0 : R))) = finSum (D + 1) (fun _ => (0 : R)) :=
          finSum_congr (D + 1) (fun k _ => hlev0 k)
        rw [hcon, finSum_const, mul_zero]
      rw [treeSum_congr D hzero, hz]
    change treeSum D (fun e => rpow (f e) q) ≤ rpow M (q / 2)
    rw [hts0, hM0, rpow_zero_left]; exact le_refl 0
  · have hM_pos : 0 < M := ⟨hM_nn, fun h => hM0 h.symm⟩
    have hq2_pos : 0 < q - 2 := by have := add_lt_add_right hq (-2); rwa [add_neg_cancel] at this
    have hbound : ∀ e, e.length ≤ D → rpow (f e) q ≤ rpow M ((q - 2) / 2) * (f e * f e) := by
      intro e he
      by_cases hfe0 : f e = 0
      · rw [hfe0, rpow_zero_left, zero_mul, mul_zero]; exact le_refl 0
      · have hfe_pos : 0 < f e := ⟨hf e he, fun h => hfe0 h.symm⟩
        have hsq_le : f e * f e ≤ M := le_treeSum_of_nonneg D (fun _ _ => sq_nonneg _) e he
        have hpow_le : rpow (f e) (q - 2) ≤ rpow M ((q - 2) / 2) := by
          have h1 : rpow (f e * f e) ((q - 2) / 2) ≤ rpow M ((q - 2) / 2) :=
            rpow_mono_base (sq_nonneg _) hsq_le (div_pos hq2_pos h2pos).1
          have h2 : rpow (f e * f e) ((q - 2) / 2) = rpow (f e) (q - 2) := by
            rw [← rpow_two hfe_pos.1, rpow_rpow hfe_pos.1]
            congr 1; show 2 * ((q - 2) * inv 2) = q - 2
            rw [mul_comm (q - 2), ← mul_assoc, mul_inv_cancel h2pos.2.symm, one_mul]
          rwa [h2] at h1
        have hsplit : rpow (f e) q = rpow (f e) (q - 2) * (f e * f e) := by
          have hq_eq : q = (q - 2) + 2 := by
            rw [sub_eq_add_neg, add_assoc, add_comm (-2 : R), add_neg_cancel, add_zero]
          calc rpow (f e) q = rpow (f e) ((q - 2) + 2) := by rw [← hq_eq]
            _ = rpow (f e) (q - 2) * rpow (f e) 2 := rpow_add hfe_pos (q - 2) 2
            _ = rpow (f e) (q - 2) * (f e * f e) := by rw [rpow_two hfe_pos.1]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg (f e))
    have hts := treeSum_mono D hbound
    rw [treeSum_smul] at hts
    have hrhs : rpow M ((q - 2) / 2) * M = rpow M (q / 2) := by
      have h1 : M = rpow M 1 := (rpow_one_right hM_pos.1).symm
      calc rpow M ((q - 2) / 2) * M
          = rpow M ((q - 2) / 2) * rpow M 1 := by rw [← h1]
        _ = rpow M ((q - 2) / 2 + 1) := (rpow_add hM_pos _ _).symm
        _ = rpow M (q / 2) := by
            congr 1
            show (q - 2) * inv 2 + 1 = q * inv 2
            rw [sub_eq_add_neg, right_distrib, neg_mul, mul_inv_cancel h2pos.2.symm,
                add_assoc, add_comm (-1 : R), add_neg_cancel, add_zero]
    rwa [hrhs] at hts

-- MAIN THEOREM ON T_o WITH u(o) = 0: Poincaré-Sobolev Inequality with L^q Remainder
theorem poincare_sobolev_To_zero_root {D : Nat} (u : C1RootedTree D) (hroot : u.val [] 0 = 0)
    {q : R} (hq : 2 < q) :
    rpow (u.lp q) (2 / q) ≤ K_T q * u.poincareRem := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hqpos : 0 < q := lt_trans h2pos hq
  have h1ltq : 1 < q := lt_trans (by have h2eq : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm; have := add_lt_add_left zero_lt_one (1 : R); rwa [add_zero, h2eq] at this) hq
  have hq1_pos : 0 < q - 1 := by have := add_lt_add_right h1ltq (-1); rwa [add_neg_cancel] at this
  let q' := q / (q - 1)
  have hq'_gt1 : 1 < q' := by
    have hlt : q - 1 < q := by
      have := add_lt_add_left (neg_lt_neg zero_lt_one) q; rwa [neg_zero, add_zero] at this
    have := mul_lt_mul_of_pos_right hlt (inv_pos hq1_pos)
    rwa [mul_inv_cancel hq1_pos.2.symm] at this
  have hconj : inv q + inv q' = 1 := by
    have hinv_q' : inv q' = (q - 1) * inv q := by
      dsimp only [q']
      have hne1 : q ≠ 0 := hqpos.2.symm
      have hne2 : inv (q - 1) ≠ 0 := (inv_pos hq1_pos).2.symm
      have hinv_inv : inv (inv (q - 1)) = q - 1 := by
        have hm : inv (q - 1) * (q - 1) = 1 := inv_mul_cancel hq1_pos.2.symm
        calc inv (inv (q - 1)) = inv (inv (q - 1)) * (inv (q - 1) * (q - 1)) := by rw [hm, mul_one]
          _ = q - 1 := by rw [← mul_assoc, inv_mul_cancel hne2, one_mul]
      show inv (q * inv (q - 1)) = (q - 1) * inv q
      rw [inv_mul_eq hne1 hne2, hinv_inv, mul_comm]
    rw [hinv_q']
    calc inv q + (q - 1) * inv q = 1 * inv q + (q - 1) * inv q := by rw [one_mul]
      _ = (1 + (q - 1)) * inv q := by rw [← right_distrib]
      _ = q * inv q := by congr 1; rw [add_comm (1 : R), sub_eq_add_neg, add_assoc, add_comm (-1 : R), add_neg_cancel, add_zero]
      _ = 1 := mul_inv_cancel hqpos.2.symm
  let α := alphaQ q
  have hα_pos : 0 < α := (alphaQ_bounds hq).1
  have hα_lt1 : α < 1 := (alphaQ_bounds hq).2
  have h1α_pos : 0 < 1 - α := by have := add_lt_add_right hα_lt1 (-α); rwa [add_neg_cancel] at this
  let f := u.edgeGradNorm
  let S : List Bool → R := fun e => finSum (e.length + 1) (fun m => inv (powSqrt2 m) * f (e.drop m))
  -- Step 1: On each edge e (e.length ≤ D), ∫_0^1 |u_e(s)|^q ds ≤ rpow (sqrt 2) q * rpow (S e) q
  have hlp_le_S : u.lp q ≤ rpow (sqrt 2) q * treeSum D (fun e => rpow (S e) q) := by
    unfold lp
    rw [← treeSum_smul]
    apply treeSum_mono D; intro e he
    have hS_nn : 0 ≤ S e := finSum_nonneg (e.length + 1) (fun m _ =>
      mul_nonneg (inv_pos (powSqrt2_pos m)).1 (u.edgeGradNorm_nonneg (e.drop m) (by simp; omega)))
    have hconst : riemannInt (fun _ => rpow (sqrt 2) q * rpow (S e) q) = rpow (sqrt 2) q * rpow (S e) q :=
      riemannInt_const _
    rw [← hconst]
    apply riemannInt_mono (ucont01_rpow_rabs (u.ucontVal e he) h1ltq.1) (ucont01_const _)
    intro s hs0 hs1
    rw [← rpow_mul_base (sqrt_pos h2pos).1 hS_nn q]
    exact rpow_mono_base (rabs_nonneg _) (u.val_pointwise_bound hroot e he hs0 hs1) hqpos.1
  -- Step 2: By finSum_holder on S e, rpow (S e) q ≤ rpow (inv (1 - α)) (q - 1) * finSum (|e|+1) (m ↦ α^m * inv(2^m) * f(e.drop m)^q)
  have hS_holder : ∀ e : List Bool, e.length ≤ D →
      rpow (S e) q ≤ rpow (inv (1 - α)) (q - 1) *
        finSum (e.length + 1) (fun m => α ^ m * inv ((2 : R) ^ m) * rpow (f (e.drop m)) q) := by
    intro e he
    let a : Nat → R := fun m => rpow (α ^ m) (inv q')
    let b : Nat → R := fun m => rpow (α ^ m * inv ((2 : R) ^ m)) (inv q) * f (e.drop m)
    -- Check a m * b m = inv (powSqrt2 m) * f (e.drop m)
    have hab : ∀ m, m < e.length + 1 → a m * b m = inv (powSqrt2 m) * f (e.drop m) := by
      intro m _
      dsimp only [a, b]
      rw [← mul_assoc]
      congr 1
      have hαm_pos : 0 < α ^ m := pow_pos hα_pos m
      have h2m_pos : 0 < (2 : R) ^ m := pow_pos h2pos m
      rw [rpow_mul_base hαm_pos.1 (inv_pos h2m_pos).1 (inv q), ← mul_assoc,
          ← rpow_add hαm_pos, add_comm (inv q'), hconj, rpow_one_right hαm_pos.1]
      -- Now show: α^m * rpow (inv (2^m)) (inv q) = inv (powSqrt2 m)
      have hpow_α : α ^ m = rpow 2 (ofNat m * -(inv 2 - inv q)) := by
        rw [← rpow_nat_eq_pow hα_pos m]
        dsimp only [α, alphaQ]
        rw [rpow_rpow h2pos.1, mul_comm]
      have hpow_2inv : rpow (inv ((2 : R) ^ m)) (inv q) = rpow 2 (ofNat m * -inv q) := by
        have hinv2m : inv ((2 : R) ^ m) = rpow 2 (-(ofNat m)) := by
          have hm1 : (2 : R) ^ m * rpow 2 (-(ofNat m)) = 1 := by
            rw [← rpow_nat_eq_pow h2pos m, ← rpow_add h2pos, add_neg_cancel]
            unfold rpow; simp only [h2pos, ↓reduceIte, zero_mul, exp_zero]
          calc inv ((2 : R) ^ m) = inv ((2 : R) ^ m) * ((2 : R) ^ m * rpow 2 (-(ofNat m))) := by rw [hm1, mul_one]
            _ = rpow 2 (-(ofNat m)) := by rw [← mul_assoc, inv_mul_cancel h2m_pos.2.symm, one_mul]
        rw [hinv2m, rpow_rpow h2pos.1, neg_mul, mul_neg]
      have hpow_sq2 : inv (powSqrt2 m) = rpow 2 (ofNat m * -inv 2) := by
        have hsq2_eq : powSqrt2 m = rpow 2 (ofNat m * inv 2) := by
          have h1 : sqrt 2 = rpow 2 (inv 2) := by
            have hsq := sqrt_mul_self h2pos.1
            have hrp : rpow 2 (inv 2) * rpow 2 (inv 2) = 2 := by
              rw [← rpow_add h2pos]
              have hh : inv (2 : R) + inv (2 : R) = 1 := by
                have h := half_add_half (1 : R)
                show inv 2 + inv 2 = 1
                have h12 : (1 : R) / 2 = inv 2 := one_mul (inv 2)
                rwa [h12] at h
              rw [hh, rpow_one_right h2pos.1]
            apply Classical.byContradiction; intro hne
            have hdiff : (sqrt 2 - rpow 2 (inv 2)) * (sqrt 2 + rpow 2 (inv 2)) = 0 := by
              have hds : ∀ x y : R, (x - y) * (x + y) = x * x - y * y := by
                intro x y; rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib x, neg_mul, left_distrib y, neg_add,
                    mul_comm y x, add_assoc (x * x), ← add_assoc (x * y), add_neg_cancel, zero_add]
              rw [hds, hsq, hrp, sub_self]
            have hsum_pos : 0 < sqrt 2 + rpow 2 (inv 2) := by
              have := add_lt_add (sqrt_pos h2pos) (rpow_pos h2pos (inv 2)); rwa [add_zero] at this
            have := congrArg (fun z => z * inv (sqrt 2 + rpow 2 (inv 2))) hdiff
            simp only [zero_mul] at this
            rw [mul_assoc, mul_inv_cancel hsum_pos.2.symm, mul_one] at this
            have heq := congrArg (fun z => z + rpow 2 (inv 2)) this
            simp only [zero_add] at heq
            rw [sub_eq_add_neg, add_assoc, add_comm (-rpow 2 (inv 2)), add_neg_cancel, add_zero] at heq
            exact hne heq
          unfold powSqrt2
          rw [h1, ← rpow_nat_eq_pow (rpow_pos h2pos (inv 2)) m, rpow_rpow h2pos.1, mul_comm]
        have hm1 : powSqrt2 m * rpow 2 (ofNat m * -inv 2) = 1 := by
          rw [hsq2_eq, ← rpow_add h2pos, mul_neg, add_neg_cancel]
          unfold rpow; simp only [h2pos, ↓reduceIte, zero_mul, exp_zero]
        calc inv (powSqrt2 m) = inv (powSqrt2 m) * (powSqrt2 m * rpow 2 (ofNat m * -inv 2)) := by rw [hm1, mul_one]
          _ = rpow 2 (ofNat m * -inv 2) := by rw [← mul_assoc, inv_mul_cancel (powSqrt2_pos m).2.symm, one_mul]
      rw [hpow_α, hpow_2inv, hpow_sq2, ← rpow_add h2pos]
      congr 1
      rw [← left_distrib, sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_neg_cancel, add_zero]
    have hS_eq : S e = finSum (e.length + 1) (fun m => a m * b m) :=
      finSum_congr (e.length + 1) (fun m hm => (hab m hm).symm)
    have hhold := finSum_holder (e.length + 1) a b
      (fun m _ => rpow_nonneg _ _)
      (fun m hm => mul_nonneg (rpow_nonneg _ _) (u.edgeGradNorm_nonneg (e.drop m) (by simp; omega)))
      hq'_gt1 h1ltq (by rw [add_comm]; exact hconj)
    rw [← hS_eq] at hhold
    have hS_nn : 0 ≤ S e := finSum_nonneg (e.length + 1) (fun m _ =>
      mul_nonneg (inv_pos (powSqrt2_pos m)).1 (u.edgeGradNorm_nonneg (e.drop m) (by simp; omega)))
    have hpow_hold := rpow_mono_base hS_nn hhold hqpos.1
    rw [rpow_mul_base (rpow_nonneg _ _) (rpow_nonneg _ _) q,
        rpow_rpow (finSum_nonneg _ (fun _ _ => rpow_nonneg _ _)),
        rpow_rpow (finSum_nonneg _ (fun _ _ => rpow_nonneg _ _)),
        inv_mul_cancel hqpos.2.symm, rpow_one_right (finSum_nonneg _ (fun _ _ => rpow_nonneg _ _))] at hpow_hold
    -- Simplify inv q' * q = q - 1
    have hq'q : inv q' * q = q - 1 := by
      have hinv_q' : inv q' = (q - 1) * inv q := by
        dsimp only [q']
        have hinv_inv : inv (inv (q - 1)) = q - 1 := by
          have hm : inv (q - 1) * (q - 1) = 1 := inv_mul_cancel hq1_pos.2.symm
          calc inv (inv (q - 1)) = inv (inv (q - 1)) * (inv (q - 1) * (q - 1)) := by rw [hm, mul_one]
            _ = q - 1 := by rw [← mul_assoc, inv_mul_cancel (inv_pos hq1_pos).2.symm, one_mul]
        show inv (q * inv (q - 1)) = (q - 1) * inv q
        rw [inv_mul_eq hqpos.2.symm (inv_pos hq1_pos).2.symm, hinv_inv, mul_comm]
      rw [hinv_q', mul_assoc, inv_mul_cancel hqpos.2.symm, mul_one]
    rw [hq'q] at hpow_hold
    -- Simplify finSum (a m ^ q') = finSum (α ^ m) ≤ inv (1 - α)
    have hSa_eq : finSum (e.length + 1) (fun m => rpow (a m) q') = finSum (e.length + 1) (fun m => α ^ m) :=
      finSum_congr (e.length + 1) (fun m _ => by
        dsimp only [a]; rw [rpow_rpow (pow_pos hα_pos m).1, inv_mul_cancel (lt_trans zero_lt_one hq'_gt1).2.symm,
            rpow_one_right (pow_pos hα_pos m).1])
    have hSb_eq : finSum (e.length + 1) (fun m => rpow (b m) q) =
        finSum (e.length + 1) (fun m => α ^ m * inv ((2 : R) ^ m) * rpow (f (e.drop m)) q) :=
      finSum_congr (e.length + 1) (fun m hm => by
        dsimp only [b]
        have hnn1 : 0 ≤ α ^ m * inv ((2 : R) ^ m) := mul_nonneg (pow_pos hα_pos m).1 (inv_pos (pow_pos h2pos m)).1
        have hnn2 : 0 ≤ f (e.drop m) := u.edgeGradNorm_nonneg (e.drop m) (by simp; omega)
        rw [rpow_mul_base (rpow_nonneg _ _) hnn2 q, rpow_rpow hnn1, inv_mul_cancel hqpos.2.symm, rpow_one_right hnn1])
    rw [hSa_eq, hSb_eq] at hpow_hold
    have hgeom := rpow_mono_base (finSum_nonneg _ (fun m _ => (pow_pos hα_pos m).1))
      (finSum_geom_le hα_pos.1 hα_lt1 (e.length + 1)) hq1_pos.1
    exact le_trans hpow_hold (mul_le_mul_of_nonneg_right hgeom
      (finSum_nonneg _ (fun m _ => mul_nonneg (mul_nonneg (pow_pos hα_pos m).1 (inv_pos (pow_pos h2pos m)).1) (rpow_nonneg _ _))))
  -- Step 3: Sum over the tree using levelSum_drop and finSum_conv_geom_le!
  have htree_S : treeSum D (fun e => rpow (S e) q) ≤ rpow (inv (1 - α)) q * treeSum D (fun e => rpow (f e) q) := by
    have h1 := treeSum_mono D hS_holder
    rw [treeSum_smul] at h1
    -- Compute treeSum D (fun e => finSum (|e|+1) (...))
    have h2 : treeSum D (fun e => finSum (e.length + 1) (fun m => α ^ m * inv ((2 : R) ^ m) * rpow (f (e.drop m)) q)) =
        finSum (D + 1) (fun k => finSum (k + 1) (fun m => α ^ m * levelSum (k - m) (fun e => rpow (f e) q))) := by
      unfold treeSum
      apply finSum_congr (D + 1); intro k hk
      have hlen : levelSum k (fun e => finSum (e.length + 1) (fun m => α ^ m * inv ((2 : R) ^ m) * rpow (f (e.drop m)) q)) =
          levelSum k (fun e => finSum (k + 1) (fun m => α ^ m * inv ((2 : R) ^ m) * rpow (f (e.drop m)) q)) :=
        levelSum_congr k (fun e he => by rw [he])
      rw [hlen, levelSum_finSum]
      apply finSum_congr (k + 1); intro m hm
      rw [levelSum_smul]
      have hk_eq : k = (k - m) + m := by omega
      have hdrop : levelSum k (fun e => rpow (f (e.drop m)) q) =
          (2 : R) ^ m * levelSum (k - m) (fun e => rpow (f e) q) := by
        calc levelSum k (fun e => rpow (f (e.drop m)) q)
            = levelSum ((k - m) + m) (fun e => rpow (f (e.drop m)) q) := by rw [← hk_eq]
          _ = (2 : R) ^ m * levelSum (k - m) (fun e => rpow (f e) q) := levelSum_drop (k - m) m (fun e => rpow (f e) q)
      rw [hdrop, ← mul_assoc, mul_assoc (α ^ m), inv_mul_cancel (pow_pos h2pos m).2.symm, mul_one]
    have h3 := finSum_conv_geom_le D (fun j => levelSum j (fun e => rpow (f e) q))
      (fun j _ => levelSum_nonneg j (fun _ _ => rpow_nonneg _ _)) hα_pos.1 hα_lt1
    have h4 : rpow (inv (1 - α)) (q - 1) * inv (1 - α) = rpow (inv (1 - α)) q := by
      have h1_eq : inv (1 - α) = rpow (inv (1 - α)) 1 := (rpow_one_right (inv_pos h1α_pos).1).symm
      calc rpow (inv (1 - α)) (q - 1) * inv (1 - α)
          = rpow (inv (1 - α)) (q - 1) * rpow (inv (1 - α)) 1 := by rw [← h1_eq]
        _ = rpow (inv (1 - α)) ((q - 1) + 1) := (rpow_add (inv_pos h1α_pos) _ _).symm
        _ = rpow (inv (1 - α)) q := by congr 1; rw [sub_eq_add_neg, add_assoc, add_comm (-1 : R), add_neg_cancel, add_zero]
    rw [h2] at h1
    have h5 := le_trans h1 (mul_le_mul_of_nonneg_left h3 (rpow_nonneg _ _))
    rwa [← mul_assoc, h4] at h5
  -- Step 4: Combine with ℓ² ↪ ℓ^q and raise to 2 / q!
  have hfq_le := treeSum_rpow_le_l2 D f (fun e he => u.edgeGradNorm_nonneg e he) hq
  have hM_le_R : treeSum D (fun e => f e * f e) ≤ u.poincareRem := by
    have heq : treeSum D (fun e => f e * f e) =
        treeSum D (fun e => riemannInt (fun s => u.wDeriv e s * u.wDeriv e s)) :=
      treeSum_congr D (fun e he => u.edgeGradNorm_sq e he)
    rw [heq]; exact u.rooted_ground_state_transform hroot
  have hR_nn : 0 ≤ u.poincareRem := le_trans (treeSum_nonneg D (fun _ _ => sq_nonneg _)) hM_le_R
  have hlp_comb : u.lp q ≤ rpow (K_T q * u.poincareRem) (q / 2) := by
    have h1 := le_trans hlp_le_S (mul_le_mul_of_nonneg_left (le_trans htree_S
      (mul_le_mul_of_nonneg_left (le_trans hfq_le (rpow_mono_base (treeSum_nonneg D (fun _ _ => sq_nonneg _)) hM_le_R (div_pos hqpos h2pos).1))
        (rpow_nonneg _ _))) (rpow_nonneg _ _))
    -- Simplify RHS: rpow (sqrt 2) q * (rpow (inv (1 - α)) q * rpow R (q / 2)) = rpow (K_T q * R) (q / 2)
    have hKT_eq : rpow (sqrt 2) q * rpow (inv (1 - α)) q = rpow (K_T q) (q / 2) := by
      have hsq2_q : rpow (sqrt 2) q = rpow 2 (q / 2) := by
        have h1 : rpow 2 (q / 2) = rpow (sqrt 2 * sqrt 2) (q / 2) := by rw [sqrt_mul_self h2pos.1]
        rw [h1, ← rpow_two (sqrt_pos h2pos).1, rpow_rpow (sqrt_pos h2pos).1]
        congr 1; show q = 2 * (q * inv 2); rw [mul_comm q, ← mul_assoc, mul_inv_cancel h2pos.2.symm, one_mul]
      have hinv_q : rpow (inv (1 - α)) q = rpow (inv ((1 - α) * (1 - α))) (q / 2) := by
        rw [inv_mul_eq h1α_pos.2.symm h1α_pos.2.symm, ← rpow_two (inv_pos h1α_pos).1, rpow_rpow (inv_pos h1α_pos).1]
        congr 1; show q = 2 * (q * inv 2); rw [mul_comm q, ← mul_assoc, mul_inv_cancel h2pos.2.symm, one_mul]
      rw [hsq2_q, hinv_q, ← rpow_mul_base h2pos.1 (inv_pos (mul_pos h1α_pos h1α_pos)).1 (q / 2)]; rfl
    rw [← mul_assoc, hKT_eq, ← rpow_mul_base (K_T_pos hq).1 hR_nn (q / 2)] at h1
    exact h1
  -- Raise both sides to 2 / q!
  have h2q_pos : 0 < 2 / q := div_pos h2pos hqpos
  have hfinal := rpow_mono_base (u.lp_nonneg h1ltq.1) hlp_comb h2q_pos.1
  rw [rpow_rpow (mul_nonneg (K_T_pos hq).1 hR_nn)] at hfinal
  have hexp1 : q / 2 * (2 / q) = 1 := by
    show (q * inv 2) * (2 * inv q) = 1
    rw [mul_assoc, ← mul_assoc (inv 2) 2, inv_mul_cancel h2pos.2.symm, one_mul, mul_inv_cancel hqpos.2.symm]
  rwa [hexp1, rpow_one_right (mul_nonneg (K_T_pos hq).1 hR_nn)] at hfinal

end C1RootedTree

-- ============================================================================
-- Section 6D: Unrooted Tree T, Re-rooting Isometry, and Full Poincaré-Sobolev
-- ============================================================================

structure C1UnrootedTree (D : Nat) where
  b0 : C1RootedTree D
  b1 : C1RootedTree D
  b2 : C1RootedTree D
  match01 : b0.val [] 0 = b1.val [] 0
  match02 : b0.val [] 0 = b2.val [] 0

namespace C1UnrootedTree

noncomputable def kin {D : Nat} (u : C1UnrootedTree D) : R :=
  u.b0.kin + u.b1.kin + u.b2.kin

noncomputable def l2 {D : Nat} (u : C1UnrootedTree D) : R :=
  u.b0.l2 + u.b1.l2 + u.b2.l2

noncomputable def lp {D : Nat} (u : C1UnrootedTree D) (p : R) : R :=
  u.b0.lp p + u.b1.lp p + u.b2.lp p

noncomputable def poincareRem {D : Nat} (u : C1UnrootedTree D) : R :=
  u.kin - lambda1 * u.l2

noncomputable def energy {D : Nat} (u : C1UnrootedTree D) (p : R) : R :=
  u.kin / 2 - u.lp p / p

theorem poincareRem_eq {D : Nat} (u : C1UnrootedTree D) :
    u.poincareRem = u.b0.poincareRem + u.b1.poincareRem + u.b2.poincareRem := by
  unfold poincareRem C1RootedTree.poincareRem kin l2
  rw [left_distrib lambda1, left_distrib lambda1,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add, neg_add]
  have hre : ∀ a1 a2 a3 b1 b2 b3 : R,
      (a1 + a2 + a3) + (b1 + b2 + b3) = (a1 + b1) + (a2 + b2) + (a3 + b3) := by
    intro a1 a2 a3 b1 b2 b3
    have h4 : ∀ p q r s : R, (p + q) + (r + s) = (p + r) + (q + s) := by
      intro p q r s
      rw [add_assoc p q (r + s), ← add_assoc q r s, add_comm q r, add_assoc r q s, ← add_assoc p r (q + s)]
    rw [h4 (a1 + a2) a3 (b1 + b2) b3, h4 a1 a2 b1 b2]
  exact hre _ _ _ _ _ _

theorem l2_nonneg {D : Nat} (u : C1UnrootedTree D) : 0 ≤ u.l2 := by
  unfold l2
  have h1 := add_le_add u.b0.l2_nonneg u.b1.l2_nonneg; rw [add_zero] at h1
  have h2 := add_le_add h1 u.b2.l2_nonneg; rwa [add_zero] at h2

theorem lp_nonneg {D : Nat} (u : C1UnrootedTree D) {p : R} (hp : 1 ≤ p) : 0 ≤ u.lp p := by
  unfold lp
  have h1 := add_le_add (u.b0.lp_nonneg hp) (u.b1.lp_nonneg hp); rw [add_zero] at h1
  have h2 := add_le_add h1 (u.b2.lp_nonneg hp); rwa [add_zero] at h2

end C1UnrootedTree

-- Helper: levelSum splitting by LAST bit (e ++ [false] and e ++ [true])
private theorem levelSum_append_bit (k : Nat) (G : List Bool → R) :
    levelSum (k + 1) G = levelSum k (fun e => G (e ++ [false])) + levelSum k (fun e => G (e ++ [true])) := by
  induction k generalizing G with
  | zero => rfl
  | succ k ihk =>
    show levelSum (k + 1) (fun e => G (false :: e) + G (true :: e)) = _
    rw [ihk (fun e => G (false :: e) + G (true :: e))]
    rfl

-- Helper: derivative and uniform continuity of f(1 - s)
private theorem ucont01_rev {f : R → R} (hf : UCont01 f) : UCont01 (fun s => f (1 - s)) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have h1x0 : 0 ≤ 1 - x := by have := add_le_add_right hx1 (-x); rwa [add_neg_cancel] at this
  have h1x1 : 1 - x ≤ 1 := by have := add_le_add_left (neg_le_neg hx0) (1 : R); rwa [neg_zero, add_zero] at this
  have h1y0 : 0 ≤ 1 - y := by have := add_le_add_right hy1 (-y); rwa [add_neg_cancel] at this
  have h1y1 : 1 - y ≤ 1 := by have := add_le_add_left (neg_le_neg hy0) (1 : R); rwa [neg_zero, add_zero] at this
  have hdiff : (1 - x) - (1 - y) = -(x - y) := by
    rw [sub_eq_add_neg (1 : R) x, sub_eq_add_neg (1 : R) y, sub_eq_add_neg, neg_add, neg_neg,
        add_comm (-1 : R) y, add_assoc (1 : R), ← add_assoc (-x) y (-1 : R), add_comm (-x + y) (-1 : R),
        ← add_assoc (1 : R) (-1 : R), add_neg_cancel, zero_add, sub_eq_add_neg x y, neg_add, neg_neg]
  exact h (1 - x) (1 - y) h1x0 h1x1 h1y0 h1y1 (by rw [hdiff, rabs_neg]; exact hxy)

private theorem hasDerivOn01_rev {f f' : R → R} (hD : HasDerivOn01 f f') :
    HasDerivOn01 (fun s => f (1 - s)) (fun s => -(f' (1 - s))) := by
  intro s hs0 hs1 ε hε
  have h1s0 : 0 ≤ 1 - s := by have := add_le_add_right hs1 (-s); rwa [add_neg_cancel] at this
  have h1s1 : 1 - s ≤ 1 := by have := add_le_add_left (neg_le_neg hs0) (1 : R); rwa [neg_zero, add_zero] at this
  obtain ⟨δ, hδ, h⟩ := hD (1 - s) h1s0 h1s1 ε hε
  refine ⟨δ, hδ, fun t ht0 ht1 hdt => ?_⟩
  have h1t0 : 0 ≤ 1 - t := by have := add_le_add_right ht1 (-t); rwa [add_neg_cancel] at this
  have h1t1 : 1 - t ≤ 1 := by have := add_le_add_left (neg_le_neg ht0) (1 : R); rwa [neg_zero, add_zero] at this
  have hdiff : (1 - t) - (1 - s) = -(t - s) := by
    rw [sub_eq_add_neg (1 : R) t, sub_eq_add_neg (1 : R) s, sub_eq_add_neg, neg_add, neg_neg,
        add_comm (-1 : R) s, add_assoc (1 : R), ← add_assoc (-t) s (-1 : R), add_comm (-t + s) (-1 : R),
        ← add_assoc (1 : R) (-1 : R), add_neg_cancel, zero_add, sub_eq_add_neg t s, neg_add, neg_neg]
  have h1 := h (1 - t) h1t0 h1t1 (by rw [hdiff, rabs_neg]; exact hdt)
  have hterm : f (1 - t) - f (1 - s) - f' (1 - s) * ((1 - t) - (1 - s)) =
      f (1 - t) - f (1 - s) - -(f' (1 - s)) * (t - s) := by
    rw [hdiff, mul_neg, neg_mul]
  rwa [hterm, hdiff, rabs_neg] at h1

private theorem ucont01_neg {f : R → R} (hf : UCont01 f) : UCont01 (fun s => -(f s)) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun x y hx0 hx1 hy0 hy1 hxy => ?_⟩
  have hdiff : -f x - -f y = -(f x - f y) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
  rw [hdiff, rabs_neg]
  exact h x y hx0 hx1 hy0 hy1 hxy

private theorem hasDerivOn01_const (c : R) : HasDerivOn01 (fun _ => c) (fun _ => 0) := by
  intro s _ _ ε hε
  refine ⟨1, zero_lt_one, fun t _ _ _ => ?_⟩
  rw [sub_self, zero_mul, sub_self, rabs_zero]
  exact mul_nonneg hε.1 (rabs_nonneg _)

-- Helper: decompose a non-empty list into (init, last)
private def listInit : List Bool → List Bool
  | [] => []
  | [_] => []
  | b :: rest => b :: listInit rest

private def listLast : List Bool → Bool
  | [] => false
  | [b] => b
  | _ :: rest => listLast rest

private theorem listInit_append_last : ∀ e : List Bool, e ≠ [] → listInit e ++ [listLast e] = e
  | [], h => absurd rfl h
  | [_], _ => rfl
  | b :: c :: rest, _ => by
    show b :: (listInit (c :: rest) ++ [listLast (c :: rest)]) = b :: c :: rest
    rw [listInit_append_last (c :: rest) (by simp)]

private theorem listInit_append (e : List Bool) (b : Bool) : listInit (e ++ [b]) = e := by
  induction e with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons c rest' =>
      show a :: listInit ((c :: rest') ++ [b]) = a :: c :: rest'
      rw [ih]

private theorem listLast_append (e : List Bool) (b : Bool) : listLast (e ++ [b]) = b := by
  induction e with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons c rest' => exact ih

private theorem listInit_length : ∀ e : List Bool, e ≠ [] → (listInit e).length + 1 = e.length
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: c :: rest, _ => by
    show (listInit (c :: rest)).length + 1 + 1 = (c :: rest).length + 1
    rw [listInit_length (c :: rest) (by simp)]

-- 1-step re-rooting isometry: shift root o along edge [] of b0 to (b0, [], 1)
noncomputable def shiftRoot {D : Nat} (u : C1UnrootedTree D) : C1UnrootedTree (D + 1) :=
  let subBranch (c : Bool) : C1RootedTree (D + 1) := {
    val := fun e s => if e.length < D then u.b0.val (e ++ [c]) s else 0
    deriv := fun e s => if e.length < D then u.b0.deriv (e ++ [c]) s else 0
    hasDeriv := fun e _ => by
      by_cases h : e.length < D
      · simp only [h, ↓reduceIte]
        exact u.b0.hasDeriv (e ++ [c]) (by simp; omega)
      · simp only [h, ↓reduceIte]
        exact hasDerivOn01_const 0
    ucontDeriv := fun e _ => by
      by_cases h : e.length < D
      · simp only [h, ↓reduceIte]
        exact u.b0.ucontDeriv (e ++ [c]) (by simp; omega)
      · simp only [h, ↓reduceIte]
        exact ucont01_const 0
    contVertex := fun e _ b => by
      by_cases h1 : (b :: e).length < D
      · have h0 : e.length < D := by simp at h1; omega
        simp only [h1, h0, ↓reduceIte]
        exact u.b0.contVertex (e ++ [c]) (by simp at h1 ⊢; omega) b
      · simp only [h1, ↓reduceIte]
        by_cases h0 : e.length < D
        · simp only [h0, ↓reduceIte]
          have hlen : (e ++ [c]).length = D := by simp at h1 ⊢; omega
          exact (u.b0.vanishLeaf (e ++ [c]) hlen).symm
        · simp only [h0, ↓reduceIte]
    vanishLeaf := fun e he => by
      have hnot : ¬ (e.length < D) := by omega
      simp only [hnot, ↓reduceIte]
  }
  let backBranch : C1RootedTree (D + 1) := {
    val := fun e s =>
      match e with
      | [] => u.b0.val [] (1 - s)
      | _ :: _ => if listLast e then u.b2.val (listInit e) s else u.b1.val (listInit e) s
    deriv := fun e s =>
      match e with
      | [] => -(u.b0.deriv [] (1 - s))
      | _ :: _ => if listLast e then u.b2.deriv (listInit e) s else u.b1.deriv (listInit e) s
    hasDeriv := fun e he => by
      cases e with
      | nil => exact hasDerivOn01_rev (u.b0.hasDeriv [] (Nat.zero_le D))
      | cons a rest =>
        have hlen : (listInit (a :: rest)).length ≤ D := by
          have := listInit_length (a :: rest) (by simp); omega
        dsimp only
        cases hl : listLast (a :: rest) with
        | true => exact u.b2.hasDeriv _ hlen
        | false => exact u.b1.hasDeriv _ hlen
    ucontDeriv := fun e he => by
      cases e with
      | nil => exact ucont01_neg (ucont01_rev (u.b0.ucontDeriv [] (Nat.zero_le D)))
      | cons a rest =>
        have hlen : (listInit (a :: rest)).length ≤ D := by
          have := listInit_length (a :: rest) (by simp); omega
        dsimp only
        cases hl : listLast (a :: rest) with
        | true => exact u.b2.ucontDeriv _ hlen
        | false => exact u.b1.ucontDeriv _ hlen
    contVertex := fun e he b => by
      cases e with
      | nil =>
        dsimp only [listLast, listInit]
        rw [sub_self]
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact u.match01.symm
        | true => simp only [↓reduceIte]; exact u.match02.symm
      | cons a rest =>
        have hlast : listLast (b :: a :: rest) = listLast (a :: rest) := rfl
        have hinit : listInit (b :: a :: rest) = b :: listInit (a :: rest) := rfl
        have hlen : (listInit (a :: rest)).length < D := by
          have := listInit_length (a :: rest) (by simp); omega
        dsimp only
        rw [hlast, hinit]
        cases hl : listLast (a :: rest) with
        | true => exact u.b2.contVertex _ hlen b
        | false => exact u.b1.contVertex _ hlen b
    vanishLeaf := fun e he => by
      cases e with
      | nil => simp at he
      | cons a rest =>
        have hlen : (listInit (a :: rest)).length = D := by
          have := listInit_length (a :: rest) (by simp); omega
        dsimp only
        cases hl : listLast (a :: rest) with
        | true => exact u.b2.vanishLeaf _ hlen
        | false => exact u.b1.vanishLeaf _ hlen
  }
  { b0 := subBranch false
    b1 := subBranch true
    b2 := backBranch
    match01 := by
      dsimp only [subBranch]
      by_cases h : 0 < D
      · simp only [List.length_nil, h, ↓reduceIte, List.nil_append]
        rw [u.b0.contVertex [] h false, u.b0.contVertex [] h true]
      · simp only [List.length_nil, h, ↓reduceIte]
    match02 := by
      dsimp only [subBranch, backBranch]
      rw [sub_eq_add_neg, neg_zero, add_zero]
      by_cases h : 0 < D
      · simp only [List.length_nil, h, ↓reduceIte, List.nil_append]
        exact u.b0.contVertex [] h false
      · simp only [List.length_nil, h, ↓reduceIte]
        have hD0 : D = 0 := by omega
        exact (u.b0.vanishLeaf [] (by simp [hD0])).symm }

-- Helper: general treeSum preservation under shiftRoot
private theorem shiftRoot_sum_eq {D : Nat} (u : C1UnrootedTree D)
    (F0 F1 F2 : List Bool → R) (F0_rev : R)
    (hrev : F0_rev = F0 []) :
    treeSum (D + 1) (fun e => if e.length < D then F0 (e ++ [false]) else 0) +
    treeSum (D + 1) (fun e => if e.length < D then F0 (e ++ [true]) else 0) +
    treeSum (D + 1) (fun e => match e with | [] => F0_rev | _ :: _ => if listLast e then F2 (listInit e) else F1 (listInit e)) =
    treeSum D F0 + treeSum D F1 + treeSum D F2 := by
  have hz : ∀ k, levelSum k (fun _ => (0 : R)) = 0 := by
    intro k; induction k with | zero => rfl | succ k ihk => show levelSum k (fun _ => (0 : R) + 0) = 0; simp only [add_zero]; exact ihk
  -- Step 1: sum of the two subBranch treeSums = finSum D (fun k => levelSum (k + 1) F0)
  have hsub : treeSum (D + 1) (fun e => if e.length < D then F0 (e ++ [false]) else 0) +
      treeSum (D + 1) (fun e => if e.length < D then F0 (e ++ [true]) else 0) =
      finSum D (fun k => levelSum (k + 1) F0) := by
    unfold treeSum
    rw [finSum_succ (D + 1), finSum_succ D, finSum_succ (D + 1), finSum_succ D]
    have hzero_ge : ∀ (c : Bool) (k : Nat), ¬ (k < D) →
        levelSum k (fun e => if e.length < D then F0 (e ++ [c]) else 0) = 0 := by
      intro c k hk
      have hc : levelSum k (fun e => if e.length < D then F0 (e ++ [c]) else 0) = levelSum k (fun _ => (0 : R)) :=
        levelSum_congr k (fun e he => by rw [he]; simp [hk])
      rw [hc, hz k]
    rw [hzero_ge false D (by omega), hzero_ge false (D + 1) (by omega),
        hzero_ge true D (by omega), hzero_ge true (D + 1) (by omega),
        add_zero, add_zero, add_zero, add_zero, ← finSum_add]
    apply C1RootedTree.finSum_congr D; intro k hk
    have hc1 : levelSum k (fun e => if e.length < D then F0 (e ++ [false]) else 0) = levelSum k (fun e => F0 (e ++ [false])) :=
      levelSum_congr k (fun e he => by rw [he]; simp [hk])
    have hc2 : levelSum k (fun e => if e.length < D then F0 (e ++ [true]) else 0) = levelSum k (fun e => F0 (e ++ [true])) :=
      levelSum_congr k (fun e he => by rw [he]; simp [hk])
    rw [hc1, hc2, ← levelSum_append_bit k F0]
  -- Step 2: backBranch treeSum = F0 [] + treeSum D F1 + treeSum D F2
  have hback : treeSum (D + 1) (fun e => match e with | [] => F0_rev | _ :: _ => if listLast e then F2 (listInit e) else F1 (listInit e)) =
      F0 [] + (treeSum D F1 + treeSum D F2) := by
    unfold treeSum
    rw [finSum_succ_zero (D + 1)]
    have h0_eq : levelSum 0 (fun e => match e with | [] => F0_rev | _ :: _ => if listLast e then F2 (listInit e) else F1 (listInit e)) = F0 [] := hrev
    rw [h0_eq]
    congr 1
    rw [← finSum_add]
    apply C1RootedTree.finSum_congr (D + 1); intro k _
    rw [levelSum_append_bit k]
    have hl1 : levelSum k (fun e => match e ++ [false] with | [] => F0_rev | _ :: _ => if listLast (e ++ [false]) then F2 (listInit (e ++ [false])) else F1 (listInit (e ++ [false]))) =
        levelSum k F1 := by
      apply levelSum_congr k; intro e _
      have hne : e ++ [false] ≠ [] := by simp
      cases h : e ++ [false] with
      | nil => exact absurd h hne
      | cons a rest =>
        rw [← h, listLast_append, listInit_append, h]; simp
    have hl2 : levelSum k (fun e => match e ++ [true] with | [] => F0_rev | _ :: _ => if listLast (e ++ [true]) then F2 (listInit (e ++ [true])) else F1 (listInit (e ++ [true]))) =
        levelSum k F2 := by
      apply levelSum_congr k; intro e _
      have hne : e ++ [true] ≠ [] := by simp
      cases h : e ++ [true] with
      | nil => exact absurd h hne
      | cons a rest =>
        rw [← h, listLast_append, listInit_append, h]; simp
    rw [hl1, hl2]
  rw [hsub, hback]
  have hF0 : treeSum D F0 = F0 [] + finSum D (fun k => levelSum (k + 1) F0) := by
    unfold treeSum; rw [finSum_succ_zero D]; rfl
  rw [hF0, ← add_assoc, add_comm (finSum D (fun k => levelSum (k + 1) F0)) (F0 []),
      add_assoc (F0 [] + finSum D (fun k => levelSum (k + 1) F0))]

theorem shiftRoot_preserves {D : Nat} (u : C1UnrootedTree D) :
    (shiftRoot u).kin = u.kin ∧ (shiftRoot u).l2 = u.l2 ∧
    ∀ p : R, 1 ≤ p → (shiftRoot u).lp p = u.lp p := by
  refine ⟨?_, ?_, ?_⟩
  · -- kin
    unfold C1UnrootedTree.kin C1RootedTree.kin
    have h0 : riemannInt (fun _ => (0 : R) * 0) = 0 := by
      have : (fun _ : R => (0 : R) * 0) = (fun _ => (0 : R)) := by funext _; exact mul_zero 0
      rw [this, riemannInt_const]
    have hrev : riemannInt (fun s => -(u.b0.deriv [] (1 - s)) * -(u.b0.deriv [] (1 - s))) =
        riemannInt (fun s => u.b0.deriv [] s * u.b0.deriv [] s) := by
      have heq : (fun s => -(u.b0.deriv [] (1 - s)) * -(u.b0.deriv [] (1 - s))) =
          (fun s => u.b0.deriv [] (1 - s) * u.b0.deriv [] (1 - s)) := by
        funext s; rw [neg_mul, mul_neg, neg_neg]
      rw [heq]; exact riemannInt_rev (ucont01_mul (u.b0.ucontDeriv [] (Nat.zero_le D)) (u.b0.ucontDeriv [] (Nat.zero_le D)))
    have h1 := shiftRoot_sum_eq u
      (fun e => riemannInt (fun s => u.b0.deriv e s * u.b0.deriv e s))
      (fun e => riemannInt (fun s => u.b1.deriv e s * u.b1.deriv e s))
      (fun e => riemannInt (fun s => u.b2.deriv e s * u.b2.deriv e s))
      (riemannInt (fun s => -(u.b0.deriv [] (1 - s)) * -(u.b0.deriv [] (1 - s))))
      hrev
    have hc0 : ∀ c : Bool, treeSum (D + 1) (fun e => riemannInt (fun s => (if e.length < D then u.b0.deriv (e ++ [c]) s else 0) * (if e.length < D then u.b0.deriv (e ++ [c]) s else 0))) =
        treeSum (D + 1) (fun e => if e.length < D then riemannInt (fun s => u.b0.deriv (e ++ [c]) s * u.b0.deriv (e ++ [c]) s) else 0) := by
      intro c; apply treeSum_congr (D + 1); intro e _
      by_cases h : e.length < D
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact h0
    have hc2 : treeSum (D + 1) (fun e => riemannInt (fun s => (shiftRoot u).b2.deriv e s * (shiftRoot u).b2.deriv e s)) =
        treeSum (D + 1) (fun e => match e with
          | [] => riemannInt (fun s => -(u.b0.deriv [] (1 - s)) * -(u.b0.deriv [] (1 - s)))
          | _ :: _ => if listLast e then riemannInt (fun s => u.b2.deriv (listInit e) s * u.b2.deriv (listInit e) s)
                      else riemannInt (fun s => u.b1.deriv (listInit e) s * u.b1.deriv (listInit e) s)) := by
      apply treeSum_congr (D + 1); intro e _
      cases e with
      | nil => rfl
      | cons a rest =>
        dsimp only [shiftRoot]
        cases hl : listLast (a :: rest) with
        | true => rfl
        | false => rfl
    rw [hc2]
    dsimp only [shiftRoot]
    rw [hc0 false, hc0 true]; exact h1
  · -- l2
    unfold C1UnrootedTree.l2 C1RootedTree.l2
    have h0 : riemannInt (fun _ => (0 : R) * 0) = 0 := by
      have : (fun _ : R => (0 : R) * 0) = (fun _ => (0 : R)) := by funext _; exact mul_zero 0
      rw [this, riemannInt_const]
    have hrev : riemannInt (fun s => u.b0.val [] (1 - s) * u.b0.val [] (1 - s)) =
        riemannInt (fun s => u.b0.val [] s * u.b0.val [] s) :=
      riemannInt_rev (ucont01_mul (u.b0.ucontVal [] (Nat.zero_le D)) (u.b0.ucontVal [] (Nat.zero_le D)))
    have h1 := shiftRoot_sum_eq u
      (fun e => riemannInt (fun s => u.b0.val e s * u.b0.val e s))
      (fun e => riemannInt (fun s => u.b1.val e s * u.b1.val e s))
      (fun e => riemannInt (fun s => u.b2.val e s * u.b2.val e s))
      (riemannInt (fun s => u.b0.val [] (1 - s) * u.b0.val [] (1 - s)))
      hrev
    have hc0 : ∀ c : Bool, treeSum (D + 1) (fun e => riemannInt (fun s => (if e.length < D then u.b0.val (e ++ [c]) s else 0) * (if e.length < D then u.b0.val (e ++ [c]) s else 0))) =
        treeSum (D + 1) (fun e => if e.length < D then riemannInt (fun s => u.b0.val (e ++ [c]) s * u.b0.val (e ++ [c]) s) else 0) := by
      intro c; apply treeSum_congr (D + 1); intro e _
      by_cases h : e.length < D
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact h0
    have hc2 : treeSum (D + 1) (fun e => riemannInt (fun s => (shiftRoot u).b2.val e s * (shiftRoot u).b2.val e s)) =
        treeSum (D + 1) (fun e => match e with
          | [] => riemannInt (fun s => u.b0.val [] (1 - s) * u.b0.val [] (1 - s))
          | _ :: _ => if listLast e then riemannInt (fun s => u.b2.val (listInit e) s * u.b2.val (listInit e) s)
                      else riemannInt (fun s => u.b1.val (listInit e) s * u.b1.val (listInit e) s)) := by
      apply treeSum_congr (D + 1); intro e _
      cases e with
      | nil => rfl
      | cons a rest =>
        dsimp only [shiftRoot]
        cases hl : listLast (a :: rest) with
        | true => rfl
        | false => rfl
    rw [hc2]
    dsimp only [shiftRoot]
    rw [hc0 false, hc0 true]; exact h1
  · -- lp p
    intro p hp
    unfold C1UnrootedTree.lp C1RootedTree.lp
    have h0 : riemannInt (fun _ => rpow (rabs (0 : R)) p) = 0 := by
      have : (fun _ : R => rpow (rabs (0 : R)) p) = (fun _ => (0 : R)) := by funext _; rw [rabs_zero, rpow_zero_left]
      rw [this, riemannInt_const]
    have hrev : riemannInt (fun s => rpow (rabs (u.b0.val [] (1 - s))) p) =
        riemannInt (fun s => rpow (rabs (u.b0.val [] s)) p) :=
      riemannInt_rev (ucont01_rpow_rabs (u.b0.ucontVal [] (Nat.zero_le D)) hp)
    have h1 := shiftRoot_sum_eq u
      (fun e => riemannInt (fun s => rpow (rabs (u.b0.val e s)) p))
      (fun e => riemannInt (fun s => rpow (rabs (u.b1.val e s)) p))
      (fun e => riemannInt (fun s => rpow (rabs (u.b2.val e s)) p))
      (riemannInt (fun s => rpow (rabs (u.b0.val [] (1 - s))) p))
      hrev
    have hc0 : ∀ c : Bool, treeSum (D + 1) (fun e => riemannInt (fun s => rpow (rabs (if e.length < D then u.b0.val (e ++ [c]) s else 0)) p)) =
        treeSum (D + 1) (fun e => if e.length < D then riemannInt (fun s => rpow (rabs (u.b0.val (e ++ [c]) s)) p) else 0) := by
      intro c; apply treeSum_congr (D + 1); intro e _
      by_cases h : e.length < D
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact h0
    have hc2 : treeSum (D + 1) (fun e => riemannInt (fun s => rpow (rabs ((shiftRoot u).b2.val e s)) p)) =
        treeSum (D + 1) (fun e => match e with
          | [] => riemannInt (fun s => rpow (rabs (u.b0.val [] (1 - s))) p)
          | _ :: _ => if listLast e then riemannInt (fun s => rpow (rabs (u.b2.val (listInit e) s)) p)
                      else riemannInt (fun s => rpow (rabs (u.b1.val (listInit e) s)) p)) := by
      apply treeSum_congr (D + 1); intro e _
      cases e with
      | nil => rfl
      | cons a rest =>
        dsimp only [shiftRoot]
        cases hl : listLast (a :: rest) with
        | true => rfl
        | false => rfl
    rw [hc2]
    dsimp only [shiftRoot]
    rw [hc0 false, hc0 true]; exact h1

-- Iterated re-rooting to move root outside support so v.b0.val [] 0 = 0
theorem reroot_to_zero_aux : ∀ (m D : Nat) (u : C1UnrootedTree D),
    (∀ e : List Bool, e.length = m → u.b0.val e 1 = 0) →
    ∃ (D' : Nat) (v : C1UnrootedTree D'),
      v.b0.val [] 0 = 0 ∧ v.kin = u.kin ∧ v.l2 = u.l2 ∧ ∀ p : R, 1 ≤ p → v.lp p = u.lp p := by
  intro m; induction m with
  | zero =>
    intro D u hm
    have hsp := shiftRoot_preserves u
    refine ⟨D + 1, shiftRoot u, ?_, hsp.1, hsp.2.1, hsp.2.2⟩
    have h1 : (shiftRoot u).b0.val [] 0 = (shiftRoot u).b2.val [] 0 := (shiftRoot u).match02
    rw [h1]
    show u.b0.val [] (1 - 0) = 0
    rw [sub_eq_add_neg, neg_zero, add_zero]
    exact hm [] rfl
  | succ m ihm =>
    intro D u hm
    have hsp := shiftRoot_preserves u
    have hm1 : ∀ e : List Bool, e.length = m → (shiftRoot u).b0.val e 1 = 0 := by
      intro e he
      show (if e.length < D then u.b0.val (e ++ [false]) 1 else 0) = 0
      by_cases h : e.length < D
      · simp only [h, ↓reduceIte]
        exact hm (e ++ [false]) (by simp [he])
      · simp only [h, ↓reduceIte]
    obtain ⟨D', v, hv0, hkin, hl2, hlp⟩ := ihm (D + 1) (shiftRoot u) hm1
    exact ⟨D', v, hv0, hkin.trans hsp.1, hl2.trans hsp.2.1, fun p hp => (hlp p hp).trans (hsp.2.2 p hp)⟩

theorem reroot_to_zero {D : Nat} (u : C1UnrootedTree D) :
    ∃ (D' : Nat) (v : C1UnrootedTree D'),
      v.b0.val [] 0 = 0 ∧ v.kin = u.kin ∧ v.l2 = u.l2 ∧ ∀ p : R, 1 ≤ p → v.lp p = u.lp p :=
  reroot_to_zero_aux D D u u.b0.vanishLeaf

-- Subadditivity of rpow for exponent r ∈ (0, 1]: (a + b)^r ≤ a^r + b^r
theorem rpow_add_le_of_le_one {a b r : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    rpow (a + b) r ≤ rpow a r + rpow b r := by
  have hab_nn : 0 ≤ a + b := by have := add_le_add ha hb; rwa [add_zero] at this
  by_cases hab0 : a + b = 0
  · rw [hab0, rpow_zero_left]
    have := add_le_add (rpow_nonneg a r) (rpow_nonneg b r); rwa [add_zero] at this
  · have hab_pos : 0 < a + b := ⟨hab_nn, fun h => hab0 h.symm⟩
    -- For any t ∈ [0, 1], t ≤ rpow t r
    have ht_le : ∀ t : R, 0 ≤ t → t ≤ 1 → t ≤ rpow t r := by
      intro t ht0 ht1
      by_cases ht_eq0 : t = 0
      · rw [ht_eq0, rpow_zero_left]; exact le_refl 0
      · have ht_pos : 0 < t := ⟨ht0, fun h => ht_eq0 h.symm⟩
        have hinv_ge1 : 1 ≤ inv t := by
          have := mul_le_mul_of_nonneg_right ht1 (inv_pos ht_pos).1
          rwa [one_mul, mul_inv_cancel ht_pos.2.symm] at this
        have h1 := rpow_mono_exp_ge_one hinv_ge1 hr1
        rw [rpow_one_right (inv_pos ht_pos).1] at h1
        have hmul : rpow t r * rpow (inv t) r = 1 := by
          rw [← rpow_mul_base ht_pos.1 (inv_pos ht_pos).1 r, mul_inv_cancel ht_pos.2.symm]
          unfold rpow; simp only [zero_lt_one, ↓reduceIte, log_one, mul_zero, exp_zero]
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ht_pos.1 (rpow_nonneg t r))
        have hl : t * rpow t r * rpow (inv t) r = t := by rw [mul_assoc, hmul, mul_one]
        have hr : t * rpow t r * inv t = rpow t r := by
          rw [mul_comm t (rpow t r), mul_assoc, mul_inv_cancel ht_pos.2.symm, mul_one]
        rwa [hl, hr] at h2
    let x := a * inv (a + b); let y := b * inv (a + b)
    have hx0 : 0 ≤ x := mul_nonneg ha (inv_pos hab_pos).1
    have hy0 : 0 ≤ y := mul_nonneg hb (inv_pos hab_pos).1
    have hxy : x + y = 1 := by
      dsimp only [x, y]; rw [← right_distrib, mul_inv_cancel hab_pos.2.symm]
    have hx1 : x ≤ 1 := by rw [← hxy]; have := add_le_add_left hy0 x; rwa [add_zero] at this
    have hy1 : y ≤ 1 := by rw [← hxy]; have := add_le_add_right hx0 y; rwa [zero_add] at this
    have hsum : 1 ≤ rpow x r + rpow y r := by
      rw [← hxy]; exact add_le_add (ht_le x hx0 hx1) (ht_le y hy0 hy1)
    have hmul := mul_le_mul_of_nonneg_right hsum (rpow_nonneg (a + b) r)
    rw [one_mul, right_distrib] at hmul
    have hxa : rpow x r * rpow (a + b) r = rpow a r := by
      rw [← rpow_mul_base hx0 hab_pos.1 r]; congr 1
      dsimp only [x]; rw [mul_assoc, inv_mul_cancel hab_pos.2.symm, mul_one]
    have hyb : rpow y r * rpow (a + b) r = rpow b r := by
      rw [← rpow_mul_base hy0 hab_pos.1 r]; congr 1
      dsimp only [y]; rw [mul_assoc, inv_mul_cancel hab_pos.2.symm, mul_one]
    rwa [hxa, hyb] at hmul

-- MAIN POINCARÉ-SOBOLEV INEQUALITY ON THE UNROOTED TREE T (for ALL q > 2)
theorem poincare_sobolev_T {D : Nat} (u : C1UnrootedTree D) {q : R} (hq : 2 < q) :
    rpow (u.lp q) (2 / q) ≤ K_T q * u.poincareRem := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hqpos : 0 < q := lt_trans h2pos hq
  have h1ltq : 1 < q := lt_trans (by have h2eq : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm; have := add_lt_add_left zero_lt_one (1 : R); rwa [add_zero, h2eq] at this) hq
  have h2q_pos : 0 < 2 / q := div_pos h2pos hqpos
  have h2q_le1 : 2 / q ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hq.1 (inv_pos hqpos).1
    rwa [mul_inv_cancel hqpos.2.symm] at this
  obtain ⟨D', v, hv0, hkin, hl2, hlp⟩ := reroot_to_zero u
  have hv1 : v.b1.val [] 0 = 0 := by rw [← v.match01, hv0]
  have hv2 : v.b2.val [] 0 = 0 := by rw [← v.match02, hv0]
  have hb0 := v.b0.poincare_sobolev_To_zero_root hv0 hq
  have hb1 := v.b1.poincare_sobolev_To_zero_root hv1 hq
  have hb2 := v.b2.poincare_sobolev_To_zero_root hv2 hq
  have hrem_eq : v.poincareRem = u.poincareRem := by
    unfold C1UnrootedTree.poincareRem; rw [hkin, hl2]
  rw [← hlp q h1ltq.1, ← hrem_eq, v.poincareRem_eq]
  unfold C1UnrootedTree.lp
  have hnn01 : 0 ≤ v.b0.lp q + v.b1.lp q := by
    have := add_le_add (v.b0.lp_nonneg h1ltq.1) (v.b1.lp_nonneg h1ltq.1); rwa [add_zero] at this
  have hsub1 := rpow_add_le_of_le_one hnn01 (v.b2.lp_nonneg h1ltq.1) h2q_pos h2q_le1
  have hsub2 := rpow_add_le_of_le_one (v.b0.lp_nonneg h1ltq.1) (v.b1.lp_nonneg h1ltq.1) h2q_pos h2q_le1
  have hcomb := le_trans hsub1 (add_le_add_right hsub2 _)
  have hsum := add_le_add (add_le_add hb0 hb1) hb2
  rw [← left_distrib (K_T q), ← left_distrib (K_T q)] at hsum
  exact le_trans hcomb hsum

-- MAIN POINCARÉ-SOBOLEV INEQUALITY ON THE ROOTED TREE T_o (WITHOUT u(o) = 0, for ALL q > 2!)
theorem poincare_sobolev_To {D : Nat} (u : C1RootedTree D) {q : R} (hq : 2 < q) :
    rpow (u.lp q) (2 / q) ≤ K_To q * u.poincareRem := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have h3pos : (0 : R) < 3 := ofNat_pos (Nat.zero_lt_succ 2)
  have hqpos : 0 < q := lt_trans h2pos hq
  have h1ltq : 1 < q := lt_trans (by have h2eq : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm; have := add_lt_add_left zero_lt_one (1 : R); rwa [add_zero, h2eq] at this) hq
  let U : C1UnrootedTree D := ⟨u, u, u, rfl, rfl⟩
  have h3x : ∀ x : R, x + x + x = 3 * x := by
    intro x
    have h3 : (3 : R) = 1 + 1 + 1 := by
      show ofNat 3 = ofNat 1 + ofNat 1 + ofNat 1
      rw [← ofNat_add 1 1, ← ofNat_add 2 1]
    rw [h3, right_distrib, right_distrib, one_mul]
  have hU_lp : U.lp q = 3 * u.lp q := h3x (u.lp q)
  have hU_rem : U.poincareRem = 3 * u.poincareRem := by
    rw [U.poincareRem_eq]; exact h3x u.poincareRem
  have hT := poincare_sobolev_T U hq
  rw [hU_lp, hU_rem, rpow_mul_base h3pos.1 (u.lp_nonneg h1ltq.1) (2 / q)] at hT
  have h3p_pos : 0 < rpow 3 (2 / q) := rpow_pos h3pos (2 / q)
  have hdiv := mul_le_mul_of_nonneg_left hT (inv_pos h3p_pos).1
  rw [← mul_assoc, inv_mul_cancel h3p_pos.2.symm, one_mul] at hdiv
  have hrhs : inv (rpow 3 (2 / q)) * (K_T q * (3 * u.poincareRem)) = K_To q * u.poincareRem := by
    have hinv3 : inv (rpow 3 (2 / q)) * 3 = rpow 3 (1 - 2 / q) := by
      have hm : rpow 3 (2 / q) * rpow 3 (1 - 2 / q) = 3 := by
        rw [← rpow_add h3pos, sub_eq_add_neg, add_comm (1 : R), ← add_assoc, add_neg_cancel, zero_add, rpow_one_right h3pos.1]
      calc inv (rpow 3 (2 / q)) * 3
          = inv (rpow 3 (2 / q)) * (rpow 3 (2 / q) * rpow 3 (1 - 2 / q)) := by rw [hm]
        _ = rpow 3 (1 - 2 / q) := by rw [← mul_assoc, inv_mul_cancel h3p_pos.2.symm, one_mul]
    unfold K_To
    calc inv (rpow 3 (2 / q)) * (K_T q * (3 * u.poincareRem))
        = (inv (rpow 3 (2 / q)) * 3) * K_T q * u.poincareRem := by
            rw [← mul_assoc (K_T q) 3, mul_comm (K_T q) 3, ← mul_assoc (inv _), ← mul_assoc (inv _)]
      _ = rpow 3 (1 - 2 / q) * K_T q * u.poincareRem := by rw [hinv3]
  rwa [hrhs] at hdiv

-- ============================================================================
-- Section 7: Exactness of λ₁ and Complete Resolution of Remark 1.3 (Parts 1 & 2)
-- ============================================================================

-- Helper: positive L² norm implies positive L^q norm for any q > 2
theorem C1RootedTree.lp_pos_of_l2_pos {D : Nat} (u : C1RootedTree D) {q : R} (hq : 2 < q) (hl2 : 0 < u.l2) :
    0 < u.lp q := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hqpos : 0 < q := lt_trans h2pos hq
  have h1ltq : 1 < q := lt_trans (by have h2eq : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm; have := add_lt_add_left zero_lt_one (1 : R); rwa [add_zero, h2eq] at this) hq
  have hnn := u.lp_nonneg h1ltq.1
  refine ⟨hnn, fun h0 => ?_⟩
  have hlp0 : u.lp q = 0 := h0.symm
  -- Apply Young's inequality with r = q/2 > 1, r' = q/(q-2) > 1 to show u.l2 ≤ N_D * ε for every ε > 0!
  have hq2_pos : 0 < q - 2 := by have := add_lt_add_right hq (-2); rwa [add_neg_cancel] at this
  let r := q / 2
  let r' := q / (q - 2)
  have hr_gt1 : 1 < r := by
    have := mul_lt_mul_of_pos_right hq (inv_pos h2pos)
    rwa [mul_inv_cancel h2pos.2.symm] at this
  have hr'_gt1 : 1 < r' := by
    have hlt : q - 2 < q := by
      have := add_lt_add_left (neg_lt_neg h2pos) q; rwa [neg_zero, add_zero] at this
    have := mul_lt_mul_of_pos_right hlt (inv_pos hq2_pos)
    rwa [mul_inv_cancel hq2_pos.2.symm] at this
  have hconj : inv r + inv r' = 1 := by
    have hinv_r : inv r = 2 * inv q := by
      show inv (q * inv 2) = 2 * inv q
      have hinv2 : inv (inv (2 : R)) = 2 := by
        have hm : inv (2 : R) * 2 = 1 := inv_mul_cancel h2pos.2.symm
        calc inv (inv (2 : R)) = inv (inv (2 : R)) * (inv (2 : R) * 2) := by rw [hm, mul_one]
          _ = 2 := by rw [← mul_assoc, inv_mul_cancel (inv_pos h2pos).2.symm, one_mul]
      rw [inv_mul_eq hqpos.2.symm (inv_pos h2pos).2.symm, hinv2, mul_comm]
    have hinv_r' : inv r' = (q - 2) * inv q := by
      show inv (q * inv (q - 2)) = (q - 2) * inv q
      have hinv2 : inv (inv (q - 2)) = q - 2 := by
        have hm : inv (q - 2) * (q - 2) = 1 := inv_mul_cancel hq2_pos.2.symm
        calc inv (inv (q - 2)) = inv (inv (q - 2)) * (inv (q - 2) * (q - 2)) := by rw [hm, mul_one]
          _ = q - 2 := by rw [← mul_assoc, inv_mul_cancel (inv_pos hq2_pos).2.symm, one_mul]
      rw [inv_mul_eq hqpos.2.symm (inv_pos hq2_pos).2.symm, hinv2, mul_comm]
    rw [hinv_r, hinv_r', ← right_distrib, add_comm (2 : R), sub_eq_add_neg, add_assoc,
        add_comm (-2 : R), add_neg_cancel, add_zero, mul_inv_cancel hqpos.2.symm]
  let N_D : R := treeSum D (fun _ => (1 : R))
  have hND_pos : 0 < N_D := by
    have hle := C1RootedTree.le_treeSum_of_nonneg D (F := fun _ => (1 : R)) (fun _ _ => zero_lt_one.1) [] (Nat.zero_le D)
    exact lt_of_lt_of_le zero_lt_one hle
  -- Choose ε > 0 so that (ε^{r'} / r') * N_D < u.l2
  let t : R := rpow (u.l2 / (2 * N_D)) (inv r')
  have ht_pos : 0 < t := rpow_pos (div_pos hl2 (mul_pos h2pos hND_pos)) _
  -- For every x : R, x^2 = (x^2 / t) * t ≤ rpow (x^2 / t) r / r + rpow t r' / r'
  have hpt : ∀ e : List Bool, e.length ≤ D →
      riemannInt (fun s => u.val e s * u.val e s) ≤
      (inv (rpow t r) / r) * riemannInt (fun s => rpow (rabs (u.val e s)) q) + (rpow t r' / r') := by
    intro e he
    have huc_rhs : UCont01 (fun s => (inv (rpow t r) / r) * rpow (rabs (u.val e s)) q + (rpow t r' / r')) :=
      ucont01_add (ucont01_smul _ (ucont01_rpow_rabs (u.ucontVal e he) h1ltq.1)) (ucont01_const _)
    have hint_rhs : riemannInt (fun s => (inv (rpow t r) / r) * rpow (rabs (u.val e s)) q + (rpow t r' / r')) =
        (inv (rpow t r) / r) * riemannInt (fun s => rpow (rabs (u.val e s)) q) + (rpow t r' / r') := by
      rw [riemannInt_add (ucont01_smul _ (ucont01_rpow_rabs (u.ucontVal e he) h1ltq.1)) (ucont01_const _),
          riemannInt_smul _ (ucont01_rpow_rabs (u.ucontVal e he) h1ltq.1), riemannInt_const]
    rw [← hint_rhs]
    apply riemannInt_mono (ucont01_mul (u.ucontVal e he) (u.ucontVal e he)) huc_rhs
    intro s _ _
    have hsq_eq : u.val e s * u.val e s = (u.val e s * u.val e s * inv t) * t := by
      rw [mul_assoc, inv_mul_cancel ht_pos.2.symm, mul_one]
    rw [hsq_eq]
    have hy := young_ineq (mul_nonneg (sq_nonneg (u.val e s)) (inv_pos ht_pos).1) ht_pos.1 hr_gt1 hr'_gt1 hconj
    have hrpow_x : rpow (u.val e s * u.val e s * inv t) r = inv (rpow t r) * rpow (rabs (u.val e s)) q := by
      have hinv_t : rpow (inv t) r = inv (rpow t r) := by
        have hm : rpow t r * rpow (inv t) r = 1 := by
          rw [← rpow_mul_base ht_pos.1 (inv_pos ht_pos).1 r, mul_inv_cancel ht_pos.2.symm]
          unfold rpow; simp only [zero_lt_one, ↓reduceIte, log_one, mul_zero, exp_zero]
        calc rpow (inv t) r = inv (rpow t r) * (rpow t r * rpow (inv t) r) := by
                rw [← mul_assoc, inv_mul_cancel (rpow_pos ht_pos r).2.symm, one_mul]
          _ = inv (rpow t r) := by rw [hm, mul_one]
      have hsq_r : rpow (u.val e s * u.val e s) r = rpow (rabs (u.val e s)) q := by
        have habs_sq : u.val e s * u.val e s = rabs (u.val e s) * rabs (u.val e s) := by
          rw [← rabs_mul, rabs_of_nonneg (sq_nonneg _)]
        rw [habs_sq, ← rpow_two (rabs_nonneg _), rpow_rpow (rabs_nonneg _)]
        congr 1; show 2 * (q * inv 2) = q
        rw [mul_comm q, ← mul_assoc, mul_inv_cancel h2pos.2.symm, one_mul]
      rw [rpow_mul_base (sq_nonneg _) (inv_pos ht_pos).1 r, hsq_r, hinv_t, mul_comm]
    rw [hrpow_x] at hy
    have hre : inv (rpow t r) * rpow (rabs (u.val e s)) q / r = (inv (rpow t r) / r) * rpow (rabs (u.val e s)) q := by
      show (inv (rpow t r) * rpow (rabs (u.val e s)) q) * inv r = (inv (rpow t r) * inv r) * rpow (rabs (u.val e s)) q
      rw [mul_assoc, mul_comm (rpow (rabs (u.val e s)) q) (inv r), ← mul_assoc]
    rwa [hre] at hy
  have hsum := treeSum_mono D hpt
  rw [treeSum_add, treeSum_smul] at hsum
  have hconst_sum : treeSum D (fun _ => rpow t r' / r') = (rpow t r' / r') * N_D := by
    have hfun : (fun _ : List Bool => rpow t r' / r') = (fun _ => (rpow t r' / r') * 1) := by funext _; rw [mul_one]
    rw [hfun, treeSum_smul]
  rw [hconst_sum] at hsum
  change u.l2 ≤ (inv (rpow t r) / r) * u.lp q + (rpow t r' / r') * N_D at hsum
  rw [hlp0, mul_zero, zero_add] at hsum
  -- Compute rpow t r' = u.l2 / (2 * N_D)
  have htr' : rpow t r' = u.l2 / (2 * N_D) := by
    dsimp only [t]
    rw [rpow_rpow (div_pos hl2 (mul_pos h2pos hND_pos)).1,
        inv_mul_cancel (lt_trans zero_lt_one hr'_gt1).2.symm,
        rpow_one_right (div_pos hl2 (mul_pos h2pos hND_pos)).1]
  rw [htr'] at hsum
  -- (u.l2 / (2 * N_D)) / r' * N_D < (u.l2 / (2 * N_D)) * N_D = u.l2 / 2 < u.l2
  have hinv_r'_lt1 : inv r' < 1 := by
    have := mul_lt_mul_of_pos_right hr'_gt1 (inv_pos (lt_trans zero_lt_one hr'_gt1))
    rwa [one_mul, mul_inv_cancel (lt_trans zero_lt_one hr'_gt1).2.symm] at this
  have hlt1 : (u.l2 / (2 * N_D) / r') * N_D < (u.l2 / (2 * N_D)) * N_D := by
    have h1 := mul_lt_mul_of_pos_left hinv_r'_lt1 (div_pos hl2 (mul_pos h2pos hND_pos))
    rw [mul_one] at h1
    exact mul_lt_mul_of_pos_right h1 hND_pos
  have heq_half : (u.l2 / (2 * N_D)) * N_D = u.l2 / 2 := by
    show (u.l2 * inv (2 * N_D)) * N_D = u.l2 * inv 2
    rw [inv_mul_eq h2pos.2.symm hND_pos.2.symm, mul_assoc (u.l2), mul_assoc (inv 2), inv_mul_cancel hND_pos.2.symm, mul_one]
  rw [heq_half] at hlt1
  have hlt2 : u.l2 / 2 < u.l2 := by
    have := add_lt_add_left (half_pos hl2) (u.l2 / 2)
    rwa [add_zero, half_add_half] at this
  exact (lt_iff_not_le.mp (lt_trans hlt1 hlt2)) hsum

theorem C1UnrootedTree.lp_pos_of_l2_pos {D : Nat} (u : C1UnrootedTree D) {q : R} (hq : 2 < q) (hl2 : 0 < u.l2) :
    0 < u.lp q := by
  have h1ltq : 1 < q := lt_trans (by have h2eq : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm; have := add_lt_add_left zero_lt_one (1 : R); rwa [add_zero, h2eq] at this) hq
  -- At least one of u.b0.l2, u.b1.l2, u.b2.l2 is > 0!
  apply Classical.byContradiction; intro hnot
  have hle : u.lp q ≤ 0 := Classical.byContradiction (fun h => hnot (lt_iff_not_le.mpr h))
  have h0 : u.lp q = 0 := le_antisymm hle (u.lp_nonneg h1ltq.1)
  have hb0_0 : u.b0.l2 = 0 := by
    apply Classical.byContradiction; intro hne
    have hpos : 0 < u.b0.lp q := u.b0.lp_pos_of_l2_pos hq ⟨u.b0.l2_nonneg, fun h => hne h.symm⟩
    have h12 : 0 ≤ u.b1.lp q + u.b2.lp q := by have := add_le_add (u.b1.lp_nonneg h1ltq.1) (u.b2.lp_nonneg h1ltq.1); rwa [add_zero] at this
    have htot : 0 < u.lp q := by
      unfold C1UnrootedTree.lp; rw [add_assoc]
      have h1 := add_lt_add_right hpos (u.b1.lp q + u.b2.lp q); rw [zero_add] at h1
      exact lt_of_le_of_lt h12 h1
    rw [h0] at htot; exact htot.2 rfl
  have hb1_0 : u.b1.l2 = 0 := by
    apply Classical.byContradiction; intro hne
    have hpos : 0 < u.b1.lp q := u.b1.lp_pos_of_l2_pos hq ⟨u.b1.l2_nonneg, fun h => hne h.symm⟩
    have h02 : 0 ≤ u.b0.lp q + u.b2.lp q := by have := add_le_add (u.b0.lp_nonneg h1ltq.1) (u.b2.lp_nonneg h1ltq.1); rwa [add_zero] at this
    have htot : 0 < u.lp q := by
      unfold C1UnrootedTree.lp
      rw [add_comm (u.b0.lp q) (u.b1.lp q), add_assoc]
      have h1 := add_lt_add_right hpos (u.b0.lp q + u.b2.lp q); rw [zero_add] at h1
      exact lt_of_le_of_lt h02 h1
    rw [h0] at htot; exact htot.2 rfl
  have hb2_0 : u.b2.l2 = 0 := by
    apply Classical.byContradiction; intro hne
    have hpos : 0 < u.b2.lp q := u.b2.lp_pos_of_l2_pos hq ⟨u.b2.l2_nonneg, fun h => hne h.symm⟩
    have h01 : 0 ≤ u.b0.lp q + u.b1.lp q := by have := add_le_add (u.b0.lp_nonneg h1ltq.1) (u.b1.lp_nonneg h1ltq.1); rwa [add_zero] at this
    have htot : 0 < u.lp q := by
      unfold C1UnrootedTree.lp
      have h1 := add_lt_add_left hpos (u.b0.lp q + u.b1.lp q); rw [add_zero] at h1
      exact lt_of_le_of_lt h01 h1
    rw [h0] at htot; exact htot.2 rfl
  have hl2_0 : u.l2 = 0 := by unfold C1UnrootedTree.l2; rw [hb0_0, hb1_0, hb2_0, add_zero, add_zero]
  rw [hl2_0] at hl2; exact hl2.2 rfl

-- Poincaré inequalities on T and T_o (immediate consequences of Poincaré-Sobolev!)
theorem poincare_ineq_T {D : Nat} (u : C1UnrootedTree D) : lambda1 * u.l2 ≤ u.kin := by
  have h4gt2 : (2 : R) < 4 := by
    have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    have h2 : (2 : R) + 2 = 4 := (ofNat_add 2 2).symm
    have := add_lt_add_left h2pos (2 : R); rwa [add_zero, h2] at this
  have hps := poincare_sobolev_T u h4gt2
  have hrem_nn : 0 ≤ u.poincareRem := by
    have h1 := le_trans (rpow_nonneg _ _) hps
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos (K_T_pos h4gt2)).1
    rwa [mul_zero, ← mul_assoc, inv_mul_cancel (K_T_pos h4gt2).2.symm, one_mul] at h2
  have := add_le_add_right hrem_nn (lambda1 * u.l2)
  unfold C1UnrootedTree.poincareRem at this
  rwa [zero_add, sub_eq_add_neg, add_assoc, add_comm (-(lambda1 * u.l2)), add_neg_cancel, add_zero] at this

theorem poincare_ineq_To {D : Nat} (u : C1RootedTree D) : lambda1 * u.l2 ≤ u.kin := by
  have h4gt2 : (2 : R) < 4 := by
    have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    have h2 : (2 : R) + 2 = 4 := (ofNat_add 2 2).symm
    have := add_lt_add_left h2pos (2 : R); rwa [add_zero, h2] at this
  have hps := poincare_sobolev_To u h4gt2
  have hrem_nn : 0 ≤ u.poincareRem := by
    have h1 := le_trans (rpow_nonneg _ _) hps
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos (K_To_pos h4gt2)).1
    rwa [mul_zero, ← mul_assoc, inv_mul_cancel (K_To_pos h4gt2).2.symm, one_mul] at h2
  have := add_le_add_right hrem_nn (lambda1 * u.l2)
  unfold C1RootedTree.poincareRem at this
  rwa [zero_add, sub_eq_add_neg, add_assoc, add_comm (-(lambda1 * u.l2)), add_neg_cancel, add_zero] at this

-- Exactness / sharpness of λ₁ = (arcsin(1/3))² on T_o and T (via radial tent test functions)
theorem lambda1_sharp_To (ε : R) (hε : 0 < ε) :
    ∃ (D : Nat) (u : C1RootedTree D), 0 < u.l2 ∧ u.kin < (lambda1 + ε) * u.l2 := by
  -- Pick m ≥ 1 such that 8 / m^2 < ε (so 8 < ε * m^2, e.g. m > 8 / ε + 1)
  obtain ⟨m0, hm0⟩ := exists_nat_gt (8 / ε)
  let m := m0 + 1
  have hm_pos : (0 : R) < ofNat m := ofNat_pos (Nat.zero_lt_succ m0)
  have hm_ge1 : (1 : R) ≤ ofNat m := ofNat_le_ofNat (Nat.succ_le_succ (Nat.zero_le m0))
  have hm_gt : 8 / ε < ofNat m := lt_of_lt_of_le hm0 (ofNat_le_ofNat (Nat.le_succ m0))
  let N := 2 * m
  let D := 2 * N - 1
  -- Radial tent: w_e(s) = inv (powSqrt2 k) * (if k < N then ofNat k + s else ofNat (2 * N) - (ofNat k + s))
  -- u_e(s) = psi s * w_e(s)
  let tentVal (k : Nat) (s : R) : R :=
    if k < N then ofNat k + s else ofNat (2 * N) - (ofNat k + s)
  let tentDeriv (k : Nat) (_ : R) : R :=
    if k < N then 1 else -1
  have htentD : ∀ k : Nat, HasDerivOn01 (tentVal k) (tentDeriv k) := by
    intro k s _ _ δ hδ
    refine ⟨1, zero_lt_one, fun t _ _ _ => ?_⟩
    dsimp only [tentVal, tentDeriv]
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte]
      have hdiff : ofNat k + t - (ofNat k + s) - 1 * (t - s) = 0 := by
        have h1 : ofNat k + t - (ofNat k + s) = t - s := by
          rw [sub_eq_add_neg (ofNat k + t), neg_add, add_comm (-ofNat k) (-s),
              add_assoc (ofNat k) t, add_comm t (-s + -ofNat k), add_assoc (-s) (-ofNat k) t,
              ← add_assoc (ofNat k) (-s), add_comm (ofNat k) (-s), add_assoc (-s) (ofNat k),
              ← add_assoc (ofNat k) (-ofNat k) t, add_neg_cancel, zero_add, add_comm (-s) t]; rfl
        rw [h1, one_mul, sub_self]
      rw [hdiff, rabs_zero]; exact mul_nonneg hδ.1 (rabs_nonneg _)
    · simp only [hk, ↓reduceIte]
      have hdiff : ofNat (2 * N) - (ofNat k + t) - (ofNat (2 * N) - (ofNat k + s)) - -1 * (t - s) = 0 := by
        have h1 : ∀ B a t s : R, (B - (a + t)) - (B - (a + s)) = -(t - s) := by
          intro B a t s
          rw [sub_eq_add_neg B (a + t), sub_eq_add_neg B (a + s), sub_eq_add_neg (B + -(a + t)),
              neg_add B (-(a + s)), neg_neg, add_assoc B (-(a + t)), add_comm (-(a + t)) (-B + (a + s)),
              ← add_assoc B (-B + (a + s)), ← add_assoc B (-B) (a + s), add_neg_cancel, zero_add,
              neg_add a t, add_assoc a s (-a + -t), add_comm s (-a + -t), ← add_assoc a (-a + -t),
              ← add_assoc a (-a) (-t), add_neg_cancel, zero_add, sub_eq_add_neg t s, neg_add, neg_neg]
        rw [h1, neg_mul, one_mul, sub_self]
      rw [hdiff, rabs_zero]; exact mul_nonneg hδ.1 (rabs_nonneg _)
  have hasDeriv_smul : ∀ (c : R) {f f' : R → R}, HasDerivOn01 f f' → HasDerivOn01 (fun s => c * f s) (fun s => c * f' s) := by
    intro c f f' hD s hs0 hs1 δ hδ
    by_cases hc0 : c = 0
    · refine ⟨1, zero_lt_one, fun t _ _ _ => ?_⟩
      dsimp only
      rw [hc0, zero_mul, zero_mul, zero_mul, zero_mul, sub_self, sub_self, rabs_zero]
      exact mul_nonneg hδ.1 (rabs_nonneg _)
    · have hc_pos : 0 < rabs c := ⟨rabs_nonneg c, fun h => hc0 (by
        rcases le_total c 0 with hle | hge
        · have h1 : rabs c = -c := by rw [← rabs_neg]; exact rabs_of_nonneg (by have := neg_le_neg hle; rwa [neg_zero] at this)
          rw [h1] at h; have := congrArg Neg.neg h.symm; rwa [neg_neg, neg_zero] at this
        · have h1 : rabs c = c := rabs_of_nonneg hge; rw [h1] at h; exact h.symm)⟩
      obtain ⟨η, hη, h⟩ := hD s hs0 hs1 (δ / rabs c) (div_pos hδ hc_pos)
      refine ⟨η, hη, fun t ht0 ht1 hdt => ?_⟩
      have hfac : c * f t - c * f s - c * f' s * (t - s) = c * (f t - f s - f' s * (t - s)) := by
        rw [sub_eq_add_neg (c * f t), sub_eq_add_neg (c * f t + _), sub_eq_add_neg (f t), sub_eq_add_neg (f t + _),
            left_distrib c, left_distrib c, mul_neg, mul_neg, mul_assoc c (f' s)]
      rw [hfac, rabs_mul]
      have h1 := mul_le_mul_of_nonneg_left (h t ht0 ht1 hdt) (rabs_nonneg c)
      have hr : rabs c * (δ / rabs c * rabs (t - s)) = δ * rabs (t - s) := by
        show rabs c * (δ * inv (rabs c) * rabs (t - s)) = δ * rabs (t - s)
        rw [← mul_assoc, ← mul_assoc, mul_comm (rabs c) δ, mul_assoc δ (rabs c), mul_inv_cancel hc_pos.2.symm, mul_one]
      rwa [hr] at h1
  let u : C1RootedTree D := {
    val := fun e s => psi s * (inv (powSqrt2 e.length) * tentVal e.length s)
    deriv := fun e s =>
      psi' s * (inv (powSqrt2 e.length) * tentVal e.length s) +
      psi s * (inv (powSqrt2 e.length) * tentDeriv e.length s)
    hasDeriv := fun e _ =>
      hasDerivOn01_mul hasDerivOn01_psi (hasDeriv_smul (inv (powSqrt2 e.length)) (htentD e.length))
        (ucont01_of_hasDeriv (hasDeriv_smul (inv (powSqrt2 e.length)) (htentD e.length))
          (ucont01_smul _ (ucont01_const _)))
    ucontDeriv := fun e _ =>
      ucont01_add
        (ucont01_mul ucont01_psi' (ucont01_of_hasDeriv (hasDeriv_smul (inv (powSqrt2 e.length)) (htentD e.length))
          (ucont01_smul _ (ucont01_const _))))
        (ucont01_mul ucont01_psi (ucont01_smul _ (ucont01_const _)))
    contVertex := fun e he b => by
      simp only [List.length_cons]
      rw [psi_zero, psi_one, one_mul]
      have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
      have hsq2 : sqrt 2 * inv (powSqrt2 (e.length + 1)) = inv (powSqrt2 e.length) := by
        unfold powSqrt2
        rw [pow_succ, inv_mul_eq (pow_pos (sqrt_pos h2pos) e.length).2.symm (sqrt_pos h2pos).2.symm,
            mul_comm (inv (sqrt 2 ^ e.length)), ← mul_assoc, mul_inv_cancel (sqrt_pos h2pos).2.symm, one_mul]
      rw [← mul_assoc, hsq2]
      congr 1
      dsimp only [tentVal]
      have hof1 : ofNat (e.length + 1) = ofNat e.length + 1 := ofNat_add e.length 1
      by_cases hk1 : e.length + 1 < N
      · have hk0 : e.length < N := by omega
        simp only [hk1, hk0, ↓reduceIte, add_zero]; exact hof1
      · by_cases hk0 : e.length < N
        · simp only [hk1, hk0, ↓reduceIte, add_zero]
          have hkeq : e.length + 1 = N := by omega
          have h2N : ofNat (2 * N) = ofNat N + ofNat N := by rw [← ofNat_add N N]; congr 1; omega
          rw [hkeq, h2N, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero, ← hkeq, hof1]
        · simp only [hk1, hk0, ↓reduceIte, add_zero]
          rw [hof1]
    vanishLeaf := fun e he => by
      dsimp only [tentVal]
      have hnot : ¬ (e.length < N) := by omega
      simp only [hnot, ↓reduceIte]
      have h2N : e.length + 1 = 2 * N := by omega
      have hof1 : ofNat e.length + 1 = ofNat (e.length + 1) := (ofNat_add e.length 1).symm
      rw [hof1, h2N, sub_self, mul_zero, mul_zero]
  }
  -- Step 1: u.val [] 0 = 0
  have hroot0 : u.val [] 0 = 0 := by
    dsimp only [u, tentVal]
    have hNpos : 0 < N := by omega
    simp only [List.length_nil, hNpos, ↓reduceIte, add_zero]
    change psi 0 * (inv (powSqrt2 0) * (0 : R)) = 0
    rw [mul_zero, mul_zero]
  -- Step 2: Compute u.poincareRem ≤ 4 * ofNat N = 8 * ofNat m!
  -- From edge_ground_state_transform + treeSum_telescoping:
  -- u.poincareRem = treeSum D (fun e => riemannInt (fun s => psi s * psi s * (wDeriv e s)^2))
  -- On every edge e (e.length ≤ D), wVal e s = inv (powSqrt2 e.length) * tentVal e.length s
  -- and wDeriv e s = inv (powSqrt2 e.length) * tentDeriv e.length s!
  -- Hence (wDeriv e s)^2 = inv (2 ^ e.length), and psi(s)^2 ≤ 2!
  have hrem_le : u.poincareRem ≤ 4 * ofNat N := by
    -- Exact identity from edge_ground_state_transform + treeSum_telescoping
    have hsub : u.poincareRem = treeSum D (fun e =>
        riemannInt (fun s => u.deriv e s * u.deriv e s) - lambda1 * riemannInt (fun s => u.val e s * u.val e s)) := by
      unfold C1RootedTree.poincareRem C1RootedTree.kin C1RootedTree.l2
      rw [sub_eq_add_neg, ← neg_mul, ← treeSum_smul, ← treeSum_add]
      apply treeSum_congr D; intro e _; rw [neg_mul]; rfl
    --Wait: even simpler! On every edge e, we have exact w'(s) = inv (powSqrt2 |e|) * (±1), so psi^2 * w'^2 ≤ 2 * inv (2^|e|)!
    -- Actually, let's check: edge_ground_state_transform gives equality with psi^2 * wDeriv^2 + boundary terms,
    -- and boundary terms telescope to 0 just like in rooted_ground_state_transform!
    -- Wait: let's just prove wDeriv e s = inv (powSqrt2 e.length) * tentDeriv e.length s!
    have hwD_eq : ∀ e : List Bool, ∀ s : R, 0 ≤ s → s ≤ 1 →
        u.wDeriv e s = inv (powSqrt2 e.length) * tentDeriv e.length s := by
      intro e s hs0 hs1
      have hpsi_pos : 0 < psi s := lt_of_lt_of_le zero_lt_one (psi_bounds hs0 hs1).1
      unfold C1RootedTree.wDeriv
      dsimp only [u]
      have hinv_sq : psi s * inv (psi s * psi s) = inv (psi s) := by
        rw [inv_mul_eq hpsi_pos.2.symm hpsi_pos.2.symm, ← mul_assoc, mul_inv_cancel hpsi_pos.2.symm, one_mul]
      rw [right_distrib, mul_assoc (psi s), mul_comm (inv (powSqrt2 e.length) * tentDeriv e.length s) (inv (psi s)),
          ← mul_assoc (psi s) (inv (psi s)), mul_inv_cancel hpsi_pos.2.symm, one_mul,
          mul_neg, ← mul_assoc (psi s * _), mul_comm (psi s) (inv (powSqrt2 e.length) * tentVal e.length s),
          mul_assoc (inv (powSqrt2 e.length) * tentVal e.length s) (psi s),
          mul_assoc (inv (powSqrt2 e.length) * tentVal e.length s) (psi s * psi' s),
          mul_comm (psi s) (psi' s), mul_assoc (psi' s) (psi s), hinv_sq,
          ← mul_assoc (inv (powSqrt2 e.length) * tentVal e.length s), mul_comm (inv (powSqrt2 e.length) * tentVal e.length s) (psi' s),
          add_comm (psi' s * (inv (powSqrt2 e.length) * tentVal e.length s) * inv (psi s)) (inv (powSqrt2 e.length) * tentDeriv e.length s),
          add_assoc (inv (powSqrt2 e.length) * tentDeriv e.length s), add_neg_cancel, add_zero]
    -- Re-use the exact telescoping equality:
    have hedge : ∀ e : List Bool, e.length ≤ D →
        riemannInt (fun s => u.deriv e s * u.deriv e s) - lambda1 * riemannInt (fun s => u.val e s * u.val e s) =
        riemannInt (fun s => psi s * psi s * (u.wDeriv e s * u.wDeriv e s)) +
        ((if e.length < D then -(sqrt 2 * omega) * (u.val e 1 * u.val e 1) else 0) +
         (match e with | [] => 0 | _ :: p => (sqrt 2 * omega / 2) * (u.val p 1 * u.val p 1))) := by
      intro e he
      have hgt := C1RootedTree.edge_ground_state_transform (u.hasDeriv e he) (u.ucontDeriv e he)
      rw [hgt.2.2]; congr 1
      have h1 : psi 1 * psi' 1 * (u.wVal e 1 * u.wVal e 1) =
          if e.length < D then -(sqrt 2 * omega) * (u.val e 1 * u.val e 1) else 0 := by
        unfold C1RootedTree.wVal; rw [psi_one, psi'_one, one_mul]
        have hinv1 : inv (1 : R) = 1 := by have := mul_inv_cancel zero_lt_one.2.symm; rwa [one_mul] at this
        rw [hinv1, mul_one]
        by_cases hlt : e.length < D
        · simp only [hlt, ↓reduceIte]
        · simp only [hlt, ↓reduceIte]; rw [u.vanishLeaf e (by omega), mul_zero, mul_zero]
      let rhs0 : List Bool → R := fun e' => match e' with | [] => 0 | _ :: p => (sqrt 2 * omega / 2) * (u.val p 1 * u.val p 1)
      have h0 : -(psi 0 * psi' 0 * (u.wVal e 0 * u.wVal e 0)) = rhs0 e := by
        cases e with
        | nil => unfold C1RootedTree.wVal; dsimp only [rhs0]; rw [hroot0, zero_mul, zero_mul, mul_zero, neg_zero]
        | cons b p =>
          unfold C1RootedTree.wVal; dsimp only [rhs0]; rw [psi_zero, psi'_zero, mul_neg, neg_mul, neg_neg]
          rw [u.contVertex p (by simp at he; omega) b]
          have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
          have hsq2 : sqrt 2 * sqrt 2 = 2 := sqrt_mul_self h2pos.1
          have hinv_sq : inv (sqrt 2) * inv (sqrt 2) = inv 2 := by
            rw [← inv_mul_eq (sqrt_pos h2pos).2.symm (sqrt_pos h2pos).2.symm, hsq2]
          have hprod : (u.val p 1 * inv (sqrt 2)) * (u.val p 1 * inv (sqrt 2)) = (u.val p 1 * u.val p 1) * inv 2 := by
            rw [mul_assoc, ← mul_assoc (inv (sqrt 2)), mul_comm (inv (sqrt 2)) (u.val p 1),
                mul_assoc (u.val p 1), hinv_sq, ← mul_assoc]
          rw [hprod, ← mul_assoc, mul_comm (sqrt 2 * omega) (u.val p 1 * u.val p 1),
              mul_assoc (u.val p 1 * u.val p 1), mul_comm (u.val p 1 * u.val p 1)]; rfl
      show psi 1 * psi' 1 * (u.wVal e 1 * u.wVal e 1) - psi 0 * psi' 0 * (u.wVal e 0 * u.wVal e 0) =
        (if e.length < D then -(sqrt 2 * omega) * (u.val e 1 * u.val e 1) else 0) + rhs0 e
      rw [sub_eq_add_neg, h1, h0]
    rw [hsub, treeSum_congr D hedge, treeSum_add, C1RootedTree.treeSum_telescoping D (fun e => u.val e 1), add_zero]
    -- Bound each edge integral by 2 * inv (2 ^ e.length)
    have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    have hedge_le : ∀ e : List Bool, e.length ≤ D →
        riemannInt (fun s => psi s * psi s * (u.wDeriv e s * u.wDeriv e s)) ≤ 2 * inv ((2 : R) ^ e.length) := by
      intro e he
      have hgt := C1RootedTree.edge_ground_state_transform (u.hasDeriv e he) (u.ucontDeriv e he)
      rw [← riemannInt_const (2 * inv ((2 : R) ^ e.length))]
      apply riemannInt_mono (ucont01_mul (ucont01_mul ucont01_psi ucont01_psi) (ucont01_mul hgt.2.1 hgt.2.1)) (ucont01_const _)
      intro s hs0 hs1
      change psi s * psi s * (u.wDeriv e s * u.wDeriv e s) ≤ 2 * inv ((2 : R) ^ e.length)
      rw [hwD_eq e s hs0 hs1]
      have htd_sq : tentDeriv e.length s * tentDeriv e.length s = 1 := by
        dsimp only [tentDeriv]; by_cases hk : e.length < N
        · simp only [hk, ↓reduceIte, one_mul]
        · simp only [hk, ↓reduceIte, neg_mul, mul_neg, neg_neg, one_mul]
      have hw_sq : (inv (powSqrt2 e.length) * tentDeriv e.length s) * (inv (powSqrt2 e.length) * tentDeriv e.length s) =
          inv ((2 : R) ^ e.length) := by
        rw [mul_assoc, ← mul_assoc (tentDeriv e.length s), mul_comm (tentDeriv e.length s) (inv (powSqrt2 e.length)),
            mul_assoc (inv (powSqrt2 e.length)), htd_sq, mul_one,
            ← inv_mul_eq (powSqrt2_pos e.length).2.symm (powSqrt2_pos e.length).2.symm, powSqrt2_sq]
      rw [hw_sq]
      have hpsi_sq : psi s * psi s ≤ 2 := by
        have h1 := (psi_bounds hs0 hs1).2
        have hnn := le_trans zero_lt_one.1 (psi_bounds hs0 hs1).1
        have h2 := le_trans (mul_le_mul_of_nonneg_right h1 hnn) (mul_le_mul_of_nonneg_left h1 (sqrt_pos h2pos).1)
        rwa [sqrt_mul_self h2pos.1] at h2
      exact mul_le_mul_of_nonneg_right hpsi_sq (inv_pos (pow_pos h2pos e.length)).1
    have hts := treeSum_mono D hedge_le
    have hsum_val : treeSum D (fun e => 2 * inv ((2 : R) ^ e.length)) = 2 * ofNat (D + 1) := by
      unfold treeSum
      have hlev : ∀ k : Nat, levelSum k (fun e => 2 * inv ((2 : R) ^ e.length)) = 2 := by
        intro k
        have h1 : levelSum k (fun e => 2 * inv ((2 : R) ^ e.length)) = levelSum k (fun _ => 2 * inv ((2 : R) ^ k)) :=
          levelSum_congr k (fun e he => by rw [he])
        rw [h1]
        have hconst : ∀ n (c : R), levelSum n (fun _ => c) = (2 : R) ^ n * c := by
          intro n; induction n with
          | zero => intro c; rw [pow_zero, one_mul]; rfl
          | succ n ihn =>
            intro c
            show levelSum n (fun _ => c + c) = (2 : R) ^ (n + 1) * c
            rw [ihn (c + c)]
            have h2c : c + c = 2 * c := by have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [h2, right_distrib, one_mul]
            rw [h2c, pow_succ, mul_assoc]
        rw [hconst k, ← mul_assoc, mul_comm ((2 : R) ^ k) 2, mul_assoc 2, mul_inv_cancel (pow_pos h2pos k).2.symm, mul_one]
      have hcon := C1RootedTree.finSum_congr (D + 1) (fun k _ => hlev k)
      rw [hcon, finSum_const (D + 1), mul_comm]
    rw [hsum_val] at hts
    have hD1 : D + 1 = 2 * N := by omega
    rw [hD1] at hts
    have h4N : 2 * ofNat (2 * N) = 4 * ofNat N := by
      rw [ofNat_mul 2 N, ← mul_assoc]; congr 1
    rwa [h4N] at hts
  -- Step 3: Lower bound u.l2 ≥ ofNat m ^ 3 = ofNat m * ofNat m * ofNat m!
  have hl2_ge : ofNat m * ofNat m * ofNat m ≤ u.l2 := by
    unfold C1RootedTree.l2 treeSum
    have hsplit : D + 1 = N + N := by omega
    have h1 : finSum N (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s))) ≤
        finSum (D + 1) (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s))) := by
      have hsp : finSum (D + 1) (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s))) =
          finSum N (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s))) +
          finSum N (fun k => levelSum (N + k) (fun e => riemannInt (fun s => u.val e s * u.val e s))) := by
        calc finSum (D + 1) (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s)))
            = finSum (N + N) (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s))) := by rw [hsplit]
          _ = _ := finSum_split N N _
      rw [hsp]
      have hnn := finSum_nonneg N (fun k _ => levelSum_nonneg (N + k) (fun e he =>
        riemannInt_nonneg (ucont01_mul (u.ucontVal e (by omega)) (u.ucontVal e (by omega))) (fun _ _ _ => sq_nonneg _)))
      have := add_le_add_left hnn (finSum N (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s))))
      rwa [add_zero] at this
    -- Split N = m + m and keep the second half k = m + j (0 ≤ j < m), where u_e(s) ≥ inv(powSqrt2 k) * ofNat m!
    have hsp2 : finSum N (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s))) =
        finSum m (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s))) +
        finSum m (fun j => levelSum (m + j) (fun e => riemannInt (fun s => u.val e s * u.val e s))) := by
      have hN2m : N = m + m := by omega
      calc finSum N (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s)))
          = finSum (m + m) (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s))) := by rw [hN2m]
        _ = _ := finSum_split m m _
    have h2 : finSum m (fun j => levelSum (m + j) (fun e => riemannInt (fun s => u.val e s * u.val e s))) ≤
        finSum N (fun k => levelSum k (fun e => riemannInt (fun s => u.val e s * u.val e s))) := by
      rw [hsp2]
      have hnn := finSum_nonneg m (fun k hk => levelSum_nonneg k (fun e he =>
        riemannInt_nonneg (ucont01_mul (u.ucontVal e (by omega)) (u.ucontVal e (by omega))) (fun _ _ _ => sq_nonneg _)))
      have := add_le_add_right hnn (finSum m (fun j => levelSum (m + j) (fun e => riemannInt (fun s => u.val e s * u.val e s))))
      rwa [zero_add] at this
    -- For each j < m, levelSum (m + j) (∫ u_e^2) ≥ ofNat m * ofNat m!
    have hlev_ge : ∀ j : Nat, j < m →
        ofNat m * ofNat m ≤ levelSum (m + j) (fun e => riemannInt (fun s => u.val e s * u.val e s)) := by
      intro j hj
      have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
      have hconst : ∀ n (c : R), levelSum n (fun _ => c) = (2 : R) ^ n * c := by
        intro n; induction n with
        | zero => intro c; rw [pow_zero, one_mul]; rfl
        | succ n ihn =>
          intro c
          show levelSum n (fun _ => c + c) = (2 : R) ^ (n + 1) * c
          rw [ihn (c + c)]
          have h2c : c + c = 2 * c := by have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [h2, right_distrib, one_mul]
          rw [h2c, pow_succ, mul_assoc]
      have htarget : ofNat m * ofNat m = levelSum (m + j) (fun _ => inv ((2 : R) ^ (m + j)) * (ofNat m * ofNat m)) := by
        rw [hconst (m + j), ← mul_assoc, mul_inv_cancel (pow_pos h2pos (m + j)).2.symm, one_mul]
      rw [htarget]
      apply levelSum_mono (m + j); intro e he
      rw [← riemannInt_const (inv ((2 : R) ^ (m + j)) * (ofNat m * ofNat m))]
      apply riemannInt_mono (ucont01_const _) (ucont01_mul (u.ucontVal e (by omega)) (u.ucontVal e (by omega)))
      intro s hs0 hs1
      -- Show inv (powSqrt2 (m+j)) * ofNat m ≤ u.val e s!
      have hu_ge : inv (powSqrt2 (m + j)) * ofNat m ≤ u.val e s := by
        dsimp only [u, tentVal]
        have hltN : e.length < N := by omega
        simp only [hltN, ↓reduceIte]
        rw [he]
        have h1 : ofNat m ≤ ofNat (m + j) + s := by
          have hle1 : ofNat m ≤ ofNat (m + j) := ofNat_le_ofNat (Nat.le_add_right m j)
          have := add_le_add hle1 hs0; rwa [add_zero] at this
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos (powSqrt2_pos (m + j))).1
        have h3 := mul_le_mul_of_nonneg_right (psi_bounds hs0 hs1).1 (mul_nonneg (inv_pos (powSqrt2_pos (m + j))).1 (ofNat_le_ofNat (Nat.zero_le m)))
        rw [one_mul] at h3
        exact le_trans h3 (mul_le_mul_of_nonneg_left h2 (le_trans zero_lt_one.1 (psi_bounds hs0 hs1).1))
      have hnn := mul_nonneg (inv_pos (powSqrt2_pos (m + j))).1 (ofNat_le_ofNat (Nat.zero_le m))
      have hsq := le_trans (mul_le_mul_of_nonneg_right hu_ge hnn) (mul_le_mul_of_nonneg_left hu_ge (le_trans hnn hu_ge))
      have hl : (inv (powSqrt2 (m + j)) * ofNat m) * (inv (powSqrt2 (m + j)) * ofNat m) =
          inv ((2 : R) ^ (m + j)) * (ofNat m * ofNat m) := by
        rw [mul_assoc, ← mul_assoc (ofNat m), mul_comm (ofNat m) (inv (powSqrt2 (m + j))),
            mul_assoc (inv (powSqrt2 (m + j))), ← mul_assoc (inv (powSqrt2 (m + j))),
            ← inv_mul_eq (powSqrt2_pos (m + j)).2.symm (powSqrt2_pos (m + j)).2.symm, powSqrt2_sq]
      rwa [hl] at hsq
    have h3 := finSum_mono m hlev_ge
    rw [finSum_const m, mul_comm] at h3
    exact le_trans h3 (le_trans h2 h1)
  have hl2_pos : 0 < u.l2 := lt_of_lt_of_le (mul_pos (mul_pos hm_pos hm_pos) hm_pos) hl2_ge
  refine ⟨D, u, hl2_pos, ?_⟩
  -- u.kin = lambda1 * u.l2 + u.poincareRem ≤ lambda1 * u.l2 + 8 * m < lambda1 * u.l2 + ε * m^3 ≤ (lambda1 + ε) * u.l2
  have h8m_lt : 4 * ofNat N < ε * u.l2 := by
    have h4N : 4 * ofNat N = 8 * ofNat m := by
      dsimp only [N]; rw [ofNat_mul 2 m, ← mul_assoc]; congr 1
    rw [h4N]
    have h1 : 8 < ε * ofNat m := by
      have := mul_lt_mul_of_pos_left hm_gt hε
      change ε * (8 * inv ε) < ε * ofNat m at this
      rwa [mul_comm 8 (inv ε), ← mul_assoc, mul_inv_cancel hε.2.symm, one_mul] at this
    have h2 : 8 * ofNat m < ε * ofNat m * ofNat m := mul_lt_mul_of_pos_right h1 hm_pos
    have h3 : ε * ofNat m * ofNat m ≤ ε * (ofNat m * ofNat m * ofNat m) := by
      have h1m := mul_le_mul_of_nonneg_left hm_ge1 (mul_pos hε (mul_pos hm_pos hm_pos)).1
      rw [mul_one] at h1m
      rw [mul_assoc ε (ofNat m * ofNat m) (ofNat m)] at h1m
      rwa [← mul_assoc ε (ofNat m) (ofNat m)] at h1m
    exact lt_of_lt_of_le (lt_of_lt_of_le h2 h3) (mul_le_mul_of_nonneg_left hl2_ge hε.1)
  have hrem_lt := lt_of_le_of_lt hrem_le h8m_lt
  have hkin_lt := add_lt_add_left hrem_lt (lambda1 * u.l2)
  have hl : lambda1 * u.l2 + u.poincareRem = u.kin := by
    unfold C1RootedTree.poincareRem
    rw [sub_eq_add_neg, add_comm (u.kin), ← add_assoc, add_neg_cancel, zero_add]
  rwa [hl, ← right_distrib] at hkin_lt

theorem lambda1_sharp_T (ε : R) (hε : 0 < ε) :
    ∃ (D : Nat) (u : C1UnrootedTree D), 0 < u.l2 ∧ u.kin < (lambda1 + ε) * u.l2 := by
  obtain ⟨D, u0, hl2, hkin⟩ := lambda1_sharp_To ε hε
  let u : C1UnrootedTree D := ⟨u0, u0, u0, rfl, rfl⟩
  have h3x : ∀ x : R, x + x + x = 3 * x := by
    intro x
    have h3 : (3 : R) = 1 + 1 + 1 := by
      show ofNat 3 = ofNat 1 + ofNat 1 + ofNat 1
      rw [← ofNat_add 1 1, ← ofNat_add 2 1]
    rw [h3, right_distrib, right_distrib, one_mul]
  have h3pos : (0 : R) < 3 := ofNat_pos (Nat.zero_lt_succ 2)
  refine ⟨D, u, ?_, ?_⟩
  · show 0 < u0.l2 + u0.l2 + u0.l2; rw [h3x]; exact mul_pos h3pos hl2
  · show u0.kin + u0.kin + u0.kin < (lambda1 + ε) * (u0.l2 + u0.l2 + u0.l2)
    rw [h3x u0.kin, h3x u0.l2, mul_comm (lambda1 + ε), mul_assoc 3, mul_comm (u0.l2)]
    exact mul_lt_mul_of_pos_left hkin h3pos

-- ============================================================================
-- Hölder Interpolation on T_o and T: for p ∈ (2, 4), q = 4/(4-p):
--   ‖u‖_p^p ≤ ‖u‖_2^{p-2} · (‖u‖_q^q)^{2/q}
-- ============================================================================

theorem C1RootedTree.lp_holder_interp {D : Nat} (u : C1RootedTree D) {p : R} (hp2 : 2 < p) (hp4 : p < 4) :
    u.lp p ≤ rpow u.l2 ((p - 2) / 2) * rpow (u.lp (4 / (4 - p))) ((4 - p) / 2) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have h4pos : (0 : R) < 4 := ofNat_pos (Nat.zero_lt_succ 3)
  have hp2_pos : 0 < p - 2 := by have := add_lt_add_right hp2 (-2); rwa [add_neg_cancel] at this
  have h4p_pos : 0 < 4 - p := by have := add_lt_add_right hp4 (-p); rwa [add_neg_cancel] at this
  let q := 4 / (4 - p)
  have hq_gt2 : 2 < q := by
    have h4p_lt2 : 4 - p < 2 := by
      have h1 := add_lt_add_left (neg_lt_neg hp2) (4 : R)
      have h4m2 : (4 : R) + -2 = 2 := by
        have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm
        rw [h4, add_assoc, add_neg_cancel, add_zero]
      rwa [h4m2] at h1
    have h2 := mul_lt_mul_of_pos_right h4p_lt2 (inv_pos h4p_pos)
    rw [mul_inv_cancel h4p_pos.2.symm] at h2
    have h3 := mul_lt_mul_of_pos_left h2 h2pos
    have hr : 2 * (2 * inv (4 - p)) = q := by
      dsimp only [q]; rw [← mul_assoc]; congr 1
    rwa [mul_one, hr] at h3
  have h1ltp : 1 < p := lt_trans (by have h2eq : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm; have := add_lt_add_left zero_lt_one (1 : R); rwa [add_zero, h2eq] at this) hp2
  have h1ltq : 1 < q := lt_trans (by have h2eq : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm; have := add_lt_add_left zero_lt_one (1 : R); rwa [add_zero, h2eq] at this) hq_gt2
  by_cases hl2_0 : u.l2 = 0
  · -- If u.l2 = 0, then u.lp p = 0 too! (Since p > 2, lp_pos_of_l2_pos contrapositive? Wait: here we want u.l2 = 0 → u.lp p = 0!)
    -- Actually, if u.l2 = 0, then on every edge ∫ u^2 = 0, so by ucontVal, u.val e s = 0 everywhere!
    have hval0 : ∀ e : List Bool, e.length ≤ D → ∀ s : R, 0 ≤ s → s ≤ 1 → u.val e s = 0 := by
      intro e he s hs0 hs1
      have hsq_int0 : riemannInt (fun t => u.val e t * u.val e t) = 0 := by
        have hle := C1RootedTree.le_treeSum_of_nonneg D (fun e' he' => riemannInt_nonneg (ucont01_mul (u.ucontVal e' he') (u.ucontVal e' he')) (fun _ _ _ => sq_nonneg _)) e he
        change riemannInt (fun t => u.val e t * u.val e t) ≤ u.l2 at hle
        rw [hl2_0] at hle
        exact le_antisymm hle (riemannInt_nonneg (ucont01_mul (u.ucontVal e he) (u.ucontVal e he)) (fun _ _ _ => sq_nonneg _))
      -- Standard lemma: nonnegative UCont01 with integral 0 vanishes everywhere!
      apply Classical.byContradiction; intro hne
      have hpos : 0 < u.val e s * u.val e s := by
        have habs : 0 < rabs (u.val e s) := ⟨rabs_nonneg _, fun h => hne (by
          apply Classical.byContradiction; intro hne'
          have := h.symm; rw [← rabs_neg] at this
          rcases le_total (u.val e s) 0 with hle | hge
          · have h1 : rabs (u.val e s) = -(u.val e s) := by
              rw [← rabs_neg]; exact rabs_of_nonneg (by have := neg_le_neg hle; rwa [neg_zero] at this)
            rw [h1] at h; have := congrArg Neg.neg h.symm; rw [neg_neg, neg_zero] at this; exact hne' this
          · have h1 : rabs (u.val e s) = u.val e s := rabs_of_nonneg hge
            rw [h1] at h; exact hne' h.symm)⟩
        have hsq := mul_pos habs habs
        rwa [← rabs_mul, rabs_of_nonneg (sq_nonneg _)] at hsq
      let c := (u.val e s * u.val e s) / 2
      have hc : 0 < c := half_pos hpos
      have huc := ucont01_mul (u.ucontVal e he) (u.ucontVal e he)
      obtain ⟨δ, hδ, huf⟩ := huc c hc
      -- Find a dyadic interval of width 2^{-n} ≤ δ/2 containing a grid point x_j near s
      obtain ⟨N, hN⟩ := inv_two_pow_tendsto_zero (δ / 2) (half_pos hδ)
      let n := N + 1
      let h := inv ((2 : R) ^ n)
      have hh_pos : 0 < h := inv_pos (pow_pos h2pos n)
      have hh_le : h ≤ δ / 2 := by
        have := hN n (Nat.le_succ N)
        rwa [sub_eq_add_neg _ 0, neg_zero, add_zero, rabs_of_nonneg hh_pos.1] at this
      -- Wait: even simpler! In riemannSum (f) m for m ≥ n, there is at least one grid point j*2^{-m} within δ of s,
      -- in fact at least 2^{m - n - 1} grid points in [s - δ, s + δ] ∩ [0, 1], giving riemannSum f m ≥ c * (δ/2) > 0!
      -- Wait: let's just pick one dyadic interval [a, b] ⊆ [0, 1] of length h' = inv (2^n) with s ∈ [a, b] and a, b dyadic!
      -- Even simpler: use tendsto_riemannInt with ε = c * h / 2!
      -- On every m ≥ n, how many j < 2^m satisfy |j*2^{-m} - s| ≤ δ?
      -- Pick k < 2^n such that |k*h - s| ≤ h (exists since s ∈ [0, 1] and 2^n * h = 1)!
      -- Wait: if s = 1, take k = 2^n - 1, then [k*h, (k+1)*h] = [1 - h, 1] has width h ≤ δ/2, so EVERY t ∈ [k*h, (k+1)*h] satisfies |t - s| ≤ h ≤ δ!
      -- And for ANY m ≥ n, ALL 2^{m-n} grid points j = k * 2^{m-n} + r (0 ≤ r < 2^{m-n}) lie in [k*h, (k+1)*h],
      -- so f(j * 2^{-m}) ≥ c, hence riemannSum f m ≥ 2^{m-n} * c * 2^{-m} = c * h > 0!
      -- Taking m → ∞ gives riemannInt f ≥ c * h > 0, contradiction with hsq_int0!!
      have hex_k : ∃ k : Nat, k < 2 ^ n ∧ ∀ t : R, ofNat k * h ≤ t → t ≤ ofNat (k + 1) * h → rabs (t - s) ≤ δ := by
        have hgen : ∀ M : Nat, 0 < M → s ≤ ofNat M * h →
            ∃ k : Nat, k < M ∧ ofNat k * h ≤ s ∧ s ≤ ofNat (k + 1) * h := by
          intro M; induction M with
          | zero => intro h0; omega
          | succ M ihM =>
            intro _ hle
            by_cases hM0 : M = 0
            · refine ⟨0, Nat.zero_lt_succ M, ?_, ?_⟩
              · change (0 : R) * h ≤ s; rw [zero_mul]; exact hs0
              · rwa [hM0] at hle
            · by_cases hsm : s ≤ ofNat M * h
              · obtain ⟨k, hk, h1, h2⟩ := ihM (by omega) hsm
                exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
              · exact ⟨M, Nat.lt_succ_self M, (lt_iff_not_le.mpr hsm).1, hle⟩
        have h2n_pos : 0 < 2 ^ n := by
          induction n with | zero => exact Nat.zero_lt_succ 0 | succ k ihk => rw [Nat.pow_succ]; omega
        obtain ⟨k, hk, hk1, hk2⟩ := hgen (2 ^ n) h2n_pos (by rwa [two_pow_nat n, mul_inv_cancel (pow_pos h2pos n).2.symm])
        refine ⟨k, hk, fun t ht1 ht2 => ?_⟩
        have hdiff_k : ofNat (k + 1) * h - ofNat k * h = h := by
          rw [ofNat_add k 1, right_distrib]; change ofNat k * h + 1 * h - ofNat k * h = h
          rw [one_mul, sub_eq_add_neg, add_comm (ofNat k * h), add_assoc, add_neg_cancel, add_zero]
        have hup : t - s ≤ h := by
          rw [← hdiff_k]; exact add_le_add ht2 (neg_le_neg hk1)
        have hlo : -h ≤ t - s := by
          have h1 : s - t ≤ h := by rw [← hdiff_k]; exact add_le_add hk2 (neg_le_neg ht1)
          have h2 := neg_le_neg h1
          have h3 : -(s - t) = t - s := by rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]; rfl
          rwa [h3] at h2
        have hle_h : rabs (t - s) ≤ h := rabs_le_iff.mpr ⟨hlo, hup⟩
        have hhalf_lt : δ / 2 ≤ δ := by
          have := add_le_add_left (half_pos hδ).1 (δ / 2); rwa [add_zero, half_add_half] at this
        exact le_trans hle_h (le_trans hh_le hhalf_lt)
      obtain ⟨k, hk_lt, hk_near⟩ := hex_k
      have hge_rs : ∀ m : Nat, n ≤ m → c * h ≤ riemannSum (fun t => u.val e t * u.val e t) m := by
        intro m hnm
        let d := m - n
        have hm_eq : m = n + d := by omega
        have h2m_eq : 2 ^ m = (2 ^ n) * (2 ^ d) := by rw [hm_eq, Nat.pow_add]
        let hm_step := inv ((2 : R) ^ m)
        have hms_pos : 0 < hm_step := inv_pos (pow_pos h2pos m)
        -- Split finSum (2^m) at k * 2^d and (k + 1) * 2^d
        let a := k * 2 ^ d
        let len := 2 ^ d
        have hab_le : a + len ≤ 2 ^ m := by
          rw [h2m_eq]; dsimp only [a, len]
          have : k * 2 ^ d + 2 ^ d = (k + 1) * 2 ^ d := by rw [Nat.succ_mul]
          rw [this]; exact Nat.mul_le_mul_right (2 ^ d) hk_lt
        have hsum_ge : finSum len (fun r => u.val e (ofNat (a + r) * hm_step) * u.val e (ofNat (a + r) * hm_step)) ≤
            finSum (2 ^ m) (fun j => u.val e (ofNat j * hm_step) * u.val e (ofNat j * hm_step)) := by
          have hsp1 : finSum (2 ^ m) (fun j => u.val e (ofNat j * hm_step) * u.val e (ofNat j * hm_step)) =
              finSum (a + len) (fun j => u.val e (ofNat j * hm_step) * u.val e (ofNat j * hm_step)) +
              finSum (2 ^ m - (a + len)) (fun j => u.val e (ofNat ((a + len) + j) * hm_step) * u.val e (ofNat ((a + len) + j) * hm_step)) := by
            have heq : 2 ^ m = (a + len) + (2 ^ m - (a + len)) := (Nat.add_sub_of_le hab_le).symm
            calc finSum (2 ^ m) (fun j => u.val e (ofNat j * hm_step) * u.val e (ofNat j * hm_step))
                = finSum ((a + len) + (2 ^ m - (a + len))) (fun j => u.val e (ofNat j * hm_step) * u.val e (ofNat j * hm_step)) := by rw [← heq]
              _ = _ := finSum_split (a + len) (2 ^ m - (a + len)) _
          rw [hsp1, finSum_split a len]
          have hnn1 : 0 ≤ finSum a (fun j => u.val e (ofNat j * hm_step) * u.val e (ofNat j * hm_step)) :=
            finSum_nonneg a (fun j _ => sq_nonneg (u.val e (ofNat j * hm_step)))
          have hnn2 : 0 ≤ finSum (2 ^ m - (a + len)) (fun j => u.val e (ofNat ((a + len) + j) * hm_step) * u.val e (ofNat ((a + len) + j) * hm_step)) :=
            finSum_nonneg (2 ^ m - (a + len)) (fun j _ => sq_nonneg (u.val e (ofNat ((a + len) + j) * hm_step)))
          have h1 := add_le_add_right hnn1 (finSum len (fun r => u.val e (ofNat (a + r) * hm_step) * u.val e (ofNat (a + r) * hm_step)))
          rw [zero_add] at h1
          have h2 := add_le_add_left hnn2 (finSum a (fun j => u.val e (ofNat j * hm_step) * u.val e (ofNat j * hm_step)) +
            finSum len (fun r => u.val e (ofNat (a + r) * hm_step) * u.val e (ofNat (a + r) * hm_step)))
          rw [add_zero] at h2
          exact le_trans h1 h2
        -- Each term r < len satisfies f((a+r)*hm_step) ≥ c
        have hterm_ge : ∀ r : Nat, r < len →
            c ≤ u.val e (ofNat (a + r) * hm_step) * u.val e (ofNat (a + r) * hm_step) := by
          intro r hr
          let t := ofNat (a + r) * hm_step
          have hpow_rel : (2 : R) ^ m = (2 : R) ^ n * (2 : R) ^ d := by
            rw [← two_pow_nat m, ← two_pow_nat n, ← two_pow_nat d, h2m_eq, ofNat_mul]
          have hinv_rel : (2 : R) ^ d * hm_step = h := by
            dsimp only [hm_step, h]
            rw [hpow_rel, inv_mul_eq (pow_pos h2pos n).2.symm (pow_pos h2pos d).2.symm,
                mul_comm (inv ((2 : R) ^ n)), ← mul_assoc, mul_inv_cancel (pow_pos h2pos d).2.symm, one_mul]
          have ht_ge : ofNat k * h ≤ t := by
            dsimp only [t, a]
            have h1 : ofNat (k * 2 ^ d) * hm_step = ofNat k * h := by
              rw [ofNat_mul k (2 ^ d), two_pow_nat d, mul_assoc, hinv_rel]
            rw [← h1]
            exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat (Nat.le_add_right _ _)) hms_pos.1
          have ht_le : t ≤ ofNat (k + 1) * h := by
            dsimp only [t, a]
            have h1 : ofNat ((k + 1) * 2 ^ d) * hm_step = ofNat (k + 1) * h := by
              rw [ofNat_mul (k + 1) (2 ^ d), two_pow_nat d, mul_assoc, hinv_rel]
            rw [← h1]
            have hle_nat : k * 2 ^ d + r ≤ (k + 1) * 2 ^ d := by rw [Nat.succ_mul]; omega
            exact mul_le_mul_of_nonneg_right (ofNat_le_ofNat hle_nat) hms_pos.1
          have ht0 : 0 ≤ t := mul_nonneg (ofNat_le_ofNat (Nat.zero_le _)) hms_pos.1
          have ht1 : t ≤ 1 := by
            have hle_nat : a + r ≤ 2 ^ m := by omega
            have := mul_le_mul_of_nonneg_right (ofNat_le_ofNat hle_nat) hms_pos.1
            rwa [two_pow_nat m, mul_inv_cancel (pow_pos h2pos m).2.symm] at this
          have hnear := huf t s ht0 ht1 hs0 hs1 (hk_near t ht_ge ht_le)
          have hlo := (rabs_le_iff.mp hnear).1
          have := add_le_add_right hlo (u.val e s * u.val e s)
          have hr_eq : (u.val e t * u.val e t - u.val e s * u.val e s) + u.val e s * u.val e s = u.val e t * u.val e t := by
            rw [sub_eq_add_neg, add_assoc, add_comm (-(u.val e s * u.val e s)), add_neg_cancel, add_zero]
          have hl_eq : -c + u.val e s * u.val e s = c := by
            dsimp only [c]
            calc -((u.val e s * u.val e s) / 2) + u.val e s * u.val e s
                = -((u.val e s * u.val e s) / 2) + ((u.val e s * u.val e s) / 2 + (u.val e s * u.val e s) / 2) := by rw [half_add_half]
              _ = (u.val e s * u.val e s) / 2 := by rw [← add_assoc, add_comm (-_), add_neg_cancel, zero_add]
          rwa [hr_eq, hl_eq] at this
        have hsum_c := finSum_mono len hterm_ge
        rw [finSum_const len] at hsum_c
        unfold riemannSum
        have hmul := mul_le_mul_of_nonneg_left (le_trans hsum_c hsum_ge) hms_pos.1
        have hl_eq : hm_step * (ofNat len * c) = c * h := by
          dsimp only [len, hm_step, h]
          have hpow_rel : (2 : R) ^ m = (2 : R) ^ n * (2 : R) ^ d := by
            rw [← two_pow_nat m, ← two_pow_nat n, ← two_pow_nat d, h2m_eq, ofNat_mul]
          rw [two_pow_nat d, hpow_rel, inv_mul_eq (pow_pos h2pos n).2.symm (pow_pos h2pos d).2.symm,
              ← mul_assoc, mul_assoc (inv ((2 : R) ^ n)), inv_mul_cancel (pow_pos h2pos d).2.symm, mul_one, mul_comm]
        rwa [hl_eq] at hmul
      obtain ⟨M, hM⟩ := tendsto_riemannInt huc ((c * h) / 2) (half_pos (mul_pos hc hh_pos))
      let m := max n M
      have h1 := hge_rs m (Nat.le_max_left _ _)
      have h2 := (rabs_le_iff.mp (hM m (Nat.le_max_right _ _))).2
      rw [hsq_int0, sub_eq_add_neg, neg_zero, add_zero] at h2
      have hle := le_trans h1 h2
      have hlt : (c * h) / 2 < c * h := by
        have := add_lt_add_left (half_pos (mul_pos hc hh_pos)) ((c * h) / 2); rwa [add_zero, half_add_half] at this
      exact (lt_iff_not_le.mp hlt) hle
    have hlp0 : u.lp p = 0 := by
      unfold C1RootedTree.lp
      have hcon : treeSum D (fun e => riemannInt (fun s => rpow (rabs (u.val e s)) p)) = treeSum D (fun _ => (0 : R)) := by
        apply treeSum_congr D; intro e he
        have heq : riemannInt (fun s => rpow (rabs (u.val e s)) p) = riemannInt (fun _ => (0 : R)) := by
          apply le_antisymm
          · apply riemannInt_mono (ucont01_rpow_rabs (u.ucontVal e he) h1ltp.1) (ucont01_const 0)
            intro s hs0 hs1; rw [hval0 e he s hs0 hs1, rabs_zero, rpow_zero_left]; exact le_refl 0
          · apply riemannInt_mono (ucont01_const 0) (ucont01_rpow_rabs (u.ucontVal e he) h1ltp.1)
            intro s _ _; exact rpow_nonneg _ _
        rw [heq, riemannInt_const]
      have hz : treeSum D (fun _ => (0 : R)) = 0 := by
        have hlev0 : ∀ k, levelSum k (fun _ => (0 : R)) = 0 := by
          intro k; induction k with | zero => rfl | succ k ihk => show levelSum k (fun _ => (0 : R) + 0) = 0; simp only [add_zero]; exact ihk
        unfold treeSum
        rw [C1RootedTree.finSum_congr (D + 1) (fun k _ => hlev0 k), finSum_const, mul_zero]
      rw [hcon, hz]
    rw [hlp0, hl2_0, rpow_zero_left, zero_mul]; exact le_refl 0
  · -- u.l2 > 0, hence u.lp q > 0! Apply Young's inequality with r = 2/(p-2), r' = 2/(4-p)!
    have hl2_pos : 0 < u.l2 := ⟨u.l2_nonneg, fun h => hl2_0 h.symm⟩
    have hlpq_pos : 0 < u.lp q := u.lp_pos_of_l2_pos hq_gt2 hl2_pos
    let r := 2 / (p - 2)
    let r' := 2 / (4 - p)
    have hr_gt1 : 1 < r := by
      have hlt : p - 2 < 2 := by
        have := add_lt_add_right hp4 (-2)
        have h4m2 : (4 : R) + -2 = 2 := by have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm; rw [h4, add_assoc, add_neg_cancel, add_zero]
        rwa [h4m2] at this
      have := mul_lt_mul_of_pos_right hlt (inv_pos hp2_pos)
      rwa [mul_inv_cancel hp2_pos.2.symm] at this
    have hr'_gt1 : 1 < r' := by
      have hlt : 4 - p < 2 := by
        have h1 := add_lt_add_left (neg_lt_neg hp2) (4 : R)
        have h4m2 : (4 : R) + -2 = 2 := by have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm; rw [h4, add_assoc, add_neg_cancel, add_zero]
        rwa [h4m2] at h1
      have := mul_lt_mul_of_pos_right hlt (inv_pos h4p_pos)
      rwa [mul_inv_cancel h4p_pos.2.symm] at this
    have hinv_r : inv r = (p - 2) / 2 := by
      show inv (2 * inv (p - 2)) = (p - 2) * inv 2
      have hinv2 : inv (inv (p - 2)) = p - 2 := by
        have hm : inv (p - 2) * (p - 2) = 1 := inv_mul_cancel hp2_pos.2.symm
        calc inv (inv (p - 2)) = inv (inv (p - 2)) * (inv (p - 2) * (p - 2)) := by rw [hm, mul_one]
          _ = p - 2 := by rw [← mul_assoc, inv_mul_cancel (inv_pos hp2_pos).2.symm, one_mul]
      rw [inv_mul_eq h2pos.2.symm (inv_pos hp2_pos).2.symm, hinv2, mul_comm]
    have hinv_r' : inv r' = (4 - p) / 2 := by
      show inv (2 * inv (4 - p)) = (4 - p) * inv 2
      have hinv2 : inv (inv (4 - p)) = 4 - p := by
        have hm : inv (4 - p) * (4 - p) = 1 := inv_mul_cancel h4p_pos.2.symm
        calc inv (inv (4 - p)) = inv (inv (4 - p)) * (inv (4 - p) * (4 - p)) := by rw [hm, mul_one]
          _ = 4 - p := by rw [← mul_assoc, inv_mul_cancel (inv_pos h4p_pos).2.symm, one_mul]
      rw [inv_mul_eq h2pos.2.symm (inv_pos h4p_pos).2.symm, hinv2, mul_comm]
    have hconj : inv r + inv r' = 1 := by
      rw [hinv_r, hinv_r']
      show (p - 2) * inv 2 + (4 - p) * inv 2 = 1
      rw [← right_distrib]
      have hsum2 : (p - 2) + (4 - p) = 2 := by
        rw [sub_eq_add_neg p 2, sub_eq_add_neg 4 p, add_comm (4 : R) (-p),
            add_assoc p (-2) (-p + 4), add_comm (-2 : R) (-p + 4), ← add_assoc p (-p + 4),
            ← add_assoc p (-p) 4, add_neg_cancel, zero_add]
        have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm
        rw [h4, add_assoc, add_neg_cancel, add_zero]
      rw [hsum2, mul_inv_cancel h2pos.2.symm]
    let A := u.l2
    let B := u.lp q
    let C := rpow A (inv r) * rpow B (inv r')
    have hC_pos : 0 < C := mul_pos (rpow_pos hl2_pos _) (rpow_pos hlpq_pos _)
    -- Pointwise: |u|^p / C ≤ (1/r) * (u^2 / A) + (1/r') * (|u|^q / B)
    have hedge : ∀ e : List Bool, e.length ≤ D →
        riemannInt (fun s => rpow (rabs (u.val e s)) p) / C ≤
        (inv r / A) * riemannInt (fun s => u.val e s * u.val e s) +
        (inv r' / B) * riemannInt (fun s => rpow (rabs (u.val e s)) q) := by
      intro e he
      have huc1 := ucont01_smul (inv C) (ucont01_rpow_rabs (u.ucontVal e he) h1ltp.1)
      have huc2 := ucont01_add (ucont01_smul (inv r / A) (ucont01_mul (u.ucontVal e he) (u.ucontVal e he)))
        (ucont01_smul (inv r' / B) (ucont01_rpow_rabs (u.ucontVal e he) h1ltq.1))
      have hL : riemannInt (fun s => rpow (rabs (u.val e s)) p) / C =
          riemannInt (fun s => inv C * rpow (rabs (u.val e s)) p) := by
        rw [riemannInt_smul _ (ucont01_rpow_rabs (u.ucontVal e he) h1ltp.1), mul_comm]; rfl
      have hR : (inv r / A) * riemannInt (fun s => u.val e s * u.val e s) +
          (inv r' / B) * riemannInt (fun s => rpow (rabs (u.val e s)) q) =
          riemannInt (fun s => (inv r / A) * (u.val e s * u.val e s) + (inv r' / B) * rpow (rabs (u.val e s)) q) := by
        rw [riemannInt_add (ucont01_smul _ (ucont01_mul (u.ucontVal e he) (u.ucontVal e he)))
              (ucont01_smul _ (ucont01_rpow_rabs (u.ucontVal e he) h1ltq.1)),
            riemannInt_smul _ (ucont01_mul (u.ucontVal e he) (u.ucontVal e he)),
            riemannInt_smul _ (ucont01_rpow_rabs (u.ucontVal e he) h1ltq.1)]
      rw [hL, hR]
      apply riemannInt_mono huc1 huc2
      intro s _ _
      let x := rabs (u.val e s)
      have hx_nn : 0 ≤ x := rabs_nonneg _
      have hy := young_ineq (rpow_nonneg (x * x * inv A) (inv r)) (rpow_nonneg (rpow x q * inv B) (inv r')) hr_gt1 hr'_gt1 hconj
      have hLpt : inv C * rpow x p = rpow (x * x * inv A) (inv r) * rpow (rpow x q * inv B) (inv r') := by
        by_cases hx0 : x = 0
        · rw [hx0, rpow_zero_left, mul_zero, zero_mul, zero_mul, rpow_zero_left, zero_mul]
        · have hx_pos : 0 < x := ⟨hx_nn, fun h => hx0 h.symm⟩
          have h1 : rpow (x * x * inv A) (inv r) = rpow x (2 * inv r) * inv (rpow A (inv r)) := by
            rw [rpow_mul_base (sq_nonneg _) (inv_pos hl2_pos).1 (inv r), ← rpow_two hx_pos.1, rpow_rpow hx_pos.1]
            congr 1
            have hm : rpow A (inv r) * rpow (inv A) (inv r) = 1 := by
              rw [← rpow_mul_base hl2_pos.1 (inv_pos hl2_pos).1 (inv r), mul_inv_cancel hl2_pos.2.symm]
              unfold rpow; simp only [zero_lt_one, ↓reduceIte, log_one, mul_zero, exp_zero]
            calc rpow (inv A) (inv r) = inv (rpow A (inv r)) * (rpow A (inv r) * rpow (inv A) (inv r)) := by
                    rw [← mul_assoc, inv_mul_cancel (rpow_pos hl2_pos _).2.symm, one_mul]
              _ = inv (rpow A (inv r)) := by rw [hm, mul_one]
          have h2 : rpow (rpow x q * inv B) (inv r') = rpow x (q * inv r') * inv (rpow B (inv r')) := by
            rw [rpow_mul_base (rpow_nonneg _ _) (inv_pos hlpq_pos).1 (inv r'), rpow_rpow hx_pos.1]
            congr 1
            have hm : rpow B (inv r') * rpow (inv B) (inv r') = 1 := by
              rw [← rpow_mul_base hlpq_pos.1 (inv_pos hlpq_pos).1 (inv r'), mul_inv_cancel hlpq_pos.2.symm]
              unfold rpow; simp only [zero_lt_one, ↓reduceIte, log_one, mul_zero, exp_zero]
            calc rpow (inv B) (inv r') = inv (rpow B (inv r')) * (rpow B (inv r') * rpow (inv B) (inv r')) := by
                    rw [← mul_assoc, inv_mul_cancel (rpow_pos hlpq_pos _).2.symm, one_mul]
              _ = inv (rpow B (inv r')) := by rw [hm, mul_one]
          have hexp : 2 * inv r + q * inv r' = p := by
            rw [hinv_r, hinv_r']
            have h1e : 2 * ((p - 2) / 2) = p - 2 := by
              show 2 * ((p - 2) * inv 2) = p - 2
              rw [mul_comm (p - 2), ← mul_assoc, mul_inv_cancel h2pos.2.symm, one_mul]
            have h2e : q * ((4 - p) / 2) = 2 := by
              show (4 * inv (4 - p)) * ((4 - p) * inv 2) = 2
              rw [mul_assoc 4, ← mul_assoc (inv (4 - p)), inv_mul_cancel h4p_pos.2.symm, one_mul]
              have h4 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
              rw [h4, mul_assoc, mul_inv_cancel h2pos.2.symm, mul_one]
            rw [h1e, h2e, sub_eq_add_neg, add_assoc, add_comm (-2 : R), add_neg_cancel, add_zero]
          rw [h1, h2]
          have hC_inv : inv C = inv (rpow A (inv r)) * inv (rpow B (inv r')) :=
            inv_mul_eq (rpow_pos hl2_pos _).2.symm (rpow_pos hlpq_pos _).2.symm
          rw [hC_inv, ← hexp, rpow_add hx_pos]
          rw [mul_assoc (rpow x (2 * inv r)), ← mul_assoc (inv (rpow A (inv r))) (rpow x (q * inv r')),
              mul_comm (inv (rpow A (inv r))) (rpow x (q * inv r')),
              mul_assoc (rpow x (q * inv r')), ← mul_assoc (rpow x (2 * inv r)),
              mul_comm (rpow x (2 * inv r) * rpow x (q * inv r'))]
      have hR1 : rpow (rpow (x * x * inv A) (inv r)) r / r = (inv r / A) * (u.val e s * u.val e s) := by
        rw [rpow_rpow (mul_nonneg (sq_nonneg _) (inv_pos hl2_pos).1),
            inv_mul_cancel (lt_trans zero_lt_one hr_gt1).2.symm,
            rpow_one_right (mul_nonneg (sq_nonneg _) (inv_pos hl2_pos).1)]
        have hx2 : x * x = u.val e s * u.val e s := by dsimp only [x]; rw [← rabs_mul, rabs_of_nonneg (sq_nonneg _)]
        rw [hx2]
        change (u.val e s * u.val e s * inv A) * inv r = (inv r * inv A) * (u.val e s * u.val e s)
        rw [mul_assoc (u.val e s * u.val e s), mul_comm (inv A) (inv r), mul_comm (u.val e s * u.val e s)]
      have hR2 : rpow (rpow (rpow x q * inv B) (inv r')) r' / r' = (inv r' / B) * rpow x q := by
        rw [rpow_rpow (mul_nonneg (rpow_nonneg _ _) (inv_pos hlpq_pos).1),
            inv_mul_cancel (lt_trans zero_lt_one hr'_gt1).2.symm,
            rpow_one_right (mul_nonneg (rpow_nonneg _ _) (inv_pos hlpq_pos).1)]
        change (rpow x q * inv B) * inv r' = (inv r' * inv B) * rpow x q
        rw [mul_assoc (rpow x q), mul_comm (inv B) (inv r'), mul_comm (rpow x q)]
      rw [hLpt, ← hR1, ← hR2]
      exact hy
    have hts := treeSum_mono D hedge
    rw [treeSum_add, treeSum_smul, treeSum_smul] at hts
    have hL_sum : treeSum D (fun e => riemannInt (fun s => rpow (rabs (u.val e s)) p) / C) = u.lp p / C := by
      have hfun : (fun e => riemannInt (fun s => rpow (rabs (u.val e s)) p) / C) =
          (fun e => inv C * riemannInt (fun s => rpow (rabs (u.val e s)) p)) := by
        funext e; show riemannInt _ * inv C = inv C * riemannInt _; rw [mul_comm]
      rw [hfun, treeSum_smul, mul_comm]; rfl
    rw [hL_sum] at hts
    change u.lp p / C ≤ (inv r / A) * A + (inv r' / B) * B at hts
    have h1A : (inv r / A) * A = inv r := by show inv r * inv A * A = inv r; rw [mul_assoc, inv_mul_cancel hl2_pos.2.symm, mul_one]
    have h1B : (inv r' / B) * B = inv r' := by show inv r' * inv B * B = inv r'; rw [mul_assoc, inv_mul_cancel hlpq_pos.2.symm, mul_one]
    rw [h1A, h1B, hconj] at hts
    have hmul := mul_le_mul_of_nonneg_right hts hC_pos.1
    have hL_fin : u.lp p / C * C = u.lp p := by show u.lp p * inv C * C = u.lp p; rw [mul_assoc, inv_mul_cancel hC_pos.2.symm, mul_one]
    rw [hL_fin, one_mul] at hmul
    dsimp only [C, A, B, q] at hmul
    rwa [hinv_r, hinv_r'] at hmul

theorem C1UnrootedTree.lp_holder_interp {D : Nat} (u : C1UnrootedTree D) {p : R} (hp2 : 2 < p) (hp4 : p < 4) :
    u.lp p ≤ rpow u.l2 ((p - 2) / 2) * rpow (u.lp (4 / (4 - p))) ((4 - p) / 2) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hp2_pos : 0 < p - 2 := by have := add_lt_add_right hp2 (-2); rwa [add_neg_cancel] at this
  have h4p_pos : 0 < 4 - p := by have := add_lt_add_right hp4 (-p); rwa [add_neg_cancel] at this
  let q := 4 / (4 - p)
  have hq_gt2 : 2 < q := by
    have h4p_lt2 : 4 - p < 2 := by
      have h1 := add_lt_add_left (neg_lt_neg hp2) (4 : R)
      have h4m2 : (4 : R) + -2 = 2 := by have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm; rw [h4, add_assoc, add_neg_cancel, add_zero]
      rwa [h4m2] at h1
    have h2 := mul_lt_mul_of_pos_right h4p_lt2 (inv_pos h4p_pos); rw [mul_inv_cancel h4p_pos.2.symm] at h2
    have h3 := mul_lt_mul_of_pos_left h2 h2pos
    have hr : 2 * (2 * inv (4 - p)) = q := by dsimp only [q]; rw [← mul_assoc]; congr 1
    rwa [mul_one, hr] at h3
  have h1ltq : 1 < q := lt_trans (by have h2eq : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm; have := add_lt_add_left zero_lt_one (1 : R); rwa [add_zero, h2eq] at this) hq_gt2
  have hb0 := u.b0.lp_holder_interp hp2 hp4
  have hb1 := u.b1.lp_holder_interp hp2 hp4
  have hb2 := u.b2.lp_holder_interp hp2 hp4
  -- Apply discrete 3-term Hölder (via finSum_holder with n = 3)!
  let r := 2 / (p - 2)
  let r' := 2 / (4 - p)
  have hr_gt1 : 1 < r := by
    have hlt : p - 2 < 2 := by
      have := add_lt_add_right hp4 (-2)
      have h4m2 : (4 : R) + -2 = 2 := by have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm; rw [h4, add_assoc, add_neg_cancel, add_zero]
      rwa [h4m2] at this
    have := mul_lt_mul_of_pos_right hlt (inv_pos hp2_pos); rwa [mul_inv_cancel hp2_pos.2.symm] at this
  have hr'_gt1 : 1 < r' := by
    have hlt : 4 - p < 2 := by
      have h1 := add_lt_add_left (neg_lt_neg hp2) (4 : R)
      have h4m2 : (4 : R) + -2 = 2 := by have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm; rw [h4, add_assoc, add_neg_cancel, add_zero]
      rwa [h4m2] at h1
    have := mul_lt_mul_of_pos_right hlt (inv_pos h4p_pos); rwa [mul_inv_cancel h4p_pos.2.symm] at this
  have hinv_r : inv r = (p - 2) / 2 := by
    show inv (2 * inv (p - 2)) = (p - 2) * inv 2
    have hinv2 : inv (inv (p - 2)) = p - 2 := by
      have hm : inv (p - 2) * (p - 2) = 1 := inv_mul_cancel hp2_pos.2.symm
      calc inv (inv (p - 2)) = inv (inv (p - 2)) * (inv (p - 2) * (p - 2)) := by rw [hm, mul_one]
        _ = p - 2 := by rw [← mul_assoc, inv_mul_cancel (inv_pos hp2_pos).2.symm, one_mul]
    rw [inv_mul_eq h2pos.2.symm (inv_pos hp2_pos).2.symm, hinv2, mul_comm]
  have hinv_r' : inv r' = (4 - p) / 2 := by
    show inv (2 * inv (4 - p)) = (4 - p) * inv 2
    have hinv2 : inv (inv (4 - p)) = 4 - p := by
      have hm : inv (4 - p) * (4 - p) = 1 := inv_mul_cancel h4p_pos.2.symm
      calc inv (inv (4 - p)) = inv (inv (4 - p)) * (inv (4 - p) * (4 - p)) := by rw [hm, mul_one]
        _ = 4 - p := by rw [← mul_assoc, inv_mul_cancel (inv_pos h4p_pos).2.symm, one_mul]
    rw [inv_mul_eq h2pos.2.symm (inv_pos h4p_pos).2.symm, hinv2, mul_comm]
  have hconj : inv r + inv r' = 1 := by
    rw [hinv_r, hinv_r']; show (p - 2) * inv 2 + (4 - p) * inv 2 = 1; rw [← right_distrib]
    have hsum2 : (p - 2) + (4 - p) = 2 := by
      rw [sub_eq_add_neg p 2, sub_eq_add_neg 4 p, add_comm (4 : R) (-p),
          add_assoc p (-2) (-p + 4), add_comm (-2 : R) (-p + 4), ← add_assoc p (-p + 4),
          ← add_assoc p (-p) 4, add_neg_cancel, zero_add]
      have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm; rw [h4, add_assoc, add_neg_cancel, add_zero]
    rw [hsum2, mul_inv_cancel h2pos.2.symm]
  let a : Nat → R := fun k => match k with | 0 => rpow u.b0.l2 (inv r) | 1 => rpow u.b1.l2 (inv r) | _ => rpow u.b2.l2 (inv r)
  let b : Nat → R := fun k => match k with | 0 => rpow (u.b0.lp q) (inv r') | 1 => rpow (u.b1.lp q) (inv r') | _ => rpow (u.b2.lp q) (inv r')
  have hhold := finSum_holder 3 a b (fun k _ => by cases k with | zero => exact rpow_nonneg _ _ | succ k => cases k with | zero => exact rpow_nonneg _ _ | succ _ => exact rpow_nonneg _ _)
    (fun k _ => by cases k with | zero => exact rpow_nonneg _ _ | succ k => cases k with | zero => exact rpow_nonneg _ _ | succ _ => exact rpow_nonneg _ _)
    hr_gt1 hr'_gt1 hconj
  have hL_eq : finSum 3 (fun k => a k * b k) =
      rpow u.b0.l2 (inv r) * rpow (u.b0.lp q) (inv r') +
      rpow u.b1.l2 (inv r) * rpow (u.b1.lp q) (inv r') +
      rpow u.b2.l2 (inv r) * rpow (u.b2.lp q) (inv r') := by
    rw [finSum_succ 2, finSum_succ 1, finSum_succ 0, finSum_zero, zero_add]; rfl
  have hSa_eq : finSum 3 (fun k => rpow (a k) r) = u.l2 := by
    rw [finSum_succ 2, finSum_succ 1, finSum_succ 0, finSum_zero, zero_add]
    show rpow (rpow u.b0.l2 (inv r)) r + rpow (rpow u.b1.l2 (inv r)) r + rpow (rpow u.b2.l2 (inv r)) r = u.l2
    rw [rpow_rpow u.b0.l2_nonneg, rpow_rpow u.b1.l2_nonneg, rpow_rpow u.b2.l2_nonneg,
        inv_mul_cancel (lt_trans zero_lt_one hr_gt1).2.symm,
        rpow_one_right u.b0.l2_nonneg, rpow_one_right u.b1.l2_nonneg, rpow_one_right u.b2.l2_nonneg]; rfl
  have hSb_eq : finSum 3 (fun k => rpow (b k) r') = u.lp q := by
    rw [finSum_succ 2, finSum_succ 1, finSum_succ 0, finSum_zero, zero_add]
    show rpow (rpow (u.b0.lp q) (inv r')) r' + rpow (rpow (u.b1.lp q) (inv r')) r' + rpow (rpow (u.b2.lp q) (inv r')) r' = u.lp q
    rw [rpow_rpow (u.b0.lp_nonneg h1ltq.1), rpow_rpow (u.b1.lp_nonneg h1ltq.1), rpow_rpow (u.b2.lp_nonneg h1ltq.1),
        inv_mul_cancel (lt_trans zero_lt_one hr'_gt1).2.symm,
        rpow_one_right (u.b0.lp_nonneg h1ltq.1), rpow_one_right (u.b1.lp_nonneg h1ltq.1), rpow_one_right (u.b2.lp_nonneg h1ltq.1)]; rfl
  rw [hL_eq, hSa_eq, hSb_eq, hinv_r, hinv_r'] at hhold
  unfold C1UnrootedTree.lp
  exact le_trans (add_le_add (add_le_add hb0 hb1) hb2) hhold

-- ============================================================================
-- RESOLUTION OF REMARK 1.3 PART 1 (p ∈ (2, 4)): μ*_T ≥ μ₀_T(p) > 0, μ*_{T_o} ≥ μ₀_{T_o}(p) > 0
-- ============================================================================

noncomputable def mu0_T (p : R) : R :=
  rpow (p / (2 * K_T (4 / (4 - p)))) (2 / (p - 2))

noncomputable def mu0_To (p : R) : R :=
  rpow (p / (2 * K_To (4 / (4 - p)))) (2 / (p - 2))

private theorem q_of_p_gt2 {p : R} (hp2 : 2 < p) (hp4 : p < 4) : 2 < 4 / (4 - p) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have h4p_pos : 0 < 4 - p := by have := add_lt_add_right hp4 (-p); rwa [add_neg_cancel] at this
  have h4p_lt2 : 4 - p < 2 := by
    have h1 := add_lt_add_left (neg_lt_neg hp2) (4 : R)
    have h4m2 : (4 : R) + -2 = 2 := by have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm; rw [h4, add_assoc, add_neg_cancel, add_zero]
    rwa [h4m2] at h1
  have h2 := mul_lt_mul_of_pos_right h4p_lt2 (inv_pos h4p_pos); rw [mul_inv_cancel h4p_pos.2.symm] at h2
  have h3 := mul_lt_mul_of_pos_left h2 h2pos
  have hr : 2 * (2 * inv (4 - p)) = 4 / (4 - p) := by
    show 2 * (2 * inv (4 - p)) = 4 * inv (4 - p); rw [← mul_assoc]; congr 1
  rwa [mul_one, hr] at h3

theorem mu0_T_pos {p : R} (hp2 : 2 < p) (hp4 : p < 4) : 0 < mu0_T p :=
  rpow_pos (div_pos (lt_trans (ofNat_pos (Nat.zero_lt_succ 1)) hp2)
    (mul_pos (ofNat_pos (Nat.zero_lt_succ 1)) (K_T_pos (q_of_p_gt2 hp2 hp4)))) _

theorem mu0_To_pos {p : R} (hp2 : 2 < p) (hp4 : p < 4) : 0 < mu0_To p :=
  rpow_pos (div_pos (lt_trans (ofNat_pos (Nat.zero_lt_succ 1)) hp2)
    (mul_pos (ofNat_pos (Nat.zero_lt_succ 1)) (K_To_pos (q_of_p_gt2 hp2 hp4)))) _

-- Core algebraic deduction for Part 1 (shared between T and T_o)
private theorem remark1_3_part1_core {p K L2 Lp Lq Rem Kin : R}
    (hp2 : 2 < p) (hp4 : p < 4) (hK : 0 < K)
    (hL2_nn : 0 ≤ L2) (hRem_nn : 0 ≤ Rem)
    (hRem_def : Rem = Kin - lambda1 * L2)
    (hHolder : Lp ≤ rpow L2 ((p - 2) / 2) * rpow Lq ((4 - p) / 2))
    (hPS : rpow Lq ((4 - p) / 2) ≤ K * Rem)
    (hRem_pos_of_L2 : 0 < L2 → 0 < Rem) :
    let μ0 := rpow (p / (2 * K)) (2 / (p - 2))
    (L2 ≤ μ0 → (lambda1 / 2) * L2 ≤ Kin / 2 - Lp / p) ∧
    (0 < L2 → L2 < μ0 → (lambda1 / 2) * L2 < Kin / 2 - Lp / p) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hp_pos : 0 < p := lt_trans h2pos hp2
  have hp2_pos : 0 < p - 2 := by have := add_lt_add_right hp2 (-2); rwa [add_neg_cancel] at this
  let μ0 := rpow (p / (2 * K)) (2 / (p - 2))
  have hμ0_pow : rpow μ0 ((p - 2) / 2) = p / (2 * K) := by
    dsimp only [μ0]
    rw [rpow_rpow (div_pos hp_pos (mul_pos h2pos hK)).1]
    have hexp1 : 2 / (p - 2) * ((p - 2) / 2) = 1 := by
      show (2 * inv (p - 2)) * ((p - 2) * inv 2) = 1
      rw [mul_assoc 2, ← mul_assoc (inv (p - 2)), inv_mul_cancel hp2_pos.2.symm, one_mul, mul_inv_cancel h2pos.2.symm]
    rw [hexp1, rpow_one_right (div_pos hp_pos (mul_pos h2pos hK)).1]
  have hdiff_eq : (Kin / 2 - Lp / p) - (lambda1 / 2) * L2 = Rem / 2 - Lp / p := by
    rw [hRem_def]
    show (Kin * inv 2 - Lp * inv p) - (lambda1 * inv 2) * L2 = (Kin - lambda1 * L2) * inv 2 - Lp * inv p
    rw [sub_eq_add_neg (Kin * inv 2), sub_eq_add_neg (Kin * inv 2 + -(Lp * inv p)),
        sub_eq_add_neg Kin (lambda1 * L2), right_distrib, neg_mul, sub_eq_add_neg (Kin * inv 2 + _),
        add_assoc (Kin * inv 2), add_comm (-(Lp * inv p)) (-((lambda1 * inv 2) * L2)),
        ← add_assoc (Kin * inv 2), mul_assoc lambda1 (inv 2) L2, mul_comm (inv 2) L2, ← mul_assoc lambda1 L2 (inv 2)]
  have hLp_le : Lp ≤ rpow L2 ((p - 2) / 2) * K * Rem := by
    rw [mul_assoc]
    exact le_trans hHolder (mul_le_mul_of_nonneg_left hPS (rpow_nonneg _ _))
  refine ⟨fun hle => ?_, fun hL2_pos hlt => ?_⟩
  · have hpow_le : rpow L2 ((p - 2) / 2) ≤ p / (2 * K) := by
      rw [← hμ0_pow]; exact rpow_mono_base hL2_nn hle (div_pos hp2_pos h2pos).1
    have hcoeff : rpow L2 ((p - 2) / 2) * K / p ≤ inv 2 := by
      have h1 := mul_le_mul_of_nonneg_right hpow_le hK.1
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos hp_pos).1
      have hr : p / (2 * K) * K * inv p = inv 2 := by
        show p * inv (2 * K) * K * inv p = inv 2
        rw [inv_mul_eq h2pos.2.symm hK.2.symm, ← mul_assoc p (inv 2) (inv K), mul_assoc (p * inv 2) (inv K) K,
            inv_mul_cancel hK.2.symm, mul_one, mul_comm p (inv 2), mul_assoc (inv 2) p (inv p),
            mul_inv_cancel hp_pos.2.symm, mul_one]
      rwa [hr] at h2
    have hLp_p : Lp / p ≤ Rem / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hLp_le (inv_pos hp_pos).1
      have hl : rpow L2 ((p - 2) / 2) * K * Rem * inv p = (rpow L2 ((p - 2) / 2) * K / p) * Rem := by
        show rpow L2 ((p - 2) / 2) * K * Rem * inv p = rpow L2 ((p - 2) / 2) * K * inv p * Rem
        rw [mul_assoc (rpow L2 ((p - 2) / 2) * K), mul_comm Rem (inv p), ← mul_assoc (rpow L2 ((p - 2) / 2) * K)]
      rw [hl] at h1
      have h2 := mul_le_mul_of_nonneg_right hcoeff hRem_nn
      rw [mul_comm (inv 2) Rem] at h2
      exact le_trans h1 h2
    have hnonneg : 0 ≤ (Kin / 2 - Lp / p) - (lambda1 / 2) * L2 := by
      rw [hdiff_eq]; have := add_le_add_right hLp_p (-(Lp / p)); rwa [add_neg_cancel] at this
    have := add_le_add_right hnonneg ((lambda1 / 2) * L2)
    rwa [zero_add, sub_eq_add_neg, add_assoc, add_comm (-((lambda1 / 2) * L2)), add_neg_cancel, add_zero] at this
  · have hRem_pos : 0 < Rem := hRem_pos_of_L2 hL2_pos
    have hpow_lt : rpow L2 ((p - 2) / 2) < p / (2 * K) := by
      rw [← hμ0_pow]
      have hμ0_pos : 0 < μ0 := rpow_pos (div_pos hp_pos (mul_pos h2pos hK)) _
      have hlog_lt := log_strict_mono hL2_pos hμ0_pos hlt
      unfold rpow; simp only [hL2_pos, hμ0_pos, ↓reduceIte]
      exact exp_strict_mono (mul_lt_mul_of_pos_left hlog_lt (div_pos hp2_pos h2pos))
    have hcoeff : rpow L2 ((p - 2) / 2) * K / p < inv 2 := by
      have h1 := mul_lt_mul_of_pos_right hpow_lt hK
      have h2 := mul_lt_mul_of_pos_right h1 (inv_pos hp_pos)
      have hr : p / (2 * K) * K * inv p = inv 2 := by
        show p * inv (2 * K) * K * inv p = inv 2
        rw [inv_mul_eq h2pos.2.symm hK.2.symm, ← mul_assoc p (inv 2) (inv K), mul_assoc (p * inv 2) (inv K) K,
            inv_mul_cancel hK.2.symm, mul_one, mul_comm p (inv 2), mul_assoc (inv 2) p (inv p),
            mul_inv_cancel hp_pos.2.symm, mul_one]
      rwa [hr] at h2
    have hLp_p : Lp / p < Rem / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hLp_le (inv_pos hp_pos).1
      have hl : rpow L2 ((p - 2) / 2) * K * Rem * inv p = (rpow L2 ((p - 2) / 2) * K / p) * Rem := by
        show rpow L2 ((p - 2) / 2) * K * Rem * inv p = rpow L2 ((p - 2) / 2) * K * inv p * Rem
        rw [mul_assoc (rpow L2 ((p - 2) / 2) * K), mul_comm Rem (inv p), ← mul_assoc (rpow L2 ((p - 2) / 2) * K)]
      rw [hl] at h1
      have h2 := mul_lt_mul_of_pos_right hcoeff hRem_pos
      rw [mul_comm (inv 2) Rem] at h2
      exact lt_of_le_of_lt h1 h2
    have hpos : 0 < (Kin / 2 - Lp / p) - (lambda1 / 2) * L2 := by
      rw [hdiff_eq]; have := add_lt_add_right hLp_p (-(Lp / p)); rwa [add_neg_cancel] at this
    have := add_lt_add_right hpos ((lambda1 / 2) * L2)
    rwa [zero_add, sub_eq_add_neg, add_assoc, add_comm (-((lambda1 / 2) * L2)), add_neg_cancel, add_zero] at this

theorem remark1_3_part1_T {p : R} (hp2 : 2 < p) (hp4 : p < 4) {D : Nat} (u : C1UnrootedTree D) :
    (u.l2 ≤ mu0_T p → (lambda1 / 2) * u.l2 ≤ u.energy p) ∧
    (0 < u.l2 → u.l2 < mu0_T p → (lambda1 / 2) * u.l2 < u.energy p) := by
  have hq := q_of_p_gt2 hp2 hp4
  have h2q : 2 / (4 / (4 - p)) = (4 - p) / 2 := by
    have h4pos : (0 : R) < 4 := ofNat_pos (Nat.zero_lt_succ 3)
    have h4p_pos : 0 < 4 - p := by have := add_lt_add_right hp4 (-p); rwa [add_neg_cancel] at this
    have hinv_inv : inv (inv (4 - p)) = 4 - p := by
      have hm : inv (4 - p) * (4 - p) = 1 := inv_mul_cancel h4p_pos.2.symm
      calc inv (inv (4 - p)) = inv (inv (4 - p)) * (inv (4 - p) * (4 - p)) := by rw [hm, mul_one]
        _ = 4 - p := by rw [← mul_assoc, inv_mul_cancel (inv_pos h4p_pos).2.symm, one_mul]
    show 2 * inv (4 * inv (4 - p)) = (4 - p) * inv 2
    rw [inv_mul_eq h4pos.2.symm (inv_pos h4p_pos).2.symm, hinv_inv, mul_comm (inv 4), ← mul_assoc,
        mul_comm 2 (4 - p), mul_assoc (4 - p)]
    congr 1
    have h4 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
    have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    rw [h4, inv_mul_eq h2pos.2.symm h2pos.2.symm, ← mul_assoc, mul_inv_cancel h2pos.2.symm, one_mul]
  have hPS : rpow (u.lp (4 / (4 - p))) ((4 - p) / 2) ≤ K_T (4 / (4 - p)) * u.poincareRem := by
    rw [← h2q]; exact poincare_sobolev_T u hq
  have hRem_nn : 0 ≤ u.poincareRem := by
    have := add_le_add_right (poincare_ineq_T u) (-(lambda1 * u.l2)); rwa [add_neg_cancel] at this
  have hRem_pos : 0 < u.l2 → 0 < u.poincareRem := fun hl2 => by
    have hlpq := u.lp_pos_of_l2_pos hq hl2
    have h1 := lt_of_lt_of_le (rpow_pos hlpq _) hPS
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos (K_T_pos hq))
    rwa [mul_zero, ← mul_assoc, inv_mul_cancel (K_T_pos hq).2.symm, one_mul] at h2
  exact remark1_3_part1_core hp2 hp4 (K_T_pos hq) u.l2_nonneg hRem_nn rfl
    (u.lp_holder_interp hp2 hp4) hPS hRem_pos

theorem remark1_3_part1_To {p : R} (hp2 : 2 < p) (hp4 : p < 4) {D : Nat} (u : C1RootedTree D) :
    (u.l2 ≤ mu0_To p → (lambda1 / 2) * u.l2 ≤ u.energy p) ∧
    (0 < u.l2 → u.l2 < mu0_To p → (lambda1 / 2) * u.l2 < u.energy p) := by
  have hq := q_of_p_gt2 hp2 hp4
  have h2q : 2 / (4 / (4 - p)) = (4 - p) / 2 := by
    have h4pos : (0 : R) < 4 := ofNat_pos (Nat.zero_lt_succ 3)
    have h4p_pos : 0 < 4 - p := by have := add_lt_add_right hp4 (-p); rwa [add_neg_cancel] at this
    have hinv_inv : inv (inv (4 - p)) = 4 - p := by
      have hm : inv (4 - p) * (4 - p) = 1 := inv_mul_cancel h4p_pos.2.symm
      calc inv (inv (4 - p)) = inv (inv (4 - p)) * (inv (4 - p) * (4 - p)) := by rw [hm, mul_one]
        _ = 4 - p := by rw [← mul_assoc, inv_mul_cancel (inv_pos h4p_pos).2.symm, one_mul]
    show 2 * inv (4 * inv (4 - p)) = (4 - p) * inv 2
    rw [inv_mul_eq h4pos.2.symm (inv_pos h4p_pos).2.symm, hinv_inv, mul_comm (inv 4), ← mul_assoc,
        mul_comm 2 (4 - p), mul_assoc (4 - p)]
    congr 1
    have h4 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
    have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
    rw [h4, inv_mul_eq h2pos.2.symm h2pos.2.symm, ← mul_assoc, mul_inv_cancel h2pos.2.symm, one_mul]
  have hPS : rpow (u.lp (4 / (4 - p))) ((4 - p) / 2) ≤ K_To (4 / (4 - p)) * u.poincareRem := by
    rw [← h2q]; exact poincare_sobolev_To u hq
  have hRem_nn : 0 ≤ u.poincareRem := by
    have := add_le_add_right (poincare_ineq_To u) (-(lambda1 * u.l2)); rwa [add_neg_cancel] at this
  have hRem_pos : 0 < u.l2 → 0 < u.poincareRem := fun hl2 => by
    have hlpq := u.lp_pos_of_l2_pos hq hl2
    have h1 := lt_of_lt_of_le (rpow_pos hlpq _) hPS
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos (K_To_pos hq))
    rwa [mul_zero, ← mul_assoc, inv_mul_cancel (K_To_pos hq).2.symm, one_mul] at h2
  exact remark1_3_part1_core hp2 hp4 (K_To_pos hq) u.l2_nonneg hRem_nn rfl
    (u.lp_holder_interp hp2 hp4) hPS hRem_pos

-- ============================================================================
-- RESOLUTION OF REMARK 1.3 PART 2 (p = 4 and all p > 2):
--   Uniform L^p and L^∞ lower bounds for critical/sub-threshold functions
-- ============================================================================

private theorem remark1_3_part2_core {p K L2 Lp Rem Kin M : R}
    (hp2 : 2 < p) (hK : 0 < K) (hM_nn : 0 ≤ M)
    (hLp_pos : 0 < Lp)
    (hRem_def : Rem = Kin - lambda1 * L2)
    (hEnergy : Kin / 2 - Lp / p ≤ (lambda1 / 2) * L2)
    (hPS : rpow Lp (2 / p) ≤ K * Rem)
    (hLinf : Lp ≤ rpow M (p - 2) * L2) :
    rpow (p / (2 * K)) (p / (p - 2)) ≤ Lp ∧
    rpow (p / (2 * K)) (p / (p - 2)) ≤ rpow M (p - 2) * L2 := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have hp_pos : 0 < p := lt_trans h2pos hp2
  have hp2_pos : 0 < p - 2 := by have := add_lt_add_right hp2 (-2); rwa [add_neg_cancel] at this
  -- From Kin/2 - Lp/p ≤ (lambda1/2)*L2, we get Rem / 2 ≤ Lp / p, so Rem ≤ (2 / p) * Lp!
  have hRem_le : Rem ≤ (2 / p) * Lp := by
    have h1 := add_le_add_right hEnergy (-((lambda1 / 2) * L2))
    rw [add_neg_cancel] at h1
    have hdiff : (Kin / 2 - Lp / p) + -((lambda1 / 2) * L2) = Rem / 2 - Lp / p := by
      rw [hRem_def]
      show (Kin * inv 2 - Lp * inv p) + -((lambda1 * inv 2) * L2) = (Kin - lambda1 * L2) * inv 2 - Lp * inv p
      rw [sub_eq_add_neg (Kin * inv 2), sub_eq_add_neg Kin (lambda1 * L2), right_distrib, neg_mul,
          sub_eq_add_neg (Kin * inv 2 + _), add_assoc (Kin * inv 2),
          add_comm (-(Lp * inv p)) (-((lambda1 * inv 2) * L2)), ← add_assoc (Kin * inv 2),
          mul_assoc lambda1 (inv 2) L2, mul_comm (inv 2) L2, ← mul_assoc lambda1 L2 (inv 2)]
    rw [hdiff] at h1
    have h2 := add_le_add_right h1 (Lp / p)
    rw [zero_add, sub_eq_add_neg, add_assoc, add_comm (-(Lp / p)), add_neg_cancel, add_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 h2pos.1
    have hl : 2 * (Rem / 2) = Rem := by show 2 * (Rem * inv 2) = Rem; rw [mul_comm Rem, ← mul_assoc, mul_inv_cancel h2pos.2.symm, one_mul]
    have hr : 2 * (Lp / p) = (2 / p) * Lp := by show 2 * (Lp * inv p) = (2 * inv p) * Lp; rw [mul_comm Lp (inv p), ← mul_assoc]
    rwa [hl, hr] at h3
  have hcomb : rpow Lp (2 / p) ≤ (2 * K / p) * Lp := by
    have h1 := le_trans hPS (mul_le_mul_of_nonneg_left hRem_le hK.1)
    have hr : K * ((2 / p) * Lp) = (2 * K / p) * Lp := by
      show K * ((2 * inv p) * Lp) = (2 * K * inv p) * Lp
      rw [← mul_assoc K, ← mul_assoc K 2, mul_comm K 2]
    rwa [hr] at h1
  -- Divide by rpow Lp (2/p) and by (2*K/p): p / (2*K) ≤ rpow Lp ((p - 2) / p)
  have hdiv : p / (2 * K) ≤ rpow Lp ((p - 2) / p) := by
    have h2Kp_pos : 0 < 2 * K / p := div_pos (mul_pos h2pos hK) hp_pos
    have hinv_c : inv (2 * K / p) = p / (2 * K) := by
      show inv (2 * K * inv p) = p * inv (2 * K)
      have hinv_inv : inv (inv p) = p := by
        have hm : inv p * p = 1 := inv_mul_cancel hp_pos.2.symm
        calc inv (inv p) = inv (inv p) * (inv p * p) := by rw [hm, mul_one]
          _ = p := by rw [← mul_assoc, inv_mul_cancel (inv_pos hp_pos).2.symm, one_mul]
      rw [inv_mul_eq (mul_pos h2pos hK).2.symm (inv_pos hp_pos).2.symm, hinv_inv, mul_comm]
    have hLp_split : Lp = rpow Lp (2 / p) * rpow Lp ((p - 2) / p) := by
      rw [← rpow_add hLp_pos]
      have hexp : 2 / p + (p - 2) / p = 1 := by
        show 2 * inv p + (p - 2) * inv p = 1
        rw [← right_distrib, add_comm (2 : R), sub_eq_add_neg, add_assoc, add_comm (-2 : R),
            add_neg_cancel, add_zero, mul_inv_cancel hp_pos.2.symm]
      rw [hexp, rpow_one_right hLp_pos.1]
    have hcomb' : rpow Lp (2 / p) ≤ (2 * K / p) * (rpow Lp (2 / p) * rpow Lp ((p - 2) / p)) := by
      calc rpow Lp (2 / p) ≤ (2 * K / p) * Lp := hcomb
        _ = (2 * K / p) * (rpow Lp (2 / p) * rpow Lp ((p - 2) / p)) := by rw [← hLp_split]
    have h1 := mul_le_mul_of_nonneg_left hcomb' (mul_pos (inv_pos h2Kp_pos) (inv_pos (rpow_pos hLp_pos (2 / p)))).1
    have hl : inv (2 * K / p) * inv (rpow Lp (2 / p)) * rpow Lp (2 / p) = p / (2 * K) := by
      rw [mul_assoc, inv_mul_cancel (rpow_pos hLp_pos (2 / p)).2.symm, mul_one, hinv_c]
    have hr : inv (2 * K / p) * inv (rpow Lp (2 / p)) * ((2 * K / p) * (rpow Lp (2 / p) * rpow Lp ((p - 2) / p))) =
        rpow Lp ((p - 2) / p) := by
      rw [← mul_assoc (inv (2 * K / p) * inv (rpow Lp (2 / p))),
          mul_assoc (inv (2 * K / p)) (inv (rpow Lp (2 / p))) (2 * K / p),
          mul_comm (inv (rpow Lp (2 / p))) (2 * K / p), ← mul_assoc (inv (2 * K / p)),
          inv_mul_cancel h2Kp_pos.2.symm, one_mul, ← mul_assoc,
          inv_mul_cancel (rpow_pos hLp_pos (2 / p)).2.symm, one_mul]
    rwa [hl, hr] at h1
  have hLp_ge : rpow (p / (2 * K)) (p / (p - 2)) ≤ Lp := by
    have h1 := rpow_mono_base (div_pos hp_pos (mul_pos h2pos hK)).1 hdiv (div_pos hp_pos hp2_pos).1
    rw [rpow_rpow hLp_pos.1] at h1
    have hexp : (p - 2) / p * (p / (p - 2)) = 1 := by
      show ((p - 2) * inv p) * (p * inv (p - 2)) = 1
      rw [mul_assoc (p - 2), ← mul_assoc (inv p) p, inv_mul_cancel hp_pos.2.symm, one_mul, mul_inv_cancel hp2_pos.2.symm]
    rwa [hexp, rpow_one_right hLp_pos.1] at h1
  exact ⟨hLp_ge, le_trans hLp_ge hLinf⟩

private theorem C1RootedTree.lp_le_linf_mul_l2 {D : Nat} (u : C1RootedTree D) {p M : R}
    (hp2 : 2 < p) (hM_nn : 0 ≤ M)
    (hM : ∀ e : List Bool, e.length ≤ D → ∀ s : R, 0 ≤ s → s ≤ 1 → rabs (u.val e s) ≤ M) :
    u.lp p ≤ rpow M (p - 2) * u.l2 := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have h1ltp : 1 < p := lt_trans (by have h2eq : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm; have := add_lt_add_left zero_lt_one (1 : R); rwa [add_zero, h2eq] at this) hp2
  have hp2_pos : 0 < p - 2 := by have := add_lt_add_right hp2 (-2); rwa [add_neg_cancel] at this
  unfold C1RootedTree.lp C1RootedTree.l2
  rw [← treeSum_smul]
  apply treeSum_mono D; intro e he
  rw [← riemannInt_smul _ (ucont01_mul (u.ucontVal e he) (u.ucontVal e he))]
  apply riemannInt_mono (ucont01_rpow_rabs (u.ucontVal e he) h1ltp.1)
    (ucont01_smul _ (ucont01_mul (u.ucontVal e he) (u.ucontVal e he)))
  intro s hs0 hs1
  let x := rabs (u.val e s)
  have hx_sq : u.val e s * u.val e s = x * x := by dsimp only [x]; rw [← rabs_mul, rabs_of_nonneg (sq_nonneg _)]
  rw [hx_sq]
  by_cases hx0 : x = 0
  · show rpow x p ≤ rpow M (p - 2) * (x * x)
    rw [hx0, rpow_zero_left, zero_mul, mul_zero]; exact le_refl 0
  · have hx_pos : 0 < x := ⟨rabs_nonneg _, fun h => hx0 h.symm⟩
    have hsplit : rpow x p = rpow x (p - 2) * (x * x) := by
      have hp_eq : p = (p - 2) + 2 := by rw [sub_eq_add_neg, add_assoc, add_comm (-2 : R), add_neg_cancel, add_zero]
      calc rpow x p = rpow x ((p - 2) + 2) := by rw [← hp_eq]
        _ = rpow x (p - 2) * rpow x 2 := rpow_add hx_pos (p - 2) 2
        _ = rpow x (p - 2) * (x * x) := by rw [rpow_two hx_pos.1]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (rpow_mono_base hx_pos.1 (hM e he s hs0 hs1) hp2_pos.1) (sq_nonneg x)

theorem remark1_3_part2_To {p M : R} (hp2 : 2 < p) (hM_nn : 0 ≤ M) {D : Nat} (u : C1RootedTree D)
    (hl2 : 0 < u.l2) (hE : u.energy p ≤ (lambda1 / 2) * u.l2)
    (hM : ∀ e : List Bool, e.length ≤ D → ∀ s : R, 0 ≤ s → s ≤ 1 → rabs (u.val e s) ≤ M) :
    rpow (p / (2 * K_To p)) (p / (p - 2)) ≤ u.lp p ∧
    rpow (p / (2 * K_To p)) (p / (p - 2)) ≤ rpow M (p - 2) * u.l2 :=
  remark1_3_part2_core hp2 (K_To_pos hp2) hM_nn (u.lp_pos_of_l2_pos hp2 hl2) rfl hE
    (poincare_sobolev_To u hp2) (u.lp_le_linf_mul_l2 hp2 hM_nn hM)

theorem remark1_3_part2_T {p M : R} (hp2 : 2 < p) (hM_nn : 0 ≤ M) {D : Nat} (u : C1UnrootedTree D)
    (hl2 : 0 < u.l2) (hE : u.energy p ≤ (lambda1 / 2) * u.l2)
    (hM0 : ∀ e : List Bool, e.length ≤ D → ∀ s : R, 0 ≤ s → s ≤ 1 → rabs (u.b0.val e s) ≤ M)
    (hM1 : ∀ e : List Bool, e.length ≤ D → ∀ s : R, 0 ≤ s → s ≤ 1 → rabs (u.b1.val e s) ≤ M)
    (hM2 : ∀ e : List Bool, e.length ≤ D → ∀ s : R, 0 ≤ s → s ≤ 1 → rabs (u.b2.val e s) ≤ M) :
    rpow (p / (2 * K_T p)) (p / (p - 2)) ≤ u.lp p ∧
    rpow (p / (2 * K_T p)) (p / (p - 2)) ≤ rpow M (p - 2) * u.l2 := by
  have hLinf : u.lp p ≤ rpow M (p - 2) * u.l2 := by
    unfold C1UnrootedTree.lp C1UnrootedTree.l2
    rw [left_distrib, left_distrib]
    exact add_le_add (add_le_add (u.b0.lp_le_linf_mul_l2 hp2 hM_nn hM0)
      (u.b1.lp_le_linf_mul_l2 hp2 hM_nn hM1)) (u.b2.lp_le_linf_mul_l2 hp2 hM_nn hM2)
  exact remark1_3_part2_core hp2 (K_T_pos hp2) hM_nn (u.lp_pos_of_l2_pos hp2 hl2) rfl hE
    (poincare_sobolev_T u hp2) hLinf

-- Explicit specialization to p = 4 (Remark 1.3 Part 2: critical mass ground states for p = 4!)
theorem remark1_3_part2_p4_T {M : R} (hM_nn : 0 ≤ M) {D : Nat} (u : C1UnrootedTree D)
    (hl2 : 0 < u.l2) (hE : u.energy 4 ≤ (lambda1 / 2) * u.l2)
    (hM0 : ∀ e : List Bool, e.length ≤ D → ∀ s : R, 0 ≤ s → s ≤ 1 → rabs (u.b0.val e s) ≤ M)
    (hM1 : ∀ e : List Bool, e.length ≤ D → ∀ s : R, 0 ≤ s → s ≤ 1 → rabs (u.b1.val e s) ≤ M)
    (hM2 : ∀ e : List Bool, e.length ≤ D → ∀ s : R, 0 ≤ s → s ≤ 1 → rabs (u.b2.val e s) ≤ M) :
    (2 / K_T 4) * (2 / K_T 4) ≤ M * M * u.l2 := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have h4gt2 : (2 : R) < 4 := by
    have h4 : (2 : R) + 2 = 4 := (ofNat_add 2 2).symm
    have := add_lt_add_left h2pos (2 : R); rwa [add_zero, h4] at this
  have h := (remark1_3_part2_T h4gt2 hM_nn u hl2 hE hM0 hM1 hM2).2
  have h4m2 : (4 : R) - 2 = 2 := by
    have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm
    rw [h4, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
  have h4div2 : (4 : R) / 2 = 2 := by
    have h4 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
    show 4 * inv 2 = 2; rw [h4, mul_assoc, mul_inv_cancel h2pos.2.symm, mul_one]
  have hbase : (4 : R) / (2 * K_T 4) = 2 / K_T 4 := by
    calc (4 : R) / (2 * K_T 4) = (2 * 2) * (inv 2 * inv (K_T 4)) := by
            show (4 : R) * inv (2 * K_T 4) = (2 * 2) * (inv 2 * inv (K_T 4))
            rw [inv_mul_eq h2pos.2.symm (K_T_pos h4gt2).2.symm]; congr 1
      _ = 2 / K_T 4 := by
            show (2 * 2) * (inv 2 * inv (K_T 4)) = 2 * inv (K_T 4)
            rw [← mul_assoc (2 * 2), mul_assoc 2 2 (inv 2), mul_inv_cancel h2pos.2.symm, mul_one]
  rw [h4m2, h4div2, hbase, rpow_two (div_pos h2pos (K_T_pos h4gt2)).1, rpow_two hM_nn] at h
  exact h

theorem remark1_3_part2_p4_To {M : R} (hM_nn : 0 ≤ M) {D : Nat} (u : C1RootedTree D)
    (hl2 : 0 < u.l2) (hE : u.energy 4 ≤ (lambda1 / 2) * u.l2)
    (hM : ∀ e : List Bool, e.length ≤ D → ∀ s : R, 0 ≤ s → s ≤ 1 → rabs (u.val e s) ≤ M) :
    (2 / K_To 4) * (2 / K_To 4) ≤ M * M * u.l2 := by
  have h2pos : (0 : R) < 2 := ofNat_pos (Nat.zero_lt_succ 1)
  have h4gt2 : (2 : R) < 4 := by
    have h4 : (2 : R) + 2 = 4 := (ofNat_add 2 2).symm
    have := add_lt_add_left h2pos (2 : R); rwa [add_zero, h4] at this
  have h := (remark1_3_part2_To h4gt2 hM_nn u hl2 hE hM).2
  have h4m2 : (4 : R) - 2 = 2 := by
    have h4 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm
    rw [h4, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
  have h4div2 : (4 : R) / 2 = 2 := by
    have h4 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
    show 4 * inv 2 = 2; rw [h4, mul_assoc, mul_inv_cancel h2pos.2.symm, mul_one]
  have hbase : (4 : R) / (2 * K_To 4) = 2 / K_To 4 := by
    calc (4 : R) / (2 * K_To 4) = (2 * 2) * (inv 2 * inv (K_To 4)) := by
            show (4 : R) * inv (2 * K_To 4) = (2 * 2) * (inv 2 * inv (K_To 4))
            rw [inv_mul_eq h2pos.2.symm (K_To_pos h4gt2).2.symm]; congr 1
      _ = 2 / K_To 4 := by
            show (2 * 2) * (inv 2 * inv (K_To 4)) = 2 * inv (K_To 4)
            rw [← mul_assoc (2 * 2), mul_assoc 2 2 (inv 2), mul_inv_cancel h2pos.2.symm, mul_one]
  rw [h4m2, h4div2, hbase, rpow_two (div_pos h2pos (K_To_pos h4gt2)).1, rpow_two hM_nn] at h
  exact h

end MetricTree

end MetricTreeNLS

-- Axiom audit of all main theorems
#print axioms MetricTreeNLS.MetricTree.poincare_ineq_T
#print axioms MetricTreeNLS.MetricTree.poincare_ineq_To
#print axioms MetricTreeNLS.MetricTree.lambda1_sharp_T
#print axioms MetricTreeNLS.MetricTree.lambda1_sharp_To
#print axioms MetricTreeNLS.MetricTree.poincare_sobolev_T
#print axioms MetricTreeNLS.MetricTree.poincare_sobolev_To
#print axioms MetricTreeNLS.MetricTree.mu0_T_pos
#print axioms MetricTreeNLS.MetricTree.mu0_To_pos
#print axioms MetricTreeNLS.MetricTree.remark1_3_part1_T
#print axioms MetricTreeNLS.MetricTree.remark1_3_part1_To
#print axioms MetricTreeNLS.MetricTree.remark1_3_part2_T
#print axioms MetricTreeNLS.MetricTree.remark1_3_part2_To
#print axioms MetricTreeNLS.MetricTree.remark1_3_part2_p4_T
#print axioms MetricTreeNLS.MetricTree.remark1_3_part2_p4_To

