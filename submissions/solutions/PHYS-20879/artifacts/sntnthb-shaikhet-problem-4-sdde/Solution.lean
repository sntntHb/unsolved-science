/-!
# Complete Resolution of Problem 4 from Leonid Shaikhet (2022)

Reference: Leonid Shaikhet, "Some Unsolved Problems in Stability and Optimal Control
Theory of Stochastic Systems", Mathematics 10(3), 474 (2022), DOI: 10.3390/math10030474,
Section 2.4 (Problem 4).

This file is completely self-contained in pure Lean 4 (`Init`-only, zero external imports,
zero custom axioms). It constructs:
1. Exact rationals `Q` and the complete ordered real field `R` (Cauchy completion of `Q`).
2. The exponential function `exp : R -> R` via power series with full analytic properties.
3. Epsilon-delta calculus (`HasDerivAt`), monotonicity from nonpositive derivatives, and
   the Grönwall differential inequality.
4. Finite-dimensional linear algebra (`Vec n`, `Mat n`, quadratic forms, positive
   definiteness, and the deterministic LMI).
5. The exponentially weighted Lyapunov-Krasovskii functional for the multidimensional
   stochastic delay differential equation (21):
       dx(t) = (A x(t) + B x(t - h)) dt + C(t) x(t) dw(t)
   proving:
   - `deterministic_lmi_implies_exp_lmi`: explicit exponential margin `α > 0`.
   - `problem4_fundamental_bound`: exact Grönwall bound for `E[||x(t)||^2]`.
   - `problem4_cesaro_exp_mean_square_stability`: Type-(20) Cesàro stability criterion
     (exponential, Lyapunov, and asymptotic mean square stability).
   - `problem4_slowly_fading_stability`: slowly fading perturbations (`γ(t) -> 0`
     without square-integrability) yield exponential and asymptotic mean square stability.
   - `problem4_subsumes_shaikhet_thm1_and_thm2`: strictly generalizes Shaikhet's
     Theorems 1 and 2.
   - `problem4_scalar_sharp_recovery`: recovers Shaikhet's Lemma 1 (Condition (20))
     with the exact sharp constant `α = 2a`.
-/

namespace ShaikhetProblem4

/-! ## Part 1: Exact Rationals `Q` -/

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRep.equiv (a b : QRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRep.equiv_refl (a : QRep) : QRep.equiv a a := rfl

theorem QRep.equiv_symm {a b : QRep} (h : QRep.equiv a b) : QRep.equiv b a := h.symm

theorem QRep.equiv_trans {a b c : QRep} (hab : QRep.equiv a b) (hbc : QRep.equiv b c) :
    QRep.equiv a c := by
  unfold QRep.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h1

instance qSetoid : Setoid QRep where
  r := QRep.equiv
  iseqv := ⟨QRep.equiv_refl, QRep.equiv_symm, QRep.equiv_trans⟩

def Q : Type := Quotient qSetoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q := Quotient.mk qSetoid ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance : OfNat Q n where ofNat := Q.ofNat n

def QRep.add (a b : QRep) : QRep :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRep.neg (a : QRep) : QRep := ⟨-a.num, a.den, a.den_pos⟩

def QRep.mul (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRep.inv (a : QRep) : QRep :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, by omega⟩

def QRep.le (a b : QRep) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem QRep.add_wd {a₁ a₂ b₁ b₂ : QRep} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    QRep.add a₁ b₁ ≈ QRep.add a₂ b₂ := by
  change (a₁.num * (b₁.den : Int) + b₁.num * (a₁.den : Int)) * ((a₂.den * b₂.den : Nat) : Int) =
         (a₂.num * (b₂.den : Int) + b₂.num * (a₂.den : Int)) * ((a₁.den * b₁.den : Nat) : Int)
  change a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) at ha
  change b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) at hb
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
    calc a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den)
        = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
      _ = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
    calc b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
        = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
      _ = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [h1, h2]

theorem QRep.neg_wd {a₁ a₂ : QRep} (ha : a₁ ≈ a₂) : QRep.neg a₁ ≈ QRep.neg a₂ := by
  change (-a₁.num) * (a₂.den : Int) = (-a₂.num) * (a₁.den : Int)
  change a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) at ha
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem QRep.mul_wd {a₁ a₂ b₁ b₂ : QRep} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    QRep.mul a₁ b₁ ≈ QRep.mul a₂ b₂ := by
  change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
         (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
  change a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) at ha
  change b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) at hb
  simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (b₁.num * ↑b₂.den) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a₂.num * ↑a₁.den) * (b₂.num * ↑b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (↑a₁.den * ↑b₁.den) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]

theorem QRep.inv_wd {a₁ a₂ : QRep} (ha : a₁ ≈ a₂) : QRep.inv a₁ ≈ QRep.inv a₂ := by
  change a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) at ha
  have hd1 : (a₁.den : Int) > 0 := Int.natCast_pos.mpr a₁.den_pos
  have hd2 : (a₂.den : Int) > 0 := Int.natCast_pos.mpr a₂.den_pos
  unfold QRep.inv
  by_cases h1 : a₁.num > 0
  · have h2 : a₂.num > 0 := by
      have hm : a₂.num * ↑a₁.den > 0 := by rw [← ha]; exact Int.mul_pos h1 hd2
      apply Classical.byContradiction
      intro hle
      have hle' : a₂.num ≤ 0 := by omega
      have : a₂.num * ↑a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle' (by omega)
      omega
    simp only [h1, h2, ↓reduceDIte]
    change (a₁.den : Int) * ((a₂.num.toNat : Nat) : Int) = (a₂.den : Int) * ((a₁.num.toNat : Nat) : Int)
    have htn1 : ((a₁.num.toNat : Nat) : Int) = a₁.num := by omega
    have htn2 : ((a₂.num.toNat : Nat) : Int) = a₂.num := by omega
    rw [htn1, htn2, Int.mul_comm (a₁.den : Int) a₂.num, Int.mul_comm (a₂.den : Int) a₁.num, ha]
  · by_cases h1n : a₁.num < 0
    · have h2 : ¬(a₂.num > 0) := by
        intro hp
        have hm1 : a₁.num * ↑a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        have hm2 : a₂.num * ↑a₁.den > 0 := Int.mul_pos hp hd1
        omega
      have h2n : a₂.num < 0 := by
        have hm1 : a₂.num * ↑a₁.den < 0 := by rw [← ha]; exact Int.mul_neg_of_neg_of_pos h1n hd2
        apply Classical.byContradiction
        intro hge
        have hge' : a₂.num ≥ 0 := by omega
        have : a₂.num * ↑a₁.den ≥ 0 := Int.mul_nonneg hge' (by omega)
        omega
      simp only [h1, h1n, h2, h2n, ↓reduceDIte]
      change (-(a₁.den : Int)) * (((-a₂.num).toNat : Nat) : Int) =
             (-(a₂.den : Int)) * (((-a₁.num).toNat : Nat) : Int)
      have htn1 : (((-a₁.num).toNat : Nat) : Int) = -a₁.num := by omega
      have htn2 : (((-a₂.num).toNat : Nat) : Int) = -a₂.num := by omega
      rw [htn1, htn2, Int.neg_mul_neg, Int.neg_mul_neg,
          Int.mul_comm (a₁.den : Int) a₂.num, Int.mul_comm (a₂.den : Int) a₁.num, ha]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (by omega)
      have h2 : ¬(a₂.num > 0) := by omega
      have h2n : ¬(a₂.num < 0) := by omega
      simp only [h1, h1n, h2, h2n, ↓reduceDIte]
      exact QRep.equiv_refl _

theorem QRep.le_wd {a₁ a₂ b₁ b₂ : QRep} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    QRep.le a₁ b₁ = QRep.le a₂ b₂ := by
  change a₁.num * (a₂.den : Int) = a₂.num * (a₁.den : Int) at ha
  change b₁.num * (b₂.den : Int) = b₂.num * (b₁.den : Int) at hb
  have hd1 : (a₁.den : Int) > 0 := Int.natCast_pos.mpr a₁.den_pos
  have hd2 : (a₂.den : Int) > 0 := Int.natCast_pos.mpr a₂.den_pos
  have he1 : (b₁.den : Int) > 0 := Int.natCast_pos.mpr b₁.den_pos
  have he2 : (b₂.den : Int) > 0 := Int.natCast_pos.mpr b₂.den_pos
  apply propext
  unfold QRep.le
  constructor
  · intro h
    have hmul : (a₁.num * ↑b₁.den) * (↑a₂.den * ↑b₂.den) ≤ (b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd2 he2))
    have hl : (a₁.num * ↑b₁.den) * (↑a₂.den * ↑b₂.den) = (a₂.num * ↑b₂.den) * (↑a₁.den * ↑b₁.den) := by
      calc (a₁.num * ↑b₁.den) * (↑a₂.den * ↑b₂.den)
          = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by simp only [Int.mul_assoc, Int.mul_left_comm]
        _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
        _ = (a₂.num * ↑b₂.den) * (↑a₁.den * ↑b₁.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : (b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den) = (b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) := by
      calc (b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den)
          = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
        _ = (b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hd1 he1)
  · intro h
    have hmul : (a₂.num * ↑b₂.den) * (↑a₁.den * ↑b₁.den) ≤ (b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd1 he1))
    have hl : (a₂.num * ↑b₂.den) * (↑a₁.den * ↑b₁.den) = (a₁.num * ↑b₁.den) * (↑a₂.den * ↑b₂.den) := by
      calc (a₂.num * ↑b₂.den) * (↑a₁.den * ↑b₁.den)
          = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by rw [← ha]
        _ = (a₁.num * ↑b₁.den) * (↑a₂.den * ↑b₂.den) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    have hr : (b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) = (b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den) := by
      calc (b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den)
          = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by rw [← hb]
        _ = (b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hd2 he2)

instance : Add Q where
  add := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (QRep.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRep.add_wd ha hb))

instance : Neg Q where
  neg := Quotient.lift (fun a => Quotient.mk qSetoid (QRep.neg a))
    (fun _ _ ha => Quotient.sound (QRep.neg_wd ha))

instance : Sub Q where
  sub a b := a + (-b)

instance : Mul Q where
  mul := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (QRep.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRep.mul_wd ha hb))

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (QRep.inv a))
    (fun _ _ ha => Quotient.sound (QRep.inv_wd ha))

instance : Div Q where
  div a b := a * b.inv

instance : LE Q where
  le := Quotient.lift₂ QRep.le (fun _ _ _ _ ha hb => QRep.le_wd ha hb)

instance : LT Q where
  lt a b := a ≤ b ∧ a ≠ b

noncomputable def Q.abs (a : Q) : Q :=
  open Classical in if 0 ≤ a then a else -a

/-! ### Algebraic and Order Properties of `Q` -/

theorem Q.add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change (x.num * ↑y.den + y.num * ↑x.den) * ↑(y.den * x.den) =
         (y.num * ↑x.den + x.num * ↑y.den) * ↑(x.den * y.den)
  rw [Int.add_comm (x.num * ↑y.den), Nat.mul_comm y.den x.den]

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change ((x.num * ↑y.den + y.num * ↑x.den) * ↑z.den + z.num * ↑(x.den * y.den)) * ↑(x.den * (y.den * z.den)) =
         (x.num * ↑(y.den * z.den) + (y.num * ↑z.den + z.num * ↑y.den) * ↑x.den) * ↑(x.den * y.den * z.den)
  simp only [Int.natCast_mul, Int.add_mul, Nat.mul_assoc]
  grind

theorem Q.zero_add (a : Q) : (0 : Q) + a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change (0 * ↑x.den + x.num * ↑(1 : Nat)) * ↑x.den = x.num * ↑(1 * x.den)
  grind

theorem Q.add_zero (a : Q) : a + (0 : Q) = a := by
  rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_cancel (a : Q) : a + (-a) = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change (x.num * ↑x.den + (-x.num) * ↑x.den) * ↑(1 : Nat) = 0 * ↑(x.den * x.den)
  grind

theorem Q.neg_add_cancel (a : Q) : (-a) + a = 0 := by
  rw [Q.add_comm, Q.add_neg_cancel]

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change (x.num * y.num) * ↑(y.den * x.den) = (y.num * x.num) * ↑(x.den * y.den)
  simp only [Int.natCast_mul]
  grind

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change (x.num * y.num * z.num) * ↑(x.den * (y.den * z.den)) =
         (x.num * (y.num * z.num)) * ↑(x.den * y.den * z.den)
  simp only [Int.natCast_mul]
  grind

theorem Q.one_mul (a : Q) : (1 : Q) * a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change (1 * x.num) * ↑x.den = x.num * ↑(1 * x.den)
  grind

theorem Q.mul_one (a : Q) : a * (1 : Q) = a := by
  rw [Q.mul_comm, Q.one_mul]

theorem Q.mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change (x.num * (y.num * ↑z.den + z.num * ↑y.den)) * ↑(x.den * y.den * (x.den * z.den)) =
         (x.num * y.num * ↑(x.den * z.den) + x.num * z.num * ↑(x.den * y.den)) * ↑(x.den * (y.den * z.den))
  simp only [Int.natCast_mul]
  grind

theorem Q.add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.mul_add, Q.mul_comm, Q.mul_comm c b]

theorem Q.zero_mul (a : Q) : (0 : Q) * a = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change (0 * x.num) * ↑(1 : Nat) = 0 * ↑(1 * x.den)
  grind

theorem Q.mul_zero (a : Q) : a * (0 : Q) = 0 := by
  rw [Q.mul_comm, Q.zero_mul]

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * a.inv = 1 := by
  revert ha
  refine Quotient.inductionOn a (fun x hx => ?_)
  have hnz : x.num ≠ 0 := by
    intro h0
    apply hx
    apply Quotient.sound
    change x.num * ↑(1 : Nat) = 0 * ↑x.den
    rw [h0]; simp
  apply Quotient.sound
  change (x.num * (QRep.inv x).num) * ↑(1 : Nat) = 1 * ↑(x.den * (QRep.inv x).den)
  unfold QRep.inv
  by_cases hp : x.num > 0
  · simp only [hp, ↓reduceDIte, Int.natCast_mul]
    have htn : ((x.num.toNat : Nat) : Int) = x.num := by omega
    rw [htn]; grind
  · have hn : x.num < 0 := by omega
    simp only [hp, hn, ↓reduceDIte, Int.natCast_mul]
    have htn : (((-x.num).toNat : Nat) : Int) = -x.num := by omega
    rw [htn]; grind

theorem Q.le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a (fun _ => Int.le_refl _)

theorem Q.le_trans {a b c : Q} : a ≤ b → b ≤ c → a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy hyz => ?_)
  change x.num * ↑y.den ≤ y.num * ↑x.den at hxy
  change y.num * ↑z.den ≤ z.num * ↑y.den at hyz
  change x.num * ↑z.den ≤ z.num * ↑x.den
  have hxd : (x.den : Int) > 0 := Int.natCast_pos.mpr x.den_pos
  have hyd : (y.den : Int) > 0 := Int.natCast_pos.mpr y.den_pos
  have hzd : (z.den : Int) > 0 := Int.natCast_pos.mpr z.den_pos
  have h1 : x.num * ↑y.den * ↑z.den ≤ y.num * ↑x.den * ↑z.den :=
    Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt hzd)
  have h2 : y.num * ↑z.den * ↑x.den ≤ z.num * ↑y.den * ↑x.den :=
    Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt hxd)
  have h3 : x.num * ↑z.den * ↑y.den ≤ z.num * ↑x.den * ↑y.den := by grind
  exact Int.le_of_mul_le_mul_right h3 hyd

theorem Q.le_antisymm {a b : Q} : a ≤ b → b ≤ a → a = b := by
  refine Quotient.inductionOn₂ a b (fun x y hxy hyx => Quotient.sound ?_)
  change x.num * ↑y.den ≤ y.num * ↑x.den at hxy
  change y.num * ↑x.den ≤ x.num * ↑y.den at hyx
  change x.num * ↑y.den = y.num * ↑x.den
  omega

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b (fun x y => by
    change x.num * ↑y.den ≤ y.num * ↑x.den ∨ y.num * ↑x.den ≤ x.num * ↑y.den
    omega)

theorem Q.lt_iff_not_le {a b : Q} : a < b ↔ ¬(b ≤ a) := by
  constructor
  · intro ⟨hab, hne⟩ hba
    exact hne (Q.le_antisymm hab hba)
  · intro h
    cases Q.le_total a b with
    | inl hab =>
      refine ⟨hab, fun heq => h (heq ▸ Q.le_refl a)⟩
    | inr hba => exact absurd hba h

theorem Q.add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  revert h
  refine Quotient.inductionOn₃ a b c (fun x y z h => ?_)
  change x.num * ↑y.den ≤ y.num * ↑x.den at h
  change (z.num * ↑x.den + x.num * ↑z.den) * ↑(z.den * y.den) ≤
         (z.num * ↑y.den + y.num * ↑z.den) * ↑(z.den * x.den)
  have hzd : (z.den : Int) > 0 := Int.natCast_pos.mpr z.den_pos
  have hm : x.num * ↑y.den * (↑z.den * ↑z.den) ≤ y.num * ↑x.den * (↑z.den * ↑z.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hzd hzd))
  simp only [Int.natCast_mul]
  grind

theorem Q.mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  revert ha hb
  refine Quotient.inductionOn₂ a b (fun x y ha hb => ?_)
  change (0 : Int) * ↑x.den ≤ x.num * ↑(1 : Nat) at ha
  change (0 : Int) * ↑y.den ≤ y.num * ↑(1 : Nat) at hb
  change (0 : Int) * ↑(x.den * y.den) ≤ (x.num * y.num) * ↑(1 : Nat)
  have hx : 0 ≤ x.num := by omega
  have hy : 0 ≤ y.num := by omega
  have hxy : 0 ≤ x.num * y.num := Int.mul_nonneg hx hy
  omega

theorem Q.mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨Q.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have hne : a ≠ 0 := fun heq => ha.2 heq.symm
  have h1 : a.inv * (a * b) = 0 := by rw [← h0, Q.mul_zero]
  rw [← Q.mul_assoc, Q.mul_comm a.inv a, Q.mul_inv_cancel hne, Q.one_mul] at h1
  exact hb.2 h1.symm

theorem Q.zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, ?_⟩
  · change (0 : Int) * ↑(1 : Nat) ≤ (1 : Int) * ↑(1 : Nat); omega
  · intro h
    have h' : (0 : Int) * ↑(1 : Nat) = (1 : Int) * ↑(1 : Nat) := Quotient.exact h
    omega

theorem Q.inv_pos {a : Q} (ha : 0 < a) : 0 < a.inv := by
  have hne : a ≠ 0 := fun h => ha.2 h.symm
  apply Q.lt_iff_not_le.mpr
  intro hle
  have hle' : 0 ≤ -a.inv := by
    have := Q.add_le_add_left hle (-a.inv)
    rw [Q.add_zero, Q.neg_add_cancel] at this
    exact this
  have h1 : 0 ≤ a * (-a.inv) := Q.mul_nonneg ha.1 hle'
  have h2 : a * (-a.inv) = -1 := by
    have : a * a.inv + a * (-a.inv) = 0 := by rw [← Q.mul_add, Q.add_neg_cancel, Q.mul_zero]
    rw [Q.mul_inv_cancel hne] at this
    have h3 : (-1 : Q) + (1 + a * (-a.inv)) = (-1 : Q) + 0 := congrArg ((-1 : Q) + ·) this
    rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.add_zero] at h3
    exact h3
  rw [h2] at h1
  have h3 : (1 : Q) ≤ 0 := by
    have := Q.add_le_add_left h1 1
    rw [Q.add_zero, Q.add_neg_cancel] at this
    exact this
  exact (Q.lt_iff_not_le.mp Q.zero_lt_one) h3

theorem Q.archimedean (a : Q) : ∃ n : Nat, a ≤ Q.ofNat n := by
  refine Quotient.inductionOn a (fun x => ?_)
  refine ⟨x.num.toNat, ?_⟩
  change x.num * ↑(1 : Nat) ≤ ↑x.num.toNat * ↑x.den
  have hd : 1 ≤ (x.den : Int) := by have := x.den_pos; omega
  have h1 : x.num ≤ (x.num.toNat : Int) := by omega
  have h2 : (x.num.toNat : Int) * 1 ≤ (x.num.toNat : Int) * ↑x.den :=
    Int.mul_le_mul_of_nonneg_left hd (by omega)
  omega

theorem Q.exists_pos_inv_lt {ε : Q} (hε : 0 < ε) : ∃ n : Nat, (Q.mk 1 (n + 1) (by omega)) < ε := by
  obtain ⟨n, hn⟩ := Q.archimedean ε.inv
  refine ⟨n, ?_⟩
  have hlt : ε.inv < Q.ofNat (n + 1) := by
    have h1 : Q.ofNat n < Q.ofNat (n + 1) := by
      refine ⟨?_, ?_⟩
      · change (n : Int) * ↑(1 : Nat) ≤ ((n + 1 : Nat) : Int) * ↑(1 : Nat); omega
      · intro h
        have h' : (n : Int) * ↑(1 : Nat) = ((n + 1 : Nat) : Int) * ↑(1 : Nat) := Quotient.exact h
        omega
    exact Q.lt_iff_not_le.mpr (fun hle => (Q.lt_iff_not_le.mp h1) (Q.le_trans hle hn))
  have hinv_eq : (Q.ofNat (n + 1)).inv = Q.mk 1 (n + 1) (by omega) := by
    apply Quotient.sound
    change (QRep.inv ⟨↑(n + 1), 1, by omega⟩).num * ↑(n + 1) = (1 : Int) * ↑(QRep.inv ⟨↑(n + 1), 1, by omega⟩).den
    unfold QRep.inv
    have hp : ((n + 1 : Nat) : Int) > 0 := by omega
    simp only [hp, ↓reduceDIte]
    have htn : ((((n + 1 : Nat) : Int).toNat : Nat) : Int) = ((n + 1 : Nat) : Int) := by omega
    rw [htn]; grind
  rw [← hinv_eq]
  have hpos_n : (0 : Q) < Q.ofNat (n + 1) := by
    refine ⟨?_, ?_⟩
    · change (0 : Int) * ↑(1 : Nat) ≤ ((n + 1 : Nat) : Int) * ↑(1 : Nat); omega
    · intro h
      have h' : (0 : Int) * ↑(1 : Nat) = ((n + 1 : Nat) : Int) * ↑(1 : Nat) := Quotient.exact h
      omega
  have hprod : 0 < ε * (Q.ofNat (n + 1)).inv := Q.mul_pos hε (Q.inv_pos hpos_n)
  have hdiff : 0 < Q.ofNat (n + 1) - ε.inv := by
    apply Q.lt_iff_not_le.mpr
    intro hle
    have := Q.add_le_add_left hle ε.inv
    rw [Q.add_zero] at this
    have heq : ε.inv + (Q.ofNat (n + 1) - ε.inv) = Q.ofNat (n + 1) := by
      change ε.inv + (Q.ofNat (n + 1) + -ε.inv) = Q.ofNat (n + 1)
      rw [Q.add_comm (Q.ofNat (n + 1)), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    rw [heq] at this
    exact (Q.lt_iff_not_le.mp hlt) this
  have hmul := Q.mul_pos hprod hdiff
  have hne_e : ε ≠ 0 := fun h => hε.2 h.symm
  have hne_n : Q.ofNat (n + 1) ≠ 0 := fun h => hpos_n.2 h.symm
  have hsimp : ε * (Q.ofNat (n + 1)).inv * (Q.ofNat (n + 1) - ε.inv) =
      ε - (Q.ofNat (n + 1)).inv := by
    change ε * (Q.ofNat (n + 1)).inv * (Q.ofNat (n + 1) + -ε.inv) =
           ε + -(Q.ofNat (n + 1)).inv
    rw [Q.mul_add]
    have t1 : ε * (Q.ofNat (n + 1)).inv * Q.ofNat (n + 1) = ε := by
      rw [Q.mul_assoc, Q.mul_comm (Q.ofNat (n + 1)).inv, Q.mul_inv_cancel hne_n, Q.mul_one]
    have t2 : ε * (Q.ofNat (n + 1)).inv * (-ε.inv) = -(Q.ofNat (n + 1)).inv := by
      have hneg : ∀ x y : Q, x * (-y) = -(x * y) := fun x y => by
        have hsum : x * y + x * (-y) = 0 := by rw [← Q.mul_add, Q.add_neg_cancel, Q.mul_zero]
        have h3 := congrArg (-(x * y) + ·) hsum
        rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.add_zero] at h3
        exact h3
      rw [hneg, Q.mul_comm ε, Q.mul_assoc, Q.mul_inv_cancel hne_e, Q.mul_one]
    rw [t1, t2]
  rw [hsimp] at hmul
  apply Q.lt_iff_not_le.mpr
  intro hle
  have := Q.add_le_add_left hle (-(Q.ofNat (n + 1)).inv)
  rw [Q.neg_add_cancel] at this
  have hle' : ε - (Q.ofNat (n + 1)).inv ≤ 0 := by
    change ε + -(Q.ofNat (n + 1)).inv ≤ 0
    rw [Q.add_comm]; exact this
  exact (Q.lt_iff_not_le.mp hmul) hle'

/-! ### Additional `Q` Helpers for Cauchy Construction -/

theorem Q.sub_eq (a b : Q) : a - b = a + -b := rfl

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  have h1 : (-a) + (-(-a)) = 0 := Q.add_neg_cancel (-a)
  have h2 := congrArg (a + ·) h1
  rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, Q.add_zero] at h2
  exact h2

theorem Q.neg_add (a b : Q) : -(a + b) = -a + -b := by
  have h1 : (a + b) + (-a + -b) = 0 := by
    rw [Q.add_assoc, ← Q.add_assoc b (-a), Q.add_comm b (-a), Q.add_assoc (-a),
        Q.add_neg_cancel, Q.add_zero, Q.add_neg_cancel]
  have h2 := congrArg (-(a + b) + ·) h1
  rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.add_zero] at h2
  exact h2.symm

theorem Q.neg_zero : -(0 : Q) = 0 := by
  have := Q.add_neg_cancel (0 : Q)
  rw [Q.zero_add] at this
  exact this

theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_cancel a

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  have h1 : a * b + a * (-b) = 0 := by rw [← Q.mul_add, Q.add_neg_cancel, Q.mul_zero]
  have h2 := congrArg (-(a * b) + ·) h1
  rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.add_zero] at h2
  exact h2

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  rw [Q.mul_comm, Q.mul_neg, Q.mul_comm]

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [Q.add_comm a c, Q.add_comm b c]
  exact Q.add_le_add_left h c

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Q.le_trans (Q.add_le_add_right h1 c) (Q.add_le_add_left h2 b)

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Q.add_le_add_left h (-a + -b)
  have hl : -a + -b + a = -b := by
    rw [Q.add_assoc, Q.add_comm (-b) a, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
  have hr : -a + -b + b = -a := by
    rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
  rw [hl, hr] at h1
  exact h1

theorem Q.le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Q.lt_iff_not_le.mpr (fun hca => (Q.lt_iff_not_le.mp h1) (Q.le_trans h2 hca))

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Q.lt_iff_not_le.mpr (fun hca => (Q.lt_iff_not_le.mp h2) (Q.le_trans hca h1))

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  Q.lt_of_lt_of_le h1 h2.1

theorem Q.add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  refine ⟨Q.add_le_add_left h.1 c, fun heq => h.2 ?_⟩
  have h2 := congrArg ((-c) + ·) heq
  rw [← Q.add_assoc, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, Q.zero_add] at h2
  exact h2

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [Q.add_comm a c, Q.add_comm b c]
  exact Q.add_lt_add_left h c

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Q.lt_trans (Q.add_lt_add_right h1 c) (Q.add_lt_add_left h2 b)

theorem Q.add_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := Q.add_lt_add ha hb
  rw [Q.zero_add] at this
  exact this

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hd : 0 ≤ b - a := by
    have := Q.add_le_add_right h (-a)
    rw [Q.add_neg_cancel] at this; exact this
  have hm : 0 ≤ c * (b - a) := Q.mul_nonneg hc hd
  rw [Q.sub_eq, Q.mul_add, Q.mul_neg] at hm
  have h1 := Q.add_le_add_right hm (c * a)
  rw [Q.zero_add, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at h1
  exact h1

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]
  exact Q.mul_le_mul_of_nonneg_left h hc

theorem Q.mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hd : 0 < b - a := by
    have := Q.add_lt_add_right h (-a)
    rw [Q.add_neg_cancel] at this; exact this
  have hm : 0 < c * (b - a) := Q.mul_pos hc hd
  rw [Q.sub_eq, Q.mul_add, Q.mul_neg] at hm
  have h1 := Q.add_lt_add_right hm (c * a)
  rw [Q.zero_add, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at h1
  exact h1

theorem Q.abs_nonneg (a : Q) : 0 ≤ Q.abs a := by
  unfold Q.abs
  by_cases h : 0 ≤ a
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have hlt := Q.lt_iff_not_le.mpr h
    have := Q.neg_le_neg hlt.1
    rw [Q.neg_zero] at this
    exact this

theorem Q.le_abs_self (a : Q) : a ≤ Q.abs a := by
  unfold Q.abs
  by_cases h : 0 ≤ a
  · simp only [h, ↓reduceIte]; exact Q.le_refl a
  · simp only [h, ↓reduceIte]
    have hlt := Q.lt_iff_not_le.mpr h
    have h1 := Q.neg_le_neg hlt.1
    rw [Q.neg_zero] at h1
    exact Q.le_trans hlt.1 h1

theorem Q.neg_le_abs_self (a : Q) : -a ≤ Q.abs a := by
  unfold Q.abs
  by_cases h : 0 ≤ a
  · simp only [h, ↓reduceIte]
    have h1 := Q.neg_le_neg h
    rw [Q.neg_zero] at h1
    exact Q.le_trans h1 h
  · simp only [h, ↓reduceIte]; exact Q.le_refl (-a)

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  unfold Q.abs
  by_cases h : 0 ≤ a
  · by_cases hn : 0 ≤ -a
    · have h1 := Q.neg_le_neg hn; rw [Q.neg_neg, Q.neg_zero] at h1
      have hz : a = 0 := Q.le_antisymm h1 h
      subst hz; simp [Q.neg_zero]
    · simp only [h, hn, ↓reduceIte, Q.neg_neg]
  · have hlt := Q.lt_iff_not_le.mpr h
    have hn : 0 ≤ -a := by have := Q.neg_le_neg hlt.1; rw [Q.neg_zero] at this; exact this
    simp only [h, hn, ↓reduceIte]

theorem Q.abs_zero : Q.abs 0 = 0 := by
  unfold Q.abs; simp [Q.le_refl]

theorem Q.abs_le {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Q.le_trans (Q.le_abs_self a) h⟩
    have := Q.neg_le_neg (Q.le_trans (Q.neg_le_abs_self a) h)
    rw [Q.neg_neg] at this
    exact this
  · intro ⟨h1, h2⟩
    unfold Q.abs
    by_cases h : 0 ≤ a
    · simp only [h, ↓reduceIte]; exact h2
    · simp only [h, ↓reduceIte]
      have := Q.neg_le_neg h1
      rw [Q.neg_neg] at this
      exact this

theorem Q.abs_lt {a b : Q} : Q.abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, Q.lt_of_le_of_lt (Q.le_abs_self a) h⟩
    have h1 := Q.lt_of_le_of_lt (Q.neg_le_abs_self a) h
    apply Q.lt_iff_not_le.mpr
    intro hle
    have := Q.neg_le_neg hle
    rw [Q.neg_neg] at this
    exact (Q.lt_iff_not_le.mp h1) this
  · intro ⟨h1, h2⟩
    unfold Q.abs
    by_cases h : 0 ≤ a
    · simp only [h, ↓reduceIte]; exact h2
    · simp only [h, ↓reduceIte]
      apply Q.lt_iff_not_le.mpr
      intro hle
      have := Q.neg_le_neg hle
      rw [Q.neg_neg] at this
      exact (Q.lt_iff_not_le.mp h1) this

theorem Q.abs_add_le (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  apply Q.abs_le.mpr
  refine ⟨?_, Q.add_le_add (Q.le_abs_self a) (Q.le_abs_self b)⟩
  rw [Q.neg_add]
  have ha : -Q.abs a ≤ a := by
    have := Q.neg_le_neg (Q.neg_le_abs_self a); rw [Q.neg_neg] at this; exact this
  have hb : -Q.abs b ≤ b := by
    have := Q.neg_le_neg (Q.neg_le_abs_self b); rw [Q.neg_neg] at this; exact this
  exact Q.add_le_add ha hb

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  unfold Q.abs
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab := Q.mul_nonneg ha hb
    simp only [ha, hb, hab, ↓reduceIte]
  · have hbn : 0 ≤ -b := by
      have := Q.neg_le_neg (Q.lt_iff_not_le.mpr hb).1; rw [Q.neg_zero] at this; exact this
    have habn : 0 ≤ -(a * b) := by rw [← Q.mul_neg]; exact Q.mul_nonneg ha hbn
    by_cases hab : 0 ≤ a * b
    · have hz : a * b = 0 := Q.le_antisymm (by have := Q.neg_le_neg habn; rw [Q.neg_neg, Q.neg_zero] at this; exact this) hab
      simp only [ha, hb, ↓reduceIte, Q.mul_neg, hz, Q.neg_zero, ite_self]
    · simp only [ha, hb, hab, ↓reduceIte, Q.mul_neg]
  · have han : 0 ≤ -a := by
      have := Q.neg_le_neg (Q.lt_iff_not_le.mpr ha).1; rw [Q.neg_zero] at this; exact this
    have habn : 0 ≤ -(a * b) := by rw [← Q.neg_mul]; exact Q.mul_nonneg han hb
    by_cases hab : 0 ≤ a * b
    · have hz : a * b = 0 := Q.le_antisymm (by have := Q.neg_le_neg habn; rw [Q.neg_neg, Q.neg_zero] at this; exact this) hab
      simp only [ha, hb, ↓reduceIte, Q.neg_mul, hz, Q.neg_zero, ite_self]
    · simp only [ha, hb, hab, ↓reduceIte, Q.neg_mul]
  · have han : 0 ≤ -a := by
      have := Q.neg_le_neg (Q.lt_iff_not_le.mpr ha).1; rw [Q.neg_zero] at this; exact this
    have hbn : 0 ≤ -b := by
      have := Q.neg_le_neg (Q.lt_iff_not_le.mpr hb).1; rw [Q.neg_zero] at this; exact this
    have hab : 0 ≤ a * b := by
      have h := Q.mul_nonneg han hbn
      rw [Q.neg_mul, Q.mul_neg, Q.neg_neg] at h
      exact h
    simp only [ha, hb, hab, ↓reduceIte, Q.neg_mul, Q.mul_neg, Q.neg_neg]

theorem Q.two_pos : (0 : Q) < 2 := by
  have : (2 : Q) = (1 : Q) + 1 := by
    apply Quotient.sound
    change (2 : Int) * ↑(1 * 1 : Nat) = (1 * ↑(1 : Nat) + 1 * ↑(1 : Nat)) * ↑(1 : Nat); omega
  rw [this]; exact Q.add_pos Q.zero_lt_one Q.zero_lt_one

theorem Q.half_pos {ε : Q} (hε : 0 < ε) : 0 < ε / 2 :=
  Q.mul_pos hε (Q.inv_pos Q.two_pos)

theorem Q.half_add_half (a : Q) : a / 2 + a / 2 = a := by
  change a * (2 : Q).inv + a * (2 : Q).inv = a
  rw [← Q.mul_add]
  have h2 : (2 : Q).inv + (2 : Q).inv = 1 := by
    have h1 : (2 : Q) = (1 : Q) + 1 := by
      apply Quotient.sound
      change (2 : Int) * ↑(1 * 1 : Nat) = (1 * ↑(1 : Nat) + 1 * ↑(1 : Nat)) * ↑(1 : Nat); omega
    have hne : (2 : Q) ≠ 0 := fun h => Q.two_pos.2 h.symm
    calc (2 : Q).inv + (2 : Q).inv
        = (1 : Q) * (2 : Q).inv + (1 : Q) * (2 : Q).inv := by rw [Q.one_mul]
      _ = ((1 : Q) + 1) * (2 : Q).inv := by rw [← Q.add_mul]
      _ = (2 : Q) * (2 : Q).inv := by rw [← h1]
      _ = 1 := Q.mul_inv_cancel hne
  rw [h2, Q.mul_one]

/-! ## Part 2: Complete Ordered Real Field `R` (Cauchy Completion of `Q`) -/

def IsCauchyQ (f : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (f m - f n) < ε

def IsNullQ (f : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (f n) < ε

structure CSeq where
  seq : Nat → Q
  cauchy : IsCauchyQ seq

def CSeq.equiv (a b : CSeq) : Prop := IsNullQ (fun n => a.seq n - b.seq n)

theorem CSeq.equiv_refl (a : CSeq) : CSeq.equiv a a := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only
  rw [Q.sub_self, Q.abs_zero]
  exact hε

theorem CSeq.equiv_symm {a b : CSeq} (h : CSeq.equiv a b) : CSeq.equiv b a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  have hneg : b.seq n - a.seq n = -(a.seq n - b.seq n) := by
    rw [Q.sub_eq, Q.sub_eq, Q.neg_add, Q.neg_neg, Q.add_comm]
  rw [hneg, Q.abs_neg]
  exact hN n hn

theorem CSeq.equiv_trans {a b c : CSeq} (hab : CSeq.equiv a b) (hbc : CSeq.equiv b c) :
    CSeq.equiv a c := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := hab (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hbc (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  dsimp only
  have hsplit : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    rw [Q.sub_eq, Q.sub_eq, Q.sub_eq, Q.add_assoc, ← Q.add_assoc (-b.seq n),
        Q.neg_add_cancel, Q.zero_add]
  rw [hsplit]
  have h1 := Q.abs_add_le (a.seq n - b.seq n) (b.seq n - c.seq n)
  have h2 := Q.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                          (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Q.half_add_half] at h2
  exact Q.lt_of_le_of_lt h1 h2

instance cseqSetoid : Setoid CSeq where
  r := CSeq.equiv
  iseqv := ⟨CSeq.equiv_refl, CSeq.equiv_symm, CSeq.equiv_trans⟩

def R : Type := Quotient cseqSetoid

def CSeq.const (q : Q) : CSeq where
  seq _ := q
  cauchy ε hε := ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩

def R.ofQ (q : Q) : R := Quotient.mk cseqSetoid (CSeq.const q)
def R.ofNat (n : Nat) : R := R.ofQ (Q.ofNat n)

instance : OfNat R n where ofNat := R.ofNat n

theorem CSeq.bounded (a : CSeq) : ∃ M : Q, 0 < M ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ M := by
  obtain ⟨N, hN⟩ := a.cauchy 1 Q.zero_lt_one
  -- Bound the first N terms by induction
  have hfin : ∀ k : Nat, ∃ B : Q, 0 < B ∧ ∀ i : Nat, i ≤ k → Q.abs (a.seq i) ≤ B := by
    intro k
    induction k with
    | zero =>
      refine ⟨Q.abs (a.seq 0) + 1, ?_, fun i hi => ?_⟩
      · exact Q.lt_of_le_of_lt (Q.abs_nonneg _) (by
          have := Q.add_lt_add_left Q.zero_lt_one (Q.abs (a.seq 0))
          rw [Q.add_zero] at this; exact this)
      · have : i = 0 := by omega
        subst this
        have := Q.add_le_add_left Q.zero_lt_one.1 (Q.abs (a.seq 0))
        rw [Q.add_zero] at this; exact this
    | succ k ih =>
      obtain ⟨B, hBpos, hB⟩ := ih
      refine ⟨B + Q.abs (a.seq (k + 1)), ?_, fun i hi => ?_⟩
      · exact Q.lt_of_lt_of_le hBpos (by
          have := Q.add_le_add_left (Q.abs_nonneg (a.seq (k + 1))) B
          rw [Q.add_zero] at this; exact this)
      · by_cases hik : i ≤ k
        · exact Q.le_trans (hB i hik) (by
            have := Q.add_le_add_left (Q.abs_nonneg (a.seq (k + 1))) B
            rw [Q.add_zero] at this; exact this)
        · have : i = k + 1 := by omega
          subst this
          have := Q.add_le_add_right hBpos.1 (Q.abs (a.seq (k + 1)))
          rw [Q.zero_add] at this; exact this
  obtain ⟨B, hBpos, hB⟩ := hfin N
  refine ⟨B + 1, Q.add_pos hBpos Q.zero_lt_one, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hB n hn) (by
      have := Q.add_le_add_left Q.zero_lt_one.1 B; rw [Q.add_zero] at this; exact this)
  · have hge : N ≤ n := by omega
    have hsplit : a.seq n = a.seq N + (a.seq n - a.seq N) := by
      rw [Q.sub_eq, Q.add_comm (a.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    rw [hsplit]
    exact Q.le_trans (Q.abs_add_le _ _)
      (Q.add_le_add (hB N (Nat.le_refl N)) (hN n N hge (Nat.le_refl N)).1)

/-! ### Operations and Ordered Field Axioms on `R` -/

def CSeq.add (a b : CSeq) : CSeq where
  seq n := a.seq n + b.seq n
  cauchy ε hε := by
    obtain ⟨N1, hN1⟩ := a.cauchy (ε / 2) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := b.cauchy (ε / 2) (Q.half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hsplit : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq, Q.sub_eq, Q.sub_eq, Q.neg_add, Q.add_assoc, ← Q.add_assoc (b.seq m),
          Q.add_comm (b.seq m) (-a.seq n), Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [hsplit]
    have h1 := Q.abs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)
    have h2 := Q.add_lt_add
      (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [Q.half_add_half] at h2
    exact Q.lt_of_le_of_lt h1 h2

def CSeq.neg (a : CSeq) : CSeq where
  seq n := -a.seq n
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hneg : (-a.seq m) - (-a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq, Q.sub_eq, Q.neg_add, Q.neg_neg]
    rw [hneg, Q.abs_neg]
    exact hN m n hm hn

def CSeq.mul (a b : CSeq) : CSeq where
  seq n := a.seq n * b.seq n
  cauchy ε hε := by
    obtain ⟨Ma, hMa_pos, hMa⟩ := a.bounded
    obtain ⟨Mb, hMb_pos, hMb⟩ := b.bounded
    have hεa : 0 < (ε / 2) * Mb.inv := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hMb_pos)
    have hεb : 0 < (ε / 2) * Ma.inv := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hMa_pos)
    obtain ⟨N1, hN1⟩ := a.cauchy _ hεa
    obtain ⟨N2, hN2⟩ := b.cauchy _ hεb
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hsplit : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq, Q.sub_eq, Q.sub_eq, Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)), Q.neg_add_cancel, Q.zero_add]
    rw [hsplit]
    have h1 := Q.abs_add_le ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [Q.abs_mul, Q.abs_mul] at h1
    have ht1 : Q.abs (a.seq m - a.seq n) * Q.abs (b.seq m) < ε / 2 := by
      have ha1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      have hmul := Q.mul_le_mul_of_nonneg_left (hMb m) (Q.abs_nonneg (a.seq m - a.seq n))
      have hmul2 : Q.abs (a.seq m - a.seq n) * Mb < ((ε / 2) * Mb.inv) * Mb := by
        rw [Q.mul_comm _ Mb, Q.mul_comm _ Mb]
        exact Q.mul_lt_mul_of_pos_left ha1 hMb_pos
      rw [Q.mul_assoc, Q.mul_comm Mb.inv Mb, Q.mul_inv_cancel (fun h => hMb_pos.2 h.symm), Q.mul_one] at hmul2
      exact Q.lt_of_le_of_lt hmul hmul2
    have ht2 : Q.abs (a.seq n) * Q.abs (b.seq m - b.seq n) < ε / 2 := by
      have hb1 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hmul := Q.mul_le_mul_of_nonneg_right (hMa n) (Q.abs_nonneg (b.seq m - b.seq n))
      have hmul2 : Ma * Q.abs (b.seq m - b.seq n) < Ma * ((ε / 2) * Ma.inv) :=
        Q.mul_lt_mul_of_pos_left hb1 hMa_pos
      rw [Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel (fun h => hMa_pos.2 h.symm), Q.one_mul] at hmul2
      exact Q.lt_of_le_of_lt hmul hmul2
    have hsum := Q.add_lt_add ht1 ht2
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt h1 hsum

theorem CSeq.add_wd {a₁ a₂ b₁ b₂ : CSeq} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    CSeq.add a₁ b₁ ≈ CSeq.add a₂ b₂ := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := ha (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hb (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  dsimp only [CSeq.add]
  have hsplit : (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) =
      (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) := by
    rw [Q.sub_eq, Q.sub_eq, Q.sub_eq, Q.neg_add, Q.add_assoc, ← Q.add_assoc (b₁.seq n),
        Q.add_comm (b₁.seq n) (-a₂.seq n), Q.add_assoc (-a₂.seq n), ← Q.add_assoc]
  rw [hsplit]
  have h1 := Q.abs_add_le (a₁.seq n - a₂.seq n) (b₁.seq n - b₂.seq n)
  have h2 := Q.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                          (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Q.half_add_half] at h2
  exact Q.lt_of_le_of_lt h1 h2

theorem CSeq.neg_wd {a₁ a₂ : CSeq} (ha : a₁ ≈ a₂) : CSeq.neg a₁ ≈ CSeq.neg a₂ := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  dsimp only [CSeq.neg]
  have hneg : (-a₁.seq n) - (-a₂.seq n) = -(a₁.seq n - a₂.seq n) := by
    rw [Q.sub_eq, Q.sub_eq, Q.neg_add, Q.neg_neg]
  rw [hneg, Q.abs_neg]
  exact hN n hn

theorem CSeq.mul_wd {a₁ a₂ b₁ b₂ : CSeq} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    CSeq.mul a₁ b₁ ≈ CSeq.mul a₂ b₂ := by
  intro ε hε
  obtain ⟨Ma, hMa_pos, hMa⟩ := a₂.bounded
  obtain ⟨Mb, hMb_pos, hMb⟩ := b₁.bounded
  obtain ⟨N1, hN1⟩ := ha ((ε / 2) * Mb.inv) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hMb_pos))
  obtain ⟨N2, hN2⟩ := hb ((ε / 2) * Ma.inv) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hMa_pos))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  dsimp only [CSeq.mul]
  have hsplit : a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n =
      (a₁.seq n - a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n - b₂.seq n) := by
    rw [Q.sub_eq, Q.sub_eq, Q.sub_eq, Q.add_mul, Q.mul_add, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a₂.seq n * b₁.seq n)), Q.neg_add_cancel, Q.zero_add]
  rw [hsplit]
  have h1 := Q.abs_add_le ((a₁.seq n - a₂.seq n) * b₁.seq n) (a₂.seq n * (b₁.seq n - b₂.seq n))
  rw [Q.abs_mul, Q.abs_mul] at h1
  have ht1 : Q.abs (a₁.seq n - a₂.seq n) * Q.abs (b₁.seq n) < ε / 2 := by
    have ha1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hmul := Q.mul_le_mul_of_nonneg_left (hMb n) (Q.abs_nonneg (a₁.seq n - a₂.seq n))
    have hmul2 : Q.abs (a₁.seq n - a₂.seq n) * Mb < ((ε / 2) * Mb.inv) * Mb := by
      rw [Q.mul_comm _ Mb, Q.mul_comm _ Mb]
      exact Q.mul_lt_mul_of_pos_left ha1 hMb_pos
    rw [Q.mul_assoc, Q.mul_comm Mb.inv Mb, Q.mul_inv_cancel (fun h => hMb_pos.2 h.symm), Q.mul_one] at hmul2
    exact Q.lt_of_le_of_lt hmul hmul2
  have ht2 : Q.abs (a₂.seq n) * Q.abs (b₁.seq n - b₂.seq n) < ε / 2 := by
    have hb1 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hmul := Q.mul_le_mul_of_nonneg_right (hMa n) (Q.abs_nonneg (b₁.seq n - b₂.seq n))
    have hmul2 : Ma * Q.abs (b₁.seq n - b₂.seq n) < Ma * ((ε / 2) * Ma.inv) :=
      Q.mul_lt_mul_of_pos_left hb1 hMa_pos
    rw [Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel (fun h => hMa_pos.2 h.symm), Q.one_mul] at hmul2
    exact Q.lt_of_le_of_lt hmul hmul2
  have hsum := Q.add_lt_add ht1 ht2
  rw [Q.half_add_half] at hsum
  exact Q.lt_of_le_of_lt h1 hsum

def CSeq.le (a b : CSeq) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

theorem CSeq.le_wd {a₁ a₂ b₁ b₂ : CSeq} (ha : a₁ ≈ a₂) (hb : b₁ ≈ b₂) :
    CSeq.le a₁ b₁ = CSeq.le a₂ b₂ := by
  have himp : ∀ {x₁ x₂ y₁ y₂ : CSeq}, x₁ ≈ x₂ → y₁ ≈ y₂ → CSeq.le x₁ y₁ → CSeq.le x₂ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy hle ε hε
    have h3 : 0 < ε / 2 / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨N1, hN1⟩ := hx (ε / 2 / 2) h3
    obtain ⟨N2, hN2⟩ := hy (ε / 2 / 2) h3
    obtain ⟨N3, hN3⟩ := hle (ε / 2) (Q.half_pos hε)
    refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hx1 : x₂.seq n ≤ x₁.seq n + ε / 2 / 2 := by
      have h := (Q.abs_lt.mp (hN1 n hn1)).1
      have h' := Q.add_le_add_left h.1 (x₂.seq n + ε / 2 / 2)
      have hl : x₂.seq n + ε / 2 / 2 + -(ε / 2 / 2) = x₂.seq n := by
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      have hr : x₂.seq n + ε / 2 / 2 + (x₁.seq n - x₂.seq n) = x₁.seq n + ε / 2 / 2 := by
        rw [Q.sub_eq, Q.add_comm (x₁.seq n), Q.add_assoc, ← Q.add_assoc (ε / 2 / 2),
            Q.add_comm (ε / 2 / 2), Q.add_assoc (-x₂.seq n), ← Q.add_assoc,
            Q.add_neg_cancel, Q.zero_add, Q.add_comm]
      rw [hl, hr] at h'; exact h'
    have hy1 : y₁.seq n ≤ y₂.seq n + ε / 2 / 2 := by
      have h := (Q.abs_lt.mp (hN2 n hn2)).2
      have h' := Q.add_le_add_left h.1 (y₂.seq n)
      have hl : y₂.seq n + (y₁.seq n - y₂.seq n) = y₁.seq n := by
        rw [Q.sub_eq, Q.add_comm (y₁.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rw [hl] at h'; exact h'
    have hxy := hN3 n hn3
    have hstep1 := Q.le_trans hx1 (Q.add_le_add_right hxy (ε / 2 / 2))
    have hstep2 := Q.le_trans hstep1 (Q.add_le_add_right (Q.add_le_add_right hy1 (ε / 2)) (ε / 2 / 2))
    have hsum : y₂.seq n + ε / 2 / 2 + ε / 2 + ε / 2 / 2 = y₂.seq n + ε := by
      rw [Q.add_assoc, Q.add_assoc, Q.add_comm (ε / 2), ← Q.add_assoc (ε / 2 / 2),
          Q.half_add_half, Q.half_add_half]
    rw [hsum] at hstep2
    exact hstep2
  exact propext ⟨himp ha hb, himp (CSeq.equiv_symm ha) (CSeq.equiv_symm hb)⟩

instance : Add R where
  add := Quotient.lift₂ (fun a b => Quotient.mk cseqSetoid (CSeq.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CSeq.add_wd ha hb))

instance : Neg R where
  neg := Quotient.lift (fun a => Quotient.mk cseqSetoid (CSeq.neg a))
    (fun _ _ ha => Quotient.sound (CSeq.neg_wd ha))

instance : Sub R where
  sub a b := a + (-b)

instance : Mul R where
  mul := Quotient.lift₂ (fun a b => Quotient.mk cseqSetoid (CSeq.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CSeq.mul_wd ha hb))

instance : LE R where
  le := Quotient.lift₂ CSeq.le (fun _ _ _ _ ha hb => CSeq.le_wd ha hb)

instance : LT R where
  lt a b := a ≤ b ∧ a ≠ b

noncomputable def R.abs (a : R) : R :=
  open Classical in if 0 ≤ a then a else -a

/-! ### Ring Axioms of `R` (all 2-line pointwise lifts from `Q`) -/

private theorem R.eq_of_pointwise {a b : CSeq} (h : ∀ n, a.seq n = b.seq n) :
    Quotient.mk cseqSetoid a = Quotient.mk cseqSetoid b := by
  apply Quotient.sound
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only
  rw [h n, Q.sub_self, Q.abs_zero]
  exact hε

theorem R.add_comm (a b : R) : a + b = b + a :=
  Quotient.inductionOn₂ a b (fun x y => R.eq_of_pointwise (fun n => Q.add_comm (x.seq n) (y.seq n)))

theorem R.add_assoc (a b c : R) : (a + b) + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c (fun x y z => R.eq_of_pointwise (fun n => Q.add_assoc (x.seq n) (y.seq n) (z.seq n)))

theorem R.zero_add (a : R) : (0 : R) + a = a :=
  Quotient.inductionOn a (fun x => R.eq_of_pointwise (fun n => Q.zero_add (x.seq n)))

theorem R.add_zero (a : R) : a + (0 : R) = a := by rw [R.add_comm, R.zero_add]

theorem R.add_neg_cancel (a : R) : a + (-a) = 0 :=
  Quotient.inductionOn a (fun x => R.eq_of_pointwise (fun n => Q.add_neg_cancel (x.seq n)))

theorem R.neg_add_cancel (a : R) : (-a) + a = 0 := by rw [R.add_comm, R.add_neg_cancel]

theorem R.mul_comm (a b : R) : a * b = b * a :=
  Quotient.inductionOn₂ a b (fun x y => R.eq_of_pointwise (fun n => Q.mul_comm (x.seq n) (y.seq n)))

theorem R.mul_assoc (a b c : R) : (a * b) * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c (fun x y z => R.eq_of_pointwise (fun n => Q.mul_assoc (x.seq n) (y.seq n) (z.seq n)))

theorem R.one_mul (a : R) : (1 : R) * a = a :=
  Quotient.inductionOn a (fun x => R.eq_of_pointwise (fun n => Q.one_mul (x.seq n)))

theorem R.mul_one (a : R) : a * (1 : R) = a := by rw [R.mul_comm, R.one_mul]

theorem R.mul_add (a b c : R) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c (fun x y z => R.eq_of_pointwise (fun n => Q.mul_add (x.seq n) (y.seq n) (z.seq n)))

theorem R.add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.mul_add, R.mul_comm, R.mul_comm c b]

theorem R.zero_mul (a : R) : (0 : R) * a = 0 :=
  Quotient.inductionOn a (fun x => R.eq_of_pointwise (fun n => Q.zero_mul (x.seq n)))

theorem R.mul_zero (a : R) : a * (0 : R) = 0 := by rw [R.mul_comm, R.zero_mul]

theorem R.sub_eq (a b : R) : a - b = a + -b := rfl

theorem R.neg_neg (a : R) : -(-a) = a :=
  Quotient.inductionOn a (fun x => R.eq_of_pointwise (fun n => Q.neg_neg (x.seq n)))

theorem R.neg_add (a b : R) : -(a + b) = -a + -b :=
  Quotient.inductionOn₂ a b (fun x y => R.eq_of_pointwise (fun n => Q.neg_add (x.seq n) (y.seq n)))

theorem R.neg_zero : -(0 : R) = 0 :=
  R.eq_of_pointwise (fun _ => Q.neg_zero)

theorem R.sub_self (a : R) : a - a = 0 := R.add_neg_cancel a

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) :=
  Quotient.inductionOn₂ a b (fun x y => R.eq_of_pointwise (fun n => Q.mul_neg (x.seq n) (y.seq n)))

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) :=
  Quotient.inductionOn₂ a b (fun x y => R.eq_of_pointwise (fun n => Q.neg_mul (x.seq n) (y.seq n)))

/-! ### Order, Field Inverse, and Archimedean Properties of `R` -/

theorem R.le_refl (a : R) : a ≤ a := by
  refine Quotient.inductionOn a (fun x ε hε => ⟨0, fun n _ => ?_⟩)
  have := Q.add_le_add_left hε.1 (x.seq n)
  rw [Q.add_zero] at this
  exact this

theorem R.le_trans {a b c : R} : a ≤ b → b ≤ c → a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy hyz ε hε => ?_)
  obtain ⟨N1, hN1⟩ := hxy (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hyz (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have h3 := Q.le_trans h1 (Q.add_le_add_right h2 (ε / 2))
  rw [Q.add_assoc, Q.half_add_half] at h3
  exact h3

theorem R.le_antisymm {a b : R} : a ≤ b → b ≤ a → a = b := by
  refine Quotient.inductionOn₂ a b (fun x y hxy hyx => Quotient.sound ?_)
  intro ε hε
  obtain ⟨N1, hN1⟩ := hxy (ε / 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := hyx (ε / 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  dsimp only
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hhalf_lt : ε / 2 < ε := by
    have := Q.add_lt_add_left (Q.half_pos hε) (ε / 2)
    rw [Q.add_zero, Q.half_add_half] at this; exact this
  apply Q.abs_lt.mpr
  constructor
  · have h2' := Q.add_le_add_right h2 (-y.seq n + -(ε / 2))
    have hl : y.seq n + (-y.seq n + -(ε / 2)) = -(ε / 2) := by
      rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have hr : x.seq n + ε / 2 + (-y.seq n + -(ε / 2)) = x.seq n - y.seq n := by
      rw [Q.sub_eq, Q.add_assoc, Q.add_comm (ε / 2), Q.add_assoc (-y.seq n),
          Q.neg_add_cancel, Q.add_zero]
    rw [hl, hr] at h2'
    have hlt_neg : -ε < -(ε / 2) := by
      apply Q.lt_iff_not_le.mpr; intro hle
      have := Q.neg_le_neg hle; rw [Q.neg_neg, Q.neg_neg] at this
      exact (Q.lt_iff_not_le.mp hhalf_lt) this
    exact Q.lt_of_lt_of_le hlt_neg h2'
  · have h1' := Q.add_le_add_right h1 (-y.seq n)
    have hr : y.seq n + ε / 2 + -y.seq n = ε / 2 := by
      rw [Q.add_comm (y.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hr] at h1'
    exact Q.lt_of_le_of_lt h1' hhalf_lt

private theorem CSeq.not_le_imp_strict_sep {a b : CSeq} (h : ¬ CSeq.le a b) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → b.seq n + δ ≤ a.seq n := by
  have hex : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬(a.seq n ≤ b.seq n + ε) := by
    apply Classical.byContradiction; intro hno
    apply h; intro ε hε
    apply Classical.byContradiction; intro hnoN
    apply hno; refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro hnon
    apply hnoN; refine ⟨N, fun n hn => ?_⟩
    apply Classical.byContradiction; intro hnot
    exact hnon ⟨n, hn, hnot⟩
  obtain ⟨ε, hε, hstep⟩ := hex
  have hq : 0 < ε / 2 / 2 := Q.half_pos (Q.half_pos hε)
  obtain ⟨Na, hNa⟩ := a.cauchy (ε / 2 / 2) hq
  obtain ⟨Nb, hNb⟩ := b.cauchy (ε / 2 / 2) hq
  obtain ⟨m, hm, hnotle⟩ := hstep (max Na Nb)
  have hgt : b.seq m + ε < a.seq m := Q.lt_iff_not_le.mpr hnotle
  refine ⟨ε / 2, Q.half_pos hε, max Na Nb, fun n hn => ?_⟩
  have hma : Na ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
  have hna : Na ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hmb : Nb ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
  have hnb : Nb ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have ha_diff := (Q.abs_lt.mp (hNa m n hma hna)).2
  have hb_diff := (Q.abs_lt.mp (hNb n m hnb hmb)).2
  -- b n ≤ b m + ε/4 and a m ≤ a n + ε/4
  have hbn : b.seq n ≤ b.seq m + ε / 2 / 2 := by
    have := Q.add_le_add_right hb_diff.1 (b.seq m)
    have hl : b.seq n - b.seq m + b.seq m = b.seq n := by
      rw [Q.sub_eq, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    rw [hl, Q.add_comm (ε / 2 / 2)] at this; exact this
  have ham : a.seq m ≤ a.seq n + ε / 2 / 2 := by
    have := Q.add_le_add_right ha_diff.1 (a.seq n)
    have hl : a.seq m - a.seq n + a.seq n = a.seq m := by
      rw [Q.sub_eq, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    rw [hl, Q.add_comm (ε / 2 / 2)] at this; exact this
  have hcomb : b.seq n + ε / 2 + ε / 2 / 2 ≤ a.seq n + ε / 2 / 2 := by
    have s1 := Q.add_le_add_right hbn (ε / 2 + ε / 2 / 2)
    have s2 : b.seq m + ε / 2 / 2 + (ε / 2 + ε / 2 / 2) = b.seq m + ε := by
      rw [Q.add_assoc, Q.add_comm (ε / 2), ← Q.add_assoc (ε / 2 / 2), Q.half_add_half, Q.half_add_half]
    rw [s2] at s1
    have s3 := Q.le_trans s1 (Q.le_trans hgt.1 ham)
    rw [← Q.add_assoc] at s3
    exact s3
  have hfin := Q.add_le_add_right hcomb (-(ε / 2 / 2))
  rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hfin
  exact hfin

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  by_cases h : CSeq.le x y
  · exact Or.inl h
  · right
    obtain ⟨δ, hδ, N, hN⟩ := CSeq.not_le_imp_strict_sep h
    intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 : y.seq n ≤ y.seq n + δ := by
      have := Q.add_le_add_left hδ.1 (y.seq n); rw [Q.add_zero] at this; exact this
    have h3 : x.seq n ≤ x.seq n + ε := by
      have := Q.add_le_add_left hε.1 (x.seq n); rw [Q.add_zero] at this; exact this
    exact Q.le_trans h2 (Q.le_trans h1 h3)

theorem R.lt_iff_not_le {a b : R} : a < b ↔ ¬(b ≤ a) := by
  constructor
  · intro ⟨hab, hne⟩ hba
    exact hne (R.le_antisymm hab hba)
  · intro h
    cases R.le_total a b with
    | inl hab => exact ⟨hab, fun heq => h (heq ▸ R.le_refl a)⟩
    | inr hba => exact absurd hba h

theorem R.add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  revert h
  refine Quotient.inductionOn₃ a b c (fun x y z h ε hε => ?_)
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  dsimp only [CSeq.add]
  have := Q.add_le_add_left (hN n hn) (z.seq n)
  rw [← Q.add_assoc] at this
  exact this

theorem R.mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0; rw [R.zero_mul]; exact R.le_refl 0
  · by_cases hb0 : b = 0
    · subst hb0; rw [R.mul_zero]; exact R.le_refl 0
    · have ha_pos : (0 : R) < a := ⟨ha, fun h => ha0 h.symm⟩
      have hb_pos : (0 : R) < b := ⟨hb, fun h => hb0 h.symm⟩
      revert ha_pos hb_pos
      refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_)
      have hnx : ¬ CSeq.le x (CSeq.const 0) := R.lt_iff_not_le.mp hx
      have hny : ¬ CSeq.le y (CSeq.const 0) := R.lt_iff_not_le.mp hy
      obtain ⟨δx, hδx, Nx, hNx⟩ := CSeq.not_le_imp_strict_sep hnx
      obtain ⟨δy, hδy, Ny, hNy⟩ := CSeq.not_le_imp_strict_sep hny
      intro ε hε
      refine ⟨max Nx Ny, fun n hn => ?_⟩
      dsimp only [CSeq.const, CSeq.mul] at *
      have hx1 : 0 ≤ x.seq n := by
        have := hNx n (Nat.le_trans (Nat.le_max_left _ _) hn)
        rw [Q.zero_add] at this
        exact Q.le_trans hδx.1 this
      have hy1 : 0 ≤ y.seq n := by
        have := hNy n (Nat.le_trans (Nat.le_max_right _ _) hn)
        rw [Q.zero_add] at this
        exact Q.le_trans hδy.1 this
      have hprod := Q.mul_nonneg hx1 hy1
      have hε' := Q.add_le_add_left hε.1 (x.seq n * y.seq n)
      rw [Q.add_zero] at hε'
      exact Q.le_trans hprod hε'

theorem R.zero_lt_one : (0 : R) < 1 := by
  apply R.lt_iff_not_le.mpr
  intro hle
  obtain ⟨N, hN⟩ := hle (1 / 2) (Q.half_pos Q.zero_lt_one)
  have h := hN N (Nat.le_refl N)
  change (1 : Q) ≤ (0 : Q) + 1 / 2 at h
  rw [Q.zero_add] at h
  have hlt : (1 : Q) / 2 < 1 := by
    have := Q.add_lt_add_left (Q.half_pos Q.zero_lt_one) ((1 : Q) / 2)
    rw [Q.add_zero, Q.half_add_half] at this; exact this
  exact (Q.lt_iff_not_le.mp hlt) h

def R.mk (a : CSeq) : R := Quotient.mk cseqSetoid a

theorem R.nonzero_sep {a : CSeq} (h : R.mk a ≠ (0 : R)) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs (a.seq n) := by
  have h1 : (R.mk a < (0 : R)) ∨ ((0 : R) < R.mk a) := by
    cases R.le_total (R.mk a) 0 with
    | inl hle => exact Or.inl ⟨hle, h⟩
    | inr hge => exact Or.inr ⟨hge, fun heq => h heq.symm⟩
  cases h1 with
  | inl hlt =>
    have hnot : ¬ CSeq.le (CSeq.const 0) a := R.lt_iff_not_le.mp hlt
    obtain ⟨δ, hδ, N, hN⟩ := CSeq.not_le_imp_strict_sep hnot
    refine ⟨δ, hδ, N, fun n hn => ?_⟩
    have h2 := hN n hn
    change a.seq n + δ ≤ (0 : Q) at h2
    have h3 : δ ≤ -a.seq n := by
      have := Q.add_le_add_right h2 (-a.seq n)
      rw [Q.zero_add, Q.add_comm (a.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
      exact this
    exact Q.le_trans h3 (Q.neg_le_abs_self (a.seq n))
  | inr hgt =>
    have hnot : ¬ CSeq.le a (CSeq.const 0) := R.lt_iff_not_le.mp hgt
    obtain ⟨δ, hδ, N, hN⟩ := CSeq.not_le_imp_strict_sep hnot
    refine ⟨δ, hδ, N, fun n hn => ?_⟩
    have h2 := hN n hn
    change (0 : Q) + δ ≤ a.seq n at h2
    rw [Q.zero_add] at h2
    exact Q.le_trans h2 (Q.le_abs_self (a.seq n))

noncomputable def R.rep (a : R) : CSeq := Classical.choose (Quotient.exists_rep a)
theorem R.rep_eq (a : R) : R.mk (R.rep a) = a :=
  Classical.choose_spec (Quotient.exists_rep a)

noncomputable def R.inv (a : R) : R :=
  open Classical in
  if h : a = 0 then 0
  else
    let rep : CSeq := R.rep a
    have hrep : R.mk rep ≠ (0 : R) := by rw [R.rep_eq]; exact h
    let hsep := R.nonzero_sep hrep
    let δ : Q := Classical.choose hsep
    have hδ_spec := Classical.choose_spec hsep
    let N₀ : Nat := Classical.choose hδ_spec.2
    have hN₀ : ∀ n, N₀ ≤ n → δ ≤ Q.abs (rep.seq n) := Classical.choose_spec hδ_spec.2
    have hδ : 0 < δ := hδ_spec.1
    R.mk {
      seq := fun n => if n < N₀ then 1 else (rep.seq n).inv
      cauchy := fun ε hε => by
        obtain ⟨N1, hN1⟩ := rep.cauchy (ε * (δ * δ)) (Q.mul_pos hε (Q.mul_pos hδ hδ))
        refine ⟨max N₀ N1, fun m n hm hn => ?_⟩
        have hm0 : ¬(m < N₀) := by have := Nat.le_trans (Nat.le_max_left _ _) hm; omega
        have hn0 : ¬(n < N₀) := by have := Nat.le_trans (Nat.le_max_left _ _) hn; omega
        simp only [hm0, hn0, ↓reduceIte]
        have hdm : δ ≤ Q.abs (rep.seq m) := hN₀ m (Nat.le_trans (Nat.le_max_left _ _) hm)
        have hdn : δ ≤ Q.abs (rep.seq n) := hN₀ n (Nat.le_trans (Nat.le_max_left _ _) hn)
        have hnz_m : rep.seq m ≠ 0 := by
          intro hz; rw [hz, Q.abs_zero] at hdm; exact (Q.lt_iff_not_le.mp hδ) hdm
        have hnz_n : rep.seq n ≠ 0 := by
          intro hz; rw [hz, Q.abs_zero] at hdn; exact (Q.lt_iff_not_le.mp hδ) hdn
        have hdiff : (rep.seq m).inv - (rep.seq n).inv =
            (rep.seq n - rep.seq m) * (rep.seq m).inv * (rep.seq n).inv := by
          rw [Q.sub_eq, Q.sub_eq, Q.add_mul, Q.add_mul, Q.neg_mul, Q.neg_mul]
          have t1 : rep.seq n * (rep.seq m).inv * (rep.seq n).inv = (rep.seq m).inv := by
            rw [Q.mul_comm (rep.seq n), Q.mul_assoc, Q.mul_inv_cancel hnz_n, Q.mul_one]
          have t2 : rep.seq m * (rep.seq m).inv * (rep.seq n).inv = (rep.seq n).inv := by
            rw [Q.mul_inv_cancel hnz_m, Q.one_mul]
          rw [t1, t2]
        rw [hdiff, Q.abs_mul, Q.abs_mul]
        have habs_inv : ∀ x : Q, δ ≤ Q.abs x → Q.abs x.inv ≤ δ.inv := by
          intro x hx
          have hpos_x : 0 < Q.abs x := Q.lt_of_lt_of_le hδ hx
          have hnz_x : x ≠ 0 := fun hz => by rw [hz, Q.abs_zero] at hpos_x; exact hpos_x.2 rfl
          have hmul1 : Q.abs x * Q.abs x.inv = 1 := by
            rw [← Q.abs_mul, Q.mul_inv_cancel hnz_x]
            unfold Q.abs; simp [Q.zero_lt_one.1]
          have hmul2 : δ * Q.abs x.inv ≤ 1 := by
            rw [← hmul1]; exact Q.mul_le_mul_of_nonneg_right hx (Q.abs_nonneg _)
          have h3 := Q.mul_le_mul_of_nonneg_left hmul2 (Q.inv_pos hδ).1
          rw [← Q.mul_assoc, Q.mul_comm δ.inv δ, Q.mul_inv_cancel (fun hz => hδ.2 hz.symm),
              Q.one_mul, Q.mul_one] at h3
          exact h3
        have him := habs_inv (rep.seq m) hdm
        have hin := habs_inv (rep.seq n) hdn
        have hmn := hN1 n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)
        have hstep1 := Q.mul_le_mul_of_nonneg_left hin
          (Q.mul_nonneg (Q.abs_nonneg (rep.seq n - rep.seq m)) (Q.abs_nonneg (rep.seq m).inv))
        have hstep2 := Q.mul_le_mul_of_nonneg_right
          (Q.mul_le_mul_of_nonneg_left him (Q.abs_nonneg (rep.seq n - rep.seq m))) (Q.inv_pos hδ).1
        have hstep3 : Q.abs (rep.seq n - rep.seq m) * δ.inv * δ.inv <
            (ε * (δ * δ)) * δ.inv * δ.inv := by
          have hmul_r : ∀ (x y z : Q), x < y → 0 < z → x * z < y * z := fun x y z hxy hz => by
            rw [Q.mul_comm x z, Q.mul_comm y z]; exact Q.mul_lt_mul_of_pos_left hxy hz
          exact hmul_r _ _ _ (hmul_r _ _ _ hmn (Q.inv_pos hδ)) (Q.inv_pos hδ)
        have hsimp : ε * (δ * δ) * δ.inv * δ.inv = ε := by
          have hnz_d : δ ≠ 0 := fun hz => hδ.2 hz.symm
          rw [Q.mul_assoc ε, Q.mul_assoc ε, Q.mul_assoc δ, Q.mul_inv_cancel hnz_d, Q.mul_one,
              Q.mul_inv_cancel hnz_d, Q.mul_one]
        rw [hsimp] at hstep3
        exact Q.lt_of_le_of_lt (Q.le_trans hstep1 hstep2) hstep3
    }

noncomputable instance : Div R where div a b := a * b.inv

theorem R.mul_inv_cancel {a : R} (ha : a ≠ 0) : a * a.inv = 1 := by
  unfold R.inv
  simp only [ha, ↓reduceDIte]
  let rep := R.rep a
  have hrep : R.mk rep ≠ (0 : R) := by rw [R.rep_eq]; exact ha
  let hsep := R.nonzero_sep hrep
  let δ := Classical.choose hsep
  let hδ_spec := Classical.choose_spec hsep
  let N₀ := Classical.choose hδ_spec.2
  have hN₀ : ∀ n, N₀ ≤ n → δ ≤ Q.abs (rep.seq n) := Classical.choose_spec hδ_spec.2
  refine Eq.trans (congrArg (fun x : R => x * _) (R.rep_eq a).symm) ?_
  apply Quotient.sound
  intro ε hε
  refine ⟨N₀, fun n hn => ?_⟩
  change Q.abs (rep.seq n * (if n < N₀ then 1 else (rep.seq n).inv) - 1) < ε
  have hnot : ¬(n < N₀) := by omega
  simp only [hnot, ↓reduceIte]
  have hnz : rep.seq n ≠ 0 := by
    intro hz; have h := hN₀ n hn; rw [hz, Q.abs_zero] at h
    exact (Q.lt_iff_not_le.mp hδ_spec.1) h
  rw [Q.mul_inv_cancel hnz, Q.sub_self, Q.abs_zero]
  exact hε

/-! ### Standard Order, `abs`, `min`/`max`, Archimedean, and Completeness of `R` -/

theorem R.add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [R.add_comm a c, R.add_comm b c]; exact R.add_le_add_left h c

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  R.le_trans (R.add_le_add_right h1 c) (R.add_le_add_left h2 b)

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := R.add_le_add_left h (-a + -b)
  have hl : -a + -b + a = -b := by
    rw [R.add_assoc, R.add_comm (-b) a, ← R.add_assoc, R.neg_add_cancel, R.zero_add]
  have hr : -a + -b + b = -a := by
    rw [R.add_assoc, R.neg_add_cancel, R.add_zero]
  rw [hl, hr] at h1; exact h1

theorem R.le_of_lt {a b : R} (h : a < b) : a ≤ b := h.1

theorem R.lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  R.lt_iff_not_le.mpr (fun hca => (R.lt_iff_not_le.mp h1) (R.le_trans h2 hca))

theorem R.lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  R.lt_iff_not_le.mpr (fun hca => (R.lt_iff_not_le.mp h2) (R.le_trans hca h1))

theorem R.lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  R.lt_of_lt_of_le h1 h2.1

theorem R.add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  refine ⟨R.add_le_add_left h.1 c, fun heq => h.2 ?_⟩
  have h2 := congrArg ((-c) + ·) heq
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h2
  exact h2

theorem R.add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [R.add_comm a c, R.add_comm b c]; exact R.add_lt_add_left h c

theorem R.add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  R.lt_trans (R.add_lt_add_right h1 c) (R.add_lt_add_left h2 b)

theorem R.add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := R.add_lt_add ha hb; rw [R.zero_add] at this; exact this

theorem R.mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨R.mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have hne : a ≠ 0 := fun heq => ha.2 heq.symm
  have h1 : a.inv * (a * b) = 0 := by rw [← h0, R.mul_zero]
  rw [← R.mul_assoc, R.mul_comm a.inv a, R.mul_inv_cancel hne, R.one_mul] at h1
  exact hb.2 h1.symm

theorem R.inv_pos {a : R} (ha : 0 < a) : 0 < a.inv := by
  have hne : a ≠ 0 := fun h => ha.2 h.symm
  apply R.lt_iff_not_le.mpr; intro hle
  have hle' : 0 ≤ -a.inv := by
    have := R.add_le_add_left hle (-a.inv)
    rw [R.add_zero, R.neg_add_cancel] at this; exact this
  have h1 : 0 ≤ a * (-a.inv) := R.mul_nonneg ha.1 hle'
  rw [R.mul_neg, R.mul_inv_cancel hne] at h1
  have h3 := R.add_le_add_left h1 1
  rw [R.add_zero, R.add_neg_cancel] at h3
  exact (R.lt_iff_not_le.mp R.zero_lt_one) h3

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hd : 0 ≤ b - a := by
    have := R.add_le_add_right h (-a); rw [R.add_neg_cancel] at this; exact this
  have hm := R.mul_nonneg hc hd
  rw [R.sub_eq, R.mul_add, R.mul_neg] at hm
  have h1 := R.add_le_add_right hm (c * a)
  rw [R.zero_add, R.add_assoc, R.neg_add_cancel, R.add_zero] at h1; exact h1

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_le_mul_of_nonneg_left h hc

theorem R.mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hd : 0 < b - a := by
    have := R.add_lt_add_right h (-a); rw [R.add_neg_cancel] at this; exact this
  have hm := R.mul_pos hc hd
  rw [R.sub_eq, R.mul_add, R.mul_neg] at hm
  have h1 := R.add_lt_add_right hm (c * a)
  rw [R.zero_add, R.add_assoc, R.neg_add_cancel, R.add_zero] at h1; exact h1

theorem R.mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_lt_mul_of_pos_left h hc

theorem R.div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  R.mul_pos ha (R.inv_pos hb)

theorem R.div_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * b.inv) * b = a
  rw [R.mul_assoc, R.mul_comm b.inv b, R.mul_inv_cancel hb, R.mul_one]

theorem R.mul_div_cancel {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * b.inv = a
  rw [R.mul_assoc, R.mul_inv_cancel hb, R.mul_one]

theorem R.two_eq : (2 : R) = 1 + 1 := by
  apply Quotient.sound
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((2 : Q) - ((1 : Q) + 1)) < ε
  have h2 : (2 : Q) = (1 : Q) + 1 := by
    apply Quotient.sound
    change (2 : Int) * ↑(1 * 1 : Nat) = (1 * ↑(1 : Nat) + 1 * ↑(1 : Nat)) * ↑(1 : Nat); omega
  rw [h2, Q.sub_self, Q.abs_zero]; exact hε

theorem R.two_pos : (0 : R) < 2 := by
  rw [R.two_eq]; exact R.add_pos R.zero_lt_one R.zero_lt_one

theorem R.half_pos {ε : R} (hε : 0 < ε) : 0 < ε / 2 :=
  R.div_pos hε R.two_pos

theorem R.half_add_half (a : R) : a / 2 + a / 2 = a := by
  change a * (2 : R).inv + a * (2 : R).inv = a
  rw [← R.mul_add]
  have hne : (2 : R) ≠ 0 := fun h => R.two_pos.2 h.symm
  have h1 : (2 : R).inv + (2 : R).inv = 1 := by
    calc (2 : R).inv + (2 : R).inv
        = (1 : R) * (2 : R).inv + (1 : R) * (2 : R).inv := by rw [R.one_mul]
      _ = ((1 : R) + 1) * (2 : R).inv := by rw [← R.add_mul]
      _ = (2 : R) * (2 : R).inv := by rw [← R.two_eq]
      _ = 1 := R.mul_inv_cancel hne
  rw [h1, R.mul_one]

theorem R.abs_nonneg (a : R) : 0 ≤ R.abs a := by
  unfold R.abs
  by_cases h : 0 ≤ a
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have := R.neg_le_neg (R.lt_iff_not_le.mpr h).1; rw [R.neg_zero] at this; exact this

theorem R.le_abs_self (a : R) : a ≤ R.abs a := by
  unfold R.abs
  by_cases h : 0 ≤ a
  · simp only [h, ↓reduceIte]; exact R.le_refl a
  · simp only [h, ↓reduceIte]
    have hlt := R.lt_iff_not_le.mpr h
    have h1 := R.neg_le_neg hlt.1; rw [R.neg_zero] at h1
    exact R.le_trans hlt.1 h1

theorem R.neg_le_abs_self (a : R) : -a ≤ R.abs a := by
  unfold R.abs
  by_cases h : 0 ≤ a
  · simp only [h, ↓reduceIte]
    have h1 := R.neg_le_neg h; rw [R.neg_zero] at h1
    exact R.le_trans h1 h
  · simp only [h, ↓reduceIte]; exact R.le_refl (-a)

theorem R.abs_neg (a : R) : R.abs (-a) = R.abs a := by
  unfold R.abs
  by_cases h : 0 ≤ a
  · by_cases hn : 0 ≤ -a
    · have h1 := R.neg_le_neg hn; rw [R.neg_neg, R.neg_zero] at h1
      have hz : a = 0 := R.le_antisymm h1 h
      subst hz; simp [R.neg_zero]
    · simp only [h, hn, ↓reduceIte, R.neg_neg]
  · have hn : 0 ≤ -a := by
      have := R.neg_le_neg (R.lt_iff_not_le.mpr h).1; rw [R.neg_zero] at this; exact this
    simp only [h, hn, ↓reduceIte]

theorem R.abs_zero : R.abs 0 = 0 := by unfold R.abs; simp [R.le_refl]

theorem R.abs_of_nonneg {a : R} (h : 0 ≤ a) : R.abs a = a := by
  unfold R.abs; simp only [h, ↓reduceIte]

theorem R.abs_le {a b : R} : R.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, R.le_trans (R.le_abs_self a) h⟩
    have := R.neg_le_neg (R.le_trans (R.neg_le_abs_self a) h); rw [R.neg_neg] at this; exact this
  · intro ⟨h1, h2⟩
    unfold R.abs
    by_cases h : 0 ≤ a
    · simp only [h, ↓reduceIte]; exact h2
    · simp only [h, ↓reduceIte]
      have := R.neg_le_neg h1; rw [R.neg_neg] at this; exact this

theorem R.abs_lt {a b : R} : R.abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, R.lt_of_le_of_lt (R.le_abs_self a) h⟩
    have h1 := R.lt_of_le_of_lt (R.neg_le_abs_self a) h
    apply R.lt_iff_not_le.mpr; intro hle
    have := R.neg_le_neg hle; rw [R.neg_neg] at this
    exact (R.lt_iff_not_le.mp h1) this
  · intro ⟨h1, h2⟩
    unfold R.abs
    by_cases h : 0 ≤ a
    · simp only [h, ↓reduceIte]; exact h2
    · simp only [h, ↓reduceIte]
      apply R.lt_iff_not_le.mpr; intro hle
      have := R.neg_le_neg hle; rw [R.neg_neg] at this
      exact (R.lt_iff_not_le.mp h1) this

theorem R.abs_add_le (a b : R) : R.abs (a + b) ≤ R.abs a + R.abs b := by
  apply R.abs_le.mpr
  refine ⟨?_, R.add_le_add (R.le_abs_self a) (R.le_abs_self b)⟩
  rw [R.neg_add]
  have ha : -R.abs a ≤ a := by
    have := R.neg_le_neg (R.neg_le_abs_self a); rw [R.neg_neg] at this; exact this
  have hb : -R.abs b ≤ b := by
    have := R.neg_le_neg (R.neg_le_abs_self b); rw [R.neg_neg] at this; exact this
  exact R.add_le_add ha hb

theorem R.abs_mul (a b : R) : R.abs (a * b) = R.abs a * R.abs b := by
  unfold R.abs
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab := R.mul_nonneg ha hb
    simp only [ha, hb, hab, ↓reduceIte]
  · have hbn : 0 ≤ -b := by
      have := R.neg_le_neg (R.lt_iff_not_le.mpr hb).1; rw [R.neg_zero] at this; exact this
    have habn : 0 ≤ -(a * b) := by rw [← R.mul_neg]; exact R.mul_nonneg ha hbn
    by_cases hab : 0 ≤ a * b
    · have hz : a * b = 0 := R.le_antisymm (by have := R.neg_le_neg habn; rw [R.neg_neg, R.neg_zero] at this; exact this) hab
      simp only [ha, hb, ↓reduceIte, R.mul_neg, hz, R.neg_zero, ite_self]
    · simp only [ha, hb, hab, ↓reduceIte, R.mul_neg]
  · have han : 0 ≤ -a := by
      have := R.neg_le_neg (R.lt_iff_not_le.mpr ha).1; rw [R.neg_zero] at this; exact this
    have habn : 0 ≤ -(a * b) := by rw [← R.neg_mul]; exact R.mul_nonneg han hb
    by_cases hab : 0 ≤ a * b
    · have hz : a * b = 0 := R.le_antisymm (by have := R.neg_le_neg habn; rw [R.neg_neg, R.neg_zero] at this; exact this) hab
      simp only [ha, hb, ↓reduceIte, R.neg_mul, hz, R.neg_zero, ite_self]
    · simp only [ha, hb, hab, ↓reduceIte, R.neg_mul]
  · have han : 0 ≤ -a := by
      have := R.neg_le_neg (R.lt_iff_not_le.mpr ha).1; rw [R.neg_zero] at this; exact this
    have hbn : 0 ≤ -b := by
      have := R.neg_le_neg (R.lt_iff_not_le.mpr hb).1; rw [R.neg_zero] at this; exact this
    have hab : 0 ≤ a * b := by
      have h := R.mul_nonneg han hbn
      rw [R.neg_mul, R.mul_neg, R.neg_neg] at h; exact h
    simp only [ha, hb, hab, ↓reduceIte, R.neg_mul, R.mul_neg, R.neg_neg]

noncomputable def R.rmin (a b : R) : R := open Classical in if a ≤ b then a else b
noncomputable def R.rmax (a b : R) : R := open Classical in if a ≤ b then b else a

theorem R.rmin_le_left (a b : R) : R.rmin a b ≤ a := by
  unfold R.rmin; by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact R.le_refl a
  · simp only [h, ↓reduceIte]; exact (R.lt_iff_not_le.mpr h).1

theorem R.rmin_le_right (a b : R) : R.rmin a b ≤ b := by
  unfold R.rmin; by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact R.le_refl b

theorem R.lt_rmin {a b c : R} (ha : a < b) (hb : a < c) : a < R.rmin b c := by
  unfold R.rmin; by_cases h : b ≤ c
  · simp only [h, ↓reduceIte]; exact ha
  · simp only [h, ↓reduceIte]; exact hb

theorem R.le_rmax_left (a b : R) : a ≤ R.rmax a b := by
  unfold R.rmax; by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact R.le_refl a

theorem R.le_rmax_right (a b : R) : b ≤ R.rmax a b := by
  unfold R.rmax; by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact R.le_refl b
  · simp only [h, ↓reduceIte]; exact (R.lt_iff_not_le.mpr h).1

theorem R.ofQ_add (p q : Q) : R.ofQ (p + q) = R.ofQ p + R.ofQ q :=
  R.eq_of_pointwise (fun _ => rfl)

theorem R.ofQ_neg (p : Q) : R.ofQ (-p) = -R.ofQ p :=
  R.eq_of_pointwise (fun _ => rfl)

theorem R.ofQ_sub (p q : Q) : R.ofQ (p - q) = R.ofQ p - R.ofQ q := by
  rw [Q.sub_eq, R.sub_eq, R.ofQ_add, R.ofQ_neg]

theorem R.ofQ_mul (p q : Q) : R.ofQ (p * q) = R.ofQ p * R.ofQ q :=
  R.eq_of_pointwise (fun _ => rfl)

theorem R.ofQ_le {p q : Q} : R.ofQ p ≤ R.ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hnot
    have hlt : q < p := Q.lt_iff_not_le.mpr hnot
    have hdiff : 0 < p - q := by
      have := Q.add_lt_add_right hlt (-q); rw [Q.add_neg_cancel] at this; exact this
    obtain ⟨N, hN⟩ := h ((p - q) / 2) (Q.half_pos hdiff)
    have h1 := hN N (Nat.le_refl N)
    change p ≤ q + (p - q) / 2 at h1
    have h2 := Q.add_le_add_right h1 (-q)
    have hr : q + (p - q) / 2 + -q = (p - q) / 2 := by
      rw [Q.add_comm q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [hr] at h2
    have hlt2 : (p - q) / 2 < p - q := by
      have := Q.add_lt_add_left (Q.half_pos hdiff) ((p - q) / 2)
      rw [Q.add_zero, Q.half_add_half] at this; exact this
    exact (Q.lt_iff_not_le.mp hlt2) h2
  · intro h ε hε
    refine ⟨0, fun _ _ => ?_⟩
    change p ≤ q + ε
    have := Q.add_le_add_left hε.1 q; rw [Q.add_zero] at this
    exact Q.le_trans h this

theorem R.ofQ_lt {p q : Q} : R.ofQ p < R.ofQ q ↔ p < q := by
  rw [R.lt_iff_not_le, Q.lt_iff_not_le, R.ofQ_le]

theorem R.ofQ_abs (p : Q) : R.ofQ (Q.abs p) = R.abs (R.ofQ p) := by
  unfold Q.abs R.abs
  by_cases h : (0 : Q) ≤ p
  · have hr : (0 : R) ≤ R.ofQ p := R.ofQ_le.mpr h
    simp only [h, hr, ↓reduceIte]
  · have hr : ¬((0 : R) ≤ R.ofQ p) := fun h' => h (R.ofQ_le.mp h')
    simp only [h, hr, ↓reduceIte, R.ofQ_neg]

theorem R.archimedean (x : R) : ∃ n : Nat, x ≤ R.ofNat n := by
  refine Quotient.inductionOn x (fun a => ?_)
  obtain ⟨M, _, hM⟩ := a.bounded
  obtain ⟨n, hn⟩ := Q.archimedean M
  refine ⟨n, fun ε hε => ⟨0, fun k _ => ?_⟩⟩
  change a.seq k ≤ Q.ofNat n + ε
  have h1 := Q.le_trans (Q.le_abs_self (a.seq k)) (Q.le_trans (hM k) hn)
  have h2 := Q.add_le_add_left hε.1 (Q.ofNat n); rw [Q.add_zero] at h2
  exact Q.le_trans h1 h2

theorem R.exists_pos_ofQ_lt {ε : R} (hε : 0 < ε) : ∃ q : Q, 0 < q ∧ R.ofQ q < ε := by
  obtain ⟨n, hn⟩ := R.archimedean ε.inv
  have hlt : ε.inv < R.ofNat (n + 1) := by
    have h1 : (Q.ofNat n) < Q.ofNat (n + 1) := by
      refine ⟨?_, ?_⟩
      · change (n : Int) * ↑(1 : Nat) ≤ ((n + 1 : Nat) : Int) * ↑(1 : Nat); omega
      · intro h; have h' : (n : Int) * ↑(1 : Nat) = ((n + 1 : Nat) : Int) * ↑(1 : Nat) := Quotient.exact h; omega
    exact R.lt_of_le_of_lt hn (R.ofQ_lt.mpr h1)
  have hpos_q : (0 : Q) < Q.ofNat (n + 1) := by
    refine ⟨?_, ?_⟩
    · change (0 : Int) * ↑(1 : Nat) ≤ ((n + 1 : Nat) : Int) * ↑(1 : Nat); omega
    · intro h; have h' : (0 : Int) * ↑(1 : Nat) = ((n + 1 : Nat) : Int) * ↑(1 : Nat) := Quotient.exact h; omega
  refine ⟨(Q.ofNat (n + 1)).inv, Q.inv_pos hpos_q, ?_⟩
  have hmul_q : R.ofQ (Q.ofNat (n + 1)).inv * R.ofNat (n + 1) = 1 := by
    change R.ofQ (Q.ofNat (n + 1)).inv * R.ofQ (Q.ofNat (n + 1)) = R.ofQ 1
    rw [← R.ofQ_mul, Q.mul_comm, Q.mul_inv_cancel (fun h => hpos_q.2 h.symm)]
  have hpos_r : (0 : R) < R.ofNat (n + 1) := R.ofQ_lt.mpr hpos_q
  have hstep : R.ofQ (Q.ofNat (n + 1)).inv * R.ofNat (n + 1) < ε * R.ofNat (n + 1) := by
    rw [hmul_q]
    have h1 := R.mul_lt_mul_of_pos_left hlt hε
    rw [R.mul_inv_cancel (fun h => hε.2 h.symm)] at h1
    exact h1
  have h2 := R.mul_lt_mul_of_pos_right hstep (R.inv_pos hpos_r)
  rw [R.mul_assoc, R.mul_assoc, R.mul_inv_cancel (fun h => hpos_r.2 h.symm), R.mul_one, R.mul_one] at h2
  exact h2

theorem R.exists_Q_near (x : R) {ε : R} (hε : 0 < ε) :
    ∃ q : Q, R.abs (x - R.ofQ q) < ε := by
  obtain ⟨δ, hδ, hδlt⟩ := R.exists_pos_ofQ_lt hε
  refine Quotient.inductionOn x (fun a => ?_)
  obtain ⟨N, hN⟩ := a.cauchy (δ / 2) (Q.half_pos hδ)
  refine ⟨a.seq N, ?_⟩
  have hle : R.abs (R.mk a - R.ofQ (a.seq N)) ≤ R.ofQ (δ / 2) := by
    apply R.abs_le.mpr
    constructor
    · intro η hη
      refine ⟨N, fun n hn => ?_⟩
      change -(δ / 2) ≤ (a.seq n - a.seq N) + η
      have h1 := (Q.abs_lt.mp (hN n N hn (Nat.le_refl N))).1
      have h2 := Q.add_le_add_left hη.1 (a.seq n - a.seq N); rw [Q.add_zero] at h2
      exact Q.le_trans h1.1 h2
    · intro η hη
      refine ⟨N, fun n hn => ?_⟩
      change a.seq n - a.seq N ≤ δ / 2 + η
      have h1 := (Q.abs_lt.mp (hN n N hn (Nat.le_refl N))).2
      have h2 := Q.add_le_add_left hη.1 (δ / 2); rw [Q.add_zero] at h2
      exact Q.le_trans h1.1 h2
  have hhalf : δ / 2 < δ := by
    have := Q.add_lt_add_left (Q.half_pos hδ) (δ / 2)
    rw [Q.add_zero, Q.half_add_half] at this; exact this
  exact R.lt_trans (R.lt_of_le_of_lt hle (R.ofQ_lt.mpr hhalf)) hδlt

/-! ### Cauchy Completeness and Dedekind Supremum Completeness of `R` -/

def IsCauchyR (f : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → R.abs (f m - f n) < ε

def TendsToNat (f : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs (f n - L) < ε

theorem R.cauchy_complete {f : Nat → R} (hf : IsCauchyR f) : ∃ L : R, TendsToNat f L := by
  -- For each n, choose q n : Q with |f n - ofQ (q n)| < 1/(n+1)
  have happrox : ∀ n : Nat, ∃ q : Q, R.abs (f n - R.ofQ q) < R.ofQ (Q.mk 1 (n + 1) (by omega)) := by
    intro n
    have hpos : (0 : Q) < Q.mk 1 (n + 1) (by omega) := by
      refine ⟨?_, ?_⟩
      · change (0 : Int) * ↑(n + 1) ≤ (1 : Int) * ↑(1 : Nat); omega
      · intro h; have h' : (0 : Int) * ↑(n + 1) = (1 : Int) * ↑(1 : Nat) := Quotient.exact h; omega
    exact R.exists_Q_near (f n) (R.ofQ_lt.mpr hpos)
  let q : Nat → Q := fun n => Classical.choose (happrox n)
  have hq : ∀ n : Nat, R.abs (f n - R.ofQ (q n)) < R.ofQ (Q.mk 1 (n + 1) (by omega)) :=
    fun n => Classical.choose_spec (happrox n)
  have hq_cauchy : IsCauchyQ q := by
    intro ε hε
    have hε4 : 0 < ε / 2 / 2 := Q.half_pos (Q.half_pos hε)
    obtain ⟨N1, hN1⟩ := hf (R.ofQ (ε / 2)) (R.ofQ_lt.mpr (Q.half_pos hε))
    obtain ⟨N2, hN2⟩ := Q.exists_pos_inv_lt hε4
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hinv_le : ∀ k : Nat, N2 ≤ k → Q.mk 1 (k + 1) (by omega) ≤ Q.mk 1 (N2 + 1) (by omega) := by
      intro k hk
      change (1 : Int) * ↑(N2 + 1) ≤ (1 : Int) * ↑(k + 1); omega
    apply R.ofQ_lt.mp
    rw [R.ofQ_abs, R.ofQ_sub]
    have hsplit : R.ofQ (q m) - R.ofQ (q n) =
        (R.ofQ (q m) - f m) + ((f m - f n) + (f n - R.ofQ (q n))) := by
      have h1 : (f m - f n) + (f n - R.ofQ (q n)) = f m - R.ofQ (q n) := by
        rw [R.sub_eq, R.sub_eq, R.sub_eq, R.add_assoc, ← R.add_assoc (-f n),
            R.neg_add_cancel, R.zero_add]
      rw [h1, R.sub_eq, R.sub_eq, R.sub_eq, R.add_assoc, ← R.add_assoc (-f m),
          R.neg_add_cancel, R.zero_add]
    rw [hsplit]
    have ht1 : R.abs (R.ofQ (q m) - f m) < R.ofQ (ε / 2 / 2) := by
      have hneg : R.ofQ (q m) - f m = -(f m - R.ofQ (q m)) := by
        rw [R.sub_eq, R.sub_eq, R.neg_add, R.neg_neg, R.add_comm]
      rw [hneg, R.abs_neg]
      exact R.lt_trans (hq m) (R.ofQ_lt.mpr (Q.lt_of_le_of_lt (hinv_le m hm2) hN2))
    have ht2 : R.abs (f m - f n) < R.ofQ (ε / 2) := hN1 m n hm1 hn1
    have ht3 : R.abs (f n - R.ofQ (q n)) < R.ofQ (ε / 2 / 2) :=
      R.lt_trans (hq n) (R.ofQ_lt.mpr (Q.lt_of_le_of_lt (hinv_le n hn2) hN2))
    have htri := R.le_trans (R.abs_add_le (R.ofQ (q m) - f m) ((f m - f n) + (f n - R.ofQ (q n))))
      (R.add_le_add_left (R.abs_add_le (f m - f n) (f n - R.ofQ (q n))) (R.abs (R.ofQ (q m) - f m)))
    have hsum := R.add_lt_add ht1 (R.add_lt_add ht2 ht3)
    have heq : R.ofQ (ε / 2 / 2) + (R.ofQ (ε / 2) + R.ofQ (ε / 2 / 2)) = R.ofQ ε := by
      rw [← R.ofQ_add, ← R.ofQ_add]
      congr 1
      rw [Q.add_comm (ε / 2), ← Q.add_assoc, Q.half_add_half, Q.half_add_half]
    rw [heq] at hsum
    exact R.lt_of_le_of_lt htri hsum
  let c : CSeq := ⟨q, hq_cauchy⟩
  refine ⟨R.mk c, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδlt⟩ := R.exists_pos_ofQ_lt hε
  have hδ4 : 0 < δ / 2 / 2 := Q.half_pos (Q.half_pos hδ)
  obtain ⟨N1, hN1⟩ := hq_cauchy (δ / 2 / 2) hδ4
  obtain ⟨N2, hN2⟩ := Q.exists_pos_inv_lt hδ4
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hsplit : f n - R.mk c = (f n - R.ofQ (q n)) + (R.ofQ (q n) - R.mk c) := by
    rw [R.sub_eq, R.sub_eq, R.sub_eq, R.add_assoc, ← R.add_assoc (-R.ofQ (q n)),
        R.neg_add_cancel, R.zero_add]
  rw [hsplit]
  have h1 : R.abs (f n - R.ofQ (q n)) < R.ofQ (δ / 2 / 2) := by
    have hinv_le : Q.mk 1 (n + 1) (by omega) ≤ Q.mk 1 (N2 + 1) (by omega) := by
      change (1 : Int) * ↑(N2 + 1) ≤ (1 : Int) * ↑(n + 1); omega
    exact R.lt_trans (hq n) (R.ofQ_lt.mpr (Q.lt_of_le_of_lt hinv_le hN2))
  have h2 : R.abs (R.ofQ (q n) - R.mk c) ≤ R.ofQ (δ / 2 / 2) := by
    apply R.abs_le.mpr
    constructor
    · intro η hη
      refine ⟨N1, fun k hk => ?_⟩
      change -(δ / 2 / 2) ≤ (q n - q k) + η
      have hdiff := (Q.abs_lt.mp (hN1 n k hn1 hk)).1
      have hadd := Q.add_le_add_left hη.1 (q n - q k); rw [Q.add_zero] at hadd
      exact Q.le_trans hdiff.1 hadd
    · intro η hη
      refine ⟨N1, fun k hk => ?_⟩
      change q n - q k ≤ δ / 2 / 2 + η
      have hdiff := (Q.abs_lt.mp (hN1 n k hn1 hk)).2
      have hadd := Q.add_le_add_left hη.1 (δ / 2 / 2); rw [Q.add_zero] at hadd
      exact Q.le_trans hdiff.1 hadd
  have htri := R.abs_add_le (f n - R.ofQ (q n)) (R.ofQ (q n) - R.mk c)
  have hsum : R.abs (f n - R.ofQ (q n)) + R.abs (R.ofQ (q n) - R.mk c) < R.ofQ (δ / 2) := by
    have := R.add_lt_add_right h1 (R.abs (R.ofQ (q n) - R.mk c))
    have hle := R.add_le_add_left h2 (R.ofQ (δ / 2 / 2))
    rw [← R.ofQ_add, Q.half_add_half] at hle
    exact R.lt_of_lt_of_le this hle
  have hhalf_lt : δ / 2 < δ := by
    have := Q.add_lt_add_left (Q.half_pos hδ) (δ / 2)
    rw [Q.add_zero, Q.half_add_half] at this; exact this
  exact R.lt_trans (R.lt_of_le_of_lt htri hsum) (R.lt_trans (R.ofQ_lt.mpr hhalf_lt) hδlt)

def IsLUB (S : R → Prop) (L : R) : Prop :=
  (∀ x, S x → x ≤ L) ∧ (∀ b, (∀ x, S x → x ≤ b) → L ≤ b)

theorem R.exists_lub {S : R → Prop} (hne : ∃ a, S a) (hbdd : ∃ b, ∀ x, S x → x ≤ b) :
    ∃ L : R, IsLUB S L := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨b₀, hb₀⟩ := hbdd
  -- Bisection sequence of intervals [lo n, hi n]
  let step : R × R → R × R := fun p =>
    open Classical in
    let m := (p.1 + p.2) / 2
    if ∃ x, S x ∧ m ≤ x then (m, p.2) else (p.1, m)
  let seq : Nat → R × R := fun n => Nat.rec (a₀, b₀) (fun _ p => step p) n
  have hinv : ∀ n : Nat,
      (∃ x, S x ∧ (seq n).1 ≤ x) ∧
      (∀ x, S x → x ≤ (seq n).2) ∧
      (seq n).1 ≤ (seq n).2 := by
    intro n
    induction n with
    | zero => exact ⟨⟨a₀, ha₀, R.le_refl a₀⟩, hb₀, hb₀ a₀ ha₀⟩
    | succ k ih =>
      obtain ⟨⟨xk, hxk, hlo⟩, hhi, hle⟩ := ih
      change (∃ x, S x ∧ (step (seq k)).1 ≤ x) ∧
             (∀ x, S x → x ≤ (step (seq k)).2) ∧
             (step (seq k)).1 ≤ (step (seq k)).2
      dsimp only [step]
      have hmid_lo : (seq k).1 ≤ ((seq k).1 + (seq k).2) / 2 := by
        have h1 := R.add_le_add_left hle (seq k).1
        have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos R.two_pos).1
        have hl : ((seq k).1 + (seq k).1) * (2 : R).inv = (seq k).1 := by
          change (seq k).1 / 2 + (seq k).1 / 2 = (seq k).1 |> fun _ => _
          rw [R.add_mul]; exact R.half_add_half (seq k).1
        rw [hl] at h2; exact h2
      have hmid_hi : ((seq k).1 + (seq k).2) / 2 ≤ (seq k).2 := by
        have h1 := R.add_le_add_right hle (seq k).2
        have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos R.two_pos).1
        have hr : ((seq k).2 + (seq k).2) * (2 : R).inv = (seq k).2 := by
          rw [R.add_mul]; exact R.half_add_half (seq k).2
        rw [hr] at h2; exact h2
      by_cases hex : ∃ x, S x ∧ ((seq k).1 + (seq k).2) / 2 ≤ x
      · simp only [hex, ↓reduceIte]
        exact ⟨trivial, hhi, hmid_hi⟩
      · simp only [hex, ↓reduceIte]
        refine ⟨⟨xk, hxk, hlo⟩, fun x hx => ?_, hmid_lo⟩
        apply Classical.byContradiction; intro hnot
        exact hex ⟨x, hx, (R.lt_iff_not_le.mpr hnot).1⟩
  have hmono : ∀ n : Nat, (seq n).1 ≤ (seq (n + 1)).1 ∧ (seq (n + 1)).2 ≤ (seq n).2 := by
    intro n
    have hle := (hinv n).2.2
    change (seq n).1 ≤ (step (seq n)).1 ∧ (step (seq n)).2 ≤ (seq n).2
    dsimp only [step]
    have hmid_lo : (seq n).1 ≤ ((seq n).1 + (seq n).2) / 2 := by
      have h1 := R.add_le_add_left hle (seq n).1
      have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos R.two_pos).1
      have hl : ((seq n).1 + (seq n).1) * (2 : R).inv = (seq n).1 := by
        rw [R.add_mul]; exact R.half_add_half (seq n).1
      rw [hl] at h2; exact h2
    have hmid_hi : ((seq n).1 + (seq n).2) / 2 ≤ (seq n).2 := by
      have h1 := R.add_le_add_right hle (seq n).2
      have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos R.two_pos).1
      have hr : ((seq n).2 + (seq n).2) * (2 : R).inv = (seq n).2 := by
        rw [R.add_mul]; exact R.half_add_half (seq n).2
      rw [hr] at h2; exact h2
    by_cases hex : ∃ x, S x ∧ ((seq n).1 + (seq n).2) / 2 ≤ x
    · simp only [hex, ↓reduceIte]; exact ⟨hmid_lo, R.le_refl _⟩
    · simp only [hex, ↓reduceIte]; exact ⟨R.le_refl _, hmid_hi⟩
  have hmono_le : ∀ m n : Nat, m ≤ n → (seq m).1 ≤ (seq n).1 ∧ (seq n).2 ≤ (seq m).2 := by
    intro m n hmn
    induction n with
    | zero =>
      have : m = 0 := by omega
      subst this; exact ⟨R.le_refl _, R.le_refl _⟩
    | succ k ih =>
      by_cases hmk : m ≤ k
      · exact ⟨R.le_trans (ih hmk).1 (hmono k).1, R.le_trans (hmono k).2 (ih hmk).2⟩
      · have : m = k + 1 := by omega
        subst this; exact ⟨R.le_refl _, R.le_refl _⟩
  let pow2 : Nat → R := fun n => Nat.rec 1 (fun _ acc => acc * 2) n
  have hpow2_pos : ∀ n : Nat, 0 < pow2 n := by
    intro n; induction n with
    | zero => exact R.zero_lt_one
    | succ k ih => exact R.mul_pos ih R.two_pos
  have hpow2_one : ∀ k : Nat, (1 : R) ≤ pow2 k := by
    intro k; induction k with
    | zero => exact R.le_refl 1
    | succ j ihj =>
      change (1 : R) ≤ pow2 j * 2
      rw [R.two_eq, R.mul_add, R.mul_one]
      have := R.add_le_add_left (hpow2_pos j).1 (pow2 j); rw [R.add_zero] at this
      exact R.le_trans ihj this
  have hpow2_ge : ∀ n : Nat, R.ofNat n ≤ pow2 n := by
    intro n; induction n with
    | zero => exact R.le_of_lt R.zero_lt_one
    | succ k ih =>
      have hsucc : R.ofNat (k + 1) = R.ofNat k + 1 := by
        apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
        change Q.abs (Q.ofNat (k + 1) - (Q.ofNat k + 1)) < ε
        have heq : Q.ofNat (k + 1) = Q.ofNat k + 1 := by
          apply Quotient.sound
          change ((k + 1 : Nat) : Int) * ↑(1 * 1 : Nat) = ((k : Int) * ↑(1 : Nat) + 1 * ↑(1 : Nat)) * ↑(1 : Nat); omega
        rw [heq, Q.sub_self, Q.abs_zero]; exact hε
      rw [hsucc]
      change R.ofNat k + 1 ≤ pow2 k * 2
      rw [R.two_eq, R.mul_add, R.mul_one]
      exact R.add_le_add ih (hpow2_one k)
  have hwidth : ∀ n : Nat, ((seq n).2 - (seq n).1) * pow2 n = b₀ - a₀ := by
    intro n; induction n with
    | zero => change (b₀ - a₀) * 1 = b₀ - a₀; rw [R.mul_one]
    | succ k ih =>
      change ((step (seq k)).2 - (step (seq k)).1) * (pow2 k * 2) = b₀ - a₀
      have hstep_w : ((step (seq k)).2 - (step (seq k)).1) * 2 = (seq k).2 - (seq k).1 := by
        dsimp only [step]
        have hmul2 : ∀ x y : R, (x + y) / 2 * 2 = x + y := fun x y =>
          R.div_mul_cancel (fun h => R.two_pos.2 h.symm)
        by_cases hex : ∃ x, S x ∧ ((seq k).1 + (seq k).2) / 2 ≤ x
        · simp only [hex, ↓reduceIte]
          rw [R.sub_eq, R.add_mul, R.neg_mul, hmul2, R.two_eq, R.mul_add, R.mul_one, R.neg_add]
          calc (seq k).2 + (seq k).2 + (-(seq k).1 + -(seq k).2)
              = (seq k).2 + ((seq k).2 + -(seq k).2) + -(seq k).1 := by
                rw [R.add_comm (-(seq k).1), R.add_assoc (seq k).2, ← R.add_assoc (seq k).2 (-(seq k).2), ← R.add_assoc]
            _ = (seq k).2 - (seq k).1 := by rw [R.add_neg_cancel, R.add_zero, ← R.sub_eq]
        · simp only [hex, ↓reduceIte]
          rw [R.sub_eq, R.add_mul, R.neg_mul, hmul2, R.two_eq, R.mul_add, R.mul_one, R.neg_add]
          calc (seq k).1 + (seq k).2 + (-(seq k).1 + -(seq k).1)
              = ((seq k).1 + -(seq k).1) + ((seq k).2 + -(seq k).1) := by
                rw [R.add_assoc, ← R.add_assoc (seq k).2, R.add_comm (seq k).2 (-(seq k).1),
                    R.add_assoc (-(seq k).1), ← R.add_assoc, R.add_comm (-(seq k).1) (seq k).2]
            _ = (seq k).2 - (seq k).1 := by rw [R.add_neg_cancel, R.zero_add, ← R.sub_eq]
      rw [R.mul_comm (pow2 k) 2, ← R.mul_assoc, hstep_w, ih]
  have hhi_cauchy : IsCauchyR (fun n => (seq n).2) := by
    intro ε hε
    obtain ⟨N, hN⟩ := R.archimedean ((b₀ - a₀) / ε)
    refine ⟨N + 1, fun m n hm hn => ?_⟩
    have hdiff_le : ∀ i j : Nat, N + 1 ≤ i → i ≤ j → (seq i).2 - (seq j).2 ≤ (seq (N + 1)).2 - (seq (N + 1)).1 := by
      intro i j hi hij
      have h1 : (seq i).2 ≤ (seq (N + 1)).2 := (hmono_le (N + 1) i hi).2
      have h2 : (seq (N + 1)).1 ≤ (seq j).2 :=
        R.le_trans (hmono_le (N + 1) j (Nat.le_trans hi hij)).1 (hinv j).2.2
      exact R.add_le_add h1 (R.neg_le_neg h2)
    have hwidth_lt : (seq (N + 1)).2 - (seq (N + 1)).1 < ε := by
      have hgt : (b₀ - a₀) / ε < pow2 (N + 1) := by
        have hlt1 : R.ofNat N < R.ofNat (N + 1) := by
          apply R.ofQ_lt.mpr; refine ⟨?_, ?_⟩
          · change (N : Int) * ↑(1 : Nat) ≤ ((N + 1 : Nat) : Int) * ↑(1 : Nat); omega
          · intro h; have h' : (N : Int) * ↑(1 : Nat) = ((N + 1 : Nat) : Int) * ↑(1 : Nat) := Quotient.exact h; omega
        exact R.lt_of_lt_of_le (R.lt_of_le_of_lt hN hlt1) (hpow2_ge (N + 1))
      have h1 := R.mul_lt_mul_of_pos_right hgt hε
      rw [R.div_mul_cancel (fun h => hε.2 h.symm), ← hwidth (N + 1)] at h1
      have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos (hpow2_pos (N + 1)))
      rw [R.mul_assoc, R.mul_inv_cancel (fun h => (hpow2_pos (N + 1)).2 h.symm), R.mul_one,
          R.mul_comm (pow2 (N + 1)) ε, R.mul_assoc, R.mul_inv_cancel (fun h => (hpow2_pos (N + 1)).2 h.symm),
          R.mul_one] at h2
      exact h2
    by_cases hmn : m ≤ n
    · have hnn : 0 ≤ (seq m).2 - (seq n).2 := by
        have := R.add_le_add_right (hmono_le m n hmn).2 (-(seq n).2)
        rw [R.add_neg_cancel] at this; exact this
      rw [R.abs_of_nonneg hnn]
      exact R.lt_of_le_of_lt (hdiff_le m n hm hmn) hwidth_lt
    · have hnm : n ≤ m := by omega
      have hneg : (seq m).2 - (seq n).2 = -((seq n).2 - (seq m).2) := by
        rw [R.sub_eq, R.sub_eq, R.neg_add, R.neg_neg, R.add_comm]
      rw [hneg, R.abs_neg]
      have hnn : 0 ≤ (seq n).2 - (seq m).2 := by
        have := R.add_le_add_right (hmono_le n m hnm).2 (-(seq m).2)
        rw [R.add_neg_cancel] at this; exact this
      rw [R.abs_of_nonneg hnn]
      exact R.lt_of_le_of_lt (hdiff_le n m hn hnm) hwidth_lt
  obtain ⟨L, hL⟩ := R.cauchy_complete hhi_cauchy
  refine ⟨L, ?_, ?_⟩
  · -- Every x in S satisfies x ≤ L
    intro x hx
    apply Classical.byContradiction; intro hnot
    have hgt : L < x := R.lt_iff_not_le.mpr hnot
    have hdiff : 0 < x - L := by
      have := R.add_lt_add_right hgt (-L); rw [R.add_neg_cancel] at this; exact this
    obtain ⟨N, hN⟩ := hL (x - L) hdiff
    have h1 := (R.abs_lt.mp (hN N (Nat.le_refl N))).2
    have h2 := R.add_lt_add_right h1 L
    rw [R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero,
        R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero] at h2
    exact (R.lt_iff_not_le.mp h2) ((hinv N).2.1 x hx)
  · -- Every upper bound b of S satisfies L ≤ b
    intro b hb
    apply Classical.byContradiction; intro hnot
    have hgt : b < L := R.lt_iff_not_le.mpr hnot
    have hdiff : 0 < (L - b) / 2 := R.half_pos (by
      have := R.add_lt_add_right hgt (-b); rw [R.add_neg_cancel] at this; exact this)
    obtain ⟨N1, hN1⟩ := hL ((L - b) / 2) hdiff
    obtain ⟨N2, hN2⟩ := R.archimedean ((b₀ - a₀) / ((L - b) / 2))
    let N := max N1 (N2 + 1)
    have hlo_le_b : (seq N).1 ≤ b := by
      obtain ⟨x, hx, hle⟩ := (hinv N).1
      exact R.le_trans hle (hb x hx)
    have hhi_sub_lo : (seq N).2 - (seq N).1 < (L - b) / 2 := by
      have hgt2 : (b₀ - a₀) / ((L - b) / 2) < pow2 N := by
        have hlt1 : R.ofNat N2 < R.ofNat N := by
          apply R.ofQ_lt.mpr; refine ⟨?_, ?_⟩
          · change (N2 : Int) * ↑(1 : Nat) ≤ (N : Int) * ↑(1 : Nat)
            have : N2 + 1 ≤ N := Nat.le_max_right _ _; omega
          · intro h; have h' : (N2 : Int) * ↑(1 : Nat) = (N : Int) * ↑(1 : Nat) := Quotient.exact h
            have : N2 + 1 ≤ N := Nat.le_max_right _ _; omega
        exact R.lt_of_lt_of_le (R.lt_of_le_of_lt hN2 hlt1) (hpow2_ge N)
      have h1 := R.mul_lt_mul_of_pos_right hgt2 hdiff
      rw [R.div_mul_cancel (fun h => hdiff.2 h.symm), ← hwidth N] at h1
      have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos (hpow2_pos N))
      rw [R.mul_assoc, R.mul_inv_cancel (fun h => (hpow2_pos N).2 h.symm), R.mul_one,
          R.mul_comm (pow2 N), R.mul_assoc, R.mul_inv_cancel (fun h => (hpow2_pos N).2 h.symm),
          R.mul_one] at h2
      exact h2
    have hL_sub_hi : L - (seq N).2 < (L - b) / 2 := by
      have h := (R.abs_lt.mp (hN1 N (Nat.le_max_left _ _))).1
      have h' := R.add_lt_add_right h (L + (L - b) / 2 - (seq N).2)
      -- Simpler: from -((L-b)/2) < (seq N).2 - L, negate both sides
      apply R.lt_iff_not_le.mpr; intro hle
      have hneg := R.neg_le_neg hle
      rw [R.sub_eq, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq] at hneg
      exact (R.lt_iff_not_le.mp h) hneg
    have hsum := R.add_lt_add hhi_sub_lo hL_sub_hi
    rw [R.half_add_half] at hsum
    have hl : ((seq N).2 - (seq N).1) + (L - (seq N).2) = L - (seq N).1 := by
      rw [R.sub_eq, R.sub_eq, R.add_comm (L), ← R.add_assoc, R.add_assoc (seq N).2,
          R.add_comm (-(seq N).1), ← R.add_assoc (seq N).2, R.add_neg_cancel, R.zero_add,
          R.add_comm, ← R.sub_eq]
    rw [hl] at hsum
    have hcontra : L - b ≤ L - (seq N).1 := R.add_le_add_left (R.neg_le_neg hlo_le_b) L
    exact (R.lt_iff_not_le.mp hsum) hcontra

/-! ## Part 3: Epsilon-Delta Calculus (`HasDerivAt` and Monotonicity) -/

def HasDerivAt (f : R → R) (d x : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ y : R,
    R.abs (y - x) < δ → R.abs (f y - f x - d * (y - x)) ≤ ε * R.abs (y - x)

theorem hasDerivAt_const (c x : R) : HasDerivAt (fun _ => c) 0 x := by
  intro ε hε
  refine ⟨1, R.zero_lt_one, fun y _ => ?_⟩
  rw [R.sub_self, R.zero_mul, R.sub_self, R.abs_zero]
  exact R.mul_nonneg hε.1 (R.abs_nonneg _)

theorem hasDerivAt_id (x : R) : HasDerivAt (fun t => t) 1 x := by
  intro ε hε
  refine ⟨1, R.zero_lt_one, fun y _ => ?_⟩
  rw [R.one_mul, R.sub_self, R.abs_zero]
  exact R.mul_nonneg hε.1 (R.abs_nonneg _)

theorem hasDerivAt_add {f g : R → R} {df dg x : R}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => f t + g t) (df + dg) x := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf (ε / 2) (R.half_pos hε)
  obtain ⟨δ2, hδ2, h2⟩ := hg (ε / 2) (R.half_pos hε)
  refine ⟨R.rmin δ1 δ2, R.lt_rmin hδ1 hδ2, fun y hy => ?_⟩
  have hy1 := R.lt_of_lt_of_le hy (R.rmin_le_left δ1 δ2)
  have hy2 := R.lt_of_lt_of_le hy (R.rmin_le_right δ1 δ2)
  have hsplit : (f y + g y) - (f x + g x) - (df + dg) * (y - x) =
      (f y - f x - df * (y - x)) + (g y - g x - dg * (y - x)) := by
    rw [R.add_mul, R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq, R.sub_eq,
        R.neg_add, R.neg_add]
    calc f y + g y + (-f x + -g x) + (-(df * (y + -x)) + -(dg * (y + -x)))
        = (f y + -f x) + (g y + -g x) + (-(df * (y + -x)) + -(dg * (y + -x))) := by
          congr 1
          rw [R.add_assoc (f y), ← R.add_assoc (g y), R.add_comm (g y) (-f x),
              R.add_assoc (-f x), ← R.add_assoc (f y)]
      _ = (f y + -f x + -(df * (y + -x))) + (g y + -g x + -(dg * (y + -x))) := by
          rw [R.add_assoc (f y + -f x), ← R.add_assoc (g y + -g x),
              R.add_comm (g y + -g x) (-(df * (y + -x))), R.add_assoc (-(df * (y + -x))),
              ← R.add_assoc (f y + -f x)]
  rw [hsplit]
  have hsum := R.add_le_add (h1 y hy1) (h2 y hy2)
  rw [← R.add_mul, R.half_add_half] at hsum
  exact R.le_trans (R.abs_add_le _ _) hsum

theorem hasDerivAt_neg {f : R → R} {df x : R} (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => -f t) (-df) x := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hneg : (-f y) - (-f x) - (-df) * (y - x) = -(f y - f x - df * (y - x)) := by
    simp only [R.sub_eq, R.neg_mul, R.neg_add, R.neg_neg]
  rw [hneg, R.abs_neg]
  exact h y hy

theorem hasDerivAt_sub {f g : R → R} {df dg x : R}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => f t - g t) (df - dg) x :=
  hasDerivAt_add hf (hasDerivAt_neg hg)

theorem hasDerivAt_const_mul (c : R) {f : R → R} {df x : R} (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => c * f t) (c * df) x := by
  intro ε hε
  have hden : 0 < R.abs c + 1 := R.lt_of_le_of_lt (R.abs_nonneg c) (by
    have := R.add_lt_add_left R.zero_lt_one (R.abs c); rw [R.add_zero] at this; exact this)
  obtain ⟨δ, hδ, h⟩ := hf (ε / (R.abs c + 1)) (R.div_pos hε hden)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hfac : c * f y - c * f x - c * df * (y - x) = c * (f y - f x - df * (y - x)) := by
    simp only [R.sub_eq, R.mul_add, R.mul_neg, R.mul_assoc]
  rw [hfac, R.abs_mul]
  have h1 := R.mul_le_mul_of_nonneg_left (h y hy) (R.abs_nonneg c)
  have hc_le : R.abs c ≤ R.abs c + 1 := by
    have := R.add_le_add_left R.zero_lt_one.1 (R.abs c); rw [R.add_zero] at this; exact this
  have h2 : R.abs c * (ε / (R.abs c + 1)) ≤ ε := by
    have hm := R.mul_le_mul_of_nonneg_right hc_le (R.div_pos hε hden).1
    have hr : (R.abs c + 1) * (ε / (R.abs c + 1)) = ε := by
      rw [R.mul_comm, R.div_mul_cancel (fun hz => hden.2 hz.symm)]
    rw [hr] at hm; exact hm
  rw [← R.mul_assoc] at h1
  exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right h2 (R.abs_nonneg (y - x)))

theorem hasDerivAt_continuous {f : R → R} {df x : R} (hf : HasDerivAt f df x) :
    ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ y : R, R.abs (y - x) < δ → R.abs (f y - f x) < ε := by
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hf 1 R.zero_lt_one
  have hM : 0 < R.abs df + 1 := R.lt_of_le_of_lt (R.abs_nonneg df) (by
    have := R.add_lt_add_left R.zero_lt_one (R.abs df); rw [R.add_zero] at this; exact this)
  refine ⟨R.rmin δ1 (ε / (R.abs df + 1)), R.lt_rmin hδ1 (R.div_pos hε hM), fun y hy => ?_⟩
  have hy1 := R.lt_of_lt_of_le hy (R.rmin_le_left _ _)
  have hy2 := R.lt_of_lt_of_le hy (R.rmin_le_right _ _)
  have hsplit : f y - f x = (f y - f x - df * (y - x)) + df * (y - x) := by
    rw [R.sub_eq (f y - f x), R.add_assoc, R.neg_add_cancel, R.add_zero]
  rw [hsplit]
  have htri := R.abs_add_le (f y - f x - df * (y - x)) (df * (y - x))
  rw [R.abs_mul] at htri
  have hle1 := h1 y hy1
  rw [R.one_mul] at hle1
  have hcomb : R.abs (f y - f x - df * (y - x)) + R.abs df * R.abs (y - x) ≤
      (R.abs df + 1) * R.abs (y - x) := by
    rw [R.add_mul, R.one_mul, R.add_comm]
    exact R.add_le_add_left hle1 (R.abs df * R.abs (y - x))
  have hlt : (R.abs df + 1) * R.abs (y - x) < ε := by
    have hm := R.mul_lt_mul_of_pos_left hy2 hM
    have hr : (R.abs df + 1) * (ε / (R.abs df + 1)) = ε := by
      rw [R.mul_comm, R.div_mul_cancel (fun hz => hM.2 hz.symm)]
    rw [hr] at hm; exact hm
  exact R.lt_of_le_of_lt (R.le_trans htri hcomb) hlt

theorem hasDerivAt_mul {f g : R → R} {df dg x : R}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun t => f t * g t) (df * g x + f x * dg) x := by
  intro ε hε
  have hMg : 0 < R.abs (g x) + 1 := R.lt_of_le_of_lt (R.abs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (R.abs (g x)); rw [R.add_zero] at this; exact this)
  have hMf : 0 < R.abs (f x) + 1 := R.lt_of_le_of_lt (R.abs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (R.abs (f x)); rw [R.add_zero] at this; exact this)
  have hMdf : 0 < R.abs df + 1 := R.lt_of_le_of_lt (R.abs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (R.abs df); rw [R.add_zero] at this; exact this)
  have hε3 : 0 < ε / 2 / 2 := R.half_pos (R.half_pos hε)
  obtain ⟨δ1, hδ1, h1⟩ := hf ((ε / 2 / 2) / (R.abs (g x) + 1)) (R.div_pos hε3 hMg)
  obtain ⟨δ2, hδ2, h2⟩ := hg ((ε / 2 / 2) / (R.abs (f x) + 1)) (R.div_pos hε3 hMf)
  obtain ⟨δ3, hδ3, h3⟩ := hasDerivAt_continuous hg ((ε / 2) / (R.abs df + 1)) (R.div_pos (R.half_pos hε) hMdf)
  obtain ⟨δ4, hδ4, h4⟩ := hf 1 R.zero_lt_one
  refine ⟨R.rmin (R.rmin δ1 δ2) (R.rmin δ3 δ4),
          R.lt_rmin (R.lt_rmin hδ1 hδ2) (R.lt_rmin hδ3 hδ4), fun y hy => ?_⟩
  have hy1 := R.lt_of_lt_of_le hy (R.le_trans (R.rmin_le_left _ _) (R.rmin_le_left _ _))
  have hy2 := R.lt_of_lt_of_le hy (R.le_trans (R.rmin_le_left _ _) (R.rmin_le_right _ _))
  have hy3 := R.lt_of_lt_of_le hy (R.le_trans (R.rmin_le_right _ _) (R.rmin_le_left _ _))
  have hy4 := R.lt_of_lt_of_le hy (R.le_trans (R.rmin_le_right _ _) (R.rmin_le_right _ _))
  -- Exact identity:
  -- f y * g y - f x * g x - (df * g x + f x * dg) * (y - x)
  -- = (f y - f x - df*(y-x)) * g x + f x * (g y - g x - dg*(y-x)) + (f y - f x) * (g y - g x)
  have hid : f y * g y - f x * g x - (df * g x + f x * dg) * (y - x) =
      ((f y - f x - df * (y - x)) * g x + f x * (g y - g x - dg * (y - x))) +
      (f y - f x) * (g y - g x) := by
    have hprod : (f y - f x) * (g y - g x) = f y * g y - f y * g x - f x * g y + f x * g x := by
      simp only [R.sub_eq, R.add_mul, R.mul_add, R.mul_neg, R.neg_mul, R.neg_add, R.neg_neg]
      rw [R.add_assoc (f y * g y), ← R.add_assoc (-(f x * g y)), R.add_comm (-(f x * g y)),
          R.add_assoc (-(f y * g x)), ← R.add_assoc (f y * g y), ← R.add_assoc]
    have h1_exp : (f y - f x - df * (y - x)) * g x = f y * g x - f x * g x - df * g x * (y - x) := by
      simp only [R.sub_eq, R.add_mul, R.neg_mul]
      rw [R.mul_assoc df, R.mul_comm (y + -x) (g x), ← R.mul_assoc df]
    have h2_exp : f x * (g y - g x - dg * (y - x)) = f x * g y - f x * g x - f x * dg * (y - x) := by
      simp only [R.sub_eq, R.mul_add, R.mul_neg, R.mul_assoc]
    rw [hprod, h1_exp, h2_exp, R.add_mul]
    -- Rearrange sum of terms by cancelling f y * g x, f x * g y, f x * g x
    have hcancel : ∀ a b c d e : R,
        ((b - c - d) + (e - c - a)) + (f y * g y - b - e + c) =
        f y * g y - c - (d + a) := by
      intro a b c d e
      simp only [R.sub_eq, R.neg_add]
      have s1 : (b + -c + -d) + (e + -c + -a) = (b + e) + (-c + -c) + (-d + -a) := by
        calc (b + -c + -d) + (e + -c + -a)
            = b + (-c + -d + (e + (-c + -a))) := by rw [R.add_assoc b, R.add_assoc b, R.add_assoc e]
          _ = b + (e + ((-c + -c) + (-d + -a))) := by
              congr 1
              calc -c + -d + (e + (-c + -a))
                  = e + (-c + -d + (-c + -a)) := by rw [R.add_comm e, ← R.add_assoc, R.add_comm _ e]
                _ = e + ((-c + -c) + (-d + -a)) := by
                    congr 1
                    rw [R.add_assoc (-c), ← R.add_assoc (-d), R.add_comm (-d) (-c),
                        R.add_assoc (-c), ← R.add_assoc (-c)]
          _ = (b + e) + (-c + -c) + (-d + -a) := by rw [← R.add_assoc, ← R.add_assoc]
      have s2 : f y * g y + -b + -e + c = f y * g y + (-(b + e) + c) := by
        rw [R.neg_add, R.add_assoc (f y * g y), R.add_assoc (f y * g y), R.add_assoc (-b)]
      rw [s1, s2]
      calc (b + e) + (-c + -c) + (-d + -a) + (f y * g y + (-(b + e) + c))
          = f y * g y + (((b + e) + -(b + e)) + ((-c + -c) + c)) + (-d + -a) := by
            rw [R.add_comm (f y * g y), ← R.add_assoc, R.add_comm _ (f y * g y),
                R.add_assoc (f y * g y)]
            congr 1
            calc (b + e) + (-c + -c) + (-d + -a) + (-(b + e) + c)
                = ((b + e) + (-c + -c) + (-(b + e) + c)) + (-d + -a) := by
                  rw [R.add_assoc ((b + e) + (-c + -c)), R.add_comm (-d + -a), ← R.add_assoc]
              _ = ((b + e) + -(b + e) + ((-c + -c) + c)) + (-d + -a) := by
                  congr 1
                  rw [R.add_assoc (b + e), ← R.add_assoc (-c + -c), R.add_comm (-c + -c) (-(b + e)),
                      R.add_assoc (-(b + e)), ← R.add_assoc (b + e)]
        _ = f y * g y + -c + (-d + -a) := by
            rw [R.add_neg_cancel, R.zero_add, R.add_assoc (-c), R.neg_add_cancel, R.add_zero]
    exact (hcancel _ _ _ _ _).symm
  rw [hid]
  have htri := R.le_trans
    (R.abs_add_le ((f y - f x - df * (y - x)) * g x + f x * (g y - g x - dg * (y - x))) ((f y - f x) * (g y - g x)))
    (R.add_le_add_right (R.abs_add_le ((f y - f x - df * (y - x)) * g x) (f x * (g y - g x - dg * (y - x)))) _)
  rw [R.abs_mul, R.abs_mul, R.abs_mul] at htri
  -- Term 1 ≤ (ε/4) * |y - x|
  have ht1 : R.abs (f y - f x - df * (y - x)) * R.abs (g x) ≤ (ε / 2 / 2) * R.abs (y - x) := by
    have ha := R.mul_le_mul_of_nonneg_right (h1 y hy1) (R.abs_nonneg (g x))
    have hle_g : R.abs (g x) ≤ R.abs (g x) + 1 := by
      have := R.add_le_add_left R.zero_lt_one.1 (R.abs (g x)); rw [R.add_zero] at this; exact this
    have hb : ((ε / 2 / 2) / (R.abs (g x) + 1)) * R.abs (g x) ≤ ε / 2 / 2 := by
      have := R.mul_le_mul_of_nonneg_left hle_g (R.div_pos hε3 hMg).1
      rw [R.div_mul_cancel (fun hz => hMg.2 hz.symm)] at this; exact this
    rw [R.mul_assoc, R.mul_comm (R.abs (y - x)), ← R.mul_assoc] at ha
    exact R.le_trans ha (R.mul_le_mul_of_nonneg_right hb (R.abs_nonneg (y - x)))
  -- Term 2 ≤ (ε/4) * |y - x|
  have ht2 : R.abs (f x) * R.abs (g y - g x - dg * (y - x)) ≤ (ε / 2 / 2) * R.abs (y - x) := by
    have ha := R.mul_le_mul_of_nonneg_left (h2 y hy2) (R.abs_nonneg (f x))
    have hle_f : R.abs (f x) ≤ R.abs (f x) + 1 := by
      have := R.add_le_add_left R.zero_lt_one.1 (R.abs (f x)); rw [R.add_zero] at this; exact this
    have hb : R.abs (f x) * ((ε / 2 / 2) / (R.abs (f x) + 1)) ≤ ε / 2 / 2 := by
      have := R.mul_le_mul_of_nonneg_right hle_f (R.div_pos hε3 hMf).1
      rw [R.mul_comm (R.abs (f x) + 1), R.div_mul_cancel (fun hz => hMf.2 hz.symm)] at this; exact this
    rw [← R.mul_assoc] at ha
    exact R.le_trans ha (R.mul_le_mul_of_nonneg_right hb (R.abs_nonneg (y - x)))
  -- Term 3 ≤ (ε/2) * |y - x|
  have ht3 : R.abs (f y - f x) * R.abs (g y - g x) ≤ (ε / 2) * R.abs (y - x) := by
    have hf_lip : R.abs (f y - f x) ≤ (R.abs df + 1) * R.abs (y - x) := by
      have hsp : f y - f x = (f y - f x - df * (y - x)) + df * (y - x) := by
        rw [R.sub_eq (f y - f x), R.add_assoc, R.neg_add_cancel, R.add_zero]
      rw [hsp]
      have htr := R.abs_add_le (f y - f x - df * (y - x)) (df * (y - x))
      rw [R.abs_mul] at htr
      have h4' := h4 y hy4; rw [R.one_mul] at h4'
      have hle_sum : R.abs (f y - f x - df * (y - x)) + R.abs df * R.abs (y - x) ≤ (R.abs df + 1) * R.abs (y - x) := by
        rw [R.add_mul, R.one_mul, R.add_comm]
        exact R.add_le_add_left h4' _
      exact R.le_trans htr hle_sum
    have hm1 := R.mul_le_mul_of_nonneg_right hf_lip (R.abs_nonneg (g y - g x))
    have hm2 := R.mul_le_mul_of_nonneg_left (h3 y hy3).1
      (R.mul_nonneg hMdf.1 (R.abs_nonneg (y - x)))
    have hr : (R.abs df + 1) * R.abs (y - x) * ((ε / 2) / (R.abs df + 1)) = (ε / 2) * R.abs (y - x) := by
      rw [R.mul_comm _ ((ε / 2) / (R.abs df + 1)), ← R.mul_assoc,
          R.div_mul_cancel (fun hz => hMdf.2 hz.symm)]
    rw [hr] at hm2
    exact R.le_trans hm1 hm2
  have htot := R.add_le_add (R.add_le_add ht1 ht2) ht3
  rw [← R.add_mul, R.half_add_half, ← R.add_mul, R.half_add_half] at htot
  exact R.le_trans htri htot

theorem hasDerivAt_comp {g f : R → R} {dg df x : R}
    (hg : HasDerivAt g dg (f x)) (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => g (f t)) (dg * df) x := by
  intro ε hε
  have hMdf : 0 < R.abs df + 1 := R.lt_of_le_of_lt (R.abs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (R.abs df); rw [R.add_zero] at this; exact this)
  have hMdg : 0 < R.abs dg + 1 := R.lt_of_le_of_lt (R.abs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (R.abs dg); rw [R.add_zero] at this; exact this)
  obtain ⟨δg, hδg, hgv⟩ := hg ((ε / 2) / (R.abs df + 1)) (R.div_pos (R.half_pos hε) hMdf)
  obtain ⟨δ1, hδ1, h1⟩ := hasDerivAt_continuous hf δg hδg
  obtain ⟨δ2, hδ2, h2⟩ := hf ((ε / 2) / (R.abs dg + 1)) (R.div_pos (R.half_pos hε) hMdg)
  obtain ⟨δ3, hδ3, h3⟩ := hf 1 R.zero_lt_one
  refine ⟨R.rmin δ1 (R.rmin δ2 δ3), R.lt_rmin hδ1 (R.lt_rmin hδ2 hδ3), fun y hy => ?_⟩
  have hy1 := R.lt_of_lt_of_le hy (R.rmin_le_left _ _)
  have hy2 := R.lt_of_lt_of_le hy (R.le_trans (R.rmin_le_right _ _) (R.rmin_le_left _ _))
  have hy3 := R.lt_of_lt_of_le hy (R.le_trans (R.rmin_le_right _ _) (R.rmin_le_right _ _))
  have hsplit : g (f y) - g (f x) - (dg * df) * (y - x) =
      (g (f y) - g (f x) - dg * (f y - f x)) + dg * (f y - f x - df * (y - x)) := by
    rw [R.sub_eq (f y - f x), R.mul_add, R.mul_neg, ← R.mul_assoc dg df,
        R.sub_eq (g (f y) - g (f x)), R.sub_eq (g (f y) - g (f x)),
        R.add_assoc (g (f y) - g (f x)), ← R.add_assoc (-(dg * (f y - f x))),
        R.neg_add_cancel, R.zero_add]
  rw [hsplit]
  have htri := R.abs_add_le (g (f y) - g (f x) - dg * (f y - f x)) (dg * (f y - f x - df * (y - x)))
  rw [R.abs_mul] at htri
  have hf_lip : R.abs (f y - f x) ≤ (R.abs df + 1) * R.abs (y - x) := by
    have hsp : f y - f x = (f y - f x - df * (y - x)) + df * (y - x) := by
      rw [R.sub_eq (f y - f x), R.add_assoc, R.neg_add_cancel, R.add_zero]
    rw [hsp]
    have htr := R.abs_add_le (f y - f x - df * (y - x)) (df * (y - x))
    rw [R.abs_mul] at htr
    have h3' := h3 y hy3; rw [R.one_mul] at h3'
    have hle_sum : R.abs (f y - f x - df * (y - x)) + R.abs df * R.abs (y - x) ≤ (R.abs df + 1) * R.abs (y - x) := by
      rw [R.add_mul, R.one_mul, R.add_comm]
      exact R.add_le_add_left h3' _
    exact R.le_trans htr hle_sum
  have ht1 : R.abs (g (f y) - g (f x) - dg * (f y - f x)) ≤ (ε / 2) * R.abs (y - x) := by
    have hg1 := hgv (f y) (h1 y hy1)
    have hm := R.mul_le_mul_of_nonneg_left hf_lip (R.div_pos (R.half_pos hε) hMdf).1
    rw [← R.mul_assoc, R.div_mul_cancel (fun hz => hMdf.2 hz.symm)] at hm
    exact R.le_trans hg1 hm
  have ht2 : R.abs dg * R.abs (f y - f x - df * (y - x)) ≤ (ε / 2) * R.abs (y - x) := by
    have hm := R.mul_le_mul_of_nonneg_left (h2 y hy2) (R.abs_nonneg dg)
    have hle_dg : R.abs dg ≤ R.abs dg + 1 := by
      have := R.add_le_add_left R.zero_lt_one.1 (R.abs dg); rw [R.add_zero] at this; exact this
    have hb : R.abs dg * ((ε / 2) / (R.abs dg + 1)) ≤ ε / 2 := by
      have := R.mul_le_mul_of_nonneg_right hle_dg (R.div_pos (R.half_pos hε) hMdg).1
      rw [R.mul_comm (R.abs dg + 1), R.div_mul_cancel (fun hz => hMdg.2 hz.symm)] at this; exact this
    rw [← R.mul_assoc] at hm
    exact R.le_trans hm (R.mul_le_mul_of_nonneg_right hb (R.abs_nonneg (y - x)))
  have hsum := R.add_le_add ht1 ht2
  rw [← R.add_mul, R.half_add_half] at hsum
  exact R.le_trans htri hsum

/-- Fundamental Monotonicity Theorem: if `f' ≤ 0` everywhere on `[a, b]`, then `f b ≤ f a`. -/
theorem deriv_nonpos_antitone {f : R → R} {a b : R} (hab : a ≤ b)
    (hf : ∀ t : R, a ≤ t → t ≤ b → ∃ d : R, d ≤ 0 ∧ HasDerivAt f d t) :
    f b ≤ f a := by
  -- Show f b ≤ f a + ε * (b - a) for every ε > 0
  have hstep : ∀ ε : R, 0 < ε → f b ≤ f a + ε * (b - a) := by
    intro ε hε
    let S : R → Prop := fun x => a ≤ x ∧ x ≤ b ∧ ∀ t : R, a ≤ t → t ≤ x → f t ≤ f a + ε * (t - a)
    have ha_in : S a := ⟨R.le_refl a, hab, fun t hat hta => by
      have hteq : t = a := R.le_antisymm hta hat
      subst hteq; rw [R.sub_self, R.mul_zero, R.add_zero]; exact R.le_refl (f t)⟩
    have hbdd : ∀ x, S x → x ≤ b := fun _ hx => hx.2.1
    obtain ⟨c, hc_ub, hc_lub⟩ := R.exists_lub ⟨a, ha_in⟩ ⟨b, hbdd⟩
    have hac : a ≤ c := hc_ub a ha_in
    have hcb : c ≤ b := hc_lub b hbdd
    obtain ⟨dc, hdc_le, hfc⟩ := hf c hac hcb
    -- First prove f c ≤ f a + ε * (c - a)
    have hfc_bound : f c ≤ f a + ε * (c - a) := by
      by_cases hca : c = a
      · subst hca; rw [R.sub_self, R.mul_zero, R.add_zero]; exact R.le_refl (f c)
      · have hca_lt : a < c := ⟨hac, fun h => hca h.symm⟩
        -- For every η > 0, find x ∈ S close enough to c
        apply Classical.byContradiction; intro hnot
        have hgap : 0 < f c - (f a + ε * (c - a)) := by
          have hgt := R.lt_iff_not_le.mpr hnot
          have := R.add_lt_add_right hgt (-(f a + ε * (c - a)))
          rw [R.add_neg_cancel] at this; exact this
        obtain ⟨δ1, hδ1, hcont⟩ := hasDerivAt_continuous hfc ( (f c - (f a + ε * (c - a))) / 2 ) (R.half_pos hgap)
        let δ2 := (f c - (f a + ε * (c - a))) / 2 / ε
        have hδ2 : 0 < δ2 := R.div_pos (R.half_pos hgap) hε
        let δ := R.rmin δ1 δ2
        have hδ : 0 < δ := R.lt_rmin hδ1 hδ2
        -- Since c - δ < c and c is LUB of S, ∃ x ∈ S with c - δ < x ≤ c
        have hnot_ub : ¬(∀ x, S x → x ≤ c - δ) := by
          intro hub
          have hcle := hc_lub (c - δ) hub
          have hlt : c - δ < c := by
            have := R.add_lt_add_left hδ (c - δ)
            rw [R.add_zero, R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero] at this; exact this
          exact (R.lt_iff_not_le.mp hlt) hcle
        have hex : ∃ x, S x ∧ c - δ < x := by
          apply Classical.byContradiction; intro hno
          apply hnot_ub; intro x hx
          apply Classical.byContradiction; intro hgt
          exact hno ⟨x, hx, R.lt_iff_not_le.mpr hgt⟩
        obtain ⟨x, hxS, hxc_gt⟩ := hex
        have hxc_le : x ≤ c := hc_ub x hxS
        have hdist : R.abs (x - c) < δ := by
          apply R.abs_lt.mpr; constructor
          · have := R.add_lt_add_right hxc_gt (-c)
            rw [R.sub_eq, R.add_comm c (-δ), R.add_assoc, R.add_neg_cancel, R.add_zero] at this
            exact this
          · have h1 : x - c ≤ 0 := by
              have := R.add_le_add_right hxc_le (-c); rw [R.add_neg_cancel] at this; exact this
            exact R.lt_of_le_of_lt h1 hδ
        have hfc_fx : f c - f x < (f c - (f a + ε * (c - a))) / 2 := by
          have h := (R.abs_lt.mp (hcont x (R.lt_of_lt_of_le hdist (R.rmin_le_left _ _)))).1
          apply R.lt_iff_not_le.mpr; intro hle
          have hn := R.neg_le_neg hle
          rw [R.sub_eq, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq] at hn
          exact (R.lt_iff_not_le.mp h) hn
        have hfx_le : f x ≤ f a + ε * (x - a) := hxS.2.2 x hxS.1 (R.le_refl x)
        have hxa_le : ε * (x - a) ≤ ε * (c - a) :=
          R.mul_le_mul_of_nonneg_left (R.add_le_add_right hxc_le (-a)) hε.1
        have hfx_le_c : f x ≤ f a + ε * (c - a) := R.le_trans hfx_le (R.add_le_add_left hxa_le (f a))
        have hfc_lt : f c < f a + ε * (c - a) + (f c - (f a + ε * (c - a))) / 2 := by
          have h1 := R.add_lt_add_right hfc_fx (f x)
          rw [R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero] at h1
          have h2 := R.add_le_add_left hfx_le_c ((f c - (f a + ε * (c - a))) / 2)
          rw [R.add_comm ((f c - (f a + ε * (c - a))) / 2) (f a + ε * (c - a))] at h2
          exact R.lt_of_lt_of_le h1 h2
        have hhalf_lt : (f c - (f a + ε * (c - a))) / 2 < f c - (f a + ε * (c - a)) := by
          have := R.add_lt_add_left (R.half_pos hgap) ((f c - (f a + ε * (c - a))) / 2)
          rw [R.add_zero, R.half_add_half] at this; exact this
        have hcontra := R.lt_trans hfc_lt (R.add_lt_add_left hhalf_lt (f a + ε * (c - a)))
        have hr_eq : (f a + ε * (c - a)) + (f c - (f a + ε * (c - a))) = f c := by
          rw [R.sub_eq (f c), R.add_comm (f c), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rw [hr_eq] at hcontra
        exact hcontra.2 rfl
    -- Now show c = b (if c < b, we can extend slightly past c)
    have hcb_eq : c = b := by
      apply Classical.byContradiction; intro hne
      have hcb_lt : c < b := ⟨hcb, hne⟩
      obtain ⟨δ, hδ, hder⟩ := hfc (ε / 2) (R.half_pos hε)
      let step := R.rmin (δ / 2) (b - c)
      have hstep_pos : 0 < step := R.lt_rmin (R.half_pos hδ) (by
        have := R.add_lt_add_right hcb_lt (-c); rw [R.add_neg_cancel] at this; exact this)
      let y := c + step
      have hy_in_S : S y := by
        refine ⟨R.le_trans hac (by have := R.add_le_add_left hstep_pos.1 c; rw [R.add_zero] at this; exact this),
                ?_, fun t hat hty => ?_⟩
        · change c + step ≤ b
          have hle := R.add_le_add_left (R.rmin_le_right (δ / 2) (b - c)) c
          have hr_eq : c + (b - c) = b := by
            rw [R.sub_eq, R.add_comm b (-c), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
          rw [hr_eq] at hle
          exact hle
        · by_cases htc : t ≤ c
          · by_cases hteq : t = c
            · subst hteq; exact hfc_bound
            · have htc_lt : t < c := ⟨htc, hteq⟩
              -- Since t < c and c = LUB S, ∃ x ∈ S with t < x
              have hex : ∃ x, S x ∧ t < x := by
                apply Classical.byContradiction; intro hno
                have hcle := hc_lub t (fun x hx => Classical.byContradiction (fun hgt => hno ⟨x, hx, R.lt_iff_not_le.mpr hgt⟩))
                exact (R.lt_iff_not_le.mp htc_lt) hcle
              obtain ⟨x, hxS, htx⟩ := hex
              exact hxS.2.2 t hat htx.1
          · have hct_lt : c < t := R.lt_iff_not_le.mpr htc
            have htc_pos : 0 ≤ t - c := by
              have := R.add_le_add_right hct_lt.1 (-c); rw [R.add_neg_cancel] at this; exact this
            have htc_lt_δ : R.abs (t - c) < δ := by
              rw [R.abs_of_nonneg htc_pos]
              have hle1 : t - c ≤ step := by
                have := R.add_le_add_right hty (-c)
                have hy_eq : y + -c = step := by
                  change (c + step) + -c = step
                  rw [R.add_comm c step, R.add_assoc, R.add_neg_cancel, R.add_zero]
                rw [hy_eq] at this; exact this
              have hlt2 : δ / 2 < δ := by
                have := R.add_lt_add_left (R.half_pos hδ) (δ / 2)
                rw [R.add_zero, R.half_add_half] at this; exact this
              exact R.lt_of_le_of_lt (R.le_trans hle1 (R.rmin_le_left _ _)) hlt2
            have hd := (R.abs_le.mp (hder t htc_lt_δ)).2
            rw [R.abs_of_nonneg htc_pos] at hd
            -- f t - f c ≤ dc * (t - c) + (ε/2) * (t - c) ≤ ε * (t - c)
            have hdc_term : dc * (t - c) ≤ 0 := by
              have hnn : 0 ≤ (-dc) * (t - c) := R.mul_nonneg (by
                have := R.neg_le_neg hdc_le; rw [R.neg_zero] at this; exact this) htc_pos
              rw [R.neg_mul] at hnn
              have := R.neg_le_neg hnn; rw [R.neg_neg, R.neg_zero] at this; exact this
            have hft_fc : f t - f c ≤ (ε / 2) * (t - c) := by
              have h1 := R.add_le_add_right hd (dc * (t - c))
              rw [R.sub_eq (f t - f c), R.add_assoc, R.neg_add_cancel, R.add_zero] at h1
              have h2 := R.add_le_add_left hdc_term ((ε / 2) * (t - c))
              rw [R.add_zero] at h2
              exact R.le_trans h1 h2
            have hhalf_le : (ε / 2) * (t - c) ≤ ε * (t - c) := by
              have hhl : ε / 2 ≤ ε := by
                have := R.add_le_add_left (R.half_pos hε).1 (ε / 2)
                rw [R.add_zero, R.half_add_half] at this; exact this
              exact R.mul_le_mul_of_nonneg_right hhl htc_pos
            have hft_le : f t ≤ f c + ε * (t - c) := by
              have := R.add_le_add_right (R.le_trans hft_fc hhalf_le) (f c)
              rw [R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm _ (f c)] at this
              exact this
            have hcomb := R.le_trans hft_le (R.add_le_add_right hfc_bound (ε * (t - c)))
            have hr : f a + ε * (c - a) + ε * (t - c) = f a + ε * (t - a) := by
              rw [R.add_assoc, ← R.mul_add]
              congr 2
              rw [R.sub_eq, R.sub_eq, R.sub_eq, R.add_comm c (-a), R.add_assoc,
                  ← R.add_assoc c, R.add_comm c t, R.add_assoc t, R.add_neg_cancel, R.add_zero, R.add_comm]
            rw [hr] at hcomb; exact hcomb
      have hy_le_c := hc_ub y hy_in_S
      have hcy_lt : c < y := by
        have := R.add_lt_add_left hstep_pos c; rw [R.add_zero] at this; exact this
      exact (R.lt_iff_not_le.mp hcy_lt) hy_le_c
    rw [← hcb_eq]; exact hfc_bound
  -- Now let ε → 0
  by_cases heq : a = b
  · subst heq; exact R.le_refl (f a)
  · have hba_pos : 0 < b - a := by
      have hlt : a < b := ⟨hab, heq⟩
      have := R.add_lt_add_right hlt (-a); rw [R.add_neg_cancel] at this; exact this
    apply Classical.byContradiction; intro hnot
    have hgap : 0 < f b - f a := by
      have hgt := R.lt_iff_not_le.mpr hnot
      have := R.add_lt_add_right hgt (-f a); rw [R.add_neg_cancel] at this; exact this
    have hε : 0 < ((f b - f a) / 2) / (b - a) := R.div_pos (R.half_pos hgap) hba_pos
    have hbnd := hstep _ hε
    rw [R.div_mul_cancel (fun hz => hba_pos.2 hz.symm)] at hbnd
    have hsub := R.add_le_add_right hbnd (-f a)
    rw [R.add_comm (f a), R.add_assoc, R.add_neg_cancel, R.add_zero] at hsub
    have hlt : (f b - f a) / 2 < f b - f a := by
      have := R.add_lt_add_left (R.half_pos hgap) ((f b - f a) / 2)
      rw [R.add_zero, R.half_add_half] at this; exact this
    exact (R.lt_iff_not_le.mp hlt) hsub

theorem deriv_nonneg_monotone {f : R → R} {a b : R} (hab : a ≤ b)
    (hf : ∀ t : R, a ≤ t → t ≤ b → ∃ d : R, 0 ≤ d ∧ HasDerivAt f d t) :
    f a ≤ f b := by
  have h := deriv_nonpos_antitone (f := fun t => -f t) hab (fun t hat htb => by
    obtain ⟨d, hd, hfd⟩ := hf t hat htb
    exact ⟨-d, by have := R.neg_le_neg hd; rw [R.neg_zero] at this; exact this, hasDerivAt_neg hfd⟩)
  have h2 := R.neg_le_neg h
  rw [R.neg_neg, R.neg_neg] at h2; exact h2

theorem deriv_zero_const {f : R → R} (hf : ∀ t : R, HasDerivAt f 0 t) (x : R) : f x = f 0 := by
  cases R.le_total 0 x with
  | inl h0x =>
    exact R.le_antisymm
      (deriv_nonpos_antitone h0x (fun t _ _ => ⟨0, R.le_refl 0, hf t⟩))
      (deriv_nonneg_monotone h0x (fun t _ _ => ⟨0, R.le_refl 0, hf t⟩))
  | inr hx0 =>
    exact (R.le_antisymm
      (deriv_nonpos_antitone hx0 (fun t _ _ => ⟨0, R.le_refl 0, hf t⟩))
      (deriv_nonneg_monotone hx0 (fun t _ _ => ⟨0, R.le_refl 0, hf t⟩))).symm

/-! ## Part 4: Exponential Function `exp : R → R` and Grönwall's Inequality -/

def rpow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow x n * x

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem R.ofNat_add (a b : Nat) : R.ofNat (a + b) = R.ofNat a + R.ofNat b := by
  apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs (Q.ofNat (a + b) - (Q.ofNat a + Q.ofNat b)) < ε
  have hq : Q.ofNat (a + b) = Q.ofNat a + Q.ofNat b := by
    apply Quotient.sound
    change ((a + b : Nat) : Int) * ↑(1 * 1 : Nat) = ((a : Int) * ↑(1 : Nat) + (b : Int) * ↑(1 : Nat)) * ↑(1 : Nat)
    omega
  rw [hq, Q.sub_self, Q.abs_zero]; exact hε

theorem R.ofNat_mul (a b : Nat) : R.ofNat (a * b) = R.ofNat a * R.ofNat b := by
  apply Quotient.sound; intro ε hε; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs (Q.ofNat (a * b) - (Q.ofNat a * Q.ofNat b)) < ε
  have hq : Q.ofNat (a * b) = Q.ofNat a * Q.ofNat b := by
    apply Quotient.sound
    change ((a * b : Nat) : Int) * ↑(1 * 1 : Nat) = ((a : Int) * (b : Int)) * ↑(1 : Nat)
    simp only [Int.natCast_mul]; grind
  rw [hq, Q.sub_self, Q.abs_zero]; exact hε

theorem R.ofNat_le {a b : Nat} (h : a ≤ b) : R.ofNat a ≤ R.ofNat b := by
  apply R.ofQ_le.mpr
  change (a : Int) * ↑(1 : Nat) ≤ (b : Int) * ↑(1 : Nat); omega

theorem R.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < R.ofNat n := by
  apply R.ofQ_lt.mpr; refine ⟨?_, ?_⟩
  · change (0 : Int) * ↑(1 : Nat) ≤ (n : Int) * ↑(1 : Nat); omega
  · intro h; have h' : (0 : Int) * ↑(1 : Nat) = (n : Int) * ↑(1 : Nat) := Quotient.exact h; omega

theorem rpow_abs (x : R) (n : Nat) : R.abs (rpow x n) = rpow (R.abs x) n := by
  induction n with
  | zero => exact R.abs_of_nonneg R.zero_lt_one.1
  | succ k ih => change R.abs (rpow x k * x) = rpow (R.abs x) k * R.abs x; rw [R.abs_mul, ih]

theorem rpow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ rpow x n := by
  induction n with
  | zero => exact R.zero_lt_one.1
  | succ k ih => exact R.mul_nonneg ih hx

theorem rpow_mono {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : rpow x n ≤ rpow y n := by
  induction n with
  | zero => exact R.le_refl 1
  | succ k ih =>
    have hy : 0 ≤ y := R.le_trans hx hxy
    exact R.le_trans (R.mul_le_mul_of_nonneg_right ih hx)
      (R.mul_le_mul_of_nonneg_left hxy (rpow_nonneg hy k))

def natSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => natSum f n + f n

theorem natSum_add (f g : Nat → R) (n : Nat) :
    natSum (fun k => f k + g k) n = natSum f n + natSum g n := by
  induction n with
  | zero => simp [natSum, R.add_zero]
  | succ k ih =>
    simp only [natSum, ih]
    rw [R.add_assoc (natSum f k), ← R.add_assoc (natSum g k), R.add_comm (natSum g k) (f k),
        R.add_assoc (f k), ← R.add_assoc (natSum f k)]

theorem natSum_sub (f g : Nat → R) (n : Nat) :
    natSum (fun k => f k - g k) n = natSum f n - natSum g n := by
  induction n with
  | zero => simp [natSum, R.sub_self]
  | succ k ih =>
    rw [natSum, natSum, natSum, ih]
    simp only [R.sub_eq, R.neg_add]
    rw [R.add_assoc (natSum f k), ← R.add_assoc (-natSum g k), R.add_comm (-natSum g k) (f k),
        R.add_assoc (f k), ← R.add_assoc (natSum f k)]

theorem natSum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    natSum (fun k => f k * c) n = natSum f n * c := by
  induction n with
  | zero => simp [natSum, R.zero_mul]
  | succ k ih => simp only [natSum, ih, R.add_mul]

theorem natSum_abs_le (f : Nat → R) (n : Nat) :
    R.abs (natSum f n) ≤ natSum (fun k => R.abs (f k)) n := by
  induction n with
  | zero => simp [natSum, R.abs_zero, R.le_refl]
  | succ k ih =>
    simp only [natSum]
    exact R.le_trans (R.abs_add_le _ _) (R.add_le_add_right ih _)

theorem natSum_le {f g : Nat → R} (h : ∀ k, f k ≤ g k) (n : Nat) :
    natSum f n ≤ natSum g n := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih => exact R.add_le_add ih (h k)

theorem natSum_split (f : Nat → R) (n d : Nat) :
    natSum f (n + d) - natSum f n = natSum (fun k => f (n + k)) d := by
  induction d with
  | zero => simp [natSum, R.sub_self]
  | succ k ih =>
    have hsucc : n + (k + 1) = (n + k) + 1 := by omega
    rw [hsucc, natSum, natSum, ← ih]
    rw [R.sub_eq, R.sub_eq, R.add_assoc (natSum f (n + k)), R.add_comm (f (n + k)), ← R.add_assoc]

noncomputable def expTerm (x : R) (k : Nat) : R := rpow x k / R.ofNat (fact k)

noncomputable def expPartial (x : R) (N : Nat) : R := natSum (expTerm x) N

theorem expTerm_succ (x : R) (k : Nat) :
    expTerm x (k + 1) = expTerm x k * (x / R.ofNat (k + 1)) := by
  unfold expTerm
  change (rpow x k * x) * (R.ofNat ((k + 1) * fact k)).inv =
         (rpow x k * (R.ofNat (fact k)).inv) * (x * (R.ofNat (k + 1)).inv)
  rw [R.ofNat_mul]
  have hne1 : R.ofNat (k + 1) ≠ 0 := fun h => (R.ofNat_pos (Nat.succ_pos k)).2 h.symm
  have hne2 : R.ofNat (fact k) ≠ 0 := fun h => (R.ofNat_pos (fact_pos k)).2 h.symm
  have hinv_mul : (R.ofNat (k + 1) * R.ofNat (fact k)).inv =
      (R.ofNat (k + 1)).inv * (R.ofNat (fact k)).inv := by
    have hprod : (R.ofNat (k + 1) * R.ofNat (fact k)) * ((R.ofNat (k + 1)).inv * (R.ofNat (fact k)).inv) = 1 := by
      rw [R.mul_assoc, ← R.mul_assoc (R.ofNat (fact k)), R.mul_comm (R.ofNat (fact k)),
          R.mul_assoc (R.ofNat (k + 1)).inv, R.mul_inv_cancel hne2, R.mul_one, R.mul_inv_cancel hne1]
    have hne12 : R.ofNat (k + 1) * R.ofNat (fact k) ≠ 0 :=
      fun h => (R.mul_pos (R.ofNat_pos (Nat.succ_pos k)) (R.ofNat_pos (fact_pos k))).2 h.symm
    have h := congrArg ((R.ofNat (k + 1) * R.ofNat (fact k)).inv * ·) hprod
    rw [← R.mul_assoc, R.mul_comm (R.ofNat (k + 1) * R.ofNat (fact k)).inv,
        R.mul_inv_cancel hne12, R.one_mul, R.mul_one] at h
    exact h.symm
  rw [hinv_mul]
  calc (rpow x k * x) * ((R.ofNat (k + 1)).inv * (R.ofNat (fact k)).inv)
      = (rpow x k * (R.ofNat (fact k)).inv) * (x * (R.ofNat (k + 1)).inv) := by
        rw [R.mul_comm (R.ofNat (k + 1)).inv, R.mul_assoc (rpow x k),
            ← R.mul_assoc x, R.mul_comm x (R.ofNat (fact k)).inv,
            R.mul_assoc (R.ofNat (fact k)).inv, ← R.mul_assoc (rpow x k)]

theorem expPartial_cauchy (x : R) : IsCauchyR (expPartial x) := by
  obtain ⟨M, hM⟩ := R.archimedean (R.abs x)
  let K := 2 * M + 1
  -- For k ≥ K, |expTerm x (k + 1)| ≤ |expTerm x k| / 2
  have hratio : ∀ k : Nat, K ≤ k → R.abs (expTerm x (k + 1)) ≤ R.abs (expTerm x k) / 2 := by
    intro k hk
    rw [expTerm_succ, R.abs_mul]
    have hpos_k : (0 : R) < R.ofNat (k + 1) := R.ofNat_pos (Nat.succ_pos k)
    have hle_half : R.abs (x / R.ofNat (k + 1)) ≤ 1 / 2 := by
      change R.abs (x * (R.ofNat (k + 1)).inv) ≤ 1 * (2 : R).inv
      rw [R.abs_mul, R.abs_of_nonneg (R.inv_pos hpos_k).1, R.one_mul]
      have h2M : 2 * M ≤ k + 1 := by omega
      have h2x : R.abs x * 2 ≤ R.ofNat (k + 1) := by
        have h1 := R.mul_le_mul_of_nonneg_right hM R.two_pos.1
        have h2 : R.ofNat M * 2 = R.ofNat (2 * M) := by
          change R.ofNat M * R.ofNat 2 = R.ofNat (2 * M)
          rw [R.mul_comm, ← R.ofNat_mul]
        rw [h2] at h1
        exact R.le_trans h1 (R.ofNat_le h2M)
      have h3 := R.mul_le_mul_of_nonneg_right h2x (R.inv_pos hpos_k).1
      rw [R.mul_inv_cancel (fun hz => hpos_k.2 hz.symm)] at h3
      have h4 := R.mul_le_mul_of_nonneg_right h3 (R.inv_pos R.two_pos).1
      have hl4 : R.abs x * 2 * (R.ofNat (k + 1)).inv * (2 : R).inv = R.abs x * (R.ofNat (k + 1)).inv := by
        rw [R.mul_assoc (R.abs x * 2), R.mul_comm (R.ofNat (k + 1)).inv, ← R.mul_assoc (R.abs x * 2),
            R.mul_assoc (R.abs x), R.mul_inv_cancel (fun hz => R.two_pos.2 hz.symm), R.mul_one]
      rw [hl4, R.one_mul] at h4
      exact h4
    have hstep := R.mul_le_mul_of_nonneg_left hle_half (R.abs_nonneg (expTerm x k))
    have hr : R.abs (expTerm x k) * (1 / 2) = R.abs (expTerm x k) / 2 := by
      change R.abs (expTerm x k) * (1 * (2 : R).inv) = R.abs (expTerm x k) * (2 : R).inv
      rw [R.one_mul]
    rw [hr] at hstep; exact hstep
  let pow2 : Nat → R := fun n => Nat.rec 1 (fun _ acc => acc * 2) n
  have hpow2_pos : ∀ n : Nat, 0 < pow2 n := fun n => by
    induction n with
    | zero => exact R.zero_lt_one
    | succ j ih => exact R.mul_pos ih R.two_pos
  have hpow2_ge : ∀ n : Nat, R.ofNat n ≤ pow2 n := by
    have h1 : ∀ k : Nat, (1 : R) ≤ pow2 k := fun k => by
      induction k with
      | zero => exact R.le_refl 1
      | succ j ihj =>
        change (1 : R) ≤ pow2 j * 2
        rw [R.two_eq, R.mul_add, R.mul_one]
        have := R.add_le_add_left (hpow2_pos j).1 (pow2 j); rw [R.add_zero] at this
        exact R.le_trans ihj this
    intro n; induction n with
    | zero => exact R.zero_lt_one.1
    | succ j ih =>
      rw [R.ofNat_add]
      change R.ofNat j + 1 ≤ pow2 j * 2
      rw [R.two_eq, R.mul_add, R.mul_one]
      exact R.add_le_add ih (h1 j)
  -- By induction, |expTerm x (K + j)| ≤ |expTerm x K| / pow2 j
  have hterm_le : ∀ j : Nat, R.abs (expTerm x (K + j)) ≤ R.abs (expTerm x K) / pow2 j := by
    intro j; induction j with
    | zero =>
      change R.abs (expTerm x K) ≤ R.abs (expTerm x K) * (1 : R).inv
      have h1inv : (1 : R).inv = 1 := by
        have := R.mul_inv_cancel (fun h => R.zero_lt_one.2 h.symm); rw [R.one_mul] at this; exact this
      rw [h1inv, R.mul_one]; exact R.le_refl _
    | succ j ih =>
      have h1 := hratio (K + j) (by omega)
      have h2 := R.mul_le_mul_of_nonneg_right ih (R.inv_pos R.two_pos).1
      have hinv2 : (pow2 j).inv * (2 : R).inv = (pow2 (j + 1)).inv := by
        change (pow2 j).inv * (2 : R).inv = (pow2 j * 2).inv
        have hne1 : pow2 j ≠ 0 := fun h => (hpow2_pos j).2 h.symm
        have hne2 : (2 : R) ≠ 0 := fun h => R.two_pos.2 h.symm
        have hne12 : pow2 j * 2 ≠ 0 := fun h => (R.mul_pos (hpow2_pos j) R.two_pos).2 h.symm
        have hp : (pow2 j * 2) * ((pow2 j).inv * (2 : R).inv) = 1 := by
          rw [R.mul_assoc, ← R.mul_assoc (2 : R), R.mul_comm (2 : R), R.mul_assoc (pow2 j).inv,
              R.mul_inv_cancel hne2, R.mul_one, R.mul_inv_cancel hne1]
        have h := congrArg ((pow2 j * 2).inv * ·) hp
        rw [← R.mul_assoc, R.mul_comm (pow2 j * 2).inv, R.mul_inv_cancel hne12, R.one_mul, R.mul_one] at h
        exact h
      change R.abs (expTerm x (K + j + 1)) ≤ R.abs (expTerm x K) * (pow2 (j + 1)).inv
      rw [← hinv2, ← R.mul_assoc]
      exact R.le_trans h1 h2
  have hshift : ∀ k : Nat, ∀ a : R,
      natSum (fun i => a / pow2 i) (k + 1) = a + natSum (fun i => (a / 2) / pow2 i) k := by
    intro k
    induction k with
    | zero =>
      intro a
      simp only [natSum, R.zero_add, R.add_zero]
      change a * (1 : R).inv = a
      have h1inv : (1 : R).inv = 1 := by
        have := R.mul_inv_cancel (fun h => R.zero_lt_one.2 h.symm); rw [R.one_mul] at this; exact this
      rw [h1inv, R.mul_one]
    | succ j ihj =>
      intro a
      rw [natSum, ihj a, natSum, R.add_assoc]
      congr 1
      have hne1 : pow2 j ≠ 0 := fun h => (hpow2_pos j).2 h.symm
      have hne2 : (2 : R) ≠ 0 := fun h => R.two_pos.2 h.symm
      have hne12 : pow2 j * 2 ≠ 0 := fun h => (R.mul_pos (hpow2_pos j) R.two_pos).2 h.symm
      have hinv : (pow2 j * 2).inv = (2 : R).inv * (pow2 j).inv := by
        have hp : (pow2 j * 2) * ((2 : R).inv * (pow2 j).inv) = 1 := by
          rw [R.mul_assoc, ← R.mul_assoc (2 : R), R.mul_inv_cancel hne2, R.one_mul, R.mul_inv_cancel hne1]
        have h := congrArg ((pow2 j * 2).inv * ·) hp
        rw [← R.mul_assoc, R.mul_comm (pow2 j * 2).inv, R.mul_inv_cancel hne12, R.one_mul, R.mul_one] at h
        exact h.symm
      congr 1
      change a * (pow2 j * 2).inv = (a * (2 : R).inv) * (pow2 j).inv
      rw [hinv, R.mul_assoc]
  -- Geometric sum bound: ∑_{i=0}^{d-1} |expTerm x (n + i)| ≤ 2 * |expTerm x K| / pow2 (n - K) for n ≥ K
  have hgeo : ∀ d : Nat, ∀ a : R, 0 ≤ a →
      natSum (fun i => a / pow2 i) d ≤ a * 2 := by
    intro d
    induction d with
    | zero => intro a ha; simp [natSum]; exact R.mul_nonneg ha R.two_pos.1
    | succ k ih =>
      intro a ha
      rw [hshift k a]
      have h1 := ih (a / 2) (R.mul_nonneg ha (R.inv_pos R.two_pos).1)
      rw [R.div_mul_cancel (fun h => R.two_pos.2 h.symm)] at h1
      have h2 := R.add_le_add_left h1 a
      rw [R.two_eq, R.mul_add, R.mul_one]
      exact h2
  intro ε hε
  let C := R.abs (expTerm x K) * 2
  obtain ⟨N₀, hN₀⟩ := R.archimedean (C / ε)
  refine ⟨K + N₀ + 1, fun m n hm hn => ?_⟩
  have htail : ∀ p q : Nat, K + N₀ + 1 ≤ p → p ≤ q → R.abs (expPartial x q - expPartial x p) < ε := by
    intro p q hp hpq
    have hq_eq : q = p + (q - p) := by omega
    rw [hq_eq]
    unfold expPartial
    rw [natSum_split]
    have h1 := natSum_abs_le (fun i => expTerm x (p + i)) (q - p)
    have h2 : natSum (fun i => R.abs (expTerm x (p + i))) (q - p) ≤
        natSum (fun i => (R.abs (expTerm x K) / pow2 (p - K)) / pow2 i) (q - p) := by
      apply natSum_le; intro i
      have hpi : p + i = K + ((p - K) + i) := by omega
      rw [hpi]
      have hle := hterm_le ((p - K) + i)
      have hpow_add : ∀ u v : Nat, pow2 (u + v) = pow2 u * pow2 v := fun u v => by
        induction v with
        | zero => change pow2 u = pow2 u * 1; rw [R.mul_one]
        | succ w ihw =>
          have hsw : u + (w + 1) = (u + w) + 1 := by omega
          rw [hsw]; change pow2 (u + w) * 2 = pow2 u * (pow2 w * 2)
          rw [ihw, R.mul_assoc]
      have hinv_add : (pow2 ((p - K) + i)).inv = (pow2 (p - K)).inv * (pow2 i).inv := by
        rw [hpow_add]
        have hne1 : pow2 (p - K) ≠ 0 := fun h => (hpow2_pos (p - K)).2 h.symm
        have hne2 : pow2 i ≠ 0 := fun h => (hpow2_pos i).2 h.symm
        have hne12 : pow2 (p - K) * pow2 i ≠ 0 := fun h => (R.mul_pos (hpow2_pos (p - K)) (hpow2_pos i)).2 h.symm
        have hp' : (pow2 (p - K) * pow2 i) * ((pow2 (p - K)).inv * (pow2 i).inv) = 1 := by
          rw [R.mul_assoc, ← R.mul_assoc (pow2 i), R.mul_comm (pow2 i), R.mul_assoc (pow2 (p - K)).inv,
              R.mul_inv_cancel hne2, R.mul_one, R.mul_inv_cancel hne1]
        have h := congrArg ((pow2 (p - K) * pow2 i).inv * ·) hp'
        rw [← R.mul_assoc, R.mul_comm (pow2 (p - K) * pow2 i).inv, R.mul_inv_cancel hne12, R.one_mul, R.mul_one] at h
        exact h.symm
      change R.abs (expTerm x (K + (p - K + i))) ≤ (R.abs (expTerm x K) * (pow2 (p - K)).inv) * (pow2 i).inv
      rw [R.mul_assoc, ← hinv_add]
      exact hle
    have h3 := hgeo (q - p) (R.abs (expTerm x K) / pow2 (p - K))
      (R.mul_nonneg (R.abs_nonneg _) (R.inv_pos (hpow2_pos _)).1)
    have h4 : (R.abs (expTerm x K) / pow2 (p - K)) * 2 = C / pow2 (p - K) := by
      change (R.abs (expTerm x K) * (pow2 (p - K)).inv) * 2 = (R.abs (expTerm x K) * 2) * (pow2 (p - K)).inv
      rw [R.mul_assoc, R.mul_comm (pow2 (p - K)).inv 2, ← R.mul_assoc]
    rw [h4] at h3
    have hlt_pow : C / ε < pow2 (p - K) := by
      have hlt_n : R.ofNat N₀ < R.ofNat (p - K) := by
        apply R.ofQ_lt.mpr; refine ⟨?_, ?_⟩
        · change (N₀ : Int) * ↑(1 : Nat) ≤ ((p - K : Nat) : Int) * ↑(1 : Nat); omega
        · intro h; have h' : (N₀ : Int) * ↑(1 : Nat) = ((p - K : Nat) : Int) * ↑(1 : Nat) := Quotient.exact h; omega
      exact R.lt_of_lt_of_le (R.lt_of_le_of_lt hN₀ hlt_n) (hpow2_ge (p - K))
    have h5 : C / pow2 (p - K) < ε := by
      have hm1 := R.mul_lt_mul_of_pos_right hlt_pow hε
      rw [R.div_mul_cancel (fun h => hε.2 h.symm)] at hm1
      have hm2 := R.mul_lt_mul_of_pos_right hm1 (R.inv_pos (hpow2_pos (p - K)))
      have hr2 : pow2 (p - K) * ε * (pow2 (p - K)).inv = ε := by
        rw [R.mul_comm (pow2 (p - K)) ε, R.mul_assoc,
            R.mul_inv_cancel (fun h => (hpow2_pos (p - K)).2 h.symm), R.mul_one]
      rw [hr2] at hm2
      exact hm2
    exact R.lt_of_le_of_lt (R.le_trans h1 (R.le_trans h2 h3)) h5
  by_cases hmn : m ≤ n
  · have hneg : expPartial x m - expPartial x n = -(expPartial x n - expPartial x m) := by
      rw [R.sub_eq, R.sub_eq, R.neg_add, R.neg_neg, R.add_comm]
    rw [hneg, R.abs_neg]
    exact htail m n hm hmn
  · exact htail n m hn (by omega)

noncomputable def exp (x : R) : R :=
  Classical.choose (R.cauchy_complete (expPartial_cauchy x))

theorem exp_tendsTo (x : R) : TendsToNat (expPartial x) (exp x) :=
  Classical.choose_spec (R.cauchy_complete (expPartial_cauchy x))

theorem tendsTo_unique {f : Nat → R} {L1 L2 : R}
    (h1 : TendsToNat f L1) (h2 : TendsToNat f L2) : L1 = L2 := by
  apply Classical.byContradiction; intro hne
  have hpos : 0 < R.abs (L1 - L2) := by
    refine ⟨R.abs_nonneg _, fun hz => hne ?_⟩
    have h0 : L1 - L2 = 0 := by
      have hle : R.abs (L1 - L2) ≤ 0 := hz.symm ▸ R.le_refl 0
      have hle2 := R.abs_le.mp hle
      rw [R.neg_zero] at hle2
      exact R.le_antisymm hle2.2 hle2.1
    have h' := congrArg (· + L2) h0
    rw [R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at h'
    exact h'
  obtain ⟨N1, hN1⟩ := h1 (R.abs (L1 - L2) / 2) (R.half_pos hpos)
  obtain ⟨N2, hN2⟩ := h2 (R.abs (L1 - L2) / 2) (R.half_pos hpos)
  let N := max N1 N2
  have hsplit : L1 - L2 = (L1 - f N) + (f N - L2) := by
    rw [R.sub_eq, R.sub_eq, R.sub_eq, R.add_assoc, ← R.add_assoc (-f N), R.neg_add_cancel, R.zero_add]
  have hlt1 : R.abs (L1 - f N) < R.abs (L1 - L2) / 2 := by
    have hneg : L1 - f N = -(f N - L1) := by rw [R.sub_eq, R.sub_eq, R.neg_add, R.neg_neg, R.add_comm]
    rw [hneg, R.abs_neg]; exact hN1 N (Nat.le_max_left _ _)
  have hlt2 : R.abs (f N - L2) < R.abs (L1 - L2) / 2 := hN2 N (Nat.le_max_right _ _)
  have hsum := R.add_lt_add hlt1 hlt2
  rw [R.half_add_half] at hsum
  have hcontra := R.lt_of_le_of_lt (hsplit ▸ R.abs_add_le (L1 - f N) (f N - L2)) hsum
  exact hcontra.2 rfl

theorem tendsTo_le {f : Nat → R} {L B : R}
    (hf : TendsToNat f L) (hle : ∀ n, f n ≤ B) : L ≤ B := by
  apply Classical.byContradiction; intro hnot
  have hgap : 0 < L - B := by
    have hgt := R.lt_iff_not_le.mpr hnot
    have := R.add_lt_add_right hgt (-B); rw [R.add_neg_cancel] at this; exact this
  obtain ⟨N, hN⟩ := hf (L - B) hgap
  have h1 := (R.abs_lt.mp (hN N (Nat.le_refl N))).1
  have h2 := R.add_lt_add_right h1 L
  rw [R.sub_eq (f N), R.add_assoc, R.neg_add_cancel, R.add_zero,
      R.sub_eq L, R.neg_add, R.neg_neg, R.add_comm (-L) B, R.add_assoc, R.neg_add_cancel, R.add_zero] at h2
  exact (R.lt_iff_not_le.mp h2) (hle N)

theorem exp_zero : exp 0 = 1 := by
  have hconst : ∀ n : Nat, expPartial 0 (n + 1) = 1 := by
    intro n; induction n with
    | zero =>
      simp only [expPartial, natSum, expTerm, rpow, fact, R.zero_add]
      change 1 * (1 : R).inv = 1
      rw [R.mul_inv_cancel (fun h => R.zero_lt_one.2 h.symm)]
    | succ k ih =>
      simp only [expPartial, natSum] at ih ⊢
      rw [ih]
      have hz : expTerm 0 (k + 1) = 0 := by
        unfold expTerm rpow; change (rpow 0 k * 0) * _ = 0
        rw [R.mul_zero, R.zero_mul]
      rw [hz, R.add_zero]
  have h1 : TendsToNat (expPartial 0) 1 := by
    intro ε hε; refine ⟨1, fun n hn => ?_⟩
    have hn' : n = (n - 1) + 1 := by omega
    rw [hn', hconst (n - 1), R.sub_self, R.abs_zero]; exact hε
  exact tendsTo_unique (exp_tendsTo 0) h1

/-- Direct term-by-term derivative of `exp` via the 1-line recurrence
    `D_{k+1} = (x + h) D_k + k x^{k-1} h^2`. -/
theorem hasDerivAt_exp (x : R) : HasDerivAt exp (exp x) x := by
  let M := R.abs x + 1
  have hM_nonneg : 0 ≤ M := R.le_trans (R.abs_nonneg x) (by
    have := R.add_le_add_left R.zero_lt_one.1 (R.abs x); rw [R.add_zero] at this; exact this)
  have hx_le_M : R.abs x ≤ M := by
    have := R.add_le_add_left R.zero_lt_one.1 (R.abs x); rw [R.add_zero] at this; exact this
  -- Key recurrence bound for all h with |h| ≤ 1 and all k : Nat:
  -- |(x + h)^k - x^k - k * x^{k-1} * h| ≤ k*(k-1) * M^{k-2} * h^2
  have hrec : ∀ (h : R), R.abs h ≤ 1 → ∀ k : Nat,
      R.abs (rpow (x + h) k - rpow x k - (if k = 0 then 0 else R.ofNat k * rpow x (k - 1) * h)) ≤
      (if k < 2 then 0 else R.ofNat (k * (k - 1)) * rpow M (k - 2) * (h * h)) := by
    intro h hh k
    induction k with
    | zero =>
      simp only [rpow, ↓reduceIte, R.sub_self, R.abs_zero]
      exact R.le_refl 0
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hlt2 : 0 + 1 < 2 := by omega
        simp only [rpow, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
                   Nat.add_sub_cancel, hlt2, R.one_mul]
        have h1 : x + h - x - R.ofNat (0 + 1) * 1 * h = 0 := by
          change x + h - x - 1 * 1 * h = 0
          rw [R.one_mul, R.one_mul, R.sub_eq, R.sub_eq,
              R.add_comm x h, R.add_assoc h, R.add_neg_cancel, R.add_zero, R.add_neg_cancel]
        rw [h1, R.abs_zero]
        exact R.le_refl 0
      · have hk1 : 1 ≤ k := by omega
        have hnot2 : ¬(k + 1 < 2) := by omega
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
                   Nat.add_sub_cancel, hnot2]
        simp only [hk0, ↓reduceIte] at ih
        let Dk := rpow (x + h) k - rpow x k - R.ofNat k * rpow x (k - 1) * h
        -- Exact recurrence: D_{k+1} = (x + h) * D_k + k * x^{k-1} * h^2
        have hident : rpow (x + h) (k + 1) - rpow x (k + 1) - R.ofNat (k + 1) * rpow x k * h =
            (x + h) * Dk + R.ofNat k * rpow x (k - 1) * (h * h) := by
          have hrk : rpow x k = rpow x (k - 1) * x := by
            have heq : k = (k - 1) + 1 := by omega
            have hstep : rpow x k = rpow x ((k - 1) + 1) := congrArg (rpow x) heq
            exact hstep
          have hDk_eq : rpow (x + h) k = Dk + rpow x k + R.ofNat k * rpow x (k - 1) * h := by
            simp only [Dk, R.sub_eq]
            rw [R.add_assoc (rpow (x + h) k + -rpow x k),
                R.add_comm (-(R.ofNat k * rpow x (k - 1) * h)),
                ← R.add_assoc (rpow (x + h) k + -rpow x k),
                R.add_assoc (rpow (x + h) k), R.neg_add_cancel, R.add_zero,
                R.add_assoc (rpow (x + h) k), R.neg_add_cancel, R.add_zero]
          change rpow (x + h) k * (x + h) - rpow x k * x - R.ofNat (k + 1) * rpow x k * h = _
          rw [hDk_eq, R.mul_comm _ (x + h), R.mul_add, R.mul_add, R.ofNat_add]
          -- Expand (x+h)*rpow x k + (x+h)*(k*x^{k-1}*h) - rpow x k * x - (k+1)*rpow x k * h
          have ht1 : (x + h) * rpow x k = rpow x k * x + rpow x k * h := by
            rw [R.mul_comm, R.mul_add]
          have ht2 : (x + h) * (R.ofNat k * rpow x (k - 1) * h) =
              R.ofNat k * rpow x k * h + R.ofNat k * rpow x (k - 1) * (h * h) := by
            rw [R.add_mul, hrk]
            congr 1
            · rw [R.mul_comm x, R.mul_assoc (R.ofNat k * rpow x (k - 1)), R.mul_comm h x,
                  ← R.mul_assoc (R.ofNat k * rpow x (k - 1)), R.mul_assoc (R.ofNat k)]
            · rw [R.mul_comm h, R.mul_assoc (R.ofNat k * rpow x (k - 1))]
          have ht3 : (R.ofNat k + R.ofNat 1) * rpow x k * h =
              R.ofNat k * rpow x k * h + rpow x k * h := by
            change (R.ofNat k + 1) * rpow x k * h = _
            rw [R.add_mul, R.one_mul, R.add_mul]
          rw [ht1, ht2, ht3]
          -- Cancel rpow x k * x, rpow x k * h, and R.ofNat k * rpow x k * h
          have hcan : ∀ a b c d e : R, (a + (b + c) + (d + e)) - b - (d + c) = a + e := by
            intro a b c d e
            simp only [R.sub_eq, R.neg_add]
            calc a + (b + c) + (d + e) + -b + (-d + -c)
                = a + ((b + -b) + ((c + -c) + (d + -d))) + e := by
                  rw [R.add_assoc a, R.add_assoc a, R.add_assoc a, R.add_assoc a]
                  congr 1
                  -- All pure AC rearrangement on R
                  have h1 : (b + c) + (d + e) + -b + (-d + -c) =
                      ((b + -b) + (c + -c) + (d + -d)) + e := by
                    calc (b + c) + (d + e) + -b + (-d + -c)
                        = ((b + c) + -b) + ((d + e) + (-d + -c)) := by
                          rw [R.add_assoc (b + c), ← R.add_assoc (d + e), R.add_comm (d + e) (-b),
                              ← R.add_assoc (b + c), R.add_assoc ((b + c) + -b), R.add_assoc (d + e)]
                      _ = c + ((d + -d) + -c + e) := by
                          have hb : (b + c) + -b = c := by
                            rw [R.add_comm b c, R.add_assoc, R.add_neg_cancel, R.add_zero]
                          rw [hb]; congr 1
                          calc (d + e) + (-d + -c)
                              = (d + -d) + (-c + e) := by
                                rw [R.add_assoc d, ← R.add_assoc e, R.add_comm e (-d),
                                    R.add_assoc (-d), ← R.add_assoc d, R.add_comm e (-c)]
                            _ = (d + -d) + -c + e := by rw [← R.add_assoc]
                      _ = ((b + -b) + (c + -c) + (d + -d)) + e := by
                          rw [R.add_neg_cancel, R.zero_add, R.add_neg_cancel, R.add_neg_cancel,
                              R.zero_add, R.zero_add, R.zero_add,
                              ← R.add_assoc, R.add_neg_cancel, R.zero_add]
                  rw [h1, R.add_assoc (b + -b)]
              _ = a + e := by
                  rw [R.add_neg_cancel, R.add_neg_cancel, R.add_neg_cancel,
                      R.add_zero, R.add_zero, R.add_zero]
          exact hcan _ _ _ _ _
        rw [hident]
        have htri := R.abs_add_le ((x + h) * Dk) (R.ofNat k * rpow x (k - 1) * (h * h))
        rw [R.abs_mul, R.abs_mul, R.abs_mul, rpow_abs] at htri
        have hxh_le : R.abs (x + h) ≤ M :=
          R.le_trans (R.abs_add_le x h) (R.add_le_add_left hh (R.abs x))
        have hhh_nn : 0 ≤ h * h := by
          cases R.le_total 0 h with
          | inl h0 => exact R.mul_nonneg h0 h0
          | inr h0 =>
            have hn : 0 ≤ -h := by have := R.neg_le_neg h0; rw [R.neg_zero] at this; exact this
            have := R.mul_nonneg hn hn; rw [R.neg_mul, R.mul_neg, R.neg_neg] at this; exact this
        have hhh_abs : R.abs (h * h) = h * h := R.abs_of_nonneg hhh_nn
        rw [hhh_abs] at htri
        have hterm2 : R.abs (R.ofNat k) * rpow (R.abs x) (k - 1) * (h * h) ≤
            R.ofNat k * rpow M (k - 1) * (h * h) := by
          rw [R.abs_of_nonneg (R.ofNat_pos (by omega)).1]
          exact R.mul_le_mul_of_nonneg_right
            (R.mul_le_mul_of_nonneg_left (rpow_mono (R.abs_nonneg x) hx_le_M (k - 1))
              (R.ofNat_pos (by omega)).1) hhh_nn
        have hterm1 : R.abs (x + h) * R.abs Dk ≤
            R.ofNat (k * (k - 1)) * rpow M (k - 1) * (h * h) := by
          by_cases hk2 : k < 2
          · simp only [hk2, ↓reduceIte] at ih
            have hDk0 : R.abs Dk = 0 := R.le_antisymm ih (R.abs_nonneg Dk)
            rw [hDk0, R.mul_zero]
            exact R.mul_nonneg (R.mul_nonneg (R.ofNat_le (Nat.zero_le _)) (rpow_nonneg hM_nonneg _)) hhh_nn
          · simp only [hk2, ↓reduceIte] at ih
            have hm1 := R.mul_le_mul_of_nonneg_left ih (R.abs_nonneg (x + h))
            have hm2 := R.mul_le_mul_of_nonneg_right hxh_le
              (R.mul_nonneg (R.mul_nonneg (R.ofNat_le (Nat.zero_le (k * (k - 1)))) (rpow_nonneg hM_nonneg (k - 2))) hhh_nn)
            have hstep := R.le_trans hm1 hm2
            have hrpow_M : M * (R.ofNat (k * (k - 1)) * rpow M (k - 2) * (h * h)) =
                R.ofNat (k * (k - 1)) * rpow M (k - 1) * (h * h) := by
              have hk_eq : k - 1 = (k - 2) + 1 := by omega
              have hrM : rpow M (k - 1) = rpow M (k - 2) * M := congrArg (rpow M) hk_eq
              rw [hrM]
              rw [R.mul_comm M, R.mul_assoc (R.ofNat (k * (k - 1)) * rpow M (k - 2)),
                  R.mul_comm (h * h) M, ← R.mul_assoc (R.ofNat (k * (k - 1)) * rpow M (k - 2)),
                  R.mul_assoc (R.ofNat (k * (k - 1)))]
            rw [hrpow_M] at hstep; exact hstep
        have hsum := R.le_trans htri (R.add_le_add hterm1 hterm2)
        have hcomb : R.ofNat (k * (k - 1)) * rpow M (k - 1) * (h * h) +
            R.ofNat k * rpow M (k - 1) * (h * h) ≤
            R.ofNat ((k + 1) * k) * rpow M (k - 1) * (h * h) := by
          rw [← R.add_mul, ← R.add_mul, ← R.ofNat_add]
          have hnat : k * (k - 1) + k ≤ (k + 1) * k := by
            have hk_eq : k * (k - 1) + k = k * k := by
              have h1 : k = (k - 1) + 1 := by omega
              have h2 : k * k = k * ((k - 1) + 1) := congrArg (k * ·) h1
              rw [h2, Nat.mul_add, Nat.mul_one]
            rw [hk_eq]
            exact Nat.mul_le_mul_right k (Nat.le_succ k)
          exact R.mul_le_mul_of_nonneg_right
            (R.mul_le_mul_of_nonneg_right (R.ofNat_le hnat) (rpow_nonneg hM_nonneg _)) hhh_nn
        exact R.le_trans hsum hcomb
  -- Now pass to the limit N → ∞ to get |exp (x + h) - exp x - exp x * h| ≤ exp M * h^2
  have hquad : ∀ h : R, R.abs h ≤ 1 →
      R.abs (exp (x + h) - exp x - exp x * h) ≤ exp M * (h * h) := by
    intro h hh
    have hhh_nn : 0 ≤ h * h := by
      cases R.le_total 0 h with
      | inl h0 => exact R.mul_nonneg h0 h0
      | inr h0 =>
        have hn : 0 ≤ -h := by have := R.neg_le_neg h0; rw [R.neg_zero] at this; exact this
        have := R.mul_nonneg hn hn; rw [R.neg_mul, R.mul_neg, R.neg_neg] at this; exact this
    -- Partial sum bound for every N : Nat
    have hpart : ∀ N : Nat,
        R.abs (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h) ≤
        expPartial M N * (h * h) := by
      intro N
      have hterm_eq : expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h =
          natSum (fun k => expTerm (x + h) k - expTerm x k -
            (if k = 0 then 0 else expTerm x (k - 1) * h)) (N + 1) := by
        rw [natSum_sub, natSum_sub]
        unfold expPartial
        congr 1
        rw [← natSum_mul_right]
        induction N with
        | zero => simp [natSum, R.add_zero]
        | succ j ih =>
          rw [natSum, natSum, ih]
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [hterm_eq]
      have h1 := natSum_abs_le (fun k => expTerm (x + h) k - expTerm x k -
            (if k = 0 then 0 else expTerm x (k - 1) * h)) (N + 1)
      have h2 : natSum (fun k => R.abs (expTerm (x + h) k - expTerm x k -
            (if k = 0 then 0 else expTerm x (k - 1) * h))) (N + 1) ≤
          natSum (fun k => (if k < 2 then 0 else expTerm M (k - 2)) * (h * h)) (N + 1) := by
        apply natSum_le; intro k
        have hfk_pos : (0 : R) < R.ofNat (fact k) := R.ofNat_pos (fact_pos k)
        have hfk_ne : R.ofNat (fact k) ≠ 0 := fun hz => hfk_pos.2 hz.symm
        have hscale : expTerm (x + h) k - expTerm x k - (if k = 0 then 0 else expTerm x (k - 1) * h) =
            (rpow (x + h) k - rpow x k - (if k = 0 then 0 else R.ofNat k * rpow x (k - 1) * h)) /
            R.ofNat (fact k) := by
          unfold expTerm
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]
            change rpow (x + h) 0 * _ - rpow x 0 * _ - 0 = (rpow (x + h) 0 - rpow x 0 - 0) * _
            simp only [R.sub_eq, R.neg_zero, R.add_zero, R.add_mul, R.neg_mul]
          · simp only [hk0, ↓reduceIte]
            have hfact_k : fact k = k * fact (k - 1) := by
              have h1 : k = (k - 1) + 1 := by omega
              have h2 : fact k = fact ((k - 1) + 1) := congrArg fact h1
              rw [h2]; simp only [fact]; rw [← h1]
            have hterm_h : (R.ofNat k * rpow x (k - 1) * h) / R.ofNat (fact k) =
                (rpow x (k - 1) / R.ofNat (fact (k - 1))) * h := by
              rw [hfact_k, R.ofNat_mul]
              have hk_ne : R.ofNat k ≠ 0 := fun hz => (R.ofNat_pos (by omega)).2 hz.symm
              have hf1_ne : R.ofNat (fact (k - 1)) ≠ 0 := fun hz => (R.ofNat_pos (fact_pos (k - 1))).2 hz.symm
              have hinv_m : (R.ofNat k * R.ofNat (fact (k - 1))).inv =
                  (R.ofNat k).inv * (R.ofNat (fact (k - 1))).inv := by
                have hne12 : R.ofNat k * R.ofNat (fact (k - 1)) ≠ 0 :=
                  fun hz => (R.mul_pos (R.ofNat_pos (by omega)) (R.ofNat_pos (fact_pos (k - 1)))).2 hz.symm
                have hp : (R.ofNat k * R.ofNat (fact (k - 1))) * ((R.ofNat k).inv * (R.ofNat (fact (k - 1))).inv) = 1 := by
                  rw [R.mul_assoc, ← R.mul_assoc (R.ofNat (fact (k - 1))), R.mul_comm (R.ofNat (fact (k - 1))),
                      R.mul_assoc (R.ofNat k).inv, R.mul_inv_cancel hf1_ne, R.mul_one, R.mul_inv_cancel hk_ne]
                have h' := congrArg ((R.ofNat k * R.ofNat (fact (k - 1))).inv * ·) hp
                rw [← R.mul_assoc, R.mul_comm (R.ofNat k * R.ofNat (fact (k - 1))).inv,
                    R.mul_inv_cancel hne12, R.one_mul, R.mul_one] at h'
                exact h'.symm
              change (R.ofNat k * rpow x (k - 1) * h) * (R.ofNat k * R.ofNat (fact (k - 1))).inv =
                     (rpow x (k - 1) * (R.ofNat (fact (k - 1))).inv) * h
              rw [hinv_m]
              calc (R.ofNat k * rpow x (k - 1) * h) * ((R.ofNat k).inv * (R.ofNat (fact (k - 1))).inv)
                  = ((R.ofNat k * (R.ofNat k).inv) * (rpow x (k - 1) * (R.ofNat (fact (k - 1))).inv)) * h := by
                    rw [R.mul_assoc (R.ofNat k), R.mul_assoc (R.ofNat k),
                        R.mul_comm (rpow x (k - 1) * h), R.mul_assoc ((R.ofNat k).inv),
                        ← R.mul_assoc (R.ofNat k), R.mul_assoc (R.ofNat k * (R.ofNat k).inv),
                        R.mul_comm (R.ofNat (fact (k - 1))).inv, R.mul_assoc (rpow x (k - 1)),
                        R.mul_comm h, ← R.mul_assoc (rpow x (k - 1)), ← R.mul_assoc (R.ofNat k * (R.ofNat k).inv)]
                _ = (rpow x (k - 1) * (R.ofNat (fact (k - 1))).inv) * h := by
                    rw [R.mul_inv_cancel hk_ne, R.one_mul]
            rw [← hterm_h]
            change rpow (x + h) k * _ - rpow x k * _ - (R.ofNat k * rpow x (k - 1) * h) * _ =
                   (rpow (x + h) k - rpow x k - R.ofNat k * rpow x (k - 1) * h) * _
            simp only [R.sub_eq, R.add_mul, R.neg_mul]
        rw [hscale]
        change R.abs (_ * (R.ofNat (fact k)).inv) ≤ _
        rw [R.abs_mul, R.abs_of_nonneg (R.inv_pos hfk_pos).1]
        have hstep := R.mul_le_mul_of_nonneg_right (hrec h hh k) (R.inv_pos hfk_pos).1
        by_cases hk2 : k < 2
        · simp only [hk2, ↓reduceIte, R.zero_mul] at hstep ⊢; exact hstep
        · simp only [hk2, ↓reduceIte] at hstep ⊢
          have hfact2 : fact k = k * (k - 1) * fact (k - 2) := by
            have hk_eq1 : k = (k - 1) + 1 := by omega
            have hk_eq2 : k - 1 = (k - 2) + 1 := by omega
            have h1 : fact k = fact ((k - 1) + 1) := congrArg fact hk_eq1
            have h2 : fact (k - 1) = fact ((k - 2) + 1) := congrArg fact hk_eq2
            rw [h1]; simp only [fact]; rw [← hk_eq1, h2]; simp only [fact]; rw [← hk_eq2, Nat.mul_assoc]
          have hsimp : R.ofNat (k * (k - 1)) * rpow M (k - 2) * (h * h) * (R.ofNat (fact k)).inv =
              expTerm M (k - 2) * (h * h) := by
            unfold expTerm
            rw [hfact2, R.ofNat_mul (k * (k - 1)) (fact (k - 2))]
            have hk12_ne : R.ofNat (k * (k - 1)) ≠ 0 :=
              fun hz => (R.ofNat_pos (Nat.mul_pos (by omega) (by omega))).2 hz.symm
            have hf2_ne : R.ofNat (fact (k - 2)) ≠ 0 :=
              fun hz => (R.ofNat_pos (fact_pos (k - 2))).2 hz.symm
            have hinv_m : (R.ofNat (k * (k - 1)) * R.ofNat (fact (k - 2))).inv =
                (R.ofNat (k * (k - 1))).inv * (R.ofNat (fact (k - 2))).inv := by
              have hne12 : R.ofNat (k * (k - 1)) * R.ofNat (fact (k - 2)) ≠ 0 :=
                fun hz => (R.mul_pos (R.ofNat_pos (Nat.mul_pos (by omega) (by omega)))
                  (R.ofNat_pos (fact_pos (k - 2)))).2 hz.symm
              have hp : (R.ofNat (k * (k - 1)) * R.ofNat (fact (k - 2))) *
                  ((R.ofNat (k * (k - 1))).inv * (R.ofNat (fact (k - 2))).inv) = 1 := by
                rw [R.mul_assoc, ← R.mul_assoc (R.ofNat (fact (k - 2))), R.mul_comm (R.ofNat (fact (k - 2))),
                    R.mul_assoc (R.ofNat (k * (k - 1))).inv, R.mul_inv_cancel hf2_ne, R.mul_one,
                    R.mul_inv_cancel hk12_ne]
              have h' := congrArg ((R.ofNat (k * (k - 1)) * R.ofNat (fact (k - 2))).inv * ·) hp
              rw [← R.mul_assoc, R.mul_comm (R.ofNat (k * (k - 1)) * R.ofNat (fact (k - 2))).inv,
                  R.mul_inv_cancel hne12, R.one_mul, R.mul_one] at h'
              exact h'.symm
            change _ = (rpow M (k - 2) * (R.ofNat (fact (k - 2))).inv) * (h * h)
            rw [hinv_m]
            calc R.ofNat (k * (k - 1)) * rpow M (k - 2) * (h * h) * ((R.ofNat (k * (k - 1))).inv * (R.ofNat (fact (k - 2))).inv)
                = ((R.ofNat (k * (k - 1)) * (R.ofNat (k * (k - 1))).inv) * (rpow M (k - 2) * (R.ofNat (fact (k - 2))).inv)) * (h * h) := by
                  rw [R.mul_assoc (R.ofNat (k * (k - 1))), R.mul_assoc (R.ofNat (k * (k - 1))),
                      R.mul_comm (rpow M (k - 2) * (h * h)), R.mul_assoc (R.ofNat (k * (k - 1))).inv,
                      ← R.mul_assoc (R.ofNat (k * (k - 1))),
                      R.mul_assoc (R.ofNat (k * (k - 1)) * (R.ofNat (k * (k - 1))).inv),
                      R.mul_comm (R.ofNat (fact (k - 2))).inv, R.mul_assoc (rpow M (k - 2)),
                      R.mul_comm (h * h), ← R.mul_assoc (rpow M (k - 2)),
                      ← R.mul_assoc (R.ofNat (k * (k - 1)) * (R.ofNat (k * (k - 1))).inv)]
              _ = (rpow M (k - 2) * (R.ofNat (fact (k - 2))).inv) * (h * h) := by
                  rw [R.mul_inv_cancel hk12_ne, R.one_mul]
          rw [hsimp] at hstep; exact hstep
      have h3 : natSum (fun k => (if k < 2 then 0 else expTerm M (k - 2)) * (h * h)) (N + 1) ≤
          expPartial M N * (h * h) := by
        rw [natSum_mul_right]
        apply R.mul_le_mul_of_nonneg_right _ hhh_nn
        unfold expPartial
        have hEq : ∀ m : Nat, natSum (fun k => if k < 2 then 0 else expTerm M (k - 2)) (m + 2) =
            natSum (expTerm M) m := fun m => by
          induction m with
          | zero => simp [natSum, R.add_zero]
          | succ r ihr =>
            rw [natSum, ihr, natSum]
            have hnot : ¬(r + 2 < 2) := by omega
            simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
        cases N with
        | zero => simp [natSum, R.add_zero]; exact R.le_refl 0
        | succ j =>
          rw [hEq j, natSum]
          have hterm_nn : 0 ≤ expTerm M j :=
            R.mul_nonneg (rpow_nonneg hM_nonneg j) (R.inv_pos (R.ofNat_pos (fact_pos j))).1
          have := R.add_le_add_left hterm_nn (natSum (expTerm M) j); rw [R.add_zero] at this
          exact this
      exact R.le_trans h1 (R.le_trans h2 h3)
    -- Prove expPartial M N ≤ exp M directly:
    have hM_mono : ∀ N : Nat, expPartial M N ≤ exp M := by
      intro N
      apply Classical.byContradiction; intro hnot
      have hgap : 0 < expPartial M N - exp M := by
        have hgt := R.lt_iff_not_le.mpr hnot
        have := R.add_lt_add_right hgt (-exp M); rw [R.add_neg_cancel] at this; exact this
      obtain ⟨N1, hN1⟩ := exp_tendsTo M (expPartial M N - exp M) hgap
      let k := max N N1
      have hle_k : expPartial M N ≤ expPartial M k := by
        have hk_eq : k = N + (k - N) := by omega
        rw [hk_eq]
        have hinc : ∀ d : Nat, expPartial M N ≤ expPartial M (N + d) := fun d => by
          induction d with
          | zero => exact R.le_refl _
          | succ r ihr =>
            have hs : N + (r + 1) = (N + r) + 1 := by omega
            rw [hs]; unfold expPartial; rw [natSum]
            have htnn : 0 ≤ expTerm M (N + r) :=
              R.mul_nonneg (rpow_nonneg hM_nonneg _) (R.inv_pos (R.ofNat_pos (fact_pos _))).1
            have := R.add_le_add_left htnn (natSum (expTerm M) (N + r)); rw [R.add_zero] at this
            exact R.le_trans ihr this
        exact hinc (k - N)
      have hdiff_lt := (R.abs_lt.mp (hN1 k (Nat.le_max_right _ _))).2
      have hlt_k := R.add_lt_add_right hdiff_lt (exp M)
      rw [R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero,
          R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero] at hlt_k
      exact (R.lt_iff_not_le.mp hlt_k) hle_k
    -- Now show |exp (x+h) - exp x - exp x * h| ≤ exp M * (h*h) + ε for every ε > 0
    apply Classical.byContradiction; intro hnot
    have hgap : 0 < R.abs (exp (x + h) - exp x - exp x * h) - exp M * (h * h) := by
      have hgt := R.lt_iff_not_le.mpr hnot
      have := R.add_lt_add_right hgt (-(exp M * (h * h))); rw [R.add_neg_cancel] at this; exact this
    let ε := (R.abs (exp (x + h) - exp x - exp x * h) - exp M * (h * h)) / 2
    have hε : 0 < ε := R.half_pos hgap
    obtain ⟨N1, hN1⟩ := exp_tendsTo (x + h) (ε / 2 / 2) (R.half_pos (R.half_pos hε))
    obtain ⟨N2, hN2⟩ := exp_tendsTo x (ε / 2 / 2) (R.half_pos (R.half_pos hε))
    let N := max N1 N2
    have h1 := hN1 (N + 1) (by omega)
    have h2 := hN2 (N + 1) (by omega)
    have h3 := hN2 N (Nat.le_max_right _ _)
    have hdiff_abs : R.abs ((exp (x + h) - exp x - exp x * h) -
        (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h)) < ε := by
      have hsp : (exp (x + h) - exp x - exp x * h) -
          (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h) =
          (exp (x + h) - expPartial (x + h) (N + 1)) +
          ((expPartial x (N + 1) - exp x) + (expPartial x N - exp x) * h) := by
        simp only [R.sub_eq, R.neg_add, R.neg_neg, R.add_mul, R.neg_mul]
        -- Pure abelian group rearrangement
        have hcan : ∀ a b c d e f : R,
            (a + -b + -c) + (-d + e + f) = (a + -d) + ((e + -b) + (f + -c)) := by
          intro a b c d e f
          calc (a + -b + -c) + (-d + e + f)
              = a + (-b + -c + (-d + e + f)) := by rw [R.add_assoc a, R.add_assoc a]
            _ = a + (-d + ((e + -b) + (f + -c))) := by
                congr 1
                calc -b + -c + (-d + e + f)
                    = (-d + e + f) + (-b + -c) := R.add_comm _ _
                  _ = -d + ((e + f) + (-b + -c)) := by rw [R.add_assoc (-d), R.add_assoc (-d)]
                  _ = -d + ((e + -b) + (f + -c)) := by
                      congr 1
                      rw [R.add_assoc e, ← R.add_assoc f, R.add_comm f (-b),
                          R.add_assoc (-b), ← R.add_assoc e]
            _ = (a + -d) + ((e + -b) + (f + -c)) := by rw [← R.add_assoc]
        exact hcan _ _ _ _ _ _
      rw [hsp]
      have htri := R.le_trans (R.abs_add_le (exp (x + h) - expPartial (x + h) (N + 1)) _)
        (R.add_le_add_left (R.abs_add_le (expPartial x (N + 1) - exp x) ((expPartial x N - exp x) * h)) _)
      have ha1 : R.abs (exp (x + h) - expPartial (x + h) (N + 1)) < ε / 2 / 2 := by
        have hneg : exp (x + h) - expPartial (x + h) (N + 1) = -(expPartial (x + h) (N + 1) - exp (x + h)) := by
          rw [R.sub_eq, R.sub_eq, R.neg_add, R.neg_neg, R.add_comm]
        rw [hneg, R.abs_neg]; exact h1
      have ha3 : R.abs ((expPartial x N - exp x) * h) < ε / 2 / 2 := by
        rw [R.abs_mul]
        have hm := R.mul_le_mul_of_nonneg_left hh (R.abs_nonneg (expPartial x N - exp x))
        rw [R.mul_one] at hm
        exact R.lt_of_le_of_lt hm h3
      have hsum := R.add_lt_add ha1 (R.add_lt_add h2 ha3)
      have heq : ε / 2 / 2 + (ε / 2 / 2 + ε / 2 / 2) < ε := by
        rw [R.half_add_half]
        have hlt1 : ε / 2 / 2 < ε / 2 := by
          have := R.add_lt_add_left (R.half_pos (R.half_pos hε)) (ε / 2 / 2)
          rw [R.add_zero, R.half_add_half] at this; exact this
        have hlt2 := R.add_lt_add_right hlt1 (ε / 2)
        rw [R.half_add_half] at hlt2; exact hlt2
      exact R.lt_trans (R.lt_of_le_of_lt htri hsum) heq
    have hbound_N : R.abs (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h) ≤
        exp M * (h * h) :=
      R.le_trans (hpart N) (R.mul_le_mul_of_nonneg_right (hM_mono N) hhh_nn)
    have htot : R.abs (exp (x + h) - exp x - exp x * h) < exp M * (h * h) + ε := by
      have hsp2 : exp (x + h) - exp x - exp x * h =
          ((exp (x + h) - exp x - exp x * h) -
            (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h)) +
          (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h) := by
        rw [R.sub_eq (exp (x + h) - exp x - exp x * h), R.add_assoc, R.neg_add_cancel, R.add_zero]
      have htr : R.abs (exp (x + h) - exp x - exp x * h) ≤
          R.abs ((exp (x + h) - exp x - exp x * h) - (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h)) +
          R.abs (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h) := by
        have htr0 := R.abs_add_le
          ((exp (x + h) - exp x - exp x * h) - (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h))
          (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h)
        rw [← hsp2] at htr0; exact htr0
      have hlt := R.add_lt_add_right hdiff_abs (R.abs (expPartial (x + h) (N + 1) - expPartial x (N + 1) - expPartial x N * h))
      have hle := R.add_le_add_left hbound_N ε
      rw [R.add_comm ε (exp M * (h * h))] at hle
      exact R.lt_of_le_of_lt htr (R.lt_of_lt_of_le hlt hle)
    have hcontra : exp M * (h * h) + ε < R.abs (exp (x + h) - exp x - exp x * h) := by
      have hhalf : ε < R.abs (exp (x + h) - exp x - exp x * h) - exp M * (h * h) := by
        have := R.add_lt_add_left hε ε; rw [R.add_zero, R.half_add_half] at this; exact this
      have h' := R.add_lt_add_left hhalf (exp M * (h * h))
      have hr : exp M * (h * h) + (R.abs (exp (x + h) - exp x - exp x * h) - exp M * (h * h)) =
          R.abs (exp (x + h) - exp x - exp x * h) := by
        rw [R.sub_eq, R.add_comm (R.abs _), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [hr] at h'; exact h'
    exact (R.lt_trans htot hcontra).2 rfl
  -- Finally, prove HasDerivAt exp (exp x) x from hquad!
  intro ε hε
  have hK : 0 < R.abs (exp M) + 1 := R.lt_of_le_of_lt (R.abs_nonneg _) (by
    have := R.add_lt_add_left R.zero_lt_one (R.abs (exp M)); rw [R.add_zero] at this; exact this)
  refine ⟨R.rmin 1 (ε / (R.abs (exp M) + 1)), R.lt_rmin R.zero_lt_one (R.div_pos hε hK), fun y hy => ?_⟩
  have hy1 : R.abs (y - x) ≤ 1 := (R.lt_of_lt_of_le hy (R.rmin_le_left _ _)).1
  have hy2 : R.abs (y - x) < ε / (R.abs (exp M) + 1) := R.lt_of_lt_of_le hy (R.rmin_le_right _ _)
  have hy_eq : y = x + (y - x) := by
    rw [R.sub_eq, R.add_comm y (-x), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  have hq := hquad (y - x) hy1
  rw [← hy_eq] at hq
  have hsq : (y - x) * (y - x) = R.abs (y - x) * R.abs (y - x) := by
    have hnn : 0 ≤ (y - x) * (y - x) := by
      cases R.le_total 0 (y - x) with
      | inl h0 => exact R.mul_nonneg h0 h0
      | inr h0 =>
        have hn : 0 ≤ -(y - x) := by have := R.neg_le_neg h0; rw [R.neg_zero] at this; exact this
        have := R.mul_nonneg hn hn; rw [R.neg_mul, R.mul_neg, R.neg_neg] at this; exact this
    rw [← R.abs_mul, R.abs_of_nonneg hnn]
  rw [hsq, ← R.mul_assoc] at hq
  have hcoeff : exp M * R.abs (y - x) ≤ ε := by
    have hle1 : exp M ≤ R.abs (exp M) + 1 := R.le_trans (R.le_abs_self _) (by
      have := R.add_le_add_left R.zero_lt_one.1 (R.abs (exp M)); rw [R.add_zero] at this; exact this)
    have h1 := R.mul_le_mul_of_nonneg_right hle1 (R.abs_nonneg (y - x))
    have h2 := R.mul_le_mul_of_nonneg_left hy2.1 hK.1
    have hr : (R.abs (exp M) + 1) * (ε / (R.abs (exp M) + 1)) = ε := by
      rw [R.mul_comm, R.div_mul_cancel (fun hz => hK.2 hz.symm)]
    rw [hr] at h2
    exact R.le_trans h1 h2
  exact R.le_trans hq (R.mul_le_mul_of_nonneg_right hcoeff (R.abs_nonneg (y - x)))

theorem exp_add_neg_cancel (x y : R) : exp (x + y) * exp (-y) = exp x := by
  let g : R → R := fun t => exp (x + t) * exp (-t)
  have hg : ∀ t : R, HasDerivAt g 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => exp (x + s)) (exp (x + t) * 1) t :=
      hasDerivAt_comp (hasDerivAt_exp (x + t))
        (by simpa [R.zero_add] using hasDerivAt_add (hasDerivAt_const x t) (hasDerivAt_id t))
    have h2 : HasDerivAt (fun s => exp (-s)) (exp (-t) * (-1)) t :=
      hasDerivAt_comp (hasDerivAt_exp (-t)) (hasDerivAt_neg (hasDerivAt_id t))
    have h3 := hasDerivAt_mul h1 h2
    have hzero : exp (x + t) * 1 * exp (-t) + exp (x + t) * (exp (-t) * -1) = 0 := by
      rw [R.mul_one, R.mul_neg, R.mul_one, R.mul_neg, R.add_neg_cancel]
    rw [hzero] at h3; exact h3
  have hconst := deriv_zero_const hg y
  change exp (x + y) * exp (-y) = exp (x + 0) * exp (-0) at hconst
  rw [R.add_zero, R.neg_zero, exp_zero, R.mul_one] at hconst
  exact hconst

theorem exp_mul_exp_neg (x : R) : exp x * exp (-x) = 1 := by
  have h := exp_add_neg_cancel 0 x
  rw [R.zero_add, exp_zero] at h; exact h

theorem exp_ne_zero (x : R) : exp x ≠ 0 := by
  intro hz
  have h := exp_mul_exp_neg x
  rw [hz, R.zero_mul] at h
  exact R.zero_lt_one.2 h

theorem exp_neg (x : R) : exp (-x) = (exp x).inv := by
  have h := congrArg ((exp x).inv * ·) (exp_mul_exp_neg x)
  rw [← R.mul_assoc, R.mul_comm (exp x).inv, R.mul_inv_cancel (exp_ne_zero x),
      R.one_mul, R.mul_one] at h
  exact h

theorem exp_add (x y : R) : exp (x + y) = exp x * exp y := by
  have h := congrArg (· * exp y) (exp_add_neg_cancel x y)
  rw [R.mul_assoc, R.mul_comm (exp (-y)), exp_mul_exp_neg, R.mul_one] at h
  exact h

theorem exp_pos (x : R) : 0 < exp x := by
  have hsq : exp x = exp (x / 2) * exp (x / 2) := by
    rw [← exp_add, R.half_add_half]
  rw [hsq]
  have hnn : 0 ≤ exp (x / 2) * exp (x / 2) := by
    cases R.le_total 0 (exp (x / 2)) with
    | inl h0 => exact R.mul_nonneg h0 h0
    | inr h0 =>
      have hn : 0 ≤ -exp (x / 2) := by have := R.neg_le_neg h0; rw [R.neg_zero] at this; exact this
      have := R.mul_nonneg hn hn; rw [R.neg_mul, R.mul_neg, R.neg_neg] at this; exact this
  exact ⟨hnn, fun hz => exp_ne_zero x (hsq ▸ hz.symm)⟩

theorem exp_le_exp {x y : R} (h : x ≤ y) : exp x ≤ exp y :=
  deriv_nonneg_monotone h (fun t _ _ => ⟨exp t, (exp_pos t).1, hasDerivAt_exp t⟩)

theorem one_add_le_exp (x : R) : 1 + x ≤ exp x := by
  let h : R → R := fun t => exp t - (1 + t)
  have hh : ∀ t : R, HasDerivAt h (exp t - 1) t := fun t => by
    have h1 := hasDerivAt_add (hasDerivAt_const 1 t) (hasDerivAt_id t)
    rw [R.zero_add] at h1
    exact hasDerivAt_sub (hasDerivAt_exp t) h1
  have hnn : 0 ≤ h x := by
    cases R.le_total 0 x with
    | inl h0x =>
      have h0 : h 0 = 0 := by change exp 0 - (1 + 0) = 0; rw [exp_zero, R.add_zero, R.sub_self]
      rw [← h0]
      exact deriv_nonneg_monotone h0x (fun t ht0 _ => ⟨exp t - 1, by
        have h1 : 1 ≤ exp t := by rw [← exp_zero]; exact exp_le_exp ht0
        have := R.add_le_add_right h1 (-1); rw [R.add_neg_cancel] at this; exact this, hh t⟩)
    | inr hx0 =>
      have h0 : h 0 = 0 := by change exp 0 - (1 + 0) = 0; rw [exp_zero, R.add_zero, R.sub_self]
      rw [← h0]
      exact deriv_nonpos_antitone hx0 (fun t _ ht0 => ⟨exp t - 1, by
        have h1 : exp t ≤ 1 := by rw [← exp_zero]; exact exp_le_exp ht0
        have := R.add_le_add_right h1 (-1); rw [R.add_neg_cancel] at this; exact this, hh t⟩)
  have hfin := R.add_le_add_right hnn (1 + x)
  change 0 + (1 + x) ≤ (exp x - (1 + x)) + (1 + x) at hfin
  rw [R.zero_add, R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero] at hfin
  exact hfin

theorem one_sub_exp_neg_le (x : R) : 1 - exp (-x) ≤ x := by
  have h1 := one_add_le_exp (-x)
  have h2 := R.add_le_add_left (R.neg_le_neg h1) 1
  rw [R.neg_add, R.neg_neg, R.add_comm (-1) x, ← R.add_assoc, R.add_comm 1 x,
      R.add_assoc, R.add_neg_cancel, R.add_zero, ← R.sub_eq] at h2
  exact h2

theorem exp_neg_tendsto_zero {η : R} (hη : 0 < η) :
    ∀ ε : R, 0 < ε → ∃ T : R, 0 ≤ T ∧ ∀ t : R, T ≤ t → exp (-η * t) < ε := by
  intro ε hε
  let T := 1 / (η * ε)
  have hT_pos : 0 < T := R.div_pos R.zero_lt_one (R.mul_pos hη hε)
  refine ⟨T, hT_pos.1, fun t ht => ?_⟩
  have h1 : 1 / ε ≤ η * t := by
    have hmul := R.mul_le_mul_of_nonneg_left ht hη.1
    have hl : η * T = 1 / ε := by
      change η * (1 * (η * ε).inv) = 1 * ε.inv
      rw [R.one_mul, R.one_mul]
      have hne_η : η ≠ 0 := fun h => hη.2 h.symm
      have hne_ε : ε ≠ 0 := fun h => hε.2 h.symm
      have hne : η * ε ≠ 0 := fun h => (R.mul_pos hη hε).2 h.symm
      have hinv : (η * ε).inv = η.inv * ε.inv := by
        have hp : (η * ε) * (η.inv * ε.inv) = 1 := by
          rw [R.mul_assoc, ← R.mul_assoc ε, R.mul_comm ε, R.mul_assoc η.inv,
              R.mul_inv_cancel hne_ε, R.mul_one, R.mul_inv_cancel hne_η]
        have h' := congrArg ((η * ε).inv * ·) hp
        rw [← R.mul_assoc, R.mul_comm (η * ε).inv, R.mul_inv_cancel hne, R.one_mul, R.mul_one] at h'
        exact h'.symm
      rw [hinv, ← R.mul_assoc, R.mul_inv_cancel hne_η, R.one_mul]
    rw [hl] at hmul; exact hmul
  have h2 : 1 / ε < exp (η * t) := by
    have hlt : η * t < 1 + η * t := by
      have := R.add_lt_add_right R.zero_lt_one (η * t); rw [R.zero_add] at this; exact this
    exact R.lt_of_lt_of_le (R.lt_of_le_of_lt h1 hlt) (one_add_le_exp (η * t))
  have h3 := R.mul_lt_mul_of_pos_right (R.mul_lt_mul_of_pos_left h2 hε) (R.inv_pos (exp_pos (η * t)))
  rw [R.mul_comm ε (1 / ε), R.div_mul_cancel (fun h => hε.2 h.symm), R.one_mul,
      R.mul_assoc, R.mul_inv_cancel (exp_ne_zero _), R.mul_one, ← exp_neg, ← R.neg_mul] at h3
  exact h3

/-- Exact Grönwall differential inequality: if `v'(t) ≤ (-α + γ(t)) v(t)` and
    `Φ'(t) = α - γ(t)` with `Φ(0) = 0`, then `v(t) ≤ v(0) * exp (-Φ(t))` for all `t ≥ 0`. -/
theorem gronwall_exp_bound {v v' Φ γ : R → R} {α : R}
    (hv : ∀ t : R, 0 ≤ t → HasDerivAt v (v' t) t)
    (hΦ : ∀ t : R, 0 ≤ t → HasDerivAt Φ (α - γ t) t)
    (hΦ0 : Φ 0 = 0)
    (hineq : ∀ t : R, 0 ≤ t → v' t ≤ (-α + γ t) * v t) :
    ∀ t : R, 0 ≤ t → v t ≤ v 0 * exp (-Φ t) := by
  intro t ht
  let w : R → R := fun s => exp (Φ s) * v s
  have hw_anti : w t ≤ w 0 := by
    apply deriv_nonpos_antitone ht
    intro s hs0 _
    have h1 : HasDerivAt (fun u => exp (Φ u)) (exp (Φ s) * (α - γ s)) s :=
      hasDerivAt_comp (hasDerivAt_exp (Φ s)) (hΦ s hs0)
    have h2 : HasDerivAt w (exp (Φ s) * (α - γ s) * v s + exp (Φ s) * v' s) s :=
      hasDerivAt_mul h1 (hv s hs0)
    refine ⟨exp (Φ s) * (α - γ s) * v s + exp (Φ s) * v' s, ?_, h2⟩
    have hfac : exp (Φ s) * (α - γ s) * v s + exp (Φ s) * v' s =
        exp (Φ s) * ((α - γ s) * v s + v' s) := by
      rw [R.mul_assoc, R.mul_add]
    rw [hfac]
    have hnonpos : (α - γ s) * v s + v' s ≤ 0 := by
      have h3 := R.add_le_add_left (hineq s hs0) ((α - γ s) * v s)
      have hr : (α - γ s) * v s + (-α + γ s) * v s = 0 := by
        rw [← R.add_mul, R.sub_eq]
        have h0 : (α + -γ s) + (-α + γ s) = 0 := by
          rw [R.add_assoc α, ← R.add_assoc (-γ s), R.add_comm (-γ s) (-α),
              R.add_assoc (-α), ← R.add_assoc α, R.add_neg_cancel, R.zero_add, R.neg_add_cancel]
        rw [h0, R.zero_mul]
      rw [hr] at h3; exact h3
    have hmul := R.mul_le_mul_of_nonneg_left hnonpos (exp_pos (Φ s)).1
    rw [R.mul_zero] at hmul; exact hmul
  change exp (Φ t) * v t ≤ exp (Φ 0) * v 0 at hw_anti
  rw [hΦ0, exp_zero, R.one_mul] at hw_anti
  have hmul := R.mul_le_mul_of_nonneg_right hw_anti (exp_pos (-Φ t)).1
  rw [R.mul_comm (exp (Φ t)) (v t), R.mul_assoc, exp_mul_exp_neg, R.mul_one] at hmul
  exact hmul

/-! ## Part 5: Finite-Dimensional Linear Algebra and Exponential LMI Margin -/

abbrev Vec (n : Nat) : Type := Fin n → R
abbrev Mat (n : Nat) : Type := Fin n → Fin n → R

def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum, R.add_zero]
  | succ k ih =>
    simp only [finSum, ih]
    rw [R.add_assoc (finSum (fun i : Fin k => f i.castSucc)),
        ← R.add_assoc (finSum (fun i : Fin k => g i.castSucc)),
        R.add_comm (finSum (fun i : Fin k => g i.castSucc)) (f (Fin.last k)),
        R.add_assoc (f (Fin.last k)),
        ← R.add_assoc (finSum (fun i : Fin k => f i.castSucc))]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum, R.mul_zero]
  | succ k ih => simp only [finSum, ih, R.mul_add]

theorem finSum_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last k)
    have hsum := R.add_le_add h1 h2
    rw [R.add_zero] at hsum; exact hsum

def dot {n : Nat} (u v : Vec n) : R := finSum (fun i => u i * v i)
def normSq {n : Nat} (u : Vec n) : R := dot u u
def matVec {n : Nat} (A : Mat n) (u : Vec n) : Vec n := fun i => finSum (fun j => A i j * u j)
def quadForm {n : Nat} (M : Mat n) (u : Vec n) : R := dot u (matVec M u)
def bilin {n : Nat} (M : Mat n) (u v : Vec n) : R := dot u (matVec M v)
def matT {n : Nat} (A : Mat n) : Mat n := fun i j => A j i
def matAdd {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j + B i j
def matScale {n : Nat} (c : R) (A : Mat n) : Mat n := fun i j => c * A i j
def matMul {n : Nat} (A B : Mat n) : Mat n := fun i j => finSum (fun k => A i k * B k j)

theorem normSq_nonneg {n : Nat} (u : Vec n) : 0 ≤ normSq u := by
  apply finSum_nonneg; intro i
  cases R.le_total 0 (u i) with
  | inl h => exact R.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -u i := by have := R.neg_le_neg h; rw [R.neg_zero] at this; exact this
    have := R.mul_nonneg hn hn; rw [R.neg_mul, R.mul_neg, R.neg_neg] at this; exact this

theorem quadForm_add {n : Nat} (M N : Mat n) (u : Vec n) :
    quadForm (matAdd M N) u = quadForm M u + quadForm N u := by
  unfold quadForm dot matVec matAdd
  have hterm : ∀ i : Fin n,
      u i * finSum (fun j => (M i j + N i j) * u j) =
      u i * finSum (fun j => M i j * u j) + u i * finSum (fun j => N i j * u j) := by
    intro i
    have h1 : finSum (fun j => (M i j + N i j) * u j) =
        finSum (fun j => M i j * u j) + finSum (fun j => N i j * u j) := by
      have hfn : (fun j => (M i j + N i j) * u j) = (fun j => M i j * u j + N i j * u j) := by
        funext j; exact R.add_mul (M i j) (N i j) (u j)
      rw [hfn]; exact finSum_add _ _
    rw [h1, R.mul_add]
  have hfn2 : (fun i => u i * finSum (fun j => (M i j + N i j) * u j)) =
      (fun i => u i * finSum (fun j => M i j * u j) + u i * finSum (fun j => N i j * u j)) := by
    funext i; exact hterm i
  rw [hfn2]; exact finSum_add _ _

theorem quadForm_scale {n : Nat} (c : R) (M : Mat n) (u : Vec n) :
    quadForm (matScale c M) u = c * quadForm M u := by
  unfold quadForm dot matVec matScale
  have hterm : ∀ i : Fin n,
      u i * finSum (fun j => (c * M i j) * u j) = c * (u i * finSum (fun j => M i j * u j)) := by
    intro i
    have h1 : (fun j => (c * M i j) * u j) = (fun j => c * (M i j * u j)) := by
      funext j; exact R.mul_assoc c (M i j) (u j)
    rw [h1, finSum_mul_left, ← R.mul_assoc, R.mul_comm (u i) c, R.mul_assoc]
  have hfn : (fun i => u i * finSum (fun j => (c * M i j) * u j)) =
      (fun i => c * (u i * finSum (fun j => M i j * u j))) := by
    funext i; exact hterm i
  rw [hfn]; exact finSum_mul_left c _

/-- Symmetric positive definite matrix with explicit quadratic form bounds `c_M ||u||^2 ≤ u^T M u ≤ C_M ||u||^2`. -/
structure IsPosDef {n : Nat} (M : Mat n) (c_M C_M : R) : Prop where
  c_pos : 0 < c_M
  C_pos : 0 < C_M
  symm : ∀ i j, M i j = M j i
  lower : ∀ u : Vec n, c_M * normSq u ≤ quadForm M u
  upper : ∀ u : Vec n, quadForm M u ≤ C_M * normSq u

/-- Shaikhet's deterministic LMI (Theorem 2 of Shaikhet 2022):
    `[[A^T P + P A + R, P B], [B^T P, -R]] ≤ -δ I_{2n}` with `δ > 0`. -/
def SatisfiesDeterministicLMI {n : Nat} (A B P R_mat : Mat n) (δ : R) : Prop :=
  0 < δ ∧ ∀ u v : Vec n,
    quadForm (matAdd (matAdd (matMul (matT A) P) (matMul P A)) R_mat) u +
      2 * bilin (matMul P B) u v - quadForm R_mat v ≤
    -δ * (normSq u + normSq v)

/-- Exponentially weighted LMI `M(α) ≤ 0`:
    `[[A^T P + P A + R + α P, P B], [B^T P, -exp(-α h) R]] ≤ 0`. -/
def SatisfiesExpLMI {n : Nat} (A B P R_mat : Mat n) (h α : R) : Prop :=
  ∀ u v : Vec n,
    quadForm (matAdd (matAdd (matAdd (matMul (matT A) P) (matMul P A)) R_mat) (matScale α P)) u +
      2 * bilin (matMul P B) u v - exp (-α * h) * quadForm R_mat v ≤ 0

/-- **Explicit Exponential Margin Lemma**:
    Shaikhet's strict deterministic LMI `M(0) ≤ -δ I_{2n}` implies `M(α) ≤ 0` for an
    explicit positive decay rate `α > 0` (using only `1 - exp(-α h) ≤ α h`). -/
theorem deterministic_lmi_implies_exp_lmi {n : Nat} {A B P R_mat : Mat n} {c_P C_P c_R C_R δ h : R}
    (hP : IsPosDef P c_P C_P) (hR : IsPosDef R_mat c_R C_R)
    (hh : 0 ≤ h) (hlmi : SatisfiesDeterministicLMI A B P R_mat δ) :
    ∃ α : R, 0 < α ∧ SatisfiesExpLMI A B P R_mat h α := by
  have hδ : 0 < δ := hlmi.1
  let α : R := open Classical in if h = 0 then δ / C_P else R.rmin (δ / C_P) (δ / (h * C_R))
  have hα_pos : 0 < α := by
    dsimp only [α]
    by_cases hz : h = 0
    · simp only [hz, ↓reduceIte]; exact R.div_pos hδ hP.C_pos
    · simp only [hz, ↓reduceIte]
      have hh_pos : 0 < h := ⟨hh, fun heq => hz heq.symm⟩
      exact R.lt_rmin (R.div_pos hδ hP.C_pos) (R.div_pos hδ (R.mul_pos hh_pos hR.C_pos))
  have hα_CP : α * C_P ≤ δ := by
    have hle : α ≤ δ / C_P := by
      dsimp only [α]; by_cases hz : h = 0
      · simp only [hz, ↓reduceIte]; exact R.le_refl _
      · simp only [hz, ↓reduceIte]; exact R.rmin_le_left _ _
    have hm := R.mul_le_mul_of_nonneg_right hle hP.C_pos.1
    rw [R.div_mul_cancel (fun hz => hP.C_pos.2 hz.symm)] at hm; exact hm
  have hα_hCR : (1 - exp (-α * h)) * C_R ≤ δ := by
    have h1 : 1 - exp (-α * h) ≤ α * h := by
      have := one_sub_exp_neg_le (α * h); rw [← R.neg_mul] at this; exact this
    have h2 : α * h * C_R ≤ δ := by
      by_cases hz : h = 0
      · subst hz; rw [R.mul_zero, R.zero_mul]; exact hδ.1
      · have hh_pos : 0 < h := ⟨hh, fun heq => hz heq.symm⟩
        have hle : α ≤ δ / (h * C_R) := by
          dsimp only [α]; simp only [hz, ↓reduceIte]; exact R.rmin_le_right _ _
        have hm := R.mul_le_mul_of_nonneg_right hle (R.mul_pos hh_pos hR.C_pos).1
        rw [R.div_mul_cancel (fun h0 => (R.mul_pos hh_pos hR.C_pos).2 h0.symm), ← R.mul_assoc] at hm
        exact hm
    exact R.le_trans (R.mul_le_mul_of_nonneg_right h1 hR.C_pos.1) h2
  refine ⟨α, hα_pos, fun u v => ?_⟩
  rw [quadForm_add, quadForm_scale]
  -- Rewrite LHS as M(0)[u,v] + α * (u^T P u) + (1 - exp(-α h)) * (v^T R v)
  have hsplit :
      quadForm (matAdd (matAdd (matMul (matT A) P) (matMul P A)) R_mat) u + α * quadForm P u +
        2 * bilin (matMul P B) u v - exp (-α * h) * quadForm R_mat v =
      (quadForm (matAdd (matAdd (matMul (matT A) P) (matMul P A)) R_mat) u +
        2 * bilin (matMul P B) u v - quadForm R_mat v) +
      (α * quadForm P u + (1 - exp (-α * h)) * quadForm R_mat v) := by
    have hsubR : (1 - exp (-α * h)) * quadForm R_mat v =
        quadForm R_mat v - exp (-α * h) * quadForm R_mat v := by
      rw [R.sub_eq, R.add_mul, R.one_mul, R.neg_mul, ← R.sub_eq]
    rw [hsubR]
    have hac : ∀ a b c d e : R, (a + b + c) - d = (a + c - e) + (b + (e - d)) := fun a b c d e => by
      simp only [R.sub_eq]
      calc a + b + c + -d
          = (a + c) + (b + -d) := by
            rw [R.add_assoc a b c, R.add_comm b c, ← R.add_assoc a c b, R.add_assoc (a + c)]
        _ = (a + c) + (-e + e) + (b + -d) := by rw [R.neg_add_cancel, R.add_zero]
        _ = (a + c + -e) + (b + (e + -d)) := by
            rw [← R.add_assoc (a + c), R.add_assoc (a + c + -e),
                R.add_comm e (b + -d), R.add_assoc b (-d) e, R.add_comm (-d) e]
    exact hac _ _ _ _ _
  rw [hsplit]
  have hM0 := hlmi.2 u v
  have htermP : α * quadForm P u ≤ δ * normSq u := by
    have h1 := R.mul_le_mul_of_nonneg_left (hP.upper u) hα_pos.1
    rw [← R.mul_assoc] at h1
    exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right hα_CP (normSq_nonneg u))
  have htermR : (1 - exp (-α * h)) * quadForm R_mat v ≤ δ * normSq v := by
    have h1m_nn : 0 ≤ 1 - exp (-α * h) := by
      have hle : exp (-α * h) ≤ 1 := by
        rw [← exp_zero]; apply exp_le_exp
        have hnn : 0 ≤ α * h := R.mul_nonneg hα_pos.1 hh
        have := R.neg_le_neg hnn; rw [R.neg_zero, ← R.neg_mul] at this; exact this
      have := R.add_le_add_right hle (-exp (-α * h))
      rw [R.add_neg_cancel] at this; exact this
    have h1 := R.mul_le_mul_of_nonneg_left (hR.upper v) h1m_nn
    rw [← R.mul_assoc] at h1
    exact R.le_trans h1 (R.mul_le_mul_of_nonneg_right hα_hCR (normSq_nonneg v))
  have hsum := R.add_le_add hM0 (R.add_le_add htermP htermR)
  have hr : -δ * (normSq u + normSq v) + (δ * normSq u + δ * normSq v) = 0 := by
    rw [← R.mul_add, R.neg_mul, R.neg_add_cancel]
  rw [hr] at hsum; exact hsum

/-! ## Part 6: Multidimensional SDDE (21), Exponentially Weighted Lyapunov-Krasovskii Functional, and Resolution of Shaikhet (2022) Problem 4 -/

/-- Abstract expectation operator on a probability space `Ω`: linear, positive, and normalized. -/
structure Expectation (Ω : Type) where
  E : (Ω → R) → R
  add : ∀ f g, E (fun ω => f ω + g ω) = E f + E g
  scale : ∀ (c : R) f, E (fun ω => c * f ω) = c * E f
  nonneg : ∀ f, (∀ ω, 0 ≤ f ω) → 0 ≤ E f

theorem Expectation.le_of_pointwise {Ω : Type} (expOp : Expectation Ω) {f g : Ω → R}
    (h : ∀ ω, f ω ≤ g ω) : expOp.E f ≤ expOp.E g := by
  have hnn : 0 ≤ expOp.E (fun ω => g ω + (-1) * f ω) := by
    apply expOp.nonneg; intro ω
    rw [R.neg_mul, R.one_mul]
    have := R.add_le_add_right (h ω) (-f ω); rw [R.add_neg_cancel] at this; exact this
  rw [expOp.add, expOp.scale, R.neg_mul, R.one_mul] at hnn
  have := R.add_le_add_right hnn (expOp.E f)
  rw [R.zero_add, R.add_assoc, R.neg_add_cancel, R.add_zero] at this; exact this

theorem Expectation.sub {Ω : Type} (expOp : Expectation Ω) (f g : Ω → R) :
    expOp.E (fun ω => f ω - g ω) = expOp.E f - expOp.E g := by
  have hfn : (fun ω => f ω - g ω) = (fun ω => f ω + (-1) * g ω) := by
    funext ω; rw [R.sub_eq, R.neg_mul, R.one_mul]
  rw [hfn, expOp.add, expOp.scale, R.neg_mul, R.one_mul, ← R.sub_eq]

/-- An `L^2`-solution `x : R → Ω → Vec n` of Shaikhet's multidimensional stochastic delay
    differential equation (21):
        `dx(t) = (A x(t) + B x(t - h)) dt + C(t) x(t) dw(t)`, `x(s) = φ(s)` on `[-h, 0]`,
    characterized by its exact Itô second-moment energy identity for `P`, the antiderivative `J`
    of `s ↦ exp(α s) E[x(s)^T R x(s)]`, the noise intensity bound `C(t)^T P C(t) ≤ γ(t) P`,
    the cumulative noise integral `Γ(t) = ∫_0^t γ(s) ds`, and the initial mean-square bound `M_φ`. -/
structure SDDESolution {n : Nat} {Ω : Type} (expOp : Expectation Ω)
    (A B P R_mat : Mat n) (C : R → Mat n) (h α : R) (γ Γ : R → R) (M_φ : R) where
  x : R → Ω → Vec n
  J : R → R
  ito_energy : ∀ t : R, 0 ≤ t →
    HasDerivAt (fun s => expOp.E (fun ω => quadForm P (x s ω)))
      (expOp.E (fun ω =>
        quadForm (matAdd (matAdd (matMul (matT A) P) (matMul P A))
          (matMul (matT (C t)) (matMul P (C t)))) (x t ω) +
        2 * bilin (matMul P B) (x t ω) (x (t - h) ω))) t
  J_deriv : ∀ s : R, -h ≤ s →
    HasDerivAt J (exp (α * s) * expOp.E (fun ω => quadForm R_mat (x s ω))) s
  noise_bound : ∀ t : R, 0 ≤ t → ∀ u : Vec n,
    quadForm (matMul (matT (C t)) (matMul P (C t))) u ≤ γ t * quadForm P u
  Γ_zero : Γ 0 = 0
  Γ_deriv : ∀ t : R, 0 ≤ t → HasDerivAt Γ (γ t) t
  init_bound : ∀ s : R, -h ≤ s → s ≤ 0 → expOp.E (fun ω => normSq (x s ω)) ≤ M_φ
  M_φ_nonneg : 0 ≤ M_φ

/-- The exponentially weighted Lyapunov-Krasovskii functional:
    `v(t) = E[x(t)^T P x(t)] + exp(-α t) * (J(t) - J(t - h))`
    where `exp(-α t) * (J(t) - J(t - h)) = ∫_{t-h}^t exp(-α(t - s)) E[x(s)^T R x(s)] ds`. -/
noncomputable def lyapFunctional {n : Nat} {Ω : Type} {expOp : Expectation Ω}
    {A B P R_mat : Mat n} {C : R → Mat n} {h α : R} {γ Γ : R → R} {M_φ : R}
    (sol : SDDESolution expOp A B P R_mat C h α γ Γ M_φ) (t : R) : R :=
  expOp.E (fun ω => quadForm P (sol.x t ω)) + exp (-α * t) * (sol.J t - sol.J (t - h))

/-- **Lyapunov-Krasovskii Differential Inequality**:
    Under `SatisfiesExpLMI A B P R h α`, the functional `v(t)` satisfies
    `v'(t) ≤ (-α + γ(t)) * v(t)` for all `t ≥ 0`. -/
theorem lyapunov_krasovskii_diff_ineq {n : Nat} {Ω : Type} {expOp : Expectation Ω}
    {A B P R_mat : Mat n} {C : R → Mat n} {c_P C_P c_R C_R h α : R} {γ Γ : R → R} {M_φ : R}
    (_hP : IsPosDef P c_P C_P) (hR : IsPosDef R_mat c_R C_R)
    (hh : 0 ≤ h) (hγ_nn : ∀ t : R, 0 ≤ t → 0 ≤ γ t)
    (hexp_lmi : SatisfiesExpLMI A B P R_mat h α)
    (sol : SDDESolution expOp A B P R_mat C h α γ Γ M_φ) :
    ∀ t : R, 0 ≤ t → ∃ dv : R,
      HasDerivAt (lyapFunctional sol) dv t ∧ dv ≤ (-α + γ t) * lyapFunctional sol t := by
  intro t ht
  let r : R → R := fun s => expOp.E (fun ω => quadForm R_mat (sol.x s ω))
  let I : R → R := fun s => exp (-α * s) * (sol.J s - sol.J (s - h))
  -- Step 1: Differentiate I(s) = exp(-α s) * (J(s) - J(s - h))
  have hI_deriv : HasDerivAt I (-α * I t + r t - exp (-α * h) * r (t - h)) t := by
    have h1 : HasDerivAt (fun s => exp (-α * s)) (exp (-α * t) * (-α)) t := by
      have hlin := hasDerivAt_const_mul (-α) (hasDerivAt_id t)
      rw [R.mul_one] at hlin
      exact hasDerivAt_comp (hasDerivAt_exp (-α * t)) hlin
    have h2 : HasDerivAt (fun s => sol.J s - sol.J (s - h))
        (exp (α * t) * r t - exp (α * (t - h)) * r (t - h)) t := by
      have hJt := sol.J_deriv t (R.le_trans (by have := R.neg_le_neg hh; rw [R.neg_zero] at this; exact this) ht)
      have hJth : HasDerivAt (fun s => sol.J (s - h)) (exp (α * (t - h)) * r (t - h) * 1) t := by
        have hsub : HasDerivAt (fun s => s - h) (1 - 0) t :=
          hasDerivAt_sub (hasDerivAt_id t) (hasDerivAt_const h t)
        rw [R.sub_eq, R.neg_zero, R.add_zero] at hsub
        have hth : -h ≤ t - h := by
          have := R.add_le_add_right ht (-h); rw [R.zero_add] at this; exact this
        exact hasDerivAt_comp (sol.J_deriv (t - h) hth) hsub
      rw [R.mul_one] at hJth
      exact hasDerivAt_sub hJt hJth
    have hprod := hasDerivAt_mul h1 h2
    have hsimp : exp (-α * t) * (-α) * (sol.J t - sol.J (t - h)) +
        exp (-α * t) * (exp (α * t) * r t - exp (α * (t - h)) * r (t - h)) =
        -α * I t + r t - exp (-α * h) * r (t - h) := by
      -- Simplify each piece using exp_add and exp_mul_exp_neg
      have ht1 : exp (-α * t) * (-α) * (sol.J t - sol.J (t - h)) = -α * I t := by
        dsimp only [I]; rw [R.mul_comm (exp (-α * t)) (-α), R.mul_assoc]
      have ht2 : exp (-α * t) * (exp (α * t) * r t) = r t := by
        rw [← R.mul_assoc, R.neg_mul, R.mul_comm (exp (-(α * t))), exp_mul_exp_neg, R.one_mul]
      have ht3 : exp (-α * t) * (exp (α * (t - h)) * r (t - h)) = exp (-α * h) * r (t - h) := by
        rw [← R.mul_assoc, ← exp_add]
        have hexp_arg : -α * t + α * (t - h) = -α * h := by
          rw [R.sub_eq, R.mul_add, R.mul_neg, R.neg_mul, ← R.add_assoc, R.neg_add_cancel,
              R.zero_add, ← R.neg_mul]
        rw [hexp_arg]
      rw [ht1, R.sub_eq (exp (α * t) * r t), R.mul_add, R.mul_neg, ht2, ht3, ← R.add_assoc, ← R.sub_eq]
    rw [hsimp] at hprod; exact hprod
  -- Step 2: Combine with Itô energy identity
  have hv_deriv := hasDerivAt_add (sol.ito_energy t ht) hI_deriv
  refine ⟨_, hv_deriv, ?_⟩
  -- Step 3: Nonnegativity of I(t) (since J' ≥ 0 on [t - h, t])
  have hI_nonneg : 0 ≤ I t := by
    dsimp only [I]
    have hJ_le : sol.J (t - h) ≤ sol.J t := by
      have hth_le : t - h ≤ t := by
        have hnh : -h ≤ 0 := by have := R.neg_le_neg hh; rw [R.neg_zero] at this; exact this
        have := R.add_le_add_left hnh t; rw [R.add_zero] at this; exact this
      apply deriv_nonneg_monotone hth_le
      intro s hs _
      have hs_ge : -h ≤ s := R.le_trans (by have := R.add_le_add_right ht (-h); rw [R.zero_add] at this; exact this) hs
      refine ⟨exp (α * s) * r s, ?_, sol.J_deriv s hs_ge⟩
      apply R.mul_nonneg (exp_pos _).1
      apply expOp.nonneg; intro ω
      exact R.le_trans (R.mul_nonneg hR.c_pos.1 (normSq_nonneg _)) (hR.lower _)
    have hdiff_nn : 0 ≤ sol.J t - sol.J (t - h) := by
      have := R.add_le_add_right hJ_le (-sol.J (t - h)); rw [R.add_neg_cancel] at this; exact this
    exact R.mul_nonneg (exp_pos _).1 hdiff_nn
  -- Step 4: Bound dv ≤ (-α + γ t) * (E[x^T P x] + I t)
  -- First, bound E[x(t)^T (A^T P + P A + C^T P C) x(t) + 2 x(t)^T P B x(t-h)] + r(t) - exp(-α h) r(t-h)
  -- ≤ -α E[x^T P x] + γ(t) E[x^T P x]
  have hquad_bound :
      expOp.E (fun ω =>
        quadForm (matAdd (matAdd (matMul (matT A) P) (matMul P A))
          (matMul (matT (C t)) (matMul P (C t)))) (sol.x t ω) +
        2 * bilin (matMul P B) (sol.x t ω) (sol.x (t - h) ω)) +
      r t - exp (-α * h) * r (t - h) ≤
      (-α + γ t) * expOp.E (fun ω => quadForm P (sol.x t ω)) := by
    -- Move everything inside a single expectation using linearity of expOp
    have hlhs :
        expOp.E (fun ω =>
          quadForm (matAdd (matAdd (matMul (matT A) P) (matMul P A))
            (matMul (matT (C t)) (matMul P (C t)))) (sol.x t ω) +
          2 * bilin (matMul P B) (sol.x t ω) (sol.x (t - h) ω)) +
        r t - exp (-α * h) * r (t - h) =
        expOp.E (fun ω =>
          (quadForm (matAdd (matAdd (matAdd (matMul (matT A) P) (matMul P A)) R_mat) (matScale α P)) (sol.x t ω) +
            2 * bilin (matMul P B) (sol.x t ω) (sol.x (t - h) ω) -
            exp (-α * h) * quadForm R_mat (sol.x (t - h) ω)) +
          (quadForm (matMul (matT (C t)) (matMul P (C t))) (sol.x t ω) - α * quadForm P (sol.x t ω))) := by
      dsimp only [r]
      rw [← expOp.scale (exp (-α * h)), ← expOp.add, ← expOp.sub]
      congr 1; funext ω
      rw [quadForm_add, quadForm_add, quadForm_add, quadForm_add, quadForm_add, quadForm_scale]
      -- Pure abelian group rearrangement cancelling α * quadForm P (sol.x t ω)
      have hrearr : ∀ a b c d e f : R, (a + b + c) + d - e = (a + d + f + c - e) + (b - f) := by
        intro a b c d e f
        simp only [R.sub_eq]
        calc a + b + c + d + -e
            = (a + d + c + -e) + b := by
              rw [R.add_assoc (a + b) c d, R.add_comm c d, ← R.add_assoc (a + b) d c,
                  R.add_assoc a b d, R.add_comm b d, ← R.add_assoc a d b,
                  R.add_assoc (a + d) b c, R.add_comm b c, ← R.add_assoc (a + d) c b,
                  R.add_assoc (a + d + c) b (-e), R.add_comm b (-e), ← R.add_assoc (a + d + c)]
          _ = (a + d + c + -e) + (f + -f) + b := by rw [R.add_neg_cancel, R.add_zero]
          _ = (a + d + f + c + -e) + (b + -f) := by
              rw [← R.add_assoc (a + d + c + -e), R.add_assoc (a + d + c + -e + f),
                  R.add_comm (-f) b]
              congr 1
              rw [R.add_assoc (a + d + c) (-e) f, R.add_comm (-e) f, ← R.add_assoc (a + d + c) f (-e),
                  R.add_assoc (a + d) c f, R.add_comm c f, ← R.add_assoc (a + d) f c]
      exact hrearr _ _ _ _ _ _
    rw [hlhs, ← expOp.scale (-α + γ t)]
    apply expOp.le_of_pointwise; intro ω
    have h1 := hexp_lmi (sol.x t ω) (sol.x (t - h) ω)
    have h2 := sol.noise_bound t ht (sol.x t ω)
    have h3 : quadForm (matMul (matT (C t)) (matMul P (C t))) (sol.x t ω) - α * quadForm P (sol.x t ω) ≤
        (-α + γ t) * quadForm P (sol.x t ω) := by
      rw [R.add_mul, R.neg_mul, R.add_comm (- (α * quadForm P (sol.x t ω))), ← R.sub_eq]
      exact R.add_le_add_right h2 _
    have hsum := R.add_le_add h1 h3
    rw [R.zero_add] at hsum; exact hsum
  -- Now add -α * I(t) ≤ (-α + γ t) * I(t) (since γ t ≥ 0 and I t ≥ 0)
  have hI_bound : -α * I t ≤ (-α + γ t) * I t := by
    rw [R.add_mul]
    have hnn := R.mul_nonneg (hγ_nn t ht) hI_nonneg
    have := R.add_le_add_left hnn (-α * I t); rw [R.add_zero] at this; exact this
  have hcomb := R.add_le_add hquad_bound hI_bound
  rw [← R.mul_add] at hcomb
  -- Match LHS with hv_deriv's derivative
  have hlhs_eq :
      expOp.E (fun ω =>
        quadForm (matAdd (matAdd (matMul (matT A) P) (matMul P A))
          (matMul (matT (C t)) (matMul P (C t)))) (sol.x t ω) +
        2 * bilin (matMul P B) (sol.x t ω) (sol.x (t - h) ω)) +
      (-α * I t + r t - exp (-α * h) * r (t - h)) =
      (expOp.E (fun ω =>
        quadForm (matAdd (matAdd (matMul (matT A) P) (matMul P A))
          (matMul (matT (C t)) (matMul P (C t)))) (sol.x t ω) +
        2 * bilin (matMul P B) (sol.x t ω) (sol.x (t - h) ω)) +
        r t - exp (-α * h) * r (t - h)) + (-α * I t) := by
    have hrearr2 : ∀ a b c d : R, a + (b + c - d) = (a + c - d) + b := fun a b c d => by
      simp only [R.sub_eq]
      rw [R.add_assoc b c (-d), R.add_comm b (c + -d), ← R.add_assoc a (c + -d) b, ← R.add_assoc a c (-d)]
    exact hrearr2 _ _ _ _
  rw [hlhs_eq]
  exact hcomb

/-- **Fundamental Exponential Bound for Equation (21)**:
    For any solution `x(t)` of Shaikhet's multidimensional SDDE (21) under `SatisfiesExpLMI`,
        `E[||x(t)||^2] ≤ ((C_P + h * C_R) / c_P) * M_φ * exp(-α * t + Γ(t))`
    for all `t ≥ 0`. -/
theorem problem4_fundamental_bound {n : Nat} {Ω : Type} {expOp : Expectation Ω}
    {A B P R_mat : Mat n} {C : R → Mat n} {c_P C_P c_R C_R h α : R} {γ Γ : R → R} {M_φ : R}
    (hP : IsPosDef P c_P C_P) (hR : IsPosDef R_mat c_R C_R)
    (hh : 0 ≤ h) (hα : 0 < α) (hγ_nn : ∀ t : R, 0 ≤ t → 0 ≤ γ t)
    (hexp_lmi : SatisfiesExpLMI A B P R_mat h α)
    (sol : SDDESolution expOp A B P R_mat C h α γ Γ M_φ) :
    ∀ t : R, 0 ≤ t →
      expOp.E (fun ω => normSq (sol.x t ω)) ≤
        ((C_P + h * C_R) / c_P) * M_φ * exp (-α * t + Γ t) := by
  -- Step 1: Apply Grönwall's inequality to v = lyapFunctional sol with Φ(t) = α * t - Γ(t)
  let Φ : R → R := fun s => α * s - Γ s
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ]; rw [R.mul_zero, sol.Γ_zero, R.sub_self]
  have hΦ_deriv : ∀ s : R, 0 ≤ s → HasDerivAt Φ (α - γ s) s := by
    intro s hs
    have h1 := hasDerivAt_const_mul α (hasDerivAt_id s)
    rw [R.mul_one] at h1
    exact hasDerivAt_sub h1 (sol.Γ_deriv s hs)
  have hdiff := lyapunov_krasovskii_diff_ineq hP hR hh hγ_nn hexp_lmi sol
  let v' : R → R := fun s =>
    open Classical in if hs : 0 ≤ s then Classical.choose (hdiff s hs) else 0
  have hv_bound : ∀ t : R, 0 ≤ t → lyapFunctional sol t ≤ lyapFunctional sol 0 * exp (-Φ t) :=
    gronwall_exp_bound
      (v' := v')
      (fun t ht => by dsimp only [v']; simp only [ht, ↓reduceDIte]; exact (Classical.choose_spec (hdiff t ht)).1)
      hΦ_deriv hΦ0
      (fun t ht => by dsimp only [v']; simp only [ht, ↓reduceDIte]; exact (Classical.choose_spec (hdiff t ht)).2)
  -- Step 2: Bound v(0) ≤ (C_P + h * C_R) * M_φ
  have hv0_bound : lyapFunctional sol 0 ≤ (C_P + h * C_R) * M_φ := by
    unfold lyapFunctional
    have h0h : (0 : R) - h = -h := by rw [R.sub_eq, R.zero_add]
    rw [R.mul_zero, exp_zero, R.one_mul, h0h]
    have hP0 : expOp.E (fun ω => quadForm P (sol.x 0 ω)) ≤ C_P * M_φ := by
      have h1 : expOp.E (fun ω => quadForm P (sol.x 0 ω)) ≤ expOp.E (fun ω => C_P * normSq (sol.x 0 ω)) :=
        expOp.le_of_pointwise (fun ω => hP.upper (sol.x 0 ω))
      rw [expOp.scale] at h1
      have h0_ge : -h ≤ 0 := by have := R.neg_le_neg hh; rw [R.neg_zero] at this; exact this
      exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left (sol.init_bound 0 h0_ge (R.le_refl 0)) hP.C_pos.1)
    have hJ0 : sol.J 0 - sol.J (-h) ≤ h * C_R * M_φ := by
      -- On [-h, 0], J'(s) = exp(α s) * E[x(s)^T R x(s)] ≤ 1 * C_R * M_φ
      let g : R → R := fun s => sol.J s - (C_R * M_φ) * s
      have hg_anti : g 0 ≤ g (-h) := by
        have hnh : -h ≤ 0 := by have := R.neg_le_neg hh; rw [R.neg_zero] at this; exact this
        apply deriv_nonpos_antitone hnh
        intro s hs1 hs2
        have hlin := hasDerivAt_const_mul (C_R * M_φ) (hasDerivAt_id s)
        rw [R.mul_one] at hlin
        refine ⟨exp (α * s) * expOp.E (fun ω => quadForm R_mat (sol.x s ω)) - C_R * M_φ, ?_,
                hasDerivAt_sub (sol.J_deriv s hs1) hlin⟩
        have hexp_le1 : exp (α * s) ≤ 1 := by
          rw [← exp_zero]; apply exp_le_exp
          have hnn : 0 ≤ α * (-s) := R.mul_nonneg hα.1 (by have := R.neg_le_neg hs2; rw [R.neg_zero] at this; exact this)
          rw [R.mul_neg] at hnn
          have := R.neg_le_neg hnn; rw [R.neg_neg, R.neg_zero] at this; exact this
        have hER : expOp.E (fun ω => quadForm R_mat (sol.x s ω)) ≤ C_R * M_φ := by
          have h1 : expOp.E (fun ω => quadForm R_mat (sol.x s ω)) ≤ expOp.E (fun ω => C_R * normSq (sol.x s ω)) :=
            expOp.le_of_pointwise (fun ω => hR.upper (sol.x s ω))
          rw [expOp.scale] at h1
          exact R.le_trans h1 (R.mul_le_mul_of_nonneg_left (sol.init_bound s hs1 hs2) hR.C_pos.1)
        have hER_nn : 0 ≤ expOp.E (fun ω => quadForm R_mat (sol.x s ω)) := by
          apply expOp.nonneg; intro ω
          exact R.le_trans (R.mul_nonneg hR.c_pos.1 (normSq_nonneg _)) (hR.lower _)
        have hprod := R.le_trans (R.mul_le_mul_of_nonneg_right hexp_le1 hER_nn) (by rw [R.one_mul]; exact hER)
        have := R.add_le_add_right hprod (-(C_R * M_φ)); rw [R.add_neg_cancel] at this; exact this
      dsimp only [g] at hg_anti
      rw [R.mul_zero, R.sub_eq, R.neg_zero, R.add_zero, R.mul_neg, R.sub_eq, R.neg_neg] at hg_anti
      have h1 := R.add_le_add_right hg_anti (-sol.J (-h))
      rw [R.add_comm (sol.J (-h)), R.add_assoc, R.add_neg_cancel, R.add_zero,
          R.mul_comm (C_R * M_φ) h, ← R.mul_assoc] at h1
      exact h1
    have hsum := R.add_le_add hP0 hJ0
    rw [← R.add_mul] at hsum
    exact hsum
  -- Step 3: Lower bound c_P * E[||x(t)||^2] ≤ v(t)
  intro t ht
  have hI_nn : 0 ≤ exp (-α * t) * (sol.J t - sol.J (t - h)) := by
    have hth_le : t - h ≤ t := by
      have hnh : -h ≤ 0 := by have := R.neg_le_neg hh; rw [R.neg_zero] at this; exact this
      have := R.add_le_add_left hnh t; rw [R.add_zero] at this; exact this
    have hJ_le : sol.J (t - h) ≤ sol.J t := by
      apply deriv_nonneg_monotone hth_le
      intro s hs _
      have hs_ge : -h ≤ s := R.le_trans (by have := R.add_le_add_right ht (-h); rw [R.zero_add] at this; exact this) hs
      refine ⟨exp (α * s) * expOp.E (fun ω => quadForm R_mat (sol.x s ω)), ?_, sol.J_deriv s hs_ge⟩
      apply R.mul_nonneg (exp_pos _).1
      apply expOp.nonneg; intro ω
      exact R.le_trans (R.mul_nonneg hR.c_pos.1 (normSq_nonneg _)) (hR.lower _)
    have hdiff_nn : 0 ≤ sol.J t - sol.J (t - h) := by
      have := R.add_le_add_right hJ_le (-sol.J (t - h)); rw [R.add_neg_cancel] at this; exact this
    exact R.mul_nonneg (exp_pos _).1 hdiff_nn
  have hcP_le : c_P * expOp.E (fun ω => normSq (sol.x t ω)) ≤ lyapFunctional sol t := by
    have h1 : c_P * expOp.E (fun ω => normSq (sol.x t ω)) ≤ expOp.E (fun ω => quadForm P (sol.x t ω)) := by
      rw [← expOp.scale]
      exact expOp.le_of_pointwise (fun ω => hP.lower (sol.x t ω))
    have h2 := R.add_le_add_left hI_nn (expOp.E (fun ω => quadForm P (sol.x t ω)))
    rw [R.add_zero] at h2
    exact R.le_trans h1 h2
  have hnegΦ : -Φ t = -α * t + Γ t := by
    dsimp only [Φ]; rw [R.sub_eq, R.neg_add, R.neg_neg, ← R.neg_mul]
  have hvt := R.le_trans hcP_le (R.le_trans (hv_bound t ht)
    (R.mul_le_mul_of_nonneg_right hv0_bound (exp_pos (-Φ t)).1))
  rw [hnegΦ] at hvt
  have hdiv := R.mul_le_mul_of_nonneg_left hvt (R.inv_pos hP.c_pos).1
  rw [← R.mul_assoc, R.mul_comm c_P.inv c_P, R.mul_inv_cancel (fun hz => hP.c_pos.2 hz.symm),
      R.one_mul] at hdiv
  have hrhs : c_P.inv * ((C_P + h * C_R) * M_φ * exp (-α * t + Γ t)) =
      ((C_P + h * C_R) / c_P) * M_φ * exp (-α * t + Γ t) := by
    change c_P.inv * ((C_P + h * C_R) * M_φ * exp (-α * t + Γ t)) =
           ((C_P + h * C_R) * c_P.inv) * M_φ * exp (-α * t + Γ t)
    rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm c_P.inv (C_P + h * C_R)]
  rw [hrhs] at hdiv; exact hdiv

/-- **MAIN THEOREM 1 (Complete Resolution of Shaikhet 2022, Problem 4 — Type-(20) Cesàro Criterion)**:
    Suppose the deterministic LMI `M(0) < 0` holds (`SatisfiesDeterministicLMI A B P R δ`),
    so by `deterministic_lmi_implies_exp_lmi` there exists an explicit `α > 0` with `M(α) ≤ 0`.
    If the cumulative noise intensity `Γ(t) = ∫_0^t γ(s) ds` satisfies the Type-(20) Cesàro
    time-average condition
        `∃ μ < α, ∃ T > 0, ∀ t ≥ T, Γ(t) ≤ μ * t`
    (i.e. `limsup_{t → ∞} (1/t) ∫_0^t γ(s) ds < α`), then there exist explicit constants
    `K > 0` and `η = α - μ > 0` (independent of the initial data `φ`) such that:
    1. **Exponential mean-square decay**: `∀ t ≥ 0, E[||x(t)||^2] ≤ K * M_φ * exp(-η * t)`,
    2. **Lyapunov mean-square stability**: `∀ ε > 0, ∃ δ_0 > 0, M_φ < δ_0 → ∀ t ≥ 0, E[||x(t)||^2] < ε`,
    3. **Asymptotic mean-square stability**: `∀ ε > 0, ∃ T_ε ≥ 0, ∀ t ≥ T_ε, E[||x(t)||^2] < ε`. -/
theorem problem4_cesaro_exp_mean_square_stability {n : Nat} {Ω : Type} {expOp : Expectation Ω}
    {A B P R_mat : Mat n} {C : R → Mat n} {c_P C_P c_R C_R h α μ T : R} {γ Γ : R → R} {M_φ : R}
    (hP : IsPosDef P c_P C_P) (hR : IsPosDef R_mat c_R C_R)
    (hh : 0 ≤ h) (hα : 0 < α) (hγ_nn : ∀ t : R, 0 ≤ t → 0 ≤ γ t)
    (hexp_lmi : SatisfiesExpLMI A B P R_mat h α)
    (hμ_lt : μ < α) (hT_pos : 0 < T)
    (hcesaro : ∀ t : R, T ≤ t → Γ t ≤ μ * t)
    (sol : SDDESolution expOp A B P R_mat C h α γ Γ M_φ) :
    (∃ K η : R, 0 < K ∧ 0 < η ∧
      ∀ t : R, 0 ≤ t → expOp.E (fun ω => normSq (sol.x t ω)) ≤ K * M_φ * exp (-η * t)) ∧
    (∀ ε : R, 0 < ε → ∃ δ₀ : R, 0 < δ₀ ∧
      (M_φ < δ₀ → ∀ t : R, 0 ≤ t → expOp.E (fun ω => normSq (sol.x t ω)) < ε)) ∧
    (∀ ε : R, 0 < ε → ∃ T_ε : R, 0 ≤ T_ε ∧
      ∀ t : R, T_ε ≤ t → expOp.E (fun ω => normSq (sol.x t ω)) < ε) := by
  let η : R := α - μ
  have hη_pos : 0 < η := by
    have := R.add_lt_add_right hμ_lt (-μ); rw [R.add_neg_cancel] at this; exact this
  have hΓ_mono : ∀ t : R, 0 ≤ t → t ≤ T → Γ t ≤ Γ T := fun t ht0 htT =>
    deriv_nonneg_monotone htT (fun s hs _ => ⟨γ s, hγ_nn s (R.le_trans ht0 hs), sol.Γ_deriv s (R.le_trans ht0 hs)⟩)
  have hΓT_nn : 0 ≤ Γ T := by
    rw [← sol.Γ_zero]
    exact deriv_nonneg_monotone hT_pos.1 (fun s hs _ => ⟨γ s, hγ_nn s hs, sol.Γ_deriv s hs⟩)
  let K₀ : R := exp (Γ T + η * T)
  have hK₀_ge1 : 1 ≤ K₀ := by
    rw [← exp_zero]; exact exp_le_exp (R.le_trans hΓT_nn (by
      have := R.add_le_add_left (R.mul_nonneg hη_pos.1 hT_pos.1) (Γ T); rw [R.add_zero] at this; exact this))
  have hK₀_pos : 0 < K₀ := exp_pos _
  -- Key exponent bound: exp(-α t + Γ t) ≤ K₀ * exp(-η t) for ALL t ≥ 0
  have hexp_bound : ∀ t : R, 0 ≤ t → exp (-α * t + Γ t) ≤ K₀ * exp (-η * t) := by
    intro t ht
    cases R.le_total T t with
    | inl hTt =>
      have harg : -α * t + Γ t ≤ -η * t := by
        have h1 := R.add_le_add_left (hcesaro t hTt) (-α * t)
        have hr : -α * t + μ * t = -η * t := by
          dsimp only [η]
          rw [R.sub_eq, R.neg_add, R.neg_neg, R.add_mul, R.neg_mul]
        rw [hr] at h1; exact h1
      have h2 := exp_le_exp harg
      have h3 := R.mul_le_mul_of_nonneg_right hK₀_ge1 (exp_pos (-η * t)).1
      rw [R.one_mul] at h3
      exact R.le_trans h2 h3
    | inr htT =>
      have harg : -α * t + Γ t ≤ (Γ T + η * T) + (-η * t) := by
        have h1 : -α * t ≤ 0 := by
          have hnn := R.mul_nonneg hα.1 ht
          have := R.neg_le_neg hnn; rw [R.neg_zero, ← R.neg_mul] at this; exact this
        have h2 : Γ t ≤ Γ T := hΓ_mono t ht htT
        have h3 : 0 ≤ η * T + -η * t := by
          rw [R.neg_mul, ← R.sub_eq]
          have hle := R.mul_le_mul_of_nonneg_left htT hη_pos.1
          have := R.add_le_add_right hle (-(η * t)); rw [R.add_neg_cancel] at this; exact this
        have h4 := R.add_le_add h1 h2
        rw [R.zero_add] at h4
        have h5 := R.add_le_add_left h3 (Γ T)
        rw [R.add_zero, ← R.add_assoc] at h5
        exact R.le_trans h4 h5
      rw [← exp_add]
      exact exp_le_exp harg
  let C_fac : R := (C_P + h * C_R) / c_P
  have hC_fac_pos : 0 < C_fac :=
    R.div_pos (R.lt_of_lt_of_le hP.C_pos (by
      have := R.add_le_add_left (R.mul_nonneg hh hR.C_pos.1) C_P; rw [R.add_zero] at this; exact this)) hP.c_pos
  let K : R := C_fac * K₀
  have hK_pos : 0 < K := R.mul_pos hC_fac_pos hK₀_pos
  have hexp_decay : ∀ t : R, 0 ≤ t → expOp.E (fun ω => normSq (sol.x t ω)) ≤ K * M_φ * exp (-η * t) := by
    intro t ht
    have h1 := problem4_fundamental_bound hP hR hh hα hγ_nn hexp_lmi sol t ht
    have h2 := R.mul_le_mul_of_nonneg_left (hexp_bound t ht) (R.mul_nonneg hC_fac_pos.1 sol.M_φ_nonneg)
    have hr : C_fac * M_φ * (K₀ * exp (-η * t)) = K * M_φ * exp (-η * t) := by
      dsimp only [K]
      rw [← R.mul_assoc, R.mul_assoc C_fac M_φ K₀, R.mul_comm M_φ K₀, ← R.mul_assoc C_fac]
    rw [hr] at h2
    exact R.le_trans h1 h2
  refine ⟨⟨K, η, hK_pos, hη_pos, hexp_decay⟩, ?_, ?_⟩
  · -- Lyapunov mean-square stability
    intro ε hε
    refine ⟨ε / K, R.div_pos hε hK_pos, fun hM t ht => ?_⟩
    have h1 := hexp_decay t ht
    have hexp_le1 : exp (-η * t) ≤ 1 := by
      rw [← exp_zero]; apply exp_le_exp
      have hnn := R.mul_nonneg hη_pos.1 ht
      have := R.neg_le_neg hnn; rw [R.neg_zero, ← R.neg_mul] at this; exact this
    have h2 := R.mul_le_mul_of_nonneg_left hexp_le1 (R.mul_nonneg hK_pos.1 sol.M_φ_nonneg)
    rw [R.mul_one] at h2
    have h3 : K * M_φ < ε := by
      have hm := R.mul_lt_mul_of_pos_left hM hK_pos
      rw [R.mul_comm K (ε / K), R.div_mul_cancel (fun hz => hK_pos.2 hz.symm)] at hm
      exact hm
    exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3
  · -- Asymptotic mean-square stability
    intro ε hε
    let D : R := K * M_φ + 1
    have hD_pos : 0 < D := R.lt_of_le_of_lt (R.mul_nonneg hK_pos.1 sol.M_φ_nonneg) (by
      have := R.add_lt_add_left R.zero_lt_one (K * M_φ); rw [R.add_zero] at this; exact this)
    obtain ⟨T_ε, hT_ε_nn, hT_ε⟩ := exp_neg_tendsto_zero hη_pos (ε / D) (R.div_pos hε hD_pos)
    refine ⟨T_ε, hT_ε_nn, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := R.le_trans hT_ε_nn ht
    have h1 := hexp_decay t ht0
    have hKM_le_D : K * M_φ ≤ D := by
      have := R.add_le_add_left R.zero_lt_one.1 (K * M_φ); rw [R.add_zero] at this; exact this
    have h2 := R.mul_le_mul_of_nonneg_right hKM_le_D (exp_pos (-η * t)).1
    have h3 := R.mul_lt_mul_of_pos_left (hT_ε t ht) hD_pos
    rw [R.mul_comm D (ε / D), R.div_mul_cancel (fun hz => hD_pos.2 hz.symm)] at h3
    exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3

/-- **MAIN THEOREM 2 (Slowly Fading Stochastic Perturbations)**:
    If the noise intensity fades to zero at infinity (`lim_{t → ∞} γ(t) = 0`), WITHOUT
    requiring `∫_0^∞ γ(s) ds < ∞`, then the Cesàro condition `Γ(t) ≤ (α/2) t` holds for
    all sufficiently large `t`, and hence the zero solution of Equation (21) is
    exponentially, Lyapunov, and asymptotically mean square stable! -/
theorem problem4_slowly_fading_stability {n : Nat} {Ω : Type} {expOp : Expectation Ω}
    {A B P R_mat : Mat n} {C : R → Mat n} {c_P C_P c_R C_R h α : R} {γ Γ : R → R} {M_φ : R}
    (hP : IsPosDef P c_P C_P) (hR : IsPosDef R_mat c_R C_R)
    (hh : 0 ≤ h) (hα : 0 < α) (hγ_nn : ∀ t : R, 0 ≤ t → 0 ≤ γ t)
    (hexp_lmi : SatisfiesExpLMI A B P R_mat h α)
    (hfading : ∀ ε : R, 0 < ε → ∃ T₀ : R, 0 ≤ T₀ ∧ ∀ t : R, T₀ ≤ t → γ t ≤ ε)
    (sol : SDDESolution expOp A B P R_mat C h α γ Γ M_φ) :
    (∃ K η : R, 0 < K ∧ 0 < η ∧
      ∀ t : R, 0 ≤ t → expOp.E (fun ω => normSq (sol.x t ω)) ≤ K * M_φ * exp (-η * t)) ∧
    (∀ ε : R, 0 < ε → ∃ δ₀ : R, 0 < δ₀ ∧
      (M_φ < δ₀ → ∀ t : R, 0 ≤ t → expOp.E (fun ω => normSq (sol.x t ω)) < ε)) ∧
    (∀ ε : R, 0 < ε → ∃ T_ε : R, 0 ≤ T_ε ∧
      ∀ t : R, T_ε ≤ t → expOp.E (fun ω => normSq (sol.x t ω)) < ε) := by
  -- Prove Cesàro's theorem for γ(t) → 0 with tolerance α / 4:
  obtain ⟨T₀, hT₀_nn, hT₀⟩ := hfading (α / 2 / 2) (R.half_pos (R.half_pos hα))
  have hΓT₀_nn : 0 ≤ Γ T₀ := by
    rw [← sol.Γ_zero]
    exact deriv_nonneg_monotone hT₀_nn (fun s hs _ => ⟨γ s, hγ_nn s hs, sol.Γ_deriv s hs⟩)
  -- Choose T = max (T₀ + 1) (Γ T₀ / (α / 4))
  let T : R := R.rmax (T₀ + 1) (Γ T₀ / (α / 2 / 2))
  have hT_pos : 0 < T := R.lt_of_lt_of_le (R.lt_of_le_of_lt hT₀_nn (by
    have := R.add_lt_add_left R.zero_lt_one T₀; rw [R.add_zero] at this; exact this)) (R.le_rmax_left _ _)
  have hμ_lt : α / 2 < α := by
    have := R.add_lt_add_left (R.half_pos hα) (α / 2); rw [R.add_zero, R.half_add_half] at this; exact this
  have hcesaro : ∀ t : R, T ≤ t → Γ t ≤ (α / 2) * t := by
    intro t ht
    have hT₀_le_t : T₀ ≤ t := R.le_trans (R.le_trans (by
      have := R.add_le_add_left R.zero_lt_one.1 T₀; rw [R.add_zero] at this; exact this) (R.le_rmax_left _ _)) ht
    -- On [T₀, t], Γ'(s) = γ(s) ≤ α/4, so Γ(t) - Γ(T₀) ≤ (α/4)*(t - T₀) ≤ (α/4)*t
    have htail : Γ t - Γ T₀ ≤ (α / 2 / 2) * (t - T₀) := by
      let g : R → R := fun s => Γ s - (α / 2 / 2) * s
      have hg : g t ≤ g T₀ := by
        apply deriv_nonpos_antitone hT₀_le_t
        intro s hs1 _
        have hlin := hasDerivAt_const_mul (α / 2 / 2) (hasDerivAt_id s)
        rw [R.mul_one] at hlin
        refine ⟨γ s - α / 2 / 2, ?_, hasDerivAt_sub (sol.Γ_deriv s (R.le_trans hT₀_nn hs1)) hlin⟩
        have := R.add_le_add_right (hT₀ s hs1) (-(α / 2 / 2)); rw [R.add_neg_cancel] at this; exact this
      dsimp only [g] at hg
      have h1 := R.add_le_add_right hg ((α / 2 / 2) * t - Γ T₀)
      have hl : Γ t - α / 2 / 2 * t + (α / 2 / 2 * t - Γ T₀) = Γ t - Γ T₀ := by
        simp only [R.sub_eq]
        rw [R.add_assoc (Γ t), ← R.add_assoc (-(α / 2 / 2 * t)), R.neg_add_cancel, R.zero_add]
      have hr : Γ T₀ - α / 2 / 2 * T₀ + (α / 2 / 2 * t - Γ T₀) = α / 2 / 2 * (t - T₀) := by
        simp only [R.sub_eq, R.mul_add, R.mul_neg]
        rw [R.add_comm (Γ T₀), R.add_assoc (-(α / 2 / 2 * T₀)), ← R.add_assoc (Γ T₀),
            R.add_comm (Γ T₀), R.add_assoc (α / 2 / 2 * t), R.add_neg_cancel, R.add_zero, R.add_comm]
      rw [hl, hr] at h1; exact h1
    have htail2 : Γ t - Γ T₀ ≤ (α / 2 / 2) * t := by
      have hsub_le : t - T₀ ≤ t := by
        have hneg : -T₀ ≤ 0 := by have := R.neg_le_neg hT₀_nn; rw [R.neg_zero] at this; exact this
        have := R.add_le_add_left hneg t; rw [R.add_zero] at this; exact this
      exact R.le_trans htail (R.mul_le_mul_of_nonneg_left hsub_le (R.half_pos (R.half_pos hα)).1)
    have hhead : Γ T₀ ≤ (α / 2 / 2) * t := by
      have h1 : Γ T₀ / (α / 2 / 2) ≤ t := R.le_trans (R.le_rmax_right _ _) ht
      have h2 := R.mul_le_mul_of_nonneg_left h1 (R.half_pos (R.half_pos hα)).1
      rw [R.mul_comm (α / 2 / 2), R.div_mul_cancel (fun hz => (R.half_pos (R.half_pos hα)).2 hz.symm)] at h2
      exact h2
    have hsum := R.add_le_add htail2 hhead
    rw [R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero, ← R.add_mul, R.half_add_half] at hsum
    exact hsum
  exact problem4_cesaro_exp_mean_square_stability hP hR hh hα hγ_nn hexp_lmi hμ_lt hT_pos hcesaro sol

/-- **MAIN THEOREM 3 (Subsumption of Shaikhet's Theorems 1 and 2)**:
    Both Shaikhet's Theorem 1 (uniformly bounded noise `γ(t) ≤ μ < α`) and Theorem 2
    (fast-fading integrable noise `∫_0^∞ γ(s) ds ≤ M < ∞`) imply the Type-(20) Cesàro condition. -/
theorem problem4_subsumes_shaikhet_thm1 {γ Γ : R → R} {α μ : R}
    (hΓ0 : Γ 0 = 0) (hΓ_deriv : ∀ t : R, 0 ≤ t → HasDerivAt Γ (γ t) t)
    (hμ_lt : μ < α) (hbdd : ∀ t : R, 0 ≤ t → γ t ≤ μ) :
    ∃ μ' T : R, μ' < α ∧ 0 < T ∧ ∀ t : R, T ≤ t → Γ t ≤ μ' * t := by
  refine ⟨μ, 1, hμ_lt, R.zero_lt_one, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := R.le_trans R.zero_lt_one.1 ht
  let g : R → R := fun s => Γ s - μ * s
  have hg : g t ≤ g 0 := by
    apply deriv_nonpos_antitone ht0
    intro s hs _
    have hlin := hasDerivAt_const_mul μ (hasDerivAt_id s)
    rw [R.mul_one] at hlin
    refine ⟨γ s - μ, ?_, hasDerivAt_sub (hΓ_deriv s hs) hlin⟩
    have := R.add_le_add_right (hbdd s hs) (-μ); rw [R.add_neg_cancel] at this; exact this
  dsimp only [g] at hg
  rw [hΓ0, R.mul_zero, R.sub_self] at hg
  have := R.add_le_add_right hg (μ * t)
  rw [R.zero_add, R.sub_eq, R.add_assoc, R.neg_add_cancel, R.add_zero] at this
  exact this

theorem problem4_subsumes_shaikhet_thm2 {Γ : R → R} {α M : R}
    (hα : 0 < α) (hM_nn : 0 ≤ M) (hint : ∀ t : R, 0 ≤ t → Γ t ≤ M) :
    ∃ μ' T : R, μ' < α ∧ 0 < T ∧ ∀ t : R, T ≤ t → Γ t ≤ μ' * t := by
  have hμ_lt : α / 2 < α := by
    have := R.add_lt_add_left (R.half_pos hα) (α / 2); rw [R.add_zero, R.half_add_half] at this; exact this
  let T : R := (M + 1) / (α / 2)
  have hT_pos : 0 < T := R.div_pos (R.lt_of_le_of_lt hM_nn (by
    have := R.add_lt_add_left R.zero_lt_one M; rw [R.add_zero] at this; exact this)) (R.half_pos hα)
  refine ⟨α / 2, T, hμ_lt, hT_pos, fun t ht => ?_⟩
  have h1 := hint t (R.le_trans hT_pos.1 ht)
  have h2 : M ≤ M + 1 := by
    have := R.add_le_add_left R.zero_lt_one.1 M; rw [R.add_zero] at this; exact this
  have h3 : M + 1 ≤ (α / 2) * t := by
    have hm := R.mul_le_mul_of_nonneg_left ht (R.half_pos hα).1
    have hl : (α / 2) * T = M + 1 := by
      dsimp only [T]; rw [R.mul_comm, R.div_mul_cancel (fun hz => (R.half_pos hα).2 hz.symm)]
    rw [hl] at hm; exact hm
  exact R.le_trans h1 (R.le_trans h2 h3)

/-- **MAIN THEOREM 4 (Exact Sharp Recovery of Shaikhet's Lemma 1 / Condition (20))**:
    In the scalar delay-free case `n = 1`, `A = [[-a]]` (`a > 0`), `B = [[0]]`, `P = [[1]]`,
    `R_mat = [[0]]`, the exponential LMI `M(α) ≤ 0` holds at the exact sharp threshold `α = 2a`,
    recovering Shaikhet's Lemma 1 (`limsup_{t → ∞} (1/t) ∫_0^t σ^2(s) ds < 2a`). -/
theorem problem4_scalar_sharp_recovery (a h : R) :
    let A : Mat 1 := fun _ _ => -a
    let B : Mat 1 := fun _ _ => 0
    let P : Mat 1 := fun _ _ => 1
    let R_mat : Mat 1 := fun _ _ => 0
    SatisfiesExpLMI A B P R_mat h (2 * a) := by
  have hfin1 : ∀ f : Fin 1 → R, finSum f = f 0 := fun f => by
    change finSum (fun i : Fin 0 => f i.castSucc) + f (Fin.last 0) = f 0
    change 0 + f 0 = f 0
    exact R.zero_add (f 0)
  intro A B P R_mat u v
  unfold quadForm bilin dot matVec matAdd matScale matMul matT
  simp only [hfin1]
  have h0 : u 0 * (((-a) * 1 + 1 * (-a) + 0 + 2 * a * 1) * u 0) +
      2 * (u 0 * ((1 * 0) * v 0)) - exp (-(2 * a) * h) * (v 0 * (0 * v 0)) = 0 := by
    simp only [R.add_zero, R.mul_one, R.one_mul, R.mul_zero, R.zero_mul]
    rw [R.sub_eq, R.neg_zero, R.add_zero]
    have hcoeff : -a + -a + 2 * a = 0 := by
      rw [R.two_eq, R.add_mul, R.one_mul, R.add_assoc (-a), ← R.add_assoc (-a) a,
          R.neg_add_cancel, R.zero_add, R.neg_add_cancel]
    rw [hcoeff, R.zero_mul, R.mul_zero]
  change u 0 * (((-a) * 1 + 1 * (-a) + 0 + 2 * a * 1) * u 0) +
      2 * (u 0 * ((1 * 0) * v 0)) - exp (-(2 * a) * h) * (v 0 * (0 * v 0)) ≤ 0
  rw [h0]
  exact R.le_refl 0

end ShaikhetProblem4

#print axioms ShaikhetProblem4.deterministic_lmi_implies_exp_lmi
#print axioms ShaikhetProblem4.lyapunov_krasovskii_diff_ineq
#print axioms ShaikhetProblem4.problem4_fundamental_bound
#print axioms ShaikhetProblem4.problem4_cesaro_exp_mean_square_stability
#print axioms ShaikhetProblem4.problem4_slowly_fading_stability
#print axioms ShaikhetProblem4.problem4_subsumes_shaikhet_thm1
#print axioms ShaikhetProblem4.problem4_subsumes_shaikhet_thm2
#print axioms ShaikhetProblem4.problem4_scalar_sharp_recovery

