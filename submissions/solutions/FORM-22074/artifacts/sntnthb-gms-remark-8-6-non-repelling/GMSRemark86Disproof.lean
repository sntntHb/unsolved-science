/-!
# Negative Resolution of Remark 8.6 in Gopalkrishnan–Miller–Shiu (2014)

This standalone Lean 4 file (pure `Init`, zero external imports) formalizes a
complete, zero-axiom-extension counterexample to the open question posed in
Remark 8.6 (`rmk:if_reflections_functorial`) of:

  Manoj Gopalkrishnan, Ezra Miller, and Anne Shiu,
  "A geometric approach to the Global Attractor Conjecture",
  SIAM J. Appl. Dyn. Syst. 13(2), 758–797 (2014), arXiv:1305.5303.

Remark 8.6 states:
  "However, it is not known whether non-origin vertices of [0, ∞]^S are
   repelling for strongly endotactic networks."

We prove that the answer is **NO**: even for the simplest 2-species linear,
reversible, single-linkage-class, deficiency-zero, detailed-balanced,
strongly endotactic chemical reaction network

    0 <-> A <-> B <-> 0

with constant rate constants k_r = 1 (mass-action ODE dx_A/dt = 1 - 2x_A + x_B,
dx_B/dt = 1 + x_A - 2x_B on R_{>0}^2), the non-origin vertex (∞, ∞) of [0, ∞]^2
is NOT repelling in the sense of Definition 4.1 (`d:persistent_permanent`).

Architecture of this file:
1. Exact rationals `Q` (ordered field via quotient of `Int × Nat+`).
2. Exact Cauchy reals `R` (ordered ring + completeness via Cauchy sequences of `Q`).
3. Exponential function `exp : R → R` via power series, with `exp_add`, `exp_pos`,
   `exp_approx`, `hasDerivAt_exp`, and numerical bounds `2 < exp 1 < 3`.
4. Verbatim CRNT definitions from arXiv:1305.5303:
   - Endotactic and strongly endotactic reaction networks (Definition 3.12).
   - Mass-action differential inclusions (Definition 3.21) and trajectories.
   - Product topology on `[0, ∞]^m` and repelling boundary vertices (Definition 4.1).
5. Main Theorem `remark_8_6_counterexample`:
   The reversible triangle `0 <-> A <-> B <-> 0` is reversible, strongly endotactic,
   has full stoichiometric subspace `R^2`, and is NOT repelled by `(∞, ∞)`.
-/

namespace GMSCounterexample

/-! ## Section 1: Exact Rationals `Q` -/

structure QRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def QRep.equiv (a b : QRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRep.equiv_refl (a : QRep) : QRep.equiv a a := rfl

theorem QRep.equiv_symm {a b : QRep} (h : QRep.equiv a b) : QRep.equiv b a := h.symm

theorem QRep.equiv_trans {a b c : QRep} (h1 : QRep.equiv a b) (h2 : QRep.equiv b c) :
    QRep.equiv a c := by
  unfold QRep.equiv at *
  have hb : (b.den : Int) ≠ 0 := by
    have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

def QSetoid : Setoid QRep where
  r := QRep.equiv
  iseqv := ⟨QRep.equiv_refl, QRep.equiv_symm, QRep.equiv_trans⟩

abbrev Q := Quotient QSetoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  Quotient.mk QSetoid ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance : OfNat Q n := ⟨Q.ofNat n⟩

def QRep.add (a b : QRep) : QRep :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRep.neg (a : QRep) : QRep :=
  ⟨-a.num, a.den, a.den_pos⟩

def QRep.mul (a b : QRep) : QRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRep.le (a b : QRep) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def QRep.lt (a b : QRep) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def QRep.abs (a : QRep) : QRep :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

private theorem int_mul_pos_right {x y z : Int} (hz : 0 < z) : x * z ≤ y * z ↔ x ≤ y := by
  constructor
  · intro h
    by_cases hxy : x ≤ y
    · exact hxy
    · exfalso
      have hgt : y < x := Int.lt_of_not_ge hxy
      have hdiff : 0 < x - y := by omega
      have hprod : 0 < (x - y) * z := Int.mul_pos hdiff hz
      have : (x - y) * z = x * z - y * z := Int.sub_mul x y z
      omega
  · intro h
    have hdiff : 0 ≤ y - x := by omega
    have hprod : 0 ≤ (y - x) * z := Int.mul_nonneg hdiff (by omega)
    have : (y - x) * z = y * z - x * z := Int.sub_mul y x z
    omega

private theorem int_mul_pos_right_lt {x y z : Int} (hz : 0 < z) : x * z < y * z ↔ x < y := by
  constructor
  · intro h
    by_cases hxy : x < y
    · exact hxy
    · exfalso
      have hge : y ≤ x := by omega
      have hdiff : 0 ≤ x - y := by omega
      have hprod : 0 ≤ (x - y) * z := Int.mul_nonneg hdiff (by omega)
      have : (x - y) * z = x * z - y * z := Int.sub_mul x y z
      omega
  · intro h
    have hdiff : 0 < y - x := by omega
    have hprod : 0 < (y - x) * z := Int.mul_pos hdiff hz
    have : (y - x) * z = y * z - x * z := Int.sub_mul y x z
    omega

theorem QRep.add_wd {a a' b b' : QRep} (ha : QRep.equiv a a') (hb : QRep.equiv b b') :
    QRep.equiv (QRep.add a b) (QRep.add a' b') := by
  unfold QRep.equiv QRep.add at *
  simp only [Int.natCast_mul]
  calc
    (a.num * ↑b.den + b.num * ↑a.den) * (↑a'.den * ↑b'.den)
        = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) + (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by
          rw [Int.add_mul]
          congr 1
          · simp only [Int.mul_assoc, Int.mul_left_comm]
          · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) + (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := by
          rw [ha, hb]
    _ = (a'.num * ↑b'.den + b'.num * ↑a'.den) * (↑a.den * ↑b.den) := by
          rw [Int.add_mul]
          congr 1
          · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem QRep.neg_wd {a a' : QRep} (ha : QRep.equiv a a') :
    QRep.equiv (QRep.neg a) (QRep.neg a') := by
  unfold QRep.equiv QRep.neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem QRep.mul_wd {a a' b b' : QRep} (ha : QRep.equiv a a') (hb : QRep.equiv b b') :
    QRep.equiv (QRep.mul a b) (QRep.mul a' b') := by
  unfold QRep.equiv QRep.mul at *
  simp only [Int.natCast_mul]
  calc
    a.num * b.num * (↑a'.den * ↑b'.den)
        = (a.num * ↑a'.den) * (b.num * ↑b'.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a'.num * ↑a.den) * (b'.num * ↑b.den) := by rw [ha, hb]
    _ = a'.num * b'.num * (↑a.den * ↑b.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]

theorem QRep.le_wd {a a' b b' : QRep} (ha : QRep.equiv a a') (hb : QRep.equiv b b') :
    QRep.le a b ↔ QRep.le a' b' := by
  unfold QRep.equiv QRep.le at *
  have hpos : (0 : Int) < (a'.den : Int) * (b'.den : Int) :=
    Int.mul_pos (by have := a'.den_pos; omega) (by have := b'.den_pos; omega)
  have hpos2 : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (by have := a.den_pos; omega) (by have := b.den_pos; omega)
  have h1 : a.num * ↑b.den * (↑a'.den * ↑b'.den) = a'.num * ↑b'.den * (↑a.den * ↑b.den) := by
    calc a.num * ↑b.den * (↑a'.den * ↑b'.den)
        = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) := by rw [ha]
      _ = a'.num * ↑b'.den * (↑a.den * ↑b.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : b.num * ↑a.den * (↑a'.den * ↑b'.den) = b'.num * ↑a'.den * (↑a.den * ↑b.den) := by
    calc b.num * ↑a.den * (↑a'.den * ↑b'.den)
        = (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := by rw [hb]
      _ = b'.num * ↑a'.den * (↑a.den * ↑b.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [← int_mul_pos_right hpos, h1, h2, int_mul_pos_right hpos2]

theorem QRep.lt_wd {a a' b b' : QRep} (ha : QRep.equiv a a') (hb : QRep.equiv b b') :
    QRep.lt a b ↔ QRep.lt a' b' := by
  unfold QRep.equiv QRep.lt at *
  have hpos : (0 : Int) < (a'.den : Int) * (b'.den : Int) :=
    Int.mul_pos (by have := a'.den_pos; omega) (by have := b'.den_pos; omega)
  have hpos2 : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (by have := a.den_pos; omega) (by have := b.den_pos; omega)
  have h1 : a.num * ↑b.den * (↑a'.den * ↑b'.den) = a'.num * ↑b'.den * (↑a.den * ↑b.den) := by
    calc a.num * ↑b.den * (↑a'.den * ↑b'.den)
        = (a.num * ↑a'.den) * (↑b.den * ↑b'.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (a'.num * ↑a.den) * (↑b.den * ↑b'.den) := by rw [ha]
      _ = a'.num * ↑b'.den * (↑a.den * ↑b.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : b.num * ↑a.den * (↑a'.den * ↑b'.den) = b'.num * ↑a'.den * (↑a.den * ↑b.den) := by
    calc b.num * ↑a.den * (↑a'.den * ↑b'.den)
        = (b.num * ↑b'.den) * (↑a.den * ↑a'.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b'.num * ↑b.den) * (↑a.den * ↑a'.den) := by rw [hb]
      _ = b'.num * ↑a'.den * (↑a.den * ↑b.den) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [← int_mul_pos_right_lt hpos, h1, h2, int_mul_pos_right_lt hpos2]

theorem QRep.abs_wd {a a' : QRep} (ha : QRep.equiv a a') :
    QRep.equiv (QRep.abs a) (QRep.abs a') := by
  unfold QRep.equiv QRep.abs at *
  dsimp only
  have hnat : (a.num * ↑a'.den).natAbs = (a'.num * ↑a.den).natAbs := congrArg Int.natAbs ha
  rw [Int.natAbs_mul, Int.natAbs_mul] at hnat
  have hd1 : (↑a.den : Int).natAbs = a.den := Int.natAbs_natCast a.den
  have hd2 : (↑a'.den : Int).natAbs = a'.den := Int.natAbs_natCast a'.den
  rw [hd1, hd2] at hnat
  have hcast : ((a.num.natAbs * a'.den : Nat) : Int) = ((a'.num.natAbs * a.den : Nat) : Int) :=
    congrArg Nat.cast hnat
  simpa only [Int.natCast_mul] using hcast

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (QRep.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRep.add_wd ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (QRep.neg a))
    (fun _ _ ha => Quotient.sound (QRep.neg_wd ha))

def Q.sub (a b : Q) : Q := Q.add a (Q.neg b)

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk QSetoid (QRep.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRep.mul_wd ha hb))

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ QRep.le (fun _ _ _ _ ha hb => propext (QRep.le_wd ha hb))

def Q.lt : Q → Q → Prop :=
  Quotient.lift₂ QRep.lt (fun _ _ _ _ ha hb => propext (QRep.lt_wd ha hb))

def Q.abs : Q → Q :=
  Quotient.lift (fun a => Quotient.mk QSetoid (QRep.abs a))
    (fun _ _ ha => Quotient.sound (QRep.abs_wd ha))

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨Q.sub⟩
instance : Mul Q := ⟨Q.mul⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

def Q.invPos (a : Q) (_h : (0 : Q) < a) : Q :=
  Quotient.lift (fun r =>
    if hr : 0 < r.num then Q.mk (r.den : Int) r.num.natAbs (by omega) else 0)
    (fun r s hrs => by
      change QRep.equiv r s at hrs
      unfold QRep.equiv at hrs
      have hpos_iff : 0 < r.num ↔ 0 < s.num := by
        have hr_den : (0 : Int) < r.den := by have := r.den_pos; omega
        have hs_den : (0 : Int) < s.den := by have := s.den_pos; omega
        constructor
        · intro hrn
          have h1 : 0 < r.num * ↑s.den := Int.mul_pos hrn hs_den
          rw [hrs] at h1
          by_cases hsn : 0 < s.num
          · exact hsn
          · have : s.num * ↑r.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
            omega
        · intro hsn
          have h1 : 0 < s.num * ↑r.den := Int.mul_pos hsn hr_den
          rw [← hrs] at h1
          by_cases hrn : 0 < r.num
          · exact hrn
          · have : r.num * ↑s.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
            omega
      by_cases hr : 0 < r.num
      · have hs : 0 < s.num := hpos_iff.mp hr
        simp only [dite_eq_left, hr, hs]
        apply Quotient.sound
        change (r.den : Int) * (s.num.natAbs : Int) = (s.den : Int) * (r.num.natAbs : Int)
        have hr' : (r.num.natAbs : Int) = r.num := by omega
        have hs' : (s.num.natAbs : Int) = s.num := by omega
        rw [hr', hs', Int.mul_comm (r.den : Int), Int.mul_comm (s.den : Int), ← hrs]
      · have hs : ¬ 0 < s.num := fun h => hr (hpos_iff.mpr h)
        simp only [hr, hs, dite_false]) a

/-! ### Basic Ring and Order Properties of `Q` -/

theorem Q.add_comm (a b : Q) : a + b = b + a :=
  Quotient.ind₂ (fun x y => Quotient.sound (by
    change (x.num * ↑y.den + y.num * ↑x.den) * ↑(y.den * x.den) =
           (y.num * ↑x.den + x.num * ↑y.den) * ↑(x.den * y.den)
    rw [Int.add_comm (x.num * ↑y.den), Nat.mul_comm y.den x.den])) a b

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  change ((x.num * ↑y.den + y.num * ↑x.den) * ↑z.den + z.num * ↑(x.den * y.den)) *
         ↑(x.den * (y.den * z.den)) =
         (x.num * ↑(y.den * z.den) + (y.num * ↑z.den + z.num * ↑y.den) * ↑x.den) *
         ↑(x.den * y.den * z.den)
  rw [Nat.mul_assoc]
  congr 1
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  rw [Int.add_assoc, Int.mul_comm (x.den : Int) (z.den : Int), Int.mul_comm (x.den : Int) (y.den : Int)]

theorem Q.zero_add (a : Q) : (0 : Q) + a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (0 * ↑x.den + x.num * ↑(1 : Nat)) * ↑x.den = x.num * ↑(1 * x.den)
  simp only [Int.zero_mul, Int.zero_add, Int.natCast_one, Int.mul_one, Nat.one_mul]

theorem Q.add_zero (a : Q) : a + (0 : Q) = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_neg_cancel (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (x.num * ↑x.den + (-x.num) * ↑x.den) * ↑(1 : Nat) = 0 * ↑(x.den * x.den)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem Q.neg_add_cancel (a : Q) : (-a) + a = 0 := by rw [Q.add_comm, Q.add_neg_cancel]

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem Q.mul_comm (a b : Q) : a * b = b * a :=
  Quotient.ind₂ (fun x y => Quotient.sound (by
    change (x.num * y.num) * ↑(y.den * x.den) = (y.num * x.num) * ↑(x.den * y.den)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den])) a b

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  change (x.num * y.num * z.num) * ↑(x.den * (y.den * z.den)) =
         (x.num * (y.num * z.num)) * ↑(x.den * y.den * z.den)
  rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc]

theorem Q.one_mul (a : Q) : (1 : Q) * a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (1 * x.num) * ↑x.den = x.num * ↑(1 * x.den)
  rw [Int.one_mul, Nat.one_mul]

theorem Q.mul_one (a : Q) : a * (1 : Q) = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.zero_mul (a : Q) : (0 : Q) * a = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (0 * x.num) * ↑(1 : Nat) = 0 * ↑(1 * x.den)
  simp only [Int.zero_mul]

theorem Q.mul_zero (a : Q) : a * (0 : Q) = 0 := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.mul_add (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  change (x.num * (y.num * ↑z.den + z.num * ↑y.den)) * ↑(x.den * y.den * (x.den * z.den)) =
         (x.num * y.num * ↑(x.den * z.den) + x.num * z.num * ↑(x.den * y.den)) *
         ↑(x.den * (y.den * z.den))
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  congr 1 <;> simp only [Int.mul_assoc, Int.mul_left_comm]

theorem Q.add_mul (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.mul_add, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (-(-x.num)) * ↑x.den = x.num * ↑x.den
  rw [Int.neg_neg]

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) :=
  Quotient.ind₂ (fun x y => Quotient.sound (by
    change (x.num * (-y.num)) * ↑(x.den * y.den) = (-(x.num * y.num)) * ↑(x.den * y.den)
    rw [Int.mul_neg])) a b

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  rw [Q.mul_comm, Q.mul_neg, Q.mul_comm]

theorem Q.neg_add (a b : Q) : -(a + b) = (-a) + (-b) :=
  Quotient.ind₂ (fun x y => Quotient.sound (by
    change (-(x.num * ↑y.den + y.num * ↑x.den)) * ↑(x.den * y.den) =
           ((-x.num) * ↑y.den + (-y.num) * ↑x.den) * ↑(x.den * y.den)
    rw [Int.neg_add, Int.neg_mul, Int.neg_mul])) a b

theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_cancel a

theorem Q.invPos_mul (a : Q) (ha : (0 : Q) < a) : Q.invPos a ha * a = 1 := by
  induction a using Quotient.ind with
  | _ x =>
    have hxn : 0 < x.num := by
      change (0 : Int) * ↑x.den < x.num * ↑(1 : Nat) at ha
      omega
    change (if h : 0 < x.num then Q.mk (↑x.den) x.num.natAbs (by omega) else 0) *
      Quotient.mk QSetoid x = 1
    simp only [hxn, dite_true]
    apply Quotient.sound
    change (↑x.den * x.num) * ↑(1 : Nat) = 1 * ↑(x.num.natAbs * x.den)
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul]
    have hna : (x.num.natAbs : Int) = x.num := by omega
    rw [hna, Int.mul_comm]

theorem Q.invPos_pos (a : Q) (ha : (0 : Q) < a) : (0 : Q) < Q.invPos a ha := by
  induction a using Quotient.ind with
  | _ x =>
    have hxn : 0 < x.num := by
      change (0 : Int) * ↑x.den < x.num * ↑(1 : Nat) at ha
      omega
    change (0 : Q) < (if h : 0 < x.num then Q.mk (↑x.den) x.num.natAbs (by omega) else 0)
    simp only [hxn, dite_true]
    change (0 : Int) * ↑x.num.natAbs < ↑x.den * ↑(1 : Nat)
    have := x.den_pos
    omega

theorem Q.le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ x =>
  exact Int.le_refl _

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change x.num * ↑y.den ≤ y.num * ↑x.den at h1
  change y.num * ↑z.den ≤ z.num * ↑y.den at h2
  change x.num * ↑z.den ≤ z.num * ↑x.den
  have hy : (0 : Int) < y.den := by have := y.den_pos; omega
  have hz : (0 : Int) < z.den := by have := z.den_pos; omega
  have hx : (0 : Int) < x.den := by have := x.den_pos; omega
  rw [← int_mul_pos_right hy]
  have h1' : x.num * ↑y.den * ↑z.den ≤ y.num * ↑x.den * ↑z.den := (int_mul_pos_right hz).mpr h1
  have h2' : y.num * ↑z.den * ↑x.den ≤ z.num * ↑y.den * ↑x.den := (int_mul_pos_right hx).mpr h2
  have e1 : x.num * ↑z.den * ↑y.den = x.num * ↑y.den * ↑z.den := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e2 : y.num * ↑x.den * ↑z.den = y.num * ↑z.den * ↑x.den := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have e3 : z.num * ↑x.den * ↑y.den = z.num * ↑y.den * ↑x.den := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem Q.le_antisymm {a b : Q} : a ≤ b → b ≤ a → a = b :=
  Quotient.ind₂ (fun x y h1 h2 => Quotient.sound (by
    change x.num * ↑y.den ≤ y.num * ↑x.den at h1
    change y.num * ↑x.den ≤ x.num * ↑y.den at h2
    change x.num * ↑y.den = y.num * ↑x.den
    omega)) a b

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.ind₂ (fun x y => by
    change x.num * ↑y.den ≤ y.num * ↑x.den ∨ y.num * ↑x.den ≤ x.num * ↑y.den
    omega) a b

theorem Q.lt_iff_le_not_le (a b : Q) : a < b ↔ a ≤ b ∧ ¬ b ≤ a :=
  Quotient.ind₂ (fun x y => by
    change x.num * ↑y.den < y.num * ↑x.den ↔
      x.num * ↑y.den ≤ y.num * ↑x.den ∧ ¬ y.num * ↑x.den ≤ x.num * ↑y.den
    omega) a b

theorem Q.not_lt {a b : Q} : ¬ a < b ↔ b ≤ a :=
  Quotient.ind₂ (fun x y => by
    change ¬ x.num * ↑y.den < y.num * ↑x.den ↔ y.num * ↑x.den ≤ x.num * ↑y.den
    omega) a b

theorem Q.not_le {a b : Q} : ¬ a ≤ b ↔ b < a :=
  Quotient.ind₂ (fun x y => by
    change ¬ x.num * ↑y.den ≤ y.num * ↑x.den ↔ y.num * ↑x.den < x.num * ↑y.den
    omega) a b

theorem Q.le_of_lt {a b : Q} (h : a < b) : a ≤ b := ((Q.lt_iff_le_not_le a b).mp h).1

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Q.lt_iff_le_not_le] at h1 ⊢
  exact ⟨Q.le_trans h1.1 h2, fun hca => h1.2 (Q.le_trans h2 hca)⟩

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Q.lt_iff_le_not_le] at h2 ⊢
  exact ⟨Q.le_trans h1 h2.1, fun hca => h2.2 (Q.le_trans hca h1)⟩

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  Q.lt_of_lt_of_le h1 (Q.le_of_lt h2)

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change x.num * ↑y.den ≤ y.num * ↑x.den at h
  change (x.num * ↑z.den + z.num * ↑x.den) * ↑(y.den * z.den) ≤
         (y.num * ↑z.den + z.num * ↑y.den) * ↑(x.den * z.den)
  simp only [Int.natCast_mul, Int.add_mul]
  have hpos : (0 : Int) < ↑z.den * ↑z.den :=
    Int.mul_pos (by have := z.den_pos; omega) (by have := z.den_pos; omega)
  have h1 : x.num * ↑y.den * (↑z.den * ↑z.den) ≤ y.num * ↑x.den * (↑z.den * ↑z.den) :=
    (int_mul_pos_right hpos).mpr h
  have e1 : x.num * ↑z.den * (↑y.den * ↑z.den) = x.num * ↑y.den * (↑z.den * ↑z.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e2 : y.num * ↑z.den * (↑x.den * ↑z.den) = y.num * ↑x.den * (↑z.den * ↑z.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have e3 : z.num * ↑x.den * (↑y.den * ↑z.den) = z.num * ↑y.den * (↑x.den * ↑z.den) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  omega

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' := Q.add_le_add_right h1 c
  have h2' := Q.add_le_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at h2'
  exact Q.le_trans h1' h2'

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [Q.lt_iff_le_not_le] at h ⊢
  refine ⟨Q.add_le_add_right h.1 c, fun hle => h.2 ?_⟩
  have := Q.add_le_add_right hle (-c)
  rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
  exact this

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h1' := Q.add_lt_add_right h1 c
  have h2' := Q.add_lt_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at h2'
  exact Q.lt_trans h1' h2'

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have := Q.add_le_add_right h ((-a) + (-b))
  have hl : a + ((-a) + (-b)) = -b := by
    rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  have hr : b + ((-a) + (-b)) = -a := by
    rw [Q.add_comm (-a) (-b), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  rw [hl, hr] at this
  exact this

theorem Q.mul_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change (0 : Int) * ↑x.den ≤ x.num * ↑(1 : Nat) at ha
  change (0 : Int) * ↑y.den ≤ y.num * ↑(1 : Nat) at hb
  change (0 : Int) * ↑(x.den * y.den) ≤ x.num * y.num * ↑(1 : Nat)
  have hxn : 0 ≤ x.num := by omega
  have hyn : 0 ≤ y.num := by omega
  have := Int.mul_nonneg hxn hyn
  omega

theorem Q.mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change (0 : Int) * ↑x.den < x.num * ↑(1 : Nat) at ha
  change (0 : Int) * ↑y.den < y.num * ↑(1 : Nat) at hb
  change (0 : Int) * ↑(x.den * y.den) < x.num * y.num * ↑(1 : Nat)
  have hxn : 0 < x.num := by omega
  have hyn : 0 < y.num := by omega
  have := Int.mul_pos hxn hyn
  omega

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (hc : (0 : Q) ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  have hdiff : (0 : Q) ≤ b - a := by
    have := Q.add_le_add_right h (-a)
    rw [Q.add_neg_cancel] at this
    exact this
  have hp : (0 : Q) ≤ c * (b - a) := Q.mul_nonneg hc hdiff
  have hadd := Q.add_le_add_right hp (c * a)
  rw [Q.zero_add, Q.sub_eq_add_neg, Q.mul_add, Q.mul_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at hadd
  exact hadd

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (hc : (0 : Q) ≤ c) (h : a ≤ b) :
    a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]
  exact Q.mul_le_mul_of_nonneg_left hc h

theorem Q.mul_lt_mul_of_pos_left {a b c : Q} (hc : (0 : Q) < c) (h : a < b) :
    c * a < c * b := by
  have hdiff : (0 : Q) < b - a := by
    have := Q.add_lt_add_right h (-a)
    rw [Q.add_neg_cancel] at this
    exact this
  have hp : (0 : Q) < c * (b - a) := Q.mul_pos hc hdiff
  have hadd := Q.add_lt_add_right hp (c * a)
  rw [Q.zero_add, Q.sub_eq_add_neg, Q.mul_add, Q.mul_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at hadd
  exact hadd

theorem Q.abs_nonneg (a : Q) : (0 : Q) ≤ Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  change (0 : Int) * ↑x.den ≤ ↑x.num.natAbs * ↑(1 : Nat)
  omega

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (↑((-x.num).natAbs) : Int) * ↑x.den = ↑x.num.natAbs * ↑x.den
  rw [Int.natAbs_neg]

theorem Q.le_abs_self (a : Q) : a ≤ Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  change x.num * ↑x.den ≤ ↑x.num.natAbs * ↑x.den
  have hd : (0 : Int) < x.den := by have := x.den_pos; omega
  exact (int_mul_pos_right hd).mpr (by omega)

theorem Q.neg_le_abs_self (a : Q) : -a ≤ Q.abs a := by
  rw [← Q.abs_neg a]; exact Q.le_abs_self (-a)

theorem Q.abs_le {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b :=
  Quotient.ind₂ (fun x y => by
    change ↑x.num.natAbs * ↑y.den ≤ y.num * ↑x.den ↔
      (-y.num) * ↑x.den ≤ x.num * ↑y.den ∧ x.num * ↑y.den ≤ y.num * ↑x.den
    have hy : (0 : Int) < y.den := by have := y.den_pos; omega
    by_cases hxn : 0 ≤ x.num
    · have ha : (x.num.natAbs : Int) = x.num := by omega
      rw [ha, Int.neg_mul]
      have h0 : 0 ≤ x.num * ↑y.den := Int.mul_nonneg hxn (by omega)
      omega
    · have ha : (x.num.natAbs : Int) = -x.num := by omega
      rw [ha, Int.neg_mul, Int.neg_mul]
      have h0 : x.num * ↑y.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega) a b

theorem Q.abs_lt {a b : Q} : Q.abs a < b ↔ -b < a ∧ a < b :=
  Quotient.ind₂ (fun x y => by
    change ↑x.num.natAbs * ↑y.den < y.num * ↑x.den ↔
      (-y.num) * ↑x.den < x.num * ↑y.den ∧ x.num * ↑y.den < y.num * ↑x.den
    have hy : (0 : Int) < y.den := by have := y.den_pos; omega
    by_cases hxn : 0 ≤ x.num
    · have ha : (x.num.natAbs : Int) = x.num := by omega
      rw [ha, Int.neg_mul]
      have h0 : 0 ≤ x.num * ↑y.den := Int.mul_nonneg hxn (by omega)
      omega
    · have ha : (x.num.natAbs : Int) = -x.num := by omega
      rw [ha, Int.neg_mul, Int.neg_mul]
      have h0 : x.num * ↑y.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega) a b

theorem Q.abs_add (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  rw [Q.abs_le]
  constructor
  · rw [Q.neg_add]
    have h1 : -Q.abs a ≤ a := by
      have := Q.neg_le_neg (Q.neg_le_abs_self a)
      rwa [Q.neg_neg] at this
    have h2 : -Q.abs b ≤ b := by
      have := Q.neg_le_neg (Q.neg_le_abs_self b)
      rwa [Q.neg_neg] at this
    exact Q.add_le_add h1 h2
  · exact Q.add_le_add (Q.le_abs_self a) (Q.le_abs_self b)

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  change (↑((x.num * y.num).natAbs) : Int) * ↑(x.den * y.den) =
         (↑x.num.natAbs * ↑y.num.natAbs) * ↑(x.den * y.den)
  rw [Int.natAbs_mul, Int.natCast_mul]

theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  rw [← Q.abs_neg (a - b)]
  congr 1
  rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm, Q.sub_eq_add_neg]

theorem Q.abs_of_nonneg {a : Q} (h : (0 : Q) ≤ a) : Q.abs a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change (0 : Int) * ↑x.den ≤ x.num * ↑(1 : Nat) at h
  change (↑x.num.natAbs : Int) * ↑x.den = x.num * ↑x.den
  have : (x.num.natAbs : Int) = x.num := by omega
  rw [this]

theorem Q.half_pos {ε : Q} (h : (0 : Q) < ε) :
    ∃ δ : Q, (0 : Q) < δ ∧ δ + δ = ε := by
  refine ⟨Q.mk 1 2 (by omega) * ε, Q.mul_pos (by change (0 : Int) * 2 < 1 * 1; omega) h, ?_⟩
  rw [← Q.add_mul]
  have h1 : Q.mk 1 2 (by omega) + Q.mk 1 2 (by omega) = 1 :=
    Quotient.sound (by change ((1 : Int) * 2 + 1 * 2) * 1 = 1 * ↑(2 * 2); omega)
  rw [h1, Q.one_mul]

theorem Q.exists_nat_gt (a : Q) : ∃ n : Nat, a < Q.ofNat n := by
  induction a using Quotient.ind with | _ x =>
  refine ⟨x.num.natAbs + 1, ?_⟩
  change x.num * ↑(1 : Nat) < ↑(x.num.natAbs + 1) * ↑x.den
  have hd : 1 ≤ x.den := x.den_pos
  have h1 : x.num < ↑(x.num.natAbs + 1) := by omega
  have h2 : (↑(x.num.natAbs + 1) : Int) * 1 ≤ ↑(x.num.natAbs + 1) * ↑x.den :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem Q.exists_inv_nat_lt {ε : Q} (hε : (0 : Q) < ε) :
    ∃ n : Nat, Q.mk 1 (n + 1) (by omega) < ε := by
  obtain ⟨n, hn⟩ := Q.exists_nat_gt (Q.invPos ε hε)
  refine ⟨n, ?_⟩
  have h1 : (0 : Q) < Q.mk 1 (n + 1) (by omega) := by
    change (0 : Int) * ↑(n + 1) < 1 * 1; omega
  have h2 : Q.invPos ε hε < Q.ofNat (n + 1) := by
    have hlt : Q.ofNat n < Q.ofNat (n + 1) := by
      change (n : Int) * 1 < ↑(n + 1) * 1; omega
    exact Q.lt_trans hn hlt
  have h3 := Q.mul_lt_mul_of_pos_left hε h2
  rw [Q.mul_comm ε (Q.invPos ε hε), Q.invPos_mul ε hε] at h3
  have h4 := Q.mul_lt_mul_of_pos_left h1 h3
  rw [Q.mul_one, Q.mul_comm ε (Q.ofNat (n + 1)), ← Q.mul_assoc] at h4
  have h5 : Q.mk 1 (n + 1) (by omega) * Q.ofNat (n + 1) = 1 :=
    Quotient.sound (by
      change (1 * ↑(n + 1) : Int) * 1 = 1 * ↑((n + 1) * 1)
      omega)
  rwa [h5, Q.one_mul] at h4

theorem Q.ofNat_add (m n : Nat) : Q.ofNat (m + n) = Q.ofNat m + Q.ofNat n :=
  Quotient.sound (by
    change (↑(m + n) : Int) * ↑(1 * 1) = (↑m * 1 + ↑n * 1) * 1
    omega)

theorem Q.ofNat_mul (m n : Nat) : Q.ofNat (m * n) = Q.ofNat m * Q.ofNat n :=
  Quotient.sound (by
    change (↑(m * n) : Int) * ↑(1 * 1) = (↑m * ↑n) * 1
    simp only [Int.mul_one, Int.natCast_mul])

theorem Q.ofNat_le_ofNat {m n : Nat} : Q.ofNat m ≤ Q.ofNat n ↔ m ≤ n := by
  change (m : Int) * 1 ≤ (n : Int) * 1 ↔ m ≤ n
  omega

theorem Q.ofNat_lt_ofNat {m n : Nat} : Q.ofNat m < Q.ofNat n ↔ m < n := by
  change (m : Int) * 1 < (n : Int) * 1 ↔ m < n
  omega

theorem Q.mk_le_mk_of_den {d1 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2) (h : d1 ≤ d2) :
    Q.mk 1 d2 hd2 ≤ Q.mk 1 d1 hd1 := by
  change (1 : Int) * ↑d1 ≤ (1 : Int) * ↑d2
  omega

theorem Q.mk_pos (n : Int) (d : Nat) (hn : 0 < n) (hd : 0 < d) : (0 : Q) < Q.mk n d hd := by
  change (0 : Int) * ↑d < n * 1
  omega

theorem Q.sub_add_cancel (a b : Q) : (a - b) + b = a := by
  rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]

theorem Q.add_sub_cancel (a b : Q) : (a + b) - b = a := by
  rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]

theorem Q.max_exists (a b : Q) : ∃ m : Q, a ≤ m ∧ b ≤ m := by
  rcases Q.le_total a b with h | h
  · exact ⟨b, h, Q.le_refl b⟩
  · exact ⟨a, Q.le_refl a, h⟩

theorem Q.min_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) :
    ∃ m : Q, (0 : Q) < m ∧ m ≤ a ∧ m ≤ b := by
  rcases Q.le_total a b with h | h
  · exact ⟨a, ha, Q.le_refl a, h⟩
  · exact ⟨b, hb, h, Q.le_refl b⟩

/-! ## Section 2: Exact Cauchy Reals `R` -/

structure CauSeq where
  seq : Nat → Q
  isCauchy : ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ m n : Nat,
    N ≤ m → N ≤ n → Q.abs (seq m - seq n) < ε

def CauSeq.equiv (a b : CauSeq) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem CauSeq.equiv_refl (a : CauSeq) : CauSeq.equiv a a := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self]
  have h0 : Q.abs (0 : Q) = 0 := Q.abs_of_nonneg (Q.le_refl 0)
  rw [h0]; exact hε

theorem CauSeq.equiv_symm {a b : CauSeq} (h : CauSeq.equiv a b) : CauSeq.equiv b a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Q.abs_sub_comm]; exact hN n hn

theorem CauSeq.equiv_trans {a b c : CauSeq} (h1 : CauSeq.equiv a b) (h2 : CauSeq.equiv b c) :
    CauSeq.equiv a c := by
  intro ε hε
  obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
  obtain ⟨N1, hN1⟩ := h1 δ hδ
  obtain ⟨N2, hN2⟩ := h2 δ hδ
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1' := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have htri : Q.abs (a.seq n - c.seq n) ≤ Q.abs (a.seq n - b.seq n) + Q.abs (b.seq n - c.seq n) := by
    have heq : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
          ← Q.add_assoc (-b.seq n), Q.neg_add_cancel, Q.zero_add]
    rw [heq]; exact Q.abs_add _ _
  have hlt : Q.abs (a.seq n - b.seq n) + Q.abs (b.seq n - c.seq n) < ε := by
    rw [← hδ2]; exact Q.add_lt_add h1' h2'
  exact Q.lt_of_le_of_lt htri hlt

def RSetoid : Setoid CauSeq where
  r := CauSeq.equiv
  iseqv := ⟨CauSeq.equiv_refl, CauSeq.equiv_symm, CauSeq.equiv_trans⟩

abbrev R := Quotient RSetoid

theorem CauSeq.bounded (a : CauSeq) : ∃ B : Q, (0 : Q) < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  have h1pos : (0 : Q) < 1 := by change (0 : Int) * 1 < 1 * 1; omega
  obtain ⟨N, hN⟩ := a.isCauchy 1 h1pos
  -- Bound the first N terms by induction
  have hfin : ∀ k : Nat, ∃ M : Q, (0 : Q) < M ∧ ∀ n : Nat, n ≤ k → Q.abs (a.seq n) ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨Q.abs (a.seq 0) + 1, Q.lt_of_le_of_lt (Q.abs_nonneg _) (by
        have := Q.add_lt_add_right h1pos (Q.abs (a.seq 0))
        rw [Q.zero_add, Q.add_comm] at this; exact this), fun n hn => ?_⟩
      have : n = 0 := by omega
      subst this
      have := Q.add_le_add_right (Q.le_of_lt h1pos) (Q.abs (a.seq 0))
      rw [Q.zero_add, Q.add_comm] at this; exact this
    | succ k ih =>
      obtain ⟨M, hMpos, hM⟩ := ih
      obtain ⟨B, hB1, hB2⟩ := Q.max_exists M (Q.abs (a.seq (k + 1)))
      refine ⟨B, Q.lt_of_lt_of_le hMpos hB1, fun n hn => ?_⟩
      by_cases hnk : n ≤ k
      · exact Q.le_trans (hM n hnk) hB1
      · have : n = k + 1 := by omega
        subst this; exact hB2
  obtain ⟨M, hMpos, hM⟩ := hfin N
  refine ⟨M + 1, Q.lt_trans hMpos (by
    have := Q.add_lt_add_right h1pos M
    rw [Q.zero_add, Q.add_comm] at this; exact this), fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hM n hn) (by
      have := Q.add_le_add_right (Q.le_of_lt h1pos) M
      rw [Q.zero_add, Q.add_comm] at this; exact this)
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    have htri : Q.abs (a.seq n) ≤ Q.abs (a.seq n - a.seq N) + Q.abs (a.seq N) := by
      have heq : a.seq n = (a.seq n - a.seq N) + a.seq N := (Q.sub_add_cancel _ _).symm
      conv => lhs; rw [heq]
      exact Q.abs_add _ _
    have hle1 : Q.abs (a.seq n - a.seq N) ≤ 1 := Q.le_of_lt hdiff
    have hle2 : Q.abs (a.seq N) ≤ M := hM N (Nat.le_refl N)
    have := Q.add_le_add hle1 hle2
    rw [Q.add_comm 1 M] at this
    exact Q.le_trans htri this

def CauSeq.const (q : Q) : CauSeq where
  seq := fun _ => q
  isCauchy := fun ε hε => ⟨0, fun _ _ _ _ => by
    rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩

def R.ofQ (q : Q) : R := Quotient.mk RSetoid (CauSeq.const q)
def R.ofNat (n : Nat) : R := R.ofQ (Q.ofNat n)
instance : OfNat R n := ⟨R.ofNat n⟩

def CauSeq.add (a b : CauSeq) : CauSeq where
  seq := fun n => a.seq n + b.seq n
  isCauchy := fun ε hε => by
    obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
    obtain ⟨N1, hN1⟩ := a.isCauchy δ hδ
    obtain ⟨N2, hN2⟩ := b.isCauchy δ hδ
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have ha := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      rw [Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [heq, ← hδ2]
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) (Q.add_lt_add ha hb)

def CauSeq.neg (a : CauSeq) : CauSeq where
  seq := fun n => -a.seq n
  isCauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : (-a.seq m) - (-a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn

def CauSeq.mul (a b : CauSeq) : CauSeq where
  seq := fun n => a.seq n * b.seq n
  isCauchy := fun ε hε => by
    obtain ⟨Ba, hBa, hBa_le⟩ := a.bounded
    obtain ⟨Bb, hBb, hBb_le⟩ := b.bounded
    obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
    have hεa : (0 : Q) < δ * Q.invPos Bb hBb := Q.mul_pos hδ (Q.invPos_pos Bb hBb)
    have hεb : (0 : Q) < δ * Q.invPos Ba hBa := Q.mul_pos hδ (Q.invPos_pos Ba hBa)
    obtain ⟨N1, hN1⟩ := a.isCauchy _ hεa
    obtain ⟨N2, hN2⟩ := b.isCauchy _ hεb
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have ha := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hb := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      symm
      rw [Q.sub_eq_add_neg, Q.add_mul, Q.neg_mul, Q.sub_eq_add_neg, Q.mul_add, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)), Q.neg_add_cancel, Q.zero_add,
          Q.sub_eq_add_neg]
    rw [heq]
    have h1 : Q.abs ((a.seq m - a.seq n) * b.seq m) < δ := by
      rw [Q.abs_mul]
      have hle := Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg (a.seq m - a.seq n)) (hBb_le m)
      have hlt := Q.mul_lt_mul_of_pos_left hBb ha
      rw [Q.mul_comm Bb (Q.abs _), Q.mul_comm Bb (δ * _), Q.mul_assoc,
          Q.invPos_mul Bb hBb, Q.mul_one] at hlt
      exact Q.lt_of_le_of_lt hle hlt
    have h2 : Q.abs (a.seq n * (b.seq m - b.seq n)) < δ := by
      rw [Q.abs_mul]
      have hle := Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg (b.seq m - b.seq n)) (hBa_le n)
      have hlt := Q.mul_lt_mul_of_pos_left hBa hb
      rw [Q.mul_comm Ba (δ * _), Q.mul_assoc,
          Q.invPos_mul Ba hBa, Q.mul_one] at hlt
      exact Q.lt_of_le_of_lt hle hlt
    rw [← hδ2]
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) (Q.add_lt_add h1 h2)

def CauSeq.abs (a : CauSeq) : CauSeq where
  seq := fun n => Q.abs (a.seq n)
  isCauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have h1 : Q.abs (a.seq m) - Q.abs (a.seq n) ≤ Q.abs (a.seq m - a.seq n) := by
      have htri : Q.abs (a.seq m) ≤ Q.abs (a.seq m - a.seq n) + Q.abs (a.seq n) := by
        have heq : a.seq m = (a.seq m - a.seq n) + a.seq n := (Q.sub_add_cancel _ _).symm
        conv => lhs; rw [heq]
        exact Q.abs_add _ _
      have := Q.add_le_add_right htri (-Q.abs (a.seq n))
      rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
    have h2 : -(Q.abs (a.seq m - a.seq n)) ≤ Q.abs (a.seq m) - Q.abs (a.seq n) := by
      have htri : Q.abs (a.seq n) ≤ Q.abs (a.seq n - a.seq m) + Q.abs (a.seq m) := by
        have heq : a.seq n = (a.seq n - a.seq m) + a.seq m := (Q.sub_add_cancel _ _).symm
        conv => lhs; rw [heq]
        exact Q.abs_add _ _
      rw [Q.abs_sub_comm] at htri
      have := Q.add_le_add_right htri (-Q.abs (a.seq m - a.seq n) + -Q.abs (a.seq n))
      have hl : Q.abs (a.seq n) + (-Q.abs (a.seq m - a.seq n) + -Q.abs (a.seq n)) =
          -Q.abs (a.seq m - a.seq n) := by
        rw [Q.add_comm (-Q.abs (a.seq m - a.seq n)), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have hr : (Q.abs (a.seq m - a.seq n) + Q.abs (a.seq m)) +
          (-Q.abs (a.seq m - a.seq n) + -Q.abs (a.seq n)) = Q.abs (a.seq m) - Q.abs (a.seq n) := by
        rw [Q.add_assoc, ← Q.add_assoc (Q.abs (a.seq m)), Q.add_comm (Q.abs (a.seq m)),
            ← Q.add_assoc, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, Q.sub_eq_add_neg]
      rw [hl, hr] at this; exact this
    have habs : Q.abs (Q.abs (a.seq m) - Q.abs (a.seq n)) ≤ Q.abs (a.seq m - a.seq n) :=
      Q.abs_le.mpr ⟨h2, h1⟩
    exact Q.lt_of_le_of_lt habs (hN m n hm hn)

theorem CauSeq.add_wd {a a' b b' : CauSeq} (ha : CauSeq.equiv a a') (hb : CauSeq.equiv b b') :
    CauSeq.equiv (CauSeq.add a b) (CauSeq.add a' b') := by
  intro ε hε
  obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
  obtain ⟨N1, hN1⟩ := ha δ hδ
  obtain ⟨N2, hN2⟩ := hb δ hδ
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : (a.seq n + b.seq n) - (a'.seq n + b'.seq n) =
      (a.seq n - a'.seq n) + (b.seq n - b'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
    rw [Q.add_assoc, ← Q.add_assoc (b.seq n), Q.add_comm (b.seq n) (-a'.seq n),
        Q.add_assoc (-a'.seq n), ← Q.add_assoc]
  change Q.abs ((a.seq n + b.seq n) - (a'.seq n + b'.seq n)) < ε
  rw [heq, ← hδ2]
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) (Q.add_lt_add h1 h2)

theorem CauSeq.neg_wd {a a' : CauSeq} (ha : CauSeq.equiv a a') :
    CauSeq.equiv (CauSeq.neg a) (CauSeq.neg a') := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs ((-a.seq n) - (-a'.seq n)) < ε
  have heq : (-a.seq n) - (-a'.seq n) = -(a.seq n - a'.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  rw [heq, Q.abs_neg]; exact hN n hn

theorem CauSeq.mul_wd {a a' b b' : CauSeq} (ha : CauSeq.equiv a a') (hb : CauSeq.equiv b b') :
    CauSeq.equiv (CauSeq.mul a b) (CauSeq.mul a' b') := by
  intro ε hε
  obtain ⟨Ba, hBa, hBa_le⟩ := a'.bounded
  obtain ⟨Bb, hBb, hBb_le⟩ := b.bounded
  obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
  obtain ⟨N1, hN1⟩ := ha (δ * Q.invPos Bb hBb) (Q.mul_pos hδ (Q.invPos_pos Bb hBb))
  obtain ⟨N2, hN2⟩ := hb (δ * Q.invPos Ba hBa) (Q.mul_pos hδ (Q.invPos_pos Ba hBa))
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  dsimp only [CauSeq.mul]
  have heq : a.seq n * b.seq n - a'.seq n * b'.seq n =
      (a.seq n - a'.seq n) * b.seq n + a'.seq n * (b.seq n - b'.seq n) := by
    symm
    rw [Q.sub_eq_add_neg, Q.add_mul, Q.neg_mul, Q.sub_eq_add_neg, Q.mul_add, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a'.seq n * b.seq n)), Q.neg_add_cancel, Q.zero_add,
        Q.sub_eq_add_neg]
  rw [heq]
  have hp1 : Q.abs ((a.seq n - a'.seq n) * b.seq n) < δ := by
    rw [Q.abs_mul]
    have hle := Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg (a.seq n - a'.seq n)) (hBb_le n)
    have hlt := Q.mul_lt_mul_of_pos_left hBb h1
    rw [Q.mul_comm Bb (Q.abs _), Q.mul_comm Bb (δ * _), Q.mul_assoc,
        Q.invPos_mul Bb hBb, Q.mul_one] at hlt
    exact Q.lt_of_le_of_lt hle hlt
  have hp2 : Q.abs (a'.seq n * (b.seq n - b'.seq n)) < δ := by
    rw [Q.abs_mul]
    have hle := Q.mul_le_mul_of_nonneg_right (Q.abs_nonneg (b.seq n - b'.seq n)) (hBa_le n)
    have hlt := Q.mul_lt_mul_of_pos_left hBa h2
    rw [Q.mul_comm Ba (δ * _), Q.mul_assoc,
        Q.invPos_mul Ba hBa, Q.mul_one] at hlt
    exact Q.lt_of_le_of_lt hle hlt
  rw [← hδ2]
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) (Q.add_lt_add hp1 hp2)

theorem CauSeq.abs_wd {a a' : CauSeq} (ha : CauSeq.equiv a a') :
    CauSeq.equiv (CauSeq.abs a) (CauSeq.abs a') := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (Q.abs (a.seq n) - Q.abs (a'.seq n)) < ε
  have h1 : Q.abs (a.seq n) - Q.abs (a'.seq n) ≤ Q.abs (a.seq n - a'.seq n) := by
    have htri : Q.abs (a.seq n) ≤ Q.abs (a.seq n - a'.seq n) + Q.abs (a'.seq n) := by
      have heq : a.seq n = (a.seq n - a'.seq n) + a'.seq n := (Q.sub_add_cancel _ _).symm
      conv => lhs; rw [heq]
      exact Q.abs_add _ _
    have := Q.add_le_add_right htri (-Q.abs (a'.seq n))
    rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
  have h2 : -(Q.abs (a.seq n - a'.seq n)) ≤ Q.abs (a.seq n) - Q.abs (a'.seq n) := by
    have htri : Q.abs (a'.seq n) ≤ Q.abs (a'.seq n - a.seq n) + Q.abs (a.seq n) := by
      have heq : a'.seq n = (a'.seq n - a.seq n) + a.seq n := (Q.sub_add_cancel _ _).symm
      conv => lhs; rw [heq]
      exact Q.abs_add _ _
    rw [Q.abs_sub_comm] at htri
    have := Q.add_le_add_right htri (-Q.abs (a.seq n - a'.seq n) + -Q.abs (a'.seq n))
    have hl : Q.abs (a'.seq n) + (-Q.abs (a.seq n - a'.seq n) + -Q.abs (a'.seq n)) =
        -Q.abs (a.seq n - a'.seq n) := by
      rw [Q.add_comm (-Q.abs (a.seq n - a'.seq n)), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have hr : (Q.abs (a.seq n - a'.seq n) + Q.abs (a.seq n)) +
        (-Q.abs (a.seq n - a'.seq n) + -Q.abs (a'.seq n)) = Q.abs (a.seq n) - Q.abs (a'.seq n) := by
      rw [Q.add_assoc, ← Q.add_assoc (Q.abs (a.seq n)), Q.add_comm (Q.abs (a.seq n)),
          ← Q.add_assoc, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add, Q.sub_eq_add_neg]
    rw [hl, hr] at this; exact this
  exact Q.lt_of_le_of_lt (Q.abs_le.mpr ⟨h2, h1⟩) (hN n hn)

def R.add : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk RSetoid (CauSeq.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CauSeq.add_wd ha hb))

def R.neg : R → R :=
  Quotient.lift (fun a => Quotient.mk RSetoid (CauSeq.neg a))
    (fun _ _ ha => Quotient.sound (CauSeq.neg_wd ha))

def R.sub (a b : R) : R := R.add a (R.neg b)

def R.mul : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk RSetoid (CauSeq.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (CauSeq.mul_wd ha hb))

def R.abs : R → R :=
  Quotient.lift (fun a => Quotient.mk RSetoid (CauSeq.abs a))
    (fun _ _ ha => Quotient.sound (CauSeq.abs_wd ha))

def CauSeq.lt (a b : CauSeq) : Prop :=
  ∃ ε : Q, (0 : Q) < ε ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n + ε ≤ b.seq n

theorem CauSeq.lt_wd {a a' b b' : CauSeq} (ha : CauSeq.equiv a a') (hb : CauSeq.equiv b b') :
    CauSeq.lt a b ↔ CauSeq.lt a' b' := by
  have dir : ∀ {x x' y y' : CauSeq}, CauSeq.equiv x x' → CauSeq.equiv y y' →
      CauSeq.lt x y → CauSeq.lt x' y' := by
    intro x x' y y' hx hy ⟨ε, hε, N0, hN0⟩
    obtain ⟨ε1, hε1, hε12⟩ := Q.half_pos hε
    obtain ⟨ε2, hε2, hε22⟩ := Q.half_pos hε1
    obtain ⟨N1, hN1⟩ := hx ε2 hε2
    obtain ⟨N2, hN2⟩ := hy ε2 hε2
    refine ⟨ε1, hε1, Nat.max N0 (Nat.max N1 N2), fun n hn => ?_⟩
    have h0 := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h1 := (Q.abs_lt.mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) hn)))).1
    have h2 := (Q.abs_lt.mp (hN2 n (Nat.le_trans (Nat.le_max_right _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) hn)))).2
    -- x'.seq n < x.seq n + ε2 and y.seq n < y'.seq n + ε2
    have hx' : x'.seq n ≤ x.seq n + ε2 := by
      have := Q.add_le_add_right (Q.le_of_lt h1) (x'.seq n + ε2)
      have hl : -ε2 + (x'.seq n + ε2) = x'.seq n := by
        rw [Q.add_comm (x'.seq n), ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
      have hr : (x.seq n - x'.seq n) + (x'.seq n + ε2) = x.seq n + ε2 := by
        rw [← Q.add_assoc, Q.sub_add_cancel]
      rwa [hl, hr] at this
    have hy' : y.seq n ≤ y'.seq n + ε2 := by
      have := Q.add_le_add_right (Q.le_of_lt h2) (y'.seq n)
      rwa [Q.sub_add_cancel, Q.add_comm ε2 (y'.seq n)] at this
    have hstep := Q.add_le_add_right hx' ε1
    have hsum : x.seq n + ε2 + ε1 ≤ x.seq n + ε := by
      rw [Q.add_assoc]
      have hε_le : ε2 + ε1 ≤ ε := by
        rw [← hε12, Q.add_comm ε2 ε1]
        apply Q.add_le_add (Q.le_refl ε1)
        rw [← hε22]
        have := Q.add_le_add_right (Q.le_of_lt hε2) ε2
        rwa [Q.zero_add] at this
      exact Q.add_le_add (Q.le_refl _) hε_le
    -- Actually tighter: x'.seq n + ε1 ≤ x.seq n + ε2 + ε1, and y.seq n ≤ y'.seq n + ε2
    -- Use x'.seq n + ε1 + ε2 ≤ x.seq n + ε ≤ y.seq n ≤ y'.seq n + ε2, then cancel ε2!
    have hstep2 : x'.seq n + ε1 + ε2 ≤ x.seq n + ε := by
      have ha1 := Q.add_le_add_right hx' (ε1 + ε2)
      have hl : x'.seq n + (ε1 + ε2) = x'.seq n + ε1 + ε2 := (Q.add_assoc _ _ _).symm
      have hr : (x.seq n + ε2) + (ε1 + ε2) = x.seq n + ε := by
        rw [Q.add_assoc, Q.add_comm ε2 (ε1 + ε2), Q.add_assoc, hε22, hε12]
      rwa [hl, hr] at ha1
    have htot := Q.le_trans (Q.le_trans hstep2 h0) hy'
    have hfin := Q.add_le_add_right htot (-ε2)
    rwa [Q.add_assoc, Q.add_neg_cancel, Q.add_zero,
         Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hfin
  exact ⟨dir ha hb, dir (CauSeq.equiv_symm ha) (CauSeq.equiv_symm hb)⟩

def R.lt : R → R → Prop :=
  Quotient.lift₂ CauSeq.lt (fun _ _ _ _ ha hb => propext (CauSeq.lt_wd ha hb))

def R.le (a b : R) : Prop := ¬ R.lt b a

instance : Add R := ⟨R.add⟩
instance : Neg R := ⟨R.neg⟩
instance : Sub R := ⟨R.sub⟩
instance : Mul R := ⟨R.mul⟩
instance : LT R := ⟨R.lt⟩
instance : LE R := ⟨R.le⟩

/-! ### Ring, Order, Abs, and Completeness of `R` -/

theorem R.add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.add]
  rw [Q.add_comm (x.seq n), Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.add_assoc (a b c : R) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.add]
  rw [Q.add_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.zero_add (a : R) : (0 : R) + a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 : Q) + x.seq n - x.seq n) < ε
  rw [Q.zero_add, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.add_zero (a : R) : a + (0 : R) = a := by rw [R.add_comm, R.zero_add]

theorem R.add_neg_cancel (a : R) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((x.seq n + -x.seq n) - (0 : Q)) < ε
  rw [Q.add_neg_cancel, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.neg_add_cancel (a : R) : (-a) + a = 0 := by rw [R.add_comm, R.add_neg_cancel]
theorem R.sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem R.sub_self (a : R) : a - a = 0 := R.add_neg_cancel a

theorem R.mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.mul]
  rw [Q.mul_comm (x.seq n), Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.mul]
  rw [Q.mul_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.one_mul (a : R) : (1 : R) * a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((1 : Q) * x.seq n - x.seq n) < ε
  rw [Q.one_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.mul_one (a : R) : a * (1 : R) = a := by rw [R.mul_comm, R.one_mul]

theorem R.zero_mul (a : R) : (0 : R) * a = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 : Q) * x.seq n - (0 : Q)) < ε
  rw [Q.zero_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.mul_zero (a : R) : a * (0 : R) = 0 := by rw [R.mul_comm, R.zero_mul]

theorem R.mul_add (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.mul, CauSeq.add]
  rw [Q.mul_add, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem R.neg_neg (a : R) : -(-a) = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.neg]
  rw [Q.neg_neg, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.mul, CauSeq.neg]
  rw [Q.mul_neg, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

theorem R.neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.neg, CauSeq.add]
  rw [Q.neg_add, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [R.sub_eq_add_neg, R.mul_add, R.mul_neg, R.sub_eq_add_neg]

theorem R.sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [R.mul_comm, R.mul_sub, R.mul_comm c a, R.mul_comm c b]

theorem R.sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]

theorem R.ofQ_add (p q : Q) : R.ofQ (p + q) = R.ofQ p + R.ofQ q :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by
    dsimp only [CauSeq.const, CauSeq.add]
    rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩)

theorem R.ofQ_neg (p : Q) : R.ofQ (-p) = -R.ofQ p :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by
    dsimp only [CauSeq.const, CauSeq.neg]
    rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩)

theorem R.ofQ_mul (p q : Q) : R.ofQ (p * q) = R.ofQ p * R.ofQ q :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by
    dsimp only [CauSeq.const, CauSeq.mul]
    rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩)

theorem R.ofQ_lt {p q : Q} (h : p < q) : R.ofQ p < R.ofQ q := by
  refine ⟨q - p, ?_, 0, fun _ _ => ?_⟩
  · have := Q.add_lt_add_right h (-p)
    rwa [Q.add_neg_cancel] at this
  · dsimp only [CauSeq.const]
    rw [Q.add_comm p (q - p), Q.sub_add_cancel]
    exact Q.le_refl q

theorem R.lt_irrefl (a : R) : ¬ a < a := by
  induction a using Quotient.ind with | _ x =>
  rintro ⟨ε, hε, N, hN⟩
  have h := hN N (Nat.le_refl N)
  have := Q.add_le_add_right h (-x.seq N)
  rw [Q.add_comm (x.seq N) ε, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
  exact (Q.not_lt.mpr this) hε

theorem R.lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  obtain ⟨ε1, hε1, N1, hN1⟩ := h1
  obtain ⟨ε2, hε2, N2, hN2⟩ := h2
  refine ⟨ε1 + ε2, Q.add_lt_add hε1 hε2 |> fun h => by rwa [Q.zero_add] at h,
    Nat.max N1 N2, fun n hn => ?_⟩
  have hx := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [← Q.add_assoc]
  exact Q.le_trans (Q.add_le_add_right hx ε2) hy

theorem R.lt_asymm {a b : R} (h : a < b) : ¬ b < a :=
  fun h2 => R.lt_irrefl a (R.lt_trans h h2)

theorem R.le_refl (a : R) : a ≤ a := R.lt_irrefl a

theorem R.le_of_lt {a b : R} (h : a < b) : a ≤ b := R.lt_asymm h

theorem R.not_lt {a b : R} : ¬ a < b ↔ b ≤ a := Iff.rfl

theorem R.not_le {a b : R} : ¬ a ≤ b ↔ b < a := Classical.not_not

theorem R.le_iff_forall_eps {a b : CauSeq} :
    Quotient.mk RSetoid a ≤ Quotient.mk RSetoid b ↔
    ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε := by
  constructor
  · intro hle ε hε
    obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
    obtain ⟨Na, hNa⟩ := a.isCauchy δ hδ
    obtain ⟨Nb, hNb⟩ := b.isCauchy δ hδ
    have hnot : ¬ CauSeq.lt b a := hle
    -- If there were n ≥ max Na Nb with b.seq n + ε < a.seq n, then b < a!
    refine ⟨Nat.max Na Nb, fun n hn => ?_⟩
    by_cases h : a.seq n ≤ b.seq n + ε
    · exact h
    · exfalso; apply hnot
      have hgt : b.seq n + ε < a.seq n := Q.not_le.mp h
      -- Wait: actually for a.seq m - b.seq m, we need ε > 2*δ; use ε/4 instead!
      -- Easier: do the Cauchy choice with ε/3 or ε/4!
      -- Let's use the exact gap (a.seq n - b.seq n) - 2*δ > 0!
      have hgap : (0 : Q) < a.seq n - b.seq n - ε := by
        have := Q.add_lt_add_right hgt (-(b.seq n + ε))
        rw [Q.add_neg_cancel, Q.neg_add, ← Q.add_assoc] at this
        exact this
      refine ⟨a.seq n - b.seq n - ε, hgap, Nat.max Na Nb, fun m hm => ?_⟩
      have ham := (Q.abs_lt.mp (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm)
                    (Nat.le_trans (Nat.le_max_left _ _) hn))).1
      have hbm := (Q.abs_lt.mp (hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm)
                    (Nat.le_trans (Nat.le_max_right _ _) hn))).2
      -- a.seq n - δ < a.seq m and b.seq m < b.seq n + δ
      have ha_lo : a.seq n - δ ≤ a.seq m := by
        have := Q.add_le_add_right (Q.le_of_lt ham) (a.seq n)
        rw [Q.sub_add_cancel, Q.add_comm (-δ) (a.seq n)] at this
        exact this
      have hb_hi : b.seq m ≤ b.seq n + δ := by
        have := Q.add_le_add_right (Q.le_of_lt hbm) (b.seq n)
        rwa [Q.sub_add_cancel, Q.add_comm δ (b.seq n)] at this
      have hstep := Q.add_le_add_right hb_hi (a.seq n - b.seq n - ε)
      have hrhs : (b.seq n + δ) + (a.seq n - b.seq n - ε) = a.seq n - δ := by
        rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, ← hδ2, Q.neg_add]
        -- (b + δ) + (a + -b + (-δ + -δ)) = a + -δ
        rw [Q.add_comm (b.seq n) δ, Q.add_assoc, ← Q.add_assoc (b.seq n),
            Q.add_comm (b.seq n) (a.seq n + -b.seq n), Q.add_assoc (a.seq n),
            Q.neg_add_cancel, Q.add_zero, Q.add_comm δ, Q.add_assoc,
            Q.add_comm (-δ + -δ) δ, ← Q.add_assoc δ (-δ), Q.add_neg_cancel, Q.zero_add]
        rfl
      rw [hrhs] at hstep
      exact Q.le_trans hstep ha_lo
  · intro hall ⟨ε, hε, N1, hN1⟩
    obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
    obtain ⟨N2, hN2⟩ := hall δ hδ
    let n := Nat.max N1 N2
    have h1 := hN1 n (Nat.le_max_left _ _)
    have h2 := hN2 n (Nat.le_max_right _ _)
    have h3 := Q.le_trans h1 h2
    have h4 := Q.add_le_add_right h3 (-b.seq n + -δ)
    have hl : (b.seq n + ε) + (-b.seq n + -δ) = δ := by
      rw [← hδ2, Q.add_assoc, Q.add_comm (δ + δ), ← Q.add_assoc, ← Q.add_assoc,
          ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add,
          Q.neg_add_cancel, Q.zero_add]
    have hr : (b.seq n + δ) + (-b.seq n + -δ) = 0 := by
      rw [← Q.neg_add, Q.add_neg_cancel]
    rw [hl, hr] at h4
    exact (Q.not_lt.mpr h4) hδ

theorem R.le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  rw [R.le_iff_forall_eps] at h1 h2 ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
  obtain ⟨N1, hN1⟩ := h1 δ hδ
  obtain ⟨N2, hN2⟩ := h2 δ hδ
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hx := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := Q.le_trans hx (Q.add_le_add_right hy δ)
  rwa [Q.add_assoc, hδ2] at hsum

theorem R.le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  rw [R.le_iff_forall_eps] at h1 h2
  apply Quotient.sound
  intro ε hε
  obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
  obtain ⟨N1, hN1⟩ := h1 δ hδ
  obtain ⟨N2, hN2⟩ := h2 δ hδ
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hx := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hδlt : δ < ε := by
    rw [← hδ2]
    have := Q.add_lt_add_right hδ δ
    rwa [Q.zero_add] at this
  apply Q.abs_lt.mpr
  constructor
  · have hsub := Q.add_le_add_right hy (-y.seq n + -δ)
    have hl : y.seq n + (-y.seq n + -δ) = -δ := by
      rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have hr : (x.seq n + δ) + (-y.seq n + -δ) = x.seq n - y.seq n := by
      rw [Q.add_assoc, Q.add_comm δ, Q.add_assoc, Q.add_comm (-δ) δ,
          Q.add_neg_cancel, Q.add_zero, Q.sub_eq_add_neg]
    rw [hl, hr] at hsub
    have hneg : -ε < -δ := by
      have := Q.add_lt_add_right hδlt (-ε + -δ)
      have hll : δ + (-ε + -δ) = -ε := by
        rw [Q.add_comm (-ε), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have hrr : ε + (-ε + -δ) = -δ := by
        rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rwa [hll, hrr] at this
    exact Q.lt_of_lt_of_le hneg hsub
  · have hsub := Q.add_le_add_right hx (-y.seq n)
    rw [Q.add_comm (y.seq n) δ, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hsub
    exact Q.lt_of_le_of_lt hsub hδlt

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  by_cases h : a < b
  · exact Or.inl (R.le_of_lt h)
  · exact Or.inr h

theorem R.lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Classical.byContradiction fun h => (R.le_trans h2 h) h1

theorem R.lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Classical.byContradiction fun h => (R.le_trans h h1) h2

theorem R.add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  obtain ⟨ε, hε, N, hN⟩ := h
  refine ⟨ε, hε, N, fun n hn => ?_⟩
  dsimp only [CauSeq.add]
  have := Q.add_le_add_right (hN n hn) (z.seq n)
  rwa [Q.add_assoc, Q.add_comm ε (z.seq n), ← Q.add_assoc] at this

theorem R.add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  intro hlt
  apply h
  have := R.add_lt_add_right hlt (-c)
  rwa [R.add_assoc, R.add_neg_cancel, R.add_zero, R.add_assoc, R.add_neg_cancel, R.add_zero] at this

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' := R.add_le_add_right h1 c
  have h2' := R.add_le_add_right h2 b
  rw [R.add_comm c b, R.add_comm d b] at h2'
  exact R.le_trans h1' h2'

theorem R.add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h1' := R.add_lt_add_right h1 c
  have h2' := R.add_lt_add_right h2 b
  rw [R.add_comm c b, R.add_comm d b] at h2'
  exact R.lt_trans h1' h2'

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have := R.add_le_add_right h ((-a) + (-b))
  have hl : a + ((-a) + (-b)) = -b := by
    rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
  have hr : b + ((-a) + (-b)) = -a := by
    rw [R.add_comm (-a) (-b), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rwa [hl, hr] at this

theorem R.mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  obtain ⟨ε1, hε1, N1, hN1⟩ := ha
  obtain ⟨ε2, hε2, N2, hN2⟩ := hb
  refine ⟨ε1 * ε2, Q.mul_pos hε1 hε2, Nat.max N1 N2, fun n hn => ?_⟩
  change (0 : Q) + ε1 * ε2 ≤ x.seq n * y.seq n
  rw [Q.zero_add]
  have hx : (0 : Q) + ε1 ≤ x.seq n := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy : (0 : Q) + ε2 ≤ y.seq n := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  rw [Q.zero_add] at hx hy
  exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.le_of_lt hε2) hx)
    (Q.mul_le_mul_of_nonneg_left (Q.le_trans (Q.le_of_lt hε1) hx) hy)

theorem R.mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b := by
  rcases R.le_total a 0 with ha0 | _
  · have : a = 0 := R.le_antisymm ha0 ha
    subst this; rw [R.zero_mul]; exact R.le_refl 0
  · rcases R.le_total b 0 with hb0 | _
    · have : b = 0 := R.le_antisymm hb0 hb
      subst this; rw [R.mul_zero]; exact R.le_refl 0
    · by_cases ha' : (0 : R) < a
      · by_cases hb' : (0 : R) < b
        · exact R.le_of_lt (R.mul_pos ha' hb')
        · have : b = 0 := R.le_antisymm hb' hb
          subst this; rw [R.mul_zero]; exact R.le_refl 0
      · have : a = 0 := R.le_antisymm ha' ha
        subst this; rw [R.zero_mul]; exact R.le_refl 0

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (hc : (0 : R) ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  have hdiff : (0 : R) ≤ b - a := by
    have := R.add_le_add_right h (-a)
    rwa [R.add_neg_cancel] at this
  have hp := R.mul_nonneg hc hdiff
  have hadd := R.add_le_add_right hp (c * a)
  rwa [R.zero_add, R.mul_sub, R.sub_add_cancel] at hadd

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (hc : (0 : R) ≤ c) (h : a ≤ b) :
    a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]
  exact R.mul_le_mul_of_nonneg_left hc h

theorem R.mul_lt_mul_of_pos_left {a b c : R} (hc : (0 : R) < c) (h : a < b) :
    c * a < c * b := by
  have hdiff : (0 : R) < b - a := by
    have := R.add_lt_add_right h (-a)
    rwa [R.add_neg_cancel] at this
  have hp := R.mul_pos hc hdiff
  have hadd := R.add_lt_add_right hp (c * a)
  rwa [R.zero_add, R.mul_sub, R.sub_add_cancel] at hadd

theorem R.mul_lt_mul_of_pos_right {a b c : R} (hc : (0 : R) < c) (h : a < b) :
    a * c < b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]
  exact R.mul_lt_mul_of_pos_left hc h

theorem R.abs_nonneg (a : R) : (0 : R) ≤ R.abs a := by
  induction a using Quotient.ind with | _ x =>
  change Quotient.mk RSetoid (CauSeq.const 0) ≤ Quotient.mk RSetoid (CauSeq.abs x)
  rw [R.le_iff_forall_eps]
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.const, CauSeq.abs]
  exact Q.le_trans (Q.abs_nonneg (x.seq n)) (by
    have := Q.add_le_add_right (Q.le_of_lt hε) (Q.abs (x.seq n))
    rwa [Q.zero_add, Q.add_comm] at this)

theorem R.abs_neg (a : R) : R.abs (-a) = R.abs a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.abs, CauSeq.neg]
  rw [Q.abs_neg, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.abs_of_nonneg {a : R} (h : (0 : R) ≤ a) : R.abs a = a := by
  induction a using Quotient.ind with | _ x =>
  change Quotient.mk RSetoid (CauSeq.const 0) ≤ Quotient.mk RSetoid x at h
  rw [R.le_iff_forall_eps] at h
  apply Quotient.sound; intro ε hε
  obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
  obtain ⟨δ', hδ', hδ'2⟩ := Q.half_pos hδ
  obtain ⟨N, hN⟩ := h δ' hδ'
  refine ⟨N, fun n hn => ?_⟩
  dsimp only [CauSeq.abs]
  have hxn := hN n hn
  dsimp only [CauSeq.const] at hxn
  by_cases h0 : (0 : Q) ≤ x.seq n
  · rw [Q.abs_of_nonneg h0, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε
  · have hlt : x.seq n < 0 := Q.not_le.mp h0
    have hneg : (0 : Q) ≤ -x.seq n := by
      have := Q.neg_le_neg (Q.le_of_lt hlt)
      have h0n : -(0 : Q) = 0 := by have := Q.add_neg_cancel (0 : Q); rwa [Q.zero_add] at this
      rwa [h0n] at this
    have habs : Q.abs (x.seq n) = -x.seq n := by
      rw [← Q.abs_neg, Q.abs_of_nonneg hneg]
    rw [habs, Q.sub_eq_add_neg]
    have hle1 : -x.seq n ≤ δ' := by
      have := Q.add_le_add_right hxn (-x.seq n)
      rwa [Q.zero_add, Q.add_comm (x.seq n) δ', Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
    have hsum_nonneg : (0 : Q) ≤ (-x.seq n) + (-x.seq n) := by
      have := Q.add_le_add hneg hneg; rwa [Q.zero_add] at this
    rw [Q.abs_of_nonneg hsum_nonneg]
    have hle2 : (-x.seq n) + (-x.seq n) ≤ δ := by
      rw [← hδ'2]; exact Q.add_le_add hle1 hle1
    have hδlt : δ < ε := by
      rw [← hδ2]
      have := Q.add_lt_add_right hδ δ; rwa [Q.zero_add] at this
    exact Q.lt_of_le_of_lt hle2 hδlt

theorem R.abs_mul (a b : R) : R.abs (a * b) = R.abs a * R.abs b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.abs, CauSeq.mul]
  rw [Q.abs_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε

theorem R.le_abs_self (a : R) : a ≤ R.abs a := by
  induction a using Quotient.ind with | _ x =>
  change Quotient.mk RSetoid x ≤ Quotient.mk RSetoid (CauSeq.abs x)
  rw [R.le_iff_forall_eps]
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  dsimp only [CauSeq.abs]
  exact Q.le_trans (Q.le_abs_self (x.seq n)) (by
    have := Q.add_le_add_right (Q.le_of_lt hε) (Q.abs (x.seq n))
    rwa [Q.zero_add, Q.add_comm] at this)

theorem R.neg_le_abs_self (a : R) : -a ≤ R.abs a := by
  rw [← R.abs_neg a]; exact R.le_abs_self (-a)

theorem R.abs_le {a b : R} : R.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, R.le_trans (R.le_abs_self a) h⟩
    have := R.neg_le_neg (R.le_trans (R.neg_le_abs_self a) h)
    rwa [R.neg_neg] at this
  · rintro ⟨h1, h2⟩
    rcases R.le_total 0 a with h0 | h0
    · have : R.abs a = a := R.abs_of_nonneg h0
      rwa [this]
    · have hneg : (0 : R) ≤ -a := by
        have := R.neg_le_neg h0
        have h0neg : -(0 : R) = 0 := by
          have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
        rwa [h0neg] at this
      rw [← R.abs_neg a, R.abs_of_nonneg hneg]
      have := R.neg_le_neg h1
      rwa [R.neg_neg] at this

theorem R.abs_add (a b : R) : R.abs (a + b) ≤ R.abs a + R.abs b := by
  rw [R.abs_le]
  constructor
  · rw [R.neg_add]
    have h1 : -R.abs a ≤ a := by
      have := R.neg_le_neg (R.neg_le_abs_self a); rwa [R.neg_neg] at this
    have h2 : -R.abs b ≤ b := by
      have := R.neg_le_neg (R.neg_le_abs_self b); rwa [R.neg_neg] at this
    exact R.add_le_add h1 h2
  · exact R.add_le_add (R.le_abs_self a) (R.le_abs_self b)

theorem R.exists_nat_gt (a : R) : ∃ n : Nat, a < R.ofNat n := by
  induction a using Quotient.ind with | _ x =>
  obtain ⟨B, _, hB⟩ := x.bounded
  obtain ⟨n, hn⟩ := Q.exists_nat_gt (B + 1)
  refine ⟨n, 1, by change (0 : Int) * 1 < 1 * 1; omega, 0, fun k _ => ?_⟩
  dsimp only [CauSeq.const]
  exact Q.le_trans (Q.add_le_add_right (Q.le_trans (Q.le_abs_self (x.seq k)) (hB k)) 1)
    (Q.le_of_lt hn)

theorem R.exists_pos_Q_lt {ε : R} (hε : (0 : R) < ε) : ∃ q : Q, (0 : Q) < q ∧ R.ofQ q < ε := by
  induction ε using Quotient.ind with | _ x =>
  obtain ⟨δ, hδ, N, hN⟩ := hε
  obtain ⟨q, hq, hq2⟩ := Q.half_pos hδ
  refine ⟨q, hq, q, hq, N, fun n hn => ?_⟩
  have h : (0 : Q) + δ ≤ x.seq n := hN n hn
  rw [Q.zero_add] at h
  change q + q ≤ x.seq n
  rwa [hq2]

theorem R.ofQ_le {p q : Q} (h : p ≤ q) : R.ofQ p ≤ R.ofQ q := by
  change Quotient.mk RSetoid (CauSeq.const p) ≤ Quotient.mk RSetoid (CauSeq.const q)
  rw [R.le_iff_forall_eps]
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  dsimp only [CauSeq.const]
  exact Q.le_trans h (by
    have := Q.add_le_add_right (Q.le_of_lt hε) q
    rwa [Q.zero_add, Q.add_comm] at this)

theorem R.ofQ_sub (p q : Q) : R.ofQ (p - q) = R.ofQ p - R.ofQ q := by
  rw [Q.sub_eq_add_neg, R.ofQ_add, R.ofQ_neg, R.sub_eq_add_neg]

theorem R.ofQ_abs (p : Q) : R.ofQ (Q.abs p) = R.abs (R.ofQ p) :=
  Quotient.sound (fun ε hε => ⟨0, fun _ _ => by
    dsimp only [CauSeq.const, CauSeq.abs]
    rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact hε⟩)

theorem R.abs_sub_comm (a b : R) : R.abs (a - b) = R.abs (b - a) := by
  rw [← R.abs_neg (a - b)]
  congr 1
  rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, R.sub_eq_add_neg]

theorem R.abs_tri_sub (a b c : R) : R.abs (a - c) ≤ R.abs (a - b) + R.abs (b - c) := by
  have heq : a - c = (a - b) + (b - c) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
        ← R.add_assoc (-b), R.neg_add_cancel, R.zero_add]
  rw [heq]; exact R.abs_add _ _

theorem R.abs_zero : R.abs (0 : R) = 0 := R.abs_of_nonneg (R.le_refl 0)

/-! ### Completeness of `R` -/

def IsRCauchy (f : Nat → R) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ m n : Nat,
    N ≤ m → N ≤ n → R.abs (f m - f n) < R.ofQ ε

def TendsTo (f : Nat → R) (L : R) : Prop :=
  ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs (f n - L) < R.ofQ ε

theorem R.approx_Q (x : R) {ε : Q} (hε : (0 : Q) < ε) :
    ∃ q : Q, R.abs (x - R.ofQ q) < R.ofQ ε := by
  induction x using Quotient.ind with | _ a =>
  obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
  obtain ⟨N, hN⟩ := a.isCauchy δ hδ
  refine ⟨a.seq N, δ, hδ, N, fun n hn => ?_⟩
  change Q.abs (a.seq n - a.seq N) + δ ≤ ε
  rw [← hδ2]
  exact Q.add_le_add_right (Q.le_of_lt (hN n N hn (Nat.le_refl N))) δ

theorem R.cauchy_complete {f : Nat → R} (hf : IsRCauchy f) : ∃ L : R, TendsTo f L := by
  have hpick : ∀ n : Nat, ∃ q : Q, R.abs (f n - R.ofQ q) < R.ofQ (Q.mk 1 (n + 1) (by omega)) :=
    fun n => R.approx_Q (f n) (Q.mk_pos 1 (n + 1) (by omega) (by omega))
  let q : Nat → Q := fun n => Classical.choose (hpick n)
  have hq : ∀ n : Nat, R.abs (f n - R.ofQ (q n)) < R.ofQ (Q.mk 1 (n + 1) (by omega)) :=
    fun n => Classical.choose_spec (hpick n)
  have hqcauchy : ∀ ε : Q, (0 : Q) < ε → ∃ N : Nat, ∀ m n : Nat,
      N ≤ m → N ≤ n → Q.abs (q m - q n) < ε := by
    intro ε hε
    obtain ⟨ε1, hε1, hε12⟩ := Q.half_pos hε
    obtain ⟨ε2, hε2, hε22⟩ := Q.half_pos hε1
    obtain ⟨N1, hN1⟩ := hf ε1 hε1
    obtain ⟨N2, hN2⟩ := Q.exists_inv_nat_lt hε2
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hfm := hq m
    have hfn := hq n
    have hmn := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hqm : Q.mk 1 (m + 1) (by omega) < ε2 :=
      Q.lt_of_le_of_lt (Q.mk_le_mk_of_den (by omega) (by omega)
        (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_right _ _) hm) 1)) hN2
    have hqn : Q.mk 1 (n + 1) (by omega) < ε2 :=
      Q.lt_of_le_of_lt (Q.mk_le_mk_of_den (by omega) (by omega)
        (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_right _ _) hn) 1)) hN2
    have htri1 := R.abs_tri_sub (R.ofQ (q m)) (f m) (R.ofQ (q n))
    have htri2 := R.abs_tri_sub (f m) (f n) (R.ofQ (q n))
    have htot := R.le_trans htri1 (R.add_le_add (R.le_refl _) htri2)
    rw [R.abs_sub_comm (R.ofQ (q m)) (f m)] at htot
    have hlt1 : R.abs (f m - R.ofQ (q m)) < R.ofQ ε2 := R.lt_trans hfm (R.ofQ_lt hqm)
    have hlt2 : R.abs (f n - R.ofQ (q n)) < R.ofQ ε2 := R.lt_trans hfn (R.ofQ_lt hqn)
    have hsum : R.abs (f m - R.ofQ (q m)) + (R.abs (f m - f n) + R.abs (f n - R.ofQ (q n))) < R.ofQ ε := by
      have hA : R.abs (f m - f n) + R.abs (f n - R.ofQ (q n)) < R.ofQ (ε1 + ε2) := by
        rw [R.ofQ_add]; exact R.add_lt_add hmn hlt2
      have hB : R.abs (f m - R.ofQ (q m)) + (R.abs (f m - f n) + R.abs (f n - R.ofQ (q n))) <
          R.ofQ ε2 + R.ofQ (ε1 + ε2) := R.add_lt_add hlt1 hA
      rw [← R.ofQ_add] at hB
      have hεeq : ε2 + (ε1 + ε2) = ε := by
        rw [Q.add_comm ε1 ε2, ← Q.add_assoc, hε22, hε12]
      rwa [hεeq] at hB
    have hRlt : R.ofQ (Q.abs (q m - q n)) < R.ofQ ε := by
      rw [R.ofQ_abs, R.ofQ_sub]; exact R.lt_of_le_of_lt htot hsum
    -- Extract Q-inequality from R.ofQ inequality
    by_cases hlt : Q.abs (q m - q n) < ε
    · exact hlt
    · exfalso
      have hge : ε ≤ Q.abs (q m - q n) := Q.not_lt.mp hlt
      exact (R.ofQ_le hge) hRlt
  let L : R := Quotient.mk RSetoid ⟨q, hqcauchy⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
  obtain ⟨N1, hN1⟩ := Q.exists_inv_nat_lt hδ
  obtain ⟨δ', hδ', hδ'2⟩ := Q.half_pos hδ
  obtain ⟨N2, hN2⟩ := hqcauchy δ' hδ'
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 : R.abs (f n - R.ofQ (q n)) < R.ofQ δ :=
    R.lt_trans (hq n) (R.ofQ_lt (Q.lt_of_le_of_lt (Q.mk_le_mk_of_den (by omega) (by omega)
      (Nat.add_le_add_right (Nat.le_trans (Nat.le_max_left _ _) hn) 1)) hN1))
  have h2 : R.abs (R.ofQ (q n) - L) < R.ofQ δ := by
    refine ⟨δ', hδ', N2, fun k hk => ?_⟩
    change Q.abs (q n - q k) + δ' ≤ δ
    rw [← hδ'2]
    exact Q.add_le_add_right (Q.le_of_lt (hN2 n k (Nat.le_trans (Nat.le_max_right _ _) hn) hk)) δ'
  have htri := R.abs_tri_sub (f n) (R.ofQ (q n)) L
  have hsum : R.abs (f n - R.ofQ (q n)) + R.abs (R.ofQ (q n) - L) < R.ofQ ε := by
    rw [← hδ2, R.ofQ_add]; exact R.add_lt_add h1 h2
  exact R.lt_of_le_of_lt htri hsum

theorem TendsTo.unique {f : Nat → R} {L1 L2 : R} (h1 : TendsTo f L1) (h2 : TendsTo f L2) :
    L1 = L2 := by
  apply R.le_antisymm
  · intro hlt
    obtain ⟨q, hq, hqlt⟩ := R.exists_pos_Q_lt (by
      have := R.add_lt_add_right hlt (-L2); rwa [R.add_neg_cancel] at this)
    obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hq
    obtain ⟨N1, hN1⟩ := h1 δ hδ
    obtain ⟨N2, hN2⟩ := h2 δ hδ
    let n := Nat.max N1 N2
    have htri := R.abs_tri_sub L1 (f n) L2
    rw [R.abs_sub_comm L1 (f n)] at htri
    have hsum : R.abs (f n - L1) + R.abs (f n - L2) < R.ofQ q := by
      rw [← hδ2, R.ofQ_add]
      exact R.add_lt_add (hN1 n (Nat.le_max_left _ _)) (hN2 n (Nat.le_max_right _ _))
    have hlt1 : R.abs (L1 - L2) < R.ofQ q := R.lt_of_le_of_lt htri hsum
    have hpos : (0 : R) ≤ L1 - L2 := R.le_of_lt (by
      have := R.add_lt_add_right hlt (-L2); rwa [R.add_neg_cancel] at this)
    rw [R.abs_of_nonneg hpos] at hlt1
    exact R.lt_asymm hqlt hlt1
  · intro hlt
    obtain ⟨q, hq, hqlt⟩ := R.exists_pos_Q_lt (by
      have := R.add_lt_add_right hlt (-L1); rwa [R.add_neg_cancel] at this)
    obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hq
    obtain ⟨N1, hN1⟩ := h1 δ hδ
    obtain ⟨N2, hN2⟩ := h2 δ hδ
    let n := Nat.max N1 N2
    have htri := R.abs_tri_sub L2 (f n) L1
    rw [R.abs_sub_comm L2 (f n)] at htri
    have hsum : R.abs (f n - L2) + R.abs (f n - L1) < R.ofQ q := by
      rw [← hδ2, R.ofQ_add]
      exact R.add_lt_add (hN2 n (Nat.le_max_right _ _)) (hN1 n (Nat.le_max_left _ _))
    have hlt1 : R.abs (L2 - L1) < R.ofQ q := R.lt_of_le_of_lt htri hsum
    have hpos : (0 : R) ≤ L2 - L1 := R.le_of_lt (by
      have := R.add_lt_add_right hlt (-L1); rwa [R.add_neg_cancel] at this)
    rw [R.abs_of_nonneg hpos] at hlt1
    exact R.lt_asymm hqlt hlt1

theorem TendsTo.le_of_eventually_le {f : Nat → R} {L c : R}
    (hf : TendsTo f L) (N0 : Nat) (hle : ∀ n : Nat, N0 ≤ n → f n ≤ c) : L ≤ c := by
  intro hlt
  have hdiff : (0 : R) < L - c := by
    have := R.add_lt_add_right hlt (-c); rwa [R.add_neg_cancel] at this
  obtain ⟨q, hq, hqlt⟩ := R.exists_pos_Q_lt hdiff
  obtain ⟨N1, hN1⟩ := hf q hq
  let n := Nat.max N0 N1
  have hfn := hle n (Nat.le_max_left _ _)
  have habs := hN1 n (Nat.le_max_right _ _)
  -- L - c ≤ L - f n ≤ |f n - L| < R.ofQ q < L - c, contradiction!
  have h1 : L - c ≤ L - f n := by
    have := R.add_le_add_right (R.neg_le_neg hfn) L
    rwa [R.add_comm (-c) L, R.add_comm (-f n) L] at this
  have h2 : L - f n ≤ R.abs (f n - L) := by
    rw [R.abs_sub_comm]; exact R.le_abs_self (L - f n)
  exact R.lt_irrefl (L - c) (R.lt_trans (R.lt_of_le_of_lt (R.le_trans h1 h2) habs) hqlt)

theorem TendsTo.ge_of_eventually_ge {f : Nat → R} {L c : R}
    (hf : TendsTo f L) (N0 : Nat) (hge : ∀ n : Nat, N0 ≤ n → c ≤ f n) : c ≤ L := by
  have hneg : TendsTo (fun n => -f n) (-L) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun n hn => ?_⟩
    have heq : (-f n) - (-L) = -(f n - L) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
    rw [heq, R.abs_neg]; exact hN n hn
  have := TendsTo.le_of_eventually_le hneg N0 (fun n hn => R.neg_le_neg (hge n hn))
  have := R.neg_le_neg this
  rwa [R.neg_neg, R.neg_neg] at this

theorem TendsTo.const (c : R) : TendsTo (fun _ => c) c := by
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  rw [R.sub_self, R.abs_zero]; exact R.ofQ_lt hε

theorem TendsTo.add {f g : Nat → R} {L1 L2 : R}
    (hf : TendsTo f L1) (hg : TendsTo g L2) : TendsTo (fun n => f n + g n) (L1 + L2) := by
  intro ε hε
  obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
  obtain ⟨N1, hN1⟩ := hf δ hδ
  obtain ⟨N2, hN2⟩ := hg δ hδ
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have heq : (f n + g n) - (L1 + L2) = (f n - L1) + (g n - L2) := by
    rw [R.sub_eq_add_neg, R.neg_add, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.add_assoc, ← R.add_assoc (g n), R.add_comm (g n) (-L1),
        R.add_assoc (-L1), ← R.add_assoc]
  rw [heq]
  have hsum : R.abs (f n - L1) + R.abs (g n - L2) < R.ofQ ε := by
    rw [← hδ2, R.ofQ_add]
    exact R.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  exact R.lt_of_le_of_lt (R.abs_add _ _) hsum

theorem TendsTo.sub {f g : Nat → R} {L1 L2 : R}
    (hf : TendsTo f L1) (hg : TendsTo g L2) : TendsTo (fun n => f n - g n) (L1 - L2) := by
  have hg' : TendsTo (fun n => -g n) (-L2) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hg ε hε
    refine ⟨N, fun n hn => ?_⟩
    have heq : (-g n) - (-L2) = -(g n - L2) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
    rw [heq, R.abs_neg]; exact hN n hn
  exact TendsTo.add hf hg'

theorem TendsTo.mul {f g : Nat → R} {L1 L2 : R}
    (hf : TendsTo f L1) (hg : TendsTo g L2) : TendsTo (fun n => f n * g n) (L1 * L2) := by
  intro ε hε
  obtain ⟨M1, hM1⟩ := R.exists_nat_gt (R.abs L1 + 1)
  obtain ⟨M2, hM2⟩ := R.exists_nat_gt (R.abs L2 + 1)
  let B : Nat := Nat.max M1 M2 + 1
  have hBpos : (0 : Q) < Q.ofNat B := by change (0 : Int) * 1 < ↑B * 1; omega
  have hM1le : M1 ≤ B := Nat.le_trans (Nat.le_max_left M1 M2) (Nat.le_succ _)
  have hM2lt : M2 < B := Nat.lt_succ_of_le (Nat.le_max_right M1 M2)
  have hB1 : R.abs L1 + 1 < R.ofQ (Q.ofNat B) :=
    R.lt_of_lt_of_le hM1 (R.ofQ_le (Q.ofNat_le_ofNat.mpr hM1le))
  have h1posQ : (0 : Q) < (1 : Q) := by change (0 : Int) * 1 < 1 * 1; omega
  have hB2 : R.abs L2 < R.ofQ (Q.ofNat B) := by
    have hlt : R.abs L2 < R.abs L2 + 1 := by
      have h01 : (0 : R) < (1 : R) := R.ofQ_lt h1posQ
      have := R.add_lt_add_right h01 (R.abs L2)
      rwa [R.zero_add, R.add_comm] at this
    exact R.lt_trans (R.lt_trans hlt hM2) (R.ofQ_lt (Q.ofNat_lt_ofNat.mpr hM2lt))
  obtain ⟨δ, hδ, hδ2⟩ := Q.half_pos hε
  have hδB_pos : (0 : Q) < δ * Q.invPos (Q.ofNat B) hBpos :=
    Q.mul_pos hδ (Q.invPos_pos _ hBpos)
  obtain ⟨δ1, hδ1_pos, hδ1_le1, hδ1_le2⟩ := Q.min_pos h1posQ hδB_pos
  obtain ⟨N1, hN1⟩ := hf δ1 hδ1_pos
  obtain ⟨N2, hN2⟩ := hg (δ * Q.invPos (Q.ofNat B) hBpos) hδB_pos
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : f n * g n - L1 * L2 = f n * (g n - L2) + (f n - L1) * L2 := by
    rw [R.mul_sub, R.sub_mul, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.add_assoc, ← R.add_assoc (-(f n * L2)), R.neg_add_cancel, R.zero_add]
  rw [heq]
  have hfn_bound : R.abs (f n) ≤ R.ofQ (Q.ofNat B) := by
    have htri : R.abs (f n) ≤ R.abs (f n - L1) + R.abs L1 := by
      have : f n = (f n - L1) + L1 := (R.sub_add_cancel _ _).symm
      conv => lhs; rw [this]
      exact R.abs_add _ _
    have h1' : R.abs (f n - L1) ≤ 1 := R.le_trans (R.le_of_lt h1) (R.ofQ_le hδ1_le1)
    have hsum := R.add_le_add h1' (R.le_refl (R.abs L1))
    rw [R.add_comm 1 (R.abs L1)] at hsum
    exact R.le_trans (R.le_trans htri hsum) (R.le_of_lt hB1)
  have hBmul : R.ofQ (Q.ofNat B) * R.ofQ (δ * Q.invPos (Q.ofNat B) hBpos) = R.ofQ δ := by
    rw [← R.ofQ_mul, Q.mul_comm (Q.ofNat B), Q.mul_assoc, Q.invPos_mul _ hBpos, Q.mul_one]
  have hp1 : R.abs (f n * (g n - L2)) < R.ofQ δ := by
    rw [R.abs_mul]
    have hle := R.mul_le_mul_of_nonneg_right (R.abs_nonneg (g n - L2)) hfn_bound
    have hlt := R.mul_lt_mul_of_pos_left (R.ofQ_lt hBpos) h2
    rw [hBmul] at hlt
    exact R.lt_of_le_of_lt hle hlt
  have hp2 : R.abs ((f n - L1) * L2) < R.ofQ δ := by
    rw [R.abs_mul]
    have h1'' : R.abs (f n - L1) < R.ofQ (δ * Q.invPos (Q.ofNat B) hBpos) :=
      R.lt_of_lt_of_le h1 (R.ofQ_le hδ1_le2)
    have hle := R.mul_le_mul_of_nonneg_left (R.abs_nonneg (f n - L1)) (R.le_of_lt hB2)
    have hlt := R.mul_lt_mul_of_pos_right (R.ofQ_lt hBpos) h1''
    rw [R.mul_comm (R.ofQ (δ * Q.invPos (Q.ofNat B) hBpos)) (R.ofQ (Q.ofNat B)), hBmul] at hlt
    exact R.lt_of_le_of_lt hle hlt
  rw [← hδ2, R.ofQ_add]
  exact R.lt_of_le_of_lt (R.abs_add _ _) (R.add_lt_add hp1 hp2)

theorem TendsTo.abs_le_of_eventually {f : Nat → R} {L c : R}
    (hf : TendsTo f L) (N0 : Nat) (h : ∀ n : Nat, N0 ≤ n → R.abs (f n) ≤ c) :
    R.abs L ≤ c := by
  rw [R.abs_le]
  constructor
  · exact TendsTo.ge_of_eventually_ge hf N0 (fun n hn => (R.abs_le.mp (h n hn)).1)
  · exact TendsTo.le_of_eventually_le hf N0 (fun n hn => (R.abs_le.mp (h n hn)).2)

/-! ## Section 3: Exponential Function `R.exp` and Derivatives `HasDerivAt` -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

def R.pow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => R.pow x n * x

theorem R.pow_zero (x : R) : R.pow x 0 = 1 := rfl
theorem R.pow_succ (x : R) (n : Nat) : R.pow x (n + 1) = R.pow x n * x := rfl

theorem R.pow_nonneg {x : R} (hx : (0 : R) ≤ x) : ∀ n : Nat, (0 : R) ≤ R.pow x n
  | 0 => R.le_of_lt (R.ofQ_lt (by change (0 : Int) * 1 < 1 * 1; omega))
  | n + 1 => R.mul_nonneg (R.pow_nonneg hx n) hx

theorem R.abs_pow (x : R) : ∀ n : Nat, R.abs (R.pow x n) = R.pow (R.abs x) n
  | 0 => R.abs_of_nonneg (R.le_of_lt (R.ofQ_lt (by change (0 : Int) * 1 < 1 * 1; omega)))
  | n + 1 => by rw [R.pow_succ, R.abs_mul, R.abs_pow x n, R.pow_succ]

def invFact (k : Nat) : R := R.ofQ (Q.mk 1 (fact k) (fact_pos k))

theorem invFact_pos (k : Nat) : (0 : R) < invFact k :=
  R.ofQ_lt (Q.mk_pos 1 (fact k) (by omega) (fact_pos k))

theorem invFact_succ_mul (n : Nat) :
    R.ofNat (n + 1) * invFact (n + 1) = invFact n := by
  change R.ofQ (Q.ofNat (n + 1)) * R.ofQ (Q.mk 1 ((n + 1) * fact n) (fact_pos (n + 1))) =
         R.ofQ (Q.mk 1 (fact n) (fact_pos n))
  rw [← R.ofQ_mul]
  congr 1
  apply Quotient.sound
  change (↑(n + 1) * (1 : Int)) * ↑(fact n) = 1 * ↑(1 * ((n + 1) * fact n))
  simp only [Int.mul_one, Int.one_mul, Nat.one_mul, Int.natCast_mul]

def expTerm (x : R) (k : Nat) : R := invFact k * R.pow x k

theorem expTerm_zero (x : R) : expTerm x 0 = 1 := by
  unfold expTerm invFact fact R.pow
  rw [R.mul_one]; rfl

theorem expTerm_succ_mul (x : R) (n : Nat) :
    R.ofNat (n + 1) * expTerm x (n + 1) = x * expTerm x n := by
  unfold expTerm
  rw [R.pow_succ, ← R.mul_assoc (R.ofNat (n + 1)), invFact_succ_mul n,
      ← R.mul_assoc (invFact n), R.mul_comm (invFact n * R.pow x n) x]

theorem expTerm_abs (x : R) (k : Nat) : R.abs (expTerm x k) = expTerm (R.abs x) k := by
  unfold expTerm
  rw [R.abs_mul, R.abs_of_nonneg (R.le_of_lt (invFact_pos k)), R.abs_pow]

theorem expTerm_nonneg {x : R} (hx : (0 : R) ≤ x) (k : Nat) : (0 : R) ≤ expTerm x k :=
  R.mul_nonneg (R.le_of_lt (invFact_pos k)) (R.pow_nonneg hx k)

def sumN (f : Nat → R) : Nat → R
  | 0 => f 0
  | n + 1 => sumN f n + f (n + 1)

theorem sumN_add (f g : Nat → R) : ∀ n : Nat,
    sumN (fun k => f k + g k) n = sumN f n + sumN g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumN, sumN_add f g n]
    rw [R.add_assoc, ← R.add_assoc (sumN g n), R.add_comm (sumN g n) (f (n + 1)),
        R.add_assoc (f (n + 1)), ← R.add_assoc]

theorem sumN_mul_left (c : R) (f : Nat → R) : ∀ n : Nat,
    c * sumN f n = sumN (fun k => c * f k) n
  | 0 => rfl
  | n + 1 => by simp only [sumN, R.mul_add, sumN_mul_left c f n]

theorem sumN_le_sumN {f g : Nat → R} (h : ∀ k, f k ≤ g k) : ∀ n : Nat,
    sumN f n ≤ sumN g n
  | 0 => h 0
  | n + 1 => R.add_le_add (sumN_le_sumN h n) (h (n + 1))

theorem abs_sumN_le (f : Nat → R) : ∀ n : Nat,
    R.abs (sumN f n) ≤ sumN (fun k => R.abs (f k)) n
  | 0 => R.le_refl _
  | n + 1 => R.le_trans (R.abs_add _ _) (R.add_le_add (abs_sumN_le f n) (R.le_refl _))

theorem sumN_congr {f g : Nat → R} (n : Nat) (h : ∀ k, k ≤ n → f k = g k) :
    sumN f n = sumN g n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumN]
    rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (n + 1) (Nat.le_refl _)]

def expPartial (x : R) (n : Nat) : R := sumN (expTerm x) n

theorem R.ofNat_mul_inv (n : Nat) :
    R.ofQ (Q.mk 1 (n + 1) (by omega)) * R.ofNat (n + 1) = 1 := by
  change R.ofQ (Q.mk 1 (n + 1) (by omega)) * R.ofQ (Q.ofNat (n + 1)) = R.ofQ 1
  rw [← R.ofQ_mul]
  congr 1
  apply Quotient.sound
  change (1 * (↑(n + 1) : Int)) * 1 = 1 * ↑((n + 1) * 1)
  omega

theorem R.cancel_ofNat_succ {n : Nat} {a b : R}
    (h : R.ofNat (n + 1) * a = R.ofNat (n + 1) * b) : a = b := by
  have h1 := congrArg (fun z => R.ofQ (Q.mk 1 (n + 1) (by omega)) * z) h
  rwa [← R.mul_assoc, ← R.mul_assoc, R.ofNat_mul_inv n, R.one_mul, R.one_mul] at h1

theorem R.ofNat_add (m n : Nat) : R.ofNat (m + n) = R.ofNat m + R.ofNat n := by
  change R.ofQ (Q.ofNat (m + n)) = R.ofQ (Q.ofNat m) + R.ofQ (Q.ofNat n)
  rw [← R.ofQ_add, Q.ofNat_add]

theorem expTerm_add (x y : R) : ∀ n : Nat,
    expTerm (x + y) n = sumN (fun k => expTerm x k * expTerm y (n - k)) n
  | 0 => by simp only [sumN, Nat.sub_zero, expTerm_zero, R.mul_one]
  | n + 1 => by
    apply R.cancel_ofNat_succ (n := n)
    rw [expTerm_succ_mul (x + y) n, expTerm_add x y n, R.add_mul,
        sumN_mul_left x, sumN_mul_left y, sumN_mul_left (R.ofNat (n + 1))]
    -- Split (n + 1) * f(k) = k * f(k) + (n + 1 - k) * f(k)
    have hsplit : sumN (fun k => R.ofNat (n + 1) * (expTerm x k * expTerm y (n + 1 - k))) (n + 1) =
        sumN (fun k => R.ofNat k * (expTerm x k * expTerm y (n + 1 - k))) (n + 1) +
        sumN (fun k => R.ofNat (n + 1 - k) * (expTerm x k * expTerm y (n + 1 - k))) (n + 1) := by
      rw [← sumN_add]
      apply sumN_congr
      intro k hk
      have hkn : k + (n + 1 - k) = n + 1 := Nat.add_sub_of_le hk
      rw [← R.add_mul, ← R.ofNat_add, hkn]
    rw [hsplit]
    have hfirst : sumN (fun k => R.ofNat k * (expTerm x k * expTerm y (n + 1 - k))) (n + 1) =
        sumN (fun j => x * (expTerm x j * expTerm y (n - j))) n := by
      -- Peel k = 0 (which is 0), shift k = j + 1
      have hshift : ∀ m : Nat, m ≤ n →
          sumN (fun k => R.ofNat k * (expTerm x k * expTerm y (n + 1 - k))) (m + 1) =
          sumN (fun j => x * (expTerm x j * expTerm y (n - j))) m := by
        intro m
        induction m with
        | zero =>
          intro _
          simp only [sumN]
          have h0 : R.ofNat 0 * (expTerm x 0 * expTerm y (n + 1 - 0)) = 0 := R.zero_mul _
          rw [h0, R.zero_add, ← R.mul_assoc (R.ofNat 1), expTerm_succ_mul x 0]
          have hsub : n + 1 - 1 = n - 0 := by omega
          rw [hsub, R.mul_assoc]
        | succ m ih =>
          intro hm
          change sumN (fun k => R.ofNat k * (expTerm x k * expTerm y (n + 1 - k))) (m + 1) +
            R.ofNat (m + 2) * (expTerm x (m + 2) * expTerm y (n + 1 - (m + 2))) =
            sumN (fun j => x * (expTerm x j * expTerm y (n - j))) m +
            x * (expTerm x (m + 1) * expTerm y (n - (m + 1)))
          rw [ih (Nat.le_of_succ_le hm), ← R.mul_assoc (R.ofNat (m + 2)), expTerm_succ_mul x (m + 1)]
          have hsub : n + 1 - (m + 2) = n - (m + 1) := by omega
          rw [hsub, R.mul_assoc]
      exact hshift n (Nat.le_refl n)
    have hsecond : sumN (fun k => R.ofNat (n + 1 - k) * (expTerm x k * expTerm y (n + 1 - k))) (n + 1) =
        sumN (fun k => y * (expTerm x k * expTerm y (n - k))) n := by
      simp only [sumN]
      have hlast : R.ofNat (n + 1 - (n + 1)) * (expTerm x (n + 1) * expTerm y (n + 1 - (n + 1))) = 0 := by
        rw [Nat.sub_self]; exact R.zero_mul _
      rw [hlast, R.add_zero]
      apply sumN_congr
      intro k hk
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, ← R.mul_assoc, R.mul_comm (R.ofNat (n - k + 1)) (expTerm x k), R.mul_assoc,
          expTerm_succ_mul y (n - k), ← R.mul_assoc, R.mul_comm (expTerm x k) y, R.mul_assoc]
    rw [hfirst, hsecond]

/-! ### Geometric Tail Bound and Cauchyness of `expPartial` -/

theorem two_pow_ge_succ : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_ge_succ n
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ]; omega
    omega

def halfQ : Q := Q.mk 1 2 (by omega)
def halfR : R := R.ofQ halfQ

theorem halfR_pos : (0 : R) < halfR := R.ofQ_lt (Q.mk_pos 1 2 (by omega) (by omega))
theorem halfR_nonneg : (0 : R) ≤ halfR := R.le_of_lt halfR_pos

theorem two_mul_halfR : (2 : R) * halfR = 1 := by
  change R.ofQ (Q.ofNat 2) * R.ofQ halfQ = R.ofQ 1
  rw [← R.ofQ_mul]; congr 1
  apply Quotient.sound
  change (2 * (1 : Int)) * 1 = 1 * ↑(1 * 2)
  omega

theorem halfR_pow_eq (k : Nat) :
    R.pow halfR k = R.ofQ (Q.mk 1 (2 ^ k) (Nat.pow_pos (by omega))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [R.pow_succ, ih]
    change R.ofQ (Q.mk 1 (2 ^ k) _) * R.ofQ halfQ = R.ofQ (Q.mk 1 (2 ^ (k + 1)) _)
    rw [← R.ofQ_mul]
    exact congrArg R.ofQ (Quotient.sound (by
      change (1 * (1 : Int)) * ↑(2 ^ (k + 1)) = 1 * ↑(2 ^ k * 2)
      simp only [Int.one_mul]
      exact congrArg Nat.cast (Nat.pow_succ 2 k)))

theorem halfR_pow_le_inv (k : Nat) : R.pow halfR k ≤ R.ofQ (Q.mk 1 (k + 1) (by omega)) := by
  rw [halfR_pow_eq k]
  apply R.ofQ_le
  exact Q.mk_le_mk_of_den (by omega) (Nat.pow_pos (by omega)) (two_pow_ge_succ k)

theorem geom_half_sum (n : Nat) :
    sumN (fun k => R.pow halfR k) n + R.pow halfR n = 2 := by
  induction n with
  | zero =>
    simp only [sumN, R.pow_zero]
    change R.ofQ (Q.ofNat 1) + R.ofQ (Q.ofNat 1) = R.ofQ (Q.ofNat 2)
    rw [← R.ofQ_add, ← Q.ofNat_add]
  | succ n ih =>
    simp only [sumN]
    rw [R.add_assoc]
    have hdouble : R.pow halfR (n + 1) + R.pow halfR (n + 1) = R.pow halfR n := by
      rw [R.pow_succ]
      have h2 : R.pow halfR n * halfR + R.pow halfR n * halfR = R.pow halfR n * ((2 : R) * halfR) := by
        rw [← R.mul_add]
        congr 1
        have h11 : (1 : R) + 1 = 2 := by
          change R.ofQ (Q.ofNat 1) + R.ofQ (Q.ofNat 1) = R.ofQ (Q.ofNat 2)
          rw [← R.ofQ_add, ← Q.ofNat_add]
        rw [← h11, R.add_mul, R.one_mul]
      rw [h2, two_mul_halfR, R.mul_one]
    rw [hdouble]; exact ih

theorem expTerm_ratio_le_half (x : R) (M : Nat) (hM : R.abs x ≤ R.ofNat M)
    (k : Nat) (hk : 2 * M ≤ k) :
    expTerm (R.abs x) (k + 1) ≤ halfR * expTerm (R.abs x) k := by
  have h1 : R.ofNat (k + 1) * expTerm (R.abs x) (k + 1) = R.abs x * expTerm (R.abs x) k :=
    expTerm_succ_mul (R.abs x) k
  have h2 : R.abs x * expTerm (R.abs x) k ≤ R.ofNat M * expTerm (R.abs x) k :=
    R.mul_le_mul_of_nonneg_right (expTerm_nonneg (R.abs_nonneg x) k) hM
  have h3 : (2 : R) * R.ofNat M ≤ R.ofNat (k + 1) := by
    have : R.ofNat (2 * M) ≤ R.ofNat (k + 1) :=
      R.ofQ_le (Q.ofNat_le_ofNat.mpr (by omega))
    have hmul : (2 : R) * R.ofNat M = R.ofNat (2 * M) := by
      change R.ofQ (Q.ofNat 2) * R.ofQ (Q.ofNat M) = R.ofQ (Q.ofNat (2 * M))
      rw [← R.ofQ_mul, Q.ofNat_mul]
    rwa [hmul]
  have h4 : R.ofNat M ≤ R.ofNat (k + 1) * halfR := by
    have hle := R.mul_le_mul_of_nonneg_right halfR_nonneg h3
    rw [R.mul_comm (2 : R) (R.ofNat M), R.mul_assoc, two_mul_halfR, R.mul_one] at hle
    exact hle
  have h5 : R.ofNat (k + 1) * expTerm (R.abs x) (k + 1) ≤
      R.ofNat (k + 1) * (halfR * expTerm (R.abs x) k) := by
    rw [h1, ← R.mul_assoc]
    exact R.le_trans h2 (R.mul_le_mul_of_nonneg_right (expTerm_nonneg (R.abs_nonneg x) k) h4)
  have hinv_nonneg : (0 : R) ≤ R.ofQ (Q.mk 1 (k + 1) (by omega)) :=
    R.le_of_lt (R.ofQ_lt (Q.mk_pos 1 (k + 1) (by omega) (by omega)))
  have h6 := R.mul_le_mul_of_nonneg_left hinv_nonneg h5
  rwa [← R.mul_assoc, ← R.mul_assoc, R.ofNat_mul_inv k, R.one_mul, R.one_mul] at h6

theorem expTerm_tail_decay (x : R) (M : Nat) (hM : R.abs x ≤ R.ofNat M) :
    ∀ j : Nat, expTerm (R.abs x) (2 * M + j) ≤ expTerm (R.abs x) (2 * M) * R.pow halfR j
  | 0 => by rw [Nat.add_zero, R.pow_zero, R.mul_one]; exact R.le_refl _
  | j + 1 => by
    have hstep := expTerm_ratio_le_half x M hM (2 * M + j) (by omega)
    have ih := expTerm_tail_decay x M hM j
    have hmul := R.mul_le_mul_of_nonneg_left halfR_nonneg ih
    have hidx : 2 * M + (j + 1) = (2 * M + j) + 1 := by omega
    rw [hidx, R.pow_succ, ← R.mul_assoc]
    rw [R.mul_comm halfR (expTerm (R.abs x) (2 * M) * R.pow halfR j)] at hmul
    exact R.le_trans hstep hmul

theorem expPartial_diff_le (x : R) (M : Nat) (hM : R.abs x ≤ R.ofNat M) :
    ∀ n d : Nat, 2 * M ≤ n →
      R.abs (expPartial x (n + d) - expPartial x n) ≤
        (2 : R) * expTerm (R.abs x) (2 * M) * R.pow halfR (n - 2 * M) := by
  intro n d hn
  -- Prove stronger bound by induction on d: ≤ (2 - 2*(1/2)^d) * C * (1/2)^(n - 2M)
  have hstrong : ∀ d : Nat,
      R.abs (expPartial x (n + d) - expPartial x n) +
        (2 : R) * expTerm (R.abs x) (2 * M) * R.pow halfR (n - 2 * M + d) ≤
        (2 : R) * expTerm (R.abs x) (2 * M) * R.pow halfR (n - 2 * M) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero, R.sub_self, R.abs_zero, R.zero_add]
      exact R.le_refl _
    | succ d ih =>
      have hdiff : expPartial x (n + (d + 1)) - expPartial x n =
          (expPartial x (n + d) - expPartial x n) + expTerm x (n + d + 1) := by
        have : n + (d + 1) = (n + d) + 1 := by omega
        rw [this]; unfold expPartial; simp only [sumN]
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
            R.add_comm (expTerm x (n + d + 1)) (-sumN (expTerm x) n), ← R.add_assoc]
      rw [hdiff]
      have htri := R.abs_add (expPartial x (n + d) - expPartial x n) (expTerm x (n + d + 1))
      rw [expTerm_abs] at htri
      have hidx : n + d + 1 = 2 * M + (n - 2 * M + d + 1) := by omega
      have hterm := expTerm_tail_decay x M hM (n - 2 * M + d + 1)
      rw [← hidx] at hterm
      -- C * (1/2)^(k+1) + 2 * C * (1/2)^(k+1) ... wait: we want:
      -- expTerm |x| (n+d+1) + 2 * C * (1/2)^(k+1) ≤ 2 * C * (1/2)^k!
      -- Indeed, C * (1/2)^(k+1) + 2 * C * (1/2)^(k+1) = 3/2 * C * (1/2)^k ≤ 2 * C * (1/2)^k!
      -- Even simpler: C * (1/2)^(k+1) = (1/2) * C * (1/2)^k, and 2*C*(1/2)^(k+1) = C*(1/2)^k,
      -- so sum is (3/2)*C*(1/2)^k ≤ 2*C*(1/2)^k!
      let C := expTerm (R.abs x) (2 * M)
      let k := n - 2 * M + d
      have hC : (0 : R) ≤ C := expTerm_nonneg (R.abs_nonneg x) (2 * M)
      have hp : (0 : R) ≤ R.pow halfR k := R.pow_nonneg halfR_nonneg k
      have h2half : (2 : R) * (C * R.pow halfR (k + 1)) = C * R.pow halfR k := by
        rw [R.pow_succ, R.mul_comm (2 : R), R.mul_assoc C, R.mul_assoc (R.pow halfR k),
            R.mul_comm halfR 2, two_mul_halfR, R.mul_one]
      have hC_le : C * R.pow halfR (k + 1) ≤ C * R.pow halfR k := by
        rw [R.pow_succ, ← R.mul_assoc]
        have hhalf_le1 : halfR ≤ 1 := R.ofQ_le (by change (1 : Int) * 1 ≤ 1 * 2; omega)
        have := R.mul_le_mul_of_nonneg_left (R.mul_nonneg hC hp) hhalf_le1
        rwa [R.mul_one] at this
      have hcomb : expTerm (R.abs x) (n + d + 1) + (2 : R) * C * R.pow halfR (k + 1) ≤
          (2 : R) * C * R.pow halfR k := by
        have h1' : (2 : R) * C * R.pow halfR (k + 1) = C * R.pow halfR k := by
          rw [R.mul_assoc (2 : R) C]; exact h2half
        rw [h1']
        have h2' : (2 : R) * C * R.pow halfR k = C * R.pow halfR k + C * R.pow halfR k := by
          have h11 : (1 : R) + 1 = 2 := by
            change R.ofQ (Q.ofNat 1) + R.ofQ (Q.ofNat 1) = R.ofQ (Q.ofNat 2)
            rw [← R.ofQ_add, ← Q.ofNat_add]
          rw [← h11, R.add_mul, R.one_mul, R.add_mul]
        rw [h2']
        exact R.add_le_add (R.le_trans hterm hC_le) (R.le_refl _)
      have hstep1 := R.add_le_add htri (R.le_refl ((2 : R) * C * R.pow halfR (n - 2 * M + (d + 1))))
      have hidx2 : n - 2 * M + (d + 1) = k + 1 := by omega
      rw [hidx2, R.add_assoc] at hstep1
      exact R.le_trans (R.le_trans hstep1 (R.add_le_add (R.le_refl _) hcomb)) ih
  have hnonneg : (0 : R) ≤ (2 : R) * expTerm (R.abs x) (2 * M) * R.pow halfR (n - 2 * M + d) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (by change (0 : Int) * 1 ≤ 2 * 1; omega))
      (expTerm_nonneg (R.abs_nonneg x) (2 * M))) (R.pow_nonneg halfR_nonneg _)
  have hle := hstrong d
  have h0 := R.add_le_add (R.le_refl (R.abs (expPartial x (n + d) - expPartial x n))) hnonneg
  rw [R.add_zero] at h0
  exact R.le_trans h0 hle

theorem expPartial_isCauchy (x : R) : IsRCauchy (expPartial x) := by
  intro ε hε
  obtain ⟨M, hM⟩ := R.exists_nat_gt (R.abs x)
  obtain ⟨K, hK⟩ := R.exists_nat_gt ((2 : R) * expTerm (R.abs x) (2 * M))
  have hKpos : (0 : Q) < Q.ofNat (K + 1) := by change (0 : Int) * 1 < ↑(K + 1) * 1; omega
  have hεK : (0 : Q) < ε * Q.invPos (Q.ofNat (K + 1)) hKpos :=
    Q.mul_pos hε (Q.invPos_pos _ hKpos)
  obtain ⟨L, hL⟩ := Q.exists_inv_nat_lt hεK
  refine ⟨2 * M + L, fun m n hm hn => ?_⟩
  have hbound : ∀ p q : Nat, 2 * M + L ≤ p → p ≤ q →
      R.abs (expPartial x q - expPartial x p) < R.ofQ ε := by
    intro p q hp hpq
    have hqd : q = p + (q - p) := (Nat.add_sub_of_le hpq).symm
    rw [hqd]
    have h1 := expPartial_diff_le x M (R.le_of_lt hM) p (q - p) (by omega)
    have h2 : R.pow halfR (p - 2 * M) ≤ R.ofQ (Q.mk 1 (L + 1) (by omega)) :=
      R.le_trans (halfR_pow_le_inv (p - 2 * M))
        (R.ofQ_le (Q.mk_le_mk_of_den (by omega) (by omega) (by omega)))
    have hKlt : (2 : R) * expTerm (R.abs x) (2 * M) < R.ofQ (Q.ofNat (K + 1)) :=
      R.lt_trans hK (R.ofQ_lt (Q.ofNat_lt_ofNat.mpr (Nat.lt_succ_self K)))
    have h3 : (2 : R) * expTerm (R.abs x) (2 * M) * R.pow halfR (p - 2 * M) ≤
        R.ofQ (Q.ofNat (K + 1)) * R.ofQ (Q.mk 1 (L + 1) (by omega)) :=
      R.le_trans (R.mul_le_mul_of_nonneg_right (R.pow_nonneg halfR_nonneg _) (R.le_of_lt hKlt))
        (R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.ofQ_lt hKpos)) h2)
    have h4 : R.ofQ (Q.ofNat (K + 1)) * R.ofQ (Q.mk 1 (L + 1) (by omega)) < R.ofQ ε := by
      rw [← R.ofQ_mul]
      apply R.ofQ_lt
      have := Q.mul_lt_mul_of_pos_left hKpos hL
      rwa [Q.mul_comm (Q.ofNat (K + 1)) (ε * _), Q.mul_assoc,
           Q.invPos_mul _ hKpos, Q.mul_one] at this
    exact R.lt_of_le_of_lt (R.le_trans h1 h3) h4
  rcases Nat.le_total m n with hmn | hnm
  · rw [R.abs_sub_comm]; exact hbound m n hm hmn
  · exact hbound n m hn hnm

noncomputable def R.exp (x : R) : R :=
  Classical.choose (R.cauchy_complete (expPartial_isCauchy x))

theorem expPartial_tendsTo (x : R) : TendsTo (expPartial x) (R.exp x) :=
  Classical.choose_spec (R.cauchy_complete (expPartial_isCauchy x))

theorem R.exp_zero : R.exp 0 = 1 := by
  have h1 : TendsTo (expPartial 0) 1 := by
    have heq : ∀ n : Nat, expPartial 0 n = 1 := by
      intro n
      induction n with
      | zero => exact expTerm_zero 0
      | succ n ih =>
        unfold expPartial at ih ⊢
        simp only [sumN]
        rw [ih]; unfold expTerm; rw [R.pow_succ, R.mul_zero, R.mul_zero, R.add_zero]
    intro ε hε
    refine ⟨0, fun n _ => ?_⟩
    rw [heq n, R.sub_self, R.abs_zero]; exact R.ofQ_lt hε
  exact TendsTo.unique (expPartial_tendsTo 0) h1

/-! ### Cauchy Product Proof of `R.exp_add` -/

theorem sumN_swap (f : Nat → Nat → R) (N : Nat) :
    sumN (fun n => sumN (fun k => f k (n - k)) n) N =
    sumN (fun k => sumN (fun j => f k j) (N - k)) N := by
  induction N with
  | zero => simp only [sumN, Nat.sub_zero]
  | succ N ih =>
    change sumN (fun n => sumN (fun k => f k (n - k)) n) N +
           sumN (fun k => f k (N + 1 - k)) (N + 1) =
           sumN (fun k => sumN (fun j => f k j) (N + 1 - k)) N +
           sumN (fun j => f (N + 1) j) (N + 1 - (N + 1))
    rw [ih]
    have hlast : sumN (fun j => f (N + 1) j) (N + 1 - (N + 1)) = f (N + 1) 0 := by
      rw [Nat.sub_self]; rfl
    rw [hlast]
    have hpeel : sumN (fun k => f k (N + 1 - k)) (N + 1) =
        sumN (fun k => f k (N + 1 - k)) N + f (N + 1) 0 := by
      change sumN (fun k => f k (N + 1 - k)) N + f (N + 1) (N + 1 - (N + 1)) = _
      rw [Nat.sub_self]
    rw [hpeel, ← R.add_assoc, ← sumN_add]
    congr 1
    apply sumN_congr
    intro k hk
    have hsub : N + 1 - k = (N - k) + 1 := by omega
    rw [hsub]; rfl

theorem expPartial_mul_sub_expPartial_add_le (x y : R) (N : Nat) :
    R.abs (expPartial x N * expPartial y N - expPartial (x + y) N) ≤
    expPartial (R.abs x + R.abs y) (2 * N) - expPartial (R.abs x + R.abs y) N := by
  -- Define g(k, j) = expTerm x k * expTerm y j
  -- expPartial x N * expPartial y N = sum_{k=0}^N sum_{j=0}^N g(k, j)
  -- expPartial (x + y) N = sum_{k=0}^N sum_{j=0}^{N - k} g(k, j)
  -- Difference = sum_{k=0}^N (sum_{j=0}^N g(k, j) - sum_{j=0}^{N - k} g(k, j))
  have hprod : ∀ a b : R,
      expPartial a N * expPartial b N =
      sumN (fun k => sumN (fun j => expTerm a k * expTerm b j) N) N := by
    intro a b
    unfold expPartial
    have hmulR : ∀ m : Nat, sumN (expTerm a) m * sumN (expTerm b) N =
        sumN (fun k => expTerm a k * sumN (expTerm b) N) m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => simp only [sumN, R.add_mul, ih]
    rw [hmulR N]
    apply sumN_congr
    intro k _
    exact sumN_mul_left (expTerm a k) (expTerm b) N
  have hadd_eq : ∀ a b : R, ∀ M : Nat,
      expPartial (a + b) M =
      sumN (fun k => sumN (fun j => expTerm a k * expTerm b j) (M - k)) M := by
    intro a b M
    unfold expPartial
    rw [← sumN_swap (fun k j => expTerm a k * expTerm b j) M]
    apply sumN_congr
    intro n _
    exact expTerm_add a b n
  -- Tail of a sum: for p ≤ q, sumN f q - sumN f p
  have htail_abs : ∀ (f : Nat → R) (p q : Nat), p ≤ q →
      R.abs (sumN f q - sumN f p) ≤ sumN (fun j => R.abs (f j)) q - sumN (fun j => R.abs (f j)) p := by
    intro f p q hpq
    have hqd : q = p + (q - p) := (Nat.add_sub_of_le hpq).symm
    rw [hqd]
    generalize q - p = d
    induction d with
    | zero => simp only [Nat.add_zero, R.sub_self, R.abs_zero]; exact R.le_refl 0
    | succ d ih =>
      have h1 : sumN f (p + (d + 1)) - sumN f p = (sumN f (p + d) - sumN f p) + f (p + d + 1) := by
        have : p + (d + 1) = (p + d) + 1 := by omega
        rw [this]; simp only [sumN]
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
            R.add_comm (f (p + d + 1)) (-sumN f p), ← R.add_assoc]
      have h2 : sumN (fun j => R.abs (f j)) (p + (d + 1)) - sumN (fun j => R.abs (f j)) p =
          (sumN (fun j => R.abs (f j)) (p + d) - sumN (fun j => R.abs (f j)) p) + R.abs (f (p + d + 1)) := by
        have : p + (d + 1) = (p + d) + 1 := by omega
        rw [this]; simp only [sumN]
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
            R.add_comm (R.abs (f (p + d + 1))) (-sumN (fun j => R.abs (f j)) p), ← R.add_assoc]
      rw [h1, h2]
      exact R.le_trans (R.abs_add _ _) (R.add_le_add ih (R.le_refl _))
  have hsum_sub : ∀ (f g : Nat → R) (m : Nat),
      sumN f m - sumN g m = sumN (fun k => f k - g k) m := by
    intro f g m
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sumN]
      rw [R.sub_eq_add_neg, R.neg_add, R.add_assoc, ← R.add_assoc (f (m + 1)),
          R.add_comm (f (m + 1)) (-sumN g m), ← R.add_assoc, ← R.add_assoc,
          ← R.sub_eq_add_neg (sumN f m), ih, R.add_assoc, ← R.sub_eq_add_neg]
  rw [hprod x y, hadd_eq x y N, hsum_sub]
  have hstep1 : R.abs (sumN (fun k => sumN (fun j => expTerm x k * expTerm y j) N -
      sumN (fun j => expTerm x k * expTerm y j) (N - k)) N) ≤
      sumN (fun k => sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) N -
        sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) (N - k)) N := by
    apply R.le_trans (abs_sumN_le _ N)
    apply sumN_le_sumN
    intro k
    have hle := htail_abs (fun j => expTerm x k * expTerm y j) (N - k) N (Nat.sub_le N k)
    have habs_eq : (fun j => R.abs (expTerm x k * expTerm y j)) =
        (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) := by
      funext j; rw [R.abs_mul, expTerm_abs, expTerm_abs]
    rwa [habs_eq] at hle
  rw [← hsum_sub (fun k => sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) N)
                 (fun k => sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) (N - k)) N,
      ← hprod (R.abs x) (R.abs y), ← hadd_eq (R.abs x) (R.abs y) N] at hstep1
  -- Finally show expPartial |x| N * expPartial |y| N ≤ expPartial (|x| + |y|) (2 * N)
  have hprod_le : expPartial (R.abs x) N * expPartial (R.abs y) N ≤
      expPartial (R.abs x + R.abs y) (2 * N) := by
    rw [hprod (R.abs x) (R.abs y), hadd_eq (R.abs x) (R.abs y) (2 * N)]
    have hmono : ∀ (f : Nat → R), (∀ j, (0 : R) ≤ f j) → ∀ p q : Nat, p ≤ q → sumN f p ≤ sumN f q := by
      intro f hf p q hpq
      have hqd : q = p + (q - p) := (Nat.add_sub_of_le hpq).symm
      rw [hqd]; generalize q - p = d
      induction d with
      | zero => rw [Nat.add_zero]; exact R.le_refl _
      | succ d ih =>
        have : p + (d + 1) = (p + d) + 1 := by omega
        rw [this]; simp only [sumN]
        have := R.add_le_add ih (hf (p + d + 1))
        rwa [R.add_zero] at this
    have hinner : sumN (fun k => sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) N) N ≤
        sumN (fun k => sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) (2 * N - k)) N := by
      have hcongr : ∀ k, k ≤ N →
          sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) N ≤
          sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) (2 * N - k) := by
        intro k hk
        exact hmono _ (fun j => R.mul_nonneg (expTerm_nonneg (R.abs_nonneg x) k)
          (expTerm_nonneg (R.abs_nonneg y) j)) N (2 * N - k) (by omega)
      -- induction on m ≤ N
      have hind : ∀ m : Nat, m ≤ N →
          sumN (fun k => sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) N) m ≤
          sumN (fun k => sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) (2 * N - k)) m := by
        intro m
        induction m with
        | zero => intro hm; exact hcongr 0 hm
        | succ m ih =>
          intro hm; simp only [sumN]
          exact R.add_le_add (ih (Nat.le_of_succ_le hm)) (hcongr (m + 1) hm)
      exact hind N (Nat.le_refl N)
    have houter : sumN (fun k => sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) (2 * N - k)) N ≤
        sumN (fun k => sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) (2 * N - k)) (2 * N) := by
      apply hmono
      · intro k
        have h0 : ∀ m : Nat, (0 : R) ≤ sumN (fun j => expTerm (R.abs x) k * expTerm (R.abs y) j) m := by
          intro m
          induction m with
          | zero => exact R.mul_nonneg (expTerm_nonneg (R.abs_nonneg x) k) (expTerm_nonneg (R.abs_nonneg y) 0)
          | succ m ih =>
            simp only [sumN]
            have := R.add_le_add ih (R.mul_nonneg (expTerm_nonneg (R.abs_nonneg x) k)
              (expTerm_nonneg (R.abs_nonneg y) (m + 1)))
            rwa [R.add_zero] at this
        exact h0 _
      · omega
    exact R.le_trans hinner houter
  have hsub_le := R.add_le_add_right hprod_le (-expPartial (R.abs x + R.abs y) N)
  exact R.le_trans hstep1 hsub_le

theorem R.exp_add (x y : R) : R.exp (x + y) = R.exp x * R.exp y := by
  have hmul : TendsTo (fun n => expPartial x n * expPartial y n) (R.exp x * R.exp y) :=
    TendsTo.mul (expPartial_tendsTo x) (expPartial_tendsTo y)
  have hdiff : TendsTo (fun n => expPartial x n * expPartial y n - expPartial (x + y) n) 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := expPartial_isCauchy (R.abs x + R.abs y) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [R.sub_eq_add_neg]
    have h0n : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
    rw [h0n, R.add_zero]
    have h1 := expPartial_mul_sub_expPartial_add_le x y n
    have h2 := hN (2 * n) n (by omega) hn
    have h3 : expPartial (R.abs x + R.abs y) (2 * n) - expPartial (R.abs x + R.abs y) n ≤
        R.abs (expPartial (R.abs x + R.abs y) (2 * n) - expPartial (R.abs x + R.abs y) n) :=
      R.le_abs_self _
    exact R.lt_of_le_of_lt (R.le_trans h1 h3) h2
  have hsub := TendsTo.sub hmul (expPartial_tendsTo (x + y))
  have heq : R.exp x * R.exp y - R.exp (x + y) = 0 := TendsTo.unique hsub hdiff
  have := congrArg (fun z => z + R.exp (x + y)) heq
  rw [R.sub_add_cancel, R.zero_add] at this
  exact this.symm

theorem R.exp_ge_one_of_nonneg {x : R} (hx : (0 : R) ≤ x) : (1 : R) ≤ R.exp x := by
  apply TendsTo.ge_of_eventually_ge (expPartial_tendsTo x) 0
  intro n _
  have h : ∀ m : Nat, (1 : R) ≤ expPartial x m := by
    intro m
    induction m with
    | zero => unfold expPartial; simp only [sumN, expTerm_zero]; exact R.le_refl 1
    | succ m ih =>
      unfold expPartial at ih ⊢; simp only [sumN]
      have := R.add_le_add ih (expTerm_nonneg hx (m + 1))
      rwa [R.add_zero] at this
  exact h n

theorem R.exp_pos (x : R) : (0 : R) < R.exp x := by
  have h01 : (0 : R) < (1 : R) := R.ofQ_lt (by change (0 : Int) * 1 < 1 * 1; omega)
  rcases R.le_total 0 x with hx | hx
  · exact R.lt_of_lt_of_le h01 (R.exp_ge_one_of_nonneg hx)
  · have hnx : (0 : R) ≤ -x := by
      have := R.neg_le_neg hx
      have h0n : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
      rwa [h0n] at this
    have hge1 : (1 : R) ≤ R.exp (-x) := R.exp_ge_one_of_nonneg hnx
    have hprod : R.exp x * R.exp (-x) = 1 := by
      rw [← R.exp_add, R.add_neg_cancel, R.exp_zero]
    exact Classical.byContradiction fun hnot => by
      have hle0 : R.exp x ≤ 0 := hnot
      have hmul : R.exp x * R.exp (-x) ≤ 0 := by
        have := R.mul_le_mul_of_nonneg_right (R.le_trans (R.le_of_lt h01) hge1) hle0
        rwa [R.zero_mul] at this
      rw [hprod] at hmul
      exact hmul h01

theorem R.exp_le_one_of_nonpos {x : R} (hx : x ≤ 0) : R.exp x ≤ 1 := by
  have hnx : (0 : R) ≤ -x := by
    have := R.neg_le_neg hx
    have h0n : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
    rwa [h0n] at this
  have hge1 : (1 : R) ≤ R.exp (-x) := R.exp_ge_one_of_nonneg hnx
  have hprod : R.exp x * R.exp (-x) = 1 := by
    rw [← R.exp_add, R.add_neg_cancel, R.exp_zero]
  have hle := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.exp_pos x)) hge1
  rwa [R.mul_one, hprod] at hle

/-! ### Approximation `|exp h - 1 - h| ≤ h^2` for `|h| ≤ 1/2` and Bounds on `exp 1` -/

theorem fact_ge_two_pow : ∀ k : Nat, 2 ^ k ≤ fact (k + 1)
  | 0 => by decide
  | k + 1 => by
    have ih := fact_ge_two_pow k
    change 2 ^ (k + 1) ≤ (k + 2) * fact (k + 1)
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
    exact Nat.mul_le_mul (by omega) ih

theorem invFact_le_half_pow (k : Nat) : invFact (k + 1) ≤ R.pow halfR k := by
  rw [halfR_pow_eq k]; unfold invFact
  exact R.ofQ_le (Q.mk_le_mk_of_den (Nat.pow_pos (by omega)) (fact_pos (k + 1)) (fact_ge_two_pow k))

theorem R.exp_approx {h : R} (hh : R.abs h ≤ halfR) :
    R.abs (R.exp h - 1 - h) ≤ h * h := by
  have htends : TendsTo (fun n => expPartial h n - 1 - h) (R.exp h - 1 - h) :=
    TendsTo.sub (TendsTo.sub (expPartial_tendsTo h) (TendsTo.const 1)) (TendsTo.const h)
  apply TendsTo.abs_le_of_eventually htends 1
  intro n hn
  -- For n ≥ 1, expPartial h n - 1 - h = sum_{k=2}^n expTerm h k
  -- Prove |expPartial h (1 + d) - 1 - h| ≤ h^2 * (1 - (1/2)^d) ... even simpler:
  -- |expTerm h (2 + j)| ≤ |h|^2 * (1/2)^(j+1) * (1/2)^j ≤ |h|^2 * (1/2)^(j+1)
  have hnd : n = 1 + (n - 1) := (Nat.add_sub_of_le hn).symm
  rw [hnd]; generalize n - 1 = d
  have hsq : R.abs h * R.abs h = h * h := by
    rw [← R.abs_mul]
    apply R.abs_of_nonneg
    rcases R.le_total 0 h with h0 | h0
    · exact R.mul_nonneg h0 h0
    · have hn0 : (0 : R) ≤ -h := by
        have := R.neg_le_neg h0
        have h0n : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
        rwa [h0n] at this
      have := R.mul_nonneg hn0 hn0
      rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
  have hbound : ∀ d : Nat,
      R.abs (expPartial h (1 + d) - 1 - h) + h * h * R.pow halfR d ≤ h * h := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero, R.pow_zero, R.mul_one]
      have h1 : expPartial h 1 = 1 + h := by
        unfold expPartial; simp only [sumN, expTerm_zero]
        congr 1; unfold expTerm invFact R.pow
        change (1 : R) * ((1 : R) * h) = h
        rw [R.one_mul, R.one_mul]
      rw [h1, R.sub_eq_add_neg (1 + h) 1, R.add_comm (1 : R) h, R.add_assoc,
          R.add_neg_cancel, R.add_zero, R.sub_self, R.abs_zero, R.zero_add]
      exact R.le_refl _
    | succ d ih =>
      have hstep : expPartial h (1 + (d + 1)) - 1 - h =
          (expPartial h (1 + d) - 1 - h) + expTerm h (d + 2) := by
        have hidx : 1 + (d + 1) = (1 + d) + 1 := by omega
        have hidx2 : (1 + d) + 1 = d + 2 := by omega
        rw [hidx]; unfold expPartial; simp only [sumN]; rw [hidx2]
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg]
        -- (S + T) + (-1) + (-h) = (S + (-1) + (-h)) + T
        rw [R.add_assoc (sumN (expTerm h) (1 + d)), R.add_comm (expTerm h (d + 2)) (-1),
            ← R.add_assoc (sumN (expTerm h) (1 + d)), R.add_assoc _ (expTerm h (d + 2)),
            R.add_comm (expTerm h (d + 2)) (-h), ← R.add_assoc]
      rw [hstep]
      have htri := R.abs_add (expPartial h (1 + d) - 1 - h) (expTerm h (d + 2))
      -- Bound |expTerm h (d + 2)| ≤ h * h * halfR^(d + 1)
      have hterm : R.abs (expTerm h (d + 2)) ≤ h * h * R.pow halfR (d + 1) := by
        rw [expTerm_abs]; unfold expTerm
        have hpow_split : R.pow (R.abs h) (d + 2) = h * h * R.pow (R.abs h) d := by
          clear htri hstep ih
          induction d with
          | zero => rw [R.pow_zero, R.mul_one, R.pow_succ, R.pow_succ, R.pow_zero, R.one_mul, hsq]
          | succ d ihd =>
            rw [R.pow_succ, ihd, R.pow_succ, R.mul_assoc]
        rw [hpow_split]
        have h1 : invFact (d + 2) ≤ R.pow halfR (d + 1) := invFact_le_half_pow (d + 1)
        have hpow_le : R.pow (R.abs h) d ≤ 1 := by
          clear htri hstep ih hpow_split h1
          have hhalf1 : halfR ≤ 1 := R.ofQ_le (by change (1 : Int) * 1 ≤ 1 * 2; omega)
          have hle1 : R.abs h ≤ 1 := R.le_trans hh hhalf1
          induction d with
          | zero => rw [R.pow_zero]; exact R.le_refl 1
          | succ d ihd =>
            rw [R.pow_succ]
            have := R.mul_le_mul_of_nonneg_right (R.abs_nonneg h) ihd
            rw [R.one_mul] at this
            exact R.le_trans this hle1
        have hsq_nonneg : (0 : R) ≤ h * h := by rw [← hsq]; exact R.mul_nonneg (R.abs_nonneg h) (R.abs_nonneg h)
        have hmul1 : h * h * R.pow (R.abs h) d ≤ h * h := by
          have := R.mul_le_mul_of_nonneg_left hsq_nonneg hpow_le
          rwa [R.mul_one] at this
        have hmul2 : invFact (d + 2) * (h * h * R.pow (R.abs h) d) ≤ R.pow halfR (d + 1) * (h * h) :=
          R.le_trans (R.mul_le_mul_of_nonneg_left (R.le_of_lt (invFact_pos (d + 2))) hmul1)
            (R.mul_le_mul_of_nonneg_right hsq_nonneg h1)
        rwa [R.mul_comm (R.pow halfR (d + 1)) (h * h)] at hmul2
      have hdouble : h * h * R.pow halfR (d + 1) + h * h * R.pow halfR (d + 1) =
          h * h * R.pow halfR d := by
        rw [R.pow_succ, ← R.mul_assoc (h * h), ← R.mul_add]
        have h2 : halfR + halfR = 1 := by
          change R.ofQ halfQ + R.ofQ halfQ = R.ofQ 1
          rw [← R.ofQ_add]; congr 1
          apply Quotient.sound; change ((1 : Int) * 2 + 1 * 2) * 1 = 1 * ↑(2 * 2); omega
        rw [h2, R.mul_one]
      have hstep2 := R.add_le_add htri (R.le_refl (h * h * R.pow halfR (d + 1)))
      rw [R.add_assoc] at hstep2
      have hstep3 := R.add_le_add (R.le_refl (R.abs (expPartial h (1 + d) - 1 - h)))
        (R.add_le_add hterm (R.le_refl (h * h * R.pow halfR (d + 1))))
      rw [hdouble] at hstep3
      exact R.le_trans (R.le_trans hstep2 hstep3) ih
  have hsq_nonneg : (0 : R) ≤ h * h := by rw [← hsq]; exact R.mul_nonneg (R.abs_nonneg h) (R.abs_nonneg h)
  have htail_nonneg : (0 : R) ≤ h * h * R.pow halfR d :=
    R.mul_nonneg hsq_nonneg (R.pow_nonneg halfR_nonneg d)
  have h0 := R.add_le_add (R.le_refl (R.abs (expPartial h (1 + d) - 1 - h))) htail_nonneg
  rw [R.add_zero] at h0
  exact R.le_trans h0 (hbound d)

theorem R.one_pow : ∀ k : Nat, R.pow (1 : R) k = 1
  | 0 => rfl
  | k + 1 => by rw [R.pow_succ, R.one_pow k, R.mul_one]

theorem R.exp_one_gt_two : (2 : R) < R.exp 1 := by
  have h52 : R.ofQ (Q.mk 5 2 (by omega)) ≤ R.exp 1 := by
    apply TendsTo.ge_of_eventually_ge (expPartial_tendsTo 1) 2
    intro n hn
    have hnd : n = 2 + (n - 2) := (Nat.add_sub_of_le hn).symm
    rw [hnd]; generalize n - 2 = d
    induction d with
    | zero =>
      rw [Nat.add_zero]
      unfold expPartial; simp only [sumN, expTerm_zero]
      have h1 : expTerm 1 1 = R.ofQ (Q.mk 1 1 (by omega)) := by
        unfold expTerm; rw [R.one_pow, R.mul_one]; rfl
      have h2 : expTerm 1 2 = R.ofQ (Q.mk 1 2 (by omega)) := by
        unfold expTerm; rw [R.one_pow, R.mul_one]; rfl
      rw [h1, h2]
      have h11 : (1 : R) + R.ofQ (Q.mk 1 1 (by omega)) = R.ofQ (Q.ofNat 2) := by
        change R.ofQ (Q.ofNat 1) + R.ofQ (Q.mk 1 1 (by omega)) = R.ofQ (Q.ofNat 2)
        rw [← R.ofQ_add]
        exact congrArg R.ofQ (Quotient.sound (by change ((1 : Int) * 1 + 1 * 1) * 1 = 2 * ↑(1 * 1); omega))
      rw [h11]
      change R.ofQ (Q.mk 5 2 (by omega)) ≤ R.ofQ (Q.ofNat 2) + R.ofQ (Q.mk 1 2 (by omega))
      rw [← R.ofQ_add]
      apply R.ofQ_le
      change (5 : Int) * ↑(1 * 2) ≤ (2 * 2 + 1 * 1) * 2
      omega
    | succ d ih =>
      have : 2 + (d + 1) = (2 + d) + 1 := by omega
      rw [this]; unfold expPartial at ih ⊢; simp only [sumN]
      have h01 : (0 : R) ≤ (1 : R) := R.le_of_lt (R.ofQ_lt (by change (0 : Int) * 1 < 1 * 1; omega))
      have := R.add_le_add ih (expTerm_nonneg h01 (2 + d + 1))
      rwa [R.add_zero] at this
  have hlt : (2 : R) < R.ofQ (Q.mk 5 2 (by omega)) :=
    R.ofQ_lt (by change (2 : Int) * 2 < 5 * 1; omega)
  exact R.lt_of_lt_of_le hlt h52

theorem R.exp_one_lt_three : R.exp 1 < (3 : R) := by
  have hle : R.exp 1 ≤ R.ofQ (Q.mk 35 12 (by omega)) := by
    apply TendsTo.le_of_eventually_le (expPartial_tendsTo 1) 3
    intro n hn
    have hnd : n = 3 + (n - 3) := (Nat.add_sub_of_le hn).symm
    rw [hnd]; generalize n - 3 = d
    have hbound : ∀ d : Nat,
        expPartial 1 (3 + d) + R.ofQ (Q.mk 1 4 (by omega)) * R.pow halfR d ≤
        R.ofQ (Q.mk 35 12 (by omega)) := by
      intro d
      induction d with
      | zero =>
        rw [Nat.add_zero, R.pow_zero, R.mul_one]
        unfold expPartial; simp only [sumN, expTerm_zero]
        have h1 : expTerm 1 1 = R.ofQ (Q.mk 1 1 (by omega)) := by
          unfold expTerm; rw [R.one_pow, R.mul_one]; rfl
        have h2 : expTerm 1 2 = R.ofQ (Q.mk 1 2 (by omega)) := by
          unfold expTerm; rw [R.one_pow, R.mul_one]; rfl
        have h3 : expTerm 1 3 = R.ofQ (Q.mk 1 6 (by omega)) := by
          unfold expTerm; rw [R.one_pow, R.mul_one]; rfl
        rw [h1, h2, h3]
        have s1 : (1 : R) + R.ofQ (Q.mk 1 1 (by omega)) = R.ofQ (Q.ofNat 2) := by
          change R.ofQ (Q.ofNat 1) + R.ofQ (Q.mk 1 1 (by omega)) = R.ofQ (Q.ofNat 2)
          rw [← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (by change ((1 : Int) * 1 + 1 * 1) * 1 = 2 * ↑(1 * 1); omega))
        have s2 : R.ofQ (Q.ofNat 2) + R.ofQ (Q.mk 1 2 (by omega)) = R.ofQ (Q.mk 5 2 (by omega)) := by
          rw [← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (by change ((2 : Int) * 2 + 1 * 1) * 2 = 5 * ↑(1 * 2); omega))
        have s3 : R.ofQ (Q.mk 5 2 (by omega)) + R.ofQ (Q.mk 1 6 (by omega)) = R.ofQ (Q.mk 8 3 (by omega)) := by
          rw [← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (by change ((5 : Int) * 6 + 1 * 2) * 3 = 8 * ↑(2 * 6); omega))
        have s4 : R.ofQ (Q.mk 8 3 (by omega)) + R.ofQ (Q.mk 1 4 (by omega)) = R.ofQ (Q.mk 35 12 (by omega)) := by
          rw [← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (by change ((8 : Int) * 4 + 1 * 3) * 12 = 35 * ↑(3 * 4); omega))
        rw [s1, s2, s3, s4]
        exact R.le_refl _
      | succ d ih =>
        have hidx : 3 + (d + 1) = (3 + d) + 1 := by omega
        rw [hidx]; unfold expPartial at ih ⊢; simp only [sumN]
        have hterm : expTerm 1 (3 + d + 1) ≤ R.ofQ (Q.mk 1 4 (by omega)) * R.pow halfR (d + 1) := by
          unfold expTerm; rw [R.one_pow, R.mul_one]
          have h1 : invFact (d + 4) ≤ R.pow halfR (d + 3) := invFact_le_half_pow (d + 3)
          have hidx2 : 3 + d + 1 = d + 4 := by omega
          rw [hidx2]
          have hpow3 : R.pow halfR (d + 3) = R.ofQ (Q.mk 1 4 (by omega)) * R.pow halfR (d + 1) := by
            have h2 : R.pow halfR (d + 3) = R.pow halfR (d + 1) * (halfR * halfR) := by
              rw [R.pow_succ, R.pow_succ, R.mul_assoc]
            have hhh : halfR * halfR = R.ofQ (Q.mk 1 4 (by omega)) := by
              change R.ofQ halfQ * R.ofQ halfQ = R.ofQ (Q.mk 1 4 (by omega))
              rw [← R.ofQ_mul]
              exact congrArg R.ofQ (Quotient.sound (by change (1 * (1 : Int)) * 4 = 1 * ↑(2 * 2); omega))
            rw [h2, hhh, R.mul_comm]
          rwa [← hpow3]
        have hdouble : R.ofQ (Q.mk 1 4 (by omega)) * R.pow halfR (d + 1) +
            R.ofQ (Q.mk 1 4 (by omega)) * R.pow halfR (d + 1) =
            R.ofQ (Q.mk 1 4 (by omega)) * R.pow halfR d := by
          rw [R.pow_succ, ← R.mul_assoc, ← R.mul_add]
          have h2 : halfR + halfR = 1 := by
            change R.ofQ halfQ + R.ofQ halfQ = R.ofQ 1
            rw [← R.ofQ_add]; congr 1
            apply Quotient.sound; change ((1 : Int) * 2 + 1 * 2) * 1 = 1 * ↑(2 * 2); omega
          rw [h2, R.mul_one]
        rw [R.add_assoc]
        have hstep := R.add_le_add (R.le_refl (sumN (expTerm 1) (3 + d)))
          (R.add_le_add hterm (R.le_refl (R.ofQ (Q.mk 1 4 (by omega)) * R.pow halfR (d + 1))))
        rw [hdouble] at hstep
        exact R.le_trans hstep ih
    have hnonneg : (0 : R) ≤ R.ofQ (Q.mk 1 4 (by omega)) * R.pow halfR d :=
      R.mul_nonneg (R.le_of_lt (R.ofQ_lt (Q.mk_pos 1 4 (by omega) (by omega))))
        (R.pow_nonneg halfR_nonneg d)
    have h0 := R.add_le_add (R.le_refl (expPartial 1 (3 + d))) hnonneg
    rw [R.add_zero] at h0
    exact R.le_trans h0 (hbound d)
  have hlt : R.ofQ (Q.mk 35 12 (by omega)) < (3 : R) :=
    R.ofQ_lt (by change (35 : Int) * 1 < 3 * 12; omega)
  exact R.lt_of_le_of_lt hle hlt

/-! ### Exact Real Derivative `HasDerivAt` -/

/-- Standard Carathéodory / Fréchet derivative of `f : R → R` at `t` with value `d`:
    equivalent to `lim_{h → 0} (f(t + h) - f(t)) / h = d`. -/
def HasDerivAt (f : R → R) (t d : R) : Prop :=
  ∀ ε : R, (0 : R) < ε → ∃ δ : R, (0 : R) < δ ∧ ∀ h : R,
    R.abs h < δ → R.abs (f (t + h) - f t - d * h) ≤ ε * R.abs h

theorem hasDerivAt_const (c t : R) : HasDerivAt (fun _ => c) t 0 := by
  intro ε hε
  refine ⟨1, R.ofQ_lt (by change (0 : Int) * 1 < 1 * 1; omega), fun h _ => ?_⟩
  rw [R.sub_self, R.zero_mul, R.sub_self, R.abs_zero]
  exact R.mul_nonneg (R.le_of_lt hε) (R.abs_nonneg h)

private theorem R.add6_rearr (a b c d e u : R) :
    a + (b + (c + (d + (e + u)))) = a + (c + (e + (b + (d + u)))) := by
  congr 1
  -- Goal: b + (c + (d + (e + u))) = c + (e + (b + (d + u)))
  rw [R.add_comm b (c + (d + (e + u))), R.add_assoc c, R.add_comm (d + (e + u)) b]
  congr 1
  -- Goal: b + (d + (e + u)) = e + (b + (d + u))
  rw [R.add_comm e u, ← R.add_assoc d u e, R.add_comm (d + u) e,
      ← R.add_assoc b e (d + u), R.add_comm b e, R.add_assoc e b (d + u)]

theorem hasDerivAt_add {f g : R → R} {t df dg : R}
    (hf : HasDerivAt f t df) (hg : HasDerivAt g t dg) :
    HasDerivAt (fun s => f s + g s) t (df + dg) := by
  have heq : ∀ h : R, (f (t + h) + g (t + h)) - (f t + g t) - (df + dg) * h =
      (f (t + h) - f t - df * h) + (g (t + h) - g t - dg * h) := fun h => by
    rw [R.add_mul, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_add]
    simp only [R.add_assoc]
    exact R.add6_rearr (f (t + h)) (g (t + h)) (-f t) (-g t) (-(df * h)) (-(dg * h))
  intro ε hε
  obtain ⟨q, hq, hqlt⟩ := R.exists_pos_Q_lt hε
  obtain ⟨δq, hδq, hδq2⟩ := Q.half_pos hq
  obtain ⟨δ1, hδ1, hf1⟩ := hf (R.ofQ δq) (R.ofQ_lt hδq)
  obtain ⟨δ2, hδ2, hg2⟩ := hg (R.ofQ δq) (R.ofQ_lt hδq)
  rcases R.le_total δ1 δ2 with hle | hle
  · refine ⟨δ1, hδ1, fun h hh => ?_⟩
    rw [heq h]
    have hsum := R.le_trans (R.abs_add _ _) (R.add_le_add (hf1 h hh) (hg2 h (R.lt_of_lt_of_le hh hle)))
    rw [← R.add_mul, ← R.ofQ_add, hδq2] at hsum
    exact R.le_trans hsum (R.mul_le_mul_of_nonneg_right (R.abs_nonneg h) (R.le_of_lt hqlt))
  · refine ⟨δ2, hδ2, fun h hh => ?_⟩
    rw [heq h]
    have hsum := R.le_trans (R.abs_add _ _) (R.add_le_add (hf1 h (R.lt_of_lt_of_le hh hle)) (hg2 h hh))
    rw [← R.add_mul, ← R.ofQ_add, hδq2] at hsum
    exact R.le_trans hsum (R.mul_le_mul_of_nonneg_right (R.abs_nonneg h) (R.le_of_lt hqlt))

theorem hasDerivAt_mul_const (c : R) {f : R → R} {t df : R} (hf : HasDerivAt f t df) :
    HasDerivAt (fun s => c * f s) t (c * df) := by
  intro ε hε
  obtain ⟨M, hM⟩ := R.exists_nat_gt (R.abs c)
  obtain ⟨q, hq, hqlt⟩ := R.exists_pos_Q_lt hε
  have hMpos : (0 : Q) < Q.ofNat (M + 1) := by change (0 : Int) * 1 < ↑(M + 1) * 1; omega
  have hε' : (0 : Q) < q * Q.invPos (Q.ofNat (M + 1)) hMpos :=
    Q.mul_pos hq (Q.invPos_pos _ hMpos)
  obtain ⟨δ, hδ, hf1⟩ := hf (R.ofQ (q * Q.invPos (Q.ofNat (M + 1)) hMpos)) (R.ofQ_lt hε')
  refine ⟨δ, hδ, fun h hh => ?_⟩
  have heq : c * f (t + h) - c * f t - (c * df) * h = c * (f (t + h) - f t - df * h) := by
    rw [R.mul_sub, R.mul_sub, R.mul_assoc]
  rw [heq, R.abs_mul]
  have h1 := hf1 h hh
  have hMlt : R.abs c < R.ofQ (Q.ofNat (M + 1)) :=
    R.lt_trans hM (R.ofQ_lt (Q.ofNat_lt_ofNat.mpr (Nat.lt_succ_self M)))
  have h2 := R.mul_le_mul_of_nonneg_left (R.abs_nonneg c) h1
  have h3 := R.mul_le_mul_of_nonneg_right
    (R.mul_nonneg (R.le_of_lt (R.ofQ_lt hε')) (R.abs_nonneg h)) (R.le_of_lt hMlt)
  have hprod : R.ofQ (Q.ofNat (M + 1)) * (R.ofQ (q * Q.invPos (Q.ofNat (M + 1)) hMpos) * R.abs h) =
      R.ofQ q * R.abs h := by
    rw [← R.mul_assoc, ← R.ofQ_mul, Q.mul_comm (Q.ofNat (M + 1)), Q.mul_assoc,
        Q.invPos_mul _ hMpos, Q.mul_one]
  rw [hprod] at h3
  exact R.le_trans (R.le_trans h2 h3)
    (R.mul_le_mul_of_nonneg_right (R.abs_nonneg h) (R.le_of_lt hqlt))

theorem hasDerivAt_sub {f g : R → R} {t df dg : R}
    (hf : HasDerivAt f t df) (hg : HasDerivAt g t dg) :
    HasDerivAt (fun s => f s - g s) t (df - dg) := by
  have hg' : HasDerivAt (fun s => (-1 : R) * g s) t ((-1 : R) * dg) :=
    hasDerivAt_mul_const (-1 : R) hg
  have hadd := hasDerivAt_add hf hg'
  have hfun : (fun s => f s + (-1 : R) * g s) = (fun s => f s - g s) := by
    funext s; rw [R.neg_mul, R.one_mul, R.sub_eq_add_neg]
  have hval : df + (-1 : R) * dg = df - dg := by
    rw [R.neg_mul, R.one_mul, R.sub_eq_add_neg]
  rwa [hfun, hval] at hadd

theorem hasDerivAt_exp_mul (c t : R) :
    HasDerivAt (fun s => R.exp (c * s)) t (c * R.exp (c * t)) := by
  intro ε hε
  obtain ⟨M, hM⟩ := R.exists_nat_gt (R.exp (c * t) * (c * c))
  obtain ⟨C, hC⟩ := R.exists_nat_gt (R.abs c)
  obtain ⟨q, hq, hqlt⟩ := R.exists_pos_Q_lt hε
  have hMpos : (0 : Q) < Q.ofNat (M + 1) := by change (0 : Int) * 1 < ↑(M + 1) * 1; omega
  have hCpos : (0 : Q) < Q.ofNat (C + 1) := by change (0 : Int) * 1 < ↑(C + 1) * 1; omega
  have hδ1_pos : (0 : Q) < halfQ * Q.invPos (Q.ofNat (C + 1)) hCpos :=
    Q.mul_pos (Q.mk_pos 1 2 (by omega) (by omega)) (Q.invPos_pos _ hCpos)
  have hδ2_pos : (0 : Q) < q * Q.invPos (Q.ofNat (M + 1)) hMpos :=
    Q.mul_pos hq (Q.invPos_pos _ hMpos)
  obtain ⟨δq, hδq_pos, hδq_le1, hδq_le2⟩ := Q.min_pos hδ1_pos hδ2_pos
  refine ⟨R.ofQ δq, R.ofQ_lt hδq_pos, fun h hh => ?_⟩
  have heq : R.exp (c * (t + h)) - R.exp (c * t) - (c * R.exp (c * t)) * h =
      R.exp (c * t) * (R.exp (c * h) - 1 - c * h) := by
    rw [R.mul_add, R.exp_add, R.mul_sub, R.mul_sub, R.mul_one, R.mul_comm c (R.exp (c * t)), R.mul_assoc]
  rw [heq, R.abs_mul, R.abs_of_nonneg (R.le_of_lt (R.exp_pos (c * t)))]
  -- Show |c * h| ≤ halfR
  have hch_le : R.abs (c * h) ≤ halfR := by
    rw [R.abs_mul]
    have hClt : R.abs c < R.ofQ (Q.ofNat (C + 1)) :=
      R.lt_trans hC (R.ofQ_lt (Q.ofNat_lt_ofNat.mpr (Nat.lt_succ_self C)))
    have hh1 : R.abs h ≤ R.ofQ (halfQ * Q.invPos (Q.ofNat (C + 1)) hCpos) :=
      R.le_trans (R.le_of_lt hh) (R.ofQ_le hδq_le1)
    have hmul := R.le_trans (R.mul_le_mul_of_nonneg_right (R.abs_nonneg h) (R.le_of_lt hClt))
      (R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.ofQ_lt hCpos)) hh1)
    have hprod : R.ofQ (Q.ofNat (C + 1)) * R.ofQ (halfQ * Q.invPos (Q.ofNat (C + 1)) hCpos) = halfR := by
      rw [← R.ofQ_mul, Q.mul_comm (Q.ofNat (C + 1)), Q.mul_assoc, Q.invPos_mul _ hCpos, Q.mul_one]; rfl
    rwa [hprod] at hmul
  have happrox := R.exp_approx hch_le
  have hstep1 := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.exp_pos (c * t))) happrox
  -- R.exp (c * t) * ((c * h) * (c * h)) = (R.exp (c * t) * (c * c)) * (|h| * |h|)
  have hsq : R.abs h * R.abs h = h * h := by
    rw [← R.abs_mul]; apply R.abs_of_nonneg
    rcases R.le_total 0 h with h0 | h0
    · exact R.mul_nonneg h0 h0
    · have hn0 : (0 : R) ≤ -h := by
        have := R.neg_le_neg h0
        have h0n : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
        rwa [h0n] at this
      have := R.mul_nonneg hn0 hn0
      rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this
  have hrearr : R.exp (c * t) * ((c * h) * (c * h)) =
      (R.exp (c * t) * (c * c)) * R.abs h * R.abs h := by
    rw [R.mul_assoc (R.exp (c * t) * (c * c)), hsq, R.mul_assoc (R.exp (c * t))]
    congr 1
    rw [R.mul_assoc c h (c * h), R.mul_comm h (c * h), ← R.mul_assoc c (c * h) h,
        ← R.mul_assoc c c h, R.mul_assoc (c * c) h h]
  rw [hrearr] at hstep1
  have hMlt : R.exp (c * t) * (c * c) < R.ofQ (Q.ofNat (M + 1)) :=
    R.lt_trans hM (R.ofQ_lt (Q.ofNat_lt_ofNat.mpr (Nat.lt_succ_self M)))
  have hh2 : R.abs h ≤ R.ofQ (q * Q.invPos (Q.ofNat (M + 1)) hMpos) :=
    R.le_trans (R.le_of_lt hh) (R.ofQ_le hδq_le2)
  have hbound1 : (R.exp (c * t) * (c * c)) * R.abs h ≤ R.ofQ q := by
    have h1 := R.mul_le_mul_of_nonneg_right (R.abs_nonneg h) (R.le_of_lt hMlt)
    have h2 := R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.ofQ_lt hMpos)) hh2
    have hprod : R.ofQ (Q.ofNat (M + 1)) * R.ofQ (q * Q.invPos (Q.ofNat (M + 1)) hMpos) = R.ofQ q := by
      rw [← R.ofQ_mul, Q.mul_comm (Q.ofNat (M + 1)), Q.mul_assoc, Q.invPos_mul _ hMpos, Q.mul_one]
    rw [hprod] at h2
    exact R.le_trans h1 h2
  have hbound2 := R.mul_le_mul_of_nonneg_right (R.abs_nonneg h) (R.le_trans hbound1 (R.le_of_lt hqlt))
  exact R.le_trans hstep1 hbound2

/-! ## Section 4: Verbatim CRNT Definitions from Gopalkrishnan–Miller–Shiu (2014) -/

/-- A chemical reaction `y → y'` on `m` species with nonnegative integer stoichiometry. -/
structure ChemReaction (m : Nat) where
  source : Fin m → Nat
  target : Fin m → Nat

/-- Real reaction vector (flux) `y' - y ∈ R^m`. -/
def ChemReaction.flux {m : Nat} (r : ChemReaction m) (i : Fin m) : R :=
  R.ofNat (r.target i) - R.ofNat (r.source i)

/-- Real source complex `y ∈ R^m`. -/
def ChemReaction.sourceR {m : Nat} (r : ChemReaction m) (i : Fin m) : R :=
  R.ofNat (r.source i)

/-- A finite chemical reaction network on `m` species. -/
structure ChemNetwork (m : Nat) where
  reactions : List (ChemReaction m)

/-- Standard inner product on `R^2` (for `m = 2`). -/
def inner2 (u v : Fin 2 → R) : R :=
  u ⟨0, by omega⟩ * v ⟨0, by omega⟩ + u ⟨1, by omega⟩ * v ⟨1, by omega⟩

/-- Definition 3.8 (`d:partialOrder`): `r` is `w`-essential iff `⟨w, y' - y⟩ ≠ 0`. -/
def IsEssential2 (r : ChemReaction 2) (w : Fin 2 → R) : Prop :=
  inner2 w r.flux ≠ 0

/-- `y` is `≤_w`-maximal among a list `Y` of vectors in `R^2`. -/
def IsMaxAmong2 (y w : Fin 2 → R) (Y : List (Fin 2 → R)) : Prop :=
  y ∈ Y ∧ ∀ y' ∈ Y, inner2 w y' ≤ inner2 w y

/-- Definition 3.12(1) (`d:endotactic`): `G` is `w`-endotactic iff every `w`-essential
    reaction whose reactant is `≤_w`-maximal among reactants of `w`-essential reactions
    satisfies `⟨w, flux(r)⟩ < 0`. -/
def IsWEndotactic2 (G : ChemNetwork 2) (w : Fin 2 → R) : Prop :=
  ∀ r ∈ G.reactions, IsEssential2 r w →
    (∀ r' ∈ G.reactions, IsEssential2 r' w → inner2 w r'.sourceR ≤ inner2 w r.sourceR) →
    inner2 w r.flux < 0

/-- Definition 3.12(3): `G` is endotactic iff it is `w`-endotactic for all `w ∈ R^2`. -/
def IsEndotactic2 (G : ChemNetwork 2) : Prop :=
  ∀ w : Fin 2 → R, IsWEndotactic2 G w

/-- `w` is orthogonal to the stoichiometric subspace of `G`. -/
def InStoichOrth2 (G : ChemNetwork 2) (w : Fin 2 → R) : Prop :=
  ∀ r ∈ G.reactions, inner2 w r.flux = 0

/-- Definition 3.12(4) (`d:strong_endotactic`): `G` is strongly endotactic iff it is
    endotactic and for every `w` not orthogonal to the stoichiometric subspace, there
    exists a reaction `r` with `⟨w, flux(r)⟩ < 0` whose reactant is `≤_w`-maximal
    among ALL reactants of `G`. -/
def IsStronglyEndotactic2 (G : ChemNetwork 2) : Prop :=
  IsEndotactic2 G ∧
  ∀ w : Fin 2 → R, ¬ InStoichOrth2 G w →
    ∃ r ∈ G.reactions, inner2 w r.flux < 0 ∧
      IsMaxAmong2 r.sourceR w (G.reactions.map ChemReaction.sourceR)

/-- A reaction network is reversible iff every reaction's reverse is also in the network. -/
def IsReversible2 (G : ChemNetwork 2) : Prop :=
  ∀ r ∈ G.reactions, (⟨r.target, r.source⟩ : ChemReaction 2) ∈ G.reactions

/-- Mass-action monomial `x^y = x_0^{y_0} * x_1^{y_1}`. -/
def monomial2 (x : Fin 2 → R) (y : Fin 2 → Nat) : R :=
  R.pow (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) * R.pow (x ⟨1, by omega⟩) (y ⟨1, by omega⟩)

/-- Sum of `k_r * x^{source(r)} * flux_i(r)` over a list of reactions. -/
def reactionSum2 (rs : List (ChemReaction 2)) (k : ChemReaction 2 → R) (x : Fin 2 → R)
    (i : Fin 2) : R :=
  match rs with
  | [] => 0
  | r :: rest => k r * monomial2 x r.source * r.flux i + reactionSum2 rest k x i

/-- Definition 3.21 (`d:MADiffI`): Fiber of the mass-action differential inclusion on
    `R_{>0}^2` for tempering intervals `κ(r) = [k_min(r), k_max(r)]` (with full
    stoichiometric subspace `H = R^2`, so `relint(P) = R_{>0}^2`). -/
def InMassActionFiber2 (G : ChemNetwork 2) (κ : ChemReaction 2 → R × R)
    (x v : Fin 2 → R) : Prop :=
  (∀ i : Fin 2, (0 : R) < x i) ∧
  ∃ k : ChemReaction 2 → R,
    (∀ r ∈ G.reactions, (κ r).1 ≤ k r ∧ k r ≤ (κ r).2) ∧
    ∀ i : Fin 2, v i = reactionSum2 G.reactions k x i

/-- Definition 3.20: A ray trajectory `f : [0, ∞) → R_{>0}^2` of the mass-action
    differential inclusion (`inf I = 0`). -/
def IsRayTrajectory2 (G : ChemNetwork 2) (κ : ChemReaction 2 → R × R)
    (f : R → Fin 2 → R) : Prop :=
  ∀ t : R, (0 : R) ≤ t →
    (∀ i : Fin 2, (0 : R) < f t i) ∧
    ∃ v : Fin 2 → R,
      (∀ i : Fin 2, HasDerivAt (fun s => f s i) t (v i)) ∧
      InMassActionFiber2 G κ (f t) v

/-- Extended nonnegative real line `[0, ∞]`. -/
inductive ExtNonneg where
  | finite (x : R) (hx : (0 : R) ≤ x) : ExtNonneg
  | infty : ExtNonneg

/-- Standard order topology on `[0, ∞]`:
    - around `finite x`, contains `(x - ε, x + ε) ∩ [0, ∞]` for some `ε > 0`;
    - around `infty`, contains `(B, ∞]` for some `B > 0`. -/
def IsOpen1D (U : ExtNonneg → Prop) : Prop :=
  (∀ x hx, U (ExtNonneg.finite x hx) →
    ∃ ε : R, (0 : R) < ε ∧ ∀ y hy, R.abs (y - x) < ε → U (ExtNonneg.finite y hy)) ∧
  (U ExtNonneg.infty →
    ∃ B : R, (0 : R) < B ∧ (∀ y hy, B < y → U (ExtNonneg.finite y hy)) ∧ U ExtNonneg.infty)

/-- Product topology on the compactified hypercube `[0, ∞]^2`. -/
def IsOpenProd2 (O : (Fin 2 → ExtNonneg) → Prop) : Prop :=
  ∀ p : Fin 2 → ExtNonneg, O p →
    ∃ U : Fin 2 → (ExtNonneg → Prop),
      (∀ i : Fin 2, IsOpen1D (U i) ∧ U i (p i)) ∧
      ∀ q : Fin 2 → ExtNonneg, (∀ i : Fin 2, U i (q i)) → O q

/-- Embedding of `R_{>0}^2` into `[0, ∞]^2`. -/
def embedPos2 (x : Fin 2 → R) (hx : ∀ i : Fin 2, (0 : R) < x i) : Fin 2 → ExtNonneg :=
  fun i => ExtNonneg.finite (x i) (R.le_of_lt (hx i))

/-- Definition 4.1(2) (`d:persistent_permanent`): A mass-action differential inclusion
    is repelled by a boundary vertex `v ∈ [0, ∞]^2` (which is closed in `[0, ∞]^2`)
    iff for every open `O₁ ∋ v`, there exists an open `O₂ ⊆ O₁` with `v ∈ O₂` such that
    no trajectory starting outside `O₁` ever enters `O₂`. -/
def IsRepelledByVertex2 (G : ChemNetwork 2) (κ : ChemReaction 2 → R × R)
    (v : Fin 2 → ExtNonneg) : Prop :=
  ∀ O₁ : (Fin 2 → ExtNonneg) → Prop, IsOpenProd2 O₁ → O₁ v →
    ∃ O₂ : (Fin 2 → ExtNonneg) → Prop,
      IsOpenProd2 O₂ ∧ O₂ v ∧ (∀ p, O₂ p → O₁ p) ∧
      ∀ (f : R → Fin 2 → R) (hf : IsRayTrajectory2 G κ f),
        ¬ O₁ (embedPos2 (f 0) (hf 0 (R.le_refl 0)).1) →
        ∀ (t : R) (ht : (0 : R) ≤ t), ¬ O₂ (embedPos2 (f t) (hf t ht).1)

/-! ## Section 5: The Reversible Triangle Counterexample (`0 <-> A <-> B <-> 0`) -/

def cZero : Fin 2 → Nat := fun _ => 0
def cA    : Fin 2 → Nat := fun i => if i.val = 0 then 1 else 0
def cB    : Fin 2 → Nat := fun i => if i.val = 1 then 1 else 0

def r0A : ChemReaction 2 := ⟨cZero, cA⟩
def rA0 : ChemReaction 2 := ⟨cA, cZero⟩
def rAB : ChemReaction 2 := ⟨cA, cB⟩
def rBA : ChemReaction 2 := ⟨cB, cA⟩
def rB0 : ChemReaction 2 := ⟨cB, cZero⟩
def r0B : ChemReaction 2 := ⟨cZero, cB⟩

/-- The reversible 2-species triangle network `0 <-> A <-> B <-> 0`. -/
def revTriangle : ChemNetwork 2 :=
  ⟨[r0A, rA0, rAB, rBA, rB0, r0B]⟩

/-- Constant unit tempering `κ(r) = [1, 1]` (a fixed linear mass-action ODE). -/
def unitTempering : ChemReaction 2 → R × R := fun _ => (1, 1)

/-- The non-origin vertex `(∞, ∞) ∈ [0, ∞]^2`. -/
def vInfty : Fin 2 → ExtNonneg := fun _ => ExtNonneg.infty

theorem revTriangle_isReversible : IsReversible2 revTriangle := by
  intro r hr
  simp only [revTriangle, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

private theorem inner2_cZero (w : Fin 2 → R) :
    inner2 w (fun i => R.ofNat (cZero i)) = 0 := by
  unfold inner2 cZero
  change w ⟨0, _⟩ * (0 : R) + w ⟨1, _⟩ * (0 : R) = 0
  rw [R.mul_zero, R.mul_zero, R.add_zero]

private theorem inner2_cA (w : Fin 2 → R) :
    inner2 w (fun i => R.ofNat (cA i)) = w ⟨0, by omega⟩ := by
  unfold inner2 cA
  change w ⟨0, _⟩ * (1 : R) + w ⟨1, _⟩ * (0 : R) = w ⟨0, _⟩
  rw [R.mul_one, R.mul_zero, R.add_zero]

private theorem inner2_cB (w : Fin 2 → R) :
    inner2 w (fun i => R.ofNat (cB i)) = w ⟨1, by omega⟩ := by
  unfold inner2 cB
  change w ⟨0, _⟩ * (0 : R) + w ⟨1, _⟩ * (1 : R) = w ⟨1, _⟩
  rw [R.mul_zero, R.mul_one, R.zero_add]

private theorem inner2_flux (r : ChemReaction 2) (w : Fin 2 → R) :
    inner2 w r.flux = inner2 w (fun i => R.ofNat (r.target i)) - inner2 w r.sourceR := by
  unfold inner2 ChemReaction.flux ChemReaction.sourceR
  rw [R.mul_sub, R.mul_sub, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
  have h4 : ∀ a b c d : R, (a + b) + (c + d) = (a + c) + (b + d) := fun a b c d => by
    rw [R.add_assoc a b, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc a c]
  exact h4 _ _ _ _

theorem revTriangle_full_stoich (w : Fin 2 → R) (hw : InStoichOrth2 revTriangle w) :
    w ⟨0, by omega⟩ = 0 ∧ w ⟨1, by omega⟩ = 0 := by
  have h0A := hw r0A (by simp [revTriangle])
  have h0B := hw r0B (by simp [revTriangle])
  rw [inner2_flux] at h0A h0B
  change inner2 w (fun i => R.ofNat (cA i)) - inner2 w (fun i => R.ofNat (cZero i)) = 0 at h0A
  change inner2 w (fun i => R.ofNat (cB i)) - inner2 w (fun i => R.ofNat (cZero i)) = 0 at h0B
  rw [inner2_cA, inner2_cZero] at h0A
  rw [inner2_cB, inner2_cZero] at h0B
  have h0n : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
  rw [R.sub_eq_add_neg, h0n, R.add_zero] at h0A h0B
  exact ⟨h0A, h0B⟩

theorem revTriangle_isStronglyEndotactic : IsStronglyEndotactic2 revTriangle := by
  have h0n : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
  -- Helper: compute inner2 w r.flux for each of the 6 reactions
  have hf0A : ∀ w, inner2 w r0A.flux = w ⟨0, by omega⟩ := fun w => by
    rw [inner2_flux]; change inner2 w (fun i => R.ofNat (cA i)) - inner2 w (fun i => R.ofNat (cZero i)) = _
    rw [inner2_cA, inner2_cZero, R.sub_eq_add_neg, h0n, R.add_zero]
  have hfA0 : ∀ w, inner2 w rA0.flux = -w ⟨0, by omega⟩ := fun w => by
    rw [inner2_flux]; change inner2 w (fun i => R.ofNat (cZero i)) - inner2 w (fun i => R.ofNat (cA i)) = _
    rw [inner2_cZero, inner2_cA, R.sub_eq_add_neg, R.zero_add]
  have hfAB : ∀ w, inner2 w rAB.flux = w ⟨1, by omega⟩ - w ⟨0, by omega⟩ := fun w => by
    rw [inner2_flux]; change inner2 w (fun i => R.ofNat (cB i)) - inner2 w (fun i => R.ofNat (cA i)) = _
    rw [inner2_cB, inner2_cA]
  have hfBA : ∀ w, inner2 w rBA.flux = w ⟨0, by omega⟩ - w ⟨1, by omega⟩ := fun w => by
    rw [inner2_flux]; change inner2 w (fun i => R.ofNat (cA i)) - inner2 w (fun i => R.ofNat (cB i)) = _
    rw [inner2_cA, inner2_cB]
  have hfB0 : ∀ w, inner2 w rB0.flux = -w ⟨1, by omega⟩ := fun w => by
    rw [inner2_flux]; change inner2 w (fun i => R.ofNat (cZero i)) - inner2 w (fun i => R.ofNat (cB i)) = _
    rw [inner2_cZero, inner2_cB, R.sub_eq_add_neg, R.zero_add]
  have hf0B : ∀ w, inner2 w r0B.flux = w ⟨1, by omega⟩ := fun w => by
    rw [inner2_flux]; change inner2 w (fun i => R.ofNat (cB i)) - inner2 w (fun i => R.ofNat (cZero i)) = _
    rw [inner2_cB, inner2_cZero, R.sub_eq_add_neg, h0n, R.add_zero]
  constructor
  · -- Part 1: Endotactic. Since revTriangle is reversible, if r is w-essential and
    -- source(r) is maximal among essential sources, then its reverse r' is also w-essential
    -- with source(r') = target(r), so ⟨w, target(r)⟩ ≤ ⟨w, source(r)⟩, i.e., ⟨w, flux(r)⟩ ≤ 0.
    -- Combined with ⟨w, flux(r)⟩ ≠ 0, we get ⟨w, flux(r)⟩ < 0!
    intro w r hr hess hmax
    have hrev : (⟨r.target, r.source⟩ : ChemReaction 2) ∈ revTriangle.reactions :=
      revTriangle_isReversible r hr
    have hrev_flux : inner2 w (⟨r.target, r.source⟩ : ChemReaction 2).flux = -inner2 w r.flux := by
      rw [inner2_flux, inner2_flux]
      change inner2 w r.sourceR - inner2 w (fun i => R.ofNat (r.target i)) =
             -(inner2 w (fun i => R.ofNat (r.target i)) - inner2 w r.sourceR)
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
    have hrev_ess : IsEssential2 ⟨r.target, r.source⟩ w := by
      unfold IsEssential2; rw [hrev_flux]
      intro h0; apply hess
      have := congrArg Neg.neg h0
      rwa [R.neg_neg, h0n] at this
    have hle : inner2 w (fun i => R.ofNat (r.target i)) ≤ inner2 w r.sourceR :=
      hmax ⟨r.target, r.source⟩ hrev hrev_ess
    have hflux_le : inner2 w r.flux ≤ 0 := by
      rw [inner2_flux]
      have := R.add_le_add_right hle (-inner2 w r.sourceR)
      rwa [R.add_neg_cancel] at this
    exact Classical.byContradiction fun hnot => by
      have hge : (0 : R) ≤ inner2 w r.flux := hnot
      exact hess (R.le_antisymm hflux_le hge)
  · -- Part 2: Strongly endotactic. For w ∉ H^⊥, at least one of w_0, w_1 is nonzero.
    -- Compare the 3 reactant values {0, w_0, w_1} and pick a maximal one with strictly
    -- decreasing outgoing reaction.
    intro w hnotorth
    have hne : w ⟨0, by omega⟩ ≠ 0 ∨ w ⟨1, by omega⟩ ≠ 0 := by
      exact Classical.byContradiction fun h => by
        apply hnotorth
        have hw0 : w ⟨0, by omega⟩ = 0 := Classical.byContradiction fun h0 => h (Or.inl h0)
        have hw1 : w ⟨1, by omega⟩ = 0 := Classical.byContradiction fun h1 => h (Or.inr h1)
        intro r hr
        simp only [revTriangle, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hf0A, hw0]
        · rw [hfA0, hw0, h0n]
        · rw [hfAB, hw0, hw1, R.sub_self]
        · rw [hfBA, hw0, hw1, R.sub_self]
        · rw [hfB0, hw1, h0n]
        · rw [hf0B, hw1]
    have hall_src : ∀ y' ∈ revTriangle.reactions.map ChemReaction.sourceR,
        inner2 w y' = 0 ∨ inner2 w y' = w ⟨0, by omega⟩ ∨ inner2 w y' = w ⟨1, by omega⟩ := by
      intro y' hy'
      simp only [revTriangle, List.map, List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (inner2_cZero w)
      · exact Or.inr (Or.inl (inner2_cA w))
      · exact Or.inr (Or.inl (inner2_cA w))
      · exact Or.inr (Or.inr (inner2_cB w))
      · exact Or.inr (Or.inr (inner2_cB w))
      · exact Or.inl (inner2_cZero w)
    -- Case split on which of {0, w0, w1} is maximal
    rcases R.le_total (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) with h01 | h10
    · -- w0 ≤ w1
      rcases R.le_total 0 (w ⟨1, by omega⟩) with h0w1 | hw10
      · -- 0 ≤ w1 and w0 ≤ w1, so cB is maximal
        by_cases hw1pos : (0 : R) < w ⟨1, by omega⟩
        · -- Use rB0 : B → 0, flux = -w1 < 0
          refine ⟨rB0, by simp [revTriangle], ?_, ?_⟩
          · rw [hfB0]
            have := R.add_lt_add_right hw1pos (-w ⟨1, by omega⟩)
            rwa [R.zero_add, R.add_neg_cancel] at this
          · refine ⟨by simp [revTriangle], fun y' hy' => ?_⟩
            change inner2 w y' ≤ inner2 w (fun i => R.ofNat (cB i))
            rw [inner2_cB]
            rcases hall_src y' hy' with h | h | h <;> rw [h]
            · exact h0w1
            · exact h01
            · exact R.le_refl _
        · -- w1 ≤ 0 and 0 ≤ w1 ⇒ w1 = 0, so w0 ≤ 0 and w0 ≠ 0 ⇒ w0 < 0. Use r0A : 0 → A!
          have hw1eq : w ⟨1, by omega⟩ = 0 := R.le_antisymm hw1pos h0w1
          have hw0ne : w ⟨0, by omega⟩ ≠ 0 := by rcases hne with h | h; exact h; exact absurd hw1eq h
          have hw0neg : w ⟨0, by omega⟩ < 0 := Classical.byContradiction fun hge =>
            hw0ne (R.le_antisymm (by rwa [hw1eq] at h01) hge)
          refine ⟨r0A, by simp [revTriangle], by rw [hf0A]; exact hw0neg, ?_⟩
          refine ⟨by simp [revTriangle], fun y' hy' => ?_⟩
          change inner2 w y' ≤ inner2 w (fun i => R.ofNat (cZero i))
          rw [inner2_cZero]
          rcases hall_src y' hy' with h | h | h <;> rw [h]
          · exact R.le_refl 0
          · exact R.le_of_lt hw0neg
          · rw [hw1eq]; exact R.le_refl 0
      · -- w0 ≤ w1 ≤ 0, so cZero is maximal. At least one of w0, w1 is < 0!
        have hw0le0 : w ⟨0, by omega⟩ ≤ 0 := R.le_trans h01 hw10
        rcases hne with hw0ne | hw1ne
        · have hw0neg : w ⟨0, by omega⟩ < 0 := Classical.byContradiction fun hge =>
            hw0ne (R.le_antisymm hw0le0 hge)
          refine ⟨r0A, by simp [revTriangle], by rw [hf0A]; exact hw0neg, ?_⟩
          refine ⟨by simp [revTriangle], fun y' hy' => ?_⟩
          change inner2 w y' ≤ inner2 w (fun i => R.ofNat (cZero i))
          rw [inner2_cZero]
          rcases hall_src y' hy' with h | h | h <;> rw [h]
          · exact R.le_refl 0
          · exact hw0le0
          · exact hw10
        · have hw1neg : w ⟨1, by omega⟩ < 0 := Classical.byContradiction fun hge =>
            hw1ne (R.le_antisymm hw10 hge)
          refine ⟨r0B, by simp [revTriangle], by rw [hf0B]; exact hw1neg, ?_⟩
          refine ⟨by simp [revTriangle], fun y' hy' => ?_⟩
          change inner2 w y' ≤ inner2 w (fun i => R.ofNat (cZero i))
          rw [inner2_cZero]
          rcases hall_src y' hy' with h | h | h <;> rw [h]
          · exact R.le_refl 0
          · exact hw0le0
          · exact hw10
    · -- w1 ≤ w0
      rcases R.le_total 0 (w ⟨0, by omega⟩) with h0w0 | hw00
      · by_cases hw0pos : (0 : R) < w ⟨0, by omega⟩
        · -- Use rA0 : A → 0, flux = -w0 < 0
          refine ⟨rA0, by simp [revTriangle], ?_, ?_⟩
          · rw [hfA0]
            have := R.add_lt_add_right hw0pos (-w ⟨0, by omega⟩)
            rwa [R.zero_add, R.add_neg_cancel] at this
          · refine ⟨by simp [revTriangle], fun y' hy' => ?_⟩
            change inner2 w y' ≤ inner2 w (fun i => R.ofNat (cA i))
            rw [inner2_cA]
            rcases hall_src y' hy' with h | h | h <;> rw [h]
            · exact h0w0
            · exact R.le_refl _
            · exact h10
        · have hw0eq : w ⟨0, by omega⟩ = 0 := R.le_antisymm hw0pos h0w0
          have hw1ne : w ⟨1, by omega⟩ ≠ 0 := by rcases hne with h | h; exact absurd hw0eq h; exact h
          have hw1neg : w ⟨1, by omega⟩ < 0 := Classical.byContradiction fun hge =>
            hw1ne (R.le_antisymm (by rwa [hw0eq] at h10) hge)
          refine ⟨r0B, by simp [revTriangle], by rw [hf0B]; exact hw1neg, ?_⟩
          refine ⟨by simp [revTriangle], fun y' hy' => ?_⟩
          change inner2 w y' ≤ inner2 w (fun i => R.ofNat (cZero i))
          rw [inner2_cZero]
          rcases hall_src y' hy' with h | h | h <;> rw [h]
          · exact R.le_refl 0
          · rw [hw0eq]; exact R.le_refl 0
          · exact R.le_of_lt hw1neg
      · have hw1le0 : w ⟨1, by omega⟩ ≤ 0 := R.le_trans h10 hw00
        rcases hne with hw0ne | hw1ne
        · have hw0neg : w ⟨0, by omega⟩ < 0 := Classical.byContradiction fun hge =>
            hw0ne (R.le_antisymm hw00 hge)
          refine ⟨r0A, by simp [revTriangle], by rw [hf0A]; exact hw0neg, ?_⟩
          refine ⟨by simp [revTriangle], fun y' hy' => ?_⟩
          change inner2 w y' ≤ inner2 w (fun i => R.ofNat (cZero i))
          rw [inner2_cZero]
          rcases hall_src y' hy' with h | h | h <;> rw [h]
          · exact R.le_refl 0
          · exact hw00
          · exact hw1le0
        · have hw1neg : w ⟨1, by omega⟩ < 0 := Classical.byContradiction fun hge =>
            hw1ne (R.le_antisymm hw1le0 hge)
          refine ⟨r0B, by simp [revTriangle], by rw [hf0B]; exact hw1neg, ?_⟩
          refine ⟨by simp [revTriangle], fun y' hy' => ?_⟩
          change inner2 w y' ≤ inner2 w (fun i => R.ofNat (cZero i))
          rw [inner2_cZero]
          rcases hall_src y' hy' with h | h | h <;> rw [h]
          · exact R.le_refl 0
          · exact hw00
          · exact hw1le0

/-! ### Explicit Closed-Form Trajectory Witness and Disproof of Repelling at `(∞, ∞)` -/

/-- Exact closed-form solution for `0 <-> A <-> B <-> 0` starting at `(8B + 1, 1)`:
    `x_A(t) = 1 + 4B e^{-t} + 4B e^{-3t}`,
    `x_B(t) = 1 + 4B e^{-t} - 4B e^{-3t}`. -/
noncomputable def witnessTraj (B : R) (t : R) (i : Fin 2) : R :=
  if i.val = 0 then
    (1 : R) + (4 : R) * B * R.exp ((-1 : R) * t) + (4 : R) * B * R.exp ((-3 : R) * t)
  else
    (1 : R) + (4 : R) * B * R.exp ((-1 : R) * t) - (4 : R) * B * R.exp ((-3 : R) * t)

private theorem reactionSum2_revTriangle (x : Fin 2 → R) :
    reactionSum2 revTriangle.reactions (fun _ => 1) x ⟨0, by omega⟩ =
      (1 : R) - (2 : R) * x ⟨0, by omega⟩ + x ⟨1, by omega⟩ ∧
    reactionSum2 revTriangle.reactions (fun _ => 1) x ⟨1, by omega⟩ =
      (1 : R) + x ⟨0, by omega⟩ - (2 : R) * x ⟨1, by omega⟩ := by
  have h11 : (1 : R) + 1 = 2 := by
    change R.ofQ (Q.ofNat 1) + R.ofQ (Q.ofNat 1) = R.ofQ (Q.ofNat 2)
    rw [← R.ofQ_add, ← Q.ofNat_add]
  have h0n : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
  have hsub0 : ∀ a : R, a - 0 = a := fun a => by rw [R.sub_eq_add_neg, h0n, R.add_zero]
  have h0sub : ∀ a : R, 0 - a = -a := fun a => by rw [R.sub_eq_add_neg, R.zero_add]
  have hmon0 : monomial2 x cZero = 1 := by
    unfold monomial2 cZero R.pow; rw [R.mul_one]
  have hmonA : monomial2 x cA = x ⟨0, by omega⟩ := by
    change ((1 : R) * x ⟨0, by omega⟩) * (1 : R) = x ⟨0, by omega⟩
    rw [R.one_mul, R.mul_one]
  have hmonB : monomial2 x cB = x ⟨1, by omega⟩ := by
    change (1 : R) * ((1 : R) * x ⟨1, by omega⟩) = x ⟨1, by omega⟩
    rw [R.one_mul, R.one_mul]
  constructor
  · simp only [revTriangle, reactionSum2, r0A, rA0, rAB, rBA, rB0, r0B]
    dsimp only [ChemReaction.flux]
    rw [hmon0, hmonA, hmonB]
    change (1 : R) * 1 * ((1 : R) - 0) +
      ((1 : R) * x ⟨0, by omega⟩ * ((0 : R) - 1) +
      ((1 : R) * x ⟨0, by omega⟩ * ((0 : R) - 1) +
      ((1 : R) * x ⟨1, by omega⟩ * ((1 : R) - 0) +
      ((1 : R) * x ⟨1, by omega⟩ * ((0 : R) - 0) +
      ((1 : R) * 1 * ((0 : R) - 0) + 0))))) =
      (1 : R) - (2 : R) * x ⟨0, by omega⟩ + x ⟨1, by omega⟩
    rw [hsub0 1, h0sub 1, R.sub_self, R.one_mul, R.one_mul, R.one_mul, R.one_mul, R.one_mul,
        R.mul_one, R.mul_neg, R.mul_one, R.mul_zero, R.add_zero,
        R.add_zero, R.add_zero]
    rw [← h11, R.add_mul, R.one_mul, R.sub_eq_add_neg, R.neg_add, R.add_assoc, R.add_assoc]
  · simp only [revTriangle, reactionSum2, r0A, rA0, rAB, rBA, rB0, r0B]
    dsimp only [ChemReaction.flux]
    rw [hmon0, hmonA, hmonB]
    change (1 : R) * 1 * ((0 : R) - 0) +
      ((1 : R) * x ⟨0, by omega⟩ * ((0 : R) - 0) +
      ((1 : R) * x ⟨0, by omega⟩ * ((1 : R) - 0) +
      ((1 : R) * x ⟨1, by omega⟩ * ((0 : R) - 1) +
      ((1 : R) * x ⟨1, by omega⟩ * ((0 : R) - 1) +
      ((1 : R) * 1 * ((1 : R) - 0) + 0))))) =
      (1 : R) + x ⟨0, by omega⟩ - (2 : R) * x ⟨1, by omega⟩
    rw [hsub0 1, h0sub 1, R.sub_self, R.one_mul, R.one_mul, R.one_mul, R.one_mul, R.one_mul,
        R.mul_one, R.mul_neg, R.mul_one, R.mul_zero, R.zero_add,
        R.zero_add, R.add_zero]
    rw [← h11, R.add_mul, R.one_mul, R.sub_eq_add_neg, R.neg_add]
    have hgoal : ∀ a b : R, a + (-b + (-b + 1)) = (1 : R) + a + (-b + -b) := fun a b => by
      rw [R.add_comm (-b) 1, ← R.add_assoc (-b) 1 (-b), R.add_comm (-b) 1,
          R.add_assoc (1 : R) (-b) (-b), R.add_comm a (1 + (-b + -b)),
          R.add_assoc (1 : R) (-b + -b) a, R.add_comm (-b + -b) a, ← R.add_assoc (1 : R) a]
    exact hgoal (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)

theorem witnessTraj_isRayTrajectory {B : R} (hB : (0 : R) < B) :
    IsRayTrajectory2 revTriangle unitTempering (witnessTraj B) := by
  intro t ht
  have h01 : (0 : R) < (1 : R) := R.ofQ_lt (by change (0 : Int) * 1 < 1 * 1; omega)
  have h4pos : (0 : R) < (4 : R) := R.ofQ_lt (by change (0 : Int) * 1 < 4 * 1; omega)
  have h4B : (0 : R) < (4 : R) * B := R.mul_pos h4pos hB
  have he1_pos : (0 : R) < R.exp ((-1 : R) * t) := R.exp_pos _
  have he3_pos : (0 : R) < R.exp ((-3 : R) * t) := R.exp_pos _
  -- Show exp(-3t) ≤ exp(-t) for t ≥ 0
  have he3_le_e1 : R.exp ((-3 : R) * t) ≤ R.exp ((-1 : R) * t) := by
    have hsplit : (-3 : R) * t = (-1 : R) * t + (-2 : R) * t := by
      have h12 : (3 : R) = (1 : R) + (2 : R) := by
        change R.ofQ (Q.ofNat 3) = R.ofQ (Q.ofNat 1) + R.ofQ (Q.ofNat 2)
        rw [← R.ofQ_add]
        exact congrArg R.ofQ (Q.ofNat_add 1 2)
      rw [← R.add_mul, ← R.neg_add, ← h12]
    rw [hsplit, R.exp_add]
    have h2t_nonpos : (-2 : R) * t ≤ 0 := by
      have h2t : (0 : R) ≤ (2 : R) * t :=
        R.mul_nonneg (R.ofQ_le (by change (0 : Int) * 1 ≤ 2 * 1; omega)) ht
      have := R.neg_le_neg h2t
      have h0n : -(0 : R) = 0 := by have := R.add_neg_cancel (0 : R); rwa [R.zero_add] at this
      rwa [h0n, ← R.neg_mul] at this
    have hle1 := R.exp_le_one_of_nonpos h2t_nonpos
    have := R.mul_le_mul_of_nonneg_left (R.le_of_lt he1_pos) hle1
    rwa [R.mul_one] at this
  have hpos_i : ∀ i : Fin 2, (0 : R) < witnessTraj B t i := by
    intro i
    unfold witnessTraj
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]
      have h1 : (0 : R) < (4 : R) * B * R.exp ((-1 : R) * t) := R.mul_pos h4B he1_pos
      have h2 : (0 : R) < (4 : R) * B * R.exp ((-3 : R) * t) := R.mul_pos h4B he3_pos
      have h3 : (0 : R) < (1 : R) + (4 : R) * B * R.exp ((-1 : R) * t) := by
        have := R.add_lt_add h01 h1; rwa [R.zero_add] at this
      have := R.add_lt_add h3 h2; rwa [R.zero_add] at this
    · simp only [hi, ite_false]
      have hdiff : (0 : R) ≤ (4 : R) * B * R.exp ((-1 : R) * t) - (4 : R) * B * R.exp ((-3 : R) * t) := by
        have hle := R.mul_le_mul_of_nonneg_left (R.le_of_lt h4B) he3_le_e1
        have := R.add_le_add_right hle (-((4 : R) * B * R.exp ((-3 : R) * t)))
        rwa [R.add_neg_cancel] at this
      rw [R.sub_eq_add_neg, R.add_assoc, ← R.sub_eq_add_neg]
      have hlt1 := R.add_lt_add_right h01 ((4 : R) * B * R.exp ((-1 : R) * t) - (4 : R) * B * R.exp ((-3 : R) * t))
      rw [R.zero_add] at hlt1
      exact R.lt_of_le_of_lt hdiff hlt1
  refine ⟨hpos_i, fun i => reactionSum2 revTriangle.reactions (fun _ => 1) (witnessTraj B t) i, ?_, ?_⟩
  · -- Derivatives match the ODE!
    intro i
    have hsum := reactionSum2_revTriangle (witnessTraj B t)
    have hd1 : HasDerivAt (fun s => (4 : R) * B * R.exp ((-1 : R) * s)) t
        ((4 : R) * B * ((-1 : R) * R.exp ((-1 : R) * t))) :=
      hasDerivAt_mul_const ((4 : R) * B) (hasDerivAt_exp_mul (-1 : R) t)
    have hd3 : HasDerivAt (fun s => (4 : R) * B * R.exp ((-3 : R) * s)) t
        ((4 : R) * B * ((-3 : R) * R.exp ((-3 : R) * t))) :=
      hasDerivAt_mul_const ((4 : R) * B) (hasDerivAt_exp_mul (-3 : R) t)
    have h12 : (1 : R) + 1 = 2 := by
      change R.ofQ (Q.ofNat 1) + R.ofQ (Q.ofNat 1) = R.ofQ (Q.ofNat 2)
      rw [← R.ofQ_add, ← Q.ofNat_add]
    have h21 : (2 : R) + 1 = 3 := by
      change R.ofQ (Q.ofNat 2) + R.ofQ (Q.ofNat 1) = R.ofQ (Q.ofNat 3)
      rw [← R.ofQ_add, ← Q.ofNat_add]
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 =>
      have hdA := hasDerivAt_add (hasDerivAt_add (hasDerivAt_const 1 t) hd1) hd3
      have hfunA : (fun s => (1 : R) + (4 : R) * B * R.exp ((-1 : R) * s) +
          (4 : R) * B * R.exp ((-3 : R) * s)) = (fun s => witnessTraj B s ⟨0, by omega⟩) := by
        funext s; rfl
      rw [hfunA] at hdA
      dsimp only
      rw [hsum.1]
      have hvalA : (0 : R) + (4 : R) * B * ((-1 : R) * R.exp ((-1 : R) * t)) +
          (4 : R) * B * ((-3 : R) * R.exp ((-3 : R) * t)) =
          (1 : R) - (2 : R) * witnessTraj B t ⟨0, by omega⟩ + witnessTraj B t ⟨1, by omega⟩ := by
        let u := (4 : R) * B * R.exp ((-1 : R) * t)
        let v := (4 : R) * B * R.exp ((-3 : R) * t)
        have hLHS : (0 : R) + (4 : R) * B * ((-1 : R) * R.exp ((-1 : R) * t)) +
            (4 : R) * B * ((-3 : R) * R.exp ((-3 : R) * t)) = (-u) + (-(3 : R) * v) := by
          dsimp only [u, v]
          rw [R.zero_add, R.neg_mul, R.one_mul, R.mul_neg, R.neg_mul (3 : R),
              R.mul_neg, ← R.mul_assoc ((4 : R) * B) 3, R.mul_comm ((4 : R) * B) 3,
              R.mul_assoc (3 : R) ((4 : R) * B), ← R.neg_mul (3 : R)]
        have hRHS : (1 : R) - (2 : R) * (1 + u + v) + (1 + u - v) = (-u) + (-(3 : R) * v) := by
          rw [R.mul_add, R.mul_add, R.mul_one, ← h12, R.add_mul (1 : R) 1 u, R.one_mul,
              R.add_mul (1 : R) 1 v, R.one_mul, ← h21, ← h12, R.neg_add, R.add_mul,
              R.neg_add, R.add_mul, R.neg_mul, R.one_mul]
          rw [R.sub_eq_add_neg, R.neg_add, R.neg_add, R.neg_add, R.neg_add, R.neg_add,
              R.sub_eq_add_neg]
          have hcan1 : ∀ a b : R, (1 : R) + ((-1 + -1) + a) + (1 + b) = a + b := by
            intro a b
            rw [R.add_assoc (-1) (-1) a, ← R.add_assoc (1 : R) (-1), R.add_neg_cancel, R.zero_add,
                R.add_comm (-1) a, R.add_assoc a (-1), ← R.add_assoc (-1) 1, R.neg_add_cancel, R.zero_add]
          rw [R.add_assoc (-(1 : R) + -1) (-u + -u), R.add_assoc (1 : R) u (-v), hcan1,
              R.add_assoc (-u + -u), R.add_comm (-v + -v) (u + -v),
              ← R.add_assoc (-u + -u) (u + -v), ← R.add_assoc (-u + -u) u (-v),
              R.add_assoc (-u) (-u) u, R.neg_add_cancel, R.add_zero,
              R.add_assoc (-u) (-v) (-v + -v), ← R.add_assoc (-v) (-v) (-v)]
        change _ = (1 : R) - (2 : R) * (1 + u + v) + (1 + u - v)
        rw [hLHS, hRHS]
      rwa [hvalA] at hdA
    | 1 =>
      have hdB := hasDerivAt_sub (hasDerivAt_add (hasDerivAt_const 1 t) hd1) hd3
      have hfunB : (fun s => (1 : R) + (4 : R) * B * R.exp ((-1 : R) * s) -
          (4 : R) * B * R.exp ((-3 : R) * s)) = (fun s => witnessTraj B s ⟨1, by omega⟩) := by
        funext s; rfl
      rw [hfunB] at hdB
      dsimp only
      rw [hsum.2]
      have hvalB : (0 : R) + (4 : R) * B * ((-1 : R) * R.exp ((-1 : R) * t)) -
          (4 : R) * B * ((-3 : R) * R.exp ((-3 : R) * t)) =
          (1 : R) + witnessTraj B t ⟨0, by omega⟩ - (2 : R) * witnessTraj B t ⟨1, by omega⟩ := by
        let u := (4 : R) * B * R.exp ((-1 : R) * t)
        let v := (4 : R) * B * R.exp ((-3 : R) * t)
        have hLHS : (0 : R) + (4 : R) * B * ((-1 : R) * R.exp ((-1 : R) * t)) -
            (4 : R) * B * ((-3 : R) * R.exp ((-3 : R) * t)) = (-u) + (3 : R) * v := by
          dsimp only [u, v]
          rw [R.zero_add, R.neg_mul, R.one_mul, R.mul_neg, R.neg_mul (3 : R),
              R.mul_neg, R.sub_eq_add_neg, R.neg_neg, ← R.mul_assoc ((4 : R) * B) 3,
              R.mul_comm ((4 : R) * B) 3, R.mul_assoc (3 : R) ((4 : R) * B)]
        have hRHS : (1 : R) + (1 + u + v) - (2 : R) * (1 + u - v) = (-u) + (3 : R) * v := by
          rw [R.mul_sub, R.mul_add, R.mul_one, ← h21, ← h12, R.add_mul (1 : R) 1 u, R.one_mul,
              R.add_mul (1 : R) 1 v, R.one_mul, R.add_mul (1 + 1 : R) 1 v, R.add_mul (1 : R) 1 v,
              R.one_mul]
          rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.neg_add, R.neg_add,
              R.neg_add]
          have h1s : (1 : R) + (1 + u + v) = (1 + 1) + (u + v) := by
            rw [R.add_assoc (1 : R) u v, ← R.add_assoc (1 : R) 1]
          have h2c : ((1 : R) + 1) + ((-1 : R) + -1) = 0 := by
            rw [← R.neg_add, R.add_neg_cancel]
          rw [h1s, ← R.add_assoc ((1 : R) + 1 + (u + v)), R.add_assoc ((1 : R) + 1) (u + v),
              R.add_comm (u + v), ← R.add_assoc ((1 : R) + 1), ← R.add_assoc ((1 : R) + 1),
              h2c, R.zero_add, R.add_comm (-u + -u) (u + v),
              R.add_assoc u v (-u + -u), R.add_comm v (-u + -u),
              ← R.add_assoc u (-u + -u), ← R.add_assoc u (-u), R.add_neg_cancel, R.zero_add,
              R.add_assoc (-u) v (v + v), R.add_comm v (v + v)]
        change _ = (1 : R) + (1 + u + v) - (2 : R) * (1 + u - v)
        rw [hLHS, hRHS]
      rwa [hvalB] at hdB
    | _ + 2 => omega
  · -- Fiber membership with k_r = 1 ∈ [1, 1]
    refine ⟨hpos_i, fun _ => 1, fun _ _ => ⟨R.le_refl 1, R.le_refl 1⟩, fun _ => rfl⟩

/-- Numerical lower bounds at `t = 1`:
    `1/3 < exp(-1) < 1/2` and `1/4 < exp(-1) - exp(-3)`. -/
theorem exp_neg_one_bounds :
    R.ofQ (Q.mk 1 3 (by omega)) < R.exp (-1 : R) ∧
    R.ofQ (Q.mk 1 4 (by omega)) < R.exp (-1 : R) - R.exp (-3 : R) := by
  have he_pos : (0 : R) < R.exp 1 := R.exp_pos 1
  have hem_pos : (0 : R) < R.exp (-1 : R) := R.exp_pos (-1 : R)
  have hprod : R.exp (-1 : R) * R.exp 1 = 1 := by
    rw [← R.exp_add, R.neg_add_cancel, R.exp_zero]
  have hlt3 := R.exp_one_lt_three
  have hgt2 := R.exp_one_gt_two
  have h13_pos : (0 : R) < R.ofQ (Q.mk 1 3 (by omega)) :=
    R.ofQ_lt (Q.mk_pos 1 3 (by omega) (by omega))
  have h12_pos : (0 : R) < halfR := halfR_pos
  have h3_inv : R.ofQ (Q.mk 1 3 (by omega)) * (3 : R) = 1 := by
    change R.ofQ (Q.mk 1 3 (by omega)) * R.ofQ (Q.ofNat 3) = R.ofQ 1
    rw [← R.ofQ_mul]
    exact congrArg R.ofQ (Quotient.sound (by change (1 * (3 : Int)) * 1 = 1 * ↑(3 * 1); omega))
  have h13_lt : R.ofQ (Q.mk 1 3 (by omega)) < R.exp (-1 : R) := by
    have h1 := R.mul_lt_mul_of_pos_left hem_pos hlt3
    rw [hprod] at h1
    have h2 := R.mul_lt_mul_of_pos_left h13_pos h1
    rw [R.mul_one, ← R.mul_assoc, R.mul_comm (R.ofQ (Q.mk 1 3 (by omega))) (R.exp (-1 : R)),
        R.mul_assoc (R.exp (-1 : R)), h3_inv, R.mul_one] at h2
    exact h2
  have hlt_half : R.exp (-1 : R) < halfR := by
    have h1 := R.mul_lt_mul_of_pos_left hem_pos hgt2
    rw [hprod] at h1
    have h2 := R.mul_lt_mul_of_pos_left h12_pos h1
    rw [R.mul_one, ← R.mul_assoc, R.mul_comm halfR (R.exp (-1 : R)),
        R.mul_assoc (R.exp (-1 : R)), R.mul_comm halfR (2 : R),
        two_mul_halfR, R.mul_one] at h2
    exact h2
  refine ⟨h13_lt, ?_⟩
  have he3_eq : R.exp (-3 : R) = R.exp (-1 : R) * (R.exp (-1 : R) * R.exp (-1 : R)) := by
    have h3 : (-3 : R) = (-1 : R) + ((-1 : R) + (-1 : R)) := by
      have h111 : (3 : R) = (1 : R) + ((1 : R) + (1 : R)) := by
        change R.ofQ (Q.ofNat 3) = R.ofQ (Q.ofNat 1) + (R.ofQ (Q.ofNat 1) + R.ofQ (Q.ofNat 1))
        rw [← R.ofQ_add, ← R.ofQ_add]
        exact congrArg R.ofQ (by rw [← Q.ofNat_add, ← Q.ofNat_add])
      rw [← R.neg_add, ← R.neg_add, ← h111]
    rw [h3, R.exp_add, R.exp_add]
  have hsq_lt : R.exp (-1 : R) * R.exp (-1 : R) < R.ofQ (Q.mk 1 4 (by omega)) := by
    have h1 := R.mul_lt_mul_of_pos_left hem_pos hlt_half
    have h2 := R.mul_lt_mul_of_pos_right h12_pos hlt_half
    have h4 : halfR * halfR = R.ofQ (Q.mk 1 4 (by omega)) := by
      change R.ofQ halfQ * R.ofQ halfQ = R.ofQ (Q.mk 1 4 (by omega))
      rw [← R.ofQ_mul]
      exact congrArg R.ofQ (Quotient.sound (by change (1 * (1 : Int)) * 4 = 1 * ↑(2 * 2); omega))
    rw [← h4]
    exact R.lt_trans h1 h2
  have he3_lt : R.exp (-3 : R) < R.exp (-1 : R) * R.ofQ (Q.mk 1 4 (by omega)) := by
    rw [he3_eq]; exact R.mul_lt_mul_of_pos_left hem_pos hsq_lt
  -- exp(-1) - exp(-3) > exp(-1) * (3/4) > (1/3) * (3/4) = 1/4
  have h34 : (1 : R) - R.ofQ (Q.mk 1 4 (by omega)) = R.ofQ (Q.mk 3 4 (by omega)) := by
    change R.ofQ (Q.ofNat 1) - R.ofQ (Q.mk 1 4 (by omega)) = R.ofQ (Q.mk 3 4 (by omega))
    rw [← R.ofQ_sub]
    exact congrArg R.ofQ (Quotient.sound (by
      change (1 * 4 + (-1) * 1 : Int) * 4 = 3 * ↑(1 * 4); omega))
  have hdiff_gt : R.exp (-1 : R) * R.ofQ (Q.mk 3 4 (by omega)) < R.exp (-1 : R) - R.exp (-3 : R) := by
    rw [← h34, R.mul_sub, R.mul_one]
    have hneg : -R.exp (-1 : R) * R.ofQ (Q.mk 1 4 (by omega)) < -R.exp (-3 : R) := by
      have := R.add_lt_add_right he3_lt (-(R.exp (-3 : R)) + -(R.exp (-1 : R) * R.ofQ (Q.mk 1 4 (by omega))))
      have hl : R.exp (-3 : R) + (-R.exp (-3 : R) + -(R.exp (-1 : R) * R.ofQ (Q.mk 1 4 (by omega)))) =
          -R.exp (-1 : R) * R.ofQ (Q.mk 1 4 (by omega)) := by
        rw [← R.add_assoc, R.add_neg_cancel, R.zero_add, R.neg_mul]
      have hr : R.exp (-1 : R) * R.ofQ (Q.mk 1 4 (by omega)) +
          (-R.exp (-3 : R) + -(R.exp (-1 : R) * R.ofQ (Q.mk 1 4 (by omega)))) = -R.exp (-3 : R) := by
        rw [R.add_comm (-R.exp (-3 : R)), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rwa [hl, hr] at this
    have := R.add_lt_add_right hneg (R.exp (-1 : R))
    rwa [R.neg_mul, R.add_comm _ (R.exp (-1 : R)), R.add_comm (-R.exp (-3 : R)) (R.exp (-1 : R))] at this
  have hprod14 : R.ofQ (Q.mk 1 3 (by omega)) * R.ofQ (Q.mk 3 4 (by omega)) =
      R.ofQ (Q.mk 1 4 (by omega)) := by
    rw [← R.ofQ_mul]
    exact congrArg R.ofQ (Quotient.sound (by change (1 * (3 : Int)) * 4 = 1 * ↑(3 * 4); omega))
  rw [← hprod14]
  exact R.lt_trans (R.mul_lt_mul_of_pos_right (R.ofQ_lt (Q.mk_pos 3 4 (by omega) (by omega))) h13_lt) hdiff_gt

/-- **Main Theorem (Negative Resolution of Remark 8.6 in arXiv:1305.5303):**
    The 2-species reversible triangle `0 <-> A <-> B <-> 0` with constant unit
    rate constants is:
    1. reversible (hence weakly reversible, single linkage class, deficiency 0),
    2. strongly endotactic (Definition 3.12),
    3. full-dimensional (`H = R^2`, so `relint(P) = R_{>0}^2`), and
    4. NOT repelled by the non-origin vertex `(∞, ∞) ∈ [0, ∞]^2` (Definition 4.1). -/
theorem remark_8_6_counterexample :
    IsReversible2 revTriangle ∧
    IsStronglyEndotactic2 revTriangle ∧
    (∀ w : Fin 2 → R, InStoichOrth2 revTriangle w → w ⟨0, by omega⟩ = 0 ∧ w ⟨1, by omega⟩ = 0) ∧
    ¬ IsRepelledByVertex2 revTriangle unitTempering vInfty := by
  refine ⟨revTriangle_isReversible, revTriangle_isStronglyEndotactic, revTriangle_full_stoich, ?_⟩
  intro hrep
  -- Take O₁ = (2, ∞] × (2, ∞], an open neighborhood of (∞, ∞) in [0, ∞]^2.
  let U2 : ExtNonneg → Prop := fun p =>
    match p with
    | ExtNonneg.finite x _ => (2 : R) < x
    | ExtNonneg.infty => True
  let O₁ : (Fin 2 → ExtNonneg) → Prop := fun p => ∀ i : Fin 2, U2 (p i)
  have hU2_open : IsOpen1D U2 := by
    constructor
    · intro x hx h2x
      have hdiff : (0 : R) < x - 2 := by
        have := R.add_lt_add_right h2x (-2 : R); rwa [R.add_neg_cancel] at this
      refine ⟨x - 2, hdiff, fun y hy hlt => ?_⟩
      -- |y - x| < x - 2 ⇒ -(x - 2) < y - x ⇒ 2 < y
      have h1 : x - y < x - 2 := R.lt_of_le_of_lt (by rw [R.abs_sub_comm]; exact R.le_abs_self (x - y)) hlt
      have h2 := R.add_lt_add_right h1 (-x + (y + 2))
      have hl : (x - y) + (-x + (y + 2)) = 2 := by
        rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-y) (-x + (y + 2)),
            ← R.add_assoc x (-x + (y + 2)), ← R.add_assoc x (-x), R.add_neg_cancel, R.zero_add,
            R.add_comm y 2, R.add_assoc (2 : R) y (-y), R.add_neg_cancel, R.add_zero]
      have hr : (x - 2) + (-x + (y + 2)) = y := by
        rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-2) (-x + (y + 2)),
            ← R.add_assoc x (-x + (y + 2)), ← R.add_assoc x (-x), R.add_neg_cancel, R.zero_add,
            R.add_assoc y 2 (-2), R.add_neg_cancel, R.add_zero]
      rwa [hl, hr] at h2
    · intro _
      exact ⟨2, R.ofQ_lt (by change (0 : Int) * 1 < 2 * 1; omega), fun y _ h2y => h2y, trivial⟩
  have hO1_open : IsOpenProd2 O₁ := fun p hp =>
    ⟨fun _ => U2, fun i => ⟨hU2_open, hp i⟩, fun _ hq => hq⟩
  have hO1_v : O₁ vInfty := fun _ => trivial
  obtain ⟨O₂, hO2_open, hO2_v, _, hno_enter⟩ := hrep O₁ hO1_open hO1_v
  obtain ⟨U, hU, hU_sub⟩ := hO2_open vInfty hO2_v
  obtain ⟨B0, hB0_pos, hB0, _⟩ := (hU ⟨0, by omega⟩).1.2 (hU ⟨0, by omega⟩).2
  obtain ⟨B1, hB1_pos, hB1, _⟩ := (hU ⟨1, by omega⟩).1.2 (hU ⟨1, by omega⟩).2
  -- Let B = B0 + B1 > 0, so B0 ≤ B and B1 ≤ B without needing Decidable!
  let B : R := B0 + B1
  have hB_pos : (0 : R) < B := by
    have := R.add_lt_add hB0_pos hB1_pos; rwa [R.zero_add] at this
  have hB0_le : B0 ≤ B := by
    have := R.add_le_add_right (R.le_of_lt hB1_pos) B0; rwa [R.zero_add, R.add_comm] at this
  have hB1_le : B1 ≤ B := by
    have := R.add_le_add_right (R.le_of_lt hB0_pos) B1; rwa [R.zero_add] at this
  have htraj := witnessTraj_isRayTrajectory hB_pos
  have hstart_out : ¬ O₁ (embedPos2 (witnessTraj B 0) (htraj 0 (R.le_refl 0)).1) := by
    intro hO1
    have hB_coord : (2 : R) < witnessTraj B 0 ⟨1, by omega⟩ := hO1 ⟨1, by omega⟩
    have hval1 : witnessTraj B 0 ⟨1, by omega⟩ = 1 := by
      change (1 : R) + (4 : R) * B * R.exp ((-1 : R) * 0) - (4 : R) * B * R.exp ((-3 : R) * 0) = 1
      rw [R.mul_zero, R.mul_zero, R.exp_zero, R.mul_one, R.sub_eq_add_neg,
          R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [hval1] at hB_coord
    have h12 : (1 : R) ≤ (2 : R) := R.ofQ_le (by change (1 : Int) * 1 ≤ 2 * 1; omega)
    exact h12 hB_coord
  have h01 : (0 : R) ≤ (1 : R) := R.ofQ_le (by change (0 : Int) * 1 ≤ 1 * 1; omega)
  have hnot_in := hno_enter (witnessTraj B) htraj hstart_out 1 h01
  apply hnot_in
  apply hU_sub
  obtain ⟨he1_gt, hdiff_gt⟩ := exp_neg_one_bounds
  have h4_pos : (0 : R) < (4 : R) := R.ofQ_lt (by change (0 : Int) * 1 < 4 * 1; omega)
  have h4B_pos : (0 : R) < (4 : R) * B := R.mul_pos h4_pos hB_pos
  have h4_14 : (4 : R) * R.ofQ (Q.mk 1 4 (by omega)) = 1 := by
    change R.ofQ (Q.ofNat 4) * R.ofQ (Q.mk 1 4 (by omega)) = R.ofQ 1
    rw [← R.ofQ_mul]
    exact congrArg R.ofQ (Quotient.sound (by change (4 * (1 : Int)) * 1 = 1 * ↑(1 * 4); omega))
  have h1_pos : (0 : R) < (1 : R) := R.ofQ_lt (by change (0 : Int) * 1 < 1 * 1; omega)
  intro i
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 =>
    apply hB0
    change B0 < (1 : R) + (4 : R) * B * R.exp ((-1 : R) * 1) + (4 : R) * B * R.exp ((-3 : R) * 1)
    rw [R.mul_one, R.mul_one]
    have h14_lt_13 : R.ofQ (Q.mk 1 4 (by omega)) < R.ofQ (Q.mk 1 3 (by omega)) :=
      R.ofQ_lt (by change (1 : Int) * 3 < 1 * 4; omega)
    have hgtB : B < (4 : R) * B * R.exp (-1 : R) := by
      have h1 := R.mul_lt_mul_of_pos_left h4B_pos (R.lt_trans h14_lt_13 he1_gt)
      have h2 : (4 : R) * B * R.ofQ (Q.mk 1 4 (by omega)) = B := by
        rw [R.mul_comm (4 : R) B, R.mul_assoc, h4_14, R.mul_one]
      rwa [h2] at h1
    have hpos3 : (0 : R) < (4 : R) * B * R.exp (-3 : R) := R.mul_pos h4B_pos (R.exp_pos _)
    have hsum1 : B < (1 : R) + (4 : R) * B * R.exp (-1 : R) := by
      have := R.add_lt_add h1_pos hgtB; rwa [R.zero_add] at this
    have hsum2 : B < (1 : R) + (4 : R) * B * R.exp (-1 : R) + (4 : R) * B * R.exp (-3 : R) := by
      have := R.add_lt_add hsum1 hpos3; rwa [R.add_zero] at this
    exact R.lt_of_le_of_lt hB0_le hsum2
  | 1 =>
    apply hB1
    change B1 < (1 : R) + (4 : R) * B * R.exp ((-1 : R) * 1) - (4 : R) * B * R.exp ((-3 : R) * 1)
    rw [R.mul_one, R.mul_one, R.sub_eq_add_neg, R.add_assoc, ← R.sub_eq_add_neg, ← R.mul_sub]
    have hgtB : B < (4 : R) * B * (R.exp (-1 : R) - R.exp (-3 : R)) := by
      have h1 := R.mul_lt_mul_of_pos_left h4B_pos hdiff_gt
      have h2 : (4 : R) * B * R.ofQ (Q.mk 1 4 (by omega)) = B := by
        rw [R.mul_comm (4 : R) B, R.mul_assoc, h4_14, R.mul_one]
      rwa [h2] at h1
    have hsum1 : B < (1 : R) + (4 : R) * B * (R.exp (-1 : R) - R.exp (-3 : R)) := by
      have := R.add_lt_add h1_pos hgtB; rwa [R.zero_add] at this
    exact R.lt_of_le_of_lt hB1_le hsum1
  | _ + 2 => omega

end GMSCounterexample

#print axioms GMSCounterexample.remark_8_6_counterexample
