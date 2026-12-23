/-!
# Counterexample to Fornæss–Sibony (2001) Question 2.15 for Entire Maps on C^2

Target problem: J. E. Fornæss and N. Sibony,
"Some open problems in higher dimensional complex analysis and complex dynamics",
Publicacions Matemàtiques 45(2) (2001), 529–547, Question 2.15 (pp. 532–533):

  "Let f be a holomorphic selfmap of P^k. Let Ω(f) be the nonwandering set.
   Recall that a point is nonwandering if for every neighborhood U of p,
   there is an n > 1 such that f^n(U) ∩ U ≠ ∅. The question is to describe Ω(f).
   Define a Siegel set as a closed analytic set X in an open set V ⊂ P^k such
   that there is a subsequence n_i → ∞ with f^{n_i}|_X → Id|_X. Is Ω(f) the
   closure of the periodic points together with Siegel analytic sets?
   Can there be a counterexample for entire maps on C^2? (Probably yes.)"

Main result: We construct an explicit entire map f : C^2 → C^2,
  f(z, w) = (z / 2, w + 1 - z * exp(w^2)),
and prove in pure Init-only Lean 4 (zero external imports):
1. f is entire on C^2 (complex Fréchet differentiable at every point of C^2).
2. f has no recurrent points in C^2; in particular, f has no periodic points
   and no nonempty Siegel set (of any dimension, even allowing arbitrary subsets
   X ⊆ C^2 with pointwise convergence f^{n_i}|_X → Id|_X). Hence the closure of
   the union of periodic points and Siegel sets is empty.
3. (0, 0) ∈ Ω(f): for every ε > 0, there exist n ≥ 20 (so n > 1) and q ∈ B(0, ε)
   such that f^n(q) ∈ B(0, ε).
4. Consequently, Ω(f) is strictly larger than the closure of periodic points
   together with Siegel analytic sets, giving an unconditional affirmative answer
   to the entire-map counterexample question of Fornæss–Sibony Question 2.15.
-/

namespace FornaessSibonyQ215

/-! ## Section 1: Exact Rational Numbers `RatQ` -/

structure RatRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatRep.equiv (a b : RatRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem RatRep.equiv_refl (a : RatRep) : RatRep.equiv a a := rfl

theorem RatRep.equiv_symm {a b : RatRep} (h : RatRep.equiv a b) : RatRep.equiv b a := h.symm

theorem RatRep.equiv_trans {a b c : RatRep}
    (h1 : RatRep.equiv a b) (h2 : RatRep.equiv b c) : RatRep.equiv a c := by
  unfold RatRep.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance RatRep.setoid : Setoid RatRep where
  r := RatRep.equiv
  iseqv := ⟨RatRep.equiv_refl, RatRep.equiv_symm, RatRep.equiv_trans⟩

abbrev RatQ : Type := Quotient RatRep.setoid

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  Quotient.mk RatRep.setoid ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := mk n 1 (by omega)
def ofNat (n : Nat) : RatQ := ofInt (n : Int)

instance : Zero RatQ := ⟨ofInt 0⟩
instance : One RatQ := ⟨ofInt 1⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩

def addRep (a b : RatRep) : RatRep :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def negRep (a : RatRep) : RatRep :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulRep (a b : RatRep) : RatRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def absRep (a : RatRep) : RatRep :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

private theorem addRep_congr {a1 a2 b1 b2 : RatRep}
    (ha : a1 ≈ a2) (hb : b1 ≈ b2) : addRep a1 b1 ≈ addRep a2 b2 := by
  change a1.num * (a2.den : Int) = a2.num * (a1.den : Int) at ha
  change b1.num * (b2.den : Int) = b2.num * (b1.den : Int) at hb
  change (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) =
         (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul]
  grind

private theorem negRep_congr {a1 a2 : RatRep} (ha : a1 ≈ a2) : negRep a1 ≈ negRep a2 := by
  change a1.num * (a2.den : Int) = a2.num * (a1.den : Int) at ha
  change (-a1.num) * (a2.den : Int) = (-a2.num) * (a1.den : Int)
  grind

private theorem mulRep_congr {a1 a2 b1 b2 : RatRep}
    (ha : a1 ≈ a2) (hb : b1 ≈ b2) : mulRep a1 b1 ≈ mulRep a2 b2 := by
  change a1.num * (a2.den : Int) = a2.num * (a1.den : Int) at ha
  change b1.num * (b2.den : Int) = b2.num * (b1.den : Int) at hb
  change (a1.num * b1.num) * ((a2.den * b2.den : Nat) : Int) =
         (a2.num * b2.num) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul]
  grind

private theorem absRep_congr {a1 a2 : RatRep} (ha : a1 ≈ a2) : absRep a1 ≈ absRep a2 := by
  change a1.num * (a2.den : Int) = a2.num * (a1.den : Int) at ha
  change (a1.num.natAbs : Int) * (a2.den : Int) = (a2.num.natAbs : Int) * (a1.den : Int)
  have hnat : a1.num.natAbs * a2.den = a2.num.natAbs * a1.den := by
    have := congrArg Int.natAbs ha
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this
  have := congrArg (fun k : Nat => (k : Int)) hnat
  simp only [Int.natCast_mul] at this
  exact this

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk RatRep.setoid (addRep a b))
    (fun _ _ _ _ ha hb => Quotient.sound (addRep_congr ha hb))

def neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk RatRep.setoid (negRep a))
    (fun _ _ ha => Quotient.sound (negRep_congr ha))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk RatRep.setoid (mulRep a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mulRep_congr ha hb))

def abs : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk RatRep.setoid (absRep a))
    (fun _ _ ha => Quotient.sound (absRep_congr ha))

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨fun a b => add a (neg b)⟩
instance : Mul RatQ := ⟨mul⟩

def leRep (a b : RatRep) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem leRep_congr {a1 a2 b1 b2 : RatRep}
    (ha : a1 ≈ a2) (hb : b1 ≈ b2) : leRep a1 b1 ↔ leRep a2 b2 := by
  change a1.num * (a2.den : Int) = a2.num * (a1.den : Int) at ha
  change b1.num * (b2.den : Int) = b2.num * (b1.den : Int) at hb
  unfold leRep
  have ha1 : (0 : Int) < (a1.den : Int) := by have := a1.den_pos; omega
  have ha2 : (0 : Int) < (a2.den : Int) := by have := a2.den_pos; omega
  have hb1 : (0 : Int) < (b1.den : Int) := by have := b1.den_pos; omega
  have hb2 : (0 : Int) < (b2.den : Int) := by have := b2.den_pos; omega
  have h12 : (0 : Int) < (a2.den : Int) * (b2.den : Int) := Int.mul_pos ha2 hb2
  have h11 : (0 : Int) < (a1.den : Int) * (b1.den : Int) := Int.mul_pos ha1 hb1
  constructor
  · intro h
    have hmul : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) ≤
                b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt h12)
    have lhs_eq : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
                  (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by grind
    have rhs_eq : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
                  (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by grind
    rw [lhs_eq, rhs_eq] at hmul
    exact Int.le_of_mul_le_mul_right hmul h11
  · intro h
    have hmul : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) ≤
                b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt h11)
    have lhs_eq : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
                  (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by grind
    have rhs_eq : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
                  (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by grind
    rw [lhs_eq, rhs_eq] at hmul
    exact Int.le_of_mul_le_mul_right hmul h12

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ leRep (fun _ _ _ _ ha hb => propext (leRep_congr ha hb))

def lt (a b : RatQ) : Prop := le a b ∧ a ≠ b

instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

def invRep (a : RatRep) : RatRep :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else
    ⟨0, 1, by omega⟩

private theorem invRep_congr {a1 a2 : RatRep} (ha : a1 ≈ a2) : invRep a1 ≈ invRep a2 := by
  change a1.num * (a2.den : Int) = a2.num * (a1.den : Int) at ha
  have hd1 : (0 : Int) < (a1.den : Int) := by have := a1.den_pos; omega
  have hd2 : (0 : Int) < (a2.den : Int) := by have := a2.den_pos; omega
  unfold invRep
  by_cases h1 : a1.num > 0
  · have h2 : a2.num > 0 := by
      have hm : 0 < a1.num * (a2.den : Int) := Int.mul_pos h1 hd2
      rw [ha] at hm
      exact Classical.byContradiction fun hle => by
        have : a2.num * (a1.den : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
        omega
    simp only [h1, h2, ↓reduceDIte]
    change (a1.den : Int) * (a2.num.natAbs : Int) = (a2.den : Int) * (a1.num.natAbs : Int)
    have hn1 : (a1.num.natAbs : Int) = a1.num := by omega
    have hn2 : (a2.num.natAbs : Int) = a2.num := by omega
    grind
  · by_cases h1n : a1.num < 0
    · have h2p : ¬ (a2.num > 0) := by
        intro h2
        have hm : 0 < a2.num * (a1.den : Int) := Int.mul_pos h2 hd1
        rw [← ha] at hm
        have : a1.num * (a2.den : Int) ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd2)
        omega
      have h2n : a2.num < 0 := by
        have hm : a1.num * (a2.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        rw [ha] at hm
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a2.num * (a1.den : Int) := Int.mul_nonneg (by omega) (Int.le_of_lt hd1)
          omega
      simp only [h1, h1n, h2p, h2n, ↓reduceDIte]
      change (-(a1.den : Int)) * (a2.num.natAbs : Int) = (-(a2.den : Int)) * (a1.num.natAbs : Int)
      have hn1 : (a1.num.natAbs : Int) = -a1.num := by omega
      have hn2 : (a2.num.natAbs : Int) = -a2.num := by omega
      grind
    · have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        have hd1ne : (a1.den : Int) ≠ 0 := by omega
        exact Int.eq_of_mul_eq_mul_right hd1ne (by rw [← ha, Int.zero_mul])
      simp only [h1, h1n, h2z, gt_iff_lt, Int.lt_irrefl, ↓reduceDIte]
      exact RatRep.equiv_refl _

def inv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk RatRep.setoid (invRep a))
    (fun _ _ ha => Quotient.sound (invRep_congr ha))

/-! ### Algebraic and Order Properties of `RatQ` -/

theorem add_comm (a b : RatQ) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((y.den * x.den : Nat) : Int) =
           (y.num * (x.den : Int) + x.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem add_assoc (a b c : RatQ) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change ((x.num * (y.den : Int) + y.num * (x.den : Int)) * (z.den : Int) +
             z.num * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * ((y.den * z.den : Nat) : Int) +
             (y.num * (z.den : Int) + z.num * (y.den : Int)) * (x.den : Int)) *
             ((x.den * y.den * z.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem zero_add (a : RatQ) : 0 + a = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (0 * (x.den : Int) + x.num * (1 : Nat)) * (x.den : Int) =
           x.num * ((1 * x.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem add_zero (a : RatQ) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : RatQ) : a + -a = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (x.num * (x.den : Int) + (-x.num) * (x.den : Int)) * (1 : Nat) =
           0 * ((x.den * x.den : Nat) : Int)
    grind)

theorem neg_add_cancel (a : RatQ) : -a + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : RatQ) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change (x.num * y.num) * ((y.den * x.den : Nat) : Int) =
           (y.num * x.num) * ((x.den * y.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem mul_assoc (a b c : RatQ) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change (x.num * y.num * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * (y.num * z.num)) * ((x.den * y.den * z.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem one_mul (a : RatQ) : 1 * a = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (1 * x.num) * (x.den : Int) = x.num * ((1 * x.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem mul_one (a : RatQ) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : RatQ) : 0 * a = 0 :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (0 * x.num) * (1 : Nat) = 0 * ((1 * x.den : Nat) : Int)
    grind)

theorem mul_zero (a : RatQ) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem mul_add (a b c : RatQ) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change (x.num * (y.num * (z.den : Int) + z.num * (y.den : Int))) *
             ((x.den * y.den * (x.den * z.den) : Nat) : Int) =
           (x.num * y.num * ((x.den * z.den : Nat) : Int) +
             x.num * z.num * ((x.den * y.den : Nat) : Int)) *
             ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind)

theorem add_mul (a b c : RatQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem sub_eq_add_neg (a b : RatQ) : a - b = a + -b := rfl
theorem sub_self (a : RatQ) : a - a = 0 := add_neg_cancel a

theorem neg_mul (a b : RatQ) : (-a) * b = -(a * b) :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change ((-x.num) * y.num) * ((x.den * y.den : Nat) : Int) =
           (-(x.num * y.num)) * ((x.den * y.den : Nat) : Int)
    grind)

theorem mul_neg (a b : RatQ) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : RatQ) : -(-a) = a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change (-(-x.num)) * (x.den : Int) = x.num * (x.den : Int); grind)

theorem neg_add (a b : RatQ) : -(a + b) = -a + -b :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change (-(x.num * (y.den : Int) + y.num * (x.den : Int))) * ((x.den * y.den : Nat) : Int) =
           ((-x.num) * (y.den : Int) + (-y.num) * (x.den : Int)) * ((x.den * y.den : Nat) : Int)
    grind)

theorem mul_inv_cancel {a : RatQ} (ha : a ≠ 0) : a * inv a = 1 := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hne : x.num ≠ 0 := by
    intro h0
    apply hx
    apply Quotient.sound
    change x.num * (1 : Nat) = 0 * (x.den : Int)
    rw [h0]; simp
  apply Quotient.sound
  change (x.num * (invRep x).num) * (1 : Nat) = 1 * ((x.den * (invRep x).den : Nat) : Int)
  unfold invRep
  by_cases hp : x.num > 0
  · simp only [hp, ↓reduceDIte, Int.natCast_mul]
    have : (x.num.natAbs : Int) = x.num := by omega
    grind
  · have hn : x.num < 0 := by omega
    simp only [hp, hn, ↓reduceDIte, Int.natCast_mul]
    have : (x.num.natAbs : Int) = -x.num := by omega
    grind

theorem inv_mul_cancel {a : RatQ} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem le_refl (a : RatQ) : a ≤ a :=
  Quotient.inductionOn a fun _ => Int.le_refl _

theorem le_antisymm {a b : RatQ} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun _ _ h1 h2 => Quotient.sound (Int.le_antisymm h1 h2)) h1 h2

theorem le_trans {a b c : RatQ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Quotient.inductionOn₃ a b c (fun x y z h1 h2 => by
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h1
    change y.num * (z.den : Int) ≤ z.num * (y.den : Int) at h2
    change x.num * (z.den : Int) ≤ z.num * (x.den : Int)
    have hx : (0 : Int) < (x.den : Int) := by have := x.den_pos; omega
    have hy : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
    have hz : (0 : Int) < (z.den : Int) := by have := z.den_pos; omega
    have hm1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
    have hm2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
    have hm3 : (x.num * (z.den : Int)) * (y.den : Int) ≤ (z.num * (x.den : Int)) * (y.den : Int) := by
      grind
    exact Int.le_of_mul_le_mul_right hm3 hy) h1 h2

theorem le_total (a b : RatQ) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun _ _ => Int.le_total _ _

theorem lt_iff_le_not_le {a b : RatQ} : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := by
  constructor
  · rintro ⟨hle, hne⟩
    exact ⟨hle, fun hge => hne (le_antisymm hle hge)⟩
  · rintro ⟨hle, hnge⟩
    exact ⟨hle, fun heq => hnge (heq ▸ le_refl a)⟩

theorem lt_iff_not_le {a b : RatQ} : a < b ↔ ¬ (b ≤ a) := by
  rw [lt_iff_le_not_le]
  constructor
  · exact And.right
  · intro h; cases le_total a b with
    | inl h1 => exact ⟨h1, h⟩
    | inr h2 => exact absurd h2 h

theorem le_of_lt {a b : RatQ} (h : a < b) : a ≤ b := h.1

theorem lt_trans {a b c : RatQ} (h1 : a < b) (h2 : b < c) : a < c :=
  ⟨le_trans h1.1 h2.1, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2.1))⟩

theorem lt_of_le_of_lt {a b c : RatQ} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_of_lt_of_le {a b c : RatQ} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

theorem add_le_add_right {a b : RatQ} (h : a ≤ b) (c : RatQ) : a + c ≤ b + c :=
  Quotient.inductionOn₃ a b c (fun x y z h => by
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h
    change (x.num * (z.den : Int) + z.num * (x.den : Int)) * ((y.den * z.den : Nat) : Int) ≤
           (y.num * (z.den : Int) + z.num * (y.den : Int)) * ((x.den * z.den : Nat) : Int)
    have hz : (0 : Int) ≤ (z.den : Int) * (z.den : Int) :=
      Int.mul_nonneg (by omega) (by omega)
    have hm := Int.mul_le_mul_of_nonneg_right h hz
    simp only [Int.natCast_mul]; grind) h

theorem add_le_add_left {a b : RatQ} (h : a ≤ b) (c : RatQ) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right h c

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {a b : RatQ} (h : a < b) (c : RatQ) : a + c < b + c := by
  refine ⟨add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have := congrArg (· + -c) heq
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at this
  exact this

theorem add_lt_add_left {a b : RatQ} (h : a < b) (c : RatQ) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_right h c

theorem add_lt_add {a b c d : RatQ} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_le_neg {a b : RatQ} (h : a ≤ b) : -b ≤ -a :=
  Quotient.inductionOn₂ a b (fun x y h => by
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h
    change (-y.num) * (x.den : Int) ≤ (-x.num) * (y.den : Int)
    grind) h

theorem mul_nonneg {a b : RatQ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Quotient.inductionOn₂ a b (fun x y ha hb => by
    change 0 * (x.den : Int) ≤ x.num * (1 : Nat) at ha
    change 0 * (y.den : Int) ≤ y.num * (1 : Nat) at hb
    change 0 * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * (1 : Nat)
    have hx : 0 ≤ x.num := by grind
    have hy : 0 ≤ y.num := by grind
    have := Int.mul_nonneg hx hy
    grind) ha hb

theorem mul_pos {a b : RatQ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, fun h0 => ?_⟩
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  have hb0 : b ≠ 0 := fun h => hb.2 h.symm
  have : b = 0 := by
    calc b = 1 * b := (one_mul b).symm
      _ = (inv a * a) * b := by rw [inv_mul_cancel ha0]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = inv a * 0 := by rw [← h0]
      _ = 0 := mul_zero _
  exact hb0 this

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have hba : 0 ≤ b - a := by
    have := add_le_add_right h (-a)
    rwa [add_neg_cancel] at this
  have hmul : 0 ≤ (b - a) * c := mul_nonneg hba hc
  have hadd := add_le_add_right hmul (a * c)
  rw [zero_add, sub_eq_add_neg, add_mul, neg_mul, add_assoc, neg_add_cancel, add_zero] at hadd
  exact hadd

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_of_nonneg_right h hc

theorem zero_lt_one : (0 : RatQ) < 1 :=
  ⟨by change (0 : Int) * (1 : Int) ≤ (1 : Int) * (1 : Int); omega,
   fun h => by
     have := Quotient.exact h
     change (0 : Int) * (1 : Int) = (1 : Int) * (1 : Int) at this
     omega⟩

theorem inv_pos {a : RatQ} (ha : 0 < a) : 0 < inv a := by
  rw [lt_iff_not_le]
  intro hle
  have hneg : 0 ≤ -inv a := by
    have := neg_le_neg hle
    have hz : -(0 : RatQ) = 0 := Quotient.sound (by change (-(0 : Int)) * (1 : Int) = (0 : Int) * (1 : Int); simp)
    rwa [hz] at this
  have h1 : 0 ≤ a * (-inv a) := mul_nonneg ha.1 hneg
  rw [mul_neg, mul_inv_cancel (fun h => ha.2 h.symm)] at h1
  have h2 := add_le_add_left h1 1
  rw [add_zero, add_neg_cancel] at h2
  exact zero_lt_one.2 (le_antisymm zero_lt_one.1 h2)

theorem abs_nonneg (a : RatQ) : 0 ≤ abs a :=
  Quotient.inductionOn a fun x => by
    change 0 * (x.den : Int) ≤ (x.num.natAbs : Int) * (1 : Nat)
    omega

theorem le_abs_self (a : RatQ) : a ≤ abs a :=
  Quotient.inductionOn a fun x => by
    change x.num * (x.den : Int) ≤ (x.num.natAbs : Int) * (x.den : Int)
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem neg_le_abs_self (a : RatQ) : -a ≤ abs a :=
  Quotient.inductionOn a fun x => by
    change (-x.num) * (x.den : Int) ≤ (x.num.natAbs : Int) * (x.den : Int)
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem abs_le {a b : RatQ} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    constructor
    · have := neg_le_neg (le_trans (neg_le_abs_self a) h)
      rwa [neg_neg] at this
    · exact le_trans (le_abs_self a) h
  · rintro ⟨h1, h2⟩
    refine Quotient.inductionOn₂ a b (fun x y h1 h2 => ?_) h1 h2
    change (-y.num) * (x.den : Int) ≤ x.num * (y.den : Int) at h1
    change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h2
    change (x.num.natAbs : Int) * (y.den : Int) ≤ y.num * (x.den : Int)
    by_cases hx : 0 ≤ x.num
    · have : (x.num.natAbs : Int) = x.num := by omega
      rw [this]; exact h2
    · have : (x.num.natAbs : Int) = -x.num := by omega
      rw [this]; grind

theorem abs_neg (a : RatQ) : abs (-a) = abs a :=
  Quotient.inductionOn a fun x => Quotient.sound (by
    change ((-x.num).natAbs : Int) * (x.den : Int) = (x.num.natAbs : Int) * (x.den : Int)
    rw [Int.natAbs_neg])

theorem abs_sub_comm (a b : RatQ) : abs (a - b) = abs (b - a) := by
  rw [← abs_neg (a - b)]
  congr 1
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem abs_add (a b : RatQ) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le]
  constructor
  · rw [neg_add]
    have h1 : -abs a ≤ a := by
      have := neg_le_neg (neg_le_abs_self a); rwa [neg_neg] at this
    have h2 : -abs b ≤ b := by
      have := neg_le_neg (neg_le_abs_self b); rwa [neg_neg] at this
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_mul (a b : RatQ) : abs (a * b) = abs a * abs b :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change ((x.num * y.num).natAbs : Int) * ((x.den * y.den : Nat) : Int) =
           ((x.num.natAbs : Int) * (y.num.natAbs : Int)) * ((x.den * y.den : Nat) : Int)
    rw [Int.natAbs_mul, Int.natCast_mul])

theorem abs_of_nonneg {a : RatQ} (h : 0 ≤ a) : abs a = a :=
  Quotient.inductionOn a (fun x h => Quotient.sound (by
    change 0 * (x.den : Int) ≤ x.num * (1 : Nat) at h
    change (x.num.natAbs : Int) * (x.den : Int) = x.num * (x.den : Int)
    have : (x.num.natAbs : Int) = x.num := by omega
    rw [this])) h

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : RatQ) < ofNat n := by
  refine ⟨by change 0 * (1 : Nat) ≤ (n : Int) * (1 : Nat); omega, fun h => ?_⟩
  have := Quotient.exact h
  change 0 * (1 : Nat) = (n : Int) * (1 : Nat) at this
  omega

theorem archimedean (a : RatQ) : ∃ n : Nat, a < ofNat n :=
  Quotient.inductionOn a fun x => by
    refine ⟨x.num.natAbs + 1, ?_⟩
    rw [lt_iff_not_le]
    intro hle
    change ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) ≤ x.num * (1 : Nat) at hle
    have hd : (1 : Int) ≤ (x.den : Int) := by have := x.den_pos; omega
    have h1 : ((x.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_left hd (by omega)
    omega

theorem half_pos {ε : RatQ} (h : 0 < ε) : 0 < ε * inv (ofNat 2) :=
  mul_pos h (inv_pos (ofNat_pos (by omega)))

theorem half_add_half (ε : RatQ) : ε * inv (ofNat 2) + ε * inv (ofNat 2) = ε := by
  have h2 : (ofNat 2 : RatQ) ≠ 0 := fun h => (ofNat_pos (n := 2) (by omega)).2 h.symm
  have h11 : (1 : RatQ) + 1 = ofNat 2 := Quotient.sound (by
    change (1 * (1 : Nat) + 1 * (1 : Nat)) * (1 : Nat) = (2 : Int) * ((1 * 1 : Nat) : Int); omega)
  calc ε * inv (ofNat 2) + ε * inv (ofNat 2)
      = (1 + 1) * (ε * inv (ofNat 2)) := by rw [add_mul, one_mul]
    _ = ofNat 2 * (ε * inv (ofNat 2)) := by rw [h11]
    _ = ε * (ofNat 2 * inv (ofNat 2)) := by rw [← mul_assoc, mul_comm (ofNat 2) ε, mul_assoc]
    _ = ε * 1 := by rw [mul_inv_cancel h2]
    _ = ε := mul_one ε

theorem sub_add_sub (a b c : RatQ) : (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
      neg_add_cancel, zero_add]

theorem abs_sub_triangle (a b c : RatQ) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  rw [← sub_add_sub a b c]; exact abs_add _ _

theorem mul_lt_mul_of_pos_right {a b c : RatQ} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  refine ⟨mul_le_mul_of_nonneg_right h.1 hc.1, fun heq => h.2 ?_⟩
  have hc0 : c ≠ 0 := fun h0 => hc.2 h0.symm
  calc a = a * (c * inv c) := by rw [mul_inv_cancel hc0, mul_one]
    _ = (a * c) * inv c := (mul_assoc _ _ _).symm
    _ = (b * c) * inv c := by rw [heq]
    _ = b * (c * inv c) := mul_assoc _ _ _
    _ = b := by rw [mul_inv_cancel hc0, mul_one]

theorem mul_lt_mul_of_pos_left {a b c : RatQ} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_lt_mul_of_pos_right h hc

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n :=
  Quotient.sound (by
    change ((m + n : Nat) : Int) * ((1 * 1 : Nat) : Int) =
           ((m : Int) * (1 : Int) + (n : Int) * (1 : Int)) * (1 : Int)
    omega)

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n :=
  Quotient.sound (by
    change ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int) =
           ((m : Int) * (n : Int)) * (1 : Int)
    simp only [Int.natCast_mul]; grind)

theorem ofNat_le {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change (m : Int) * (1 : Int) ≤ (n : Int) * (1 : Int); omega

theorem inv_le_inv {a b : RatQ} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hia : 0 < inv a := inv_pos ha
  have hib : 0 < inv b := inv_pos hb
  have h1 : inv b * a ≤ inv b * b := mul_le_mul_of_nonneg_left hab hib.1
  rw [inv_mul_cancel (fun h => hb.2 h.symm)] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hia.1
  rw [mul_assoc, mul_inv_cancel (fun h => ha.2 h.symm), mul_one, one_mul] at h2
  exact h2

theorem inv_ofNat_lt {ε : RatQ} (hε : 0 < ε) : ∃ N : Nat, inv (ofNat (N + 1)) < ε := by
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, ?_⟩
  have hN1 : inv ε < ofNat (N + 1) := by
    have hlt : ofNat N < ofNat (N + 1) := by
      refine ⟨ofNat_le (by omega), fun h => ?_⟩
      have := Quotient.exact h
      change (N : Int) * (1 : Int) = ((N + 1 : Nat) : Int) * (1 : Int) at this
      omega
    exact lt_trans hN hlt
  have hpos : 0 < ofNat (N + 1) := ofNat_pos (by omega)
  have h1 := mul_lt_mul_of_pos_left hN1 hε
  rw [mul_inv_cancel (fun h => hε.2 h.symm)] at h1
  have h2 := mul_lt_mul_of_pos_right h1 (inv_pos hpos)
  rw [one_mul, mul_assoc, mul_inv_cancel (fun h => hpos.2 h.symm), mul_one] at h2
  exact h2

theorem quarter_add_quarter (ε : RatQ) :
    ε * inv (ofNat 4) + ε * inv (ofNat 4) = ε * inv (ofNat 2) := by
  have h4ne : (ofNat 4 : RatQ) ≠ 0 := fun h => (ofNat_pos (n := 4) (by omega)).2 h.symm
  have h2ne : (ofNat 2 : RatQ) ≠ 0 := fun h => (ofNat_pos (n := 2) (by omega)).2 h.symm
  have h11 : (1 : RatQ) + 1 = ofNat 2 := Quotient.sound (by
    change ((1 : Int) * (1 : Int) + (1 : Int) * (1 : Int)) * (1 : Int) = (2 : Int) * ((1 * 1 : Nat) : Int); omega)
  have h22 : ofNat 2 * ofNat 2 = ofNat 4 := (ofNat_mul 2 2).symm
  have h24 : inv (ofNat 4) + inv (ofNat 4) = inv (ofNat 2) := by
    have hmul : (inv (ofNat 4) + inv (ofNat 4)) * ofNat 4 = inv (ofNat 2) * ofNat 4 := by
      rw [add_mul, inv_mul_cancel h4ne, h11, ← h22, ← mul_assoc, inv_mul_cancel h2ne, one_mul]
    calc inv (ofNat 4) + inv (ofNat 4)
        = ((inv (ofNat 4) + inv (ofNat 4)) * ofNat 4) * inv (ofNat 4) := by
          rw [mul_assoc, mul_inv_cancel h4ne, mul_one]
      _ = (inv (ofNat 2) * ofNat 4) * inv (ofNat 4) := by rw [hmul]
      _ = inv (ofNat 2) := by rw [mul_assoc, mul_inv_cancel h4ne, mul_one]
  rw [← mul_add, h24]

instance : Trans (α := RatQ) LE.le LE.le LE.le := ⟨le_trans⟩
instance : Trans (α := RatQ) LT.lt LT.lt LT.lt := ⟨lt_trans⟩
instance : Trans (α := RatQ) LE.le LT.lt LT.lt := ⟨lt_of_le_of_lt⟩
instance : Trans (α := RatQ) LT.lt LE.le LT.lt := ⟨lt_of_lt_of_le⟩

end RatQ

/-! ## Section 2: Cauchy Reals `RealR` -/

structure CauchySeq where
  seq : Nat → RatQ
  is_cauchy : ∀ ε : RatQ, 0 < ε → ∃ N : Nat, ∀ m n : Nat,
    N ≤ m → N ≤ n → RatQ.abs (seq m - seq n) < ε

namespace CauchySeq

def equiv (a b : CauchySeq) : Prop :=
  ∀ ε : RatQ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → RatQ.abs (a.seq n - b.seq n) < ε

theorem equiv_refl (a : CauchySeq) : equiv a a := fun ε hε =>
  ⟨0, fun n _ => by
    rw [RatQ.sub_self]
    have hz : RatQ.abs (0 : RatQ) = 0 := RatQ.abs_of_nonneg (RatQ.le_refl 0)
    rwa [hz]⟩

theorem equiv_symm {a b : CauchySeq} (h : equiv a b) : equiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [RatQ.abs_sub_comm]; exact hN n hn⟩

theorem equiv_trans {a b c : CauchySeq} (h1 : equiv a b) (h2 : equiv b c) : equiv a c :=
  fun ε hε => by
    obtain ⟨N1, hN1⟩ := h1 _ (RatQ.half_pos hε)
    obtain ⟨N2, hN2⟩ := h2 _ (RatQ.half_pos hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hlt := RatQ.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                                (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [RatQ.half_add_half] at hlt
    exact RatQ.lt_of_le_of_lt (RatQ.abs_sub_triangle _ _ _) hlt

instance setoid : Setoid CauchySeq where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

theorem bounded (a : CauchySeq) : ∃ B : RatQ, 0 < B ∧ ∀ n : Nat, RatQ.abs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.is_cauchy 1 RatQ.zero_lt_one
  have hfin : ∀ k : Nat, ∃ M : RatQ, 0 < M ∧ ∀ i < k, RatQ.abs (a.seq i) ≤ M := by
    intro k
    induction k with
    | zero => exact ⟨1, RatQ.zero_lt_one, fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨M, hM, hle⟩ := ih
      refine ⟨M + RatQ.abs (a.seq k), RatQ.lt_of_lt_of_le hM
        (by have := RatQ.add_le_add_left (RatQ.abs_nonneg (a.seq k)) M; rwa [RatQ.add_zero] at this),
        fun i hi => ?_⟩
      by_cases hik : i < k
      · exact RatQ.le_trans (hle i hik)
          (by have := RatQ.add_le_add_left (RatQ.abs_nonneg (a.seq k)) M; rwa [RatQ.add_zero] at this)
      · have heq : i = k := by omega
        subst heq
        have := RatQ.add_le_add_right hM.1 (RatQ.abs (a.seq i))
        rwa [RatQ.zero_add] at this
  obtain ⟨M, hM, hMle⟩ := hfin N
  refine ⟨M + RatQ.abs (a.seq N) + 1, ?_, fun n => ?_⟩
  · have h1 : (0 : RatQ) < M + RatQ.abs (a.seq N) :=
      RatQ.lt_of_lt_of_le hM (by
        have := RatQ.add_le_add_left (RatQ.abs_nonneg (a.seq N)) M; rwa [RatQ.add_zero] at this)
    exact RatQ.lt_trans h1 (by
      have := RatQ.add_lt_add_left RatQ.zero_lt_one (M + RatQ.abs (a.seq N))
      rwa [RatQ.add_zero] at this)
  · by_cases hn : n < N
    · have h1 : RatQ.abs (a.seq n) ≤ M := hMle n hn
      have h2 : M ≤ M + RatQ.abs (a.seq N) := by
        have := RatQ.add_le_add_left (RatQ.abs_nonneg (a.seq N)) M; rwa [RatQ.add_zero] at this
      have h3 : M + RatQ.abs (a.seq N) ≤ M + RatQ.abs (a.seq N) + 1 := by
        have := RatQ.add_le_add_left RatQ.zero_lt_one.1 (M + RatQ.abs (a.seq N))
        rwa [RatQ.add_zero] at this
      exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)
    · have hge : N ≤ n := by omega
      have hdiff : RatQ.abs (a.seq n - a.seq N) < 1 := hN n N hge (Nat.le_refl N)
      have htri : RatQ.abs (a.seq n) ≤ RatQ.abs (a.seq N) + 1 := by
        have h0 : a.seq n = (a.seq n - a.seq N) + a.seq N := by
          rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
        have h1 : RatQ.abs (a.seq n) ≤ RatQ.abs (a.seq n - a.seq N) + RatQ.abs (a.seq N) := by
          conv => lhs; rw [h0]
          exact RatQ.abs_add _ _
        rw [RatQ.add_comm (RatQ.abs (a.seq N)) 1]
        exact RatQ.le_trans h1 (RatQ.add_le_add_right hdiff.1 _)
      have hM0 : RatQ.abs (a.seq N) + 1 ≤ M + RatQ.abs (a.seq N) + 1 := by
        rw [RatQ.add_assoc M]
        have := RatQ.add_le_add_right hM.1 (RatQ.abs (a.seq N) + 1)
        rwa [RatQ.zero_add] at this
      exact RatQ.le_trans htri hM0

def const (q : RatQ) : CauchySeq where
  seq := fun _ => q
  is_cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by
    rw [RatQ.sub_self, RatQ.abs_of_nonneg (RatQ.le_refl 0)]; exact hε⟩

def add (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n + b.seq n
  is_cauchy := fun ε hε => by
    obtain ⟨Na, hNa⟩ := a.is_cauchy _ (RatQ.half_pos hε)
    obtain ⟨Nb, hNb⟩ := b.is_cauchy _ (RatQ.half_pos hε)
    refine ⟨max Na Nb, fun m n hm hn => ?_⟩
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
               (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add,
          RatQ.add_assoc, RatQ.add_assoc, RatQ.add_comm (b.seq m), RatQ.add_assoc,
          RatQ.add_comm (-b.seq n)]
    rw [heq]
    have hlt := RatQ.add_lt_add
      (hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [RatQ.half_add_half] at hlt
    exact RatQ.lt_of_le_of_lt (RatQ.abs_add _ _) hlt

def neg (a : CauchySeq) : CauchySeq where
  seq := fun n => -a.seq n
  is_cauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.is_cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
    rw [heq, RatQ.abs_neg]
    exact hN m n hm hn

def mul (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n * b.seq n
  is_cauchy := fun ε hε => by
    obtain ⟨Ba, hBa, hBale⟩ := a.bounded
    obtain ⟨Bb, hBb, hBble⟩ := b.bounded
    have hε1 : 0 < ε * RatQ.inv (RatQ.ofNat 2) * RatQ.inv Bb :=
      RatQ.mul_pos (RatQ.half_pos hε) (RatQ.inv_pos hBb)
    have hε2 : 0 < ε * RatQ.inv (RatQ.ofNat 2) * RatQ.inv Ba :=
      RatQ.mul_pos (RatQ.half_pos hε) (RatQ.inv_pos hBa)
    obtain ⟨Na, hNa⟩ := a.is_cauchy _ hε1
    obtain ⟨Nb, hNb⟩ := b.is_cauchy _ hε2
    refine ⟨max Na Nb, fun m n hm hn => ?_⟩
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
               (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.add_mul, RatQ.mul_add, RatQ.neg_mul, RatQ.mul_neg,
          RatQ.add_assoc, ← RatQ.add_assoc (-(a.seq n * b.seq m)),
          RatQ.neg_add_cancel, RatQ.zero_add]
    rw [heq]
    have ht1 : RatQ.abs ((a.seq m - a.seq n) * b.seq m) < ε * RatQ.inv (RatQ.ofNat 2) := by
      rw [RatQ.abs_mul]
      have h1 := hNa m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h2 := RatQ.mul_le_mul_of_nonneg_left (hBble m) (RatQ.abs_nonneg (a.seq m - a.seq n))
      have h3 := RatQ.mul_lt_mul_of_pos_right h1 hBb
      rw [RatQ.mul_assoc, RatQ.inv_mul_cancel (fun h => hBb.2 h.symm), RatQ.mul_one] at h3
      exact RatQ.lt_of_le_of_lt h2 h3
    have ht2 : RatQ.abs (a.seq n * (b.seq m - b.seq n)) < ε * RatQ.inv (RatQ.ofNat 2) := by
      rw [RatQ.abs_mul]
      have h1 := hNb m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have h2 := RatQ.mul_le_mul_of_nonneg_right (hBale n) (RatQ.abs_nonneg (b.seq m - b.seq n))
      have h3 := RatQ.mul_lt_mul_of_pos_right h1 hBa
      rw [RatQ.mul_assoc, RatQ.inv_mul_cancel (fun h => hBa.2 h.symm), RatQ.mul_one,
          RatQ.mul_comm _ Ba] at h3
      exact RatQ.lt_of_le_of_lt h2 h3
    have hsum := RatQ.add_lt_add ht1 ht2
    rw [RatQ.half_add_half] at hsum
    exact RatQ.lt_of_le_of_lt (RatQ.abs_add _ _) hsum

def absSeq (a : CauchySeq) : CauchySeq where
  seq := fun n => RatQ.abs (a.seq n)
  is_cauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.is_cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hrev : RatQ.abs (RatQ.abs (a.seq m) - RatQ.abs (a.seq n)) ≤ RatQ.abs (a.seq m - a.seq n) := by
      rw [RatQ.abs_le]
      constructor
      · have h1 : RatQ.abs (a.seq n) ≤ RatQ.abs (a.seq m) + RatQ.abs (a.seq m - a.seq n) := by
          have : a.seq n = a.seq m + (a.seq n - a.seq m) := by
            rw [RatQ.sub_eq_add_neg, RatQ.add_comm (a.seq n), ← RatQ.add_assoc,
                RatQ.add_neg_cancel, RatQ.zero_add]
          conv => lhs; rw [this]
          rw [RatQ.abs_sub_comm (a.seq m) (a.seq n)]
          exact RatQ.abs_add _ _
        have h2 := RatQ.add_le_add_right h1 (-RatQ.abs (a.seq n) + -RatQ.abs (a.seq m - a.seq n))
        have hlhs : RatQ.abs (a.seq n) + (-RatQ.abs (a.seq n) + -RatQ.abs (a.seq m - a.seq n)) =
                    -RatQ.abs (a.seq m - a.seq n) := by
          rw [← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
        have hrhs : RatQ.abs (a.seq m) + RatQ.abs (a.seq m - a.seq n) +
                    (-RatQ.abs (a.seq n) + -RatQ.abs (a.seq m - a.seq n)) =
                    RatQ.abs (a.seq m) - RatQ.abs (a.seq n) := by
          rw [RatQ.add_assoc, RatQ.add_comm (-RatQ.abs (a.seq n)),
              ← RatQ.add_assoc (RatQ.abs (a.seq m - a.seq n)), RatQ.add_neg_cancel,
              RatQ.zero_add, ← RatQ.sub_eq_add_neg]
        rw [hlhs, hrhs] at h2
        exact h2
      · have h1 : RatQ.abs (a.seq m) ≤ RatQ.abs (a.seq n) + RatQ.abs (a.seq m - a.seq n) := by
          have : a.seq m = a.seq n + (a.seq m - a.seq n) := by
            rw [RatQ.sub_eq_add_neg, RatQ.add_comm (a.seq m), ← RatQ.add_assoc,
                RatQ.add_neg_cancel, RatQ.zero_add]
          conv => lhs; rw [this]
          exact RatQ.abs_add _ _
        have h2 := RatQ.add_le_add_right h1 (-RatQ.abs (a.seq n))
        rw [← RatQ.sub_eq_add_neg, RatQ.add_comm (RatQ.abs (a.seq n)), RatQ.add_assoc,
            RatQ.add_neg_cancel, RatQ.add_zero] at h2
        exact h2
    exact RatQ.lt_of_le_of_lt hrev (hN m n hm hn)

end CauchySeq

abbrev RealR : Type := Quotient CauchySeq.setoid

namespace RealR

def ofRat (q : RatQ) : RealR := Quotient.mk CauchySeq.setoid (CauchySeq.const q)
def ofNat (n : Nat) : RealR := ofRat (RatQ.ofNat n)
def ofInt (n : Int) : RealR := ofRat (RatQ.ofInt n)

instance : Zero RealR := ⟨ofRat 0⟩
instance : One RealR := ⟨ofRat 1⟩
instance (n : Nat) : OfNat RealR n := ⟨ofNat n⟩

private theorem add_congr {a1 a2 b1 b2 : CauchySeq}
    (ha : a1 ≈ a2) (hb : b1 ≈ b2) : CauchySeq.add a1 b1 ≈ CauchySeq.add a2 b2 :=
  fun ε hε => by
    obtain ⟨Na, hNa⟩ := ha _ (RatQ.half_pos hε)
    obtain ⟨Nb, hNb⟩ := hb _ (RatQ.half_pos hε)
    refine ⟨max Na Nb, fun n hn => ?_⟩
    have heq : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
               (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add,
          RatQ.add_assoc, RatQ.add_assoc, RatQ.add_comm (b1.seq n), RatQ.add_assoc,
          RatQ.add_comm (-b2.seq n)]
    change RatQ.abs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) < ε
    rw [heq]
    have hlt := RatQ.add_lt_add
      (hNa n (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hNb n (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [RatQ.half_add_half] at hlt
    exact RatQ.lt_of_le_of_lt (RatQ.abs_add _ _) hlt

private theorem neg_congr {a1 a2 : CauchySeq} (ha : a1 ≈ a2) :
    CauchySeq.neg a1 ≈ CauchySeq.neg a2 :=
  fun ε hε => by
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨N, fun n hn => ?_⟩
    change RatQ.abs (-a1.seq n - -a2.seq n) < ε
    have heq : -a1.seq n - -a2.seq n = -(a1.seq n - a2.seq n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
    rw [heq, RatQ.abs_neg]
    exact hN n hn

private theorem mul_congr {a1 a2 b1 b2 : CauchySeq}
    (ha : a1 ≈ a2) (hb : b1 ≈ b2) : CauchySeq.mul a1 b1 ≈ CauchySeq.mul a2 b2 :=
  fun ε hε => by
    obtain ⟨Ba, hBa, hBale⟩ := a2.bounded
    obtain ⟨Bb, hBb, hBble⟩ := b1.bounded
    obtain ⟨Na, hNa⟩ := ha _ (RatQ.mul_pos (RatQ.half_pos hε) (RatQ.inv_pos hBb))
    obtain ⟨Nb, hNb⟩ := hb _ (RatQ.mul_pos (RatQ.half_pos hε) (RatQ.inv_pos hBa))
    refine ⟨max Na Nb, fun n hn => ?_⟩
    simp only [CauchySeq.mul]
    have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
               (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.add_mul, RatQ.mul_add, RatQ.neg_mul, RatQ.mul_neg,
          RatQ.add_assoc, ← RatQ.add_assoc (-(a2.seq n * b1.seq n)),
          RatQ.neg_add_cancel, RatQ.zero_add]
    rw [heq]
    have ht1 : RatQ.abs ((a1.seq n - a2.seq n) * b1.seq n) < ε * RatQ.inv (RatQ.ofNat 2) := by
      rw [RatQ.abs_mul]
      have h1 := hNa n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have h2 := RatQ.mul_le_mul_of_nonneg_left (hBble n) (RatQ.abs_nonneg (a1.seq n - a2.seq n))
      have h3 := RatQ.mul_lt_mul_of_pos_right h1 hBb
      rw [RatQ.mul_assoc, RatQ.inv_mul_cancel (fun h => hBb.2 h.symm), RatQ.mul_one] at h3
      exact RatQ.lt_of_le_of_lt h2 h3
    have ht2 : RatQ.abs (a2.seq n * (b1.seq n - b2.seq n)) < ε * RatQ.inv (RatQ.ofNat 2) := by
      rw [RatQ.abs_mul]
      have h1 := hNb n (Nat.le_trans (Nat.le_max_right _ _) hn)
      have h2 := RatQ.mul_le_mul_of_nonneg_right (hBale n) (RatQ.abs_nonneg (b1.seq n - b2.seq n))
      have h3 := RatQ.mul_lt_mul_of_pos_right h1 hBa
      rw [RatQ.mul_assoc, RatQ.inv_mul_cancel (fun h => hBa.2 h.symm), RatQ.mul_one,
          RatQ.mul_comm _ Ba] at h3
      exact RatQ.lt_of_le_of_lt h2 h3
    have hsum := RatQ.add_lt_add ht1 ht2
    rw [RatQ.half_add_half] at hsum
    exact RatQ.lt_of_le_of_lt (RatQ.abs_add _ _) hsum

private theorem abs_congr {a1 a2 : CauchySeq} (ha : a1 ≈ a2) :
    CauchySeq.absSeq a1 ≈ CauchySeq.absSeq a2 :=
  fun ε hε => by
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨N, fun n hn => ?_⟩
    change RatQ.abs (RatQ.abs (a1.seq n) - RatQ.abs (a2.seq n)) < ε
    have hrev : RatQ.abs (RatQ.abs (a1.seq n) - RatQ.abs (a2.seq n)) ≤ RatQ.abs (a1.seq n - a2.seq n) := by
      rw [RatQ.abs_le]
      constructor
      · have h1 : RatQ.abs (a2.seq n) ≤ RatQ.abs (a1.seq n) + RatQ.abs (a1.seq n - a2.seq n) := by
          have : a2.seq n = a1.seq n + (a2.seq n - a1.seq n) := by
            rw [RatQ.sub_eq_add_neg, RatQ.add_comm (a2.seq n), ← RatQ.add_assoc,
                RatQ.add_neg_cancel, RatQ.zero_add]
          conv => lhs; rw [this]
          rw [RatQ.abs_sub_comm (a1.seq n) (a2.seq n)]
          exact RatQ.abs_add _ _
        have h2 := RatQ.add_le_add_right h1 (-RatQ.abs (a2.seq n) + -RatQ.abs (a1.seq n - a2.seq n))
        have hlhs : RatQ.abs (a2.seq n) + (-RatQ.abs (a2.seq n) + -RatQ.abs (a1.seq n - a2.seq n)) =
                    -RatQ.abs (a1.seq n - a2.seq n) := by
          rw [← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
        have hrhs : RatQ.abs (a1.seq n) + RatQ.abs (a1.seq n - a2.seq n) +
                    (-RatQ.abs (a2.seq n) + -RatQ.abs (a1.seq n - a2.seq n)) =
                    RatQ.abs (a1.seq n) - RatQ.abs (a2.seq n) := by
          rw [RatQ.add_assoc, RatQ.add_comm (-RatQ.abs (a2.seq n)),
              ← RatQ.add_assoc (RatQ.abs (a1.seq n - a2.seq n)), RatQ.add_neg_cancel,
              RatQ.zero_add, ← RatQ.sub_eq_add_neg]
        rw [hlhs, hrhs] at h2
        exact h2
      · have h1 : RatQ.abs (a1.seq n) ≤ RatQ.abs (a2.seq n) + RatQ.abs (a1.seq n - a2.seq n) := by
          have : a1.seq n = a2.seq n + (a1.seq n - a2.seq n) := by
            rw [RatQ.sub_eq_add_neg, RatQ.add_comm (a1.seq n), ← RatQ.add_assoc,
                RatQ.add_neg_cancel, RatQ.zero_add]
          conv => lhs; rw [this]
          exact RatQ.abs_add _ _
        have h2 := RatQ.add_le_add_right h1 (-RatQ.abs (a2.seq n))
        rw [← RatQ.sub_eq_add_neg, RatQ.add_comm (RatQ.abs (a2.seq n)), RatQ.add_assoc,
            RatQ.add_neg_cancel, RatQ.add_zero] at h2
        exact h2
    exact RatQ.lt_of_le_of_lt hrev (hN n hn)

def add : RealR → RealR → RealR :=
  Quotient.lift₂ (fun a b => Quotient.mk CauchySeq.setoid (CauchySeq.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (add_congr ha hb))

def neg : RealR → RealR :=
  Quotient.lift (fun a => Quotient.mk CauchySeq.setoid (CauchySeq.neg a))
    (fun _ _ ha => Quotient.sound (neg_congr ha))

def mul : RealR → RealR → RealR :=
  Quotient.lift₂ (fun a b => Quotient.mk CauchySeq.setoid (CauchySeq.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (mul_congr ha hb))

def abs : RealR → RealR :=
  Quotient.lift (fun a => Quotient.mk CauchySeq.setoid (CauchySeq.absSeq a))
    (fun _ _ ha => Quotient.sound (abs_congr ha))

instance : Add RealR := ⟨add⟩
instance : Neg RealR := ⟨neg⟩
instance : Sub RealR := ⟨fun a b => add a (neg b)⟩
instance : Mul RealR := ⟨mul⟩

def leSeq (a b : CauchySeq) : Prop :=
  ∀ ε : RatQ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

private theorem leSeq_congr {a1 a2 b1 b2 : CauchySeq}
    (ha : a1 ≈ a2) (hb : b1 ≈ b2) : leSeq a1 b1 ↔ leSeq a2 b2 := by
  have hdir : ∀ {x1 x2 y1 y2 : CauchySeq}, x1 ≈ x2 → y1 ≈ y2 → leSeq x1 y1 → leSeq x2 y2 := by
    intro x1 x2 y1 y2 hx hy hle ε hε
    have hε3 : 0 < ε * RatQ.inv (RatQ.ofNat 4) :=
      RatQ.mul_pos hε (RatQ.inv_pos (RatQ.ofNat_pos (by omega)))
    obtain ⟨N1, hN1⟩ := hx _ hε3
    obtain ⟨N2, hN2⟩ := hy _ hε3
    obtain ⟨N3, hN3⟩ := hle _ (RatQ.half_pos hε)
    refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have hx' : x2.seq n - x1.seq n ≤ ε * RatQ.inv (RatQ.ofNat 4) := by
      have := hN1 n hn1
      rw [RatQ.abs_sub_comm] at this
      exact RatQ.le_trans (RatQ.le_abs_self _) this.1
    have hy' : y1.seq n - y2.seq n ≤ ε * RatQ.inv (RatQ.ofNat 4) :=
      RatQ.le_trans (RatQ.le_abs_self _) (hN2 n hn2).1
    have hxy := hN3 n hn3
    have hsum1 : x2.seq n ≤ x1.seq n + ε * RatQ.inv (RatQ.ofNat 4) := by
      have := RatQ.add_le_add_right hx' (x1.seq n)
      rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero, RatQ.add_comm] at this
      exact this
    have hsum2 : y1.seq n ≤ y2.seq n + ε * RatQ.inv (RatQ.ofNat 4) := by
      have := RatQ.add_le_add_right hy' (y2.seq n)
      rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero, RatQ.add_comm] at this
      exact this
    have h4 : ε * RatQ.inv (RatQ.ofNat 4) + ε * RatQ.inv (RatQ.ofNat 4) = ε * RatQ.inv (RatQ.ofNat 2) := by
      have h24 : RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4) = RatQ.inv (RatQ.ofNat 2) := by
        have h4ne : (RatQ.ofNat 4 : RatQ) ≠ 0 := fun h => (RatQ.ofNat_pos (n := 4) (by omega)).2 h.symm
        have h2ne : (RatQ.ofNat 2 : RatQ) ≠ 0 := fun h => (RatQ.ofNat_pos (n := 2) (by omega)).2 h.symm
        have h11 : (1 : RatQ) + 1 = RatQ.ofNat 2 := Quotient.sound (by
          change ((1 : Int) * (1 : Int) + (1 : Int) * (1 : Int)) * (1 : Int) = (2 : Int) * ((1 * 1 : Nat) : Int); omega)
        have h22 : RatQ.ofNat 2 * RatQ.ofNat 2 = RatQ.ofNat 4 := (RatQ.ofNat_mul 2 2).symm
        have hmul : (RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)) * RatQ.ofNat 4 =
                    RatQ.inv (RatQ.ofNat 2) * RatQ.ofNat 4 := by
          rw [RatQ.add_mul, RatQ.inv_mul_cancel h4ne, h11, ← h22, ← RatQ.mul_assoc,
              RatQ.inv_mul_cancel h2ne, RatQ.one_mul]
        calc RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)
            = ((RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)) * RatQ.ofNat 4) * RatQ.inv (RatQ.ofNat 4) := by
              rw [RatQ.mul_assoc, RatQ.mul_inv_cancel h4ne, RatQ.mul_one]
          _ = (RatQ.inv (RatQ.ofNat 2) * RatQ.ofNat 4) * RatQ.inv (RatQ.ofNat 4) := by rw [hmul]
          _ = RatQ.inv (RatQ.ofNat 2) := by rw [RatQ.mul_assoc, RatQ.mul_inv_cancel h4ne, RatQ.mul_one]
      rw [← RatQ.mul_add, h24]
    calc x2.seq n ≤ x1.seq n + ε * RatQ.inv (RatQ.ofNat 4) := hsum1
      _ ≤ (y1.seq n + ε * RatQ.inv (RatQ.ofNat 2)) + ε * RatQ.inv (RatQ.ofNat 4) :=
          RatQ.add_le_add_right hxy _
      _ ≤ ((y2.seq n + ε * RatQ.inv (RatQ.ofNat 4)) + ε * RatQ.inv (RatQ.ofNat 2)) +
          ε * RatQ.inv (RatQ.ofNat 4) :=
          RatQ.add_le_add_right (RatQ.add_le_add_right hsum2 _) _
      _ = y2.seq n + ((ε * RatQ.inv (RatQ.ofNat 4) + ε * RatQ.inv (RatQ.ofNat 4)) +
          ε * RatQ.inv (RatQ.ofNat 2)) := by
          rw [RatQ.add_assoc, RatQ.add_assoc, RatQ.add_comm (ε * RatQ.inv (RatQ.ofNat 2)),
              RatQ.add_assoc, ← RatQ.add_assoc (ε * RatQ.inv (RatQ.ofNat 4))]
      _ = y2.seq n + ε := by rw [h4, RatQ.half_add_half]
  exact ⟨hdir ha hb, hdir (CauchySeq.equiv_symm ha) (CauchySeq.equiv_symm hb)⟩

def le : RealR → RealR → Prop :=
  Quotient.lift₂ leSeq (fun _ _ _ _ ha hb => propext (leSeq_congr ha hb))

def lt (a b : RealR) : Prop := le a b ∧ a ≠ b

instance : LE RealR := ⟨le⟩
instance : LT RealR := ⟨lt⟩

/-! ### Ring, Order, Abs, Completeness, and IVT for `RealR` -/

private theorem eq_of_pointwise {a b : CauchySeq} (h : ∀ n, a.seq n = b.seq n) :
    (Quotient.mk CauchySeq.setoid a : RealR) = Quotient.mk CauchySeq.setoid b :=
  Quotient.sound fun ε hε => ⟨0, fun n _ => by
    rw [h n, RatQ.sub_self, RatQ.abs_of_nonneg (RatQ.le_refl 0)]; exact hε⟩

theorem add_comm (a b : RealR) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => eq_of_pointwise fun n => RatQ.add_comm (x.seq n) (y.seq n)

theorem add_assoc (a b c : RealR) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z =>
    eq_of_pointwise fun n => RatQ.add_assoc (x.seq n) (y.seq n) (z.seq n)

theorem zero_add (a : RealR) : 0 + a = a :=
  Quotient.inductionOn a fun x => eq_of_pointwise fun n => RatQ.zero_add (x.seq n)

theorem add_zero (a : RealR) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : RealR) : a + -a = 0 :=
  Quotient.inductionOn a fun x => eq_of_pointwise fun n => RatQ.add_neg_cancel (x.seq n)

theorem neg_add_cancel (a : RealR) : -a + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : RealR) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => eq_of_pointwise fun n => RatQ.mul_comm (x.seq n) (y.seq n)

theorem mul_assoc (a b c : RealR) : a * b * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z =>
    eq_of_pointwise fun n => RatQ.mul_assoc (x.seq n) (y.seq n) (z.seq n)

theorem one_mul (a : RealR) : 1 * a = a :=
  Quotient.inductionOn a fun x => eq_of_pointwise fun n => RatQ.one_mul (x.seq n)

theorem mul_one (a : RealR) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : RealR) : 0 * a = 0 :=
  Quotient.inductionOn a fun x => eq_of_pointwise fun n => RatQ.zero_mul (x.seq n)

theorem mul_zero (a : RealR) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem mul_add (a b c : RealR) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z =>
    eq_of_pointwise fun n => RatQ.mul_add (x.seq n) (y.seq n) (z.seq n)

theorem add_mul (a b c : RealR) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem sub_eq_add_neg (a b : RealR) : a - b = a + -b := rfl
theorem sub_self (a : RealR) : a - a = 0 := add_neg_cancel a

theorem neg_mul (a b : RealR) : (-a) * b = -(a * b) :=
  Quotient.inductionOn₂ a b fun x y => eq_of_pointwise fun n => RatQ.neg_mul (x.seq n) (y.seq n)

theorem mul_neg (a b : RealR) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : RealR) : -(-a) = a :=
  Quotient.inductionOn a fun x => eq_of_pointwise fun n => RatQ.neg_neg (x.seq n)

theorem neg_add (a b : RealR) : -(a + b) = -a + -b :=
  Quotient.inductionOn₂ a b fun x y => eq_of_pointwise fun n => RatQ.neg_add (x.seq n) (y.seq n)

theorem sub_add_sub (a b c : RealR) : (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
      neg_add_cancel, zero_add]

theorem ofRat_add (p q : RatQ) : ofRat (p + q) = ofRat p + ofRat q :=
  eq_of_pointwise fun _ => rfl

theorem ofRat_mul (p q : RatQ) : ofRat (p * q) = ofRat p * ofRat q :=
  eq_of_pointwise fun _ => rfl

theorem ofRat_neg (p : RatQ) : ofRat (-p) = -ofRat p :=
  eq_of_pointwise fun _ => rfl

theorem ofRat_sub (p q : RatQ) : ofRat (p - q) = ofRat p - ofRat q :=
  eq_of_pointwise fun _ => rfl

theorem ofRat_abs (p : RatQ) : ofRat (RatQ.abs p) = abs (ofRat p) :=
  eq_of_pointwise fun _ => rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat; rw [RatQ.ofNat_add, ofRat_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  unfold ofNat; rw [RatQ.ofNat_mul, ofRat_mul]

theorem le_refl (a : RealR) : a ≤ a :=
  Quotient.inductionOn a fun x ε hε => ⟨0, fun n _ => by
    have := RatQ.add_le_add_left hε.1 (x.seq n)
    rwa [RatQ.add_zero] at this⟩

theorem le_antisymm {a b : RealR} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound fun ε hε => by
    obtain ⟨N1, hN1⟩ := h1 _ (RatQ.half_pos hε)
    obtain ⟨N2, hN2⟩ := h2 _ (RatQ.half_pos hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hn2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hlt_half : ε * RatQ.inv (RatQ.ofNat 2) < ε := by
      have h0 := RatQ.half_pos hε
      have := RatQ.add_lt_add_left h0 (ε * RatQ.inv (RatQ.ofNat 2))
      rwa [RatQ.add_zero, RatQ.half_add_half] at this
    have hle : RatQ.abs (x.seq n - y.seq n) ≤ ε * RatQ.inv (RatQ.ofNat 2) := by
      rw [RatQ.abs_le]
      constructor
      · have h := RatQ.add_le_add_right hn2 (-y.seq n + -(ε * RatQ.inv (RatQ.ofNat 2)))
        have hl : y.seq n + (-y.seq n + -(ε * RatQ.inv (RatQ.ofNat 2))) =
                  -(ε * RatQ.inv (RatQ.ofNat 2)) := by
          rw [← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
        have hr : x.seq n + ε * RatQ.inv (RatQ.ofNat 2) +
                  (-y.seq n + -(ε * RatQ.inv (RatQ.ofNat 2))) = x.seq n - y.seq n := by
          rw [RatQ.add_assoc, RatQ.add_comm (-y.seq n), ← RatQ.add_assoc (ε * RatQ.inv (RatQ.ofNat 2)),
              RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
        rw [hl, hr] at h; exact h
      · have h := RatQ.add_le_add_right hn1 (-y.seq n)
        rw [← RatQ.sub_eq_add_neg, RatQ.add_comm (y.seq n), RatQ.add_assoc,
            RatQ.add_neg_cancel, RatQ.add_zero] at h
        exact h
    exact RatQ.lt_of_le_of_lt hle hlt_half) h1 h2

theorem le_trans {a b c : RealR} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Quotient.inductionOn₃ a b c (fun x y z h1 h2 ε hε => by
    obtain ⟨N1, hN1⟩ := h1 _ (RatQ.half_pos hε)
    obtain ⟨N2, hN2⟩ := h2 _ (RatQ.half_pos hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hn2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    calc x.seq n ≤ y.seq n + ε * RatQ.inv (RatQ.ofNat 2) := hn1
      _ ≤ (z.seq n + ε * RatQ.inv (RatQ.ofNat 2)) + ε * RatQ.inv (RatQ.ofNat 2) :=
          RatQ.add_le_add_right hn2 _
      _ = z.seq n + ε := by rw [RatQ.add_assoc, RatQ.half_add_half]) h1 h2

private theorem strict_sep_of_not_le {x y : CauchySeq} (h : ¬ leSeq x y) :
    ∃ δ : RatQ, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → y.seq n + δ ≤ x.seq n := by
  have h1 : ∃ ε : RatQ, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (x.seq n ≤ y.seq n + ε) := by
    exact Classical.byContradiction fun hne => h fun ε hε =>
      Classical.byContradiction fun hN => hne ⟨ε, hε, fun N =>
        Classical.byContradiction fun hn => hN ⟨N, fun n hle =>
          Classical.byContradiction fun hbad => hn ⟨n, hle, hbad⟩⟩⟩
  obtain ⟨ε, hε, hinf⟩ := h1
  have hε4 : 0 < ε * RatQ.inv (RatQ.ofNat 4) :=
    RatQ.mul_pos hε (RatQ.inv_pos (RatQ.ofNat_pos (by omega)))
  obtain ⟨Nx, hNx⟩ := x.is_cauchy _ hε4
  obtain ⟨Ny, hNy⟩ := y.is_cauchy _ hε4
  obtain ⟨m, hm, hbad⟩ := hinf (max Nx Ny)
  have hgt : y.seq m + ε < x.seq m := RatQ.lt_iff_not_le.mpr hbad
  have h4 : ε * RatQ.inv (RatQ.ofNat 4) + ε * RatQ.inv (RatQ.ofNat 4) = ε * RatQ.inv (RatQ.ofNat 2) := by
    have h4ne : (RatQ.ofNat 4 : RatQ) ≠ 0 := fun h => (RatQ.ofNat_pos (n := 4) (by omega)).2 h.symm
    have h2ne : (RatQ.ofNat 2 : RatQ) ≠ 0 := fun h => (RatQ.ofNat_pos (n := 2) (by omega)).2 h.symm
    have h11 : (1 : RatQ) + 1 = RatQ.ofNat 2 := Quotient.sound (by
      change ((1 : Int) * (1 : Int) + (1 : Int) * (1 : Int)) * (1 : Int) = (2 : Int) * ((1 * 1 : Nat) : Int); omega)
    have h22 : RatQ.ofNat 2 * RatQ.ofNat 2 = RatQ.ofNat 4 := (RatQ.ofNat_mul 2 2).symm
    have h24 : RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4) = RatQ.inv (RatQ.ofNat 2) := by
      have hmul : (RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)) * RatQ.ofNat 4 =
                  RatQ.inv (RatQ.ofNat 2) * RatQ.ofNat 4 := by
        rw [RatQ.add_mul, RatQ.inv_mul_cancel h4ne, h11, ← h22, ← RatQ.mul_assoc,
            RatQ.inv_mul_cancel h2ne, RatQ.one_mul]
      calc RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)
          = ((RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)) * RatQ.ofNat 4) * RatQ.inv (RatQ.ofNat 4) := by
            rw [RatQ.mul_assoc, RatQ.mul_inv_cancel h4ne, RatQ.mul_one]
        _ = (RatQ.inv (RatQ.ofNat 2) * RatQ.ofNat 4) * RatQ.inv (RatQ.ofNat 4) := by rw [hmul]
        _ = RatQ.inv (RatQ.ofNat 2) := by rw [RatQ.mul_assoc, RatQ.mul_inv_cancel h4ne, RatQ.mul_one]
    rw [← RatQ.mul_add, h24]
  refine ⟨ε * RatQ.inv (RatQ.ofNat 2), RatQ.half_pos hε, max Nx Ny, fun n hn => ?_⟩
  have hxm : x.seq m - x.seq n ≤ ε * RatQ.inv (RatQ.ofNat 4) :=
    RatQ.le_trans (RatQ.le_abs_self _) (hNx m n (Nat.le_trans (Nat.le_max_left _ _) hm)
      (Nat.le_trans (Nat.le_max_left _ _) hn)).1
  have hyn : y.seq n - y.seq m ≤ ε * RatQ.inv (RatQ.ofNat 4) :=
    RatQ.le_trans (RatQ.le_abs_self _) (hNy n m (Nat.le_trans (Nat.le_max_right _ _) hn)
      (Nat.le_trans (Nat.le_max_right _ _) hm)).1
  have hx' : x.seq m ≤ x.seq n + ε * RatQ.inv (RatQ.ofNat 4) := by
    have := RatQ.add_le_add_right hxm (x.seq n)
    rwa [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero, RatQ.add_comm] at this
  have hy' : y.seq n ≤ y.seq m + ε * RatQ.inv (RatQ.ofNat 4) := by
    have := RatQ.add_le_add_right hyn (y.seq m)
    rwa [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero, RatQ.add_comm] at this
  have hstep2 : y.seq n + ε * RatQ.inv (RatQ.ofNat 2) + ε * RatQ.inv (RatQ.ofNat 4) ≤
                x.seq n + ε * RatQ.inv (RatQ.ofNat 4) := by
    calc y.seq n + ε * RatQ.inv (RatQ.ofNat 2) + ε * RatQ.inv (RatQ.ofNat 4)
        ≤ (y.seq m + ε * RatQ.inv (RatQ.ofNat 4)) + ε * RatQ.inv (RatQ.ofNat 2) + ε * RatQ.inv (RatQ.ofNat 4) :=
          RatQ.add_le_add_right (RatQ.add_le_add_right hy' _) _
      _ = y.seq m + ε := by
          rw [RatQ.add_assoc, RatQ.add_assoc, RatQ.add_comm (ε * RatQ.inv (RatQ.ofNat 2)),
              ← RatQ.add_assoc (ε * RatQ.inv (RatQ.ofNat 4)), h4, RatQ.half_add_half]
      _ ≤ x.seq m := hgt.1
      _ ≤ x.seq n + ε * RatQ.inv (RatQ.ofNat 4) := hx'
  have hfin := RatQ.add_le_add_right hstep2 (-(ε * RatQ.inv (RatQ.ofNat 4)))
  rwa [RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero,
       RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at hfin

theorem le_total (a b : RealR) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun x y => by
    by_cases h : leSeq x y
    · exact Or.inl h
    · right
      obtain ⟨δ, hδ, N, hN⟩ := strict_sep_of_not_le h
      intro ε hε
      refine ⟨N, fun n hn => ?_⟩
      calc y.seq n ≤ y.seq n + δ := by
              have := RatQ.add_le_add_left hδ.1 (y.seq n); rwa [RatQ.add_zero] at this
        _ ≤ x.seq n := hN n hn
        _ ≤ x.seq n + ε := by
              have := RatQ.add_le_add_left hε.1 (x.seq n); rwa [RatQ.add_zero] at this

theorem lt_iff_le_not_le {a b : RealR} : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := by
  constructor
  · rintro ⟨hle, hne⟩; exact ⟨hle, fun hge => hne (le_antisymm hle hge)⟩
  · rintro ⟨hle, hnge⟩; exact ⟨hle, fun heq => hnge (heq ▸ le_refl a)⟩

theorem lt_iff_not_le {a b : RealR} : a < b ↔ ¬ (b ≤ a) := by
  rw [lt_iff_le_not_le]
  constructor
  · exact And.right
  · intro h; cases le_total a b with
    | inl h1 => exact ⟨h1, h⟩
    | inr h2 => exact absurd h2 h

theorem le_of_lt {a b : RealR} (h : a < b) : a ≤ b := h.1

theorem lt_trans {a b c : RealR} (h1 : a < b) (h2 : b < c) : a < c :=
  ⟨le_trans h1.1 h2.1, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2.1))⟩

theorem lt_of_le_of_lt {a b c : RealR} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_of_lt_of_le {a b c : RealR} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

instance : Trans (α := RealR) LE.le LE.le LE.le := ⟨le_trans⟩
instance : Trans (α := RealR) LT.lt LT.lt LT.lt := ⟨lt_trans⟩
instance : Trans (α := RealR) LE.le LT.lt LT.lt := ⟨lt_of_le_of_lt⟩
instance : Trans (α := RealR) LT.lt LE.le LT.lt := ⟨lt_of_lt_of_le⟩

theorem add_le_add_right {a b : RealR} (h : a ≤ b) (c : RealR) : a + c ≤ b + c :=
  Quotient.inductionOn₃ a b c (fun x y z h ε hε => by
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    change x.seq n + z.seq n ≤ y.seq n + z.seq n + ε
    have := RatQ.add_le_add_right (hN n hn) (z.seq n)
    rwa [RatQ.add_assoc, RatQ.add_comm ε (z.seq n), ← RatQ.add_assoc] at this) h

theorem add_le_add_left {a b : RealR} (h : a ≤ b) (c : RealR) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right h c

theorem add_le_add {a b c d : RealR} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {a b : RealR} (h : a < b) (c : RealR) : a + c < b + c := by
  refine ⟨add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have := congrArg (· + -c) heq
  rwa [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at this

theorem add_lt_add_left {a b : RealR} (h : a < b) (c : RealR) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_right h c

theorem add_lt_add {a b c d : RealR} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_le_neg {a b : RealR} (h : a ≤ b) : -b ≤ -a :=
  Quotient.inductionOn₂ a b (fun x y h ε hε => by
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    change -y.seq n ≤ -x.seq n + ε
    have h1 := RatQ.add_le_add_right (hN n hn) (-x.seq n + -y.seq n)
    have hl : x.seq n + (-x.seq n + -y.seq n) = -y.seq n := by
      rw [← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
    have hr : y.seq n + ε + (-x.seq n + -y.seq n) = -x.seq n + ε := by
      calc y.seq n + ε + (-x.seq n + -y.seq n)
          = (y.seq n + -y.seq n) + (-x.seq n + ε) := by
            rw [RatQ.add_comm (-x.seq n) (-y.seq n), RatQ.add_assoc (y.seq n) ε,
                RatQ.add_comm ε (-y.seq n + -x.seq n), ← RatQ.add_assoc (y.seq n),
                ← RatQ.add_assoc (y.seq n) (-y.seq n), RatQ.add_assoc (y.seq n + -y.seq n)]
        _ = -x.seq n + ε := by rw [RatQ.add_neg_cancel, RatQ.zero_add]
    rw [hl, hr] at h1; exact h1) h

theorem mul_nonneg {a b : RealR} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Quotient.inductionOn₂ a b (fun x y ha hb ε hε => by
    obtain ⟨Bx, hBx, hBxle⟩ := x.bounded
    obtain ⟨By, hBy, hByle⟩ := y.bounded
    have hB : 0 < Bx + By + 1 := by
      have h1 : (0 : RatQ) < Bx + By := RatQ.lt_of_lt_of_le hBx
        (by have := RatQ.add_le_add_left hBy.1 Bx; rwa [RatQ.add_zero] at this)
      exact RatQ.lt_trans h1 (by have := RatQ.add_lt_add_left RatQ.zero_lt_one (Bx + By); rwa [RatQ.add_zero] at this)
    have hδ : 0 < ε * RatQ.inv (RatQ.ofNat 2) * RatQ.inv (Bx + By + 1) :=
      RatQ.mul_pos (RatQ.half_pos hε) (RatQ.inv_pos hB)
    obtain ⟨Nx, hNx⟩ := ha _ hδ
    obtain ⟨Ny, hNy⟩ := hb _ hδ
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    change (0 : RatQ) ≤ x.seq n * y.seq n + ε
    have hxn : (0 : RatQ) ≤ x.seq n + ε * RatQ.inv (RatQ.ofNat 2) * RatQ.inv (Bx + By + 1) :=
      hNx n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hyn : (0 : RatQ) ≤ y.seq n + ε * RatQ.inv (RatQ.ofNat 2) * RatQ.inv (Bx + By + 1) :=
      hNy n (Nat.le_trans (Nat.le_max_right _ _) hn)
    by_cases hx0 : (0 : RatQ) ≤ x.seq n
    · by_cases hy0 : (0 : RatQ) ≤ y.seq n
      · have := RatQ.add_le_add (RatQ.mul_nonneg hx0 hy0) hε.1
        rwa [RatQ.add_zero] at this
      · have hyn_neg : y.seq n ≤ 0 := (RatQ.lt_iff_not_le.mpr hy0).1
        have hyabs : -y.seq n ≤ ε * RatQ.inv (RatQ.ofNat 2) * RatQ.inv (Bx + By + 1) := by
          have := RatQ.add_le_add_right hyn (-y.seq n)
          rwa [RatQ.zero_add, RatQ.add_comm (y.seq n), RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at this
        have hxle : x.seq n ≤ Bx + By + 1 := by
          have h1 := RatQ.le_trans (RatQ.le_abs_self _) (hBxle n)
          have h2 : Bx ≤ Bx + By := by have := RatQ.add_le_add_left hBy.1 Bx; rwa [RatQ.add_zero] at this
          have h3 : Bx + By ≤ Bx + By + 1 := by have := RatQ.add_le_add_left RatQ.zero_lt_one.1 (Bx + By); rwa [RatQ.add_zero] at this
          exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)
        have hm : x.seq n * (-y.seq n) ≤ ε := by
          have h1 := RatQ.mul_le_mul_of_nonneg_left hyabs hx0
          have h2 := RatQ.mul_le_mul_of_nonneg_right hxle hδ.1
          have h3 : (Bx + By + 1) * (ε * RatQ.inv (RatQ.ofNat 2) * RatQ.inv (Bx + By + 1)) =
                    ε * RatQ.inv (RatQ.ofNat 2) := by
            rw [RatQ.mul_comm (Bx + By + 1), RatQ.mul_assoc,
                RatQ.inv_mul_cancel (fun h => hB.2 h.symm), RatQ.mul_one]
          have hhalf : ε * RatQ.inv (RatQ.ofNat 2) ≤ ε := by
            have := RatQ.add_le_add_left (RatQ.half_pos hε).1 (ε * RatQ.inv (RatQ.ofNat 2))
            rwa [RatQ.add_zero, RatQ.half_add_half] at this
          rw [h3] at h2
          exact RatQ.le_trans h1 (RatQ.le_trans h2 hhalf)
        rw [RatQ.mul_neg] at hm
        have := RatQ.add_le_add_left hm (x.seq n * y.seq n)
        rwa [RatQ.add_neg_cancel] at this
    · have hxn_neg : x.seq n ≤ 0 := (RatQ.lt_iff_not_le.mpr hx0).1
      by_cases hy0 : (0 : RatQ) ≤ y.seq n
      · have hxabs : -x.seq n ≤ ε * RatQ.inv (RatQ.ofNat 2) * RatQ.inv (Bx + By + 1) := by
          have := RatQ.add_le_add_right hxn (-x.seq n)
          rwa [RatQ.zero_add, RatQ.add_comm (x.seq n), RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at this
        have hyle : y.seq n ≤ Bx + By + 1 := by
          have h1 := RatQ.le_trans (RatQ.le_abs_self _) (hByle n)
          have h2 : By ≤ Bx + By := by have := RatQ.add_le_add_right hBx.1 By; rwa [RatQ.zero_add] at this
          have h3 : Bx + By ≤ Bx + By + 1 := by have := RatQ.add_le_add_left RatQ.zero_lt_one.1 (Bx + By); rwa [RatQ.add_zero] at this
          exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)
        have hm : (-x.seq n) * y.seq n ≤ ε := by
          have h1 := RatQ.mul_le_mul_of_nonneg_right hxabs hy0
          have h2 := RatQ.mul_le_mul_of_nonneg_left hyle hδ.1
          have h3 : ε * RatQ.inv (RatQ.ofNat 2) * RatQ.inv (Bx + By + 1) * (Bx + By + 1) =
                    ε * RatQ.inv (RatQ.ofNat 2) := by
            rw [RatQ.mul_assoc, RatQ.inv_mul_cancel (fun h => hB.2 h.symm), RatQ.mul_one]
          have hhalf : ε * RatQ.inv (RatQ.ofNat 2) ≤ ε := by
            have := RatQ.add_le_add_left (RatQ.half_pos hε).1 (ε * RatQ.inv (RatQ.ofNat 2))
            rwa [RatQ.add_zero, RatQ.half_add_half] at this
          rw [h3] at h2
          exact RatQ.le_trans h1 (RatQ.le_trans h2 hhalf)
        rw [RatQ.neg_mul] at hm
        have := RatQ.add_le_add_left hm (x.seq n * y.seq n)
        rwa [RatQ.add_neg_cancel] at this
      · have hyn_neg : y.seq n ≤ 0 := (RatQ.lt_iff_not_le.mpr hy0).1
        have hxnp : 0 ≤ -x.seq n := by
          have := RatQ.neg_le_neg hxn_neg
          have hz : -(0 : RatQ) = 0 := Quotient.sound (by change (-(0 : Int)) * (1 : Int) = (0 : Int) * (1 : Int); simp)
          rwa [hz] at this
        have hynp : 0 ≤ -y.seq n := by
          have := RatQ.neg_le_neg hyn_neg
          have hz : -(0 : RatQ) = 0 := Quotient.sound (by change (-(0 : Int)) * (1 : Int) = (0 : Int) * (1 : Int); simp)
          rwa [hz] at this
        have hprod : 0 ≤ x.seq n * y.seq n := by
          have := RatQ.mul_nonneg hxnp hynp
          rwa [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg] at this
        have := RatQ.add_le_add hprod hε.1
        rwa [RatQ.add_zero] at this) ha hb

theorem mul_le_mul_of_nonneg_right {a b c : RealR} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have hba : 0 ≤ b - a := by
    have := add_le_add_right h (-a); rwa [add_neg_cancel] at this
  have hmul := mul_nonneg hba hc
  have hadd := add_le_add_right hmul (a * c)
  rwa [zero_add, sub_eq_add_neg, add_mul, neg_mul, add_assoc, neg_add_cancel, add_zero] at hadd

theorem mul_le_mul_of_nonneg_left {a b c : RealR} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_of_nonneg_right h hc

theorem ofRat_le {p q : RatQ} (h : p ≤ q) : ofRat p ≤ ofRat q := fun ε hε =>
  ⟨0, fun _ _ => RatQ.le_trans h (by have := RatQ.add_le_add_left hε.1 q; rwa [RatQ.add_zero] at this)⟩

theorem ofRat_lt {p q : RatQ} (h : p < q) : ofRat p < ofRat q := by
  refine ⟨ofRat_le h.1, fun heq => ?_⟩
  have hqp : 0 < q - p := by
    have := RatQ.add_lt_add_right h (-p); rwa [RatQ.add_neg_cancel] at this
  obtain ⟨N, hN⟩ := Quotient.exact heq (q - p) hqp
  have hbad := hN N (Nat.le_refl N)
  change RatQ.abs (p - q) < q - p at hbad
  rw [RatQ.abs_sub_comm, RatQ.abs_of_nonneg hqp.1] at hbad
  exact hbad.2 rfl

theorem zero_lt_one : (0 : RealR) < 1 := ofRat_lt RatQ.zero_lt_one

theorem rat_between {a b : RealR} (h : a < b) : ∃ q : RatQ, a < ofRat q ∧ ofRat q < b := by
  refine Quotient.inductionOn₂ a b (fun x y h => ?_) h
  have hnot : ¬ leSeq y x := fun hyx => h.2 (le_antisymm h.1 hyx)
  obtain ⟨δ, hδ, N0, hN0⟩ := strict_sep_of_not_le hnot
  have hδ4 : 0 < δ * RatQ.inv (RatQ.ofNat 4) :=
    RatQ.mul_pos hδ (RatQ.inv_pos (RatQ.ofNat_pos (by omega)))
  obtain ⟨Nx, hNx⟩ := x.is_cauchy _ hδ4
  obtain ⟨Ny, hNy⟩ := y.is_cauchy _ hδ4
  let M := max (max N0 Nx) Ny
  refine ⟨x.seq M + δ * RatQ.inv (RatQ.ofNat 2), ?_, ?_⟩
  · rw [lt_iff_not_le]
    intro hle
    obtain ⟨N1, hN1⟩ := hle _ hδ4
    let n := max M N1
    have hnM : M ≤ n := Nat.le_max_left _ _
    have hn1 : N1 ≤ n := Nat.le_max_right _ _
    have h1 := hN1 n hn1
    change x.seq M + δ * RatQ.inv (RatQ.ofNat 2) ≤ x.seq n + δ * RatQ.inv (RatQ.ofNat 4) at h1
    have h2 : x.seq n - x.seq M < δ * RatQ.inv (RatQ.ofNat 4) :=
      RatQ.lt_of_le_of_lt (RatQ.le_abs_self _)
        (hNx n M (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hnM)
                 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
    have h3 : x.seq n < x.seq M + δ * RatQ.inv (RatQ.ofNat 4) := by
      have := RatQ.add_lt_add_right h2 (x.seq M)
      rwa [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero, RatQ.add_comm] at this
    have h4 : δ * RatQ.inv (RatQ.ofNat 4) + δ * RatQ.inv (RatQ.ofNat 4) = δ * RatQ.inv (RatQ.ofNat 2) := by
      have h4ne : (RatQ.ofNat 4 : RatQ) ≠ 0 := fun h => (RatQ.ofNat_pos (n := 4) (by omega)).2 h.symm
      have h2ne : (RatQ.ofNat 2 : RatQ) ≠ 0 := fun h => (RatQ.ofNat_pos (n := 2) (by omega)).2 h.symm
      have h11 : (1 : RatQ) + 1 = RatQ.ofNat 2 := Quotient.sound (by
        change ((1 : Int) * (1 : Int) + (1 : Int) * (1 : Int)) * (1 : Int) = (2 : Int) * ((1 * 1 : Nat) : Int); omega)
      have h22 : RatQ.ofNat 2 * RatQ.ofNat 2 = RatQ.ofNat 4 := (RatQ.ofNat_mul 2 2).symm
      have h24 : RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4) = RatQ.inv (RatQ.ofNat 2) := by
        have hmul : (RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)) * RatQ.ofNat 4 =
                    RatQ.inv (RatQ.ofNat 2) * RatQ.ofNat 4 := by
          rw [RatQ.add_mul, RatQ.inv_mul_cancel h4ne, h11, ← h22, ← RatQ.mul_assoc,
              RatQ.inv_mul_cancel h2ne, RatQ.one_mul]
        calc RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)
            = ((RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)) * RatQ.ofNat 4) * RatQ.inv (RatQ.ofNat 4) := by
              rw [RatQ.mul_assoc, RatQ.mul_inv_cancel h4ne, RatQ.mul_one]
          _ = (RatQ.inv (RatQ.ofNat 2) * RatQ.ofNat 4) * RatQ.inv (RatQ.ofNat 4) := by rw [hmul]
          _ = RatQ.inv (RatQ.ofNat 2) := by rw [RatQ.mul_assoc, RatQ.mul_inv_cancel h4ne, RatQ.mul_one]
      rw [← RatQ.mul_add, h24]
    have hlt : x.seq M + δ * RatQ.inv (RatQ.ofNat 2) < x.seq M + δ * RatQ.inv (RatQ.ofNat 2) :=
      calc x.seq M + δ * RatQ.inv (RatQ.ofNat 2) ≤ x.seq n + δ * RatQ.inv (RatQ.ofNat 4) := h1
        _ < (x.seq M + δ * RatQ.inv (RatQ.ofNat 4)) + δ * RatQ.inv (RatQ.ofNat 4) :=
            RatQ.add_lt_add_right h3 _
        _ = x.seq M + δ * RatQ.inv (RatQ.ofNat 2) := by rw [RatQ.add_assoc, h4]
    exact hlt.2 rfl
  · rw [lt_iff_not_le]
    intro hle
    obtain ⟨N1, hN1⟩ := hle _ hδ4
    let n := max M N1
    have hnM : M ≤ n := Nat.le_max_left _ _
    have hn1 : N1 ≤ n := Nat.le_max_right _ _
    have h1 := hN1 n hn1
    change y.seq n ≤ x.seq M + δ * RatQ.inv (RatQ.ofNat 2) + δ * RatQ.inv (RatQ.ofNat 4) at h1
    have h2 : y.seq M - y.seq n < δ * RatQ.inv (RatQ.ofNat 4) :=
      RatQ.lt_of_le_of_lt (RatQ.le_abs_self _)
        (hNy M n (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hnM))
    have h3 : y.seq M < y.seq n + δ * RatQ.inv (RatQ.ofNat 4) := by
      have := RatQ.add_lt_add_right h2 (y.seq n)
      rwa [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero, RatQ.add_comm] at this
    have h4 : δ * RatQ.inv (RatQ.ofNat 4) + δ * RatQ.inv (RatQ.ofNat 4) = δ * RatQ.inv (RatQ.ofNat 2) := by
      have h4ne : (RatQ.ofNat 4 : RatQ) ≠ 0 := fun h => (RatQ.ofNat_pos (n := 4) (by omega)).2 h.symm
      have h2ne : (RatQ.ofNat 2 : RatQ) ≠ 0 := fun h => (RatQ.ofNat_pos (n := 2) (by omega)).2 h.symm
      have h11 : (1 : RatQ) + 1 = RatQ.ofNat 2 := Quotient.sound (by
        change ((1 : Int) * (1 : Int) + (1 : Int) * (1 : Int)) * (1 : Int) = (2 : Int) * ((1 * 1 : Nat) : Int); omega)
      have h22 : RatQ.ofNat 2 * RatQ.ofNat 2 = RatQ.ofNat 4 := (RatQ.ofNat_mul 2 2).symm
      have h24 : RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4) = RatQ.inv (RatQ.ofNat 2) := by
        have hmul : (RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)) * RatQ.ofNat 4 =
                    RatQ.inv (RatQ.ofNat 2) * RatQ.ofNat 4 := by
          rw [RatQ.add_mul, RatQ.inv_mul_cancel h4ne, h11, ← h22, ← RatQ.mul_assoc,
              RatQ.inv_mul_cancel h2ne, RatQ.one_mul]
        calc RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)
            = ((RatQ.inv (RatQ.ofNat 4) + RatQ.inv (RatQ.ofNat 4)) * RatQ.ofNat 4) * RatQ.inv (RatQ.ofNat 4) := by
              rw [RatQ.mul_assoc, RatQ.mul_inv_cancel h4ne, RatQ.mul_one]
          _ = (RatQ.inv (RatQ.ofNat 2) * RatQ.ofNat 4) * RatQ.inv (RatQ.ofNat 4) := by rw [hmul]
          _ = RatQ.inv (RatQ.ofNat 2) := by rw [RatQ.mul_assoc, RatQ.mul_inv_cancel h4ne, RatQ.mul_one]
      rw [← RatQ.mul_add, h24]
    have hM0 : x.seq M + δ ≤ y.seq M :=
      hN0 M (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hlt : x.seq M + δ < x.seq M + δ :=
      calc x.seq M + δ ≤ y.seq M := hM0
        _ < y.seq n + δ * RatQ.inv (RatQ.ofNat 4) := h3
        _ ≤ (x.seq M + δ * RatQ.inv (RatQ.ofNat 2) + δ * RatQ.inv (RatQ.ofNat 4)) + δ * RatQ.inv (RatQ.ofNat 4) :=
            RatQ.add_le_add_right h1 _
        _ = x.seq M + δ := by
            rw [RatQ.add_assoc (x.seq M + δ * RatQ.inv (RatQ.ofNat 2)), h4,
                RatQ.add_assoc, RatQ.half_add_half]
    exact hlt.2 rfl

theorem archimedean (a : RealR) : ∃ n : Nat, a < ofNat n :=
  Quotient.inductionOn a fun x => by
    obtain ⟨B, _, hBle⟩ := x.bounded
    obtain ⟨N, hN⟩ := RatQ.archimedean B
    refine ⟨N, ?_⟩
    have h1 : (Quotient.mk CauchySeq.setoid x : RealR) ≤ ofRat B := fun ε hε =>
      ⟨0, fun n _ => RatQ.le_trans (RatQ.le_trans (RatQ.le_abs_self _) (hBle n))
        (by have := RatQ.add_le_add_left hε.1 B; rwa [RatQ.add_zero] at this)⟩
    exact lt_of_le_of_lt h1 (ofRat_lt hN)

theorem abs_nonneg (a : RealR) : 0 ≤ abs a :=
  Quotient.inductionOn a fun x ε hε =>
    ⟨0, fun n _ => RatQ.le_trans (RatQ.abs_nonneg (x.seq n))
      (by have := RatQ.add_le_add_left hε.1 (RatQ.abs (x.seq n)); rwa [RatQ.add_zero] at this)⟩

theorem le_abs_self (a : RealR) : a ≤ abs a :=
  Quotient.inductionOn a fun x ε hε =>
    ⟨0, fun n _ => RatQ.le_trans (RatQ.le_abs_self (x.seq n))
      (by have := RatQ.add_le_add_left hε.1 (RatQ.abs (x.seq n)); rwa [RatQ.add_zero] at this)⟩

theorem neg_le_abs_self (a : RealR) : -a ≤ abs a :=
  Quotient.inductionOn a fun x ε hε =>
    ⟨0, fun n _ => RatQ.le_trans (RatQ.neg_le_abs_self (x.seq n))
      (by have := RatQ.add_le_add_left hε.1 (RatQ.abs (x.seq n)); rwa [RatQ.add_zero] at this)⟩

theorem abs_of_nonneg {a : RealR} (h : 0 ≤ a) : abs a = a := by
  refine Quotient.inductionOn a (fun x h => Quotient.sound fun ε hε => ?_) h
  have hε4 : 0 < ε * RatQ.inv (RatQ.ofNat 4) :=
    RatQ.mul_pos hε (RatQ.inv_pos (RatQ.ofNat_pos (by omega)))
  obtain ⟨N, hN⟩ := h _ hε4
  refine ⟨N, fun n hn => ?_⟩
  change RatQ.abs (RatQ.abs (x.seq n) - x.seq n) < ε
  by_cases hx : (0 : RatQ) ≤ x.seq n
  · rw [RatQ.abs_of_nonneg hx, RatQ.sub_self, RatQ.abs_of_nonneg (RatQ.le_refl 0)]; exact hε
  · have hxn : x.seq n ≤ 0 := (RatQ.lt_iff_not_le.mpr hx).1
    have hpos : (0 : RatQ) ≤ -x.seq n := by
      have := RatQ.neg_le_neg hxn
      have hz : -(0 : RatQ) = 0 := Quotient.sound (by change (-(0 : Int)) * (1 : Int) = (0 : Int) * (1 : Int); simp)
      rwa [hz] at this
    have hab : RatQ.abs (x.seq n) = -x.seq n := by rw [← RatQ.abs_neg, RatQ.abs_of_nonneg hpos]
    have h0 := hN n hn
    change (0 : RatQ) ≤ x.seq n + ε * RatQ.inv (RatQ.ofNat 4) at h0
    have hnx : -x.seq n ≤ ε * RatQ.inv (RatQ.ofNat 4) := by
      have := RatQ.add_le_add_right h0 (-x.seq n)
      rwa [RatQ.zero_add, RatQ.add_comm (x.seq n), RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at this
    rw [hab, RatQ.sub_eq_add_neg]
    have hnonneg : (0 : RatQ) ≤ -x.seq n + -x.seq n := by
      have := RatQ.add_le_add hpos hpos; rwa [RatQ.add_zero] at this
    rw [RatQ.abs_of_nonneg hnonneg]
    have hle : -x.seq n + -x.seq n ≤ ε * RatQ.inv (RatQ.ofNat 2) := by
      have := RatQ.add_le_add hnx hnx; rwa [RatQ.quarter_add_quarter] at this
    have hlt : ε * RatQ.inv (RatQ.ofNat 2) < ε := by
      have := RatQ.add_lt_add_left (RatQ.half_pos hε) (ε * RatQ.inv (RatQ.ofNat 2))
      rwa [RatQ.add_zero, RatQ.half_add_half] at this
    exact RatQ.lt_of_le_of_lt hle hlt

theorem abs_neg (a : RealR) : abs (-a) = abs a :=
  Quotient.inductionOn a fun x => eq_of_pointwise fun n => RatQ.abs_neg (x.seq n)

theorem abs_sub_comm (a b : RealR) : abs (a - b) = abs (b - a) := by
  rw [← abs_neg (a - b)]
  congr 1
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem abs_add (a b : RealR) : abs (a + b) ≤ abs a + abs b :=
  Quotient.inductionOn₂ a b fun x y ε hε =>
    ⟨0, fun n _ => RatQ.le_trans (RatQ.abs_add (x.seq n) (y.seq n))
      (by have := RatQ.add_le_add_left hε.1 (RatQ.abs (x.seq n) + RatQ.abs (y.seq n)); rwa [RatQ.add_zero] at this)⟩

theorem abs_sub_triangle (a b c : RealR) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  rw [← sub_add_sub a b c]; exact abs_add _ _

theorem abs_mul (a b : RealR) : abs (a * b) = abs a * abs b :=
  Quotient.inductionOn₂ a b fun x y => eq_of_pointwise fun n => RatQ.abs_mul (x.seq n) (y.seq n)

theorem abs_le {a b : RealR} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    constructor
    · have := neg_le_neg (le_trans (neg_le_abs_self a) h); rwa [neg_neg] at this
    · exact le_trans (le_abs_self a) h
  · rintro ⟨h1, h2⟩
    cases le_total 0 a with
    | inl ha => rwa [abs_of_nonneg ha]
    | inr ha =>
      have hna : 0 ≤ -a := by
        have := neg_le_neg ha
        have hz : -(0 : RealR) = 0 := by rw [← add_zero (-0), add_comm, add_neg_cancel]
        rwa [hz] at this
      rw [← abs_neg, abs_of_nonneg hna]
      have := neg_le_neg h1; rwa [neg_neg] at this

theorem half_pos {ε : RealR} (h : 0 < ε) : 0 < ε * ofRat (RatQ.inv (RatQ.ofNat 2)) := by
  obtain ⟨q, hq0, hqε⟩ := rat_between h
  have hqpos : 0 < q := by
    rw [RatQ.lt_iff_not_le]
    intro hle; exact (lt_iff_not_le.mp hq0) (ofRat_le hle)
  have h1 : 0 < ofRat (q * RatQ.inv (RatQ.ofNat 2)) := ofRat_lt (RatQ.half_pos hqpos)
  rw [ofRat_mul] at h1
  have h2 : ofRat q * ofRat (RatQ.inv (RatQ.ofNat 2)) ≤ ε * ofRat (RatQ.inv (RatQ.ofNat 2)) :=
    mul_le_mul_of_nonneg_right hqε.1 (ofRat_le (RatQ.inv_pos (RatQ.ofNat_pos (by omega))).1)
  exact lt_of_lt_of_le h1 h2

theorem half_add_half (ε : RealR) :
    ε * ofRat (RatQ.inv (RatQ.ofNat 2)) + ε * ofRat (RatQ.inv (RatQ.ofNat 2)) = ε := by
  rw [← mul_add, ← ofRat_add]
  have h1 : RatQ.inv (RatQ.ofNat 2) + RatQ.inv (RatQ.ofNat 2) = 1 := by
    have := RatQ.half_add_half 1
    rwa [RatQ.one_mul] at this
  rw [h1, show ofRat 1 = (1 : RealR) from rfl, mul_one]

theorem mul_pos {a b : RealR} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  obtain ⟨qa, hqa0, hqaa⟩ := rat_between ha
  obtain ⟨qb, hqb0, hqbb⟩ := rat_between hb
  have hqap : 0 < qa := by
    rw [RatQ.lt_iff_not_le]; intro hle; exact (lt_iff_not_le.mp hqa0) (ofRat_le hle)
  have hqbp : 0 < qb := by
    rw [RatQ.lt_iff_not_le]; intro hle; exact (lt_iff_not_le.mp hqb0) (ofRat_le hle)
  have hpos : (0 : RealR) < ofRat qa * ofRat qb := by
    rw [← ofRat_mul]; exact ofRat_lt (RatQ.mul_pos hqap hqbp)
  have hle : ofRat qa * ofRat qb ≤ a * b :=
    le_trans (mul_le_mul_of_nonneg_right hqaa.1 hqb0.1) (mul_le_mul_of_nonneg_left hqbb.1 ha.1)
  exact lt_of_lt_of_le hpos hle

theorem mul_lt_mul_of_pos_right {a b c : RealR} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have hba : 0 < b - a := by
    have := add_lt_add_right h (-a); rwa [add_neg_cancel] at this
  have hm := mul_pos hba hc
  have hadd := add_lt_add_right hm (a * c)
  rwa [zero_add, sub_eq_add_neg, add_mul, neg_mul, add_assoc, neg_add_cancel, add_zero] at hadd

theorem mul_lt_mul_of_pos_left {a b c : RealR} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_lt_mul_of_pos_right h hc

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : RealR) < ofNat n :=
  ofRat_lt (RatQ.ofNat_pos hn)

theorem ofNat_le {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n :=
  ofRat_le (RatQ.ofNat_le h)

theorem neg_zero : -(0 : RealR) = 0 := by
  rw [← add_zero (-0), add_comm, add_neg_cancel]

/-! ### Multiplicative Inverse on `RealR` -/

private theorem inv_exists_pos {a : RealR} (ha : 0 < a) : ∃ b : RealR, 0 < b ∧ a * b = 1 := by
  refine Quotient.inductionOn a (fun x ha => ?_) ha
  have hnot : ¬ leSeq x (CauchySeq.const 0) := fun h => ha.2 (le_antisymm ha.1 h)
  obtain ⟨δ, hδ, N0, hN0⟩ := strict_sep_of_not_le hnot
  have hN0' : ∀ n, N0 ≤ n → δ ≤ x.seq n := fun n hn => by
    have := hN0 n hn; change 0 + δ ≤ x.seq n at this; rwa [RatQ.zero_add] at this
  let invSeq : CauchySeq := {
    seq := fun n => if n < N0 then 0 else RatQ.inv (x.seq n)
    is_cauchy := fun ε hε => by
      have hδ2 : 0 < δ * δ := RatQ.mul_pos hδ hδ
      obtain ⟨N1, hN1⟩ := x.is_cauchy (ε * (δ * δ)) (RatQ.mul_pos hε hδ2)
      refine ⟨max N0 N1, fun m n hm hn => ?_⟩
      have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
      have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      have hmn0 : ¬ (m < N0) := by omega
      have hnn0 : ¬ (n < N0) := by omega
      simp only [hmn0, hnn0, ↓reduceIte]
      have hxm : 0 < x.seq m := RatQ.lt_of_lt_of_le hδ (hN0' m hm0)
      have hxn : 0 < x.seq n := RatQ.lt_of_lt_of_le hδ (hN0' n hn0)
      have hxmne : x.seq m ≠ 0 := fun h => hxm.2 h.symm
      have hxnne : x.seq n ≠ 0 := fun h => hxn.2 h.symm
      have hdiff : RatQ.inv (x.seq m) - RatQ.inv (x.seq n) =
                   (x.seq n - x.seq m) * (RatQ.inv (x.seq m) * RatQ.inv (x.seq n)) := by
        rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.add_mul, RatQ.neg_mul]
        have ht1 : x.seq n * (RatQ.inv (x.seq m) * RatQ.inv (x.seq n)) = RatQ.inv (x.seq m) := by
          rw [RatQ.mul_comm (RatQ.inv (x.seq m)), ← RatQ.mul_assoc, RatQ.mul_inv_cancel hxnne, RatQ.one_mul]
        have ht2 : x.seq m * (RatQ.inv (x.seq m) * RatQ.inv (x.seq n)) = RatQ.inv (x.seq n) := by
          rw [← RatQ.mul_assoc, RatQ.mul_inv_cancel hxmne, RatQ.one_mul]
        rw [ht1, ht2]
      rw [hdiff, RatQ.abs_mul, RatQ.abs_mul,
          RatQ.abs_of_nonneg (RatQ.inv_pos hxm).1, RatQ.abs_of_nonneg (RatQ.inv_pos hxn).1]
      have him : RatQ.inv (x.seq m) ≤ RatQ.inv δ := RatQ.inv_le_inv hδ (hN0' m hm0)
      have hin : RatQ.inv (x.seq n) ≤ RatQ.inv δ := RatQ.inv_le_inv hδ (hN0' n hn0)
      have hip : RatQ.inv (x.seq m) * RatQ.inv (x.seq n) ≤ RatQ.inv δ * RatQ.inv δ :=
        RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right him (RatQ.inv_pos hxn).1)
                      (RatQ.mul_le_mul_of_nonneg_left hin (RatQ.inv_pos hδ).1)
      have hle := RatQ.mul_le_mul_of_nonneg_left hip (RatQ.abs_nonneg (x.seq n - x.seq m))
      have hlt := RatQ.mul_lt_mul_of_pos_right (hN1 n m hn1 hm1)
        (RatQ.mul_pos (RatQ.inv_pos hδ) (RatQ.inv_pos hδ))
      have hsimp : ε * (δ * δ) * (RatQ.inv δ * RatQ.inv δ) = ε := by
        have hδne : δ ≠ 0 := fun h => hδ.2 h.symm
        have h1 : (δ * δ) * (RatQ.inv δ * RatQ.inv δ) = 1 := by
          rw [RatQ.mul_assoc δ δ, ← RatQ.mul_assoc δ (RatQ.inv δ),
              RatQ.mul_inv_cancel hδne, RatQ.one_mul, RatQ.mul_inv_cancel hδne]
        rw [RatQ.mul_assoc, h1, RatQ.mul_one]
      rw [hsimp] at hlt
      exact RatQ.lt_of_le_of_lt hle hlt
  }
  refine ⟨Quotient.mk CauchySeq.setoid invSeq, ?_, ?_⟩
  · obtain ⟨B, hB, hBle⟩ := x.bounded
    have hpos : (0 : RealR) < ofRat (RatQ.inv B) := ofRat_lt (RatQ.inv_pos hB)
    have hle : ofRat (RatQ.inv B) ≤ Quotient.mk CauchySeq.setoid invSeq := fun ε hε => by
      refine ⟨N0, fun n hn => ?_⟩
      change RatQ.inv B ≤ (if n < N0 then 0 else RatQ.inv (x.seq n)) + ε
      have hnn : ¬ (n < N0) := by omega
      simp only [hnn, ↓reduceIte]
      have hxn : 0 < x.seq n := RatQ.lt_of_lt_of_le hδ (hN0' n hn)
      have hleB : x.seq n ≤ B := RatQ.le_trans (RatQ.le_abs_self _) (hBle n)
      exact RatQ.le_trans (RatQ.inv_le_inv hxn hleB)
        (by have := RatQ.add_le_add_left hε.1 (RatQ.inv (x.seq n)); rwa [RatQ.add_zero] at this)
    exact lt_of_lt_of_le hpos hle
  · apply Quotient.sound
    intro ε hε
    refine ⟨N0, fun n hn => ?_⟩
    change RatQ.abs (x.seq n * (if n < N0 then 0 else RatQ.inv (x.seq n)) - 1) < ε
    have hnn : ¬ (n < N0) := by omega
    simp only [hnn, ↓reduceIte]
    have hxn : 0 < x.seq n := RatQ.lt_of_lt_of_le hδ (hN0' n hn)
    rw [RatQ.mul_inv_cancel (fun h => hxn.2 h.symm), RatQ.sub_self,
        RatQ.abs_of_nonneg (RatQ.le_refl 0)]
    exact hε

noncomputable def inv (a : RealR) : RealR :=
  open Classical in
  if h : 0 < a then Classical.choose (inv_exists_pos h)
  else if h2 : a < 0 then -Classical.choose (inv_exists_pos (show 0 < -a by
    have := add_lt_add_right h2 (-a); rwa [add_neg_cancel, zero_add] at this))
  else 0

theorem inv_pos {a : RealR} (ha : 0 < a) : 0 < inv a := by
  unfold inv; simp only [ha, ↓reduceDIte]
  exact (Classical.choose_spec (inv_exists_pos ha)).1

theorem mul_inv_cancel {a : RealR} (ha : a ≠ 0) : a * inv a = 1 := by
  unfold inv
  by_cases hp : 0 < a
  · simp only [hp, ↓reduceDIte]
    exact (Classical.choose_spec (inv_exists_pos hp)).2
  · have hn : a < 0 := by
      cases le_total 0 a with
      | inl h0a => exact absurd ⟨h0a, ha.symm⟩ hp
      | inr ha0 => exact ⟨ha0, ha⟩
    have hna : 0 < -a := by
      have := add_lt_add_right hn (-a); rwa [add_neg_cancel, zero_add] at this
    simp only [hp, hn, ↓reduceDIte, mul_neg]
    have hspec := (Classical.choose_spec (inv_exists_pos hna)).2
    rw [neg_mul] at hspec
    exact hspec

theorem inv_mul_cancel {a : RealR} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem inv_le_inv {a b : RealR} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : inv b * a ≤ inv b * b := mul_le_mul_of_nonneg_left hab (inv_pos hb).1
  rw [inv_mul_cancel (fun h => hb.2 h.symm)] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos ha).1
  rwa [mul_assoc, mul_inv_cancel (fun h => ha.2 h.symm), mul_one, one_mul] at h2

/-! ### Cauchy Completeness and Intermediate Value Theorem -/

def Tendsto (x : Nat → RealR) (L : RealR) : Prop :=
  ∀ ε : RealR, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (x n - L) < ε

def IsCauchyR (x : Nat → RealR) : Prop :=
  ∀ ε : RealR, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (x m - x n) < ε

theorem rat_approx (r : RealR) {ε : RatQ} (hε : 0 < ε) :
    ∃ q : RatQ, abs (r - ofRat q) < ofRat ε := by
  have hεR : (0 : RealR) < ofRat ε := ofRat_lt hε
  have hlt : r - ofRat ε < r + ofRat ε := by
    have h1 : r - ofRat ε < r := by
      have := add_lt_add_left hεR (r - ofRat ε)
      rwa [add_zero, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
    have h2 : r < r + ofRat ε := by
      have := add_lt_add_left hεR r; rwa [add_zero] at this
    exact lt_trans h1 h2
  obtain ⟨q, hq1, hq2⟩ := rat_between hlt
  refine ⟨q, ?_⟩
  rw [lt_iff_not_le]
  intro hge
  cases le_total 0 (r - ofRat q) with
  | inl hpos =>
    rw [abs_of_nonneg hpos] at hge
    have hle : ofRat q + ofRat ε ≤ r := by
      have := add_le_add_left hge (ofRat q)
      rwa [sub_eq_add_neg, add_comm r, ← add_assoc, add_neg_cancel, zero_add] at this
    have hle2 : ofRat q ≤ r - ofRat ε := by
      have := add_le_add_right hle (-ofRat ε)
      rwa [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at this
    exact (lt_iff_not_le.mp hq1) hle2
  | inr hneg =>
    have hpos : 0 ≤ -(r - ofRat q) := by
      have := neg_le_neg hneg; rwa [neg_zero] at this
    rw [← abs_neg, abs_of_nonneg hpos] at hge
    have h1 : -(r - ofRat q) = ofRat q - r := by
      rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
    rw [h1] at hge
    have hle : r + ofRat ε ≤ ofRat q := by
      have := add_le_add_left hge r
      rwa [sub_eq_add_neg, add_comm (ofRat q), ← add_assoc, add_neg_cancel, zero_add] at this
    exact (lt_iff_not_le.mp hq2) hle

theorem cauchy_complete {x : Nat → RealR} (hx : IsCauchyR x) : ∃ L : RealR, Tendsto x L := by
  have hex : ∀ n : Nat, ∃ q : RatQ, abs (x n - ofRat q) < ofRat (RatQ.inv (RatQ.ofNat (n + 1))) :=
    fun n => rat_approx (x n) (RatQ.inv_pos (RatQ.ofNat_pos (by omega)))
  let q : Nat → RatQ := fun n => Classical.choose (hex n)
  have hq : ∀ n : Nat, abs (x n - ofRat (q n)) < ofRat (RatQ.inv (RatQ.ofNat (n + 1))) :=
    fun n => Classical.choose_spec (hex n)
  have hqc : ∀ ε : RatQ, 0 < ε → ∃ N : Nat, ∀ m n : Nat,
      N ≤ m → N ≤ n → RatQ.abs (q m - q n) < ε := by
    intro ε hε
    have hε3 : 0 < ε * RatQ.inv (RatQ.ofNat 4) :=
      RatQ.mul_pos hε (RatQ.inv_pos (RatQ.ofNat_pos (by omega)))
    obtain ⟨N1, hN1⟩ := RatQ.inv_ofNat_lt hε3
    obtain ⟨N2, hN2⟩ := hx (ofRat (ε * RatQ.inv (RatQ.ofNat 2))) (ofRat_lt (RatQ.half_pos hε))
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have htm : abs (ofRat (q m) - x m) < ofRat (ε * RatQ.inv (RatQ.ofNat 4)) := by
      rw [abs_sub_comm]
      have hle := RatQ.inv_le_inv (RatQ.ofNat_pos (n := N1 + 1) (by omega)) (RatQ.ofNat_le (by omega : N1 + 1 ≤ m + 1))
      exact lt_trans (hq m) (ofRat_lt (RatQ.lt_of_le_of_lt hle hN1))
    have htn : abs (x n - ofRat (q n)) < ofRat (ε * RatQ.inv (RatQ.ofNat 4)) := by
      have hle := RatQ.inv_le_inv (RatQ.ofNat_pos (n := N1 + 1) (by omega)) (RatQ.ofNat_le (by omega : N1 + 1 ≤ n + 1))
      exact lt_trans (hq n) (ofRat_lt (RatQ.lt_of_le_of_lt hle hN1))
    have htot : abs (ofRat (q m) - ofRat (q n)) < ofRat ε := by
      have htri1 := abs_sub_triangle (ofRat (q m)) (x m) (ofRat (q n))
      have htri2 := abs_sub_triangle (x m) (x n) (ofRat (q n))
      have hsum1 := add_lt_add htm (add_lt_add (hN2 m n hm2 hn2) htn)
      rw [← ofRat_add, ← ofRat_add, RatQ.add_comm (ε * RatQ.inv (RatQ.ofNat 2)),
          ← RatQ.add_assoc, RatQ.quarter_add_quarter, RatQ.half_add_half] at hsum1
      exact lt_of_le_of_lt (le_trans htri1 (add_le_add_left htri2 _)) hsum1
    rw [← ofRat_sub, ← ofRat_abs] at htot
    rw [RatQ.lt_iff_not_le]
    intro hle; exact (lt_iff_not_le.mp htot) (ofRat_le hle)
  let L : RealR := Quotient.mk CauchySeq.setoid ⟨q, hqc⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨δ, hδ0, hδε⟩ := rat_between hε
  have hδp : 0 < δ := by
    rw [RatQ.lt_iff_not_le]; intro hle; exact (lt_iff_not_le.mp hδ0) (ofRat_le hle)
  have hδ4 : 0 < δ * RatQ.inv (RatQ.ofNat 4) :=
    RatQ.mul_pos hδp (RatQ.inv_pos (RatQ.ofNat_pos (by omega)))
  obtain ⟨N1, hN1⟩ := RatQ.inv_ofNat_lt hδ4
  obtain ⟨N2, hN2⟩ := hqc _ hδ4
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have h1 : abs (x n - ofRat (q n)) < ofRat (δ * RatQ.inv (RatQ.ofNat 4)) := by
    have hle := RatQ.inv_le_inv (RatQ.ofNat_pos (n := N1 + 1) (by omega)) (RatQ.ofNat_le (by omega : N1 + 1 ≤ n + 1))
    exact lt_trans (hq n) (ofRat_lt (RatQ.lt_of_le_of_lt hle hN1))
  have h2 : abs (ofRat (q n) - L) ≤ ofRat (δ * RatQ.inv (RatQ.ofNat 4)) := fun η hη => by
    refine ⟨N2, fun m hm => ?_⟩
    change RatQ.abs (q n - q m) ≤ δ * RatQ.inv (RatQ.ofNat 4) + η
    exact RatQ.le_trans (hN2 n m hn2 hm).1
      (by have := RatQ.add_le_add_left hη.1 (δ * RatQ.inv (RatQ.ofNat 4)); rwa [RatQ.add_zero] at this)
  have h3 : abs (x n - L) < ofRat (δ * RatQ.inv (RatQ.ofNat 2)) := by
    have htri := abs_sub_triangle (x n) (ofRat (q n)) L
    have hsum := lt_of_le_of_lt (add_le_add_left h2 _) (add_lt_add_right h1 _)
    rw [← ofRat_add, RatQ.quarter_add_quarter] at hsum
    exact lt_of_le_of_lt htri hsum
  have h4 : ofRat (δ * RatQ.inv (RatQ.ofNat 2)) < ofRat δ := by
    apply ofRat_lt
    have := RatQ.add_lt_add_left (RatQ.half_pos hδp) (δ * RatQ.inv (RatQ.ofNat 2))
    rwa [RatQ.add_zero, RatQ.half_add_half] at this
  exact lt_trans h3 (lt_trans h4 hδε)

theorem tendsto_unique {x : Nat → RealR} {L1 L2 : RealR}
    (h1 : Tendsto x L1) (h2 : Tendsto x L2) : L1 = L2 := by
  exact Classical.byContradiction fun hne => by
    have hpos : 0 < abs (L1 - L2) := by
      refine ⟨abs_nonneg _, fun h0 => hne ?_⟩
      have hle : abs (L1 - L2) ≤ 0 := h0 ▸ le_refl 0
      obtain ⟨hl, hr⟩ := abs_le.mp hle
      rw [neg_zero] at hl
      have hsub : L1 - L2 = 0 := le_antisymm hr hl
      have := congrArg (· + L2) hsub
      rwa [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
    obtain ⟨N1, hN1⟩ := h1 _ (half_pos hpos)
    obtain ⟨N2, hN2⟩ := h2 _ (half_pos hpos)
    let n := max N1 N2
    have hlt1 := hN1 n (Nat.le_max_left _ _)
    have hlt2 := hN2 n (Nat.le_max_right _ _)
    rw [abs_sub_comm (x n) L1] at hlt1
    have hsum := add_lt_add hlt1 hlt2
    rw [half_add_half] at hsum
    exact (lt_of_le_of_lt (abs_sub_triangle L1 (x n) L2) hsum).2 rfl

theorem tendsto_le {x : Nat → RealR} {L c : RealR}
    (hx : Tendsto x L) (hle : ∀ n, x n ≤ c) : L ≤ c := by
  exact Classical.byContradiction fun hnot => by
    have hgt : c < L := lt_iff_not_le.mpr hnot
    have hpos : 0 < L - c := by
      have := add_lt_add_right hgt (-c); rwa [add_neg_cancel] at this
    obtain ⟨N, hN⟩ := hx _ hpos
    have h1 := hN N (Nat.le_refl N)
    rw [abs_sub_comm] at h1
    have h2 : L - x N < L - c := lt_of_le_of_lt (le_abs_self _) h1
    have h3 : L - c ≤ L - x N := by
      have := add_le_add_left (neg_le_neg (hle N)) L
      rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact (lt_of_le_of_lt h3 h2).2 rfl

theorem ge_of_tendsto {x : Nat → RealR} {L c : RealR}
    (hx : Tendsto x L) (hge : ∀ n, c ≤ x n) : c ≤ L := by
  have hneg : Tendsto (fun n => -x n) (-L) := fun ε hε => by
    obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨N, fun n hn => ?_⟩
    have heq : -x n - -L = -(x n - L) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [heq, abs_neg]; exact hN n hn
  have := tendsto_le hneg (fun n => neg_le_neg (hge n))
  have := neg_le_neg this
  rwa [neg_neg, neg_neg] at this

def ContinuousAt (g : RealR → RealR) (c : RealR) : Prop :=
  ∀ ε : RealR, 0 < ε → ∃ δ : RealR, 0 < δ ∧ ∀ x : RealR, abs (x - c) < δ → abs (g x - g c) < ε

def Continuous (g : RealR → RealR) : Prop := ∀ c : RealR, ContinuousAt g c

theorem continuous_tendsto {g : RealR → RealR} {x : Nat → RealR} {c : RealR}
    (hg : ContinuousAt g c) (hx : Tendsto x c) : Tendsto (fun n => g (x n)) (g c) :=
  fun ε hε => by
    obtain ⟨δ, hδ, hgc⟩ := hg ε hε
    obtain ⟨N, hN⟩ := hx δ hδ
    exact ⟨N, fun n hn => hgc (x n) (hN n hn)⟩

/-! ### Powers of `RealR` and Intermediate Value Theorem -/

def pow (a : RealR) : Nat → RealR
  | 0 => 1
  | n + 1 => pow a n * a

theorem pow_nonneg {a : RealR} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ pow a n
  | 0 => zero_lt_one.1
  | n + 1 => mul_nonneg (pow_nonneg ha n) ha

theorem pow_pos {a : RealR} (ha : 0 < a) : ∀ n : Nat, 0 < pow a n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (pow_pos ha n) ha

theorem pow_add (a : RealR) (m : Nat) : ∀ n : Nat, pow a (m + n) = pow a m * pow a n
  | 0 => by simp [pow, mul_one]
  | n + 1 => by
    rw [Nat.add_succ, pow, pow_add a m n, pow, mul_assoc]

theorem half_pow_tendsto_zero (C : RealR) (hC : 0 ≤ C) :
    Tendsto (fun n => C * pow (ofRat (RatQ.inv (RatQ.ofNat 2))) n) 0 := by
  intro ε hε
  obtain ⟨M, hM⟩ := archimedean (C * inv ε)
  refine ⟨M + 1, fun n hn => ?_⟩
  have h2pow : ∀ k : Nat, ofNat k ≤ pow (ofNat 2) k := by
    intro k
    induction k with
    | zero => exact zero_lt_one.1
    | succ k ih =>
      rw [pow, ofNat_add k 1]
      have h1 : ofNat 1 ≤ pow (ofNat 2) k := by
        cases k with
        | zero => exact le_refl 1
        | succ k' =>
          exact le_trans (ofNat_le (by omega : 1 ≤ k' + 1)) ih
      have h2eq : (ofNat 2 : RealR) = 1 + 1 := ofNat_add 1 1
      calc ofNat k + ofNat 1 ≤ pow (ofNat 2) k + pow (ofNat 2) k := add_le_add ih h1
        _ = pow (ofNat 2) k * (1 + 1) := by rw [mul_add, mul_one]
        _ = pow (ofNat 2) k * ofNat 2 := by rw [h2eq]
  have hprod : ∀ m : Nat, pow (ofRat (RatQ.inv (RatQ.ofNat 2))) m * pow (ofNat 2) m = 1 := by
    intro m
    induction m with
    | zero => exact mul_one 1
    | succ k ih =>
      rw [pow, pow]
      have h2inv : ofRat (RatQ.inv (RatQ.ofNat 2)) * ofNat 2 = 1 := by
        unfold ofNat; rw [← ofRat_mul, RatQ.inv_mul_cancel (fun h => (RatQ.ofNat_pos (n := 2) (by omega)).2 h.symm)]
        rfl
      calc pow (ofRat (RatQ.inv (RatQ.ofNat 2))) k * ofRat (RatQ.inv (RatQ.ofNat 2)) *
             (pow (ofNat 2) k * ofNat 2)
          = (pow (ofRat (RatQ.inv (RatQ.ofNat 2))) k * pow (ofNat 2) k) *
             (ofRat (RatQ.inv (RatQ.ofNat 2)) * ofNat 2) := by
            rw [mul_assoc, mul_assoc, mul_comm (ofRat (RatQ.inv (RatQ.ofNat 2))),
                mul_assoc (pow (ofNat 2) k), mul_comm (ofNat 2), ← mul_assoc]
        _ = 1 * 1 := by rw [ih, h2inv]
        _ = 1 := mul_one 1
  have hpos_half : 0 ≤ C * pow (ofRat (RatQ.inv (RatQ.ofNat 2))) n :=
    mul_nonneg hC (pow_nonneg (ofRat_le (RatQ.inv_pos (RatQ.ofNat_pos (by omega))).1) n)
  rw [sub_eq_add_neg, neg_zero, add_zero, abs_of_nonneg hpos_half]
  have hltM : C * inv ε < pow (ofNat 2) n :=
    lt_of_lt_of_le (lt_of_lt_of_le hM (ofNat_le (by omega : M ≤ n))) (h2pow n)
  have h1 := mul_lt_mul_of_pos_right hltM hε
  rw [mul_assoc, inv_mul_cancel (fun h => hε.2 h.symm), mul_one] at h1
  have hhp : 0 < pow (ofRat (RatQ.inv (RatQ.ofNat 2))) n :=
    pow_pos (ofRat_lt (RatQ.inv_pos (RatQ.ofNat_pos (by omega)))) n
  have h2 := mul_lt_mul_of_pos_right h1 hhp
  rw [mul_comm (pow (ofNat 2) n) ε, mul_assoc, mul_comm (pow (ofNat 2) n), hprod n, mul_one] at h2
  exact h2

theorem ivt {g : RealR → RealR} (hg : Continuous g) {a b : RealR}
    (hab : a ≤ b) (ha : 0 ≤ g a) (hb : g b ≤ 0) :
    ∃ c : RealR, a ≤ c ∧ c ≤ b ∧ g c = 0 := by
  open Classical in
  let half := ofRat (RatQ.inv (RatQ.ofNat 2))
  let step : RealR × RealR → RealR × RealR := fun p =>
    let mid := (p.1 + p.2) * half
    if 0 ≤ g mid then (mid, p.2) else (p.1, mid)
  let bisect : Nat → RealR × RealR := Nat.rec (a, b) (fun _ p => step p)
  have hbis0 : bisect 0 = (a, b) := rfl
  have hbisS : ∀ n, bisect (n + 1) = step (bisect n) := fun _ => rfl
  have hinv : ∀ n : Nat,
      a ≤ (bisect n).1 ∧ (bisect n).1 ≤ (bisect n).2 ∧ (bisect n).2 ≤ b ∧
      0 ≤ g (bisect n).1 ∧ g (bisect n).2 ≤ 0 ∧
      (bisect n).2 - (bisect n).1 = (b - a) * pow half n := by
    intro n
    induction n with
    | zero =>
      refine ⟨le_refl a, hab, le_refl b, ha, hb, ?_⟩
      simp [hbis0, pow, mul_one]
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4, h5, hlen⟩ := ih
      rw [hbisS]
      dsimp only [step]
      let lo := (bisect n).1
      let hi := (bisect n).2
      let mid := (lo + hi) * half
      have hhalf_pos : (0 : RealR) ≤ half :=
        ofRat_le (RatQ.inv_pos (RatQ.ofNat_pos (n := 2) (by omega))).1
      have hlo_mid : lo ≤ mid := by
        have := mul_le_mul_of_nonneg_right (add_le_add_left h2 lo) hhalf_pos
        rwa [add_mul, half_add_half] at this
      have hmid_hi : mid ≤ hi := by
        have := mul_le_mul_of_nonneg_right (add_le_add_right h2 hi) hhalf_pos
        rw [add_mul hi hi half, half_add_half] at this
        exact this
      have hdiff1 : hi - mid = (hi - lo) * half := by
        have hhi : hi = hi * half + hi * half := (half_add_half hi).symm
        calc hi - (lo + hi) * half
            = (hi * half + hi * half) + -(lo * half + hi * half) := by
              rw [sub_eq_add_neg, add_mul]; conv => lhs; arg 1; rw [hhi]
          _ = hi * half + -lo * half := by
              rw [neg_add, add_comm (-(lo * half)), ← add_assoc, add_assoc (hi * half) (hi * half),
                  add_neg_cancel, add_zero, ← neg_mul]
          _ = (hi - lo) * half := by rw [← add_mul, ← sub_eq_add_neg]
      have hdiff2 : mid - lo = (hi - lo) * half := by
        have hlo : lo = lo * half + lo * half := (half_add_half lo).symm
        calc (lo + hi) * half - lo
            = (lo * half + hi * half) + -(lo * half + lo * half) := by
              rw [sub_eq_add_neg, add_mul]; conv => lhs; arg 2; arg 1; rw [hlo]
          _ = hi * half + -lo * half := by
              rw [neg_add, add_comm (lo * half) (hi * half), add_assoc,
                  ← add_assoc (lo * half), add_neg_cancel, zero_add, ← neg_mul]
          _ = (hi - lo) * half := by rw [← add_mul, ← sub_eq_add_neg]
      by_cases hgm : 0 ≤ g mid
      · have hite : (if 0 ≤ g (((bisect n).1 + (bisect n).2) * half) then
            (((bisect n).1 + (bisect n).2) * half, (bisect n).2)
            else ((bisect n).1, ((bisect n).1 + (bisect n).2) * half)) = (mid, hi) := by
          split
          · rfl
          · exact absurd hgm (by assumption)
        change a ≤ (if 0 ≤ g (((bisect n).1 + (bisect n).2) * half) then
            (((bisect n).1 + (bisect n).2) * half, (bisect n).2)
            else ((bisect n).1, ((bisect n).1 + (bisect n).2) * half)).1 ∧ _
        rw [hite]
        refine ⟨le_trans h1 hlo_mid, hmid_hi, h3, hgm, h5, ?_⟩
        rw [hdiff1, hlen, pow, mul_assoc]
      · have hite : (if 0 ≤ g (((bisect n).1 + (bisect n).2) * half) then
            (((bisect n).1 + (bisect n).2) * half, (bisect n).2)
            else ((bisect n).1, ((bisect n).1 + (bisect n).2) * half)) = (lo, mid) := by
          split
          · exact absurd (by assumption) hgm
          · rfl
        change a ≤ (if 0 ≤ g (((bisect n).1 + (bisect n).2) * half) then
            (((bisect n).1 + (bisect n).2) * half, (bisect n).2)
            else ((bisect n).1, ((bisect n).1 + (bisect n).2) * half)).1 ∧ _
        rw [hite]
        have hgm' : g mid ≤ 0 := (lt_iff_not_le.mpr hgm).1
        refine ⟨h1, hlo_mid, le_trans hmid_hi h3, h4, hgm', ?_⟩
        rw [hdiff2, hlen, pow, mul_assoc]
  have hmono_lo : ∀ m n : Nat, m ≤ n → (bisect m).1 ≤ (bisect n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact le_refl _
    | @step k _ ih =>
      refine le_trans ih ?_
      rw [hbisS]; dsimp only [step]
      have h2 := (hinv k).2.1
      have hlo_mid : (bisect k).1 ≤ ((bisect k).1 + (bisect k).2) * half := by
        have := mul_le_mul_of_nonneg_right (add_le_add_left h2 (bisect k).1)
          (ofRat_le (RatQ.inv_pos (RatQ.ofNat_pos (n := 2) (by omega))).1)
        rw [add_mul (bisect k).1 (bisect k).1 half, half_add_half] at this
        exact this
      split
      · exact hlo_mid
      · exact le_refl _
  have hanti_hi : ∀ m n : Nat, m ≤ n → (bisect n).2 ≤ (bisect m).2 := by
    intro m n hmn
    induction hmn with
    | refl => exact le_refl _
    | @step k _ ih =>
      refine le_trans ?_ ih
      rw [hbisS]; dsimp only [step]
      have h2 := (hinv k).2.1
      have hmid_hi : ((bisect k).1 + (bisect k).2) * half ≤ (bisect k).2 := by
        have := mul_le_mul_of_nonneg_right (add_le_add_right h2 (bisect k).2)
          (ofRat_le (RatQ.inv_pos (RatQ.ofNat_pos (n := 2) (by omega))).1)
        rw [add_mul (bisect k).2 (bisect k).2 half, half_add_half] at this
        exact this
      split
      · exact le_refl _
      · exact hmid_hi
  have hba : 0 ≤ b - a := by
    have := add_le_add_right hab (-a); rwa [add_neg_cancel] at this
  have hlen0 := half_pow_tendsto_zero (b - a) hba
  have hcauchy_lo : IsCauchyR (fun n => (bisect n).1) := fun ε hε => by
    obtain ⟨N, hN⟩ := hlen0 ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hbound : ∀ k l : Nat, N ≤ k → k ≤ l → abs ((bisect l).1 - (bisect k).1) < ε := by
      intro k l hk hkl
      have h0 : 0 ≤ (bisect l).1 - (bisect k).1 := by
        have := add_le_add_right (hmono_lo k l hkl) (-(bisect k).1)
        rwa [add_neg_cancel] at this
      rw [abs_of_nonneg h0]
      have hle : (bisect l).1 - (bisect k).1 ≤ (bisect k).2 - (bisect k).1 :=
        add_le_add_right (le_trans (hinv l).2.1 (hanti_hi k l hkl)) _
      rw [(hinv k).2.2.2.2.2] at hle
      have hlt := hN k hk
      rw [sub_eq_add_neg, neg_zero, add_zero,
          abs_of_nonneg (mul_nonneg hba (pow_nonneg (ofRat_le (RatQ.inv_pos (RatQ.ofNat_pos (by omega))).1) k))] at hlt
      exact lt_of_le_of_lt hle hlt
    cases Nat.le_total m n with
    | inl hmn => rw [abs_sub_comm]; exact hbound m n hm hmn
    | inr hnm => exact hbound n m hn hnm
  obtain ⟨c, hc_lo⟩ := cauchy_complete hcauchy_lo
  have hc_hi : Tendsto (fun n => (bisect n).2) c := fun ε hε => by
    obtain ⟨N1, hN1⟩ := hc_lo _ (half_pos hε)
    obtain ⟨N2, hN2⟩ := hlen0 _ (half_pos hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    dsimp only at h2
    rw [sub_eq_add_neg, neg_zero, add_zero, ← (hinv n).2.2.2.2.2] at h2
    have hsum := add_lt_add h2 h1
    rw [half_add_half] at hsum
    exact lt_of_le_of_lt (abs_sub_triangle (bisect n).2 (bisect n).1 c) hsum
  have hac : a ≤ c := ge_of_tendsto hc_lo (fun n => (hinv n).1)
  have hcb : c ≤ b := tendsto_le hc_hi (fun n => (hinv n).2.2.1)
  have hgc_ge : 0 ≤ g c := ge_of_tendsto (continuous_tendsto (hg c) hc_lo) (fun n => (hinv n).2.2.2.1)
  have hgc_le : g c ≤ 0 := tendsto_le (continuous_tendsto (hg c) hc_hi) (fun n => (hinv n).2.2.2.2.1)
  exact ⟨c, hac, hcb, le_antisymm hgc_le hgc_ge⟩

end RealR

/-! ## Section 3: Complex Numbers `Cplx` and Complex Exponential `cexp` -/

structure Cplx where
  re : RealR
  im : RealR

namespace Cplx

def ofReal (x : RealR) : Cplx := ⟨x, 0⟩
def ofNat (n : Nat) : Cplx := ofReal (RealR.ofNat n)
def ofRat (q : RatQ) : Cplx := ofReal (RealR.ofRat q)

instance : Zero Cplx := ⟨⟨0, 0⟩⟩
instance : One Cplx := ⟨⟨1, 0⟩⟩
instance (n : Nat) : OfNat Cplx n := ⟨ofNat n⟩

def add (a b : Cplx) : Cplx := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : Cplx) : Cplx := ⟨-a.re, -a.im⟩
def mul (a b : Cplx) : Cplx := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Add Cplx := ⟨add⟩
instance : Neg Cplx := ⟨neg⟩
instance : Sub Cplx := ⟨fun a b => add a (neg b)⟩
instance : Mul Cplx := ⟨mul⟩

def pow (z : Cplx) : Nat → Cplx
  | 0 => 1
  | n + 1 => pow z n * z

def norm1 (z : Cplx) : RealR := RealR.abs z.re + RealR.abs z.im
def normSq (z : Cplx) : RealR := z.re * z.re + z.im * z.im

theorem ext {a b : Cplx} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp only at h1 h2; rw [h1, h2]

theorem add_comm (a b : Cplx) : a + b = b + a :=
  ext (RealR.add_comm _ _) (RealR.add_comm _ _)

theorem add_assoc (a b c : Cplx) : a + b + c = a + (b + c) :=
  ext (RealR.add_assoc _ _ _) (RealR.add_assoc _ _ _)

theorem zero_add (a : Cplx) : 0 + a = a :=
  ext (RealR.zero_add _) (RealR.zero_add _)

theorem add_zero (a : Cplx) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Cplx) : a + -a = 0 :=
  ext (RealR.add_neg_cancel _) (RealR.add_neg_cancel _)

theorem neg_add_cancel (a : Cplx) : -a + a = 0 := by rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Cplx) : a - b = a + -b := rfl
theorem sub_self (a : Cplx) : a - a = 0 := add_neg_cancel a

theorem mul_comm (a b : Cplx) : a * b = b * a :=
  ext (by change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
          rw [RealR.mul_comm a.re b.re, RealR.mul_comm a.im b.im])
      (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
          rw [RealR.mul_comm a.re b.im, RealR.mul_comm a.im b.re, RealR.add_comm])

theorem one_mul (a : Cplx) : 1 * a = a :=
  ext (by change 1 * a.re - 0 * a.im = a.re
          rw [RealR.one_mul, RealR.zero_mul, RealR.sub_eq_add_neg, RealR.neg_zero, RealR.add_zero])
      (by change 1 * a.im + 0 * a.re = a.im
          rw [RealR.one_mul, RealR.zero_mul, RealR.add_zero])

theorem mul_one (a : Cplx) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Cplx) : 0 * a = 0 :=
  ext (by change 0 * a.re - 0 * a.im = 0
          rw [RealR.zero_mul, RealR.zero_mul, RealR.sub_self])
      (by change 0 * a.im + 0 * a.re = 0
          rw [RealR.zero_mul, RealR.zero_mul, RealR.add_zero])

theorem mul_zero (a : Cplx) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem mul_add (a b c : Cplx) : a * (b + c) = a * b + a * c := by
  apply ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
           (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    rw [RealR.mul_add, RealR.mul_add, RealR.sub_eq_add_neg, RealR.sub_eq_add_neg,
        RealR.sub_eq_add_neg, RealR.neg_add, RealR.add_assoc, RealR.add_assoc,
        RealR.add_comm (a.re * c.re), RealR.add_assoc, RealR.add_comm (-(a.im * c.im))]
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
           (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    rw [RealR.mul_add, RealR.mul_add, RealR.add_assoc, RealR.add_assoc,
        RealR.add_comm (a.re * c.im), RealR.add_assoc, RealR.add_comm (a.im * c.re)]

theorem add_mul (a b c : Cplx) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : Cplx) : a * b * c = a * (b * c) := by
  apply ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    rw [RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.sub_eq_add_neg,
        RealR.add_mul, RealR.add_mul, RealR.mul_add, RealR.mul_add,
        RealR.neg_mul, RealR.mul_neg, RealR.neg_add, RealR.neg_add,
        RealR.mul_assoc, RealR.mul_assoc, RealR.mul_assoc, RealR.mul_assoc]
    rw [RealR.add_assoc, RealR.add_assoc,
        RealR.add_comm (-(a.im * (b.im * c.re))), RealR.add_assoc]
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    rw [RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.add_mul, RealR.add_mul,
        RealR.mul_add, RealR.mul_add, RealR.neg_mul, RealR.mul_neg,
        RealR.mul_assoc, RealR.mul_assoc, RealR.mul_assoc, RealR.mul_assoc]
    rw [RealR.add_assoc, RealR.add_assoc, RealR.add_comm (-(a.im * (b.im * c.im))),
        RealR.add_assoc, RealR.add_comm (a.im * (b.re * c.re)),
        ← RealR.add_assoc (a.re * (b.im * c.re))]

theorem neg_mul (a b : Cplx) : (-a) * b = -(a * b) := by
  apply ext
  · change (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
    rw [RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.neg_mul, RealR.neg_mul,
        RealR.neg_add, RealR.neg_neg]
  · change (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
    rw [RealR.neg_mul, RealR.neg_mul, RealR.neg_add]

theorem mul_neg (a b : Cplx) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_add (a b : Cplx) : -(a + b) = -a + -b :=
  ext (RealR.neg_add _ _) (RealR.neg_add _ _)

theorem neg_neg (a : Cplx) : -(-a) = a :=
  ext (RealR.neg_neg _) (RealR.neg_neg _)

theorem ofReal_add (x y : RealR) : ofReal (x + y) = ofReal x + ofReal y :=
  ext rfl (RealR.add_zero 0).symm

theorem ofReal_neg (x : RealR) : ofReal (-x) = -ofReal x :=
  ext rfl RealR.neg_zero.symm

theorem ofReal_sub (x y : RealR) : ofReal (x - y) = ofReal x - ofReal y := by
  rw [RealR.sub_eq_add_neg, ofReal_add, ofReal_neg]; rfl

theorem ofReal_mul (x y : RealR) : ofReal (x * y) = ofReal x * ofReal y :=
  ext (by change x * y = x * y - 0 * 0
          rw [RealR.zero_mul, RealR.sub_eq_add_neg, RealR.neg_zero, RealR.add_zero])
      (by change 0 = x * 0 + 0 * y
          rw [RealR.mul_zero, RealR.zero_mul, RealR.add_zero])

theorem ofReal_pow (x : RealR) : ∀ n : Nat, ofReal (RealR.pow x n) = pow (ofReal x) n
  | 0 => rfl
  | n + 1 => by rw [RealR.pow, pow, ofReal_mul, ofReal_pow x n]

theorem norm1_nonneg (z : Cplx) : 0 ≤ norm1 z := by
  have := RealR.add_le_add (RealR.abs_nonneg z.re) (RealR.abs_nonneg z.im)
  rwa [RealR.add_zero] at this

theorem norm1_zero : norm1 0 = 0 := by
  unfold norm1
  change RealR.abs 0 + RealR.abs 0 = 0
  rw [RealR.abs_of_nonneg (RealR.le_refl 0), RealR.add_zero]

theorem norm1_ofReal (x : RealR) : norm1 (ofReal x) = RealR.abs x := by
  unfold norm1 ofReal
  change RealR.abs x + RealR.abs 0 = RealR.abs x
  rw [RealR.abs_of_nonneg (RealR.le_refl 0), RealR.add_zero]

theorem norm1_add (a b : Cplx) : norm1 (a + b) ≤ norm1 a + norm1 b := by
  unfold norm1
  change RealR.abs (a.re + b.re) + RealR.abs (a.im + b.im) ≤
         (RealR.abs a.re + RealR.abs a.im) + (RealR.abs b.re + RealR.abs b.im)
  have h1 := RealR.add_le_add (RealR.abs_add a.re b.re) (RealR.abs_add a.im b.im)
  have h2 : (RealR.abs a.re + RealR.abs b.re) + (RealR.abs a.im + RealR.abs b.im) =
            (RealR.abs a.re + RealR.abs a.im) + (RealR.abs b.re + RealR.abs b.im) := by
    rw [RealR.add_assoc, RealR.add_assoc, RealR.add_comm (RealR.abs b.re),
        RealR.add_assoc, RealR.add_comm (RealR.abs b.im)]
  rwa [h2] at h1

theorem norm1_neg (a : Cplx) : norm1 (-a) = norm1 a := by
  unfold norm1; change RealR.abs (-a.re) + RealR.abs (-a.im) = RealR.abs a.re + RealR.abs a.im
  rw [RealR.abs_neg, RealR.abs_neg]

theorem norm1_mul (a b : Cplx) : norm1 (a * b) ≤ norm1 a * norm1 b := by
  unfold norm1
  change RealR.abs (a.re * b.re - a.im * b.im) + RealR.abs (a.re * b.im + a.im * b.re) ≤
         (RealR.abs a.re + RealR.abs a.im) * (RealR.abs b.re + RealR.abs b.im)
  have h1 : RealR.abs (a.re * b.re - a.im * b.im) ≤
            RealR.abs a.re * RealR.abs b.re + RealR.abs a.im * RealR.abs b.im := by
    rw [RealR.sub_eq_add_neg]
    have := RealR.abs_add (a.re * b.re) (-(a.im * b.im))
    rwa [RealR.abs_neg, RealR.abs_mul, RealR.abs_mul] at this
  have h2 : RealR.abs (a.re * b.im + a.im * b.re) ≤
            RealR.abs a.re * RealR.abs b.im + RealR.abs a.im * RealR.abs b.re := by
    have := RealR.abs_add (a.re * b.im) (a.im * b.re)
    rwa [RealR.abs_mul, RealR.abs_mul] at this
  have hsum := RealR.add_le_add h1 h2
  have hexp : (RealR.abs a.re * RealR.abs b.re + RealR.abs a.im * RealR.abs b.im) +
              (RealR.abs a.re * RealR.abs b.im + RealR.abs a.im * RealR.abs b.re) =
              (RealR.abs a.re + RealR.abs a.im) * (RealR.abs b.re + RealR.abs b.im) := by
    rw [RealR.add_mul, RealR.mul_add, RealR.mul_add, RealR.add_assoc, RealR.add_assoc,
        RealR.add_comm (RealR.abs a.im * RealR.abs b.im), RealR.add_assoc,
        RealR.add_comm (RealR.abs a.im * RealR.abs b.re), ← RealR.add_assoc (RealR.abs a.re * RealR.abs b.im)]
  rwa [hexp] at hsum

theorem norm1_pow (z : Cplx) : ∀ n : Nat, norm1 (pow z n) ≤ RealR.pow (norm1 z) n
  | 0 => by
    change norm1 1 ≤ 1
    rw [show (1 : Cplx) = ofReal 1 from rfl, norm1_ofReal, RealR.abs_of_nonneg RealR.zero_lt_one.1]
    exact RealR.le_refl 1
  | n + 1 => by
    rw [pow, RealR.pow]
    exact RealR.le_trans (norm1_mul _ _)
      (RealR.mul_le_mul_of_nonneg_right (norm1_pow z n) (norm1_nonneg z))

theorem abs_re_le_norm1 (z : Cplx) : RealR.abs z.re ≤ norm1 z := by
  unfold norm1
  have := RealR.add_le_add_left (RealR.abs_nonneg z.im) (RealR.abs z.re)
  rwa [RealR.add_zero] at this

theorem abs_im_le_norm1 (z : Cplx) : RealR.abs z.im ≤ norm1 z := by
  unfold norm1
  have := RealR.add_le_add_right (RealR.abs_nonneg z.re) (RealR.abs z.im)
  rwa [RealR.zero_add] at this

theorem sq_nonneg (x : RealR) : 0 ≤ x * x := by
  cases RealR.le_total 0 x with
  | inl h => exact RealR.mul_nonneg h h
  | inr h =>
    have hnx : 0 ≤ -x := by have := RealR.neg_le_neg h; rwa [RealR.neg_zero] at this
    have := RealR.mul_nonneg hnx hnx
    rwa [RealR.neg_mul, RealR.mul_neg, RealR.neg_neg] at this

theorem normSq_nonneg (z : Cplx) : 0 ≤ normSq z := by
  have := RealR.add_le_add (sq_nonneg z.re) (sq_nonneg z.im)
  rwa [RealR.add_zero] at this

theorem normSq_le_norm1_sq (z : Cplx) : normSq z ≤ norm1 z * norm1 z := by
  unfold normSq norm1
  have ha : z.re * z.re = RealR.abs z.re * RealR.abs z.re := by
    rw [← RealR.abs_mul, RealR.abs_of_nonneg (sq_nonneg z.re)]
  have hb : z.im * z.im = RealR.abs z.im * RealR.abs z.im := by
    rw [← RealR.abs_mul, RealR.abs_of_nonneg (sq_nonneg z.im)]
  rw [ha, hb, RealR.add_mul, RealR.mul_add, RealR.mul_add]
  have hcross : 0 ≤ RealR.abs z.re * RealR.abs z.im + RealR.abs z.im * RealR.abs z.re := by
    have h1 := RealR.mul_nonneg (RealR.abs_nonneg z.re) (RealR.abs_nonneg z.im)
    have h2 := RealR.mul_nonneg (RealR.abs_nonneg z.im) (RealR.abs_nonneg z.re)
    have := RealR.add_le_add h1 h2; rwa [RealR.add_zero] at this
  have h1 := RealR.add_le_add_left hcross (RealR.abs z.re * RealR.abs z.re + RealR.abs z.im * RealR.abs z.im)
  rw [RealR.add_zero] at h1
  have heq : RealR.abs z.re * RealR.abs z.re + RealR.abs z.im * RealR.abs z.im +
             (RealR.abs z.re * RealR.abs z.im + RealR.abs z.im * RealR.abs z.re) =
             (RealR.abs z.re * RealR.abs z.re + RealR.abs z.re * RealR.abs z.im) +
             (RealR.abs z.im * RealR.abs z.re + RealR.abs z.im * RealR.abs z.im) := by
    rw [RealR.add_assoc, RealR.add_assoc, RealR.add_comm (RealR.abs z.im * RealR.abs z.im),
        RealR.add_assoc]
  rwa [heq] at h1

theorem norm1_sq_le_two_normSq (z : Cplx) : norm1 z * norm1 z ≤ RealR.ofNat 2 * normSq z := by
  unfold norm1 normSq
  have ha : RealR.abs z.re * RealR.abs z.re = z.re * z.re := by
    rw [← RealR.abs_mul, RealR.abs_of_nonneg (sq_nonneg z.re)]
  have hb : RealR.abs z.im * RealR.abs z.im = z.im * z.im := by
    rw [← RealR.abs_mul, RealR.abs_of_nonneg (sq_nonneg z.im)]
  have hsq : 0 ≤ (RealR.abs z.re - RealR.abs z.im) * (RealR.abs z.re - RealR.abs z.im) :=
    sq_nonneg _
  have h2eq : (RealR.ofNat 2 : RealR) = 1 + 1 := RealR.ofNat_add 1 1
  rw [RealR.add_mul, RealR.mul_add, RealR.mul_add, ha, hb, h2eq, RealR.add_mul, RealR.one_mul]
  have h2ab : RealR.abs z.re * RealR.abs z.im + RealR.abs z.im * RealR.abs z.re ≤
              z.re * z.re + z.im * z.im := by
    have hexp : (RealR.abs z.re - RealR.abs z.im) * (RealR.abs z.re - RealR.abs z.im) =
                (z.re * z.re + z.im * z.im) - (RealR.abs z.re * RealR.abs z.im + RealR.abs z.im * RealR.abs z.re) := by
      rw [RealR.sub_eq_add_neg, RealR.add_mul, RealR.mul_add, RealR.mul_add,
          RealR.mul_neg, RealR.neg_mul, RealR.mul_neg, RealR.neg_mul, RealR.neg_neg, ha, hb,
          RealR.sub_eq_add_neg, RealR.neg_add, RealR.add_assoc, RealR.add_assoc,
          RealR.add_comm (-(RealR.abs z.re * RealR.abs z.im)), RealR.add_assoc,
          RealR.add_comm (z.im * z.im), ← RealR.add_assoc (-(RealR.abs z.im * RealR.abs z.re)),
          RealR.add_comm (-(RealR.abs z.im * RealR.abs z.re)), RealR.add_comm _ (z.im * z.im)]
    rw [hexp] at hsq
    have := RealR.add_le_add_right hsq (RealR.abs z.re * RealR.abs z.im + RealR.abs z.im * RealR.abs z.re)
    rwa [RealR.zero_add, RealR.sub_eq_add_neg, RealR.add_assoc, RealR.neg_add_cancel, RealR.add_zero] at this
  have htot := RealR.add_le_add_left h2ab (z.re * z.re + z.im * z.im)
  have hlhs : (z.re * z.re + RealR.abs z.re * RealR.abs z.im) +
              (RealR.abs z.im * RealR.abs z.re + z.im * z.im) =
              (z.re * z.re + z.im * z.im) +
              (RealR.abs z.re * RealR.abs z.im + RealR.abs z.im * RealR.abs z.re) := by
    rw [RealR.add_assoc, RealR.add_assoc, RealR.add_comm (z.im * z.im),
        RealR.add_assoc, RealR.add_comm (RealR.abs z.im * RealR.abs z.re),
        ← RealR.add_assoc (RealR.abs z.re * RealR.abs z.im)]
  rw [hlhs]; exact htot

theorem normSq_ofReal (x : RealR) : normSq (ofReal x) = x * x := by
  unfold normSq ofReal; change x * x + 0 * 0 = x * x
  rw [RealR.zero_mul, RealR.add_zero]

theorem normSq_mul_real (c : RealR) (z : Cplx) : normSq (ofReal c * z) = (c * c) * normSq z := by
  unfold normSq ofReal
  change (c * z.re - 0 * z.im) * (c * z.re - 0 * z.im) +
         (c * z.im + 0 * z.re) * (c * z.im + 0 * z.re) = c * c * (z.re * z.re + z.im * z.im)
  rw [RealR.zero_mul, RealR.zero_mul, RealR.sub_eq_add_neg, RealR.neg_zero, RealR.add_zero,
      RealR.add_zero, RealR.mul_add]
  have h1 : (c * z.re) * (c * z.re) = (c * c) * (z.re * z.re) := by
    rw [RealR.mul_assoc, RealR.mul_assoc, RealR.mul_comm z.re (c * z.re),
        RealR.mul_assoc c z.re z.re]
  have h2 : (c * z.im) * (c * z.im) = (c * c) * (z.im * z.im) := by
    rw [RealR.mul_assoc, RealR.mul_assoc, RealR.mul_comm z.im (c * z.im),
        RealR.mul_assoc c z.im z.im]
  rw [h1, h2]

end Cplx

/-! ### Section 3b: Complex and Real Exponential (`cexp`, `rexp`) -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

def sumR (g : Nat → RealR) : Nat → RealR
  | 0 => 0
  | n + 1 => sumR g n + g n

def sumC (g : Nat → Cplx) : Nat → Cplx
  | 0 => 0
  | n + 1 => sumC g n + g n

theorem sumR_add (f g : Nat → RealR) : ∀ n : Nat,
    sumR (fun k => f k + g k) n = sumR f n + sumR g n
  | 0 => (RealR.add_zero 0).symm
  | n + 1 => by
    simp only [sumR]
    rw [sumR_add f g n, RealR.add_assoc, RealR.add_assoc,
        RealR.add_comm (sumR g n), RealR.add_assoc, RealR.add_comm (g n)]

theorem sumR_mul_left (c : RealR) (g : Nat → RealR) : ∀ n : Nat,
    sumR (fun k => c * g k) n = c * sumR g n
  | 0 => (RealR.mul_zero c).symm
  | n + 1 => by simp only [sumR]; rw [sumR_mul_left c g n, RealR.mul_add]

theorem sumR_le {f g : Nat → RealR} (h : ∀ k, f k ≤ g k) : ∀ n : Nat, sumR f n ≤ sumR g n
  | 0 => RealR.le_refl 0
  | n + 1 => RealR.add_le_add (sumR_le h n) (h n)

theorem sumR_nonneg {f : Nat → RealR} (h : ∀ k, 0 ≤ f k) : ∀ n : Nat, 0 ≤ sumR f n
  | 0 => RealR.le_refl 0
  | n + 1 => by
    have := RealR.add_le_add (sumR_nonneg h n) (h n)
    rwa [RealR.add_zero] at this

theorem sumR_split (g : Nat → RealR) (m : Nat) : ∀ k : Nat,
    sumR g (m + k) = sumR g m + sumR (fun j => g (m + j)) k
  | 0 => by simp [sumR, RealR.add_zero]
  | k + 1 => by rw [Nat.add_succ, sumR, sumR_split g m k, sumR, RealR.add_assoc]

theorem sumC_add (f g : Nat → Cplx) : ∀ n : Nat,
    sumC (fun k => f k + g k) n = sumC f n + sumC g n
  | 0 => (Cplx.add_zero 0).symm
  | n + 1 => by
    simp only [sumC]
    rw [sumC_add f g n, Cplx.add_assoc, Cplx.add_assoc,
        Cplx.add_comm (sumC g n), Cplx.add_assoc, Cplx.add_comm (g n)]

theorem sumC_mul_left (c : Cplx) (g : Nat → Cplx) : ∀ n : Nat,
    sumC (fun k => c * g k) n = c * sumC g n
  | 0 => (Cplx.mul_zero c).symm
  | n + 1 => by simp only [sumC]; rw [sumC_mul_left c g n, Cplx.mul_add]

theorem sumC_mul_right (g : Nat → Cplx) (c : Cplx) : ∀ n : Nat,
    sumC (fun k => g k * c) n = sumC g n * c
  | 0 => (Cplx.zero_mul c).symm
  | n + 1 => by simp only [sumC]; rw [sumC_mul_right g c n, Cplx.add_mul]

theorem sumC_split (g : Nat → Cplx) (m : Nat) : ∀ k : Nat,
    sumC g (m + k) = sumC g m + sumC (fun j => g (m + j)) k
  | 0 => by simp [sumC, Cplx.add_zero]
  | k + 1 => by rw [Nat.add_succ, sumC, sumC_split g m k, sumC, Cplx.add_assoc]

theorem sumC_norm1_le (g : Nat → Cplx) : ∀ n : Nat,
    Cplx.norm1 (sumC g n) ≤ sumR (fun k => Cplx.norm1 (g k)) n
  | 0 => by simp only [sumC, sumR, Cplx.norm1_zero]; exact RealR.le_refl 0
  | n + 1 => RealR.le_trans (Cplx.norm1_add _ _)
      (RealR.add_le_add_right (sumC_norm1_le g n) _)

theorem sumC_re (g : Nat → Cplx) : ∀ n : Nat, (sumC g n).re = sumR (fun k => (g k).re) n
  | 0 => rfl
  | n + 1 => by simp only [sumC, sumR]; exact congrArg (· + (g n).re) (sumC_re g n)

theorem sumC_im (g : Nat → Cplx) : ∀ n : Nat, (sumC g n).im = sumR (fun k => (g k).im) n
  | 0 => rfl
  | n + 1 => by simp only [sumC, sumR]; exact congrArg (· + (g n).im) (sumC_im g n)

noncomputable def rexpTerm (x : RealR) (k : Nat) : RealR :=
  RealR.inv (RealR.ofNat (fact k)) * RealR.pow x k

noncomputable def expTerm (z : Cplx) (k : Nat) : Cplx :=
  Cplx.ofReal (RealR.inv (RealR.ofNat (fact k))) * Cplx.pow z k

noncomputable def rexpPartial (x : RealR) (n : Nat) : RealR := sumR (rexpTerm x) n
noncomputable def expPartial (z : Cplx) (n : Nat) : Cplx := sumC (expTerm z) n

theorem expTerm_ofReal (x : RealR) (k : Nat) :
    expTerm (Cplx.ofReal x) k = Cplx.ofReal (rexpTerm x k) := by
  unfold expTerm rexpTerm
  rw [← Cplx.ofReal_pow, ← Cplx.ofReal_mul]

theorem expPartial_ofReal (x : RealR) : ∀ n : Nat,
    expPartial (Cplx.ofReal x) n = Cplx.ofReal (rexpPartial x n)
  | 0 => rfl
  | n + 1 => by
    unfold expPartial rexpPartial; simp only [sumC, sumR]
    change expPartial (Cplx.ofReal x) n + expTerm (Cplx.ofReal x) n =
           Cplx.ofReal (rexpPartial x n + rexpTerm x n)
    rw [expPartial_ofReal x n, expTerm_ofReal x n, Cplx.ofReal_add]

theorem rexpTerm_nonneg {x : RealR} (hx : 0 ≤ x) (k : Nat) : 0 ≤ rexpTerm x k :=
  RealR.mul_nonneg (RealR.inv_pos (RealR.ofNat_pos (fact_pos k))).1 (RealR.pow_nonneg hx k)

theorem norm1_expTerm_le (z : Cplx) (k : Nat) :
    Cplx.norm1 (expTerm z k) ≤ rexpTerm (Cplx.norm1 z) k := by
  unfold expTerm rexpTerm
  have hinv_pos : 0 ≤ RealR.inv (RealR.ofNat (fact k)) :=
    (RealR.inv_pos (RealR.ofNat_pos (fact_pos k))).1
  calc Cplx.norm1 (Cplx.ofReal (RealR.inv (RealR.ofNat (fact k))) * Cplx.pow z k)
      ≤ Cplx.norm1 (Cplx.ofReal (RealR.inv (RealR.ofNat (fact k)))) * Cplx.norm1 (Cplx.pow z k) :=
        Cplx.norm1_mul _ _
    _ = RealR.inv (RealR.ofNat (fact k)) * Cplx.norm1 (Cplx.pow z k) := by
        rw [Cplx.norm1_ofReal, RealR.abs_of_nonneg hinv_pos]
    _ ≤ RealR.inv (RealR.ofNat (fact k)) * RealR.pow (Cplx.norm1 z) k :=
        RealR.mul_le_mul_of_nonneg_left (Cplx.norm1_pow z k) hinv_pos

theorem rexpTerm_succ (x : RealR) (k : Nat) :
    RealR.ofNat (k + 1) * rexpTerm x (k + 1) = rexpTerm x k * x := by
  unfold rexpTerm
  rw [fact, RealR.ofNat_mul, RealR.pow]
  have hk1 : RealR.ofNat (k + 1) ≠ 0 := fun h => (RealR.ofNat_pos (n := k + 1) (by omega)).2 h.symm
  have hfk : RealR.ofNat (fact k) ≠ 0 := fun h => (RealR.ofNat_pos (fact_pos k)).2 h.symm
  have hinv_mul : RealR.inv (RealR.ofNat (k + 1) * RealR.ofNat (fact k)) =
                  RealR.inv (RealR.ofNat (k + 1)) * RealR.inv (RealR.ofNat (fact k)) := by
    have hne : RealR.ofNat (k + 1) * RealR.ofNat (fact k) ≠ 0 :=
      fun h => (RealR.mul_pos (RealR.ofNat_pos (n := k + 1) (by omega))
        (RealR.ofNat_pos (fact_pos k))).2 h.symm
    have hprod : (RealR.ofNat (k + 1) * RealR.ofNat (fact k)) *
                 (RealR.inv (RealR.ofNat (k + 1)) * RealR.inv (RealR.ofNat (fact k))) = 1 := by
      calc (RealR.ofNat (k + 1) * RealR.ofNat (fact k)) *
           (RealR.inv (RealR.ofNat (k + 1)) * RealR.inv (RealR.ofNat (fact k)))
          = (RealR.ofNat (k + 1) * RealR.inv (RealR.ofNat (k + 1))) *
            (RealR.ofNat (fact k) * RealR.inv (RealR.ofNat (fact k))) := by
            rw [RealR.mul_assoc, RealR.mul_assoc, RealR.mul_comm (RealR.ofNat (fact k)),
                RealR.mul_assoc (RealR.inv (RealR.ofNat (k + 1))), RealR.mul_comm (RealR.inv (RealR.ofNat (fact k))),
                ← RealR.mul_assoc (RealR.ofNat (k + 1))]
        _ = 1 * 1 := by rw [RealR.mul_inv_cancel hk1, RealR.mul_inv_cancel hfk]
        _ = 1 := RealR.mul_one 1
    calc RealR.inv (RealR.ofNat (k + 1) * RealR.ofNat (fact k))
        = RealR.inv (RealR.ofNat (k + 1) * RealR.ofNat (fact k)) * 1 := (RealR.mul_one _).symm
      _ = RealR.inv (RealR.ofNat (k + 1) * RealR.ofNat (fact k)) *
          ((RealR.ofNat (k + 1) * RealR.ofNat (fact k)) *
           (RealR.inv (RealR.ofNat (k + 1)) * RealR.inv (RealR.ofNat (fact k)))) := by rw [hprod]
      _ = (RealR.inv (RealR.ofNat (k + 1) * RealR.ofNat (fact k)) *
           (RealR.ofNat (k + 1) * RealR.ofNat (fact k))) *
          (RealR.inv (RealR.ofNat (k + 1)) * RealR.inv (RealR.ofNat (fact k))) := (RealR.mul_assoc _ _ _).symm
      _ = RealR.inv (RealR.ofNat (k + 1)) * RealR.inv (RealR.ofNat (fact k)) := by
          rw [RealR.inv_mul_cancel hne, RealR.one_mul]
  rw [hinv_mul, ← RealR.mul_assoc, ← RealR.mul_assoc, ← RealR.mul_assoc,
      RealR.mul_inv_cancel hk1, RealR.one_mul]

theorem expTerm_succ (z : Cplx) (k : Nat) :
    Cplx.ofNat (k + 1) * expTerm z (k + 1) = expTerm z k * z := by
  unfold expTerm Cplx.ofNat
  rw [← Cplx.mul_assoc, ← Cplx.ofReal_mul]
  have h := rexpTerm_succ 1 k
  unfold rexpTerm at h
  have hpow1 : ∀ m : Nat, RealR.pow 1 m = 1 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [RealR.pow, ih, RealR.mul_one]
  rw [hpow1, hpow1, RealR.mul_one, RealR.mul_one, RealR.mul_one] at h
  rw [h, Cplx.pow, Cplx.mul_assoc]

theorem rexpPartial_cauchy {r : RealR} (hr : 0 ≤ r) : RealR.IsCauchyR (rexpPartial r) := by
  let half := RealR.ofRat (RatQ.inv (RatQ.ofNat 2))
  have hhalf_pos : 0 < half := RealR.ofRat_lt (RatQ.inv_pos (RatQ.ofNat_pos (n := 2) (by omega)))
  have hhalf2 : RealR.ofNat 2 * half = 1 := by
    change RealR.ofRat (RatQ.ofNat 2) * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) = 1
    rw [← RealR.ofRat_mul, RatQ.mul_inv_cancel (fun h => (RatQ.ofNat_pos (n := 2) (by omega)).2 h.symm)]
    rfl
  obtain ⟨M, hM⟩ := RealR.archimedean (RealR.ofNat 2 * r)
  have hstep : ∀ k : Nat, M ≤ k → rexpTerm r (k + 1) ≤ rexpTerm r k * half := by
    intro k hk
    have hk1_pos : (0 : RealR) < RealR.ofNat (k + 1) := RealR.ofNat_pos (by omega)
    have h2r_le : RealR.ofNat 2 * r ≤ RealR.ofNat (k + 1) :=
      RealR.le_trans hM.1 (RealR.ofNat_le (by omega : M ≤ k + 1))
    have hrx : r ≤ RealR.ofNat (k + 1) * half := by
      have := RealR.mul_le_mul_of_nonneg_right h2r_le hhalf_pos.1
      rwa [RealR.mul_comm (RealR.ofNat 2) r, RealR.mul_assoc, hhalf2, RealR.mul_one] at this
    have h1 := RealR.mul_le_mul_of_nonneg_left hrx (rexpTerm_nonneg hr k)
    rw [← rexpTerm_succ r k] at h1
    have h2 := RealR.mul_le_mul_of_nonneg_left h1 (RealR.inv_pos hk1_pos).1
    have hk1ne : RealR.ofNat (k + 1) ≠ 0 := fun h => hk1_pos.2 h.symm
    rw [← RealR.mul_assoc, RealR.inv_mul_cancel hk1ne, RealR.one_mul] at h2
    have hrhs : RealR.inv (RealR.ofNat (k + 1)) * (rexpTerm r k * (RealR.ofNat (k + 1) * half)) =
                rexpTerm r k * half := by
      calc RealR.inv (RealR.ofNat (k + 1)) * (rexpTerm r k * (RealR.ofNat (k + 1) * half))
          = (RealR.inv (RealR.ofNat (k + 1)) * RealR.ofNat (k + 1)) * (rexpTerm r k * half) := by
            rw [RealR.mul_comm (RealR.ofNat (k + 1)) half,
                ← RealR.mul_assoc (rexpTerm r k) half (RealR.ofNat (k + 1)),
                RealR.mul_comm (rexpTerm r k * half) (RealR.ofNat (k + 1)),
                ← RealR.mul_assoc (RealR.inv (RealR.ofNat (k + 1)))]
        _ = rexpTerm r k * half := by rw [RealR.inv_mul_cancel hk1ne, RealR.one_mul]
    rwa [hrhs] at h2
  have hgeom : ∀ j : Nat, rexpTerm r (M + j) ≤ rexpTerm r M * RealR.pow half j := by
    intro j
    induction j with
    | zero => simp [RealR.pow, RealR.mul_one]; exact RealR.le_refl _
    | succ j ih =>
      rw [Nat.add_succ, RealR.pow, ← RealR.mul_assoc]
      exact RealR.le_trans (hstep (M + j) (by omega))
        (RealR.mul_le_mul_of_nonneg_right ih hhalf_pos.1)
  have hsum_geom : ∀ k : Nat, sumR (fun j => RealR.pow half j) k ≤ RealR.ofNat 2 := by
    intro k
    have hclosed : ∀ n : Nat, sumR (fun j => RealR.pow half j) n + RealR.pow half n * RealR.ofNat 2 = RealR.ofNat 2 := by
      intro n
      induction n with
      | zero => simp [sumR, RealR.pow, RealR.zero_add, RealR.one_mul]
      | succ n ih =>
        rw [sumR, RealR.pow, RealR.add_assoc]
        have hstep2 : RealR.pow half n + RealR.pow half n * half * RealR.ofNat 2 =
                      RealR.pow half n * RealR.ofNat 2 := by
          rw [RealR.mul_assoc (RealR.pow half n), RealR.mul_comm half, hhalf2, RealR.mul_one]
          have h2eq : (RealR.ofNat 2 : RealR) = 1 + 1 := RealR.ofNat_add 1 1
          rw [h2eq, RealR.mul_add, RealR.mul_one]
        rw [hstep2, ih]
    have hnonneg : 0 ≤ RealR.pow half k * RealR.ofNat 2 :=
      RealR.mul_nonneg (RealR.pow_nonneg hhalf_pos.1 k) (RealR.ofNat_pos (n := 2) (by omega)).1
    have hle := RealR.add_le_add_left hnonneg (sumR (fun j => RealR.pow half j) k)
    rwa [RealR.add_zero, hclosed k] at hle
  have htail : ∀ m k : Nat, M ≤ m →
      rexpPartial r (m + k) - rexpPartial r m ≤
      (rexpTerm r M * RealR.ofNat 2) * RealR.pow half (m - M) := by
    intro m k hm
    unfold rexpPartial
    rw [sumR_split (rexpTerm r) m k, RealR.sub_eq_add_neg, RealR.add_comm (sumR (rexpTerm r) m),
        RealR.add_assoc, RealR.add_neg_cancel, RealR.add_zero]
    have hterm : ∀ j : Nat, rexpTerm r (m + j) ≤
        (rexpTerm r M * RealR.pow half (m - M)) * RealR.pow half j := by
      intro j
      have heq : m + j = M + ((m - M) + j) := by omega
      rw [heq, RealR.mul_assoc, ← RealR.pow_add]
      exact hgeom ((m - M) + j)
    calc sumR (fun j => rexpTerm r (m + j)) k
        ≤ sumR (fun j => (rexpTerm r M * RealR.pow half (m - M)) * RealR.pow half j) k :=
          sumR_le hterm k
      _ = (rexpTerm r M * RealR.pow half (m - M)) * sumR (fun j => RealR.pow half j) k :=
          sumR_mul_left _ _ k
      _ ≤ (rexpTerm r M * RealR.pow half (m - M)) * RealR.ofNat 2 :=
          RealR.mul_le_mul_of_nonneg_left (hsum_geom k)
            (RealR.mul_nonneg (rexpTerm_nonneg hr M) (RealR.pow_nonneg hhalf_pos.1 (m - M)))
      _ = (rexpTerm r M * RealR.ofNat 2) * RealR.pow half (m - M) := by
          rw [RealR.mul_assoc, RealR.mul_comm (RealR.pow half (m - M)), ← RealR.mul_assoc]
  intro ε hε
  have hC : 0 ≤ rexpTerm r M * RealR.ofNat 2 :=
    RealR.mul_nonneg (rexpTerm_nonneg hr M) (RealR.ofNat_pos (n := 2) (by omega)).1
  obtain ⟨N, hN⟩ := RealR.half_pow_tendsto_zero (rexpTerm r M * RealR.ofNat 2) hC ε hε
  refine ⟨M + N, fun m n hm hn => ?_⟩
  have hdiff : ∀ p q : Nat, M + N ≤ p → p ≤ q → RealR.abs (rexpPartial r q - rexpPartial r p) < ε := by
    intro p q hp hpq
    have hqeq : q = p + (q - p) := by omega
    rw [hqeq]
    have hnonneg : 0 ≤ rexpPartial r (p + (q - p)) - rexpPartial r p := by
      unfold rexpPartial
      rw [sumR_split (rexpTerm r) p (q - p), RealR.sub_eq_add_neg,
          RealR.add_comm (sumR (rexpTerm r) p), RealR.add_assoc, RealR.add_neg_cancel, RealR.add_zero]
      exact sumR_nonneg (fun j => rexpTerm_nonneg hr (p + j)) (q - p)
    rw [RealR.abs_of_nonneg hnonneg]
    have h1 := htail p (q - p) (by omega)
    have h2 := hN (p - M) (by omega)
    dsimp only at h2
    rw [RealR.sub_eq_add_neg, RealR.neg_zero, RealR.add_zero,
        RealR.abs_of_nonneg (RealR.mul_nonneg hC (RealR.pow_nonneg hhalf_pos.1 (p - M)))] at h2
    exact RealR.lt_of_le_of_lt h1 h2
  cases Nat.le_total m n with
  | inl hmn => rw [RealR.abs_sub_comm]; exact hdiff m n hm hmn
  | inr hnm => exact hdiff n m hn hnm

theorem expPartial_diff_norm1 (z : Cplx) (m k : Nat) :
    Cplx.norm1 (expPartial z (m + k) - expPartial z m) ≤
    rexpPartial (Cplx.norm1 z) (m + k) - rexpPartial (Cplx.norm1 z) m := by
  unfold expPartial rexpPartial
  rw [sumC_split (expTerm z) m k, Cplx.sub_eq_add_neg, Cplx.add_comm (sumC (expTerm z) m),
      Cplx.add_assoc, Cplx.add_neg_cancel, Cplx.add_zero]
  rw [sumR_split (rexpTerm (Cplx.norm1 z)) m k, RealR.sub_eq_add_neg,
      RealR.add_comm (sumR (rexpTerm (Cplx.norm1 z)) m), RealR.add_assoc,
      RealR.add_neg_cancel, RealR.add_zero]
  exact RealR.le_trans (sumC_norm1_le (fun j => expTerm z (m + j)) k)
    (sumR_le (fun j => norm1_expTerm_le z (m + j)) k)

theorem expPartial_re_cauchy (z : Cplx) : RealR.IsCauchyR (fun n => (expPartial z n).re) := by
  intro ε hε
  obtain ⟨N, hN⟩ := rexpPartial_cauchy (Cplx.norm1_nonneg z) ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  have hbound : ∀ p q : Nat, N ≤ p → p ≤ q → RealR.abs ((expPartial z q).re - (expPartial z p).re) < ε := by
    intro p q hp hpq
    have hqeq : q = p + (q - p) := by omega
    rw [hqeq]
    have h1 : RealR.abs ((expPartial z (p + (q - p))).re - (expPartial z p).re) ≤
              Cplx.norm1 (expPartial z (p + (q - p)) - expPartial z p) :=
      Cplx.abs_re_le_norm1 (expPartial z (p + (q - p)) - expPartial z p)
    have h2 := expPartial_diff_norm1 z p (q - p)
    have h3 : rexpPartial (Cplx.norm1 z) (p + (q - p)) - rexpPartial (Cplx.norm1 z) p ≤
              RealR.abs (rexpPartial (Cplx.norm1 z) (p + (q - p)) - rexpPartial (Cplx.norm1 z) p) :=
      RealR.le_abs_self _
    have h4 := hN (p + (q - p)) p (by omega) hp
    exact RealR.lt_of_le_of_lt (RealR.le_trans h1 (RealR.le_trans h2 h3)) h4
  cases Nat.le_total m n with
  | inl hmn => rw [RealR.abs_sub_comm]; exact hbound m n hm hmn
  | inr hnm => exact hbound n m hn hnm

theorem expPartial_im_cauchy (z : Cplx) : RealR.IsCauchyR (fun n => (expPartial z n).im) := by
  intro ε hε
  obtain ⟨N, hN⟩ := rexpPartial_cauchy (Cplx.norm1_nonneg z) ε hε
  refine ⟨N, fun m n hm hn => ?_⟩
  have hbound : ∀ p q : Nat, N ≤ p → p ≤ q → RealR.abs ((expPartial z q).im - (expPartial z p).im) < ε := by
    intro p q hp hpq
    have hqeq : q = p + (q - p) := by omega
    rw [hqeq]
    have h1 : RealR.abs ((expPartial z (p + (q - p))).im - (expPartial z p).im) ≤
              Cplx.norm1 (expPartial z (p + (q - p)) - expPartial z p) :=
      Cplx.abs_im_le_norm1 (expPartial z (p + (q - p)) - expPartial z p)
    have h2 := expPartial_diff_norm1 z p (q - p)
    have h3 : rexpPartial (Cplx.norm1 z) (p + (q - p)) - rexpPartial (Cplx.norm1 z) p ≤
              RealR.abs (rexpPartial (Cplx.norm1 z) (p + (q - p)) - rexpPartial (Cplx.norm1 z) p) :=
      RealR.le_abs_self _
    have h4 := hN (p + (q - p)) p (by omega) hp
    exact RealR.lt_of_le_of_lt (RealR.le_trans h1 (RealR.le_trans h2 h3)) h4
  cases Nat.le_total m n with
  | inl hmn => rw [RealR.abs_sub_comm]; exact hbound m n hm hmn
  | inr hnm => exact hbound n m hn hnm

noncomputable def cexp (z : Cplx) : Cplx :=
  ⟨Classical.choose (RealR.cauchy_complete (expPartial_re_cauchy z)),
   Classical.choose (RealR.cauchy_complete (expPartial_im_cauchy z))⟩

noncomputable def rexp (x : RealR) : RealR := (cexp (Cplx.ofReal x)).re

theorem cexp_re_tendsto (z : Cplx) : RealR.Tendsto (fun n => (expPartial z n).re) (cexp z).re :=
  Classical.choose_spec (RealR.cauchy_complete (expPartial_re_cauchy z))

theorem cexp_im_tendsto (z : Cplx) : RealR.Tendsto (fun n => (expPartial z n).im) (cexp z).im :=
  Classical.choose_spec (RealR.cauchy_complete (expPartial_im_cauchy z))

theorem cexp_tendsto (z : Cplx) :
    ∀ ε : RealR, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Cplx.norm1 (expPartial z n - cexp z) < ε := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := cexp_re_tendsto z _ (RealR.half_pos hε)
  obtain ⟨N2, hN2⟩ := cexp_im_tendsto z _ (RealR.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := RealR.add_lt_add h1 h2
  rwa [RealR.half_add_half] at hsum

theorem rexp_tendsto (x : RealR) : RealR.Tendsto (rexpPartial x) (rexp x) := by
  have heq : (fun n => (expPartial (Cplx.ofReal x) n).re) = rexpPartial x := by
    funext n; rw [expPartial_ofReal]; rfl
  rw [← heq]
  exact cexp_re_tendsto (Cplx.ofReal x)

theorem cexp_ofReal (x : RealR) : cexp (Cplx.ofReal x) = Cplx.ofReal (rexp x) := by
  apply Cplx.ext
  · rfl
  · have h0 : RealR.Tendsto (fun n => (expPartial (Cplx.ofReal x) n).im) 0 := by
      intro ε hε
      refine ⟨0, fun n _ => ?_⟩
      dsimp only; rw [expPartial_ofReal]
      change RealR.abs (0 - 0) < ε
      rw [RealR.sub_self, RealR.abs_of_nonneg (RealR.le_refl 0)]; exact hε
    exact RealR.tendsto_unique (cexp_im_tendsto (Cplx.ofReal x)) h0

theorem cexp_zero : cexp 0 = 1 := by
  have h1 : ∀ n : Nat, 1 ≤ n → expPartial 0 n = 1 := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      induction k with
      | zero =>
        unfold expPartial; simp only [sumC, Cplx.zero_add]
        unfold expTerm; simp only [fact, Cplx.pow, Cplx.mul_one]
        have h1inv : RealR.inv (RealR.ofNat 1) = 1 := by
          have h1 : RealR.ofNat 1 = (1 : RealR) := rfl
          have := RealR.mul_inv_cancel (a := (1 : RealR)) (fun h => RealR.zero_lt_one.2 h.symm)
          rw [RealR.one_mul] at this
          rw [h1, this]
        rw [h1inv]; rfl
      | succ k ih =>
        unfold expPartial; simp only [sumC]
        change expPartial 0 (k + 1) + expTerm 0 (k + 1) = 1
        rw [ih (by omega)]
        unfold expTerm; rw [Cplx.pow, Cplx.mul_zero, Cplx.mul_zero, Cplx.add_zero]
  apply Cplx.ext
  · apply RealR.tendsto_unique (cexp_re_tendsto 0)
    intro ε hε; refine ⟨1, fun n hn => ?_⟩
    dsimp only; rw [h1 n hn]; change RealR.abs (1 - 1) < ε
    rw [RealR.sub_self, RealR.abs_of_nonneg (RealR.le_refl 0)]; exact hε
  · apply RealR.tendsto_unique (cexp_im_tendsto 0)
    intro ε hε; refine ⟨1, fun n hn => ?_⟩
    dsimp only; rw [h1 n hn]; change RealR.abs (0 - 0) < ε
    rw [RealR.sub_self, RealR.abs_of_nonneg (RealR.le_refl 0)]; exact hε

theorem rexp_zero : rexp 0 = 1 := by
  unfold rexp
  change (cexp 0).re = 1
  rw [cexp_zero]; rfl

/-! ### Functional Equation `cexp (z + w) = cexp z * cexp w` -/

theorem sumC_congr {f g : Nat → Cplx} {n : Nat} (h : ∀ i < n, f i = g i) :
    sumC f n = sumC g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumC]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumC_succ_head (g : Nat → Cplx) : ∀ n : Nat,
    sumC g (n + 1) = g 0 + sumC (fun i => g (i + 1)) n
  | 0 => by simp only [sumC, Cplx.zero_add, Cplx.add_zero]
  | n + 1 => by
    change sumC g (n + 1) + g (n + 1) = g 0 + (sumC (fun i => g (i + 1)) n + g (n + 1))
    rw [sumC_succ_head g n, Cplx.add_assoc]

theorem binomial_expTerm (z w : Cplx) : ∀ k : Nat,
    expTerm (z + w) k = sumC (fun i => expTerm z i * expTerm w (k - i)) (k + 1)
  | 0 => by
    simp only [sumC, Cplx.zero_add, Nat.sub_zero]
    unfold expTerm; simp only [fact, Cplx.pow, Cplx.mul_one]
    have h1inv : RealR.inv (RealR.ofNat 1) = 1 := by
      have h1 : RealR.ofNat 1 = (1 : RealR) := rfl
      have := RealR.mul_inv_cancel (a := (1 : RealR)) (fun h => RealR.zero_lt_one.2 h.symm)
      rw [RealR.one_mul] at this
      rw [h1, this]
    rw [h1inv]; exact (Cplx.mul_one 1).symm
  | k + 1 => by
    have hk1_pos : (0 : RealR) < RealR.ofNat (k + 1) := RealR.ofNat_pos (by omega)
    have hk1_ne : RealR.ofNat (k + 1) ≠ 0 := fun h => hk1_pos.2 h.symm
    have hscale : Cplx.ofNat (k + 1) * expTerm (z + w) (k + 1) =
                  Cplx.ofNat (k + 1) * sumC (fun i => expTerm z i * expTerm w (k + 1 - i)) (k + 2) := by
      rw [expTerm_succ, binomial_expTerm z w k, Cplx.mul_add, ← sumC_mul_right, ← sumC_mul_right]
      have hterm1 : sumC (fun i => expTerm z i * expTerm w (k - i) * z) (k + 1) =
                    sumC (fun i => Cplx.ofNat (i + 1) * expTerm z (i + 1) * expTerm w (k - i)) (k + 1) := by
        apply sumC_congr; intro i _
        rw [Cplx.mul_assoc, Cplx.mul_comm (expTerm w (k - i)) z, ← Cplx.mul_assoc, ← expTerm_succ z i]
      have hterm2 : sumC (fun i => expTerm z i * expTerm w (k - i) * w) (k + 1) =
                    sumC (fun i => Cplx.ofNat (k - i + 1) * (expTerm z i * expTerm w (k - i + 1))) (k + 1) := by
        apply sumC_congr; intro i _
        rw [Cplx.mul_assoc, ← expTerm_succ w (k - i), Cplx.mul_comm (expTerm z i),
            Cplx.mul_assoc, Cplx.mul_comm (expTerm w (k - i + 1))]
      rw [hterm1, hterm2]
      -- Split first sum at last term k, second sum at first term 0
      rw [sumC, sumC_succ_head (fun i => Cplx.ofNat (k - i + 1) * (expTerm z i * expTerm w (k - i + 1))) k]
      have hmid : sumC (fun i => Cplx.ofNat (i + 1) * expTerm z (i + 1) * expTerm w (k - i)) k +
                  sumC (fun i => Cplx.ofNat (k - (i + 1) + 1) * (expTerm z (i + 1) * expTerm w (k - (i + 1) + 1))) k =
                  sumC (fun i => Cplx.ofNat (k + 1) * (expTerm z (i + 1) * expTerm w (k + 1 - (i + 1)))) k := by
        rw [← sumC_add]
        apply sumC_congr; intro i hi
        have hsub : k - (i + 1) + 1 = k - i := by omega
        have hsub2 : k + 1 - (i + 1) = k - i := by omega
        rw [hsub, hsub2, Cplx.mul_assoc (Cplx.ofNat (i + 1)), ← Cplx.add_mul]
        have hnat : Cplx.ofNat (i + 1) + Cplx.ofNat (k - i) = Cplx.ofNat (k + 1) := by
          unfold Cplx.ofNat
          rw [← Cplx.ofReal_add, ← RealR.ofNat_add]
          have : i + 1 + (k - i) = k + 1 := by omega
          rw [this]
        rw [hnat]
      rw [← sumC_mul_left, sumC, sumC_succ_head (fun i => Cplx.ofNat (k + 1) * (expTerm z i * expTerm w (k + 1 - i))) k]
      -- Rearrange LHS = (tail1 + head2) + mid
      have h0eq : Cplx.ofNat (k - 0 + 1) * (expTerm z 0 * expTerm w (k - 0 + 1)) =
                  Cplx.ofNat (k + 1) * (expTerm z 0 * expTerm w (k + 1 - 0)) := by rfl
      have hkeq : Cplx.ofNat (k + 1) * expTerm z (k + 1) * expTerm w (k - k) =
                  Cplx.ofNat (k + 1) * (expTerm z (k + 1) * expTerm w (k + 1 - (k + 1))) := by
        rw [Nat.sub_self, Nat.sub_self, Cplx.mul_assoc]
      rw [h0eq, hkeq]
      let A := sumC (fun i => Cplx.ofNat (i + 1) * expTerm z (i + 1) * expTerm w (k - i)) k
      let B := Cplx.ofNat (k + 1) * (expTerm z (k + 1) * expTerm w (k + 1 - (k + 1)))
      let C := Cplx.ofNat (k + 1) * (expTerm z 0 * expTerm w (k + 1 - 0))
      let D := sumC (fun i => Cplx.ofNat (k - (i + 1) + 1) * (expTerm z (i + 1) * expTerm w (k - (i + 1) + 1))) k
      change (A + B) + (C + D) = _
      calc (A + B) + (C + D) = C + (A + D) + B := by
            rw [Cplx.add_assoc, Cplx.add_comm B (C + D), ← Cplx.add_assoc,
                Cplx.add_comm A (C + D), Cplx.add_assoc C D A, Cplx.add_comm D A]
        _ = C + sumC (fun i => Cplx.ofNat (k + 1) * (expTerm z (i + 1) * expTerm w (k + 1 - (i + 1)))) k + B := by
            rw [hmid]
    have hinv := congrArg (Cplx.ofReal (RealR.inv (RealR.ofNat (k + 1))) * ·) hscale
    rw [← Cplx.mul_assoc, ← Cplx.mul_assoc] at hinv
    have hcanc : Cplx.ofReal (RealR.inv (RealR.ofNat (k + 1))) * Cplx.ofNat (k + 1) = 1 := by
      unfold Cplx.ofNat; rw [← Cplx.ofReal_mul, RealR.inv_mul_cancel hk1_ne]; rfl
    rwa [hcanc, Cplx.one_mul, Cplx.one_mul] at hinv

theorem rexp_binomial (x y : RealR) (k : Nat) :
    rexpTerm (x + y) k = sumR (fun i => rexpTerm x i * rexpTerm y (k - i)) (k + 1) := by
  have h := congrArg Cplx.re (binomial_expTerm (Cplx.ofReal x) (Cplx.ofReal y) k)
  rw [← Cplx.ofReal_add, expTerm_ofReal, sumC_re] at h
  change rexpTerm (x + y) k = sumR (fun i => (expTerm (Cplx.ofReal x) i * expTerm (Cplx.ofReal y) (k - i)).re) (k + 1) at h
  rw [h]
  have hcongr : ∀ m, sumR (fun i => (expTerm (Cplx.ofReal x) i * expTerm (Cplx.ofReal y) (k - i)).re) m =
                     sumR (fun i => rexpTerm x i * rexpTerm y (k - i)) m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [sumR]; rw [ih, expTerm_ofReal, expTerm_ofReal, ← Cplx.ofReal_mul]; rfl
  exact hcongr (k + 1)

theorem cexp_prod_diff_bound (z w : Cplx) (N : Nat) :
    Cplx.norm1 (expPartial z N * expPartial w N - expPartial (z + w) N) ≤
    rexpPartial (Cplx.norm1 z + Cplx.norm1 w) (2 * N) - rexpPartial (Cplx.norm1 z + Cplx.norm1 w) N := by
  -- Express expPartial z N * expPartial w N - expPartial (z + w) N as a double sum over i < N, N - i ≤ j < N
  have hdiag : ∀ m : Nat,
      expPartial (z + w) m = sumC (fun i => sumC (fun j => expTerm z i * expTerm w j) (m - i)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold expPartial at *; simp only [sumC]
      rw [ih, binomial_expTerm z w m]
      -- On RHS, peel off i = m (where m+1 - m = 1) and split each i < m at j = m - i
      have hsplit : sumC (fun i => sumC (fun j => expTerm z i * expTerm w j) (m + 1 - i)) m =
                    sumC (fun i => sumC (fun j => expTerm z i * expTerm w j) (m - i)) m +
                    sumC (fun i => expTerm z i * expTerm w (m - i)) m := by
        rw [← sumC_add]
        apply sumC_congr; intro i hi
        have heq : m + 1 - i = (m - i) + 1 := by omega
        rw [heq, sumC]
      rw [hsplit]
      have hlast : sumC (fun j => expTerm z m * expTerm w j) (m + 1 - m) =
                   expTerm z m * expTerm w (m - m) := by
        have h1 : m + 1 - m = 1 := by omega
        rw [h1, Nat.sub_self, sumC, sumC, Cplx.zero_add]
      rw [hlast, Cplx.add_assoc]; rfl
  have hprod : expPartial z N * expPartial w N =
      sumC (fun i => sumC (fun j => expTerm z i * expTerm w j) N) N := by
    unfold expPartial
    rw [← sumC_mul_right]
    apply sumC_congr; intro i _
    rw [← sumC_mul_left]
  have hdiff_eq : expPartial z N * expPartial w N - expPartial (z + w) N =
      sumC (fun i => sumC (fun j => expTerm z i * expTerm w ((N - i) + j)) i) N := by
    rw [hprod, hdiag N]
    have hsplit : sumC (fun i => sumC (fun j => expTerm z i * expTerm w j) N) N =
                  sumC (fun i => sumC (fun j => expTerm z i * expTerm w j) (N - i)) N +
                  sumC (fun i => sumC (fun j => expTerm z i * expTerm w ((N - i) + j)) i) N := by
      rw [← sumC_add]
      apply sumC_congr; intro i hi
      have hN : N = (N - i) + i := by omega
      conv => lhs; rw [hN]
      exact sumC_split (fun j => expTerm z i * expTerm w j) (N - i) i
    rw [hsplit, Cplx.sub_eq_add_neg, Cplx.add_comm (sumC (fun i => sumC (fun j => expTerm z i * expTerm w j) (N - i)) N),
        Cplx.add_assoc, Cplx.add_neg_cancel, Cplx.add_zero]
  rw [hdiff_eq]
  have hnorm1 : Cplx.norm1 (sumC (fun i => sumC (fun j => expTerm z i * expTerm w ((N - i) + j)) i) N) ≤
                sumR (fun i => sumR (fun j => rexpTerm (Cplx.norm1 z) i * rexpTerm (Cplx.norm1 w) ((N - i) + j)) i) N := by
    refine RealR.le_trans (sumC_norm1_le _ N) (sumR_le (fun i => ?_) N)
    refine RealR.le_trans (sumC_norm1_le _ i) (sumR_le (fun j => ?_) i)
    exact RealR.le_trans (Cplx.norm1_mul _ _)
      (RealR.le_trans (RealR.mul_le_mul_of_nonneg_right (norm1_expTerm_le z i) (Cplx.norm1_nonneg _))
        (RealR.mul_le_mul_of_nonneg_left (norm1_expTerm_le w ((N - i) + j)) (rexpTerm_nonneg (Cplx.norm1_nonneg z) i)))
  -- Now bound the real double sum by rexpPartial (|z|+|w|) (2N) - rexpPartial (|z|+|w|) N
  let r := Cplx.norm1 z
  let s := Cplx.norm1 w
  have hr : 0 ≤ r := Cplx.norm1_nonneg z
  have hs : 0 ≤ s := Cplx.norm1_nonneg w
  have hrdiag : ∀ m : Nat,
      rexpPartial (r + s) m = sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) (m - i)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold rexpPartial at *; simp only [sumR]
      rw [ih, rexp_binomial r s m]
      have hsplit : sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) (m + 1 - i)) m =
                    sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) (m - i)) m +
                    sumR (fun i => rexpTerm r i * rexpTerm s (m - i)) m := by
        rw [← sumR_add]
        have hcongr : ∀ t, (∀ i < t, i < m) →
            sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) (m + 1 - i)) t =
            sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) (m - i) + rexpTerm r i * rexpTerm s (m - i)) t := by
          intro t ht; induction t with
          | zero => rfl
          | succ t iht =>
            simp only [sumR]; rw [iht (fun i hi => ht i (by omega))]
            have hlt : t < m := ht t (by omega)
            have heq : m + 1 - t = (m - t) + 1 := by omega
            rw [heq, sumR]
        exact hcongr m (fun _ hi => hi)
      rw [hsplit]
      have hlast : sumR (fun j => rexpTerm r m * rexpTerm s j) (m + 1 - m) =
                   rexpTerm r m * rexpTerm s (m - m) := by
        have h1 : m + 1 - m = 1 := by omega
        rw [h1, Nat.sub_self, sumR, sumR, RealR.zero_add]
      rw [hlast, RealR.add_assoc]; rfl
  have hrprod_le : rexpPartial r N * rexpPartial s N ≤ rexpPartial (r + s) (2 * N) := by
    have hprodR : rexpPartial r N * rexpPartial s N =
        sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) N) N := by
      unfold rexpPartial
      have hrm : ∀ t, sumR (rexpTerm r) t * sumR (rexpTerm s) N =
          sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) N) t := fun t => by
        induction t with
        | zero => exact RealR.zero_mul _
        | succ t iht =>
          simp only [sumR]; rw [RealR.add_mul, iht, sumR_mul_left]
      exact hrm N
    rw [hprodR, hrdiag (2 * N)]
    have h2N : 2 * N = N + N := by omega
    rw [h2N, sumR_split _ N N]
    have h1 : sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) N) N ≤
              sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) (N + N - i)) N := by
      -- For each i < N, N ≤ N + N - i!
      have hle_t : ∀ t, t ≤ N →
          sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) N) t ≤
          sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) (N + N - i)) t := by
        intro t ht; induction t with
        | zero => exact RealR.le_refl 0
        | succ t iht =>
          simp only [sumR]
          apply RealR.add_le_add (iht (by omega))
          have hge : N + N - t = N + (N - t) := by omega
          rw [hge, sumR_split]
          have hnn := sumR_nonneg (fun j => RealR.mul_nonneg (rexpTerm_nonneg hr t) (rexpTerm_nonneg hs (N + j))) (N - t)
          have := RealR.add_le_add_left hnn (sumR (fun j => rexpTerm r t * rexpTerm s j) N)
          rwa [RealR.add_zero] at this
      exact hle_t N (Nat.le_refl N)
    have h2 : 0 ≤ sumR (fun j => sumR (fun k => rexpTerm r (N + j) * rexpTerm s k) (N + N - (N + j))) N :=
      sumR_nonneg (fun j => sumR_nonneg (fun k => RealR.mul_nonneg (rexpTerm_nonneg hr _) (rexpTerm_nonneg hs _)) _) N
    have h3 := RealR.add_le_add h1 h2
    rwa [RealR.add_zero] at h3
  have hrsub : sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s ((N - i) + j)) i) N =
               rexpPartial r N * rexpPartial s N - rexpPartial (r + s) N := by
    have hprodR : rexpPartial r N * rexpPartial s N =
        sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) N) N := by
      unfold rexpPartial
      have hrm : ∀ t, sumR (rexpTerm r) t * sumR (rexpTerm s) N =
          sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) N) t := fun t => by
        induction t with
        | zero => exact RealR.zero_mul _
        | succ t iht =>
          simp only [sumR]; rw [RealR.add_mul, iht, sumR_mul_left]
      exact hrm N
    rw [hprodR, hrdiag N]
    have hsplit : sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) N) N =
                  sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) (N - i)) N +
                  sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s ((N - i) + j)) i) N := by
      rw [← sumR_add]
      have hcongr : ∀ t, t ≤ N →
          sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) N) t =
          sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) (N - i) +
                         sumR (fun j => rexpTerm r i * rexpTerm s ((N - i) + j)) i) t := by
        intro t ht; induction t with
        | zero => rfl
        | succ t iht =>
          simp only [sumR]; rw [iht (by omega)]
          have hN : N = (N - t) + t := by omega
          conv => lhs; arg 2; rw [hN]
          rw [sumR_split]
      exact hcongr N (Nat.le_refl N)
    rw [hsplit, RealR.sub_eq_add_neg,
        RealR.add_comm (sumR (fun i => sumR (fun j => rexpTerm r i * rexpTerm s j) (N - i)) N),
        RealR.add_assoc, RealR.add_neg_cancel, RealR.add_zero]
  rw [hrsub] at hnorm1
  exact RealR.le_trans hnorm1 (RealR.add_le_add_right hrprod_le _)

theorem cexp_add (z w : Cplx) : cexp (z + w) = cexp z * cexp w := by
  have hzero : ∀ ε : RealR, 0 < ε → Cplx.norm1 (cexp z * cexp w - cexp (z + w)) < ε := by
    intro ε hε
    have hε4 : 0 < ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 4)) :=
      RealR.mul_pos hε (RealR.ofRat_lt (RatQ.inv_pos (RatQ.ofNat_pos (n := 4) (by omega))))
    -- Bound expPartial w N uniformly
    obtain ⟨Nw0, hNw0⟩ := cexp_tendsto w 1 RealR.zero_lt_one
    have hBw : ∀ n, Nw0 ≤ n → Cplx.norm1 (expPartial w n) ≤ Cplx.norm1 (cexp w) + 1 := by
      intro n hn
      have h1 : expPartial w n = (expPartial w n - cexp w) + cexp w := by
        rw [Cplx.sub_eq_add_neg, Cplx.add_assoc, Cplx.neg_add_cancel, Cplx.add_zero]
      have h2 := Cplx.norm1_add (expPartial w n - cexp w) (cexp w)
      rw [← h1] at h2
      have h3 := RealR.add_le_add_right (hNw0 n hn).1 (Cplx.norm1 (cexp w))
      rw [RealR.add_comm 1] at h3
      exact RealR.le_trans h2 h3
    let Bz := Cplx.norm1 (cexp z) + 1
    let Bw := Cplx.norm1 (cexp w) + 1
    have hBz_pos : 0 < Bz := RealR.lt_of_lt_of_le RealR.zero_lt_one
      (by have := RealR.add_le_add_right (Cplx.norm1_nonneg (cexp z)) 1; rwa [RealR.zero_add] at this)
    have hBw_pos : 0 < Bw := RealR.lt_of_lt_of_le RealR.zero_lt_one
      (by have := RealR.add_le_add_right (Cplx.norm1_nonneg (cexp w)) 1; rwa [RealR.zero_add] at this)
    obtain ⟨Nz, hNz⟩ := cexp_tendsto z (ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 4)) * RealR.inv Bw)
      (RealR.mul_pos hε4 (RealR.inv_pos hBw_pos))
    obtain ⟨Nw, hNw⟩ := cexp_tendsto w (ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 4)) * RealR.inv Bz)
      (RealR.mul_pos hε4 (RealR.inv_pos hBz_pos))
    obtain ⟨Nzw, hNzw⟩ := cexp_tendsto (z + w) _ hε4
    obtain ⟨Nc, hNc⟩ := rexpPartial_cauchy
      (by have := RealR.add_le_add (Cplx.norm1_nonneg z) (Cplx.norm1_nonneg w); rwa [RealR.add_zero] at this)
      _ hε4
    let N := max (max (max Nw0 Nz) Nw) (max Nzw Nc)
    have hNw0' : Nw0 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)) (Nat.le_refl N)
    have hNz' : Nz ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
    have hNw' : Nw ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hNzw' : Nzw ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hNc' : Nc ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    -- Triangle inequality: cexp z * cexp w - cexp (z + w)
    -- = cexp z * (cexp w - Sw) + (cexp z - Sz) * Sw + (Sz * Sw - Szw) + (Szw - cexp (z+w))
    have hdecomp : cexp z * cexp w - cexp (z + w) =
        (cexp z * (cexp w - expPartial w N) + (cexp z - expPartial z N) * expPartial w N) +
        ((expPartial z N * expPartial w N - expPartial (z + w) N) + (expPartial (z + w) N - cexp (z + w))) := by
      have ht1 : cexp z * (cexp w - expPartial w N) + (cexp z - expPartial z N) * expPartial w N =
                 cexp z * cexp w - expPartial z N * expPartial w N := by
        rw [Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg,
            Cplx.mul_add, Cplx.add_mul, Cplx.mul_neg, Cplx.neg_mul,
            Cplx.add_assoc, ← Cplx.add_assoc (-(cexp z * expPartial w N)),
            Cplx.neg_add_cancel, Cplx.zero_add]
      have ht2 : (expPartial z N * expPartial w N - expPartial (z + w) N) + (expPartial (z + w) N - cexp (z + w)) =
                 expPartial z N * expPartial w N - cexp (z + w) := by
        rw [Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg,
            Cplx.add_assoc, ← Cplx.add_assoc (-expPartial (z + w) N), Cplx.neg_add_cancel, Cplx.zero_add]
      rw [ht1, ht2, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg,
          Cplx.add_assoc, ← Cplx.add_assoc (-(expPartial z N * expPartial w N)),
          Cplx.neg_add_cancel, Cplx.zero_add]
    rw [hdecomp]
    have hb1 : Cplx.norm1 (cexp z * (cexp w - expPartial w N)) < ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 4)) := by
      have hle1 := Cplx.norm1_mul (cexp z) (cexp w - expPartial w N)
      have hsub : Cplx.norm1 (cexp w - expPartial w N) = Cplx.norm1 (expPartial w N - cexp w) := by
        rw [← Cplx.norm1_neg (cexp w - expPartial w N)]
        congr 1; rw [Cplx.sub_eq_add_neg, Cplx.neg_add, Cplx.neg_neg, Cplx.add_comm, ← Cplx.sub_eq_add_neg]
      rw [hsub] at hle1
      have hBz_ge : Cplx.norm1 (cexp z) ≤ Bz := by
        have := RealR.add_le_add_left RealR.zero_lt_one.1 (Cplx.norm1 (cexp z)); rwa [RealR.add_zero] at this
      have hle2 := RealR.mul_le_mul_of_nonneg_right hBz_ge (Cplx.norm1_nonneg (expPartial w N - cexp w))
      have hlt := RealR.mul_lt_mul_of_pos_right (hNw N hNw') hBz_pos
      rw [RealR.mul_assoc, RealR.inv_mul_cancel (fun h => hBz_pos.2 h.symm), RealR.mul_one,
          RealR.mul_comm _ Bz] at hlt
      exact RealR.lt_of_le_of_lt (RealR.le_trans hle1 hle2) hlt
    have hb2 : Cplx.norm1 ((cexp z - expPartial z N) * expPartial w N) < ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 4)) := by
      have hle1 := Cplx.norm1_mul (cexp z - expPartial z N) (expPartial w N)
      have hsub : Cplx.norm1 (cexp z - expPartial z N) = Cplx.norm1 (expPartial z N - cexp z) := by
        rw [← Cplx.norm1_neg (cexp z - expPartial z N)]
        congr 1; rw [Cplx.sub_eq_add_neg, Cplx.neg_add, Cplx.neg_neg, Cplx.add_comm, ← Cplx.sub_eq_add_neg]
      rw [hsub] at hle1
      have hle2 := RealR.mul_le_mul_of_nonneg_left (hBw N hNw0') (Cplx.norm1_nonneg (expPartial z N - cexp z))
      have hlt := RealR.mul_lt_mul_of_pos_right (hNz N hNz') hBw_pos
      rw [RealR.mul_assoc, RealR.inv_mul_cancel (fun h => hBw_pos.2 h.symm), RealR.mul_one] at hlt
      exact RealR.lt_of_le_of_lt (RealR.le_trans hle1 hle2) hlt
    have hb3 : Cplx.norm1 (expPartial z N * expPartial w N - expPartial (z + w) N) < ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 4)) := by
      have h1 := cexp_prod_diff_bound z w N
      have h2 := hNc (2 * N) N (by omega) hNc'
      exact RealR.lt_of_le_of_lt h1 (RealR.lt_of_le_of_lt (RealR.le_abs_self _) h2)
    have hb4 : Cplx.norm1 (expPartial (z + w) N - cexp (z + w)) < ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 4)) :=
      hNzw N hNzw'
    have h4 : ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 4)) + ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 4)) =
              ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) := by
      rw [← RealR.mul_add, ← RealR.ofRat_add]
      have := RatQ.quarter_add_quarter 1
      rw [RatQ.one_mul, RatQ.one_mul] at this
      rw [this]
    have hsum1 := RealR.lt_of_le_of_lt (Cplx.norm1_add _ _) (RealR.add_lt_add hb1 hb2)
    have hsum2 := RealR.lt_of_le_of_lt (Cplx.norm1_add _ _) (RealR.add_lt_add hb3 hb4)
    rw [h4] at hsum1 hsum2
    have htot := RealR.lt_of_le_of_lt (Cplx.norm1_add _ _) (RealR.add_lt_add hsum1 hsum2)
    rwa [RealR.half_add_half] at htot
  have hnorm0 : Cplx.norm1 (cexp z * cexp w - cexp (z + w)) = 0 := by
    refine RealR.le_antisymm ?_ (Cplx.norm1_nonneg _)
    exact Classical.byContradiction fun hnot =>
      (hzero _ (RealR.lt_iff_not_le.mpr hnot)).2 rfl
  have hre0 : (cexp z * cexp w - cexp (z + w)).re = 0 := by
    have hle : RealR.abs (cexp z * cexp w - cexp (z + w)).re ≤ 0 :=
      hnorm0 ▸ Cplx.abs_re_le_norm1 _
    obtain ⟨h1, h2⟩ := RealR.abs_le.mp hle
    rw [RealR.neg_zero] at h1; exact RealR.le_antisymm h2 h1
  have him0 : (cexp z * cexp w - cexp (z + w)).im = 0 := by
    have hle : RealR.abs (cexp z * cexp w - cexp (z + w)).im ≤ 0 :=
      hnorm0 ▸ Cplx.abs_im_le_norm1 _
    obtain ⟨h1, h2⟩ := RealR.abs_le.mp hle
    rw [RealR.neg_zero] at h1; exact RealR.le_antisymm h2 h1
  have hdiff0 : cexp z * cexp w - cexp (z + w) = 0 := Cplx.ext hre0 him0
  have := congrArg (· + cexp (z + w)) hdiff0
  rw [Cplx.sub_eq_add_neg, Cplx.add_assoc, Cplx.neg_add_cancel, Cplx.add_zero, Cplx.zero_add] at this
  exact this.symm

/-! ### Section 3c: Real Exponential Properties and Complex Differentiability of `cexp` -/

theorem rexp_add (x y : RealR) : rexp (x + y) = rexp x * rexp y := by
  have h := congrArg Cplx.re (cexp_add (Cplx.ofReal x) (Cplx.ofReal y))
  rw [← Cplx.ofReal_add, cexp_ofReal, cexp_ofReal, cexp_ofReal, ← Cplx.ofReal_mul] at h
  exact h

theorem rexp_ge_partial {x : RealR} (hx : 0 ≤ x) (N : Nat) : rexpPartial x N ≤ rexp x := by
  have hmono : ∀ n : Nat, N ≤ n → rexpPartial x N ≤ rexpPartial x n := by
    intro n hn
    have heq : n = N + (n - N) := by omega
    rw [heq]; unfold rexpPartial; rw [sumR_split]
    have hnn := sumR_nonneg (fun j => rexpTerm_nonneg hx (N + j)) (n - N)
    have := RealR.add_le_add_left hnn (sumR (rexpTerm x) N)
    rwa [RealR.add_zero] at this
  have hshift : RealR.Tendsto (fun k => rexpPartial x (N + k)) (rexp x) := fun ε hε => by
    obtain ⟨M, hM⟩ := rexp_tendsto x ε hε
    exact ⟨M, fun k hk => hM (N + k) (by omega)⟩
  exact RealR.ge_of_tendsto hshift (fun k => hmono (N + k) (by omega))

theorem rexp_ge_one {x : RealR} (hx : 0 ≤ x) : 1 ≤ rexp x := by
  have h1 : rexpPartial x 1 = 1 := by
    unfold rexpPartial; simp only [sumR, RealR.zero_add]
    unfold rexpTerm; simp only [fact, RealR.pow, RealR.mul_one]
    have h1 : RealR.ofNat 1 = (1 : RealR) := rfl
    have := RealR.mul_inv_cancel (a := (1 : RealR)) (fun h => RealR.zero_lt_one.2 h.symm)
    rw [RealR.one_mul] at this
    rw [h1, this]
  rw [← h1]; exact rexp_ge_partial hx 1

theorem rexp_pos (x : RealR) : 0 < rexp x := by
  cases RealR.le_total 0 x with
  | inl hx => exact RealR.lt_of_lt_of_le RealR.zero_lt_one (rexp_ge_one hx)
  | inr hx =>
    have hnx : 0 ≤ -x := by have := RealR.neg_le_neg hx; rwa [RealR.neg_zero] at this
    have hpos : 0 < rexp (-x) := RealR.lt_of_lt_of_le RealR.zero_lt_one (rexp_ge_one hnx)
    have hprod : rexp x * rexp (-x) = 1 := by
      rw [← rexp_add, RealR.add_neg_cancel, rexp_zero]
    rw [RealR.lt_iff_not_le]
    intro hle
    have hneg : 0 ≤ -rexp x := by have := RealR.neg_le_neg hle; rwa [RealR.neg_zero] at this
    have h1 : 0 ≤ (-rexp x) * rexp (-x) := RealR.mul_nonneg hneg hpos.1
    rw [RealR.neg_mul, hprod] at h1
    have h2 := RealR.add_le_add_left h1 1
    rw [RealR.add_zero, RealR.add_neg_cancel] at h2
    exact RealR.zero_lt_one.2 (RealR.le_antisymm RealR.zero_lt_one.1 h2)

theorem rexp_neg (x : RealR) : rexp (-x) = RealR.inv (rexp x) := by
  have hne : rexp x ≠ 0 := fun h => (rexp_pos x).2 h.symm
  have hprod : rexp x * rexp (-x) = 1 := by rw [← rexp_add, RealR.add_neg_cancel, rexp_zero]
  calc rexp (-x) = 1 * rexp (-x) := (RealR.one_mul _).symm
    _ = (RealR.inv (rexp x) * rexp x) * rexp (-x) := by rw [RealR.inv_mul_cancel hne]
    _ = RealR.inv (rexp x) * (rexp x * rexp (-x)) := RealR.mul_assoc _ _ _
    _ = RealR.inv (rexp x) := by rw [hprod, RealR.mul_one]

theorem rexp_mono {x y : RealR} (h : x ≤ y) : rexp x ≤ rexp y := by
  have hdiff : 0 ≤ y - x := by
    have := RealR.add_le_add_right h (-x); rwa [RealR.add_neg_cancel] at this
  have hge1 : 1 ≤ rexp (y - x) := rexp_ge_one hdiff
  have heq : y = x + (y - x) := by
    rw [RealR.sub_eq_add_neg, RealR.add_comm y, ← RealR.add_assoc, RealR.add_neg_cancel, RealR.zero_add]
  conv => rhs; rw [heq, rexp_add]
  have := RealR.mul_le_mul_of_nonneg_left hge1 (rexp_pos x).1
  rwa [RealR.mul_one] at this

theorem rexp_one_ge_two : RealR.ofNat 2 ≤ rexp 1 := by
  have h2 : rexpPartial 1 2 = RealR.ofNat 2 := by
    unfold rexpPartial; simp only [sumR, RealR.zero_add]
    unfold rexpTerm; simp only [fact, RealR.pow, RealR.mul_one]
    have h1inv : RealR.inv (RealR.ofNat 1) = 1 := by
      have h1 : RealR.ofNat 1 = (1 : RealR) := rfl
      have := RealR.mul_inv_cancel (a := (1 : RealR)) (fun h => RealR.zero_lt_one.2 h.symm)
      rw [RealR.one_mul] at this
      rw [h1, this]
    rw [h1inv]; exact (RealR.ofNat_add 1 1).symm
  rw [← h2]; exact rexp_ge_partial RealR.zero_lt_one.1 2

theorem fact_ge_two_pow : ∀ k : Nat, 2 ^ k ≤ fact (k + 1)
  | 0 => by decide
  | k + 1 => by
    have ih := fact_ge_two_pow k
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1, fact]
    have h2 : 2 ≤ k + 2 := by omega
    exact Nat.mul_le_mul h2 ih

theorem rexpPartial_one_le_three (n : Nat) : rexpPartial 1 n ≤ RealR.ofNat 3 := by
  let half := RealR.ofRat (RatQ.inv (RatQ.ofNat 2))
  have hhalf_pos : 0 < half := RealR.ofRat_lt (RatQ.inv_pos (RatQ.ofNat_pos (n := 2) (by omega)))
  have hhalf2 : RealR.ofNat 2 * half = 1 := by
    change RealR.ofRat (RatQ.ofNat 2) * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) = 1
    rw [← RealR.ofRat_mul, RatQ.mul_inv_cancel (fun h => (RatQ.ofNat_pos (n := 2) (by omega)).2 h.symm)]
    rfl
  have hpow1 : ∀ m : Nat, RealR.pow 1 m = 1 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [RealR.pow, ih, RealR.mul_one]
  have hpow2 : ∀ m : Nat, RealR.ofNat (2 ^ m) = RealR.pow (RealR.ofNat 2) m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.pow_succ, RealR.ofNat_mul, ih, RealR.pow]
  have hprod : ∀ m : Nat, RealR.pow half m * RealR.pow (RealR.ofNat 2) m = 1 := fun m => by
    induction m with
    | zero => exact RealR.mul_one 1
    | succ m ih =>
      rw [RealR.pow, RealR.pow]
      calc RealR.pow half m * half * (RealR.pow (RealR.ofNat 2) m * RealR.ofNat 2)
          = (RealR.pow half m * RealR.pow (RealR.ofNat 2) m) * (RealR.ofNat 2 * half) := by
            rw [RealR.mul_assoc, RealR.mul_assoc, RealR.mul_comm half,
                RealR.mul_assoc (RealR.pow (RealR.ofNat 2) m), RealR.mul_comm (RealR.ofNat 2),
                ← RealR.mul_assoc, RealR.mul_comm half (RealR.ofNat 2)]
        _ = 1 := by rw [ih, hhalf2, RealR.mul_one]
  have hinv_two_pow : ∀ m : Nat, RealR.inv (RealR.ofNat (2 ^ m)) = RealR.pow half m := fun m => by
    rw [hpow2 m]
    have hne : RealR.pow (RealR.ofNat 2) m ≠ 0 :=
      fun h => (RealR.pow_pos (RealR.ofNat_pos (n := 2) (by omega)) m).2 h.symm
    calc RealR.inv (RealR.pow (RealR.ofNat 2) m)
        = 1 * RealR.inv (RealR.pow (RealR.ofNat 2) m) := (RealR.one_mul _).symm
      _ = (RealR.pow half m * RealR.pow (RealR.ofNat 2) m) * RealR.inv (RealR.pow (RealR.ofNat 2) m) := by
          rw [hprod m]
      _ = RealR.pow half m * (RealR.pow (RealR.ofNat 2) m * RealR.inv (RealR.pow (RealR.ofNat 2) m)) :=
          RealR.mul_assoc _ _ _
      _ = RealR.pow half m := by rw [RealR.mul_inv_cancel hne, RealR.mul_one]
  cases n with
  | zero => exact (RealR.ofNat_pos (n := 3) (by omega)).1
  | succ k =>
    unfold rexpPartial
    rw [show k + 1 = 1 + k from by omega, sumR_split]
    have hhead : sumR (rexpTerm 1) 1 = 1 := by
      simp only [sumR, RealR.zero_add]; unfold rexpTerm
      simp only [fact, RealR.pow, RealR.mul_one]
      have h1 : RealR.ofNat 1 = (1 : RealR) := rfl
      have := RealR.mul_inv_cancel (a := (1 : RealR)) (fun h => RealR.zero_lt_one.2 h.symm)
      rw [RealR.one_mul] at this; rw [h1, this]
    rw [hhead]
    have hterm : ∀ j : Nat, rexpTerm 1 (1 + j) ≤ RealR.pow half j := by
      intro j
      unfold rexpTerm; rw [hpow1, RealR.mul_one, ← hinv_two_pow j]
      have hpos : (0 : RealR) < RealR.ofNat (2 ^ j) := RealR.ofNat_pos (Nat.pow_pos (by omega))
      have hle : RealR.ofNat (2 ^ j) ≤ RealR.ofNat (fact (1 + j)) := by
        rw [Nat.add_comm 1 j]; exact RealR.ofNat_le (fact_ge_two_pow j)
      exact RealR.inv_le_inv hpos hle
    have hsum_geom : sumR (fun j => RealR.pow half j) k ≤ RealR.ofNat 2 := by
      have hclosed : ∀ m : Nat, sumR (fun j => RealR.pow half j) m + RealR.pow half m * RealR.ofNat 2 = RealR.ofNat 2 := by
        intro m; induction m with
        | zero => simp [sumR, RealR.pow, RealR.zero_add, RealR.one_mul]
        | succ m ih =>
          rw [sumR, RealR.pow, RealR.add_assoc]
          have hstep2 : RealR.pow half m + RealR.pow half m * half * RealR.ofNat 2 =
                        RealR.pow half m * RealR.ofNat 2 := by
            rw [RealR.mul_assoc (RealR.pow half m), RealR.mul_comm half, hhalf2, RealR.mul_one]
            have h2eq : (RealR.ofNat 2 : RealR) = 1 + 1 := RealR.ofNat_add 1 1
            rw [h2eq, RealR.mul_add, RealR.mul_one]
          rw [hstep2, ih]
      have hnn : 0 ≤ RealR.pow half k * RealR.ofNat 2 :=
        RealR.mul_nonneg (RealR.pow_nonneg hhalf_pos.1 k) (RealR.ofNat_pos (n := 2) (by omega)).1
      have hle := RealR.add_le_add_left hnn (sumR (fun j => RealR.pow half j) k)
      rwa [RealR.add_zero, hclosed k] at hle
    have htail := RealR.le_trans (sumR_le hterm k) hsum_geom
    have h13 : (1 : RealR) + RealR.ofNat 2 = RealR.ofNat 3 := (RealR.ofNat_add 1 2).symm
    rw [← h13]; exact RealR.add_le_add_left htail 1

theorem rexp_one_le_three : rexp 1 ≤ RealR.ofNat 3 :=
  RealR.tendsto_le (rexp_tendsto 1) rexpPartial_one_le_three

theorem rexp_ofNat : ∀ m : Nat, rexp (RealR.ofNat m) = RealR.pow (rexp 1) m
  | 0 => rexp_zero
  | m + 1 => by
    rw [RealR.ofNat_add m 1, rexp_add, rexp_ofNat m, RealR.pow]; rfl

theorem cexp_sub_one_sub_le {h : Cplx} (hh : Cplx.norm1 h ≤ 1) :
    Cplx.norm1 (cexp h - 1 - h) ≤ Cplx.norm1 h * Cplx.norm1 h := by
  have hpart : ∀ n : Nat, 2 ≤ n →
      Cplx.norm1 (expPartial h n - 1 - h) ≤ Cplx.norm1 h * Cplx.norm1 h := by
    intro n hn
    have h2 : expPartial h 2 = 1 + h := by
      unfold expPartial; simp only [sumC, Cplx.zero_add]
      unfold expTerm; simp only [fact, Cplx.pow, Cplx.mul_one, Cplx.one_mul]
      have h1inv : RealR.inv (RealR.ofNat 1) = 1 := by
        have h1 : RealR.ofNat 1 = (1 : RealR) := rfl
        have := RealR.mul_inv_cancel (a := (1 : RealR)) (fun h => RealR.zero_lt_one.2 h.symm)
        rw [RealR.one_mul] at this; rw [h1, this]
      rw [h1inv, show Cplx.ofReal 1 = (1 : Cplx) from rfl, Cplx.one_mul]
    have hsub : expPartial h n - 1 - h = expPartial h n - expPartial h 2 := by
      rw [h2, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg,
          Cplx.neg_add, Cplx.add_assoc]
    rw [hsub]
    have hneq : n = 2 + (n - 2) := by omega
    rw [hneq]
    have h1 := expPartial_diff_norm1 h 2 (n - 2)
    have hr := Cplx.norm1_nonneg h
    -- Show rexpPartial r (2 + k) - rexpPartial r 2 ≤ r * r * (rexpPartial 1 (2 + k) - rexpPartial 1 2) ≤ r * r * 1
    have htail_r : rexpPartial (Cplx.norm1 h) (2 + (n - 2)) - rexpPartial (Cplx.norm1 h) 2 ≤
                   (Cplx.norm1 h * Cplx.norm1 h) * (rexpPartial 1 (2 + (n - 2)) - rexpPartial 1 2) := by
      unfold rexpPartial
      rw [sumR_split (rexpTerm (Cplx.norm1 h)) 2 (n - 2), RealR.sub_eq_add_neg,
          RealR.add_comm (sumR (rexpTerm (Cplx.norm1 h)) 2), RealR.add_assoc,
          RealR.add_neg_cancel, RealR.add_zero]
      rw [sumR_split (rexpTerm 1) 2 (n - 2), RealR.sub_eq_add_neg,
          RealR.add_comm (sumR (rexpTerm 1) 2), RealR.add_assoc,
          RealR.add_neg_cancel, RealR.add_zero]
      rw [← sumR_mul_left]
      apply sumR_le; intro j
      unfold rexpTerm
      have hpow_le : RealR.pow (Cplx.norm1 h) (2 + j) ≤ Cplx.norm1 h * Cplx.norm1 h := by
        rw [RealR.pow_add]
        have hpow2 : RealR.pow (Cplx.norm1 h) 2 = Cplx.norm1 h * Cplx.norm1 h := by
          simp [RealR.pow, RealR.one_mul]
        have hpowj : RealR.pow (Cplx.norm1 h) j ≤ 1 := by
          induction j with
          | zero => exact RealR.le_refl 1
          | succ j ih =>
            rw [RealR.pow]
            exact RealR.le_trans (RealR.mul_le_mul_of_nonneg_right ih hr) (by rwa [RealR.one_mul])
        rw [hpow2]
        have := RealR.mul_le_mul_of_nonneg_left hpowj (RealR.mul_nonneg hr hr)
        rwa [RealR.mul_one] at this
      have hpow1 : ∀ m : Nat, RealR.pow 1 m = 1 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [RealR.pow, ih, RealR.mul_one]
      rw [hpow1, RealR.mul_one, RealR.mul_comm (Cplx.norm1 h * Cplx.norm1 h)]
      exact RealR.mul_le_mul_of_nonneg_left hpow_le
        (RealR.inv_pos (RealR.ofNat_pos (fact_pos (2 + j)))).1
    have hrem : rexpPartial 1 (2 + (n - 2)) - rexpPartial 1 2 ≤ 1 := by
      have h3 := rexpPartial_one_le_three (2 + (n - 2))
      have h2eq : rexpPartial 1 2 = RealR.ofNat 2 := by
        unfold rexpPartial; simp only [sumR, RealR.zero_add]
        unfold rexpTerm; simp only [fact, RealR.pow, RealR.mul_one]
        have h1inv : RealR.inv (RealR.ofNat 1) = 1 := by
          have h1 : RealR.ofNat 1 = (1 : RealR) := rfl
          have := RealR.mul_inv_cancel (a := (1 : RealR)) (fun h => RealR.zero_lt_one.2 h.symm)
          rw [RealR.one_mul] at this; rw [h1, this]
        rw [h1inv]; exact (RealR.ofNat_add 1 1).symm
      rw [h2eq]
      have := RealR.add_le_add_right h3 (-RealR.ofNat 2)
      have h32 : RealR.ofNat 3 + -RealR.ofNat 2 = 1 := by
        rw [show RealR.ofNat 3 = 1 + RealR.ofNat 2 from (RealR.ofNat_add 1 2).symm,
            RealR.add_assoc, RealR.add_neg_cancel, RealR.add_zero]
      rwa [h32] at this
    have hmul := RealR.mul_le_mul_of_nonneg_left hrem (RealR.mul_nonneg hr hr)
    rw [RealR.mul_one] at hmul
    exact RealR.le_trans h1 (RealR.le_trans htail_r hmul)
  -- Pass to the limit n → ∞
  exact Classical.byContradiction fun hnot => by
    have hgt : Cplx.norm1 h * Cplx.norm1 h < Cplx.norm1 (cexp h - 1 - h) := RealR.lt_iff_not_le.mpr hnot
    have hε : 0 < Cplx.norm1 (cexp h - 1 - h) - Cplx.norm1 h * Cplx.norm1 h := by
      have := RealR.add_lt_add_right hgt (-(Cplx.norm1 h * Cplx.norm1 h))
      rwa [RealR.add_neg_cancel] at this
    obtain ⟨N, hN⟩ := cexp_tendsto h _ hε
    let n := max N 2
    have h1 := hpart n (Nat.le_max_right _ _)
    have h2 := hN n (Nat.le_max_left _ _)
    have hdecomp : cexp h - 1 - h = (expPartial h n - 1 - h) + -(expPartial h n - cexp h) := by
      calc cexp h - 1 - h
          = cexp h + (-1 + -h) := by rw [Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg, Cplx.add_assoc]
        _ = (expPartial h n + -expPartial h n) + cexp h + (-1 + -h) := by
            rw [Cplx.add_neg_cancel, Cplx.zero_add]
        _ = (expPartial h n + (-1 + -h)) + (-expPartial h n + cexp h) := by
            rw [Cplx.add_assoc (expPartial h n) (-expPartial h n),
                Cplx.add_assoc (expPartial h n), Cplx.add_comm (-expPartial h n + cexp h),
                ← Cplx.add_assoc (expPartial h n)]
        _ = (expPartial h n - 1 - h) + -(expPartial h n - cexp h) := by
            rw [Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg,
                Cplx.add_assoc (expPartial h n) (-1), Cplx.neg_add, Cplx.neg_neg]
    have htri : Cplx.norm1 (cexp h - 1 - h) ≤ Cplx.norm1 (expPartial h n - 1 - h) + Cplx.norm1 (expPartial h n - cexp h) := by
      conv => lhs; rw [hdecomp]
      have := Cplx.norm1_add (expPartial h n - 1 - h) (-(expPartial h n - cexp h))
      rwa [Cplx.norm1_neg] at this
    have hlt := RealR.lt_of_le_of_lt (RealR.le_trans htri (RealR.add_le_add_right h1 _))
      (RealR.add_lt_add_left h2 (Cplx.norm1 h * Cplx.norm1 h))
    rw [RealR.sub_eq_add_neg, RealR.add_comm (Cplx.norm1 (cexp h - 1 - h)),
        ← RealR.add_assoc, RealR.add_neg_cancel, RealR.zero_add] at hlt
    exact hlt.2 rfl

theorem cexp_diff_bound (z : Cplx) {h : Cplx} (hh : Cplx.norm1 h ≤ 1) :
    Cplx.norm1 (cexp (z + h) - cexp z - cexp z * h) ≤
    Cplx.norm1 (cexp z) * (Cplx.norm1 h * Cplx.norm1 h) := by
  have heq : cexp (z + h) - cexp z - cexp z * h = cexp z * (cexp h - 1 - h) := by
    rw [cexp_add, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg,
        Cplx.mul_add, Cplx.mul_add, Cplx.mul_neg, Cplx.mul_neg, Cplx.mul_one]
  rw [heq]
  exact RealR.le_trans (Cplx.norm1_mul _ _)
    (RealR.mul_le_mul_of_nonneg_left (cexp_sub_one_sub_le hh) (Cplx.norm1_nonneg _))

theorem rexp_continuous : RealR.Continuous rexp := by
  open Classical in
  intro c ε hε
  let M := RealR.ofNat 2 * rexp c + 1
  have hM_pos : 0 < M := RealR.lt_of_lt_of_le RealR.zero_lt_one
    (by have := RealR.add_le_add_right
          (RealR.mul_nonneg (RealR.ofNat_pos (n := 2) (by omega)).1 (rexp_pos c).1) 1
        rwa [RealR.zero_add] at this)
  let δ := if RealR.le (ε * RealR.inv M) 1 then ε * RealR.inv M else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split
    · exact RealR.mul_pos hε (RealR.inv_pos hM_pos)
    · exact RealR.zero_lt_one
  refine ⟨δ, hδ_pos, fun x hx => ?_⟩
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    split
    · assumption
    · exact RealR.le_refl 1
  have hδ_leM : δ ≤ ε * RealR.inv M := by
    dsimp only [δ]
    split
    · exact RealR.le_refl _
    · exact (RealR.lt_iff_not_le.mpr (by assumption)).1
  have hxh : RealR.abs (x - c) ≤ 1 := RealR.le_trans hx.1 hδ_le1
  have h1 : Cplx.norm1 (Cplx.ofReal (x - c)) ≤ 1 := by rwa [Cplx.norm1_ofReal]
  have hdiff := cexp_diff_bound (Cplx.ofReal c) h1
  have hxc : c + (x - c) = x := by
    rw [RealR.sub_eq_add_neg, RealR.add_comm x, ← RealR.add_assoc, RealR.add_neg_cancel, RealR.zero_add]
  rw [← Cplx.ofReal_add, hxc, cexp_ofReal, cexp_ofReal, ← Cplx.ofReal_mul,
      ← Cplx.ofReal_sub, ← Cplx.ofReal_sub, Cplx.norm1_ofReal, Cplx.norm1_ofReal,
      Cplx.norm1_ofReal, RealR.abs_of_nonneg (rexp_pos c).1] at hdiff
  have habs : RealR.abs (rexp x - rexp c) ≤ rexp c * RealR.abs (x - c) + rexp c * (RealR.abs (x - c) * RealR.abs (x - c)) := by
    have heq : rexp x - rexp c = (rexp x - rexp c - rexp c * (x - c)) + rexp c * (x - c) := by
      rw [RealR.sub_eq_add_neg (rexp x - rexp c), RealR.add_assoc, RealR.neg_add_cancel, RealR.add_zero]
    have htri := RealR.abs_add (rexp x - rexp c - rexp c * (x - c)) (rexp c * (x - c))
    rw [← heq, RealR.abs_mul, RealR.abs_of_nonneg (rexp_pos c).1, RealR.add_comm] at htri
    exact RealR.le_trans htri (RealR.add_le_add_left hdiff _)
  have hsq_le : RealR.abs (x - c) * RealR.abs (x - c) ≤ RealR.abs (x - c) := by
    have := RealR.mul_le_mul_of_nonneg_left hxh (RealR.abs_nonneg (x - c))
    rwa [RealR.mul_one] at this
  have h2 : rexp c * RealR.abs (x - c) + rexp c * (RealR.abs (x - c) * RealR.abs (x - c)) ≤
            M * RealR.abs (x - c) := by
    have ha := RealR.add_le_add_left (RealR.mul_le_mul_of_nonneg_left hsq_le (rexp_pos c).1) (rexp c * RealR.abs (x - c))
    have h2e : rexp c * RealR.abs (x - c) + rexp c * RealR.abs (x - c) =
               (RealR.ofNat 2 * rexp c) * RealR.abs (x - c) := by
      rw [show RealR.ofNat 2 = (1 : RealR) + 1 from RealR.ofNat_add 1 1,
          RealR.add_mul, RealR.one_mul, RealR.add_mul]
    rw [h2e] at ha
    have hM_ge : RealR.ofNat 2 * rexp c ≤ M := by
      have := RealR.add_le_add_left RealR.zero_lt_one.1 (RealR.ofNat 2 * rexp c)
      rwa [RealR.add_zero] at this
    exact RealR.le_trans ha (RealR.mul_le_mul_of_nonneg_right hM_ge (RealR.abs_nonneg _))
  have hlt := RealR.mul_lt_mul_of_pos_right (RealR.lt_of_lt_of_le hx hδ_leM) hM_pos
  rw [RealR.mul_assoc, RealR.inv_mul_cancel (fun h => hM_pos.2 h.symm), RealR.mul_one,
      RealR.mul_comm _ M] at hlt
  exact RealR.lt_of_le_of_lt (RealR.le_trans habs h2) hlt

/-! ## Section 4: The Counterexample Entire Map on `C^2` for Fornæss–Sibony Q2.15 -/

abbrev C2 : Type := Cplx × Cplx

namespace C2

def add (p q : C2) : C2 := (p.1 + q.1, p.2 + q.2)
def sub (p q : C2) : C2 := (p.1 - q.1, p.2 - q.2)
def smul (c : Cplx) (p : C2) : C2 := (c * p.1, c * p.2)
def normSq (p : C2) : RealR := Cplx.normSq p.1 + Cplx.normSq p.2
def distSq (p q : C2) : RealR := normSq (sub p q)
def norm1 (p : C2) : RealR := Cplx.norm1 p.1 + Cplx.norm1 p.2

theorem norm1_nonneg (p : C2) : 0 ≤ norm1 p := by
  have := RealR.add_le_add (Cplx.norm1_nonneg p.1) (Cplx.norm1_nonneg p.2)
  rwa [RealR.add_zero] at this

theorem normSq_nonneg (p : C2) : 0 ≤ normSq p := by
  have := RealR.add_le_add (Cplx.normSq_nonneg p.1) (Cplx.normSq_nonneg p.2)
  rwa [RealR.add_zero] at this

theorem norm1_sq_le_four_normSq (p : C2) : norm1 p * norm1 p ≤ RealR.ofNat 4 * normSq p := by
  unfold norm1 normSq
  let a := Cplx.norm1 p.1
  let b := Cplx.norm1 p.2
  change (a + b) * (a + b) ≤ RealR.ofNat 4 * (Cplx.normSq p.1 + Cplx.normSq p.2)
  have hsq : 0 ≤ (a - b) * (a - b) := Cplx.sq_nonneg _
  have hab : a * b + b * a ≤ a * a + b * b := by
    have hexp : (a - b) * (a - b) = (a * a + b * b) - (a * b + b * a) := by
      rw [RealR.sub_eq_add_neg, RealR.add_mul, RealR.mul_add, RealR.mul_add,
          RealR.mul_neg, RealR.neg_mul, RealR.mul_neg, RealR.neg_mul, RealR.neg_neg,
          RealR.sub_eq_add_neg, RealR.neg_add, RealR.add_assoc, RealR.add_assoc,
          RealR.add_comm (-(a * b)), RealR.add_assoc, RealR.add_comm (b * b),
          ← RealR.add_assoc (-(b * a)), RealR.add_comm (-(b * a)), RealR.add_comm _ (b * b)]
    rw [hexp] at hsq
    have := RealR.add_le_add_right hsq (a * b + b * a)
    rwa [RealR.zero_add, RealR.sub_eq_add_neg, RealR.add_assoc, RealR.neg_add_cancel, RealR.add_zero] at this
  have h1 : (a + b) * (a + b) ≤ RealR.ofNat 2 * (a * a + b * b) := by
    rw [RealR.add_mul, RealR.mul_add, RealR.mul_add,
        show RealR.ofNat 2 = (1 : RealR) + 1 from RealR.ofNat_add 1 1,
        RealR.add_mul, RealR.one_mul]
    have htot := RealR.add_le_add_left hab (a * a + b * b)
    have hlhs : (a * a + a * b) + (b * a + b * b) = (a * a + b * b) + (a * b + b * a) := by
      rw [RealR.add_assoc, RealR.add_assoc, RealR.add_comm (b * b), RealR.add_assoc,
          RealR.add_comm (b * a), ← RealR.add_assoc (a * b)]
    rwa [← hlhs] at htot
  have h2 : a * a + b * b ≤ RealR.ofNat 2 * (Cplx.normSq p.1 + Cplx.normSq p.2) := by
    rw [RealR.mul_add]
    exact RealR.add_le_add (Cplx.norm1_sq_le_two_normSq p.1) (Cplx.norm1_sq_le_two_normSq p.2)
  have h3 := RealR.mul_le_mul_of_nonneg_left h2 (RealR.ofNat_pos (n := 2) (by omega)).1
  rw [← RealR.mul_assoc, ← RealR.ofNat_mul] at h3
  exact RealR.le_trans h1 h3

end C2

/-! ### Dynamical and Holomorphicity Definitions -/

def IsComplexLinear (L : C2 → C2) : Prop :=
  (∀ u v : C2, L (C2.add u v) = C2.add (L u) (L v)) ∧
  (∀ c : Cplx, ∀ u : C2, L (C2.smul c u) = C2.smul c (L u))

def HasComplexFrechetDerivAt (G : C2 → C2) (L : C2 → C2) (p : C2) : Prop :=
  IsComplexLinear L ∧
  ∀ ε : RealR, 0 < ε → ∃ δ : RealR, 0 < δ ∧
    ∀ h : C2, C2.normSq h < δ * δ →
      C2.normSq (C2.sub (C2.sub (G (C2.add p h)) (G p)) (L h)) ≤ (ε * ε) * C2.normSq h

def IsEntire (G : C2 → C2) : Prop :=
  ∀ p : C2, ∃ L : C2 → C2, HasComplexFrechetDerivAt G L p

def iter (G : C2 → C2) : Nat → C2 → C2
  | 0, p => p
  | n + 1, p => G (iter G n p)

def IsNonwandering (G : C2 → C2) (p : C2) : Prop :=
  ∀ ε : RealR, 0 < ε → ∃ n : Nat, 1 < n ∧ ∃ q : C2,
    C2.distSq q p < ε * ε ∧ C2.distSq (iter G n q) p < ε * ε

def IsPeriodic (G : C2 → C2) (p : C2) : Prop :=
  ∃ n : Nat, 0 < n ∧ iter G n p = p

def IsRecurrent (G : C2 → C2) (p : C2) : Prop :=
  ∃ seq : Nat → Nat, (∀ i, 0 < seq i) ∧ (∀ M, ∃ i, M ≤ seq i) ∧
    ∀ ε : RealR, 0 < ε → ∃ I : Nat, ∀ i, I ≤ i → C2.distSq (iter G (seq i) p) p < ε * ε

def IsSiegelSet (G : C2 → C2) (X : C2 → Prop) : Prop :=
  ∃ seq : Nat → Nat, (∀ i, 0 < seq i) ∧ (∀ M, ∃ i, M ≤ seq i) ∧
    ∀ p : C2, X p → ∀ ε : RealR, 0 < ε → ∃ I : Nat, ∀ i, I ≤ i →
      C2.distSq (iter G (seq i) p) p < ε * ε

def InClosure (S : C2 → Prop) (p : C2) : Prop :=
  ∀ ε : RealR, 0 < ε → ∃ q : C2, S q ∧ C2.distSq q p < ε * ε

/-! ### The Counterexample Map `F(z, w) = (z / 2, w + 1 - z * exp(w^2))` -/

noncomputable def F (p : C2) : C2 :=
  (Cplx.ofRat (RatQ.inv (RatQ.ofNat 2)) * p.1,
   p.2 + 1 - p.1 * cexp (p.2 * p.2))

noncomputable def DF (p : C2) (h : C2) : C2 :=
  (Cplx.ofRat (RatQ.inv (RatQ.ofNat 2)) * h.1,
   -(cexp (p.2 * p.2)) * h.1 + (1 - Cplx.ofNat 2 * p.1 * p.2 * cexp (p.2 * p.2)) * h.2)

theorem DF_linear (p : C2) : IsComplexLinear (DF p) := by
  constructor
  · intro u v
    unfold DF C2.add
    apply Prod.ext <;> dsimp only
    · exact Cplx.mul_add _ _ _
    · rw [Cplx.mul_add, Cplx.mul_add, Cplx.add_assoc, Cplx.add_assoc,
          Cplx.add_comm (-(cexp (p.2 * p.2)) * v.1), Cplx.add_assoc,
          Cplx.add_comm ((1 - Cplx.ofNat 2 * p.1 * p.2 * cexp (p.2 * p.2)) * v.2)]
  · intro c u
    unfold DF C2.smul
    apply Prod.ext <;> dsimp only
    · rw [← Cplx.mul_assoc, Cplx.mul_comm (Cplx.ofRat (RatQ.inv (RatQ.ofNat 2))) c, Cplx.mul_assoc]
    · rw [Cplx.mul_add, ← Cplx.mul_assoc, Cplx.mul_comm (-(cexp (p.2 * p.2))) c, Cplx.mul_assoc,
          ← Cplx.mul_assoc (1 - Cplx.ofNat 2 * p.1 * p.2 * cexp (p.2 * p.2)),
          Cplx.mul_comm (1 - Cplx.ofNat 2 * p.1 * p.2 * cexp (p.2 * p.2)) c,
          Cplx.mul_assoc]

private theorem cplx_cancel (A B C X Y Z P Q R : Cplx) :
    (A - (X + Y + (Z + P) + Q + R)) - (B - X) - (-Y + (C - Z)) =
    (A - B - C) + (-P + -R + -Q) := by
  have h1 : A - (X + Y + (Z + P) + Q + R) = A + -X + -Y + -Z + (-P + -R + -Q) := by
    rw [Cplx.sub_eq_add_neg, Cplx.neg_add, Cplx.neg_add, Cplx.neg_add, Cplx.neg_add, Cplx.neg_add]
    calc A + (-X + -Y + (-Z + -P) + -Q + -R)
        = (A + (-X + -Y + (-Z + -P))) + (-Q + -R) := by
          rw [Cplx.add_assoc (-X + -Y + (-Z + -P)) (-Q) (-R), ← Cplx.add_assoc A]
      _ = ((A + (-X + -Y)) + (-Z + -P)) + (-R + -Q) := by
          rw [Cplx.add_comm (-Q) (-R), ← Cplx.add_assoc A (-X + -Y)]
      _ = (A + -X + -Y + -Z) + (-P + (-R + -Q)) := by
          rw [← Cplx.add_assoc A (-X) (-Y), ← Cplx.add_assoc (A + -X + -Y) (-Z) (-P),
              Cplx.add_assoc (A + -X + -Y + -Z) (-P)]
      _ = A + -X + -Y + -Z + (-P + -R + -Q) := by rw [← Cplx.add_assoc (-P) (-R) (-Q)]
  have h2 : -(B - X) = -B + X := by
    rw [Cplx.sub_eq_add_neg, Cplx.neg_add, Cplx.neg_neg]
  have h3 : -(-Y + (C - Z)) = Y + -C + Z := by
    rw [Cplx.sub_eq_add_neg, Cplx.neg_add, Cplx.neg_add, Cplx.neg_neg, Cplx.neg_neg, Cplx.add_assoc]
  rw [Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg, h1, h2, h3]
  have hX : (A + -X + -Y + -Z + (-P + -R + -Q)) + (-B + X) =
            (A + -B) + -Y + -Z + (-P + -R + -Q) := by
    calc (A + -X + -Y + -Z + (-P + -R + -Q)) + (-B + X)
        = ((A + -B) + (-X + X)) + -Y + -Z + (-P + -R + -Q) := by
          rw [Cplx.add_comm (-B) X, ← Cplx.add_assoc, Cplx.add_assoc (A + -X + -Y + -Z),
              Cplx.add_comm (-P + -R + -Q) X, ← Cplx.add_assoc (A + -X + -Y + -Z),
              Cplx.add_assoc (A + -X + -Y) (-Z) X, Cplx.add_comm (-Z) X, ← Cplx.add_assoc (A + -X + -Y),
              Cplx.add_assoc (A + -X) (-Y) X, Cplx.add_comm (-Y) X, ← Cplx.add_assoc (A + -X),
              Cplx.add_assoc A (-X) X]
          rw [Cplx.add_assoc (A + (-X + X) + -Y + -Z), Cplx.add_comm (-P + -R + -Q) (-B),
              ← Cplx.add_assoc (A + (-X + X) + -Y + -Z), Cplx.add_assoc (A + (-X + X) + -Y) (-Z) (-B),
              Cplx.add_comm (-Z) (-B), ← Cplx.add_assoc (A + (-X + X) + -Y),
              Cplx.add_assoc (A + (-X + X)) (-Y) (-B), Cplx.add_comm (-Y) (-B),
              ← Cplx.add_assoc (A + (-X + X)), Cplx.add_assoc A (-X + X) (-B),
              Cplx.add_comm (-X + X) (-B), ← Cplx.add_assoc A (-B)]
      _ = (A + -B) + -Y + -Z + (-P + -R + -Q) := by
          rw [Cplx.neg_add_cancel, Cplx.add_zero]
  rw [hX]
  calc ((A + -B) + -Y + -Z + (-P + -R + -Q)) + (Y + -C + Z)
      = ((A + -B) + (-Y + Y) + (-Z + Z) + -C) + (-P + -R + -Q) := by
        rw [← Cplx.add_assoc, ← Cplx.add_assoc,
            Cplx.add_assoc ((A + -B) + -Y + -Z) (-P + -R + -Q) Y, Cplx.add_comm (-P + -R + -Q) Y,
            ← Cplx.add_assoc ((A + -B) + -Y + -Z), Cplx.add_assoc ((A + -B) + -Y) (-Z) Y,
            Cplx.add_comm (-Z) Y, ← Cplx.add_assoc ((A + -B) + -Y), Cplx.add_assoc (A + -B) (-Y) Y,
            Cplx.add_assoc (((A + -B) + (-Y + Y) + -Z) + (-P + -R + -Q)) (-C) Z,
            Cplx.add_comm (-C) Z, ← Cplx.add_assoc (((A + -B) + (-Y + Y) + -Z) + (-P + -R + -Q)),
            Cplx.add_assoc ((A + -B) + (-Y + Y) + -Z) (-P + -R + -Q) Z, Cplx.add_comm (-P + -R + -Q) Z,
            ← Cplx.add_assoc ((A + -B) + (-Y + Y) + -Z), Cplx.add_assoc ((A + -B) + (-Y + Y)) (-Z) Z,
            Cplx.add_assoc ((A + -B) + (-Y + Y) + (-Z + Z)) (-P + -R + -Q) (-C),
            Cplx.add_comm (-P + -R + -Q) (-C), ← Cplx.add_assoc ((A + -B) + (-Y + Y) + (-Z + Z))]
    _ = (A - B - C) + (-P + -R + -Q) := by
        rw [Cplx.neg_add_cancel, Cplx.add_zero, Cplx.neg_add_cancel, Cplx.add_zero]; rfl

theorem F_entire : IsEntire F := by
  open Classical in
  intro p
  refine ⟨DF p, DF_linear p, fun ε hε => ?_⟩
  let z := p.1
  let w := p.2
  let E := cexp (w * w)
  let A := RealR.ofNat 2 * Cplx.norm1 w + 1
  have hA_ge1 : 1 ≤ A := by
    have := RealR.add_le_add_right
      (RealR.mul_nonneg (RealR.ofNat_pos (n := 2) (by omega)).1 (Cplx.norm1_nonneg w)) 1
    rwa [RealR.zero_add] at this
  have hA_pos : 0 < A := RealR.lt_of_lt_of_le RealR.zero_lt_one hA_ge1
  let K := (Cplx.norm1 z + 1) * Cplx.norm1 E * (1 + A * A) + Cplx.norm1 E * A + 1
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ (Cplx.norm1 z + 1) * Cplx.norm1 E * (1 + A * A) := by
      have hz1 : 0 ≤ Cplx.norm1 z + 1 := by
        have := RealR.add_le_add (Cplx.norm1_nonneg z) RealR.zero_lt_one.1; rwa [RealR.add_zero] at this
      have hA2 : 0 ≤ 1 + A * A := by
        have := RealR.add_le_add RealR.zero_lt_one.1 (RealR.mul_nonneg hA_pos.1 hA_pos.1)
        rwa [RealR.add_zero] at this
      exact RealR.mul_nonneg (RealR.mul_nonneg hz1 (Cplx.norm1_nonneg E)) hA2
    have h2 : 0 ≤ Cplx.norm1 E * A := RealR.mul_nonneg (Cplx.norm1_nonneg E) hA_pos.1
    have h12 : 0 ≤ (Cplx.norm1 z + 1) * Cplx.norm1 E * (1 + A * A) + Cplx.norm1 E * A := by
      have := RealR.add_le_add h1 h2; rwa [RealR.add_zero] at this
    exact RealR.lt_of_lt_of_le RealR.zero_lt_one
      (by have := RealR.add_le_add_right h12 1; rwa [RealR.zero_add] at this)
  let δ1 := RealR.inv (RealR.ofNat 2 * A)
  let δ2 := ε * RealR.inv (RealR.ofNat 4 * K)
  let δ := if RealR.le δ1 δ2 then δ1 else δ2
  have hδ1_pos : 0 < δ1 := RealR.inv_pos (RealR.mul_pos (RealR.ofNat_pos (n := 2) (by omega)) hA_pos)
  have hδ2_pos : 0 < δ2 := RealR.mul_pos hε (RealR.inv_pos (RealR.mul_pos (RealR.ofNat_pos (n := 4) (by omega)) hK_pos))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split
    · exact hδ1_pos
    · exact hδ2_pos
  have hδ_le1 : δ ≤ δ1 := by
    dsimp only [δ]; split
    · exact RealR.le_refl _
    · exact (RealR.lt_iff_not_le.mpr (by assumption)).1
  have hδ_le2 : δ ≤ δ2 := by
    dsimp only [δ]; split
    · assumption
    · exact RealR.le_refl _
  refine ⟨δ, hδ_pos, fun h hh => ?_⟩
  let dz := h.1
  let dw := h.2
  have hnorm1_sq : C2.norm1 h * C2.norm1 h ≤ RealR.ofNat 4 * (δ * δ) := by
    exact RealR.le_trans (C2.norm1_sq_le_four_normSq h)
      (RealR.mul_le_mul_of_nonneg_left hh.1 (RealR.ofNat_pos (n := 4) (by omega)).1)
  have hnorm1_le : C2.norm1 h ≤ RealR.ofNat 2 * δ := by
    exact Classical.byContradiction fun hnot => by
      have hgt : RealR.ofNat 2 * δ < C2.norm1 h := RealR.lt_iff_not_le.mpr hnot
      have h2δ_pos : 0 < RealR.ofNat 2 * δ := RealR.mul_pos (RealR.ofNat_pos (n := 2) (by omega)) hδ_pos
      have hsq_gt : (RealR.ofNat 2 * δ) * (RealR.ofNat 2 * δ) < C2.norm1 h * C2.norm1 h :=
        RealR.lt_trans (RealR.mul_lt_mul_of_pos_right hgt h2δ_pos)
          (RealR.mul_lt_mul_of_pos_left hgt (RealR.lt_trans h2δ_pos hgt))
      have h4eq : (RealR.ofNat 2 * δ) * (RealR.ofNat 2 * δ) = RealR.ofNat 4 * (δ * δ) := by
        rw [RealR.mul_assoc, RealR.mul_comm δ (RealR.ofNat 2 * δ), RealR.mul_assoc,
            ← RealR.mul_assoc (RealR.ofNat 2), ← RealR.ofNat_mul]
      rw [h4eq] at hsq_gt
      exact (RealR.lt_of_lt_of_le hsq_gt hnorm1_sq).2 rfl
  have hnorm1_leA : C2.norm1 h ≤ RealR.inv A := by
    have h1 := RealR.le_trans hnorm1_le
      (RealR.mul_le_mul_of_nonneg_left hδ_le1 (RealR.ofNat_pos (n := 2) (by omega)).1)
    have h2 : RealR.ofNat 2 * δ1 = RealR.inv A := by
      dsimp only [δ1]
      have h2ne : RealR.ofNat 2 ≠ 0 := fun h0 => (RealR.ofNat_pos (n := 2) (by omega)).2 h0.symm
      have hAne : A ≠ 0 := fun h0 => hA_pos.2 h0.symm
      have h2Ane : RealR.ofNat 2 * A ≠ 0 := fun h0 => (RealR.mul_pos (RealR.ofNat_pos (n := 2) (by omega)) hA_pos).2 h0.symm
      calc RealR.ofNat 2 * RealR.inv (RealR.ofNat 2 * A)
          = (RealR.ofNat 2 * RealR.inv (RealR.ofNat 2 * A)) * (A * RealR.inv A) := by
            rw [RealR.mul_inv_cancel hAne, RealR.mul_one]
        _ = ((RealR.ofNat 2 * A) * RealR.inv (RealR.ofNat 2 * A)) * RealR.inv A := by
            rw [← RealR.mul_assoc, RealR.mul_assoc (RealR.ofNat 2),
                RealR.mul_comm (RealR.inv (RealR.ofNat 2 * A)) A, ← RealR.mul_assoc (RealR.ofNat 2)]
        _ = RealR.inv A := by rw [RealR.mul_inv_cancel h2Ane, RealR.one_mul]
    rwa [h2] at h1
  have hinvA_le1 : RealR.inv A ≤ 1 := by
    have h1 := RealR.inv_le_inv RealR.zero_lt_one hA_ge1
    have h1inv : RealR.inv (1 : RealR) = 1 := by
      have := RealR.mul_inv_cancel (a := (1 : RealR)) (fun h0 => RealR.zero_lt_one.2 h0.symm)
      rwa [RealR.one_mul] at this
    rwa [h1inv] at h1
  have hdz_le : Cplx.norm1 dz ≤ C2.norm1 h := by
    unfold C2.norm1; have := RealR.add_le_add_left (Cplx.norm1_nonneg dw) (Cplx.norm1 dz)
    rwa [RealR.add_zero] at this
  have hdw_le : Cplx.norm1 dw ≤ C2.norm1 h := by
    unfold C2.norm1; have := RealR.add_le_add_right (Cplx.norm1_nonneg dz) (Cplx.norm1 dw)
    rwa [RealR.zero_add] at this
  have hdw_le1 : Cplx.norm1 dw ≤ 1 := RealR.le_trans hdw_le (RealR.le_trans hnorm1_leA hinvA_le1)
  have hdz_le1 : Cplx.norm1 dz ≤ 1 := RealR.le_trans hdz_le (RealR.le_trans hnorm1_leA hinvA_le1)
  -- First coordinate of error is 0
  have herr1 : (C2.sub (C2.sub (F (C2.add p h)) (F p)) (DF p h)).1 = 0 := by
    unfold C2.sub C2.add F DF
    dsimp only
    rw [Cplx.mul_add, Cplx.add_comm (Cplx.ofRat (RatQ.inv (RatQ.ofNat 2)) * p.1),
        Cplx.sub_eq_add_neg (_ + _), Cplx.add_assoc, Cplx.add_neg_cancel, Cplx.add_zero, Cplx.sub_self]
  -- Second coordinate of error
  let u := Cplx.ofNat 2 * w * dw + dw * dw
  have hw_sq : (w + dw) * (w + dw) = w * w + u := by
    dsimp only [u]
    rw [Cplx.add_mul, Cplx.mul_add, Cplx.mul_add, Cplx.mul_comm dw w,
        show Cplx.ofNat 2 = (1 : Cplx) + 1 from by unfold Cplx.ofNat; rw [RealR.ofNat_add 1 1, Cplx.ofReal_add]; rfl,
        Cplx.add_mul, Cplx.one_mul, Cplx.add_mul, Cplx.add_assoc, Cplx.add_assoc]
  have hu_bound : Cplx.norm1 u ≤ A * Cplx.norm1 dw := by
    dsimp only [u, A]
    have h2n : Cplx.norm1 (Cplx.ofNat 2) = RealR.ofNat 2 := by
      unfold Cplx.ofNat; rw [Cplx.norm1_ofReal, RealR.abs_of_nonneg (RealR.ofNat_pos (n := 2) (by omega)).1]
    have ht1 : Cplx.norm1 (Cplx.ofNat 2 * w * dw) ≤ RealR.ofNat 2 * Cplx.norm1 w * Cplx.norm1 dw := by
      refine RealR.le_trans (Cplx.norm1_mul _ _) ?_
      rw [← h2n]
      exact RealR.mul_le_mul_of_nonneg_right (Cplx.norm1_mul _ _) (Cplx.norm1_nonneg dw)
    have ht2 : Cplx.norm1 (dw * dw) ≤ 1 * Cplx.norm1 dw := by
      exact RealR.le_trans (Cplx.norm1_mul dw dw)
        (RealR.mul_le_mul_of_nonneg_right hdw_le1 (Cplx.norm1_nonneg dw))
    have hsum := RealR.le_trans (Cplx.norm1_add _ _) (RealR.add_le_add ht1 ht2)
    rwa [← RealR.add_mul] at hsum
  have hu_le1 : Cplx.norm1 u ≤ 1 := by
    have h1 := RealR.le_trans hu_bound (RealR.mul_le_mul_of_nonneg_left (RealR.le_trans hdw_le hnorm1_leA) hA_pos.1)
    have hAne : A ≠ 0 := fun h0 => hA_pos.2 h0.symm
    rwa [RealR.mul_inv_cancel hAne] at h1
  let R := cexp (w * w + u) - E - E * u
  have hR_bound : Cplx.norm1 R ≤ Cplx.norm1 E * (Cplx.norm1 u * Cplx.norm1 u) :=
    cexp_diff_bound (w * w) hu_le1
  have hcexp_eq : cexp ((w + dw) * (w + dw)) = E + E * u + R := by
    rw [hw_sq]; dsimp only [R]
    rw [Cplx.sub_eq_add_neg (cexp (w * w + u) - E), Cplx.sub_eq_add_neg,
        Cplx.add_comm (E + E * u), Cplx.add_assoc, Cplx.add_assoc,
        ← Cplx.add_assoc (-(E * u)), Cplx.add_comm (-(E * u)),
        Cplx.add_assoc E, Cplx.neg_add_cancel, Cplx.add_zero,
        Cplx.neg_add_cancel, Cplx.add_zero]
  have herr2 : (C2.sub (C2.sub (F (C2.add p h)) (F p)) (DF p h)).2 =
               -(z * (E * (dw * dw))) + -((z + dz) * R) + -(dz * (E * u)) := by
    unfold C2.sub C2.add F DF
    dsimp only
    change ((w + dw + 1 - (z + dz) * cexp ((w + dw) * (w + dw))) - (w + 1 - z * E)) -
           (-E * dz + (1 - Cplx.ofNat 2 * z * w * E) * dw) = _
    rw [hcexp_eq]
    have h1 : (w + dw + 1) - (w + 1) - 1 * dw = 0 := by
      rw [Cplx.one_mul, Cplx.sub_eq_add_neg, Cplx.sub_eq_add_neg, Cplx.neg_add,
          Cplx.add_assoc w dw 1, Cplx.add_comm dw 1, ← Cplx.add_assoc w 1 dw,
          Cplx.add_assoc (w + 1) dw, Cplx.add_comm dw (-w + -1),
          ← Cplx.add_assoc (w + 1), Cplx.add_assoc w 1, Cplx.add_comm 1 (-w + -1),
          Cplx.add_assoc (-w) (-1) 1, Cplx.neg_add_cancel, Cplx.add_zero,
          Cplx.add_neg_cancel, Cplx.zero_add, Cplx.add_neg_cancel]
    have h2 : z * (E * u) = Cplx.ofNat 2 * z * w * E * dw + z * (E * (dw * dw)) := by
      dsimp only [u]
      rw [Cplx.mul_add, Cplx.mul_add]
      congr 1
      calc z * (E * (Cplx.ofNat 2 * w * dw))
          = (z * (E * (Cplx.ofNat 2 * w))) * dw := by
            rw [← Cplx.mul_assoc E (Cplx.ofNat 2 * w) dw, ← Cplx.mul_assoc z _ dw]
        _ = (Cplx.ofNat 2 * z * w * E) * dw := by
            congr 1
            calc z * (E * (Cplx.ofNat 2 * w))
                = z * ((Cplx.ofNat 2 * w) * E) := by rw [Cplx.mul_comm E]
              _ = (z * (Cplx.ofNat 2 * w)) * E := (Cplx.mul_assoc _ _ _).symm
              _ = (Cplx.ofNat 2 * z * w) * E := by
                  congr 1
                  rw [Cplx.mul_comm z (Cplx.ofNat 2 * w), Cplx.mul_assoc (Cplx.ofNat 2),
                      Cplx.mul_comm w z, ← Cplx.mul_assoc (Cplx.ofNat 2)]
    have h3 : (z + dz) * (E + E * u + R) =
              z * E + dz * E + z * (E * u) + dz * (E * u) + (z + dz) * R := by
      rw [Cplx.mul_add (z + dz) (E + E * u) R, Cplx.mul_add (z + dz) E (E * u),
          Cplx.add_mul z dz E, Cplx.add_mul z dz (E * u), ← Cplx.add_assoc (z * E + dz * E)]
    have hrew : -E * dz + (1 - Cplx.ofNat 2 * z * w * E) * dw =
                -(dz * E) + (1 * dw - Cplx.ofNat 2 * z * w * E * dw) := by
      rw [Cplx.neg_mul, Cplx.mul_comm E dz, Cplx.sub_eq_add_neg, Cplx.add_mul, Cplx.neg_mul,
          ← Cplx.sub_eq_add_neg]
    rw [h3, h2, hrew, cplx_cancel, h1, Cplx.zero_add]
  -- Bound norm1 of herr2 by K * (C2.norm1 h)^2
  have herr2_norm1 : Cplx.norm1 (C2.sub (C2.sub (F (C2.add p h)) (F p)) (DF p h)).2 ≤
                     K * (C2.norm1 h * C2.norm1 h) := by
    rw [herr2]
    have ht1 : Cplx.norm1 (-(z * (E * (dw * dw)))) ≤
               (Cplx.norm1 z + 1) * Cplx.norm1 E * 1 * (C2.norm1 h * C2.norm1 h) := by
      rw [Cplx.norm1_neg, RealR.mul_one]
      have h1 := RealR.le_trans (Cplx.norm1_mul z (E * (dw * dw)))
        (RealR.mul_le_mul_of_nonneg_left
          (RealR.le_trans (Cplx.norm1_mul E (dw * dw))
            (RealR.mul_le_mul_of_nonneg_left (Cplx.norm1_mul dw dw) (Cplx.norm1_nonneg E)))
          (Cplx.norm1_nonneg z))
      rw [← RealR.mul_assoc] at h1
      have hz_le : Cplx.norm1 z ≤ Cplx.norm1 z + 1 := by
        have := RealR.add_le_add_left RealR.zero_lt_one.1 (Cplx.norm1 z); rwa [RealR.add_zero] at this
      have hdw2 : Cplx.norm1 dw * Cplx.norm1 dw ≤ C2.norm1 h * C2.norm1 h :=
        RealR.le_trans (RealR.mul_le_mul_of_nonneg_right hdw_le (Cplx.norm1_nonneg dw))
          (RealR.mul_le_mul_of_nonneg_left hdw_le (C2.norm1_nonneg h))
      exact RealR.le_trans h1 (RealR.le_trans
        (RealR.mul_le_mul_of_nonneg_right (RealR.mul_le_mul_of_nonneg_right hz_le (Cplx.norm1_nonneg E))
          (RealR.mul_nonneg (Cplx.norm1_nonneg dw) (Cplx.norm1_nonneg dw)))
        (RealR.mul_le_mul_of_nonneg_left hdw2
          (RealR.mul_nonneg (by have := RealR.add_le_add (Cplx.norm1_nonneg z) RealR.zero_lt_one.1; rwa [RealR.add_zero] at this)
            (Cplx.norm1_nonneg E))))
    have ht2 : Cplx.norm1 (-((z + dz) * R)) ≤
               (Cplx.norm1 z + 1) * Cplx.norm1 E * (A * A) * (C2.norm1 h * C2.norm1 h) := by
      rw [Cplx.norm1_neg]
      have hzd : Cplx.norm1 (z + dz) ≤ Cplx.norm1 z + 1 :=
        RealR.le_trans (Cplx.norm1_add z dz) (RealR.add_le_add_left hdz_le1 _)
      have hu2 : Cplx.norm1 u * Cplx.norm1 u ≤ (A * A) * (C2.norm1 h * C2.norm1 h) := by
        have h1 : Cplx.norm1 u ≤ A * C2.norm1 h :=
          RealR.le_trans hu_bound (RealR.mul_le_mul_of_nonneg_left hdw_le hA_pos.1)
        have h2 := RealR.le_trans (RealR.mul_le_mul_of_nonneg_right h1 (Cplx.norm1_nonneg u))
          (RealR.mul_le_mul_of_nonneg_left h1 (RealR.mul_nonneg hA_pos.1 (C2.norm1_nonneg h)))
        have h3 : (A * C2.norm1 h) * (A * C2.norm1 h) = (A * A) * (C2.norm1 h * C2.norm1 h) := by
          rw [RealR.mul_assoc, RealR.mul_comm (C2.norm1 h) (A * C2.norm1 h),
              RealR.mul_assoc A, ← RealR.mul_assoc A A]
        rwa [h3] at h2
      have hR' := RealR.le_trans hR_bound (RealR.mul_le_mul_of_nonneg_left hu2 (Cplx.norm1_nonneg E))
      have h1 := RealR.le_trans (Cplx.norm1_mul (z + dz) R)
        (RealR.le_trans (RealR.mul_le_mul_of_nonneg_right hzd (Cplx.norm1_nonneg R))
          (RealR.mul_le_mul_of_nonneg_left hR'
            (by have := RealR.add_le_add (Cplx.norm1_nonneg z) RealR.zero_lt_one.1; rwa [RealR.add_zero] at this)))
      rwa [← RealR.mul_assoc, ← RealR.mul_assoc] at h1
    have ht3 : Cplx.norm1 (-(dz * (E * u))) ≤
               Cplx.norm1 E * A * (C2.norm1 h * C2.norm1 h) := by
      rw [Cplx.norm1_neg]
      have hu' : Cplx.norm1 u ≤ A * C2.norm1 h :=
        RealR.le_trans hu_bound (RealR.mul_le_mul_of_nonneg_left hdw_le hA_pos.1)
      have h1 := RealR.le_trans (Cplx.norm1_mul dz (E * u))
        (RealR.mul_le_mul_of_nonneg_left
          (RealR.le_trans (Cplx.norm1_mul E u) (RealR.mul_le_mul_of_nonneg_left hu' (Cplx.norm1_nonneg E)))
          (Cplx.norm1_nonneg dz))
      have h2 := RealR.mul_le_mul_of_nonneg_right hdz_le
        (RealR.mul_nonneg (Cplx.norm1_nonneg E) (RealR.mul_nonneg hA_pos.1 (C2.norm1_nonneg h)))
      have h3 := RealR.le_trans h1 h2
      have heq : C2.norm1 h * (Cplx.norm1 E * (A * C2.norm1 h)) =
                 Cplx.norm1 E * A * (C2.norm1 h * C2.norm1 h) := by
        rw [RealR.mul_comm (C2.norm1 h), RealR.mul_assoc (Cplx.norm1 E),
            RealR.mul_assoc A, ← RealR.mul_assoc (Cplx.norm1 E)]
      rwa [heq] at h3
    have hsum1 := RealR.le_trans (Cplx.norm1_add _ _) (RealR.add_le_add ht1 ht2)
    have hsum2 := RealR.le_trans (Cplx.norm1_add _ _) (RealR.add_le_add hsum1 ht3)
    have hK_eq : (Cplx.norm1 z + 1) * Cplx.norm1 E * 1 * (C2.norm1 h * C2.norm1 h) +
                 (Cplx.norm1 z + 1) * Cplx.norm1 E * (A * A) * (C2.norm1 h * C2.norm1 h) +
                 Cplx.norm1 E * A * (C2.norm1 h * C2.norm1 h) ≤
                 K * (C2.norm1 h * C2.norm1 h) := by
      rw [← RealR.add_mul, ← RealR.add_mul, ← RealR.mul_add]
      have hK_ge : (Cplx.norm1 z + 1) * Cplx.norm1 E * (1 + A * A) + Cplx.norm1 E * A ≤ K := by
        dsimp only [K]
        have := RealR.add_le_add_left RealR.zero_lt_one.1
          ((Cplx.norm1 z + 1) * Cplx.norm1 E * (1 + A * A) + Cplx.norm1 E * A)
        rwa [RealR.add_zero] at this
      exact RealR.mul_le_mul_of_nonneg_right hK_ge (RealR.mul_nonneg (C2.norm1_nonneg h) (C2.norm1_nonneg h))
    exact RealR.le_trans hsum2 hK_eq
  -- Convert norm1 bound to C2.normSq bound
  have hKnh : K * C2.norm1 h ≤ ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) := by
    have h1 := RealR.mul_le_mul_of_nonneg_left
      (RealR.le_trans hnorm1_le (RealR.mul_le_mul_of_nonneg_left hδ_le2 (RealR.ofNat_pos (n := 2) (by omega)).1))
      hK_pos.1
    have h4Kne : RealR.ofNat 4 * K ≠ 0 := fun h0 => (RealR.mul_pos (RealR.ofNat_pos (n := 4) (by omega)) hK_pos).2 h0.symm
    have h2ne : RealR.ofNat 2 ≠ 0 := fun h0 => (RealR.ofNat_pos (n := 2) (by omega)).2 h0.symm
    have hhalf2 : RealR.ofNat 2 * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) = 1 := by
      change RealR.ofRat (RatQ.ofNat 2) * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) = 1
      rw [← RealR.ofRat_mul, RatQ.mul_inv_cancel (fun h0 => (RatQ.ofNat_pos (n := 2) (by omega)).2 h0.symm)]; rfl
    have heq : K * (RealR.ofNat 2 * (ε * RealR.inv (RealR.ofNat 4 * K))) =
               ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) := by
      have h4eq : RealR.ofNat 4 * K = RealR.ofNat 2 * (RealR.ofNat 2 * K) := by
        rw [← RealR.mul_assoc, ← RealR.ofNat_mul]
      calc K * (RealR.ofNat 2 * (ε * RealR.inv (RealR.ofNat 4 * K)))
          = (K * RealR.ofNat 2) * (ε * RealR.inv (RealR.ofNat 4 * K)) := (RealR.mul_assoc _ _ _).symm
        _ = (RealR.ofNat 2 * K) * (RealR.inv (RealR.ofNat 4 * K) * ε) := by
            rw [RealR.mul_comm K (RealR.ofNat 2), RealR.mul_comm ε]
        _ = ((RealR.ofNat 2 * K) * RealR.inv (RealR.ofNat 4 * K)) * ε := (RealR.mul_assoc _ _ _).symm
        _ = (RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) * (RealR.ofNat 4 * K) * RealR.inv (RealR.ofNat 4 * K)) * ε := by
            congr 1; congr 1
            rw [h4eq, ← RealR.mul_assoc, RealR.mul_comm (RealR.ofRat (RatQ.inv (RatQ.ofNat 2))),
                hhalf2, RealR.one_mul]
        _ = ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) := by
            rw [RealR.mul_assoc (RealR.ofRat (RatQ.inv (RatQ.ofNat 2))),
                RealR.mul_inv_cancel h4Kne, RealR.mul_one, RealR.mul_comm]
    rwa [heq] at h1
  have herr_normSq : C2.normSq (C2.sub (C2.sub (F (C2.add p h)) (F p)) (DF p h)) ≤
                     (ε * ε) * C2.normSq h := by
    unfold C2.normSq
    rw [herr1]
    have h0sq : Cplx.normSq 0 = 0 := by
      unfold Cplx.normSq; change (0 : RealR) * 0 + 0 * 0 = 0
      rw [RealR.zero_mul, RealR.add_zero]
    rw [h0sq, RealR.zero_add]
    have hstep1 : Cplx.normSq (C2.sub (C2.sub (F (C2.add p h)) (F p)) (DF p h)).2 ≤
                  (K * C2.norm1 h * C2.norm1 h) * (K * C2.norm1 h * C2.norm1 h) := by
      have h1 := Cplx.normSq_le_norm1_sq (C2.sub (C2.sub (F (C2.add p h)) (F p)) (DF p h)).2
      rw [← RealR.mul_assoc] at herr2_norm1
      have h2 := RealR.le_trans
        (RealR.mul_le_mul_of_nonneg_right herr2_norm1 (Cplx.norm1_nonneg _))
        (RealR.mul_le_mul_of_nonneg_left herr2_norm1
          (RealR.mul_nonneg (RealR.mul_nonneg hK_pos.1 (C2.norm1_nonneg h)) (C2.norm1_nonneg h)))
      exact RealR.le_trans h1 h2
    have hstep2 : (K * C2.norm1 h * C2.norm1 h) * (K * C2.norm1 h * C2.norm1 h) ≤
                  ((ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2))) * (ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)))) *
                  (C2.norm1 h * C2.norm1 h) := by
      have hre : (K * C2.norm1 h * C2.norm1 h) * (K * C2.norm1 h * C2.norm1 h) =
                 ((K * C2.norm1 h) * (K * C2.norm1 h)) * (C2.norm1 h * C2.norm1 h) := by
        rw [RealR.mul_assoc (K * C2.norm1 h), RealR.mul_comm (C2.norm1 h) (K * C2.norm1 h * C2.norm1 h),
            RealR.mul_assoc (K * C2.norm1 h), ← RealR.mul_assoc (K * C2.norm1 h)]
      rw [hre]
      have hsq_le := RealR.le_trans
        (RealR.mul_le_mul_of_nonneg_right hKnh (RealR.mul_nonneg hK_pos.1 (C2.norm1_nonneg h)))
        (RealR.mul_le_mul_of_nonneg_left hKnh (RealR.half_pos hε).1)
      exact RealR.mul_le_mul_of_nonneg_right hsq_le (RealR.mul_nonneg (C2.norm1_nonneg h) (C2.norm1_nonneg h))
    have hstep3 : ((ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2))) * (ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)))) *
                  (C2.norm1 h * C2.norm1 h) ≤ (ε * ε) * C2.normSq h := by
      have h1 := RealR.mul_le_mul_of_nonneg_left (C2.norm1_sq_le_four_normSq h)
        (RealR.mul_nonneg (RealR.half_pos hε).1 (RealR.half_pos hε).1)
      have hhalf2 : RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) * RealR.ofNat 2 = 1 := by
        change RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) * RealR.ofRat (RatQ.ofNat 2) = 1
        rw [← RealR.ofRat_mul, RatQ.inv_mul_cancel (fun h0 => (RatQ.ofNat_pos (n := 2) (by omega)).2 h0.symm)]; rfl
      have h4simp : ((ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2))) * (ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)))) *
                    (RealR.ofNat 4 * C2.normSq h) = (ε * ε) * C2.normSq h := by
        have h4 : RealR.ofNat 4 = RealR.ofNat 2 * RealR.ofNat 2 := (RealR.ofNat_mul 2 2).symm
        rw [h4, ← RealR.mul_assoc]
        congr 1
        let half := RealR.ofRat (RatQ.inv (RatQ.ofNat 2))
        change (ε * half) * (ε * half) * (RealR.ofNat 2 * RealR.ofNat 2) = ε * ε
        calc (ε * half) * (ε * half) * (RealR.ofNat 2 * RealR.ofNat 2)
            = ((ε * half) * RealR.ofNat 2) * ((ε * half) * RealR.ofNat 2) := by
              rw [RealR.mul_assoc (ε * half), RealR.mul_comm (ε * half) (RealR.ofNat 2 * RealR.ofNat 2),
                  RealR.mul_assoc (RealR.ofNat 2) (RealR.ofNat 2), ← RealR.mul_assoc (ε * half) (RealR.ofNat 2),
                  RealR.mul_comm (RealR.ofNat 2) (ε * half)]
          _ = (ε * (half * RealR.ofNat 2)) * (ε * (half * RealR.ofNat 2)) := by
              rw [RealR.mul_assoc ε half]
          _ = ε * ε := by rw [hhalf2, RealR.mul_one]
      rwa [h4simp] at h1
    exact RealR.le_trans hstep1 (RealR.le_trans hstep2 hstep3)
  exact herr_normSq

/-! ### Section 4b: Absence of Recurrent Points, Periodic Points, and Siegel Sets -/

theorem F_iter_fst : ∀ (n : Nat) (p : C2),
    (iter F n p).1 = Cplx.ofReal (RealR.pow (RealR.ofRat (RatQ.inv (RatQ.ofNat 2))) n) * p.1
  | 0, p => by simp [iter, RealR.pow]; exact (Cplx.one_mul p.1).symm
  | n + 1, p => by
    simp only [iter, F]
    rw [F_iter_fst n p, RealR.pow, Cplx.ofReal_mul, Cplx.mul_comm _ (Cplx.ofReal (RealR.ofRat (RatQ.inv (RatQ.ofNat 2)))),
        Cplx.mul_assoc]
    rfl

theorem F_iter_zero_fst : ∀ (n : Nat) (w : Cplx),
    iter F n (0, w) = (0, w + Cplx.ofNat n)
  | 0, w => by
    simp only [iter]; apply Prod.ext
    · rfl
    · exact (Cplx.add_zero w).symm
  | n + 1, w => by
    simp only [iter]
    rw [F_iter_zero_fst n w]
    unfold F
    apply Prod.ext
    · exact Cplx.mul_zero _
    · dsimp only
      rw [Cplx.zero_mul, Cplx.sub_eq_add_neg, show -(0 : Cplx) = 0 from Cplx.ext RealR.neg_zero RealR.neg_zero,
          Cplx.add_zero, Cplx.add_assoc]
      congr 1
      unfold Cplx.ofNat
      rw [RealR.ofNat_add n 1, Cplx.ofReal_add]; rfl

private theorem half_le_one : RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) ≤ 1 := by
  let half := RealR.ofRat (RatQ.inv (RatQ.ofNat 2))
  have hpos : 0 < half := RealR.ofRat_lt (RatQ.inv_pos (RatQ.ofNat_pos (n := 2) (by omega)))
  have h1 : half + half = 1 := by
    have := RealR.half_add_half 1; rwa [RealR.one_mul] at this
  have := RealR.add_le_add_left hpos.1 half
  rwa [RealR.add_zero, h1] at this

private theorem half_pow_le_one : ∀ m : Nat, RealR.pow (RealR.ofRat (RatQ.inv (RatQ.ofNat 2))) m ≤ 1
  | 0 => RealR.le_refl 1
  | m + 1 => by
    rw [RealR.pow]
    have hpos : 0 < RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) :=
      RealR.ofRat_lt (RatQ.inv_pos (RatQ.ofNat_pos (n := 2) (by omega)))
    exact RealR.le_trans (RealR.mul_le_mul_of_nonneg_right (half_pow_le_one m) hpos.1)
      (by rw [RealR.one_mul]; exact half_le_one)

theorem F_orbit_lower_bound (p : C2) :
    ∃ δ : RealR, 0 < δ ∧ ∀ n : Nat, 0 < n → δ * δ ≤ C2.distSq (iter F n p) p := by
  let half := RealR.ofRat (RatQ.inv (RatQ.ofNat 2))
  have hhalf_pos : 0 < half := RealR.ofRat_lt (RatQ.inv_pos (RatQ.ofNat_pos (n := 2) (by omega)))
  have hhalf_le : half ≤ 1 := half_le_one
  by_cases hz : p.1 = 0
  · refine ⟨1, RealR.zero_lt_one, fun n hn => ?_⟩
    have hp : p = (0, p.2) := Prod.ext hz rfl
    rw [hp, F_iter_zero_fst n p.2]
    unfold C2.distSq C2.normSq C2.sub
    dsimp only
    rw [Cplx.sub_self, Cplx.sub_eq_add_neg, Cplx.add_comm p.2 (Cplx.ofNat n),
        Cplx.add_assoc, Cplx.add_neg_cancel, Cplx.add_zero]
    have h0sq : Cplx.normSq 0 = 0 := by
      unfold Cplx.normSq; change (0 : RealR) * 0 + 0 * 0 = 0; rw [RealR.zero_mul, RealR.add_zero]
    rw [h0sq, RealR.zero_add]
    unfold Cplx.ofNat; rw [Cplx.normSq_ofReal]
    have h1n : (1 : RealR) ≤ RealR.ofNat n := RealR.ofNat_le hn
    exact RealR.le_trans (RealR.mul_le_mul_of_nonneg_right h1n RealR.zero_lt_one.1)
      (RealR.mul_le_mul_of_nonneg_left h1n (RealR.ofNat_pos hn).1)
  · -- p.1 ≠ 0, so Cplx.normSq p.1 > 0
    have hnsq_pos : 0 < Cplx.normSq p.1 := by
      refine ⟨Cplx.normSq_nonneg p.1, fun h0 => hz ?_⟩
      have hre0 : p.1.re * p.1.re = 0 := by
        have hle : p.1.re * p.1.re ≤ 0 := by
          have := RealR.add_le_add_left (Cplx.sq_nonneg p.1.im) (p.1.re * p.1.re)
          rw [RealR.add_zero] at this
          exact RealR.le_trans this (h0.symm ▸ RealR.le_refl 0)
        exact RealR.le_antisymm hle (Cplx.sq_nonneg p.1.re)
      have him0 : p.1.im * p.1.im = 0 := by
        have hle : p.1.im * p.1.im ≤ 0 := by
          have := RealR.add_le_add_right (Cplx.sq_nonneg p.1.re) (p.1.im * p.1.im)
          rw [RealR.zero_add] at this
          exact RealR.le_trans this (h0.symm ▸ RealR.le_refl 0)
        exact RealR.le_antisymm hle (Cplx.sq_nonneg p.1.im)
      have hre : p.1.re = 0 := Classical.byContradiction fun hne => by
        have habs : 0 < RealR.abs p.1.re := by
          refine ⟨RealR.abs_nonneg _, fun h => hne ?_⟩
          have hle : RealR.abs p.1.re ≤ 0 := h.symm ▸ RealR.le_refl 0
          obtain ⟨h1, h2⟩ := RealR.abs_le.mp hle
          rw [RealR.neg_zero] at h1; exact RealR.le_antisymm h2 h1
        have hpos := RealR.mul_pos habs habs
        rw [← RealR.abs_mul, RealR.abs_of_nonneg (Cplx.sq_nonneg p.1.re), hre0] at hpos
        exact hpos.2 rfl
      have him : p.1.im = 0 := Classical.byContradiction fun hne => by
        have habs : 0 < RealR.abs p.1.im := by
          refine ⟨RealR.abs_nonneg _, fun h => hne ?_⟩
          have hle : RealR.abs p.1.im ≤ 0 := h.symm ▸ RealR.le_refl 0
          obtain ⟨h1, h2⟩ := RealR.abs_le.mp hle
          rw [RealR.neg_zero] at h1; exact RealR.le_antisymm h2 h1
        have hpos := RealR.mul_pos habs habs
        rw [← RealR.abs_mul, RealR.abs_of_nonneg (Cplx.sq_nonneg p.1.im), him0] at hpos
        exact hpos.2 rfl
      exact Cplx.ext hre him
    -- Choose δ > 0 with δ * δ ≤ (1/4) * normSq p.1
    -- Specifically, pick δ := min (1/2) ((1/4) * normSq p.1)
    let c := (half * half) * Cplx.normSq p.1
    have hc_pos : 0 < c := RealR.mul_pos (RealR.mul_pos hhalf_pos hhalf_pos) hnsq_pos
    open Classical in
    let δ := if RealR.le c 1 then c else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split
      · exact hc_pos
      · exact RealR.zero_lt_one
    have hδ_le1 : δ ≤ 1 := by
      dsimp only [δ]; split
      · assumption
      · exact RealR.le_refl 1
    have hδ_lec : δ ≤ c := by
      dsimp only [δ]; split
      · exact RealR.le_refl _
      · exact (RealR.lt_iff_not_le.mpr (by assumption)).1
    have hδ2_lec : δ * δ ≤ c := by
      have := RealR.mul_le_mul_of_nonneg_left hδ_le1 hδ_pos.1
      rw [RealR.mul_one] at this
      exact RealR.le_trans this hδ_lec
    refine ⟨δ, hδ_pos, fun n hn => ?_⟩
    have hpow_le : RealR.pow half n ≤ half := by
      cases n with
      | zero => omega
      | succ k =>
        rw [RealR.pow]
        have := RealR.mul_le_mul_of_nonneg_right (half_pow_le_one k) hhalf_pos.1
        rwa [RealR.one_mul] at this
    have hdiff_ge : half ≤ 1 - RealR.pow half n := by
      have h1 : 1 - half = half := by
        have := (RealR.half_add_half 1).symm
        rw [RealR.one_mul] at this
        conv => lhs; rw [this]
        rw [RealR.sub_eq_add_neg, RealR.add_assoc, RealR.add_neg_cancel, RealR.add_zero]
      rw [← h1, RealR.sub_eq_add_neg, RealR.sub_eq_add_neg]
      exact RealR.add_le_add_left (RealR.neg_le_neg hpow_le) 1
    have hdist_ge : c ≤ C2.distSq (iter F n p) p := by
      unfold C2.distSq C2.normSq C2.sub
      dsimp only
      rw [F_iter_fst n p]
      have hfactor : Cplx.ofReal (RealR.pow half n) * p.1 - p.1 =
                     Cplx.ofReal (RealR.pow half n - 1) * p.1 := by
        rw [Cplx.ofReal_sub, Cplx.sub_eq_add_neg (Cplx.ofReal (RealR.pow half n)) (Cplx.ofReal 1),
            Cplx.add_mul, Cplx.neg_mul, show Cplx.ofReal 1 = (1 : Cplx) from rfl,
            Cplx.one_mul, ← Cplx.sub_eq_add_neg]
      rw [hfactor, Cplx.normSq_mul_real]
      have hsq_eq : (RealR.pow half n - 1) * (RealR.pow half n - 1) =
                    (1 - RealR.pow half n) * (1 - RealR.pow half n) := by
        have hneg : RealR.pow half n - 1 = -(1 - RealR.pow half n) := by
          rw [RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.neg_add, RealR.neg_neg, RealR.add_comm]
        rw [hneg, RealR.neg_mul, RealR.mul_neg, RealR.neg_neg]
      rw [hsq_eq]
      have hsq_ge : half * half ≤ (1 - RealR.pow half n) * (1 - RealR.pow half n) :=
        RealR.le_trans (RealR.mul_le_mul_of_nonneg_right hdiff_ge hhalf_pos.1)
          (RealR.mul_le_mul_of_nonneg_left hdiff_ge (RealR.le_trans hhalf_pos.1 hdiff_ge))
      have h1 : c ≤ (1 - RealR.pow half n) * (1 - RealR.pow half n) * Cplx.normSq p.1 :=
        RealR.mul_le_mul_of_nonneg_right hsq_ge (Cplx.normSq_nonneg p.1)
      have h2 := RealR.add_le_add_left (Cplx.normSq_nonneg ((iter F n p).2 - p.2))
        ((1 - RealR.pow half n) * (1 - RealR.pow half n) * Cplx.normSq p.1)
      rw [RealR.add_zero] at h2
      exact RealR.le_trans h1 h2
    exact RealR.le_trans hδ2_lec hdist_ge

theorem F_no_recurrent (p : C2) : ¬ IsRecurrent F p := by
  rintro ⟨seq, hpos, _, hlim⟩
  obtain ⟨δ, hδ, hlb⟩ := F_orbit_lower_bound p
  obtain ⟨I, hI⟩ := hlim δ hδ
  have hlt := hI I (Nat.le_refl I)
  have hge := hlb (seq I) (hpos I)
  exact (RealR.lt_of_le_of_lt hge hlt).2 rfl

theorem F_no_periodic (p : C2) : ¬ IsPeriodic F p := by
  rintro ⟨n, hn, hfix⟩
  obtain ⟨δ, hδ, hlb⟩ := F_orbit_lower_bound p
  have hge := hlb n hn
  rw [hfix] at hge
  have h0 : C2.distSq p p = 0 := by
    unfold C2.distSq C2.normSq C2.sub
    dsimp only; rw [Cplx.sub_self, Cplx.sub_self]
    unfold Cplx.normSq; change (0 : RealR) * 0 + 0 * 0 + (0 * 0 + 0 * 0) = 0
    rw [RealR.zero_mul, RealR.add_zero, RealR.add_zero]
  rw [h0] at hge
  exact (RealR.lt_of_lt_of_le (RealR.mul_pos hδ hδ) hge).2 rfl

theorem F_no_siegel (X : C2 → Prop) (hX : IsSiegelSet F X) (p : C2) : ¬ X p := by
  intro hp
  obtain ⟨seq, hpos, hunb, hconv⟩ := hX
  exact F_no_recurrent p ⟨seq, hpos, hunb, hconv p hp⟩

theorem F_closure_periodic_siegel_empty (p : C2) :
    ¬ InClosure (fun q => IsPeriodic F q ∨ ∃ X, IsSiegelSet F X ∧ X q) p := by
  intro hcl
  obtain ⟨q, hq, _⟩ := hcl 1 RealR.zero_lt_one
  cases hq with
  | inl hper => exact F_no_periodic q hper
  | inr hsieg =>
    obtain ⟨X, hX, hXq⟩ := hsieg
    exact F_no_siegel X hX q hXq

/-! ### Section 4c: `(0, 0)` is Nonwandering for `F` -/

noncomputable def wIter : Nat → RealR → RealR
  | 0, _ => 0
  | k + 1, z =>
      wIter k z + 1 - RealR.pow (RealR.ofRat (RatQ.inv (RatQ.ofNat 2))) k * z * rexp (wIter k z * wIter k z)

theorem F_iter_real (z : RealR) : ∀ k : Nat,
    iter F k (Cplx.ofReal z, 0) =
    (Cplx.ofReal (RealR.pow (RealR.ofRat (RatQ.inv (RatQ.ofNat 2))) k * z),
     Cplx.ofReal (wIter k z))
  | 0 => by
    simp only [iter, RealR.pow, RealR.one_mul, wIter]; rfl
  | k + 1 => by
    simp only [iter]
    rw [F_iter_real z k]
    unfold F; dsimp only
    apply Prod.ext <;> dsimp only
    · rw [RealR.pow, RealR.mul_comm (RealR.pow _ k) (RealR.ofRat (RatQ.inv (RatQ.ofNat 2))),
          RealR.mul_assoc, Cplx.ofReal_mul (RealR.ofRat _)]; rfl
    · rw [← Cplx.ofReal_mul, cexp_ofReal, ← Cplx.ofReal_mul,
          show (1 : Cplx) = Cplx.ofReal 1 from rfl, ← Cplx.ofReal_add, ← Cplx.ofReal_sub]
      rfl

theorem wIter_zero : ∀ k : Nat, wIter k 0 = RealR.ofNat k
  | 0 => rfl
  | k + 1 => by
    simp only [wIter]
    rw [wIter_zero k, RealR.mul_zero, RealR.zero_mul, RealR.sub_eq_add_neg, RealR.neg_zero,
        RealR.add_zero, RealR.ofNat_add k 1]; rfl

theorem continuous_const (c : RealR) : RealR.Continuous (fun _ => c) := fun _ ε hε =>
  ⟨1, RealR.zero_lt_one, fun _ _ => by
    rw [RealR.sub_self, RealR.abs_of_nonneg (RealR.le_refl 0)]; exact hε⟩

theorem continuous_id : RealR.Continuous (fun x => x) := fun _ ε hε =>
  ⟨ε, hε, fun _ hx => hx⟩

theorem continuous_add {f g : RealR → RealR} (hf : RealR.Continuous f) (hg : RealR.Continuous g) :
    RealR.Continuous (fun x => f x + g x) := fun c ε hε => by
  open Classical in
  obtain ⟨δ1, hδ1, hf1⟩ := hf c _ (RealR.half_pos hε)
  obtain ⟨δ2, hδ2, hg2⟩ := hg c _ (RealR.half_pos hε)
  let δ := if RealR.le δ1 δ2 then δ1 else δ2
  have hδ_pos : 0 < δ := by dsimp only [δ]; split; exact hδ1; exact hδ2
  have hδ_le1 : δ ≤ δ1 := by dsimp only [δ]; split; exact RealR.le_refl _; exact (RealR.lt_iff_not_le.mpr (by assumption)).1
  have hδ_le2 : δ ≤ δ2 := by dsimp only [δ]; split; assumption; exact RealR.le_refl _
  refine ⟨δ, hδ_pos, fun x hx => ?_⟩
  have heq : (f x + g x) - (f c + g c) = (f x - f c) + (g x - g c) := by
    rw [RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.neg_add,
        RealR.add_assoc, RealR.add_assoc, RealR.add_comm (g x), RealR.add_assoc, RealR.add_comm (-g c)]
  rw [heq]
  have hsum := RealR.add_lt_add (hf1 x (RealR.lt_of_lt_of_le hx hδ_le1))
                                (hg2 x (RealR.lt_of_lt_of_le hx hδ_le2))
  rw [RealR.half_add_half] at hsum
  exact RealR.lt_of_le_of_lt (RealR.abs_add _ _) hsum

theorem continuous_neg {f : RealR → RealR} (hf : RealR.Continuous f) :
    RealR.Continuous (fun x => -f x) := fun c ε hε => by
  obtain ⟨δ, hδ, hf1⟩ := hf c ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have heq : -f x - -f c = -(f x - f c) := by rw [RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.neg_add]
  rw [heq, RealR.abs_neg]; exact hf1 x hx

theorem continuous_sub {f g : RealR → RealR} (hf : RealR.Continuous f) (hg : RealR.Continuous g) :
    RealR.Continuous (fun x => f x - g x) := continuous_add hf (continuous_neg hg)

theorem continuous_mul {f g : RealR → RealR} (hf : RealR.Continuous f) (hg : RealR.Continuous g) :
    RealR.Continuous (fun x => f x * g x) := fun c ε hε => by
  open Classical in
  let Bf := RealR.abs (f c) + 1
  let Bg := RealR.abs (g c) + 1
  have hBf_pos : 0 < Bf := RealR.lt_of_lt_of_le RealR.zero_lt_one
    (by have := RealR.add_le_add_right (RealR.abs_nonneg (f c)) 1; rwa [RealR.zero_add] at this)
  have hBg_pos : 0 < Bg := RealR.lt_of_lt_of_le RealR.zero_lt_one
    (by have := RealR.add_le_add_right (RealR.abs_nonneg (g c)) 1; rwa [RealR.zero_add] at this)
  obtain ⟨δ0, hδ0, hg0⟩ := hg c 1 RealR.zero_lt_one
  obtain ⟨δ1, hδ1, hf1⟩ := hf c (ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) * RealR.inv Bg)
    (RealR.mul_pos (RealR.half_pos hε) (RealR.inv_pos hBg_pos))
  obtain ⟨δ2, hδ2, hg2⟩ := hg c (ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) * RealR.inv Bf)
    (RealR.mul_pos (RealR.half_pos hε) (RealR.inv_pos hBf_pos))
  let δ12 := if RealR.le δ1 δ2 then δ1 else δ2
  let δ := if RealR.le δ0 δ12 then δ0 else δ12
  have hδ12_pos : 0 < δ12 := by dsimp only [δ12]; split; exact hδ1; exact hδ2
  have hδ_pos : 0 < δ := by dsimp only [δ]; split; exact hδ0; exact hδ12_pos
  have hδ_le0 : δ ≤ δ0 := by dsimp only [δ]; split; exact RealR.le_refl _; exact (RealR.lt_iff_not_le.mpr (by assumption)).1
  have hδ_le12 : δ ≤ δ12 := by dsimp only [δ]; split; assumption; exact RealR.le_refl _
  have hδ_le1 : δ ≤ δ1 := RealR.le_trans hδ_le12 (by dsimp only [δ12]; split; exact RealR.le_refl _; exact (RealR.lt_iff_not_le.mpr (by assumption)).1)
  have hδ_le2 : δ ≤ δ2 := RealR.le_trans hδ_le12 (by dsimp only [δ12]; split; assumption; exact RealR.le_refl _)
  refine ⟨δ, hδ_pos, fun x hx => ?_⟩
  have heq : f x * g x - f c * g c = (f x - f c) * g x + f c * (g x - g c) := by
    rw [RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.sub_eq_add_neg,
        RealR.add_mul, RealR.mul_add, RealR.neg_mul, RealR.mul_neg,
        RealR.add_assoc, ← RealR.add_assoc (-(f c * g x)), RealR.neg_add_cancel, RealR.zero_add]
  rw [heq]
  have hgx_le : RealR.abs (g x) ≤ Bg := by
    have h1 : g x = (g x - g c) + g c := by
      rw [RealR.sub_eq_add_neg, RealR.add_assoc, RealR.neg_add_cancel, RealR.add_zero]
    have h2 := RealR.abs_add (g x - g c) (g c)
    rw [← h1] at h2
    have h3 := RealR.add_le_add_right (hg0 x (RealR.lt_of_lt_of_le hx hδ_le0)).1 (RealR.abs (g c))
    rw [RealR.add_comm 1] at h3
    exact RealR.le_trans h2 h3
  have ht1 : RealR.abs ((f x - f c) * g x) < ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) := by
    rw [RealR.abs_mul]
    have h1 := RealR.mul_le_mul_of_nonneg_left hgx_le (RealR.abs_nonneg (f x - f c))
    have h2 := RealR.mul_lt_mul_of_pos_right (hf1 x (RealR.lt_of_lt_of_le hx hδ_le1)) hBg_pos
    rw [RealR.mul_assoc, RealR.inv_mul_cancel (fun h => hBg_pos.2 h.symm), RealR.mul_one] at h2
    exact RealR.lt_of_le_of_lt h1 h2
  have ht2 : RealR.abs (f c * (g x - g c)) < ε * RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) := by
    rw [RealR.abs_mul]
    have hfc_le : RealR.abs (f c) ≤ Bf := by
      have := RealR.add_le_add_left RealR.zero_lt_one.1 (RealR.abs (f c)); rwa [RealR.add_zero] at this
    have h1 := RealR.mul_le_mul_of_nonneg_right hfc_le (RealR.abs_nonneg (g x - g c))
    have h2 := RealR.mul_lt_mul_of_pos_right (hg2 x (RealR.lt_of_lt_of_le hx hδ_le2)) hBf_pos
    rw [RealR.mul_assoc, RealR.inv_mul_cancel (fun h => hBf_pos.2 h.symm), RealR.mul_one,
        RealR.mul_comm _ Bf] at h2
    exact RealR.lt_of_le_of_lt h1 h2
  have hsum := RealR.add_lt_add ht1 ht2
  rw [RealR.half_add_half] at hsum
  exact RealR.lt_of_le_of_lt (RealR.abs_add _ _) hsum

theorem continuous_comp {f g : RealR → RealR} (hf : RealR.Continuous f) (hg : RealR.Continuous g) :
    RealR.Continuous (fun x => f (g x)) := fun c ε hε => by
  obtain ⟨η, hη, hf1⟩ := hf (g c) ε hε
  obtain ⟨δ, hδ, hg1⟩ := hg c η hη
  exact ⟨δ, hδ, fun x hx => hf1 (g x) (hg1 x hx)⟩

theorem wIter_continuous : ∀ k : Nat, RealR.Continuous (wIter k)
  | 0 => continuous_const 0
  | k + 1 =>
    continuous_sub
      (continuous_add (wIter_continuous k) (continuous_const 1))
      (continuous_mul
        (continuous_mul (continuous_const _) continuous_id)
        (continuous_comp rexp_continuous (continuous_mul (wIter_continuous k) (wIter_continuous k))))

theorem poly_le_pow2 : ∀ n : Nat, 20 ≤ n → 64 * n * n * (n - 1) ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 20
    · have hk19 : k = 19 := by omega
      subst hk19; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have hstep : 64 * (k + 1) * (k + 1) * k ≤ 2 * (64 * k * k * (k - 1)) := by
        have h1 : (k + 1) * (k + 1) ≤ 2 * k * (k - 1) := by
          have hk20 : 20 ≤ k := by omega
          have ha : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by grind
          have hb : 2 * k * (k - 1) + 2 * k = 2 * (k * k) := by
            have hk1 : k = (k - 1) + 1 := by omega
            calc 2 * k * (k - 1) + 2 * k = 2 * k * ((k - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = 2 * k * k := by rw [← hk1]
              _ = 2 * (k * k) := Nat.mul_assoc 2 k k
          have hc : 4 * k + 1 ≤ k * k := by
            have : 20 * k ≤ k * k := Nat.mul_le_mul_right k hk20
            omega
          omega
        have h2 : 64 * ((k + 1) * (k + 1)) * k ≤ 64 * (2 * k * (k - 1)) * k :=
          Nat.mul_le_mul_right k (Nat.mul_le_mul_left 64 h1)
        have h3 : 64 * (k + 1) * (k + 1) * k = 64 * ((k + 1) * (k + 1)) * k := by grind
        have h4 : 64 * (2 * k * (k - 1)) * k = 2 * (64 * k * k * (k - 1)) := by grind
        omega
      exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 hih)

theorem wIter_neg_at_zn (n : Nat) (hn : 20 ≤ n) :
    let zn := RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) * rexp (-RealR.ofNat ((n - 1) * (n - 1)))
    wIter n zn ≤ 0 := by
  let half := RealR.ofRat (RatQ.inv (RatQ.ofNat 2))
  have hhalf_pos : 0 < half := RealR.ofRat_lt (RatQ.inv_pos (RatQ.ofNat_pos (n := 2) (by omega)))
  have hhalf2 : half * RealR.ofNat 2 = 1 := by
    change RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) * RealR.ofRat (RatQ.ofNat 2) = 1
    rw [← RealR.ofRat_mul, RatQ.inv_mul_cancel (fun h => (RatQ.ofNat_pos (n := 2) (by omega)).2 h.symm)]; rfl
  have hprod2 : ∀ m : Nat, RealR.pow half m * RealR.pow (RealR.ofNat 2) m = 1 := fun m => by
    induction m with
    | zero => exact RealR.mul_one 1
    | succ m ih =>
      rw [RealR.pow, RealR.pow]
      calc RealR.pow half m * half * (RealR.pow (RealR.ofNat 2) m * RealR.ofNat 2)
          = (RealR.pow half m * RealR.pow (RealR.ofNat 2) m) * (half * RealR.ofNat 2) := by
            rw [RealR.mul_assoc, RealR.mul_assoc, RealR.mul_comm half,
                RealR.mul_assoc (RealR.pow (RealR.ofNat 2) m), RealR.mul_comm (RealR.ofNat 2),
                ← RealR.mul_assoc]
        _ = 1 := by rw [ih, hhalf2, RealR.mul_one]
  have hpow2_nat : ∀ m : Nat, RealR.ofNat (2 ^ m) = RealR.pow (RealR.ofNat 2) m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.pow_succ, RealR.ofNat_mul, ih, RealR.pow]
  have hpow_rexp : ∀ m : Nat, RealR.pow (RealR.ofNat 2) m ≤ rexp (RealR.ofNat m) := fun m => by
    rw [rexp_ofNat m]
    induction m with
    | zero => exact RealR.le_refl 1
    | succ m ih =>
      rw [RealR.pow, RealR.pow]
      exact RealR.le_trans
        (RealR.mul_le_mul_of_nonneg_right ih (RealR.ofNat_pos (n := 2) (by omega)).1)
        (RealR.mul_le_mul_of_nonneg_left rexp_one_ge_two (RealR.pow_nonneg (rexp_pos 1).1 m))
  let zn := RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) * rexp (-RealR.ofNat ((n - 1) * (n - 1)))
  have hzn_pos : 0 < zn :=
    RealR.mul_pos (RealR.mul_pos (RealR.ofNat_pos (by omega))
      (RealR.pow_pos (RealR.ofNat_pos (n := 2) (by omega)) (n - 1))) (rexp_pos _)
  -- Step bound: for any 0 ≤ x ≤ n - 2, zn * rexp (x * x) ≤ inv (ofNat (4 * n * (n - 1)))
  let invD := RealR.inv (RealR.ofNat (4 * n * (n - 1)))
  have hD_pos : (0 : RealR) < RealR.ofNat (4 * n * (n - 1)) :=
    RealR.ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hstep_bound : ∀ x : RealR, 0 ≤ x → x ≤ RealR.ofNat (n - 2) → zn * rexp (x * x) ≤ invD := by
    intro x hx0 hxn
    have hx2 : x * x ≤ RealR.ofNat ((n - 2) * (n - 2)) := by
      rw [RealR.ofNat_mul]
      exact RealR.le_trans (RealR.mul_le_mul_of_nonneg_right hxn hx0)
        (RealR.mul_le_mul_of_nonneg_left hxn (RealR.ofNat_pos (by omega)).1)
    have hexp_le : rexp (x * x) ≤ rexp (RealR.ofNat ((n - 2) * (n - 2))) := rexp_mono hx2
    have hdiff_nat : (n - 2) * (n - 2) + (2 * n - 3) = (n - 1) * (n - 1) := by
      have h1 : n - 1 = (n - 2) + 1 := by omega
      rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hexp_prod : rexp (-RealR.ofNat ((n - 1) * (n - 1))) * rexp (RealR.ofNat ((n - 2) * (n - 2))) =
                     rexp (-RealR.ofNat (2 * n - 3)) := by
      rw [← rexp_add]
      congr 1
      have hnat : RealR.ofNat ((n - 1) * (n - 1)) = RealR.ofNat ((n - 2) * (n - 2)) + RealR.ofNat (2 * n - 3) := by
        rw [← RealR.ofNat_add, hdiff_nat]
      rw [hnat, RealR.neg_add, RealR.add_comm (-RealR.ofNat ((n - 2) * (n - 2))),
          RealR.add_assoc, RealR.neg_add_cancel, RealR.add_zero]
    have hzn_exp : zn * rexp (x * x) ≤
                   RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) * rexp (-RealR.ofNat (2 * n - 3)) := by
      calc zn * rexp (x * x)
          ≤ zn * rexp (RealR.ofNat ((n - 2) * (n - 2))) := RealR.mul_le_mul_of_nonneg_left hexp_le hzn_pos.1
        _ = RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) *
            (rexp (-RealR.ofNat ((n - 1) * (n - 1))) * rexp (RealR.ofNat ((n - 2) * (n - 2)))) :=
            RealR.mul_assoc _ _ _
        _ = RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) * rexp (-RealR.ofNat (2 * n - 3)) := by
            rw [hexp_prod]
    -- Use rexp (-ofNat (2n-3)) ≤ inv (pow 2 (2n-3)) = pow half (2n-3)
    have hrexp_inv : rexp (-RealR.ofNat (2 * n - 3)) ≤ RealR.inv (RealR.pow (RealR.ofNat 2) (2 * n - 3)) := by
      rw [rexp_neg]
      exact RealR.inv_le_inv (RealR.pow_pos (RealR.ofNat_pos (n := 2) (by omega)) _) (hpow_rexp _)
    -- Multiply by ofNat (4*n*(n-1)) and compare with 1 using poly_le_pow2
    have hmul_le1 : (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) *
                     RealR.inv (RealR.pow (RealR.ofNat 2) (2 * n - 3))) * RealR.ofNat (4 * n * (n - 1)) ≤ 1 := by
      have hpow_split : RealR.pow (RealR.ofNat 2) (2 * n - 3) * RealR.ofNat 4 =
                        RealR.pow (RealR.ofNat 2) (n - 1) * RealR.pow (RealR.ofNat 2) n := by
        rw [← hpow2_nat, ← hpow2_nat, ← hpow2_nat, ← RealR.ofNat_mul, ← RealR.ofNat_mul,
            show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add]
        have : 2 * n - 3 + 2 = n - 1 + n := by omega
        rw [this]
      have h64 : RealR.ofNat (4 * n) * RealR.ofNat (4 * n * (n - 1)) * RealR.ofNat 4 ≤
                 RealR.pow (RealR.ofNat 2) n := by
        rw [← RealR.ofNat_mul, ← RealR.ofNat_mul, ← hpow2_nat]
        have hnat : 4 * n * (4 * n * (n - 1)) * 4 = 64 * n * n * (n - 1) := by grind
        rw [hnat]; exact RealR.ofNat_le (poly_le_pow2 n hn)
      have hpos_2n3 : 0 < RealR.pow (RealR.ofNat 2) (2 * n - 3) :=
        RealR.pow_pos (RealR.ofNat_pos (n := 2) (by omega)) (2 * n - 3)
      have hne_2n3 : RealR.pow (RealR.ofNat 2) (2 * n - 3) ≠ 0 := fun h => hpos_2n3.2 h.symm
      have hpos_4 : (0 : RealR) < RealR.ofNat 4 := RealR.ofNat_pos (by omega)
      have hmul_eq : (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) *
                      RealR.inv (RealR.pow (RealR.ofNat 2) (2 * n - 3))) * RealR.ofNat (4 * n * (n - 1)) *
                      (RealR.pow (RealR.ofNat 2) (2 * n - 3) * RealR.ofNat 4) =
                     RealR.pow (RealR.ofNat 2) (n - 1) * (RealR.ofNat (4 * n) * RealR.ofNat (4 * n * (n - 1)) * RealR.ofNat 4) := by
        calc (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) *
              RealR.inv (RealR.pow (RealR.ofNat 2) (2 * n - 3))) * RealR.ofNat (4 * n * (n - 1)) *
              (RealR.pow (RealR.ofNat 2) (2 * n - 3) * RealR.ofNat 4)
            = (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1)) *
              ((RealR.inv (RealR.pow (RealR.ofNat 2) (2 * n - 3)) * RealR.pow (RealR.ofNat 2) (2 * n - 3)) *
               (RealR.ofNat (4 * n * (n - 1)) * RealR.ofNat 4)) := by
              rw [RealR.mul_assoc (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1)),
                  RealR.mul_assoc (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1)),
                  RealR.mul_assoc (RealR.inv _), RealR.mul_comm (RealR.ofNat (4 * n * (n - 1))) (RealR.pow (RealR.ofNat 2) (2 * n - 3) * RealR.ofNat 4),
                  ← RealR.mul_assoc (RealR.inv _), ← RealR.mul_assoc (RealR.inv _),
                  RealR.mul_assoc (RealR.inv _ * RealR.pow (RealR.ofNat 2) (2 * n - 3)),
                  RealR.mul_comm (RealR.ofNat 4) (RealR.ofNat (4 * n * (n - 1)))]
          _ = (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1)) *
              (RealR.ofNat (4 * n * (n - 1)) * RealR.ofNat 4) := by
              rw [RealR.inv_mul_cancel hne_2n3, RealR.one_mul]
          _ = RealR.pow (RealR.ofNat 2) (n - 1) * (RealR.ofNat (4 * n) * RealR.ofNat (4 * n * (n - 1)) * RealR.ofNat 4) := by
              rw [RealR.mul_comm (RealR.ofNat (4 * n)), RealR.mul_assoc,
                  RealR.mul_assoc (RealR.ofNat (4 * n))]
      have hineq : (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) *
                    RealR.inv (RealR.pow (RealR.ofNat 2) (2 * n - 3))) * RealR.ofNat (4 * n * (n - 1)) *
                    (RealR.pow (RealR.ofNat 2) (2 * n - 3) * RealR.ofNat 4) ≤
                   1 * (RealR.pow (RealR.ofNat 2) (2 * n - 3) * RealR.ofNat 4) := by
        rw [hmul_eq, RealR.one_mul, hpow_split]
        exact RealR.mul_le_mul_of_nonneg_left h64 (RealR.pow_nonneg (RealR.ofNat_pos (n := 2) (by omega)).1 _)
      have hpos_prod := RealR.mul_pos hpos_2n3 hpos_4
      have hne_prod : RealR.pow (RealR.ofNat 2) (2 * n - 3) * RealR.ofNat 4 ≠ 0 := fun h => hpos_prod.2 h.symm
      have hdiv := RealR.mul_le_mul_of_nonneg_right hineq (RealR.inv_pos hpos_prod).1
      rwa [RealR.mul_assoc _ (RealR.pow (RealR.ofNat 2) (2 * n - 3) * RealR.ofNat 4),
           RealR.mul_inv_cancel hne_prod, RealR.mul_one,
           RealR.mul_assoc 1, RealR.mul_inv_cancel hne_prod, RealR.mul_one] at hdiv
    have hD_ne : RealR.ofNat (4 * n * (n - 1)) ≠ 0 := fun h => hD_pos.2 h.symm
    have hinv_le : RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) *
                   RealR.inv (RealR.pow (RealR.ofNat 2) (2 * n - 3)) ≤ invD := by
      have h1 := RealR.mul_le_mul_of_nonneg_right hmul_le1 (RealR.inv_pos hD_pos).1
      rwa [RealR.mul_assoc, RealR.mul_inv_cancel hD_ne, RealR.mul_one, RealR.one_mul] at h1
    exact RealR.le_trans hzn_exp (RealR.le_trans
      (RealR.mul_le_mul_of_nonneg_left hrexp_inv
        (RealR.mul_nonneg (RealR.ofNat_pos (by omega)).1 (RealR.pow_nonneg (RealR.ofNat_pos (n := 2) (by omega)).1 _)))
      hinv_le)
  -- Inductive bound: for 0 ≤ k ≤ n - 1, ofNat k - ofNat k * invD ≤ wIter k zn ≤ ofNat k
  have hind : ∀ k : Nat, k ≤ n - 1 →
      RealR.ofNat k - RealR.ofNat k * invD ≤ wIter k zn ∧ wIter k zn ≤ RealR.ofNat k := by
    intro k hk
    induction k with
    | zero =>
      simp only [wIter]
      change RealR.ofNat 0 - RealR.ofNat 0 * invD ≤ 0 ∧ (0 : RealR) ≤ RealR.ofNat 0
      have h0 : RealR.ofNat 0 = (0 : RealR) := rfl
      rw [h0, RealR.zero_mul, RealR.sub_self]
      exact ⟨RealR.le_refl 0, RealR.le_refl 0⟩
    | succ k ih =>
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      simp only [wIter]
      have hwk_nonneg : 0 ≤ wIter k zn := by
        cases k with
        | zero => exact RealR.le_refl 0
        | succ k' =>
          have hinv_le1 : RealR.ofNat (k' + 1) * invD ≤ RealR.ofNat (k' + 1) := by
            have h1D : (1 : RealR) ≤ RealR.ofNat (4 * n * (n - 1)) :=
              RealR.ofNat_le (Nat.mul_pos (by omega) (by omega))
            have hinv1 : invD ≤ 1 := by
              have := RealR.inv_le_inv RealR.zero_lt_one h1D
              have h1i : RealR.inv (1 : RealR) = 1 := by
                have := RealR.mul_inv_cancel (a := (1 : RealR)) (fun h => RealR.zero_lt_one.2 h.symm)
                rwa [RealR.one_mul] at this
              rwa [h1i] at this
            have := RealR.mul_le_mul_of_nonneg_left hinv1 (RealR.ofNat_pos (n := k' + 1) (by omega)).1
            rwa [RealR.mul_one] at this
          have hsub_nn : 0 ≤ RealR.ofNat (k' + 1) - RealR.ofNat (k' + 1) * invD := by
            have := RealR.add_le_add_right hinv_le1 (-(RealR.ofNat (k' + 1) * invD))
            rwa [RealR.add_neg_cancel] at this
          exact RealR.le_trans hsub_nn hlo
      have hwk_le : wIter k zn ≤ RealR.ofNat (n - 2) :=
        RealR.le_trans hhi (RealR.ofNat_le (by omega))
      have hpow_le1 : RealR.pow half k ≤ 1 := half_pow_le_one k
      have hterm_nn : 0 ≤ RealR.pow half k * zn * rexp (wIter k zn * wIter k zn) :=
        RealR.mul_nonneg (RealR.mul_nonneg (RealR.pow_nonneg hhalf_pos.1 k) hzn_pos.1) (rexp_pos _).1
      have hterm_le : RealR.pow half k * zn * rexp (wIter k zn * wIter k zn) ≤ invD := by
        have h1 : RealR.pow half k * zn * rexp (wIter k zn * wIter k zn) ≤ zn * rexp (wIter k zn * wIter k zn) := by
          have := RealR.mul_le_mul_of_nonneg_right hpow_le1 (RealR.mul_nonneg hzn_pos.1 (rexp_pos (wIter k zn * wIter k zn)).1)
          rwa [RealR.one_mul, ← RealR.mul_assoc] at this
        exact RealR.le_trans h1 (hstep_bound (wIter k zn) hwk_nonneg hwk_le)
      constructor
      · have h1 : RealR.ofNat (k + 1) - RealR.ofNat (k + 1) * invD =
                  (RealR.ofNat k - RealR.ofNat k * invD) + 1 - invD := by
          rw [RealR.ofNat_add k 1, show RealR.ofNat 1 = (1 : RealR) from rfl, RealR.add_mul, RealR.one_mul,
              RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.sub_eq_add_neg, RealR.neg_add,
              RealR.add_assoc (RealR.ofNat k), RealR.add_assoc (RealR.ofNat k),
              RealR.add_comm 1 (-(RealR.ofNat k * invD) + -invD),
              RealR.add_assoc (-(RealR.ofNat k * invD)) (-invD) 1,
              RealR.add_comm (-invD) 1,
              ← RealR.add_assoc (-(RealR.ofNat k * invD)) 1 (-invD),
              ← RealR.add_assoc (RealR.ofNat k)]
        rw [h1, RealR.sub_eq_add_neg, RealR.sub_eq_add_neg]
        exact RealR.add_le_add (RealR.add_le_add_right hlo 1) (RealR.neg_le_neg hterm_le)
      · rw [RealR.ofNat_add k 1, RealR.sub_eq_add_neg]
        have hneg : -(RealR.pow half k * zn * rexp (wIter k zn * wIter k zn)) ≤ 0 := by
          have := RealR.neg_le_neg hterm_nn; rwa [RealR.neg_zero] at this
        have := RealR.add_le_add (RealR.add_le_add_right hhi 1) hneg
        rwa [RealR.add_zero] at this
  -- Final step at k = n - 1: wIter n zn ≤ 0!
  obtain ⟨hlo_last, hhi_last⟩ := hind (n - 1) (Nat.le_refl (n - 1))
  have hn_eq : n = (n - 1) + 1 := by omega
  change wIter n zn ≤ 0
  have hw_step : wIter n zn = wIter (n - 1) zn + 1 - RealR.pow half (n - 1) * zn * rexp (wIter (n - 1) zn * wIter (n - 1) zn) := by
    conv => lhs; arg 1; rw [hn_eq]
    rfl
  rw [hw_step]
  -- Show wIter (n - 1) zn ^ 2 ≥ (n - 1)^2 - 1
  have hinv_simp : RealR.ofNat (n - 1) * invD = RealR.inv (RealR.ofNat (4 * n)) := by
    dsimp only [invD]
    have h4n_pos : (0 : RealR) < RealR.ofNat (4 * n) := RealR.ofNat_pos (by omega)
    have h4n_ne : RealR.ofNat (4 * n) ≠ 0 := fun h => h4n_pos.2 h.symm
    have hD_ne : RealR.ofNat (4 * n * (n - 1)) ≠ 0 := fun h => hD_pos.2 h.symm
    calc RealR.ofNat (n - 1) * RealR.inv (RealR.ofNat (4 * n * (n - 1)))
        = (RealR.inv (RealR.ofNat (4 * n)) * RealR.ofNat (4 * n)) *
          (RealR.ofNat (n - 1) * RealR.inv (RealR.ofNat (4 * n * (n - 1)))) := by
          rw [RealR.inv_mul_cancel h4n_ne, RealR.one_mul]
      _ = RealR.inv (RealR.ofNat (4 * n)) *
          ((RealR.ofNat (4 * n) * RealR.ofNat (n - 1)) * RealR.inv (RealR.ofNat (4 * n * (n - 1)))) := by
          rw [RealR.mul_assoc, RealR.mul_assoc]
      _ = RealR.inv (RealR.ofNat (4 * n)) := by
          rw [← RealR.ofNat_mul, RealR.mul_inv_cancel hD_ne, RealR.mul_one]
  rw [hinv_simp] at hlo_last
  have hinv4n_le1 : RealR.inv (RealR.ofNat (4 * n)) ≤ 1 := by
    have := RealR.inv_le_inv RealR.zero_lt_one (RealR.ofNat_le (by omega : 1 ≤ 4 * n))
    have h1i : RealR.inv (1 : RealR) = 1 := by
      have := RealR.mul_inv_cancel (a := (1 : RealR)) (fun h => RealR.zero_lt_one.2 h.symm)
      rwa [RealR.one_mul] at this
    rwa [h1i] at this
  have hlo_pos : 0 ≤ RealR.ofNat (n - 1) - RealR.inv (RealR.ofNat (4 * n)) := by
    have hle : RealR.inv (RealR.ofNat (4 * n)) ≤ RealR.ofNat (n - 1) :=
      RealR.le_trans hinv4n_le1 (RealR.ofNat_le (by omega : 1 ≤ n - 1))
    have := RealR.add_le_add_right hle (-RealR.inv (RealR.ofNat (4 * n)))
    rwa [RealR.add_neg_cancel] at this
  have hsq_ge : RealR.ofNat ((n - 1) * (n - 1)) - 1 ≤ wIter (n - 1) zn * wIter (n - 1) zn := by
    have hsq1 : (RealR.ofNat (n - 1) - RealR.inv (RealR.ofNat (4 * n))) *
                (RealR.ofNat (n - 1) - RealR.inv (RealR.ofNat (4 * n))) ≤
                wIter (n - 1) zn * wIter (n - 1) zn :=
      RealR.le_trans (RealR.mul_le_mul_of_nonneg_right hlo_last hlo_pos)
        (RealR.mul_le_mul_of_nonneg_left hlo_last (RealR.le_trans hlo_pos hlo_last))
    have h2n : RealR.ofNat 2 * RealR.ofNat (n - 1) * RealR.inv (RealR.ofNat (4 * n)) ≤ 1 := by
      have h4n_pos : (0 : RealR) < RealR.ofNat (4 * n) := RealR.ofNat_pos (by omega)
      have h4n_ne : RealR.ofNat (4 * n) ≠ 0 := fun h => h4n_pos.2 h.symm
      have hle : RealR.ofNat 2 * RealR.ofNat (n - 1) ≤ RealR.ofNat (4 * n) := by
        rw [← RealR.ofNat_mul]; exact RealR.ofNat_le (by omega)
      have := RealR.mul_le_mul_of_nonneg_right hle (RealR.inv_pos h4n_pos).1
      rwa [RealR.mul_inv_cancel h4n_ne] at this
    have hexp_sq : (RealR.ofNat (n - 1) - RealR.inv (RealR.ofNat (4 * n))) *
                   (RealR.ofNat (n - 1) - RealR.inv (RealR.ofNat (4 * n))) =
                   RealR.ofNat ((n - 1) * (n - 1)) - RealR.ofNat 2 * RealR.ofNat (n - 1) * RealR.inv (RealR.ofNat (4 * n)) +
                   RealR.inv (RealR.ofNat (4 * n)) * RealR.inv (RealR.ofNat (4 * n)) := by
      let a := RealR.ofNat (n - 1)
      let b := RealR.inv (RealR.ofNat (4 * n))
      rw [RealR.ofNat_mul]
      change (a - b) * (a - b) = a * a - RealR.ofNat 2 * a * b + b * b
      rw [RealR.sub_eq_add_neg, RealR.add_mul, RealR.mul_add, RealR.mul_add,
          RealR.mul_neg, RealR.neg_mul, RealR.mul_neg, RealR.neg_mul, RealR.neg_neg,
          show RealR.ofNat 2 = (1 : RealR) + 1 from RealR.ofNat_add 1 1,
          RealR.add_mul, RealR.one_mul, RealR.add_mul,
          RealR.sub_eq_add_neg, RealR.neg_add,
          RealR.mul_comm b a, RealR.add_assoc (a * a), RealR.add_assoc (a * a),
          RealR.add_assoc (-(a * b)), RealR.add_comm (-(a * b)) (b * b)]
    have hsq2 : RealR.ofNat ((n - 1) * (n - 1)) - 1 ≤
                (RealR.ofNat (n - 1) - RealR.inv (RealR.ofNat (4 * n))) *
                (RealR.ofNat (n - 1) - RealR.inv (RealR.ofNat (4 * n))) := by
      rw [hexp_sq]
      have h1 : RealR.ofNat ((n - 1) * (n - 1)) - 1 ≤
                RealR.ofNat ((n - 1) * (n - 1)) - RealR.ofNat 2 * RealR.ofNat (n - 1) * RealR.inv (RealR.ofNat (4 * n)) := by
        rw [RealR.sub_eq_add_neg, RealR.sub_eq_add_neg]
        exact RealR.add_le_add_left (RealR.neg_le_neg h2n) _
      have h2 := RealR.add_le_add_left (Cplx.sq_nonneg (RealR.inv (RealR.ofNat (4 * n))))
        (RealR.ofNat ((n - 1) * (n - 1)) - RealR.ofNat 2 * RealR.ofNat (n - 1) * RealR.inv (RealR.ofNat (4 * n)))
      rw [RealR.add_zero] at h2
      exact RealR.le_trans h1 h2
    exact RealR.le_trans hsq2 hsq1
  -- Therefore rexp (w_{n-1}^2) ≥ rexp ((n-1)^2 - 1) = rexp ((n-1)^2) * rexp (-1)
  have hexp_last : rexp (RealR.ofNat ((n - 1) * (n - 1))) * rexp (-1) ≤ rexp (wIter (n - 1) zn * wIter (n - 1) zn) := by
    rw [← rexp_add, ← RealR.sub_eq_add_neg]
    exact rexp_mono hsq_ge
  -- Multiply by half^(n-1) * zn = 4 * n * rexp (-(n-1)^2)
  have hpref : RealR.pow half (n - 1) * zn = RealR.ofNat (4 * n) * rexp (-RealR.ofNat ((n - 1) * (n - 1))) := by
    dsimp only [zn]
    calc RealR.pow half (n - 1) * (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) * rexp (-RealR.ofNat ((n - 1) * (n - 1))))
        = RealR.ofNat (4 * n) * (RealR.pow half (n - 1) * RealR.pow (RealR.ofNat 2) (n - 1)) * rexp (-RealR.ofNat ((n - 1) * (n - 1))) := by
          rw [← RealR.mul_assoc, ← RealR.mul_assoc, RealR.mul_comm (RealR.pow half (n - 1)) (RealR.ofNat (4 * n)),
              RealR.mul_assoc (RealR.ofNat (4 * n))]
      _ = RealR.ofNat (4 * n) * rexp (-RealR.ofNat ((n - 1) * (n - 1))) := by
          rw [hprod2 (n - 1), RealR.mul_one]
  rw [hpref]
  have hbig : RealR.ofNat n ≤ RealR.ofNat (4 * n) * rexp (-RealR.ofNat ((n - 1) * (n - 1))) * rexp (wIter (n - 1) zn * wIter (n - 1) zn) := by
    have h1 := RealR.mul_le_mul_of_nonneg_left hexp_last
      (RealR.mul_nonneg (RealR.ofNat_pos (n := 4 * n) (by omega)).1
        (rexp_pos (-RealR.ofNat ((n - 1) * (n - 1)))).1)
    have h2 : RealR.ofNat (4 * n) * rexp (-RealR.ofNat ((n - 1) * (n - 1))) *
              (rexp (RealR.ofNat ((n - 1) * (n - 1))) * rexp (-1)) =
              RealR.ofNat (4 * n) * rexp (-1) := by
      rw [RealR.mul_assoc (RealR.ofNat (4 * n)), ← RealR.mul_assoc (rexp (-RealR.ofNat ((n - 1) * (n - 1)))),
          ← rexp_add, RealR.neg_add_cancel, rexp_zero, RealR.one_mul]
    rw [h2] at h1
    have h3 : RealR.ofNat n ≤ RealR.ofNat (4 * n) * rexp (-1) := by
      rw [rexp_neg]
      have he3 : RealR.inv (RealR.ofNat 3) ≤ RealR.inv (rexp 1) :=
        RealR.inv_le_inv (rexp_pos 1) rexp_one_le_three
      have h3ne : RealR.ofNat 3 ≠ 0 := fun h => (RealR.ofNat_pos (n := 3) (by omega)).2 h.symm
      have h43 : RealR.ofNat n * RealR.ofNat 3 ≤ RealR.ofNat (4 * n) := by
        rw [← RealR.ofNat_mul]; exact RealR.ofNat_le (by omega)
      have hdiv := RealR.mul_le_mul_of_nonneg_right h43 (RealR.inv_pos (RealR.ofNat_pos (n := 3) (by omega))).1
      rw [RealR.mul_assoc, RealR.mul_inv_cancel h3ne, RealR.mul_one] at hdiv
      exact RealR.le_trans hdiv (RealR.mul_le_mul_of_nonneg_left he3 (RealR.ofNat_pos (by omega)).1)
    exact RealR.le_trans h3 h1
  have htop : wIter (n - 1) zn + 1 ≤ RealR.ofNat n := by
    have := RealR.add_le_add_right hhi_last 1
    rw [show (1 : RealR) = RealR.ofNat 1 from rfl, ← RealR.ofNat_add (n - 1) 1,
        show n - 1 + 1 = n from by omega] at this
    exact this
  have hsub := RealR.add_le_add htop (RealR.neg_le_neg hbig)
  rwa [RealR.add_neg_cancel, ← RealR.sub_eq_add_neg] at hsub

theorem F_origin_nonwandering : IsNonwandering F (0, 0) := by
  intro ε hε
  let half := RealR.ofRat (RatQ.inv (RatQ.ofNat 2))
  have hhalf_pos : 0 < half := RealR.ofRat_lt (RatQ.inv_pos (RatQ.ofNat_pos (n := 2) (by omega)))
  -- Pick n ≥ 20 such that zn < ε
  obtain ⟨N0, hN0⟩ := RealR.half_pow_tendsto_zero 1 RealR.zero_lt_one.1 ε hε
  let n := max N0 20
  have hn20 : 20 ≤ n := Nat.le_max_right _ _
  have hnN0 : N0 ≤ n := Nat.le_max_left _ _
  let zn := RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) * rexp (-RealR.ofNat ((n - 1) * (n - 1)))
  have hzn_pos : 0 < zn :=
    RealR.mul_pos (RealR.mul_pos (RealR.ofNat_pos (by omega))
      (RealR.pow_pos (RealR.ofNat_pos (n := 2) (by omega)) (n - 1))) (rexp_pos _)
  -- Prove zn ≤ pow half n < ε
  have hzn_lt : zn < ε := by
    have hpow2_nat : ∀ m : Nat, RealR.ofNat (2 ^ m) = RealR.pow (RealR.ofNat 2) m := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.pow_succ, RealR.ofNat_mul, ih, RealR.pow]
    have hpow_rexp : ∀ m : Nat, RealR.pow (RealR.ofNat 2) m ≤ rexp (RealR.ofNat m) := fun m => by
      rw [rexp_ofNat m]
      induction m with
      | zero => exact RealR.le_refl 1
      | succ m ih =>
        rw [RealR.pow, RealR.pow]
        exact RealR.le_trans
          (RealR.mul_le_mul_of_nonneg_right ih (RealR.ofNat_pos (n := 2) (by omega)).1)
          (RealR.mul_le_mul_of_nonneg_left rexp_one_ge_two (RealR.pow_nonneg (rexp_pos 1).1 m))
    have hzn_le_half : zn ≤ RealR.pow half n := by
      -- Since 4 * n * 2^(n-1) * 2^n ≤ 2^((n-1)^2) for n ≥ 20:
      -- Indeed 4*n ≤ 2^n (since 4*n ≤ 64*n*n*(n-1) ≤ 2^n), so 4*n * 2^(n-1) * 2^n ≤ 2^(3n-1) ≤ 2^((n-1)^2) since 3n-1 ≤ (n-1)^2 for n ≥ 20!
      have h4n_le : 4 * n ≤ 2 ^ n := by
        have h1 : 4 * n ≤ 64 * n * n * (n - 1) := by
          have : 1 ≤ n * (n - 1) := Nat.mul_pos (by omega) (by omega)
          have h2 : 4 * n * 1 ≤ 4 * n * (n * (n - 1)) := Nat.mul_le_mul_left (4 * n) this
          have h3 : 4 * n * (n * (n - 1)) ≤ 64 * n * n * (n - 1) := by
            rw [← Nat.mul_assoc (4 * n) n (n - 1)]
            exact Nat.mul_le_mul_right (n - 1) (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n (by omega)))
          omega
        exact Nat.le_trans h1 (poly_le_pow2 n hn20)
      have hnat_ineq : 4 * n * 2 ^ (n - 1) * 2 ^ n ≤ 2 ^ ((n - 1) * (n - 1)) := by
        have h1 : 4 * n * 2 ^ (n - 1) * 2 ^ n ≤ 2 ^ n * 2 ^ (n - 1) * 2 ^ n :=
          Nat.mul_le_mul_right (2 ^ n) (Nat.mul_le_mul_right (2 ^ (n - 1)) h4n_le)
        rw [← Nat.pow_add, ← Nat.pow_add] at h1
        have hexp : n + (n - 1) + n ≤ (n - 1) * (n - 1) := by
          have h19 : 19 ≤ n - 1 := by omega
          have hsq : 19 * (n - 1) ≤ (n - 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) h19
          omega
        exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hexp)
      have hreal_ineq : RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) * RealR.pow (RealR.ofNat 2) n ≤
                        rexp (RealR.ofNat ((n - 1) * (n - 1))) := by
        rw [← hpow2_nat, ← hpow2_nat, ← RealR.ofNat_mul, ← RealR.ofNat_mul]
        exact RealR.le_trans (RealR.ofNat_le hnat_ineq) (by rw [hpow2_nat]; exact hpow_rexp _)
      have hprod2 : RealR.pow half n * RealR.pow (RealR.ofNat 2) n = 1 := by
        have hhalf2 : half * RealR.ofNat 2 = 1 := by
          change RealR.ofRat (RatQ.inv (RatQ.ofNat 2)) * RealR.ofRat (RatQ.ofNat 2) = 1
          rw [← RealR.ofRat_mul, RatQ.inv_mul_cancel (fun h => (RatQ.ofNat_pos (n := 2) (by omega)).2 h.symm)]; rfl
        have hgen : ∀ m, RealR.pow half m * RealR.pow (RealR.ofNat 2) m = 1 := fun m => by
          induction m with
          | zero => exact RealR.mul_one 1
          | succ m ih =>
            rw [RealR.pow, RealR.pow]
            calc RealR.pow half m * half * (RealR.pow (RealR.ofNat 2) m * RealR.ofNat 2)
                = (RealR.pow half m * RealR.pow (RealR.ofNat 2) m) * (half * RealR.ofNat 2) := by
                  rw [RealR.mul_assoc, RealR.mul_assoc, RealR.mul_comm half,
                      RealR.mul_assoc (RealR.pow (RealR.ofNat 2) m), RealR.mul_comm (RealR.ofNat 2),
                      ← RealR.mul_assoc]
              _ = 1 := by rw [ih, hhalf2, RealR.mul_one]
        exact hgen n
      have h1 := RealR.mul_le_mul_of_nonneg_right hreal_ineq
        (RealR.mul_nonneg (rexp_pos (-RealR.ofNat ((n - 1) * (n - 1)))).1 (RealR.pow_nonneg hhalf_pos.1 n))
      have hlhs : RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) * RealR.pow (RealR.ofNat 2) n *
                  (rexp (-RealR.ofNat ((n - 1) * (n - 1))) * RealR.pow half n) = zn := by
        dsimp only [zn]
        calc RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) * RealR.pow (RealR.ofNat 2) n *
             (rexp (-RealR.ofNat ((n - 1) * (n - 1))) * RealR.pow half n)
            = (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1) * rexp (-RealR.ofNat ((n - 1) * (n - 1)))) *
              (RealR.pow half n * RealR.pow (RealR.ofNat 2) n) := by
              rw [RealR.mul_comm (rexp _) (RealR.pow half n), RealR.mul_assoc,
                  RealR.mul_assoc (RealR.ofNat (4 * n) * RealR.pow (RealR.ofNat 2) (n - 1)),
                  RealR.mul_comm (RealR.pow (RealR.ofNat 2) n) (RealR.pow half n * rexp _),
                  RealR.mul_assoc (RealR.pow half n), RealR.mul_comm (rexp _) (RealR.pow (RealR.ofNat 2) n),
                  ← RealR.mul_assoc (RealR.pow half n), RealR.mul_comm (RealR.pow half n * RealR.pow (RealR.ofNat 2) n),
                  ← RealR.mul_assoc]
          _ = zn := by rw [hprod2, RealR.mul_one]
      have hrhs : rexp (RealR.ofNat ((n - 1) * (n - 1))) *
                  (rexp (-RealR.ofNat ((n - 1) * (n - 1))) * RealR.pow half n) = RealR.pow half n := by
        rw [← RealR.mul_assoc, ← rexp_add, RealR.add_neg_cancel, rexp_zero, RealR.one_mul]
      rwa [hlhs, hrhs] at h1
    have hlt := hN0 n hnN0
    dsimp only at hlt
    rw [RealR.one_mul, RealR.sub_eq_add_neg, RealR.neg_zero, RealR.add_zero,
        RealR.abs_of_nonneg (RealR.pow_nonneg hhalf_pos.1 n)] at hlt
    exact RealR.lt_of_le_of_lt hzn_le_half hlt
  -- Apply IVT to wIter n on [0, zn]
  have h0_pos : 0 ≤ wIter n 0 := by rw [wIter_zero n]; exact (RealR.ofNat_pos (by omega)).1
  have hzn_neg : wIter n zn ≤ 0 := wIter_neg_at_zn n hn20
  obtain ⟨zStar, hz0, hzzn, hw0⟩ := RealR.ivt (wIter_continuous n) hzn_pos.1 h0_pos hzn_neg
  refine ⟨n, by omega, (Cplx.ofReal zStar, 0), ?_, ?_⟩
  · -- distSq (zStar, 0) (0, 0) = zStar^2 < ε^2
    unfold C2.distSq C2.normSq C2.sub
    dsimp only
    rw [Cplx.sub_self, Cplx.sub_eq_add_neg, show -(0 : Cplx) = 0 from Cplx.ext RealR.neg_zero RealR.neg_zero,
        Cplx.add_zero, Cplx.normSq_ofReal]
    have h0sq : Cplx.normSq 0 = 0 := by
      unfold Cplx.normSq; change (0 : RealR) * 0 + 0 * 0 = 0; rw [RealR.zero_mul, RealR.add_zero]
    rw [h0sq, RealR.add_zero]
    have hz_lt : zStar < ε := RealR.lt_of_le_of_lt hzzn hzn_lt
    exact RealR.lt_of_le_of_lt (RealR.mul_le_mul_of_nonneg_right hz_lt.1 hz0)
      (RealR.mul_lt_mul_of_pos_left hz_lt hε)
  · -- distSq (iter F n (zStar, 0)) (0, 0) = (half^n * zStar)^2 < ε^2
    rw [F_iter_real zStar n, hw0]
    unfold C2.distSq C2.normSq C2.sub
    dsimp only
    rw [show Cplx.ofReal 0 = (0 : Cplx) from rfl, Cplx.sub_self, Cplx.sub_eq_add_neg,
        show -(0 : Cplx) = 0 from Cplx.ext RealR.neg_zero RealR.neg_zero,
        Cplx.add_zero, Cplx.normSq_ofReal]
    have h0sq : Cplx.normSq 0 = 0 := by
      unfold Cplx.normSq; change (0 : RealR) * 0 + 0 * 0 = 0; rw [RealR.zero_mul, RealR.add_zero]
    rw [h0sq, RealR.add_zero]
    have hpow_le1 : RealR.pow half n ≤ 1 := half_pow_le_one n
    have hprod_le : RealR.pow half n * zStar ≤ zStar := by
      have := RealR.mul_le_mul_of_nonneg_right hpow_le1 hz0
      rwa [RealR.one_mul] at this
    have hprod_nn : 0 ≤ RealR.pow half n * zStar :=
      RealR.mul_nonneg (RealR.pow_nonneg hhalf_pos.1 n) hz0
    have hprod_lt : RealR.pow half n * zStar < ε :=
      RealR.lt_of_le_of_lt hprod_le (RealR.lt_of_le_of_lt hzzn hzn_lt)
    exact RealR.lt_of_le_of_lt (RealR.mul_le_mul_of_nonneg_right hprod_lt.1 hprod_nn)
      (RealR.mul_lt_mul_of_pos_left hprod_lt hε)

/-! ### Section 4d: Main Resolution Theorem for Fornæss–Sibony (2001) Question 2.15 -/

theorem fornaess_sibony_q215_counterexample :
    ∃ G : C2 → C2,
      IsEntire G ∧
      (∀ p : C2, ¬ IsPeriodic G p) ∧
      (∀ X : C2 → Prop, IsSiegelSet G X → ∀ p : C2, ¬ X p) ∧
      ∃ p : C2,
        IsNonwandering G p ∧
        ¬ InClosure (fun q => IsPeriodic G q ∨ ∃ X, IsSiegelSet G X ∧ X q) p :=
  ⟨F, F_entire, F_no_periodic, F_no_siegel, (0, 0),
   F_origin_nonwandering, F_closure_periodic_siegel_empty (0, 0)⟩

end FornaessSibonyQ215

#print axioms FornaessSibonyQ215.F_entire
#print axioms FornaessSibonyQ215.F_no_recurrent
#print axioms FornaessSibonyQ215.F_origin_nonwandering
#print axioms FornaessSibonyQ215.fornaess_sibony_q215_counterexample
